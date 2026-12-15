/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Proofs.Base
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
# BoringSSL TLS 1.3 Client Handshake FSM & X.509 Verification (`Proofs.ClientHandshake`)

FrameCalc V2.9 (`<= std3`, `0` ISA imports, `0` legacy C191 casts) verification of
`BoringSsl.Handshake` explicitly refining `BoringSsl.Spec`:
1. Shared byte/array helpers, `Spec` state-refinement bridges, and modular callee `Spec`s.
2. `.data.rel.ro` method getters (`bssl_tls13_protocol_method`, `bssl_default_x509_method`),
   X.509 hooks (`bssl_x509_check_ca`, noops, `bssl_x509_verify_peer_cert` short/no-root/chain
   refining `Spec.verifyEd25519CertChain`), `bssl_ssl_set_trusted_root`, `bssl_hs_zero_all`, and
   `bssl_ssl_handshake_init`.
3. `bssl_tls13_cert_verify_sig_input` (exact `Spec.certVerifySigInput`), `bssl_tls13_fail_emit`
   (pre-wipe encrypted alert + compat CCS), and top-level client FSM & `.data.rel.ro` indirect
   dispatch (`bssl_tls13_expect_flight`, `hs_expect_flight`, `bssl_tls13_client_step` dead/done/step
   refining `Spec.ssl_dead_absorbing` & `Spec.tls13ClientStep`, `bssl_ssl_run_handshake`).
4. Concrete non-vacuous witnesses (`*_nonvacuous`) and `#assert_std3` audits.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.ClientHandshake

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native LeanQbe.T.Examples.Crypto
open LeanQbe.T.Examples.BoringSsl.Spec LeanQbe.T.Examples.BoringSsl.Types
open LeanQbe.T.Examples.BoringSsl.Handshake LeanQbe.T.Examples.BoringSsl.FullMod
open LeanQbe.T.Examples.BoringSsl.Proofs.Base
open scoped LeanQbe.T.FC

public section

/-! ## 1. Pure Byte/Array Helpers, `Spec` Bridges, & Shared Callee Specifications -/

/-- Convert a byte list of length `n` into `C0Arr (BitVec 8) n`. -/
@[expose] public def bytesToC0Arr (n : Nat) (bs : List UInt8) (h : bs.length = n) :
    C0Arr (BitVec 8) n :=
  ⟨bs.map UInt8.toBitVec, by simp [h]⟩

/-- Zero-filled `C0Arr (BitVec 8) n`. -/
@[expose] public def c0ArrZero (n : Nat) : C0Arr (BitVec 8) n :=
  bytesToC0Arr n (List.replicate n 0) List.length_replicate

public theorem c0ArrToBytes_bytesToC0Arr (n : Nat) (bs : List UInt8) (h : bs.length = n) :
    c0ArrToBytes (c0ScalarToBytes 1 8) (bytesToC0Arr n bs h) = bs := by
  simp only [c0ArrToBytes, bytesToC0Arr]
  induction bs generalizing n with
  | nil => rfl
  | cons b tl ih =>
    simp only [List.map_cons, List.flatMap_cons]
    have hb : c0ScalarToBytes 1 8 b.toBitVec = [b] := by
      rw [c0ScalarToBytes, toBytes_1_bv8, UInt8.toNat_toBitVec, UInt8.ofNat_toNat]
    rw [hb, List.singleton_append]
    exact congrArg (b :: ·) (ih tl.length rfl)

public theorem c0ArrToBytes_c0ArrZero (n : Nat) :
    c0ArrToBytes (c0ScalarToBytes 1 8) (c0ArrZero n) = List.replicate n 0 :=
  c0ArrToBytes_bytesToC0Arr n (List.replicate n 0) List.length_replicate

/-- Extract the underlying `List UInt8` of a `C0Arr (BitVec 8) n`. -/
@[expose] public def c0ArrToByteList {n : Nat} (xs : C0Arr (BitVec 8) n) : List UInt8 :=
  c0ArrToBytes (c0ScalarToBytes 1 8) xs

public theorem c0ArrToByteList_length {n : Nat} (xs : C0Arr (BitVec 8) n) :
    (c0ArrToByteList xs).length = n := by
  simpa [c0ArrToByteList] using c0ArrToBytes_bits_length 1 8 n xs

/-- Repack a modified byte sub-slice back into `Eq (bs'.At p) ⋆ R` (dual of `sep_slice_focus`). -/
public theorem sep_slice_repack (p : BitVec 64) (bs newMid bs' : List UInt8) (len off n : Nat)
    (R : Mem 64 → Prop) (m : Mem 64) (hlen : bs.length = len) (hmid : newMid.length = n)
    (hfit : off + n ≤ len) (hmax : len < 2 ^ 64)
    (heq : bs.take off ++ newMid ++ bs.drop (off + n) = bs')
    (hm : (Eq (newMid.At (p + BitVec.ofNat 64 off)) ⋆
      (Eq ((bs.drop (off + n)).At (p + BitVec.ofNat 64 off + BitVec.ofNat 64 n)) ⋆
        (Eq ((bs.take off).At p) ⋆ R))) m) :
    (Eq (bs'.At p) ⋆ R) m := by
  have hpfl : (bs.take off).length = off := List.length_take_of_le (by omega)
  have h2l : newMid.length + (bs.drop (off + n)).length ≤ 2 ^ 64 := by
    simp only [hmid, List.length_drop, hlen]; omega
  have htot : (bs.take off).length + (newMid ++ bs.drop (off + n)).length ≤ 2 ^ 64 := by
    simp only [List.length_append, hpfl, hmid, List.length_drop, hlen]; omega
  rw [← heq, List.append_assoc, Mem.At_append_sep _ _ p htot, hpfl,
    Mem.At_append_sep _ _ (p + BitVec.ofNat 64 off) h2l, hmid]
  fperm hm

/-- Byte slice readable from either mutable heap `m` or disjoint `.rodata` `ro.mem`. -/
@[expose] public def BytesReadable (ro : RoState) (m : Mem 64) (p : BitVec 64)
    (bs : List UInt8) : Prop :=
  (∃ R, (Eq (bs.At p) ⋆ R) m) ∨ (m.inter ro.mem = ∅ ∧ ∃ R_ro, (Eq (bs.At p) ⋆ R_ro) ro.mem)

/-- Pure refinement map from C0 `SSL_HANDSHAKE.{state, dead}` to `Spec.ClientHsState`. -/
@[expose] public def hsStateToSpec (st : BitVec 32) (dead : BitVec 8) : ClientHsState :=
  if dead ≠ 0#8 || st == 255#32 then .hsDead
  else if st == 0#32 then .readHelloRetryRequest
  else if st == 1#32 || st == 2#32 then .sendSecondClientHello
  else if st == 3#32 then .readEncryptedExtensions
  else if st == 4#32 then .readCertificateRequest
  else if st == 5#32 then .readServerCertificate
  else if st == 6#32 then .readServerCertificateVerify
  else if st == 7#32 then .readServerFinished
  else if st == 14#32 then .done
  else .hsDead

public theorem hsStateToSpec_dead {st : BitVec 32} {dead : BitVec 8}
    (h : dead ≠ 0#8 ∨ st = 255#32) : hsStateToSpec st dead = .hsDead := by
  rcases h with hd | hs
  · simp [hsStateToSpec, hd]
  · simp [hsStateToSpec, hs]

public theorem hsStateToSpec_live_0 : hsStateToSpec 0#32 0#8 = .readHelloRetryRequest := by decide
public theorem hsStateToSpec_live_2 : hsStateToSpec 2#32 0#8 = .sendSecondClientHello := by decide
public theorem hsStateToSpec_live_3 : hsStateToSpec 3#32 0#8 = .readEncryptedExtensions := by decide
public theorem hsStateToSpec_live_4 : hsStateToSpec 4#32 0#8 = .readCertificateRequest := by decide
public theorem hsStateToSpec_live_5 : hsStateToSpec 5#32 0#8 = .readServerCertificate := by decide
public theorem hsStateToSpec_live_6 :
    hsStateToSpec 6#32 0#8 = .readServerCertificateVerify := by decide
public theorem hsStateToSpec_live_7 : hsStateToSpec 7#32 0#8 = .readServerFinished := by decide
public theorem hsStateToSpec_live_14 : hsStateToSpec 14#32 0#8 = .done := by decide

/-- Modular callee spec for `bssl_memcpy_u8(dst, src, n)` supporting `m` or `ro.mem` sources. -/
@[expose] public def MemcpySpec (ro : RoState) : Spec [i64, i64, i64] [] :=
  fun (dst, src, n, ()) m Q _ =>
    ∃ (old srcBs : List UInt8) (R : Mem 64 → Prop),
      old.length = n.toNat ∧ srcBs.length = n.toNat ∧ n.toNat < 2 ^ 64 ∧
      (Eq (old.At dst) ⋆ R) m ∧
      ((∀ mR, R mR → ∃ R', (Eq (srcBs.At src) ⋆ R') mR) ∨
        (m.inter ro.mem = ∅ ∧ ∃ R_ro, (Eq (srcBs.At src) ⋆ R_ro) ro.mem)) ∧
      ∀ m', (Eq (srcBs.At dst) ⋆ R) m' → Q () m'

/-- Modular callee spec for `bssl_memzero_u8(dst, n)`. -/
@[expose] public def MemzeroSpec : Spec [i64, i64] [] :=
  fun (dst, n, ()) m Q _ =>
    ∃ (old : List UInt8) (R : Mem 64 → Prop),
      old.length = n.toNat ∧ n.toNat < 2 ^ 64 ∧
      (Eq (old.At dst) ⋆ R) m ∧
      ∀ m', (Eq ((List.replicate n.toNat 0).At dst) ⋆ R) m' → Q () m'

/-- Modular callee spec for `bssl_ct_memeq(a, b, n)` supporting `m` or `ro.mem` inputs. -/
@[expose] public def CtMemeqSpec (ro : RoState) : Spec [i64, i64, i64] [i64] :=
  fun (a, b, n, ()) m Q _ =>
    ∃ (as bs : List UInt8),
      as.length = n.toNat ∧ bs.length = n.toNat ∧ n.toNat < 2 ^ 64 ∧
      BytesReadable ro m a as ∧ BytesReadable ro m b bs ∧
      Q (if as = bs then 1#64 else 0#64, ()) m

/-- Post-state predicate for `bssl_tls13_fail_closed(hs, alert)`: dead, error wait, wiped keys. -/
@[expose] public def HsFailClosedPost (hs' : SSL_HANDSHAKE) (alert : BitVec 32) : Prop :=
  hs'.state = 255#32 ∧ hs'.wait = 0#32 ∧ hs'.dead = 1#8 ∧ hs'.last_alert = alert ∧
  hs'.secret = c0ArrZero 48 ∧ hs'.early_traffic_secret = c0ArrZero 48 ∧
  hs'.client_handshake_secret = c0ArrZero 48 ∧ hs'.server_handshake_secret = c0ArrZero 48 ∧
  hs'.client_traffic_secret_0 = c0ArrZero 48 ∧ hs'.server_traffic_secret_0 = c0ArrZero 48 ∧
  hs'.exporter_secret = c0ArrZero 48 ∧ hs'.resumption_master_secret = c0ArrZero 48 ∧
  hs'.read_traffic_secret = c0ArrZero 48 ∧ hs'.write_traffic_secret = c0ArrZero 48 ∧
  hs'.ecdhe_private = c0ArrZero 32 ∧ hs'.ecdhe_shared = c0ArrZero 32

/-- Modular callee spec for `bssl_tls13_fail_closed(hs, alert)`. -/
@[expose] public def FailClosedSpec : Spec [i64, i32] [] :=
  fun (hsPtr, alert, ()) m Q _ =>
    ∃ (hs : SSL_HANDSHAKE) (R : Mem 64 → Prop),
      (Eq (hs.At hsPtr) ⋆ R) m ∧
      ∀ hs' m', HsFailClosedPost hs' alert → (Eq (hs'.At hsPtr) ⋆ R) m' → Q () m'

/-- Modular callee spec for `bssl_aead_ctx_cleanup(actx)`. -/
@[expose] public def AeadCleanupSpec : Spec [i64] [] :=
  fun (actxPtr, ()) m Q _ =>
    ∃ (actx : SSL_AEAD_CTX) (R : Mem 64 → Prop),
      (Eq (actx.At actxPtr) ⋆ R) m ∧
      ∀ (actx' : SSL_AEAD_CTX) m', actx'.ctx.aead = 0#64 → actx'.seq = 0#64 →
        (Eq (actx'.At actxPtr) ⋆ R) m' → Q () m'

/-- Modular callee spec for `bssl_transcript_init(tr, buf, cap)`. -/
@[expose] public def TrInitSpec : Spec [i64, i64, i64] [i32] :=
  fun (trPtr, bufPtr, cap, ()) m Q _ =>
    ∃ (tr : SSL_TRANSCRIPT) (R : Mem 64 → Prop),
      (Eq (tr.At trPtr) ⋆ R) m ∧
      ∀ (tr' : SSL_TRANSCRIPT) m', tr'.buffer = bufPtr → tr'.buffer_cap = cap →
        tr'.buffer_len = 0#64 → tr'.md = 0#64 → tr'.error = 0#32 →
        (Eq (tr'.At trPtr) ⋆ R) m' → Q (1#32, ()) m'

/-- Modular callee spec for `bssl_transcript_update(tr, data, len)`. -/
@[expose] public def TrUpdateSpec : Spec [i64, i64, i64] [i32] :=
  fun (trPtr, dataPtr, len, ()) m Q _ =>
    ∃ (tr : SSL_TRANSCRIPT) (bs : List UInt8) (R : Mem 64 → Prop),
      bs.length = len.toNat ∧ len.toNat < 2 ^ 64 ∧
      (Eq (tr.At trPtr) ⋆ R) m ∧
      (∀ mR, R mR → ∃ R', (Eq (bs.At dataPtr) ⋆ R') mR) ∧
      ∀ rc (tr' : SSL_TRANSCRIPT) m', (rc = 0#32 ∨ rc = 1#32) →
        (Eq (tr'.At trPtr) ⋆ R) m' → Q (rc, ()) m'

/-- Modular callee spec for `bssl_transcript_get_hash(tr, out, out_len)` returning digest `th`. -/
@[expose] public def TrGetHashSpec : Spec [i64, i64, i64] [i32] :=
  fun (trPtr, outPtr, outLenPtr, ()) m Q _ =>
    ∃ (tr : SSL_TRANSCRIPT) (oldOut : List UInt8) (oldLen : BitVec 64) (th : List UInt8)
      (ok : Bool) (R : Mem 64 → Prop),
      (th.length = 32 ∨ th.length = 48) ∧ oldOut.length = th.length ∧
      (Eq (tr.At trPtr) ⋆ Eq (oldOut.At outPtr) ⋆ cell64 outLenPtr oldLen ⋆ R) m ∧
      (if ok then
        ∀ m', (Eq (tr.At trPtr) ⋆ Eq (th.At outPtr) ⋆
          cell64 outLenPtr (BitVec.ofNat 64 th.length) ⋆ R) m' → Q (1#32, ()) m'
      else Q (0#32, ()) m)

/-- Modular callee spec for `bssl_x509_verify_ed25519{_ca}_der(der, len, ca_pk, out_pk)`. -/
@[expose] public def X509VerifyDerSpec (requireCa : Bool) : Spec [i64, i64, i64, i64] [i32] :=
  fun (derPtr, derLen, caPkPtr, outPkPtr, ()) m Q _ =>
    ∃ (der caPk oldOut : List UInt8) (R : Mem 64 → Prop),
      der.length = derLen.toNat ∧ derLen.toNat < 2 ^ 64 ∧
      caPk.length = 32 ∧ oldOut.length = 32 ∧
      (Eq (der.At derPtr) ⋆ Eq (caPk.At caPkPtr) ⋆ Eq (oldOut.At outPkPtr) ⋆ R) m ∧
      match verifyEd25519CertDer der caPk requireCa with
      | some nextPk =>
        ∀ m', (Eq (der.At derPtr) ⋆ Eq (caPk.At caPkPtr) ⋆ Eq (nextPk.At outPkPtr) ⋆ R) m' →
          Q (1#32, ()) m'
      | none =>
        ∀ m', (Eq (der.At derPtr) ⋆ Eq (caPk.At caPkPtr) ⋆ Eq (oldOut.At outPkPtr) ⋆ R) m' →
          Q (0#32, ()) m'

/-- Modular callee spec for `bssl_tls_seal_record(actx, ctype_pad, pt, pt_len, out, out_len)`. -/
@[expose] public def SealRecordSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (actxPtr, _ctypePad, ptPtr, ptLen, outPtr, outLenPtr, ()) m Q _ =>
    ∃ (actx : SSL_AEAD_CTX) (pt oldOut : List UInt8) (oldLen : BitVec 64)
      (R : Mem 64 → Prop),
      pt.length = ptLen.toNat ∧ ptLen.toNat < 2 ^ 64 ∧
      oldOut.length ≥ ptLen.toNat + 22 ∧ oldOut.length < 2 ^ 64 ∧
      (Eq (actx.At actxPtr) ⋆ Eq (pt.At ptPtr) ⋆ Eq (oldOut.At outPtr) ⋆
        cell64 outLenPtr oldLen ⋆ R) m ∧
      ∀ (rc : BitVec 64) (actx' : SSL_AEAD_CTX) (sealed : List UInt8) (m' : Mem 64),
        sealed.length = oldOut.length →
        (rc.toInt > 0 → actx'.seq = actx.seq + 1#64 ∧ rc.toNat ≤ oldOut.length) →
        (Eq (actx'.At actxPtr) ⋆ Eq (pt.At ptPtr) ⋆ Eq (sealed.At outPtr) ⋆
          cell64 outLenPtr (if rc.toInt > 0 then rc else 0#64) ⋆ R) m' →
        Q (rc, ()) m'

/-- Big-endian 16-bit read value of two bytes. -/
@[expose] public def readU16Bv (b0 b1 : UInt8) : BitVec 16 :=
  (BitVec.setWidth 16 b0.toBitVec <<< 8) ||| BitVec.setWidth 16 b1.toBitVec

/-- Big-endian 24-bit read value of three bytes. -/
@[expose] public def readU24Bv (b0 b1 b2 : UInt8) : BitVec 32 :=
  (BitVec.setWidth 32 b0.toBitVec <<< 16) |||
    (BitVec.setWidth 32 b1.toBitVec <<< 8) ||| BitVec.setWidth 32 b2.toBitVec

private theorem nat_mul_pow2_or_add (a b k : Nat) (hb : b < 2 ^ k) :
    (a * 2 ^ k) ||| b = a * 2 ^ k + b := by
  apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_or]
  have hpos : 0 < 2 ^ k := Nat.pow_pos (by decide)
  by_cases hi : i < k
  · have hpow : 2 ^ k = 2 ^ i * 2 ^ (k - i) := by rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
    have hpow2 : 2 ^ (k - i) = 2 * 2 ^ (k - i - 1) := by
      have h := Nat.pow_succ' (m := 2) (n := k - i - 1)
      rwa [show (k - i - 1).succ = k - i by omega] at h
    have h1 : (a * 2 ^ k).testBit i = false := by
      rw [Nat.testBit_eq_decide_div_mod_eq, hpow, ← Nat.mul_assoc,
        Nat.mul_comm (a * 2 ^ i) (2 ^ (k - i)), Nat.mul_left_comm (2 ^ (k - i)) a (2 ^ i),
        ← Nat.mul_assoc, Nat.mul_div_cancel _ (Nat.pow_pos (by decide)), hpow2,
        Nat.mul_left_comm a 2 (2 ^ (k - i - 1)), Nat.mul_mod_right]; decide
    have h2 : (a * 2 ^ k + b).testBit i = b.testBit i := by
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hpow,
        ← Nat.mul_assoc, Nat.mul_comm a (2 ^ i), Nat.mul_assoc,
        Nat.mul_add_div (Nat.pow_pos (by decide)), hpow2,
        Nat.mul_left_comm a 2 (2 ^ (k - i - 1)), Nat.add_comm (2 * _), Nat.add_mul_mod_self_left]
    rw [h1, h2, Bool.false_or]
  · have hge : k ≤ i := by omega
    have h1 : b.testBit i = false := by
      rw [Nat.testBit_eq_decide_div_mod_eq,
        Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) hge))]; decide
    have hpow : 2 ^ i = 2 ^ k * 2 ^ (i - k) := by rw [← Nat.pow_add, Nat.add_sub_of_le hge]
    have h2 : (a * 2 ^ k).testBit i = a.testBit (i - k) := by
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hpow,
        ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ hpos]
    have h3 : (a * 2 ^ k + b).testBit i = a.testBit (i - k) := by
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hpow,
        ← Nat.div_div_eq_div_mul, Nat.mul_comm a (2 ^ k), Nat.mul_add_div hpos,
        Nat.div_eq_of_lt hb, Nat.add_zero]
    rw [h1, h2, h3, Bool.or_false]

public theorem readU16Bv_toNat (b0 b1 : UInt8) :
    (readU16Bv b0 b1).toNat = b0.toNat * 256 + b1.toNat := by
  have h0 : b0.toNat < 256 := b0.toBitVec.isLt; have h1 : b1.toNat < 256 := b1.toBitVec.isLt
  have h0' : (BitVec.setWidth 16 b0.toBitVec).toNat = b0.toNat := bv_zext_toNat (by decide) _
  have h1' : (BitVec.setWidth 16 b1.toBitVec).toNat = b1.toNat := bv_zext_toNat (by decide) _
  dsimp only [readU16Bv]
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, h0', h1', Nat.shiftLeft_eq _ 8,
    Nat.mod_eq_of_lt (by omega)]
  exact nat_mul_pow2_or_add b0.toNat b1.toNat 8 h1

public theorem readU24Bv_toNat (b0 b1 b2 : UInt8) :
    (readU24Bv b0 b1 b2).toNat = b0.toNat * 65536 + b1.toNat * 256 + b2.toNat := by
  have h0 : b0.toNat < 256 := b0.toBitVec.isLt; have h1 : b1.toNat < 256 := b1.toBitVec.isLt
  have h2 : b2.toNat < 256 := b2.toBitVec.isLt
  have h0' : (BitVec.setWidth 32 b0.toBitVec).toNat = b0.toNat := bv_zext_toNat (by decide) _
  have h1' : (BitVec.setWidth 32 b1.toBitVec).toNat = b1.toNat := bv_zext_toNat (by decide) _
  have h2' : (BitVec.setWidth 32 b2.toBitVec).toNat = b2.toNat := bv_zext_toNat (by decide) _
  dsimp only [readU24Bv]
  rw [BitVec.toNat_or, BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft,
    h0', h1', h2', Nat.shiftLeft_eq _ 16, Nat.shiftLeft_eq _ 8,
    Nat.mod_eq_of_lt (by omega : b0.toNat * 2 ^ 16 < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : b1.toNat * 2 ^ 8 < 2 ^ 32)]
  have h01 : (b0.toNat * 2 ^ 16) ||| (b1.toNat * 2 ^ 8) = b0.toNat * 65536 + b1.toNat * 256 := by
    simpa [Nat.mul_assoc] using nat_mul_pow2_or_add b0.toNat (b1.toNat * 2 ^ 8) 16 (by omega)
  rw [h01, show b0.toNat * 65536 + b1.toNat * 256 = (b0.toNat * 256 + b1.toNat) * 2 ^ 8 by omega]
  have h012 := nat_mul_pow2_or_add (b0.toNat * 256 + b1.toNat) b2.toNat 8 h2; omega

/-- Spec for static `hs_read_u16(p)` reading big-endian `u16` at `p`. -/
@[expose] public def HsReadU16Spec : Spec [i64] [i16] :=
  fun (p, ()) m Q _ =>
    ∃ (b0 b1 : UInt8) (R : Mem 64 → Prop),
      (Eq ([b0, b1].At p) ⋆ R) m ∧ Q (readU16Bv b0 b1, ()) m

/-- Spec for static `hs_read_u24(p)` reading big-endian `u24` at `p`. -/
@[expose] public def HsReadU24Spec : Spec [i64] [i32] :=
  fun (p, ()) m Q _ =>
    ∃ (b0 b1 b2 : UInt8) (R : Mem 64 → Prop),
      (Eq ([b0, b1, b2].At p) ⋆ R) m ∧ Q (readU24Bv b0 b1 b2, ()) m

private theorem bytes2_to_cells (p : BitVec 64) (b0 b1 : UInt8) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (Eq ([b0, b1].At p) ⋆ R) m) :
    (cell (t := i8) p b0.toBitVec ⋆ cell (t := i8) (p + 1#64) b1.toBitVec ⋆ R) m := by
  have hsp : [b0, b1] = [b0] ++ [b1] := rfl
  rw [hsp, Mem.At_append_sep _ _ p (by simp), List.length_singleton, byte_At_eq_cell_i8,
    byte_At_eq_cell_i8] at hm; fperm hm

private theorem bytes3_to_cells (p : BitVec 64) (b0 b1 b2 : UInt8) (R : Mem 64 → Prop)
    (m : Mem 64) (hm : (Eq ([b0, b1, b2].At p) ⋆ R) m) :
    (cell (t := i8) p b0.toBitVec ⋆ cell (t := i8) (p + 1#64) b1.toBitVec ⋆
      cell (t := i8) (p + 2#64) b2.toBitVec ⋆ R) m := by
  have hsp : [b0, b1, b2] = [b0] ++ ([b1] ++ [b2]) := rfl
  rw [hsp, Mem.At_append_sep _ _ p (by simp), List.length_singleton,
    Mem.At_append_sep _ _ (p + 1#64) (by simp), List.length_singleton,
    show p + 1#64 + 1#64 = p + 2#64 by bv_omega, byte_At_eq_cell_i8, byte_At_eq_cell_i8,
    byte_At_eq_cell_i8] at hm; fperm hm

/-- `hs_read_u16` reads a big-endian `u16` from 2 consecutive bytes (`Func.wpRoInd`). -/
public theorem hs_read_u16_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (p : BitVec 64) (m : Mem 64) (Q : Post [i16]) (X : XPost)
    (hspec : HsReadU16Spec (p, ()) m Q X) :
    Func.wpRoInd ro Γ Ψ hs_read_u16_body (p, ()) m Q X := by
  rcases hspec with ⟨b0, b1, R, hm, hQ⟩; have hcs := bytes2_to_cells p b0 b1 R m hm; clear hm
  dsimp only [Func.wpRoInd, hs_read_u16_body]
  sym =>
    fsteps
    tactic =>
      have heq : BitVec.setWidth 16
          (BitVec.setWidth 32 (BitVec.setWidth 16 b0.toBitVec) <<< ((8 : BitVec 32).toNat % 32) |||
            BitVec.setWidth 32 (BitVec.setWidth 16 b1.toBitVec)) = readU16Bv b0 b1 := by
        apply BitVec.eq_of_toNat_eq; rw [readU16Bv_toNat]
        have h0 : b0.toNat < 256 := b0.toBitVec.isLt; have h1 : b1.toNat < 256 := b1.toBitVec.isLt
        have h8 : (8 : BitVec 32).toNat % 32 = 8 := rfl
        rw [h8, BitVec.toNat_setWidth, BitVec.toNat_or, BitVec.toNat_shiftLeft,
          bv_zext_toNat (by decide : 16 ≤ 32), bv_zext_toNat (by decide : 8 ≤ 16),
          bv_zext_toNat (by decide : 16 ≤ 32), bv_zext_toNat (by decide : 8 ≤ 16),
          UInt8.toNat_toBitVec, UInt8.toNat_toBitVec, Nat.shiftLeft_eq _ 8,
          Nat.mod_eq_of_lt (by omega : b0.toNat * 2 ^ 8 < 2 ^ 32),
          nat_mul_pow2_or_add b0.toNat b1.toNat 8 h1, Nat.mod_eq_of_lt (by omega)]
      rw [heq]; exact hQ

/-- `hs_read_u24` reads a big-endian `u24` from 3 consecutive bytes (`Func.wpRoInd`). -/
public theorem hs_read_u24_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (p : BitVec 64) (m : Mem 64) (Q : Post [i32]) (X : XPost)
    (hspec : HsReadU24Spec (p, ()) m Q X) :
    Func.wpRoInd ro Γ Ψ hs_read_u24_body (p, ()) m Q X := by
  rcases hspec with ⟨b0, b1, b2, R, hm, hQ⟩
  have hcs := bytes3_to_cells p b0 b1 b2 R m hm; clear hm
  dsimp only [Func.wpRoInd, hs_read_u24_body]; sym => fsteps

/-- `is_supported_tls13_cipher(c)` returns `1` iff `Spec.cipherFromId?` succeeds. -/
public theorem is_supported_tls13_cipher_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (cid : BitVec 16) (m : Mem 64) (Q : Post [i32]) (X : XPost)
    (hQ : Q (if (cipherFromId? (UInt16.ofBitVec cid)).isSome then 1#32 else 0#32, ()) m) :
    Func.wpRoInd ro Γ Ψ is_supported_tls13_cipher_body (cid, ()) m Q X := by
  have hiff : (cid = 0x1301#16 ∨ cid = 0x1302#16 ∨ cid = 0x1303#16) ↔
      (cipherFromId? (UInt16.ofBitVec cid)).isSome = true := by
    simp only [cipherFromId?, tlsCipherAes128GcmSha256, tlsCipherAes256GcmSha384,
      tlsCipherChaCha20Poly1305Sha256]
    by_cases h1 : cid = 0x1301#16
    · subst h1; decide
    · by_cases h2 : cid = 0x1302#16
      · subst h2; decide
      · by_cases h3 : cid = 0x1303#16
        · subst h3; decide
        · have hn1 : (UInt16.ofBitVec cid == 0x1301) = false :=
            beq_false_of_ne (fun h => h1 (congrArg UInt16.toBitVec h))
          have hn2 : (UInt16.ofBitVec cid == 0x1302) = false :=
            beq_false_of_ne (fun h => h2 (congrArg UInt16.toBitVec h))
          have hn3 : (UInt16.ofBitVec cid == 0x1303) = false :=
            beq_false_of_ne (fun h => h3 (congrArg UInt16.toBitVec h))
          simp [h1, h2, h3, hn1, hn2, hn3]
  dsimp only [Func.wpRoInd, is_supported_tls13_cipher_body]
  sym =>
    fsteps
    all_goals tactic =>
      have hsub : ∀ v : BitVec 16, BitVec.setWidth 32 cid = BitVec.setWidth 32 v ↔ cid = v :=
        fun v => ⟨fun h => BitVec.eq_of_toNat_eq (by
          have := congrArg BitVec.toNat h
          rwa [bv_zext_toNat (by decide), bv_zext_toNat (by decide)] at this), fun h => h ▸ rfl⟩
      try (
        have hok : (cipherFromId? (UInt16.ofBitVec cid)).isSome = true :=
          hiff.mp (by first | exact Or.inl ((hsub 0x1301#16).mp ‹_›)
                            | exact Or.inr (Or.inl ((hsub 0x1302#16).mp ‹_›))
                            | exact Or.inr (Or.inr ((hsub 0x1303#16).mp ‹_›)))
        simpa [hok] using hQ)
      try (
        have hno : ¬ (cipherFromId? (UInt16.ofBitVec cid)).isSome = true := by
          intro hs; rcases hiff.mpr hs with h1 | h2 | h3
          · exact ‹BitVec.setWidth 32 cid ≠ 0x1301#32› (by subst h1; rfl)
          · exact ‹BitVec.setWidth 32 cid ≠ 0x1302#32› (by subst h2; rfl)
          · exact ‹BitVec.setWidth 32 cid ≠ 0x1303#32› (by subst h3; rfl)
        have hnf : (cipherFromId? (UInt16.ofBitVec cid)).isSome = false := by
          cases h : (cipherFromId? (UInt16.ofBitVec cid)).isSome
          · rfl
          · exact absurd h hno
        simpa [hnf] using hQ)

/-! ## 2. `.data.rel.ro` Method Getters, X.509 Hooks, & Handshake Initialization -/

private theorem fullMod_has_tls13_method :
    bsslTls13FullMod.rodata.any (fun d => d.name == "k_bssl_tls13_method__ro_bytes") = true := by
  t_kernel_rfl

private theorem fullMod_has_x509_method :
    bsslTls13FullMod.rodata.any (fun d => d.name == "k_bssl_x509_method__ro_bytes") = true := by
  t_kernel_rfl

/-- `bssl_tls13_protocol_method()` resolves `.data.rel.ro` `k_bssl_tls13_method__ro_bytes`. -/
public theorem bssl_tls13_protocol_method_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hconf : RoConformsAt bsslTls13FullMod ro) (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (hQ : ∀ mPtr, ro.addr "k_bssl_tls13_method__ro_bytes" = some mPtr → Q (mPtr, ()) m) :
    Func.wpRoInd ro Γ Ψ bssl_tls13_protocol_method_body () m Q X := by
  obtain ⟨mPtr, haddr⟩ := roConformsAt_roAddr_byName hconf fullMod_has_tls13_method
  exact ⟨mPtr, haddr, hQ mPtr haddr⟩

/-- `bssl_default_x509_method()` resolves `.data.rel.ro` `k_bssl_x509_method__ro_bytes`. -/
public theorem bssl_default_x509_method_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hconf : RoConformsAt bsslTls13FullMod ro) (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (hQ : ∀ xPtr, ro.addr "k_bssl_x509_method__ro_bytes" = some xPtr → Q (xPtr, ()) m) :
    Func.wpRoInd ro Γ Ψ bssl_default_x509_method_body () m Q X := by
  obtain ⟨xPtr, haddr⟩ := roConformsAt_roAddr_byName hconf fullMod_has_x509_method
  exact ⟨xPtr, haddr, hQ xPtr haddr⟩

/-- `bssl_x509_check_ca` returns `0` for `NULL`, or `(hs->has_trusted_root != 0) ? 1 : 0`
(`Func.wpRoInd`). -/
public theorem bssl_x509_check_ca_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hsPtr : BitVec 64) (m : Mem 64) (Q : Post [i32]) (X : XPost)
    (hpre : (hsPtr = 0#64 ∧ Q (0#32, ()) m) ∨
      ∃ (hs : SSL_HANDSHAKE) (R : Mem 64 → Prop),
        hsPtr ≠ 0#64 ∧ (Eq (hs.At hsPtr) ⋆ R) m ∧
        Q (if hs.has_trusted_root ≠ 0#8 then 1#32 else 0#32, ()) m) :
    Func.wpRoInd ro Γ Ψ bssl_x509_check_ca_body (hsPtr, ()) m Q X := by
  dsimp only [Func.wpRoInd, bssl_x509_check_ca_body]
  rcases hpre with ⟨rfl, hQ⟩ | ⟨hs, R, hnn, hm, hQ⟩
  · sym => fsteps
  · sym =>
      fsteps
      · tactic =>
          have hne : hs.has_trusted_root ≠ 0#8 := (bv8_zext32_ne_zero _).mp ‹_›
          simpa [hne] using hQ
      · tactic =>
          have hz : hs.has_trusted_root = 0#8 :=
            Classical.byContradiction fun hne =>
              ‹¬¬BitVec.setWidth 32 hs.has_trusted_root = 0#32› ((bv8_zext32_ne_zero _).mpr hne)
          simpa [hz] using hQ

/-- `bssl_x509_cert_clear`, `bssl_x509_cert_free`, and `bssl_x509_session_clear` return `()`
without modifying memory (`Func.wpRoInd`). -/
public theorem bssl_x509_noop_methods_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (p : BitVec 64) (m : Mem 64) (Q : Post []) (X : XPost) (hQ : Q () m) :
    Func.wpRoInd ro Γ Ψ bssl_x509_cert_clear_body (p, ()) m Q X ∧
    Func.wpRoInd ro Γ Ψ bssl_x509_cert_free_body (p, ()) m Q X ∧
    Func.wpRoInd ro Γ Ψ bssl_x509_session_clear_body (p, ()) m Q X := by
  refine ⟨?_, ?_, ?_⟩ <;> (
    dsimp only [Func.wpRoInd, bssl_x509_cert_clear_body, bssl_x509_cert_free_body,
      bssl_x509_session_clear_body]
    sym => fsteps)

/-- `bssl_x509_verify_peer_cert` rejects short Certificate payloads (`len < 10`) with `0`
(`Func.wpRoInd`). -/
public theorem bssl_x509_verify_peer_cert_reject_short_wp (ro : RoState) (Γ : Env)
    (Ψ : CodeSpecEnv) (hsPtr msgPtr len : BitVec 64) (m : Mem 64) (hshort : len.toNat < 10)
    (Q : Post [i32]) (X : XPost) (hQ : Q (0#32, ()) m) :
    Func.wpRoInd ro Γ Ψ bssl_x509_verify_peer_cert_body (hsPtr, msgPtr, len, ()) m Q X := by
  have hult : BitVec.ult len 10#64 = true := by
    simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq]; omega
  dsimp only [Func.wpRoInd, bssl_x509_verify_peer_cert_body]
  sym =>
    fsteps
    all_goals tactic =>
      first | exact hQ | exact absurd hult ‹_›

/-- Canonical TLS 1.3 Certificate entry wire encoding (`u24 len || der || u16 0`). -/
@[expose] public def encodeCertEntry (der : List UInt8) : List UInt8 :=
  encodeU24BE der.length ++ der ++ [0, 0]

/-- Canonical TLS 1.3 Certificate message body (`ctx_len=0 || u24 entries_len || entries`). -/
@[expose] public def encodeCertMsgBody (entries : List (List UInt8)) : List UInt8 :=
  let body := entries.flatMap encodeCertEntry
  [0] ++ encodeU24BE body.length ++ body

/-- Well-formedness predicate for a TLS 1.3 certificate entry list (`1 ≤ n ≤ 16`). -/
@[expose] public def CertChainWf (entries : List (List UInt8)) : Prop :=
  1 ≤ entries.length ∧ entries.length ≤ 16 ∧
  (∀ d ∈ entries, 0 < d.length ∧ d.length < 2 ^ 24) ∧
  6 ≤ (entries.flatMap encodeCertEntry).length ∧
  (entries.flatMap encodeCertEntry).length + 4 < 2 ^ 24

private theorem readU24Bv_encodeU24BE (n : Nat) (hlt : n < 2 ^ 24) :
    readU24Bv (UInt8.ofNat ((n / 65536) % 256)) (UInt8.ofNat ((n / 256) % 256))
      (UInt8.ofNat (n % 256)) = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq
  rw [readU24Bv_toNat]
  simp only [UInt8.toNat_ofNat', Nat.mod_mod, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : n < 2 ^ 32)]
  omega

private theorem certEntry_offset_step (entries : List (List UInt8)) (k : Nat)
    (hk : k < entries.length) :
    let body := entries.flatMap encodeCertEntry
    let off := ((entries.take k).flatMap encodeCertEntry).length
    let d := entries[k]'hk
    (body.drop off).take (encodeCertEntry d).length = encodeCertEntry d ∧
    ((entries.take (k + 1)).flatMap encodeCertEntry).length = off + 3 + d.length + 2 := by
  have hsp : entries = entries.take k ++ entries[k] :: entries.drop (k + 1) := by
    rw [← List.drop_eq_getElem_cons hk, List.take_append_drop]
  have hfm : entries.flatMap encodeCertEntry =
      (entries.take k).flatMap encodeCertEntry ++
        (encodeCertEntry entries[k] ++ (entries.drop (k + 1)).flatMap encodeCertEntry) := by
    have := congrArg (List.flatMap encodeCertEntry) hsp
    simpa only [List.flatMap_append, List.flatMap_cons] using this
  have htk : entries.take (k + 1) = entries.take k ++ [entries[k]] :=
    List.take_succ_eq_append_getElem hk
  refine ⟨?_, ?_⟩
  · rw [hfm, List.drop_left, List.take_left]
  · rw [htk, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.length_append]
    have he : (encodeCertEntry entries[k]).length = 3 + entries[k].length + 2 := by
      simp only [encodeCertEntry, encodeU24BE, List.length_append, List.length_cons,
        List.length_nil]
    omega

/-- First-order single-block loop induction rule for `wpRoInd` (zero higher-order unification). -/
public theorem wpRoInd_group1 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs ts : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64}
    {bodies : Tup Cont [ts] → Blocks Val Cont rs [ts]}
    {entry : Tup Cont [ts] → Expr Val Cont rs}
    (Inv : Nat → Tup Val ts → Mem 64 → Prop)
    (hbody : ∀ (J : Cont ts) n xs m, (∀ n' ys m', n' < n → Inv n' ys m' → J ys m') →
      Inv n xs m → wpRoInd ro Γ Ψ Q X ((bodies (J, ())).get .here xs) m)
    (hentry : ∀ J : Cont ts, (∀ n xs m, Inv n xs m → J xs m) →
      wpRoInd ro Γ Ψ Q X (entry (J, ())) m) :
    wpRoInd ro Γ Ψ Q X (.group bodies entry) m := by
  dsimp only [wpRoInd]; intro ⟨J, ⟨⟩⟩ hc; apply hentry; intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
      intro xs m hI
      have hb := hbody J n xs m (fun n' ys m' hlt => ih n' hlt ys m') hI
      cases h : bodies (J, ()) with
      | cons b bs =>
        rw [h] at hc hb
        exact hc.1 xs m hb

private theorem certEntry_length (d : List UInt8) :
    (encodeCertEntry d).length = 3 + d.length + 2 := by
  simp only [encodeCertEntry, encodeU24BE, List.length_append, List.length_cons, List.length_nil]

private theorem certMsg_entry_slices (entries : List (List UInt8)) (k : Nat)
    (hk : k < entries.length) :
    let msg := encodeCertMsgBody entries
    let off := ((entries.take k).flatMap encodeCertEntry).length
    let d := entries[k]'hk
    4 + off + 3 + d.length + 2 ≤ msg.length ∧
    (msg.drop (4 + off)).take 3 = encodeU24BE d.length ∧
    (msg.drop (4 + off + 3)).take d.length = d ∧
    (msg.drop (4 + off + 3 + d.length)).take 2 = [0, 0] := by
  obtain ⟨hslice, hstepLen⟩ := certEntry_offset_step entries k hk
  dsimp only at hslice hstepLen ⊢
  have hdropMsg : ∀ n,
      (encodeCertMsgBody entries).drop (4 + n) = (entries.flatMap encodeCertEntry).drop n := by
    intro n
    simp only [encodeCertMsgBody]
    have h4 : ([0] ++ encodeU24BE (entries.flatMap encodeCertEntry).length).length = 4 := by
      simp [encodeU24BE]
    rw [List.drop_append, List.drop_of_length_le (by omega), List.nil_append, h4,
      Nat.add_sub_cancel_left]
  have hmsgLen : (encodeCertMsgBody entries).length =
      4 + (entries.flatMap encodeCertEntry).length := by
    simp only [encodeCertMsgBody, encodeU24BE, List.length_append, List.length_cons,
      List.length_nil]
  have hoffLe : ((entries.take k).flatMap encodeCertEntry).length + 3 + entries[k].length + 2 ≤
      (entries.flatMap encodeCertEntry).length := by
    have h3 : (entries.take (k + 1)).flatMap encodeCertEntry ++
        (entries.drop (k + 1)).flatMap encodeCertEntry = entries.flatMap encodeCertEntry := by
      rw [← List.flatMap_append, List.take_append_drop]
    have h4 := congrArg List.length h3
    rw [List.length_append] at h4
    omega
  have helen : (encodeCertEntry entries[k]).length = 3 + entries[k].length + 2 :=
    certEntry_length entries[k]
  refine ⟨by omega, ?_, ?_, ?_⟩
  · rw [hdropMsg]; have htk := congrArg (List.take 3) hslice
    rw [List.take_take, Nat.min_eq_left (by omega)] at htk; rw [htk]
    simp only [encodeCertEntry, encodeU24BE, List.cons_append, List.nil_append,
      List.take_succ_cons, List.take_zero]
  · rw [show 4 + ((entries.take k).flatMap encodeCertEntry).length + 3 =
        4 + (((entries.take k).flatMap encodeCertEntry).length + 3) by omega, hdropMsg]
    have h1 := congrArg (fun l => (l.drop 3).take entries[k].length) hslice
    simp only [List.drop_take, List.drop_drop, List.take_take] at h1
    rw [Nat.min_eq_left (by omega)] at h1; rw [h1]
    simp only [encodeCertEntry, encodeU24BE, List.cons_append, List.nil_append,
      List.drop_succ_cons, List.drop_zero, List.take_left]
  · rw [show 4 + ((entries.take k).flatMap encodeCertEntry).length + 3 + entries[k].length =
        4 + (((entries.take k).flatMap encodeCertEntry).length + (3 + entries[k].length)) by omega,
      hdropMsg]
    have h1 := congrArg (List.drop (3 + entries[k].length)) hslice
    rw [List.drop_take, List.drop_drop,
      show (encodeCertEntry entries[k]).length - (3 + entries[k].length) = 2 by omega] at h1
    rw [h1]
    have hpre : (encodeU24BE entries[k].length ++ entries[k]).length = 3 + entries[k].length := by
      simp [encodeU24BE]; omega
    simp only [encodeCertEntry]
    rw [List.drop_append, List.drop_of_length_le (by omega), List.nil_append, hpre, Nat.sub_self,
      List.drop_zero]

private theorem verifyChainRev_take_succ (entries : List (List UInt8)) (target : Nat)
    (ht : target < entries.length) (curPk leafPk : List UInt8)
    (h : verifyChainRev (entries.take (target + 1)).reverse curPk = some leafPk) :
    if target = 0 then verifyEd25519CertDer (entries[0]'(by omega)) curPk false = some leafPk
    else ∃ nextPk, verifyEd25519CertDer (entries[target]'ht) curPk true = some nextPk ∧
        verifyChainRev (entries.take target).reverse nextPk = some leafPk := by
  have hrev : (entries.take (target + 1)).reverse =
      entries[target]'ht :: (entries.take target).reverse := by
    rw [List.take_succ_eq_append_getElem ht, List.reverse_append, List.reverse_singleton,
      List.singleton_append]
  rw [hrev] at h
  cases target with
  | zero => simpa [verifyChainRev] using h
  | succ t =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    have hne : (entries.take (t + 1)).reverse ≠ [] := by
      intro he; have := congrArg List.length he
      simp only [List.length_reverse, List.length_take, List.length_nil] at this; omega
    cases hr : (entries.take (t + 1)).reverse with
    | nil => exact absurd hr hne
    | cons c2 rest =>
      rw [hr] at h; dsimp only [verifyChainRev] at h
      cases hv : verifyEd25519CertDer (entries[t + 1]'ht) curPk true with
      | none => simp [hv] at h
      | some nextPk => simp only [hv] at h; exact ⟨nextPk, rfl, h⟩

private theorem wpRoInd_name_stack2 (s1 s2 : Nat) {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs : List Ty} {Q : Post rs} {X : XPost} {p1 p2 : BitVec 64} {e : Expr Val Cont rs}
    {m : Mem 64}
    (h : ∀ (q1 q2 : BitVec 64) (mCur : Mem 64), q1 = p1 → q2 = p2 → mCur = m →
      wpRoInd ro Γ Ψ
        (fun r mo => ∃ m', (Eq m' ⋆ region q2 s2) mo ∧
          (fun r mo => ∃ m', (Eq m' ⋆ region q1 s1) mo ∧ Q r m') r m')
        (fun f cs xs => (fun f cs xs => X f cs xs ⋆ region q1 s1) f cs xs ⋆ region q2 s2)
        e mCur) :
    wpRoInd ro Γ Ψ
      (fun r mo => ∃ m', (Eq m' ⋆ region p2 s2) mo ∧
        (fun r mo => ∃ m', (Eq m' ⋆ region p1 s1) mo ∧ Q r m') r m')
      (fun f cs xs => (fun f cs xs => X f cs xs ⋆ region p1 s1) f cs xs ⋆ region p2 s2)
      e m :=
  h p1 p2 m rfl rfl rfl

private theorem x509_finish_stack2 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {Q : Post [i32]} {X : XPost} {curPtr nextPtr : BitVec 64} {mOut : Mem 64}
    {P : Mem 64 → Prop} {done1 : Cont [i32]}
    (hdone1 : ∀ (res : Tup Val [i32]) (mo : Mem 64),
      (∃ m', (Eq m' ⋆ region curPtr 32) mo ∧
        wpRoInd ro Γ Ψ Q X (.ret (Arg.var res.1, ())) m') →
      done1 res mo)
    (hm : ((P ⋆ Eq ((List.replicate 32 0).At curPtr)) ⋆
      Eq ((List.replicate 32 0).At nextPtr)) mOut)
    (hQ : ∀ mBase, P mBase → Q (1#32, ()) mBase) :
    ∃ m', (Eq m' ⋆ region nextPtr 32) mOut ∧
      wpRoInd ro Γ Ψ (fun r mo' => ∃ m'', (Eq m'' ⋆ region curPtr 32) mo' ∧ Q r m'')
        (fun f cs xs => X f cs xs ⋆ region curPtr 32)
        (.jump done1 (Arg.var 1, ())) m' := by
  obtain ⟨m12, mNxt, hu2, hd2, hm12, hNxt⟩ := sep_iff.mp hm
  obtain ⟨mBase, mCur, hu1, hd1, hmBase, hCur⟩ := sep_iff.mp hm12
  refine ⟨m12, sep_iff.mpr ⟨m12, mNxt, hu2, hd2, rfl,
    ⟨List.replicate 32 0, List.length_replicate, hNxt.symm⟩⟩, ?_⟩
  dsimp only [wpRoInd]
  exact hdone1 (1#32, ()) m12
    ⟨mBase, sep_iff.mpr ⟨mBase, mCur, hu1, hd1, rfl,
      ⟨List.replicate 32 0, List.length_replicate, hCur.symm⟩⟩, hQ mBase hmBase⟩

private theorem x509_copy_next_pk {ro : RoState} {Γ : Env}
    (hMcpy : ∀ xs m P E, MemcpySpec ro xs m P E →
      Γ "bssl_memcpy_u8" [i64, i64, i64] [] xs m P E)
    {curPtr nextPtr : BitVec 64} {curPk nextPk : List UInt8} {Rrest : Mem 64 → Prop}
    (hcurL : curPk.length = 32) (hnpL : nextPk.length = 32) :
    ∀ (xs : Tup Val [i64, i64, i64]) mV P E,
      (xs.1 = curPtr ∧ xs.2.1 = nextPtr ∧ xs.2.2.1 = 32 ∧
        (Eq (curPk.At curPtr) ⋆ Eq (nextPk.At nextPtr) ⋆ Rrest) mV ∧
        ∀ m', (Eq (nextPk.At curPtr) ⋆ Eq (nextPk.At nextPtr) ⋆ Rrest) m' → P () m') →
      Γ "bssl_memcpy_u8" [i64, i64, i64] [] xs mV P E := by
  rintro ⟨dst, src, n, ⟨⟩⟩ mV P E ⟨rfl, rfl, rfl, hmV, hP⟩
  exact hMcpy _ _ _ _ ⟨curPk, nextPk, Eq (nextPk.At src) ⋆ Rrest, hcurL, hnpL, by decide,
    by fperm hmV, Or.inl (fun mR hmR => ⟨Rrest, by fperm hmR⟩),
    fun m' hm' => hP m' (by fperm hm')⟩

private theorem x509_call_ver_der {Γ : Env} (reqCa : Bool) (fnNm : Sym)
    (hVer : ∀ xs m P E, X509VerifyDerSpec reqCa xs m P E →
      Γ fnNm [i64, i64, i64, i64] [i32] xs m P E)
    {msgPtr curPtr nextPtr : BitVec 64} {entries : List (List UInt8)} {target : Nat}
    (htLt : target < entries.length) {curPk nxtPk nextPk : List UInt8}
    {Rrest : Mem 64 → Prop} {mO : Mem 64}
    (hmsgMax : (encodeCertMsgBody entries).length < 2 ^ 64)
    (hcurL : curPk.length = 32) (hnxtL : nxtPk.length = 32)
    (hver : verifyEd25519CertDer (entries[target]'htLt) curPk reqCa = some nextPk)
    (hmO : (Eq (curPk.At curPtr) ⋆ Eq (nxtPk.At nextPtr) ⋆
      Eq ((encodeCertMsgBody entries).At msgPtr) ⋆ Rrest) mO) :
    let offT := ((entries.take target).flatMap encodeCertEntry).length
    let dT := entries[target]'htLt
    ∀ (xs : Tup Val [i64, i64, i64, i64]) P E,
      (xs.1 = msgPtr + BitVec.ofNat 64 (4 + offT + 3) ∧
        xs.2.1 = BitVec.ofNat 64 dT.length ∧
        xs.2.2.1 = curPtr ∧ xs.2.2.2.1 = nextPtr ∧
        ∀ m', (Eq (curPk.At curPtr) ⋆ Eq (nextPk.At nextPtr) ⋆
          Eq ((encodeCertMsgBody entries).At msgPtr) ⋆ Rrest) m' → P (1#32, ()) m') →
      Γ fnNm [i64, i64, i64, i64] [i32] xs mO P E := by
  dsimp only
  rintro ⟨cptr, clen, cpk, npk, ⟨⟩⟩ P E ⟨rfl, rfl, rfl, rfl, hP⟩
  let msg := encodeCertMsgBody entries
  let offT := ((entries.take target).flatMap encodeCertEntry).length
  let dT := entries[target]'htLt
  obtain ⟨hfitT, _, hderSlice, _⟩ := certMsg_entry_slices entries target htLt
  have hfitTMsg : 4 + offT + 3 + dT.length ≤ msg.length := by
    have : 4 + offT + 3 + dT.length + 2 ≤ msg.length := hfitT; omega
  have hmsgLenEq : msg.length = (encodeCertMsgBody entries).length := rfl
  have hdLt64 : dT.length < 2 ^ 64 := by omega
  have hfDer := sep_slice_focus msgPtr msg msg.length (4 + offT + 3) dT.length
    (Eq (curPk.At cpk) ⋆ Eq (nxtPk.At npk) ⋆ Rrest) mO rfl hfitTMsg hmsgMax (by fperm hmO)
  rw [hderSlice] at hfDer
  refine hVer _ _ _ _ ⟨dT, curPk, nxtPk,
    Eq ((msg.drop (4 + offT + 3 + dT.length)).At
        (msgPtr + BitVec.ofNat 64 (4 + offT + 3) + BitVec.ofNat 64 dT.length)) ⋆
      (Eq ((msg.take (4 + offT + 3)).At msgPtr) ⋆ Rrest),
    by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdLt64],
    by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdLt64]; exact hdLt64,
    hcurL, hnxtL, by fperm hfDer, ?_⟩
  rw [hver]
  intro m' hm'
  have hrep := sep_slice_repack msgPtr msg dT msg msg.length (4 + offT + 3) dT.length
    (Eq (curPk.At cpk) ⋆ Eq (nextPk.At npk) ⋆ Rrest) m' rfl rfl hfitTMsg hmsgMax
    (by have h2 := List.take_append_drop dT.length (msg.drop (4 + offT + 3))
        rw [hderSlice, List.drop_drop] at h2
        rw [List.append_assoc, h2, List.take_append_drop])
    (by fperm hm')
  exact hP m' (by fperm hrep)

private theorem x509_mkU24E {Γ : Env}
    (hU24 : ∀ xs m P E, HsReadU24Spec xs m P E → Γ "hs_read_u24" [i64] [i32] xs m P E)
    {msgPtr : BitVec 64} {entries : List (List UInt8)}
    (hwf : CertChainWf entries) (k : Nat) (hk : k < entries.length)
    (a : BitVec 64) (m1 : Mem 64) (R1 : Mem 64 → Prop) (P : Post [i32]) (E : XPost)
    (ha : a = msgPtr + BitVec.ofNat 64 (4 + ((entries.take k).flatMap encodeCertEntry).length))
    (hm1 : (Eq ((encodeCertMsgBody entries).At msgPtr) ⋆ R1) m1)
    (hP : P (BitVec.ofNat 32 (entries[k]'hk).length, ()) m1) :
    Γ "hs_read_u24" [i64] [i32] (a, ()) m1 P E := by
  subst ha
  obtain ⟨_, _, hders, _, hbodyMax⟩ := hwf
  obtain ⟨hfitE, hclenSlice, _, _⟩ := certMsg_entry_slices entries k hk
  obtain ⟨_, hdMax⟩ := hders (entries[k]'hk) (List.getElem_mem hk)
  have hmsgLen : (encodeCertMsgBody entries).length =
      4 + (entries.flatMap encodeCertEntry).length := by
    simp only [encodeCertMsgBody, encodeU24BE, List.length_append, List.length_cons,
      List.length_nil]
  have hfitMsg : 4 + ((entries.take k).flatMap encodeCertEntry).length + 3 ≤
      (encodeCertMsgBody entries).length := by
    have : 4 + ((entries.take k).flatMap encodeCertEntry).length + 3 +
      (entries[k]'hk).length + 2 ≤ (encodeCertMsgBody entries).length := hfitE
    omega
  have hf := sep_slice_focus msgPtr (encodeCertMsgBody entries) (encodeCertMsgBody entries).length
    (4 + ((entries.take k).flatMap encodeCertEntry).length) 3 R1 m1 rfl hfitMsg (by omega) hm1
  rw [hclenSlice] at hf
  refine hU24 _ _ _ _ ⟨UInt8.ofNat (((entries[k]'hk).length / 65536) % 256),
    UInt8.ofNat (((entries[k]'hk).length / 256) % 256),
    UInt8.ofNat ((entries[k]'hk).length % 256), _, by fperm hf, ?_⟩
  rwa [readU24Bv_encodeU24BE (entries[k]'hk).length hdMax]

private theorem x509_mkU16E {Γ : Env}
    (hU16 : ∀ xs m P E, HsReadU16Spec xs m P E → Γ "hs_read_u16" [i64] [i16] xs m P E)
    {msgPtr : BitVec 64} {entries : List (List UInt8)}
    (hwf : CertChainWf entries) (k : Nat) (hk : k < entries.length)
    (a : BitVec 64) (m1 : Mem 64) (R1 : Mem 64 → Prop) (P : Post [i16]) (E : XPost)
    (ha : a = msgPtr + BitVec.ofNat 64
      (4 + ((entries.take k).flatMap encodeCertEntry).length + 3 + (entries[k]'hk).length))
    (hm1 : (Eq ((encodeCertMsgBody entries).At msgPtr) ⋆ R1) m1)
    (hP : P (0#16, ()) m1) :
    Γ "hs_read_u16" [i64] [i16] (a, ()) m1 P E := by
  subst ha
  obtain ⟨_, _, _, _, hbodyMax⟩ := hwf
  obtain ⟨hfitE, _, _, helenSlice⟩ := certMsg_entry_slices entries k hk
  have hmsgLen : (encodeCertMsgBody entries).length =
      4 + (entries.flatMap encodeCertEntry).length := by
    simp only [encodeCertMsgBody, encodeU24BE, List.length_append, List.length_cons,
      List.length_nil]
  have hfitMsg : 4 + ((entries.take k).flatMap encodeCertEntry).length + 3 +
      (entries[k]'hk).length + 2 ≤ (encodeCertMsgBody entries).length := hfitE
  have hf := sep_slice_focus msgPtr (encodeCertMsgBody entries) (encodeCertMsgBody entries).length
    (4 + ((entries.take k).flatMap encodeCertEntry).length + 3 + (entries[k]'hk).length) 2
    R1 m1 rfl hfitMsg (by omega) hm1
  rw [helenSlice] at hf
  exact hU16 _ _ _ _ ⟨0, 0, _, by fperm hf, hP⟩

private theorem x509_copy_root_pk {ro : RoState} {Γ : Env}
    (hMcpy : ∀ xs m P E, MemcpySpec ro xs m P E →
      Γ "bssl_memcpy_u8" [i64, i64, i64] [] xs m P E)
    {hsPtr curPtr : BitVec 64} {hs1 : SSL_HANDSHAKE} {c0 : List UInt8}
    {Rrest : Mem 64 → Prop} {mCur : Mem 64}
    (hc0 : c0.length = 32)
    (hmS : (Eq (c0.At curPtr) ⋆ Eq (hs1.At hsPtr) ⋆ Rrest) mCur) :
    ∀ (xs : Tup Val [i64, i64, i64]) P E,
      (xs.1 = curPtr ∧ xs.2.1 = hsPtr + 2248#64 ∧ xs.2.2.1 = 32 ∧
        ∀ m', (Eq ((c0ArrToByteList hs1.trusted_root_pubkey).At curPtr) ⋆
          Eq (hs1.At hsPtr) ⋆ Rrest) m' → P () m') →
      Γ "bssl_memcpy_u8" [i64, i64, i64] [] xs mCur P E := by
  rintro ⟨dst, src, n, ⟨⟩⟩ P E ⟨rfl, rfl, rfl, hP⟩
  refine hMcpy _ _ _ _ ⟨c0, c0ArrToByteList hs1.trusted_root_pubkey, Eq (hs1.At hsPtr) ⋆ Rrest,
    hc0, c0ArrToByteList_length _, by decide, by fperm hmS,
    Or.inl (fun mR hmR => by
      have hf := sep_slice_focus hsPtr hs1.toBytes 2752 2248 32 Rrest mR
        (SSL_HANDSHAKE.toBytes_length hs1) (by decide) (by decide) hmR
      rw [SSL_HANDSHAKE.slice_trusted_root_pubkey] at hf; exact ⟨_, hf⟩),
    fun m' hm' => hP m' (by fperm hm')⟩

private theorem x509_copy_leaf_pk {ro : RoState} {Γ : Env}
    (hMcpy : ∀ xs m P E, MemcpySpec ro xs m P E →
      Γ "bssl_memcpy_u8" [i64, i64, i64] [] xs m P E)
    {hsPtr curPtr : BitVec 64} {hs1 : SSL_HANDSHAKE} {leafPk : List UInt8}
    (hleafLen : leafPk.length = 32) {Rrest : Mem 64 → Prop} {mO : Mem 64}
    (hmO : (Eq (leafPk.At curPtr) ⋆ Eq (hs1.At hsPtr) ⋆ Rrest) mO) :
    ∀ (xs : Tup Val [i64, i64, i64]) P E,
      (xs.1 = hsPtr + 2200#64 ∧ xs.2.1 = curPtr ∧ xs.2.2.1 = 32 ∧
        ∀ m', (Eq (leafPk.At curPtr) ⋆
          Eq ((hs1.set_peer_pubkey (bytesToC0Arr 32 leafPk hleafLen)).At hsPtr) ⋆
          Rrest) m' → P () m') →
      Γ "bssl_memcpy_u8" [i64, i64, i64] [] xs mO P E := by
  rintro ⟨dst, src, n, ⟨⟩⟩ P E ⟨rfl, rfl, rfl, hP⟩
  have hf := sep_slice_focus hsPtr hs1.toBytes 2752 2200 32 (Eq (leafPk.At src) ⋆ Rrest) mO
    (SSL_HANDSHAKE.toBytes_length hs1) (by decide) (by decide) (by fperm hmO)
  rw [SSL_HANDSHAKE.slice_peer_pubkey] at hf
  refine hMcpy _ _ _ _ ⟨c0ArrToByteList hs1.peer_pubkey, leafPk,
    Eq ((hs1.toBytes.drop (2200 + 32)).At (hsPtr + 2200#64 + 32#64)) ⋆
      (Eq ((hs1.toBytes.take 2200).At hsPtr) ⋆ (Eq (leafPk.At src) ⋆ Rrest)),
    c0ArrToByteList_length _, hleafLen, by decide, hf,
    Or.inl (fun mR hmR =>
      ⟨Eq ((hs1.toBytes.drop (2200 + 32)).At (hsPtr + 2200#64 + 32#64)) ⋆
        Eq ((hs1.toBytes.take 2200).At hsPtr) ⋆ Rrest, by fperm hmR⟩),
    fun m' hm' => hP m' ?_⟩
  have hrep := sep_slice_repack hsPtr hs1.toBytes leafPk
    (hs1.set_peer_pubkey (bytesToC0Arr 32 leafPk hleafLen)).toBytes 2752 2200 32
    (Eq (leafPk.At src) ⋆ Rrest) m' (SSL_HANDSHAKE.toBytes_length hs1) hleafLen
    (by decide) (by decide)
    (by have h := SSL_HANDSHAKE.set_peer_pubkey_toBytes hs1 (bytesToC0Arr 32 leafPk hleafLen)
        rwa [c0ArrToBytes_bytesToC0Arr] at h) (by fperm hm')
  fperm hrep

private theorem x509_merge_stack {curPtr nextPtr : BitVec 64} {mL m4 mCur : Mem 64}
    {P : Mem 64 → Prop} {c0 n0 : List UInt8}
    (hNm : (Eq m4 ⋆ bytes nextPtr n0) mCur) (hCm : (Eq mL ⋆ bytes curPtr c0) m4) (hmL : P mL) :
    (Eq (c0.At curPtr) ⋆ Eq (n0.At nextPtr) ⋆ P) mCur := by
  obtain ⟨_, mN, huN, hdN, rfl, hNb⟩ := sep_iff.mp hNm
  obtain ⟨_, mC, huC, hdC, rfl, hCb⟩ := sep_iff.mp hCm
  have h1 : (P ⋆ Eq (c0.At curPtr)) m4 := sep_iff.mpr ⟨mL, mC, huC, hdC, hmL, hCb⟩
  have h2 : ((P ⋆ Eq (c0.At curPtr)) ⋆ Eq (n0.At nextPtr)) mCur :=
    sep_iff.mpr ⟨m4, mN, huN, hdN, h1, hNb⟩
  fperm h2

private theorem x509_zero_peer_pk {Γ : Env}
    (hZero : ∀ xs m P E, MemzeroSpec xs m P E → Γ "bssl_memzero_u8" [i64, i64] [] xs m P E)
    {hsPtr : BitVec 64} {hs1 : SSL_HANDSHAKE} {Rrest : Mem 64 → Prop} {mL : Mem 64}
    (hmL : (Eq (hs1.At hsPtr) ⋆ Rrest) mL) :
    ∀ (dst n : BitVec 64) P E, dst = hsPtr + 2200#64 → n = 32 →
      (∀ m', (Eq ((hs1.set_peer_pubkey (c0ArrZero 32)).At hsPtr) ⋆ Rrest) m' → P () m') →
      Γ "bssl_memzero_u8" [i64, i64] [] (dst, n, ()) mL P E := by
  rintro _ _ P E rfl rfl hP
  have hf := sep_slice_focus hsPtr hs1.toBytes 2752 2200 32 Rrest mL
    (SSL_HANDSHAKE.toBytes_length hs1) (by decide) (by decide) hmL
  rw [SSL_HANDSHAKE.slice_peer_pubkey] at hf
  refine hZero _ _ _ _ ⟨c0ArrToByteList hs1.peer_pubkey, _, c0ArrToByteList_length _,
    by decide, by fperm hf, fun m' hm' => hP m' ?_⟩
  have hrep := sep_slice_repack hsPtr hs1.toBytes (List.replicate 32 0)
    (hs1.set_peer_pubkey (c0ArrZero 32)).toBytes 2752 2200 32 Rrest m'
    (SSL_HANDSHAKE.toBytes_length hs1) List.length_replicate (by decide) (by decide)
    (by have h := SSL_HANDSHAKE.set_peer_pubkey_toBytes hs1 (c0ArrZero 32)
        rwa [c0ArrToBytes_c0ArrZero] at h) (by fperm hm')
  fperm hrep

private theorem x509_zero32 {Γ : Env}
    (hZero : ∀ xs m P E, MemzeroSpec xs m P E → Γ "bssl_memzero_u8" [i64, i64] [] xs m P E) :
    ∀ (xs : Tup Val [i64, i64]) mZ P E,
      (xs.2.1 = 32 ∧ ∃ (bs : List UInt8) (Rb : Mem 64 → Prop),
        bs.length = 32 ∧ (Eq (bs.At xs.1) ⋆ Rb) mZ ∧
        ∀ m', (Eq ((List.replicate 32 0).At xs.1) ⋆ Rb) m' → P () m') →
      Γ "bssl_memzero_u8" [i64, i64] [] xs mZ P E := by
  rintro ⟨p, n, ⟨⟩⟩ mZ P E ⟨rfl, bs, Rb, hbs, hmZ, hP⟩
  exact hZero _ _ _ _ ⟨bs, Rb, hbs, by decide, hmZ, hP⟩

set_option maxHeartbeats 400000 in
/-- Unified post-scan core for `bssl_x509_verify_peer_cert`: covers both `has_trusted_root = 0`
(no-root rejection + `peer_pubkey` zeroization) and `has_trusted_root ≠ 0` (full trusted-CA chain
verification refining `Spec.verifyEd25519CertChain`). -/
private theorem bssl_x509_verify_peer_cert_core_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hU16 : ∀ xs m P E, HsReadU16Spec xs m P E → Γ "hs_read_u16" [i64] [i16] xs m P E)
    (hU24 : ∀ xs m P E, HsReadU24Spec xs m P E → Γ "hs_read_u24" [i64] [i32] xs m P E)
    (hZero : ∀ xs m P E, MemzeroSpec xs m P E → Γ "bssl_memzero_u8" [i64, i64] [] xs m P E)
    (hsPtr msgPtr : BitVec 64) (hs : SSL_HANDSHAKE) (entries : List (List UInt8))
    (R : Mem 64 → Prop) (m : Mem 64) (hhs : hsPtr ≠ 0#64) (hmsg : msgPtr ≠ 0#64)
    (hwf : CertChainWf entries)
    (hm : (Eq (hs.At hsPtr) ⋆ Eq ((encodeCertMsgBody entries).At msgPtr) ⋆ R) m)
    (Q : Post [i32]) (X : XPost)
    (hBranch :
      (hs.has_trusted_root = 0#8 ∧ ∀ m',
        let hs' := ((hs.set_cert_verified 0#8).set_peer_pubkey (c0ArrZero 32)).set_last_alert 48#32
        (Eq (hs'.At hsPtr) ⋆ Eq ((encodeCertMsgBody entries).At msgPtr) ⋆ R) m' → Q (0#32, ()) m') ∨
      (hs.has_trusted_root ≠ 0#8 ∧
        (∀ xs m P E, MemcpySpec ro xs m P E → Γ "bssl_memcpy_u8" [i64, i64, i64] [] xs m P E) ∧
        (∀ xs m P E, X509VerifyDerSpec false xs m P E →
          Γ "bssl_x509_verify_ed25519_der" [i64, i64, i64, i64] [i32] xs m P E) ∧
        (∀ xs m P E, X509VerifyDerSpec true xs m P E →
          Γ "bssl_x509_verify_ed25519_ca_der" [i64, i64, i64, i64] [i32] xs m P E) ∧
        ∃ leafPk,
          verifyEd25519CertChain entries (c0ArrToByteList hs.trusted_root_pubkey) = some leafPk ∧
          ∀ m', (hleaf : leafPk.length = 32) →
            let hs' := ((hs.set_peer_pubkey (bytesToC0Arr 32 leafPk hleaf)).set_last_alert
              0#32).set_cert_verified 1#8
            (Eq (hs'.At hsPtr) ⋆ Eq ((encodeCertMsgBody entries).At msgPtr) ⋆ R) m' →
            Q (1#32, ()) m')) :
    Func.wpRoInd ro Γ Ψ bssl_x509_verify_peer_cert_body
      (hsPtr, msgPtr, BitVec.ofNat 64 (encodeCertMsgBody entries).length, ()) m Q X := by
  let msg := encodeCertMsgBody entries
  let body := entries.flatMap encodeCertEntry
  have hbodyDef : body.length = (entries.flatMap encodeCertEntry).length := rfl
  have hbodyLen : msg.length = 4 + body.length := by
    simp only [msg, body, encodeCertMsgBody, encodeU24BE, List.length_append, List.length_cons,
      List.length_nil]
  obtain ⟨hcnt1, hcnt16, hders, hbody6, hbodyMax⟩ := hwf
  have hmsgLenGe : 10 ≤ msg.length := by omega
  have hmsgMax : msg.length < 2 ^ 64 := by omega
  have hlenNat : (BitVec.ofNat 64 msg.length).toNat = msg.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmsgMax]
  have hmsg0 : BitVec.ofInt 8 (Int.ofBytes (List.take 1 msg)) = 0#8 :=
    FC.ofInt_ofBytes_singleton 0
  have hmsg1 : (msg.drop 1).take 3 = encodeU24BE body.length := by
    simp [msg, body, encodeCertMsgBody, encodeU24BE]
  let hs1 := (hs.set_cert_verified 0#8).set_last_alert 50#32
  have hU24_1 : ∀ (a : BitVec 64) m1 P E, a = msgPtr + 1#64 →
      (Eq (hs1.At hsPtr) ⋆ Eq (msg.At msgPtr) ⋆ R) m1 →
      P (BitVec.ofNat 32 body.length, ()) m1 → Γ "hs_read_u24" [i64] [i32] (a, ()) m1 P E := by
    intro a m1 P E ha hm1 hP; subst ha
    have hf := sep_slice_focus msgPtr msg msg.length 1 3 (Eq (hs1.At hsPtr) ⋆ R) m1
      rfl (by omega) hmsgMax (by fperm hm1)
    rw [hmsg1] at hf
    refine hU24 _ _ _ _ ⟨UInt8.ofNat ((body.length / 65536) % 256),
      UInt8.ofNat ((body.length / 256) % 256), UInt8.ofNat (body.length % 256), _, by fperm hf, ?_⟩
    rwa [readU24Bv_encodeU24BE body.length (by omega)]
  have hposEq : (4 : BitVec 64) + BitVec.setWidth 64 (BitVec.ofNat 32 body.length) =
      BitVec.ofNat 64 msg.length := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, bv_zext_toNat (by decide : 32 ≤ 64), BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : body.length < 2 ^ 32),
      Nat.mod_eq_of_lt hmsgMax]
    change (4 + body.length) % 2 ^ 64 = msg.length; rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hge5 : ¬ (BitVec.setWidth 64 (BitVec.ofNat 32 body.length)).toNat < 5 := by
    rw [bv_zext_toNat (by decide : 32 ≤ 64), BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : body.length < 2 ^ 32)]; omega
  have hwf' : CertChainWf entries := ⟨hcnt1, hcnt16, hders, hbody6, hbodyMax⟩
  dsimp only [Func.wpRoInd, bssl_x509_verify_peer_cert_body]
  sym =>
    fsteps_nogrp
    fcall! hU24_1
    · ftactic => fperm
    fsteps_nogrp
    ftactic =>
      refine wpRoInd_group1
        (fun n (xs : Tup Val [i64, i64]) mL =>
          ∃ k, k ≤ entries.length ∧ n = entries.length - k ∧
            xs = (BitVec.ofNat 64 (4 + ((entries.take k).flatMap encodeCertEntry).length),
                  BitVec.ofNat 64 k, ()) ∧ (Eq (hs1.At hsPtr) ⋆ Eq (msg.At msgPtr) ⋆ R) mL)
        (fun J n xs mL hIH hInv => ?_) (fun J hJ => ?_)
      · rcases hInv with ⟨k, hkle, rfl, rfl, hmL⟩
        dsimp only [Blocks.get_here]
        by_cases hklt : k < entries.length
        · obtain ⟨_, hstepLen⟩ := certEntry_offset_step entries k hklt
          obtain ⟨hfitE, _, _, _⟩ := certMsg_entry_slices entries k hklt
          let off := ((entries.take k).flatMap encodeCertEntry).length
          let d := entries[k]'hklt
          obtain ⟨hdPos, hdMax⟩ := hders d (List.getElem_mem hklt)
          have hfitMsg : 4 + off + 3 + d.length + 2 ≤ msg.length := hfitE
          have hstepLen' : ((entries.take (k + 1)).flatMap encodeCertEntry).length =
              off + 3 + d.length + 2 := hstepLen
          have hdZext : BitVec.setWidth 64 (BitVec.ofNat 32 d.length) = BitVec.ofNat 64 d.length :=
            BitVec.eq_of_toNat_eq (by
              rw [bv_zext_toNat (by decide), BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)])
          have hlt0 : (BitVec.ofNat 64 (4 + off)).toNat < (BitVec.ofNat 64 msg.length).toNat := by
            rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_of_lt hmsgMax]; omega
          have hle3 : (BitVec.ofNat 64 (4 + off) + 3).toNat ≤ (BitVec.ofNat 64 msg.length).toNat :=
            by rw [show BitVec.ofNat 64 (4 + off) + 3 = BitVec.ofNat 64 (4 + off + 3) by bv_omega,
                 BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
                 Nat.mod_eq_of_lt hmsgMax]; omega
          have hdNe0 : BitVec.setWidth 64 (BitVec.ofNat 32 d.length) ≠ 0#64 := by
            rw [hdZext]; intro hz; have := congrArg BitVec.toNat hz
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
            change d.length = 0 at this; omega
          have hle5 : (BitVec.ofNat 64 (4 + off) + 3 + BitVec.ofNat 64 d.length + 2).toNat ≤
              (BitVec.ofNat 64 msg.length).toNat := by
            rw [show BitVec.ofNat 64 (4 + off) + 3 + BitVec.ofNat 64 d.length + 2 =
              BitVec.ofNat 64 (4 + off + 3 + d.length + 2) by bv_omega,
              BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_of_lt hmsgMax]; omega
          have hU24_k : ∀ (a : BitVec 64) P E, a = msgPtr + BitVec.ofNat 64 (4 + off) →
              P (BitVec.ofNat 32 d.length, ()) mL → Γ "hs_read_u24" [i64] [i32] (a, ()) mL P E :=
            fun a P E ha hP => x509_mkU24E hU24 hwf' k hklt a mL (Eq (hs1.At hsPtr) ⋆ R) P E ha
              (by fperm hmL) hP
          have hU16_k : ∀ (a : BitVec 64) P E,
              a = msgPtr + BitVec.ofNat 64 (4 + off + 3 + d.length) →
              P (0#16, ()) mL → Γ "hs_read_u16" [i64] [i16] (a, ()) mL P E :=
            fun a P E ha hP => x509_mkU16E hU16 hwf' k hklt a mL (Eq (hs1.At hsPtr) ⋆ R) P E ha
              (by fperm hmL) hP
          sym =>
            fsteps_nogrp; fcall! hU24_k; fsteps_nogrp; fcall! hU16_k; fsteps_nogrp
            tactic =>
              have hnext :
                  (BitVec.ofNat 64 (4 + off) + 3 + BitVec.setWidth 64 (BitVec.ofNat 32 d.length) +
                    2 + BitVec.setWidth 64 0#16, BitVec.ofNat 64 k + 1, ()) =
                  (BitVec.ofNat 64 (4 + ((entries.take (k + 1)).flatMap encodeCertEntry).length),
                   BitVec.ofNat 64 (k + 1), ()) := by
                rw [hdZext, hstepLen']
                refine Prod.ext (by simp only [BitVec.ofNat_add]; bv_omega)
                  (Prod.ext (by simp only [BitVec.ofNat_add]; rfl) rfl)
              rw [hnext]
              exact hIH (entries.length - (k + 1)) _ mL (by omega)
                ⟨k + 1, by omega, rfl, rfl, hmL⟩
        · have hkeq : k = entries.length := by omega
          subst hkeq
          have heqLen : 4 + ((entries.take entries.length).flatMap encodeCertEntry).length =
              msg.length := by simp only [List.take_length]; omega
          rw [heqLen]
          have hcntNe0 : BitVec.ofNat 64 entries.length ≠ 0#64 := by
            intro hz; have := congrArg BitVec.toNat hz
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
            change entries.length = 0 at this; omega
          have hcntLe16 : ¬ (16 : Nat) < (BitVec.ofNat 64 entries.length).toNat := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
          rcases hBranch with ⟨hnoRoot, hQ0⟩ | ⟨hhasRoot, hMcpy, hVerLeaf, hVerCa, leafPk, hch, hQ1⟩
          · have hnoRoot0 : hs1.has_trusted_root = 0#8 := by
              simpa [hs1, SSL_HANDSHAKE.set_cert_verified, SSL_HANDSHAKE.set_last_alert]
                using hnoRoot
            have hnoRoot1 : BitVec.setWidth 32 hs1.has_trusted_root = 0#32 := by rw [hnoRoot0]; rfl
            have hZeroPeer :=
              x509_zero_peer_pk hZero (Rrest := Eq (msg.At msgPtr) ⋆ R) (by fperm hmL)
            sym =>
              fsteps; fcall! hZeroPeer; · ftactic => rfl
              ftactic => intro m2 hm2
              fsteps
              tactic =>
                have hhsEq : (hs1.set_peer_pubkey (c0ArrZero 32)).set_last_alert 48#32 =
                    ((hs.set_cert_verified 0#8).set_peer_pubkey (c0ArrZero 32)).set_last_alert
                      48#32 := rfl
                rw [← hhsEq]; fperm
          · have hleafLen : leafPk.length = 32 := verifyEd25519CertChain_pub_length hch
            have hchainRev : verifyChainRev entries.reverse
                (c0ArrToByteList hs.trusted_root_pubkey) = some leafPk := by
              unfold verifyEd25519CertChain at hch
              have hne : entries.isEmpty = false := by
                cases entries with | nil => simp at hcnt1 | cons _ _ => rfl
              have hle : ¬ (entries.length > 16) := by omega
              simpa [hne, hle] using hch
            have hhasRoot1 : BitVec.setWidth 32 hs1.has_trusted_root ≠ 0#32 :=
              (bv8_zext32_ne_zero _).mpr (by
                simpa [hs1, SSL_HANDSHAKE.set_cert_verified, SSL_HANDSHAKE.set_last_alert]
                  using hhasRoot)
            sym =>
              fsteps_nogrp
              ftactic =>
                refine wpRoInd_name_stack2 32 32 fun curPtr nextPtr mCur hcurEq hnxtEq hmEq => ?_
                subst hcurEq; subst hnxtEq
                have hstack : ∃ (c0 n0 : List UInt8), c0.length = 32 ∧ n0.length = 32 ∧
                    (Eq (c0.At curPtr) ⋆ Eq (n0.At nextPtr) ⋆ Eq (hs1.At hsPtr) ⋆
                      Eq (msg.At msgPtr) ⋆ R) mCur := by
                  have hNm : ∃ (m4 : Mem 64) (n0 : List UInt8),
                      (Eq m4 ⋆ bytes nextPtr n0) mCur ∧ n0.length = 32 ∧
                      ∃ (c0 : List UInt8), (Eq mL ⋆ bytes curPtr c0) m4 ∧ c0.length = 32 := by
                    rw [hmEq]
                    exact ⟨_, _, ‹(Eq _ ⋆ bytes nextPtr _) _›, by omega,
                      _, ‹(Eq mL ⋆ bytes curPtr _) _›, by omega⟩
                  rcases hNm with ⟨m4, n0, hNm, hn0, c0, hCm, hc0⟩
                  exact ⟨c0, n0, hc0, hn0, by fperm (x509_merge_stack hNm hCm hmL)⟩
                rcases hstack with ⟨c0, n0, hc0, hn0, hmS⟩
                have hCopy0 := x509_copy_root_pk hMcpy hc0
                  (Rrest := Eq (n0.At nextPtr) ⋆ Eq (msg.At msgPtr) ⋆ R) (by fperm hmS)
                clear hmS
                sym =>
                  fcall! hCopy0
                  ftactic =>
                    rename_i mW0 hmW0
                    clear hU24_1 hposEq hge5 hmsg1 hbodyDef hbodyLen hmsgLenGe hlenNat
                      hcntNe0 hcntLe16 hhasRoot1 hmL hmEq hCopy0 hhs hmsg hm hIH
                    refine wpRoInd_group1
                      (fun n (xs : Tup Val [i64]) mO =>
                        ∃ (rem : Nat) (curPk nxtPk : List UInt8),
                          rem ≤ entries.length ∧ n = rem ∧
                          xs = (BitVec.ofNat 64 rem, ()) ∧
                          curPk.length = 32 ∧ nxtPk.length = 32 ∧
                          (if rem = 0 then curPk = leafPk
                           else verifyChainRev (entries.take rem).reverse curPk =
                             some leafPk) ∧
                          (Eq (curPk.At curPtr) ⋆ Eq (nxtPk.At nextPtr) ⋆
                            Eq (hs1.At hsPtr) ⋆ Eq (msg.At msgPtr) ⋆ R) mO)
                      (fun JO n xs mO hIHO hInvO => ?_) (fun JO hJO => ?_)
                    · rcases hInvO with
                        ⟨rem, curPk, nxtPk, hremLe, rfl, rfl, hcurL, hnxtL, hchR, hmO⟩
                      dsimp only [Blocks.get_here]
                      cases n with
                      | zero =>
                        simp only [↓reduceIte] at hchR
                        rw [hchR] at hmO
                        have hCopyLeaf := x509_copy_leaf_pk hMcpy hleafLen
                          (Rrest := Eq (nxtPk.At nextPtr) ⋆ Eq (msg.At msgPtr) ⋆ R) (by fperm hmO)
                        have hZeroB := x509_zero32 hZero
                        sym =>
                          fsteps; fcall! hCopyLeaf; fsteps; fcall! hZeroB; fsteps
                          fcall! hZeroB; fsteps
                          tactic =>
                            have hhsEq : (((hs1.set_peer_pubkey
                                (bytesToC0Arr 32 leafPk hleafLen)).set_last_alert
                                0#32).set_cert_verified 1#8) =
                                ((hs.set_peer_pubkey
                                (bytesToC0Arr 32 leafPk hleafLen)).set_last_alert
                                0#32).set_cert_verified 1#8 := rfl
                            refine x509_finish_stack2 ‹_› ?_
                              (fun mBase hmBase => hQ1 mBase hleafLen hmBase)
                            rw [← hhsEq]; fperm
                      | succ target =>
                        simp only [Nat.succ_ne_zero, ↓reduceIte] at hchR
                        have htLt : target < entries.length := by omega
                        have hremPos : (0 : Nat) <
                            (BitVec.ofNat 64 (target + 1)).toNat := by
                          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
                        have htSub : BitVec.ofNat 64 (target + 1) - 1 =
                            BitVec.ofNat 64 target :=
                          by simp only [BitVec.ofNat_add]; bv_omega
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            refine wpRoInd_group1
                              (fun nK (xsK : Tup Val [i64, i64]) mK =>
                                ∃ k, k ≤ target ∧ nK = target - k ∧
                                  xsK = (BitVec.ofNat 64
                                    (4 + ((entries.take k).flatMap
                                      encodeCertEntry).length),
                                    BitVec.ofNat 64 k, ()) ∧ mK = mO)
                              (fun JK nK xsK mK hIHK hInvK => ?_) (fun JK hJK => ?_)
                            · rcases hInvK with ⟨k, hkle, rfl, rfl, hmKeq⟩
                              rw [hmKeq]
                              dsimp only [Blocks.get_here]
                              by_cases hklt : k < target
                              · have hkE : k < entries.length := by omega
                                obtain ⟨_, hstepLen⟩ := certEntry_offset_step entries k hkE
                                let off := ((entries.take k).flatMap encodeCertEntry).length
                                let d := entries[k]'hkE
                                obtain ⟨_, hdMax⟩ := hders d (List.getElem_mem hkE)
                                have hstepLen' :
                                    ((entries.take (k + 1)).flatMap
                                      encodeCertEntry).length =
                                    off + 3 + d.length + 2 := hstepLen
                                have hdZext : BitVec.setWidth 64
                                    (BitVec.ofNat 32 d.length) =
                                    BitVec.ofNat 64 d.length := BitVec.eq_of_toNat_eq (by
                                  rw [bv_zext_toNat (by decide), BitVec.toNat_ofNat,
                                    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
                                    Nat.mod_eq_of_lt (by omega)])
                                have hltK : (BitVec.ofNat 64 k).toNat <
                                    (BitVec.ofNat 64 (target + 1) - 1).toNat := by
                                  rw [htSub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                                    Nat.mod_eq_of_lt (by omega),
                                    Nat.mod_eq_of_lt (by omega)]
                                  omega
                                have hU24_s : ∀ (a : BitVec 64) P E,
                                    a = msgPtr + BitVec.ofNat 64 (4 + off) →
                                    P (BitVec.ofNat 32 d.length, ()) mO →
                                    Γ "hs_read_u24" [i64] [i32] (a, ()) mO P E :=
                                  fun a P E ha hP => x509_mkU24E hU24 hwf' k hkE a mO
                                    (Eq (curPk.At curPtr) ⋆ Eq (nxtPk.At nextPtr) ⋆
                                      Eq (hs1.At hsPtr) ⋆ R) P E ha (by fperm hmO) hP
                                have hU16_s : ∀ (a : BitVec 64) P E,
                                    a = msgPtr + BitVec.ofNat 64 (4 + off + 3 + d.length) →
                                    P (0#16, ()) mO →
                                    Γ "hs_read_u16" [i64] [i16] (a, ()) mO P E :=
                                  fun a P E ha hP => x509_mkU16E hU16 hwf' k hkE a mO
                                    (Eq (curPk.At curPtr) ⋆ Eq (nxtPk.At nextPtr) ⋆
                                      Eq (hs1.At hsPtr) ⋆ R) P E ha (by fperm hmO) hP
                                sym =>
                                  fsteps_nogrp; fcall! hU24_s; fsteps_nogrp
                                  fcall! hU16_s; fsteps_nogrp
                                  tactic =>
                                    have hnext :
                                        (BitVec.ofNat 64 (4 + off) + 3 +
                                          BitVec.setWidth 64 (BitVec.ofNat 32 d.length) +
                                          2 + BitVec.setWidth 64 0#16,
                                         BitVec.ofNat 64 k + 1, ()) =
                                        (BitVec.ofNat 64
                                          (4 + ((entries.take (k + 1)).flatMap
                                            encodeCertEntry).length),
                                         BitVec.ofNat 64 (k + 1), ()) := by
                                      rw [hdZext, hstepLen']
                                      refine Prod.ext (by
                                        simp only [BitVec.setWidth_zero, BitVec.add_zero,
                                          BitVec.ofNat_add, BitVec.add_assoc]; rfl)
                                        (Prod.ext (by simp only [BitVec.ofNat_add]; rfl)
                                          rfl)
                                    rw [hnext]
                                    exact hIHK (target - (k + 1)) _ mO (by omega)
                                      ⟨k + 1, by omega, rfl, rfl, rfl⟩
                              · have hkeq : k = target := by omega
                                rw [hkeq]
                                let offT :=
                                  ((entries.take target).flatMap encodeCertEntry).length
                                let dT := entries[target]'htLt
                                obtain ⟨hfitT, _, hderSlice, _⟩ :=
                                  certMsg_entry_slices entries target htLt
                                obtain ⟨_, hdTMax⟩ := hders dT (List.getElem_mem htLt)
                                have hfitTMsg : 4 + offT + 3 + dT.length + 2 ≤
                                    msg.length := hfitT
                                have hdTZext : BitVec.setWidth 64
                                    (BitVec.ofNat 32 dT.length) =
                                    BitVec.ofNat 64 dT.length := BitVec.eq_of_toNat_eq (by
                                  rw [bv_zext_toNat (by decide), BitVec.toNat_ofNat,
                                    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
                                    Nat.mod_eq_of_lt (by omega)])
                                have hU24_t : ∀ (a : BitVec 64) P E,
                                    a = msgPtr + BitVec.ofNat 64 (4 + offT) →
                                    P (BitVec.ofNat 32 dT.length, ()) mO →
                                    Γ "hs_read_u24" [i64] [i32] (a, ()) mO P E :=
                                  fun a P E ha hP => x509_mkU24E hU24 hwf' target htLt a mO
                                    (Eq (curPk.At curPtr) ⋆ Eq (nxtPk.At nextPtr) ⋆
                                      Eq (hs1.At hsPtr) ⋆ R) P E ha (by fperm hmO) hP
                                have hstepSpec := verifyChainRev_take_succ entries target
                                  htLt curPk leafPk hchR
                                cases target with
                                | zero =>
                                  simp only [↓reduceIte] at hstepSpec
                                  have hCallL := x509_call_ver_der false
                                    "bssl_x509_verify_ed25519_der" hVerLeaf htLt hmsgMax
                                    hcurL hnxtL hstepSpec (Rrest := Eq (hs1.At hsPtr) ⋆ R)
                                    (by fperm hmO)
                                  have hCpyL := x509_copy_next_pk hMcpy hcurL hleafLen
                                    (curPtr := curPtr) (nextPtr := nextPtr)
                                    (Rrest := Eq (hs1.At hsPtr) ⋆ Eq (msg.At msgPtr) ⋆ R)
                                  sym =>
                                    fsteps_nogrp; fcall! hU24_t; fsteps; fcall! hCallL
                                    fsteps_nogrp; fcall! hCpyL; fsteps_nogrp
                                    tactic =>
                                      exact hIHO 0 (0#64, ()) _ (by omega)
                                        ⟨0, leafPk, leafPk, Nat.zero_le _, rfl, rfl, hleafLen,
                                          hleafLen, rfl, by fperm⟩
                                | succ tPrev =>
                                  simp only [Nat.succ_ne_zero, ↓reduceIte] at hstepSpec
                                  obtain ⟨nextPk, hverCa, hchNext⟩ := hstepSpec
                                  have hnpL : nextPk.length = 32 :=
                                    verifyEd25519CertDer_pub_length hverCa
                                  have htNe0 : BitVec.ofNat 64 (tPrev + 1) ≠ 0#64 := by
                                    intro hz; have := congrArg BitVec.toNat hz
                                    rw [BitVec.toNat_ofNat,
                                      Nat.mod_eq_of_lt (by omega)] at this
                                    change tPrev + 1 = 0 at this; omega
                                  have hCallC := x509_call_ver_der true
                                    "bssl_x509_verify_ed25519_ca_der" hVerCa htLt hmsgMax
                                    hcurL hnxtL hverCa (Rrest := Eq (hs1.At hsPtr) ⋆ R)
                                    (by fperm hmO)
                                  have hCpyC := x509_copy_next_pk hMcpy hcurL hnpL
                                    (curPtr := curPtr) (nextPtr := nextPtr)
                                    (Rrest := Eq (hs1.At hsPtr) ⋆ Eq (msg.At msgPtr) ⋆ R)
                                  sym =>
                                    fsteps_nogrp; fcall! hU24_t; fsteps; fcall! hCallC
                                    fsteps_nogrp; fcall! hCpyC; fsteps_nogrp
                                    tactic =>
                                      rw [htSub]
                                      exact hIHO (tPrev + 1) _ _ (by omega)
                                        ⟨tPrev + 1, nextPk, nextPk, by omega, rfl, rfl, hnpL, hnpL,
                                          by simp only [Nat.succ_ne_zero, ↓reduceIte]
                                             exact hchNext,
                                          by fperm⟩
                            · exact hJK target _ mO ⟨0, Nat.zero_le _, by simp, rfl, rfl⟩
                    · exact hJO entries.length _ mW0
                        ⟨entries.length, c0ArrToByteList hs1.trusted_root_pubkey, n0, Nat.le_refl _,
                          rfl, rfl, c0ArrToByteList_length _, hn0,
                          by simp only [show entries.length ≠ 0 by omega, ↓reduceIte,
                            List.take_length]; exact hchainRev, by fperm hmW0⟩
      · exact hJ entries.length _ _ ⟨0, Nat.zero_le _, by simp, rfl, by fperm⟩

/-- `bssl_x509_verify_peer_cert` on a well-formed Certificate message with `has_trusted_root = 0`:
returns `0`, sets `cert_verified = 0`, `last_alert = 48` (`UNKNOWN_CA`), and zeroes `peer_pubkey`
(`Func.wpRoInd`). -/
public theorem bssl_x509_verify_peer_cert_no_root_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hU16 : ∀ xs m P E, HsReadU16Spec xs m P E → Γ "hs_read_u16" [i64] [i16] xs m P E)
    (hU24 : ∀ xs m P E, HsReadU24Spec xs m P E → Γ "hs_read_u24" [i64] [i32] xs m P E)
    (hZero : ∀ xs m P E, MemzeroSpec xs m P E → Γ "bssl_memzero_u8" [i64, i64] [] xs m P E)
    (hsPtr msgPtr : BitVec 64) (hs : SSL_HANDSHAKE) (entries : List (List UInt8))
    (R : Mem 64 → Prop) (m : Mem 64) (hhs : hsPtr ≠ 0#64) (hmsg : msgPtr ≠ 0#64)
    (hwf : CertChainWf entries) (hnoRoot : hs.has_trusted_root = 0#8)
    (hm : (Eq (hs.At hsPtr) ⋆ Eq ((encodeCertMsgBody entries).At msgPtr) ⋆ R) m)
    (Q : Post [i32]) (X : XPost)
    (hQ : ∀ m',
      let hs' := ((hs.set_cert_verified 0#8).set_peer_pubkey (c0ArrZero 32)).set_last_alert 48#32
      (Eq (hs'.At hsPtr) ⋆ Eq ((encodeCertMsgBody entries).At msgPtr) ⋆ R) m' → Q (0#32, ()) m') :
    Func.wpRoInd ro Γ Ψ bssl_x509_verify_peer_cert_body
      (hsPtr, msgPtr, BitVec.ofNat 64 (encodeCertMsgBody entries).length, ()) m Q X :=
  bssl_x509_verify_peer_cert_core_wp ro Γ Ψ hU16 hU24 hZero hsPtr msgPtr hs entries R m
    hhs hmsg hwf hm Q X (Or.inl ⟨hnoRoot, hQ⟩)

/-- `bssl_x509_verify_peer_cert` verifies a full TLS 1.3 leaf-first certificate chain
(`1 ≤ entries.length ≤ 16`) against `hs->trusted_root_pubkey` when
`Spec.verifyEd25519CertChain entries rootPk = some leafPk`, writing `leafPk` into
`hs->peer_pubkey`, clearing `last_alert := 0`, setting `cert_verified := 1`, and returning `1`
(`Func.wpRoInd`). -/
public theorem bssl_x509_verify_peer_cert_chain_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hU16 : ∀ xs m P E, HsReadU16Spec xs m P E → Γ "hs_read_u16" [i64] [i16] xs m P E)
    (hU24 : ∀ xs m P E, HsReadU24Spec xs m P E → Γ "hs_read_u24" [i64] [i32] xs m P E)
    (hMcpy : ∀ xs m P E, MemcpySpec ro xs m P E →
      Γ "bssl_memcpy_u8" [i64, i64, i64] [] xs m P E)
    (hZero : ∀ xs m P E, MemzeroSpec xs m P E → Γ "bssl_memzero_u8" [i64, i64] [] xs m P E)
    (hVerLeaf : ∀ xs m P E, X509VerifyDerSpec false xs m P E →
      Γ "bssl_x509_verify_ed25519_der" [i64, i64, i64, i64] [i32] xs m P E)
    (hVerCa : ∀ xs m P E, X509VerifyDerSpec true xs m P E →
      Γ "bssl_x509_verify_ed25519_ca_der" [i64, i64, i64, i64] [i32] xs m P E)
    (hsPtr msgPtr : BitVec 64) (hs : SSL_HANDSHAKE) (entries : List (List UInt8))
    (leafPk : List UInt8) (R : Mem 64 → Prop) (m : Mem 64)
    (hhs : hsPtr ≠ 0#64) (hmsg : msgPtr ≠ 0#64)
    (hwf : CertChainWf entries) (hhasRoot : hs.has_trusted_root ≠ 0#8)
    (hchain : verifyEd25519CertChain entries (c0ArrToByteList hs.trusted_root_pubkey) = some leafPk)
    (hm : (Eq (hs.At hsPtr) ⋆ Eq ((encodeCertMsgBody entries).At msgPtr) ⋆ R) m)
    (Q : Post [i32]) (X : XPost)
    (hQ : ∀ m', (hleaf : leafPk.length = 32) →
      let hs' := ((hs.set_peer_pubkey (bytesToC0Arr 32 leafPk hleaf)).set_last_alert
        0#32).set_cert_verified 1#8
      (Eq (hs'.At hsPtr) ⋆ Eq ((encodeCertMsgBody entries).At msgPtr) ⋆ R) m' → Q (1#32, ()) m') :
    Func.wpRoInd ro Γ Ψ bssl_x509_verify_peer_cert_body
      (hsPtr, msgPtr, BitVec.ofNat 64 (encodeCertMsgBody entries).length, ()) m Q X :=
  bssl_x509_verify_peer_cert_core_wp ro Γ Ψ hU16 hU24 hZero hsPtr msgPtr hs entries R m
    hhs hmsg hwf hm Q X (Or.inr ⟨hhasRoot, hMcpy, hVerLeaf, hVerCa, leafPk, hchain, hQ⟩)

/-- `bssl_ssl_set_trusted_root` rejects `NULL` with `0`, otherwise copies `root_pk32` into
`hs->trusted_root_pubkey`, sets `hs->has_trusted_root = 1`, and returns `1` (`Func.wpRoInd`). -/
public theorem bssl_ssl_set_trusted_root_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hMcpy : ∀ xs m P E, MemcpySpec ro xs m P E →
      Γ "bssl_memcpy_u8" [i64, i64, i64] [] xs m P E)
    (hsPtr pkPtr : BitVec 64) (m : Mem 64) (Q : Post [i32]) (X : XPost)
    (hpre : ((hsPtr = 0#64 ∨ pkPtr = 0#64) ∧ Q (0#32, ()) m) ∨
      ∃ (hs : SSL_HANDSHAKE) (pk : List UInt8) (hpkLen : pk.length = 32) (R : Mem 64 → Prop),
        hsPtr ≠ 0#64 ∧ pkPtr ≠ 0#64 ∧ (Eq (hs.At hsPtr) ⋆ Eq (pk.At pkPtr) ⋆ R) m ∧
        ∀ m', (Eq (((hs.set_trusted_root_pubkey (bytesToC0Arr 32 pk hpkLen)).set_has_trusted_root
            1#8).At hsPtr) ⋆ Eq (pk.At pkPtr) ⋆ R) m' → Q (1#32, ()) m') :
    Func.wpRoInd ro Γ Ψ bssl_ssl_set_trusted_root_body (hsPtr, pkPtr, ()) m Q X := by
  dsimp only [Func.wpRoInd, bssl_ssl_set_trusted_root_body]
  rcases hpre with ⟨hnull, hQ⟩ | ⟨hs, pk, hpkLen, R, hhs, hpk, hm, hQ⟩
  · rcases hnull with rfl | rfl <;> (sym => fsteps)
  · have hf := sep_slice_focus hsPtr hs.toBytes 2752 2248 32 (Eq (pk.At pkPtr) ⋆ R) m
      (SSL_HANDSHAKE.toBytes_length hs) (by decide) (by decide) (by fperm hm)
    rw [SSL_HANDSHAKE.slice_trusted_root_pubkey] at hf
    have hCopyRoot : ∀ (dst n : BitVec 64) P E, dst = hsPtr + 2248#64 → n = 32 →
        (∀ m', (Eq ((hs.set_trusted_root_pubkey (bytesToC0Arr 32 pk hpkLen)).At hsPtr) ⋆
          Eq (pk.At pkPtr) ⋆ R) m' → P () m') →
        Γ "bssl_memcpy_u8" [i64, i64, i64] [] (dst, pkPtr, n, ()) m P E := by
      rintro _ _ P E rfl rfl hP
      refine hMcpy _ _ _ _ ⟨c0ArrToByteList hs.trusted_root_pubkey, pk, _,
        c0ArrToByteList_length _, hpkLen, by decide, by fperm hf,
        Or.inl (fun mR hmR => ⟨Eq ((hs.toBytes.drop (2248 + 32)).At (hsPtr + 2248#64 + 32#64)) ⋆
          Eq ((hs.toBytes.take 2248).At hsPtr) ⋆ R, by fperm hmR⟩), fun m' hm' => hP m' ?_⟩
      have hrep := sep_slice_repack hsPtr hs.toBytes pk
        (hs.set_trusted_root_pubkey (bytesToC0Arr 32 pk hpkLen)).toBytes 2752 2248 32
        (Eq (pk.At pkPtr) ⋆ R) m' (SSL_HANDSHAKE.toBytes_length hs) hpkLen (by decide) (by decide)
        (by have h := SSL_HANDSHAKE.set_trusted_root_pubkey_toBytes hs (bytesToC0Arr 32 pk hpkLen)
            rwa [c0ArrToBytes_bytesToC0Arr] at h) (by fperm hm')
      fperm hrep
    clear hf
    sym =>
      fsteps; fcall! hCopyRoot; · ftactic => rfl
      ftactic => intro m1 hm1
      fsteps; tactic => fperm

/-- Reusable `bssl_memzero_u8` call-wrapper in `Spec` style on byte slice `[off, off+n)` of
`SSL_HANDSHAKE` so `fcall!` automatically frames `(Eq (s.At hsPtr) ⋆ R) m`. -/
public theorem hs_memzero_call {Γ : Env}
    (hZero : ∀ xs m P E, MemzeroSpec xs m P E → Γ "bssl_memzero_u8" [i64, i64] [] xs m P E)
    (hsPtr : BitVec 64) (off n : Nat) (setter : SSL_HANDSHAKE → SSL_HANDSHAKE)
    (hfit : off + n ≤ 2752)
    (hset : ∀ s : SSL_HANDSHAKE,
      s.toBytes.take off ++ List.replicate n 0 ++ s.toBytes.drop (off + n) = (setter s).toBytes) :
    ∀ (xs : Tup Val [i64, i64]) m P E,
      (xs.1 = hsPtr + BitVec.ofNat 64 off ∧ xs.2.1 = BitVec.ofNat 64 n ∧
        ∃ (s : SSL_HANDSHAKE) (R : Mem 64 → Prop),
          (Eq (s.At hsPtr) ⋆ R) m ∧ ∀ m', (Eq ((setter s).At hsPtr) ⋆ R) m' → P () m') →
      Γ "bssl_memzero_u8" [i64, i64] [] xs m P E := by
  rintro ⟨dst, nBv, ⟨⟩⟩ m P E ⟨rfl, rfl, s, R, hm, hP⟩
  have hlt : n < 2 ^ 64 := by omega
  have hnNat : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have hf := sep_slice_focus hsPtr s.toBytes 2752 off n R m
    (SSL_HANDSHAKE.toBytes_length s) hfit (by decide) hm
  refine hZero _ _ _ _ ⟨(s.toBytes.drop off).take n, _,
    by rw [List.length_take_of_le (by simp [SSL_HANDSHAKE.toBytes_length]; omega), hnNat],
    by rw [hnNat]; exact hlt, by fperm hf, fun m' hm' => hP m' ?_⟩
  rw [hnNat] at hm'
  exact sep_slice_repack hsPtr s.toBytes (List.replicate n 0) (setter s).toBytes 2752 off n R m'
    (SSL_HANDSHAKE.toBytes_length s) List.length_replicate hfit (by decide) (hset s) (by fperm hm')

/-- Reusable `bssl_aead_ctx_cleanup` wrapper on `read_aead` (`296`) / `write_aead` (`904`). -/
private theorem hs_aead_cleanup_call {Γ : Env}
    (hClean : ∀ xs m P E, AeadCleanupSpec xs m P E → Γ "bssl_aead_ctx_cleanup" [i64] [] xs m P E)
    (hsPtr : BitVec 64) (isRead : Bool) :
    ∀ (xs : Tup Val [i64]) m P E,
      (xs.1 = hsPtr + BitVec.ofNat 64 (if isRead then 296 else 904) ∧
        ∃ (s : SSL_HANDSHAKE) (R : Mem 64 → Prop),
          (Eq (s.At hsPtr) ⋆ R) m ∧
          ∀ (v : SSL_AEAD_CTX) m', v.ctx.aead = 0#64 → v.seq = 0#64 →
            (Eq ((if isRead then s.set_read_aead v else s.set_write_aead v).At hsPtr) ⋆ R) m' →
            P () m') →
      Γ "bssl_aead_ctx_cleanup" [i64] [] xs m P E := by
  cases isRead
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rintro ⟨a, ⟨⟩⟩ m P E ⟨rfl, s, R, hm, hP⟩
    have hf := sep_slice_focus hsPtr s.toBytes 2752 904 608 R m
      (SSL_HANDSHAKE.toBytes_length s) (by decide) (by decide) hm
    rw [SSL_HANDSHAKE.slice_write_aead] at hf
    refine hClean _ _ _ _ ⟨s.write_aead, _, by fperm hf, fun v m' ha hq hm' => hP v m' ha hq
      (sep_slice_repack hsPtr s.toBytes v.toBytes _ 2752 904 608 R m'
        (SSL_HANDSHAKE.toBytes_length s) (SSL_AEAD_CTX.toBytes_length v) (by decide) (by decide)
        (SSL_HANDSHAKE.set_write_aead_toBytes s v) (by fperm hm'))⟩
  · simp only [↓reduceIte]
    rintro ⟨a, ⟨⟩⟩ m P E ⟨rfl, s, R, hm, hP⟩
    have hf := sep_slice_focus hsPtr s.toBytes 2752 296 608 R m
      (SSL_HANDSHAKE.toBytes_length s) (by decide) (by decide) hm
    rw [SSL_HANDSHAKE.slice_read_aead] at hf
    refine hClean _ _ _ _ ⟨s.read_aead, _, by fperm hf, fun v m' ha hq hm' => hP v m' ha hq
      (sep_slice_repack hsPtr s.toBytes v.toBytes _ 2752 296 608 R m'
        (SSL_HANDSHAKE.toBytes_length s) (SSL_AEAD_CTX.toBytes_length v) (by decide) (by decide)
        (SSL_HANDSHAKE.set_read_aead_toBytes s v) (by fperm hm'))⟩

/-- Post-state predicate for `bssl_hs_zero_all(hs)`. -/
@[expose] public def HsZeroed (hs : SSL_HANDSHAKE) : Prop :=
  hs.state = 0#32 ∧ hs.wait = 0#32 ∧ hs.cipher_id = 0#16 ∧
  hs.min_version = 0#16 ∧ hs.max_version = 0#16 ∧ hs.hash_len = 0#8 ∧ hs.key_len = 0#8 ∧
  hs.in_handshake = 0#8 ∧ hs.hrr_received = 0#8 ∧ hs.cert_request_seen = 0#8 ∧
  hs.cert_verified = 0#8 ∧ hs.finished_verified = 0#8 ∧ hs.early_data_accepted = 0#8 ∧
  hs.need_peer_cert = 0#8 ∧ hs.dead = 0#8 ∧ hs.key_update_count = 0#32 ∧
  hs.last_alert = 0#32 ∧ hs.method = 0#64 ∧ hs.x509_method = 0#64 ∧
  hs.read_aead.ctx.aead = 0#64 ∧ hs.write_aead.ctx.aead = 0#64 ∧
  hs.work_buf = 0#64 ∧ hs.work_cap = 0#64 ∧ hs.has_trusted_root = 0#8 ∧
  hs.legacy_session_id_len = 0#8 ∧ hs.hrr_group = 0#16 ∧ hs.consec_ccs_count = 0#8 ∧
  hs.ch1_sent = 0#8 ∧ hs.peer_alert_received = 0#8 ∧ hs.hrr_had_cookie = 0#8 ∧
  hs.hrr_cookie_len = 0#16 ∧ hs.is_server = 0#8 ∧ hs.key_update_pending = 0#8 ∧
  hs.empty_record_count = 0#8 ∧ hs.warning_alert_count = 0#8 ∧ hs.ccs_sent = 0#8 ∧
  hs.hs_has_unprocessed = 0#8 ∧ hs.sni_len = 0#8 ∧ hs.alpn_len = 0#8 ∧
  hs.selected_group = 0#16 ∧ hs.negotiated_sig_alg = 0#16 ∧ hs.ch_exts_sent_mask = 0#16 ∧
  hs.hs_buf = 0#64 ∧ hs.hs_buf_len = 0#64 ∧ hs.hs_buf_cap = 0#64 ∧
  hs.read_buf = 0#64 ∧ hs.read_buf_len = 0#64 ∧ hs.read_buf_cap = 0#64 ∧
  hs.hs_read_off = 0#64 ∧ hs.secret = c0ArrZero 48 ∧ hs.ecdhe_private = c0ArrZero 32 ∧
  hs.ecdhe_shared = c0ArrZero 32 ∧ hs.peer_pubkey = c0ArrZero 32 ∧
  hs.trusted_root_pubkey = c0ArrZero 32

/-- Spec for `bssl_hs_zero_all(hs)`. -/
@[expose] public def HsZeroAllSpec : Spec [i64] [] :=
  fun (hsPtr, ()) m Q _ =>
    ∃ (hs : SSL_HANDSHAKE) (R : Mem 64 → Prop),
      (Eq (hs.At hsPtr) ⋆ R) m ∧
      ∀ (hs' : SSL_HANDSHAKE) m', HsZeroed hs' → (Eq (hs'.At hsPtr) ⋆ R) m' → Q () m'

local macro "zhs " hZ:ident "," p:ident "," off:term "," n:term "," setFn:ident ","
    setThm:ident : grind =>
  `(grind| (
    fcall! (hs_memzero_call $hZ $p $off $n (fun s => $setFn s (c0ArrZero $n)) (by decide)
      (fun s => by have h := $setThm s (c0ArrZero $n); rwa [c0ArrToBytes_c0ArrZero] at h))
    fsteps))

/-- `bssl_hs_zero_all` zeroes every scalar, cleans both AEAD contexts, and wipes every byte array
in `SSL_HANDSHAKE` (`Func.wpRoInd`). -/
public theorem bssl_hs_zero_all_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hClean : ∀ xs m P E, AeadCleanupSpec xs m P E →
      Γ "bssl_aead_ctx_cleanup" [i64] [] xs m P E)
    (hZero : ∀ xs m P E, MemzeroSpec xs m P E → Γ "bssl_memzero_u8" [i64, i64] [] xs m P E)
    (hsPtr : BitVec 64) (m : Mem 64) (Q : Post []) (X : XPost)
    (hspec : HsZeroAllSpec (hsPtr, ()) m Q X) :
    Func.wpRoInd ro Γ Ψ bssl_hs_zero_all_body (hsPtr, ()) m Q X := by
  rcases hspec with ⟨hs, R, hm, hQ⟩
  have hCleanRd := hs_aead_cleanup_call hClean hsPtr true
  have hCleanWr := hs_aead_cleanup_call hClean hsPtr false
  dsimp only [Func.wpRoInd, bssl_hs_zero_all_body]
  open SSL_HANDSHAKE in
  sym =>
    fsteps; fcall! hCleanRd; fsteps; fcall! hCleanWr; fsteps
    zhs hZero, hsPtr, 1512, 48, set_secret, set_secret_toBytes
    zhs hZero, hsPtr, 1560, 48, set_early_traffic_secret, set_early_traffic_secret_toBytes
    zhs hZero, hsPtr, 1608, 48, set_client_handshake_secret, set_client_handshake_secret_toBytes
    zhs hZero, hsPtr, 1656, 48, set_server_handshake_secret, set_server_handshake_secret_toBytes
    zhs hZero, hsPtr, 1704, 48, set_client_traffic_secret_0, set_client_traffic_secret_0_toBytes
    zhs hZero, hsPtr, 1752, 48, set_server_traffic_secret_0, set_server_traffic_secret_0_toBytes
    zhs hZero, hsPtr, 1800, 48, set_exporter_secret, set_exporter_secret_toBytes
    zhs hZero, hsPtr, 1848, 48, set_resumption_master_secret, set_resumption_master_secret_toBytes
    zhs hZero, hsPtr, 1896, 48, set_read_traffic_secret, set_read_traffic_secret_toBytes
    zhs hZero, hsPtr, 1944, 48, set_write_traffic_secret, set_write_traffic_secret_toBytes
    zhs hZero, hsPtr, 1992, 48, set_expected_verify_data, set_expected_verify_data_toBytes
    zhs hZero, hsPtr, 2040, 32, set_client_random, set_client_random_toBytes
    zhs hZero, hsPtr, 2072, 32, set_server_random, set_server_random_toBytes
    zhs hZero, hsPtr, 2104, 32, set_ecdhe_private, set_ecdhe_private_toBytes
    zhs hZero, hsPtr, 2136, 32, set_ecdhe_public, set_ecdhe_public_toBytes
    zhs hZero, hsPtr, 2168, 32, set_ecdhe_shared, set_ecdhe_shared_toBytes
    zhs hZero, hsPtr, 2200, 32, set_peer_pubkey, set_peer_pubkey_toBytes
    zhs hZero, hsPtr, 2248, 32, set_trusted_root_pubkey, set_trusted_root_pubkey_toBytes
    zhs hZero, hsPtr, 2280, 32, set_legacy_session_id, set_legacy_session_id_toBytes
    zhs hZero, hsPtr, 2322, 126, set_hrr_cookie, set_hrr_cookie_toBytes
    zhs hZero, hsPtr, 2464, 65, set_ecdhe_public_p256, set_ecdhe_public_p256_toBytes
    zhs hZero, hsPtr, 2529, 65, set_peer_ecdhe_p256, set_peer_ecdhe_p256_toBytes
    zhs hZero, hsPtr, 2594, 6, set__pad_p256, set__pad_p256_toBytes
    zhs hZero, hsPtr, 2600, 64, set_sni, set_sni_toBytes
    zhs hZero, hsPtr, 2664, 32, set_alpn, set_alpn_toBytes
    tactic =>
      refine hQ _ _ ?_ (by fperm)
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, ‹_›, ‹_›, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl⟩

/-- `bssl_ssl_handshake_init` rejects `NULL` or unsupported `cipher_id` with `0`; for valid
TLS 1.3 cipher suites it zeroes `hs`, sets `is_server = 0`, `min/max_version = 0x0304`, installs
`.data.rel.ro` `method`/`x509_method`, initializes transcript (updating with `ch1` when non-empty),
and returns `1` (`Func.wpRoInd`). -/
public theorem bssl_ssl_handshake_init_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hconf : RoConformsAt bsslTls13FullMod ro)
    (hCiph : ∀ cid m P E,
      P (if (cipherFromId? (UInt16.ofBitVec cid)).isSome then 1#32 else 0#32, ()) m →
      Γ "is_supported_tls13_cipher" [i16] [i32] (cid, ()) m P E)
    (hZeroAll : ∀ xs m P E, HsZeroAllSpec xs m P E → Γ "bssl_hs_zero_all" [i64] [] xs m P E)
    (hTrInit : ∀ xs m P E, TrInitSpec xs m P E →
      Γ "bssl_transcript_init" [i64, i64, i64] [i32] xs m P E)
    (hTrUpd : ∀ xs m P E, TrUpdateSpec xs m P E →
      Γ "bssl_transcript_update" [i64, i64, i64] [i32] xs m P E)
    (hsPtr : BitVec 64) (cid : BitVec 16) (trBuf trCap ch1Ptr ch1Len : BitVec 64)
    (m : Mem 64) (Q : Post [i32]) (X : XPost)
    (hpre : ((hsPtr = 0#64 ∨ cipherFromId? (UInt16.ofBitVec cid) = none) ∧ Q (0#32, ()) m) ∨
      ∃ (hs : SSL_HANDSHAKE) (ch1 : List UInt8) (R : Mem 64 → Prop),
        hsPtr ≠ 0#64 ∧ (cipherFromId? (UInt16.ofBitVec cid)).isSome = true ∧
        (ch1Len = 0#64 ∨ ch1Ptr = 0#64 ∨
          (ch1.length = ch1Len.toNat ∧ ch1Len.toNat < 2 ^ 64 ∧
            (∀ mR, R mR → ∃ R', (Eq (ch1.At ch1Ptr) ⋆ R') mR))) ∧
        (Eq (hs.At hsPtr) ⋆ R) m ∧
        ∀ (mPtr xPtr : BitVec 64) (hs' : SSL_HANDSHAKE) (rc : BitVec 32) m',
          ro.addr "k_bssl_tls13_method__ro_bytes" = some mPtr →
          ro.addr "k_bssl_x509_method__ro_bytes" = some xPtr →
          hs'.state = 0#32 → hs'.wait = 3#32 → hs'.cipher_id = cid →
          hs'.min_version = 0x0304#16 → hs'.max_version = 0x0304#16 →
          hs'.is_server = 0#8 → hs'.in_handshake = 1#8 → hs'.need_peer_cert = 1#8 →
          hs'.method = mPtr → hs'.x509_method = xPtr →
          ((ch1Len = 0#64 ∨ ch1Ptr = 0#64) → rc = 1#32) →
          (rc = 0#32 ∨ rc = 1#32) →
          (Eq (hs'.At hsPtr) ⋆ R) m' → Q (rc, ()) m') :
    Func.wpRoInd ro Γ Ψ bssl_ssl_handshake_init_body
      (hsPtr, cid, trBuf, trCap, ch1Ptr, ch1Len, ()) m Q X := by
  dsimp only [Func.wpRoInd, bssl_ssl_handshake_init_body]
  rcases hpre with ⟨hbad, hQ⟩ | ⟨hs, ch1, R, hhs, hcidOk, hch1, hm, hQ⟩
  · rcases hbad with rfl | hnone
    · sym => fsteps
    · by_cases hz : hsPtr = 0#64
      · subst hz; sym => fsteps
      · have hnone' : (cipherFromId? (UInt16.ofBitVec cid)).isSome = false := by simp [hnone]
        sym =>
          fsteps
          fcall! hCiph
          fsteps
  · obtain ⟨mPtr, hmAddr⟩ := roConformsAt_roAddr_byName hconf fullMod_has_tls13_method
    obtain ⟨xPtr, hxAddr⟩ := roConformsAt_roAddr_byName hconf fullMod_has_x509_method
    have hTrInitHs : ∀ (xs : Tup Val [i64, i64, i64]) m1 P E,
        (xs.1 = hsPtr + 48#64 ∧
          ∃ (s : SSL_HANDSHAKE) (R1 : Mem 64 → Prop),
            (Eq (s.At hsPtr) ⋆ R1) m1 ∧
            ∀ (tr' : SSL_TRANSCRIPT) m', tr'.buffer = xs.2.1 → tr'.buffer_cap = xs.2.2.1 →
              tr'.buffer_len = 0#64 → tr'.md = 0#64 → tr'.error = 0#32 →
              (Eq ((s.set_transcript tr').At hsPtr) ⋆ R1) m' → P (1#32, ()) m') →
        Γ "bssl_transcript_init" [i64, i64, i64] [i32] xs m1 P E := by
      rintro ⟨a, b, c, ⟨⟩⟩ m1 P E ⟨rfl, s, R1, hm1, hP⟩
      have hf := sep_slice_focus hsPtr s.toBytes 2752 48 248 R1 m1
        (SSL_HANDSHAKE.toBytes_length s) (by decide) (by decide) hm1
      rw [SSL_HANDSHAKE.slice_transcript] at hf
      refine hTrInit _ _ _ _ ⟨s.transcript, _, by fperm hf, fun tr' m' h1 h2 h3 h4 h5 hm' =>
        hP tr' m' h1 h2 h3 h4 h5 (sep_slice_repack hsPtr s.toBytes tr'.toBytes
          (s.set_transcript tr').toBytes 2752 48 248 R1 m' (SSL_HANDSHAKE.toBytes_length s)
          (SSL_TRANSCRIPT.toBytes_length tr') (by decide) (by decide)
          (SSL_HANDSHAKE.set_transcript_toBytes s tr') (by fperm hm'))⟩
    have hTrUpdHs : ∀ (xs : Tup Val [i64, i64, i64]) m1 P E,
        (xs.1 = hsPtr + 48#64 ∧ xs.2.1 = ch1Ptr ∧ xs.2.2.1 = ch1Len ∧
          ch1.length = ch1Len.toNat ∧ ch1Len.toNat < 2 ^ 64 ∧
          (∀ mR, R mR → ∃ R', (Eq (ch1.At ch1Ptr) ⋆ R') mR) ∧
          ∃ (s : SSL_HANDSHAKE),
            (Eq (s.At hsPtr) ⋆ R) m1 ∧
            ∀ rc (tr' : SSL_TRANSCRIPT) m', (rc = 0#32 ∨ rc = 1#32) →
              (Eq ((s.set_transcript tr').At hsPtr) ⋆ R) m' → P (rc, ()) m') →
        Γ "bssl_transcript_update" [i64, i64, i64] [i32] xs m1 P E := by
      rintro ⟨a, p, l, ⟨⟩⟩ m1 P E ⟨rfl, rfl, rfl, hl, hlt, hmem, s, hm1, hP⟩
      have hf := sep_slice_focus hsPtr s.toBytes 2752 48 248 R m1
        (SSL_HANDSHAKE.toBytes_length s) (by decide) (by decide) hm1
      rw [SSL_HANDSHAKE.slice_transcript] at hf
      refine hTrUpd _ _ _ _ ⟨s.transcript, ch1, _, hl, hlt, by fperm hf,
        fun mR hmR => by
          obtain ⟨mA, mB, hu, hd, _, hmB⟩ := sep_iff.mp hmR
          obtain ⟨mC, mD, hu2, hd2, _, hmD⟩ := sep_iff.mp hmB
          obtain ⟨R', hR'⟩ := hmem mD hmD
          have hsep : (Eq mA ⋆ (Eq mC ⋆ (Eq (ch1.At p) ⋆ R'))) mR :=
            sep_iff.mpr ⟨mA, mB, hu, hd, rfl,
              sep_iff.mpr ⟨mC, mD, hu2, hd2, rfl, hR'⟩⟩
          exact ⟨Eq mA ⋆ Eq mC ⋆ R', by fperm hsep⟩,
        fun rc tr' m' hrc hm' => hP rc tr' m' hrc (sep_slice_repack hsPtr s.toBytes tr'.toBytes
          (s.set_transcript tr').toBytes 2752 48 248 R m' (SSL_HANDSHAKE.toBytes_length s)
          (SSL_TRANSCRIPT.toBytes_length tr') (by decide) (by decide)
          (SSL_HANDSHAKE.set_transcript_toBytes s tr') (by fperm hm'))⟩
    sym =>
      fsteps; fcall! hCiph; fsteps; fcall! hZeroAll; fsteps
      all_goals (
        fcall! hTrInitHs; fsteps
        all_goals tactic =>
          first
          | exact hQ mPtr xPtr _ 1#32 _ hmAddr hxAddr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
              (fun _ => rfl) (Or.inr rfl) (by fperm)
          | (have hch1Data : ch1.length = ch1Len.toNat ∧ ch1Len.toNat < 2 ^ 64 ∧
                (∀ mR, R mR → ∃ R', (Eq (ch1.At ch1Ptr) ⋆ R') mR) := by
              rcases hch1 with h0 | h0 | hok
              · subst h0; have : BitVec.toNat (0 : BitVec 64) < (0#64).toNat := ‹_›; simp at this
              · exact absurd h0 ‹¬ch1Ptr = 0›
              · exact hok
             have h1 := hch1Data.1; have h2 := hch1Data.2.1; have h3 := hch1Data.2.2
             sym =>
               fcall! hTrUpdHs; fsteps
               all_goals tactic =>
                 exact hQ mPtr xPtr _ _ _ hmAddr hxAddr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
                   (fun h => by
                     rcases h with h0 | h0
                     · subst h0
                       have : BitVec.toNat (0 : BitVec 64) < (0#64).toNat := ‹_›; simp at this
                     · exact absurd h0 ‹¬ch1Ptr = 0›)
                   (by first | exact Or.inl rfl | exact Or.inr rfl) (by fperm)))

/-! ## 3. Protocol Parsing, Alert Sealing, & Client FSM Step WPs (`Spec` Refinement) -/

/-- Exact RFC 8446 §4.4.3 `CertificateVerify` signing input (`130` B / `146` B):
`bssl_tls13_cert_verify_sig_input` writes `Spec.certVerifySigInput (isSrv ≠ 0#32) th` to `out146`
and stores `98 + th.length` into `*out_len` (`Func.wpRoInd`). -/
public theorem bssl_tls13_cert_verify_sig_input_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hGet : ∀ xs m P E, TrGetHashSpec xs m P E →
      Γ "bssl_transcript_get_hash" [i64, i64, i64] [i32] xs m P E)
    (hMcpy : ∀ xs m P E, MemcpySpec ro xs m P E →
      Γ "bssl_memcpy_u8" [i64, i64, i64] [] xs m P E)
    (hsPtr outPtr outLenPtr sPtr cPtr : BitVec 64) (isSrv : BitVec 32)
    (hs : SSL_HANDSHAKE) (out0 th : List UInt8) (oldLen : BitVec 64)
    (R R_ro0 R_ro1 : Mem 64 → Prop) (m : Mem 64)
    (hdisj : ∀ m' (bs : List UInt8), (Eq (hs.At hsPtr) ⋆ Eq (bs.At outPtr) ⋆
      cell64 outLenPtr (BitVec.ofNat 64 th.length) ⋆ R) m' → m'.inter ro.mem = ∅)
    (hSAddr : ro.addr
      "__cpp0_ro_LeanQbe_T_Examples_BoringSsl_Handshake_bssl_hs_fsm_4b01a6d8_str_0" = some sPtr)
    (hCAddr : ro.addr
      "__cpp0_ro_LeanQbe_T_Examples_BoringSsl_Handshake_bssl_hs_fsm_4b01a6d8_str_1" = some cPtr)
    (hSro : (Eq ((CbsCbb.asciiBytes "TLS 1.3, server CertificateVerify").At sPtr) ⋆ R_ro0) ro.mem)
    (hCro : (Eq ((CbsCbb.asciiBytes "TLS 1.3, client CertificateVerify").At cPtr) ⋆ R_ro1) ro.mem)
    (hthLen : th.length = 32 ∨ th.length = 48) (houtLen : out0.length = 98 + th.length)
    (hm : (Eq (hs.At hsPtr) ⋆ Eq (out0.At outPtr) ⋆ cell64 outLenPtr oldLen ⋆ R) m)
    (Q : Post [i32]) (X : XPost)
    (hQ : ∀ m', (Eq (hs.At hsPtr) ⋆ Eq ((certVerifySigInput (isSrv ≠ 0#32) th).At outPtr) ⋆
      cell64 outLenPtr (BitVec.ofNat 64 (98 + th.length)) ⋆ R) m' → Q (1#32, ()) m') :
    Func.wpRoInd ro Γ Ψ bssl_tls13_cert_verify_sig_input_body
      (hsPtr, isSrv, outPtr, outLenPtr, ()) m Q X := by
  have hmax : 98 + th.length < 2 ^ 64 := by omega
  have hGetHs : ∀ (xs : Tup Val [i64, i64, i64]) P E,
      (xs.1 = hsPtr + 48#64 ∧ xs.2.1 = outPtr + 98#64 ∧ xs.2.2.1 = outLenPtr ∧
        ∀ m', (Eq (hs.At hsPtr) ⋆ Eq ((out0.take 98 ++ th).At outPtr) ⋆
          cell64 outLenPtr (BitVec.ofNat 64 th.length) ⋆ R) m' → P (1#32, ()) m') →
      Γ "bssl_transcript_get_hash" [i64, i64, i64] [i32] xs m P E := by
    rintro ⟨a, b, c, ⟨⟩⟩ P E ⟨rfl, rfl, rfl, hP⟩
    have hfTr := sep_slice_focus hsPtr hs.toBytes 2752 48 248
      (Eq (out0.At outPtr) ⋆ cell64 c oldLen ⋆ R) m
      (SSL_HANDSHAKE.toBytes_length hs) (by decide) (by decide) (by fperm hm)
    rw [SSL_HANDSHAKE.slice_transcript] at hfTr
    have hfOut := sep_slice_focus outPtr out0 (98 + th.length) 98 th.length
      (Eq (hs.transcript.toBytes.At (hsPtr + 48#64)) ⋆
        Eq ((hs.toBytes.drop (48 + 248)).At (hsPtr + 48#64 + 248#64)) ⋆
        Eq ((hs.toBytes.take 48).At hsPtr) ⋆ cell64 c oldLen ⋆ R) m
      houtLen (by omega) hmax (by fperm hfTr)
    refine hGet _ _ _ _ ⟨hs.transcript, (out0.drop 98).take th.length, oldLen, th, true, _,
      hthLen, List.length_take_of_le (by simp [houtLen]), by fperm hfOut, fun m' hm' => hP m' ?_⟩
    have hrOut := sep_slice_repack outPtr out0 th (out0.take 98 ++ th) (98 + th.length) 98
      th.length (Eq (hs.transcript.toBytes.At (hsPtr + 48#64)) ⋆
        Eq ((hs.toBytes.drop (48 + 248)).At (hsPtr + 48#64 + 248#64)) ⋆
        Eq ((hs.toBytes.take 48).At hsPtr) ⋆ cell64 c (BitVec.ofNat 64 th.length) ⋆ R) m'
      houtLen rfl (by omega) hmax (by rw [List.drop_of_length_le (by omega), List.append_nil])
      (by fperm hm')
    have hrHs := sep_slice_repack hsPtr hs.toBytes hs.transcript.toBytes hs.toBytes 2752 48 248
      (Eq ((out0.take 98 ++ th).At outPtr) ⋆ cell64 c (BitVec.ofNat 64 th.length) ⋆ R) m'
      (SSL_HANDSHAKE.toBytes_length hs) (SSL_TRANSCRIPT.toBytes_length hs.transcript) (by decide)
      (by decide) (by have h := SSL_HANDSHAKE.set_transcript_toBytes hs hs.transcript
                      simpa [SSL_HANDSHAKE.set_transcript] using h) (by fperm hrOut)
    fperm hrHs
  have hS33 : (CbsCbb.asciiBytes "TLS 1.3, server CertificateVerify").length = 33 := by decide
  have hC33 : (CbsCbb.asciiBytes "TLS 1.3, client CertificateVerify").length = 33 := by decide
  dsimp only [Func.wpRoInd, bssl_tls13_cert_verify_sig_input_body]
  sym =>
    fsteps_nogrp; fcall! hGetHs; fsteps_nogrp
    ftactic =>
      rename_i m1 hm1
      refine wpRoInd_group1
        (fun n (xs : Tup Val [i64]) mL =>
          ∃ k, k ≤ 64 ∧ n = 64 - k ∧ xs = (BitVec.ofNat 64 k, ()) ∧
            (Eq (hs.At hsPtr) ⋆
              Eq ((List.replicate k (0x20 : UInt8) ++ (out0.take 98).drop k ++ th).At outPtr) ⋆
              cell64 outLenPtr (BitVec.ofNat 64 th.length) ⋆ R) mL)
        (fun J n xs mL hIH hInv => ?_) (fun J hJ => ?_)
      · rcases hInv with ⟨k, hkle, rfl, rfl, hmL⟩
        dsimp only [Blocks.get_here]
        let cur := List.replicate k (0x20 : UInt8) ++ (out0.take 98).drop k ++ th
        have hcurL : cur.length = 98 + th.length := by
          simp only [cur, List.length_append, List.length_replicate, List.length_drop,
            List.length_take_of_le (by omega : 98 ≤ out0.length)]; omega
        by_cases hklt : k < 64
        · have hltBv : (BitVec.ofNat 64 k).toNat < 64 := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
          have hst := store_byte_off outPtr cur (98 + th.length) k 0x20#8
            (Eq (hs.At hsPtr) ⋆ cell64 outLenPtr (BitVec.ofNat 64 th.length) ⋆ R) mL
            hcurL (by omega) hmax (by fperm hmL)
          have hsetEq : cur.set k (UInt8.ofNat (0x20#8).toNat) =
              List.replicate (k + 1) (0x20 : UInt8) ++ (out0.take 98).drop (k + 1) ++ th := by
            simp only [cur, List.set_eq_take_append_cons_drop,
              ite_eq_left (by omega : k < cur.length)]
            have htk : (List.replicate k (0x20 : UInt8) ++ (out0.take 98).drop k ++ th).take k =
                List.replicate k 0x20 := by
              rw [List.append_assoc, List.take_append_of_le_length (by simp),
                List.take_of_length_le (by simp)]
            have hdr :
                (List.replicate k (0x20 : UInt8) ++ (out0.take 98).drop k ++ th).drop (k + 1) =
                (out0.take 98).drop (k + 1) ++ th := by
              rw [List.append_assoc, List.drop_append]
              have hlk : (List.replicate k (0x20 : UInt8)).length = k := List.length_replicate
              rw [List.drop_of_length_le (by omega), List.nil_append, hlk,
                show k + 1 - k = 1 by omega, List.drop_append_of_le_length
                  (by simp [houtLen]; omega), List.drop_drop]
            rw [htk, hdr, List.replicate_succ', List.append_assoc, List.append_assoc]; rfl
          have hmN : (Eq (hs.At hsPtr) ⋆
              Eq ((List.replicate (k + 1) (0x20 : UInt8) ++ (out0.take 98).drop (k + 1) ++ th).At
                outPtr) ⋆ cell64 outLenPtr (BitVec.ofNat 64 th.length) ⋆ R)
              (storeMem mL i8 (outPtr + BitVec.ofNat 64 k) 0x20#8) := by
            rw [← hsetEq]; fperm hst.2
          dsimp only [wpRoInd, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, liftCmp,
            CmpOp.evalBits, i8, i32, i64]
          refine ⟨fun _ => ⟨hst.1, ?_⟩, fun hf => ?_⟩
          · rw [show BitVec.ofNat 64 k + BitVec.signExtend 64 (1 : BitVec 32) =
                BitVec.ofNat 64 (k + 1) by
              rw [show (1 : BitVec 32) = 1#32 from rfl, bv64_signExtend_one]
              simp only [BitVec.ofNat_add]]
            exact hIH (64 - (k + 1)) (BitVec.ofNat 64 (k + 1), ()) _ (by omega)
              ⟨k + 1, by omega, rfl, rfl, hmN⟩
          · exfalso; simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not] at hf
            exact hf hltBv
        · have hkeq : k = 64 := by omega
          subst hkeq
          have hCopyCtx : ∀ (pCtx : BitVec 64) (lbl : List UInt8) (hl33 : lbl.length = 33)
              (Rro : Mem 64 → Prop), (Eq (lbl.At pCtx) ⋆ Rro) ro.mem →
              ∀ (xs : Tup Val [i64, i64, i64]) P E,
                (xs.1 = outPtr + 64#64 ∧ xs.2.1 = pCtx ∧ xs.2.2.1 = 33 ∧
                  ∀ m', (Eq (hs.At hsPtr) ⋆
                    Eq ((List.replicate 64 (0x20 : UInt8) ++ lbl).At outPtr) ⋆
                    cell (t := i8) (outPtr + 97#64) ((out0[97]'(by omega)).toBitVec) ⋆
                    Eq (th.At (outPtr + 98#64)) ⋆
                    cell64 outLenPtr (BitVec.ofNat 64 th.length) ⋆ R) m' → P () m') →
                Γ "bssl_memcpy_u8" [i64, i64, i64] [] xs mL P E := by
            intro pCtx lbl hl33 Rro hroLbl
            rintro ⟨dst, src, n, ⟨⟩⟩ P E ⟨rfl, rfl, rfl, hP⟩
            have hdisjL : mL.inter ro.mem = ∅ := hdisj mL cur hmL
            have hf := sep_slice_focus outPtr cur (98 + th.length) 64 33
              (Eq (hs.At hsPtr) ⋆ cell64 outLenPtr (BitVec.ofNat 64 th.length) ⋆ R) mL
              hcurL (by omega) hmax (by fperm hmL)
            refine hMcpy _ _ _ _ ⟨(cur.drop 64).take 33, lbl, _,
              List.length_take_of_le (by rw [List.length_drop, hcurL]; omega), hl33, by decide, hf,
              Or.inr ⟨hdisjL, Rro, hroLbl⟩, fun m' hm' => hP m' ?_⟩
            have hrep := sep_slice_repack outPtr cur lbl
              ((List.replicate 64 (0x20 : UInt8) ++ lbl) ++ ([out0[97]'(by omega)] ++ th))
              (98 + th.length) 64 33
              (Eq (hs.At hsPtr) ⋆ cell64 outLenPtr (BitVec.ofNat 64 th.length) ⋆ R) m'
              hcurL hl33 (by omega) hmax
              (by have htk : cur.take 64 = List.replicate 64 (0x20 : UInt8) := by
                    simp only [cur, List.append_assoc]
                    rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
                  have hdr : cur.drop (64 + 33) = [out0[97]'(by omega)] ++ th := by
                    simp only [cur, List.append_assoc]; rw [List.drop_append]
                    have h64 : (List.replicate 64 (0x20 : UInt8)).length = 64 :=
                      List.length_replicate
                    rw [List.drop_of_length_le (by omega), List.nil_append, h64,
                      show 64 + 33 - 64 = 33 by omega,
                      List.drop_append_of_le_length (by simp [houtLen]), List.drop_drop,
                      show 64 + 33 = 97 by decide, List.drop_eq_getElem_cons (by simp [houtLen])]
                    simp [List.getElem_take, List.drop_of_length_le (List.length_take_le 98 out0)]
                  rw [htk, hdr, List.append_assoc]) (by fperm hm')
            have hl97 : (List.replicate 64 (0x20 : UInt8) ++ lbl).length = 97 := by simp [hl33]
            rw [Mem.At_append_sep _ _ outPtr
                (by simp only [hl97, List.length_append, List.length_singleton]; omega), hl97,
              Mem.At_append_sep _ _ (outPtr + 97#64) (by simp; omega), List.length_singleton,
              byte_At_eq_cell_i8, show outPtr + 97#64 + 1#64 = outPtr + 98#64 by bv_omega] at hrep
            fperm hrep
          have hrejoin : ∀ (lbl : List UInt8) (hl33 : lbl.length = 33) (m' : Mem 64),
              lbl = CbsCbb.asciiBytes (if isSrv ≠ 0#32 then
                "TLS 1.3, server CertificateVerify" else "TLS 1.3, client CertificateVerify") →
              (Eq (hs.At hsPtr) ⋆ Eq ((List.replicate 64 (0x20 : UInt8) ++ lbl).At outPtr) ⋆
                cell (t := i8) (outPtr + 97#64) 0#8 ⋆ Eq (th.At (outPtr + 98#64)) ⋆
                cell64 outLenPtr (98#64 + BitVec.ofNat 64 th.length) ⋆ R) m' →
              Q (1#32, ()) m' := by
            intro lbl hl33 m' hlbl hm'
            have hcv : certVerifySigInput (isSrv ≠ 0#32) th =
                (List.replicate 64 (0x20 : UInt8) ++ lbl) ++ ([0x00] ++ th) := by
              rw [hlbl]; cases h : decide (isSrv ≠ 0#32) <;>
                simp [certVerifySigInput, of_decide_eq_true, of_decide_eq_false, h,
                  List.append_assoc]
            have h1 : (Eq ((certVerifySigInput (isSrv ≠ 0#32) th).At outPtr) ⋆ Eq (hs.At hsPtr) ⋆
                cell64 outLenPtr (BitVec.ofNat 64 (98 + th.length)) ⋆ R) m' := by
              rw [hcv, Mem.At_append_sep _ _ outPtr (by simp [hl33]; omega),
                show (List.replicate 64 (0x20 : UInt8) ++ lbl).length = 97 by simp [hl33],
                Mem.At_append_sep _ _ (outPtr + 97#64) (by simp; omega), List.length_singleton,
                byte_At_eq_cell_i8, show (0x00 : UInt8).toBitVec = 0#8 from rfl,
                show outPtr + 97#64 + 1#64 = outPtr + 98#64 by bv_omega,
                show BitVec.ofNat 64 (98 + th.length) = 98#64 + BitVec.ofNat 64 th.length from
                  BitVec.ofNat_add 98 th.length]
              fperm hm'
            exact hQ m' (by fperm h1)
          by_cases hsrv : isSrv ≠ 0#32
          · have hCp := hCopyCtx sPtr _ hS33 R_ro0 hSro
            sym =>
              fsteps; fcall! hCp; fsteps
              tactic => exact hrejoin _ hS33 _ (by simp [hsrv]) (by fperm)
          · have hzero : isSrv = 0#32 := Classical.not_not.mp hsrv
            have hCp := hCopyCtx cPtr _ hC33 R_ro1 hCro
            sym =>
              fsteps; fcall! hCp; fsteps
              tactic => exact hrejoin _ hC33 _ (by simp [hzero]) (by fperm)
      · exact hJ 64 _ m1 ⟨0, by decide, rfl, rfl, by simpa using hm1⟩

private theorem fail_emit_merge_stack {abufPtr alenPtr : BitVec 64} {mBase mAb mCur : Mem 64}
    {P : Mem 64 → Prop} {abuf : List UInt8}
    (hAl : (Eq mAb ⋆ bytes alenPtr (Int.toBytes 8 (0#64).toInt)) mCur)
    (hAb : (Eq mBase ⋆ bytes abufPtr abuf) mAb) (hBase : P mBase) :
    (P ⋆ Eq (abuf.At abufPtr) ⋆ cell64 alenPtr 0#64) mCur := by
  obtain ⟨_, mAl, hu2, hd2, rfl, hAlb⟩ := sep_iff.mp hAl
  obtain ⟨_, mAb0, hu1, hd1, rfl, hAbb⟩ := sep_iff.mp hAb
  have h1 : (P ⋆ Eq (abuf.At abufPtr)) mAb := sep_iff.mpr ⟨mBase, mAb0, hu1, hd1, hBase, hAbb⟩
  have h2 : ((P ⋆ Eq (abuf.At abufPtr)) ⋆ cell64 alenPtr 0#64) mCur :=
    sep_iff.mpr ⟨mAb, mAl, hu2, hd2, h1, by rw [cell64_eq_bytes]; exact hAlb⟩
  fperm h2

private theorem fail_emit_pop_stack {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {Q : Post [i32]} {X : XPost} {abufPtr alenPtr : BitVec 64} {mOut : Mem 64}
    {P : Mem 64 → Prop} {abuf : List UInt8} {alVal : BitVec 64} {done1 : Cont []}
    {kOuter : Tup Val [] → Expr Val Cont [i32]}
    (habL : abuf.length = 2)
    (hdone1 : ∀ (res : Tup Val []) (mo : Mem 64),
      (∃ m', (Eq m' ⋆ region abufPtr 2) mo ∧ wpRoInd ro Γ Ψ Q X (kOuter res) m') →
      done1 res mo)
    (hm : ((P ⋆ Eq (abuf.At abufPtr)) ⋆ cell64 alenPtr alVal) mOut)
    (hk : ∀ mBase, P mBase → wpRoInd ro Γ Ψ Q X (kOuter ()) mBase) :
    ∃ m', (Eq m' ⋆ region alenPtr 8) mOut ∧
      wpRoInd ro Γ Ψ (fun r mo' => ∃ m'', (Eq m'' ⋆ region abufPtr 2) mo' ∧ Q r m'')
        (fun f cs xs => X f cs xs ⋆ region abufPtr 2)
        (.jump done1 ()) m' := by
  obtain ⟨m12, mAl, hu2, hd2, hm12, hAl⟩ := sep_iff.mp hm
  obtain ⟨mBase, mAb, hu1, hd1, hmBase, hAb⟩ := sep_iff.mp hm12
  refine ⟨m12, sep_iff.mpr ⟨m12, mAl, hu2, hd2, rfl, cell_to_region (b := 8) hAl⟩, ?_⟩
  dsimp only [wpRoInd]
  exact hdone1 () m12
    ⟨mBase, sep_iff.mpr ⟨mBase, mAb, hu1, hd1, rfl, ⟨abuf, habL, hAb.symm⟩⟩, hk mBase hmBase⟩

private theorem bytes6_at_cells (p : BitVec 64) (b0 b1 b2 b3 b4 b5 : UInt8) :
    Eq ([b0, b1, b2, b3, b4, b5].At p) =
      (cell (t := i8) p b0.toBitVec ⋆ cell (t := i8) (p + 1#64) b1.toBitVec ⋆
        cell (t := i8) (p + 2#64) b2.toBitVec ⋆ cell (t := i8) (p + 3#64) b3.toBitVec ⋆
        cell (t := i8) (p + 4#64) b4.toBitVec ⋆ cell (t := i8) (p + 5#64) b5.toBitVec) := by
  have h : [b0, b1, b2, b3, b4, b5] = [b0] ++ ([b1] ++ ([b2] ++ ([b3] ++ ([b4] ++ [b5])))) := rfl
  rw [h, Mem.At_append_sep _ _ _ (by simp), Mem.At_append_sep _ _ _ (by simp),
    Mem.At_append_sep _ _ _ (by simp), Mem.At_append_sep _ _ _ (by simp),
    Mem.At_append_sep _ _ _ (by simp)]
  simp only [List.length_singleton, byte_At_eq_cell_i8, BitVec.add_assoc]
  rw [show (1#64 + (1#64 + (1#64 + (1#64 + 1#64)))) = 5#64 from rfl,
    show (1#64 + (1#64 + (1#64 + 1#64))) = 4#64 from rfl,
    show (1#64 + (1#64 + 1#64)) = 3#64 from rfl, show (1#64 + 1#64) = 2#64 from rfl]
  funext m; exact propext ⟨fun hm => by fperm hm, fun hm => by fperm hm⟩

private theorem bytes7_at_cells (p : BitVec 64) (b0 b1 b2 b3 b4 b5 b6 : UInt8) :
    Eq ([b0, b1, b2, b3, b4, b5, b6].At p) =
      (cell (t := i8) p b0.toBitVec ⋆ cell (t := i8) (p + 1#64) b1.toBitVec ⋆
        cell (t := i8) (p + 2#64) b2.toBitVec ⋆ cell (t := i8) (p + 3#64) b3.toBitVec ⋆
        cell (t := i8) (p + 4#64) b4.toBitVec ⋆ cell (t := i8) (p + 5#64) b5.toBitVec ⋆
        cell (t := i8) (p + 6#64) b6.toBitVec) := by
  have h : [b0, b1, b2, b3, b4, b5, b6] = [b0, b1, b2, b3, b4, b5] ++ [b6] := rfl
  rw [h, Mem.At_append_sep _ _ _ (by simp), bytes6_at_cells, byte_At_eq_cell_i8]
  funext m; exact propext ⟨fun hm => by fperm hm, fun hm => by fperm hm⟩

/-- `bssl_tls13_fail_emit` seals an encrypted fatal alert (prepending middlebox-compat CCS
`[20, 3, 3, 0, 1, 1]` when `is_server = 0 ∧ ccs_sent = 0 ∧ in_handshake ≠ 0`) BEFORE invoking
`bssl_tls13_fail_closed` to wipe all keys, or emits a 7-byte plaintext alert when unencrypted and
`allow_plain ≠ 0`, returning `-alert` (`Func.wpRoInd`). -/
public theorem bssl_tls13_fail_emit_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hSeal : ∀ xs m P E, SealRecordSpec xs m P E →
      Γ "bssl_tls_seal_record" [i64, i64, i64, i64, i64, i64] [i64] xs m P E)
    (hFail : ∀ xs m P E, FailClosedSpec xs m P E →
      Γ "bssl_tls13_fail_closed" [i64, i32] [] xs m P E)
    (hsPtr outPtr outLenPtr : BitVec 64) (alert : BitVec 32) (allowPlain : BitVec 8)
    (hs : SSL_HANDSHAKE) (R : Mem 64 → Prop) (m : Mem 64)
    (Q : Post [i32]) (X : XPost)
    (hpre :
      ((outPtr = 0#64 ∨ outLenPtr = 0#64) ∧ (Eq (hs.At hsPtr) ⋆ R) m ∧
        ∀ hs' m', HsFailClosedPost hs' alert → (Eq (hs'.At hsPtr) ⋆ R) m' → Q (-alert, ()) m') ∨
      (outPtr ≠ 0#64 ∧ outLenPtr ≠ 0#64 ∧ hs.write_aead.ctx.aead = 0#64 ∧ allowPlain ≠ 0#8 ∧
        ∃ (out0 : List UInt8) (oldLen : BitVec 64), out0.length = 7 ∧
          (Eq (hs.At hsPtr) ⋆ Eq (out0.At outPtr) ⋆ cell64 outLenPtr oldLen ⋆ R) m ∧
          ∀ hs' m', HsFailClosedPost hs' alert →
            let plainAl : List UInt8 :=
              [21, 3, 3, 0, 2, 2, UInt8.ofNat (BitVec.truncate 8 (alert &&& 0xff#32)).toNat]
            (Eq (hs'.At hsPtr) ⋆ Eq (plainAl.At outPtr) ⋆ cell64 outLenPtr 7#64 ⋆ R) m' →
            Q (-alert, ()) m') ∨
      (outPtr ≠ 0#64 ∧ outLenPtr ≠ 0#64 ∧ hs.write_aead.ctx.aead ≠ 0#64 ∧
        ∃ (out0 : List UInt8) (oldLen : BitVec 64), out0.length = 32 ∧
          (Eq (hs.At hsPtr) ⋆ Eq (out0.At outPtr) ⋆ cell64 outLenPtr oldLen ⋆ R) m ∧
          ∀ (hs' : SSL_HANDSHAKE) (out' : List UInt8) (nOut : BitVec 64) m',
            HsFailClosedPost hs' alert → out'.length = 32 →
            (hs.is_server = 0#8 ∧ hs.ccs_sent = 0#8 ∧ hs.in_handshake ≠ 0#8 →
              out'.take 6 = [20, 3, 3, 0, 1, 1]) →
            (Eq (hs'.At hsPtr) ⋆ Eq (out'.At outPtr) ⋆ cell64 outLenPtr nOut ⋆ R) m' →
            Q (-alert, ()) m')) :
    Func.wpRoInd ro Γ Ψ bssl_tls13_fail_emit_body
      (hsPtr, alert, outPtr, outLenPtr, allowPlain, ()) m Q X := by
  dsimp only [Func.wpRoInd, bssl_tls13_fail_emit_body]
  rcases hpre with ⟨hnull, hm, hQ⟩ | ⟨ho, hl, ha0, hap, out0, oldLen, houtL, hm, hQ⟩ |
    ⟨ho, hl, haNz, out0, oldLen, houtL, hm, hQ⟩
  · rcases hnull with rfl | rfl
    · sym => fsteps; fcall! hFail; fsteps; tactic => exact hQ _ _ ‹_› (by fperm)
    · sym => fsteps; all_goals (fcall! hFail; fsteps; tactic => exact hQ _ _ ‹_› (by fperm))
  · have hap32 : BitVec.setWidth 32 allowPlain ≠ 0#32 := (bv8_zext32_ne_zero _).mpr hap
    obtain ⟨b0, b1, b2, b3, b4, b5, b6, rfl⟩ : ∃ b0 b1 b2 b3 b4 b5 b6,
        out0 = [b0, b1, b2, b3, b4, b5, b6] := by
      rcases out0 with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | _⟩⟩⟩⟩⟩⟩⟩
      all_goals (try simp at houtL)
      exact ⟨b0, b1, b2, b3, b4, b5, b6, rfl⟩
    rw [bytes7_at_cells] at hm
    sym =>
      fsteps; fcall! hFail; fsteps
      tactic =>
        refine hQ _ _ ‹_› ?_; rw [bytes7_at_cells]
        have hbv : (UInt8.ofNat (BitVec.truncate 8 (alert &&& 0xff#32)).toNat).toBitVec =
            BitVec.truncate 8 (alert &&& 0xff#32) := by
          apply BitVec.eq_of_toNat_eq
          rw [UInt8.toNat_toBitVec, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (BitVec.isLt _)]
        rw [hbv]; fperm
  · have hSealHs : ∀ (ccsOff : Nat) (hccs : ccsOff = 0 ∨ ccsOff = 6)
        (xs : Tup Val [i64, i64, i64, i64, i64, i64]) mS P E,
        (xs.1 = hsPtr + 904#64 ∧ xs.2.1 = 21 ∧ xs.2.2.2.1 = 2 ∧
          xs.2.2.2.2.1 = outPtr + BitVec.ofNat 64 ccsOff ∧
          ∃ (s : SSL_HANDSHAKE) (abuf outCur : List UInt8) (al0 : BitVec 64) (Rs : Mem 64 → Prop),
            abuf.length = 2 ∧ outCur.length = 32 ∧
            (Eq (s.At hsPtr) ⋆ Eq (abuf.At xs.2.2.1) ⋆ Eq (outCur.At outPtr) ⋆
              cell64 xs.2.2.2.2.2.1 al0 ⋆ Rs) mS ∧
            ∀ (rc : BitVec 64) (actx' : SSL_AEAD_CTX) (sealed : List UInt8) m',
              sealed.length = 32 - ccsOff →
              (Eq ((s.set_write_aead actx').At hsPtr) ⋆ Eq (abuf.At xs.2.2.1) ⋆
                Eq ((outCur.take ccsOff ++ sealed).At outPtr) ⋆
                cell64 xs.2.2.2.2.2.1 (if rc.toInt > 0 then rc else 0#64) ⋆ Rs) m' →
              P (rc, ()) m') →
        Γ "bssl_tls_seal_record" [i64, i64, i64, i64, i64, i64] [i64] xs mS P E := by
      intro ccsOff hccs
      rintro ⟨a, cp, pt, pl, op, ol, ⟨⟩⟩ mS P E
        ⟨rfl, rfl, rfl, rfl, s, abuf, outCur, al0, Rs, habL, houtC, hmS, hP⟩
      have h2nat : (2 : BitVec 64).toNat = 2 := rfl
      have hdropL : ((outCur.drop ccsOff).take (32 - ccsOff)).length = 32 - ccsOff :=
        List.length_take_of_le (by rw [List.length_drop, houtC]; omega)
      have hfWa := sep_slice_focus hsPtr s.toBytes 2752 904 608
        (Eq (abuf.At pt) ⋆ Eq (outCur.At outPtr) ⋆ cell64 ol al0 ⋆ Rs) mS
        (SSL_HANDSHAKE.toBytes_length s) (by decide) (by decide) (by fperm hmS)
      rw [SSL_HANDSHAKE.slice_write_aead] at hfWa
      have hfOut := sep_slice_focus outPtr outCur 32 ccsOff (32 - ccsOff)
        (Eq (s.write_aead.toBytes.At (hsPtr + 904#64)) ⋆
          Eq ((s.toBytes.drop (904 + 608)).At (hsPtr + 904#64 + 608#64)) ⋆
          Eq ((s.toBytes.take 904).At hsPtr) ⋆ Eq (abuf.At pt) ⋆ cell64 ol al0 ⋆ Rs) mS
        houtC (by omega) (by decide) (by fperm hfWa)
      refine hSeal _ _ _ _ ⟨s.write_aead, abuf, (outCur.drop ccsOff).take (32 - ccsOff), al0, _,
        by rw [h2nat]; exact habL, by rw [h2nat]; decide, by rw [hdropL, h2nat]; omega,
        by rw [hdropL]; omega, by fperm hfOut,
        fun rc actx' sealed m' hsL _ hm' => hP rc actx' sealed m' (by rw [hdropL] at hsL; exact hsL)
          ?_⟩
      have hsL' : sealed.length = 32 - ccsOff := by rw [hdropL] at hsL; exact hsL
      have hrOut := sep_slice_repack outPtr outCur sealed (outCur.take ccsOff ++ sealed) 32 ccsOff
        (32 - ccsOff) (Eq (actx'.toBytes.At (hsPtr + 904#64)) ⋆
          Eq ((s.toBytes.drop (904 + 608)).At (hsPtr + 904#64 + 608#64)) ⋆
          Eq ((s.toBytes.take 904).At hsPtr) ⋆ Eq (abuf.At pt) ⋆
          cell64 ol (if rc.toInt > 0 then rc else 0#64) ⋆ Rs) m' houtC hsL' (by omega) (by decide)
        (by rw [show ccsOff + (32 - ccsOff) = 32 by omega, List.drop_of_length_le (by omega),
              List.append_nil]) (by fperm hm')
      have hrHs := sep_slice_repack hsPtr s.toBytes actx'.toBytes (s.set_write_aead actx').toBytes
        2752 904 608 (Eq (abuf.At pt) ⋆ Eq ((outCur.take ccsOff ++ sealed).At outPtr) ⋆
          cell64 ol (if rc.toInt > 0 then rc else 0#64) ⋆ Rs) m'
        (SSL_HANDSHAKE.toBytes_length s) (SSL_AEAD_CTX.toBytes_length actx') (by decide) (by decide)
        (SSL_HANDSHAKE.set_write_aead_toBytes s actx') (by fperm hrOut)
      fperm hrHs
    have hQ' : ∀ (hs' : SSL_HANDSHAKE) (out' : List UInt8) (nOut : BitVec 64) m',
        (Eq (out'.At outPtr) ⋆ (Eq (hs'.At hsPtr) ⋆ (cell64 outLenPtr nOut ⋆ R))) m' →
        HsFailClosedPost hs' alert → out'.length = 32 →
        (hs.is_server = 0#8 ∧ hs.ccs_sent = 0#8 ∧ hs.in_handshake ≠ 0#8 →
          out'.take 6 = [20, 3, 3, 0, 1, 1]) → Q (-alert, ()) m' :=
      fun hs' out' nOut m' hm' hfc hl hc => hQ hs' out' nOut m' hfc hl hc (by fperm hm')
    by_cases hccs : hs.is_server = 0#8 ∧ hs.ccs_sent = 0#8 ∧ hs.in_handshake ≠ 0#8
    · obtain ⟨hcli, hnccs, hinhs⟩ := hccs
      have hinhs32 : BitVec.setWidth 32 hs.in_handshake ≠ 0#32 := (bv8_zext32_ne_zero _).mpr hinhs
      have hSeal6 := hSealHs 6 (Or.inr rfl)
      have houtSplit : (Eq ((out0.take 6).At outPtr) ⋆ Eq ((out0.drop 6).At (outPtr + 6#64)) ⋆
          Eq (hs.At hsPtr) ⋆ cell64 outLenPtr oldLen ⋆ R) m := by
        have h := Mem.At_append_sep (out0.take 6) (out0.drop 6) outPtr (by simp [houtL])
        rw [List.take_append_drop, List.length_take_of_le (by omega)] at h; rw [h] at hm; fperm hm
      obtain ⟨b0, b1, b2, b3, b4, b5, htk6⟩ : ∃ b0 b1 b2 b3 b4 b5,
          out0.take 6 = [b0, b1, b2, b3, b4, b5] := by
        have hl6 : (out0.take 6).length = 6 := List.length_take_of_le (by omega)
        rcases h : out0.take 6 with
          _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | _⟩⟩⟩⟩⟩⟩
        all_goals (try simp [h] at hl6)
        exact ⟨b0, b1, b2, b3, b4, b5, rfl⟩
      rw [htk6, bytes6_at_cells] at houtSplit; clear hm
      sym =>
        fsteps
        ftactic =>
          refine wpRoInd_name_stack2 2 8 fun abufPtr alenPtr mCur habEq halEq hmEq => ?_
          subst habEq; subst halEq
          let outCcs : List UInt8 := [20, 3, 3, 0, 1, 1] ++ out0.drop 6
          have houtCcsL : outCcs.length = 32 := by simp [outCcs, houtL]
          have hmerge : ∃ (abuf : List UInt8), abuf.length = 2 ∧
              (Eq ((hs.set_ccs_sent 1#8).At hsPtr) ⋆ Eq (abuf.At abufPtr) ⋆ Eq (outCcs.At outPtr) ⋆
                cell64 alenPtr 0#64 ⋆ cell64 outLenPtr 0#64 ⋆ R) mCur := by
            have hEx : ∃ (mAb mBase : Mem 64) (abuf : List UInt8),
                (Eq mAb ⋆ bytes alenPtr (Int.toBytes 8 (0#64).toInt)) mCur ∧
                (Eq mBase ⋆ bytes abufPtr abuf) mAb ∧ abuf.length = 2 ∧
                (Eq ((hs.set_ccs_sent 1#8).At hsPtr) ⋆ Eq (outCcs.At outPtr) ⋆
                  cell64 outLenPtr 0#64 ⋆ R) mBase := by
              rw [hmEq]
              refine ⟨_, _, _, ‹(Eq _ ⋆ bytes alenPtr (Int.toBytes 8 (0#64).toInt)) _›,
                ‹(Eq _ ⋆ bytes abufPtr _) _›, by simp only [Int.toBytes_length] at *; omega, ?_⟩
              rw [show outCcs = [20, 3, 3, 0, 1, 1] ++ out0.drop 6 from rfl,
                Mem.At_append_sep _ _ _ (by simp [houtL]), bytes6_at_cells]; fperm
            rcases hEx with ⟨mAb, mBase, abuf, hAl, hAb, habL, hBase⟩
            exact ⟨abuf, habL, by fperm (fail_emit_merge_stack hAl hAb hBase)⟩
          rcases hmerge with ⟨abuf, habL, hmCcs⟩
          sym =>
            fcall! hSeal6; fsteps
            all_goals (
              tactic =>
                refine fail_emit_pop_stack habL ‹_› (by fperm) fun mBase hmBase => ?_
                sym =>
                  fsteps; fcall! hFail; fsteps
                  tactic =>
                    refine hQ' _ _ _ _ ‹_› ‹_› ?_ (fun _ => by
                      rw [List.take_append_of_le_length (by simp [outCcs])]; rfl)
                    rw [List.length_append, List.length_take]
                    simp only [outCcs, List.length_append, List.length_cons, List.length_nil,
                      List.length_drop, houtL]; omega)
    · have hSeal0 := hSealHs 0 (Or.inl rfl)
      sym =>
        fsteps
        all_goals (
          ftactic =>
            refine wpRoInd_name_stack2 2 8 fun abufPtr alenPtr mCur habEq halEq hmEq => ?_
            subst habEq; subst halEq
            have hmerge : ∃ (abuf : List UInt8), abuf.length = 2 ∧
                (Eq (hs.At hsPtr) ⋆ Eq (abuf.At abufPtr) ⋆ Eq (out0.At outPtr) ⋆
                  cell64 alenPtr 0#64 ⋆ cell64 outLenPtr 0#64 ⋆ R) mCur := by
              have hEx : ∃ (mAb mBase : Mem 64) (abuf : List UInt8),
                  (Eq mAb ⋆ bytes alenPtr (Int.toBytes 8 (0#64).toInt)) mCur ∧
                  (Eq mBase ⋆ bytes abufPtr abuf) mAb ∧ abuf.length = 2 ∧
                  (Eq (hs.At hsPtr) ⋆ Eq (out0.At outPtr) ⋆ cell64 outLenPtr 0#64 ⋆ R) mBase := by
                rw [hmEq]
                exact ⟨_, _, _, ‹(Eq _ ⋆ bytes alenPtr (Int.toBytes 8 (0#64).toInt)) _›,
                  ‹(Eq _ ⋆ bytes abufPtr _) _›, by simp only [Int.toBytes_length] at *; omega,
                  by fperm⟩
              rcases hEx with ⟨mAb, mBase, abuf, hAl, hAb, habL, hBase⟩
              exact ⟨abuf, habL, by fperm (fail_emit_merge_stack hAl hAb hBase)⟩
            rcases hmerge with ⟨abuf, habL, hmCcs⟩
            sym =>
              fcall! hSeal0; fsteps
              all_goals (
                tactic =>
                  refine fail_emit_pop_stack habL ‹_› (by fperm) fun mBase hmBase => ?_
                  sym =>
                    fsteps; fcall! hFail; fsteps
                    tactic =>
                      refine hQ' _ _ _ _ ‹_› ‹_› ?_ (fun hc => absurd hc hccs)
                      rw [List.length_append, List.take_zero, List.length_nil, Nat.zero_add]
                      omega))

/-! ## 4. Top-Level Client FSM, `.data.rel.ro` Dispatch, Witnesses, & `#assert_std3` -/

/-- `bssl_tls13_expect_flight` returns `1` iff `hs->dead == 0` (`Func.wpRoInd`). -/
public theorem bssl_tls13_expect_flight_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hsPtr : BitVec 64) (hs : SSL_HANDSHAKE) (R : Mem 64 → Prop) (m : Mem 64)
    (Q : Post [i32]) (X : XPost) (hm : (Eq (hs.At hsPtr) ⋆ R) m)
    (hQ : Q (if hs.dead = 0#8 then 1#32 else 0#32, ()) m) :
    Func.wpRoInd ro Γ Ψ bssl_tls13_expect_flight_body (hsPtr, ()) m Q X := by
  dsimp only [Func.wpRoInd, bssl_tls13_expect_flight_body]
  sym =>
    fsteps
    · tactic =>
        have hz : hs.dead = 0#8 :=
          Classical.byContradiction fun hne => (bv8_zext32_ne_zero _).mpr hne ‹_›
        simpa [hz] using hQ
    · tactic =>
        have hnz : hs.dead ≠ 0#8 := (bv8_zext32_ne_zero _).mp ‹_›
        simpa [hnz] using hQ

/-- `bssl_tls13_expect_flight` returns `0` whenever `hs->dead != 0` (`hsStateToSpec = .hsDead`). -/
public theorem bssl_tls13_expect_flight_dead_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hsPtr : BitVec 64) (hs : SSL_HANDSHAKE) (R : Mem 64 → Prop) (m : Mem 64)
    (Q : Post [i32]) (X : XPost) (hdead : hs.dead ≠ 0#8) (hm : (Eq (hs.At hsPtr) ⋆ R) m)
    (hQ : hsStateToSpec hs.state hs.dead = .hsDead → Q (0#32, ()) m) :
    Func.wpRoInd ro Γ Ψ bssl_tls13_expect_flight_body (hsPtr, ()) m Q X :=
  bssl_tls13_expect_flight_wp ro Γ Ψ hsPtr hs R m Q X hm (by
    simpa [hdead] using hQ (hsStateToSpec_dead (Or.inl hdead)))

/-- `hs_expect_flight` loads `hs->method->expect_flight` from `.data.rel.ro` (`+8`) and
dispatches via `.callInd` (`Func.wpRoInd`). -/
public theorem hs_expect_flight_ind_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hsPtr expFn : BitVec 64) (hs : SSL_HANDSHAKE) (methBs : List UInt8)
    (R R_ro : Mem 64 → Prop) (m : Mem 64) (Q : Post [i32]) (X : XPost)
    (hdisj : m.inter ro.mem = ∅) (hmethL : methBs.length = 40)
    (hslot : (methBs.drop 8).take 8 = Int.toBytes 8 expFn.toInt)
    (hro : (Eq (methBs.At hs.method) ⋆ R_ro) ro.mem) (hm : (Eq (hs.At hsPtr) ⋆ R) m)
    (hExp : Ψ expFn [i64] [i32] (hsPtr, ()) m Q X) :
    Func.wpRoInd ro Γ Ψ hs_expect_flight_body (hsPtr, ()) m Q X := by
  have hld : BitVec.ofInt 64 (Int.ofBytes ((methBs.drop 8).take 8)) = expFn := by
    rw [hslot]; exact BitVec.ofInt_ofBytes_toBytes 64 8 rfl expFn
  dsimp only [Func.wpRoInd, hs_expect_flight_body]
  sym =>
    fsteps
    ftactic => exact FC.Head.head_wpRoInd_callInd_ret hld rfl (by funext ⟨_, ⟨⟩⟩ _; rfl) hExp

/-- `bssl_tls13_client_step` on any `DEAD` handshake (`dead ≠ 0 ∨ state = 255`) zeroes `*out_len`,
sets `wait = 0` (`BSSL_WAIT_ERROR`), returns `-80`, and refines `Spec.ssl_dead_absorbing`. -/
public theorem bssl_tls13_client_step_dead_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hsPtr inPtr inLen outPtr outLenPtr oldLen : BitVec 64) (hs : SSL_HANDSHAKE)
    (R : Mem 64 → Prop) (m : Mem 64) (Q : Post [i32]) (X : XPost)
    (hdead : hs.dead ≠ 0#8 ∨ hs.state = 255#32)
    (hm : (Eq (hs.At hsPtr) ⋆ cell64 outLenPtr oldLen ⋆ R) m)
    (hQ : ∀ m', hsStateToSpec (hs.set_wait 0#32).state (hs.set_wait 0#32).dead = .hsDead →
      (∀ st ev, st.hsState = hsStateToSpec hs.state hs.dead → tls13ClientStep st ev = st) →
      (Eq ((hs.set_wait 0#32).At hsPtr) ⋆ cell64 outLenPtr 0#64 ⋆ R) m' → Q (-80#32, ()) m') :
    Func.wpRoInd ro Γ Ψ bssl_tls13_client_step_body
      (hsPtr, inPtr, inLen, outPtr, outLenPtr, ()) m Q X := by
  have hsp : hsStateToSpec hs.state hs.dead = .hsDead := hsStateToSpec_dead hdead
  have hsp' : hsStateToSpec (hs.set_wait 0#32).state (hs.set_wait 0#32).dead = .hsDead :=
    hsStateToSpec_dead hdead
  have habs : ∀ st ev, st.hsState = hsStateToSpec hs.state hs.dead → tls13ClientStep st ev = st :=
    fun st ev hst => ssl_dead_absorbing st ev (hst.trans hsp)
  dsimp only [Func.wpRoInd, bssl_tls13_client_step_body]
  rcases hdead with hd | hs255
  · have hd32 : BitVec.setWidth 32 hs.dead ≠ 0#32 := (bv8_zext32_ne_zero _).mpr hd
    sym => fsteps; all_goals tactic => first | exact hsp' | exact habs | fperm
  · sym => fsteps; all_goals tactic => first | exact hsp' | exact habs | fperm

/-- `bssl_tls13_client_step` on a live `DONE` handshake (`dead = 0 ∧ state = 14`) zeroes
`*out_len`, sets `wait = 1` (`BSSL_WAIT_OK`), and returns `1` (`Func.wpRoInd`). -/
public theorem bssl_tls13_client_step_done_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hsPtr inPtr inLen outPtr outLenPtr oldLen : BitVec 64) (hs : SSL_HANDSHAKE)
    (R : Mem 64 → Prop) (m : Mem 64) (Q : Post [i32]) (X : XPost)
    (halive : hs.dead = 0#8) (hdone : hs.state = 14#32)
    (hm : (Eq (hs.At hsPtr) ⋆ cell64 outLenPtr oldLen ⋆ R) m)
    (hQ : ∀ m', hsStateToSpec (hs.set_wait 1#32).state (hs.set_wait 1#32).dead = .done →
      (Eq ((hs.set_wait 1#32).At hsPtr) ⋆ cell64 outLenPtr 0#64 ⋆ R) m' → Q (1#32, ()) m') :
    Func.wpRoInd ro Γ Ψ bssl_tls13_client_step_body
      (hsPtr, inPtr, inLen, outPtr, outLenPtr, ()) m Q X := by
  have hsp' : hsStateToSpec (hs.set_wait 1#32).state (hs.set_wait 1#32).dead = .done := by
    simpa [SSL_HANDSHAKE.set_wait, halive, hdone] using hsStateToSpec_live_14
  dsimp only [Func.wpRoInd, bssl_tls13_client_step_body]
  sym => fsteps; all_goals tactic => first | exact hsp' | fperm

/-- Modular callee spec for `bssl_tls13_fail_emit` inside `bssl_tls13_client_step`. -/
@[expose] public def FailEmitSpec : Spec [i64, i32, i64, i64, i8] [i32] :=
  fun (hsPtr, alert, _outPtr, outLenPtr, _allowPlain, ()) m Q _ =>
    ∃ (hs : SSL_HANDSHAKE) (ol : BitVec 64) (R : Mem 64 → Prop),
      (Eq (hs.At hsPtr) ⋆ cell64 outLenPtr ol ⋆ R) m ∧
      ∀ (hs' : SSL_HANDSHAKE) (ol' : BitVec 64) m', HsFailClosedPost hs' alert →
        (Eq (hs'.At hsPtr) ⋆ cell64 outLenPtr ol' ⋆ R) m' → Q (-alert, ()) m'

/-- Modular callee spec for `hs_step_encrypted_ext_inner` on a valid EncryptedExtensions frame. -/
@[expose] public def StepEeInnerSpec : Spec [i64, i64, i64] [i32] :=
  fun (hsPtr, inPtr, inLen, ()) m Q _ =>
    ∃ (hs : SSL_HANDSHAKE) (msg : List UInt8) (R : Mem 64 → Prop),
      hs.dead = 0#8 ∧ hs.state = 3#32 ∧ msg.length = inLen.toNat ∧
      (Eq (hs.At hsPtr) ⋆ Eq (msg.At inPtr) ⋆ R) m ∧
      ∀ (hs' : SSL_HANDSHAKE) m', hs'.dead = 0#8 → hs'.state = 4#32 →
        (Eq (hs'.At hsPtr) ⋆ Eq (msg.At inPtr) ⋆ R) m' → Q (1#32, ()) m'

/-- `bssl_tls13_client_step` on live handshake states explicitly refines `Spec.tls13ClientStep`:
(1) framing error `inLen < 4` fails closed with `-50` (`DECODE_ERROR`);
(2) state `3` (`readEncryptedExtensions`) with `mtype ≠ 8` fails closed with `-10`;
(3) state `3` with `mtype = 8` dispatches `hs_step_encrypted_ext_inner`, advancing `3 → 4`
matching `(Spec.tls13ClientStep st (.encryptedExtensions msg)).hsState` (`Func.wpRoInd`). -/
public theorem bssl_tls13_client_step_step_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hU24 : ∀ xs m P E, HsReadU24Spec xs m P E → Γ "hs_read_u24" [i64] [i32] xs m P E)
    (hEmit : ∀ xs m P E, FailEmitSpec xs m P E →
      Γ "bssl_tls13_fail_emit" [i64, i32, i64, i64, i8] [i32] xs m P E)
    (hEe : ∀ xs m P E, StepEeInnerSpec xs m P E →
      Γ "hs_step_encrypted_ext_inner" [i64, i64, i64] [i32] xs m P E)
    (hsPtr inPtr inLen outPtr outLenPtr oldLen : BitVec 64) (hs : SSL_HANDSHAKE)
    (R : Mem 64 → Prop) (m : Mem 64) (Q : Post [i32]) (X : XPost)
    (halive : hs.dead = 0#8) (hndead : hs.state ≠ 255#32) (hndone : hs.state ≠ 14#32)
    (hcase :
      (inLen.toNat < 4 ∧ (Eq (hs.At hsPtr) ⋆ cell64 outLenPtr oldLen ⋆ R) m ∧
        ∀ (hs' : SSL_HANDSHAKE) ol' m', HsFailClosedPost hs' 50#32 →
          hsStateToSpec hs'.state hs'.dead = .hsDead →
          (Eq (hs'.At hsPtr) ⋆ cell64 outLenPtr ol' ⋆ R) m' → Q (-50#32, ()) m') ∨
      (hs.state = 3#32 ∧ ∃ (msg : List UInt8) (_ : msg.length = inLen.toNat)
        (hge4 : 4 ≤ msg.length) (_ : msg.length < 16777216),
        readU24Bv (msg[1]'(by omega)) (msg[2]'(by omega)) (msg[3]'(by omega)) =
          BitVec.ofNat 32 (msg.length - 4) ∧
        (Eq (hs.At hsPtr) ⋆ Eq (msg.At inPtr) ⋆ cell64 outLenPtr oldLen ⋆ R) m ∧
        ((msg[0]'(by omega) ≠ 8 ∧ ∀ (hs' : SSL_HANDSHAKE) ol' m', HsFailClosedPost hs' 10#32 →
            (∀ st, st.hsState = hsStateToSpec hs.state hs.dead →
              (tls13ClientStep st (.certificateRequest msg)).hsState = .hsDead ∧
              (tls13ClientStep st (.certificateRequest msg)).lastAlert = sslAdUnexpectedMessage) →
            (Eq (hs'.At hsPtr) ⋆ Eq (msg.At inPtr) ⋆ cell64 outLenPtr ol' ⋆ R) m' →
            Q (-10#32, ()) m') ∨
         (msg[0]'(by omega) = 8 ∧ ∀ (hs' : SSL_HANDSHAKE) m', hs'.dead = 0#8 → hs'.state = 4#32 →
            (∀ st, st.hsState = hsStateToSpec hs.state hs.dead →
              hsStateToSpec hs'.state hs'.dead =
                (tls13ClientStep st (.encryptedExtensions msg)).hsState) →
            (Eq (hs'.At hsPtr) ⋆ Eq (msg.At inPtr) ⋆ cell64 outLenPtr 0#64 ⋆ R) m' →
            Q (1#32, ()) m')))) :
    Func.wpRoInd ro Γ Ψ bssl_tls13_client_step_body
      (hsPtr, inPtr, inLen, outPtr, outLenPtr, ()) m Q X := by
  dsimp only [Func.wpRoInd, bssl_tls13_client_step_body]
  rcases hcase with ⟨hshort, hm, hQ⟩ | ⟨hst3, msg, hml, hge4, hlt24, hu24, hm, hbr⟩
  · have hult : BitVec.ult inLen 4#64 = true := by
      simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq]; omega
    sym =>
      fsteps; all_goals (try (tactic => exact absurd hult ‹_›))
      all_goals (
        ftactic =>
          exact FC.Head.head_wpRoInd_call_ret rfl (by funext ⟨_, ⟨⟩⟩ _; rfl)
            (hEmit _ _ _ _ ⟨hs, 0#64, R, by fperm, fun hs' ol' m'' hfc hm'' =>
              hQ hs' ol' m'' hfc (hsStateToSpec_dead (Or.inr hfc.1)) hm''⟩))
  · have hultF : BitVec.ult inLen 4#64 = false := by
      simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
    have h4add : 4#64 + BitVec.setWidth 64 (BitVec.ofNat 32 (msg.length - 4)) = inLen := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, bv_zext_toNat (by decide), BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    have hU24C : ∀ (xs : Tup Val [i64]) m' P E,
        (xs.1 = inPtr + 1#64 ∧ (∃ R', (Eq (msg.At inPtr) ⋆ R') m') ∧
          P (BitVec.ofNat 32 (msg.length - 4), ()) m') → Γ "hs_read_u24" [i64] [i32] xs m' P E := by
      rintro ⟨p, ⟨⟩⟩ m' P E ⟨rfl, ⟨R', hm'⟩, hP⟩
      have hf := sep_slice_focus inPtr msg msg.length 1 3 R' m' rfl (by omega) (by omega) hm'
      have htk : (msg.drop 1).take 3 =
          [msg[1]'(by omega), msg[2]'(by omega), msg[3]'(by omega)] := by
        rw [List.drop_eq_getElem_cons (by omega), List.take_succ_cons,
          List.drop_eq_getElem_cons (by omega), List.take_succ_cons,
          List.drop_eq_getElem_cons (by omega), List.take_succ_cons, List.take_zero]
      rw [htk] at hf
      exact hU24 _ _ _ _ ⟨msg[1]'(by omega), msg[2]'(by omega), msg[3]'(by omega), _, hf,
        by rw [hu24]; exact hP⟩
    have htk1 : BitVec.ofInt 8 (Int.ofBytes (msg.take 1)) = (msg[0]'(by omega)).toBitVec := by
      rw [ofInt_ofBytes_take1_zero_getD]
      simp [List.getD, List.getElem?_eq_getElem (by omega : 0 < msg.length)]
    rcases hbr with ⟨hmtNe, hQ⟩ | ⟨hmtEq, hQ⟩
    · have hmt32 : BitVec.setWidth 32 (BitVec.ofInt 8 (Int.ofBytes (msg.take 1))) ≠ 8#32 := by
        rw [htk1]; intro heq; apply hmtNe; apply UInt8.eq_of_toBitVec_eq
        apply BitVec.eq_of_toNat_eq
        have := congrArg BitVec.toNat heq; rw [bv_zext_toNat (by decide)] at this; simpa using this
      sym =>
        fsteps; all_goals (try (tactic => exact absurd hultF ‹_›))
        fcall! hU24C; fsteps; all_goals (try (tactic => exact absurd h4add ‹_›))
        all_goals (try (tactic => exact absurd ‹_› hmt32))
        ftactic =>
          exact FC.Head.head_wpRoInd_call_ret rfl (by funext ⟨_, ⟨⟩⟩ _; rfl)
            (hEmit _ _ _ _ ⟨hs, 0#64, Eq (msg.At inPtr) ⋆ R, by fperm,
              fun hs' ol' m'' hfc hm'' => hQ hs' ol' m'' hfc (fun st hst => by
                have h3 : st.hsState = .readEncryptedExtensions := by
                  rw [hst, hst3, halive]; exact hsStateToSpec_live_3
                simp [tls13ClientStep, failClosed, h3]) (by fperm hm'')⟩)
    · have hmt32 : BitVec.setWidth 32 (BitVec.ofInt 8 (Int.ofBytes (msg.take 1))) = 8#32 := by
        rw [htk1, hmtEq]; decide
      sym =>
        fsteps; all_goals (try (tactic => exact absurd hultF ‹_›))
        fcall! hU24C; fsteps; all_goals (try (tactic => exact absurd h4add ‹_›))
        all_goals (try (tactic => exact absurd hmt32 ‹_›))
        ftactic =>
          refine FC.Head.head_wpRoInd_call rfl
            (hEe _ _ _ _ ⟨hs, msg, cell64 outLenPtr 0#64 ⋆ R, halive, hst3, hml, by fperm,
              fun hs' m'' hd' hs4 hm'' => ?_⟩)
          sym =>
            fsteps
            tactic =>
              refine hQ hs' m'' hd' hs4 (fun st hst => by
                have h3 : st.hsState = .readEncryptedExtensions := by
                  rw [hst, hst3, halive]; exact hsStateToSpec_live_3
                simp [tls13ClientStep, h3, hd', hs4, hsStateToSpec_live_4]) (by fperm hm'')

/-- `bssl_ssl_run_handshake` on any `DEAD` handshake sets `wait = 0` and returns `-80`. -/
public theorem bssl_ssl_run_handshake_dead_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hsPtr inPtr inLen outPtr outLenPtr : BitVec 64) (hs : SSL_HANDSHAKE) (R : Mem 64 → Prop)
    (m : Mem 64) (Q : Post [i32]) (X : XPost) (hdead : hs.dead ≠ 0#8 ∨ hs.state = 255#32)
    (hm : (Eq (hs.At hsPtr) ⋆ R) m)
    (hQ : ∀ m', hsStateToSpec (hs.set_wait 0#32).state (hs.set_wait 0#32).dead = .hsDead →
      (Eq ((hs.set_wait 0#32).At hsPtr) ⋆ R) m' → Q (-80#32, ()) m') :
    Func.wpRoInd ro Γ Ψ bssl_ssl_run_handshake_body
      (hsPtr, inPtr, inLen, outPtr, outLenPtr, ()) m Q X := by
  have hsp' : hsStateToSpec (hs.set_wait 0#32).state (hs.set_wait 0#32).dead = .hsDead :=
    hsStateToSpec_dead hdead
  dsimp only [Func.wpRoInd, bssl_ssl_run_handshake_body]
  rcases hdead with hd | hs255
  · have hd32 : BitVec.setWidth 32 hs.dead ≠ 0#32 := (bv8_zext32_ne_zero _).mpr hd
    sym => fsteps; all_goals tactic => first | exact hsp' | fperm
  · sym => fsteps; all_goals tactic => first | exact hsp' | fperm

/-- `bssl_ssl_run_handshake` on a live handshake calls `hs_expect_flight`, returns `0` if not
expecting a flight, returns `1` if `state == 14`, or loads `hs->method->do_handshake` from
`.data.rel.ro` (`+32`) and dispatches via `.callInd`. -/
public theorem bssl_ssl_run_handshake_ind_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hsPtr inPtr inLen outPtr outLenPtr doHsFn : BitVec 64) (hs : SSL_HANDSHAKE)
    (methBs : List UInt8) (R R_ro : Mem 64 → Prop) (m : Mem 64) (Q : Post [i32]) (X : XPost)
    (halive : hs.dead = 0#8) (hndead : hs.state ≠ 255#32)
    (hExp : ∀ m' P E, (Eq (hs.At hsPtr) ⋆ R) m' → (∀ rc : BitVec 32, P (rc, ()) m') →
      Γ "hs_expect_flight" [i64] [i32] (hsPtr, ()) m' P E)
    (hdisj : m.inter ro.mem = ∅) (hmethL : methBs.length = 40)
    (hslot : (methBs.drop 32).take 8 = Int.toBytes 8 doHsFn.toInt)
    (hro : (Eq (methBs.At hs.method) ⋆ R_ro) ro.mem) (hm : (Eq (hs.At hsPtr) ⋆ R) m)
    (hQ0 : Q (0#32, ()) m) (hQ1 : hs.state = 14#32 → Q (1#32, ()) m)
    (hDoHs : hs.state ≠ 14#32 →
      Ψ doHsFn [i64, i64, i64, i64, i64] [i32] (hsPtr, inPtr, inLen, outPtr, outLenPtr, ()) m Q X) :
    Func.wpRoInd ro Γ Ψ bssl_ssl_run_handshake_body
      (hsPtr, inPtr, inLen, outPtr, outLenPtr, ()) m Q X := by
  have hExpC : ∀ (xs : Tup Val [i64]) m' P E,
      (xs.1 = hsPtr ∧ (Eq (hs.At hsPtr) ⋆ R) m' ∧ ∀ rc : BitVec 32, P (rc, ()) m') →
      Γ "hs_expect_flight" [i64] [i32] xs m' P E := by
    rintro ⟨p, ⟨⟩⟩ m' P E ⟨rfl, hm', hP⟩; exact hExp m' P E hm' hP
  have hld : BitVec.ofInt 64 (Int.ofBytes ((methBs.drop 32).take 8)) = doHsFn := by
    rw [hslot]; exact BitVec.ofInt_ofBytes_toBytes 64 8 rfl doHsFn
  dsimp only [Func.wpRoInd, bssl_ssl_run_handshake_body]
  sym =>
    fsteps; fcall! hExpC; fsteps
    · tactic => exact hQ1 ‹_›
    · ftactic =>
        exact FC.Head.head_wpRoInd_callInd_ret hld rfl (by funext ⟨_, ⟨⟩⟩ _; rfl)
          (hDoHs ‹hs.state ≠ 14#32›)
    · tactic => exact hQ0

/-! ## 5. Concrete Non-Vacuous Witnesses & `#assert_std3` Audits -/

/-- Non-vacuous witness: `bssl_x509_check_ca(NULL) = 0`. -/
public theorem bssl_x509_check_ca_nonvacuous :
    Func.wpRoInd RoState.empty (fun _ _ _ _ _ _ _ => False) (fun _ _ _ _ _ _ _ => False)
      bssl_x509_check_ca_body (0#64, ()) ∅ (fun r _ => r = (0#32, ())) (fun _ _ _ _ => False) :=
  bssl_x509_check_ca_wp RoState.empty _ _ 0#64 ∅ _ _ (Or.inl ⟨rfl, rfl⟩)

/-- Non-vacuous witness: `bssl_x509_verify_peer_cert` rejects 9-byte input with `0`. -/
public theorem bssl_x509_short_reject_nonvacuous :
    Func.wpRoInd RoState.empty (fun _ _ _ _ _ _ _ => False) (fun _ _ _ _ _ _ _ => False)
      bssl_x509_verify_peer_cert_body (0x1000#64, 0x2000#64, 9#64, ()) ∅
      (fun r _ => r = (0#32, ())) (fun _ _ _ _ => False) :=
  bssl_x509_verify_peer_cert_reject_short_wp RoState.empty _ _ 0x1000#64 0x2000#64 9#64 ∅
    (by decide) _ _ rfl

/-- Non-vacuous witness: `bssl_ssl_run_handshake` on concrete dead `SSL_HANDSHAKE` returns `-80`
and matches `hsStateToSpec = .hsDead`. -/
public theorem bssl_hs_dead_absorbing_nonvacuous :
    let hs : SSL_HANDSHAKE := (SSL_HANDSHAKE.fromBytes (List.replicate 2752 0)).set_dead 1#8
    hsStateToSpec hs.state hs.dead = .hsDead ∧
    Func.wpRoInd RoState.empty (fun _ _ _ _ _ _ _ => False) (fun _ _ _ _ _ _ _ => False)
      bssl_ssl_run_handshake_body (0x4000#64, 0#64, 0#64, 0#64, 0#64, ()) (hs.At 0x4000#64)
      (fun r _ => r = (-80#32, ())) (fun _ _ _ _ => False) := by
  intro hs
  have hdead : hs.dead ≠ 0#8 := by decide
  refine ⟨hsStateToSpec_dead (Or.inl hdead),
    bssl_ssl_run_handshake_dead_wp RoState.empty _ _ 0x4000#64 0#64 0#64 0#64 0#64 hs
      emp (hs.At 0x4000#64) _ _ (Or.inl hdead) (by rw [sep_emp]) (fun _ _ _ => rfl)⟩

/-- Non-vacuous witness: `.data.rel.ro` method getters and `is_supported_tls13_cipher` on concrete
inputs (`0x1301` accepted, `0x002f` rejected). -/
public theorem bssl_hs_methods_nonvacuous :
    let ro : RoState :=
      { addr := fun s =>
          if s == "k_bssl_tls13_method__ro_bytes" then some 0x10000#64
          else if s == "k_bssl_x509_method__ro_bytes" then some 0x20000#64 else none
        mem := ∅, codeAddr := fun _ => none }
    let Γ0 : Env := fun _ _ _ _ _ _ _ => False
    let Ψ0 : CodeSpecEnv := fun _ _ _ _ _ _ _ => False
    let X0 : XPost := fun _ _ _ _ => False
    Func.wpRoInd ro Γ0 Ψ0 bssl_tls13_protocol_method_body () ∅
      (fun r _ => r = (0x10000#64, ())) X0 ∧
    Func.wpRoInd ro Γ0 Ψ0 bssl_default_x509_method_body () ∅
      (fun r _ => r = (0x20000#64, ())) X0 ∧
    Func.wpRoInd ro Γ0 Ψ0 is_supported_tls13_cipher_body (0x1301#16, ()) ∅
      (fun r _ => r = (1#32, ())) X0 ∧
    Func.wpRoInd ro Γ0 Ψ0 is_supported_tls13_cipher_body (0x002f#16, ()) ∅
      (fun r _ => r = (0#32, ())) X0 :=
  ⟨⟨0x10000#64, rfl, rfl⟩, ⟨0x20000#64, rfl, rfl⟩,
    is_supported_tls13_cipher_wp _ _ _ 0x1301#16 ∅ _ _ (by decide),
    is_supported_tls13_cipher_wp _ _ _ 0x002f#16 ∅ _ _ (by decide)⟩

#assert_std3 c0ArrToBytes_bytesToC0Arr
#assert_std3 c0ArrToBytes_c0ArrZero
#assert_std3 c0ArrToByteList_length
#assert_std3 sep_slice_repack
#assert_std3 hsStateToSpec_dead
#assert_std3 hsStateToSpec_live_0
#assert_std3 hsStateToSpec_live_2
#assert_std3 hsStateToSpec_live_3
#assert_std3 hsStateToSpec_live_4
#assert_std3 hsStateToSpec_live_5
#assert_std3 hsStateToSpec_live_6
#assert_std3 hsStateToSpec_live_7
#assert_std3 hsStateToSpec_live_14
#assert_std3 readU16Bv_toNat
#assert_std3 readU24Bv_toNat
#assert_std3 hs_read_u16_wp
#assert_std3 hs_read_u24_wp
#assert_std3 is_supported_tls13_cipher_wp
#assert_std3 bssl_tls13_protocol_method_wp
#assert_std3 bssl_default_x509_method_wp
#assert_std3 bssl_x509_check_ca_wp
#assert_std3 bssl_x509_noop_methods_wp
#assert_std3 bssl_x509_verify_peer_cert_reject_short_wp
#assert_std3 wpRoInd_group1
#assert_std3 bssl_x509_verify_peer_cert_no_root_wp
#assert_std3 bssl_x509_verify_peer_cert_chain_wp
#assert_std3 bssl_ssl_set_trusted_root_wp
#assert_std3 hs_memzero_call
#assert_std3 bssl_hs_zero_all_wp
#assert_std3 bssl_ssl_handshake_init_wp
#assert_std3 bssl_tls13_cert_verify_sig_input_wp
#assert_std3 bssl_tls13_fail_emit_wp
#assert_std3 bssl_tls13_expect_flight_wp
#assert_std3 bssl_tls13_expect_flight_dead_wp
#assert_std3 hs_expect_flight_ind_wp
#assert_std3 bssl_tls13_client_step_dead_wp
#assert_std3 bssl_tls13_client_step_done_wp
#assert_std3 bssl_tls13_client_step_step_wp
#assert_std3 bssl_ssl_run_handshake_dead_wp
#assert_std3 bssl_ssl_run_handshake_ind_wp
#assert_std3 bssl_x509_check_ca_nonvacuous
#assert_std3 bssl_x509_short_reject_nonvacuous
#assert_std3 bssl_hs_dead_absorbing_nonvacuous
#assert_std3 bssl_hs_methods_nonvacuous

end

end LeanQbe.T.Examples.BoringSsl.Proofs.ClientHandshake
