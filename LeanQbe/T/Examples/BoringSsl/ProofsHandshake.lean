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
public import LeanQbe.T.WPGen
public import LeanQbe.T.WPLemmas
public import LeanQbe.T.WfLemmas
public import LeanQbe.T.SemExt.CT
public import LeanQbe.T.CT.SmoothCTAlloc
public import LeanQbe.T.RodataLemmas
public import LeanQbe.T.MainLinkGen
public import LeanQbe.T.Logic.MemLemmas
public import LeanQbe.T.Examples.BoringSsl.Types
public import LeanQbe.T.Examples.BoringSsl.LibCrypto
public import LeanQbe.T.Examples.BoringSsl.Record
public import LeanQbe.T.Examples.BoringSsl.KeySchedule
public import LeanQbe.T.Examples.BoringSsl.Asymmetric
public import LeanQbe.T.Examples.BoringSsl.Handshake
public import LeanQbe.T.Examples.BoringSsl.WireTransport
public import LeanQbe.T.Examples.BoringSsl.ServerHandshake
public import LeanQbe.T.Examples.BoringSsl.FullMod
public import LeanQbe.T.Examples.BoringSsl.ProofsCore
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Handshake State Machine, `.data.rel.ro` Dispatch & Full-Module Certificate (`ProofsHandshake`)

Formal verification of BoringSSL TLS 1.3 handshake primitives, fail-closed state absorption,
indirect `.data.rel.ro` method dispatch, DOIT constant-time safety, and the universal 163-function
`ModuleOkRoInd` certificate for `bsslTls13FullMod`:
1. Struct-slice load/store helpers (`SSL_HANDSHAKE`, `SSL_PROTOCOL_METHOD`, `SSL_X509_METHOD`).
2. `bssl_tls13_protocol_method` & `bssl_default_x509_method` `.data.rel.ro` pointer WPs.
3. X.509 method callbacks (`bssl_x509_check_ca`, `bssl_x509_cert_clear`, `bssl_x509_cert_free`,
   `bssl_x509_session_clear`, `bssl_x509_verify_peer_cert`), `bssl_tls13_expect_flight`
   (`Func.wpRoInd` live + dead cases and DOIT `ObsSem.ct`), `bssl_tls13_client_step` dead
   rejection, `hs_expect_flight` & `bssl_ssl_run_handshake` dead rejection and two-stage
   `.callInd` method-table dispatch.
4. Per-chunk DOIT safety (`bssl_hs_prim`, `bssl_hs_enc`, `bssl_hs_fsm`, `bsslC0ppFns`) and
   non-circular universal `ModuleOkRoInd (bsslTls13FullEnv Ψ) Ψ bsslTls13FullMod`.
5. Concrete non-vacuous witnesses (`bssl_hs_methods_nonvacuous`, `bssl_dead_absorbing_nonvacuous`,
   `bssl_expect_flight_ct_nonvacuous`, `bssl_x509_short_reject_nonvacuous`), all `#assert_std3`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.ProofsHandshake

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.SemExt
open LeanQbe.T.Examples.BoringSsl.Types
open LeanQbe.T.Examples.BoringSsl.LibCrypto
open LeanQbe.T.Examples.BoringSsl.Record
open LeanQbe.T.Examples.BoringSsl.KeySchedule
open LeanQbe.T.Examples.BoringSsl.Asymmetric
open LeanQbe.T.Examples.BoringSsl.Handshake
open LeanQbe.T.Examples.BoringSsl.WireTransport
open LeanQbe.T.Examples.BoringSsl.ServerHandshake
open LeanQbe.T.Examples.BoringSsl.FullMod
open LeanQbe.T.Examples.BoringSsl.ProofsCore

public section

/-! ## 1. Compact `private` Memory & Struct-Field Helpers -/

private theorem bv8_zext32_eq_zero :
    ∀ d : BitVec 8, (BitVec.setWidth 32 d == 0#32) = (d == 0#8) := by
  decide

private theorem sep_slice_focus (p : BitVec 64) (bs : List UInt8)
    (len off n : Nat) (R : Mem 64 → Prop) (m : Mem 64)
    (hlen : bs.length = len) (hfit : off + n ≤ len) (hmax : len < 2 ^ 64)
    (hm : (Eq (bs.At p) ⋆ R) m) :
    (Eq (((bs.drop off).take n).At (p + BitVec.ofNat 64 off)) ⋆
      (Eq ((bs.drop (off + n)).At (p + BitVec.ofNat 64 off + BitVec.ofNat 64 n)) ⋆
        (Eq ((bs.take off).At p) ⋆ R))) m := by
  let hpref := bs.take off
  let mid := (bs.drop off).take n
  let htail := bs.drop (off + n)
  have hsplit : bs = hpref ++ (mid ++ htail) := by
    have h1 := (List.take_append_drop off bs).symm
    have h2 : bs.drop off = mid ++ htail := by
      simpa [mid, htail, List.drop_drop, Nat.add_comm] using
        (List.take_append_drop n (bs.drop off)).symm
    simpa [hpref, h2] using h1
  have hml : mid.length = n := by
    dsimp only [mid]; rw [List.length_take_of_le (by simp; omega)]
  have hprefl : hpref.length = off := List.length_take_of_le (by omega)
  have htotl : hpref.length + (mid ++ htail).length = len := by
    have h := congrArg List.length hsplit
    simpa [hlen, List.length_append] using h.symm
  have hsep1 : (Eq ((hpref ++ (mid ++ htail)).At p) ⋆ R) m := by
    have heq : (hpref ++ (mid ++ htail)).At p = bs.At p := by rw [← hsplit]
    rw [heq]; exact hm
  have hsep2 : (Eq (hpref.At p) ⋆ Eq ((mid ++ htail).At (p + BitVec.ofNat 64 off)) ⋆ R) m := by
    have ha := Mem.At_append_sep hpref (mid ++ htail) p (by omega)
    rw [hprefl] at ha
    rw [ha] at hsep1
    exact sep_cast hsep1 (by ac_rfl)
  have h2len : mid.length + htail.length ≤ 2 ^ 64 := by
    have : (mid ++ htail).length = mid.length + htail.length := List.length_append
    omega
  have ha := Mem.At_append_sep mid htail (p + BitVec.ofNat 64 off) h2len
  rw [hml] at ha
  have h2 : ((Eq (hpref.At p) ⋆ (Eq (mid.At (p + BitVec.ofNat 64 off)) ⋆
      Eq (htail.At (p + BitVec.ofNat 64 off + BitVec.ofNat 64 n)))) ⋆ R) m := by
    rw [← ha]; exact sep_cast hsep2 (by ac_rfl)
  dsimp only [hpref, mid, htail] at h2 ⊢
  exact sep_cast h2 (by ac_rfl)

private theorem loadVal_bits_mem_only (p : BitVec 64) (bs : List UInt8)
    (len off w : Nat) (v : BitVec w) (R : Mem 64 → Prop) (m : Mem 64)
    (_hbw : 8 * (Ty.bits w).bytes = w) (_hpos : 0 < (Ty.bits w).bytes)
    (hlen : bs.length = len) (hfit : off + (Ty.bits w).bytes ≤ len) (hmax : len < 2 ^ 64)
    (hslice : (bs.drop off).take (Ty.bits w).bytes = Int.toBytes (Ty.bits w).bytes v.toInt)
    (hm : (Eq (bs.At p) ⋆ R) m) :
    loadVal m (.bits w) (p + BitVec.ofInt 64 off) = some v := by
  have hof : BitVec.ofInt 64 off = BitVec.ofNat 64 off := by
    apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt (by omega : off < 2 ^ 64)]
  rw [hof]
  have hf := sep_slice_focus p bs len off (Ty.bits w).bytes R m hlen hfit hmax hm
  have hm2 : (Eq ((Int.toBytes (Ty.bits w).bytes v.toInt).At (p + BitVec.ofNat 64 off)) ⋆
      (Eq ((bs.drop (off + (Ty.bits w).bytes)).At
          (p + BitVec.ofNat 64 off + BitVec.ofNat 64 (Ty.bits w).bytes)) ⋆
        (Eq ((bs.take off).At p) ⋆ R))) m := by
    rwa [← hslice]
  have hle : (Ty.bits w).bytes ≤ 2 ^ 64 := by omega
  have hbv := loadVal_toBytes_bits hle hm2
  rw [hbv, BitVec.ofInt_toInt]

public theorem loadVal_bits_mem_off (ro : RoState) (p : BitVec 64) (bs : List UInt8)
    (len off w : Nat) (v : BitVec w) (R : Mem 64 → Prop) (m : Mem 64)
    (hbw : 8 * (Ty.bits w).bytes = w) (hpos : 0 < (Ty.bits w).bytes)
    (hlen : bs.length = len) (hfit : off + (Ty.bits w).bytes ≤ len) (hmax : len < 2 ^ 64)
    (hslice : (bs.drop off).take (Ty.bits w).bytes = Int.toBytes (Ty.bits w).bytes v.toInt)
    (hm : (Eq (bs.At p) ⋆ R) m) :
    loadVal (roLoadMem ro.mem m) (.bits w) (p + BitVec.ofInt 64 off) = some v :=
  loadVal_roLoadMem_of_mem
    (loadVal_bits_mem_only p bs len off w v R m hbw hpos hlen hfit hmax hslice hm)

private theorem loadVal_bits_ro_off (ro : RoState) (p : BitVec 64) (bs : List UInt8)
    (len off w : Nat) (v : BitVec w) (R_ro : Mem 64 → Prop) (m : Mem 64)
    (hdisj : m.inter ro.mem = ∅)
    (hbw : 8 * (Ty.bits w).bytes = w) (hpos : 0 < (Ty.bits w).bytes)
    (hlen : bs.length = len) (hfit : off + (Ty.bits w).bytes ≤ len) (hmax : len < 2 ^ 64)
    (hslice : (bs.drop off).take (Ty.bits w).bytes = Int.toBytes (Ty.bits w).bytes v.toInt)
    (hro : (Eq (bs.At p) ⋆ R_ro) ro.mem) :
    loadVal (roLoadMem ro.mem m) (.bits w) (p + BitVec.ofInt 64 off) = some v :=
  loadVal_roLoadMem_of_ro hdisj
    (loadVal_bits_mem_only p bs len off w v R_ro ro.mem hbw hpos hlen hfit hmax hslice hro)

public theorem storeOk_u32_mem_off (p : BitVec 64) (bs : List UInt8)
    (len off : Nat) (v0 : BitVec 32) (R : Mem 64 → Prop) (m : Mem 64)
    (hlen : bs.length = len) (hfit : off + 4 ≤ len) (hmax : len < 2 ^ 64)
    (hslice : (bs.drop off).take 4 = Int.toBytes 4 v0.toInt)
    (hm : (Eq (bs.At p) ⋆ R) m) :
    storeOk m i32 (p + BitVec.ofInt 64 off) := by
  have hof : BitVec.ofInt 64 off = BitVec.ofNat 64 off := by
    apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt (by omega : off < 2 ^ 64)]
  rw [hof]
  have hf := sep_slice_focus p bs len off 4 R m hlen hfit hmax hm
  have hm2 : (Eq ((Int.toBytes 4 v0.toInt).At (p + BitVec.ofNat 64 off)) ⋆
      (Eq ((bs.drop (off + 4)).At (p + BitVec.ofNat 64 off + BitVec.ofNat 64 4)) ⋆
        (Eq ((bs.take off).At p) ⋆ R))) m := by
    rwa [← hslice]
  exact ⟨_, Mem.loadInt_sep (Int.toBytes 4 v0.toInt)
    (p + BitVec.ofNat 64 off) 4 _ m hm2 (Int.toBytes_length _ _) (by decide)⟩

/-! ## 2. Method Tables (`.data.rel.ro`), X.509 & `expect_flight` -/

/-- `bssl_tls13_protocol_method()` returns the `.data.rel.ro` `SSL_PROTOCOL_METHOD*` pointer
`k_bssl_tls13_method__ro_bytes` (`Func.wpRoInd`). -/
public theorem bssl_tls13_protocol_method_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (mPtr : BitVec 64) (haddr : ro.addr "k_bssl_tls13_method__ro_bytes" = some mPtr)
    (m : Mem 64) (Q : Post [i64]) (X : XPost) (hQ : Q (mPtr, ()) m) :
    Func.wpRoInd ro Γ Ψ bssl_tls13_protocol_method_body () m Q X := by
  dsimp only [Func.wpRoInd, bssl_tls13_protocol_method_body, wpRoInd, vals, Arg.val]
  exact ⟨mPtr, haddr, hQ⟩

/-- `bssl_default_x509_method()` returns the `.data.rel.ro` `SSL_X509_METHOD*` pointer
`k_bssl_x509_method__ro_bytes` (`Func.wpRoInd`). -/
public theorem bssl_default_x509_method_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (xPtr : BitVec 64) (haddr : ro.addr "k_bssl_x509_method__ro_bytes" = some xPtr)
    (m : Mem 64) (Q : Post [i64]) (X : XPost) (hQ : Q (xPtr, ()) m) :
    Func.wpRoInd ro Γ Ψ bssl_default_x509_method_body () m Q X := by
  dsimp only [Func.wpRoInd, bssl_default_x509_method_body, wpRoInd, vals, Arg.val]
  exact ⟨xPtr, haddr, hQ⟩

/-- `bssl_x509_check_ca` returns `0` for `NULL`, or `(hs->has_trusted_root != 0) ? 1 : 0`
(`Func.wpRoInd`). -/
public theorem bssl_x509_check_ca_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hsPtr : BitVec 64) (hs : SSL_HANDSHAKE) (R : Mem 64 → Prop) (m : Mem 64)
    (hnn : hsPtr ≠ 0#64) (hm : (Eq (hs.At hsPtr) ⋆ R) m)
    (Q : Post [i32]) (X : XPost)
    (hQ : Q (if hs.has_trusted_root = 0#8 then 0#32 else 1#32, ()) m) :
    Func.wpRoInd ro Γ Ψ bssl_x509_check_ca_body (hsPtr, ()) m Q X := by
  dsimp only [Func.wpRoInd, bssl_x509_check_ca_body, wpRoInd, op1, op2, Op.wp, OpCode.wp,
    vals, Arg.val, lift1, lift2, liftCmp, CmpOp.evalBits, i8, i32, i64]
  have hld : loadVal (roLoadMem ro.mem m) i8 (hsPtr + BitVec.ofInt 64 2312) =
      some hs.has_trusted_root :=
    loadVal_bits_mem_off ro hsPtr hs.toBytes 2448 2312 8 hs.has_trusted_root R m rfl (by decide)
      (SSL_HANDSHAKE.toBytes_length hs) (by decide) (by decide)
      (SSL_HANDSHAKE.slice_has_trusted_root hs) hm
  constructor
  · intro hz; exact absurd (beq_iff_eq.mp hz) hnn
  · intro _
    intro ⟨J, ⟨⟩⟩ hc
    refine ⟨hs.has_trusted_root, hld, ?_⟩
    constructor
    · intro hnz
      have hne : hs.has_trusted_root ≠ 0#8 := by
        change (!(BitVec.setWidth 32 hs.has_trusted_root == 0#32)) = true at hnz
        simp only [Bool.not_eq_true', bv8_zext32_eq_zero, beq_eq_false_iff_ne] at hnz
        exact hnz
      simp only [hne, ↓reduceIte] at hQ
      exact hc.1 (1#32, ()) m hQ
    · intro hz
      have heq : hs.has_trusted_root = 0#8 := by
        change (!(BitVec.setWidth 32 hs.has_trusted_root == 0#32)) = false at hz
        simp only [Bool.not_eq_false', bv8_zext32_eq_zero, beq_iff_eq] at hz
        exact hz
      simp only [heq, ↓reduceIte] at hQ
      exact hc.1 (0#32, ()) m hQ

/-- `bssl_x509_cert_clear`, `bssl_x509_cert_free`, and `bssl_x509_session_clear` return `()`
without modifying memory (`Func.wpRoInd`). -/
public theorem bssl_x509_noop_methods_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (p : BitVec 64) (m : Mem 64) (Q : Post []) (X : XPost) (hQ : Q () m) :
    Func.wpRoInd ro Γ Ψ bssl_x509_cert_clear_body (p, ()) m Q X ∧
    Func.wpRoInd ro Γ Ψ bssl_x509_cert_free_body (p, ()) m Q X ∧
    Func.wpRoInd ro Γ Ψ bssl_x509_session_clear_body (p, ()) m Q X := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [Func.wpRoInd, bssl_x509_cert_clear_body, wpRoInd]; exact hQ
  · dsimp only [Func.wpRoInd, bssl_x509_cert_free_body, wpRoInd]; exact hQ
  · dsimp only [Func.wpRoInd, bssl_x509_session_clear_body, wpRoInd]; exact hQ

/-- `bssl_x509_verify_peer_cert` rejects Certificate messages shorter than 10 bytes (`len < 10`)
with `0` (`Func.wpRoInd`). -/
public theorem bssl_x509_verify_peer_cert_reject_short_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hsPtr msgPtr len : BitVec 64) (m : Mem 64) (hshort : len.toNat < 10)
    (Q : Post [i32]) (X : XPost) (hQ : Q (0#32, ()) m) :
    Func.wpRoInd ro Γ Ψ bssl_x509_verify_peer_cert_body (hsPtr, msgPtr, len, ()) m Q X := by
  dsimp only [Func.wpRoInd, bssl_x509_verify_peer_cert_body, wpRoInd, op2, Op.wp, OpCode.wp,
    vals, Arg.val, lift2, liftCmp, CmpOp.evalBits, i32, i64]
  constructor
  · intro _; exact hQ
  · intro _
    constructor
    · intro _; exact hQ
    · intro hfalse
      change BitVec.ult len 10#64 = false at hfalse
      simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not] at hfalse
      omega

/-- `bssl_tls13_expect_flight` returns `1` iff `hs->dead == 0` (`Func.wpRoInd`). -/
public theorem bssl_tls13_expect_flight_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hsPtr : BitVec 64) (hs : SSL_HANDSHAKE) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (Eq (hs.At hsPtr) ⋆ R) m) (hdead : hs.dead = 0#8)
    (Q : Post [i32]) (X : XPost) (hQ : Q (1#32, ()) m) :
    Func.wpRoInd ro Γ Ψ bssl_tls13_expect_flight_body (hsPtr, ()) m Q X := by
  dsimp only [Func.wpRoInd, bssl_tls13_expect_flight_body, wpRoInd, op1, op2, Op.wp, OpCode.wp,
    vals, Arg.val, lift1, lift2, liftCmp, CmpOp.evalBits, i8, i32, i64]
  have hld : loadVal (roLoadMem ro.mem m) i8 (hsPtr + BitVec.ofInt 64 23) = some hs.dead :=
    loadVal_bits_mem_off ro hsPtr hs.toBytes 2448 23 8 hs.dead R m rfl (by decide)
      (SSL_HANDSHAKE.toBytes_length hs) (by decide) (by decide)
      (SSL_HANDSHAKE.slice_dead hs) hm
  intro ⟨J, ⟨⟩⟩ hc
  refine ⟨hs.dead, hld, ?_⟩
  constructor
  · intro _; exact hc.1 (1#32, ()) m hQ
  · intro hf; rw [hdead] at hf; simp at hf

/-- `bssl_tls13_expect_flight` is DOIT constant-time under `ObsSem.ct` with leakage trace
determined solely by `(hsPtr, hs.dead)`. -/
public theorem bssl_tls13_expect_flight_ct (ro : RoState) (Γ : WpEnvG LeakTrace)
    (Ψ : CodeSpecEnvG LeakTrace) (hsPtr : BitVec 64) (hs : SSL_HANDSHAKE) (m : Mem 64)
    (tr₀ : LeakTrace) (hm : (Eq (hs.At hsPtr) ⋆ fun _ => True) m) :
    Func.wpGenRo ro ObsSem.ct Γ Ψ bssl_tls13_expect_flight_body (hsPtr, ()) m tr₀
      (fun _ _ tr => tr = tr₀ ++ [.load i8 (hsPtr + 23#64), .branch (hs.dead == 0#8)])
      (fun _ _ _ _ _ => False) := by
  dsimp only [Func.wpGenRo, bssl_tls13_expect_flight_body, wpGenRo, ObsSem.ct, op1, op2,
    Op.wp, OpCode.wp, OpCode.isDoitSafe, vals, Arg.val, lift1, lift2, liftCmp, CmpOp.evalBits,
    i8, i32, i64, Ty.hasFloat]
  have hld : loadVal (roLoadMem ro.mem m) i8 (hsPtr + BitVec.ofInt 64 23) = some hs.dead :=
    loadVal_bits_mem_off ro hsPtr hs.toBytes 2448 23 8 hs.dead (fun _ => True) m rfl (by decide)
      (SSL_HANDSHAKE.toBytes_length hs) (by decide) (by decide)
      (SSL_HANDSHAKE.slice_dead hs) hm
  intro ⟨J, ⟨⟩⟩ hc
  refine ⟨rfl, hs.dead, hld, rfl, rfl, ?_⟩
  constructor
  · intro ht
    refine hc.1 (1#32, ()) m _ ?_
    have heq : (hs.dead == 0#8) = true := by
      change (BitVec.setWidth 32 hs.dead == 0#32) = true at ht
      rwa [bv8_zext32_eq_zero] at ht
    have hbr : decide (BitVec.setWidth 32 hs.dead = 0) = true := ht
    have hbr' : decide (BitVec.setWidth 32 hs.dead = 0) = (hs.dead == 0#8) := by
      rw [hbr, heq]
    simp only [wpGenRo]
    rw [hbr', List.append_assoc]
    rfl
  · intro hf
    refine hc.1 (0#32, ()) m _ ?_
    have heq : (hs.dead == 0#8) = false := by
      change (BitVec.setWidth 32 hs.dead == 0#32) = false at hf
      rwa [bv8_zext32_eq_zero] at hf
    have hbr : decide (BitVec.setWidth 32 hs.dead = 0) = false := hf
    have hbr' : decide (BitVec.setWidth 32 hs.dead = 0) = (hs.dead == 0#8) := by
      rw [hbr, heq]
    simp only [wpGenRo]
    rw [hbr', List.append_assoc]
    rfl

/-! ## 3. Dead Absorption & Two-Stage `.callInd` Dispatch -/

/-- `bssl_tls13_expect_flight` returns `0` iff `hs->dead != 0` (`Func.wpRoInd`). -/
public theorem bssl_tls13_expect_flight_dead_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hsPtr : BitVec 64) (hs : SSL_HANDSHAKE) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (Eq (hs.At hsPtr) ⋆ R) m) (hdead : hs.dead ≠ 0#8)
    (Q : Post [i32]) (X : XPost) (hQ : Q (0#32, ()) m) :
    Func.wpRoInd ro Γ Ψ bssl_tls13_expect_flight_body (hsPtr, ()) m Q X := by
  dsimp only [Func.wpRoInd, bssl_tls13_expect_flight_body, wpRoInd, op1, op2, Op.wp, OpCode.wp,
    vals, Arg.val, lift1, lift2, liftCmp, CmpOp.evalBits, i8, i32, i64]
  have hld : loadVal (roLoadMem ro.mem m) i8 (hsPtr + BitVec.ofInt 64 23) = some hs.dead :=
    loadVal_bits_mem_off ro hsPtr hs.toBytes 2448 23 8 hs.dead R m rfl (by decide)
      (SSL_HANDSHAKE.toBytes_length hs) (by decide) (by decide)
      (SSL_HANDSHAKE.slice_dead hs) hm
  intro ⟨J, ⟨⟩⟩ hc
  refine ⟨hs.dead, hld, ?_⟩
  constructor
  · intro ht
    change (BitVec.setWidth 32 hs.dead == 0#32) = true at ht
    rw [bv8_zext32_eq_zero, beq_iff_eq] at ht
    exact absurd ht hdead
  · intro _; exact hc.1 (0#32, ()) m hQ

/-- `bssl_tls13_client_step` immediately clears `*out_len = 0`, sets `hs->wait = 0`, and returns
`-80` (`-BSSL_AD_INTERNAL_ERROR`) when `hs->dead != 0` (`Func.wpRoInd`). -/
public theorem bssl_tls13_client_step_dead_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hsPtr inPtr inLen outPtr outLenPtr : BitVec 64) (hs : SSL_HANDSHAKE)
    (R : Mem 64 → Prop) (m : Mem 64)
    (hout : storeOk m i64 outLenPtr)
    (hm_hs : (Eq (hs.At hsPtr) ⋆ R) (storeMem m i64 outLenPtr 0#64))
    (hdead : hs.dead ≠ 0#8)
    (Q : Post [i32]) (X : XPost)
    (hQ : ∀ m1, m1 = storeMem m i64 outLenPtr 0#64 →
      storeOk m1 i32 (hsPtr + BitVec.ofInt 64 4) →
      Q (-BitVec.ofInt 32 80, ()) (storeMem m1 i32 (hsPtr + BitVec.ofInt 64 4) 0#32)) :
    Func.wpRoInd ro Γ Ψ bssl_tls13_client_step_body
      (hsPtr, inPtr, inLen, outPtr, outLenPtr, ()) m Q X := by
  dsimp only [Func.wpRoInd, bssl_tls13_client_step_body, wpRoInd, op1, op2, Op.wp, OpCode.wp,
    vals, Arg.val, lift1, lift2, liftCmp, CmpOp.evalBits, i8, i32, i64]
  let m1 := storeMem m i64 outLenPtr 0#64
  have hld : loadVal (roLoadMem ro.mem m1) i8 (hsPtr + BitVec.ofInt 64 23) = some hs.dead :=
    loadVal_bits_mem_off ro hsPtr hs.toBytes 2448 23 8 hs.dead R m1 rfl (by decide)
      (SSL_HANDSHAKE.toBytes_length hs) (by decide) (by decide)
      (SSL_HANDSHAKE.slice_dead hs) hm_hs
  have hstW : storeOk m1 i32 (hsPtr + BitVec.ofInt 64 4) :=
    storeOk_u32_mem_off hsPtr hs.toBytes 2448 4 hs.wait R m1
      (SSL_HANDSHAKE.toBytes_length hs) (by decide) (by decide)
      (SSL_HANDSHAKE.slice_wait hs) hm_hs
  refine ⟨hout, ?_⟩
  intro ⟨J, ⟨⟩⟩ hc
  have hJ : J () m1 := by
    refine hc.1 () m1 ⟨hstW, ?_⟩
    dsimp only [wpRoInd, Op.wp, op1, OpCode.wp, vals, Arg.val, lift1, i32]
    exact hQ m1 rfl hstW
  refine ⟨hs.dead, hld, ?_⟩
  constructor
  · intro _; exact hJ
  · intro hfalse
    change (!(BitVec.setWidth 32 hs.dead == 0#32)) = false at hfalse
    simp only [Bool.not_eq_false', beq_iff_eq] at hfalse
    exfalso; apply hdead; apply BitVec.eq_of_toNat_eq
    have h1 := congrArg BitVec.toNat hfalse
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h1
    have hlt : hs.dead.toNat < 256 := hs.dead.isLt
    rw [Nat.mod_eq_of_lt (by omega)] at h1
    exact h1

/-- `bssl_ssl_run_handshake` immediately sets `hs->wait = 0` (`BSSL_WAIT_ERROR`) and returns
`-80` (`-BSSL_AD_INTERNAL_ERROR`) without dereferencing `hs->method` when `hs->dead != 0`
(`Func.wpRoInd`). -/
public theorem bssl_ssl_run_handshake_dead_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hsPtr inPtr inLen outPtr outLenPtr : BitVec 64) (hs : SSL_HANDSHAKE)
    (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (Eq (hs.At hsPtr) ⋆ R) m) (hdead : hs.dead ≠ 0#8)
    (Q : Post [i32]) (X : XPost)
    (hQ : storeOk m i32 (hsPtr + BitVec.ofInt 64 4) →
      Q (-BitVec.ofInt 32 80, ()) (storeMem m i32 (hsPtr + BitVec.ofInt 64 4) 0#32)) :
    Func.wpRoInd ro Γ Ψ bssl_ssl_run_handshake_body
      (hsPtr, inPtr, inLen, outPtr, outLenPtr, ()) m Q X := by
  dsimp only [Func.wpRoInd, bssl_ssl_run_handshake_body, wpRoInd, op1, op2, Op.wp, OpCode.wp,
    vals, Arg.val, lift1, lift2, liftCmp, CmpOp.evalBits, i8, i32, i64]
  have hld : loadVal (roLoadMem ro.mem m) i8 (hsPtr + BitVec.ofInt 64 23) = some hs.dead :=
    loadVal_bits_mem_off ro hsPtr hs.toBytes 2448 23 8 hs.dead R m rfl (by decide)
      (SSL_HANDSHAKE.toBytes_length hs) (by decide) (by decide)
      (SSL_HANDSHAKE.slice_dead hs) hm
  have hstW : storeOk m i32 (hsPtr + BitVec.ofInt 64 4) :=
    storeOk_u32_mem_off hsPtr hs.toBytes 2448 4 hs.wait R m
      (SSL_HANDSHAKE.toBytes_length hs) (by decide) (by decide)
      (SSL_HANDSHAKE.slice_wait hs) hm
  intro ⟨J, ⟨⟩⟩ hc
  have hJ : J () m := hc.1 () m ⟨hstW, hQ hstW⟩
  refine ⟨hs.dead, hld, ?_⟩
  constructor
  · intro _; exact hJ
  · intro hfalse
    change (!(BitVec.setWidth 32 hs.dead == 0#32)) = false at hfalse
    simp only [Bool.not_eq_false', beq_iff_eq] at hfalse
    exfalso; apply hdead; apply BitVec.eq_of_toNat_eq
    have h1 := congrArg BitVec.toNat hfalse
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h1
    have hlt : hs.dead.toNat < 256 := hs.dead.isLt
    rw [Nat.mod_eq_of_lt (by omega)] at h1
    exact h1

/-- `bssl_ssl_run_handshake` when `hs->dead == 0 ∧ hs->state != 255`: calls `hs_expect_flight(hs)`
and, when non-zero, loads `hs->method` (`+32`) and `method->do_handshake` (`+32`) from
`.data.rel.ro` and invokes it via real 8-byte `.callInd` (`Func.wpRoInd`). -/
public theorem bssl_ssl_run_handshake_ind_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hsPtr inPtr inLen outPtr outLenPtr stepPtr : BitVec 64)
    (hs : SSL_HANDSHAKE) (pm : SSL_PROTOCOL_METHOD)
    (R R_ro : Mem 64 → Prop) (m : Mem 64)
    (hm : (Eq (hs.At hsPtr) ⋆ R) m)
    (hro : (Eq (pm.At hs.method) ⋆ R_ro) ro.mem)
    (hnotdead : hs.dead = 0#8) (hnot255 : hs.state ≠ 255#32)
    (hstep : pm.do_handshake = stepPtr)
    (P1 : Post [i32]) (E1 : XPost)
    (hcall1 : Γ "hs_expect_flight" [i64] [i32] (hsPtr, ()) m P1 E1)
    (P2 : Post [i32]) (E2 : XPost)
    (hcall2 : ∀ (w1 : BitVec 32) (m1 : Mem 64), P1 (w1, ()) m1 → w1 ≠ 0#32 →
      (∃ st1 : BitVec 32, st1 ≠ 14#32 ∧ loadVal (roLoadMem ro.mem m1) i32 hsPtr = some st1) ∧
      loadVal (roLoadMem ro.mem m1) i64 (hsPtr + BitVec.ofInt 64 32) = some hs.method ∧
      m1.inter ro.mem = ∅ ∧
      Ψ stepPtr [i64, i64, i64, i64, i64] [i32]
        (hsPtr, inPtr, inLen, outPtr, outLenPtr, ()) m1 P2 E2)
    (Q : Post [i32]) (X : XPost)
    (hQ : ∀ (r : BitVec 32) (m2 : Mem 64), P2 (r, ()) m2 → Q (r, ()) m2)
    (hQzero : ∀ (m1 : Mem 64), P1 (0#32, ()) m1 → Q (0#32, ()) m1)
    (hX1 : ∀ g cs xs m', E1 g cs xs m' → X g cs xs m')
    (hX2 : ∀ g cs xs m', E2 g cs xs m' → X g cs xs m') :
    Func.wpRoInd ro Γ Ψ bssl_ssl_run_handshake_body
      (hsPtr, inPtr, inLen, outPtr, outLenPtr, ()) m Q X := by
  dsimp only [Func.wpRoInd, bssl_ssl_run_handshake_body, wpRoInd, op1, op2, Op.wp, OpCode.wp,
    vals, Arg.val, lift1, lift2, liftCmp, CmpOp.evalBits, i8, i32, i64]
  have hldDead : loadVal (roLoadMem ro.mem m) i8 (hsPtr + BitVec.ofInt 64 23) = some hs.dead :=
    loadVal_bits_mem_off ro hsPtr hs.toBytes 2448 23 8 hs.dead R m rfl (by decide)
      (SSL_HANDSHAKE.toBytes_length hs) (by decide) (by decide)
      (SSL_HANDSHAKE.slice_dead hs) hm
  have hldState : loadVal (roLoadMem ro.mem m) i32 (hsPtr + BitVec.ofInt 64 0) = some hs.state :=
    loadVal_bits_mem_off ro hsPtr hs.toBytes 2448 0 32 hs.state R m rfl (by decide)
      (SSL_HANDSHAKE.toBytes_length hs) (by decide) (by decide)
      (SSL_HANDSHAKE.slice_state hs) hm
  intro ⟨J, ⟨⟩⟩ _hc
  refine ⟨hs.dead, hldDead, ?_⟩
  constructor
  · intro ht; rw [hnotdead] at ht; simp at ht
  · intro _
    have hld0 : loadVal (roLoadMem ro.mem m) i32 hsPtr = some hs.state := by
      simpa using hldState
    refine ⟨hs.state, hld0, ?_⟩
    constructor
    · intro h255
      change (hs.state == 255#32) = true at h255
      exact absurd (beq_iff_eq.mp h255) hnot255
    · intro _
      refine ⟨P1, E1, hcall1, ?_, hX1⟩
      rintro ⟨w1, ⟨⟩⟩ m1 hw1
      constructor
      · intro hnz
        have hne0 : w1 ≠ 0#32 := by
          change (!(w1 == 0#32)) = true at hnz
          simp only [Bool.not_eq_true'] at hnz
          exact ne_of_beq_false hnz
        obtain ⟨⟨st1, hneDone, hldSt1⟩, hm1_meth, hm1_disj, hpsi2⟩ := hcall2 w1 m1 hw1 hne0
        have hpm_step : loadVal (roLoadMem ro.mem m1) i64 (hs.method + BitVec.ofInt 64 32) =
            some stepPtr := by
          rw [← hstep]
          exact loadVal_bits_ro_off ro hs.method pm.toBytes 40 32 64 pm.do_handshake R_ro m1
            hm1_disj rfl (by decide) (SSL_PROTOCOL_METHOD.toBytes_length pm) (by decide) (by decide)
            (SSL_PROTOCOL_METHOD.slice_do_handshake pm) hro
        refine ⟨st1, hldSt1, ?_⟩
        constructor
        · intro h14
          change (st1 == 14#32) = true at h14
          exact absurd (beq_iff_eq.mp h14) hneDone
        · intro _
          refine ⟨hs.method, hm1_meth, stepPtr, hpm_step, P2, E2, hpsi2, ?_, hX2⟩
          intro r m2 hr
          exact hQ r.1 m2 hr
      · intro hz
        change (!(w1 == 0#32)) = false at hz
        simp only [Bool.not_eq_false', beq_iff_eq] at hz
        subst hz
        exact hQzero m1 hw1

/-- `hs_expect_flight` reads `hs->method` (`+32`) and dispatches `method->expect_flight` (`+8`)
via real 8-byte `.callInd` resolved from `.data.rel.ro` (`Func.wpRoInd`). -/
public theorem hs_expect_flight_ind_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hsPtr expPtr : BitVec 64) (hs : SSL_HANDSHAKE) (pm : SSL_PROTOCOL_METHOD)
    (R R_ro : Mem 64 → Prop) (m : Mem 64)
    (hdisj : m.inter ro.mem = ∅) (hm : (Eq (hs.At hsPtr) ⋆ R) m)
    (hro : (Eq (pm.At hs.method) ⋆ R_ro) ro.mem)
    (hexp : pm.expect_flight = expPtr)
    (P : Post [i32]) (E : XPost)
    (hcall : Ψ expPtr [i64] [i32] (hsPtr, ()) m P E)
    (Q : Post [i32]) (X : XPost)
    (hQ : ∀ (r : BitVec 32) (m1 : Mem 64), P (r, ()) m1 → Q (r, ()) m1)
    (hX : ∀ g cs xs m', E g cs xs m' → X g cs xs m') :
    Func.wpRoInd ro Γ Ψ hs_expect_flight_body (hsPtr, ()) m Q X := by
  dsimp only [Func.wpRoInd, hs_expect_flight_body, wpRoInd, op2, Op.wp, OpCode.wp,
    vals, Arg.val, lift2, i64]
  have hmeth : loadVal (roLoadMem ro.mem m) i64 (hsPtr + BitVec.ofInt 64 32) = some hs.method :=
    loadVal_bits_mem_off ro hsPtr hs.toBytes 2448 32 64 hs.method R m rfl (by decide)
      (SSL_HANDSHAKE.toBytes_length hs) (by decide) (by decide)
      (SSL_HANDSHAKE.slice_method hs) hm
  have hexp_ld : loadVal (roLoadMem ro.mem m) i64 (hs.method + BitVec.ofInt 64 8) =
      some expPtr := by
    rw [← hexp]
    exact loadVal_bits_ro_off ro hs.method pm.toBytes 40 8 64 pm.expect_flight R_ro m
      hdisj rfl (by decide) (SSL_PROTOCOL_METHOD.toBytes_length pm) (by decide) (by decide)
      (SSL_PROTOCOL_METHOD.slice_expect_flight pm) hro
  refine ⟨hs.method, hmeth, expPtr, hexp_ld, P, E, hcall, ?_, hX⟩
  intro r m1 hr
  exact hQ r.1 m1 hr

/-! ## 4. Per-Chunk DOIT Compliance & Universal 163-Fn `ModuleOkRoInd` -/

/-- `bssl_hs_prim`, `bssl_hs_enc`, `bssl_hs_fsm`, and all 54 C++0 functions satisfy DOIT
hardware safety (`fnIsDoitSafe`). -/
public theorem bssl_hs_prim_doit :
    bssl_hs_prim_fns.all fnIsDoitSafe = true := by
  t_kernel_rfl

public theorem bssl_hs_enc_doit :
    bssl_hs_enc_fns.all fnIsDoitSafe = true := by
  t_kernel_rfl

public theorem bssl_hs_fsm_doit :
    bssl_hs_fsm_fns.all fnIsDoitSafe = true := by
  t_kernel_rfl

public theorem bssl_asym_doit :
    bssl_asym_fns.all fnIsDoitSafe = true := by
  t_kernel_rfl

public theorem bssl_wire_doit :
    bssl_wire_fns.all fnIsDoitSafe = true := by
  t_kernel_rfl

public theorem bssl_srv_ch_doit :
    bssl_srv_ch_fns.all fnIsDoitSafe = true := by
  t_kernel_rfl

public theorem bssl_srv_flight_doit :
    bssl_srv_flight_fns.all fnIsDoitSafe = true := by
  t_kernel_rfl

public theorem bssl_srv_fsm_doit :
    bssl_srv_fsm_fns.all fnIsDoitSafe = true := by
  t_kernel_rfl

public theorem bsslC0ppFns_doit :
    bsslC0ppFns.all fnIsDoitSafe = true := by
  have h1 := bssl_lc_core_doit
  have h2 := bssl_lc_evp_doit
  have h3 := bssl_rec_doit
  have h4 := bssl_hs_prim_doit
  have h5 := bssl_hs_enc_doit
  have h6 := bssl_asym_doit
  have h7 := bssl_hs_fsm_doit
  have h8 := bssl_wire_doit
  have h9 := bssl_srv_ch_doit
  have h10 := bssl_srv_flight_doit
  have h11 := bssl_srv_fsm_doit
  simp only [bsslC0ppFns, List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩

private def bsslBaseFiltered : Env :=
  fun nm as rs xs m Q X =>
    (∃ fn, fn ∈ bsslCryptoBaseFns ∧ nm = fn.name ∧ as = fn.as ∧ rs = fn.rs) ∧
    bsslCryptoBaseEnv nm as rs xs m Q X

private def extendFnEnv (ro : RoState) (Ψ : CodeSpecEnv) (g : Fn) (Γ : Env) : Env :=
  fun nm as rs xs m Q X =>
    if h : nm = g.name ∧ as = g.as ∧ rs = g.rs then
      Func.wpRoInd ro Γ Ψ g.body (h.2.1 ▸ xs) m (fun r => Q (h.2.2 ▸ r)) X
    else Γ nm as rs xs m Q X

private def envChain (ro : RoState) (Ψ : CodeSpecEnv) (fs : List Fn) (Γ₀ : Env) : Env :=
  fs.foldl (fun Γ g => extendFnEnv ro Ψ g Γ) Γ₀

/-- Non-circular sequential environment extending `bsslCryptoBaseEnv` across `bsslC0ppFns` under
any indirect-dispatch contract `Ψ : RoState → CodeSpecEnv`. -/
public def bsslTls13FullEnv (Ψ : RoState → CodeSpecEnv) (ro : RoState) : Env :=
  envChain ro (Ψ ro) bsslC0ppFns bsslBaseFiltered

private theorem wpRoInd_mono_env {ro : RoState} {Γ₁ Γ₂ : Env} {Ψ : CodeSpecEnv}
    (hle : ∀ nm as rs xs m Q X, Γ₁ nm as rs xs m Q X → Γ₂ nm as rs xs m Q X)
    {as bs : List Ty} (body : Func as bs) (xs : Tup Val as) (m : Mem 64)
    (Q : Post bs) (X : XPost)
    (hwp : Func.wpRoInd ro Γ₁ Ψ body xs m Q X) :
    Func.wpRoInd ro Γ₂ Ψ body xs m Q X :=
  wpRoInd_conseq (RoState.CodeExtends.refl ro) hle (fun _ _ _ _ _ _ _ h => h)
    (fun _ _ h => h) (fun _ _ _ _ h => h) (body Val Cont xs) m hwp

private theorem extendFnEnv_mono {ro : RoState} {Ψ : CodeSpecEnv} {g : Fn} {Γ : Env}
    (hempty : ∀ xs m Q X, Γ g.name g.as g.rs xs m Q X → False) :
    ∀ nm as rs xs m Q X, Γ nm as rs xs m Q X → extendFnEnv ro Ψ g Γ nm as rs xs m Q X := by
  intro nm as rs xs m Q X h
  dsimp only [extendFnEnv]
  split
  · next hEq =>
    rcases hEq with ⟨rfl, rfl, rfl⟩
    exact absurd h (hempty xs m Q X)
  · exact h

private theorem envChain_step_spec (ro : RoState) (Ψ : CodeSpecEnv) :
    ∀ (fs : List Fn) (Γ : Env),
      (fs.map Fn.name).Nodup →
      (∀ f ∈ fs, ∀ xs m Q X, Γ f.name f.as f.rs xs m Q X → False) →
      (∀ nm as rs xs m Q X, Γ nm as rs xs m Q X → envChain ro Ψ fs Γ nm as rs xs m Q X) ∧
      (∀ f ∈ fs, ∀ xs m Q X, envChain ro Ψ fs Γ f.name f.as f.rs xs m Q X →
        Func.wpRoInd ro (envChain ro Ψ fs Γ) Ψ f.body xs m Q X)
  | [], Γ, _, _ => ⟨fun _ _ _ _ _ _ _ h => h, fun _ h => nomatch h⟩
  | g :: gs, Γ, hnd, hempty => by
    have hnd' := List.nodup_cons.mp hnd
    have hgn : ∀ xs m Q X, Γ g.name g.as g.rs xs m Q X → False :=
      hempty g List.mem_cons_self
    have hmono1 : ∀ nm as rs xs m Q X,
        Γ nm as rs xs m Q X → extendFnEnv ro Ψ g Γ nm as rs xs m Q X :=
      extendFnEnv_mono hgn
    have hempty' : ∀ f ∈ gs, ∀ xs m Q X,
        extendFnEnv ro Ψ g Γ f.name f.as f.rs xs m Q X → False := by
      intro f hf xs m Q X hext
      dsimp only [extendFnEnv] at hext
      split at hext
      · next hEq => exact hnd'.1 (hEq.1 ▸ List.mem_map_of_mem hf)
      · exact hempty f (List.mem_cons_of_mem _ hf) xs m Q X hext
    have ih := envChain_step_spec ro Ψ gs (extendFnEnv ro Ψ g Γ) hnd'.2 hempty'
    have hle_tail : ∀ nm as rs xs m Q X,
        Γ nm as rs xs m Q X → envChain ro Ψ (g :: gs) Γ nm as rs xs m Q X :=
      fun nm as rs xs m Q X h => ih.1 nm as rs xs m Q X (hmono1 nm as rs xs m Q X h)
    refine ⟨hle_tail, ?_⟩
    intro f hf xs m Q X hf_in
    rcases List.mem_cons.mp hf with rfl | hf_gs
    · have hnotin : ∀ (g' : Fn) (gs' : List Fn) (Γ' : Env),
          g'.name ∉ gs'.map Fn.name →
          envChain ro Ψ gs' Γ' g'.name g'.as g'.rs = Γ' g'.name g'.as g'.rs := by
        intro g' gs' Γ' hni
        induction gs' generalizing Γ' with
        | nil => rfl
        | cons x xs ihxs =>
          have hnx : g'.name ≠ x.name ∧ g'.name ∉ xs.map Fn.name := by
            simpa [List.map_cons, List.mem_cons, not_or] using hni
          dsimp only [envChain, List.foldl_cons] at ihxs ⊢
          rw [ihxs (extendFnEnv ro Ψ x Γ') hnx.2]
          funext a b c d
          dsimp only [extendFnEnv]
          simp [hnx.1]
      change envChain ro Ψ gs (extendFnEnv ro Ψ f Γ) f.name f.as f.rs xs m Q X at hf_in
      rw [hnotin f gs (extendFnEnv ro Ψ f Γ) hnd'.1] at hf_in
      dsimp only [extendFnEnv] at hf_in
      simp only [and_self, ↓reduceDIte] at hf_in
      exact wpRoInd_mono_env hle_tail f.body xs m Q X hf_in
    · exact ih.2 f hf_gs xs m Q X hf_in

private theorem envChain_notin (ro : RoState) (Ψ : CodeSpecEnv) :
    ∀ (fs : List Fn) (Γ : Env) (nm : Sym) (as rs : List Ty),
      nm ∉ fs.map Fn.name → envChain ro Ψ fs Γ nm as rs = Γ nm as rs
  | [], _, _, _, _, _ => rfl
  | x :: xs, Γ, nm, as, rs, hni => by
    have hnx : nm ≠ x.name ∧ nm ∉ xs.map Fn.name := by
      simpa [List.map_cons, List.mem_cons, not_or] using hni
    change envChain ro Ψ xs (extendFnEnv ro Ψ x Γ) nm as rs = Γ nm as rs
    rw [envChain_notin ro Ψ xs (extendFnEnv ro Ψ x Γ) nm as rs hnx.2]
    funext a b c d
    dsimp only [extendFnEnv]
    simp [hnx.1]

/-- Universal 163-function `ModuleOkRoInd` certificate for `bsslTls13FullMod` under ANY indirect
call contract `Ψ : RoState → CodeSpecEnv`. -/
public theorem bsslTls13FullMod_ok (Ψ : RoState → CodeSpecEnv) :
    ModuleOkRoInd (bsslTls13FullEnv Ψ) Ψ bsslTls13FullMod := by
  refine ⟨bsslTls13FullMod_allNamesNodup, bsslTls13FullMod_rodataWf, ?_⟩
  intro ro _ _ pre f post hsplit
  have hf_mem : f ∈ bsslTls13FullMod.fns := by rw [hsplit]; simp
  obtain ⟨hwf, hcallsOk_0, hroOk⟩ := bsslTls13FullMod_calls_ro_wf_ok pre f post hsplit
  have hcallsOk : Fn.callsOk (pre.map Fn.sig ++ bsslTls13FullMod.externs.map Extern.sig)
      bsslTls13FullMod.exits f := by
    simpa [bsslTls13FullMod] using hcallsOk_0
  have hnd_fns : (bsslTls13FullMod.fns.map Fn.name).Nodup := by
    have hnd_all := bsslTls13FullMod_allNamesNodup
    dsimp only [Module.allNamesNodup, Module.allNames, bsslTls13FullMod] at hnd_all
    exact (List.nodup_append.mp (List.nodup_append.mp hnd_all).1).1
  have hnd_split : (bsslCryptoBaseFns.map Fn.name ++ bsslC0ppFns.map Fn.name).Nodup := by
    simpa [bsslTls13FullMod, bsslTls13FullFns, List.map_append] using hnd_fns
  obtain ⟨_, hnd_c0pp, hdisj⟩ := List.nodup_append.mp hnd_split
  have hdisj_c : ∀ c ∈ bsslC0ppFns, ∀ xs m Q X,
      bsslBaseFiltered c.name c.as c.rs xs m Q X → False := by
    intro c hc xs m Q X ⟨⟨fn, hfn, hnm, _, _⟩, _⟩
    exact hdisj fn.name (List.mem_map_of_mem hfn) c.name (List.mem_map_of_mem hc) hnm.symm
  have hbase_le : ∀ nm as rs xs m Q X,
      bsslBaseFiltered nm as rs xs m Q X →
      bsslTls13FullEnv Ψ ro nm as rs xs m Q X :=
    (envChain_step_spec ro (Ψ ro) bsslC0ppFns bsslBaseFiltered hnd_c0pp hdisj_c).1
  simp only [bsslTls13FullMod, bsslTls13FullFns, List.mem_append] at hf_mem
  rcases hf_mem with hf_base | hf_c0pp
  · refine ⟨hwf, hcallsOk, hroOk, ?_⟩
    intro xs m Q X hpre
    have hf_notin : f.name ∉ bsslC0ppFns.map Fn.name :=
      fun hm => hdisj f.name (List.mem_map_of_mem hf_base) f.name hm rfl
    change envChain ro (Ψ ro) bsslC0ppFns bsslBaseFiltered f.name f.as f.rs xs m Q X at hpre
    rw [envChain_notin ro (Ψ ro) bsslC0ppFns bsslBaseFiltered f.name f.as f.rs hf_notin] at hpre
    exact bsslCryptoBase_wpRoInd ro (Ψ ro)
      (fun g as bs xs' m' P' E' hex hb => hbase_le g as bs xs' m' P' E' ⟨hex, hb⟩)
      hf_base hpre.2
  · refine ⟨hwf, hcallsOk, hroOk, ?_⟩
    intro xs m Q X hpre
    have hchain := envChain_step_spec ro (Ψ ro) bsslC0ppFns bsslBaseFiltered hnd_c0pp hdisj_c
    exact hchain.2 f hf_c0pp xs m Q X hpre

/-! ## 5. Concrete Non-Vacuous Witnesses & `#assert_std3` Audits -/

/-- Non-vacuous witness: `bssl_tls13_protocol_method` and `bssl_default_x509_method` resolve
distinct `.data.rel.ro` vtable pointers under a concrete populated `RoState`. -/
public theorem bssl_hs_methods_nonvacuous :
    let ro : RoState :=
      { addr := fun s =>
          if s = "k_bssl_tls13_method__ro_bytes" then some 0x90000#64
          else if s = "k_bssl_x509_method__ro_bytes" then some 0x90100#64
          else none
        mem := ∅
        codeAddr := fun _ => none }
    Func.wpRoInd ro (fun _ _ _ _ _ _ _ => False) (fun _ _ _ _ _ _ _ => False)
      bssl_tls13_protocol_method_body () ∅ (fun r m' => r.1 = 0x90000#64 ∧ m' = ∅)
      (fun _ _ _ _ => False) ∧
    Func.wpRoInd ro (fun _ _ _ _ _ _ _ => False) (fun _ _ _ _ _ _ _ => False)
      bssl_default_x509_method_body () ∅ (fun r m' => r.1 = 0x90100#64 ∧ m' = ∅)
      (fun _ _ _ _ => False) := by
  intro ro
  exact ⟨bssl_tls13_protocol_method_wp ro _ _ 0x90000#64 rfl ∅ _ _ ⟨rfl, rfl⟩,
    bssl_default_x509_method_wp ro _ _ 0x90100#64 (by decide) ∅ _ _ ⟨rfl, rfl⟩⟩

/-- Non-vacuous witness: `bssl_ssl_run_handshake` and `bssl_tls13_expect_flight` treat dead
`SSL_HANDSHAKE` (`dead = 1#8`) as absorbing (`-80` and `0`, respectively) at `0x70000#64`. -/
public theorem bssl_dead_absorbing_nonvacuous (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hs : SSL_HANDSHAKE) (hdead : hs.dead = 1#8) :
    let m : Mem 64 := hs.At 0x70000#64
    Func.wpRoInd ro Γ Ψ bssl_ssl_run_handshake_body
      (0x70000#64, 0#64, 0#64, 0#64, 0#64, ()) m
      (fun r _ => r.1 = -BitVec.ofInt 32 80) (fun _ _ _ _ => False) ∧
    Func.wpRoInd ro Γ Ψ bssl_tls13_expect_flight_body (0x70000#64, ()) m
      (fun r m' => r.1 = 0#32 ∧ m' = m) (fun _ _ _ _ => False) := by
  intro m
  have hm : (Eq (hs.At 0x70000#64) ⋆ emp) m := by rw [sep_emp]
  exact ⟨bssl_ssl_run_handshake_dead_wp ro Γ Ψ 0x70000#64 0#64 0#64 0#64 0#64 hs emp m hm
      (by simp [hdead]) _ _ (fun _ => rfl),
    bssl_tls13_expect_flight_dead_wp ro Γ Ψ 0x70000#64 hs emp m hm (by simp [hdead])
      _ _ ⟨rfl, rfl⟩⟩

/-- Non-vacuous witness: `bssl_tls13_expect_flight` satisfies concrete DOIT `ObsSem.ct`
trace noninterference (`[.load i8 (hsPtr + 23#64), .branch false]`) on dead handshake state. -/
public theorem bssl_expect_flight_ct_nonvacuous (ro : RoState) (Γ : WpEnvG LeakTrace)
    (Ψ : CodeSpecEnvG LeakTrace) (hs : SSL_HANDSHAKE) (hdead : hs.dead = 1#8) :
    let m : Mem 64 := hs.At 0x71000#64
    Func.wpGenRo ro ObsSem.ct Γ Ψ bssl_tls13_expect_flight_body (0x71000#64, ()) m []
      (fun _ _ tr => tr = [.load i8 (0x71000#64 + 23#64), .branch false])
      (fun _ _ _ _ _ => False) := by
  intro m
  have hm : (Eq (hs.At 0x71000#64) ⋆ fun _ => True) m :=
    sep_mono_r (fun _ _ => trivial) (by rw [sep_emp])
  have hct := bssl_tls13_expect_flight_ct ro Γ Ψ 0x71000#64 hs m [] hm
  simpa [hdead] using hct

/-- Non-vacuous witness: `bssl_x509_verify_peer_cert` rejects 9-byte truncated Certificate
payload cleanly with `0`. -/
public theorem bssl_x509_short_reject_nonvacuous (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    Func.wpRoInd ro Γ Ψ bssl_x509_verify_peer_cert_body
      (0x70000#64, 0x73000#64, 9#64, ()) ∅
      (fun r m' => r.1 = 0#32 ∧ m' = ∅) (fun _ _ _ _ => False) :=
  bssl_x509_verify_peer_cert_reject_short_wp ro Γ Ψ 0x70000#64 0x73000#64 9#64 ∅
    (by decide) _ _ ⟨rfl, rfl⟩

#assert_std3 bssl_tls13_protocol_method_wp
#assert_std3 bssl_default_x509_method_wp
#assert_std3 bssl_x509_check_ca_wp
#assert_std3 bssl_x509_noop_methods_wp
#assert_std3 bssl_x509_verify_peer_cert_reject_short_wp
#assert_std3 bssl_tls13_expect_flight_wp
#assert_std3 bssl_tls13_expect_flight_dead_wp
#assert_std3 bssl_tls13_expect_flight_ct
#assert_std3 bssl_tls13_client_step_dead_wp
#assert_std3 bssl_ssl_run_handshake_dead_wp
#assert_std3 bssl_ssl_run_handshake_ind_wp
#assert_std3 hs_expect_flight_ind_wp
#assert_std3 bssl_hs_prim_doit
#assert_std3 bssl_hs_enc_doit
#assert_std3 bssl_hs_fsm_doit
#assert_std3 bssl_asym_doit
#assert_std3 bssl_wire_doit
#assert_std3 bssl_srv_ch_doit
#assert_std3 bssl_srv_flight_doit
#assert_std3 bssl_srv_fsm_doit
#assert_std3 bsslC0ppFns_doit
#assert_std3 bsslTls13FullMod_ok
#assert_std3 bssl_hs_methods_nonvacuous
#assert_std3 bssl_dead_absorbing_nonvacuous
#assert_std3 bssl_expect_flight_ct_nonvacuous
#assert_std3 bssl_x509_short_reject_nonvacuous

end

end LeanQbe.T.Examples.BoringSsl.ProofsHandshake
