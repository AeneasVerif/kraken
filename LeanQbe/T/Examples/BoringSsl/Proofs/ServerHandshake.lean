/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Spec
public import LeanQbe.T.Examples.BoringSsl.Types
public import LeanQbe.T.Examples.BoringSsl.ServerHandshake
public import LeanQbe.T.Examples.BoringSsl.FullMod
public import LeanQbe.T.Examples.BoringSsl.Proofs.Base
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.TailrecLoop
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.Registry
meta import LeanQbe.T.Logic.TailrecLoop
meta import LeanQbe.T.Native.Std3Guard

/-!
# BoringSSL TLS 1.3 Server Handshake Verification (`Proofs/ServerHandshake`)

FrameCalc V2.9 verification (`<= std3`, `0` ISA imports, pure `framecalc`)
of `ServerHandshake.lean` (`ssl/tls13_server.cc`):
1. `C0Arr` byte bridges, zero buffers, and shared callee specs.
2. `.data.rel.ro` `k_bssl_tls13_server_method` resolution (`wpRoInd` & `IsCTRo`), field
   loading, and `bssl_tls13_server_init_wp`.
3. ClientHello parsing (`chp_u16_wp`, `chp_put_u16_wp`, `chp_put_u24_wp`,
   `bssl_parse_tls13_ch_raw_wp`, `bssl_parse_tls13_ch_ctx_wp`).
4. `#assert_std3` audits on every exported theorem (companion `Proofs/ServerFlight` proves
   ServerHello/HRR emission, server flight, ClientFinished RFC 8446 §7.1, FSM & witnesses).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.ServerHandshake

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native LeanQbe.T.SemExt
open LeanQbe.T.Examples.BoringSsl.Spec LeanQbe.T.Examples.BoringSsl.Types
open LeanQbe.T.Examples.BoringSsl.ServerHandshake LeanQbe.T.Examples.BoringSsl.FullMod
open LeanQbe.T.Examples.BoringSsl.Proofs.Base
open scoped LeanQbe.T.FC

public section

/-! ## 1. `C0Arr` Byte Bridges, Zero Buffers & Callee Specs -/

/-- All-zero `n`-byte `C0Arr (BitVec 8) n`. -/
@[expose] public def zeroArr (n : Nat) : C0Arr (BitVec 8) n :=
  ⟨List.replicate n 0#8, List.length_replicate⟩

/-- Convert an exact-length byte list into `C0Arr (BitVec 8) n`. -/
@[expose] public def bytesToArr (n : Nat) (bs : List UInt8) (h : bs.length = n) :
    C0Arr (BitVec 8) n :=
  ⟨bs.map UInt8.toBitVec, by rw [List.length_map, h]⟩

/-- Byte representation of a `C0Arr (BitVec 8) n`. -/
@[expose] public def arrBytes {n : Nat} (a : C0Arr (BitVec 8) n) : List UInt8 :=
  c0ArrToBytes (c0ScalarToBytes 1 8) a

public theorem c0ScalarToBytes_u8 (v : BitVec 8) :
    c0ScalarToBytes 1 8 v = [UInt8.ofNat v.toNat] :=
  toBytes_1_bv8 v

public theorem arrBytes_length {n : Nat} (a : C0Arr (BitVec 8) n) :
    (arrBytes a).length = n := by
  simpa [arrBytes] using c0ArrToBytes_bits_length 1 8 n a

public theorem arrBytes_zeroArr (n : Nat) :
    arrBytes (zeroArr n) = List.replicate n (0 : UInt8) := by
  dsimp only [arrBytes, zeroArr, c0ArrToBytes]
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, List.flatMap_cons, c0ScalarToBytes_u8,
      BitVec.toNat_ofNat, Nat.zero_mod, List.singleton_append]
    exact congrArg ((0 : UInt8) :: ·) ih

@[scoped fc_bytes] public theorem replicate32_to_c0Arr :
    List.replicate 32 (0 : UInt8) = c0ArrToBytes (c0ScalarToBytes 1 8) (zeroArr 32) :=
  (arrBytes_zeroArr 32).symm

@[scoped fc_bytes] public theorem replicate48_to_c0Arr :
    List.replicate 48 (0 : UInt8) = c0ArrToBytes (c0ScalarToBytes 1 8) (zeroArr 48) :=
  (arrBytes_zeroArr 48).symm

@[local grind =] public theorem bv64_sext_zero_raw :
    BitVec.signExtend 64 (0 : BitVec 32) = 0#64 := bv64_signExtend_zero
@[local grind =] private theorem bv64_sext_65_add_1 :
    BitVec.signExtend 64 ((65 : BitVec 32) + 1) = 66#64 := by decide
@[local grind =] private theorem bv64_sext_65_add_4 :
    BitVec.signExtend 64 ((65 : BitVec 32) + 4) = 69#64 := by decide
@[local grind =] private theorem bv64_sext_65_add_5 :
    BitVec.signExtend 64 ((65 : BitVec 32) + 5) = 70#64 := by decide

public theorem arrBytes_bytesToArr (n : Nat) (bs : List UInt8) (h : bs.length = n) :
    arrBytes (bytesToArr n bs h) = bs := by
  dsimp only [arrBytes, bytesToArr, c0ArrToBytes]
  clear h
  induction bs with
  | nil => rfl
  | cons b tl ih =>
    simp only [List.map_cons, List.flatMap_cons, c0ScalarToBytes_u8, List.singleton_append]
    have hb : UInt8.ofNat b.toBitVec.toNat = b := by
      apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq
      simp
    rw [hb, ih]

/-- All-zero `SSL_HANDSHAKE` produced by `bssl_hs_zero_all`. -/
@[expose] public noncomputable def hsZero : SSL_HANDSHAKE :=
  SSL_HANDSHAKE.fromBytes (List.replicate 2752 0)

public theorem hsZero_toBytes : hsZero.toBytes = List.replicate 2752 0 :=
  SSL_HANDSHAKE.toBytes_fromBytes _ List.length_replicate

/-- Partition `(hs_buf, hs_buf_cap)` computed by `bssl_tls13_server_init`. -/
@[expose] public def srvInitHsBuf (workBuf workCap : BitVec 64) : BitVec 64 × BitVec 64 :=
  if workBuf ≠ 0#64 ∧ 34000 ≤ workCap.toNat then
    (workBuf + 16896#64, workCap - 16896#64)
  else if workBuf ≠ 0#64 ∧ 16384 ≤ workCap.toNat then
    let half := workCap >>> 1
    (workBuf + half, workCap - half)
  else (0#64, 0#64)

/-- Callee specification for `bssl_memzero_u8(dst, n)`. -/
@[expose] public def bsslMemzeroSpec : Spec [i64, i64] [] :=
  fun (dst, n, ()) m Q _ =>
    ∃ (old : List UInt8) (R : Mem 64 → Prop),
      old.length = n.toNat ∧
      (bytes dst old ⋆ R) m ∧
      ∀ m', (bytes dst (List.replicate n.toNat 0) ⋆ R) m' → Q () m'

/-- Callee specification for `bssl_memcpy_u8(dst, src, n)`. -/
@[expose] public def bsslMemcpySpec : Spec [i64, i64, i64] [] :=
  fun (dst, src, n, ()) m Q _ =>
    ∃ (old srcBs : List UInt8) (R : Mem 64 → Prop),
      old.length = n.toNat ∧ srcBs.length = n.toNat ∧
      (bytes dst old ⋆ bytes src srcBs ⋆ R) m ∧
      ∀ m', (bytes dst srcBs ⋆ bytes src srcBs ⋆ R) m' → Q () m'

/-- Callee specification for `bssl_ct_memeq(a, b, n)`. -/
@[expose] public def bsslCtMemeqSpec : Spec [i64, i64, i64] [i64] :=
  fun (a, b, n, ()) m Q _ =>
    ∃ (aBs bBs : List UInt8) (R : Mem 64 → Prop),
      aBs.length = n.toNat ∧ bBs.length = n.toNat ∧
      (bytes a aBs ⋆ bytes b bBs ⋆ R) m ∧
      Q (if aBs == bBs then 1#64 else 0#64, ()) m

/-- Callee specification for `bssl_hs_zero_all(hs)`. -/
@[expose] public def bsslHsZeroAllSpec : Spec [i64] [] :=
  fun (hsPtr, ()) m Q _ =>
    ∃ (hs : SSL_HANDSHAKE) (R : Mem 64 → Prop),
      (bytes hsPtr hs.toBytes ⋆ R) m ∧
      ∀ m', (bytes hsPtr hsZero.toBytes ⋆ R) m' → Q () m'

/-- Callee specification for `bssl_default_x509_method()`. -/
@[expose] public def bsslDefaultX509MethodSpec (x509Ptr : BitVec 64) : Spec [] [i64] :=
  fun () m Q _ => Q (x509Ptr, ()) m

/-- Callee specification for `bssl_transcript_init(tr, buf, cap)`. -/
@[expose] public def bsslTranscriptInitSpec (trOk : Bool) (trPost : SSL_TRANSCRIPT) :
    Spec [i64, i64, i64] [i32] :=
  fun (trPtr, _buf, _cap, ()) m Q _ =>
    ∃ (tr0 : SSL_TRANSCRIPT) (R : Mem 64 → Prop),
      (bytes trPtr tr0.toBytes ⋆ R) m ∧
      ∀ m', (bytes trPtr (if trOk then trPost else tr0).toBytes ⋆ R) m' →
        Q (if trOk then 1#32 else 0#32, ()) m'

/-- Callee specification for `bssl_x509_extract_ed25519_cert`. -/
@[expose] public def bsslExtractEd25519CertSpec (certOk : Bool)
    (tbsOff tbsLen sigOff : BitVec 64) (pub32 : List UInt8) (hpub : pub32.length = 32) :
    Spec [i64, i64, i64, i64, i64, i64] [i32] :=
  fun (_certPtr, _certLen, tbsOffP, tbsLenP, pubP, sigOffP, ()) m Q _ =>
    ∃ (o0 l0 s0 : BitVec 64) (p0 : List UInt8) (R : Mem 64 → Prop),
      p0.length = 32 ∧
      (cell64 tbsOffP o0 ⋆ cell64 tbsLenP l0 ⋆ bytes pubP p0 ⋆ cell64 sigOffP s0 ⋆ R) m ∧
      ∀ m', (cell64 tbsOffP (if certOk then tbsOff else o0) ⋆
          cell64 tbsLenP (if certOk then tbsLen else l0) ⋆
          bytes pubP (if certOk then c0ArrToBytes (c0ScalarToBytes 1 8) (bytesToArr 32 pub32 hpub)
                      else p0) ⋆
          cell64 sigOffP (if certOk then sigOff else s0) ⋆ R) m' →
        Q (if certOk then 1#32 else 0#32, ()) m'

/-! ## 2. `.data.rel.ro` Server Protocol Method & `bssl_tls13_server_init` -/

/-- `bssl_tls13_server_protocol_method()` returns `ro.addr "k_bssl_tls13_server_method__ro_bytes"`.
-/
public theorem bssl_tls13_server_protocol_method_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (p : BitVec 64) (hp : ro.addr "k_bssl_tls13_server_method__ro_bytes" = some p)
    (m : Mem 64) (Q : Post [i64]) (X : XPost) (hQ : Q (p, ()) m) :
    Func.wpRoInd ro Γ Ψ bssl_tls13_server_protocol_method_body () m Q X := by
  dsimp only [Func.wpRoInd, bssl_tls13_server_protocol_method_body]
  sym => fsteps

/-- `bssl_tls13_server_protocol_method()` is DOIT constant-time with empty leakage trace `[]`. -/
public theorem bssl_tls13_server_protocol_method_ct (ro : RoState) (Γ : WpEnvG LeakTrace)
    (Ψ : CodeSpecEnvG LeakTrace) (p : BitVec 64)
    (hp : ro.addr "k_bssl_tls13_server_method__ro_bytes" = some p) :
    Func.IsCTRo (Pub := Unit) (Sec := BitVec 64) ro Γ Ψ bssl_tls13_server_protocol_method_body
      (fun _ _ => ()) (fun _ _ => ∅) (fun _ _ => True) (fun _ => []) := by
  intro _ _ tr₀ _
  dsimp only [Func.wpGenRo, bssl_tls13_server_protocol_method_body, wpGenRo, ObsSem.ct]
  exact ⟨p, hp, by simp⟩

/-- In any conforming `RoState` for `bsslTls13FullMod`, `"k_bssl_tls13_server_method__ro_bytes"`
and `"k_srv_hrr_random"` resolve via `Proofs.Base.roConformsAt_roAddr_byName`. -/
public theorem bssl_srv_rodata_addrs_exist {ro : RoState}
    (hconf : RoConformsAt bsslTls13FullMod ro) :
    (∃ p, ro.addr "k_bssl_tls13_server_method__ro_bytes" = some p) ∧
    (∃ q, ro.addr "k_srv_hrr_random" = some q) :=
  ⟨roConformsAt_roAddr_byName hconf (by t_kernel_rfl),
   roConformsAt_roAddr_byName hconf (by t_kernel_rfl)⟩

/-- Helper loading all 3 server method-table callbacks (`set_read_state`, `set_write_state`,
`do_handshake`) from a `.data.rel.ro` `SSL_PROTOCOL_METHOD` table via `roMethodField_load`. -/
public theorem bssl_srv_method_relro_loads (ro : RoState) (tblPtr : BitVec 64)
    (pm : SSL_PROTOCOL_METHOD) (R_ro : Mem 64 → Prop) (m : Mem 64)
    (hdisj : m.inter ro.mem = ∅) (hro : (Eq (pm.At tblPtr) ⋆ R_ro) ro.mem) :
    loadVal (roLoadMem ro.mem m) i64 (tblPtr + BitVec.ofInt 64 16) = some pm.set_read_state ∧
    loadVal (roLoadMem ro.mem m) i64 (tblPtr + BitVec.ofInt 64 24) = some pm.set_write_state ∧
    loadVal (roLoadMem ro.mem m) i64 (tblPtr + BitVec.ofInt 64 32) = some pm.do_handshake :=
  ⟨roMethodField_load ro tblPtr pm.set_read_state pm.toBytes 40 16 R_ro m hdisj
      (SSL_PROTOCOL_METHOD.toBytes_length pm) (by decide) (by decide)
      (SSL_PROTOCOL_METHOD.slice_set_read_state pm) hro,
   roMethodField_load ro tblPtr pm.set_write_state pm.toBytes 40 24 R_ro m hdisj
      (SSL_PROTOCOL_METHOD.toBytes_length pm) (by decide) (by decide)
      (SSL_PROTOCOL_METHOD.slice_set_write_state pm) hro,
   roMethodField_load ro tblPtr pm.do_handshake pm.toBytes 40 32 R_ro m hdisj
      (SSL_PROTOCOL_METHOD.toBytes_length pm) (by decide) (by decide)
      (SSL_PROTOCOL_METHOD.slice_do_handshake pm) hro⟩

@[expose] public def bsslMemzeroConstSpec (k : Nat) : Spec [i64, i64] [] :=
  fun (dst, len, ()) m Q _ =>
    len.toNat = k ∧
    ∃ (old : List UInt8) (R : Mem 64 → Prop),
      old.length = k ∧
      (bytes dst old ⋆ R) m ∧
      ∀ m', (bytes dst (c0ArrToBytes (c0ScalarToBytes 1 8) (zeroArr k)) ⋆ R) m' → Q () m'

private def bsslMemcpyConstSpec (k : Nat) : Spec [i64, i64, i64] [] :=
  fun (dst, src, len, ()) m Q _ =>
    len.toNat = k ∧
    ∃ (old srcBs : List UInt8) (R : Mem 64 → Prop),
      old.length = k ∧ srcBs.length = k ∧
      (bytes dst old ⋆ bytes src srcBs ⋆ R) m ∧
      ∀ m', (bytes dst srcBs ⋆ bytes src srcBs ⋆ R) m' → Q () m'

public theorem memzero_const_spec (Γ : Env) (k : Nat)
    (hZ : ∀ xs m Q X, bsslMemzeroSpec xs m Q X → Γ "bssl_memzero_u8" [i64, i64] [] xs m Q X) :
    ∀ xs m Q X, bsslMemzeroConstSpec k xs m Q X → Γ "bssl_memzero_u8" [i64, i64] [] xs m Q X := by
  rintro ⟨dst, len, ⟨⟩⟩ m Q X ⟨hlen, old, R, hold, hm, hQ⟩
  refine hZ _ m Q X ⟨old, R, by rw [hlen, hold], hm, fun m' hm' => hQ m' ?_⟩
  rw [hlen, ← show c0ArrToBytes (c0ScalarToBytes 1 8) (zeroArr k) = List.replicate k 0 from
    arrBytes_zeroArr k] at hm'
  exact hm'

private theorem memcpy_const_spec (Γ : Env) (k : Nat)
    (hC : ∀ xs m Q X, bsslMemcpySpec xs m Q X → Γ "bssl_memcpy_u8" [i64, i64, i64] [] xs m Q X) :
    ∀ xs m Q X, bsslMemcpyConstSpec k xs m Q X →
      Γ "bssl_memcpy_u8" [i64, i64, i64] [] xs m Q X := by
  rintro ⟨dst, src, len, ⟨⟩⟩ m Q X ⟨hlen, old, srcBs, R, hold, hsrc, hm, hQ⟩
  exact hC _ m Q X ⟨old, srcBs, R, by rw [hlen, hold], by rw [hlen, hsrc], hm, hQ⟩

/-- `bssl_tls13_server_init` returns `0` immediately on null `ctx` or null `cred`. -/
public theorem bssl_tls13_server_init_null_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (ctxPtr trBuf trCap workBuf workCap credPtr : BitVec 64)
    (hnull : ctxPtr = 0#64 ∨ credPtr = 0#64) (m : Mem 64) (Q : Post [i32]) (X : XPost)
    (hQ : Q (0#32, ()) m) :
    Func.wpRoInd ro Γ Ψ bssl_tls13_server_init_body
      (ctxPtr, trBuf, trCap, workBuf, workCap, credPtr, ()) m Q X := by
  dsimp only [Func.wpRoInd, bssl_tls13_server_init_body]
  rcases hnull with rfl | rfl <;> sym => fsteps

private theorem bv64_eq_zero_of_take_drop_replicate (v : BitVec 64) (off n : Nat)
    (h : off + 8 ≤ n)
    (hsl : List.take 8 (List.drop off (List.replicate n (0 : UInt8))) = Int.toBytes 8 v.toInt) :
    v = 0#64 := by
  rw [List.drop_replicate, List.take_replicate, Nat.min_eq_left (by omega)] at hsl
  have h0 : Int.toBytes 8 (0#64).toInt = List.replicate 8 (0 : UInt8) := by decide
  rw [← BitVec.ofInt_ofBytes_toBytes 64 8 rfl v, ← hsl, ← h0,
    BitVec.ofInt_ofBytes_toBytes 64 8 rfl]

public theorem stackalloc_exit {H : Mem 64 → Prop} {p : BitVec 64} {sz : Nat} {m : Mem 64}
    {P : Mem 64 → Prop} (hm : (H ⋆ region p sz) m) (hP : ∀ m', H m' → P m') :
    ∃ m', (Eq m' ⋆ region p sz) m ∧ P m' := by
  obtain ⟨ml, mr, hu, hd, hml, hmr⟩ := sep_iff.mp hm
  exact ⟨ml, sep_iff.mpr ⟨ml, mr, hu, hd, rfl, hmr⟩, hP ml hml⟩

private theorem stackalloc_exit4 {H : Mem 64 → Prop} (p0 p1 p2 p3 : BitVec 64)
    {s0 s1 s2 s3 : Nat} {m : Mem 64} {r : BitVec 32 × PUnit}
    {done0 done1 done2 : Post [i32]} {P : Mem 64 → Prop}
    (hm : (H ⋆ region p0 s0 ⋆ region p1 s1 ⋆ region p2 s2 ⋆ region p3 s3) m)
    (hd2 : ∀ mA, (∃ mB, (Eq mB ⋆ region p2 s2) mA ∧ done1 r mB) → done2 r mA)
    (hd1 : ∀ mB, (∃ mC, (Eq mC ⋆ region p1 s1) mB ∧ done0 r mC) → done1 r mB)
    (hd0 : ∀ mC, (∃ mD, (Eq mD ⋆ region p0 s0) mC ∧ P mD) → done0 r mC)
    (hP : ∀ mD, H mD → P mD) :
    ∃ mA, (Eq mA ⋆ region p3 s3) m ∧ done2 r mA :=
  stackalloc_exit (H := H ⋆ region p0 s0 ⋆ region p1 s1 ⋆ region p2 s2) (by fperm hm) fun _ hA =>
    hd2 _ (stackalloc_exit (H := H ⋆ region p0 s0 ⋆ region p1 s1) (by fperm hA) fun _ hB =>
      hd1 _ (stackalloc_exit (H := H ⋆ region p0 s0) (by fperm hB) fun _ hC =>
        hd0 _ (stackalloc_exit (H := H) hC hP)))

private theorem ex_intro_ctx {p cp : BitVec 64} {cred : BSSL_SERVER_CRED} {R : Mem 64 → Prop}
    {m : Mem 64} {Q : SSL_SERVER_CTX → Prop} {c : SSL_SERVER_CTX}
    (hm : (Eq (c.At p) ⋆ (Eq (cred.At cp) ⋆ R)) m) (hq : Q c) :
    ∃ x : SSL_SERVER_CTX, (Eq (x.At p) ⋆ Eq (cred.At cp) ⋆ R) m ∧ Q x :=
  ⟨c, by fperm hm, hq⟩

private theorem srv_init_post_fields (ctx1 : SSL_SERVER_CTX) (cred : BSSL_SERVER_CRED)
    (srvMethodPtr x509Ptr workBuf workCap : BitVec 64) (trPost : SSL_TRANSCRIPT)
    (pub32 : List UInt8) (hpub : pub32.length = 32)
    (hpre : ctx1.hs.is_server = 1#8 ∧ ctx1.hs.in_handshake = 1#8 ∧
      ctx1.hs.min_version = 0x0304#16 ∧ ctx1.hs.max_version = 0x0304#16 ∧
      ctx1.hs.selected_group = 0x001d#16 ∧
      ctx1.hs.method = srvMethodPtr ∧ ctx1.hs.x509_method = x509Ptr ∧
      ctx1.hs.work_buf = workBuf ∧ ctx1.hs.work_cap = workCap ∧
      (ctx1.hs.hs_buf, ctx1.hs.hs_buf_cap) = srvInitHsBuf workBuf workCap ∧
      ctx1.rbio = 0#64 ∧ ctx1.wbio = 0#64 ∧
      ctx1.in_buf = 0#64 ∧ ctx1.in_len = 0#64 ∧ ctx1.in_cap = 0#64) :
    let ctxF := ((((((ctx1.set_hs_transcript trPost).set_cred_pubkey
      (bytesToArr 32 pub32 hpub)).set_cred_cert_der cred.cert_der).set_cred_cert_der_len
      cred.cert_der_len).set_cred_priv_seed cred.priv_seed).set_srv_state 0#32).set_send_ccs 1#32
    ctxF.hs.is_server = 1#8 ∧ ctxF.hs.in_handshake = 1#8 ∧
    ctxF.hs.min_version = 0x0304#16 ∧ ctxF.hs.max_version = 0x0304#16 ∧
    ctxF.hs.selected_group = 0x001d#16 ∧
    ctxF.hs.method = srvMethodPtr ∧ ctxF.hs.x509_method = x509Ptr ∧
    ctxF.hs.work_buf = workBuf ∧ ctxF.hs.work_cap = workCap ∧
    (ctxF.hs.hs_buf, ctxF.hs.hs_buf_cap) = srvInitHsBuf workBuf workCap ∧
    ctxF.hs.transcript = trPost ∧
    ctxF.cred.cert_der = cred.cert_der ∧ ctxF.cred.cert_der_len = cred.cert_der_len ∧
    ctxF.cred.priv_seed = cred.priv_seed ∧
    ctxF.cred.pubkey = bytesToArr 32 pub32 hpub ∧
    ctxF.srv_state = 0#32 ∧ ctxF.send_ccs = 1#32 ∧
    ctxF.rbio = 0#64 ∧ ctxF.wbio = 0#64 ∧
    ctxF.in_buf = 0#64 ∧ ctxF.in_len = 0#64 ∧ ctxF.in_cap = 0#64 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := hpre
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | rfl | (simpa only [SSL_SERVER_CTX.set_send_ccs, SSL_SERVER_CTX.set_srv_state,
    SSL_SERVER_CTX.set_cred_priv_seed, SSL_SERVER_CTX.set_cred_cert_der_len,
    SSL_SERVER_CTX.set_cred_cert_der, SSL_SERVER_CTX.set_cred_pubkey,
    SSL_SERVER_CTX.set_hs_transcript, BSSL_SERVER_CRED.set_priv_seed,
    BSSL_SERVER_CRED.set_cert_der_len, BSSL_SERVER_CRED.set_cert_der,
    BSSL_SERVER_CRED.set_pubkey, SSL_HANDSHAKE.set_transcript] using ‹_›)

/-- `bssl_tls13_server_init` zeroes `SSL_SERVER_CTX`, sets `hs.is_server := 1`, installs
`.data.rel.ro` `k_bssl_tls13_server_method` and `bssl_default_x509_method`, partitions
`hs->hs_buf`, initializes `hs->transcript`, extracts the Ed25519 public key from `cred->cert_der`
(returning `0` on transcript failure or bad certificate), and sets `srv_state := 0`,
`send_ccs := 1`. -/
public theorem bssl_tls13_server_init_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (srvMethodPtr x509Ptr : BitVec 64)
    (hSrvM : ro.addr "k_bssl_tls13_server_method__ro_bytes" = some srvMethodPtr)
    (trOk certOk : Bool) (trPost : SSL_TRANSCRIPT)
    (tbsOff tbsLen sigOff : BitVec 64) (pub32 : List UInt8) (hpub : pub32.length = 32)
    (hHsZero : ∀ xs m Q X, bsslHsZeroAllSpec xs m Q X →
      Γ "bssl_hs_zero_all" [i64] [] xs m Q X)
    (hMemzero : ∀ xs m Q X, bsslMemzeroSpec xs m Q X →
      Γ "bssl_memzero_u8" [i64, i64] [] xs m Q X)
    (hMemcpy : ∀ xs m Q X, bsslMemcpySpec xs m Q X →
      Γ "bssl_memcpy_u8" [i64, i64, i64] [] xs m Q X)
    (hX509M : ∀ xs m Q X, bsslDefaultX509MethodSpec x509Ptr xs m Q X →
      Γ "bssl_default_x509_method" [] [i64] xs m Q X)
    (hTrInit : ∀ xs m Q X, bsslTranscriptInitSpec trOk trPost xs m Q X →
      Γ "bssl_transcript_init" [i64, i64, i64] [i32] xs m Q X)
    (hCertExt : ∀ xs m Q X,
      bsslExtractEd25519CertSpec certOk tbsOff tbsLen sigOff pub32 hpub xs m Q X →
      Γ "bssl_x509_extract_ed25519_cert" [i64, i64, i64, i64, i64, i64] [i32] xs m Q X)
    (ctxPtr trBuf trCap workBuf workCap credPtr : BitVec 64)
    (hCtxNN : ctxPtr ≠ 0#64) (hCredNN : credPtr ≠ 0#64)
    (ctx0 : SSL_SERVER_CTX) (cred : BSSL_SERVER_CRED) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (Eq (ctx0.At ctxPtr) ⋆ Eq (cred.At credPtr) ⋆ R) m)
    (Q : Post [i32]) (X : XPost)
    (hQ : ∀ (ctx' : SSL_SERVER_CTX) m', (Eq (ctx'.At ctxPtr) ⋆ Eq (cred.At credPtr) ⋆ R) m' →
      ((trOk = true ∧ certOk = true) →
        ctx'.hs.is_server = 1#8 ∧ ctx'.hs.in_handshake = 1#8 ∧
        ctx'.hs.min_version = 0x0304#16 ∧ ctx'.hs.max_version = 0x0304#16 ∧
        ctx'.hs.selected_group = 0x001d#16 ∧
        ctx'.hs.method = srvMethodPtr ∧ ctx'.hs.x509_method = x509Ptr ∧
        ctx'.hs.work_buf = workBuf ∧ ctx'.hs.work_cap = workCap ∧
        (ctx'.hs.hs_buf, ctx'.hs.hs_buf_cap) = srvInitHsBuf workBuf workCap ∧
        ctx'.hs.transcript = trPost ∧
        ctx'.cred.cert_der = cred.cert_der ∧ ctx'.cred.cert_der_len = cred.cert_der_len ∧
        ctx'.cred.priv_seed = cred.priv_seed ∧
        ctx'.cred.pubkey = bytesToArr 32 pub32 hpub ∧
        ctx'.srv_state = 0#32 ∧ ctx'.send_ccs = 1#32 ∧
        ctx'.rbio = 0#64 ∧ ctx'.wbio = 0#64 ∧
        ctx'.in_buf = 0#64 ∧ ctx'.in_len = 0#64 ∧ ctx'.in_cap = 0#64) →
      Q (if trOk && certOk then 1#32 else 0#32, ()) m') :
    Func.wpRoInd ro Γ Ψ bssl_tls13_server_init_body
      (ctxPtr, trBuf, trCap, workBuf, workCap, credPtr, ()) m Q X := by
  have hZ32 := memzero_const_spec Γ 32 hMemzero
  have hC32 := memcpy_const_spec Γ 32 hMemcpy
  have hHs0_hsbuf : hsZero.hs_buf = 0#64 ∧ hsZero.hs_buf_cap = 0#64 :=
    ⟨bv64_eq_zero_of_take_drop_replicate hsZero.hs_buf 2696 2752 (by decide)
        (by rw [← hsZero_toBytes]; exact SSL_HANDSHAKE.slice_hs_buf hsZero),
     bv64_eq_zero_of_take_drop_replicate hsZero.hs_buf_cap 2712 2752 (by decide)
        (by rw [← hsZero_toBytes]; exact SSL_HANDSHAKE.slice_hs_buf_cap hsZero)⟩
  have hCtxNeNat : ctxPtr.toNat ≠ 0 := fun h => hCtxNN (BitVec.eq_of_toNat_eq h)
  have hCredNeNat : credPtr.toNat ≠ 0 := fun h => hCredNN (BitVec.eq_of_toNat_eq h)
  let PreOk (c : SSL_SERVER_CTX) : Prop :=
    c.hs.is_server = 1#8 ∧ c.hs.in_handshake = 1#8 ∧
    c.hs.min_version = 0x0304#16 ∧ c.hs.max_version = 0x0304#16 ∧
    c.hs.selected_group = 0x001d#16 ∧
    c.hs.method = srvMethodPtr ∧ c.hs.x509_method = x509Ptr ∧
    c.hs.work_buf = workBuf ∧ c.hs.work_cap = workCap ∧
    (c.hs.hs_buf, c.hs.hs_buf_cap) = srvInitHsBuf workBuf workCap ∧
    c.rbio = 0#64 ∧ c.wbio = 0#64 ∧
    c.in_buf = 0#64 ∧ c.in_len = 0#64 ∧ c.in_cap = 0#64
  dsimp only [Func.wpRoInd, bssl_tls13_server_init_body]
  sym =>
    fsteps_nogrp
    fcall! hHsZero
    fsteps_nogrp
    fcall! hZ32
    fsteps_nogrp
    fcall! hZ32
    fsteps_nogrp
    fcall! hX509M
    fstep; fstep; fstep; fstep; fstep; fstep
    ftactic =>
      refine FC.Head.wpRoInd_join_group
        (fun _ mJ => ∃ cJ : SSL_SERVER_CTX,
          (Eq (cJ.At ctxPtr) ⋆ Eq (cred.At credPtr) ⋆ R) mJ ∧ PreOk cJ) ?_ ?_
      · rintro _ ⟨⟩ mJ ⟨cJ, hmJ, hPreJ⟩
        dsimp only [Blocks.get_here]
        cases trOk
        · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hQ
          sym =>
            fstep
            fcall! hTrInit
            fsteps_nogrp
            tactic => exact hQ _ _ (by framecalc) (by intro h; exact nomatch h.1)
        · simp only [Bool.true_and] at hQ
          sym =>
            fstep
            fcall! hTrInit
            ftactic => simp only [↓reduceIte] at *
            fstep; fstep
            ftactic =>
              refine FC.Head.head_wpRoInd_stackalloc (by assumption)
                ⟨by decide, by decide, by decide⟩ ?_
              intro p0 bs0 _ hl0 _ m0 hm0 done0 hd0
              sym =>
                fstep
                ftactic =>
                  refine FC.Head.head_wpRoInd_stackalloc (by assumption)
                    ⟨by decide, by decide, by decide⟩ ?_
                  intro p1 bs1 _ hl1 _ m1 hm1 done1 hd1
                  sym =>
                    fstep
                    ftactic =>
                      refine FC.Head.head_wpRoInd_stackalloc (by assumption)
                        ⟨by decide, by decide, by decide⟩ ?_
                      intro p2 bs2 _ hl2 _ m2 hm2 done2 hd2
                      sym =>
                        fstep; fstep; fstep; fstep; fstep; fstep; fstep
                        fstep; fstep; fstep; fstep; fstep; fstep
                        ftactic =>
                          refine FC.Head.head_wpRoInd_stackalloc (by assumption)
                            ⟨by decide, by decide, by decide⟩ ?_
                          intro p3 bs3 _ hl3 _ m3 hm3 done3 hd3
                          cases certOk
                          · simp only [Bool.false_eq_true, ↓reduceIte] at hQ
                            sym =>
                              fsteps_nogrp
                              fcall! hCertExt
                              ftactic => simp only [Bool.false_eq_true, ↓reduceIte] at *
                              fsteps_nogrp
                              tactic =>
                                refine stackalloc_exit4 p0 p1 p2 p3 (r := (0#32, ()))
                                  (H := Eq ((cJ.set_hs_transcript trPost).At ctxPtr) ⋆
                                    Eq (cred.At credPtr) ⋆ R)
                                  (by framecalc) (fun mA h => hd2 _ mA h)
                                  (fun mB h => hd1 _ mB h) (fun mC h => hd0 _ mC h)
                                  (fun mD hH => hQ _ mD hH (by intro h'; exact nomatch h'.2))
                          · simp only [↓reduceIte] at hQ
                            sym =>
                              fsteps_nogrp
                              fcall! hCertExt
                              ftactic => simp only [↓reduceIte] at *
                              fsteps_nogrp
                              fcall! hC32
                              fsteps_nogrp
                              fcall! hC32
                              fsteps_nogrp
                              tactic =>
                                let cF := ((((((cJ.set_hs_transcript trPost).set_cred_pubkey
                                  (bytesToArr 32 pub32 hpub)).set_cred_cert_der
                                  cred.cert_der).set_cred_cert_der_len
                                  cred.cert_der_len).set_cred_priv_seed
                                  cred.priv_seed).set_srv_state 0#32).set_send_ccs 1#32
                                refine stackalloc_exit4 p0 p1 p2 p3 (r := (1#32, ()))
                                  (H := Eq (cF.At ctxPtr) ⋆ Eq (cred.At credPtr) ⋆ R)
                                  (by framecalc) (fun mA h => hd2 _ mA h)
                                  (fun mB h => hd1 _ mB h) (fun mC h => hd0 _ mC h)
                                  (fun mD hH => hQ cF mD hH (fun _ =>
                                    srv_init_post_fields cJ cred srvMethodPtr x509Ptr workBuf
                                      workCap trPost pub32 hpub hPreJ))
      · intro J hJ
        sym =>
          fsteps_nogrp
          all_goals
            tactic =>
              apply ex_intro_ctx
              · assumption
              · dsimp only [PreOk, srvInitHsBuf]
                refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl⟩
                split
                · try simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at *
                  first | (exfalso; grind) | rfl
                · split
                  · try simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at *
                    try simp only [show (workCap >>> (BitVec.toNat 1 % 64)) =
                      workCap >>> 1 from rfl]
                    first | (exfalso; grind) | rfl
                  · try simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at *
                    first | (exfalso; grind) | (exact Prod.ext hHs0_hsbuf.1 hHs0_hsbuf.2)

/-! ## 3. ClientHello Parsing (`ch_raw`, `ch_ctx`) & ServerHello / HRR Emission -/

/-- Big-endian 16-bit integer read from `bs` at byte offset `off`. -/
@[expose] public def beU16 (bs : List UInt8) (off : Nat) : BitVec 16 :=
  ((bs.getD off 0).toBitVec.setWidth 16 <<< 8) ||| (bs.getD (off + 1) 0).toBitVec.setWidth 16

/-- Big-endian 2-byte encoding of a `BitVec 16`. -/
@[expose] public def u16BeBytes (v : BitVec 16) : List UInt8 :=
  [UInt8.ofNat (v.toNat / 256), UInt8.ofNat (v.toNat % 256)]

/-- Big-endian 3-byte encoding of a 24-bit length `BitVec 64`. -/
@[expose] public def u24BeBytes (v : BitVec 64) : List UInt8 :=
  [UInt8.ofNat ((v.toNat / 65536) % 256), UInt8.ofNat ((v.toNat / 256) % 256),
   UInt8.ofNat (v.toNat % 256)]

public theorem u16BeBytes_length (v : BitVec 16) : (u16BeBytes v).length = 2 := rfl
public theorem u24BeBytes_length (v : BitVec 64) : (u24BeBytes v).length = 3 := rfl
@[local grind =] private theorem u16BeBytes_length_grind (v : BitVec 16) :
    (u16BeBytes v).length = 2 := rfl
@[local grind =] private theorem u24BeBytes_length_grind (v : BitVec 64) :
    (u24BeBytes v).length = 3 := rfl

/-- Pure specification of `chp_has_u16` scanning 2-byte big-endian entries from offset `i`. -/
@[expose] public def chpHasU16From (bs : List UInt8) (needle : BitVec 16) : Nat → Nat → Bool
  | 0, _ => false
  | fuel + 1, i =>
    if i < bs.length then
      if beU16 bs i == needle then true else chpHasU16From bs needle fuel (i + 2)
    else false

/-- Pure specification of `chp_has_u16(p, byte_len, needle)`. -/
@[expose] public def chpHasU16Spec (bs : List UInt8) (needle : BitVec 16) : Bool :=
  if bs.length % 2 != 0 then false else chpHasU16From bs needle bs.length 0

/-- Server-preference TLS 1.3 cipher selection (`0x1301 > 0x1302 > 0x1303 > 0`). -/
@[expose] public def chpSelectCipher (mask : BitVec 8) : BitVec 16 :=
  if (mask &&& 1#8) != 0#8 then 0x1301#16
  else if (mask &&& 2#8) != 0#8 then 0x1302#16
  else if (mask &&& 4#8) != 0#8 then 0x1303#16
  else 0#16

/-- Scan cipher-suite vector `bs[off .. off + len)` updating the 3-bit preference mask. -/
@[expose] public def chpScanCiphersFrom (bs : List UInt8) (off len : Nat) :
    Nat → Nat → BitVec 8 → BitVec 8
  | 0, _, mask => mask
  | fuel + 1, i, mask =>
    if i < len then
      let c := beU16 bs (off + i)
      let mask' :=
        if c == 0x1301#16 then mask ||| 1#8
        else if c == 0x1302#16 then mask ||| 2#8
        else if c == 0x1303#16 then mask ||| 4#8
        else mask
      chpScanCiphersFrom bs off len fuel (i + 2) mask'
    else mask

/-- Result of parsing `key_share` entries (`chp_find_ks`). -/
inductive KsParseRes
  | err (code : BitVec 32)
  | ok (x25519? p256? : Option (List UInt8))
  deriving DecidableEq, Repr

/-- Pure specification of `chp_find_ks` (dual X25519 32B + P-256 65B, dup/bad-len `-47`). -/
@[expose] public def chpFindKsGo (bs : List UInt8) :
    Nat → Nat → List (BitVec 16) → Option (List UInt8) → Option (List UInt8) → KsParseRes
  | 0, _, _, ox, op => .ok ox op
  | fuel + 1, kp, seen, ox, op =>
    if kp < bs.length then
      if kp + 4 > bs.length then .err (-50#32)
      else
        let grp := beU16 bs kp
        let klen := (beU16 bs (kp + 2)).toNat
        let kp' := kp + 4
        if klen == 0 || kp' + klen > bs.length then .err (-50#32)
        else if seen.contains grp then .err (-47#32)
        else
          let seen' := if seen.length < 16 then seen ++ [grp] else seen
          if grp == 0x001d#16 then
            if klen != 32 then .err (-47#32)
            else chpFindKsGo bs fuel (kp' + klen) seen' (some ((bs.drop kp').take 32)) op
          else if grp == 0x0017#16 then
            if klen != 65 then .err (-47#32)
            else chpFindKsGo bs fuel (kp' + klen) seen' ox (some ((bs.drop kp').take 65))
          else chpFindKsGo bs fuel (kp' + klen) seen' ox op
    else .ok ox op

@[expose] public def chpFindKsSpec (bs : List UInt8) : KsParseRes :=
  chpFindKsGo bs bs.length 0 [] none none

/-- Result of parsing ClientHello extensions (`chp_parse_exts`). -/
inductive ExtParseRes
  | err (code : BitVec 32)
  | ok (f0 f1 f2 f3 : BitVec 8) (x25519? p256? : Option (List UInt8))
  deriving DecidableEq, Repr

/-- Pure specification of `chp_parse_exts` (dup ext `-47`, `0x002b`/`0x000a`/`0x000d`/`0x0033`). -/
@[expose] public noncomputable def chpParseExtsGo (bs : List UInt8) :
    Nat → Nat → List (BitVec 16) → BitVec 8 → BitVec 8 → BitVec 8 → BitVec 8 →
    Option (List UInt8) → Option (List UInt8) → ExtParseRes
  | 0, _, _, f0, f1, f2, f3, ox, op => .ok f0 f1 f2 f3 ox op
  | fuel + 1, pos, seen, f0, f1, f2, f3, ox, op =>
    if pos < bs.length then
      if pos + 4 > bs.length then .err (-50#32)
      else
        let et := beU16 bs pos
        let el := (beU16 bs (pos + 2)).toNat
        let p' := pos + 4
        if p' + el > bs.length then .err (-50#32)
        else if seen.contains et then .err (-47#32)
        else
          let seen' := if seen.length < 32 then seen ++ [et] else seen
          let extData := (bs.drop p').take el
          if et == 0x002b#16 then
            if el < 3 || 1 + (bs.getD p' 0).toNat != el || ((el - 1) % 2 != 0) then .err (-50#32)
            else
              let f0' := (f0 ||| 1#8) |||
                (if chpHasU16Spec (extData.drop 1) 0x0304#16 then 2#8 else 0#8)
              chpParseExtsGo bs fuel (p' + el) seen' f0' f1 f2 f3 ox op
          else if et == 0x000a#16 then
            if el < 4 || 2 + (beU16 bs p').toNat != el || ((el - 2) % 2 != 0) then .err (-50#32)
            else
              let g1 := f1 ||| 1#8
              let g2 := if chpHasU16Spec (extData.drop 2) 0x001d#16 then g1 ||| 2#8 else g1
              let f1' := if chpHasU16Spec (extData.drop 2) 0x0017#16 then g2 ||| 4#8 else g2
              chpParseExtsGo bs fuel (p' + el) seen' f0 f1' f2 f3 ox op
          else if et == 0x000d#16 then
            if el < 4 || 2 + (beU16 bs p').toNat != el || ((el - 2) % 2 != 0) then .err (-50#32)
            else
              let f2' := (f2 ||| 1#8) |||
                (if chpHasU16Spec (extData.drop 2) 0x0807#16 then 2#8 else 0#8)
              chpParseExtsGo bs fuel (p' + el) seen' f0 f1 f2' f3 ox op
          else if et == 0x0033#16 then
            if el < 2 || 2 + (beU16 bs p').toNat != el then .err (-50#32)
            else match chpFindKsSpec (extData.drop 2) with
              | .err e => .err e
              | .ok ox' op' =>
                let nx := match ox' with | some x => some x | none => ox
                let np := match op' with | some p => some p | none => op
                chpParseExtsGo bs fuel (p' + el) seen' f0 f1 f2 1#8 nx np
          else chpParseExtsGo bs fuel (p' + el) seen' f0 f1 f2 f3 ox op
    else .ok f0 f1 f2 f3 ox op

@[expose] public noncomputable def chpParseExtsSpec (bs : List UInt8) : ExtParseRes :=
  chpParseExtsGo bs bs.length 0 [] 0#8 0#8 0#8 0#8 none none

/-- Parsed ClientHello result matching `chp_parse_ch_core`. -/
inductive ChCoreRes
  | err (code : BitVec 32)
  | ok (cipher : BitVec 16) (sid : List UInt8) (grpBits : BitVec 8)
       (x25519? p256? : Option (List UInt8))
  deriving DecidableEq, Repr

/-- Pure specification of `chp_parse_ch_core` enforcing all RFC 8446 ClientHello checks. -/
@[expose] public noncomputable def chpParseChCoreSpec (body : List UInt8) : ChCoreRes :=
  if body.length < 42 then .err (-50#32)
  else if beU16 body 0 < 0x0300#16 then .err (-70#32)
  else
    let sidLen := (body.getD 34 0).toNat
    let pos0 := 35 + sidLen
    if sidLen > 32 || pos0 + 2 > body.length then .err (-50#32)
    else
      let sid := (body.drop 35).take sidLen
      let csLen := (beU16 body pos0).toNat
      let pos1 := pos0 + 2
      if csLen < 2 || csLen % 2 != 0 || pos1 + csLen + 1 > body.length then .err (-50#32)
      else
        let chosen := chpSelectCipher (chpScanCiphersFrom body pos1 csLen csLen 0 0#8)
        let pos2 := pos1 + csLen
        let compLen := (body.getD pos2 0).toNat
        if compLen == 0 || pos2 + 1 + compLen > body.length then .err (-50#32)
        else
          let badComp := compLen != 1 || body.getD (pos2 + 1) 0 != 0
          let pos3 := pos2 + 1 + compLen
          if pos3 == body.length then .err (-70#32)
          else if pos3 + 2 > body.length then .err (-50#32)
          else
            let extsLen := (beU16 body pos3).toNat
            let pos4 := pos3 + 2
            if pos4 + extsLen != body.length then .err (-50#32)
            else match chpParseExtsSpec ((body.drop pos4).take extsLen) with
              | .err e => .err e
              | .ok f0 f1 f2 f3 ox op =>
                if (f0 &&& 2#8) == 0#8 then .err (-70#32)
                else if badComp then .err (-47#32)
                else if chosen == 0#16 then .err (-40#32)
                else if f2 == 0#8 then .err (-109#32)
                else if (f2 &&& 2#8) == 0#8 then .err (-40#32)
                else if (f1 &&& 1#8) == 0#8 then .err (-109#32)
                else if (f1 &&& 6#8) == 0#8 then .err (-40#32)
                else if f3 == 0#8 then .err (-109#32)
                else .ok chosen sid f1 ox op

public theorem chpParseChCoreSpec_short (body : List UInt8) (h : body.length < 42) :
    chpParseChCoreSpec body = .err (-50#32) := by
  simp [chpParseChCoreSpec, h]

public theorem chpParseChCoreSpec_old_ver (body : List UInt8) (hlen : 42 ≤ body.length)
    (hver : beU16 body 0 < 0x0300#16) : chpParseChCoreSpec body = .err (-70#32) := by
  simp [chpParseChCoreSpec, Nat.not_lt.mpr hlen, hver]

public theorem chpSelectCipher_server_pref :
    chpSelectCipher 7#8 = 0x1301#16 ∧ chpSelectCipher 6#8 = 0x1302#16 ∧
    chpSelectCipher 4#8 = 0x1303#16 ∧ chpSelectCipher 0#8 = 0#16 := by decide

private theorem u8_ofNat_toBitVec (k : Nat) : (UInt8.ofNat k).toBitVec = BitVec.ofNat 8 k := rfl

public theorem bytes_cons_eq_cell_i8 (p : BitVec 64) (b : UInt8) (tl : List UInt8)
    (hlen : tl.length + 1 ≤ 2 ^ 64) :
    bytes p (b :: tl) = (cell (t := i8) p b.toBitVec ⋆ bytes (p + 1#64) tl) := by
  change Eq (([b] ++ tl).At p) = _
  rw [Mem.At_append_sep [b] tl p (by simp; omega), List.length_singleton, byte_At_eq_cell_i8]
  rfl

public theorem bytes_nil_eq_emp (p : BitVec 64) : bytes p [] = emp :=
  FC.bytes_nil p

public theorem beU16_u16BeBytes (v : BitVec 16) :
    ((UInt8.ofNat (v.toNat / 256)).toBitVec.setWidth 16 <<< 8) |||
      (UInt8.ofNat (v.toNat % 256)).toBitVec.setWidth 16 = v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [u8_ofNat_toBitVec, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
  by_cases h8 : i < 8
  · simp only [h8, decide_true, Bool.true_and, show (256 : Nat) = 2 ^ 8 from rfl,
      Nat.testBit_mod_two_pow]
    rfl
  · have hge : 8 ≤ i := Nat.le_of_not_lt h8
    simp only [decide_true, Bool.true_and, show i - 8 < 16 by omega,
      show i - 8 < 8 by omega, show ¬ i < 8 by omega, decide_false, Bool.false_and,
      Bool.or_false, show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.shiftRight_eq_div_pow,
      Nat.testBit_shiftRight, Nat.add_sub_cancel' hge]
    rfl

public theorem chpParseChCoreSpec_bad_sid (body : List UInt8) (hlen : 42 ≤ body.length)
    (hver : ¬ beU16 body 0 < 0x0300#16) (hsid : 32 < (body.getD 34 0).toNat) :
    chpParseChCoreSpec body = .err (-50#32) := by
  unfold chpParseChCoreSpec
  rw [ite_eq_right (Nat.not_lt.mpr hlen), ite_eq_right hver]
  dsimp only
  exact ite_eq_left (Bool.or_eq_true _ _ |>.mpr (Or.inl (decide_eq_true hsid)))

public theorem chpFindKsSpec_bad_p256_len (klen : BitVec 16) (hne : klen.toNat ≠ 65)
    (hpos : 0 < klen.toNat) (payload : List UInt8) (hpl : payload.length = klen.toNat) :
    chpFindKsSpec (u16BeBytes 0x0017#16 ++ u16BeBytes klen ++ payload) = .err (-47#32) := by
  let bs := u16BeBytes 0x0017#16 ++ u16BeBytes klen ++ payload
  have hlen : bs.length = 4 + klen.toNat := by simp [bs, u16BeBytes, hpl]; omega
  have h1 : beU16 bs 0 = 0x0017#16 := by simp [bs, beU16, u16BeBytes]
  have h2 : beU16 bs 2 = klen := by simpa [bs, beU16, u16BeBytes] using beU16_u16BeBytes klen
  change chpFindKsGo bs bs.length 0 [] none none = .err (-47#32)
  rw [hlen, show 4 + klen.toNat = (3 + klen.toNat) + 1 by omega]
  unfold chpFindKsGo
  simp only [hlen, h1, h2, Nat.zero_add, List.contains_nil, Bool.false_eq_true, ↓reduceIte,
    beq_self_eq_true, bne_iff_ne, ne_eq, hne, not_false_eq_true,
    show (0x0017#16 == 0x001d#16) = false by decide,
    show 0 < 4 + klen.toNat by omega, show ¬ (4 > 4 + klen.toNat) by omega,
    show (klen.toNat == 0) = false by simp [beq_eq_false_iff_ne]; omega,
    show ¬ (4 + klen.toNat > 4 + klen.toNat) by omega, Bool.or_self, decide_false,
    Bool.false_eq_true]

public theorem chpParseExtsSpec_dup_ext (et : BitVec 16)
    (hother : et ≠ 0x002b#16 ∧ et ≠ 0x000a#16 ∧ et ≠ 0x000d#16 ∧ et ≠ 0x0033#16) :
    chpParseExtsSpec (u16BeBytes et ++ [0, 0] ++ u16BeBytes et ++ [0, 0]) = .err (-47#32) := by
  let bs := u16BeBytes et ++ [0, 0] ++ u16BeBytes et ++ [0, 0]
  have hlen : bs.length = 8 := by simp [bs, u16BeBytes]
  have h0 : beU16 bs 0 = et := by simpa [bs, beU16, u16BeBytes] using beU16_u16BeBytes et
  have h2 : beU16 bs 2 = 0#16 := by simp [bs, beU16, u16BeBytes]
  have h4 : beU16 bs 4 = et := by simpa [bs, beU16, u16BeBytes] using beU16_u16BeBytes et
  have h6 : beU16 bs 6 = 0#16 := by simp [bs, beU16, u16BeBytes]
  change chpParseExtsGo bs bs.length 0 [] 0#8 0#8 0#8 0#8 none none = .err (-47#32)
  rw [hlen]; unfold chpParseExtsGo
  simp only [hlen, h0, h2, Nat.zero_add, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
    List.contains_nil, Bool.false_eq_true, ↓reduceIte, beq_false_of_ne hother.1,
    beq_false_of_ne hother.2.1, beq_false_of_ne hother.2.2.1, beq_false_of_ne hother.2.2.2,
    List.length_nil, List.nil_append, show (0 : Nat) < 8 by decide, show ¬ (4 > 8) by decide,
    show (0 : Nat) < 32 by decide]
  unfold chpParseExtsGo
  simp [hlen, h4, h6]

public theorem chpFindKsSpec_bad_x25519_len (klen : BitVec 16) (hne : klen.toNat ≠ 32)
    (hpos : 0 < klen.toNat) (payload : List UInt8) (hpl : payload.length = klen.toNat) :
    chpFindKsSpec (u16BeBytes 0x001d#16 ++ u16BeBytes klen ++ payload) = .err (-47#32) := by
  let bs := u16BeBytes 0x001d#16 ++ u16BeBytes klen ++ payload
  have hlen : bs.length = 4 + klen.toNat := by simp [bs, u16BeBytes, hpl]; omega
  have h1 : beU16 bs 0 = 0x001d#16 := by simp [bs, beU16, u16BeBytes]
  have h2 : beU16 bs 2 = klen := by simpa [bs, beU16, u16BeBytes] using beU16_u16BeBytes klen
  change chpFindKsGo bs bs.length 0 [] none none = .err (-47#32)
  rw [hlen, show 4 + klen.toNat = (3 + klen.toNat) + 1 by omega]
  unfold chpFindKsGo
  simp only [hlen, h1, h2, Nat.zero_add, List.contains_nil, Bool.false_eq_true, ↓reduceIte,
    beq_self_eq_true, bne_iff_ne, ne_eq, hne, not_false_eq_true, show 0 < 4 + klen.toNat by omega,
    show ¬ (4 > 4 + klen.toNat) by omega, show (klen.toNat == 0) = false by
      simp [beq_eq_false_iff_ne]; omega,
    show ¬ (4 + klen.toNat > 4 + klen.toNat) by omega, Bool.or_self, decide_false,
    Bool.false_eq_true]

/-- Exact wire bytes emitted by `bssl_emit_tls13_sh_rec` (5B TLS record + ServerHello / HRR). -/
@[expose] public noncomputable def emitShRecBytes (grp cipher : BitVec 16) (isHrr : Bool)
    (sid rand32 pubX25519 pubP256 : List UInt8) : List UInt8 :=
  let g : BitVec 16 := if grp == 0x0017#16 then 0x0017#16 else 0x001d#16
  let ksPubLen : Nat := if g == 0x0017#16 then 65 else 32
  let extsLen : Nat := if isHrr then 12 else 14 + ksPubLen
  let bodyLen : Nat := 40 + sid.length + extsLen
  let msgLen : Nat := 4 + bodyLen
  let recHdr : List UInt8 := [22, 3, 3] ++ u16BeBytes (BitVec.ofNat 16 msgLen)
  let shHdr : List UInt8 := [2] ++ u24BeBytes (BitVec.ofNat 64 bodyLen) ++ [3, 3] ++ rand32 ++
    [UInt8.ofNat sid.length] ++ sid ++ u16BeBytes cipher ++ [0] ++
    u16BeBytes (BitVec.ofNat 16 extsLen)
  let svExt : List UInt8 := u16BeBytes 0x002b#16 ++ u16BeBytes 2#16 ++ u16BeBytes 0x0304#16
  let ksExt : List UInt8 :=
    u16BeBytes 0x0033#16 ++
    if isHrr then u16BeBytes 2#16 ++ u16BeBytes g
    else u16BeBytes (BitVec.ofNat 16 (4 + ksPubLen)) ++ u16BeBytes g ++
      u16BeBytes (BitVec.ofNat 16 ksPubLen) ++ (if g == 0x0017#16 then pubP256 else pubX25519)
  recHdr ++ shHdr ++ svExt ++ ksExt

private theorem chp_u16_eval (b0 b1 : UInt8) :
    BitVec.setWidth 16
      ((BitVec.setWidth 32 (BitVec.setWidth 16 b0.toBitVec) <<< ((8#32).toNat % 32)) |||
       BitVec.setWidth 32 (BitVec.setWidth 16 b1.toBitVec)) =
    (b0.toBitVec.setWidth 16 <<< 8) ||| b1.toBitVec.setWidth 16 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, hi,
    decide_true, Bool.true_and, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  by_cases h8 : i < 8 <;> simp [h8, show i < 32 by omega, show i - 8 < 16 by omega,
    show i - 8 < 32 by omega]

private theorem u16_hi_byte (v : BitVec 16) :
    BitVec.setWidth 8 (((BitVec.setWidth 32 v).sshiftRight ((8#32).toNat % 32)) &&& 255#32) =
    (UInt8.ofNat (v.toNat / 256)).toBitVec := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [u8_ofNat_toBitVec, BitVec.getLsbD_setWidth, BitVec.getLsbD_and,
    BitVec.getLsbD_sshiftRight, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and,
    BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, show ¬ 32 ≤ i by omega, decide_false,
    Bool.not_false, show 8 + i < 32 by omega, show i < 32 by omega, ↓reduceIte]
  rw [show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.testBit_two_pow_sub_one,
    decide_eq_true hi, Bool.and_true, show (256 : Nat) = 2 ^ 8 from rfl,
    ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.add_comm 8 i]
  rfl

private theorem u16_lo_byte (v : BitVec 16) :
    BitVec.setWidth 8 (BitVec.setWidth 32 v &&& 255#32) =
    (UInt8.ofNat (v.toNat % 256)).toBitVec := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [u8_ofNat_toBitVec, BitVec.getLsbD_setWidth, BitVec.getLsbD_and,
    BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and, show i < 32 by omega,
    show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.testBit_two_pow_sub_one, Bool.and_true,
    show (256 : Nat) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow]
  rfl

private theorem u24_byte_hi (v : BitVec 64) :
    BitVec.setWidth 8 ((v >>> (BitVec.toNat (BitVec.signExtend 64 16#32) % 64)) &&&
      BitVec.setWidth 64 255#32) = (UInt8.ofNat ((v.toNat / 65536) % 256)).toBitVec := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ushiftRight,
    show BitVec.toNat (BitVec.signExtend 64 16#32) % 64 = 16 from by decide,
    Nat.shiftRight_eq_div_pow, show (BitVec.setWidth 64 255#32).toNat = 2 ^ 8 - 1 from by decide,
    Nat.and_two_pow_sub_one_eq_mod, UInt8.toNat_toBitVec, UInt8.toNat_ofNat',
    Nat.mod_mod]

private theorem u24_byte_mid (v : BitVec 64) :
    BitVec.setWidth 8 ((v >>> (BitVec.toNat (BitVec.signExtend 64 8#32) % 64)) &&&
      BitVec.setWidth 64 255#32) = (UInt8.ofNat ((v.toNat / 256) % 256)).toBitVec := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ushiftRight,
    show BitVec.toNat (BitVec.signExtend 64 8#32) % 64 = 8 from by decide,
    Nat.shiftRight_eq_div_pow, show (BitVec.setWidth 64 255#32).toNat = 2 ^ 8 - 1 from by decide,
    Nat.and_two_pow_sub_one_eq_mod, UInt8.toNat_toBitVec, UInt8.toNat_ofNat',
    Nat.mod_mod]

private theorem u24_byte_lo (v : BitVec 64) :
    BitVec.setWidth 8 (v &&& BitVec.setWidth 64 255#32) =
    (UInt8.ofNat (v.toNat % 256)).toBitVec := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_and,
    show (BitVec.setWidth 64 255#32).toNat = 2 ^ 8 - 1 from by decide,
    Nat.and_two_pow_sub_one_eq_mod, UInt8.toNat_toBitVec, UInt8.toNat_ofNat',
    Nat.mod_mod]

/-- Callee specification for `chp_u16(p)` / `fsm_u16(p)`. -/
@[expose] public def chpU16Spec : Spec [i64] [i16] :=
  fun (p, ()) m Q _ =>
    ∃ (b0 b1 : UInt8) (R : Mem 64 → Prop),
      (bytes p [b0, b1] ⋆ R) m ∧ Q (beU16 [b0, b1] 0, ()) m

/-- Callee specification for `chp_put_u16(p, v)` / `flt_put_u16(p, v)`. -/
@[expose] public def chpPutU16Spec : Spec [i64, i16] [] :=
  fun (p, v, ()) m Q _ =>
    ∃ (old : List UInt8) (R : Mem 64 → Prop),
      old.length = 2 ∧ (bytes p old ⋆ R) m ∧
      ∀ m', (bytes p (u16BeBytes v) ⋆ R) m' → Q () m'

/-- Callee specification for `chp_put_u24(p, v)` / `flt_put_u24(p, v)`. -/
@[expose] public def chpPutU24Spec : Spec [i64, i64] [] :=
  fun (p, v, ()) m Q _ =>
    ∃ (old : List UInt8) (R : Mem 64 → Prop),
      old.length = 3 ∧ (bytes p old ⋆ R) m ∧
      ∀ m', (bytes p (u24BeBytes v) ⋆ R) m' → Q () m'

public theorem chp_u16_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ xs m Q X, chpU16Spec xs m Q X → Func.wpRoInd ro Γ Ψ chp_u16_body xs m Q X := by
  rintro ⟨p, ⟨⟩⟩ m Q X ⟨b0, b1, R, hm, hQ⟩
  rw [bytes_cons_eq_cell_i8 p b0 [b1] (by simp),
      bytes_cons_eq_cell_i8 (p + 1#64) b1 [] (by simp), bytes_nil_eq_emp] at hm
  dsimp only [Func.wpRoInd, chp_u16_body]
  sym =>
    fsteps
    tactic =>
      have hev := chp_u16_eval b0 b1
      simpa [beU16, hev] using hQ

public theorem chp_put_u16_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ xs m Q X, chpPutU16Spec xs m Q X → Func.wpRoInd ro Γ Ψ chp_put_u16_body xs m Q X := by
  rintro ⟨p, v, ⟨⟩⟩ m Q X ⟨old, R, hold, hm, hQ⟩
  match old, hold with
  | [o0, o1], _ =>
    rw [bytes_cons_eq_cell_i8 p o0 [o1] (by simp),
        bytes_cons_eq_cell_i8 (p + 1#64) o1 [] (by simp), bytes_nil_eq_emp] at hm
    dsimp only [Func.wpRoInd, chp_put_u16_body]
    sym =>
      fsteps
      tactic =>
        rw [u16BeBytes, bytes_cons_eq_cell_i8 p _ _ (by simp),
            bytes_cons_eq_cell_i8 (p + 1#64) _ _ (by simp), bytes_nil_eq_emp,
            ← u16_hi_byte v, ← u16_lo_byte v]
        framecalc

public theorem chp_put_u24_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ xs m Q X, chpPutU24Spec xs m Q X → Func.wpRoInd ro Γ Ψ chp_put_u24_body xs m Q X := by
  rintro ⟨p, v, ⟨⟩⟩ m Q X ⟨old, R, hold, hm, hQ⟩
  match old, hold with
  | [o0, o1, o2], _ =>
    rw [bytes_cons_eq_cell_i8 p o0 [o1, o2] (by simp),
        bytes_cons_eq_cell_i8 (p + 1#64) o1 [o2] (by simp),
        bytes_cons_eq_cell_i8 (p + 1#64 + 1#64) o2 [] (by simp), bytes_nil_eq_emp] at hm
    dsimp only [Func.wpRoInd, chp_put_u24_body]
    sym =>
      fsteps
      tactic =>
        rw [u24BeBytes, bytes_cons_eq_cell_i8 p _ _ (by simp),
            bytes_cons_eq_cell_i8 (p + 1#64) _ _ (by simp),
            bytes_cons_eq_cell_i8 (p + 1#64 + 1#64) _ _ (by simp), bytes_nil_eq_emp,
            ← u24_byte_hi v, ← u24_byte_mid v, ← u24_byte_lo v]
        framecalc

/-- Callee specification for `chp_parse_ch_core`. -/
@[expose] public noncomputable def chpParseChCoreCallSpec (body : List UInt8) :
    Spec [i64, i64, i64, i64, i64, i64] [i32] :=
  fun (bodyPtr, bodyLen, outSidPtr, outSidLenPtr, outXPtr, outP256FlagsPtr, ()) m Q _ =>
    bodyLen.toNat = body.length ∧ body.length < 2 ^ 64 ∧
    ∃ (sidOld xOld p256Old : List UInt8) (sidLenOld : BitVec 64) (R : Mem 64 → Prop),
      sidOld.length = 32 ∧ xOld.length = 32 ∧ p256Old.length = 72 ∧
      (bytes bodyPtr body ⋆ bytes outSidPtr sidOld ⋆ cell64 outSidLenPtr sidLenOld ⋆
        bytes outXPtr xOld ⋆ bytes outP256FlagsPtr p256Old ⋆ R) m ∧
      match chpParseChCoreSpec body with
      | .err code =>
        ∀ (sid' p256' : List UInt8) (xArr : C0Arr (BitVec 8) 32) (sidLen' : BitVec 64),
          sid'.length = 32 → p256'.length = 72 →
          ∀ m', (bytes bodyPtr body ⋆ bytes outSidPtr sid' ⋆ cell64 outSidLenPtr sidLen' ⋆
            bytes outXPtr (c0ArrToBytes (c0ScalarToBytes 1 8) xArr) ⋆
            bytes outP256FlagsPtr p256' ⋆ R) m' →
          Q (code, ()) m'
      | .ok cipher sid grpBits ox op =>
        sid.length ≤ 32 ∧
        (∀ x, ox = some x → x.length = 32) ∧
        (∀ p, op = some p → p.length = 65) ∧
        ∀ (sid' : List UInt8) (xArr : C0Arr (BitVec 8) 32) (f0 f2 f3 fPad : UInt8)
          (pArr : C0Arr (BitVec 8) 65),
          sid'.length = 32 → sid'.take sid.length = sid →
          (∀ x, ox = some x → arrBytes xArr = x) →
          (∀ p, op = some p → arrBytes pArr = p) →
          ∀ m', (bytes bodyPtr body ⋆ bytes outSidPtr sid' ⋆
            cell64 outSidLenPtr (BitVec.ofNat 64 sid.length) ⋆
            bytes outXPtr (c0ArrToBytes (c0ScalarToBytes 1 8) xArr) ⋆
            bytes outP256FlagsPtr (c0ArrToBytes (c0ScalarToBytes 1 8) pArr) ⋆
            cell (t := i8) (outP256FlagsPtr + 65#64) f0.toBitVec ⋆
            cell (t := i8) (outP256FlagsPtr + 66#64) grpBits ⋆
            cell (t := i8) (outP256FlagsPtr + 67#64) f2.toBitVec ⋆
            cell (t := i8) (outP256FlagsPtr + 68#64) f3.toBitVec ⋆
            cell (t := i8) (outP256FlagsPtr + 69#64) (if ox.isSome then 1#8 else 0#8) ⋆
            cell (t := i8) (outP256FlagsPtr + 70#64) (if op.isSome then 1#8 else 0#8) ⋆
            cell (t := i8) (outP256FlagsPtr + 71#64) fPad.toBitVec ⋆ R) m' →
          Q (cipher.setWidth 32, ()) m'

private def chpCoreErrSpec (body : List UInt8) (code : BitVec 32) :
    Spec [i64, i64, i64, i64, i64, i64] [i32] :=
  fun (bodyPtr, bodyLen, outSidPtr, outSidLenPtr, outXPtr, outP256FlagsPtr, ()) m Q _ =>
    bodyLen.toNat = body.length ∧ body.length < 2 ^ 64 ∧
    ∃ (sidOld xOld p256Old : List UInt8) (sidLenOld : BitVec 64) (R : Mem 64 → Prop),
      sidOld.length = 32 ∧ xOld.length = 32 ∧ p256Old.length = 72 ∧
      (bytes bodyPtr body ⋆ bytes outSidPtr sidOld ⋆ cell64 outSidLenPtr sidLenOld ⋆
        bytes outXPtr xOld ⋆ bytes outP256FlagsPtr p256Old ⋆ R) m ∧
      ∀ (sid' p256' : List UInt8) (xArr : C0Arr (BitVec 8) 32) (sidLen' : BitVec 64),
        sid'.length = 32 → p256'.length = 72 →
        ∀ m', (bytes bodyPtr body ⋆ bytes outSidPtr sid' ⋆ cell64 outSidLenPtr sidLen' ⋆
          bytes outXPtr (c0ArrToBytes (c0ScalarToBytes 1 8) xArr) ⋆
          bytes outP256FlagsPtr p256' ⋆ R) m' →
        Q (code, ()) m'

private def chpCoreOkSpec (body : List UInt8) (cipher : BitVec 16) (sid : List UInt8)
    (grpBits : BitVec 8) (ox op : Option (List UInt8)) :
    Spec [i64, i64, i64, i64, i64, i64] [i32] :=
  fun (bodyPtr, bodyLen, outSidPtr, outSidLenPtr, outXPtr, outP256FlagsPtr, ()) m Q _ =>
    bodyLen.toNat = body.length ∧ body.length < 2 ^ 64 ∧
    ∃ (sidOld xOld p256Old : List UInt8) (sidLenOld : BitVec 64) (R : Mem 64 → Prop),
      sidOld.length = 32 ∧ xOld.length = 32 ∧ p256Old.length = 72 ∧
      (bytes bodyPtr body ⋆ bytes outSidPtr sidOld ⋆ cell64 outSidLenPtr sidLenOld ⋆
        bytes outXPtr xOld ⋆ bytes outP256FlagsPtr p256Old ⋆ R) m ∧
      sid.length ≤ 32 ∧ (∀ x, ox = some x → x.length = 32) ∧
      (∀ p, op = some p → p.length = 65) ∧
      ∀ (sid' : List UInt8) (xArr : C0Arr (BitVec 8) 32) (f0 f2 f3 fPad : UInt8)
        (pArr : C0Arr (BitVec 8) 65),
        sid'.length = 32 → sid'.take sid.length = sid →
        (∀ x, ox = some x → arrBytes xArr = x) → (∀ p, op = some p → arrBytes pArr = p) →
        ∀ m', (bytes bodyPtr body ⋆ bytes outSidPtr sid' ⋆
          cell64 outSidLenPtr (BitVec.ofNat 64 sid.length) ⋆
          bytes outXPtr (c0ArrToBytes (c0ScalarToBytes 1 8) xArr) ⋆
          bytes outP256FlagsPtr (c0ArrToBytes (c0ScalarToBytes 1 8) pArr) ⋆
          cell (t := i8) (outP256FlagsPtr + 65#64) f0.toBitVec ⋆
          cell (t := i8) (outP256FlagsPtr + 66#64) grpBits ⋆
          cell (t := i8) (outP256FlagsPtr + 67#64) f2.toBitVec ⋆
          cell (t := i8) (outP256FlagsPtr + 68#64) f3.toBitVec ⋆
          cell (t := i8) (outP256FlagsPtr + 69#64) (if ox.isSome then 1#8 else 0#8) ⋆
          cell (t := i8) (outP256FlagsPtr + 70#64) (if op.isSome then 1#8 else 0#8) ⋆
          cell (t := i8) (outP256FlagsPtr + 71#64) fPad.toBitVec ⋆ R) m' →
        Q (cipher.setWidth 32, ()) m'

private theorem chpCore_err_of {Γ : Env} {body : List UInt8} {code : BitVec 32}
    (hCore : ∀ xs m Q X, chpParseChCoreCallSpec body xs m Q X →
      Γ "chp_parse_ch_core" [i64, i64, i64, i64, i64, i64] [i32] xs m Q X)
    (hres : chpParseChCoreSpec body = .err code) :
    ∀ xs m Q X, chpCoreErrSpec body code xs m Q X →
      Γ "chp_parse_ch_core" [i64, i64, i64, i64, i64, i64] [i32] xs m Q X := by
  rintro ⟨a, b, c, d, e, f, ⟨⟩⟩ m' Q' X' ⟨h1, h2, s0, x0, p0, sl0, Rm, hs0, hx0, hp0, hm', hpost⟩
  exact hCore _ m' Q' X' ⟨h1, h2, s0, x0, p0, sl0, Rm, hs0, hx0, hp0, hm',
    by simpa [hres] using hpost⟩

private theorem chpCore_ok_of {Γ : Env} {body : List UInt8} {cipher : BitVec 16} {sid : List UInt8}
    {grpBits : BitVec 8} {ox op : Option (List UInt8)}
    (hCore : ∀ xs m Q X, chpParseChCoreCallSpec body xs m Q X →
      Γ "chp_parse_ch_core" [i64, i64, i64, i64, i64, i64] [i32] xs m Q X)
    (hres : chpParseChCoreSpec body = .ok cipher sid grpBits ox op) :
    ∀ xs m Q X, chpCoreOkSpec body cipher sid grpBits ox op xs m Q X →
      Γ "chp_parse_ch_core" [i64, i64, i64, i64, i64, i64] [i32] xs m Q X := by
  rintro ⟨a, b, c, d, e, f, ⟨⟩⟩ m' Q' X' ⟨h1, h2, s0, x0, p0, sl0, Rm, hs0, hx0, hp0, hm', hpost⟩
  exact hCore _ m' Q' X' ⟨h1, h2, s0, x0, p0, sl0, Rm, hs0, hx0, hp0, hm',
    by simpa [hres] using hpost⟩

private theorem region72_of_p256_flags (p : BitVec 64) (p256 : List UInt8)
    (b0 b1 b2 b3 b4 b5 b6 : BitVec 8) (hp : p256.length = 65) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (bytes p p256 ⋆ cell (t := i8) (p + 65#64) b0 ⋆ cell (t := i8) (p + 66#64) b1 ⋆
      cell (t := i8) (p + 67#64) b2 ⋆ cell (t := i8) (p + 68#64) b3 ⋆
      cell (t := i8) (p + 69#64) b4 ⋆ cell (t := i8) (p + 70#64) b5 ⋆
      cell (t := i8) (p + 71#64) b6 ⋆ R) m) : (R ⋆ region p 72) m := by
  have h0 : (region p 65 ⋆ region (p + 65#64) 1 ⋆ region (p + 66#64) 1 ⋆ region (p + 67#64) 1 ⋆
      region (p + 68#64) 1 ⋆ region (p + 69#64) 1 ⋆ region (p + 70#64) 1 ⋆
      region (p + 71#64) 1 ⋆ R) m := by framecalc
  rw [show (72 : Nat) = 65 + (1 + (1 + (1 + (1 + (1 + (1 + 1)))))) from rfl,
      region_split (by decide), region_split (by decide), region_split (by decide),
      region_split (by decide), region_split (by decide), region_split (by decide),
      region_split (by decide)]
  framecalc using h0

private theorem bv32_slt_zext16_false (c : BitVec 16) :
    BitVec.slt (c.setWidth 32) 0#32 = false := by
  have hc := c.isLt
  rw [BitVec.slt, decide_eq_false_iff_not, BitVec.toInt_eq_toNat_cond]
  simp only [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : c.toNat < 2 ^ 32),
    BitVec.toInt_zero]
  split <;> omega

private theorem bv16_trunc_zext32 (c : BitVec 16) : BitVec.setWidth 16 (c.setWidth 32) = c := by
  apply BitVec.eq_of_toNat_eq; have := c.isLt
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (by omega : c.toNat < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : c.toNat < 2 ^ 16)]

/-- `bssl_parse_tls13_ch_raw` enforces all RFC 8446 ClientHello rules via `chpParseChCoreSpec`
(`body_len < 42 → -50`, `legacy_version < 0x0300 → -70`, `sid_len > 32 → -50`, server-preference
cipher `0x1301`/`0x1302`/`0x1303`, compression `{0}`, duplicate ext `-47`, missing
`supported_versions`/`supported_groups`/`sig_algs`/`key_share`, dual X25519/P-256 key_share)
and sets `*out_ks_len` to `32` (X25519), `65` (P-256), or `0` (HRR needed). -/
public theorem bssl_parse_tls13_ch_raw_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (body : List UInt8)
    (hCore : ∀ xs m Q X, chpParseChCoreCallSpec body xs m Q X →
      Γ "chp_parse_ch_core" [i64, i64, i64, i64, i64, i64] [i32] xs m Q X)
    (bodyPtr bodyLen outSidPtr outSidLenPtr outKsPtr outKsLenPtr : BitVec 64)
    (hbl : bodyLen.toNat = body.length) (hblMax : body.length < 2 ^ 64)
    (sidOld ksOld : List UInt8) (sidLenOld ksLenOld : BitVec 64)
    (hsidOld : sidOld.length = 32) (hksOld : ksOld.length = 32)
    (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (bytes bodyPtr body ⋆ bytes outSidPtr sidOld ⋆ cell64 outSidLenPtr sidLenOld ⋆
      bytes outKsPtr ksOld ⋆ cell64 outKsLenPtr ksLenOld ⋆ R) m)
    (Q : Post [i32]) (X : XPost)
    (hQ : match chpParseChCoreSpec body with
      | .err code =>
        code.toInt < 0 ∧
        ∀ (sid' ks' : List UInt8) (sidLen' : BitVec 64) m',
          sid'.length = 32 → ks'.length = 32 →
          (bytes bodyPtr body ⋆ bytes outSidPtr sid' ⋆ cell64 outSidLenPtr sidLen' ⋆
            bytes outKsPtr ks' ⋆ cell64 outKsLenPtr 0#64 ⋆ R) m' →
          Q (code, ()) m'
      | .ok cipher sid _ ox op =>
        let expectedKsLen : BitVec 64 :=
          if ox.isSome then 32#64 else if op.isSome then 65#64 else 0#64
        sid.length ≤ 32 ∧ (∀ x, ox = some x → x.length = 32) ∧
        (∀ p, op = some p → p.length = 65) ∧
        ∀ (sid' ks' : List UInt8) m',
          sid'.length = 32 → sid'.take sid.length = sid →
          ks'.length = 32 → (∀ x, ox = some x → ks' = x) →
          (bytes bodyPtr body ⋆ bytes outSidPtr sid' ⋆
            cell64 outSidLenPtr (BitVec.ofNat 64 sid.length) ⋆
            bytes outKsPtr ks' ⋆ cell64 outKsLenPtr expectedKsLen ⋆ R) m' →
          Q (cipher.setWidth 32, ()) m') :
    Func.wpRoInd ro Γ Ψ bssl_parse_tls13_ch_raw_body
      (bodyPtr, bodyLen, outSidPtr, outSidLenPtr, outKsPtr, outKsLenPtr, ()) m Q X := by
  have h69 : BitVec.signExtend 64 ((65 : BitVec 32) + 4) = 69#64 := by decide
  have h70 : BitVec.signExtend 64 ((65 : BitVec 32) + 5) = 70#64 := by decide
  dsimp only [Func.wpRoInd, bssl_parse_tls13_ch_raw_body]
  sym =>
    fstep
    ftactic =>
      refine FC.Head.head_wpRoInd_stackalloc (by assumption)
        ⟨by decide, by decide, by decide⟩ ?_
      intro pBuf bsBuf _ hlBuf _ m1 hm1 done hd
      cases hres : chpParseChCoreSpec body with
      | err code =>
        rw [hres] at hQ; obtain ⟨hneg, hQe⟩ := hQ
        have hSlt : BitVec.slt code 0#32 = true := by rw [BitVec.slt]; exact decide_eq_true hneg
        have hCoreE := chpCore_err_of hCore hres
        sym =>
          fsteps_nogrp; fcall! hCoreE; fsteps_nogrp
          tactic =>
            refine stackalloc_exit
              (H := bytes bodyPtr body ⋆ bytes outSidPtr _ ⋆ cell64 outSidLenPtr _ ⋆
                bytes outKsPtr (c0ArrToBytes (c0ScalarToBytes 1 8) _) ⋆
                cell64 outKsLenPtr 0#64 ⋆ R) (by framecalc) fun m3 hm3 => ?_
            exact hQe _ _ _ m3 ‹_› (arrBytes_length _) hm3
      | ok cipher sid grpBits ox op =>
        rw [hres] at hQ; obtain ⟨hsidLe, hoxLen, hopLen, hQo⟩ := hQ
        have hPos := bv32_slt_zext16_false cipher
        have hCoreO := chpCore_ok_of hCore hres
        cases ox <;> cases op <;> simp only [Option.isSome, Bool.false_eq_true, ↓reduceIte] at hQo
        all_goals
          sym =>
            fsteps_nogrp; fcall! hCoreO
            ftactic =>
              rename_i sid' xArr f0 f2 f3 fPad pArr hs' hstk hxEq hpEq m2
              simp only [bv64_sext_zero_raw, BitVec.add_zero, Option.isSome,
                Bool.false_eq_true, ↓reduceIte] at *
            fsteps_nogrp
            ftactic => try simp only [h69]
            fsteps_nogrp
            ftactic => try simp only [h70]
            fsteps_nogrp
            tactic =>
              refine stackalloc_exit
                (H := bytes bodyPtr body ⋆ bytes outSidPtr sid' ⋆
                  cell64 outSidLenPtr (BitVec.ofNat 64 sid.length) ⋆
                  bytes outKsPtr (c0ArrToBytes (c0ScalarToBytes 1 8) xArr) ⋆
                  cell64 outKsLenPtr _ ⋆ R) ?_ fun m3 hm3 =>
                hQo sid' (arrBytes xArr) m3 hs' hstk (arrBytes_length _) hxEq hm3
              exact region72_of_p256_flags pBuf (c0ArrToBytes (c0ScalarToBytes 1 8) pArr)
                _ _ _ _ _ _ _ (arrBytes_length _) (by framecalc)

/-- Callee specification for `bssl_memcpy_u8` allowing `src` in either `m` or `ro.mem`. -/
@[expose] public def bsslMemcpyRoSpec (ro : RoState) : Spec [i64, i64, i64] [] :=
  fun (dst, src, n, ()) m Q _ =>
    ∃ (old srcBs : List UInt8) (R : Mem 64 → Prop),
      old.length = n.toNat ∧ srcBs.length = n.toNat ∧
      (((bytes dst old ⋆ bytes src srcBs ⋆ R) m ∧
        ∀ m', (bytes dst srcBs ⋆ bytes src srcBs ⋆ R) m' → Q () m') ∨
       ((bytes dst old ⋆ R) m ∧ m.inter ro.mem = ∅ ∧
        (∃ R_ro, (bytes src srcBs ⋆ R_ro) ro.mem) ∧
        ∀ m', (bytes dst srcBs ⋆ R) m' → Q () m'))

private def bsslCtMemeqSidSpec (hs : SSL_HANDSHAKE) (sid sid' : List UInt8) :
    Spec [i64, i64, i64] [i64] :=
  fun (a, b, n, ()) m Q _ =>
    n.toNat = sid.length ∧ sid.length ≤ 32 ∧ sid'.length = 32 ∧ sid'.take sid.length = sid ∧
    ∃ (hsPtr : BitVec 64) (R : Mem 64 → Prop),
      b = hsPtr + 2280#64 ∧ (Eq (hs.At hsPtr) ⋆ bytes a sid' ⋆ R) m ∧
      Q (if sid == (arrBytes hs.legacy_session_id).take sid.length then 1#64 else 0#64, ()) m

private theorem memeq_sid_spec (Γ : Env) (hs : SSL_HANDSHAKE) (sid sid' : List UInt8)
    (h : ∀ xs m Q X, bsslCtMemeqSpec xs m Q X → Γ "bssl_ct_memeq" [i64, i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, bsslCtMemeqSidSpec hs sid sid' xs m Q X →
      Γ "bssl_ct_memeq" [i64, i64, i64] [i64] xs m Q X := by
  rintro ⟨a, b, n, ⟨⟩⟩ m Q X ⟨hn, hle, hs', htk, hsPtr, R, rfl, hm, hQ⟩
  let refSid := (arrBytes hs.legacy_session_id).take sid.length
  have hrefLen : refSid.length = sid.length :=
    List.length_take_of_le (by rw [arrBytes_length]; omega)
  have hhsTake : (hs.toBytes.drop 2280).take sid.length = refSid := by
    have h2 : List.take sid.length (List.drop 2280 hs.toBytes) =
        List.take sid.length (List.take 32 (List.drop 2280 hs.toBytes)) := by
      rw [List.take_take, Nat.min_eq_left hle]
    rw [h2, SSL_HANDSHAKE.slice_legacy_session_id hs]; rfl
  have hf := sep_slice_focus hsPtr hs.toBytes 2752 2280 sid.length (bytes a sid' ⋆ R) m
    (SSL_HANDSHAKE.toBytes_length hs) (by omega) (by decide) (by fperm hm)
  rw [hhsTake] at hf
  have hsp : bytes a sid' = (bytes a sid ⋆
      bytes (a + BitVec.ofNat 64 sid.length) (sid'.drop sid.length)) := by
    have hsEq : sid' = sid ++ sid'.drop sid.length := by
      simpa [htk] using (List.take_append_drop sid.length sid').symm
    change Eq (sid'.At a) = _
    conv => lhs; rw [hsEq]
    rw [Mem.At_append_sep _ _ _ (by simp [List.length_drop]; omega)]
    rfl
  rw [hsp] at hf
  exact h _ m Q X ⟨sid, refSid, _, hn.symm, by rw [hn, hrefLen], by framecalc using hf, hQ⟩

private theorem bv8_and2_zext32_ne (g : BitVec 8) :
    ((BitVec.setWidth 32 g &&& 2#32) ≠ 0#32) ↔ (g &&& 2#8 ≠ 0#8) := by
  have h : (BitVec.setWidth 32 g &&& 2#32).toNat = (g &&& 2#8).toNat := by
    have := g.isLt
    simp [BitVec.toNat_and, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : g.toNat < 2 ^ 32)]
  constructor <;> intro hn h0 <;> apply hn <;> apply BitVec.eq_of_toNat_eq
  · have h1 := congrArg BitVec.toNat h0
    simp only [BitVec.toNat_ofNat, Nat.zero_mod] at h1 ⊢; omega
  · have h1 := congrArg BitVec.toNat h0
    simp only [BitVec.toNat_ofNat, Nat.zero_mod] at h1 ⊢; omega

private theorem ch_ctx_repack_hs1 (hs : SSL_HANDSHAKE) (xArr : C0Arr (BitVec 8) 32)
    (hsPtr : BitVec 64) {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (bytes (hsPtr + 2200) (c0ArrToBytes (c0ScalarToBytes 1 8) xArr) ⋆
      bytes hsPtr (List.take 2200 hs.toBytes) ⋆
      bytes (hsPtr + BitVec.ofNat 64 (2200 + 32)) (List.drop (2200 + 32) hs.toBytes) ⋆ F) m) :
    (Eq ((hs.set_peer_pubkey xArr).At hsPtr) ⋆ F) m := by
  dsimp only [SSL_HANDSHAKE.At]
  rw [← SSL_HANDSHAKE.set_peer_pubkey_toBytes,
      Mem.At_append_sep _ _ _ (by simp [SSL_HANDSHAKE.toBytes_length, c0ArrToBytes_bits_length]),
      Mem.At_append_sep _ _ _ (by simp [SSL_HANDSHAKE.toBytes_length, c0ArrToBytes_bits_length])]
  have htkL : (List.take 2200 hs.toBytes).length = 2200 := by simp [SSL_HANDSHAKE.toBytes_length]
  have hbaL : (c0ArrToBytes (c0ScalarToBytes 1 8) xArr).length = 32 := arrBytes_length xArr
  simp only [List.length_append, htkL, hbaL]; framecalc

public theorem list_splice_id (l : List UInt8) (a b : Nat) :
    l.take a ++ (l.drop a).take b ++ l.drop (a + b) = l := by
  rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]

private abbrev ChCtxErrPost (hsPtr bodyPtr outSidPtr outSidLenPtr : BitVec 64) (body : List UInt8)
    (R : Mem 64 → Prop) (Q : Post [i32]) (code : BitVec 32) : Prop :=
  code.toInt < 0 ∧
  ∀ (hs' : SSL_HANDSHAKE) (sid' : List UInt8) (sidLen' : BitVec 64) m', sid'.length = 32 →
    (Eq (hs'.At hsPtr) ⋆ bytes bodyPtr body ⋆ bytes outSidPtr sid' ⋆
      cell64 outSidLenPtr sidLen' ⋆ R) m' → Q (code, ()) m'

private abbrev ChCtxHrrPost (hsPtr bodyPtr outSidPtr outSidLenPtr : BitVec 64) (body : List UInt8)
    (hs : SSL_HANDSHAKE) (R : Mem 64 → Prop) (Q : Post [i32])
    (cipher : BitVec 16) (sid : List UInt8) (ox op : Option (List UInt8)) : Prop :=
  let sidOk : Bool :=
    (cipher == hs.cipher_id) && (sid.length == hs.legacy_session_id_len.toNat) &&
    (sid.length == 0 || (sid == (arrBytes hs.legacy_session_id).take sid.length))
  if !sidOk then
    ∀ (hs' : SSL_HANDSHAKE) (sid' : List UInt8) m', sid'.length = 32 →
      (Eq (hs'.At hsPtr) ⋆ bytes bodyPtr body ⋆ bytes outSidPtr sid' ⋆
        cell64 outSidLenPtr (BitVec.ofNat 64 sid.length) ⋆ R) m' → Q (-47#32, ()) m'
  else
    let rc : BitVec 32 :=
      if hs.selected_group == 0x0017#16 then (if op.isSome then 1#32 else 2#32)
      else (if ox.isSome then 1#32 else 2#32)
    ∀ (hs' : SSL_HANDSHAKE) (sid' : List UInt8) m',
      sid'.length = 32 → hs'.cipher_id = hs.cipher_id → hs'.selected_group = hs.selected_group →
      (Eq (hs'.At hsPtr) ⋆ bytes bodyPtr body ⋆ bytes outSidPtr sid' ⋆
        cell64 outSidLenPtr (BitVec.ofNat 64 sid.length) ⋆ R) m' → Q (rc, ()) m'

private abbrev ChCtxCh1Post (hsPtr bodyPtr outSidPtr outSidLenPtr : BitVec 64) (body : List UInt8)
    (R : Mem 64 → Prop) (Q : Post [i32])
    (cipher : BitVec 16) (sid : List UInt8) (grpBits : BitVec 8) (ox op : Option (List UInt8)) :
    Prop :=
  let selGrp : BitVec 16 := if (grpBits &&& 2#8) ≠ 0#8 then 0x001d#16 else 0x0017#16
  let hLen : BitVec 8 := if cipher == 0x1302#16 then 48#8 else 32#8
  let kLen : BitVec 8 := if cipher == 0x1301#16 then 16#8 else 32#8
  let rc : BitVec 32 :=
    if selGrp == 0x0017#16 then (if op.isSome then 1#32 else 2#32)
    else (if ox.isSome then 1#32 else 2#32)
  ∀ (hs' : SSL_HANDSHAKE) (sid' : List UInt8) m',
    sid'.length = 32 → hs'.cipher_id = cipher → hs'.hash_len = hLen → hs'.key_len = kLen →
    hs'.legacy_session_id_len = BitVec.ofNat 8 sid.length → hs'.selected_group = selGrp →
    (Eq (hs'.At hsPtr) ⋆ bytes bodyPtr body ⋆ bytes outSidPtr sid' ⋆
      cell64 outSidLenPtr (BitVec.ofNat 64 sid.length) ⋆ R) m' → Q (rc, ()) m'

set_option maxHeartbeats 600000 in
private theorem bssl_parse_tls13_ch_ctx_hrr_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (body : List UInt8)
    (hCore : ∀ xs m Q X, chpParseChCoreCallSpec body xs m Q X →
      Γ "chp_parse_ch_core" [i64, i64, i64, i64, i64, i64] [i32] xs m Q X)
    (hMemeq : ∀ xs m Q X, bsslCtMemeqSpec xs m Q X →
      Γ "bssl_ct_memeq" [i64, i64, i64] [i64] xs m Q X)
    (hMemcpy : ∀ xs m Q X, bsslMemcpySpec xs m Q X →
      Γ "bssl_memcpy_u8" [i64, i64, i64] [] xs m Q X)
    (hsPtr bodyPtr bodyLen outSidPtr outSidLenPtr : BitVec 64)
    (hbl : bodyLen.toNat = body.length) (hblMax : body.length < 2 ^ 64)
    (hs : SSL_HANDSHAKE) (hhrr : hs.hrr_received ≠ 0#8)
    (sidOld : List UInt8) (sidLenOld : BitVec 64) (hsidOld : sidOld.length = 32)
    (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (Eq (hs.At hsPtr) ⋆ bytes bodyPtr body ⋆ bytes outSidPtr sidOld ⋆
      cell64 outSidLenPtr sidLenOld ⋆ R) m) (Q : Post [i32]) (X : XPost)
    (hQ : match chpParseChCoreSpec body with
      | .err code => ChCtxErrPost hsPtr bodyPtr outSidPtr outSidLenPtr body R Q code
      | .ok cipher sid _ ox op =>
        sid.length ≤ 32 ∧ (∀ x, ox = some x → x.length = 32) ∧
        (∀ p, op = some p → p.length = 65) ∧
        ChCtxHrrPost hsPtr bodyPtr outSidPtr outSidLenPtr body hs R Q cipher sid ox op) :
    Func.wpRoInd ro Γ Ψ bssl_parse_tls13_ch_ctx_body
      (hsPtr, bodyPtr, bodyLen, outSidPtr, outSidLenPtr, ()) m Q X := by
  have hC65 := memcpy_const_spec Γ 65 hMemcpy
  have h66 : BitVec.signExtend 64 ((65 : BitVec 32) + 1) = 66#64 := by decide
  have h69 : BitVec.signExtend 64 ((65 : BitVec 32) + 4) = 69#64 := by decide
  have h70 : BitVec.signExtend 64 ((65 : BitVec 32) + 5) = 70#64 := by decide
  dsimp only [Func.wpRoInd, bssl_parse_tls13_ch_ctx_body]
  refine FC.Head.head_wpRoInd_stackalloc hm ⟨by decide, by decide, by decide⟩ ?_
  intro pBuf bsBuf _ hlBuf _ m1 hm1 done hd
  cases hres : chpParseChCoreSpec body with
  | err code =>
    rw [hres] at hQ; obtain ⟨hneg, hQe⟩ := hQ
    have hSlt : BitVec.slt code 0#32 = true := by rw [BitVec.slt]; exact decide_eq_true hneg
    have hCoreE := chpCore_err_of hCore hres
    sym =>
      fsteps_nogrp; fcall! hCoreE; fsteps_nogrp
      tactic =>
        refine stackalloc_exit
          (H := Eq ((hs.set_peer_pubkey _).At hsPtr) ⋆ bytes bodyPtr body ⋆
            bytes outSidPtr _ ⋆ cell64 outSidLenPtr _ ⋆ R) (by framecalc) fun m3 hm3 =>
          hQe _ _ _ m3 ‹_› hm3
  | ok cipher sid grpBits ox op =>
    rw [hres] at hQ; obtain ⟨hsidLe, hoxLen, hopLen, hQo⟩ := hQ
    have hPos := bv32_slt_zext16_false cipher
    have hTrunc := bv16_trunc_zext32 cipher
    have hCoreO := chpCore_ok_of hCore hres
    sym =>
      fsteps_nogrp; fcall! hCoreO
      ftactic =>
        rename_i sid' xArr f0 f2 f3 fPad pArr hs' hstk hxEq hpEq m2
        simp only [bv64_sext_zero_raw, BitVec.add_zero] at *
        obtain ⟨hs1, hhs1⟩ : ∃ hs1 : SSL_HANDSHAKE, hs1 = hs.set_peer_pubkey xArr := ⟨_, rfl⟩
        have hm1 : (Eq (hs1.At hsPtr) ⋆ bytes bodyPtr body ⋆ bytes outSidPtr sid' ⋆
            cell64 outSidLenPtr (BitVec.ofNat 64 sid.length) ⋆
            bytes pBuf (c0ArrToBytes (c0ScalarToBytes 1 8) pArr) ⋆
            cell (t := i8) (pBuf + 65#64) f0.toBitVec ⋆ cell (t := i8) (pBuf + 66#64) grpBits ⋆
            cell (t := i8) (pBuf + 67#64) f2.toBitVec ⋆ cell (t := i8) (pBuf + 68#64) f3.toBitVec ⋆
            cell (t := i8) (pBuf + 69#64) (if ox.isSome then 1#8 else 0#8) ⋆
            cell (t := i8) (pBuf + 70#64) (if op.isSome then 1#8 else 0#8) ⋆
            cell (t := i8) (pBuf + 71#64) fPad.toBitVec ⋆ R) m2 := by
          rw [hhs1]
          have hRp := ch_ctx_repack_hs1 hs xArr hsPtr (m := m2)
            (F := bytes bodyPtr body ⋆ bytes outSidPtr sid' ⋆
            cell64 outSidLenPtr (BitVec.ofNat 64 sid.length) ⋆
            bytes pBuf (c0ArrToBytes (c0ScalarToBytes 1 8) pArr) ⋆
            cell (t := i8) (pBuf + 65#64) f0.toBitVec ⋆ cell (t := i8) (pBuf + 66#64) grpBits ⋆
            cell (t := i8) (pBuf + 67#64) f2.toBitVec ⋆ cell (t := i8) (pBuf + 68#64) f3.toBitVec ⋆
            cell (t := i8) (pBuf + 69#64) (if ox.isSome then 1#8 else 0#8) ⋆
            cell (t := i8) (pBuf + 70#64) (if op.isSome then 1#8 else 0#8) ⋆
            cell (t := i8) (pBuf + 71#64) fPad.toBitVec ⋆ R) (by framecalc)
          fperm hRp
        clear hm
        have hhs1_hrr : hs1.hrr_received = hs.hrr_received := by rw [hhs1]; rfl
        have hhs1_cid : hs1.cipher_id = hs.cipher_id := by rw [hhs1]; rfl
        have hhs1_slen : hs1.legacy_session_id_len = hs.legacy_session_id_len := by rw [hhs1]; rfl
        have hhs1_sid : hs1.legacy_session_id = hs.legacy_session_id := by rw [hhs1]; rfl
        have hhs1_grp : hs1.selected_group = hs.selected_group := by rw [hhs1]; rfl
        clear hhs1
        have hhrr1 : hs1.hrr_received ≠ 0#8 := by rw [hhs1_hrr]; exact hhrr
        have hMemeqS := memeq_sid_spec Γ hs1 sid sid' hMemeq
        have exit72 : ∀ (hsF : SSL_HANDSHAKE) (rc : BitVec 32) (m3 : Mem 64),
            (Eq (hsF.At hsPtr) ⋆ bytes bodyPtr body ⋆ bytes outSidPtr sid' ⋆
              cell64 outSidLenPtr (BitVec.ofNat 64 sid.length) ⋆ R ⋆ region pBuf 72) m3 →
            (∀ m', (Eq (hsF.At hsPtr) ⋆ bytes bodyPtr body ⋆ bytes outSidPtr sid' ⋆
              cell64 outSidLenPtr (BitVec.ofNat 64 sid.length) ⋆ R) m' → Q (rc, ()) m') →
            ∃ m', (Eq m' ⋆ region pBuf 72) m3 ∧ Q (rc, ()) m' :=
          fun hsF rc m3 h3 hF => stackalloc_exit
            (H := Eq (hsF.At hsPtr) ⋆ bytes bodyPtr body ⋆ bytes outSidPtr sid' ⋆
              cell64 outSidLenPtr (BitVec.ofNat 64 sid.length) ⋆ R) h3 hF
        have mkReg72 : ∀ (F : Mem 64 → Prop) m3 (b4 b5 : BitVec 8),
            (bytes pBuf (c0ArrToBytes (c0ScalarToBytes 1 8) pArr) ⋆
              cell (t := i8) (pBuf + 65#64) f0.toBitVec ⋆ cell (t := i8) (pBuf + 66#64) grpBits ⋆
              cell (t := i8) (pBuf + 67#64) f2.toBitVec ⋆
              cell (t := i8) (pBuf + 68#64) f3.toBitVec ⋆
              cell (t := i8) (pBuf + 69#64) b4 ⋆ cell (t := i8) (pBuf + 70#64) b5 ⋆
              cell (t := i8) (pBuf + 71#64) fPad.toBitVec ⋆ F) m3 →
            (F ⋆ region pBuf 72) m3 := fun F m3 b4 b5 h3 =>
          region72_of_p256_flags pBuf (c0ArrToBytes (c0ScalarToBytes 1 8) pArr)
            f0.toBitVec grpBits f2.toBitVec f3.toBitVec b4 b5 fPad.toBitVec
            (arrBytes_length pArr) h3
        by_cases hcid : cipher = hs.cipher_id
        · have hcid1 : cipher = hs1.cipher_id := by rw [hhs1_cid]; exact hcid
          by_cases hslen : sid.length = hs.legacy_session_id_len.toNat
          · have hslen1 : sid.length = hs1.legacy_session_id_len.toNat := by
              rw [hhs1_slen]; exact hslen
            by_cases hs0 : sid.length = 0
            · have hsidOk : ((cipher == hs.cipher_id) &&
                  (sid.length == hs.legacy_session_id_len.toNat) &&
                  (sid.length == 0 ||
                    (sid == (arrBytes hs.legacy_session_id).take sid.length))) = true := by
                rw [beq_iff_eq.mpr hcid, beq_iff_eq.mpr hslen, beq_iff_eq.mpr hs0]; rfl
              simp only [hsidOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hQo
              by_cases hgrp : hs.selected_group = 0x0017#16
              · have hgrp1 : hs1.selected_group = 0x0017#16 := by rw [hhs1_grp]; exact hgrp
                simp only [hgrp, beq_self_eq_true, ↓reduceIte] at hQo
                by_cases hop : op.isSome = true
                all_goals
                  simp only [hop, ↓reduceIte] at hQo hm1
                  sym =>
                    fsteps_nogrp; ftactic => try simp only [hTrunc, h66, h69, h70]
                    fsteps_nogrp; try (fcall! hC65; fsteps_nogrp)
                    tactic =>
                      exact exit72 _ _ _ (mkReg72 _ _ _ _ (by framecalc)) fun m' hm' =>
                        hQo _ sid' m' hs'
                          (by first
                              | exact hhs1_cid
                              | (dsimp [SSL_HANDSHAKE.set_peer_ecdhe_p256]; exact hhs1_cid))
                          (by first
                              | exact hgrp1
                              | (dsimp [SSL_HANDSHAKE.set_peer_ecdhe_p256]; exact hgrp1)) hm'
              · have hgrp1 : hs1.selected_group ≠ 0x0017#16 := by rw [hhs1_grp]; exact hgrp
                simp only [beq_false_of_ne hgrp, Bool.false_eq_true, ↓reduceIte] at hQo
                by_cases hox : ox.isSome = true
                all_goals
                  simp only [hox, ↓reduceIte] at hQo hm1
                  sym =>
                    fsteps_nogrp; ftactic => try simp only [hTrunc, h66, h69, h70]
                    fsteps_nogrp
                    tactic =>
                      exact exit72 hs1 _ _ (mkReg72 _ _ _ _ (by framecalc))
                        (fun m' hm' => hQo hs1 sid' m' hs' hhs1_cid hhs1_grp hm')
            · by_cases hmeq : sid = (arrBytes hs.legacy_session_id).take sid.length
              · have hsidOk : ((cipher == hs.cipher_id) &&
                    (sid.length == hs.legacy_session_id_len.toNat) &&
                    (sid.length == 0 ||
                      (sid == (arrBytes hs.legacy_session_id).take sid.length))) = true := by
                  rw [beq_iff_eq.mpr hcid, beq_iff_eq.mpr hslen, beq_iff_eq.mpr hmeq]; simp
                simp only [hsidOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hQo
                by_cases hgrp : hs.selected_group = 0x0017#16
                · have hgrp1 : hs1.selected_group = 0x0017#16 := by rw [hhs1_grp]; exact hgrp
                  simp only [hgrp, beq_self_eq_true, ↓reduceIte] at hQo
                  by_cases hop : op.isSome = true
                  all_goals
                    simp only [hop, ↓reduceIte] at hQo hm1
                    sym =>
                      fsteps_nogrp; ftactic => try simp only [hTrunc, h66, h69, h70]
                      fsteps_nogrp; fcall! hMemeqS
                      ftactic => simp only [hhs1_sid, ← hmeq, beq_self_eq_true, ↓reduceIte]
                      fsteps_nogrp; try (fcall! hC65; fsteps_nogrp)
                      tactic =>
                        exact exit72 _ _ _ (mkReg72 _ _ _ _ (by framecalc)) fun m' hm' =>
                          hQo _ sid' m' hs'
                            (by first
                                | exact hhs1_cid
                                | (dsimp [SSL_HANDSHAKE.set_peer_ecdhe_p256]; exact hhs1_cid))
                            (by first
                                | exact hgrp1
                                | (dsimp [SSL_HANDSHAKE.set_peer_ecdhe_p256]; exact hgrp1)) hm'
                · have hgrp1 : hs1.selected_group ≠ 0x0017#16 := by rw [hhs1_grp]; exact hgrp
                  simp only [beq_false_of_ne hgrp, Bool.false_eq_true, ↓reduceIte] at hQo
                  by_cases hox : ox.isSome = true
                  all_goals
                    simp only [hox, ↓reduceIte] at hQo hm1
                    sym =>
                      fsteps_nogrp; ftactic => try simp only [hTrunc, h66, h69, h70]
                      fsteps_nogrp; fcall! hMemeqS
                      ftactic => simp only [hhs1_sid, ← hmeq, beq_self_eq_true, ↓reduceIte]
                      fsteps_nogrp
                      tactic =>
                        exact exit72 hs1 _ _ (mkReg72 _ _ _ _ (by framecalc))
                          (fun m' hm' => hQo hs1 sid' m' hs' hhs1_cid hhs1_grp hm')
              · have hsidOk : ((cipher == hs.cipher_id) &&
                    (sid.length == hs.legacy_session_id_len.toNat) &&
                    (sid.length == 0 ||
                      (sid == (arrBytes hs.legacy_session_id).take sid.length))) = false := by
                  rw [beq_false_of_ne hs0, beq_false_of_ne hmeq]; simp
                simp only [hsidOk, Bool.not_false, ↓reduceIte] at hQo
                sym =>
                  fsteps_nogrp; ftactic => try simp only [hTrunc, h66, h69, h70]
                  fsteps_nogrp; fcall! hMemeqS
                  ftactic =>
                    simp only [hhs1_sid, beq_false_of_ne hmeq, Bool.false_eq_true, ↓reduceIte]
                  fsteps_nogrp
                  tactic =>
                    exact exit72 hs1 _ _ (mkReg72 _ _ _ _ (by framecalc))
                      (fun m' hm' => hQo hs1 sid' m' hs' hm')
          · have hslen1 : sid.length ≠ hs1.legacy_session_id_len.toNat := by
              rw [hhs1_slen]; exact hslen
            have hsidOk : ((cipher == hs.cipher_id) &&
                (sid.length == hs.legacy_session_id_len.toNat) &&
                (sid.length == 0 ||
                  (sid == (arrBytes hs.legacy_session_id).take sid.length))) = false := by
              rw [beq_false_of_ne hslen]; simp
            simp only [hsidOk, Bool.not_false, ↓reduceIte] at hQo
            sym =>
              fsteps_nogrp; ftactic => try simp only [hTrunc, h66, h69, h70]
              fsteps_nogrp
              tactic =>
                exact exit72 hs1 _ _ (mkReg72 _ _ _ _ (by framecalc))
                  (fun m' hm' => hQo hs1 sid' m' hs' hm')
        · have hcid1 : cipher ≠ hs1.cipher_id := by rw [hhs1_cid]; exact hcid
          have hsidOk : ((cipher == hs.cipher_id) &&
              (sid.length == hs.legacy_session_id_len.toNat) &&
              (sid.length == 0 ||
                (sid == (arrBytes hs.legacy_session_id).take sid.length))) = false := by
            rw [beq_false_of_ne hcid]; simp
          simp only [hsidOk, Bool.not_false, ↓reduceIte] at hQo
          sym =>
            fsteps_nogrp; ftactic => try simp only [hTrunc, h66, h69, h70]
            fsteps_nogrp
            tactic =>
              exact exit72 hs1 _ _ (mkReg72 _ _ _ _ (by framecalc))
                (fun m' hm' => hQo hs1 sid' m' hs' hm')

set_option maxHeartbeats 600000 in
private theorem bssl_parse_tls13_ch_ctx_ch1_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (body : List UInt8)
    (hCore : ∀ xs m Q X, chpParseChCoreCallSpec body xs m Q X →
      Γ "chp_parse_ch_core" [i64, i64, i64, i64, i64, i64] [i32] xs m Q X)
    (hMemcpy : ∀ xs m Q X, bsslMemcpySpec xs m Q X →
      Γ "bssl_memcpy_u8" [i64, i64, i64] [] xs m Q X)
    (hsPtr bodyPtr bodyLen outSidPtr outSidLenPtr : BitVec 64)
    (hbl : bodyLen.toNat = body.length) (hblMax : body.length < 2 ^ 64)
    (hs : SSL_HANDSHAKE) (hhrr0 : hs.hrr_received = 0#8)
    (sidOld : List UInt8) (sidLenOld : BitVec 64) (hsidOld : sidOld.length = 32)
    (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (Eq (hs.At hsPtr) ⋆ bytes bodyPtr body ⋆ bytes outSidPtr sidOld ⋆
      cell64 outSidLenPtr sidLenOld ⋆ R) m) (Q : Post [i32]) (X : XPost)
    (hQ : match chpParseChCoreSpec body with
      | .err code => ChCtxErrPost hsPtr bodyPtr outSidPtr outSidLenPtr body R Q code
      | .ok cipher sid grpBits ox op =>
        sid.length ≤ 32 ∧ (∀ x, ox = some x → x.length = 32) ∧
        (∀ p, op = some p → p.length = 65) ∧
        ChCtxCh1Post hsPtr bodyPtr outSidPtr outSidLenPtr body R Q cipher sid grpBits ox op) :
    Func.wpRoInd ro Γ Ψ bssl_parse_tls13_ch_ctx_body
      (hsPtr, bodyPtr, bodyLen, outSidPtr, outSidLenPtr, ()) m Q X := by
  have hC65 := memcpy_const_spec Γ 65 hMemcpy
  have h66 : BitVec.signExtend 64 ((65 : BitVec 32) + 1) = 66#64 := by decide
  have h69 : BitVec.signExtend 64 ((65 : BitVec 32) + 4) = 69#64 := by decide
  have h70 : BitVec.signExtend 64 ((65 : BitVec 32) + 5) = 70#64 := by decide
  dsimp only [Func.wpRoInd, bssl_parse_tls13_ch_ctx_body]
  refine FC.Head.head_wpRoInd_stackalloc hm ⟨by decide, by decide, by decide⟩ ?_
  intro pBuf bsBuf _ hlBuf _ m1 hm1 done hd
  cases hres : chpParseChCoreSpec body with
  | err code =>
    rw [hres] at hQ; obtain ⟨hneg, hQe⟩ := hQ
    have hSlt : BitVec.slt code 0#32 = true := by rw [BitVec.slt]; exact decide_eq_true hneg
    have hCoreE := chpCore_err_of hCore hres
    sym =>
      fsteps_nogrp; fcall! hCoreE; fsteps_nogrp
      tactic =>
        refine stackalloc_exit
          (H := Eq ((hs.set_peer_pubkey _).At hsPtr) ⋆ bytes bodyPtr body ⋆
            bytes outSidPtr _ ⋆ cell64 outSidLenPtr _ ⋆ R) (by framecalc) fun m3 hm3 =>
          hQe _ _ _ m3 ‹_› hm3
  | ok cipher sid grpBits ox op =>
    rw [hres] at hQ; obtain ⟨hsidLe, hoxLen, hopLen, hQo⟩ := hQ
    have hPos := bv32_slt_zext16_false cipher
    have hTrunc := bv16_trunc_zext32 cipher
    have hCoreO := chpCore_ok_of hCore hres
    sym =>
      fsteps_nogrp; fcall! hCoreO
      ftactic =>
        rename_i sid' xArr f0 f2 f3 fPad pArr hs' hstk hxEq hpEq m2
        simp only [bv64_sext_zero_raw, BitVec.add_zero] at *
        obtain ⟨hs1, hhs1⟩ : ∃ hs1 : SSL_HANDSHAKE, hs1 = hs.set_peer_pubkey xArr := ⟨_, rfl⟩
        have hm1 : (Eq (hs1.At hsPtr) ⋆ bytes bodyPtr body ⋆ bytes outSidPtr sid' ⋆
            cell64 outSidLenPtr (BitVec.ofNat 64 sid.length) ⋆
            bytes pBuf (c0ArrToBytes (c0ScalarToBytes 1 8) pArr) ⋆
            cell (t := i8) (pBuf + 65#64) f0.toBitVec ⋆ cell (t := i8) (pBuf + 66#64) grpBits ⋆
            cell (t := i8) (pBuf + 67#64) f2.toBitVec ⋆ cell (t := i8) (pBuf + 68#64) f3.toBitVec ⋆
            cell (t := i8) (pBuf + 69#64) (if ox.isSome then 1#8 else 0#8) ⋆
            cell (t := i8) (pBuf + 70#64) (if op.isSome then 1#8 else 0#8) ⋆
            cell (t := i8) (pBuf + 71#64) fPad.toBitVec ⋆ R) m2 := by
          rw [hhs1]
          have hRp := ch_ctx_repack_hs1 hs xArr hsPtr (m := m2)
            (F := bytes bodyPtr body ⋆ bytes outSidPtr sid' ⋆
            cell64 outSidLenPtr (BitVec.ofNat 64 sid.length) ⋆
            bytes pBuf (c0ArrToBytes (c0ScalarToBytes 1 8) pArr) ⋆
            cell (t := i8) (pBuf + 65#64) f0.toBitVec ⋆ cell (t := i8) (pBuf + 66#64) grpBits ⋆
            cell (t := i8) (pBuf + 67#64) f2.toBitVec ⋆ cell (t := i8) (pBuf + 68#64) f3.toBitVec ⋆
            cell (t := i8) (pBuf + 69#64) (if ox.isSome then 1#8 else 0#8) ⋆
            cell (t := i8) (pBuf + 70#64) (if op.isSome then 1#8 else 0#8) ⋆
            cell (t := i8) (pBuf + 71#64) fPad.toBitVec ⋆ R) (by framecalc)
          fperm hRp
        clear hm
        have hhs1_hrr : hs1.hrr_received = 0#8 := by rw [hhs1]; exact hhrr0
        clear hhs1
        have exit72 : ∀ (hsF : SSL_HANDSHAKE) (rc : BitVec 32) (m3 : Mem 64),
            (Eq (hsF.At hsPtr) ⋆ bytes bodyPtr body ⋆ bytes outSidPtr sid' ⋆
              cell64 outSidLenPtr (BitVec.ofNat 64 sid.length) ⋆ R ⋆ region pBuf 72) m3 →
            (∀ m', (Eq (hsF.At hsPtr) ⋆ bytes bodyPtr body ⋆ bytes outSidPtr sid' ⋆
              cell64 outSidLenPtr (BitVec.ofNat 64 sid.length) ⋆ R) m' → Q (rc, ()) m') →
            ∃ m', (Eq m' ⋆ region pBuf 72) m3 ∧ Q (rc, ()) m' :=
          fun hsF rc m3 h3 hF => stackalloc_exit
            (H := Eq (hsF.At hsPtr) ⋆ bytes bodyPtr body ⋆ bytes outSidPtr sid' ⋆
              cell64 outSidLenPtr (BitVec.ofNat 64 sid.length) ⋆ R) h3 hF
        have mkReg72 : ∀ (F : Mem 64 → Prop) m3 (b4 b5 : BitVec 8),
            (bytes pBuf (c0ArrToBytes (c0ScalarToBytes 1 8) pArr) ⋆
              cell (t := i8) (pBuf + 65#64) f0.toBitVec ⋆ cell (t := i8) (pBuf + 66#64) grpBits ⋆
              cell (t := i8) (pBuf + 67#64) f2.toBitVec ⋆
              cell (t := i8) (pBuf + 68#64) f3.toBitVec ⋆
              cell (t := i8) (pBuf + 69#64) b4 ⋆ cell (t := i8) (pBuf + 70#64) b5 ⋆
              cell (t := i8) (pBuf + 71#64) fPad.toBitVec ⋆ F) m3 →
            (F ⋆ region pBuf 72) m3 := fun F m3 b4 b5 h3 =>
          region72_of_p256_flags pBuf (c0ArrToBytes (c0ScalarToBytes 1 8) pArr)
            f0.toBitVec grpBits f2.toBitVec f3.toBitVec b4 b5 fPad.toBitVec
            (arrBytes_length pArr) h3
        have hTruncSid : BitVec.setWidth 8 (BitVec.ofNat 64 sid.length) =
            BitVec.ofNat 8 sid.length := by
          apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt (by omega : sid.length < 256)]
        by_cases hgb : (grpBits &&& 2#8) ≠ 0#8
        · have hgb32 : (BitVec.setWidth 32 grpBits &&& 2#32) ≠ 0#32 :=
            (bv8_and2_zext32_ne grpBits).mpr hgb
          simp only [hgb, not_false_eq_true, ↓reduceIte,
            show (0x001d#16 == 0x0017#16) = false by decide, Bool.false_eq_true] at hQo
          by_cases hox : ox.isSome = true
          all_goals
            simp only [hox, ↓reduceIte] at hQo hm1
            sym =>
              fsteps_nogrp; ftactic => try simp only [hTrunc, h66, h69, h70]
              fsteps_nogrp
              all_goals
                tactic =>
                  apply exit72
                  · apply mkReg72; framecalc
                  · intro m' hm'
                    refine hQo _ sid' m' hs' ?_ ?_ ?_ ?_ rfl hm'
                    · exact hTrunc
                    · split <;> first | rfl | (exfalso; grind)
                    · split <;> first | rfl | (exfalso; grind)
                    · exact hTruncSid
        · have hgb32 : (BitVec.setWidth 32 grpBits &&& 2#32) = 0#32 :=
            Classical.not_not.mp fun h => hgb ((bv8_and2_zext32_ne grpBits).mp h)
          simp only [hgb, ↓reduceIte, beq_self_eq_true] at hQo
          by_cases hop : op.isSome = true
          · simp only [hop] at hQo hm1
            sym =>
              fsteps_nogrp; ftactic => try simp only [hTrunc, h66, h69, h70]
              fsteps_nogrp
              all_goals (fcall! hC65; fsteps_nogrp)
              all_goals
                tactic =>
                  apply exit72
                  · apply mkReg72; framecalc
                  · intro m' hm'
                    refine hQo _ sid' m' hs' ?_ ?_ ?_ ?_ rfl hm'
                    · exact hTrunc
                    · split <;> first | rfl | (exfalso; grind)
                    · split <;> first | rfl | (exfalso; grind)
                    · exact hTruncSid
          · simp only [hop] at hQo hm1
            sym =>
              fsteps_nogrp; ftactic => try simp only [hTrunc, h66, h69, h70]
              fsteps_nogrp
              all_goals
                tactic =>
                  apply exit72
                  · apply mkReg72; framecalc
                  · intro m' hm'
                    refine hQo _ sid' m' hs' ?_ ?_ ?_ ?_ rfl hm'
                    · exact hTrunc
                    · split <;> first | rfl | (exfalso; grind)
                    · split <;> first | rfl | (exfalso; grind)
                    · exact hTruncSid

/-- `bssl_parse_tls13_ch_ctx` enforces HRR→CH2 cipher & `legacy_session_id` lock (`-47` on
mismatch), sets `cipher_id`/`hash_len`/`key_len`/`selected_group` on CH1, copies P-256 key_share
into `hs->peer_ecdhe_p256`, and returns `1` when matching key_share is present or `2` when HRR is
required. -/
public theorem bssl_parse_tls13_ch_ctx_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (body : List UInt8)
    (hCore : ∀ xs m Q X, chpParseChCoreCallSpec body xs m Q X →
      Γ "chp_parse_ch_core" [i64, i64, i64, i64, i64, i64] [i32] xs m Q X)
    (hMemeq : ∀ xs m Q X, bsslCtMemeqSpec xs m Q X →
      Γ "bssl_ct_memeq" [i64, i64, i64] [i64] xs m Q X)
    (hMemcpy : ∀ xs m Q X, bsslMemcpySpec xs m Q X →
      Γ "bssl_memcpy_u8" [i64, i64, i64] [] xs m Q X)
    (hsPtr bodyPtr bodyLen outSidPtr outSidLenPtr : BitVec 64)
    (hbl : bodyLen.toNat = body.length) (hblMax : body.length < 2 ^ 64)
    (hs : SSL_HANDSHAKE) (sidOld : List UInt8) (sidLenOld : BitVec 64)
    (hsidOld : sidOld.length = 32)
    (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (Eq (hs.At hsPtr) ⋆ bytes bodyPtr body ⋆ bytes outSidPtr sidOld ⋆
      cell64 outSidLenPtr sidLenOld ⋆ R) m)
    (Q : Post [i32]) (X : XPost)
    (hQ : match chpParseChCoreSpec body with
      | .err code =>
        code.toInt < 0 ∧
        ∀ (hs' : SSL_HANDSHAKE) (sid' : List UInt8) (sidLen' : BitVec 64) m',
          sid'.length = 32 →
          (Eq (hs'.At hsPtr) ⋆ bytes bodyPtr body ⋆ bytes outSidPtr sid' ⋆
            cell64 outSidLenPtr sidLen' ⋆ R) m' →
          Q (code, ()) m'
      | .ok cipher sid grpBits ox op =>
        sid.length ≤ 32 ∧ (∀ x, ox = some x → x.length = 32) ∧
        (∀ p, op = some p → p.length = 65) ∧
        if hs.hrr_received ≠ 0#8 then
          let sidOk : Bool :=
            (cipher == hs.cipher_id) &&
            (sid.length == hs.legacy_session_id_len.toNat) &&
            (sid.length == 0 || (sid == (arrBytes hs.legacy_session_id).take sid.length))
          if !sidOk then
            ∀ (hs' : SSL_HANDSHAKE) (sid' : List UInt8) m',
              sid'.length = 32 →
              (Eq (hs'.At hsPtr) ⋆ bytes bodyPtr body ⋆ bytes outSidPtr sid' ⋆
                cell64 outSidLenPtr (BitVec.ofNat 64 sid.length) ⋆ R) m' →
              Q (-47#32, ()) m'
          else
            let rc : BitVec 32 :=
              if hs.selected_group == 0x0017#16 then (if op.isSome then 1#32 else 2#32)
              else (if ox.isSome then 1#32 else 2#32)
            ∀ (hs' : SSL_HANDSHAKE) (sid' : List UInt8) m',
              sid'.length = 32 → hs'.cipher_id = hs.cipher_id →
              hs'.selected_group = hs.selected_group →
              (Eq (hs'.At hsPtr) ⋆ bytes bodyPtr body ⋆ bytes outSidPtr sid' ⋆
                cell64 outSidLenPtr (BitVec.ofNat 64 sid.length) ⋆ R) m' →
              Q (rc, ()) m'
        else
          let selGrp : BitVec 16 := if (grpBits &&& 2#8) ≠ 0#8 then 0x001d#16 else 0x0017#16
          let hLen : BitVec 8 := if cipher == 0x1302#16 then 48#8 else 32#8
          let kLen : BitVec 8 := if cipher == 0x1301#16 then 16#8 else 32#8
          let rc : BitVec 32 :=
            if selGrp == 0x0017#16 then (if op.isSome then 1#32 else 2#32)
            else (if ox.isSome then 1#32 else 2#32)
          ∀ (hs' : SSL_HANDSHAKE) (sid' : List UInt8) m',
            sid'.length = 32 →
            hs'.cipher_id = cipher → hs'.hash_len = hLen → hs'.key_len = kLen →
            hs'.legacy_session_id_len = BitVec.ofNat 8 sid.length →
            hs'.selected_group = selGrp →
            (Eq (hs'.At hsPtr) ⋆ bytes bodyPtr body ⋆ bytes outSidPtr sid' ⋆
              cell64 outSidLenPtr (BitVec.ofNat 64 sid.length) ⋆ R) m' →
            Q (rc, ()) m') :
    Func.wpRoInd ro Γ Ψ bssl_parse_tls13_ch_ctx_body
      (hsPtr, bodyPtr, bodyLen, outSidPtr, outSidLenPtr, ()) m Q X := by
  by_cases hhrr : hs.hrr_received ≠ 0#8
  · exact bssl_parse_tls13_ch_ctx_hrr_wp ro Γ Ψ body hCore hMemeq hMemcpy
      hsPtr bodyPtr bodyLen outSidPtr outSidLenPtr hbl hblMax hs hhrr
      sidOld sidLenOld hsidOld R m hm Q X
      (by cases h : chpParseChCoreSpec body <;> rw [h] at hQ
          · exact hQ
          · obtain ⟨a, b, c, d⟩ := hQ; rw [ite_eq_left hhrr] at d; exact ⟨a, b, c, d⟩)
  · exact bssl_parse_tls13_ch_ctx_ch1_wp ro Γ Ψ body hCore hMemcpy
      hsPtr bodyPtr bodyLen outSidPtr outSidLenPtr hbl hblMax hs (Classical.not_not.mp hhrr)
      sidOld sidLenOld hsidOld R m hm Q X
      (by cases h : chpParseChCoreSpec body <;> rw [h] at hQ
          · exact hQ
          · obtain ⟨a, b, c, d⟩ := hQ; rw [ite_eq_right hhrr] at d; exact ⟨a, b, c, d⟩)

#assert_std3 c0ScalarToBytes_u8
#assert_std3 arrBytes_length
#assert_std3 arrBytes_zeroArr
#assert_std3 replicate32_to_c0Arr
#assert_std3 replicate48_to_c0Arr
#assert_std3 bv64_sext_zero_raw
#assert_std3 arrBytes_bytesToArr
#assert_std3 hsZero_toBytes
#assert_std3 bssl_tls13_server_protocol_method_wp
#assert_std3 bssl_tls13_server_protocol_method_ct
#assert_std3 bssl_srv_rodata_addrs_exist
#assert_std3 bssl_srv_method_relro_loads
#assert_std3 memzero_const_spec
#assert_std3 bssl_tls13_server_init_null_wp
#assert_std3 stackalloc_exit
#assert_std3 bssl_tls13_server_init_wp
#assert_std3 u16BeBytes_length
#assert_std3 u24BeBytes_length
#assert_std3 chpParseChCoreSpec_short
#assert_std3 chpParseChCoreSpec_old_ver
#assert_std3 chpSelectCipher_server_pref
#assert_std3 bytes_cons_eq_cell_i8
#assert_std3 bytes_nil_eq_emp
#assert_std3 beU16_u16BeBytes
#assert_std3 chpParseChCoreSpec_bad_sid
#assert_std3 chpFindKsSpec_bad_p256_len
#assert_std3 chpParseExtsSpec_dup_ext
#assert_std3 chpFindKsSpec_bad_x25519_len
#assert_std3 chp_u16_wp
#assert_std3 chp_put_u16_wp
#assert_std3 chp_put_u24_wp
#assert_std3 bssl_parse_tls13_ch_raw_wp
#assert_std3 list_splice_id
#assert_std3 bssl_parse_tls13_ch_ctx_wp

end

end LeanQbe.T.Examples.BoringSsl.Proofs.ServerHandshake
