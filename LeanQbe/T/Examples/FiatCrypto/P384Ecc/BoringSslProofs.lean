module

public import LeanQbe.T.Examples.FiatCrypto.P384Ecc.BoringSslProgram
public import LeanQbe.T.Examples.FiatCrypto.P384Ecc.Proofs
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.C0StepperLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Arith
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Native.Std3Guard

/-!
# BoringSSL-Fidelity NIST P-384 ECC Functional WP Proofs (`P384Ecc.BoringSslProofs`)

End-to-end `<= std3` (`0` `sorry`) functional WP correctness for all 10 hardened BoringSSL-fidelity
NIST P-384 functions extending `p384EccMod` into the 23-function module `p384BsslMod`:
1. `p384_point_on_curve`: branchless Montgomery-domain Weierstrass curve membership check.
2. `p384_scalar_valid`: branchless `1 ≤ d < n384` scalar validation.
3. `p384_be48_swap`: branchless 6×`bswap64` 48-byte endianness swap (disjoint & in-place).
4. `p384_memzero`: byte-loop buffer zeroizer.
5. `p384_scalarmult_checked`: constant-time scalar mult with output `Z ≠ 0` check & masking.
6. `p384_scalarmult_bytes_checked`: hardened 6-arg LE byte-buffer wrapper + workspace wiping.
7. `p384_ecdh_sec1_ws` & `p384_ecdh_sec1`: SEC1 uncompressed ECDH (`Expr.stackalloc 1344 16`).
8. `p384_keygen_sec1_ws` & `p384_keygen_sec1`: SEC1 uncompressed keygen (`Expr.stackalloc 1344 16`).
9. Closed `p384BsslMod_ok : ModuleOk p384BsslEnv p384BsslMod` covering all 23 functions.
-/

set_option autoImplicit false
set_option exponentiation.threshold 512
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.FiatCrypto.P384Ecc

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.ProofUtil LeanQbe.T.Native
open LeanQbe.T.Examples.Bignum
open LeanQbe.T.Examples.FiatCrypto.Kit
open LeanQbe.T.Examples.FiatCrypto.Sat
open LeanQbe.T.Examples.FiatCrypto.P384Curve448
open scoped LeanQbe.T.FC

/-! ## 1. Hardened Procedure Specifications & 23-Function Environment (`p384BsslEnv`) -/

/-- Functional WP specification for `p384_point_on_curve(ppt, ws) -> rc`. -/
@[expose] public def p384PointOnCurveSpec : Spec [i64, i64] [i64] :=
  fun (ppt, ws, ()) m Q _ =>
    ∃ (x y : Nat) (R : Mem 64 → Prop),
      (affMem ppt x y ⋆ wsMem 6 ws ⋆ R) m ∧
      ∀ m', (affMem ppt x y ⋆ wsMem 6 ws ⋆ R) m' →
        Q (if p384OnCurveB x y then 1#64 else 0#64, ()) m'

/-- Functional WP specification for `p384_scalar_valid(pscalar) -> rc`. -/
@[expose] public def p384ScalarValidSpec : Spec [i64] [i64] :=
  fun (pscalar, ()) m Q _ =>
    ∃ (ds : List (BitVec 64)) (R : Mem 64 → Prop),
      ds.length = 6 ∧ (array64 pscalar ds ⋆ R) m ∧
      Q (if p384ScalarValid (limbsVal ds) then 1#64 else 0#64, ()) m

/-- Two-layout (`disjoint ∨ dst = src`) WP specification for `p384_be48_swap(dst, src)`. -/
@[expose] public def p384Be48SwapSpec : Spec [i64, i64] [] :=
  fun (dst, src, ()) m Q _ =>
    (∃ (oldDst srcBs : List UInt8) (R : Mem 64 → Prop),
      oldDst.length = 48 ∧ srcBs.length = 48 ∧
      (Eq (oldDst.At dst) ⋆ Eq (srcBs.At src) ⋆ R) m ∧
      ∀ m', (Eq (srcBs.reverse.At dst) ⋆ Eq (srcBs.At src) ⋆ R) m' → Q () m') ∨
    (dst = src ∧ ∃ (srcBs : List UInt8) (R : Mem 64 → Prop),
      srcBs.length = 48 ∧ (Eq (srcBs.At dst) ⋆ R) m ∧
      ∀ m', (Eq (srcBs.reverse.At dst) ⋆ R) m' → Q () m')

/-- Functional WP specification for `p384_memzero(buf, len)`. -/
@[expose] public def p384MemzeroSpec : Spec [i64, i64] [] :=
  fun (buf, len, ()) m Q _ =>
    ∃ (oldBs : List UInt8) (R : Mem 64 → Prop),
      oldBs.length < 2 ^ 64 ∧ len = BitVec.ofNat 64 oldBs.length ∧
      (Eq (oldBs.At buf) ⋆ R) m ∧
      ∀ m', (Eq ((List.replicate oldBs.length 0).At buf) ⋆ R) m' → Q () m'

/-- Functional WP specification for `p384_scalarmult_checked(out, pscalar, ppt, ws) -> rc`. -/
@[expose] public def p384ScalarmultCheckedSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (out, pscalar, ppt, ws, ()) m Q _ =>
    ∃ (ks : List (BitVec 64)) (x y : Nat) (R : Mem 64 → Prop),
      ks.length = 6 ∧
      (affAny out ⋆ array64 pscalar ks ⋆ affMem ppt x y ⋆ wsMem 22 ws ⋆ R) m ∧
      ∀ m',
        let k := limbsVal ks
        let Qj := jacScalarMul k (JacPt.ofAff (.pt x y))
        let (ox, oy) := p384ScalarMul k x y
        let rx := if Qj.Z ≠ 0 then ox else 0
        let ry := if Qj.Z ≠ 0 then oy else 0
        let rc := if Qj.Z ≠ 0 then 1#64 else 0#64
        (affMem out rx ry ⋆ array64 pscalar ks ⋆ affMem ppt x y ⋆ wsMem 22 ws ⋆ R) m' →
        Q (rc, ()) m'

/-- Functional WP specification for hardened 6-arg `p384_scalarmult_bytes_checked`. -/
@[expose] public def p384ScalarmultBytesCheckedSpec :
    Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (pscalar, slen, ppt, plen, pout, olen, ()) m Q _ =>
    ∃ (sBs ptBs out0 : List UInt8) (R : Mem 64 → Prop),
      sBs.length ≤ maxNativeArenaBytes ∧ ptBs.length ≤ maxNativeArenaBytes ∧
      out0.length ≤ maxNativeArenaBytes ∧
      (Eq (sBs.At pscalar) ⋆ Eq (ptBs.At ppt) ⋆ Eq (out0.At pout) ⋆ R) m ∧
      slen = BitVec.ofNat 64 sBs.length ∧ plen = BitVec.ofNat 64 ptBs.length ∧
      olen = BitVec.ofNat 64 out0.length ∧
      ∀ (rc : BitVec 64) (outBs : List UInt8) (m' : Mem 64),
        outBs.length = out0.length → (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 ↔
          out0.length = 1152 ∧ p384ScalarMulBytesChecked sBs ptBs = some (outBs.take 96)) →
        (rc = 0#64 → out0.length = 1152 →
          p384ScalarMulBytesChecked sBs ptBs = none ∧ outBs.take 96 = List.replicate 96 0) →
        (rc = 0#64 → out0.length ≠ 1152 → outBs = out0) →
        (out0.length = 1152 → sBs.length = 48 → ptBs.length = 96 →
          littleEndian (ptBs.take 48) < p384 → littleEndian (ptBs.drop 48) < p384 →
          outBs.drop 96 = List.replicate 1056 0) →
        (Eq (outBs.At pout) ⋆ Eq (sBs.At pscalar) ⋆ Eq (ptBs.At ppt) ⋆ R) m' →
        Q (rc, ()) m'

/-- Functional WP specification for SEC1 ECDH worker `p384_ecdh_sec1_ws`. -/
@[expose] public def p384EcdhSec1WsSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (pout, pscalar, ppeer, ws, ()) m Q _ =>
    ∃ (out0 sBs peerBs ws0 : List UInt8) (R : Mem 64 → Prop),
      out0.length = 48 ∧ sBs.length = 48 ∧ peerBs.length = 97 ∧ ws0.length = 1344 ∧
      (Eq (out0.At pout) ⋆ Eq (sBs.At pscalar) ⋆ Eq (peerBs.At ppeer) ⋆
        Eq (ws0.At ws) ⋆ R) m ∧
      ∀ (rc : BitVec 64) (outBs ws1 : List UInt8) (m' : Mem 64),
        outBs.length = 48 → ws1.length = 1344 → (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 ↔ p384EcdhSec1Spec sBs peerBs = some outBs) →
        (rc = 0#64 → p384EcdhSec1Spec sBs peerBs = none ∧ outBs = List.replicate 48 0) →
        (Eq (outBs.At pout) ⋆ Eq (sBs.At pscalar) ⋆ Eq (peerBs.At ppeer) ⋆
          Eq (ws1.At ws) ⋆ R) m' →
        Q (rc, ()) m'

/-- Functional WP specification for exported 6-arg `p384_ecdh_sec1`. -/
@[expose] public def p384EcdhSec1Spec_wp : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (pscalar, slen, ppeer, plen, pout, olen, ()) m Q _ =>
    ∃ (sBs peerBs out0 : List UInt8) (R : Mem 64 → Prop),
      sBs.length ≤ maxNativeArenaBytes ∧ peerBs.length ≤ maxNativeArenaBytes ∧
      out0.length ≤ maxNativeArenaBytes ∧
      (Eq (sBs.At pscalar) ⋆ Eq (peerBs.At ppeer) ⋆ Eq (out0.At pout) ⋆ R) m ∧
      slen = BitVec.ofNat 64 sBs.length ∧ plen = BitVec.ofNat 64 peerBs.length ∧
      olen = BitVec.ofNat 64 out0.length ∧
      ∀ (rc : BitVec 64) (outBs : List UInt8) (m' : Mem 64),
        outBs.length = out0.length → (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 ↔ out0.length = 48 ∧ p384EcdhSec1Spec sBs peerBs = some outBs) →
        (rc = 0#64 → out0.length = 48 →
          p384EcdhSec1Spec sBs peerBs = none ∧ outBs = List.replicate 48 0) →
        (rc = 0#64 → out0.length ≠ 48 → outBs = out0) →
        (Eq (outBs.At pout) ⋆ Eq (sBs.At pscalar) ⋆ Eq (peerBs.At ppeer) ⋆ R) m' →
        Q (rc, ()) m'

/-- Functional WP specification for SEC1 keygen worker `p384_keygen_sec1_ws`. -/
@[expose] public def p384KeygenSec1WsSpec : Spec [i64, i64, i64] [i64] :=
  fun (pout, pscalar, ws, ()) m Q _ =>
    ∃ (out0 sBs ws0 : List UInt8) (R : Mem 64 → Prop),
      out0.length = 97 ∧ sBs.length = 48 ∧ ws0.length = 1344 ∧
      (Eq (out0.At pout) ⋆ Eq (sBs.At pscalar) ⋆ Eq (ws0.At ws) ⋆ R) m ∧
      ∀ (rc : BitVec 64) (outBs ws1 : List UInt8) (m' : Mem 64),
        outBs.length = 97 → ws1.length = 1344 → (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 ↔ p384KeygenSec1Spec sBs = some outBs) →
        (rc = 0#64 → p384KeygenSec1Spec sBs = none ∧ outBs = List.replicate 97 0) →
        (Eq (outBs.At pout) ⋆ Eq (sBs.At pscalar) ⋆ Eq (ws1.At ws) ⋆ R) m' →
        Q (rc, ()) m'

/-- Functional WP specification for exported 4-arg `p384_keygen_sec1`. -/
@[expose] public def p384KeygenSec1Spec_wp : Spec [i64, i64, i64, i64] [i64] :=
  fun (pscalar, slen, pout, olen, ()) m Q _ =>
    ∃ (sBs out0 : List UInt8) (R : Mem 64 → Prop),
      sBs.length ≤ maxNativeArenaBytes ∧ out0.length ≤ maxNativeArenaBytes ∧
      (Eq (sBs.At pscalar) ⋆ Eq (out0.At pout) ⋆ R) m ∧
      slen = BitVec.ofNat 64 sBs.length ∧ olen = BitVec.ofNat 64 out0.length ∧
      ∀ (rc : BitVec 64) (outBs : List UInt8) (m' : Mem 64),
        outBs.length = out0.length → (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 ↔ out0.length = 97 ∧ p384KeygenSec1Spec sBs = some outBs) →
        (rc = 0#64 → out0.length = 97 →
          p384KeygenSec1Spec sBs = none ∧ outBs = List.replicate 97 0) →
        (rc = 0#64 → out0.length ≠ 97 → outBs = out0) →
        (Eq (outBs.At pout) ⋆ Eq (sBs.At pscalar) ⋆ R) m' →
        Q (rc, ()) m'

/-- Complete 23-function contract environment for `p384BsslMod` extending `p384EccEnv`. -/
@[expose] public def p384BsslEnv : Env
  | "p384_point_on_curve", [.bits 64, .bits 64], [.bits 64] => p384PointOnCurveSpec
  | "p384_scalar_valid", [.bits 64], [.bits 64] => p384ScalarValidSpec
  | "p384_be48_swap", [.bits 64, .bits 64], [] => p384Be48SwapSpec
  | "p384_memzero", [.bits 64, .bits 64], [] => p384MemzeroSpec
  | "p384_scalarmult_checked", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      p384ScalarmultCheckedSpec
  | "p384_scalarmult_bytes_checked",
      [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      p384ScalarmultBytesCheckedSpec
  | "p384_ecdh_sec1_ws", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      p384EcdhSec1WsSpec
  | "p384_ecdh_sec1",
      [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      p384EcdhSec1Spec_wp
  | "p384_keygen_sec1_ws", [.bits 64, .bits 64, .bits 64], [.bits 64] =>
      p384KeygenSec1WsSpec
  | "p384_keygen_sec1", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      p384KeygenSec1Spec_wp
  | f, as, rs => p384EccEnv f as rs

/-! ## 2. `MemSplit`, FrameCalc Rules, Byte/Limb Bridges, & Stepping Helpers -/

private theorem feMem_to_feAny' {p : BitVec 64} {v : Nat} (m : Mem 64) (h : feMem p v m) :
    feAny p m := feMem_to_feAny h
private theorem jacMem_to_jacAny' {p : BitVec 64} {P : JacPt} (m : Mem 64) (h : jacMem p P m) :
    jacAny p m := jacMem_to_jacAny h

private theorem feAny_to_1 {p : BitVec 64} {v : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (feMem p v ⋆ R) m) : (feAny p ⋆ R) m := sep_mono_left feMem_to_feAny' h

private class MemSplit (P H : Mem 64 → Prop) (R : outParam (Mem 64 → Prop)) : Prop where
  fwd : ∀ m, H m → (P ⋆ R) m
  bwd : ∀ m, (P ⋆ R) m → H m

private instance (priority := high) instMemSplitHead (P R : Mem 64 → Prop) :
    MemSplit P (P ⋆ R) R where
  fwd _ h := h
  bwd _ h := h

private instance (priority := high) instMemSplitTail (P A : Mem 64 → Prop) :
    MemSplit P (A ⋆ P) A where
  fwd _ h := fperm% h
  bwd _ h := fperm% h

private instance (priority := low) instMemSplitSelf (P : Mem 64 → Prop) :
    MemSplit P P emp where
  fwd _ h := by rw [sep_emp]; exact h
  bwd _ h := by rw [sep_emp] at h; exact h

private instance (priority := mid) instMemSplitRight (P A B R : Mem 64 → Prop)
    [h : MemSplit P B R] : MemSplit P (A ⋆ B) (A ⋆ R) where
  fwd _ hm := by have h1 := sep_mono_r h.fwd hm; exact fperm% h1
  bwd _ hm := sep_mono_r h.bwd (fperm% hm)

private instance (priority := low) instMemSplitLeft (P A B R : Mem 64 → Prop)
    [h : MemSplit P A R] : MemSplit P (A ⋆ B) (R ⋆ B) where
  fwd _ hm := by have h1 := sep_mono h.fwd hm; exact fperm% h1
  bwd _ hm := sep_mono h.bwd (fperm% hm)

private theorem split1_fwd {A H R : Mem 64 → Prop} [s : MemSplit A H R] {m : Mem 64}
    (hm : H m) : (A ⋆ R) m := s.fwd m hm

private theorem split2_fwd {A B H R₁ R₂ : Mem 64 → Prop}
    [s1 : MemSplit A H R₁] [s2 : MemSplit B R₁ R₂] {m : Mem 64}
    (hm : H m) : (A ⋆ B ⋆ R₂) m := by
  rw [sep_assoc]; exact sep_mono_r s2.fwd (s1.fwd m hm)

private theorem split3_fwd {A B C H R₁ R₂ R₃ : Mem 64 → Prop}
    [s1 : MemSplit A H R₁] [s2 : MemSplit B R₁ R₂] [s3 : MemSplit C R₂ R₃] {m : Mem 64}
    (hm : H m) : (A ⋆ B ⋆ C ⋆ R₃) m := by
  rw [sep_assoc, sep_assoc]
  exact sep_mono_r (fun m' h' => sep_mono_r s3.fwd (s2.fwd m' h')) (s1.fwd m hm)

private theorem bssl_wsMem_22_split6 (ws : BitVec 64) :
    wsMem 22 ws = (wsMem 6 ws ⋆ wsMem 16 (ws + 288#64)) :=
  wsMem_add 6 16 ws

private theorem bssl_wsMem_22_split2 (ws : BitVec 64) :
    wsMem 22 ws = (feAny ws ⋆ feAny (ws + 48#64) ⋆ wsMem 20 (ws + 96#64)) := by
  rw [wsMem_add 2 20 ws, show BitVec.ofNat 64 (48 * 2) = 96#64 from rfl]
  simp only [wsMem, sep_emp, sep_assoc]

private theorem bssl_wsMem_24_split22 (p : BitVec 64) :
    wsMem 24 p = (affAny p ⋆ wsMem 22 (p + 96#64)) := by
  rw [wsMem_add 2 22 p, show BitVec.ofNat 64 (48 * 2) = 96#64 from rfl]
  simp only [wsMem, affAny, sep_emp, sep_assoc]

private theorem bssl_wsMem_28_eq (ws : BitVec 64) :
    wsMem 28 ws =
      (wsMem 22 ws ⋆ feAny (ws + 1056#64) ⋆ feAny (ws + 1104#64) ⋆
       feAny (ws + 1152#64) ⋆ feAny (ws + 1200#64) ⋆ feAny (ws + 1248#64) ⋆
       feAny (ws + 1296#64)) := by
  rw [wsMem_add 22 6 ws, show BitVec.ofNat 64 (48 * 22) = 1056#64 from rfl,
    wsMem_6_eq (ws + 1056#64)]
  simp only [BitVec.add_assoc, sep_assoc,
    show (1056#64 : BitVec 64) + 48#64 = 1104#64 from rfl,
    show (1056#64 : BitVec 64) + 96#64 = 1152#64 from rfl,
    show (1056#64 : BitVec 64) + 144#64 = 1200#64 from rfl,
    show (1056#64 : BitVec 64) + 192#64 = 1248#64 from rfl,
    show (1056#64 : BitVec 64) + 240#64 = 1296#64 from rfl]

private theorem bssl_affMem_back_96 {p : BitVec 64} {ptBs : List UInt8} (hp96 : ptBs.length = 96)
    {m0 : Mem 64}
    (haff : affMem p (littleEndian (ptBs.take 48)) (littleEndian (ptBs.drop 48)) m0) :
    Eq (ptBs.At p) m0 := by
  have hdec := affMem_to_eq_At haff
  have hrt1 : decodeBytesAux (littleEndian (ptBs.take 48)) 48 = ptBs.take 48 := by
    have h := (decodeBytesAux_eq_iff (littleEndian (ptBs.take 48)) (ptBs.take 48)).mpr
      (Nat.mod_eq_of_lt (littleEndian_lt _))
    rwa [List.length_take_of_le (hp96.symm ▸ by decide)] at h
  have hrt2 : decodeBytesAux (littleEndian (ptBs.drop 48)) 48 = ptBs.drop 48 := by
    have h := (decodeBytesAux_eq_iff (littleEndian (ptBs.drop 48)) (ptBs.drop 48)).mpr
      (Nat.mod_eq_of_lt (littleEndian_lt _))
    rwa [List.length_drop, hp96] at h
  rwa [hrt1, hrt2, List.take_append_drop] at hdec

private theorem bssl_decodeBytesAux_zero_48 :
    decodeBytesAux 0 48 = List.replicate 48 0 := by decide

private theorem bssl_replicate_add {α : Type} (a b : Nat) (x : α) :
    List.replicate a x ++ List.replicate b x = List.replicate (a + b) x := by
  induction a with
  | zero => simp
  | succ a ih => simp [List.replicate_succ, Nat.succ_add, ih]

private theorem bssl_replicate_append_one {α : Type} (n : Nat) (x : α) :
    List.replicate n x ++ [x] = List.replicate (n + 1) x := by
  simpa using bssl_replicate_add n 1 x

private theorem bssl_eq_At_97_split {p : BitVec 64} {bs : List UInt8} (hlen : bs.length = 97) :
    Eq (bs.At p) =
      (Eq ([bs[0]'(hlen.symm ▸ by decide)].At p) ⋆
       Eq (((bs.drop 1).take 48).At (p + 1#64)) ⋆
       Eq ((bs.drop 49).At (p + 49#64))) := by
  have h1 : ((bs.drop 1).take 48).length = 48 := by
    rw [List.length_take, List.length_drop, hlen]; decide
  have h2 : (bs.drop 49).length = 48 := by rw [List.length_drop, hlen]
  have hdecomp : bs = [bs[0]'(hlen.symm ▸ by decide)] ++ (((bs.drop 1).take 48) ++ bs.drop 49) := by
    have ht1 : bs.take 1 = [bs[0]'(hlen.symm ▸ by decide)] := by
      rcases bs with _ | ⟨b0, rest⟩
      · simp at hlen
      · rfl
    have hd49 : (bs.drop 1).drop 48 = bs.drop 49 := by rw [List.drop_drop]
    conv => lhs; rw [← List.take_append_drop 1 bs, ht1, ← List.take_append_drop 48 (bs.drop 1),
      hd49]
  conv => lhs; rw [hdecomp]
  rw [Mem.At_append_sep _ _ p (by rw [List.length_singleton, List.length_append, h1, h2]; decide),
    List.length_singleton,
    Mem.At_append_sep _ _ (p + BitVec.ofNat 64 1) (by rw [h1, h2]; decide), h1,
    BitVec.add_assoc, show (BitVec.ofNat 64 1 : BitVec 64) = 1#64 from rfl,
    show (1#64 : BitVec 64) + BitVec.ofNat 64 48 = 49#64 from rfl, sep_assoc]

private theorem bssl_eq_At_97_join {p : BitVec 64} (b0 : UInt8) {xs ys : List UInt8}
    (hx : xs.length = 48) (hy : ys.length = 48) :
    (Eq ([b0].At p) ⋆ Eq (xs.At (p + 1#64)) ⋆ Eq (ys.At (p + 49#64))) =
      Eq ((b0 :: xs ++ ys).At p) := by
  have hlen : (b0 :: xs ++ ys).length = 97 := by simp [hx, hy]
  rw [bssl_eq_At_97_split (p := p) hlen]
  have h0 : (b0 :: xs ++ ys)[0]'(hlen.symm ▸ by decide) = b0 := by simp
  have hdrop1 : ((b0 :: xs ++ ys).drop 1).take 48 = xs := by
    rw [List.cons_append, List.drop_succ_cons, List.drop_zero,
      List.take_append_of_le_length (Nat.le_of_eq hx.symm),
      List.take_of_length_le (Nat.le_of_eq hx)]
  have hdrop49 : (b0 :: xs ++ ys).drop 49 = ys := by
    rw [List.cons_append, List.drop_succ_cons, List.drop_append_of_le_length (Nat.le_of_eq hx.symm),
      List.drop_of_length_le (Nat.le_of_eq hx), List.nil_append]
  rw [h0, hdrop1, hdrop49]

private theorem bssl_u8_bv8_eq_4_iff (b : UInt8) :
    BitVec.ofNat 8 b.toNat = 4#8 ↔ b = (0x04 : UInt8) := by
  constructor
  · intro h
    have ht := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt b.toNat_lt] at ht
    exact UInt8.toBitVec_inj.mp (BitVec.eq_of_toNat_eq ht)
  · rintro rfl; rfl

private theorem bssl_sep_bytes_lift {p : BitVec 64} {bs : List UInt8}
    {P : Mem 64 → Prop} {m m_all : Mem 64}
    (hP : P m) (hm_all : (Eq m ⋆ bytes p bs) m_all) : (P ⋆ Eq (bs.At p)) m_all :=
  sep_mono (fun _ heq => heq ▸ hP) hm_all

private theorem bssl_bytes_reclaim_region {p : BitVec 64} {n : Nat} {bs : List UInt8}
    {P : Mem 64 → Prop} {m_out : Mem 64}
    (hbs : bs.length = n) (hm : (Eq (bs.At p) ⋆ P) m_out) :
    ∃ m', (Eq m' ⋆ region p n) m_out ∧ P m' := by
  have hm' : (P ⋆ Eq (bs.At p)) m_out := fperm% hm
  obtain ⟨m1, m2, hu, hd, hP, hB⟩ := sep_iff.mp hm'
  exact ⟨m1, sep_iff.mpr ⟨m1, m2, hu, hd, rfl, ⟨bs, hbs, hB.symm⟩⟩, hP⟩

private theorem bssl_store_zero_byte_At {buf : BitVec 64} {oldBs : List UInt8} {i : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hi : i < oldBs.length) (hlt : oldBs.length ≤ 2 ^ 64)
    (hm : (Eq ((List.replicate i 0 ++ oldBs.drop i).At buf) ⋆ R) m) :
    storeOk m i8 (buf + BitVec.ofNat 64 i) ∧
      (Eq ((List.replicate (i + 1) 0 ++ oldBs.drop (i + 1)).At buf) ⋆ R)
        (storeMem m i8 (buf + BitVec.ofNat 64 i) 0#8) := by
  have hdrop : oldBs.drop i = oldBs[i] :: oldBs.drop (i + 1) := List.drop_eq_getElem_cons hi
  have hpreLen : (List.replicate i (0 : UInt8)).length = i := List.length_replicate
  have hrestLen : (oldBs.drop (i + 1)).length = oldBs.length - (i + 1) := List.length_drop
  have hsum1 : 1 + (oldBs.length - (i + 1)) = oldBs.length - i := by
    rw [Nat.add_comm, ← Nat.sub_add_comm (Nat.succ_le_of_lt hi), Nat.add_sub_add_right]
  have hsumFull : i + (1 + (oldBs.length - (i + 1))) ≤ 2 ^ 64 := by
    rw [hsum1, Nat.add_sub_of_le (Nat.le_of_lt hi)]; exact hlt
  have hsumTail : 1 + (oldBs.length - (i + 1)) ≤ 2 ^ 64 :=
    Nat.le_trans (Nat.le_add_left _ i) hsumFull
  have hsplit :
      Eq ((List.replicate i 0 ++ oldBs.drop i).At buf) =
        (Eq ((Int.toBytes 1 (oldBs[i].toNat : Int)).At (buf + BitVec.ofNat 64 i)) ⋆
         (Eq ((List.replicate i 0).At buf) ⋆
          Eq ((oldBs.drop (i + 1)).At (buf + BitVec.ofNat 64 i + 1#64)))) := by
    rw [hdrop, ← List.singleton_append,
      Mem.At_append_sep (List.replicate i 0) ([oldBs[i]] ++ oldBs.drop (i + 1)) buf
        (by rw [hpreLen, List.length_append, List.length_singleton, hrestLen]; exact hsumFull),
      hpreLen,
      Mem.At_append_sep [oldBs[i]] (oldBs.drop (i + 1)) (buf + BitVec.ofNat 64 i)
        (by rw [List.length_singleton, hrestLen]; exact hsumTail),
      List.length_singleton, toBytes_u8]
    sep_perm
  have hm1 : (Eq ((Int.toBytes 1 (oldBs[i].toNat : Int)).At (buf + BitVec.ofNat 64 i)) ⋆
      ((Eq ((List.replicate i 0).At buf) ⋆
        Eq ((oldBs.drop (i + 1)).At (buf + BitVec.ofNat 64 i + 1#64))) ⋆ R)) m := by
    rw [hsplit] at hm; exact fperm% hm
  obtain ⟨hok, hm2⟩ := store_toBytes_bits (n := 8) 0#8 rfl (by decide) hm1
  refine ⟨hok, ?_⟩
  have hz1 : Int.toBytes 1 (0#8 : BitVec 8).toNat = [(0 : UInt8)] := by decide
  change (Eq ((Int.toBytes 1 (0#8 : BitVec 8).toNat).At (buf + BitVec.ofNat 64 i)) ⋆ _) _ at hm2
  rw [hz1] at hm2
  have hjoin :
      Eq ((List.replicate (i + 1) 0 ++ oldBs.drop (i + 1)).At buf) =
        (Eq ([(0 : UInt8)].At (buf + BitVec.ofNat 64 i)) ⋆
         (Eq ((List.replicate i 0).At buf) ⋆
          Eq ((oldBs.drop (i + 1)).At (buf + BitVec.ofNat 64 i + 1#64)))) := by
    rw [← bssl_replicate_append_one, List.append_assoc,
      Mem.At_append_sep (List.replicate i 0) ([(0 : UInt8)] ++ oldBs.drop (i + 1)) buf
        (by rw [hpreLen, List.length_append, List.length_singleton, hrestLen]; exact hsumFull),
      hpreLen,
      Mem.At_append_sep [(0 : UInt8)] (oldBs.drop (i + 1)) (buf + BitVec.ofNat 64 i)
        (by rw [List.length_singleton, hrestLen]; exact hsumTail),
      List.length_singleton]
    sep_perm
  rw [hjoin]; exact fperm% hm2

private theorem bssl_store_u8_head {p : BitVec 64} {b0 : UInt8} (v : BitVec 8)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (Eq ([b0].At p) ⋆ R) m) :
    storeOk m i8 p ∧ (Eq ([UInt8.ofNat v.toNat].At p) ⋆ R) (storeMem m i8 p v) := by
  have hm1 : (Eq ((Int.toBytes 1 (b0.toNat : Int)).At p) ⋆ R) m := by rwa [toBytes_u8]
  obtain ⟨hok, hm2⟩ := store_toBytes_bits (n := 8) v rfl (by decide) hm1
  have htb : Int.toBytes 1 (v.toNat : Int) = [UInt8.ofNat v.toNat] := by
    have hv : (UInt8.ofNat v.toNat).toNat = v.toNat := by
      change v.toNat % 256 = v.toNat; exact Nat.mod_eq_of_lt v.isLt
    have h1 := toBytes_u8 (UInt8.ofNat v.toNat)
    rwa [hv] at h1
  change (Eq ((Int.toBytes 1 (v.toNat : Int)).At p) ⋆ R) _ at hm2
  rw [htb] at hm2; exact ⟨hok, hm2⟩

private theorem bssl_jacFromMont_scalarMulLoop_Z_zero (k x y : Nat)
    (hx : x < p384) (hy : y < p384) :
    let Pmont : JacPt :=
      ⟨montMul x p384R2, montMul y p384R2, if x = 0 ∧ y = 0 then 0 else p384RMod⟩
    (jacScalarMulLoopMont k Pmont 384 JacPt.inf).Z = 0 ↔
      (jacScalarMul k (JacPt.ofAff (.pt x y))).Z = 0 := by
  dsimp only
  let Pmont : JacPt :=
    ⟨montMul x p384R2, montMul y p384R2, if x = 0 ∧ y = 0 then 0 else p384RMod⟩
  have hPcan : Pmont.canonical :=
    ⟨montMul_lt _ _, montMul_lt _ _,
      by dsimp only [Pmont]; split <;> first | exact p384_pos | exact p384RMod_lt⟩
  have hInfCan : JacPt.inf.canonical := ⟨p384_pos, p384_pos, p384_pos⟩
  have hFcan := jacScalarMulLoopMont_canonical k Pmont 384 JacPt.inf hPcan hInfCan
  have hFrom : jacFromMont (jacScalarMulLoopMont k Pmont 384 JacPt.inf) =
      jacScalarMul k (JacPt.ofAff (.pt x y)) := by
    unfold jacScalarMul; rw [jacFromMont_scalarMulLoop]
    have hinf : jacFromMont JacPt.inf = JacPt.inf := by
      simp [jacFromMont, JacPt.inf, fromMont_zero]
    have hP : jacFromMont Pmont = JacPt.ofAff (.pt x y) := by
      unfold jacFromMont Pmont JacPt.ofAff
      rw [montMul_R2, montMul_R2, fromMont_toMont, fromMont_toMont,
        Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
      by_cases h0 : x = 0 ∧ y = 0
      · simp [h0, fromMont_zero]
      · simp [h0, fromMont_RMod, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
    rw [hinf, hP]
  have hZeq : fromMont (jacScalarMulLoopMont k Pmont 384 JacPt.inf).Z =
      (jacScalarMul k (JacPt.ofAff (.pt x y))).Z := congrArg JacPt.Z hFrom
  rw [← hZeq, fromMont_eq_zero_iff, Nat.mod_eq_of_lt hFcan.2.2]

/-! ### Inline & Call WP Stepping Helpers -/

section BsslSteps
variable {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}

private theorem bssl_storeZero6K_bytes {dst : BitVec 64} {H R : Mem 64 → Prop}
    [MemSplit (feAny dst) H R] {k : Expr Val Cont rs} (hm : H m)
    (hk : ∀ m', (Eq ((List.replicate 48 0).At dst) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (storeConst6K dst 0#64 0#64 0#64 0#64 0#64 0#64 k) m := by
  refine storeConst6K_step (v := 0) (by decide) p384_pos (split1_fwd hm) fun m' hm' => hk m' ?_
  have h1 := sep_mono_left (fun _ => feMem_to_eq_At) hm'
  rwa [bssl_decodeBytesAux_zero_48] at h1

private theorem bssl_wp_ret1_call {as : List Ty} {f : Sym} {args : Tup (Arg Val) as}
    {P : BitVec 64 → Mem 64 → Prop} {k : Tup Val [i64] → Expr Val Cont rs}
    (hc : Γ f as [i64] (vals args) m (fun r m' => P r.1 m') (fun _ _ _ _ => False))
    (hk : ∀ r m', P r m' → wp Γ Q X (k (r, ())) m') :
    wp Γ Q X (.call (bs := [i64]) f args k) m :=
  ⟨fun r m' => P r.1 m', fun _ _ _ _ => False, hc,
    fun ⟨r, ⟨⟩⟩ m' hP => hk r m' hP, fun _ _ _ _ hx => nomatch hx⟩

private theorem bssl_callSelectBytesDisj
    (hSel : ∀ args m Q X, p384SelectznzSpec args m Q X →
      Γ "p384_selectznz" [i64, i64, i64, i64] [] args m Q X)
    {out cond pa pb : BitVec 64} {out0 aBs bBs : List UInt8} {H R₁ R₂ R₃ : Mem 64 → Prop}
    [MemSplit (Eq (out0.At out)) H R₁] [MemSplit (Eq (aBs.At pa)) R₁ R₂]
    [MemSplit (Eq (bBs.At pb)) R₂ R₃] {k : Expr Val Cont rs}
    (ho : out0.length = 48) (ha : aBs.length = 48) (hb : bBs.length = 48) (hm : H m)
    (hk : ∀ m', (Eq ((if cond = 0#64 then aBs else bBs).At out) ⋆
        Eq (aBs.At pa) ⋆ Eq (bBs.At pb) ⋆ R₃) m' → wp Γ Q X k m') :
    wp Γ Q X (callVoid4K "p384_selectznz" out cond pa pb k) m := by
  have hAtO := eq_At_to_array64_n (p := out) 6 (by decide) ho
  have hAtA := eq_At_to_array64_n (p := pa) 6 (by decide) ha
  have hAtB := eq_At_to_array64_n (p := pb) 6 (by decide) hb
  have hmArr : (array64 out (decodeLimbs64 6 out0) ⋆ array64 pa (decodeLimbs64 6 aBs) ⋆
      array64 pb (decodeLimbs64 6 bBs) ⋆ R₃) m := by
    rw [← hAtO, ← hAtA, ← hAtB]; exact split3_fwd hm
  exact wp_void_call (hSel _ m _ _ (Or.inl ⟨decodeLimbs64 6 aBs, decodeLimbs64 6 bBs,
    decodeLimbs64 6 out0, R₃, decodeLimbs64_length 6 _, decodeLimbs64_length 6 _,
    decodeLimbs64_length 6 _, hmArr, fun rs m' hrs hrel hm' => by
      have hselBytes : bytes64 rs = if cond = 0#64 then aBs else bBs := by
        rw [hrel]
        by_cases hc : cond = 0#64 <;> simp [hc, bytes64_decodeLimbs64 6 _ ha,
          bytes64_decodeLimbs64 6 _ hb]
      dsimp only [Arg.val] at hm'
      rw [array64_eq_bytes64_At out rs (by rw [hrs]; decide), hselBytes, ← hAtA, ← hAtB] at hm'
      exact hm'⟩)) hk

private theorem bssl_callBe48SwapDisj
    (hSwap : ∀ args m Q X, p384Be48SwapSpec args m Q X →
      Γ "p384_be48_swap" [i64, i64] [] args m Q X)
    {dst src : BitVec 64} {oldDst srcBs : List UInt8} {H R₁ R₂ : Mem 64 → Prop}
    [MemSplit (Eq (oldDst.At dst)) H R₁] [MemSplit (Eq (srcBs.At src)) R₁ R₂]
    {k : Expr Val Cont rs} (ho : oldDst.length = 48) (hs : srcBs.length = 48) (hm : H m)
    (hk : ∀ m', (Eq (srcBs.reverse.At dst) ⋆ Eq (srcBs.At src) ⋆ R₂) m' → wp Γ Q X k m') :
    wp Γ Q X (callVoid2K "p384_be48_swap" dst src k) m := by
  have hm' : (Eq (oldDst.At dst) ⋆ Eq (srcBs.At src) ⋆ R₂) m := split2_fwd hm
  exact wp_void_call
    (hSwap _ m _ _ (Or.inl ⟨oldDst, srcBs, R₂, ho, hs, hm', fun _ h => h⟩)) hk

private theorem bssl_callBe48SwapFromFeAny
    (hSwap : ∀ args m Q X, p384Be48SwapSpec args m Q X →
      Γ "p384_be48_swap" [i64, i64] [] args m Q X)
    {dst src : BitVec 64} {srcBs : List UInt8} {H R₁ R₂ : Mem 64 → Prop}
    [MemSplit (feAny dst) H R₁] [MemSplit (Eq (srcBs.At src)) R₁ R₂]
    {k : Expr Val Cont rs} (hs : srcBs.length = 48) (hm : H m)
    (hk : ∀ m', (Eq (srcBs.reverse.At dst) ⋆ Eq (srcBs.At src) ⋆ R₂) m' → wp Γ Q X k m') :
    wp Γ Q X (callVoid2K "p384_be48_swap" dst src k) m := by
  have h2 : (feAny dst ⋆ (Eq (srcBs.At src) ⋆ R₂)) m :=
    by fperm (split2_fwd (A := feAny dst) (B := Eq (srcBs.At src)) hm)
  obtain ⟨old, hold, hm1⟩ := feAny_elim h2
  rw [array64_eq_bytes64_At dst old (by rw [hold]; decide)] at hm1
  exact wp_void_call (hSwap _ m _ _ (Or.inl ⟨bytes64 old, srcBs, R₂,
    by rw [bytes64_length, hold], hs, by fperm hm1, fun _ h => h⟩)) hk

private theorem bssl_callScalarValid
    (hSV : ∀ args m Q X, p384ScalarValidSpec args m Q X →
      Γ "p384_scalar_valid" [i64] [i64] args m Q X)
    {pscalar : BitVec 64} {ds : List (BitVec 64)} {H R : Mem 64 → Prop}
    [MemSplit (array64 pscalar ds) H R] {k : Tup Val [i64] → Expr Val Cont rs}
    (hds : ds.length = 6) (hm : H m)
    (hk : wp Γ Q X (k (if p384ScalarValid (limbsVal ds) then 1#64 else 0#64, ())) m) :
    wp Γ Q X (.call (as := [i64]) (bs := [i64]) "p384_scalar_valid" (.var pscalar, ()) k) m := by
  have hm' : (array64 pscalar ds ⋆ R) m := split1_fwd hm
  exact bssl_wp_ret1_call (P := fun r m' =>
    r = (if p384ScalarValid (limbsVal ds) then 1#64 else 0#64) ∧ m' = m)
    (hSV _ m _ _ ⟨ds, R, hds, hm', ⟨rfl, rfl⟩⟩) fun _ _ ⟨hr, hm''⟩ => by
      subst hr; subst hm''; exact hk

private theorem bssl_callMemzeroImm
    (hZero : ∀ args m Q X, p384MemzeroSpec args m Q X →
      Γ "p384_memzero" [i64, i64] [] args m Q X)
    {buf : BitVec 64} {n : Nat} {oldBs : List UInt8} {H R : Mem 64 → Prop}
    [MemSplit (Eq (oldBs.At buf)) H R] {k : Expr Val Cont rs}
    (hlen : oldBs.length = n) (hlt : n < 2 ^ 64) (hm : H m)
    (hk : ∀ m', (Eq ((List.replicate n 0).At buf) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.call (as := [i64, i64]) (bs := []) "p384_memzero"
      (.var buf, .imm (BitVec.ofNat 64 n), ()) fun _ => k) m := by
  have hm' : (Eq (oldBs.At buf) ⋆ R) m := split1_fwd hm
  exact wp_void_call (hZero _ m _ _
    ⟨oldBs, R, hlen.symm ▸ hlt, by rw [hlen]; rfl, hm', fun m' hm'' => hlen ▸ hm''⟩) hk

end BsslSteps

local macro "bssl_step_hm " e:term : tactic => `(tactic| refine $e (by fperm) fun _ hm => ?_)

/-! ## 3. Functional WP Proofs: `point_on_curve`, `scalar_valid`, `be48_swap`, `memzero` -/

/-- Functional WP correctness for `p384_point_on_curve(ppt, ws) -> rc`. -/
public theorem p384PointOnCurve_correct (Γ : Env)
    (hMul : ∀ args m Q X, p384MulSpec args m Q X → Γ "p384_mul" [i64, i64, i64] [] args m Q X)
    (hSqr : ∀ args m Q X, p384SqrSpec args m Q X → Γ "p384_sqr" [i64, i64] [] args m Q X)
    (hAdd : ∀ args m Q X, p384AddEccSpec args m Q X → Γ "p384_add" [i64, i64, i64] [] args m Q X)
    (hSub : ∀ args m Q X, p384SubSpec args m Q X → Γ "p384_sub" [i64, i64, i64] [] args m Q X) :
    ∀ args m Q X, p384PointOnCurveSpec args m Q X →
      Func.spec Γ p384PointOnCurveBody args m Q X := by
  rintro ⟨ppt, ws, ⟨⟩⟩ m Q X ⟨x, y, R, hm, hk⟩
  have ⟨hxLt, hyLt⟩ := affMem_lt (by fperm hm : (affMem ppt x y ⋆ _) m)
  dsimp only [Func.spec, Func.wp, p384PointOnCurveBody]; rw [affMem_eq, wsMem_6_eq] at hm
  sym =>
    fstep; fstep; fstep; fstep; fstep; fstep
    tactic =>
      dsimp only
      refine storeConst6K_step (v := p384R2) (by rw [limbsVal6_eq]; exact r2Mod_limbs_val)
        p384R2_lt (by fperm!) fun _ hm => ?_
      bssl_step_hm callMulDisj hMul
      bssl_step_hm callMulDisj hMul
      bssl_step_hm callSqrDisj hSqr
      refine storeConst6K_step (v := p384RMod) (by rw [limbsVal6_eq]; exact rMod_limbs_val)
        p384RMod_lt (by apply feAny_to_1; fperm!) fun _ hm => ?_
      bssl_step_hm callAddDisjSame hAdd
      bssl_step_hm callAddAliasA hAdd
      bssl_step_hm callSqrDisj hSqr
      bssl_step_hm callSubAliasA hSub
      bssl_step_hm callMulAliasA hMul
      refine storeConst6K_step (v := b384Mont) b384Mont_limbs_val b384Mont_lt
        (by apply feAny_to_1; fperm!) fun _ hm => ?_
      bssl_step_hm callAddAliasA hAdd
      refine callSubAliasA hSub (by fperm!) fun mEnd hmEnd => ?_
      refine isZero6K_step (by fperm!) ?_
      change Q (if fpSub (montSqr (montMul y p384R2))
          (fpAdd (montMul (fpSub (montSqr (montMul x p384R2))
            (fpAdd (fpAdd p384RMod p384RMod) p384RMod)) (montMul x p384R2)) b384Mont) = 0
          then 1#64 else 0#64, ()) mEnd
      rw [montMul_R2 x, montMul_R2 y]
      have hiff : fpSub (montSqr (toMont y))
          (fpAdd (montMul (fpSub (montSqr (toMont x)) (fpAdd (fpAdd p384RMod p384RMod) p384RMod))
            (toMont x)) b384Mont) = 0 ↔ p384OnCurveB x y = true := by
        rw [fpSub_eq_zero_iff (montSqr_lt _) (fpAdd_lt _ _), p384OnCurveMont_eq x y hxLt hyLt,
          p384OnCurveB, decide_eq_true_eq]
        exact ⟨fun h => ⟨hxLt, hyLt, h⟩, fun ⟨_, _, h⟩ => h⟩
      have hrc : (if fpSub (montSqr (toMont y))
          (fpAdd (montMul (fpSub (montSqr (toMont x)) (fpAdd (fpAdd p384RMod p384RMod) p384RMod))
            (toMont x)) b384Mont) = 0 then 1#64 else 0#64) =
          (if p384OnCurveB x y = true then 1#64 else 0#64) := by
        by_cases hc : p384OnCurveB x y = true <;> simp [hc, hiff]
      rw [hrc]; exact hk mEnd (by
        fsep_apply [feMem_to_feAny' (p := ws), feMem_to_feAny' (p := ws + 48#64),
          feMem_to_feAny' (p := ws + 96#64), feMem_to_feAny' (p := ws + 144#64),
          feMem_to_feAny' (p := ws + 192#64), feMem_to_feAny' (p := ws + 240#64)] at hmEnd
        rw [wsMem_6_eq]; exact fperm% [affMem] hmEnd)

/-- Functional WP correctness for `p384_scalar_valid(pscalar) -> rc`. -/
public theorem p384ScalarValid_correct (Γ : Env) :
    ∀ args m Q X, p384ScalarValidSpec args m Q X →
      Func.spec Γ p384ScalarValidBody args m Q X := by
  rintro ⟨pscalar, ⟨⟩⟩ m Q X ⟨ds, R, hds, hm, hQ⟩
  obtain ⟨d0, d1, d2, d3, d4, d5, rfl⟩ := list6_bv_eq hds
  dsimp only [Func.spec, Func.wp, p384ScalarValidBody]
  refine load6K_spec d0 d1 d2 d3 d4 d5 hm ?_
  sym =>
    fstep; fstep; fstep; fstep; fstep; fstep
    tactic =>
      dsimp only
      refine ltLimbs6K_spec (rs := [Ty.bits 64]) n384_limbs_val d0 d1 d2 d3 d4 d5 _ fun w5 hw5 => ?_
      have hnz :
          ((((d0 ||| d1) ||| (d2 ||| d3)) ||| (d4 ||| d5)) != 0#64) = true ↔
            1 ≤ limbsVal [d0, d1, d2, d3, d4, d5] := by
        rw [bne_iff_ne, ne_eq, or6_eq_zero_iff]
        exact ⟨Nat.pos_of_ne_zero, Nat.ne_of_gt⟩
      have hok : (((((d0 ||| d1) ||| (d2 ||| d3)) ||| (d4 ||| d5)) != 0) && w5) =
          p384ScalarValid (limbsVal [d0, d1, d2, d3, d4, d5]) := by
        change (((((d0 ||| d1) ||| (d2 ||| d3)) ||| (d4 ||| d5)) != 0#64) && w5) = _
        apply Bool.eq_iff_iff.mpr
        rw [Bool.and_eq_true, hnz, hw5, p384ScalarValid, decide_eq_true_eq]
      sym =>
        fsteps
        tactic =>
          change Q (if (((((d0 ||| d1) ||| (d2 ||| d3)) ||| (d4 ||| d5)) != 0) && w5) = true
            then 1#64 else 0#64, ()) m
          rwa [hok]

/-- Two-layout (`disjoint ∨ dst = src`) WP correctness for `p384_be48_swap(dst, src)`. -/
public theorem p384Be48Swap_correct (Γ : Env) :
    ∀ args m Q X, p384Be48SwapSpec args m Q X → Func.spec Γ p384Be48SwapBody args m Q X := by
  rintro ⟨dst, src, ⟨⟩⟩ m Q X (⟨oldDst, srcBs, R, ho, hs, hm, hQ⟩ | ⟨rfl, srcBs, R, hs, hm, hQ⟩)
  · have hAtO := eq_At_to_array64_n (p := dst) 6 (by decide) ho
    have hAtS := eq_At_to_array64_n (p := src) 6 (by decide) hs
    obtain ⟨w0, w1, w2, w3, w4, w5, hwEq⟩ := list6_bv_eq (decodeLimbs64_length 6 srcBs)
    have hbytes : bytes64 [w0, w1, w2, w3, w4, w5] = srcBs := by
      rw [← hwEq]; exact bytes64_decodeLimbs64 6 srcBs hs
    have hmArr : (array64 dst (decodeLimbs64 6 oldDst) ⋆
        array64 src [w0, w1, w2, w3, w4, w5] ⋆ R) m := by
      rw [← hwEq, ← hAtO, ← hAtS]; exact hm
    dsimp only [Func.spec, Func.wp, p384Be48SwapBody]
    refine load6K_spec w0 w1 w2 w3 w4 w5
      (split1_fwd (A := array64 src [w0, w1, w2, w3, w4, w5]) hmArr) ?_
    change wp Γ Q X (store6K dst (bswapBits w5) (bswapBits w4) (bswapBits w3)
      (bswapBits w2) (bswapBits w1) (bswapBits w0) (.ret ())) m
    refine store6K_spec (decodeLimbs64_length 6 oldDst)
      (split1_fwd (A := array64 dst (decodeLimbs64 6 oldDst)) hmArr) fun m' hm' => ?_
    rw [array64_eq_bytes64_At dst _ (by simp), bytes64_bswap6_eq_reverse, hbytes,
      array64_eq_bytes64_At src _ (by simp), hbytes] at hm'
    exact hQ m' (by fperm hm')
  · have hAtS := eq_At_to_array64_n (p := dst) 6 (by decide) hs
    obtain ⟨w0, w1, w2, w3, w4, w5, hwEq⟩ := list6_bv_eq (decodeLimbs64_length 6 srcBs)
    have hbytes : bytes64 [w0, w1, w2, w3, w4, w5] = srcBs := by
      rw [← hwEq]; exact bytes64_decodeLimbs64 6 srcBs hs
    have hmArr : (array64 dst [w0, w1, w2, w3, w4, w5] ⋆ R) m := by rw [← hwEq, ← hAtS]; exact hm
    dsimp only [Func.spec, Func.wp, p384Be48SwapBody]
    refine load6K_spec w0 w1 w2 w3 w4 w5 hmArr ?_
    change wp Γ Q X (store6K dst (bswapBits w5) (bswapBits w4) (bswapBits w3)
      (bswapBits w2) (bswapBits w1) (bswapBits w0) (.ret ())) m
    refine store6K_spec (old := [w0, w1, w2, w3, w4, w5]) rfl hmArr fun m' hm' => ?_
    rw [array64_eq_bytes64_At dst _ (by simp), bytes64_bswap6_eq_reverse, hbytes] at hm'
    exact hQ m' hm'

/-- Functional WP correctness for `p384_memzero(buf, len)`. -/
public theorem p384Memzero_correct (Γ : Env) :
    ∀ args m Q X, p384MemzeroSpec args m Q X → Func.spec Γ p384MemzeroBody args m Q X := by
  rintro ⟨buf, len, ⟨⟩⟩ m Q X ⟨oldBs, R, hlt, rfl, hm, hQ⟩
  dsimp only [Func.spec, Func.wp, p384MemzeroBody]
  sym =>
    fstep
    tactic =>
      dsimp only
      refine ⟨fun h0 => ?_, fun hne => ?_⟩
      · have hlen0 : oldBs.length = 0 := by
          have ht := congrArg BitVec.toNat (beq_iff_eq.mp h0)
          simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] using ht
        have hnil : oldBs = [] := List.eq_nil_of_length_eq_zero hlen0
        subst hnil; exact hQ m hm
      · have hpos : 0 < oldBs.length := by
          cases h : oldBs.length with
          | zero => exact absurd (by rw [h]; rfl) (beq_eq_false_iff_ne.mp hne)
          | succ _ => exact Nat.zero_lt_succ _
        refine wp_loop_break_group
          (BrkPost := fun _ m' => (Eq ((List.replicate oldBs.length 0).At buf) ⋆ R) m')
          (Inv := fun rem (i, ()) m' =>
            rem = oldBs.length - i.toNat ∧ i.toNat < oldBs.length ∧
            (Eq ((List.replicate i.toNat 0 ++ oldBs.drop i.toNat).At buf) ⋆ R) m')
          (fun _ _ m' hbrk => hQ m' hbrk) ?_
          (fun _ L _ hL => hL oldBs.length (0#64, ()) m ⟨by simp, hpos, by simpa using hm⟩)
        rintro B L _ ⟨i, ⟨⟩⟩ m' hB hL ⟨rfl, hi, hm'⟩
        dsimp only [Blocks.get]
        sym =>
          fstep
          tactic =>
            dsimp only
            have hst := bssl_store_zero_byte_At hi (Nat.le_of_lt hlt) hm'
            rw [BitVec.ofNat_toNat] at hst
            refine ⟨hst.1, ?_⟩
            have hi1_toNat : (i + 1).toNat = i.toNat + 1 :=
              toNat_add_of_lt (Nat.lt_of_le_of_lt hi hlt)
            have hlen_toNat : (BitVec.ofNat 64 oldBs.length).toNat = oldBs.length := by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
            have hult : ((i + 1).ult (BitVec.ofNat 64 oldBs.length)) =
                decide (i.toNat + 1 < oldBs.length) := by
              simp only [BitVec.ult, hi1_toNat, hlen_toNat]
            sym =>
              fstep; fstep
              tactic =>
                dsimp only
                refine ⟨fun hmore => ?_, fun hdone => ?_⟩
                · dsimp only [Arg.val] at hmore
                  have hlt1 : i.toNat + 1 < oldBs.length := by
                    rw [hult, decide_eq_true_eq] at hmore; exact hmore
                  exact hL (oldBs.length - (i + 1).toNat) (i + 1, ()) _
                    (hi1_toNat.symm ▸ Nat.sub_succ_lt_self oldBs.length i.toNat hi)
                    ⟨rfl, hi1_toNat.symm ▸ hlt1, by rw [hi1_toNat]; exact hst.2⟩
                · dsimp only [Arg.val] at hdone
                  have heq1 : i.toNat + 1 = oldBs.length := by
                    rw [hult, decide_eq_false_iff_not] at hdone
                    exact Nat.le_antisymm hi (Nat.le_of_not_lt hdone)
                  have hmFin := hst.2
                  rw [heq1, List.drop_eq_nil_of_le (Nat.le_refl _), List.append_nil] at hmFin
                  exact hB () _ hmFin

/-! ## 4. Checked Scalar Multiplication (`scalarmult_checked` & `scalarmult_bytes_checked`) -/

/-- Functional WP correctness for `p384_scalarmult_checked(out, pscalar, ppt, ws) -> rc`. -/
public theorem p384ScalarmultChecked_correct (Γ : Env)
    (hMul : ∀ args m Q X, p384MulSpec args m Q X → Γ "p384_mul" [i64, i64, i64] [] args m Q X)
    (hSqr : ∀ args m Q X, p384SqrSpec args m Q X → Γ "p384_sqr" [i64, i64] [] args m Q X)
    (hSel : ∀ args m Q X, p384SelectznzSpec args m Q X →
      Γ "p384_selectznz" [i64, i64, i64, i64] [] args m Q X)
    (hInv : ∀ args m Q X, p384FeInvSpec args m Q X →
      Γ "p384_fe_inv" [i64, i64, i64] [] args m Q X)
    (hDbl : ∀ args m Q X, p384PointDoubleSpec args m Q X →
      Γ "p384_point_double" [i64, i64, i64] [] args m Q X)
    (hAddPt : ∀ args m Q X, p384PointAddSpec args m Q X →
      Γ "p384_point_add" [i64, i64, i64, i64] [] args m Q X) :
    ∀ args m Q X, p384ScalarmultCheckedSpec args m Q X →
      Func.spec Γ p384ScalarmultCheckedBody args m Q X := by
  rintro ⟨out, pscalar, ppt, ws, ⟨⟩⟩ m Q X ⟨ks, x, y, R, hks, hm, hk⟩
  obtain ⟨k0, k1, k2, k3, k4, k5, rfl⟩ := list6_bv_eq hks
  have hxyLt : x < p384 ∧ y < p384 := affMem_lt (by fperm hm : (affMem ppt x y ⋆ _) m)
  dsimp only [Func.spec, Func.wp, p384ScalarmultCheckedBody]
  refine load6K_spec (m := m) (p := pscalar) k0 k1 k2 k3 k4 k5
    (R := affAny out ⋆ affMem ppt x y ⋆ wsMem 22 ws ⋆ R) (fperm% hm) ?_
  rw [wsMem_22_eq, wsMem_12_eq, wsMem_6_eq, jacAny_eq (p := ws + 576#64), affMem_eq] at hm
  sym =>
    fstep; fstep; fstep; fstep
    tactic =>
      dsimp only
      refine storeConst6K_step (v := p384R2) (by rw [limbsVal6_eq]; exact r2Mod_limbs_val)
        p384R2_lt (by fperm! [jacMem, jacAny, affMem, affAny]) fun _ hm => ?_
      refine callMulDisj hMul (by fperm! [jacMem, jacAny, affMem, affAny]) fun _ hm => ?_
      sym =>
        fstep; fstep
        tactic =>
          dsimp only
          bssl_step_hm callMulDisj hMul
          refine isZero12K_step (by fperm! [jacMem, jacAny, affMem, affAny]) ?_
          refine storeConst6K_step (v := p384RMod) (by rw [limbsVal6_eq]; exact rMod_limbs_val)
            p384RMod_lt (by apply feAny_to_1; fperm! [jacMem, jacAny, affMem, affAny])
            fun m4 hm => ?_
          have hws0 : (feAny ws ⋆ (feAny (ws + 48#64) ⋆ feAny (ws + 96#64) ⋆
              feAny (ws + 144#64) ⋆ feAny (ws + 192#64) ⋆ feAny (ws + 240#64) ⋆
              jacAny (ws + 288#64) ⋆ jacAny (ws + 432#64) ⋆
              feMem (ws + 576#64) (montMul x p384R2) ⋆
              feMem (ws + 576#64 + 48#64) (montMul y p384R2) ⋆ feAny (ws + 576#64 + 96#64) ⋆
              jacAny (ws + 720#64) ⋆ jacAny (ws + 864#64) ⋆ feMem (ws + 1008#64) p384RMod ⋆
              affAny out ⋆ array64 pscalar [k0, k1, k2, k3, k4, k5] ⋆ affMem ppt x y ⋆ R)) m4 := by
            fperm! [affMem, jacAny, affAny]
          refine storeConst6K_step (v := 0) (by decide) p384_pos hws0 fun _ hm => ?_
          sym =>
            fstep
            tactic =>
              dsimp only
              refine callSelectDisj hSel (by fperm!) fun _ hm => ?_
              have hzVal : (if (if x = 0 ∧ y = 0 then 1#64 else 0#64) = 0#64 then p384RMod else 0) =
                  (if x = 0 ∧ y = 0 then 0 else p384RMod) := by
                by_cases h0 : x = 0 ∧ y = 0 <;> simp [h0]
              rw [hzVal] at hm
              refine storeConst6K_step (v := 0) (by decide) p384_pos
                (by fperm! [jacAny]) fun _ hm => ?_
              sym =>
                fstep
                tactic =>
                  dsimp only
                  refine storeConst6K_step (v := 0) (by decide) p384_pos
                    (by fperm! [jacAny]) fun _ hm => ?_
                  sym =>
                    fstep
                    tactic =>
                      dsimp only
                      refine storeConst6K_step (v := 0) (by decide) p384_pos
                        (by fperm! [jacAny]) fun mInit hmInit => ?_
                      let kVal := limbsVal [k0, k1, k2, k3, k4, k5]
                      let Pmont : JacPt :=
                        ⟨montMul x p384R2, montMul y p384R2,
                          if x = 0 ∧ y = 0 then 0 else p384RMod⟩
                      let FrameRest : Mem 64 → Prop :=
                        feAny (ws + 1008#64) ⋆ affAny out ⋆
                          array64 pscalar [k0, k1, k2, k3, k4, k5] ⋆ affMem ppt x y ⋆ R
                      refine p384ScalarmultLoop_wp k0 k1 k2 k3 k4 k5 ws (x := x) (y := y)
                        (FrameRest := FrameRest) hSel hDbl hAddPt
                        (by dsimp only [JacPt.inf, FrameRest]
                            fsep_apply [feMem_to_feAny' (p := ws),
                              feMem_to_feAny' (p := ws + 1008#64)] at hmInit
                            rw [jacMem_eq, jacMem_eq, wsMem_12_eq, wsMem_6_eq]
                            exact fperm% [jacAny, affAny, affMem] hmInit)
                        fun FinalPt m' hFinalPt hmLoop => ?_
                      have hmZ : (feMem (ws + 720#64 + 96#64) FinalPt.Z ⋆
                          (feMem (ws + 720#64) FinalPt.X ⋆
                           feMem (ws + 720#64 + 48#64) FinalPt.Y ⋆
                           jacMem (ws + 576#64) Pmont ⋆ jacAny (ws + 864#64) ⋆
                           wsMem 12 ws ⋆ FrameRest)) m' := by
                        rw [jacMem_eq (p := ws + 720#64)] at hmLoop; exact fperm% hmLoop
                      refine isZero6K_step hmZ ?_
                      have hZiff : FinalPt.Z = 0 ↔
                          (jacScalarMul kVal (JacPt.ofAff (.pt x y))).Z = 0 := by
                        rw [hFinalPt]
                        exact bssl_jacFromMont_scalarMulLoop_Z_zero kVal x y hxyLt.1 hxyLt.2
                      have hNonInf :
                          (if ((if FinalPt.Z = 0 then 1#64 else 0#64) == 0) = true
                            then (1 : BitVec 64) else 0) =
                          (if (jacScalarMul kVal (JacPt.ofAff (.pt x y))).Z ≠ 0
                            then 1#64 else 0#64) := by
                        by_cases hz : (jacScalarMul kVal (JacPt.ofAff (.pt x y))).Z = 0
                        · simp [hz, hZiff.mpr hz]
                        · simp [hz, mt hZiff.mp hz]
                      sym =>
                        fstep; fstep
                        tactic =>
                          dsimp only
                          rw [hNonInf]
                          let nonInf : BitVec 64 :=
                            if (jacScalarMul kVal (JacPt.ofAff (.pt x y))).Z ≠ 0 then 1#64 else 0#64
                          have hmSplit :
                              (feAny (ws + 864#64) ⋆ feMem (ws + 720#64 + 96#64) FinalPt.Z ⋆
                                wsMem 6 ws ⋆
                                (wsMem 6 (ws + 288#64) ⋆ feMem (ws + 720#64) FinalPt.X ⋆
                                 feMem (ws + 720#64 + 48#64) FinalPt.Y ⋆
                                 feAny (ws + 864#64 + 48#64) ⋆ feAny (ws + 864#64 + 96#64) ⋆
                                 jacAny (ws + 576#64) ⋆ FrameRest)) m' := by
                            fsep_apply [jacMem_to_jacAny' (p := ws + 576#64)] at hmLoop
                            rw [jacMem_eq (p := ws + 720#64), jacAny_eq (p := ws + 864#64),
                              wsMem_12_split6] at hmLoop
                            exact fperm% hmLoop
                          refine callFeInvDisj hInv hmSplit fun _ hm => ?_
                          sym =>
                            fstep; fstep
                            tactic =>
                              dsimp only
                              refine p384AffineConvertTail_wp ws (FinalPt := FinalPt)
                                (FrameTail := wsMem 6 (ws + 288#64) ⋆ jacAny (ws + 576#64) ⋆
                                  affAny out ⋆ array64 pscalar [k0, k1, k2, k3, k4, k5] ⋆
                                  affMem ppt x y ⋆ R)
                                hMul hSqr (fperm% [FrameRest] hm)
                                fun m6 hm6 => ?_
                              have hmWs6 :
                                  (feAny ws ⋆ feAny (ws + 48#64) ⋆ feAny (ws + 96#64) ⋆
                                   feAny (ws + 144#64) ⋆ feAny (ws + 192#64) ⋆
                                   feAny (ws + 240#64) ⋆
                                   (feMem (ws + 864#64 + 48#64)
                                      (montMul FinalPt.X (montSqr (montInvChain FinalPt.Z))) ⋆
                                    feMem (ws + 864#64 + 96#64)
                                      (montMul FinalPt.Y
                                        (montMul (montSqr (montInvChain FinalPt.Z))
                                          (montInvChain FinalPt.Z))) ⋆
                                    feMem (ws + 1008#64) 1 ⋆ wsMem 6 (ws + 288#64) ⋆
                                    feMem (ws + 720#64) FinalPt.X ⋆
                                    feMem (ws + 720#64 + 48#64) FinalPt.Y ⋆
                                    feMem (ws + 720#64 + 96#64) FinalPt.Z ⋆
                                    feMem (ws + 864#64) (montInvChain FinalPt.Z) ⋆
                                    jacAny (ws + 576#64) ⋆ affAny out ⋆
                                    array64 pscalar [k0, k1, k2, k3, k4, k5] ⋆ affMem ppt x y ⋆ R))
                                    m6 := by
                                rw [wsMem_6_eq] at hm6; exact fperm% hm6
                              refine callMulDisj hMul (by fperm!) fun _ hm => ?_
                              sym =>
                                fstep
                                tactic =>
                                  dsimp only
                                  bssl_step_hm callMulDisj hMul
                                  sym =>
                                    fstep
                                    tactic =>
                                      dsimp only
                                      refine storeConst6K_step (v := 0) (by decide) p384_pos
                                        (by fperm!) fun _ hm => ?_
                                      rw [affAny_eq] at hm
                                      bssl_step_hm callSelectDisj hSel
                                      sym =>
                                        fstep
                                        tactic =>
                                          dsimp only
                                          refine callSelectDisj hSel (by fperm!)
                                            fun mEnd hmEnd => ?_
                                          have hFinalEq :
                                              (montMul (montMul FinalPt.X
                                                 (montSqr (montInvChain FinalPt.Z))) 1,
                                               montMul (montMul FinalPt.Y
                                                 (montMul (montSqr (montInvChain FinalPt.Z))
                                                   (montInvChain FinalPt.Z))) 1) =
                                              p384ScalarMul kVal x y := by
                                            rw [hFinalPt, ← p384ScalarMulMont_eq_p384ScalarMul]
                                            unfold p384ScalarMulMont jacToAffPairMont
                                            rw [Nat.mod_eq_of_lt hxyLt.1, Nat.mod_eq_of_lt hxyLt.2,
                                              montMul_one, montMul_one]
                                          have hpairX := congrArg Prod.fst hFinalEq
                                          have hpairY := congrArg Prod.snd hFinalEq
                                          have hsel : ∀ v : Nat, (if nonInf = 0#64 then 0 else v) =
                                              (if (jacScalarMul kVal (JacPt.ofAff (.pt x y))).Z ≠ 0
                                                then v else 0) := fun v => by
                                            dsimp only [nonInf]
                                            by_cases hz :
                                              (jacScalarMul kVal (JacPt.ofAff (.pt x y))).Z ≠ 0 <;>
                                              simp [hz]
                                          dsimp only at hpairX hpairY
                                          rw [hpairX, hpairY, hsel, hsel] at hmEnd
                                          apply hk mEnd
                                          let rx :=
                                            if (jacScalarMul kVal (JacPt.ofAff (.pt x y))).Z ≠ 0
                                            then (p384ScalarMul kVal x y).1 else 0
                                          let ry :=
                                            if (jacScalarMul kVal (JacPt.ofAff (.pt x y))).Z ≠ 0
                                            then (p384ScalarMul kVal x y).2 else 0
                                          change (affMem out rx ry ⋆
                                            array64 pscalar [k0, k1, k2, k3, k4, k5] ⋆
                                            affMem ppt x y ⋆ wsMem 22 ws ⋆ R) mEnd
                                          have h12 : (wsMem 12 ws ⋆
                                              (affMem out rx ry ⋆
                                               array64 pscalar [k0, k1, k2, k3, k4, k5] ⋆
                                               affMem ppt x y ⋆ jacAny (ws + 576#64) ⋆
                                               jacAny (ws + 720#64) ⋆ jacAny (ws + 864#64) ⋆
                                               feAny (ws + 1008#64) ⋆ R)) mEnd := by
                                            fsep_apply [feMem_to_feAny' (p := ws),
                                              feMem_to_feAny' (p := ws + 48#64),
                                              feMem_to_feAny' (p := ws + 96#64),
                                              feMem_to_feAny' (p := ws + 720#64),
                                              feMem_to_feAny' (p := ws + 720#64 + 48#64),
                                              feMem_to_feAny' (p := ws + 720#64 + 96#64),
                                              feMem_to_feAny' (p := ws + 864#64),
                                              feMem_to_feAny' (p := ws + 864#64 + 48#64),
                                              feMem_to_feAny' (p := ws + 864#64 + 96#64),
                                              feMem_to_feAny' (p := ws + 1008#64)] at hmEnd
                                            rw [wsMem_12_split6, wsMem_6_eq,
                                              jacAny_eq (p := ws + 720#64),
                                              jacAny_eq (p := ws + 864#64)]
                                            exact fperm% [affMem, jacAny] hmEnd
                                          rw [wsMem_22_eq]; exact fperm% h12

private theorem bssl_bytesChecked_zeroHead96 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hZero : ∀ args m Q X, p384MemzeroSpec args m Q X →
      Γ "p384_memzero" [i64, i64] [] args m Q X)
    {pscalar ppt pout : BitVec 64} {sBs ptBs out0 : List UInt8} {R : Mem 64 → Prop}
    (ho1152 : out0.length = 1152)
    (hnone : p384ScalarMulBytesChecked sBs ptBs = none)
    (hbad : ¬ (sBs.length = 48 ∧ ptBs.length = 96 ∧
      littleEndian (ptBs.take 48) < p384 ∧ littleEndian (ptBs.drop 48) < p384))
    (hm : (Eq (sBs.At pscalar) ⋆ Eq (ptBs.At ppt) ⋆ Eq (out0.At pout) ⋆ R) m)
    (hk : ∀ (rc : BitVec 64) (outBs : List UInt8) (m' : Mem 64),
      outBs.length = out0.length → (rc = 0#64 ∨ rc = 1#64) →
      (rc = 1#64 ↔
        out0.length = 1152 ∧ p384ScalarMulBytesChecked sBs ptBs = some (outBs.take 96)) →
      (rc = 0#64 → out0.length = 1152 →
        p384ScalarMulBytesChecked sBs ptBs = none ∧ outBs.take 96 = List.replicate 96 0) →
      (rc = 0#64 → out0.length ≠ 1152 → outBs = out0) →
      (out0.length = 1152 → sBs.length = 48 → ptBs.length = 96 →
        littleEndian (ptBs.take 48) < p384 → littleEndian (ptBs.drop 48) < p384 →
        outBs.drop 96 = List.replicate 1056 0) →
      (Eq (outBs.At pout) ⋆ Eq (sBs.At pscalar) ⋆ Eq (ptBs.At ppt) ⋆ R) m' →
      Q (rc, ()) m') :
    wp Γ Q X (.call (as := [i64, i64]) (bs := []) "p384_memzero" (.var pout, .imm 96#64, ())
      fun _ => .ret (.imm 0#64, ())) m := by
  have ht96 : (out0.take 96).length = 96 := List.length_take_of_le (ho1152.symm ▸ by decide)
  have hd96 : (out0.drop 96).length = 1056 := by rw [List.length_drop, ho1152]
  have hsp : Eq (out0.At pout) =
      (Eq ((out0.take 96).At pout) ⋆ Eq ((out0.drop 96).At (pout + 96#64))) := by
    conv => lhs; rw [← List.take_append_drop 96 out0]
    rw [Mem.At_append_sep _ _ pout (by rw [ht96, hd96]; decide), ht96]
  rw [hsp] at hm
  refine bssl_callMemzeroImm hZero ht96 (by decide) hm fun m' hm' => ?_
  let outBs := List.replicate 96 0 ++ out0.drop 96
  have hJoin : (Eq (outBs.At pout) ⋆ Eq (sBs.At pscalar) ⋆ Eq (ptBs.At ppt) ⋆ R) m' := by
    have hsep := Mem.At_append_sep (List.replicate 96 0) (out0.drop 96) pout (by simp [hd96])
    rw [List.length_replicate] at hsep
    have h1 : ((Eq ((List.replicate 96 0).At pout) ⋆ Eq ((out0.drop 96).At (pout + 96#64))) ⋆
        (Eq (sBs.At pscalar) ⋆ Eq (ptBs.At ppt) ⋆ R)) m' := by fperm hm'
    rw [← hsep] at h1; fperm h1
  refine hk 0#64 outBs m' (by simp [outBs, hd96, ho1152]) (Or.inl rfl)
    ⟨fun h => absurd h (by decide), fun ⟨_, hs⟩ => by rw [hnone] at hs; cases hs⟩
    (fun _ _ => ⟨hnone, by simp [outBs]⟩)
    (fun _ hne => absurd ho1152 hne)
    (fun _ hs hp hx hy => absurd ⟨hs, hp, hx, hy⟩ hbad) hJoin

/-- Functional WP correctness for hardened 6-arg `p384_scalarmult_bytes_checked`. -/
public theorem p384ScalarmultBytesChecked_correct (Γ : Env)
    (hSel : ∀ args m Q X, p384SelectznzSpec args m Q X →
      Γ "p384_selectznz" [i64, i64, i64, i64] [] args m Q X)
    (hOnC : ∀ args m Q X, p384PointOnCurveSpec args m Q X →
      Γ "p384_point_on_curve" [i64, i64] [i64] args m Q X)
    (hSV : ∀ args m Q X, p384ScalarValidSpec args m Q X →
      Γ "p384_scalar_valid" [i64] [i64] args m Q X)
    (hZero : ∀ args m Q X, p384MemzeroSpec args m Q X →
      Γ "p384_memzero" [i64, i64] [] args m Q X)
    (hSM : ∀ args m Q X, p384ScalarmultCheckedSpec args m Q X →
      Γ "p384_scalarmult_checked" [i64, i64, i64, i64] [i64] args m Q X) :
    ∀ args m Q X, p384ScalarmultBytesCheckedSpec args m Q X →
      Func.spec Γ p384ScalarmultBytesCheckedBody args m Q X := by
  rintro ⟨pscalar, slen, ppt, plen, pout, olen, ⟨⟩⟩ m Q X
    ⟨sBs, ptBs, out0, R, hsLe, hptLe, hoLe, hm, rfl, rfl, rfl, hk⟩
  dsimp only [Func.spec, Func.wp, p384ScalarmultBytesCheckedBody]
  sym =>
    fstep
    tactic =>
      dsimp only
      refine ⟨fun hoEq => ?_, fun hoNe => ?_⟩
      · have ho1152 : out0.length = 1152 :=
          (bv64_ofNat_eq_iff hoLe (by decide)).mp (beq_iff_eq.mp hoEq)
        sym =>
          fstep; fstep; fstep
          tactic =>
            dsimp only
            refine ⟨fun hspT => ?_, fun hspF => ?_⟩
            · have hspAnd :
                  BitVec.ofNat 64 sBs.length = 48#64 ∧ BitVec.ofNat 64 ptBs.length = 96#64 := by
                change (BitVec.ofNat 64 sBs.length == 48#64 &&
                  BitVec.ofNat 64 ptBs.length == 96#64) = true at hspT
                simpa only [Bool.and_eq_true, beq_iff_eq] using hspT
              have hs48 : sBs.length = 48 := (bv64_ofNat_eq_iff hsLe (by decide)).mp hspAnd.1
              have hp96 : ptBs.length = 96 := (bv64_ofNat_eq_iff hptLe (by decide)).mp hspAnd.2
              have hptSplit := eq_At_96_split (p := ppt) hp96
              have hmPt : (array64 ppt (decodeLimbs64 6 (ptBs.take 48)) ⋆
                  array64 (ppt + 48#64) (decodeLimbs64 6 (ptBs.drop 48)) ⋆
                  Eq (sBs.At pscalar) ⋆ Eq (out0.At pout) ⋆ R) m := by
                have h1 : (Eq (ptBs.At ppt) ⋆ Eq (sBs.At pscalar) ⋆ Eq (out0.At pout) ⋆ R) m := by
                  fperm hm
                rw [hptSplit] at h1; fperm h1
              obtain ⟨x0, x1, x2, x3, x4, x5, hxEq⟩ :=
                list6_bv_eq (decodeLimbs64_length 6 (ptBs.take 48))
              obtain ⟨y0, y1, y2, y3, y4, y5, hyEq⟩ :=
                list6_bv_eq (decodeLimbs64_length 6 (ptBs.drop 48))
              have hxVal : limbsVal [x0, x1, x2, x3, x4, x5] = littleEndian (ptBs.take 48) := by
                rw [← hxEq]
                exact limbsVal_decodeLimbs64_48 (List.length_take_of_le (hp96.symm ▸ by decide))
              have hyVal : limbsVal [y0, y1, y2, y3, y4, y5] = littleEndian (ptBs.drop 48) := by
                rw [← hyEq]; exact limbsVal_decodeLimbs64_48 (by rw [List.length_drop, hp96])
              rw [hxEq, hyEq] at hmPt
              refine load6K_spec x0 x1 x2 x3 x4 x5
                (split1_fwd (A := array64 ppt [x0, x1, x2, x3, x4, x5]) hmPt) ?_
              refine ltP384EccK_spec x0 x1 x2 x3 x4 x5 _ fun wx hwx => ?_
              sym =>
                fstep
                tactic =>
                  dsimp only
                  refine load6K_spec y0 y1 y2 y3 y4 y5
                    (split1_fwd (A := array64 (ppt + 48#64) [y0, y1, y2, y3, y4, y5]) hmPt) ?_
                  refine ltP384EccK_spec y0 y1 y2 y3 y4 y5 _ fun wy hwy => ?_
                  let x := littleEndian (ptBs.take 48)
                  let y := littleEndian (ptBs.drop 48)
                  sym =>
                    fstep
                    tactic =>
                      dsimp only
                      refine ⟨fun hxyT => ?_, fun hxyF => ?_⟩
                      · have hxyAnd : wx = true ∧ wy = true := Bool.and_eq_true _ _ |>.mp hxyT
                        have hxLt : x < p384 := by
                          dsimp only [x]; rw [← hxVal]; exact hwx.mp hxyAnd.1
                        have hyLt : y < p384 := by
                          dsimp only [y]; rw [← hyVal]; exact hwy.mp hxyAnd.2
                        have hsArr : Eq (sBs.At pscalar) = array64 pscalar (decodeLimbs64 6 sBs) :=
                          eq_At_to_array64_n 6 (by decide) hs48
                        have hmWork : (affAny pout ⋆ array64 pscalar (decodeLimbs64 6 sBs) ⋆
                            affMem ppt x y ⋆ wsMem 22 (pout + 96#64) ⋆ R) m := by
                          have hws24 :
                              (wsMem 24 pout ⋆ (Eq (sBs.At pscalar) ⋆ Eq (ptBs.At ppt) ⋆ R)) m :=
                            sep_mono_left
                              (fun _ h => eq_At_to_wsMem 24 pout out0 ho1152 (by decide) h)
                              (by fperm hm)
                          rw [bssl_wsMem_24_split22, hsArr, hptSplit, hxEq, hyEq] at hws24
                          have hB : ((array64 ppt [x0, x1, x2, x3, x4, x5] ⋆
                              array64 (ppt + 48#64) [y0, y1, y2, y3, y4, y5]) ⋆
                              (affAny pout ⋆ array64 pscalar (decodeLimbs64 6 sBs) ⋆
                                wsMem 22 (pout + 96#64) ⋆ R)) m := by fperm hws24
                          have hAff := sep_mono_left (P' := affMem ppt x y)
                            (fun _ => Std.ExtHashMap.sep_mono
                              (P' := feMem ppt x) (Q' := feMem (ppt + 48#64) y)
                              (fun _ h1 => ⟨[x0, x1, x2, x3, x4, x5], rfl, hxVal, hxLt, h1⟩)
                              (fun _ h2 => ⟨[y0, y1, y2, y3, y4, y5], rfl, hyVal, hyLt, h2⟩)) hB
                          fperm hAff
                        have hmOnC : (affMem ppt x y ⋆ wsMem 6 (pout + 96#64) ⋆
                            (wsMem 16 (pout + 96#64 + 288#64) ⋆ affAny pout ⋆
                              array64 pscalar (decodeLimbs64 6 sBs) ⋆ R)) m := by
                          rw [bssl_wsMem_22_split6 (pout + 96#64)] at hmWork; fperm hmWork
                        sym =>
                          fstep
                          tactic =>
                            dsimp only
                            refine bssl_wp_ret1_call (P := fun r m1 =>
                                r = (if p384OnCurveB x y = true then 1#64 else 0#64) ∧
                                (affMem ppt x y ⋆ wsMem 6 (pout + 96#64) ⋆
                                  (wsMem 16 (pout + 96#64 + 288#64) ⋆ affAny pout ⋆
                                    array64 pscalar (decodeLimbs64 6 sBs) ⋆ R)) m1)
                              (hOnC _ m _ _ ⟨x, y, _, hmOnC, fun m1 hm1 => ⟨rfl, hm1⟩⟩)
                              fun onC m1 ⟨honC, hm1⟩ => ?_
                            subst honC
                            have hm1W : (affAny pout ⋆ array64 pscalar (decodeLimbs64 6 sBs) ⋆
                                affMem ppt x y ⋆ wsMem 22 (pout + 96#64) ⋆ R) m1 := by
                              rw [bssl_wsMem_22_split6 (pout + 96#64)]; fperm hm1
                            sym =>
                              fstep
                              tactic =>
                                dsimp only
                                refine ⟨fun honCT => ?_, fun honCF => ?_⟩
                                · have hOnCurve : p384OnCurveB x y = true := by
                                    cases hc : p384OnCurveB x y
                                    · exact absurd honCT (by simp [hc])
                                    · rfl
                                  refine bssl_callScalarValid hSV (decodeLimbs64_length 6 sBs)
                                    hm1W ?_
                                  rw [limbsVal_decodeLimbs64_48 hs48]
                                  let d := littleEndian sBs
                                  refine bssl_wp_ret1_call (P := fun r m3 =>
                                      let Qj := jacScalarMul (limbsVal (decodeLimbs64 6 sBs))
                                        (JacPt.ofAff (.pt x y))
                                      let p := p384ScalarMul (limbsVal (decodeLimbs64 6 sBs)) x y
                                      r = (if Qj.Z ≠ 0 then 1#64 else 0#64) ∧
                                      (affMem pout (if Qj.Z ≠ 0 then p.1 else 0)
                                        (if Qj.Z ≠ 0 then p.2 else 0) ⋆
                                        array64 pscalar (decodeLimbs64 6 sBs) ⋆ affMem ppt x y ⋆
                                        wsMem 22 (pout + 96#64) ⋆ R) m3)
                                    (hSM _ m1 _ _ ⟨decodeLimbs64 6 sBs, x, y, R,
                                      decodeLimbs64_length 6 _, hm1W,
                                      fun m3 hm3 => ⟨rfl, hm3⟩⟩)
                                    fun nonInf m3 ⟨hnonInf, hm3⟩ => ?_
                                  subst hnonInf
                                  rw [limbsVal_decodeLimbs64_48 hs48] at hm3 ⊢
                                  sym =>
                                    fstep
                                    tactic =>
                                      dsimp only
                                      let Qj := jacScalarMul d (JacPt.ofAff (.pt x y))
                                      let ox := (p384ScalarMul d x y).1
                                      let oy := (p384ScalarMul d x y).2
                                      let okBV : BitVec 64 :=
                                        (if p384ScalarValid d = true then 1#64 else 0#64) &&&
                                        (if Qj.Z ≠ 0 then 1#64 else 0#64)
                                      have hokEq : okBV =
                                          if p384ScalarValid d = true ∧ Qj.Z ≠ 0
                                          then 1#64 else 0#64 := by
                                        dsimp only [okBV]
                                        by_cases hd : p384ScalarValid d = true <;>
                                          by_cases hz : Qj.Z ≠ 0 <;> simp [hd, hz]
                                      have hm3Split : (feAny (pout + 96#64) ⋆
                                          (wsMem 21 (pout + 96#64 + 48#64) ⋆
                                           affMem pout (if Qj.Z ≠ 0 then ox else 0)
                                             (if Qj.Z ≠ 0 then oy else 0) ⋆
                                           array64 pscalar (decodeLimbs64 6 sBs) ⋆
                                           affMem ppt x y ⋆ R)) m3 := by
                                        rw [wsMem] at hm3; fperm hm3
                                      refine storeConst6K_step (v := 0) (by decide) p384_pos
                                        hm3Split fun _ hm => ?_
                                      rw [affMem_eq (p := pout)] at hm
                                      bssl_step_hm callSelectAliasB hSel
                                      sym =>
                                        fstep
                                        tactic =>
                                          dsimp only
                                          refine callSelectAliasB hSel (by fperm!)
                                            fun m4 hm4 => ?_
                                          have hmv : ∀ v : Nat,
                                              (if okBV = 0#64 then 0 else
                                                if Qj.Z ≠ 0 then v else 0) =
                                              (if p384ScalarValid d = true ∧ Qj.Z ≠ 0
                                                then v else 0) := fun v => by
                                            rw [hokEq]; by_cases hd : p384ScalarValid d = true <;>
                                              by_cases hz : Qj.Z ≠ 0 <;> simp [hd, hz]
                                          rw [hmv, hmv] at hm4
                                          have hm4Ws : (wsMem 22 (pout + 96#64) ⋆
                                              (affMem pout
                                                (if p384ScalarValid d = true ∧ Qj.Z ≠ 0
                                                  then ox else 0)
                                                (if p384ScalarValid d = true ∧ Qj.Z ≠ 0
                                                  then oy else 0) ⋆
                                               array64 pscalar (decodeLimbs64 6 sBs) ⋆
                                               affMem ppt x y ⋆ R)) m4 := by
                                            fsep_apply [feMem_to_feAny' (p := pout + 96#64)] at hm4
                                            rw [wsMem]; exact fperm% [affMem] hm4
                                          have hm4Eq := sep_mono_left
                                            (fun _ => wsMem_to_eq_At 22 (pout + 96#64) (by decide))
                                            hm4Ws
                                          obtain ⟨wsBs, hWs1⟩ := sep_ex_l.mp hm4Eq
                                          obtain ⟨hwsLen, hWs2⟩ := sep_pure_l.mp hWs1
                                          have hws1056 : wsBs.length = 1056 := hwsLen
                                          refine bssl_callMemzeroImm hZero hws1056 (by decide) hWs2
                                            fun m5 hm5 => ?_
                                          let rx :=
                                            if p384ScalarValid d = true ∧ Qj.Z ≠ 0 then ox else 0
                                          let ry :=
                                            if p384ScalarValid d = true ∧ Qj.Z ≠ 0 then oy else 0
                                          let head96 := decodeBytesAux rx 48 ++ decodeBytesAux ry 48
                                          have hHeadLen : head96.length = 96 := by
                                            simp [head96, decodeBytesAux_length]
                                          have hm5Out :
                                              (Eq ((head96 ++ List.replicate 1056 0).At pout) ⋆
                                               Eq (sBs.At pscalar) ⋆ Eq (ptBs.At ppt) ⋆ R) m5 := by
                                            have h1 := sep_mono_left (P' := Eq (head96.At pout))
                                              (fun _ => affMem_to_eq_At)
                                              (split1_fwd (A := affMem pout rx ry) hm5)
                                            have h2 := sep_mono_left (P' := Eq (ptBs.At ppt))
                                              (fun _ => bssl_affMem_back_96 hp96)
                                              (split1_fwd (A := affMem ppt x y) h1)
                                            rw [← hsArr] at h2
                                            have hsep := Mem.At_append_sep head96
                                              (List.replicate 1056 0) pout
                                              (by rw [hHeadLen, List.length_replicate]; decide)
                                            rw [hHeadLen] at hsep
                                            have h3 : ((Eq (head96.At pout) ⋆
                                                Eq ((List.replicate 1056 0).At (pout + 96#64))) ⋆
                                                (Eq (sBs.At pscalar) ⋆ Eq (ptBs.At ppt) ⋆ R))
                                                m5 := by
                                              rw [show (96 : BitVec 64) = 96#64 from rfl] at h2
                                              exact fperm% h2
                                            rw [← hsep] at h3; exact fperm% h3
                                          have hTake :
                                              (head96 ++ List.replicate 1056 0).take 96 =
                                                head96 := by
                                            rw [List.take_append_of_le_length
                                              (Nat.le_of_eq hHeadLen.symm),
                                              List.take_of_length_le (Nat.le_of_eq hHeadLen)]
                                          have hDrop : (head96 ++ List.replicate 1056 0).drop 96 =
                                              List.replicate 1056 0 := by
                                            rw [List.drop_append_of_le_length
                                              (Nat.le_of_eq hHeadLen.symm),
                                              List.drop_of_length_le (Nat.le_of_eq hHeadLen),
                                              List.nil_append]
                                          have hSpecEq : p384ScalarMulBytesChecked sBs ptBs =
                                              if p384ScalarValid d = true ∧ Qj.Z ≠ 0 then
                                                some (decodeBytesAux ox 48 ++ decodeBytesAux oy 48)
                                              else none := by
                                            unfold p384ScalarMulBytesChecked
                                            simp only [hs48, hp96, beq_self_eq_true, Bool.and_self,
                                              ↓reduceIte]
                                            change (match p384ScalarMulChecked d x y with
                                              | some (a, b) =>
                                                  some (decodeBytesAux a 48 ++ decodeBytesAux b 48)
                                              | none => none) = _
                                            by_cases hgood : p384ScalarValid d = true ∧ Qj.Z ≠ 0
                                            · have hsm : p384ScalarMulChecked d x y =
                                                  some (ox, oy) :=
                                                (p384ScalarMulChecked_eq_some_iff d x y ox oy).mpr
                                                  ⟨hgood.1, hOnCurve, hgood.2, rfl⟩
                                              simp [hgood, hsm]
                                            · have hsm : p384ScalarMulChecked d x y = none := by
                                                cases h : p384ScalarMulChecked d x y with
                                                | none => rfl
                                                | some p =>
                                                  have ⟨hd, _, hz, _⟩ :=
                                                    (p384ScalarMulChecked_eq_some_iff
                                                      d x y p.1 p.2).mp h
                                                  exact absurd ⟨hd, hz⟩ hgood
                                              simp [hgood, hsm]
                                          change Q (okBV, ()) m5
                                          rw [hokEq]
                                          by_cases hgood : p384ScalarValid d = true ∧ Qj.Z ≠ 0
                                          · rw [ite_eq_left_of_eq_true _ _ (eq_true hgood)]
                                              at hSpecEq ⊢
                                            have hheadGood : head96 =
                                                decodeBytesAux ox 48 ++ decodeBytesAux oy 48 := by
                                              simp [head96, rx, ry, hgood]
                                            refine hk 1#64 (head96 ++ List.replicate 1056 0) m5
                                              (by rw [List.length_append, hHeadLen,
                                                    List.length_replicate, ho1152]) (Or.inr rfl)
                                              ⟨fun _ => ⟨ho1152, by rw [hSpecEq, hTake, hheadGood]⟩,
                                               fun _ => rfl⟩
                                              (fun h => absurd h (by decide))
                                              (fun h => absurd h (by decide))
                                              (fun _ _ _ _ _ => hDrop) hm5Out
                                          · rw [ite_eq_right_of_eq_false _ _ (eq_false hgood)]
                                              at hSpecEq ⊢
                                            have hheadZero : head96 = List.replicate 96 0 := by
                                              dsimp only [head96, rx, ry]
                                              simp only [hgood, ↓reduceIte,
                                                bssl_decodeBytesAux_zero_48]
                                              exact bssl_replicate_add 48 48 0
                                            refine hk 0#64 (head96 ++ List.replicate 1056 0) m5
                                              (by rw [List.length_append, hHeadLen,
                                                    List.length_replicate, ho1152]) (Or.inl rfl)
                                              ⟨fun h => absurd h (by decide),
                                               fun ⟨_, hs⟩ => by rw [hSpecEq] at hs; cases hs⟩
                                              (fun _ _ => ⟨hSpecEq, by rw [hTake, hheadZero]⟩)
                                              (fun _ hne => absurd ho1152 hne)
                                              (fun _ _ _ _ _ => hDrop) hm5Out
                                · have hOffCurve : p384OnCurveB x y = false := by
                                    cases hc : p384OnCurveB x y
                                    · rfl
                                    · exact absurd honCF (by simp [hc])
                                  have hnone : p384ScalarMulBytesChecked sBs ptBs = none := by
                                    unfold p384ScalarMulBytesChecked p384ScalarMulChecked
                                    simp [hs48, hp96, show littleEndian (ptBs.take 48) = x from rfl,
                                      show littleEndian (ptBs.drop 48) = y from rfl, hOffCurve]
                                  have hm1Out : (wsMem 24 pout ⋆
                                      (Eq (sBs.At pscalar) ⋆ Eq (ptBs.At ppt) ⋆ R)) m1 := by
                                    have h2 := sep_mono_left (P' := Eq (ptBs.At ppt))
                                      (fun _ => bssl_affMem_back_96 hp96)
                                      (split1_fwd (A := affMem ppt x y) hm1W)
                                    rw [← hsArr] at h2; rw [bssl_wsMem_24_split22]
                                    exact fperm% h2
                                  have hm1Eq := sep_mono_left
                                    (fun _ => wsMem_to_eq_At 24 pout (by decide)) hm1Out
                                  obtain ⟨b1152, hb1⟩ := sep_ex_l.mp hm1Eq
                                  obtain ⟨hbLen, hb2⟩ := sep_pure_l.mp hb1
                                  have hb1152 : b1152.length = 1152 := hbLen
                                  refine bssl_callMemzeroImm hZero hb1152 (by decide) hb2
                                    fun m2 hm2 => ?_
                                  refine hk 0#64 (List.replicate 1152 0) m2
                                    (by rw [List.length_replicate, ho1152]) (Or.inl rfl)
                                    ⟨fun h => absurd h (by decide),
                                     fun ⟨_, hs⟩ => by rw [hnone] at hs; cases hs⟩
                                    (fun _ _ => ⟨hnone, by rw [List.take_replicate]; rfl⟩)
                                    (fun _ hne => absurd ho1152 hne)
                                    (fun _ _ _ _ _ => by rw [List.drop_replicate]) (by fperm hm2)
                      · have hNotRange : ¬ (x < p384 ∧ y < p384) := by
                          intro ⟨hxLt, hyLt⟩
                          have h1 : wx = true := hwx.mpr (by rw [hxVal]; exact hxLt)
                          have h2 : wy = true := hwy.mpr (by rw [hyVal]; exact hyLt)
                          simp [h1, h2] at hxyF
                        have hOff : p384OnCurveB x y = false := by
                          unfold p384OnCurveB; rw [decide_eq_false_iff_not]
                          intro ⟨hx, hy, _⟩; exact hNotRange ⟨hx, hy⟩
                        have hnone : p384ScalarMulBytesChecked sBs ptBs = none := by
                          unfold p384ScalarMulBytesChecked p384ScalarMulChecked
                          simp [hs48, hp96, show littleEndian (ptBs.take 48) = x from rfl,
                            show littleEndian (ptBs.drop 48) = y from rfl, hOff]
                        exact bssl_bytesChecked_zeroHead96 hZero ho1152 hnone
                          (fun h => hNotRange ⟨h.2.2.1, h.2.2.2⟩) hm hk
            · have hNotSP : ¬ (sBs.length = 48 ∧ ptBs.length = 96) := by
                intro ⟨hs48, hp96⟩
                have h1 : BitVec.ofNat 64 sBs.length = 48#64 :=
                  (bv64_ofNat_eq_iff hsLe (by decide)).mpr hs48
                have h2 : BitVec.ofNat 64 ptBs.length = 96#64 :=
                  (bv64_ofNat_eq_iff hptLe (by decide)).mpr hp96
                rw [h1, h2] at hspF; exact absurd hspF (by decide)
              have hnone : p384ScalarMulBytesChecked sBs ptBs = none := by
                unfold p384ScalarMulBytesChecked
                have hf : (sBs.length == 48 && ptBs.length == 96) = false := by
                  rw [Bool.and_eq_false_iff]; by_cases h1 : sBs.length = 48
                  · right; simp [show ptBs.length ≠ 96 from fun h2 => hNotSP ⟨h1, h2⟩]
                  · left; simp [h1]
                simp [hf]
              exact bssl_bytesChecked_zeroHead96 hZero ho1152 hnone
                (fun h => hNotSP ⟨h.1, h.2.1⟩) hm hk
      · have hoNe1152 : out0.length ≠ 1152 :=
          fun h => (beq_eq_false_iff_ne.mp hoNe) ((bv64_ofNat_eq_iff hoLe (by decide)).mpr h)
        exact hk 0#64 out0 m rfl (Or.inl rfl)
          ⟨fun h => absurd h (by decide), fun ⟨h, _⟩ => absurd h hoNe1152⟩
          (fun _ h => absurd h hoNe1152) (fun _ _ => rfl) (fun h => absurd h hoNe1152) (by fperm hm)

/-! ## 5. SEC1 Uncompressed ECDH (`p384_ecdh_sec1_ws` & `p384_ecdh_sec1`) -/

private theorem bssl_ecdhWs_zero48 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hZero : ∀ args m Q X, p384MemzeroSpec args m Q X →
      Γ "p384_memzero" [i64, i64] [] args m Q X)
    {pout pscalar ppeer ws : BitVec 64} {out0 sBs peerBs wsCur : List UInt8}
    {R : Mem 64 → Prop} (ho : out0.length = 48) (hws : wsCur.length = 1344)
    (hnone : p384EcdhSec1Spec sBs peerBs = none)
    (hm : (Eq (out0.At pout) ⋆ Eq (sBs.At pscalar) ⋆ Eq (peerBs.At ppeer) ⋆
      Eq (wsCur.At ws) ⋆ R) m)
    (hk : ∀ (rc : BitVec 64) (outBs ws1 : List UInt8) (m' : Mem 64),
      outBs.length = 48 → ws1.length = 1344 → (rc = 0#64 ∨ rc = 1#64) →
      (rc = 1#64 ↔ p384EcdhSec1Spec sBs peerBs = some outBs) →
      (rc = 0#64 → p384EcdhSec1Spec sBs peerBs = none ∧ outBs = List.replicate 48 0) →
      (Eq (outBs.At pout) ⋆ Eq (sBs.At pscalar) ⋆ Eq (peerBs.At ppeer) ⋆
        Eq (ws1.At ws) ⋆ R) m' → Q (rc, ()) m') :
    wp Γ Q X (.call (as := [i64, i64]) (bs := []) "p384_memzero" (.var pout, .imm 48#64, ())
      fun _ => .ret (.imm 0#64, ())) m := by
  refine bssl_callMemzeroImm hZero ho (by decide) hm fun m' hm' => ?_
  exact hk 0#64 (List.replicate 48 0) wsCur m' (by simp) hws (Or.inl rfl)
    ⟨fun h => absurd h (by decide), fun hs => by rw [hnone] at hs; cases hs⟩
    (fun _ => ⟨hnone, rfl⟩) (by fperm hm')

/-- Functional WP correctness for SEC1 uncompressed ECDH worker `p384_ecdh_sec1_ws`. -/
public theorem p384EcdhSec1Ws_correct (Γ : Env)
    (hSel : ∀ args m Q X, p384SelectznzSpec args m Q X →
      Γ "p384_selectznz" [i64, i64, i64, i64] [] args m Q X)
    (hOnC : ∀ args m Q X, p384PointOnCurveSpec args m Q X →
      Γ "p384_point_on_curve" [i64, i64] [i64] args m Q X)
    (hSV : ∀ args m Q X, p384ScalarValidSpec args m Q X →
      Γ "p384_scalar_valid" [i64] [i64] args m Q X)
    (hSwap : ∀ args m Q X, p384Be48SwapSpec args m Q X →
      Γ "p384_be48_swap" [i64, i64] [] args m Q X)
    (hZero : ∀ args m Q X, p384MemzeroSpec args m Q X →
      Γ "p384_memzero" [i64, i64] [] args m Q X)
    (hSM : ∀ args m Q X, p384ScalarmultCheckedSpec args m Q X →
      Γ "p384_scalarmult_checked" [i64, i64, i64, i64] [i64] args m Q X) :
    ∀ args m Q X, p384EcdhSec1WsSpec args m Q X →
      Func.spec Γ p384EcdhSec1WsBody args m Q X := by
  rintro ⟨pout, pscalar, ppeer, ws, ⟨⟩⟩ m Q X
    ⟨out0, sBs, peerBs, ws0, R, ho48, hs48, hp97, hws1344, hm, hk⟩
  dsimp only [Func.spec, Func.wp, p384EcdhSec1WsBody]
  have h0p : 0 < peerBs.length := hp97.symm ▸ by decide
  have hloadTag : loadVal m i8 ppeer = some (BitVec.ofNat 8 (peerBs[0]'h0p).toNat) := by
    have h := loadu8_At (i := 0) (base := ppeer) (bs := peerBs) h0p (hp97.symm ▸ by decide)
      (split1_fwd (A := Eq (peerBs.At ppeer)) hm)
    simpa using h
  refine ⟨BitVec.ofNat 8 (peerBs[0]'h0p).toNat, hloadTag, ?_⟩
  sym =>
    fstep
    tactic =>
      dsimp only
      refine ⟨fun htagT => ?_, fun htagF => ?_⟩
      · have htag04 : peerBs[0]'h0p = 0x04 :=
          (bssl_u8_bv8_eq_4_iff _).mp (beq_iff_eq.mp htagT)
        have htagOpt : peerBs[0]? = some 0x04 := by
          rw [List.getElem?_eq_getElem h0p, htag04]
        have hPeerSplit := bssl_eq_At_97_split (p := ppeer) hp97
        let pxBE := (peerBs.drop 1).take 48
        let pyBE := peerBs.drop 49
        have hpxLen : pxBE.length = 48 := by simp [pxBE, hp97]
        have hpyLen : pyBE.length = 48 := by simp [pyBE, hp97]
        have hmWs28 : (wsMem 22 ws ⋆ feAny (ws + 1056#64) ⋆ feAny (ws + 1104#64) ⋆
            feAny (ws + 1152#64) ⋆ feAny (ws + 1200#64) ⋆ feAny (ws + 1248#64) ⋆
            feAny (ws + 1296#64) ⋆
            (Eq (out0.At pout) ⋆ Eq (sBs.At pscalar) ⋆ Eq (peerBs.At ppeer) ⋆ R)) m := by
          have h1 := sep_mono_left (P' := wsMem 28 ws)
            (fun _ => eq_At_to_wsMem 28 ws ws0 hws1344 (by decide))
            (split1_fwd (A := Eq (ws0.At ws)) hm)
          rw [bssl_wsMem_28_eq] at h1; exact fperm% h1
        rw [hPeerSplit] at hmWs28
        sym =>
          fstep; fstep; fstep; fstep
          tactic =>
            dsimp only
            refine bssl_callBe48SwapFromFeAny hSwap hpxLen hmWs28 fun m1 hm1 => ?_
            refine bssl_callBe48SwapFromFeAny hSwap hpyLen hm1 fun m2 hm2 => ?_
            have hm2Peer :
                (Eq (pxBE.reverse.At (ws + 1056#64)) ⋆ Eq (pyBE.reverse.At (ws + 1104#64)) ⋆
                 Eq (peerBs.At ppeer) ⋆ wsMem 22 ws ⋆ feAny (ws + 1152#64) ⋆ feAny (ws + 1200#64) ⋆
                 feAny (ws + 1248#64) ⋆ feAny (ws + 1296#64) ⋆ Eq (out0.At pout) ⋆
                 Eq (sBs.At pscalar) ⋆ R) m2 := by
              have hBack : ((Eq ([peerBs[0]'h0p].At ppeer) ⋆
                  Eq (pxBE.At (ppeer + 1#64)) ⋆ Eq (pyBE.At (ppeer + 49#64))) ⋆
                  (Eq (pxBE.reverse.At (ws + 1056#64)) ⋆ Eq (pyBE.reverse.At (ws + 1104#64)) ⋆
                    wsMem 22 ws ⋆ feAny (ws + 1152#64) ⋆ feAny (ws + 1200#64) ⋆
                    feAny (ws + 1248#64) ⋆ feAny (ws + 1296#64) ⋆ Eq (out0.At pout) ⋆
                    Eq (sBs.At pscalar) ⋆ R)) m2 :=
                fperm% hm2
              rw [← hPeerSplit] at hBack; exact fperm% hBack
            have hAtX := eq_At_to_array64_n (p := ws + 1056#64) 6 (by decide)
              (by simp [hpxLen] : pxBE.reverse.length = 48)
            have hAtY := eq_At_to_array64_n (p := ws + 1104#64) 6 (by decide)
              (by simp [hpyLen] : pyBE.reverse.length = 48)
            obtain ⟨x0, x1, x2, x3, x4, x5, hxEq⟩ :=
              list6_bv_eq (decodeLimbs64_length 6 pxBE.reverse)
            obtain ⟨y0, y1, y2, y3, y4, y5, hyEq⟩ :=
              list6_bv_eq (decodeLimbs64_length 6 pyBE.reverse)
            have hxVal : limbsVal [x0, x1, x2, x3, x4, x5] = bigEndian48 pxBE := by
              rw [← hxEq]; exact limbsVal_decodeLimbs64_48 (by simp [hpxLen])
            have hyVal : limbsVal [y0, y1, y2, y3, y4, y5] = bigEndian48 pyBE := by
              rw [← hyEq]; exact limbsVal_decodeLimbs64_48 (by simp [hpyLen])
            rw [hAtX, hAtY, hxEq, hyEq] at hm2Peer
            refine load6K_spec x0 x1 x2 x3 x4 x5
              (split1_fwd (A := array64 (ws + 1056#64) [x0, x1, x2, x3, x4, x5]) hm2Peer) ?_
            refine ltP384EccK_spec x0 x1 x2 x3 x4 x5 _ fun wx hwx => ?_
            refine load6K_spec y0 y1 y2 y3 y4 y5
              (split1_fwd (A := array64 (ws + 1104#64) [y0, y1, y2, y3, y4, y5]) hm2Peer) ?_
            refine ltP384EccK_spec y0 y1 y2 y3 y4 y5 _ fun wy hwy => ?_
            let x := bigEndian48 pxBE
            let y := bigEndian48 pyBE
            have h1104 : (ws + 1056#64) + 48#64 = ws + 1104#64 := by rw [BitVec.add_assoc]; rfl
            have h1248 : (ws + 1200#64) + 48#64 = ws + 1248#64 := by rw [BitVec.add_assoc]; rfl
            sym =>
              fstep
              tactic =>
                dsimp only
                refine ⟨fun hxyT => ?_, fun hxyF => ?_⟩
                · have hxyAnd : wx = true ∧ wy = true := Bool.and_eq_true _ _ |>.mp hxyT
                  have hxLt : x < p384 := by dsimp only [x]; rw [← hxVal]; exact hwx.mp hxyAnd.1
                  have hyLt : y < p384 := by dsimp only [y]; rw [← hyVal]; exact hwy.mp hxyAnd.2
                  have hmAff : (affMem (ws + 1056#64) x y ⋆ wsMem 22 ws ⋆
                      feAny (ws + 1152#64) ⋆ feAny (ws + 1200#64) ⋆ feAny (ws + 1248#64) ⋆
                      feAny (ws + 1296#64) ⋆ Eq (out0.At pout) ⋆ Eq (sBs.At pscalar) ⋆
                      Eq (peerBs.At ppeer) ⋆ R) m2 := by
                    rw [affMem_eq, h1104]
                    have h1 := feMem_intro (m := m2) (p := ws + 1056#64) rfl hxVal hxLt
                      (R := array64 (ws + 1104#64) [y0, y1, y2, y3, y4, y5] ⋆ Eq (peerBs.At ppeer) ⋆
                        wsMem 22 ws ⋆ feAny (ws + 1152#64) ⋆ feAny (ws + 1200#64) ⋆
                        feAny (ws + 1248#64) ⋆ feAny (ws + 1296#64) ⋆ Eq (out0.At pout) ⋆
                        Eq (sBs.At pscalar) ⋆ R) (by fperm hm2Peer)
                    have h2 := feMem_intro (m := m2) (p := ws + 1104#64) rfl hyVal hyLt
                      (R := feMem (ws + 1056#64) x ⋆ Eq (peerBs.At ppeer) ⋆
                        wsMem 22 ws ⋆ feAny (ws + 1152#64) ⋆ feAny (ws + 1200#64) ⋆
                        feAny (ws + 1248#64) ⋆ feAny (ws + 1296#64) ⋆ Eq (out0.At pout) ⋆
                        Eq (sBs.At pscalar) ⋆ R) (by fperm h1)
                    fperm h2
                  have hmOnC : (affMem (ws + 1056#64) x y ⋆ wsMem 6 ws ⋆
                      (wsMem 16 (ws + 288#64) ⋆ feAny (ws + 1152#64) ⋆ feAny (ws + 1200#64) ⋆
                        feAny (ws + 1248#64) ⋆ feAny (ws + 1296#64) ⋆ Eq (out0.At pout) ⋆
                        Eq (sBs.At pscalar) ⋆ Eq (peerBs.At ppeer) ⋆ R)) m2 := by
                    rw [bssl_wsMem_22_split6 ws] at hmAff; fperm hmAff
                  refine bssl_wp_ret1_call (P := fun r m3 =>
                      r = (if p384OnCurveB x y = true then 1#64 else 0#64) ∧
                      (affMem (ws + 1056#64) x y ⋆ wsMem 6 ws ⋆
                        (wsMem 16 (ws + 288#64) ⋆ feAny (ws + 1152#64) ⋆ feAny (ws + 1200#64) ⋆
                          feAny (ws + 1248#64) ⋆ feAny (ws + 1296#64) ⋆ Eq (out0.At pout) ⋆
                          Eq (sBs.At pscalar) ⋆ Eq (peerBs.At ppeer) ⋆ R)) m3)
                    (hOnC _ m2 _ _ ⟨x, y, _, hmOnC, fun m3 hm3 => ⟨rfl, hm3⟩⟩)
                    fun onC m3 ⟨honC, hm3⟩ => ?_
                  subst honC
                  have hm3Aff : (affMem (ws + 1056#64) x y ⋆ wsMem 22 ws ⋆
                      feAny (ws + 1152#64) ⋆ feAny (ws + 1200#64) ⋆ feAny (ws + 1248#64) ⋆
                      feAny (ws + 1296#64) ⋆ Eq (out0.At pout) ⋆ Eq (sBs.At pscalar) ⋆
                      Eq (peerBs.At ppeer) ⋆ R) m3 := by
                    rw [bssl_wsMem_22_split6 ws]; fperm hm3
                  sym =>
                    fstep
                    tactic =>
                      dsimp only
                      refine ⟨fun honCT => ?_, fun honCF => ?_⟩
                      · have hOnCurve : p384OnCurveB x y = true := by
                          cases hc : p384OnCurveB x y
                          · exact absurd honCT (by simp [hc])
                          · rfl
                        have hSec1Dec : sec1DecodeUncompressed peerBs = some (x, y) := by
                          unfold sec1DecodeUncompressed
                          simp only [hp97, htagOpt, beq_self_eq_true, Bool.and_self, ↓reduceIte]
                          change (if p384OnCurveB x y = true then some (x, y) else none) =
                            some (x, y)
                          simp only [hOnCurve, ↓reduceIte]
                        sym =>
                          fstep; fstep; fstep; fstep
                          tactic =>
                            dsimp only
                            refine bssl_callBe48SwapFromFeAny hSwap hs48 hm3Aff fun m4 hm4 => ?_
                            have hAtD := eq_At_to_array64_n (p := ws + 1152#64) 6 (by decide)
                              (by simp [hs48] : sBs.reverse.length = 48)
                            have hdVal : limbsVal (decodeLimbs64 6 sBs.reverse) = bigEndian48 sBs :=
                              limbsVal_decodeLimbs64_48 (by simp [hs48])
                            rw [show (1152 : BitVec 64) = 1152#64 from rfl] at hm4
                            rw [hAtD] at hm4
                            refine bssl_callScalarValid hSV (decodeLimbs64_length 6 sBs.reverse)
                              hm4 ?_
                            rw [hdVal]
                            let d := bigEndian48 sBs
                            have hmSM :
                                (affAny (ws + 1200#64) ⋆
                                 array64 (ws + 1152#64) (decodeLimbs64 6 sBs.reverse) ⋆
                                 affMem (ws + 1056#64) x y ⋆ wsMem 22 ws ⋆
                                 (feAny (ws + 1296#64) ⋆ Eq (out0.At pout) ⋆ Eq (sBs.At pscalar) ⋆
                                   Eq (peerBs.At ppeer) ⋆ R)) m4 := by
                              rw [affAny_eq, h1248]; fperm hm4
                            refine bssl_wp_ret1_call (P := fun r m5 =>
                                let Qj := jacScalarMul (limbsVal (decodeLimbs64 6 sBs.reverse))
                                  (JacPt.ofAff (.pt x y))
                                let p := p384ScalarMul (limbsVal (decodeLimbs64 6 sBs.reverse)) x y
                                r = (if Qj.Z ≠ 0 then 1#64 else 0#64) ∧
                                (affMem (ws + 1200#64) (if Qj.Z ≠ 0 then p.1 else 0)
                                  (if Qj.Z ≠ 0 then p.2 else 0) ⋆
                                  array64 (ws + 1152#64) (decodeLimbs64 6 sBs.reverse) ⋆
                                  affMem (ws + 1056#64) x y ⋆ wsMem 22 ws ⋆
                                  (feAny (ws + 1296#64) ⋆ Eq (out0.At pout) ⋆ Eq (sBs.At pscalar) ⋆
                                    Eq (peerBs.At ppeer) ⋆ R)) m5)
                              (hSM _ m4 _ _ ⟨decodeLimbs64 6 sBs.reverse, x, y, _,
                                decodeLimbs64_length 6 _, hmSM, fun m5 hm5 => ⟨rfl, hm5⟩⟩)
                              fun nonInf m5 ⟨hnonInf, hm5⟩ => ?_
                            subst hnonInf; rw [hdVal] at hm5 ⊢
                            sym =>
                              fstep
                              tactic =>
                                dsimp only
                                let Qj := jacScalarMul d (JacPt.ofAff (.pt x y))
                                let ox := (p384ScalarMul d x y).1
                                let oy := (p384ScalarMul d x y).2
                                let rx := if Qj.Z ≠ 0 then ox else 0
                                let okBV : BitVec 64 :=
                                  (if p384ScalarValid d = true then 1#64 else 0#64) &&&
                                  (if Qj.Z ≠ 0 then 1#64 else 0#64)
                                have hokEq : okBV =
                                    if p384ScalarValid d = true ∧ Qj.Z ≠ 0
                                    then 1#64 else 0#64 := by
                                  dsimp only [okBV]
                                  by_cases hd : p384ScalarValid d = true <;>
                                    by_cases hz : Qj.Z ≠ 0 <;> simp [hd, hz]
                                have hm5Swap :
                                    (Eq ((decodeBytesAux
                                      (if Qj.Z ≠ 0 then oy else 0) 48).At (ws + 1248#64)) ⋆
                                     Eq ((decodeBytesAux rx 48).At (ws + 1200#64)) ⋆
                                     feAny (ws + 1296#64) ⋆
                                     array64 (ws + 1152#64) (decodeLimbs64 6 sBs.reverse) ⋆
                                     affMem (ws + 1056#64) x y ⋆ wsMem 22 ws ⋆ Eq (out0.At pout) ⋆
                                     Eq (sBs.At pscalar) ⋆ Eq (peerBs.At ppeer) ⋆ R) m5 := by
                                  rw [affMem_eq, h1248] at hm5
                                  have h1 := sep_mono_left
                                    (P' := Eq ((decodeBytesAux rx 48).At (ws + 1200#64)))
                                    (fun _ => feMem_to_eq_At)
                                    (split1_fwd (A := feMem (ws + 1200#64) rx) hm5)
                                  have h2 := sep_mono_left
                                    (P' := Eq ((decodeBytesAux
                                      (if Qj.Z ≠ 0 then oy else 0) 48).At (ws + 1248#64)))
                                    (fun _ => feMem_to_eq_At)
                                    (split1_fwd
                                      (A := feMem (ws + 1248#64) (if Qj.Z ≠ 0 then oy else 0)) h1)
                                  exact fperm% h2
                                refine bssl_callBe48SwapDisj hSwap
                                  (oldDst := decodeBytesAux (if Qj.Z ≠ 0 then oy else 0) 48)
                                  (srcBs := decodeBytesAux rx 48) (decodeBytesAux_length _ 48)
                                  (decodeBytesAux_length _ 48) hm5Swap fun m6 hm6 => ?_
                                refine bssl_storeZero6K_bytes hm6 fun m7 hm7 => ?_
                                have hXbeLen : (decodeBytesAux rx 48).reverse.length = 48 := by
                                  simp [decodeBytesAux_length]
                                refine bssl_callSelectBytesDisj hSel ho48
                                  (aBs := List.replicate 48 0) List.length_replicate hXbeLen hm7
                                  fun m8 hm8 => ?_
                                have hm8Ws28 : (wsMem 28 ws ⋆
                                    (Eq ((if okBV = 0#64 then List.replicate 48 0
                                      else (decodeBytesAux rx 48).reverse).At pout) ⋆
                                     Eq (sBs.At pscalar) ⋆ Eq (peerBs.At ppeer) ⋆ R)) m8 := by
                                  rw [bssl_wsMem_28_eq]
                                  have h1 := sep_mono_left (P' := feAny (ws + 1296#64))
                                    (fun _ => eq_At_to_feAny (by simp))
                                    (split1_fwd
                                      (A := Eq ((List.replicate 48 0).At (ws + 1296#64))) hm8)
                                  have h2 := sep_mono_left (P' := feAny (ws + 1248#64))
                                    (fun _ => eq_At_to_feAny hXbeLen)
                                    (split1_fwd
                                      (A := Eq ((decodeBytesAux rx 48).reverse.At (ws + 1248#64)))
                                      h1)
                                  have h3 := sep_mono_left (P' := feAny (ws + 1200#64))
                                    (fun _ => eq_At_to_feAny (decodeBytesAux_length rx 48))
                                    (split1_fwd
                                      (A := Eq ((decodeBytesAux rx 48).At (ws + 1200#64))) h2)
                                  have h4 := feAny_intro (decodeLimbs64_length 6 sBs.reverse)
                                    (split1_fwd
                                      (A := array64 (ws + 1152#64) (decodeLimbs64 6 sBs.reverse))
                                      h3)
                                  rw [affMem_eq, h1104] at h4
                                  fsep_apply [feMem_to_feAny' (p := ws + 1056#64),
                                    feMem_to_feAny' (p := ws + 1104#64)] at h4
                                  exact fperm% h4
                                have hm8WsEq := sep_mono_left
                                  (fun _ => wsMem_to_eq_At 28 ws (by decide)) hm8Ws28
                                obtain ⟨ws1, hWs1⟩ := sep_ex_l.mp hm8WsEq
                                obtain ⟨hws1Len, hWs2⟩ := sep_pure_l.mp hWs1
                                have hSpecEq : p384EcdhSec1Spec sBs peerBs =
                                    if p384ScalarValid d = true ∧ Qj.Z ≠ 0
                                    then some (encodeBE48 ox) else none := by
                                  unfold p384EcdhSec1Spec
                                  simp only [hs48, beq_self_eq_true, ↓reduceIte, hSec1Dec]
                                  change (match p384ScalarMulChecked d x y with
                                    | some (a, _) => some (encodeBE48 a) | none => none) = _
                                  by_cases hgood : p384ScalarValid d = true ∧ Qj.Z ≠ 0
                                  · have hsm : p384ScalarMulChecked d x y = some (ox, oy) :=
                                      (p384ScalarMulChecked_eq_some_iff d x y ox oy).mpr
                                        ⟨hgood.1, hOnCurve, hgood.2, rfl⟩
                                    simp [hgood, hsm]
                                  · have hsm : p384ScalarMulChecked d x y = none := by
                                      cases h : p384ScalarMulChecked d x y with
                                      | none => rfl
                                      | some p =>
                                        have ⟨hd, _, hz, _⟩ :=
                                          (p384ScalarMulChecked_eq_some_iff d x y p.1 p.2).mp h
                                        exact absurd ⟨hd, hz⟩ hgood
                                    simp [hgood, hsm]
                                change Q (okBV, ()) m8
                                rw [hokEq] at hWs2 ⊢
                                by_cases hgood : p384ScalarValid d = true ∧ Qj.Z ≠ 0
                                · rw [ite_eq_left_of_eq_true _ _ (eq_true hgood)]
                                    at hSpecEq hWs2 ⊢
                                  have hrx : (decodeBytesAux rx 48).reverse = encodeBE48 ox := by
                                    simp [rx, hgood, encodeBE48]
                                  rw [show (if (1#64 : BitVec 64) = 0#64 then List.replicate 48 0
                                    else (decodeBytesAux rx 48).reverse) = encodeBE48 ox
                                    by simp [hrx]] at hWs2
                                  exact hk 1#64 (encodeBE48 ox) ws1 m8 (encodeBE48_length ox)
                                    hws1Len (Or.inr rfl) ⟨fun _ => hSpecEq, fun _ => rfl⟩
                                    (fun h => absurd h (by decide)) (by fperm hWs2)
                                · rw [ite_eq_right_of_eq_false _ _ (eq_false hgood)]
                                    at hSpecEq hWs2 ⊢
                                  exact hk 0#64 (List.replicate 48 0) ws1 m8 (by simp) hws1Len
                                    (Or.inl rfl)
                                    ⟨fun h => absurd h (by decide),
                                     fun hs => by rw [hSpecEq] at hs; cases hs⟩
                                    (fun _ => ⟨hSpecEq, rfl⟩) (by fperm hWs2)
                      · have hOffCurve : p384OnCurveB x y = false := by
                          cases hc : p384OnCurveB x y
                          · rfl
                          · exact absurd honCF (by simp [hc])
                        have hnone : p384EcdhSec1Spec sBs peerBs = none := by
                          have hDec : sec1DecodeUncompressed peerBs = none := by
                            unfold sec1DecodeUncompressed
                            simp only [hp97, htagOpt, beq_self_eq_true, Bool.and_self, ↓reduceIte]
                            change (if p384OnCurveB x y = true then some (x, y) else none) = none
                            simp only [hOffCurve, Bool.false_eq_true, ↓reduceIte]
                          unfold p384EcdhSec1Spec
                          simp only [hs48, beq_self_eq_true, ↓reduceIte, hDec]
                        have hm3Ws : (wsMem 28 ws ⋆ (Eq (out0.At pout) ⋆ Eq (sBs.At pscalar) ⋆
                            Eq (peerBs.At ppeer) ⋆ R)) m3 := by
                          rw [bssl_wsMem_28_eq]; rw [affMem_eq, h1104] at hm3Aff
                          fsep_apply [feMem_to_feAny' (p := ws + 1056#64),
                            feMem_to_feAny' (p := ws + 1104#64)] at hm3Aff
                          exact fperm% hm3Aff
                        have hm3Eq := sep_mono_left
                          (fun _ => wsMem_to_eq_At 28 ws (by decide)) hm3Ws
                        obtain ⟨wsCur, h1⟩ := sep_ex_l.mp hm3Eq
                        obtain ⟨hwsLen, h2⟩ := sep_pure_l.mp h1
                        exact bssl_ecdhWs_zero48 hZero ho48 hwsLen hnone (by fperm h2) hk
                · have hNotRange : ¬ (x < p384 ∧ y < p384) := by
                    intro ⟨hxLt, hyLt⟩
                    have h1 : wx = true := hwx.mpr (by rw [hxVal]; exact hxLt)
                    have h2 : wy = true := hwy.mpr (by rw [hyVal]; exact hyLt)
                    simp [h1, h2] at hxyF
                  have hOff : p384OnCurveB x y = false := by
                    unfold p384OnCurveB; rw [decide_eq_false_iff_not]
                    intro ⟨hx, hy, _⟩; exact hNotRange ⟨hx, hy⟩
                  have hnone : p384EcdhSec1Spec sBs peerBs = none := by
                    have hDec : sec1DecodeUncompressed peerBs = none := by
                      unfold sec1DecodeUncompressed
                      simp only [hp97, htagOpt, beq_self_eq_true, Bool.and_self, ↓reduceIte]
                      change (if p384OnCurveB x y = true then some (x, y) else none) = none
                      simp only [hOff, Bool.false_eq_true, ↓reduceIte]
                    unfold p384EcdhSec1Spec
                    simp only [hs48, beq_self_eq_true, ↓reduceIte, hDec]
                  have hm2Ws : (wsMem 28 ws ⋆ (Eq (out0.At pout) ⋆ Eq (sBs.At pscalar) ⋆
                      Eq (peerBs.At ppeer) ⋆ R)) m2 := by
                    rw [bssl_wsMem_28_eq]
                    have h1 := feAny_intro (p := ws + 1056#64) rfl
                      (split1_fwd (A := array64 (ws + 1056#64) [x0, x1, x2, x3, x4, x5]) hm2Peer)
                    have h2 := feAny_intro (p := ws + 1104#64) rfl
                      (split1_fwd (A := array64 (ws + 1104#64) [y0, y1, y2, y3, y4, y5]) h1)
                    fperm h2
                  have hm2Eq := sep_mono_left
                    (fun _ => wsMem_to_eq_At 28 ws (by decide)) hm2Ws
                  obtain ⟨wsCur, h1⟩ := sep_ex_l.mp hm2Eq
                  obtain ⟨hwsLen, h2⟩ := sep_pure_l.mp h1
                  exact bssl_ecdhWs_zero48 hZero ho48 hwsLen hnone (by fperm h2) hk
      · have htagNe : peerBs[0]'h0p ≠ 0x04 :=
          fun h => (beq_eq_false_iff_ne.mp htagF) ((bssl_u8_bv8_eq_4_iff _).mpr h)
        have hnone : p384EcdhSec1Spec sBs peerBs = none := by
          unfold p384EcdhSec1Spec sec1DecodeUncompressed
          rw [List.getElem?_eq_getElem h0p]; simp [htagNe]
        exact bssl_ecdhWs_zero48 hZero ho48 hws1344 hnone hm hk

/-- Functional WP correctness for exported 6-arg `p384_ecdh_sec1` (`Expr.stackalloc 1344 16`). -/
public theorem p384EcdhSec1_correct (Γ : Env)
    (hZero : ∀ args m Q X, p384MemzeroSpec args m Q X →
      Γ "p384_memzero" [i64, i64] [] args m Q X)
    (hWs : ∀ args m Q X, p384EcdhSec1WsSpec args m Q X →
      Γ "p384_ecdh_sec1_ws" [i64, i64, i64, i64] [i64] args m Q X) :
    ∀ args m Q X, p384EcdhSec1Spec_wp args m Q X →
      Func.spec Γ p384EcdhSec1Body args m Q X := by
  rintro ⟨pscalar, slen, ppeer, plen, pout, olen, ⟨⟩⟩ m Q X
    ⟨sBs, peerBs, out0, R, hsLe, hpLe, hoLe, hm, rfl, rfl, rfl, hk⟩
  dsimp only [Func.spec, Func.wp, p384EcdhSec1Body]
  sym =>
    fstep
    tactic =>
      dsimp only
      refine ⟨fun hoEq => ?_, fun hoNe => ?_⟩
      · have ho48 : out0.length = 48 :=
          (bv64_ofNat_eq_iff hoLe (by decide)).mp (beq_iff_eq.mp hoEq)
        sym =>
          fstep; fstep; fstep
          tactic =>
            dsimp only
            refine ⟨fun hspT => ?_, fun hspF => ?_⟩
            · have hspAnd :
                  BitVec.ofNat 64 sBs.length = 48#64 ∧ BitVec.ofNat 64 peerBs.length = 97#64 := by
                change (BitVec.ofNat 64 sBs.length == 48#64 &&
                  BitVec.ofNat 64 peerBs.length == 97#64) = true at hspT
                simpa only [Bool.and_eq_true, beq_iff_eq] using hspT
              have hs48 : sBs.length = 48 := (bv64_ofNat_eq_iff hsLe (by decide)).mp hspAnd.1
              have hp97 : peerBs.length = 97 := (bv64_ofNat_eq_iff hpLe (by decide)).mp hspAnd.2
              dsimp only [ecdhStackAlloc1344K]
              refine ⟨⟨by decide, by decide, by decide⟩,
                fun pws ws0 _ hws1344 m_all hm_all done hdone => ?_⟩
              have hmAll := bssl_sep_bytes_lift hm hm_all
              refine bssl_wp_ret1_call (P := fun rc m1 =>
                  ∃ (outBs ws1 : List UInt8), outBs.length = 48 ∧ ws1.length = 1344 ∧
                    (rc = 0#64 ∨ rc = 1#64) ∧
                    (rc = 1#64 ↔ p384EcdhSec1Spec sBs peerBs = some outBs) ∧
                    (rc = 0#64 → p384EcdhSec1Spec sBs peerBs = none ∧ outBs = List.replicate 48 0) ∧
                    (Eq (outBs.At pout) ⋆ Eq (sBs.At pscalar) ⋆ Eq (peerBs.At ppeer) ⋆
                      Eq (ws1.At pws) ⋆ R) m1)
                ?_ fun rc m1 ⟨outBs, ws1, ho1, hws1, h01, h1, h0, hm1⟩ => ?_
              · exact hWs (pout, pscalar, ppeer, pws, ()) m_all _ _
                  ⟨out0, sBs, peerBs, ws0, R, ho48, hs48, hp97, hws1344, by fperm hmAll,
                    fun rc outBs ws1 m1 ho1 hws1 h01 h1 h0 hm1 =>
                      ⟨outBs, ws1, ho1, hws1, h01, h1, h0, hm1⟩⟩
              refine bssl_callMemzeroImm hZero hws1 (by decide) hm1 fun m2 hm2 => ?_
              obtain ⟨m', hsep, hm'⟩ := bssl_bytes_reclaim_region (n := 1344)
                (List.length_replicate : (List.replicate 1344 (0 : UInt8)).length = 1344) hm2
              refine hdone (rc, ()) m2 ⟨m', hsep, ?_⟩
              exact hk rc outBs m' (ho1.trans ho48.symm) h01
                ⟨fun h => ⟨ho48, h1.mp h⟩, fun ⟨_, hs⟩ => h1.mpr hs⟩
                (fun h _ => h0 h) (fun _ hne => absurd ho48 hne) (by fperm hm')
            · have hNotSP : ¬ (sBs.length = 48 ∧ peerBs.length = 97) := by
                intro ⟨hs48, hp97⟩
                have h1 : BitVec.ofNat 64 sBs.length = 48#64 :=
                  (bv64_ofNat_eq_iff hsLe (by decide)).mpr hs48
                have h2 : BitVec.ofNat 64 peerBs.length = 97#64 :=
                  (bv64_ofNat_eq_iff hpLe (by decide)).mpr hp97
                rw [h1, h2] at hspF; exact absurd hspF (by decide)
              have hnone : p384EcdhSec1Spec sBs peerBs = none := by
                unfold p384EcdhSec1Spec sec1DecodeUncompressed
                by_cases h1 : sBs.length = 48
                · have h2 : peerBs.length ≠ 97 := fun h => hNotSP ⟨h1, h⟩; simp [h1, h2]
                · simp [h1]
              refine bssl_callMemzeroImm hZero ho48 (by decide) hm fun m' hm' => ?_
              exact hk 0#64 (List.replicate 48 0) m' (by simp [ho48]) (Or.inl rfl)
                ⟨fun h => absurd h (by decide), fun ⟨_, hs⟩ => by rw [hnone] at hs; cases hs⟩
                (fun _ _ => ⟨hnone, rfl⟩) (fun _ hne => absurd ho48 hne) (by fperm hm')
      · have hoNe48 : out0.length ≠ 48 :=
          fun h => (beq_eq_false_iff_ne.mp hoNe) ((bv64_ofNat_eq_iff hoLe (by decide)).mpr h)
        exact hk 0#64 out0 m rfl (Or.inl rfl)
          ⟨fun h => absurd h (by decide), fun ⟨h, _⟩ => absurd h hoNe48⟩
          (fun _ h => absurd h hoNe48) (fun _ _ => rfl) (by fperm hm)

/-! ## 6. SEC1 Uncompressed Keygen (`p384_keygen_sec1_ws` & `p384_keygen_sec1`) -/

/-- Functional WP correctness for SEC1 uncompressed keygen worker `p384_keygen_sec1_ws`. -/
public theorem p384KeygenSec1Ws_correct (Γ : Env)
    (hSel : ∀ args m Q X, p384SelectznzSpec args m Q X →
      Γ "p384_selectznz" [i64, i64, i64, i64] [] args m Q X)
    (hSV : ∀ args m Q X, p384ScalarValidSpec args m Q X →
      Γ "p384_scalar_valid" [i64] [i64] args m Q X)
    (hSwap : ∀ args m Q X, p384Be48SwapSpec args m Q X →
      Γ "p384_be48_swap" [i64, i64] [] args m Q X)
    (hSM : ∀ args m Q X, p384ScalarmultCheckedSpec args m Q X →
      Γ "p384_scalarmult_checked" [i64, i64, i64, i64] [i64] args m Q X) :
    ∀ args m Q X, p384KeygenSec1WsSpec args m Q X →
      Func.spec Γ p384KeygenSec1WsBody args m Q X := by
  rintro ⟨pout, pscalar, ws, ⟨⟩⟩ m Q X ⟨out0, sBs, ws0, R, ho97, hs48, hws1344, hm, hk⟩
  dsimp only [Func.spec, Func.wp, p384KeygenSec1WsBody]
  have h1104 : (ws + 1056#64) + 48#64 = ws + 1104#64 := by rw [BitVec.add_assoc]; rfl
  have h1248 : (ws + 1200#64) + 48#64 = ws + 1248#64 := by rw [BitVec.add_assoc]; rfl
  have hmWs28 : (wsMem 22 ws ⋆ feAny (ws + 1056#64) ⋆ feAny (ws + 1104#64) ⋆
      feAny (ws + 1152#64) ⋆ feAny (ws + 1200#64) ⋆ feAny (ws + 1248#64) ⋆
      feAny (ws + 1296#64) ⋆ (Eq (out0.At pout) ⋆ Eq (sBs.At pscalar) ⋆ R)) m := by
    have h1 := sep_mono_left (P' := wsMem 28 ws)
      (fun _ => eq_At_to_wsMem 28 ws ws0 hws1344 (by decide))
      (split1_fwd (A := Eq (ws0.At ws)) hm)
    rw [bssl_wsMem_28_eq] at h1; exact fperm% h1
  sym =>
    fstep; fstep; fstep; fstep; fstep; fstep
    tactic =>
      dsimp only
      refine storeConst6K_step (v := Gx) gx_limbs_val gx_lt (by fperm!) fun _ hm => ?_
      refine storeConst6K_step (v := Gy) gy_limbs_val gy_lt (by fperm!) fun m1 hm1 => ?_
      have hm1' : (feMem (ws + 1056#64) Gx ⋆ feMem (ws + 1104#64) Gy ⋆ wsMem 22 ws ⋆
          feAny (ws + 1152#64) ⋆ feAny (ws + 1200#64) ⋆ feAny (ws + 1248#64) ⋆
          feAny (ws + 1296#64) ⋆ Eq (out0.At pout) ⋆ Eq (sBs.At pscalar) ⋆ R) m1 := fperm% hm1
      refine bssl_callBe48SwapFromFeAny hSwap hs48 hm1' fun m2 hm2 => ?_
      have hAtD := eq_At_to_array64_n (p := ws + 1152#64) 6 (by decide)
        (by simp [hs48] : sBs.reverse.length = 48)
      have hdVal : limbsVal (decodeLimbs64 6 sBs.reverse) = bigEndian48 sBs :=
        limbsVal_decodeLimbs64_48 (by simp [hs48])
      rw [show (1152 : BitVec 64) = 1152#64 from rfl] at hm2
      rw [hAtD] at hm2
      refine bssl_callScalarValid hSV (decodeLimbs64_length 6 sBs.reverse) hm2 ?_
      rw [hdVal]
      let d := bigEndian48 sBs
      have hmSM : (affAny (ws + 1200#64) ⋆ array64 (ws + 1152#64) (decodeLimbs64 6 sBs.reverse) ⋆
          affMem (ws + 1056#64) Gx Gy ⋆ wsMem 22 ws ⋆
          (feAny (ws + 1296#64) ⋆ Eq (out0.At pout) ⋆ Eq (sBs.At pscalar) ⋆ R)) m2 := by
        rw [affAny_eq, affMem_eq, h1104, h1248]; fperm hm2
      refine bssl_wp_ret1_call (P := fun r m3 =>
          let Qj := jacScalarMul (limbsVal (decodeLimbs64 6 sBs.reverse)) (JacPt.ofAff (.pt Gx Gy))
          let p := p384ScalarMul (limbsVal (decodeLimbs64 6 sBs.reverse)) Gx Gy
          r = (if Qj.Z ≠ 0 then 1#64 else 0#64) ∧
          (affMem (ws + 1200#64) (if Qj.Z ≠ 0 then p.1 else 0) (if Qj.Z ≠ 0 then p.2 else 0) ⋆
            array64 (ws + 1152#64) (decodeLimbs64 6 sBs.reverse) ⋆
            affMem (ws + 1056#64) Gx Gy ⋆ wsMem 22 ws ⋆
            (feAny (ws + 1296#64) ⋆ Eq (out0.At pout) ⋆ Eq (sBs.At pscalar) ⋆ R)) m3)
        (hSM _ m2 _ _ ⟨decodeLimbs64 6 sBs.reverse, Gx, Gy, _, decodeLimbs64_length 6 _, hmSM,
          fun m3 hm3 => ⟨rfl, hm3⟩⟩) fun nonInf m3 ⟨hnonInf, hm3⟩ => ?_
      subst hnonInf; rw [hdVal] at hm3 ⊢
      sym =>
        fstep
        tactic =>
          dsimp only
          let Qj := jacScalarMul d (JacPt.ofAff (.pt Gx Gy))
          let ox := (p384ScalarMul d Gx Gy).1
          let oy := (p384ScalarMul d Gx Gy).2
          let rx := if Qj.Z ≠ 0 then ox else 0
          let ry := if Qj.Z ≠ 0 then oy else 0
          let okBV : BitVec 64 :=
            (if p384ScalarValid d = true then 1#64 else 0#64) &&&
            (if Qj.Z ≠ 0 then 1#64 else 0#64)
          have hokEq : okBV = if p384ScalarValid d = true ∧ Qj.Z ≠ 0 then 1#64 else 0#64 := by
            dsimp only [okBV]
            by_cases hd : p384ScalarValid d = true <;> by_cases hz : Qj.Z ≠ 0 <;> simp [hd, hz]
          have hm3Split : (feAny ws ⋆ feAny (ws + 48#64) ⋆ wsMem 20 (ws + 96#64) ⋆
              Eq ((decodeBytesAux rx 48).At (ws + 1200#64)) ⋆
              Eq ((decodeBytesAux ry 48).At (ws + 1248#64)) ⋆
              feAny (ws + 1296#64) ⋆ array64 (ws + 1152#64) (decodeLimbs64 6 sBs.reverse) ⋆
              affMem (ws + 1056#64) Gx Gy ⋆ Eq (out0.At pout) ⋆ Eq (sBs.At pscalar) ⋆ R) m3 := by
            rw [bssl_wsMem_22_split2 ws, affMem_eq (ws + 1200#64), h1248] at hm3
            have h1 := sep_mono_left (P' := Eq ((decodeBytesAux rx 48).At (ws + 1200#64)))
              (fun _ => feMem_to_eq_At) (split1_fwd (A := feMem (ws + 1200#64) rx) hm3)
            have h2 := sep_mono_left (P' := Eq ((decodeBytesAux ry 48).At (ws + 1248#64)))
              (fun _ => feMem_to_eq_At) (split1_fwd (A := feMem (ws + 1248#64) ry) h1)
            exact fperm% h2
          refine bssl_callBe48SwapFromFeAny hSwap (decodeBytesAux_length rx 48) hm3Split
            fun m4 hm4 => ?_
          sym =>
            fstep
            tactic =>
              dsimp only
              refine bssl_callBe48SwapFromFeAny hSwap (decodeBytesAux_length ry 48) hm4
                fun m5 hm5 => ?_
              refine bssl_storeZero6K_bytes hm5 fun m6 hm6 => ?_
              have hOutSplit := bssl_eq_At_97_split (p := pout) ho97
              rw [hOutSplit] at hm6
              sym =>
                fstep; fstep
                tactic =>
                  dsimp only
                  let tagBV : BitVec 8 := if (okBV == 1) = true then 4 else 0
                  obtain ⟨hokTag, hm7⟩ := bssl_store_u8_head tagBV
                    (split1_fwd (A := Eq ([out0[0]'(ho97.symm ▸ by decide)].At pout)) hm6)
                  refine ⟨hokTag, ?_⟩
                  have hoxLen : ((out0.drop 1).take 48).length = 48 := by simp [ho97]
                  have hoyLen : (out0.drop 49).length = 48 := by simp [ho97]
                  have hrxRev : (decodeBytesAux rx 48).reverse.length = 48 := by
                    simp [decodeBytesAux_length]
                  have hryRev : (decodeBytesAux ry 48).reverse.length = 48 := by
                    simp [decodeBytesAux_length]
                  sym =>
                    fstep; fstep
                    tactic =>
                      dsimp only
                      refine bssl_callSelectBytesDisj hSel hoxLen (aBs := List.replicate 48 0)
                        List.length_replicate hrxRev hm7 fun m8 hm8 => ?_
                      refine bssl_callSelectBytesDisj hSel hoyLen (aBs := List.replicate 48 0)
                        List.length_replicate hryRev hm8 fun m9 hm9 => ?_
                      let outX :=
                        if okBV = 0#64 then List.replicate 48 0 else (decodeBytesAux rx 48).reverse
                      let outY :=
                        if okBV = 0#64 then List.replicate 48 0 else (decodeBytesAux ry 48).reverse
                      have houtXLen : outX.length = 48 := by
                        dsimp only [outX]; split <;> simp [hrxRev]
                      have houtYLen : outY.length = 48 := by
                        dsimp only [outY]; split <;> simp [hryRev]
                      have hm9Out : (wsMem 28 ws ⋆
                          (Eq ((UInt8.ofNat tagBV.toNat :: outX ++ outY).At pout) ⋆
                           Eq (sBs.At pscalar) ⋆ R)) m9 := by
                        have hJoin := bssl_eq_At_97_join (p := pout)
                          (UInt8.ofNat tagBV.toNat) houtXLen houtYLen
                        have h1 := split3_fwd (A := Eq ([UInt8.ofNat tagBV.toNat].At pout))
                          (B := Eq (outX.At (pout + 1#64))) (C := Eq (outY.At (pout + 49#64))) hm9
                        rw [hJoin] at h1
                        rw [bssl_wsMem_28_eq, bssl_wsMem_22_split2 ws]
                        have ha := sep_mono_left (P' := feAny (ws + 1296#64))
                          (fun _ => eq_At_to_feAny (by simp))
                          (split1_fwd (A := Eq ((List.replicate 48 0).At (ws + 1296#64))) h1)
                        have hb := sep_mono_left (P' := feAny (ws + 1248#64))
                          (fun _ => eq_At_to_feAny (decodeBytesAux_length ry 48))
                          (split1_fwd (A := Eq ((decodeBytesAux ry 48).At (ws + 1248#64))) ha)
                        have hc := sep_mono_left (P' := feAny (ws + 1200#64))
                          (fun _ => eq_At_to_feAny (decodeBytesAux_length rx 48))
                          (split1_fwd (A := Eq ((decodeBytesAux rx 48).At (ws + 1200#64))) hb)
                        have hd := feAny_intro (decodeLimbs64_length 6 sBs.reverse)
                          (split1_fwd
                            (A := array64 (ws + 1152#64) (decodeLimbs64 6 sBs.reverse)) hc)
                        have he := sep_mono_left (P' := feAny ws)
                          (fun _ => eq_At_to_feAny hrxRev)
                          (split1_fwd (A := Eq ((decodeBytesAux rx 48).reverse.At ws)) hd)
                        have hf := sep_mono_left (P' := feAny (ws + 48#64))
                          (fun _ => eq_At_to_feAny hryRev)
                          (split1_fwd (A := Eq ((decodeBytesAux ry 48).reverse.At (ws + 48#64))) he)
                        rw [affMem_eq, h1104] at hf
                        fsep_apply [feMem_to_feAny' (p := ws + 1056#64),
                          feMem_to_feAny' (p := ws + 1104#64)] at hf
                        exact fperm% hf
                      have hm9WsEq := sep_mono_left
                        (fun _ => wsMem_to_eq_At 28 ws (by decide)) hm9Out
                      obtain ⟨ws1, hWs1⟩ := sep_ex_l.mp hm9WsEq
                      obtain ⟨hws1Len, hWs2⟩ := sep_pure_l.mp hWs1
                      have hSpecEq : p384KeygenSec1Spec sBs =
                          if p384ScalarValid d = true ∧ Qj.Z ≠ 0
                          then some (sec1EncodeUncompressed ox oy) else none := by
                        unfold p384KeygenSec1Spec
                        simp only [hs48, beq_self_eq_true, ↓reduceIte]
                        change (match p384ScalarMulChecked d Gx Gy with
                          | some (a, b) => some (sec1EncodeUncompressed a b) | none => none) = _
                        by_cases hgood : p384ScalarValid d = true ∧ Qj.Z ≠ 0
                        · have hsm : p384ScalarMulChecked d Gx Gy = some (ox, oy) :=
                            (p384ScalarMulChecked_eq_some_iff d Gx Gy ox oy).mpr
                              ⟨hgood.1, p384OnCurveB_G, hgood.2, rfl⟩
                          simp [hgood, hsm]
                        · have hsm : p384ScalarMulChecked d Gx Gy = none := by
                            cases h : p384ScalarMulChecked d Gx Gy with
                            | none => rfl
                            | some p =>
                              have ⟨hd, _, hz, _⟩ :=
                                (p384ScalarMulChecked_eq_some_iff d Gx Gy p.1 p.2).mp h
                              exact absurd ⟨hd, hz⟩ hgood
                          simp [hgood, hsm]
                      change Q (okBV, ()) m9
                      rw [hokEq]
                      by_cases hgood : p384ScalarValid d = true ∧ Qj.Z ≠ 0
                      · rw [ite_eq_left_of_eq_true _ _ (eq_true hgood)] at hSpecEq ⊢
                        have hOutEq :
                            UInt8.ofNat tagBV.toNat :: outX ++ outY =
                              sec1EncodeUncompressed ox oy := by
                          have ht : UInt8.ofNat tagBV.toNat = (0x04 : UInt8) := by
                            dsimp only [tagBV]; rw [hokEq]; simp [hgood]
                          have hx : outX = encodeBE48 ox := by
                            dsimp only [outX, rx]; rw [hokEq]; simp [hgood, encodeBE48]
                          have hy : outY = encodeBE48 oy := by
                            dsimp only [outY, ry]; rw [hokEq]; simp [hgood, encodeBE48]
                          rw [ht, hx, hy]; rfl
                        rw [hOutEq] at hWs2
                        exact hk 1#64 (sec1EncodeUncompressed ox oy) ws1 m9
                          (sec1EncodeUncompressed_length ox oy) hws1Len (Or.inr rfl)
                          ⟨fun _ => hSpecEq, fun _ => rfl⟩ (fun h => absurd h (by decide))
                          (by fperm hWs2)
                      · rw [ite_eq_right_of_eq_false _ _ (eq_false hgood)] at hSpecEq ⊢
                        have hOutEq :
                            UInt8.ofNat tagBV.toNat :: outX ++ outY = List.replicate 97 0 := by
                          have ht : UInt8.ofNat tagBV.toNat = (0x00 : UInt8) := by
                            dsimp only [tagBV]; rw [hokEq]; simp [hgood]
                          have hx : outX = List.replicate 48 0 := by
                            dsimp only [outX]; rw [hokEq]; simp [hgood]
                          have hy : outY = List.replicate 48 0 := by
                            dsimp only [outY]; rw [hokEq]; simp [hgood]
                          rw [ht, hx, hy, List.cons_append, bssl_replicate_add]; rfl
                        rw [hOutEq] at hWs2
                        exact hk 0#64 (List.replicate 97 0) ws1 m9 (by simp) hws1Len (Or.inl rfl)
                          ⟨fun h => absurd h (by decide),
                           fun hs => by rw [hSpecEq] at hs; cases hs⟩
                          (fun _ => ⟨hSpecEq, rfl⟩) (by fperm hWs2)

/-- Functional WP correctness for exported 4-arg `p384_keygen_sec1` (`Expr.stackalloc 1344 16`). -/
public theorem p384KeygenSec1_correct (Γ : Env)
    (hZero : ∀ args m Q X, p384MemzeroSpec args m Q X →
      Γ "p384_memzero" [i64, i64] [] args m Q X)
    (hWs : ∀ args m Q X, p384KeygenSec1WsSpec args m Q X →
      Γ "p384_keygen_sec1_ws" [i64, i64, i64] [i64] args m Q X) :
    ∀ args m Q X, p384KeygenSec1Spec_wp args m Q X →
      Func.spec Γ p384KeygenSec1Body args m Q X := by
  rintro ⟨pscalar, slen, pout, olen, ⟨⟩⟩ m Q X ⟨sBs, out0, R, hsLe, hoLe, hm, rfl, rfl, hk⟩
  dsimp only [Func.spec, Func.wp, p384KeygenSec1Body]
  sym =>
    fstep
    tactic =>
      dsimp only
      refine ⟨fun hoEq => ?_, fun hoNe => ?_⟩
      · have ho97 : out0.length = 97 :=
          (bv64_ofNat_eq_iff hoLe (by decide)).mp (beq_iff_eq.mp hoEq)
        sym =>
          fstep
          tactic =>
            dsimp only
            refine ⟨fun hsEq => ?_, fun hsNe => ?_⟩
            · have hs48 : sBs.length = 48 :=
                (bv64_ofNat_eq_iff hsLe (by decide)).mp (beq_iff_eq.mp hsEq)
              dsimp only [keygenStackAlloc1344K]
              refine ⟨⟨by decide, by decide, by decide⟩,
                fun pws ws0 _ hws1344 m_all hm_all done hdone => ?_⟩
              have hmAll := bssl_sep_bytes_lift hm hm_all
              refine bssl_wp_ret1_call (P := fun rc m1 =>
                  ∃ (outBs ws1 : List UInt8), outBs.length = 97 ∧ ws1.length = 1344 ∧
                    (rc = 0#64 ∨ rc = 1#64) ∧
                    (rc = 1#64 ↔ p384KeygenSec1Spec sBs = some outBs) ∧
                    (rc = 0#64 → p384KeygenSec1Spec sBs = none ∧ outBs = List.replicate 97 0) ∧
                    (Eq (outBs.At pout) ⋆ Eq (sBs.At pscalar) ⋆ Eq (ws1.At pws) ⋆ R) m1)
                ?_ fun rc m1 ⟨outBs, ws1, ho1, hws1, h01, h1, h0, hm1⟩ => ?_
              · exact hWs (pout, pscalar, pws, ()) m_all _ _
                  ⟨out0, sBs, ws0, R, ho97, hs48, hws1344, by fperm hmAll,
                    fun rc outBs ws1 m1 ho1 hws1 h01 h1 h0 hm1 =>
                      ⟨outBs, ws1, ho1, hws1, h01, h1, h0, hm1⟩⟩
              refine bssl_callMemzeroImm hZero hws1 (by decide) hm1 fun m2 hm2 => ?_
              obtain ⟨m', hsep, hm'⟩ := bssl_bytes_reclaim_region (n := 1344)
                (List.length_replicate : (List.replicate 1344 (0 : UInt8)).length = 1344) hm2
              refine hdone (rc, ()) m2 ⟨m', hsep, ?_⟩
              exact hk rc outBs m' (ho1.trans ho97.symm) h01
                ⟨fun h => ⟨ho97, h1.mp h⟩, fun ⟨_, hs⟩ => h1.mpr hs⟩
                (fun h _ => h0 h) (fun _ hne => absurd ho97 hne) (by fperm hm')
            · have hsNe48 : sBs.length ≠ 48 :=
                fun h => (beq_eq_false_iff_ne.mp hsNe) ((bv64_ofNat_eq_iff hsLe (by decide)).mpr h)
              have hnone : p384KeygenSec1Spec sBs = none := by
                unfold p384KeygenSec1Spec; simp [hsNe48]
              refine bssl_callMemzeroImm hZero ho97 (by decide) hm fun m' hm' => ?_
              exact hk 0#64 (List.replicate 97 0) m' (by simp [ho97]) (Or.inl rfl)
                ⟨fun h => absurd h (by decide), fun ⟨_, hs⟩ => by rw [hnone] at hs; cases hs⟩
                (fun _ _ => ⟨hnone, rfl⟩) (fun _ hne => absurd ho97 hne) (by fperm hm')
      · have hoNe97 : out0.length ≠ 97 :=
          fun h => (beq_eq_false_iff_ne.mp hoNe) ((bv64_ofNat_eq_iff hoLe (by decide)).mpr h)
        exact hk 0#64 out0 m rfl (Or.inl rfl)
          ⟨fun h => absurd h (by decide), fun ⟨h, _⟩ => absurd h hoNe97⟩
          (fun _ h => absurd h hoNe97) (fun _ _ => rfl) (by fperm hm)

/-! ## 7. Closed 23-Function `ModuleOk p384BsslEnv p384BsslMod` -/

/-- Closed functional module soundness across all 23 functions of `p384BsslMod` (`<= std3`). -/
public theorem p384BsslMod_ok : ModuleOk p384BsslEnv p384BsslMod :=
  Module.moduleOk_of_checkAcyclic p384BsslMod_checkAcyclic
    (by
      simp only [p384BsslMod, p384BsslFns, p384EccMod, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨p384Mul_wf, p384Sqr_wf, p384Add_wf, p384Sub_wf, p384Opp_wf, p384Selectznz_wf,
        p384FeSqrN_wf, p384FeInv_wf, p384PointNeg_wf, p384PointDouble_wf, p384PointAdd_wf,
        p384Scalarmult_wf, p384ScalarmultBytes_wf, p384PointOnCurveFn_wf, p384ScalarValidFn_wf,
        p384Be48SwapFn_wf, p384MemzeroFn_wf, p384ScalarmultCheckedFn_wf,
        p384ScalarmultBytesCheckedFn_wf, p384EcdhSec1WsFn_wf, p384EcdhSec1Fn_wf,
        p384KeygenSec1WsFn_wf, p384KeygenSec1Fn_wf⟩)
    (by
      simp only [p384BsslMod, p384BsslFns, p384EccMod, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨p384_mul_correct p384BsslEnv, p384_sqr_correct p384BsslEnv (fun _ _ _ _ x => x),
        p384_add_ecc_correct p384BsslEnv, p384_sub_correct p384BsslEnv,
        p384_opp_correct p384BsslEnv, p384_selectznz_correct p384BsslEnv,
        p384FeSqrN_correct p384BsslEnv (fun _ _ _ _ x => x),
        p384FeInv_correct p384BsslEnv (fun _ _ _ _ x => x) (fun _ _ _ _ x => x)
          (fun _ _ _ _ x => x),
        p384PointNeg_correct p384BsslEnv (fun _ _ _ _ x => x),
        p384PointDouble_correct p384BsslEnv (fun _ _ _ _ x => x) (fun _ _ _ _ x => x)
          (fun _ _ _ _ x => x) (fun _ _ _ _ x => x),
        p384PointAdd_correct p384BsslEnv (fun _ _ _ _ x => x) (fun _ _ _ _ x => x)
          (fun _ _ _ _ x => x) (fun _ _ _ _ x => x) (fun _ _ _ _ x => x),
        p384Scalarmult_correct p384BsslEnv (fun _ _ _ _ x => x) (fun _ _ _ _ x => x)
          (fun _ _ _ _ x => x) (fun _ _ _ _ x => x) (fun _ _ _ _ x => x) (fun _ _ _ _ x => x),
        p384ScalarmultBytes_correct p384BsslEnv (fun _ _ _ _ x => x),
        p384PointOnCurve_correct p384BsslEnv (fun _ _ _ _ x => x) (fun _ _ _ _ x => x)
          (fun _ _ _ _ x => x) (fun _ _ _ _ x => x),
        p384ScalarValid_correct p384BsslEnv, p384Be48Swap_correct p384BsslEnv,
        p384Memzero_correct p384BsslEnv,
        p384ScalarmultChecked_correct p384BsslEnv (fun _ _ _ _ x => x) (fun _ _ _ _ x => x)
          (fun _ _ _ _ x => x) (fun _ _ _ _ x => x) (fun _ _ _ _ x => x) (fun _ _ _ _ x => x),
        p384ScalarmultBytesChecked_correct p384BsslEnv (fun _ _ _ _ x => x) (fun _ _ _ _ x => x)
          (fun _ _ _ _ x => x) (fun _ _ _ _ x => x) (fun _ _ _ _ x => x),
        p384EcdhSec1Ws_correct p384BsslEnv (fun _ _ _ _ x => x) (fun _ _ _ _ x => x)
          (fun _ _ _ _ x => x) (fun _ _ _ _ x => x) (fun _ _ _ _ x => x) (fun _ _ _ _ x => x),
        p384EcdhSec1_correct p384BsslEnv (fun _ _ _ _ x => x) (fun _ _ _ _ x => x),
        p384KeygenSec1Ws_correct p384BsslEnv (fun _ _ _ _ x => x) (fun _ _ _ _ x => x)
          (fun _ _ _ _ x => x) (fun _ _ _ _ x => x),
        p384KeygenSec1_correct p384BsslEnv (fun _ _ _ _ x => x) (fun _ _ _ _ x => x)⟩)

#assert_std3 p384PointOnCurve_correct
#assert_std3 p384ScalarValid_correct
#assert_std3 p384Be48Swap_correct
#assert_std3 p384Memzero_correct
#assert_std3 p384ScalarmultChecked_correct
#assert_std3 p384ScalarmultBytesChecked_correct
#assert_std3 p384EcdhSec1_correct
#assert_std3 p384KeygenSec1_correct
#assert_std3 p384BsslMod_ok

end LeanQbe.T.Examples.FiatCrypto.P384Ecc
