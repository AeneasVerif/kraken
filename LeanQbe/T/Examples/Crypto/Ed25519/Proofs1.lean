/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.WfLemmas
public import LeanQbe.T.SemExt.CT
public import LeanQbe.T.Examples.Crypto.X25519.Proofs
public import LeanQbe.T.Examples.Crypto.Ed25519.Spec
public import LeanQbe.T.Examples.Crypto.Ed25519.Program
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPGenLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.Native.Curve25519Limbs
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Verified RFC 8032 Edwards25519 Functional Correctness, `ModuleOk`, DOIT, and `IsCT`
(`LeanQbe.T.Examples.Crypto.Ed25519.Proofs1`)

Formally connects the branchless `tqbe` module `ed25519Mod` (`Program.lean`) to the pure RFC 8032
Edwards25519 mathematical specification (`Spec.lean`), building on verified `X25519` and `Bignum`
proofs (`<= std3`):
1. **Official RFC 8032 Kernel KATs (`t_kernel_rfl`)**: TV1/TV2/TV3 public keys, `[1]B`, `[2]B`,
   `[L]B = Id`, compressed decoding, and invalid-point rejection.
2. **Functional Separation-Logic Specifications (`Func.wp` & `ModuleOk ed25519Env ed25519Mod`)**:
   - Aliased-safe extended point addition `ed25519_point_add` & doubling `ed25519_point_double`.
   - 256-bit constant-time scalar multiplication (`ed25519_scalarmult`, `ed25519_scalarmult_base`,
     `ed25519_derive_pubkey`), point compression/decompression, and 2-step Barrett reduction
     `mod edL` (`ed25519_scalar_reduce`, `ed25519_scalar_muladd`).
   - All 9 6-arg byte-buffer wrappers (`Spec6At`-ready for `Cert.lean` / `Verified6`).
3. **Constant-Time Side-Channel Security**:
   - Static `ed25519Mod.fns.all fnIsDoitSafe = true`.
   - Dynamic `ObsSem.ct`, `Func.IsCT`, `Func.ct_noninterference`, and `Func.wp_and_ct_conj`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Crypto.Ed25519

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.SemExt
open LeanQbe.T.Examples.Bignum (p0 p1 p2 p3 load4K_spec store4K_spec add4K_spec
  sub4K_spec addImm4K_spec select4K_spec mulRow0K_spec mulRowAccK_spec limbsVal4_lt_pow256
  limbsVal4_eq)

/-! ## 1. Separation-Logic Predicates, Byte Marshaling Helpers, and Environment Spec -/

@[expose] public section

/-- Canonical 4-limb bounds for an `ExtPoint` `(X, Y, Z, T)` modulo `p25519`. -/
def pointBounds (P : ExtPoint) : Prop :=
  P.X < p25519 ∧ P.Y < p25519 ∧ P.Z < p25519 ∧ P.T < p25519

/-- Canonical byte serialization (`128` bytes = `4 × 32` LE field elements) of `ExtPoint`. -/
def extPointBytes (P : ExtPoint) : List UInt8 :=
  natToLEBytes 32 P.X ++ natToLEBytes 32 P.Y ++ natToLEBytes 32 P.Z ++ natToLEBytes 32 P.T

/-- Limb-level equivalence between `16` `u64` limbs and `ExtPoint` `(X, Y, Z, T)`. -/
def ptLimbsOk (x0 x1 x2 x3 y0 y1 y2 y3 z0 z1 z2 z3 t0 t1 t2 t3 : BitVec 64)
    (P : ExtPoint) : Prop :=
  limbsVal [x0, x1, x2, x3] = P.X ∧ P.X < p25519 ∧
  limbsVal [y0, y1, y2, y3] = P.Y ∧ P.Y < p25519 ∧
  limbsVal [z0, z1, z2, z3] = P.Z ∧ P.Z < p25519 ∧
  limbsVal [t0, t1, t2, t3] = P.T ∧ P.T < p25519

/-- Separating heap predicate asserting `16` `u64` limbs at `p` encode `ExtPoint` `P`. -/
def pointMemAt (p : BitVec 64) (P : ExtPoint) (m : Mem 64) : Prop :=
  ∃ x0 x1 x2 x3 y0 y1 y2 y3 z0 z1 z2 z3 t0 t1 t2 t3 : BitVec 64,
    ptLimbsOk x0 x1 x2 x3 y0 y1 y2 y3 z0 z1 z2 z3 t0 t1 t2 t3 P ∧
    array64 p [x0, x1, x2, x3, y0, y1, y2, y3, z0, z1, z2, z3, t0, t1, t2, t3] m

/-- Frame-existential read predicate for an extended point at `p` (allows input aliasing). -/
def readPointMem (p : BitVec 64) (P : ExtPoint) (m : Mem 64) : Prop :=
  ∃ R : Mem 64 → Prop, (pointMemAt p P ⋆ R) m

/-- Frame-existential read predicate for a 4-word scalar/field element at `p`. -/
def readScalar4Mem (p : BitVec 64) (xs : List (BitVec 64)) (m : Mem 64) : Prop :=
  xs.length = 4 ∧ ∃ R : Mem 64 → Prop, (array64 p xs ⋆ R) m

/-- Wrapper precondition on `128`-byte point byte buffers: whenever length is `128`, it
serializes a bounded `ExtPoint`. -/
def pointBytesArgOk (bs : List UInt8) : Prop :=
  bs.length = 128 → ∃ P : ExtPoint, pointBounds P ∧ bs = extPointBytes P

/-- Separation-logic spec for `fe_pow252m3(tmp, z0..z3) -> (r0..r3)`. -/
def fePow252m3Spec : Spec [i64, i64, i64, i64, i64] [i64, i64, i64, i64] :=
  fun (tmp, z0, z1, z2, z3, ()) m Q _ =>
    ∃ tmp0 R, tmp0.length = 4 ∧ (array64 tmp tmp0 ⋆ R) m ∧
      ∀ (r0 r1 r2 r3 : BitVec 64) (tmp1 : List (BitVec 64)) (m' : Mem 64),
        tmp1.length = 4 →
        limbsVal [r0, r1, r2, r3] = fePow252m3 (limbsVal [z0, z1, z2, z3]) →
        limbsVal [r0, r1, r2, r3] < p25519 →
        (array64 tmp tmp1 ⋆ R) m' →
        Q (r0, r1, r2, r3, ()) m'

/-- Aliasing-polymorphic separation-logic spec for `ed25519_point_add(out, p1, p2)`. -/
def ed25519PointAddSpec : Spec [i64, i64, i64] [] :=
  fun (out, p1, p2, ()) m Q _ =>
    ∃ (P1 P2 : ExtPoint) (out0 : List (BitVec 64)) (R : Mem 64 → Prop),
      pointBounds P1 ∧ pointBounds P2 ∧ out0.length = 16 ∧
      (array64 out out0 ⋆ R) m ∧ readPointMem p1 P1 m ∧ readPointMem p2 P2 m ∧
      (∀ m' : Mem 64, (pointMemAt out (edPointAdd P1 P2) ⋆ R) m' → Q () m')

/-- Aliasing-polymorphic separation-logic spec for `ed25519_point_double(out, p)`. -/
def ed25519PointDoubleSpec : Spec [i64, i64] [] :=
  fun (out, p, ()) m Q _ =>
    ∃ (P : ExtPoint) (out0 : List (BitVec 64)) (R : Mem 64 → Prop),
      pointBounds P ∧ out0.length = 16 ∧
      (array64 out out0 ⋆ R) m ∧ readPointMem p P m ∧
      (∀ m' : Mem 64, (pointMemAt out (edPointDouble P) ⋆ R) m' → Q () m')

/-- Separation-logic spec for `ed25519_encode_point(out32, p128)`. -/
def ed25519EncodePointSpec : Spec [i64, i64] [] :=
  fun (out32, p128, ()) m Q _ =>
    ∃ (P : ExtPoint) (out0 : List (BitVec 64)) (R : Mem 64 → Prop),
      pointBounds P ∧ out0.length = 4 ∧
      (array64 out32 out0 ⋆ R) m ∧ readPointMem p128 P m ∧
      (∀ (rs : List (BitVec 64)) (m' : Mem 64),
        rs.length = 4 →
        bytes64 rs = edPointEncode P →
        (array64 out32 rs ⋆ R) m' → Q () m')

/-- Separation-logic spec for `ed25519_point_decode(out128, in32) -> i64`. -/
def ed25519PointDecodeSpec : Spec [i64, i64] [i64] :=
  fun (out128, pin, ()) m Q _ =>
    ∃ (inBs : List UInt8) (inWs out0 : List (BitVec 64)) (R : Mem 64 → Prop),
      inWs.length = 4 ∧ inBs = bytes64 inWs ∧ out0.length = 16 ∧
      (array64 out128 out0 ⋆ R) m ∧ (∃ R2, (array64 pin inWs ⋆ R2) m) ∧
      ∀ (rc : BitVec 64) (m' : Mem 64),
        (match edPointDecode inBs with
         | some P => rc = 1#64 ∧ (pointMemAt out128 P ⋆ R) m'
         | none => rc = 0#64 ∧ (pointMemAt out128 edPointNeutral ⋆ R) m') →
        Q (rc, ()) m'

/-- Separation-logic spec for `ed25519_scalarmult(out128, scalar32, pt128)`. -/
def ed25519ScalarmultSpec : Spec [i64, i64, i64] [] :=
  fun (out128, pscalar, pt, ()) m Q _ =>
    ∃ (P : ExtPoint) (ks out0 : List (BitVec 64)) (R : Mem 64 → Prop),
      pointBounds P ∧ ks.length = 4 ∧ out0.length = 16 ∧
      (array64 out128 out0 ⋆ pointMemAt pt P ⋆ R) m ∧ readScalar4Mem pscalar ks m ∧
      (∀ m' : Mem 64,
        (pointMemAt out128 (edScalarmult (limbsVal ks) P) ⋆ pointMemAt pt P ⋆ R) m' →
        Q () m')

/-- Separation-logic spec for `ed25519_scalarmult_base_raw(out32, k0..k3)`. -/
def ed25519ScalarmultBaseRawSpec : Spec [i64, i64, i64, i64, i64] [] :=
  fun (out32, k0, k1, k2, k3, ()) m Q _ =>
    ∃ (out0 : List (BitVec 64)) (R : Mem 64 → Prop),
      out0.length = 4 ∧ (array64 out32 out0 ⋆ R) m ∧
      ∀ (rs : List (BitVec 64)) (m' : Mem 64),
        rs.length = 4 →
        bytes64 rs = edPointEncode (edScalarmultBase (limbsVal [k0, k1, k2, k3])) →
        (array64 out32 rs ⋆ R) m' → Q () m'

/-- Separation-logic spec for `ed25519_scalarmult_base(out32, scalar32)`. -/
def ed25519ScalarmultBaseSpec : Spec [i64, i64] [] :=
  fun (out32, pscalar, ()) m Q _ =>
    ∃ (ks out0 : List (BitVec 64)) (R : Mem 64 → Prop),
      ks.length = 4 ∧ out0.length = 4 ∧
      (array64 out32 out0 ⋆ R) m ∧ readScalar4Mem pscalar ks m ∧
      (∀ (rs : List (BitVec 64)) (m' : Mem 64),
        rs.length = 4 →
        bytes64 rs = edScalarmultBaseSpec (bytes64 ks) →
        (array64 out32 rs ⋆ R) m' → Q () m')

/-- Separation-logic spec for `ed25519_derive_pubkey(out32, h32)`. -/
def ed25519DerivePubkeySpec : Spec [i64, i64] [] :=
  fun (out32, ph, ()) m Q _ =>
    ∃ (hs out0 : List (BitVec 64)) (R : Mem 64 → Prop),
      hs.length = 4 ∧ out0.length = 4 ∧
      (array64 out32 out0 ⋆ R) m ∧ readScalar4Mem ph hs m ∧
      (∀ (rs : List (BitVec 64)) (m' : Mem 64),
        rs.length = 4 →
        bytes64 rs = edDerivePubkeySpec (bytes64 hs) →
        (array64 out32 rs ⋆ R) m' → Q () m')

/-- Separation-logic spec for `ed25519_scalar_reduce(out32, in64)`. -/
def ed25519ScalarReduceSpec : Spec [i64, i64] [] :=
  fun (out32, pin64, ()) m Q _ =>
    ∃ (ins out0 : List (BitVec 64)) (R : Mem 64 → Prop),
      ins.length = 8 ∧ out0.length = 4 ∧
      (array64 out32 out0 ⋆ R) m ∧ (∃ R2, (array64 pin64 ins ⋆ R2) m) ∧
      (∀ (rs : List (BitVec 64)) (m' : Mem 64),
        rs.length = 4 →
        bytes64 rs = edScalarReduceBytes (bytes64 ins) →
        (array64 out32 rs ⋆ R) m' → Q () m')

/-- Separation-logic spec for `ed25519_scalar_muladd(out32, a32, b32, c32)`. -/
def ed25519ScalarMuladdSpec : Spec [i64, i64, i64, i64] [] :=
  fun (out32, pa, pb, pc, ()) m Q _ =>
    ∃ (as bs cs out0 : List (BitVec 64)) (R : Mem 64 → Prop),
      as.length = 4 ∧ bs.length = 4 ∧ cs.length = 4 ∧ out0.length = 4 ∧
      (array64 out32 out0 ⋆ R) m ∧
      readScalar4Mem pa as m ∧ readScalar4Mem pb bs m ∧ readScalar4Mem pc cs m ∧
      (∀ (rs : List (BitVec 64)) (m' : Mem 64),
        rs.length = 4 →
        bytes64 rs = edScalarMulAddBytes (bytes64 as) (bytes64 bs) (bytes64 cs) →
        (array64 out32 rs ⋆ R) m' → Q () m')

/-- Shared 6-argument byte-buffer contract parameterized by buffer sizes and optional extra
data predicates (`req1 = none` means second buffer is ignored). -/
def bytes6EnvSpec (req0 reqOut : Nat) (req1? : Option Nat)
    (extraOk : List UInt8 → List UInt8 → Prop)
    (outFn : List UInt8 → List UInt8 → List UInt8) :
    Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (p0, l0, p1, l1, pout, lout, ()) m Q _ =>
    ∃ (in0Bs in1Bs out0Bs : List UInt8) (R : Mem 64 → Prop),
      in0Bs.length ≤ Native.maxNativeArenaBytes ∧
      in1Bs.length ≤ Native.maxNativeArenaBytes ∧
      out0Bs.length ≤ Native.maxNativeArenaBytes ∧
      extraOk in0Bs in1Bs ∧
      (Eq (in0Bs.At p0) ⋆ Eq (in1Bs.At p1) ⋆ Eq (out0Bs.At pout) ⋆ R) m ∧
      l0 = BitVec.ofNat 64 in0Bs.length ∧
      l1 = BitVec.ofNat 64 in1Bs.length ∧
      lout = BitVec.ofNat 64 out0Bs.length ∧
      ∀ (rc : BitVec 64) (outBs : List UInt8) (m' : Mem 64),
        outBs.length = out0Bs.length →
        (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 ↔
          in0Bs.length = req0 ∧ out0Bs.length = reqOut ∧
          (match req1? with | some r1 => in1Bs.length = r1 | none => True)) →
        (rc = 1#64 → outBs = outFn in0Bs in1Bs) →
        (rc = 0#64 → outBs = out0Bs) →
        (Eq (outBs.At pout) ⋆ Eq (in0Bs.At p0) ⋆ Eq (in1Bs.At p1) ⋆ R) m' →
        Q (rc, ()) m'

/-- 6-arg byte-buffer spec for `ed25519_point_decode_bytes`. -/
def ed25519PointDecodeBytesSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (pin, lin, p1, l1, pout, lout, ()) m Q _ =>
    ∃ (in0Bs in1Bs out0Bs : List UInt8) (R : Mem 64 → Prop),
      in0Bs.length ≤ Native.maxNativeArenaBytes ∧
      in1Bs.length ≤ Native.maxNativeArenaBytes ∧
      out0Bs.length ≤ Native.maxNativeArenaBytes ∧
      (Eq (in0Bs.At pin) ⋆ Eq (in1Bs.At p1) ⋆ Eq (out0Bs.At pout) ⋆ R) m ∧
      lin = BitVec.ofNat 64 in0Bs.length ∧
      l1 = BitVec.ofNat 64 in1Bs.length ∧
      lout = BitVec.ofNat 64 out0Bs.length ∧
      ∀ (rc : BitVec 64) (outBs : List UInt8) (m' : Mem 64),
        outBs.length = out0Bs.length →
        (rc = 0#64 ∨ rc = 1#64) →
        ((in0Bs.length = 32 ∧ out0Bs.length = 128) →
          match edPointDecode in0Bs with
          | some P => rc = 1#64 ∧ outBs = extPointBytes P
          | none => rc = 0#64 ∧ outBs = extPointBytes edPointNeutral) →
        (¬(in0Bs.length = 32 ∧ out0Bs.length = 128) → rc = 0#64 ∧ outBs = out0Bs) →
        (Eq (outBs.At pout) ⋆ Eq (in0Bs.At pin) ⋆ Eq (in1Bs.At p1) ⋆ R) m' →
        Q (rc, ()) m'

def ed25519ScalarmultBaseBytesSpec :=
  bytes6EnvSpec 32 32 none (fun _ _ => True) (fun s _ => edScalarmultBaseSpec s)

def ed25519DerivePubkeyBytesSpec :=
  bytes6EnvSpec 32 32 none (fun _ _ => True) (fun h _ => edDerivePubkeySpec h)

def ed25519ScalarReduceBytesSpec :=
  bytes6EnvSpec 64 32 none (fun _ _ => True) (fun bs64 _ => edScalarReduceBytes bs64)

def ed25519ScalarMuladdBytesSpec :=
  bytes6EnvSpec 32 32 (some 64) (fun _ _ => True)
    (fun a bc => edScalarMulAddBytes a (bc.take 32) (bc.drop 32))

def ed25519PointDoubleBytesSpec :=
  bytes6EnvSpec 128 128 none (fun bs0 _ => pointBytesArgOk bs0)
    (fun bs0 _ => match bs0.length with
      | 128 =>
        let X := leBytesToNat (bs0.take 32)
        let Y := leBytesToNat ((bs0.drop 32).take 32)
        let Z := leBytesToNat ((bs0.drop 64).take 32)
        let T := leBytesToNat ((bs0.drop 96).take 32)
        extPointBytes (edPointDouble ⟨X, Y, Z, T⟩)
      | _ => [])

def ed25519EncodePointBytesSpec :=
  bytes6EnvSpec 128 32 none (fun bs0 _ => pointBytesArgOk bs0)
    (fun bs0 _ => match bs0.length with
      | 128 =>
        let X := leBytesToNat (bs0.take 32)
        let Y := leBytesToNat ((bs0.drop 32).take 32)
        let Z := leBytesToNat ((bs0.drop 64).take 32)
        let T := leBytesToNat ((bs0.drop 96).take 32)
        edPointEncode ⟨X, Y, Z, T⟩
      | _ => [])

def ed25519PointAddBytesSpec :=
  bytes6EnvSpec 128 128 (some 128)
    (fun bs0 bs1 => pointBytesArgOk bs0 ∧ pointBytesArgOk bs1)
    (fun bs0 bs1 =>
      let P1 : ExtPoint :=
        ⟨leBytesToNat (bs0.take 32), leBytesToNat ((bs0.drop 32).take 32),
         leBytesToNat ((bs0.drop 64).take 32), leBytesToNat ((bs0.drop 96).take 32)⟩
      let P2 : ExtPoint :=
        ⟨leBytesToNat (bs1.take 32), leBytesToNat ((bs1.drop 32).take 32),
         leBytesToNat ((bs1.drop 64).take 32), leBytesToNat ((bs1.drop 96).take 32)⟩
      extPointBytes (edPointAdd P1 P2))

def ed25519ScalarmultBytesSpec :=
  bytes6EnvSpec 32 128 (some 128)
    (fun _ bs1 => pointBytesArgOk bs1)
    (fun s bs1 =>
      let P : ExtPoint :=
        ⟨leBytesToNat (bs1.take 32), leBytesToNat ((bs1.drop 32).take 32),
         leBytesToNat ((bs1.drop 64).take 32), leBytesToNat ((bs1.drop 96).take 32)⟩
      extPointBytes (edScalarmult (leBytesToNat s) P))

/-- Complete formal specification environment for the 27-function `ed25519Mod`. -/
def ed25519Env : Env := fun f as bs =>
  match f, as, bs with
  | "fe_reduce5", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64],
      [.bits 64, .bits 64, .bits 64, .bits 64] => X25519.feReduce5Spec
  | "fe_sqr", [.bits 64, .bits 64, .bits 64, .bits 64],
      [.bits 64, .bits 64, .bits 64, .bits 64] => X25519.feSqrSpec
  | "fe_sqr_n", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64],
      [.bits 64, .bits 64, .bits 64, .bits 64] => X25519.feSqrNSpec
  | "fe_mul_pt", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64],
      [.bits 64, .bits 64, .bits 64, .bits 64] => X25519.feMulPtSpec
  | "fe_add_pt", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64],
      [.bits 64, .bits 64, .bits 64, .bits 64] => X25519.feAddPtSpec
  | "fe_sub_pt", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64],
      [.bits 64, .bits 64, .bits 64, .bits 64] => X25519.feSubPtSpec
  | "fe_inv", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64],
      [.bits 64, .bits 64, .bits 64, .bits 64] => X25519.feInvSpec
  | "fe_pow252m3", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64],
      [.bits 64, .bits 64, .bits 64, .bits 64] => fePow252m3Spec
  | "ed25519_point_add", [.bits 64, .bits 64, .bits 64], [] => ed25519PointAddSpec
  | "ed25519_point_double", [.bits 64, .bits 64], [] => ed25519PointDoubleSpec
  | "ed25519_encode_point", [.bits 64, .bits 64], [] => ed25519EncodePointSpec
  | "ed25519_point_decode", [.bits 64, .bits 64], [.bits 64] => ed25519PointDecodeSpec
  | "ed25519_scalarmult", [.bits 64, .bits 64, .bits 64], [] => ed25519ScalarmultSpec
  | "ed25519_scalarmult_base_raw",
      [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [] => ed25519ScalarmultBaseRawSpec
  | "ed25519_scalarmult_base", [.bits 64, .bits 64], [] => ed25519ScalarmultBaseSpec
  | "ed25519_derive_pubkey", [.bits 64, .bits 64], [] => ed25519DerivePubkeySpec
  | "ed25519_scalar_reduce", [.bits 64, .bits 64], [] => ed25519ScalarReduceSpec
  | "ed25519_scalar_muladd", [.bits 64, .bits 64, .bits 64, .bits 64], [] =>
      ed25519ScalarMuladdSpec
  | "ed25519_scalarmult_base_bytes",
      [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      ed25519ScalarmultBaseBytesSpec
  | "ed25519_derive_pubkey_bytes",
      [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      ed25519DerivePubkeyBytesSpec
  | "ed25519_point_double_bytes",
      [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      ed25519PointDoubleBytesSpec
  | "ed25519_encode_point_bytes",
      [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      ed25519EncodePointBytesSpec
  | "ed25519_scalar_reduce_bytes",
      [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      ed25519ScalarReduceBytesSpec
  | "ed25519_point_add_bytes",
      [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      ed25519PointAddBytesSpec
  | "ed25519_scalarmult_bytes",
      [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      ed25519ScalarmultBytesSpec
  | "ed25519_point_decode_bytes",
      [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      ed25519PointDecodeBytesSpec
  | "ed25519_scalar_muladd_bytes",
      [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      ed25519ScalarMuladdBytesSpec
  | _, _, _ => fun _ _ _ _ => False

end

/-! ## 2. Official RFC 8032 §5.1 / §7.1 Full Kernel Known-Answer Theorems -/

public section

theorem rfc8032_tv1_pk_ok : edDerivePubkeySpec rfc8032_tv1_h32 = rfc8032_tv1_pk := by
  t_kernel_rfl

theorem rfc8032_tv2_pk_ok : edDerivePubkeySpec rfc8032_tv2_h32 = rfc8032_tv2_pk := by
  t_kernel_rfl

theorem rfc8032_tv3_pk_ok : edDerivePubkeySpec rfc8032_tv3_h32 = rfc8032_tv3_pk := by
  t_kernel_rfl

theorem ed25519_B1_ok : edScalarmultBaseSpec (natToLEBytes 32 1) = ed25519_enc_B1 := by
  t_kernel_rfl

theorem ed25519_B2_ok : edScalarmultBaseSpec (natToLEBytes 32 2) = ed25519_enc_B2 := by
  t_kernel_rfl

theorem ed25519_BL_ok : edScalarmultBaseSpec (natToLEBytes 32 edL) = ed25519_enc_BL := by
  t_kernel_rfl

theorem ed25519_decode_B_ok : edPointDecode ed25519_enc_B1 = some edPointBase := by
  t_kernel_rfl

theorem ed25519_decode_invalid_y_ok :
    edPointDecode (natToLEBytes 32 p25519) = none := by
  t_kernel_rfl

theorem ed25519_decode_invalid_neg0_ok :
    edPointDecode (natToLEBytes 32 (1 + 2 ^ 255)) = none := by
  t_kernel_rfl

/-! ## 3. Algebraic Bridges (`X25519`, `Bignum`, Bytes, `BitVec`, & Limb Constants) -/

theorem bignum_p25519_eq : Bignum.p25519 = p25519 := rfl

theorem feAdd_eq_x25519 (a b : Nat) : X25519.feAdd a b = feAdd a b := rfl
theorem feMul_eq_x25519 (a b : Nat) : X25519.feMul a b = feMul a b := rfl
theorem feSqr_eq_x25519 (a : Nat) : X25519.feSqr a = feSqr a := rfl

theorem feSub_eq_x25519 {a b : Nat} (ha : a < p25519) (hb : b < p25519) :
    X25519.feSub a b = feSub a b := by
  dsimp only [X25519.feSub, feSub]
  rw [bignum_p25519_eq, Nat.mod_eq_of_lt hb]
  split
  · have h1 : a + p25519 - b = (a - b) + p25519 := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · exact (Nat.mod_eq_of_lt (by omega)).symm

private theorem ed_feSqrN_step (n a : Nat) : feSqrN (n + 1) a = feSqrN n (feSqr a) := by
  induction n with
  | zero => simp [feSqrN, feSqr]
  | succ k ih => rw [feSqrN, ih, ← feSqrN]

theorem feSqrN_succ_eq_x25519 (n a : Nat) :
    X25519.feSqrN a (n + 1) = feSqrN (n + 1) a := by
  induction n generalizing a with
  | zero =>
    change X25519.feSqrN (X25519.feSqr a) 0 = feSqrN 1 a
    simp [X25519.feSqrN, feSqrN, feSqr, X25519.feSqr, bignum_p25519_eq]
  | succ k ih =>
    change X25519.feSqrN (X25519.feSqr a) (k + 1) = feSqrN (k + 1 + 1) a
    rw [ih (X25519.feSqr a)]
    have hs : X25519.feSqr a = feSqr a := rfl
    rw [hs]
    exact (ed_feSqrN_step (k + 1) a).symm

theorem feInvChain_eq_x25519 (z : Nat) : X25519.feInvChain z = feInv z := by
  rw [X25519.feInvChain_eq_feInv, feInv_eq_pow]
  rfl

private theorem nat_or_two_pow_eq_add {x k : Nat} (hx : x < 2 ^ k) : x ||| 2 ^ k = x + 2 ^ k := by
  have hx2 : x < 2 ^ (k + 1) :=
    Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega))
  have hk2 : 2 ^ k < 2 ^ (k + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
  have hsum : x + 2 ^ k < 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
  let b1 : BitVec (k + 1) := BitVec.ofNat (k + 1) x
  let b2 : BitVec (k + 1) := BitVec.ofNat (k + 1) (2 ^ k)
  have hand : b1 &&& b2 = 0#(k + 1) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [b1, b2, BitVec.getLsbD_and, BitVec.getLsbD_ofNat]
    by_cases hik : i = k
    · subst hik; simp [Nat.testBit_lt_two_pow hx]
    · simp [show i < k + 1 from hi]
      intro _; exact Nat.testBit_two_pow_of_ne (Ne.symm hik)
  have heq := congrArg BitVec.toNat (BitVec.add_eq_or_of_and_eq_zero b1 b2 hand)
  rw [BitVec.toNat_or, BitVec.toNat_add] at heq
  simp only [b1, b2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx2, Nat.mod_eq_of_lt hk2,
    Nat.mod_eq_of_lt hsum] at heq
  exact heq.symm

theorem clampScalarNat_eq_x25519 (s : Nat) :
    X25519.clampScalarNat s = clampScalarNat s := by
  dsimp only [X25519.clampScalarNat, clampScalarNat]
  let a := s % 2 ^ 256 / 8 * 8 % 2 ^ 255
  let lo := a % 2 ^ 254
  have hlo : lo < 2 ^ 254 := Nat.mod_lt _ (Nat.two_pow_pos 254)
  have haLt : a < 2 ^ 255 := Nat.mod_lt _ (Nat.two_pow_pos 255)
  have h255 : (2 : Nat) ^ 255 = 2 * 2 ^ 254 := by decide
  have h256 : (2 : Nat) ^ 256 = 4 * 2 ^ 254 := by decide
  have hloEq : lo = s % 2 ^ 254 / 8 * 8 := by
    dsimp only [lo, a]
    have hm254 : (s % 2 ^ 256 / 8 * 8 % 2 ^ 255) % 2 ^ 254 = s % 2 ^ 256 / 8 * 8 % 2 ^ 254 := by
      have hdvd : (2 : Nat) ^ 254 ∣ 2 ^ 255 := ⟨2, by omega⟩
      exact Nat.mod_mod_of_dvd _ hdvd
    rw [hm254]
    have hm254' : 2 ^ 254 ∣ 2 ^ 256 := ⟨4, by omega⟩
    have hp254 : (2 : Nat) ^ 254 = 8 * 2 ^ 251 := by decide
    omega
  rw [← hloEq]
  change lo + 2 ^ 254 = a ||| 2 ^ 254
  have hsplit : a = lo + (a / 2 ^ 254) * 2 ^ 254 := by
    have hdm := Nat.mod_add_div a (2 ^ 254)
    rw [Nat.mul_comm] at hdm
    exact hdm.symm
  have hbit : a / 2 ^ 254 = 0 ∨ a / 2 ^ 254 = 1 := by omega
  rcases hbit with h0 | h1
  · rw [hsplit, h0, Nat.zero_mul, Nat.add_zero]
    exact (nat_or_two_pow_eq_add hlo).symm
  · rw [hsplit, h1, Nat.one_mul, ← nat_or_two_pow_eq_add hlo]
    apply Nat.eq_of_testBit_eq; intro i
    simp [Nat.testBit_or]

theorem ed2D_limbs : limbsVal [ed2D0, ed2D1, ed2D2, ed2D3] = ed2D := by decide
theorem edD_limbs : limbsVal [edD0, edD1, edD2, edD3] = edD := by decide
theorem edSqrtM1_limbs :
    limbsVal [edSqrtM1_0, edSqrtM1_1, edSqrtM1_2, edSqrtM1_3] = edSqrtM1 := by
  decide
theorem edBx_limbs : limbsVal [edBx0, edBx1, edBx2, edBx3] = edBx := by decide
theorem edBy_limbs : limbsVal [edBy0, edBy1, edBy2, edBy3] = edBy := by decide
theorem edBt_limbs : limbsVal [edBt0, edBt1, edBt2, edBt3] = edBt := by decide
theorem edL_limbs : limbsVal [edL0, edL1, edL2, edL3] = edL := by decide
theorem edMu_limbs : limbsVal [edMu0, edMu1, edMu2, edMu3] = edMu504 := by decide
theorem edR_limbs : limbsVal [edR0, edR1, edR2, edR3] = edR384 := by decide

theorem edD_lt : edD < p25519 := by decide
theorem ed2D_lt : ed2D < p25519 := by decide
theorem edSqrtM1_lt : edSqrtM1 < p25519 := by decide
theorem edL_lt_pow256 : edL < 2 ^ 256 := by decide
theorem edPointNeutral_bounds : pointBounds edPointNeutral :=
  ⟨by decide, by decide, by decide, by decide⟩
theorem edPointBase_bounds : pointBounds edPointBase :=
  ⟨by decide, by decide, by decide, by decide⟩

private theorem leBytesToNat_eq_littleEndian (bs : List UInt8) :
    leBytesToNat bs = Native.littleEndian bs := by
  induction bs with
  | nil => rfl
  | cons b rest ih => simp [leBytesToNat, Native.littleEndian, ih]

private theorem natToLEBytes_eq_bytes64_aux (xs : List (BitVec 64)) :
    natToLEBytes (8 * xs.length) (limbsVal xs) = bytes64 xs := by
  rw [← Native.Curve25519Limbs.littleEndian_bytes64 xs, ← leBytesToNat_eq_littleEndian]
  have hlen : (bytes64 xs).length = 8 * xs.length := bytes64_length xs
  simpa [hlen] using natToLEBytes_leBytesToNat (bytes64 xs)

theorem bytes64_4_eq_natToLEBytes (xs : List (BitVec 64)) (hlen : xs.length = 4) :
    bytes64 xs = natToLEBytes 32 (limbsVal xs) := by
  have h := natToLEBytes_eq_bytes64_aux xs
  rw [hlen] at h
  exact h.symm

theorem leBytesToNat_bytes64 (xs : List (BitVec 64)) :
    leBytesToNat (bytes64 xs) = limbsVal xs := by
  rw [leBytesToNat_eq_littleEndian, Native.Curve25519Limbs.littleEndian_bytes64]

private theorem toBytes_ofInt64_eq (x : Int) :
    Int.toBytes 8 (BitVec.ofInt 64 x).toInt = Int.toBytes 8 x := by
  rw [← Int.toBytes_emod 8, ← Int.toBytes_emod 8 x]
  congr 1
  simp only [Int.take, BitVec.toInt_eq_msb_cond]
  have hpos : (0 : Int) < 2 ^ 64 := Int.pow_pos (by decide)
  have hx : ((BitVec.ofInt 64 x).toNat : Int) = x % (2 ^ 64 : Int) := by
    rw [BitVec.toNat_ofInt]
    exact Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.ne_of_gt hpos))
  rw [hx]
  cases (BitVec.ofInt 64 x).msb
  · simp
  · simp only [↓reduceIte]
    rw [show (2 : Int) ^ 64 = ((2 ^ 64 : Nat) : Int) from rfl, Int.sub_emod_right, Int.emod_emod]

theorem bytes_to_words64 :
    ∀ (m : Nat) (bs : List UInt8),
      bs.length = 8 * m → ∃ xs : List (BitVec 64), xs.length = m ∧ bytes64 xs = bs
  | 0, [], _ => ⟨[], rfl, rfl⟩
  | 0, _ :: _, hlen => by simp at hlen
  | m + 1, bs, hlen => by
    have h8 : 8 ≤ bs.length := by omega
    let bs1 := bs.take 8
    let bs2 := bs.drop 8
    have hlen1 : bs1.length = 8 := List.length_take_of_le h8
    have hlen2 : bs2.length = 8 * m := by dsimp [bs2]; rw [List.length_drop, hlen]; omega
    obtain ⟨xs, hxs, hbx⟩ := bytes_to_words64 m bs2 hlen2
    let w : BitVec 64 := BitVec.ofInt 64 (Int.ofBytes bs1)
    refine ⟨w :: xs, by simp [hxs], ?_⟩
    change Int.toBytes 8 w.toInt ++ bytes64 xs = bs
    rw [hbx, show Int.toBytes 8 w.toInt = bs1 from by
      dsimp only [w]
      rw [toBytes_ofInt64_eq]
      have htb := Int.toBytes_ofBytes_all bs1
      rwa [hlen1] at htb]
    exact List.take_append_drop 8 bs

private theorem bytesOf_i64_eq_bytes64 (xs : List (BitVec 64)) :
    bytesOf (t := i64) xs = bytes64 xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    change Int.toBytes 8 ((toBits i64 x).setWidth 64).toInt ++ bytesOf (t := i64) rest =
      Int.toBytes 8 x.toInt ++ bytes64 rest
    rw [ih]; rfl

theorem array64_eq_bytes_pred (p : BitVec 64) (xs : List (BitVec 64))
    (hfit : 8 * xs.length ≤ 2 ^ 64) :
    array64 p xs = Eq ((bytes64 xs).At p) := by
  funext m; apply propext; constructor
  · intro hm
    rw [array64_eq_array] at hm
    exact ((array_eq_bytesOf (t := i64) p xs hfit hm).trans
      (congrArg (·.At p) (bytesOf_i64_eq_bytes64 xs))).symm
  · intro hm; rw [← hm]; exact array64_bytes p xs hfit

theorem eq_At_to_array64 {p : BitVec 64} {bs : List UInt8} (k : Nat)
    (hk : 8 * k ≤ 2 ^ 64) (hlen : bs.length = 8 * k) :
    ∃ xs : List (BitVec 64),
      xs.length = k ∧ limbsVal xs = leBytesToNat bs ∧ Eq (bs.At p) = array64 p xs := by
  obtain ⟨xs, hxs, hbx⟩ := bytes_to_words64 k bs hlen
  refine ⟨xs, hxs, ?_, ?_⟩
  · rw [← hbx, leBytesToNat_bytes64]
  · rw [array64_eq_bytes_pred p xs (hxs ▸ hk), hbx]

theorem eq_At_to_array64_4 {p : BitVec 64} {bs : List UInt8} (h : bs.length = 32) :
    ∃ xs : List (BitVec 64),
      xs.length = 4 ∧ limbsVal xs = leBytesToNat bs ∧ Eq (bs.At p) = array64 p xs :=
  eq_At_to_array64 4 (by decide) h

theorem eq_At_to_array64_8 {p : BitVec 64} {bs : List UInt8} (h : bs.length = 64) :
    ∃ xs : List (BitVec 64),
      xs.length = 8 ∧ limbsVal xs = leBytesToNat bs ∧ Eq (bs.At p) = array64 p xs :=
  eq_At_to_array64 8 (by decide) h

theorem eq_At_to_array64_16 {p : BitVec 64} {bs : List UInt8} (h : bs.length = 128) :
    ∃ xs : List (BitVec 64),
      xs.length = 16 ∧ limbsVal xs = leBytesToNat bs ∧ Eq (bs.At p) = array64 p xs :=
  eq_At_to_array64 16 (by decide) h

theorem extPointBytes_length (P : ExtPoint) : (extPointBytes P).length = 128 := by
  simp [extPointBytes, natToLEBytes_length]

theorem bytes64_append (xs ys : List (BitVec 64)) :
    bytes64 (xs ++ ys) = bytes64 xs ++ bytes64 ys := by
  simp [bytes64, List.flatMap_append]

private theorem extPointBytes_eq_bytes64
    (x0 x1 x2 x3 y0 y1 y2 y3 z0 z1 z2 z3 t0 t1 t2 t3 : BitVec 64)
    {P : ExtPoint} (h : ptLimbsOk x0 x1 x2 x3 y0 y1 y2 y3 z0 z1 z2 z3 t0 t1 t2 t3 P) :
    bytes64 [x0, x1, x2, x3, y0, y1, y2, y3, z0, z1, z2, z3, t0, t1, t2, t3] =
      extPointBytes P := by
  have hx := bytes64_4_eq_natToLEBytes [x0, x1, x2, x3] rfl
  have hy := bytes64_4_eq_natToLEBytes [y0, y1, y2, y3] rfl
  have hz := bytes64_4_eq_natToLEBytes [z0, z1, z2, z3] rfl
  have ht := bytes64_4_eq_natToLEBytes [t0, t1, t2, t3] rfl
  rcases h with ⟨hX, _, hY, _, hZ, _, hT, _⟩
  rw [hX] at hx; rw [hY] at hy; rw [hZ] at hz; rw [hT] at ht
  have hcat : [x0, x1, x2, x3, y0, y1, y2, y3, z0, z1, z2, z3, t0, t1, t2, t3] =
      [x0, x1, x2, x3] ++ ([y0, y1, y2, y3] ++ ([z0, z1, z2, z3] ++ [t0, t1, t2, t3])) := rfl
  rw [hcat, bytes64_append, bytes64_append, bytes64_append, hx, hy, hz, ht]
  simp [extPointBytes, List.append_assoc]

theorem natToLEBytes_32_eq_bytes64 {c : Nat} (hc : c < p25519) :
    ∃ xs : List (BitVec 64),
      xs.length = 4 ∧ limbsVal xs = c ∧ bytes64 xs = natToLEBytes 32 c := by
  obtain ⟨xs, hlen, hbx⟩ := bytes_to_words64 4 (natToLEBytes 32 c) (natToLEBytes_length 32 c)
  refine ⟨xs, hlen, ?_, hbx⟩
  rw [← leBytesToNat_bytes64 xs, hbx, leBytesToNat_natToLEBytes]
  have hp : p25519 < 2 ^ (8 * 32) := by decide
  exact Nat.mod_eq_of_lt (Nat.lt_trans hc hp)

theorem pointMemAt_to_extPointBytes {p : BitVec 64} {P : ExtPoint} {m : Mem 64}
    (hm : pointMemAt p P m) : (extPointBytes P).At p = m := by
  rcases hm with ⟨x0, x1, x2, x3, y0, y1, y2, y3, z0, z1, z2, z3, t0, t1, t2, t3, hpt, hmem⟩
  have hcb := extPointBytes_eq_bytes64 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hpt
  have hfit : 8 * ([x0, x1, x2, x3, y0, y1, y2, y3, z0, z1, z2, z3, t0, t1, t2, t3] :
      List (BitVec 64)).length ≤ 2 ^ 64 := by
    simp only [List.length_cons, List.length_nil]
    decide
  rw [array64_eq_bytes_pred p _ hfit, hcb] at hmem
  exact hmem

theorem list_take_drop_pt {P : ExtPoint} (hb : pointBounds P)
    {bs : List UInt8} (heq : bs = extPointBytes P) :
    leBytesToNat (bs.take 32) = P.X ∧
    leBytesToNat ((bs.drop 32).take 32) = P.Y ∧
    leBytesToNat ((bs.drop 64).take 32) = P.Z ∧
    leBytesToNat ((bs.drop 96).take 32) = P.T := by
  subst heq
  rcases hb with ⟨hX, hY, hZ, hT⟩
  have hp : p25519 < 2 ^ (8 * 32) := by decide
  have hl1 : (natToLEBytes 32 P.X).length = 32 := natToLEBytes_length 32 _
  have hl2 : (natToLEBytes 32 P.Y).length = 32 := natToLEBytes_length 32 _
  have hl3 : (natToLEBytes 32 P.Z).length = 32 := natToLEBytes_length 32 _
  dsimp only [extPointBytes]
  rw [show (natToLEBytes 32 P.X ++ natToLEBytes 32 P.Y ++ natToLEBytes 32 P.Z ++
        natToLEBytes 32 P.T).take 32 = natToLEBytes 32 P.X from by
      rw [List.append_assoc, List.append_assoc, List.take_left' hl1]]
  rw [show ((natToLEBytes 32 P.X ++ natToLEBytes 32 P.Y ++ natToLEBytes 32 P.Z ++
        natToLEBytes 32 P.T).drop 32).take 32 = natToLEBytes 32 P.Y from by
      rw [List.append_assoc, List.append_assoc, List.drop_left' hl1, List.take_left' hl2]]
  rw [show ((natToLEBytes 32 P.X ++ natToLEBytes 32 P.Y ++ natToLEBytes 32 P.Z ++
        natToLEBytes 32 P.T).drop 64).take 32 = natToLEBytes 32 P.Z from by
      rw [List.append_assoc, List.append_assoc, show (64 : Nat) = 32 + 32 from rfl,
        ← List.drop_drop, List.drop_left' hl1, List.drop_left' hl2, List.take_left' hl3]]
  rw [show ((natToLEBytes 32 P.X ++ natToLEBytes 32 P.Y ++ natToLEBytes 32 P.Z ++
        natToLEBytes 32 P.T).drop 96).take 32 = natToLEBytes 32 P.T from by
      rw [show (96 : Nat) = 32 + 32 + 32 from rfl, ← List.drop_drop, ← List.drop_drop,
        List.append_assoc, List.append_assoc, List.drop_left' hl1, List.drop_left' hl2,
        List.drop_left' hl3, List.take_of_length_le (Nat.le_of_eq (natToLEBytes_length 32 _))]]
  simp only [leBytesToNat_natToLEBytes]
  exact ⟨Nat.mod_eq_of_lt (Nat.lt_trans hX hp), Nat.mod_eq_of_lt (Nat.lt_trans hY hp),
    Nat.mod_eq_of_lt (Nat.lt_trans hZ hp), Nat.mod_eq_of_lt (Nat.lt_trans hT hp)⟩

theorem extPointBytes_to_pointMemAt {p : BitVec 64} {P : ExtPoint} (hb : pointBounds P) :
    Eq ((extPointBytes P).At p) = pointMemAt p P := by
  rcases hb with ⟨hX, hY, hZ, hT⟩
  obtain ⟨xs, hxL, hxV, hxB⟩ := natToLEBytes_32_eq_bytes64 hX
  obtain ⟨ys, hyL, hyV, hyB⟩ := natToLEBytes_32_eq_bytes64 hY
  obtain ⟨zs, hzL, hzV, hzB⟩ := natToLEBytes_32_eq_bytes64 hZ
  obtain ⟨ts, htL, htV, htB⟩ := natToLEBytes_32_eq_bytes64 hT
  obtain ⟨x0, x1, x2, x3, rfl⟩ := X25519.list4_bv_eq hxL
  obtain ⟨y0, y1, y2, y3, rfl⟩ := X25519.list4_bv_eq hyL
  obtain ⟨z0, z1, z2, z3, rfl⟩ := X25519.list4_bv_eq hzL
  obtain ⟨t0, t1, t2, t3, rfl⟩ := X25519.list4_bv_eq htL
  have h16 : extPointBytes P =
      bytes64 [x0, x1, x2, x3, y0, y1, y2, y3, z0, z1, z2, z3, t0, t1, t2, t3] := by
    have hpt : ptLimbsOk x0 x1 x2 x3 y0 y1 y2 y3 z0 z1 z2 z3 t0 t1 t2 t3 P :=
      ⟨hxV, hX, hyV, hY, hzV, hZ, htV, hT⟩
    exact (extPointBytes_eq_bytes64 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hpt).symm
  have hfit : 8 * ([x0, x1, x2, x3, y0, y1, y2, y3, z0, z1, z2, z3, t0, t1, t2, t3] :
      List (BitVec 64)).length ≤ 2 ^ 64 := by
    simp only [List.length_cons, List.length_nil]
    decide
  funext m; apply propext; constructor
  · intro hm
    rw [h16, ← array64_eq_bytes_pred p _ hfit] at hm
    exact ⟨x0, x1, x2, x3, y0, y1, y2, y3, z0, z1, z2, z3, t0, t1, t2, t3,
      ⟨hxV, hX, hyV, hY, hzV, hZ, htV, hT⟩, hm⟩
  · exact pointMemAt_to_extPointBytes

/-! ## 4. Shared WP Combinators, Frame Split/Join Helpers, and Field Micro-Steps -/

end

@[expose] public section

def tmpMem4 (p : BitVec 64) (R : Mem 64 → Prop) (m : Mem 64) : Prop :=
  ∃ tmp : List (BitVec 64), tmp.length = 4 ∧ (array64 p tmp ⋆ R) m

end

public section

theorem array64_split_4_4 (p : BitVec 64) (xs : List (BitVec 64)) (hlen : xs.length = 8) :
    ∃ a b : List (BitVec 64), a.length = 4 ∧ b.length = 4 ∧ xs = a ++ b ∧
      array64 p xs = (array64 p a ⋆ array64 (p + 32#64) b) := by
  refine ⟨xs.take 4, xs.drop 4, ?_, ?_, (List.take_append_drop 4 xs).symm, ?_⟩
  · simp [List.length_take, hlen]
  · simp [List.length_drop, hlen]
  · have ht : (xs.take 4).length = 4 := by simp [List.length_take, hlen]
    have ha := array64_append p (xs.take 4) (xs.drop 4)
    rw [List.take_append_drop, ht] at ha
    exact ha

theorem array64_split_16 (p : BitVec 64) (xs : List (BitVec 64)) (hlen : xs.length = 16) :
    ∃ a b c d : List (BitVec 64),
      a.length = 4 ∧ b.length = 4 ∧ c.length = 4 ∧ d.length = 4 ∧ xs = a ++ b ++ c ++ d ∧
      array64 p xs =
        (array64 p a ⋆ array64 (p + 32#64) b ⋆
          array64 (p + 64#64) c ⋆ array64 (p + 96#64) d) := by
  let a := xs.take 4
  let r1 := xs.drop 4
  have hl_a : a.length = 4 := by simp [a, List.length_take, hlen]
  have hl_r1 : r1.length = 12 := by simp [r1, List.length_drop, hlen]
  let b := r1.take 4
  let r2 := r1.drop 4
  have hl_b : b.length = 4 := by simp [b, List.length_take, hl_r1]
  have hl_r2 : r2.length = 8 := by simp [r2, List.length_drop, hl_r1]
  let c := r2.take 4
  let d := r2.drop 4
  have hl_c : c.length = 4 := by simp [c, List.length_take, hl_r2]
  have hl_d : d.length = 4 := by simp [d, List.length_drop, hl_r2]
  have hxs : xs = a ++ b ++ c ++ d := by
    calc xs = a ++ r1 := (List.take_append_drop 4 xs).symm
      _ = a ++ (b ++ r2) := by rw [← List.take_append_drop 4 r1]
      _ = a ++ (b ++ (c ++ d)) := by rw [← List.take_append_drop 4 r2]
      _ = a ++ b ++ c ++ d := by simp [List.append_assoc]
  refine ⟨a, b, c, d, hl_a, hl_b, hl_c, hl_d, hxs, ?_⟩
  rw [hxs, List.append_assoc, List.append_assoc]
  rw [array64_append, hl_a, show BitVec.ofNat 64 (8 * 4) = 32#64 from rfl]
  rw [array64_append, hl_b, show BitVec.ofNat 64 (8 * 4) = 32#64 from rfl]
  rw [array64_append, hl_c, show BitVec.ofNat 64 (8 * 4) = 32#64 from rfl]
  have h64 : (p + 32#64) + 32#64 = p + 64#64 := by bv_omega
  have h96 : (p + 64#64) + 32#64 = p + 96#64 := by bv_omega
  rw [h64, h96, sep_assoc, sep_assoc]

private theorem array64_join_16 (p : BitVec 64) (a b c d : List (BitVec 64))
    (ha : a.length = 4) (hb : b.length = 4) (hc : c.length = 4) :
    (array64 p a ⋆ array64 (p + 32#64) b ⋆ array64 (p + 64#64) c ⋆ array64 (p + 96#64) d) =
      array64 p (a ++ b ++ c ++ d) := by
  have h64 : p + 64#64 = (p + 32#64) + 32#64 := by bv_omega
  have h96 : p + 96#64 = (p + 32#64 + 32#64) + 32#64 := by bv_omega
  rw [List.append_assoc, List.append_assoc]
  rw [array64_append, ha, show BitVec.ofNat 64 (8 * 4) = 32#64 from rfl]
  rw [array64_append, hb, show BitVec.ofNat 64 (8 * 4) = 32#64 from rfl]
  rw [array64_append, hc, show BitVec.ofNat 64 (8 * 4) = 32#64 from rfl]
  rw [← h64]
  have h96' : p + 64#64 + 32#64 = p + 96#64 := by bv_omega
  rw [h96', sep_assoc, sep_assoc]

private theorem sep_4chunks_swap0 {p : BitVec 64} {a b c d : List (BitVec 64)}
    {R : Mem 64 → Prop} :
    (array64 p a ⋆ array64 (p + 32#64) b ⋆ array64 (p + 64#64) c ⋆ array64 (p + 96#64) d ⋆ R) =
      (array64 p a ⋆ (array64 (p + 32#64) b ⋆ array64 (p + 64#64) c ⋆
        array64 (p + 96#64) d ⋆ R)) := by
  simp only [sep_assoc]

theorem const4K_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (c0 c1 c2 c3 : BitVec 64)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val Cont rs) :
    wp Γ Q X (k c0 c1 c2 c3) m → wp Γ Q X (const4K c0 c1 c2 c3 k) m := by
  intro hk; unfold const4K; t_wp_unfold; exact hk

theorem sep_ac {P Q : Mem 64 → Prop} (h : P = Q) {m : Mem 64} : P m → Q m :=
  fun hm => h ▸ hm

theorem readPointMem_elim {m : Mem 64} {p : BitVec 64} {P : ExtPoint}
    (hb : pointBounds P) (hr : readPointMem p P m) :
    ∃ x0 x1 x2 x3 y0 y1 y2 y3 z0 z1 z2 z3 t0 t1 t2 t3 Rf,
      ptLimbsOk x0 x1 x2 x3 y0 y1 y2 y3 z0 z1 z2 z3 t0 t1 t2 t3 P ∧
      (array64 p [x0, x1, x2, x3] ⋆ array64 (p + 32#64) [y0, y1, y2, y3] ⋆
        array64 (p + 64#64) [z0, z1, z2, z3] ⋆ array64 (p + 96#64) [t0, t1, t2, t3] ⋆ Rf) m := by
  rcases hr with ⟨Rf, hm⟩
  rw [← extPointBytes_to_pointMemAt hb] at hm
  rcases hb with ⟨hX, hY, hZ, hT⟩
  obtain ⟨xs, hxL, hxV, _⟩ := natToLEBytes_32_eq_bytes64 hX
  obtain ⟨ys, hyL, hyV, _⟩ := natToLEBytes_32_eq_bytes64 hY
  obtain ⟨zs, hzL, hzV, _⟩ := natToLEBytes_32_eq_bytes64 hZ
  obtain ⟨ts, htL, htV, _⟩ := natToLEBytes_32_eq_bytes64 hT
  obtain ⟨x0, x1, x2, x3, rfl⟩ := X25519.list4_bv_eq hxL
  obtain ⟨y0, y1, y2, y3, rfl⟩ := X25519.list4_bv_eq hyL
  obtain ⟨z0, z1, z2, z3, rfl⟩ := X25519.list4_bv_eq hzL
  obtain ⟨t0, t1, t2, t3, rfl⟩ := X25519.list4_bv_eq htL
  have hpt : ptLimbsOk x0 x1 x2 x3 y0 y1 y2 y3 z0 z1 z2 z3 t0 t1 t2 t3 P :=
    ⟨hxV, hX, hyV, hY, hzV, hZ, htV, hT⟩
  have hfit : 8 * ([x0, x1, x2, x3, y0, y1, y2, y3, z0, z1, z2, z3, t0, t1, t2, t3] :
      List (BitVec 64)).length ≤ 2 ^ 64 := by
    simp only [List.length_cons, List.length_nil]
    decide
  rw [← extPointBytes_eq_bytes64 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hpt,
    ← array64_eq_bytes_pred p _ hfit] at hm
  have h16 : [x0, x1, x2, x3, y0, y1, y2, y3, z0, z1, z2, z3, t0, t1, t2, t3] =
      [x0, x1, x2, x3] ++ [y0, y1, y2, y3] ++ [z0, z1, z2, z3] ++ [t0, t1, t2, t3] := rfl
  rw [h16, ← array64_join_16 p [x0, x1, x2, x3] [y0, y1, y2, y3] [z0, z1, z2, z3] [t0, t1, t2, t3]
    rfl rfl rfl] at hm
  exact ⟨x0, x1, x2, x3, y0, y1, y2, y3, z0, z1, z2, z3, t0, t1, t2, t3, Rf, hpt, hm⟩

private theorem load96K_of_read {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p : BitVec 64} {P : ExtPoint} (hb : pointBounds P) (hr : readPointMem p P m)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
         BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
         BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val Cont rs) :
    (∀ x0 x1 x2 x3 y0 y1 y2 y3 z0 z1 z2 z3,
      limbsVal [x0, x1, x2, x3] = P.X → P.X < p25519 →
      limbsVal [y0, y1, y2, y3] = P.Y → P.Y < p25519 →
      limbsVal [z0, z1, z2, z3] = P.Z → P.Z < p25519 →
      wp Γ Q X (k x0 x1 x2 x3 y0 y1 y2 y3 z0 z1 z2 z3) m) →
    wp Γ Q X (Bignum.load4K p fun x0 x1 x2 x3 =>
      Expr.let_ (op2 (OpCode.add i64) (Arg.var p) (Arg.imm 32)) fun p1 =>
        Bignum.load4K p1.fst fun y0 y1 y2 y3 =>
          Expr.let_ (op2 (OpCode.add i64) (Arg.var p) (Arg.imm 64)) fun p2 =>
            Bignum.load4K p2.fst fun z0 z1 z2 z3 =>
              k x0 x1 x2 x3 y0 y1 y2 y3 z0 z1 z2 z3) m := by
  intro hk
  obtain ⟨x0, x1, x2, x3, y0, y1, y2, y3, z0, z1, z2, z3, t0, t1, t2, t3, Rf,
    ⟨hx, hxlt, hy, hylt, hz, hzlt, _, _⟩, hm⟩ := readPointMem_elim hb hr
  refine load4K_spec x0 x1 x2 x3 (R := array64 (p + 32#64) _ ⋆ array64 (p + 64#64) _ ⋆
    array64 (p + 96#64) _ ⋆ Rf) (sep_ac (by ac_rfl) hm) ?_
  t_wp_unfold
  refine load4K_spec y0 y1 y2 y3 (R := array64 p _ ⋆ array64 (p + 64#64) _ ⋆
    array64 (p + 96#64) _ ⋆ Rf)
    (sep_ac (by simp only [show (32#64 : BitVec 64) = 32 from rfl]; ac_rfl) hm) ?_
  t_wp_unfold
  refine load4K_spec z0 z1 z2 z3 (R := array64 p _ ⋆ array64 (p + 32#64) _ ⋆
    array64 (p + 96#64) _ ⋆ Rf)
    (sep_ac (by simp only [show (64#64 : BitVec 64) = 64 from rfl]; ac_rfl) hm) ?_
  exact hk x0 x1 x2 x3 y0 y1 y2 y3 z0 z1 z2 z3 hx hxlt hy hylt hz hzlt

theorem load128K_of_read {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p : BitVec 64} {P : ExtPoint} (hb : pointBounds P) (hr : readPointMem p P m)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
         BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
         BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
         BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val Cont rs) :
    (∀ x0 x1 x2 x3 y0 y1 y2 y3 z0 z1 z2 z3 t0 t1 t2 t3,
      ptLimbsOk x0 x1 x2 x3 y0 y1 y2 y3 z0 z1 z2 z3 t0 t1 t2 t3 P →
      wp Γ Q X (k x0 x1 x2 x3 y0 y1 y2 y3 z0 z1 z2 z3 t0 t1 t2 t3) m) →
    wp Γ Q X (load128K p k) m := by
  intro hk
  obtain ⟨x0, x1, x2, x3, y0, y1, y2, y3, z0, z1, z2, z3, t0, t1, t2, t3, Rf, hpt, hm⟩ :=
    readPointMem_elim hb hr
  unfold load128K
  refine load4K_spec x0 x1 x2 x3 (R := array64 (p + 32#64) _ ⋆ array64 (p + 64#64) _ ⋆
    array64 (p + 96#64) _ ⋆ Rf) (sep_ac (by ac_rfl) hm) ?_
  t_wp_unfold
  refine load4K_spec y0 y1 y2 y3 (R := array64 p _ ⋆ array64 (p + 64#64) _ ⋆
    array64 (p + 96#64) _ ⋆ Rf)
    (sep_ac (by simp only [show (32#64 : BitVec 64) = 32 from rfl]; ac_rfl) hm) ?_
  t_wp_unfold
  refine load4K_spec z0 z1 z2 z3 (R := array64 p _ ⋆ array64 (p + 32#64) _ ⋆
    array64 (p + 96#64) _ ⋆ Rf)
    (sep_ac (by simp only [show (64#64 : BitVec 64) = 64 from rfl]; ac_rfl) hm) ?_
  t_wp_unfold
  refine load4K_spec t0 t1 t2 t3 (R := array64 p _ ⋆ array64 (p + 32#64) _ ⋆
    array64 (p + 64#64) _ ⋆ Rf)
    (sep_ac (by simp only [show (96#64 : BitVec 64) = 96 from rfl]; ac_rfl) hm) ?_
  exact hk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hpt

theorem store128K_of_chunks {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64}
    {p : BitVec 64} {a b c d : List (BitVec 64)} {R : Mem 64 → Prop}
    (ha : a.length = 4) (hb : b.length = 4) (hc : c.length = 4) (hd : d.length = 4)
    (hm : (array64 p a ⋆ array64 (p + 32#64) b ⋆ array64 (p + 64#64) c ⋆
      array64 (p + 96#64) d ⋆ R) m)
    {x0 x1 x2 x3 y0 y1 y2 y3 z0 z1 z2 z3 t0 t1 t2 t3 : BitVec 64} {P : ExtPoint}
    (hpt : ptLimbsOk x0 x1 x2 x3 y0 y1 y2 y3 z0 z1 z2 z3 t0 t1 t2 t3 P)
    (k : Expr Val Cont rs)
    (hk : ∀ m', (pointMemAt p P ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (store128K p x0 x1 x2 x3 y0 y1 y2 y3 z0 z1 z2 z3 t0 t1 t2 t3 k) m := by
  unfold store128K
  refine store4K_spec ha (R := array64 (p + 32#64) b ⋆ array64 (p + 64#64) c ⋆
    array64 (p + 96#64) d ⋆ R) (by simpa [sep_assoc] using hm) fun m1 hm1 => ?_
  t_wp_unfold
  refine store4K_spec hb (R := array64 p [x0, x1, x2, x3] ⋆ array64 (p + 64#64) c ⋆
    array64 (p + 96#64) d ⋆ R)
    (sep_ac (by
      simp only [show (32#64 : BitVec 64) = 32 from rfl]
      ac_rfl) hm1) fun m2 hm2 => ?_
  t_wp_unfold
  refine store4K_spec hc (R := array64 p [x0, x1, x2, x3] ⋆ array64 (p + 32#64) [y0, y1, y2, y3] ⋆
    array64 (p + 96#64) d ⋆ R)
    (sep_ac (by
      simp only [show (32#64 : BitVec 64) = 32 from rfl, show (64#64 : BitVec 64) = 64 from rfl]
      ac_rfl) hm2) fun m3 hm3 => ?_
  t_wp_unfold
  refine store4K_spec hd (R := array64 p [x0, x1, x2, x3] ⋆ array64 (p + 32#64) [y0, y1, y2, y3] ⋆
    array64 (p + 64#64) [z0, z1, z2, z3] ⋆ R)
    (sep_ac (by
      simp only [show (64#64 : BitVec 64) = 64 from rfl, show (96#64 : BitVec 64) = 96 from rfl]
      ac_rfl) hm3) fun m4 hm4 => ?_
  apply hk m4
  have heq2 : (array64 p [x0, x1, x2, x3] ⋆ array64 (p + 32#64) [y0, y1, y2, y3] ⋆
      array64 (p + 64#64) [z0, z1, z2, z3] ⋆ array64 (p + 96#64) [t0, t1, t2, t3]) =
      array64 p [x0, x1, x2, x3, y0, y1, y2, y3, z0, z1, z2, z3, t0, t1, t2, t3] :=
    array64_join_16 p [x0, x1, x2, x3] [y0, y1, y2, y3] [z0, z1, z2, z3]
      [t0, t1, t2, t3] rfl rfl rfl
  have hm4' :
      (array64 p [x0, x1, x2, x3, y0, y1, y2, y3, z0, z1, z2, z3, t0, t1, t2, t3] ⋆ R) m4 :=
    sep_ac (by
      rw [← heq2]
      simp only [show (96#64 : BitVec 64) = 96 from rfl]
      ac_rfl) hm4
  exact sep_mono (fun m' h => ⟨x0, x1, x2, x3, y0, y1, y2, y3, z0, z1, z2, z3,
    t0, t1, t2, t3, hpt, h⟩) hm4'

theorem bv_eq4_iff (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) :
    (((a0 ^^^ b0) ||| (a1 ^^^ b1)) ||| ((a2 ^^^ b2) ||| (a3 ^^^ b3)) == 0#64) = true ↔
      (a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3) := by
  rw [beq_iff_eq, BitVec.or_eq_zero_iff, BitVec.or_eq_zero_iff, BitVec.or_eq_zero_iff,
    BitVec.xor_eq_zero_iff, BitVec.xor_eq_zero_iff, BitVec.xor_eq_zero_iff,
    BitVec.xor_eq_zero_iff]
  simp [and_assoc]

private theorem limbsVal4_inj {a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64} :
    limbsVal [a0, a1, a2, a3] = limbsVal [b0, b1, b2, b3] ↔
      (a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3) := by
  constructor
  · intro h
    simp only [limbsVal4_eq] at h
    have ha0 := a0.isLt; have ha1 := a1.isLt; have ha2 := a2.isLt; have ha3 := a3.isLt
    have hb0 := b0.isLt; have hb1 := b1.isLt; have hb2 := b2.isLt; have hb3 := b3.isLt
    have h0 : a0.toNat = b0.toNat := by omega
    have h1 : a1.toNat = b1.toNat := by omega
    have h2 : a2.toNat = b2.toNat := by omega
    have h3 : a3.toNat = b3.toNat := by omega
    exact ⟨BitVec.eq_of_toNat_eq h0, BitVec.eq_of_toNat_eq h1,
      BitVec.eq_of_toNat_eq h2, BitVec.eq_of_toNat_eq h3⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩; rfl

theorem feEq4K_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (k : Bool → Expr Val Cont rs) :
    (∀ eq : Bool, (eq = true ↔ limbsVal [a0, a1, a2, a3] = limbsVal [b0, b1, b2, b3]) →
      wp Γ Q X (k eq) m) →
    wp Γ Q X (feEq4K a0 a1 a2 a3 b0 b1 b2 b3 k) m := by
  intro hk
  unfold feEq4K; t_wp_unfold
  refine hk _ ?_
  rw [show (((a0 ^^^ b0) ||| (a1 ^^^ b1)) ||| ((a2 ^^^ b2) ||| (a3 ^^^ b3))) =
    ((a0 ^^^ b0) ||| (a1 ^^^ b1)) ||| ((a2 ^^^ b2) ||| (a3 ^^^ b3)) from rfl]
  rw [limbsVal4_inj]
  have h := bv_eq4_iff a0 a1 a2 a3 b0 b1 b2 b3
  simpa using h

theorem condSubLK_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (x0 x1 x2 x3 : BitVec 64)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val Cont rs) :
    (∀ r0 r1 r2 r3 : BitVec 64,
      limbsVal [r0, r1, r2, r3] =
        (if limbsVal [x0, x1, x2, x3] < edL then limbsVal [x0, x1, x2, x3]
         else limbsVal [x0, x1, x2, x3] - edL) →
      wp Γ Q X (k r0 r1 r2 r3) m) →
    wp Γ Q X (condSubLK x0 x1 x2 x3 k) m := by
  intro hk
  unfold condSubLK
  refine wp_subb _ _ _ _ fun d0 w0 hd0 => ?_
  refine wp_subb _ _ _ _ fun d1 w1 hd1 => ?_
  refine wp_subb _ _ _ _ fun d2 w2 hd2 => ?_
  refine wp_subb _ _ _ _ fun d3 w3 hd3 => ?_
  refine select4K_spec w3 x0 x1 x2 x3 d0 d1 d2 d3 _ ?_
  have hsubEq : limbsVal [d0, d1, d2, d3] + edL =
      limbsVal [x0, x1, x2, x3] + w3.toNat * 2 ^ 256 := by
    rw [← edL_limbs]
    dsimp only [Arg.val] at hd0 hd1 hd2 hd3
    simp only [Bool.toNat_false, Nat.add_zero] at hd0
    simp only [limbsVal4_eq]
    have h64 : (2 : Nat) ^ 256 = 2 ^ 64 * (2 ^ 64 * (2 ^ 64 * 2 ^ 64)) := by decide
    omega
  by_cases hw : w3 = true
  · simp only [hw, ↓reduceIte]
    refine hk x0 x1 x2 x3 ?_
    have hlt : limbsVal [x0, x1, x2, x3] < edL := by
      have hw1 : w3.toNat = 1 := by simp [hw]
      have hdlt : limbsVal [d0, d1, d2, d3] < 2 ^ 256 := limbsVal4_lt_pow256 d0 d1 d2 d3
      omega
    simp only [hlt, ↓reduceIte]
  · have hwf : w3 = false := Bool.eq_false_iff.mpr hw
    simp only [hwf, Bool.false_eq_true, ↓reduceIte]
    refine hk d0 d1 d2 d3 ?_
    have hw0 : w3.toNat = 0 := by simp [hwf]
    have hnlt : ¬ (limbsVal [x0, x1, x2, x3] < edL) := by omega
    simp only [hnlt, ↓reduceIte]
    omega

private theorem bv_or_60_4 (a b : BitVec 64) :
    ((a >>> 60) ||| (b <<< 4)).toNat = a.toNat / 2 ^ 60 + 16 * (b.toNat % 2 ^ 60) := by
  have hdisj : (a >>> 60) &&& (b <<< 4) = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_zero]
    by_cases h4 : i < 4
    · simp [h4]
    · have ha : a.getLsbD (60 + i) = false := BitVec.getLsbD_of_ge a (60 + i) (by omega)
      simp [ha]
  have hadd : (a >>> 60) + (b <<< 4) = (a >>> 60) ||| (b <<< 4) :=
    BitVec.add_eq_or_of_and_eq_zero (a >>> 60) (b <<< 4) hdisj
  have hto : ((a >>> 60) ||| (b <<< 4)).toNat = ((a >>> 60) + (b <<< 4)).toNat := by rw [← hadd]
  rw [hto, BitVec.toNat_add, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft]
  have ha : a.toNat >>> 60 = a.toNat / 2 ^ 60 := Nat.shiftRight_eq_div_pow _ _
  have hb : b.toNat <<< 4 = b.toNat * 2 ^ 4 := Nat.shiftLeft_eq _ _
  rw [ha, hb]
  have hlt1 : a.toNat / 2 ^ 60 < 16 := by have := a.isLt; omega
  have hlt2 : b.toNat * 2 ^ 4 % 2 ^ 64 = 16 * (b.toNat % 2 ^ 60) := by
    have hp : (2 : Nat) ^ 64 = 2 ^ 4 * 2 ^ 60 := by decide
    rw [hp, Nat.mul_comm b.toNat (2 ^ 4), Nat.mul_mod_mul_left]
  rw [hlt2]
  exact Nat.mod_eq_of_lt (by omega)

theorem shr252To3K_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (w0 w1 w2 w3 w4 w5 w6 : BitVec 64) (hw6 : w6.toNat < 2 ^ 60)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → Expr Val Cont rs) :
    (∀ r0 r1 r2 : BitVec 64,
      limbsVal [r0, r1, r2] = limbsVal [w0, w1, w2, w3, w4, w5, w6] / 2 ^ 252 →
      wp Γ Q X (k r0 r1 r2) m) →
    wp Γ Q X (shr252To3K w3 w4 w5 w6 k) m := by
  intro hk
  unfold shr252To3K; t_wp_unfold
  refine hk _ _ _ ?_
  simp only [limbsVal, Nat.mul_zero, Nat.add_zero]
  rw [bv_or_60_4 w3 w4, bv_or_60_4 w4 w5, bv_or_60_4 w5 w6, Nat.mod_eq_of_lt hw6]
  have hp60 : (2 : Nat) ^ 64 = 16 * 2 ^ 60 := by decide
  have hp252 : (2 : Nat) ^ 252 = 2 ^ 64 * (2 ^ 64 * (2 ^ 64 * 2 ^ 60)) := by decide
  have hdm3 := Nat.mod_add_div w3.toNat (2 ^ 60)
  have hdm4 := Nat.mod_add_div w4.toNat (2 ^ 60)
  have hdm5 := Nat.mod_add_div w5.toNat (2 ^ 60)
  have hw0 := w0.isLt; have hw1 := w1.isLt; have hw2 := w2.isLt
  have hm3 : w3.toNat % 2 ^ 60 < 2 ^ 60 := Nat.mod_lt _ (Nat.two_pow_pos 60)
  omega

end

@[expose] public section

/-- Reusable field-op hypothesis wrappers over `Γ : Env`. -/
abbrev FeSqrHyp (Γ : Env) : Prop :=
  ∀ args m Q X, X25519.feSqrSpec args m Q X →
    Γ "fe_sqr" [i64, i64, i64, i64] [i64, i64, i64, i64] args m Q X

abbrev FeSqrNHyp (Γ : Env) : Prop :=
  ∀ args m Q X, X25519.feSqrNSpec args m Q X →
    Γ "fe_sqr_n" [i64, i64, i64, i64, i64] [i64, i64, i64, i64] args m Q X

abbrev FeMulHyp (Γ : Env) : Prop :=
  ∀ args m Q X, X25519.feMulPtSpec args m Q X →
    Γ "fe_mul_pt" [i64, i64, i64, i64, i64] [i64, i64, i64, i64] args m Q X

abbrev FeAddHyp (Γ : Env) : Prop :=
  ∀ args m Q X, X25519.feAddPtSpec args m Q X →
    Γ "fe_add_pt" [i64, i64, i64, i64, i64] [i64, i64, i64, i64] args m Q X

abbrev FeSubHyp (Γ : Env) : Prop :=
  ∀ args m Q X, X25519.feSubPtSpec args m Q X →
    Γ "fe_sub_pt" [i64, i64, i64, i64, i64] [i64, i64, i64, i64] args m Q X

abbrev FeInvHyp (Γ : Env) : Prop :=
  ∀ args m Q X, X25519.feInvSpec args m Q X →
    Γ "fe_inv" [i64, i64, i64, i64, i64] [i64, i64, i64, i64] args m Q X

end

public section

theorem stepFeSqr {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hSqr : FeSqrHyp Γ) (a0 a1 a2 a3 : BitVec 64)
    (k : Tup Val [i64, i64, i64, i64] → Expr Val Cont rs)
    (hk : ∀ r0 r1 r2 r3 : BitVec 64,
      limbsVal [r0, r1, r2, r3] = feSqr (limbsVal [a0, a1, a2, a3]) →
      limbsVal [r0, r1, r2, r3] < p25519 →
      wp Γ Q X (k (r0, r1, r2, r3, ())) m) :
    wp Γ Q X (@Expr.call Val Cont rs "fe_sqr" [i64, i64, i64, i64] [i64, i64, i64, i64]
      (Arg.var a0, Arg.var a1, Arg.var a2, Arg.var a3, ()) k) m := by
  refine wp_call_of_spec _ k (hSqr _ m _ X fun r0 r1 r2 r3 hr hlt => ?_)
  exact hk r0 r1 r2 r3 hr hlt

private theorem stepFeSqrN {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hSqrN : FeSqrNHyp Γ) (a0 a1 a2 a3 : BitVec 64) (n : Nat) (hn : 1 ≤ n) (hn64 : n < 2 ^ 64)
    (k : Tup Val [i64, i64, i64, i64] → Expr Val Cont rs)
    (hk : ∀ r0 r1 r2 r3 : BitVec 64,
      limbsVal [r0, r1, r2, r3] = feSqrN n (limbsVal [a0, a1, a2, a3]) →
      limbsVal [r0, r1, r2, r3] < p25519 →
      wp Γ Q X (k (r0, r1, r2, r3, ())) m) :
    wp Γ Q X (@Expr.call Val Cont rs "fe_sqr_n" [i64, i64, i64, i64, i64] [i64, i64, i64, i64]
      (Arg.var a0, Arg.var a1, Arg.var a2, Arg.var a3, Arg.imm (BitVec.ofNat 64 n), ()) k) m := by
  refine wp_call_of_spec _ k (hSqrN _ m _ X
    ⟨by simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64] using hn,
     fun r0 r1 r2 r3 hr hlt => ?_⟩)
  dsimp only [Arg.val] at hr
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64] at hr
  obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [hm'] at hr
  rw [feSqrN_succ_eq_x25519] at hr
  exact hk r0 r1 r2 r3 (hm'.symm ▸ hr) hlt

theorem stepFeMul {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {tmp : BitVec 64} {R : Mem 64 → Prop} (hMul : FeMulHyp Γ) (htmp : tmpMem4 tmp R m)
    (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val Cont rs)
    (hk : ∀ r0 r1 r2 r3 : BitVec 64, ∀ m',
      limbsVal [r0, r1, r2, r3] = feMul (limbsVal [a0, a1, a2, a3]) (limbsVal [b0, b1, b2, b3]) →
      limbsVal [r0, r1, r2, r3] < p25519 →
      tmpMem4 tmp R m' →
      wp Γ Q X (k r0 r1 r2 r3) m') :
    wp Γ Q X (X25519.callFeMulK tmp a0 a1 a2 a3 b0 b1 b2 b3 k) m := by
  rcases htmp with ⟨tmp0, hlen, hm⟩
  exact X25519.callFeMulK_spec hMul hlen hm a0 a1 a2 a3 b0 b1 b2 b3 k
    fun r0 r1 r2 r3 m' hr hlt hm' => hk r0 r1 r2 r3 m' hr hlt ⟨_, rfl, hm'⟩

theorem stepFeAdd {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {tmp : BitVec 64} {R : Mem 64 → Prop} (hAdd : FeAddHyp Γ) (htmp : tmpMem4 tmp R m)
    (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64)
    (ha : limbsVal [a0, a1, a2, a3] < p25519) (hb : limbsVal [b0, b1, b2, b3] < p25519)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val Cont rs)
    (hk : ∀ r0 r1 r2 r3 : BitVec 64, ∀ m',
      limbsVal [r0, r1, r2, r3] = feAdd (limbsVal [a0, a1, a2, a3]) (limbsVal [b0, b1, b2, b3]) →
      limbsVal [r0, r1, r2, r3] < p25519 →
      tmpMem4 tmp R m' →
      wp Γ Q X (k r0 r1 r2 r3) m') :
    wp Γ Q X (X25519.callFeAddK tmp a0 a1 a2 a3 b0 b1 b2 b3 k) m := by
  rcases htmp with ⟨tmp0, hlen, hm⟩
  exact X25519.callFeAddK_spec hAdd hlen hm a0 a1 a2 a3 b0 b1 b2 b3 ha hb k
    fun r0 r1 r2 r3 m' hr hlt hm' => hk r0 r1 r2 r3 m' hr hlt ⟨_, rfl, hm'⟩

theorem stepFeSub {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {tmp : BitVec 64} {R : Mem 64 → Prop} (hSub : FeSubHyp Γ) (htmp : tmpMem4 tmp R m)
    (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64)
    (ha : limbsVal [a0, a1, a2, a3] < p25519) (hb : limbsVal [b0, b1, b2, b3] < p25519)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val Cont rs)
    (hk : ∀ r0 r1 r2 r3 : BitVec 64, ∀ m',
      limbsVal [r0, r1, r2, r3] = feSub (limbsVal [a0, a1, a2, a3]) (limbsVal [b0, b1, b2, b3]) →
      limbsVal [r0, r1, r2, r3] < p25519 →
      tmpMem4 tmp R m' →
      wp Γ Q X (k r0 r1 r2 r3) m') :
    wp Γ Q X (X25519.callFeSubK tmp a0 a1 a2 a3 b0 b1 b2 b3 k) m := by
  rcases htmp with ⟨tmp0, hlen, hm⟩
  exact X25519.callFeSubK_spec hSub hlen hm a0 a1 a2 a3 b0 b1 b2 b3 ha hb k
    fun r0 r1 r2 r3 m' hr hlt hm' =>
      hk r0 r1 r2 r3 m' (hr.trans (feSub_eq_x25519 ha hb)) hlt ⟨_, rfl, hm'⟩

private theorem stepFeInv {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {tmp : BitVec 64} {R : Mem 64 → Prop} (hInv : FeInvHyp Γ) (htmp : tmpMem4 tmp R m)
    (z0 z1 z2 z3 : BitVec 64)
    (k : Tup Val [i64, i64, i64, i64] → Expr Val Cont rs)
    (hk : ∀ r0 r1 r2 r3 : BitVec 64, ∀ m',
      limbsVal [r0, r1, r2, r3] = feInv (limbsVal [z0, z1, z2, z3]) →
      limbsVal [r0, r1, r2, r3] < p25519 →
      tmpMem4 tmp R m' →
      wp Γ Q X (k (r0, r1, r2, r3, ())) m') :
    wp Γ Q X (@Expr.call Val Cont rs "fe_inv" [i64, i64, i64, i64, i64] [i64, i64, i64, i64]
      (Arg.var tmp, Arg.var z0, Arg.var z1, Arg.var z2, Arg.var z3, ()) k) m := by
  rcases htmp with ⟨tmp0, hlen, hm⟩
  refine wp_call_of_spec _ k (hInv _ m _ X
    ⟨tmp0, R, hlen, hm, fun r0 r1 r2 r3 tmp1 m' h1 hr hlt hm' => ?_⟩)
  exact hk r0 r1 r2 r3 m' (hr.trans (feInvChain_eq_x25519 _)) hlt ⟨tmp1, h1, hm'⟩

private theorem feSqr_mod_left (z : Nat) : feSqr (z % p25519) = feSqr z := by
  simp [feSqr, Nat.mul_mod]

private theorem feMul_mod_left (a z : Nat) : feMul (a % p25519) z = feMul a z := by
  simp [feMul, Nat.mul_mod]

private theorem feMul_mod_right (a z : Nat) : feMul a (z % p25519) = feMul a z := by
  simp [feMul, Nat.mul_mod]

private theorem feMul_comm (a b : Nat) : feMul a b = feMul b a := by
  simp [feMul, Nat.mul_comm]

theorem zero_limbs4 : limbsVal [0#64, 0#64, 0#64, 0#64] = 0 := by decide
theorem one_limbs4 : limbsVal [1#64, 0#64, 0#64, 0#64] = 1 := by decide
theorem zero_lt_p25519 : (0 : Nat) < p25519 := by decide
theorem one_lt_p25519 : (1 : Nat) < p25519 := by decide

/-! ## 5. Functional Correctness Proofs (`fe_pow252m3` .. `*_bytes`, `Func.Wf`, & `ModuleOk`) -/

/-- Correctness of `fe_pow252m3(tmp, z0..z3) -> (r0..r3)`. -/
theorem fePow252m3_correct (Γ : Env)
    (hSqr : ∀ args m Q X, X25519.feSqrSpec args m Q X →
      Γ "fe_sqr" [i64, i64, i64, i64] [i64, i64, i64, i64] args m Q X)
    (hSqrN : ∀ args m Q X, X25519.feSqrNSpec args m Q X →
      Γ "fe_sqr_n" [i64, i64, i64, i64, i64] [i64, i64, i64, i64] args m Q X)
    (hMul : ∀ args m Q X, X25519.feMulPtSpec args m Q X →
      Γ "fe_mul_pt" [i64, i64, i64, i64, i64] [i64, i64, i64, i64] args m Q X) :
    ∀ args m Q X, fePow252m3Spec args m Q X → Func.spec Γ fePow252m3Prog args m Q X := by
  rintro ⟨tmp, z0, z1, z2, z3, ⟨⟩⟩ m Q X ⟨tmp0, R, htmpLen, htmpM, hQ⟩
  unfold Func.spec fePow252m3Prog; dsimp only [Func.wp]
  have htmp : tmpMem4 tmp R m := ⟨tmp0, htmpLen, htmpM⟩
  refine stepFeSqr hSqr z0 z1 z2 z3 _ fun v1_0 v1_1 v1_2 v1_3 hv1 hlt1 => ?_
  refine stepFeSqrN hSqrN _ _ _ _ 2 (by decide) (by decide) _
    fun v2_0 v2_1 v2_2 v2_3 hv2 hlt2 => ?_
  refine stepFeMul hMul htmp _ _ _ _ z0 z1 z2 z3 _ fun v3_0 v3_1 v3_2 v3_3 m3 hv3 hlt3 hm3 => ?_
  refine stepFeMul hMul hm3 _ _ _ _ _ _ _ _ _ fun v4_0 v4_1 v4_2 v4_3 m4 hv4 hlt4 hm4 => ?_
  refine stepFeSqr hSqr _ _ _ _ _ fun v5_0 v5_1 v5_2 v5_3 hv5 hlt5 => ?_
  refine stepFeMul hMul hm4 _ _ _ _ _ _ _ _ _ fun v6_0 v6_1 v6_2 v6_3 m6 hv6 hlt6 hm6 => ?_
  refine stepFeSqrN hSqrN _ _ _ _ 5 (by decide) (by decide) _
    fun v7_0 v7_1 v7_2 v7_3 hv7 hlt7 => ?_
  refine stepFeMul hMul hm6 _ _ _ _ _ _ _ _ _ fun v8_0 v8_1 v8_2 v8_3 m8 hv8 hlt8 hm8 => ?_
  refine stepFeSqrN hSqrN _ _ _ _ 10 (by decide) (by decide) _
    fun v9_0 v9_1 v9_2 v9_3 hv9 hlt9 => ?_
  refine stepFeMul hMul hm8 _ _ _ _ _ _ _ _ _
    fun v10_0 v10_1 v10_2 v10_3 m10 hv10 hlt10 hm10 => ?_
  refine stepFeSqrN hSqrN _ _ _ _ 20 (by decide) (by decide) _
    fun v11_0 v11_1 v11_2 v11_3 hv11 hlt11 => ?_
  refine stepFeMul hMul hm10 _ _ _ _ _ _ _ _ _
    fun v12_0 v12_1 v12_2 v12_3 m12 hv12 hlt12 hm12 => ?_
  refine stepFeSqrN hSqrN _ _ _ _ 10 (by decide) (by decide) _
    fun v13_0 v13_1 v13_2 v13_3 hv13 hlt13 => ?_
  refine stepFeMul hMul hm12 _ _ _ _ _ _ _ _ _
    fun v14_0 v14_1 v14_2 v14_3 m14 hv14 hlt14 hm14 => ?_
  refine stepFeSqrN hSqrN _ _ _ _ 50 (by decide) (by decide) _
    fun v15_0 v15_1 v15_2 v15_3 hv15 hlt15 => ?_
  refine stepFeMul hMul hm14 _ _ _ _ _ _ _ _ _
    fun v16_0 v16_1 v16_2 v16_3 m16 hv16 hlt16 hm16 => ?_
  refine stepFeSqrN hSqrN _ _ _ _ 100 (by decide) (by decide) _
    fun v17_0 v17_1 v17_2 v17_3 hv17 hlt17 => ?_
  refine stepFeMul hMul hm16 _ _ _ _ _ _ _ _ _
    fun v18_0 v18_1 v18_2 v18_3 m18 hv18 hlt18 hm18 => ?_
  refine stepFeSqrN hSqrN _ _ _ _ 50 (by decide) (by decide) _
    fun v19_0 v19_1 v19_2 v19_3 hv19 hlt19 => ?_
  refine stepFeMul hMul hm18 _ _ _ _ _ _ _ _ _
    fun v20_0 v20_1 v20_2 v20_3 m20 hv20 hlt20 hm20 => ?_
  refine stepFeSqrN hSqrN _ _ _ _ 2 (by decide) (by decide) _
    fun v21_0 v21_1 v21_2 v21_3 hv21 hlt21 => ?_
  refine stepFeMul hMul hm20 _ _ _ _ z0 z1 z2 z3 _ fun r0 r1 r2 r3 mf hr hltf hmf => ?_
  t_wp_unfold
  rcases hmf with ⟨tmp1, hlen1, hm1⟩
  refine hQ r0 r1 r2 r3 tmp1 mf hlen1 ?_ hltf hm1
  dsimp only [fePow252m3, fePow250m1]
  rw [feSqr_mod_left, feMul_mod_right]
  have hv3' : limbsVal [v3_0, v3_1, v3_2, v3_3] =
      feMul (limbsVal [z0, z1, z2, z3] % p25519)
        (feSqrN 2 (feSqr (limbsVal [z0, z1, z2, z3]))) := by
    rw [hv3, hv2, hv1, feMul_comm, feMul_mod_left]
  rw [hr, hv21, hv20, hv19, hv18, hv17, hv16, hv15, hv14, hv13, hv12, hv11, hv10, hv9, hv8,
    hv7, hv6, hv5, hv4, hv3', hv1]

theorem edPointAddK_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {tmp : BitVec 64} {R : Mem 64 → Prop} (hMul : FeMulHyp Γ) (hAdd : FeAddHyp Γ)
    (hSub : FeSubHyp Γ)
    (htmp : tmpMem4 tmp R m)
    {P1 P2 : ExtPoint}
    (x1_0 x1_1 x1_2 x1_3 y1_0 y1_1 y1_2 y1_3 z1_0 z1_1 z1_2 z1_3 t1_0 t1_1 t1_2 t1_3
     x2_0 x2_1 x2_2 x2_3 y2_0 y2_1 y2_2 y2_3 z2_0 z2_1 z2_2 z2_3 t2_0 t2_1 t2_2 t2_3 : BitVec 64)
    (hp1 : ptLimbsOk x1_0 x1_1 x1_2 x1_3 y1_0 y1_1 y1_2 y1_3 z1_0 z1_1 z1_2 z1_3
      t1_0 t1_1 t1_2 t1_3 P1)
    (hp2 : ptLimbsOk x2_0 x2_1 x2_2 x2_3 y2_0 y2_1 y2_2 y2_3 z2_0 z2_1 z2_2 z2_3
      t2_0 t2_1 t2_2 t2_3 P2)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
         BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
         BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
         BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val Cont rs)
    (hk : ∀ rx0 rx1 rx2 rx3 ry0 ry1 ry2 ry3 rz0 rz1 rz2 rz3 rt0 rt1 rt2 rt3, ∀ m',
      ptLimbsOk rx0 rx1 rx2 rx3 ry0 ry1 ry2 ry3 rz0 rz1 rz2 rz3 rt0 rt1 rt2 rt3
        (edPointAdd P1 P2) →
      tmpMem4 tmp R m' →
      wp Γ Q X (k rx0 rx1 rx2 rx3 ry0 ry1 ry2 ry3 rz0 rz1 rz2 rz3 rt0 rt1 rt2 rt3) m') :
    wp Γ Q X (edPointAddK tmp
      x1_0 x1_1 x1_2 x1_3 y1_0 y1_1 y1_2 y1_3 z1_0 z1_1 z1_2 z1_3 t1_0 t1_1 t1_2 t1_3
      x2_0 x2_1 x2_2 x2_3 y2_0 y2_1 y2_2 y2_3 z2_0 z2_1 z2_2 z2_3 t2_0 t2_1 t2_2 t2_3 k) m := by
  rcases hp1 with ⟨hx1, hx1lt, hy1, hy1lt, hz1, hz1lt, ht1, ht1lt⟩
  rcases hp2 with ⟨hx2, hx2lt, hy2, hy2lt, hz2, hz2lt, ht2, ht2lt⟩
  unfold edPointAddK
  refine stepFeSub hSub htmp y1_0 y1_1 y1_2 y1_3 x1_0 x1_1 x1_2 x1_3
    (hy1 ▸ hy1lt) (hx1 ▸ hx1lt) _ fun yx1_0 yx1_1 yx1_2 yx1_3 m1 hyx1 hlt1 hm1 => ?_
  refine stepFeSub hSub hm1 y2_0 y2_1 y2_2 y2_3 x2_0 x2_1 x2_2 x2_3
    (hy2 ▸ hy2lt) (hx2 ▸ hx2lt) _ fun yx2_0 yx2_1 yx2_2 yx2_3 m2 hyx2 hlt2 hm2 => ?_
  refine stepFeMul hMul hm2 _ _ _ _ _ _ _ _ _ fun a0 a1 a2 a3 m3 ha hlta hm3 => ?_
  refine stepFeAdd hAdd hm3 y1_0 y1_1 y1_2 y1_3 x1_0 x1_1 x1_2 x1_3
    (hy1 ▸ hy1lt) (hx1 ▸ hx1lt) _ fun px1_0 px1_1 px1_2 px1_3 m4 hpx1 hlt4 hm4 => ?_
  refine stepFeAdd hAdd hm4 y2_0 y2_1 y2_2 y2_3 x2_0 x2_1 x2_2 x2_3
    (hy2 ▸ hy2lt) (hx2 ▸ hx2lt) _ fun px2_0 px2_1 px2_2 px2_3 m5 hpx2 hlt5 hm5 => ?_
  refine stepFeMul hMul hm5 _ _ _ _ _ _ _ _ _ fun b0 b1 b2 b3 m6 hb hltb hm6 => ?_
  refine const4K_spec _ _ _ _ _ ?_
  refine stepFeMul hMul hm6 _ _ _ _ t1_0 t1_1 t1_2 t1_3 _
    fun dt0 dt1 dt2 dt3 m7 hdt hltdt hm7 => ?_
  refine stepFeMul hMul hm7 _ _ _ _ t2_0 t2_1 t2_2 t2_3 _ fun c0 c1 c2 c3 m8 hc hltc hm8 => ?_
  refine stepFeMul hMul hm8 z1_0 z1_1 z1_2 z1_3 z2_0 z2_1 z2_2 z2_3 _
    fun zz0 zz1 zz2 zz3 m9 hzz hltzz hm9 => ?_
  refine stepFeAdd hAdd hm9 _ _ _ _ _ _ _ _ hltzz hltzz _ fun d0 d1 d2 d3 m10 hd hltd hm10 => ?_
  refine stepFeSub hSub hm10 _ _ _ _ _ _ _ _ hltb hlta _ fun e0 e1 e2 e3 m11 he hlte hm11 => ?_
  refine stepFeSub hSub hm11 _ _ _ _ _ _ _ _ hltd hltc _ fun f0 f1 f2 f3 m12 hf hltf hm12 => ?_
  refine stepFeAdd hAdd hm12 _ _ _ _ _ _ _ _ hltd hltc _ fun g0 g1 g2 g3 m13 hg hltg hm13 => ?_
  refine stepFeAdd hAdd hm13 _ _ _ _ _ _ _ _ hltb hlta _ fun h0 h1 h2 h3 m14 hh hlth hm14 => ?_
  refine stepFeMul hMul hm14 _ _ _ _ _ _ _ _ _ fun rx0 rx1 rx2 rx3 m15 hrx hltrx hm15 => ?_
  refine stepFeMul hMul hm15 _ _ _ _ _ _ _ _ _ fun ry0 ry1 ry2 ry3 m16 hry hltry hm16 => ?_
  refine stepFeMul hMul hm16 _ _ _ _ _ _ _ _ _ fun rz0 rz1 rz2 rz3 m17 hrz hltrz hm17 => ?_
  refine stepFeMul hMul hm17 _ _ _ _ _ _ _ _ _ fun rt0 rt1 rt2 rt3 m18 hrt hltrt hm18 => ?_
  refine hk rx0 rx1 rx2 rx3 ry0 ry1 ry2 ry3 rz0 rz1 rz2 rz3 rt0 rt1 rt2 rt3 m18 ?_ hm18
  dsimp only [ptLimbsOk, edPointAdd]
  have hxEq : limbsVal [rx0, rx1, rx2, rx3] = (edPointAdd P1 P2).X := by
    dsimp only [edPointAdd]
    rw [hrx, he, hf, hb, ha, hd, hc, hzz, hdt, hpx1, hpx2, hyx1, hyx2, ed2D_limbs,
      hx1, hy1, hz1, ht1, hx2, hy2, hz2, ht2]
  have hyEq : limbsVal [ry0, ry1, ry2, ry3] = (edPointAdd P1 P2).Y := by
    dsimp only [edPointAdd]
    rw [hry, hg, hh, hb, ha, hd, hc, hzz, hdt, hpx1, hpx2, hyx1, hyx2, ed2D_limbs,
      hx1, hy1, hz1, ht1, hx2, hy2, hz2, ht2]
  have hzEq : limbsVal [rz0, rz1, rz2, rz3] = (edPointAdd P1 P2).Z := by
    dsimp only [edPointAdd]
    rw [hrz, hf, hg, hd, hc, hzz, hdt, ed2D_limbs, hz1, ht1, hz2, ht2]
  have htEq : limbsVal [rt0, rt1, rt2, rt3] = (edPointAdd P1 P2).T := by
    dsimp only [edPointAdd]
    rw [hrt, he, hh, hb, ha, hpx1, hpx2, hyx1, hyx2, hx1, hy1, hx2, hy2]
  refine ⟨hxEq, ?_, hyEq, ?_, hzEq, ?_, htEq, ?_⟩
  · dsimp only [edPointAdd] at hxEq; rw [← hxEq]; exact hltrx
  · dsimp only [edPointAdd] at hyEq; rw [← hyEq]; exact hltry
  · dsimp only [edPointAdd] at hzEq; rw [← hzEq]; exact hltrz
  · dsimp only [edPointAdd] at htEq; rw [← htEq]; exact hltrt


/-- Correctness of `ed25519_point_add(out, p1, p2)`. -/
theorem ed25519PointAdd_correct (Γ : Env)
    (hMul : ∀ args m Q X, X25519.feMulPtSpec args m Q X →
      Γ "fe_mul_pt" [i64, i64, i64, i64, i64] [i64, i64, i64, i64] args m Q X)
    (hAdd : ∀ args m Q X, X25519.feAddPtSpec args m Q X →
      Γ "fe_add_pt" [i64, i64, i64, i64, i64] [i64, i64, i64, i64] args m Q X)
    (hSub : ∀ args m Q X, X25519.feSubPtSpec args m Q X →
      Γ "fe_sub_pt" [i64, i64, i64, i64, i64] [i64, i64, i64, i64] args m Q X) :
    ∀ args m Q X,
      ed25519PointAddSpec args m Q X → Func.spec Γ ed25519PointAddProg args m Q X := by
  rintro ⟨out, p1, p2, ⟨⟩⟩ m Q X ⟨P1, P2, out0, R, hb1, hb2, houtLen, houtM, hp1, hp2, hQ⟩
  unfold Func.spec ed25519PointAddProg; dsimp only [Func.wp]
  obtain ⟨a, b, c, d, ha, hb, hc, hd, _, hsplit⟩ := array64_split_16 out out0 houtLen
  rw [hsplit] at houtM
  refine load128K_of_read hb1 hp1 _ fun x1_0 x1_1 x1_2 x1_3 y1_0 y1_1 y1_2 y1_3
      z1_0 z1_1 z1_2 z1_3 t1_0 t1_1 t1_2 t1_3 hpt1 => ?_
  refine load128K_of_read hb2 hp2 _ fun x2_0 x2_1 x2_2 x2_3 y2_0 y2_1 y2_2 y2_3
      z2_0 z2_1 z2_2 z2_3 t2_0 t2_1 t2_2 t2_3 hpt2 => ?_
  have htmp : tmpMem4 out (array64 (out + 32#64) b ⋆ array64 (out + 64#64) c ⋆
      array64 (out + 96#64) d ⋆ R) m := ⟨a, ha, sep_ac (by ac_rfl) houtM⟩
  refine edPointAddK_wp hMul hAdd hSub htmp
    x1_0 x1_1 x1_2 x1_3 y1_0 y1_1 y1_2 y1_3 z1_0 z1_1 z1_2 z1_3 t1_0 t1_1 t1_2 t1_3
    x2_0 x2_1 x2_2 x2_3 y2_0 y2_1 y2_2 y2_3 z2_0 z2_1 z2_2 z2_3 t2_0 t2_1 t2_2 t2_3
    hpt1 hpt2 _ fun rx0 rx1 rx2 rx3 ry0 ry1 ry2 ry3 rz0 rz1 rz2 rz3 rt0 rt1 rt2 rt3 m'
      hptR hm' => ?_
  rcases hm' with ⟨tmp1, hlen1, hm1⟩
  refine store128K_of_chunks (p := out) (m := m') (R := R) hlen1 hb hc hd
    (sep_ac (by ac_rfl) hm1) hptR _ fun mf hmf => ?_
  exact wp_ret _ ▸ hQ mf hmf

theorem feNeg_eq_feSub_zero {a : Nat} :
    feNeg a = feSub 0 a := by
  simp [feNeg, feSub]

theorem edPointDoubleK_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {tmp : BitVec 64} {R : Mem 64 → Prop} (hSqr : FeSqrHyp Γ) (hMul : FeMulHyp Γ)
    (hAdd : FeAddHyp Γ) (hSub : FeSubHyp Γ) (htmp : tmpMem4 tmp R m) {P : ExtPoint}
    (x0 x1 x2 x3 y0 y1 y2 y3 z0 z1 z2 z3 : BitVec 64)
    (hx : limbsVal [x0, x1, x2, x3] = P.X) (hxlt : P.X < p25519)
    (hy : limbsVal [y0, y1, y2, y3] = P.Y) (hylt : P.Y < p25519)
    (hz : limbsVal [z0, z1, z2, z3] = P.Z) (_hzlt : P.Z < p25519)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
         BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
         BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
         BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val Cont rs)
    (hk : ∀ rx0 rx1 rx2 rx3 ry0 ry1 ry2 ry3 rz0 rz1 rz2 rz3 rt0 rt1 rt2 rt3, ∀ m',
      ptLimbsOk rx0 rx1 rx2 rx3 ry0 ry1 ry2 ry3 rz0 rz1 rz2 rz3 rt0 rt1 rt2 rt3
        (edPointDouble P) →
      tmpMem4 tmp R m' →
      wp Γ Q X (k rx0 rx1 rx2 rx3 ry0 ry1 ry2 ry3 rz0 rz1 rz2 rz3 rt0 rt1 rt2 rt3) m') :
    wp Γ Q X (edPointDoubleK tmp x0 x1 x2 x3 y0 y1 y2 y3 z0 z1 z2 z3 k) m := by
  unfold edPointDoubleK
  refine stepFeSqr hSqr x0 x1 x2 x3 _ fun a0 a1 a2 a3 ha hlta => ?_
  refine stepFeSqr hSqr y0 y1 y2 y3 _ fun b0 b1 b2 b3 hb hltb => ?_
  refine stepFeSqr hSqr z0 z1 z2 z3 _ fun zz0 zz1 zz2 zz3 hzz hltzz => ?_
  refine stepFeAdd hAdd htmp _ _ _ _ _ _ _ _ hltzz hltzz _ fun c0 c1 c2 c3 m1 hc hltc hm1 => ?_
  refine stepFeAdd hAdd hm1 _ _ _ _ _ _ _ _ hlta hltb _
    fun h0_0 h0_1 h0_2 h0_3 m2 hh0 hlth0 hm2 => ?_
  refine stepFeAdd hAdd hm2 x0 x1 x2 x3 y0 y1 y2 y3 (hx ▸ hxlt) (hy ▸ hylt) _
    fun xy0 xy1 xy2 xy3 m3 hxy hltxy hm3 => ?_
  refine stepFeSqr hSqr xy0 xy1 xy2 xy3 _ fun xy2_0 xy2_1 xy2_2 xy2_3 hxy2 hltxy2 => ?_
  refine stepFeSub hSub hm3 _ _ _ _ _ _ _ _ hltxy2 hlth0 _ fun e0 e1 e2 e3 m4 he hlte hm4 => ?_
  refine stepFeSub hSub hm4 _ _ _ _ _ _ _ _ hltb hlta _ fun g0 g1 g2 g3 m5 hg hltg hm5 => ?_
  refine stepFeSub hSub hm5 _ _ _ _ _ _ _ _ hltg hltc _ fun f0 f1 f2 f3 m6 hf hltf hm6 => ?_
  t_wp_unfold
  refine stepFeSub hSub hm6 _ _ _ _ h0_0 h0_1 h0_2 h0_3
    (by simp only [show (0 : BitVec 64) = 0#64 from rfl, zero_limbs4]; exact zero_lt_p25519)
    hlth0 _ fun h0 h1 h2 h3 m7 hh hlth hm7 => ?_
  refine stepFeMul hMul hm7 e0 e1 e2 e3 f0 f1 f2 f3 _ fun rx0 rx1 rx2 rx3 m8 hrx hltrx hm8 => ?_
  refine stepFeMul hMul hm8 g0 g1 g2 g3 h0 h1 h2 h3 _ fun ry0 ry1 ry2 ry3 m9 hry hltry hm9 => ?_
  refine stepFeMul hMul hm9 f0 f1 f2 f3 g0 g1 g2 g3 _ fun rz0 rz1 rz2 rz3 m10 hrz hltrz hm10 => ?_
  refine stepFeMul hMul hm10 e0 e1 e2 e3 h0 h1 h2 h3 _
    fun rt0 rt1 rt2 rt3 m11 hrt hltrt hm11 => ?_
  have hhEq : limbsVal [h0, h1, h2, h3] = feNeg (limbsVal [h0_0, h0_1, h0_2, h0_3]) := by
    rw [hh, show (0 : BitVec 64) = 0#64 from rfl, zero_limbs4, feNeg_eq_feSub_zero]
  have hxEq : limbsVal [rx0, rx1, rx2, rx3] = (edPointDouble P).X := by
    dsimp only [edPointDouble]; rw [hrx, he, hxy2, hxy, hh0, hf, hg, hc, ha, hb, hzz, hx, hy, hz]
  have hyEq : limbsVal [ry0, ry1, ry2, ry3] = (edPointDouble P).Y := by
    dsimp only [edPointDouble]; rw [hry, hg, hhEq, hh0, ha, hb, hx, hy]
  have hzEq : limbsVal [rz0, rz1, rz2, rz3] = (edPointDouble P).Z := by
    dsimp only [edPointDouble]; rw [hrz, hf, hg, hc, ha, hb, hzz, hx, hy, hz]
  have htEq : limbsVal [rt0, rt1, rt2, rt3] = (edPointDouble P).T := by
    dsimp only [edPointDouble]; rw [hrt, he, hxy2, hxy, hhEq, hh0, ha, hb, hx, hy]
  refine hk rx0 rx1 rx2 rx3 ry0 ry1 ry2 ry3 rz0 rz1 rz2 rz3 rt0 rt1 rt2 rt3 m11 ?_ hm11
  refine ⟨hxEq, by rw [← hxEq]; exact hltrx, hyEq, by rw [← hyEq]; exact hltry,
    hzEq, by rw [← hzEq]; exact hltrz, htEq, by rw [← htEq]; exact hltrt⟩

/-- Correctness of `ed25519_point_double(out, p)`. -/
theorem ed25519PointDouble_correct (Γ : Env)
    (hSqr : ∀ args m Q X, X25519.feSqrSpec args m Q X →
      Γ "fe_sqr" [i64, i64, i64, i64] [i64, i64, i64, i64] args m Q X)
    (hMul : ∀ args m Q X, X25519.feMulPtSpec args m Q X →
      Γ "fe_mul_pt" [i64, i64, i64, i64, i64] [i64, i64, i64, i64] args m Q X)
    (hAdd : ∀ args m Q X, X25519.feAddPtSpec args m Q X →
      Γ "fe_add_pt" [i64, i64, i64, i64, i64] [i64, i64, i64, i64] args m Q X)
    (hSub : ∀ args m Q X, X25519.feSubPtSpec args m Q X →
      Γ "fe_sub_pt" [i64, i64, i64, i64, i64] [i64, i64, i64, i64] args m Q X) :
    ∀ args m Q X,
      ed25519PointDoubleSpec args m Q X → Func.spec Γ ed25519PointDoubleProg args m Q X := by
  rintro ⟨out, p, ⟨⟩⟩ m Q X ⟨P, out0, R, hbP, houtLen, houtM, hpM, hQ⟩
  unfold Func.spec ed25519PointDoubleProg; dsimp only [Func.wp]
  obtain ⟨a, b, c, d, ha, hb, hc, hd, _, hsplit⟩ := array64_split_16 out out0 houtLen
  rw [hsplit] at houtM
  refine load96K_of_read hbP hpM _ fun x0 x1 x2 x3 y0 y1 y2 y3 z0 z1 z2 z3
      hx hxlt hy hylt hz hzlt => ?_
  have htmp : tmpMem4 out (array64 (out + 32#64) b ⋆ array64 (out + 64#64) c ⋆
      array64 (out + 96#64) d ⋆ R) m := ⟨a, ha, sep_ac (by ac_rfl) houtM⟩
  refine edPointDoubleK_wp hSqr hMul hAdd hSub htmp x0 x1 x2 x3 y0 y1 y2 y3 z0 z1 z2 z3
    hx hxlt hy hylt hz hzlt _ fun rx0 rx1 rx2 rx3 ry0 ry1 ry2 ry3 rz0 rz1 rz2 rz3
      rt0 rt1 rt2 rt3 m' hptR hm' => ?_
  rcases hm' with ⟨tmp1, hlen1, hm1⟩
  refine store128K_of_chunks (p := out) (m := m') (R := R) hlen1 hb hc hd
    (sep_ac (by ac_rfl) hm1) hptR _ fun mf hmf => ?_
  exact wp_ret _ ▸ hQ mf hmf

theorem bv_and_one_toNat (x : BitVec 64) : (x &&& 1#64).toNat = x.toNat % 2 := by
  simp [BitVec.toNat_and, Nat.and_one_is_mod]

private theorem bv_or_bit63 (y3 x0 : BitVec 64) (hy3 : y3.toNat < 2 ^ 63) :
    (y3 ||| ((x0 &&& 1#64) <<< (63 : Nat))).toNat = y3.toNat + 2 ^ 63 * (x0.toNat % 2) := by
  have hyb : y3[63] = false := by
    rw [BitVec.getElem_eq_testBit_toNat]
    exact Nat.testBit_lt_two_pow hy3
  have hdisj : y3 &&& ((x0 &&& 1#64) <<< (63 : Nat)) = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    rw [BitVec.getLsbD_shiftLeft]
    by_cases h63 : i < 63
    · simp [h63]
    · have hi63 : i = 63 := by omega
      subst hi63; simp [hyb]
  have hadd : y3 + ((x0 &&& 1#64) <<< (63 : Nat)) = y3 ||| ((x0 &&& 1#64) <<< (63 : Nat)) :=
    BitVec.add_eq_or_of_and_eq_zero y3 ((x0 &&& 1#64) <<< (63 : Nat)) hdisj
  have hto : (y3 ||| ((x0 &&& 1#64) <<< (63 : Nat))).toNat =
      (y3 + ((x0 &&& 1#64) <<< (63 : Nat))).toNat := by rw [← hadd]
  have hsh : ((x0 &&& 1#64) <<< (63 : Nat)).toNat = 2 ^ 63 * (x0.toNat % 2) := by
    rw [BitVec.toNat_shiftLeft, bv_and_one_toNat, Nat.shiftLeft_eq]
    have hlt2 : x0.toNat % 2 < 2 := Nat.mod_lt _ (by decide)
    have hp : (2 : Nat) ^ 64 = 2 ^ 63 * 2 := by decide
    rw [Nat.mul_comm _ (2 ^ 63), Nat.mod_eq_of_lt (by omega)]
  rw [hto, BitVec.toNat_add, hsh,
    Nat.mod_eq_of_lt (by have := Nat.mod_lt x0.toNat (by decide : 0 < 2); omega)]

private theorem select4K_apply {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (c : Bool) (x0 x1 x2 x3 y0 y1 y2 y3 : BitVec 64)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val Cont rs) :
    wp Γ Q X (k (if c = true then x0 else y0) (if c = true then x1 else y1)
      (if c = true then x2 else y2) (if c = true then x3 else y3)) m →
    wp Γ Q X (Bignum.select4K c x0 x1 x2 x3 y0 y1 y2 y3 k) m := by
  intro h; refine select4K_spec c x0 x1 x2 x3 y0 y1 y2 y3 k ?_
  cases c <;> simpa using h

theorem select4K_vars {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (c : Bool) (x0 x1 x2 x3 y0 y1 y2 y3 : BitVec 64)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val Cont rs) :
    (∀ z0 z1 z2 z3 : BitVec 64,
      z0 = (if c = true then x0 else y0) → z1 = (if c = true then x1 else y1) →
      z2 = (if c = true then x2 else y2) → z3 = (if c = true then x3 else y3) →
      wp Γ Q X (k z0 z1 z2 z3) m) →
    wp Γ Q X (Bignum.select4K c x0 x1 x2 x3 y0 y1 y2 y3 k) m := by
  intro h; refine select4K_spec c x0 x1 x2 x3 y0 y1 y2 y3 k ?_
  cases c <;> simp only [ite_true, Bool.false_eq_true, ite_false] <;>
    exact h _ _ _ _ rfl rfl rfl rfl

theorem edEncodePointK_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {out32 : BitVec 64} {R : Mem 64 → Prop} (hInv : FeInvHyp Γ) (hMul : FeMulHyp Γ)
    {out0 : List (BitVec 64)} (hlen : out0.length = 4) (hm : (array64 out32 out0 ⋆ R) m)
    {P : ExtPoint} (px0 px1 px2 px3 py0 py1 py2 py3 pz0 pz1 pz2 pz3 : BitVec 64)
    (hx : limbsVal [px0, px1, px2, px3] = P.X)
    (hy : limbsVal [py0, py1, py2, py3] = P.Y)
    (hz : limbsVal [pz0, pz1, pz2, pz3] = P.Z)
    (k : Expr Val Cont rs)
    (hk : ∀ ws : List (BitVec 64), ∀ m', ws.length = 4 → bytes64 ws = edPointEncode P →
      (array64 out32 ws ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (edEncodePointK out32 px0 px1 px2 px3 py0 py1 py2 py3 pz0 pz1 pz2 pz3 k) m := by
  unfold edEncodePointK
  have htmp : tmpMem4 out32 R m := ⟨out0, hlen, hm⟩
  refine stepFeInv hInv htmp pz0 pz1 pz2 pz3 _ fun iz0 iz1 iz2 iz3 m1 hiz _ hm1 => ?_
  refine stepFeMul hMul hm1 px0 px1 px2 px3 iz0 iz1 iz2 iz3 _ fun x0 x1 x2 x3 m2 hx' _ hm2 => ?_
  refine stepFeMul hMul hm2 py0 py1 py2 py3 iz0 iz1 iz2 iz3 _
    fun y0 y1 y2 y3 m3 hy' hlty hm3 => ?_
  t_wp_unfold
  rcases hm3 with ⟨tmp1, hlen1, hm1'⟩
  refine Bignum.store4K_spec hlen1 hm1' fun mf hmf => ?_
  have hy255 : limbsVal [y0, y1, y2, y3] < 2 ^ 255 := by
    have hp : p25519 < 2 ^ 255 := by decide
    omega
  have hy3 : y3.toNat < 2 ^ 63 := by
    have heq := limbsVal4_eq y0 y1 y2 y3
    have hp : (2 : Nat) ^ 255 = 2 ^ 64 * (2 ^ 64 * (2 ^ 64 * 2 ^ 63)) := by decide
    omega
  have hmod2 : limbsVal [x0, x1, x2, x3] % 2 = x0.toNat % 2 := by
    rw [limbsVal4_eq]
    have hp : (2 : Nat) ^ 64 = 2 * 2 ^ 63 := by decide
    omega
  have hxEq : limbsVal [x0, x1, x2, x3] = feMul P.X (feInv P.Z) := by
    rw [hx', hx, hiz, hz]
  have hyEq : limbsVal [y0, y1, y2, y3] = feMul P.Y (feInv P.Z) := by
    rw [hy', hy, hiz, hz]
  have hval : limbsVal [y0, y1, y2, y3 ||| ((x0 &&& 1) <<< 63)] =
      feMul P.Y (feInv P.Z) + feMul P.X (feInv P.Z) % 2 * 2 ^ 255 := by
    rw [limbsVal4_eq, show (1 : BitVec 64) = 1#64 from rfl, bv_or_bit63 y3 x0 hy3,
      ← hxEq, ← hyEq, limbsVal4_eq, hmod2]
    have hp : (2 : Nat) ^ 255 = 2 ^ 64 * (2 ^ 64 * (2 ^ 64 * 2 ^ 63)) := by decide
    omega
  have hbytes : bytes64 [y0, y1, y2, y3 ||| ((x0 &&& 1) <<< 63)] = edPointEncode P := by
    dsimp only [edPointEncode]
    rw [← hval]
    exact bytes64_4_eq_natToLEBytes _ rfl
  exact hk [y0, y1, y2, y3 ||| ((x0 &&& 1) <<< 63)] mf rfl hbytes hmf

/-- Correctness of `ed25519_encode_point(out32, p)`. -/
theorem ed25519EncodePoint_correct (Γ : Env)
    (hInv : ∀ args m Q X, X25519.feInvSpec args m Q X →
      Γ "fe_inv" [i64, i64, i64, i64, i64] [i64, i64, i64, i64] args m Q X)
    (hMul : ∀ args m Q X, X25519.feMulPtSpec args m Q X →
      Γ "fe_mul_pt" [i64, i64, i64, i64, i64] [i64, i64, i64, i64] args m Q X) :
    ∀ args m Q X,
      ed25519EncodePointSpec args m Q X → Func.spec Γ ed25519EncodePointProg args m Q X := by
  rintro ⟨out32, p128, ⟨⟩⟩ m Q X ⟨P, out0, R, hbP, houtLen, houtM, hpM, hQ⟩
  unfold Func.spec ed25519EncodePointProg; dsimp only [Func.wp]
  refine load96K_of_read hbP hpM _ fun x0 x1 x2 x3 y0 y1 y2 y3 z0 z1 z2 z3
      hx _ hy _ hz _ => ?_
  refine edEncodePointK_wp hInv hMul houtLen houtM x0 x1 x2 x3 y0 y1 y2 y3 z0 z1 z2 z3
    hx hy hz _ fun ws mf hws hbytes hmf => ?_
  exact wp_ret _ ▸ hQ ws mf hws hbytes hmf

theorem edPointDecode_lt (inBs : List UInt8) (hlen : inBs.length = 32)
    (y signBit u v cand : Nat)
    (hy : y = leBytesToNat inBs % 2 ^ 255) (hsb : signBit = leBytesToNat inBs / 2 ^ 255)
    (hylt : y < p25519)
    (hu : u = feSub (feSqr y) 1) (hv : v = feAdd (feMul edD (feSqr y)) 1)
    (hcand : cand =
      have y2 := feSqr y; have u' := feSub y2 1; have v' := feAdd (feMul edD y2) 1;
      have v2 := feSqr v'; have v3 := feMul v2 v'; have v4 := feSqr v2; have v7 := feMul v3 v4;
      feMul (feMul u' v3) (fePow252m3 (feMul u' v7))) :
    edPointDecode inBs = edPointDecodeX y signBit u v cand := by
  dsimp only [edPointDecode]
  have hnge : ¬ (y ≥ p25519) := by omega
  simp only [hlen, ne_eq, not_true_eq_false, ↓reduceIte, ← hy, ← hsb, hnge]
  rw [← hcand, ← hu, ← hv]

theorem edPointDecodeX_none_of (y signBit u v cand vrr : Nat)
    (hvrr : vrr = feMul v (feSqr cand)) (hp : vrr ≠ u) (hn : vrr ≠ feNeg u) :
    edPointDecodeX y signBit u v cand = none := by
  dsimp only [edPointDecodeX]
  rw [← hvrr, ite_eq_right_of_eq_false _ _ (eq_false hp),
    ite_eq_right_of_eq_false _ _ (eq_false hn)]

theorem edPointDecodeX_zero_neg (y signBit u v cand vrr x0 : Nat)
    (hvrr : vrr = feMul v (feSqr cand))
    (hx0 : x0 = if vrr = u then cand else feMul cand edSqrtM1)
    (hsq : vrr = u ∨ vrr = feNeg u) (hx00 : x0 = 0) (hsb : signBit = 1) :
    edPointDecodeX y signBit u v cand = none := by
  dsimp only [edPointDecodeX]
  rw [← hvrr]
  by_cases hp : vrr = u
  · have hc : cand = 0 := by simp only [hx0, eq_true hp, ↓reduceIte] at hx00; exact hx00
    rw [ite_eq_left_of_eq_true _ _ (eq_true hp)]; dsimp only
    rw [ite_eq_left_of_eq_true _ _ (eq_true (⟨hc, hsb⟩ : cand = 0 ∧ signBit = 1))]
  · have hn : vrr = feNeg u := hsq.resolve_left hp
    have hc : feMul cand edSqrtM1 = 0 := by
      simp only [hx0, eq_false hp, ↓reduceIte] at hx00; exact hx00
    rw [ite_eq_right_of_eq_false _ _ (eq_false hp), ite_eq_left_of_eq_true _ _ (eq_true hn)]
    dsimp only
    rw [ite_eq_left_of_eq_true _ _ (eq_true (⟨hc, hsb⟩ : feMul cand edSqrtM1 = 0 ∧ signBit = 1))]

theorem edPointDecodeX_some (y signBit u v cand vrr x0 x : Nat)
    (hvrr : vrr = feMul v (feSqr cand))
    (hx0 : x0 = if vrr = u then cand else feMul cand edSqrtM1)
    (hsq : vrr = u ∨ vrr = feNeg u) (hnz : ¬ (x0 = 0 ∧ signBit = 1))
    (hx : x = if x0 % 2 ≠ signBit then feNeg x0 else x0) :
    edPointDecodeX y signBit u v cand = some { X := x, Y := y, Z := 1, T := feMul x y } := by
  dsimp only [edPointDecodeX]
  rw [← hvrr]
  by_cases hp : vrr = u
  · have hc : cand = x0 := by simp only [hx0, eq_true hp, ↓reduceIte]
    rw [ite_eq_left_of_eq_true _ _ (eq_true hp)]; dsimp only
    rw [ite_eq_right_of_eq_false _ _ (eq_false (hc ▸ hnz)), hc, ← hx]
  · have hn : vrr = feNeg u := hsq.resolve_left hp
    have hc : feMul cand edSqrtM1 = x0 := by simp only [hx0, eq_false hp, ↓reduceIte]
    rw [ite_eq_right_of_eq_false _ _ (eq_false hp), ite_eq_left_of_eq_true _ _ (eq_true hn)]
    dsimp only
    rw [ite_eq_right_of_eq_false _ _ (eq_false (hc ▸ hnz)), hc, ← hx]


end

end LeanQbe.T.Examples.Crypto.Ed25519
