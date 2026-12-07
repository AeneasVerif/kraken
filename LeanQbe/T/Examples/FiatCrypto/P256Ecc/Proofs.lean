module

public import LeanQbe.T.Module
public import LeanQbe.T.Logic.Rules
public import LeanQbe.T.Logic.FrameCalc
public import LeanQbe.T.WfLemmas
public import LeanQbe.T.SemExt.CT
public import LeanQbe.T.Native.NatBytes
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Examples.Bignum
public import LeanQbe.T.Examples.FiatCrypto.Kit.LimbMem
public import LeanQbe.T.Examples.FiatCrypto.Kit.LimbNative
public import LeanQbe.T.Examples.FiatCrypto.Sat.SatKSpec
public import LeanQbe.T.Examples.FiatCrypto.P256.P256ADXSpec
public import LeanQbe.T.Examples.FiatCrypto.P256.P256AddSubSpec
public import LeanQbe.T.Examples.FiatCrypto.P256Ecc.Program
import LeanQbe.T.Examples.Native.Curve25519Limbs
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Arith
import LeanQbe.T.FlatLemmas
import LeanQbe.T.WPGenLemmas

/-!
# FrameCalc WP Soundness, `ModuleOk`, DOIT, & `Func.IsCT` for P-256 ECC (`P256Ecc.Proofs`)

End-to-end `<= std3` verification of the 13-function constant-time NIST P-256 ECC module
`p256EccMod` built on merged `P256ADX` + `P256AddSub`:
1. Separation-logic field/point/workspace predicates (`feMem`, `feAny`, `jacMem`, `jacAny`,
   `affMem`, `wsMem`) with `framecalc` framing rules.
2. Functional WP correctness for `p256_fe_sqr_n`, `p256_fe_inv` (exact `montInvChain` =
   $a^{p-2}$), `p256_point_neg` (`jacNeg`), `p256_point_double` (`jacDoubleMont`, disjoint and
   in-place `out = pp`), `p256_point_add` (`jacAddMont`, disjoint, `out = pp`, `out = pq`),
   `p256_scalarmult` (`p256ScalarMul`), and `p256_scalarmult_bytes`.
3. Closed `p256EccMod_ok : ModuleOk p256EccEnv p256EccMod` linking merged `P256ADXSpec` and
   `P256AddSubSpec` proofs without duplication.
4. Static syntactic DOIT audit (`p256EccMod_doitSafe : p256EccMod.fns.all fnIsDoitSafe = true`)
   and semantic `ObsSem.ct` constant-time contracts (`p256EccCtEnv`, `p256PointDouble_isCT`,
   `p256PointAdd_isCT`, `p256FeInv_isCT`, `p256Scalarmult_isCT`, and 2-run
   `p256Scalarmult_ct_noninterference`).
-/

set_option autoImplicit false
set_option exponentiation.threshold 512

namespace LeanQbe.T.Examples.FiatCrypto.P256Ecc

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.ProofUtil LeanQbe.T.SemExt LeanQbe.T.Native
open LeanQbe.T.Examples.Bignum
open LeanQbe.T.Examples.Native.Curve25519Limbs
open LeanQbe.T.Examples.FiatCrypto.Kit
open LeanQbe.T.Examples.FiatCrypto.Sat
open LeanQbe.T.Examples.FiatCrypto.P256

@[expose] public section

/-! ## 1. Field, Point, & Workspace Separation-Logic Predicates -/

/-- Canonical 4-limb (32-byte) field element at `p` with value `v < p256`. -/
def feMem (p : BitVec 64) (v : Nat) : Mem 64 → Prop :=
  fun m => ∃ xs : List (BitVec 64), xs.length = 4 ∧ limbsVal xs = v ∧ v < p256 ∧ array64 p xs m
/-- Unconstrained 4-limb (32-byte) scratch field slot at `p`. -/
def feAny (p : BitVec 64) : Mem 64 → Prop :=
  fun m => ∃ xs : List (BitVec 64), xs.length = 4 ∧ array64 p xs m
/-- Canonical 96-byte Jacobian point `(P.X, P.Y, P.Z)` at `p, p+32, p+64`. -/
def jacMem (p : BitVec 64) (P : JacPt) : Mem 64 → Prop :=
  feMem p P.X ⋆ feMem (p + 32#64) P.Y ⋆ feMem (p + 64#64) P.Z
/-- Unconstrained 96-byte Jacobian scratch buffer at `p, p+32, p+64`. -/
def jacAny (p : BitVec 64) : Mem 64 → Prop :=
  feAny p ⋆ feAny (p + 32#64) ⋆ feAny (p + 64#64)
/-- Canonical 64-byte affine point `(x, y)` at `p, p+32`. -/
def affMem (p : BitVec 64) (x y : Nat) : Mem 64 → Prop := feMem p x ⋆ feMem (p + 32#64) y
/-- Unconstrained 64-byte affine output buffer at `p, p+32`. -/
def affAny (p : BitVec 64) : Mem 64 → Prop := feAny p ⋆ feAny (p + 32#64)
/-- `n` consecutive 32-byte field scratch slots starting at `p`. -/
def wsMem : Nat → BitVec 64 → Mem 64 → Prop
  | 0, _ => emp
  | n + 1, p => feAny p ⋆ wsMem n (p + 32#64)
/-- Canonical 64-byte LE encoding of `p256ScalarMul` on 32-byte scalar + 64-byte point. -/
def p256ScalarMulBytes (sBs ptBs : List UInt8) : List UInt8 :=
  let (ox, oy) := p256ScalarMul (littleEndian sBs)
    (littleEndian (ptBs.take 32)) (littleEndian (ptBs.drop 32))
  decodeBytesAux ox 32 ++ decodeBytesAux oy 32

/-! ## 2. Procedure Specifications & Contract Environment `p256EccEnv` -/

/-- Specification for `p256_fe_sqr_n(px, n)` (`n ≥ 1`): in-place `n`-fold Montgomery squaring. -/
def p256FeSqrNSpec : Spec [i64, i64] [] := fun (px, n, ()) m Q _ =>
  ∃ (a : Nat) (R : Mem 64 → Prop), 1 ≤ n.toNat ∧ (feMem px a ⋆ R) m ∧
    ∀ m', (feMem px (montSqrN a n.toNat) ⋆ R) m' → Q () m'

/-- Combined two-layout specification (`disjoint ∨ out = pa`) for `p256_fe_inv(out, pa, ws)`. -/
def p256FeInvSpec : Spec [i64, i64, i64] [] := fun (out, pa, ws, ()) m Q _ =>
  (∃ (a : Nat) (R : Mem 64 → Prop), (feAny out ⋆ feMem pa a ⋆ wsMem 6 ws ⋆ R) m ∧
    ∀ m', (feMem out (montInvChain a) ⋆ feMem pa a ⋆ wsMem 6 ws ⋆ R) m' → Q () m') ∨
  (out = pa ∧ ∃ (a : Nat) (R : Mem 64 → Prop), (feMem pa a ⋆ wsMem 6 ws ⋆ R) m ∧
    ∀ m', (feMem pa (montInvChain a) ⋆ wsMem 6 ws ⋆ R) m' → Q () m')

/-- Combined two-layout specification (`disjoint ∨ out = pp`) for `p256_point_neg(out, pp)`. -/
def p256PointNegSpec : Spec [i64, i64] [] := fun (out, pp, ()) m Q _ =>
  (∃ (P : JacPt) (R : Mem 64 → Prop), (jacAny out ⋆ jacMem pp P ⋆ R) m ∧
    ∀ m', (jacMem out (jacNeg P) ⋆ jacMem pp P ⋆ R) m' → Q () m') ∨
  (out = pp ∧ ∃ (P : JacPt) (R : Mem 64 → Prop), (jacMem pp P ⋆ R) m ∧
    ∀ m', (jacMem pp (jacNeg P) ⋆ R) m' → Q () m')

/-- Combined two-layout specification (`disjoint ∨ out = pp`) for `p256_point_double`. -/
def p256PointDoubleSpec : Spec [i64, i64, i64] [] := fun (out, pp, ws, ()) m Q _ =>
  (∃ (P : JacPt) (R : Mem 64 → Prop), (jacAny out ⋆ jacMem pp P ⋆ wsMem 6 ws ⋆ R) m ∧
    ∀ m', (jacMem out (jacDoubleMont P) ⋆ jacMem pp P ⋆ wsMem 6 ws ⋆ R) m' → Q () m') ∨
  (out = pp ∧ ∃ (P : JacPt) (R : Mem 64 → Prop), (jacMem pp P ⋆ wsMem 6 ws ⋆ R) m ∧
    ∀ m', (jacMem pp (jacDoubleMont P) ⋆ wsMem 6 ws ⋆ R) m' → Q () m')

/-- Combined three-layout specification (`disjoint ∨ out = pp ∨ out = pq`) for `p256_point_add`. -/
def p256PointAddSpec : Spec [i64, i64, i64, i64] [] := fun (out, pp, pq, ws, ()) m Q _ =>
  (∃ (P Qp : JacPt) (R : Mem 64 → Prop),
    (jacAny out ⋆ jacMem pp P ⋆ jacMem pq Qp ⋆ wsMem 12 ws ⋆ R) m ∧
    ∀ m', (jacMem out (jacAddMont P Qp) ⋆ jacMem pp P ⋆ jacMem pq Qp ⋆ wsMem 12 ws ⋆ R) m' →
      Q () m') ∨
  (out = pp ∧ ∃ (P Qp : JacPt) (R : Mem 64 → Prop),
    (jacMem pp P ⋆ jacMem pq Qp ⋆ wsMem 12 ws ⋆ R) m ∧
    ∀ m', (jacMem pp (jacAddMont P Qp) ⋆ jacMem pq Qp ⋆ wsMem 12 ws ⋆ R) m' → Q () m') ∨
  (out = pq ∧ ∃ (P Qp : JacPt) (R : Mem 64 → Prop),
    (jacMem pp P ⋆ jacMem pq Qp ⋆ wsMem 12 ws ⋆ R) m ∧
    ∀ m', (jacMem pp P ⋆ jacMem pq (jacAddMont P Qp) ⋆ wsMem 12 ws ⋆ R) m' → Q () m')

/-- Specification for `p256_scalarmult(out, pscalar, ppt, ws)`. -/
def p256ScalarmultSpec : Spec [i64, i64, i64, i64] [] := fun (out, pscalar, ppt, ws, ()) m Q _ =>
  ∃ (ks : List (BitVec 64)) (x y : Nat) (R : Mem 64 → Prop),
    ks.length = 4 ∧ (affAny out ⋆ array64 pscalar ks ⋆ affMem ppt x y ⋆ wsMem 22 ws ⋆ R) m ∧
    ∀ m', let (ox, oy) := p256ScalarMul (limbsVal ks) x y
      (affMem out ox oy ⋆ array64 pscalar ks ⋆ affMem ppt x y ⋆ wsMem 22 ws ⋆ R) m' → Q () m'

/-- Specification for the 6-arg byte-buffer wrapper `p256_scalarmult_bytes`. -/
def p256ScalarmultBytesSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (pscalar, slen, ppt, plen, pout, olen, ()) m Q _ =>
    ∃ (sBs ptBs out0 : List UInt8) (R : Mem 64 → Prop),
      sBs.length ≤ maxNativeArenaBytes ∧ ptBs.length ≤ maxNativeArenaBytes ∧
      out0.length ≤ maxNativeArenaBytes ∧
      (Eq (sBs.At pscalar) ⋆ Eq (ptBs.At ppt) ⋆ Eq (out0.At pout) ⋆ R) m ∧
      slen = BitVec.ofNat 64 sBs.length ∧ plen = BitVec.ofNat 64 ptBs.length ∧
      olen = BitVec.ofNat 64 out0.length ∧
      ∀ (rc : BitVec 64) (outBs : List UInt8) (m' : Mem 64),
        outBs.length = out0.length → (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 ↔ sBs.length = 32 ∧ ptBs.length = 64 ∧ out0.length = 768 ∧
          littleEndian (ptBs.take 32) < p256 ∧ littleEndian (ptBs.drop 32) < p256) →
        (rc = 1#64 → outBs.take 64 = p256ScalarMulBytes sBs ptBs) →
        (rc = 0#64 → outBs = out0) →
        (Eq (outBs.At pout) ⋆ Eq (sBs.At pscalar) ⋆ Eq (ptBs.At ppt) ⋆ R) m' → Q (rc, ()) m'

/-- Disjoint output with aliased inputs (`pa = pb`) specification for `p256_add(out, pa, pa)`. -/
def p256AddSameInSpec : Spec [i64, i64, i64] [] := fun (out, pa, pb, ()) m Q _ =>
  pa = pb ∧ ∃ (as out0 : List (BitVec 64)) (R : Mem 64 → Prop),
    as.length = 4 ∧ out0.length = 4 ∧ limbsVal as < p256 ∧
    (array64 out out0 ⋆ array64 pa as ⋆ R) m ∧
    ∀ (rs : List (BitVec 64)) m', rs.length = 4 → p256AddRel as as rs →
      (array64 out rs ⋆ array64 pa as ⋆ R) m' → Q () m'

/-- Extended 5-layout specification for `p256_add` (4 standard layouts + `pa = pb`). -/
def p256AddEccSpec : Spec [i64, i64, i64] [] := Spec.or p256AddSpec p256AddSameInSpec

/-- Complete contract environment for the 13-function module `p256EccMod`. -/
def p256EccEnv : Env
  | "p256_mul", [.bits 64, .bits 64, .bits 64], [] => p256MulSpec
  | "p256_sqr", [.bits 64, .bits 64], [] => p256SqrSpec
  | "p256_add", [.bits 64, .bits 64, .bits 64], [] => p256AddEccSpec
  | "p256_sub", [.bits 64, .bits 64, .bits 64], [] => p256SubSpec
  | "p256_opp", [.bits 64, .bits 64], [] => p256OppSpec
  | "p256_selectznz", [.bits 64, .bits 64, .bits 64, .bits 64], [] => p256SelectznzSpec
  | "p256_fe_sqr_n", [.bits 64, .bits 64], [] => p256FeSqrNSpec
  | "p256_fe_inv", [.bits 64, .bits 64, .bits 64], [] => p256FeInvSpec
  | "p256_point_neg", [.bits 64, .bits 64], [] => p256PointNegSpec
  | "p256_point_double", [.bits 64, .bits 64, .bits 64], [] => p256PointDoubleSpec
  | "p256_point_add", [.bits 64, .bits 64, .bits 64, .bits 64], [] => p256PointAddSpec
  | "p256_scalarmult", [.bits 64, .bits 64, .bits 64, .bits 64], [] => p256ScalarmultSpec
  | "p256_scalarmult_bytes",
      [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      p256ScalarmultBytesSpec
  | _, _, _ => fun _ _ _ _ => False

/-! ## 3. Public Leakage Traces & `p256EccCtEnv` for DOIT Constant-Time Proofs -/

def eccLoad4Leak (p : BitVec 64) : LeakTrace :=
  [.load i64 p, .load i64 (p + 8#64), .load i64 (p + 16#64), .load i64 (p + 24#64)]
def eccStore4Leak (p : BitVec 64) : LeakTrace :=
  [.store i64 p, .store i64 (p + 8#64), .store i64 (p + 16#64), .store i64 (p + 24#64)]
def eccCopy4Leak (dst src : BitVec 64) : LeakTrace := eccLoad4Leak src ++ eccStore4Leak dst
def eccBinLeak (out pa pb : BitVec 64) : LeakTrace :=
  eccLoad4Leak pa ++ eccLoad4Leak pb ++ eccStore4Leak out
def eccUnLeak (out pa : BitVec 64) : LeakTrace := eccLoad4Leak pa ++ eccStore4Leak out
def eccCall2Leak (f : Sym) (out pa : BitVec 64) : LeakTrace := .call f :: eccUnLeak out pa
def eccCall3Leak (f : Sym) (out pa pb : BitVec 64) : LeakTrace := .call f :: eccBinLeak out pa pb
def eccCallSelLeak (out pa pb : BitVec 64) : LeakTrace :=
  .call "p256_selectznz" :: eccBinLeak out pa pb
def eccPointSelLeak (out pa pb : BitVec 64) : LeakTrace :=
  eccCallSelLeak out pa pb ++ eccCallSelLeak (out + 32#64) (pa + 32#64) (pb + 32#64) ++
  eccCallSelLeak (out + 64#64) (pa + 64#64) (pb + 64#64)
def feSqrNBodyLeak (px : BitVec 64) : Nat → LeakTrace
  | 0 => []
  | 1 => eccCall2Leak "p256_sqr" px px ++ [.branch false]
  | k + 2 => eccCall2Leak "p256_sqr" px px ++ [.branch true] ++ feSqrNBodyLeak px (k + 1)
def feSqrNCallLeak (px : BitVec 64) (n : Nat) : LeakTrace :=
  .call "p256_fe_sqr_n" :: feSqrNBodyLeak px n

def feInvCoreLeak (pa ws : BitVec 64) : LeakTrace :=
  let e2 := ws; let e4 := ws + 32#64; let e8 := ws + 64#64
  let e16 := ws + 96#64; let e32 := ws + 128#64; let r := ws + 160#64
  eccCall2Leak "p256_sqr" r pa ++ eccCall3Leak "p256_mul" e2 r pa ++
  eccCopy4Leak r e2 ++ feSqrNCallLeak r 2 ++ eccCall3Leak "p256_mul" e4 r e2 ++
  eccCopy4Leak r e4 ++ feSqrNCallLeak r 4 ++ eccCall3Leak "p256_mul" e8 r e4 ++
  eccCopy4Leak r e8 ++ feSqrNCallLeak r 8 ++ eccCall3Leak "p256_mul" e16 r e8 ++
  eccCopy4Leak r e16 ++ feSqrNCallLeak r 16 ++ eccCall3Leak "p256_mul" e32 r e16 ++
  eccCopy4Leak r e32 ++ feSqrNCallLeak r 32 ++ eccCall3Leak "p256_mul" r r pa ++
  feSqrNCallLeak r 96 ++ feSqrNCallLeak r 32 ++ eccCall3Leak "p256_mul" r r e32 ++
  feSqrNCallLeak r 32 ++ eccCall3Leak "p256_mul" r r e32 ++
  feSqrNCallLeak r 16 ++ eccCall3Leak "p256_mul" r r e16 ++
  feSqrNCallLeak r 8 ++ eccCall3Leak "p256_mul" r r e8 ++
  feSqrNCallLeak r 4 ++ eccCall3Leak "p256_mul" r r e4 ++
  feSqrNCallLeak r 2 ++ eccCall3Leak "p256_mul" r r e2 ++ feSqrNCallLeak r 2

def feInvBodyLeak (out pa ws : BitVec 64) : LeakTrace :=
  feInvCoreLeak pa ws ++ eccCall3Leak "p256_mul" out (ws + 160#64) pa

def feInvCallLeak (out pa ws : BitVec 64) : LeakTrace :=
  .call "p256_fe_inv" :: feInvBodyLeak out pa ws

def pointNegBodyLeak (out pp : BitVec 64) : LeakTrace :=
  eccCopy4Leak out pp ++ eccCall2Leak "p256_opp" (out + 32#64) (pp + 32#64) ++
  eccCopy4Leak (out + 64#64) (pp + 64#64)

def pointDoubleCoreLeak (pp ws : BitVec 64) : LeakTrace :=
  let x1 := pp; let y1 := pp + 32#64; let z1 := pp + 64#64
  let s0 := ws; let s1 := ws + 32#64; let s2 := ws + 64#64
  let s3 := ws + 96#64; let s4 := ws + 128#64; let s5 := ws + 160#64
  eccCall2Leak "p256_sqr" s0 z1 ++ eccCall2Leak "p256_sqr" s1 y1 ++
  eccCall3Leak "p256_mul" s2 x1 s1 ++ eccCall3Leak "p256_sub" s3 x1 s0 ++
  eccCall3Leak "p256_add" s4 x1 s0 ++ eccCall3Leak "p256_mul" s5 s3 s4 ++
  eccCall3Leak "p256_add" s3 s5 s5 ++ eccCall3Leak "p256_add" s3 s3 s5 ++
  eccCall3Leak "p256_add" s4 s2 s2 ++ eccCall3Leak "p256_add" s4 s4 s4 ++
  eccCall3Leak "p256_add" s5 s4 s4 ++ eccCall2Leak "p256_sqr" s2 s3 ++
  eccCall3Leak "p256_sub" s2 s2 s5 ++ eccCall3Leak "p256_add" s5 y1 z1 ++
  eccCall2Leak "p256_sqr" s5 s5 ++ eccCall3Leak "p256_sub" s5 s5 s1 ++
  eccCall3Leak "p256_sub" s5 s5 s0 ++ eccCall2Leak "p256_sqr" s0 s1 ++
  eccCall3Leak "p256_add" s0 s0 s0 ++ eccCall3Leak "p256_add" s0 s0 s0 ++
  eccCall3Leak "p256_add" s0 s0 s0 ++ eccCall3Leak "p256_sub" s4 s4 s2 ++
  eccCall3Leak "p256_mul" s4 s3 s4 ++ eccCall3Leak "p256_sub" s4 s4 s0

def pointDoubleBodyLeak (out pp ws : BitVec 64) : LeakTrace :=
  pointDoubleCoreLeak pp ws ++
  eccCopy4Leak out (ws + 64#64) ++ eccCopy4Leak (out + 32#64) (ws + 128#64) ++
  eccCopy4Leak (out + 64#64) (ws + 160#64)

def pointDoubleCallLeak (out pp ws : BitVec 64) : LeakTrace :=
  .call "p256_point_double" :: pointDoubleBodyLeak out pp ws

def pointAddBodyLeak (out pp pq ws : BitVec 64) : LeakTrace :=
  let dblOut := ws + 288#64; let x1 := pp; let y1 := pp + 32#64; let z1 := pp + 64#64
  let x2 := pq; let y2 := pq + 32#64; let z2 := pq + 64#64
  let s0 := ws; let s1 := ws + 32#64; let s2 := ws + 64#64; let s3 := ws + 96#64
  let s4 := ws + 128#64; let s5 := ws + 160#64
  let s6 := ws + 192#64; let s7 := ws + 224#64; let s8 := ws + 256#64
  pointDoubleCallLeak dblOut pp ws ++
  eccCall2Leak "p256_sqr" s0 z1 ++ eccCall2Leak "p256_sqr" s1 z2 ++
  eccCall3Leak "p256_mul" s2 x1 s1 ++ eccCall3Leak "p256_mul" s3 x2 s0 ++
  eccCall3Leak "p256_mul" s1 s1 z2 ++ eccCall3Leak "p256_mul" s4 y1 s1 ++
  eccCall3Leak "p256_mul" s0 s0 z1 ++ eccCall3Leak "p256_mul" s5 y2 s0 ++
  eccCall3Leak "p256_sub" s0 s3 s2 ++ eccCall3Leak "p256_sub" s1 s5 s4 ++
  eccLoad4Leak s0 ++ eccLoad4Leak s1 ++ eccLoad4Leak z2 ++ eccLoad4Leak z1 ++
  eccCall2Leak "p256_sqr" s3 s0 ++ eccCall3Leak "p256_mul" s5 s0 s3 ++
  eccCall3Leak "p256_mul" s2 s2 s3 ++ eccCall2Leak "p256_sqr" s3 s1 ++
  eccCall3Leak "p256_sub" s6 s3 s5 ++ eccCall3Leak "p256_sub" s6 s6 s2 ++
  eccCall3Leak "p256_sub" s6 s6 s2 ++ eccCall3Leak "p256_sub" s2 s2 s6 ++
  eccCall3Leak "p256_mul" s2 s1 s2 ++ eccCall3Leak "p256_mul" s4 s4 s5 ++
  eccCall3Leak "p256_sub" s7 s2 s4 ++ eccCall3Leak "p256_mul" s8 z1 z2 ++
  eccCall3Leak "p256_mul" s8 s8 s0 ++
  eccPointSelLeak s6 s6 dblOut ++ eccPointSelLeak s6 s6 pp ++ eccPointSelLeak out s6 pq

def pointAddCallLeak (out pp pq ws : BitVec 64) : LeakTrace :=
  .call "p256_point_add" :: pointAddBodyLeak out pp pq ws

def scalarmultLoopLeak (ws : BitVec 64) : Nat → LeakTrace
  | 0 => []
  | 1 =>
      pointDoubleCallLeak (ws + 480#64) (ws + 480#64) ws ++
      pointAddCallLeak (ws + 576#64) (ws + 480#64) (ws + 384#64) ws ++
      eccPointSelLeak (ws + 480#64) (ws + 480#64) (ws + 576#64) ++ [.branch false]
  | k + 2 =>
      pointDoubleCallLeak (ws + 480#64) (ws + 480#64) ws ++
      pointAddCallLeak (ws + 576#64) (ws + 480#64) (ws + 384#64) ws ++
      eccPointSelLeak (ws + 480#64) (ws + 480#64) (ws + 576#64) ++ [.branch true] ++
      scalarmultLoopLeak ws (k + 1)

/-- Public pointer inputs `(out, pscalar, ppt, ws)` for `p256_scalarmult`. -/
structure P256ScalarmultPub where
  out : BitVec 64
  pscalar : BitVec 64
  ppt : BitVec 64
  ws : BitVec 64

/-- Secret witness state for `p256_scalarmult`. -/
structure P256ScalarmultSec where
  ks : List (BitVec 64)
  R : Mem 64 → Prop
  m : Mem 64

/-- Complete public leakage trace of `p256_scalarmult(out, pscalar, ppt, ws)` — depends ONLY on
the 4 public buffer pointers, never on the secret scalar or secret point coordinates! -/
def p256ScalarmultPubLeak (pub : P256ScalarmultPub) : LeakTrace :=
  let out := pub.out; let pscalar := pub.pscalar; let ppt := pub.ppt; let ws := pub.ws
  let pP := ws + 384#64; let pAcc := ws + 480#64; let pTmp := ws + 576#64; let pCst := ws + 672#64
  eccLoad4Leak pscalar ++ eccStore4Leak pCst ++
  eccCall3Leak "p256_mul" pP ppt pCst ++
  eccCall3Leak "p256_mul" (pP + 32#64) (ppt + 32#64) pCst ++
  eccLoad4Leak ppt ++ eccLoad4Leak (ppt + 32#64) ++ eccStore4Leak pCst ++ eccStore4Leak ws ++
  eccCallSelLeak (pP + 64#64) pCst ws ++
  eccStore4Leak pAcc ++ eccStore4Leak (pAcc + 32#64) ++ eccStore4Leak (pAcc + 64#64) ++
  scalarmultLoopLeak ws 256 ++ feInvCallLeak pTmp (pAcc + 64#64) ws ++
  eccCall2Leak "p256_sqr" (pTmp + 32#64) pTmp ++
  eccCall3Leak "p256_mul" (pTmp + 64#64) (pTmp + 32#64) pTmp ++
  eccCall3Leak "p256_mul" (pTmp + 32#64) pAcc (pTmp + 32#64) ++
  eccCall3Leak "p256_mul" (pTmp + 64#64) (pAcc + 32#64) (pTmp + 64#64) ++
  eccStore4Leak pCst ++ eccCall3Leak "p256_mul" out (pTmp + 32#64) pCst ++
  eccCall3Leak "p256_mul" (out + 32#64) (pTmp + 64#64) pCst

/-- Reusable constant-time heap preservation + fixed public leakage contract. -/
def ctPres (P : Mem 64 → Prop) (l : LeakTrace) (m : Mem 64) (tr : LeakTrace)
    (Q : PostG LeakTrace []) : Prop :=
  ∃ R : Mem 64 → Prop, (P ⋆ R) m ∧ ∀ m', (P ⋆ R) m' → Q () m' (tr ++ l)

/-- Multi-layout `ObsSem.ct` spec for binary 4-limb field ops. -/
def feBinCtSpec : SpecG LeakTrace [i64, i64, i64] [] := fun (out, pa, pb, ()) m tr Q _ =>
  let l := eccBinLeak out pa pb
  ctPres (feAny out ⋆ feAny pa ⋆ feAny pb) l m tr Q ∨
  (out = pa ∧ ctPres (feAny pa ⋆ feAny pb) l m tr Q) ∨
  (out = pb ∧ ctPres (feAny pa ⋆ feAny pb) l m tr Q) ∨
  (out = pa ∧ pb = pa ∧ ctPres (feAny pa) l m tr Q) ∨
  (pa = pb ∧ ctPres (feAny out ⋆ feAny pa) l m tr Q)

/-- Multi-layout `ObsSem.ct` spec for unary 4-limb field ops (`disjoint ∨ out=a`). -/
def feUnCtSpec : SpecG LeakTrace [i64, i64] [] := fun (out, pa, ()) m tr Q _ =>
  let l := eccUnLeak out pa
  ctPres (feAny out ⋆ feAny pa) l m tr Q ∨ (out = pa ∧ ctPres (feAny pa) l m tr Q)

/-- Multi-layout `ObsSem.ct` spec for `p256_selectznz` (`cond` is secret!). -/
def feSelCtSpec : SpecG LeakTrace [i64, i64, i64, i64] [] := fun (out, _, pa, pb, ()) m tr Q _ =>
  let l := eccBinLeak out pa pb
  ctPres (feAny out ⋆ feAny pa ⋆ feAny pb) l m tr Q ∨
  (out = pa ∧ ctPres (feAny pa ⋆ feAny pb) l m tr Q) ∨
  (out = pb ∧ ctPres (feAny pa ⋆ feAny pb) l m tr Q)

def feSqrNCtSpec : SpecG LeakTrace [i64, i64] [] := fun (px, n, ()) m tr Q _ =>
  1 ≤ n.toNat ∧ ctPres (feAny px) (feSqrNBodyLeak px n.toNat) m tr Q

def feInvCtSpec : SpecG LeakTrace [i64, i64, i64] [] := fun (out, pa, ws, ()) m tr Q _ =>
  let l := feInvBodyLeak out pa ws
  ctPres (feAny out ⋆ feAny pa ⋆ wsMem 6 ws) l m tr Q ∨
  (out = pa ∧ ctPres (feAny pa ⋆ wsMem 6 ws) l m tr Q)

def pointDoubleCtSpec : SpecG LeakTrace [i64, i64, i64] [] := fun (out, pp, ws, ()) m tr Q _ =>
  let l := pointDoubleBodyLeak out pp ws
  ctPres (jacAny out ⋆ jacAny pp ⋆ wsMem 6 ws) l m tr Q ∨
  (out = pp ∧ ctPres (jacAny pp ⋆ wsMem 6 ws) l m tr Q)

def pointAddCtSpec : SpecG LeakTrace [i64, i64, i64, i64] [] :=
  fun (out, pp, pq, ws, ()) m tr Q _ =>
    ctPres (jacAny out ⋆ jacAny pp ⋆ jacAny pq ⋆ wsMem 12 ws) (pointAddBodyLeak out pp pq ws) m tr Q

/-- DOIT constant-time procedure environment `WpEnvG LeakTrace` for `p256EccMod`. -/
def p256EccCtEnv : WpEnvG LeakTrace where
  call
    | "p256_mul", [.bits 64, .bits 64, .bits 64], [] => feBinCtSpec
    | "p256_sqr", [.bits 64, .bits 64], [] => feUnCtSpec
    | "p256_add", [.bits 64, .bits 64, .bits 64], [] => feBinCtSpec
    | "p256_sub", [.bits 64, .bits 64, .bits 64], [] => feBinCtSpec
    | "p256_opp", [.bits 64, .bits 64], [] => feUnCtSpec
    | "p256_selectznz", [.bits 64, .bits 64, .bits 64, .bits 64], [] => feSelCtSpec
    | "p256_fe_sqr_n", [.bits 64, .bits 64], [] => feSqrNCtSpec
    | "p256_fe_inv", [.bits 64, .bits 64, .bits 64], [] => feInvCtSpec
    | "p256_point_double", [.bits 64, .bits 64, .bits 64], [] => pointDoubleCtSpec
    | "p256_point_add", [.bits 64, .bits 64, .bits 64, .bits 64], [] => pointAddCtSpec
    | _, _, _ => fun _ _ _ _ _ => False

end

/-! ## 4. FrameCalc Rules & Field/Memory Stepping Lemmas -/

public section

private theorem list4_bv_eq {xs : List (BitVec 64)} (h : xs.length = 4) :
    ∃ x0 x1 x2 x3, xs = [x0, x1, x2, x3] := by
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩⟩ <;> simp at h
  exact ⟨x0, x1, x2, x3, rfl⟩

private theorem p256_eq_adx : p256 = P256ADX.p256 := rfl
private theorem p256_eq_as : p256 = P256AddSubMath.p256 := rfl
private theorem montMul_eq_adx (a b : Nat) : montMul a b = P256ADX.p256MontMul a b := rfl
private theorem montSqr_eq_adx (a : Nat) : montSqr a = P256ADX.p256MontSqr a := rfl

private theorem sep_mono_left {P P' Q : Mem 64 → Prop} (h : ∀ m, P m → P' m)
    {m : Mem 64} (hm : (P ⋆ Q) m) : (P' ⋆ Q) m :=
  Std.ExtHashMap.sep_mono h (fun _ hq => hq) hm
private theorem feMem_to_feAny {p : BitVec 64} {v : Nat} {m : Mem 64}
    (h : feMem p v m) : feAny p m := let ⟨xs, hlen, _, _, ha⟩ := h; ⟨xs, hlen, ha⟩
private theorem jacMem_to_jacAny {p : BitVec 64} {P : JacPt} {m : Mem 64}
    (h : jacMem p P m) : jacAny p m :=
  Std.ExtHashMap.sep_mono
    (fun _ h1 => Std.ExtHashMap.sep_mono
      (fun _ hx => feMem_to_feAny hx) (fun _ hy => feMem_to_feAny hy) h1)
    (fun _ hz => feMem_to_feAny hz) h
private theorem feAny_elim {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (feAny p ⋆ R) m) : ∃ xs : List (BitVec 64), xs.length = 4 ∧ (array64 p xs ⋆ R) m := by
  obtain ⟨xs, h1⟩ := sep_ex_l.mp h; obtain ⟨hl, hm⟩ := sep_pure_l.mp h1; exact ⟨xs, hl, hm⟩
private theorem feMem_elim {p : BitVec 64} {v : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (feMem p v ⋆ R) m) :
    ∃ xs : List (BitVec 64), xs.length = 4 ∧ limbsVal xs = v ∧ v < p256 ∧ (array64 p xs ⋆ R) m := by
  obtain ⟨xs, h1⟩ := sep_ex_l.mp h; obtain ⟨hl, h2⟩ := sep_pure_l.mp h1
  obtain ⟨hv, h3⟩ := sep_pure_l.mp h2; obtain ⟨hlt, hm⟩ := sep_pure_l.mp h3
  exact ⟨xs, hl, hv, hlt, hm⟩
private theorem feAny_intro {p : BitVec 64} {xs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hlen : xs.length = 4) (h : (array64 p xs ⋆ R) m) : (feAny p ⋆ R) m :=
  sep_mono_left (fun _ hm => ⟨xs, hlen, hm⟩) h
private theorem feMem_intro {p : BitVec 64} {xs : List (BitVec 64)} {v : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hlen : xs.length = 4) (hv : limbsVal xs = v)
    (hlt : v < p256) (h : (array64 p xs ⋆ R) m) : (feMem p v ⋆ R) m :=
  sep_mono_left (fun _ hm => ⟨xs, hlen, hv, hlt, hm⟩) h
private theorem jacMem_eq (p : BitVec 64) (P : JacPt) :
    jacMem p P = (feMem p P.X ⋆ feMem (p + 32#64) P.Y ⋆ feMem (p + 64#64) P.Z) := rfl
private theorem jacAny_eq (p : BitVec 64) :
    jacAny p = (feAny p ⋆ feAny (p + 32#64) ⋆ feAny (p + 64#64)) := rfl
private theorem affMem_eq (p : BitVec 64) (x y : Nat) :
    affMem p x y = (feMem p x ⋆ feMem (p + 32#64) y) := rfl
private theorem affAny_eq (p : BitVec 64) : affAny p = (feAny p ⋆ feAny (p + 32#64)) := rfl

private theorem wsMem_add (a b : Nat) (p : BitVec 64) :
    wsMem (a + b) p = (wsMem a p ⋆ wsMem b (p + BitVec.ofNat 64 (32 * a))) := by
  induction a generalizing p with
  | zero => simp [wsMem, emp_sep]
  | succ k ih =>
    rw [Nat.succ_add, wsMem, wsMem, ih (p + 32#64), sep_assoc, BitVec.add_assoc]
    congr 3; apply BitVec.eq_of_toNat_eq; simp [Nat.mul_add]; omega

private theorem wsMem_3_eq (p : BitVec 64) : wsMem 3 p = jacAny p := by
  simp only [wsMem, jacAny, sep_emp, BitVec.add_assoc, sep_assoc]
  simp only [show (32#64 : BitVec 64) + 32#64 = 64#64 from rfl]

private theorem wsMem_6_eq (ws : BitVec 64) :
    wsMem 6 ws =
      (feAny ws ⋆ feAny (ws + 32#64) ⋆ feAny (ws + 64#64) ⋆
       feAny (ws + 96#64) ⋆ feAny (ws + 128#64) ⋆ feAny (ws + 160#64)) := by
  simp only [wsMem, sep_emp, BitVec.add_assoc, sep_assoc]
  simp only [show (32#64 : BitVec 64) + 32#64 = 64#64 from rfl,
    show (32#64 : BitVec 64) + 64#64 = 96#64 from rfl,
    show (32#64 : BitVec 64) + 96#64 = 128#64 from rfl,
    show (32#64 : BitVec 64) + 128#64 = 160#64 from rfl]

private theorem wsMem_12_split6 (ws : BitVec 64) :
    wsMem 12 ws = (wsMem 6 ws ⋆ wsMem 6 (ws + 192#64)) :=
  wsMem_add 6 6 ws

private theorem wsMem_12_eq (ws : BitVec 64) :
    wsMem 12 ws = (wsMem 6 ws ⋆ jacAny (ws + 192#64) ⋆ jacAny (ws + 288#64)) := by
  rw [wsMem_12_split6, wsMem_add 3 3 (ws + 192#64), wsMem_3_eq, wsMem_3_eq,
    BitVec.add_assoc, show (192#64 : BitVec 64) + 96#64 = 288#64 from rfl, sep_assoc]

private theorem wsMem_22_eq (ws : BitVec 64) :
    wsMem 22 ws =
      (wsMem 12 ws ⋆ jacAny (ws + 384#64) ⋆ jacAny (ws + 480#64) ⋆
       jacAny (ws + 576#64) ⋆ feAny (ws + 672#64)) := by
  rw [wsMem_add 12 10 ws, wsMem_add 3 7 (ws + 384#64), wsMem_3_eq,
    BitVec.add_assoc, show (384#64 : BitVec 64) + 96#64 = 480#64 from rfl,
    wsMem_add 3 4 (ws + 480#64), wsMem_3_eq,
    BitVec.add_assoc, show (480#64 : BitVec 64) + 96#64 = 576#64 from rfl,
    wsMem_add 3 1 (ws + 576#64), wsMem_3_eq,
    BitVec.add_assoc, show (576#64 : BitVec 64) + 96#64 = 672#64 from rfl,
    show wsMem 1 (ws + 672#64) = feAny (ws + 672#64) by simp [wsMem, sep_emp],
    sep_assoc, sep_assoc, sep_assoc]

attribute [local framecalc →] feMem_to_feAny jacMem_to_jacAny
attribute [local framecalc] wsMem_6_eq wsMem_12_eq wsMem_22_eq
attribute [local framecalc] jacMem_eq jacAny_eq affMem_eq affAny_eq

section CoreSteps
variable {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}

private theorem copy4K_step {dst src : BitVec 64} {a : Nat} {R : Mem 64 → Prop}
    {k : Expr Val Cont rs} (hm : (feAny dst ⋆ feMem src a ⋆ R) m)
    (hk : ∀ m', (feMem dst a ⋆ feMem src a ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (copy4K dst src k) m := by
  obtain ⟨old, hold, hm1⟩ := feAny_elim (sep_ac hm : (feAny dst ⋆ (feMem src a ⋆ R)) m)
  obtain ⟨xs, hxs, hval, hlt, hm2⟩ :=
    feMem_elim (sep_ac hm1 : (feMem src a ⋆ (array64 dst old ⋆ R)) m)
  obtain ⟨x0, x1, x2, x3, rfl⟩ := list4_bv_eq hxs
  unfold copy4K
  refine load4K_spec x0 x1 x2 x3 hm2 <|
    store4K_spec hold (sep_ac hm2 : (array64 dst old ⋆ (array64 src [x0, x1, x2, x3] ⋆ R)) m)
      fun m' hm' => ?_
  have h1 : (feMem dst a ⋆ (array64 src [x0, x1, x2, x3] ⋆ R)) m' :=
    feMem_intro rfl hval hlt hm'
  exact hk m' (sep_ac (feMem_intro rfl hval hlt (sep_ac h1) : (feMem src a ⋆ (feMem dst a ⋆ R)) m'))

private theorem copy4K_alias_step {p : BitVec 64} {a : Nat} {R : Mem 64 → Prop}
    {k : Expr Val Cont rs} (hm : (feMem p a ⋆ R) m)
    (hk : ∀ m', (feMem p a ⋆ R) m' → wp Γ Q X k m') : wp Γ Q X (copy4K p p k) m := by
  obtain ⟨xs, hxs, hval, hlt, hm1⟩ := feMem_elim hm
  obtain ⟨x0, x1, x2, x3, rfl⟩ := list4_bv_eq hxs
  unfold copy4K
  exact load4K_spec x0 x1 x2 x3 hm1
    (store4K_spec rfl hm1 fun m' hm' => hk m' (feMem_intro rfl hval hlt hm'))

private theorem storeConst4K_step {dst c0 c1 c2 c3 : BitVec 64} {v : Nat} {R : Mem 64 → Prop}
    {k : Expr Val Cont rs} (hv : limbsVal [c0, c1, c2, c3] = v) (hlt : v < p256)
    (hm : (feAny dst ⋆ R) m) (hk : ∀ m', (feMem dst v ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (storeConst4K dst c0 c1 c2 c3 k) m := by
  obtain ⟨old, hold, hm0⟩ := feAny_elim hm
  obtain ⟨o0, o1, o2, o3, rfl⟩ := list4_bv_eq hold
  unfold storeConst4K; t_wp_unfold
  obtain ⟨h0, hm1⟩ := store_array64 c0 (i := 0) (by simp) hm0
  rw [show dst + BitVec.ofNat 64 (8 * 0) = dst by simp] at h0 hm1
  obtain ⟨h1, hm2⟩ := store_array64 c1 (i := 1) (by simp) hm1
  obtain ⟨h2, hm3⟩ := store_array64 c2 (i := 2) (by simp) hm2
  obtain ⟨h3, hm4⟩ := store_array64 c3 (i := 3) (by simp) hm3
  simp only [List.set, show BitVec.ofNat 64 (8 * 1) = 8#64 from rfl,
    show BitVec.ofNat 64 (8 * 2) = 16#64 from rfl,
    show BitVec.ofNat 64 (8 * 3) = 24#64 from rfl] at h1 h2 h3 hm4
  exact ⟨h0, h1, h2, h3, hk _ (feMem_intro rfl hv hlt hm4)⟩

private theorem bv_or_eq_zero_iff (x y : BitVec 64) : (x ||| y) = 0#64 ↔ x = 0#64 ∧ y = 0#64 := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun ⟨hx, hy⟩ => by simp [hx, hy]⟩ <;>
    (apply BitVec.eq_of_getElem_eq; intro i hi
     have hb : (x ||| y)[i] = false := by rw [h]; exact BitVec.getElem_zero hi
     rw [BitVec.getElem_or, Bool.or_eq_false_iff] at hb; simp [BitVec.getElem_zero, hb])

private theorem or4_eq_zero_iff (a0 a1 a2 a3 : BitVec 64) :
    ((a0 ||| a1) ||| (a2 ||| a3)) = 0#64 ↔ limbsVal [a0, a1, a2, a3] = 0 := by
  rw [limbsVal4_eq, bv_or_eq_zero_iff, bv_or_eq_zero_iff, bv_or_eq_zero_iff]
  refine ⟨fun ⟨⟨h0, h1⟩, ⟨h2, h3⟩⟩ => by simp [h0, h1, h2, h3], fun h => ?_⟩
  exact ⟨⟨BitVec.eq_of_toNat_eq (by change a0.toNat = 0; omega),
          BitVec.eq_of_toNat_eq (by change a1.toNat = 0; omega)⟩,
         ⟨BitVec.eq_of_toNat_eq (by change a2.toNat = 0; omega),
          BitVec.eq_of_toNat_eq (by change a3.toNat = 0; omega)⟩⟩

private theorem isZero4K_step {p : BitVec 64} {v : Nat} {R : Mem 64 → Prop}
    {k : BitVec 64 → Expr Val Cont rs} (hm : (feMem p v ⋆ R) m)
    (hk : wp Γ Q X (k (if v = 0 then 1#64 else 0#64)) m) : wp Γ Q X (isZero4K p k) m := by
  obtain ⟨xs, hxs, hval, _, hm1⟩ := feMem_elim hm
  obtain ⟨a0, a1, a2, a3, rfl⟩ := list4_bv_eq hxs
  unfold isZero4K; refine load4K_spec a0 a1 a2 a3 hm1 ?_; t_wp_unfold
  have hiff : ((a0 ||| a1) ||| (a2 ||| a3)) = 0#64 ↔ v = 0 := by
    rw [← hval]; exact or4_eq_zero_iff a0 a1 a2 a3
  by_cases hv : v = 0
  · have h1 : a0 ||| a1 ||| (a2 ||| a3) = 0 := hiff.mpr hv
    simp only [h1, hv, ↓reduceIte] at hk ⊢; exact hk
  · have h1 : ¬ (a0 ||| a1 ||| (a2 ||| a3) = 0) := mt hiff.mp hv
    simp only [h1, hv, ↓reduceIte] at hk ⊢; exact hk

private theorem wp_offsetK_step (base off : BitVec 64) (k : BitVec 64 → Expr Val Cont rs)
    (hk : wp Γ Q X (k (base + off)) m) : wp Γ Q X (offsetK base off k) m := by
  unfold offsetK
  by_cases h0 : (off == 0#64) = true
  · have heq : off = 0#64 := beq_iff_eq.mp h0; rw [ite_eq_left h0]; simpa [heq] using hk
  · rw [ite_eq_right h0]; exact hk

private theorem isZero8K_step {p : BitVec 64} {x y : Nat} {R : Mem 64 → Prop}
    {k : BitVec 64 → Expr Val Cont rs} (hm : (affMem p x y ⋆ R) m)
    (hk : wp Γ Q X (k (if x = 0 ∧ y = 0 then 1#64 else 0#64)) m) :
    wp Γ Q X (isZero8K p k) m := by
  obtain ⟨xs, hxs, hvx, _, hm1⟩ :=
    feMem_elim (sep_ac hm : (feMem p x ⋆ (feMem (p + 32#64) y ⋆ R)) m)
  obtain ⟨ys, hys, hvy, _, hm2⟩ :=
    feMem_elim (sep_ac hm1 : (feMem (p + 32#64) y ⋆ (array64 p xs ⋆ R)) m)
  obtain ⟨a0, a1, a2, a3, rfl⟩ := list4_bv_eq hxs; obtain ⟨b0, b1, b2, b3, rfl⟩ := list4_bv_eq hys
  unfold isZero8K
  refine load4K_spec a0 a1 a2 a3
    (sep_ac hm2 : (array64 p [a0, a1, a2, a3] ⋆ (array64 (p + 32#64) [b0, b1, b2, b3] ⋆ R)) m) <|
    wp_offsetK_step p 32#64 _ <| load4K_spec b0 b1 b2 b3 hm2 ?_
  t_wp_unfold
  have hiff : (((a0 ||| a1) ||| (a2 ||| a3)) ||| ((b0 ||| b1) ||| (b2 ||| b3))) = 0#64 ↔
      x = 0 ∧ y = 0 := by
    have hx : ((a0 ||| a1) ||| (a2 ||| a3)) = 0#64 ↔ x = 0 := by
      rw [← hvx]; exact or4_eq_zero_iff a0 a1 a2 a3
    have hy : ((b0 ||| b1) ||| (b2 ||| b3)) = 0#64 ↔ y = 0 := by
      rw [← hvy]; exact or4_eq_zero_iff b0 b1 b2 b3
    rw [← hx, ← hy]; exact bv_or_eq_zero_iff _ _
  by_cases hxy : x = 0 ∧ y = 0
  · have h1 : a0 ||| a1 ||| (a2 ||| a3) ||| (b0 ||| b1 ||| (b2 ||| b3)) = 0 := hiff.mpr hxy
    simp only [h1, hxy, ↓reduceIte] at hk ⊢; exact hk
  · have h1 : ¬ (a0 ||| a1 ||| (a2 ||| a3) ||| (b0 ||| b1 ||| (b2 ||| b3)) = 0) := mt hiff.mp hxy
    simp only [h1, hxy, ↓reduceIte] at hk ⊢; exact hk

private theorem extractBit4K_step (k0 k1 k2 k3 bitIdx : BitVec 64) (hlt : bitIdx.toNat < 256)
    (k : BitVec 64 → Expr Val Cont rs)
    (hk : wp Γ Q X (k (BitVec.ofNat 64 ((limbsVal [k0, k1, k2, k3] / 2 ^ bitIdx.toNat) % 2))) m) :
    wp Γ Q X (extractBit4K k0 k1 k2 k3 bitIdx k) m := by
  unfold extractBit4K; t_wp_unfold
  let q := bitIdx.toNat / 64; let r := bitIdx.toNat % 64
  have hr_lt : r < 64 := Nat.mod_lt _ (by decide)
  have hsplit : bitIdx.toNat = 64 * q + r := by dsimp only [q, r]; omega
  have hwidx : (bitIdx >>> 6).toNat = q := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hsh : (bitIdx &&& (63 : BitVec 64)).toNat % 64 = r := by
    change (bitIdx &&& 63#64).toNat % 64 = r
    rw [BitVec.toNat_and, show (63#64 : BitVec 64).toNat = 2 ^ 6 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod bitIdx.toNat 6, Nat.mod_eq_of_lt hr_lt]
  have hand1 : ∀ w : BitVec 64,
      (w >>> ((bitIdx &&& (63 : BitVec 64)).toNat % 64)) &&& (1 : BitVec 64) =
        BitVec.ofNat 64 ((w.toNat / 2 ^ r) % 2) := fun w => by
    apply BitVec.eq_of_toNat_eq; rw [hsh]
    change ((w >>> r) &&& 1#64).toNat = (BitVec.ofNat 64 ((w.toNat / 2 ^ r) % 2)).toNat
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      show (1#64 : BitVec 64).toNat = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))]
  have heq_iff : ∀ (c : Nat) (cbv : BitVec 64), c < 4 → cbv.toNat = c →
      (bitIdx >>> 6 = cbv ↔ q = c) := fun c cbv _ hcbv =>
    ⟨fun h => by have := congrArg BitVec.toNat h; omega, fun h => BitVec.eq_of_toNat_eq (by omega)⟩
  have hdiv64 : ∀ (lo hi : Nat), lo < 2 ^ 64 → (lo + 2 ^ 64 * hi) / 2 ^ 64 = hi :=
    fun lo hi hlo => by
      rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hlo, Nat.zero_add]
  have hdiv_mod2 : ∀ (lo hi : Nat), ((lo + 2 ^ 64 * hi) / 2 ^ r) % 2 = (lo / 2 ^ r) % 2 := by
    intro lo hi
    have hpow : 2 ^ 64 = 2 ^ r * (2 * 2 ^ (63 - r)) := by
      rw [show 2 * 2 ^ (63 - r) = 2 ^ (64 - r) by
        rw [show 64 - r = (63 - r) + 1 by omega, Nat.pow_succ, Nat.mul_comm], ← Nat.pow_add]
      congr 1; omega
    have hrw : lo + 2 ^ 64 * hi = lo + 2 ^ r * (2 * (2 ^ (63 - r) * hi)) := by
      rw [hpow, Nat.mul_assoc, Nat.mul_assoc]
    rw [hrw, Nat.add_mul_div_left _ _ (Nat.two_pow_pos r), Nat.add_mul_mod_self_left]
  have h0eq := heq_iff 0 0 (by decide) rfl
  have h1eq := heq_iff 1 1 (by decide) rfl
  have h2eq := heq_iff 2 2 (by decide) rfl
  have hbit :
      ((if bitIdx >>> 6 = 0 then k0 else if bitIdx >>> 6 = 1 then k1
        else if bitIdx >>> 6 = 2 then k2 else k3) >>> ((bitIdx &&& 63).toNat % 64)) &&& 1 =
      BitVec.ofNat 64 ((limbsVal [k0, k1, k2, k3] / 2 ^ bitIdx.toNat) % 2) := by
    rcases (show q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 by dsimp only [q]; omega) with hq | hq | hq | hq
    · rw [ite_eq_left (h0eq.mpr hq), hand1, hsplit, hq, Nat.mul_zero, Nat.zero_add,
        limbsVal4_eq, hdiv_mod2]
    · rw [ite_eq_right (mt h0eq.mp (by omega)), ite_eq_left (h1eq.mpr hq), hand1, hsplit, hq,
        Nat.mul_one, Nat.pow_add, ← Nat.div_div_eq_div_mul, limbsVal4_eq,
        hdiv64 _ _ k0.isLt, hdiv_mod2]
    · rw [ite_eq_right (mt h0eq.mp (by omega)), ite_eq_right (mt h1eq.mp (by omega)),
        ite_eq_left (h2eq.mpr hq), hand1, hsplit, hq, show 64 * 2 + r = 64 + (64 + r) by omega,
        Nat.pow_add, Nat.pow_add, ← Nat.div_div_eq_div_mul, limbsVal4_eq, hdiv64 _ _ k0.isLt,
        ← Nat.div_div_eq_div_mul, hdiv64 _ _ k1.isLt, hdiv_mod2]
    · rw [ite_eq_right (mt h0eq.mp (by omega)), ite_eq_right (mt h1eq.mp (by omega)),
        ite_eq_right (mt h2eq.mp (by omega)), hand1, hsplit, hq,
        show 64 * 3 + r = 64 + (64 + (64 + r)) by omega, Nat.pow_add, Nat.pow_add, Nat.pow_add,
        ← Nat.div_div_eq_div_mul, limbsVal4_eq, hdiv64 _ _ k0.isLt,
        ← Nat.div_div_eq_div_mul, hdiv64 _ _ k1.isLt, ← Nat.div_div_eq_div_mul, hdiv64 _ _ k2.isLt]
  simpa only [hbit] using hk

end CoreSteps

/-! ### Merged Field-Call Stepping Lemmas (`P256ADX` + `P256AddSub`) -/

private theorem elim_any_mem_mem {out pa pb : BitVec 64} {a b : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (feAny out ⋆ feMem pa a ⋆ feMem pb b ⋆ R) m) :
    ∃ out0 as bs, out0.length = 4 ∧ as.length = 4 ∧ bs.length = 4 ∧
      limbsVal as = a ∧ a < p256 ∧ limbsVal bs = b ∧ b < p256 ∧
      (array64 out out0 ⋆ array64 pa as ⋆ array64 pb bs ⋆ R) m := by
  obtain ⟨out0, hout0, h1⟩ := feAny_elim (sep_ac hm : (feAny out ⋆ (feMem pa a ⋆ feMem pb b ⋆ R)) m)
  obtain ⟨as, has, hva, hlta, h2⟩ :=
    feMem_elim (sep_ac h1 : (feMem pa a ⋆ (array64 out out0 ⋆ feMem pb b ⋆ R)) m)
  obtain ⟨bs, hbs, hvb, hltb, h3⟩ :=
    feMem_elim (sep_ac h2 : (feMem pb b ⋆ (array64 out out0 ⋆ array64 pa as ⋆ R)) m)
  exact ⟨out0, as, bs, hout0, has, hbs, hva, hlta, hvb, hltb, sep_ac h3⟩
private theorem elim_mem_mem {pa pb : BitVec 64} {a b : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (feMem pa a ⋆ feMem pb b ⋆ R) m) :
    ∃ as bs, as.length = 4 ∧ bs.length = 4 ∧ limbsVal as = a ∧ a < p256 ∧
      limbsVal bs = b ∧ b < p256 ∧ (array64 pa as ⋆ array64 pb bs ⋆ R) m := by
  obtain ⟨as, has, hva, hlta, h1⟩ := feMem_elim (sep_ac hm : (feMem pa a ⋆ (feMem pb b ⋆ R)) m)
  obtain ⟨bs, hbs, hvb, hltb, h2⟩ :=
    feMem_elim (sep_ac h1 : (feMem pb b ⋆ (array64 pa as ⋆ R)) m)
  exact ⟨as, bs, has, hbs, hva, hlta, hvb, hltb, sep_ac h2⟩
private theorem elim_any_mem {out pa : BitVec 64} {a : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (feAny out ⋆ feMem pa a ⋆ R) m) :
    ∃ out0 as, out0.length = 4 ∧ as.length = 4 ∧ limbsVal as = a ∧ a < p256 ∧
      (array64 out out0 ⋆ array64 pa as ⋆ R) m := by
  obtain ⟨out0, hout0, h1⟩ := feAny_elim (sep_ac hm : (feAny out ⋆ (feMem pa a ⋆ R)) m)
  obtain ⟨as, has, hva, hlta, h2⟩ :=
    feMem_elim (sep_ac h1 : (feMem pa a ⋆ (array64 out out0 ⋆ R)) m)
  exact ⟨out0, as, hout0, has, hva, hlta, sep_ac h2⟩
private theorem intro_mem3 {p1 p2 p3 : BitVec 64} {x1 x2 x3 : List (BitVec 64)}
    {v1 v2 v3 : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hl1 : x1.length = 4) (hv1 : limbsVal x1 = v1) (hlt1 : v1 < p256)
    (hl2 : x2.length = 4) (hv2 : limbsVal x2 = v2) (hlt2 : v2 < p256)
    (hl3 : x3.length = 4) (hv3 : limbsVal x3 = v3) (hlt3 : v3 < p256)
    (hm : (array64 p1 x1 ⋆ array64 p2 x2 ⋆ array64 p3 x3 ⋆ R) m) :
    (feMem p1 v1 ⋆ feMem p2 v2 ⋆ feMem p3 v3 ⋆ R) m := by
  have h1 : (feMem p1 v1 ⋆ (array64 p2 x2 ⋆ array64 p3 x3 ⋆ R)) m :=
    feMem_intro hl1 hv1 hlt1 (sep_ac hm)
  have h2 : (feMem p2 v2 ⋆ (feMem p1 v1 ⋆ array64 p3 x3 ⋆ R)) m :=
    feMem_intro hl2 hv2 hlt2 (sep_ac h1)
  have h3 : (feMem p3 v3 ⋆ (feMem p1 v1 ⋆ feMem p2 v2 ⋆ R)) m :=
    feMem_intro hl3 hv3 hlt3 (sep_ac h2)
  exact sep_ac h3
private theorem intro_mem2 {p1 p2 : BitVec 64} {x1 x2 : List (BitVec 64)}
    {v1 v2 : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hl1 : x1.length = 4) (hv1 : limbsVal x1 = v1) (hlt1 : v1 < p256)
    (hl2 : x2.length = 4) (hv2 : limbsVal x2 = v2) (hlt2 : v2 < p256)
    (hm : (array64 p1 x1 ⋆ array64 p2 x2 ⋆ R) m) : (feMem p1 v1 ⋆ feMem p2 v2 ⋆ R) m := by
  have h1 : (feMem p1 v1 ⋆ (array64 p2 x2 ⋆ R)) m := feMem_intro hl1 hv1 hlt1 (sep_ac hm)
  exact sep_ac (feMem_intro hl2 hv2 hlt2 (sep_ac h1) : (feMem p2 v2 ⋆ (feMem p1 v1 ⋆ R)) m)

section WpSteps
variable {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}

private theorem wp_void_call {as : List Ty} {f : Sym} {args : Tup (Arg Val) as}
    {P : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hc : Γ f as [] (vals args) m (fun _ m' => P m') (fun _ _ _ _ => False))
    (hk : ∀ m', P m' → wp Γ Q X k m') : wp Γ Q X (.call (bs := []) f args fun _ => k) m :=
  ⟨fun _ m' => P m', fun _ _ _ _ => False, hc,
    fun _ m' hP => hk m' hP, fun _ _ _ _ hx => nomatch hx⟩

private theorem callMulDisj
    (hMul : ∀ args m Q X, p256MulSpec args m Q X → Γ "p256_mul" [i64, i64, i64] [] args m Q X)
    {out pa pb : BitVec 64} {a b : Nat} {R : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hm : (feAny out ⋆ feMem pa a ⋆ feMem pb b ⋆ R) m)
    (hk : ∀ m', (feMem out (montMul a b) ⋆ feMem pa a ⋆ feMem pb b ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (callVoid3K "p256_mul" out pa pb k) m := by
  obtain ⟨out0, as, bs, hout0, has, hbs, hva, hlta, hvb, hltb, hmem⟩ := elim_any_mem_mem hm
  exact wp_void_call (hMul _ m _ _ (Or.inl ⟨as, bs, out0, R, has, hbs, hout0,
    by dsimp only; rw [hvb]; exact hltb, hmem, fun rs m' hrs hrel hm' =>
      intro_mem3 hrs (by rw [(hrel.2 (by rw [hva]; exact hlta)).2.1, hva, hvb]; rfl)
        (montMul_lt a b) has hva hlta hbs hvb hltb hm'⟩)) hk

private theorem callMulAliasA
    (hMul : ∀ args m Q X, p256MulSpec args m Q X → Γ "p256_mul" [i64, i64, i64] [] args m Q X)
    {pa pb : BitVec 64} {a b : Nat} {R : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hm : (feMem pa a ⋆ feMem pb b ⋆ R) m)
    (hk : ∀ m', (feMem pa (montMul a b) ⋆ feMem pb b ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (callVoid3K "p256_mul" pa pa pb k) m := by
  obtain ⟨as, bs, has, hbs, hva, hlta, hvb, hltb, hmem⟩ := elim_mem_mem hm
  exact wp_void_call (hMul _ m _ _ (Or.inr <| Or.inl ⟨rfl, as, bs, R, has, hbs,
    by dsimp only; rw [hvb]; exact hltb, hmem, fun rs m' hrs hrel hm' =>
      intro_mem2 hrs (by rw [(hrel.2 (by rw [hva]; exact hlta)).2.1, hva, hvb]; rfl)
        (montMul_lt a b) hbs hvb hltb hm'⟩)) hk

private theorem callMulAliasB
    (hMul : ∀ args m Q X, p256MulSpec args m Q X → Γ "p256_mul" [i64, i64, i64] [] args m Q X)
    {pa pb : BitVec 64} {a b : Nat} {R : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hm : (feMem pa a ⋆ feMem pb b ⋆ R) m)
    (hk : ∀ m', (feMem pa a ⋆ feMem pb (montMul a b) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (callVoid3K "p256_mul" pb pa pb k) m := by
  obtain ⟨as, bs, has, hbs, hva, hlta, hvb, hltb, hmem⟩ := elim_mem_mem hm
  exact wp_void_call (hMul _ m _ _ (Or.inr <| Or.inr <| Or.inl ⟨rfl, as, bs, R, has, hbs,
    by dsimp only; rw [hvb]; exact hltb, hmem, fun rs m' hrs hrel hm' =>
      intro_mem2 has hva hlta hrs (by rw [(hrel.2 (by rw [hva]; exact hlta)).2.1, hva, hvb]; rfl)
        (montMul_lt a b) hm'⟩)) hk

private theorem callSqrDisj
    (hSqr : ∀ args m Q X, p256SqrSpec args m Q X → Γ "p256_sqr" [i64, i64] [] args m Q X)
    {out pa : BitVec 64} {a : Nat} {R : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hm : (feAny out ⋆ feMem pa a ⋆ R) m)
    (hk : ∀ m', (feMem out (montSqr a) ⋆ feMem pa a ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (callVoid2K "p256_sqr" out pa k) m := by
  obtain ⟨out0, as, hout0, has, hva, hlta, hmem⟩ := elim_any_mem hm
  exact wp_void_call (hSqr _ m _ _ (Or.inl ⟨as, out0, R, has, hout0,
    Nat.lt_trans (hva.symm ▸ hlta) P256ADX.p256_lt_sqr_bound, hmem, fun rs m' hrs hrel hm' =>
      intro_mem2 hrs (by rw [hrel.2.2.1, hva]; rfl) (montSqr_lt a) has hva hlta hm'⟩)) hk

private theorem callSqrAlias
    (hSqr : ∀ args m Q X, p256SqrSpec args m Q X → Γ "p256_sqr" [i64, i64] [] args m Q X)
    {pa : BitVec 64} {a : Nat} {R : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hm : (feMem pa a ⋆ R) m)
    (hk : ∀ m', (feMem pa (montSqr a) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (callVoid2K "p256_sqr" pa pa k) m := by
  obtain ⟨as, has, hva, hlta, hmem⟩ := feMem_elim hm
  exact wp_void_call (hSqr _ m _ _ (Or.inr ⟨rfl, as, R, has,
    Nat.lt_trans (hva.symm ▸ hlta) P256ADX.p256_lt_sqr_bound, hmem, fun rs m' hrs hrel hm' =>
      feMem_intro hrs (by rw [hrel.2.2.1, hva]; rfl) (montSqr_lt a) hm'⟩)) hk

private theorem callAddDisj
    (hAdd : ∀ args m Q X, p256AddEccSpec args m Q X → Γ "p256_add" [i64, i64, i64] [] args m Q X)
    {out pa pb : BitVec 64} {a b : Nat} {R : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hm : (feAny out ⋆ feMem pa a ⋆ feMem pb b ⋆ R) m)
    (hk : ∀ m', (feMem out (fpAdd a b) ⋆ feMem pa a ⋆ feMem pb b ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (callVoid3K "p256_add" out pa pb k) m := by
  obtain ⟨out0, as, bs, hout0, has, hbs, hva, hlta, hvb, hltb, hmem⟩ := elim_any_mem_mem hm
  exact wp_void_call (hAdd _ m _ _ (Or.inl <| Or.inl ⟨as, bs, out0, R, has, hbs, hout0,
    ⟨hva.symm ▸ hlta, hvb.symm ▸ hltb⟩, hmem, fun rs m' hrs hrel hm' =>
      intro_mem3 hrs (by rw [hrel.2.1, hva, hvb]; rfl) (fpAdd_lt a b)
        has hva hlta hbs hvb hltb hm'⟩)) hk

private theorem callAddAliasA
    (hAdd : ∀ args m Q X, p256AddEccSpec args m Q X → Γ "p256_add" [i64, i64, i64] [] args m Q X)
    {pa pb : BitVec 64} {a b : Nat} {R : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hm : (feMem pa a ⋆ feMem pb b ⋆ R) m)
    (hk : ∀ m', (feMem pa (fpAdd a b) ⋆ feMem pb b ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (callVoid3K "p256_add" pa pa pb k) m := by
  obtain ⟨as, bs, has, hbs, hva, hlta, hvb, hltb, hmem⟩ := elim_mem_mem hm
  exact wp_void_call (hAdd _ m _ _ (Or.inl <| Or.inr <| Or.inl ⟨rfl, as, bs, R, has, hbs,
    ⟨hva.symm ▸ hlta, hvb.symm ▸ hltb⟩, hmem, fun rs m' hrs hrel hm' =>
      intro_mem2 hrs (by rw [hrel.2.1, hva, hvb]; rfl) (fpAdd_lt a b) hbs hvb hltb hm'⟩)) hk

private theorem callAddAliasAB
    (hAdd : ∀ args m Q X, p256AddEccSpec args m Q X → Γ "p256_add" [i64, i64, i64] [] args m Q X)
    {pa : BitVec 64} {a : Nat} {R : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hm : (feMem pa a ⋆ R) m)
    (hk : ∀ m', (feMem pa (fpAdd a a) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (callVoid3K "p256_add" pa pa pa k) m := by
  obtain ⟨as, has, hva, hlta, hmem⟩ := feMem_elim hm
  exact wp_void_call (hAdd _ m _ _ (Or.inl <| Or.inr <| Or.inr <| Or.inr ⟨rfl, rfl, as, R, has,
    ⟨hva.symm ▸ hlta, hva.symm ▸ hlta⟩, hmem, fun rs m' hrs hrel hm' =>
      feMem_intro hrs (by rw [hrel.2.1, hva]; rfl) (fpAdd_lt a a) hm'⟩)) hk

private theorem callAddDisjSame
    (hAdd : ∀ args m Q X, p256AddEccSpec args m Q X → Γ "p256_add" [i64, i64, i64] [] args m Q X)
    {out pa : BitVec 64} {a : Nat} {R : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hm : (feAny out ⋆ feMem pa a ⋆ R) m)
    (hk : ∀ m', (feMem out (fpAdd a a) ⋆ feMem pa a ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (callVoid3K "p256_add" out pa pa k) m := by
  obtain ⟨out0, as, hout0, has, hva, hlta, hmem⟩ := elim_any_mem hm
  exact wp_void_call (hAdd _ m _ _ (Or.inr ⟨rfl, as, out0, R, has, hout0, hva.symm ▸ hlta, hmem,
    fun rs m' hrs hrel hm' => intro_mem2 hrs (by rw [hrel.2.1, hva]; rfl) (fpAdd_lt a a)
      has hva hlta hm'⟩)) hk

private theorem sub_rel_eq_fpSub {a b r : Nat} (ha : a < p256) (hb : b < p256)
    (h : (r : Int) = ((a : Int) - (b : Int)) % (p256 : Int)) : r = fpSub a b :=
  Int.ofNat.inj (h.trans (fpSub_eq_int_mod ha hb).symm)

private theorem callSubDisj
    (hSub : ∀ args m Q X, p256SubSpec args m Q X → Γ "p256_sub" [i64, i64, i64] [] args m Q X)
    {out pa pb : BitVec 64} {a b : Nat} {R : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hm : (feAny out ⋆ feMem pa a ⋆ feMem pb b ⋆ R) m)
    (hk : ∀ m', (feMem out (fpSub a b) ⋆ feMem pa a ⋆ feMem pb b ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (callVoid3K "p256_sub" out pa pb k) m := by
  obtain ⟨out0, as, bs, hout0, has, hbs, hva, hlta, hvb, hltb, hmem⟩ := elim_any_mem_mem hm
  exact wp_void_call (hSub _ m _ _ (Or.inl ⟨as, bs, out0, R, has, hbs, hout0,
    ⟨hva.symm ▸ hlta, hvb.symm ▸ hltb⟩, hmem, fun rs m' hrs hrel hm' =>
      intro_mem3 hrs (sub_rel_eq_fpSub hlta hltb (by rw [← hva, ← hvb]; exact hrel.2.1))
        (fpSub_lt a b) has hva hlta hbs hvb hltb hm'⟩)) hk

private theorem callSubAliasA
    (hSub : ∀ args m Q X, p256SubSpec args m Q X → Γ "p256_sub" [i64, i64, i64] [] args m Q X)
    {pa pb : BitVec 64} {a b : Nat} {R : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hm : (feMem pa a ⋆ feMem pb b ⋆ R) m)
    (hk : ∀ m', (feMem pa (fpSub a b) ⋆ feMem pb b ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (callVoid3K "p256_sub" pa pa pb k) m := by
  obtain ⟨as, bs, has, hbs, hva, hlta, hvb, hltb, hmem⟩ := elim_mem_mem hm
  exact wp_void_call (hSub _ m _ _ (Or.inr <| Or.inl ⟨rfl, as, bs, R, has, hbs,
    ⟨hva.symm ▸ hlta, hvb.symm ▸ hltb⟩, hmem, fun rs m' hrs hrel hm' =>
      intro_mem2 hrs (sub_rel_eq_fpSub hlta hltb (by rw [← hva, ← hvb]; exact hrel.2.1))
        (fpSub_lt a b) hbs hvb hltb hm'⟩)) hk

private theorem callOppDisj
    (hOpp : ∀ args m Q X, p256OppSpec args m Q X → Γ "p256_opp" [i64, i64] [] args m Q X)
    {out pa : BitVec 64} {a : Nat} {R : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hm : (feAny out ⋆ feMem pa a ⋆ R) m)
    (hk : ∀ m', (feMem out (fpOpp a) ⋆ feMem pa a ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (callVoid2K "p256_opp" out pa k) m := by
  obtain ⟨out0, as, hout0, has, hva, hlta, hmem⟩ := elim_any_mem hm
  exact wp_void_call (hOpp _ m _ _ (Or.inl ⟨as, out0, R, has, hout0,
    by dsimp only; rw [hva]; exact hlta, hmem, fun rs m' hrs hrel hm' =>
      intro_mem2 hrs (by rw [hrel.2.1, hva]; exact (fpOpp_eq_of_lt hlta).symm)
        (fpOpp_lt a) has hva hlta hm'⟩)) hk

private theorem callOppAlias
    (hOpp : ∀ args m Q X, p256OppSpec args m Q X → Γ "p256_opp" [i64, i64] [] args m Q X)
    {pa : BitVec 64} {a : Nat} {R : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hm : (feMem pa a ⋆ R) m)
    (hk : ∀ m', (feMem pa (fpOpp a) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (callVoid2K "p256_opp" pa pa k) m := by
  obtain ⟨as, has, hva, hlta, hmem⟩ := feMem_elim hm
  exact wp_void_call (hOpp _ m _ _ (Or.inr ⟨rfl, as, R, has,
    by dsimp only; rw [hva]; exact hlta, hmem, fun rs m' hrs hrel hm' =>
      feMem_intro hrs (by rw [hrel.2.1, hva]; exact (fpOpp_eq_of_lt hlta).symm)
        (fpOpp_lt a) hm'⟩)) hk

private theorem callSelectDisj
    (hSel : ∀ args m Q X, p256SelectznzSpec args m Q X →
      Γ "p256_selectznz" [i64, i64, i64, i64] [] args m Q X)
    {out cond pa pb : BitVec 64} {a b : Nat} {R : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hm : (feAny out ⋆ feMem pa a ⋆ feMem pb b ⋆ R) m)
    (hk : ∀ m', (feMem out (if cond = 0#64 then a else b) ⋆ feMem pa a ⋆ feMem pb b ⋆ R) m' →
      wp Γ Q X k m') :
    wp Γ Q X (callVoid4K "p256_selectznz" out cond pa pb k) m := by
  obtain ⟨out0, as, bs, hout0, has, hbs, hva, hlta, hvb, hltb, hmem⟩ := elim_any_mem_mem hm
  exact wp_void_call (hSel _ m _ _ (Or.inl ⟨as, bs, out0, R, has, hbs, hout0, hmem,
    fun rs m' hrs hrel hm' => intro_mem3 hrs
      (by rw [hrel.1]; dsimp only [Arg.val]; by_cases hc : cond = 0#64 <;> simp [hc, hva, hvb])
      (by split <;> assumption) has hva hlta hbs hvb hltb hm'⟩)) hk

private theorem callSelectAliasA
    (hSel : ∀ args m Q X, p256SelectznzSpec args m Q X →
      Γ "p256_selectznz" [i64, i64, i64, i64] [] args m Q X)
    {cond pa pb : BitVec 64} {a b : Nat} {R : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hm : (feMem pa a ⋆ feMem pb b ⋆ R) m)
    (hk : ∀ m', (feMem pa (if cond = 0#64 then a else b) ⋆ feMem pb b ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (callVoid4K "p256_selectznz" pa cond pa pb k) m := by
  obtain ⟨as, bs, has, hbs, hva, hlta, hvb, hltb, hmem⟩ := elim_mem_mem hm
  exact wp_void_call (hSel _ m _ _ (Or.inr <| Or.inl ⟨rfl, as, bs, R, has, hbs, hmem,
    fun rs m' hrs hrel hm' => intro_mem2 hrs
      (by rw [hrel.1]; dsimp only [Arg.val]; by_cases hc : cond = 0#64 <;> simp [hc, hva, hvb])
      (by split <;> assumption) hbs hvb hltb hm'⟩)) hk

private theorem callSelectAliasB
    (hSel : ∀ args m Q X, p256SelectznzSpec args m Q X →
      Γ "p256_selectznz" [i64, i64, i64, i64] [] args m Q X)
    {cond pa pb : BitVec 64} {a b : Nat} {R : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hm : (feMem pa a ⋆ feMem pb b ⋆ R) m)
    (hk : ∀ m', (feMem pa a ⋆ feMem pb (if cond = 0#64 then a else b) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (callVoid4K "p256_selectznz" pb cond pa pb k) m := by
  obtain ⟨as, bs, has, hbs, hva, hlta, hvb, hltb, hmem⟩ := elim_mem_mem hm
  exact wp_void_call (hSel _ m _ _ (Or.inr <| Or.inr <| Or.inl ⟨rfl, as, bs, R, has, hbs, hmem,
    fun rs m' hrs hrel hm' => intro_mem2 has hva hlta hrs
      (by rw [hrel.1]; dsimp only [Arg.val]; by_cases hc : cond = 0#64 <;> simp [hc, hva, hvb])
      (by split <;> assumption) hm'⟩)) hk

private theorem pointSelectK_disj
    (hSel : ∀ args m Q X, p256SelectznzSpec args m Q X →
      Γ "p256_selectznz" [i64, i64, i64, i64] [] args m Q X)
    {out cond pa pb : BitVec 64} {P1 P2 : JacPt} {R : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hm : (jacAny out ⋆ jacMem pa P1 ⋆ jacMem pb P2 ⋆ R) m)
    (hk : ∀ m', (jacMem out (if cond = 0#64 then P1 else P2) ⋆ jacMem pa P1 ⋆ jacMem pb P2 ⋆ R) m' →
      wp Γ Q X k m') : wp Γ Q X (pointSelectK out cond pa pb k) m := by
  unfold pointSelectK
  refine callSelectDisj hSel (by framecalc) fun _ hm1 => ?_
  refine wp_offsetK_step out 32#64 _ <| wp_offsetK_step pa 32#64 _ <| wp_offsetK_step pb 32#64 _ ?_
  refine callSelectDisj hSel (by framecalc) fun _ hm2 => ?_
  refine wp_offsetK_step out 64#64 _ <| wp_offsetK_step pa 64#64 _ <| wp_offsetK_step pb 64#64 _ ?_
  refine callSelectDisj hSel (by framecalc) fun m3 hm3 => hk m3 (by
    by_cases hc : cond = 0#64 <;> (simp only [hc, ↓reduceIte] at hm3 ⊢; framecalc))

private theorem pointSelectK_aliasA
    (hSel : ∀ args m Q X, p256SelectznzSpec args m Q X →
      Γ "p256_selectznz" [i64, i64, i64, i64] [] args m Q X)
    {cond pa pb : BitVec 64} {P1 P2 : JacPt} {R : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hm : (jacMem pa P1 ⋆ jacMem pb P2 ⋆ R) m)
    (hk : ∀ m', (jacMem pa (if cond = 0#64 then P1 else P2) ⋆ jacMem pb P2 ⋆ R) m' →
      wp Γ Q X k m') : wp Γ Q X (pointSelectK pa cond pa pb k) m := by
  unfold pointSelectK
  refine callSelectAliasA hSel (by framecalc) fun _ hm1 => ?_
  refine wp_offsetK_step pa 32#64 _ <| wp_offsetK_step pa 32#64 _ <| wp_offsetK_step pb 32#64 _ ?_
  refine callSelectAliasA hSel (by framecalc) fun _ hm2 => ?_
  refine wp_offsetK_step pa 64#64 _ <| wp_offsetK_step pa 64#64 _ <| wp_offsetK_step pb 64#64 _ ?_
  refine callSelectAliasA hSel (by framecalc) fun m3 hm3 => hk m3 (by
    by_cases hc : cond = 0#64 <;> (simp only [hc, ↓reduceIte] at hm3 ⊢; framecalc))

private theorem pointSelectK_aliasB
    (hSel : ∀ args m Q X, p256SelectznzSpec args m Q X →
      Γ "p256_selectznz" [i64, i64, i64, i64] [] args m Q X)
    {cond pa pb : BitVec 64} {P1 P2 : JacPt} {R : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hm : (jacMem pa P1 ⋆ jacMem pb P2 ⋆ R) m)
    (hk : ∀ m', (jacMem pa P1 ⋆ jacMem pb (if cond = 0#64 then P1 else P2) ⋆ R) m' →
      wp Γ Q X k m') : wp Γ Q X (pointSelectK pb cond pa pb k) m := by
  unfold pointSelectK
  refine callSelectAliasB hSel (by framecalc) fun _ hm1 => ?_
  refine wp_offsetK_step pb 32#64 _ <| wp_offsetK_step pa 32#64 _ <| wp_offsetK_step pb 32#64 _ ?_
  refine callSelectAliasB hSel (by framecalc) fun _ hm2 => ?_
  refine wp_offsetK_step pb 64#64 _ <| wp_offsetK_step pa 64#64 _ <| wp_offsetK_step pb 64#64 _ ?_
  refine callSelectAliasB hSel (by framecalc) fun m3 hm3 => hk m3 (by
    by_cases hc : cond = 0#64 <;> (simp only [hc, ↓reduceIte] at hm3 ⊢; framecalc))

end WpSteps

/-! ## 5. Functional WP Soundness Proofs for All 7 ECC Functions -/

/-- Extended 5-layout correctness for merged `p256_add`. -/
theorem p256_add_ecc_correct (Γ : Env) :
    ∀ args m Q X, p256AddEccSpec args m Q X → Func.spec Γ p256Add args m Q X := by
  rintro ⟨out, pa, pb, ⟨⟩⟩ m Q X (hStd | hSame)
  · exact p256_add_correct Γ (out, pa, pb, ()) m Q X hStd
  · rcases hSame with ⟨rfl, as, out0, R, has, hout0, hlta, hm, hk⟩
    obtain ⟨a0, a1, a2, a3, rfl⟩ := list4_bv_eq has
    dsimp only [Func.spec, p256Add]
    refine load4K_spec a0 a1 a2 a3 (R := array64 out out0 ⋆ R) (sep_ac hm) ?_
    refine load4K_spec a0 a1 a2 a3 (R := array64 out out0 ⋆ R) (sep_ac hm) ?_
    have hltaArg : limbsArg [.var a0, .var a1, .var a2, .var a3] < P256AddSubMath.p256 := hlta
    refine p256AddCoreK_spec (.var a0) (.var a1) (.var a2) (.var a3)
      (.var a0) (.var a1) (.var a2) (.var a3) hltaArg hltaArg _ fun z0 z1 z2 z3 h1 h2 h3 => ?_
    refine store4K_spec hout0 (R := array64 pa [a0, a1, a2, a3] ⋆ R) (sep_ac hm) fun m' hm' => ?_
    exact hk [z0, z1, z2, z3] m' rfl ⟨h1, h2, h3⟩ (sep_ac hm')

private theorem bv_sub1_toNat {x : BitVec 64} (h : 1 ≤ x.toNat) :
    (x - 1#64).toNat = x.toNat - 1 := by
  have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega))]; omega

private theorem bv_sub1_pos {x : BitVec 64} (h : 1 ≤ x.toNat) (hnz : x - 1#64 ≠ 0#64) :
    1 ≤ (x - 1#64).toNat ∧ 2 ≤ x.toNat := by
  have hs := bv_sub1_toNat h
  have h0 : (x - 1#64).toNat ≠ 0 := fun hz => hnz (BitVec.eq_of_toNat_eq hz)
  omega

private theorem bv_sub1_eq_one {x : BitVec 64} (h : 1 ≤ x.toNat) (hz : x - 1#64 = 0#64) :
    x.toNat = 1 := by
  have hs := bv_sub1_toNat h
  have h0 : (x - 1#64).toNat = 0 := by rw [hz]; rfl
  omega

/-- WP functional correctness for `p256_fe_sqr_n(px, n)`: exact `montSqrN a n.toNat`. -/
theorem p256FeSqrN_correct (Γ : Env)
    (hSqr : ∀ args m Q X, p256SqrSpec args m Q X → Γ "p256_sqr" [i64, i64] [] args m Q X) :
    ∀ args m Q X, p256FeSqrNSpec args m Q X → Func.spec Γ p256FeSqrN args m Q X := by
  rintro ⟨px, n, ⟨⟩⟩ m Q X ⟨a, R, hn, hm, hk⟩
  dsimp only [Func.spec, p256FeSqrN]
  refine wp_loop_break_group
    (BrkPost := fun _ m' => (feMem px (montSqrN a n.toNat) ⋆ R) m')
    (Inv := fun k (cnt, ()) m' => k = cnt.toNat ∧ 1 ≤ cnt.toNat ∧
      ∃ cur : Nat, (feMem px cur ⋆ R) m' ∧ montSqrN cur cnt.toNat = montSqrN a n.toNat) ?_ ?_ ?_
  · intro _ _ m' hbrk; exact hk m' hbrk
  · rintro B L _ ⟨cnt, ⟨⟩⟩ m' hB hL ⟨rfl, hcnt, cur, hmCur, hEq⟩
    dsimp only [Blocks.get]
    refine callSqrAlias hSqr hmCur fun m1 hm1 => ?_
    t_wp_unfold
    have hcnt1 := bv_sub1_toNat hcnt
    have hstep : montSqrN (montSqr cur) (cnt.toNat - 1) = montSqrN a n.toNat := by
      have h1 : cnt.toNat = (cnt.toNat - 1) + 1 := by omega
      rw [← hEq]; conv => rhs; rw [h1]
      rfl
    refine ⟨fun hne => ?_, fun hze => ?_⟩
    · have ⟨hpos, _⟩ := bv_sub1_pos hcnt (by simpa using hne)
      exact hL (cnt - 1#64).toNat (cnt - 1#64, ()) m1 (by omega)
        ⟨rfl, hpos, montSqr cur, hm1, by rwa [hcnt1]⟩
    · have h1 := bv_sub1_eq_one hcnt (by simpa using hze)
      have hfin : montSqr cur = montSqrN a n.toNat := by
        rw [← hstep, h1, Nat.sub_self]; simp [montSqrN, Nat.mod_eq_of_lt (montSqr_lt cur)]
      rw [hfin] at hm1; exact hB () m1 hm1
  · intro _ L _ hL; exact hL n.toNat (n, ()) m ⟨rfl, hn, a, hm, rfl⟩

private theorem callFeSqrN {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hSqrN : ∀ args m Q X, p256FeSqrNSpec args m Q X →
      Γ "p256_fe_sqr_n" [i64, i64] [] args m Q X)
    {px n : BitVec 64} {a : Nat} {R : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hn : 1 ≤ n.toNat) (hm : (feMem px a ⋆ R) m)
    (hk : ∀ m', (feMem px (montSqrN a n.toNat) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (callVoid2ImmK "p256_fe_sqr_n" px n k) m :=
  wp_void_call (hSqrN _ m _ _ ⟨a, R, hn, hm, fun _ h => h⟩) hk

local macro "step_hm " e:term : tactic => `(tactic| refine $e (by framecalc) fun _ hm => ?_)
local macro "step_sqrn " e:term : tactic =>
  `(tactic| refine $e (by decide) (by framecalc) fun _ hm => ?_)

/-- Shared 255-squaring + 13-mul addition chain core for `p256_fe_inv` up to final multiply. -/
private theorem p256FeInv_gen {Γ : Env} {m : Mem 64} {Q : Post []} {X : XPost}
    {out pa ws : BitVec 64} {a : Nat} {R : Mem 64 → Prop}
    (hMul : ∀ args m Q X, p256MulSpec args m Q X → Γ "p256_mul" [i64, i64, i64] [] args m Q X)
    (hSqr : ∀ args m Q X, p256SqrSpec args m Q X → Γ "p256_sqr" [i64, i64] [] args m Q X)
    (hSqrN : ∀ args m Q X, p256FeSqrNSpec args m Q X →
      Γ "p256_fe_sqr_n" [i64, i64] [] args m Q X)
    (hm : (feMem pa a ⋆ wsMem 6 ws ⋆ R) m)
    (hk : ∀ m',
      let e2 := montMul (montSqr a) a; let e4 := montMul (montSqrN e2 2) e2
      let e8 := montMul (montSqrN e4 4) e4; let e16 := montMul (montSqrN e8 8) e8
      let e32 := montMul (montSqrN e16 16) e16; let r1 := montMul (montSqrN e32 32) a
      let r2 := montSqrN r1 96; let r3 := montMul (montSqrN r2 32) e32
      let r4 := montMul (montSqrN r3 32) e32; let r5 := montMul (montSqrN r4 16) e16
      let r6 := montMul (montSqrN r5 8) e8; let r7 := montMul (montSqrN r6 4) e4
      let r8 := montMul (montSqrN r7 2) e2; let r9 := montSqrN r8 2
      (feMem (ws + 160#64) r9 ⋆ feMem pa a ⋆ feMem ws e2 ⋆ feMem (ws + 32#64) e4 ⋆
        feMem (ws + 64#64) e8 ⋆ feMem (ws + 96#64) e16 ⋆ feMem (ws + 128#64) e32 ⋆ R) m' →
      wp Γ Q X (callVoid3K "p256_mul" out (ws + 160#64) pa (.ret ())) m') :
    Func.spec Γ p256FeInv (out, pa, ws, ()) m Q X := by
  dsimp only [Func.spec, Func.wp, p256FeInv]
  refine wp_offsetK_step ws 0#64 _ <| wp_offsetK_step ws 32#64 _ <| wp_offsetK_step ws 64#64 _ <|
    wp_offsetK_step ws 96#64 _ <| wp_offsetK_step ws 128#64 _ <| wp_offsetK_step ws 160#64 _ ?_
  rw [BitVec.add_zero]
  step_hm callSqrDisj hSqr; step_hm callMulDisj hMul
  step_hm copy4K_step; step_sqrn callFeSqrN hSqrN; step_hm callMulDisj hMul
  step_hm copy4K_step; step_sqrn callFeSqrN hSqrN; step_hm callMulDisj hMul
  step_hm copy4K_step; step_sqrn callFeSqrN hSqrN; step_hm callMulDisj hMul
  step_hm copy4K_step; step_sqrn callFeSqrN hSqrN; step_hm callMulDisj hMul
  step_hm copy4K_step; step_sqrn callFeSqrN hSqrN; step_hm callMulAliasA hMul
  step_sqrn callFeSqrN hSqrN
  step_sqrn callFeSqrN hSqrN; step_hm callMulAliasA hMul
  step_sqrn callFeSqrN hSqrN; step_hm callMulAliasA hMul
  step_sqrn callFeSqrN hSqrN; step_hm callMulAliasA hMul
  step_sqrn callFeSqrN hSqrN; step_hm callMulAliasA hMul
  step_sqrn callFeSqrN hSqrN; step_hm callMulAliasA hMul
  step_sqrn callFeSqrN hSqrN; step_hm callMulAliasA hMul
  step_sqrn callFeSqrN hSqrN
  exact hk _ (by framecalc)

/-- WP functional correctness for `p256_fe_inv(out, pa, ws)` (both disjoint and `out = pa`). -/
theorem p256FeInv_correct (Γ : Env)
    (hMul : ∀ args m Q X, p256MulSpec args m Q X → Γ "p256_mul" [i64, i64, i64] [] args m Q X)
    (hSqr : ∀ args m Q X, p256SqrSpec args m Q X → Γ "p256_sqr" [i64, i64] [] args m Q X)
    (hSqrN : ∀ args m Q X, p256FeSqrNSpec args m Q X →
      Γ "p256_fe_sqr_n" [i64, i64] [] args m Q X) :
    ∀ args m Q X, p256FeInvSpec args m Q X → Func.spec Γ p256FeInv args m Q X := by
  rintro ⟨out, pa, ws, ⟨⟩⟩ m Q X (⟨a, R, hm, hk⟩ | ⟨rfl, a, R, hm, hk⟩)
  · refine p256FeInv_gen hMul hSqr hSqrN (R := feAny out ⋆ R) (by framecalc) fun _ hm => ?_
    refine callMulDisj hMul (by framecalc) fun m' hm' => ?_
    exact hk m' (by unfold montInvChain; framecalc)
  · refine p256FeInv_gen hMul hSqr hSqrN hm fun _ hm => ?_
    refine callMulAliasB hMul (by framecalc) fun m' hm' => ?_
    exact hk m' (by unfold montInvChain; framecalc)

private theorem jacMem_canonical {p : BitVec 64} {P : JacPt} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (jacMem p P ⋆ R) m) : P.canonical := by
  have h1 : (feMem p P.X ⋆ (feMem (p + 32#64) P.Y ⋆ (feMem (p + 64#64) P.Z ⋆ R))) m := by
    framecalc
  have h2 : (feMem (p + 32#64) P.Y ⋆ (feMem p P.X ⋆ (feMem (p + 64#64) P.Z ⋆ R))) m := by
    framecalc using h
  have h3 : (feMem (p + 64#64) P.Z ⋆ (feMem p P.X ⋆ (feMem (p + 32#64) P.Y ⋆ R))) m := by
    framecalc using h
  obtain ⟨_, _, _, hX, _⟩ := feMem_elim h1
  obtain ⟨_, _, _, hY, _⟩ := feMem_elim h2
  obtain ⟨_, _, _, hZ, _⟩ := feMem_elim h3
  exact ⟨hX, hY, hZ⟩

private theorem affMem_lt {p : BitVec 64} {x y : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (affMem p x y ⋆ R) m) : x < p256 ∧ y < p256 := by
  obtain ⟨_, _, _, hx, h2⟩ := feMem_elim (by framecalc : (feMem p x ⋆ (feMem (p + 32#64) y ⋆ R)) m)
  obtain ⟨_, _, _, hy, _⟩ := feMem_elim (sep_ac h2 : (feMem (p + 32#64) y ⋆ (array64 p _ ⋆ R)) m)
  exact ⟨hx, hy⟩

/-- WP functional correctness for `p256_point_neg(out, pp)` (disjoint and `out = pp`). -/
theorem p256PointNeg_correct (Γ : Env)
    (hOpp : ∀ args m Q X, p256OppSpec args m Q X → Γ "p256_opp" [i64, i64] [] args m Q X) :
    ∀ args m Q X, p256PointNegSpec args m Q X → Func.spec Γ p256PointNeg args m Q X := by
  rintro ⟨out, pp, ⟨⟩⟩ m Q X (⟨P, R, hm, hk⟩ | ⟨rfl, P, R, hm, hk⟩)
  · have hP : P.canonical := jacMem_canonical (by framecalc : (jacMem pp P ⋆ (jacAny out ⋆ R)) m)
    dsimp only [Func.spec, Func.wp, p256PointNeg]
    step_hm copy4K_step
    refine wp_offsetK_step out 32#64 _ <| wp_offsetK_step pp 32#64 _ ?_
    step_hm callOppDisj hOpp
    refine wp_offsetK_step out 64#64 _ <| wp_offsetK_step pp 64#64 _ ?_
    refine copy4K_step (by framecalc) fun m' hm' => hk m' (by
      simp only [jacNeg, Nat.mod_eq_of_lt hP.1, Nat.mod_eq_of_lt hP.2.2]; framecalc)
  · have hP : P.canonical := jacMem_canonical hm
    dsimp only [Func.spec, Func.wp, p256PointNeg]
    step_hm copy4K_alias_step
    refine wp_offsetK_step out 32#64 _ <| wp_offsetK_step out 32#64 _ ?_
    step_hm callOppAlias hOpp
    refine wp_offsetK_step out 64#64 _ <| wp_offsetK_step out 64#64 _ ?_
    refine copy4K_alias_step (by framecalc) fun m' hm' => hk m' (by
      simp only [jacNeg, Nat.mod_eq_of_lt hP.1, Nat.mod_eq_of_lt hP.2.2]; framecalc)

/-- Shared 24-step core for `p256_point_double(out, pp, ws)` up to the final 3 `copy4K` stores. -/
private theorem p256PointDouble_gen {Γ : Env} {m : Mem 64} {Q : Post []} {X : XPost}
    {out pp ws : BitVec 64} {P : JacPt} {R : Mem 64 → Prop}
    (hMul : ∀ args m Q X, p256MulSpec args m Q X → Γ "p256_mul" [i64, i64, i64] [] args m Q X)
    (hSqr : ∀ args m Q X, p256SqrSpec args m Q X → Γ "p256_sqr" [i64, i64] [] args m Q X)
    (hAdd : ∀ args m Q X, p256AddEccSpec args m Q X → Γ "p256_add" [i64, i64, i64] [] args m Q X)
    (hSub : ∀ args m Q X, p256SubSpec args m Q X → Γ "p256_sub" [i64, i64, i64] [] args m Q X)
    (hm : (jacMem pp P ⋆ wsMem 6 ws ⋆ R) m)
    (hk : ∀ m',
      (feMem (ws + 64#64) (jacDoubleMont P).X ⋆ feMem (ws + 128#64) (jacDoubleMont P).Y ⋆
       feMem (ws + 160#64) (jacDoubleMont P).Z ⋆ feAny ws ⋆ feAny (ws + 32#64) ⋆
       feAny (ws + 96#64) ⋆ jacMem pp P ⋆ R) m' →
      wp Γ Q X (copy4K out (ws + 64#64) <| offsetK out 32#64 fun outY =>
        copy4K outY (ws + 128#64) <| offsetK out 64#64 fun outZ =>
        copy4K outZ (ws + 160#64) (.ret ())) m') :
    Func.spec Γ p256PointDouble (out, pp, ws, ()) m Q X := by
  dsimp only [Func.spec, Func.wp, p256PointDouble]
  refine wp_offsetK_step pp 0#64 _ <| wp_offsetK_step pp 32#64 _ <| wp_offsetK_step pp 64#64 _ <|
    wp_offsetK_step ws 0#64 _ <| wp_offsetK_step ws 32#64 _ <| wp_offsetK_step ws 64#64 _ <|
    wp_offsetK_step ws 96#64 _ <| wp_offsetK_step ws 128#64 _ <| wp_offsetK_step ws 160#64 _ ?_
  rw [BitVec.add_zero, BitVec.add_zero]
  step_hm callSqrDisj hSqr; step_hm callSqrDisj hSqr; step_hm callMulDisj hMul
  step_hm callSubDisj hSub; step_hm callAddDisj hAdd; step_hm callMulDisj hMul
  step_hm callAddDisjSame hAdd; step_hm callAddAliasA hAdd; step_hm callAddDisjSame hAdd
  step_hm callAddAliasAB hAdd; step_hm callAddDisjSame hAdd; step_hm callSqrDisj hSqr
  step_hm callSubAliasA hSub; step_hm callAddDisj hAdd; step_hm callSqrAlias hSqr
  step_hm callSubAliasA hSub; step_hm callSubAliasA hSub; step_hm callSqrDisj hSqr
  step_hm callAddAliasAB hAdd; step_hm callAddAliasAB hAdd; step_hm callAddAliasAB hAdd
  step_hm callSubAliasA hSub; step_hm callMulAliasB hMul; step_hm callSubAliasA hSub
  exact hk _ (by unfold jacDoubleMont; framecalc)

/-- WP functional correctness for `p256_point_double(out, pp, ws)` (disjoint and `out = pp`). -/
theorem p256PointDouble_correct (Γ : Env)
    (hMul : ∀ args m Q X, p256MulSpec args m Q X → Γ "p256_mul" [i64, i64, i64] [] args m Q X)
    (hSqr : ∀ args m Q X, p256SqrSpec args m Q X → Γ "p256_sqr" [i64, i64] [] args m Q X)
    (hAdd : ∀ args m Q X, p256AddEccSpec args m Q X → Γ "p256_add" [i64, i64, i64] [] args m Q X)
    (hSub : ∀ args m Q X, p256SubSpec args m Q X → Γ "p256_sub" [i64, i64, i64] [] args m Q X) :
    ∀ args m Q X, p256PointDoubleSpec args m Q X → Func.spec Γ p256PointDouble args m Q X := by
  rintro ⟨out, pp, ws, ⟨⟩⟩ m Q X (⟨P, R, hm, hk⟩ | ⟨rfl, P, R, hm, hk⟩)
  · refine p256PointDouble_gen hMul hSqr hAdd hSub (R := jacAny out ⋆ R)
      (by framecalc) fun _ hm => ?_
    step_hm copy4K_step
    refine wp_offsetK_step out 32#64 _ <| copy4K_step (by framecalc) fun _ hm => ?_
    refine wp_offsetK_step out 64#64 _ <| copy4K_step (by framecalc) fun m' hm' => ?_
    exact hk m' (by framecalc)
  · refine p256PointDouble_gen hMul hSqr hAdd hSub hm fun _ hm => ?_
    step_hm copy4K_step
    refine wp_offsetK_step out 32#64 _ <| copy4K_step (by framecalc) fun _ hm => ?_
    refine wp_offsetK_step out 64#64 _ <| copy4K_step (by framecalc) fun m' hm' => ?_
    exact hk m' (by framecalc)

private theorem callPointDoubleDisj {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hDbl : ∀ args m Q X, p256PointDoubleSpec args m Q X →
      Γ "p256_point_double" [i64, i64, i64] [] args m Q X)
    {out pp ws : BitVec 64} {P : JacPt} {R : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hm : (jacAny out ⋆ jacMem pp P ⋆ wsMem 6 ws ⋆ R) m)
    (hk : ∀ m', (jacMem out (jacDoubleMont P) ⋆ jacMem pp P ⋆ wsMem 6 ws ⋆ R) m' →
      wp Γ Q X k m') :
    wp Γ Q X (callVoid3K "p256_point_double" out pp ws k) m :=
  wp_void_call (hDbl _ m _ _ (Or.inl ⟨P, R, hm, fun _ h => h⟩)) hk

private theorem callPointDoubleAlias {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hDbl : ∀ args m Q X, p256PointDoubleSpec args m Q X →
      Γ "p256_point_double" [i64, i64, i64] [] args m Q X)
    {pp ws : BitVec 64} {P : JacPt} {R : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hm : (jacMem pp P ⋆ wsMem 6 ws ⋆ R) m)
    (hk : ∀ m', (jacMem pp (jacDoubleMont P) ⋆ wsMem 6 ws ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (callVoid3K "p256_point_double" pp pp ws k) m :=
  wp_void_call (hDbl _ m _ _ (Or.inr ⟨rfl, P, R, hm, fun _ h => h⟩)) hk

/-- Shared core for `p256_point_add(out, pp, pq, ws)` proving the entire body up to the final
`pointSelectK out z1z (ws + 192#64) pq (.ret ())`. -/
private theorem p256PointAdd_gen {Γ : Env} {m : Mem 64} {Q : Post []} {X : XPost}
    {out pp pq ws : BitVec 64} {P Qp : JacPt} {R : Mem 64 → Prop}
    (hMul : ∀ args m Q X, p256MulSpec args m Q X → Γ "p256_mul" [i64, i64, i64] [] args m Q X)
    (hSqr : ∀ args m Q X, p256SqrSpec args m Q X → Γ "p256_sqr" [i64, i64] [] args m Q X)
    (hSub : ∀ args m Q X, p256SubSpec args m Q X → Γ "p256_sub" [i64, i64, i64] [] args m Q X)
    (hSel : ∀ args m Q X, p256SelectznzSpec args m Q X →
      Γ "p256_selectznz" [i64, i64, i64, i64] [] args m Q X)
    (hDbl : ∀ args m Q X, p256PointDoubleSpec args m Q X →
      Γ "p256_point_double" [i64, i64, i64] [] args m Q X)
    (hm : (jacMem pp P ⋆ jacMem pq Qp ⋆ wsMem 12 ws ⋆ R) m)
    (hk : ∀ m',
      (jacMem (ws + 192#64) (if Qp.Z = 0 then P else
        if (jacAddCoreMont P Qp).2.1 = 0 ∧ (jacAddCoreMont P Qp).2.2 = 0 then jacDoubleMont P
        else (jacAddCoreMont P Qp).1) ⋆ jacMem pp P ⋆ jacMem pq Qp ⋆
        wsMem 6 ws ⋆ jacAny (ws + 288#64) ⋆ R) m' →
      wp Γ Q X (pointSelectK out (if P.Z = 0 then 1#64 else 0#64) (ws + 192#64) pq (.ret ())) m') :
    Func.spec Γ p256PointAdd (out, pp, pq, ws, ()) m Q X := by
  dsimp only [Func.spec, Func.wp, p256PointAdd]
  refine wp_offsetK_step ws 288#64 _ ?_
  refine callPointDoubleDisj hDbl (by framecalc) fun _ hm => ?_
  refine wp_offsetK_step pp 0#64 _ <| wp_offsetK_step pp 32#64 _ <| wp_offsetK_step pp 64#64 _ <|
    wp_offsetK_step pq 0#64 _ <| wp_offsetK_step pq 32#64 _ <| wp_offsetK_step pq 64#64 _ <|
    wp_offsetK_step ws 0#64 _ <| wp_offsetK_step ws 32#64 _ <| wp_offsetK_step ws 64#64 _ <|
    wp_offsetK_step ws 96#64 _ <| wp_offsetK_step ws 128#64 _ <| wp_offsetK_step ws 160#64 _ <|
    wp_offsetK_step ws 192#64 _ <| wp_offsetK_step ws 224#64 _ <| wp_offsetK_step ws 256#64 _ ?_
  rw [BitVec.add_zero, BitVec.add_zero, BitVec.add_zero]
  step_hm callSqrDisj hSqr; step_hm callSqrDisj hSqr; step_hm callMulDisj hMul
  step_hm callMulDisj hMul; step_hm callMulAliasA hMul; step_hm callMulDisj hMul
  step_hm callMulAliasA hMul; step_hm callMulDisj hMul
  step_hm callSubDisj hSub; step_hm callSubDisj hSub
  refine isZero4K_step (by framecalc) ?_
  refine isZero4K_step (by framecalc) ?_
  t_wp_unfold
  refine isZero4K_step (by framecalc) ?_
  refine isZero4K_step (by framecalc) ?_
  step_hm callSqrDisj hSqr; step_hm callMulDisj hMul; step_hm callMulAliasA hMul
  step_hm callSqrDisj hSqr; step_hm callSubDisj hSub
  step_hm callSubAliasA hSub; step_hm callSubAliasA hSub; step_hm callSubAliasA hSub
  step_hm callMulAliasB hMul; step_hm callMulAliasA hMul; step_hm callSubDisj hSub
  step_hm callMulDisj hMul; refine callMulAliasA hMul (by framecalc) fun m28 hm => ?_
  have h224 : (ws + 192#64) + 32#64 = ws + 224#64 := by rw [BitVec.add_assoc]; rfl
  have h256 : (ws + 192#64) + 64#64 = ws + 256#64 := by rw [BitVec.add_assoc]; rfl
  have hmJac : (jacMem (ws + 192#64) (jacAddCoreMont P Qp).1 ⋆
      jacMem (ws + 288#64) (jacDoubleMont P) ⋆ jacMem pp P ⋆ jacMem pq Qp ⋆
      wsMem 6 ws ⋆ R) m28 := by
    unfold jacAddCoreMont; rw [jacMem_eq, h224, h256]; framecalc
  refine pointSelectK_aliasA hSel (by framecalc) fun _ hm => ?_
  refine pointSelectK_aliasA hSel (by framecalc) fun m' hm' => ?_
  have hsel1 :
      (if ((if fpSub (montMul Qp.X (montSqr P.Z)) (montMul P.X (montSqr Qp.Z)) = 0
              then 1#64 else 0#64) &&&
           (if fpSub (montMul Qp.Y (montMul (montSqr P.Z) P.Z))
              (montMul P.Y (montMul (montSqr Qp.Z) Qp.Z)) = 0 then 1#64 else 0#64)) = 0#64
        then (jacAddCoreMont P Qp).1 else jacDoubleMont P) =
      (if (jacAddCoreMont P Qp).2.1 = 0 ∧ (jacAddCoreMont P Qp).2.2 = 0
        then jacDoubleMont P else (jacAddCoreMont P Qp).1) := by
    unfold jacAddCoreMont; dsimp only
    by_cases hH : fpSub (montMul Qp.X (montSqr P.Z)) (montMul P.X (montSqr Qp.Z)) = 0 <;>
    by_cases hR : fpSub (montMul Qp.Y (montMul (montSqr P.Z) P.Z))
        (montMul P.Y (montMul (montSqr Qp.Z) Qp.Z)) = 0 <;>
    simp [hH, hR]
  have hsel2 : ∀ (A : JacPt),
      (if (if Qp.Z = 0 then 1#64 else 0#64) = 0#64 then A else P) =
      (if Qp.Z = 0 then P else A) := fun A => by
    by_cases hZ2 : Qp.Z = 0 <;> simp [hZ2]
  rw [hsel1, hsel2] at hm'
  exact hk m' (by framecalc)

private theorem jacAddMont_of_canonical {P Qp : JacPt}
    (hP : P.canonical) (hQ : Qp.canonical) :
    (if (if P.Z = 0 then 1#64 else 0#64) = 0#64 then
      (if Qp.Z = 0 then P else
        if (jacAddCoreMont P Qp).2.1 = 0 ∧ (jacAddCoreMont P Qp).2.2 = 0 then jacDoubleMont P
        else (jacAddCoreMont P Qp).1)
    else Qp) = jacAddMont P Qp := by
  cases P with | mk px py pz =>
  cases Qp with | mk qx qy qz =>
  unfold jacAddMont
  simp only [Nat.mod_eq_of_lt hP.1, Nat.mod_eq_of_lt hP.2.1, Nat.mod_eq_of_lt hP.2.2,
    Nat.mod_eq_of_lt hQ.1, Nat.mod_eq_of_lt hQ.2.1, Nat.mod_eq_of_lt hQ.2.2]
  by_cases hZ1 : pz = 0 <;> by_cases hZ2 : qz = 0 <;> simp [hZ1, hZ2]

/-- WP functional correctness for `p256_point_add(out, pp, pq, ws)` (disjoint, `out = pp`,
and `out = pq`). -/
theorem p256PointAdd_correct (Γ : Env)
    (hMul : ∀ args m Q X, p256MulSpec args m Q X → Γ "p256_mul" [i64, i64, i64] [] args m Q X)
    (hSqr : ∀ args m Q X, p256SqrSpec args m Q X → Γ "p256_sqr" [i64, i64] [] args m Q X)
    (hSub : ∀ args m Q X, p256SubSpec args m Q X → Γ "p256_sub" [i64, i64, i64] [] args m Q X)
    (hSel : ∀ args m Q X, p256SelectznzSpec args m Q X →
      Γ "p256_selectznz" [i64, i64, i64, i64] [] args m Q X)
    (hDbl : ∀ args m Q X, p256PointDoubleSpec args m Q X →
      Γ "p256_point_double" [i64, i64, i64] [] args m Q X) :
    ∀ args m Q X, p256PointAddSpec args m Q X → Func.spec Γ p256PointAdd args m Q X := by
  rintro ⟨out, pp, pq, ws, ⟨⟩⟩ m Q X
    (⟨P, Qp, R, hm, hk⟩ | ⟨rfl, P, Qp, R, hm, hk⟩ | ⟨rfl, P, Qp, R, hm, hk⟩)
  · have hPc : P.canonical := jacMem_canonical (by framecalc : (jacMem pp P ⋆ _) m)
    have hQc : Qp.canonical := jacMem_canonical (by framecalc : (jacMem pq Qp ⋆ _) m)
    refine p256PointAdd_gen hMul hSqr hSub hSel hDbl (R := jacAny out ⋆ R)
      (by framecalc) fun _ hm => ?_
    refine pointSelectK_disj hSel (by framecalc) fun m' hm' => ?_
    rw [jacAddMont_of_canonical hPc hQc] at hm'
    exact hk m' (by framecalc)
  · have hPc : P.canonical := jacMem_canonical (by framecalc : (jacMem out P ⋆ _) m)
    have hQc : Qp.canonical := jacMem_canonical (by framecalc : (jacMem pq Qp ⋆ _) m)
    refine p256PointAdd_gen hMul hSqr hSub hSel hDbl hm fun _ hm => ?_
    refine pointSelectK_disj hSel (by framecalc) fun m' hm' => ?_
    rw [jacAddMont_of_canonical hPc hQc] at hm'
    exact hk m' (by framecalc)
  · have hPc : P.canonical := jacMem_canonical (by framecalc : (jacMem pp P ⋆ _) m)
    have hQc : Qp.canonical := jacMem_canonical (by framecalc : (jacMem out Qp ⋆ _) m)
    refine p256PointAdd_gen hMul hSqr hSub hSel hDbl hm fun _ hm => ?_
    refine pointSelectK_aliasB hSel (by framecalc) fun m' hm' => ?_
    rw [jacAddMont_of_canonical hPc hQc] at hm'
    exact hk m' (by framecalc)

private theorem callPointAddDisj {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hAddPt : ∀ args m Q X, p256PointAddSpec args m Q X →
      Γ "p256_point_add" [i64, i64, i64, i64] [] args m Q X)
    {out pp pq ws : BitVec 64} {P Qp : JacPt} {R : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hm : (jacAny out ⋆ jacMem pp P ⋆ jacMem pq Qp ⋆ wsMem 12 ws ⋆ R) m)
    (hk : ∀ m', (jacMem out (jacAddMont P Qp) ⋆ jacMem pp P ⋆ jacMem pq Qp ⋆ wsMem 12 ws ⋆ R) m' →
      wp Γ Q X k m') :
    wp Γ Q X (callVoid4K "p256_point_add" out pp pq ws k) m :=
  wp_void_call (hAddPt _ m _ _ (Or.inl ⟨P, Qp, R, hm, fun _ h => h⟩)) hk

private theorem callFeInvDisj {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hInv : ∀ args m Q X, p256FeInvSpec args m Q X →
      Γ "p256_fe_inv" [i64, i64, i64] [] args m Q X)
    {out pa ws : BitVec 64} {a : Nat} {R : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hm : (feAny out ⋆ feMem pa a ⋆ wsMem 6 ws ⋆ R) m)
    (hk : ∀ m', (feMem out (montInvChain a) ⋆ feMem pa a ⋆ wsMem 6 ws ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (callVoid3K "p256_fe_inv" out pa ws k) m :=
  wp_void_call (hInv _ m _ _ (Or.inl ⟨a, R, hm, fun _ h => h⟩)) hk

/-- WP functional correctness for `p256_scalarmult(out, pscalar, ppt, ws)`: proves exact
equivalence with standard-domain `p256ScalarMul (limbsVal ks) x y`. -/
theorem p256Scalarmult_correct (Γ : Env)
    (hMul : ∀ args m Q X, p256MulSpec args m Q X → Γ "p256_mul" [i64, i64, i64] [] args m Q X)
    (hSqr : ∀ args m Q X, p256SqrSpec args m Q X → Γ "p256_sqr" [i64, i64] [] args m Q X)
    (hSel : ∀ args m Q X, p256SelectznzSpec args m Q X →
      Γ "p256_selectznz" [i64, i64, i64, i64] [] args m Q X)
    (hInv : ∀ args m Q X, p256FeInvSpec args m Q X →
      Γ "p256_fe_inv" [i64, i64, i64] [] args m Q X)
    (hDbl : ∀ args m Q X, p256PointDoubleSpec args m Q X →
      Γ "p256_point_double" [i64, i64, i64] [] args m Q X)
    (hAddPt : ∀ args m Q X, p256PointAddSpec args m Q X →
      Γ "p256_point_add" [i64, i64, i64, i64] [] args m Q X) :
    ∀ args m Q X, p256ScalarmultSpec args m Q X → Func.spec Γ p256Scalarmult args m Q X := by
  rintro ⟨out, pscalar, ppt, ws, ⟨⟩⟩ m Q X ⟨ks, x, y, R, hks, hm, hk⟩
  obtain ⟨k0, k1, k2, k3, rfl⟩ := list4_bv_eq hks
  have hxyLt : x < p256 ∧ y < p256 := affMem_lt (by framecalc : (affMem ppt x y ⋆ _) m)
  dsimp only [Func.spec, p256Scalarmult]
  refine load4K_spec k0 k1 k2 k3
    (R := affAny out ⋆ affMem ppt x y ⋆ wsMem 22 ws ⋆ R) (by framecalc) ?_
  t_wp_unfold
  -- Store R^2 mod p into pCst = ws + 672
  refine storeConst4K_step (v := p256R2)
    (by rw [limbsVal4_eq]; exact r2Mod_limbs_val) p256R2_lt (by framecalc) fun _ hm => ?_
  refine callMulDisj hMul (by framecalc) fun _ hm => ?_
  t_wp_unfold
  refine callMulDisj hMul (by framecalc) fun _ hm => ?_
  refine isZero8K_step (by framecalc) ?_
  refine storeConst4K_step (v := p256RMod)
    (by rw [limbsVal4_eq]; exact rMod_limbs_val) p256RMod_lt (by framecalc) fun m4 hm => ?_
  have hws0 : (feAny ws ⋆ (feAny (ws + 32#64) ⋆ feAny (ws + 64#64) ⋆ feAny (ws + 96#64) ⋆
      feAny (ws + 128#64) ⋆ feAny (ws + 160#64) ⋆ jacAny (ws + 192#64) ⋆ jacAny (ws + 288#64) ⋆
      feMem (ws + 384#64) (montMul x p256R2) ⋆ feMem (ws + 384#64 + 32#64) (montMul y p256R2) ⋆
      feAny (ws + 384#64 + 64#64) ⋆ jacAny (ws + 480#64) ⋆ jacAny (ws + 576#64) ⋆
      feMem (ws + 672#64) p256RMod ⋆ affAny out ⋆ array64 pscalar [k0, k1, k2, k3] ⋆
      affMem ppt x y ⋆ R)) m4 := by framecalc
  refine storeConst4K_step (v := 0) (by decide) p256_pos hws0 fun _ hm => ?_
  t_wp_unfold
  refine callSelectDisj hSel (by framecalc) fun _ hm => ?_
  have hzVal : (if (if x = 0 ∧ y = 0 then 1#64 else 0#64) = 0#64 then p256RMod else 0) =
      (if x = 0 ∧ y = 0 then 0 else p256RMod) := by
    by_cases h0 : x = 0 ∧ y = 0 <;> simp [h0]
  rw [hzVal] at hm
  -- Initialize acc = (0, 0, 0) at ws + 480
  refine storeConst4K_step (v := 0) (by decide) p256_pos (by framecalc) fun _ hm => ?_
  t_wp_unfold
  refine storeConst4K_step (v := 0) (by decide) p256_pos (by framecalc) fun _ hm => ?_
  t_wp_unfold
  refine storeConst4K_step (v := 0) (by decide) p256_pos (by framecalc) fun mInit hmInit => ?_
  let kVal := limbsVal [k0, k1, k2, k3]
  let Pmont : JacPt := ⟨montMul x p256R2, montMul y p256R2, if x = 0 ∧ y = 0 then 0 else p256RMod⟩
  let FinalPt : JacPt := jacScalarMulLoopMont kVal Pmont 256 JacPt.inf
  let FrameRest : Mem 64 → Prop :=
    feAny (ws + 672#64) ⋆ affAny out ⋆ array64 pscalar [k0, k1, k2, k3] ⋆ affMem ppt x y ⋆ R
  -- 256-iteration constant-time double-and-add loop
  refine wp_loop_break_group
    (BrkPost := fun _ m' =>
      (jacMem (ws + 480#64) FinalPt ⋆ jacMem (ws + 384#64) Pmont ⋆
        jacAny (ws + 576#64) ⋆ wsMem 12 ws ⋆ FrameRest) m')
    (Inv := fun r (rem, ()) m' =>
      r = rem.toNat ∧ 1 ≤ rem.toNat ∧ rem.toNat ≤ 256 ∧
      ∃ acc : JacPt,
        jacScalarMulLoopMont kVal Pmont rem.toNat acc = FinalPt ∧
        (jacMem (ws + 480#64) acc ⋆ jacMem (ws + 384#64) Pmont ⋆
          jacAny (ws + 576#64) ⋆ wsMem 12 ws ⋆ FrameRest) m')
    ?_ ?_ ?_
  · -- Epilogue: Jacobian-to-affine conversion and Montgomery exit (* 1)
    intro _ _ m' hmLoop
    have hmSplit : (feAny (ws + 576#64) ⋆ feMem (ws + 480#64 + 64#64) FinalPt.Z ⋆ wsMem 6 ws ⋆
        (wsMem 6 (ws + 192#64) ⋆ feMem (ws + 480#64) FinalPt.X ⋆
        feMem (ws + 480#64 + 32#64) FinalPt.Y ⋆
        feAny (ws + 576#64 + 32#64) ⋆ feAny (ws + 576#64 + 64#64) ⋆
        jacAny (ws + 384#64) ⋆ FrameRest)) m' := by
      rw [jacMem_eq (p := ws + 480#64), jacAny_eq (p := ws + 576#64), wsMem_12_split6] at hmLoop
      framecalc using hmLoop
    refine callFeInvDisj hInv hmSplit fun _ hm => ?_
    t_wp_unfold
    step_hm callSqrDisj hSqr; step_hm callMulDisj hMul
    step_hm callMulAliasB hMul; step_hm callMulAliasB hMul
    refine storeConst4K_step (v := 1) (by decide) (by decide) (by framecalc) fun _ hm => ?_
    step_hm callMulDisj hMul; t_wp_unfold
    refine callMulDisj hMul (by framecalc) fun mEnd hmEnd => ?_
    have hFinalEq :
        (montMul (montMul FinalPt.X (montSqr (montInvChain FinalPt.Z))) 1,
         montMul (montMul FinalPt.Y
           (montMul (montSqr (montInvChain FinalPt.Z)) (montInvChain FinalPt.Z))) 1) =
        p256ScalarMul kVal x y := by
      rw [← p256ScalarMulMont_eq_p256ScalarMul]
      unfold p256ScalarMulMont jacToAffPairMont
      rw [Nat.mod_eq_of_lt hxyLt.1, Nat.mod_eq_of_lt hxyLt.2, montMul_one, montMul_one]
    have hpairX : montMul (montMul FinalPt.X (montSqr (montInvChain FinalPt.Z))) 1 =
        (p256ScalarMul kVal x y).1 := congrArg Prod.fst hFinalEq
    have hpairY : montMul (montMul FinalPt.Y
        (montMul (montSqr (montInvChain FinalPt.Z)) (montInvChain FinalPt.Z))) 1 =
        (p256ScalarMul kVal x y).2 := congrArg Prod.snd hFinalEq
    rw [hpairX, hpairY] at hmEnd
    apply hk mEnd
    have h12 : (wsMem 12 ws ⋆ (affMem out (p256ScalarMul kVal x y).1 (p256ScalarMul kVal x y).2 ⋆
        array64 pscalar [k0, k1, k2, k3] ⋆ affMem ppt x y ⋆ jacAny (ws + 384#64) ⋆
        jacAny (ws + 480#64) ⋆ jacAny (ws + 576#64) ⋆ feAny (ws + 672#64) ⋆ R)) mEnd := by
      rw [wsMem_12_split6, jacAny_eq (p := ws + 480#64), jacAny_eq (p := ws + 576#64)]
      framecalc using hmEnd
    have h22 : (affMem out (p256ScalarMul kVal x y).1 (p256ScalarMul kVal x y).2 ⋆
        array64 pscalar [k0, k1, k2, k3] ⋆ affMem ppt x y ⋆ wsMem 22 ws ⋆ R) mEnd := by
      rw [wsMem_22_eq]; framecalc using h12
    exact h22
  · -- Loop body: extract bit, double, add, select
    rintro B L _ ⟨rem, ⟨⟩⟩ mCur hB hL ⟨rfl, hrem1, hrem256, acc, hInvEq, hmCur⟩
    dsimp only [Blocks.get]
    t_wp_unfold
    have ht_nat := bv_sub1_toNat hrem1
    refine extractBit4K_step k0 k1 k2 k3 (rem - 1#64) (by omega) _ ?_
    have hmDblIn : (jacMem (ws + 480#64) acc ⋆ wsMem 6 ws ⋆
        (wsMem 6 (ws + 192#64) ⋆ jacMem (ws + 384#64) Pmont ⋆
          jacAny (ws + 576#64) ⋆ FrameRest)) mCur := by
      rw [wsMem_12_split6] at hmCur; framecalc
    refine callPointDoubleAlias hDbl hmDblIn fun m1 hm1 => ?_
    have hmAddIn : (jacAny (ws + 576#64) ⋆ jacMem (ws + 480#64) (jacDoubleMont acc) ⋆
        jacMem (ws + 384#64) Pmont ⋆ wsMem 12 ws ⋆ FrameRest) m1 := by
      rw [wsMem_12_split6]; framecalc
    refine callPointAddDisj hAddPt hmAddIn fun m2 hm2 => ?_
    refine pointSelectK_aliasA hSel (by framecalc) fun m3 hm3 => ?_
    t_wp_unfold
    have hnextEq :
        (if BitVec.ofNat 64 ((kVal / 2 ^ (rem - 1#64).toNat) % 2) = 0#64
          then jacDoubleMont acc else jacAddMont (jacDoubleMont acc) Pmont) =
        jacScalarStepMont ((kVal / 2 ^ (rem.toNat - 1)) % 2) Pmont acc := by
      rw [ht_nat]; unfold jacScalarStepMont
      have hlt64 : (kVal / 2 ^ (rem.toNat - 1)) % 2 < 2 ^ 64 :=
        Nat.lt_trans (Nat.mod_lt _ (by omega)) (by decide)
      have hiff : BitVec.ofNat 64 ((kVal / 2 ^ (rem.toNat - 1)) % 2) = 0#64 ↔
          (kVal / 2 ^ (rem.toNat - 1)) % 2 = 0 :=
        ⟨fun h => by
          have ht := congrArg BitVec.toNat h
          simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64,
            show (0#64 : BitVec 64).toNat = 0 from rfl] using ht, fun h => by rw [h]⟩
      by_cases hb : (kVal / 2 ^ (rem.toNat - 1)) % 2 = 0
      · simp [hb]
      · simp [hb, mt hiff.mp hb]
    rw [hnextEq] at hm3
    have hstepEq : jacScalarMulLoopMont kVal Pmont (rem.toNat - 1)
        (jacScalarStepMont ((kVal / 2 ^ (rem.toNat - 1)) % 2) Pmont acc) = FinalPt := by
      have h1 : rem.toNat = (rem.toNat - 1) + 1 := by omega
      rw [← hInvEq]; conv => rhs; rw [h1]
      exact (jacScalarMulLoopMont_succ kVal Pmont (rem.toNat - 1) acc).symm
    refine ⟨fun hne => ?_, fun hze => ?_⟩
    · have ⟨hpos, _⟩ := bv_sub1_pos hrem1 (by simpa using hne)
      exact hL (rem - 1#64).toNat (rem - 1#64, ()) m3 (by omega)
        ⟨rfl, hpos, by omega, _, by rwa [ht_nat], by dsimp only [FrameRest]; framecalc⟩
    · have h1 := bv_sub1_eq_one hrem1 (by simpa using hze)
      rw [h1, Nat.sub_self] at hstepEq
      change jacScalarStepMont _ Pmont acc = FinalPt at hstepEq
      rw [h1, Nat.sub_self, hstepEq] at hm3
      exact hB () m3 (by dsimp only [FrameRest]; framecalc)
  · -- Loop entry (`rem = 256`, `acc = (0, 0, 0)`)
    intro _ L _ hL
    exact hL 256 (256#64, ()) mInit ⟨rfl, by decide, by decide, JacPt.inf, rfl, by
      dsimp only [Pmont, JacPt.inf, FrameRest]
      rw [jacMem_eq, jacMem_eq, wsMem_12_eq, wsMem_6_eq]
      framecalc using hmInit⟩

/-! ### `p256_scalarmult_bytes` Wrapper Proof -/

private theorem ltP256EccK_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (x0 x1 x2 x3 : BitVec 64) (k : Bool → Expr Val Cont rs)
    (hk : ∀ w : Bool, (w = true ↔ limbsVal [x0, x1, x2, x3] < p256) → wp Γ Q X (k w) m) :
    wp Γ Q X (ltP256EccK x0 x1 x2 x3 k) m := by
  unfold ltP256EccK
  repeat (refine wp_subb_mk _ _ _ _ fun _ _ _ => ?_)
  rename_i d0 w0 h0 d1 w1 h1 d2 w2 h2 d3 w3 h3
  simp only [Arg.val, Bool.toNat_false, Nat.add_zero] at h0 h1 h2 h3
  have hsub := sub4_base (B := 2 ^ 64) h0 h1 h2 h3
  have hp : P256ADX.p256_0.toNat + 2 ^ 64 * (P256ADX.p256_1.toNat +
      2 ^ 64 * (P256ADX.p256_2.toNat + 2 ^ 64 * P256ADX.p256_3.toNat)) = p256 := by decide
  have hsum : limbsVal [d0, d1, d2, d3] + p256 =
      limbsVal [x0, x1, x2, x3] + w3.toNat * 2 ^ 256 := by
    rw [limbsVal4_eq, limbsVal4_eq, ← hp,
      show (2 : Nat) ^ 256 = 2 ^ 64 * (2 ^ 64 * (2 ^ 64 * 2 ^ 64)) by decide]
    exact hsub
  have hd_lt : limbsVal [d0, d1, d2, d3] < 2 ^ 256 := limbsVal4_lt_pow256 d0 d1 d2 d3
  have hx_lt : limbsVal [x0, x1, x2, x3] < 2 ^ 256 := limbsVal4_lt_pow256 x0 x1 x2 x3
  have hp_lt : p256 < 2 ^ 256 := P256ADX.p256_lt_pow256
  refine hk w3 ?_
  generalize limbsVal [d0, d1, d2, d3] = dv at hsum hd_lt
  generalize limbsVal [x0, x1, x2, x3] = xv at hsum hx_lt ⊢
  generalize (2 : Nat) ^ 256 = M at hsum hd_lt hx_lt hp_lt
  clear h0 h1 h2 h3 hsub hp
  cases w3
  · change dv + p256 = xv + 0 * M at hsum
    exact ⟨fun h => absurd h Bool.false_ne_true, fun _ => by omega⟩
  · change dv + p256 = xv + 1 * M at hsum
    exact ⟨fun _ => by omega, fun _ => rfl⟩

private theorem limbsVal_decodeLimbs64_32 {bs : List UInt8} (hlen : bs.length = 32) :
    limbsVal (decodeLimbs64 4 bs) = littleEndian bs := by
  have hb := bytes64_decodeLimbs64 4 bs hlen
  have hl := littleEndian_bytes64 (decodeLimbs64 4 bs)
  rw [hb] at hl
  exact hl.symm

private theorem bytes64_eq_decodeBytesAux_32 {xs : List (BitVec 64)} {v : Nat}
    (hlen : xs.length = 4) (hv : limbsVal xs = v) :
    bytes64 xs = decodeBytesAux v 32 := by
  have hblen : (bytes64 xs).length = 32 := by rw [bytes64_length, hlen]
  have hle : littleEndian (bytes64 xs) = v := by rw [littleEndian_bytes64, hv]
  have hlt : v < 2 ^ (8 * 32) := by
    rw [← hle, ← hblen]; exact littleEndian_lt (bytes64 xs)
  have hrt := (decodeBytesAux_eq_iff v (bytes64 xs)).mpr
    (by rw [hblen, hle, Nat.mod_eq_of_lt hlt])
  rw [hblen] at hrt
  exact hrt.symm

private theorem eq_At_to_feAny {p : BitVec 64} {bs : List UInt8} {m : Mem 64}
    (hlen : bs.length = 32) (hm : Eq (bs.At p) m) : feAny p m := by
  rw [eq_At_to_array64_n 4 (by decide) hlen] at hm
  exact ⟨decodeLimbs64 4 bs, decodeLimbs64_length 4 bs, hm⟩

private theorem feAny_to_eq_At {p : BitVec 64} {m : Mem 64} (hm : feAny p m) :
    ∃ bs : List UInt8, bs.length = 32 ∧ Eq (bs.At p) m := by
  rcases hm with ⟨xs, hlen, hmem⟩
  refine ⟨bytes64 xs, by rw [bytes64_length, hlen], ?_⟩
  rwa [← array64_eq_bytes64_At p xs (by rw [hlen]; decide)]

private theorem eq_At_to_wsMem :
    ∀ (n : Nat) (p : BitVec 64) (bs : List UInt8) {m : Mem 64},
      bs.length = 32 * n → 32 * n < 2 ^ 64 → Eq (bs.At p) m → wsMem n p m
  | 0, p, bs, _, hlen, _, hm => by
      have hnil : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil
      change emp _
      rw [← eq_empty_eq_emp, ← list_At_nil_eq_empty p]
      exact hm
  | n + 1, p, bs, m, hlen, hlt, hm => by
      have h32 : (bs.take 32).length = 32 := List.length_take_of_le (by omega)
      have hdrop : (bs.drop 32).length = 32 * n := by rw [List.length_drop, hlen]; omega
      have hsplit : bs = bs.take 32 ++ bs.drop 32 := (List.take_append_drop 32 bs).symm
      rw [hsplit] at hm
      have hsep := Mem.At_append_sep (bs.take 32) (bs.drop 32) p (by rw [h32, hdrop]; omega)
      rw [hsep, h32] at hm
      exact Std.ExtHashMap.sep_mono (fun _ => eq_At_to_feAny h32)
        (fun _ => eq_At_to_wsMem n (p + 32#64) (bs.drop 32) hdrop (by omega)) hm

private theorem wsMem_to_eq_At :
    ∀ (n : Nat) (p : BitVec 64) {m : Mem 64},
      32 * n < 2 ^ 64 → wsMem n p m →
      ∃ bs : List UInt8, bs.length = 32 * n ∧ Eq (bs.At p) m
  | 0, p, _, _, hm => by
      refine ⟨[], rfl, ?_⟩
      change emp _ at hm
      rw [← eq_empty_eq_emp, ← list_At_nil_eq_empty p] at hm
      exact hm
  | n + 1, p, m, hlt, hm => by
      have h1 : ((fun m1 => ∃ b1 : List UInt8, b1.length = 32 ∧ Eq (b1.At p) m1) ⋆
          (fun m2 => ∃ b2 : List UInt8, b2.length = 32 * n ∧ Eq (b2.At (p + 32#64)) m2)) m :=
        Std.ExtHashMap.sep_mono (fun _ => feAny_to_eq_At)
          (fun _ => wsMem_to_eq_At n (p + 32#64) (by omega)) hm
      obtain ⟨b1, h2⟩ := sep_ex_l.mp h1
      obtain ⟨hb1, h3⟩ := sep_pure_l.mp h2
      obtain ⟨b2, h4⟩ := sep_ex_r.mp h3
      obtain ⟨hb2, h5⟩ := sep_pure_r.mp h4
      refine ⟨b1 ++ b2, by rw [List.length_append, hb1, hb2]; omega, ?_⟩
      have hsep := Mem.At_append_sep b1 b2 p (by rw [hb1, hb2]; omega)
      rw [hsep, hb1]
      exact h5

private theorem eq_At_64_split {p : BitVec 64} {bs : List UInt8} (hlen : bs.length = 64) :
    Eq (bs.At p) =
      (array64 p (decodeLimbs64 4 (bs.take 32)) ⋆
       array64 (p + 32#64) (decodeLimbs64 4 (bs.drop 32))) := by
  have h1 : (bs.take 32).length = 32 := List.length_take_of_le (by omega)
  have h2 : (bs.drop 32).length = 32 := by rw [List.length_drop, hlen]
  conv => lhs; rw [← List.take_append_drop 32 bs]
  rw [Mem.At_append_sep (bs.take 32) (bs.drop 32) p (by rw [h1, h2]; decide), h1,
    eq_At_to_array64_n 4 (by decide) h1, eq_At_to_array64_n 4 (by decide) h2]

private theorem feMem_to_eq_At {p : BitVec 64} {v : Nat} {m : Mem 64} (hm : feMem p v m) :
    Eq ((decodeBytesAux v 32).At p) m := by
  rcases hm with ⟨xs, hxs, hv, _, hmx⟩
  rwa [array64_eq_bytes64_At p xs (by rw [hxs]; decide), bytes64_eq_decodeBytesAux_32 hxs hv] at hmx

private theorem affMem_to_eq_At {p : BitVec 64} {x y : Nat} {m : Mem 64} (hm : affMem p x y m) :
    Eq ((decodeBytesAux x 32 ++ decodeBytesAux y 32).At p) m := by
  have h1 : (Eq ((decodeBytesAux x 32).At p) ⋆ Eq ((decodeBytesAux y 32).At (p + 32#64))) m :=
    Std.ExtHashMap.sep_mono (fun _ => feMem_to_eq_At) (fun _ => feMem_to_eq_At) hm
  have hl1 : (decodeBytesAux x 32).length = 32 := decodeBytesAux_length x 32
  have hl2 : (decodeBytesAux y 32).length = 32 := decodeBytesAux_length y 32
  rw [Mem.At_append_sep _ _ p (by rw [hl1, hl2]; decide), hl1]
  exact h1

/-- WP functional correctness for the 6-argument byte-buffer wrapper `p256_scalarmult_bytes`. -/
theorem p256ScalarmultBytes_correct (Γ : Env)
    (hSM : ∀ args m Q X, p256ScalarmultSpec args m Q X →
      Γ "p256_scalarmult" [i64, i64, i64, i64] [] args m Q X) :
    ∀ args m Q X, p256ScalarmultBytesSpec args m Q X →
      Func.spec Γ p256ScalarmultBytes args m Q X := by
  rintro ⟨pscalar, slen, ppt, plen, pout, olen, ⟨⟩⟩ m Q X
    ⟨sBs, ptBs, out0, R, hsLe, hptLe, hoLe, hm, rfl, rfl, rfl, hk⟩
  have hmax : maxNativeArenaBytes < 2 ^ 64 := by unfold maxNativeArenaBytes; decide
  have hbv_iff : ∀ (len k : Nat), len ≤ maxNativeArenaBytes → k < 2 ^ 64 →
      ((BitVec.ofNat 64 len == BitVec.ofNat 64 k) = true ↔ len = k) := by
    intro len k hle hkLt
    rw [beq_iff_eq]
    constructor
    · intro h
      have ht := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hle hmax),
        Nat.mod_eq_of_lt hkLt] at ht
      exact ht
    · intro h; rw [h]
  have hRej : ¬ (sBs.length = 32 ∧ ptBs.length = 64 ∧ out0.length = 768 ∧
      littleEndian (ptBs.take 32) < p256 ∧ littleEndian (ptBs.drop 32) < p256) →
      Q (0#64, ()) m := fun hneg =>
    hk 0#64 out0 m rfl (Or.inl rfl)
      ⟨fun h => absurd h (by decide), fun h => absurd h hneg⟩
      (fun h => absurd h (by decide)) (fun _ => rfl) (sep_ac hm)
  dsimp only [Func.spec, Func.wp, p256ScalarmultBytes]
  t_wp_unfold
  refine ⟨fun hsEq => ?_, fun hsNe =>
    hRej fun h => hsNe (by simpa using (hbv_iff _ 32 hsLe (by decide)).mpr h.1)⟩
  have hs32 : sBs.length = 32 := (hbv_iff _ 32 hsLe (by decide)).mp (by simpa using hsEq)
  refine ⟨fun hpEq => ?_, fun hpNe =>
    hRej fun h => hpNe (by simpa using (hbv_iff _ 64 hptLe (by decide)).mpr h.2.1)⟩
  have hp64 : ptBs.length = 64 := (hbv_iff _ 64 hptLe (by decide)).mp (by simpa using hpEq)
  refine ⟨fun hoEq => ?_, fun hoNe =>
    hRej fun h => hoNe (by simpa using (hbv_iff _ 768 hoLe (by decide)).mpr h.2.2.1)⟩
  have ho768 : out0.length = 768 := (hbv_iff _ 768 hoLe (by decide)).mp (by simpa using hoEq)
  have hptSplit := eq_At_64_split (p := ppt) hp64
  have hmPt : (array64 ppt (decodeLimbs64 4 (ptBs.take 32)) ⋆
      array64 (ppt + 32#64) (decodeLimbs64 4 (ptBs.drop 32)) ⋆
      Eq (sBs.At pscalar) ⋆ Eq (out0.At pout) ⋆ R) m := by
    have hm1 : (Eq (ptBs.At ppt) ⋆ Eq (sBs.At pscalar) ⋆ Eq (out0.At pout) ⋆ R) m := sep_ac hm
    rw [hptSplit] at hm1; exact sep_ac hm1
  obtain ⟨x0, x1, x2, x3, hxEq⟩ := list4_bv_eq (decodeLimbs64_length 4 (ptBs.take 32))
  obtain ⟨y0, y1, y2, y3, hyEq⟩ := list4_bv_eq (decodeLimbs64_length 4 (ptBs.drop 32))
  have hxVal : limbsVal [x0, x1, x2, x3] = littleEndian (ptBs.take 32) := by
    rw [← hxEq]; exact limbsVal_decodeLimbs64_32 (List.length_take_of_le (by omega))
  have hyVal : limbsVal [y0, y1, y2, y3] = littleEndian (ptBs.drop 32) := by
    rw [← hyEq]; exact limbsVal_decodeLimbs64_32 (by rw [List.length_drop, hp64])
  rw [hxEq, hyEq] at hmPt
  refine load4K_spec x0 x1 x2 x3 (R := array64 (ppt + 32#64) [y0, y1, y2, y3] ⋆
    Eq (sBs.At pscalar) ⋆ Eq (out0.At pout) ⋆ R) (sep_ac hmPt) ?_
  refine ltP256EccK_spec x0 x1 x2 x3 _ fun wx hwx => ?_
  t_wp_unfold
  refine ⟨fun hwxT => ?_, fun hwxF => hRej fun h =>
    Bool.false_ne_true (hwxF.symm.trans (hwx.mpr (by rw [hxVal]; exact h.2.2.2.1)))⟩
  have hxLt : littleEndian (ptBs.take 32) < p256 := by
    rw [← hxVal]; exact hwx.mp (by simpa using hwxT)
  refine load4K_spec y0 y1 y2 y3 (R := array64 ppt [x0, x1, x2, x3] ⋆
    Eq (sBs.At pscalar) ⋆ Eq (out0.At pout) ⋆ R) (sep_ac hmPt) ?_
  refine ltP256EccK_spec y0 y1 y2 y3 _ fun wy hwy => ?_
  t_wp_unfold
  refine ⟨fun hwyT => ?_, fun hwyF => hRej fun h =>
    Bool.false_ne_true (hwyF.symm.trans (hwy.mpr (by rw [hyVal]; exact h.2.2.2.2)))⟩
  have hyLt : littleEndian (ptBs.drop 32) < p256 := by
    rw [← hyVal]; exact hwy.mp (by simpa using hwyT)
  have hmOutSplit : (affAny pout ⋆ wsMem 22 (pout + 64#64) ⋆
      Eq (sBs.At pscalar) ⋆ Eq (ptBs.At ppt) ⋆ R) m := by
    have hws24 : (wsMem 24 pout ⋆ (Eq (sBs.At pscalar) ⋆ Eq (ptBs.At ppt) ⋆ R)) m :=
      sep_mono_left (fun _ h => eq_At_to_wsMem 24 pout out0 (by omega) (by decide) h) (sep_ac hm)
    have hws24_eq : wsMem 24 pout = (affAny pout ⋆ wsMem 22 (pout + 64#64)) := by
      simp only [wsMem, affAny, BitVec.add_assoc, sep_assoc]; rfl
    rw [hws24_eq] at hws24; exact sep_ac hws24
  have hsArr : Eq (sBs.At pscalar) = array64 pscalar (decodeLimbs64 4 sBs) :=
    eq_At_to_array64_n 4 (by decide) hs32
  have hmCall : (affAny pout ⋆ array64 pscalar (decodeLimbs64 4 sBs) ⋆
      affMem ppt (littleEndian (ptBs.take 32)) (littleEndian (ptBs.drop 32)) ⋆
      wsMem 22 (pout + 64#64) ⋆ R) m := by
    rw [hsArr, hptSplit, hxEq, hyEq] at hmOutSplit
    have hmB : ((array64 ppt [x0, x1, x2, x3] ⋆ array64 (ppt + 32#64) [y0, y1, y2, y3]) ⋆
        (affAny pout ⋆ array64 pscalar (decodeLimbs64 4 sBs) ⋆
          wsMem 22 (pout + 64#64) ⋆ R)) m := sep_ac hmOutSplit
    exact sep_ac (sep_mono_left (fun _ => Std.ExtHashMap.sep_mono
      (P' := feMem ppt (littleEndian (ptBs.take 32)))
      (Q' := feMem (ppt + 32#64) (littleEndian (ptBs.drop 32)))
      (fun _ h1 => ⟨[x0, x1, x2, x3], rfl, hxVal, hxLt, h1⟩)
      (fun _ h2 => ⟨[y0, y1, y2, y3], rfl, hyVal, hyLt, h2⟩)) hmB)
  let ox := (p256ScalarMul (littleEndian sBs)
    (littleEndian (ptBs.take 32)) (littleEndian (ptBs.drop 32))).1
  let oy := (p256ScalarMul (littleEndian sBs)
    (littleEndian (ptBs.take 32)) (littleEndian (ptBs.drop 32))).2
  let PostSM : Post [] := fun _ m' =>
    (affMem pout ox oy ⋆ array64 pscalar (decodeLimbs64 4 sBs) ⋆
      affMem ppt (littleEndian (ptBs.take 32)) (littleEndian (ptBs.drop 32)) ⋆
      wsMem 22 (pout + 64#64) ⋆ R) m'
  refine ⟨PostSM, fun _ _ _ _ => False, hSM _ m PostSM _ ?_,
    fun _ m' hm' => ?_, fun _ _ _ _ hx => nomatch hx⟩
  · refine ⟨decodeLimbs64 4 sBs, littleEndian (ptBs.take 32), littleEndian (ptBs.drop 32),
      R, decodeLimbs64_length 4 sBs, hmCall, fun m' hres => ?_⟩
    rwa [limbsVal_decodeLimbs64_32 hs32] at hres
  · have hmOut64 : (Eq ((decodeBytesAux ox 32 ++ decodeBytesAux oy 32).At pout) ⋆
        wsMem 22 (pout + 64#64) ⋆ Eq (sBs.At pscalar) ⋆ Eq (ptBs.At ppt) ⋆ R) m' := by
      have h1 : (affMem pout ox oy ⋆ (wsMem 22 (pout + 64#64) ⋆
          array64 pscalar (decodeLimbs64 4 sBs) ⋆
          affMem ppt (littleEndian (ptBs.take 32)) (littleEndian (ptBs.drop 32)) ⋆ R)) m' := by
        dsimp only [PostSM] at hm'; exact sep_ac hm'
      have h2 := sep_mono_left
        (P' := Eq ((decodeBytesAux ox 32 ++ decodeBytesAux oy 32).At pout))
        (fun _ h => affMem_to_eq_At h) h1
      have hptBack : ∀ m0, affMem ppt (littleEndian (ptBs.take 32))
          (littleEndian (ptBs.drop 32)) m0 → Eq (ptBs.At ppt) m0 := by
        intro m0 haff
        have hdec := affMem_to_eq_At haff
        have hrt1 : decodeBytesAux (littleEndian (ptBs.take 32)) 32 = ptBs.take 32 := by
          have h := (decodeBytesAux_eq_iff (littleEndian (ptBs.take 32)) (ptBs.take 32)).mpr
            (Nat.mod_eq_of_lt (littleEndian_lt _))
          rwa [List.length_take_of_le (by omega)] at h
        have hrt2 : decodeBytesAux (littleEndian (ptBs.drop 32)) 32 = ptBs.drop 32 := by
          have h := (decodeBytesAux_eq_iff (littleEndian (ptBs.drop 32)) (ptBs.drop 32)).mpr
            (Nat.mod_eq_of_lt (littleEndian_lt _))
          rwa [List.length_drop, hp64] at h
        rwa [hrt1, hrt2, List.take_append_drop] at hdec
      have h3 : (affMem ppt (littleEndian (ptBs.take 32)) (littleEndian (ptBs.drop 32)) ⋆
          (Eq ((decodeBytesAux ox 32 ++ decodeBytesAux oy 32).At pout) ⋆
            wsMem 22 (pout + 64#64) ⋆ Eq (sBs.At pscalar) ⋆ R)) m' := by
        rw [← hsArr] at h2; framecalc using h2
      exact sep_ac (sep_mono_left hptBack h3)
    have hmWs : ((fun m0 => ∃ wsBs : List UInt8,
          wsBs.length = 32 * 22 ∧ Eq (wsBs.At (pout + 64#64)) m0) ⋆
        (Eq ((decodeBytesAux ox 32 ++ decodeBytesAux oy 32).At pout) ⋆
          Eq (sBs.At pscalar) ⋆ Eq (ptBs.At ppt) ⋆ R)) m' :=
      sep_mono_left (fun _ => wsMem_to_eq_At 22 (pout + 64#64) (by decide)) (sep_ac hmOut64)
    obtain ⟨wsBs, hWs1⟩ := sep_ex_l.mp hmWs
    obtain ⟨hwsLen, hWs2⟩ := sep_pure_l.mp hWs1
    let outHead := decodeBytesAux ox 32 ++ decodeBytesAux oy 32
    have hHeadLen : outHead.length = 64 := by simp [outHead, decodeBytesAux_length]
    have hOutAll : (Eq ((outHead ++ wsBs).At pout) ⋆
        Eq (sBs.At pscalar) ⋆ Eq (ptBs.At ppt) ⋆ R) m' := by
      have hsep := Mem.At_append_sep outHead wsBs pout (by rw [hHeadLen, hwsLen]; decide)
      rw [hHeadLen] at hsep
      have hcomb' : ((Eq (outHead.At pout) ⋆ Eq (wsBs.At (pout + 64#64))) ⋆
          (Eq (sBs.At pscalar) ⋆ Eq (ptBs.At ppt) ⋆ R)) m' := sep_ac hWs2
      rw [← hsep] at hcomb'; exact sep_ac hcomb'
    t_wp_unfold
    refine hk 1#64 (outHead ++ wsBs) m' (by rw [List.length_append, hHeadLen, hwsLen, ho768])
      (Or.inr rfl) ⟨fun _ => ⟨hs32, hp64, ho768, hxLt, hyLt⟩, fun _ => rfl⟩
      (fun _ => by
        rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]; rfl)
      (fun h => absurd h (by decide)) hOutAll

/-! ## 6. Parametric `Func.Wf` & Closed `p256EccMod_ok : ModuleOk p256EccEnv p256EccMod` -/

theorem p256FeSqrN_wf : Func.Wf p256FeSqrN := by t_wf_reify
theorem p256FeInv_wf : Func.Wf p256FeInv := by t_wf_reify
theorem p256PointNeg_wf : Func.Wf p256PointNeg := by t_wf_reify
theorem p256PointDouble_wf : Func.Wf p256PointDouble := by t_wf_reify
theorem p256PointAdd_wf : Func.Wf p256PointAdd := by t_wf_reify
theorem p256Scalarmult_wf : Func.Wf p256Scalarmult := by t_wf_reify
theorem p256ScalarmultBytes_wf : Func.Wf p256ScalarmultBytes := by t_wf_reify

theorem p256EccMod_checkAcyclic : p256EccMod.checkAcyclic = true := by rfl

/-- Closed module soundness for all 13 functions of `p256EccMod` linking merged `P256ADX` and
`P256AddSub` proofs directly (`<= std3`). -/
theorem p256EccMod_ok : ModuleOk p256EccEnv p256EccMod := by
  refine Module.moduleOk_of_checkAcyclic p256EccMod_checkAcyclic ?_ ?_
  · intro fn hmem
    simp only [p256EccMod, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p256Mul_wf
    · exact p256Sqr_wf
    · exact p256Add_wf
    · exact p256Sub_wf
    · exact p256Opp_wf
    · exact p256Selectznz_wf
    · exact p256FeSqrN_wf
    · exact p256FeInv_wf
    · exact p256PointNeg_wf
    · exact p256PointDouble_wf
    · exact p256PointAdd_wf
    · exact p256Scalarmult_wf
    · exact p256ScalarmultBytes_wf
  · intro fn hmem
    simp only [p256EccMod, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p256_mul_correct p256EccEnv
    · exact p256_sqr_correct p256EccEnv
    · exact p256_add_ecc_correct p256EccEnv
    · exact p256_sub_correct p256EccEnv
    · exact p256_opp_correct p256EccEnv
    · exact p256_selectznz_correct p256EccEnv
    · exact p256FeSqrN_correct p256EccEnv (fun _ _ _ _ h => h)
    · exact p256FeInv_correct p256EccEnv (fun _ _ _ _ h => h)
        (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    · exact p256PointNeg_correct p256EccEnv (fun _ _ _ _ h => h)
    · exact p256PointDouble_correct p256EccEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
        (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    · exact p256PointAdd_correct p256EccEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
        (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    · exact p256Scalarmult_correct p256EccEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
        (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    · exact p256ScalarmultBytes_correct p256EccEnv (fun _ _ _ _ h => h)

/-! ## 7. Static DOIT Audit & Semantic `Func.IsCT` (`ObsSem.ct`) Noninterference -/

/-- Static syntactic audit: all 13 functions in `p256EccMod` execute zero variable-latency
divisions/modulos or floating-point instructions. -/
theorem p256EccMod_doitSafe : p256EccMod.fns.all fnIsDoitSafe = true := by t_kernel_rfl
theorem p256FeInv_doitSafe : funcIsDoitSafe p256FeInv = true := by t_kernel_rfl
theorem p256PointDouble_doitSafe : funcIsDoitSafe p256PointDouble = true := by t_kernel_rfl
theorem p256PointAdd_doitSafe : funcIsDoitSafe p256PointAdd = true := by t_kernel_rfl
theorem p256Scalarmult_doitSafe : funcIsDoitSafe p256Scalarmult = true := by t_kernel_rfl

section CtSteps
variable {Γ : WpEnvG LeakTrace} {rs : List Ty} {Q : PostG LeakTrace rs}
  {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}

private theorem eccLoad4K_ct {p : BitVec 64} {R : Mem 64 → Prop}
    {k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val (ContG LeakTrace) rs}
    (hm : (feAny p ⋆ R) m)
    (hk : ∀ x0 x1 x2 x3, wpGen ObsSem.ct Γ Q X (k x0 x1 x2 x3) m (tr ++ eccLoad4Leak p)) :
    wpGen ObsSem.ct Γ Q X (load4K p k) m tr := by
  obtain ⟨xs, hxs, hm'⟩ := feAny_elim hm
  obtain ⟨x0, x1, x2, x3, rfl⟩ := list4_bv_eq hxs
  unfold load4K
  simp only [wpGen, Op.wp, OpCode.wp, ObsSem.ct, OpCode.isDoitSafe, Ty.hasFloat,
    Bool.not_false, Bool.false_eq_true, ↓reduceIte, vals, Arg.val, lift2]
  refine ⟨x0, by simpa using loadVal_array64 (i := 0) (by simp) hm', trivial,
    x1, by simpa using loadVal_array64 (i := 1) (by simp) hm', trivial,
    x2, by simpa using loadVal_array64 (i := 2) (by simp) hm', trivial,
    x3, by simpa using loadVal_array64 (i := 3) (by simp) hm', ?_⟩
  change wpGen ObsSem.ct Γ Q X (k x0 x1 x2 x3) m _
  simpa [eccLoad4Leak, List.append_assoc] using hk x0 x1 x2 x3

private theorem eccStore4K_ct {p x0 x1 x2 x3 : BitVec 64} {R : Mem 64 → Prop}
    {k : Expr Val (ContG LeakTrace) rs} (hm : (feAny p ⋆ R) m)
    (hk : ∀ m', (feAny p ⋆ R) m' → wpGen ObsSem.ct Γ Q X k m' (tr ++ eccStore4Leak p)) :
    wpGen ObsSem.ct Γ Q X (store4K p x0 x1 x2 x3 k) m tr := by
  obtain ⟨old, hold, hm'⟩ := feAny_elim hm; obtain ⟨o0, o1, o2, o3, rfl⟩ := list4_bv_eq hold
  unfold store4K
  simp only [wpGen, Op.wp, OpCode.wp, ObsSem.ct, OpCode.isDoitSafe, Ty.hasFloat,
    Bool.not_false, Bool.false_eq_true, ↓reduceIte, vals, lift2, Arg.val]
  obtain ⟨h0, hm'⟩ := store_array64 x0 (i := 0) (by simp) hm'
  rw [show p + BitVec.ofNat 64 (8 * 0) = p by simp] at h0 hm'
  obtain ⟨h1, hm'⟩ := store_array64 x1 (i := 1) (by simp) hm'
  obtain ⟨h2, hm'⟩ := store_array64 x2 (i := 2) (by simp) hm'
  obtain ⟨h3, hm'⟩ := store_array64 x3 (i := 3) (by simp) hm'
  simp only [List.set, show BitVec.ofNat 64 (8 * 1) = 8#64 from rfl,
    show BitVec.ofNat 64 (8 * 2) = 16#64 from rfl,
    show BitVec.ofNat 64 (8 * 3) = 24#64 from rfl] at h1 h2 h3 hm'
  refine ⟨h0, trivial, h1, trivial, h2, trivial, h3, ?_⟩
  change wpGen ObsSem.ct Γ Q X k _ _
  simpa [eccStore4Leak, List.append_assoc] using hk _ (feAny_intro rfl hm')

private theorem eccStoreConst4K_ct {p c0 c1 c2 c3 : BitVec 64} {R : Mem 64 → Prop}
    {k : Expr Val (ContG LeakTrace) rs} (hm : (feAny p ⋆ R) m)
    (hk : ∀ m', (feAny p ⋆ R) m' → wpGen ObsSem.ct Γ Q X k m' (tr ++ eccStore4Leak p)) :
    wpGen ObsSem.ct Γ Q X (storeConst4K p c0 c1 c2 c3 k) m tr := by
  obtain ⟨old, hold, hm'⟩ := feAny_elim hm; obtain ⟨o0, o1, o2, o3, rfl⟩ := list4_bv_eq hold
  unfold storeConst4K
  simp only [wpGen, Op.wp, OpCode.wp, ObsSem.ct, OpCode.isDoitSafe, Ty.hasFloat,
    Bool.not_false, Bool.false_eq_true, ↓reduceIte, vals, lift2, Arg.val]
  obtain ⟨h0, hm'⟩ := store_array64 c0 (i := 0) (by simp) hm'
  rw [show p + BitVec.ofNat 64 (8 * 0) = p by simp] at h0 hm'
  obtain ⟨h1, hm'⟩ := store_array64 c1 (i := 1) (by simp) hm'
  obtain ⟨h2, hm'⟩ := store_array64 c2 (i := 2) (by simp) hm'
  obtain ⟨h3, hm'⟩ := store_array64 c3 (i := 3) (by simp) hm'
  simp only [List.set, show BitVec.ofNat 64 (8 * 1) = 8#64 from rfl,
    show BitVec.ofNat 64 (8 * 2) = 16#64 from rfl,
    show BitVec.ofNat 64 (8 * 3) = 24#64 from rfl] at h1 h2 h3 hm'
  refine ⟨h0, trivial, h1, trivial, h2, trivial, h3, ?_⟩
  change wpGen ObsSem.ct Γ Q X k _ _
  simpa [eccStore4Leak, List.append_assoc] using hk _ (feAny_intro rfl hm')

private theorem eccCopy4K_ct {dst src : BitVec 64} {R : Mem 64 → Prop}
    {k : Expr Val (ContG LeakTrace) rs} (hm : (feAny dst ⋆ feAny src ⋆ R) m)
    (hk : ∀ m', (feAny dst ⋆ feAny src ⋆ R) m' →
      wpGen ObsSem.ct Γ Q X k m' (tr ++ eccCopy4Leak dst src)) :
    wpGen ObsSem.ct Γ Q X (copy4K dst src k) m tr := by
  unfold copy4K
  refine eccLoad4K_ct (R := feAny dst ⋆ R) (sep_ac hm) fun _ _ _ _ =>
    eccStore4K_ct (R := feAny src ⋆ R) (sep_ac hm) fun m' hm' => ?_
  simpa [eccCopy4Leak, List.append_assoc] using hk m' (sep_ac hm')

private theorem eccIsZero4K_ct {p : BitVec 64} {R : Mem 64 → Prop}
    {k : BitVec 64 → Expr Val (ContG LeakTrace) rs} (hm : (feAny p ⋆ R) m)
    (hk : ∀ v, wpGen ObsSem.ct Γ Q X (k v) m (tr ++ eccLoad4Leak p)) :
    wpGen ObsSem.ct Γ Q X (isZero4K p k) m tr := by
  unfold isZero4K
  refine eccLoad4K_ct hm fun _ _ _ _ => ?_
  simp only [wpGen, Op.wp, OpCode.wp, ObsSem.ct, OpCode.isDoitSafe, Ty.hasFloat,
    Bool.not_false, Bool.false_eq_true, ↓reduceIte]
  exact ⟨trivial, trivial, trivial, trivial, trivial, hk _⟩

private theorem ct_add_step (a b : BitVec 64)
    (k : (BitVec 64 × Unit) → Expr Val (ContG LeakTrace) rs)
    (hk : wpGen ObsSem.ct Γ Q X (k (a + b, ())) m tr) :
    wpGen ObsSem.ct Γ Q X (.let_ (Op.mk (.add i64) (.var a, .imm b, ())) k) m tr := ⟨rfl, hk⟩

private theorem ct_sub_step (a b : BitVec 64)
    (k : (BitVec 64 × Unit) → Expr Val (ContG LeakTrace) rs)
    (hk : wpGen ObsSem.ct Γ Q X (k (a - b, ())) m tr) :
    wpGen ObsSem.ct Γ Q X (.let_ (Op.mk (.sub i64) (.var a, .imm b, ())) k) m tr := ⟨rfl, hk⟩

private theorem ct_and_step (a b : BitVec 64)
    (k : (BitVec 64 × Unit) → Expr Val (ContG LeakTrace) rs)
    (hk : wpGen ObsSem.ct Γ Q X (k (a &&& b, ())) m tr) :
    wpGen ObsSem.ct Γ Q X (.let_ (Op.mk (.and i64) (.var a, .var b, ())) k) m tr := ⟨rfl, hk⟩

private theorem ct_cnel_step (a b : BitVec 64)
    (k : (Bool × Unit) → Expr Val (ContG LeakTrace) rs)
    (hk : wpGen ObsSem.ct Γ Q X (k (decide (a ≠ b), ())) m tr) :
    wpGen ObsSem.ct Γ Q X (.let_ (Op.mk (OpCode.ne i64) (.var a, .imm b, ())) k) m tr := by
  refine ⟨rfl, ?_⟩
  by_cases h : a = b <;> simpa [OpCode.wp, liftCmp, CmpOp.ne, CmpOp.evalBits, i64, h] using hk

private theorem ct_offsetK_step (base off : BitVec 64)
    (k : BitVec 64 → Expr Val (ContG LeakTrace) rs)
    (hk : wpGen ObsSem.ct Γ Q X (k (base + off)) m tr) :
    wpGen ObsSem.ct Γ Q X (offsetK base off k) m tr := by
  unfold offsetK
  by_cases h0 : (off == 0#64) = true
  · have heq : off = 0#64 := beq_iff_eq.mp h0; rw [ite_eq_left h0]; simpa [heq] using hk
  · rw [ite_eq_right h0]; exact ct_add_step base off (fun (p, ()) => k p) hk

private theorem eccIsZero8K_ct {p : BitVec 64} {R : Mem 64 → Prop}
    {k : BitVec 64 → Expr Val (ContG LeakTrace) rs} (hm : (affAny p ⋆ R) m)
    (hk : ∀ v, wpGen ObsSem.ct Γ Q X (k v) m (tr ++ eccLoad4Leak p ++ eccLoad4Leak (p + 32#64))) :
    wpGen ObsSem.ct Γ Q X (isZero8K p k) m tr := by
  unfold isZero8K
  refine eccLoad4K_ct (R := feAny (p + 32#64) ⋆ R) (by framecalc) fun _ _ _ _ => ?_
  refine ct_offsetK_step p 32#64 _ <|
    eccLoad4K_ct (R := feAny p ⋆ R) (by framecalc) fun _ _ _ _ => ?_
  simp only [wpGen, Op.wp, OpCode.wp, ObsSem.ct, OpCode.isDoitSafe, Ty.hasFloat,
    Bool.not_false, Bool.false_eq_true, ↓reduceIte]
  exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, hk _⟩

private theorem eccExtractBit4K_ct (k0 k1 k2 k3 bitIdx : BitVec 64)
    {k : BitVec 64 → Expr Val (ContG LeakTrace) rs}
    (hk : ∀ b, wpGen ObsSem.ct Γ Q X (k b) m tr) :
    wpGen ObsSem.ct Γ Q X (extractBit4K k0 k1 k2 k3 bitIdx k) m tr := by
  unfold extractBit4K
  simp only [wpGen, Op.wp, OpCode.wp, ObsSem.ct, OpCode.isDoitSafe, Ty.hasFloat,
    Bool.not_false, Bool.false_eq_true, ↓reduceIte]
  exact ⟨trivial, trivial, trivial, trivial, trivial,
    trivial, trivial, trivial, trivial, trivial, hk _⟩

private theorem wpGen_ct_loop_break {brkTs lpTs : List Ty}
    {outerBodies : Tup (ContG LeakTrace) [brkTs] → Blocks Val (ContG LeakTrace) rs [brkTs]}
    {innerBodies : Tup (ContG LeakTrace) [brkTs] → Tup (ContG LeakTrace) [lpTs] →
      Blocks Val (ContG LeakTrace) rs [lpTs]}
    {innerEntry : Tup (ContG LeakTrace) [brkTs] → Tup (ContG LeakTrace) [lpTs] →
      Expr Val (ContG LeakTrace) rs}
    (BrkPost : Tup Val brkTs → Mem 64 → LeakTrace → Prop)
    (Inv : Nat → Tup Val lpTs → Mem 64 → LeakTrace → Prop)
    (hafter : ∀ (B : ContG LeakTrace brkTs) xs m w, BrkPost xs m w →
      wpGen ObsSem.ct Γ Q X (Blocks.get (outerBodies (B, ())) .here xs) m w)
    (hbody : ∀ (B : ContG LeakTrace brkTs) (L : ContG LeakTrace lpTs) n xs m w,
      (∀ r m' w', BrkPost r m' w' → B r m' w') →
      (∀ n' ys m' w', n' < n → Inv n' ys m' w' → L ys m' w') →
      Inv n xs m w →
      wpGen ObsSem.ct Γ Q X (Blocks.get (innerBodies (B, ()) (L, ())) .here xs) m w)
    (hentry : ∀ (B : ContG LeakTrace brkTs) (L : ContG LeakTrace lpTs),
      (∀ r m' w', BrkPost r m' w' → B r m' w') →
      (∀ n xs m' w', Inv n xs m' w' → L xs m' w') →
      wpGen ObsSem.ct Γ Q X (innerEntry (B, ()) (L, ())) m tr) :
    wpGen ObsSem.ct Γ Q X (.group (sig := [brkTs]) outerBodies
      (fun oJs => .group (sig := [lpTs]) (innerBodies oJs) (innerEntry oJs))) m tr := by
  simp only [wpGen]
  intro oJs ho; rcases oJs with ⟨B, ⟨⟩⟩
  cases hbo : outerBodies (B, ()) with
  | cons ob obs =>
    rw [hbo] at ho
    have hB : ∀ xs m' w', BrkPost xs m' w' → B xs m' w' := fun xs m' w' hp =>
      ho.1 xs m' w' (by simpa [hbo] using hafter B xs m' w' hp)
    intro iJs hi; rcases iJs with ⟨L, ⟨⟩⟩
    cases hbi : innerBodies (B, ()) (L, ()) with
    | cons ib ibs =>
      rw [hbi] at hi
      have hL : ∀ n xs m' w', Inv n xs m' w' → L xs m' w' := by
        intro n; induction n using Nat.strongRecOn with
        | _ n ih =>
          intro xs m' w' hinv
          exact hi.1 xs m' w' (by
            simpa [hbi] using hbody B L n xs m' w' hB
              (fun n' ys m'' w'' h => ih n' h ys m'' w'') hinv)
      exact hentry B L hB hL

private theorem ct_void_call {as : List Ty} {l : LeakTrace} {f : Sym} {args : Tup (Arg Val) as}
    {P : Mem 64 → Prop} {k : Expr Val (ContG LeakTrace) rs}
    (hc : Γ.call f as [] (vals args) m (tr ++ [.call f])
      (fun _ m' tr' => P m' ∧ tr' = tr ++ (.call f :: l)) (fun _ _ _ _ _ => False))
    (hk : ∀ m', P m' → wpGen ObsSem.ct Γ Q X k m' (tr ++ (.call f :: l))) :
    wpGen ObsSem.ct Γ Q X (.call (bs := []) f args fun _ => k) m tr :=
  ⟨fun _ m' tr' => P m' ∧ tr' = tr ++ (.call f :: l), fun _ _ _ _ _ => False, hc,
    fun _ m' _ ⟨hm', htr⟩ => htr ▸ hk m' hm', fun _ _ _ _ _ hx => nomatch hx⟩

private theorem callCtBinDisj {f : Sym}
    (hf : ∀ args m tr Q X, feBinCtSpec args m tr Q X → Γ.call f [i64, i64, i64] [] args m tr Q X)
    {out pa pb : BitVec 64} {R : Mem 64 → Prop} {k : Expr Val (ContG LeakTrace) rs}
    (hm : (feAny out ⋆ feAny pa ⋆ feAny pb ⋆ R) m)
    (hk : ∀ m', (feAny out ⋆ feAny pa ⋆ feAny pb ⋆ R) m' →
      wpGen ObsSem.ct Γ Q X k m' (tr ++ eccCall3Leak f out pa pb)) :
    wpGen ObsSem.ct Γ Q X (callVoid3K f out pa pb k) m tr :=
  ct_void_call (hf _ m _ _ _ (Or.inl ⟨R, hm, fun _ h => ⟨h, by simp [List.append_assoc]⟩⟩)) hk

private theorem callCtBinAliasA {f : Sym}
    (hf : ∀ args m tr Q X, feBinCtSpec args m tr Q X → Γ.call f [i64, i64, i64] [] args m tr Q X)
    {pa pb : BitVec 64} {R : Mem 64 → Prop} {k : Expr Val (ContG LeakTrace) rs}
    (hm : (feAny pa ⋆ feAny pb ⋆ R) m)
    (hk : ∀ m', (feAny pa ⋆ feAny pb ⋆ R) m' →
      wpGen ObsSem.ct Γ Q X k m' (tr ++ eccCall3Leak f pa pa pb)) :
    wpGen ObsSem.ct Γ Q X (callVoid3K f pa pa pb k) m tr :=
  ct_void_call (hf _ m _ _ _ (Or.inr <| Or.inl ⟨rfl, R, hm,
    fun _ h => ⟨h, by simp [List.append_assoc]⟩⟩)) hk

private theorem callCtBinAliasB {f : Sym}
    (hf : ∀ args m tr Q X, feBinCtSpec args m tr Q X → Γ.call f [i64, i64, i64] [] args m tr Q X)
    {pa pb : BitVec 64} {R : Mem 64 → Prop} {k : Expr Val (ContG LeakTrace) rs}
    (hm : (feAny pa ⋆ feAny pb ⋆ R) m)
    (hk : ∀ m', (feAny pa ⋆ feAny pb ⋆ R) m' →
      wpGen ObsSem.ct Γ Q X k m' (tr ++ eccCall3Leak f pb pa pb)) :
    wpGen ObsSem.ct Γ Q X (callVoid3K f pb pa pb k) m tr :=
  ct_void_call (hf _ m _ _ _ (Or.inr <| Or.inr <| Or.inl ⟨rfl, R, hm,
    fun _ h => ⟨h, by simp [List.append_assoc]⟩⟩)) hk

private theorem callCtBinAliasAB {f : Sym}
    (hf : ∀ args m tr Q X, feBinCtSpec args m tr Q X → Γ.call f [i64, i64, i64] [] args m tr Q X)
    {pa : BitVec 64} {R : Mem 64 → Prop} {k : Expr Val (ContG LeakTrace) rs}
    (hm : (feAny pa ⋆ R) m)
    (hk : ∀ m', (feAny pa ⋆ R) m' →
      wpGen ObsSem.ct Γ Q X k m' (tr ++ eccCall3Leak f pa pa pa)) :
    wpGen ObsSem.ct Γ Q X (callVoid3K f pa pa pa k) m tr :=
  ct_void_call (hf _ m _ _ _ (Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, R, hm,
    fun _ h => ⟨h, by simp [List.append_assoc]⟩⟩)) hk

private theorem callCtBinSameIn {f : Sym}
    (hf : ∀ args m tr Q X, feBinCtSpec args m tr Q X → Γ.call f [i64, i64, i64] [] args m tr Q X)
    {out pa : BitVec 64} {R : Mem 64 → Prop} {k : Expr Val (ContG LeakTrace) rs}
    (hm : (feAny out ⋆ feAny pa ⋆ R) m)
    (hk : ∀ m', (feAny out ⋆ feAny pa ⋆ R) m' →
      wpGen ObsSem.ct Γ Q X k m' (tr ++ eccCall3Leak f out pa pa)) :
    wpGen ObsSem.ct Γ Q X (callVoid3K f out pa pa k) m tr :=
  ct_void_call (hf _ m _ _ _ (Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨rfl, R, hm,
    fun _ h => ⟨h, by simp [List.append_assoc]⟩⟩)) hk

private theorem callCtUnDisj {f : Sym}
    (hf : ∀ args m tr Q X, feUnCtSpec args m tr Q X → Γ.call f [i64, i64] [] args m tr Q X)
    {out pa : BitVec 64} {R : Mem 64 → Prop} {k : Expr Val (ContG LeakTrace) rs}
    (hm : (feAny out ⋆ feAny pa ⋆ R) m)
    (hk : ∀ m', (feAny out ⋆ feAny pa ⋆ R) m' →
      wpGen ObsSem.ct Γ Q X k m' (tr ++ eccCall2Leak f out pa)) :
    wpGen ObsSem.ct Γ Q X (callVoid2K f out pa k) m tr :=
  ct_void_call (hf _ m _ _ _ (Or.inl ⟨R, hm, fun _ h => ⟨h, by simp [List.append_assoc]⟩⟩)) hk

private theorem callCtUnAlias {f : Sym}
    (hf : ∀ args m tr Q X, feUnCtSpec args m tr Q X → Γ.call f [i64, i64] [] args m tr Q X)
    {pa : BitVec 64} {R : Mem 64 → Prop} {k : Expr Val (ContG LeakTrace) rs}
    (hm : (feAny pa ⋆ R) m)
    (hk : ∀ m', (feAny pa ⋆ R) m' →
      wpGen ObsSem.ct Γ Q X k m' (tr ++ eccCall2Leak f pa pa)) :
    wpGen ObsSem.ct Γ Q X (callVoid2K f pa pa k) m tr :=
  ct_void_call (hf _ m _ _ _ (Or.inr ⟨rfl, R, hm,
    fun _ h => ⟨h, by simp [List.append_assoc]⟩⟩)) hk

private theorem callCtSelDisj
    (hSel : ∀ args m tr Q X, feSelCtSpec args m tr Q X →
      Γ.call "p256_selectznz" [i64, i64, i64, i64] [] args m tr Q X)
    {out cond pa pb : BitVec 64} {R : Mem 64 → Prop} {k : Expr Val (ContG LeakTrace) rs}
    (hm : (feAny out ⋆ feAny pa ⋆ feAny pb ⋆ R) m)
    (hk : ∀ m', (feAny out ⋆ feAny pa ⋆ feAny pb ⋆ R) m' →
      wpGen ObsSem.ct Γ Q X k m' (tr ++ eccCallSelLeak out pa pb)) :
    wpGen ObsSem.ct Γ Q X (callVoid4K "p256_selectznz" out cond pa pb k) m tr :=
  ct_void_call (hSel _ m _ _ _ (Or.inl ⟨R, hm, fun _ h => ⟨h, by simp [List.append_assoc]⟩⟩)) hk

private theorem callCtSelAliasA
    (hSel : ∀ args m tr Q X, feSelCtSpec args m tr Q X →
      Γ.call "p256_selectznz" [i64, i64, i64, i64] [] args m tr Q X)
    {cond pa pb : BitVec 64} {R : Mem 64 → Prop} {k : Expr Val (ContG LeakTrace) rs}
    (hm : (feAny pa ⋆ feAny pb ⋆ R) m)
    (hk : ∀ m', (feAny pa ⋆ feAny pb ⋆ R) m' →
      wpGen ObsSem.ct Γ Q X k m' (tr ++ eccCallSelLeak pa pa pb)) :
    wpGen ObsSem.ct Γ Q X (callVoid4K "p256_selectznz" pa cond pa pb k) m tr :=
  ct_void_call (hSel _ m _ _ _ (Or.inr <| Or.inl ⟨rfl, R, hm,
    fun _ h => ⟨h, by simp [List.append_assoc]⟩⟩)) hk

private theorem pointSelectK_ct_disj
    (hSel : ∀ args m tr Q X, feSelCtSpec args m tr Q X →
      Γ.call "p256_selectznz" [i64, i64, i64, i64] [] args m tr Q X)
    {out cond pa pb : BitVec 64} {R : Mem 64 → Prop} {k : Expr Val (ContG LeakTrace) rs}
    (hm : (jacAny out ⋆ jacAny pa ⋆ jacAny pb ⋆ R) m)
    (hk : ∀ m', (jacAny out ⋆ jacAny pa ⋆ jacAny pb ⋆ R) m' →
      wpGen ObsSem.ct Γ Q X k m' (tr ++ eccPointSelLeak out pa pb)) :
    wpGen ObsSem.ct Γ Q X (pointSelectK out cond pa pb k) m tr := by
  unfold pointSelectK
  refine callCtSelDisj hSel (by framecalc) fun _ hm => ?_
  refine ct_offsetK_step out 32#64 _ <| ct_offsetK_step pa 32#64 _ <| ct_offsetK_step pb 32#64 _ ?_
  refine callCtSelDisj hSel (by framecalc) fun _ hm => ?_
  refine ct_offsetK_step out 64#64 _ <| ct_offsetK_step pa 64#64 _ <| ct_offsetK_step pb 64#64 _ ?_
  refine callCtSelDisj hSel (by framecalc) fun m' hm' => ?_
  simpa [eccPointSelLeak, List.append_assoc] using hk m' (by framecalc)

private theorem pointSelectK_ct_aliasA
    (hSel : ∀ args m tr Q X, feSelCtSpec args m tr Q X →
      Γ.call "p256_selectznz" [i64, i64, i64, i64] [] args m tr Q X)
    {cond pa pb : BitVec 64} {R : Mem 64 → Prop} {k : Expr Val (ContG LeakTrace) rs}
    (hm : (jacAny pa ⋆ jacAny pb ⋆ R) m)
    (hk : ∀ m', (jacAny pa ⋆ jacAny pb ⋆ R) m' →
      wpGen ObsSem.ct Γ Q X k m' (tr ++ eccPointSelLeak pa pa pb)) :
    wpGen ObsSem.ct Γ Q X (pointSelectK pa cond pa pb k) m tr := by
  unfold pointSelectK
  refine callCtSelAliasA hSel (by framecalc) fun _ hm => ?_
  refine ct_offsetK_step pa 32#64 _ <| ct_offsetK_step pa 32#64 _ <| ct_offsetK_step pb 32#64 _ ?_
  refine callCtSelAliasA hSel (by framecalc) fun _ hm => ?_
  refine ct_offsetK_step pa 64#64 _ <| ct_offsetK_step pa 64#64 _ <| ct_offsetK_step pb 64#64 _ ?_
  refine callCtSelAliasA hSel (by framecalc) fun m' hm' => ?_
  simpa [eccPointSelLeak, List.append_assoc] using hk m' (by framecalc)

private theorem callCtFeSqrN
    (hSqrN : ∀ args m tr Q X, feSqrNCtSpec args m tr Q X →
      Γ.call "p256_fe_sqr_n" [i64, i64] [] args m tr Q X)
    {px n : BitVec 64} {R : Mem 64 → Prop} {k : Expr Val (ContG LeakTrace) rs}
    (hn : 1 ≤ n.toNat) (hm : (feAny px ⋆ R) m)
    (hk : ∀ m', (feAny px ⋆ R) m' →
      wpGen ObsSem.ct Γ Q X k m' (tr ++ feSqrNCallLeak px n.toNat)) :
    wpGen ObsSem.ct Γ Q X (callVoid2ImmK "p256_fe_sqr_n" px n k) m tr :=
  ct_void_call (hSqrN _ m _ _ _ ⟨hn, R, hm, fun _ h => ⟨h, by simp [List.append_assoc]⟩⟩) hk

end CtSteps

/-- `ObsSem.ct` contract for `p256_fe_sqr_n(px, n)` (`n` public, limbs secret). -/
theorem p256FeSqrN_ct_ok :
    ∀ args m tr Q X, feSqrNCtSpec args m tr Q X →
      p256FeSqrN.wpGen ObsSem.ct p256EccCtEnv args m tr Q X := by
  rintro ⟨px, n, ⟨⟩⟩ m tr Q X ⟨hn, R, hm, hk⟩
  dsimp only [Func.wpGen, p256FeSqrN]
  refine wpGen_ct_loop_break
    (BrkPost := fun _ m' tr' => (feAny px ⋆ R) m' ∧ tr' = tr ++ feSqrNBodyLeak px n.toNat)
    (Inv := fun r (cnt, ()) m' tr' =>
      r = cnt.toNat ∧ 1 ≤ cnt.toNat ∧ (feAny px ⋆ R) m' ∧
      tr' ++ feSqrNBodyLeak px cnt.toNat = tr ++ feSqrNBodyLeak px n.toNat)
    ?_ ?_ ?_
  · rintro _ ⟨⟩ m' tr' ⟨hm', rfl⟩; exact hk m' hm'
  · rintro B L _ ⟨cnt, ⟨⟩⟩ m' tr' hB hL ⟨rfl, hcnt, hm', htr⟩
    dsimp only [Blocks.get]
    refine callCtUnAlias (fun _ _ _ _ _ h => h) hm' fun m1 hm1 => ?_
    refine ct_sub_step cnt 1#64 _ <| ct_cnel_step (cnt - 1#64) 0#64 _ ⟨fun hne => ?_, fun hze => ?_⟩
    · have ⟨hpos, hge2⟩ := bv_sub1_pos hcnt (of_decide_eq_true hne)
      have hstep : feSqrNBodyLeak px cnt.toNat =
          eccCall2Leak "p256_sqr" px px ++ [.branch true] ++ feSqrNBodyLeak px (cnt.toNat - 1) := by
        obtain ⟨k, hkEq⟩ : ∃ k, cnt.toNat = k + 2 := ⟨cnt.toNat - 2, by omega⟩; rw [hkEq]; rfl
      rw [hne]
      exact hL (cnt - 1#64).toNat (cnt - 1#64, ()) m1 _ (by have := bv_sub1_toNat hcnt; omega)
        ⟨rfl, hpos, hm1, by rw [bv_sub1_toNat hcnt, ← htr, hstep]; simp only [List.append_assoc]⟩
    · have hcnt1 := bv_sub1_eq_one hcnt
        (Classical.not_not.mp (of_decide_eq_false (by simpa using hze)))
      have hstep : feSqrNBodyLeak px cnt.toNat =
          eccCall2Leak "p256_sqr" px px ++ [.branch false] := by
        rw [hcnt1]; rfl
      rw [hze]; exact hB () m1 _ ⟨hm1, by rw [← htr, hstep]; simp only [List.append_assoc]⟩
  · intro _ L _ hL
    exact hL n.toNat (n, ()) m tr ⟨rfl, hn, hm, rfl⟩

local macro "step_ct " e:term : tactic =>
  `(tactic| refine $e (fun _ _ _ _ _ h => h) (by framecalc) fun _ hm => ?_)
local macro "step_ct_sqrn " : tactic =>
  `(tactic| refine callCtFeSqrN (fun _ _ _ _ _ h => h) (by decide) (by framecalc) fun _ hm => ?_)

/-- Shared 31-step CT core for `p256_fe_inv(out, pa, ws)` up to the final multiply. -/
private theorem p256FeInv_ct_gen {m : Mem 64} {tr : LeakTrace} {Q : PostG LeakTrace []}
    {X : XPostG LeakTrace} {out pa ws : BitVec 64} {R : Mem 64 → Prop}
    (hm : (feAny pa ⋆ wsMem 6 ws ⋆ R) m)
    (hk : ∀ m', (feAny pa ⋆ wsMem 6 ws ⋆ R) m' →
      wpGen ObsSem.ct p256EccCtEnv Q X (callVoid3K "p256_mul" out (ws + 160#64) pa (.ret ())) m'
        (tr ++ feInvCoreLeak pa ws)) :
    p256FeInv.wpGen ObsSem.ct p256EccCtEnv (out, pa, ws, ()) m tr Q X := by
  dsimp only [Func.wpGen, p256FeInv]
  refine ct_offsetK_step ws 0#64 _ <| ct_offsetK_step ws 32#64 _ <| ct_offsetK_step ws 64#64 _ <|
    ct_offsetK_step ws 96#64 _ <| ct_offsetK_step ws 128#64 _ <| ct_offsetK_step ws 160#64 _ ?_
  rw [BitVec.add_zero]
  step_ct callCtUnDisj; step_ct callCtBinDisj
  step_hm eccCopy4K_ct; step_ct_sqrn; step_ct callCtBinDisj
  step_hm eccCopy4K_ct; step_ct_sqrn; step_ct callCtBinDisj
  step_hm eccCopy4K_ct; step_ct_sqrn; step_ct callCtBinDisj
  step_hm eccCopy4K_ct; step_ct_sqrn; step_ct callCtBinDisj
  step_hm eccCopy4K_ct; step_ct_sqrn; step_ct callCtBinAliasA
  step_ct_sqrn
  step_ct_sqrn; step_ct callCtBinAliasA; step_ct_sqrn; step_ct callCtBinAliasA
  step_ct_sqrn; step_ct callCtBinAliasA; step_ct_sqrn; step_ct callCtBinAliasA
  step_ct_sqrn; step_ct callCtBinAliasA; step_ct_sqrn; step_ct callCtBinAliasA
  refine callCtFeSqrN (fun _ _ _ _ _ h => h) (by decide) (by framecalc) fun m' hm' => ?_
  refine Eq.ndrec (motive := fun t => wpGen ObsSem.ct p256EccCtEnv Q X _ m' t)
    (hk m' (by framecalc)) ?_
  dsimp only [feInvCoreLeak]
  simp only [List.append_assoc,
    show (2#64 : BitVec 64).toNat = 2 from rfl, show (4#64 : BitVec 64).toNat = 4 from rfl,
    show (8#64 : BitVec 64).toNat = 8 from rfl, show (16#64 : BitVec 64).toNat = 16 from rfl,
    show (32#64 : BitVec 64).toNat = 32 from rfl, show (96#64 : BitVec 64).toNat = 96 from rfl]

/-- `ObsSem.ct` contract for `p256_fe_inv(out, pa, ws)`. -/
theorem p256FeInv_ct_ok :
    ∀ args m tr Q X, feInvCtSpec args m tr Q X →
      p256FeInv.wpGen ObsSem.ct p256EccCtEnv args m tr Q X := by
  rintro ⟨out, pa, ws, ⟨⟩⟩ m tr Q X (⟨R, hm, hk⟩ | ⟨rfl, R, hm, hk⟩)
  · refine p256FeInv_ct_gen (R := feAny out ⋆ R) (by framecalc) fun _ hm => ?_
    refine callCtBinDisj (fun _ _ _ _ _ h => h) (by framecalc) fun m' hm' => ?_
    dsimp only [wpGen]
    refine Eq.ndrec (motive := fun t => Q () m' t) (hk m' (by framecalc)) ?_
    dsimp only [feInvBodyLeak]; simp only [List.append_assoc]
  · refine p256FeInv_ct_gen hm fun _ hm => ?_
    refine callCtBinAliasB (fun _ _ _ _ _ h => h) (by framecalc) fun m' hm' => ?_
    dsimp only [wpGen]
    refine Eq.ndrec (motive := fun t => Q () m' t) (hk m' (by framecalc)) ?_
    dsimp only [feInvBodyLeak]; simp only [List.append_assoc]

/-- Shared 24-step CT core for `p256_point_double(out, pp, ws)` up to the final 3 copies. -/
private theorem p256PointDouble_ct_gen {m : Mem 64} {tr : LeakTrace} {Q : PostG LeakTrace []}
    {X : XPostG LeakTrace} {out pp ws : BitVec 64} {R : Mem 64 → Prop}
    (hm : (jacAny pp ⋆ wsMem 6 ws ⋆ R) m)
    (hk : ∀ m', (jacAny pp ⋆ wsMem 6 ws ⋆ R) m' →
      wpGen ObsSem.ct p256EccCtEnv Q X
        (copy4K out (ws + 64#64) <| offsetK out 32#64 fun outY =>
          copy4K outY (ws + 128#64) <| offsetK out 64#64 fun outZ =>
            copy4K outZ (ws + 160#64) (.ret ())) m'
        (tr ++ pointDoubleCoreLeak pp ws)) :
    p256PointDouble.wpGen ObsSem.ct p256EccCtEnv (out, pp, ws, ()) m tr Q X := by
  dsimp only [Func.wpGen, p256PointDouble]
  refine ct_offsetK_step pp 0#64 _ <| ct_offsetK_step pp 32#64 _ <| ct_offsetK_step pp 64#64 _ <|
    ct_offsetK_step ws 0#64 _ <| ct_offsetK_step ws 32#64 _ <| ct_offsetK_step ws 64#64 _ <|
    ct_offsetK_step ws 96#64 _ <| ct_offsetK_step ws 128#64 _ <| ct_offsetK_step ws 160#64 _ ?_
  rw [BitVec.add_zero, BitVec.add_zero]
  step_ct callCtUnDisj; step_ct callCtUnDisj; step_ct callCtBinDisj
  step_ct callCtBinDisj; step_ct callCtBinDisj; step_ct callCtBinDisj
  step_ct callCtBinSameIn; step_ct callCtBinAliasA; step_ct callCtBinSameIn
  step_ct callCtBinAliasAB; step_ct callCtBinSameIn; step_ct callCtUnDisj
  step_ct callCtBinAliasA; step_ct callCtBinDisj; step_ct callCtUnAlias
  step_ct callCtBinAliasA; step_ct callCtBinAliasA; step_ct callCtUnDisj
  step_ct callCtBinAliasAB; step_ct callCtBinAliasAB; step_ct callCtBinAliasAB
  step_ct callCtBinAliasA; step_ct callCtBinAliasB
  refine callCtBinAliasA (fun _ _ _ _ _ h => h) (by framecalc) fun m' hm' => ?_
  refine Eq.ndrec (motive := fun t => wpGen ObsSem.ct p256EccCtEnv Q X _ m' t)
    (hk m' (by framecalc)) ?_
  dsimp only [pointDoubleCoreLeak]; simp only [List.append_assoc]

/-- `ObsSem.ct` contract for `p256_point_double(out, pp, ws)` (disjoint and `out = pp`). -/
theorem p256PointDouble_ct_ok :
    ∀ args m tr Q X, pointDoubleCtSpec args m tr Q X →
      p256PointDouble.wpGen ObsSem.ct p256EccCtEnv args m tr Q X := by
  rintro ⟨out, pp, ws, ⟨⟩⟩ m tr Q X (⟨R, hm, hk⟩ | ⟨rfl, R, hm, hk⟩)
  · refine p256PointDouble_ct_gen (R := jacAny out ⋆ R) (by framecalc) fun _ hm => ?_
    step_hm eccCopy4K_ct
    refine ct_offsetK_step out 32#64 _ <| eccCopy4K_ct (by framecalc) fun _ hm => ?_
    refine ct_offsetK_step out 64#64 _ <| eccCopy4K_ct (by framecalc) fun m' hm' => ?_
    dsimp only [wpGen]
    refine Eq.ndrec (motive := fun t => Q () m' t) (hk m' (by framecalc)) ?_
    dsimp only [pointDoubleBodyLeak]; simp only [List.append_assoc]
  · refine p256PointDouble_ct_gen hm fun _ hm => ?_
    step_hm eccCopy4K_ct
    refine ct_offsetK_step out 32#64 _ <| eccCopy4K_ct (by framecalc) fun _ hm => ?_
    refine ct_offsetK_step out 64#64 _ <| eccCopy4K_ct (by framecalc) fun m' hm' => ?_
    dsimp only [wpGen]
    refine Eq.ndrec (motive := fun t => Q () m' t) (hk m' (by framecalc)) ?_
    dsimp only [pointDoubleBodyLeak]; simp only [List.append_assoc]

section CtEccCalls
variable {rs : List Ty} {Q : PostG LeakTrace rs} {X : XPostG LeakTrace}
  {m : Mem 64} {tr : LeakTrace} {R : Mem 64 → Prop} {k : Expr Val (ContG LeakTrace) rs}

private theorem callCtPointDoubleDisj {out pp ws : BitVec 64}
    (hm : (jacAny out ⋆ jacAny pp ⋆ wsMem 6 ws ⋆ R) m)
    (hk : ∀ m', (jacAny out ⋆ jacAny pp ⋆ wsMem 6 ws ⋆ R) m' →
      wpGen ObsSem.ct p256EccCtEnv Q X k m' (tr ++ pointDoubleCallLeak out pp ws)) :
    wpGen ObsSem.ct p256EccCtEnv Q X (callVoid3K "p256_point_double" out pp ws k) m tr :=
  ct_void_call (Or.inl ⟨R, hm, fun _ h => ⟨h, by simp [List.append_assoc]⟩⟩) hk

private theorem callCtPointDoubleAlias {pp ws : BitVec 64}
    (hm : (jacAny pp ⋆ wsMem 6 ws ⋆ R) m)
    (hk : ∀ m', (jacAny pp ⋆ wsMem 6 ws ⋆ R) m' →
      wpGen ObsSem.ct p256EccCtEnv Q X k m' (tr ++ pointDoubleCallLeak pp pp ws)) :
    wpGen ObsSem.ct p256EccCtEnv Q X (callVoid3K "p256_point_double" pp pp ws k) m tr :=
  ct_void_call (Or.inr ⟨rfl, R, hm, fun _ h => ⟨h, by simp [List.append_assoc]⟩⟩) hk

private theorem callCtPointAddDisj {out pp pq ws : BitVec 64}
    (hm : (jacAny out ⋆ jacAny pp ⋆ jacAny pq ⋆ wsMem 12 ws ⋆ R) m)
    (hk : ∀ m', (jacAny out ⋆ jacAny pp ⋆ jacAny pq ⋆ wsMem 12 ws ⋆ R) m' →
      wpGen ObsSem.ct p256EccCtEnv Q X k m' (tr ++ pointAddCallLeak out pp pq ws)) :
    wpGen ObsSem.ct p256EccCtEnv Q X (callVoid4K "p256_point_add" out pp pq ws k) m tr :=
  ct_void_call ⟨R, hm, fun _ h => ⟨h, by simp [List.append_assoc]⟩⟩ hk

private theorem callCtFeInvDisj {out pa ws : BitVec 64}
    (hm : (feAny out ⋆ feAny pa ⋆ wsMem 6 ws ⋆ R) m)
    (hk : ∀ m', (feAny out ⋆ feAny pa ⋆ wsMem 6 ws ⋆ R) m' →
      wpGen ObsSem.ct p256EccCtEnv Q X k m' (tr ++ feInvCallLeak out pa ws)) :
    wpGen ObsSem.ct p256EccCtEnv Q X (callVoid3K "p256_fe_inv" out pa ws k) m tr :=
  ct_void_call (Or.inl ⟨R, hm, fun _ h => ⟨h, by simp [List.append_assoc]⟩⟩) hk

end CtEccCalls

/-- `ObsSem.ct` contract for `p256_point_add(out, pp, pq, ws)`. -/
theorem p256PointAdd_ct_ok :
    ∀ args m tr Q X, pointAddCtSpec args m tr Q X →
      p256PointAdd.wpGen ObsSem.ct p256EccCtEnv args m tr Q X := by
  rintro ⟨out, pp, pq, ws, ⟨⟩⟩ m tr Q X ⟨R, hm, hk⟩
  dsimp only [Func.wpGen, p256PointAdd]
  refine ct_offsetK_step ws 288#64 _ ?_
  refine callCtPointDoubleDisj (R := jacAny (ws + 192#64) ⋆ jacAny out ⋆ jacAny pq ⋆ R)
    (by framecalc) fun _ hm => ?_
  refine ct_offsetK_step pp 0#64 _ <| ct_offsetK_step pp 32#64 _ <| ct_offsetK_step pp 64#64 _ <|
    ct_offsetK_step pq 0#64 _ <| ct_offsetK_step pq 32#64 _ <| ct_offsetK_step pq 64#64 _ <|
    ct_offsetK_step ws 0#64 _ <| ct_offsetK_step ws 32#64 _ <| ct_offsetK_step ws 64#64 _ <|
    ct_offsetK_step ws 96#64 _ <| ct_offsetK_step ws 128#64 _ <| ct_offsetK_step ws 160#64 _ <|
    ct_offsetK_step ws 192#64 _ <| ct_offsetK_step ws 224#64 _ <| ct_offsetK_step ws 256#64 _ ?_
  rw [BitVec.add_zero, BitVec.add_zero, BitVec.add_zero]
  step_ct callCtUnDisj; step_ct callCtUnDisj; step_ct callCtBinDisj
  step_ct callCtBinDisj; step_ct callCtBinAliasA; step_ct callCtBinDisj
  step_ct callCtBinAliasA; step_ct callCtBinDisj
  step_ct callCtBinDisj; step_ct callCtBinDisj
  refine eccIsZero4K_ct (by framecalc) fun _ => ?_
  refine eccIsZero4K_ct (by framecalc) fun _ => ?_
  refine ct_and_step _ _ _ ?_
  refine eccIsZero4K_ct (by framecalc) fun _ => ?_
  refine eccIsZero4K_ct (by framecalc) fun _ => ?_
  step_ct callCtUnDisj; step_ct callCtBinDisj; step_ct callCtBinAliasA
  step_ct callCtUnDisj; step_ct callCtBinDisj
  step_ct callCtBinAliasA; step_ct callCtBinAliasA; step_ct callCtBinAliasA
  step_ct callCtBinAliasB; step_ct callCtBinAliasA; step_ct callCtBinDisj
  step_ct callCtBinDisj
  refine callCtBinAliasA (fun _ _ _ _ _ h => h) (by framecalc) fun m28 hm => ?_
  have h224 : (ws + 192#64) + 32#64 = ws + 224#64 := by rw [BitVec.add_assoc]; rfl
  have h256 : (ws + 192#64) + 64#64 = ws + 256#64 := by rw [BitVec.add_assoc]; rfl
  have hmJ : (jacAny (ws + 192#64) ⋆ jacAny (ws + 288#64) ⋆ jacAny out ⋆ jacAny pp ⋆
      jacAny pq ⋆ wsMem 6 ws ⋆ R) m28 := by
    rw [jacAny_eq, h224, h256]; framecalc
  refine pointSelectK_ct_aliasA (fun _ _ _ _ _ h => h) (by framecalc using hmJ) fun _ hm => ?_
  refine pointSelectK_ct_aliasA (fun _ _ _ _ _ h => h) (by framecalc using hm) fun _ hm => ?_
  refine pointSelectK_ct_disj (fun _ _ _ _ _ h => h) (by framecalc using hm) fun m' hm' => ?_
  dsimp only [wpGen]
  refine Eq.ndrec (motive := fun t => Q () m' t) (hk m' (by framecalc using hm')) ?_
  dsimp only [pointAddBodyLeak]; simp only [List.append_assoc]

/-- Full DOIT constant-time contract (`Func.IsCT`) for `p256_scalarmult(out, pscalar, ppt, ws)`:
proves the entire 256-iteration scalar multiplication + Fermat inversion trace depends **only**
on the 4 public buffer addresses `(out, pscalar, ppt, ws)` and never on the secret scalar or
secret curve point! -/
theorem p256Scalarmult_isCT :
    Func.IsCT (Pub := P256ScalarmultPub) (Sec := P256ScalarmultSec)
      p256EccCtEnv p256Scalarmult
      (fun pub _ => (pub.out, pub.pscalar, pub.ppt, pub.ws, ()))
      (fun _ sec => sec.m)
      (fun pub sec =>
        sec.ks.length = 4 ∧
        (affAny pub.out ⋆ array64 pub.pscalar sec.ks ⋆ affAny pub.ppt ⋆
          wsMem 22 pub.ws ⋆ sec.R) sec.m)
      p256ScalarmultPubLeak := by
  rintro ⟨out, pscalar, ppt, ws⟩ ⟨ks, R, m⟩ tr₀ ⟨hks, hm⟩
  dsimp only at hks hm
  have hmFe : (feAny pscalar ⋆ (affAny out ⋆ affAny ppt ⋆ wsMem 22 ws ⋆ R)) m := by
    have h1 : (array64 pscalar ks ⋆ (affAny out ⋆ affAny ppt ⋆ wsMem 22 ws ⋆ R)) m := sep_ac hm
    exact feAny_intro hks h1
  clear hm
  dsimp only [Func.wpGen, p256Scalarmult]
  refine eccLoad4K_ct hmFe fun k0 k1 k2 k3 => ct_add_step ws 384#64 _ <| ct_add_step ws 480#64 _ <|
    ct_add_step ws 576#64 _ <| ct_add_step ws 672#64 _ ?_
  step_hm eccStoreConst4K_ct; step_ct callCtBinDisj
  refine ct_add_step (ws + 384#64) 32#64 _ <| ct_add_step ppt 32#64 _ ?_
  step_ct callCtBinDisj; refine eccIsZero8K_ct (by framecalc) fun _ => ?_
  refine eccStoreConst4K_ct (by framecalc) fun m4 hm => ?_
  have hws0 : (feAny ws ⋆ (feAny (ws + 32#64) ⋆ feAny (ws + 64#64) ⋆ feAny (ws + 96#64) ⋆
      feAny (ws + 128#64) ⋆ feAny (ws + 160#64) ⋆ jacAny (ws + 192#64) ⋆ jacAny (ws + 288#64) ⋆
      jacAny (ws + 384#64) ⋆ jacAny (ws + 480#64) ⋆ jacAny (ws + 576#64) ⋆
      feAny (ws + 672#64) ⋆ feAny pscalar ⋆ affAny out ⋆ affAny ppt ⋆ R)) m4 := by framecalc
  refine eccStoreConst4K_ct hws0 fun _ hm => ct_add_step (ws + 384#64) 64#64 _ ?_
  step_ct callCtSelDisj; step_hm eccStoreConst4K_ct
  refine ct_add_step (ws + 480#64) 32#64 _ <| eccStoreConst4K_ct (by framecalc) fun _ hm => ?_
  refine ct_add_step (ws + 480#64) 64#64 _ <|
    eccStoreConst4K_ct (by framecalc) fun mLoop hmLoop => ?_
  let FrameCt : Mem 64 → Prop := feAny (ws + 672#64) ⋆ feAny pscalar ⋆ affAny out ⋆ affAny ppt ⋆ R
  let trPre := tr₀ ++ eccLoad4Leak pscalar ++ eccStore4Leak (ws + 672#64) ++
    eccCall3Leak "p256_mul" (ws + 384#64) ppt (ws + 672#64) ++
    eccCall3Leak "p256_mul" (ws + 384#64 + 32#64) (ppt + 32#64) (ws + 672#64) ++
    eccLoad4Leak ppt ++ eccLoad4Leak (ppt + 32#64) ++ eccStore4Leak (ws + 672#64) ++
    eccStore4Leak ws ++ eccCallSelLeak (ws + 384#64 + 64#64) (ws + 672#64) ws ++
    eccStore4Leak (ws + 480#64) ++ eccStore4Leak (ws + 480#64 + 32#64) ++
    eccStore4Leak (ws + 480#64 + 64#64)
  refine wpGen_ct_loop_break
    (BrkPost := fun _ m' tr' =>
      (jacAny (ws + 480#64) ⋆ jacAny (ws + 384#64) ⋆ jacAny (ws + 576#64) ⋆
        wsMem 12 ws ⋆ FrameCt) m' ∧ tr' = trPre ++ scalarmultLoopLeak ws 256)
    (Inv := fun r (rem, ()) m' tr' =>
      r = rem.toNat ∧ 1 ≤ rem.toNat ∧ rem.toNat ≤ 256 ∧
      (jacAny (ws + 480#64) ⋆ jacAny (ws + 384#64) ⋆ jacAny (ws + 576#64) ⋆
        wsMem 12 ws ⋆ FrameCt) m' ∧
      tr' ++ scalarmultLoopLeak ws rem.toNat = trPre ++ scalarmultLoopLeak ws 256)
    ?_ ?_ ?_
  · rintro _ ⟨⟩ m' _ ⟨hmEpi, rfl⟩
    have hmInvIn : (feAny (ws + 576#64) ⋆ feAny (ws + 480#64 + 64#64) ⋆ wsMem 6 ws ⋆
        (wsMem 6 (ws + 192#64) ⋆ feAny (ws + 480#64) ⋆ feAny (ws + 480#64 + 32#64) ⋆
        feAny (ws + 576#64 + 32#64) ⋆ feAny (ws + 576#64 + 64#64) ⋆
        jacAny (ws + 384#64) ⋆ FrameCt)) m' := by
      rw [wsMem_12_split6] at hmEpi; framecalc
    refine callCtFeInvDisj hmInvIn fun _ hm =>
      ct_add_step (ws + 576#64) 32#64 _ <| ct_add_step (ws + 576#64) 64#64 _ ?_
    step_ct callCtUnDisj; step_ct callCtBinDisj
    step_ct callCtBinAliasB; step_ct callCtBinAliasB
    step_hm eccStoreConst4K_ct; step_ct callCtBinDisj
    refine ct_add_step out 32#64 _ <|
      callCtBinDisj (fun _ _ _ _ _ h => h) (by framecalc) fun _ _ => ?_
    dsimp only [wpGen, p256ScalarmultPubLeak, trPre]; simp only [List.append_assoc]
  · -- Loop body CT
    rintro B L _ ⟨rem, ⟨⟩⟩ mCur trCur hB hL ⟨rfl, hrem1, hrem256, hmCur, htr⟩
    dsimp only [Blocks.get]
    refine ct_sub_step rem 1#64 _ <| eccExtractBit4K_ct k0 k1 k2 k3 (rem - 1#64) fun bit => ?_
    have hmDblIn : (jacAny (ws + 480#64) ⋆ wsMem 6 ws ⋆
        (wsMem 6 (ws + 192#64) ⋆ jacAny (ws + 384#64) ⋆ jacAny (ws + 576#64) ⋆ FrameCt)) mCur := by
      rw [wsMem_12_split6] at hmCur; framecalc
    refine callCtPointDoubleAlias hmDblIn fun m1 hm1 => ?_
    have hmAddIn : (jacAny (ws + 576#64) ⋆ jacAny (ws + 480#64) ⋆ jacAny (ws + 384#64) ⋆
        wsMem 12 ws ⋆ FrameCt) m1 := by
      rw [wsMem_12_split6]; framecalc
    refine callCtPointAddDisj hmAddIn fun m2 hm2 => ?_
    refine pointSelectK_ct_aliasA (fun _ _ _ _ _ h => h) (by framecalc) fun m3 hm3 => ?_
    refine ct_cnel_step (rem - 1#64) 0#64 _ ⟨fun hne => ?_, fun hze => ?_⟩
    · have ⟨hpos, hge2⟩ := bv_sub1_pos hrem1 (of_decide_eq_true (by simpa using hne))
      have hcnt1 := bv_sub1_toNat hrem1
      have hstep : scalarmultLoopLeak ws rem.toNat =
          pointDoubleCallLeak (ws + 480#64) (ws + 480#64) ws ++
          pointAddCallLeak (ws + 576#64) (ws + 480#64) (ws + 384#64) ws ++
          eccPointSelLeak (ws + 480#64) (ws + 480#64) (ws + 576#64) ++ [.branch true] ++
          scalarmultLoopLeak ws (rem.toNat - 1) := by
        obtain ⟨k, hkEq⟩ : ∃ k, rem.toNat = k + 2 := ⟨rem.toNat - 2, by omega⟩; rw [hkEq]; rfl
      rw [hne]
      exact hL (rem - 1#64).toNat (rem - 1#64, ()) m3 _ (by omega)
        ⟨rfl, hpos, by omega, by dsimp only [FrameCt]; framecalc,
          by rw [hcnt1, ← htr, hstep]; simp only [List.append_assoc]⟩
    · have hcnt1 := bv_sub1_eq_one hrem1
        (Classical.not_not.mp (of_decide_eq_false (by simpa using hze)))
      have hstep : scalarmultLoopLeak ws rem.toNat =
          pointDoubleCallLeak (ws + 480#64) (ws + 480#64) ws ++
          pointAddCallLeak (ws + 576#64) (ws + 480#64) (ws + 384#64) ws ++
          eccPointSelLeak (ws + 480#64) (ws + 480#64) (ws + 576#64) ++ [.branch false] := by
        rw [hcnt1]; rfl
      rw [hze]
      exact hB () m3 _ ⟨by dsimp only [FrameCt]; framecalc,
        by rw [← htr, hstep]; simp only [List.append_assoc]⟩
  · -- Loop entry
    intro _ L _ hL
    exact hL 256 (256#64, ()) mLoop _ ⟨rfl, by decide, by decide,
      by dsimp only [FrameCt]; rw [wsMem_12_eq, wsMem_6_eq]; framecalc,
      by dsimp only [trPre]; simp [List.append_assoc]⟩

/-- Two-run DOIT constant-time noninterference (`Func.ct_noninterference`) for `p256_scalarmult`:
any two runs with identical public buffer pointers `(out, pscalar, ppt, ws)` and arbitrary secret
scalars and curve points produce the exact same observable leakage trace `L`. -/
theorem p256Scalarmult_ct_noninterference
    (pub : P256ScalarmultPub) (s₁ s₂ : P256ScalarmultSec)
    (h₁ : s₁.ks.length = 4 ∧
      (affAny pub.out ⋆ array64 pub.pscalar s₁.ks ⋆ affAny pub.ppt ⋆
        wsMem 22 pub.ws ⋆ s₁.R) s₁.m)
    (h₂ : s₂.ks.length = 4 ∧
      (affAny pub.out ⋆ array64 pub.pscalar s₂.ks ⋆ affAny pub.ppt ⋆
        wsMem 22 pub.ws ⋆ s₂.R) s₂.m) :
    ∃ L : LeakTrace,
      p256Scalarmult.wpGen ObsSem.ct p256EccCtEnv (pub.out, pub.pscalar, pub.ppt, pub.ws, ())
        s₁.m [] (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) ∧
      p256Scalarmult.wpGen ObsSem.ct p256EccCtEnv (pub.out, pub.pscalar, pub.ppt, pub.ws, ())
        s₂.m [] (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) :=
  Func.ct_noninterference p256Scalarmult_isCT h₁ h₂

end

end LeanQbe.T.Examples.FiatCrypto.P256Ecc
