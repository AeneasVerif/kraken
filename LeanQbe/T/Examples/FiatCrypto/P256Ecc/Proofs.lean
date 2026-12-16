module

public import LeanQbe.T.Module
public import LeanQbe.T.Logic.Rules
public import LeanQbe.T.WfLemmas
public import LeanQbe.T.Native.NatBytes
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Examples.Bignum
public import LeanQbe.T.Examples.FiatCrypto.Kit.LimbMem
public import LeanQbe.T.Examples.FiatCrypto.Kit.LimbNative
public import LeanQbe.T.Examples.FiatCrypto.Sat.SatKSpec
public import LeanQbe.T.Examples.FiatCrypto.P256.P256ADXSpec
public import LeanQbe.T.Examples.FiatCrypto.P256.P256AddSubSpec
public import LeanQbe.T.Examples.FiatCrypto.P256Ecc.Program
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.C0StepperLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Arith
import LeanQbe.T.FlatLemmas
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# FrameCalc WP Soundness & `ModuleOk` for P-256 ECC (`P256Ecc.Proofs`)

End-to-end `<= std3` functional WP verification of the 13-function constant-time NIST P-256 ECC
module `p256EccMod` built on merged `P256ADX` + `P256AddSub` (DOIT / `ObsSem.ct` contracts and
closed `ModuleOkG ObsSem.ct` live in `P256Ecc.Cert`):
1. Separation-logic field/point/workspace predicates (`feMem`, `feAny`, `jacMem`, `jacAny`,
   `affMem`, `wsMem`) with `fperm%` framing rules.
2. Functional WP correctness for `p256_fe_sqr_n`, `p256_fe_inv` (exact `montInvChain` =
   $a^{p-2}$), `p256_point_neg` (`jacNeg`), `p256_point_double` (`jacDoubleMont`, disjoint and
   in-place `out = pp`), `p256_point_add` (`jacAddMont`, disjoint, `out = pp`, `out = pq`),
   `p256_scalarmult` (`p256ScalarMul`), and `p256_scalarmult_bytes`.
3. Closed `p256EccMod_ok : ModuleOk p256EccEnv p256EccMod` linking merged `P256ADXSpec` and
   `P256AddSubSpec` proofs without duplication.
-/

set_option autoImplicit false
set_option exponentiation.threshold 512
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.FiatCrypto.P256Ecc

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.ProofUtil LeanQbe.T.Native
open LeanQbe.T.Examples.Bignum
open LeanQbe.T.Examples.FiatCrypto.Kit
open LeanQbe.T.Examples.FiatCrypto.Sat
open LeanQbe.T.Examples.FiatCrypto.P256
open scoped LeanQbe.T.FC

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

end

/-! ## 3. FrameCalc Rules & Field/Memory Stepping Lemmas -/

public section

private theorem montMul_eq_adx (a b : Nat) : montMul a b = P256ADX.p256MontMul a b := rfl
private theorem montSqr_eq_adx (a : Nat) : montSqr a = P256ADX.p256MontSqr a := rfl

theorem sep_mono_left {P P' Q : Mem 64 → Prop} (h : ∀ m, P m → P' m)
    {m : Mem 64} (hm : (P ⋆ Q) m) : (P' ⋆ Q) m :=
  Std.ExtHashMap.sep_mono h (fun _ hq => hq) hm
theorem feMem_to_feAny {p : BitVec 64} {v : Nat} {m : Mem 64}
    (h : feMem p v m) : feAny p m := let ⟨xs, hlen, _, _, ha⟩ := h; ⟨xs, hlen, ha⟩
theorem jacMem_to_jacAny {p : BitVec 64} {P : JacPt} {m : Mem 64}
    (h : jacMem p P m) : jacAny p m :=
  Std.ExtHashMap.sep_mono
    (fun _ h1 => Std.ExtHashMap.sep_mono
      (fun _ hx => feMem_to_feAny hx) (fun _ hy => feMem_to_feAny hy) h1)
    (fun _ hz => feMem_to_feAny hz) h
theorem feAny_elim {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (feAny p ⋆ R) m) : ∃ xs : List (BitVec 64), xs.length = 4 ∧ (array64 p xs ⋆ R) m := by
  obtain ⟨xs, h1⟩ := sep_ex_l.mp h; obtain ⟨hl, hm⟩ := sep_pure_l.mp h1; exact ⟨xs, hl, hm⟩
theorem feMem_elim {p : BitVec 64} {v : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (feMem p v ⋆ R) m) :
    ∃ xs : List (BitVec 64), xs.length = 4 ∧ limbsVal xs = v ∧ v < p256 ∧ (array64 p xs ⋆ R) m := by
  obtain ⟨xs, h1⟩ := sep_ex_l.mp h; obtain ⟨hl, h2⟩ := sep_pure_l.mp h1
  obtain ⟨hv, h3⟩ := sep_pure_l.mp h2; obtain ⟨hlt, hm⟩ := sep_pure_l.mp h3
  exact ⟨xs, hl, hv, hlt, hm⟩
theorem feAny_intro {p : BitVec 64} {xs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hlen : xs.length = 4) (h : (array64 p xs ⋆ R) m) : (feAny p ⋆ R) m :=
  sep_mono_left (fun _ hm => ⟨xs, hlen, hm⟩) h
theorem feMem_intro {p : BitVec 64} {xs : List (BitVec 64)} {v : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hlen : xs.length = 4) (hv : limbsVal xs = v)
    (hlt : v < p256) (h : (array64 p xs ⋆ R) m) : (feMem p v ⋆ R) m :=
  sep_mono_left (fun _ hm => ⟨xs, hlen, hv, hlt, hm⟩) h
theorem jacMem_eq (p : BitVec 64) (P : JacPt) :
    jacMem p P = (feMem p P.X ⋆ feMem (p + 32#64) P.Y ⋆ feMem (p + 64#64) P.Z) := rfl
theorem jacAny_eq (p : BitVec 64) :
    jacAny p = (feAny p ⋆ feAny (p + 32#64) ⋆ feAny (p + 64#64)) := rfl
theorem affMem_eq (p : BitVec 64) (x y : Nat) :
    affMem p x y = (feMem p x ⋆ feMem (p + 32#64) y) := rfl
theorem affAny_eq (p : BitVec 64) : affAny p = (feAny p ⋆ feAny (p + 32#64)) := rfl

theorem wsMem_add (a b : Nat) (p : BitVec 64) :
    wsMem (a + b) p = (wsMem a p ⋆ wsMem b (p + BitVec.ofNat 64 (32 * a))) := by
  induction a generalizing p with
  | zero => simp [wsMem, emp_sep]
  | succ k ih =>
    rw [Nat.succ_add, wsMem, wsMem, ih (p + 32#64), sep_assoc, BitVec.add_assoc]
    congr 3
    rw [show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, ← BitVec.ofNat_add,
      Nat.add_comm 32, ← Nat.mul_succ]

theorem wsMem_3_eq (p : BitVec 64) : wsMem 3 p = jacAny p := by
  simp only [wsMem, jacAny, sep_emp, BitVec.add_assoc, sep_assoc]
  simp only [show (32#64 : BitVec 64) + 32#64 = 64#64 from rfl]

theorem wsMem_6_eq (ws : BitVec 64) :
    wsMem 6 ws =
      (feAny ws ⋆ feAny (ws + 32#64) ⋆ feAny (ws + 64#64) ⋆
       feAny (ws + 96#64) ⋆ feAny (ws + 128#64) ⋆ feAny (ws + 160#64)) := by
  simp only [wsMem, sep_emp, BitVec.add_assoc, sep_assoc]
  simp only [show (32#64 : BitVec 64) + 32#64 = 64#64 from rfl,
    show (32#64 : BitVec 64) + 64#64 = 96#64 from rfl,
    show (32#64 : BitVec 64) + 96#64 = 128#64 from rfl,
    show (32#64 : BitVec 64) + 128#64 = 160#64 from rfl]

theorem wsMem_12_split6 (ws : BitVec 64) :
    wsMem 12 ws = (wsMem 6 ws ⋆ wsMem 6 (ws + 192#64)) :=
  wsMem_add 6 6 ws

theorem wsMem_12_eq (ws : BitVec 64) :
    wsMem 12 ws = (wsMem 6 ws ⋆ jacAny (ws + 192#64) ⋆ jacAny (ws + 288#64)) := by
  rw [wsMem_12_split6, wsMem_add 3 3 (ws + 192#64), wsMem_3_eq, wsMem_3_eq,
    BitVec.add_assoc, show (192#64 : BitVec 64) + 96#64 = 288#64 from rfl, sep_assoc]

theorem wsMem_22_eq (ws : BitVec 64) :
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

private theorem feMem_to_feAny' {p : BitVec 64} {v : Nat} (m : Mem 64) (h : feMem p v m) :
    feAny p m := feMem_to_feAny h
private theorem jacMem_to_jacAny' {p : BitVec 64} {P : JacPt} (m : Mem 64) (h : jacMem p P m) :
    jacAny p m := jacMem_to_jacAny h
private theorem feMem6_to_wsMem6' {ws : BitVec 64} {v0 v1 v2 v3 v4 v5 : Nat} (m : Mem 64)
    (h : (feMem ws v0 ⋆ feMem (ws + 32#64) v1 ⋆ feMem (ws + 64#64) v2 ⋆
          feMem (ws + 96#64) v3 ⋆ feMem (ws + 128#64) v4 ⋆ feMem (ws + 160#64) v5) m) :
    wsMem 6 ws m := by rw [wsMem_6_eq]; fsep_apply! [feMem_to_feAny] at h; exact fperm% h

private theorem feAny_to_1 {p : BitVec 64} {v : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (feMem p v ⋆ R) m) : (feAny p ⋆ R) m := sep_mono_left feMem_to_feAny' h
private theorem feAny_to_2 {p : BitVec 64} {v : Nat} {B R : Mem 64 → Prop} {m : Mem 64}
    (h : (feMem p v ⋆ B ⋆ R) m) : (feAny p ⋆ B ⋆ R) m :=
  sep_mono_left (fun _ => sep_mono_left feMem_to_feAny') h
private theorem feAny_to_3 {p : BitVec 64} {v : Nat} {B C R : Mem 64 → Prop} {m : Mem 64}
    (h : (feMem p v ⋆ B ⋆ C ⋆ R) m) : (feAny p ⋆ B ⋆ C ⋆ R) m :=
  sep_mono_left (fun _ => sep_mono_left (fun _ => sep_mono_left feMem_to_feAny')) h
private theorem jacAny_to_3 {p : BitVec 64} {P : JacPt} {B C R : Mem 64 → Prop} {m : Mem 64}
    (h : (jacMem p P ⋆ B ⋆ C ⋆ R) m) : (jacAny p ⋆ B ⋆ C ⋆ R) m :=
  sep_mono_left (fun _ => sep_mono_left (fun _ => sep_mono_left jacMem_to_jacAny')) h


section CoreSteps
variable {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}

private theorem copy4K_step {dst src : BitVec 64} {a : Nat} {R : Mem 64 → Prop}
    {k : Expr Val Cont rs} (hm : (feAny dst ⋆ feMem src a ⋆ R) m)
    (hk : ∀ m', (feMem dst a ⋆ feMem src a ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (copy4K dst src k) m := by
  obtain ⟨old, hold, hm1⟩ := feAny_elim (fperm% hm : (feAny dst ⋆ (feMem src a ⋆ R)) m)
  obtain ⟨xs, hxs, hval, hlt, hm2⟩ :=
    feMem_elim (fperm% hm1 : (feMem src a ⋆ (array64 dst old ⋆ R)) m)
  obtain ⟨x0, x1, x2, x3, rfl⟩ := list4_bv_eq hxs
  unfold copy4K
  refine load4K_spec x0 x1 x2 x3 hm2 <|
    store4K_spec hold (fperm% hm2 : (array64 dst old ⋆ (array64 src [x0, x1, x2, x3] ⋆ R)) m)
      fun m' hm' => ?_
  have h1 : (feMem dst a ⋆ (array64 src [x0, x1, x2, x3] ⋆ R)) m' :=
    feMem_intro rfl hval hlt hm'
  have h2 : (feMem src a ⋆ (feMem dst a ⋆ R)) m' := feMem_intro rfl hval hlt (fperm% h1)
  exact hk m' (fperm% h2)

private theorem copy4K_ov {dst src : BitVec 64} {v a : Nat} {R : Mem 64 → Prop}
    {k : Expr Val Cont rs} (hm : (feMem dst v ⋆ feMem src a ⋆ R) m)
    (hk : ∀ m', (feMem dst a ⋆ feMem src a ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (copy4K dst src k) m := copy4K_step (feAny_to_2 hm) hk

private theorem copy4K_alias_step {p : BitVec 64} {a : Nat} {R : Mem 64 → Prop}
    {k : Expr Val Cont rs} (hm : (feMem p a ⋆ R) m)
    (hk : ∀ m', (feMem p a ⋆ R) m' → wp Γ Q X k m') : wp Γ Q X (copy4K p p k) m := by
  obtain ⟨xs, hxs, hval, hlt, hm1⟩ := feMem_elim hm
  obtain ⟨x0, x1, x2, x3, rfl⟩ := list4_bv_eq hxs
  unfold copy4K
  exact load4K_spec x0 x1 x2 x3 hm1
    (store4K_spec rfl hm1 fun m' hm' => hk m' (feMem_intro rfl hval hlt hm'))

theorem storeConst4K_step {dst c0 c1 c2 c3 : BitVec 64} {v : Nat} {R : Mem 64 → Prop}
    {k : Expr Val Cont rs} (hv : limbsVal [c0, c1, c2, c3] = v) (hlt : v < p256)
    (hm : (feAny dst ⋆ R) m) (hk : ∀ m', (feMem dst v ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (storeConst4K dst c0 c1 c2 c3 k) m := by
  obtain ⟨old, hold, hm0⟩ := feAny_elim hm
  exact storeArgsK_spec (args := [.imm c0, .imm c1, .imm c2, .imm c3]) hold hm0
    fun m' hm' => hk m' (feMem_intro rfl hv hlt hm')

theorem isZero4K_step {p : BitVec 64} {v : Nat} {R : Mem 64 → Prop}
    {k : BitVec 64 → Expr Val Cont rs} (hm : (feMem p v ⋆ R) m)
    (hk : wp Γ Q X (k (if v = 0 then 1#64 else 0#64)) m) : wp Γ Q X (isZero4K p k) m := by
  obtain ⟨xs, hxs, hval, _, hm1⟩ := feMem_elim hm
  obtain ⟨a0, a1, a2, a3, rfl⟩ := list4_bv_eq hxs
  unfold isZero4K; refine load4K_spec a0 a1 a2 a3 hm1 ?_
  have hiff : ((a0 ||| a1) ||| (a2 ||| a3)) = 0#64 ↔ v = 0 := by
    rw [← hval]; exact or4_eq_zero_iff a0 a1 a2 a3
  sym =>
    fsteps
    tactic =>
      by_cases hv : v = 0
      · have h1 : a0 ||| a1 ||| (a2 ||| a3) = 0 := hiff.mpr hv
        simp only [beq_iff_eq, h1, hv, ↓reduceIte] at hk ⊢; exact hk
      · have h1 : ¬ (a0 ||| a1 ||| (a2 ||| a3) = 0) := mt hiff.mp hv
        have hb : ((a0 ||| a1 ||| (a2 ||| a3)) == 0) = false := beq_eq_false_iff_ne.mpr h1
        simp only [hb, Bool.false_eq_true, hv, ↓reduceIte] at hk ⊢; exact hk

theorem wp_offsetK_step (base off : BitVec 64) (k : BitVec 64 → Expr Val Cont rs)
    (hk : wp Γ Q X (k (base + off)) m) : wp Γ Q X (offsetK base off k) m := by
  unfold offsetK
  by_cases h0 : (off == 0#64) = true
  · have heq : off = 0#64 := beq_iff_eq.mp h0; rw [ite_eq_left h0]; simpa [heq] using hk
  · rw [ite_eq_right h0]; exact hk

theorem isZero8K_step {p : BitVec 64} {x y : Nat} {R : Mem 64 → Prop}
    {k : BitVec 64 → Expr Val Cont rs} (hm : (affMem p x y ⋆ R) m)
    (hk : wp Γ Q X (k (if x = 0 ∧ y = 0 then 1#64 else 0#64)) m) :
    wp Γ Q X (isZero8K p k) m := by
  rw [affMem_eq] at hm
  obtain ⟨xs, hxs, hvx, _, hm1⟩ :=
    feMem_elim (fperm% hm : (feMem p x ⋆ (feMem (p + 32#64) y ⋆ R)) m)
  obtain ⟨ys, hys, hvy, _, hm2⟩ :=
    feMem_elim (fperm% hm1 : (feMem (p + 32#64) y ⋆ (array64 p xs ⋆ R)) m)
  obtain ⟨a0, a1, a2, a3, rfl⟩ := list4_bv_eq hxs; obtain ⟨b0, b1, b2, b3, rfl⟩ := list4_bv_eq hys
  unfold isZero8K
  refine load4K_spec a0 a1 a2 a3
    (fperm% hm2 : (array64 p [a0, a1, a2, a3] ⋆ (array64 (p + 32#64) [b0, b1, b2, b3] ⋆ R)) m) <|
    wp_offsetK_step p 32#64 _ <| load4K_spec b0 b1 b2 b3 hm2 ?_
  have hiff : (((a0 ||| a1) ||| (a2 ||| a3)) ||| ((b0 ||| b1) ||| (b2 ||| b3))) = 0#64 ↔
      x = 0 ∧ y = 0 := by
    rw [bv_or_eq_zero_iff, or4_eq_zero_iff, or4_eq_zero_iff, hvx, hvy]
  sym =>
    fsteps
    tactic =>
      by_cases hxy : x = 0 ∧ y = 0
      · have h1 : a0 ||| a1 ||| (a2 ||| a3) ||| (b0 ||| b1 ||| (b2 ||| b3)) = 0 := hiff.mpr hxy
        simp only [beq_iff_eq, h1, hxy.1, hxy.2, and_self, ↓reduceIte] at hk ⊢; exact hk
      · have h1 : ¬ (a0 ||| a1 ||| (a2 ||| a3) ||| (b0 ||| b1 ||| (b2 ||| b3)) = 0) :=
          mt hiff.mp hxy
        have hb : ((a0 ||| a1 ||| (a2 ||| a3) ||| (b0 ||| b1 ||| (b2 ||| b3))) == 0) = false :=
          beq_eq_false_iff_ne.mpr h1
        simp only [hb, Bool.false_eq_true, hxy, ↓reduceIte] at hk ⊢; exact hk

theorem extractBit4K_step (k0 k1 k2 k3 bitIdx : BitVec 64) (hlt : bitIdx.toNat < 256)
    (k : BitVec 64 → Expr Val Cont rs)
    (hk : wp Γ Q X (k (BitVec.ofNat 64 ((limbsVal [k0, k1, k2, k3] / 2 ^ bitIdx.toNat) % 2))) m) :
    wp Γ Q X (extractBit4K k0 k1 k2 k3 bitIdx k) m := by
  let q := bitIdx.toNat / 64; let r := bitIdx.toNat % 64
  have hr_lt : r < 64 := Nat.mod_lt _ (by decide)
  have hsplit : bitIdx.toNat = 64 * q + r := (Nat.div_add_mod bitIdx.toNat 64).symm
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
    ⟨fun h => hwidx.symm.trans ((congrArg BitVec.toNat h).trans hcbv),
     fun h => BitVec.eq_of_toNat_eq (hwidx.trans (h.trans hcbv.symm))⟩
  have hdiv64 : ∀ (lo hi : Nat), lo < 2 ^ 64 → (lo + 2 ^ 64 * hi) / 2 ^ 64 = hi :=
    fun lo hi hlo => by
      rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hlo, Nat.zero_add]
  have hdiv_mod2 : ∀ (lo hi : Nat), ((lo + 2 ^ 64 * hi) / 2 ^ r) % 2 = (lo / 2 ^ r) % 2 := by
    intro lo hi
    have hpow : 2 ^ 64 = 2 ^ r * (2 * 2 ^ (63 - r)) := by
      have hr63 : r ≤ 63 := Nat.le_pred_of_lt hr_lt
      rw [show 2 * 2 ^ (63 - r) = 2 ^ (64 - r) by
        rw [show 64 - r = (63 - r) + 1 from Nat.sub_add_comm (m := 1) hr63, Nat.pow_succ,
          Nat.mul_comm], ← Nat.pow_add, Nat.add_sub_of_le (Nat.le_of_lt hr_lt)]
    have hrw : lo + 2 ^ 64 * hi = lo + 2 ^ r * (2 * (2 ^ (63 - r) * hi)) := by
      rw [hpow, Nat.mul_assoc, Nat.mul_assoc]
    rw [hrw, Nat.add_mul_div_left _ _ (Nat.two_pow_pos r), Nat.add_mul_mod_self_left]
  have h0eq := heq_iff 0 0 (by decide) rfl
  have h1eq := heq_iff 1 1 (by decide) rfl
  have h2eq := heq_iff 2 2 (by decide) rfl
  have hqCases : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by
    have hq4 : q < 4 := Nat.div_lt_of_lt_mul hlt
    match q, hq4 with
    | 0, _ => exact Or.inl rfl | 1, _ => exact Or.inr (Or.inl rfl)
    | 2, _ => exact Or.inr (Or.inr (Or.inl rfl)) | 3, _ => exact Or.inr (Or.inr (Or.inr rfl))
    | n + 4, h => exact absurd h (Nat.not_lt.mpr (Nat.le_add_left 4 n))
  have hbit :
      ((if bitIdx >>> 6 = 0 then k0 else if bitIdx >>> 6 = 1 then k1
        else if bitIdx >>> 6 = 2 then k2 else k3) >>> ((bitIdx &&& 63).toNat % 64)) &&& 1 =
      BitVec.ofNat 64 ((limbsVal [k0, k1, k2, k3] / 2 ^ bitIdx.toNat) % 2) := by
    rcases hqCases with hq | hq | hq | hq
    · rw [ite_eq_left (h0eq.mpr hq), hand1, hsplit, hq, Nat.mul_zero, Nat.zero_add,
        limbsVal4_eq, hdiv_mod2]
    · rw [ite_eq_right (mt h0eq.mp (by rw [hq]; decide)), ite_eq_left (h1eq.mpr hq), hand1, hsplit,
        hq, Nat.mul_one, Nat.pow_add, ← Nat.div_div_eq_div_mul, limbsVal4_eq,
        hdiv64 _ _ k0.isLt, hdiv_mod2]
    · rw [ite_eq_right (mt h0eq.mp (by rw [hq]; decide)),
        ite_eq_right (mt h1eq.mp (by rw [hq]; decide)), ite_eq_left (h2eq.mpr hq), hand1, hsplit,
        hq, show 64 * 2 + r = 64 + (64 + r) from by
          rw [show 64 * 2 = 64 + 64 from rfl, Nat.add_assoc],
        Nat.pow_add, Nat.pow_add, ← Nat.div_div_eq_div_mul, limbsVal4_eq, hdiv64 _ _ k0.isLt,
        ← Nat.div_div_eq_div_mul, hdiv64 _ _ k1.isLt, hdiv_mod2]
    · rw [ite_eq_right (mt h0eq.mp (by rw [hq]; decide)),
        ite_eq_right (mt h1eq.mp (by rw [hq]; decide)),
        ite_eq_right (mt h2eq.mp (by rw [hq]; decide)), hand1, hsplit, hq,
        show 64 * 3 + r = 64 + (64 + (64 + r)) from by rw [← Nat.add_assoc, ← Nat.add_assoc],
        Nat.pow_add, Nat.pow_add, Nat.pow_add, ← Nat.div_div_eq_div_mul, limbsVal4_eq,
        hdiv64 _ _ k0.isLt, ← Nat.div_div_eq_div_mul, hdiv64 _ _ k1.isLt,
        ← Nat.div_div_eq_div_mul, hdiv64 _ _ k2.isLt]
  have h1 : ((6 : BitVec 64).toNat % 64) = 6 := rfl
  unfold extractBit4K
  sym =>
    fsteps
    tactic => simpa only [h1, beq_iff_eq, hbit] using hk

end CoreSteps

/-! ### Merged Field-Call Stepping Lemmas (`P256ADX` + `P256AddSub`) -/

private theorem elim_any_mem_mem {out pa pb : BitVec 64} {a b : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (feAny out ⋆ feMem pa a ⋆ feMem pb b ⋆ R) m) :
    ∃ out0 as bs, out0.length = 4 ∧ as.length = 4 ∧ bs.length = 4 ∧
      limbsVal as = a ∧ a < p256 ∧ limbsVal bs = b ∧ b < p256 ∧
      (array64 out out0 ⋆ array64 pa as ⋆ array64 pb bs ⋆ R) m := by
  obtain ⟨out0, hout0, h1⟩ := feAny_elim (fperm% hm : (feAny out ⋆ (feMem pa a ⋆ feMem pb b ⋆ R)) m)
  obtain ⟨as, has, hva, hlta, h2⟩ :=
    feMem_elim (fperm% h1 : (feMem pa a ⋆ (array64 out out0 ⋆ feMem pb b ⋆ R)) m)
  obtain ⟨bs, hbs, hvb, hltb, h3⟩ :=
    feMem_elim (fperm% h2 : (feMem pb b ⋆ (array64 out out0 ⋆ array64 pa as ⋆ R)) m)
  exact ⟨out0, as, bs, hout0, has, hbs, hva, hlta, hvb, hltb, fperm% h3⟩
private theorem elim_mem_mem {pa pb : BitVec 64} {a b : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (feMem pa a ⋆ feMem pb b ⋆ R) m) :
    ∃ as bs, as.length = 4 ∧ bs.length = 4 ∧ limbsVal as = a ∧ a < p256 ∧
      limbsVal bs = b ∧ b < p256 ∧ (array64 pa as ⋆ array64 pb bs ⋆ R) m := by
  obtain ⟨as, has, hva, hlta, h1⟩ := feMem_elim (fperm% hm : (feMem pa a ⋆ (feMem pb b ⋆ R)) m)
  obtain ⟨bs, hbs, hvb, hltb, h2⟩ :=
    feMem_elim (fperm% h1 : (feMem pb b ⋆ (array64 pa as ⋆ R)) m)
  exact ⟨as, bs, has, hbs, hva, hlta, hvb, hltb, fperm% h2⟩
private theorem elim_any_mem {out pa : BitVec 64} {a : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (feAny out ⋆ feMem pa a ⋆ R) m) :
    ∃ out0 as, out0.length = 4 ∧ as.length = 4 ∧ limbsVal as = a ∧ a < p256 ∧
      (array64 out out0 ⋆ array64 pa as ⋆ R) m := by
  obtain ⟨out0, hout0, h1⟩ := feAny_elim (fperm% hm : (feAny out ⋆ (feMem pa a ⋆ R)) m)
  obtain ⟨as, has, hva, hlta, h2⟩ :=
    feMem_elim (fperm% h1 : (feMem pa a ⋆ (array64 out out0 ⋆ R)) m)
  exact ⟨out0, as, hout0, has, hva, hlta, fperm% h2⟩
private theorem intro_mem3 {p1 p2 p3 : BitVec 64} {x1 x2 x3 : List (BitVec 64)}
    {v1 v2 v3 : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hl1 : x1.length = 4) (hv1 : limbsVal x1 = v1) (hlt1 : v1 < p256)
    (hl2 : x2.length = 4) (hv2 : limbsVal x2 = v2) (hlt2 : v2 < p256)
    (hl3 : x3.length = 4) (hv3 : limbsVal x3 = v3) (hlt3 : v3 < p256)
    (hm : (array64 p1 x1 ⋆ array64 p2 x2 ⋆ array64 p3 x3 ⋆ R) m) :
    (feMem p1 v1 ⋆ feMem p2 v2 ⋆ feMem p3 v3 ⋆ R) m := by
  have h1 : (feMem p1 v1 ⋆ (array64 p2 x2 ⋆ array64 p3 x3 ⋆ R)) m :=
    feMem_intro hl1 hv1 hlt1 (fperm% hm)
  have h2 : (feMem p2 v2 ⋆ (feMem p1 v1 ⋆ array64 p3 x3 ⋆ R)) m :=
    feMem_intro hl2 hv2 hlt2 (fperm% h1)
  have h3 : (feMem p3 v3 ⋆ (feMem p1 v1 ⋆ feMem p2 v2 ⋆ R)) m :=
    feMem_intro hl3 hv3 hlt3 (fperm% h2)
  exact fperm% h3
private theorem intro_mem2 {p1 p2 : BitVec 64} {x1 x2 : List (BitVec 64)}
    {v1 v2 : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hl1 : x1.length = 4) (hv1 : limbsVal x1 = v1) (hlt1 : v1 < p256)
    (hl2 : x2.length = 4) (hv2 : limbsVal x2 = v2) (hlt2 : v2 < p256)
    (hm : (array64 p1 x1 ⋆ array64 p2 x2 ⋆ R) m) : (feMem p1 v1 ⋆ feMem p2 v2 ⋆ R) m := by
  have h1 : (feMem p1 v1 ⋆ (array64 p2 x2 ⋆ R)) m := feMem_intro hl1 hv1 hlt1 (fperm% hm)
  have h2 : (feMem p2 v2 ⋆ (feMem p1 v1 ⋆ R)) m := feMem_intro hl2 hv2 hlt2 (fperm% h1)
  exact fperm% h2

section WpSteps
variable {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}

theorem wp_void_call {as : List Ty} {f : Sym} {args : Tup (Arg Val) as}
    {P : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hc : Γ f as [] (vals args) m (fun _ m' => P m') (fun _ _ _ _ => False))
    (hk : ∀ m', P m' → wp Γ Q X k m') : wp Γ Q X (.call (bs := []) f args fun _ => k) m :=
  ⟨fun _ m' => P m', fun _ _ _ _ => False, hc,
    fun _ m' hP => hk m' hP, fun _ _ _ _ hx => nomatch hx⟩

theorem callMulDisj
    (hMul : ∀ args m Q X, p256MulSpec args m Q X → Γ "p256_mul" [i64, i64, i64] [] args m Q X)
    {out pa pb : BitVec 64} {a b : Nat} {R : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hm : (feAny out ⋆ feMem pa a ⋆ feMem pb b ⋆ R) m)
    (hk : ∀ m', (feMem out (montMul a b) ⋆ feMem pa a ⋆ feMem pb b ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (callVoid3K "p256_mul" out pa pb k) m := by
  obtain ⟨out0, as, bs, hout0, has, hbs, hva, hlta, hvb, hltb, hmem⟩ := elim_any_mem_mem hm
  exact wp_void_call (hMul _ m _ _ (Or.inl ⟨as, bs, out0, R, has, hbs, hout0,
    by dsimp only; rw [hvb]; exact hltb, hmem, fun rs m' hrs hrel hm' =>
      intro_mem3 hrs (by rw [(hrel.2 (by rw [hva]; exact hlta)).2.1, hva, hvb])
        (montMul_lt a b) has hva hlta hbs hvb hltb hm'⟩)) hk

theorem callMulAliasA
    (hMul : ∀ args m Q X, p256MulSpec args m Q X → Γ "p256_mul" [i64, i64, i64] [] args m Q X)
    {pa pb : BitVec 64} {a b : Nat} {R : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hm : (feMem pa a ⋆ feMem pb b ⋆ R) m)
    (hk : ∀ m', (feMem pa (montMul a b) ⋆ feMem pb b ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (callVoid3K "p256_mul" pa pa pb k) m := by
  obtain ⟨as, bs, has, hbs, hva, hlta, hvb, hltb, hmem⟩ := elim_mem_mem hm
  exact wp_void_call (hMul _ m _ _ (Or.inr <| Or.inl ⟨rfl, as, bs, R, has, hbs,
    by dsimp only; rw [hvb]; exact hltb, hmem, fun rs m' hrs hrel hm' =>
      intro_mem2 hrs (by rw [(hrel.2 (by rw [hva]; exact hlta)).2.1, hva, hvb])
        (montMul_lt a b) hbs hvb hltb hm'⟩)) hk

theorem callMulAliasB
    (hMul : ∀ args m Q X, p256MulSpec args m Q X → Γ "p256_mul" [i64, i64, i64] [] args m Q X)
    {pa pb : BitVec 64} {a b : Nat} {R : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hm : (feMem pa a ⋆ feMem pb b ⋆ R) m)
    (hk : ∀ m', (feMem pa a ⋆ feMem pb (montMul a b) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (callVoid3K "p256_mul" pb pa pb k) m := by
  obtain ⟨as, bs, has, hbs, hva, hlta, hvb, hltb, hmem⟩ := elim_mem_mem hm
  exact wp_void_call (hMul _ m _ _ (Or.inr <| Or.inr <| Or.inl ⟨rfl, as, bs, R, has, hbs,
    by dsimp only; rw [hvb]; exact hltb, hmem, fun rs m' hrs hrel hm' =>
      intro_mem2 has hva hlta hrs (by rw [(hrel.2 (by rw [hva]; exact hlta)).2.1, hva, hvb])
        (montMul_lt a b) hm'⟩)) hk

theorem callSqrDisj
    (hSqr : ∀ args m Q X, p256SqrSpec args m Q X → Γ "p256_sqr" [i64, i64] [] args m Q X)
    {out pa : BitVec 64} {a : Nat} {R : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hm : (feAny out ⋆ feMem pa a ⋆ R) m)
    (hk : ∀ m', (feMem out (montSqr a) ⋆ feMem pa a ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (callVoid2K "p256_sqr" out pa k) m := by
  obtain ⟨out0, as, hout0, has, hva, hlta, hmem⟩ := elim_any_mem hm
  exact wp_void_call (hSqr _ m _ _ (Or.inl ⟨as, out0, R, has, hout0,
    Nat.lt_trans (hva.symm ▸ hlta) P256ADX.p256_lt_sqr_bound, hmem, fun rs m' hrs hrel hm' =>
      intro_mem2 hrs (by rw [hrel.2.2.1, hva]) (montSqr_lt a) has hva hlta hm'⟩)) hk

private theorem callSqrAlias
    (hSqr : ∀ args m Q X, p256SqrSpec args m Q X → Γ "p256_sqr" [i64, i64] [] args m Q X)
    {pa : BitVec 64} {a : Nat} {R : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hm : (feMem pa a ⋆ R) m)
    (hk : ∀ m', (feMem pa (montSqr a) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (callVoid2K "p256_sqr" pa pa k) m := by
  obtain ⟨as, has, hva, hlta, hmem⟩ := feMem_elim hm
  exact wp_void_call (hSqr _ m _ _ (Or.inr ⟨rfl, as, R, has,
    Nat.lt_trans (hva.symm ▸ hlta) P256ADX.p256_lt_sqr_bound, hmem, fun rs m' hrs hrel hm' =>
      feMem_intro hrs (by rw [hrel.2.2.1, hva]) (montSqr_lt a) hm'⟩)) hk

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

theorem callAddAliasA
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

theorem callAddDisjSame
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

theorem callSubAliasA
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

theorem callSelectDisj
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

theorem callSelectAliasA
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

theorem callSelectAliasB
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
  refine callSelectDisj hSel (by fperm! [jacMem, jacAny]) fun _ hm1 => ?_
  refine wp_offsetK_step out 32#64 _ <| wp_offsetK_step pa 32#64 _ <| wp_offsetK_step pb 32#64 _ ?_
  refine callSelectDisj hSel (by fperm! [jacMem, jacAny]) fun _ hm2 => ?_
  refine wp_offsetK_step out 64#64 _ <| wp_offsetK_step pa 64#64 _ <| wp_offsetK_step pb 64#64 _ ?_
  refine callSelectDisj hSel (by fperm! [jacMem, jacAny]) fun m3 hm3 => hk m3 (by
    by_cases hc : cond = 0#64 <;> (simp only [hc, ↓reduceIte] at hm3 ⊢; fperm! [jacMem, jacAny]))

theorem pointSelectK_aliasA
    (hSel : ∀ args m Q X, p256SelectznzSpec args m Q X →
      Γ "p256_selectznz" [i64, i64, i64, i64] [] args m Q X)
    {cond pa pb : BitVec 64} {P1 P2 : JacPt} {R : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hm : (jacMem pa P1 ⋆ jacMem pb P2 ⋆ R) m)
    (hk : ∀ m', (jacMem pa (if cond = 0#64 then P1 else P2) ⋆ jacMem pb P2 ⋆ R) m' →
      wp Γ Q X k m') : wp Γ Q X (pointSelectK pa cond pa pb k) m := by
  unfold pointSelectK
  refine callSelectAliasA hSel (by fperm! [jacMem, jacAny]) fun _ hm1 => ?_
  refine wp_offsetK_step pa 32#64 _ <| wp_offsetK_step pa 32#64 _ <| wp_offsetK_step pb 32#64 _ ?_
  refine callSelectAliasA hSel (by fperm! [jacMem, jacAny]) fun _ hm2 => ?_
  refine wp_offsetK_step pa 64#64 _ <| wp_offsetK_step pa 64#64 _ <| wp_offsetK_step pb 64#64 _ ?_
  refine callSelectAliasA hSel (by fperm! [jacMem, jacAny]) fun m3 hm3 => hk m3 (by
    by_cases hc : cond = 0#64 <;> (simp only [hc, ↓reduceIte] at hm3 ⊢; fperm! [jacMem, jacAny]))

private theorem pointSelectK_aliasB
    (hSel : ∀ args m Q X, p256SelectznzSpec args m Q X →
      Γ "p256_selectznz" [i64, i64, i64, i64] [] args m Q X)
    {cond pa pb : BitVec 64} {P1 P2 : JacPt} {R : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hm : (jacMem pa P1 ⋆ jacMem pb P2 ⋆ R) m)
    (hk : ∀ m', (jacMem pa P1 ⋆ jacMem pb (if cond = 0#64 then P1 else P2) ⋆ R) m' →
      wp Γ Q X k m') : wp Γ Q X (pointSelectK pb cond pa pb k) m := by
  unfold pointSelectK
  refine callSelectAliasB hSel (by fperm! [jacMem, jacAny]) fun _ hm1 => ?_
  refine wp_offsetK_step pb 32#64 _ <| wp_offsetK_step pa 32#64 _ <| wp_offsetK_step pb 32#64 _ ?_
  refine callSelectAliasB hSel (by fperm! [jacMem, jacAny]) fun _ hm2 => ?_
  refine wp_offsetK_step pb 64#64 _ <| wp_offsetK_step pa 64#64 _ <| wp_offsetK_step pb 64#64 _ ?_
  refine callSelectAliasB hSel (by fperm! [jacMem, jacAny]) fun m3 hm3 => hk m3 (by
    by_cases hc : cond = 0#64 <;> (simp only [hc, ↓reduceIte] at hm3 ⊢; fperm! [jacMem, jacAny]))

private theorem callMulOv (hMul : ∀ args m Q X, p256MulSpec args m Q X →
      Γ "p256_mul" [i64, i64, i64] [] args m Q X) {out pa pb : BitVec 64} {v a b : Nat}
    {R : Mem 64 → Prop} {k : Expr Val Cont rs} (hm : (feMem out v ⋆ feMem pa a ⋆ feMem pb b ⋆ R) m)
    (hk : ∀ m', (feMem out (montMul a b) ⋆ feMem pa a ⋆ feMem pb b ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (callVoid3K "p256_mul" out pa pb k) m := callMulDisj hMul (feAny_to_3 hm) hk
private theorem callSqrOv (hSqr : ∀ args m Q X, p256SqrSpec args m Q X →
      Γ "p256_sqr" [i64, i64] [] args m Q X) {out pa : BitVec 64} {v a : Nat} {R : Mem 64 → Prop}
    {k : Expr Val Cont rs} (hm : (feMem out v ⋆ feMem pa a ⋆ R) m)
    (hk : ∀ m', (feMem out (montSqr a) ⋆ feMem pa a ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (callVoid2K "p256_sqr" out pa k) m := callSqrDisj hSqr (feAny_to_2 hm) hk
private theorem callAddOv (hAdd : ∀ args m Q X, p256AddEccSpec args m Q X →
      Γ "p256_add" [i64, i64, i64] [] args m Q X) {out pa pb : BitVec 64} {v a b : Nat}
    {R : Mem 64 → Prop} {k : Expr Val Cont rs} (hm : (feMem out v ⋆ feMem pa a ⋆ feMem pb b ⋆ R) m)
    (hk : ∀ m', (feMem out (fpAdd a b) ⋆ feMem pa a ⋆ feMem pb b ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (callVoid3K "p256_add" out pa pb k) m := callAddDisj hAdd (feAny_to_3 hm) hk
private theorem callAddSameOv (hAdd : ∀ args m Q X, p256AddEccSpec args m Q X →
      Γ "p256_add" [i64, i64, i64] [] args m Q X) {out pa : BitVec 64} {v a : Nat}
    {R : Mem 64 → Prop} {k : Expr Val Cont rs} (hm : (feMem out v ⋆ feMem pa a ⋆ R) m)
    (hk : ∀ m', (feMem out (fpAdd a a) ⋆ feMem pa a ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (callVoid3K "p256_add" out pa pa k) m := callAddDisjSame hAdd (feAny_to_2 hm) hk
private theorem callSubOv (hSub : ∀ args m Q X, p256SubSpec args m Q X →
      Γ "p256_sub" [i64, i64, i64] [] args m Q X) {out pa pb : BitVec 64} {v a b : Nat}
    {R : Mem 64 → Prop} {k : Expr Val Cont rs} (hm : (feMem out v ⋆ feMem pa a ⋆ feMem pb b ⋆ R) m)
    (hk : ∀ m', (feMem out (fpSub a b) ⋆ feMem pa a ⋆ feMem pb b ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (callVoid3K "p256_sub" out pa pb k) m := callSubDisj hSub (feAny_to_3 hm) hk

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
    refine load4K_spec a0 a1 a2 a3 (R := array64 out out0 ⋆ R) (fperm% hm) ?_
    refine load4K_spec a0 a1 a2 a3 (R := array64 out out0 ⋆ R) (fperm% hm) ?_
    have hltaArg : limbsArg [.var a0, .var a1, .var a2, .var a3] < P256AddSubMath.p256 := hlta
    refine p256AddCoreK_spec (.var a0) (.var a1) (.var a2) (.var a3)
      (.var a0) (.var a1) (.var a2) (.var a3) hltaArg hltaArg _ fun z0 z1 z2 z3 h1 h2 h3 => ?_
    refine store4K_spec hout0 (R := array64 pa [a0, a1, a2, a3] ⋆ R) (fperm% hm) fun m' hm' => ?_
    exact hk [z0, z1, z2, z3] m' rfl ⟨h1, h2, h3⟩ (fperm% hm')

theorem bv_sub1_toNat {x : BitVec 64} (h : 1 ≤ x.toNat) :
    (x - 1#64).toNat = x.toNat - 1 := by
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (show (1#64 : BitVec 64).toNat ≤ x.toNat from h))]
  rfl

theorem bv_sub1_pos {x : BitVec 64} (h : 1 ≤ x.toNat) (hnz : x - 1#64 ≠ 0#64) :
    1 ≤ (x - 1#64).toNat ∧ 2 ≤ x.toNat := by
  have hs := bv_sub1_toNat h
  have hpos : 1 ≤ (x - 1#64).toNat :=
    Nat.pos_of_ne_zero fun hz => hnz (BitVec.eq_of_toNat_eq hz)
  exact ⟨hpos, Nat.sub_add_cancel h ▸ Nat.add_le_add_right (hs ▸ hpos) 1⟩

theorem bv_sub1_eq_one {x : BitVec 64} (h : 1 ≤ x.toNat) (hz : x - 1#64 = 0#64) :
    x.toNat = 1 := by
  have h0 : x.toNat - 1 = 0 := (bv_sub1_toNat h).symm.trans (by rw [hz]; rfl)
  rw [← Nat.sub_add_cancel h, h0]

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
    have hcnt1 := bv_sub1_toNat hcnt
    have hstep : montSqrN (montSqr cur) (cnt.toNat - 1) = montSqrN a n.toNat := by
      have h1 : cnt.toNat = (cnt.toNat - 1) + 1 := (Nat.sub_add_cancel hcnt).symm
      rw [← hEq]; conv => rhs; rw [h1]
      rfl
    sym =>
      fsteps
      all_goals tactic =>
        first
        | (have ⟨hpos, _⟩ := bv_sub1_pos hcnt (by simp_all)
           exact hL (cnt - 1#64).toNat (cnt - 1#64, ()) m1
             (hcnt1.symm ▸ Nat.sub_lt hcnt Nat.zero_lt_one)
             ⟨rfl, hpos, montSqr cur, hm1, by rwa [hcnt1]⟩)
        | (have h1 := bv_sub1_eq_one hcnt (by simp_all)
           have hfin : montSqr cur = montSqrN a n.toNat := by
             rw [← hstep, h1, Nat.sub_self]; simp [montSqrN, Nat.mod_eq_of_lt (montSqr_lt cur)]
           dsimp only [montSqr] at hfin; rw [hfin] at hm1; exact hm1)
  · intro _ L _ hL; exact hL n.toNat (n, ()) m ⟨rfl, hn, a, hm, rfl⟩

private theorem callFeSqrN {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hSqrN : ∀ args m Q X, p256FeSqrNSpec args m Q X →
      Γ "p256_fe_sqr_n" [i64, i64] [] args m Q X)
    {px n : BitVec 64} {a : Nat} {R : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hn : 1 ≤ n.toNat) (hm : (feMem px a ⋆ R) m)
    (hk : ∀ m', (feMem px (montSqrN a n.toNat) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (callVoid2ImmK "p256_fe_sqr_n" px n k) m :=
  wp_void_call (hSqrN _ m _ _ ⟨a, R, hn, hm, fun _ h => h⟩) hk

local macro "step_hm " e:term : tactic => `(tactic| refine $e (by fperm) fun _ hm => ?_)
local macro "step_sqrn " e:term : tactic =>
  `(tactic| refine $e (by decide) (by fperm) fun _ hm => ?_)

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
  dsimp only [Func.spec, Func.wp, p256FeInv]; rw [wsMem_6_eq] at hm
  refine wp_offsetK_step ws 0#64 _ <| wp_offsetK_step ws 32#64 _ <| wp_offsetK_step ws 64#64 _ <|
    wp_offsetK_step ws 96#64 _ <| wp_offsetK_step ws 128#64 _ <| wp_offsetK_step ws 160#64 _ ?_
  rw [BitVec.add_zero]
  step_hm callSqrDisj hSqr; step_hm callMulDisj hMul
  step_hm copy4K_ov; step_sqrn callFeSqrN hSqrN; step_hm callMulDisj hMul
  step_hm copy4K_ov; step_sqrn callFeSqrN hSqrN; step_hm callMulDisj hMul
  step_hm copy4K_ov; step_sqrn callFeSqrN hSqrN; step_hm callMulDisj hMul
  step_hm copy4K_ov; step_sqrn callFeSqrN hSqrN; step_hm callMulDisj hMul
  step_hm copy4K_ov; step_sqrn callFeSqrN hSqrN; step_hm callMulAliasA hMul
  step_sqrn callFeSqrN hSqrN
  step_sqrn callFeSqrN hSqrN; step_hm callMulAliasA hMul
  step_sqrn callFeSqrN hSqrN; step_hm callMulAliasA hMul
  step_sqrn callFeSqrN hSqrN; step_hm callMulAliasA hMul
  step_sqrn callFeSqrN hSqrN; step_hm callMulAliasA hMul
  step_sqrn callFeSqrN hSqrN; step_hm callMulAliasA hMul
  step_sqrn callFeSqrN hSqrN; step_hm callMulAliasA hMul
  step_sqrn callFeSqrN hSqrN
  exact hk _ (by fperm! [jacMem, jacAny, affMem, affAny])

/-- WP functional correctness for `p256_fe_inv(out, pa, ws)` (both disjoint and `out = pa`). -/
theorem p256FeInv_correct (Γ : Env)
    (hMul : ∀ args m Q X, p256MulSpec args m Q X → Γ "p256_mul" [i64, i64, i64] [] args m Q X)
    (hSqr : ∀ args m Q X, p256SqrSpec args m Q X → Γ "p256_sqr" [i64, i64] [] args m Q X)
    (hSqrN : ∀ args m Q X, p256FeSqrNSpec args m Q X →
      Γ "p256_fe_sqr_n" [i64, i64] [] args m Q X) :
    ∀ args m Q X, p256FeInvSpec args m Q X → Func.spec Γ p256FeInv args m Q X := by
  rintro ⟨out, pa, ws, ⟨⟩⟩ m Q X (⟨a, R, hm, hk⟩ | ⟨rfl, a, R, hm, hk⟩)
  · refine p256FeInv_gen hMul hSqr hSqrN (R := feAny out ⋆ R) (fperm% hm) fun _ hm => ?_
    refine callMulDisj hMul (by fperm! [jacMem, jacAny, affMem, affAny]) fun m' hm' => ?_
    exact hk m' (by unfold montInvChain; sep_frame hm' using [feMem6_to_wsMem6' (ws := ws)])
  · refine p256FeInv_gen hMul hSqr hSqrN hm fun _ hm => ?_
    refine callMulAliasB hMul (by fperm! [jacMem, jacAny, affMem, affAny]) fun m' hm' => ?_
    exact hk m' (by unfold montInvChain; sep_frame hm' using [feMem6_to_wsMem6' (ws := ws)])

private theorem jacMem_canonical {p : BitVec 64} {P : JacPt} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (jacMem p P ⋆ R) m) : P.canonical := by
  obtain ⟨_, _, _, hX, _⟩ := feMem_elim (fperm% [jacMem] h :
    (feMem p P.X ⋆ (feMem (p + 32#64) P.Y ⋆ (feMem (p + 64#64) P.Z ⋆ R))) m)
  obtain ⟨_, _, _, hY, _⟩ := feMem_elim (fperm% [jacMem] h :
    (feMem (p + 32#64) P.Y ⋆ (feMem p P.X ⋆ (feMem (p + 64#64) P.Z ⋆ R))) m)
  obtain ⟨_, _, _, hZ, _⟩ := feMem_elim (fperm% [jacMem] h :
    (feMem (p + 64#64) P.Z ⋆ (feMem p P.X ⋆ (feMem (p + 32#64) P.Y ⋆ R))) m)
  exact ⟨hX, hY, hZ⟩

theorem affMem_lt {p : BitVec 64} {x y : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (affMem p x y ⋆ R) m) : x < p256 ∧ y < p256 := by
  obtain ⟨xs, _, _, hx, h2⟩ :=
    feMem_elim (fperm% [affMem] h : (feMem p x ⋆ (feMem (p + 32#64) y ⋆ R)) m)
  obtain ⟨_, _, _, hy, _⟩ := feMem_elim (fperm% h2 : (feMem (p + 32#64) y ⋆ (array64 p xs ⋆ R)) m)
  exact ⟨hx, hy⟩

/-- WP functional correctness for `p256_point_neg(out, pp)` (disjoint and `out = pp`). -/
theorem p256PointNeg_correct (Γ : Env)
    (hOpp : ∀ args m Q X, p256OppSpec args m Q X → Γ "p256_opp" [i64, i64] [] args m Q X) :
    ∀ args m Q X, p256PointNegSpec args m Q X → Func.spec Γ p256PointNeg args m Q X := by
  rintro ⟨out, pp, ⟨⟩⟩ m Q X (⟨P, R, hm, hk⟩ | ⟨rfl, P, R, hm, hk⟩)
  · have hP : P.canonical := jacMem_canonical (fperm% hm : (jacMem pp P ⋆ (jacAny out ⋆ R)) m)
    dsimp only [Func.spec, Func.wp, p256PointNeg]; rw [jacMem_eq, jacAny_eq] at hm
    step_hm copy4K_step
    refine wp_offsetK_step out 32#64 _ <| wp_offsetK_step pp 32#64 _ ?_
    step_hm callOppDisj hOpp
    refine wp_offsetK_step out 64#64 _ <| wp_offsetK_step pp 64#64 _ ?_
    refine copy4K_step (by fperm!) fun m' hm' => hk m' (by
      simp only [jacNeg, Nat.mod_eq_of_lt hP.1, Nat.mod_eq_of_lt hP.2.2]
      exact fperm% [jacMem] hm')
  · have hP : P.canonical := jacMem_canonical hm
    dsimp only [Func.spec, Func.wp, p256PointNeg]; rw [jacMem_eq] at hm
    step_hm copy4K_alias_step
    refine wp_offsetK_step out 32#64 _ <| wp_offsetK_step out 32#64 _ ?_
    step_hm callOppAlias hOpp
    refine wp_offsetK_step out 64#64 _ <| wp_offsetK_step out 64#64 _ ?_
    refine copy4K_alias_step (by fperm!) fun m' hm' => hk m' (by
      simp only [jacNeg, Nat.mod_eq_of_lt hP.1, Nat.mod_eq_of_lt hP.2.2]
      exact fperm% [jacMem] hm')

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
  dsimp only [Func.spec, Func.wp, p256PointDouble]; rw [jacMem_eq, wsMem_6_eq] at hm
  refine wp_offsetK_step pp 0#64 _ <| wp_offsetK_step pp 32#64 _ <| wp_offsetK_step pp 64#64 _ <|
    wp_offsetK_step ws 0#64 _ <| wp_offsetK_step ws 32#64 _ <| wp_offsetK_step ws 64#64 _ <|
    wp_offsetK_step ws 96#64 _ <| wp_offsetK_step ws 128#64 _ <| wp_offsetK_step ws 160#64 _ ?_
  rw [BitVec.add_zero, BitVec.add_zero]
  step_hm callSqrDisj hSqr; step_hm callSqrDisj hSqr; step_hm callMulDisj hMul
  step_hm callSubDisj hSub; step_hm callAddDisj hAdd; step_hm callMulDisj hMul
  step_hm callAddSameOv hAdd; step_hm callAddAliasA hAdd; step_hm callAddSameOv hAdd
  step_hm callAddAliasAB hAdd; step_hm callAddSameOv hAdd; step_hm callSqrOv hSqr
  step_hm callSubAliasA hSub; step_hm callAddOv hAdd; step_hm callSqrAlias hSqr
  step_hm callSubAliasA hSub; step_hm callSubAliasA hSub; step_hm callSqrOv hSqr
  step_hm callAddAliasAB hAdd; step_hm callAddAliasAB hAdd; step_hm callAddAliasAB hAdd
  step_hm callSubAliasA hSub; step_hm callMulAliasB hMul; step_hm callSubAliasA hSub
  exact hk _ (by
    unfold jacDoubleMont; rename_i hmLast
    fsep_apply [feMem_to_feAny' (p := ws), feMem_to_feAny' (p := ws + 32#64),
      feMem_to_feAny' (p := ws + 96#64)] at hmLast
    exact fperm% [jacMem] hmLast)

/-- WP functional correctness for `p256_point_double(out, pp, ws)` (disjoint and `out = pp`). -/
theorem p256PointDouble_correct (Γ : Env)
    (hMul : ∀ args m Q X, p256MulSpec args m Q X → Γ "p256_mul" [i64, i64, i64] [] args m Q X)
    (hSqr : ∀ args m Q X, p256SqrSpec args m Q X → Γ "p256_sqr" [i64, i64] [] args m Q X)
    (hAdd : ∀ args m Q X, p256AddEccSpec args m Q X → Γ "p256_add" [i64, i64, i64] [] args m Q X)
    (hSub : ∀ args m Q X, p256SubSpec args m Q X → Γ "p256_sub" [i64, i64, i64] [] args m Q X) :
    ∀ args m Q X, p256PointDoubleSpec args m Q X → Func.spec Γ p256PointDouble args m Q X := by
  rintro ⟨out, pp, ws, ⟨⟩⟩ m Q X (⟨P, R, hm, hk⟩ | ⟨rfl, P, R, hm, hk⟩)
  · refine p256PointDouble_gen hMul hSqr hAdd hSub (R := jacAny out ⋆ R) (fperm% hm) fun _ hm => ?_
    rw [jacAny_eq] at hm; step_hm copy4K_step
    refine wp_offsetK_step out 32#64 _ <| copy4K_step (by fperm!) fun _ hm => ?_
    refine wp_offsetK_step out 64#64 _ <| copy4K_step (by fperm!) fun m' hm' => hk m' (by
      fsep_apply [feMem_to_feAny' (p := ws + 64#64), feMem_to_feAny' (p := ws + 128#64),
        feMem_to_feAny' (p := ws + 160#64)] at hm'
      rw [wsMem_6_eq]; exact fperm% [jacMem] hm')
  · refine p256PointDouble_gen hMul hSqr hAdd hSub hm fun _ hm => ?_
    rw [jacMem_eq] at hm; step_hm copy4K_ov
    refine wp_offsetK_step out 32#64 _ <| copy4K_ov (by fperm!) fun _ hm => ?_
    refine wp_offsetK_step out 64#64 _ <| copy4K_ov (by fperm!) fun m' hm' => hk m' (by
      fsep_apply [feMem_to_feAny' (p := ws + 64#64), feMem_to_feAny' (p := ws + 128#64),
        feMem_to_feAny' (p := ws + 160#64)] at hm'
      rw [wsMem_6_eq]; exact fperm% [jacMem] hm')

private theorem callPointDoubleDisj {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hDbl : ∀ args m Q X, p256PointDoubleSpec args m Q X →
      Γ "p256_point_double" [i64, i64, i64] [] args m Q X)
    {out pp ws : BitVec 64} {P : JacPt} {R : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hm : (jacAny out ⋆ jacMem pp P ⋆ wsMem 6 ws ⋆ R) m)
    (hk : ∀ m', (jacMem out (jacDoubleMont P) ⋆ jacMem pp P ⋆ wsMem 6 ws ⋆ R) m' →
      wp Γ Q X k m') :
    wp Γ Q X (callVoid3K "p256_point_double" out pp ws k) m :=
  wp_void_call (hDbl _ m _ _ (Or.inl ⟨P, R, hm, fun _ h => h⟩)) hk

theorem callPointDoubleAlias {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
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
  dsimp only [Func.spec, Func.wp, p256PointAdd]; rw [wsMem_12_eq] at hm
  refine wp_offsetK_step ws 288#64 _ ?_
  refine callPointDoubleDisj hDbl (by fperm!) fun _ hm => ?_
  have h224 : (ws + 192#64) + 32#64 = ws + 224#64 := by rw [BitVec.add_assoc]; rfl
  have h256 : (ws + 192#64) + 64#64 = ws + 256#64 := by rw [BitVec.add_assoc]; rfl
  rw [jacMem_eq (p := pp), jacMem_eq (p := pq), jacAny_eq (p := ws + 192#64), h224, h256,
    wsMem_6_eq] at hm
  refine wp_offsetK_step pp 0#64 _ <| wp_offsetK_step pp 32#64 _ <| wp_offsetK_step pp 64#64 _ <|
    wp_offsetK_step pq 0#64 _ <| wp_offsetK_step pq 32#64 _ <| wp_offsetK_step pq 64#64 _ <|
    wp_offsetK_step ws 0#64 _ <| wp_offsetK_step ws 32#64 _ <| wp_offsetK_step ws 64#64 _ <|
    wp_offsetK_step ws 96#64 _ <| wp_offsetK_step ws 128#64 _ <| wp_offsetK_step ws 160#64 _ <|
    wp_offsetK_step ws 192#64 _ <| wp_offsetK_step ws 224#64 _ <| wp_offsetK_step ws 256#64 _ ?_
  rw [BitVec.add_zero, BitVec.add_zero, BitVec.add_zero]
  step_hm callSqrDisj hSqr; step_hm callSqrDisj hSqr; step_hm callMulDisj hMul
  step_hm callMulDisj hMul; step_hm callMulAliasA hMul; step_hm callMulDisj hMul
  step_hm callMulAliasA hMul; step_hm callMulDisj hMul
  step_hm callSubOv hSub; step_hm callSubOv hSub
  refine isZero4K_step (by fperm! [jacMem, jacAny, affMem, affAny]) ?_
  refine isZero4K_step (by fperm! [jacMem, jacAny, affMem, affAny]) ?_
  sym =>
    fstep
    tactic =>
      refine isZero4K_step (by fperm! [jacMem, jacAny, affMem, affAny]) ?_
      refine isZero4K_step (by fperm! [jacMem, jacAny, affMem, affAny]) ?_
      step_hm callSqrOv hSqr; step_hm callMulOv hMul; step_hm callMulAliasA hMul
      step_hm callSqrOv hSqr; step_hm callSubDisj hSub
      step_hm callSubAliasA hSub; step_hm callSubAliasA hSub; step_hm callSubAliasA hSub
      step_hm callMulAliasB hMul; step_hm callMulAliasA hMul; step_hm callSubDisj hSub
      step_hm callMulDisj hMul
      refine callMulAliasA hMul (by fperm! [jacMem, jacAny, affMem, affAny]) fun m28 hm => ?_
      have hmJac : (jacMem (ws + 192#64) (jacAddCoreMont P Qp).1 ⋆
          jacMem (ws + 288#64) (jacDoubleMont P) ⋆ jacMem pp P ⋆ jacMem pq Qp ⋆
          wsMem 6 ws ⋆ R) m28 := by
        unfold jacAddCoreMont; rw [jacMem_eq, h224, h256]
        sep_frame [jacMem] hm using [feMem6_to_wsMem6' (ws := ws)]
      refine pointSelectK_aliasA hSel (by fperm!) fun _ hm => ?_
      refine pointSelectK_aliasA hSel (by fperm!) fun m' hm' => ?_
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
      exact hk m' (by
        fsep_apply [jacMem_to_jacAny' (p := ws + 288#64)] at hm'
        exact fperm% hm')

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
  · have hPc := jacMem_canonical (by fperm hm : (jacMem pp P ⋆ _) m)
    have hQc := jacMem_canonical (by fperm hm : (jacMem pq Qp ⋆ _) m)
    refine p256PointAdd_gen hMul hSqr hSub hSel hDbl (R := jacAny out ⋆ R) (fperm% hm)
      fun _ hm => ?_
    refine pointSelectK_disj hSel (by fperm! [jacMem, jacAny]) fun m' hm' => hk m' (by
      rw [jacAddMont_of_canonical hPc hQc] at hm'
      fsep_apply [jacMem_to_jacAny' (p := ws + 192#64)] at hm'
      rw [wsMem_12_eq]; exact fperm% [jacMem, jacAny] hm')
  · have hPc := jacMem_canonical (by fperm hm : (jacMem out P ⋆ _) m)
    have hQc := jacMem_canonical (by fperm hm : (jacMem pq Qp ⋆ _) m)
    refine p256PointAdd_gen hMul hSqr hSub hSel hDbl hm fun _ hm => ?_
    refine pointSelectK_disj hSel (by apply jacAny_to_3; fperm!) fun m' hm' => hk m' (by
      rw [jacAddMont_of_canonical hPc hQc] at hm'
      fsep_apply [jacMem_to_jacAny' (p := ws + 192#64)] at hm'
      rw [wsMem_12_eq]; exact fperm% [jacMem, jacAny] hm')
  · have hPc := jacMem_canonical (by fperm hm : (jacMem pp P ⋆ _) m)
    have hQc := jacMem_canonical (by fperm hm : (jacMem out Qp ⋆ _) m)
    refine p256PointAdd_gen hMul hSqr hSub hSel hDbl hm fun _ hm => ?_
    refine pointSelectK_aliasB hSel (by fperm! [jacMem, jacAny]) fun m' hm' => hk m' (by
      rw [jacAddMont_of_canonical hPc hQc] at hm'
      fsep_apply [jacMem_to_jacAny' (p := ws + 192#64)] at hm'
      rw [wsMem_12_eq]; exact fperm% [jacMem, jacAny] hm')

theorem callPointAddDisj {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hAddPt : ∀ args m Q X, p256PointAddSpec args m Q X →
      Γ "p256_point_add" [i64, i64, i64, i64] [] args m Q X)
    {out pp pq ws : BitVec 64} {P Qp : JacPt} {R : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hm : (jacAny out ⋆ jacMem pp P ⋆ jacMem pq Qp ⋆ wsMem 12 ws ⋆ R) m)
    (hk : ∀ m', (jacMem out (jacAddMont P Qp) ⋆ jacMem pp P ⋆ jacMem pq Qp ⋆ wsMem 12 ws ⋆ R) m' →
      wp Γ Q X k m') :
    wp Γ Q X (callVoid4K "p256_point_add" out pp pq ws k) m :=
  wp_void_call (hAddPt _ m _ _ (Or.inl ⟨P, Qp, R, hm, fun _ h => h⟩)) hk

theorem callFeInvDisj {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hInv : ∀ args m Q X, p256FeInvSpec args m Q X →
      Γ "p256_fe_inv" [i64, i64, i64] [] args m Q X)
    {out pa ws : BitVec 64} {a : Nat} {R : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hm : (feAny out ⋆ feMem pa a ⋆ wsMem 6 ws ⋆ R) m)
    (hk : ∀ m', (feMem out (montInvChain a) ⋆ feMem pa a ⋆ wsMem 6 ws ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (callVoid3K "p256_fe_inv" out pa ws k) m :=
  wp_void_call (hInv _ m _ _ (Or.inl ⟨a, R, hm, fun _ h => h⟩)) hk

/-- Shared WP proof for the 256-iteration constant-time double-and-add loop shared verbatim by
`p256_scalarmult` and `p256_scalarmult_checked`. -/
theorem p256ScalarmultLoop_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {mInit : Mem 64}
    (k0 k1 k2 k3 ws : Val i64) {x y : Nat} {FrameRest : Mem 64 → Prop}
    {after : Expr Val Cont rs}
    (hSel : ∀ args m Q X, p256SelectznzSpec args m Q X →
      Γ "p256_selectznz" [i64, i64, i64, i64] [] args m Q X)
    (hDbl : ∀ args m Q X, p256PointDoubleSpec args m Q X →
      Γ "p256_point_double" [i64, i64, i64] [] args m Q X)
    (hAddPt : ∀ args m Q X, p256PointAddSpec args m Q X →
      Γ "p256_point_add" [i64, i64, i64, i64] [] args m Q X)
    (hmInit :
      let Pmont : JacPt :=
        ⟨montMul x p256R2, montMul y p256R2, if x = 0 ∧ y = 0 then 0 else p256RMod⟩
      (jacMem (ws + 480#64) JacPt.inf ⋆ jacMem (ws + 384#64) Pmont ⋆
        jacAny (ws + 576#64) ⋆ wsMem 12 ws ⋆ FrameRest) mInit)
    (hAfter : ∀ (FinalPt : JacPt) m',
      let Pmont : JacPt :=
        ⟨montMul x p256R2, montMul y p256R2, if x = 0 ∧ y = 0 then 0 else p256RMod⟩
      FinalPt = jacScalarMulLoopMont (limbsVal [k0, k1, k2, k3]) Pmont 256 JacPt.inf →
      (jacMem (ws + 480#64) FinalPt ⋆ jacMem (ws + 384#64) Pmont ⋆
        jacAny (ws + 576#64) ⋆ wsMem 12 ws ⋆ FrameRest) m' →
      wp Γ Q X after m') :
    wp Γ Q X
      (let pP : Val i64 := ws + 384
       let pAcc : Val i64 := ws + 480
       let pTmp : Val i64 := ws + 576
       tqbe {
         loop @lp(%rem:l = 256) -> @done() {
           %t:l = sub %rem, 1
           %bit:l <- extractBit4K(%k0, %k1, %k2, %k3, %t)
           call $p256_point_double(%pAcc:l, %pAcc:l, %ws:l)
           call $p256_point_add(%pTmp:l, %pAcc:l, %pP:l, %ws:l)
           use pointSelectK(%pAcc, %bit, %pAcc, %pTmp)
           %more:b = cnel %t, 0
           jnz %more, continue @lp(%t), break @done()
         }
         ⟨after⟩
       }) mInit := by
  let kVal := limbsVal [k0, k1, k2, k3]
  let Pmont : JacPt :=
    ⟨montMul x p256R2, montMul y p256R2, if x = 0 ∧ y = 0 then 0 else p256RMod⟩
  obtain ⟨FinalPt, hFinalPt⟩ :
      ∃ fp : JacPt, fp = jacScalarMulLoopMont kVal Pmont 256 JacPt.inf := ⟨_, rfl⟩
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
    (fun _ _ m' hmLoop => hAfter FinalPt m' hFinalPt hmLoop) ?_ ?_
  · rintro B L _ ⟨rem, ⟨⟩⟩ mCur hB hL ⟨rfl, hrem1, hrem256, acc, hInvEq, hmCur⟩
    dsimp only [Blocks.get]
    have ht_nat := bv_sub1_toNat hrem1
    sym =>
      fstep
      tactic =>
        dsimp only
        refine extractBit4K_step k0 k1 k2 k3 (rem - 1#64)
          (ht_nat.symm ▸ Nat.lt_of_lt_of_le (Nat.sub_lt hrem1 Nat.zero_lt_one) hrem256) _ ?_
        have hmDblIn : (jacMem (ws + 480#64) acc ⋆ wsMem 6 ws ⋆
            (wsMem 6 (ws + 192#64) ⋆ jacMem (ws + 384#64) Pmont ⋆
              jacAny (ws + 576#64) ⋆ FrameRest)) mCur := by
          rw [wsMem_12_split6] at hmCur; exact fperm% hmCur
        refine callPointDoubleAlias hDbl hmDblIn fun m1 hm1 => ?_
        have hmAddIn : (jacAny (ws + 576#64) ⋆
            jacMem (ws + 480#64) (jacDoubleMont acc) ⋆
            jacMem (ws + 384#64) Pmont ⋆ wsMem 12 ws ⋆ FrameRest) m1 := by
          rw [wsMem_12_split6]; exact fperm% hm1
        refine callPointAddDisj hAddPt hmAddIn fun m2 hm2 => ?_
        refine pointSelectK_aliasA hSel (by fperm! [jacMem, jacAny, affMem, affAny])
          fun m3 hm3 => ?_
        have hnextEq :
            (if BitVec.ofNat 64 ((kVal / 2 ^ (rem - 1#64).toNat) % 2) = 0#64
              then jacDoubleMont acc
              else jacAddMont (jacDoubleMont acc) Pmont) =
            jacScalarStepMont ((kVal / 2 ^ (rem.toNat - 1)) % 2) Pmont acc := by
          rw [ht_nat]; unfold jacScalarStepMont
          have hiff : BitVec.ofNat 64 ((kVal / 2 ^ (rem.toNat - 1)) % 2) = 0#64 ↔
              (kVal / 2 ^ (rem.toNat - 1)) % 2 = 0 :=
            ⟨fun h => by
              have hlt64 := Nat.lt_trans (Nat.mod_lt (kVal / 2 ^ (rem.toNat - 1)) (by decide))
                (by decide : 2 < 2 ^ 64)
              simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64,
                show (0#64 : BitVec 64).toNat = 0 from rfl] using congrArg BitVec.toNat h,
             fun h => by rw [h]⟩
          by_cases hb : (kVal / 2 ^ (rem.toNat - 1)) % 2 = 0 <;> simp [hb, mt hiff.mp]
        rw [hnextEq] at hm3
        have hstepEq : jacScalarMulLoopMont kVal Pmont (rem.toNat - 1)
            (jacScalarStepMont ((kVal / 2 ^ (rem.toNat - 1)) % 2) Pmont acc) = FinalPt := by
          rw [← hInvEq]; conv => rhs; rw [(Nat.sub_add_cancel hrem1).symm]
          exact (jacScalarMulLoopMont_succ kVal Pmont (rem.toNat - 1) acc).symm
        sym =>
          fsteps
          all_goals tactic =>
            first
            | (have ⟨hpos, _⟩ := bv_sub1_pos hrem1 (by simp_all)
               exact hL (rem - 1#64).toNat (rem - 1#64, ()) m3
                 (ht_nat.symm ▸ Nat.sub_lt hrem1 Nat.zero_lt_one)
                 ⟨rfl, hpos, ht_nat.symm ▸ Nat.le_trans (Nat.sub_le _ 1) hrem256,
                   _, by rwa [ht_nat], by
                     fsep_apply [jacMem_to_jacAny' (p := ws + 576#64)] at hm3
                     exact fperm% [jacMem] hm3⟩)
            | (have h1 := bv_sub1_eq_one hrem1 (by simp_all)
               rw [h1, Nat.sub_self] at hstepEq
               change jacScalarStepMont _ Pmont acc = FinalPt at hstepEq
               rw [h1, Nat.sub_self, hstepEq] at hm3
               fsep_apply [jacMem_to_jacAny' (p := ws + 576#64)] at hm3
               exact fperm% [jacMem] hm3)
  · intro _ L _ hL
    exact hL 256 (256#64, ()) mInit ⟨rfl, by decide, by decide, JacPt.inf, hFinalPt.symm, hmInit⟩

/-- Shared 5-step affine Montgomery conversion tail (`Z^-2`, `Z^-3`, `X * Z^-2`, `Y * Z^-3`,
`pCst := 1`) after `p256_fe_inv` + `pTmpY/pTmpZ` offsets. -/
theorem p256AffineConvertTail_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m1 : Mem 64}
    (ws : Val i64) {FinalPt : JacPt} {FrameTail : Mem 64 → Prop}
    {after : Expr Val Cont rs}
    (hMul : ∀ args m Q X, p256MulSpec args m Q X → Γ "p256_mul" [i64, i64, i64] [] args m Q X)
    (hSqr : ∀ args m Q X, p256SqrSpec args m Q X → Γ "p256_sqr" [i64, i64] [] args m Q X)
    (hm1 : (feMem (ws + 576#64) (montInvChain FinalPt.Z) ⋆
      feMem (ws + 480#64 + 64#64) FinalPt.Z ⋆ wsMem 6 ws ⋆
      feMem (ws + 480#64) FinalPt.X ⋆ feMem (ws + 480#64 + 32#64) FinalPt.Y ⋆
      feAny (ws + 576#64 + 32#64) ⋆ feAny (ws + 576#64 + 64#64) ⋆
      feAny (ws + 672#64) ⋆ FrameTail) m1)
    (hAfter : ∀ m6,
      (wsMem 6 ws ⋆
        feMem (ws + 576#64 + 32#64) (montMul FinalPt.X (montSqr (montInvChain FinalPt.Z))) ⋆
        feMem (ws + 576#64 + 64#64)
          (montMul FinalPt.Y
            (montMul (montSqr (montInvChain FinalPt.Z)) (montInvChain FinalPt.Z))) ⋆
        feMem (ws + 672#64) 1 ⋆ feMem (ws + 480#64) FinalPt.X ⋆
        feMem (ws + 480#64 + 32#64) FinalPt.Y ⋆ feMem (ws + 480#64 + 64#64) FinalPt.Z ⋆
        feMem (ws + 576#64) (montInvChain FinalPt.Z) ⋆ FrameTail) m6 →
      wp Γ Q X after m6) :
    wp Γ Q X
      (let pAcc : Val i64 := ws + 480
       let pTmp : Val i64 := ws + 576
       let pCst : Val i64 := ws + 672
       let pAccY : Val i64 := pAcc + 32
       let pTmpY : Val i64 := pTmp + 32
       let pTmpZ : Val i64 := pTmp + 64
       tqbe {
         call $p256_sqr(%pTmpY:l, %pTmp:l)
         call $p256_mul(%pTmpZ:l, %pTmpY:l, %pTmp:l)
         call $p256_mul(%pTmpY:l, %pAcc:l, %pTmpY:l)
         call $p256_mul(%pTmpZ:l, %pAccY:l, %pTmpZ:l)
         use storeConst4K(%pCst, ⟨1#64⟩, ⟨0#64⟩, ⟨0#64⟩, ⟨0#64⟩)
         ⟨after⟩
       }) m1 := by
  have hm : (feAny (ws + 576#64 + 32#64) ⋆ feMem (ws + 576#64) (montInvChain FinalPt.Z) ⋆
      (wsMem 6 ws ⋆ feMem (ws + 480#64) FinalPt.X ⋆ feMem (ws + 480#64 + 32#64) FinalPt.Y ⋆
       feMem (ws + 480#64 + 64#64) FinalPt.Z ⋆ feAny (ws + 576#64 + 64#64) ⋆
       feAny (ws + 672#64) ⋆ FrameTail)) m1 := fperm% hm1
  refine callSqrDisj hSqr hm fun _ hm => ?_
  step_hm callMulDisj hMul; step_hm callMulAliasB hMul; step_hm callMulAliasB hMul
  refine storeConst4K_step (v := 1) (by decide) (by decide)
    (by fperm! [jacMem, jacAny, affMem, affAny]) fun m6 hm6 => ?_
  exact hAfter m6 (fperm% hm6)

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
  have hxyLt : x < p256 ∧ y < p256 := affMem_lt (by fperm hm : (affMem ppt x y ⋆ _) m)
  dsimp only [Func.spec, Func.wp, p256Scalarmult]
  refine load4K_spec (m := m) (p := pscalar) k0 k1 k2 k3
    (R := affAny out ⋆ affMem ppt x y ⋆ wsMem 22 ws ⋆ R) (fperm% hm) ?_
  rw [wsMem_22_eq, wsMem_12_eq, wsMem_6_eq, jacAny_eq (p := ws + 384#64), affMem_eq] at hm
  sym =>
    fstep; fstep; fstep; fstep
    tactic =>
      dsimp only
      refine storeConst4K_step (v := p256R2)
        (by rw [limbsVal4_eq]; exact r2Mod_limbs_val) p256R2_lt
        (by fperm! [jacMem, jacAny, affMem, affAny]) fun _ hm => ?_
      refine callMulDisj hMul (by fperm! [jacMem, jacAny, affMem, affAny]) fun m1 hm => ?_
      sym =>
        fstep; fstep
        tactic =>
          dsimp only
          step_hm callMulDisj hMul
          refine isZero8K_step (by fperm! [jacMem, jacAny, affMem, affAny]) ?_
          refine storeConst4K_step (v := p256RMod)
            (by rw [limbsVal4_eq]; exact rMod_limbs_val) p256RMod_lt
            (by apply feAny_to_1; fperm! [jacMem, jacAny, affMem, affAny]) fun m4 hm => ?_
          refine storeConst4K_step (v := 0) (by decide) p256_pos
            (by fperm! [jacMem, jacAny, affMem, affAny]) fun m5 hm => ?_
          sym =>
            fstep
            tactic =>
              dsimp only
              refine callSelectDisj hSel (by fperm! [jacMem, jacAny, affMem, affAny]) fun _ hm => ?_
              have hzVal : (if (if x = 0 ∧ y = 0 then 1#64 else 0#64) = 0#64 then p256RMod else 0) =
                  (if x = 0 ∧ y = 0 then 0 else p256RMod) := by
                by_cases h0 : x = 0 ∧ y = 0 <;> simp [h0]
              rw [hzVal] at hm
              refine storeConst4K_step (v := 0) (by decide) p256_pos
                (by fperm! [jacMem, jacAny, affMem, affAny]) fun m6 hm => ?_
              sym =>
                fstep
                tactic =>
                  dsimp only
                  refine storeConst4K_step (v := 0) (by decide) p256_pos
                    (by fperm! [jacMem, jacAny, affMem, affAny]) fun m7 hm => ?_
                  sym =>
                    fstep
                    tactic =>
                      dsimp only
                      refine storeConst4K_step (v := 0) (by decide) p256_pos
                        (by fperm! [jacMem, jacAny, affMem, affAny]) fun mInit hmInit => ?_
                      let FrameRest : Mem 64 → Prop :=
                        feAny (ws + 672#64) ⋆ affAny out ⋆
                          array64 pscalar [k0, k1, k2, k3] ⋆ affMem ppt x y ⋆ R
                      refine p256ScalarmultLoop_wp k0 k1 k2 k3 ws (x := x) (y := y)
                        (FrameRest := FrameRest) hSel hDbl hAddPt
                        (by dsimp only [JacPt.inf, FrameRest]
                            fsep_apply [feMem_to_feAny' (p := ws),
                              feMem_to_feAny' (p := ws + 672#64)] at hmInit
                            rw [jacMem_eq, jacMem_eq, wsMem_12_eq, wsMem_6_eq]
                            exact fperm% [jacAny, affAny, affMem] hmInit)
                        fun FinalPt m' hFinalPt hmLoop => ?_
                      have hmSplit :
                          (feAny (ws + 576#64) ⋆ feMem (ws + 480#64 + 64#64) FinalPt.Z ⋆
                            wsMem 6 ws ⋆
                            (wsMem 6 (ws + 192#64) ⋆ feMem (ws + 480#64) FinalPt.X ⋆
                             feMem (ws + 480#64 + 32#64) FinalPt.Y ⋆
                             feAny (ws + 576#64 + 32#64) ⋆ feAny (ws + 576#64 + 64#64) ⋆
                             jacAny (ws + 384#64) ⋆ FrameRest)) m' := by
                        fsep_apply [jacMem_to_jacAny' (p := ws + 384#64)] at hmLoop
                        rw [jacMem_eq (p := ws + 480#64), jacAny_eq (p := ws + 576#64),
                          wsMem_12_split6] at hmLoop
                        exact fperm% hmLoop
                      refine callFeInvDisj hInv hmSplit fun m1 hm => ?_
                      sym =>
                        fstep; fstep
                        tactic =>
                          dsimp only
                          refine p256AffineConvertTail_wp ws (FinalPt := FinalPt)
                            (FrameTail := wsMem 6 (ws + 192#64) ⋆ jacAny (ws + 384#64) ⋆
                              affAny out ⋆ array64 pscalar [k0, k1, k2, k3] ⋆ affMem ppt x y ⋆ R)
                            hMul hSqr (fperm% [FrameRest] hm)
                            fun m6 hm => ?_
                          rw [affAny_eq] at hm
                          step_hm callMulDisj hMul
                          sym =>
                            fstep
                            tactic =>
                              dsimp only
                              refine callMulDisj hMul (by fperm!) fun mEnd hmEnd => ?_
                              let kVal := limbsVal [k0, k1, k2, k3]
                              have hFinalEq :
                                  (montMul (montMul FinalPt.X
                                     (montSqr (montInvChain FinalPt.Z))) 1,
                                   montMul (montMul FinalPt.Y
                                     (montMul (montSqr (montInvChain FinalPt.Z))
                                       (montInvChain FinalPt.Z))) 1) =
                                  p256ScalarMul kVal x y := by
                                rw [hFinalPt, ← p256ScalarMulMont_eq_p256ScalarMul]
                                unfold p256ScalarMulMont jacToAffPairMont
                                rw [Nat.mod_eq_of_lt hxyLt.1, Nat.mod_eq_of_lt hxyLt.2,
                                  montMul_one, montMul_one]
                              have hpairX := congrArg Prod.fst hFinalEq
                              have hpairY := congrArg Prod.snd hFinalEq
                              dsimp only [montMul, montSqr] at hpairX hpairY hmEnd
                              rw [hpairX, hpairY] at hmEnd
                              apply hk mEnd
                              change (affMem out (p256ScalarMul kVal x y).1
                                  (p256ScalarMul kVal x y).2 ⋆
                                array64 pscalar [k0, k1, k2, k3] ⋆ affMem ppt x y ⋆
                                wsMem 22 ws ⋆ R) mEnd
                              rw [wsMem_22_eq, wsMem_12_split6, jacAny_eq (p := ws + 480#64),
                                jacAny_eq (p := ws + 576#64)]
                              fsep_apply [feMem_to_feAny' (p := ws + 480#64),
                                feMem_to_feAny' (p := ws + 480#64 + 32#64),
                                feMem_to_feAny' (p := ws + 480#64 + 64#64),
                                feMem_to_feAny' (p := ws + 576#64),
                                feMem_to_feAny' (p := ws + 576#64 + 32#64),
                                feMem_to_feAny' (p := ws + 576#64 + 64#64),
                                feMem_to_feAny' (p := ws + 672#64)] at hmEnd
                              exact fperm% [affMem, jacAny] hmEnd

/-! ### `p256_scalarmult_bytes` Wrapper Proof -/

theorem ltP256Ecc_borrow_iff {x0 x1 x2 x3 d0 d1 d2 d3 : BitVec 64} {w0 w1 w2 w3 : Bool}
    (h0 : d0.toNat + P256ADX.p256_0.toNat = x0.toNat + w0.toNat * 2 ^ 64)
    (h1 : d1.toNat + P256ADX.p256_1.toNat + w0.toNat = x1.toNat + w1.toNat * 2 ^ 64)
    (h2 : d2.toNat + P256ADX.p256_2.toNat + w1.toNat = x2.toNat + w2.toNat * 2 ^ 64)
    (h3 : d3.toNat + P256ADX.p256_3.toNat + w2.toNat = x3.toNat + w3.toNat * 2 ^ 64) :
    (w3 = true ↔ limbsVal [x0, x1, x2, x3] < p256) := by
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
  generalize limbsVal [d0, d1, d2, d3] = dv at hsum hd_lt
  generalize limbsVal [x0, x1, x2, x3] = xv at hsum hx_lt ⊢
  generalize (2 : Nat) ^ 256 = M at hsum hd_lt hx_lt hp_lt
  clear h0 h1 h2 h3 hsub hp
  cases w3
  · change dv + p256 = xv + 0 * M at hsum; rw [Nat.zero_mul, Nat.add_zero] at hsum
    exact ⟨fun h => absurd h Bool.false_ne_true,
      fun hlt => absurd (hsum ▸ Nat.le_add_left p256 dv) (Nat.not_le.mpr hlt)⟩
  · change dv + p256 = xv + 1 * M at hsum; rw [Nat.one_mul] at hsum
    exact ⟨fun _ => Nat.lt_of_add_lt_add_right
      (hsum ▸ Nat.add_comm M p256 ▸ Nat.add_lt_add_right hd_lt p256), fun _ => rfl⟩

theorem ltP256EccK_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (x0 x1 x2 x3 : BitVec 64) (k : Bool → Expr Val Cont rs)
    (hk : ∀ w : Bool, (w = true ↔ limbsVal [x0, x1, x2, x3] < p256) → wp Γ Q X (k w) m) :
    wp Γ Q X (ltP256EccK x0 x1 x2 x3 k) m :=
  Kit.ltLimbs4K_spec (by decide) x0 x1 x2 x3 k hk

theorem limbsVal_decodeLimbs64_32 {bs : List UInt8} (hlen : bs.length = 32) :
    limbsVal (decodeLimbs64 4 bs) = littleEndian bs :=
  Kit.limbsVal_decodeLimbs64 (n := 4) hlen

private theorem bytes64_eq_decodeBytesAux_32 {xs : List (BitVec 64)} {v : Nat}
    (hlen : xs.length = 4) (hv : limbsVal xs = v) :
    bytes64 xs = decodeBytesAux v 32 := by
  have hblen : (bytes64 xs).length = 32 := by rw [bytes64_length, hlen]
  have hle : littleEndian (bytes64 xs) = v := by rw [Kit.littleEndian_bytes64, hv]
  have hlt : v < 2 ^ (8 * 32) := by
    rw [← hle, ← hblen]; exact littleEndian_lt (bytes64 xs)
  have hrt := (decodeBytesAux_eq_iff v (bytes64 xs)).mpr
    (by rw [hblen, hle, Nat.mod_eq_of_lt hlt])
  rw [hblen] at hrt
  exact hrt.symm

theorem eq_At_to_feAny {p : BitVec 64} {bs : List UInt8} {m : Mem 64}
    (hlen : bs.length = 32) (hm : Eq (bs.At p) m) : feAny p m := by
  rw [eq_At_to_array64_n 4 (by decide) hlen] at hm
  exact ⟨decodeLimbs64 4 bs, decodeLimbs64_length 4 bs, hm⟩

private theorem feAny_to_eq_At {p : BitVec 64} {m : Mem 64} (hm : feAny p m) :
    ∃ bs : List UInt8, bs.length = 32 ∧ Eq (bs.At p) m := by
  rcases hm with ⟨xs, hlen, hmem⟩
  refine ⟨bytes64 xs, by rw [bytes64_length, hlen], ?_⟩
  rwa [← array64_eq_bytes64_At p xs (by rw [hlen]; decide)]

theorem eq_At_to_wsMem :
    ∀ (n : Nat) (p : BitVec 64) (bs : List UInt8) {m : Mem 64},
      bs.length = 32 * n → 32 * n < 2 ^ 64 → Eq (bs.At p) m → wsMem n p m
  | 0, p, bs, _, hlen, _, hm => by
      have hnil : bs = [] := List.eq_nil_of_length_eq_zero hlen
      subst hnil; change emp _
      rw [← eq_empty_eq_emp, ← list_At_nil_eq_empty p]; exact hm
  | n + 1, p, bs, m, hlen, hlt, hm => by
      have h32 : (bs.take 32).length = 32 :=
        List.length_take_of_le (hlen.symm ▸ Nat.mul_succ 32 n ▸ Nat.le_add_left 32 _)
      have hdrop : (bs.drop 32).length = 32 * n := by
        rw [List.length_drop, hlen, Nat.mul_succ, Nat.add_sub_cancel]
      have hsplit : bs = bs.take 32 ++ bs.drop 32 := (List.take_append_drop 32 bs).symm
      rw [hsplit] at hm
      have hsep := Mem.At_append_sep (bs.take 32) (bs.drop 32) p
        (by rw [h32, hdrop, Nat.add_comm, ← Nat.mul_succ]; exact Nat.le_of_lt hlt)
      rw [hsep, h32] at hm
      exact Std.ExtHashMap.sep_mono (fun _ => eq_At_to_feAny h32)
        (fun _ => eq_At_to_wsMem n (p + 32#64) (bs.drop 32) hdrop
          (Nat.lt_of_le_of_lt (Nat.mul_succ 32 n ▸ Nat.le_add_right _ 32) hlt)) hm

theorem wsMem_to_eq_At :
    ∀ (n : Nat) (p : BitVec 64) {m : Mem 64},
      32 * n < 2 ^ 64 → wsMem n p m →
      ∃ bs : List UInt8, bs.length = 32 * n ∧ Eq (bs.At p) m
  | 0, p, _, _, hm => by
      refine ⟨[], rfl, ?_⟩; change emp _ at hm
      rw [← eq_empty_eq_emp, ← list_At_nil_eq_empty p] at hm; exact hm
  | n + 1, p, m, hlt, hm => by
      have h1 : ((fun m1 => ∃ b1 : List UInt8, b1.length = 32 ∧ Eq (b1.At p) m1) ⋆
          (fun m2 => ∃ b2 : List UInt8, b2.length = 32 * n ∧ Eq (b2.At (p + 32#64)) m2)) m :=
        Std.ExtHashMap.sep_mono (fun _ => feAny_to_eq_At)
          (fun _ => wsMem_to_eq_At n (p + 32#64)
            (Nat.lt_of_le_of_lt (Nat.mul_succ 32 n ▸ Nat.le_add_right _ 32) hlt)) hm
      obtain ⟨b1, h2⟩ := sep_ex_l.mp h1; obtain ⟨hb1, h3⟩ := sep_pure_l.mp h2
      obtain ⟨b2, h4⟩ := sep_ex_r.mp h3; obtain ⟨hb2, h5⟩ := sep_pure_r.mp h4
      have hlenSum : 32 + 32 * n = 32 * (n + 1) := by rw [Nat.mul_succ, Nat.add_comm]
      refine ⟨b1 ++ b2, by rw [List.length_append, hb1, hb2, hlenSum], ?_⟩
      have hsep := Mem.At_append_sep b1 b2 p
        (by rw [hb1, hb2, hlenSum]; exact Nat.le_of_lt hlt)
      rw [hsep, hb1]; exact h5

theorem eq_At_64_split {p : BitVec 64} {bs : List UInt8} (hlen : bs.length = 64) :
    Eq (bs.At p) =
      (array64 p (decodeLimbs64 4 (bs.take 32)) ⋆
       array64 (p + 32#64) (decodeLimbs64 4 (bs.drop 32))) := by
  have h1 : (bs.take 32).length = 32 := List.length_take_of_le (hlen.symm ▸ by decide)
  have h2 : (bs.drop 32).length = 32 := by rw [List.length_drop, hlen]
  conv => lhs; rw [← List.take_append_drop 32 bs]
  rw [Mem.At_append_sep (bs.take 32) (bs.drop 32) p (by rw [h1, h2]; decide), h1,
    eq_At_to_array64_n 4 (by decide) h1, eq_At_to_array64_n 4 (by decide) h2]

theorem feMem_to_eq_At {p : BitVec 64} {v : Nat} {m : Mem 64} (hm : feMem p v m) :
    Eq ((decodeBytesAux v 32).At p) m := by
  rcases hm with ⟨xs, hxs, hv, _, hmx⟩
  rwa [array64_eq_bytes64_At p xs (by rw [hxs]; decide), bytes64_eq_decodeBytesAux_32 hxs hv] at hmx

theorem affMem_to_eq_At {p : BitVec 64} {x y : Nat} {m : Mem 64} (hm : affMem p x y m) :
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
  have hRej : ¬ (sBs.length = 32 ∧ ptBs.length = 64 ∧ out0.length = 768 ∧
      littleEndian (ptBs.take 32) < p256 ∧ littleEndian (ptBs.drop 32) < p256) →
      Q (0#64, ()) m := fun hneg =>
    hk 0#64 out0 m rfl (Or.inl rfl)
      ⟨fun h => absurd h (by decide), fun h => absurd h hneg⟩
      (fun h => absurd h (by decide)) (fun _ => rfl) (fperm% hm)
  dsimp only [Func.spec, Func.wp, p256ScalarmultBytes]
  sym =>
    fsteps
    all_goals tactic =>
      first
      | (apply hRej; intro h
         have e1 := (bv64_ofNat_eq_iff hsLe (by decide)).mpr h.1
         have e2 := (bv64_ofNat_eq_iff hptLe (by decide)).mpr h.2.1
         have e3 := (bv64_ofNat_eq_iff hoLe (by decide)).mpr h.2.2.1
         simp_all)
      | (have hs32 : sBs.length = 32 := (bv64_ofNat_eq_iff hsLe (by decide)).mp (by simp_all)
         have hp64 : ptBs.length = 64 := (bv64_ofNat_eq_iff hptLe (by decide)).mp (by simp_all)
         have ho768 : out0.length = 768 := (bv64_ofNat_eq_iff hoLe (by decide)).mp (by simp_all)
         have hptSplit := eq_At_64_split (p := ppt) hp64
         have hmPt : (array64 ppt (decodeLimbs64 4 (ptBs.take 32)) ⋆
             array64 (ppt + 32#64) (decodeLimbs64 4 (ptBs.drop 32)) ⋆
             Eq (sBs.At pscalar) ⋆ Eq (out0.At pout) ⋆ R) m := by
           have hm1 : (Eq (ptBs.At ppt) ⋆ Eq (sBs.At pscalar) ⋆ Eq (out0.At pout) ⋆ R) m :=
             fperm% hm
           rw [hptSplit] at hm1; exact fperm% hm1
         obtain ⟨x0, x1, x2, x3, hxEq⟩ := list4_bv_eq (decodeLimbs64_length 4 (ptBs.take 32))
         obtain ⟨y0, y1, y2, y3, hyEq⟩ := list4_bv_eq (decodeLimbs64_length 4 (ptBs.drop 32))
         have hxVal : limbsVal [x0, x1, x2, x3] = littleEndian (ptBs.take 32) := by
           rw [← hxEq]
           exact limbsVal_decodeLimbs64_32 (List.length_take_of_le (hp64.symm ▸ by decide))
         have hyVal : limbsVal [y0, y1, y2, y3] = littleEndian (ptBs.drop 32) := by
           rw [← hyEq]; exact limbsVal_decodeLimbs64_32 (by rw [List.length_drop, hp64])
         rw [hxEq, hyEq] at hmPt
         refine load4K_spec x0 x1 x2 x3 (R := array64 (ppt + 32#64) [y0, y1, y2, y3] ⋆
           Eq (sBs.At pscalar) ⋆ Eq (out0.At pout) ⋆ R) (fperm% hmPt) ?_
         refine ltP256EccK_spec x0 x1 x2 x3 _ fun wx hwx => ?_
         refine ⟨fun hwxT => ?_, fun hwxF => hRej fun h =>
           Bool.false_ne_true (hwxF.symm.trans (hwx.mpr (by rw [hxVal]; exact h.2.2.2.1)))⟩
         have hxLt : littleEndian (ptBs.take 32) < p256 := by
           rw [← hxVal]; exact hwx.mp (by simpa using hwxT)
         sym =>
           fstep
           tactic =>
             refine load4K_spec y0 y1 y2 y3 (R := array64 ppt [x0, x1, x2, x3] ⋆
               Eq (sBs.At pscalar) ⋆ Eq (out0.At pout) ⋆ R) (fperm% hmPt) ?_
             refine ltP256EccK_spec y0 y1 y2 y3 _ fun wy hwy => ?_
             refine ⟨fun hwyT => ?_, fun hwyF => hRej fun h =>
               Bool.false_ne_true (hwyF.symm.trans (hwy.mpr (by rw [hyVal]; exact h.2.2.2.2)))⟩
             have hyLt : littleEndian (ptBs.drop 32) < p256 := by
               rw [← hyVal]; exact hwy.mp (by simpa using hwyT)
             sym =>
               fstep
               tactic =>
                 have hmOutSplit : (affAny pout ⋆ wsMem 22 (pout + 64#64) ⋆
                     Eq (sBs.At pscalar) ⋆ Eq (ptBs.At ppt) ⋆ R) m := by
                   have hws24 : (wsMem 24 pout ⋆ (Eq (sBs.At pscalar) ⋆ Eq (ptBs.At ppt) ⋆ R)) m :=
                     sep_mono_left (fun _ h => eq_At_to_wsMem 24 pout out0 ho768 (by decide) h)
                       (fperm% hm)
                   have hws24_eq : wsMem 24 pout = (affAny pout ⋆ wsMem 22 (pout + 64#64)) := by
                     simp only [wsMem, affAny, BitVec.add_assoc, sep_assoc]; rfl
                   rw [hws24_eq] at hws24; exact fperm% hws24
                 have hsArr : Eq (sBs.At pscalar) = array64 pscalar (decodeLimbs64 4 sBs) :=
                   eq_At_to_array64_n 4 (by decide) hs32
                 have hmCall : (affAny pout ⋆ array64 pscalar (decodeLimbs64 4 sBs) ⋆
                     affMem ppt (littleEndian (ptBs.take 32)) (littleEndian (ptBs.drop 32)) ⋆
                     wsMem 22 (pout + 64#64) ⋆ R) m := by
                   rw [hsArr, hptSplit, hxEq, hyEq] at hmOutSplit
                   have hmB : ((array64 ppt [x0, x1, x2, x3] ⋆
                       array64 (ppt + 32#64) [y0, y1, y2, y3]) ⋆
                       (affAny pout ⋆ array64 pscalar (decodeLimbs64 4 sBs) ⋆
                         wsMem 22 (pout + 64#64) ⋆ R)) m := fperm% hmOutSplit
                   have hmC := sep_mono_left
                     (P' := affMem ppt (littleEndian (ptBs.take 32)) (littleEndian (ptBs.drop 32)))
                     (fun _ => Std.ExtHashMap.sep_mono
                       (P' := feMem ppt (littleEndian (ptBs.take 32)))
                       (Q' := feMem (ppt + 32#64) (littleEndian (ptBs.drop 32)))
                       (fun _ h1 => ⟨[x0, x1, x2, x3], rfl, hxVal, hxLt, h1⟩)
                       (fun _ h2 => ⟨[y0, y1, y2, y3], rfl, hyVal, hyLt, h2⟩)) hmB
                   exact fperm% hmC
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
                 · refine ⟨decodeLimbs64 4 sBs, littleEndian (ptBs.take 32),
                     littleEndian (ptBs.drop 32), R, decodeLimbs64_length 4 sBs, hmCall,
                     fun m' hres => ?_⟩
                   rwa [limbsVal_decodeLimbs64_32 hs32] at hres
                 · have hmOut64 : (Eq ((decodeBytesAux ox 32 ++ decodeBytesAux oy 32).At pout) ⋆
                       wsMem 22 (pout + 64#64) ⋆ Eq (sBs.At pscalar) ⋆
                       Eq (ptBs.At ppt) ⋆ R) m' := by
                     have h1 : (affMem pout ox oy ⋆ (wsMem 22 (pout + 64#64) ⋆
                         array64 pscalar (decodeLimbs64 4 sBs) ⋆
                         affMem ppt (littleEndian (ptBs.take 32))
                           (littleEndian (ptBs.drop 32)) ⋆ R)) m' := by
                       dsimp only [PostSM] at hm'; exact fperm% hm'
                     have h2 := sep_mono_left
                       (P' := Eq ((decodeBytesAux ox 32 ++ decodeBytesAux oy 32).At pout))
                       (fun _ h => affMem_to_eq_At h) h1
                     have hptBack : ∀ m0, affMem ppt (littleEndian (ptBs.take 32))
                         (littleEndian (ptBs.drop 32)) m0 → Eq (ptBs.At ppt) m0 := fun m0 haff => by
                       have hdec := affMem_to_eq_At haff
                       have hrt : ∀ {l : List UInt8}, l.length = 32 →
                           decodeBytesAux (littleEndian l) 32 = l := fun {l} hl => by
                         simpa [hl] using (decodeBytesAux_eq_iff (littleEndian l) l).mpr
                           (Nat.mod_eq_of_lt (littleEndian_lt l))
                       rw [hrt (List.length_take_of_le (hp64.symm ▸ by decide)),
                         hrt (by rw [List.length_drop, hp64]), List.take_append_drop] at hdec
                       exact hdec
                     rw [← hsArr] at h2
                     exact fperm% (sep_mono_left hptBack (fperm% h2 :
                       (affMem ppt (littleEndian (ptBs.take 32)) (littleEndian (ptBs.drop 32)) ⋆
                         (Eq ((decodeBytesAux ox 32 ++ decodeBytesAux oy 32).At pout) ⋆
                           wsMem 22 (pout + 64#64) ⋆ Eq (sBs.At pscalar) ⋆ R)) m'))
                   have hmWs : ((fun m0 => ∃ wsBs : List UInt8,
                         wsBs.length = 32 * 22 ∧ Eq (wsBs.At (pout + 64#64)) m0) ⋆
                       (Eq ((decodeBytesAux ox 32 ++ decodeBytesAux oy 32).At pout) ⋆
                         Eq (sBs.At pscalar) ⋆ Eq (ptBs.At ppt) ⋆ R)) m' :=
                     sep_mono_left (fun _ => wsMem_to_eq_At 22 (pout + 64#64) (by decide))
                       (fperm% hmOut64)
                   obtain ⟨wsBs, hWs1⟩ := sep_ex_l.mp hmWs
                   obtain ⟨hwsLen, hWs2⟩ := sep_pure_l.mp hWs1
                   let outHead := decodeBytesAux ox 32 ++ decodeBytesAux oy 32
                   have hHeadLen : outHead.length = 64 := by simp [outHead, decodeBytesAux_length]
                   have hOutAll : (Eq ((outHead ++ wsBs).At pout) ⋆
                       Eq (sBs.At pscalar) ⋆ Eq (ptBs.At ppt) ⋆ R) m' := by
                     have hsep := Mem.At_append_sep outHead wsBs pout
                       (by rw [hHeadLen, hwsLen]; decide)
                     rw [hHeadLen] at hsep
                     have hcomb' : ((Eq (outHead.At pout) ⋆ Eq (wsBs.At (pout + 64#64))) ⋆
                         (Eq (sBs.At pscalar) ⋆ Eq (ptBs.At ppt) ⋆ R)) m' := fperm% hWs2
                     rw [← hsep] at hcomb'; exact fperm% hcomb'
                   exact hk 1#64 (outHead ++ wsBs) m'
                     (by rw [List.length_append, hHeadLen, hwsLen, ho768])
                     (Or.inr rfl) ⟨fun _ => ⟨hs32, hp64, ho768, hxLt, hyLt⟩, fun _ => rfl⟩
                     (fun _ => by
                       rw [List.take_append_of_le_length (Nat.le_of_eq hHeadLen.symm),
                         List.take_of_length_le (Nat.le_of_eq hHeadLen)]; rfl)
                     (fun h => absurd h (by decide)) hOutAll)

/-! ## 6. Parametric `Func.Wf` & Closed `p256EccMod_ok : ModuleOk p256EccEnv p256EccMod` -/

theorem p256FeSqrN_wf : Func.Wf p256FeSqrN := by t_wf_reify
theorem p256FeInv_wf : Func.Wf p256FeInv := by t_wf_reify
theorem p256PointNeg_wf : Func.Wf p256PointNeg := by t_wf_reify
theorem p256PointDouble_wf : Func.Wf p256PointDouble := by t_wf_reify
theorem p256PointAdd_wf : Func.Wf p256PointAdd := by t_wf_reify
theorem p256Scalarmult_wf : Func.Wf p256Scalarmult := by t_wf_reify
theorem p256ScalarmultBytes_wf : Func.Wf p256ScalarmultBytes := by t_wf_reify

private theorem p256EccMod_checkAcyclic : p256EccMod.checkAcyclic = true := by rfl

/-- Closed module soundness for all 13 functions of `p256EccMod` linking merged `P256ADX` and
`P256AddSub` proofs directly (`<= std3`). -/
theorem p256EccMod_ok : ModuleOk p256EccEnv p256EccMod :=
  Module.moduleOk_of_checkAcyclic p256EccMod_checkAcyclic
    (by
      simp only [p256EccMod, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨p256Mul_wf, p256Sqr_wf, p256Add_wf, p256Sub_wf, p256Opp_wf, p256Selectznz_wf,
        p256FeSqrN_wf, p256FeInv_wf, p256PointNeg_wf, p256PointDouble_wf, p256PointAdd_wf,
        p256Scalarmult_wf, p256ScalarmultBytes_wf⟩)
    (by
      simp only [p256EccMod, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨p256_mul_correct p256EccEnv, p256_sqr_correct p256EccEnv,
        p256_add_ecc_correct p256EccEnv, p256_sub_correct p256EccEnv, p256_opp_correct p256EccEnv,
        p256_selectznz_correct p256EccEnv, p256FeSqrN_correct p256EccEnv (fun _ _ _ _ h => h),
        p256FeInv_correct p256EccEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h),
        p256PointNeg_correct p256EccEnv (fun _ _ _ _ h => h),
        p256PointDouble_correct p256EccEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
          (fun _ _ _ _ h => h) (fun _ _ _ _ h => h),
        p256PointAdd_correct p256EccEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
          (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h),
        p256Scalarmult_correct p256EccEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
          (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h),
        p256ScalarmultBytes_correct p256EccEnv (fun _ _ _ _ h => h)⟩)

end

end LeanQbe.T.Examples.FiatCrypto.P256Ecc
