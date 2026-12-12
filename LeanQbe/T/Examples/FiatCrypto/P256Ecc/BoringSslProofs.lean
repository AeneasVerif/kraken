module

public import LeanQbe.T.Examples.FiatCrypto.P256Ecc.BoringSslProgram
public import LeanQbe.T.Examples.FiatCrypto.P256Ecc.Proofs
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Arith
import LeanQbe.T.FlatLemmas

/-!
# BoringSSL-Fidelity NIST P-256 ECC Functional WP Proofs (`P256Ecc.BoringSslProofs`)

End-to-end `<= std3` (`0` `sorry`) functional WP correctness for all 10 hardened BoringSSL-fidelity
NIST P-256 functions extending `p256EccMod` into the 23-function module `p256BsslMod`:
1. `p256_point_on_curve`: branchless Montgomery-domain Weierstrass curve membership check.
2. `p256_scalar_valid`: branchless `1 ≤ d < n256` scalar validation.
3. `p256_be32_swap`: branchless 4×`bswap64` 32-byte endianness swap (disjoint & in-place).
4. `p256_memzero`: byte-loop buffer zeroizer.
5. `p256_scalarmult_checked`: constant-time scalar mult with output `Z ≠ 0` check & masking.
6. `p256_scalarmult_bytes_checked`: hardened 6-arg LE byte-buffer wrapper + workspace wiping.
7. `p256_ecdh_sec1_ws` & `p256_ecdh_sec1`: SEC1 uncompressed ECDH (`Expr.stackalloc 896 16` + wipe).
8. `p256_keygen_sec1_ws` & `p256_keygen_sec1`: SEC1 uncompressed keygen (`Expr.stackalloc 896 16`).
9. Closed `p256BsslMod_ok : ModuleOk p256BsslEnv p256BsslMod` covering all 23 functions.
-/

set_option autoImplicit false
set_option exponentiation.threshold 512

namespace LeanQbe.T.Examples.FiatCrypto.P256Ecc

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.ProofUtil LeanQbe.T.Native
open LeanQbe.T.Examples.Bignum
open LeanQbe.T.Examples.FiatCrypto.Kit
open LeanQbe.T.Examples.FiatCrypto.Sat
open LeanQbe.T.Examples.FiatCrypto.P256

/-! ## 1. Hardened Procedure Specifications & 23-Function Environment (`p256BsslEnv`) -/

/-- Functional WP specification for `p256_point_on_curve(ppt, ws) -> rc`. -/
@[expose] public def p256PointOnCurveSpec : Spec [i64, i64] [i64] :=
  fun (ppt, ws, ()) m Q _ =>
    ∃ (x y : Nat) (R : Mem 64 → Prop),
      (affMem ppt x y ⋆ wsMem 6 ws ⋆ R) m ∧
      ∀ m', (affMem ppt x y ⋆ wsMem 6 ws ⋆ R) m' →
        Q (if p256OnCurveB x y then 1#64 else 0#64, ()) m'

/-- Functional WP specification for `p256_scalar_valid(pscalar) -> rc`. -/
@[expose] public def p256ScalarValidSpec : Spec [i64] [i64] :=
  fun (pscalar, ()) m Q _ =>
    ∃ (ds : List (BitVec 64)) (R : Mem 64 → Prop),
      ds.length = 4 ∧ (array64 pscalar ds ⋆ R) m ∧
      Q (if p256ScalarValid (limbsVal ds) then 1#64 else 0#64, ()) m

/-- Two-layout (`disjoint ∨ dst = src`) WP specification for `p256_be32_swap(dst, src)`. -/
@[expose] public def p256Be32SwapSpec : Spec [i64, i64] [] :=
  fun (dst, src, ()) m Q _ =>
    (∃ (oldDst srcBs : List UInt8) (R : Mem 64 → Prop),
      oldDst.length = 32 ∧ srcBs.length = 32 ∧
      (Eq (oldDst.At dst) ⋆ Eq (srcBs.At src) ⋆ R) m ∧
      ∀ m', (Eq (srcBs.reverse.At dst) ⋆ Eq (srcBs.At src) ⋆ R) m' → Q () m') ∨
    (dst = src ∧ ∃ (srcBs : List UInt8) (R : Mem 64 → Prop),
      srcBs.length = 32 ∧ (Eq (srcBs.At dst) ⋆ R) m ∧
      ∀ m', (Eq (srcBs.reverse.At dst) ⋆ R) m' → Q () m')

/-- Functional WP specification for `p256_memzero(buf, len)`. -/
@[expose] public def p256MemzeroSpec : Spec [i64, i64] [] :=
  fun (buf, len, ()) m Q _ =>
    ∃ (oldBs : List UInt8) (R : Mem 64 → Prop),
      oldBs.length < 2 ^ 64 ∧ len = BitVec.ofNat 64 oldBs.length ∧
      (Eq (oldBs.At buf) ⋆ R) m ∧
      ∀ m', (Eq ((List.replicate oldBs.length 0).At buf) ⋆ R) m' → Q () m'

/-- Functional WP specification for `p256_scalarmult_checked(out, pscalar, ppt, ws) -> rc`. -/
@[expose] public def p256ScalarmultCheckedSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (out, pscalar, ppt, ws, ()) m Q _ =>
    ∃ (ks : List (BitVec 64)) (x y : Nat) (R : Mem 64 → Prop),
      ks.length = 4 ∧
      (affAny out ⋆ array64 pscalar ks ⋆ affMem ppt x y ⋆ wsMem 22 ws ⋆ R) m ∧
      ∀ m',
        let k := limbsVal ks
        let Qj := jacScalarMul k (JacPt.ofAff (.pt x y))
        let (ox, oy) := p256ScalarMul k x y
        let rx := if Qj.Z ≠ 0 then ox else 0
        let ry := if Qj.Z ≠ 0 then oy else 0
        let rc := if Qj.Z ≠ 0 then 1#64 else 0#64
        (affMem out rx ry ⋆ array64 pscalar ks ⋆ affMem ppt x y ⋆ wsMem 22 ws ⋆ R) m' →
        Q (rc, ()) m'

/-- Functional WP specification for hardened 6-arg `p256_scalarmult_bytes_checked`. -/
@[expose] public def p256ScalarmultBytesCheckedSpec :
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
          out0.length = 768 ∧ p256ScalarMulBytesChecked sBs ptBs = some (outBs.take 64)) →
        (rc = 0#64 → out0.length = 768 →
          p256ScalarMulBytesChecked sBs ptBs = none ∧ outBs.take 64 = List.replicate 64 0) →
        (rc = 0#64 → out0.length ≠ 768 → outBs = out0) →
        (out0.length = 768 → sBs.length = 32 → ptBs.length = 64 →
          littleEndian (ptBs.take 32) < p256 → littleEndian (ptBs.drop 32) < p256 →
          outBs.drop 64 = List.replicate 704 0) →
        (Eq (outBs.At pout) ⋆ Eq (sBs.At pscalar) ⋆ Eq (ptBs.At ppt) ⋆ R) m' →
        Q (rc, ()) m'

/-- Functional WP specification for SEC1 ECDH worker `p256_ecdh_sec1_ws`. -/
@[expose] public def p256EcdhSec1WsSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (pout, pscalar, ppeer, ws, ()) m Q _ =>
    ∃ (out0 sBs peerBs ws0 : List UInt8) (R : Mem 64 → Prop),
      out0.length = 32 ∧ sBs.length = 32 ∧ peerBs.length = 65 ∧ ws0.length = 896 ∧
      (Eq (out0.At pout) ⋆ Eq (sBs.At pscalar) ⋆ Eq (peerBs.At ppeer) ⋆
        Eq (ws0.At ws) ⋆ R) m ∧
      ∀ (rc : BitVec 64) (outBs ws1 : List UInt8) (m' : Mem 64),
        outBs.length = 32 → ws1.length = 896 → (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 ↔ p256EcdhSec1Spec sBs peerBs = some outBs) →
        (rc = 0#64 → p256EcdhSec1Spec sBs peerBs = none ∧ outBs = List.replicate 32 0) →
        (Eq (outBs.At pout) ⋆ Eq (sBs.At pscalar) ⋆ Eq (peerBs.At ppeer) ⋆
          Eq (ws1.At ws) ⋆ R) m' →
        Q (rc, ()) m'

/-- Functional WP specification for exported 6-arg `p256_ecdh_sec1`. -/
@[expose] public def p256EcdhSec1Spec_wp : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (pscalar, slen, ppeer, plen, pout, olen, ()) m Q _ =>
    ∃ (sBs peerBs out0 : List UInt8) (R : Mem 64 → Prop),
      sBs.length ≤ maxNativeArenaBytes ∧ peerBs.length ≤ maxNativeArenaBytes ∧
      out0.length ≤ maxNativeArenaBytes ∧
      (Eq (sBs.At pscalar) ⋆ Eq (peerBs.At ppeer) ⋆ Eq (out0.At pout) ⋆ R) m ∧
      slen = BitVec.ofNat 64 sBs.length ∧ plen = BitVec.ofNat 64 peerBs.length ∧
      olen = BitVec.ofNat 64 out0.length ∧
      ∀ (rc : BitVec 64) (outBs : List UInt8) (m' : Mem 64),
        outBs.length = out0.length → (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 ↔ out0.length = 32 ∧ p256EcdhSec1Spec sBs peerBs = some outBs) →
        (rc = 0#64 → out0.length = 32 →
          p256EcdhSec1Spec sBs peerBs = none ∧ outBs = List.replicate 32 0) →
        (rc = 0#64 → out0.length ≠ 32 → outBs = out0) →
        (Eq (outBs.At pout) ⋆ Eq (sBs.At pscalar) ⋆ Eq (peerBs.At ppeer) ⋆ R) m' →
        Q (rc, ()) m'

/-- Functional WP specification for SEC1 keygen worker `p256_keygen_sec1_ws`. -/
@[expose] public def p256KeygenSec1WsSpec : Spec [i64, i64, i64] [i64] :=
  fun (pout, pscalar, ws, ()) m Q _ =>
    ∃ (out0 sBs ws0 : List UInt8) (R : Mem 64 → Prop),
      out0.length = 65 ∧ sBs.length = 32 ∧ ws0.length = 896 ∧
      (Eq (out0.At pout) ⋆ Eq (sBs.At pscalar) ⋆ Eq (ws0.At ws) ⋆ R) m ∧
      ∀ (rc : BitVec 64) (outBs ws1 : List UInt8) (m' : Mem 64),
        outBs.length = 65 → ws1.length = 896 → (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 ↔ p256KeygenSec1Spec sBs = some outBs) →
        (rc = 0#64 → p256KeygenSec1Spec sBs = none ∧ outBs = List.replicate 65 0) →
        (Eq (outBs.At pout) ⋆ Eq (sBs.At pscalar) ⋆ Eq (ws1.At ws) ⋆ R) m' →
        Q (rc, ()) m'

/-- Functional WP specification for exported 4-arg `p256_keygen_sec1`. -/
@[expose] public def p256KeygenSec1Spec_wp : Spec [i64, i64, i64, i64] [i64] :=
  fun (pscalar, slen, pout, olen, ()) m Q _ =>
    ∃ (sBs out0 : List UInt8) (R : Mem 64 → Prop),
      sBs.length ≤ maxNativeArenaBytes ∧ out0.length ≤ maxNativeArenaBytes ∧
      (Eq (sBs.At pscalar) ⋆ Eq (out0.At pout) ⋆ R) m ∧
      slen = BitVec.ofNat 64 sBs.length ∧ olen = BitVec.ofNat 64 out0.length ∧
      ∀ (rc : BitVec 64) (outBs : List UInt8) (m' : Mem 64),
        outBs.length = out0.length → (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 ↔ out0.length = 65 ∧ p256KeygenSec1Spec sBs = some outBs) →
        (rc = 0#64 → out0.length = 65 →
          p256KeygenSec1Spec sBs = none ∧ outBs = List.replicate 65 0) →
        (rc = 0#64 → out0.length ≠ 65 → outBs = out0) →
        (Eq (outBs.At pout) ⋆ Eq (sBs.At pscalar) ⋆ R) m' →
        Q (rc, ()) m'

/-- Complete 23-function contract environment for `p256BsslMod` extending `p256EccEnv`. -/
@[expose] public def p256BsslEnv : Env
  | "p256_point_on_curve", [.bits 64, .bits 64], [.bits 64] => p256PointOnCurveSpec
  | "p256_scalar_valid", [.bits 64], [.bits 64] => p256ScalarValidSpec
  | "p256_be32_swap", [.bits 64, .bits 64], [] => p256Be32SwapSpec
  | "p256_memzero", [.bits 64, .bits 64], [] => p256MemzeroSpec
  | "p256_scalarmult_checked", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      p256ScalarmultCheckedSpec
  | "p256_scalarmult_bytes_checked",
      [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      p256ScalarmultBytesCheckedSpec
  | "p256_ecdh_sec1_ws", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      p256EcdhSec1WsSpec
  | "p256_ecdh_sec1",
      [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      p256EcdhSec1Spec_wp
  | "p256_keygen_sec1_ws", [.bits 64, .bits 64, .bits 64], [.bits 64] =>
      p256KeygenSec1WsSpec
  | "p256_keygen_sec1", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      p256KeygenSec1Spec_wp
  | f, as, rs => p256EccEnv f as rs

/-! ## 2. `MemSplit`, FrameCalc Rules, Byte/Limb Bridges, & Stepping Helpers -/

attribute [local framecalc →] feMem_to_feAny jacMem_to_jacAny
attribute [local framecalc] wsMem_6_eq wsMem_12_eq wsMem_22_eq
attribute [local framecalc] jacMem_eq jacAny_eq affMem_eq affAny_eq

private class MemSplit (P H : Mem 64 → Prop) (R : outParam (Mem 64 → Prop)) : Prop where
  fwd : ∀ m, H m → (P ⋆ R) m
  bwd : ∀ m, (P ⋆ R) m → H m

private instance (priority := high) instMemSplitHead (P R : Mem 64 → Prop) :
    MemSplit P (P ⋆ R) R where
  fwd _ h := h
  bwd _ h := h

private instance (priority := high) instMemSplitTail (P A : Mem 64 → Prop) :
    MemSplit P (A ⋆ P) A where
  fwd _ h := sep_ac h
  bwd _ h := sep_ac h

private instance (priority := low) instMemSplitSelf (P : Mem 64 → Prop) :
    MemSplit P P emp where
  fwd _ h := by rw [sep_emp]; exact h
  bwd _ h := by rw [sep_emp] at h; exact h

private instance (priority := mid) instMemSplitRight (P A B R : Mem 64 → Prop)
    [h : MemSplit P B R] : MemSplit P (A ⋆ B) (A ⋆ R) where
  fwd _ hm := sep_ac (sep_mono_r h.fwd hm)
  bwd _ hm := sep_mono_r h.bwd (sep_ac hm)

private instance (priority := low) instMemSplitLeft (P A B R : Mem 64 → Prop)
    [h : MemSplit P A R] : MemSplit P (A ⋆ B) (R ⋆ B) where
  fwd _ hm := sep_ac (sep_mono h.fwd hm)
  bwd _ hm := sep_mono h.bwd (sep_ac hm)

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

private theorem bssl_feMem_intro {p : BitVec 64} {xs : List (BitVec 64)} {v : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hlen : xs.length = 4) (hv : limbsVal xs = v)
    (hlt : v < p256) (h : (array64 p xs ⋆ R) m) : (feMem p v ⋆ R) m :=
  sep_mono_left (fun _ hm => ⟨xs, hlen, hv, hlt, hm⟩) h

private theorem bssl_affMem_lt {p : BitVec 64} {x y : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (affMem p x y ⋆ R) m) : x < p256 ∧ y < p256 := by
  obtain ⟨_, _, _, hx, h2⟩ :=
    feMem_elim (by framecalc : (feMem p x ⋆ (feMem (p + 32#64) y ⋆ R)) m)
  obtain ⟨_, _, _, hy, _⟩ :=
    feMem_elim (sep_ac h2 : (feMem (p + 32#64) y ⋆ (array64 p _ ⋆ R)) m)
  exact ⟨hx, hy⟩

private theorem bssl_elim_any_mem_mem {out pa pb : BitVec 64} {a b : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (feAny out ⋆ feMem pa a ⋆ feMem pb b ⋆ R) m) :
    ∃ out0 as bs, out0.length = 4 ∧ as.length = 4 ∧ bs.length = 4 ∧
      limbsVal as = a ∧ a < p256 ∧ limbsVal bs = b ∧ b < p256 ∧
      (array64 out out0 ⋆ array64 pa as ⋆ array64 pb bs ⋆ R) m := by
  obtain ⟨out0, hout0, h1⟩ := feAny_elim (split1_fwd (A := feAny out) hm)
  obtain ⟨as, has, hva, hlta, h2⟩ := feMem_elim (split1_fwd (A := feMem pa a) h1)
  obtain ⟨bs, hbs, hvb, hltb, h3⟩ := feMem_elim (split1_fwd (A := feMem pb b) h2)
  exact ⟨out0, as, bs, hout0, has, hbs, hva, hlta, hvb, hltb, sep_ac h3⟩

private theorem bssl_elim_mem_mem {pa pb : BitVec 64} {a b : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (feMem pa a ⋆ feMem pb b ⋆ R) m) :
    ∃ as bs, as.length = 4 ∧ bs.length = 4 ∧ limbsVal as = a ∧ a < p256 ∧
      limbsVal bs = b ∧ b < p256 ∧ (array64 pa as ⋆ array64 pb bs ⋆ R) m := by
  obtain ⟨as, has, hva, hlta, h1⟩ := feMem_elim (split1_fwd (A := feMem pa a) hm)
  obtain ⟨bs, hbs, hvb, hltb, h2⟩ := feMem_elim (split1_fwd (A := feMem pb b) h1)
  exact ⟨as, bs, has, hbs, hva, hlta, hvb, hltb, sep_ac h2⟩

private theorem bssl_elim_any_mem {out pa : BitVec 64} {a : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (feAny out ⋆ feMem pa a ⋆ R) m) :
    ∃ out0 as, out0.length = 4 ∧ as.length = 4 ∧ limbsVal as = a ∧ a < p256 ∧
      (array64 out out0 ⋆ array64 pa as ⋆ R) m := by
  obtain ⟨out0, hout0, h1⟩ := feAny_elim (split1_fwd (A := feAny out) hm)
  obtain ⟨as, has, hva, hlta, h2⟩ := feMem_elim (split1_fwd (A := feMem pa a) h1)
  exact ⟨out0, as, hout0, has, hva, hlta, sep_ac h2⟩

private theorem bssl_intro_mem3 {p1 p2 p3 : BitVec 64} {x1 x2 x3 : List (BitVec 64)}
    {v1 v2 v3 : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hl1 : x1.length = 4) (hv1 : limbsVal x1 = v1) (hlt1 : v1 < p256)
    (hl2 : x2.length = 4) (hv2 : limbsVal x2 = v2) (hlt2 : v2 < p256)
    (hl3 : x3.length = 4) (hv3 : limbsVal x3 = v3) (hlt3 : v3 < p256)
    (hm : (array64 p1 x1 ⋆ array64 p2 x2 ⋆ array64 p3 x3 ⋆ R) m) :
    (feMem p1 v1 ⋆ feMem p2 v2 ⋆ feMem p3 v3 ⋆ R) m := by
  have h1 := bssl_feMem_intro hl1 hv1 hlt1 (split1_fwd (A := array64 p1 x1) hm)
  have h2 := bssl_feMem_intro hl2 hv2 hlt2 (split1_fwd (A := array64 p2 x2) h1)
  have h3 := bssl_feMem_intro hl3 hv3 hlt3 (split1_fwd (A := array64 p3 x3) h2)
  exact sep_ac h3

private theorem bssl_intro_mem2 {p1 p2 : BitVec 64} {x1 x2 : List (BitVec 64)}
    {v1 v2 : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hl1 : x1.length = 4) (hv1 : limbsVal x1 = v1) (hlt1 : v1 < p256)
    (hl2 : x2.length = 4) (hv2 : limbsVal x2 = v2) (hlt2 : v2 < p256)
    (hm : (array64 p1 x1 ⋆ array64 p2 x2 ⋆ R) m) : (feMem p1 v1 ⋆ feMem p2 v2 ⋆ R) m := by
  have h1 := bssl_feMem_intro hl1 hv1 hlt1 (split1_fwd (A := array64 p1 x1) hm)
  exact sep_ac (bssl_feMem_intro hl2 hv2 hlt2 (split1_fwd (A := array64 p2 x2) h1))

private theorem bssl_wsMem_22_split6 (ws : BitVec 64) :
    wsMem 22 ws = (wsMem 6 ws ⋆ wsMem 16 (ws + 192#64)) :=
  wsMem_add 6 16 ws

private theorem bssl_wsMem_22_split2 (ws : BitVec 64) :
    wsMem 22 ws = (feAny ws ⋆ feAny (ws + 32#64) ⋆ wsMem 20 (ws + 64#64)) := by
  rw [wsMem_add 2 20 ws, show BitVec.ofNat 64 (32 * 2) = 64#64 from rfl]
  simp only [wsMem, sep_emp, sep_assoc]

private theorem bssl_wsMem_24_split22 (p : BitVec 64) :
    wsMem 24 p = (affAny p ⋆ wsMem 22 (p + 64#64)) := by
  rw [wsMem_add 2 22 p, show BitVec.ofNat 64 (32 * 2) = 64#64 from rfl]
  simp only [wsMem, affAny, sep_emp, sep_assoc]

private theorem bssl_wsMem_28_eq (ws : BitVec 64) :
    wsMem 28 ws =
      (wsMem 22 ws ⋆ feAny (ws + 704#64) ⋆ feAny (ws + 736#64) ⋆
       feAny (ws + 768#64) ⋆ feAny (ws + 800#64) ⋆ feAny (ws + 832#64) ⋆
       feAny (ws + 864#64)) := by
  rw [wsMem_add 22 6 ws, show BitVec.ofNat 64 (32 * 22) = 704#64 from rfl,
    wsMem_6_eq (ws + 704#64)]
  simp only [BitVec.add_assoc, sep_assoc,
    show (704#64 : BitVec 64) + 32#64 = 736#64 from rfl,
    show (704#64 : BitVec 64) + 64#64 = 768#64 from rfl,
    show (704#64 : BitVec 64) + 96#64 = 800#64 from rfl,
    show (704#64 : BitVec 64) + 128#64 = 832#64 from rfl,
    show (704#64 : BitVec 64) + 160#64 = 864#64 from rfl]

private theorem bssl_bv_or_eq_zero_iff (x y : BitVec 64) :
    (x ||| y) = 0#64 ↔ x = 0#64 ∧ y = 0#64 := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun ⟨hx, hy⟩ => by simp [hx, hy]⟩ <;>
    (apply BitVec.eq_of_getElem_eq; intro i hi
     have hb : (x ||| y)[i] = false := by rw [h]; exact BitVec.getElem_zero hi
     rw [BitVec.getElem_or, Bool.or_eq_false_iff] at hb; simp [BitVec.getElem_zero, hb])

private theorem bssl_or4_eq_zero_iff (a0 a1 a2 a3 : BitVec 64) :
    ((a0 ||| a1) ||| (a2 ||| a3)) = 0#64 ↔ limbsVal [a0, a1, a2, a3] = 0 := by
  rw [limbsVal4_eq, bssl_bv_or_eq_zero_iff, bssl_bv_or_eq_zero_iff, bssl_bv_or_eq_zero_iff]
  refine ⟨fun ⟨⟨h0, h1⟩, ⟨h2, h3⟩⟩ => by simp [h0, h1, h2, h3], fun h => ?_⟩
  exact ⟨⟨BitVec.eq_of_toNat_eq (by change a0.toNat = 0; omega),
          BitVec.eq_of_toNat_eq (by change a1.toNat = 0; omega)⟩,
         ⟨BitVec.eq_of_toNat_eq (by change a2.toNat = 0; omega),
          BitVec.eq_of_toNat_eq (by change a3.toNat = 0; omega)⟩⟩

private theorem bssl_ltN256_borrow_iff {x0 x1 x2 x3 d0 d1 d2 d3 : BitVec 64} {w0 w1 w2 w3 : Bool}
    (h0 : d0.toNat + n256_0.toNat = x0.toNat + w0.toNat * 2 ^ 64)
    (h1 : d1.toNat + n256_1.toNat + w0.toNat = x1.toNat + w1.toNat * 2 ^ 64)
    (h2 : d2.toNat + n256_2.toNat + w1.toNat = x2.toNat + w2.toNat * 2 ^ 64)
    (h3 : d3.toNat + n256_3.toNat + w2.toNat = x3.toNat + w3.toNat * 2 ^ 64) :
    w3 = true ↔ limbsVal [x0, x1, x2, x3] < n256 := by
  have hsub := sub4_base (B := 2 ^ 64) h0 h1 h2 h3
  have hn : n256_0.toNat + 2 ^ 64 * (n256_1.toNat +
      2 ^ 64 * (n256_2.toNat + 2 ^ 64 * n256_3.toNat)) = n256 := by
    simpa [limbsVal4_eq] using n256_limbs_val
  have hsum : limbsVal [d0, d1, d2, d3] + n256 =
      limbsVal [x0, x1, x2, x3] + w3.toNat * 2 ^ 256 := by
    rw [limbsVal4_eq, limbsVal4_eq, ← hn,
      show (2 : Nat) ^ 256 = 2 ^ 64 * (2 ^ 64 * (2 ^ 64 * 2 ^ 64)) by decide]
    exact hsub
  have hd_lt : limbsVal [d0, d1, d2, d3] < 2 ^ 256 := limbsVal4_lt_pow256 d0 d1 d2 d3
  have hx_lt : limbsVal [x0, x1, x2, x3] < 2 ^ 256 := limbsVal4_lt_pow256 x0 x1 x2 x3
  have hn_lt : n256 < 2 ^ 256 := n256_lt_pow256
  generalize limbsVal [d0, d1, d2, d3] = dv at hsum hd_lt
  generalize limbsVal [x0, x1, x2, x3] = xv at hsum hx_lt ⊢
  generalize (2 : Nat) ^ 256 = M at hsum hd_lt hx_lt hn_lt
  clear h0 h1 h2 h3 hsub hn
  cases w3
  · change dv + n256 = xv + 0 * M at hsum
    exact ⟨fun h => absurd h Bool.false_ne_true, fun _ => by omega⟩
  · change dv + n256 = xv + 1 * M at hsum
    exact ⟨fun _ => by omega, fun _ => rfl⟩

private theorem bssl_bytes64_eq_decodeBytesAux_32 {xs : List (BitVec 64)} {v : Nat}
    (hlen : xs.length = 4) (hv : limbsVal xs = v) :
    bytes64 xs = decodeBytesAux v 32 := by
  have hblen : (bytes64 xs).length = 32 := by rw [bytes64_length, hlen]
  have hle : littleEndian (bytes64 xs) = v := by rw [Kit.littleEndian_bytes64, hv]
  have hlt : v < 2 ^ (8 * 32) := by
    rw [← hle, ← hblen]; exact littleEndian_lt (bytes64 xs)
  have hrt := (decodeBytesAux_eq_iff v (bytes64 xs)).mpr
    (by rw [hblen, hle, Nat.mod_eq_of_lt hlt])
  rw [hblen] at hrt; exact hrt.symm

private theorem bssl_feAny_to_eq_At {p : BitVec 64} {m : Mem 64} (hm : feAny p m) :
    ∃ bs : List UInt8, bs.length = 32 ∧ Eq (bs.At p) m := by
  rcases hm with ⟨xs, hlen, hmem⟩
  refine ⟨bytes64 xs, by rw [bytes64_length, hlen], ?_⟩
  rwa [← array64_eq_bytes64_At p xs (by rw [hlen]; decide)]

private theorem bssl_wsMem_to_eq_At :
    ∀ (n : Nat) (p : BitVec 64) {m : Mem 64},
      32 * n < 2 ^ 64 → wsMem n p m →
      ∃ bs : List UInt8, bs.length = 32 * n ∧ Eq (bs.At p) m
  | 0, p, _, _, hm => by
      refine ⟨[], rfl, ?_⟩
      change emp _ at hm
      rwa [← eq_empty_eq_emp, ← list_At_nil_eq_empty p] at hm
  | n + 1, p, m, hlt, hm => by
      have h1 : ((fun m1 => ∃ b1 : List UInt8, b1.length = 32 ∧ Eq (b1.At p) m1) ⋆
          (fun m2 => ∃ b2 : List UInt8, b2.length = 32 * n ∧ Eq (b2.At (p + 32#64)) m2)) m :=
        Std.ExtHashMap.sep_mono (fun _ => bssl_feAny_to_eq_At)
          (fun _ => bssl_wsMem_to_eq_At n (p + 32#64) (by omega)) hm
      obtain ⟨b1, h2⟩ := sep_ex_l.mp h1; obtain ⟨hb1, h3⟩ := sep_pure_l.mp h2
      obtain ⟨b2, h4⟩ := sep_ex_r.mp h3; obtain ⟨hb2, h5⟩ := sep_pure_r.mp h4
      refine ⟨b1 ++ b2, by rw [List.length_append, hb1, hb2]; omega, ?_⟩
      have hsep := Mem.At_append_sep b1 b2 p (by rw [hb1, hb2]; omega)
      rw [hsep, hb1]; exact h5

private theorem bssl_feMem_to_eq_At {p : BitVec 64} {v : Nat} {m : Mem 64} (hm : feMem p v m) :
    Eq ((decodeBytesAux v 32).At p) m := by
  rcases hm with ⟨xs, hxs, hv, _, hmx⟩
  rwa [array64_eq_bytes64_At p xs (by rw [hxs]; decide),
    bssl_bytes64_eq_decodeBytesAux_32 hxs hv] at hmx

private theorem bssl_affMem_to_eq_At {p : BitVec 64} {x y : Nat} {m : Mem 64}
    (hm : affMem p x y m) : Eq ((decodeBytesAux x 32 ++ decodeBytesAux y 32).At p) m := by
  have h1 : (Eq ((decodeBytesAux x 32).At p) ⋆ Eq ((decodeBytesAux y 32).At (p + 32#64))) m :=
    Std.ExtHashMap.sep_mono (fun _ => bssl_feMem_to_eq_At) (fun _ => bssl_feMem_to_eq_At) hm
  have hl1 : (decodeBytesAux x 32).length = 32 := decodeBytesAux_length x 32
  have hl2 : (decodeBytesAux y 32).length = 32 := decodeBytesAux_length y 32
  rw [Mem.At_append_sep _ _ p (by rw [hl1, hl2]; decide), hl1]; exact h1

private theorem bssl_affMem_back_64 {p : BitVec 64} {ptBs : List UInt8} (hp64 : ptBs.length = 64)
    {m0 : Mem 64}
    (haff : affMem p (littleEndian (ptBs.take 32)) (littleEndian (ptBs.drop 32)) m0) :
    Eq (ptBs.At p) m0 := by
  have hdec := bssl_affMem_to_eq_At haff
  have hrt1 : decodeBytesAux (littleEndian (ptBs.take 32)) 32 = ptBs.take 32 := by
    have h := (decodeBytesAux_eq_iff (littleEndian (ptBs.take 32)) (ptBs.take 32)).mpr
      (Nat.mod_eq_of_lt (littleEndian_lt _))
    rwa [List.length_take_of_le (by omega)] at h
  have hrt2 : decodeBytesAux (littleEndian (ptBs.drop 32)) 32 = ptBs.drop 32 := by
    have h := (decodeBytesAux_eq_iff (littleEndian (ptBs.drop 32)) (ptBs.drop 32)).mpr
      (Nat.mod_eq_of_lt (littleEndian_lt _))
    rwa [List.length_drop, hp64] at h
  rwa [hrt1, hrt2, List.take_append_drop] at hdec

private theorem bssl_decodeBytesAux_zero_32 :
    decodeBytesAux 0 32 = List.replicate 32 0 := by decide

private theorem bssl_replicate_add {α : Type} (a b : Nat) (x : α) :
    List.replicate a x ++ List.replicate b x = List.replicate (a + b) x := by
  induction a with
  | zero => simp
  | succ a ih => simp [List.replicate_succ, Nat.succ_add, ih]

private theorem bssl_replicate_append_one {α : Type} (n : Nat) (x : α) :
    List.replicate n x ++ [x] = List.replicate (n + 1) x := by
  simpa using bssl_replicate_add n 1 x

private theorem bssl_eq_At_65_split {p : BitVec 64} {bs : List UInt8} (hlen : bs.length = 65) :
    Eq (bs.At p) =
      (Eq ([bs[0]'(by omega)].At p) ⋆
       Eq (((bs.drop 1).take 32).At (p + 1#64)) ⋆
       Eq ((bs.drop 33).At (p + 33#64))) := by
  have h1 : ((bs.drop 1).take 32).length = 32 := by
    rw [List.length_take, List.length_drop, hlen]; decide
  have h2 : (bs.drop 33).length = 32 := by rw [List.length_drop, hlen]
  have hdecomp : bs = [bs[0]'(by omega)] ++ (((bs.drop 1).take 32) ++ bs.drop 33) := by
    have ht1 : bs.take 1 = [bs[0]'(by omega)] := by
      rcases bs with _ | ⟨b0, rest⟩
      · simp at hlen
      · rfl
    have hd33 : (bs.drop 1).drop 32 = bs.drop 33 := by rw [List.drop_drop]
    conv => lhs; rw [← List.take_append_drop 1 bs, ht1, ← List.take_append_drop 32 (bs.drop 1),
      hd33]
  conv => lhs; rw [hdecomp]
  rw [Mem.At_append_sep _ _ p (by rw [List.length_singleton, List.length_append, h1, h2]; decide),
    List.length_singleton,
    Mem.At_append_sep _ _ (p + BitVec.ofNat 64 1) (by rw [h1, h2]; decide), h1,
    BitVec.add_assoc, show (BitVec.ofNat 64 1 : BitVec 64) = 1#64 from rfl,
    show (1#64 : BitVec 64) + BitVec.ofNat 64 32 = 33#64 from rfl, sep_assoc]

private theorem bssl_eq_At_65_join {p : BitVec 64} (b0 : UInt8) {xs ys : List UInt8}
    (hx : xs.length = 32) (hy : ys.length = 32) :
    (Eq ([b0].At p) ⋆ Eq (xs.At (p + 1#64)) ⋆ Eq (ys.At (p + 33#64))) =
      Eq ((b0 :: xs ++ ys).At p) := by
  have hlen : (b0 :: xs ++ ys).length = 65 := by simp [hx, hy]
  rw [bssl_eq_At_65_split (p := p) hlen]
  have h0 : (b0 :: xs ++ ys)[0]'(by omega) = b0 := by simp
  have hdrop1 : ((b0 :: xs ++ ys).drop 1).take 32 = xs := by
    rw [List.cons_append, List.drop_succ_cons, List.drop_zero,
      List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have hdrop33 : (b0 :: xs ++ ys).drop 33 = ys := by
    rw [List.cons_append, List.drop_succ_cons, List.drop_append_of_le_length (by omega),
      List.drop_of_length_le (by omega), List.nil_append]
  rw [h0, hdrop1, hdrop33]

private theorem bssl_u8_bv8_eq_4_iff (b : UInt8) :
    BitVec.ofNat 8 b.toNat = 4#8 ↔ b = (0x04 : UInt8) := by
  constructor
  · intro h
    have ht := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt b.toNat_lt] at ht
    exact UInt8.toBitVec_inj.mp (BitVec.eq_of_toNat_eq ht)
  · rintro rfl; rfl

private theorem bssl_bv64_eq_iff {len k : Nat} (hle : len ≤ maxNativeArenaBytes)
    (hk : k < 2 ^ 64) :
    BitVec.ofNat 64 len = BitVec.ofNat 64 k ↔ len = k := by
  have hmax : maxNativeArenaBytes < 2 ^ 64 := by unfold maxNativeArenaBytes; decide
  constructor
  · intro h
    have ht := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hle hmax),
      Nat.mod_eq_of_lt hk] at ht
    exact ht
  · intro h; rw [h]

private theorem bssl_sep_bytes_lift {p : BitVec 64} {bs : List UInt8}
    {P : Mem 64 → Prop} {m m_all : Mem 64}
    (hP : P m) (hm_all : (Eq m ⋆ bytes p bs) m_all) : (P ⋆ Eq (bs.At p)) m_all :=
  sep_mono (fun _ heq => heq ▸ hP) hm_all

private theorem bssl_bytes_reclaim_region {p : BitVec 64} {n : Nat} {bs : List UInt8}
    {P : Mem 64 → Prop} {m_out : Mem 64}
    (hbs : bs.length = n) (hm : (Eq (bs.At p) ⋆ P) m_out) :
    ∃ m', (Eq m' ⋆ region p n) m_out ∧ P m' := by
  have hm' : (P ⋆ Eq (bs.At p)) m_out := sep_ac hm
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
  have hsplit :
      Eq ((List.replicate i 0 ++ oldBs.drop i).At buf) =
        (Eq ((Int.toBytes 1 (oldBs[i].toNat : Int)).At (buf + BitVec.ofNat 64 i)) ⋆
         (Eq ((List.replicate i 0).At buf) ⋆
          Eq ((oldBs.drop (i + 1)).At (buf + BitVec.ofNat 64 i + 1#64)))) := by
    rw [hdrop, ← List.singleton_append,
      Mem.At_append_sep (List.replicate i 0) ([oldBs[i]] ++ oldBs.drop (i + 1)) buf
        (by simp [hpreLen]; omega),
      hpreLen,
      Mem.At_append_sep [oldBs[i]] (oldBs.drop (i + 1)) (buf + BitVec.ofNat 64 i)
        (by simp [hrestLen]; omega),
      List.length_singleton, toBytes_u8]
    ac_rfl
  have hm1 : (Eq ((Int.toBytes 1 (oldBs[i].toNat : Int)).At (buf + BitVec.ofNat 64 i)) ⋆
      ((Eq ((List.replicate i 0).At buf) ⋆
        Eq ((oldBs.drop (i + 1)).At (buf + BitVec.ofNat 64 i + 1#64))) ⋆ R)) m := by
    rw [hsplit] at hm; exact sep_ac hm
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
        (by simp [hpreLen]; omega),
      hpreLen,
      Mem.At_append_sep [(0 : UInt8)] (oldBs.drop (i + 1)) (buf + BitVec.ofNat 64 i)
        (by simp [hrestLen]; omega),
      List.length_singleton]
    ac_rfl
  rw [hjoin]; exact sep_ac hm2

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
    (hx : x < p256) (hy : y < p256) :
    let Pmont : JacPt :=
      ⟨montMul x p256R2, montMul y p256R2, if x = 0 ∧ y = 0 then 0 else p256RMod⟩
    (jacScalarMulLoopMont k Pmont 256 JacPt.inf).Z = 0 ↔
      (jacScalarMul k (JacPt.ofAff (.pt x y))).Z = 0 := by
  dsimp only
  let Pmont : JacPt :=
    ⟨montMul x p256R2, montMul y p256R2, if x = 0 ∧ y = 0 then 0 else p256RMod⟩
  have hPcan : Pmont.canonical :=
    ⟨montMul_lt _ _, montMul_lt _ _,
      by dsimp only [Pmont]; split <;> first | exact p256_pos | exact p256RMod_lt⟩
  have hInfCan : JacPt.inf.canonical := ⟨p256_pos, p256_pos, p256_pos⟩
  have hFcan := jacScalarMulLoopMont_canonical k Pmont 256 JacPt.inf hPcan hInfCan
  have hFrom : jacFromMont (jacScalarMulLoopMont k Pmont 256 JacPt.inf) =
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
  have hZeq : fromMont (jacScalarMulLoopMont k Pmont 256 JacPt.inf).Z =
      (jacScalarMul k (JacPt.ofAff (.pt x y))).Z := congrArg JacPt.Z hFrom
  rw [← hZeq, fromMont_eq_zero_iff, Nat.mod_eq_of_lt hFcan.2.2]

/-! ### Inline & Call WP Stepping Helpers -/

section BsslSteps
variable {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}

private theorem bssl_storeConst4K_step {dst c0 c1 c2 c3 : BitVec 64} {v : Nat}
    {R : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hv : limbsVal [c0, c1, c2, c3] = v) (hlt : v < p256) (hm : (feAny dst ⋆ R) m)
    (hk : ∀ m', (feMem dst v ⋆ R) m' → wp Γ Q X k m') :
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
  exact ⟨h0, h1, h2, h3, hk _ (bssl_feMem_intro rfl hv hlt hm4)⟩

private theorem bssl_storeZero4K_bytes {dst : BitVec 64} {H R : Mem 64 → Prop}
    [MemSplit (feAny dst) H R] {k : Expr Val Cont rs} (hm : H m)
    (hk : ∀ m', (Eq ((List.replicate 32 0).At dst) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (storeConst4K dst 0#64 0#64 0#64 0#64 k) m := by
  refine bssl_storeConst4K_step (v := 0) (by decide) p256_pos (split1_fwd hm) fun m' hm' => hk m' ?_
  have h1 := sep_mono_left (fun _ => bssl_feMem_to_eq_At) hm'
  rwa [bssl_decodeBytesAux_zero_32] at h1

private theorem bssl_isZero4K_step {p : BitVec 64} {v : Nat} {R : Mem 64 → Prop}
    {k : BitVec 64 → Expr Val Cont rs} (hm : (feMem p v ⋆ R) m)
    (hk : wp Γ Q X (k (if v = 0 then 1#64 else 0#64)) m) : wp Γ Q X (isZero4K p k) m := by
  obtain ⟨xs, hxs, hval, _, hm1⟩ := feMem_elim hm
  obtain ⟨a0, a1, a2, a3, rfl⟩ := list4_bv_eq hxs
  unfold isZero4K; refine load4K_spec a0 a1 a2 a3 hm1 ?_; t_wp_unfold
  have hiff : ((a0 ||| a1) ||| (a2 ||| a3)) = 0#64 ↔ v = 0 := by
    rw [← hval]; exact bssl_or4_eq_zero_iff a0 a1 a2 a3
  by_cases hv : v = 0
  · have h1 : a0 ||| a1 ||| (a2 ||| a3) = 0 := hiff.mpr hv
    simp only [h1, hv, ↓reduceIte] at hk ⊢; exact hk
  · have h1 : ¬ (a0 ||| a1 ||| (a2 ||| a3) = 0) := mt hiff.mp hv
    simp only [h1, hv, ↓reduceIte] at hk ⊢; exact hk

private theorem bssl_offsetK_step (base off : BitVec 64) (k : BitVec 64 → Expr Val Cont rs)
    (hk : wp Γ Q X (k (base + off)) m) : wp Γ Q X (offsetK base off k) m := by
  unfold offsetK
  by_cases h0 : (off == 0#64) = true
  · have heq : off = 0#64 := beq_iff_eq.mp h0; rw [ite_eq_left h0]; simpa [heq] using hk
  · rw [ite_eq_right h0]; exact hk

private theorem bssl_isZero8K_step {p : BitVec 64} {x y : Nat} {R : Mem 64 → Prop}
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
    bssl_offsetK_step p 32#64 _ <| load4K_spec b0 b1 b2 b3 hm2 ?_
  t_wp_unfold
  have hiff : (((a0 ||| a1) ||| (a2 ||| a3)) ||| ((b0 ||| b1) ||| (b2 ||| b3))) = 0#64 ↔
      x = 0 ∧ y = 0 := by
    have hx : ((a0 ||| a1) ||| (a2 ||| a3)) = 0#64 ↔ x = 0 := by
      rw [← hvx]; exact bssl_or4_eq_zero_iff a0 a1 a2 a3
    have hy : ((b0 ||| b1) ||| (b2 ||| b3)) = 0#64 ↔ y = 0 := by
      rw [← hvy]; exact bssl_or4_eq_zero_iff b0 b1 b2 b3
    rw [← hx, ← hy]; exact bssl_bv_or_eq_zero_iff _ _
  by_cases hxy : x = 0 ∧ y = 0
  · have h1 : a0 ||| a1 ||| (a2 ||| a3) ||| (b0 ||| b1 ||| (b2 ||| b3)) = 0 := hiff.mpr hxy
    simp only [h1, hxy, ↓reduceIte] at hk ⊢; exact hk
  · have h1 : ¬ (a0 ||| a1 ||| (a2 ||| a3) ||| (b0 ||| b1 ||| (b2 ||| b3)) = 0) :=
      mt hiff.mp hxy
    simp only [h1, hxy, ↓reduceIte] at hk ⊢; exact hk

private theorem bssl_extractBit4K_step (k0 k1 k2 k3 bitIdx : BitVec 64) (hlt : bitIdx.toNat < 256)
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

private theorem bssl_ltP256EccK_spec (x0 x1 x2 x3 : BitVec 64) (k : Bool → Expr Val Cont rs)
    (hk : ∀ w : Bool, (w = true ↔ limbsVal [x0, x1, x2, x3] < p256) → wp Γ Q X (k w) m) :
    wp Γ Q X (ltP256EccK x0 x1 x2 x3 k) m := by
  unfold ltP256EccK
  repeat (refine wp_subb_mk _ _ _ _ fun _ _ _ => ?_)
  rename_i d0 w0 h0 d1 w1 h1 d2 w2 h2 d3 w3 h3
  simp only [Arg.val, Bool.toNat_false, Nat.add_zero] at h0 h1 h2 h3
  exact hk w3 (ltP256Ecc_borrow_iff h0 h1 h2 h3)

private theorem bssl_wp_void_call {as : List Ty} {f : Sym} {args : Tup (Arg Val) as}
    {P : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hc : Γ f as [] (vals args) m (fun _ m' => P m') (fun _ _ _ _ => False))
    (hk : ∀ m', P m' → wp Γ Q X k m') : wp Γ Q X (.call (bs := []) f args fun _ => k) m :=
  ⟨fun _ m' => P m', fun _ _ _ _ => False, hc,
    fun _ m' hP => hk m' hP, fun _ _ _ _ hx => nomatch hx⟩

private theorem bssl_wp_ret1_call {as : List Ty} {f : Sym} {args : Tup (Arg Val) as}
    {P : BitVec 64 → Mem 64 → Prop} {k : Tup Val [i64] → Expr Val Cont rs}
    (hc : Γ f as [i64] (vals args) m (fun r m' => P r.1 m') (fun _ _ _ _ => False))
    (hk : ∀ r m', P r m' → wp Γ Q X (k (r, ())) m') :
    wp Γ Q X (.call (bs := [i64]) f args k) m :=
  ⟨fun r m' => P r.1 m', fun _ _ _ _ => False, hc,
    fun ⟨r, ⟨⟩⟩ m' hP => hk r m' hP, fun _ _ _ _ hx => nomatch hx⟩

private theorem bssl_callMulDisj
    (hMul : ∀ args m Q X, p256MulSpec args m Q X → Γ "p256_mul" [i64, i64, i64] [] args m Q X)
    {out pa pb : BitVec 64} {a b : Nat} {R : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hm : (feAny out ⋆ feMem pa a ⋆ feMem pb b ⋆ R) m)
    (hk : ∀ m', (feMem out (montMul a b) ⋆ feMem pa a ⋆ feMem pb b ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (callVoid3K "p256_mul" out pa pb k) m := by
  obtain ⟨out0, as, bs, hout0, has, hbs, hva, hlta, hvb, hltb, hmem⟩ := bssl_elim_any_mem_mem hm
  exact bssl_wp_void_call (hMul _ m _ _ (Or.inl ⟨as, bs, out0, R, has, hbs, hout0,
    by dsimp only; rw [hvb]; exact hltb, hmem, fun rs m' hrs hrel hm' =>
      bssl_intro_mem3 hrs (by rw [(hrel.2 (by rw [hva]; exact hlta)).2.1, hva, hvb])
        (montMul_lt a b) has hva hlta hbs hvb hltb hm'⟩)) hk

private theorem bssl_callMulAliasA
    (hMul : ∀ args m Q X, p256MulSpec args m Q X → Γ "p256_mul" [i64, i64, i64] [] args m Q X)
    {pa pb : BitVec 64} {a b : Nat} {R : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hm : (feMem pa a ⋆ feMem pb b ⋆ R) m)
    (hk : ∀ m', (feMem pa (montMul a b) ⋆ feMem pb b ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (callVoid3K "p256_mul" pa pa pb k) m := by
  obtain ⟨as, bs, has, hbs, hva, hlta, hvb, hltb, hmem⟩ := bssl_elim_mem_mem hm
  exact bssl_wp_void_call (hMul _ m _ _ (Or.inr <| Or.inl ⟨rfl, as, bs, R, has, hbs,
    by dsimp only; rw [hvb]; exact hltb, hmem, fun rs m' hrs hrel hm' =>
      bssl_intro_mem2 hrs (by rw [(hrel.2 (by rw [hva]; exact hlta)).2.1, hva, hvb])
        (montMul_lt a b) hbs hvb hltb hm'⟩)) hk

private theorem bssl_callMulAliasB
    (hMul : ∀ args m Q X, p256MulSpec args m Q X → Γ "p256_mul" [i64, i64, i64] [] args m Q X)
    {pa pb : BitVec 64} {a b : Nat} {R : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hm : (feMem pa a ⋆ feMem pb b ⋆ R) m)
    (hk : ∀ m', (feMem pa a ⋆ feMem pb (montMul a b) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (callVoid3K "p256_mul" pb pa pb k) m := by
  obtain ⟨as, bs, has, hbs, hva, hlta, hvb, hltb, hmem⟩ := bssl_elim_mem_mem hm
  exact bssl_wp_void_call (hMul _ m _ _ (Or.inr <| Or.inr <| Or.inl ⟨rfl, as, bs, R, has, hbs,
    by dsimp only; rw [hvb]; exact hltb, hmem, fun rs m' hrs hrel hm' =>
      bssl_intro_mem2 has hva hlta hrs (by rw [(hrel.2 (by rw [hva]; exact hlta)).2.1, hva, hvb])
        (montMul_lt a b) hm'⟩)) hk

private theorem bssl_callSqrDisj
    (hSqr : ∀ args m Q X, p256SqrSpec args m Q X → Γ "p256_sqr" [i64, i64] [] args m Q X)
    {out pa : BitVec 64} {a : Nat} {R : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hm : (feAny out ⋆ feMem pa a ⋆ R) m)
    (hk : ∀ m', (feMem out (montSqr a) ⋆ feMem pa a ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (callVoid2K "p256_sqr" out pa k) m := by
  obtain ⟨out0, as, hout0, has, hva, hlta, hmem⟩ := bssl_elim_any_mem hm
  exact bssl_wp_void_call (hSqr _ m _ _ (Or.inl ⟨as, out0, R, has, hout0,
    Nat.lt_trans (hva.symm ▸ hlta) P256ADX.p256_lt_sqr_bound, hmem, fun rs m' hrs hrel hm' =>
      bssl_intro_mem2 hrs (by rw [hrel.2.2.1, hva]) (montSqr_lt a) has hva hlta hm'⟩)) hk

private theorem bssl_callAddAliasA
    (hAdd : ∀ args m Q X, p256AddEccSpec args m Q X → Γ "p256_add" [i64, i64, i64] [] args m Q X)
    {pa pb : BitVec 64} {a b : Nat} {R : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hm : (feMem pa a ⋆ feMem pb b ⋆ R) m)
    (hk : ∀ m', (feMem pa (fpAdd a b) ⋆ feMem pb b ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (callVoid3K "p256_add" pa pa pb k) m := by
  obtain ⟨as, bs, has, hbs, hva, hlta, hvb, hltb, hmem⟩ := bssl_elim_mem_mem hm
  exact bssl_wp_void_call (hAdd _ m _ _ (Or.inl <| Or.inr <| Or.inl ⟨rfl, as, bs, R, has, hbs,
    ⟨hva.symm ▸ hlta, hvb.symm ▸ hltb⟩, hmem, fun rs m' hrs hrel hm' =>
      bssl_intro_mem2 hrs (by rw [hrel.2.1, hva, hvb]; rfl) (fpAdd_lt a b) hbs hvb hltb hm'⟩)) hk

private theorem bssl_callAddDisjSame
    (hAdd : ∀ args m Q X, p256AddEccSpec args m Q X → Γ "p256_add" [i64, i64, i64] [] args m Q X)
    {out pa : BitVec 64} {a : Nat} {R : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hm : (feAny out ⋆ feMem pa a ⋆ R) m)
    (hk : ∀ m', (feMem out (fpAdd a a) ⋆ feMem pa a ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (callVoid3K "p256_add" out pa pa k) m := by
  obtain ⟨out0, as, hout0, has, hva, hlta, hmem⟩ := bssl_elim_any_mem hm
  exact bssl_wp_void_call (hAdd _ m _ _ (Or.inr ⟨rfl, as, out0, R, has, hout0, hva.symm ▸ hlta,
    hmem, fun rs m' hrs hrel hm' =>
      bssl_intro_mem2 hrs (by rw [hrel.2.1, hva]; rfl) (fpAdd_lt a a) has hva hlta hm'⟩)) hk

private theorem bssl_sub_rel_eq_fpSub {a b r : Nat} (ha : a < p256) (hb : b < p256)
    (h : (r : Int) = ((a : Int) - (b : Int)) % (p256 : Int)) : r = fpSub a b :=
  Int.ofNat.inj (h.trans (fpSub_eq_int_mod ha hb).symm)

private theorem bssl_callSubAliasA
    (hSub : ∀ args m Q X, p256SubSpec args m Q X → Γ "p256_sub" [i64, i64, i64] [] args m Q X)
    {pa pb : BitVec 64} {a b : Nat} {R : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hm : (feMem pa a ⋆ feMem pb b ⋆ R) m)
    (hk : ∀ m', (feMem pa (fpSub a b) ⋆ feMem pb b ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (callVoid3K "p256_sub" pa pa pb k) m := by
  obtain ⟨as, bs, has, hbs, hva, hlta, hvb, hltb, hmem⟩ := bssl_elim_mem_mem hm
  exact bssl_wp_void_call (hSub _ m _ _ (Or.inr <| Or.inl ⟨rfl, as, bs, R, has, hbs,
    ⟨hva.symm ▸ hlta, hvb.symm ▸ hltb⟩, hmem, fun rs m' hrs hrel hm' =>
      bssl_intro_mem2 hrs (bssl_sub_rel_eq_fpSub hlta hltb (by rw [← hva, ← hvb]; exact hrel.2.1))
        (fpSub_lt a b) hbs hvb hltb hm'⟩)) hk

private theorem bssl_callSelectDisj
    (hSel : ∀ args m Q X, p256SelectznzSpec args m Q X →
      Γ "p256_selectznz" [i64, i64, i64, i64] [] args m Q X)
    {out cond pa pb : BitVec 64} {a b : Nat} {R : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hm : (feAny out ⋆ feMem pa a ⋆ feMem pb b ⋆ R) m)
    (hk : ∀ m', (feMem out (if cond = 0#64 then a else b) ⋆ feMem pa a ⋆ feMem pb b ⋆ R) m' →
      wp Γ Q X k m') :
    wp Γ Q X (callVoid4K "p256_selectznz" out cond pa pb k) m := by
  obtain ⟨out0, as, bs, hout0, has, hbs, hva, hlta, hvb, hltb, hmem⟩ := bssl_elim_any_mem_mem hm
  exact bssl_wp_void_call (hSel _ m _ _ (Or.inl ⟨as, bs, out0, R, has, hbs, hout0, hmem,
    fun rs m' hrs hrel hm' => bssl_intro_mem3 hrs
      (by rw [hrel.1]; dsimp only [Arg.val]; by_cases hc : cond = 0#64 <;> simp [hc, hva, hvb])
      (by split <;> assumption) has hva hlta hbs hvb hltb hm'⟩)) hk

private theorem bssl_callSelectAliasA
    (hSel : ∀ args m Q X, p256SelectznzSpec args m Q X →
      Γ "p256_selectznz" [i64, i64, i64, i64] [] args m Q X)
    {cond pa pb : BitVec 64} {a b : Nat} {R : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hm : (feMem pa a ⋆ feMem pb b ⋆ R) m)
    (hk : ∀ m', (feMem pa (if cond = 0#64 then a else b) ⋆ feMem pb b ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (callVoid4K "p256_selectznz" pa cond pa pb k) m := by
  obtain ⟨as, bs, has, hbs, hva, hlta, hvb, hltb, hmem⟩ := bssl_elim_mem_mem hm
  exact bssl_wp_void_call (hSel _ m _ _ (Or.inr <| Or.inl ⟨rfl, as, bs, R, has, hbs, hmem,
    fun rs m' hrs hrel hm' => bssl_intro_mem2 hrs
      (by rw [hrel.1]; dsimp only [Arg.val]; by_cases hc : cond = 0#64 <;> simp [hc, hva, hvb])
      (by split <;> assumption) hbs hvb hltb hm'⟩)) hk

private theorem bssl_callSelectAliasB
    (hSel : ∀ args m Q X, p256SelectznzSpec args m Q X →
      Γ "p256_selectznz" [i64, i64, i64, i64] [] args m Q X)
    {cond pa pb : BitVec 64} {a b : Nat} {R : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hm : (feMem pa a ⋆ feMem pb b ⋆ R) m)
    (hk : ∀ m', (feMem pa a ⋆ feMem pb (if cond = 0#64 then a else b) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (callVoid4K "p256_selectznz" pb cond pa pb k) m := by
  obtain ⟨as, bs, has, hbs, hva, hlta, hvb, hltb, hmem⟩ := bssl_elim_mem_mem hm
  exact bssl_wp_void_call (hSel _ m _ _ (Or.inr <| Or.inr <| Or.inl ⟨rfl, as, bs, R, has, hbs,
    hmem, fun rs m' hrs hrel hm' => bssl_intro_mem2 has hva hlta hrs
      (by rw [hrel.1]; dsimp only [Arg.val]; by_cases hc : cond = 0#64 <;> simp [hc, hva, hvb])
      (by split <;> assumption) hm'⟩)) hk

private theorem bssl_callSelectBytesDisj
    (hSel : ∀ args m Q X, p256SelectznzSpec args m Q X →
      Γ "p256_selectznz" [i64, i64, i64, i64] [] args m Q X)
    {out cond pa pb : BitVec 64} {out0 aBs bBs : List UInt8} {H R₁ R₂ R₃ : Mem 64 → Prop}
    [MemSplit (Eq (out0.At out)) H R₁] [MemSplit (Eq (aBs.At pa)) R₁ R₂]
    [MemSplit (Eq (bBs.At pb)) R₂ R₃] {k : Expr Val Cont rs}
    (ho : out0.length = 32) (ha : aBs.length = 32) (hb : bBs.length = 32) (hm : H m)
    (hk : ∀ m', (Eq ((if cond = 0#64 then aBs else bBs).At out) ⋆
        Eq (aBs.At pa) ⋆ Eq (bBs.At pb) ⋆ R₃) m' → wp Γ Q X k m') :
    wp Γ Q X (callVoid4K "p256_selectznz" out cond pa pb k) m := by
  have hAtO := eq_At_to_array64_n (p := out) 4 (by decide) ho
  have hAtA := eq_At_to_array64_n (p := pa) 4 (by decide) ha
  have hAtB := eq_At_to_array64_n (p := pb) 4 (by decide) hb
  have hmArr : (array64 out (decodeLimbs64 4 out0) ⋆ array64 pa (decodeLimbs64 4 aBs) ⋆
      array64 pb (decodeLimbs64 4 bBs) ⋆ R₃) m := by
    rw [← hAtO, ← hAtA, ← hAtB]; exact split3_fwd hm
  exact bssl_wp_void_call (hSel _ m _ _ (Or.inl ⟨decodeLimbs64 4 aBs, decodeLimbs64 4 bBs,
    decodeLimbs64 4 out0, R₃, decodeLimbs64_length 4 _, decodeLimbs64_length 4 _,
    decodeLimbs64_length 4 _, hmArr, fun rs m' hrs hrel hm' => by
      have hselBytes : bytes64 rs = if cond = 0#64 then aBs else bBs := by
        rw [hrel.1]; dsimp only [Arg.val]
        by_cases hc : cond = 0#64 <;> simp [hc, bytes64_decodeLimbs64 4 _ ha,
          bytes64_decodeLimbs64 4 _ hb]
      dsimp only [Arg.val] at hm'
      rw [array64_eq_bytes64_At out rs (by rw [hrs]; decide), hselBytes, ← hAtA, ← hAtB] at hm'
      exact hm'⟩)) hk

private theorem bssl_pointSelectK_aliasA
    (hSel : ∀ args m Q X, p256SelectznzSpec args m Q X →
      Γ "p256_selectznz" [i64, i64, i64, i64] [] args m Q X)
    {cond pa pb : BitVec 64} {P1 P2 : JacPt} {R : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hm : (jacMem pa P1 ⋆ jacMem pb P2 ⋆ R) m)
    (hk : ∀ m', (jacMem pa (if cond = 0#64 then P1 else P2) ⋆ jacMem pb P2 ⋆ R) m' →
      wp Γ Q X k m') : wp Γ Q X (pointSelectK pa cond pa pb k) m := by
  unfold pointSelectK
  refine bssl_callSelectAliasA hSel (by framecalc) fun _ hm1 => ?_
  refine bssl_offsetK_step pa 32#64 _ <| bssl_offsetK_step pa 32#64 _ <|
    bssl_offsetK_step pb 32#64 _ ?_
  refine bssl_callSelectAliasA hSel (by framecalc) fun _ hm2 => ?_
  refine bssl_offsetK_step pa 64#64 _ <| bssl_offsetK_step pa 64#64 _ <|
    bssl_offsetK_step pb 64#64 _ ?_
  refine bssl_callSelectAliasA hSel (by framecalc) fun m3 hm3 => hk m3 (by
    by_cases hc : cond = 0#64 <;> (simp only [hc, ↓reduceIte] at hm3 ⊢; framecalc))

private theorem bssl_callPointDoubleAlias
    (hDbl : ∀ args m Q X, p256PointDoubleSpec args m Q X →
      Γ "p256_point_double" [i64, i64, i64] [] args m Q X)
    {pp ws : BitVec 64} {P : JacPt} {R : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hm : (jacMem pp P ⋆ wsMem 6 ws ⋆ R) m)
    (hk : ∀ m', (jacMem pp (jacDoubleMont P) ⋆ wsMem 6 ws ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (callVoid3K "p256_point_double" pp pp ws k) m :=
  bssl_wp_void_call (hDbl _ m _ _ (Or.inr ⟨rfl, P, R, hm, fun _ h => h⟩)) hk

private theorem bssl_callPointAddDisj
    (hAddPt : ∀ args m Q X, p256PointAddSpec args m Q X →
      Γ "p256_point_add" [i64, i64, i64, i64] [] args m Q X)
    {out pp pq ws : BitVec 64} {P Qp : JacPt} {R : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hm : (jacAny out ⋆ jacMem pp P ⋆ jacMem pq Qp ⋆ wsMem 12 ws ⋆ R) m)
    (hk : ∀ m', (jacMem out (jacAddMont P Qp) ⋆ jacMem pp P ⋆ jacMem pq Qp ⋆ wsMem 12 ws ⋆ R) m' →
      wp Γ Q X k m') :
    wp Γ Q X (callVoid4K "p256_point_add" out pp pq ws k) m :=
  bssl_wp_void_call (hAddPt _ m _ _ (Or.inl ⟨P, Qp, R, hm, fun _ h => h⟩)) hk

private theorem bssl_callFeInvDisj
    (hInv : ∀ args m Q X, p256FeInvSpec args m Q X →
      Γ "p256_fe_inv" [i64, i64, i64] [] args m Q X)
    {out pa ws : BitVec 64} {a : Nat} {R : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hm : (feAny out ⋆ feMem pa a ⋆ wsMem 6 ws ⋆ R) m)
    (hk : ∀ m', (feMem out (montInvChain a) ⋆ feMem pa a ⋆ wsMem 6 ws ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (callVoid3K "p256_fe_inv" out pa ws k) m :=
  bssl_wp_void_call (hInv _ m _ _ (Or.inl ⟨a, R, hm, fun _ h => h⟩)) hk

private theorem bssl_callBe32SwapDisj
    (hSwap : ∀ args m Q X, p256Be32SwapSpec args m Q X →
      Γ "p256_be32_swap" [i64, i64] [] args m Q X)
    {dst src : BitVec 64} {oldDst srcBs : List UInt8} {H R₁ R₂ : Mem 64 → Prop}
    [MemSplit (Eq (oldDst.At dst)) H R₁] [MemSplit (Eq (srcBs.At src)) R₁ R₂]
    {k : Expr Val Cont rs} (ho : oldDst.length = 32) (hs : srcBs.length = 32) (hm : H m)
    (hk : ∀ m', (Eq (srcBs.reverse.At dst) ⋆ Eq (srcBs.At src) ⋆ R₂) m' → wp Γ Q X k m') :
    wp Γ Q X (callVoid2K "p256_be32_swap" dst src k) m := by
  have hm' : (Eq (oldDst.At dst) ⋆ Eq (srcBs.At src) ⋆ R₂) m := split2_fwd hm
  exact bssl_wp_void_call
    (hSwap _ m _ _ (Or.inl ⟨oldDst, srcBs, R₂, ho, hs, hm', fun _ h => h⟩)) hk

private theorem bssl_callBe32SwapFromFeAny
    (hSwap : ∀ args m Q X, p256Be32SwapSpec args m Q X →
      Γ "p256_be32_swap" [i64, i64] [] args m Q X)
    {dst src : BitVec 64} {srcBs : List UInt8} {H R₁ R₂ : Mem 64 → Prop}
    [MemSplit (feAny dst) H R₁] [MemSplit (Eq (srcBs.At src)) R₁ R₂]
    {k : Expr Val Cont rs} (hs : srcBs.length = 32) (hm : H m)
    (hk : ∀ m', (Eq (srcBs.reverse.At dst) ⋆ Eq (srcBs.At src) ⋆ R₂) m' → wp Γ Q X k m') :
    wp Γ Q X (callVoid2K "p256_be32_swap" dst src k) m := by
  have h2 : (feAny dst ⋆ (Eq (srcBs.At src) ⋆ R₂)) m :=
    sep_ac (split2_fwd (A := feAny dst) (B := Eq (srcBs.At src)) hm)
  obtain ⟨old, hold, hm1⟩ := feAny_elim h2
  rw [array64_eq_bytes64_At dst old (by rw [hold]; decide)] at hm1
  exact bssl_wp_void_call (hSwap _ m _ _ (Or.inl ⟨bytes64 old, srcBs, R₂,
    by rw [bytes64_length, hold], hs, sep_ac hm1, fun _ h => h⟩)) hk

private theorem bssl_callScalarValid
    (hSV : ∀ args m Q X, p256ScalarValidSpec args m Q X →
      Γ "p256_scalar_valid" [i64] [i64] args m Q X)
    {pscalar : BitVec 64} {ds : List (BitVec 64)} {H R : Mem 64 → Prop}
    [MemSplit (array64 pscalar ds) H R] {k : Tup Val [i64] → Expr Val Cont rs}
    (hds : ds.length = 4) (hm : H m)
    (hk : wp Γ Q X (k (if p256ScalarValid (limbsVal ds) then 1#64 else 0#64, ())) m) :
    wp Γ Q X (.call (as := [i64]) (bs := [i64]) "p256_scalar_valid" (.var pscalar, ()) k) m := by
  have hm' : (array64 pscalar ds ⋆ R) m := split1_fwd hm
  exact bssl_wp_ret1_call (P := fun r m' =>
    r = (if p256ScalarValid (limbsVal ds) then 1#64 else 0#64) ∧ m' = m)
    (hSV _ m _ _ ⟨ds, R, hds, hm', ⟨rfl, rfl⟩⟩) fun _ _ ⟨hr, hm''⟩ => by
      subst hr; subst hm''; exact hk

private theorem bssl_callMemzeroImm
    (hZero : ∀ args m Q X, p256MemzeroSpec args m Q X →
      Γ "p256_memzero" [i64, i64] [] args m Q X)
    {buf : BitVec 64} {n : Nat} {oldBs : List UInt8} {H R : Mem 64 → Prop}
    [MemSplit (Eq (oldBs.At buf)) H R] {k : Expr Val Cont rs}
    (hlen : oldBs.length = n) (hlt : n < 2 ^ 64) (hm : H m)
    (hk : ∀ m', (Eq ((List.replicate n 0).At buf) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.call (as := [i64, i64]) (bs := []) "p256_memzero"
      (.var buf, .imm (BitVec.ofNat 64 n), ()) fun _ => k) m := by
  have hm' : (Eq (oldBs.At buf) ⋆ R) m := split1_fwd hm
  exact bssl_wp_void_call (hZero _ m _ _
    ⟨oldBs, R, hlen.symm ▸ hlt, by rw [hlen]; rfl, hm', fun m' hm'' => hlen ▸ hm''⟩) hk

end BsslSteps

local macro "bssl_step_hm " e:term : tactic => `(tactic| refine $e (by framecalc) fun _ hm => ?_)

/-! ## 3. Functional WP Proofs: `point_on_curve`, `scalar_valid`, `be32_swap`, `memzero` -/

/-- Functional WP correctness for `p256_point_on_curve(ppt, ws) -> rc`. -/
public theorem p256PointOnCurve_correct (Γ : Env)
    (hMul : ∀ args m Q X, p256MulSpec args m Q X → Γ "p256_mul" [i64, i64, i64] [] args m Q X)
    (hSqr : ∀ args m Q X, p256SqrSpec args m Q X → Γ "p256_sqr" [i64, i64] [] args m Q X)
    (hAdd : ∀ args m Q X, p256AddEccSpec args m Q X → Γ "p256_add" [i64, i64, i64] [] args m Q X)
    (hSub : ∀ args m Q X, p256SubSpec args m Q X → Γ "p256_sub" [i64, i64, i64] [] args m Q X) :
    ∀ args m Q X, p256PointOnCurveSpec args m Q X →
      Func.spec Γ p256PointOnCurveBody args m Q X := by
  rintro ⟨ppt, ws, ⟨⟩⟩ m Q X ⟨x, y, R, hm, hk⟩
  have ⟨hxLt, hyLt⟩ := bssl_affMem_lt (by framecalc : (affMem ppt x y ⋆ _) m)
  dsimp only [Func.spec, Func.wp, p256PointOnCurveBody]
  t_wp_unfold
  refine bssl_storeConst4K_step (v := p256R2) (by rw [limbsVal4_eq]; exact r2Mod_limbs_val)
    p256R2_lt (by framecalc) fun _ hm => ?_
  bssl_step_hm bssl_callMulDisj hMul
  bssl_step_hm bssl_callMulDisj hMul
  bssl_step_hm bssl_callSqrDisj hSqr
  refine bssl_storeConst4K_step (v := p256RMod) (by rw [limbsVal4_eq]; exact rMod_limbs_val)
    p256RMod_lt (by framecalc) fun _ hm => ?_
  bssl_step_hm bssl_callAddDisjSame hAdd
  bssl_step_hm bssl_callAddAliasA hAdd
  bssl_step_hm bssl_callSqrDisj hSqr
  bssl_step_hm bssl_callSubAliasA hSub
  bssl_step_hm bssl_callMulAliasA hMul
  refine bssl_storeConst4K_step (v := b256Mont) b256Mont_limbs_val b256Mont_lt
    (by framecalc) fun _ hm => ?_
  bssl_step_hm bssl_callAddAliasA hAdd
  refine bssl_callSubAliasA hSub (by framecalc) fun mEnd hmEnd => ?_
  refine bssl_isZero4K_step (by framecalc) ?_
  t_wp_unfold
  change Q (if fpSub (montSqr (montMul y p256R2))
      (fpAdd (montMul (fpSub (montSqr (montMul x p256R2))
        (fpAdd (fpAdd p256RMod p256RMod) p256RMod)) (montMul x p256R2)) b256Mont) = 0
      then 1#64 else 0#64, ()) mEnd
  rw [montMul_R2 x, montMul_R2 y]
  have hiff : fpSub (montSqr (toMont y))
      (fpAdd (montMul (fpSub (montSqr (toMont x)) (fpAdd (fpAdd p256RMod p256RMod) p256RMod))
        (toMont x)) b256Mont) = 0 ↔ p256OnCurveB x y = true := by
    rw [fpSub_eq_zero_iff (montSqr_lt _) (fpAdd_lt _ _), p256OnCurveMont_eq x y hxLt hyLt,
      p256OnCurveB, decide_eq_true_eq]
    exact ⟨fun h => ⟨hxLt, hyLt, h⟩, fun ⟨_, _, h⟩ => h⟩
  have hrc : (if fpSub (montSqr (toMont y))
      (fpAdd (montMul (fpSub (montSqr (toMont x)) (fpAdd (fpAdd p256RMod p256RMod) p256RMod))
        (toMont x)) b256Mont) = 0 then 1#64 else 0#64) =
      (if p256OnCurveB x y = true then 1#64 else 0#64) := by
    by_cases hc : p256OnCurveB x y = true
    · simp [hc, hiff.mpr hc]
    · simp [hc, mt hiff.mp hc]
  rw [hrc]; exact hk mEnd (by framecalc)

/-- Functional WP correctness for `p256_scalar_valid(pscalar) -> rc`. -/
public theorem p256ScalarValid_correct (Γ : Env) :
    ∀ args m Q X, p256ScalarValidSpec args m Q X →
      Func.spec Γ p256ScalarValidBody args m Q X := by
  rintro ⟨pscalar, ⟨⟩⟩ m Q X ⟨ds, R, hds, hm, hQ⟩
  obtain ⟨d0, d1, d2, d3, rfl⟩ := list4_bv_eq hds
  dsimp only [Func.spec, Func.wp, p256ScalarValidBody]
  refine load4K_spec d0 d1 d2 d3 hm ?_
  t_wp_unfold
  repeat (refine wp_subb_mk _ _ _ _ fun _ _ _ => ?_)
  rename_i s0 w0 h0 s1 w1 h1 s2 w2 h2 s3 w3 h3
  simp only [Arg.val, Bool.toNat_false, Nat.add_zero] at h0 h1 h2 h3
  t_wp_unfold
  have hw3 : w3 = true ↔ limbsVal [d0, d1, d2, d3] < n256 := bssl_ltN256_borrow_iff h0 h1 h2 h3
  have hnz : (((d0 ||| d1) ||| (d2 ||| d3)) != 0#64) = true ↔ 1 ≤ limbsVal [d0, d1, d2, d3] := by
    rw [bne_iff_ne, ne_eq, bssl_or4_eq_zero_iff]; omega
  have hok : ((((d0 ||| d1) ||| (d2 ||| d3)) != 0#64) && w3) =
      p256ScalarValid (limbsVal [d0, d1, d2, d3]) := by
    apply Bool.eq_iff_iff.mpr
    rw [Bool.and_eq_true, hnz, hw3, p256ScalarValid, decide_eq_true_eq]
  change Q (if ((((d0 ||| d1) ||| (d2 ||| d3)) != 0#64) && w3) = true then 1#64 else 0#64, ()) m
  rw [hok]; exact hQ

/-- Two-layout (`disjoint ∨ dst = src`) WP correctness for `p256_be32_swap(dst, src)`. -/
public theorem p256Be32Swap_correct (Γ : Env) :
    ∀ args m Q X, p256Be32SwapSpec args m Q X → Func.spec Γ p256Be32SwapBody args m Q X := by
  rintro ⟨dst, src, ⟨⟩⟩ m Q X (⟨oldDst, srcBs, R, ho, hs, hm, hQ⟩ | ⟨rfl, srcBs, R, hs, hm, hQ⟩)
  · have hAtO := eq_At_to_array64_n (p := dst) 4 (by decide) ho
    have hAtS := eq_At_to_array64_n (p := src) 4 (by decide) hs
    obtain ⟨w0, w1, w2, w3, hwEq⟩ := list4_bv_eq (decodeLimbs64_length 4 srcBs)
    have hbytes : bytes64 [w0, w1, w2, w3] = srcBs := by
      rw [← hwEq]; exact bytes64_decodeLimbs64 4 srcBs hs
    have hmArr : (array64 dst (decodeLimbs64 4 oldDst) ⋆ array64 src [w0, w1, w2, w3] ⋆ R) m := by
      rw [← hwEq, ← hAtO, ← hAtS]; exact hm
    dsimp only [Func.spec, Func.wp, p256Be32SwapBody]
    refine load4K_spec w0 w1 w2 w3 (split1_fwd (A := array64 src [w0, w1, w2, w3]) hmArr) ?_
    t_wp_unfold
    change wp Γ Q X (store4K dst (bswapBits w3) (bswapBits w2) (bswapBits w1) (bswapBits w0)
      (.ret ())) m
    refine store4K_spec (decodeLimbs64_length 4 oldDst)
      (split1_fwd (A := array64 dst (decodeLimbs64 4 oldDst)) hmArr) fun m' hm' => ?_
    t_wp_unfold
    rw [array64_eq_bytes64_At dst _ (by simp), bytes64_bswap4_eq_reverse, hbytes,
      array64_eq_bytes64_At src _ (by simp), hbytes] at hm'
    exact hQ m' (sep_ac hm')
  · have hAtS := eq_At_to_array64_n (p := dst) 4 (by decide) hs
    obtain ⟨w0, w1, w2, w3, hwEq⟩ := list4_bv_eq (decodeLimbs64_length 4 srcBs)
    have hbytes : bytes64 [w0, w1, w2, w3] = srcBs := by
      rw [← hwEq]; exact bytes64_decodeLimbs64 4 srcBs hs
    have hmArr : (array64 dst [w0, w1, w2, w3] ⋆ R) m := by rw [← hwEq, ← hAtS]; exact hm
    dsimp only [Func.spec, Func.wp, p256Be32SwapBody]
    refine load4K_spec w0 w1 w2 w3 hmArr ?_
    t_wp_unfold
    change wp Γ Q X (store4K dst (bswapBits w3) (bswapBits w2) (bswapBits w1) (bswapBits w0)
      (.ret ())) m
    refine store4K_spec (old := [w0, w1, w2, w3]) rfl hmArr fun m' hm' => ?_
    t_wp_unfold
    rw [array64_eq_bytes64_At dst _ (by simp), bytes64_bswap4_eq_reverse, hbytes] at hm'
    exact hQ m' hm'

/-- Functional WP correctness for `p256_memzero(buf, len)`. -/
public theorem p256Memzero_correct (Γ : Env) :
    ∀ args m Q X, p256MemzeroSpec args m Q X → Func.spec Γ p256MemzeroBody args m Q X := by
  rintro ⟨buf, len, ⟨⟩⟩ m Q X ⟨oldBs, R, hlt, rfl, hm, hQ⟩
  dsimp only [Func.spec, Func.wp, p256MemzeroBody]
  t_wp_unfold
  refine ⟨fun h0 => ?_, fun hne => ?_⟩
  · have hlen0 : oldBs.length = 0 := by
      have ht := congrArg BitVec.toNat h0
      simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] using ht
    have hnil : oldBs = [] := List.eq_nil_of_length_eq_zero hlen0
    subst hnil; exact hQ m hm
  · have hpos : 0 < oldBs.length := by
      cases h : oldBs.length with
      | zero => exact absurd (by rw [h]; rfl) hne
      | succ _ => omega
    refine wp_loop_break_group
      (BrkPost := fun _ m' => (Eq ((List.replicate oldBs.length 0).At buf) ⋆ R) m')
      (Inv := fun rem (i, ()) m' =>
        rem = oldBs.length - i.toNat ∧ i.toNat < oldBs.length ∧
        (Eq ((List.replicate i.toNat 0 ++ oldBs.drop i.toNat).At buf) ⋆ R) m')
      ?_ ?_ ?_
    · intro _ _ m' hbrk; t_wp_unfold; exact hQ m' hbrk
    · rintro B L _ ⟨i, ⟨⟩⟩ m' hB hL ⟨rfl, hi, hm'⟩
      dsimp only [Blocks.get]; t_wp_unfold
      have hst := bssl_store_zero_byte_At hi (Nat.le_of_lt hlt) hm'
      rw [BitVec.ofNat_toNat] at hst
      refine ⟨hst.1, ?_⟩
      have hi1_toNat : (i + 1).toNat = i.toNat + 1 :=
        toNat_add_of_lt (by change i.toNat + 1 < 2 ^ 64; omega)
      have hlen_toNat : (BitVec.ofNat 64 oldBs.length).toNat = oldBs.length := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
      have hult : ((i + 1).ult (BitVec.ofNat 64 oldBs.length)) =
          decide (i.toNat + 1 < oldBs.length) := by
        simp only [BitVec.ult, hi1_toNat, hlen_toNat]
      refine ⟨fun hmore => ?_, fun hdone => ?_⟩
      · have hlt1 : i.toNat + 1 < oldBs.length := by
          rw [hult, decide_eq_true_eq] at hmore; exact hmore
        exact hL (oldBs.length - (i + 1).toNat) (i + 1, ()) _ (by omega)
          ⟨rfl, by omega, by rw [hi1_toNat]; exact hst.2⟩
      · have heq1 : i.toNat + 1 = oldBs.length := by
          rw [hult, decide_eq_false_iff_not] at hdone; omega
        have hmFin := hst.2
        rw [heq1, List.drop_eq_nil_of_le (Nat.le_refl _), List.append_nil] at hmFin
        exact hB () _ hmFin
    · intro _ L _ hL; t_wp_unfold
      exact hL oldBs.length (0#64, ()) m ⟨by simp, hpos, by simpa using hm⟩

/-! ## 4. Checked Scalar Multiplication (`scalarmult_checked` & `scalarmult_bytes_checked`) -/

/-- Functional WP correctness for `p256_scalarmult_checked(out, pscalar, ppt, ws) -> rc`. -/
public theorem p256ScalarmultChecked_correct (Γ : Env)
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
    ∀ args m Q X, p256ScalarmultCheckedSpec args m Q X →
      Func.spec Γ p256ScalarmultCheckedBody args m Q X := by
  rintro ⟨out, pscalar, ppt, ws, ⟨⟩⟩ m Q X ⟨ks, x, y, R, hks, hm, hk⟩
  obtain ⟨k0, k1, k2, k3, rfl⟩ := list4_bv_eq hks
  have hxyLt : x < p256 ∧ y < p256 := bssl_affMem_lt (by framecalc : (affMem ppt x y ⋆ _) m)
  dsimp only [Func.spec, Func.wp, p256ScalarmultCheckedBody]
  refine load4K_spec k0 k1 k2 k3 (split1_fwd (A := array64 pscalar [k0, k1, k2, k3]) hm) ?_
  t_wp_unfold
  refine bssl_storeConst4K_step (v := p256R2)
    (by rw [limbsVal4_eq]; exact r2Mod_limbs_val) p256R2_lt (by framecalc) fun _ hm => ?_
  bssl_step_hm bssl_callMulDisj hMul
  t_wp_unfold
  bssl_step_hm bssl_callMulDisj hMul
  refine bssl_isZero8K_step (by framecalc) ?_
  refine bssl_storeConst4K_step (v := p256RMod)
    (by rw [limbsVal4_eq]; exact rMod_limbs_val) p256RMod_lt (by framecalc) fun m4 hm => ?_
  have hws0 : (feAny ws ⋆ (feAny (ws + 32#64) ⋆ feAny (ws + 64#64) ⋆ feAny (ws + 96#64) ⋆
      feAny (ws + 128#64) ⋆ feAny (ws + 160#64) ⋆ jacAny (ws + 192#64) ⋆ jacAny (ws + 288#64) ⋆
      feMem (ws + 384#64) (montMul x p256R2) ⋆ feMem (ws + 384#64 + 32#64) (montMul y p256R2) ⋆
      feAny (ws + 384#64 + 64#64) ⋆ jacAny (ws + 480#64) ⋆ jacAny (ws + 576#64) ⋆
      feMem (ws + 672#64) p256RMod ⋆ affAny out ⋆ array64 pscalar [k0, k1, k2, k3] ⋆
      affMem ppt x y ⋆ R)) m4 := by framecalc
  refine bssl_storeConst4K_step (v := 0) (by decide) p256_pos hws0 fun _ hm => ?_
  t_wp_unfold
  refine bssl_callSelectDisj hSel (by framecalc) fun _ hm => ?_
  have hzVal : (if (if x = 0 ∧ y = 0 then 1#64 else 0#64) = 0#64 then p256RMod else 0) =
      (if x = 0 ∧ y = 0 then 0 else p256RMod) := by
    by_cases h0 : x = 0 ∧ y = 0 <;> simp [h0]
  rw [hzVal] at hm
  refine bssl_storeConst4K_step (v := 0) (by decide) p256_pos (by framecalc) fun _ hm => ?_
  t_wp_unfold
  refine bssl_storeConst4K_step (v := 0) (by decide) p256_pos (by framecalc) fun _ hm => ?_
  t_wp_unfold
  refine bssl_storeConst4K_step (v := 0) (by decide) p256_pos (by framecalc) fun mInit hmInit => ?_
  let kVal := limbsVal [k0, k1, k2, k3]
  let Pmont : JacPt :=
    ⟨montMul x p256R2, montMul y p256R2, if x = 0 ∧ y = 0 then 0 else p256RMod⟩
  obtain ⟨FinalPt, hFinalPt⟩ :
      ∃ fp : JacPt, fp = jacScalarMulLoopMont kVal Pmont 256 JacPt.inf := ⟨_, rfl⟩
  let FrameRest : Mem 64 → Prop :=
    feAny (ws + 672#64) ⋆ affAny out ⋆ array64 pscalar [k0, k1, k2, k3] ⋆ affMem ppt x y ⋆ R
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
  · intro _ _ m' hmLoop
    rw [Blocks.get]
    have hmZ : (feMem (ws + 480#64 + 64#64) FinalPt.Z ⋆ (feMem (ws + 480#64) FinalPt.X ⋆
        feMem (ws + 480#64 + 32#64) FinalPt.Y ⋆ jacMem (ws + 384#64) Pmont ⋆
        jacAny (ws + 576#64) ⋆ wsMem 12 ws ⋆ FrameRest)) m' := by
      rw [jacMem_eq (p := ws + 480#64)] at hmLoop; framecalc using hmLoop
    refine bssl_isZero4K_step hmZ ?_
    t_wp_unfold
    have hZiff : FinalPt.Z = 0 ↔ (jacScalarMul kVal (JacPt.ofAff (.pt x y))).Z = 0 := by
      rw [hFinalPt]; exact bssl_jacFromMont_scalarMulLoop_Z_zero kVal x y hxyLt.1 hxyLt.2
    have hNonInf :
        (if (if FinalPt.Z = 0 then 1#64 else 0#64) = 0 then (1 : BitVec 64) else 0) =
        (if (jacScalarMul kVal (JacPt.ofAff (.pt x y))).Z ≠ 0 then 1#64 else 0#64) := by
      by_cases hz : (jacScalarMul kVal (JacPt.ofAff (.pt x y))).Z = 0
      · simp [hz, hZiff.mpr hz]
      · simp [hz, mt hZiff.mp hz]
    rw [hNonInf]
    let nonInf : BitVec 64 :=
      if (jacScalarMul kVal (JacPt.ofAff (.pt x y))).Z ≠ 0 then 1#64 else 0#64
    have hmSplit : (feAny (ws + 576#64) ⋆ feMem (ws + 480#64 + 64#64) FinalPt.Z ⋆ wsMem 6 ws ⋆
        (wsMem 6 (ws + 192#64) ⋆ feMem (ws + 480#64) FinalPt.X ⋆
        feMem (ws + 480#64 + 32#64) FinalPt.Y ⋆
        feAny (ws + 576#64 + 32#64) ⋆ feAny (ws + 576#64 + 64#64) ⋆
        jacAny (ws + 384#64) ⋆ FrameRest)) m' := by
      rw [jacMem_eq (p := ws + 480#64), jacAny_eq (p := ws + 576#64), wsMem_12_split6] at hmLoop
      framecalc using hmLoop
    refine bssl_callFeInvDisj hInv hmSplit fun _ hm => ?_
    t_wp_unfold
    bssl_step_hm bssl_callSqrDisj hSqr
    bssl_step_hm bssl_callMulDisj hMul
    bssl_step_hm bssl_callMulAliasB hMul
    bssl_step_hm bssl_callMulAliasB hMul
    refine bssl_storeConst4K_step (v := 1) (by decide) (by decide) (by framecalc) fun m6 hm6 => ?_
    have hmWs6 : (feAny ws ⋆ feAny (ws + 32#64) ⋆ feAny (ws + 64#64) ⋆
        feAny (ws + 96#64) ⋆ feAny (ws + 128#64) ⋆ feAny (ws + 160#64) ⋆
        (feMem (ws + 576#64 + 32#64) (montMul FinalPt.X (montSqr (montInvChain FinalPt.Z))) ⋆
         feMem (ws + 576#64 + 64#64)
           (montMul FinalPt.Y
             (montMul (montSqr (montInvChain FinalPt.Z)) (montInvChain FinalPt.Z))) ⋆
         feMem (ws + 672#64) 1 ⋆ wsMem 6 (ws + 192#64) ⋆
         feMem (ws + 480#64) FinalPt.X ⋆ feMem (ws + 480#64 + 32#64) FinalPt.Y ⋆
         feMem (ws + 480#64 + 64#64) FinalPt.Z ⋆ feMem (ws + 576#64) (montInvChain FinalPt.Z) ⋆
         jacAny (ws + 384#64) ⋆ affAny out ⋆ array64 pscalar [k0, k1, k2, k3] ⋆
         affMem ppt x y ⋆ R)) m6 := by
      rw [wsMem_6_eq] at hm6; framecalc using hm6
    refine bssl_callMulDisj hMul (by framecalc using hmWs6) fun _ hm => ?_
    t_wp_unfold
    bssl_step_hm bssl_callMulDisj hMul
    t_wp_unfold
    refine bssl_storeConst4K_step (v := 0) (by decide) p256_pos (by framecalc) fun _ hm => ?_
    bssl_step_hm bssl_callSelectDisj hSel
    t_wp_unfold
    refine bssl_callSelectDisj hSel (by framecalc) fun mEnd hmEnd => ?_
    t_wp_unfold
    have hFinalEq :
        (montMul (montMul FinalPt.X (montSqr (montInvChain FinalPt.Z))) 1,
         montMul (montMul FinalPt.Y
           (montMul (montSqr (montInvChain FinalPt.Z)) (montInvChain FinalPt.Z))) 1) =
        p256ScalarMul kVal x y := by
      rw [hFinalPt, ← p256ScalarMulMont_eq_p256ScalarMul]
      unfold p256ScalarMulMont jacToAffPairMont
      rw [Nat.mod_eq_of_lt hxyLt.1, Nat.mod_eq_of_lt hxyLt.2, montMul_one, montMul_one]
    have hpairX := congrArg Prod.fst hFinalEq
    have hpairY := congrArg Prod.snd hFinalEq
    have hselX : (if nonInf = 0#64 then 0 else (p256ScalarMul kVal x y).1) =
        (if (jacScalarMul kVal (JacPt.ofAff (.pt x y))).Z ≠ 0 then
          (p256ScalarMul kVal x y).1 else 0) := by
      dsimp only [nonInf]
      by_cases hz : (jacScalarMul kVal (JacPt.ofAff (.pt x y))).Z ≠ 0 <;> simp [hz]
    have hselY : (if nonInf = 0#64 then 0 else (p256ScalarMul kVal x y).2) =
        (if (jacScalarMul kVal (JacPt.ofAff (.pt x y))).Z ≠ 0 then
          (p256ScalarMul kVal x y).2 else 0) := by
      dsimp only [nonInf]
      by_cases hz : (jacScalarMul kVal (JacPt.ofAff (.pt x y))).Z ≠ 0 <;> simp [hz]
    dsimp only [montMul, montSqr] at hpairX hpairY hmEnd
    rw [hpairX, hpairY, hselX, hselY] at hmEnd
    apply hk mEnd
    have h12 : (wsMem 12 ws ⋆
        (affMem out
          (if (jacScalarMul kVal (JacPt.ofAff (.pt x y))).Z ≠ 0 then
            (p256ScalarMul kVal x y).1 else 0)
          (if (jacScalarMul kVal (JacPt.ofAff (.pt x y))).Z ≠ 0 then
            (p256ScalarMul kVal x y).2 else 0) ⋆
        array64 pscalar [k0, k1, k2, k3] ⋆ affMem ppt x y ⋆ jacAny (ws + 384#64) ⋆
        jacAny (ws + 480#64) ⋆ jacAny (ws + 576#64) ⋆ feAny (ws + 672#64) ⋆ R)) mEnd := by
      rw [wsMem_12_split6, wsMem_6_eq, jacAny_eq (p := ws + 480#64), jacAny_eq (p := ws + 576#64)]
      framecalc using hmEnd
    rw [wsMem_22_eq]
    have h12' : (affMem out
        (if (jacScalarMul kVal (JacPt.ofAff (.pt x y))).Z ≠ 0 then
          (p256ScalarMul kVal x y).1 else 0)
        (if (jacScalarMul kVal (JacPt.ofAff (.pt x y))).Z ≠ 0 then
          (p256ScalarMul kVal x y).2 else 0) ⋆
        array64 pscalar [k0, k1, k2, k3] ⋆ affMem ppt x y ⋆
        (wsMem 12 ws ⋆ jacAny (ws + 384#64) ⋆ jacAny (ws + 480#64) ⋆
          jacAny (ws + 576#64) ⋆ feAny (ws + 672#64)) ⋆ R) mEnd := by
      framecalc using h12
    exact h12'
  · rintro B L _ ⟨rem, ⟨⟩⟩ mCur hB hL ⟨rfl, hrem1, hrem256, acc, hInvEq, hmCur⟩
    dsimp only [Blocks.get]; t_wp_unfold
    have ht_nat := bv_sub1_toNat hrem1
    refine bssl_extractBit4K_step k0 k1 k2 k3 (rem - 1#64) (by omega) _ ?_
    have hmDblIn : (jacMem (ws + 480#64) acc ⋆ wsMem 6 ws ⋆
        (wsMem 6 (ws + 192#64) ⋆ jacMem (ws + 384#64) Pmont ⋆
          jacAny (ws + 576#64) ⋆ FrameRest)) mCur := by
      rw [wsMem_12_split6] at hmCur; framecalc
    refine bssl_callPointDoubleAlias hDbl hmDblIn fun m1 hm1 => ?_
    have hmAddIn : (jacAny (ws + 576#64) ⋆ jacMem (ws + 480#64) (jacDoubleMont acc) ⋆
        jacMem (ws + 384#64) Pmont ⋆ wsMem 12 ws ⋆ FrameRest) m1 := by
      rw [wsMem_12_split6]; framecalc
    refine bssl_callPointAddDisj hAddPt hmAddIn fun m2 hm2 => ?_
    refine bssl_pointSelectK_aliasA hSel (by framecalc) fun m3 hm3 => ?_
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
  · intro _ L _ hL
    exact hL 256 (256#64, ()) mInit ⟨rfl, by decide, by decide, JacPt.inf, hFinalPt.symm, by
      dsimp only [Pmont, JacPt.inf, FrameRest]
      rw [jacMem_eq, jacMem_eq, wsMem_12_eq, wsMem_6_eq]
      framecalc using hmInit⟩

private theorem bssl_bytesChecked_zeroHead64 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hZero : ∀ args m Q X, p256MemzeroSpec args m Q X →
      Γ "p256_memzero" [i64, i64] [] args m Q X)
    {pscalar ppt pout : BitVec 64} {sBs ptBs out0 : List UInt8} {R : Mem 64 → Prop}
    (ho768 : out0.length = 768)
    (hnone : p256ScalarMulBytesChecked sBs ptBs = none)
    (hbad : ¬ (sBs.length = 32 ∧ ptBs.length = 64 ∧
      littleEndian (ptBs.take 32) < p256 ∧ littleEndian (ptBs.drop 32) < p256))
    (hm : (Eq (sBs.At pscalar) ⋆ Eq (ptBs.At ppt) ⋆ Eq (out0.At pout) ⋆ R) m)
    (hk : ∀ (rc : BitVec 64) (outBs : List UInt8) (m' : Mem 64),
      outBs.length = out0.length → (rc = 0#64 ∨ rc = 1#64) →
      (rc = 1#64 ↔
        out0.length = 768 ∧ p256ScalarMulBytesChecked sBs ptBs = some (outBs.take 64)) →
      (rc = 0#64 → out0.length = 768 →
        p256ScalarMulBytesChecked sBs ptBs = none ∧ outBs.take 64 = List.replicate 64 0) →
      (rc = 0#64 → out0.length ≠ 768 → outBs = out0) →
      (out0.length = 768 → sBs.length = 32 → ptBs.length = 64 →
        littleEndian (ptBs.take 32) < p256 → littleEndian (ptBs.drop 32) < p256 →
        outBs.drop 64 = List.replicate 704 0) →
      (Eq (outBs.At pout) ⋆ Eq (sBs.At pscalar) ⋆ Eq (ptBs.At ppt) ⋆ R) m' →
      Q (rc, ()) m') :
    wp Γ Q X (.call (as := [i64, i64]) (bs := []) "p256_memzero" (.var pout, .imm 64#64, ())
      fun _ => .ret (.imm 0#64, ())) m := by
  have ht64 : (out0.take 64).length = 64 := List.length_take_of_le (by omega)
  have hd64 : (out0.drop 64).length = 704 := by rw [List.length_drop, ho768]
  have hsp : Eq (out0.At pout) =
      (Eq ((out0.take 64).At pout) ⋆ Eq ((out0.drop 64).At (pout + 64#64))) := by
    conv => lhs; rw [← List.take_append_drop 64 out0]
    rw [Mem.At_append_sep _ _ pout (by rw [ht64, hd64]; decide), ht64]
  rw [hsp] at hm
  refine bssl_callMemzeroImm hZero ht64 (by decide) hm fun m' hm' => ?_
  t_wp_unfold
  let outBs := List.replicate 64 0 ++ out0.drop 64
  have hJoin : (Eq (outBs.At pout) ⋆ Eq (sBs.At pscalar) ⋆ Eq (ptBs.At ppt) ⋆ R) m' := by
    have hsep := Mem.At_append_sep (List.replicate 64 0) (out0.drop 64) pout (by simp [hd64])
    rw [List.length_replicate] at hsep
    have h1 : ((Eq ((List.replicate 64 0).At pout) ⋆ Eq ((out0.drop 64).At (pout + 64#64))) ⋆
        (Eq (sBs.At pscalar) ⋆ Eq (ptBs.At ppt) ⋆ R)) m' := sep_ac hm'
    rw [← hsep] at h1; exact sep_ac h1
  refine hk 0#64 outBs m' (by simp [outBs, hd64, ho768]) (Or.inl rfl)
    ⟨fun h => absurd h (by decide), fun ⟨_, hs⟩ => by rw [hnone] at hs; cases hs⟩
    (fun _ _ => ⟨hnone, by simp [outBs]⟩)
    (fun _ hne => absurd ho768 hne)
    (fun _ hs hp hx hy => absurd ⟨hs, hp, hx, hy⟩ hbad) hJoin

/-- Functional WP correctness for hardened 6-arg `p256_scalarmult_bytes_checked`. -/
public theorem p256ScalarmultBytesChecked_correct (Γ : Env)
    (hSel : ∀ args m Q X, p256SelectznzSpec args m Q X →
      Γ "p256_selectznz" [i64, i64, i64, i64] [] args m Q X)
    (hOnC : ∀ args m Q X, p256PointOnCurveSpec args m Q X →
      Γ "p256_point_on_curve" [i64, i64] [i64] args m Q X)
    (hSV : ∀ args m Q X, p256ScalarValidSpec args m Q X →
      Γ "p256_scalar_valid" [i64] [i64] args m Q X)
    (hZero : ∀ args m Q X, p256MemzeroSpec args m Q X →
      Γ "p256_memzero" [i64, i64] [] args m Q X)
    (hSM : ∀ args m Q X, p256ScalarmultCheckedSpec args m Q X →
      Γ "p256_scalarmult_checked" [i64, i64, i64, i64] [i64] args m Q X) :
    ∀ args m Q X, p256ScalarmultBytesCheckedSpec args m Q X →
      Func.spec Γ p256ScalarmultBytesCheckedBody args m Q X := by
  rintro ⟨pscalar, slen, ppt, plen, pout, olen, ⟨⟩⟩ m Q X
    ⟨sBs, ptBs, out0, R, hsLe, hptLe, hoLe, hm, rfl, rfl, rfl, hk⟩
  dsimp only [Func.spec, Func.wp, p256ScalarmultBytesCheckedBody]
  t_wp_unfold
  refine ⟨fun hoEq => ?_, fun hoNe => ?_⟩
  · have ho768 : out0.length = 768 :=
      (bssl_bv64_eq_iff hoLe (by decide)).mp (by simpa using hoEq)
    refine ⟨fun hspT => ?_, fun hspF => ?_⟩
    · have hspAnd : BitVec.ofNat 64 sBs.length = 32#64 ∧ BitVec.ofNat 64 ptBs.length = 64#64 := by
        simpa [Bool.and_eq_true] using hspT
      have hs32 : sBs.length = 32 := (bssl_bv64_eq_iff hsLe (by decide)).mp hspAnd.1
      have hp64 : ptBs.length = 64 := (bssl_bv64_eq_iff hptLe (by decide)).mp hspAnd.2
      have hptSplit := eq_At_64_split (p := ppt) hp64
      have hmPt : (array64 ppt (decodeLimbs64 4 (ptBs.take 32)) ⋆
          array64 (ppt + 32#64) (decodeLimbs64 4 (ptBs.drop 32)) ⋆
          Eq (sBs.At pscalar) ⋆ Eq (out0.At pout) ⋆ R) m := by
        have h1 : (Eq (ptBs.At ppt) ⋆ Eq (sBs.At pscalar) ⋆ Eq (out0.At pout) ⋆ R) m := sep_ac hm
        rw [hptSplit] at h1; exact sep_ac h1
      obtain ⟨x0, x1, x2, x3, hxEq⟩ := list4_bv_eq (decodeLimbs64_length 4 (ptBs.take 32))
      obtain ⟨y0, y1, y2, y3, hyEq⟩ := list4_bv_eq (decodeLimbs64_length 4 (ptBs.drop 32))
      have hxVal : limbsVal [x0, x1, x2, x3] = littleEndian (ptBs.take 32) := by
        rw [← hxEq]; exact limbsVal_decodeLimbs64_32 (List.length_take_of_le (by omega))
      have hyVal : limbsVal [y0, y1, y2, y3] = littleEndian (ptBs.drop 32) := by
        rw [← hyEq]; exact limbsVal_decodeLimbs64_32 (by rw [List.length_drop, hp64])
      rw [hxEq, hyEq] at hmPt
      refine load4K_spec x0 x1 x2 x3 (split1_fwd (A := array64 ppt [x0, x1, x2, x3]) hmPt) ?_
      refine bssl_ltP256EccK_spec x0 x1 x2 x3 _ fun wx hwx => ?_
      t_wp_unfold
      refine load4K_spec y0 y1 y2 y3
        (split1_fwd (A := array64 (ppt + 32#64) [y0, y1, y2, y3]) hmPt) ?_
      refine bssl_ltP256EccK_spec y0 y1 y2 y3 _ fun wy hwy => ?_
      t_wp_unfold
      let x := littleEndian (ptBs.take 32)
      let y := littleEndian (ptBs.drop 32)
      refine ⟨fun hxyT => ?_, fun hxyF => ?_⟩
      · have hxyAnd : wx = true ∧ wy = true := Bool.and_eq_true _ _ |>.mp hxyT
        have hxLt : x < p256 := by dsimp only [x]; rw [← hxVal]; exact hwx.mp hxyAnd.1
        have hyLt : y < p256 := by dsimp only [y]; rw [← hyVal]; exact hwy.mp hxyAnd.2
        have hsArr : Eq (sBs.At pscalar) = array64 pscalar (decodeLimbs64 4 sBs) :=
          eq_At_to_array64_n 4 (by decide) hs32
        have hmWork : (affAny pout ⋆ array64 pscalar (decodeLimbs64 4 sBs) ⋆
            affMem ppt x y ⋆ wsMem 22 (pout + 64#64) ⋆ R) m := by
          have hws24 : (wsMem 24 pout ⋆ (Eq (sBs.At pscalar) ⋆ Eq (ptBs.At ppt) ⋆ R)) m :=
            sep_mono_left (fun _ h => eq_At_to_wsMem 24 pout out0 (by omega) (by decide) h)
              (sep_ac hm)
          rw [bssl_wsMem_24_split22, hsArr, hptSplit, hxEq, hyEq] at hws24
          have hB : ((array64 ppt [x0, x1, x2, x3] ⋆ array64 (ppt + 32#64) [y0, y1, y2, y3]) ⋆
              (affAny pout ⋆ array64 pscalar (decodeLimbs64 4 sBs) ⋆
                wsMem 22 (pout + 64#64) ⋆ R)) m := sep_ac hws24
          exact sep_ac (sep_mono_left (fun _ => Std.ExtHashMap.sep_mono
            (P' := feMem ppt x) (Q' := feMem (ppt + 32#64) y)
            (fun _ h1 => ⟨[x0, x1, x2, x3], rfl, hxVal, hxLt, h1⟩)
            (fun _ h2 => ⟨[y0, y1, y2, y3], rfl, hyVal, hyLt, h2⟩)) hB)
        have hmOnC : (affMem ppt x y ⋆ wsMem 6 (pout + 64#64) ⋆
            (wsMem 16 (pout + 64#64 + 192#64) ⋆ affAny pout ⋆
              array64 pscalar (decodeLimbs64 4 sBs) ⋆ R)) m := by
          rw [bssl_wsMem_22_split6 (pout + 64#64)] at hmWork; exact sep_ac hmWork
        refine bssl_wp_ret1_call (P := fun r m1 =>
            r = (if p256OnCurveB x y = true then 1#64 else 0#64) ∧
            (affMem ppt x y ⋆ wsMem 6 (pout + 64#64) ⋆
              (wsMem 16 (pout + 64#64 + 192#64) ⋆ affAny pout ⋆
                array64 pscalar (decodeLimbs64 4 sBs) ⋆ R)) m1)
          (hOnC _ m _ _ ⟨x, y, _, hmOnC, fun m1 hm1 => ⟨rfl, hm1⟩⟩)
          fun onC m1 ⟨honC, hm1⟩ => ?_
        subst honC; t_wp_unfold
        have hm1W : (affAny pout ⋆ array64 pscalar (decodeLimbs64 4 sBs) ⋆
            affMem ppt x y ⋆ wsMem 22 (pout + 64#64) ⋆ R) m1 := by
          rw [bssl_wsMem_22_split6 (pout + 64#64)]; exact sep_ac hm1
        refine ⟨fun honCT => ?_, fun honCF => ?_⟩
        · have hOnCurve : p256OnCurveB x y = true := by
            cases hc : p256OnCurveB x y
            · simp only [hc, Bool.false_eq_true, ↓reduceIte] at honCT
              exact absurd honCT (by decide)
            · rfl
          refine bssl_callScalarValid hSV (decodeLimbs64_length 4 sBs) hm1W ?_
          rw [limbsVal_decodeLimbs64_32 hs32]
          let d := littleEndian sBs
          refine bssl_wp_ret1_call (P := fun r m3 =>
              let Qj := jacScalarMul (limbsVal (decodeLimbs64 4 sBs)) (JacPt.ofAff (.pt x y))
              let p := p256ScalarMul (limbsVal (decodeLimbs64 4 sBs)) x y
              r = (if Qj.Z ≠ 0 then 1#64 else 0#64) ∧
              (affMem pout (if Qj.Z ≠ 0 then p.1 else 0) (if Qj.Z ≠ 0 then p.2 else 0) ⋆
                array64 pscalar (decodeLimbs64 4 sBs) ⋆ affMem ppt x y ⋆
                wsMem 22 (pout + 64#64) ⋆ R) m3)
            (hSM _ m1 _ _ ⟨decodeLimbs64 4 sBs, x, y, R, decodeLimbs64_length 4 _, hm1W,
              fun m3 hm3 => ⟨rfl, hm3⟩⟩) fun nonInf m3 ⟨hnonInf, hm3⟩ => ?_
          subst hnonInf
          rw [limbsVal_decodeLimbs64_32 hs32] at hm3 ⊢
          t_wp_unfold
          let Qj := jacScalarMul d (JacPt.ofAff (.pt x y))
          let ox := (p256ScalarMul d x y).1
          let oy := (p256ScalarMul d x y).2
          let okBV : BitVec 64 :=
            (if p256ScalarValid d = true then 1#64 else 0#64) &&&
            (if Qj.Z ≠ 0 then 1#64 else 0#64)
          have hokEq : okBV = if p256ScalarValid d = true ∧ Qj.Z ≠ 0 then 1#64 else 0#64 := by
            dsimp only [okBV]
            by_cases hd : p256ScalarValid d = true <;> by_cases hz : Qj.Z ≠ 0 <;> simp [hd, hz]
          have hm3Split : (feAny (pout + 64#64) ⋆
              (wsMem 21 (pout + 64#64 + 32#64) ⋆
               affMem pout (if Qj.Z ≠ 0 then ox else 0) (if Qj.Z ≠ 0 then oy else 0) ⋆
               array64 pscalar (decodeLimbs64 4 sBs) ⋆ affMem ppt x y ⋆ R)) m3 := by
            rw [wsMem] at hm3; exact sep_ac hm3
          refine bssl_storeConst4K_step (v := 0) (by decide) p256_pos hm3Split fun _ hm => ?_
          bssl_step_hm bssl_callSelectAliasB hSel
          t_wp_unfold
          refine bssl_callSelectAliasB hSel (by framecalc) fun m4 hm4 => ?_
          have hmx : (if okBV = 0#64 then 0 else if Qj.Z ≠ 0 then ox else 0) =
              (if p256ScalarValid d = true ∧ Qj.Z ≠ 0 then ox else 0) := by
            rw [hokEq]; by_cases hd : p256ScalarValid d = true <;>
              by_cases hz : Qj.Z ≠ 0 <;> simp [hd, hz]
          have hmy : (if okBV = 0#64 then 0 else if Qj.Z ≠ 0 then oy else 0) =
              (if p256ScalarValid d = true ∧ Qj.Z ≠ 0 then oy else 0) := by
            rw [hokEq]; by_cases hd : p256ScalarValid d = true <;>
              by_cases hz : Qj.Z ≠ 0 <;> simp [hd, hz]
          rw [hmx, hmy] at hm4
          have hm4Ws : (wsMem 22 (pout + 64#64) ⋆
              (affMem pout (if p256ScalarValid d = true ∧ Qj.Z ≠ 0 then ox else 0)
                (if p256ScalarValid d = true ∧ Qj.Z ≠ 0 then oy else 0) ⋆
               array64 pscalar (decodeLimbs64 4 sBs) ⋆ affMem ppt x y ⋆ R)) m4 := by
            rw [wsMem]; framecalc using hm4
          have hm4Eq := sep_mono_left (fun _ => bssl_wsMem_to_eq_At 22 (pout + 64#64) (by decide))
            hm4Ws
          obtain ⟨wsBs, hWs1⟩ := sep_ex_l.mp hm4Eq
          obtain ⟨hwsLen, hWs2⟩ := sep_pure_l.mp hWs1
          have hws704 : wsBs.length = 704 := hwsLen
          refine bssl_callMemzeroImm hZero hws704 (by decide) hWs2 fun m5 hm5 => ?_
          t_wp_unfold
          let rx := if p256ScalarValid d = true ∧ Qj.Z ≠ 0 then ox else 0
          let ry := if p256ScalarValid d = true ∧ Qj.Z ≠ 0 then oy else 0
          let head64 := decodeBytesAux rx 32 ++ decodeBytesAux ry 32
          have hHeadLen : head64.length = 64 := by simp [head64, decodeBytesAux_length]
          have hm5Out : (Eq ((head64 ++ List.replicate 704 0).At pout) ⋆
              Eq (sBs.At pscalar) ⋆ Eq (ptBs.At ppt) ⋆ R) m5 := by
            have h1 := sep_mono_left (P' := Eq (head64.At pout)) (fun _ => bssl_affMem_to_eq_At)
              (split1_fwd (A := affMem pout rx ry) hm5)
            have h2 := sep_mono_left (P' := Eq (ptBs.At ppt)) (fun _ => bssl_affMem_back_64 hp64)
              (split1_fwd (A := affMem ppt x y) h1)
            rw [← hsArr] at h2
            have hsep := Mem.At_append_sep head64 (List.replicate 704 0) pout
              (by rw [hHeadLen, List.length_replicate]; decide)
            rw [hHeadLen] at hsep
            have h3 : ((Eq (head64.At pout) ⋆ Eq ((List.replicate 704 0).At (pout + 64#64))) ⋆
                (Eq (sBs.At pscalar) ⋆ Eq (ptBs.At ppt) ⋆ R)) m5 := by
              rw [show (64 : BitVec 64) = 64#64 from rfl] at h2; framecalc using h2
            rw [← hsep] at h3; exact sep_ac h3
          have hTake : (head64 ++ List.replicate 704 0).take 64 = head64 := by
            rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
          have hDrop : (head64 ++ List.replicate 704 0).drop 64 = List.replicate 704 0 := by
            rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega),
              List.nil_append]
          have hSpecEq : p256ScalarMulBytesChecked sBs ptBs =
              if p256ScalarValid d = true ∧ Qj.Z ≠ 0 then
                some (decodeBytesAux ox 32 ++ decodeBytesAux oy 32)
              else none := by
            unfold p256ScalarMulBytesChecked
            simp only [hs32, hp64, beq_self_eq_true, Bool.and_self, ↓reduceIte]
            change (match p256ScalarMulChecked d x y with
              | some (a, b) => some (decodeBytesAux a 32 ++ decodeBytesAux b 32)
              | none => none) = _
            by_cases hgood : p256ScalarValid d = true ∧ Qj.Z ≠ 0
            · have hsm : p256ScalarMulChecked d x y = some (ox, oy) :=
                (p256ScalarMulChecked_eq_some_iff d x y ox oy).mpr ⟨hgood.1, hOnCurve, hgood.2, rfl⟩
              simp [hgood, hsm]
            · have hsm : p256ScalarMulChecked d x y = none := by
                cases h : p256ScalarMulChecked d x y with
                | none => rfl
                | some p =>
                  have ⟨hd, _, hz, _⟩ := (p256ScalarMulChecked_eq_some_iff d x y p.1 p.2).mp h
                  exact absurd ⟨hd, hz⟩ hgood
              simp [hgood, hsm]
          change Q (okBV, ()) m5
          rw [hokEq]
          by_cases hgood : p256ScalarValid d = true ∧ Qj.Z ≠ 0
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hgood)] at hSpecEq ⊢
            have hheadGood : head64 = decodeBytesAux ox 32 ++ decodeBytesAux oy 32 := by
              simp [head64, rx, ry, hgood]
            refine hk 1#64 (head64 ++ List.replicate 704 0) m5
              (by rw [List.length_append, hHeadLen, List.length_replicate, ho768]) (Or.inr rfl)
              ⟨fun _ => ⟨ho768, by rw [hSpecEq, hTake, hheadGood]⟩, fun _ => rfl⟩
              (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
              (fun _ _ _ _ _ => hDrop) hm5Out
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hgood)] at hSpecEq ⊢
            have hheadZero : head64 = List.replicate 64 0 := by
              dsimp only [head64, rx, ry]
              simp only [hgood, ↓reduceIte, bssl_decodeBytesAux_zero_32]
              exact bssl_replicate_add 32 32 0
            refine hk 0#64 (head64 ++ List.replicate 704 0) m5
              (by rw [List.length_append, hHeadLen, List.length_replicate, ho768]) (Or.inl rfl)
              ⟨fun h => absurd h (by decide), fun ⟨_, hs⟩ => by rw [hSpecEq] at hs; cases hs⟩
              (fun _ _ => ⟨hSpecEq, by rw [hTake, hheadZero]⟩)
              (fun _ hne => absurd ho768 hne) (fun _ _ _ _ _ => hDrop) hm5Out
        · have hOffCurve : p256OnCurveB x y = false := by
            cases hc : p256OnCurveB x y
            · rfl
            · simp only [hc, ↓reduceIte] at honCF; exact absurd rfl honCF
          have hnone : p256ScalarMulBytesChecked sBs ptBs = none := by
            unfold p256ScalarMulBytesChecked p256ScalarMulChecked
            simp [hs32, hp64, show littleEndian (ptBs.take 32) = x from rfl,
              show littleEndian (ptBs.drop 32) = y from rfl, hOffCurve]
          have hm1Out : (wsMem 24 pout ⋆ (Eq (sBs.At pscalar) ⋆ Eq (ptBs.At ppt) ⋆ R)) m1 := by
            have h2 := sep_mono_left (P' := Eq (ptBs.At ppt)) (fun _ => bssl_affMem_back_64 hp64)
              (split1_fwd (A := affMem ppt x y) hm1W)
            rw [← hsArr] at h2; rw [bssl_wsMem_24_split22]; framecalc using h2
          have hm1Eq := sep_mono_left (fun _ => bssl_wsMem_to_eq_At 24 pout (by decide)) hm1Out
          obtain ⟨b768, hb1⟩ := sep_ex_l.mp hm1Eq
          obtain ⟨hbLen, hb2⟩ := sep_pure_l.mp hb1
          have hb768 : b768.length = 768 := hbLen
          refine bssl_callMemzeroImm hZero hb768 (by decide) hb2 fun m2 hm2 => ?_
          t_wp_unfold
          refine hk 0#64 (List.replicate 768 0) m2 (by rw [List.length_replicate, ho768])
            (Or.inl rfl)
            ⟨fun h => absurd h (by decide), fun ⟨_, hs⟩ => by rw [hnone] at hs; cases hs⟩
            (fun _ _ => ⟨hnone, by rw [List.take_replicate]; rfl⟩)
            (fun _ hne => absurd ho768 hne)
            (fun _ _ _ _ _ => by rw [List.drop_replicate]) (sep_ac hm2)
      · have hNotRange : ¬ (x < p256 ∧ y < p256) := by
          intro ⟨hxLt, hyLt⟩
          have h1 : wx = true := hwx.mpr (by rw [hxVal]; exact hxLt)
          have h2 : wy = true := hwy.mpr (by rw [hyVal]; exact hyLt)
          simp [h1, h2] at hxyF
        have hOff : p256OnCurveB x y = false := by
          unfold p256OnCurveB; rw [decide_eq_false_iff_not]
          intro ⟨hx, hy, _⟩; exact hNotRange ⟨hx, hy⟩
        have hnone : p256ScalarMulBytesChecked sBs ptBs = none := by
          unfold p256ScalarMulBytesChecked p256ScalarMulChecked
          simp [hs32, hp64, show littleEndian (ptBs.take 32) = x from rfl,
            show littleEndian (ptBs.drop 32) = y from rfl, hOff]
        exact bssl_bytesChecked_zeroHead64 hZero ho768 hnone (fun h => hNotRange ⟨h.2.2.1, h.2.2.2⟩)
          hm hk
    · have hNotSP : ¬ (sBs.length = 32 ∧ ptBs.length = 64) := by
        intro ⟨hs32, hp64⟩
        have h1 : BitVec.ofNat 64 sBs.length = 32#64 :=
          (bssl_bv64_eq_iff hsLe (by decide)).mpr hs32
        have h2 : BitVec.ofNat 64 ptBs.length = 64#64 :=
          (bssl_bv64_eq_iff hptLe (by decide)).mpr hp64
        rw [h1, h2] at hspF; exact absurd hspF (by decide)
      have hnone : p256ScalarMulBytesChecked sBs ptBs = none := by
        unfold p256ScalarMulBytesChecked
        have hf : (sBs.length == 32 && ptBs.length == 64) = false := by
          rw [Bool.and_eq_false_iff]; by_cases h1 : sBs.length = 32
          · right; simp [show ptBs.length ≠ 64 from fun h2 => hNotSP ⟨h1, h2⟩]
          · left; simp [h1]
        simp [hf]
      exact bssl_bytesChecked_zeroHead64 hZero ho768 hnone (fun h => hNotSP ⟨h.1, h.2.1⟩) hm hk
  · have hoNe768 : out0.length ≠ 768 :=
      fun h => hoNe (by simpa using (bssl_bv64_eq_iff hoLe (by decide)).mpr h)
    exact hk 0#64 out0 m rfl (Or.inl rfl)
      ⟨fun h => absurd h (by decide), fun ⟨h, _⟩ => absurd h hoNe768⟩
      (fun _ h => absurd h hoNe768) (fun _ _ => rfl) (fun h => absurd h hoNe768) (sep_ac hm)

/-! ## 5. SEC1 Uncompressed ECDH (`p256_ecdh_sec1_ws` & `p256_ecdh_sec1`) -/

private theorem bssl_ecdhWs_zero32 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hZero : ∀ args m Q X, p256MemzeroSpec args m Q X →
      Γ "p256_memzero" [i64, i64] [] args m Q X)
    {pout pscalar ppeer ws : BitVec 64} {out0 sBs peerBs wsCur : List UInt8}
    {R : Mem 64 → Prop} (ho : out0.length = 32) (hws : wsCur.length = 896)
    (hnone : p256EcdhSec1Spec sBs peerBs = none)
    (hm : (Eq (out0.At pout) ⋆ Eq (sBs.At pscalar) ⋆ Eq (peerBs.At ppeer) ⋆
      Eq (wsCur.At ws) ⋆ R) m)
    (hk : ∀ (rc : BitVec 64) (outBs ws1 : List UInt8) (m' : Mem 64),
      outBs.length = 32 → ws1.length = 896 → (rc = 0#64 ∨ rc = 1#64) →
      (rc = 1#64 ↔ p256EcdhSec1Spec sBs peerBs = some outBs) →
      (rc = 0#64 → p256EcdhSec1Spec sBs peerBs = none ∧ outBs = List.replicate 32 0) →
      (Eq (outBs.At pout) ⋆ Eq (sBs.At pscalar) ⋆ Eq (peerBs.At ppeer) ⋆
        Eq (ws1.At ws) ⋆ R) m' → Q (rc, ()) m') :
    wp Γ Q X (.call (as := [i64, i64]) (bs := []) "p256_memzero" (.var pout, .imm 32#64, ())
      fun _ => .ret (.imm 0#64, ())) m := by
  refine bssl_callMemzeroImm hZero ho (by decide) hm fun m' hm' => ?_
  t_wp_unfold
  exact hk 0#64 (List.replicate 32 0) wsCur m' (by simp) hws (Or.inl rfl)
    ⟨fun h => absurd h (by decide), fun hs => by rw [hnone] at hs; cases hs⟩
    (fun _ => ⟨hnone, rfl⟩) (sep_ac hm')

/-- Functional WP correctness for SEC1 uncompressed ECDH worker `p256_ecdh_sec1_ws`. -/
public theorem p256EcdhSec1Ws_correct (Γ : Env)
    (hSel : ∀ args m Q X, p256SelectznzSpec args m Q X →
      Γ "p256_selectznz" [i64, i64, i64, i64] [] args m Q X)
    (hOnC : ∀ args m Q X, p256PointOnCurveSpec args m Q X →
      Γ "p256_point_on_curve" [i64, i64] [i64] args m Q X)
    (hSV : ∀ args m Q X, p256ScalarValidSpec args m Q X →
      Γ "p256_scalar_valid" [i64] [i64] args m Q X)
    (hSwap : ∀ args m Q X, p256Be32SwapSpec args m Q X →
      Γ "p256_be32_swap" [i64, i64] [] args m Q X)
    (hZero : ∀ args m Q X, p256MemzeroSpec args m Q X →
      Γ "p256_memzero" [i64, i64] [] args m Q X)
    (hSM : ∀ args m Q X, p256ScalarmultCheckedSpec args m Q X →
      Γ "p256_scalarmult_checked" [i64, i64, i64, i64] [i64] args m Q X) :
    ∀ args m Q X, p256EcdhSec1WsSpec args m Q X →
      Func.spec Γ p256EcdhSec1WsBody args m Q X := by
  rintro ⟨pout, pscalar, ppeer, ws, ⟨⟩⟩ m Q X
    ⟨out0, sBs, peerBs, ws0, R, ho32, hs32, hp65, hws896, hm, hk⟩
  dsimp only [Func.spec, Func.wp, p256EcdhSec1WsBody]
  t_wp_unfold
  have hloadTag : loadVal m i8 ppeer = some (BitVec.ofNat 8 (peerBs[0]'(by omega)).toNat) := by
    have h := loadu8_At (i := 0) (base := ppeer) (bs := peerBs) (by omega) (by omega)
      (split1_fwd (A := Eq (peerBs.At ppeer)) hm)
    simpa using h
  refine ⟨BitVec.ofNat 8 (peerBs[0]'(by omega)).toNat, hloadTag, ?_⟩
  refine ⟨fun htagT => ?_, fun htagF => ?_⟩
  · have htag04 : peerBs[0]'(by omega) = 0x04 := (bssl_u8_bv8_eq_4_iff _).mp htagT
    have htagOpt : peerBs[0]? = some 0x04 := by
      rw [List.getElem?_eq_getElem (by omega), htag04]
    have hPeerSplit := bssl_eq_At_65_split (p := ppeer) hp65
    let pxBE := (peerBs.drop 1).take 32
    let pyBE := peerBs.drop 33
    have hpxLen : pxBE.length = 32 := by simp [pxBE, hp65]
    have hpyLen : pyBE.length = 32 := by simp [pyBE, hp65]
    have hmWs28 : (wsMem 22 ws ⋆ feAny (ws + 704#64) ⋆ feAny (ws + 736#64) ⋆
        feAny (ws + 768#64) ⋆ feAny (ws + 800#64) ⋆ feAny (ws + 832#64) ⋆
        feAny (ws + 864#64) ⋆
        (Eq (out0.At pout) ⋆ Eq (sBs.At pscalar) ⋆ Eq (peerBs.At ppeer) ⋆ R)) m := by
      have h1 := sep_mono_left (P' := wsMem 28 ws)
        (fun _ => eq_At_to_wsMem 28 ws ws0 (by omega) (by decide))
        (split1_fwd (A := Eq (ws0.At ws)) hm)
      rw [bssl_wsMem_28_eq] at h1; exact sep_ac h1
    rw [hPeerSplit] at hmWs28
    refine bssl_callBe32SwapFromFeAny hSwap hpxLen hmWs28 fun m1 hm1 => ?_
    refine bssl_callBe32SwapFromFeAny hSwap hpyLen hm1 fun m2 hm2 => ?_
    have hm2Peer : (Eq (pxBE.reverse.At (ws + 704#64)) ⋆ Eq (pyBE.reverse.At (ws + 736#64)) ⋆
        Eq (peerBs.At ppeer) ⋆ wsMem 22 ws ⋆ feAny (ws + 768#64) ⋆ feAny (ws + 800#64) ⋆
        feAny (ws + 832#64) ⋆ feAny (ws + 864#64) ⋆ Eq (out0.At pout) ⋆
        Eq (sBs.At pscalar) ⋆ R) m2 := by
      have hBack : ((Eq ([peerBs[0]'(by omega)].At ppeer) ⋆
          Eq (pxBE.At (ppeer + 1#64)) ⋆ Eq (pyBE.At (ppeer + 33#64))) ⋆
          (Eq (pxBE.reverse.At (ws + 704#64)) ⋆ Eq (pyBE.reverse.At (ws + 736#64)) ⋆
            wsMem 22 ws ⋆ feAny (ws + 768#64) ⋆ feAny (ws + 800#64) ⋆ feAny (ws + 832#64) ⋆
            feAny (ws + 864#64) ⋆ Eq (out0.At pout) ⋆ Eq (sBs.At pscalar) ⋆ R)) m2 := sep_ac hm2
      rw [← hPeerSplit] at hBack; exact sep_ac hBack
    have hAtX := eq_At_to_array64_n (p := ws + 704#64) 4 (by decide)
      (by simp [hpxLen] : pxBE.reverse.length = 32)
    have hAtY := eq_At_to_array64_n (p := ws + 736#64) 4 (by decide)
      (by simp [hpyLen] : pyBE.reverse.length = 32)
    obtain ⟨x0, x1, x2, x3, hxEq⟩ := list4_bv_eq (decodeLimbs64_length 4 pxBE.reverse)
    obtain ⟨y0, y1, y2, y3, hyEq⟩ := list4_bv_eq (decodeLimbs64_length 4 pyBE.reverse)
    have hxVal : limbsVal [x0, x1, x2, x3] = bigEndian32 pxBE := by
      rw [← hxEq]; exact limbsVal_decodeLimbs64_32 (by simp [hpxLen])
    have hyVal : limbsVal [y0, y1, y2, y3] = bigEndian32 pyBE := by
      rw [← hyEq]; exact limbsVal_decodeLimbs64_32 (by simp [hpyLen])
    rw [hAtX, hAtY, hxEq, hyEq] at hm2Peer
    refine load4K_spec x0 x1 x2 x3
      (split1_fwd (A := array64 (ws + 704#64) [x0, x1, x2, x3]) hm2Peer) ?_
    refine bssl_ltP256EccK_spec x0 x1 x2 x3 _ fun wx hwx => ?_
    refine load4K_spec y0 y1 y2 y3
      (split1_fwd (A := array64 (ws + 736#64) [y0, y1, y2, y3]) hm2Peer) ?_
    refine bssl_ltP256EccK_spec y0 y1 y2 y3 _ fun wy hwy => ?_
    t_wp_unfold
    let x := bigEndian32 pxBE
    let y := bigEndian32 pyBE
    have h736 : (ws + 704#64) + 32#64 = ws + 736#64 := by rw [BitVec.add_assoc]; rfl
    have h832 : (ws + 800#64) + 32#64 = ws + 832#64 := by rw [BitVec.add_assoc]; rfl
    refine ⟨fun hxyT => ?_, fun hxyF => ?_⟩
    · have hxyAnd : wx = true ∧ wy = true := Bool.and_eq_true _ _ |>.mp hxyT
      have hxLt : x < p256 := by dsimp only [x]; rw [← hxVal]; exact hwx.mp hxyAnd.1
      have hyLt : y < p256 := by dsimp only [y]; rw [← hyVal]; exact hwy.mp hxyAnd.2
      have hmAff : (affMem (ws + 704#64) x y ⋆ wsMem 22 ws ⋆
          feAny (ws + 768#64) ⋆ feAny (ws + 800#64) ⋆ feAny (ws + 832#64) ⋆
          feAny (ws + 864#64) ⋆ Eq (out0.At pout) ⋆ Eq (sBs.At pscalar) ⋆
          Eq (peerBs.At ppeer) ⋆ R) m2 := by
        rw [affMem_eq, h736]
        have h1 := bssl_feMem_intro (p := ws + 704#64) rfl hxVal hxLt
          (split1_fwd (A := array64 (ws + 704#64) [x0, x1, x2, x3]) hm2Peer)
        exact sep_ac (bssl_feMem_intro (p := ws + 736#64) rfl hyVal hyLt
          (split1_fwd (A := array64 (ws + 736#64) [y0, y1, y2, y3]) h1))
      have hmOnC : (affMem (ws + 704#64) x y ⋆ wsMem 6 ws ⋆
          (wsMem 16 (ws + 192#64) ⋆ feAny (ws + 768#64) ⋆ feAny (ws + 800#64) ⋆
            feAny (ws + 832#64) ⋆ feAny (ws + 864#64) ⋆ Eq (out0.At pout) ⋆
            Eq (sBs.At pscalar) ⋆ Eq (peerBs.At ppeer) ⋆ R)) m2 := by
        rw [bssl_wsMem_22_split6 ws] at hmAff; exact sep_ac hmAff
      refine bssl_wp_ret1_call (P := fun r m3 =>
          r = (if p256OnCurveB x y = true then 1#64 else 0#64) ∧
          (affMem (ws + 704#64) x y ⋆ wsMem 6 ws ⋆
            (wsMem 16 (ws + 192#64) ⋆ feAny (ws + 768#64) ⋆ feAny (ws + 800#64) ⋆
              feAny (ws + 832#64) ⋆ feAny (ws + 864#64) ⋆ Eq (out0.At pout) ⋆
              Eq (sBs.At pscalar) ⋆ Eq (peerBs.At ppeer) ⋆ R)) m3)
        (hOnC _ m2 _ _ ⟨x, y, _, hmOnC, fun m3 hm3 => ⟨rfl, hm3⟩⟩)
        fun onC m3 ⟨honC, hm3⟩ => ?_
      subst honC; t_wp_unfold
      have hm3Aff : (affMem (ws + 704#64) x y ⋆ wsMem 22 ws ⋆
          feAny (ws + 768#64) ⋆ feAny (ws + 800#64) ⋆ feAny (ws + 832#64) ⋆
          feAny (ws + 864#64) ⋆ Eq (out0.At pout) ⋆ Eq (sBs.At pscalar) ⋆
          Eq (peerBs.At ppeer) ⋆ R) m3 := by
        rw [bssl_wsMem_22_split6 ws]; exact sep_ac hm3
      refine ⟨fun honCT => ?_, fun honCF => ?_⟩
      · have hOnCurve : p256OnCurveB x y = true := by
          cases hc : p256OnCurveB x y
          · simp only [hc, Bool.false_eq_true, ↓reduceIte] at honCT
            exact absurd honCT (by decide)
          · rfl
        have hSec1Dec : sec1DecodeUncompressed peerBs = some (x, y) := by
          unfold sec1DecodeUncompressed
          simp only [hp65, htagOpt, beq_self_eq_true, Bool.and_self, ↓reduceIte]
          change (if p256OnCurveB x y = true then some (x, y) else none) = some (x, y)
          simp only [hOnCurve, ↓reduceIte]
        refine bssl_callBe32SwapFromFeAny hSwap hs32 hm3Aff fun m4 hm4 => ?_
        have hAtD := eq_At_to_array64_n (p := ws + 768#64) 4 (by decide)
          (by simp [hs32] : sBs.reverse.length = 32)
        have hdVal : limbsVal (decodeLimbs64 4 sBs.reverse) = bigEndian32 sBs :=
          limbsVal_decodeLimbs64_32 (by simp [hs32])
        rw [show (768 : BitVec 64) = 768#64 from rfl] at hm4
        rw [hAtD] at hm4
        refine bssl_callScalarValid hSV (decodeLimbs64_length 4 sBs.reverse) hm4 ?_
        rw [hdVal]
        let d := bigEndian32 sBs
        have hmSM : (affAny (ws + 800#64) ⋆ array64 (ws + 768#64) (decodeLimbs64 4 sBs.reverse) ⋆
            affMem (ws + 704#64) x y ⋆ wsMem 22 ws ⋆
            (feAny (ws + 864#64) ⋆ Eq (out0.At pout) ⋆ Eq (sBs.At pscalar) ⋆
              Eq (peerBs.At ppeer) ⋆ R)) m4 := by
          rw [affAny_eq, h832]; exact sep_ac hm4
        refine bssl_wp_ret1_call (P := fun r m5 =>
            let Qj := jacScalarMul (limbsVal (decodeLimbs64 4 sBs.reverse)) (JacPt.ofAff (.pt x y))
            let p := p256ScalarMul (limbsVal (decodeLimbs64 4 sBs.reverse)) x y
            r = (if Qj.Z ≠ 0 then 1#64 else 0#64) ∧
            (affMem (ws + 800#64) (if Qj.Z ≠ 0 then p.1 else 0) (if Qj.Z ≠ 0 then p.2 else 0) ⋆
              array64 (ws + 768#64) (decodeLimbs64 4 sBs.reverse) ⋆
              affMem (ws + 704#64) x y ⋆ wsMem 22 ws ⋆
              (feAny (ws + 864#64) ⋆ Eq (out0.At pout) ⋆ Eq (sBs.At pscalar) ⋆
                Eq (peerBs.At ppeer) ⋆ R)) m5)
          (hSM _ m4 _ _ ⟨decodeLimbs64 4 sBs.reverse, x, y, _, decodeLimbs64_length 4 _, hmSM,
            fun m5 hm5 => ⟨rfl, hm5⟩⟩) fun nonInf m5 ⟨hnonInf, hm5⟩ => ?_
        subst hnonInf; rw [hdVal] at hm5 ⊢
        t_wp_unfold
        let Qj := jacScalarMul d (JacPt.ofAff (.pt x y))
        let ox := (p256ScalarMul d x y).1
        let oy := (p256ScalarMul d x y).2
        let rx := if Qj.Z ≠ 0 then ox else 0
        let okBV : BitVec 64 :=
          (if p256ScalarValid d = true then 1#64 else 0#64) &&&
          (if Qj.Z ≠ 0 then 1#64 else 0#64)
        have hokEq : okBV = if p256ScalarValid d = true ∧ Qj.Z ≠ 0 then 1#64 else 0#64 := by
          dsimp only [okBV]
          by_cases hd : p256ScalarValid d = true <;> by_cases hz : Qj.Z ≠ 0 <;> simp [hd, hz]
        have hm5Swap : (Eq ((decodeBytesAux (if Qj.Z ≠ 0 then oy else 0) 32).At (ws + 832#64)) ⋆
            Eq ((decodeBytesAux rx 32).At (ws + 800#64)) ⋆
            feAny (ws + 864#64) ⋆ array64 (ws + 768#64) (decodeLimbs64 4 sBs.reverse) ⋆
            affMem (ws + 704#64) x y ⋆ wsMem 22 ws ⋆ Eq (out0.At pout) ⋆
            Eq (sBs.At pscalar) ⋆ Eq (peerBs.At ppeer) ⋆ R) m5 := by
          rw [affMem_eq, h832] at hm5
          have h1 := sep_mono_left (P' := Eq ((decodeBytesAux rx 32).At (ws + 800#64)))
            (fun _ => bssl_feMem_to_eq_At) (split1_fwd (A := feMem (ws + 800#64) rx) hm5)
          have h2 := sep_mono_left
            (P' := Eq ((decodeBytesAux (if Qj.Z ≠ 0 then oy else 0) 32).At (ws + 832#64)))
            (fun _ => bssl_feMem_to_eq_At)
            (split1_fwd (A := feMem (ws + 832#64) (if Qj.Z ≠ 0 then oy else 0)) h1)
          framecalc using h2
        refine bssl_callBe32SwapDisj hSwap
          (oldDst := decodeBytesAux (if Qj.Z ≠ 0 then oy else 0) 32)
          (srcBs := decodeBytesAux rx 32) (decodeBytesAux_length _ 32)
          (decodeBytesAux_length _ 32) hm5Swap fun m6 hm6 => ?_
        refine bssl_storeZero4K_bytes hm6 fun m7 hm7 => ?_
        have hXbeLen : (decodeBytesAux rx 32).reverse.length = 32 := by
          simp [decodeBytesAux_length]
        refine bssl_callSelectBytesDisj hSel ho32 (aBs := List.replicate 32 0)
          List.length_replicate hXbeLen hm7 fun m8 hm8 => ?_
        t_wp_unfold
        have hm8Ws28 : (wsMem 28 ws ⋆ (Eq ((if okBV = 0#64 then List.replicate 32 0
            else (decodeBytesAux rx 32).reverse).At pout) ⋆ Eq (sBs.At pscalar) ⋆
            Eq (peerBs.At ppeer) ⋆ R)) m8 := by
          rw [bssl_wsMem_28_eq]
          have h1 := sep_mono_left (P' := feAny (ws + 864#64))
            (fun _ => eq_At_to_feAny (by simp))
            (split1_fwd (A := Eq ((List.replicate 32 0).At (ws + 864#64))) hm8)
          have h2 := sep_mono_left (P' := feAny (ws + 832#64))
            (fun _ => eq_At_to_feAny hXbeLen)
            (split1_fwd (A := Eq ((decodeBytesAux rx 32).reverse.At (ws + 832#64))) h1)
          have h3 := sep_mono_left (P' := feAny (ws + 800#64))
            (fun _ => eq_At_to_feAny (decodeBytesAux_length rx 32))
            (split1_fwd (A := Eq ((decodeBytesAux rx 32).At (ws + 800#64))) h2)
          have h4 := feAny_intro (decodeLimbs64_length 4 sBs.reverse)
            (split1_fwd (A := array64 (ws + 768#64) (decodeLimbs64 4 sBs.reverse)) h3)
          rw [affMem_eq, h736] at h4
          framecalc using h4
        have hm8WsEq := sep_mono_left (fun _ => bssl_wsMem_to_eq_At 28 ws (by decide)) hm8Ws28
        obtain ⟨ws1, hWs1⟩ := sep_ex_l.mp hm8WsEq
        obtain ⟨hws1Len, hWs2⟩ := sep_pure_l.mp hWs1
        have hSpecEq : p256EcdhSec1Spec sBs peerBs =
            if p256ScalarValid d = true ∧ Qj.Z ≠ 0 then some (encodeBE32 ox) else none := by
          unfold p256EcdhSec1Spec
          simp only [hs32, beq_self_eq_true, ↓reduceIte, hSec1Dec]
          change (match p256ScalarMulChecked d x y with
            | some (a, _) => some (encodeBE32 a) | none => none) = _
          by_cases hgood : p256ScalarValid d = true ∧ Qj.Z ≠ 0
          · have hsm : p256ScalarMulChecked d x y = some (ox, oy) :=
              (p256ScalarMulChecked_eq_some_iff d x y ox oy).mpr ⟨hgood.1, hOnCurve, hgood.2, rfl⟩
            simp [hgood, hsm]
          · have hsm : p256ScalarMulChecked d x y = none := by
              cases h : p256ScalarMulChecked d x y with
              | none => rfl
              | some p =>
                have ⟨hd, _, hz, _⟩ := (p256ScalarMulChecked_eq_some_iff d x y p.1 p.2).mp h
                exact absurd ⟨hd, hz⟩ hgood
            simp [hgood, hsm]
        change Q (okBV, ()) m8
        rw [hokEq] at hWs2 ⊢
        by_cases hgood : p256ScalarValid d = true ∧ Qj.Z ≠ 0
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hgood)] at hSpecEq hWs2 ⊢
          have hrx : (decodeBytesAux rx 32).reverse = encodeBE32 ox := by
            simp [rx, hgood, encodeBE32]
          rw [show (if (1#64 : BitVec 64) = 0#64 then List.replicate 32 0 else
            (decodeBytesAux rx 32).reverse) = encodeBE32 ox by simp [hrx]] at hWs2
          exact hk 1#64 (encodeBE32 ox) ws1 m8 (encodeBE32_length ox) hws1Len (Or.inr rfl)
            ⟨fun _ => hSpecEq, fun _ => rfl⟩ (fun h => absurd h (by decide)) (sep_ac hWs2)
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hgood)] at hSpecEq hWs2 ⊢
          exact hk 0#64 (List.replicate 32 0) ws1 m8 (by simp) hws1Len (Or.inl rfl)
            ⟨fun h => absurd h (by decide), fun hs => by rw [hSpecEq] at hs; cases hs⟩
            (fun _ => ⟨hSpecEq, rfl⟩) (sep_ac hWs2)
      · have hOffCurve : p256OnCurveB x y = false := by
          cases hc : p256OnCurveB x y
          · rfl
          · simp only [hc, ↓reduceIte] at honCF; exact absurd rfl honCF
        have hnone : p256EcdhSec1Spec sBs peerBs = none := by
          have hDec : sec1DecodeUncompressed peerBs = none := by
            unfold sec1DecodeUncompressed
            simp only [hp65, htagOpt, beq_self_eq_true, Bool.and_self, ↓reduceIte]
            change (if p256OnCurveB x y = true then some (x, y) else none) = none
            simp only [hOffCurve, Bool.false_eq_true, ↓reduceIte]
          unfold p256EcdhSec1Spec
          simp only [hs32, beq_self_eq_true, ↓reduceIte, hDec]
        have hm3Ws : (wsMem 28 ws ⋆ (Eq (out0.At pout) ⋆ Eq (sBs.At pscalar) ⋆
            Eq (peerBs.At ppeer) ⋆ R)) m3 := by
          rw [bssl_wsMem_28_eq]; rw [affMem_eq, h736] at hm3Aff; framecalc using hm3Aff
        have hm3Eq := sep_mono_left (fun _ => bssl_wsMem_to_eq_At 28 ws (by decide)) hm3Ws
        obtain ⟨wsCur, h1⟩ := sep_ex_l.mp hm3Eq
        obtain ⟨hwsLen, h2⟩ := sep_pure_l.mp h1
        exact bssl_ecdhWs_zero32 hZero ho32 hwsLen hnone (sep_ac h2) hk
    · have hNotRange : ¬ (x < p256 ∧ y < p256) := by
        intro ⟨hxLt, hyLt⟩
        have h1 : wx = true := hwx.mpr (by rw [hxVal]; exact hxLt)
        have h2 : wy = true := hwy.mpr (by rw [hyVal]; exact hyLt)
        simp [h1, h2] at hxyF
      have hOff : p256OnCurveB x y = false := by
        unfold p256OnCurveB; rw [decide_eq_false_iff_not]
        intro ⟨hx, hy, _⟩; exact hNotRange ⟨hx, hy⟩
      have hnone : p256EcdhSec1Spec sBs peerBs = none := by
        have hDec : sec1DecodeUncompressed peerBs = none := by
          unfold sec1DecodeUncompressed
          simp only [hp65, htagOpt, beq_self_eq_true, Bool.and_self, ↓reduceIte]
          change (if p256OnCurveB x y = true then some (x, y) else none) = none
          simp only [hOff, Bool.false_eq_true, ↓reduceIte]
        unfold p256EcdhSec1Spec
        simp only [hs32, beq_self_eq_true, ↓reduceIte, hDec]
      have hm2Ws : (wsMem 28 ws ⋆ (Eq (out0.At pout) ⋆ Eq (sBs.At pscalar) ⋆
          Eq (peerBs.At ppeer) ⋆ R)) m2 := by
        rw [bssl_wsMem_28_eq]
        have h1 := feAny_intro (p := ws + 704#64) rfl
          (split1_fwd (A := array64 (ws + 704#64) [x0, x1, x2, x3]) hm2Peer)
        have h2 := feAny_intro (p := ws + 736#64) rfl
          (split1_fwd (A := array64 (ws + 736#64) [y0, y1, y2, y3]) h1)
        exact sep_ac h2
      have hm2Eq := sep_mono_left (fun _ => bssl_wsMem_to_eq_At 28 ws (by decide)) hm2Ws
      obtain ⟨wsCur, h1⟩ := sep_ex_l.mp hm2Eq
      obtain ⟨hwsLen, h2⟩ := sep_pure_l.mp h1
      exact bssl_ecdhWs_zero32 hZero ho32 hwsLen hnone (sep_ac h2) hk
  · have htagNe : peerBs[0]'(by omega) ≠ 0x04 :=
      fun h => htagF ((bssl_u8_bv8_eq_4_iff _).mpr h)
    have hnone : p256EcdhSec1Spec sBs peerBs = none := by
      unfold p256EcdhSec1Spec sec1DecodeUncompressed
      rw [List.getElem?_eq_getElem (by omega)]; simp [htagNe]
    exact bssl_ecdhWs_zero32 hZero ho32 hws896 hnone hm hk

/-- Functional WP correctness for exported 6-arg `p256_ecdh_sec1` (`Expr.stackalloc 896 16`). -/
public theorem p256EcdhSec1_correct (Γ : Env)
    (hZero : ∀ args m Q X, p256MemzeroSpec args m Q X →
      Γ "p256_memzero" [i64, i64] [] args m Q X)
    (hWs : ∀ args m Q X, p256EcdhSec1WsSpec args m Q X →
      Γ "p256_ecdh_sec1_ws" [i64, i64, i64, i64] [i64] args m Q X) :
    ∀ args m Q X, p256EcdhSec1Spec_wp args m Q X →
      Func.spec Γ p256EcdhSec1Body args m Q X := by
  rintro ⟨pscalar, slen, ppeer, plen, pout, olen, ⟨⟩⟩ m Q X
    ⟨sBs, peerBs, out0, R, hsLe, hpLe, hoLe, hm, rfl, rfl, rfl, hk⟩
  dsimp only [Func.spec, Func.wp, p256EcdhSec1Body]
  t_wp_unfold
  refine ⟨fun hoEq => ?_, fun hoNe => ?_⟩
  · have ho32 : out0.length = 32 := (bssl_bv64_eq_iff hoLe (by decide)).mp (by simpa using hoEq)
    refine ⟨fun hspT => ?_, fun hspF => ?_⟩
    · have hspAnd : BitVec.ofNat 64 sBs.length = 32#64 ∧ BitVec.ofNat 64 peerBs.length = 65#64 := by
        simpa [Bool.and_eq_true] using hspT
      have hs32 : sBs.length = 32 := (bssl_bv64_eq_iff hsLe (by decide)).mp hspAnd.1
      have hp65 : peerBs.length = 65 := (bssl_bv64_eq_iff hpLe (by decide)).mp hspAnd.2
      dsimp only [ecdhStackAlloc896K]
      refine ⟨⟨by decide, by decide, by decide⟩,
        fun pws ws0 _ hws896 m_all hm_all done hdone => ?_⟩
      have hmAll := bssl_sep_bytes_lift hm hm_all
      refine bssl_wp_ret1_call (P := fun rc m1 =>
          ∃ (outBs ws1 : List UInt8), outBs.length = 32 ∧ ws1.length = 896 ∧
            (rc = 0#64 ∨ rc = 1#64) ∧
            (rc = 1#64 ↔ p256EcdhSec1Spec sBs peerBs = some outBs) ∧
            (rc = 0#64 → p256EcdhSec1Spec sBs peerBs = none ∧ outBs = List.replicate 32 0) ∧
            (Eq (outBs.At pout) ⋆ Eq (sBs.At pscalar) ⋆ Eq (peerBs.At ppeer) ⋆
              Eq (ws1.At pws) ⋆ R) m1)
        ?_ fun rc m1 ⟨outBs, ws1, ho1, hws1, h01, h1, h0, hm1⟩ => ?_
      · exact hWs (pout, pscalar, ppeer, pws, ()) m_all _ _
          ⟨out0, sBs, peerBs, ws0, R, ho32, hs32, hp65, hws896, sep_ac hmAll,
            fun rc outBs ws1 m1 ho1 hws1 h01 h1 h0 hm1 =>
              ⟨outBs, ws1, ho1, hws1, h01, h1, h0, hm1⟩⟩
      refine bssl_callMemzeroImm hZero hws1 (by decide) hm1 fun m2 hm2 => ?_
      t_wp_unfold
      obtain ⟨m', hsep, hm'⟩ := bssl_bytes_reclaim_region (n := 896)
        (List.length_replicate : (List.replicate 896 (0 : UInt8)).length = 896) hm2
      refine hdone (rc, ()) m2 ⟨m', hsep, ?_⟩
      t_wp_unfold
      exact hk rc outBs m' (ho1.trans ho32.symm) h01
        ⟨fun h => ⟨ho32, h1.mp h⟩, fun ⟨_, hs⟩ => h1.mpr hs⟩
        (fun h _ => h0 h) (fun _ hne => absurd ho32 hne) (sep_ac hm')
    · have hNotSP : ¬ (sBs.length = 32 ∧ peerBs.length = 65) := by
        intro ⟨hs32, hp65⟩
        have h1 : BitVec.ofNat 64 sBs.length = 32#64 := (bssl_bv64_eq_iff hsLe (by decide)).mpr hs32
        have h2 : BitVec.ofNat 64 peerBs.length = 65#64 :=
          (bssl_bv64_eq_iff hpLe (by decide)).mpr hp65
        rw [h1, h2] at hspF; exact absurd hspF (by decide)
      have hnone : p256EcdhSec1Spec sBs peerBs = none := by
        unfold p256EcdhSec1Spec sec1DecodeUncompressed
        by_cases h1 : sBs.length = 32
        · have h2 : peerBs.length ≠ 65 := fun h => hNotSP ⟨h1, h⟩; simp [h1, h2]
        · simp [h1]
      refine bssl_callMemzeroImm hZero ho32 (by decide) hm fun m' hm' => ?_
      t_wp_unfold
      exact hk 0#64 (List.replicate 32 0) m' (by simp [ho32]) (Or.inl rfl)
        ⟨fun h => absurd h (by decide), fun ⟨_, hs⟩ => by rw [hnone] at hs; cases hs⟩
        (fun _ _ => ⟨hnone, rfl⟩) (fun _ hne => absurd ho32 hne) (sep_ac hm')
  · have hoNe32 : out0.length ≠ 32 :=
      fun h => hoNe (by simpa using (bssl_bv64_eq_iff hoLe (by decide)).mpr h)
    exact hk 0#64 out0 m rfl (Or.inl rfl)
      ⟨fun h => absurd h (by decide), fun ⟨h, _⟩ => absurd h hoNe32⟩
      (fun _ h => absurd h hoNe32) (fun _ _ => rfl) (sep_ac hm)

/-! ## 6. SEC1 Uncompressed Keygen (`p256_keygen_sec1_ws` & `p256_keygen_sec1`) -/

/-- Functional WP correctness for SEC1 uncompressed keygen worker `p256_keygen_sec1_ws`. -/
public theorem p256KeygenSec1Ws_correct (Γ : Env)
    (hSel : ∀ args m Q X, p256SelectznzSpec args m Q X →
      Γ "p256_selectznz" [i64, i64, i64, i64] [] args m Q X)
    (hSV : ∀ args m Q X, p256ScalarValidSpec args m Q X →
      Γ "p256_scalar_valid" [i64] [i64] args m Q X)
    (hSwap : ∀ args m Q X, p256Be32SwapSpec args m Q X →
      Γ "p256_be32_swap" [i64, i64] [] args m Q X)
    (hSM : ∀ args m Q X, p256ScalarmultCheckedSpec args m Q X →
      Γ "p256_scalarmult_checked" [i64, i64, i64, i64] [i64] args m Q X) :
    ∀ args m Q X, p256KeygenSec1WsSpec args m Q X →
      Func.spec Γ p256KeygenSec1WsBody args m Q X := by
  rintro ⟨pout, pscalar, ws, ⟨⟩⟩ m Q X ⟨out0, sBs, ws0, R, ho65, hs32, hws896, hm, hk⟩
  dsimp only [Func.spec, Func.wp, p256KeygenSec1WsBody]
  t_wp_unfold
  have h736 : (ws + 704#64) + 32#64 = ws + 736#64 := by rw [BitVec.add_assoc]; rfl
  have h832 : (ws + 800#64) + 32#64 = ws + 832#64 := by rw [BitVec.add_assoc]; rfl
  have hmWs28 : (wsMem 22 ws ⋆ feAny (ws + 704#64) ⋆ feAny (ws + 736#64) ⋆
      feAny (ws + 768#64) ⋆ feAny (ws + 800#64) ⋆ feAny (ws + 832#64) ⋆
      feAny (ws + 864#64) ⋆ (Eq (out0.At pout) ⋆ Eq (sBs.At pscalar) ⋆ R)) m := by
    have h1 := sep_mono_left (P' := wsMem 28 ws)
      (fun _ => eq_At_to_wsMem 28 ws ws0 (by omega) (by decide))
      (split1_fwd (A := Eq (ws0.At ws)) hm)
    rw [bssl_wsMem_28_eq] at h1; exact sep_ac h1
  refine bssl_storeConst4K_step (v := Gx) gx_limbs_val gx_lt (by framecalc using hmWs28)
    fun _ hm => ?_
  refine bssl_storeConst4K_step (v := Gy) gy_limbs_val gy_lt (by framecalc) fun m1 hm1 => ?_
  have hm1' : (feMem (ws + 704#64) Gx ⋆ feMem (ws + 736#64) Gy ⋆ wsMem 22 ws ⋆
      feAny (ws + 768#64) ⋆ feAny (ws + 800#64) ⋆ feAny (ws + 832#64) ⋆
      feAny (ws + 864#64) ⋆ Eq (out0.At pout) ⋆ Eq (sBs.At pscalar) ⋆ R) m1 := by
    framecalc using hm1
  refine bssl_callBe32SwapFromFeAny hSwap hs32 hm1' fun m2 hm2 => ?_
  have hAtD := eq_At_to_array64_n (p := ws + 768#64) 4 (by decide)
    (by simp [hs32] : sBs.reverse.length = 32)
  have hdVal : limbsVal (decodeLimbs64 4 sBs.reverse) = bigEndian32 sBs :=
    limbsVal_decodeLimbs64_32 (by simp [hs32])
  rw [show (768 : BitVec 64) = 768#64 from rfl] at hm2
  rw [hAtD] at hm2
  refine bssl_callScalarValid hSV (decodeLimbs64_length 4 sBs.reverse) hm2 ?_
  rw [hdVal]
  let d := bigEndian32 sBs
  have hmSM : (affAny (ws + 800#64) ⋆ array64 (ws + 768#64) (decodeLimbs64 4 sBs.reverse) ⋆
      affMem (ws + 704#64) Gx Gy ⋆ wsMem 22 ws ⋆
      (feAny (ws + 864#64) ⋆ Eq (out0.At pout) ⋆ Eq (sBs.At pscalar) ⋆ R)) m2 := by
    rw [affAny_eq, affMem_eq, h736, h832]; exact sep_ac hm2
  refine bssl_wp_ret1_call (P := fun r m3 =>
      let Qj := jacScalarMul (limbsVal (decodeLimbs64 4 sBs.reverse)) (JacPt.ofAff (.pt Gx Gy))
      let p := p256ScalarMul (limbsVal (decodeLimbs64 4 sBs.reverse)) Gx Gy
      r = (if Qj.Z ≠ 0 then 1#64 else 0#64) ∧
      (affMem (ws + 800#64) (if Qj.Z ≠ 0 then p.1 else 0) (if Qj.Z ≠ 0 then p.2 else 0) ⋆
        array64 (ws + 768#64) (decodeLimbs64 4 sBs.reverse) ⋆
        affMem (ws + 704#64) Gx Gy ⋆ wsMem 22 ws ⋆
        (feAny (ws + 864#64) ⋆ Eq (out0.At pout) ⋆ Eq (sBs.At pscalar) ⋆ R)) m3)
    (hSM _ m2 _ _ ⟨decodeLimbs64 4 sBs.reverse, Gx, Gy, _, decodeLimbs64_length 4 _, hmSM,
      fun m3 hm3 => ⟨rfl, hm3⟩⟩) fun nonInf m3 ⟨hnonInf, hm3⟩ => ?_
  subst hnonInf; rw [hdVal] at hm3 ⊢
  t_wp_unfold
  let Qj := jacScalarMul d (JacPt.ofAff (.pt Gx Gy))
  let ox := (p256ScalarMul d Gx Gy).1
  let oy := (p256ScalarMul d Gx Gy).2
  let rx := if Qj.Z ≠ 0 then ox else 0
  let ry := if Qj.Z ≠ 0 then oy else 0
  let okBV : BitVec 64 :=
    (if p256ScalarValid d = true then 1#64 else 0#64) &&&
    (if Qj.Z ≠ 0 then 1#64 else 0#64)
  have hokEq : okBV = if p256ScalarValid d = true ∧ Qj.Z ≠ 0 then 1#64 else 0#64 := by
    dsimp only [okBV]
    by_cases hd : p256ScalarValid d = true <;> by_cases hz : Qj.Z ≠ 0 <;> simp [hd, hz]
  have hm3Split : (feAny ws ⋆ feAny (ws + 32#64) ⋆ wsMem 20 (ws + 64#64) ⋆
      Eq ((decodeBytesAux rx 32).At (ws + 800#64)) ⋆
      Eq ((decodeBytesAux ry 32).At (ws + 832#64)) ⋆
      feAny (ws + 864#64) ⋆ array64 (ws + 768#64) (decodeLimbs64 4 sBs.reverse) ⋆
      affMem (ws + 704#64) Gx Gy ⋆ Eq (out0.At pout) ⋆ Eq (sBs.At pscalar) ⋆ R) m3 := by
    rw [bssl_wsMem_22_split2 ws, affMem_eq (ws + 800#64), h832] at hm3
    have h1 := sep_mono_left (P' := Eq ((decodeBytesAux rx 32).At (ws + 800#64)))
      (fun _ => bssl_feMem_to_eq_At) (split1_fwd (A := feMem (ws + 800#64) rx) hm3)
    have h2 := sep_mono_left (P' := Eq ((decodeBytesAux ry 32).At (ws + 832#64)))
      (fun _ => bssl_feMem_to_eq_At) (split1_fwd (A := feMem (ws + 832#64) ry) h1)
    framecalc using h2
  refine bssl_callBe32SwapFromFeAny hSwap (decodeBytesAux_length rx 32) hm3Split fun m4 hm4 => ?_
  t_wp_unfold
  refine bssl_callBe32SwapFromFeAny hSwap (decodeBytesAux_length ry 32) hm4 fun m5 hm5 => ?_
  refine bssl_storeZero4K_bytes hm5 fun m6 hm6 => ?_
  t_wp_unfold
  have hOutSplit := bssl_eq_At_65_split (p := pout) ho65
  rw [hOutSplit] at hm6
  let tagBV : BitVec 8 := if okBV = 1#64 then 4#8 else 0#8
  obtain ⟨hokTag, hm7⟩ := bssl_store_u8_head tagBV
    (split1_fwd (A := Eq ([out0[0]'(by omega)].At pout)) hm6)
  refine ⟨hokTag, ?_⟩
  have hoxLen : ((out0.drop 1).take 32).length = 32 := by simp [ho65]
  have hoyLen : (out0.drop 33).length = 32 := by simp [ho65]
  have hrxRev : (decodeBytesAux rx 32).reverse.length = 32 := by simp [decodeBytesAux_length]
  have hryRev : (decodeBytesAux ry 32).reverse.length = 32 := by simp [decodeBytesAux_length]
  refine bssl_callSelectBytesDisj hSel hoxLen (aBs := List.replicate 32 0)
    List.length_replicate hrxRev hm7 fun m8 hm8 => ?_
  refine bssl_callSelectBytesDisj hSel hoyLen (aBs := List.replicate 32 0)
    List.length_replicate hryRev hm8 fun m9 hm9 => ?_
  t_wp_unfold
  let outX := if okBV = 0#64 then List.replicate 32 0 else (decodeBytesAux rx 32).reverse
  let outY := if okBV = 0#64 then List.replicate 32 0 else (decodeBytesAux ry 32).reverse
  have houtXLen : outX.length = 32 := by dsimp only [outX]; split <;> simp [hrxRev]
  have houtYLen : outY.length = 32 := by dsimp only [outY]; split <;> simp [hryRev]
  have hm9Out : (wsMem 28 ws ⋆
      (Eq ((UInt8.ofNat tagBV.toNat :: outX ++ outY).At pout) ⋆ Eq (sBs.At pscalar) ⋆ R)) m9 := by
    have hJoin := bssl_eq_At_65_join (p := pout) (UInt8.ofNat tagBV.toNat) houtXLen houtYLen
    have h1 := split3_fwd (A := Eq ([UInt8.ofNat tagBV.toNat].At pout))
      (B := Eq (outX.At (pout + 1#64))) (C := Eq (outY.At (pout + 33#64))) hm9
    rw [hJoin] at h1
    rw [bssl_wsMem_28_eq, bssl_wsMem_22_split2 ws]
    have ha := sep_mono_left (P' := feAny (ws + 864#64))
      (fun _ => eq_At_to_feAny (by simp))
      (split1_fwd (A := Eq ((List.replicate 32 0).At (ws + 864#64))) h1)
    have hb := sep_mono_left (P' := feAny (ws + 832#64))
      (fun _ => eq_At_to_feAny (decodeBytesAux_length ry 32))
      (split1_fwd (A := Eq ((decodeBytesAux ry 32).At (ws + 832#64))) ha)
    have hc := sep_mono_left (P' := feAny (ws + 800#64))
      (fun _ => eq_At_to_feAny (decodeBytesAux_length rx 32))
      (split1_fwd (A := Eq ((decodeBytesAux rx 32).At (ws + 800#64))) hb)
    have hd := feAny_intro (decodeLimbs64_length 4 sBs.reverse)
      (split1_fwd (A := array64 (ws + 768#64) (decodeLimbs64 4 sBs.reverse)) hc)
    have he := sep_mono_left (P' := feAny ws)
      (fun _ => eq_At_to_feAny hrxRev)
      (split1_fwd (A := Eq ((decodeBytesAux rx 32).reverse.At ws)) hd)
    have hf := sep_mono_left (P' := feAny (ws + 32#64))
      (fun _ => eq_At_to_feAny hryRev)
      (split1_fwd (A := Eq ((decodeBytesAux ry 32).reverse.At (ws + 32#64))) he)
    rw [affMem_eq, h736] at hf
    framecalc using hf
  have hm9WsEq := sep_mono_left (fun _ => bssl_wsMem_to_eq_At 28 ws (by decide)) hm9Out
  obtain ⟨ws1, hWs1⟩ := sep_ex_l.mp hm9WsEq
  obtain ⟨hws1Len, hWs2⟩ := sep_pure_l.mp hWs1
  have hSpecEq : p256KeygenSec1Spec sBs =
      if p256ScalarValid d = true ∧ Qj.Z ≠ 0 then some (sec1EncodeUncompressed ox oy)
      else none := by
    unfold p256KeygenSec1Spec
    simp only [hs32, beq_self_eq_true, ↓reduceIte]
    change (match p256ScalarMulChecked d Gx Gy with
      | some (a, b) => some (sec1EncodeUncompressed a b) | none => none) = _
    by_cases hgood : p256ScalarValid d = true ∧ Qj.Z ≠ 0
    · have hsm : p256ScalarMulChecked d Gx Gy = some (ox, oy) :=
        (p256ScalarMulChecked_eq_some_iff d Gx Gy ox oy).mpr ⟨hgood.1, p256OnCurveB_G, hgood.2, rfl⟩
      simp [hgood, hsm]
    · have hsm : p256ScalarMulChecked d Gx Gy = none := by
        cases h : p256ScalarMulChecked d Gx Gy with
        | none => rfl
        | some p =>
          have ⟨hd, _, hz, _⟩ := (p256ScalarMulChecked_eq_some_iff d Gx Gy p.1 p.2).mp h
          exact absurd ⟨hd, hz⟩ hgood
      simp [hgood, hsm]
  change Q (okBV, ()) m9
  rw [hokEq]
  by_cases hgood : p256ScalarValid d = true ∧ Qj.Z ≠ 0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hgood)] at hSpecEq ⊢
    have hOutEq : UInt8.ofNat tagBV.toNat :: outX ++ outY = sec1EncodeUncompressed ox oy := by
      have ht : UInt8.ofNat tagBV.toNat = (0x04 : UInt8) := by
        dsimp only [tagBV]; rw [hokEq]; simp [hgood]
      have hx : outX = encodeBE32 ox := by
        dsimp only [outX, rx]; rw [hokEq]; simp [hgood, encodeBE32]
      have hy : outY = encodeBE32 oy := by
        dsimp only [outY, ry]; rw [hokEq]; simp [hgood, encodeBE32]
      rw [ht, hx, hy]; rfl
    rw [hOutEq] at hWs2
    exact hk 1#64 (sec1EncodeUncompressed ox oy) ws1 m9 (sec1EncodeUncompressed_length ox oy)
      hws1Len (Or.inr rfl) ⟨fun _ => hSpecEq, fun _ => rfl⟩ (fun h => absurd h (by decide))
      (sep_ac hWs2)
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hgood)] at hSpecEq ⊢
    have hOutEq : UInt8.ofNat tagBV.toNat :: outX ++ outY = List.replicate 65 0 := by
      have ht : UInt8.ofNat tagBV.toNat = (0x00 : UInt8) := by
        dsimp only [tagBV]; rw [hokEq]; simp [hgood]
      have hx : outX = List.replicate 32 0 := by dsimp only [outX]; rw [hokEq]; simp [hgood]
      have hy : outY = List.replicate 32 0 := by dsimp only [outY]; rw [hokEq]; simp [hgood]
      rw [ht, hx, hy, List.cons_append, bssl_replicate_add]; rfl
    rw [hOutEq] at hWs2
    exact hk 0#64 (List.replicate 65 0) ws1 m9 (by simp) hws1Len (Or.inl rfl)
      ⟨fun h => absurd h (by decide), fun hs => by rw [hSpecEq] at hs; cases hs⟩
      (fun _ => ⟨hSpecEq, rfl⟩) (sep_ac hWs2)

/-- Functional WP correctness for exported 4-arg `p256_keygen_sec1` (`Expr.stackalloc 896 16`). -/
public theorem p256KeygenSec1_correct (Γ : Env)
    (hZero : ∀ args m Q X, p256MemzeroSpec args m Q X →
      Γ "p256_memzero" [i64, i64] [] args m Q X)
    (hWs : ∀ args m Q X, p256KeygenSec1WsSpec args m Q X →
      Γ "p256_keygen_sec1_ws" [i64, i64, i64] [i64] args m Q X) :
    ∀ args m Q X, p256KeygenSec1Spec_wp args m Q X →
      Func.spec Γ p256KeygenSec1Body args m Q X := by
  rintro ⟨pscalar, slen, pout, olen, ⟨⟩⟩ m Q X ⟨sBs, out0, R, hsLe, hoLe, hm, rfl, rfl, hk⟩
  dsimp only [Func.spec, Func.wp, p256KeygenSec1Body]
  t_wp_unfold
  refine ⟨fun hoEq => ?_, fun hoNe => ?_⟩
  · have ho65 : out0.length = 65 := (bssl_bv64_eq_iff hoLe (by decide)).mp (by simpa using hoEq)
    refine ⟨fun hsEq => ?_, fun hsNe => ?_⟩
    · have hs32 : sBs.length = 32 := (bssl_bv64_eq_iff hsLe (by decide)).mp (by simpa using hsEq)
      dsimp only [keygenStackAlloc896K]
      refine ⟨⟨by decide, by decide, by decide⟩,
        fun pws ws0 _ hws896 m_all hm_all done hdone => ?_⟩
      have hmAll := bssl_sep_bytes_lift hm hm_all
      refine bssl_wp_ret1_call (P := fun rc m1 =>
          ∃ (outBs ws1 : List UInt8), outBs.length = 65 ∧ ws1.length = 896 ∧
            (rc = 0#64 ∨ rc = 1#64) ∧
            (rc = 1#64 ↔ p256KeygenSec1Spec sBs = some outBs) ∧
            (rc = 0#64 → p256KeygenSec1Spec sBs = none ∧ outBs = List.replicate 65 0) ∧
            (Eq (outBs.At pout) ⋆ Eq (sBs.At pscalar) ⋆ Eq (ws1.At pws) ⋆ R) m1)
        ?_ fun rc m1 ⟨outBs, ws1, ho1, hws1, h01, h1, h0, hm1⟩ => ?_
      · exact hWs (pout, pscalar, pws, ()) m_all _ _
          ⟨out0, sBs, ws0, R, ho65, hs32, hws896, sep_ac hmAll,
            fun rc outBs ws1 m1 ho1 hws1 h01 h1 h0 hm1 =>
              ⟨outBs, ws1, ho1, hws1, h01, h1, h0, hm1⟩⟩
      refine bssl_callMemzeroImm hZero hws1 (by decide) hm1 fun m2 hm2 => ?_
      t_wp_unfold
      obtain ⟨m', hsep, hm'⟩ := bssl_bytes_reclaim_region (n := 896)
        (List.length_replicate : (List.replicate 896 (0 : UInt8)).length = 896) hm2
      refine hdone (rc, ()) m2 ⟨m', hsep, ?_⟩
      t_wp_unfold
      exact hk rc outBs m' (ho1.trans ho65.symm) h01
        ⟨fun h => ⟨ho65, h1.mp h⟩, fun ⟨_, hs⟩ => h1.mpr hs⟩
        (fun h _ => h0 h) (fun _ hne => absurd ho65 hne) (sep_ac hm')
    · have hsNe32 : sBs.length ≠ 32 :=
        fun h => hsNe (by simpa using (bssl_bv64_eq_iff hsLe (by decide)).mpr h)
      have hnone : p256KeygenSec1Spec sBs = none := by unfold p256KeygenSec1Spec; simp [hsNe32]
      refine bssl_callMemzeroImm hZero ho65 (by decide) hm fun m' hm' => ?_
      t_wp_unfold
      exact hk 0#64 (List.replicate 65 0) m' (by simp [ho65]) (Or.inl rfl)
        ⟨fun h => absurd h (by decide), fun ⟨_, hs⟩ => by rw [hnone] at hs; cases hs⟩
        (fun _ _ => ⟨hnone, rfl⟩) (fun _ hne => absurd ho65 hne) (sep_ac hm')
  · have hoNe65 : out0.length ≠ 65 :=
      fun h => hoNe (by simpa using (bssl_bv64_eq_iff hoLe (by decide)).mpr h)
    exact hk 0#64 out0 m rfl (Or.inl rfl)
      ⟨fun h => absurd h (by decide), fun ⟨h, _⟩ => absurd h hoNe65⟩
      (fun _ h => absurd h hoNe65) (fun _ _ => rfl) (sep_ac hm)

/-! ## 7. Closed 23-Function `ModuleOk p256BsslEnv p256BsslMod` -/

/-- Closed functional module soundness across all 23 functions of `p256BsslMod` (`<= std3`). -/
public theorem p256BsslMod_ok : ModuleOk p256BsslEnv p256BsslMod := by
  refine Module.moduleOk_of_checkAcyclic p256BsslMod_checkAcyclic ?_ ?_
  · intro fn hmem
    simp only [p256BsslMod, p256BsslFns, p256EccMod,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    · exact p256PointOnCurveFn_wf
    · exact p256ScalarValidFn_wf
    · exact p256Be32SwapFn_wf
    · exact p256MemzeroFn_wf
    · exact p256ScalarmultCheckedFn_wf
    · exact p256ScalarmultBytesCheckedFn_wf
    · exact p256EcdhSec1WsFn_wf
    · exact p256EcdhSec1Fn_wf
    · exact p256KeygenSec1WsFn_wf
    · exact p256KeygenSec1Fn_wf
  · intro fn hmem
    simp only [p256BsslMod, p256BsslFns, p256EccMod,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p256_mul_correct p256BsslEnv
    · exact p256_sqr_correct p256BsslEnv
    · exact p256_add_ecc_correct p256BsslEnv
    · exact p256_sub_correct p256BsslEnv
    · exact p256_opp_correct p256BsslEnv
    · exact p256_selectznz_correct p256BsslEnv
    · exact p256FeSqrN_correct p256BsslEnv (fun _ _ _ _ h => h)
    · exact p256FeInv_correct p256BsslEnv (fun _ _ _ _ h => h)
        (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    · exact p256PointNeg_correct p256BsslEnv (fun _ _ _ _ h => h)
    · exact p256PointDouble_correct p256BsslEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
        (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    · exact p256PointAdd_correct p256BsslEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
        (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    · exact p256Scalarmult_correct p256BsslEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
        (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    · exact p256ScalarmultBytes_correct p256BsslEnv (fun _ _ _ _ h => h)
    · exact p256PointOnCurve_correct p256BsslEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
        (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    · exact p256ScalarValid_correct p256BsslEnv
    · exact p256Be32Swap_correct p256BsslEnv
    · exact p256Memzero_correct p256BsslEnv
    · exact p256ScalarmultChecked_correct p256BsslEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
        (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    · exact p256ScalarmultBytesChecked_correct p256BsslEnv (fun _ _ _ _ h => h)
        (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    · exact p256EcdhSec1Ws_correct p256BsslEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
        (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    · exact p256EcdhSec1_correct p256BsslEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    · exact p256KeygenSec1Ws_correct p256BsslEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
        (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    · exact p256KeygenSec1_correct p256BsslEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)

end LeanQbe.T.Examples.FiatCrypto.P256Ecc
