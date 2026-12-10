/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.Bytes
public import LeanQbe.T.Examples.Flint.Spec.UlongExtras

/-!
# FrameCalc WP Specifications for FLINT `nmod` & `nmod_vec` (`Flint/Spec/Nmod.lean`)

Clean, arch-free separation-logic contracts for all `7` functions in `Flint.Src.Nmod` and all `8`
functions in `Flint.Src.NmodVec`, plus the unified `30`-entry `flintNmodSpecs` table and
`flintNmodEnv`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Flint.Spec

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Flint.Ref

@[expose] public section

/-! ## 1. `nmod_t` Memory Predicate & Helper Projections -/

/-- Valid 24-byte `nmod_t { n, ninv, norm }` struct at `p` for modulus `n`. -/
def NmodCtxAt (p : BitVec 64) (n : BitVec 64) (m : Mem 64) : Prop :=
  ∃ ninv norm : BitVec 64, NmodParamsOk n ninv norm ∧ array64 p [n, ninv, norm] m

/-- Map a list of `BitVec 64` words to their `Nat` values. -/
def wordsToNat (ws : List (BitVec 64)) : List Nat :=
  ws.map BitVec.toNat

/-- Map a list of `Nat` values to `BitVec 64` words. -/
def natToWords (ns : List Nat) : List (BitVec 64) :=
  ns.map (BitVec.ofNat 64)

/-! ## 2. `src/nmod/` Contracts (`7` Functions) -/

/-- `nmod_init(modPtr, n)`: initializes `NmodCtxAt modPtr n` from any 3-word `array64`. -/
def nmodInitSpec : Spec [i64, i64] [] := fun (modPtr, n, ()) m Q _ =>
  ∃ (old : List (BitVec 64)) (R : Mem 64 → Prop),
    0 < n.toNat ∧ old.length = 3 ∧
    (array64 modPtr old ⋆ R) m ∧
    ∀ m', (NmodCtxAt modPtr n ⋆ R) m' → Q () m'

/-- `nmod_add(a, b, modPtr) -> (a + b) % n`. -/
def nmodAddSpec : Spec [i64, i64, i64] [i64] := fun (a, b, modPtr, ()) m Q _ =>
  ∃ (n : BitVec 64) (R : Mem 64 → Prop),
    a.toNat < n.toNat ∧ b.toNat < n.toNat ∧
    (NmodCtxAt modPtr n ⋆ R) m ∧
    Q (BitVec.ofNat 64 (nmodAddRef a.toNat b.toNat n.toNat), ()) m

/-- `nmod_sub(a, b, modPtr) -> (a + n - b) % n`. -/
def nmodSubSpec : Spec [i64, i64, i64] [i64] := fun (a, b, modPtr, ()) m Q _ =>
  ∃ (n : BitVec 64) (R : Mem 64 → Prop),
    a.toNat < n.toNat ∧ b.toNat < n.toNat ∧
    (NmodCtxAt modPtr n ⋆ R) m ∧
    Q (BitVec.ofNat 64 (nmodSubRef a.toNat b.toNat n.toNat), ()) m

/-- `nmod_neg(a, modPtr) -> (-a) % n`. -/
def nmodNegSpec : Spec [i64, i64] [i64] := fun (a, modPtr, ()) m Q _ =>
  ∃ (n : BitVec 64) (R : Mem 64 → Prop),
    a.toNat < n.toNat ∧
    (NmodCtxAt modPtr n ⋆ R) m ∧
    Q (BitVec.ofNat 64 (nmodNegRef a.toNat n.toNat), ()) m

/-- `nmod_mul(a, b, modPtr) -> (a * b) % n`. -/
def nmodMulSpec : Spec [i64, i64, i64] [i64] := fun (a, b, modPtr, ()) m Q _ =>
  ∃ (n : BitVec 64) (R : Mem 64 → Prop),
    a.toNat < n.toNat ∧ b.toNat < n.toNat ∧
    (NmodCtxAt modPtr n ⋆ R) m ∧
    Q (BitVec.ofNat 64 (nmodMulRef a.toNat b.toNat n.toNat), ()) m

/-- `nmod_pow_ui(a, exp, modPtr) -> (a ^ exp) % n`. -/
def nmodPowUiSpec : Spec [i64, i64, i64] [i64] := fun (a, e, modPtr, ()) m Q _ =>
  ∃ (n : BitVec 64) (R : Mem 64 → Prop),
    a.toNat < n.toNat ∧
    (NmodCtxAt modPtr n ⋆ R) m ∧
    Q (BitVec.ofNat 64 (nmodPowRef a.toNat e.toNat n.toNat), ()) m

/-- `nmod_inv_checked(invOut, a, modPtr) -> ok` (`1` iff `gcd(a, n) = 1`, setting `*invOut`). -/
def nmodInvCheckedSpec : Spec [i64, i64, i64] [i64] := fun (invPtr, a, modPtr, ()) m Q _ =>
  ∃ (oldInv n : BitVec 64) (R : Mem 64 → Prop),
    a.toNat < n.toNat ∧
    (cell (t := i64) invPtr oldInv ⋆ NmodCtxAt modPtr n ⋆ R) m ∧
    ∀ (ok inv : BitVec 64) (m' : Mem 64),
      (ok = 0#64 ∨ ok = 1#64) →
      (ok = 1#64 ↔ Nat.gcd a.toNat n.toNat = 1) →
      (ok = 1#64 → inv.toNat < n.toNat ∧ (inv.toNat * a.toNat) % n.toNat = 1 % n.toNat) →
      (ok = 0#64 → inv = 0#64) →
      (cell (t := i64) invPtr inv ⋆ NmodCtxAt modPtr n ⋆ R) m' →
      Q (ok, ()) m'

/-! ## 3. `src/nmod_vec/` & Driver Contracts (`8` Functions) -/

/-- `_nmod_vec_add(res, vec1, vec2, len, mod)`: elementwise `(vec1[i] + vec2[i]) % n`. -/
def nmodVecAddSpec : Spec [i64, i64, i64, i64, i64] [] :=
  fun (resPtr, v1Ptr, v2Ptr, len, modPtr, ()) m Q _ =>
    ∃ (dst v1 v2 : List (BitVec 64)) (n : BitVec 64) (R : Mem 64 → Prop),
      len.toNat ≤ dst.length ∧ len.toNat ≤ v1.length ∧ len.toNat ≤ v2.length ∧
      (∀ x ∈ v1.take len.toNat, x.toNat < n.toNat) ∧
      (∀ y ∈ v2.take len.toNat, y.toNat < n.toNat) ∧
      (array64 resPtr dst ⋆ array64 v1Ptr v1 ⋆ array64 v2Ptr v2 ⋆ NmodCtxAt modPtr n ⋆ R) m ∧
      ∀ m',
        let out := natToWords (nmodVecAddRef n.toNat (wordsToNat (v1.take len.toNat))
          (wordsToNat (v2.take len.toNat))) ++ dst.drop len.toNat
        (array64 resPtr out ⋆ array64 v1Ptr v1 ⋆ array64 v2Ptr v2 ⋆ NmodCtxAt modPtr n ⋆ R) m' →
        Q () m'

/-- `_nmod_vec_sub(res, vec1, vec2, len, mod)`: elementwise `(vec1[i] + n - vec2[i]) % n`. -/
def nmodVecSubSpec : Spec [i64, i64, i64, i64, i64] [] :=
  fun (resPtr, v1Ptr, v2Ptr, len, modPtr, ()) m Q _ =>
    ∃ (dst v1 v2 : List (BitVec 64)) (n : BitVec 64) (R : Mem 64 → Prop),
      len.toNat ≤ dst.length ∧ len.toNat ≤ v1.length ∧ len.toNat ≤ v2.length ∧
      (∀ x ∈ v1.take len.toNat, x.toNat < n.toNat) ∧
      (∀ y ∈ v2.take len.toNat, y.toNat < n.toNat) ∧
      (array64 resPtr dst ⋆ array64 v1Ptr v1 ⋆ array64 v2Ptr v2 ⋆ NmodCtxAt modPtr n ⋆ R) m ∧
      ∀ m',
        let out := natToWords (nmodVecSubRef n.toNat (wordsToNat (v1.take len.toNat))
          (wordsToNat (v2.take len.toNat))) ++ dst.drop len.toNat
        (array64 resPtr out ⋆ array64 v1Ptr v1 ⋆ array64 v2Ptr v2 ⋆ NmodCtxAt modPtr n ⋆ R) m' →
        Q () m'

/-- `_nmod_vec_neg(res, vec, len, mod)`: elementwise `(-vec[i]) % n`. -/
def nmodVecNegSpec : Spec [i64, i64, i64, i64] [] :=
  fun (resPtr, vPtr, len, modPtr, ()) m Q _ =>
    ∃ (dst v : List (BitVec 64)) (n : BitVec 64) (R : Mem 64 → Prop),
      len.toNat ≤ dst.length ∧ len.toNat ≤ v.length ∧
      (∀ x ∈ v.take len.toNat, x.toNat < n.toNat) ∧
      (array64 resPtr dst ⋆ array64 vPtr v ⋆ NmodCtxAt modPtr n ⋆ R) m ∧
      ∀ m',
        let out := natToWords (nmodVecNegRef n.toNat (wordsToNat (v.take len.toNat))) ++
          dst.drop len.toNat
        (array64 resPtr out ⋆ array64 vPtr v ⋆ NmodCtxAt modPtr n ⋆ R) m' →
        Q () m'

/-- `_nmod_vec_scalar_mul_nmod(res, vec, len, c, mod)`: elementwise `(vec[i] * c) % n`. -/
def nmodVecScalarMulSpec : Spec [i64, i64, i64, i64, i64] [] :=
  fun (resPtr, vPtr, len, c, modPtr, ()) m Q _ =>
    ∃ (dst v : List (BitVec 64)) (n : BitVec 64) (R : Mem 64 → Prop),
      len.toNat ≤ dst.length ∧ len.toNat ≤ v.length ∧
      c.toNat < n.toNat ∧
      (∀ x ∈ v.take len.toNat, x.toNat < n.toNat) ∧
      (array64 resPtr dst ⋆ array64 vPtr v ⋆ NmodCtxAt modPtr n ⋆ R) m ∧
      ∀ m',
        let out := natToWords (nmodVecScalarMulRef n.toNat c.toNat
          (wordsToNat (v.take len.toNat))) ++ dst.drop len.toNat
        (array64 resPtr out ⋆ array64 vPtr v ⋆ NmodCtxAt modPtr n ⋆ R) m' →
        Q () m'

/-- `_nmod_vec_scalar_mul_nmod_shoup(res, vec, len, c, mod)`: Shoup scalar mul for `n ≤ 2^63`,
`c < n`, arbitrary `vec[i] < 2^64`. -/
def nmodVecScalarMulShoupSpec : Spec [i64, i64, i64, i64, i64] [] :=
  fun (resPtr, vPtr, len, c, modPtr, ()) m Q _ =>
    ∃ (dst v : List (BitVec 64)) (n : BitVec 64) (R : Mem 64 → Prop),
      len.toNat ≤ dst.length ∧ len.toNat ≤ v.length ∧
      n.toNat ≤ 2 ^ 63 ∧ c.toNat < n.toNat ∧
      (array64 resPtr dst ⋆ array64 vPtr v ⋆ NmodCtxAt modPtr n ⋆ R) m ∧
      ∀ m',
        let out := natToWords (nmodVecScalarMulRef n.toNat c.toNat
          (wordsToNat (v.take len.toNat))) ++ dst.drop len.toNat
        (array64 resPtr out ⋆ array64 vPtr v ⋆ NmodCtxAt modPtr n ⋆ R) m' →
        Q () m'

/-- `_nmod_vec_dot(vec1, vec2, len, mod) -> (∑ vec1[i] * vec2[i]) % n`. -/
def nmodVecDotSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (v1Ptr, v2Ptr, len, modPtr, ()) m Q _ =>
    ∃ (v1 v2 : List (BitVec 64)) (n : BitVec 64) (R : Mem 64 → Prop),
      len.toNat ≤ v1.length ∧ len.toNat ≤ v2.length ∧
      (array64 v1Ptr v1 ⋆ array64 v2Ptr v2 ⋆ NmodCtxAt modPtr n ⋆ R) m ∧
      Q (BitVec.ofNat 64 (nmodVecDotRef n.toNat (wordsToNat (v1.take len.toNat))
        (wordsToNat (v2.take len.toNat))), ()) m

/-- `flint_vec_lt(vec, len, n) -> 1` iff every `x ∈ vec.take len` satisfies `x < n`. -/
def flintVecLtSpec : Spec [i64, i64, i64] [i64] := fun (vPtr, len, n, ()) m Q _ =>
  ∃ (v : List (BitVec 64)) (R : Mem 64 → Prop),
    len.toNat ≤ v.length ∧
    (array64 vPtr v ⋆ R) m ∧
    ∀ rc : BitVec 64,
      (rc = 0#64 ∨ rc = 1#64) →
      (rc = 1#64 ↔ ∀ x ∈ v.take len.toNat, x.toNat < n.toNat) →
      Q (rc, ()) m

/-- `flint_nmod_exec(inPtr, inLen, auxPtr, auxLen, outPtr, outLen) -> {0, 1}`. -/
def flintNmodExecSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (inPtr, inLen, auxPtr, auxLen, outPtr, outLen, ()) m Q _ =>
    ∃ (inBs auxBs outBs : List UInt8) (R : Mem 64 → Prop),
      inBs.length = inLen.toNat ∧ auxBs.length = auxLen.toNat ∧ outBs.length = outLen.toNat ∧
      inBs.length < 2 ^ 64 ∧ auxBs.length < 2 ^ 64 ∧ outBs.length < 2 ^ 64 ∧
      (bytes inPtr inBs ⋆ bytes auxPtr auxBs ⋆ bytes outPtr outBs ⋆ R) m ∧
      ∀ (rc : BitVec 64) (outBs' : List UInt8) (m' : Mem 64),
        outBs'.length = outBs.length →
        (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 →
          ∃ (inWs auxWs outWs : List (BitVec 64)),
            bytesOf (t := i64) inWs = inBs ∧
            bytesOf (t := i64) auxWs = auxBs ∧
            bytesOf (t := i64) outWs = outBs' ∧
            NmodExecValid (wordsToNat inWs) (wordsToNat auxWs) (wordsToNat outWs)) →
        (bytes inPtr inBs ⋆ bytes auxPtr auxBs ⋆ bytes outPtr outBs' ⋆ R) m' →
        Q (rc, ()) m'

/-- Canonical `SpecEntry` table for `nmodCore_fns` (`7` rows). -/
def nmodCoreSpecs : List SpecEntry :=
  [ ⟨"nmod_init", [i64, i64], [], nmodInitSpec, false⟩
  , ⟨"nmod_add", [i64, i64, i64], [i64], nmodAddSpec, false⟩
  , ⟨"nmod_sub", [i64, i64, i64], [i64], nmodSubSpec, false⟩
  , ⟨"nmod_neg", [i64, i64], [i64], nmodNegSpec, false⟩
  , ⟨"nmod_mul", [i64, i64, i64], [i64], nmodMulSpec, false⟩
  , ⟨"nmod_pow_ui", [i64, i64, i64], [i64], nmodPowUiSpec, false⟩
  , ⟨"nmod_inv_checked", [i64, i64, i64], [i64], nmodInvCheckedSpec, false⟩
  ]

/-- Canonical `SpecEntry` table for `nmodVec_fns` (`8` rows). -/
def nmodVecSpecs : List SpecEntry :=
  [ ⟨"_nmod_vec_add", [i64, i64, i64, i64, i64], [], nmodVecAddSpec, false⟩
  , ⟨"_nmod_vec_sub", [i64, i64, i64, i64, i64], [], nmodVecSubSpec, false⟩
  , ⟨"_nmod_vec_neg", [i64, i64, i64, i64], [], nmodVecNegSpec, false⟩
  , ⟨"_nmod_vec_scalar_mul_nmod", [i64, i64, i64, i64, i64], [], nmodVecScalarMulSpec, false⟩
  , ⟨"_nmod_vec_scalar_mul_nmod_shoup", [i64, i64, i64, i64, i64], [],
      nmodVecScalarMulShoupSpec, false⟩
  , ⟨"_nmod_vec_dot", [i64, i64, i64, i64], [i64], nmodVecDotSpec, false⟩
  , ⟨"flint_vec_lt", [i64, i64, i64], [i64], flintVecLtSpec, false⟩
  , ⟨"flint_nmod_exec", [i64, i64, i64, i64, i64, i64], [i64], flintNmodExecSpec, false⟩
  ]

/-- Complete `30`-row specification table for `flintNmodModule`. -/
def flintNmodSpecs : List SpecEntry :=
  ulongExtrasSpecs ++ nmodCoreSpecs ++ nmodVecSpecs

/-- Closed specification environment for `flintNmodModule`. -/
abbrev flintNmodEnv : Env := Env.ofTable flintNmodSpecs

end

end LeanQbe.T.Examples.Flint.Spec
