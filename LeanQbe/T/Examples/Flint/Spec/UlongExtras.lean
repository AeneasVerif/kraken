/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.Arith
public import LeanQbe.T.Examples.Flint.Ref.UlongExtras

/-!
# FrameCalc WP Specifications for FLINT `ulong_extras` (`Flint/Spec/UlongExtras.lean`)

Clean, arch-free, exit-insensitive (`XPost`-parametric) separation-logic contracts for all `14`
functions in `Flint.Src.UlongExtras`, plus `ulongExtrasSpecs : List SpecEntry`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Flint.Spec

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Flint.Ref

@[expose] public section

/-- Valid normalized modulus invariant: `0 < n`, `norm = nmodNorm n < 64`, `d = n * 2^norm` lies in
`[2^63, 2^64)`, and `ninv = mollerInv d`. -/
def NmodParamsOk (n ninv norm : BitVec 64) : Prop :=
  0 < n.toNat ∧
  norm.toNat = nmodNorm n.toNat ∧
  norm.toNat < 64 ∧
  2 ^ 63 ≤ n.toNat * 2 ^ norm.toNat ∧
  n.toNat * 2 ^ norm.toNat < 2 ^ 64 ∧
  ninv.toNat = mollerInv (n.toNat * 2 ^ norm.toNat)

/-- `n_preinvert_limb_guess(d) -> v`: total termination with no UB for `d ≥ 2^63`. -/
def nPreinvertLimbGuessSpec : Spec [i64] [i64] := fun (d, ()) m Q _ =>
  2 ^ 63 ≤ d.toNat ∧ ∀ v : BitVec 64, Q (v, ()) m

/-- `n_preinvert_limb_prenorm(d) -> mollerInv d` for normalized `d ≥ 2^63`. -/
def nPreinvertLimbPrenormSpec : Spec [i64] [i64] := fun (d, ()) m Q _ =>
  2 ^ 63 ≤ d.toNat ∧ Q (BitVec.ofNat 64 (mollerInv d.toNat), ()) m

/-- `flint_udiv_qrnnd_preinv(nh, nl, d, di) -> (q, r)` (Möller–Granlund Alg. 4):
exact `(nh * 2^64 + nl) / d` and `(nh * 2^64 + nl) % d` for `d ≥ 2^63`, `di = mollerInv d`,
`nh < d`. -/
def udivQrnndPreinvSpec : Spec [i64, i64, i64, i64] [i64, i64] := fun (nh, nl, d, di, ()) m Q _ =>
  2 ^ 63 ≤ d.toNat ∧
  di.toNat = mollerInv d.toNat ∧
  nh.toNat < d.toNat ∧
  let u := nh.toNat * 2 ^ 64 + nl.toNat
  Q (BitVec.ofNat 64 (u / d.toNat), BitVec.ofNat 64 (u % d.toNat), ()) m

/-- `n_mod2_preinv_norm(a, n, ninv, norm) -> a % n`. -/
def nMod2PreinvNormSpec : Spec [i64, i64, i64, i64] [i64] := fun (a, n, ninv, norm, ()) m Q _ =>
  NmodParamsOk n ninv norm ∧ Q (BitVec.ofNat 64 (a.toNat % n.toNat), ()) m

/-- `n_ll_mod_preinv_norm(a_hi, a_lo, n, ninv, norm) -> (a_hi * 2^64 + a_lo) % n` for `a_hi < n`. -/
def nLlModPreinvNormSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (aHi, aLo, n, ninv, norm, ()) m Q _ =>
    NmodParamsOk n ninv norm ∧
    aHi.toNat < n.toNat ∧
    Q (BitVec.ofNat 64 ((aHi.toNat * 2 ^ 64 + aLo.toNat) % n.toNat), ()) m

/-- `n_ll_mod_preinv(a_hi, a_lo, n, ninv) -> (a_hi * 2^64 + a_lo) % n` for arbitrary
`a_hi, a_lo`. -/
def nLlModPreinvSpec : Spec [i64, i64, i64, i64] [i64] := fun (aHi, aLo, n, ninv, ()) m Q _ =>
  0 < n.toNat ∧
  ninv.toNat = mollerInv (n.toNat * 2 ^ nmodNorm n.toNat) ∧
  Q (BitVec.ofNat 64 ((aHi.toNat * 2 ^ 64 + aLo.toNat) % n.toNat), ()) m

/-- `n_mulmod2_preinv_norm(a, b, n, ninv, norm) -> (a * b) % n` for `a < n, b < n`. -/
def nMulmod2PreinvNormSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (a, b, n, ninv, norm, ()) m Q _ =>
    NmodParamsOk n ninv norm ∧
    a.toNat < n.toNat ∧ b.toNat < n.toNat ∧
    Q (BitVec.ofNat 64 ((a.toNat * b.toNat) % n.toNat), ()) m

/-- `n_mulmod2_preinv(a, b, n, ninv) -> (a * b) % n` for `a < n, b < n`. -/
def nMulmod2PreinvSpec : Spec [i64, i64, i64, i64] [i64] := fun (a, b, n, ninv, ()) m Q _ =>
  0 < n.toNat ∧
  ninv.toNat = mollerInv (n.toNat * 2 ^ nmodNorm n.toNat) ∧
  a.toNat < n.toNat ∧ b.toNat < n.toNat ∧
  Q (BitVec.ofNat 64 ((a.toNat * b.toNat) % n.toNat), ()) m

/-- `n_mulmod_precomp_shoup_preinv(w, n, ninv, norm) -> shoupPrecomp w n` for `w < n`. -/
def nMulmodPrecompShoupPreinvSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (w, n, ninv, norm, ()) m Q _ =>
    NmodParamsOk n ninv norm ∧
    w.toNat < n.toNat ∧
    Q (BitVec.ofNat 64 (shoupPrecomp w.toNat n.toNat), ()) m

/-- `n_mulmod_precomp_shoup(w, n) -> shoupPrecomp w n` for `w < n, 0 < n`. -/
def nMulmodPrecompShoupSpec : Spec [i64, i64] [i64] := fun (w, n, ()) m Q _ =>
  0 < n.toNat ∧ w.toNat < n.toNat ∧ Q (BitVec.ofNat 64 (shoupPrecomp w.toNat n.toNat), ()) m

/-- `n_mulmod_shoup(w, t, w_precomp, n) -> (w * t) % n` for `0 < n ≤ 2^63`, `w < n`,
`w_precomp = shoupPrecomp w n`, and arbitrary `t < 2^64`. -/
def nMulmodShoupSpec : Spec [i64, i64, i64, i64] [i64] := fun (w, t, wPre, n, ()) m Q _ =>
  0 < n.toNat ∧ n.toNat ≤ 2 ^ 63 ∧
  w.toNat < n.toNat ∧
  wPre.toNat = shoupPrecomp w.toNat n.toNat ∧
  Q (BitVec.ofNat 64 ((w.toNat * t.toNat) % n.toNat), ()) m

/-- `n_powmod2_ui_preinv_norm(a, exp, n, ninv, norm) -> (a ^ exp) % n` for `a < n`. -/
def nPowmod2UiPreinvNormSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (a, e, n, ninv, norm, ()) m Q _ =>
    NmodParamsOk n ninv norm ∧
    a.toNat < n.toNat ∧
    Q (BitVec.ofNat 64 ((a.toNat ^ e.toNat) % n.toNat), ()) m

/-- `n_powmod2_ui_preinv(a, exp, n, ninv) -> (a ^ exp) % n` for `a < n`. -/
def nPowmod2UiPreinvSpec : Spec [i64, i64, i64, i64] [i64] := fun (a, e, n, ninv, ()) m Q _ =>
  0 < n.toNat ∧
  ninv.toNat = mollerInv (n.toNat * 2 ^ nmodNorm n.toNat) ∧
  a.toNat < n.toNat ∧
  Q (BitVec.ofNat 64 ((a.toNat ^ e.toNat) % n.toNat), ()) m

/-- `n_gcd(x, y) -> Nat.gcd x y`. -/
def nGcdSpec : Spec [i64, i64] [i64] := fun (x, y, ()) m Q _ =>
  Q (BitVec.ofNat 64 (Nat.gcd x.toNat y.toNat), ()) m

/-- `n_gcdinv(sPtr, x, y) -> g` writing `s` to `*sPtr` with `g = gcd(x, y)`, `s < y`, and
`(s * x) % y = g % y` (for `0 < y`, `x < y`). -/
def nGcdinvSpec : Spec [i64, i64, i64] [i64] := fun (sPtr, x, y, ()) m Q _ =>
  ∃ (oldS : BitVec 64) (R : Mem 64 → Prop),
    0 < y.toNat ∧ x.toNat < y.toNat ∧
    (cell (t := i64) sPtr oldS ⋆ R) m ∧
    ∀ (s : BitVec 64) (m' : Mem 64),
      s.toNat < y.toNat →
      (s.toNat * x.toNat) % y.toNat = Nat.gcd x.toNat y.toNat % y.toNat →
      (cell (t := i64) sPtr s ⋆ R) m' →
      Q (BitVec.ofNat 64 (Nat.gcd x.toNat y.toNat), ()) m'

/-- Canonical `SpecEntry` table aligned 1-to-1 with `Flint.Src.UlongExtras.ulongExtras_fns`. -/
def ulongExtrasSpecs : List SpecEntry :=
  [ ⟨"n_preinvert_limb_guess", [i64], [i64], nPreinvertLimbGuessSpec, false⟩
  , ⟨"n_preinvert_limb_prenorm", [i64], [i64], nPreinvertLimbPrenormSpec, false⟩
  , ⟨"flint_udiv_qrnnd_preinv", [i64, i64, i64, i64], [i64, i64], udivQrnndPreinvSpec, false⟩
  , ⟨"n_mod2_preinv_norm", [i64, i64, i64, i64], [i64], nMod2PreinvNormSpec, false⟩
  , ⟨"n_ll_mod_preinv_norm", [i64, i64, i64, i64, i64], [i64], nLlModPreinvNormSpec, false⟩
  , ⟨"n_ll_mod_preinv", [i64, i64, i64, i64], [i64], nLlModPreinvSpec, false⟩
  , ⟨"n_mulmod2_preinv_norm", [i64, i64, i64, i64, i64], [i64], nMulmod2PreinvNormSpec, false⟩
  , ⟨"n_mulmod2_preinv", [i64, i64, i64, i64], [i64], nMulmod2PreinvSpec, false⟩
  , ⟨"n_mulmod_precomp_shoup_preinv", [i64, i64, i64, i64], [i64],
      nMulmodPrecompShoupPreinvSpec, false⟩
  , ⟨"n_mulmod_precomp_shoup", [i64, i64], [i64], nMulmodPrecompShoupSpec, false⟩
  , ⟨"n_mulmod_shoup", [i64, i64, i64, i64], [i64], nMulmodShoupSpec, false⟩
  , ⟨"n_powmod2_ui_preinv_norm", [i64, i64, i64, i64, i64], [i64], nPowmod2UiPreinvNormSpec, false⟩
  , ⟨"n_powmod2_ui_preinv", [i64, i64, i64, i64], [i64], nPowmod2UiPreinvSpec, false⟩
  , ⟨"n_gcd", [i64, i64], [i64], nGcdSpec, false⟩
  , ⟨"n_gcdinv", [i64, i64, i64], [i64], nGcdinvSpec, false⟩
  ]

end

end LeanQbe.T.Examples.Flint.Spec
