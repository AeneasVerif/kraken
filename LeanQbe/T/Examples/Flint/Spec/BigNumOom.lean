/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Std.BigNum.Spec

/-!
# Unbudgeted OOM-Tolerant `BigNum` Contracts (`Flint/Spec/BigNumOom.lean`)

Provides unbudgeted (`st.Wf`-only) OOM-returning contracts for the `11` fallible functions in
`Std.BigNum` (`bi_from_mag1`, `bi_pack_limbs`, `bi_from_i64`, `bi_neg`, `bi_add_core`, `bi_add`,
`bi_sub`, `bi_mul`, `bi_divmod`, `bi_gcd`, `br_normalize`) and combines them via `Spec.or` with
`Std.BigNum.bigNumSpecs` into the `44`-row `bigNumOomSpecs` table aligned 1-to-1 with
`bigNumMod.fns`.

Because every row is `origSpec.or oomSpec` (or identical for read-only/limb primitives),
`Env.ofTable bigNumOomSpecs` strictly extends `bigNumSpecs`:
* Budgeted callers (`Arf`, `BigRat`, `CaCert`) continue using `sat_bigNumSpecs_of_oom`.
* Unbudgeted OOM-checking callers (`FmpzPoly`, `FmpqPoly`, `FmpqMat`, `FmpzMpoly`, `Qqbar`, `Ca`)
  use `has_*_oom` with zero pool-limb or scratch-capacity preconditions.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Flint.Spec

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Ref
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Src.BigInt
open LeanQbe.T.Std.BigNum.Src.BigRat

@[expose] public section

/-! ## 1. Unbudgeted OOM-Tolerant Contracts (`11` Functions) -/

/-- Unbudgeted `bi_from_mag1(pool, neg, mag) -> h`: returns `BI_OOM` or canonical handle. -/
def biFromMag1OomSpec : Spec [i64, i64, i64] [i64] :=
  fun (pool, neg, mag, ()) m Q _ =>
    ∃ (st : PoolState) (R : Mem 64 → Prop),
      st.Wf ∧
      (neg = 0#64 ∨ neg = 1#64) ∧
      (BiPool.LimbsAt pool st ⋆ R) m ∧
      let z : Int := if neg = 0#64 then (mag.toNat : Int) else -(mag.toNat : Int)
      ∀ res st' m',
        st'.Wf → st.Extends st' → st'.scratch = st.scratch →
        (res = 0#64 ∨ BigInt.Denotes st' res z) →
        (BiPool.LimbsAt pool st' ⋆ R) m' →
        Q (res, ()) m'

/-- Unbudgeted `bi_pack_limbs(pool, neg, src, n) -> h`: returns `BI_OOM` or canonical handle. -/
def biPackLimbsOomSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (pool, neg, src, n, ()) m Q _ =>
    ∃ (st : PoolState) (srcXs : List (BitVec 64)) (R : Mem 64 → Prop),
      let v := limbsVal (srcXs.take n.toNat)
      let z : Int := if neg = 0#64 then (v : Int) else -(v : Int)
      st.Wf ∧
      (neg = 0#64 ∨ neg = 1#64) ∧
      n.toNat ≤ srcXs.length ∧
      (BiPool.LimbsAt pool st ⋆ array64 src srcXs ⋆ R) m ∧
      ∀ res st' m',
        st'.Wf → st.Extends st' → st'.scratch = st.scratch →
        (res = 0#64 ∨ BigInt.Denotes st' res z) →
        (BiPool.LimbsAt pool st' ⋆ array64 src srcXs ⋆ R) m' →
        Q (res, ()) m'

/-- Unbudgeted `bi_from_i64(pool, x) -> h`: returns `BI_OOM` or handle denoting `x.toInt`. -/
def biFromI64OomSpec : Spec [i64, i64] [i64] :=
  fun (pool, x, ()) m Q _ =>
    ∃ (st : PoolState) (R : Mem 64 → Prop),
      st.Wf ∧
      (BiPool.At pool st ⋆ R) m ∧
      ∀ res st' m',
        st'.Wf → st.Extends st' →
        (res = 0#64 ∨ BigInt.Denotes st' res x.toInt) →
        (BiPool.At pool st' ⋆ R) m' →
        Q (res, ()) m'

/-- Unbudgeted `bi_neg(pool, a) -> h`: returns `BI_OOM` or handle denoting `-za`. -/
def biNegOomSpec : Spec [i64, i64] [i64] :=
  fun (pool, a, ()) m Q _ =>
    ∃ (st : PoolState) (za : Int) (R : Mem 64 → Prop),
      st.Wf ∧
      BigInt.Denotes st a za ∧
      (BiPool.At pool st ⋆ R) m ∧
      ∀ res st' m',
        st'.Wf → st.Extends st' →
        (res = 0#64 ∨ BigInt.Denotes st' res (-za)) →
        (BiPool.At pool st' ⋆ R) m' →
        Q (res, ()) m'

/-- Unbudgeted `bi_add_core(pool, a, b, flip_b) -> h`: returns `BI_OOM` or handle `za ± zb`. -/
def biAddCoreOomSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (pool, a, b, flipB, ()) m Q _ =>
    ∃ (st : PoolState) (za zb : Int) (R : Mem 64 → Prop),
      let resZ := if flipB = 0#64 then za + zb else za - zb
      st.Wf ∧
      (flipB = 0#64 ∨ flipB = 1#64) ∧
      BigInt.Denotes st a za ∧
      BigInt.Denotes st b zb ∧
      (BiPool.At pool st ⋆ R) m ∧
      ∀ res st' m',
        st'.Wf → st.Extends st' →
        (res = 0#64 ∨ BigInt.Denotes st' res resZ) →
        (BiPool.At pool st' ⋆ R) m' →
        Q (res, ()) m'

/-- Unbudgeted `bi_add(pool, a, b) -> h`: returns `BI_OOM` or handle denoting `za + zb`. -/
def biAddOomSpec : Spec [i64, i64, i64] [i64] :=
  fun (pool, a, b, ()) m Q _ =>
    ∃ (st : PoolState) (za zb : Int) (R : Mem 64 → Prop),
      st.Wf ∧
      BigInt.Denotes st a za ∧
      BigInt.Denotes st b zb ∧
      (BiPool.At pool st ⋆ R) m ∧
      ∀ res st' m',
        st'.Wf → st.Extends st' →
        (res = 0#64 ∨ BigInt.Denotes st' res (za + zb)) →
        (BiPool.At pool st' ⋆ R) m' →
        Q (res, ()) m'

/-- Unbudgeted `bi_sub(pool, a, b) -> h`: returns `BI_OOM` or handle denoting `za - zb`. -/
def biSubOomSpec : Spec [i64, i64, i64] [i64] :=
  fun (pool, a, b, ()) m Q _ =>
    ∃ (st : PoolState) (za zb : Int) (R : Mem 64 → Prop),
      st.Wf ∧
      BigInt.Denotes st a za ∧
      BigInt.Denotes st b zb ∧
      (BiPool.At pool st ⋆ R) m ∧
      ∀ res st' m',
        st'.Wf → st.Extends st' →
        (res = 0#64 ∨ BigInt.Denotes st' res (za - zb)) →
        (BiPool.At pool st' ⋆ R) m' →
        Q (res, ()) m'

/-- Unbudgeted `bi_mul(pool, a, b) -> h`: returns `BI_OOM` or handle denoting `za * zb`. -/
def biMulOomSpec : Spec [i64, i64, i64] [i64] :=
  fun (pool, a, b, ()) m Q _ =>
    ∃ (st : PoolState) (za zb : Int) (R : Mem 64 → Prop),
      st.Wf ∧
      BigInt.Denotes st a za ∧
      BigInt.Denotes st b zb ∧
      (BiPool.At pool st ⋆ R) m ∧
      ∀ res st' m',
        st'.Wf → st.Extends st' →
        (res = 0#64 ∨ BigInt.Denotes st' res (za * zb)) →
        (BiPool.At pool st' ⋆ R) m' →
        Q (res, ()) m'

/-- Unbudgeted `bi_divmod(pool, a, b, rem_out) -> qh`: returns `BI_OOM` on `zb = 0` or OOM,
else canonical Euclidean `(za.ediv zb, za.emod zb)`. -/
def biDivModOomSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (pool, a, b, remOut, ()) m Q _ =>
    ∃ (st : PoolState) (za zb : Int) (oldRem : BitVec 64) (R : Mem 64 → Prop),
      st.Wf ∧
      BigInt.Denotes st a za ∧
      BigInt.Denotes st b zb ∧
      (BiPool.At pool st ⋆ optCell64 remOut oldRem ⋆ R) m ∧
      ∀ qh rh st' m',
        st'.Wf → st.Extends st' →
        (qh = 0#64 ∨
          (zb ≠ 0 ∧ BigInt.Denotes st' qh (za.ediv zb) ∧
           (remOut ≠ 0#64 → rh ≠ 0#64 ∧ BigInt.Denotes st' rh (za.emod zb)))) →
        (BiPool.At pool st' ⋆ optCell64 remOut rh ⋆ R) m' →
        Q (qh, ()) m'

/-- Unbudgeted `bi_gcd(pool, a, b) -> h`: returns `BI_OOM` or handle `Nat.gcd |za| |zb|`. -/
def biGcdOomSpec : Spec [i64, i64, i64] [i64] :=
  fun (pool, a, b, ()) m Q _ =>
    ∃ (st : PoolState) (za zb : Int) (R : Mem 64 → Prop),
      st.Wf ∧
      BigInt.Denotes st a za ∧
      BigInt.Denotes st b zb ∧
      (BiPool.At pool st ⋆ R) m ∧
      ∀ res st' m',
        st'.Wf → st.Extends st' →
        (res = 0#64 ∨ BigInt.Denotes st' res (Nat.gcd za.natAbs zb.natAbs : Int)) →
        (BiPool.At pool st' ⋆ R) m' →
        Q (res, ()) m'

/-- Unbudgeted `br_normalize(pool, out, num, den) -> {0, 1}`: returns `0` on `zd = 0` or OOM,
else writes canonical `BigRat.mkNorm zn zd hzd` into `out`. -/
def brNormalizeOomSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (pool, out, num, den, ()) m Q _ =>
    ∃ (st : PoolState) (zn zd : Int) (R : Mem 64 → Prop),
      st.Wf ∧
      BigInt.Denotes st num zn ∧
      BigInt.Denotes st den zd ∧
      (BiPool.At pool st ⋆ BigRat.Slot out ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        (rc = 1#64 → ∀ (hzd : zd ≠ 0),
          (BiPool.At pool st' ⋆ BigRat.At st' out (BigRat.mkNorm zn zd hzd) ⋆ R) m' →
            Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (BiPool.At pool st' ⋆ BigRat.Slot out ⋆ R) m' → Q (0#64, ()) m')

/-! ## 2. Dual-Mode `Spec.or` Tables (`biCoreOomSpecs`, `brCoreOomSpecs`, `bigNumOomSpecs`) -/

/-- `16`-row dual-mode (`budgeted ∨ oom`) table aligned 1-to-1 with `biCore_fns`. -/
def biCoreOomSpecs : List SpecEntry :=
  [ ⟨"bi_pool_init", [i64, i64, i64, i64], [i64], biPoolInitSpec, false⟩
  , ⟨"bi_is_neg", [i64, i64], [i64], biIsNegSpec, false⟩
  , ⟨"bi_limb_len", [i64, i64], [i64], biLimbLenSpec, false⟩
  , ⟨"bi_unpack_mag", [i64, i64, i64], [i64], biUnpackMagSpec, false⟩
  , ⟨"bi_from_mag1", [i64, i64, i64], [i64], biFromMag1Spec.or biFromMag1OomSpec, false⟩
  , ⟨"bi_pack_limbs", [i64, i64, i64, i64], [i64], biPackLimbsSpec.or biPackLimbsOomSpec, false⟩
  , ⟨"bi_from_i64", [i64, i64], [i64], biFromI64Spec.or biFromI64OomSpec, false⟩
  , ⟨"bi_cmp_pool_mag", [i64, i64, i64, i64], [i64], biCmpPoolMagSpec, false⟩
  , ⟨"bi_cmp", [i64, i64, i64], [i64], biCmpSpec, false⟩
  , ⟨"bi_neg", [i64, i64], [i64], biNegSpec.or biNegOomSpec, false⟩
  , ⟨"bi_add_core", [i64, i64, i64, i64], [i64], biAddCoreSpec.or biAddCoreOomSpec, false⟩
  , ⟨"bi_add", [i64, i64, i64], [i64], biAddSpec.or biAddOomSpec, false⟩
  , ⟨"bi_sub", [i64, i64, i64], [i64], biSubSpec.or biSubOomSpec, false⟩
  , ⟨"bi_mul", [i64, i64, i64], [i64], biMulSpec.or biMulOomSpec, false⟩
  , ⟨"bi_divmod", [i64, i64, i64, i64], [i64], biDivModSpec.or biDivModOomSpec, false⟩
  , ⟨"bi_gcd", [i64, i64, i64], [i64], biGcdSpec.or biGcdOomSpec, false⟩ ]

/-- `14`-row dual-mode (`budgeted ∨ oom` on `br_normalize`) table aligned 1-to-1 with
`brCore_fns`. -/
def brCoreOomSpecs : List SpecEntry :=
  [ ⟨"br_normalize", [i64, i64, i64, i64], [i64], brNormalizeSpec.or brNormalizeOomSpec, false⟩
  , ⟨"br_from_i64", [i64, i64, i64], [i64], brFromI64Spec, false⟩
  , ⟨"br_from_i64_pair", [i64, i64, i64, i64], [i64], brFromI64PairSpec, false⟩
  , ⟨"br_add", [i64, i64, i64, i64], [i64], brAddSpec, false⟩
  , ⟨"br_sub", [i64, i64, i64, i64], [i64], brSubSpec, false⟩
  , ⟨"br_mul", [i64, i64, i64, i64], [i64], brMulSpec, false⟩
  , ⟨"br_div", [i64, i64, i64, i64], [i64], brDivSpec, false⟩
  , ⟨"br_cmp", [i64, i64, i64], [i64], brCmpSpec, false⟩
  , ⟨"br_floor", [i64, i64], [i64], brFloorSpec, false⟩
  , ⟨"qd_add", [i64, i64, i64, i64], [i64], qdAddSpec, false⟩
  , ⟨"qd_sub", [i64, i64, i64, i64], [i64], qdSubSpec, false⟩
  , ⟨"qd_cmp", [i64, i64, i64], [i64], qdCmpSpec, false⟩
  , ⟨"qd_mul_rat", [i64, i64, i64, i64], [i64], qdMulRatSpec, false⟩
  , ⟨"qd_floor", [i64, i64], [i64], qdFloorSpec, false⟩ ]

/-- `44`-row closed dual-mode specification table aligned 1-to-1 with `bigNumMod.fns`. -/
def bigNumOomSpecs : List SpecEntry :=
  limbPrimSpecs ++ biCoreOomSpecs ++ brCoreOomSpecs

end

/-! ## 3. Structural Lemmas & Capability Accessors -/

public section

theorem bigNumOomSpecs_nodup : (bigNumOomSpecs.map SpecEntry.name).Nodup := by
  refine listNodup_nodup ?_; decide

theorem bigNumOomSpecs_sigs :
    bigNumOomSpecs.map SpecEntry.sig = bigNumMod.fns.map Fn.sig := rfl

theorem sat_bigNumSpecs_of_oom {Γ : Env} (h : Γ.Sat bigNumOomSpecs) : Γ.Sat bigNumSpecs := by
  intro e he
  simp only [bigNumSpecs, List.mem_append] at he
  rcases he with (hl | hb) | hr
  · exact h e (by simp only [bigNumOomSpecs, List.mem_append]; exact Or.inl (Or.inl hl))
  · simp only [biCoreSpecs, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl
    · exact h _ (by simp [bigNumOomSpecs, biCoreOomSpecs])
    · exact h _ (by simp [bigNumOomSpecs, biCoreOomSpecs])
    · exact h _ (by simp [bigNumOomSpecs, biCoreOomSpecs])
    · exact h _ (by simp [bigNumOomSpecs, biCoreOomSpecs])
    · exact (Env.Sat.has_of_noExit_false h
        (by simp [bigNumOomSpecs, biCoreOomSpecs] :
          ⟨"bi_from_mag1", [i64, i64, i64], [i64], biFromMag1Spec.or biFromMag1OomSpec, false⟩ ∈
            bigNumOomSpecs) rfl).of_le Spec.le_or_left
    · exact (Env.Sat.has_of_noExit_false h
        (by simp [bigNumOomSpecs, biCoreOomSpecs] :
          ⟨"bi_pack_limbs", [i64, i64, i64, i64], [i64],
            biPackLimbsSpec.or biPackLimbsOomSpec, false⟩ ∈ bigNumOomSpecs) rfl).of_le
        Spec.le_or_left
    · exact (Env.Sat.has_of_noExit_false h
        (by simp [bigNumOomSpecs, biCoreOomSpecs] :
          ⟨"bi_from_i64", [i64, i64], [i64], biFromI64Spec.or biFromI64OomSpec, false⟩ ∈
            bigNumOomSpecs) rfl).of_le Spec.le_or_left
    · exact h _ (by simp [bigNumOomSpecs, biCoreOomSpecs])
    · exact h _ (by simp [bigNumOomSpecs, biCoreOomSpecs])
    · exact (Env.Sat.has_of_noExit_false h
        (by simp [bigNumOomSpecs, biCoreOomSpecs] :
          ⟨"bi_neg", [i64, i64], [i64], biNegSpec.or biNegOomSpec, false⟩ ∈
            bigNumOomSpecs) rfl).of_le Spec.le_or_left
    · exact (Env.Sat.has_of_noExit_false h
        (by simp [bigNumOomSpecs, biCoreOomSpecs] :
          ⟨"bi_add_core", [i64, i64, i64, i64], [i64],
            biAddCoreSpec.or biAddCoreOomSpec, false⟩ ∈ bigNumOomSpecs) rfl).of_le Spec.le_or_left
    · exact (Env.Sat.has_of_noExit_false h
        (by simp [bigNumOomSpecs, biCoreOomSpecs] :
          ⟨"bi_add", [i64, i64, i64], [i64], biAddSpec.or biAddOomSpec, false⟩ ∈
            bigNumOomSpecs) rfl).of_le Spec.le_or_left
    · exact (Env.Sat.has_of_noExit_false h
        (by simp [bigNumOomSpecs, biCoreOomSpecs] :
          ⟨"bi_sub", [i64, i64, i64], [i64], biSubSpec.or biSubOomSpec, false⟩ ∈
            bigNumOomSpecs) rfl).of_le Spec.le_or_left
    · exact (Env.Sat.has_of_noExit_false h
        (by simp [bigNumOomSpecs, biCoreOomSpecs] :
          ⟨"bi_mul", [i64, i64, i64], [i64], biMulSpec.or biMulOomSpec, false⟩ ∈
            bigNumOomSpecs) rfl).of_le Spec.le_or_left
    · exact (Env.Sat.has_of_noExit_false h
        (by simp [bigNumOomSpecs, biCoreOomSpecs] :
          ⟨"bi_divmod", [i64, i64, i64, i64], [i64],
            biDivModSpec.or biDivModOomSpec, false⟩ ∈ bigNumOomSpecs) rfl).of_le Spec.le_or_left
    · exact (Env.Sat.has_of_noExit_false h
        (by simp [bigNumOomSpecs, biCoreOomSpecs] :
          ⟨"bi_gcd", [i64, i64, i64], [i64], biGcdSpec.or biGcdOomSpec, false⟩ ∈
            bigNumOomSpecs) rfl).of_le Spec.le_or_left
  · simp only [brCoreSpecs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl
    · exact (Env.Sat.has_of_noExit_false h
        (by simp [bigNumOomSpecs, brCoreOomSpecs] :
          ⟨"br_normalize", [i64, i64, i64, i64], [i64],
            brNormalizeSpec.or brNormalizeOomSpec, false⟩ ∈ bigNumOomSpecs) rfl).of_le
        Spec.le_or_left
    · exact h _ (by simp [bigNumOomSpecs, brCoreOomSpecs])
    · exact h _ (by simp [bigNumOomSpecs, brCoreOomSpecs])
    · exact h _ (by simp [bigNumOomSpecs, brCoreOomSpecs])
    · exact h _ (by simp [bigNumOomSpecs, brCoreOomSpecs])
    · exact h _ (by simp [bigNumOomSpecs, brCoreOomSpecs])
    · exact h _ (by simp [bigNumOomSpecs, brCoreOomSpecs])
    · exact h _ (by simp [bigNumOomSpecs, brCoreOomSpecs])
    · exact h _ (by simp [bigNumOomSpecs, brCoreOomSpecs])
    · exact h _ (by simp [bigNumOomSpecs, brCoreOomSpecs])
    · exact h _ (by simp [bigNumOomSpecs, brCoreOomSpecs])
    · exact h _ (by simp [bigNumOomSpecs, brCoreOomSpecs])
    · exact h _ (by simp [bigNumOomSpecs, brCoreOomSpecs])
    · exact h _ (by simp [bigNumOomSpecs, brCoreOomSpecs])

theorem has_bi_from_mag1_oom {Γ : Env} (h : Γ.Sat bigNumOomSpecs) :
    Γ.Has "bi_from_mag1" biFromMag1OomSpec :=
  (Env.Sat.has_of_noExit_false h
    (by simp [bigNumOomSpecs, biCoreOomSpecs] :
      ⟨"bi_from_mag1", [i64, i64, i64], [i64], biFromMag1Spec.or biFromMag1OomSpec, false⟩ ∈
        bigNumOomSpecs) rfl).of_le Spec.le_or_right

theorem has_bi_pack_limbs_oom {Γ : Env} (h : Γ.Sat bigNumOomSpecs) :
    Γ.Has "bi_pack_limbs" biPackLimbsOomSpec :=
  (Env.Sat.has_of_noExit_false h
    (by simp [bigNumOomSpecs, biCoreOomSpecs] :
      ⟨"bi_pack_limbs", [i64, i64, i64, i64], [i64],
        biPackLimbsSpec.or biPackLimbsOomSpec, false⟩ ∈ bigNumOomSpecs) rfl).of_le Spec.le_or_right

theorem has_bi_from_i64_oom {Γ : Env} (h : Γ.Sat bigNumOomSpecs) :
    Γ.Has "bi_from_i64" biFromI64OomSpec :=
  (Env.Sat.has_of_noExit_false h
    (by simp [bigNumOomSpecs, biCoreOomSpecs] :
      ⟨"bi_from_i64", [i64, i64], [i64], biFromI64Spec.or biFromI64OomSpec, false⟩ ∈
        bigNumOomSpecs) rfl).of_le Spec.le_or_right

theorem has_bi_neg_oom {Γ : Env} (h : Γ.Sat bigNumOomSpecs) :
    Γ.Has "bi_neg" biNegOomSpec :=
  (Env.Sat.has_of_noExit_false h
    (by simp [bigNumOomSpecs, biCoreOomSpecs] :
      ⟨"bi_neg", [i64, i64], [i64], biNegSpec.or biNegOomSpec, false⟩ ∈
        bigNumOomSpecs) rfl).of_le Spec.le_or_right

theorem has_bi_add_core_oom {Γ : Env} (h : Γ.Sat bigNumOomSpecs) :
    Γ.Has "bi_add_core" biAddCoreOomSpec :=
  (Env.Sat.has_of_noExit_false h
    (by simp [bigNumOomSpecs, biCoreOomSpecs] :
      ⟨"bi_add_core", [i64, i64, i64, i64], [i64],
        biAddCoreSpec.or biAddCoreOomSpec, false⟩ ∈ bigNumOomSpecs) rfl).of_le Spec.le_or_right

theorem has_bi_add_oom {Γ : Env} (h : Γ.Sat bigNumOomSpecs) :
    Γ.Has "bi_add" biAddOomSpec :=
  (Env.Sat.has_of_noExit_false h
    (by simp [bigNumOomSpecs, biCoreOomSpecs] :
      ⟨"bi_add", [i64, i64, i64], [i64], biAddSpec.or biAddOomSpec, false⟩ ∈
        bigNumOomSpecs) rfl).of_le Spec.le_or_right

theorem has_bi_sub_oom {Γ : Env} (h : Γ.Sat bigNumOomSpecs) :
    Γ.Has "bi_sub" biSubOomSpec :=
  (Env.Sat.has_of_noExit_false h
    (by simp [bigNumOomSpecs, biCoreOomSpecs] :
      ⟨"bi_sub", [i64, i64, i64], [i64], biSubSpec.or biSubOomSpec, false⟩ ∈
        bigNumOomSpecs) rfl).of_le Spec.le_or_right

theorem has_bi_mul_oom {Γ : Env} (h : Γ.Sat bigNumOomSpecs) :
    Γ.Has "bi_mul" biMulOomSpec :=
  (Env.Sat.has_of_noExit_false h
    (by simp [bigNumOomSpecs, biCoreOomSpecs] :
      ⟨"bi_mul", [i64, i64, i64], [i64], biMulSpec.or biMulOomSpec, false⟩ ∈
        bigNumOomSpecs) rfl).of_le Spec.le_or_right

theorem has_bi_divmod_oom {Γ : Env} (h : Γ.Sat bigNumOomSpecs) :
    Γ.Has "bi_divmod" biDivModOomSpec :=
  (Env.Sat.has_of_noExit_false h
    (by simp [bigNumOomSpecs, biCoreOomSpecs] :
      ⟨"bi_divmod", [i64, i64, i64, i64], [i64],
        biDivModSpec.or biDivModOomSpec, false⟩ ∈ bigNumOomSpecs) rfl).of_le Spec.le_or_right

theorem has_bi_gcd_oom {Γ : Env} (h : Γ.Sat bigNumOomSpecs) :
    Γ.Has "bi_gcd" biGcdOomSpec :=
  (Env.Sat.has_of_noExit_false h
    (by simp [bigNumOomSpecs, biCoreOomSpecs] :
      ⟨"bi_gcd", [i64, i64, i64], [i64], biGcdSpec.or biGcdOomSpec, false⟩ ∈
        bigNumOomSpecs) rfl).of_le Spec.le_or_right

theorem has_br_normalize_oom {Γ : Env} (h : Γ.Sat bigNumOomSpecs) :
    Γ.Has "br_normalize" brNormalizeOomSpec :=
  (Env.Sat.has_of_noExit_false h
    (by simp [bigNumOomSpecs, brCoreOomSpecs] :
      ⟨"br_normalize", [i64, i64, i64, i64], [i64],
        brNormalizeSpec.or brNormalizeOomSpec, false⟩ ∈ bigNumOomSpecs) rfl).of_le Spec.le_or_right

end

end LeanQbe.T.Examples.Flint.Spec
