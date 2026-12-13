/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.Bytes
public import LeanQbe.T.Std.BigNum.Spec
public import LeanQbe.T.Examples.Flint.Ref.Poly
public import LeanQbe.T.Examples.Flint.Ref.Groebner
public import LeanQbe.T.Examples.Flint.Spec.Poly
public import LeanQbe.T.Examples.Flint.Spec.FmpzMpolyFull

/-!
# Full WP Specifications for Multivariate Gröbner Bases (`Flint/Spec/Groebner.lean`)

Arch-free, exit-insensitive (`Spec.XFree`) separation-logic contracts for all `11` functions in
`Flint/Src/Groebner.lean`:
* Exponent helpers: `mpoly_exp_lcm`, `mpoly_exp_disjoint`
* Scaling & linear combination: `fmpz_mpoly_scalar_mul_fmpz`, `gb_linear_comb`
* Layer 2A proof-carrying checkers: `gb_check_ideal_mem` (certifying `InIdealQ`),
  `fmpz_mpoly_lift_var`, `gb_build_rabinowitsch`, `gb_check_nullstellensatz` (certifying
  `NullstellensatzCert.Valid` / complex radical membership)
* Layer 2B verified engine: `fmpz_mpoly_spoly`, `fmpz_mpoly_divrem_ideal_q` (arbitrary non-monic
  pseudo-division certifying `mpolyDivremIdealQSpec`, ready for `ca_reduce_in_field`), and
  `fmpz_mpoly_buchberger` (bounded Buchberger certifying `IdealEquivQ` and ideal closure).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Flint.Spec

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Examples.Flint.Ref

@[expose] public section

/-! ## 1. Optional `u64` Output Slot Helper -/

/-- Optional `cell64` output slot (`emp` when `ptr = 0#64`, `cell64 ptr w` otherwise). -/
def optCell64 (ptr : BitVec 64) (w : BitVec 64) : Mem 64 → Prop :=
  if ptr = 0#64 then emp else cell64 ptr w

/-- Optional `u64` handle slot denoting integer `d` when `ptr ≠ 0#64`. -/
def optScaleOutAt (st : PoolState) (ptr : BitVec 64) (d : Int) : Mem 64 → Prop :=
  if ptr = 0#64 then emp
  else fun m => ∃ h : BitVec 64, BigInt.Denotes st h d ∧ cell64 ptr h m

/-! ## 2. Exponent Helpers (`1`–`2`) -/

/-- `mpoly_exp_lcm(dst, a, b, nvars)`: componentwise `max` into disjoint `u32[nvars]`. -/
def mpolyExpLcmSpec : Spec [i64, i64, i64, i64] [] := fun (dst, aPtr, bPtr, nv, ()) m Q _ =>
  ∃ (old : List (BitVec 32)) (ea eb : MpolyExp) (R : Mem 64 → Prop),
    old.length = nv.toNat ∧ ea.length = nv.toNat ∧ eb.length = nv.toNat ∧
    (∀ e ∈ ea, e < 2 ^ 32) ∧ (∀ e ∈ eb, e < 2 ^ 32) ∧
    (optExpArrayAt dst nv.toNat old ⋆
     optExpArrayAt aPtr nv.toNat (ea.map (BitVec.ofNat 32)) ⋆
     optExpArrayAt bPtr nv.toNat (eb.map (BitVec.ofNat 32)) ⋆ R) m ∧
    ∀ m', (optExpArrayAt dst nv.toNat ((mpolyExpLcm ea eb).map (BitVec.ofNat 32)) ⋆
           optExpArrayAt aPtr nv.toNat (ea.map (BitVec.ofNat 32)) ⋆
           optExpArrayAt bPtr nv.toNat (eb.map (BitVec.ofNat 32)) ⋆ R) m' → Q () m'

/-- `mpoly_exp_disjoint(a, b, nvars) -> {0, 1}`: `1` iff `mpolyExpDisjoint ea eb = true`. -/
def mpolyExpDisjointSpec : Spec [i64, i64, i64] [i64] := fun (aPtr, bPtr, nv, ()) m Q _ =>
  ∃ (ea eb : MpolyExp) (R : Mem 64 → Prop),
    ea.length = nv.toNat ∧ eb.length = nv.toNat ∧
    (∀ e ∈ ea, e < 2 ^ 32) ∧ (∀ e ∈ eb, e < 2 ^ 32) ∧
    (optExpArrayAt aPtr nv.toNat (ea.map (BitVec.ofNat 32)) ⋆
     optExpArrayAt bPtr nv.toNat (eb.map (BitVec.ofNat 32)) ⋆ R) m ∧
    Q (if mpolyExpDisjoint ea eb then 1#64 else 0#64, ()) m

/-! ## 3. Scalar Multiplication & Linear Combination (`3`–`4`) -/

/-- `fmpz_mpoly_scalar_mul_fmpz(ctx, res, a, c) -> {0, 1}`: exact `gbScale cv A`
(aliasing-safe: `res = a` or disjoint). -/
def fmpzMpolyScalarMulSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, aPtr, cH, ()) m Q _ =>
    ∃ (poolPtr arenaPtr : BitVec 64) (st : PoolState) (ar : ArenaState) (A : FmpzMpoly) (cv : Int)
      (nvRes allocRes allocA : Nat) (dRes dA : BitVec 64 → Prop) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ A.nvars < 2 ^ 56 ∧ BigInt.Denotes st cH cv ∧
      (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆
       FmpzMpolyUnaryCapPre st resPtr aPtr A nvRes allocRes allocA dRes dA ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (allocRes' : Nat)
        (dRes' : BitVec 64 → Prop) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
        (rc = 1#64 →
          (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆
           FmpzMpolyUnaryCapPost st' resPtr aPtr A (gbScale cv A) allocRes' allocA dRes' dA ⋆ R)
            m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆
           FmpzMpolyUnaryCapFail st' resPtr aPtr A allocRes' allocA dRes' dA ⋆ R) m' →
            Q (0#64, ()) m')

/-- `gb_linear_comb(ctx, res, qs, gs, ngens) -> {0, 1}`: exact `gbLinearComb nv Qs Gs`. -/
def gbLinearCombSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, qsPtr, gsPtr, ngens, ()) m Q _ =>
    ∃ (poolPtr arenaPtr : BitVec 64) (st : PoolState) (ar : ArenaState) (nv : Nat)
      (Qs Gs : List FmpzMpoly) (dRes : BitVec 64 → Prop) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ nv < 2 ^ 64 ∧
      Qs.length = ngens.toNat ∧ Gs.length = ngens.toNat ∧
      (∀ q ∈ Qs, q.nvars = nv) ∧ (∀ g ∈ Gs, g.nvars = nv) ∧
      (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆
       WithDom (FmpzMpolySlotNv resPtr nv) dRes ⋆
       FmpzMpolyArrayAt st qsPtr Qs ⋆
       FmpzMpolyArrayAt st gsPtr Gs ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (dRes' : BitVec 64 → Prop)
        (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
        (rc = 1#64 →
          (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆
           WithDom (FmpzMpolyAt st' resPtr (gbLinearComb nv Qs Gs)) dRes' ⋆
           FmpzMpolyArrayAt st' qsPtr Qs ⋆
           FmpzMpolyArrayAt st' gsPtr Gs ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆
           WithDom (FmpzMpolySlot resPtr) dRes' ⋆
           FmpzMpolyArrayAt st' qsPtr Qs ⋆
           FmpzMpolyArrayAt st' gsPtr Gs ⋆ R) m' → Q (0#64, ()) m')

/-! ## 4. Layer 2A Proof-Carrying Checkers (`5`–`8`) -/

/-- `gb_check_ideal_mem(ctx, f, gens, qs, ngens, scale) -> {0, 1}`:
returning `1` unconditionally certifies `IdealMemCert.Valid Gs F ⟨d, Qs⟩` (`InIdealQ Gs F`). -/
def gbCheckIdealMemSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, fPtr, gensPtr, qsPtr, ngens, scaleH, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (F : FmpzMpoly) (Gs Qs : List FmpzMpoly)
      (d : Int) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ F.nvars < 2 ^ 56 ∧
      Gs.length = ngens.toNat ∧ Qs.length = ngens.toNat ∧
      (∀ g ∈ Gs, g.nvars = F.nvars) ∧ (∀ q ∈ Qs, q.nvars = F.nvars) ∧
      BigInt.Denotes st scaleH d ∧
      (FlintPolyCtxAt ctxPtr st ar ⋆
       FmpzMpolyAt st fPtr F ⋆
       FmpzMpolyArrayAt st gensPtr Gs ⋆
       FmpzMpolyArrayAt st qsPtr Qs ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
        (rc = 1#64 → IdealMemCert.Valid Gs F ⟨d, Qs⟩) →
        (FlintPolyCtxAt ctxPtr st' ar' ⋆
         FmpzMpolyAt st' fPtr F ⋆
         FmpzMpolyArrayAt st' gensPtr Gs ⋆
         FmpzMpolyArrayAt st' qsPtr Qs ⋆ R) m' → Q (rc, ()) m'

/-- `fmpz_mpoly_lift_var(arena, res, a) -> {0, 1}`: embeds `A` into `nvars + 1` variables. -/
def fmpzMpolyLiftVarSpec : Spec [i64, i64, i64] [i64] := fun (arPtr, resPtr, aPtr, ()) m Q _ =>
  ∃ (st : PoolState) (ar : ArenaState) (A : FmpzMpoly)
    (dRes : BitVec 64 → Prop) (R : Mem 64 → Prop),
    st.Wf ∧ ar.Wf ∧ A.nvars + 1 < 2 ^ 64 ∧
    (FlintArenaAt arPtr ar ⋆
     WithDom (FmpzMpolySlot resPtr) dRes ⋆
     FmpzMpolyAt st aPtr A ⋆ R) m ∧
    ∀ (rc : BitVec 64) (ar' : ArenaState) (dRes' : BitVec 64 → Prop) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → ar'.Wf → ar.Extends ar' →
      (rc = 1#64 →
        (FlintArenaAt arPtr ar' ⋆
         WithDom (FmpzMpolyAt st resPtr (mpolyLiftVar A)) dRes' ⋆
         FmpzMpolyAt st aPtr A ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (FlintArenaAt arPtr ar' ⋆
         WithDom (FmpzMpolySlot resPtr) dRes' ⋆
         FmpzMpolyAt st aPtr A ⋆ R) m' → Q (0#64, ()) m')

/-- `gb_build_rabinowitsch(ctx, res, f) -> {0, 1}`: builds `mpolyRabinowitsch F` in `nvars + 1`. -/
def gbBuildRabinowitschSpec : Spec [i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, fPtr, ()) m Q _ =>
    ∃ (poolPtr arenaPtr : BitVec 64) (st : PoolState) (ar : ArenaState) (F : FmpzMpoly)
      (dRes : BitVec 64 → Prop) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ F.nvars + 1 < 2 ^ 56 ∧
      (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆
       WithDom (FmpzMpolySlot resPtr) dRes ⋆
       FmpzMpolyAt st fPtr F ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (dRes' : BitVec 64 → Prop)
        (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
        (rc = 1#64 →
          (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆
           WithDom (FmpzMpolyAt st' resPtr (mpolyRabinowitsch F)) dRes' ⋆
           FmpzMpolyAt st' fPtr F ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆
           WithDom (FmpzMpolySlot resPtr) dRes' ⋆
           FmpzMpolyAt st' fPtr F ⋆ R) m' → Q (0#64, ()) m')

/-- `gb_check_nullstellensatz(ctx, f, gens, qs_all, ngens, scale) -> {0, 1}`:
returning `1` unconditionally certifies `NullstellensatzCert.Valid Gs F ⟨d, qRab, Qs⟩`
(hence every complex common root of `Gs` is a root of `F`). -/
def gbCheckNullstellensatzSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, fPtr, gensPtr, qsPtr, ngens, scaleH, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (F qRab : FmpzMpoly) (Gs Qs : List FmpzMpoly)
      (d : Int) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ F.nvars + 1 < 2 ^ 56 ∧
      Gs.length = ngens.toNat ∧ Qs.length = ngens.toNat ∧
      ngens.toNat + 1 < 2 ^ 56 ∧
      (∀ g ∈ Gs, g.nvars = F.nvars) ∧
      qRab.nvars = F.nvars + 1 ∧ (∀ q ∈ Qs, q.nvars = F.nvars + 1) ∧
      BigInt.Denotes st scaleH d ∧
      (FlintPolyCtxAt ctxPtr st ar ⋆
       FmpzMpolyAt st fPtr F ⋆
       FmpzMpolyArrayAt st gensPtr Gs ⋆
       FmpzMpolyArrayAt st qsPtr (qRab :: Qs) ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
        (rc = 1#64 → NullstellensatzCert.Valid Gs F ⟨d, qRab, Qs⟩) →
        (FlintPolyCtxAt ctxPtr st' ar' ⋆
         FmpzMpolyAt st' fPtr F ⋆
         FmpzMpolyArrayAt st' gensPtr Gs ⋆
         FmpzMpolyArrayAt st' qsPtr (qRab :: Qs) ⋆ R) m' → Q (rc, ()) m'

/-! ## 5. Layer 2B Verified Engine (`9`–`11`) -/

/-- `fmpz_mpoly_spoly(ctx, res, g, h) -> {0, 1}`: exact integer S-polynomial `mpolySPoly G H`. -/
def fmpzMpolySPolySpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, gPtr, hPtr, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (G H : FmpzMpoly)
      (dRes : BitVec 64 → Prop) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ G.nvars = H.nvars ∧ G.nvars < 2 ^ 56 ∧
      (FlintPolyCtxAt ctxPtr st ar ⋆
       WithDom (FmpzMpolySlot resPtr) dRes ⋆
       FmpzMpolyAt st gPtr G ⋆ FmpzMpolyAt st hPtr H ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (dRes' : BitVec 64 → Prop)
        (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
        (rc = 1#64 →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆
           WithDom (FmpzMpolyAt st' resPtr (mpolySPoly G H)) dRes' ⋆
           FmpzMpolyAt st' gPtr G ⋆ FmpzMpolyAt st' hPtr H ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆
           WithDom (FmpzMpolySlot resPtr) dRes' ⋆
           FmpzMpolyAt st' gPtr G ⋆ FmpzMpolyAt st' hPtr H ⋆ R) m' → Q (0#64, ()) m')

/-- `fmpz_mpoly_divrem_ideal_q(ctx, scale_out, r, f, gens, ngens) -> {0, 1}`:
non-monic pseudo-division certifying `∃ qs, mpolyDivremIdealQSpec d qs Rem F Gs` with `d > 0`.
`scale_out` may be `0#64` when only the remainder is needed. -/
def fmpzMpolyDivremIdealQSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, scPtr, rPtr, fPtr, gensPtr, ngens, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (F : FmpzMpoly) (Gs : List FmpzMpoly)
      (wSc : BitVec 64) (dRem : BitVec 64 → Prop) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ F.nvars < 2 ^ 56 ∧
      Gs.length = ngens.toNat ∧
      (∀ g ∈ Gs, g.nvars = F.nvars) ∧
      (FlintPolyCtxAt ctxPtr st ar ⋆
       optCell64 scPtr wSc ⋆
       WithDom (FmpzMpolySlot rPtr) dRem ⋆
       FmpzMpolyAt st fPtr F ⋆
       FmpzMpolyArrayAt st gensPtr Gs ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (d : Int) (Rem : FmpzMpoly)
        (dRem' : BitVec 64 → Prop) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
        (rc = 1#64 →
          (∃ Qs : List FmpzMpoly, mpolyDivremIdealQSpec d Qs Rem F Gs ∧
            (∀ ltf, F.terms.head? = some ltf →
              ∀ p ∈ Qs.zip Gs, mpolyLeadLe ltf.exp (mpolyMul p.1 p.2))) →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆
           optScaleOutAt st' scPtr d ⋆
           WithDom (FmpzMpolyAt st' rPtr Rem) dRem' ⋆
           FmpzMpolyAt st' fPtr F ⋆
           FmpzMpolyArrayAt st' gensPtr Gs ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆
           optCell64 scPtr wSc ⋆
           WithDom (FmpzMpolySlot rPtr) dRem' ⋆
           FmpzMpolyAt st' fPtr F ⋆
           FmpzMpolyArrayAt st' gensPtr Gs ⋆ R) m' → Q (0#64, ()) m')

/-- `fmpz_mpoly_buchberger(ctx, out_gens, out_len, in_gens, in_len, max_gens) -> {0, 1, 2}`:
on `rc ∈ {1, 2}`, certifies `IdealEquivQ InGs OutGs` (`⟨InGs⟩ = ⟨OutGs⟩`). -/
def fmpzMpolyBuchbergerSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, outPtr, outLenPtr, inPtr, inLen, maxGens, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (nv : Nat) (InGs : List FmpzMpoly)
      (wLen : BitVec 64) (dOut : BitVec 64 → Prop) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ nv < 2 ^ 56 ∧
      InGs.length = inLen.toNat ∧
      maxGens.toNat < 2 ^ 56 ∧
      (∀ g ∈ InGs, g.nvars = nv) ∧
      (FlintPolyCtxAt ctxPtr st ar ⋆
       WithDom (FmpzMpolySlotsAt outPtr maxGens.toNat) dOut ⋆
       cell64 outLenPtr wLen ⋆
       FmpzMpolyArrayAt st inPtr InGs ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (OutGs : List FmpzMpoly)
        (dOut' : BitVec 64 → Prop) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64 ∨ rc = 2#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
        ((rc = 1#64 ∨ rc = 2#64) →
          OutGs.length ≤ maxGens.toNat →
          (∀ g ∈ OutGs, g.nvars = nv ∧ g.terms ≠ []) →
          IdealEquivQ InGs OutGs →
          (rc = 1#64 → IsGroebnerBasis OutGs nv) →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆
           WithDom (FmpzMpolyArrayAt st' outPtr OutGs ⋆
             FmpzMpolySlotsAt (outPtr + BitVec.ofNat 64 (40 * OutGs.length))
               (maxGens.toNat - OutGs.length)) dOut' ⋆
           cell64 outLenPtr (BitVec.ofNat 64 OutGs.length) ⋆
           FmpzMpolyArrayAt st' inPtr InGs ⋆ R) m' → Q (rc, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆
           WithDom (FmpzMpolySlotsAt outPtr maxGens.toNat) dOut' ⋆
           cell64 outLenPtr wLen ⋆
           FmpzMpolyArrayAt st' inPtr InGs ⋆ R) m' → Q (0#64, ()) m')

/-! ## 6. Exact `11`-Row `flintGroebnerFullSpecs` Table -/

/-- Full specification table aligned 1-to-1 with `flintGroebner_fns`. -/
def flintGroebnerFullSpecs : List SpecEntry := [
  ⟨"mpoly_exp_lcm", [i64, i64, i64, i64], [], mpolyExpLcmSpec, false⟩,
  ⟨"mpoly_exp_disjoint", [i64, i64, i64], [i64], mpolyExpDisjointSpec, false⟩,
  ⟨"fmpz_mpoly_scalar_mul_fmpz", [i64, i64, i64, i64], [i64], fmpzMpolyScalarMulSpec, false⟩,
  ⟨"gb_linear_comb", [i64, i64, i64, i64, i64], [i64], gbLinearCombSpec, false⟩,
  ⟨"gb_check_ideal_mem", [i64, i64, i64, i64, i64, i64], [i64], gbCheckIdealMemSpec, false⟩,
  ⟨"fmpz_mpoly_lift_var", [i64, i64, i64], [i64], fmpzMpolyLiftVarSpec, false⟩,
  ⟨"gb_build_rabinowitsch", [i64, i64, i64], [i64], gbBuildRabinowitschSpec, false⟩,
  ⟨"gb_check_nullstellensatz", [i64, i64, i64, i64, i64, i64], [i64],
    gbCheckNullstellensatzSpec, false⟩,
  ⟨"fmpz_mpoly_spoly", [i64, i64, i64, i64], [i64], fmpzMpolySPolySpec, false⟩,
  ⟨"fmpz_mpoly_divrem_ideal_q", [i64, i64, i64, i64, i64, i64], [i64],
    fmpzMpolyDivremIdealQSpec, false⟩,
  ⟨"fmpz_mpoly_buchberger", [i64, i64, i64, i64, i64, i64], [i64],
    fmpzMpolyBuchbergerSpec, false⟩
]

end

end LeanQbe.T.Examples.Flint.Spec
