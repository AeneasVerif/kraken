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
public import LeanQbe.T.Examples.Flint.Spec.Poly
public import LeanQbe.T.Examples.Flint.Spec.BigNumOom
public import LeanQbe.T.Examples.Flint.Spec.FmpzPolyFull
public import LeanQbe.T.Examples.Flint.Spec.FmpqPolyFull

/-!
# Full WP Specifications for FLINT `fmpq_mat` (`Flint/Spec/FmpqMatFull.lean`)

Arch-free, exit-insensitive (`Spec.XFree`), unbudgeted (`st.Wf`/`ar.Wf`-only) separation-logic
contracts for all `12` functions in `Flint/Src/FmpqMat.lean` plus unbudgeted aliasing-safe
`BigRat` arithmetic specs (`br_from_i64`, `br_add`, `br_sub`, `br_mul`, `br_div`):
* Reuses `Spec/Poly.lean`'s `FmpqMatAt`, `FmpqMatSlot`, `FmpqPolySlot`, `FmpqPolyAt` and all `5`
  exported `fmpqMatSpecs` verbatim (`sat_fmpqMatSpecs_of_full`).
* Extends `bigNumOomSpecs` via `Spec.or` on `br_{from_i64,add,sub,mul,div}` into the `44`-row
  `fmpqMatBigNumOomSpecs` table aligned 1-to-1 with `bigNumMod.fns`.
* Exports the exact `12`-row `flintFmpqMatFullSpecs` table aligned 1-to-1 with `flintFmpqMat_fns`,
  the `56`-row `flintFmpqMatFullEnv`, `sat_fmpqMatSpecs_of_full`, and `has_*` accessors.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Flint.Spec

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Src.BigInt
open LeanQbe.T.Std.BigNum.Src.BigRat
open LeanQbe.T.Examples.Flint.Ref

@[expose] public section

/-! ## 1. Unbudgeted Aliasing-Safe `BigRat` Bundles & Contracts (`br_{from_i64,add,sub,mul,div}`) -/

/-- Read-only operand(s) of a binary `BigRat` op that do not alias `outPtr`. -/
def BigRatBinRest (st : PoolState) (outPtr aPtr bPtr : BitVec 64) (qa qb : Rat) :
    Mem 64 → Prop :=
  if outPtr = aPtr then
    if outPtr = bPtr then emp else BigRat.AtRat st bPtr qb
  else if outPtr = bPtr then BigRat.AtRat st aPtr qa
  else if aPtr = bPtr then BigRat.AtRat st aPtr qa
  else BigRat.AtRat st aPtr qa ⋆ BigRat.AtRat st bPtr qb

/-- Aliasing-safe binary `BigRat` precondition bundle covering all 5 pointer-equality modes
(`out=a=b`, `out=a`, `out=b`, `a=b`, pairwise distinct). -/
def BigRatBinPre (st : PoolState) (outPtr aPtr bPtr : BitVec 64) (qa qb : Rat) :
    Mem 64 → Prop :=
  if outPtr = aPtr then
    if outPtr = bPtr then fun m => qa = qb ∧ BigRat.AtRat st outPtr qa m
    else BigRat.AtRat st outPtr qa ⋆ BigRat.AtRat st bPtr qb
  else if outPtr = bPtr then
    BigRat.AtRat st outPtr qb ⋆ BigRat.AtRat st aPtr qa
  else if aPtr = bPtr then
    fun m => qa = qb ∧ (BigRat.Slot outPtr ⋆ BigRat.AtRat st aPtr qa) m
  else
    BigRat.Slot outPtr ⋆ BigRat.AtRat st aPtr qa ⋆ BigRat.AtRat st bPtr qb

/-- Aliasing-safe binary `BigRat` success postcondition bundle. -/
def BigRatBinPost (st : PoolState) (outPtr aPtr bPtr : BitVec 64) (qa qb qr : Rat) :
    Mem 64 → Prop :=
  BigRat.AtRat st outPtr qr ⋆ BigRatBinRest st outPtr aPtr bPtr qa qb

/-- Aliasing-safe binary `BigRat` failure postcondition bundle. -/
def BigRatBinFail (st : PoolState) (outPtr aPtr bPtr : BitVec 64) (qa qb : Rat) :
    Mem 64 → Prop :=
  BigRat.Slot outPtr ⋆ BigRatBinRest st outPtr aPtr bPtr qa qb

/-- Unbudgeted OOM-tolerant `br_from_i64(pool, out, x) -> {0, 1}`. -/
def brFromI64OomSpec : Spec [i64, i64, i64] [i64] := fun (pool, out, x, ()) m Q _ =>
  ∃ (st : PoolState) (R : Mem 64 → Prop),
    st.Wf ∧ (BiPool.At pool st ⋆ BigRat.Slot out ⋆ R) m ∧
    ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 →
        (BiPool.At pool st' ⋆ BigRat.AtRat st' out (x.toInt : Rat) ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (BiPool.At pool st' ⋆ BigRat.Slot out ⋆ R) m' → Q (0#64, ()) m')

/-- Unbudgeted aliasing-safe OOM-tolerant `br_add(pool, out, a, b) -> {0, 1}`. -/
def brAddOomAliasSpec : Spec [i64, i64, i64, i64] [i64] := fun (pool, out, a, b, ()) m Q _ =>
  ∃ (st : PoolState) (qa qb : Rat) (R : Mem 64 → Prop),
    st.Wf ∧ (BiPool.At pool st ⋆ BigRatBinPre st out a b qa qb ⋆ R) m ∧
    ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 →
        (BiPool.At pool st' ⋆ BigRatBinPost st' out a b qa qb (qa + qb) ⋆ R) m' →
          Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (BiPool.At pool st' ⋆ BigRatBinFail st' out a b qa qb ⋆ R) m' → Q (0#64, ()) m')

/-- Unbudgeted aliasing-safe OOM-tolerant `br_sub(pool, out, a, b) -> {0, 1}`. -/
def brSubOomAliasSpec : Spec [i64, i64, i64, i64] [i64] := fun (pool, out, a, b, ()) m Q _ =>
  ∃ (st : PoolState) (qa qb : Rat) (R : Mem 64 → Prop),
    st.Wf ∧ (BiPool.At pool st ⋆ BigRatBinPre st out a b qa qb ⋆ R) m ∧
    ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 →
        (BiPool.At pool st' ⋆ BigRatBinPost st' out a b qa qb (qa - qb) ⋆ R) m' →
          Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (BiPool.At pool st' ⋆ BigRatBinFail st' out a b qa qb ⋆ R) m' → Q (0#64, ()) m')

/-- Unbudgeted aliasing-safe OOM-tolerant `br_mul(pool, out, a, b) -> {0, 1}`. -/
def brMulOomAliasSpec : Spec [i64, i64, i64, i64] [i64] := fun (pool, out, a, b, ()) m Q _ =>
  ∃ (st : PoolState) (qa qb : Rat) (R : Mem 64 → Prop),
    st.Wf ∧ (BiPool.At pool st ⋆ BigRatBinPre st out a b qa qb ⋆ R) m ∧
    ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 →
        (BiPool.At pool st' ⋆ BigRatBinPost st' out a b qa qb (qa * qb) ⋆ R) m' →
          Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (BiPool.At pool st' ⋆ BigRatBinFail st' out a b qa qb ⋆ R) m' → Q (0#64, ()) m')

/-- Unbudgeted aliasing-safe OOM-tolerant `br_div(pool, out, a, b) -> {0, 1}`. -/
def brDivOomAliasSpec : Spec [i64, i64, i64, i64] [i64] := fun (pool, out, a, b, ()) m Q _ =>
  ∃ (st : PoolState) (qa qb : Rat) (R : Mem 64 → Prop),
    st.Wf ∧ (BiPool.At pool st ⋆ BigRatBinPre st out a b qa qb ⋆ R) m ∧
    ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 → qb ≠ 0 →
        (BiPool.At pool st' ⋆ BigRatBinPost st' out a b qa qb (qa / qb) ⋆ R) m' →
          Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (BiPool.At pool st' ⋆ BigRatBinFail st' out a b qa qb ⋆ R) m' → Q (0#64, ()) m')

/-- `14`-row extended `brCore` spec table adding unbudgeted aliasing-safe OOM modes on
`br_{from_i64,add,sub,mul,div}`. -/
def fmpqMatBrCoreOomSpecs : List SpecEntry :=
  [ ⟨"br_normalize", [i64, i64, i64, i64], [i64], brNormalizeSpec.or brNormalizeOomSpec, false⟩
  , ⟨"br_from_i64", [i64, i64, i64], [i64], brFromI64Spec.or brFromI64OomSpec, false⟩
  , ⟨"br_from_i64_pair", [i64, i64, i64, i64], [i64], brFromI64PairSpec, false⟩
  , ⟨"br_add", [i64, i64, i64, i64], [i64], brAddSpec.or brAddOomAliasSpec, false⟩
  , ⟨"br_sub", [i64, i64, i64, i64], [i64], brSubSpec.or brSubOomAliasSpec, false⟩
  , ⟨"br_mul", [i64, i64, i64, i64], [i64], brMulSpec.or brMulOomAliasSpec, false⟩
  , ⟨"br_div", [i64, i64, i64, i64], [i64], brDivSpec.or brDivOomAliasSpec, false⟩
  , ⟨"br_cmp", [i64, i64, i64], [i64], brCmpSpec, false⟩
  , ⟨"br_floor", [i64, i64], [i64], brFloorSpec, false⟩
  , ⟨"qd_add", [i64, i64, i64, i64], [i64], qdAddSpec, false⟩
  , ⟨"qd_sub", [i64, i64, i64, i64], [i64], qdSubSpec, false⟩
  , ⟨"qd_cmp", [i64, i64, i64], [i64], qdCmpSpec, false⟩
  , ⟨"qd_mul_rat", [i64, i64, i64, i64], [i64], qdMulRatSpec, false⟩
  , ⟨"qd_floor", [i64, i64], [i64], qdFloorSpec, false⟩ ]

/-- `44`-row closed dual-mode `BigNum` spec table strictly extending `bigNumOomSpecs` with
unbudgeted aliasing-safe `BigRat` ops, aligned 1-to-1 with `bigNumMod.fns`. -/
def fmpqMatBigNumOomSpecs : List SpecEntry :=
  limbPrimSpecs ++ biCoreOomSpecs ++ fmpqMatBrCoreOomSpecs

/-! ## 2. `fmpq_mat` Contracts (`Flint/Src/FmpqMat.lean`, 12 Functions) -/

/-- `fmpq_mat_arena_alloc(arena, bytes) -> ptr`: identical to `fmpzPolyArenaAllocSpec`. -/
def fmpqMatArenaAllocSpec : Spec [i64, i64] [i64] :=
  fmpzPolyArenaAllocSpec

/-- `fmpq_mat_poly_fit_length(arena, p, len) -> {0, 1}`: identical to `fmpqPolyFitLengthSpec`. -/
def fmpqMatPolyFitLengthSpec : Spec [i64, i64, i64] [i64] :=
  fmpqPolyFitLengthSpec

/-- `fmpq_mat_poly_canonicalise(pool, p) -> {0, 1}`: identical to `fmpqPolyCanonicaliseCapSpec`. -/
def fmpqMatPolyCanonicaliseSpec : Spec [i64, i64] [i64] :=
  fmpqPolyCanonicaliseCapSpec

/-- `fmpq_mat_zero(mat)`: fills `r × c` matrix with `0/1`. -/
def fmpqMatZeroSpec : Spec [i64] [] := fun (matPtr, ()) m Q _ =>
  ∃ (st : PoolState) (r c : Nat) (R : Mem 64 → Prop),
    st.Wf ∧ (FmpqMatSlot matPtr r c ⋆ R) m ∧
    ∀ m', (FmpqMatAt st matPtr (qMatZero r c) ⋆ R) m' → Q () m'

/-- `fmpq_mat_one(mat)`: fills `r × c` matrix with `1/1` on main diagonal and `0/1` elsewhere. -/
def fmpqMatOneSpec : Spec [i64] [] := fun (matPtr, ()) m Q _ =>
  ∃ (st : PoolState) (r c : Nat) (R : Mem 64 → Prop),
    st.Wf ∧ (FmpqMatSlot matPtr r c ⋆ R) m ∧
    ∀ m',
      (FmpqMatAt st matPtr (FmpqMat.ofFn r c fun i j => if i = j then 1 else 0) ⋆ R) m' →
        Q () m'

/-- `fmpq_mat_set(res, mat) -> {0, 1}`: copies `M` into `res` (disjoint, matching dimensions). -/
def fmpqMatSetSpec : Spec [i64, i64] [i64] := fun (resPtr, matPtr, ()) m Q _ =>
  ∃ (st : PoolState) (M : FmpqMat) (r c : Nat) (dRes : BitVec 64 → Prop) (R : Mem 64 → Prop),
    st.Wf ∧ r < 2 ^ 64 ∧ c < 2 ^ 64 ∧ M.rows < 2 ^ 64 ∧ M.cols < 2 ^ 64 ∧
    (WithDom (FmpqMatSlot resPtr r c) dRes ⋆ FmpqMatAt st matPtr M ⋆ R) m ∧
    ∀ (rc : BitVec 64) (m' : Mem 64),
      (rc = if r = M.rows ∧ c = M.cols then 1#64 else 0#64) →
      (rc = 1#64 →
        (WithDom (FmpqMatAt st resPtr M) dRes ⋆ FmpqMatAt st matPtr M ⋆ R) m' →
          Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (WithDom (FmpqMatSlot resPtr r c) dRes ⋆ FmpqMatAt st matPtr M ⋆ R) m' →
          Q (0#64, ()) m')

/-- `fmpq_mat_equal(pool, a, b) -> 1` iff `A = B`. -/
def fmpqMatEqualSpec : Spec [i64, i64, i64] [i64] := fun (poolPtr, aPtr, bPtr, ()) m Q _ =>
  ∃ (st : PoolState) (A B : FmpqMat) (R : Mem 64 → Prop),
    st.Wf ∧ A.rows < 2 ^ 64 ∧ A.cols < 2 ^ 64 ∧ B.rows < 2 ^ 64 ∧ B.cols < 2 ^ 64 ∧
    (BiPool.At poolPtr st ⋆ FmpqMatAt st aPtr A ⋆ FmpqMatAt st bPtr B ⋆ R) m ∧
    Q (if A = B then 1#64 else 0#64, ()) m

/-- `ctx`-pointer-and-arena-preserving `fmpq_mat_mul(ctx, res, a, b) -> {0, 1}` (`ar' = ar`). -/
def fmpqMatMulPtrsSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, aPtr, bPtr, ()) m Q _ =>
    ∃ (poolPtr arenaPtr : BitVec 64) (st : PoolState) (ar : ArenaState) (A B : FmpqMat)
      (dRes dB : BitVec 64 → Prop) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ A.cols = B.rows ∧
      (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆
       WithDom (FmpqMatSlot resPtr A.rows B.cols) dRes ⋆
       FmpqMatAt st aPtr A ⋆ WithDom (FmpqMatAt st bPtr B) dB ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        (rc = 1#64 →
          (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar ⋆
           WithDom (FmpqMatAt st' resPtr (qMatMul A B)) dRes ⋆
           FmpqMatAt st' aPtr A ⋆ WithDom (FmpqMatAt st' bPtr B) dB ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar ⋆
           WithDom (FmpqMatSlot resPtr A.rows B.cols) dRes ⋆
           FmpqMatAt st' aPtr A ⋆ WithDom (FmpqMatAt st' bPtr B) dB ⋆ R) m' → Q (0#64, ()) m')

/-- Dual-mode `fmpq_mat_mul` contract (`Spec/Poly.lean` + `Ptrs`/`ar' = ar`). -/
def fmpqMatMulFullSpec : Spec [i64, i64, i64, i64] [i64] :=
  fmpqMatMulSpec.or fmpqMatMulPtrsSpec

/-- `ctx`-pointer-and-arena-preserving `fmpq_mat_trace(ctx, res, mat) -> {0, 1}` (`ar' = ar`). -/
def fmpqMatTracePtrsSpec : Spec [i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, matPtr, ()) m Q _ =>
    ∃ (poolPtr arenaPtr : BitVec 64) (st : PoolState) (ar : ArenaState) (M : FmpqMat)
      (dMat : BitVec 64 → Prop) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ M.rows = M.cols ∧
      (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆ BigRat.Slot resPtr ⋆
       WithDom (FmpqMatAt st matPtr M) dMat ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        (rc = 1#64 →
          (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar ⋆
           BigRat.AtRat st' resPtr (qMatTrace M) ⋆
           WithDom (FmpqMatAt st' matPtr M) dMat ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar ⋆ BigRat.Slot resPtr ⋆
           WithDom (FmpqMatAt st' matPtr M) dMat ⋆ R) m' → Q (0#64, ()) m')

/-- Dual-mode `fmpq_mat_trace` contract (`Spec/Poly.lean` + `Ptrs`/`ar' = ar`). -/
def fmpqMatTraceFullSpec : Spec [i64, i64, i64] [i64] :=
  fmpqMatTraceSpec.or fmpqMatTracePtrsSpec

/-! ## 3. Exact `12`-Row `flintFmpqMatFullSpecs` Table & Capability Accessors -/

/-- Full `12`-row `SpecEntry` table matching `flintFmpqMat_fns` declaration order verbatim. -/
def flintFmpqMatFullSpecs : List SpecEntry :=
  [ ⟨"fmpq_mat_arena_alloc", [i64, i64], [i64], fmpqMatArenaAllocSpec, false⟩
  , ⟨"fmpq_mat_poly_fit_length", [i64, i64, i64], [i64], fmpqMatPolyFitLengthSpec, false⟩
  , ⟨"fmpq_mat_poly_canonicalise", [i64, i64], [i64], fmpqMatPolyCanonicaliseSpec, false⟩
  , ⟨"fmpq_mat_zero", [i64], [], fmpqMatZeroSpec, false⟩
  , ⟨"fmpq_mat_one", [i64], [], fmpqMatOneSpec, false⟩
  , ⟨"fmpq_mat_set", [i64, i64], [i64], fmpqMatSetSpec, false⟩
  , ⟨"fmpq_mat_equal", [i64, i64, i64], [i64], fmpqMatEqualSpec, false⟩
  , ⟨"fmpq_mat_hilbert", [i64, i64], [i64], fmpqMatHilbertSpec, false⟩
  , ⟨"fmpq_mat_mul", [i64, i64, i64, i64], [i64], fmpqMatMulFullSpec, false⟩
  , ⟨"fmpq_mat_trace", [i64, i64, i64], [i64], fmpqMatTraceFullSpec, false⟩
  , ⟨"fmpq_mat_det", [i64, i64, i64], [i64], fmpqMatDetSpec, false⟩
  , ⟨"fmpq_mat_charpoly", [i64, i64, i64], [i64], fmpqMatCharpolySpec, false⟩
  ]

/-- Closed `56`-row environment combining `fmpqMatBigNumOomSpecs` (`44`) and
`flintFmpqMatFullSpecs` (`12`), aligned 1-to-1 with `flintFmpqMatMod.fns`. -/
abbrev flintFmpqMatFullEnv : Env := Env.ofTable (fmpqMatBigNumOomSpecs ++ flintFmpqMatFullSpecs)

end

public section

theorem fmpqMatBigNumOomSpecs_sigs :
    fmpqMatBigNumOomSpecs.map SpecEntry.sig = bigNumMod.fns.map Fn.sig := rfl

theorem flintFmpqMatFullSpecs_nodup : (flintFmpqMatFullSpecs.map SpecEntry.name).Nodup := by
  refine listNodup_nodup ?_; decide

theorem sat_bigNumOomSpecs_of_fmpqMat {Γ : Env} (h : Γ.Sat fmpqMatBigNumOomSpecs) :
    Γ.Sat bigNumOomSpecs := by
  intro e he
  simp only [bigNumOomSpecs, List.mem_append] at he
  rcases he with (hl | hb) | hr
  · exact h e (by simp only [fmpqMatBigNumOomSpecs, List.mem_append]; exact Or.inl (Or.inl hl))
  · exact h e (by simp only [fmpqMatBigNumOomSpecs, List.mem_append]; exact Or.inl (Or.inr hb))
  · simp only [brCoreOomSpecs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl
    · exact h _ (by simp [fmpqMatBigNumOomSpecs, fmpqMatBrCoreOomSpecs])
    · exact (Env.Sat.has_of_noExit_false h (by simp [fmpqMatBigNumOomSpecs, fmpqMatBrCoreOomSpecs] :
        ⟨"br_from_i64", [i64, i64, i64], [i64], brFromI64Spec.or brFromI64OomSpec, false⟩ ∈
          fmpqMatBigNumOomSpecs) rfl).of_le Spec.le_or_left
    · exact h _ (by simp [fmpqMatBigNumOomSpecs, fmpqMatBrCoreOomSpecs])
    · exact (Env.Sat.has_of_noExit_false h (by simp [fmpqMatBigNumOomSpecs, fmpqMatBrCoreOomSpecs] :
        ⟨"br_add", [i64, i64, i64, i64], [i64], brAddSpec.or brAddOomAliasSpec, false⟩ ∈
          fmpqMatBigNumOomSpecs) rfl).of_le Spec.le_or_left
    · exact (Env.Sat.has_of_noExit_false h (by simp [fmpqMatBigNumOomSpecs, fmpqMatBrCoreOomSpecs] :
        ⟨"br_sub", [i64, i64, i64, i64], [i64], brSubSpec.or brSubOomAliasSpec, false⟩ ∈
          fmpqMatBigNumOomSpecs) rfl).of_le Spec.le_or_left
    · exact (Env.Sat.has_of_noExit_false h (by simp [fmpqMatBigNumOomSpecs, fmpqMatBrCoreOomSpecs] :
        ⟨"br_mul", [i64, i64, i64, i64], [i64], brMulSpec.or brMulOomAliasSpec, false⟩ ∈
          fmpqMatBigNumOomSpecs) rfl).of_le Spec.le_or_left
    · exact (Env.Sat.has_of_noExit_false h (by simp [fmpqMatBigNumOomSpecs, fmpqMatBrCoreOomSpecs] :
        ⟨"br_div", [i64, i64, i64, i64], [i64], brDivSpec.or brDivOomAliasSpec, false⟩ ∈
          fmpqMatBigNumOomSpecs) rfl).of_le Spec.le_or_left
    · exact h _ (by simp [fmpqMatBigNumOomSpecs, fmpqMatBrCoreOomSpecs])
    · exact h _ (by simp [fmpqMatBigNumOomSpecs, fmpqMatBrCoreOomSpecs])
    · exact h _ (by simp [fmpqMatBigNumOomSpecs, fmpqMatBrCoreOomSpecs])
    · exact h _ (by simp [fmpqMatBigNumOomSpecs, fmpqMatBrCoreOomSpecs])
    · exact h _ (by simp [fmpqMatBigNumOomSpecs, fmpqMatBrCoreOomSpecs])
    · exact h _ (by simp [fmpqMatBigNumOomSpecs, fmpqMatBrCoreOomSpecs])
    · exact h _ (by simp [fmpqMatBigNumOomSpecs, fmpqMatBrCoreOomSpecs])

theorem has_br_from_i64_oom {Γ : Env} (h : Γ.Sat fmpqMatBigNumOomSpecs) :
    Γ.Has "br_from_i64" brFromI64OomSpec :=
  (Env.Sat.has_of_noExit_false h (by simp [fmpqMatBigNumOomSpecs, fmpqMatBrCoreOomSpecs] :
    ⟨"br_from_i64", [i64, i64, i64], [i64], brFromI64Spec.or brFromI64OomSpec, false⟩ ∈
      fmpqMatBigNumOomSpecs) rfl).of_le Spec.le_or_right

theorem has_br_add_oom_alias {Γ : Env} (h : Γ.Sat fmpqMatBigNumOomSpecs) :
    Γ.Has "br_add" brAddOomAliasSpec :=
  (Env.Sat.has_of_noExit_false h (by simp [fmpqMatBigNumOomSpecs, fmpqMatBrCoreOomSpecs] :
    ⟨"br_add", [i64, i64, i64, i64], [i64], brAddSpec.or brAddOomAliasSpec, false⟩ ∈
      fmpqMatBigNumOomSpecs) rfl).of_le Spec.le_or_right

theorem has_br_sub_oom_alias {Γ : Env} (h : Γ.Sat fmpqMatBigNumOomSpecs) :
    Γ.Has "br_sub" brSubOomAliasSpec :=
  (Env.Sat.has_of_noExit_false h (by simp [fmpqMatBigNumOomSpecs, fmpqMatBrCoreOomSpecs] :
    ⟨"br_sub", [i64, i64, i64, i64], [i64], brSubSpec.or brSubOomAliasSpec, false⟩ ∈
      fmpqMatBigNumOomSpecs) rfl).of_le Spec.le_or_right

theorem has_br_mul_oom_alias {Γ : Env} (h : Γ.Sat fmpqMatBigNumOomSpecs) :
    Γ.Has "br_mul" brMulOomAliasSpec :=
  (Env.Sat.has_of_noExit_false h (by simp [fmpqMatBigNumOomSpecs, fmpqMatBrCoreOomSpecs] :
    ⟨"br_mul", [i64, i64, i64, i64], [i64], brMulSpec.or brMulOomAliasSpec, false⟩ ∈
      fmpqMatBigNumOomSpecs) rfl).of_le Spec.le_or_right

theorem has_br_div_oom_alias {Γ : Env} (h : Γ.Sat fmpqMatBigNumOomSpecs) :
    Γ.Has "br_div" brDivOomAliasSpec :=
  (Env.Sat.has_of_noExit_false h (by simp [fmpqMatBigNumOomSpecs, fmpqMatBrCoreOomSpecs] :
    ⟨"br_div", [i64, i64, i64, i64], [i64], brDivSpec.or brDivOomAliasSpec, false⟩ ∈
      fmpqMatBigNumOomSpecs) rfl).of_le Spec.le_or_right

private theorem has_of_mem_fmpqMat {Γ : Env} {nm : String} {as rs : List Ty} {S : Spec as rs}
    (h : Γ.Sat flintFmpqMatFullSpecs) (hmem : ⟨nm, as, rs, S, false⟩ ∈ flintFmpqMatFullSpecs) :
    Γ.Has nm S :=
  Env.Sat.has_of_noExit_false h hmem rfl

theorem sat_fmpqMatSpecs_of_full {Γ : Env} (h : Γ.Sat flintFmpqMatFullSpecs) :
    Γ.Sat fmpqMatSpecs := by
  intro e he
  simp only [fmpqMatSpecs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl
  · exact h _ (by simp [flintFmpqMatFullSpecs])
  · exact (has_of_mem_fmpqMat h (by simp [flintFmpqMatFullSpecs] :
      ⟨"fmpq_mat_mul", [i64, i64, i64, i64], [i64], fmpqMatMulFullSpec, false⟩ ∈
        flintFmpqMatFullSpecs)).of_le Spec.le_or_left
  · exact (has_of_mem_fmpqMat h (by simp [flintFmpqMatFullSpecs] :
      ⟨"fmpq_mat_trace", [i64, i64, i64], [i64], fmpqMatTraceFullSpec, false⟩ ∈
        flintFmpqMatFullSpecs)).of_le Spec.le_or_left
  · exact h _ (by simp [flintFmpqMatFullSpecs])
  · exact h _ (by simp [flintFmpqMatFullSpecs])

theorem has_fmpq_mat_arena_alloc {Γ : Env} (h : Γ.Sat flintFmpqMatFullSpecs) :
    Γ.Has "fmpq_mat_arena_alloc" fmpqMatArenaAllocSpec :=
  has_of_mem_fmpqMat h (by simp [flintFmpqMatFullSpecs])

theorem has_fmpq_mat_poly_fit_length {Γ : Env} (h : Γ.Sat flintFmpqMatFullSpecs) :
    Γ.Has "fmpq_mat_poly_fit_length" fmpqMatPolyFitLengthSpec :=
  has_of_mem_fmpqMat h (by simp [flintFmpqMatFullSpecs])

theorem has_fmpq_mat_poly_canonicalise {Γ : Env} (h : Γ.Sat flintFmpqMatFullSpecs) :
    Γ.Has "fmpq_mat_poly_canonicalise" fmpqMatPolyCanonicaliseSpec :=
  has_of_mem_fmpqMat h (by simp [flintFmpqMatFullSpecs])

theorem has_fmpq_mat_set {Γ : Env} (h : Γ.Sat flintFmpqMatFullSpecs) :
    Γ.Has "fmpq_mat_set" fmpqMatSetSpec :=
  has_of_mem_fmpqMat h (by simp [flintFmpqMatFullSpecs])

theorem has_fmpq_mat_mul_ptrs {Γ : Env} (h : Γ.Sat flintFmpqMatFullSpecs) :
    Γ.Has "fmpq_mat_mul" fmpqMatMulPtrsSpec :=
  (has_of_mem_fmpqMat h (by simp [flintFmpqMatFullSpecs] :
    ⟨"fmpq_mat_mul", [i64, i64, i64, i64], [i64], fmpqMatMulFullSpec, false⟩ ∈
      flintFmpqMatFullSpecs)).of_le Spec.le_or_right

theorem has_fmpq_mat_trace_ptrs {Γ : Env} (h : Γ.Sat flintFmpqMatFullSpecs) :
    Γ.Has "fmpq_mat_trace" fmpqMatTracePtrsSpec :=
  (has_of_mem_fmpqMat h (by simp [flintFmpqMatFullSpecs] :
    ⟨"fmpq_mat_trace", [i64, i64, i64], [i64], fmpqMatTraceFullSpec, false⟩ ∈
      flintFmpqMatFullSpecs)).of_le Spec.le_or_right

end

end LeanQbe.T.Examples.Flint.Spec
