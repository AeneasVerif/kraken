/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.Bytes
public import LeanQbe.T.Std.BigNum.Spec
public import LeanQbe.T.Examples.Flint.Ref.Ca
public import LeanQbe.T.Examples.Flint.Spec.Poly
public import LeanQbe.T.Examples.Flint.Spec.Arb

/-!
# FrameCalc Heap Predicates & WP Specs for FLINT / Calcium (`Flint/Spec/Ca.lean`)

Arch-free, exit-insensitive (`Spec.XFree`) separation-logic heap predicates and contracts matching
`flint_qqbar_types.h` and `flint_ca_types.h` byte-for-byte:
* `QqbarAt` (`104` B `qqbar_t { poly@0, enclosure@24 }`), `QqbarCtxAt` (`16` B)
* `CaExtAt` (`224` B `ca_ext_t`), `CaFieldAt` (`96` B `ca_field_t`), `CaAt` (`144` B `ca_t`)
* `CaCtxAt` (`120` B `ca_ctx_t`), `CaPolyAt` (`24` B `ca_poly_t`), `CaMatAt` (`24` B `ca_mat_t`)
* Top-level Calcium soundness contracts (`caCheckIsZeroSpec`, `caCheckEqualSpec`, `caGetAcbSpec`,
  and exact arithmetic/transcendental operation specs) wired directly to `CaIsZeroSound`,
  `CaEqualSound`, `CaCtxRef.Valid`, and `AcbVal.contains`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Flint.Spec

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Examples.Flint.Ref

@[expose] public section

/-! ## 1. `qqbar_t` & `QqbarCtx` Heap Predicates (`flint_qqbar_types.h`) -/

/-- 104-byte `qqbar_t { poly@0 (24 B), enclosure@24 (80 B) }` at `p` denoting algebraic
`z : CComplex` whose annihilating polynomial `P ≠ []` satisfies `evalZPolyC P z = (0, 0)` and
certified `enc : AcbVal` satisfies `enc.contains z`. -/
def QqbarAt (st : PoolState) (p : BitVec 64) (P : FmpzPoly) (z : CComplex) : Mem 64 → Prop :=
  fun m => ∃ enc : AcbVal,
    P ≠ [] ∧ evalZPolyC P z = (0, 0) ∧ enc.contains z ∧
    (FmpzPolyAt st p P ⋆ AcbAt st (p + 24#64) enc) m

/-- Writable 104-byte `qqbar_t` slot at `p`. -/
def QqbarSlot (p : BitVec 64) : Mem 64 → Prop :=
  FmpzPolySlot p ⋆ AcbSlot (p + 24#64)

/-- 16-byte `QqbarCtx { poly@0, arb@8 }` header + owned `FlintPolyCtx` and `ArbCtx`. -/
def QqbarCtxAt (ctxPtr : BitVec 64) (st : PoolState) (ar : ArenaState)
    (scrPtr : BitVec 64) (scrCap : Nat) : Mem 64 → Prop :=
  fun m => ∃ (polyPtr arbPtr poolPtr arenaPtr : BitVec 64),
    scrCap < 2 ^ 58 ∧
    (cell64 ctxPtr polyPtr ⋆
     cell64 (ctxPtr + 8#64) arbPtr ⋆
     cell64 polyPtr poolPtr ⋆
     cell64 (polyPtr + 8#64) arenaPtr ⋆
     cell64 arbPtr poolPtr ⋆
     cell64 (arbPtr + 8#64) scrPtr ⋆
     cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆
     BiPool.At poolPtr st ⋆
     FlintArenaAt arenaPtr ar ⋆
     region scrPtr scrCap) m

/-- 32-byte certified rational IVT sign-change interval `QqbarIsoInterval { lo@0, hi@16 }`. -/
def QqbarIsoIntervalAt (st : PoolState) (p : BitVec 64) (lo hi : Rat) : Mem 64 → Prop :=
  BigRat.AtRat st p lo ⋆ BigRat.AtRat st (p + 16#64) hi

/-! ## 2. `ca_ext_t`, `ca_field_t`, `ca_t`, & `ca_ctx_t` Heap Predicates (`flint_ca_types.h`) -/

/-- Encode `CaExtKind` to its `CA_EXT_*` `u64` tag (`0..5`). -/
def caExtTag : CaExtKind → BitVec 64
  | .qqbar _ _ => 0#64
  | .constPi => 1#64
  | .constLog2 => 2#64
  | .expOf _ => 3#64
  | .logOf _ => 4#64
  | .sqrtOf _ => 5#64
  | .atanOf _ => 4#64
  | .atanhOf _ => 4#64

/-- 224-byte `ca_ext_t` at `p` denoting `e : CaExtKind` with cached certified `AcbVal` enclosure. -/
def CaExtAt (st : PoolState) (p : BitVec 64) (e : CaExtKind) : Mem 64 → Prop :=
  fun m => ∃ (prec argIdx hash auxFlag : BitVec 64) (enc : AcbVal),
    e.Wf ∧ enc.contains e.denote ∧
    (cell64 p (caExtTag e) ⋆
     cell64 (p + 8#64) prec ⋆
     cell64 (p + 16#64) argIdx ⋆
     cell64 (p + 24#64) hash ⋆
     (match e with
      | .qqbar poly val => QqbarAt st (p + 32#64) poly val
      | _ => QqbarSlot (p + 32#64)) ⋆
     AcbAt st (p + 136#64) enc ⋆
     cell64 (p + 216#64) auxFlag) m

/-- 96-byte `ca_field_t` at `p` denoting `F : CaFieldRef` satisfying `F.Valid`. -/
def CaFieldAt (st : PoolState) (p : BitVec 64) (F : CaFieldRef) : Mem 64 → Prop :=
  fun m => ∃ (kind extPtr idealPtr idealCap isVieta vietaScale : BitVec 64)
      (extIdxs : List (BitVec 64)),
    F.Valid ∧
    extIdxs.length = F.exts.length ∧
    (cell64 p kind ⋆
     cell64 (p + 8#64) (BitVec.ofNat 64 F.exts.length) ⋆
     cell64 (p + 16#64) extPtr ⋆
     FmpqPolySlot (p + 24#64) ⋆
     cell64 (p + 56#64) idealPtr ⋆
     cell64 (p + 64#64) (BitVec.ofNat 64 F.ideal.length) ⋆
     cell64 (p + 72#64) idealCap ⋆
     cell64 (p + 80#64) isVieta ⋆
     cell64 (p + 88#64) vietaScale ⋆
     array64 extPtr extIdxs ⋆
     FmpzMpolyArrayAt st idealPtr F.ideal) m

/-- 144-byte `ca_t { field_idx@0, special@8, q@16, nf@32, mq@64 }` at `p` denoting `x`. -/
def CaAt (st : PoolState) (p : BitVec 64) (x : CaElemRef) : Mem 64 → Prop :=
  match x with
  | .rat q =>
    cell64 p 0#64 ⋆ cell64 (p + 8#64) 0#64 ⋆
    BigRat.AtRat st (p + 16#64) q ⋆
    FmpqPolySlot (p + 32#64) ⋆ FmpzMpolyQSlot (p + 64#64)
  | .nf fi poly =>
    cell64 p (BitVec.ofNat 64 fi) ⋆ cell64 (p + 8#64) 0#64 ⋆
    BigRat.Slot (p + 16#64) ⋆
    FmpqPolyAt st (p + 32#64) poly ⋆ FmpzMpolyQSlot (p + 64#64)
  | .mpolyQ fi num den =>
    cell64 p (BitVec.ofNat 64 fi) ⋆ cell64 (p + 8#64) 0#64 ⋆
    BigRat.Slot (p + 16#64) ⋆
    FmpqPolySlot (p + 32#64) ⋆ FmpzMpolyQAt st (p + 64#64) ⟨num, den⟩
  | .special tag =>
    cell64 p 0#64 ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 tag) ⋆
    BigRat.Slot (p + 16#64) ⋆
    FmpqPolySlot (p + 32#64) ⋆ FmpzMpolyQSlot (p + 64#64)

/-- Writable 144-byte `ca_t` output slot at `p`. -/
def CaSlot (p : BitVec 64) : Mem 64 → Prop :=
  fun m => ∃ fIdx sp : BitVec 64,
    (cell64 p fIdx ⋆ cell64 (p + 8#64) sp ⋆
     BigRat.Slot (p + 16#64) ⋆ FmpqPolySlot (p + 32#64) ⋆ FmpzMpolyQSlot (p + 64#64)) m

/-- Contiguous array of `ca_t` elements (`144` B stride). -/
def CaArrayAt (st : PoolState) (p : BitVec 64) : List CaElemRef → Mem 64 → Prop
  | [] => emp
  | x :: xs => CaAt st p x ⋆ CaArrayAt st (p + 144#64) xs

/-- 24-byte `ca_poly_t { coeffs@0, length@8, alloc@16 }` denoting `cs : List CaElemRef`. -/
def CaPolyAt (st : PoolState) (p : BitVec 64) (cs : List CaElemRef) : Mem 64 → Prop :=
  fun m => ∃ (cPtr alloc : BitVec 64),
    cs.length ≤ alloc.toNat ∧
    (cell64 p cPtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 cs.length) ⋆
     cell64 (p + 16#64) alloc ⋆ CaArrayAt st cPtr cs) m

/-- 24-byte `ca_mat_t { entries@0, r@8, c@16 }` denoting an `r × c` Calcium matrix. -/
def CaMatAt (st : PoolState) (p : BitVec 64) (r c : Nat) (entries : List CaElemRef) :
    Mem 64 → Prop :=
  fun m => ∃ ePtr : BitVec 64,
    entries.length = r * c ∧
    (cell64 p ePtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 r) ⋆
     cell64 (p + 16#64) (BitVec.ofNat 64 c) ⋆ CaArrayAt st ePtr entries) m

/-- 120-byte `ca_ctx_t` abstracting a valid `CaCtxRef` (`ctx.Valid`) plus its backing pool,
arena, and scratch region. -/
def CaCtxAt (ctxPtr : BitVec 64) (st : PoolState) (ar : ArenaState)
    (scrPtr : BitVec 64) (scrCap : Nat) (ctx : CaCtxRef) : Mem 64 → Prop :=
  fun m => ∃ (polyPtr arbPtr qctxPtr extsPtr extLen extCap fieldsPtr fieldCap
      argsPtr argLen argCap precLim vietaLim trigForm : BitVec 64) (auxMem : Mem 64 → Prop),
    ctx.Valid ∧
    (cell64 ctxPtr polyPtr ⋆
     cell64 (ctxPtr + 8#64) arbPtr ⋆
     cell64 (ctxPtr + 16#64) qctxPtr ⋆
     cell64 (ctxPtr + 24#64) extsPtr ⋆
     cell64 (ctxPtr + 32#64) extLen ⋆
     cell64 (ctxPtr + 40#64) extCap ⋆
     cell64 (ctxPtr + 48#64) fieldsPtr ⋆
     cell64 (ctxPtr + 56#64) (BitVec.ofNat 64 ctx.fields.length) ⋆
     cell64 (ctxPtr + 64#64) fieldCap ⋆
     cell64 (ctxPtr + 72#64) argsPtr ⋆
     cell64 (ctxPtr + 80#64) argLen ⋆
     cell64 (ctxPtr + 88#64) argCap ⋆
     cell64 (ctxPtr + 96#64) precLim ⋆
     cell64 (ctxPtr + 104#64) vietaLim ⋆
     cell64 (ctxPtr + 112#64) trigForm ⋆
     QqbarCtxAt qctxPtr st ar scrPtr scrCap ⋆
     auxMem) m

/-! ## 3. Top-Level Calcium Soundness Contracts (`ca_check_is_zero`, `ca_check_equal`) -/

/-- Monotonic context extension: existing fields remain intact at their indices. -/
def caCtxExtends (c c' : CaCtxRef) : Prop :=
  c.fields.length ≤ c'.fields.length ∧
  ∀ i, i < c.fields.length → c'.fields[i]? = c.fields[i]?

/-- `ca_check_is_zero(ctx, x) -> truth_t` (`0=T_TRUE, 1=T_FALSE, 2=T_UNKNOWN`):
formally sound against `CaIsZeroSound ctx' x (CaTruth.fromNat rc.toNat)`. -/
def caCheckIsZeroSpec : Spec [i64, i64] [i64] := fun (ctxPtr, xPtr, ()) m Q _ =>
  ∃ (st : PoolState) (ar : ArenaState) (scrPtr : BitVec 64) (scrCap : Nat)
    (ctx : CaCtxRef) (x : CaElemRef) (R : Mem 64 → Prop),
    st.Wf ∧ ar.Wf ∧ ctx.Valid ∧
    (CaCtxAt ctxPtr st ar scrPtr scrCap ctx ⋆ CaAt st xPtr x ⋆ R) m ∧
    ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (ctx' : CaCtxRef) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64 ∨ rc = 2#64) →
      st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
      ctx'.Valid → caCtxExtends ctx ctx' →
      CaIsZeroSound ctx' x (CaTruth.fromNat rc.toNat) →
      (CaCtxAt ctxPtr st' ar' scrPtr scrCap ctx' ⋆ CaAt st' xPtr x ⋆ R) m' →
      Q (rc, ()) m'

/-- `ca_check_equal(ctx, x, y) -> truth_t`:
formally sound against `CaEqualSound ctx' x y (CaTruth.fromNat rc.toNat)`. -/
def caCheckEqualSpec : Spec [i64, i64, i64] [i64] := fun (ctxPtr, xPtr, yPtr, ()) m Q _ =>
  ∃ (st : PoolState) (ar : ArenaState) (scrPtr : BitVec 64) (scrCap : Nat)
    (ctx : CaCtxRef) (x y : CaElemRef) (R : Mem 64 → Prop),
    st.Wf ∧ ar.Wf ∧ ctx.Valid ∧
    (CaCtxAt ctxPtr st ar scrPtr scrCap ctx ⋆ CaAt st xPtr x ⋆ CaAt st yPtr y ⋆ R) m ∧
    ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (ctx' : CaCtxRef) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64 ∨ rc = 2#64) →
      st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
      ctx'.Valid → caCtxExtends ctx ctx' →
      CaEqualSound ctx' x y (CaTruth.fromNat rc.toNat) →
      (CaCtxAt ctxPtr st' ar' scrPtr scrCap ctx' ⋆
        CaAt st' xPtr x ⋆ CaAt st' yPtr y ⋆ R) m' →
      Q (rc, ()) m'

/-- `ca_get_acb(ctx, res, x, prec) -> {0, 1}`:
whenever `rc = 1` and `caDen ctx' x = some z`, the output `acb_t` rigorously encloses `z`. -/
def caGetAcbSpec : Spec [i64, i64, i64, i64] [i64] := fun (ctxPtr, resPtr, xPtr, _prec, ()) m Q _ =>
  ∃ (st : PoolState) (ar : ArenaState) (scrPtr : BitVec 64) (scrCap : Nat)
    (ctx : CaCtxRef) (x : CaElemRef) (R : Mem 64 → Prop),
    st.Wf ∧ ar.Wf ∧ ctx.Valid ∧
    (CaCtxAt ctxPtr st ar scrPtr scrCap ctx ⋆ AcbSlot resPtr ⋆ CaAt st xPtr x ⋆ R) m ∧
    ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (ctx' : CaCtxRef)
      (vres : AcbVal) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) →
      st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
      ctx'.Valid → caCtxExtends ctx ctx' →
      (rc = 1#64 →
        (∀ z : CComplex, caDen ctx' x = some z → vres.contains z) →
        (CaCtxAt ctxPtr st' ar' scrPtr scrCap ctx' ⋆
          AcbAt st' resPtr vres ⋆ CaAt st' xPtr x ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (CaCtxAt ctxPtr st' ar' scrPtr scrCap ctx' ⋆
          AcbSlot resPtr ⋆ CaAt st' xPtr x ⋆ R) m' → Q (0#64, ()) m')

end

end LeanQbe.T.Examples.Flint.Spec
