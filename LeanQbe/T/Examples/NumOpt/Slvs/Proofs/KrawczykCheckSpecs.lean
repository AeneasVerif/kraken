/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Slvs.Src.KrawczykCheck
public import LeanQbe.T.Examples.NumOpt.Slvs.Spec.WireSlvs1
public import LeanQbe.T.Examples.BRep.Spec.Tier0
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.Bytes
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Frontend.C0.ProjectElab
meta import LeanQbe.T.Frontend.C0.ProjectElab
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Slvs.Proofs.KrawczykCheckSpecs`: Canonical Contracts for All 33 Pure-GPR Functions

Hosts the exit-free (`Spec.XFree`), FrameCalc V2.8 separation-logic contracts for all `33`
pure-GPR functions of `slvs1_krawczyk_checker.h`, directly aligned with `KrawczykMath`:
1. `9` reused `BRep/Spec/Tier0.lean` `brep_fb64_*` specs (discharged via `c0_kernel_rfl`).
2. `8` extended pure-GPR `SlvsBall` primitive specs (`nonneg`, `from_f64_rad`, `abs_hi`,
   `div_pow2_ceil`, `inv`, `isqrt_shl`, `sqrt`, `abs_hi_f64_bits`).
3. `16` `SLVS1` wire sizing, validation, DAG eval (`DagValIvOk`), residual, guard, forward-mode
   AD (`DagStrictValIvOk` + `DagSlopeIvOk`), Neumann contraction, centered Krawczyk inclusion,
   and byte-level entrypoint specs.
4. `slvs1KrawczykSpecs`, `slvs1KrawczykEnv`, `slvs1KrawczykFns_eq`, `checkAcyclic`, `allFns_wf`,
   and signature matching (`<= std3`, `0 sorry`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Specs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Spec
open LeanQbe.T.Examples.NumOpt.Slvs.Spec
open LeanQbe.T.Examples.NumOpt.Slvs.Src.KrawczykCheck

@[expose] public section

/-! ## 1. Heap Predicates & Logical Scratch State -/

/-- Contiguous array of concrete 16-byte `Fb64Word` structs starting at `p`. -/
def Fb64ArrayAt (p : BitVec 64) : List Fb64Word → Mem 64 → Prop
  | [] => emp
  | w :: rest => Fb64WordAt p w ⋆ Fb64ArrayAt (p + 16#64) rest

/-- Default indeterminate `Fb64Word` sentinel. -/
def fb64IndetWord : Fb64Word := ⟨0#64, fb64IndetRad, 0#32⟩

/-- Exact `var_to_free` lookup table invariant matching `P.freeIdx`. -/
def V2fMatches (P : Slvs1Problem) (v2fWs : List (BitVec 32)) : Prop :=
  v2fWs.length = 2 * (slvs1Align8 (4 * P.nVars) / 8) ∧
  (∀ k : Fin P.nVars,
    (∀ c : Fin P.mEqs, P.freeIdx c ≠ k) → v2fWs.getD k.val 0#32 = 0xFFFFFFFF#32) ∧
  (∀ c : Fin P.mEqs, v2fWs.getD (P.freeIdx c).val 0#32 = BitVec.ofNat 32 c.val)

/-- Validated `SLVS1` input buffer + decoded problem witness. -/
def Slvs1ValidInput (ws : List (BitVec 64)) (P : Slvs1Problem) : Prop :=
  decodeSlvs1Words ws = some P

/-- Offset of `val[0]` in `scr_buf` (`160 + align8(4 * nVars)`). -/
def slvs1OffVal (nVars : Nat) : Nat :=
  slvs1TmpBytes + slvs1Align8 (4 * nVars)

/-- Offset of `res[0]` in `scr_buf`. -/
def slvs1OffRes (nVars nNodes : Nat) : Nat :=
  slvs1OffVal nVars + 16 * nNodes

/-- Offset of `d[0]` in `scr_buf`. -/
def slvs1OffD (nVars mEqs nNodes : Nat) : Nat :=
  slvs1OffRes nVars nNodes + 16 * mEqs

/-- Offset of `J[0]` in `scr_buf`. -/
def slvs1OffJ (nVars mEqs nNodes : Nat) : Nat :=
  slvs1OffD nVars mEqs nNodes + 16 * nNodes

/-- Full structured scratch footprint of `scr_buf` for a decoded `Slvs1Problem`. -/
def Slvs1ScrMem (scrPtr : BitVec 64) (P : Slvs1Problem)
    (tmps : List Fb64Word) (v2fWs : List (BitVec 32))
    (valWs resWs dWs jWs : List Fb64Word) : Mem 64 → Prop :=
  Fb64ArrayAt scrPtr tmps ⋆
  array (t := i32) (scrPtr + 160#64) v2fWs ⋆
  Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs1OffVal P.nVars)) valWs ⋆
  Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs1OffRes P.nVars P.nNodes)) resWs ⋆
  (if P.resOnly then emp
   else Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs1OffD P.nVars P.mEqs P.nNodes)) dWs ⋆
        Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs1OffJ P.nVars P.mEqs P.nNodes)) jWs)

/-- Exact length invariants for the scratch slices of `Slvs1ScrMem`. -/
def Slvs1ScrLens (P : Slvs1Problem) (tmps : List Fb64Word) (v2fWs : List (BitVec 32))
    (valWs resWs dWs jWs : List Fb64Word) : Prop :=
  tmps.length = slvs1TmpBalls ∧
  v2fWs.length = 2 * (slvs1Align8 (4 * P.nVars) / 8) ∧
  valWs.length = P.nNodes ∧
  resWs.length = P.mEqs ∧
  (P.resOnly = false → dWs.length = P.nNodes ∧ jWs.length = P.mEqs * P.mEqs)

/-- Project an `Fb64Word` array into `Fin n → KrawIv`. -/
def fb64ListToKrawIv (ws : List Fb64Word) {n : Nat} (i : Fin n) : KrawIv :=
  fb64ToKrawIv (ws.getD i.val fb64IndetWord)

/-- Prefix forward-eval soundness matching `KrawczykMath.DagValIvOk` for all `k < bound`. -/
def ValNodeOkAt (P : Slvs1Problem) (useBoxRad : Bool) (valWs : List Fb64Word)
    (k : Fin P.nNodes) : Prop :=
  let w := valWs.getD k.val fb64IndetWord
  let valIv : Fin P.nNodes → KrawIv := fb64ListToKrawIv valWs
  let nd := P.nodes k
  w.Wf ∧ w.rad_m ≠ fb64IndetRad ∧
  match nd.op with
  | .const  => ∀ h : nd.a < P.nConsts, CReal.inIv (CReal.ofRat (P.consts ⟨nd.a, h⟩)) (valIv k)
  | .param  => ∀ h : nd.a < P.nVars, ∀ v : CReal,
      CReal.inIv v (P.boxXIv useBoxRad ⟨nd.a, h⟩) → CReal.inIv v (valIv k)
  | .add    => ∀ (ha : nd.a < P.nNodes) (hb : nd.b < P.nNodes) (u v : CReal),
      CReal.inIv u (valIv ⟨nd.a, ha⟩) → CReal.inIv v (valIv ⟨nd.b, hb⟩) →
      CReal.inIv (u + v) (valIv k)
  | .sub    => ∀ (ha : nd.a < P.nNodes) (hb : nd.b < P.nNodes) (u v : CReal),
      CReal.inIv u (valIv ⟨nd.a, ha⟩) → CReal.inIv v (valIv ⟨nd.b, hb⟩) →
      CReal.inIv (u - v) (valIv k)
  | .mul    => ∀ (ha : nd.a < P.nNodes) (hb : nd.b < P.nNodes) (u v : CReal),
      CReal.inIv u (valIv ⟨nd.a, ha⟩) → CReal.inIv v (valIv ⟨nd.b, hb⟩) →
      CReal.inIv (u * v) (valIv k)
  | .div    => ∀ (ha : nd.a < P.nNodes) (hb : nd.b < P.nNodes),
      ((0 : Rat) < (valIv ⟨nd.b, hb⟩).lo ∨ (valIv ⟨nd.b, hb⟩).hi < 0) ∧
      ∀ u v : CReal, CReal.inIv u (valIv ⟨nd.a, ha⟩) → CReal.inIv v (valIv ⟨nd.b, hb⟩) →
        CReal.inIv (u / v) (valIv k)
  | .neg    => ∀ (ha : nd.a < P.nNodes) (u : CReal),
      CReal.inIv u (valIv ⟨nd.a, ha⟩) → CReal.inIv (-u) (valIv k)
  | .sqrt   => ∀ (ha : nd.a < P.nNodes),
      (0 : Rat) ≤ (valIv ⟨nd.a, ha⟩).lo ∧
      ∀ u : CReal, CReal.inIv u (valIv ⟨nd.a, ha⟩) → CReal.inIv (cSqrt u) (valIv k)
  | .square => ∀ (ha : nd.a < P.nNodes) (u : CReal),
      CReal.inIv u (valIv ⟨nd.a, ha⟩) → CReal.inIv (u * u) (valIv k)

def ValPrefixOk (P : Slvs1Problem) (useBoxRad : Bool) (valWs : List Fb64Word) (bound : Nat) :
    Prop :=
  ∀ k : Fin P.nNodes, k.val < bound → ValNodeOkAt P useBoxRad valWs k

/-- Single-node forward-mode slope soundness matching `KrawczykMath.DagSlopeIvOk` at `(k, col)`. -/
def SlopeNodeOkAt (P : Slvs1Problem) (valWs dWs : List Fb64Word)
    (targetVar : Fin P.nVars) (k : Fin P.nNodes) : Prop :=
  let wd := dWs.getD k.val fb64IndetWord
  let valIv : Fin P.nNodes → KrawIv := fb64ListToKrawIv valWs
  let dIv : Fin P.nNodes → KrawIv := fb64ListToKrawIv dWs
  let nd := P.nodes k
  wd.Wf ∧ wd.rad_m ≠ fb64IndetRad ∧
  match nd.op with
  | .const  => CReal.inIv (0 : CReal) (dIv k)
  | .param  => ∀ ha : nd.a < P.nVars,
      CReal.inIv (if targetVar = ⟨nd.a, ha⟩ then (1 : CReal) else 0) (dIv k)
  | .add    => ∀ (ha : nd.a < P.nNodes) (hb : nd.b < P.nNodes) (su sv : CReal),
      CReal.inIv su (dIv ⟨nd.a, ha⟩) → CReal.inIv sv (dIv ⟨nd.b, hb⟩) →
      CReal.inIv (su + sv) (dIv k)
  | .sub    => ∀ (ha : nd.a < P.nNodes) (hb : nd.b < P.nNodes) (su sv : CReal),
      CReal.inIv su (dIv ⟨nd.a, ha⟩) → CReal.inIv sv (dIv ⟨nd.b, hb⟩) →
      CReal.inIv (su - sv) (dIv k)
  | .mul    => ∀ (ha : nd.a < P.nNodes) (hb : nd.b < P.nNodes) (u v' su sv : CReal),
      CReal.inIv u (valIv ⟨nd.a, ha⟩) → CReal.inIv v' (valIv ⟨nd.b, hb⟩) →
      CReal.inIv su (dIv ⟨nd.a, ha⟩) → CReal.inIv sv (dIv ⟨nd.b, hb⟩) →
      CReal.inIv (v' * su + u * sv) (dIv k)
  | .div    => ∀ (ha : nd.a < P.nNodes) (hb : nd.b < P.nNodes) (u v v' su sv : CReal),
      CReal.inIv u (valIv ⟨nd.a, ha⟩) →
      CReal.inIv v (valIv ⟨nd.b, hb⟩) → CReal.inIv v' (valIv ⟨nd.b, hb⟩) →
      CReal.inIv su (dIv ⟨nd.a, ha⟩) → CReal.inIv sv (dIv ⟨nd.b, hb⟩) →
      CReal.inIv ((v * su - u * sv) / (v * v')) (dIv k)
  | .neg    => ∀ (ha : nd.a < P.nNodes) (su : CReal),
      CReal.inIv su (dIv ⟨nd.a, ha⟩) → CReal.inIv (-su) (dIv k)
  | .sqrt   => ∀ (ha : nd.a < P.nNodes),
      (0 : Rat) < (valIv ⟨nd.a, ha⟩).lo ∧
      ∀ (u u' su : CReal),
        CReal.inIv u (valIv ⟨nd.a, ha⟩) → CReal.inIv u' (valIv ⟨nd.a, ha⟩) →
        CReal.inIv su (dIv ⟨nd.a, ha⟩) →
        CReal.inIv (su / (cSqrt u' + cSqrt u)) (dIv k)
  | .square => ∀ (ha : nd.a < P.nNodes) (u u' su : CReal),
      CReal.inIv u (valIv ⟨nd.a, ha⟩) → CReal.inIv u' (valIv ⟨nd.a, ha⟩) →
      CReal.inIv su (dIv ⟨nd.a, ha⟩) →
      CReal.inIv ((u' + u) * su) (dIv k)

def AdPrefixOk (P : Slvs1Problem) (valWs dWs : List Fb64Word)
    (targetVar : Fin P.nVars) (bound : Nat) : Prop :=
  ∀ k : Fin P.nNodes, k.val < bound → SlopeNodeOkAt P valWs dWs targetVar k

/-- Jacobian columns `0 .. colBound - 1` soundly backed by a `DagSlopeIvOk` column table. -/
def JacColsOk (P : Slvs1Problem) (valWs jWs : List Fb64Word) (colBound : Nat) : Prop :=
  (∀ (row col : Fin P.mEqs), col.val < colBound →
    let w := jWs.getD (row.val * P.mEqs + col.val) fb64IndetWord
    w.Wf ∧ w.rad_m ≠ fb64IndetRad) ∧
  (∀ col : Fin P.mEqs, col.val < colBound →
    ∃ dCol : List Fb64Word,
      AdPrefixOk P valWs dCol (P.freeIdx col) P.nNodes ∧
      ∀ row : Fin P.mEqs,
        jWs.getD (row.val * P.mEqs + col.val) fb64IndetWord =
          dCol.getD (P.eqRoots row).val fb64IndetWord)

/-- Per-row Neumann & Krawczyk witness produced by `slvs1_krawczyk_row_check`. -/
def KrawRowWitness (P : Slvs1Problem) (resWs jWs : List Fb64Word)
    (row : Fin P.mEqs) (kappaCap : Rat) : Prop :=
  ∃ (wIv : KrawIv) (eRow : Fin P.mEqs → KrawIv),
    (∀ (x : VecC P.nVars), (∀ k : Fin P.nVars, CReal.inIv (x k) (P.boxXIv false k)) →
      CReal.inIv
        (finSumC fun k => CReal.ofRat (P.rMat row k) * evalDag P.toSlvsDag x (P.eqRoots k))
        wIv) ∧
    (∀ (M : MatC P.mEqs P.mEqs),
      (∀ r c : Fin P.mEqs,
        CReal.inIv (M r c) (fb64ToKrawIv (jWs.getD (r.val * P.mEqs + c.val) fb64IndetWord))) →
      ∀ col : Fin P.mEqs,
        CReal.inIv
          ((if row = col then (1 : CReal) else 0) -
            finSumC fun k => CReal.ofRat (P.rMat row k) * M k col)
          (eRow col)) ∧
    finSumRat (fun col => (eRow col).absMax) ≤ kappaCap ∧
    wIv.hi + finSumRat (fun col => (eRow col).absMax * P.boxRad col) ≤ P.boxRad row ∧
    -wIv.lo + finSumRat (fun col => (eRow col).absMax * P.boxRad col) ≤ P.boxRad row ∧
    (∀ k : Fin P.mEqs, (resWs.getD k.val fb64IndetWord).rad_m ≠ fb64IndetRad)

/-! ## 2. Extended Pure-GPR Ball Primitive Contracts (`10`–`17`) -/

def slvsBallNonnegSpec : Spec [i64] [i64] :=
  fun (aPtr, ()) m Q _ =>
    ∃ (wa : Fb64Word) (R : Mem 64 → Prop),
      Fb64Reads m aPtr wa ∧ R m ∧
      ∀ rc : BitVec 64,
        (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 → wa.rad_m ≠ fb64IndetRad ∧
          (0 : Rat) ≤ (fb64ToKrawIv wa).lo ∧
          ∀ x : CReal, wa.Encloses x → (0 : CReal) ≤ x) →
        Q (rc, ()) m

def slvsBallFromF64RadSpec : Spec [i64, i64] [] :=
  fun (resPtr, bits, ()) m Q _ =>
    ∃ R : Mem 64 → Prop,
      (Fb64Slot resPtr ⋆ R) m ∧
      ∀ (w : Fb64Word) (m' : Mem 64),
        w.Wf →
        (slvs1F64IsNonneg bits = true →
          ∀ x : CReal,
            CReal.ofRat (-f64BitsToRat bits) ≤ x →
            x ≤ CReal.ofRat (f64BitsToRat bits) →
            w.Encloses x) →
        (Fb64WordAt resPtr w ⋆ R) m' → Q () m'

def slvsBallAbsHiSpec : Spec [i64, i64] [] :=
  fun (resPtr, aPtr, ()) m Q _ =>
    ∃ (wa : Fb64Word) (R : Mem 64 → Prop),
      Fb64Reads m aPtr wa ∧
      (Fb64Slot resPtr ⋆ R) m ∧
      ∀ (w : Fb64Word) (m' : Mem 64),
        w.Wf →
        (wa.rad_m = fb64IndetRad → w.rad_m = fb64IndetRad) →
        (wa.rad_m ≠ fb64IndetRad →
          let U := dyadicVal (Int.ofNat (wa.mid_m.toInt.natAbs + wa.rad_m.toNat)) wa.exp.toInt
          0 ≤ U ∧
          (fb64ToKrawIv wa).absMax ≤ U ∧
          (∀ x : CReal, wa.Encloses x → CReal.ofRat (-U) ≤ x ∧ x ≤ CReal.ofRat U) ∧
          w.Encloses (CReal.ofRat U)) →
        (Fb64WordAt resPtr w ⋆ R) m' → Q () m'

def slvsDivPow2CeilSpec : Spec [i64, i64, i64] [i64] :=
  fun (k, d, roundUp, ()) m Q _ =>
    k.toNat ≤ 59 ∧
    2 ^ k.toNat ≤ d.toNat ∧
    d.toNat < 2 ^ 61 ∧
    ∀ q : BitVec 64,
      q.toNat ≤ 2 ^ 56 + 1 →
      (roundUp = 0#64 → q.toNat * d.toNat ≤ 2 ^ (k.toNat + 56)) →
      (roundUp ≠ 0#64 → 2 ^ (k.toNat + 56) ≤ q.toNat * d.toNat) →
      Q (q, ()) m

def slvsBallInvSpec : Spec [i64, i64] [] :=
  fun (resPtr, bPtr, ()) m Q _ =>
    ∃ (wb : Fb64Word) (R : Mem 64 → Prop),
      Fb64Reads m bPtr wb ∧
      (Fb64Slot resPtr ⋆ R) m ∧
      ∀ (w : Fb64Word) (m' : Mem 64),
        w.Wf →
        (wb.rad_m = fb64IndetRad ∨ wb.mid_m.toInt.natAbs ≤ wb.rad_m.toNat →
          w.rad_m = fb64IndetRad) →
        (∀ x : CReal, wb.Encloses x → x ≠ 0 → w.Encloses x⁻¹) →
        (Fb64WordAt resPtr w ⋆ R) m' → Q () m'

def slvsIsqrtShlSpec : Spec [i64, i64, i64] [i64] :=
  fun (x, shift, roundUp, ()) m Q _ =>
    x.toNat < 2 ^ 61 ∧
    (shift.toNat = 56 ∨ shift.toNat = 57) ∧
    ∀ r : BitVec 64,
      r.toNat ≤ 2 ^ 59 →
      (roundUp = 0#64 →
        r.toNat * r.toNat ≤ x.toNat * 2 ^ shift.toNat ∧
        x.toNat * 2 ^ shift.toNat < (r.toNat + 1) * (r.toNat + 1)) →
      (roundUp ≠ 0#64 → x.toNat * 2 ^ shift.toNat ≤ r.toNat * r.toNat) →
      Q (r, ()) m

def slvsBallSqrtSpec : Spec [i64, i64] [] :=
  fun (resPtr, aPtr, ()) m Q _ =>
    ∃ (wa : Fb64Word) (R : Mem 64 → Prop),
      Fb64Reads m aPtr wa ∧
      (Fb64Slot resPtr ⋆ R) m ∧
      ∀ (w : Fb64Word) (m' : Mem 64),
        w.Wf →
        (wa.rad_m = fb64IndetRad ∨ wa.mid_m.toInt < Int.ofNat wa.rad_m.toNat →
          w.rad_m = fb64IndetRad) →
        (∀ x : CReal, wa.Encloses x → (0 : CReal) ≤ x → w.Encloses (cSqrt x)) →
        (Fb64WordAt resPtr w ⋆ R) m' → Q () m'

def slvsBallAbsHiF64BitsSpec : Spec [i64] [i64] :=
  fun (aPtr, ()) m Q _ =>
    ∃ (wa : Fb64Word) (R : Mem 64 → Prop),
      Fb64Reads m aPtr wa ∧ R m ∧
      ∀ bits : BitVec 64,
        (wa.rad_m = fb64IndetRad → f64BitsIsFinite bits = false) →
        (wa.rad_m ≠ fb64IndetRad →
          let U := dyadicVal (Int.ofNat (wa.mid_m.toInt.natAbs + wa.rad_m.toNat)) wa.exp.toInt
          (f64BitsIsFinite bits = true →
            bits >>> 63 = 0#64 ∧ 0 ≤ f64BitsToRat bits ∧ U ≤ f64BitsToRat bits) ∧
          (∀ cap : BitVec 64, f64BitsIsFinite cap = true → cap >>> 63 = 0#64 →
            U ≤ f64BitsToRat cap →
            f64BitsIsFinite bits = true ∧ f64BitsToRat bits ≤ f64BitsToRat cap)) →
        Q (bits, ()) m

/-! ## 3. `SLVS1` Wire Sizing, Validation, DAG Eval, AD, Krawczyk, & Entrypoint Contracts -/

def slvs1ExpectedBytesSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (flags, nVars, mEqs, nNodes, nConsts, nGuards, ()) m Q _ =>
    Q (BitVec.ofNat 64
        (slvs1ExpectedBytes flags.toNat nVars.toNat mEqs.toNat
          nNodes.toNat nConsts.toNat nGuards.toNat), ()) m

def slvs1ScratchBytesSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (flags, nVars, mEqs, nNodes, ()) m Q _ =>
    nVars.toNat ≤ slvs1MaxVars ∧ mEqs.toNat ≤ slvs1MaxEqs ∧ nNodes.toNat ≤ slvs1MaxNodes ∧
    Q (BitVec.ofNat 64
        (slvs1ScratchBytes flags.toNat nVars.toNat mEqs.toNat nNodes.toNat), ()) m

def slvs1ValidateDagSpec : Spec [i64] [i64] :=
  fun (inPtr, ()) m Q _ =>
    ∃ (ws : List (BitVec 64)) (R : Mem 64 → Prop),
      (array64 inPtr ws ⋆ R) m ∧
      slvs1CheckHeader ws = true ∧
      ∀ rc : BitVec 64,
        rc ≠ slvs1OkKrawczyk →
        rc ≠ slvs1OkResidual →
        (rc = 0#64 →
          let flags := slvs1GetU32 ws 0 2
          let nVars := slvs1GetU32 ws 0 3
          let mEqs := slvs1GetU32 ws 0 4
          let nNodes := slvs1GetU32 ws 0 5
          let nConsts := slvs1GetU32 ws 0 6
          let nGuards := slvs1GetU32 ws 0 7
          let resOnly := flags % 2 == 1
          let boxGdt := (flags / 2) % 2 == 1
          let wConsts := 8 + 2 * nNodes
          let wEq := wConsts + nConsts
          let wXRad := wEq + 2 * (slvs1Align8 (4 * mEqs) / 8) + nVars + mEqs +
            (if resOnly then 0 else mEqs * mEqs)
          let wGuard := wXRad + nVars
          (List.finRange nNodes).all (fun i => slvs1CheckNodeWord ws nVars nConsts i.val) = true ∧
          (List.finRange nConsts).all
            (fun k => f64BitsIsFinite (ws.getD (wConsts + k.val) 0#64)) = true ∧
          (List.finRange mEqs).all
            (fun r => decide (slvs1GetU32 ws wEq r.val < nNodes)) = true ∧
          (boxGdt = true →
            (List.finRange nGuards).all
              (fun g => decide (slvs1GetU32 ws wGuard g.val < nNodes)) = true)) →
        Q (rc, ()) m

def slvs1ValidateVarsSpec : Spec [i64, i64] [i64] :=
  fun (inPtr, scrPtr, ()) m Q _ =>
    ∃ (ws : List (BitVec 64)) (v2fWs : List (BitVec 32)) (R : Mem 64 → Prop),
      (array64 inPtr ws ⋆ array (t := i32) (scrPtr + 160#64) v2fWs ⋆ R) m ∧
      slvs1CheckHeader ws = true ∧
      v2fWs.length = 2 * (slvs1Align8 (4 * slvs1GetU32 ws 0 3) / 8) ∧
      ∀ (rc : BitVec 64) (v2fWs' : List (BitVec 32)) (m' : Mem 64),
        rc ≠ slvs1OkKrawczyk →
        rc ≠ slvs1OkResidual →
        v2fWs'.length = v2fWs.length →
        (array64 inPtr ws ⋆ array (t := i32) (scrPtr + 160#64) v2fWs' ⋆ R) m' →
        (rc = 0#64 →
          let flags := slvs1GetU32 ws 0 2
          let nVars := slvs1GetU32 ws 0 3
          let mEqs := slvs1GetU32 ws 0 4
          let nNodes := slvs1GetU32 ws 0 5
          let nConsts := slvs1GetU32 ws 0 6
          let resOnly := flags % 2 == 1
          let boxGdt := (flags / 2) % 2 == 1
          let mU32 := slvs1Align8 (4 * mEqs) / 8
          let wFree := 8 + 2 * nNodes + nConsts + mU32
          let wXStar := wFree + mU32
          let wXRad := wXStar + nVars + mEqs + (if resOnly then 0 else mEqs * mEqs)
          (List.finRange mEqs).all (fun c => decide (slvs1GetU32 ws wFree c.val < nVars)) = true ∧
          (List.finRange mEqs).all (fun c1 =>
            (List.finRange mEqs).all (fun c2 =>
              decide (slvs1GetU32 ws wFree c1.val = slvs1GetU32 ws wFree c2.val →
                c1 = c2))) = true ∧
          slvs1CheckPayloadBaseVecs ws resOnly nVars mEqs wXStar = true ∧
          (boxGdt = true →
            (List.finRange nVars).all
              (fun k => slvs1F64IsNonneg (ws.getD (wXRad + k.val) 0#64)) = true ∧
            (List.finRange mEqs).all
              (fun c =>
                slvs1F64IsZero (ws.getD (wXRad + slvs1GetU32 ws wFree c.val) 0#64)) = true) ∧
          (∀ k : Nat, k < nVars →
            (∀ c : Fin mEqs, slvs1GetU32 ws wFree c.val ≠ k) →
              v2fWs'.getD k 0#32 = 0xFFFFFFFF#32) ∧
          (∀ c : Fin mEqs,
            v2fWs'.getD (slvs1GetU32 ws wFree c.val) 0#32 = BitVec.ofNat 32 c.val)) →
        Q (rc, ()) m'

def slvs1EvalNodeSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (inPtr, scrPtr, idx, useBoxRadBV, ()) m Q _ =>
    ∃ (ws : List (BitVec 64)) (P : Slvs1Problem)
      (tmps valWs resWs dWs jWs : List Fb64Word) (v2fWs : List (BitVec 32))
      (R : Mem 64 → Prop),
      (array64 inPtr ws ⋆ Slvs1ScrMem scrPtr P tmps v2fWs valWs resWs dWs jWs ⋆ R) m ∧
      Slvs1ValidInput ws P ∧
      Slvs1ScrLens P tmps v2fWs valWs resWs dWs jWs ∧
      V2fMatches P v2fWs ∧
      idx.toNat < P.nNodes ∧
      ValPrefixOk P (useBoxRadBV != 0#64) valWs idx.toNat ∧
      ∀ (rc : BitVec 64) (tmps' valWs' : List Fb64Word) (m' : Mem 64),
        rc ≠ slvs1OkKrawczyk →
        rc ≠ slvs1OkResidual →
        tmps'.length = slvs1TmpBalls →
        valWs'.length = P.nNodes →
        (array64 inPtr ws ⋆ Slvs1ScrMem scrPtr P tmps' v2fWs valWs' resWs dWs jWs ⋆ R) m' →
        (rc = 0#64 → ValPrefixOk P (useBoxRadBV != 0#64) valWs' (idx.toNat + 1)) →
        Q (rc, ()) m'

def slvs1EvalDagSpec : Spec [i64, i64, i64] [i64] :=
  fun (inPtr, scrPtr, useBoxRadBV, ()) m Q _ =>
    ∃ (ws : List (BitVec 64)) (P : Slvs1Problem)
      (tmps valWs resWs dWs jWs : List Fb64Word) (v2fWs : List (BitVec 32))
      (R : Mem 64 → Prop),
      (array64 inPtr ws ⋆ Slvs1ScrMem scrPtr P tmps v2fWs valWs resWs dWs jWs ⋆ R) m ∧
      Slvs1ValidInput ws P ∧
      Slvs1ScrLens P tmps v2fWs valWs resWs dWs jWs ∧
      V2fMatches P v2fWs ∧
      ∀ (rc : BitVec 64) (tmps' valWs' : List Fb64Word) (m' : Mem 64),
        rc ≠ slvs1OkKrawczyk →
        rc ≠ slvs1OkResidual →
        tmps'.length = slvs1TmpBalls →
        valWs'.length = P.nNodes →
        (array64 inPtr ws ⋆ Slvs1ScrMem scrPtr P tmps' v2fWs valWs' resWs dWs jWs ⋆ R) m' →
        (rc = 0#64 →
          ValPrefixOk P (useBoxRadBV != 0#64) valWs' P.nNodes ∧
          DagValIvOk P.toSlvsDag (P.boxXIv (useBoxRadBV != 0#64)) (fb64ListToKrawIv valWs')) →
        Q (rc, ()) m'

def slvs1CheckResidualsSpec : Spec [i64, i64, i64] [i64] :=
  fun (inPtr, scrPtr, outPtr, ()) m Q _ =>
    ∃ (ws outWs : List (BitVec 64)) (P : Slvs1Problem)
      (tmps valWs resWs dWs jWs : List Fb64Word) (v2fWs : List (BitVec 32))
      (R : Mem 64 → Prop),
      (array64 inPtr ws ⋆ Slvs1ScrMem scrPtr P tmps v2fWs valWs resWs dWs jWs ⋆
        array64 outPtr outWs ⋆ R) m ∧
      Slvs1ValidInput ws P ∧
      Slvs1ScrLens P tmps v2fWs valWs resWs dWs jWs ∧
      outWs.length = 6 ∧
      ValPrefixOk P false valWs P.nNodes ∧
      ∀ (rc : BitVec 64) (tmps' resWs' : List Fb64Word) (outWs' : List (BitVec 64))
        (m' : Mem 64),
        rc ≠ slvs1OkKrawczyk →
        rc ≠ slvs1OkResidual →
        tmps'.length = slvs1TmpBalls →
        resWs'.length = P.mEqs →
        outWs'.length = 6 →
        outWs'.getD 0 0#64 = outWs.getD 0 0#64 →
        outWs'.getD 1 0#64 = outWs.getD 1 0#64 →
        outWs'.getD 3 0#64 = outWs.getD 3 0#64 →
        outWs'.getD 4 0#64 = outWs.getD 4 0#64 →
        outWs'.getD 5 0#64 = outWs.getD 5 0#64 →
        (array64 inPtr ws ⋆ Slvs1ScrMem scrPtr P tmps' v2fWs valWs resWs' dWs jWs ⋆
          array64 outPtr outWs' ⋆ R) m' →
        (rc = 0#64 →
          let maxBits := outWs'.getD 2 0#64
          f64BitsIsFinite maxBits = true ∧
          maxBits >>> 63 = 0#64 ∧
          0 ≤ f64BitsToRat maxBits ∧
          f64BitsToRat maxBits ≤ P.epsRes ∧
          (∀ r : Fin P.mEqs,
            resWs'.getD r.val fb64IndetWord = valWs.getD (P.eqRoots r).val fb64IndetWord ∧
            (fb64ToKrawIv (valWs.getD (P.eqRoots r).val fb64IndetWord)).absMax ≤
              f64BitsToRat maxBits)) →
        Q (rc, ()) m'

def slvs1CheckGuardsSpec : Spec [i64, i64] [i64] :=
  fun (inPtr, scrPtr, ()) m Q _ =>
    ∃ (ws : List (BitVec 64)) (P : Slvs1Problem) (useBoxRad : Bool)
      (tmps valWs resWs dWs jWs : List Fb64Word) (v2fWs : List (BitVec 32))
      (R : Mem 64 → Prop),
      (array64 inPtr ws ⋆ Slvs1ScrMem scrPtr P tmps v2fWs valWs resWs dWs jWs ⋆ R) m ∧
      Slvs1ValidInput ws P ∧
      Slvs1ScrLens P tmps v2fWs valWs resWs dWs jWs ∧
      P.boxGdt = true ∧
      ValPrefixOk P useBoxRad valWs P.nNodes ∧
      ∀ rc : BitVec 64,
        rc ≠ slvs1OkKrawczyk →
        rc ≠ slvs1OkResidual →
        (rc = 0#64 →
          ∀ g : Fin P.nGuards,
            (0 : Rat) < (fb64ListToKrawIv valWs (P.guardRoots g)).lo) →
        Q (rc, ()) m

def slvs1AdNodeSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (inPtr, scrPtr, idx, targetVarBV, ()) m Q _ =>
    ∃ (ws : List (BitVec 64)) (P : Slvs1Problem)
      (tmps valWs resWs dWs jWs : List Fb64Word) (v2fWs : List (BitVec 32))
      (R : Mem 64 → Prop),
      (array64 inPtr ws ⋆ Slvs1ScrMem scrPtr P tmps v2fWs valWs resWs dWs jWs ⋆ R) m ∧
      Slvs1ValidInput ws P ∧
      P.resOnly = false ∧
      Slvs1ScrLens P tmps v2fWs valWs resWs dWs jWs ∧
      idx.toNat < P.nNodes ∧
      ∃ htv : targetVarBV.toNat < P.nVars,
      ValPrefixOk P true valWs P.nNodes ∧
      AdPrefixOk P valWs dWs ⟨targetVarBV.toNat, htv⟩ idx.toNat ∧
      ∀ (rc : BitVec 64) (tmps' dWs' : List Fb64Word) (m' : Mem 64),
        rc ≠ slvs1OkKrawczyk →
        rc ≠ slvs1OkResidual →
        tmps'.length = slvs1TmpBalls →
        dWs'.length = P.nNodes →
        (array64 inPtr ws ⋆ Slvs1ScrMem scrPtr P tmps' v2fWs valWs resWs dWs' jWs ⋆ R) m' →
        (rc = 0#64 → AdPrefixOk P valWs dWs' ⟨targetVarBV.toNat, htv⟩ (idx.toNat + 1)) →
        Q (rc, ()) m'

def slvs1AdColumnSpec : Spec [i64, i64, i64] [i64] :=
  fun (inPtr, scrPtr, colBV, ()) m Q _ =>
    ∃ (ws : List (BitVec 64)) (P : Slvs1Problem)
      (tmps valWs resWs dWs jWs : List Fb64Word) (v2fWs : List (BitVec 32))
      (R : Mem 64 → Prop),
      (array64 inPtr ws ⋆ Slvs1ScrMem scrPtr P tmps v2fWs valWs resWs dWs jWs ⋆ R) m ∧
      Slvs1ValidInput ws P ∧
      P.resOnly = false ∧
      Slvs1ScrLens P tmps v2fWs valWs resWs dWs jWs ∧
      colBV.toNat < P.mEqs ∧
      ValPrefixOk P true valWs P.nNodes ∧
      JacColsOk P valWs jWs colBV.toNat ∧
      ∀ (rc : BitVec 64) (tmps' dWs' jWs' : List Fb64Word) (m' : Mem 64),
        rc ≠ slvs1OkKrawczyk →
        rc ≠ slvs1OkResidual →
        tmps'.length = slvs1TmpBalls →
        dWs'.length = P.nNodes →
        jWs'.length = P.mEqs * P.mEqs →
        (array64 inPtr ws ⋆ Slvs1ScrMem scrPtr P tmps' v2fWs valWs resWs dWs' jWs' ⋆ R) m' →
        (rc = 0#64 → JacColsOk P valWs jWs' (colBV.toNat + 1)) →
        Q (rc, ()) m'

def slvs1AdJacobianSpec : Spec [i64, i64] [i64] :=
  fun (inPtr, scrPtr, ()) m Q _ =>
    ∃ (ws : List (BitVec 64)) (P : Slvs1Problem)
      (tmps valWs resWs dWs jWs : List Fb64Word) (v2fWs : List (BitVec 32))
      (R : Mem 64 → Prop),
      (array64 inPtr ws ⋆ Slvs1ScrMem scrPtr P tmps v2fWs valWs resWs dWs jWs ⋆ R) m ∧
      Slvs1ValidInput ws P ∧
      P.resOnly = false ∧
      Slvs1ScrLens P tmps v2fWs valWs resWs dWs jWs ∧
      ValPrefixOk P true valWs P.nNodes ∧
      ∀ (rc : BitVec 64) (tmps' dWs' jWs' : List Fb64Word) (m' : Mem 64),
        rc ≠ slvs1OkKrawczyk →
        rc ≠ slvs1OkResidual →
        tmps'.length = slvs1TmpBalls →
        dWs'.length = P.nNodes →
        jWs'.length = P.mEqs * P.mEqs →
        (array64 inPtr ws ⋆ Slvs1ScrMem scrPtr P tmps' v2fWs valWs resWs dWs' jWs' ⋆ R) m' →
        (rc = 0#64 →
          JacColsOk P valWs jWs' P.mEqs ∧
          DagStrictValIvOk P.toSlvsDag (P.boxXIv true) (fb64ListToKrawIv valWs) ∧
          ∃ slopeIv : Fin P.nNodes → Fin P.mEqs → KrawIv,
            DagSlopeIvOk P.toSlvsDag P.freeIdx (fb64ListToKrawIv valWs) slopeIv ∧
            ∀ row col : Fin P.mEqs,
              slopeIv (P.eqRoots row) col =
                fb64ToKrawIv (jWs'.getD (row.val * P.mEqs + col.val) fb64IndetWord)) →
        Q (rc, ()) m'

def slvs1KrawczykRowWSpec : Spec [i64, i64, i64] [] :=
  fun (inPtr, scrPtr, rowBV, ()) m Q _ =>
    ∃ (ws : List (BitVec 64)) (P : Slvs1Problem)
      (tmps valWs resWs dWs jWs : List Fb64Word) (v2fWs : List (BitVec 32))
      (R : Mem 64 → Prop),
      (array64 inPtr ws ⋆ Slvs1ScrMem scrPtr P tmps v2fWs valWs resWs dWs jWs ⋆ R) m ∧
      Slvs1ValidInput ws P ∧
      P.resOnly = false ∧
      Slvs1ScrLens P tmps v2fWs valWs resWs dWs jWs ∧
      ∃ hrow : rowBV.toNat < P.mEqs,
      (∀ k : Fin P.mEqs,
        let w := resWs.getD k.val fb64IndetWord
        w.Wf ∧ ∀ (x : VecC P.nVars),
          (∀ j : Fin P.nVars, CReal.inIv (x j) (P.boxXIv false j)) →
          w.Encloses (evalDag P.toSlvsDag x (P.eqRoots k))) ∧
      ∀ (tmps' : List Fb64Word) (m' : Mem 64),
        tmps'.length = slvs1TmpBalls →
        (∀ t : Nat, 3 ≤ t → t < slvs1TmpBalls →
          tmps'.getD t fb64IndetWord = tmps.getD t fb64IndetWord) →
        (let w0 := tmps'.getD 0 fb64IndetWord
         w0.Wf ∧
         ∀ (x : VecC P.nVars),
           (∀ j : Fin P.nVars, CReal.inIv (x j) (P.boxXIv false j)) →
           w0.Encloses
             (finSumC fun k => CReal.ofRat (P.rMat ⟨rowBV.toNat, hrow⟩ k) *
               evalDag P.toSlvsDag x (P.eqRoots k))) →
        (array64 inPtr ws ⋆ Slvs1ScrMem scrPtr P tmps' v2fWs valWs resWs dWs jWs ⋆ R) m' →
        Q () m'

def slvs1KrawczykRjSpec : Spec [i64, i64, i64, i64] [] :=
  fun (inPtr, scrPtr, rowBV, colBV, ()) m Q _ =>
    ∃ (ws : List (BitVec 64)) (P : Slvs1Problem)
      (tmps valWs resWs dWs jWs : List Fb64Word) (v2fWs : List (BitVec 32))
      (R : Mem 64 → Prop),
      (array64 inPtr ws ⋆ Slvs1ScrMem scrPtr P tmps v2fWs valWs resWs dWs jWs ⋆ R) m ∧
      Slvs1ValidInput ws P ∧
      P.resOnly = false ∧
      Slvs1ScrLens P tmps v2fWs valWs resWs dWs jWs ∧
      ∃ (hrow : rowBV.toNat < P.mEqs) (hcol : colBV.toNat < P.mEqs),
      (∀ r c : Fin P.mEqs, (jWs.getD (r.val * P.mEqs + c.val) fb64IndetWord).Wf) ∧
      ∀ (tmps' : List Fb64Word) (m' : Mem 64),
        tmps'.length = slvs1TmpBalls →
        (∀ t : Nat, t < 5 →
          tmps'.getD t fb64IndetWord = tmps.getD t fb64IndetWord) →
        (let w5 := tmps'.getD 5 fb64IndetWord
         w5.Wf ∧
         ∀ (M : MatC P.mEqs P.mEqs),
           (∀ r c : Fin P.mEqs,
             (jWs.getD (r.val * P.mEqs + c.val) fb64IndetWord).Encloses (M r c)) →
           w5.Encloses
             (finSumC fun k =>
               CReal.ofRat (P.rMat ⟨rowBV.toNat, hrow⟩ k) * M k ⟨colBV.toNat, hcol⟩)) →
        (array64 inPtr ws ⋆ Slvs1ScrMem scrPtr P tmps' v2fWs valWs resWs dWs jWs ⋆ R) m' →
        Q () m'

def slvs1KrawczykRowCheckSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (inPtr, scrPtr, rowBV, outPtr, ()) m Q _ =>
    ∃ (ws outWs : List (BitVec 64)) (P : Slvs1Problem)
      (tmps valWs resWs dWs jWs : List Fb64Word) (v2fWs : List (BitVec 32))
      (R : Mem 64 → Prop),
      (array64 inPtr ws ⋆ Slvs1ScrMem scrPtr P tmps v2fWs valWs resWs dWs jWs ⋆
        array64 outPtr outWs ⋆ R) m ∧
      Slvs1ValidInput ws P ∧
      P.resOnly = false ∧
      Slvs1ScrLens P tmps v2fWs valWs resWs dWs jWs ∧
      outWs.length = 6 ∧
      f64BitsIsFinite (outWs.getD 3 0#64) = true ∧
      (outWs.getD 3 0#64) >>> 63 = 0#64 ∧
      f64BitsToRat (outWs.getD 3 0#64) ≤ P.kappaMax ∧
      f64BitsIsFinite (outWs.getD 4 0#64) = true ∧
      (outWs.getD 4 0#64) >>> 63 = 0#64 ∧
      (∀ k : Fin P.mEqs,
        let w := resWs.getD k.val fb64IndetWord
        w.Wf ∧ w.rad_m ≠ fb64IndetRad ∧
        ∀ (x : VecC P.nVars),
          (∀ j : Fin P.nVars, CReal.inIv (x j) (P.boxXIv false j)) →
          w.Encloses (evalDag P.toSlvsDag x (P.eqRoots k))) ∧
      (∀ r c : Fin P.mEqs,
        let w := jWs.getD (r.val * P.mEqs + c.val) fb64IndetWord
        w.Wf ∧ w.rad_m ≠ fb64IndetRad) ∧
      ∃ hrow : rowBV.toNat < P.mEqs,
      ∀ (rc : BitVec 64) (tmps' : List Fb64Word) (outWs' : List (BitVec 64)) (m' : Mem 64),
        rc ≠ slvs1OkKrawczyk →
        rc ≠ slvs1OkResidual →
        tmps'.length = slvs1TmpBalls →
        outWs'.length = 6 →
        outWs'.getD 0 0#64 = outWs.getD 0 0#64 →
        outWs'.getD 1 0#64 = outWs.getD 1 0#64 →
        outWs'.getD 2 0#64 = outWs.getD 2 0#64 →
        outWs'.getD 5 0#64 = outWs.getD 5 0#64 →
        (array64 inPtr ws ⋆ Slvs1ScrMem scrPtr P tmps' v2fWs valWs resWs dWs jWs ⋆
          array64 outPtr outWs' ⋆ R) m' →
        (rc = 0#64 →
          let kBits' := outWs'.getD 3 0#64
          let rBits' := outWs'.getD 4 0#64
          f64BitsIsFinite kBits' = true ∧ kBits' >>> 63 = 0#64 ∧
          f64BitsToRat (outWs.getD 3 0#64) ≤ f64BitsToRat kBits' ∧
          f64BitsToRat kBits' ≤ P.kappaMax ∧
          f64BitsIsFinite rBits' = true ∧ rBits' >>> 63 = 0#64 ∧
          f64BitsToRat (outWs.getD 4 0#64) ≤ f64BitsToRat rBits' ∧
          P.boxRad ⟨rowBV.toNat, hrow⟩ ≤ f64BitsToRat rBits' ∧
          KrawRowWitness P resWs jWs ⟨rowBV.toNat, hrow⟩ (f64BitsToRat kBits')) →
        Q (rc, ()) m'

def slvs1KrawczykVerifySpec : Spec [i64, i64, i64] [i64] :=
  fun (inPtr, scrPtr, outPtr, ()) m Q _ =>
    ∃ (ws outWs : List (BitVec 64)) (P : Slvs1Problem)
      (tmps valWs resWs dWs jWs : List Fb64Word) (v2fWs : List (BitVec 32))
      (R : Mem 64 → Prop),
      (array64 inPtr ws ⋆ Slvs1ScrMem scrPtr P tmps v2fWs valWs resWs dWs jWs ⋆
        array64 outPtr outWs ⋆ R) m ∧
      Slvs1ValidInput ws P ∧
      P.resOnly = false ∧
      Slvs1ScrLens P tmps v2fWs valWs resWs dWs jWs ∧
      outWs.length = 6 ∧
      outWs.getD 3 0#64 = 0#64 ∧
      outWs.getD 4 0#64 = 0#64 ∧
      (∀ k : Fin P.mEqs,
        let w := resWs.getD k.val fb64IndetWord
        w.Wf ∧ w.rad_m ≠ fb64IndetRad ∧
        ∀ (x : VecC P.nVars),
          (∀ j : Fin P.nVars, CReal.inIv (x j) (P.boxXIv false j)) →
          w.Encloses (evalDag P.toSlvsDag x (P.eqRoots k))) ∧
      (∀ r c : Fin P.mEqs,
        let w := jWs.getD (r.val * P.mEqs + c.val) fb64IndetWord
        w.Wf ∧ w.rad_m ≠ fb64IndetRad) ∧
      ∀ (rc : BitVec 64) (tmps' : List Fb64Word) (outWs' : List (BitVec 64)) (m' : Mem 64),
        rc ≠ slvs1OkResidual →
        tmps'.length = slvs1TmpBalls →
        outWs'.length = 6 →
        outWs'.getD 0 0#64 = outWs.getD 0 0#64 →
        outWs'.getD 1 0#64 = outWs.getD 1 0#64 →
        outWs'.getD 2 0#64 = outWs.getD 2 0#64 →
        outWs'.getD 5 0#64 = outWs.getD 5 0#64 →
        (array64 inPtr ws ⋆ Slvs1ScrMem scrPtr P tmps' v2fWs valWs resWs dWs jWs ⋆
          array64 outPtr outWs' ⋆ R) m' →
        (rc = slvs1OkKrawczyk →
          let kBits' := outWs'.getD 3 0#64
          let rBits' := outWs'.getD 4 0#64
          f64BitsIsFinite kBits' = true ∧ kBits' >>> 63 = 0#64 ∧
          0 ≤ f64BitsToRat kBits' ∧ f64BitsToRat kBits' ≤ P.kappaMax ∧
          f64BitsIsFinite rBits' = true ∧ rBits' >>> 63 = 0#64 ∧
          (∀ row : Fin P.mEqs, P.boxRad row ≤ f64BitsToRat rBits') ∧
          (∀ row : Fin P.mEqs, KrawRowWitness P resWs jWs row (f64BitsToRat kBits'))) →
        Q (rc, ()) m'

def slvs1CheckKrawczykIv64Spec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (inPtr, inLen, scrPtr, scrLen, outPtr, outLen, ()) m Q _ =>
    ∃ (inBs scrBs outBs : List UInt8) (R : Mem 64 → Prop),
      (bytes inPtr inBs ⋆ bytes scrPtr scrBs ⋆ bytes outPtr outBs ⋆ R) m ∧
      inLen.toNat = inBs.length ∧
      scrLen.toNat = scrBs.length ∧
      outLen.toNat = outBs.length ∧
      inBs.length < 2 ^ 60 ∧
      scrBs.length < 2 ^ 60 ∧
      outBs.length < 2 ^ 60 ∧
      ∀ (rc : BitVec 64) (scrBs' outBs' : List UInt8) (m' : Mem 64),
        scrBs'.length = scrBs.length →
        outBs'.length = outBs.length →
        (bytes inPtr inBs ⋆ bytes scrPtr scrBs' ⋆ bytes outPtr outBs' ⋆ R) m' →
        Slvs1CheckBytesWitness rc inBs outBs' →
        Q (rc, ()) m'

/-! ## 4. Canonical 33-Function Spec Table, Environment, Acyclicity, & Well-Formedness -/

def slvs1KrawczykFns : List Fn :=
  [ brep_fb64_set_indet
  , brep_fb64_pack
  , brep_fb64_from_f64_bits
  , brep_fb64_neg
  , brep_fb64_sgn
  , brep_fb64_add
  , brep_fb64_sub
  , brep_fb64_mul
  , brep_fb64_sqr
  , slvs_ball_nonneg
  , slvs_ball_from_f64_rad
  , slvs_ball_abs_hi
  , slvs_div_pow2_ceil
  , slvs_ball_inv
  , slvs_isqrt_shl
  , slvs_ball_sqrt
  , slvs_ball_abs_hi_f64_bits
  , slvs1_expected_bytes
  , slvs1_scratch_bytes
  , slvs1_validate_dag
  , slvs1_validate_vars
  , slvs1_eval_node
  , slvs1_eval_dag
  , slvs1_check_residuals
  , slvs1_check_guards
  , slvs1_ad_node
  , slvs1_ad_column
  , slvs1_ad_jacobian
  , slvs1_krawczyk_row_w
  , slvs1_krawczyk_rj
  , slvs1_krawczyk_row_check
  , slvs1_krawczyk_verify
  , slvs1_check_krawczyk_iv64
  ]

def slvs1KrawczykSpecs : List SpecEntry :=
  [ { name := "brep_fb64_set_indet", as := [i64], rs := [], spec := brepFb64SetIndetSpec }
  , { name := "brep_fb64_pack", as := [i64, i64, i64, i64, i64], rs := [],
      spec := brepFb64PackSpec }
  , { name := "brep_fb64_from_f64_bits", as := [i64, i64], rs := [],
      spec := brepFb64FromF64BitsSpec }
  , { name := "brep_fb64_neg", as := [i64, i64], rs := [], spec := brepFb64NegSpec }
  , { name := "brep_fb64_sgn", as := [i64], rs := [i64], spec := brepFb64SgnSpec }
  , { name := "brep_fb64_add", as := [i64, i64, i64], rs := [], spec := brepFb64AddSpec }
  , { name := "brep_fb64_sub", as := [i64, i64, i64], rs := [], spec := brepFb64SubSpec }
  , { name := "brep_fb64_mul", as := [i64, i64, i64], rs := [], spec := brepFb64MulSpec }
  , { name := "brep_fb64_sqr", as := [i64, i64], rs := [], spec := brepFb64SqrSpec }
  , { name := "slvs_ball_nonneg", as := [i64], rs := [i64], spec := slvsBallNonnegSpec }
  , { name := "slvs_ball_from_f64_rad", as := [i64, i64], rs := [],
      spec := slvsBallFromF64RadSpec }
  , { name := "slvs_ball_abs_hi", as := [i64, i64], rs := [], spec := slvsBallAbsHiSpec }
  , { name := "slvs_div_pow2_ceil", as := [i64, i64, i64], rs := [i64],
      spec := slvsDivPow2CeilSpec }
  , { name := "slvs_ball_inv", as := [i64, i64], rs := [], spec := slvsBallInvSpec }
  , { name := "slvs_isqrt_shl", as := [i64, i64, i64], rs := [i64], spec := slvsIsqrtShlSpec }
  , { name := "slvs_ball_sqrt", as := [i64, i64], rs := [], spec := slvsBallSqrtSpec }
  , { name := "slvs_ball_abs_hi_f64_bits", as := [i64], rs := [i64],
      spec := slvsBallAbsHiF64BitsSpec }
  , { name := "slvs1_expected_bytes", as := [i64, i64, i64, i64, i64, i64], rs := [i64],
      spec := slvs1ExpectedBytesSpec }
  , { name := "slvs1_scratch_bytes", as := [i64, i64, i64, i64], rs := [i64],
      spec := slvs1ScratchBytesSpec }
  , { name := "slvs1_validate_dag", as := [i64], rs := [i64], spec := slvs1ValidateDagSpec }
  , { name := "slvs1_validate_vars", as := [i64, i64], rs := [i64], spec := slvs1ValidateVarsSpec }
  , { name := "slvs1_eval_node", as := [i64, i64, i64, i64], rs := [i64],
      spec := slvs1EvalNodeSpec }
  , { name := "slvs1_eval_dag", as := [i64, i64, i64], rs := [i64], spec := slvs1EvalDagSpec }
  , { name := "slvs1_check_residuals", as := [i64, i64, i64], rs := [i64],
      spec := slvs1CheckResidualsSpec }
  , { name := "slvs1_check_guards", as := [i64, i64], rs := [i64], spec := slvs1CheckGuardsSpec }
  , { name := "slvs1_ad_node", as := [i64, i64, i64, i64], rs := [i64], spec := slvs1AdNodeSpec }
  , { name := "slvs1_ad_column", as := [i64, i64, i64], rs := [i64], spec := slvs1AdColumnSpec }
  , { name := "slvs1_ad_jacobian", as := [i64, i64], rs := [i64], spec := slvs1AdJacobianSpec }
  , { name := "slvs1_krawczyk_row_w", as := [i64, i64, i64], rs := [],
      spec := slvs1KrawczykRowWSpec }
  , { name := "slvs1_krawczyk_rj", as := [i64, i64, i64, i64], rs := [],
      spec := slvs1KrawczykRjSpec }
  , { name := "slvs1_krawczyk_row_check", as := [i64, i64, i64, i64], rs := [i64],
      spec := slvs1KrawczykRowCheckSpec }
  , { name := "slvs1_krawczyk_verify", as := [i64, i64, i64], rs := [i64],
      spec := slvs1KrawczykVerifySpec }
  , { name := "slvs1_check_krawczyk_iv64", as := [i64, i64, i64, i64, i64, i64], rs := [i64],
      spec := slvs1CheckKrawczykIv64Spec }
  ]

def slvs1KrawczykEnv : Env :=
  Env.ofTable slvs1KrawczykSpecs

end

private theorem allFns_of_mem {P : Fn → Prop} :
    ∀ {xs : List Fn}, (∀ f, f ∈ xs → P f) → AllFns P xs
  | [], _ => trivial
  | x :: xs, h => ⟨h x (by simp), allFns_of_mem fun f hf => h f (by simp [hf])⟩

public section

theorem slvs1KrawczykFns_eq : slvs1KrawczykMod.fns = slvs1KrawczykFns := by
  c0_kernel_rfl

theorem slvs1KrawczykMod_checkAcyclic : slvs1KrawczykMod.checkAcyclic = true := by
  decide +kernel

theorem slvs1KrawczykMod_allFns_wf : AllFns Fn.Wf slvs1KrawczykMod.fns :=
  allFns_of_mem fns_wf

theorem slvs1KrawczykSpecs_sigs :
    slvs1KrawczykSpecs.map SpecEntry.sig = slvs1KrawczykMod.fns.map Fn.sig := by
  rw [slvs1KrawczykFns_eq]; rfl

end

#assert_std3 slvs1KrawczykFns_eq
#assert_std3 slvs1KrawczykMod_checkAcyclic
#assert_std3 slvs1KrawczykMod_allFns_wf
#assert_std3 slvs1KrawczykSpecs_sigs

end LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Specs
