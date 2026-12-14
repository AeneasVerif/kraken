/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.FmpzMpoly
public import LeanQbe.T.Examples.Flint.Spec.FmpzMpolyFull
public import LeanQbe.T.Examples.Flint.Spec.CaDeps
import LeanQbe.T.Examples.Flint.Proofs.FrameCalcKit
import LeanQbe.T.Examples.Flint.Proofs.PolyHeap
import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
import LeanQbe.T.Examples.Flint.Proofs.CaSoundness
import LeanQbe.T.Examples.Flint.Proofs.CaMath
import LeanQbe.T.Examples.Flint.Proofs.CaHeap
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyMath
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyHeap
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyCore
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyBasic
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyBin
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyRing
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyMul
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyDiv
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyQCore
import LeanQbe.T.Std.BigNum.Proofs.BigIntMath
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# Calcium Dependency Bridges for `fmpz_mpoly` (`Proofs/CaDepsBridgeMpolyBase.lean`)

Discharges the `fmpz_mpoly_*` contracts in `CaDeps.caDepsSpecs` (`<= std3`, `0` `sorry`,
`set_option framecalc.check true`):
* Pure `evalMpolyC`, `memSub`/`array_unique`, and `FmpzMpolyReads` lifting combinators.
* Overlapping `Reads`-mode WP proofs for `mpoly_exp_cmp` and `mpoly_exp_add`.
* Direct `Spec.Le` bridges (`fmpzMpolyOne_le_ca`, `fmpzMpolySortCombine_le_ca`,
  `fmpzMpolyIsOne_le_ca`).
* `CaDeps` WP proofs for `fmpz_mpoly_fit_length`, `fmpz_mpoly_is_one`, `fmpz_mpoly_equal`,
  `fmpz_mpoly_set`, `fmpz_mpoly_neg`, `fmpz_mpoly_addsub`/`add`/`sub`, `fmpz_mpoly_mul`,
  `fmpz_mpoly_mul_term`, and `fmpz_mpoly_divexact` (in `Reads` mode).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Flint.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open LeanQbe.T.C0Grind
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Src.FmpzMpoly
open LeanQbe.T.Examples.Flint.Spec
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

@[expose] public section

/-! ## 1. `Reads`-Mode Helper Contracts & `A.nvars < 2 ^ 64` `CaDeps` Contracts -/

/-- Read-only sub-memory predicate for a contiguous `u32` array `ws` at `p`. -/
def Array32Reads (m : Mem 64) (p : BitVec 64) (ws : List (BitVec 32)) : Prop :=
  ∃ mSub : Mem 64, memSub mSub m ∧ array (t := i32) p ws mSub

/-- Overlapping read-only `mpoly_exp_cmp` contract (`a` and `b` may overlap arbitrarily). -/
def mpolyExpCmpReadsSpec : Spec [i64, i64, i64] [i64] := fun (aPtr, bPtr, nvars, ()) m Q _ =>
  ∃ (ea eb : List (BitVec 32)),
    ea.length = nvars.toNat ∧ eb.length = nvars.toNat ∧
    Array32Reads m aPtr ea ∧ Array32Reads m bPtr eb ∧
    Q (ordToBv64 (mpolyExpCmp (ea.map BitVec.toNat) (eb.map BitVec.toNat)), ()) m

/-- Overlapping read-only `mpoly_exp_add` contract (`dst` disjoint from read-only `a, b`). -/
def mpolyExpAddReadsSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (dstPtr, aPtr, bPtr, nvars, ()) m Q _ =>
    ∃ (ds ea eb : List (BitVec 32)) (R : Mem 64 → Prop),
      ds.length = nvars.toNat ∧ ea.length = nvars.toNat ∧ eb.length = nvars.toNat ∧
      (array (t := i32) dstPtr ds ⋆
       (fun mR => Array32Reads mR aPtr ea ∧ Array32Reads mR bPtr eb ∧ R mR)) m ∧
      ∀ (rc : BitVec 64) (ds' : List (BitVec 32)) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → ds'.length = nvars.toNat →
        (rc = 1#64 →
          (∀ (i : Nat) (h1 : i < ea.length) (h2 : i < eb.length),
            (ea[i]'h1).toNat + (eb[i]'h2).toNat < 2 ^ 32) →
          ds'.map BitVec.toNat = mpolyExpAdd (ea.map BitVec.toNat) (eb.map BitVec.toNat) →
          (array (t := i32) dstPtr ds' ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 → (array (t := i32) dstPtr ds' ⋆ R) m' → Q (0#64, ()) m')

/-- Domain-conserving `Reads`-mode `fmpz_mpoly_set` contract (`A.nvars < 2 ^ 64`). -/
def fmpzMpolySetReadsDomSpec : Spec [i64, i64, i64] [i64] := fun (arena, res, a, ()) m Q _ =>
  ∃ (st : PoolState) (ar : ArenaState) (A : FmpzMpoly) (dRes : BitVec 64 → Prop)
    (R : Mem 64 → Prop),
    st.Wf ∧ ar.Wf ∧ A.nvars < 2 ^ 64 ∧
    (FlintArenaAt arena ar ⋆ WithDom (FmpzMpolySlot res) dRes ⋆
      (fun mR => FmpzMpolyReads st mR a A ∧ R mR)) m ∧
    ∀ (rc : BitVec 64) (ar' : ArenaState) (dRes' : BitVec 64 → Prop) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dRes dRes' →
      (rc = 1#64 → (FlintArenaAt arena ar' ⋆ WithDom (FmpzMpolyAt st res A) dRes' ⋆ R) m' →
        Q (1#64, ()) m') ∧
      (rc = 0#64 → (FlintArenaAt arena ar' ⋆ WithDom (FmpzMpolySlot res) dRes' ⋆ R) m' →
        Q (0#64, ()) m')

/-- `CaDeps.fmpzMpolySetReadsSpec` strengthened with `A.nvars < 2 ^ 64`. -/
def fmpzMpolySetReadsCaSpec : Spec [i64, i64, i64] [i64] := fun (arena, res, a, ()) m Q _ =>
  ∃ (st : PoolState) (ar : ArenaState) (A : FmpzMpoly) (R : Mem 64 → Prop),
    st.Wf ∧ ar.Wf ∧ A.nvars < 2 ^ 64 ∧ (FlintArenaAt arena ar ⋆ FmpzMpolySlot res ⋆
      (fun mR => FmpzMpolyReads st mR a A ∧ R mR)) m ∧
    ∀ (rc : BitVec 64) (ar' : ArenaState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → ar'.Wf → ar.Extends ar' →
      (rc = 1#64 → (FlintArenaAt arena ar' ⋆ FmpzMpolyAt st res A ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 → (FlintArenaAt arena ar' ⋆ FmpzMpolySlot res ⋆ R) m' → Q (0#64, ()) m')

/-- Domain-conserving `Reads`-mode `fmpz_mpoly_neg` contract (`A.nvars < 2 ^ 64`). -/
def fmpzMpolyNegReadsDomSpec : Spec [i64, i64, i64] [i64] := fun (ctx, res, a, ()) m Q _ =>
  ∃ (pool arena : BitVec 64) (st : PoolState) (ar : ArenaState) (A : FmpzMpoly)
    (dRes : BitVec 64 → Prop) (R : Mem 64 → Prop),
    st.Wf ∧ ar.Wf ∧ A.nvars < 2 ^ 64 ∧ (CaPolyCtxPtrs ctx pool arena st ar ⋆
     WithDom (if res = a then FmpzMpolyAt st res A else FmpzMpolySlot res) dRes ⋆
     (fun mR => (res ≠ a → FmpzMpolyReads st mR a A) ∧ R mR)) m ∧
    ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (dRes' : BitVec 64 → Prop)
      (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → CaPolyStep st st' ar ar' → ar.Conserves ar' dRes dRes' →
      (rc = 1#64 → (CaPolyCtxPtrs ctx pool arena st' ar' ⋆
        WithDom (FmpzMpolyAt st' res (mpolyNeg A)) dRes' ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 → (CaPolyCtxPtrs ctx pool arena st' ar' ⋆
        WithDom (FmpzMpolySlot res) dRes' ⋆ R) m' → Q (0#64, ()) m')

/-- `CaDeps.fmpzMpolyNegSpec` strengthened with `A.nvars < 2 ^ 64`. -/
def fmpzMpolyNegCaSpec : Spec [i64, i64, i64] [i64] := fun (ctx, res, a, ()) m Q _ =>
  ∃ (pool arena : BitVec 64) (st : PoolState) (ar : ArenaState) (A : FmpzMpoly)
    (R : Mem 64 → Prop),
    st.Wf ∧ ar.Wf ∧ A.nvars < 2 ^ 64 ∧ (CaPolyCtxPtrs ctx pool arena st ar ⋆
     (if res = a then FmpzMpolyAt st res A else FmpzMpolySlot res) ⋆
     (fun mR => (res ≠ a → FmpzMpolyReads st mR a A) ∧ R mR)) m ∧
    ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (resP : FmpzMpoly) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → CaPolyStep st st' ar ar' →
      (rc = 1#64 → resP.nvars = A.nvars → (∀ v, evalMpolyC resP v = caCNeg (evalMpolyC A v)) →
        (CaPolyCtxPtrs ctx pool arena st' ar' ⋆ FmpzMpolyAt st' res resP ⋆ R) m' →
          Q (1#64, ()) m') ∧
      (rc = 0#64 → (CaPolyCtxPtrs ctx pool arena st' ar' ⋆ FmpzMpolySlot res ⋆ R) m' →
        Q (0#64, ()) m')

/-- Domain-conserving `Reads`-mode `fmpz_mpoly_mul_term` contract (`optExpArrayAt` +
`Conserves`). -/
def fmpzMpolyMulTermReadsDomSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (ctx, res, a, cH, expPtr, ()) m Q _ =>
    ∃ (pool arena : BitVec 64) (st : PoolState) (ar : ArenaState) (A : FmpzMpoly) (zc : Int)
      (es : List (BitVec 32)) (dRes : BitVec 64 → Prop) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ A.nvars < 2 ^ 64 ∧ BigInt.Denotes st cH zc ∧ es.length = A.nvars ∧
      (CaPolyCtxPtrs ctx pool arena st ar ⋆ WithDom (FmpzMpolySlot res) dRes ⋆
       optExpArrayAt expPtr A.nvars es ⋆ (fun mR => FmpzMpolyReads st mR a A ∧ R mR)) m ∧
      let Res := mpolyMulTermSpec A zc (es.map BitVec.toNat)
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (dRes' : BitVec 64 → Prop)
        (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → CaPolyStep st st' ar ar' → ar.Conserves ar' dRes dRes' →
        (rc = 1#64 → (CaPolyCtxPtrs ctx pool arena st' ar' ⋆
          WithDom (FmpzMpolyAt st' res Res) dRes' ⋆ optExpArrayAt expPtr A.nvars es ⋆ R) m' →
          Q (1#64, ()) m') ∧
        (rc = 0#64 → (CaPolyCtxPtrs ctx pool arena st' ar' ⋆
          WithDom (FmpzMpolySlot res) dRes' ⋆ optExpArrayAt expPtr A.nvars es ⋆ R) m' →
          Q (0#64, ()) m')

end

public section

/-! ## 2. Pure `evalMpolyC` & `memSub` / `array_unique` / `FmpzMpolyReads` Toolkit -/

theorem evalMpolyC_canon (P : FmpzMpoly) (v : Nat → CComplex) :
    evalMpolyC (mpolyCanon P) v = evalMpolyC P v := by
  rw [evalMpolyC_eq, evalMpolyC_eq]; exact evalMpolyComplex_canon P v

theorem evalMpolyC_neg (P : FmpzMpoly) (v : Nat → CComplex) :
    evalMpolyC (mpolyNeg P) v = caCNeg (evalMpolyC P v) := by
  rw [evalMpolyC_eq, evalMpolyC_eq]; exact evalMpolyComplex_neg P v

theorem evalMpolyC_add (A B : FmpzMpoly) (v : Nat → CComplex) :
    evalMpolyC (mpolyAdd A B) v = CComplex.cAdd (evalMpolyC A v) (evalMpolyC B v) := by
  rw [evalMpolyC_eq, evalMpolyC_eq, evalMpolyC_eq]; exact evalMpolyComplex_add A B v

theorem evalMpolyC_sub (A B : FmpzMpoly) (v : Nat → CComplex) :
    evalMpolyC (mpolySub A B) v = CComplex.cSub (evalMpolyC A v) (evalMpolyC B v) := by
  rw [evalMpolyC_eq, evalMpolyC_eq, evalMpolyC_eq]; exact evalMpolyComplex_sub A B v

theorem evalMpolyC_mul {A B : FmpzMpoly}
    (hA : ∀ t ∈ A.terms, t.exp.length = A.nvars)
    (hB : ∀ t ∈ B.terms, t.exp.length = A.nvars) (v : Nat → CComplex) :
    evalMpolyC (mpolyMul A B) v = CComplex.cMul (evalMpolyC A v) (evalMpolyC B v) := by
  rw [evalMpolyC_eq, evalMpolyC_eq, evalMpolyC_eq]; exact evalMpolyComplex_mul hA hB v

theorem evalMpolyC_zero (nv : Nat) (v : Nat → CComplex) :
    evalMpolyC (mpolyZero nv) v = (0, 0) := rfl

theorem evalMpolyC_one (nv : Nat) (v : Nat → CComplex) :
    evalMpolyC (mpolyOne nv) v = (1, 0) := by
  rw [mpolyOne, evalMpolyC_const, Rat.intCast_one, CReal.ofRat_one]

private theorem evalMonomialCAux_add_len (v : Nat → CComplex) :
    ∀ (idx : Nat) (e1 e2 : MpolyExp), e1.length = e2.length →
      evalMonomialCAux v idx (mpolyExpAdd e1 e2) =
        CComplex.cMul (evalMonomialCAux v idx e1) (evalMonomialCAux v idx e2)
  | _, [], [], _ => (CComplex.one_cMul (1, 0)).symm
  | _, [], _ :: _, h => by simp at h
  | _, _ :: _, [], h => by simp at h
  | idx, a :: as, b :: bs, h => by
    simp only [List.length_cons, Nat.succ.injEq] at h
    simp only [mpolyExpAdd, evalMonomialCAux, caComplexPow_eq, CComplex.cPow_add,
      evalMonomialCAux_add_len v (idx + 1) as bs h]
    rw [CComplex.cMul_assoc, ← CComplex.cMul_assoc (CComplex.cPow (v idx) b),
      CComplex.cMul_comm (CComplex.cPow (v idx) b),
      CComplex.cMul_assoc (evalMonomialCAux v (idx + 1) as), ← CComplex.cMul_assoc]

theorem evalMpolyC_mulTerm {A : FmpzMpoly} {c : Int} {e : MpolyExp}
    (hA : ∀ t ∈ A.terms, t.exp.length = A.nvars) (he : e.length = A.nvars)
    (v : Nat → CComplex) :
    evalMpolyC (mpolyMulTermSpec A c e) v =
      CComplex.cMul (evalMpolyC A v)
        (CComplex.cMul (CReal.ofRat (c : Rat), 0) (evalMonomialCAux v 0 e)) := by
  unfold mpolyMulTermSpec
  rw [evalMpolyC_canon]
  have hfold : ∀ (ts : List MpolyTerm) (acc : CComplex),
      (∀ t ∈ ts, t.exp.length = A.nvars) →
      (ts.map fun t => (⟨t.coeff * c, mpolyExpAdd t.exp e⟩ : MpolyTerm)).foldl
        (fun a t => CComplex.cAdd a (CComplex.cMul (CReal.ofRat (t.coeff : Rat), 0)
          (evalMonomialCAux v 0 t.exp)))
        (CComplex.cMul acc (CComplex.cMul (CReal.ofRat (c : Rat), 0) (evalMonomialCAux v 0 e))) =
      CComplex.cMul
        (ts.foldl (fun a t => CComplex.cAdd a (CComplex.cMul (CReal.ofRat (t.coeff : Rat), 0)
          (evalMonomialCAux v 0 t.exp))) acc)
        (CComplex.cMul (CReal.ofRat (c : Rat), 0) (evalMonomialCAux v 0 e)) := by
    intro ts
    induction ts with
    | nil => intro _ _; rfl
    | cons t rest ih =>
      intro acc hts
      simp only [List.map_cons, List.foldl_cons]
      have htLen : t.exp.length = e.length :=
        (hts t (List.mem_cons_self ..)).trans he.symm
      have hterm :
          CComplex.cMul (CReal.ofRat ((t.coeff * c : Int) : Rat), 0)
            (evalMonomialCAux v 0 (mpolyExpAdd t.exp e)) =
          CComplex.cMul (CComplex.cMul (CReal.ofRat (t.coeff : Rat), 0)
            (evalMonomialCAux v 0 t.exp))
            (CComplex.cMul (CReal.ofRat (c : Rat), 0) (evalMonomialCAux v 0 e)) := by
        rw [Rat.intCast_mul, evalMonomialCAux_add_len v 0 t.exp e htLen]
        have hrat : (CReal.ofRat ((t.coeff : Rat) * (c : Rat)), (0 : CReal)) =
            CComplex.cMul (CReal.ofRat (t.coeff : Rat), 0) (CReal.ofRat (c : Rat), 0) :=
          CComplex.ofRat_mul (t.coeff : Rat) (c : Rat)
        rw [hrat, CComplex.cMul_assoc, ← CComplex.cMul_assoc (CReal.ofRat (c : Rat), 0),
          CComplex.cMul_comm (CReal.ofRat (c : Rat), 0),
          CComplex.cMul_assoc (evalMonomialCAux v 0 t.exp), ← CComplex.cMul_assoc]
      rw [hterm, ← CComplex.cAdd_cMul]
      exact ih _ (fun u hu => hts u (List.mem_cons_of_mem t hu))
  have h0 := hfold A.terms (0, 0) hA
  rw [zero_cMul_pair] at h0
  exact h0

theorem evalMpolyC_scale (c : Int) (P : FmpzMpoly) (v : Nat → CComplex) :
    evalMpolyC (mpolyScaleSpec c P) v =
      CComplex.cMul (CReal.ofRat (c : Rat), 0) (evalMpolyC P v) := by
  unfold mpolyScaleSpec
  rw [evalMpolyC_canon]
  have hfold : ∀ (ts : List MpolyTerm) (acc : CComplex),
      (ts.map fun t => (⟨c * t.coeff, t.exp⟩ : MpolyTerm)).foldl
        (fun a t => CComplex.cAdd a (CComplex.cMul (CReal.ofRat (t.coeff : Rat), 0)
          (evalMonomialCAux v 0 t.exp)))
        (CComplex.cMul (CReal.ofRat (c : Rat), 0) acc) =
      CComplex.cMul (CReal.ofRat (c : Rat), 0)
        (ts.foldl (fun a t => CComplex.cAdd a (CComplex.cMul (CReal.ofRat (t.coeff : Rat), 0)
          (evalMonomialCAux v 0 t.exp))) acc) := by
    intro ts
    induction ts with
    | nil => intro _; rfl
    | cons t rest ih =>
      intro acc
      simp only [List.map_cons, List.foldl_cons]
      have hterm :
          CComplex.cMul (CReal.ofRat ((c * t.coeff : Int) : Rat), 0)
            (evalMonomialCAux v 0 t.exp) =
          CComplex.cMul (CReal.ofRat (c : Rat), 0)
            (CComplex.cMul (CReal.ofRat (t.coeff : Rat), 0) (evalMonomialCAux v 0 t.exp)) := by
        rw [Rat.intCast_mul,
          show (CReal.ofRat ((c : Rat) * (t.coeff : Rat)), (0 : CReal)) =
            CComplex.cMul (CReal.ofRat (c : Rat), 0) (CReal.ofRat (t.coeff : Rat), 0) from
              CComplex.ofRat_mul (c : Rat) (t.coeff : Rat),
          CComplex.cMul_assoc]
      rw [hterm, ← CComplex.cMul_cAdd]
      exact ih _
  have h0 := hfold P.terms (0, 0)
  rw [show CComplex.cMul (CReal.ofRat (c : Rat), 0) (0, 0) = (0, 0) from CComplex.cMul_zero _] at h0
  exact h0

theorem cell_unique_mp {t : Ty} {p : BitVec 64} {v : Val t} {m1 m2 : Mem 64}
    (h1 : cell (t := t) p v m1) (h2 : cell (t := t) p v m2) : m1 = m2 :=
  h1.symm.trans h2

theorem array_unique_mp {t : Ty} : ∀ {p : BitVec 64} {ws : List (Val t)} {m1 m2 : Mem 64},
    array (t := t) p ws m1 → array (t := t) p ws m2 → m1 = m2
  | _, [], _, _, h1, h2 => (emp_iff.mp h1).trans (emp_iff.mp h2).symm
  | _, _ :: _, _, _, h1, h2 => by
    rcases sep_iff.mp h1 with ⟨a1, b1, rfl, _, ha1, hb1⟩
    rcases sep_iff.mp h2 with ⟨a2, b2, rfl, _, ha2, hb2⟩
    rw [cell_unique_mp ha1 ha2, array_unique_mp hb1 hb2]

theorem memSub_split {mSub m : Mem 64} (hsub : memSub mSub m) :
    ∃ mRest : Mem 64, m = mSub.union mRest ∧ mSub.inter mRest = ∅ := by
  let mRest : Mem 64 := m.filter (fun k _ => !(k ∈ mSub))
  refine ⟨mRest, ?_, ?_⟩
  · apply Std.ExtHashMap.ext_getElem?; intro k
    rw [union_eq, getElem?_union]
    cases hmS : mSub[k]? with
    | some v =>
      have hkIn : k ∈ mSub := Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by simp [hmS])
      have hmr : mRest[k]? = none := by simp [mRest, hkIn]
      rw [hmr]; exact (hsub k v hmS).trans (by simp [Option.or])
    | none =>
      have hkNot : ¬ (k ∈ mSub) := fun h => by
        have := Std.ExtHashMap.mem_iff_isSome_getElem?.mp h; simp [hmS] at this
      have hmr : mRest[k]? = m[k]? := by
        simp only [mRest, Std.ExtHashMap.getElem?_filter]
        have h : ∀ (x : UInt8) (h' : m[k]? = some x),
            (!decide (m.getKey k (Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by simp [h'])) ∈
              mSub)) = true := fun _ _ => by
          rw [Std.ExtHashMap.getKey_eq]; simp [hkNot]
        have hiff : ∀ x, (m[k]?.pfilter (fun _ h' =>
            !decide (m.getKey k (Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by simp [h'])) ∈
              mSub))) = some x ↔ m[k]? = some x := fun x => by
          rw [Option.pfilter_eq_some_iff]
          exact ⟨fun ⟨hx, _⟩ => hx, fun hx => ⟨hx, h x hx⟩⟩
        cases h1 : m[k]?.pfilter (fun _ h' =>
            !decide (m.getKey k (Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by simp [h'])) ∈
              mSub)) with
        | some v => exact ((hiff v).mp h1).symm
        | none =>
          cases h2 : m[k]? with
          | none => rfl
          | some v => exact absurd ((hiff v).mpr h2) (by rw [h1]; intro hc; cases hc)
      rw [hmr]; cases m[k]? <;> rfl
  · rw [Std.ExtHashMap.eq_empty_iff_forall_not_mem]; intro k hk
    rw [inter_eq, mem_inter_iff] at hk
    have h2 : k ∈ mRest := hk.2
    simp only [mRest, Std.ExtHashMap.mem_filter] at h2
    have h3 := h2.2
    dsimp only at h3
    rw [Std.ExtHashMap.getKey_eq] at h3
    simp [hk.1] at h3

theorem sep_merge_reads_frame {P1 P2 R Pred : Mem 64 → Prop} {m : Mem 64}
    (hMono : ∀ {m1 m2}, memSub m1 m2 → Pred m1 → Pred m2)
    (hm : (P1 ⋆ (P2 ⋆ (fun mR => Pred mR ∧ R mR))) m) :
    (P1 ⋆ (fun mR => Pred mR ∧ (P2 ⋆ R) mR)) m := by
  rcases sep_iff.mp hm with ⟨m1, m2R, hu1, hd1, h1, hm2R⟩
  rcases sep_iff.mp hm2R with ⟨m2, mR, hu2, hd2, h2, hPred, hR⟩
  refine sep_iff.mpr ⟨m1, m2R, hu1, hd1, h1, ?_, sep_iff.mpr ⟨m2, mR, hu2, hd2, h2, hR⟩⟩
  rw [← hu2]; exact hMono memSub_union_right hPred

theorem sep_focus_reads_array32 {P : Mem 64 → Prop} {mR0 m : Mem 64} {p : BitVec 64}
    {ws : List (BitVec 32)}
    (hArr : Array32Reads mR0 p ws) (hm : (P ⋆ Eq mR0) m) :
    ∃ mRest : Mem 64,
      (P ⋆ array (t := i32) p ws ⋆ Eq mRest) m ∧
      ∀ (P' : Mem 64 → Prop) (m' : Mem 64),
        (P' ⋆ array (t := i32) p ws ⋆ Eq mRest) m' → (P' ⋆ Eq mR0) m' := by
  rcases hArr with ⟨mSub, hsub, hAt⟩
  obtain ⟨mRest, huR, hdR⟩ := memSub_split hsub
  rcases sep_iff.mp hm with ⟨mP, mR, hu, hd, hP, rfl⟩
  have hm1 : (P ⋆ (array (t := i32) p ws ⋆ Eq mRest)) m :=
    sep_iff.mpr ⟨mP, mR0, hu, hd, hP, sep_iff.mpr ⟨mSub, mRest, huR.symm, hdR, hAt, rfl⟩⟩
  refine ⟨mRest, by framecalc using hm1, fun P' m' hm' => ?_⟩
  have hm'' : (P' ⋆ (array (t := i32) p ws ⋆ Eq mRest)) m' := by framecalc using hm'
  rcases sep_iff.mp hm'' with ⟨mP', mR', hu', hd', hP', hR'⟩
  rcases sep_iff.mp hR' with ⟨mSub', mRest', huR', _, hAt', rfl⟩
  have hSubEq : mSub' = mSub := array_unique_mp hAt' hAt
  subst hSubEq
  have hREq : mR' = mR0 := huR'.symm.trans huR.symm
  subst hREq
  exact sep_iff.mpr ⟨mP', mR', hu', hd', hP', rfl⟩

theorem array32Reads_load_idx {m : Mem 64} {a : BitVec 64} {xs : List (BitVec 32)} {i : BitVec 64}
    (hi : i.toNat < xs.length) (h : Array32Reads m a xs) :
    loadVal m i32 (a + i * 4#64) = some (xs[i.toNat]'hi) := by
  rcases h with ⟨mSub, hsub, hAt⟩
  have h1 : (array (t := i32) a xs ⋆ emp) mSub := by rw [sep_emp]; exact hAt
  exact loadVal_of_memSub hsub (array32_load_idx hi h1)

theorem array32Reads_of_sep_right {P : Mem 64 → Prop} {mR0 m : Mem 64} {a : BitVec 64}
    {xs : List (BitVec 32)} (h : Array32Reads mR0 a xs) (hm : (P ⋆ Eq mR0) m) :
    Array32Reads m a xs := by
  rcases sep_iff.mp hm with ⟨m1, m2, rfl, _, _, rfl⟩
  rcases h with ⟨mSub, hsub, hAt⟩
  exact ⟨mSub, memSub_trans hsub memSub_union_right, hAt⟩

theorem loadVal_of_sep_eq_right {P : Mem 64 → Prop} {mR0 m : Mem 64} {t : Ty} {p : BitVec 64}
    {v : Val t} (hld : loadVal mR0 t p = some v) (hm : (P ⋆ Eq mR0) m) :
    loadVal m t p = some v := by
  rcases sep_iff.mp hm with ⟨m1, m2, rfl, _, _, rfl⟩
  exact loadVal_of_memSub memSub_union_right hld

theorem fmpzMpolyReads_nvars_lt_of_ne_nil {st : PoolState} {mR : Mem 64} {p : BitVec 64}
    {P : FmpzMpoly} (hne : P.terms ≠ []) (h : FmpzMpolyReads st mR p P) :
    4 * P.nvars < 2 ^ 64 ∧ P.nvars < 2 ^ 64 := by
  rcases h with ⟨mSub, _, hAt⟩
  exact fmpzMpolyAt_nonempty_nvars_lt hne (by rw [sep_emp]; exact hAt)

theorem fmpzMpolyReads_unpack {st : PoolState} {mR : Mem 64} {p : BitVec 64} {P : FmpzMpoly}
    (h : FmpzMpolyReads st mR p P) :
    mpolyIsCanonical P ∧ mpolyExpsU32 P.terms ∧ P.terms.length < 2 ^ 56 ∧
    ∃ (cPtr ePtr : BitVec 64) (hs : List (BitVec 64)) (hlen : hs.length = P.terms.length),
      BigIntListDenotes st hs (P.terms.map (·.coeff)) ∧
      loadVal mR i64 p = some cPtr ∧
      loadVal mR i64 (p + 8#64) = some ePtr ∧
      loadVal mR i64 (p + 16#64) = some (BitVec.ofNat 64 P.terms.length) ∧
      loadVal mR i64 (p + 32#64) = some (BitVec.ofNat 64 P.nvars) ∧
      (∀ (i : BitVec 64) (hi : i.toNat < P.terms.length),
        loadVal mR i64 (cPtr + i * 8#64) = some (hs[i.toNat]'(by omega))) ∧
      (P.nvars < 2 ^ 64 → ∀ (i : BitVec 64) (hi : i.toNat < P.terms.length),
        Array32Reads mR (ePtr + i * BitVec.ofNat 64 P.nvars * 4#64)
          ((P.terms[i.toNat]'hi).exp.map (BitVec.ofNat 32))) := by
  rcases h with ⟨mSub, hsub, cPtr, ePtr, hs, cTail, eTail, hcan, hu32, hlen, hlt, het, hden, hmS⟩
  have hflat : (cell64 p cPtr ⋆ cell64 (p + 8#64) ePtr ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 P.terms.length) ⋆
      cell64 (p + 24#64) (BitVec.ofNat 64 (hs.length + cTail.length)) ⋆
      cell64 (p + 32#64) (BitVec.ofNat 64 P.nvars) ⋆
      array64 cPtr (hs ++ cTail) ⋆
      array (t := i32) ePtr (mpolyEncodeExps P.terms ++ eTail) ⋆ emp) mSub := by
    rw [sep_emp]; framecalc using hmS
  have hlenE : ∀ t ∈ P.terms, t.exp.length = P.nvars := fun t ht => (hcan.1 t ht).2
  have hesBytesLt : 4 * (mpolyEncodeExps P.terms ++ eTail).length < 2 ^ 64 :=
    array32_sep_cell64_lt (by framecalc using hflat :
      (cell64 p cPtr ⋆ array (t := i32) ePtr (mpolyEncodeExps P.terms ++ eTail) ⋆ _) mSub)
  have hesLen : (mpolyEncodeExps P.terms ++ eTail).length =
      (hs.length + cTail.length) * P.nvars := by
    rw [List.length_append, mpolyEncodeExps_length hlenE, het, hlen, Nat.add_mul]
  refine ⟨hcan, hu32, by omega, cPtr, ePtr, hs, hlen, hden,
    loadVal_of_memSub hsub (loadVal_cell64 (by framecalc using hflat)),
    loadVal_of_memSub hsub (loadVal_cell64 (by framecalc using hflat)),
    loadVal_of_memSub hsub (loadVal_cell64 (by framecalc using hflat)),
    loadVal_of_memSub hsub (loadVal_cell64 (by framecalc using hflat)),
    fun i hi => ?_, fun hnvLt i hi => ?_⟩
  · have hld := array64_load_idx_mp (m := mSub) (a := cPtr) (xs := hs ++ cTail) (i := i)
      (by rw [List.length_append, hlen]; omega) (by framecalc using hflat)
    rw [List.getElem_append_left (by omega)] at hld
    exact loadVal_of_memSub hsub hld
  · have hnvNat : (BitVec.ofNat 64 P.nvars).toNat = P.nvars := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnvLt]
    have hbound : (i.toNat + 1) * P.nvars ≤ (hs.length + cTail.length) * P.nvars :=
      Nat.mul_le_mul_right P.nvars (by omega)
    have hsum : i.toNat * P.nvars + P.nvars = (i.toNat + 1) * P.nvars := by
      rw [Nat.add_mul, Nat.one_mul]
    have hptr : ePtr + i * BitVec.ofNat 64 P.nvars * 4#64 =
        ePtr + BitVec.ofNat 64 (4 * (i.toNat * P.nvars)) := by
      congr 1; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_mul, BitVec.toNat_mul, hnvNat, show (4#64 : BitVec 64).toNat = 4 from rfl,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rw [hesLen] at hesBytesLt; omega),
        Nat.mod_eq_of_lt (by rw [hesLen] at hesBytesLt; omega),
        Nat.mod_eq_of_lt (by rw [hesLen] at hesBytesLt; omega), Nat.mul_comm]
    have hFoc := array32_slice_focus (a := ePtr) (xs := mpolyEncodeExps P.terms ++ eTail)
      (off := i.toNat * P.nvars) (len := P.nvars) (by rw [hesLen]; omega)
    have hmF := hflat; rw [hFoc] at hmF
    obtain ⟨mRow, hsRow, hAtRow⟩ := memSub_of_sep_left (by framecalc using hmF :
      (array (t := i32) (ePtr + BitVec.ofNat 64 (4 * (i.toNat * P.nvars)))
        (((mpolyEncodeExps P.terms ++ eTail).drop (i.toNat * P.nvars)).take P.nvars) ⋆ _) mSub)
    rw [mpolyEncodeExps_row hlenE i.toNat hi] at hAtRow
    rw [hptr]
    exact ⟨mRow, memSub_trans hsRow hsub, hAtRow⟩

/-! ## 3. Overlapping `Reads`-Mode WP Proofs for `mpoly_exp_cmp` & `mpoly_exp_add` -/

private theorem mpolyExpCmp_drop_step_r {ea eb : List (BitVec 32)} {v : Nat}
    (hla : v < ea.length) (hlb : v < eb.length) :
    mpolyExpCmp ((ea.map BitVec.toNat).drop v) ((eb.map BitVec.toNat).drop v) =
      if (ea[v]'hla).toNat < (eb[v]'hlb).toNat then .lt
      else if (eb[v]'hlb).toNat < (ea[v]'hla).toNat then .gt
      else mpolyExpCmp ((ea.map BitVec.toNat).drop (v + 1))
        ((eb.map BitVec.toNat).drop (v + 1)) := by
  have ha : v < (ea.map BitVec.toNat).length := by simp [hla]
  have hb : v < (eb.map BitVec.toNat).length := by simp [hlb]
  rw [List.drop_eq_getElem_cons ha, List.drop_eq_getElem_cons hb]
  simp only [mpolyExpCmp, List.getElem_map]

private theorem mpolyExpCmp_eq_of_forall_eq_r {ea eb : List (BitVec 32)}
    (hl : ea.length = eb.length) (hall : ∀ k, (hk : k < ea.length) → ea[k]'hk = eb[k]'(by omega)) :
    mpolyExpCmp (ea.map BitVec.toNat) (eb.map BitVec.toNat) = .eq := by
  have heq : ea = eb := List.ext_getElem hl (fun k h1 _ => hall k h1)
  rw [heq]; exact mpolyExpCmp_refl _

private theorem mpolyExpCmp_lt_of_prefix_r {ea eb : List (BitVec 32)} {v : Nat}
    (hla : v < ea.length) (hlb : v < eb.length)
    (hpref : ∀ k, (hk : k < v) → ea[k]'(by omega) = eb[k]'(by omega))
    (hlt : (ea[v]'hla).toNat < (eb[v]'hlb).toNat) :
    mpolyExpCmp (ea.map BitVec.toNat) (eb.map BitVec.toNat) = .lt := by
  suffices h : ∀ k, k ≤ v →
      mpolyExpCmp ((ea.map BitVec.toNat).drop (v - k)) ((eb.map BitVec.toNat).drop (v - k)) = .lt by
    simpa using h v (Nat.le_refl v)
  intro k; induction k with
  | zero =>
    intro _; simp only [Nat.sub_zero]; rw [mpolyExpCmp_drop_step_r hla hlb]; simp [hlt]
  | succ k ih =>
    intro hk
    have hstep : v - (k + 1) + 1 = v - k := by omega
    rw [mpolyExpCmp_drop_step_r (by omega) (by omega), hstep]
    have heq := hpref (v - (k + 1)) (by omega)
    simp [heq, ih (by omega)]

private theorem mpolyExpCmp_gt_of_prefix_r {ea eb : List (BitVec 32)} {v : Nat}
    (hla : v < ea.length) (hlb : v < eb.length)
    (hpref : ∀ k, (hk : k < v) → ea[k]'(by omega) = eb[k]'(by omega))
    (hgt : (eb[v]'hlb).toNat < (ea[v]'hla).toNat) :
    mpolyExpCmp (ea.map BitVec.toNat) (eb.map BitVec.toNat) = .gt := by
  suffices h : ∀ k, k ≤ v →
      mpolyExpCmp ((ea.map BitVec.toNat).drop (v - k)) ((eb.map BitVec.toNat).drop (v - k)) = .gt by
    simpa using h v (Nat.le_refl v)
  intro k; induction k with
  | zero =>
    intro _; simp only [Nat.sub_zero]
    rw [mpolyExpCmp_drop_step_r hla hlb]
    have hnot : ¬ (ea[v]'hla).toNat < (eb[v]'hlb).toNat := by omega
    simp [hnot, hgt]
  | succ k ih =>
    intro hk
    have hstep : v - (k + 1) + 1 = v - k := by omega
    rw [mpolyExpCmp_drop_step_r (by omega) (by omega), hstep]
    have heq := hpref (v - (k + 1)) (by omega)
    simp [heq, ih (by omega)]

private theorem mpolyExpAdd_getElem_r : ∀ {ea eb : List Nat} (_hla : ea.length = eb.length)
    (k : Nat) (hk : k < ea.length),
    (mpolyExpAdd ea eb)[k]'(by rw [mpolyExpAdd_length _ _ _hla]; exact hk) =
      ea[k]'hk + eb[k]'(by omega)
  | [], [], _, _, hk => absurd hk (Nat.not_lt_zero _)
  | _ :: _, _ :: _, _, 0, _ => rfl
  | _ :: _, _ :: _, hla, k + 1, hk =>
    mpolyExpAdd_getElem_r (by simp at hla; exact hla) k (Nat.lt_of_succ_lt_succ hk)

/-- Overlapping `Reads`-mode WP proof for `mpoly_exp_cmp`. -/
theorem mpoly_exp_cmp_reads_wp (Γ : Env) :
    ∀ xs m Q X, mpolyExpCmpReadsSpec xs m Q X → Func.wp Γ mpoly_exp_cmp.body xs m Q X := by
  rintro ⟨aPtr, bPtr, nvars, ⟨⟩⟩ m Q X ⟨ea, eb, hla, hlb, hRa, hRb, hQ⟩
  dsimp only [Func.wp, mpoly_exp_cmp, mpoly_exp_cmp_body]
  fwhile_vars (μ := fun v => nvars.toNat - v.toNat)
    (inv := fun v ml =>
      ml = m ∧ ∃ hvle : v.toNat ≤ nvars.toNat,
      ∀ k, (hk : k < v.toNat) → ea[k]'(by omega) = eb[k]'(by omega))
  · rintro ⟨rfl, hvle, hpref⟩
    fbranch hvlt hvge
    · have hlda : loadVal ml i32 (aPtr + v * 4#64) = some (ea[v.toNat]'(by omega)) :=
        array32Reads_load_idx (by omega) hRa
      have hldb : loadVal ml i32 (bPtr + v * 4#64) = some (eb[v.toNat]'(by omega)) :=
        array32Reads_load_idx (by omega) hRb
      wp_unfold; refine ⟨ea[v.toNat]'(by omega), hlda, eb[v.toNat]'(by omega), hldb, ?_⟩
      fbranch hlt hge1
      · have hcmp := mpolyExpCmp_lt_of_prefix_r (by omega) (by omega) hpref hlt
        rw [hcmp] at hQ; exact hQ
      · refine ⟨ea[v.toNat]'(by omega), hlda, eb[v.toNat]'(by omega), hldb, ?_⟩
        fbranch hgt hle1
        · have hcmp := mpolyExpCmp_gt_of_prefix_r (by omega) (by omega) hpref hgt
          rw [hcmp] at hQ; exact hQ
        · have hvEq : ea[v.toNat]'(by omega) = eb[v.toNat]'(by omega) :=
            BitVec.eq_of_toNat_eq (by omega)
          have hv1 : (v + 1#64).toNat = v.toNat + 1 := by
            rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by have := BitVec.isLt nvars; omega)]
          refine hBack (v + 1#64) ml (by omega) ⟨rfl, by omega, fun k hk => ?_⟩
          by_cases hkv : k < v.toNat
          · exact hpref k hkv
          · have hkeq : k = v.toNat := by omega
            subst hkeq; exact hvEq
    · have hvEq : v.toNat = nvars.toNat := by omega
      have hcmp := mpolyExpCmp_eq_of_forall_eq_r (by omega) (fun k hk => hpref k (by omega))
      rw [hcmp] at hQ; wp_unfold; exact hQ
  · wp_unfold; exact hJ 0#64 m ⟨rfl, Nat.zero_le _, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩

/-- Overlapping `Reads`-mode WP proof for `mpoly_exp_add`. -/
theorem mpoly_exp_add_reads_wp (Γ : Env) :
    ∀ xs m Q X, mpolyExpAddReadsSpec xs m Q X → Func.wp Γ mpoly_exp_add.body xs m Q X := by
  rintro ⟨dstPtr, aPtr, bPtr, nvars, ⟨⟩⟩ m Q X ⟨ds, ea, eb, R, hld, hla, hlb, hm, hQ⟩
  rcases sep_iff.mp hm with ⟨mDst, mR0, hu, hd, hDst, hRa, hRb, hR⟩
  have hm0 : (array (t := i32) dstPtr ds ⋆ Eq mR0) m :=
    sep_iff.mpr ⟨mDst, mR0, hu, hd, hDst, rfl⟩
  dsimp only [Func.wp, mpoly_exp_add, mpoly_exp_add_body]
  fwhile_vars (μ := fun v => nvars.toNat - v.toNat)
    (inv := fun v ml =>
      ∃ (dsL : List (BitVec 32)) (hvle : v.toNat ≤ nvars.toNat) (hdsLen : dsL.length = nvars.toNat),
        (∀ k, (hk : k < v.toNat) →
          (ea[k]'(by omega)).toNat + (eb[k]'(by omega)).toNat < 2 ^ 32 ∧
          (dsL[k]'(by omega)).toNat = (ea[k]'(by omega)).toNat + (eb[k]'(by omega)).toNat) ∧
        (array (t := i32) dstPtr dsL ⋆ Eq mR0) ml)
  · rintro ⟨dsL, hvle, hdsLen, hpref, hml⟩
    fbranch hvlt hvge
    · have hlda : loadVal ml i32 (aPtr + v * 4#64) = some (ea[v.toNat]'(by omega)) :=
        loadVal_of_sep_eq_right (array32Reads_load_idx (by omega) hRa) hml
      have hldb : loadVal ml i32 (bPtr + v * 4#64) = some (eb[v.toNat]'(by omega)) :=
        loadVal_of_sep_eq_right (array32Reads_load_idx (by omega) hRb) hml
      wp_unfold; refine ⟨ea[v.toNat]'(by omega), hlda, eb[v.toNat]'(by omega), hldb, ?_⟩
      let sa : BitVec 64 := (ea[v.toNat]'(by omega)).zeroExtend 64
      let sb : BitVec 64 := (eb[v.toNat]'(by omega)).zeroExtend 64
      have hsaNat : sa.toNat = (ea[v.toNat]'(by omega)).toNat := by
        have := BitVec.isLt (ea[v.toNat]'(by omega)); simp [sa]; omega
      have hsbNat : sb.toNat = (eb[v.toNat]'(by omega)).toNat := by
        have := BitVec.isLt (eb[v.toNat]'(by omega)); simp [sb]; omega
      have hsumNat : (sa + sb).toNat = (ea[v.toNat]'(by omega)).toNat +
          (eb[v.toNat]'(by omega)).toNat := by
        have h1 := BitVec.isLt (ea[v.toNat]'(by omega))
        have h2 := BitVec.isLt (eb[v.toNat]'(by omega))
        rw [BitVec.toNat_add, hsaNat, hsbNat, Nat.mod_eq_of_lt (by omega)]
      fbranch hovf hok
      · exact (hQ 0#64 dsL ml (Or.inl rfl) hdsLen).2 rfl
          (sep_mono_r (fun _ heq => heq ▸ hR) hml)
      · have hfit32 : (ea[v.toNat]'(by omega)).toNat + (eb[v.toNat]'(by omega)).toNat < 2 ^ 32 := by
          have : (sa + sb).toNat ≤ 0xFFFFFFFF := hok
          rw [hsumNat] at this; omega
        let s32 : BitVec 32 := (sa + sb).truncate 32
        have hs32Nat : s32.toNat = (ea[v.toNat]'(by omega)).toNat +
            (eb[v.toNat]'(by omega)).toNat := by
          rw [show s32.toNat = (sa + sb).toNat % 2 ^ 32 by simp [s32], hsumNat,
            Nat.mod_eq_of_lt hfit32]
        obtain ⟨hst, hml1⟩ := array32_store_idx (i := v) (v := s32) (by omega)
          (by framecalc using hml : (array (t := i32) dstPtr dsL ⋆ _) ml)
        have hv1 : (v + 1#64).toNat = v.toNat + 1 := by
          rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by have := BitVec.isLt nvars; omega)]
        refine ⟨hst, ?_⟩
        refine hBack (v + 1#64) _ (by omega) ⟨dsL.set v.toNat s32, by omega, by simp [hdsLen],
          fun k hk => ?_, by framecalc using hml1⟩
        by_cases hkv : k < v.toNat
        · have hne : v.toNat ≠ k := by omega
          simpa [List.getElem_set_ne hne] using hpref k hkv
        · have hkeq : k = v.toNat := by omega
          subst hkeq; simp [List.getElem_set_self, hfit32, hs32Nat]
    · have hvEq : v.toNat = nvars.toNat := by omega
      have hmap : dsL.map BitVec.toNat =
          mpolyExpAdd (ea.map BitVec.toNat) (eb.map BitVec.toNat) := by
        apply List.ext_getElem
        · rw [List.length_map, mpolyExpAdd_length _ _ (by simp [hla, hlb]), List.length_map,
            hdsLen, hla]
        · intro k h1 _
          have hkN : k < nvars.toNat := by simp [hdsLen] at h1; exact h1
          rw [List.getElem_map, mpolyExpAdd_getElem_r (by simp [hla, hlb]) k (by simp [hla]; omega),
            List.getElem_map, List.getElem_map]
          exact (hpref k (by omega)).2
      exact (hQ 1#64 dsL ml (Or.inr rfl) hdsLen).1 rfl
        (fun i _ _ => (hpref i (by omega)).1) hmap (sep_mono_r (fun _ heq => heq ▸ hR) hml)
  · wp_unfold; exact hJ 0#64 m ⟨ds, Nat.zero_le _, hld,
      fun _ hk => absurd hk (Nat.not_lt_zero _), hm0⟩

/-! ## 4. Direct `Spec.Le` Bridges (`one`, `sort_combine`, `is_one`) & `fit_length` WP -/

/-- Direct `Spec.Le` bridge from `fmpzMpolyOneSpec` to `CaDeps.fmpzMpolyOneSpec`. -/
theorem fmpzMpolyOne_le_ca : Spec.Le CaDeps.fmpzMpolyOneSpec fmpzMpolyOneSpec := by
  rintro ⟨arena, p, ⟨⟩⟩ m Q X ⟨st, ar, nv, R, hwfSt, hwfAr, hnvLt, hm, hQ⟩
  rcases sep_iff.mp hm with ⟨m1, mR, hu1, hd1, hm1, hR⟩
  rcases sep_iff.mp hm1 with ⟨mA, m0, hu2, hd2, hA, c, e, h0⟩
  have hBuf : FmpzMpolyBufAt p nv 0 [] [] m0 :=
    ⟨c, e, Nat.le_refl 0, by decide, by omega, by simp,
      by rw [array64_nil, array_nil]; framecalc using h0⟩
  have hmSl : (FlintArenaAt arena ar ⋆
      WithDom (FmpzMpolySlotCapNv p nv 0) (fun k => k ∈ m0) ⋆ R) m :=
    sep_iff.mpr ⟨m1, mR, hu1, hd1,
      sep_iff.mpr ⟨mA, m0, hu2, hd2, hA, ⟨⟨0, [], [], rfl, hBuf⟩, fun _ => Iff.rfl⟩⟩, hR⟩
  refine ⟨st, ar, nv, 0, fun k => k ∈ m0, R, hwfSt, hwfAr, hmSl, ?_⟩
  intro rc ar' al' dP' m' hrc hwfAr' hExtAr' _ _
  refine ⟨fun h1 hm' => ?_, fun h0 hm' => ?_⟩
  · have hAt := sep_mono (P' := FmpzMpolyAt st p ⟨nv, [⟨1, List.replicate nv 0⟩]⟩)
      (fun _ hw => fmpzMpolyAtCap_to_at hw.1)
      (by framecalc using hm' : (WithDom (FmpzMpolyAtCap st p (mpolyOne nv) al') dP' ⋆ _) m')
    exact (hQ rc ar' m' hrc hwfAr' hExtAr').1 h1 (by framecalc using hAt)
  · have hSl := sep_mono (P' := FmpzMpolySlot p)
      (fun _ hw => fmpzMpolySlotCap_to_slot (fmpzMpolySlotCapNv_to_slotCap hw.1))
      (by framecalc using hm' : (WithDom (FmpzMpolySlotCapNv p nv al') dP' ⋆ _) m')
    exact (hQ rc ar' m' hrc hwfAr' hExtAr').2 h0 (by framecalc using hSl)

/-- Direct `Spec.Le` bridge from `fmpzMpolySortCombineSpec` to `CaDeps.fmpzMpolySortCombineSpec`. -/
theorem fmpzMpolySortCombine_le_ca :
    Spec.Le CaDeps.fmpzMpolySortCombineSpec fmpzMpolySortCombineSpec := by
  rintro ⟨ctx, p, ⟨⟩⟩ m Q X ⟨pool, arena, st, ar, P, dP, R, hwfSt, hwfAr, hm, hQ⟩
  rcases sep_iff.mp (by framecalc using hm :
      (WithDom (CaDeps.FmpzMpolyRawAt st p P) dP ⋆
       (CaPolyCtxPtrs ctx pool arena st ar ⋆ R)) m)
    with ⟨mP, mRest, hu, hd, ⟨⟨cPtr, ePtr, hs, cTail, eTail, hlenE, hu32, hlen, hlt, het, hden,
      hmP⟩, hdom⟩, hRest⟩
  by_cases hal0 : hs.length + cTail.length = 0
  · have hhs0 : hs = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hct0 : cTail = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hts0 : P.terms = [] := List.eq_nil_of_length_eq_zero (by rw [← hlen, hhs0]; rfl)
    have het0 : eTail = [] := List.eq_nil_of_length_eq_zero (by rw [het, hct0]; simp)
    let P' : FmpzMpoly := ⟨P.nvars % 2 ^ 64, []⟩
    have hnvEqBv : BitVec.ofNat 64 P'.nvars = BitVec.ofNat 64 P.nvars := by
      apply BitVec.eq_of_toNat_eq; simp [P']
    have hRaw' : FmpzMpolyRawAtCap st p P' 0 mP := by
      refine ⟨cPtr, ePtr, [], [], [], (fun _ h => by cases h), (fun _ h => by cases h),
        Nat.mod_lt _ (by decide), rfl, rfl, by decide, by simp, trivial, ?_⟩
      rw [hhs0, hct0, hts0, het0] at hmP
      simpa [P', hnvEqBv, mpolyEncodeExps] using hmP
    have hm' : (MpolyCtxPtrs ctx pool arena st ar ⋆
        WithDom (FmpzMpolyRawAtCap st p P' 0) dP ⋆ R) m := by
      have h1 : (WithDom (FmpzMpolyRawAtCap st p P' 0) dP ⋆
          (CaPolyCtxPtrs ctx pool arena st ar ⋆ R)) m :=
        sep_iff.mpr ⟨mP, mRest, hu, hd, ⟨hRaw', hdom⟩, hRest⟩
      change (WithDom (FmpzMpolyRawAtCap st p P' 0) dP ⋆
        (MpolyCtxPtrs ctx pool arena st ar ⋆ R)) m at h1
      framecalc using h1
    refine ⟨pool, arena, st, ar, P', 0, dP, R, hwfSt, hwfAr, hm', ?_⟩
    intro rc st' m' hrc hwf' hExt'
    refine ⟨fun h1 hm1 => ?_, fun h0 hm1 => ?_⟩
    · have hAtP : (WithDom (FmpzMpolyAt st' p ⟨P.nvars, []⟩) dP ⋆
          (CaPolyCtxPtrs ctx pool arena st' ar ⋆ R)) m' := by
        have h2 : (WithDom (FmpzMpolyAtCap st' p (mpolyCanon P') 0) dP ⋆
            (CaPolyCtxPtrs ctx pool arena st' ar ⋆ R)) m' := by
          change (WithDom (FmpzMpolyAtCap st' p (mpolyCanon P') 0) dP ⋆
            (MpolyCtxPtrs ctx pool arena st' ar ⋆ R)) m'
          framecalc using hm1
        refine withDom_mono_pred (P' := FmpzMpolyAt st' p ⟨P.nvars, []⟩) (fun _ ha => ?_) h2
        rcases ha with ⟨_, c', e', hs', cT', eT', _, _, _, hlen', hal', _, het', _, hmA⟩
        have hhs'0 : hs' = [] := List.eq_nil_of_length_eq_zero (by omega)
        have hct'0 : cT' = [] := List.eq_nil_of_length_eq_zero (by omega)
        have het'0 : eT' = [] := List.eq_nil_of_length_eq_zero (by rw [het', hct'0]; simp)
        refine ⟨c', e', [], [], [], ⟨(fun _ h => by cases h), trivial⟩, (fun _ h => by cases h),
          rfl, by decide, by simp, trivial, ?_⟩
        rw [hhs'0, hct'0, het'0] at hmA
        simpa [mpolyCanon, P', hnvEqBv, mpolyEncodeExps] using hmA
      exact (hQ rc st' ar dP ⟨P.nvars, []⟩ m' hrc
        ⟨hwf', hExt', hwfAr, ArenaState.Extends.refl ar⟩ (ArenaState.Conserves.refl ar dP)).1 h1
        rfl (fun v => by rw [show P = ⟨P.nvars, []⟩ by cases P; simp at hts0; subst hts0; rfl])
        (by framecalc using hAtP)
    · have hSl : (WithDom (FmpzMpolySlot p) dP ⋆
          (CaPolyCtxPtrs ctx pool arena st' ar ⋆ R)) m' := by
        have h2 : (WithDom (FmpzMpolySlotCapNv p P'.nvars 0) dP ⋆
            (CaPolyCtxPtrs ctx pool arena st' ar ⋆ R)) m' := by
          change (WithDom (FmpzMpolySlotCapNv p P'.nvars 0) dP ⋆
            (MpolyCtxPtrs ctx pool arena st' ar ⋆ R)) m'
          framecalc using hm1
        exact withDom_mono_pred
          (fun _ h => fmpzMpolySlotCap_to_slot (fmpzMpolySlotCapNv_to_slotCap h)) h2
      exact (hQ rc st' ar dP P m' hrc
        ⟨hwf', hExt', hwfAr, ArenaState.Extends.refl ar⟩ (ArenaState.Conserves.refl ar dP)).2 h0
        (by framecalc using hSl)
  · have hbytesLt : 4 * (mpolyEncodeExps P.terms ++ eTail).length < 2 ^ 64 :=
      array32_sep_cell64_lt (by
        have h : (cell64 p cPtr ⋆ array (t := i32) ePtr (mpolyEncodeExps P.terms ++ eTail) ⋆
            (cell64 (p + 8#64) ePtr ⋆ cell64 (p + 16#64) (BitVec.ofNat 64 P.terms.length) ⋆
             cell64 (p + 24#64) (BitVec.ofNat 64 (hs.length + cTail.length)) ⋆
             cell64 (p + 32#64) (BitVec.ofNat 64 P.nvars) ⋆ array64 cPtr (hs ++ cTail))) mP := by
          framecalc using hmP
        exact h)
    have hesLen : (mpolyEncodeExps P.terms ++ eTail).length =
        (hs.length + cTail.length) * P.nvars := by
      rw [List.length_append, mpolyEncodeExps_length hlenE, het, hlen, Nat.add_mul]
    have hnvLt : P.nvars < 2 ^ 64 := by
      rw [hesLen] at hbytesLt
      have h1 : P.nvars ≤ (hs.length + cTail.length) * P.nvars := by
        calc P.nvars = 1 * P.nvars := (Nat.one_mul _).symm
          _ ≤ (hs.length + cTail.length) * P.nvars := Nat.mul_le_mul_right _ (by omega)
      omega
    have hRaw : FmpzMpolyRawAtCap st p P (hs.length + cTail.length) mP :=
      ⟨cPtr, ePtr, hs, cTail, eTail, hlenE, hu32, hnvLt, hlen, rfl, hlt, het, hden, hmP⟩
    have hm' : (MpolyCtxPtrs ctx pool arena st ar ⋆
        WithDom (FmpzMpolyRawAtCap st p P (hs.length + cTail.length)) dP ⋆ R) m := by
      have h1 : (WithDom (FmpzMpolyRawAtCap st p P (hs.length + cTail.length)) dP ⋆
          (CaPolyCtxPtrs ctx pool arena st ar ⋆ R)) m :=
        sep_iff.mpr ⟨mP, mRest, hu, hd, ⟨hRaw, hdom⟩, hRest⟩
      change (WithDom (FmpzMpolyRawAtCap st p P (hs.length + cTail.length)) dP ⋆
        (MpolyCtxPtrs ctx pool arena st ar ⋆ R)) m at h1
      framecalc using h1
    refine ⟨pool, arena, st, ar, P, hs.length + cTail.length, dP, R, hwfSt, hwfAr, hm', ?_⟩
    intro rc st' m' hrc hwf' hExt'
    refine ⟨fun h1 hm1 => ?_, fun h0 hm1 => ?_⟩
    · have hAt : (WithDom (FmpzMpolyAt st' p (mpolyCanon P)) dP ⋆
          (CaPolyCtxPtrs ctx pool arena st' ar ⋆ R)) m' := by
        have h2 : (WithDom (FmpzMpolyAtCap st' p (mpolyCanon P) (hs.length + cTail.length)) dP ⋆
            (CaPolyCtxPtrs ctx pool arena st' ar ⋆ R)) m' := by
          change (WithDom (FmpzMpolyAtCap st' p (mpolyCanon P) (hs.length + cTail.length)) dP ⋆
            (MpolyCtxPtrs ctx pool arena st' ar ⋆ R)) m'
          framecalc using hm1
        exact withDom_mono_pred (fun _ ha => fmpzMpolyAtCap_to_at ha) h2
      exact (hQ rc st' ar dP (mpolyCanon P) m' hrc
        ⟨hwf', hExt', hwfAr, ArenaState.Extends.refl ar⟩ (ArenaState.Conserves.refl ar dP)).1 h1
        rfl (evalMpolyC_canon P) (by framecalc using hAt)
    · have hSl : (WithDom (FmpzMpolySlot p) dP ⋆
          (CaPolyCtxPtrs ctx pool arena st' ar ⋆ R)) m' := by
        have h2 : (WithDom (FmpzMpolySlotCapNv p P.nvars (hs.length + cTail.length)) dP ⋆
            (CaPolyCtxPtrs ctx pool arena st' ar ⋆ R)) m' := by
          change (WithDom (FmpzMpolySlotCapNv p P.nvars (hs.length + cTail.length)) dP ⋆
            (MpolyCtxPtrs ctx pool arena st' ar ⋆ R)) m'
          framecalc using hm1
        exact withDom_mono_pred
          (fun _ h => fmpzMpolySlotCap_to_slot (fmpzMpolySlotCapNv_to_slotCap h)) h2
      exact (hQ rc st' ar dP P m' hrc
        ⟨hwf', hExt', hwfAr, ArenaState.Extends.refl ar⟩ (ArenaState.Conserves.refl ar dP)).2 h0
        (by framecalc using hSl)

/-- Direct `Spec.Le` bridge from `fmpzMpolyIsOneSpec` to `CaDeps.fmpzMpolyIsOneReadsSpec`. -/
theorem fmpzMpolyIsOne_le_ca : Spec.Le CaDeps.fmpzMpolyIsOneReadsSpec fmpzMpolyIsOneSpec := by
  rintro ⟨pool, p, ⟨⟩⟩ m Q X ⟨st, P, R, hwfSt, hm, hQ⟩
  rcases sep_iff.mp hm with ⟨mPool, mR, hu, hd, hPool, ⟨mSub, hsub, hAt⟩, _⟩
  obtain ⟨mExtra, huR, hdR⟩ := memSub_split hsub
  have hm1 : (BiPool.At pool st ⋆ (FmpzMpolyAt st p P ⋆ Eq mExtra)) m :=
    sep_iff.mpr ⟨mPool, mR, hu, hd, hPool, sep_iff.mpr ⟨mSub, mExtra, huR.symm, hdR, hAt, rfl⟩⟩
  refine ⟨st, P, Eq mExtra, hwfSt, by framecalc using hm1, ?_⟩
  have hiff : P = mpolyOne P.nvars ↔ P.terms = [⟨1, List.replicate P.nvars 0⟩] := by
    cases P; simp [mpolyOne]
  by_cases h1 : P.terms = [⟨1, List.replicate P.nvars 0⟩]
  · simp only [h1, ↓reduceIte] at hQ
    rw [ite_eq_left_iff.mpr (fun h => absurd (hiff.mpr h1) h)]; exact hQ
  · simp only [h1, ↓reduceIte] at hQ
    rw [ite_eq_right_iff.mpr (fun h => False.elim (h1 (hiff.mp h)))]; exact hQ

/-- Calcium-dependency WP proof for `fmpz_mpoly_is_one` (`Reads` mode). -/
theorem fmpz_mpoly_is_one_ca_wp (Γ : Env)
    (hCmp : Γ.Has "bi_cmp" biCmpSpec)
    (hExpZero : Γ.Has "mpoly_exp_is_zero" mpolyExpIsZeroSpec) :
    ∀ xs m Q X, CaDeps.fmpzMpolyIsOneReadsSpec xs m Q X →
      Func.wp Γ fmpz_mpoly_is_one.body xs m Q X :=
  fun xs m Q X h => fmpz_mpoly_is_one_wp Γ hCmp hExpZero xs m Q X (fmpzMpolyIsOne_le_ca xs m Q X h)

/-! ## 5. `fmpz_mpoly_equal`, `fmpz_mpoly_set`, `fmpz_mpoly_neg`, & `fmpz_mpoly_mul_term` -/

/-- Calcium-dependency WP proof for `fmpz_mpoly_equal` (`Reads` mode, arbitrary overlap). -/
theorem fmpz_mpoly_equal_ca_wp (Γ : Env)
    (hCmp : Γ.Has "bi_cmp" biCmpSpec)
    (hExpCmp : Γ.Has "mpoly_exp_cmp" mpolyExpCmpReadsSpec) :
    ∀ xs m Q X, CaDeps.fmpzMpolyEqualReadsSpec xs m Q X →
      Func.wp Γ fmpz_mpoly_equal.body xs m Q X := by
  rintro ⟨pool, aPtr, bPtr, ⟨⟩⟩ m Q X ⟨st, A, B, R, hwfSt, hnvALt, hnvBLt, hm, hQ⟩
  rcases sep_iff.mp hm with ⟨mPool, mR0, hu, hd, hPool, hRa, hRb, hR⟩
  have hmEq : (BiPool.At pool st ⋆ Eq mR0) m := sep_iff.mpr ⟨mPool, mR0, hu, hd, hPool, rfl⟩
  obtain ⟨hcanA, hu32A, hlenALt, cA, eA, hsA, hlenA, hdenA, hldCA0, hldEA0, hldLA0, hldNvA0,
    hldAi0, hrowA0⟩ := fmpzMpolyReads_unpack hRa
  obtain ⟨hcanB, hu32B, hlenBLt, cB, eB, hsB, hlenB, hdenB, hldCB0, hldEB0, hldLB0, hldNvB0,
    hldBi0, hrowB0⟩ := fmpzMpolyReads_unpack hRb
  have hnvANat : (BitVec.ofNat 64 A.nvars).toNat = A.nvars := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnvALt]
  have hnvBNat : (BitVec.ofNat 64 B.nvars).toNat = B.nvars := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnvBLt]
  have hlenANat : (BitVec.ofNat 64 A.terms.length).toNat = A.terms.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlenBNat : (BitVec.ofNat 64 B.terms.length).toNat = B.terms.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hldNvA := loadVal_of_sep_eq_right hldNvA0 hmEq
  have hldNvB := loadVal_of_sep_eq_right hldNvB0 hmEq
  have hldLenA := loadVal_of_sep_eq_right hldLA0 hmEq
  have hldLenB := loadVal_of_sep_eq_right hldLB0 hmEq
  dsimp only [Func.wp, fmpz_mpoly_equal, fmpz_mpoly_equal_body]
  wp_unfold; refine ⟨BitVec.ofNat 64 A.nvars, hldNvA, BitVec.ofNat 64 B.nvars, hldNvB, ?_⟩
  fbranch hnvNe hnvEq
  · have hne : A ≠ B := fun h => hnvNe (by rw [h])
    rw [ite_eq_right_iff.mpr (fun h => absurd h hne)] at hQ; exact hQ
  · have hnvAB : A.nvars = B.nvars := by
      have := congrArg BitVec.toNat hnvEq; rw [hnvANat, hnvBNat] at this; exact this
    refine ⟨BitVec.ofNat 64 A.terms.length, hldLenA, BitVec.ofNat 64 B.terms.length, hldLenB, ?_⟩
    fbranch hlenNe hlenEq
    · have hne : A ≠ B := fun h => hlenNe (by rw [h])
      rw [ite_eq_right_iff.mpr (fun h => absurd h hne)] at hQ; exact hQ
    · have hlenAB : A.terms.length = B.terms.length := by
        have := congrArg BitVec.toNat hlenEq; rw [hlenANat, hlenBNat] at this; exact this
      refine ⟨BitVec.ofNat 64 A.nvars, hldNvA, ?_⟩
      fwhile_vars (μ := fun i => A.terms.length - i.toNat)
        (inv := fun i ml =>
          ml = m ∧ ∃ hile : i.toNat ≤ A.terms.length,
          ∀ k, (hk : k < i.toNat) → A.terms[k]'(by omega) = B.terms[k]'(by omega))
      · rintro ⟨hmlEq, hile, hpref⟩
        rcases hmlEq.symm with rfl
        wp_unfold; refine ⟨BitVec.ofNat 64 A.terms.length, hldLenA, ?_⟩
        fbranch hilt hige
        · rw [hlenANat] at hilt
          have hldCA := loadVal_of_sep_eq_right hldCA0 hmEq
          have hldCB := loadVal_of_sep_eq_right hldCB0 hmEq
          have hldAi := loadVal_of_sep_eq_right (hldAi0 i hilt) hmEq
          have hldBi := loadVal_of_sep_eq_right (hldBi0 i (by omega)) hmEq
          have hdAi : BigInt.Denotes st (hsA[i.toNat]'(by omega))
              (A.terms[i.toNat]'hilt).coeff := by
            have h := BigIntListDenotes.getElem hdenA i.toNat (by omega) (by simp [hilt])
            simpa [List.getElem_map] using h
          have hdBi : BigInt.Denotes st (hsB[i.toNat]'(by omega))
              (B.terms[i.toNat]'(by omega)).coeff := by
            have h := BigIntListDenotes.getElem hdenB i.toNat (by omega) (by simp; omega)
            simpa [List.getElem_map] using h
          refine ⟨cA, hldCA, hsA[i.toNat]'(by omega), hldAi,
            cB, hldCB, hsB[i.toNat]'(by omega), hldBi, ?_⟩
          refine wp_call_spec hCmp ?_; dsimp only [vals, Arg.val]
          refine ⟨st, (A.terms[i.toNat]'hilt).coeff, (B.terms[i.toNat]'(by omega)).coeff, Eq mR0,
            hwfSt, hdAi, hdBi, hmEq, ?_⟩
          fbranch hcmpNe hcmpEq
          · have hcNe : (A.terms[i.toNat]'hilt).coeff ≠ (B.terms[i.toNat]'(by omega)).coeff :=
              fun h => hcmpNe ((cmpInt64_eq_zero_iff_kit _ _).mpr h)
            have hABne : A ≠ B := fun h => hcNe (by subst h; rfl)
            rw [ite_eq_right_iff.mpr (fun h => absurd h hABne)] at hQ; exact hQ
          · have hcEq : (A.terms[i.toNat]'hilt).coeff = (B.terms[i.toNat]'(by omega)).coeff :=
              (cmpInt64_eq_zero_iff_kit _ _).mp hcmpEq
            have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
              rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                Nat.mod_eq_of_lt (by omega)]
            refine wp_join0 (fun ml' =>
                  ml' = m ∧ A.terms[i.toNat]'hilt = B.terms[i.toNat]'(by omega))
              (fun _ ml' ⟨hmlEq, htEq⟩ => by
                rw [hmlEq]; simp only [Blocks.get]; wp_unfold
                refine hBack (i + 1#64) m (by omega) ⟨rfl, by omega, fun k hk => ?_⟩
                by_cases hki : k < i.toNat
                · exact hpref k hki
                · have hkeq : k = i.toNat := by omega
                  subst hkeq; exact htEq)
              (fun J1 hJ1 => ?_)
            fbranch hnvPos hnvZero
            · have hldEA := loadVal_of_sep_eq_right hldEA0 hmEq
              have hldEB := loadVal_of_sep_eq_right hldEB0 hmEq
              have hRowA := array32Reads_of_sep_right (hrowA0 hnvALt i hilt) hmEq
              have hRowB := array32Reads_of_sep_right (hrowB0 hnvBLt i (by omega)) hmEq
              rw [← hnvAB] at hRowB
              have hdecA : ((A.terms[i.toNat]'hilt).exp.map (BitVec.ofNat 32)).map BitVec.toNat =
                  (A.terms[i.toNat]'hilt).exp :=
                bv32_map_ofNat_toNat (hu32A _ (List.getElem_mem hilt))
              have hdecB : ((B.terms[i.toNat]'(by omega)).exp.map (BitVec.ofNat 32)).map
                  BitVec.toNat = (B.terms[i.toNat]'(by omega)).exp :=
                bv32_map_ofNat_toNat (hu32B _ (List.getElem_mem (by omega)))
              refine ⟨eA, hldEA, eB, hldEB, ?_⟩
              wp_unfold; refine wp_call_spec hExpCmp ?_; dsimp only [vals, Arg.val]
              refine ⟨(A.terms[i.toNat]'hilt).exp.map (BitVec.ofNat 32),
                (B.terms[i.toNat]'(by omega)).exp.map (BitVec.ofNat 32),
                by rw [List.length_map, (hcanA.1 _ (List.getElem_mem hilt)).2, hnvANat],
                by rw [List.length_map, (hcanB.1 _ (List.getElem_mem (by omega))).2, ← hnvAB,
                  hnvANat], hRowA, hRowB, ?_⟩
              rw [hdecA, hdecB]
              fbranch hecmpNe hecmpEq
              · have hexpNe : (A.terms[i.toNat]'hilt).exp ≠ (B.terms[i.toNat]'(by omega)).exp := by
                  intro heq; apply hecmpNe; rw [heq, mpolyExpCmp_refl]; rfl
                have hABne : A ≠ B := fun h => hexpNe (by subst h; rfl)
                rw [ite_eq_right_iff.mpr (fun h => absurd h hABne)] at hQ; exact hQ
              · have hexpEq : (A.terms[i.toNat]'hilt).exp = (B.terms[i.toNat]'(by omega)).exp := by
                  apply (mpolyExpCmp_eq_iff _ _).mp
                  cases hord :
                    mpolyExpCmp (A.terms[i.toNat]'hilt).exp (B.terms[i.toNat]'(by omega)).exp with
                  | eq => rfl
                  | lt => rw [hord] at hecmpEq; cases hecmpEq
                  | gt => rw [hord] at hecmpEq; cases hecmpEq
                have htEq : A.terms[i.toNat]'hilt = B.terms[i.toNat]'(by omega) := by
                  cases h1 : A.terms[i.toNat]'hilt; cases h2 : B.terms[i.toNat]'(by omega)
                  rw [h1, h2] at hcEq hexpEq; dsimp only at hcEq hexpEq
                  subst hcEq; subst hexpEq; rfl
                exact hJ1 m ⟨rfl, htEq⟩
            · have hnvEq0 : A.nvars = 0 := by
                have : (BitVec.ofNat 64 A.nvars).toNat = 0 := by simpa using hnvZero
                rw [hnvANat] at this; exact this
              have hexpA0 : (A.terms[i.toNat]'hilt).exp = [] :=
                List.eq_nil_of_length_eq_zero ((hcanA.1 _ (List.getElem_mem hilt)).2.trans hnvEq0)
              have hexpB0 : (B.terms[i.toNat]'(by omega)).exp = [] :=
                List.eq_nil_of_length_eq_zero
                  ((hcanB.1 _ (List.getElem_mem (by omega))).2.trans (hnvAB.symm.trans hnvEq0))
              have htEq : A.terms[i.toNat]'hilt = B.terms[i.toNat]'(by omega) := by
                cases h1 : A.terms[i.toNat]'hilt; cases h2 : B.terms[i.toNat]'(by omega)
                rw [h1] at hexpA0; rw [h2] at hexpB0; rw [h1, h2] at hcEq
                dsimp only at hcEq hexpA0 hexpB0; subst hcEq; subst hexpA0; subst hexpB0; rfl
              exact hJ1 m ⟨rfl, htEq⟩
        · rw [hlenANat] at hige
          have htsEq : A.terms = B.terms :=
            List.ext_getElem hlenAB (fun k h1 _ => hpref k (by omega))
          have hAB : A = B := by
            cases A; cases B; dsimp only at hnvAB htsEq; subst hnvAB; subst htsEq; rfl
          rw [ite_eq_left_iff.mpr (fun h => absurd hAB h)] at hQ; exact hQ
      · wp_unfold; exact hJ 0#64 m ⟨rfl, Nat.zero_le _, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩

private theorem slot_ne_reads_mp {st : PoolState} {resPtr aPtr : BitVec 64} {A : FmpzMpoly}
    {mR0 : Mem 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hRa : FmpzMpolyReads st mR0 aPtr A)
    (hm : (FmpzMpolySlot resPtr ⋆ Eq mR0 ⋆ R) m) : resPtr ≠ aPtr := by
  intro heq; subst heq
  rcases hRa with ⟨mSub, hsub, cA, _, _, _, _, _, _, _, _, _, _, hAtA⟩
  rcases sep_iff.mp (by framecalc using hm : (FmpzMpolySlot resPtr ⋆ (Eq mR0 ⋆ R)) m)
    with ⟨mRes, mRest, _, hd, ⟨_, cR, _, _, _, _, _, _, _, _, _, hRes⟩, hmRest⟩
  rcases sep_iff.mp hmRest with ⟨_, mR', hu', _, rfl, _⟩
  have h1 : resPtr ∈ mRes := by
    rcases sep_iff.mp (by framecalc using hRes : (cell64 resPtr cR ⋆ _) mRes)
      with ⟨mc, _, huc, _, hc, _⟩
    rw [← huc, union_eq, mem_union_iff]; left
    rw [← hc, mem_At_iff]; exact ⟨0, by simp [Int.toBytes_length], by simp⟩
  have h2 : resPtr ∈ mSub := by
    rcases sep_iff.mp (by framecalc using hAtA : (cell64 resPtr cA ⋆ _) mSub)
      with ⟨mc, _, huc, _, hc, _⟩
    rw [← huc, union_eq, mem_union_iff]; left
    rw [← hc, mem_At_iff]; exact ⟨0, by simp [Int.toBytes_length], by simp⟩
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (Std.ExtHashMap.mem_iff_isSome_getElem?.mp h2)
  have h3 : resPtr ∈ mR0 :=
    Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hsub resPtr v hv]; rfl)
  have h4 : resPtr ∈ mRest := by rw [← hu', union_eq, mem_union_iff]; exact Or.inl h3
  exact Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hd resPtr
    (by rw [inter_eq, mem_inter_iff]; exact ⟨h1, h4⟩)

private theorem fmpzMpolySlot_withDom_to_cap_b {p : BitVec 64} {d : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpzMpolySlot p) d ⋆ R) m) :
    ∃ al, (WithDom (FmpzMpolySlotCap p al) d ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨⟨al, hSl⟩, hdom⟩, hR⟩
  exact ⟨al, sep_iff.mpr ⟨m1, m2, hu, hd, ⟨hSl, hdom⟩, hR⟩⟩

private theorem fmpzMpolySlotCap_withDom_to_nv_b {p : BitVec 64} {al : Nat} {d : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpzMpolySlotCap p al) d ⋆ R) m) :
    ∃ nv, (WithDom (FmpzMpolySlotCapNv p nv al) d ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨hSl, hdom⟩, hR⟩
  obtain ⟨nv, hNv⟩ := fmpzMpolySlotCap_to_nv hSl
  exact ⟨nv, sep_iff.mpr ⟨m1, m2, hu, hd, ⟨hNv, hdom⟩, hR⟩⟩

private theorem slotCapNv_zero_to_bufAt_wd {p : BitVec 64} {nv : Nat} {d : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64} (hnvLt : nv < 2 ^ 64)
    (hm : (WithDom (FmpzMpolySlotCapNv p nv 0) d ⋆ R) m) :
    (WithDom (FmpzMpolyBufAt p nv 0 [] []) d ⋆ R) m := by
  refine withDom_mono_pred (fun _ ⟨n0, cs0, es0, hcs0, c1, e1, hn0, _, _, hes0, hmB⟩ => ?_) hm
  have hcsNil : cs0 = [] := List.eq_nil_of_length_eq_zero hcs0
  have hn00 : n0 = 0 := by rw [hcsNil] at hn0; simp at hn0; exact hn0
  have hesNil : es0 = [] := List.eq_nil_of_length_eq_zero (by rw [hcsNil] at hes0; simpa using hes0)
  subst hcsNil; subst hn00; subst hesNil
  exact ⟨c1, e1, Nat.le_refl 0, by decide, hnvLt, by simp, hmB⟩

private theorem slotCapNv_to_bufAt_wd {p : BitVec 64} {nv al : Nat} {d : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpzMpolySlotCapNv p nv al) d ⋆ R) m) :
    ∃ n0 cs0 es0, (WithDom (FmpzMpolyBufAt p nv n0 cs0 es0) d ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨⟨n0, cs0, es0, _, hb0⟩, hdom⟩, hR⟩
  exact ⟨n0, cs0, es0, sep_iff.mpr ⟨m1, m2, hu, hd, ⟨hb0, hdom⟩, hR⟩⟩

private theorem list_take_set_of_le_b {α : Type} {xs : List α} {n i : Nat} {v : α} (hle : n ≤ i) :
    (xs.set i v).take n = xs.take n := by
  apply List.ext_getElem (by simp)
  intro k hk1 _
  simp only [List.length_take, List.length_set] at hk1
  simp [List.getElem_set_ne (by omega : i ≠ k)]

/-- Domain-conserving `Reads`-mode WP proof for `fmpz_mpoly_set` (`A.nvars < 2 ^ 64`). -/
theorem fmpz_mpoly_set_reads_dom_wp (Γ : Env)
    (hFit : Γ.Has "fmpz_mpoly_fit_length" fmpzMpolyFitLengthSpec)
    (hExpCopy : Γ.Has "mpoly_exp_copy" mpolyExpCopyDisjSpec) :
    ∀ xs m Q X, fmpzMpolySetReadsDomSpec xs m Q X →
      Func.wp Γ fmpz_mpoly_set.body xs m Q X := by
  rintro ⟨arena, resPtr, aPtr, ⟨⟩⟩ m Q X ⟨st, ar, A, dRes, R, hwfSt, hwfAr, hnvALt, hm, hQ⟩
  rcases sep_iff.mp hm with ⟨mMut, mR0, hu0, hd0, hmMut, ⟨hRa, hR⟩⟩
  have hmEq : (FlintArenaAt arena ar ⋆ WithDom (FmpzMpolySlot resPtr) dRes ⋆ Eq mR0) m := by
    have h1 : ((FlintArenaAt arena ar ⋆ WithDom (FmpzMpolySlot resPtr) dRes) ⋆ Eq mR0) m :=
      sep_iff.mpr ⟨mMut, mR0, hu0, hd0, hmMut, rfl⟩
    framecalc using h1
  have hNePtr : resPtr ≠ aPtr := slot_ne_reads_mp (m := m) hRa
    (by have h : (FmpzMpolySlot resPtr ⋆ (FlintArenaAt arena ar ⋆ Eq mR0)) m :=
          sep_mono (P' := FmpzMpolySlot resPtr) (fun _ hw => hw.1)
            (by framecalc using hmEq : (WithDom (FmpzMpolySlot resPtr) dRes ⋆
              (FlintArenaAt arena ar ⋆ Eq mR0)) m)
        framecalc using h)
  obtain ⟨hcanA, hu32A, hlenALt, cA, eA, hsA, hlenA, hdenA, hldCA0, hldEA0, hldLA0, hldNvA0,
    hldAi0, hrowA0⟩ := fmpzMpolyReads_unpack hRa
  have hlenEA : ∀ t ∈ A.terms, t.exp.length = A.nvars := fun t ht => (hcanA.1 t ht).2
  have hnvANat : (BitVec.ofNat 64 A.nvars).toNat = A.nvars := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnvALt]
  have hlenANat : (BitVec.ofNat 64 A.terms.length).toNat = A.terms.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨alRes, hmCap⟩ := fmpzMpolySlot_withDom_to_cap_b
    (by framecalc using hmEq : (WithDom (FmpzMpolySlot resPtr) dRes ⋆ _) m)
  obtain ⟨nvRes, hmNv⟩ := fmpzMpolySlotCap_withDom_to_nv_b hmCap
  obtain ⟨hnvRLt, hldNvR, hSameR, hDiffR⟩ := fmpzMpolySlotCapNv_align_nvars hwfAr hnvALt
    (by framecalc using hmNv :
      (FlintArenaAt arena ar ⋆ WithDom (FmpzMpolySlotCapNv resPtr nvRes alRes) dRes ⋆ Eq mR0) m)
  have hnvRNat : (BitVec.ofNat 64 nvRes).toNat = nvRes := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnvRLt]
  have hldNvA := loadVal_of_sep_eq_right (m := m) hldNvA0 (by framecalc using hmEq)
  dsimp only [Func.wp, fmpz_mpoly_set, fmpz_mpoly_set_body]
  fbranch hEqPtr hNePtr'
  · exact absurd hEqPtr hNePtr
  · refine ⟨BitVec.ofNat 64 A.nvars, hldNvA, ?_⟩
    refine wp_join0 (fun m1 =>
      ∃ (ar1 : ArenaState) (n1 : Nat) (cs1 : List (BitVec 64)) (es1 : List (BitVec 32))
        (dRes1 : BitVec 64 → Prop),
        ar1.Wf ∧ ar.Extends ar1 ∧ ar.Conserves ar1 dRes dRes1 ∧
        (FlintArenaAt arena ar1 ⋆
         WithDom (FmpzMpolyBufAt resPtr A.nvars n1 cs1 es1) dRes1 ⋆ Eq mR0) m1)
      (fun _ m1 hInv1 => ?_) (fun J1 hJ1 => ?_)
    · rcases hInv1 with ⟨ar1, n1, cs1, es1, dRes1, hwf1, hExt1, hCons1, hm1⟩
      simp only [Blocks.get]; wp_unfold
      have hldLenA := loadVal_of_sep_eq_right (m := m1) hldLA0 (by framecalc using hm1)
      refine ⟨BitVec.ofNat 64 A.terms.length, hldLenA, ?_⟩
      fbranch hLenZ hLenNz
      · have hAZ : A.terms = [] := by
          have := congrArg BitVec.toNat hLenZ; rw [hlenANat] at this
          exact List.eq_nil_of_length_eq_zero (by simpa using this)
        obtain ⟨cR1, eR1, _, hcs1Lt, _, hes1Len, _, hDR1, hflatR1⟩ :=
          fmpzMpolyBufAt_withDom_unpack (by framecalc using hm1 :
            (WithDom (FmpzMpolyBufAt resPtr A.nvars n1 cs1 es1) dRes1 ⋆ _) m1)
        obtain ⟨hstL, hm2⟩ := store_cell64 (m := m1) 0#64
          (by framecalc using hflatR1 : (cell64 (resPtr + 16#64) (BitVec.ofNat 64 n1) ⋆ _) m1)
        have hpack : (WithDom (FmpzMpolyAtCap st resPtr A cs1.length) dRes1 ⋆
            (FlintArenaAt arena ar1 ⋆ Eq mR0))
            (storeMem m1 i64 (resPtr + 16#64) 0#64) :=
          fmpzMpolyAtCap_withDom_pack (p := resPtr) (cPtr := cR1) (ePtr := eR1)
            (hs := []) (cTail := cs1) (eTail := es1) hcanA hu32A hnvALt (by simp [hAZ])
            (by simp) hcs1Lt hes1Len (by simp [hAZ, BigIntListDenotes])
            (by intro k; rw [hDR1 k, hes1Len])
            (by simp only [hAZ, List.length_nil, List.nil_append, mpolyEncodeExps_nil];
                framecalc using hm2)
        have hAt := withDom_mono_pred (fun _ ha => fmpzMpolyAtCap_to_at ha) hpack
        have hmPost : (FlintArenaAt arena ar1 ⋆ WithDom (FmpzMpolyAt st resPtr A) dRes1 ⋆ R)
            (storeMem m1 i64 (resPtr + 16#64) 0#64) := by
          have h := sep_mono_r (fun _ heq => heq ▸ hR)
            (by framecalc using hAt :
              ((FlintArenaAt arena ar1 ⋆ WithDom (FmpzMpolyAt st resPtr A) dRes1) ⋆ Eq mR0)
                (storeMem m1 i64 (resPtr + 16#64) 0#64))
          framecalc using h
        exact ⟨hstL, (hQ 1#64 ar1 dRes1 _ (Or.inr rfl) hwf1 hExt1 hCons1).1 rfl hmPost⟩
      · refine wp_call_spec hFit ?_; dsimp only [vals, Arg.val]
        refine ⟨ar1, A.nvars, n1, cs1, es1, dRes1, Eq mR0, hwf1, by framecalc using hm1, ?_⟩
        dsimp only; intro rc ar2 cs2 es2 dRes2 m2 _ hwf2 hExt12 hCons12 _
        have hExt02 := ArenaState.Extends.trans hExt1 hExt12
        have hCons02 := ArenaState.Conserves.trans hExt1 hExt12 hwf2 hCons1 hCons12
        refine ⟨fun h1 _ hALe _ _ hm2 => ?_, fun h0 hdEq hm2 => ?_⟩
        · subst h1; rw [hlenANat] at hALe
          obtain ⟨cR2, eR2, _, hcs2Lt, _, hes2Len, hes2BytesLt, hDR2, hflatR2⟩ :=
            fmpzMpolyBufAt_withDom_unpack (by framecalc using hm2 :
              (WithDom (FmpzMpolyBufAt resPtr A.nvars n1 cs2 es2) dRes2 ⋆ _) m2)
          wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
          fwhile_vars (μ := fun i => A.terms.length - i.toNat)
            (inv := fun i ml =>
              ∃ (csL : List (BitVec 64)) (esL : List (BitVec 32)),
                i.toNat ≤ A.terms.length ∧ csL.length = cs2.length ∧
                esL.length = cs2.length * A.nvars ∧
                csL.take i.toNat = hsA.take i.toNat ∧
                esL.take (i.toNat * A.nvars) = (mpolyEncodeExps A.terms).take (i.toNat * A.nvars) ∧
                (FlintArenaAt arena ar2 ⋆
                 cell64 resPtr cR2 ⋆ cell64 (resPtr + 8#64) eR2 ⋆
                 cell64 (resPtr + 16#64) (BitVec.ofNat 64 n1) ⋆
                 cell64 (resPtr + 24#64) (BitVec.ofNat 64 cs2.length) ⋆
                 cell64 (resPtr + 32#64) (BitVec.ofNat 64 A.nvars) ⋆
                 array64 cR2 csL ⋆ array (t := i32) eR2 esL ⋆ Eq mR0) ml)
          · rintro ⟨csL, esL, hile, hcsLLen, hesLLen, htkC, htkE, hml⟩
            fbranch hilt hige
            · rw [hlenANat] at hilt
              have hldCR : loadVal ml i64 resPtr = some cR2 :=
                loadVal_cell64 (by framecalc using hml)
              have hldCA := loadVal_of_sep_eq_right (m := ml) hldCA0 (by framecalc using hml)
              have hldAi :=
                loadVal_of_sep_eq_right (m := ml) (hldAi0 i hilt) (by framecalc using hml)
              obtain ⟨hstC, hml1⟩ := array64_store_idx_mp (i := i) (v := hsA[i.toNat]'(by omega))
                (by omega) (by framecalc using hml : (array64 cR2 csL ⋆ _) ml)
              have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
                rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                  Nat.mod_eq_of_lt (by omega)]
              have htkC' : (csL.set i.toNat (hsA[i.toNat]'(by omega))).take (i.toNat + 1) =
                  hsA.take (i.toNat + 1) := by
                rw [List.take_succ_eq_append_getElem (by simp [hcsLLen]; omega),
                  List.take_succ_eq_append_getElem (by omega), List.getElem_set_self,
                  list_take_set_of_le_b (Nat.le_refl _), htkC]
              refine ⟨cR2, hldCR, cA, hldCA, hsA[i.toNat]'(by omega), hldAi, hstC, ?_⟩
              refine wp_join0 (fun ml2 =>
                ∃ esL' : List (BitVec 32),
                  esL'.length = cs2.length * A.nvars ∧
                  esL'.take ((i.toNat + 1) * A.nvars) =
                    (mpolyEncodeExps A.terms).take ((i.toNat + 1) * A.nvars) ∧
                  (FlintArenaAt arena ar2 ⋆
                   cell64 resPtr cR2 ⋆ cell64 (resPtr + 8#64) eR2 ⋆
                   cell64 (resPtr + 16#64) (BitVec.ofNat 64 n1) ⋆
                   cell64 (resPtr + 24#64) (BitVec.ofNat 64 cs2.length) ⋆
                   cell64 (resPtr + 32#64) (BitVec.ofNat 64 A.nvars) ⋆
                   array64 cR2 (csL.set i.toNat (hsA[i.toNat]'(by omega))) ⋆
                   array (t := i32) eR2 esL' ⋆ Eq mR0) ml2)
                (fun _ ml2 ⟨esL', hesL'Len, htkE', hml2⟩ => by
                  simp only [Blocks.get]; wp_unfold
                  exact hBack (i + 1#64) ml2 (by omega)
                    ⟨csL.set i.toNat (hsA[i.toNat]'(by omega)), esL', by omega, by simp [hcsLLen],
                      hesL'Len, by rw [hi1]; exact htkC', by rw [hi1]; exact htkE', hml2⟩)
                (fun J2 hJ2 => ?_)
              fbranch hnvPos hnvZero
              · have hldER : loadVal (storeMem ml i64 (cR2 + i * 8#64) (hsA[i.toNat]'(by omega)))
                    i64 (resPtr + 8#64) = some eR2 :=
                  loadVal_cell64 (by framecalc using hml1)
                have hldEA := loadVal_of_sep_eq_right
                  (m := storeMem ml i64 (cR2 + i * 8#64) (hsA[i.toNat]'(by omega)))
                  hldEA0 (by framecalc using hml1)
                have hsumNv : i.toNat * A.nvars + A.nvars = (i.toNat + 1) * A.nvars := by
                  rw [Nat.add_mul, Nat.one_mul]
                have hboundR : (i.toNat + 1) * A.nvars ≤ cs2.length * A.nvars :=
                  Nat.mul_le_mul_right A.nvars (by omega)
                have hptrR : eR2 + i * BitVec.ofNat 64 A.nvars * (4 : BitVec 64) =
                    eR2 + BitVec.ofNat 64 (4 * (i.toNat * A.nvars)) := by
                  congr 1; apply BitVec.eq_of_toNat_eq
                  rw [BitVec.toNat_mul, BitVec.toNat_mul, hnvANat,
                    show (4 : BitVec 64).toNat = 4 from rfl, BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt (by rw [hes2Len] at hes2BytesLt; omega),
                    Nat.mod_eq_of_lt (by rw [hes2Len] at hes2BytesLt; omega),
                    Nat.mod_eq_of_lt (by rw [hes2Len] at hes2BytesLt; omega), Nat.mul_comm]
                have hFocR := array32_slice_focus (a := eR2) (xs := esL)
                  (off := i.toNat * A.nvars) (len := A.nvars) (by omega)
                have hmF1 := hml1; rw [hFocR] at hmF1
                obtain ⟨mRestR, hmFocAll, hUnfoc⟩ := sep_focus_reads_array32
                  (m := storeMem ml i64 (cR2 + i * 8#64) (hsA[i.toNat]'(by omega)))
                  (hrowA0 hnvALt i hilt) (by framecalc using hmF1)
                let row : List (BitVec 32) := (A.terms[i.toNat]'hilt).exp.map (BitVec.ofNat 32)
                have hrowLen : row.length = A.nvars := by
                  simp [row, (hcanA.1 _ (List.getElem_mem hilt)).2]
                refine ⟨eR2, hldER, eA, hldEA, ?_⟩
                wp_unfold; refine wp_call_spec hExpCopy ?_; dsimp only [vals, Arg.val]
                rw [hptrR]
                refine ⟨(esL.drop (i.toNat * A.nvars)).take A.nvars, row, _,
                  by rw [List.length_take_of_le (by simp [hesLLen]; omega), hnvANat],
                  by rw [hrowLen, hnvANat], by framecalc using hmFocAll, ?_⟩
                intro ml2 hml2
                have hml2R := hUnfoc _ ml2 (by framecalc using hml2)
                have hRep := array32_slice_repack (a := eR2) (xs := esL) (ys := row)
                  (off := i.toNat * A.nvars) (len := A.nvars) (by omega) hrowLen
                have hml2' : (FlintArenaAt arena ar2 ⋆
                    cell64 resPtr cR2 ⋆ cell64 (resPtr + 8#64) eR2 ⋆
                    cell64 (resPtr + 16#64) (BitVec.ofNat 64 n1) ⋆
                    cell64 (resPtr + 24#64) (BitVec.ofNat 64 cs2.length) ⋆
                    cell64 (resPtr + 32#64) (BitVec.ofNat 64 A.nvars) ⋆
                    array64 cR2 (csL.set i.toNat (hsA[i.toNat]'(by omega))) ⋆
                    array (t := i32) eR2 (esL.take (i.toNat * A.nvars) ++ row ++
                      esL.drop (i.toNat * A.nvars + A.nvars)) ⋆ Eq mR0) ml2 := by
                  rw [← hRep]; framecalc using hml2R
                let esL' := esL.take (i.toNat * A.nvars) ++ row ++
                  esL.drop (i.toNat * A.nvars + A.nvars)
                have hesL'Len : esL'.length = cs2.length * A.nvars := by
                  simp [esL', List.length_take_of_le (by omega : i.toNat * A.nvars ≤ esL.length),
                    hrowLen, hesLLen]; omega
                have hrowEqEnc : row =
                    ((mpolyEncodeExps A.terms).drop (i.toNat * A.nvars)).take A.nvars := by
                  have h := mpolyEncodeExps_row (eTail := []) hlenEA i.toNat hilt
                  simpa [row] using h.symm
                have htkE' : esL'.take ((i.toNat + 1) * A.nvars) =
                    (mpolyEncodeExps A.terms).take ((i.toNat + 1) * A.nvars) := by
                  have hprefLen : (esL.take (i.toNat * A.nvars) ++ row).length =
                      i.toNat * A.nvars + A.nvars := by
                    rw [List.length_append, List.length_take_of_le (by omega), hrowLen]
                  rw [← hsumNv, show esL' = (esL.take (i.toNat * A.nvars) ++ row) ++
                      esL.drop (i.toNat * A.nvars + A.nvars) from rfl,
                    List.take_left' hprefLen, htkE, hrowEqEnc, ← List.take_add]
                exact hJ2 ml2 ⟨esL', hesL'Len, htkE', hml2'⟩
              · have hnvEq0 : A.nvars = 0 := by
                  have : (BitVec.ofNat 64 A.nvars).toNat = 0 := by simpa using hnvZero
                  rw [hnvANat] at this; exact this
                exact hJ2 (storeMem ml i64 (cR2 + i * 8#64) (hsA[i.toNat]'(by omega)))
                  ⟨esL, hesLLen, by simp [hnvEq0], by framecalc using hml1⟩
            · rw [hlenANat] at hige
              have hiEq : i.toNat = A.terms.length := by omega
              rw [hiEq] at htkC htkE
              rw [← hlenA, List.take_length, hlenA] at htkC
              rw [← mpolyEncodeExps_length hlenEA, List.take_length,
                mpolyEncodeExps_length hlenEA] at htkE
              obtain ⟨hstL, hmlEnd⟩ := store_cell64 (m := ml) (BitVec.ofNat 64 A.terms.length)
                (by framecalc using hml : (cell64 (resPtr + 16#64) (BitVec.ofNat 64 n1) ⋆ _) ml)
              have hcsSplit : csL = hsA ++ csL.drop A.terms.length := by
                rw [← htkC, List.take_append_drop]
              have hesSplit :
                  esL = mpolyEncodeExps A.terms ++ esL.drop (A.terms.length * A.nvars) := by
                rw [← htkE, List.take_append_drop]
              have hpackR : (WithDom (FmpzMpolyAtCap st resPtr A cs2.length) dRes2 ⋆
                  (FlintArenaAt arena ar2 ⋆ Eq mR0))
                  (storeMem ml i64 (resPtr + 16#64) (BitVec.ofNat 64 A.terms.length)) := by
                rw [hcsSplit, hesSplit] at hmlEnd
                exact fmpzMpolyAtCap_withDom_pack (p := resPtr) (cPtr := cR2) (ePtr := eR2)
                  (hs := hsA) (cTail := csL.drop A.terms.length)
                  (eTail := esL.drop (A.terms.length * A.nvars))
                  hcanA hu32A hnvALt hlenA (by rw [List.length_drop, hcsLLen, hlenA]; omega)
                  hcs2Lt (by rw [List.length_drop, List.length_drop, hesLLen, hcsLLen, Nat.sub_mul])
                  hdenA (by intro k; rw [hDR2 k, hes2Len]) (by framecalc using hmlEnd)
              have hAt := withDom_mono_pred (fun _ ha => fmpzMpolyAtCap_to_at ha) hpackR
              have hmPost : (FlintArenaAt arena ar2 ⋆ WithDom (FmpzMpolyAt st resPtr A) dRes2 ⋆ R)
                  (storeMem ml i64 (resPtr + 16#64) (BitVec.ofNat 64 A.terms.length)) := by
                have h := sep_mono_r (fun _ heq => heq ▸ hR)
                  (by framecalc using hAt :
                    ((FlintArenaAt arena ar2 ⋆ WithDom (FmpzMpolyAt st resPtr A) dRes2) ⋆ Eq mR0)
                      (storeMem ml i64 (resPtr + 16#64) (BitVec.ofNat 64 A.terms.length)))
                framecalc using h
              exact ⟨hstL, (hQ 1#64 ar2 dRes2 _ (Or.inr rfl) hwf2 hExt02 hCons02).1 rfl hmPost⟩
          · wp_unfold
            exact hJ 0#64 m2 ⟨cs2, es2, Nat.zero_le _, rfl, hes2Len, by simp, by simp,
              by framecalc using hflatR2⟩
        · subst h0; subst hdEq
          wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
          have hSl := withDom_mono_pred (P' := FmpzMpolySlot resPtr)
            (fun _ hb => fmpzMpolySlotCap_to_slot
              (fmpzMpolySlotCapNv_to_slotCap ⟨n1, cs1, es1, rfl, hb⟩))
            (by framecalc using hm2 :
              (WithDom (FmpzMpolyBufAt resPtr A.nvars n1 cs1 es1) dRes2 ⋆ _) m2)
          have hmFail : (FlintArenaAt arena ar2 ⋆ WithDom (FmpzMpolySlot resPtr) dRes2 ⋆ R) m2 := by
            have h := sep_mono_r (fun _ heq => heq ▸ hR)
              (by framecalc using hSl :
                ((FlintArenaAt arena ar2 ⋆ WithDom (FmpzMpolySlot resPtr) dRes2) ⋆ Eq mR0) m2)
            framecalc using h
          exact (hQ 0#64 ar2 dRes2 m2 (Or.inl rfl) hwf2 hExt02 hCons02).2 rfl hmFail
    · wp_unfold; refine ⟨BitVec.ofNat 64 nvRes, hldNvR, ?_⟩
      fbranch hnvNe hnvEq
      · have hneNat : nvRes ≠ A.nvars := fun h => hnvNe (by rw [h])
        obtain ⟨hs0, hs1, hs2, ar1, dRes1, hwf1, hExt1, hCons1, hm1⟩ := hDiffR hneNat
        let m2 := storeMem (storeMem (storeMem m i64 (resPtr + 32#64)
          (BitVec.ofNat 64 A.nvars)) i64 (resPtr + 24#64) 0#64) i64 (resPtr + 16#64) 0#64
        have hBuf := slotCapNv_zero_to_bufAt_wd hnvALt (by
          show (WithDom (FmpzMpolySlotCapNv resPtr A.nvars 0) dRes1 ⋆
            (FlintArenaAt arena ar1 ⋆ Eq mR0)) m2
          dsimp only [m2]; framecalc using hm1)
        exact ⟨hs0, hs1, hs2, hJ1 m2 ⟨ar1, 0, [], [], dRes1, hwf1, hExt1, hCons1,
          by framecalc using hBuf⟩⟩
      · have heqNat : nvRes = A.nvars := by
          have := congrArg BitVec.toNat hnvEq; rw [hnvRNat, hnvANat] at this; exact this
        have hmSame := hSameR heqNat
        obtain ⟨n0, cs0, es0, hBuf⟩ := slotCapNv_to_bufAt_wd
          (by framecalc using hmSame :
            (WithDom (FmpzMpolySlotCapNv resPtr A.nvars alRes) dRes ⋆
              (FlintArenaAt arena ar ⋆ Eq mR0)) m)
        exact hJ1 m ⟨ar, n0, cs0, es0, dRes, hwfAr, ArenaState.Extends.refl ar,
          ArenaState.Conserves.refl ar dRes, by framecalc using hBuf⟩

/-- Calcium-dependency WP proof for `fmpz_mpoly_set` (`Reads` mode, `A.nvars < 2 ^ 64`). -/
theorem fmpz_mpoly_set_ca_wp (Γ : Env)
    (hFit : Γ.Has "fmpz_mpoly_fit_length" fmpzMpolyFitLengthSpec)
    (hExpCopy : Γ.Has "mpoly_exp_copy" mpolyExpCopyDisjSpec) :
    ∀ xs m Q X, fmpzMpolySetReadsCaSpec xs m Q X →
      Func.wp Γ fmpz_mpoly_set.body xs m Q X := by
  rintro ⟨arena, resPtr, aPtr, ⟨⟩⟩ m Q X ⟨st, ar, A, R, hwfSt, hwfAr, hnvALt, hm, hQ⟩
  let PR : Mem 64 → Prop := fun mR => FmpzMpolyReads st mR aPtr A ∧ R mR
  have hmPR : (FlintArenaAt arena ar ⋆ FmpzMpolySlot resPtr ⋆ PR) m := hm
  rcases sep_iff.mp (by framecalc using hmPR :
      (FmpzMpolySlot resPtr ⋆ (FlintArenaAt arena ar ⋆ PR)) m)
    with ⟨mRes, mRest, hu, hd, hSl, hRest⟩
  have hmWd : (FlintArenaAt arena ar ⋆
      WithDom (FmpzMpolySlot resPtr) (fun k => k ∈ mRes) ⋆ PR) m := by
    have h1 : (WithDom (FmpzMpolySlot resPtr) (fun k => k ∈ mRes) ⋆
        (FlintArenaAt arena ar ⋆ PR)) m :=
      sep_iff.mpr ⟨mRes, mRest, hu, hd, ⟨hSl, fun _ => Iff.rfl⟩, hRest⟩
    framecalc using h1
  refine fmpz_mpoly_set_reads_dom_wp Γ hFit hExpCopy (arena, resPtr, aPtr, ()) m Q X
    ⟨st, ar, A, fun k => k ∈ mRes, R, hwfSt, hwfAr, hnvALt, hmWd, ?_⟩
  intro rc ar' dRes' m' hrc hwfAr' hExtAr' _
  refine ⟨fun h1 hm' => (hQ rc ar' m' hrc hwfAr' hExtAr').1 h1
      (by have h := sep_mono (P' := FmpzMpolyAt st resPtr A) (fun _ hw => hw.1)
            (by framecalc using hm' : (WithDom (FmpzMpolyAt st resPtr A) dRes' ⋆ _) m')
          framecalc using h),
    fun h0 hm' => (hQ rc ar' m' hrc hwfAr' hExtAr').2 h0
      (by have h := sep_mono (P' := FmpzMpolySlot resPtr) (fun _ hw => hw.1)
            (by framecalc using hm' : (WithDom (FmpzMpolySlot resPtr) dRes' ⋆ _) m')
          framecalc using h)⟩

/-- Domain-conserving `Reads`-mode WP proof for `fmpz_mpoly_neg` (`A.nvars < 2 ^ 64`). -/
theorem fmpz_mpoly_neg_reads_dom_wp (Γ : Env)
    (hSet : Γ.Has "fmpz_mpoly_set" fmpzMpolySetSpec)
    (hSetReads : Γ.Has "fmpz_mpoly_set" fmpzMpolySetReadsDomSpec)
    (hNegOom : Γ.Has "bi_neg" biNegOomSpec) :
    ∀ xs m Q X, fmpzMpolyNegReadsDomSpec xs m Q X →
      Func.wp Γ fmpz_mpoly_neg.body xs m Q X := by
  rintro ⟨ctx, resPtr, aPtr, ⟨⟩⟩ m Q X
    ⟨pool, arena, st, ar, A, dRes, R, hwfSt, hwfAr, hnvALt, hm, hQ⟩
  by_cases hEq : resPtr = aPtr
  · subst hEq
    simp only [↓reduceIte] at hm
    rcases sep_iff.mp hm with ⟨mMut, mR0, hu, hd, hmMut, ⟨_, hR⟩⟩
    have hm1 : (MpolyCtxPtrs ctx pool arena st ar ⋆
        WithDom (FmpzMpolyAt st resPtr A) dRes ⋆ R) m := by
      have hmMut' : (MpolyCtxPtrs ctx pool arena st ar ⋆
          WithDom (FmpzMpolyAt st resPtr A) dRes) mMut := hmMut
      have h1 : ((MpolyCtxPtrs ctx pool arena st ar ⋆
          WithDom (FmpzMpolyAt st resPtr A) dRes) ⋆ R) m :=
        sep_iff.mpr ⟨mMut, mR0, hu, hd, hmMut', hR⟩
      framecalc using h1
    obtain ⟨alA, hmCap⟩ := fmpzMpolyAt_withDom_to_cap hnvALt
      (by framecalc using hm1 : (WithDom (FmpzMpolyAt st resPtr A) dRes ⋆ _) m)
    have hPre : (MpolyCtxPtrs ctx pool arena st ar ⋆
        FmpzMpolyUnaryCapPre st resPtr resPtr A A.nvars alA alA dRes dRes ⋆ R) m := by
      let P0 : Mem 64 → Prop :=
        fun m0 => True ∧ WithDom (FmpzMpolyAtCap st resPtr A alA) dRes m0
      have h1 : (P0 ⋆ (MpolyCtxPtrs ctx pool arena st ar ⋆ R)) m :=
        sep_mono (P' := P0) (fun _ h => ⟨trivial, h⟩) hmCap
      have h2 : (MpolyCtxPtrs ctx pool arena st ar ⋆ P0 ⋆ R) m := by framecalc using h1
      simpa [FmpzMpolyUnaryCapPre, P0] using h2
    refine fmpz_mpoly_neg_wp Γ hSet hNegOom (ctx, resPtr, resPtr, ()) m Q X
      ⟨pool, arena, st, ar, A, A.nvars, alA, alA, dRes, dRes, R, hwfSt, hwfAr, hPre, ?_⟩
    intro rc st' ar' al' dRes' m' hrc hwf' hExt' hwfAr' hExtAr' hCons' _
    refine ⟨fun h1 hm' => ?_, fun h0 hm' => ?_⟩
    · unfold FmpzMpolyUnaryCapPost FmpzMpolyUnaryCapRest at hm'; simp only [↓reduceIte] at hm'
      have hAt := withDom_mono_pred (fun _ ha => fmpzMpolyAtCap_to_at ha)
        (by framecalc using hm' :
          (WithDom (FmpzMpolyAtCap st' resPtr (mpolyNeg A) al') dRes' ⋆ _) m')
      have hmPost : (CaPolyCtxPtrs ctx pool arena st' ar' ⋆
          WithDom (FmpzMpolyAt st' resPtr (mpolyNeg A)) dRes' ⋆ R) m' := by
        change (MpolyCtxPtrs ctx pool arena st' ar' ⋆
          WithDom (FmpzMpolyAt st' resPtr (mpolyNeg A)) dRes' ⋆ R) m'
        framecalc using hAt
      exact (hQ rc st' ar' dRes' m' hrc ⟨hwf', hExt', hwfAr', hExtAr'⟩ hCons').1 h1 hmPost
    · unfold FmpzMpolyUnaryCapFail FmpzMpolyUnaryCapRest at hm'; simp only [↓reduceIte] at hm'
      have hSl := withDom_mono_pred (fun _ hs => fmpzMpolySlotCap_to_slot hs)
        (by framecalc using hm' : (WithDom (FmpzMpolySlotCap resPtr al') dRes' ⋆ _) m')
      have hmFail : (CaPolyCtxPtrs ctx pool arena st' ar' ⋆
          WithDom (FmpzMpolySlot resPtr) dRes' ⋆ R) m' := by
        change (MpolyCtxPtrs ctx pool arena st' ar' ⋆
          WithDom (FmpzMpolySlot resPtr) dRes' ⋆ R) m'
        framecalc using hSl
      exact (hQ rc st' ar' dRes' m' hrc ⟨hwf', hExt', hwfAr', hExtAr'⟩ hCons').2 h0 hmFail
  · simp only [hEq, ↓reduceIte] at hm
    let PR : Mem 64 → Prop := fun mR => FmpzMpolyReads st mR aPtr A ∧ R mR
    have hmPR : (CaPolyCtxPtrs ctx pool arena st ar ⋆ WithDom (FmpzMpolySlot resPtr) dRes ⋆ PR) m :=
      sep_mono_r (fun _ ⟨hr, h⟩ => ⟨hr hEq, h⟩) hm
    have hmPR' : (MpolyCtxPtrs ctx pool arena st ar ⋆
        (WithDom (FmpzMpolySlot resPtr) dRes ⋆ PR)) m := by
      have h : (MpolyCtxPtrs ctx pool arena st ar ⋆ WithDom (FmpzMpolySlot resPtr) dRes ⋆ PR) m :=
        hmPR
      framecalc using h
    have hmUnp : (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
        FlintArenaAt arena ar ⋆ WithDom (FmpzMpolySlot resPtr) dRes ⋆ PR) m := by
      have h2 := mpolyCtxPtrs_unpack (m := m) hmPR'
      framecalc using h2
    have hldAr : loadVal m i64 (ctx + 8#64) = some arena :=
      loadVal_cell64 (by framecalc using hmUnp)
    dsimp only [Func.wp, fmpz_mpoly_neg, fmpz_mpoly_neg_body]
    wp_unfold; refine ⟨arena, hldAr, ?_⟩
    refine wp_call_spec hSetReads ?_; dsimp only [vals, Arg.val]
    refine ⟨st, ar, A, dRes,
      cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆ R,
      hwfSt, hwfAr, hnvALt, ?_, ?_⟩
    · have hM := sep_merge_reads_frame
        (P1 := FlintArenaAt arena ar ⋆ WithDom (FmpzMpolySlot resPtr) dRes)
        (P2 := cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st)
        (R := R) (Pred := fun mR => FmpzMpolyReads st mR aPtr A)
        (fun hsub h => FmpzMpolyReads.mono_mem hsub h) (by
          change ((FlintArenaAt arena ar ⋆ WithDom (FmpzMpolySlot resPtr) dRes) ⋆
            ((cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st) ⋆ PR)) m
          framecalc using hmUnp)
      exact sep_mono_r (fun _ ⟨ha, hr⟩ => ⟨ha, by framecalc using hr⟩) hM
    · dsimp only; intro rc ar1 dRes1 m1 _ hwfAr1 hExtAr1 hCons1
      refine ⟨fun h1 hm1 => ?_, fun h0 hm1 => ?_⟩
      · subst h1; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
        obtain ⟨al1, hmCap1⟩ := fmpzMpolyAt_withDom_to_cap hnvALt
          (by framecalc using hm1 : (WithDom (FmpzMpolyAt st resPtr A) dRes1 ⋆ _) m1)
        have hcanA : mpolyIsCanonical A := by
          rcases sep_iff.mp hmCap1 with ⟨_, _, _, _, ⟨ha, _⟩, _⟩; exact ha.1
        obtain ⟨cR, eR, hsR, cTailR, eTailR, _, hu32A, _, hlenR, halR, hltR, hetR, _, hdenR, hDR,
          hflat1⟩ := fmpzMpolyRawAtCap_withDom_unpack (withDom_mono_pred (fun _ ha => ha.2) hmCap1)
        have hlenNat : (BitVec.ofNat 64 A.terms.length).toNat = A.terms.length := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hldPool : loadVal m1 i64 ctx = some pool := loadVal_cell64 (by framecalc using hflat1)
        refine ⟨pool, hldPool, ?_⟩
        fwhile_vars (μ := fun i => A.terms.length - i.toNat)
          (inv := fun i ml =>
            ∃ (stl : PoolState) (hsL : List (BitVec 64)),
              stl.Wf ∧ st.Extends stl ∧ i.toNat ≤ A.terms.length ∧ hsL.length = A.terms.length ∧
              BigIntListDenotes stl (hsL.take i.toNat)
                ((A.terms.take i.toNat).map (fun t => -t.coeff)) ∧
              BigIntListDenotes stl (hsL.drop i.toNat) ((A.terms.drop i.toNat).map (·.coeff)) ∧
              (BiPool.At pool stl ⋆ FlintArenaAt arena ar1 ⋆
               cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
               cell64 resPtr cR ⋆ cell64 (resPtr + 8#64) eR ⋆
               cell64 (resPtr + 16#64) (BitVec.ofNat 64 A.terms.length) ⋆
               cell64 (resPtr + 24#64) (BitVec.ofNat 64 al1) ⋆
               cell64 (resPtr + 32#64) (BitVec.ofNat 64 A.nvars) ⋆
               array64 cR (hsL ++ cTailR) ⋆
               array (t := i32) eR (mpolyEncodeExps A.terms ++ eTailR) ⋆ R) ml)
        · rintro ⟨stl, hsL, hwfL, hExtL, hile, hhsLLen, hdenPre, hdenPost, hml⟩
          have hldLen : loadVal ml i64 (resPtr + 16#64) = some (BitVec.ofNat 64 A.terms.length) :=
            loadVal_cell64 (by framecalc using hml)
          wp_unfold; refine ⟨BitVec.ofNat 64 A.terms.length, hldLen, ?_⟩
          fbranch hilt hige
          · rw [hlenNat] at hilt
            have hldC : loadVal ml i64 resPtr = some cR := loadVal_cell64 (by framecalc using hml)
            have hldHi : loadVal ml i64 (cR + i * 8#64) = some (hsL[i.toNat]'(by omega)) := by
              have h := array64_load_idx_mp (m := ml) (a := cR) (xs := hsL ++ cTailR) (i := i)
                (by rw [List.length_append, hhsLLen]; omega) (by framecalc using hml)
              rwa [List.getElem_append_left (by omega)] at h
            have hdHi : BigInt.Denotes stl (hsL[i.toNat]'(by omega))
                (A.terms[i.toNat]'hilt).coeff := by
              have h := hdenPost
              rw [List.drop_eq_getElem_cons (by omega : i.toNat < hsL.length),
                List.drop_eq_getElem_cons hilt, List.map_cons] at h
              exact h.1
            refine ⟨cR, hldC, hsL[i.toNat]'(by omega), hldHi, ?_⟩
            refine wp_call_spec hNegOom ?_; dsimp only [vals, Arg.val]
            refine ⟨stl, (A.terms[i.toNat]'hilt).coeff, _, hwfL, hdHi, by framecalc using hml, ?_⟩
            dsimp only; intro cH stl1 ml1 hwfL1 hExtL1 hcRes hml1
            have hExt01 := PoolState.Extends.trans hExtL hExtL1
            fbranch hc0 hcNz
            · have hSl := fmpzMpolyBufAt_withDom_pack (m := ml1) (p := resPtr) (cPtr := cR)
                (ePtr := eR) (nv := A.nvars) (n := A.terms.length) (cs := hsL ++ cTailR)
                (es := mpolyEncodeExps A.terms ++ eTailR) (D := dRes1)
                (by simp [hhsLLen]) (by simp [hhsLLen]; omega) hnvALt
                (by rw [List.length_append, mpolyEncodeExps_length (fun t ht => (hcanA.1 t ht).2),
                  hetR, List.length_append, hhsLLen, Nat.add_mul])
                (fun k => by
                  rw [hDR k, List.length_append, hhsLLen, show A.terms.length + cTailR.length = al1
                    by omega, List.length_append,
                    mpolyEncodeExps_length (fun t ht => (hcanA.1 t ht).2), hetR, ← hlenR,
                    ← Nat.add_mul, halR])
                (by rw [List.length_append, hhsLLen, show A.terms.length + cTailR.length = al1
                      by omega]; framecalc using hml1)
              have hSl' := withDom_mono_pred (P' := FmpzMpolySlot resPtr)
                (fun _ hb => fmpzMpolySlotCap_to_slot (fmpzMpolySlotCapNv_to_slotCap
                  ⟨A.terms.length, hsL ++ cTailR, mpolyEncodeExps A.terms ++ eTailR, rfl, hb⟩)) hSl
              have hCtx := mpolyCtxPtrs_pack (m := ml1) (by framecalc using hSl')
              have hmFail : (CaPolyCtxPtrs ctx pool arena stl1 ar1 ⋆
                  WithDom (FmpzMpolySlot resPtr) dRes1 ⋆ R) ml1 := by
                change (MpolyCtxPtrs ctx pool arena stl1 ar1 ⋆
                  WithDom (FmpzMpolySlot resPtr) dRes1 ⋆ R) ml1
                framecalc using hCtx
              exact (hQ 0#64 stl1 ar1 dRes1 ml1 (Or.inl rfl)
                ⟨hwfL1, hExt01, hwfAr1, hExtAr1⟩ hCons1).2 rfl hmFail
            · have hdc : BigInt.Denotes stl1 cH (-(A.terms[i.toNat]'hilt).coeff) :=
                hcRes.elim (fun h => absurd h hcNz) id
              have hldC1 : loadVal ml1 i64 resPtr = some cR :=
                loadVal_cell64 (by framecalc using hml1)
              obtain ⟨hst, hml2⟩ := array64_store_idx_mp (i := i) (v := cH)
                (by rw [List.length_append, hhsLLen]; omega)
                (by framecalc using hml1 : (array64 cR (hsL ++ cTailR) ⋆ _) ml1)
              rw [List.set_append_left (h := (by omega : i.toNat < hsL.length))] at hml2
              have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
                rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                  Nat.mod_eq_of_lt (by omega)]
              refine ⟨cR, hldC1, hst, ?_⟩; wp_unfold
              exact hBack (i + 1#64) _ (by omega) ⟨stl1, hsL.set i.toNat cH, hwfL1, hExt01,
                by omega, by simp [hhsLLen],
                by rw [hi1, List.take_succ_eq_append_getElem (by simp [hhsLLen]; omega),
                    List.getElem_set_self, list_take_set_of_le_b (Nat.le_refl _),
                    List.take_succ_eq_append_getElem hilt, List.map_append, List.map_cons,
                    List.map_nil]
                   exact BigIntListDenotes.append (BigIntListDenotes.mono hExtL1 hdenPre)
                     ⟨hdc, trivial⟩,
                by rw [hi1]
                   have hdrop : (hsL.set i.toNat cH).drop (i.toNat + 1) =
                       hsL.drop (i.toNat + 1) := by
                     apply List.ext_getElem (by simp)
                     intro k _ _; simp [List.getElem_set_ne (by omega : i.toNat ≠ i.toNat + 1 + k)]
                   rw [hdrop]
                   have h1 := BigIntListDenotes.mono hExtL1 hdenPost
                   rw [List.drop_eq_getElem_cons (by omega : i.toNat < hsL.length),
                     List.drop_eq_getElem_cons hilt, List.map_cons] at h1
                   exact h1.2,
                by framecalc using hml2⟩
          · rw [hlenNat] at hige
            have hiEq : i.toNat = A.terms.length := by omega
            rw [hiEq, ← hhsLLen, List.take_length, hhsLLen, List.take_length] at hdenPre
            have hnegDir := mpolyNeg_direct hcanA
            have hcanNeg := mpolyNeg_isCanonical (fun t ht => (hcanA.1 t ht).2)
            have hu32Neg : mpolyExpsU32 (mpolyNeg A).terms := by
              rw [hnegDir]; intro t ht
              simp only [List.mem_map] at ht; rcases ht with ⟨u, hu, rfl⟩; exact hu32A u hu
            have hencNeg : mpolyEncodeExps (mpolyNeg A).terms = mpolyEncodeExps A.terms := by
              rw [hnegDir]; unfold mpolyEncodeExps; simp [List.flatMap_map]
            have hpack : (WithDom (FmpzMpolyAtCap stl resPtr (mpolyNeg A) al1) dRes1 ⋆
                (BiPool.At pool stl ⋆ FlintArenaAt arena ar1 ⋆
                 cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ R)) ml := by
              refine fmpzMpolyAtCap_withDom_pack (p := resPtr) (cPtr := cR) (ePtr := eR)
                (hs := hsL) (cTail := cTailR) (eTail := eTailR)
                hcanNeg hu32Neg (by rw [hnegDir]; exact hnvALt)
                (by rw [hnegDir]; simp [hhsLLen]) (by omega) hltR
                (by rw [hnegDir]; exact hetR)
                (by rw [hnegDir]; simpa [List.map_map, Function.comp_def] using hdenPre)
                (by intro k; rw [hDR k, hnegDir])
                (by rw [hencNeg, hnegDir]; simp only [List.length_map]; framecalc using hml)
            have hAt := withDom_mono_pred (fun _ ha => fmpzMpolyAtCap_to_at ha) hpack
            have hCtx := mpolyCtxPtrs_pack (m := ml) (by framecalc using hAt)
            have hmPost : (CaPolyCtxPtrs ctx pool arena stl ar1 ⋆
                WithDom (FmpzMpolyAt stl resPtr (mpolyNeg A)) dRes1 ⋆ R) ml := by
              change (MpolyCtxPtrs ctx pool arena stl ar1 ⋆
                WithDom (FmpzMpolyAt stl resPtr (mpolyNeg A)) dRes1 ⋆ R) ml
              framecalc using hCtx
            exact (hQ 1#64 stl ar1 dRes1 ml (Or.inr rfl)
              ⟨hwfL, hExtL, hwfAr1, hExtAr1⟩ hCons1).1 rfl hmPost
        · wp_unfold
          exact hJ 0#64 m1 ⟨st, hsR, hwfSt, PoolState.Extends.refl st, Nat.zero_le _, hlenR,
            by simp [BigIntListDenotes], by simpa using hdenR, by framecalc using hflat1⟩
      · subst h0; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
        have hCtx := mpolyCtxPtrs_pack (m := m1) (by framecalc using hm1)
        have hmFail : (CaPolyCtxPtrs ctx pool arena st ar1 ⋆
            WithDom (FmpzMpolySlot resPtr) dRes1 ⋆ R) m1 := by
          change (MpolyCtxPtrs ctx pool arena st ar1 ⋆
            WithDom (FmpzMpolySlot resPtr) dRes1 ⋆ R) m1
          framecalc using hCtx
        exact (hQ 0#64 st ar1 dRes1 m1 (Or.inl rfl)
          ⟨hwfSt, PoolState.Extends.refl st, hwfAr1, hExtAr1⟩ hCons1).2 rfl hmFail

/-- Calcium-dependency WP proof for `fmpz_mpoly_neg` (`Reads` mode, `A.nvars < 2 ^ 64`). -/
theorem fmpz_mpoly_neg_ca_wp (Γ : Env)
    (hSet : Γ.Has "fmpz_mpoly_set" fmpzMpolySetSpec)
    (hSetReads : Γ.Has "fmpz_mpoly_set" fmpzMpolySetReadsDomSpec)
    (hNegOom : Γ.Has "bi_neg" biNegOomSpec) :
    ∀ xs m Q X, fmpzMpolyNegCaSpec xs m Q X →
      Func.wp Γ fmpz_mpoly_neg.body xs m Q X := by
  rintro ⟨ctx, resPtr, aPtr, ⟨⟩⟩ m Q X ⟨pool, arena, st, ar, A, R, hwfSt, hwfAr, hnvALt, hm, hQ⟩
  let PR : Mem 64 → Prop := fun mR => (resPtr ≠ aPtr → FmpzMpolyReads st mR aPtr A) ∧ R mR
  have hmPR : (CaPolyCtxPtrs ctx pool arena st ar ⋆
      (if resPtr = aPtr then FmpzMpolyAt st resPtr A else FmpzMpolySlot resPtr) ⋆ PR) m := hm
  rcases sep_iff.mp (by framecalc using hmPR :
      ((if resPtr = aPtr then FmpzMpolyAt st resPtr A else FmpzMpolySlot resPtr) ⋆
       (CaPolyCtxPtrs ctx pool arena st ar ⋆ PR)) m)
    with ⟨mRes, mRest, hu, hd, hRes, hRest⟩
  have hmWd : (CaPolyCtxPtrs ctx pool arena st ar ⋆
      WithDom (if resPtr = aPtr then FmpzMpolyAt st resPtr A else FmpzMpolySlot resPtr)
        (fun k => k ∈ mRes) ⋆ PR) m := by
    have h1 : (WithDom (if resPtr = aPtr then FmpzMpolyAt st resPtr A else FmpzMpolySlot resPtr)
        (fun k => k ∈ mRes) ⋆ (CaPolyCtxPtrs ctx pool arena st ar ⋆ PR)) m :=
      sep_iff.mpr ⟨mRes, mRest, hu, hd, ⟨hRes, fun _ => Iff.rfl⟩, hRest⟩
    framecalc using h1
  refine fmpz_mpoly_neg_reads_dom_wp Γ hSet hSetReads hNegOom (ctx, resPtr, aPtr, ()) m Q X
    ⟨pool, arena, st, ar, A, fun k => k ∈ mRes, R, hwfSt, hwfAr, hnvALt, hmWd, ?_⟩
  intro rc st' ar' dRes' m' hrc hStep _
  refine ⟨fun h1 hm' => (hQ rc st' ar' (mpolyNeg A) m' hrc hStep).1 h1 rfl (evalMpolyC_neg A)
      (by have h := sep_mono (P' := FmpzMpolyAt st' resPtr (mpolyNeg A)) (fun _ hw => hw.1)
            (by framecalc using hm' : (WithDom (FmpzMpolyAt st' resPtr (mpolyNeg A)) dRes' ⋆ _) m')
          framecalc using h),
    fun h0 hm' => (hQ rc st' ar' A m' hrc hStep).2 h0
      (by have h := sep_mono (P' := FmpzMpolySlot resPtr) (fun _ hw => hw.1)
            (by framecalc using hm' : (WithDom (FmpzMpolySlot resPtr) dRes' ⋆ _) m')
          framecalc using h)⟩

private theorem mpolyMulTerm_zero_eq_b {A : FmpzMpoly} {c : Int} {e : MpolyExp}
    (hA : ∀ t ∈ A.terms, t.exp.length = A.nvars) (he : e.length = A.nvars)
    (hZ : A.terms = [] ∨ c = 0) : mpolyMulTermSpec A c e = mpolyZero A.nvars := by
  apply mpolyIsCanonical_ext
    (mpolyMulTerm_isCanonical c hA he) (mpolyZero_isCanonical A.nvars) rfl
  intro exp
  change mpolyCoeffAt (mpolyCanon ⟨A.nvars,
      A.terms.map fun t => ⟨t.coeff * c, mpolyExpAdd t.exp e⟩⟩) exp =
    mpolyCoeffAt (mpolyZero A.nvars) exp
  rw [mpolyCanon_coeffAt]
  change mpolyTermsCoeffAt (A.terms.map fun t => ⟨t.coeff * c, mpolyExpAdd t.exp e⟩) exp = 0
  rcases hZ with hnil | rfl
  · rw [hnil]; rfl
  · suffices h : ∀ ts : List MpolyTerm,
        mpolyTermsCoeffAt (ts.map fun t => ⟨t.coeff * 0, mpolyExpAdd t.exp e⟩) exp = 0 from
      h A.terms
    intro ts; induction ts with
    | nil => rfl
    | cons t rest ih =>
      simp only [List.map_cons, mpolyTermsCoeffAt_cons]
      rw [ih, Int.mul_zero, Int.add_zero]
      split <;> rfl

private theorem mpolyMulTerm_direct_nz_b {A : FmpzMpoly} {c : Int} {e : MpolyExp}
    (hcanA : mpolyIsCanonical A) (he : e.length = A.nvars) (hc : c ≠ 0) :
    mpolyMulTermSpec A c e =
      ⟨A.nvars, A.terms.map fun t => ⟨t.coeff * c, mpolyExpAdd t.exp e⟩⟩ := by
  have hlenA : ∀ t ∈ A.terms, t.exp.length = A.nvars := fun t ht => (hcanA.1 t ht).2
  let target : FmpzMpoly := ⟨A.nvars, A.terms.map fun t => ⟨t.coeff * c, mpolyExpAdd t.exp e⟩⟩
  have hcanT : mpolyIsCanonical target := by
    refine ⟨fun u hu => ?_, ?_⟩
    · simp only [target, List.mem_map] at hu; rcases hu with ⟨t, ht, rfl⟩
      have h1 := hcanA.1 t ht
      exact ⟨Int.mul_ne_zero h1.1 hc, by rw [mpolyExpAdd_length _ _ (by omega), h1.2]⟩
    · have hs : ∀ ts : List MpolyTerm, (∀ t ∈ ts, t.exp.length = A.nvars) →
          mpolyTermsSorted ts →
          mpolyTermsSorted (ts.map fun t => ⟨t.coeff * c, mpolyExpAdd t.exp e⟩) := by
        intro ts; induction ts with
        | nil => intro _ _; trivial
        | cons t rest ih =>
          cases rest with
          | nil => intro _ _; trivial
          | cons t2 tl =>
            intro hlen hso
            refine ⟨?_, ih (fun u hu => hlen u (List.mem_cons_of_mem t hu)) hso.2⟩
            have hl1 := hlen t (List.mem_cons_self ..)
            have hl2 := hlen t2 (List.mem_cons_of_mem t (List.mem_cons_self ..))
            rw [mpolyExpCmp_add_right (by omega) (by omega)]; exact hso.1
      exact hs A.terms hlenA hcanA.2
  apply mpolyIsCanonical_ext (mpolyMulTerm_isCanonical c hlenA he) hcanT rfl
  intro exp
  exact mpolyCanon_coeffAt target exp

private theorem ca_mul_term_finish {ctx pool arena expPtr : BitVec 64} {st : PoolState}
    {ar : ArenaState} {nv : Nat} {expWs : List (BitVec 32)} {P R : Mem 64 → Prop} {mR0 m : Mem 64}
    (hR : R mR0)
    (hm : (MpolyCtxPtrs ctx pool arena st ar ⋆ P ⋆ optExpArrayAt expPtr nv expWs ⋆ Eq mR0) m) :
    (CaPolyCtxPtrs ctx pool arena st ar ⋆ P ⋆ optExpArrayAt expPtr nv expWs ⋆ R) m := by
  have h := sep_mono_r (fun _ heq => heq ▸ hR)
    (by framecalc using hm :
      ((MpolyCtxPtrs ctx pool arena st ar ⋆ P ⋆ optExpArrayAt expPtr nv expWs) ⋆ Eq mR0) m)
  change ((CaPolyCtxPtrs ctx pool arena st ar ⋆ P ⋆ optExpArrayAt expPtr nv expWs) ⋆ R) m at h
  framecalc using h

private theorem ca_mul_term_fail_loop {ctx pool arena resPtr cR2 eR2 expPtr : BitVec 64}
    {st stl : PoolState} {ar ar2 : ArenaState} {nv n1 al2 : Nat}
    {expWs : List (BitVec 32)} {csL : List (BitVec 64)} {esL : List (BitVec 32)}
    {dRes dRes2 : BitVec 64 → Prop} {mR0 ml : Mem 64} {R : Mem 64 → Prop} {Q : Post [i64]}
    (_hwfL : stl.Wf) (_hExtL : st.Extends stl) (_hwf2 : ar2.Wf) (_hExt02 : ar.Extends ar2)
    (_hCons02 : ar.Conserves ar2 dRes dRes2) (hn1Le : n1 ≤ al2) (hal2Lt : al2 < 2 ^ 56)
    (hnvLt : nv < 2 ^ 64) (hcsLL : csL.length = al2) (hesLL : esL.length = al2 * nv)
    (hDR2 : ∀ k, dRes2 k ↔ inRange resPtr 40 k ∨ inRange cR2 (8 * al2) k ∨
      inRange eR2 (4 * (al2 * nv)) k)
    (hR : R mR0)
    (hml : (MpolyCtxPtrs ctx pool arena stl ar2 ⋆
      cell64 resPtr cR2 ⋆ cell64 (resPtr + 8#64) eR2 ⋆
      cell64 (resPtr + 16#64) (BitVec.ofNat 64 n1) ⋆
      cell64 (resPtr + 24#64) (BitVec.ofNat 64 al2) ⋆
      cell64 (resPtr + 32#64) (BitVec.ofNat 64 nv) ⋆
      array64 cR2 csL ⋆ array (t := i32) eR2 esL ⋆
      optExpArrayAt expPtr nv expWs ⋆ Eq mR0) ml)
    (hQ0 : (CaPolyCtxPtrs ctx pool arena stl ar2 ⋆ WithDom (FmpzMpolySlot resPtr) dRes2 ⋆
      optExpArrayAt expPtr nv expWs ⋆ R) ml → Q (0#64, ()) ml) : Q (0#64, ()) ml := by
  have hBuf := fmpzMpolyBufAt_withDom_pack (m := ml) (p := resPtr) (cPtr := cR2)
    (ePtr := eR2) (nv := nv) (n := n1) (cs := csL) (es := esL) (D := dRes2)
    (by omega) (by omega) hnvLt (by rw [hesLL, hcsLL])
    (fun k => by rw [hDR2 k, hcsLL, hesLL])
    (by rw [hcsLL]; framecalc using hml)
  have hSl := withDom_mono_pred (P' := FmpzMpolySlot resPtr)
    (fun _ hb => fmpzMpolySlotCap_to_slot (fmpzMpolySlotCapNv_to_slotCap ⟨n1, csL, esL, rfl, hb⟩))
    hBuf
  exact hQ0 (ca_mul_term_finish hR (by framecalc using hSl))

/-- Domain-conserving `Reads`-mode WP proof for `fmpz_mpoly_mul_term`. -/
theorem fmpz_mpoly_mul_term_reads_dom_wp (Γ : Env)
    (hFit : Γ.Has "fmpz_mpoly_fit_length" fmpzMpolyFitLengthSpec)
    (hMulOom : Γ.Has "bi_mul" biMulOomSpec)
    (hExpAdd : Γ.Has "mpoly_exp_add" mpolyExpAddDisjSpec) :
    ∀ xs m Q X, fmpzMpolyMulTermReadsDomSpec xs m Q X →
      Func.wp Γ fmpz_mpoly_mul_term.body xs m Q X := by
  rintro ⟨ctx, resPtr, aPtr, cH, expPtr, ⟨⟩⟩ m Q X
    ⟨pool, arena, st, ar, A, zc, expWs, dRes, R, hwfSt, hwfAr, hnvALt, hdc, hexpLen, hm, hQ⟩
  let PR : Mem 64 → Prop := fun mR => FmpzMpolyReads st mR aPtr A ∧ R mR
  have hmPR : (CaPolyCtxPtrs ctx pool arena st ar ⋆ WithDom (FmpzMpolySlot resPtr) dRes ⋆
      optExpArrayAt expPtr A.nvars expWs ⋆ PR) m := hm
  rcases sep_iff.mp (by framecalc using hmPR :
      (PR ⋆ (CaPolyCtxPtrs ctx pool arena st ar ⋆ WithDom (FmpzMpolySlot resPtr) dRes ⋆
       optExpArrayAt expPtr A.nvars expWs)) m)
    with ⟨mR0, mMut, hu0, hd0, ⟨hRa, hR⟩, hmMut⟩
  have hmEq : (MpolyCtxPtrs ctx pool arena st ar ⋆ WithDom (FmpzMpolySlot resPtr) dRes ⋆
      optExpArrayAt expPtr A.nvars expWs ⋆ Eq mR0) m := by
    have h1 : (Eq mR0 ⋆ (MpolyCtxPtrs ctx pool arena st ar ⋆ WithDom (FmpzMpolySlot resPtr) dRes ⋆
        optExpArrayAt expPtr A.nvars expWs)) m :=
      sep_iff.mpr ⟨mR0, mMut, hu0, hd0, rfl, hmMut⟩
    framecalc using h1
  obtain ⟨hcanA, hu32A, hlenALt, cA, eA, hsA, hlenA, hdenA, hldCA0, hldEA0, hldLA0, hldNvA0,
    hldAi0, hrowA0⟩ := fmpzMpolyReads_unpack hRa
  have hlenEA : ∀ t ∈ A.terms, t.exp.length = A.nvars := fun t ht => (hcanA.1 t ht).2
  have hexpMapLen : (expWs.map BitVec.toNat).length = A.nvars := by simp [hexpLen]
  have hnvANat : (BitVec.ofNat 64 A.nvars).toNat = A.nvars := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnvALt]
  have hlenANat : (BitVec.ofNat 64 A.terms.length).toNat = A.terms.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨alRes, hmCap⟩ := fmpzMpolySlot_withDom_to_cap_b
    (by framecalc using hmEq : (WithDom (FmpzMpolySlot resPtr) dRes ⋆ _) m)
  obtain ⟨nvRes, hmNv⟩ := fmpzMpolySlotCap_withDom_to_nv_b hmCap
  have hmUnp0 := mpolyCtxPtrs_unpack (by framecalc using hmNv :
    (MpolyCtxPtrs ctx pool arena st ar ⋆ _) m)
  have hldNvA := loadVal_of_sep_eq_right (m := m) hldNvA0 (by framecalc using hmEq)
  have hldLenA := loadVal_of_sep_eq_right (m := m) hldLA0 (by framecalc using hmEq)
  dsimp only [Func.wp, fmpz_mpoly_mul_term, fmpz_mpoly_mul_term_body]
  wp_unfold; refine ⟨BitVec.ofNat 64 A.nvars, hldNvA, ?_⟩
  -- Join for zero result (`a->length == 0 || coeff == BI_ZERO`)
  refine wp_join0_same (A.terms = [] ∨ zc = 0) (fun _ hZeroCond => ?_) (fun Jz hJz => ?_)
  · wp_unfold
    obtain ⟨hnvRLt, hldNvR, hSameR, hDiffR⟩ := fmpzMpolySlotCapNv_zero_reset hwfAr hnvALt
      (by framecalc using hmUnp0 :
        (FlintArenaAt arena ar ⋆ WithDom (FmpzMpolySlotCapNv resPtr nvRes alRes) dRes ⋆ _) m)
    have hnvRNat : (BitVec.ofNat 64 nvRes).toNat = nvRes := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnvRLt]
    refine wp_join0 (fun m1 =>
        ∃ (ar1 : ArenaState) (al1 : Nat) (dRes1 : BitVec 64 → Prop),
          ar1.Wf ∧ ar.Extends ar1 ∧ ar.Conserves ar1 dRes dRes1 ∧
          storeOk m1 i64 (resPtr + 16#64) ∧
          (FlintArenaAt arena ar1 ⋆
           WithDom (FmpzMpolyAtCap st resPtr (mpolyZero A.nvars) al1) dRes1 ⋆
           cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
           optExpArrayAt expPtr A.nvars expWs ⋆ Eq mR0)
            (storeMem m1 i64 (resPtr + 16#64) 0#64))
      (fun _ m1 ⟨ar1, al1, dRes1, hwf1, hExt1, hCons1, hstL, hm1⟩ => by
        simp only [Blocks.get]; wp_unfold
        have hresEq := mpolyMulTerm_zero_eq_b hlenEA hexpMapLen hZeroCond
        have hAt := withDom_mono_pred (fun _ ha => fmpzMpolyAtCap_to_at ha)
          (by framecalc using hm1 :
            (WithDom (FmpzMpolyAtCap st resPtr (mpolyZero A.nvars) al1) dRes1 ⋆ _)
              (storeMem m1 i64 (resPtr + 16#64) 0#64))
        have hCtx := mpolyCtxPtrs_pack (m := storeMem m1 i64 (resPtr + 16#64) 0#64)
          (by framecalc using hAt)
        rw [hresEq] at hQ
        exact ⟨hstL, (hQ 1#64 st ar1 dRes1 _ (Or.inr rfl)
          ⟨hwfSt, PoolState.Extends.refl st, hwf1, hExt1⟩ hCons1).1 rfl
          (ca_mul_term_finish hR (by framecalc using hCtx))⟩)
      (fun J1 hJ1 => ?_)
    wp_unfold; refine ⟨BitVec.ofNat 64 nvRes, hldNvR, ?_⟩
    fbranch hnvNe hnvEq
    · have hneNat : nvRes ≠ A.nvars := fun h => hnvNe (by rw [h])
      obtain ⟨hs0, hs1, hs2, ar1, dRes1, hwf1, hExt1, hCons1, hm1⟩ := hDiffR hneNat
      have hst1 := hm1 st
      exact ⟨hs0, hs1, hJ1 _ ⟨ar1, 0, dRes1, hwf1, hExt1, hCons1, hs2, by framecalc using hst1⟩⟩
    · have heqNat : nvRes = A.nvars := by
        have := congrArg BitVec.toNat hnvEq; rw [hnvRNat, hnvANat] at this; exact this
      obtain ⟨hstL, hm1⟩ := hSameR heqNat
      have hst1 := hm1 st
      exact hJ1 m ⟨ar, alRes, dRes, hwfAr, ArenaState.Extends.refl ar,
        ArenaState.Conserves.refl ar dRes, hstL, by framecalc using hst1⟩
  · refine ⟨BitVec.ofNat 64 A.terms.length, hldLenA, ?_⟩
    fbranch hlenZ hlenNz
    · have hnil : A.terms = [] := List.eq_nil_of_length_eq_zero (by
        have := congrArg BitVec.toNat hlenZ; rw [hlenANat] at this; exact this)
      exact hJz (Or.inl hnil)
    · fbranch hcZ hcNz
      · exact hJz (Or.inr ((BigInt.Denotes.eq_one_iff hdc).mp hcZ))
      · have hcIntNz : zc ≠ 0 := fun h => hcNz ((BigInt.Denotes.eq_one_iff hdc).mpr h)
        obtain ⟨hnvRLt, hldNvR, hSameR, hDiffR⟩ := fmpzMpolySlotCapNv_align_nvars hwfAr hnvALt
          (by framecalc using hmUnp0 :
            (FlintArenaAt arena ar ⋆ WithDom (FmpzMpolySlotCapNv resPtr nvRes alRes) dRes ⋆ _) m)
        have hnvRNat : (BitVec.ofNat 64 nvRes).toNat = nvRes := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnvRLt]
        refine wp_join0 (fun m1 =>
          ∃ (ar1 : ArenaState) (n1 : Nat) (cs1 : List (BitVec 64)) (es1 : List (BitVec 32))
            (dRes1 : BitVec 64 → Prop),
            ar1.Wf ∧ ar.Extends ar1 ∧ ar.Conserves ar1 dRes dRes1 ∧
            (MpolyCtxPtrs ctx pool arena st ar1 ⋆
             WithDom (FmpzMpolyBufAt resPtr A.nvars n1 cs1 es1) dRes1 ⋆
             optExpArrayAt expPtr A.nvars expWs ⋆ Eq mR0) m1)
          (fun _ m1 ⟨ar1, n1, cs1, es1, dRes1, hwf1, hExt1, hCons1, hm1⟩ => ?_)
          (fun J1 hJ1 => ?_)
        · simp only [Blocks.get]; wp_unfold
          have hUnp1 := mpolyCtxPtrs_unpack (by framecalc using hm1 :
            (MpolyCtxPtrs ctx pool arena st ar1 ⋆ _) m1)
          have hldAr1 : loadVal m1 i64 (ctx + 8#64) = some arena :=
            loadVal_cell64 (by framecalc using hUnp1)
          have hldLenA1 := loadVal_of_sep_eq_right (m := m1) hldLA0 (by framecalc using hm1)
          refine ⟨arena, hldAr1, BitVec.ofNat 64 A.terms.length, hldLenA1, ?_⟩
          refine wp_call_spec hFit ?_; dsimp only [vals, Arg.val]
          refine ⟨ar1, A.nvars, n1, cs1, es1, dRes1, _, hwf1, by framecalc using hUnp1, ?_⟩
          dsimp only; intro rc ar2 cs2 es2 dRes2 m2 _ hwf2 hExt12 hCons12 _
          have hExt02 := ArenaState.Extends.trans hExt1 hExt12
          have hCons02 := ArenaState.Conserves.trans hExt1 hExt12 hwf2 hCons1 hCons12
          refine ⟨fun h1 _ hALe _ _ hm2 => ?_, fun h0 hdEq hm2 => ?_⟩
          · subst h1; rw [hlenANat] at hALe
            wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
            obtain ⟨cR2, eR2, hn1Le, hcs2Lt, _, hes2Len, hes2BytesLt, hDR2, hflatR2⟩ :=
              fmpzMpolyBufAt_withDom_unpack (by framecalc using hm2 :
                (WithDom (FmpzMpolyBufAt resPtr A.nvars n1 cs2 es2) dRes2 ⋆ _) m2)
            have hldPool : loadVal m2 i64 ctx = some pool :=
              loadVal_cell64 (by framecalc using hflatR2)
            let targetTerms : List MpolyTerm := A.terms.map fun t =>
              ⟨t.coeff * zc, mpolyExpAdd t.exp (expWs.map BitVec.toNat)⟩
            have hFailLoop : ∀ (stl : PoolState) (csL : List (BitVec 64)) (esL : List (BitVec 32))
                (ml : Mem 64), stl.Wf → st.Extends stl → csL.length = cs2.length →
                esL.length = cs2.length * A.nvars →
                (MpolyCtxPtrs ctx pool arena stl ar2 ⋆
                 cell64 resPtr cR2 ⋆ cell64 (resPtr + 8#64) eR2 ⋆
                 cell64 (resPtr + 16#64) (BitVec.ofNat 64 n1) ⋆
                 cell64 (resPtr + 24#64) (BitVec.ofNat 64 cs2.length) ⋆
                 cell64 (resPtr + 32#64) (BitVec.ofNat 64 A.nvars) ⋆
                 array64 cR2 csL ⋆ array (t := i32) eR2 esL ⋆
                 optExpArrayAt expPtr A.nvars expWs ⋆ Eq mR0) ml → Q (0#64, ()) ml :=
              fun stl csL esL ml hwfL hExtL hcsLL hesLL hml =>
                ca_mul_term_fail_loop hwfL hExtL hwf2 hExt02 hCons02 hn1Le hcs2Lt hnvALt hcsLL
                  hesLL (fun k => by rw [hDR2 k, hes2Len]) hR hml
                  ((hQ 0#64 stl ar2 dRes2 ml (Or.inl rfl)
                    ⟨hwfL, hExtL, hwf2, hExt02⟩ hCons02).2 rfl)
            refine ⟨pool, hldPool, ?_⟩
            fwhile_vars (μ := fun i => A.terms.length - i.toNat)
              (inv := fun i ml =>
                ∃ (stl : PoolState) (csL : List (BitVec 64)) (esL : List (BitVec 32)),
                  stl.Wf ∧ st.Extends stl ∧ i.toNat ≤ A.terms.length ∧
                  csL.length = cs2.length ∧ esL.length = cs2.length * A.nvars ∧
                  BigIntListDenotes stl (csL.take i.toNat)
                    ((targetTerms.take i.toNat).map (·.coeff)) ∧
                  esL.take (i.toNat * A.nvars) =
                    (mpolyEncodeExps targetTerms).take (i.toNat * A.nvars) ∧
                  mpolyExpsU32 (targetTerms.take i.toNat) ∧
                  (MpolyCtxPtrs ctx pool arena stl ar2 ⋆
                   cell64 resPtr cR2 ⋆ cell64 (resPtr + 8#64) eR2 ⋆
                   cell64 (resPtr + 16#64) (BitVec.ofNat 64 n1) ⋆
                   cell64 (resPtr + 24#64) (BitVec.ofNat 64 cs2.length) ⋆
                   cell64 (resPtr + 32#64) (BitVec.ofNat 64 A.nvars) ⋆
                   array64 cR2 csL ⋆ array (t := i32) eR2 esL ⋆
                   optExpArrayAt expPtr A.nvars expWs ⋆ Eq mR0) ml)
            · rintro ⟨stl, csL, esL, hwfL, hExtL, hile, hcsLL, hesLL, hdenPref, htkE, hu32Pref, hml⟩
              have hldLA := loadVal_of_sep_eq_right (m := ml) hldLA0 (by framecalc using hml)
              wp_unfold; refine ⟨BitVec.ofNat 64 A.terms.length, hldLA, ?_⟩
              fbranch hilt hige
              · rw [hlenANat] at hilt
                have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
                  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                    Nat.mod_eq_of_lt (by omega)]
                have hldCA := loadVal_of_sep_eq_right (m := ml) hldCA0 (by framecalc using hml)
                have hldAi :=
                  loadVal_of_sep_eq_right (m := ml) (hldAi0 i hilt) (by framecalc using hml)
                have hdAi : BigInt.Denotes stl (hsA[i.toNat]'(by omega))
                    (A.terms[i.toNat]'hilt).coeff := by
                  have h := BigIntListDenotes.getElem (BigIntListDenotes.mono hExtL hdenA) i.toNat
                    (by omega) (by simp [hilt])
                  simpa [List.getElem_map] using h
                fjoin_vars (inv := fun ch ml1 =>
                  ∃ stl1 : PoolState,
                    stl1.Wf ∧ stl.Extends stl1 ∧
                    (ch = 0#64 ∨ BigInt.Denotes stl1 ch ((A.terms[i.toNat]'hilt).coeff * zc)) ∧
                    (MpolyCtxPtrs ctx pool arena stl1 ar2 ⋆
                     cell64 resPtr cR2 ⋆ cell64 (resPtr + 8#64) eR2 ⋆
                     cell64 (resPtr + 16#64) (BitVec.ofNat 64 n1) ⋆
                     cell64 (resPtr + 24#64) (BitVec.ofNat 64 cs2.length) ⋆
                     cell64 (resPtr + 32#64) (BitVec.ofNat 64 A.nvars) ⋆
                     array64 cR2 csL ⋆ array (t := i32) eR2 esL ⋆
                     optExpArrayAt expPtr A.nvars expWs ⋆ Eq mR0) ml1)
                · rintro ⟨stl1, hwfL1, hExtL1, hchRes, hml1⟩
                  have hExt01 := PoolState.Extends.trans hExtL hExtL1
                  fbranch hch0 hchNz
                  · exact hFailLoop stl1 csL esL ml1 hwfL1 hExt01 hcsLL hesLL hml1
                  · have hdch : BigInt.Denotes stl1 ch ((A.terms[i.toNat]'hilt).coeff * zc) :=
                      hchRes.elim (fun h => absurd h hchNz) id
                    have hldCR : loadVal ml1 i64 resPtr = some cR2 :=
                      loadVal_cell64 (by framecalc using hml1)
                    obtain ⟨hstC, hml1a⟩ := array64_store_idx_mp (i := i) (v := ch)
                      (by omega) (by framecalc using hml1 : (array64 cR2 csL ⋆ _) ml1)
                    have hdenPref' : BigIntListDenotes stl1
                        ((csL.set i.toNat ch).take (i + 1#64).toNat)
                        ((targetTerms.take (i + 1#64).toNat).map (·.coeff)) := by
                      rw [hi1, List.take_succ_eq_append_getElem (by simp [hcsLL]; omega),
                        List.getElem_set_self, list_take_set_of_le_b (Nat.le_refl _),
                        List.take_succ_eq_append_getElem (by simp [targetTerms, hilt]),
                        List.map_append, List.map_cons, List.map_nil]
                      exact BigIntListDenotes.append (BigIntListDenotes.mono hExtL1 hdenPref)
                        ⟨by simpa [targetTerms] using hdch, trivial⟩
                    refine ⟨cR2, hldCR, hstC, ?_⟩
                    refine wp_join0 (fun ml2 =>
                      ∃ esL' : List (BitVec 32),
                        esL'.length = cs2.length * A.nvars ∧
                        esL'.take ((i.toNat + 1) * A.nvars) =
                          (mpolyEncodeExps targetTerms).take ((i.toNat + 1) * A.nvars) ∧
                        mpolyExpsU32 (targetTerms.take (i.toNat + 1)) ∧
                        (MpolyCtxPtrs ctx pool arena stl1 ar2 ⋆
                         cell64 resPtr cR2 ⋆ cell64 (resPtr + 8#64) eR2 ⋆
                         cell64 (resPtr + 16#64) (BitVec.ofNat 64 n1) ⋆
                         cell64 (resPtr + 24#64) (BitVec.ofNat 64 cs2.length) ⋆
                         cell64 (resPtr + 32#64) (BitVec.ofNat 64 A.nvars) ⋆
                         array64 cR2 (csL.set i.toNat ch) ⋆ array (t := i32) eR2 esL' ⋆
                         optExpArrayAt expPtr A.nvars expWs ⋆ Eq mR0) ml2)
                      (fun _ ml2 ⟨esL', hesL'L, htkE', hu32', hml2⟩ => by
                        simp only [Blocks.get]; wp_unfold
                        exact hBack (i + 1#64) ml2 (by omega)
                          ⟨stl1, csL.set i.toNat ch, esL', hwfL1, hExt01, by omega, by simp [hcsLL],
                           hesL'L, hdenPref', by rw [hi1]; exact htkE', by rw [hi1]; exact hu32',
                           hml2⟩)
                      (fun J2 hJ2 => ?_)
                    fbranch hnvPos hnvZero
                    · have hnvGt0 : 0 < A.nvars := by rw [← hnvANat]; exact hnvPos
                      have hldER : loadVal (storeMem ml1 i64 (cR2 + i * 8#64) ch)
                          i64 (resPtr + 8#64) = some eR2 :=
                        loadVal_cell64 (by framecalc using hml1a)
                      have hldEA := loadVal_of_sep_eq_right
                        (m := storeMem ml1 i64 (cR2 + i * 8#64) ch)
                        hldEA0 (by framecalc using hml1a)
                      have hsumNv : i.toNat * A.nvars + A.nvars = (i.toNat + 1) * A.nvars := by
                        rw [Nat.add_mul, Nat.one_mul]
                      have hbR : (i.toNat + 1) * A.nvars ≤ cs2.length * A.nvars :=
                        Nat.mul_le_mul_right A.nvars (by omega)
                      have hptrR : eR2 + i * BitVec.ofNat 64 A.nvars * (4 : BitVec 64) =
                          eR2 + BitVec.ofNat 64 (4 * (i.toNat * A.nvars)) := by
                        congr 1; apply BitVec.eq_of_toNat_eq
                        rw [BitVec.toNat_mul, BitVec.toNat_mul, hnvANat,
                          show (4 : BitVec 64).toNat = 4 from rfl, BitVec.toNat_ofNat,
                          Nat.mod_eq_of_lt (by rw [hes2Len] at hes2BytesLt; omega),
                          Nat.mod_eq_of_lt (by rw [hes2Len] at hes2BytesLt; omega),
                          Nat.mod_eq_of_lt (by rw [hes2Len] at hes2BytesLt; omega), Nat.mul_comm]
                      have hFocR := array32_slice_focus (a := eR2) (xs := esL)
                        (off := i.toNat * A.nvars) (len := A.nvars) (by rw [hesLL]; omega)
                      have hOptArr : optExpArrayAt expPtr A.nvars expWs =
                          array (t := i32) expPtr expWs := by
                        unfold optExpArrayAt; simp [show A.nvars ≠ 0 by omega]
                      have hmF := hml1a; rw [hFocR, hOptArr] at hmF
                      obtain ⟨mRestR, hmFocAll, hUnfoc⟩ := sep_focus_reads_array32
                        (m := storeMem ml1 i64 (cR2 + i * 8#64) ch)
                        (hrowA0 hnvALt i hilt) (by framecalc using hmF)
                      let rowA : List (BitVec 32) :=
                        (A.terms[i.toNat]'hilt).exp.map (BitVec.ofNat 32)
                      have hrowALen : rowA.length = A.nvars := by
                        simp [rowA, (hcanA.1 _ (List.getElem_mem hilt)).2]
                      have hdecA : rowA.map BitVec.toNat = (A.terms[i.toNat]'hilt).exp :=
                        bv32_map_ofNat_toNat (hu32A _ (List.getElem_mem hilt))
                      refine ⟨eR2, hldER, eA, hldEA, ?_⟩
                      wp_unfold; refine wp_call_spec hExpAdd ?_; dsimp only [vals, Arg.val]
                      rw [hptrR]
                      refine ⟨(esL.drop (i.toNat * A.nvars)).take A.nvars, rowA, expWs, _,
                        by rw [List.length_take_of_le (by rw [List.length_drop, hesLL]; omega),
                              hnvANat],
                        by rw [hrowALen, hnvANat], by rw [hexpLen, hnvANat],
                        by framecalc using hmFocAll, ?_⟩
                      dsimp only; intro rcE dst' ml2 _ hdstLen
                      have hdst'Len : dst'.length = A.nvars := by rw [hdstLen, hnvANat]
                      let esL' := esL.take (i.toNat * A.nvars) ++ dst' ++
                        esL.drop (i.toNat * A.nvars + A.nvars)
                      have hesL'Len : esL'.length = cs2.length * A.nvars := by
                        dsimp only [esL']; rw [List.length_append, List.length_append,
                          List.length_take_of_le (by omega), List.length_drop, hesLL,
                          hdst'Len]; omega
                      have hRep := array32_slice_repack (a := eR2) (xs := esL) (ys := dst')
                        (off := i.toNat * A.nvars) (len := A.nvars) (by rw [hesLL]; omega) hdst'Len
                      refine ⟨fun h1 hfit hmap hml2 => ?_, fun h0 hml2 => ?_⟩
                      · subst h1; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
                        have hml2R := hUnfoc _ ml2 (by framecalc using hml2)
                        have hml2' : (MpolyCtxPtrs ctx pool arena stl1 ar2 ⋆
                            cell64 resPtr cR2 ⋆ cell64 (resPtr + 8#64) eR2 ⋆
                            cell64 (resPtr + 16#64) (BitVec.ofNat 64 n1) ⋆
                            cell64 (resPtr + 24#64) (BitVec.ofNat 64 cs2.length) ⋆
                            cell64 (resPtr + 32#64) (BitVec.ofNat 64 A.nvars) ⋆
                            array64 cR2 (csL.set i.toNat ch) ⋆ array (t := i32) eR2 esL' ⋆
                            optExpArrayAt expPtr A.nvars expWs ⋆ Eq mR0) ml2 := by
                          rw [hOptArr]; dsimp only [esL']; rw [← hRep]; framecalc using hml2R
                        have hdstEq : dst' =
                            (mpolyExpAdd (A.terms[i.toNat]'hilt).exp
                              (expWs.map BitVec.toNat)).map (BitVec.ofNat 32) := by
                          rw [← hdecA, ← hmap, bv32_map_toNat_ofNat]
                        have hlenT : ∀ t ∈ targetTerms, t.exp.length = A.nvars := by
                          intro t ht; simp only [targetTerms, List.mem_map] at ht
                          rcases ht with ⟨u, hu, rfl⟩
                          rw [mpolyExpAdd_length _ _ (by rw [hlenEA u hu, hexpMapLen]), hlenEA u hu]
                        have hrowEq : dst' = ((mpolyEncodeExps targetTerms).drop
                            (i.toNat * A.nvars)).take A.nvars := by
                          have h := mpolyEncodeExps_row (eTail := []) hlenT i.toNat
                            (by simp [targetTerms, hilt])
                          simpa [targetTerms, hdstEq] using h.symm
                        have htkE' : esL'.take ((i.toNat + 1) * A.nvars) =
                            (mpolyEncodeExps targetTerms).take ((i.toNat + 1) * A.nvars) := by
                          have hprefLen : (esL.take (i.toNat * A.nvars) ++ dst').length =
                              i.toNat * A.nvars + A.nvars := by
                            rw [List.length_append, List.length_take_of_le (by omega), hdst'Len]
                          rw [← hsumNv, show esL' = (esL.take (i.toNat * A.nvars) ++ dst') ++
                              esL.drop (i.toNat * A.nvars + A.nvars) from rfl,
                            List.take_left' hprefLen, htkE, hrowEq, ← List.take_add]
                        have hu32' : mpolyExpsU32 (targetTerms.take (i.toNat + 1)) := by
                          intro u hu x hx
                          rw [List.take_succ_eq_append_getElem (by simp [targetTerms, hilt])] at hu
                          rcases List.mem_append.mp hu with hprev | hlast
                          · exact hu32Pref u hprev x hx
                          · simp only [List.mem_singleton] at hlast; subst hlast
                            simp only [targetTerms, List.getElem_map] at hx
                            rw [← hdecA, ← hmap, List.mem_map] at hx
                            rcases hx with ⟨w, _, rfl⟩; exact BitVec.isLt w
                        exact hJ2 ml2 ⟨esL', hesL'Len, htkE', hu32', hml2'⟩
                      · subst h0; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
                        have hml2R := hUnfoc _ ml2 (by framecalc using hml2)
                        have hml2' : (MpolyCtxPtrs ctx pool arena stl1 ar2 ⋆
                            cell64 resPtr cR2 ⋆ cell64 (resPtr + 8#64) eR2 ⋆
                            cell64 (resPtr + 16#64) (BitVec.ofNat 64 n1) ⋆
                            cell64 (resPtr + 24#64) (BitVec.ofNat 64 cs2.length) ⋆
                            cell64 (resPtr + 32#64) (BitVec.ofNat 64 A.nvars) ⋆
                            array64 cR2 (csL.set i.toNat ch) ⋆ array (t := i32) eR2 esL' ⋆
                            optExpArrayAt expPtr A.nvars expWs ⋆ Eq mR0) ml2 := by
                          rw [hOptArr]; dsimp only [esL']; rw [← hRep]; framecalc using hml2R
                        exact hFailLoop stl1 (csL.set i.toNat ch) esL' ml2 hwfL1 hExt01
                          (by simp [hcsLL]) hesL'Len hml2'
                    · have hnv0 : A.nvars = 0 := by
                        have : (BitVec.ofNat 64 A.nvars).toNat = 0 := by simpa using hnvZero
                        rw [hnvANat] at this; exact this
                      have hu32' : mpolyExpsU32 (targetTerms.take (i.toNat + 1)) := by
                        intro u hu x hx
                        have hlenU : u.exp.length = 0 := by
                          have hmT := List.mem_of_mem_take hu
                          simp only [targetTerms, List.mem_map] at hmT
                          rcases hmT with ⟨v, hv, rfl⟩
                          rw [mpolyExpAdd_length _ _ (by rw [hlenEA v hv, hexpMapLen]),
                            hlenEA v hv, hnv0]
                        rw [List.eq_nil_of_length_eq_zero hlenU] at hx; cases hx
                      exact hJ2 (storeMem ml1 i64 (cR2 + i * 8#64) ch)
                        ⟨esL, hesLL, by simp [hnv0], hu32', by framecalc using hml1a⟩
                · fbranch hcEq1 hcNe1
                  · have hcVal1 : zc = 1 := (BigInt.Denotes.eq_three_iff hdc).mp hcEq1
                    refine ⟨cA, hldCA, hsA[i.toNat]'(by omega), hldAi, ?_⟩
                    exact hJ (hsA[i.toNat]'(by omega)) ml
                      ⟨stl, hwfL, PoolState.Extends.refl stl,
                       Or.inr (by rw [hcVal1, Int.mul_one]; exact hdAi), hml⟩
                  · have hUnpL := mpolyCtxPtrs_unpack (by framecalc using hml :
                      (MpolyCtxPtrs ctx pool arena stl ar2 ⋆ _) ml)
                    refine ⟨cA, hldCA, hsA[i.toNat]'(by omega), hldAi, ?_⟩
                    refine wp_call_spec hMulOom ?_; dsimp only [vals, Arg.val]
                    refine ⟨stl, (A.terms[i.toNat]'hilt).coeff, zc, _, hwfL, hdAi,
                      BigInt.Denotes.mono hExtL hdc, by framecalc using hUnpL, ?_⟩
                    dsimp only; intro res stl1 ml1 hwf1 hExtL1 hres hml1
                    have hCtx1 := mpolyCtxPtrs_pack (ctxPtr := ctx) (m := ml1)
                      (by framecalc using hml1)
                    exact hJ res ml1 ⟨stl1, hwf1, hExtL1, hres, by framecalc using hCtx1⟩
              · rw [hlenANat] at hige
                have hiEq : i.toNat = A.terms.length := by omega
                rw [hiEq] at hdenPref htkE hu32Pref
                have hResDir := mpolyMulTerm_direct_nz_b hcanA hexpMapLen hcIntNz
                have hcanRes := mpolyMulTerm_isCanonical zc hlenEA hexpMapLen
                have htLen : targetTerms.length = A.terms.length := by simp [targetTerms]
                have hlenT : ∀ t ∈ targetTerms, t.exp.length = A.nvars := by
                  intro t ht; simp only [targetTerms, List.mem_map] at ht
                  rcases ht with ⟨u, hu, rfl⟩
                  rw [mpolyExpAdd_length _ _ (by rw [hlenEA u hu, hexpMapLen]), hlenEA u hu]
                rw [← htLen, List.take_length] at hdenPref hu32Pref
                rw [htLen] at hdenPref
                rw [← htLen, ← mpolyEncodeExps_length hlenT, List.take_length] at htkE
                rw [mpolyEncodeExps_length hlenT, htLen] at htkE
                obtain ⟨hstL, hmlEnd⟩ := store_cell64 (m := ml) (BitVec.ofNat 64 A.terms.length)
                  (by framecalc using hml : (cell64 (resPtr + 16#64) (BitVec.ofNat 64 n1) ⋆ _) ml)
                have hcsSp : csL = csL.take A.terms.length ++ csL.drop A.terms.length :=
                  (List.take_append_drop _ _).symm
                have hesSp : esL = mpolyEncodeExps targetTerms ++
                    esL.drop (A.terms.length * A.nvars) := by
                  rw [← htkE, List.take_append_drop]
                have hpack : (WithDom (FmpzMpolyAtCap stl resPtr
                    (mpolyMulTermSpec A zc (expWs.map BitVec.toNat)) cs2.length) dRes2 ⋆
                    (MpolyCtxPtrs ctx pool arena stl ar2 ⋆
                     optExpArrayAt expPtr A.nvars expWs ⋆ Eq mR0))
                    (storeMem ml i64 (resPtr + 16#64) (BitVec.ofNat 64 A.terms.length)) := by
                  rw [hcsSp, hesSp] at hmlEnd
                  exact fmpzMpolyAtCap_withDom_pack (p := resPtr) (cPtr := cR2) (ePtr := eR2)
                    (hs := csL.take A.terms.length) (cTail := csL.drop A.terms.length)
                    (eTail := esL.drop (A.terms.length * A.nvars))
                    hcanRes (by rw [hResDir]; exact hu32Pref)
                    (by rw [hResDir]; exact hnvALt)
                    (by rw [hResDir, List.length_take_of_le (by omega)]; exact htLen.symm)
                    (by rw [List.length_take_of_le (by omega), List.length_drop, hcsLL]; omega)
                    hcs2Lt
                    (by rw [hResDir, List.length_drop, List.length_drop, hesLL, hcsLL, Nat.sub_mul])
                    (by rw [hResDir]; exact hdenPref)
                    (by intro k; rw [hDR2 k, hResDir, hes2Len])
                    (by rw [hResDir]; framecalc using hmlEnd)
                have hAt := withDom_mono_pred (fun _ ha => fmpzMpolyAtCap_to_at ha) hpack
                exact ⟨BitVec.ofNat 64 A.terms.length, hldLA, hstL,
                  (hQ 1#64 stl ar2 dRes2 _ (Or.inr rfl)
                    ⟨hwfL, hExtL, hwf2, hExt02⟩ hCons02).1 rfl
                    (ca_mul_term_finish hR (by framecalc using hAt))⟩
            · wp_unfold
              have hCtx2 := mpolyCtxPtrs_pack (ctxPtr := ctx) (m := m2) (by framecalc using hflatR2)
              exact hJ 0#64 m2 ⟨st, cs2, es2, hwfSt, PoolState.Extends.refl st, Nat.zero_le _,
                rfl, hes2Len, by simp [BigIntListDenotes], by simp,
                fun _ h => by simp at h, by framecalc using hCtx2⟩
          · subst h0; subst hdEq
            wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
            have hCtx2 := mpolyCtxPtrs_pack (ctxPtr := ctx) (m := m2) (by framecalc using hm2)
            have hSl2 := withDom_mono_pred (P' := FmpzMpolySlot resPtr)
              (fun _ hb => fmpzMpolySlotCap_to_slot (fmpzMpolySlotCapNv_to_slotCap
                ⟨n1, cs1, es1, rfl, hb⟩))
              (by framecalc using hCtx2 :
                (WithDom (FmpzMpolyBufAt resPtr A.nvars n1 cs1 es1) dRes2 ⋆ _) m2)
            exact (hQ 0#64 st ar2 dRes2 m2 (Or.inl rfl)
              ⟨hwfSt, PoolState.Extends.refl st, hwf2, hExt02⟩ hCons02).2 rfl
              (ca_mul_term_finish hR (by framecalc using hSl2))
        · wp_unfold; refine ⟨BitVec.ofNat 64 nvRes, hldNvR, ?_⟩
          fbranch hnvNe hnvEq
          · have hneNat : nvRes ≠ A.nvars := fun h => hnvNe (by rw [h])
            obtain ⟨hs0, hs1, hs2, ar1, dRes1, hwf1, hExt1, hCons1, hm1⟩ := hDiffR hneNat
            let m2 := storeMem (storeMem (storeMem m i64 (resPtr + 32#64)
              (BitVec.ofNat 64 A.nvars)) i64 (resPtr + 24#64) 0#64) i64 (resPtr + 16#64) 0#64
            have hCtx1 := mpolyCtxPtrs_pack (ctxPtr := ctx) (m := m2)
              (by dsimp only [m2]; framecalc using hm1)
            have hBuf := slotCapNv_zero_to_bufAt_wd hnvALt (by framecalc using hCtx1 :
              (WithDom (FmpzMpolySlotCapNv resPtr A.nvars 0) dRes1 ⋆
                (MpolyCtxPtrs ctx pool arena st ar1 ⋆ optExpArrayAt expPtr A.nvars expWs ⋆
                 Eq mR0)) m2)
            exact ⟨hs0, hs1, hs2, hJ1 m2 ⟨ar1, 0, [], [], dRes1, hwf1, hExt1, hCons1,
              by framecalc using hBuf⟩⟩
          · have heqNat : nvRes = A.nvars := by
              have := congrArg BitVec.toNat hnvEq; rw [hnvRNat, hnvANat] at this; exact this
            have hmSame := hSameR heqNat
            have hCtx0 := mpolyCtxPtrs_pack (ctxPtr := ctx) (m := m) (by framecalc using hmSame)
            obtain ⟨n0, cs0, es0, hBuf⟩ := slotCapNv_to_bufAt_wd
              (by framecalc using hCtx0 :
                (WithDom (FmpzMpolySlotCapNv resPtr A.nvars alRes) dRes ⋆
                  (MpolyCtxPtrs ctx pool arena st ar ⋆ optExpArrayAt expPtr A.nvars expWs ⋆
                   Eq mR0)) m)
            exact hJ1 m ⟨ar, n0, cs0, es0, dRes, hwfAr, ArenaState.Extends.refl ar,
              ArenaState.Conserves.refl ar dRes, by framecalc using hBuf⟩

private theorem array32_eq_optExpArrayAt {p : BitVec 64} {nv : Nat} {es : List (BitVec 32)}
    (hlen : es.length = nv) : array (t := i32) p es = optExpArrayAt p nv es := by
  unfold optExpArrayAt; by_cases h0 : nv = 0
  · have hes0 : es = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp only [h0, ↓reduceIte, hes0]; exact array_nil (t := i32) p
  · simp only [h0, ↓reduceIte]

/-- Calcium-dependency WP proof for `fmpz_mpoly_mul_term` (`Reads` mode). -/
theorem fmpz_mpoly_mul_term_ca_wp (Γ : Env)
    (hFit : Γ.Has "fmpz_mpoly_fit_length" fmpzMpolyFitLengthSpec)
    (hMulOom : Γ.Has "bi_mul" biMulOomSpec)
    (hExpAdd : Γ.Has "mpoly_exp_add" mpolyExpAddDisjSpec) :
    ∀ xs m Q X, CaDeps.fmpzMpolyMulTermSpec xs m Q X →
      Func.wp Γ fmpz_mpoly_mul_term.body xs m Q X := by
  rintro ⟨ctx, resPtr, aPtr, cH, expPtr, ⟨⟩⟩ m Q X
    ⟨pool, arena, st, ar, A, zc, es, R, hwfSt, hwfAr, hdc, hesLen, hm, hQ⟩
  let PR : Mem 64 → Prop := fun mR => FmpzMpolyReads st mR aPtr A ∧ R mR
  have hmPR : (CaPolyCtxPtrs ctx pool arena st ar ⋆ FmpzMpolySlot resPtr ⋆
      array (t := i32) expPtr es ⋆ PR) m := hm
  have hnvALt : A.nvars < 2 ^ 64 := by
    have h : (MpolyCtxPtrs ctx pool arena st ar ⋆ FmpzMpolySlot resPtr ⋆
        array (t := i32) expPtr es ⋆ PR) m := hmPR
    have hUnp := mpolyCtxPtrs_unpack (m := m) (by framecalc using h)
    have hbytes := array32_sep_cell64_lt (by framecalc using hUnp :
      (cell64 ctx pool ⋆ array (t := i32) expPtr es ⋆ _) m)
    omega
  have hcanA : mpolyIsCanonical A := by
    rcases sep_iff.mp (by framecalc using hmPR : (PR ⋆ _) m) with ⟨_, _, _, _, ⟨hRa, _⟩, _⟩
    exact (fmpzMpolyReads_unpack hRa).1
  rw [array32_eq_optExpArrayAt hesLen] at hmPR
  rcases sep_iff.mp (by framecalc using hmPR :
      (FmpzMpolySlot resPtr ⋆ (CaPolyCtxPtrs ctx pool arena st ar ⋆
       optExpArrayAt expPtr A.nvars es ⋆ PR)) m)
    with ⟨mRes, mRest, hu, hd, hSl, hRest⟩
  have hmWd : (CaPolyCtxPtrs ctx pool arena st ar ⋆
      WithDom (FmpzMpolySlot resPtr) (fun k => k ∈ mRes) ⋆
      optExpArrayAt expPtr A.nvars es ⋆ PR) m := by
    have h1 : (WithDom (FmpzMpolySlot resPtr) (fun k => k ∈ mRes) ⋆
        (CaPolyCtxPtrs ctx pool arena st ar ⋆ optExpArrayAt expPtr A.nvars es ⋆ PR)) m :=
      sep_iff.mpr ⟨mRes, mRest, hu, hd, ⟨hSl, fun _ => Iff.rfl⟩, hRest⟩
    framecalc using h1
  refine fmpz_mpoly_mul_term_reads_dom_wp Γ hFit hMulOom hExpAdd
    (ctx, resPtr, aPtr, cH, expPtr, ()) m Q X
    ⟨pool, arena, st, ar, A, zc, es, fun k => k ∈ mRes, R, hwfSt, hwfAr, hnvALt, hdc, hesLen,
     hmWd, ?_⟩
  dsimp only; intro rc st' ar' dRes' m' hrc hStep _
  have hOptBack : ∀ (P' : Mem 64 → Prop) (m1 : Mem 64),
      (CaPolyCtxPtrs ctx pool arena st' ar' ⋆ WithDom P' dRes' ⋆
       optExpArrayAt expPtr A.nvars es ⋆ R) m1 →
      (CaPolyCtxPtrs ctx pool arena st' ar' ⋆ P' ⋆ array (t := i32) expPtr es ⋆ R) m1 := by
    intro P' m1 hm1
    have h1 := sep_mono (P' := P') (fun _ hw => hw.1)
      (by framecalc using hm1 : (WithDom P' dRes' ⋆ _) m1)
    rw [array32_eq_optExpArrayAt hesLen]; framecalc using h1
  refine ⟨fun h1 hm' => ?_, fun h0 hm' => ?_⟩
  · exact (hQ rc st' ar' (mpolyMulTermSpec A zc (es.map BitVec.toNat)) m' hrc hStep).1 h1 rfl
      (evalMpolyC_mulTerm (fun t ht => (hcanA.1 t ht).2) (by simp [hesLen]))
      (hOptBack _ m' hm')
  · exact (hQ rc st' ar' A m' hrc hStep).2 h0 (hOptBack _ m' hm')

#assert_std3 mpoly_exp_cmp_reads_wp
#assert_std3 mpoly_exp_add_reads_wp
#assert_std3 fmpzMpolyOne_le_ca
#assert_std3 fmpzMpolySortCombine_le_ca
#assert_std3 fmpzMpolyIsOne_le_ca
#assert_std3 fmpz_mpoly_is_one_ca_wp
#assert_std3 fmpz_mpoly_equal_ca_wp
#assert_std3 fmpz_mpoly_set_reads_dom_wp
#assert_std3 fmpz_mpoly_set_ca_wp
#assert_std3 fmpz_mpoly_neg_reads_dom_wp
#assert_std3 fmpz_mpoly_neg_ca_wp
#assert_std3 fmpz_mpoly_mul_term_reads_dom_wp
#assert_std3 fmpz_mpoly_mul_term_ca_wp

end

end LeanQbe.T.Examples.Flint.Proofs
