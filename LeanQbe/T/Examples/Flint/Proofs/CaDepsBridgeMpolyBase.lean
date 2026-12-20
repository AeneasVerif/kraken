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
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyMul
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyQCore
import LeanQbe.T.Std.BigNum.Proofs.BigIntMath
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation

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
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Src.FmpzMpoly
open LeanQbe.T.Examples.Flint.Spec
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext

private theorem sep_eq_r_R {P R : Mem 64 → Prop} {m0 m : Mem 64} (hR : R m0)
    (h : (Eq m0 ⋆ P) m) : (R ⋆ P) m := sep_mono (fun _ heq => heq ▸ hR) h

private theorem mpb_add1_lt64_of_bv {v nvars : BitVec 64} (h : v.toNat < nvars.toNat) :
    v.toNat + 1 < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h) (BitVec.isLt nvars)

private theorem mpb_add1_bv {v nvars : BitVec 64} (h : v.toNat < nvars.toNat) :
    (v + 1#64).toNat = v.toNat + 1 :=
  fk_add1_tn (mpb_add1_lt64_of_bv h)

private theorem mpb_bv32_zext64 (x : BitVec 32) : (x.zeroExtend 64).toNat = x.toNat := by
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt x) (by decide))

private theorem mpb_bv32_add_lt64 (x y : BitVec 32) : x.toNat + y.toNat < 2 ^ 64 :=
  Nat.lt_trans (Nat.add_lt_add (BitVec.isLt x) (BitVec.isLt y)) (by decide)

private theorem mpb_le_ff_lt32 {x : Nat} (h : x ≤ 0xFFFFFFFF) : x < 2 ^ 32 :=
  Nat.lt_of_le_of_lt h (by decide)

private theorem mpb_lt_of_mul4_lt64 {x : Nat} (h : 4 * x < 2 ^ 64) : x < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left x (by decide)) h

private theorem mpb_sub_succ_add1 {v k : Nat} (h : k + 1 ≤ v) : v - (k + 1) + 1 = v - k := by
  rw [← Nat.sub_sub, Nat.sub_add_cancel (Nat.sub_pos_of_lt h)]

private theorem mpb_sub_lt {v k : Nat} (h : k + 1 ≤ v) : v - (k + 1) < v :=
  Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ k) h) (Nat.zero_lt_succ k)

private theorem mpb_le_sub_of_add_le {a b c : Nat} (h : a + b ≤ c) : b ≤ c - a := by
  rw [Nat.add_comm] at h; exact Nat.le_sub_of_add_le h

private theorem mpb_es_splice_len {esL row : List (BitVec 32)} {off nv total : Nat}
    (hesL : esL.length = total) (hrow : row.length = nv) (hb : off + nv ≤ total) :
    (esL.take off ++ row ++ esL.drop (off + nv)).length = total := by
  have hoff : off ≤ esL.length := hesL.symm ▸ Nat.le_trans (Nat.le_add_right off nv) hb
  rw [List.length_append, List.length_append, List.length_take_of_le hoff, hrow,
    List.length_drop, hesL, Nat.add_sub_of_le hb]

private theorem mpb_row_add_le {i len nv : Nat} (hi : i < len) :
    i * nv + nv ≤ len * nv := fk_row_le hi

private def MpolySetStatic (arena resPtr : BitVec 64) (ar2 : ArenaState)
    (n1 alloc nv : Nat) : Mem 64 → Prop :=
  FlintArenaAt arena ar2 ⋆ cell64 (resPtr + 16#64) (BitVec.ofNat 64 n1) ⋆
  cell64 (resPtr + 24#64) (BitVec.ofNat 64 alloc) ⋆
  cell64 (resPtr + 32#64) (BitVec.ofNat 64 nv)

private def MpolyNegStatic (ctx pool arena resPtr eR : BitVec 64) (ar1 : ArenaState)
    (al1 nv : Nat) (es : List (BitVec 32)) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  FlintArenaAt arena ar1 ⋆ cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
  cell64 (resPtr + 8#64) eR ⋆ cell64 (resPtr + 24#64) (BitVec.ofNat 64 al1) ⋆
  cell64 (resPtr + 32#64) (BitVec.ofNat 64 nv) ⋆ array (t := i32) eR es ⋆ R

private def MpolyMulTermHdr (resPtr : BitVec 64) (n1 al2 nv : Nat) : Mem 64 → Prop :=
  cell64 (resPtr + 16#64) (BitVec.ofNat 64 n1) ⋆
  cell64 (resPtr + 24#64) (BitVec.ofNat 64 al2) ⋆
  cell64 (resPtr + 32#64) (BitVec.ofNat 64 nv)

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
  refine ⟨mRest, fperm% hm1, fun P' m' hm' => ?_⟩
  have hm'' : (P' ⋆ (array (t := i32) p ws ⋆ Eq mRest)) m' := fperm% hm'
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
        loadVal mR i64 (cPtr + i * 8#64) = some (hs[i.toNat]'(hlen.symm ▸ hi))) ∧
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
    rw [sep_emp]; fperm hmS
  have hlenE : ∀ t ∈ P.terms, t.exp.length = P.nvars := fun t ht => (hcan.1 t ht).2
  have hesBytesLt : 4 * (mpolyEncodeExps P.terms ++ eTail).length < 2 ^ 64 :=
    array32_sep_cell64_lt (fperm% hflat :
      (cell64 p cPtr ⋆ array (t := i32) ePtr (mpolyEncodeExps P.terms ++ eTail) ⋆ _) mSub)
  have hesLen : (mpolyEncodeExps P.terms ++ eTail).length =
      (hs.length + cTail.length) * P.nvars := by
    rw [List.length_append, mpolyEncodeExps_length hlenE, het, hlen, Nat.add_mul]
  have hlenLt56 : P.terms.length < 2 ^ 56 :=
    Nat.lt_of_le_of_lt (hlen ▸ Nat.le_add_right hs.length cTail.length) hlt
  refine ⟨hcan, hu32, hlenLt56, cPtr, ePtr, hs, hlen, hden,
    loadVal_of_memSub hsub (loadVal_cell64 (fperm% hflat)),
    loadVal_of_memSub hsub (loadVal_cell64 (fperm% hflat)),
    loadVal_of_memSub hsub (loadVal_cell64 (fperm% hflat)),
    loadVal_of_memSub hsub (loadVal_cell64 (fperm% hflat)),
    fun i hi => ?_, fun hnvLt i hi => ?_⟩
  · have hiH : i.toNat < hs.length := hlen.symm ▸ hi
    have hld := array64_load_idx_mp (m := mSub) (a := cPtr) (xs := hs ++ cTail) (i := i)
      (by rw [List.length_append]; exact Nat.lt_of_lt_of_le hiH (Nat.le_add_right _ _))
      (fperm% hflat)
    rw [List.getElem_append_left hiH] at hld
    exact loadVal_of_memSub hsub hld
  · have hnvNat : (BitVec.ofNat 64 P.nvars).toNat = P.nvars := fk_ofNat64 hnvLt
    have hiAll : i.toNat < hs.length + cTail.length :=
      Nat.lt_of_lt_of_le (hlen.symm ▸ hi) (Nat.le_add_right _ _)
    have hbound : i.toNat * P.nvars + P.nvars ≤ (hs.length + cTail.length) * P.nvars :=
      fk_row_le hiAll
    have hptr : ePtr + i * BitVec.ofNat 64 P.nvars * 4#64 =
        ePtr + BitVec.ofNat 64 (4 * (i.toNat * P.nvars)) :=
      fk_row_ptr hnvNat hiAll (hesLen ▸ hesBytesLt)
    have hFoc := array32_slice_focus (a := ePtr) (xs := mpolyEncodeExps P.terms ++ eTail)
      (off := i.toNat * P.nvars) (len := P.nvars) (hesLen.symm ▸ hbound)
    have hmF := hflat; rw [hFoc] at hmF
    obtain ⟨mRow, hsRow, hAtRow⟩ := memSub_of_sep_left (fperm% hmF :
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
    (hl : ea.length = eb.length) (hall : ∀ k, (hk : k < ea.length) → ea[k]'hk = eb[k]'(hl ▸ hk)) :
    mpolyExpCmp (ea.map BitVec.toNat) (eb.map BitVec.toNat) = .eq := by
  have heq : ea = eb := List.ext_getElem hl (fun k h1 _ => hall k h1)
  rw [heq]; exact mpolyExpCmp_refl _

private theorem mpolyExpCmp_lt_of_prefix_r {ea eb : List (BitVec 32)} {v : Nat}
    (hla : v < ea.length) (hlb : v < eb.length)
    (hpref : ∀ k, (hk : k < v) → ea[k]'(Nat.lt_trans hk hla) = eb[k]'(Nat.lt_trans hk hlb))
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
    have hltV : v - (k + 1) < v := mpb_sub_lt hk
    rw [mpolyExpCmp_drop_step_r (Nat.lt_trans hltV hla) (Nat.lt_trans hltV hlb),
      mpb_sub_succ_add1 hk]
    have heq := hpref (v - (k + 1)) hltV
    simp [heq, ih (Nat.le_of_succ_le hk)]

private theorem mpolyExpCmp_gt_of_prefix_r {ea eb : List (BitVec 32)} {v : Nat}
    (hla : v < ea.length) (hlb : v < eb.length)
    (hpref : ∀ k, (hk : k < v) → ea[k]'(Nat.lt_trans hk hla) = eb[k]'(Nat.lt_trans hk hlb))
    (hgt : (eb[v]'hlb).toNat < (ea[v]'hla).toNat) :
    mpolyExpCmp (ea.map BitVec.toNat) (eb.map BitVec.toNat) = .gt := by
  suffices h : ∀ k, k ≤ v →
      mpolyExpCmp ((ea.map BitVec.toNat).drop (v - k)) ((eb.map BitVec.toNat).drop (v - k)) = .gt by
    simpa using h v (Nat.le_refl v)
  intro k; induction k with
  | zero =>
    intro _; simp only [Nat.sub_zero]
    rw [mpolyExpCmp_drop_step_r hla hlb]
    simp [Nat.not_lt_of_gt hgt, hgt]
  | succ k ih =>
    intro hk
    have hltV : v - (k + 1) < v := mpb_sub_lt hk
    rw [mpolyExpCmp_drop_step_r (Nat.lt_trans hltV hla) (Nat.lt_trans hltV hlb),
      mpb_sub_succ_add1 hk]
    have heq := hpref (v - (k + 1)) hltV
    simp [heq, ih (Nat.le_of_succ_le hk)]

private theorem mpolyExpAdd_getElem_r : ∀ {ea eb : List Nat} (hla : ea.length = eb.length)
    (k : Nat) (hk : k < ea.length),
    (mpolyExpAdd ea eb)[k]'(by rw [mpolyExpAdd_length _ _ hla]; exact hk) =
      ea[k]'hk + eb[k]'(hla ▸ hk)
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
      ∀ k, (hk : k < v.toNat) →
        ea[k]'(hla.symm ▸ Nat.lt_of_lt_of_le hk hvle) =
        eb[k]'(hlb.symm ▸ Nat.lt_of_lt_of_le hk hvle))
  · rintro ⟨rfl, hvle, hpref⟩
    fbranch hvlt hvge
    · have hva : v.toNat < ea.length := hla.symm ▸ hvlt
      have hvb : v.toNat < eb.length := hlb.symm ▸ hvlt
      have hlda : loadVal ml i32 (aPtr + v * 4#64) = some (ea[v.toNat]'hva) :=
        array32Reads_load_idx hva hRa
      have hldb : loadVal ml i32 (bPtr + v * 4#64) = some (eb[v.toNat]'hvb) :=
        array32Reads_load_idx hvb hRb
      fsteps_straight; refine wp_ld32 hlda ?_; fsteps_straight
      refine wp_ld32 hldb ?_; fsteps_straight; fbranch hlt hge1
      · have hcmp := mpolyExpCmp_lt_of_prefix_r hva hvb hpref hlt
        rw [hcmp] at hQ; fsteps_straight; exact hQ
      · fsteps_straight; refine wp_ld32 hlda ?_; fsteps_straight
        refine wp_ld32 hldb ?_; fsteps_straight; fbranch hgt hle1
        · have hcmp := mpolyExpCmp_gt_of_prefix_r hva hvb hpref hgt
          rw [hcmp] at hQ; fsteps_straight; exact hQ
        · have hvEq : ea[v.toNat]'hva = eb[v.toNat]'hvb :=
            BitVec.eq_of_toNat_eq (Nat.le_antisymm hle1 hge1)
          have hv1 : (v + 1#64).toNat = v.toNat + 1 := mpb_add1_bv hvlt
          fsteps_straight
          refine hBack (v + 1#64) ml (by rw [hv1]; exact fk_sub_dec hvlt)
            ⟨rfl, by rw [hv1]; exact Nat.succ_le_of_lt hvlt, fun k hk => ?_⟩
          rw [hv1] at hk
          by_cases hkv : k < v.toNat
          · exact hpref k hkv
          · have hkeq : k = v.toNat := Nat.le_antisymm (Nat.le_of_lt_succ hk) (Nat.le_of_not_lt hkv)
            subst hkeq; exact hvEq
    · have hvEq : v.toNat = nvars.toNat := Nat.le_antisymm hvle hvge
      have hcmp := mpolyExpCmp_eq_of_forall_eq_r (hla.trans hlb.symm)
        (fun k hk => hpref k (hvEq.symm ▸ hla ▸ hk))
      rw [hcmp] at hQ; fsteps_straight; exact hQ
  · fsteps_straight; exact hJ 0#64 m ⟨rfl, Nat.zero_le _, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩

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
          (ea[k]'(hla.symm ▸ Nat.lt_of_lt_of_le hk hvle)).toNat +
            (eb[k]'(hlb.symm ▸ Nat.lt_of_lt_of_le hk hvle)).toNat < 2 ^ 32 ∧
          (dsL[k]'(hdsLen.symm ▸ Nat.lt_of_lt_of_le hk hvle)).toNat =
            (ea[k]'(hla.symm ▸ Nat.lt_of_lt_of_le hk hvle)).toNat +
            (eb[k]'(hlb.symm ▸ Nat.lt_of_lt_of_le hk hvle)).toNat) ∧
        (array (t := i32) dstPtr dsL ⋆ Eq mR0) ml)
  · rintro ⟨dsL, hvle, hdsLen, hpref, hml⟩
    fbranch hvlt hvge
    · have hva : v.toNat < ea.length := hla.symm ▸ hvlt
      have hvb : v.toNat < eb.length := hlb.symm ▸ hvlt
      have hvd : v.toNat < dsL.length := hdsLen.symm ▸ hvlt
      have hlda : loadVal ml i32 (aPtr + v * 4#64) = some (ea[v.toNat]'hva) :=
        loadVal_of_sep_eq_right (array32Reads_load_idx hva hRa) hml
      have hldb : loadVal ml i32 (bPtr + v * 4#64) = some (eb[v.toNat]'hvb) :=
        loadVal_of_sep_eq_right (array32Reads_load_idx hvb hRb) hml
      fsteps_straight; refine wp_ld32 hlda ?_; fsteps_straight
      refine wp_ld32 hldb ?_; fsteps_straight
      let sa : BitVec 64 := (ea[v.toNat]'hva).zeroExtend 64
      let sb : BitVec 64 := (eb[v.toNat]'hvb).zeroExtend 64
      have hsaNat : sa.toNat = (ea[v.toNat]'hva).toNat := mpb_bv32_zext64 _
      have hsbNat : sb.toNat = (eb[v.toNat]'hvb).toNat := mpb_bv32_zext64 _
      have hsumNat : (sa + sb).toNat = (ea[v.toNat]'hva).toNat + (eb[v.toNat]'hvb).toNat := by
        rw [BitVec.toNat_add, hsaNat, hsbNat, Nat.mod_eq_of_lt (mpb_bv32_add_lt64 _ _)]
      fbranch hovf hok
      · fsteps_straight
        exact (hQ 0#64 dsL ml (Or.inl rfl) hdsLen).2 rfl
          (sep_mono_r (fun _ heq => heq ▸ hR) hml)
      · have hfit32 : (ea[v.toNat]'hva).toNat + (eb[v.toNat]'hvb).toNat < 2 ^ 32 :=
          mpb_le_ff_lt32 (hsumNat ▸ (hok : (sa + sb).toNat ≤ 0xFFFFFFFF))
        let s32 : BitVec 32 := (sa + sb).truncate 32
        have hs32Nat : s32.toNat = (ea[v.toNat]'hva).toNat + (eb[v.toNat]'hvb).toNat := by
          rw [show s32.toNat = (sa + sb).toNat % 2 ^ 32 by simp [s32], hsumNat,
            Nat.mod_eq_of_lt hfit32]
        obtain ⟨hst, hml1⟩ := array32_store_idx (i := v) (v := s32) hvd
          (fperm% hml : (array (t := i32) dstPtr dsL ⋆ _) ml)
        have hv1 : (v + 1#64).toNat = v.toNat + 1 := mpb_add1_bv hvlt
        fsteps_straight; refine wp_st32 hst ?_; fsteps_straight
        refine hBack (v + 1#64) _ (by rw [hv1]; exact fk_sub_dec hvlt)
          ⟨dsL.set v.toNat s32, by rw [hv1]; exact Nat.succ_le_of_lt hvlt, by simp [hdsLen],
            fun k hk => ?_, fperm% hml1⟩
        rw [hv1] at hk
        by_cases hkv : k < v.toNat
        · simpa [List.getElem_set_ne (Nat.ne_of_gt hkv)] using hpref k hkv
        · have hkeq : k = v.toNat := Nat.le_antisymm (Nat.le_of_lt_succ hk) (Nat.le_of_not_lt hkv)
          subst hkeq; simp [List.getElem_set_self, hfit32, hs32Nat]
    · have hvEq : v.toNat = nvars.toNat := Nat.le_antisymm hvle hvge
      have hmap : dsL.map BitVec.toNat =
          mpolyExpAdd (ea.map BitVec.toNat) (eb.map BitVec.toNat) := by
        apply List.ext_getElem
        · rw [List.length_map, mpolyExpAdd_length _ _ (by simp [hla, hlb]), List.length_map,
            hdsLen, hla]
        · intro k h1 _
          have hkN : k < nvars.toNat := by simp [hdsLen] at h1; exact h1
          rw [List.getElem_map, mpolyExpAdd_getElem_r (by simp [hla, hlb]) k
              (by rw [List.length_map, hla]; exact hkN),
            List.getElem_map, List.getElem_map]
          exact (hpref k (hvEq.symm ▸ hkN)).2
      fsteps_straight; exact (hQ 1#64 dsL ml (Or.inr rfl) hdsLen).1 rfl
        (fun i h1 _ => (hpref i (hvEq.symm ▸ hla ▸ h1)).1) hmap
        (sep_mono_r (fun _ heq => heq ▸ hR) hml)
  · fsteps_straight; exact hJ 0#64 m ⟨ds, Nat.zero_le _, hld,
      fun _ hk => absurd hk (Nat.not_lt_zero _), hm0⟩

/-! ## 4. Direct `Spec.Le` Bridges (`one`, `sort_combine`, `is_one`) & `fit_length` WP -/

/-- Direct `Spec.Le` bridge from `fmpzMpolyOneSpec` to `CaDeps.fmpzMpolyOneSpec`. -/
theorem fmpzMpolyOne_le_ca : Spec.Le CaDeps.fmpzMpolyOneSpec fmpzMpolyOneSpec := by
  rintro ⟨arena, p, ⟨⟩⟩ m Q X ⟨st, ar, nv, R, hwfSt, hwfAr, hnvLt, hm, hQ⟩
  rcases sep_iff.mp hm with ⟨m1, mR, hu1, hd1, hm1, hR⟩
  rcases sep_iff.mp hm1 with ⟨mA, m0, hu2, hd2, hA, c, e, h0⟩
  have hBuf : FmpzMpolyBufAt p nv 0 [] [] m0 :=
    ⟨c, e, Nat.le_refl 0, by decide, Nat.lt_trans hnvLt (by decide), by simp,
      by rw [array64_nil, array_nil]; fperm h0⟩
  have hmSl : (FlintArenaAt arena ar ⋆
      WithDom (FmpzMpolySlotCapNv p nv 0) (fun k => k ∈ m0) ⋆ R) m :=
    sep_iff.mpr ⟨m1, mR, hu1, hd1,
      sep_iff.mpr ⟨mA, m0, hu2, hd2, hA, ⟨⟨0, [], [], rfl, hBuf⟩, fun _ => Iff.rfl⟩⟩, hR⟩
  refine ⟨st, ar, nv, 0, fun k => k ∈ m0, R, hwfSt, hwfAr, hmSl, ?_⟩
  intro rc ar' al' dP' m' hrc hwfAr' hExtAr' _ _
  refine ⟨fun h1 hm' => ?_, fun h0 hm' => ?_⟩
  · have hAt := sep_mono (P' := FmpzMpolyAt st p ⟨nv, [⟨1, List.replicate nv 0⟩]⟩)
      (fun _ hw => fmpzMpolyAtCap_to_at hw.1)
      (fperm% hm' : (WithDom (FmpzMpolyAtCap st p (mpolyOne nv) al') dP' ⋆ _) m')
    exact (hQ rc ar' m' hrc hwfAr' hExtAr').1 h1 (fperm% hAt)
  · have hSl := sep_mono (P' := FmpzMpolySlot p)
      (fun _ hw => fmpzMpolySlotCap_to_slot (fmpzMpolySlotCapNv_to_slotCap hw.1))
      (fperm% hm' : (WithDom (FmpzMpolySlotCapNv p nv al') dP' ⋆ _) m')
    exact (hQ rc ar' m' hrc hwfAr' hExtAr').2 h0 (fperm% hSl)

/-- Direct `Spec.Le` bridge from `fmpzMpolySortCombineSpec` to `CaDeps.fmpzMpolySortCombineSpec`. -/
theorem fmpzMpolySortCombine_le_ca :
    Spec.Le CaDeps.fmpzMpolySortCombineSpec fmpzMpolySortCombineSpec := by
  rintro ⟨ctx, p, ⟨⟩⟩ m Q X ⟨pool, arena, st, ar, P, dP, R, hwfSt, hwfAr, hm, hQ⟩
  rcases sep_iff.mp (fperm% hm :
      (WithDom (CaDeps.FmpzMpolyRawAt st p P) dP ⋆
       (CaPolyCtxPtrs ctx pool arena st ar ⋆ R)) m)
    with ⟨mP, mRest, hu, hd, ⟨⟨cPtr, ePtr, hs, cTail, eTail, hlenE, hu32, hlen, hlt, het, hden,
      hmP⟩, hdom⟩, hRest⟩
  by_cases hal0 : hs.length + cTail.length = 0
  · have hhs0 : hs = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_add_eq_zero_right hal0)
    have hct0 : cTail = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_add_eq_zero_left hal0)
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
      fperm h1
    refine ⟨pool, arena, st, ar, P', 0, dP, R, hwfSt, hwfAr, hm', ?_⟩
    intro rc st' m' hrc hwf' hExt'
    refine ⟨fun h1 hm1 => ?_, fun h0 hm1 => ?_⟩
    · have hAtP : (WithDom (FmpzMpolyAt st' p ⟨P.nvars, []⟩) dP ⋆
          (CaPolyCtxPtrs ctx pool arena st' ar ⋆ R)) m' := by
        have h2 : (WithDom (FmpzMpolyAtCap st' p (mpolyCanon P') 0) dP ⋆
            (CaPolyCtxPtrs ctx pool arena st' ar ⋆ R)) m' := by
          change (WithDom (FmpzMpolyAtCap st' p (mpolyCanon P') 0) dP ⋆
            (MpolyCtxPtrs ctx pool arena st' ar ⋆ R)) m'
          fperm hm1
        refine withDom_mono_pred (P' := FmpzMpolyAt st' p ⟨P.nvars, []⟩) (fun _ ha => ?_) h2
        rcases ha with ⟨_, c', e', hs', cT', eT', _, _, _, hlen', hal', _, het', _, hmA⟩
        have hhs'0 : hs' = [] :=
          List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_add_eq_zero_right hal')
        have hct'0 : cT' = [] :=
          List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_add_eq_zero_left hal')
        have het'0 : eT' = [] := List.eq_nil_of_length_eq_zero (by rw [het', hct'0]; simp)
        refine ⟨c', e', [], [], [], ⟨(fun _ h => by cases h), trivial⟩, (fun _ h => by cases h),
          rfl, by decide, by simp, trivial, ?_⟩
        rw [hhs'0, hct'0, het'0] at hmA
        simpa [mpolyCanon, P', hnvEqBv, mpolyEncodeExps] using hmA
      exact (hQ rc st' ar dP ⟨P.nvars, []⟩ m' hrc
        ⟨hwf', hExt', hwfAr, ArenaState.Extends.refl ar⟩ (ArenaState.Conserves.refl ar dP)).1 h1
        rfl (fun v => by rw [show P = ⟨P.nvars, []⟩ by cases P; simp at hts0; subst hts0; rfl])
        (fperm% hAtP)
    · have hSl : (WithDom (FmpzMpolySlot p) dP ⋆
          (CaPolyCtxPtrs ctx pool arena st' ar ⋆ R)) m' := by
        have h2 : (WithDom (FmpzMpolySlotCapNv p P'.nvars 0) dP ⋆
            (CaPolyCtxPtrs ctx pool arena st' ar ⋆ R)) m' := by
          change (WithDom (FmpzMpolySlotCapNv p P'.nvars 0) dP ⋆
            (MpolyCtxPtrs ctx pool arena st' ar ⋆ R)) m'
          fperm hm1
        exact withDom_mono_pred
          (fun _ h => fmpzMpolySlotCap_to_slot (fmpzMpolySlotCapNv_to_slotCap h)) h2
      exact (hQ rc st' ar dP P m' hrc
        ⟨hwf', hExt', hwfAr, ArenaState.Extends.refl ar⟩ (ArenaState.Conserves.refl ar dP)).2 h0
        (fperm% hSl)
  · have hbytesLt : 4 * (mpolyEncodeExps P.terms ++ eTail).length < 2 ^ 64 :=
      array32_sep_cell64_lt (by
        have h : (cell64 p cPtr ⋆ array (t := i32) ePtr (mpolyEncodeExps P.terms ++ eTail) ⋆
            (cell64 (p + 8#64) ePtr ⋆ cell64 (p + 16#64) (BitVec.ofNat 64 P.terms.length) ⋆
             cell64 (p + 24#64) (BitVec.ofNat 64 (hs.length + cTail.length)) ⋆
             cell64 (p + 32#64) (BitVec.ofNat 64 P.nvars) ⋆ array64 cPtr (hs ++ cTail))) mP := by
          fperm hmP
        exact h)
    have hesLen : (mpolyEncodeExps P.terms ++ eTail).length =
        (hs.length + cTail.length) * P.nvars := by
      rw [List.length_append, mpolyEncodeExps_length hlenE, het, hlen, Nat.add_mul]
    have hnvLt : P.nvars < 2 ^ 64 := by
      rw [hesLen] at hbytesLt
      have h1 : P.nvars ≤ (hs.length + cTail.length) * P.nvars := by
        calc P.nvars = 1 * P.nvars := (Nat.one_mul _).symm
          _ ≤ (hs.length + cTail.length) * P.nvars :=
            Nat.mul_le_mul_right _ (Nat.pos_of_ne_zero hal0)
      exact Nat.lt_of_le_of_lt h1 (mpb_lt_of_mul4_lt64 hbytesLt)
    have hRaw : FmpzMpolyRawAtCap st p P (hs.length + cTail.length) mP :=
      ⟨cPtr, ePtr, hs, cTail, eTail, hlenE, hu32, hnvLt, hlen, rfl, hlt, het, hden, hmP⟩
    have hm' : (MpolyCtxPtrs ctx pool arena st ar ⋆
        WithDom (FmpzMpolyRawAtCap st p P (hs.length + cTail.length)) dP ⋆ R) m := by
      have h1 : (WithDom (FmpzMpolyRawAtCap st p P (hs.length + cTail.length)) dP ⋆
          (CaPolyCtxPtrs ctx pool arena st ar ⋆ R)) m :=
        sep_iff.mpr ⟨mP, mRest, hu, hd, ⟨hRaw, hdom⟩, hRest⟩
      change (WithDom (FmpzMpolyRawAtCap st p P (hs.length + cTail.length)) dP ⋆
        (MpolyCtxPtrs ctx pool arena st ar ⋆ R)) m at h1
      fperm h1
    refine ⟨pool, arena, st, ar, P, hs.length + cTail.length, dP, R, hwfSt, hwfAr, hm', ?_⟩
    intro rc st' m' hrc hwf' hExt'
    refine ⟨fun h1 hm1 => ?_, fun h0 hm1 => ?_⟩
    · have hAt : (WithDom (FmpzMpolyAt st' p (mpolyCanon P)) dP ⋆
          (CaPolyCtxPtrs ctx pool arena st' ar ⋆ R)) m' := by
        have h2 : (WithDom (FmpzMpolyAtCap st' p (mpolyCanon P) (hs.length + cTail.length)) dP ⋆
            (CaPolyCtxPtrs ctx pool arena st' ar ⋆ R)) m' := by
          change (WithDom (FmpzMpolyAtCap st' p (mpolyCanon P) (hs.length + cTail.length)) dP ⋆
            (MpolyCtxPtrs ctx pool arena st' ar ⋆ R)) m'
          fperm hm1
        exact withDom_mono_pred (fun _ ha => fmpzMpolyAtCap_to_at ha) h2
      exact (hQ rc st' ar dP (mpolyCanon P) m' hrc
        ⟨hwf', hExt', hwfAr, ArenaState.Extends.refl ar⟩ (ArenaState.Conserves.refl ar dP)).1 h1
        rfl (evalMpolyC_canon P) (fperm% hAt)
    · have hSl : (WithDom (FmpzMpolySlot p) dP ⋆
          (CaPolyCtxPtrs ctx pool arena st' ar ⋆ R)) m' := by
        have h2 : (WithDom (FmpzMpolySlotCapNv p P.nvars (hs.length + cTail.length)) dP ⋆
            (CaPolyCtxPtrs ctx pool arena st' ar ⋆ R)) m' := by
          change (WithDom (FmpzMpolySlotCapNv p P.nvars (hs.length + cTail.length)) dP ⋆
            (MpolyCtxPtrs ctx pool arena st' ar ⋆ R)) m'
          fperm hm1
        exact withDom_mono_pred
          (fun _ h => fmpzMpolySlotCap_to_slot (fmpzMpolySlotCapNv_to_slotCap h)) h2
      exact (hQ rc st' ar dP P m' hrc
        ⟨hwf', hExt', hwfAr, ArenaState.Extends.refl ar⟩ (ArenaState.Conserves.refl ar dP)).2 h0
        (fperm% hSl)

/-- Direct `Spec.Le` bridge from `fmpzMpolyIsOneSpec` to `CaDeps.fmpzMpolyIsOneReadsSpec`. -/
theorem fmpzMpolyIsOne_le_ca : Spec.Le CaDeps.fmpzMpolyIsOneReadsSpec fmpzMpolyIsOneSpec := by
  rintro ⟨pool, p, ⟨⟩⟩ m Q X ⟨st, P, R, hwfSt, hm, hQ⟩
  rcases sep_iff.mp hm with ⟨mPool, mR, hu, hd, hPool, ⟨mSub, hsub, hAt⟩, _⟩
  obtain ⟨mExtra, huR, hdR⟩ := memSub_split hsub
  have hm1 : (BiPool.At pool st ⋆ (FmpzMpolyAt st p P ⋆ Eq mExtra)) m :=
    sep_iff.mpr ⟨mPool, mR, hu, hd, hPool, sep_iff.mpr ⟨mSub, mExtra, huR.symm, hdR, hAt, rfl⟩⟩
  refine ⟨st, P, Eq mExtra, hwfSt, fperm% hm1, ?_⟩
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
  have hnvANat : (BitVec.ofNat 64 A.nvars).toNat = A.nvars := fk_ofNat64 hnvALt
  have hnvBNat : (BitVec.ofNat 64 B.nvars).toNat = B.nvars := fk_ofNat64 hnvBLt
  have hlenANat : (BitVec.ofNat 64 A.terms.length).toNat = A.terms.length := fk_ofNat56 hlenALt
  have hlenBNat : (BitVec.ofNat 64 B.terms.length).toNat = B.terms.length := fk_ofNat56 hlenBLt
  have hldNvA := loadVal_of_sep_eq_right hldNvA0 hmEq
  have hldNvB := loadVal_of_sep_eq_right hldNvB0 hmEq
  have hldLenA := loadVal_of_sep_eq_right hldLA0 hmEq
  have hldLenB := loadVal_of_sep_eq_right hldLB0 hmEq
  dsimp only [Func.wp, fmpz_mpoly_equal, fmpz_mpoly_equal_body]
  fsteps_straight; refine wp_ld hldNvA ?_; fsteps_straight; refine wp_ld hldNvB ?_; fsteps_straight
  fbranch hnvNe hnvEq
  · have hne : A ≠ B := fun h => hnvNe (by rw [h])
    rw [ite_eq_right_iff.mpr (fun h => absurd h hne)] at hQ; fsteps_straight; exact hQ
  · have hnvAB : A.nvars = B.nvars := by
      have := congrArg BitVec.toNat hnvEq; rw [hnvANat, hnvBNat] at this; exact this
    fsteps_straight; refine wp_ld hldLenA ?_; fsteps_straight
    refine wp_ld hldLenB ?_; fsteps_straight; fbranch hlenNe hlenEq
    · have hne : A ≠ B := fun h => hlenNe (by rw [h])
      rw [ite_eq_right_iff.mpr (fun h => absurd h hne)] at hQ; fsteps_straight; exact hQ
    · have hlenAB : A.terms.length = B.terms.length := by
        have := congrArg BitVec.toNat hlenEq; rw [hlenANat, hlenBNat] at this; exact this
      fsteps_straight; refine wp_ld hldNvA ?_; fsteps_straight
      fwhile_vars (μ := fun i => A.terms.length - i.toNat)
        (inv := fun i ml =>
          ml = m ∧ ∃ hile : i.toNat ≤ A.terms.length,
          ∀ k, (hk : k < i.toNat) →
            A.terms[k]'(Nat.lt_of_lt_of_le hk hile) =
            B.terms[k]'(hlenAB ▸ Nat.lt_of_lt_of_le hk hile))
      · rintro ⟨hmlEq, hile, hpref⟩
        rcases hmlEq.symm with rfl
        fsteps_straight; refine wp_ld hldLenA ?_; fsteps_straight; fbranch hilt hige
        · rw [hlenANat] at hilt
          have hiltB : i.toNat < B.terms.length := hlenAB ▸ hilt
          have hiHA : i.toNat < hsA.length := hlenA.symm ▸ hilt
          have hiHB : i.toNat < hsB.length := hlenB.symm ▸ hiltB
          have hldCA := loadVal_of_sep_eq_right hldCA0 hmEq
          have hldCB := loadVal_of_sep_eq_right hldCB0 hmEq
          have hldAi := loadVal_of_sep_eq_right (hldAi0 i hilt) hmEq
          have hldBi := loadVal_of_sep_eq_right (hldBi0 i hiltB) hmEq
          have hdAi : BigInt.Denotes st (hsA[i.toNat]'hiHA) (A.terms[i.toNat]'hilt).coeff := by
            have h :=
              BigIntListDenotes.getElem hdenA i.toNat hiHA (by rw [List.length_map]; exact hilt)
            simpa [List.getElem_map] using h
          have hdBi : BigInt.Denotes st (hsB[i.toNat]'hiHB) (B.terms[i.toNat]'hiltB).coeff := by
            have h :=
              BigIntListDenotes.getElem hdenB i.toNat hiHB (by rw [List.length_map]; exact hiltB)
            simpa [List.getElem_map] using h
          fsteps_straight; refine wp_ld hldCA ?_; fsteps_straight; refine wp_ld hldAi ?_
          fsteps_straight; refine wp_ld hldCB ?_; fsteps_straight; refine wp_ld hldBi ?_
          fsteps_straight; refine wp_call_spec hCmp ?_; dsimp only [vals, Arg.val]
          refine ⟨st, (A.terms[i.toNat]'hilt).coeff, (B.terms[i.toNat]'hiltB).coeff, Eq mR0,
            hwfSt, hdAi, hdBi, hmEq, ?_⟩
          fbranch hcmpNe hcmpEq
          · have hcNe : (A.terms[i.toNat]'hilt).coeff ≠ (B.terms[i.toNat]'hiltB).coeff :=
              fun h => hcmpNe ((cmpInt64_eq_zero_iff_kit _ _).mpr h)
            have hABne : A ≠ B := fun h => hcNe (by subst h; rfl)
            rw [ite_eq_right_iff.mpr (fun h => absurd h hABne)] at hQ; fsteps_straight; exact hQ
          · have hcEq : (A.terms[i.toNat]'hilt).coeff = (B.terms[i.toNat]'hiltB).coeff :=
              (cmpInt64_eq_zero_iff_kit _ _).mp hcmpEq
            have hi1 : (i + 1#64).toNat = i.toNat + 1 := fk_add1_56 hilt hlenALt
            refine wp_join0 (fun ml' => ml' = m ∧ A.terms[i.toNat]'hilt = B.terms[i.toNat]'hiltB)
              (fun _ ml' ⟨hmlEq, htEq⟩ => by
                rw [hmlEq]; simp only [Blocks.get]; fsteps_straight
                refine hBack (i + 1#64) m (by rw [hi1]; exact fk_sub_dec hilt)
                  ⟨rfl, by rw [hi1]; exact Nat.succ_le_of_lt hilt, fun k hk => ?_⟩
                rw [hi1] at hk
                by_cases hki : k < i.toNat
                · exact hpref k hki
                · have hkeq : k = i.toNat :=
                    Nat.le_antisymm (Nat.le_of_lt_succ hk) (Nat.le_of_not_lt hki)
                  subst hkeq; exact htEq)
              (fun J1 hJ1 => ?_)
            fbranch hnvPos hnvZero
            · have hldEA := loadVal_of_sep_eq_right hldEA0 hmEq
              have hldEB := loadVal_of_sep_eq_right hldEB0 hmEq
              have hRowA := array32Reads_of_sep_right (hrowA0 hnvALt i hilt) hmEq
              have hRowB := array32Reads_of_sep_right (hrowB0 hnvBLt i hiltB) hmEq
              rw [← hnvAB] at hRowB
              have hdecA : ((A.terms[i.toNat]'hilt).exp.map (BitVec.ofNat 32)).map BitVec.toNat =
                  (A.terms[i.toNat]'hilt).exp :=
                bv32_map_ofNat_toNat (hu32A _ (List.getElem_mem hilt))
              have hdecB : ((B.terms[i.toNat]'hiltB).exp.map (BitVec.ofNat 32)).map
                  BitVec.toNat = (B.terms[i.toNat]'hiltB).exp :=
                bv32_map_ofNat_toNat (hu32B _ (List.getElem_mem hiltB))
              fsteps_straight; refine wp_ld hldEA ?_; fsteps_straight
              refine wp_ld hldEB ?_; fsteps_straight
              refine wp_call_spec hExpCmp ?_; dsimp only [vals, Arg.val]
              refine ⟨(A.terms[i.toNat]'hilt).exp.map (BitVec.ofNat 32),
                (B.terms[i.toNat]'hiltB).exp.map (BitVec.ofNat 32),
                by rw [List.length_map, (hcanA.1 _ (List.getElem_mem hilt)).2, hnvANat],
                by rw [List.length_map, (hcanB.1 _ (List.getElem_mem hiltB)).2, ← hnvAB,
                  hnvANat], hRowA, hRowB, ?_⟩
              rw [hdecA, hdecB]
              fbranch hecmpNe hecmpEq
              · have hexpNe : (A.terms[i.toNat]'hilt).exp ≠ (B.terms[i.toNat]'hiltB).exp := by
                  intro heq; apply hecmpNe; rw [heq, mpolyExpCmp_refl]; rfl
                have hABne : A ≠ B := fun h => hexpNe (by subst h; rfl)
                rw [ite_eq_right_iff.mpr (fun h => absurd h hABne)] at hQ; fsteps_straight; exact hQ
              · have hexpEq : (A.terms[i.toNat]'hilt).exp = (B.terms[i.toNat]'hiltB).exp := by
                  apply (mpolyExpCmp_eq_iff _ _).mp
                  cases hord :
                    mpolyExpCmp (A.terms[i.toNat]'hilt).exp (B.terms[i.toNat]'hiltB).exp with
                  | eq => rfl
                  | lt => rw [hord] at hecmpEq; cases hecmpEq
                  | gt => rw [hord] at hecmpEq; cases hecmpEq
                have htEq : A.terms[i.toNat]'hilt = B.terms[i.toNat]'hiltB := by
                  cases h1 : A.terms[i.toNat]'hilt; cases h2 : B.terms[i.toNat]'hiltB
                  rw [h1, h2] at hcEq hexpEq; dsimp only at hcEq hexpEq
                  subst hcEq; subst hexpEq; rfl
                fsteps_straight; exact hJ1 m ⟨rfl, htEq⟩
            · have hnvEq0 : A.nvars = 0 := by
                have : (BitVec.ofNat 64 A.nvars).toNat = 0 := by simpa using hnvZero
                rw [hnvANat] at this; exact this
              have hexpA0 : (A.terms[i.toNat]'hilt).exp = [] :=
                List.eq_nil_of_length_eq_zero ((hcanA.1 _ (List.getElem_mem hilt)).2.trans hnvEq0)
              have hexpB0 : (B.terms[i.toNat]'hiltB).exp = [] :=
                List.eq_nil_of_length_eq_zero
                  ((hcanB.1 _ (List.getElem_mem hiltB)).2.trans (hnvAB.symm.trans hnvEq0))
              have htEq : A.terms[i.toNat]'hilt = B.terms[i.toNat]'hiltB := by
                cases h1 : A.terms[i.toNat]'hilt; cases h2 : B.terms[i.toNat]'hiltB
                rw [h1] at hexpA0; rw [h2] at hexpB0; rw [h1, h2] at hcEq
                dsimp only at hcEq hexpA0 hexpB0; subst hcEq; subst hexpA0; subst hexpB0; rfl
              fsteps_straight; exact hJ1 m ⟨rfl, htEq⟩
        · rw [hlenANat] at hige
          have htsEq : A.terms = B.terms :=
            List.ext_getElem hlenAB (fun k h1 _ => hpref k (Nat.lt_of_lt_of_le h1 hige))
          have hAB : A = B := by
            cases A; cases B; dsimp only at hnvAB htsEq; subst hnvAB; subst htsEq; rfl
          rw [ite_eq_left_iff.mpr (fun h => absurd hAB h)] at hQ; fsteps_straight; exact hQ
      · fsteps_straight
        exact hJ 0#64 m ⟨rfl, Nat.zero_le _, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩

private theorem slot_ne_reads_mp {st : PoolState} {resPtr aPtr : BitVec 64} {A : FmpzMpoly}
    {mR0 : Mem 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hRa : FmpzMpolyReads st mR0 aPtr A)
    (hm : (FmpzMpolySlot resPtr ⋆ Eq mR0 ⋆ R) m) : resPtr ≠ aPtr := by
  intro heq; subst heq
  rcases hRa with ⟨mSub, hsub, cA, _, _, _, _, _, _, _, _, _, _, hAtA⟩
  rcases sep_iff.mp (fperm% hm : (FmpzMpolySlot resPtr ⋆ (Eq mR0 ⋆ R)) m)
    with ⟨mRes, mRest, _, hd, ⟨_, cR, _, _, _, _, _, _, _, _, _, hRes⟩, hmRest⟩
  rcases sep_iff.mp hmRest with ⟨_, mR', hu', _, rfl, _⟩
  have h1 : resPtr ∈ mRes := by
    rcases sep_iff.mp (fperm% hRes : (cell64 resPtr cR ⋆ _) mRes)
      with ⟨mc, _, huc, _, hc, _⟩
    rw [← huc, union_eq, mem_union_iff]; left
    rw [← hc, mem_At_iff]; exact ⟨0, by simp [Int.toBytes_length], by simp⟩
  have h2 : resPtr ∈ mSub := by
    rcases sep_iff.mp (fperm% hAtA : (cell64 resPtr cA ⋆ _) mSub)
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
    (xs.set i v).take n = xs.take n := List.take_set_of_le hle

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
    fperm h1
  have hNePtr : resPtr ≠ aPtr := slot_ne_reads_mp (m := m) hRa
    (by have h : (FmpzMpolySlot resPtr ⋆ (FlintArenaAt arena ar ⋆ Eq mR0)) m :=
          sep_mono (P' := FmpzMpolySlot resPtr) (fun _ hw => hw.1)
            (fperm% hmEq : (WithDom (FmpzMpolySlot resPtr) dRes ⋆
              (FlintArenaAt arena ar ⋆ Eq mR0)) m)
        fperm h)
  obtain ⟨hcanA, hu32A, hlenALt, cA, eA, hsA, hlenA, hdenA, hldCA0, hldEA0, hldLA0, hldNvA0,
    hldAi0, hrowA0⟩ := fmpzMpolyReads_unpack hRa
  have hlenEA : ∀ t ∈ A.terms, t.exp.length = A.nvars := fun t ht => (hcanA.1 t ht).2
  have hnvANat : (BitVec.ofNat 64 A.nvars).toNat = A.nvars := fk_ofNat64 hnvALt
  have hlenANat : (BitVec.ofNat 64 A.terms.length).toNat = A.terms.length := fk_ofNat56 hlenALt
  obtain ⟨alRes, hmCap⟩ := fmpzMpolySlot_withDom_to_cap_b
    (fperm% hmEq : (WithDom (FmpzMpolySlot resPtr) dRes ⋆ _) m)
  obtain ⟨nvRes, hmNv⟩ := fmpzMpolySlotCap_withDom_to_nv_b hmCap
  obtain ⟨hnvRLt, hldNvR, hSameR, hDiffR⟩ := fmpzMpolySlotCapNv_align_nvars hwfAr hnvALt
    (fperm% hmNv :
      (FlintArenaAt arena ar ⋆ WithDom (FmpzMpolySlotCapNv resPtr nvRes alRes) dRes ⋆ Eq mR0) m)
  have hnvRNat : (BitVec.ofNat 64 nvRes).toNat = nvRes := fk_ofNat64 hnvRLt
  have hldNvA := loadVal_of_sep_eq_right (m := m) hldNvA0 (fperm% hmEq)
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
      simp only [Blocks.get]; fsteps_straight
      have hldLenA := loadVal_of_sep_eq_right (m := m1) hldLA0 (fperm% hm1)
      refine wp_ld hldLenA ?_; fsteps_straight; fbranch hLenZ hLenNz
      · have hAZ : A.terms = [] := by
          have := congrArg BitVec.toNat hLenZ; rw [hlenANat] at this
          exact List.eq_nil_of_length_eq_zero (by simpa using this)
        obtain ⟨cR1, eR1, _, hcs1Lt, _, hes1Len, _, hDR1, hflatR1⟩ :=
          fmpzMpolyBufAt_withDom_unpack (fperm% hm1 :
            (WithDom (FmpzMpolyBufAt resPtr A.nvars n1 cs1 es1) dRes1 ⋆ _) m1)
        obtain ⟨hstL, hm2⟩ := store_cell64 (m := m1) 0#64
          (fperm% hflatR1 : (cell64 (resPtr + 16#64) (BitVec.ofNat 64 n1) ⋆ _) m1)
        have hpack : (WithDom (FmpzMpolyAtCap st resPtr A cs1.length) dRes1 ⋆
            (FlintArenaAt arena ar1 ⋆ Eq mR0))
            (storeMem m1 i64 (resPtr + 16#64) 0#64) :=
          fmpzMpolyAtCap_withDom_pack (p := resPtr) (cPtr := cR1) (ePtr := eR1)
            (hs := []) (cTail := cs1) (eTail := es1) hcanA hu32A hnvALt (by simp [hAZ])
            (by simp) hcs1Lt hes1Len (by simp [hAZ, BigIntListDenotes])
            (by intro k; rw [hDR1 k, hes1Len])
            (by simp only [hAZ, List.length_nil, List.nil_append, mpolyEncodeExps_nil];
                fperm hm2)
        have hAt := withDom_mono_pred (fun _ ha => fmpzMpolyAtCap_to_at ha) hpack
        fsteps_straight; refine wp_st_imm hstL ?_; fsteps_straight
        exact (hQ 1#64 ar1 dRes1 _ (Or.inr rfl) hwf1 hExt1 hCons1).1 rfl
          (fperm% (sep_eq_r_R hR (fperm% hAt : (Eq mR0 ⋆ _) _)))
      · refine wp_call_spec hFit ?_; dsimp only [vals, Arg.val]
        refine ⟨ar1, A.nvars, n1, cs1, es1, dRes1, Eq mR0, hwf1, fperm% hm1, ?_⟩
        dsimp only; intro rc ar2 cs2 es2 dRes2 m2 _ hwf2 hExt12 hCons12 _
        have hExt02 := ArenaState.Extends.trans hExt1 hExt12
        have hCons02 := ArenaState.Conserves.trans hExt1 hExt12 hwf2 hCons1 hCons12
        refine ⟨fun h1 _ hALe _ _ hm2 => ?_, fun h0 hdEq hm2 => ?_⟩
        · subst h1; rw [hlenANat] at hALe
          obtain ⟨cR2, eR2, _, hcs2Lt, _, hes2Len, hes2BytesLt, hDR2, hflatR2⟩ :=
            fmpzMpolyBufAt_withDom_unpack (fperm% hm2 :
              (WithDom (FmpzMpolyBufAt resPtr A.nvars n1 cs2 es2) dRes2 ⋆ _) m2)
          have hflatR2B : (cell64 resPtr cR2 ⋆ cell64 (resPtr + 8#64) eR2 ⋆
              array64 cR2 cs2 ⋆ array (t := i32) eR2 es2 ⋆
              MpolySetStatic arena resPtr ar2 n1 cs2.length A.nvars ⋆ Eq mR0) m2 := by
            unfold MpolySetStatic; fperm hflatR2
          fguard; fsteps_straight
          fwhile_vars (μ := fun i => A.terms.length - i.toNat)
            (inv := fun i ml =>
              ∃ (csL : List (BitVec 64)) (esL : List (BitVec 32)),
                i.toNat ≤ A.terms.length ∧ csL.length = cs2.length ∧
                esL.length = cs2.length * A.nvars ∧
                csL.take i.toNat = hsA.take i.toNat ∧
                esL.take (i.toNat * A.nvars) = (mpolyEncodeExps A.terms).take (i.toNat * A.nvars) ∧
                (cell64 resPtr cR2 ⋆ cell64 (resPtr + 8#64) eR2 ⋆
                 array64 cR2 csL ⋆ array (t := i32) eR2 esL ⋆
                 MpolySetStatic arena resPtr ar2 n1 cs2.length A.nvars ⋆ Eq mR0) ml)
          · rintro ⟨csL, esL, hile, hcsLLen, hesLLen, htkC, htkE, hml⟩
            fbranch hilt hige
            · rw [hlenANat] at hilt
              have hiHA : i.toNat < hsA.length := hlenA.symm ▸ hilt
              have hiCs2 : i.toNat < cs2.length := Nat.lt_of_lt_of_le hilt hALe
              have hiCsL : i.toNat < csL.length := hcsLLen.symm ▸ hiCs2
              have hldCR : loadVal ml i64 resPtr = some cR2 :=
                loadVal_cell64 (fperm% hml)
              have hldCA := loadVal_of_sep_eq_right (m := ml) hldCA0 (fperm% hml)
              have hldAi :=
                loadVal_of_sep_eq_right (m := ml) (hldAi0 i hilt) (fperm% hml)
              obtain ⟨hstC, hml1⟩ := array64_store_idx_mp (i := i) (v := hsA[i.toNat]'hiHA)
                hiCsL (fperm% hml : (array64 cR2 csL ⋆ _) ml)
              have hi1 : (i + 1#64).toNat = i.toNat + 1 := fk_add1_56 hilt hlenALt
              have htkC' : (csL.set i.toNat (hsA[i.toNat]'hiHA)).take (i.toNat + 1) =
                  hsA.take (i.toNat + 1) := by
                rw [List.take_succ_eq_append_getElem (by rw [List.length_set]; exact hiCsL),
                  List.take_succ_eq_append_getElem hiHA, List.getElem_set_self,
                  list_take_set_of_le_b (Nat.le_refl _), htkC]
              fsteps_straight; refine wp_ld hldCR ?_; fsteps_straight; refine wp_ld hldCA ?_
              fsteps_straight; refine wp_ld hldAi ?_; fsteps_straight
              refine wp_st hstC ?_; fsteps_straight; refine wp_join0 (fun ml2 =>
                ∃ esL' : List (BitVec 32),
                  esL'.length = cs2.length * A.nvars ∧
                  esL'.take ((i.toNat + 1) * A.nvars) =
                    (mpolyEncodeExps A.terms).take ((i.toNat + 1) * A.nvars) ∧
                  (cell64 resPtr cR2 ⋆ cell64 (resPtr + 8#64) eR2 ⋆
                   array64 cR2 (csL.set i.toNat (hsA[i.toNat]'hiHA)) ⋆
                   array (t := i32) eR2 esL' ⋆
                   MpolySetStatic arena resPtr ar2 n1 cs2.length A.nvars ⋆ Eq mR0) ml2)
                (fun _ ml2 ⟨esL', hesL'Len, htkE', hml2⟩ => by
                  simp only [Blocks.get]; fsteps_straight
                  exact hBack (i + 1#64) ml2 (by rw [hi1]; exact fk_sub_dec hilt)
                    ⟨csL.set i.toNat (hsA[i.toNat]'hiHA), esL',
                      by rw [hi1]; exact Nat.succ_le_of_lt hilt, by simp [hcsLLen],
                      hesL'Len, by rw [hi1]; exact htkC', by rw [hi1]; exact htkE', hml2⟩)
                (fun J2 hJ2 => ?_)
              fbranch hnvPos hnvZero
              · have hldER : loadVal (storeMem ml i64 (cR2 + i * 8#64) (hsA[i.toNat]'hiHA))
                    i64 (resPtr + 8#64) = some eR2 :=
                  loadVal_cell64 (fperm% hml1)
                have hldEA := loadVal_of_sep_eq_right
                  (m := storeMem ml i64 (cR2 + i * 8#64) (hsA[i.toNat]'hiHA))
                  hldEA0 (fperm% hml1)
                have hsumNv : i.toNat * A.nvars + A.nvars = (i.toNat + 1) * A.nvars := by
                  rw [Nat.add_mul, Nat.one_mul]
                have hboundR : i.toNat * A.nvars + A.nvars ≤ cs2.length * A.nvars :=
                  mpb_row_add_le hiCs2
                have hptrR : eR2 + i * BitVec.ofNat 64 A.nvars * (4 : BitVec 64) =
                    eR2 + BitVec.ofNat 64 (4 * (i.toNat * A.nvars)) :=
                  fk_row_ptr hnvANat hiCs2 (hes2Len ▸ hes2BytesLt)
                have hFocR := array32_slice_focus (a := eR2) (xs := esL)
                  (off := i.toNat * A.nvars) (len := A.nvars) (hesLLen.symm ▸ hboundR)
                have hmF1 := hml1; rw [hFocR] at hmF1
                obtain ⟨mRestR, hmFocAll, hUnfoc⟩ := sep_focus_reads_array32
                  (m := storeMem ml i64 (cR2 + i * 8#64) (hsA[i.toNat]'hiHA))
                  (hrowA0 hnvALt i hilt) (fperm% hmF1)
                let row : List (BitVec 32) := (A.terms[i.toNat]'hilt).exp.map (BitVec.ofNat 32)
                have hrowLen : row.length = A.nvars := by
                  simp [row, (hcanA.1 _ (List.getElem_mem hilt)).2]
                fsteps_straight; refine wp_ld hldER ?_; fsteps_straight
                refine wp_ld hldEA ?_; fsteps_straight
                refine wp_call_spec hExpCopy ?_; dsimp only [vals, Arg.val]
                rw [hptrR]
                refine ⟨(esL.drop (i.toNat * A.nvars)).take A.nvars, row, _,
                  by
                    rw [List.length_take_of_le (by
                      rw [List.length_drop, hesLLen]; exact mpb_le_sub_of_add_le hboundR), hnvANat],
                  by rw [hrowLen, hnvANat], fperm% hmFocAll, ?_⟩
                intro ml2 hml2
                have hml2R := hUnfoc _ ml2 (fperm% hml2)
                have hRep := array32_slice_repack (a := eR2) (xs := esL) (ys := row)
                  (off := i.toNat * A.nvars) (len := A.nvars) (hesLLen.symm ▸ hboundR) hrowLen
                have hml2' : (cell64 resPtr cR2 ⋆ cell64 (resPtr + 8#64) eR2 ⋆
                    array64 cR2 (csL.set i.toNat (hsA[i.toNat]'hiHA)) ⋆
                    array (t := i32) eR2 (esL.take (i.toNat * A.nvars) ++ row ++
                      esL.drop (i.toNat * A.nvars + A.nvars)) ⋆
                    MpolySetStatic arena resPtr ar2 n1 cs2.length A.nvars ⋆ Eq mR0) ml2 := by
                  rw [← hRep]; fperm hml2R
                let esL' := esL.take (i.toNat * A.nvars) ++ row ++
                  esL.drop (i.toNat * A.nvars + A.nvars)
                have hesL'Len : esL'.length = cs2.length * A.nvars :=
                  mpb_es_splice_len hesLLen hrowLen hboundR
                have hrowEqEnc : row =
                    ((mpolyEncodeExps A.terms).drop (i.toNat * A.nvars)).take A.nvars := by
                  have h := mpolyEncodeExps_row (eTail := []) hlenEA i.toNat hilt
                  simpa [row] using h.symm
                have htkE' : esL'.take ((i.toNat + 1) * A.nvars) =
                    (mpolyEncodeExps A.terms).take ((i.toNat + 1) * A.nvars) := by
                  have hoffLe : i.toNat * A.nvars ≤ esL.length :=
                    hesLLen.symm ▸ Nat.le_trans (Nat.le_add_right _ _) hboundR
                  have hprefLen : (esL.take (i.toNat * A.nvars) ++ row).length =
                      i.toNat * A.nvars + A.nvars := by
                    rw [List.length_append, List.length_take_of_le hoffLe, hrowLen]
                  rw [← hsumNv, show esL' = (esL.take (i.toNat * A.nvars) ++ row) ++
                      esL.drop (i.toNat * A.nvars + A.nvars) from rfl,
                    List.take_left' hprefLen, htkE, hrowEqEnc, ← List.take_add]
                fsteps_straight; exact hJ2 ml2 ⟨esL', hesL'Len, htkE', hml2'⟩
              · have hnvEq0 : A.nvars = 0 := by
                  have : (BitVec.ofNat 64 A.nvars).toNat = 0 := by simpa using hnvZero
                  rw [hnvANat] at this; exact this
                fsteps_straight
                exact hJ2 (storeMem ml i64 (cR2 + i * 8#64) (hsA[i.toNat]'hiHA))
                  ⟨esL, hesLLen, by simp [hnvEq0], fperm% hml1⟩
            · rw [hlenANat] at hige
              have hiEq : i.toNat = A.terms.length := Nat.le_antisymm hile hige
              rw [hiEq] at htkC htkE
              rw [← hlenA, List.take_length, hlenA] at htkC
              rw [← mpolyEncodeExps_length hlenEA, List.take_length,
                mpolyEncodeExps_length hlenEA] at htkE
              unfold MpolySetStatic at hml
              obtain ⟨hstL, hmlEnd⟩ := store_cell64 (m := ml) (BitVec.ofNat 64 A.terms.length)
                (fperm% hml : (cell64 (resPtr + 16#64) (BitVec.ofNat 64 n1) ⋆ _) ml)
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
                  hcanA hu32A hnvALt hlenA
                  (by rw [List.length_drop, hcsLLen, hlenA, Nat.add_sub_of_le hALe])
                  hcs2Lt (by rw [List.length_drop, List.length_drop, hesLLen, hcsLLen, Nat.sub_mul])
                  hdenA (by intro k; rw [hDR2 k, hes2Len]) (fperm% hmlEnd)
              have hAt := withDom_mono_pred (fun _ ha => fmpzMpolyAtCap_to_at ha) hpackR
              fsteps_straight; refine wp_st hstL ?_; fsteps_straight
              exact (hQ 1#64 ar2 dRes2 _ (Or.inr rfl) hwf2 hExt02 hCons02).1 rfl
                (fperm% (sep_eq_r_R hR (fperm% hAt : (Eq mR0 ⋆ _) _)))
          · fsteps_straight
            exact hJ 0#64 m2 ⟨cs2, es2, Nat.zero_le _, rfl, hes2Len, by simp, by simp, hflatR2B⟩
        · subst h0; subst hdEq
          fguard; fsteps_straight
          have hSl := withDom_mono_pred (P' := FmpzMpolySlot resPtr)
            (fun _ hb => fmpzMpolySlotCap_to_slot
              (fmpzMpolySlotCapNv_to_slotCap ⟨n1, cs1, es1, rfl, hb⟩))
            (fperm% hm2 :
              (WithDom (FmpzMpolyBufAt resPtr A.nvars n1 cs1 es1) dRes2 ⋆ _) m2)
          exact (hQ 0#64 ar2 dRes2 m2 (Or.inl rfl) hwf2 hExt02 hCons02).2 rfl
            (fperm% (sep_eq_r_R hR (fperm% hSl : (Eq mR0 ⋆ _) m2)))
    · fsteps_straight; refine wp_ld hldNvR ?_; fsteps_straight
      fbranch hnvNe hnvEq
      · have hneNat : nvRes ≠ A.nvars := fun h => hnvNe (by rw [h])
        obtain ⟨hs0, hs1, hs2, ar1, dRes1, hwf1, hExt1, hCons1, hm1⟩ := hDiffR hneNat
        let m2 := storeMem (storeMem (storeMem m i64 (resPtr + 32#64)
          (BitVec.ofNat 64 A.nvars)) i64 (resPtr + 24#64) 0#64) i64 (resPtr + 16#64) 0#64
        have hBuf := slotCapNv_zero_to_bufAt_wd hnvALt (by
          show (WithDom (FmpzMpolySlotCapNv resPtr A.nvars 0) dRes1 ⋆
            (FlintArenaAt arena ar1 ⋆ Eq mR0)) m2
          dsimp only [m2]; fperm hm1)
        fsteps_straight; refine wp_st hs0 ?_; fsteps_straight
        refine wp_st_imm hs1 ?_; fsteps_straight; refine wp_st_imm hs2 ?_; fsteps_straight
        exact hJ1 m2 ⟨ar1, 0, [], [], dRes1, hwf1, hExt1, hCons1, fperm% hBuf⟩
      · have heqNat : nvRes = A.nvars := by
          have := congrArg BitVec.toNat hnvEq; rw [hnvRNat, hnvANat] at this; exact this
        have hmSame := hSameR heqNat
        obtain ⟨n0, cs0, es0, hBuf⟩ := slotCapNv_to_bufAt_wd
          (fperm% hmSame :
            (WithDom (FmpzMpolySlotCapNv resPtr A.nvars alRes) dRes ⋆
              (FlintArenaAt arena ar ⋆ Eq mR0)) m)
        fsteps_straight; exact hJ1 m ⟨ar, n0, cs0, es0, dRes, hwfAr, ArenaState.Extends.refl ar,
          ArenaState.Conserves.refl ar dRes, fperm% hBuf⟩

/-- Calcium-dependency WP proof for `fmpz_mpoly_set` (`Reads` mode, `A.nvars < 2 ^ 64`). -/
theorem fmpz_mpoly_set_ca_wp (Γ : Env)
    (hFit : Γ.Has "fmpz_mpoly_fit_length" fmpzMpolyFitLengthSpec)
    (hExpCopy : Γ.Has "mpoly_exp_copy" mpolyExpCopyDisjSpec) :
    ∀ xs m Q X, fmpzMpolySetReadsCaSpec xs m Q X →
      Func.wp Γ fmpz_mpoly_set.body xs m Q X := by
  rintro ⟨arena, resPtr, aPtr, ⟨⟩⟩ m Q X ⟨st, ar, A, R, hwfSt, hwfAr, hnvALt, hm, hQ⟩
  let PR : Mem 64 → Prop := fun mR => FmpzMpolyReads st mR aPtr A ∧ R mR
  have hmPR : (FlintArenaAt arena ar ⋆ FmpzMpolySlot resPtr ⋆ PR) m := hm
  rcases sep_iff.mp (fperm% hmPR :
      (FmpzMpolySlot resPtr ⋆ (FlintArenaAt arena ar ⋆ PR)) m)
    with ⟨mRes, mRest, hu, hd, hSl, hRest⟩
  have hmWd : (FlintArenaAt arena ar ⋆
      WithDom (FmpzMpolySlot resPtr) (fun k => k ∈ mRes) ⋆ PR) m :=
    fperm% (sep_iff.mpr ⟨mRes, mRest, hu, hd, ⟨hSl, fun _ => Iff.rfl⟩, hRest⟩ :
      (WithDom (FmpzMpolySlot resPtr) (fun k => k ∈ mRes) ⋆ (FlintArenaAt arena ar ⋆ PR)) m)
  refine fmpz_mpoly_set_reads_dom_wp Γ hFit hExpCopy (arena, resPtr, aPtr, ()) m Q X
    ⟨st, ar, A, fun k => k ∈ mRes, R, hwfSt, hwfAr, hnvALt, hmWd, ?_⟩
  intro rc ar' dRes' m' hrc hwfAr' hExtAr' _
  refine ⟨fun h1 hm' => (hQ rc ar' m' hrc hwfAr' hExtAr').1 h1
      (by fsep_apply [withDom_elim] at hm'; fperm hm'),
    fun h0 hm' => (hQ rc ar' m' hrc hwfAr' hExtAr').2 h0
      (by fsep_apply [withDom_elim] at hm'; fperm hm')⟩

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
        WithDom (FmpzMpolyAt st resPtr A) dRes ⋆ R) m :=
      fperm% (sep_iff.mpr ⟨mMut, mR0, hu, hd, hmMut, hR⟩ :
        ((MpolyCtxPtrs ctx pool arena st ar ⋆ WithDom (FmpzMpolyAt st resPtr A) dRes) ⋆ R) m)
    obtain ⟨alA, hmCap⟩ := fmpzMpolyAt_withDom_to_cap hnvALt
      (fperm% hm1 : (WithDom (FmpzMpolyAt st resPtr A) dRes ⋆ _) m)
    have hPre : (MpolyCtxPtrs ctx pool arena st ar ⋆
        FmpzMpolyUnaryCapPre st resPtr resPtr A A.nvars alA alA dRes dRes ⋆ R) m := by
      let P0 : Mem 64 → Prop :=
        fun m0 => True ∧ WithDom (FmpzMpolyAtCap st resPtr A alA) dRes m0
      have h1 : (P0 ⋆ (MpolyCtxPtrs ctx pool arena st ar ⋆ R)) m :=
        sep_mono (P' := P0) (fun _ h => ⟨trivial, h⟩) hmCap
      have h2 : (MpolyCtxPtrs ctx pool arena st ar ⋆ P0 ⋆ R) m := fperm% h1
      simpa [FmpzMpolyUnaryCapPre, P0] using h2
    refine fmpz_mpoly_neg_wp Γ hSet hNegOom (ctx, resPtr, resPtr, ()) m Q X
      ⟨pool, arena, st, ar, A, A.nvars, alA, alA, dRes, dRes, R, hwfSt, hwfAr, hPre, ?_⟩
    intro rc st' ar' al' dRes' m' hrc hwf' hExt' hwfAr' hExtAr' hCons' _
    refine ⟨fun h1 hm' => ?_, fun h0 hm' => ?_⟩
    · unfold FmpzMpolyUnaryCapPost FmpzMpolyUnaryCapRest at hm'; simp only [↓reduceIte] at hm'
      have hAt := withDom_mono_pred (fun _ ha => fmpzMpolyAtCap_to_at ha)
        (fperm% hm' : (WithDom (FmpzMpolyAtCap st' resPtr (mpolyNeg A) al') dRes' ⋆ _) m')
      exact (hQ rc st' ar' dRes' m' hrc ⟨hwf', hExt', hwfAr', hExtAr'⟩ hCons').1 h1
        (fperm% [CaPolyCtxPtrs, MpolyCtxPtrs] hAt)
    · unfold FmpzMpolyUnaryCapFail FmpzMpolyUnaryCapRest at hm'; simp only [↓reduceIte] at hm'
      have hSl := withDom_mono_pred (fun _ hs => fmpzMpolySlotCap_to_slot hs)
        (fperm% hm' : (WithDom (FmpzMpolySlotCap resPtr al') dRes' ⋆ _) m')
      exact (hQ rc st' ar' dRes' m' hrc ⟨hwf', hExt', hwfAr', hExtAr'⟩ hCons').2 h0
        (fperm% [CaPolyCtxPtrs, MpolyCtxPtrs] hSl)
  · simp only [hEq, ↓reduceIte] at hm
    let PR : Mem 64 → Prop := fun mR => FmpzMpolyReads st mR aPtr A ∧ R mR
    have hmPR : (CaPolyCtxPtrs ctx pool arena st ar ⋆ WithDom (FmpzMpolySlot resPtr) dRes ⋆ PR) m :=
      sep_mono_r (fun _ ⟨hr, h⟩ => ⟨hr hEq, h⟩) hm
    have hmUnp : (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
        FlintArenaAt arena ar ⋆ WithDom (FmpzMpolySlot resPtr) dRes ⋆ PR) m :=
      fperm% [CaPolyCtxPtrs] hmPR
    have hldAr : loadVal m i64 (ctx + 8#64) = some arena :=
      loadVal_cell64 (fperm% hmUnp)
    dsimp only [Func.wp, fmpz_mpoly_neg, fmpz_mpoly_neg_body]
    fsteps_straight; refine wp_ld hldAr ?_; fsteps_straight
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
          fperm hmUnp)
      exact sep_mono_r (fun _ ⟨ha, hr⟩ => ⟨ha, fperm% hr⟩) hM
    · dsimp only; intro rc ar1 dRes1 m1 _ hwfAr1 hExtAr1 hCons1
      refine ⟨fun h1 hm1 => ?_, fun h0 hm1 => ?_⟩
      · subst h1; fguard; fsteps_straight
        obtain ⟨al1, hmCap1⟩ := fmpzMpolyAt_withDom_to_cap hnvALt
          (fperm% hm1 : (WithDom (FmpzMpolyAt st resPtr A) dRes1 ⋆ _) m1)
        have hcanA : mpolyIsCanonical A := by
          rcases sep_iff.mp hmCap1 with ⟨_, _, _, _, ⟨ha, _⟩, _⟩; exact ha.1
        obtain ⟨cR, eR, hsR, cTailR, eTailR, _, hu32A, _, hlenR, halR, hltR, hetR, _, hdenR, hDR,
          hflat1⟩ := fmpzMpolyRawAtCap_withDom_unpack (withDom_mono_pred (fun _ ha => ha.2) hmCap1)
        have hlenLt56 : A.terms.length < 2 ^ 56 :=
          Nat.lt_of_le_of_lt (halR ▸ hlenR ▸ Nat.le_add_right hsR.length cTailR.length) hltR
        have hlenNat : (BitVec.ofNat 64 A.terms.length).toNat = A.terms.length :=
          fk_ofNat56 hlenLt56
        have hldPool : loadVal m1 i64 ctx = some pool := loadVal_cell64 (fperm% hflat1)
        have hflat1B : (BiPool.At pool st ⋆ (cell64 resPtr cR ⋆
            cell64 (resPtr + 16#64) (BitVec.ofNat 64 A.terms.length) ⋆
            array64 cR (hsR ++ cTailR) ⋆
            MpolyNegStatic ctx pool arena resPtr eR ar1 al1 A.nvars
              (mpolyEncodeExps A.terms ++ eTailR) R)) m1 := by
          unfold MpolyNegStatic; fperm hflat1
        refine wp_ld hldPool ?_; fsteps_straight
        fwhile_vars (μ := fun i => A.terms.length - i.toNat)
          (inv := fun i ml =>
            ∃ (stl : PoolState) (hsL : List (BitVec 64)),
              stl.Wf ∧ st.Extends stl ∧ i.toNat ≤ A.terms.length ∧ hsL.length = A.terms.length ∧
              BigIntListDenotes stl (hsL.take i.toNat)
                ((A.terms.take i.toNat).map (fun t => -t.coeff)) ∧
              BigIntListDenotes stl (hsL.drop i.toNat) ((A.terms.drop i.toNat).map (·.coeff)) ∧
              (BiPool.At pool stl ⋆ (cell64 resPtr cR ⋆
               cell64 (resPtr + 16#64) (BitVec.ofNat 64 A.terms.length) ⋆
               array64 cR (hsL ++ cTailR) ⋆
               MpolyNegStatic ctx pool arena resPtr eR ar1 al1 A.nvars
                 (mpolyEncodeExps A.terms ++ eTailR) R)) ml)
        · rintro ⟨stl, hsL, hwfL, hExtL, hile, hhsLLen, hdenPre, hdenPost, hml⟩
          have hldLen : loadVal ml i64 (resPtr + 16#64) = some (BitVec.ofNat 64 A.terms.length) :=
            loadVal_cell64 (fperm% hml)
          fsteps_straight; refine wp_ld hldLen ?_; fsteps_straight; fbranch hilt hige
          · rw [hlenNat] at hilt
            have hiHL : i.toNat < hsL.length := hhsLLen.symm ▸ hilt
            have hiApp : i.toNat < (hsL ++ cTailR).length := by
              rw [List.length_append]; exact Nat.lt_of_lt_of_le hiHL (Nat.le_add_right _ _)
            have hldC : loadVal ml i64 resPtr = some cR := loadVal_cell64 (fperm% hml)
            have hldHi : loadVal ml i64 (cR + i * 8#64) = some (hsL[i.toNat]'hiHL) := by
              have h := array64_load_idx_mp (m := ml) (a := cR) (xs := hsL ++ cTailR) (i := i)
                hiApp (fperm% hml)
              rwa [List.getElem_append_left hiHL] at h
            have hdHi : BigInt.Denotes stl (hsL[i.toNat]'hiHL)
                (A.terms[i.toNat]'hilt).coeff := by
              have h := hdenPost
              rw [List.drop_eq_getElem_cons hiHL, List.drop_eq_getElem_cons hilt,
                List.map_cons] at h
              exact h.1
            fsteps_straight; refine wp_ld hldC ?_; fsteps_straight
            refine wp_ld hldHi ?_; fsteps_straight
            refine wp_call_spec hNegOom ?_; dsimp only [vals, Arg.val]
            refine ⟨stl, (A.terms[i.toNat]'hilt).coeff, _, hwfL, hdHi, hml, ?_⟩
            dsimp only; intro cH stl1 ml1 hwfL1 hExtL1 hcRes hml1
            have hExt01 := PoolState.Extends.trans hExtL hExtL1
            fbranch hc0 hcNz
            · unfold MpolyNegStatic at hml1
              have hsumAl : A.terms.length + cTailR.length = al1 := hlenR ▸ halR
              have hSl := fmpzMpolyBufAt_withDom_pack (m := ml1) (p := resPtr) (cPtr := cR)
                (ePtr := eR) (nv := A.nvars) (n := A.terms.length) (cs := hsL ++ cTailR)
                (es := mpolyEncodeExps A.terms ++ eTailR) (D := dRes1)
                (by rw [List.length_append, hhsLLen]; exact Nat.le_add_right _ _)
                (by rw [List.length_append, hhsLLen, hsumAl]; exact hltR) hnvALt
                (by rw [List.length_append, mpolyEncodeExps_length (fun t ht => (hcanA.1 t ht).2),
                  hetR, List.length_append, hhsLLen, Nat.add_mul])
                (fun k => by
                  rw [hDR k, List.length_append, hhsLLen, hsumAl, List.length_append,
                    mpolyEncodeExps_length (fun t ht => (hcanA.1 t ht).2), hetR, ← hlenR,
                    ← Nat.add_mul, halR])
                (by rw [List.length_append, hhsLLen, hsumAl]; fperm hml1)
              have hSl' := withDom_mono_pred (P' := FmpzMpolySlot resPtr)
                (fun _ hb => fmpzMpolySlotCap_to_slot (fmpzMpolySlotCapNv_to_slotCap
                  ⟨A.terms.length, hsL ++ cTailR, mpolyEncodeExps A.terms ++ eTailR, rfl, hb⟩)) hSl
              have hCtx := mpolyCtxPtrs_pack (m := ml1) (fperm% hSl')
              fsteps_straight; exact (hQ 0#64 stl1 ar1 dRes1 ml1 (Or.inl rfl)
                ⟨hwfL1, hExt01, hwfAr1, hExtAr1⟩ hCons1).2 rfl
                (fperm% [CaPolyCtxPtrs, MpolyCtxPtrs] hCtx)
            · have hdc : BigInt.Denotes stl1 cH (-(A.terms[i.toNat]'hilt).coeff) :=
                hcRes.elim (fun h => absurd h hcNz) id
              have hldC1 : loadVal ml1 i64 resPtr = some cR :=
                loadVal_cell64 (fperm% hml1)
              obtain ⟨hst, hml2⟩ := array64_store_idx_mp (i := i) (v := cH) hiApp
                (fperm% hml1 : (array64 cR (hsL ++ cTailR) ⋆ _) ml1)
              rw [List.set_append_left (h := hiHL)] at hml2
              have hi1 : (i + 1#64).toNat = i.toNat + 1 := fk_add1_56 hilt hlenLt56
              fsteps_straight; refine wp_ld hldC1 ?_; fsteps_straight
              refine wp_st hst ?_; fsteps_straight
              exact hBack (i + 1#64) _ (by rw [hi1]; exact fk_sub_dec hilt)
                ⟨stl1, hsL.set i.toNat cH, hwfL1, hExt01,
                  by rw [hi1]; exact Nat.succ_le_of_lt hilt, by simp [hhsLLen],
                  by rw [hi1,
                      List.take_succ_eq_append_getElem (by rw [List.length_set]; exact hiHL),
                      List.getElem_set_self, list_take_set_of_le_b (Nat.le_refl _),
                      List.take_succ_eq_append_getElem hilt, List.map_append, List.map_cons,
                      List.map_nil]
                     exact BigIntListDenotes.append (BigIntListDenotes.mono hExtL1 hdenPre)
                       ⟨hdc, trivial⟩,
                  by rw [hi1]
                     have hdrop : (hsL.set i.toNat cH).drop (i.toNat + 1) =
                         hsL.drop (i.toNat + 1) := by
                       apply List.ext_getElem (by simp)
                       intro k _ _
                       have hne : i.toNat ≠ i.toNat + 1 + k :=
                         Nat.ne_of_lt
                           (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _))
                       simp [List.getElem_set_ne hne]
                     rw [hdrop]
                     have h1 := BigIntListDenotes.mono hExtL1 hdenPost
                     rw [List.drop_eq_getElem_cons hiHL, List.drop_eq_getElem_cons hilt,
                       List.map_cons] at h1
                     exact h1.2,
                  fperm% hml2⟩
          · rw [hlenNat] at hige
            have hiEq : i.toNat = A.terms.length := Nat.le_antisymm hile hige
            rw [hiEq, ← hhsLLen, List.take_length, hhsLLen, List.take_length] at hdenPre
            have hnegDir := mpolyNeg_direct hcanA
            have hcanNeg := mpolyNeg_isCanonical (fun t ht => (hcanA.1 t ht).2)
            have hu32Neg : mpolyExpsU32 (mpolyNeg A).terms := by
              rw [hnegDir]; intro t ht
              simp only [List.mem_map] at ht; rcases ht with ⟨u, hu, rfl⟩; exact hu32A u hu
            have hencNeg : mpolyEncodeExps (mpolyNeg A).terms = mpolyEncodeExps A.terms := by
              rw [hnegDir]; unfold mpolyEncodeExps; simp [List.flatMap_map]
            unfold MpolyNegStatic at hml
            have hpack : (WithDom (FmpzMpolyAtCap stl resPtr (mpolyNeg A) al1) dRes1 ⋆
                (BiPool.At pool stl ⋆ FlintArenaAt arena ar1 ⋆
                 cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ R)) ml := by
              refine fmpzMpolyAtCap_withDom_pack (p := resPtr) (cPtr := cR) (ePtr := eR)
                (hs := hsL) (cTail := cTailR) (eTail := eTailR)
                hcanNeg hu32Neg (by rw [hnegDir]; exact hnvALt)
                (by rw [hnegDir]; simp [hhsLLen]) (by rw [hhsLLen, ← hlenR, halR]) hltR
                (by rw [hnegDir]; exact hetR)
                (by rw [hnegDir]; simpa [List.map_map, Function.comp_def] using hdenPre)
                (by intro k; rw [hDR k, hnegDir])
                (by rw [hencNeg, hnegDir]; simp only [List.length_map]; fperm hml)
            have hAt := withDom_mono_pred (fun _ ha => fmpzMpolyAtCap_to_at ha) hpack
            have hCtx := mpolyCtxPtrs_pack (m := ml) (fperm% hAt)
            fsteps_straight; exact (hQ 1#64 stl ar1 dRes1 ml (Or.inr rfl)
              ⟨hwfL, hExtL, hwfAr1, hExtAr1⟩ hCons1).1 rfl
              (fperm% [CaPolyCtxPtrs, MpolyCtxPtrs] hCtx)
        · fsteps_straight
          exact hJ 0#64 m1 ⟨st, hsR, hwfSt, PoolState.Extends.refl st, Nat.zero_le _, hlenR,
            by simp [BigIntListDenotes], by simpa using hdenR, hflat1B⟩
      · subst h0; fguard; fsteps_straight
        have hCtx := mpolyCtxPtrs_pack (m := m1) (fperm% hm1)
        exact (hQ 0#64 st ar1 dRes1 m1 (Or.inl rfl)
          ⟨hwfSt, PoolState.Extends.refl st, hwfAr1, hExtAr1⟩ hCons1).2 rfl
          (fperm% [CaPolyCtxPtrs, MpolyCtxPtrs] hCtx)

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
  rcases sep_iff.mp (fperm% hmPR :
      ((if resPtr = aPtr then FmpzMpolyAt st resPtr A else FmpzMpolySlot resPtr) ⋆
       (CaPolyCtxPtrs ctx pool arena st ar ⋆ PR)) m)
    with ⟨mRes, mRest, hu, hd, hRes, hRest⟩
  have hmWd : (CaPolyCtxPtrs ctx pool arena st ar ⋆
      WithDom (if resPtr = aPtr then FmpzMpolyAt st resPtr A else FmpzMpolySlot resPtr)
        (fun k => k ∈ mRes) ⋆ PR) m :=
    fperm% (sep_iff.mpr ⟨mRes, mRest, hu, hd, ⟨hRes, fun _ => Iff.rfl⟩, hRest⟩ :
      (WithDom (if resPtr = aPtr then FmpzMpolyAt st resPtr A else FmpzMpolySlot resPtr)
        (fun k => k ∈ mRes) ⋆ (CaPolyCtxPtrs ctx pool arena st ar ⋆ PR)) m)
  refine fmpz_mpoly_neg_reads_dom_wp Γ hSet hSetReads hNegOom (ctx, resPtr, aPtr, ()) m Q X
    ⟨pool, arena, st, ar, A, fun k => k ∈ mRes, R, hwfSt, hwfAr, hnvALt, hmWd, ?_⟩
  intro rc st' ar' dRes' m' hrc hStep _
  refine ⟨fun h1 hm' => (hQ rc st' ar' (mpolyNeg A) m' hrc hStep).1 h1 rfl (evalMpolyC_neg A)
      (by fsep_apply [withDom_elim] at hm'; fperm hm'),
    fun h0 hm' => (hQ rc st' ar' A m' hrc hStep).2 h0
      (by fsep_apply [withDom_elim] at hm'; fperm hm')⟩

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
      exact ⟨Int.mul_ne_zero h1.1 hc, by rw [mpolyExpAdd_length _ _ (h1.2.trans he.symm), h1.2]⟩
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
            rw [mpolyExpCmp_add_right (hl1.trans he.symm) (hl2.trans he.symm)]; exact hso.1
      exact hs A.terms hlenA hcanA.2
  apply mpolyIsCanonical_ext (mpolyMulTerm_isCanonical c hlenA he) hcanT rfl
  intro exp
  exact mpolyCanon_coeffAt target exp

private theorem ca_mul_term_finish {ctx pool arena expPtr : BitVec 64} {st : PoolState}
    {ar : ArenaState} {nv : Nat} {expWs : List (BitVec 32)} {P R : Mem 64 → Prop} {mR0 m : Mem 64}
    (hR : R mR0)
    (hm : (MpolyCtxPtrs ctx pool arena st ar ⋆ P ⋆ optExpArrayAt expPtr nv expWs ⋆ Eq mR0) m) :
    (CaPolyCtxPtrs ctx pool arena st ar ⋆ P ⋆ optExpArrayAt expPtr nv expWs ⋆ R) m := by
  fperm [CaPolyCtxPtrs, MpolyCtxPtrs] (sep_eq_r_R hR (fperm% hm : (Eq mR0 ⋆ _) m))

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
      cell64 resPtr cR2 ⋆ cell64 (resPtr + 8#64) eR2 ⋆ MpolyMulTermHdr resPtr n1 al2 nv ⋆
      array64 cR2 csL ⋆ array (t := i32) eR2 esL ⋆
      optExpArrayAt expPtr nv expWs ⋆ Eq mR0) ml)
    (hQ0 : (CaPolyCtxPtrs ctx pool arena stl ar2 ⋆ WithDom (FmpzMpolySlot resPtr) dRes2 ⋆
      optExpArrayAt expPtr nv expWs ⋆ R) ml → Q (0#64, ()) ml) : Q (0#64, ()) ml := by
  unfold MpolyMulTermHdr at hml
  have hBuf := fmpzMpolyBufAt_withDom_pack (m := ml) (p := resPtr) (cPtr := cR2)
    (ePtr := eR2) (nv := nv) (n := n1) (cs := csL) (es := esL) (D := dRes2)
    (hcsLL.symm ▸ hn1Le) (hcsLL.symm ▸ hal2Lt) hnvLt (by rw [hesLL, hcsLL])
    (fun k => by rw [hDR2 k, hcsLL, hesLL])
    (by rw [hcsLL]; fperm hml)
  have hSl := withDom_mono_pred (P' := FmpzMpolySlot resPtr)
    (fun _ hb => fmpzMpolySlotCap_to_slot (fmpzMpolySlotCapNv_to_slotCap ⟨n1, csL, esL, rfl, hb⟩))
    hBuf
  exact hQ0 (ca_mul_term_finish hR (fperm% hSl))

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
  rcases sep_iff.mp (fperm% hmPR :
      (PR ⋆ (CaPolyCtxPtrs ctx pool arena st ar ⋆ WithDom (FmpzMpolySlot resPtr) dRes ⋆
       optExpArrayAt expPtr A.nvars expWs)) m)
    with ⟨mR0, mMut, hu0, hd0, ⟨hRa, hR⟩, hmMut⟩
  have hmEq : (MpolyCtxPtrs ctx pool arena st ar ⋆ WithDom (FmpzMpolySlot resPtr) dRes ⋆
      optExpArrayAt expPtr A.nvars expWs ⋆ Eq mR0) m :=
    fperm% (sep_iff.mpr ⟨mR0, mMut, hu0, hd0, rfl, hmMut⟩ :
      (Eq mR0 ⋆ (MpolyCtxPtrs ctx pool arena st ar ⋆ WithDom (FmpzMpolySlot resPtr) dRes ⋆
        optExpArrayAt expPtr A.nvars expWs)) m)
  obtain ⟨hcanA, hu32A, hlenALt, cA, eA, hsA, hlenA, hdenA, hldCA0, hldEA0, hldLA0, hldNvA0,
    hldAi0, hrowA0⟩ := fmpzMpolyReads_unpack hRa
  have hlenEA : ∀ t ∈ A.terms, t.exp.length = A.nvars := fun t ht => (hcanA.1 t ht).2
  have hexpMapLen : (expWs.map BitVec.toNat).length = A.nvars := by simp [hexpLen]
  have hnvANat : (BitVec.ofNat 64 A.nvars).toNat = A.nvars := fk_ofNat64 hnvALt
  have hlenANat : (BitVec.ofNat 64 A.terms.length).toNat = A.terms.length := fk_ofNat56 hlenALt
  obtain ⟨alRes, hmCap⟩ := fmpzMpolySlot_withDom_to_cap_b
    (fperm% hmEq : (WithDom (FmpzMpolySlot resPtr) dRes ⋆ _) m)
  obtain ⟨nvRes, hmNv⟩ := fmpzMpolySlotCap_withDom_to_nv_b hmCap
  have hmUnp0 := mpolyCtxPtrs_unpack (fperm% hmNv : (MpolyCtxPtrs ctx pool arena st ar ⋆ _) m)
  have hldNvA := loadVal_of_sep_eq_right (m := m) hldNvA0 (fperm% hmEq)
  have hldLenA := loadVal_of_sep_eq_right (m := m) hldLA0 (fperm% hmEq)
  dsimp only [Func.wp, fmpz_mpoly_mul_term, fmpz_mpoly_mul_term_body]
  fsteps_straight; refine wp_ld hldNvA ?_; fsteps_straight
  -- Join for zero result (`a->length == 0 || coeff == BI_ZERO`)
  refine wp_join0_same (A.terms = [] ∨ zc = 0) (fun _ hZeroCond => ?_) (fun Jz hJz => ?_)
  · fsteps_straight
    obtain ⟨hnvRLt, hldNvR, hSameR, hDiffR⟩ := fmpzMpolySlotCapNv_zero_reset hwfAr hnvALt
      (fperm% hmUnp0 :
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
        simp only [Blocks.get]; fsteps_straight
        have hresEq := mpolyMulTerm_zero_eq_b hlenEA hexpMapLen hZeroCond
        have hAt := withDom_mono_pred (fun _ ha => fmpzMpolyAtCap_to_at ha)
          (fperm% hm1 : (WithDom (FmpzMpolyAtCap st resPtr (mpolyZero A.nvars) al1) dRes1 ⋆ _) _)
        have hCtx := mpolyCtxPtrs_pack (m := storeMem m1 i64 (resPtr + 16#64) 0#64) (fperm% hAt)
        rw [hresEq] at hQ; refine wp_st_imm hstL ?_; fsteps_straight
        exact (hQ 1#64 st ar1 dRes1 _ (Or.inr rfl)
          ⟨hwfSt, PoolState.Extends.refl st, hwf1, hExt1⟩ hCons1).1 rfl
          (ca_mul_term_finish hR (fperm% hCtx)))
      (fun J1 hJ1 => ?_)
    fsteps_straight; refine wp_ld hldNvR ?_; fsteps_straight; fbranch hnvNe hnvEq
    · have hneNat : nvRes ≠ A.nvars := fun h => hnvNe (by rw [h])
      obtain ⟨hs0, hs1, hs2, ar1, dRes1, hwf1, hExt1, hCons1, hm1⟩ := hDiffR hneNat
      fsteps_straight; refine wp_st hs0 ?_; fsteps_straight
      refine wp_st_imm hs1 ?_; fsteps_straight
      exact hJ1 _ ⟨ar1, 0, dRes1, hwf1, hExt1, hCons1, hs2, fperm% (hm1 st)⟩
    · have heqNat : nvRes = A.nvars := by
        have := congrArg BitVec.toNat hnvEq; rw [hnvRNat, hnvANat] at this; exact this
      obtain ⟨hstL, hm1⟩ := hSameR heqNat
      fsteps_straight; exact hJ1 m ⟨ar, alRes, dRes, hwfAr, ArenaState.Extends.refl ar,
        ArenaState.Conserves.refl ar dRes, hstL, fperm% (hm1 st)⟩
  · fsteps_straight; refine wp_ld hldLenA ?_; fsteps_straight
    fbranch hlenZ hlenNz
    · have hnil : A.terms = [] := List.eq_nil_of_length_eq_zero (by
        have := congrArg BitVec.toNat hlenZ; rw [hlenANat] at this; exact this)
      fsteps_straight; exact hJz (Or.inl hnil)
    · fbranch hcZ hcNz
      · fsteps_straight; exact hJz (Or.inr ((BigInt.Denotes.eq_one_iff hdc).mp hcZ))
      · have hcIntNz : zc ≠ 0 := fun h => hcNz ((BigInt.Denotes.eq_one_iff hdc).mpr h)
        obtain ⟨hnvRLt, hldNvR, hSameR, hDiffR⟩ := fmpzMpolySlotCapNv_align_nvars hwfAr hnvALt
          (fperm% hmUnp0 :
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
        · simp only [Blocks.get]; fsteps_straight
          have hUnp1 := mpolyCtxPtrs_unpack (fperm% hm1 :
            (MpolyCtxPtrs ctx pool arena st ar1 ⋆ _) m1)
          have hldAr1 : loadVal m1 i64 (ctx + 8#64) = some arena :=
            loadVal_cell64 (fperm% hUnp1)
          have hldLenA1 := loadVal_of_sep_eq_right (m := m1) hldLA0 (fperm% hm1)
          refine wp_ld hldAr1 ?_; fsteps_straight; refine wp_ld hldLenA1 ?_; fsteps_straight
          refine wp_call_spec hFit ?_; dsimp only [vals, Arg.val]
          refine ⟨ar1, A.nvars, n1, cs1, es1, dRes1, _, hwf1, fperm% hUnp1, ?_⟩
          dsimp only; intro rc ar2 cs2 es2 dRes2 m2 _ hwf2 hExt12 hCons12 _
          have hExt02 := ArenaState.Extends.trans hExt1 hExt12
          have hCons02 := ArenaState.Conserves.trans hExt1 hExt12 hwf2 hCons1 hCons12
          refine ⟨fun h1 _ hALe _ _ hm2 => ?_, fun h0 hdEq hm2 => ?_⟩
          · subst h1; rw [hlenANat] at hALe
            fguard; fsteps_straight
            obtain ⟨cR2, eR2, hn1Le, hcs2Lt, _, hes2Len, hes2BytesLt, hDR2, hflatR2⟩ :=
              fmpzMpolyBufAt_withDom_unpack (fperm% hm2 :
                (WithDom (FmpzMpolyBufAt resPtr A.nvars n1 cs2 es2) dRes2 ⋆ _) m2)
            have hldPool : loadVal m2 i64 ctx = some pool :=
              loadVal_cell64 (fperm% hflatR2)
            let targetTerms : List MpolyTerm := A.terms.map fun t =>
              ⟨t.coeff * zc, mpolyExpAdd t.exp (expWs.map BitVec.toNat)⟩
            have hFailLoop : ∀ (stl : PoolState) (csL : List (BitVec 64)) (esL : List (BitVec 32))
                (ml : Mem 64), stl.Wf → st.Extends stl → csL.length = cs2.length →
                esL.length = cs2.length * A.nvars →
                (MpolyCtxPtrs ctx pool arena stl ar2 ⋆
                 cell64 resPtr cR2 ⋆ cell64 (resPtr + 8#64) eR2 ⋆
                 MpolyMulTermHdr resPtr n1 cs2.length A.nvars ⋆
                 array64 cR2 csL ⋆ array (t := i32) eR2 esL ⋆
                 optExpArrayAt expPtr A.nvars expWs ⋆ Eq mR0) ml → Q (0#64, ()) ml :=
              fun stl csL esL ml hwfL hExtL hcsLL hesLL hml =>
                ca_mul_term_fail_loop hwfL hExtL hwf2 hExt02 hCons02 hn1Le hcs2Lt hnvALt hcsLL
                  hesLL (fun k => by rw [hDR2 k, hes2Len]) hR hml
                  ((hQ 0#64 stl ar2 dRes2 ml (Or.inl rfl)
                    ⟨hwfL, hExtL, hwf2, hExt02⟩ hCons02).2 rfl)
            refine wp_ld hldPool ?_; fsteps_straight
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
                   MpolyMulTermHdr resPtr n1 cs2.length A.nvars ⋆
                   array64 cR2 csL ⋆ array (t := i32) eR2 esL ⋆
                   optExpArrayAt expPtr A.nvars expWs ⋆ Eq mR0) ml)
            · rintro ⟨stl, csL, esL, hwfL, hExtL, hile, hcsLL, hesLL, hdenPref, htkE, hu32Pref, hml⟩
              have hldLA := loadVal_of_sep_eq_right (m := ml) hldLA0 (fperm% hml)
              fsteps_straight; refine wp_ld hldLA ?_; fsteps_straight; fbranch hilt hige
              · rw [hlenANat] at hilt
                have hiHA : i.toNat < hsA.length := hlenA.symm ▸ hilt
                have hiCs2 : i.toNat < cs2.length := Nat.lt_of_lt_of_le hilt hALe
                have hiCsL : i.toNat < csL.length := hcsLL.symm ▸ hiCs2
                have hi1 : (i + 1#64).toNat = i.toNat + 1 := fk_add1_56 hilt hlenALt
                have hldCA := loadVal_of_sep_eq_right (m := ml) hldCA0 (fperm% hml)
                have hldAi :=
                  loadVal_of_sep_eq_right (m := ml) (hldAi0 i hilt) (fperm% hml)
                have hdAi : BigInt.Denotes stl (hsA[i.toNat]'hiHA)
                    (A.terms[i.toNat]'hilt).coeff := by
                  have h := BigIntListDenotes.getElem (BigIntListDenotes.mono hExtL hdenA) i.toNat
                    hiHA (by rw [List.length_map]; exact hilt)
                  simpa [List.getElem_map] using h
                fjoin_vars (inv := fun ch ml1 =>
                  ∃ stl1 : PoolState,
                    stl1.Wf ∧ stl.Extends stl1 ∧
                    (ch = 0#64 ∨ BigInt.Denotes stl1 ch ((A.terms[i.toNat]'hilt).coeff * zc)) ∧
                    (MpolyCtxPtrs ctx pool arena stl1 ar2 ⋆
                     cell64 resPtr cR2 ⋆ cell64 (resPtr + 8#64) eR2 ⋆
                     MpolyMulTermHdr resPtr n1 cs2.length A.nvars ⋆
                     array64 cR2 csL ⋆ array (t := i32) eR2 esL ⋆
                     optExpArrayAt expPtr A.nvars expWs ⋆ Eq mR0) ml1)
                · rintro ⟨stl1, hwfL1, hExtL1, hchRes, hml1⟩
                  have hExt01 := PoolState.Extends.trans hExtL hExtL1
                  fbranch hch0 hchNz
                  · fsteps_straight; exact hFailLoop stl1 csL esL ml1 hwfL1 hExt01 hcsLL hesLL hml1
                  · have hdch : BigInt.Denotes stl1 ch ((A.terms[i.toNat]'hilt).coeff * zc) :=
                      hchRes.elim (fun h => absurd h hchNz) id
                    have hldCR : loadVal ml1 i64 resPtr = some cR2 :=
                      loadVal_cell64 (fperm% hml1)
                    obtain ⟨hstC, hml1a⟩ := array64_store_idx_mp (i := i) (v := ch)
                      hiCsL (fperm% hml1 : (array64 cR2 csL ⋆ _) ml1)
                    have hdenPref' : BigIntListDenotes stl1
                        ((csL.set i.toNat ch).take (i + 1#64).toNat)
                        ((targetTerms.take (i + 1#64).toNat).map (·.coeff)) := by
                      rw [hi1,
                        List.take_succ_eq_append_getElem (by rw [List.length_set]; exact hiCsL),
                        List.getElem_set_self, list_take_set_of_le_b (Nat.le_refl _),
                        List.take_succ_eq_append_getElem (by simp [targetTerms, hilt]),
                        List.map_append, List.map_cons, List.map_nil]
                      exact BigIntListDenotes.append (BigIntListDenotes.mono hExtL1 hdenPref)
                        ⟨by simpa [targetTerms] using hdch, trivial⟩
                    fsteps_straight; refine wp_ld hldCR ?_; fsteps_straight
                    refine wp_st hstC ?_; fsteps_straight; refine wp_join0 (fun ml2 =>
                      ∃ esL' : List (BitVec 32),
                        esL'.length = cs2.length * A.nvars ∧
                        esL'.take ((i.toNat + 1) * A.nvars) =
                          (mpolyEncodeExps targetTerms).take ((i.toNat + 1) * A.nvars) ∧
                        mpolyExpsU32 (targetTerms.take (i.toNat + 1)) ∧
                        (MpolyCtxPtrs ctx pool arena stl1 ar2 ⋆
                         cell64 resPtr cR2 ⋆ cell64 (resPtr + 8#64) eR2 ⋆
                         MpolyMulTermHdr resPtr n1 cs2.length A.nvars ⋆
                         array64 cR2 (csL.set i.toNat ch) ⋆ array (t := i32) eR2 esL' ⋆
                         optExpArrayAt expPtr A.nvars expWs ⋆ Eq mR0) ml2)
                      (fun _ ml2 ⟨esL', hesL'L, htkE', hu32', hml2⟩ => by
                        simp only [Blocks.get]; fsteps_straight
                        exact hBack (i + 1#64) ml2 (by rw [hi1]; exact fk_sub_dec hilt)
                          ⟨stl1, csL.set i.toNat ch, esL', hwfL1, hExt01,
                           by rw [hi1]; exact Nat.succ_le_of_lt hilt, by simp [hcsLL],
                           hesL'L, hdenPref', by rw [hi1]; exact htkE', by rw [hi1]; exact hu32',
                           hml2⟩)
                      (fun J2 hJ2 => ?_)
                    fbranch hnvPos hnvZero
                    · have hnvGt0 : 0 < A.nvars := by rw [← hnvANat]; exact hnvPos
                      have hldER : loadVal (storeMem ml1 i64 (cR2 + i * 8#64) ch)
                          i64 (resPtr + 8#64) = some eR2 :=
                        loadVal_cell64 (fperm% hml1a)
                      have hldEA := loadVal_of_sep_eq_right
                        (m := storeMem ml1 i64 (cR2 + i * 8#64) ch)
                        hldEA0 (fperm% hml1a)
                      have hsumNv : i.toNat * A.nvars + A.nvars = (i.toNat + 1) * A.nvars := by
                        rw [Nat.add_mul, Nat.one_mul]
                      have hbR : i.toNat * A.nvars + A.nvars ≤ cs2.length * A.nvars :=
                        mpb_row_add_le hiCs2
                      have hptrR : eR2 + i * BitVec.ofNat 64 A.nvars * (4 : BitVec 64) =
                          eR2 + BitVec.ofNat 64 (4 * (i.toNat * A.nvars)) :=
                        fk_row_ptr hnvANat hiCs2 (hes2Len ▸ hes2BytesLt)
                      have hFocR := array32_slice_focus (a := eR2) (xs := esL)
                        (off := i.toNat * A.nvars) (len := A.nvars) (hesLL.symm ▸ hbR)
                      have hOptArr : optExpArrayAt expPtr A.nvars expWs =
                          array (t := i32) expPtr expWs := by
                        unfold optExpArrayAt; simp [Nat.ne_of_gt hnvGt0]
                      have hmF := hml1a; rw [hFocR, hOptArr] at hmF
                      obtain ⟨mRestR, hmFocAll, hUnfoc⟩ := sep_focus_reads_array32
                        (m := storeMem ml1 i64 (cR2 + i * 8#64) ch)
                        (hrowA0 hnvALt i hilt) (fperm% hmF)
                      let rowA : List (BitVec 32) :=
                        (A.terms[i.toNat]'hilt).exp.map (BitVec.ofNat 32)
                      have hrowALen : rowA.length = A.nvars := by
                        simp [rowA, (hcanA.1 _ (List.getElem_mem hilt)).2]
                      have hdecA : rowA.map BitVec.toNat = (A.terms[i.toNat]'hilt).exp :=
                        bv32_map_ofNat_toNat (hu32A _ (List.getElem_mem hilt))
                      fsteps_straight; refine wp_ld hldER ?_; fsteps_straight
                      refine wp_ld hldEA ?_; fsteps_straight
                      refine wp_call_spec hExpAdd ?_; dsimp only [vals, Arg.val]
                      rw [hptrR]
                      refine ⟨(esL.drop (i.toNat * A.nvars)).take A.nvars, rowA, expWs, _,
                        by
                          rw [List.length_take_of_le (by
                            rw [List.length_drop, hesLL]; exact mpb_le_sub_of_add_le hbR), hnvANat],
                        by rw [hrowALen, hnvANat], by rw [hexpLen, hnvANat],
                        fperm% hmFocAll, ?_⟩
                      dsimp only; intro rcE dst' ml2 _ hdstLen
                      have hdst'Len : dst'.length = A.nvars := by rw [hdstLen, hnvANat]
                      let esL' := esL.take (i.toNat * A.nvars) ++ dst' ++
                        esL.drop (i.toNat * A.nvars + A.nvars)
                      have hesL'Len : esL'.length = cs2.length * A.nvars :=
                        mpb_es_splice_len hesLL hdst'Len hbR
                      have hRep := array32_slice_repack (a := eR2) (xs := esL) (ys := dst')
                        (off := i.toNat * A.nvars) (len := A.nvars) (hesLL.symm ▸ hbR) hdst'Len
                      refine ⟨fun h1 hfit hmap hml2 => ?_, fun h0 hml2 => ?_⟩
                      · subst h1; fguard; fsteps_straight
                        have hml2R := hUnfoc _ ml2 (fperm% hml2)
                        have hml2' : (MpolyCtxPtrs ctx pool arena stl1 ar2 ⋆
                            cell64 resPtr cR2 ⋆ cell64 (resPtr + 8#64) eR2 ⋆
                            MpolyMulTermHdr resPtr n1 cs2.length A.nvars ⋆
                            array64 cR2 (csL.set i.toNat ch) ⋆ array (t := i32) eR2 esL' ⋆
                            optExpArrayAt expPtr A.nvars expWs ⋆ Eq mR0) ml2 := by
                          rw [hOptArr]; dsimp only [esL']; rw [← hRep]; fperm hml2R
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
                          have hoffLe : i.toNat * A.nvars ≤ esL.length :=
                            hesLL.symm ▸ Nat.le_trans (Nat.le_add_right _ _) hbR
                          have hprefLen : (esL.take (i.toNat * A.nvars) ++ dst').length =
                              i.toNat * A.nvars + A.nvars := by
                            rw [List.length_append, List.length_take_of_le hoffLe, hdst'Len]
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
                      · subst h0; fguard; fsteps_straight
                        have hml2R := hUnfoc _ ml2 (fperm% hml2)
                        have hml2' : (MpolyCtxPtrs ctx pool arena stl1 ar2 ⋆
                            cell64 resPtr cR2 ⋆ cell64 (resPtr + 8#64) eR2 ⋆
                            MpolyMulTermHdr resPtr n1 cs2.length A.nvars ⋆
                            array64 cR2 (csL.set i.toNat ch) ⋆ array (t := i32) eR2 esL' ⋆
                            optExpArrayAt expPtr A.nvars expWs ⋆ Eq mR0) ml2 := by
                          rw [hOptArr]; dsimp only [esL']; rw [← hRep]; fperm hml2R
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
                      fsteps_straight; exact hJ2 (storeMem ml1 i64 (cR2 + i * 8#64) ch)
                        ⟨esL, hesLL, by simp [hnv0], hu32', fperm% hml1a⟩
                · fbranch hcEq1 hcNe1
                  · have hcVal1 : zc = 1 := (BigInt.Denotes.eq_three_iff hdc).mp hcEq1
                    fsteps_straight; refine wp_ld hldCA ?_; fsteps_straight
                    refine wp_ld hldAi ?_; fsteps_straight
                    exact hJ (hsA[i.toNat]'hiHA) ml
                      ⟨stl, hwfL, PoolState.Extends.refl stl,
                       Or.inr (by rw [hcVal1, Int.mul_one]; exact hdAi), hml⟩
                  · have hUnpL := mpolyCtxPtrs_unpack (fperm% hml :
                      (MpolyCtxPtrs ctx pool arena stl ar2 ⋆ _) ml)
                    fsteps_straight; refine wp_ld hldCA ?_; fsteps_straight
                    refine wp_ld hldAi ?_; fsteps_straight
                    refine wp_call_spec hMulOom ?_; dsimp only [vals, Arg.val]
                    refine ⟨stl, (A.terms[i.toNat]'hilt).coeff, zc, _, hwfL, hdAi,
                      BigInt.Denotes.mono hExtL hdc, fperm% hUnpL, ?_⟩
                    dsimp only; intro res stl1 ml1 hwf1 hExtL1 hres hml1
                    have hCtx1 := mpolyCtxPtrs_pack (ctxPtr := ctx) (m := ml1)
                      (fperm% hml1)
                    fsteps_straight; exact hJ res ml1 ⟨stl1, hwf1, hExtL1, hres, fperm% hCtx1⟩
              · rw [hlenANat] at hige
                have hiEq : i.toNat = A.terms.length := Nat.le_antisymm hile hige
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
                unfold MpolyMulTermHdr at hml
                obtain ⟨hstL, hmlEnd⟩ := store_cell64 (m := ml) (BitVec.ofNat 64 A.terms.length)
                  (fperm% hml : (cell64 (resPtr + 16#64) (BitVec.ofNat 64 n1) ⋆ _) ml)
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
                    (by rw [hResDir, List.length_take_of_le (hcsLL.symm ▸ hALe)]; exact htLen.symm)
                    (by rw [List.length_take_of_le (hcsLL.symm ▸ hALe), List.length_drop, hcsLL,
                          Nat.add_sub_of_le hALe])
                    hcs2Lt
                    (by rw [hResDir, List.length_drop, List.length_drop, hesLL, hcsLL, Nat.sub_mul])
                    (by rw [hResDir]; exact hdenPref)
                    (by intro k; rw [hDR2 k, hResDir, hes2Len])
                    (by rw [hResDir, List.length_map]; fperm hmlEnd)
                have hAt := withDom_mono_pred (fun _ ha => fmpzMpolyAtCap_to_at ha) hpack
                fsteps_straight; refine wp_ld hldLA ?_; fsteps_straight
                refine wp_st hstL ?_; fsteps_straight
                exact (hQ 1#64 stl ar2 dRes2 _ (Or.inr rfl)
                  ⟨hwfL, hExtL, hwf2, hExt02⟩ hCons02).1 rfl
                  (ca_mul_term_finish hR (fperm% hAt))
            · fsteps_straight
              have hCtx2 := mpolyCtxPtrs_pack (ctxPtr := ctx) (m := m2) (fperm% hflatR2)
              have hCtx2B : (MpolyCtxPtrs ctx pool arena st ar2 ⋆
                  cell64 resPtr cR2 ⋆ cell64 (resPtr + 8#64) eR2 ⋆
                  MpolyMulTermHdr resPtr n1 cs2.length A.nvars ⋆
                  array64 cR2 cs2 ⋆ array (t := i32) eR2 es2 ⋆
                  optExpArrayAt expPtr A.nvars expWs ⋆ Eq mR0) m2 := by
                unfold MpolyMulTermHdr; fperm hCtx2
              exact hJ 0#64 m2 ⟨st, cs2, es2, hwfSt, PoolState.Extends.refl st, Nat.zero_le _,
                rfl, hes2Len, by simp [BigIntListDenotes], by simp,
                fun _ h => by simp at h, hCtx2B⟩
          · subst h0; subst hdEq
            fguard; fsteps_straight
            have hCtx2 := mpolyCtxPtrs_pack (ctxPtr := ctx) (m := m2) (fperm% hm2)
            have hSl2 := withDom_mono_pred (P' := FmpzMpolySlot resPtr)
              (fun _ hb => fmpzMpolySlotCap_to_slot (fmpzMpolySlotCapNv_to_slotCap
                ⟨n1, cs1, es1, rfl, hb⟩))
              (fperm% hCtx2 :
                (WithDom (FmpzMpolyBufAt resPtr A.nvars n1 cs1 es1) dRes2 ⋆ _) m2)
            exact (hQ 0#64 st ar2 dRes2 m2 (Or.inl rfl)
              ⟨hwfSt, PoolState.Extends.refl st, hwf2, hExt02⟩ hCons02).2 rfl
              (ca_mul_term_finish hR (fperm% hSl2))
        · fsteps_straight; refine wp_ld hldNvR ?_; fsteps_straight
          fbranch hnvNe hnvEq
          · have hneNat : nvRes ≠ A.nvars := fun h => hnvNe (by rw [h])
            obtain ⟨hs0, hs1, hs2, ar1, dRes1, hwf1, hExt1, hCons1, hm1⟩ := hDiffR hneNat
            let m2 := storeMem (storeMem (storeMem m i64 (resPtr + 32#64)
              (BitVec.ofNat 64 A.nvars)) i64 (resPtr + 24#64) 0#64) i64 (resPtr + 16#64) 0#64
            have hCtx1 := mpolyCtxPtrs_pack (ctxPtr := ctx) (m := m2)
              (by dsimp only [m2]; fperm hm1)
            have hBuf := slotCapNv_zero_to_bufAt_wd hnvALt (fperm% hCtx1 :
              (WithDom (FmpzMpolySlotCapNv resPtr A.nvars 0) dRes1 ⋆
                (MpolyCtxPtrs ctx pool arena st ar1 ⋆ optExpArrayAt expPtr A.nvars expWs ⋆
                 Eq mR0)) m2)
            fsteps_straight; refine wp_st hs0 ?_; fsteps_straight
            refine wp_st_imm hs1 ?_; fsteps_straight; refine wp_st_imm hs2 ?_; fsteps_straight
            exact hJ1 m2 ⟨ar1, 0, [], [], dRes1, hwf1, hExt1, hCons1, fperm% hBuf⟩
          · have heqNat : nvRes = A.nvars := by
              have := congrArg BitVec.toNat hnvEq; rw [hnvRNat, hnvANat] at this; exact this
            have hmSame := hSameR heqNat
            have hCtx0 := mpolyCtxPtrs_pack (ctxPtr := ctx) (m := m) (fperm% hmSame)
            obtain ⟨n0, cs0, es0, hBuf⟩ := slotCapNv_to_bufAt_wd
              (fperm% hCtx0 :
                (WithDom (FmpzMpolySlotCapNv resPtr A.nvars alRes) dRes ⋆
                  (MpolyCtxPtrs ctx pool arena st ar ⋆ optExpArrayAt expPtr A.nvars expWs ⋆
                   Eq mR0)) m)
            fsteps_straight; exact hJ1 m ⟨ar, n0, cs0, es0, dRes, hwfAr, ArenaState.Extends.refl ar,
              ArenaState.Conserves.refl ar dRes, fperm% hBuf⟩

private theorem array32_eq_optExpArrayAt {p : BitVec 64} {nv : Nat} {es : List (BitVec 32)}
    (hlen : es.length = nv) : array (t := i32) p es = optExpArrayAt p nv es := by
  unfold optExpArrayAt; by_cases h0 : nv = 0
  · have hes0 : es = [] := List.eq_nil_of_length_eq_zero (hlen.trans h0)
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
    have hUnp := mpolyCtxPtrs_unpack (m := m) (fperm% h)
    have hbytes := array32_sep_cell64_lt (fperm% hUnp :
      (cell64 ctx pool ⋆ array (t := i32) expPtr es ⋆ _) m)
    exact hesLen ▸ mpb_lt_of_mul4_lt64 hbytes
  have hcanA : mpolyIsCanonical A := by
    rcases sep_iff.mp (fperm% hmPR : (PR ⋆ _) m) with ⟨_, _, _, _, ⟨hRa, _⟩, _⟩
    exact (fmpzMpolyReads_unpack hRa).1
  rw [array32_eq_optExpArrayAt hesLen] at hmPR
  rcases sep_iff.mp (fperm% hmPR :
      (FmpzMpolySlot resPtr ⋆ (CaPolyCtxPtrs ctx pool arena st ar ⋆
       optExpArrayAt expPtr A.nvars es ⋆ PR)) m)
    with ⟨mRes, mRest, hu, hd, hSl, hRest⟩
  have hmWd : (CaPolyCtxPtrs ctx pool arena st ar ⋆
      WithDom (FmpzMpolySlot resPtr) (fun k => k ∈ mRes) ⋆
      optExpArrayAt expPtr A.nvars es ⋆ PR) m := by
    have h1 : (WithDom (FmpzMpolySlot resPtr) (fun k => k ∈ mRes) ⋆
        (CaPolyCtxPtrs ctx pool arena st ar ⋆ optExpArrayAt expPtr A.nvars es ⋆ PR)) m :=
      sep_iff.mpr ⟨mRes, mRest, hu, hd, ⟨hSl, fun _ => Iff.rfl⟩, hRest⟩
    fperm h1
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
      (fperm% hm1 : (WithDom P' dRes' ⋆ _) m1)
    rw [array32_eq_optExpArrayAt hesLen]; fperm h1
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
