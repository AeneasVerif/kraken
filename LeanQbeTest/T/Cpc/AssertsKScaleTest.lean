/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Native.NatBytes
import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Examples.Cpc.Wire.Format
import LeanQbe.T.Examples.Cpc.Wire.Opcodes
import LeanQbe.T.Examples.Cpc.Wire.Decode
import LeanQbe.T.Examples.Cpc.Wire.Wf
import LeanQbe.T.Examples.Cpc.Wire.KModel
import LeanQbe.T.Examples.Cpc.Wire.AssertsK
import LeanQbe.T.Examples.Cpc.Audit
import Init.Omega
meta import Lean
meta import LeanQbe.T.Native.NatBytes
meta import LeanQbe.T.Native.Std3GuardElab
meta import LeanQbe.T.Examples.Cpc.Wire.Format
meta import LeanQbe.T.Examples.Cpc.Wire.Opcodes
meta import LeanQbe.T.Examples.Cpc.Wire.Decode
meta import LeanQbe.T.Examples.Cpc.Wire.Wf
meta import LeanQbe.T.Examples.Cpc.Wire.KModel
meta import LeanQbe.T.Examples.Cpc.Wire.AssertsK
meta import LeanQbe.T.Examples.Cpc.Audit

/-!
# CPC Phase 0 PR 0.5 — `KModel`, `assertsK`, `assertsK_iff`, `cpc_refute`, & 100k-Node Kernel Gate

End-to-end verification of `LeanQbe.T.Examples.Cpc.Wire.{KModel,AssertsK}` (`<= std3`, `0` sorry,
`0` `Stage1` imports):
1. Pure kernel `rfl` shape & reduction tests verifying `SizedBytes.Valid`, `Wire.romSliceK`,
   `Wire.fitsK`, `Wire.lemmasK` (`n_lemmas = 0` and `n_lemmas > 0`), and `Wire.assertsK` across
   Core/Bool (`∧`, `∨`, `¬`, `→`, `xor`, `ite`, `=`, `distinct`), UF (`symRef` & curried `symApp`),
   Ints, Reals, FixedSizeBitVectors (including indexed `bvextract` & `bvZeroExtend` via `natTrie`),
   ArraysEx, uninterpreted sorts, and Strings/Sequences.
2. End-to-end `Wire.assertsK_iff`, `Cpc.cpc_refute_emptyRom` (refuting a universally quantified free
   variable `x : Int` under `x > 5` and `x < 3`), `Cpc.cpc_refute` (with non-empty pinned ROM), and
   `Cpc.cpc_refute_of_decodeBytes`.
3. Compile-time `#assert_std3` purity gate and `Cpc.Audit` Stage-1/architecture import-isolation
   check.
4. **Gate G0.4**: direct C++ kernel (`Lean.Kernel.isDefEq`) reduction benchmark on synthetic `CPC1`
   DAGs at `1,001`, `10,001`, and `100,001` nodes confirming linear `O(N log N)` kernel evaluation
   to `100k` nodes.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Cpc.AssertsKScaleTest

open LeanQbe.T.Native
open LeanQbe.T.Examples.Cpc
open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.Wire

/-! ## 1. Problem Assembly Helpers & Kernel-Direct `k_rfl` Tactic -/

local syntax (name := kRflStx) "k_rfl" : tactic

open Lean Elab Tactic Meta in
/-- Close `lhs = rhs` (or a `Bool = true` predicate wrapper such as `SizedBytes.Valid` /
`Prob.Wf`) directly with `@Eq.refl α lhs` checked by the C++ kernel, bypassing elaborator
`Meta.isDefEq`'s recursion-depth limit on byte streams. -/
@[local tactic kRflStx]
private meta def evalKRfl : Tactic := fun _ => do
  let goal ← getMainGoal
  let mut tgt ← instantiateMVars (← goal.getType)
  for _ in [0 : 4] do
    if tgt.eq?.isSome then break
    let some tgt' ← unfoldDefinition? tgt | break
    tgt := tgt'
  let some (α, lhs, rhs) := tgt.eq?
    | throwError "k_rfl: goal is not an equality{indentExpr tgt}"
  if lhs.hasExprMVar || rhs.hasExprMVar then
    throwError "k_rfl: goal contains metavariables{indentExpr tgt}"
  let u ← getLevel α
  goal.assign (mkApp2 (mkConst ``Eq.refl [u]) α lhs)
  replaceMainGoal []

def mkProb (sorts : Array SortRec) (syms : Array SymRec) (nodes : Array NodeRec)
    (pool : Array UInt32 := #[]) (lits : Array UInt64 := #[])
    (asserts : Array UInt32 := #[]) (lemmas : Array UInt32 := #[])
    (romBytes : UInt32 := 0) : Prob :=
  let hdr0 : ProbHeader :=
    { magic := probMagic, version := formatVersion,
      nSorts := UInt32.ofNat sorts.size, nSyms := UInt32.ofNat syms.size,
      nNodes := UInt32.ofNat nodes.size, nPool := UInt32.ofNat pool.size,
      nLit := UInt32.ofNat lits.size, nAsserts := UInt32.ofNat asserts.size,
      nLemmas := UInt32.ofNat lemmas.size, nDt := 0, probBytes := 0, romBytes }
  { header := { hdr0 with probBytes := UInt32.ofNat hdr0.layout.totalBytes },
    sorts, syms, nodes, pool, lits, asserts, lemmas, dt := #[] }

def mkBaseKModel (sorts : Lean.RArray SmtSort)
    (syms : Lean.RArray (KSymEntry Rat (fun _ => Nat) (fun _ => PUnit))) : KModel :=
  { R := Rat
    realField := instRealFieldRat
    U := fun _ => Nat
    uNonempty := fun _ => ⟨0⟩
    D := fun _ => PUnit
    dNonempty := fun _ => ⟨PUnit.unit⟩
    divZ := fun _ => 0
    modZ := fun _ => 0
    divR := fun _ => 0
    sorts
    syms }

-- Sorts: 0 = Bool, 1 = Int
-- Syms:  0 = x : Int, 1 = p : Bool, 2 = f : Int → Int → Int (pool[0..2] = [1, 1])
def ufIntProb (lemmas : Array UInt32) (romLen : UInt32) : Prob :=
  let sorts : Array SortRec :=
    #[ { self := 0, kind := .bool, a := 0, b := 0 }
     , { self := 1, kind := .int,  a := 0, b := 0 } ]
  let syms : Array SymRec :=
    #[ { self := 0, kind := .funSym, arity := 0, retSort := 1, argPoolOff := 0 }
     , { self := 1, kind := .funSym, arity := 0, retSort := 0, argPoolOff := 0 }
     , { self := 2, kind := .funSym, arity := 2, retSort := 1, argPoolOff := 0 } ]
  let nodes : Array NodeRec :=
    #[ { a0 := 0, a1 := 0, op := NodeOp.symRef.toUInt16,    ar := .symRef,  sortId := 1 }
     , { a0 := 1, a1 := 0, op := NodeOp.symRef.toUInt16,    ar := .symRef,  sortId := 0 }
     , { a0 := 0, a1 := 1, op := NodeOp.intPos.toUInt16,    ar := .literal, sortId := 1 }
     , { a0 := 1, a1 := 1, op := NodeOp.intNeg.toUInt16,    ar := .literal, sortId := 1 }
     , { a0 := 2, a1 := 3, op := NodeOp.symApp.toUInt16,    ar := .symApp,  sortId := 1 }
     , { a0 := 4, a1 := 2, op := NodeOp.intGt.toUInt16,     ar := .inline2, sortId := 0 }
     , { a0 := 0, a1 := 0, op := NodeOp.boolFalse.toUInt16, ar := .inline0, sortId := 0 }
     , { a0 := 6, a1 := 0, op := NodeOp.not.toUInt16,       ar := .inline1, sortId := 0 }
     , { a0 := 1, a1 := 7, op := NodeOp.implies.toUInt16,   ar := .inline2, sortId := 0 }
     , { a0 := 5, a1 := 3, op := NodeOp.ite.toUInt16,       ar := .pooled,  sortId := 1 }
     , { a0 := 9, a1 := 0, op := NodeOp.eq.toUInt16,        ar := .inline2, sortId := 0 } ]
  mkProb sorts syms nodes #[1, 1, 2, 0, 3, 1, 0, 2] #[3, 2] #[5, 8, 10] lemmas romLen

def sampleRomBytes : List UInt8 := [0xCA, 0xFE, 0xBA, 0xBE]

-- Sorts: 0 = Bool, 1 = Int, 2 = BitVec 4, 3 = BitVec 8; Sym 0 = v : BitVec 8
def bvProb : Prob :=
  let sorts : Array SortRec :=
    #[ { self := 0, kind := .bool, a := 0, b := 0 }
     , { self := 1, kind := .int,  a := 0, b := 0 }
     , { self := 2, kind := .bv,   a := 4, b := 0 }
     , { self := 3, kind := .bv,   a := 8, b := 0 } ]
  let syms : Array SymRec :=
    #[ { self := 0, kind := .funSym, arity := 0, retSort := 3, argPoolOff := 0 } ]
  let nodes : Array NodeRec :=
    #[ { a0 := 0, a1 := 0, op := NodeOp.symRef.toUInt16,       ar := .symRef,  sortId := 3 }
     , { a0 := 0, a1 := 1, op := NodeOp.intPos.toUInt16,       ar := .literal, sortId := 1 }
     , { a0 := 1, a1 := 1, op := NodeOp.intPos.toUInt16,       ar := .literal, sortId := 1 }
     , { a0 := 0, a1 := 3, op := NodeOp.bvextract.toUInt16,    ar := .pooled,  sortId := 2 }
     , { a0 := 2, a1 := 3, op := NodeOp.bvZeroExtend.toUInt16, ar := .inline2, sortId := 3 }
     , { a0 := 2, a1 := 1, op := NodeOp.bvLit.toUInt16,        ar := .literal, sortId := 3 }
     , { a0 := 4, a1 := 5, op := NodeOp.bvadd.toUInt16,        ar := .inline2, sortId := 3 }
     , { a0 := 0, a1 := 6, op := NodeOp.bvult.toUInt16,        ar := .inline2, sortId := 0 } ]
  mkProb sorts syms nodes #[1, 2, 0] #[7, 4, 0x0F] #[7]

-- Sorts: 0 = Bool, 1 = Int, 2 = Real, 3 = Array Int Int, 4 = USort 0, 5 = Char, 6 = Seq Char
def richTheoryProb : Prob :=
  let sorts : Array SortRec :=
    #[ { self := 0, kind := .bool,  a := 0, b := 0 }
     , { self := 1, kind := .int,   a := 0, b := 0 }
     , { self := 2, kind := .real,  a := 0, b := 0 }
     , { self := 3, kind := .array, a := 1, b := 1 }
     , { self := 4, kind := .usort, a := 0, b := 0 }
     , { self := 5, kind := .char,  a := 0, b := 0 }
     , { self := 6, kind := .seq,   a := 5, b := 0 } ]
  let syms : Array SymRec :=
    #[ { self := 0, kind := .funSym, arity := 0, retSort := 4, argPoolOff := 0 }
     , { self := 1, kind := .funSym, arity := 0, retSort := 4, argPoolOff := 0 } ]
  let ratLimbs := ((ratToLimbsLE? ((3 : Int) / 2)).getD []).toArray
  let rLen := UInt32.ofNat ratLimbs.size
  let lits : Array UInt64 := ratLimbs ++ #[7, 65, 66]
  let nodes : Array NodeRec :=
    #[ { a0 := rLen, a1 := 1, op := NodeOp.intPos.toUInt16, ar := .literal, sortId := 1 }
     , { a0 := 0, a1 := 0, op := NodeOp.toReal.toUInt16, ar := .inline1, sortId := 2 }
     , { a0 := 0, a1 := rLen, op := NodeOp.realLit.toUInt16, ar := .literal, sortId := 2 }
     , { a0 := 2, a1 := 1, op := NodeOp.realLt.toUInt16, ar := .inline2, sortId := 0 }
     , { a0 := 0, a1 := 0, op := NodeOp.arrayConst.toUInt16, ar := .inline1, sortId := 3 }
     , { a0 := 0, a1 := 3, op := NodeOp.arrayStore.toUInt16, ar := .pooled, sortId := 3 }
     , { a0 := 5, a1 := 0, op := NodeOp.arraySelect.toUInt16, ar := .inline2, sortId := 1 }
     , { a0 := 6, a1 := 0, op := NodeOp.eq.toUInt16, ar := .inline2, sortId := 0 }
     , { a0 := 0, a1 := 0, op := NodeOp.symRef.toUInt16, ar := .symRef, sortId := 4 }
     , { a0 := 1, a1 := 0, op := NodeOp.symRef.toUInt16, ar := .symRef, sortId := 4 }
     , { a0 := 8, a1 := 9, op := NodeOp.distinct.toUInt16, ar := .inline2, sortId := 0 }
     , { a0 := rLen + 1, a1 := 2, op := NodeOp.strLit.toUInt16, ar := .literal, sortId := 6 }
     , { a0 := 11, a1 := 0, op := NodeOp.seqLen.toUInt16, ar := .inline1, sortId := 1 }
     , { a0 := 12, a1 := 0, op := NodeOp.intLe.toUInt16, ar := .inline2, sortId := 0 } ]
  mkProb sorts syms nodes #[4, 0, 0] lits #[3, 7, 10, 13]

-- Unsatisfiable problem: `x > 5 ∧ x < 3` (`x : Int`, 0-ary `FUN` symbol 0).
def unsatIntProb (romLen : UInt32 := 0) : Prob :=
  let sorts : Array SortRec :=
    #[ { self := 0, kind := .bool, a := 0, b := 0 }
     , { self := 1, kind := .int,  a := 0, b := 0 } ]
  let syms : Array SymRec :=
    #[ { self := 0, kind := .funSym, arity := 0, retSort := 1, argPoolOff := 0 } ]
  let nodes : Array NodeRec :=
    #[ { a0 := 0, a1 := 0, op := NodeOp.symRef.toUInt16, ar := .symRef,  sortId := 1 }
     , { a0 := 0, a1 := 1, op := NodeOp.intPos.toUInt16, ar := .literal, sortId := 1 }
     , { a0 := 1, a1 := 1, op := NodeOp.intPos.toUInt16, ar := .literal, sortId := 1 }
     , { a0 := 0, a1 := 1, op := NodeOp.intGt.toUInt16,  ar := .inline2, sortId := 0 }
     , { a0 := 0, a1 := 2, op := NodeOp.intLt.toUInt16,  ar := .inline2, sortId := 0 } ]
  mkProb sorts syms nodes #[] #[5, 3] #[3, 4] #[] romLen

def unsatIntProb0 : Prob := unsatIntProb 0
def unsatIntProb4 : Prob := unsatIntProb 4

private def leFast : Nat → List UInt8 → Nat × Nat
  | 0, bs => (littleEndian bs, 2 ^ (8 * bs.length))
  | _ + 1, [] => (0, 1)
  | _ + 1, [b] => (b.toNat, 256)
  | fuel + 1, bs =>
    let h := bs.length / 2
    let lo := leFast fuel (bs.take h)
    let hi := leFast fuel (bs.drop h)
    (lo.1 + lo.2 * hi.1, lo.2 * hi.2)

private theorem leFast_eq : ∀ (fuel : Nat) (bs : List UInt8),
    leFast fuel bs = (littleEndian bs, 2 ^ (8 * bs.length))
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | _ + 1, [b] => by simp [leFast, littleEndian]
  | fuel + 1, b0 :: b1 :: rest => by
    unfold leFast; dsimp only
    rw [leFast_eq fuel, leFast_eq fuel, ← littleEndian_append, ← Nat.pow_add, ← Nat.mul_add,
        ← List.length_append, List.take_append_drop]

private def sbFast (bs : List UInt8) : SizedBytes :=
  let r := leFast 12 bs
  ⟨bs.length, r.1 + r.2⟩

private theorem sbFast_eq_ofList (bs : List UInt8) : sbFast bs = SizedBytes.ofList bs := by
  simp [sbFast, SizedBytes.ofList, encodeBytes, leFast_eq]

def sampleRomPin : SizedBytes := sbFast sampleRomBytes
def ufIntIn0NoLem : SizedBytes := sbFast (ufIntProb #[] 0).toBytes
def ufIntIn0WithLemAndRom : SizedBytes := sbFast ((ufIntProb #[8, 10] 4).toBytes ++ sampleRomBytes)
def bvIn0 : SizedBytes := sbFast bvProb.toBytes
def richIn0 : SizedBytes := sbFast richTheoryProb.toBytes
def unsatIn0 : SizedBytes := sbFast unsatIntProb0.toBytes
def unsatIn0WithRom : SizedBytes := sbFast (unsatIntProb4.toBytes ++ sampleRomBytes)
def dummyCert : SizedBytes := SizedBytes.ofList []

#guard (ufIntProb #[] 0).checkWf
#guard (ufIntProb #[8, 10] 4).checkWf
#guard bvProb.checkWf
#guard richTheoryProb.checkWf
#guard unsatIntProb0.checkWf
#guard unsatIntProb4.checkWf
#guard emptyRom.toList == []

/-! ### 1A. Core + Bool + UF + Int + Multi-Assertion + `lemmasK` + `romSliceK` (`rfl`) -/

def ufIntKModel (xVal : Int) (pVal : Prop) (fVal : Int → Int → Int) : KModel :=
  mkBaseKModel
    (.branch 1 (.leaf .bool) (.leaf .int))
    (.branch 1
      (.leaf ⟨[], .int, xVal⟩)
      (.branch 2 (.leaf ⟨[], .bool, pVal⟩) (.leaf ⟨[.int, .int], .int, fVal⟩)))

theorem ufIntIn0NoLem_valid : ufIntIn0NoLem.Valid := by k_rfl
theorem ufIntIn0NoLem_romSlice : romSliceK ufIntIn0NoLem.n = emptyRom.n := by k_rfl
theorem ufIntIn0WithRom_romSlice : romSliceK ufIntIn0WithLemAndRom.n = sampleRomPin.n := by k_rfl

theorem ufInt_fitsK_rfl (x : Int) (P : Prop) (f : Int → Int → Int) :
    fitsK (ufIntKModel x P f) ufIntIn0NoLem.n = true := by k_rfl

-- Fail-closed `fitsK`: mismatched return sort on symbol 2 (`Bool` vs `Int`) rejects by `rfl`.
def badSymKModel : KModel :=
  mkBaseKModel
    (.branch 1 (.leaf .bool) (.leaf .int))
    (.branch 1
      (.leaf ⟨[], .int, (0 : Int)⟩)
      (.branch 2 (.leaf ⟨[], .bool, True⟩) (.leaf ⟨[.int, .int], .bool, fun _ _ => True⟩)))

theorem ufInt_fitsK_badSym_false : fitsK badSymKModel ufIntIn0NoLem.n = false := by k_rfl

-- `lemmasK` reduces to `True` in `O(1)` when `n_lemmas = 0`, and to `L₀ ∧ L₁` when `n_lemmas = 2`.
theorem ufInt_lemmasK_zero_rfl (x : Int) (P : Prop) (f : Int → Int → Int) :
    lemmasK (ufIntKModel x P f) ufIntIn0NoLem.n = True := by k_rfl

theorem ufInt_lemmasK_two_rfl (x : Int) (P : Prop) (f : Int → Int → Int) :
    lemmasK (ufIntKModel x P f) ufIntIn0WithLemAndRom.n =
      (Ops.Core.smtImp P (Ops.Core.smtNot False) ∧ Ops.Core.smtIte P x (3 : Int) = x) := by k_rfl

-- `assertsK` reduces by kernel `rfl` to right-associated `P₀ ∧ P₁ ∧ P₂` (no trailing `∧ True`).
theorem ufInt_assertsK_shape_rfl (x : Int) (P : Prop) (f : Int → Int → Int) :
    assertsK (ufIntKModel x P f) ufIntIn0NoLem.n =
      (Ops.Ints.intGt (f x (-2 : Int)) (3 : Int) ∧
       Ops.Core.smtImp P (Ops.Core.smtNot False) ∧
       Ops.Core.smtIte P x (3 : Int) = x) := by k_rfl

/-! ### 1B. BitVec + Indexed `natTrie` Ops (`bvextract`, `bvZeroExtend`, `bvadd`, `bvult`) -/

def bvKModel (v : BitVec 8) : KModel :=
  mkBaseKModel
    (.branch 2 (.branch 1 (.leaf .bool) (.leaf .int)) (.branch 3 (.leaf (.bv 4)) (.leaf (.bv 8))))
    (.leaf ⟨[], .bv 8, v⟩)

theorem bv_fitsK_rfl (v : BitVec 8) : fitsK (bvKModel v) bvIn0.n = true := by k_rfl

theorem bv_assertsK_rfl (v : BitVec 8) :
    assertsK (bvKModel v) bvIn0.n =
      Ops.Bv.bvult v
        (Ops.Bv.bvadd (Ops.Bv.bvzeroExtend 4 (Ops.Bv.bvextract 7 4 v)) (BitVec.ofNat 8 0x0F)) := by
  k_rfl

/-! ### 1C. Reals, Arrays, Uninterpreted Sorts, & Strings/Sequences (`rfl`) -/

def richSortsRArray : Lean.RArray SmtSort :=
  .branch 4
    (.branch 2 (.branch 1 (.leaf .bool) (.leaf .int))
               (.branch 3 (.leaf .real) (.leaf (.array .int .int))))
    (.branch 6 (.branch 5 (.leaf (.usort 0)) (.leaf .char))
               (.leaf (.seq .char)))

def richKModel (u0 u1 : Nat) : KModel :=
  mkBaseKModel richSortsRArray (.branch 1 (.leaf ⟨[], .usort 0, u0⟩) (.leaf ⟨[], .usort 0, u1⟩))

theorem rich_fitsK_rfl (u0 u1 : Nat) : fitsK (richKModel u0 u1) richIn0.n = true := by k_rfl

theorem rich_assertsK_rfl (u0 u1 : Nat) :
    assertsK (richKModel u0 u1) richIn0.n =
      (Ops.Reals.realLt (RealField.ofRat (R := Rat) ((3 : Int) / 2))
         (Ops.Reals.toReal (R := Rat) (7 : Int)) ∧
       Ops.Arrays.select
         (Ops.Arrays.store (Ops.Arrays.constArray (α := Int) (7 : Int)) (7 : Int) (7 : Int))
         (7 : Int) = (7 : Int) ∧
       Ops.Core.smtDistinct [u0, u1] ∧
       Ops.Ints.intLe (2 : Int) (7 : Int)) := by k_rfl

#guard fitsK (KModel.ratDefault richTheoryProb.resolvedSorts
  #[{ args := [], ret := .usort 0 }, { args := [], ret := .usort 0 }]) richIn0.n == true

theorem rarrayOfArrayD_smoke :
    (rarrayOfArrayD #[SmtSort.bool, .int, .real] .bool).get 2 = .real :=
  rarrayOfArrayD_get #[SmtSort.bool, .int, .real] .bool (i := 2) (by decide)

theorem ofModel_fitsK_smoke :
    let m0 : Model bvProb.sig :=
      { R := Rat, realField := instRealFieldRat, U := fun _ => PUnit,
        uNonempty := fun _ => ⟨PUnit.unit⟩, D := fun _ => PUnit,
        dNonempty := fun _ => ⟨PUnit.unit⟩,
        sym := fun ⟨0, _⟩ => (0#8 : BitVec 8),
        divZ := fun _ => 0, modZ := fun _ => 0, divR := fun _ => 0 }
    fitsK (KModel.ofModel bvProb m0) bvIn0.n = true := by intro m0; k_rfl

/-! ## 2. End-to-End `assertsK_iff` & `cpc_refute` Free-Variable Refutation (`<= std3`) -/

def mkIntVarKModel (x : Int) : KModel :=
  mkBaseKModel (.branch 1 (.leaf .bool) (.leaf .int)) (.leaf ⟨[], .int, x⟩)

section RefuteTests

private theorem unsatIntProb_wf (romLen : UInt32)
    (hwfB : (unsatIntProb romLen).wellFramedB = true) : (unsatIntProb romLen).Wf := by
  have hdt : ((unsatIntProb romLen).header.nDt != 0) = false := rfl
  have hk1 : (SymKind.funSym == SymKind.funSym) = true := rfl
  have hk2 : (SymKind.funSym == SymKind.varSym) = false := rfl
  have hop : (NodeOp.symRef != NodeOp.symRef) = false := rfl
  unfold Prob.Wf Prob.checkWf validateProbTables?
  rw [hwfB, hdt]
  dsimp only [unsatIntProb, mkProb, Bool.not_true, Bool.false_or, bind, Option.bind,
    resolveSortTable?, resolveSortRec?, resolveSymTable?, resolveSymRec?, SymRec.arityValid,
    validateNodeTable?, validateNodeRec?, NodeOp.ofUInt16?, NodeOp.toUInt16,
    isNonOpNodeTag, isBinderNodeOp, checkOpTypingB, allEqSort, allBoolNodeIdsB]
  simp [hk1, hk2, hop, resolvePoolSorts?, extractLitLimbs?, nonZeroTopLimbB]

private theorem unsatIntProb0_wf : unsatIntProb0.Wf := unsatIntProb_wf 0 (by k_rfl)
private theorem unsatIntProb4_wf : unsatIntProb4.Wf := unsatIntProb_wf 4 (by k_rfl)
private theorem unsatIn0_valid : unsatIn0.Valid := by k_rfl
private theorem unsatIn0WithRom_valid : unsatIn0WithRom.Valid := by k_rfl
private theorem sampleRomPin_valid : sampleRomPin.Valid := by k_rfl
private theorem dummyCert_valid : dummyCert.Valid := by k_rfl

private theorem unsatVar0_fitsK (x : Int) : fitsK (mkIntVarKModel x) unsatIn0.n = true := by k_rfl
private theorem unsatVar4_fitsK (x : Int) :
    fitsK (mkIntVarKModel x) unsatIn0WithRom.n = true := by k_rfl

private theorem unsatIn0_toList_eq : unsatIn0.toList = unsatIntProb0.toBytes := by
  unfold unsatIn0; rw [sbFast_eq_ofList, SizedBytes.toList_ofList]

private theorem unsatIn0WithRom_toList_eq :
    unsatIn0WithRom.toList = unsatIntProb4.toBytes ++ sampleRomBytes := by
  unfold unsatIn0WithRom; rw [sbFast_eq_ofList, SizedBytes.toList_ofList]

private theorem unsatIn0_split :
    splitIn0 unsatIn0.toList = some (unsatIntProb0, []) := by
  rw [unsatIn0_toList_eq]
  simpa using splitIn0_append (p := unsatIntProb0) (rom := []) (by k_rfl) rfl

private theorem unsatIn0WithRom_split :
    splitIn0 unsatIn0WithRom.toList = some (unsatIntProb4, sampleRomBytes) := by
  rw [unsatIn0WithRom_toList_eq]
  exact splitIn0_append (p := unsatIntProb4) (rom := sampleRomBytes) (by k_rfl) rfl

private theorem toModel_ofModel_eq {b : SizedBytes} {p : Prob} {rom : List UInt8}
    (M₀ : Model p.sig) (hd : splitIn0 b.toList = some (p, rom))
    (hfit : fitsK (KModel.ofModel p M₀) b.n = true) :
    (KModel.ofModel p M₀).toModel hd hfit = M₀ := by
  cases M₀ with
  | mk R rf U uN D dN sym dZ mZ dR =>
    dsimp only [KModel.toModel, KModel.ofModel]
    congr 1; funext ⟨i, hi⟩
    let dummySym : KSymEntry R U D := ⟨[], .bool, True⟩
    let symArr : Array (KSymEntry R U D) :=
      ((List.range p.sig.funs.length).map fun k =>
        if hk : k < p.sig.funs.length then
          ⟨(p.sig.funs.get ⟨k, hk⟩).args, (p.sig.funs.get ⟨k, hk⟩).ret, sym ⟨k, hk⟩⟩
        else dummySym).toArray
    have hget : (rarrayOfArrayD symArr dummySym).get i =
        ⟨(p.sig.funs.get ⟨i, hi⟩).args, (p.sig.funs.get ⟨i, hi⟩).ret, sym ⟨i, hi⟩⟩ := by
      rw [rarrayOfArrayD_get symArr dummySym (by simp [symArr, hi])]
      simp [symArr, hi]
      congr
      exact List.getElem_range _
    change (let fe := (rarrayOfArrayD symArr dummySym).get i
      let fs := p.sig.funs.get ⟨i, hi⟩
      if h : fe.dom = fs.args ∧ fe.ret = fs.ret then h.2 ▸ h.1 ▸ fe.interp else _) = sym ⟨i, hi⟩
    dsimp only
    rw [hget]
    simp

private theorem unsat_of_assertsK {p : Prob} {rom : List UInt8}
    (b : SizedBytes) (hv : b.Valid) (hsplit : splitIn0 b.toList = some (p, rom)) (hwf : p.Wf)
    (hfit : ∀ M₀ : Model p.sig, fitsK (KModel.ofModel p M₀) b.n = true)
    (hrefute : ∀ M₀ : Model p.sig, ¬ assertsK (KModel.ofModel p M₀) b.n) :
    p.Unsat := by
  intro M₀ ⟨hAss, _⟩
  have hiff := (assertsK_iff b hv hsplit hwf (KModel.ofModel p M₀) (hfit M₀)).1
  rw [toModel_ofModel_eq M₀ hsplit (hfit M₀)] at hiff
  exact hrefute M₀ (hiff.mpr hAss)

private theorem refute_gt5_lt3 (KM : KModel) (x : Int) :
    ∀ n : Nat, (x > 5 ∧ x < 3) = assertsK KM n → ¬ assertsK KM n :=
  fun _ hEq hK => by
    have ⟨_, _⟩ : x > 5 ∧ x < 3 := hEq ▸ hK
    omega

private theorem unsatIntProb0_unsat : unsatIntProb0.Unsat :=
  unsat_of_assertsK unsatIn0 unsatIn0_valid unsatIn0_split unsatIntProb0_wf
    (fun _ => by k_rfl)
    (fun M₀ => refute_gt5_lt3 (KModel.ofModel unsatIntProb0 M₀)
      (M₀.sym ⟨0, Nat.zero_lt_one⟩) unsatIn0.n (by k_rfl))

private theorem unsatIntProb4_unsat : unsatIntProb4.Unsat :=
  unsat_of_assertsK unsatIn0WithRom unsatIn0WithRom_valid unsatIn0WithRom_split
    unsatIntProb4_wf (fun _ => by k_rfl)
    (fun M₀ => refute_gt5_lt3 (KModel.ofModel unsatIntProb4 M₀)
      (M₀.sym ⟨0, Nat.zero_lt_one⟩) unsatIn0WithRom.n (by k_rfl))

/-- Direct application of `Wire.assertsK_iff` for an arbitrary free variable `x : Int`. -/
theorem unsat_assertsK_iff_demo (x : Int) :
    (assertsK (mkIntVarKModel x) unsatIn0.n ↔
      unsatIntProb0.Holds
        ((mkIntVarKModel x).toModel (b := unsatIn0) unsatIn0_split (unsatVar0_fitsK x))
        unsatIntProb0.asserts) ∧
    (lemmasK (mkIntVarKModel x) unsatIn0.n ↔
      unsatIntProb0.Holds
        ((mkIntVarKModel x).toModel (b := unsatIn0) unsatIn0_split (unsatVar0_fitsK x))
        unsatIntProb0.lemmas) :=
  assertsK_iff unsatIn0 unsatIn0_valid unsatIn0_split unsatIntProb0_wf
    (mkIntVarKModel x) (unsatVar0_fitsK x)

private theorem mk_cpcPost {romSound : List UInt8 → Prop}
    (l0 l1 : List UInt8) (p : Prob) (rom : List UInt8)
    (hsplit : splitIn0 l0 = some (p, rom)) (hwf : p.Wf)
    (hunsat : romSound rom → p.Unsat) :
    cpcPost romSound #[l0, l1] ⟨1#64, #[]⟩ :=
  ⟨Or.inr rfl, fun _ => ⟨Nat.zero_lt_succ 1, p, rom, hsplit, hwf, hunsat⟩⟩

private theorem unsat_cpcPost_empty :
    cpcPost (fun _ => True) #[unsatIn0.toList, dummyCert.toList] ⟨1#64, #[]⟩ :=
  mk_cpcPost unsatIn0.toList dummyCert.toList unsatIntProb0 [] unsatIn0_split
    unsatIntProb0_wf (fun _ => unsatIntProb0_unsat)

/-- **End-to-end Ruling 2 tactic pattern (`<= std3`)**: refutes universally quantified `x : Int`
with `h1 : x > 5` and `h2 : x < 3` by discharging `hv`, `hrom`, `hfit`, and `hlem` via kernel `rfl`
and applying the reduced `¬ assertsK` directly to `⟨h1, h2⟩`. -/
theorem refute_free_var_demo (x : Int) (h1 : x > 5) (h2 : x < 3) : False := by
  have hgo : ∀ (b c : SizedBytes), b.Valid →
      cpcPost (fun _ => True) #[b.toList, c.toList] ⟨1#64, #[]⟩ →
      romSliceK b.n = emptyRom.n → fitsK (mkIntVarKModel x) b.n = true →
      True = lemmasK (mkIntVarKModel x) b.n →
      (x > 5 ∧ x < 3) = assertsK (mkIntVarKModel x) b.n → False :=
    fun b c hv hp hr hf hl ha =>
      cpc_refute_emptyRom b c hv hp hr (mkIntVarKModel x) hf (hl ▸ trivial) (ha ▸ ⟨h1, h2⟩)
  exact hgo unsatIn0 dummyCert unsatIn0_valid unsat_cpcPost_empty (by k_rfl)
    (unsatVar0_fitsK x) (by k_rfl) (by k_rfl)

/-- End-to-end `cpc_refute` with a non-empty pinned ROM (`sampleRomPin`) and custom `romSound`. -/
theorem refute_with_pinned_rom_demo (x : Int) (h1 : x > 5) (h2 : x < 3) : False := by
  let romSound : List UInt8 → Prop := fun bs => bs = sampleRomBytes
  have hpost : cpcPost romSound #[unsatIn0WithRom.toList, dummyCert.toList] ⟨1#64, #[]⟩ :=
    mk_cpcPost unsatIn0WithRom.toList dummyCert.toList unsatIntProb4 sampleRomBytes
      unsatIn0WithRom_split unsatIntProb4_wf (fun _ => unsatIntProb4_unsat)
  have hromList : sampleRomPin.toList = sampleRomBytes := by
    unfold sampleRomPin; rw [sbFast_eq_ofList, SizedBytes.toList_ofList]
  have hgo : ∀ (b c : SizedBytes), b.Valid →
      cpcPost romSound #[b.toList, c.toList] ⟨1#64, #[]⟩ →
      romSliceK b.n = sampleRomPin.n → fitsK (mkIntVarKModel x) b.n = true →
      True = lemmasK (mkIntVarKModel x) b.n →
      (x > 5 ∧ x < 3) = assertsK (mkIntVarKModel x) b.n → False :=
    fun b c hv hp hr hf hl ha =>
      cpc_refute (romSound := romSound) sampleRomPin sampleRomPin_valid hromList b c hv hp hr
        (mkIntVarKModel x) hf (hl ▸ trivial) (ha ▸ ⟨h1, h2⟩)
  exact hgo unsatIn0WithRom dummyCert unsatIn0WithRom_valid hpost (by k_rfl)
    (unsatVar4_fitsK x) (by k_rfl) (by k_rfl)

/-- End-to-end `cpc_refute_of_decodeBytes` (`FastInterp.AttestBridge` buffer shape). -/
theorem refute_of_decodeBytes_demo (x : Int) (h1 : x > 5) (h2 : x < 3) : False := by
  have hgo : ∀ (b c : SizedBytes), b.Valid → c.Valid →
      cpcPost (fun _ => True) #[b.toList, c.toList] ⟨1#64, #[]⟩ →
      romSliceK b.n = emptyRom.n → fitsK (mkIntVarKModel x) b.n = true →
      True = lemmasK (mkIntVarKModel x) b.n →
      (x > 5 ∧ x < 3) = assertsK (mkIntVarKModel x) b.n → False := by
    intro b c hvb hvc hp hr hf hl ha
    rw [SizedBytes.toList_eq_decodeBytes hvb, SizedBytes.toList_eq_decodeBytes hvc] at hp
    exact cpc_refute_of_decodeBytes emptyRom emptyRom_valid trivial b c hvb hvc hp hr
      (mkIntVarKModel x) hf (hl ▸ trivial) (ha ▸ ⟨h1, h2⟩)
  exact hgo unsatIn0 dummyCert unsatIn0_valid dummyCert_valid unsat_cpcPost_empty (by k_rfl)
    (unsatVar0_fitsK x) (by k_rfl) (by k_rfl)

end RefuteTests

/-! ## 3. `#assert_std3` Purity Gate & Stage-1 Import-Isolation Audit -/

#assert_std3 LeanQbe.T.Examples.Cpc.Wire.romSliceK
#assert_std3 LeanQbe.T.Examples.Cpc.Wire.fitsK
#assert_std3 LeanQbe.T.Examples.Cpc.Wire.evalNodesK
#assert_std3 LeanQbe.T.Examples.Cpc.Wire.assertsK
#assert_std3 LeanQbe.T.Examples.Cpc.Wire.lemmasK
#assert_std3 LeanQbe.T.Examples.Cpc.Wire.romSliceK_eq_encodeBytes
#assert_std3 LeanQbe.T.Examples.Cpc.Wire.fitsK_sound
#assert_std3 LeanQbe.T.Examples.Cpc.Wire.evalPureOpK_eq_evalPureOp?
#assert_std3 LeanQbe.T.Examples.Cpc.Wire.evalNodesK_get_eq_evalNode
#assert_std3 LeanQbe.T.Examples.Cpc.Wire.assertsK_iff
#assert_std3 LeanQbe.T.Examples.Cpc.cpc_refute
#assert_std3 LeanQbe.T.Examples.Cpc.cpc_refute_of_decodeBytes
#assert_std3 LeanQbe.T.Examples.Cpc.cpc_refute_emptyRom
#assert_std3 unsat_assertsK_iff_demo
#assert_std3 refute_free_var_demo
#assert_std3 refute_with_pinned_rom_demo
#assert_std3 refute_of_decodeBytes_demo

/-! ## 4. Gate G0.4 — Linear C++ Kernel Reduction Benchmark (`1k`, `10k`, `100k` Nodes) -/

/-- Parametric `KModel` used by the `1k`..`100k` C++ kernel `Kernel.isDefEq` scaling benchmark:
Sort 0 = `.bool`, Symbol 0 = `P : Prop` (0-ary `FUN`). -/
def scaleBenchKModel (P : Prop) : KModel :=
  mkBaseKModel (.leaf .bool) (.leaf ⟨[], .bool, P⟩)

meta section

open Lean Elab Command

private def pushU32LE (ba : ByteArray) (w : UInt32) : ByteArray :=
  let b0 : UInt8 := UInt8.ofNat (w.toNat &&& 0xFF)
  let b1 : UInt8 := UInt8.ofNat ((w.toNat >>> 8) &&& 0xFF)
  let b2 : UInt8 := UInt8.ofNat ((w.toNat >>> 16) &&& 0xFF)
  let b3 : UInt8 := UInt8.ofNat ((w.toNat >>> 24) &&& 0xFF)
  (((ba.push b0).push b1).push b2).push b3

private def pushRec (ba : ByteArray) (w0 w1 w2 w3 : UInt32) : ByteArray :=
  pushU32LE (pushU32LE (pushU32LE (pushU32LE ba w0) w1) w2) w3

/-- Build a valid `CPC1` `Prob` byte buffer with `nNodes = 2 * m + 1` DAG nodes forming a reversed
complete binary tree of depth `⌈log₂(2m + 1)⌉`:
- Leaves `0 .. m`: alternating `symRef 0` (`P`) and `boolTrue` (`True`).
- Internal nodes `m + 1 + j` (`0 ≤ j < m`): alternating `inline2` `.and` / `.or` over disjoint
  children `(2 * j, 2 * j + 1)` (`2 * j + 1 < m + 1 + j`, strictly causal!).
- Unique asserted root: `2 * m`. -/
private def mkScaleTreeProbBytes (m : Nat) : ByteArray := Id.run do
  let nNodes := 2 * m + 1
  let totalBytes := 64 + 16 + 16 + 16 * nNodes + 8
  let mut ba := ByteArray.emptyWithCapacity totalBytes
  let hdrWords : Array UInt32 :=
    #[ probMagic, formatVersion, 1, 1, UInt32.ofNat nNodes, 0, 0, 1,
       0, 0, UInt32.ofNat totalBytes, 0, 0, 0, 0, 0 ]
  for w in hdrWords do
    ba := pushU32LE ba w
  ba := pushRec ba 0 0 0 0
  ba := pushRec ba 0 0 0 0
  let w2SymRef : UInt32 :=
    NodeOp.symRef.toUInt16.toUInt32 ||| (ArityCode.symRef.toUInt16.toUInt32 <<< 16)
  let w2True : UInt32 :=
    NodeOp.boolTrue.toUInt16.toUInt32 ||| (ArityCode.inline0.toUInt16.toUInt32 <<< 16)
  for i in [0 : m + 1] do
    if i % 2 == 0 then
      ba := pushRec ba 0 0 w2SymRef 0
    else
      ba := pushRec ba 0 0 w2True 0
  let w2And : UInt32 :=
    NodeOp.and.toUInt16.toUInt32 ||| (ArityCode.inline2.toUInt16.toUInt32 <<< 16)
  let w2Or : UInt32 :=
    NodeOp.or.toUInt16.toUInt32 ||| (ArityCode.inline2.toUInt16.toUInt32 <<< 16)
  for j in [0 : m] do
    let c0 := UInt32.ofNat (2 * j)
    let c1 := UInt32.ofNat (2 * j + 1)
    let w2 := if j % 2 == 0 then w2And else w2Or
    ba := pushRec ba c0 c1 w2 0
  ba := pushU32LE ba (UInt32.ofNat (2 * m))
  ba := pushU32LE ba 0
  return ba

/-- Construct the exact expected Lean `Prop` `Expr` tree of `mkScaleTreeProbBytes m` in `O(m)`. -/
private def mkExpectedScaleTreeExpr (m : Nat) (pExpr : Expr) : Expr := Id.run do
  let nNodes := 2 * m + 1
  let trueExpr := mkConst ``True
  let andConst := mkConst ``And
  let orConst  := mkConst ``Or
  let mut exprs := Array.emptyWithCapacity nNodes
  for i in [0 : m + 1] do
    exprs := exprs.push (if i % 2 == 0 then pExpr else trueExpr)
  for j in [0 : m] do
    let e0 := exprs[2 * j]!
    let e1 := exprs[2 * j + 1]!
    let op := if j % 2 == 0 then andConst else orConst
    exprs := exprs.push (mkApp2 op e0 e1)
  return exprs[2 * m]!

private def assertKernelDefEq (env : Environment) (label : String) (lhs rhs : Expr) :
    CommandElabM Nat := do
  let t0 ← IO.monoNanosNow
  let res := Kernel.isDefEq env {} lhs rhs
  let t1 ← IO.monoNanosNow
  match res with
  | .ok true => return (t1 - t0)
  | .ok false =>
    let lhsWhnf ← liftTermElabM (Meta.whnf lhs)
    throwError "Gate G0.4 Kernel.isDefEq false on {label}:\nlhs={lhsWhnf}\nrhs={rhs}"
  | .error ex =>
    throwError "Gate G0.4 Kernel.isDefEq exception on {label}: {ex.toMessageData {}}"

run_cmd do
  let env ← getEnv
  -- 1. Verify Stage-1 & architecture import-closure isolation of `AssertsK`.
  let modNames := env.header.moduleNames.toList.map Name.toString
  let forbidden := LeanQbe.T.Examples.Cpc.Audit.findForbiddenClosureMods modNames
  unless forbidden.isEmpty do
    throwError "AssertsKScaleTest import closure contains forbidden modules: {forbidden}"

  -- 2. Gate G0.4: benchmark C++ kernel reduction of `SizedBytes.valid`, `romSliceK`, `fitsK`,
  --    `lemmasK`, and full `assertsK` across 1k, 10k, and 100k DAG nodes!
  let privateEnv := env.setExporting false
  let pAtom := mkConst ``True
  let mExpr := mkApp (mkConst ``scaleBenchKModel) pAtom
  let trueBoolExpr := mkConst ``Bool.true
  let truePropExpr := mkConst ``True
  let emptyRomNExpr := mkNatLit emptyRom.n

  let mut summaryLines : Array String := #[]
  let mut perNodeNs : Array Nat := #[]
  for m in [500, 5000, 50000] do
    let nNodes := 2 * m + 1
    let ba := mkScaleTreeProbBytes m
    if m == 500 then
      match splitIn0 ba.toList with
      | some (p, []) =>
        unless p.checkWf do
          throwError "mkScaleTreeProbBytes({m}) failed Prob.checkWf"
      | _ => throwError "mkScaleTreeProbBytes({m}) failed splitIn0"
    let sb := SizedBytes.ofByteArray ba
    let probLit := mkNatLit sb.n
    let lenLit := mkNatLit sb.len
    let sbExpr := mkApp2 (mkConst ``SizedBytes.mk) lenLit probLit
    let expectedProp := mkExpectedScaleTreeExpr m pAtom

    let validLhs := mkApp (mkConst ``SizedBytes.valid) sbExpr
    let romLhs   := mkApp (mkConst ``LeanQbe.T.Examples.Cpc.Wire.romSliceK) probLit
    let fitsLhs  := mkApp2 (mkConst ``LeanQbe.T.Examples.Cpc.Wire.fitsK) mExpr probLit
    let lemLhs   := mkApp2 (mkConst ``LeanQbe.T.Examples.Cpc.Wire.lemmasK) mExpr probLit
    let assLhs   := mkApp2 (mkConst ``LeanQbe.T.Examples.Cpc.Wire.assertsK) mExpr probLit

    let nsValid ← assertKernelDefEq privateEnv s!"valid({nNodes})" validLhs trueBoolExpr
    let nsRom   ← assertKernelDefEq privateEnv s!"romSliceK({nNodes})" romLhs emptyRomNExpr
    let nsFits  ← assertKernelDefEq privateEnv s!"fitsK({nNodes})" fitsLhs trueBoolExpr
    let nsLem   ← assertKernelDefEq privateEnv s!"lemmasK({nNodes})" lemLhs truePropExpr
    let nsAss   ← assertKernelDefEq privateEnv s!"assertsK({nNodes})" assLhs expectedProp

    let msAss := nsAss / 1000000
    let nsPerNode := nsAss / nNodes
    let msMeta := (nsValid + nsRom + nsFits + nsLem) / 1000000
    let ln :=
      s!"nNodes={nNodes} ({ba.size}B): assertsK={msAss}ms ({nsPerNode}ns/node), guards={msMeta}ms"
    IO.println s!"  [G0.4] {ln}"
    (← IO.getStdout).flush
    summaryLines := summaryLines.push ln
    perNodeNs := perNodeNs.push nsPerNode

  if h : perNodeNs.size = 3 then
    let r1k   := perNodeNs[0]
    let r100k := perNodeNs[2]
    unless r100k ≤ 4 * (r1k + 1) do
      throwError "Gate G0.4 non-linear scaling detected: 1k={r1k}ns/node vs 100k={r100k}ns/node"

  IO.println
    s!"Gate G0.4 C++ kernel benchmark PASSED:\n  {String.intercalate "\n  " summaryLines.toList}"

end

end LeanQbeTest.T.Cpc.AssertsKScaleTest
