/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.Rules.SubCheckers
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.RulesCnfBridges
public import LeanQbe.T.Examples.Bitblast.Proofs.Lib.Bvp1
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Init.GrindInstances.Ring.Int
import Init.Grind.Ordered.Int
import Init.Omega

/-!
# Evaluator-Agnostic Sub-Checker Bridges, Part 1 (`SubBridges1`)

Defines the unified `SubEvalBundle` packaging `PureDagEvalCtx` + arithmetic/AC homomorphisms +
`DagClauseJustifies` + curried `symApp` step agreement for BOTH `.qfBasic` (`evalDagNode`) and
`.fullDtQuant` (`evalNodeExt?`), and proves `<= std3` semantic soundness over `SubEvalBundle` for:
- `RawSubCcStepOk` (`0x0082`, `CC01`)
- `RawSubLfkStepOk` (`0x0084`, `LFK1` `flags = 0` & `ORD1` `flags = 1`)
- `RawSubLiaBbStepOk` (`0x0087`, `flags = 0` LIA Branch-and-Bound)
- `RawSubLiaCutsatStepOk` (`0x0087`, `flags = 1` `LIA1` `Cutsat`)
- `RawSubArtStepOk` (`0x0088`, `flags = 0`, 32-bit `BVP1` + binary `LRAT`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.CheckCore.Proofs

open Std.Tactic.BVDecide
open Lean.Grind
open LeanQbe.T.Native
open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.SmtLib2.Ops
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Cpc.Dag
open LeanQbe.T.Examples.Cpc.Rules
open LeanQbe.T.Examples.GrindCheckers
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Ref.BVProg
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Proofs.Lib
open LeanQbe.T.Examples.Cpc.CheckCore.Spec
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.Rules
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.SubDispatch

/-! ## 1. `RArray` Builder, `ccEvalSymApply`, & Unified `SubEvalBundle` -/

/-- Build a `Lean.RArray α` from `f : Nat → α` covering indices `lo .. lo + n`. -/
@[expose] public def rarrayOfFnAux {α : Type} (f : Nat → α) (lo : Nat) : Nat → Lean.RArray α
  | 0 => .leaf (f lo)
  | n + 1 => .branch (lo + 1) (.leaf (f lo)) (rarrayOfFnAux f (lo + 1) n)

/-- Build a `Lean.RArray α` from `f : Nat → α` covering indices `0 .. n`. -/
@[expose] public def rarrayOfFn {α : Type} (f : Nat → α) (n : Nat) : Lean.RArray α :=
  rarrayOfFnAux f 0 n

/-- Universal single-carrier sort family for `CC01`. -/
public abbrev CcUnivSorts (tm : TheoryModel) : Nat → Type :=
  fun _ => Option (DynVal tm.R tm.U tm.D)

/-- Apply symbol `csym` in `M : Model sig` to optional `DynVal` arguments (`none` on mismatch). -/
private noncomputable def ccEvalSymApply {sig : Sig} (M : Model sig) (csym : Nat)
    (odvs : List (Option (DynVal M.R M.U M.D))) : Option (DynVal M.R M.U M.D) := do
  if hSym : csym < sig.funs.length then
    let dvs ← odvs.mapM id
    let fIdx : Fin sig.funs.length := ⟨csym, hSym⟩
    let argsVal ← castDynArgs? (sig.funs.get fIdx).args dvs
    some ⟨(sig.funs.get fIdx).ret, M.symApply fIdx argsVal⟩
  else none

/-- Evaluator-agnostic semantic bundle unifying `.qfBasic` and `.fullDtQuant` sub-checker proofs. -/
public structure SubEvalBundle (d : DagView) (tm : TheoryModel)
    (ev : Nat → DynVal tm.R tm.U tm.D) (holds : Nat → Prop) : Prop where
  ctx : PureDagEvalCtx d tm ev holds
  intHom : IsIntHom d (fun i => (castDynVal? .int (ev i)).getD 0)
  realHom :
    letI : RealField tm.R := tm.realField
    IsRealHom d (fun i => (castDynVal? .int (ev i)).getD 0)
      (fun i => (castDynVal? .real (ev i)).getD 0)
  bvHom : ∀ w, IsBvHom d w (fun i => (castDynVal? (.bv w) (ev i)).getD 0#w)
  acBoolAnd : IsAcBinHom d NodeOp.and.toUInt16 Bool.and
    (fun i => @decide (holds i) (Classical.propDecidable _))
  acBoolOr : IsAcBinHom d NodeOp.or.toUInt16 Bool.or
    (fun i => @decide (holds i) (Classical.propDecidable _))
  acBoolXor : IsAcBinHom d NodeOp.xor.toUInt16 bne
    (fun i => @decide (holds i) (Classical.propDecidable _))
  acIntAdd : IsAcBinHom d NodeOp.intAdd.toUInt16 (· + ·)
    (fun i => (castDynVal? .int (ev i)).getD 0)
  acIntMul : IsAcBinHom d NodeOp.intMul.toUInt16 (· * ·)
    (fun i => (castDynVal? .int (ev i)).getD 0)
  acRealAdd :
    letI : RealField tm.R := tm.realField
    IsAcBinHom d NodeOp.realAdd.toUInt16 (· + ·) (fun i => (castDynVal? .real (ev i)).getD 0)
  acRealMul :
    letI : RealField tm.R := tm.realField
    IsAcBinHom d NodeOp.realMul.toUInt16 (· * ·) (fun i => (castDynVal? .real (ev i)).getD 0)
  acBv : ∀ w,
    let bv := fun i => (castDynVal? (.bv w) (ev i)).getD 0#w
    IsAcBinHom d NodeOp.bvand.toUInt16 (· &&& ·) bv ∧
    IsAcBinHom d NodeOp.bvor.toUInt16 (· ||| ·) bv ∧
    IsAcBinHom d NodeOp.bvxor.toUInt16 (· ^^^ ·) bv ∧
    IsAcBinHom d NodeOp.bvadd.toUInt16 (· + ·) bv ∧
    IsAcBinHom d NodeOp.bvmul.toUInt16 (· * ·) bv
  clauseJust : ∀ {premTerms : List TermId} {concl : TermId} {matchPrem matchConcl : Nat → Prop},
    DagClauseJustifies d premTerms concl matchPrem matchConcl →
    (∀ t ∈ premTerms, holds t.toNat) → ¬ holds concl.toNat →
    (∃ ft < d.nNodes, matchPrem ft ∧ holds ft) ∨
    (∃ ct < d.nNodes, matchConcl ct ∧ ¬ holds ct)
  symApp : ∃ (fn1 : Nat → Option (DynVal tm.R tm.U tm.D) → Option (DynVal tm.R tm.U tm.D))
      (fn2 : Nat → Option (DynVal tm.R tm.U tm.D) → Option (DynVal tm.R tm.U tm.D) →
        Option (DynVal tm.R tm.U tm.D)),
    (∀ {tid csym : Nat} {nr : NodeRec} {a0 : UInt32},
      tid < d.nNodes → csym < d.nSyms → csym < 2 ^ 32 →
      d.nodeRec? tid = some nr → nr.ar = .symApp → nr.op = NodeOp.symApp.toUInt16 →
      nr.a1 = 2 → (d.poolForNode tid)[nr.a0.toNat]? = some (UInt32.ofNat csym) →
      (d.poolForNode tid)[nr.a0.toNat + 1]? = some a0 →
      some (ev tid) = fn1 csym (some (ev a0.toNat))) ∧
    (∀ {tid csym : Nat} {nr : NodeRec} {a0 a1 : UInt32},
      tid < d.nNodes → csym < d.nSyms → csym < 2 ^ 32 →
      d.nodeRec? tid = some nr → nr.ar = .symApp → nr.op = NodeOp.symApp.toUInt16 →
      nr.a1 = 3 → (d.poolForNode tid)[nr.a0.toNat]? = some (UInt32.ofNat csym) →
      (d.poolForNode tid)[nr.a0.toNat + 1]? = some a0 →
      (d.poolForNode tid)[nr.a0.toNat + 2]? = some a1 →
      some (ev tid) = fn2 csym (some (ev a0.toNat)) (some (ev a1.toNat)))
  boolConst : ∀ i < d.nNodes, ∀ nr,
    d.nodeRec? i = some nr → nr.ar = .inline0 →
    (nr.op = NodeOp.boolTrue.toUInt16 → holds i) ∧
    (nr.op = NodeOp.boolFalse.toUInt16 → ¬ holds i)
  nodeValidNat : ∀ i < d.nNodes, ∀ nr, d.nodeRec? i = some nr →
    ¬ (nr.ar = .inline2 ∧ nr.op = NodeOp.dtTester.toUInt16) →
    ¬ (nr.ar = .pooled ∧ nr.op = NodeOp.dtUpdater.toUInt16) → nr.ar ≠ .symRef → nr.ar ≠ .symApp →
    ∃ info locSorts locSyms pref, pref.size = i ∧
      (∀ c (hc : c < pref.size), pref[c].sort = d.nodeSortExt c ∧ pref[c].natLit? = d.natLitAt? c) ∧
      (∀ h : nr.sortId.toNat < locSorts.size, locSorts[nr.sortId.toNat] = d.nodeSortExt i) ∧
      validateNodeRec? (d.poolForNode i) (d.litsForNode i) locSorts locSyms pref nr = some info
  idxBv :
    let bval := fun (w : Nat) (i : Nat) => (castDynVal? (.bv w) (ev i)).getD 0#w
    let ival := fun (i : Nat) => (castDynVal? .int (ev i)).getD 0
    (∀ i < d.nNodes, ∀ nr,
      d.nodeRec? i = some nr → nr.ar = .inline2 →
      (nr.op = NodeOp.intToBv.toUInt16 → nr.a0.toNat < i → nr.a1.toNat < i →
        d.nodeSortExt nr.a1.toNat = .int →
        ∀ k, d.natLitAt? nr.a0.toNat = some k →
          d.nodeSortExt i = .bv k → bval k i = BitVec.ofInt k (ival nr.a1.toNat)) ∧
      (∀ xw k, nr.a0.toNat < i → nr.a1.toNat < i →
        d.nodeSortExt nr.a1.toNat = .bv xw → d.natLitAt? nr.a0.toNat = some k →
        (nr.op = NodeOp.bvZeroExtend.toUInt16 → d.nodeSortExt i = .bv (xw + k) →
          bval (xw + k) i = BitVec.zeroExtend (xw + k) (bval xw nr.a1.toNat)) ∧
        (nr.op = NodeOp.bvSignExtend.toUInt16 → d.nodeSortExt i = .bv (xw + k) →
          bval (xw + k) i = BitVec.signExtend (xw + k) (bval xw nr.a1.toNat)) ∧
        (nr.op = NodeOp.bvRepeat.toUInt16 → d.nodeSortExt i = .bv (xw * k) →
          bval (xw * k) i = BitVec.replicate k (bval xw nr.a1.toNat)) ∧
        (nr.op = NodeOp.bvRotateLeft.toUInt16 → d.nodeSortExt i = .bv xw →
          bval xw i = (bval xw nr.a1.toNat).rotateLeft k) ∧
        (nr.op = NodeOp.bvRotateRight.toUInt16 → d.nodeSortExt i = .bv xw →
          bval xw i = (bval xw nr.a1.toNat).rotateRight k))) ∧
    (∀ i < d.nNodes, ∀ nr cHi cLo cX xw hi lo,
      d.nodeRec? i = some nr → nr.ar = .pooled → nr.op = NodeOp.bvextract.toUInt16 →
      nr.a1 = 3 →
      (d.poolForNode i)[nr.a0.toNat]? = some cHi →
      (d.poolForNode i)[nr.a0.toNat + 1]? = some cLo →
      (d.poolForNode i)[nr.a0.toNat + 2]? = some cX →
      cHi.toNat < i → cLo.toNat < i → cX.toNat < i →
      d.nodeSortExt cX.toNat = .bv xw →
      d.natLitAt? cHi.toNat = some hi → d.natLitAt? cLo.toNat = some lo →
      d.nodeSortExt i = .bv (hi - lo + 1) →
      bval (hi - lo + 1) i = BitVec.extractLsb' lo (hi - lo + 1) (bval xw cX.toNat))

/-! ## 2. `rarrayOfFn_get` & `.qfBasic` / `.fullDtQuant` Bundle Constructors -/

private theorem rarrayOfFnAux_get {α : Type} (f : Nat → α) :
    ∀ (n lo i : Nat), lo ≤ i → i ≤ lo + n → (rarrayOfFnAux f lo n).get i = f i
  | 0, lo, i, hlo, hhi => by
    have : i = lo := by omega
    subst this; rfl
  | n + 1, lo, i, hlo, hhi => by
    unfold rarrayOfFnAux Lean.RArray.get
    by_cases heq : i = lo
    · subst heq
      have hb : (i + 1).ble i = false := by
        cases h : (i + 1).ble i
        · rfl
        · have := Nat.le_of_ble_eq_true h; omega
      simp [hb]
    · have hb : (lo + 1).ble i = true := Nat.ble_eq_true_of_le (by omega)
      simp only [hb]
      exact rarrayOfFnAux_get f n (lo + 1) i (by omega) (by omega)

public theorem rarrayOfFn_get {α : Type} (f : Nat → α) {n i : Nat} (hi : i ≤ n) :
    (rarrayOfFn f n).get i = f i :=
  rarrayOfFnAux_get f n 0 i (Nat.zero_le _) (by omega)

private theorem arr_getElem?_some_inv {α : Type} {a : Array α} {i : Nat} {v : α}
    (h : a[i]? = some v) : ∃ hi : i < a.size, a[i]'hi = v := by
  by_cases hi : i < a.size
  · exact ⟨hi, Option.some.inj ((Array.getElem?_eq_getElem hi).symm.trans h)⟩
  · rw [Array.getElem?_eq_none (Nat.le_of_not_lt hi)] at h; cases h

private theorem extractBoundedPoolChildren?_one_inv {pool : Array UInt32} {bound off : Nat}
    {a0 : UInt32} {bArgs : List { c : Nat // c < bound }}
    (hp1 : pool[off]? = some a0)
    (hb : extractBoundedPoolChildren? pool bound off 1 = some bArgs) :
    ∃ ha0 : a0.toNat < bound, bArgs = [⟨a0.toNat, ha0⟩] := by
  rcases arr_getElem?_some_inv hp1 with ⟨hOff, hEq⟩
  unfold extractBoundedPoolChildren? at hb
  simp only [hOff, ↓reduceDIte, hEq] at hb
  by_cases ha0 : a0.toNat < bound; rotate_left; · simp [ha0] at hb
  simp only [ha0, ↓reduceDIte] at hb
  dsimp only [extractBoundedPoolChildren?] at hb
  cases hb
  exact ⟨ha0, rfl⟩

private theorem extractBoundedPoolChildren?_two_inv {pool : Array UInt32} {bound off : Nat}
    {a0 a1 : UInt32} {bArgs : List { c : Nat // c < bound }}
    (hp1 : pool[off]? = some a0) (hp2 : pool[off + 1]? = some a1)
    (hb : extractBoundedPoolChildren? pool bound off 2 = some bArgs) :
    ∃ (ha0 : a0.toNat < bound) (ha1 : a1.toNat < bound),
      bArgs = [⟨a0.toNat, ha0⟩, ⟨a1.toNat, ha1⟩] := by
  rcases arr_getElem?_some_inv hp1 with ⟨hOff, hEq⟩
  unfold extractBoundedPoolChildren? at hb
  simp only [hOff, ↓reduceDIte, hEq] at hb
  by_cases ha0 : a0.toNat < bound; rotate_left; · simp [ha0] at hb
  simp only [ha0, ↓reduceDIte] at hb
  cases hrec : extractBoundedPoolChildren? pool bound (off + 1) 1 with
  | none => rw [hrec] at hb; simp at hb
  | some rest =>
    rw [hrec] at hb; simp only [Option.some.injEq] at hb
    rcases extractBoundedPoolChildren?_one_inv hp2 hrec with ⟨ha1, hrestEq⟩
    exact ⟨ha0, ha1, by rw [← hb, hrestEq]⟩

private theorem extractBoundedPoolChildren?_three_of_some {pool : Array UInt32}
    {bound off : Nat} {c0 c1 c2 : UInt32}
    (hp0 : pool[off]? = some c0) (hp1 : pool[off + 1]? = some c1)
    (hp2 : pool[off + 2]? = some c2)
    (hc0 : c0.toNat < bound) (hc1 : c1.toNat < bound) (hc2 : c2.toNat < bound) :
    extractBoundedPoolChildren? pool bound off 3 =
      some [⟨c0.toNat, hc0⟩, ⟨c1.toNat, hc1⟩, ⟨c2.toNat, hc2⟩] := by
  rcases arr_getElem?_some_inv hp0 with ⟨hOff0, hEq0⟩
  rcases arr_getElem?_some_inv hp1 with ⟨hOff1, hEq1⟩
  rcases arr_getElem?_some_inv hp2 with ⟨hOff2, hEq2⟩
  unfold extractBoundedPoolChildren?
  simp only [hOff0, ↓reduceDIte, hEq0, hc0]
  unfold extractBoundedPoolChildren?
  simp only [hOff1, ↓reduceDIte, hEq1, hc1]
  unfold extractBoundedPoolChildren?
  simp only [hOff2, ↓reduceDIte, hEq2, hc2]
  rfl

public theorem subEvalBundle_qfBasic {p : Prob} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo}
    (hdag : DagTablesWf p c allSorts allSyms allNodes)
    (M : Model (⟨p, c⟩ : DagView).sig) :
    let d : DagView := ⟨p, c⟩
    SubEvalBundle d (toTheoryModel M)
      (fun i => d.evalDagNode M i VarEnv.empty)
      (fun i => d.holdsNode M i VarEnv.empty) := by
  let d : DagView := ⟨p, c⟩
  let d' : DagView := ⟨p, stripCertSteps c⟩
  have hwf' : d'.Wf := dagView_wf_of_dagTablesWf hdag
  have hac := isAcBinHom_evalDagTermVal hdag M VarEnv.empty
  refine
    { ctx := pureDagEvalCtx_qfBasic hdag M VarEnv.empty
      intHom := isIntHom_evalDagTermVal hdag M VarEnv.empty
      realHom := isRealHom_evalDagTermVal hdag M VarEnv.empty
      bvHom := fun w => isBvHom_evalDagTermVal hdag M w VarEnv.empty
      acBoolAnd := hac.1
      acBoolOr := hac.2.1
      acBoolXor := hac.2.2.1
      acIntAdd := hac.2.2.2.1
      acIntMul := hac.2.2.2.2.1
      acRealAdd := hac.2.2.2.2.2.1
      acRealMul := hac.2.2.2.2.2.2.1
      acBv := hac.2.2.2.2.2.2.2
      clauseJust := fun hJ hP hNC => by
        rcases dagClauseJustifies_holdsTerm hdag M hJ hP hNC with h1 | ⟨ct, hLt, hmC, _, hNH⟩
        · exact Or.inl h1
        · exact Or.inr ⟨ct, hLt, hmC, hNH⟩
      symApp := ⟨fun csym v0 => ccEvalSymApply M csym [v0],
        fun csym v0 v1 => ccEvalSymApply M csym [v0, v1], ?_, ?_⟩
      boolConst := fun i hi nr hnr har => ?_
      nodeValidNat := fun i hi nr hnr _ _ _ _ => ?_
      idxBv := ⟨fun i hi nr hnr har => ?_, fun i hi nr cHi cLo cX xw hiN loN hnr har hop ha3
        hp0 hp1 hp2 hc0 hc1 hc2 hsX hhi hlo hsI => ?_⟩ }
  · intro tid csym nr a0 htid hcsym hcsym32 hnr har hop ha1 hp0 hp1
    dsimp only [d]
    have hnr' : d'.nodeRec? tid = some nr := hnr
    have hop' : d'.nodeOp? tid = some .symApp := by
      unfold DagView.nodeOp?; simp [hnr', hop, NodeOp.ofUInt16?_toUInt16]
    rcases d'.dagWf_evalDagStep?_some_nonBinder hwf' M htid hop' rfl VarEnv.empty with ⟨v, hst, hv⟩
    have hstrip := evalDagNode_stripCertSteps p c M
    dsimp only [dagEvalNode] at hstrip
    have hevEq : some (({ prob := p, cert := c } : DagView).evalDagNode M tid VarEnv.empty) =
        evalDagStep? d' M tid (fun y _ env' => d'.evalDagNode M y env') VarEnv.empty := by
      rw [← hstrip tid VarEnv.empty, hv, hst]
    dsimp only [toTheoryModel] at hevEq ⊢
    rw [hevEq]; unfold evalDagStep? at hst ⊢
    rcases arr_getElem?_some_inv hp0 with ⟨hOff0, hEq0⟩
    have hcsymNat : (UInt32.ofNat csym).toNat = csym := Nat.mod_eq_of_lt hcsym32
    have ha1N : nr.a1.toNat = 2 := by rw [ha1]; rfl
    simp only [hnr', hop, NodeOp.ofUInt16?_toUInt16, har, Bind.bind, Option.bind] at hst ⊢
    by_cases hbad : ((NodeOp.symApp != .symApp || decide (nr.a1.toNat < 2)) ||
        decide (nr.a0.toNat + nr.a1.toNat > (d'.poolForNode tid).size)) = true
    · simp [hbad] at hst
    simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hst ⊢
    have hOff0' : nr.a0.toNat < (d'.poolForNode tid).size := hOff0
    have hEq0' : ((d'.poolForNode tid)[nr.a0.toNat]'hOff0').toNat = csym := by
      change ((d.poolForNode tid)[nr.a0.toNat]'hOff0).toNat = csym; rw [hEq0, hcsymNat]
    have hSym' : ((d'.poolForNode tid)[nr.a0.toNat]'hOff0').toNat < d'.nSyms := by
      rw [hEq0']; exact hcsym
    simp only [hOff0', hSym', ↓reduceDIte, ha1N] at hst ⊢
    rw [show (2 - 1 : Nat) = 1 from rfl] at hst ⊢
    cases hb : extractBoundedPoolChildren? (d'.poolForNode tid) tid (nr.a0.toNat + 1) 1 with
    | none => rw [hb] at hst; simp at hst
    | some bArgs =>
      rcases extractBoundedPoolChildren?_one_inv hp1 hb with ⟨ha0Lt, hbEq⟩
      subst hbEq
      have hFinL : csym < d'.sig.funs.length := by rw [d'.sig_funs_length]; exact hcsym
      have hFinEq : (⟨((d'.poolForNode tid)[nr.a0.toNat]'hOff0').toNat,
          by rw [d'.sig_funs_length]; exact hSym'⟩ : Fin d'.sig.funs.length) = ⟨csym, hFinL⟩ :=
        Fin.ext hEq0'
      unfold ccEvalSymApply
      dsimp only [List.map, List.mapM, List.mapM.loop, pure, id, List.reverse, List.reverseAux,
        Bind.bind, Option.bind]
      rw [show d'.evalDagNode M a0.toNat VarEnv.empty =
          ({ prob := p, cert := c } : DagView).evalDagNode M a0.toNat VarEnv.empty from
        hstrip a0.toNat VarEnv.empty, hFinEq]
      have hFinL0 : csym < ({ prob := p, cert := c } : DagView).sig.funs.length := hFinL
      rw [dite_eq_left hFinL0]; rfl
  · intro tid csym nr a0 a1 htid hcsym hcsym32 hnr har hop ha1 hp0 hp1 hp2
    dsimp only [d]
    have hnr' : d'.nodeRec? tid = some nr := hnr
    have hop' : d'.nodeOp? tid = some .symApp := by
      unfold DagView.nodeOp?; simp [hnr', hop, NodeOp.ofUInt16?_toUInt16]
    rcases d'.dagWf_evalDagStep?_some_nonBinder hwf' M htid hop' rfl VarEnv.empty with ⟨v, hst, hv⟩
    have hstrip := evalDagNode_stripCertSteps p c M
    dsimp only [dagEvalNode] at hstrip
    have hevEq : some (({ prob := p, cert := c } : DagView).evalDagNode M tid VarEnv.empty) =
        evalDagStep? d' M tid (fun y _ env' => d'.evalDagNode M y env') VarEnv.empty := by
      rw [← hstrip tid VarEnv.empty, hv, hst]
    dsimp only [toTheoryModel] at hevEq ⊢
    rw [hevEq]; unfold evalDagStep? at hst ⊢
    rcases arr_getElem?_some_inv hp0 with ⟨hOff0, hEq0⟩
    have hcsymNat : (UInt32.ofNat csym).toNat = csym := Nat.mod_eq_of_lt hcsym32
    have ha1N : nr.a1.toNat = 3 := by rw [ha1]; rfl
    simp only [hnr', hop, NodeOp.ofUInt16?_toUInt16, har, Bind.bind, Option.bind] at hst ⊢
    by_cases hbad : ((NodeOp.symApp != .symApp || decide (nr.a1.toNat < 2)) ||
        decide (nr.a0.toNat + nr.a1.toNat > (d'.poolForNode tid).size)) = true
    · simp [hbad] at hst
    simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hst ⊢
    have hOff0' : nr.a0.toNat < (d'.poolForNode tid).size := hOff0
    have hEq0' : ((d'.poolForNode tid)[nr.a0.toNat]'hOff0').toNat = csym := by
      change ((d.poolForNode tid)[nr.a0.toNat]'hOff0).toNat = csym; rw [hEq0, hcsymNat]
    have hSym' : ((d'.poolForNode tid)[nr.a0.toNat]'hOff0').toNat < d'.nSyms := by
      rw [hEq0']; exact hcsym
    simp only [hOff0', hSym', ↓reduceDIte, ha1N] at hst ⊢
    rw [show (3 - 1 : Nat) = 2 from rfl] at hst ⊢
    cases hb : extractBoundedPoolChildren? (d'.poolForNode tid) tid (nr.a0.toNat + 1) 2 with
    | none => rw [hb] at hst; simp at hst
    | some bArgs =>
      rcases extractBoundedPoolChildren?_two_inv hp1 hp2 hb with ⟨ha0Lt, ha1Lt, hbEq⟩
      subst hbEq
      have hFinL : csym < d'.sig.funs.length := by rw [d'.sig_funs_length]; exact hcsym
      have hFinEq : (⟨((d'.poolForNode tid)[nr.a0.toNat]'hOff0').toNat,
          by rw [d'.sig_funs_length]; exact hSym'⟩ : Fin d'.sig.funs.length) = ⟨csym, hFinL⟩ :=
        Fin.ext hEq0'
      unfold ccEvalSymApply
      dsimp only [List.map, List.mapM, List.mapM.loop, pure, id, List.reverse, List.reverseAux,
        Bind.bind, Option.bind]
      rw [show d'.evalDagNode M a0.toNat VarEnv.empty =
          ({ prob := p, cert := c } : DagView).evalDagNode M a0.toNat VarEnv.empty from
        hstrip a0.toNat VarEnv.empty,
        show d'.evalDagNode M a1.toNat VarEnv.empty =
          ({ prob := p, cert := c } : DagView).evalDagNode M a1.toNat VarEnv.empty from
        hstrip a1.toNat VarEnv.empty, hFinEq]
      have hFinL0 : csym < ({ prob := p, cert := c } : DagView).sig.funs.length := hFinL
      rw [dite_eq_left hFinL0]; rfl
  · have step0 : ∀ (op : NodeOp), NodeOp.ofUInt16? nr.op = some op →
        d.evalDagNode M i VarEnv.empty =
          (evalDagPureOp? d M op (d.nodeSort i) [] []).getD
            ⟨d.nodeSort i, M.defaultVal (d.nodeSort i)⟩ := by
      intro op hopV
      rw [d.evalDagNode_eq M i VarEnv.empty]; unfold evalDagStep evalDagStep?; dsimp only [d]
      simp only [hnr, hopV, har, bind, Bind.bind, Option.bind]
    constructor
    · intro hop
      have h0 := step0 .boolTrue (by rw [hop]; exact NodeOp.ofUInt16?_toUInt16 .boolTrue)
      unfold DagView.holdsNode; rw [h0]; trivial
    · intro hop
      have h0 := step0 .boolFalse (by rw [hop]; exact NodeOp.ofUInt16?_toUInt16 .boolFalse)
      unfold DagView.holdsNode; rw [h0]; exact id
  · rcases validateTables?_of_dagTablesWf hdag with ⟨hvt, hnsEq⟩
    rcases d.allNodes_node_local_spec hvt hi with
      ⟨r', info, locSorts, locSyms, pref, hr', _, _, _, hpsz, hppfx, _, hls, hvn⟩
    cases Option.some.inj (hr'.symm.trans hnr)
    refine ⟨info, locSorts, locSyms, pref, hpsz, fun c0 hc0 => ?_,
      fun h => (hls h).trans (hnsEq i).symm, hvn⟩
    rcases d.allNodes_node_spec hvt (Nat.lt_trans (hpsz ▸ hc0) hi) with
      ⟨_, _, _, hgetC, hsC, hnC, _⟩
    have hEqC := Option.some.inj ((hppfx.2 c0 hc0).symm.trans hgetC)
    exact ⟨by rw [hEqC, hsC, hnsEq], by rw [hEqC, hnC]⟩
  · have hctx0 := pureDagEvalCtx_qfBasic hdag M VarEnv.empty
    have step2 : ∀ (op : NodeOp), NodeOp.ofUInt16? nr.op = some op →
        nr.a0.toNat < i → nr.a1.toNat < i →
        d.evalDagNode M i VarEnv.empty =
          (evalDagPureOp? d M op (d.nodeSort i) [nr.a0.toNat, nr.a1.toNat]
            [d.evalDagNode M nr.a0.toNat VarEnv.empty,
             d.evalDagNode M nr.a1.toNat VarEnv.empty]).getD
            ⟨d.nodeSort i, M.defaultVal (d.nodeSort i)⟩ := by
      intro op hopV hc0 hc1
      rw [d.evalDagNode_eq M i VarEnv.empty]; unfold evalDagStep evalDagStep?; dsimp only [d]
      simp only [hnr, hopV, har, hc0, hc1, ↓reduceDIte, bind, Bind.bind, Option.bind]
    constructor
    · intro hop hc0 hc1 hs1 k hk _
      let iv1 := (castDynVal? .int (d.evalDagNode M nr.a1.toNat VarEnv.empty)).getD 0
      have hev1 : d.evalDagNode M nr.a1.toNat VarEnv.empty = ⟨.int, iv1⟩ :=
        pureDag_ev_typed hctx0 (Nat.lt_trans hc1 hi) hs1 (0 : Int)
      have h0 := step2 .intToBv (by rw [hop]; exact NodeOp.ofUInt16?_toUInt16 .intToBv) hc0 hc1
      have hpure : ∀ dv0 dv1 : DynVal M.R M.U M.D, dv1 = ⟨.int, iv1⟩ →
          (evalDagPureOp? d M .intToBv (d.nodeSort i) [nr.a0.toNat, nr.a1.toNat] [dv0, dv1]).getD
            ⟨d.nodeSort i, M.defaultVal (d.nodeSort i)⟩ = ⟨.bv k, BitVec.ofInt k iv1⟩ := by
        rintro dv0 _ rfl
        dsimp only [d, evalDagPureOp?, evalPureOpWith?, Bind.bind, Option.bind]; rw [hk]; rfl
      have hcv := congrArg (fun dv => (castDynVal? (.bv k) dv).getD 0#k) (h0.trans (hpure _ _ hev1))
      dsimp only at hcv ⊢; rw [castDynVal?_self] at hcv; exact hcv
    · intro xw k hc0 hc1 hs1 hk
      let bv1 := (castDynVal? (.bv xw) (d.evalDagNode M nr.a1.toNat VarEnv.empty)).getD 0#xw
      have hev1 : d.evalDagNode M nr.a1.toNat VarEnv.empty = ⟨.bv xw, bv1⟩ :=
        pureDag_ev_typed hctx0 (Nat.lt_trans hc1 hi) hs1 0#xw
      have finish {op : NodeOp} {wOut : Nat} {vOut : BitVec wOut}
          (hop : nr.op = op.toUInt16)
          (hpure : ∀ dv0 : DynVal M.R M.U M.D,
            evalDagPureOp? d M op (d.nodeSort i) [nr.a0.toNat, nr.a1.toNat] [dv0, ⟨.bv xw, bv1⟩] =
              some ⟨.bv wOut, vOut⟩) :
          (castDynVal? (.bv wOut) (d.evalDagNode M i VarEnv.empty)).getD 0#wOut = vOut := by
        have h0 := step2 op (by rw [hop]; exact NodeOp.ofUInt16?_toUInt16 op) hc0 hc1
        have hp : ∀ dv0 dv1 : DynVal M.R M.U M.D, dv1 = ⟨.bv xw, bv1⟩ →
            (evalDagPureOp? d M op (d.nodeSort i) [nr.a0.toNat, nr.a1.toNat] [dv0, dv1]).getD
              ⟨d.nodeSort i, M.defaultVal (d.nodeSort i)⟩ = ⟨.bv wOut, vOut⟩ := by
          rintro dv0 _ rfl; rw [hpure dv0]; rfl
        have hcv := congrArg (fun dv => (castDynVal? (.bv wOut) dv).getD 0#wOut)
          (h0.trans (hp _ _ hev1))
        rw [castDynVal?_self] at hcv; exact hcv
      exact ⟨fun hop _ => finish hop fun _ =>
          by dsimp only [d, evalDagPureOp?, evalPureOpWith?, Bind.bind, Option.bind]; rw [hk]; rfl,
        fun hop _ => finish hop fun _ =>
          by dsimp only [d, evalDagPureOp?, evalPureOpWith?, Bind.bind, Option.bind]; rw [hk]; rfl,
        fun hop _ => finish hop fun _ =>
          by dsimp only [d, evalDagPureOp?, evalPureOpWith?, Bind.bind, Option.bind]; rw [hk]; rfl,
        fun hop _ => finish hop fun _ =>
          by dsimp only [d, evalDagPureOp?, evalPureOpWith?, Bind.bind, Option.bind]; rw [hk]; rfl,
        fun hop _ => finish hop fun _ =>
          by dsimp only [d, evalDagPureOp?, evalPureOpWith?, Bind.bind, Option.bind]; rw [hk]; rfl⟩
  · have hctx0 := pureDagEvalCtx_qfBasic hdag M VarEnv.empty
    let bvX := (castDynVal? (.bv xw) (d.evalDagNode M cX.toNat VarEnv.empty)).getD 0#xw
    have hevX : d.evalDagNode M cX.toNat VarEnv.empty = ⟨.bv xw, bvX⟩ :=
      pureDag_ev_typed hctx0 (Nat.lt_trans hc2 hi) hsX 0#xw
    have ha3N : nr.a1.toNat = 3 := by rw [ha3]; rfl
    have hb3 := extractBoundedPoolChildren?_three_of_some hp0 hp1 hp2 hc0 hc1 hc2
    have stepP3 : ∀ (op : NodeOp), NodeOp.ofUInt16? nr.op = some op →
        (op == .forallOp) = false → (op == .existsOp) = false →
        d.evalDagNode M i VarEnv.empty =
          (evalDagPureOp? d M op (d.nodeSort i) [cHi.toNat, cLo.toNat, cX.toNat]
            [d.evalDagNode M cHi.toNat VarEnv.empty,
             d.evalDagNode M cLo.toNat VarEnv.empty,
             d.evalDagNode M cX.toNat VarEnv.empty]).getD
            ⟨d.nodeSort i, M.defaultVal (d.nodeSort i)⟩ := by
      intro op hopV hnf hne
      rw [d.evalDagNode_eq M i VarEnv.empty]; unfold evalDagStep evalDagStep?; dsimp only [d]
      simp only [hnr, hopV, har, ha3N, hb3, hnf, hne, Bool.false_eq_true, ↓reduceIte,
        bind, Bind.bind, Option.bind, List.map]
    have h0 := stepP3 .bvextract
      (by rw [hop]; exact NodeOp.ofUInt16?_toUInt16 .bvextract) rfl rfl
    have hp : ∀ dv0 dv1 dv2 : DynVal M.R M.U M.D, dv2 = ⟨.bv xw, bvX⟩ →
        (evalDagPureOp? d M .bvextract (d.nodeSort i) [cHi.toNat, cLo.toNat, cX.toNat]
          [dv0, dv1, dv2]).getD ⟨d.nodeSort i, M.defaultVal (d.nodeSort i)⟩ =
          ⟨.bv (hiN - loN + 1), BitVec.extractLsb' loN (hiN - loN + 1) bvX⟩ := by
      rintro dv0 dv1 _ rfl
      dsimp only [d, evalDagPureOp?, evalPureOpWith?, Bind.bind, Option.bind]; rw [hhi, hlo]; rfl
    have hcv := congrArg (fun dv => (castDynVal? (.bv (hiN - loN + 1)) dv).getD 0#(hiN - loN + 1))
      (h0.trans (hp _ _ _ hevX))
    dsimp only at hcv ⊢; rw [castDynVal?_self] at hcv; exact hcv

public theorem subEvalBundle_fullDtQuant {d : DagView}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo}
    (hvt : validateDagTablesMode? .fullDtQuant d = some (allSorts, allSyms, allNodes))
    (hsb : d.StrictBinders) (M : Model d.sigExt) :
    SubEvalBundle d (toTheoryModel M)
      (fun i => ⟨d.nodeSortExt i, d.evalValExt M i VarEnv.empty⟩)
      (fun i => d.holdsNodeExt M i VarEnv.empty) := by
  have hac := isAcBinHom_evalValExt hvt hsb M VarEnv.empty
  have hevSome (k : Nat) (hk : k < d.nNodes) :
      d.evalNodeExt? M k VarEnv.empty =
        some ⟨d.nodeSortExt k, d.evalValExt M k VarEnv.empty⟩ :=
    (evalNodeExt?_some_of_validate hvt hsb M hk VarEnv.empty).2
  refine
    { ctx := pureDagEvalCtx_fullDtQuant hvt hsb M VarEnv.empty
      intHom := isIntHom_evalValExt hvt hsb M VarEnv.empty
      realHom := isRealHom_evalValExt hvt hsb M VarEnv.empty
      bvHom := fun w => isBvHom_evalValExt hvt hsb M w VarEnv.empty
      acBoolAnd := hac.1
      acBoolOr := hac.2.1
      acBoolXor := hac.2.2.1
      acIntAdd := hac.2.2.2.1
      acIntMul := hac.2.2.2.2.1
      acRealAdd := hac.2.2.2.2.2.1
      acRealMul := hac.2.2.2.2.2.2.1
      acBv := hac.2.2.2.2.2.2.2
      clauseJust := fun hJ hP hNC => by
        rcases dagClauseJustifies_holdsExt hvt hsb M hJ hP hNC with h1 | ⟨ct, hLt, hmC, _, hNH⟩
        · exact Or.inl h1
        · exact Or.inr ⟨ct, hLt, hmC, hNH⟩
      symApp := ⟨fun csym v0 => ccEvalSymApply M csym [v0],
        fun csym v0 v1 => ccEvalSymApply M csym [v0, v1], ?_, ?_⟩
      boolConst := fun i hi nr hnr har => ?_
      nodeValidNat := fun i hi nr hnr hnoT hnoU hnoSR hnoSA => ?_
      idxBv := ⟨fun i hi nr hnr har => ?_, fun i hi nr cHi cLo cX xw hiN loN hnr har hop ha3
        hp0 hp1 hp2 hc0 hc1 hc2 hsX hhi hlo hsI => ?_⟩ }
  · intro tid csym nr a0 htid hcsym hcsym32 hnr har hop ha1 hp0 hp1
    have hst := (hevSome tid htid).symm
    rw [evalNodeExt?_eq d M tid VarEnv.empty] at hst
    dsimp only [toTheoryModel] at hst ⊢
    rw [hst]; unfold evalDagStepExt? at hst ⊢
    rcases arr_getElem?_some_inv hp0 with ⟨hOff0, hEq0⟩
    have hcsymNat : (UInt32.ofNat csym).toNat = csym := Nat.mod_eq_of_lt hcsym32
    have ha1N : nr.a1.toNat = 2 := by rw [ha1]; rfl
    simp only [hnr, hop, NodeOp.ofUInt16?_toUInt16, har, Bind.bind, Option.bind] at hst ⊢
    by_cases hbad : ((NodeOp.symApp != .symApp || decide (nr.a1.toNat < 2)) ||
        decide (nr.a0.toNat + nr.a1.toNat > (d.poolForNode tid).size)) = true
    · simp [hbad] at hst
    simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hst ⊢
    have hEq0' : ((d.poolForNode tid)[nr.a0.toNat]'hOff0).toNat = csym := by rw [hEq0, hcsymNat]
    have hSym' : ((d.poolForNode tid)[nr.a0.toNat]'hOff0).toNat < d.nSyms := by
      rw [hEq0']; exact hcsym
    simp only [hOff0, hSym', ↓reduceDIte, ha1N] at hst ⊢
    rw [show (2 - 1 : Nat) = 1 from rfl] at hst ⊢
    cases hb : extractBoundedPoolChildren? (d.poolForNode tid) tid (nr.a0.toNat + 1) 1 with
    | none => rw [hb] at hst; simp at hst
    | some bArgs =>
      rcases extractBoundedPoolChildren?_one_inv hp1 hb with ⟨ha0Lt, hbEq⟩
      subst hbEq
      have hFinL : csym < d.sigExt.funs.length := by rw [d.sigExt_funs_length]; exact hcsym
      have hFinEq : (⟨((d.poolForNode tid)[nr.a0.toNat]'hOff0).toNat,
          by rw [d.sigExt_funs_length]; exact hSym'⟩ : Fin d.sigExt.funs.length) = ⟨csym, hFinL⟩ :=
        Fin.ext hEq0'
      unfold ccEvalSymApply
      have hev0 := hevSome a0.toNat (Nat.lt_trans ha0Lt htid)
      dsimp only [toTheoryModel] at hev0 ⊢
      simp only [evalBoundedList?, hFinL, ↓reduceDIte, hev0, Bind.bind, Option.bind]
      rw [hFinEq]; rfl
  · intro tid csym nr a0 a1 htid hcsym hcsym32 hnr har hop ha1 hp0 hp1 hp2
    have hst := (hevSome tid htid).symm
    rw [evalNodeExt?_eq d M tid VarEnv.empty] at hst
    dsimp only [toTheoryModel] at hst ⊢
    rw [hst]; unfold evalDagStepExt? at hst ⊢
    rcases arr_getElem?_some_inv hp0 with ⟨hOff0, hEq0⟩
    have hcsymNat : (UInt32.ofNat csym).toNat = csym := Nat.mod_eq_of_lt hcsym32
    have ha1N : nr.a1.toNat = 3 := by rw [ha1]; rfl
    simp only [hnr, hop, NodeOp.ofUInt16?_toUInt16, har, Bind.bind, Option.bind] at hst ⊢
    by_cases hbad : ((NodeOp.symApp != .symApp || decide (nr.a1.toNat < 2)) ||
        decide (nr.a0.toNat + nr.a1.toNat > (d.poolForNode tid).size)) = true
    · simp [hbad] at hst
    simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hst ⊢
    have hEq0' : ((d.poolForNode tid)[nr.a0.toNat]'hOff0).toNat = csym := by rw [hEq0, hcsymNat]
    have hSym' : ((d.poolForNode tid)[nr.a0.toNat]'hOff0).toNat < d.nSyms := by
      rw [hEq0']; exact hcsym
    simp only [hOff0, hSym', ↓reduceDIte, ha1N] at hst ⊢
    rw [show (3 - 1 : Nat) = 2 from rfl] at hst ⊢
    cases hb : extractBoundedPoolChildren? (d.poolForNode tid) tid (nr.a0.toNat + 1) 2 with
    | none => rw [hb] at hst; simp at hst
    | some bArgs =>
      rcases extractBoundedPoolChildren?_two_inv hp1 hp2 hb with ⟨ha0Lt, ha1Lt, hbEq⟩
      subst hbEq
      have hFinL : csym < d.sigExt.funs.length := by rw [d.sigExt_funs_length]; exact hcsym
      have hFinEq : (⟨((d.poolForNode tid)[nr.a0.toNat]'hOff0).toNat,
          by rw [d.sigExt_funs_length]; exact hSym'⟩ : Fin d.sigExt.funs.length) = ⟨csym, hFinL⟩ :=
        Fin.ext hEq0'
      unfold ccEvalSymApply
      have hev0 := hevSome a0.toNat (Nat.lt_trans ha0Lt htid)
      have hev1 := hevSome a1.toNat (Nat.lt_trans ha1Lt htid)
      dsimp only [toTheoryModel] at hev0 hev1 ⊢
      simp only [evalBoundedList?, hFinL, ↓reduceDIte, hev0, hev1, Bind.bind, Option.bind]
      rw [hFinEq]; rfl
  · have step0 : ∀ (op : NodeOp), NodeOp.ofUInt16? nr.op = some op →
        some (⟨d.nodeSortExt i, d.evalValExt M i VarEnv.empty⟩ : DynVal M.R M.U M.D) =
          evalDagPureOp? d M op (d.nodeSortExt i) [] [] := by
      intro op hopV
      have hst := (hevSome i hi).symm; rw [evalNodeExt?_eq d M i VarEnv.empty] at hst
      unfold evalDagStepExt? at hst
      simpa only [hnr, hopV, har, bind, Bind.bind, Option.bind] using hst
    constructor
    · intro hop
      have h0 := step0 .boolTrue (by rw [hop]; exact NodeOp.ofUInt16?_toUInt16 .boolTrue)
      have hdh := congrArg dynHolds (Option.some.inj h0)
      rw [holdsNodeExt_iff_dynHolds hvt hsb M hi VarEnv.empty, hdh]; trivial
    · intro hop
      have h0 := step0 .boolFalse (by rw [hop]; exact NodeOp.ofUInt16?_toUInt16 .boolFalse)
      have hdh := congrArg dynHolds (Option.some.inj h0)
      rw [holdsNodeExt_iff_dynHolds hvt hsb M hi VarEnv.empty, hdh]; exact id
  · rcases allNodes_full_local_spec hvt hi with
      ⟨r', info, locSorts, locSyms, _, pref, hr', _, _, _, hpsz, hppfx, _, hls, hrec⟩
    cases Option.some.inj (hr'.symm.trans hnr)
    rcases validateNodeRecMode?_full_meta hrec with ⟨_, _, _, _, _, _, hfb, _⟩
    refine ⟨info, locSorts, locSyms, pref, hpsz, fun c0 hc0 => ?_, hls, hfb hnoT hnoU hnoSR hnoSA⟩
    rcases allNodes_full_local_spec hvt (Nat.lt_trans (hpsz ▸ hc0) hi) with
      ⟨_, _, _, _, _, _, _, hgetC, hsC, hnC, _, _, _, _, _⟩
    have hEqC := Option.some.inj ((hppfx.2 c0 hc0).symm.trans hgetC)
    exact ⟨by rw [hEqC, hsC], by rw [hEqC, hnC]⟩
  · have hctx0 := pureDagEvalCtx_fullDtQuant hvt hsb M VarEnv.empty
    have step2 : ∀ (op : NodeOp), NodeOp.ofUInt16? nr.op = some op →
        (op == .dtTester) = false → nr.a0.toNat < i → nr.a1.toNat < i →
        some (⟨d.nodeSortExt i, d.evalValExt M i VarEnv.empty⟩ : DynVal M.R M.U M.D) =
          evalDagPureOp? d M op (d.nodeSortExt i) [nr.a0.toNat, nr.a1.toNat]
            [⟨d.nodeSortExt nr.a0.toNat, d.evalValExt M nr.a0.toNat VarEnv.empty⟩,
             ⟨d.nodeSortExt nr.a1.toNat, d.evalValExt M nr.a1.toNat VarEnv.empty⟩] := by
      intro op hopV hnoT hc0 hc1
      have hst := (hevSome i hi).symm; rw [evalNodeExt?_eq d M i VarEnv.empty] at hst
      unfold evalDagStepExt? at hst
      simpa only [hnr, hopV, har, hnoT, Bool.false_eq_true, ↓reduceIte, hc0, hc1, ↓reduceDIte,
        hevSome nr.a0.toNat (Nat.lt_trans hc0 hi),
        hevSome nr.a1.toNat (Nat.lt_trans hc1 hi), bind, Bind.bind, Option.bind] using hst
    constructor
    · intro hop hc0 hc1 hs1 k hk _
      let iv1 := (castDynVal? .int
        (⟨d.nodeSortExt nr.a1.toNat, d.evalValExt M nr.a1.toNat VarEnv.empty⟩ :
          DynVal M.R M.U M.D)).getD 0
      have hev1 : (⟨d.nodeSortExt nr.a1.toNat, d.evalValExt M nr.a1.toNat VarEnv.empty⟩ :
          DynVal M.R M.U M.D) = ⟨.int, iv1⟩ :=
        pureDag_ev_typed hctx0 (Nat.lt_trans hc1 hi) hs1 (0 : Int)
      have h0 := step2 .intToBv
        (by rw [hop]; exact NodeOp.ofUInt16?_toUInt16 .intToBv) rfl hc0 hc1
      have hpure : ∀ dv0 dv1 : DynVal M.R M.U M.D, dv1 = ⟨.int, iv1⟩ →
          evalDagPureOp? d M .intToBv (d.nodeSortExt i) [nr.a0.toNat, nr.a1.toNat] [dv0, dv1] =
            some ⟨.bv k, BitVec.ofInt k iv1⟩ := by
        rintro dv0 _ rfl
        dsimp only [evalDagPureOp?, evalPureOpWith?, Bind.bind, Option.bind]; rw [hk]; rfl
      have hcv := congrArg (fun dv => (castDynVal? (.bv k) dv).getD 0#k)
        (Option.some.inj (h0.trans (hpure _ _ hev1)))
      dsimp only at hcv ⊢; rw [castDynVal?_self] at hcv; exact hcv
    · intro xw k hc0 hc1 hs1 hk
      let bv1 := (castDynVal? (.bv xw)
        (⟨d.nodeSortExt nr.a1.toNat, d.evalValExt M nr.a1.toNat VarEnv.empty⟩ :
          DynVal M.R M.U M.D)).getD 0#xw
      have hev1 : (⟨d.nodeSortExt nr.a1.toNat, d.evalValExt M nr.a1.toNat VarEnv.empty⟩ :
          DynVal M.R M.U M.D) = ⟨.bv xw, bv1⟩ :=
        pureDag_ev_typed hctx0 (Nat.lt_trans hc1 hi) hs1 0#xw
      have finish {op : NodeOp} {wOut : Nat} {vOut : BitVec wOut}
          (hop : nr.op = op.toUInt16) (hnoT : (op == .dtTester) = false)
          (hpure : ∀ dv0 : DynVal M.R M.U M.D,
            evalDagPureOp? d M op (d.nodeSortExt i) [nr.a0.toNat, nr.a1.toNat]
              [dv0, ⟨.bv xw, bv1⟩] = some ⟨.bv wOut, vOut⟩) :
          (castDynVal? (.bv wOut)
            (⟨d.nodeSortExt i, d.evalValExt M i VarEnv.empty⟩ :
              DynVal M.R M.U M.D)).getD 0#wOut = vOut := by
        have h0 := step2 op (by rw [hop]; exact NodeOp.ofUInt16?_toUInt16 op) hnoT hc0 hc1
        have hp : ∀ dv0 dv1 : DynVal M.R M.U M.D, dv1 = ⟨.bv xw, bv1⟩ →
            evalDagPureOp? d M op (d.nodeSortExt i) [nr.a0.toNat, nr.a1.toNat] [dv0, dv1] =
              some ⟨.bv wOut, vOut⟩ := by
          rintro dv0 _ rfl; exact hpure dv0
        have hcv := congrArg (fun dv => (castDynVal? (.bv wOut) dv).getD 0#wOut)
          (Option.some.inj (h0.trans (hp _ _ hev1)))
        rw [castDynVal?_self] at hcv; exact hcv
      exact ⟨fun hop _ => finish hop rfl fun _ =>
          by dsimp only [evalDagPureOp?, evalPureOpWith?, Bind.bind, Option.bind]; rw [hk]; rfl,
        fun hop _ => finish hop rfl fun _ =>
          by dsimp only [evalDagPureOp?, evalPureOpWith?, Bind.bind, Option.bind]; rw [hk]; rfl,
        fun hop _ => finish hop rfl fun _ =>
          by dsimp only [evalDagPureOp?, evalPureOpWith?, Bind.bind, Option.bind]; rw [hk]; rfl,
        fun hop _ => finish hop rfl fun _ =>
          by dsimp only [evalDagPureOp?, evalPureOpWith?, Bind.bind, Option.bind]; rw [hk]; rfl,
        fun hop _ => finish hop rfl fun _ =>
          by dsimp only [evalDagPureOp?, evalPureOpWith?, Bind.bind, Option.bind]; rw [hk]; rfl⟩
  · have hctx0 := pureDagEvalCtx_fullDtQuant hvt hsb M VarEnv.empty
    let bvX := (castDynVal? (.bv xw)
      (⟨d.nodeSortExt cX.toNat, d.evalValExt M cX.toNat VarEnv.empty⟩ :
        DynVal M.R M.U M.D)).getD 0#xw
    have hevX : (⟨d.nodeSortExt cX.toNat, d.evalValExt M cX.toNat VarEnv.empty⟩ :
        DynVal M.R M.U M.D) = ⟨.bv xw, bvX⟩ :=
      pureDag_ev_typed hctx0 (Nat.lt_trans hc2 hi) hsX 0#xw
    have ha3N : nr.a1.toNat = 3 := by rw [ha3]; rfl
    have hb3 := extractBoundedPoolChildren?_three_of_some hp0 hp1 hp2 hc0 hc1 hc2
    have stepP3 : ∀ (op : NodeOp), NodeOp.ofUInt16? nr.op = some op →
        (op == .dtUpdater) = false → (op == .forallOp || op == .existsOp) = false →
        some (⟨d.nodeSortExt i, d.evalValExt M i VarEnv.empty⟩ : DynVal M.R M.U M.D) =
          evalDagPureOp? d M op (d.nodeSortExt i) [cHi.toNat, cLo.toNat, cX.toNat]
            [⟨d.nodeSortExt cHi.toNat, d.evalValExt M cHi.toNat VarEnv.empty⟩,
             ⟨d.nodeSortExt cLo.toNat, d.evalValExt M cLo.toNat VarEnv.empty⟩,
             ⟨d.nodeSortExt cX.toNat, d.evalValExt M cX.toNat VarEnv.empty⟩] := by
      intro op hopV hnoU hnoQ
      have hst := (hevSome i hi).symm; rw [evalNodeExt?_eq d M i VarEnv.empty] at hst
      unfold evalDagStepExt? at hst
      simpa only [hnr, hopV, har, ha3N, hb3, hnoU, hnoQ, Bool.false_eq_true, ↓reduceIte,
        evalBoundedList?, List.map,
        hevSome cHi.toNat (Nat.lt_trans hc0 hi),
        hevSome cLo.toNat (Nat.lt_trans hc1 hi),
        hevSome cX.toNat (Nat.lt_trans hc2 hi), bind, Bind.bind, Option.bind] using hst
    have h0 := stepP3 .bvextract
      (by rw [hop]; exact NodeOp.ofUInt16?_toUInt16 .bvextract) rfl rfl
    have hp : ∀ dv0 dv1 dv2 : DynVal M.R M.U M.D, dv2 = ⟨.bv xw, bvX⟩ →
        evalDagPureOp? d M .bvextract (d.nodeSortExt i) [cHi.toNat, cLo.toNat, cX.toNat]
          [dv0, dv1, dv2] =
          some ⟨.bv (hiN - loN + 1), BitVec.extractLsb' loN (hiN - loN + 1) bvX⟩ := by
      rintro dv0 dv1 _ rfl
      dsimp only [evalDagPureOp?, evalPureOpWith?, Bind.bind, Option.bind]; rw [hhi, hlo]; rfl
    have hcv := congrArg (fun dv => (castDynVal? (.bv (hiN - loN + 1)) dv).getD 0#(hiN - loN + 1))
      (Option.some.inj (h0.trans (hp _ _ _ hevX)))
    dsimp only at hcv ⊢; rw [castDynVal?_self] at hcv; exact hcv

/-! ## 3. Evaluator-Agnostic Equality, Disequality & Arithmetic Comparison Inversions -/

section Inversions

variable {d : DagView} {tm : TheoryModel} {ev : Nat → DynVal tm.R tm.U tm.D} {holds : Nat → Prop}

public theorem pureDag_holds_eq_any (hctx : PureDagEvalCtx d tm ev holds)
    {i : Nat} {nr : NodeRec} (hr : d.nodeRec? i = some nr)
    (har : nr.ar = .inline2) (hop : nr.op = NodeOp.eq.toUInt16) :
    nr.a0.toNat < i ∧ nr.a1.toNat < i ∧
      d.nodeSortExt nr.a0.toNat = d.nodeSortExt nr.a1.toNat ∧
      (holds i ↔ ev nr.a0.toNat = ev nr.a1.toNat) := by
  have hi := nodeRec?_some_lt hr
  have hopS : NodeOp.ofUInt16? nr.op = some .eq := by rw [hop]; rfl
  rcases pureDag_in2_spec hctx hi hr har hopS (by decide) with ⟨hc0, hc1, pref, _, hprefS, hty⟩
  have hc0P : nr.a0.toNat < pref.size := by omega
  have hc1P : nr.a1.toNat < pref.size := by omega
  dsimp only [checkOpTypingB] at hty
  simp only [List.map_cons, List.map_nil, hc0P, hc1P, ↓reduceDIte,
    allEqSort, Bool.and_eq_true, beq_iff_eq] at hty
  have hsEq : d.nodeSortExt nr.a0.toNat = d.nodeSortExt nr.a1.toNat :=
    (hprefS _ hc0P).symm.trans (hty.1.1.symm.trans (hprefS _ hc1P))
  let σ := d.nodeSortExt nr.a0.toNat
  rcases castDynVal?_of_fst (hctx.sortEq _ (Nat.lt_trans hc0 hi) : (ev nr.a0.toNat).1 = σ) with
    ⟨x0, _, hdv0⟩
  rcases castDynVal?_of_fst ((hctx.sortEq _ (Nat.lt_trans hc1 hi)).trans hsEq.symm :
    (ev nr.a1.toNat).1 = σ) with ⟨x1, _, hdv1⟩
  have hevI := hctx.in2Eq i hi nr .eq ⟨.bool, x0 = x1⟩ hr har hopS (by decide) rfl hc0 hc1 (by
    rw [hdv0, hdv1]; dsimp only [σ]
    dsimp only [evalTheoryOp?, Bind.bind, Option.bind]
    simp only [castDynList?, castDynVal?_self, Bind.bind, Option.bind])
  refine ⟨hc0, hc1, hsEq, ?_⟩
  rw [hctx.holdsEq i hi, hevI, hdv0, hdv1]
  dsimp only [dynHolds]
  exact ⟨fun h => h ▸ rfl, fun h => eq_of_heq (Sigma.mk.inj h).2⟩

public theorem pureDag_holds_distinct_any (hctx : PureDagEvalCtx d tm ev holds)
    {i : Nat} {nr : NodeRec} (hr : d.nodeRec? i = some nr)
    (har : nr.ar = .inline2) (hop : nr.op = NodeOp.distinct.toUInt16) :
    nr.a0.toNat < i ∧ nr.a1.toNat < i ∧
      d.nodeSortExt nr.a0.toNat = d.nodeSortExt nr.a1.toNat ∧
      (holds i ↔ ev nr.a0.toNat ≠ ev nr.a1.toNat) := by
  have hi := nodeRec?_some_lt hr
  have hopS : NodeOp.ofUInt16? nr.op = some .distinct := by rw [hop]; rfl
  rcases pureDag_in2_spec hctx hi hr har hopS (by decide) with ⟨hc0, hc1, pref, _, hprefS, hty⟩
  have hc0P : nr.a0.toNat < pref.size := by omega
  have hc1P : nr.a1.toNat < pref.size := by omega
  dsimp only [checkOpTypingB] at hty
  simp only [List.map_cons, List.map_nil, hc0P, hc1P, ↓reduceDIte,
    allEqSort, Bool.and_eq_true, beq_iff_eq] at hty
  have hsEq : d.nodeSortExt nr.a0.toNat = d.nodeSortExt nr.a1.toNat :=
    (hprefS _ hc0P).symm.trans (hty.1.1.symm.trans (hprefS _ hc1P))
  let σ := d.nodeSortExt nr.a0.toNat
  rcases castDynVal?_of_fst (hctx.sortEq _ (Nat.lt_trans hc0 hi) : (ev nr.a0.toNat).1 = σ) with
    ⟨x0, _, hdv0⟩
  rcases castDynVal?_of_fst ((hctx.sortEq _ (Nat.lt_trans hc1 hi)).trans hsEq.symm :
    (ev nr.a1.toNat).1 = σ) with ⟨x1, _, hdv1⟩
  have hevI := hctx.in2Eq i hi nr .distinct ⟨.bool, Core.smtDistinct [x0, x1]⟩
    hr har hopS (by decide) rfl hc0 hc1 (by
      rw [hdv0, hdv1]; dsimp only [σ]
      dsimp only [evalTheoryOp?, Bind.bind, Option.bind]
      simp only [castDynList?, castDynVal?_self, Bind.bind, Option.bind])
  refine ⟨hc0, hc1, hsEq, ?_⟩
  rw [hctx.holdsEq i hi, hevI, hdv0, hdv1]
  dsimp only [dynHolds]
  rw [Core.distinct_two]
  exact ⟨fun hne hEq => hne (eq_of_heq (Sigma.mk.inj hEq).2), fun hne hEq => hne (hEq ▸ rfl)⟩

public theorem pureDag_ev_eq_typed_iff (hctx : PureDagEvalCtx d tm ev holds)
    {i j : Nat} (hi : i < d.nNodes) (hj : j < d.nNodes) {σ : SmtSort}
    (hsi : d.nodeSortExt i = σ) (hsj : d.nodeSortExt j = σ) (defV : Value tm.R tm.U tm.D σ) :
    (ev i = ev j) ↔
      ((castDynVal? σ (ev i)).getD defV = (castDynVal? σ (ev j)).getD defV) := by
  conv => lhs; rw [pureDag_ev_typed hctx hi hsi defV, pureDag_ev_typed hctx hj hsj defV]
  exact ⟨fun h => eq_of_heq (Sigma.mk.inj h).2, fun h => h ▸ rfl⟩

public theorem pureDag_subLitJustifiesEq_holds (hctx : PureDagEvalCtx d tm ev holds)
    {tid : Nat} {t1 t2 : UInt32} {isDiseq : Bool}
    (hm : subLitJustifiesEqB d tid t1 t2 isDiseq = true) :
    if isDiseq then (holds tid ↔ ev t1.toNat ≠ ev t2.toNat)
    else (holds tid ↔ ev t1.toNat = ev t2.toNat) := by
  have eqMatch {k : Nat} (he : subEqMatchesB d k t1 t2 NodeOp.eq.toUInt16 = true) :
      holds k ↔ ev t1.toNat = ev t2.toNat := by
    unfold subEqMatchesB at he
    cases hr : d.nodeRec? k with
    | none => simp [hr] at he
    | some nr =>
      rw [hr] at he; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at he
      have har := (arityCode_beq_iff _ _).mp he.1.1
      have hiff := (pureDag_holds_eq_any hctx hr har he.1.2).2.2.2
      rcases he.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hiff
      · exact hiff.trans eq_comm
  have distMatch {k : Nat} (he : subEqMatchesB d k t1 t2 NodeOp.distinct.toUInt16 = true) :
      holds k ↔ ev t1.toNat ≠ ev t2.toNat := by
    unfold subEqMatchesB at he
    cases hr : d.nodeRec? k with
    | none => simp [hr] at he
    | some nr =>
      rw [hr] at he; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at he
      have har := (arityCode_beq_iff _ _).mp he.1.1
      have hiff := (pureDag_holds_distinct_any hctx hr har he.1.2).2.2.2
      rcases he.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hiff
      · exact hiff.trans ne_comm
  unfold subLitJustifiesEqB at hm
  cases isDiseq with
  | false => simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true] at hm ⊢; exact eqMatch hm
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hm ⊢
    by_cases hd : subEqMatchesB d tid t1 t2 NodeOp.distinct.toUInt16 = true
    · exact distMatch hd
    · simp only [hd, Bool.false_eq_true, ↓reduceIte] at hm
      cases hun : subUnwrapNot? d tid with
      | none => simp [hun] at hm
      | some inner =>
        rw [hun] at hm; simp only [Bool.and_eq_true] at hm
        have hnot := (pureDag_unwrapNot_holds hctx hun).2.2.2.2
        exact hnot.trans (not_congr (eqMatch hm.2))

private theorem pureDag_holds_intCmp_iff (hctx : PureDagEvalCtx d tm ev holds)
    {i : Nat} {nr : NodeRec} (hr : d.nodeRec? i = some nr) (har : nr.ar = .inline2)
    (hs0 : d.nodeSortExt nr.a0.toNat = .int) (hs1 : d.nodeSortExt nr.a1.toNat = .int)
    (hopOk : IsIntCmpOp nr.op) :
    let ival := fun k => (castDynVal? .int (ev k)).getD 0
    let a := ival nr.a0.toNat
    let b := ival nr.a1.toNat
    holds i ↔
      (if nr.op = NodeOp.intLe.toUInt16 then a ≤ b
       else if nr.op = NodeOp.intLt.toUInt16 then a < b
       else if nr.op = NodeOp.intGe.toUInt16 then b ≤ a
       else if nr.op = NodeOp.intGt.toUInt16 then b < a
       else nr.op = NodeOp.eq.toUInt16 ∧ a = b) := by
  intro ival a b
  have hi := nodeRec?_some_lt hr
  have mkCmp {op : NodeOp} {rel : Int → Int → Prop}
      (hdom : (op = .intLe ∧ rel = (· ≤ ·)) ∨ (op = .intLt ∧ rel = (· < ·)) ∨
        (op = .intGe ∧ rel = fun x y => y ≤ x) ∨ (op = .intGt ∧ rel = fun x y => y < x))
      (hop : nr.op = op.toUInt16) : holds i ↔ rel a b := by
    have hopS : NodeOp.ofUInt16? nr.op = some op := by
      rw [hop]; exact NodeOp.ofUInt16?_toUInt16 op
    have hnT : op ≠ .dtTester := by
      rcases hdom with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
    have hni : isIndexedPureOp op = false := by
      rcases hdom with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl
    rcases pureDag_in2_spec hctx hi hr har hopS hnT with ⟨hc0, hc1, _, _, _, _⟩
    have hev0 := pureDag_ev_typed hctx (Nat.lt_trans hc0 hi) hs0 0
    have hev1 := pureDag_ev_typed hctx (Nat.lt_trans hc1 hi) hs1 0
    have hevI := hctx.in2Eq i hi nr op ⟨.bool, rel a b⟩ hr har hopS hnT hni hc0 hc1 (by
      rw [hev0, hev1]; dsimp only [a, b, ival]
      rcases hdom with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> {
        dsimp only [evalTheoryOp?, Ints.intLe, Ints.intLt, Ints.intGe, Ints.intGt]
        simp only [castDynList?, castDynVal?_self, Bind.bind, Option.bind] })
    exact (hctx.holdsEq i hi).trans (by rw [hevI]; rfl)
  rcases hopOk with hop | hop | hop | hop | hop
  · rw [hop]; simp only [↓reduceIte]; exact mkCmp (Or.inl ⟨rfl, rfl⟩) hop
  · have h1 := mkCmp (Or.inr (Or.inl ⟨rfl, rfl⟩)) hop
    rw [hop]; simp only [show (NodeOp.intLt.toUInt16 = NodeOp.intLe.toUInt16) ↔ False by decide,
      ↓reduceIte]; exact h1
  · have h1 := mkCmp (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) hop
    rw [hop]; simp only [show (NodeOp.intGe.toUInt16 = NodeOp.intLe.toUInt16) ↔ False by decide,
      show (NodeOp.intGe.toUInt16 = NodeOp.intLt.toUInt16) ↔ False by decide, ↓reduceIte]
    exact h1
  · have h1 := mkCmp (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))) hop
    rw [hop]; simp only [show (NodeOp.intGt.toUInt16 = NodeOp.intLe.toUInt16) ↔ False by decide,
      show (NodeOp.intGt.toUInt16 = NodeOp.intLt.toUInt16) ↔ False by decide,
      show (NodeOp.intGt.toUInt16 = NodeOp.intGe.toUInt16) ↔ False by decide, ↓reduceIte]
    exact h1
  · rcases pureDag_holds_eq_any hctx hr har hop with ⟨hc0, hc1, _, hiff⟩
    have hEq := (pureDag_ev_eq_typed_iff hctx (Nat.lt_trans hc0 hi) (Nat.lt_trans hc1 hi)
      hs0 hs1 0)
    rw [hop]; simp only [show (NodeOp.eq.toUInt16 = NodeOp.intLe.toUInt16) ↔ False by decide,
      show (NodeOp.eq.toUInt16 = NodeOp.intLt.toUInt16) ↔ False by decide,
      show (NodeOp.eq.toUInt16 = NodeOp.intGe.toUInt16) ↔ False by decide,
      show (NodeOp.eq.toUInt16 = NodeOp.intGt.toUInt16) ↔ False by decide,
      ↓reduceIte, true_and]
    exact hiff.trans hEq

private theorem pureDag_holds_realCmp_iff (hctx : PureDagEvalCtx d tm ev holds)
    {i : Nat} {nr : NodeRec} (hr : d.nodeRec? i = some nr) (har : nr.ar = .inline2)
    (hs0 : d.nodeSortExt nr.a0.toNat = .real) (hs1 : d.nodeSortExt nr.a1.toNat = .real)
    (hopOk : IsRealCmpOp nr.op) :
    letI : RealField tm.R := tm.realField
    let rval : Nat → tm.R := fun k => (castDynVal? .real (ev k)).getD 0
    let a := rval nr.a0.toNat
    let b := rval nr.a1.toNat
    holds i ↔
      (if nr.op = NodeOp.realLe.toUInt16 then a ≤ b
       else if nr.op = NodeOp.realLt.toUInt16 then a < b
       else if nr.op = NodeOp.realGe.toUInt16 then b ≤ a
       else if nr.op = NodeOp.realGt.toUInt16 then b < a
       else nr.op = NodeOp.eq.toUInt16 ∧ a = b) := by
  letI : RealField tm.R := tm.realField
  intro rval a b
  have hi := nodeRec?_some_lt hr
  have mkCmp {op : NodeOp} {rel : tm.R → tm.R → Prop}
      (hdom : (op = .realLe ∧ rel = (· ≤ ·)) ∨ (op = .realLt ∧ rel = (· < ·)) ∨
        (op = .realGe ∧ rel = fun x y => y ≤ x) ∨ (op = .realGt ∧ rel = fun x y => y < x))
      (hop : nr.op = op.toUInt16) : holds i ↔ rel a b := by
    have hopS : NodeOp.ofUInt16? nr.op = some op := by
      rw [hop]; exact NodeOp.ofUInt16?_toUInt16 op
    have hnT : op ≠ .dtTester := by
      rcases hdom with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
    have hni : isIndexedPureOp op = false := by
      rcases hdom with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl
    rcases pureDag_in2_spec hctx hi hr har hopS hnT with ⟨hc0, hc1, _, _, _, _⟩
    have hev0 := pureDag_ev_typed hctx (Nat.lt_trans hc0 hi) hs0 (0 : tm.R)
    have hev1 := pureDag_ev_typed hctx (Nat.lt_trans hc1 hi) hs1 (0 : tm.R)
    have hevI := hctx.in2Eq i hi nr op ⟨.bool, rel a b⟩ hr har hopS hnT hni hc0 hc1 (by
      rw [hev0, hev1]; dsimp only [a, b, rval]
      rcases hdom with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> {
        dsimp only [evalTheoryOp?, Reals.realLe, Reals.realLt, Reals.realGe, Reals.realGt]
        simp only [castDynList?, castDynVal?_self, Bind.bind, Option.bind] })
    exact (hctx.holdsEq i hi).trans (by rw [hevI]; rfl)
  rcases hopOk with hop | hop | hop | hop | hop
  · rw [hop]; simp only [↓reduceIte]; exact mkCmp (Or.inl ⟨rfl, rfl⟩) hop
  · have h1 := mkCmp (Or.inr (Or.inl ⟨rfl, rfl⟩)) hop
    rw [hop]; simp only [show (NodeOp.realLt.toUInt16 = NodeOp.realLe.toUInt16) ↔ False by decide,
      ↓reduceIte]; exact h1
  · have h1 := mkCmp (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) hop
    rw [hop]; simp only [show (NodeOp.realGe.toUInt16 = NodeOp.realLe.toUInt16) ↔ False by decide,
      show (NodeOp.realGe.toUInt16 = NodeOp.realLt.toUInt16) ↔ False by decide, ↓reduceIte]
    exact h1
  · have h1 := mkCmp (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))) hop
    rw [hop]; simp only [show (NodeOp.realGt.toUInt16 = NodeOp.realLe.toUInt16) ↔ False by decide,
      show (NodeOp.realGt.toUInt16 = NodeOp.realLt.toUInt16) ↔ False by decide,
      show (NodeOp.realGt.toUInt16 = NodeOp.realGe.toUInt16) ↔ False by decide, ↓reduceIte]
    exact h1
  · rcases pureDag_holds_eq_any hctx hr har hop with ⟨hc0, hc1, _, hiff⟩
    have hEq := (pureDag_ev_eq_typed_iff hctx (Nat.lt_trans hc0 hi) (Nat.lt_trans hc1 hi)
      hs0 hs1 (0 : tm.R))
    rw [hop]; simp only [show (NodeOp.eq.toUInt16 = NodeOp.realLe.toUInt16) ↔ False by decide,
      show (NodeOp.eq.toUInt16 = NodeOp.realLt.toUInt16) ↔ False by decide,
      show (NodeOp.eq.toUInt16 = NodeOp.realGe.toUInt16) ↔ False by decide,
      show (NodeOp.eq.toUInt16 = NodeOp.realGt.toUInt16) ↔ False by decide,
      ↓reduceIte, true_and]
    exact hiff.trans hEq

end Inversions

/-! ## 4. `CC01` (`RawSubCcStepOk`, `0x0082`) Soundness over `SubEvalBundle` -/

private noncomputable def mkBundleCcCtx (d : DagView) (tm : TheoryModel)
    (ev : Nat → DynVal tm.R tm.U tm.D)
    (fn1 : Nat → Option (DynVal tm.R tm.U tm.D) → Option (DynVal tm.R tm.U tm.D))
    (fn2 : Nat → Option (DynVal tm.R tm.U tm.D) → Option (DynVal tm.R tm.U tm.D) →
      Option (DynVal tm.R tm.U tm.D)) : CC.Context (CcUnivSorts tm) where
  atoms := rarrayOfFn (fun i => (⟨0, some (ev i)⟩ : Σ s : Nat, CcUnivSorts tm s)) d.nNodes
  funs := rarrayOfFn
    (fun s => { s0 := 0, s1 := 0, cod := 0, fn1 := fn1 s, fn2 := fn2 s }) d.nSyms

private theorem cc_eqsLoopLastK_of_all {Sorts : Nat → Type}
    (vals : CC.BinTrie (Option (Σ s' : Nat, Sorts s'))) (ps : List (BitVec 32)) :
    ∀ (c base : Nat), base + 2 * (c + 1) ≤ ps.length →
      (∀ k ≤ c, vals.getK none (ps.getD (base + 2 * k) 0#32).toNat =
        vals.getK none (ps.getD (base + 2 * k + 1) 0#32).toNat) →
      CC.eqsLoopLastK vals c (Nat.shiftRight (CC.stream32 ps) (32 * base))
  | 0, base, hlen, hall => by
    show vals.getK none (CC.w32 (Nat.shiftRight (CC.stream32 ps) (32 * base))) =
      vals.getK none (CC.w32 (CC.drop32 (Nat.shiftRight (CC.stream32 ps) (32 * base))))
    have h0 := CC.w32_shiftRight_stream32 ps 0 base (by omega)
    have h1 := CC.w32_shiftRight_stream32 ps 0 (base + 1) (by omega)
    simp only [Nat.mul_zero, Nat.add_zero] at h0 h1
    rw [h0, show CC.drop32 (Nat.shiftRight (CC.stream32 ps) (32 * base)) =
        Nat.shiftRight (CC.stream32 ps) (32 * (base + 1)) by
      unfold CC.drop32; rw [Linarith.shiftRight_add_eq]; congr 1, h1]
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : base < ps.length),
      List.getElem?_eq_getElem (by omega : base + 1 < ps.length)] using hall 0 (Nat.le_refl 0)
  | c + 1, base, hlen, hall => by
    constructor
    · have h0 := CC.w32_shiftRight_stream32 ps 0 base (by omega)
      have h1 := CC.w32_shiftRight_stream32 ps 0 (base + 1) (by omega)
      simp only [Nat.mul_zero, Nat.add_zero] at h0 h1
      rw [h0, show CC.drop32 (Nat.shiftRight (CC.stream32 ps) (32 * base)) =
          Nat.shiftRight (CC.stream32 ps) (32 * (base + 1)) by
        unfold CC.drop32; rw [Linarith.shiftRight_add_eq]; congr 1, h1]
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : base < ps.length),
        List.getElem?_eq_getElem (by omega : base + 1 < ps.length)] using hall 0 (Nat.zero_le _)
    · rw [Linarith.shiftRight_add_eq, show 32 * base + 64 = 32 * (base + 2) by omega]
      apply cc_eqsLoopLastK_of_all vals ps c (base + 2) (by omega)
      intro k hk
      have := hall (k + 1) (by omega)
      rwa [show base + 2 * (k + 1) = base + 2 + 2 * k by omega] at this

private theorem cc_diseqsLoopLastK_of_all {Sorts : Nat → Type}
    (vals : CC.BinTrie (Option (Σ s' : Nat, Sorts s'))) (ps : List (BitVec 32)) :
    ∀ (c base : Nat), base + 2 * (c + 1) ≤ ps.length →
      (∀ k ≤ c, vals.getK none (ps.getD (base + 2 * k) 0#32).toNat ≠
        vals.getK none (ps.getD (base + 2 * k + 1) 0#32).toNat) →
      CC.diseqsLoopLastK vals c (Nat.shiftRight (CC.stream32 ps) (32 * base))
  | 0, base, hlen, hall => by
    show vals.getK none (CC.w32 (Nat.shiftRight (CC.stream32 ps) (32 * base))) ≠
      vals.getK none (CC.w32 (CC.drop32 (Nat.shiftRight (CC.stream32 ps) (32 * base))))
    have h0 := CC.w32_shiftRight_stream32 ps 0 base (by omega)
    have h1 := CC.w32_shiftRight_stream32 ps 0 (base + 1) (by omega)
    simp only [Nat.mul_zero, Nat.add_zero] at h0 h1
    rw [h0, show CC.drop32 (Nat.shiftRight (CC.stream32 ps) (32 * base)) =
        Nat.shiftRight (CC.stream32 ps) (32 * (base + 1)) by
      unfold CC.drop32; rw [Linarith.shiftRight_add_eq]; congr 1, h1]
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : base < ps.length),
      List.getElem?_eq_getElem (by omega : base + 1 < ps.length)] using hall 0 (Nat.le_refl 0)
  | c + 1, base, hlen, hall => by
    constructor
    · have h0 := CC.w32_shiftRight_stream32 ps 0 base (by omega)
      have h1 := CC.w32_shiftRight_stream32 ps 0 (base + 1) (by omega)
      simp only [Nat.mul_zero, Nat.add_zero] at h0 h1
      rw [h0, show CC.drop32 (Nat.shiftRight (CC.stream32 ps) (32 * base)) =
          Nat.shiftRight (CC.stream32 ps) (32 * (base + 1)) by
        unfold CC.drop32; rw [Linarith.shiftRight_add_eq]; congr 1, h1]
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : base < ps.length),
        List.getElem?_eq_getElem (by omega : base + 1 < ps.length)] using hall 0 (Nat.zero_le _)
    · rw [Linarith.shiftRight_add_eq, show 32 * base + 64 = 32 * (base + 2) by omega]
      apply cc_diseqsLoopLastK_of_all vals ps c (base + 2) (by omega)
      intro k hk
      have := hall (k + 1) (by omega)
      rwa [show base + 2 * (k + 1) = base + 2 + 2 * k by omega] at this

public theorem subBundle_rawSubCc_sound {d : DagView} {tm : TheoryModel}
    {ev : Nat → DynVal tm.R tm.U tm.D} {holds : Nat → Prop}
    (hB : SubEvalBundle d tm ev holds) {step : StepRec} {premTerms : List TermId}
    (hOk : RawSubCcStepOk d.prob d.cert step premTerms)
    (hPrems : ∀ t ∈ premTerms, holds t.toNat) :
    holds step.header.concl.toNat := by
  apply Classical.byContradiction
  intro hNotConcl
  rcases hOk with ⟨args, ps, mapTids, _, _, _, hValid, hPsLen, hPs1, hNodes, hEqs, hGoal⟩
  have hdEta : ({ prob := d.prob, cert := d.cert } : DagView) = d := by cases d; rfl
  rw [hdEta] at hNodes hEqs hGoal
  rcases hB.symApp with ⟨fn1, fn2, hApp1, hApp2⟩
  let ctx := mkBundleCcCtx d tm ev fn1 fn2
  have hwHdr (idx : Nat) (hi : idx < 6) :
      CC.w32 (Nat.shiftRight (CC.stream32 ps) (32 * idx)) = (ps.getD idx 0#32).toNat := by
    have hw := CC.w32_shiftRight_stream32 ps 0 idx (by omega)
    simp only [Nat.mul_zero, Nat.add_zero] at hw
    rw [hw, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  have hNN : CC.probNNodesK (CC.stream32 ps) = args.nCcNodes :=
    (hwHdr 1 (by decide)).trans hPs1
  have hNE : CC.probNEqsK (CC.stream32 ps) = (ps.getD 2 0#32).toNat := hwHdr 2 (by decide)
  have hND : CC.probNDiseqsK (CC.stream32 ps) = (ps.getD 3 0#32).toNat := hwHdr 3 (by decide)
  have hGL : CC.probGoalLhsK (CC.stream32 ps) = (ps.getD 4 0#32).toNat := hwHdr 4 (by decide)
  have hGR : CC.probGoalRhsK (CC.stream32 ps) = (ps.getD 5 0#32).toNat := hwHdr 5 (by decide)
  have hnLt : args.nCcNodes < 2 ^ 32 := hPs1 ▸ (ps.getD 1 0#32).isLt
  have hloop : ∀ (rem idx : Nat) (tbl : CC.BinTrie (Option (Σ s' : Nat, CcUnivSorts tm s'))),
      idx + rem = args.nCcNodes →
      (∀ u < idx, tbl.getK none u = some ⟨0, some (ev (mapTids.getD u 0).toNat)⟩) →
      ∀ u < args.nCcNodes,
        (CC.evalNodesLoopK ctx rem idx
          (Nat.shiftRight (CC.stream32 ps) (32 * (6 + 4 * idx))) tbl).getK none u =
          some ⟨0, some (ev (mapTids.getD u 0).toNat)⟩ := by
    intro rem; induction rem with
    | zero => intro idx tbl hsum hinv u hu; exact hinv u (by omega)
    | succ rem ih =>
      intro idx tbl hsum hinv u hu
      have hidxLt : idx < args.nCcNodes := by omega
      have hstep : CC.evalNodesLoopK ctx (rem + 1) idx
            (Nat.shiftRight (CC.stream32 ps) (32 * (6 + 4 * idx))) tbl =
          CC.evalNodesLoopK ctx rem (idx + 1)
            (Nat.shiftRight (CC.stream32 ps) (32 * (6 + 4 * (idx + 1))))
            (CC.BinTrie.setK none (CC.evalNodeStepK ctx
              (Nat.shiftRight (CC.stream32 ps) (32 * (6 + 4 * idx))) tbl) idx tbl) := by
        show CC.evalNodesLoopK ctx rem (idx + 1)
          (Nat.shiftRight (Nat.shiftRight (CC.stream32 ps) (32 * (6 + 4 * idx))) 128) _ = _
        rw [Linarith.shiftRight_add_eq,
          show 32 * (6 + 4 * idx) + 128 = 32 * (6 + 4 * (idx + 1)) by omega]
      rw [hstep]
      apply ih (idx + 1) _ (by omega) ?_ u hu
      intro j hj
      rw [CC.BinTrie.getK_setK none _ (by omega : idx < 2 ^ 32) j tbl]
      by_cases hje : j = idx; rotate_left
      · simp only [hje, ↓reduceIte]; exact hinv j (by omega)
      subst hje; simp only [↓reduceIte]
      have hword (off : Nat) (hoff : 6 + 4 * j + off < ps.length) :
          CC.w32 (Nat.shiftRight (Nat.shiftRight (CC.stream32 ps) (32 * (6 + 4 * j)))
            (32 * off)) = (ps.getD (6 + 4 * j + off) 0#32).toNat := by
        rw [Linarith.shiftRight_add_eq,
          show 32 * (6 + 4 * j) + 32 * off = 32 * (6 + 4 * j + off) by omega]
        have hw := CC.w32_shiftRight_stream32 ps 0 (6 + 4 * j + off) hoff
        simp only [Nat.mul_zero, Nat.add_zero] at hw
        rw [hw, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hoff, Option.getD_some]
      have hw0 : CC.w32 (Nat.shiftRight (CC.stream32 ps) (32 * (6 + 4 * j))) =
          (ps.getD (6 + 4 * j) 0#32).toNat := by simpa using hword 0 (by omega)
      unfold CC.evalNodeStepK; dsimp only
      rw [hw0,
        show Nat.shiftRight (Nat.shiftRight (CC.stream32 ps) (32 * (6 + 4 * j))) 32 =
          Nat.shiftRight (Nat.shiftRight (CC.stream32 ps) (32 * (6 + 4 * j))) (32 * 1) from rfl,
        hword 1 (by omega),
        show Nat.shiftRight (Nat.shiftRight (CC.stream32 ps) (32 * (6 + 4 * j))) 64 =
          Nat.shiftRight (Nat.shiftRight (CC.stream32 ps) (32 * (6 + 4 * j))) (32 * 2) from rfl,
        hword 2 (by omega),
        show Nat.shiftRight (Nat.shiftRight (CC.stream32 ps) (32 * (6 + 4 * j))) 96 =
          Nat.shiftRight (Nat.shiftRight (CC.stream32 ps) (32 * (6 + 4 * j))) (32 * 3) from rfl,
        hword 3 (by omega)]
      rcases hNodes j hidxLt with ⟨htidLt, ⟨htag, hcsym⟩ |
        ⟨htag, hca0, hsymLt, _, nr, _, _, hnr, har, hop, ha1, hp0, hp1⟩ |
        ⟨htag, hca0, hca1, hsymLt, _, nr, _, _, hnr, har, hop, ha1, hp0, hp1, hp2⟩⟩
      · simp only [htag, Nat.beq_refl]; dsimp only [ctx, mkBundleCcCtx]
        rw [rarrayOfFn_get _ (Nat.le_of_lt (hcsym.symm ▸ htidLt)), hcsym]
      · simp only [htag, show Nat.beq 1 0 = false from rfl, show Nat.beq 1 1 = true from rfl]
        rw [hinv _ hca0]
        generalize hfn : ctx.funs.get (ps.getD (6 + 4 * j + 1) 0#32).toNat = fn
        have hfeq : fn = CC.FunEntry.mk 0 0 0 (fn1 (ps.getD (6 + 4 * j + 1) 0#32).toNat)
            (fn2 (ps.getD (6 + 4 * j + 1) 0#32).toNat) :=
          hfn ▸ rarrayOfFn_get _ (Nat.le_of_lt hsymLt)
        subst hfeq; simp only [↓reduceDIte]
        rw [← hApp1 htidLt hsymLt (ps.getD (6 + 4 * j + 1) 0#32).isLt hnr har hop ha1 hp0 hp1]
      · simp only [htag, show Nat.beq 2 0 = false from rfl, show Nat.beq 2 1 = false from rfl]
        rw [hinv _ hca0, hinv _ hca1]
        generalize hfn : ctx.funs.get (ps.getD (6 + 4 * j + 1) 0#32).toNat = fn
        have hfeq : fn = CC.FunEntry.mk 0 0 0 (fn1 (ps.getD (6 + 4 * j + 1) 0#32).toNat)
            (fn2 (ps.getD (6 + 4 * j + 1) 0#32).toNat) :=
          hfn ▸ rarrayOfFn_get _ (Nat.le_of_lt hsymLt)
        subst hfeq; simp only [↓reduceDIte]
        rw [← hApp2 htidLt hsymLt (ps.getD (6 + 4 * j + 1) 0#32).isLt hnr har hop ha1 hp0 hp1 hp2]
  have hevAll (u : Nat) (hu : u < args.nCcNodes) :
      (CC.evalNodesK ctx (CC.stream32 ps)).getK none u =
        some ⟨0, some (ev (mapTids.getD u 0).toNat)⟩ := by
    unfold CC.evalNodesK CC.probNodesStartK
    rw [hNN, show (192 : Nat) = 32 * (6 + 4 * 0) from rfl]
    exact hloop args.nCcNodes 0 .empty (by omega) (fun _ h => by omega) u hu
  have justEq {t1 t2 : UInt32}
      (hJ : DagClauseJustifies d premTerms step.header.concl
        (fun ft => subLitJustifiesEqB d ft t1 t2 false = true)
        (fun ct => subLitJustifiesEqB d ct t1 t2 true = true)) :
      ev t1.toNat = ev t2.toNat := by
    rcases hB.clauseJust hJ hPrems hNotConcl with ⟨ft, _, hm, hH⟩ | ⟨ct, _, hm, hNH⟩
    · exact (pureDag_subLitJustifiesEq_holds hB.ctx hm).mp hH
    · have hne : ¬ (ev t1.toNat ≠ ev t2.toNat) :=
        fun h => hNH ((pureDag_subLitJustifiesEq_holds hB.ctx hm).mpr h)
      exact Classical.not_not.mp hne
  have justNe {t1 t2 : UInt32}
      (hJ : DagClauseJustifies d premTerms step.header.concl
        (fun ft => subLitJustifiesEqB d ft t1 t2 true = true)
        (fun ct => subLitJustifiesEqB d ct t1 t2 false = true)) :
      ev t1.toNat ≠ ev t2.toNat := by
    rcases hB.clauseJust hJ hPrems hNotConcl with ⟨ft, _, hm, hH⟩ | ⟨ct, _, hm, hNH⟩
    · exact (pureDag_subLitJustifiesEq_holds hB.ctx hm).mp hH
    · exact fun h => hNH ((pureDag_subLitJustifiesEq_holds hB.ctx hm).mpr h)
  have hHyps : CC.hypsHoldK ctx (CC.stream32 ps) := by
    unfold CC.hypsHoldK CC.probEqsStartK; rw [hNE, hNN]
    cases hne : (ps.getD 2 0#32).toNat with
    | zero => trivial
    | succ c =>
      rw [show Nat.add 192 (Nat.mul 128 args.nCcNodes) = 32 * (6 + 4 * args.nCcNodes) by
        change 192 + 128 * args.nCcNodes = _; omega]
      apply cc_eqsLoopLastK_of_all _ ps c (6 + 4 * args.nCcNodes) (by omega)
      intro k hk
      rcases hEqs k (by omega) with ⟨hL, hR, hJ⟩
      rw [hevAll _ hL, hevAll _ hR, justEq hJ]
  rcases hGoal with ⟨hndPos, hDiseqs⟩ | ⟨hndZero, hglLt, hgrLt, hGoalJ⟩
  · have hdHold : CC.diseqsHoldK ctx (CC.stream32 ps) := by
      unfold CC.diseqsHoldK CC.probDiseqsStartK; rw [hND, hNN, hNE]
      cases hnd : (ps.getD 3 0#32).toNat with
      | zero => omega
      | succ c =>
        rw [show Nat.add 192 (Nat.add (Nat.mul 128 args.nCcNodes)
              (Nat.mul 64 (ps.getD 2 0#32).toNat)) =
            32 * (6 + 4 * args.nCcNodes + 2 * (ps.getD 2 0#32).toNat) by
          change 192 + (128 * args.nCcNodes + 64 * (ps.getD 2 0#32).toNat) = _; omega]
        apply cc_diseqsLoopLastK_of_all _ ps c
          (6 + 4 * args.nCcNodes + 2 * (ps.getD 2 0#32).toNat) (by omega)
        intro j hj
        rcases hDiseqs j (by omega) with ⟨hL, hR, hJ⟩
        rw [hevAll _ hL, hevAll _ hR]
        intro hEq
        exact justNe hJ (Option.some.inj (eq_of_heq (Sigma.mk.inj (Option.some.inj hEq)).2))
    exact subCc_diseq_sound ctx hValid hndPos hHyps hdHold
  · have hEqGoal := subCc_eq_sound ctx hValid hndZero hHyps
    unfold CC.denoteGoalLhsK CC.denoteGoalRhsK at hEqGoal
    rw [hGL, hGR, hevAll _ hglLt, hevAll _ hgrLt] at hEqGoal
    exact justNe hGoalJ (Option.some.inj (eq_of_heq (Sigma.mk.inj (Option.some.inj hEqGoal)).2))

/-! ## 5. `LFK1` / `ORD1` (`0x0084`) & `LIA B&B` (`0x0087` `flags = 0`) Soundness -/

private theorem hypsHold_of_forall {α : Type} [IntModule α] [LE α] [LT α]
    (ctx : Linarith.Context α) :
    ∀ {hs : List Linarith.LinHyp}, (∀ h ∈ hs, h.holds ctx) → Linarith.hypsHold ctx hs
  | [], _ => trivial
  | h :: _, hall =>
    ⟨hall h List.mem_cons_self, hypsHold_of_forall ctx fun x hx => hall x (.tail _ hx)⟩

private theorem orderHypsHold_of_forall {α : Type} [LE α] [Ring α]
    (ctx : Linarith.Context α) :
    ∀ {es : List Linarith.OrdEdge},
      (∀ e ∈ es, ctx.get e.u ≤ ctx.get e.v + @Int.cast α Ring.intCast e.k) →
      Linarith.orderHypsHold ctx es
  | [], _ => trivial
  | e :: _, hall =>
    ⟨hall e List.mem_cons_self, orderHypsHold_of_forall ctx fun x hx => hall x (.tail _ hx)⟩

private theorem ordEdge_le_of_lfk_int {x y k : Int}
    (h : (1 : Int) • x + ((-1 : Int) • y + ((-k : Int) • (1 : Int) + (0 : Int))) ≤ 0) :
    x ≤ y + @Int.cast Int Ring.intCast k := by
  change 1 * x + (-1 * y + (-k * 1 + 0)) ≤ 0 at h
  change x ≤ y + k
  omega

private theorem ordEdge_le_of_lfk_real {R : Type} [RealField R] {x y : R} {k : Int}
    (h : (1 : Int) • x + ((-1 : Int) • y + ((-k : Int) • (1 : R) + (0 : R))) ≤ 0) :
    x ≤ y + @Int.cast R Ring.intCast k := by
  let c : R := @Int.cast R Ring.intCast k
  have h1 : (1 : Int) • x = x := IntModule.one_zsmul x
  have h2 : (-1 : Int) • y = -y := by rw [IntModule.neg_zsmul, IntModule.one_zsmul]
  have h3 : (-k : Int) • (1 : R) = -c := by
    rw [Ring.zsmul_eq_intCast_mul, Semiring.mul_one, Ring.intCast_neg]
  rw [h1, h2, h3, AddCommMonoid.add_zero] at h
  have hadd := OrderedAdd.add_le_left h (y + c)
  have hlhs : (x + (-y + -c)) + (y + c) = x := by
    rw [AddCommMonoid.add_assoc,
      show (-y + -c) + (y + c) = (-y + y) + (-c + c) by
        rw [AddCommMonoid.add_assoc, ← AddCommMonoid.add_assoc (-c),
          AddCommMonoid.add_comm (-c) y, AddCommMonoid.add_assoc y,
          ← AddCommMonoid.add_assoc (-y)],
      AddCommGroup.neg_add_cancel, AddCommGroup.neg_add_cancel,
      AddCommMonoid.add_zero, AddCommMonoid.add_zero]
  rw [hlhs, AddCommMonoid.zero_add] at hadd
  exact hadd

private theorem linHypJustified_holds_int {d : DagView} {tm : TheoryModel}
    {ev : Nat → DynVal tm.R tm.U tm.D} {holds : Nat → Prop}
    (hB : SubEvalBundle d tm ev holds) {premTerms : List TermId} {concl : TermId}
    {vmapTids : List UInt32} {h : Linarith.LinHyp}
    (hPrems : ∀ t ∈ premTerms, holds t.toNat) (hNotConcl : ¬ holds concl.toNat)
    (hJ : DagLinHypJustified d premTerms concl 0 vmapTids h) :
    let ival := fun i => (castDynVal? .int (ev i)).getD 0
    let ctx := rarrayOfFn
      (fun v => if v == 0 then (1 : Int) else ival (vmapTids.getD (v - 1) 0).toNat)
      (1 + vmapTids.length)
    h.holds ctx := by
  intro ival ctx
  have hctx0 : ctx.get 0 = 1 := rarrayOfFn_get _ (by omega)
  have hctxV (v : Nat) (hv : v < vmapTids.length) :
      ctx.get (v + 1) = ival (vmapTids.getD v 0).toNat := by
    simpa [ctx] using rarrayOfFn_get
      (fun u => if u == 0 then (1 : Int) else ival (vmapTids.getD (u - 1) 0).toNat)
      (n := 1 + vmapTids.length) (i := v + 1) (by omega)
  rcases hJ with ⟨tc0, htc0, rfl⟩ | hCl
  · unfold Linarith.LinHyp.holds Linarith.denoteTerms
    rw [hctx0]; change tc0 * 1 + 0 < 0; omega
  · have stepAtom {tid : Nat} {neg : Bool}
        (hAt : DagAtomImpliesLinHyp d 0 vmapTids neg tid h)
        (hLit : if neg then ¬ holds tid else holds tid) : h.holds ctx := by
      have h2 := hAt.2; simp only [↓reduceIte] at h2
      rcases h2 ival ctx hB.intHom hctx0 hctxV with
        ⟨curTid, effNeg, nr, hunw, _, hnr, har, hs0, hs1, hopOk, hImp⟩
      have hiff := pureDag_holds_intCmp_iff hB.ctx hnr har hs0 hs1 hopOk
      apply hImp
      rcases hunw with ⟨rfl, rfl⟩ | ⟨inner, hun, _, rfl, rfl⟩
      · cases effNeg <;> simp only [Bool.false_eq_true, ↓reduceIte] at hLit ⊢
        · exact hiff.mp hLit
        · exact fun ha => hLit (hiff.mpr ha)
      · have hnot := (pureDag_unwrapNot_holds hB.ctx hun).2.2.2.2
        cases neg <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true,
          ↓reduceIte] at hLit ⊢
        · exact fun ha => (hnot.mp hLit) (hiff.mpr ha)
        · exact hiff.mp (Classical.not_not.mp fun hn => hLit (hnot.mpr hn))
    rcases hB.clauseJust hCl hPrems hNotConcl with ⟨ft, _, hm, hH⟩ | ⟨ct, _, hm, hNH⟩
    · exact stepAtom hm hH
    · exact stepAtom hm hNH

private theorem linHypJustified_holds_real {d : DagView} {tm : TheoryModel}
    {ev : Nat → DynVal tm.R tm.U tm.D} {holds : Nat → Prop}
    (hB : SubEvalBundle d tm ev holds) {premTerms : List TermId} {concl : TermId}
    {arithSort : Nat} (hasNe0 : arithSort ≠ 0) {vmapTids : List UInt32} {h : Linarith.LinHyp}
    (hPrems : ∀ t ∈ premTerms, holds t.toNat) (hNotConcl : ¬ holds concl.toNat)
    (hJ : DagLinHypJustified d premTerms concl arithSort vmapTids h) :
    letI : RealField tm.R := tm.realField
    let ival := fun i => (castDynVal? .int (ev i)).getD 0
    let rval : Nat → tm.R := fun i => (castDynVal? .real (ev i)).getD 0
    let nodeVal (tid : Nat) : tm.R :=
      if d.nodeSortExt tid == .int then RealField.ofInt (ival tid) else rval tid
    let ctx := rarrayOfFn
      (fun v => if v == 0 then (1 : tm.R) else nodeVal (vmapTids.getD (v - 1) 0).toNat)
      (1 + vmapTids.length)
    h.holds ctx := by
  letI : RealField tm.R := tm.realField
  intro ival rval nodeVal ctx
  have hctx0 : ctx.get 0 = 1 := rarrayOfFn_get _ (by omega)
  have hctxV (v : Nat) (hv : v < vmapTids.length) :
      ctx.get (v + 1) = nodeVal (vmapTids.getD v 0).toNat := by
    simpa [ctx] using rarrayOfFn_get
      (fun u => if u == 0 then (1 : tm.R) else nodeVal (vmapTids.getD (u - 1) 0).toNat)
      (n := 1 + vmapTids.length) (i := v + 1) (by omega)
  rcases hJ with ⟨tc0, htc0, rfl⟩ | hCl
  · dsimp only [Linarith.LinHyp.holds, Linarith.denoteTerms]
    rw [hctx0, AddCommMonoid.add_zero, Ring.zsmul_eq_intCast_mul, Semiring.mul_one]
    change RealField.ofInt (R := tm.R) tc0 < 0
    rw [← RealField.ofInt_zero (R := tm.R)]
    exact RealField.ofInt_lt_iff.mpr htc0
  · have stepAtom {tid : Nat} {neg : Bool}
        (hAt : DagAtomImpliesLinHyp d arithSort vmapTids neg tid h)
        (hLit : if neg then ¬ holds tid else holds tid) : h.holds ctx := by
      have h2 := hAt.2; simp only [hasNe0, ↓reduceIte] at h2
      rcases h2 tm.R ival rval ctx hB.realHom hctx0 hctxV with
        ⟨curTid, effNeg, nr, hunw, _, hnr, har,
          ⟨hs0, hs1, hopOk, hImp⟩ | ⟨hs0, hs1, hopOk, hImp⟩⟩
      · have hiff := pureDag_holds_intCmp_iff hB.ctx hnr har hs0 hs1 hopOk
        apply hImp
        rcases hunw with ⟨rfl, rfl⟩ | ⟨inner, hun, _, rfl, rfl⟩
        · cases effNeg <;> simp only [Bool.false_eq_true, ↓reduceIte] at hLit ⊢
          · exact hiff.mp hLit
          · exact fun ha => hLit (hiff.mpr ha)
        · have hnot := (pureDag_unwrapNot_holds hB.ctx hun).2.2.2.2
          cases neg <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true,
            ↓reduceIte] at hLit ⊢
          · exact fun ha => (hnot.mp hLit) (hiff.mpr ha)
          · exact hiff.mp (Classical.not_not.mp fun hn => hLit (hnot.mpr hn))
      · have hiff := pureDag_holds_realCmp_iff hB.ctx hnr har hs0 hs1 hopOk
        apply hImp
        rcases hunw with ⟨rfl, rfl⟩ | ⟨inner, hun, _, rfl, rfl⟩
        · cases effNeg <;> simp only [Bool.false_eq_true, ↓reduceIte] at hLit ⊢
          · exact hiff.mp hLit
          · exact fun ha => hLit (hiff.mpr ha)
        · have hnot := (pureDag_unwrapNot_holds hB.ctx hun).2.2.2.2
          cases neg <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true,
            ↓reduceIte] at hLit ⊢
          · exact fun ha => (hnot.mp hLit) (hiff.mpr ha)
          · exact hiff.mp (Classical.not_not.mp fun hn => hLit (hnot.mpr hn))
    rcases hB.clauseJust hCl hPrems hNotConcl with ⟨ft, _, hm, hH⟩ | ⟨ct, _, hm, hNH⟩
    · exact stepAtom hm hH
    · exact stepAtom hm hNH

public theorem subBundle_rawSubLfk_sound {d : DagView} {tm : TheoryModel}
    {ev : Nat → DynVal tm.R tm.U tm.D} {holds : Nat → Prop} {modeFlags : BitVec 64}
    (hB : SubEvalBundle d tm ev holds) {step : StepRec} {premTerms : List TermId}
    (hOk : RawSubLfkStepOk modeFlags d.prob d.cert step premTerms)
    (hPrems : ∀ t ∈ premTerms, holds t.toNat) :
    holds step.header.concl.toNat := by
  apply Classical.byContradiction
  intro hNotConcl
  rcases hOk with ⟨_, arithSort, vmapTids, _, _, _, _,
    ⟨_, pws, hs, endOff, hWit, _, hDec, hAll⟩ | ⟨_, _, ws, nEdges, hWit, _, hNe, hEdges⟩⟩
  · by_cases has0 : arithSort = 0
    · subst has0
      exact subLfk_int_sound pws _ hs endOff hWit hDec (hypsHold_of_forall _ fun h hh =>
        linHypJustified_holds_int hB hPrems hNotConcl (hAll h hh))
    · letI : RealField tm.R := tm.realField
      exact subLfk_real_sound (R := tm.R) pws _ hs endOff hWit hDec
        (hypsHold_of_forall _ fun h hh =>
          linHypJustified_holds_real hB has0 hPrems hNotConcl (hAll h hh))
  · by_cases has0 : arithSort = 0
    · subst has0
      let ival := fun i => (castDynVal? .int (ev i)).getD 0
      let lfkCtx := rarrayOfFn
        (fun v => if v == 0 then (1 : Int) else ival (vmapTids.getD (v - 1) 0).toNat)
        (1 + vmapTids.length)
      let ordCtx := rarrayOfFn (fun u => lfkCtx.get (u + 1)) vmapTids.length
      refine subOrd_int_sound ws ordCtx nEdges hWit hNe (orderHypsHold_of_forall _ fun e he => ?_)
      rcases hEdges e he with ⟨huLt, hvLt, hJ⟩
      have hh : (⟨.le, [⟨e.u + 1, 1⟩, ⟨e.v + 1, -1⟩, ⟨0, -e.k⟩]⟩ : Linarith.LinHyp).holds lfkCtx :=
        linHypJustified_holds_int hB hPrems hNotConcl hJ
      dsimp only [Linarith.LinHyp.holds, Linarith.denoteTerms] at hh
      have h0 : lfkCtx.get 0 = 1 := rarrayOfFn_get _ (by omega)
      have hu : ordCtx.get e.u = lfkCtx.get (e.u + 1) := rarrayOfFn_get _ (by omega)
      have hv : ordCtx.get e.v = lfkCtx.get (e.v + 1) := rarrayOfFn_get _ (by omega)
      rw [h0, ← hu, ← hv] at hh
      exact ordEdge_le_of_lfk_int hh
    · letI : RealField tm.R := tm.realField
      let ival := fun i => (castDynVal? .int (ev i)).getD 0
      let rval : Nat → tm.R := fun i => (castDynVal? .real (ev i)).getD 0
      let nodeVal (tid : Nat) : tm.R :=
        if d.nodeSortExt tid == .int then RealField.ofInt (ival tid) else rval tid
      let lfkCtx := rarrayOfFn
        (fun v => if v == 0 then (1 : tm.R) else nodeVal (vmapTids.getD (v - 1) 0).toNat)
        (1 + vmapTids.length)
      let ordCtx := rarrayOfFn (fun u => lfkCtx.get (u + 1)) vmapTids.length
      refine subOrd_real_sound (R := tm.R) ws ordCtx nEdges hWit hNe
        (orderHypsHold_of_forall _ fun e he => ?_)
      rcases hEdges e he with ⟨huLt, hvLt, hJ⟩
      have hh : (⟨.le, [⟨e.u + 1, 1⟩, ⟨e.v + 1, -1⟩, ⟨0, -e.k⟩]⟩ : Linarith.LinHyp).holds lfkCtx :=
        linHypJustified_holds_real hB has0 hPrems hNotConcl hJ
      dsimp only [Linarith.LinHyp.holds, Linarith.denoteTerms] at hh
      have h0 : lfkCtx.get 0 = 1 := rarrayOfFn_get _ (by omega)
      have hu : ordCtx.get e.u = lfkCtx.get (e.u + 1) := rarrayOfFn_get _ (by omega)
      have hv : ordCtx.get e.v = lfkCtx.get (e.v + 1) := rarrayOfFn_get _ (by omega)
      rw [h0, ← hu, ← hv] at hh
      exact ordEdge_le_of_lfk_real hh

public theorem subBundle_rawSubLiaBb_sound {d : DagView} {tm : TheoryModel}
    {ev : Nat → DynVal tm.R tm.U tm.D} {holds : Nat → Prop}
    (hB : SubEvalBundle d tm ev holds) {step : StepRec} {premTerms : List TermId}
    (hOk : RawSubLiaBbStepOk d.prob d.cert step premTerms)
    (hPrems : ∀ t ∈ premTerms, holds t.toNat) :
    holds step.header.concl.toNat := by
  apply Classical.byContradiction
  intro hNotConcl
  let ival : Nat → Int := fun i => (castDynVal? .int (ev i)).getD 0
  let pathOk (path : List (Nat × Int × Bool)) : Prop :=
    ∀ p ∈ path, if p.2.2 then p.2.1 ≤ ival p.1 else ival p.1 ≤ p.2.1
  suffices ∀ {path : List (Nat × Int × Bool)},
      RawBbSubtreeOk d premTerms step.header.concl path → pathOk path → False from
    this hOk.2.2 (fun _ hm => by cases hm)
  intro path hTree
  induction hTree with
  | leaf path vmapTids pws hs endOff _ hWit _ hDec hHyps =>
    intro hPath
    let ctx := rarrayOfFn
      (fun v => if v == 0 then (1 : Int) else ival (vmapTids.getD (v - 1) 0).toNat)
      (1 + vmapTids.length)
    refine subLfk_int_sound pws ctx hs endOff hWit hDec (hypsHold_of_forall ctx fun h hh => ?_)
    rcases hHyps h hh with hJ | ⟨vIdx, varC, cstC, hv1, hvLe, hForm, hBound⟩
    · exact linHypJustified_holds_int hB hPrems hNotConcl hJ
    · have h0 : ctx.get 0 = 1 := rarrayOfFn_get _ (by omega)
      have hv : ctx.get vIdx = ival (vmapTids.getD (vIdx - 1) 0).toNat := by
        have h1 := rarrayOfFn_get
          (fun v => if v == 0 then (1 : Int) else ival (vmapTids.getD (v - 1) 0).toNat)
          (n := 1 + vmapTids.length) (i := vIdx) (by omega)
        have hne : (vIdx == 0) = false := beq_false_of_ne (by omega)
        simpa [ctx, hne] using h1
      have int_zsmul (a b : Int) : a • b = a * b := rfl
      rcases hBound with ⟨rfl, hMem⟩ | ⟨rfl, hMem⟩
      · have hle : ival (vmapTids.getD (vIdx - 1) 0).toNat ≤ -cstC := by
          simpa using hPath _ hMem
        rcases hForm with rfl | rfl <;> {
          dsimp only [Linarith.LinHyp.holds, Linarith.denoteTerms]
          rw [hv, h0]; simp only [int_zsmul]; omega }
      · have hge : cstC ≤ ival (vmapTids.getD (vIdx - 1) 0).toNat := by
          simpa using hPath _ hMem
        rcases hForm with rfl | rfl <;> {
          dsimp only [Linarith.LinHyp.holds, Linarith.denoteTerms]
          rw [hv, h0]; simp only [int_zsmul]; omega }
  | split path varTid kval _ _ _ _ ihL ihR =>
    intro hPath
    rcases int_split_complete (ival varTid) kval with hle | hge
    · refine ihL fun p hp => ?_
      rcases List.mem_append.mp hp with hp0 | hp1
      · exact hPath p hp0
      · simp only [List.mem_singleton] at hp1; subst hp1; exact hle
    · refine ihR fun p hp => ?_
      rcases List.mem_append.mp hp with hp0 | hp1
      · exact hPath p hp0
      · simp only [List.mem_singleton] at hp1; subst hp1; exact hge

/-! ## 6. `LIA1` `Cutsat` (`0x0087` `flags = 1`) & `StepOp.subArt` (`0x0088`) -/

public theorem subBundle_rawSubLiaCutsat_sound {d : DagView} {tm : TheoryModel}
    {ev : Nat → DynVal tm.R tm.U tm.D} {holds : Nat → Prop} {modeFlags : BitVec 64}
    (hB : SubEvalBundle d tm ev holds) {step : StepRec} {premTerms : List TermId}
    (hOk : RawSubLiaCutsatStepOk modeFlags d.prob d.cert step premTerms)
    (hPrems : ∀ t ∈ premTerms, holds t.toNat) :
    holds step.header.concl.toNat := by
  apply Classical.byContradiction
  intro hNotConcl
  rcases hOk with ⟨_, _, _, _, nVars, hyps, vmapTids, _, hvLen, _, _, hUnsat, hJustAll⟩
  let ival := fun i => (castDynVal? .int (ev i)).getD 0
  let ctx : Int.Internal.Linear.Context :=
    rarrayOfFn (fun v => ival (vmapTids.getD v 0).toNat) nVars
  have hctxV (v : Nat) (hv : v < vmapTids.length) :
      ctx.get v = ival (vmapTids.getD v 0).toNat :=
    rarrayOfFn_get _ (by omega)
  refine hUnsat ctx fun h hh => ?_
  have stepAtom {tid : Nat} {neg : Bool}
      (hAt : DagAtomImpliesCutsatHyp d vmapTids neg tid h)
      (hLit : if neg then ¬ holds tid else holds tid) : h.holds ctx := by
    rcases hAt.2 ival ctx hB.intHom hctxV with
      ⟨curTid, effNeg, nr, hunw, _, hnr, har, hs0, hs1, hopOk, hImp⟩
    have hiff := pureDag_holds_intCmp_iff hB.ctx hnr har hs0 hs1 hopOk
    apply hImp
    rcases hunw with ⟨rfl, rfl⟩ | ⟨inner, hun, _, rfl, rfl⟩
    · cases effNeg <;> simp only [Bool.false_eq_true, ↓reduceIte] at hLit ⊢
      · exact hiff.mp hLit
      · exact fun ha => hLit (hiff.mpr ha)
    · have hnot := (pureDag_unwrapNot_holds hB.ctx hun).2.2.2.2
      cases neg <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte] at hLit ⊢
      · exact fun ha => (hnot.mp hLit) (hiff.mpr ha)
      · exact hiff.mp (Classical.not_not.mp fun hn => hLit (hnot.mpr hn))
  rcases hB.clauseJust (hJustAll h hh) hPrems hNotConcl with ⟨ft, _, hm, hH⟩ | ⟨ct, _, hm, hNH⟩
  · exact stepAtom hm hH
  · exact stepAtom hm hNH


/-! ## 7. `ArtDagHom` Derivation from `SubEvalBundle` & `subBundle_rawSubArt_sound` -/

private theorem resolveSortRec?_bv_bounds {acc : Array SmtSort} {r : SortRec} {w : Nat}
    (h : (resolveSortRec? acc r).getD .bool = .bv w) : 0 < w ∧ w < 2 ^ 28 := by
  unfold resolveSortRec? at h
  by_cases hne : (r.self.toNat != acc.size) = true
  · simp [hne] at h
  simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
  cases hk : r.kind <;> rw [hk] at h <;> dsimp only at h
  · split at h <;> cases h
  · split at h <;> cases h
  · split at h <;> cases h
  · by_cases hc : (1 ≤ r.a.toNat && r.a.toNat < maxBvWidth && r.b == 0) = true
    · simp only [hc, ↓reduceIte, Option.getD_some, SmtSort.bv.injEq] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      have hlt : r.a.toNat < 2 ^ 28 := hc.1.2; exact ⟨by omega, by omega⟩
    · simp [hc] at h
  · by_cases h1 : r.a.toNat < acc.size
    · by_cases h2 : r.b.toNat < acc.size <;> simp [h1, h2] at h
    · simp [h1] at h
  · split at h <;> cases h
  · by_cases h1 : r.a.toNat < acc.size
    · simp only [h1, ↓reduceDIte] at h; split at h <;> cases h
    · simp [h1] at h
  · split at h <;> cases h
  · cases h
  · cases h

private theorem resolveSortRecMode_full_bv_bounds {acc : Array SmtSort} {r : SortRec} {w : Nat}
    (h : (resolveSortRecMode? .fullDtQuant acc r).getD .bool = .bv w) : 0 < w ∧ w < 2 ^ 28 := by
  unfold resolveSortRecMode? at h
  by_cases hne : (r.self.toNat != acc.size) = true
  · simp [hne] at h
  simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
  cases hk : r.kind
  case dt => rw [hk] at h; dsimp only at h; split at h <;> cases h
  all_goals (rw [hk] at h; dsimp only at h; exact resolveSortRec?_bv_bounds h)

private theorem resolveSortsTotalMode_full_bv_bounds (rs : List SortRec) :
    ∀ (acc : Array SmtSort),
      (∀ i (hi : i < acc.size), ∀ w', acc[i] = .bv w' → 0 < w' ∧ w' < 2 ^ 28) →
      ∀ i (hi : i < (resolveSortsTotalMode .fullDtQuant rs acc).size), ∀ w,
        (resolveSortsTotalMode .fullDtQuant rs acc)[i] = .bv w → 0 < w ∧ w < 2 ^ 28
  | acc, hacc, i, hi, w, hs => by
    cases rs with
    | nil => exact hacc i hi w hs
    | cons r rest =>
      refine resolveSortsTotalMode_full_bv_bounds rest
        (acc.push ((resolveSortRecMode? .fullDtQuant acc r).getD .bool)) (fun j hj w' hjs => ?_)
        i hi w hs
      rw [Array.size_push] at hj
      by_cases hlt : j < acc.size
      · rw [Array.getElem_push_lt hlt] at hjs; exact hacc j hlt w' hjs
      · have heq : j = acc.size := by omega
        subst heq; rw [Array.getElem_push_eq] at hjs; exact resolveSortRecMode_full_bv_bounds hjs

public theorem dag_nodeSortExt_bv_bounds (d : DagView) {i w : Nat}
    (hs : d.nodeSortExt i = .bv w) : 0 < w ∧ w < 2 ^ 28 := by
  unfold DagView.nodeSortExt at hs
  cases hnr : d.nodeRec? i with
  | none => simp [hnr] at hs
  | some nr =>
    simp only [hnr, DagView.sortOfExt] at hs
    by_cases hlt : nr.sortId.toNat < d.resolvedSortsExt.size
    · rw [Array.getElem?_eq_getElem hlt, Option.getD_some] at hs
      exact resolveSortsTotalMode_full_bv_bounds d.cert.sortsX.toList d.prob.resolvedSortsExt
        (resolveSortsTotalMode_full_bv_bounds d.prob.sorts.toList #[]
          (fun _ h0 => absurd h0 (Nat.not_lt_zero _))) nr.sortId.toNat hlt w hs
    · rw [Array.getElem?_eq_none (Nat.le_of_not_lt hlt)] at hs; cases hs

private theorem peelIteSome {α : Type} {P : Prop} [Decidable P] {v : α} {rest : Option α}
    {res : α} (h : (if P then some v else rest) = some res) :
    (P ∧ v = res) ∨ (¬ P ∧ rest = some res) := by
  by_cases hp : P
  · rw [ite_eq_left hp] at h; exact Or.inl ⟨hp, Option.some.inj h⟩
  · rw [ite_eq_right hp] at h; exact Or.inr ⟨hp, h⟩

private theorem smtIte_eq_decide {α : Type} (c : Prop) (t e : α) :
    Core.smtIte c t e = (if @decide c (Classical.propDecidable _) then t else e) := by
  dsimp only [Core.smtIte]; cases Classical.propDecidable c <;> rfl

section ArtHom
variable {d : DagView} {tm : TheoryModel} {ev : Nat → DynVal tm.R tm.U tm.D} {holds : Nat → Prop}

private theorem in2_spec_nat (hB : SubEvalBundle d tm ev holds) {i : Nat} (hi : i < d.nNodes)
    {nr : NodeRec} {op : NodeOp} (hr : d.nodeRec? i = some nr) (har : nr.ar = .inline2)
    (hop : NodeOp.ofUInt16? nr.op = some op) (hnotT : op ≠ .dtTester) :
    nr.a0.toNat < i ∧ nr.a1.toNat < i ∧ ∃ pref : Array ValidNodeInfo, pref.size = i ∧
      (∀ c (hc : c < pref.size), pref[c].sort = d.nodeSortExt c ∧ pref[c].natLit? = d.natLitAt? c) ∧
      checkOpTypingB pref op [nr.a0.toNat, nr.a1.toNat] (d.nodeSortExt i) = true := by
  rcases hB.nodeValidNat i hi nr hr
    (fun ⟨_, hc⟩ => hnotT (Option.some.inj (hop.symm.trans (by rw [hc]; rfl))))
    (fun h => by cases h.1.symm.trans har) (by rw [har]; decide) (by rw [har]; decide) with
    ⟨_, locSorts, _, pref, hpsz, hprefSN, hlocS, hvn⟩
  unfold validateNodeRec? at hvn
  by_cases hs : nr.sortId.toNat < locSorts.size; rotate_left; · simp [hs] at hvn
  simp only [hs, ↓reduceDIte, hop, har, Bind.bind, Option.bind] at hvn
  by_cases hbad : (isNonOpNodeTag op || isBinderNodeOp op ||
      decide (nr.a0.toNat ≥ pref.size) || decide (nr.a1.toNat ≥ pref.size)) = true
  · simp [hbad] at hvn
  simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hvn
  simp only [Bool.or_eq_true, decide_eq_true_eq, _root_.not_or] at hbad; rw [hlocS hs] at hvn
  by_cases hty : checkOpTypingB pref op [nr.a0.toNat, nr.a1.toNat] (d.nodeSortExt i) = true
  · exact ⟨by omega, by omega, pref, hpsz, hprefSN, hty⟩
  · simp [hty] at hvn

private theorem pooled_spec_nat (hB : SubEvalBundle d tm ev holds) {i : Nat} (hi : i < d.nNodes)
    {nr : NodeRec} {op : NodeOp} (hr : d.nodeRec? i = some nr) (har : nr.ar = .pooled)
    (hop : NodeOp.ofUInt16? nr.op = some op) (hnotU : op ≠ .dtUpdater)
    (hnb : isBinderNodeOp op = false) :
    3 ≤ nr.a1.toNat ∧ nr.a0.toNat + nr.a1.toNat ≤ (d.poolForNode i).size ∧
    ∃ (pref : Array ValidNodeInfo) (cs : List Nat), pref.size = i ∧
      (∀ c (hc : c < pref.size), pref[c].sort = d.nodeSortExt c ∧ pref[c].natLit? = d.natLitAt? c) ∧
      extractPoolChildren? (d.poolForNode i) i nr.a0.toNat nr.a1.toNat = some cs ∧
      checkOpTypingB pref op cs (d.nodeSortExt i) = true := by
  rcases hB.nodeValidNat i hi nr hr (fun h => by cases h.1.symm.trans har)
    (fun ⟨_, hc⟩ => hnotU (Option.some.inj (hop.symm.trans (by rw [hc]; rfl))))
    (by rw [har]; decide) (by rw [har]; decide) with
    ⟨_, locSorts, _, pref, hpsz, hprefSN, hlocS, hvn⟩
  unfold validateNodeRec? at hvn
  by_cases hs : nr.sortId.toNat < locSorts.size; rotate_left; · simp [hs] at hvn
  simp only [hs, ↓reduceDIte, hop, har, hnb, Bool.false_eq_true, ↓reduceIte,
    Bind.bind, Option.bind] at hvn
  by_cases hbad : (isNonOpNodeTag op || !decide (nr.a1.toNat ≥ 3) ||
      decide (nr.a0.toNat + nr.a1.toNat > (d.poolForNode i).size)) = true
  · simp [hbad] at hvn
  simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hvn
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq,
    _root_.not_or] at hbad
  cases hex : extractPoolChildren? (d.poolForNode i) pref.size nr.a0.toNat nr.a1.toNat with
  | none => simp [hex] at hvn
  | some cs =>
    simp only [hex] at hvn; rw [hlocS hs] at hvn; rw [hpsz] at hex
    by_cases hty : checkOpTypingB pref op cs (d.nodeSortExt i) = true
    · exact ⟨by omega, by omega, pref, cs, hpsz, hprefSN, hex, hty⟩
    · simp [hty] at hvn

private theorem artDagHom_in2Bv (hB : SubEvalBundle d tm ev holds) {i : Nat} (hi : i < d.nNodes)
    {nr : NodeRec} {w : Nat} {res : BitVec w} (hnr : d.nodeRec? i = some nr)
    (har : nr.ar = .inline2) (hsI : d.nodeSortExt i = .bv w)
    (heval : evalArtBvBinOp? nr.op ((castDynVal? (.bv w) (ev nr.a0.toNat)).getD 0#w)
      ((castDynVal? (.bv w) (ev nr.a1.toNat)).getD 0#w) = some res) :
    let bval := fun (w' : Nat) (k : Nat) => (castDynVal? (.bv w') (ev k)).getD 0#w'
    nr.a0.toNat < i ∧ nr.a1.toNat < i ∧
    d.nodeSortExt nr.a0.toNat = .bv w ∧ d.nodeSortExt nr.a1.toNat = .bv w ∧ bval w i = res := by
  intro bval
  have stepOp {op : NodeOp} {out : BitVec w}
      (hopB : (nr.op == op.toUInt16) = true) (hnT : op ≠ .dtTester)
      (hni : isIndexedPureOp op = false) (hres : out = res)
      (htyOp : ∀ (pref : Array ValidNodeInfo) (hc0 : nr.a0.toNat < pref.size)
        (hc1 : nr.a1.toNat < pref.size),
        checkOpTypingB pref op [nr.a0.toNat, nr.a1.toNat] (.bv w) = true →
        pref[nr.a0.toNat].sort = .bv w ∧ pref[nr.a1.toNat].sort = .bv w)
      (hevOp : evalTheoryOp? tm op (.bv w)
        [⟨.bv w, bval w nr.a0.toNat⟩, ⟨.bv w, bval w nr.a1.toNat⟩] = some ⟨.bv w, out⟩) :
      nr.a0.toNat < i ∧ nr.a1.toNat < i ∧
      d.nodeSortExt nr.a0.toNat = .bv w ∧ d.nodeSortExt nr.a1.toNat = .bv w ∧ bval w i = res := by
    have hopS : NodeOp.ofUInt16? nr.op = some op := by
      rw [beq_iff_eq.mp hopB]; exact NodeOp.ofUInt16?_toUInt16 op
    rcases pureDag_in2_spec hB.ctx hi hnr har hopS hnT with ⟨hc0, hc1, pref, _, hprefS, hty⟩
    have hc0P : nr.a0.toNat < pref.size := by omega
    have hc1P : nr.a1.toNat < pref.size := by omega
    rw [hsI] at hty; rcases htyOp pref hc0P hc1P hty with ⟨hs0P, hs1P⟩
    have hs0 := (hprefS _ hc0P).symm.trans hs0P; have hs1 := (hprefS _ hc1P).symm.trans hs1P
    have hev := hB.ctx.in2Eq i hi nr op _ hnr har hopS hnT hni hc0 hc1
      (by rw [pureDag_ev_typed hB.ctx (Nat.lt_trans hc0 hi) hs0 0#w,
              pureDag_ev_typed hB.ctx (Nat.lt_trans hc1 hi) hs1 0#w, hsI]; exact hevOp)
    exact ⟨hc0, hc1, hs0, hs1,
      by dsimp only [bval]; rw [hev, castDynVal?_self, Option.getD_some, hres]⟩
  have htyNary {op : NodeOp}
      (h : op ∈ ([.bvand, .bvor, .bvxor, .bvadd, .bvmul] : List NodeOp))
      (pref : Array ValidNodeInfo) (hc0 : nr.a0.toNat < pref.size) (hc1 : nr.a1.toNat < pref.size)
      (hty : checkOpTypingB pref op [nr.a0.toNat, nr.a1.toNat] (.bv w) = true) :
      pref[nr.a0.toNat].sort = .bv w ∧ pref[nr.a1.toNat].sort = .bv w := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> {
      dsimp only [checkOpTypingB] at hty
      simp only [List.map_cons, List.map_nil, hc0, hc1, ↓reduceDIte] at hty
      cases hs0P : pref[nr.a0.toNat].sort with
      | bv w0 =>
        rw [hs0P] at hty
        simp only [allEqSort, Bool.and_eq_true, beq_iff_eq, SmtSort.bv.injEq] at hty
        exact ⟨congrArg SmtSort.bv hty.2.symm, hty.1.1.trans (congrArg SmtSort.bv hty.2.symm)⟩
      | _ => rw [hs0P] at hty; cases hty }
  have htyBin {op : NodeOp}
      (h : op ∈ ([.bvnand, .bvnor, .bvxnor, .bvsub, .bvudiv, .bvurem, .bvsdiv, .bvsrem, .bvsmod,
        .bvshl, .bvlshr, .bvashr] : List NodeOp))
      (pref : Array ValidNodeInfo) (hc0 : nr.a0.toNat < pref.size) (hc1 : nr.a1.toNat < pref.size)
      (hty : checkOpTypingB pref op [nr.a0.toNat, nr.a1.toNat] (.bv w) = true) :
      pref[nr.a0.toNat].sort = .bv w ∧ pref[nr.a1.toNat].sort = .bv w := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> {
      dsimp only [checkOpTypingB] at hty
      simp only [List.map_cons, List.map_nil, hc0, hc1, ↓reduceDIte] at hty
      cases hs0P : pref[nr.a0.toNat].sort with
      | bv w0 =>
        cases hs1P : pref[nr.a1.toNat].sort with
        | bv w1 =>
          rw [hs0P, hs1P] at hty
          simp only [Bool.and_eq_true, beq_iff_eq, SmtSort.bv.injEq] at hty
          exact ⟨congrArg SmtSort.bv hty.2.symm, congrArg SmtSort.bv (hty.1.symm.trans hty.2.symm)⟩
        | _ => rw [hs0P, hs1P] at hty; cases hty
      | _ => rw [hs0P] at hty; cases hty }
  unfold evalArtBvBinOp? at heval
  repeat (
    rcases peelIteSome heval with ⟨h, hres⟩ | ⟨_, heval⟩
    · first
      | exact stepOp h (by decide) rfl hres (htyNary (by simp))
          (by dsimp only [evalTheoryOp?]
              simp only [castDynList?, castDynVal?_self, Bind.bind, Option.bind]
              unfold foldLeft1; unfold foldLeft1; rfl)
      | exact stepOp h (by decide) rfl hres (htyBin (by simp))
          (by dsimp only [evalTheoryOp?]; simp only [castDynVal?_self]; rfl))
  cases heval

private theorem artDagHom_in2BoolCmp (hB : SubEvalBundle d tm ev holds) {i : Nat}
    (hi : i < d.nNodes) {nr : NodeRec} (hnr : d.nodeRec? i = some nr) (har : nr.ar = .inline2) :
    let bval := fun (w : Nat) (k : Nat) => (castDynVal? (.bv w) (ev k)).getD 0#w
    let ival := fun (k : Nat) => (castDynVal? .int (ev k)).getD 0
    (nr.op = NodeOp.and.toUInt16 → nr.a0.toNat < i ∧ nr.a1.toNat < i ∧
      d.nodeSortExt nr.a0.toNat = .bool ∧ d.nodeSortExt nr.a1.toNat = .bool ∧
      (holds i ↔ (holds nr.a0.toNat ∧ holds nr.a1.toNat))) ∧
    (nr.op = NodeOp.or.toUInt16 → nr.a0.toNat < i ∧ nr.a1.toNat < i ∧
      d.nodeSortExt nr.a0.toNat = .bool ∧ d.nodeSortExt nr.a1.toNat = .bool ∧
      (holds i ↔ (holds nr.a0.toNat ∨ holds nr.a1.toNat))) ∧
    (nr.op = NodeOp.xor.toUInt16 → nr.a0.toNat < i ∧ nr.a1.toNat < i ∧
      d.nodeSortExt nr.a0.toNat = .bool ∧ d.nodeSortExt nr.a1.toNat = .bool ∧
      (holds i ↔ Core.smtXor (holds nr.a0.toNat) (holds nr.a1.toNat))) ∧
    (nr.op = NodeOp.implies.toUInt16 → nr.a0.toNat < i ∧ nr.a1.toNat < i ∧
      d.nodeSortExt nr.a0.toNat = .bool ∧ d.nodeSortExt nr.a1.toNat = .bool ∧
      (holds i ↔ (holds nr.a0.toNat → holds nr.a1.toNat))) ∧
    (nr.op = NodeOp.eq.toUInt16 → nr.a0.toNat < i ∧ nr.a1.toNat < i ∧
      d.nodeSortExt nr.a0.toNat = d.nodeSortExt nr.a1.toNat ∧
      (d.nodeSortExt nr.a0.toNat = .int → (holds i ↔ ival nr.a0.toNat = ival nr.a1.toNat)) ∧
      (d.nodeSortExt nr.a0.toNat = .bool → (holds i ↔ (holds nr.a0.toNat ↔ holds nr.a1.toNat))) ∧
      (∀ w, d.nodeSortExt nr.a0.toNat = .bv w →
        (holds i ↔ bval w nr.a0.toNat = bval w nr.a1.toNat))) ∧
    (nr.op = NodeOp.distinct.toUInt16 → nr.a0.toNat < i ∧ nr.a1.toNat < i ∧
      d.nodeSortExt nr.a0.toNat = d.nodeSortExt nr.a1.toNat ∧
      (d.nodeSortExt nr.a0.toNat = .bool →
        (holds i ↔ ¬ (holds nr.a0.toNat ↔ holds nr.a1.toNat))) ∧
      (∀ w, d.nodeSortExt nr.a0.toNat = .bv w →
        (holds i ↔ bval w nr.a0.toNat ≠ bval w nr.a1.toNat))) ∧
    (IsIntCmpOp nr.op → nr.op ≠ NodeOp.eq.toUInt16 →
      nr.a0.toNat < i ∧ nr.a1.toNat < i ∧
      d.nodeSortExt nr.a0.toNat = .int ∧ d.nodeSortExt nr.a1.toNat = .int ∧
      (nr.op = NodeOp.intLe.toUInt16 → (holds i ↔ ival nr.a0.toNat ≤ ival nr.a1.toNat)) ∧
      (nr.op = NodeOp.intLt.toUInt16 → (holds i ↔ ival nr.a0.toNat < ival nr.a1.toNat)) ∧
      (nr.op = NodeOp.intGe.toUInt16 → (holds i ↔ ival nr.a1.toNat ≤ ival nr.a0.toNat)) ∧
      (nr.op = NodeOp.intGt.toUInt16 → (holds i ↔ ival nr.a1.toNat < ival nr.a0.toNat))) ∧
    (∀ P : Prop,
      (∃ w > 0, d.nodeSortExt nr.a0.toNat = .bv w ∧
        evalArtBvPredOp? nr.op (bval w nr.a0.toNat) (bval w nr.a1.toNat) = some P) →
      nr.a0.toNat < i ∧ nr.a1.toNat < i ∧ d.nodeSortExt nr.a0.toNat = d.nodeSortExt nr.a1.toNat ∧
      (holds i ↔ P)) ∧
    ((0x005C ≤ nr.op.toNat ∧ nr.op.toNat ≤ 0x006A) →
      ∃ w > 0, nr.a0.toNat < i ∧ nr.a1.toNat < i ∧
        d.nodeSortExt nr.a0.toNat = .bv w ∧ d.nodeSortExt nr.a1.toNat = .bv w) := by
  intro bval ival
  have bvPredTyping {op : NodeOp}
      (h : op ∈ ([.bvult, .bvule, .bvugt, .bvuge, .bvslt, .bvsle, .bvsgt, .bvsge,
        .bvuaddo, .bvsaddo, .bvumulo, .bvsmulo, .bvusubo, .bvssubo, .bvsdivo] : List NodeOp))
      (hop : nr.op = op.toUInt16) :
      ∃ w > 0, nr.a0.toNat < i ∧ nr.a1.toNat < i ∧
        d.nodeSortExt nr.a0.toNat = .bv w ∧ d.nodeSortExt nr.a1.toNat = .bv w := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    have hopS : NodeOp.ofUInt16? nr.op = some op := by rw [hop]; exact NodeOp.ofUInt16?_toUInt16 op
    have hnT : op ≠ .dtTester := by
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl <;> decide
    rcases pureDag_in2_spec hB.ctx hi hnr har hopS hnT with ⟨hc0, hc1, pref, _, hprefS, hty⟩
    have hc0P : nr.a0.toNat < pref.size := by omega
    have hc1P : nr.a1.toNat < pref.size := by omega
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl <;> {
      dsimp only [checkOpTypingB] at hty
      simp only [List.map_cons, List.map_nil, hc0P, hc1P, ↓reduceDIte] at hty
      cases hs0P : pref[nr.a0.toNat].sort with
      | bv w0 =>
        cases hs1P : pref[nr.a1.toNat].sort with
        | bv w1 =>
          rw [hs0P, hs1P] at hty; simp only [Bool.and_eq_true, beq_iff_eq] at hty
          have hs0 := (hprefS _ hc0P).symm.trans hs0P
          exact ⟨w0, (dag_nodeSortExt_bv_bounds d hs0).1, hc0, hc1, hs0,
            (hprefS _ hc1P).symm.trans (hs1P.trans (congrArg SmtSort.bv hty.1.symm))⟩
        | _ => rw [hs0P, hs1P] at hty; cases hty
      | _ => rw [hs0P] at hty; cases hty }
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hop
    rcases pureDag_in2_spec hB.ctx hi hnr har (by rw [hop]; rfl : _ = some .and) (by decide) with
      ⟨hc0, hc1, _, _, _, _⟩
    have hb := pureDag_holds_binBool hB.ctx (Or.inl ⟨rfl, rfl⟩) hnr har hop
    exact ⟨hc0, hc1, hb.2.2.2.2.1, hb.2.2.2.2.2.1, hb.2.2.2.2.2.2⟩
  · intro hop
    rcases pureDag_in2_spec hB.ctx hi hnr har (by rw [hop]; rfl : _ = some .or) (by decide) with
      ⟨hc0, hc1, _, _, _, _⟩
    have hb := pureDag_holds_binBool hB.ctx (Or.inr (Or.inl ⟨rfl, rfl⟩)) hnr har hop
    exact ⟨hc0, hc1, hb.2.2.2.2.1, hb.2.2.2.2.2.1, hb.2.2.2.2.2.2⟩
  · intro hop
    rcases pureDag_in2_spec hB.ctx hi hnr har (by rw [hop]; rfl : _ = some .xor) (by decide) with
      ⟨hc0, hc1, _, _, _, _⟩
    have hb := pureDag_holds_binBool hB.ctx (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))) hnr har hop
    exact ⟨hc0, hc1, hb.2.2.2.2.1, hb.2.2.2.2.2.1, hb.2.2.2.2.2.2⟩
  · intro hop
    rcases pureDag_in2_spec hB.ctx hi hnr har (by rw [hop]; rfl : _ = some .implies)
      (by decide) with ⟨hc0, hc1, _, _, _, _⟩
    have hb := pureDag_holds_binBool hB.ctx (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) hnr har hop
    exact ⟨hc0, hc1, hb.2.2.2.2.1, hb.2.2.2.2.2.1, hb.2.2.2.2.2.2⟩
  · intro hop
    rcases pureDag_holds_eq_any hB.ctx hnr har hop with ⟨hc0, hc1, hsEq, hiff⟩
    have ha0Lt := Nat.lt_trans hc0 hi; have ha1Lt := Nat.lt_trans hc1 hi
    refine ⟨hc0, hc1, hsEq, fun hs0 => hiff.trans
      (pureDag_ev_eq_typed_iff hB.ctx ha0Lt ha1Lt hs0 (hsEq.symm.trans hs0) 0),
      fun hs0 => (pureDag_holds_eq_bool hB.ctx hnr har hop hs0).trans
        ⟨fun h => h ▸ Iff.rfl, propext⟩,
      fun w hs0 => hiff.trans
        (pureDag_ev_eq_typed_iff hB.ctx ha0Lt ha1Lt hs0 (hsEq.symm.trans hs0) 0#w)⟩
  · intro hop
    rcases pureDag_holds_distinct_any hB.ctx hnr har hop with ⟨hc0, hc1, hsEq, hiff⟩
    have ha0Lt := Nat.lt_trans hc0 hi; have ha1Lt := Nat.lt_trans hc1 hi
    refine ⟨hc0, hc1, hsEq, fun hs0 => ?_, fun w hs0 => hiff.trans (not_congr
      (pureDag_ev_eq_typed_iff hB.ctx ha0Lt ha1Lt hs0 (hsEq.symm.trans hs0) 0#w))⟩
    rw [pureDag_ev_bool hB.ctx ha0Lt hs0,
        pureDag_ev_bool hB.ctx ha1Lt (hsEq.symm.trans hs0)] at hiff
    exact hiff.trans ⟨fun hne hI => hne (congrArg (Sigma.mk SmtSort.bool) (propext hI)),
      fun hne hE => hne (eq_of_heq (Sigma.mk.inj hE).2 ▸ Iff.rfl)⟩
  · intro hcmp hneEq
    have hint {op : NodeOp} (hdom : op = .intLe ∨ op = .intLt ∨ op = .intGe ∨ op = .intGt)
        (hop : nr.op = op.toUInt16) :
        nr.a0.toNat < i ∧ nr.a1.toNat < i ∧
        d.nodeSortExt nr.a0.toNat = .int ∧ d.nodeSortExt nr.a1.toNat = .int := by
      have hopS : NodeOp.ofUInt16? nr.op = some op := by
        rw [hop]; exact NodeOp.ofUInt16?_toUInt16 op
      have hnT : op ≠ .dtTester := by rcases hdom with rfl | rfl | rfl | rfl <;> decide
      rcases pureDag_in2_spec hB.ctx hi hnr har hopS hnT with ⟨hc0, hc1, pref, _, hprefS, hty⟩
      have hc0P : nr.a0.toNat < pref.size := by omega
      have hc1P : nr.a1.toNat < pref.size := by omega
      rcases hdom with rfl | rfl | rfl | rfl <;> {
        dsimp only [checkOpTypingB] at hty
        simp only [List.map_cons, List.map_nil, hc0P, hc1P, ↓reduceDIte,
          Bool.and_eq_true, beq_iff_eq, List.cons.injEq, and_true] at hty
        exact ⟨hc0, hc1, (hprefS _ hc0P).symm.trans hty.1.1, (hprefS _ hc1P).symm.trans hty.1.2⟩ }
    have ⟨hc0, hc1, hs0, hs1⟩ : nr.a0.toNat < i ∧ nr.a1.toNat < i ∧
        d.nodeSortExt nr.a0.toNat = .int ∧ d.nodeSortExt nr.a1.toNat = .int := by
      rcases hcmp with h | h | h | h | h
      · exact hint (Or.inl rfl) h
      · exact hint (Or.inr (Or.inl rfl)) h
      · exact hint (Or.inr (Or.inr (Or.inl rfl))) h
      · exact hint (Or.inr (Or.inr (Or.inr rfl))) h
      · exact (hneEq h).elim
    have hiff := pureDag_holds_intCmp_iff hB.ctx hnr har hs0 hs1 hcmp
    have hltNe : (NodeOp.intLt.toUInt16 = NodeOp.intLe.toUInt16) ↔ False := by decide
    have hgeNe1 : (NodeOp.intGe.toUInt16 = NodeOp.intLe.toUInt16) ↔ False := by decide
    have hgeNe2 : (NodeOp.intGe.toUInt16 = NodeOp.intLt.toUInt16) ↔ False := by decide
    have hgtNe1 : (NodeOp.intGt.toUInt16 = NodeOp.intLe.toUInt16) ↔ False := by decide
    have hgtNe2 : (NodeOp.intGt.toUInt16 = NodeOp.intLt.toUInt16) ↔ False := by decide
    have hgtNe3 : (NodeOp.intGt.toUInt16 = NodeOp.intGe.toUInt16) ↔ False := by decide
    exact ⟨hc0, hc1, hs0, hs1, fun h => by simpa [h] using hiff,
      fun h => by rw [h] at hiff; simpa [hltNe] using hiff,
      fun h => by rw [h] at hiff; simpa [hgeNe1, hgeNe2] using hiff,
      fun h => by rw [h] at hiff; simpa [hgtNe1, hgtNe2, hgtNe3] using hiff⟩
  · intro P ⟨w, _, hs0, heval⟩
    have stepPred {op : NodeOp} {Q : Prop}
        (hdom : op ∈ ([.bvult, .bvule, .bvugt, .bvuge, .bvslt, .bvsle, .bvsgt, .bvsge,
          .bvuaddo, .bvsaddo, .bvumulo, .bvsmulo, .bvusubo, .bvssubo, .bvsdivo] : List NodeOp))
        (hopB : (nr.op == op.toUInt16) = true) (hnT : op ≠ .dtTester)
        (hni : isIndexedPureOp op = false) (hP : Q = P)
        (hevOp : evalTheoryOp? tm op (d.nodeSortExt i)
          [⟨.bv w, bval w nr.a0.toNat⟩, ⟨.bv w, bval w nr.a1.toNat⟩] = some ⟨.bool, Q⟩) :
        nr.a0.toNat < i ∧ nr.a1.toNat < i ∧
        d.nodeSortExt nr.a0.toNat = d.nodeSortExt nr.a1.toNat ∧ (holds i ↔ P) := by
      have hop := beq_iff_eq.mp hopB
      rcases bvPredTyping hdom hop with ⟨w', _, hc0, hc1, hs0', hs1'⟩
      cases SmtSort.bv.inj (hs0.symm.trans hs0')
      have hopS : NodeOp.ofUInt16? nr.op = some op := by
        rw [hop]; exact NodeOp.ofUInt16?_toUInt16 op
      have hev := hB.ctx.in2Eq i hi nr op _ hnr har hopS hnT hni hc0 hc1
        (by rw [pureDag_ev_typed hB.ctx (Nat.lt_trans hc0 hi) hs0 0#w,
                pureDag_ev_typed hB.ctx (Nat.lt_trans hc1 hi) hs1' 0#w]; exact hevOp)
      exact ⟨hc0, hc1, hs0.trans hs1'.symm, (hB.ctx.holdsEq i hi).trans (by rw [hev, hP]; rfl)⟩
    unfold evalArtBvPredOp? at heval
    repeat (
      rcases peelIteSome heval with ⟨h, hP⟩ | ⟨_, heval⟩
      · exact stepPred (by simp) h (by decide) rfl hP
          (by dsimp only [evalTheoryOp?]; simp only [castDynVal?_self]; rfl))
    cases heval
  · rintro ⟨hlo, hhi⟩
    have hcases :
        nr.op.toNat = NodeOp.bvult.toUInt16.toNat ∨ nr.op.toNat = NodeOp.bvule.toUInt16.toNat ∨
        nr.op.toNat = NodeOp.bvugt.toUInt16.toNat ∨ nr.op.toNat = NodeOp.bvuge.toUInt16.toNat ∨
        nr.op.toNat = NodeOp.bvslt.toUInt16.toNat ∨ nr.op.toNat = NodeOp.bvsle.toUInt16.toNat ∨
        nr.op.toNat = NodeOp.bvsgt.toUInt16.toNat ∨ nr.op.toNat = NodeOp.bvsge.toUInt16.toNat ∨
        nr.op.toNat = NodeOp.bvuaddo.toUInt16.toNat ∨ nr.op.toNat = NodeOp.bvsaddo.toUInt16.toNat ∨
        nr.op.toNat = NodeOp.bvumulo.toUInt16.toNat ∨ nr.op.toNat = NodeOp.bvsmulo.toUInt16.toNat ∨
        nr.op.toNat = NodeOp.bvusubo.toUInt16.toNat ∨ nr.op.toNat = NodeOp.bvssubo.toUInt16.toNat ∨
        nr.op.toNat = NodeOp.bvsdivo.toUInt16.toNat := by
      change nr.op.toNat = 92 ∨ nr.op.toNat = 93 ∨ nr.op.toNat = 94 ∨ nr.op.toNat = 95 ∨
        nr.op.toNat = 96 ∨ nr.op.toNat = 97 ∨ nr.op.toNat = 98 ∨ nr.op.toNat = 99 ∨
        nr.op.toNat = 100 ∨ nr.op.toNat = 101 ∨ nr.op.toNat = 102 ∨ nr.op.toNat = 103 ∨
        nr.op.toNat = 104 ∨ nr.op.toNat = 105 ∨ nr.op.toNat = 106; omega
    have toU16 {k : UInt16} (hn : nr.op.toNat = k.toNat) : nr.op = k :=
      UInt16.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hn)
    rcases hcases with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
      exact bvPredTyping (by simp) (toU16 h)

private theorem evalBvConcatLoop_spec (hctx : PureDagEvalCtx d tm ev holds) :
    let bval := fun (w : Nat) (k : Nat) => (castDynVal? (.bv w) (ev k)).getD 0#w
    ∀ (rest : List Nat) (wAcc : Nat) (acc : BitVec wAcc) {tw : Nat},
      (∀ c ∈ rest, c < d.nNodes) →
      sumBvWidths?.loop wAcc (rest.map d.nodeSortExt) = some tw →
      (∀ c ∈ rest, ∃ cw > 0, d.nodeSortExt c = .bv cw) ∧
      (let res : Σ w : Nat, BitVec w := rest.foldl
        (fun (p : Σ w : Nat, BitVec w) ck => match d.nodeSortExt ck with
          | .bv wk => ⟨p.1 + wk, p.2 ++ bval wk ck⟩ | _ => ⟨p.1, p.2⟩) ⟨wAcc, acc⟩
      res.1 = tw ∧ evalBvConcatLoop wAcc acc (rest.map ev) = some res) := by
  intro bval rest
  induction rest with
  | nil =>
    intro wAcc acc tw _ hsum
    cases Option.some.inj hsum
    exact ⟨(fun _ hm => by cases hm), rfl, rfl⟩
  | cons ck tl ih =>
    intro wAcc acc tw hlt hsum
    simp only [List.map_cons] at hsum ⊢
    cases hsk : d.nodeSortExt ck with
    | bv wk =>
      rw [hsk] at hsum; dsimp only [sumBvWidths?.loop] at hsum
      have hckLt : ck < d.nNodes := hlt ck List.mem_cons_self
      have htlLt : ∀ c ∈ tl, c < d.nNodes := fun c hc => hlt c (List.mem_cons_of_mem _ hc)
      rcases ih (wAcc + wk) (acc ++ bval wk ck) htlLt hsum with ⟨hall, hfst, hloop⟩
      refine ⟨fun c hc => ?_, ?_, ?_⟩
      · rcases List.mem_cons.mp hc with rfl | hmem
        · exact ⟨wk, (dag_nodeSortExt_bv_bounds d hsk).1, hsk⟩
        · exact hall c hmem
      · simp only [List.foldl_cons, hsk]; exact hfst
      · rw [pureDag_ev_typed hctx hckLt hsk 0#wk]
        dsimp only [evalBvConcatLoop, List.foldl_cons]; rw [hsk]; exact hloop
    | _ => rw [hsk] at hsum; dsimp only [sumBvWidths?.loop] at hsum; cases hsum

private theorem artDagHom_pooled (hB : SubEvalBundle d tm ev holds) {i : Nat} (hi : i < d.nNodes)
    {nr : NodeRec} (hnr : d.nodeRec? i = some nr) (har : nr.ar = .pooled) :
    let bval := fun (w : Nat) (k : Nat) => (castDynVal? (.bv w) (ev k)).getD 0#w
    (nr.op = NodeOp.bvextract.toUInt16 → nr.a1 = 3 →
      nr.a0.toNat + 3 ≤ (d.poolForNode i).size ∧
      ∃ cHi cLo cX xw,
        (d.poolForNode i)[nr.a0.toNat]? = some cHi ∧
        (d.poolForNode i)[nr.a0.toNat + 1]? = some cLo ∧
        (d.poolForNode i)[nr.a0.toNat + 2]? = some cX ∧
        cHi.toNat < i ∧ cLo.toNat < i ∧ cX.toNat < i ∧
        0 < xw ∧ d.nodeSortExt cX.toNat = .bv xw ∧
        ∀ lo w, d.natLitAt? cLo.toNat = some lo → d.nodeSortExt i = .bv w →
          0 < w ∧ lo + w ≤ xw ∧ bval w i = BitVec.extractLsb' lo w (bval xw cX.toNat)) ∧
    (nr.op = NodeOp.ite.toUInt16 → nr.a1 = 3 →
      nr.a0.toNat + 3 ≤ (d.poolForNode i).size ∧
      ∃ c0 c1 c2,
        (d.poolForNode i)[nr.a0.toNat]? = some c0 ∧
        (d.poolForNode i)[nr.a0.toNat + 1]? = some c1 ∧
        (d.poolForNode i)[nr.a0.toNat + 2]? = some c2 ∧
        c0.toNat < i ∧ c1.toNat < i ∧ c2.toNat < i ∧
        d.nodeSortExt c0.toNat = .bool ∧
        d.nodeSortExt c1.toNat = d.nodeSortExt i ∧ d.nodeSortExt c2.toNat = d.nodeSortExt i ∧
        (d.nodeSortExt i = .bool →
          (holds i ↔ if @decide (holds c0.toNat) (Classical.propDecidable _)
                      then holds c1.toNat else holds c2.toNat)) ∧
        (∀ w, d.nodeSortExt i = .bv w →
          bval w i = if @decide (holds c0.toNat) (Classical.propDecidable _)
                     then bval w c1.toNat else bval w c2.toNat)) ∧
    ((nr.op = NodeOp.and.toUInt16 ∨ nr.op = NodeOp.or.toUInt16 ∨ nr.op = NodeOp.xor.toUInt16) →
      3 ≤ nr.a1.toNat ∧ nr.a0.toNat + nr.a1.toNat ≤ (d.poolForNode i).size ∧
      ∃ cs : List Nat,
        extractPoolChildren? (d.poolForNode i) i nr.a0.toNat nr.a1.toNat = some cs ∧
        (∀ c ∈ cs, c < i ∧ d.nodeSortExt c = .bool) ∧
        (nr.op = NodeOp.and.toUInt16 → (holds i ↔ foldLeft1 Core.smtAnd True (cs.map holds))) ∧
        (nr.op = NodeOp.or.toUInt16 → (holds i ↔ foldLeft1 Core.smtOr False (cs.map holds))) ∧
        (nr.op = NodeOp.xor.toUInt16 → (holds i ↔ foldLeft1 Core.smtXor False (cs.map holds)))) ∧
    ((nr.op = NodeOp.bvand.toUInt16 ∨ nr.op = NodeOp.bvor.toUInt16 ∨
      nr.op = NodeOp.bvxor.toUInt16 ∨ nr.op = NodeOp.bvadd.toUInt16 ∨
      nr.op = NodeOp.bvmul.toUInt16) → ∀ w, d.nodeSortExt i = .bv w →
      3 ≤ nr.a1.toNat ∧ nr.a0.toNat + nr.a1.toNat ≤ (d.poolForNode i).size ∧
      ∃ cs : List Nat,
        extractPoolChildren? (d.poolForNode i) i nr.a0.toNat nr.a1.toNat = some cs ∧
        (∀ c ∈ cs, c < i ∧ d.nodeSortExt c = .bv w) ∧
        (nr.op = NodeOp.bvand.toUInt16 →
          bval w i = foldLeft1 (· &&& ·) (BitVec.allOnes w) (cs.map (bval w))) ∧
        (nr.op = NodeOp.bvor.toUInt16 → bval w i = foldLeft1 (· ||| ·) 0#w (cs.map (bval w))) ∧
        (nr.op = NodeOp.bvxor.toUInt16 → bval w i = foldLeft1 (· ^^^ ·) 0#w (cs.map (bval w))) ∧
        (nr.op = NodeOp.bvadd.toUInt16 → bval w i = foldLeft1 (· + ·) 0#w (cs.map (bval w))) ∧
        (nr.op = NodeOp.bvmul.toUInt16 →
          bval w i = foldLeft1 (· * ·) (BitVec.ofNat w 1) (cs.map (bval w)))) ∧
    (nr.op = NodeOp.bvconcat.toUInt16 → ∀ w, d.nodeSortExt i = .bv w →
      3 ≤ nr.a1.toNat ∧ nr.a0.toNat + nr.a1.toNat ≤ (d.poolForNode i).size ∧
      ∃ cs : List Nat,
        extractPoolChildren? (d.poolForNode i) i nr.a0.toNat nr.a1.toNat = some cs ∧
        (∀ c ∈ cs, c < i ∧ ∃ cw > 0, d.nodeSortExt c = .bv cw) ∧
        evalDagBvConcatList d bval cs = ⟨w, bval w i⟩) := by
  intro bval
  have pool3 {cs : List Nat}
      (hex : extractPoolChildren? (d.poolForNode i) i nr.a0.toNat 3 = some cs) :
      ∃ c0 c1 c2,
        (d.poolForNode i)[nr.a0.toNat]? = some c0 ∧
        (d.poolForNode i)[nr.a0.toNat + 1]? = some c1 ∧
        (d.poolForNode i)[nr.a0.toNat + 2]? = some c2 ∧
        c0.toNat < i ∧ c1.toNat < i ∧ c2.toNat < i ∧ cs = [c0.toNat, c1.toNat, c2.toNat] := by
    rcases extractPoolChildren?_map_range (d.poolForNode i) i 3 nr.a0.toNat hex with
      ⟨_, hmemBnd, hpoolGet, hcsRange⟩
    rcases hpoolGet 0 (by omega) with ⟨c0, hp0, _⟩
    rcases hpoolGet 1 (by omega) with ⟨c1, hp1, _⟩
    rcases hpoolGet 2 (by omega) with ⟨c2, hp2, _⟩
    rw [Nat.add_zero] at hp0
    have hcsEq : cs = [c0.toNat, c1.toNat, c2.toNat] := by
      rw [hcsRange]
      change [match (d.poolForNode i)[nr.a0.toNat + 0]? with | some ck => ck.toNat | none => 0,
              match (d.poolForNode i)[nr.a0.toNat + 1]? with | some ck => ck.toNat | none => 0,
              match (d.poolForNode i)[nr.a0.toNat + 2]? with | some ck => ck.toNat | none => 0] = _
      rw [Nat.add_zero, hp0, hp1, hp2]
    exact ⟨c0, c1, c2, hp0, hp1, hp2, hmemBnd _ (by simp [hcsEq]),
      hmemBnd _ (by simp [hcsEq]), hmemBnd _ (by simp [hcsEq]), hcsEq⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hop ha3
    have ha3N : nr.a1.toNat = 3 := by rw [ha3]; rfl
    rcases pooled_spec_nat hB hi hnr har (by rw [hop]; rfl : _ = some .bvextract)
      (by decide) rfl with ⟨_, hpoolBnd, pref, cs, _, hprefSN, hex, hty⟩
    rw [ha3N] at hpoolBnd hex
    rcases pool3 hex with ⟨cHi, cLo, cX, hp0, hp1, hp2, hc0, hc1, hc2, hcsEq⟩
    have hc0P : cHi.toNat < pref.size := by omega
    have hc1P : cLo.toNat < pref.size := by omega
    have hc2P : cX.toNat < pref.size := by omega
    rw [hcsEq] at hty; dsimp only [checkOpTypingB] at hty
    simp only [List.map_cons, List.map_nil, hc0P, hc1P, hc2P, ↓reduceDIte] at hty
    cases hs0P : pref[cHi.toNat].sort <;> rw [hs0P] at hty <;> try cases hty
    cases hs1P : pref[cLo.toNat].sort <;> rw [hs1P] at hty <;> try cases hty
    cases hs2P : pref[cX.toNat].sort with
    | bv xw =>
      rw [hs2P] at hty; have hsX := (hprefSN _ hc2P).1.symm.trans hs2P
      refine ⟨hpoolBnd, cHi, cLo, cX, xw, hp0, hp1, hp2, hc0, hc1, hc2,
        (dag_nodeSortExt_bv_bounds d hsX).1, hsX, fun lo w hlo hsI => ?_⟩
      dsimp only at hty
      simp only [hc0P, hc1P, ↓reduceDIte, (hprefSN _ hc0P).2, (hprefSN _ hc1P).2, hlo] at hty
      cases hhi : d.natLitAt? cHi.toNat with
      | none => rw [hhi] at hty; cases hty
      | some hiN =>
        rw [hhi, hsI] at hty
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, SmtSort.bv.injEq] at hty
        rcases hty with ⟨_, hwEq⟩; subst hwEq
        exact ⟨by omega, by omega, hB.idxBv.2 i hi nr cHi cLo cX xw hiN lo hnr har hop ha3
          hp0 hp1 hp2 hc0 hc1 hc2 hsX hhi hlo hsI⟩
    | _ => rw [hs2P] at hty; cases hty
  · intro hop ha3
    have ha3N : nr.a1.toNat = 3 := by rw [ha3]; rfl
    rcases pooled_spec_nat hB hi hnr har (by rw [hop]; rfl : _ = some .ite)
      (by decide) rfl with ⟨_, hpoolBnd, pref, cs, _, hprefSN, hex, hty⟩
    rcases extractBoundedPoolChildren?_of_extractPoolChildren?
      (d.poolForNode i) i nr.a0.toNat nr.a1.toNat cs hex with ⟨bcs, hbcs, hbMap⟩
    rw [ha3N] at hpoolBnd hex
    rcases pool3 hex with ⟨c0, c1, c2, hp0, hp1, hp2, hc0, hc1, hc2, hcsEq⟩
    have hc0P : c0.toNat < pref.size := by omega
    have hc1P : c1.toNat < pref.size := by omega
    have hc2P : c2.toNat < pref.size := by omega
    rw [hcsEq] at hty; dsimp only [checkOpTypingB] at hty
    simp only [List.map_cons, List.map_nil, hc0P, hc1P, hc2P, ↓reduceDIte] at hty
    cases hs0P : pref[c0.toNat].sort <;> rw [hs0P] at hty <;> try cases hty
    simp only [Bool.and_eq_true, beq_iff_eq] at hty
    have hs0 := (hprefSN _ hc0P).1.symm.trans hs0P
    have hs1 := (hprefSN _ hc1P).1.symm.trans hty.2.symm
    have hs2 := (hprefSN _ hc2P).1.symm.trans (hty.1.symm.trans hty.2.symm)
    have hbMapEq : (bcs.map fun x => ev x.1) = [ev c0.toNat, ev c1.toNat, ev c2.toNat] := by
      have h1 : (bcs.map fun x => ev x.1) = cs.map ev := by rw [← hbMap, List.map_map]; rfl
      rw [h1, hcsEq]; rfl
    refine ⟨hpoolBnd, c0, c1, c2, hp0, hp1, hp2, hc0, hc1, hc2, hs0, hs1, hs2,
      fun hsI => ?_, fun w hsI => ?_⟩
    · have hev := hB.ctx.poolEq i hi nr .ite bcs
        ⟨.bool, Core.smtIte (holds c0.toNat) (holds c1.toNat) (holds c2.toNat)⟩
        hnr har (by rw [hop]; rfl) (by decide) rfl rfl hbcs
        (by rw [hbMapEq, pureDag_ev_bool hB.ctx (Nat.lt_trans hc0 hi) hs0,
                pureDag_ev_bool hB.ctx (Nat.lt_trans hc1 hi) (hs1.trans hsI),
                pureDag_ev_bool hB.ctx (Nat.lt_trans hc2 hi) (hs2.trans hsI)]
            dsimp only [evalTheoryOp?]; simp only [castDynVal?_self, Bind.bind, Option.bind])
      exact (hB.ctx.holdsEq i hi).trans
        (by rw [hev]; dsimp only [dynHolds]; rw [smtIte_eq_decide])
    · have hev := hB.ctx.poolEq i hi nr .ite bcs
        ⟨.bv w, Core.smtIte (holds c0.toNat) (bval w c1.toNat) (bval w c2.toNat)⟩
        hnr har (by rw [hop]; rfl) (by decide) rfl rfl hbcs
        (by rw [hbMapEq, pureDag_ev_bool hB.ctx (Nat.lt_trans hc0 hi) hs0,
                pureDag_ev_typed hB.ctx (Nat.lt_trans hc1 hi) (hs1.trans hsI) 0#w,
                pureDag_ev_typed hB.ctx (Nat.lt_trans hc2 hi) (hs2.trans hsI) 0#w]
            dsimp only [evalTheoryOp?]; simp only [castDynVal?_self, Bind.bind, Option.bind]; rfl)
      dsimp only [bval]; rw [hev, castDynVal?_self, Option.getD_some, smtIte_eq_decide]
  · intro hdom
    rcases (show ∃ op : NodeOp, (op = .and ∨ op = .or ∨ op = .xor) ∧ nr.op = op.toUInt16 by
      rcases hdom with h | h | h
      · exact ⟨.and, Or.inl rfl, h⟩
      · exact ⟨.or, Or.inr (Or.inl rfl), h⟩
      · exact ⟨.xor, Or.inr (Or.inr rfl), h⟩) with ⟨op, h1, hop⟩
    have hopS : NodeOp.ofUInt16? nr.op = some op := by
      rw [hop]; exact NodeOp.ofUInt16?_toUInt16 op
    have hnU : op ≠ .dtUpdater := by rcases h1 with rfl | rfl | rfl <;> decide
    have hnb : isBinderNodeOp op = false := by rcases h1 with rfl | rfl | rfl <;> rfl
    rcases pooled_spec_nat hB hi hnr har hopS hnU hnb with
      ⟨hlen3, hpoolBnd, pref, cs, _, hprefSN, hex, hty⟩
    rcases extractBoundedPoolChildren?_of_extractPoolChildren?
      (d.poolForNode i) i nr.a0.toNat nr.a1.toNat cs hex with ⟨bcs, hbcs, hbMap⟩
    have hmemBnd := (extractPoolChildren?_map_range _ _ _ _ hex).2.1
    have hallEq : allEqSort .bool
        (cs.map fun c => if h : c < pref.size then pref[c].sort else .bool) = true := by
      rcases h1 with rfl | rfl | rfl <;>
        (dsimp only [checkOpTypingB] at hty; simp only [Bool.and_eq_true] at hty; exact hty.1.2)
    have hallBool (c : Nat) (hc : c ∈ cs) : c < i ∧ d.nodeSortExt c = .bool := by
      have hcLt := hmemBnd c hc; have hcP : c < pref.size := by omega
      exact ⟨hcLt, (hprefSN c hcP).1.symm.trans
        (allEqSort_mem hallEq (pref[c]'hcP).sort (List.mem_map.mpr ⟨c, hc, by simp [hcP]⟩))⟩
    have hvals : (bcs.map fun x => ev x.1) = cs.map fun c => ⟨.bool, holds c⟩ := by
      rw [← hbMap, List.map_map]; apply List.map_congr_left; rintro ⟨c, hc⟩ hmem
      exact pureDag_ev_bool hB.ctx (Nat.lt_trans hc hi)
        (hallBool c (by rw [← hbMap]; exact List.mem_map.mpr ⟨⟨c, hc⟩, hmem, rfl⟩)).2
    exact ⟨hlen3, hpoolBnd, cs, hex, hallBool,
      fun hA => (hB.ctx.holdsEq i hi).trans (by
        rw [hB.ctx.poolEq i hi nr .and bcs ⟨.bool, foldLeft1 Core.smtAnd True (cs.map holds)⟩
          hnr har (by rw [hA]; rfl) (by decide) rfl rfl hbcs
          (by rw [hvals]; dsimp only [evalTheoryOp?, Bind.bind, Option.bind]
              rw [castDynList?_map_uniform .bool holds cs])]; rfl),
      fun hO => (hB.ctx.holdsEq i hi).trans (by
        rw [hB.ctx.poolEq i hi nr .or bcs ⟨.bool, foldLeft1 Core.smtOr False (cs.map holds)⟩
          hnr har (by rw [hO]; rfl) (by decide) rfl rfl hbcs
          (by rw [hvals]; dsimp only [evalTheoryOp?, Bind.bind, Option.bind]
              rw [castDynList?_map_uniform .bool holds cs])]; rfl),
      fun hX => (hB.ctx.holdsEq i hi).trans (by
        rw [hB.ctx.poolEq i hi nr .xor bcs ⟨.bool, foldLeft1 Core.smtXor False (cs.map holds)⟩
          hnr har (by rw [hX]; rfl) (by decide) rfl rfl hbcs
          (by rw [hvals]; dsimp only [evalTheoryOp?, Bind.bind, Option.bind]
              rw [castDynList?_map_uniform .bool holds cs])]; rfl)⟩
  · intro hdom w hsI
    rcases (show ∃ op : NodeOp,
        op ∈ ([.bvand, .bvor, .bvxor, .bvadd, .bvmul] : List NodeOp) ∧ nr.op = op.toUInt16 by
      rcases hdom with h | h | h | h | h
      · exact ⟨.bvand, by simp, h⟩
      · exact ⟨.bvor, by simp, h⟩
      · exact ⟨.bvxor, by simp, h⟩
      · exact ⟨.bvadd, by simp, h⟩
      · exact ⟨.bvmul, by simp, h⟩) with ⟨op, h1, hop⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
    have hopS : NodeOp.ofUInt16? nr.op = some op := by
      rw [hop]; exact NodeOp.ofUInt16?_toUInt16 op
    have hnU : op ≠ .dtUpdater := by rcases h1 with rfl | rfl | rfl | rfl | rfl <;> decide
    have hnb : isBinderNodeOp op = false := by rcases h1 with rfl | rfl | rfl | rfl | rfl <;> rfl
    rcases pooled_spec_nat hB hi hnr har hopS hnU hnb with
      ⟨hlen3, hpoolBnd, pref, cs, _, hprefSN, hex, hty⟩
    rcases extractBoundedPoolChildren?_of_extractPoolChildren?
      (d.poolForNode i) i nr.a0.toNat nr.a1.toNat cs hex with ⟨bcs, hbcs, hbMap⟩
    rcases extractPoolChildren?_map_range _ _ _ _ hex with ⟨hlen, hmemBnd, _, _⟩
    have hallEq : allEqSort (.bv w)
        (cs.map fun c => if h : c < pref.size then pref[c].sort else .bool) = true := by
      rw [hsI] at hty
      rcases cs with _ | ⟨c0, _ | ⟨c1, rest⟩⟩
      · simp at hlen; omega
      · simp at hlen; omega
      · have hc0P : c0 < pref.size := by have := hmemBnd c0 List.mem_cons_self; omega
        rcases h1 with rfl | rfl | rfl | rfl | rfl <;> {
          dsimp only [checkOpTypingB] at hty
          simp only [List.map_cons, hc0P, ↓reduceDIte] at hty ⊢
          cases hs0P : pref[c0].sort with
          | bv w0 =>
            rw [hs0P] at hty; dsimp only at hty
            rcases Bool.and_eq_true _ _ |>.mp hty with ⟨h1', hwEq⟩
            cases SmtSort.bv.inj (beq_iff_eq.mp hwEq)
            simpa only [allEqSort, beq_self_eq_true, Bool.true_and] using h1'
          | _ => rw [hs0P] at hty; cases hty }
    have hallBv (c : Nat) (hc : c ∈ cs) : c < i ∧ d.nodeSortExt c = .bv w := by
      have hcLt := hmemBnd c hc; have hcP : c < pref.size := by omega
      exact ⟨hcLt, (hprefSN c hcP).1.symm.trans
        (allEqSort_mem hallEq (pref[c]'hcP).sort (List.mem_map.mpr ⟨c, hc, by simp [hcP]⟩))⟩
    have hvals : (bcs.map fun x => ev x.1) = cs.map fun c => ⟨.bv w, bval w c⟩ := by
      rw [← hbMap, List.map_map]; apply List.map_congr_left; rintro ⟨c, hc⟩ hmem
      exact pureDag_ev_typed hB.ctx (Nat.lt_trans hc hi)
        (hallBv c (by rw [← hbMap]; exact List.mem_map.mpr ⟨⟨c, hc⟩, hmem, rfl⟩)).2 0#w
    have mkOne {op' : NodeOp} {u : BitVec w} {f : BitVec w → BitVec w → BitVec w}
        (h' : (op' = .bvand ∧ u = BitVec.allOnes w ∧ f = (· &&& ·)) ∨
          (op' = .bvor ∧ u = 0#w ∧ f = (· ||| ·)) ∨
          (op' = .bvxor ∧ u = 0#w ∧ f = (· ^^^ ·)) ∨
          (op' = .bvadd ∧ u = 0#w ∧ f = (· + ·)) ∨
          (op' = .bvmul ∧ u = BitVec.ofNat w 1 ∧ f = (· * ·)))
        (hop' : nr.op = op'.toUInt16) : bval w i = foldLeft1 f u (cs.map (bval w)) := by
      cases hcs : cs with
      | nil => rw [hcs] at hlen; simp at hlen; omega
      | cons c0 tl =>
        have hnU' : op' ≠ .dtUpdater := by
          rcases h' with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
        have hnb' : isBinderNodeOp op' = false := by
          rcases h' with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl
        have hni' : isIndexedPureOp op' = false := by
          rcases h' with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl
        have h1u := castDynList?_map_uniform (.bv w) (bval w) (c0 :: tl)
        have hev := hB.ctx.poolEq i hi nr op' bcs
          ⟨.bv w, foldLeft1 f u ((c0 :: tl).map (bval w))⟩ hnr har
          (by rw [hop']; exact NodeOp.ofUInt16?_toUInt16 op') hnU' hnb' hni' hbcs
          (by rw [hvals, hcs]
              rcases h' with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
                ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> {
                dsimp only [evalTheoryOp?]
                change (castDynList? (.bv w)
                  ((c0 :: tl).map fun c => ⟨.bv w, bval w c⟩)).bind _ = _
                rw [h1u]; rfl })
        dsimp only [bval]; rw [hev, castDynVal?_self]; rfl
    exact ⟨hlen3, hpoolBnd, cs, hex, hallBv,
      mkOne (Or.inl ⟨rfl, rfl, rfl⟩),
      mkOne (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)),
      mkOne (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))),
      mkOne (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))),
      mkOne (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))⟩
  · intro hop w hsI
    rcases pooled_spec_nat hB hi hnr har (by rw [hop]; rfl : _ = some .bvconcat)
      (by decide) rfl with ⟨hlen3, hpoolBnd, pref, cs, _, hprefSN, hex, hty⟩
    rcases extractBoundedPoolChildren?_of_extractPoolChildren?
      (d.poolForNode i) i nr.a0.toNat nr.a1.toNat cs hex with ⟨bcs, hbcs, hbMap⟩
    rcases extractPoolChildren?_map_range _ _ _ _ hex with ⟨hlen, hmemBnd, _, _⟩
    have hmapS : (cs.map fun c => if h : c < pref.size then pref[c].sort else .bool) =
        cs.map d.nodeSortExt :=
      List.map_congr_left fun c hc => by
        have hcP : c < pref.size := by have := hmemBnd c hc; omega
        simp [hcP, (hprefSN c hcP).1]
    have hge2 : ¬ cs.length < 2 := by omega
    dsimp only [checkOpTypingB] at hty; rw [hmapS, hsI] at hty; simp only [hge2, ↓reduceIte] at hty
    rcases cs with _ | ⟨c0, tl⟩
    · simp at hlen; omega
    · dsimp only [List.map, sumBvWidths?] at hty
      cases hs0 : d.nodeSortExt c0 with
      | bv w0 =>
        rw [hs0] at hty; dsimp only at hty
        cases hsum : sumBvWidths?.loop w0 (tl.map d.nodeSortExt) with
        | none => rw [hsum] at hty; cases hty
        | some tw =>
          rw [hsum] at hty; simp only [Bool.and_eq_true, beq_iff_eq, SmtSort.bv.injEq] at hty
          rcases hty with ⟨_, hwEq⟩; subst hwEq
          have htlLt : ∀ c ∈ tl, c < d.nNodes := fun c hc =>
            Nat.lt_trans (hmemBnd c (List.mem_cons_of_mem _ hc)) hi
          have hspec := evalBvConcatLoop_spec hB.ctx tl w0 (bval w0 c0) htlLt hsum
          rcases hspec with ⟨htlBv, hfst, hloop⟩
          generalize hres : (tl.foldl
            (fun (p : Σ w : Nat, BitVec w) ck => match d.nodeSortExt ck with
              | .bv wk => ⟨p.1 + wk, p.2 ++ bval wk ck⟩ | _ => ⟨p.1, p.2⟩) ⟨w0, bval w0 c0⟩) = res
            at hfst hloop
          have hc0Lt : c0 < i := hmemBnd c0 List.mem_cons_self
          have hvals : (bcs.map fun x => ev x.1) = (c0 :: tl).map ev := by
            rw [← hbMap, List.map_map]; rfl
          have hcatEq : evalDagBvConcatList d bval (c0 :: tl) = res := by
            cases tl with
            | nil => dsimp only [evalDagBvConcatList]; rw [hs0, ← hres]; rfl
            | cons _ _ => dsimp only [evalDagBvConcatList]; rw [hs0]; exact hres
          have hev := hB.ctx.poolEq i hi nr .bvconcat bcs ⟨.bv res.1, res.2⟩ hnr har
            (by rw [hop]; rfl) (by decide) rfl rfl hbcs
            (by rw [hvals]; dsimp only [List.map]
                rw [pureDag_ev_typed hB.ctx (Nat.lt_trans hc0Lt hi) hs0 0#w0]
                dsimp only [evalTheoryOp?, evalBvConcat?, Bind.bind, Option.bind]
                rw [hloop])
          refine ⟨hlen3, hpoolBnd, c0 :: tl, hex, fun c hc => ?_, ?_⟩
          · rcases List.mem_cons.mp hc with rfl | hmem
            · exact ⟨hc0Lt, w0, (dag_nodeSortExt_bv_bounds d hs0).1, hs0⟩
            · exact ⟨hmemBnd c (List.mem_cons_of_mem _ hmem), htlBv c hmem⟩
          · rw [hcatEq]
            rcases res with ⟨rw, rv⟩
            dsimp only at hfst hev; subst hfst
            dsimp only [bval]; rw [hev, castDynVal?_self]; rfl
      | _ => rw [hs0] at hty; cases hty

end ArtHom

public theorem artDagHom_of_subEvalBundle {d : DagView} {tm : TheoryModel}
    {ev : Nat → DynVal tm.R tm.U tm.D} {holds : Nat → Prop}
    (hB : SubEvalBundle d tm ev holds) :
    ArtDagHom d (fun w i => (castDynVal? (.bv w) (ev i)).getD 0#w)
      (fun i => (castDynVal? .int (ev i)).getD 0) holds where
  bvWidthPos := fun _ _ _ hs => dag_nodeSortExt_bv_bounds d hs
  intLit := fun i hi nr limbs hnr har hl => hB.intHom.1 i hi nr limbs hnr har hl
  bvLit := fun i hi nr limbs w hnr hs har hop hl => (hB.bvHom w).1 i hi nr limbs hnr hs har hop hl
  litBound := fun i hi nr hnr har _ => by
    rcases hB.ctx.nodeValid i hi nr hnr (fun h => by cases h.1.symm.trans har)
      (fun h => by cases h.1.symm.trans har) (by rw [har]; decide) (by rw [har]; decide) with
      ⟨_, locSorts, _, _, _, _, _, hvn⟩
    unfold validateNodeRec? at hvn
    by_cases hs : nr.sortId.toNat < locSorts.size; rotate_left; · simp [hs] at hvn
    simp only [hs, ↓reduceDIte] at hvn
    cases hopS : NodeOp.ofUInt16? nr.op with
    | none => simp [hopS] at hvn
    | some _ =>
      simp only [hopS, har, Bind.bind, Option.bind] at hvn
      by_cases hgt : nr.a0.toNat + nr.a1.toNat > (d.litsForNode i).size
      · simp [hgt] at hvn
      · omega
  boolConst := hB.boolConst
  in1 := fun i hi nr hnr har => by
    let bval := fun (w : Nat) (k : Nat) => (castDynVal? (.bv w) (ev k)).getD 0#w
    let ival := fun (k : Nat) => (castDynVal? .int (ev k)).getD 0
    have hc0 : nr.a0.toNat < i := by
      rcases hB.ctx.nodeValid i hi nr hnr (fun h => by cases h.1.symm.trans har)
        (fun h => by cases h.1.symm.trans har) (by rw [har]; decide) (by rw [har]; decide) with
        ⟨_, locSorts, _, pref, hpsz, _, _, hvn⟩
      unfold validateNodeRec? at hvn
      by_cases hs : nr.sortId.toNat < locSorts.size; rotate_left; · simp [hs] at hvn
      simp only [hs, ↓reduceDIte] at hvn
      cases hop : NodeOp.ofUInt16? nr.op with
      | none => simp [hop] at hvn
      | some op =>
        simp only [hop, har, Bind.bind, Option.bind] at hvn
        by_cases hbad : (isNonOpNodeTag op || isBinderNodeOp op ||
            decide (nr.a0.toNat ≥ pref.size) || nr.a1 != 0) = true
        · simp [hbad] at hvn
        · simp only [Bool.or_eq_true, decide_eq_true_eq, _root_.not_or] at hbad; omega
    have ha0Lt := Nat.lt_trans hc0 hi
    have in1BvSort {op : NodeOp}
        (h : op = .bvnego ∨ op = .bvSize ∨ op = .ubvToInt ∨ op = .sbvToInt)
        (hopS : NodeOp.ofUInt16? nr.op = some op) : ∃ w, d.nodeSortExt nr.a0.toNat = .bv w := by
      rcases pureDag_in1_spec hB.ctx hi hnr har hopS with ⟨_, pref, _, hprefS, hty⟩
      have hc0P : nr.a0.toNat < pref.size := by omega
      rcases h with rfl | rfl | rfl | rfl <;> {
        dsimp only [checkOpTypingB] at hty
        simp only [List.map_cons, List.map_nil, hc0P, ↓reduceDIte] at hty
        cases hs0P : pref[nr.a0.toNat].sort with
        | bv w => exact ⟨w, (hprefS _ hc0P).symm.trans hs0P⟩
        | _ => rw [hs0P] at hty; cases hty }
    refine ⟨hc0, ?_, fun hop => ⟨(pureDag_holds_not hB.ctx hnr har hop).2.2.2.1,
      (pureDag_holds_not hB.ctx hnr har hop).2.2.2.2⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro hop; have hopS : NodeOp.ofUInt16? nr.op = some .purify := by rw [hop]; rfl
      rcases pureDag_in1_spec hB.ctx hi hnr har hopS with ⟨_, pref, _, hprefS, hty⟩
      have hc0P : nr.a0.toNat < pref.size := by omega
      dsimp only [checkOpTypingB] at hty
      simp only [List.map_cons, List.map_nil, hc0P, ↓reduceDIte, beq_iff_eq] at hty
      have hsEq := (hprefS _ hc0P).symm.trans hty.symm
      refine ⟨fun w hsI => ?_, fun hsI => ?_⟩
      · have hs0 := hsEq.trans hsI
        have hev := hB.ctx.in1Eq i hi nr .purify ⟨.bv w, bval w nr.a0.toNat⟩ hnr har hopS rfl hc0
          (by rw [pureDag_ev_typed hB.ctx ha0Lt hs0 0#w]; rfl)
        exact ⟨hs0, by rw [hev, castDynVal?_self]; rfl⟩
      · have hs0 := hsEq.trans hsI
        have hev := hB.ctx.in1Eq i hi nr .purify ⟨.bool, holds nr.a0.toNat⟩ hnr har hopS rfl hc0
          (by rw [pureDag_ev_bool hB.ctx ha0Lt hs0]; rfl)
        exact ⟨hs0, (hB.ctx.holdsEq i hi).trans (by rw [hev]; rfl)⟩
    · intro hop w hsI; have hopS : NodeOp.ofUInt16? nr.op = some .bvnot := by rw [hop]; rfl
      rcases pureDag_in1_spec hB.ctx hi hnr har hopS with ⟨_, pref, _, hprefS, hty⟩
      have hc0P : nr.a0.toNat < pref.size := by omega
      dsimp only [checkOpTypingB] at hty
      simp only [List.map_cons, List.map_nil, hc0P, ↓reduceDIte, hsI] at hty
      cases hs0P : pref[nr.a0.toNat].sort <;> rw [hs0P] at hty <;> try cases hty
      simp only [beq_iff_eq, SmtSort.bv.injEq] at hty
      have hs0 := (hprefS _ hc0P).symm.trans (hs0P.trans (congrArg SmtSort.bv hty.symm))
      have hev := hB.ctx.in1Eq i hi nr .bvnot ⟨.bv w, ~~~(bval w nr.a0.toNat)⟩ hnr har hopS rfl hc0
        (by rw [pureDag_ev_typed hB.ctx ha0Lt hs0 0#w]; rfl)
      exact ⟨hs0, by rw [hev, castDynVal?_self]; rfl⟩
    · intro hop w hsI; have hopS : NodeOp.ofUInt16? nr.op = some .bvneg := by rw [hop]; rfl
      rcases pureDag_in1_spec hB.ctx hi hnr har hopS with ⟨_, pref, _, hprefS, hty⟩
      have hc0P : nr.a0.toNat < pref.size := by omega
      dsimp only [checkOpTypingB] at hty
      simp only [List.map_cons, List.map_nil, hc0P, ↓reduceDIte, hsI] at hty
      cases hs0P : pref[nr.a0.toNat].sort <;> rw [hs0P] at hty <;> try cases hty
      simp only [beq_iff_eq, SmtSort.bv.injEq] at hty
      exact ⟨(hprefS _ hc0P).symm.trans (hs0P.trans (congrArg SmtSort.bv hty.symm)),
        ((hB.bvHom w).2 i hi nr hnr hsI).1 har hop⟩
    · intro hop; have hopS : NodeOp.ofUInt16? nr.op = some .bvnego := by rw [hop]; rfl
      rcases in1BvSort (Or.inl rfl) hopS with ⟨w, hs0⟩
      have hev := hB.ctx.in1Eq i hi nr .bvnego ⟨.bool, Bv.bvnego (bval w nr.a0.toNat)⟩
        hnr har hopS rfl hc0 (by rw [pureDag_ev_typed hB.ctx ha0Lt hs0 0#w]; rfl)
      exact ⟨w, (dag_nodeSortExt_bv_bounds d hs0).1, hs0,
        (hB.ctx.holdsEq i hi).trans (by rw [hev]; rfl)⟩
    · intro hop; have hopS : NodeOp.ofUInt16? nr.op = some .bvSize := by rw [hop]; rfl
      rcases in1BvSort (Or.inr (Or.inl rfl)) hopS with ⟨w, hs0⟩
      have hw := dag_nodeSortExt_bv_bounds d hs0
      have hev := hB.ctx.in1Eq i hi nr .bvSize ⟨.int, (w : Int)⟩
        hnr har hopS rfl hc0 (by rw [pureDag_ev_typed hB.ctx ha0Lt hs0 0#w]; rfl)
      exact ⟨w, hw.1, hw.2, hs0, by rw [hev, castDynVal?_self]; rfl⟩
    · intro hop; have hopS : NodeOp.ofUInt16? nr.op = some .ubvToInt := by rw [hop]; rfl
      rcases in1BvSort (Or.inr (Or.inr (Or.inl rfl))) hopS with ⟨w, hs0⟩
      have hev := hB.ctx.in1Eq i hi nr .ubvToInt ⟨.int, ((bval w nr.a0.toNat).toNat : Int)⟩
        hnr har hopS rfl hc0 (by rw [pureDag_ev_typed hB.ctx ha0Lt hs0 0#w]; rfl)
      exact ⟨w, (dag_nodeSortExt_bv_bounds d hs0).1, hs0, by rw [hev, castDynVal?_self]; rfl⟩
    · intro hop; have hopS : NodeOp.ofUInt16? nr.op = some .sbvToInt := by rw [hop]; rfl
      rcases in1BvSort (Or.inr (Or.inr (Or.inr rfl))) hopS with ⟨w, hs0⟩
      have hev := hB.ctx.in1Eq i hi nr .sbvToInt ⟨.int, (bval w nr.a0.toNat).toInt⟩
        hnr har hopS rfl hc0 (by rw [pureDag_ev_typed hB.ctx ha0Lt hs0 0#w]; rfl)
      exact ⟨w, (dag_nodeSortExt_bv_bounds d hs0).1, hs0, by rw [hev, castDynVal?_self]; rfl⟩
  in2Bv := fun _ hi _ _ _ hnr har hsI heval => artDagHom_in2Bv hB hi hnr har hsI heval
  in2ConcatComp := fun i hi nr hnr har => by
    let bval := fun (w : Nat) (k : Nat) => (castDynVal? (.bv w) (ev k)).getD 0#w
    constructor
    · intro hop; have hopS : NodeOp.ofUInt16? nr.op = some .bvconcat := by rw [hop]; rfl
      rcases pureDag_in2_spec hB.ctx hi hnr har hopS (by decide) with
        ⟨hc0, hc1, pref, _, hprefS, hty⟩
      have hc0P : nr.a0.toNat < pref.size := by omega
      have hc1P : nr.a1.toNat < pref.size := by omega
      dsimp only [checkOpTypingB] at hty
      simp only [List.length_cons, List.length_nil, show ¬ (2 < 2) by omega, ↓reduceIte,
        List.map_cons, List.map_nil, hc0P, hc1P, ↓reduceDIte] at hty
      cases hs0P : pref[nr.a0.toNat].sort with
      | bv w0 =>
        cases hs1P : pref[nr.a1.toNat].sort with
        | bv w1 =>
          rw [hs0P, hs1P] at hty; dsimp only [sumBvWidths?, sumBvWidths?.loop] at hty
          simp only [Bool.and_eq_true, beq_iff_eq] at hty
          have hs0 := (hprefS _ hc0P).symm.trans hs0P; have hs1 := (hprefS _ hc1P).symm.trans hs1P
          have hev := hB.ctx.in2Eq i hi nr .bvconcat
            ⟨.bv (w0 + w1), bval w0 nr.a0.toNat ++ bval w1 nr.a1.toNat⟩ hnr har hopS (by decide)
            rfl hc0 hc1
            (by rw [pureDag_ev_typed hB.ctx (Nat.lt_trans hc0 hi) hs0 0#w0,
                    pureDag_ev_typed hB.ctx (Nat.lt_trans hc1 hi) hs1 0#w1]; rfl)
          exact ⟨w0, w1, (dag_nodeSortExt_bv_bounds d hs0).1, (dag_nodeSortExt_bv_bounds d hs1).1,
            hc0, hc1, hs0, hs1, hty.2, by rw [hev, castDynVal?_self]; rfl⟩
        | _ => rw [hs0P, hs1P] at hty; cases hty
      | _ => rw [hs0P] at hty; cases hty
    · intro hop; have hopS : NodeOp.ofUInt16? nr.op = some .bvcomp := by rw [hop]; rfl
      rcases pureDag_in2_spec hB.ctx hi hnr har hopS (by decide) with
        ⟨hc0, hc1, pref, _, hprefS, hty⟩
      have hc0P : nr.a0.toNat < pref.size := by omega
      have hc1P : nr.a1.toNat < pref.size := by omega
      dsimp only [checkOpTypingB] at hty
      simp only [List.map_cons, List.map_nil, hc0P, hc1P, ↓reduceDIte] at hty
      cases hs0P : pref[nr.a0.toNat].sort with
      | bv w0 =>
        cases hs1P : pref[nr.a1.toNat].sort with
        | bv w1 =>
          rw [hs0P, hs1P] at hty; simp only [Bool.and_eq_true, beq_iff_eq] at hty
          rcases hty with ⟨hwEq, hsIEq⟩; subst hwEq
          have hs0 := (hprefS _ hc0P).symm.trans hs0P; have hs1 := (hprefS _ hc1P).symm.trans hs1P
          have hev := hB.ctx.in2Eq i hi nr .bvcomp
            ⟨.bv 1, Bv.bvcomp (bval w0 nr.a0.toNat) (bval w0 nr.a1.toNat)⟩ hnr har hopS (by decide)
            rfl hc0 hc1
            (by rw [pureDag_ev_typed hB.ctx (Nat.lt_trans hc0 hi) hs0 0#w0,
                    pureDag_ev_typed hB.ctx (Nat.lt_trans hc1 hi) hs1 0#w0]
                dsimp only [evalTheoryOp?]; simp [castDynVal?_self]; rfl)
          exact ⟨w0, (dag_nodeSortExt_bv_bounds d hs0).1, hc0, hc1, hs0, hs1, hsIEq,
            by rw [hev, castDynVal?_self]; rfl⟩
        | _ => rw [hs0P, hs1P] at hty; cases hty
      | _ => rw [hs0P] at hty; cases hty
  in2Idx := fun i hi nr hnr har => by
    have hidx1 := hB.idxBv.1 i hi nr hnr har
    have bvIdx {op : NodeOp} {P : Nat → Nat → Prop}
        (h : op = .bvZeroExtend ∨ op = .bvSignExtend ∨ op = .bvRepeat ∨
          op = .bvRotateLeft ∨ op = .bvRotateRight)
        (hop : nr.op = op.toUInt16)
        (hkP : ∀ (hc0 : nr.a0.toNat < i) (hc1 : nr.a1.toNat < i) (xw : Nat)
          (hs1 : d.nodeSortExt nr.a1.toNat = .bv xw) (k : Nat)
          (hk : d.natLitAt? nr.a0.toNat = some k),
          (match op with
           | .bvZeroExtend | .bvSignExtend =>
             decide (xw + k < maxBvWidth) && d.nodeSortExt i == .bv (xw + k)
           | .bvRepeat =>
             decide (1 ≤ k) && decide (xw * k < maxBvWidth) && d.nodeSortExt i == .bv (xw * k)
           | _ => true && d.nodeSortExt i == .bv xw) = true → P xw k) :
        nr.a0.toNat < i ∧ nr.a1.toNat < i ∧
        ∃ xw > 0, d.nodeSortExt nr.a1.toNat = .bv xw ∧
          ∀ k, d.natLitAt? nr.a0.toNat = some k → P xw k := by
      have hopS : NodeOp.ofUInt16? nr.op = some op := by
        rw [hop]; exact NodeOp.ofUInt16?_toUInt16 op
      have hnT : op ≠ .dtTester := by
        rcases h with rfl | rfl | rfl | rfl | rfl <;> decide
      rcases in2_spec_nat hB hi hnr har hopS hnT with ⟨hc0, hc1, pref, _, hprefSN, hty⟩
      have hc0P : nr.a0.toNat < pref.size := by omega
      have hc1P : nr.a1.toNat < pref.size := by omega
      rcases h with rfl | rfl | rfl | rfl | rfl <;> {
        dsimp only [checkOpTypingB] at hty
        simp only [List.map_cons, List.map_nil, hc0P, hc1P, ↓reduceDIte] at hty
        cases hs0P : pref[nr.a0.toNat].sort <;> rw [hs0P] at hty <;> try cases hty
        cases hs1P : pref[nr.a1.toNat].sort with
        | bv xw =>
          rw [hs1P] at hty; have hs1 := (hprefSN _ hc1P).1.symm.trans hs1P
          refine ⟨hc0, hc1, xw, (dag_nodeSortExt_bv_bounds d hs1).1, hs1, fun k hk => ?_⟩
          dsimp only at hty; simp only [hc0P, ↓reduceDIte, (hprefSN _ hc0P).2, hk,
            Option.isSome_some] at hty
          exact hkP hc0 hc1 xw hs1 k hk hty
        | _ => rw [hs1P] at hty; cases hty }
    refine ⟨?_,
      fun hop => bvIdx (Or.inl rfl) hop fun hc0 hc1 xw hs1 k hk hty => by
        simp only [Bool.and_eq_true, beq_iff_eq] at hty
        exact ⟨hty.2, (hidx1.2 xw k hc0 hc1 hs1 hk).1 hop hty.2⟩,
      fun hop => bvIdx (Or.inr (Or.inl rfl)) hop fun hc0 hc1 xw hs1 k hk hty => by
        simp only [Bool.and_eq_true, beq_iff_eq] at hty
        exact ⟨hty.2, (hidx1.2 xw k hc0 hc1 hs1 hk).2.1 hop hty.2⟩,
      fun hop => bvIdx (Or.inr (Or.inr (Or.inl rfl))) hop fun hc0 hc1 xw hs1 k hk hty => by
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hty
        exact ⟨by omega, hty.2, (hidx1.2 xw k hc0 hc1 hs1 hk).2.2.1 hop hty.2⟩,
      fun hop => bvIdx (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hop fun hc0 hc1 xw hs1 k hk hty => by
        simp only [Bool.true_and, beq_iff_eq] at hty
        exact ⟨hty, (hidx1.2 xw k hc0 hc1 hs1 hk).2.2.2.1 hop hty⟩,
      fun hop => bvIdx (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) hop fun hc0 hc1 xw hs1 k hk hty => by
        simp only [Bool.true_and, beq_iff_eq] at hty
        exact ⟨hty, (hidx1.2 xw k hc0 hc1 hs1 hk).2.2.2.2 hop hty⟩⟩
    intro hop
    rcases in2_spec_nat hB hi hnr har (by rw [hop]; rfl : _ = some .intToBv) (by decide) with
      ⟨hc0, hc1, pref, _, hprefSN, hty⟩
    have hc0P : nr.a0.toNat < pref.size := by omega
    have hc1P : nr.a1.toNat < pref.size := by omega
    dsimp only [checkOpTypingB] at hty
    simp only [List.map_cons, List.map_nil, hc0P, hc1P, ↓reduceDIte] at hty
    cases hs0P : pref[nr.a0.toNat].sort <;> rw [hs0P] at hty <;> try cases hty
    cases hs1P : pref[nr.a1.toNat].sort <;> rw [hs1P] at hty <;> try cases hty
    have hs1 := (hprefSN _ hc1P).1.symm.trans hs1P
    refine ⟨hc0, hc1, hs1, fun k hk => ?_⟩
    dsimp only at hty; simp only [hc0P, ↓reduceDIte, (hprefSN _ hc0P).2, hk,
      Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hty
    exact ⟨by omega, hty.2, hidx1.1 hop hc0 hc1 hs1 k hk hty.2⟩
  in2BoolCmp := fun _ hi _ hnr har => artDagHom_in2BoolCmp hB hi hnr har
  pooled := fun _ hi _ hnr har => artDagHom_pooled hB hi hnr har

public theorem subBundle_rawSubArt_sound {d : DagView} {tm : TheoryModel}
    {ev : Nat → DynVal tm.R tm.U tm.D} {holds : Nat → Prop}
    (hB : SubEvalBundle d tm ev holds) {step : StepRec} {premTerms : List TermId}
    (hOk : RawSubArtStepOk d.prob d.cert step premTerms)
    (hPrems : ∀ t ∈ premTerms, holds t.toNat) :
    holds step.header.concl.toNat := by
  apply Classical.byContradiction
  intro hNotConcl
  rcases hOk with ⟨_, _, _, bvExpr, _, _, hUnsat, hSat⟩
  rcases hSat _ _ holds (artDagHom_of_subEvalBundle hB) hPrems hNotConcl with ⟨assign, hEval⟩
  exact absurd hEval (by rw [hUnsat assign]; decide)

#assert_std3 subBundle_rawSubArt_sound

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs
