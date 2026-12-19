/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.Rules.SubCheckers
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.RulesCnfBridges
public import LeanQbe.T.Examples.Bitblast.Proofs.Lib.Bvp1

/-!
# Evaluator-Agnostic Sub-Checker Bridges, Part 1a (`SubBridges1a`)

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

open Std.Tactic.BVDecide Lean.Grind
open LeanQbe.T.Examples.Cpc.SmtLib2 LeanQbe.T.Examples.Cpc.SmtLib2.Ops LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Cpc.Dag LeanQbe.T.Examples.Cpc.Rules LeanQbe.T.Examples.GrindCheckers
open LeanQbe.T.Examples.Bitblast.Ref LeanQbe.T.Examples.Bitblast.Ref.BVProg
open LeanQbe.T.Examples.Bitblast.Spec LeanQbe.T.Examples.Bitblast.Proofs.Lib
open LeanQbe.T.Examples.Cpc.CheckCore.Spec LeanQbe.T.Examples.Cpc.CheckCore.Spec.Rules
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
  | 0, lo, i, hlo, hhi => by cases Nat.le_antisymm hhi hlo; rfl
  | n + 1, lo, i, hlo, hhi => by
    unfold rarrayOfFnAux Lean.RArray.get
    by_cases heq : i = lo
    · subst heq
      have hb : (i + 1).ble i = false := by
        cases h : (i + 1).ble i
        · rfl
        · exact absurd (Nat.le_of_ble_eq_true h) (Nat.not_le_of_gt (Nat.lt_succ_self i))
      simp only [hb]
    · have hlo1 : lo + 1 ≤ i := Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hlo (Ne.symm heq))
      simp only [Nat.ble_eq_true_of_le hlo1]
      exact rarrayOfFnAux_get f n (lo + 1) i hlo1 (Nat.add_right_comm lo 1 n ▸ hhi)

public theorem rarrayOfFn_get {α : Type} (f : Nat → α) {n i : Nat} (hi : i ≤ n) :
    (rarrayOfFn f n).get i = f i :=
  rarrayOfFnAux_get f n 0 i (Nat.zero_le _) ((Nat.zero_add n).symm ▸ hi)

private theorem optBind_some {α β : Type} {x : Option α} {a : α} {f : α → Option β}
    (h : x = some a) : (x >>= f) = f a := h ▸ rfl

private theorem optBind_nat1 {tm : TheoryModel} {x : Option Nat} {k : Nat}
    (f : Nat → DynVal tm.R tm.U tm.D) (hk : x = some k) :
    (do let n ← x; some (f n)) = some (f k) := hk ▸ rfl

private theorem optBind_nat2 {tm : TheoryModel} {x y : Option Nat} {a b : Nat}
    (f : Nat → Nat → DynVal tm.R tm.U tm.D) (hx : x = some a) (hy : y = some b) :
    (do let m ← x; let n ← y; some (f m n)) = some (f a b) := hx ▸ hy ▸ rfl

private theorem list_mapM_id_map_some {α : Type} :
    ∀ (xs : List α), (xs.map some).mapM id = some xs
  | [] => rfl
  | x :: xs => by
    simp only [List.map_cons, List.mapM_cons, id, Option.pure_def, Bind.bind, Option.bind,
      list_mapM_id_map_some xs]

private theorem ccEvalSymApply_map_some {sig : Sig} (M : Model sig) {csym : Nat}
    (hFin : csym < sig.funs.length) (vals : List (DynVal M.R M.U M.D)) :
    ccEvalSymApply M csym (vals.map some) =
      (do let argsVal ← castDynArgs? (sig.funs.get ⟨csym, hFin⟩).args vals
          some ⟨(sig.funs.get ⟨csym, hFin⟩).ret, M.symApply ⟨csym, hFin⟩ argsVal⟩) := by
  unfold ccEvalSymApply
  rw [dite_eq_left hFin, optBind_some (list_mapM_id_map_some vals)]

private theorem arr_getElem?_some_inv {α : Type} {a : Array α} {i : Nat} {v : α}
    (h : a[i]? = some v) : ∃ hi : i < a.size, a[i]'hi = v := by
  by_cases hi : i < a.size
  · exact ⟨hi, Option.some.inj ((Array.getElem?_eq_getElem hi).symm.trans h)⟩
  · rw [Array.getElem?_eq_none (Nat.le_of_not_lt hi)] at h; cases h

private theorem extractBoundedPoolChildren?_succ_inv {pool : Array UInt32} {bound off n : Nat}
    {a0 : UInt32} {bArgs : List { c : Nat // c < bound }}
    (hp : pool[off]? = some a0)
    (hb : extractBoundedPoolChildren? pool bound off (n + 1) = some bArgs) :
    ∃ (ha0 : a0.toNat < bound) (rest : List { c : Nat // c < bound }),
      extractBoundedPoolChildren? pool bound (off + 1) n = some rest ∧
      bArgs = ⟨a0.toNat, ha0⟩ :: rest := by
  rcases arr_getElem?_some_inv hp with ⟨hOff, hEq⟩
  unfold extractBoundedPoolChildren? at hb
  simp only [hOff, ↓reduceDIte, hEq] at hb
  by_cases ha0 : a0.toNat < bound; rotate_left; · simp [ha0] at hb
  simp only [ha0, ↓reduceDIte] at hb
  cases hrec : extractBoundedPoolChildren? pool bound (off + 1) n with
  | none => rw [hrec] at hb; cases hb
  | some rest => rw [hrec] at hb; exact ⟨ha0, rest, rfl, (Option.some.inj hb).symm⟩

private theorem extractBoundedPoolChildren?_one_inv {pool : Array UInt32} {bound off : Nat}
    {a0 : UInt32} {bArgs : List { c : Nat // c < bound }} (hp1 : pool[off]? = some a0)
    (hb : extractBoundedPoolChildren? pool bound off 1 = some bArgs) :
    ∃ ha0 : a0.toNat < bound, bArgs = [⟨a0.toNat, ha0⟩] := by
  rcases extractBoundedPoolChildren?_succ_inv hp1 hb with ⟨ha0, _, hr, rfl⟩
  cases Option.some.inj hr; exact ⟨ha0, rfl⟩

private theorem extractBoundedPoolChildren?_two_inv {pool : Array UInt32} {bound off : Nat}
    {a0 a1 : UInt32} {bArgs : List { c : Nat // c < bound }}
    (hp1 : pool[off]? = some a0) (hp2 : pool[off + 1]? = some a1)
    (hb : extractBoundedPoolChildren? pool bound off 2 = some bArgs) :
    ∃ (ha0 : a0.toNat < bound) (ha1 : a1.toNat < bound),
      bArgs = [⟨a0.toNat, ha0⟩, ⟨a1.toNat, ha1⟩] := by
  rcases extractBoundedPoolChildren?_succ_inv hp1 hb with ⟨ha0, _, hr, rfl⟩
  rcases extractBoundedPoolChildren?_one_inv hp2 hr with ⟨ha1, rfl⟩
  exact ⟨ha0, ha1, rfl⟩

private theorem extractBoundedPoolChildren?_three_of_some {pool : Array UInt32}
    {bound off : Nat} {c0 c1 c2 : UInt32}
    (hp0 : pool[off]? = some c0) (hp1 : pool[off + 1]? = some c1)
    (hp2 : pool[off + 2]? = some c2)
    (hc0 : c0.toNat < bound) (hc1 : c1.toNat < bound) (hc2 : c2.toNat < bound) :
    extractBoundedPoolChildren? pool bound off 3 =
      some [⟨c0.toNat, hc0⟩, ⟨c1.toNat, hc1⟩, ⟨c2.toNat, hc2⟩] := by
  rcases arr_getElem?_some_inv hp0 with ⟨h0, e0⟩
  rcases arr_getElem?_some_inv hp1 with ⟨h1, e1⟩
  rcases arr_getElem?_some_inv hp2 with ⟨h2, e2⟩
  unfold extractBoundedPoolChildren?; simp only [h0, ↓reduceDIte, e0, hc0]
  unfold extractBoundedPoolChildren?; simp only [h1, ↓reduceDIte, e1, hc1]
  unfold extractBoundedPoolChildren?; simp only [h2, ↓reduceDIte, e2, hc2]; rfl

private theorem evalDagStep?_inline0 {d : DagView} {M : Model d.sig} {i : Nat} {ih env}
    {nr : NodeRec} {op : NodeOp}
    (hnr : d.nodeRec? i = some nr) (har : nr.ar = .inline0)
    (hop : NodeOp.ofUInt16? nr.op = some op) :
    evalDagStep? d M i ih env = evalDagPureOp? d M op (d.nodeSort i) [] [] := by
  rcases nr with ⟨a0, a1, op16, ar, sortId⟩; cases har
  exact (optBind_some hnr).trans (optBind_some hop)

private theorem evalDagStep?_inline2 {d : DagView} {M : Model d.sig} {i : Nat} {ih env}
    {nr : NodeRec} {op : NodeOp}
    (hnr : d.nodeRec? i = some nr) (har : nr.ar = .inline2)
    (hop : NodeOp.ofUInt16? nr.op = some op)
    (hc0 : nr.a0.toNat < i) (hc1 : nr.a1.toNat < i) :
    evalDagStep? d M i ih env =
      evalDagPureOp? d M op (d.nodeSort i) [nr.a0.toNat, nr.a1.toNat]
        [ih nr.a0.toNat hc0 env, ih nr.a1.toNat hc1 env] := by
  rcases nr with ⟨a0, a1, op16, ar, sortId⟩; cases har
  exact (optBind_some hnr).trans ((optBind_some hop).trans
    ((dite_eq_left hc0).trans (dite_eq_left hc1)))

private theorem evalDagStep?_pooled_pure {d : DagView} {M : Model d.sig} {i : Nat} {ih env}
    {nr : NodeRec} {op : NodeOp} {bcs : List { c : Nat // c < i }}
    (hnr : d.nodeRec? i = some nr) (har : nr.ar = .pooled)
    (hop : NodeOp.ofUInt16? nr.op = some op)
    (hnf : (op == .forallOp) = false) (hne : (op == .existsOp) = false)
    (hb : extractBoundedPoolChildren? (d.poolForNode i) i nr.a0.toNat nr.a1.toNat = some bcs) :
    evalDagStep? d M i ih env =
      evalDagPureOp? d M op (d.nodeSort i) (bcs.map Subtype.val)
        (bcs.map fun ⟨c, hc⟩ => ih c hc env) := by
  rcases nr with ⟨a0, a1, op16, ar, sortId⟩; cases har
  exact (optBind_some hnr).trans ((optBind_some hop).trans ((optBind_some hb).trans
    ((ite_eq_right (by rw [hnf]; decide)).trans (ite_eq_right (by rw [hne]; decide)))))

private theorem evalDagStep?_symApp_eq {d : DagView} {M : Model d.sig} {i csym : Nat}
    {ih env} {nr : NodeRec} {v : DynVal M.R M.U M.D}
    (hnr : d.nodeRec? i = some nr) (har : nr.ar = .symApp) (hop : nr.op = NodeOp.symApp.toUInt16)
    (hcsym : csym < d.nSyms) (hcsym32 : csym < 2 ^ 32)
    (hp0 : (d.poolForNode i)[nr.a0.toNat]? = some (UInt32.ofNat csym))
    (hst : evalDagStep? d M i ih env = some v) :
    ∃ bArgs, extractBoundedPoolChildren? (d.poolForNode i) i (nr.a0.toNat + 1)
      (nr.a1.toNat - 1) = some bArgs ∧
      some v = ccEvalSymApply M csym (bArgs.map fun ⟨c, hc⟩ => some (ih c hc env)) := by
  rcases nr with ⟨a0, a1, op16, ar, sortId⟩; cases har
  have hopS : NodeOp.ofUInt16? op16 = some .symApp := by
    change op16 = _ at hop; rw [hop]; exact NodeOp.ofUInt16?_toUInt16 .symApp
  have h0 := ((optBind_some hnr).trans (optBind_some hopS)).symm.trans hst; dsimp only at h0
  by_cases hbad : ((NodeOp.symApp != .symApp || decide (a1.toNat < 2)) ||
      decide (a0.toNat + a1.toNat > (d.poolForNode i).size)) = true
  · rw [ite_eq_left hbad] at h0; cases h0
  rcases arr_getElem?_some_inv hp0 with ⟨hOff0, hEq0⟩
  have hEq0' : ((d.poolForNode i)[a0.toNat]'hOff0).toNat = csym :=
    hEq0 ▸ Nat.mod_eq_of_lt hcsym32
  have hSym' : ((d.poolForNode i)[a0.toNat]'hOff0).toNat < d.nSyms := hEq0' ▸ hcsym
  rw [ite_eq_right hbad, dite_eq_left hOff0, dite_eq_left hSym'] at h0
  cases hb : extractBoundedPoolChildren? (d.poolForNode i) i (a0.toNat + 1) (a1.toNat - 1) with
  | none => simp only [hb, Bind.bind, Option.bind] at h0; cases h0
  | some bArgs =>
    rw [optBind_some hb] at h0
    have hFinL : csym < d.sig.funs.length := d.sig_funs_length.symm ▸ hcsym
    have hFinEq : (⟨((d.poolForNode i)[a0.toNat]'hOff0).toNat,
        d.sig_funs_length.symm ▸ hSym'⟩ : Fin d.sig.funs.length) = ⟨csym, hFinL⟩ := Fin.ext hEq0'
    refine ⟨bArgs, rfl, h0.symm.trans ?_⟩
    have hmap : (bArgs.map fun ⟨c, hc⟩ => some (ih c hc env)) =
        (bArgs.map fun ⟨c, hc⟩ => ih c hc env).map some := List.map_map.symm
    rw [hFinEq, hmap, ccEvalSymApply_map_some M hFinL]

private theorem evalDagStepExt?_inline0 {d : DagView} {M : Model d.sigExt} {i : Nat} {ih env}
    {nr : NodeRec} {op : NodeOp}
    (hnr : d.nodeRec? i = some nr) (har : nr.ar = .inline0)
    (hop : NodeOp.ofUInt16? nr.op = some op) :
    evalDagStepExt? d M i ih env = evalDagPureOp? d M op (d.nodeSortExt i) [] [] := by
  rcases nr with ⟨a0, a1, op16, ar, sortId⟩; cases har
  exact (optBind_some hnr).trans (optBind_some hop)

private theorem evalDagStepExt?_inline2 {d : DagView} {M : Model d.sigExt} {i : Nat} {ih env}
    {nr : NodeRec} {op : NodeOp} {v0 v1 : DynVal M.R M.U M.D}
    (hnr : d.nodeRec? i = some nr) (har : nr.ar = .inline2)
    (hop : NodeOp.ofUInt16? nr.op = some op) (hnoT : (op == .dtTester) = false)
    (hc0 : nr.a0.toNat < i) (hc1 : nr.a1.toNat < i)
    (hv0 : ih nr.a0.toNat hc0 env = some v0) (hv1 : ih nr.a1.toNat hc1 env = some v1) :
    evalDagStepExt? d M i ih env =
      evalDagPureOp? d M op (d.nodeSortExt i) [nr.a0.toNat, nr.a1.toNat] [v0, v1] := by
  rcases nr with ⟨a0, a1, op16, ar, sortId⟩; cases har
  exact (optBind_some hnr).trans ((optBind_some hop).trans
    ((ite_eq_right (by rw [hnoT]; decide)).trans ((dite_eq_left hc0).trans ((dite_eq_left hc1).trans
      ((optBind_some hv0).trans (optBind_some hv1))))))

private theorem evalDagStepExt?_pooled_pure {d : DagView} {M : Model d.sigExt} {i : Nat} {ih env}
    {nr : NodeRec} {op : NodeOp} {bcs : List { c : Nat // c < i }}
    {vals : List (DynVal M.R M.U M.D)}
    (hnr : d.nodeRec? i = some nr) (har : nr.ar = .pooled)
    (hop : NodeOp.ofUInt16? nr.op = some op)
    (hnoU : (op == .dtUpdater) = false) (hnoQ : (op == .forallOp || op == .existsOp) = false)
    (hb : extractBoundedPoolChildren? (d.poolForNode i) i nr.a0.toNat nr.a1.toNat = some bcs)
    (hvs : evalBoundedList? (fun y hy => ih y hy env) bcs = some vals) :
    evalDagStepExt? d M i ih env =
      evalDagPureOp? d M op (d.nodeSortExt i) (bcs.map Subtype.val) vals := by
  rcases nr with ⟨a0, a1, op16, ar, sortId⟩; cases har
  exact (optBind_some hnr).trans ((optBind_some hop).trans
    ((ite_eq_right (by rw [hnoU]; decide)).trans ((optBind_some hb).trans
      ((ite_eq_right (by rw [hnoQ]; decide)).trans (optBind_some hvs)))))

private theorem evalDagStepExt?_symApp_eq {d : DagView} {M : Model d.sigExt} {i csym : Nat}
    {ih env} {nr : NodeRec} {v : DynVal M.R M.U M.D}
    (hnr : d.nodeRec? i = some nr) (har : nr.ar = .symApp) (hop : nr.op = NodeOp.symApp.toUInt16)
    (hcsym : csym < d.nSyms) (hcsym32 : csym < 2 ^ 32)
    (hp0 : (d.poolForNode i)[nr.a0.toNat]? = some (UInt32.ofNat csym))
    (hst : evalDagStepExt? d M i ih env = some v) :
    ∃ (bArgs : List { c : Nat // c < i }) (vals : List (DynVal M.R M.U M.D)),
      extractBoundedPoolChildren? (d.poolForNode i) i (nr.a0.toNat + 1)
        (nr.a1.toNat - 1) = some bArgs ∧
      evalBoundedList? (fun y hy => ih y hy env) bArgs = some vals ∧
      some v = ccEvalSymApply M csym (vals.map some) := by
  rcases nr with ⟨a0, a1, op16, ar, sortId⟩; cases har
  have hopS : NodeOp.ofUInt16? op16 = some .symApp := by
    change op16 = _ at hop; rw [hop]; exact NodeOp.ofUInt16?_toUInt16 .symApp
  have h0 := ((optBind_some hnr).trans (optBind_some hopS)).symm.trans hst; dsimp only at h0
  by_cases hbad : ((NodeOp.symApp != .symApp || decide (a1.toNat < 2)) ||
      decide (a0.toNat + a1.toNat > (d.poolForNode i).size)) = true
  · rw [ite_eq_left hbad] at h0; cases h0
  rcases arr_getElem?_some_inv hp0 with ⟨hOff0, hEq0⟩
  have hEq0' : ((d.poolForNode i)[a0.toNat]'hOff0).toNat = csym :=
    hEq0 ▸ Nat.mod_eq_of_lt hcsym32
  have hSym' : ((d.poolForNode i)[a0.toNat]'hOff0).toNat < d.nSyms := hEq0' ▸ hcsym
  rw [ite_eq_right hbad, dite_eq_left hOff0, dite_eq_left hSym'] at h0
  cases hb : extractBoundedPoolChildren? (d.poolForNode i) i (a0.toNat + 1) (a1.toNat - 1) with
  | none => simp only [hb, Bind.bind, Option.bind] at h0; cases h0
  | some bArgs =>
    rw [optBind_some hb] at h0
    cases hvs : evalBoundedList? (fun y hy => ih y hy env) bArgs with
    | none => simp only [hvs, Bind.bind, Option.bind] at h0; cases h0
    | some vals =>
      rw [optBind_some hvs] at h0
      have hFinL : csym < d.sigExt.funs.length := d.sigExt_funs_length.symm ▸ hcsym
      have hFinEq : (⟨((d.poolForNode i)[a0.toNat]'hOff0).toNat,
          d.sigExt_funs_length.symm ▸ hSym'⟩ : Fin d.sigExt.funs.length) = ⟨csym, hFinL⟩ :=
        Fin.ext hEq0'
      refine ⟨bArgs, vals, rfl, hvs, h0.symm.trans ?_⟩
      rw [hFinEq, ccEvalSymApply_map_some M hFinL]

private theorem mkIdxBv {d : DagView} {sig : Sig} {M : Model sig}
    {ev : Nat → DynVal M.R M.U M.D} {holds : Nat → Prop}
    (hctx : PureDagEvalCtx d (toTheoryModel M) ev holds)
    (hIn2 : ∀ i < d.nNodes, ∀ nr op v, d.nodeRec? i = some nr → nr.ar = .inline2 →
      NodeOp.ofUInt16? nr.op = some op → (op == .dtTester) = false →
      nr.a0.toNat < i → nr.a1.toNat < i →
      evalDagPureOp? d M op (d.nodeSortExt i) [nr.a0.toNat, nr.a1.toNat]
        [ev nr.a0.toNat, ev nr.a1.toNat] = some v → ev i = v)
    (hExt : ∀ i < d.nNodes, ∀ nr cHi cLo cX v, d.nodeRec? i = some nr → nr.ar = .pooled →
      nr.op = NodeOp.bvextract.toUInt16 → nr.a1 = 3 →
      (d.poolForNode i)[nr.a0.toNat]? = some cHi →
      (d.poolForNode i)[nr.a0.toNat + 1]? = some cLo →
      (d.poolForNode i)[nr.a0.toNat + 2]? = some cX →
      cHi.toNat < i → cLo.toNat < i → cX.toNat < i →
      evalDagPureOp? d M .bvextract (d.nodeSortExt i) [cHi.toNat, cLo.toNat, cX.toNat]
        [ev cHi.toNat, ev cLo.toNat, ev cX.toNat] = some v → ev i = v) :
    let bval := fun (w : Nat) (i : Nat) => (castDynVal? (.bv w) (ev i)).getD 0#w
    let ival := fun (i : Nat) => (castDynVal? .int (ev i)).getD 0
    (∀ i < d.nNodes, ∀ nr, d.nodeRec? i = some nr → nr.ar = .inline2 →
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
      d.nodeRec? i = some nr → nr.ar = .pooled → nr.op = NodeOp.bvextract.toUInt16 → nr.a1 = 3 →
      (d.poolForNode i)[nr.a0.toNat]? = some cHi →
      (d.poolForNode i)[nr.a0.toNat + 1]? = some cLo →
      (d.poolForNode i)[nr.a0.toNat + 2]? = some cX →
      cHi.toNat < i → cLo.toNat < i → cX.toNat < i →
      d.nodeSortExt cX.toNat = .bv xw →
      d.natLitAt? cHi.toNat = some hi → d.natLitAt? cLo.toNat = some lo →
      d.nodeSortExt i = .bv (hi - lo + 1) →
      bval (hi - lo + 1) i = BitVec.extractLsb' lo (hi - lo + 1) (bval xw cX.toNat)) := by
  intro bval ival
  refine ⟨fun i hi nr hnr har => ⟨fun hop hc0 hc1 hs1 k hk _ => ?_,
    fun xw k hc0 hc1 hs1 hk => ?_⟩, fun i hi nr cHi cLo cX xw hiN loN hnr har hop ha3
      hp0 hp1 hp2 hc0 hc1 hc2 hsX hhi hlo _ => ?_⟩
  · have hev1 := pureDag_ev_typed hctx (Nat.lt_trans hc1 hi) hs1 (0 : Int)
    have hEq := hIn2 i hi nr .intToBv ⟨.bv k, BitVec.ofInt k (ival nr.a1.toNat)⟩
      hnr har (hop ▸ NodeOp.ofUInt16?_toUInt16 .intToBv) rfl hc0 hc1
      (by rw [hev1]
          exact optBind_nat1 (tm := toTheoryModel M)
            (fun w => ⟨.bv w, BitVec.ofInt w (ival nr.a1.toNat)⟩) hk)
    dsimp only [bval]; rw [hEq, castDynVal?_self]; rfl
  · have hev1 := pureDag_ev_typed hctx (Nat.lt_trans hc1 hi) hs1 0#xw
    have fin {op : NodeOp} {wOut : Nat} {vOut : BitVec wOut}
        (hop : nr.op = op.toUInt16) (hnoT : (op == .dtTester) = false)
        (hp : evalDagPureOp? d M op (d.nodeSortExt i) [nr.a0.toNat, nr.a1.toNat]
          [ev nr.a0.toNat, ⟨.bv xw, bval xw nr.a1.toNat⟩] = some ⟨.bv wOut, vOut⟩) :
        bval wOut i = vOut := by
      have hEq := hIn2 i hi nr op ⟨.bv wOut, vOut⟩ hnr har (hop ▸ NodeOp.ofUInt16?_toUInt16 op)
        hnoT hc0 hc1 (by rw [hev1]; exact hp)
      dsimp only [bval]; rw [hEq, castDynVal?_self]; rfl
    exact ⟨fun hop _ => fin hop rfl (optBind_nat1 (tm := toTheoryModel M)
        (fun n => ⟨.bv (xw + n), BitVec.zeroExtend (xw + n) (bval xw nr.a1.toNat)⟩) hk),
      fun hop _ => fin hop rfl (optBind_nat1 (tm := toTheoryModel M)
        (fun n => ⟨.bv (xw + n), BitVec.signExtend (xw + n) (bval xw nr.a1.toNat)⟩) hk),
      fun hop _ => fin hop rfl (optBind_nat1 (tm := toTheoryModel M)
        (fun n => ⟨.bv (xw * n), BitVec.replicate n (bval xw nr.a1.toNat)⟩) hk),
      fun hop _ => fin hop rfl (optBind_nat1 (tm := toTheoryModel M)
        (fun n => ⟨.bv xw, (bval xw nr.a1.toNat).rotateLeft n⟩) hk),
      fun hop _ => fin hop rfl (optBind_nat1 (tm := toTheoryModel M)
        (fun n => ⟨.bv xw, (bval xw nr.a1.toNat).rotateRight n⟩) hk)⟩
  · have hevX := pureDag_ev_typed hctx (Nat.lt_trans hc2 hi) hsX 0#xw
    have hEq := hExt i hi nr cHi cLo cX
      ⟨.bv (hiN - loN + 1), BitVec.extractLsb' loN (hiN - loN + 1) (bval xw cX.toNat)⟩
      hnr har hop ha3 hp0 hp1 hp2 hc0 hc1 hc2
      (by rw [hevX]
          exact optBind_nat2 (tm := toTheoryModel M)
            (fun hi lo =>
              ⟨.bv (hi - lo + 1), BitVec.extractLsb' lo (hi - lo + 1) (bval xw cX.toNat)⟩)
            hhi hlo)
    dsimp only [bval]; rw [hEq, castDynVal?_self]; rfl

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
  have hctx0 := pureDagEvalCtx_qfBasic hdag M VarEnv.empty
  rcases validateTables?_of_dagTablesWf hdag with ⟨hvt, hnsEq⟩
  have hstrip := evalDagNode_stripCertSteps p c M
  have hSymApp {tid csym : Nat} {nr : NodeRec} (htid : tid < d.nNodes) (hcsym : csym < d.nSyms)
      (hcsym32 : csym < 2 ^ 32) (hnr : d.nodeRec? tid = some nr) (har : nr.ar = .symApp)
      (hop : nr.op = NodeOp.symApp.toUInt16)
      (hp0 : (d.poolForNode tid)[nr.a0.toNat]? = some (UInt32.ofNat csym)) :
      ∃ bArgs, extractBoundedPoolChildren? (d.poolForNode tid) tid (nr.a0.toNat + 1)
        (nr.a1.toNat - 1) = some bArgs ∧
        some (d.evalDagNode M tid VarEnv.empty) =
          ccEvalSymApply M csym
            (bArgs.map fun ⟨k, _⟩ => some (d.evalDagNode M k VarEnv.empty)) := by
    have hnr' : d'.nodeRec? tid = some nr := hnr
    have hop' : d'.nodeOp? tid = some .symApp := by
      unfold DagView.nodeOp?; rw [optBind_some hnr', hop]; exact NodeOp.ofUInt16?_toUInt16 .symApp
    rcases d'.dagWf_evalDagStep?_some_nonBinder hwf' M htid hop' rfl VarEnv.empty with ⟨v, hst, hv⟩
    rcases evalDagStep?_symApp_eq (d := d') hnr' har hop hcsym hcsym32 hp0 hst with ⟨bArgs, hb, hEq⟩
    refine ⟨bArgs, hb, ?_⟩
    have hEq' : some (d.evalDagNode M tid VarEnv.empty) = some ⟨d'.nodeSort tid, v⟩ := by
      change some (dagEvalNode p c M tid VarEnv.empty) = some ⟨d'.nodeSort tid, v⟩
      rw [← hstrip tid VarEnv.empty, hv]
    refine hEq'.trans (hEq.trans ?_)
    congr 1; apply List.map_congr_left; intro ⟨k, _⟩ _
    exact congrArg some (hstrip k VarEnv.empty)
  refine
    { ctx := hctx0
      intHom := isIntHom_evalDagTermVal hdag M VarEnv.empty
      realHom := isRealHom_evalDagTermVal hdag M VarEnv.empty
      bvHom := fun w => isBvHom_evalDagTermVal hdag M w VarEnv.empty
      acBoolAnd := hac.1, acBoolOr := hac.2.1, acBoolXor := hac.2.2.1
      acIntAdd := hac.2.2.2.1, acIntMul := hac.2.2.2.2.1
      acRealAdd := hac.2.2.2.2.2.1, acRealMul := hac.2.2.2.2.2.2.1
      acBv := hac.2.2.2.2.2.2.2
      clauseJust := fun hJ hP hNC => by
        rcases dagClauseJustifies_holdsTerm hdag M hJ hP hNC with h1 | ⟨ct, hLt, hmC, _, hNH⟩
        · exact Or.inl h1
        · exact Or.inr ⟨ct, hLt, hmC, hNH⟩
      symApp := ⟨fun csym v0 => ccEvalSymApply M csym [v0],
        fun csym v0 v1 => ccEvalSymApply M csym [v0, v1],
        fun {_ _ nr _} htid hcsym hcsym32 hnr har hop ha1 hp0 hp1 => by
          rcases hSymApp htid hcsym hcsym32 hnr har hop hp0 with ⟨bArgs, hb, hEq⟩
          have ha1' : nr.a1.toNat - 1 = 1 := by rw [ha1]; rfl
          rcases extractBoundedPoolChildren?_one_inv hp1 (ha1' ▸ hb) with ⟨_, hbEq⟩
          rw [hbEq] at hEq; exact hEq,
        fun {_ _ nr _ _} htid hcsym hcsym32 hnr har hop ha1 hp0 hp1 hp2 => by
          rcases hSymApp htid hcsym hcsym32 hnr har hop hp0 with ⟨bArgs, hb, hEq⟩
          have ha1' : nr.a1.toNat - 1 = 2 := by rw [ha1]; rfl
          rcases extractBoundedPoolChildren?_two_inv hp1 hp2 (ha1' ▸ hb) with ⟨_, _, hbEq⟩
          rw [hbEq] at hEq; exact hEq⟩
      boolConst := fun i _ nr hnr har =>
        ⟨fun hop => by
          have h0 : d.evalDagNode M i VarEnv.empty = ⟨.bool, True⟩ := by
            rw [d.evalDagNode_eq M i VarEnv.empty]; unfold evalDagStep
            rw [evalDagStep?_inline0 hnr har (hop ▸ NodeOp.ofUInt16?_toUInt16 .boolTrue)]; rfl
          unfold DagView.holdsNode; rw [h0]; trivial,
         fun hop => by
          have h0 : d.evalDagNode M i VarEnv.empty = ⟨.bool, False⟩ := by
            rw [d.evalDagNode_eq M i VarEnv.empty]; unfold evalDagStep
            rw [evalDagStep?_inline0 hnr har (hop ▸ NodeOp.ofUInt16?_toUInt16 .boolFalse)]; rfl
          unfold DagView.holdsNode; rw [h0]; exact id⟩
      nodeValidNat := fun i hi nr hnr _ _ _ _ => by
        rcases d.allNodes_node_local_spec hvt hi with
          ⟨r', info, locSorts, locSyms, pref, hr', _, _, _, hpsz, hppfx, _, hls, hvn⟩
        cases Option.some.inj (hr'.symm.trans hnr)
        refine ⟨info, locSorts, locSyms, pref, hpsz, fun c0 hc0 => ?_,
          fun h => (hls h).trans (hnsEq i).symm, hvn⟩
        rcases d.allNodes_node_spec hvt (Nat.lt_trans (hpsz ▸ hc0) hi) with
          ⟨_, _, _, hgetC, hsC, hnC, _⟩
        have hEqC := Option.some.inj ((hppfx.2 c0 hc0).symm.trans hgetC)
        exact ⟨by rw [hEqC, hsC, hnsEq], by rw [hEqC, hnC]⟩
      idxBv := mkIdxBv hctx0
        (fun i _ nr op v hnr har hop _ hc0 hc1 hp => by
          rw [d.evalDagNode_eq M i VarEnv.empty]; unfold evalDagStep
          rw [evalDagStep?_inline2 hnr har hop hc0 hc1, ← hnsEq i, hp]; rfl)
        (fun i _ nr cHi cLo cX v hnr har hop ha3 hp0 hp1 hp2 hc0 hc1 hc2 hp => by
          rw [d.evalDagNode_eq M i VarEnv.empty]; unfold evalDagStep
          have hb3 := extractBoundedPoolChildren?_three_of_some hp0 hp1 hp2 hc0 hc1 hc2
          rw [evalDagStep?_pooled_pure hnr har (hop ▸ NodeOp.ofUInt16?_toUInt16 .bvextract) rfl rfl
            ((show nr.a1.toNat = 3 by rw [ha3]; rfl).symm ▸ hb3)]
          dsimp only [List.map]; rw [← hnsEq i, hp]; rfl) }

public theorem subEvalBundle_fullDtQuant {d : DagView}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo}
    (hvt : validateDagTablesMode? .fullDtQuant d = some (allSorts, allSyms, allNodes))
    (hsb : d.StrictBinders) (M : Model d.sigExt) :
    SubEvalBundle d (toTheoryModel M)
      (fun i => ⟨d.nodeSortExt i, d.evalValExt M i VarEnv.empty⟩)
      (fun i => d.holdsNodeExt M i VarEnv.empty) := by
  have hac := isAcBinHom_evalValExt hvt hsb M VarEnv.empty
  have hctx0 := pureDagEvalCtx_fullDtQuant hvt hsb M VarEnv.empty
  have hevSome (k : Nat) (hk : k < d.nNodes) :
      d.evalNodeExt? M k VarEnv.empty =
        some ⟨d.nodeSortExt k, d.evalValExt M k VarEnv.empty⟩ :=
    (evalNodeExt?_some_of_validate hvt hsb M hk VarEnv.empty).2
  have hSymApp {tid csym : Nat} {nr : NodeRec} (htid : tid < d.nNodes) (hcsym : csym < d.nSyms)
      (hcsym32 : csym < 2 ^ 32) (hnr : d.nodeRec? tid = some nr) (har : nr.ar = .symApp)
      (hop : nr.op = NodeOp.symApp.toUInt16)
      (hp0 : (d.poolForNode tid)[nr.a0.toNat]? = some (UInt32.ofNat csym)) :
      ∃ (bArgs : List { c : Nat // c < tid }) (vals : List (DynVal M.R M.U M.D)),
        extractBoundedPoolChildren? (d.poolForNode tid) tid (nr.a0.toNat + 1)
          (nr.a1.toNat - 1) = some bArgs ∧
        evalBoundedList? (fun y _ => d.evalNodeExt? M y VarEnv.empty) bArgs = some vals ∧
        some (⟨d.nodeSortExt tid, d.evalValExt M tid VarEnv.empty⟩ : DynVal M.R M.U M.D) =
          ccEvalSymApply M csym (vals.map some) := by
    have hst := (hevSome tid htid).symm
    rw [evalNodeExt?_eq d M tid VarEnv.empty] at hst
    exact evalDagStepExt?_symApp_eq hnr har hop hcsym hcsym32 hp0 hst.symm
  refine
    { ctx := hctx0
      intHom := isIntHom_evalValExt hvt hsb M VarEnv.empty
      realHom := isRealHom_evalValExt hvt hsb M VarEnv.empty
      bvHom := fun w => isBvHom_evalValExt hvt hsb M w VarEnv.empty
      acBoolAnd := hac.1, acBoolOr := hac.2.1, acBoolXor := hac.2.2.1
      acIntAdd := hac.2.2.2.1, acIntMul := hac.2.2.2.2.1
      acRealAdd := hac.2.2.2.2.2.1, acRealMul := hac.2.2.2.2.2.2.1
      acBv := hac.2.2.2.2.2.2.2
      clauseJust := fun hJ hP hNC => by
        rcases dagClauseJustifies_holdsExt hvt hsb M hJ hP hNC with h1 | ⟨ct, hLt, hmC, _, hNH⟩
        · exact Or.inl h1
        · exact Or.inr ⟨ct, hLt, hmC, hNH⟩
      symApp := ⟨fun csym v0 => ccEvalSymApply M csym [v0],
        fun csym v0 v1 => ccEvalSymApply M csym [v0, v1],
        fun {_ _ nr _} htid hcsym hcsym32 hnr har hop ha1 hp0 hp1 => by
          rcases hSymApp htid hcsym hcsym32 hnr har hop hp0 with ⟨bArgs, vals, hb, hvs, hEq⟩
          have ha1' : nr.a1.toNat - 1 = 1 := by rw [ha1]; rfl
          rcases extractBoundedPoolChildren?_one_inv hp1 (ha1' ▸ hb) with ⟨ha0Lt, hbEq⟩
          rw [hbEq] at hvs
          simp only [evalBoundedList?, hevSome _ (Nat.lt_trans ha0Lt htid),
            Bind.bind, Option.bind, Option.some.injEq] at hvs
          rw [← hvs] at hEq; exact hEq,
        fun {_ _ nr _ _} htid hcsym hcsym32 hnr har hop ha1 hp0 hp1 hp2 => by
          rcases hSymApp htid hcsym hcsym32 hnr har hop hp0 with ⟨bArgs, vals, hb, hvs, hEq⟩
          have ha1' : nr.a1.toNat - 1 = 2 := by rw [ha1]; rfl
          rcases extractBoundedPoolChildren?_two_inv hp1 hp2 (ha1' ▸ hb) with ⟨ha0Lt, ha1Lt, hbEq⟩
          rw [hbEq] at hvs
          simp only [evalBoundedList?, hevSome _ (Nat.lt_trans ha0Lt htid),
            hevSome _ (Nat.lt_trans ha1Lt htid), Bind.bind, Option.bind, Option.some.injEq] at hvs
          rw [← hvs] at hEq; exact hEq⟩
      boolConst := fun i hi nr hnr har =>
        ⟨fun hop => by
          have hst := (evalNodeExt?_eq d M i VarEnv.empty).symm.trans (hevSome i hi)
          rw [evalDagStepExt?_inline0 hnr har (hop ▸ NodeOp.ofUInt16?_toUInt16 .boolTrue)] at hst
          have hdh : dynHolds (R := M.R) (U := M.U) (D := M.D)
              ⟨d.nodeSortExt i, d.evalValExt M i VarEnv.empty⟩ = True :=
            congrArg dynHolds (Option.some.inj hst).symm
          rw [holdsNodeExt_iff_dynHolds hvt hsb M hi VarEnv.empty, hdh]; trivial,
         fun hop => by
          have hst := (evalNodeExt?_eq d M i VarEnv.empty).symm.trans (hevSome i hi)
          rw [evalDagStepExt?_inline0 hnr har (hop ▸ NodeOp.ofUInt16?_toUInt16 .boolFalse)] at hst
          have hdh : dynHolds (R := M.R) (U := M.U) (D := M.D)
              ⟨d.nodeSortExt i, d.evalValExt M i VarEnv.empty⟩ = False :=
            congrArg dynHolds (Option.some.inj hst).symm
          rw [holdsNodeExt_iff_dynHolds hvt hsb M hi VarEnv.empty, hdh]; exact id⟩
      nodeValidNat := fun i hi nr hnr hnoT hnoU hnoSR hnoSA => by
        rcases allNodes_full_local_spec hvt hi with
          ⟨r', info, locSorts, locSyms, _, pref, hr', _, _, _, hpsz, hppfx, _, hls, hrec⟩
        cases Option.some.inj (hr'.symm.trans hnr)
        rcases validateNodeRecMode?_full_meta hrec with ⟨_, _, _, _, _, _, hfb, _⟩
        refine ⟨info, locSorts, locSyms, pref, hpsz, fun c0 hc0 => ?_, hls,
          hfb hnoT hnoU hnoSR hnoSA⟩
        rcases allNodes_full_local_spec hvt (Nat.lt_trans (hpsz ▸ hc0) hi) with
          ⟨_, _, _, _, _, _, _, hgetC, hsC, hnC, _, _, _, _, _⟩
        have hEqC := Option.some.inj ((hppfx.2 c0 hc0).symm.trans hgetC)
        exact ⟨by rw [hEqC, hsC], by rw [hEqC, hnC]⟩
      idxBv := mkIdxBv hctx0
        (fun i hi nr op v hnr har hop hnoT hc0 hc1 hp => by
          have hst := (evalNodeExt?_eq d M i VarEnv.empty).symm.trans (hevSome i hi)
          have hstep := evalDagStepExt?_inline2 (ih := fun y _ env' => d.evalNodeExt? M y env')
            hnr har hop hnoT hc0 hc1
            (hevSome _ (Nat.lt_trans hc0 hi)) (hevSome _ (Nat.lt_trans hc1 hi))
          exact (Option.some.inj (hp.symm.trans (hstep.symm.trans hst))).symm)
        (fun i hi nr cHi cLo cX v hnr har hop ha3 hp0 hp1 hp2 hc0 hc1 hc2 hp => by
          have hst := (evalNodeExt?_eq d M i VarEnv.empty).symm.trans (hevSome i hi)
          have hb3 := extractBoundedPoolChildren?_three_of_some hp0 hp1 hp2 hc0 hc1 hc2
          have hvs : evalBoundedList? (fun y _ => d.evalNodeExt? M y VarEnv.empty)
              [⟨cHi.toNat, hc0⟩, ⟨cLo.toNat, hc1⟩, ⟨cX.toNat, hc2⟩] =
              some [⟨d.nodeSortExt cHi.toNat, d.evalValExt M cHi.toNat VarEnv.empty⟩,
                    ⟨d.nodeSortExt cLo.toNat, d.evalValExt M cLo.toNat VarEnv.empty⟩,
                    ⟨d.nodeSortExt cX.toNat, d.evalValExt M cX.toNat VarEnv.empty⟩] := by
            simp only [evalBoundedList?, hevSome _ (Nat.lt_trans hc0 hi),
              hevSome _ (Nat.lt_trans hc1 hi), hevSome _ (Nat.lt_trans hc2 hi),
              Bind.bind, Option.bind]
          have hstep := evalDagStepExt?_pooled_pure hnr har
            (hop ▸ NodeOp.ofUInt16?_toUInt16 .bvextract) rfl rfl
            ((show nr.a1.toNat = 3 by rw [ha3]; rfl).symm ▸ hb3) hvs
          exact (Option.some.inj (hp.symm.trans (hstep.symm.trans hst))).symm) }

/-! ## 3. Evaluator-Agnostic Equality, Disequality & Arithmetic Comparison Inversions -/

section Inversions

variable {d : DagView} {tm : TheoryModel} {ev : Nat → DynVal tm.R tm.U tm.D} {holds : Nat → Prop}

private theorem eqLike2_sorts {p : Array ValidNodeInfo} {a0 a1 : Nat} {ret : SmtSort}
    (h0 : a0 < p.size) (h1 : a1 < p.size)
    (h : (match ([a0, a1].map fun c => if h : c < p.size then p[c].sort else .bool) with
      | s0 :: s1 :: rs => allEqSort s0 (s1 :: rs) && ret == .bool | _ => false) = true) :
    p[a0].sort = p[a1].sort := by
  simp only [List.map_cons, List.map_nil, h0, h1, ↓reduceDIte, allEqSort,
    Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.symm

private theorem eval_eq2 {tm : TheoryModel} {σ : SmtSort} (x0 x1 : Value tm.R tm.U tm.D σ) :
    (do let xs ← castDynList? σ ([⟨σ, x0⟩, ⟨σ, x1⟩] : List (DynVal tm.R tm.U tm.D))
        match xs with
        | [a, b] => (some ⟨.bool, a = b⟩ : Option (DynVal tm.R tm.U tm.D))
        | _ => some ⟨.bool, Core.smtEqChain xs⟩) = some ⟨.bool, x0 = x1⟩ := by
  simp only [castDynList?, castDynVal?_self, Bind.bind, Option.bind]

private theorem eval_distinct2 {tm : TheoryModel} {σ : SmtSort} (x0 x1 : Value tm.R tm.U tm.D σ) :
    (do let xs ← castDynList? σ ([⟨σ, x0⟩, ⟨σ, x1⟩] : List (DynVal tm.R tm.U tm.D))
        (some ⟨.bool, Core.smtDistinct xs⟩ : Option (DynVal tm.R tm.U tm.D))) =
      some ⟨.bool, Core.smtDistinct [x0, x1]⟩ := by
  simp only [castDynList?, castDynVal?_self, Bind.bind, Option.bind]

private theorem eval_binCast2 (tm : TheoryModel) (sA sR : SmtSort)
    (f : Value tm.R tm.U tm.D sA → Value tm.R tm.U tm.D sA → Value tm.R tm.U tm.D sR)
    (x0 x1 : Value tm.R tm.U tm.D sA) :
    Option.casesOn (castDynList? sA ([⟨sA, x0⟩, ⟨sA, x1⟩] : List (DynVal tm.R tm.U tm.D)))
      (none : Option (DynVal tm.R tm.U tm.D))
      (fun xs => List.casesOn xs none fun a t1 =>
        List.casesOn t1 none fun b t2 => List.casesOn t2 (some ⟨sR, f a b⟩) fun _ _ => none) =
      some ⟨sR, f x0 x1⟩ := by
  simp only [castDynList?, castDynVal?_self, Bind.bind, Option.bind]

private theorem pureDag_eqLike_vals (hctx : PureDagEvalCtx d tm ev holds)
    {i : Nat} {nr : NodeRec} (op : NodeOp) (hr : d.nodeRec? i = some nr)
    (har : nr.ar = .inline2) (hop : nr.op = op.toUInt16) (hnT : op ≠ .dtTester)
    (hEqLike : ∀ (pref : Array ValidNodeInfo) (h0 : nr.a0.toNat < pref.size)
      (h1 : nr.a1.toNat < pref.size),
      checkOpTypingB pref op [nr.a0.toNat, nr.a1.toNat] (d.nodeSortExt i) = true →
      pref[nr.a0.toNat].sort = pref[nr.a1.toNat].sort) :
    let σ := d.nodeSortExt nr.a0.toNat
    i < d.nNodes ∧ nr.a0.toNat < i ∧ nr.a1.toNat < i ∧
      NodeOp.ofUInt16? nr.op = some op ∧ σ = d.nodeSortExt nr.a1.toNat ∧
      ∃ x0 x1 : Value tm.R tm.U tm.D σ, ev nr.a0.toNat = ⟨σ, x0⟩ ∧ ev nr.a1.toNat = ⟨σ, x1⟩ := by
  have hi := nodeRec?_some_lt hr
  have hopS : NodeOp.ofUInt16? nr.op = some op := hop ▸ NodeOp.ofUInt16?_toUInt16 op
  rcases pureDag_in2_spec hctx hi hr har hopS hnT with ⟨hc0, hc1, pref, hpsz, hprefS, hty⟩
  have h0P : nr.a0.toNat < pref.size := hpsz.symm ▸ hc0
  have h1P : nr.a1.toNat < pref.size := hpsz.symm ▸ hc1
  have hsEq : d.nodeSortExt nr.a0.toNat = d.nodeSortExt nr.a1.toNat :=
    (hprefS _ h0P).symm.trans ((hEqLike pref h0P h1P hty).trans (hprefS _ h1P))
  rcases castDynVal?_of_fst (hctx.sortEq _ (Nat.lt_trans hc0 hi)) with ⟨x0, _, hdv0⟩
  rcases castDynVal?_of_fst ((hctx.sortEq _ (Nat.lt_trans hc1 hi)).trans hsEq.symm) with
    ⟨x1, _, hdv1⟩
  exact ⟨hi, hc0, hc1, hopS, hsEq, x0, x1, hdv0, hdv1⟩

public theorem pureDag_holds_eq_any (hctx : PureDagEvalCtx d tm ev holds)
    {i : Nat} {nr : NodeRec} (hr : d.nodeRec? i = some nr)
    (har : nr.ar = .inline2) (hop : nr.op = NodeOp.eq.toUInt16) :
    nr.a0.toNat < i ∧ nr.a1.toNat < i ∧
      d.nodeSortExt nr.a0.toNat = d.nodeSortExt nr.a1.toNat ∧
      (holds i ↔ ev nr.a0.toNat = ev nr.a1.toNat) := by
  rcases pureDag_eqLike_vals hctx .eq hr har hop (by decide) (fun _ => eqLike2_sorts) with
    ⟨hi, hc0, hc1, hopS, hsEq, x0, x1, hdv0, hdv1⟩
  have hevI := hctx.in2Eq i hi nr .eq ⟨.bool, x0 = x1⟩ hr har hopS (by decide) rfl hc0 hc1
    (by rw [hdv0, hdv1]; exact eval_eq2 x0 x1)
  refine ⟨hc0, hc1, hsEq, ?_⟩
  rw [hctx.holdsEq i hi, hevI, hdv0, hdv1]
  exact ⟨fun h => h ▸ rfl, fun h => eq_of_heq (Sigma.mk.inj h).2⟩

public theorem pureDag_holds_distinct_any (hctx : PureDagEvalCtx d tm ev holds)
    {i : Nat} {nr : NodeRec} (hr : d.nodeRec? i = some nr)
    (har : nr.ar = .inline2) (hop : nr.op = NodeOp.distinct.toUInt16) :
    nr.a0.toNat < i ∧ nr.a1.toNat < i ∧
      d.nodeSortExt nr.a0.toNat = d.nodeSortExt nr.a1.toNat ∧
      (holds i ↔ ev nr.a0.toNat ≠ ev nr.a1.toNat) := by
  rcases pureDag_eqLike_vals hctx .distinct hr har hop (by decide) (fun _ => eqLike2_sorts) with
    ⟨hi, hc0, hc1, hopS, hsEq, x0, x1, hdv0, hdv1⟩
  have hevI := hctx.in2Eq i hi nr .distinct ⟨.bool, Core.smtDistinct [x0, x1]⟩
    hr har hopS (by decide) rfl hc0 hc1 (by rw [hdv0, hdv1]; exact eval_distinct2 x0 x1)
  refine ⟨hc0, hc1, hsEq, ?_⟩
  rw [hctx.holdsEq i hi, hevI, hdv0, hdv1]
  dsimp only [dynHolds]; rw [Core.distinct_two]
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
  have matchOp {k : Nat} {op16 : UInt16} {R : DynVal tm.R tm.U tm.D → DynVal tm.R tm.U tm.D → Prop}
      (hSym : ∀ x y, R x y ↔ R y x)
      (hH : ∀ {nr}, d.nodeRec? k = some nr → nr.ar = .inline2 → nr.op = op16 →
        (holds k ↔ R (ev nr.a0.toNat) (ev nr.a1.toNat)))
      (he : subEqMatchesB d k t1 t2 op16 = true) : holds k ↔ R (ev t1.toNat) (ev t2.toNat) := by
    unfold subEqMatchesB at he
    cases hr : d.nodeRec? k with
    | none => simp [hr] at he
    | some nr =>
      rw [hr] at he; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at he
      have hiff := hH hr ((arityCode_beq_iff _ _).mp he.1.1) he.1.2
      rcases he.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hiff
      · exact hiff.trans (hSym _ _)
  have eqMatch {k : Nat} :=
    matchOp (k := k) (R := (· = ·)) (fun _ _ => eq_comm)
      (fun hr har hop => (pureDag_holds_eq_any hctx hr har hop).2.2.2)
  unfold subLitJustifiesEqB at hm
  cases isDiseq with
  | false => simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true] at hm ⊢; exact eqMatch hm
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hm ⊢
    by_cases hd : subEqMatchesB d tid t1 t2 NodeOp.distinct.toUInt16 = true
    · exact matchOp (R := (· ≠ ·)) (fun _ _ => ne_comm)
        (fun hr har hop => (pureDag_holds_distinct_any hctx hr har hop).2.2.2) hd
    · simp only [hd, Bool.false_eq_true, ↓reduceIte] at hm
      cases hun : subUnwrapNot? d tid with
      | none => simp [hun] at hm
      | some inner =>
        rw [hun] at hm; simp only [Bool.and_eq_true] at hm
        exact (pureDag_unwrapNot_holds hctx hun).2.2.2.2.trans (not_congr (eqMatch hm.2))

private theorem pureDag_holds_cmp2 (hctx : PureDagEvalCtx d tm ev holds)
    {i : Nat} {nr : NodeRec} (σ : SmtSort) (defV : Value tm.R tm.U tm.D σ)
    (hr : d.nodeRec? i = some nr) (har : nr.ar = .inline2)
    (hs0 : d.nodeSortExt nr.a0.toNat = σ) (hs1 : d.nodeSortExt nr.a1.toNat = σ)
    (op : NodeOp) (P : Prop) (hop : nr.op = op.toUInt16)
    (hnT : op ≠ .dtTester) (hni : isIndexedPureOp op = false)
    (hevOp : evalTheoryOp? tm op (d.nodeSortExt i)
      [⟨σ, (castDynVal? σ (ev nr.a0.toNat)).getD defV⟩,
       ⟨σ, (castDynVal? σ (ev nr.a1.toNat)).getD defV⟩] = some ⟨.bool, P⟩) :
    holds i ↔ P := by
  have hi := nodeRec?_some_lt hr
  have hopS : NodeOp.ofUInt16? nr.op = some op := hop ▸ NodeOp.ofUInt16?_toUInt16 op
  rcases pureDag_in2_spec hctx hi hr har hopS hnT with ⟨hc0, hc1, _, _, _, _⟩
  have hevI := hctx.in2Eq i hi nr op ⟨.bool, P⟩ hr har hopS hnT hni hc0 hc1
    (by rw [pureDag_ev_typed hctx (Nat.lt_trans hc0 hi) hs0 defV,
            pureDag_ev_typed hctx (Nat.lt_trans hc1 hi) hs1 defV]; exact hevOp)
  exact (hctx.holdsEq i hi).trans (by rw [hevI]; rfl)

public theorem pureDag_holds_intCmp_iff (hctx : PureDagEvalCtx d tm ev holds)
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
  rcases hopOk with hop | hop | hop | hop | hop
  · rw [hop, ite_eq_left rfl]
    exact pureDag_holds_cmp2 hctx .int 0 hr har hs0 hs1 .intLe (a ≤ b) hop (by decide) rfl
      (eval_binCast2 tm .int .bool Ints.intLe a b)
  · rw [hop, ite_eq_right (by decide), ite_eq_left rfl]
    exact pureDag_holds_cmp2 hctx .int 0 hr har hs0 hs1 .intLt (a < b) hop (by decide) rfl
      (eval_binCast2 tm .int .bool Ints.intLt a b)
  · rw [hop, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]
    exact pureDag_holds_cmp2 hctx .int 0 hr har hs0 hs1 .intGe (b ≤ a) hop (by decide) rfl
      (eval_binCast2 tm .int .bool Ints.intGe a b)
  · rw [hop, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_left rfl]
    exact pureDag_holds_cmp2 hctx .int 0 hr har hs0 hs1 .intGt (b < a) hop (by decide) rfl
      (eval_binCast2 tm .int .bool Ints.intGt a b)
  · rcases pureDag_holds_eq_any hctx hr har hop with ⟨hc0, hc1, _, hiff⟩
    have hEq := pureDag_ev_eq_typed_iff hctx (Nat.lt_trans hc0 hi) (Nat.lt_trans hc1 hi) hs0 hs1 0
    rw [hop, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_right (by decide)]
    exact ⟨fun h => ⟨rfl, hEq.mp (hiff.mp h)⟩, fun h => hiff.mpr (hEq.mpr h.2)⟩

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
  rcases hopOk with hop | hop | hop | hop | hop
  · rw [hop, ite_eq_left rfl]
    exact pureDag_holds_cmp2 hctx .real 0 hr har hs0 hs1 .realLe (a ≤ b) hop (by decide) rfl
      (eval_binCast2 tm .real .bool Reals.realLe a b)
  · rw [hop, ite_eq_right (by decide), ite_eq_left rfl]
    exact pureDag_holds_cmp2 hctx .real 0 hr har hs0 hs1 .realLt (a < b) hop (by decide) rfl
      (eval_binCast2 tm .real .bool Reals.realLt a b)
  · rw [hop, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]
    exact pureDag_holds_cmp2 hctx .real 0 hr har hs0 hs1 .realGe (b ≤ a) hop (by decide) rfl
      (eval_binCast2 tm .real .bool Reals.realGe a b)
  · rw [hop, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_left rfl]
    exact pureDag_holds_cmp2 hctx .real 0 hr har hs0 hs1 .realGt (b < a) hop (by decide) rfl
      (eval_binCast2 tm .real .bool Reals.realGt a b)
  · rcases pureDag_holds_eq_any hctx hr har hop with ⟨hc0, hc1, _, hiff⟩
    have hEq := pureDag_ev_eq_typed_iff hctx (Nat.lt_trans hc0 hi) (Nat.lt_trans hc1 hi)
      hs0 hs1 (0 : tm.R)
    rw [hop, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_right (by decide)]
    exact ⟨fun h => ⟨rfl, hEq.mp (hiff.mp h)⟩, fun h => hiff.mpr (hEq.mpr h.2)⟩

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

private theorem cc_w32_at {ps : List (BitVec 32)} {k : Nat} (hk : k < ps.length) :
    CC.w32 (Nat.shiftRight (CC.stream32 ps) (32 * k)) = (ps.getD k 0#32).toNat := by
  have h := CC.w32_shiftRight_stream32 ps 0 k hk
  simp only [Nat.mul_zero, Nat.add_zero] at h
  rw [h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]

private theorem cc_drop32_shiftRight (x base : Nat) :
    CC.drop32 (Nat.shiftRight x (32 * base)) = Nat.shiftRight x (32 * (base + 1)) := by
  unfold CC.drop32; rw [Linarith.shiftRight_add_eq]; congr 1

private theorem cc_pair_bounds {base c len : Nat} (h : base + 2 * (c + 1) ≤ len) :
    base < len ∧ base + 1 < len := by
  have h1 : base + 1 < base + 2 * (c + 1) :=
    Nat.add_lt_add_left (Nat.lt_of_lt_of_le (by decide : 1 < 2)
      (Nat.le_mul_of_pos_right 2 (Nat.succ_pos c))) base
  exact ⟨Nat.lt_of_lt_of_le (Nat.lt_succ_self base) (Nat.le_trans (Nat.le_of_lt h1) h),
    Nat.lt_of_lt_of_le h1 h⟩

private theorem add_two_mul_succ (base k : Nat) : base + 2 * (k + 1) = base + 2 + 2 * k := by
  rw [Nat.mul_succ, Nat.add_comm (2 * k) 2, Nat.add_assoc]

private theorem cc_eqsLoopLastK_of_all {Sorts : Nat → Type}
    (vals : CC.BinTrie (Option (Σ s' : Nat, Sorts s'))) (ps : List (BitVec 32)) :
    ∀ (c base : Nat), base + 2 * (c + 1) ≤ ps.length →
      (∀ k ≤ c, vals.getK none (ps.getD (base + 2 * k) 0#32).toNat =
        vals.getK none (ps.getD (base + 2 * k + 1) 0#32).toNat) →
      CC.eqsLoopLastK vals c (Nat.shiftRight (CC.stream32 ps) (32 * base))
  | 0, base, hlen, hall => by
    rcases cc_pair_bounds hlen with ⟨hb0, hb1⟩
    show vals.getK none (CC.w32 _) = vals.getK none (CC.w32 (CC.drop32 _))
    rw [cc_w32_at hb0, cc_drop32_shiftRight, cc_w32_at hb1]; exact hall 0 (Nat.le_refl 0)
  | c + 1, base, hlen, hall => by
    rcases cc_pair_bounds hlen with ⟨hb0, hb1⟩
    refine ⟨?_, ?_⟩
    · rw [cc_w32_at hb0, cc_drop32_shiftRight, cc_w32_at hb1]; exact hall 0 (Nat.zero_le _)
    · rw [Linarith.shiftRight_add_eq, (Nat.mul_add 32 base 2).symm]
      exact cc_eqsLoopLastK_of_all vals ps c (base + 2) (add_two_mul_succ base (c + 1) ▸ hlen)
        fun k hk => add_two_mul_succ base k ▸ hall (k + 1) (Nat.succ_le_succ hk)

private theorem cc_diseqsLoopLastK_of_all {Sorts : Nat → Type}
    (vals : CC.BinTrie (Option (Σ s' : Nat, Sorts s'))) (ps : List (BitVec 32)) :
    ∀ (c base : Nat), base + 2 * (c + 1) ≤ ps.length →
      (∀ k ≤ c, vals.getK none (ps.getD (base + 2 * k) 0#32).toNat ≠
        vals.getK none (ps.getD (base + 2 * k + 1) 0#32).toNat) →
      CC.diseqsLoopLastK vals c (Nat.shiftRight (CC.stream32 ps) (32 * base))
  | 0, base, hlen, hall => by
    rcases cc_pair_bounds hlen with ⟨hb0, hb1⟩
    show vals.getK none (CC.w32 _) ≠ vals.getK none (CC.w32 (CC.drop32 _))
    rw [cc_w32_at hb0, cc_drop32_shiftRight, cc_w32_at hb1]; exact hall 0 (Nat.le_refl 0)
  | c + 1, base, hlen, hall => by
    rcases cc_pair_bounds hlen with ⟨hb0, hb1⟩
    refine ⟨?_, ?_⟩
    · rw [cc_w32_at hb0, cc_drop32_shiftRight, cc_w32_at hb1]; exact hall 0 (Nat.zero_le _)
    · rw [Linarith.shiftRight_add_eq, (Nat.mul_add 32 base 2).symm]
      exact cc_diseqsLoopLastK_of_all vals ps c (base + 2) (add_two_mul_succ base (c + 1) ▸ hlen)
        fun k hk => add_two_mul_succ base k ▸ hall (k + 1) (Nat.succ_le_succ hk)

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
  have hNodesLe : 6 + 4 * args.nCcNodes ≤ ps.length :=
    hPsLen ▸ Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  have hwHdr (idx : Nat) (hi : idx < 6) :
      CC.w32 (Nat.shiftRight (CC.stream32 ps) (32 * idx)) = (ps.getD idx 0#32).toNat :=
    cc_w32_at (Nat.lt_of_lt_of_le hi (Nat.le_trans (Nat.le_add_right 6 _) hNodesLe))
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
    | zero => intro idx tbl hsum hinv u hu; exact hinv u (Nat.add_zero idx ▸ hsum ▸ hu)
    | succ rem ih =>
      intro idx tbl hsum hinv u hu
      have hidxLt : idx < args.nCcNodes :=
        hsum ▸ Nat.lt_add_of_pos_right (Nat.succ_pos rem)
      have hstep : CC.evalNodesLoopK ctx (rem + 1) idx
            (Nat.shiftRight (CC.stream32 ps) (32 * (6 + 4 * idx))) tbl =
          CC.evalNodesLoopK ctx rem (idx + 1)
            (Nat.shiftRight (CC.stream32 ps) (32 * (6 + 4 * (idx + 1))))
            (CC.BinTrie.setK none (CC.evalNodeStepK ctx
              (Nat.shiftRight (CC.stream32 ps) (32 * (6 + 4 * idx))) tbl) idx tbl) := by
        show CC.evalNodesLoopK ctx rem (idx + 1)
          (Nat.shiftRight (Nat.shiftRight (CC.stream32 ps) (32 * (6 + 4 * idx))) 128) _ = _
        rw [Linarith.shiftRight_add_eq,
          show 32 * (6 + 4 * idx) + 128 = 32 * (6 + 4 * (idx + 1)) by
            rw [Nat.mul_succ 4 idx, ← Nat.add_assoc, Nat.mul_add 32 _ 4]]
      rw [hstep]
      have hsum' : idx + 1 + rem = args.nCcNodes := by
        rw [Nat.add_assoc, Nat.add_comm 1 rem, ← Nat.add_assoc]; exact hsum
      apply ih (idx + 1) _ hsum' ?_ u hu
      intro j hj
      rw [CC.BinTrie.getK_setK none _ (Nat.lt_trans hidxLt hnLt) j tbl]
      by_cases hje : j = idx; rotate_left
      · simp only [hje, ↓reduceIte]
        exact hinv j (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hj) hje)
      subst hje; simp only [↓reduceIte]
      have h4off (off : Nat) (ho : off < 4) : 6 + 4 * j + off < ps.length :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left ho _)
          (Nat.le_trans (by
            rw [Nat.add_assoc, ← Nat.mul_succ 4 j]
            exact Nat.add_le_add_left (Nat.mul_le_mul_left 4 hidxLt) 6) hNodesLe)
      have hword (bits off : Nat) (hb : bits = 32 * off) (ho : off < 4) :
          CC.w32 (Nat.shiftRight (Nat.shiftRight (CC.stream32 ps) (32 * (6 + 4 * j))) bits) =
            (ps.getD (6 + 4 * j + off) 0#32).toNat := by
        rw [hb, Linarith.shiftRight_add_eq, (Nat.mul_add 32 (6 + 4 * j) off).symm]
        exact cc_w32_at (h4off off ho)
      have hw0 : CC.w32 (Nat.shiftRight (CC.stream32 ps) (32 * (6 + 4 * j))) =
          (ps.getD (6 + 4 * j) 0#32).toNat := by simpa using hword 0 0 rfl (by decide)
      have hfn (sym : Nat) (hs : sym < d.nSyms) :
          ctx.funs.get sym = CC.FunEntry.mk 0 0 0 (fn1 sym) (fn2 sym) :=
        rarrayOfFn_get _ (Nat.le_of_lt hs)
      unfold CC.evalNodeStepK; dsimp only
      rw [hw0, hword 32 1 rfl (by decide), hword 64 2 rfl (by decide), hword 96 3 rfl (by decide)]
      rcases hNodes j hidxLt with ⟨htidLt, ⟨htag, hcsym⟩ |
        ⟨htag, hca0, hsymLt, _, nr, _, _, hnr, har, hop, ha1, hp0, hp1⟩ |
        ⟨htag, hca0, hca1, hsymLt, _, nr, _, _, hnr, har, hop, ha1, hp0, hp1, hp2⟩⟩
      · simp only [htag, Nat.beq_refl]; dsimp only [ctx, mkBundleCcCtx]
        rw [rarrayOfFn_get _ (Nat.le_of_lt (hcsym.symm ▸ htidLt)), hcsym]
      · simp only [htag, show Nat.beq 1 0 = false from rfl, show Nat.beq 1 1 = true from rfl]
        rw [hinv _ hca0, hfn _ hsymLt]; simp only [↓reduceDIte]
        rw [← hApp1 htidLt hsymLt (ps.getD (6 + 4 * j + 1) 0#32).isLt hnr har hop ha1 hp0 hp1]
      · simp only [htag, show Nat.beq 2 0 = false from rfl, show Nat.beq 2 1 = false from rfl]
        rw [hinv _ hca0, hinv _ hca1, hfn _ hsymLt]; simp only [↓reduceDIte]
        rw [← hApp2 htidLt hsymLt (ps.getD (6 + 4 * j + 1) 0#32).isLt hnr har hop ha1 hp0 hp1 hp2]
  have hevAll (u : Nat) (hu : u < args.nCcNodes) :
      (CC.evalNodesK ctx (CC.stream32 ps)).getK none u =
        some ⟨0, some (ev (mapTids.getD u 0).toNat)⟩ := by
    unfold CC.evalNodesK CC.probNodesStartK
    rw [hNN, show (192 : Nat) = 32 * (6 + 4 * 0) from rfl]
    exact hloop args.nCcNodes 0 .empty (Nat.zero_add _)
      (fun _ h => absurd h (Nat.not_lt_zero _)) u hu
  have justEq {t1 t2 : UInt32}
      (hJ : DagClauseJustifies d premTerms step.header.concl
        (fun ft => subLitJustifiesEqB d ft t1 t2 false = true)
        (fun ct => subLitJustifiesEqB d ct t1 t2 true = true)) :
      ev t1.toNat = ev t2.toNat := by
    rcases hB.clauseJust hJ hPrems hNotConcl with ⟨ft, _, hm, hH⟩ | ⟨ct, _, hm, hNH⟩
    · exact (pureDag_subLitJustifiesEq_holds hB.ctx hm).mp hH
    · exact Classical.not_not.mp fun h => hNH ((pureDag_subLitJustifiesEq_holds hB.ctx hm).mpr h)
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
        rw [Nat.mul_add, ← Nat.mul_assoc]; rfl]
      apply cc_eqsLoopLastK_of_all _ ps c (6 + 4 * args.nCcNodes)
        (hPsLen ▸ hne ▸ Nat.le_add_right _ _)
      intro k hk
      rcases hEqs k (hne ▸ Nat.lt_succ_of_le hk) with ⟨hL, hR, hJ⟩
      rw [hevAll _ hL, hevAll _ hR, justEq hJ]
  rcases hGoal with ⟨hndPos, hDiseqs⟩ | ⟨hndZero, hglLt, hgrLt, hGoalJ⟩
  · have hdHold : CC.diseqsHoldK ctx (CC.stream32 ps) := by
      unfold CC.diseqsHoldK CC.probDiseqsStartK; rw [hND, hNN, hNE]
      cases hnd : (ps.getD 3 0#32).toNat with
      | zero => rw [hnd] at hndPos; exact absurd hndPos (Nat.lt_irrefl 0)
      | succ c =>
        rw [show Nat.add 192 (Nat.add (Nat.mul 128 args.nCcNodes)
              (Nat.mul 64 (ps.getD 2 0#32).toNat)) =
            32 * (6 + 4 * args.nCcNodes + 2 * (ps.getD 2 0#32).toNat) by
          rw [Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc, Nat.add_assoc]; rfl]
        apply cc_diseqsLoopLastK_of_all _ ps c
          (6 + 4 * args.nCcNodes + 2 * (ps.getD 2 0#32).toNat) (hPsLen ▸ hnd ▸ Nat.le_refl _)
        intro j hj
        rcases hDiseqs j (hnd ▸ Nat.lt_succ_of_le hj) with ⟨hL, hR, hJ⟩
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

private theorem unwrap_lit_pol {d : DagView} {tm : TheoryModel}
    {ev : Nat → DynVal tm.R tm.U tm.D} {holds : Nat → Prop}
    (hctx : PureDagEvalCtx d tm ev holds)
    {tid curTid : Nat} {neg effNeg : Bool} {P : Prop}
    (hunw : (curTid = tid ∧ effNeg = neg) ∨
      (∃ inner, subUnwrapNot? d tid = some inner ∧ inner ≠ noneId ∧
        curTid = inner.toNat ∧ effNeg = !neg))
    (hiff : holds curTid ↔ P) (hLit : if neg then ¬ holds tid else holds tid) :
    if effNeg then ¬ P else P := by
  rcases hunw with ⟨rfl, rfl⟩ | ⟨inner, hun, _, rfl, rfl⟩
  · cases effNeg <;> simp only [Bool.false_eq_true, ↓reduceIte] at hLit ⊢
    · exact hiff.mp hLit
    · exact fun ha => hLit (hiff.mpr ha)
  · have hnot := (pureDag_unwrapNot_holds hctx hun).2.2.2.2
    cases neg <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte] at hLit ⊢
    · exact fun ha => (hnot.mp hLit) (hiff.mpr ha)
    · exact hiff.mp (Classical.not_not.mp fun hn => hLit (hnot.mpr hn))

private theorem ordEdge_le_of_lfk {R : Type} [Ring R] [LE R] [LT R] [Std.IsPreorder R]
    [OrderedAdd R] {x y : R} {k : Int}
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
          AddCommMonoid.add_comm (-c) y, AddCommMonoid.add_assoc y, ← AddCommMonoid.add_assoc (-y)],
      AddCommGroup.neg_add_cancel, AddCommGroup.neg_add_cancel,
      AddCommMonoid.add_zero, AddCommMonoid.add_zero]
  rwa [hlhs, AddCommMonoid.zero_add] at hadd

private def lfkCtxOf {α : Type} [OfNat α 1] (f : Nat → α) (vmapTids : List UInt32) :
    Linarith.Context α :=
  rarrayOfFn (fun v => if v == 0 then (1 : α) else f (vmapTids.getD (v - 1) 0).toNat)
    (1 + vmapTids.length)

private theorem lfkCtxOf_zero {α : Type} [OfNat α 1] (f : Nat → α) (vmapTids : List UInt32) :
    (lfkCtxOf f vmapTids).get 0 = 1 := rarrayOfFn_get _ (Nat.zero_le _)

private theorem lfkCtxOf_succ {α : Type} [OfNat α 1] (f : Nat → α) {vmapTids : List UInt32}
    (v : Nat) (hv : v < vmapTids.length) :
    (lfkCtxOf f vmapTids).get (v + 1) = f (vmapTids.getD v 0).toNat := by
  simpa [lfkCtxOf] using rarrayOfFn_get
    (fun u => if u == 0 then (1 : α) else f (vmapTids.getD (u - 1) 0).toNat)
    (n := 1 + vmapTids.length) (i := v + 1)
    (Nat.add_comm 1 vmapTids.length ▸ Nat.succ_le_succ (Nat.le_of_lt hv))

private theorem orderHypsHold_of_lfk {R : Type} [Ring R] [LE R] [LT R] [Std.IsPreorder R]
    [OrderedAdd R] {f : Nat → R} {vmapTids : List UInt32} {es : List Linarith.OrdEdge}
    (hEdge : ∀ e ∈ es, e.u < vmapTids.length ∧ e.v < vmapTids.length ∧
      (⟨.le, [⟨e.u + 1, 1⟩, ⟨e.v + 1, -1⟩, ⟨0, -e.k⟩]⟩ : Linarith.LinHyp).holds
        (lfkCtxOf f vmapTids)) :
    Linarith.orderHypsHold (rarrayOfFn (fun u => (lfkCtxOf f vmapTids).get (u + 1)) vmapTids.length)
      es :=
  orderHypsHold_of_forall _ fun e he => by
    rcases hEdge e he with ⟨huLt, hvLt, hh⟩
    dsimp only [Linarith.LinHyp.holds, Linarith.denoteTerms] at hh
    rw [lfkCtxOf_zero,
      ← rarrayOfFn_get (fun u => (lfkCtxOf f vmapTids).get (u + 1)) (Nat.le_of_lt huLt),
      ← rarrayOfFn_get (fun u => (lfkCtxOf f vmapTids).get (u + 1)) (Nat.le_of_lt hvLt)] at hh
    exact ordEdge_le_of_lfk hh

private theorem linHypJustified_holds_int {d : DagView} {tm : TheoryModel}
    {ev : Nat → DynVal tm.R tm.U tm.D} {holds : Nat → Prop}
    (hB : SubEvalBundle d tm ev holds) {premTerms : List TermId} {concl : TermId}
    {vmapTids : List UInt32} {h : Linarith.LinHyp}
    (hPrems : ∀ t ∈ premTerms, holds t.toNat) (hNotConcl : ¬ holds concl.toNat)
    (hJ : DagLinHypJustified d premTerms concl 0 vmapTids h) :
    h.holds (lfkCtxOf (fun i => (castDynVal? .int (ev i)).getD 0) vmapTids) := by
  let ival := fun i => (castDynVal? .int (ev i)).getD 0
  let ctx := lfkCtxOf ival vmapTids
  rcases hJ with ⟨tc0, htc0, rfl⟩ | hCl
  · unfold Linarith.LinHyp.holds Linarith.denoteTerms
    rw [lfkCtxOf_zero]; change tc0 * 1 + 0 < 0; rw [Int.mul_one, Int.add_zero]; exact htc0
  · have stepAtom {tid : Nat} {neg : Bool}
        (hAt : DagAtomImpliesLinHyp d 0 vmapTids neg tid h)
        (hLit : if neg then ¬ holds tid else holds tid) : h.holds ctx := by
      have h2 := hAt.2; simp only [↓reduceIte] at h2
      rcases h2 ival ctx hB.intHom (lfkCtxOf_zero _ _) (fun v hv => lfkCtxOf_succ _ v hv) with
        ⟨_, _, nr, hunw, _, hnr, har, hs0, hs1, hopOk, hImp⟩
      exact hImp (unwrap_lit_pol hB.ctx hunw
        (pureDag_holds_intCmp_iff hB.ctx hnr har hs0 hs1 hopOk) hLit)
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
    h.holds (lfkCtxOf nodeVal vmapTids) := by
  letI : RealField tm.R := tm.realField
  intro ival rval nodeVal
  let ctx := lfkCtxOf nodeVal vmapTids
  rcases hJ with ⟨tc0, htc0, rfl⟩ | hCl
  · dsimp only [Linarith.LinHyp.holds, Linarith.denoteTerms]
    rw [lfkCtxOf_zero, AddCommMonoid.add_zero, Ring.zsmul_eq_intCast_mul, Semiring.mul_one]
    change RealField.ofInt (R := tm.R) tc0 < 0
    rw [← RealField.ofInt_zero (R := tm.R)]; exact RealField.ofInt_lt_iff.mpr htc0
  · have stepAtom {tid : Nat} {neg : Bool}
        (hAt : DagAtomImpliesLinHyp d arithSort vmapTids neg tid h)
        (hLit : if neg then ¬ holds tid else holds tid) : h.holds ctx := by
      have h2 := hAt.2; simp only [hasNe0, ↓reduceIte] at h2
      rcases h2 tm.R ival rval ctx hB.realHom (lfkCtxOf_zero _ _) (fun v hv => lfkCtxOf_succ _ v hv)
        with ⟨_, _, nr, hunw, _, hnr, har, ⟨hs0, hs1, hopOk, hImp⟩ | ⟨hs0, hs1, hopOk, hImp⟩⟩
      · exact hImp (unwrap_lit_pol hB.ctx hunw
          (pureDag_holds_intCmp_iff hB.ctx hnr har hs0 hs1 hopOk) hLit)
      · exact hImp (unwrap_lit_pol hB.ctx hunw
          (pureDag_holds_realCmp_iff hB.ctx hnr har hs0 hs1 hopOk) hLit)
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
      exact subOrd_int_sound ws _ nEdges hWit hNe (orderHypsHold_of_lfk fun e he =>
        let ⟨hu, hv, hJ⟩ := hEdges e he
        ⟨hu, hv, linHypJustified_holds_int hB hPrems hNotConcl hJ⟩)
    · letI : RealField tm.R := tm.realField
      exact subOrd_real_sound (R := tm.R) ws _ nEdges hWit hNe (orderHypsHold_of_lfk fun e he =>
        let ⟨hu, hv, hJ⟩ := hEdges e he
        ⟨hu, hv, linHypJustified_holds_real hB has0 hPrems hNotConcl hJ⟩)

private theorem bb_le_bound_holds {x c : Int} (hle : x ≤ -c) :
    1 * x + (c * 1 + 0) ≤ 0 ∧ c * 1 + (1 * x + 0) ≤ 0 := by
  have h1 : x + c ≤ 0 := by
    have ha := Int.add_le_add_right hle c; rwa [Int.add_left_neg] at ha
  rw [Int.one_mul, Int.mul_one, Int.add_zero, Int.add_zero]
  exact ⟨h1, Int.add_comm c x ▸ h1⟩

private theorem bb_ge_bound_holds {x c : Int} (hge : c ≤ x) :
    -1 * x + (c * 1 + 0) ≤ 0 ∧ c * 1 + (-1 * x + 0) ≤ 0 := by
  have h1 : -x + c ≤ 0 := by
    have ha := Int.add_le_add_left hge (-x); rwa [Int.add_left_neg] at ha
  rw [Int.neg_mul, Int.one_mul, Int.mul_one, Int.add_zero, Int.add_zero]
  exact ⟨h1, Int.add_comm c (-x) ▸ h1⟩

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
  refine RawBbSubtreeOk.rec (motive := fun path _ => pathOk path → False) ?_ ?_ hTree
  · intro path vmapTids pws hs endOff _ hWit _ hDec hHyps hPath
    let ctx := lfkCtxOf ival vmapTids
    refine subLfk_int_sound pws ctx hs endOff hWit hDec (hypsHold_of_forall ctx fun h hh => ?_)
    rcases hHyps h hh with hJ | ⟨vIdx, varC, cstC, hv1, hvLe, hForm, hBound⟩
    · exact linHypJustified_holds_int hB hPrems hNotConcl hJ
    · have h0 : ctx.get 0 = 1 := lfkCtxOf_zero _ _
      have hv : ctx.get vIdx = ival (vmapTids.getD (vIdx - 1) 0).toNat := by
        have h1 := rarrayOfFn_get
          (fun v => if v == 0 then (1 : Int) else ival (vmapTids.getD (v - 1) 0).toNat)
          (n := 1 + vmapTids.length) (i := vIdx) (Nat.le_trans hvLe (Nat.le_add_left _ 1))
        have hne : (vIdx == 0) = false := beq_false_of_ne (Nat.ne_of_gt hv1)
        simpa [ctx, lfkCtxOf, hne] using h1
      have int_zsmul (a b : Int) : a • b = a * b := rfl
      rcases hBound with ⟨rfl, hMem⟩ | ⟨rfl, hMem⟩
      · have hle : ival (vmapTids.getD (vIdx - 1) 0).toNat ≤ -cstC := by simpa using hPath _ hMem
        rcases hForm with rfl | rfl <;>
          (dsimp only [Linarith.LinHyp.holds, Linarith.denoteTerms]
           rw [hv, h0]; simp only [int_zsmul])
        · exact (bb_le_bound_holds hle).1
        · exact (bb_le_bound_holds hle).2
      · have hge : cstC ≤ ival (vmapTids.getD (vIdx - 1) 0).toNat := by simpa using hPath _ hMem
        rcases hForm with rfl | rfl <;>
          (dsimp only [Linarith.LinHyp.holds, Linarith.denoteTerms]
           rw [hv, h0]; simp only [int_zsmul])
        · exact (bb_ge_bound_holds hge).1
        · exact (bb_ge_bound_holds hge).2
  · intro path varTid kval _ _ _ _ ihL ihR hPath
    have ext {v : Int} {b : Bool} (hNew : if b then v ≤ ival varTid else ival varTid ≤ v) :
        pathOk (path ++ [(varTid, v, b)]) := fun p hp => by
      rcases List.mem_append.mp hp with hp0 | hp1
      · exact hPath p hp0
      · cases List.mem_singleton.mp hp1; exact hNew
    rcases int_split_complete (ival varTid) kval with hle | hge
    · exact ihL (ext (b := false) hle)
    · exact ihR (ext (b := true) hge)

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
    rarrayOfFn_get _ (hvLen ▸ Nat.le_of_lt hv)
  refine hUnsat ctx fun h hh => ?_
  have stepAtom {tid : Nat} {neg : Bool}
      (hAt : DagAtomImpliesCutsatHyp d vmapTids neg tid h)
      (hLit : if neg then ¬ holds tid else holds tid) : h.holds ctx := by
    rcases hAt.2 ival ctx hB.intHom hctxV with
      ⟨_, _, nr, hunw, _, hnr, har, hs0, hs1, hopOk, hImp⟩
    exact hImp (unwrap_lit_pol hB.ctx hunw
      (pureDag_holds_intCmp_iff hB.ctx hnr har hs0 hs1 hopOk) hLit)
  rcases hB.clauseJust (hJustAll h hh) hPrems hNotConcl with ⟨ft, _, hm, hH⟩ | ⟨ct, _, hm, hNH⟩
  · exact stepAtom hm hH
  · exact stepAtom hm hNH

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs
