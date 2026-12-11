/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Sundance.Tactic.RefuteCheckCoreExtBase
import LeanQbe.T.Examples.Cpc.Wire.Decode
import LeanQbe.T.Examples.Cpc.Wire.FormatLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Init.Omega

/-!
# Unified `CheckCoreExt` Refutation Bridge for `by sundance` (`RefuteCheckCoreExt.lean`)

Connects `by sundance`'s reified DAG encoder (`encode g`, `encode_sound`), wire bridge
(`RefuteWireBridge.lean`), and prefix-extension check (`probExtends`, `decodeProbNat?`,
`checkProbPrefixNat`) to the unified `CheckCoreExt` SMT proof checker
(`checkCoreExtSundanceProc`, `checkCoreExtSundancePost`, `Prob.UnsatDt`):

1. **`encode_tacticWf` & semantic bridge**: every model `M` of `evalProb p` (`encode g = some p`)
   is a model of `q.toProb` in `Cpc.CheckCore.Proofs.DagBridges` whenever `probExtends p q = true`
   and `q.lemmas = #[]`, so `q.toProb.UnsatDt → SundanceUnsat p`.
2. **`checkCoreExt_refute`, `checkCoreExt_refute_sized`, & `checkCoreExt_refute_prefix_sized`**
   (`<= std3`, `#assert_std3` audited): kernel-fast `SizedBytes` refutation soundness over
   `checkCoreExtSundanceProc` (`O(|p| log |p|)` prefix-only via `checkProbPrefixExtNat`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Sundance.Tactic

open LeanQbe.T.Native
open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Cpc.Dag
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs
open LeanQbe.T.Examples.Sundance.Ref
open LeanQbe.T.Examples.Sundance.Spec

@[expose] public section

/-- Kernel check for the unified `CheckCoreExt` Sundance checker: `bytes` decodes to a lemma-free
problem extending `encode g`. -/
def checkProbExt (g : Goal) (bytes : List UInt8) : Bool :=
  match encode g, decodeProbBytes? bytes with
  | some p, some q => probExtends p q && q.lemmas.toList.isEmpty
  | _, _ => false

/-- `checkProbExt g (SizedBytes.toList ⟨len, n⟩)`, decoding from `n` via `decodeProbNat?`. -/
def checkProbExtNat (g : Goal) (len n : Nat) : Bool :=
  match encode g, decodeProbNat? len n with
  | some p, some q => probExtends p q && q.lemmas.toList.isEmpty
  | _, _ => false

/-- `O(|p| log |p|)` prefix-only kernel check for `checkCoreExtSundanceProc`: encodes `g` to `p`
and verifies `p`'s prefix, header, and lemma emptiness directly from `(len, n)` without
decoding solver-appended `q` sections. -/
def checkProbPrefixExtNat (g : Goal) (len n : Nat) : Bool :=
  match encode g with
  | some p => checkProbPrefixNat p len n
  | none => false

end -- @[expose] public section

public section

theorem checkProbExtNat_eq (g : Goal) (len n : Nat) :
    checkProbExtNat g len n = checkProbExt g (SizedBytes.toList ⟨len, n⟩) := by
  simp only [checkProbExtNat, checkProbExt, decodeProbNat?_eq]

/-- Exact wire agreement between `Cpc.Wire.splitIn0` and `Sundance.Ref.decodeProbBytes?`:
when both succeed on `bs`, `rom = []` and `p = q.toProb`. -/
theorem splitIn0_eq_decodeProbBytes? {bs : List UInt8} {p : Prob} {rom : List UInt8}
    {q : SundanceProb}
    (hsp : splitIn0 bs = some (p, rom)) (hdec : decodeProbBytes? bs = some q) :
    p = q.toProb ∧ rom = [] := by
  obtain ⟨_, _, hoT, hcat, _, hHdrDec, hSortsDec, hSymsDec, hNodesDec, hPoolDec, hLitsDec,
    hAssertsDec, hLemmasDec, hDtDec⟩ := splitIn0_decode_sections hsp
  subst hcat
  unfold decodeProbBytes? at hdec
  simp only [bind, Option.bind, hHdrDec, ProbHeader.ofWords?_toWords] at hdec
  split at hdec
  · cases hdec
  · split at hdec
    · cases hdec
    · split at hdec
      · cases hdec
      · rename_i hLenEq
        simp only [bne_iff_ne, ne_eq, Classical.not_not, List.length_append, ← hoT] at hLenEq
        have hrom : rom = [] := List.eq_nil_of_length_eq_zero (by omega)
        simp only [hSortsDec, hSymsDec, hNodesDec, hPoolDec, hLitsDec, hAssertsDec,
          hLemmasDec, hDtDec] at hdec
        cases hdt : decodeDtTable? p.dt with
        | none => rw [hdt] at hdec; cases hdec
        | some dts =>
          rw [hdt] at hdec
          simp only [Option.some.injEq] at hdec
          subst hdec
          exact ⟨rfl, hrom⟩


/-! ### Limb, symbol-application, and node evaluation agreement -/

private theorem extractLitLimbs?_decodeLimbsNat (lits : Array UInt64) :
    ∀ (off count : Nat), off + count ≤ lits.size →
      ∃ limbs, extractLitLimbs? lits off count = some limbs ∧
        limbsToNat limbs = decodeLimbsNat lits off count
  | _, 0, _ => ⟨[], rfl, rfl⟩
  | off, count + 1, hle => by
    have hlt : off < lits.size := by omega
    obtain ⟨rest, hrest, hnat⟩ := extractLitLimbs?_decodeLimbsNat lits (off + 1) count (by omega)
    refine ⟨lits[off] :: rest, ?_, ?_⟩
    · simp [extractLitLimbs?, hlt, hrest]
    · simp only [limbsToNat, decodeLimbsNat, Array.getD, hlt, ↓reduceDIte, hnat, Nat.mul_comm]
      rfl

private theorem decodeLimbsNat_append_left (lits xl : Array UInt64) :
    ∀ (off k : Nat), off + k ≤ lits.size →
      decodeLimbsNat (lits ++ xl) off k = decodeLimbsNat lits off k
  | _, 0, _ => rfl
  | off, k + 1, hle => by
    have hltP : off < lits.size := by omega
    have hltA : off < (lits ++ xl).size := by rw [Array.size_append]; omega
    unfold decodeLimbsNat
    rw [Array.getD, Array.getD]
    simp only [hltA, hltP, ↓reduceDIte]
    rw [decodeLimbsNat_append_left lits xl (off + 1) k (by omega)]
    exact congrArg
      (fun u : UInt64 => u.toNat + 2 ^ 64 * decodeLimbsNat lits (off + 1) k)
      (Array.getElem_append_left hltP)

private theorem castDynArgs?_of_buildArgsVal? {sig : Sig} {M : Model sig} :
    ∀ {dom : List SmtSort} {dvs : List (DynVal M.R M.U M.D)} {args : M.Args dom},
      buildArgsVal? dom (dvs.map Option.some) = some args →
      castDynArgs? dom dvs = some args
  | [], [], _, h => by cases h; rfl
  | σ :: σs, dv :: dvs, _, h => by
    rcases dv with ⟨σ', v⟩
    simp only [List.map_cons, buildArgsVal?, castVal?, bind, Option.bind] at h
    by_cases heq : σ' = σ
    · subst heq
      simp only [↓reduceDIte] at h
      cases hrest : buildArgsVal? σs (dvs.map Option.some) with
      | none => rw [hrest] at h; cases h
      | some rest =>
        rw [hrest] at h
        simp only [Option.some.injEq] at h
        subst h
        simp only [castDynArgs?, castDynVal?, ↓reduceDIte, bind, Option.bind,
          castDynArgs?_of_buildArgsVal? hrest]
    · simp only [heq, ↓reduceDIte] at h; cases h
  | [], _ :: _, _, h => by simp [buildArgsVal?] at h
  | _ :: _, [], _, h => by simp [buildArgsVal?] at h

private theorem buildArgsVal?_all_isSome {sig : Sig} {M : Model sig} :
    ∀ {dom : List SmtSort} {xs : List (Option (DynVal M.R M.U M.D))} {av : M.Args dom},
      buildArgsVal? dom xs = some av → ∀ x ∈ xs, x.isSome = true
  | [], xs, _, hba, _, hx => by cases xs <;> simp [buildArgsVal?] at hba; cases hx
  | σ :: σs, [], _, hba, _, _ => by simp [buildArgsVal?] at hba
  | σ :: σs, y :: ys, _, hba, x, hx => by
    simp only [buildArgsVal?, bind, Option.bind] at hba
    cases hy : castVal? σ y with
    | none => rw [hy] at hba; cases hba
    | some _ =>
      rw [hy] at hba
      cases hys : buildArgsVal? σs ys with
      | none => rw [hys] at hba; cases hba
      | some _ =>
        rcases List.mem_cons.mp hx with rfl | hx
        · cases x <;> simp [castVal?] at hy; rfl
        · exact buildArgsVal?_all_isSome hys x hx

private noncomputable def transportModel {s1 s2 : Sig} (h : s1 = s2) (M : Model s1) : Model s2 where
  R := M.R
  realField := M.realField
  U := M.U
  uNonempty := M.uNonempty
  D := M.D
  dNonempty := M.dNonempty
  sym := by cases h; exact M.sym
  divZ := M.divZ
  modZ := M.modZ
  divR := M.divR

private theorem evalUnaryOp_imp_evalDagPureOp? {sig1 sig2 : Sig} (d : DagView)
    (M1 : Model sig1) (M2 : Model sig2)
    (hR : M1.R = M2.R) (hU : M1.U = M2.U) (hD : M1.D = M2.D)
    (op : NodeOp) (declSort : SmtSort) (a1 : UInt32) (c0 : Nat)
    (v0 dv : DynVal M1.R M1.U M1.D)
    (hop : isTacticUnaryOp op = true)
    (hev : evalUnaryOp M1 op declSort a1 v0 = some dv) :
    evalDagPureOp? d M2 op declSort [c0] [hR ▸ hU ▸ hD ▸ v0] = some (hR ▸ hU ▸ hD ▸ dv) := by
  cases M1 with | mk R1 rf1 U1 u1 D1 d1 sym1 dz1 mz1 dr1 =>
  cases M2 with | mk R2 rf2 U2 u2 D2 d2 sym2 dz2 mz2 dr2 =>
  dsimp only at hR hU hD; subst hR; subst hU; subst hD
  rcases v0 with ⟨σ0, x0⟩
  cases op <;> try (simp [isTacticUnaryOp] at hop; done)
  · cases σ0 <;> (try (unfold evalUnaryOp at hev; cases hev; done))
    unfold evalUnaryOp at hev; injection hev with hev; rw [← hev]
    unfold evalDagPureOp? evalTheoryOp? toTheoryModel
    dsimp only [castDynList?, castDynVal?, bind, Option.bind]
    simp only [↓reduceDIte]
  · cases σ0 <;> (try (unfold evalUnaryOp at hev; cases hev; done))
    unfold evalUnaryOp at hev; injection hev with hev; rw [← hev]
    unfold evalDagPureOp? evalTheoryOp? toTheoryModel
    dsimp only [castDynList?, castDynVal?, bind, Option.bind]
    simp only [↓reduceDIte]
  · cases σ0 <;> (try (unfold evalUnaryOp at hev; cases hev; done))
    unfold evalUnaryOp at hev; injection hev with hev; rw [← hev]
    unfold evalDagPureOp? evalTheoryOp? toTheoryModel; rfl
  · cases σ0 <;> (try (unfold evalUnaryOp at hev; cases hev; done))
    unfold evalUnaryOp at hev; injection hev with hev; rw [← hev]
    unfold evalDagPureOp? evalTheoryOp? toTheoryModel; rfl

private theorem evalBvDite_eq_some {R : Type} {U D : Nat → Type} {τ : SmtSort}
    (f : ∀ {w : Nat}, BitVec w → BitVec w → Value R U D τ)
    {w₀ w₁ : Nat} {x₀ : BitVec w₀} {x₁ : BitVec w₁} {dv : DynVal R U D}
    (hev : (if h : w₀ = w₁ then some (⟨τ, f (h ▸ x₀) x₁⟩ : DynVal R U D) else none) = some dv) :
    ∃ h : w₀ = w₁, dv = ⟨τ, f (h ▸ x₀) x₁⟩ := by
  by_cases h : w₀ = w₁
  · subst h
    simp only [↓reduceDIte, Option.some.injEq] at hev
    exact ⟨rfl, hev.symm⟩
  · simp [h] at hev

private theorem evalBvDite_same_eq_some {R : Type} {U D : Nat → Type}
    (f : ∀ {w : Nat}, BitVec w → BitVec w → BitVec w)
    {w₀ w₁ : Nat} {x₀ : BitVec w₀} {x₁ : BitVec w₁} {dv : DynVal R U D}
    (hev : (if h : w₀ = w₁ then some (⟨.bv w₁, f (h ▸ x₀) x₁⟩ : DynVal R U D) else none) =
      some dv) :
    ∃ h : w₀ = w₁, dv = ⟨.bv w₁, f (h ▸ x₀) x₁⟩ := by
  by_cases h : w₀ = w₁
  · subst h
    simp only [↓reduceDIte, Option.some.injEq] at hev
    exact ⟨rfl, hev.symm⟩
  · simp [h] at hev

private theorem evalBinaryOp_imp_evalDagPureOp? {sig1 sig2 : Sig} (d : DagView)
    (M1 : Model sig1) (M2 : Model sig2)
    (hR : M1.R = M2.R) (hU : M1.U = M2.U) (hD : M1.D = M2.D)
    (op : NodeOp) (declSort : SmtSort) (c0 c1 : Nat)
    (v0 v1 dv : DynVal M1.R M1.U M1.D)
    (hop : isTacticBinaryOp op = true)
    (hev : evalBinaryOp M1 op v0 v1 = some dv) :
    evalDagPureOp? d M2 op declSort [c0, c1]
      [hR ▸ hU ▸ hD ▸ v0, hR ▸ hU ▸ hD ▸ v1] = some (hR ▸ hU ▸ hD ▸ dv) := by
  cases M1 with | mk R1 rf1 U1 u1 D1 d1 sym1 dz1 mz1 dr1 =>
  cases M2 with | mk R2 rf2 U2 u2 D2 d2 sym2 dz2 mz2 dr2 =>
  dsimp only at hR hU hD; subst hR; subst hU; subst hD
  rcases v0 with ⟨σ0, x0⟩; rcases v1 with ⟨σ1, x1⟩
  cases op <;> try (simp [isTacticBinaryOp] at hop; done)
  case and | or =>
    cases σ0 <;> cases σ1 <;> (try (unfold evalBinaryOp at hev; cases hev; done))
    unfold evalBinaryOp at hev; injection hev with hev; rw [← hev]
    unfold evalDagPureOp? evalTheoryOp? toTheoryModel
    dsimp only [castDynList?, castDynVal?, bind, Option.bind]
    simp only [↓reduceDIte, foldLeft1]
  case implies =>
    cases σ0 <;> cases σ1 <;> (try (unfold evalBinaryOp at hev; cases hev; done))
    unfold evalBinaryOp at hev; injection hev with hev; rw [← hev]
    unfold evalDagPureOp? evalTheoryOp? toTheoryModel
    dsimp only [castDynList?, castDynVal?, bind, Option.bind]
    simp only [↓reduceDIte]
  case eq =>
    by_cases hσEq : σ0 = σ1
    · subst hσEq
      rw [evalBinaryOp_eq] at hev
      injection hev with hev; rw [← hev]
      unfold evalDagPureOp? evalTheoryOp? toTheoryModel
      dsimp only [castDynList?, castDynVal?, bind, Option.bind]
      simp only [↓reduceDIte]
    · unfold evalBinaryOp at hev; simp [hσEq] at hev
  case intAdd | intMul =>
    cases σ0 <;> cases σ1 <;> (try (unfold evalBinaryOp at hev; cases hev; done))
    unfold evalBinaryOp at hev; injection hev with hev; rw [← hev]
    unfold evalDagPureOp? evalTheoryOp? toTheoryModel
    dsimp only [castDynList?, castDynVal?, bind, Option.bind]
    simp only [↓reduceDIte, foldLeft1]
  case intSub | intLe | intLt =>
    cases σ0 <;> cases σ1 <;> (try (unfold evalBinaryOp at hev; cases hev; done))
    unfold evalBinaryOp at hev; injection hev with hev; rw [← hev]
    unfold evalDagPureOp? evalTheoryOp? toTheoryModel
    dsimp only [castDynList?, castDynVal?, bind, Option.bind]
    simp only [↓reduceDIte]
  case bvand | bvor | bvxor | bvadd | bvmul =>
    cases σ0 <;> cases σ1 <;> (try (unfold evalBinaryOp at hev; cases hev; done))
    unfold evalBinaryOp at hev
    obtain ⟨hEq, rfl⟩ := evalBvDite_same_eq_some _ hev; subst hEq
    unfold evalDagPureOp? evalTheoryOp? toTheoryModel
    dsimp only [castDynList?, castDynVal?, bind, Option.bind]
    simp only [↓reduceDIte, foldLeft1]
  case bvsub | bvudiv | bvurem | bvsdiv | bvsrem | bvsmod | bvshl | bvlshr | bvashr =>
    cases σ0 <;> cases σ1 <;> (try (unfold evalBinaryOp at hev; cases hev; done))
    unfold evalBinaryOp at hev
    obtain ⟨hEq, rfl⟩ := evalBvDite_same_eq_some _ hev; subst hEq
    unfold evalDagPureOp? evalTheoryOp? toTheoryModel
    dsimp only [castDynVal?, bind, Option.bind]
    simp only [↓reduceDIte]
  case bvconcat =>
    cases σ0 <;> cases σ1 <;> (try (unfold evalBinaryOp at hev; cases hev; done))
    unfold evalBinaryOp at hev; injection hev with hev; rw [← hev]
    unfold evalDagPureOp? evalTheoryOp? toTheoryModel
    rfl
  case bvult | bvule | bvslt | bvsle =>
    cases σ0 <;> cases σ1 <;> (try (unfold evalBinaryOp at hev; cases hev; done))
    unfold evalBinaryOp at hev
    obtain ⟨hEq, rfl⟩ := evalBvDite_eq_some (τ := .bool) _ hev; subst hEq
    unfold evalDagPureOp? evalTheoryOp? toTheoryModel
    dsimp only [castDynVal?, bind, Option.bind]
    simp only [↓reduceDIte]

private theorem evalPooledOp_ite_some {sig : Sig} {dag : DagTable} {M : Model sig}
    {rs : SmtSort} {ids : List Nat} {vals : List (Option (DynVal M.R M.U M.D))}
    {dv : DynVal M.R M.U M.D} (h : evalPooledOp dag M .ite rs ids vals = some dv) :
    ∃ (c : Prop) (σ : SmtSort) (t e : Value M.R M.U M.D σ),
      vals = [some ⟨.bool, c⟩, some ⟨σ, t⟩, some ⟨σ, e⟩] ∧ dv = ⟨σ, Ops.Core.smtIte c t e⟩ := by
  rcases vals with _ | ⟨_ | ⟨σc, c⟩, _ | ⟨_ | ⟨σ₁, t⟩, _ | ⟨_ | ⟨σ₂, e⟩, _ | ⟨_, _⟩⟩⟩⟩ <;>
    try (simp [evalPooledOp] at h; done)
  cases σc <;> try (simp [evalPooledOp] at h; done)
  by_cases hσ : σ₁ = σ₂
  · subst hσ
    simp only [evalPooledOp, ↓reduceDIte, Option.some.injEq] at h
    exact ⟨c, σ₁, t, e, rfl, h.symm⟩
  · simp [evalPooledOp, hσ] at h

private theorem evalDagPureOp?_ite {sig : Sig} (d : DagView) (M : Model sig) (declSort : SmtSort)
    (children : List Nat) (c : Prop) (σ : SmtSort) (t e : Value M.R M.U M.D σ) :
    evalDagPureOp? d M .ite declSort children [⟨.bool, c⟩, ⟨σ, t⟩, ⟨σ, e⟩] =
      some ⟨σ, Ops.Core.smtIte c t e⟩ := by
  unfold evalDagPureOp? evalTheoryOp? toTheoryModel
  simp [castDynVal?, bind, Option.bind]

/-- The pooled children of a node evaluate in the checker as in `evalDagNode`, when every child
evaluates in `evalDagNode` (`f`) and the checker (`g`) agrees with it below `i`. -/
private theorem poolChildren_bridge {R : Type} {U D : Nat → Type} {i : Nat}
    (pp qp xp : Array UInt32) (hxp : qp = pp ++ xp)
    (f g : Nat → Option (DynVal R U D))
    (hfg : ∀ m < i, ∀ v, f m = some v → g m = some v) :
    ∀ (off cnt : Nat), off + cnt ≤ pp.size →
      (∀ x ∈ ((pp.extract off (off + cnt)).toList.map fun cid =>
          if _ : cid.toNat < i then f cid.toNat else none), x.isSome = true) →
      ∃ (bArgs : List { c : Nat // c < i }) (dvs : List (DynVal R U D)),
        extractBoundedPoolChildren? qp i off cnt = some bArgs ∧
        evalBoundedList? (fun y _ => g y) bArgs = some dvs ∧
        ((pp.extract off (off + cnt)).toList.map fun cid =>
          if _ : cid.toNat < i then f cid.toNat else none) = dvs.map Option.some := by
  intro off cnt
  induction cnt generalizing off with
  | zero =>
    intro _ _
    exact ⟨[], [], rfl, rfl, by
      have he : pp.extract off (off + 0) = #[] := Array.extract_eq_empty_iff.mpr (by omega)
      rw [he]; rfl⟩
  | succ cnt ihc =>
    intro hle hall
    have hOffLt : off < pp.size := by omega
    have hOffLtQ : off < qp.size := by rw [hxp, Array.size_append]; omega
    have hExtSplit : (pp.extract off (off + (cnt + 1))).toList =
        pp[off] :: (pp.extract (off + 1) (off + 1 + cnt)).toList := by
      rw [Array.toList_extract, Array.toList_extract]
      simp only [List.extract_eq_take_drop, show off + (cnt + 1) - off = cnt + 1 by omega,
        show off + 1 + cnt - (off + 1) = cnt by omega]
      rw [List.drop_eq_getElem_cons (by simpa using hOffLt), List.take_succ_cons]
      rfl
    rw [hExtSplit, List.map_cons] at hall ⊢
    have hhead := hall _ List.mem_cons_self
    have hcidLt : pp[off].toNat < i := by
      by_cases hlt : pp[off].toNat < i
      · exact hlt
      · simp [hlt] at hhead
    simp only [hcidLt, ↓reduceDIte] at hhead ⊢
    cases hv0 : f pp[off].toNat with
    | none => rw [hv0] at hhead; cases hhead
    | some v0 =>
      have hih0 := hfg pp[off].toNat hcidLt v0 hv0
      obtain ⟨bRest, dvsRest, hExtR, hEvR, hMapR⟩ :=
        ihc (off + 1) (by omega) (fun x hx => hall x (List.mem_cons_of_mem _ hx))
      have hqGet : qp[off] = pp[off] := by
        simp [hxp, Array.getElem_append_left hOffLt]
      refine ⟨⟨qp[off].toNat, hqGet ▸ hcidLt⟩ :: bRest, v0 :: dvsRest, ?_, ?_, ?_⟩
      · simp [extractBoundedPoolChildren?, hOffLtQ, hqGet, hcidLt, hExtR]
      · simp only [evalBoundedList?, hqGet, hih0, hEvR, bind, Option.bind]
      · exact congrArg (List.cons (some v0)) hMapR

/-! ### Environments, `forall` nodes and environment-independence of evaluation -/

/-- `env` (checker) and `ρ` (Spec) assign the same values, `env` defaulting to `defaultVal`. -/
private def VarRel {sig : Sig} (M : Model sig) (ρ : Spec.VarEnv M)
    (env : Cpc.Wire.VarEnv M.R M.U M.D) : Prop :=
  ∀ v σ, (env v σ).getD (M.defaultVal σ) = ρ v σ

private theorem VarRel.empty {sig : Sig} (M : Model sig) :
    VarRel M (defaultVarEnv M) Cpc.Wire.VarEnv.empty := fun _ _ => rfl

private theorem VarRel.ofEnv {sig : Sig} (M : Model sig) (env : Cpc.Wire.VarEnv M.R M.U M.D) :
    VarRel M (fun v σ => (env v σ).getD (M.defaultVal σ)) env := fun _ _ => rfl

private theorem VarRel.bind {sig : Sig} {M : Model sig} {ρ : Spec.VarEnv M}
    {env : Cpc.Wire.VarEnv M.R M.U M.D} (h : VarRel M ρ env) (v : Nat) (σ : SmtSort)
    (x : M.Val σ) : VarRel M (ρ.update v σ x) (env.bind v σ x) := by
  intro v' σ'
  simp only [Spec.VarEnv.update, Cpc.Wire.VarEnv.bind]
  by_cases hv : v' = v
  · subst hv
    by_cases hσ : σ = σ'
    · subst hσ; simp
    · have hσ' : ¬ σ' = σ := fun h => hσ h.symm
      simp [hσ, hσ', h v' σ']
  · simp [hv, h v' σ']

private theorem evalForall_iff_vars {sig : Sig} {M : Model sig} :
    ∀ (vs : List (Nat × SmtSort)) (A : Spec.VarEnv M → Prop)
      (B : Cpc.Wire.VarEnv M.R M.U M.D → Prop) (ρ : Spec.VarEnv M)
      (env : Cpc.Wire.VarEnv M.R M.U M.D), VarRel M ρ env →
      (∀ ρ' env', VarRel M ρ' env' → (A ρ' ↔ B env')) →
      (evalForall M vs A ρ ↔ evalForallVars vs B env)
  | [], A, B, ρ, env, h, hAB => by
    simp only [evalForall, evalForallVars]
    constructor
    · intro hA; exact (hAB ρ env h).1 (hA .nil)
    · intro hB args; cases args; exact (hAB ρ env h).2 hB
  | (v, σ) :: vs, A, B, ρ, env, h, hAB => by
    simp only [evalForallVars]
    have ih := fun x =>
      evalForall_iff_vars vs A B (ρ.update v σ x) (env.bind v σ x) (h.bind v σ x) hAB
    constructor
    · intro hA x
      exact (ih x).1 fun args => hA (.cons x args)
    · intro hB args
      cases args with
      | cons x xs => exact (ih x).2 (hB x) xs

/-- Default argument tuple. -/
private noncomputable def defaultArgs {sig : Sig} (M : Model sig) :
    (dom : List SmtSort) → M.Args dom
  | [] => .nil
  | σ :: σs => .cons (M.defaultVal σ) (defaultArgs M σs)

private theorem sig_shape {sig : Sig} {M : Model sig} {σ τ : SmtSort} {a : M.Val σ} {w : M.Val τ}
    (h : (some ⟨σ, a⟩ : Option (Σ σ, M.Val σ)) = some ⟨τ, w⟩) (b : M.Val σ) :
    ∃ w' : M.Val τ, (some ⟨σ, b⟩ : Option (Σ σ, M.Val σ)) = some ⟨τ, w'⟩ := by
  injection h with h; injection h with h1 _; subst h1; exact ⟨b, rfl⟩


private theorem evalUnaryOp_shape {sig : Sig} (M : Model sig) {op : NodeOp}
    (hop : isTacticUnaryOp op = true)
    (rs : SmtSort) (a1 : UInt32) {σ τ : SmtSort} (a a' : M.Val σ) (w : M.Val τ)
    (h : evalUnaryOp M op rs a1 ⟨σ, a⟩ = some ⟨τ, w⟩) :
    ∃ w', evalUnaryOp M op rs a1 ⟨σ, a'⟩ = some ⟨τ, w'⟩ := by
  cases op <;> simp only [isTacticUnaryOp, Bool.false_eq_true] at hop <;> cases σ <;>
    simp only [evalUnaryOp] at h ⊢ <;>
    first | exact sig_shape h _ | cases h

private theorem evalBinaryOp_shape_and {sig : Sig} (M : Model sig) {σ₁ σ₂ τ : SmtSort}
    (a a' : M.Val σ₁) (b b' : M.Val σ₂) (w : M.Val τ)
    (h : evalBinaryOp M .and ⟨σ₁, a⟩ ⟨σ₂, b⟩ = some ⟨τ, w⟩) :
    ∃ w', evalBinaryOp M .and ⟨σ₁, a'⟩ ⟨σ₂, b'⟩ = some ⟨τ, w'⟩ := by
  cases σ₁ <;> (try (cases h; done)) <;> cases σ₂ <;> (try (cases h; done)) <;>
    first
      | (cases h; exact ⟨_, rfl⟩)
      | (unfold evalBinaryOp at h ⊢
         dsimp only at h ⊢
         split at h
         · rename_i hw; subst hw; simp only [↓reduceDIte] at h ⊢; exact sig_shape h _
         · cases h)

private theorem evalBinaryOp_shape_or {sig : Sig} (M : Model sig) {σ₁ σ₂ τ : SmtSort}
    (a a' : M.Val σ₁) (b b' : M.Val σ₂) (w : M.Val τ)
    (h : evalBinaryOp M .or ⟨σ₁, a⟩ ⟨σ₂, b⟩ = some ⟨τ, w⟩) :
    ∃ w', evalBinaryOp M .or ⟨σ₁, a'⟩ ⟨σ₂, b'⟩ = some ⟨τ, w'⟩ := by
  cases σ₁ <;> (try (cases h; done)) <;> cases σ₂ <;> (try (cases h; done)) <;>
    first
      | (cases h; exact ⟨_, rfl⟩)
      | (unfold evalBinaryOp at h ⊢
         dsimp only at h ⊢
         split at h
         · rename_i hw; subst hw; simp only [↓reduceDIte] at h ⊢; exact sig_shape h _
         · cases h)

private theorem evalBinaryOp_shape_implies {sig : Sig} (M : Model sig) {σ₁ σ₂ τ : SmtSort}
    (a a' : M.Val σ₁) (b b' : M.Val σ₂) (w : M.Val τ)
    (h : evalBinaryOp M .implies ⟨σ₁, a⟩ ⟨σ₂, b⟩ = some ⟨τ, w⟩) :
    ∃ w', evalBinaryOp M .implies ⟨σ₁, a'⟩ ⟨σ₂, b'⟩ = some ⟨τ, w'⟩ := by
  cases σ₁ <;> (try (cases h; done)) <;> cases σ₂ <;> (try (cases h; done)) <;>
    first
      | (cases h; exact ⟨_, rfl⟩)
      | (unfold evalBinaryOp at h ⊢
         dsimp only at h ⊢
         split at h
         · rename_i hw; subst hw; simp only [↓reduceDIte] at h ⊢; exact sig_shape h _
         · cases h)

private theorem evalBinaryOp_shape_eq {sig : Sig} (M : Model sig) {σ₁ σ₂ τ : SmtSort}
    (a a' : M.Val σ₁) (b b' : M.Val σ₂) (w : M.Val τ)
    (h : evalBinaryOp M .eq ⟨σ₁, a⟩ ⟨σ₂, b⟩ = some ⟨τ, w⟩) :
    ∃ w', evalBinaryOp M .eq ⟨σ₁, a'⟩ ⟨σ₂, b'⟩ = some ⟨τ, w'⟩ := by
  unfold evalBinaryOp at h ⊢
  dsimp only at h ⊢
  split at h
  · rename_i hw; subst hw; simp only [↓reduceDIte] at h ⊢; exact sig_shape h _
  · cases h

private theorem evalBinaryOp_shape_intAdd {sig : Sig} (M : Model sig) {σ₁ σ₂ τ : SmtSort}
    (a a' : M.Val σ₁) (b b' : M.Val σ₂) (w : M.Val τ)
    (h : evalBinaryOp M .intAdd ⟨σ₁, a⟩ ⟨σ₂, b⟩ = some ⟨τ, w⟩) :
    ∃ w', evalBinaryOp M .intAdd ⟨σ₁, a'⟩ ⟨σ₂, b'⟩ = some ⟨τ, w'⟩ := by
  cases σ₁ <;> (try (cases h; done)) <;> cases σ₂ <;> (try (cases h; done)) <;>
    first
      | (cases h; exact ⟨_, rfl⟩)
      | (unfold evalBinaryOp at h ⊢
         dsimp only at h ⊢
         split at h
         · rename_i hw; subst hw; simp only [↓reduceDIte] at h ⊢; exact sig_shape h _
         · cases h)

private theorem evalBinaryOp_shape_intSub {sig : Sig} (M : Model sig) {σ₁ σ₂ τ : SmtSort}
    (a a' : M.Val σ₁) (b b' : M.Val σ₂) (w : M.Val τ)
    (h : evalBinaryOp M .intSub ⟨σ₁, a⟩ ⟨σ₂, b⟩ = some ⟨τ, w⟩) :
    ∃ w', evalBinaryOp M .intSub ⟨σ₁, a'⟩ ⟨σ₂, b'⟩ = some ⟨τ, w'⟩ := by
  cases σ₁ <;> (try (cases h; done)) <;> cases σ₂ <;> (try (cases h; done)) <;>
    first
      | (cases h; exact ⟨_, rfl⟩)
      | (unfold evalBinaryOp at h ⊢
         dsimp only at h ⊢
         split at h
         · rename_i hw; subst hw; simp only [↓reduceDIte] at h ⊢; exact sig_shape h _
         · cases h)

private theorem evalBinaryOp_shape_intMul {sig : Sig} (M : Model sig) {σ₁ σ₂ τ : SmtSort}
    (a a' : M.Val σ₁) (b b' : M.Val σ₂) (w : M.Val τ)
    (h : evalBinaryOp M .intMul ⟨σ₁, a⟩ ⟨σ₂, b⟩ = some ⟨τ, w⟩) :
    ∃ w', evalBinaryOp M .intMul ⟨σ₁, a'⟩ ⟨σ₂, b'⟩ = some ⟨τ, w'⟩ := by
  cases σ₁ <;> (try (cases h; done)) <;> cases σ₂ <;> (try (cases h; done)) <;>
    first
      | (cases h; exact ⟨_, rfl⟩)
      | (unfold evalBinaryOp at h ⊢
         dsimp only at h ⊢
         split at h
         · rename_i hw; subst hw; simp only [↓reduceDIte] at h ⊢; exact sig_shape h _
         · cases h)

private theorem evalBinaryOp_shape_intLe {sig : Sig} (M : Model sig) {σ₁ σ₂ τ : SmtSort}
    (a a' : M.Val σ₁) (b b' : M.Val σ₂) (w : M.Val τ)
    (h : evalBinaryOp M .intLe ⟨σ₁, a⟩ ⟨σ₂, b⟩ = some ⟨τ, w⟩) :
    ∃ w', evalBinaryOp M .intLe ⟨σ₁, a'⟩ ⟨σ₂, b'⟩ = some ⟨τ, w'⟩ := by
  cases σ₁ <;> (try (cases h; done)) <;> cases σ₂ <;> (try (cases h; done)) <;>
    first
      | (cases h; exact ⟨_, rfl⟩)
      | (unfold evalBinaryOp at h ⊢
         dsimp only at h ⊢
         split at h
         · rename_i hw; subst hw; simp only [↓reduceDIte] at h ⊢; exact sig_shape h _
         · cases h)

private theorem evalBinaryOp_shape_intLt {sig : Sig} (M : Model sig) {σ₁ σ₂ τ : SmtSort}
    (a a' : M.Val σ₁) (b b' : M.Val σ₂) (w : M.Val τ)
    (h : evalBinaryOp M .intLt ⟨σ₁, a⟩ ⟨σ₂, b⟩ = some ⟨τ, w⟩) :
    ∃ w', evalBinaryOp M .intLt ⟨σ₁, a'⟩ ⟨σ₂, b'⟩ = some ⟨τ, w'⟩ := by
  cases σ₁ <;> (try (cases h; done)) <;> cases σ₂ <;> (try (cases h; done)) <;>
    first
      | (cases h; exact ⟨_, rfl⟩)
      | (unfold evalBinaryOp at h ⊢
         dsimp only at h ⊢
         split at h
         · rename_i hw; subst hw; simp only [↓reduceDIte] at h ⊢; exact sig_shape h _
         · cases h)

private theorem evalBinaryOp_shape_bvand {sig : Sig} (M : Model sig) {σ₁ σ₂ τ : SmtSort}
    (a a' : M.Val σ₁) (b b' : M.Val σ₂) (w : M.Val τ)
    (h : evalBinaryOp M .bvand ⟨σ₁, a⟩ ⟨σ₂, b⟩ = some ⟨τ, w⟩) :
    ∃ w', evalBinaryOp M .bvand ⟨σ₁, a'⟩ ⟨σ₂, b'⟩ = some ⟨τ, w'⟩ := by
  cases σ₁ <;> (try (cases h; done)) <;> cases σ₂ <;> (try (cases h; done)) <;>
    first
      | (cases h; exact ⟨_, rfl⟩)
      | (unfold evalBinaryOp at h ⊢
         dsimp only at h ⊢
         split at h
         · rename_i hw; subst hw; simp only [↓reduceDIte] at h ⊢; exact sig_shape h _
         · cases h)

private theorem evalBinaryOp_shape_bvor {sig : Sig} (M : Model sig) {σ₁ σ₂ τ : SmtSort}
    (a a' : M.Val σ₁) (b b' : M.Val σ₂) (w : M.Val τ)
    (h : evalBinaryOp M .bvor ⟨σ₁, a⟩ ⟨σ₂, b⟩ = some ⟨τ, w⟩) :
    ∃ w', evalBinaryOp M .bvor ⟨σ₁, a'⟩ ⟨σ₂, b'⟩ = some ⟨τ, w'⟩ := by
  cases σ₁ <;> (try (cases h; done)) <;> cases σ₂ <;> (try (cases h; done)) <;>
    first
      | (cases h; exact ⟨_, rfl⟩)
      | (unfold evalBinaryOp at h ⊢
         dsimp only at h ⊢
         split at h
         · rename_i hw; subst hw; simp only [↓reduceDIte] at h ⊢; exact sig_shape h _
         · cases h)

private theorem evalBinaryOp_shape_bvxor {sig : Sig} (M : Model sig) {σ₁ σ₂ τ : SmtSort}
    (a a' : M.Val σ₁) (b b' : M.Val σ₂) (w : M.Val τ)
    (h : evalBinaryOp M .bvxor ⟨σ₁, a⟩ ⟨σ₂, b⟩ = some ⟨τ, w⟩) :
    ∃ w', evalBinaryOp M .bvxor ⟨σ₁, a'⟩ ⟨σ₂, b'⟩ = some ⟨τ, w'⟩ := by
  cases σ₁ <;> (try (cases h; done)) <;> cases σ₂ <;> (try (cases h; done)) <;>
    first
      | (cases h; exact ⟨_, rfl⟩)
      | (unfold evalBinaryOp at h ⊢
         dsimp only at h ⊢
         split at h
         · rename_i hw; subst hw; simp only [↓reduceDIte] at h ⊢; exact sig_shape h _
         · cases h)

private theorem evalBinaryOp_shape_bvadd {sig : Sig} (M : Model sig) {σ₁ σ₂ τ : SmtSort}
    (a a' : M.Val σ₁) (b b' : M.Val σ₂) (w : M.Val τ)
    (h : evalBinaryOp M .bvadd ⟨σ₁, a⟩ ⟨σ₂, b⟩ = some ⟨τ, w⟩) :
    ∃ w', evalBinaryOp M .bvadd ⟨σ₁, a'⟩ ⟨σ₂, b'⟩ = some ⟨τ, w'⟩ := by
  cases σ₁ <;> (try (cases h; done)) <;> cases σ₂ <;> (try (cases h; done)) <;>
    first
      | (cases h; exact ⟨_, rfl⟩)
      | (unfold evalBinaryOp at h ⊢
         dsimp only at h ⊢
         split at h
         · rename_i hw; subst hw; simp only [↓reduceDIte] at h ⊢; exact sig_shape h _
         · cases h)

private theorem evalBinaryOp_shape_bvsub {sig : Sig} (M : Model sig) {σ₁ σ₂ τ : SmtSort}
    (a a' : M.Val σ₁) (b b' : M.Val σ₂) (w : M.Val τ)
    (h : evalBinaryOp M .bvsub ⟨σ₁, a⟩ ⟨σ₂, b⟩ = some ⟨τ, w⟩) :
    ∃ w', evalBinaryOp M .bvsub ⟨σ₁, a'⟩ ⟨σ₂, b'⟩ = some ⟨τ, w'⟩ := by
  cases σ₁ <;> (try (cases h; done)) <;> cases σ₂ <;> (try (cases h; done)) <;>
    first
      | (cases h; exact ⟨_, rfl⟩)
      | (unfold evalBinaryOp at h ⊢
         dsimp only at h ⊢
         split at h
         · rename_i hw; subst hw; simp only [↓reduceDIte] at h ⊢; exact sig_shape h _
         · cases h)

private theorem evalBinaryOp_shape_bvmul {sig : Sig} (M : Model sig) {σ₁ σ₂ τ : SmtSort}
    (a a' : M.Val σ₁) (b b' : M.Val σ₂) (w : M.Val τ)
    (h : evalBinaryOp M .bvmul ⟨σ₁, a⟩ ⟨σ₂, b⟩ = some ⟨τ, w⟩) :
    ∃ w', evalBinaryOp M .bvmul ⟨σ₁, a'⟩ ⟨σ₂, b'⟩ = some ⟨τ, w'⟩ := by
  cases σ₁ <;> (try (cases h; done)) <;> cases σ₂ <;> (try (cases h; done)) <;>
    first
      | (cases h; exact ⟨_, rfl⟩)
      | (unfold evalBinaryOp at h ⊢
         dsimp only at h ⊢
         split at h
         · rename_i hw; subst hw; simp only [↓reduceDIte] at h ⊢; exact sig_shape h _
         · cases h)

private theorem evalBinaryOp_shape_bvudiv {sig : Sig} (M : Model sig) {σ₁ σ₂ τ : SmtSort}
    (a a' : M.Val σ₁) (b b' : M.Val σ₂) (w : M.Val τ)
    (h : evalBinaryOp M .bvudiv ⟨σ₁, a⟩ ⟨σ₂, b⟩ = some ⟨τ, w⟩) :
    ∃ w', evalBinaryOp M .bvudiv ⟨σ₁, a'⟩ ⟨σ₂, b'⟩ = some ⟨τ, w'⟩ := by
  cases σ₁ <;> (try (cases h; done)) <;> cases σ₂ <;> (try (cases h; done)) <;>
    first
      | (cases h; exact ⟨_, rfl⟩)
      | (unfold evalBinaryOp at h ⊢
         dsimp only at h ⊢
         split at h
         · rename_i hw; subst hw; simp only [↓reduceDIte] at h ⊢; exact sig_shape h _
         · cases h)

private theorem evalBinaryOp_shape_bvurem {sig : Sig} (M : Model sig) {σ₁ σ₂ τ : SmtSort}
    (a a' : M.Val σ₁) (b b' : M.Val σ₂) (w : M.Val τ)
    (h : evalBinaryOp M .bvurem ⟨σ₁, a⟩ ⟨σ₂, b⟩ = some ⟨τ, w⟩) :
    ∃ w', evalBinaryOp M .bvurem ⟨σ₁, a'⟩ ⟨σ₂, b'⟩ = some ⟨τ, w'⟩ := by
  cases σ₁ <;> (try (cases h; done)) <;> cases σ₂ <;> (try (cases h; done)) <;>
    first
      | (cases h; exact ⟨_, rfl⟩)
      | (unfold evalBinaryOp at h ⊢
         dsimp only at h ⊢
         split at h
         · rename_i hw; subst hw; simp only [↓reduceDIte] at h ⊢; exact sig_shape h _
         · cases h)

private theorem evalBinaryOp_shape_bvsdiv {sig : Sig} (M : Model sig) {σ₁ σ₂ τ : SmtSort}
    (a a' : M.Val σ₁) (b b' : M.Val σ₂) (w : M.Val τ)
    (h : evalBinaryOp M .bvsdiv ⟨σ₁, a⟩ ⟨σ₂, b⟩ = some ⟨τ, w⟩) :
    ∃ w', evalBinaryOp M .bvsdiv ⟨σ₁, a'⟩ ⟨σ₂, b'⟩ = some ⟨τ, w'⟩ := by
  cases σ₁ <;> (try (cases h; done)) <;> cases σ₂ <;> (try (cases h; done)) <;>
    first
      | (cases h; exact ⟨_, rfl⟩)
      | (unfold evalBinaryOp at h ⊢
         dsimp only at h ⊢
         split at h
         · rename_i hw; subst hw; simp only [↓reduceDIte] at h ⊢; exact sig_shape h _
         · cases h)

private theorem evalBinaryOp_shape_bvsrem {sig : Sig} (M : Model sig) {σ₁ σ₂ τ : SmtSort}
    (a a' : M.Val σ₁) (b b' : M.Val σ₂) (w : M.Val τ)
    (h : evalBinaryOp M .bvsrem ⟨σ₁, a⟩ ⟨σ₂, b⟩ = some ⟨τ, w⟩) :
    ∃ w', evalBinaryOp M .bvsrem ⟨σ₁, a'⟩ ⟨σ₂, b'⟩ = some ⟨τ, w'⟩ := by
  cases σ₁ <;> (try (cases h; done)) <;> cases σ₂ <;> (try (cases h; done)) <;>
    first
      | (cases h; exact ⟨_, rfl⟩)
      | (unfold evalBinaryOp at h ⊢
         dsimp only at h ⊢
         split at h
         · rename_i hw; subst hw; simp only [↓reduceDIte] at h ⊢; exact sig_shape h _
         · cases h)

private theorem evalBinaryOp_shape_bvsmod {sig : Sig} (M : Model sig) {σ₁ σ₂ τ : SmtSort}
    (a a' : M.Val σ₁) (b b' : M.Val σ₂) (w : M.Val τ)
    (h : evalBinaryOp M .bvsmod ⟨σ₁, a⟩ ⟨σ₂, b⟩ = some ⟨τ, w⟩) :
    ∃ w', evalBinaryOp M .bvsmod ⟨σ₁, a'⟩ ⟨σ₂, b'⟩ = some ⟨τ, w'⟩ := by
  cases σ₁ <;> (try (cases h; done)) <;> cases σ₂ <;> (try (cases h; done)) <;>
    first
      | (cases h; exact ⟨_, rfl⟩)
      | (unfold evalBinaryOp at h ⊢
         dsimp only at h ⊢
         split at h
         · rename_i hw; subst hw; simp only [↓reduceDIte] at h ⊢; exact sig_shape h _
         · cases h)

private theorem evalBinaryOp_shape_bvshl {sig : Sig} (M : Model sig) {σ₁ σ₂ τ : SmtSort}
    (a a' : M.Val σ₁) (b b' : M.Val σ₂) (w : M.Val τ)
    (h : evalBinaryOp M .bvshl ⟨σ₁, a⟩ ⟨σ₂, b⟩ = some ⟨τ, w⟩) :
    ∃ w', evalBinaryOp M .bvshl ⟨σ₁, a'⟩ ⟨σ₂, b'⟩ = some ⟨τ, w'⟩ := by
  cases σ₁ <;> (try (cases h; done)) <;> cases σ₂ <;> (try (cases h; done)) <;>
    first
      | (cases h; exact ⟨_, rfl⟩)
      | (unfold evalBinaryOp at h ⊢
         dsimp only at h ⊢
         split at h
         · rename_i hw; subst hw; simp only [↓reduceDIte] at h ⊢; exact sig_shape h _
         · cases h)

private theorem evalBinaryOp_shape_bvlshr {sig : Sig} (M : Model sig) {σ₁ σ₂ τ : SmtSort}
    (a a' : M.Val σ₁) (b b' : M.Val σ₂) (w : M.Val τ)
    (h : evalBinaryOp M .bvlshr ⟨σ₁, a⟩ ⟨σ₂, b⟩ = some ⟨τ, w⟩) :
    ∃ w', evalBinaryOp M .bvlshr ⟨σ₁, a'⟩ ⟨σ₂, b'⟩ = some ⟨τ, w'⟩ := by
  cases σ₁ <;> (try (cases h; done)) <;> cases σ₂ <;> (try (cases h; done)) <;>
    first
      | (cases h; exact ⟨_, rfl⟩)
      | (unfold evalBinaryOp at h ⊢
         dsimp only at h ⊢
         split at h
         · rename_i hw; subst hw; simp only [↓reduceDIte] at h ⊢; exact sig_shape h _
         · cases h)

private theorem evalBinaryOp_shape_bvashr {sig : Sig} (M : Model sig) {σ₁ σ₂ τ : SmtSort}
    (a a' : M.Val σ₁) (b b' : M.Val σ₂) (w : M.Val τ)
    (h : evalBinaryOp M .bvashr ⟨σ₁, a⟩ ⟨σ₂, b⟩ = some ⟨τ, w⟩) :
    ∃ w', evalBinaryOp M .bvashr ⟨σ₁, a'⟩ ⟨σ₂, b'⟩ = some ⟨τ, w'⟩ := by
  cases σ₁ <;> (try (cases h; done)) <;> cases σ₂ <;> (try (cases h; done)) <;>
    first
      | (cases h; exact ⟨_, rfl⟩)
      | (unfold evalBinaryOp at h ⊢
         dsimp only at h ⊢
         split at h
         · rename_i hw; subst hw; simp only [↓reduceDIte] at h ⊢; exact sig_shape h _
         · cases h)

private theorem evalBinaryOp_shape_bvconcat {sig : Sig} (M : Model sig) {σ₁ σ₂ τ : SmtSort}
    (a a' : M.Val σ₁) (b b' : M.Val σ₂) (w : M.Val τ)
    (h : evalBinaryOp M .bvconcat ⟨σ₁, a⟩ ⟨σ₂, b⟩ = some ⟨τ, w⟩) :
    ∃ w', evalBinaryOp M .bvconcat ⟨σ₁, a'⟩ ⟨σ₂, b'⟩ = some ⟨τ, w'⟩ := by
  cases σ₁ <;> (try (cases h; done)) <;> cases σ₂ <;> (try (cases h; done)) <;>
    first
      | (cases h; exact ⟨_, rfl⟩)
      | (unfold evalBinaryOp at h ⊢
         dsimp only at h ⊢
         split at h
         · rename_i hw; subst hw; simp only [↓reduceDIte] at h ⊢; exact sig_shape h _
         · cases h)

private theorem evalBinaryOp_shape_bvult {sig : Sig} (M : Model sig) {σ₁ σ₂ τ : SmtSort}
    (a a' : M.Val σ₁) (b b' : M.Val σ₂) (w : M.Val τ)
    (h : evalBinaryOp M .bvult ⟨σ₁, a⟩ ⟨σ₂, b⟩ = some ⟨τ, w⟩) :
    ∃ w', evalBinaryOp M .bvult ⟨σ₁, a'⟩ ⟨σ₂, b'⟩ = some ⟨τ, w'⟩ := by
  cases σ₁ <;> (try (cases h; done)) <;> cases σ₂ <;> (try (cases h; done)) <;>
    first
      | (cases h; exact ⟨_, rfl⟩)
      | (unfold evalBinaryOp at h ⊢
         dsimp only at h ⊢
         split at h
         · rename_i hw; subst hw; simp only [↓reduceDIte] at h ⊢; exact sig_shape h _
         · cases h)

private theorem evalBinaryOp_shape_bvule {sig : Sig} (M : Model sig) {σ₁ σ₂ τ : SmtSort}
    (a a' : M.Val σ₁) (b b' : M.Val σ₂) (w : M.Val τ)
    (h : evalBinaryOp M .bvule ⟨σ₁, a⟩ ⟨σ₂, b⟩ = some ⟨τ, w⟩) :
    ∃ w', evalBinaryOp M .bvule ⟨σ₁, a'⟩ ⟨σ₂, b'⟩ = some ⟨τ, w'⟩ := by
  cases σ₁ <;> (try (cases h; done)) <;> cases σ₂ <;> (try (cases h; done)) <;>
    first
      | (cases h; exact ⟨_, rfl⟩)
      | (unfold evalBinaryOp at h ⊢
         dsimp only at h ⊢
         split at h
         · rename_i hw; subst hw; simp only [↓reduceDIte] at h ⊢; exact sig_shape h _
         · cases h)

private theorem evalBinaryOp_shape_bvslt {sig : Sig} (M : Model sig) {σ₁ σ₂ τ : SmtSort}
    (a a' : M.Val σ₁) (b b' : M.Val σ₂) (w : M.Val τ)
    (h : evalBinaryOp M .bvslt ⟨σ₁, a⟩ ⟨σ₂, b⟩ = some ⟨τ, w⟩) :
    ∃ w', evalBinaryOp M .bvslt ⟨σ₁, a'⟩ ⟨σ₂, b'⟩ = some ⟨τ, w'⟩ := by
  cases σ₁ <;> (try (cases h; done)) <;> cases σ₂ <;> (try (cases h; done)) <;>
    first
      | (cases h; exact ⟨_, rfl⟩)
      | (unfold evalBinaryOp at h ⊢
         dsimp only at h ⊢
         split at h
         · rename_i hw; subst hw; simp only [↓reduceDIte] at h ⊢; exact sig_shape h _
         · cases h)

private theorem evalBinaryOp_shape_bvsle {sig : Sig} (M : Model sig) {σ₁ σ₂ τ : SmtSort}
    (a a' : M.Val σ₁) (b b' : M.Val σ₂) (w : M.Val τ)
    (h : evalBinaryOp M .bvsle ⟨σ₁, a⟩ ⟨σ₂, b⟩ = some ⟨τ, w⟩) :
    ∃ w', evalBinaryOp M .bvsle ⟨σ₁, a'⟩ ⟨σ₂, b'⟩ = some ⟨τ, w'⟩ := by
  cases σ₁ <;> (try (cases h; done)) <;> cases σ₂ <;> (try (cases h; done)) <;>
    first
      | (cases h; exact ⟨_, rfl⟩)
      | (unfold evalBinaryOp at h ⊢
         dsimp only at h ⊢
         split at h
         · rename_i hw; subst hw; simp only [↓reduceDIte] at h ⊢; exact sig_shape h _
         · cases h)

private theorem evalBinaryOp_shape {sig : Sig} (M : Model sig) {op : NodeOp}
    (hop : isTacticBinaryOp op = true) {σ₁ σ₂ τ : SmtSort} (a a' : M.Val σ₁) (b b' : M.Val σ₂)
    (w : M.Val τ) (h : evalBinaryOp M op ⟨σ₁, a⟩ ⟨σ₂, b⟩ = some ⟨τ, w⟩) :
    ∃ w', evalBinaryOp M op ⟨σ₁, a'⟩ ⟨σ₂, b'⟩ = some ⟨τ, w'⟩ := by
  cases op <;> simp only [isTacticBinaryOp, Bool.false_eq_true] at hop
  case and => exact evalBinaryOp_shape_and M a a' b b' w h
  case or => exact evalBinaryOp_shape_or M a a' b b' w h
  case implies => exact evalBinaryOp_shape_implies M a a' b b' w h
  case eq => exact evalBinaryOp_shape_eq M a a' b b' w h
  case intAdd => exact evalBinaryOp_shape_intAdd M a a' b b' w h
  case intSub => exact evalBinaryOp_shape_intSub M a a' b b' w h
  case intMul => exact evalBinaryOp_shape_intMul M a a' b b' w h
  case intLe => exact evalBinaryOp_shape_intLe M a a' b b' w h
  case intLt => exact evalBinaryOp_shape_intLt M a a' b b' w h
  case bvand => exact evalBinaryOp_shape_bvand M a a' b b' w h
  case bvor => exact evalBinaryOp_shape_bvor M a a' b b' w h
  case bvxor => exact evalBinaryOp_shape_bvxor M a a' b b' w h
  case bvadd => exact evalBinaryOp_shape_bvadd M a a' b b' w h
  case bvsub => exact evalBinaryOp_shape_bvsub M a a' b b' w h
  case bvmul => exact evalBinaryOp_shape_bvmul M a a' b b' w h
  case bvudiv => exact evalBinaryOp_shape_bvudiv M a a' b b' w h
  case bvurem => exact evalBinaryOp_shape_bvurem M a a' b b' w h
  case bvsdiv => exact evalBinaryOp_shape_bvsdiv M a a' b b' w h
  case bvsrem => exact evalBinaryOp_shape_bvsrem M a a' b b' w h
  case bvsmod => exact evalBinaryOp_shape_bvsmod M a a' b b' w h
  case bvshl => exact evalBinaryOp_shape_bvshl M a a' b b' w h
  case bvlshr => exact evalBinaryOp_shape_bvlshr M a a' b b' w h
  case bvashr => exact evalBinaryOp_shape_bvashr M a a' b b' w h
  case bvconcat => exact evalBinaryOp_shape_bvconcat M a a' b b' w h
  case bvult => exact evalBinaryOp_shape_bvult M a a' b b' w h
  case bvule => exact evalBinaryOp_shape_bvule M a a' b b' w h
  case bvslt => exact evalBinaryOp_shape_bvslt M a a' b b' w h
  case bvsle => exact evalBinaryOp_shape_bvsle M a a' b b' w h

private theorem castVal?_shape {sig : Sig} {M : Model sig} {σ τ : SmtSort} {x : M.Val τ}
    {y : M.Val σ} (h : castVal? σ (some ⟨τ, x⟩) = some y) (x' : M.Val τ) :
    ∃ y', castVal? σ (some ⟨τ, x'⟩) = some y' := by
  simp only [castVal?] at h ⊢
  split at h
  · rename_i hτ; subst hτ; exact ⟨x', by simp⟩
  · cases h

private theorem buildArgsVal?_shape {sig : Sig} {M : Model sig} {α : Type}
    (f f' : α → Option (Σ σ, M.Val σ)) :
    ∀ (dom : List SmtSort) (ids : List α) (X : M.Args dom),
      (∀ c ∈ ids, ∀ σ x, f c = some ⟨σ, x⟩ → ∃ x', f' c = some ⟨σ, x'⟩) →
      buildArgsVal? dom (ids.map f) = some X → ∃ X', buildArgsVal? dom (ids.map f') = some X'
  | [], [], _, _, _ => ⟨.nil, rfl⟩
  | σ :: σs, c :: cs, X, hf, h => by
    simp only [List.map_cons, buildArgsVal?] at h ⊢
    cases hc : f c with
    | none => rw [hc] at h; simp [castVal?] at h
    | some v =>
      obtain ⟨τ, x⟩ := v
      obtain ⟨x', hx'⟩ := hf c List.mem_cons_self τ x hc
      rw [hc] at h; rw [hx']
      cases hcast : castVal? σ (some ⟨τ, x⟩) with
      | none => rw [hcast] at h; simp at h
      | some y =>
        rw [hcast] at h
        cases hb : buildArgsVal? σs (cs.map f) with
        | none => rw [hb] at h; simp at h
        | some Xs =>
          obtain ⟨Xs', hXs'⟩ := buildArgsVal?_shape f f' σs cs Xs
            (fun c hc => hf c (List.mem_cons_of_mem _ hc)) hb
          obtain ⟨y', hy'⟩ := castVal?_shape hcast x'
          rw [hy', hXs']; exact ⟨_, rfl⟩
  | [], _ :: _, _, _, h => by simp [buildArgsVal?] at h
  | _ :: _, [], _, _, h => by simp [buildArgsVal?] at h

private theorem evalSymApply_shape {sig : Sig} (M : Model sig) (symId : Nat) {α : Type}
    (f f' : α → Option (Σ σ, M.Val σ)) (ids : List α)
    (hf : ∀ c ∈ ids, ∀ σ x, f c = some ⟨σ, x⟩ → ∃ x', f' c = some ⟨σ, x'⟩) {τ : SmtSort}
    {w : M.Val τ} (h : evalSymApply M symId (ids.map f) = some ⟨τ, w⟩) :
    ∃ w', evalSymApply M symId (ids.map f') = some ⟨τ, w'⟩ := by
  unfold evalSymApply at h ⊢
  split at h
  · rename_i hlt
    simp only [hlt, ↓reduceDIte]
    dsimp only at h
    split at h
    · rename_i X hX
      obtain ⟨X', hX'⟩ := buildArgsVal?_shape f f' _ ids X hf hX
      rw [hX']
      exact sig_shape h _
    · cases h
  · cases h

/-- A `forall` node evaluates (at every environment, if at one) to the `evalForall` of its body. -/
private theorem evalDagNode_forall {sig : Sig} {dag : DagTable} {M : Model sig}
    {ρ : Spec.VarEnv M} {j : Nat} {r : NodeRec} {dv : Σ σ, M.Val σ}
    (hr : dag.nodes[j]? = some r) (har : r.ar = .pooled)
    (hop : NodeOp.ofUInt16? r.op = some .forallOp) (h : evalDagNode dag M ρ j = some dv) :
    ∃ vs, 2 ≤ r.a1.toNat ∧ r.a0.toNat + r.a1.toNat ≤ dag.pool.size ∧
      ((dag.pool[r.a0.toNat + (r.a1.toNat - 1)]?.getD 0).toNat) < j ∧
      decodeBinderVars dag r.a0.toNat (r.a1.toNat - 1) = some vs ∧
      resolveSort dag.sorts r.sortId.toNat = some .bool ∧
      ∀ ρ' : Spec.VarEnv M, evalDagNode dag M ρ' j = some ⟨.bool, evalForall M vs (fun ρ'' =>
          match evalDagNode dag M ρ'' ((dag.pool[r.a0.toNat + (r.a1.toNat - 1)]?.getD 0).toNat) with
          | some ⟨.bool, p⟩ => p
          | _ => False) ρ'⟩ := by
  have hgen : ∀ ρ' : Spec.VarEnv M, evalDagNode dag M ρ' j =
      match resolveSort dag.sorts r.sortId.toNat with
      | none => none
      | some resSort =>
        if r.a0.toNat + r.a1.toNat ≤ dag.pool.size then
          if 2 ≤ r.a1.toNat then
            if _ : (dag.pool[r.a0.toNat + (r.a1.toNat - 1)]?.getD 0).toNat < j then
              match decodeBinderVars dag r.a0.toNat (r.a1.toNat - 1) with
              | some vs =>
                if resSort == .bool then
                  some ⟨.bool, evalForall M vs (fun ρ'' =>
                    match evalDagNode dag M ρ''
                      ((dag.pool[r.a0.toNat + (r.a1.toNat - 1)]?.getD 0).toNat) with
                    | some ⟨.bool, p⟩ => p
                    | _ => False) ρ'⟩
                else none
              | none => none
            else none
          else none
        else none := by
    intro ρ'
    conv => lhs; unfold evalDagNode
    rw [hr]; dsimp only; rw [hop]
    cases resolveSort dag.sorts r.sortId.toNat with
    | none => rfl
    | some rs => dsimp only; rw [har]; dsimp only; rfl
  rw [hgen ρ] at h
  cases hs : resolveSort dag.sorts r.sortId.toNat with
  | none => rw [hs] at h; cases h
  | some rs =>
    rw [hs] at h; dsimp only at h
    split at h
    · rename_i hpb
      split at h
      · rename_i h2
        split at h
        · rename_i hb
          split at h
          · rename_i vs hvs
            split at h
            · rename_i hrs
              have hrs' : rs = .bool := by simpa using hrs
              subst hrs'
              refine ⟨vs, h2, hpb, hb, hvs, rfl, fun ρ' => ?_⟩
              rw [hgen ρ', hs]
              simp only [hpb, h2, hb, hvs, ↓reduceIte, ↓reduceDIte, beq_self_eq_true]
            · cases h
          · cases h
        · cases h
      · cases h
    · cases h

private theorem map_children_shape {sig : Sig} {M : Model sig} {i : Nat}
    (f f' : Nat → Option (DynVal M.R M.U M.D))
    (hff : ∀ m < i, ∀ σ v, f m = some ⟨σ, v⟩ → ∃ v', f' m = some ⟨σ, v'⟩) :
    ∀ (l : List UInt32) (ws : List (DynVal M.R M.U M.D)),
      l.map (fun cid => if _ : cid.toNat < i then f cid.toNat else none) = ws.map some →
      ∃ ws' : List (DynVal M.R M.U M.D),
        l.map (fun cid => if _ : cid.toNat < i then f' cid.toNat else none) = ws'.map some ∧
          ws'.map (·.1) = ws.map (·.1)
  | [], ws, h => by
    cases ws with
    | nil => exact ⟨[], rfl, rfl⟩
    | cons => simp at h
  | c :: l, ws, h => by
    cases ws with
    | nil => simp at h
    | cons w ws =>
      simp only [List.map_cons, List.cons.injEq] at h
      obtain ⟨h1, h2⟩ := h
      obtain ⟨ws', h', hs'⟩ := map_children_shape f f' hff l ws h2
      by_cases hc : c.toNat < i
      · simp only [hc, ↓reduceDIte] at h1
        obtain ⟨σ, v⟩ := w
        obtain ⟨v', hv'⟩ := hff _ hc σ v h1
        exact ⟨⟨σ, v'⟩ :: ws',
          by simp only [List.map_cons, hc, ↓reduceDIte, hv', h'], by simp [hs']⟩
      · simp [hc] at h1

/-- Whether evaluation of a node succeeds, and at which sort, does not depend on the environment. -/
private theorem evalDagNode_shape {nU : Nat} {bvs ds : List Nat} {p : SundanceProb}
    (hwf : TacticProbWf nU bvs ds p) (M : Model (probToSig p)) :
    ∀ (i : Nat) (ρ ρ' : Spec.VarEnv M) (σ : SmtSort) (v : M.Val σ),
      evalDagNode (probToDag p) M ρ i = some ⟨σ, v⟩ →
      ∃ v', evalDagNode (probToDag p) M ρ' i = some ⟨σ, v'⟩ := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro ρ ρ' σ v hev
    have hndDag : ∀ k : Nat, (probToDag p).nodes[k]? = p.nodes[k]? := fun _ => rfl
    cases hnd : p.nodes[i]? with
    | none => rw [evalDagNode.eq_def, hndDag, hnd] at hev; cases hev
    | some r =>
      have hrMem : r ∈ p.nodes.toList := Array.mem_toList_iff.mpr (Array.mem_of_getElem? hnd)
      rcases hwf.nodesOk r hrMem with hrOk | ⟨hpool, hfop⟩
      · rw [evalDagNode.eq_def, hndDag, hnd] at hev ⊢
        dsimp only at hev ⊢
        cases hop : NodeOp.ofUInt16? r.op with
        | none => rw [hop] at hev; cases hev
        | some op =>
          rw [hop] at hev
          cases hsort : resolveSort (probToDag p).sorts r.sortId.toNat with
          | none => rw [hsort] at hev; cases hev
          | some resSort =>
            rw [hsort] at hev
            dsimp only at hev ⊢
            cases har : r.ar with
            | pooled =>
              obtain ⟨op', hop', hPooled⟩ := hrOk.1 har
              rw [hop] at hop'; cases hop'
              rw [har] at hev; dsimp only at hev ⊢
              cases op with
              | ite =>
                split at hev
                · rename_i hPoolOk
                  simp only [hPoolOk, ↓reduceIte]
                  obtain ⟨c, σ', t, e, hvals, hdv⟩ := evalPooledOp_ite_some hev
                  obtain ⟨ws', hws', hsrt⟩ := map_children_shape
                    (fun m => evalDagNode (probToDag p) M ρ m)
                    (fun m => evalDagNode (probToDag p) M ρ' m)
                    (fun m hm σ v hv => ih m hm ρ ρ' σ v hv) _ [⟨.bool, c⟩, ⟨σ', t⟩, ⟨σ', e⟩]
                    (by rw [hvals]; rfl)
                  rcases ws' with _ | ⟨⟨s0, c'⟩, _ | ⟨⟨s1, t'⟩, _ | ⟨⟨s2, e'⟩, _ | _⟩⟩⟩ <;>
                    simp at hsrt
                  obtain ⟨rfl, rfl, rfl⟩ := hsrt
                  injection hdv with h1 _
                  subst h1
                  rw [hws']
                  exact ⟨Ops.Core.smtIte c' t' e', by simp [evalPooledOp]⟩
                · cases hev
              | _ => simp [isTacticPooledOp] at hPooled
            | inline0 => rw [har] at hev; exact ⟨v, hev⟩
            | literal => rw [har] at hev; exact ⟨v, hev⟩
            | symRef =>
              rw [har] at hev; dsimp only at hev ⊢
              split at hev
              · cases hev
              · rename_i hc
                simp only [hc, ↓reduceIte, Bool.false_eq_true]
                cases hs : (probToDag p).syms[r.a0.toNat]? with
                | none => rw [hs] at hev; cases hev
                | some sr =>
                  rw [hs] at hev; dsimp only at hev ⊢
                  split at hev
                  · cases hev
                  · rename_i hc2
                    simp only [hc2, ↓reduceIte, Bool.false_eq_true]
                    split at hev
                    · rename_i hv
                      simp only [hv, ↓reduceIte]
                      exact sig_shape hev _
                    · rename_i hv
                      simp only [hv, ↓reduceIte, Bool.false_eq_true]
                      exact ⟨v, hev⟩
            | inline1 =>
              rw [har] at hev; dsimp only at hev ⊢
              obtain ⟨op', hop', hun⟩ := hrOk.2.2.1 har
              rw [hop] at hop'; cases hop'
              split at hev
              · rename_i hc
                simp only [hc, ↓reduceDIte]
                cases h0 : evalDagNode (probToDag p) M ρ r.a0.toNat with
                | none => rw [h0] at hev; cases hev
                | some v0 =>
                  obtain ⟨σ0, x0⟩ := v0
                  rw [h0] at hev
                  obtain ⟨x0', h0'⟩ := ih _ hc ρ ρ' σ0 x0 h0
                  rw [h0']
                  exact evalUnaryOp_shape M hun _ _ x0 x0' v hev
              · cases hev
            | inline2 =>
              rw [har] at hev; dsimp only at hev ⊢
              obtain ⟨op', hop', hbin⟩ := hrOk.2.2.2.1 har
              rw [hop] at hop'; cases hop'
              have hidx := (tacticBinaryOp_not_dt_or_idx hbin).2
              split at hev
              · rename_i hc0
                split at hev
                · rename_i hc1
                  simp only [hc0, hc1, ↓reduceDIte, hidx, Bool.false_eq_true, ↓reduceIte] at hev ⊢
                  cases h0 : evalDagNode (probToDag p) M ρ r.a0.toNat with
                  | none => rw [h0] at hev; cases hev
                  | some v0 =>
                    cases h1 : evalDagNode (probToDag p) M ρ r.a1.toNat with
                    | none => rw [h0, h1] at hev; cases hev
                    | some v1 =>
                      obtain ⟨σ0, x0⟩ := v0
                      obtain ⟨σ1, x1⟩ := v1
                      rw [h0, h1] at hev
                      obtain ⟨x0', h0'⟩ := ih _ hc0 ρ ρ' σ0 x0 h0
                      obtain ⟨x1', h1'⟩ := ih _ hc1 ρ ρ' σ1 x1 h1
                      rw [h0', h1']
                      exact evalBinaryOp_shape M hbin x0 x0' x1 x1' v hev
                · cases hev
              · cases hev
            | symApp =>
              rw [har] at hev; dsimp only at hev ⊢
              split at hev
              · rename_i hc
                simp only [hc, ↓reduceIte]
                refine evalSymApply_shape M _ _ _ _ (fun c _ τ x hx => ?_) hev
                split at hx
                · rename_i hci
                  simp only [hci, ↓reduceDIte]
                  exact ih _ hci ρ ρ' τ x hx
                · cases hx
              · cases hev
      · obtain ⟨vs, -, -, -, -, -, hall⟩ := evalDagNode_forall hnd hpool hfop hev
        have h1 := hall ρ
        rw [hev] at h1
        injection h1 with h1
        injection h1 with h1 _
        subst h1
        exact ⟨_, hall ρ'⟩

private theorem extractBounded_succ_inv {pool : Array UInt32} {b off k : Nat}
    {bs : List { c : Nat // c < b }}
    (h : extractBoundedPoolChildren? pool b off (k + 1) = some bs) :
    ∃ (hoff : off < pool.size) (hc : pool[off].toNat < b) (rest : List { c : Nat // c < b }),
      extractBoundedPoolChildren? pool b (off + 1) k = some rest ∧ bs = ⟨_, hc⟩ :: rest := by
  rw [extractBoundedPoolChildren?.eq_def] at h
  by_cases hoff : off < pool.size
  · by_cases hc : pool[off].toNat < b
    · cases hr : extractBoundedPoolChildren? pool b (off + 1) k with
      | none => simp [hoff, hc, hr] at h
      | some rest =>
        simp only [hoff, hc, hr, ↓reduceDIte, Option.some.injEq] at h
        exact ⟨hoff, hc, rest, rfl, h.symm⟩
    · simp [hoff, hc] at h
  · simp [hoff] at h

private theorem extractBounded_succ {pool : Array UInt32} {b off k : Nat}
    (hoff : off < pool.size) (hc : pool[off].toNat < b) {rest : List { c : Nat // c < b }}
    (h : extractBoundedPoolChildren? pool b (off + 1) k = some rest) :
    extractBoundedPoolChildren? pool b off (k + 1) = some (⟨_, hc⟩ :: rest) := by
  rw [extractBoundedPoolChildren?.eq_def]
  simp only [hoff, hc, h, ↓reduceDIte]

private theorem extractBounded_exists (pool : Array UInt32) (b : Nat) :
    ∀ (k off : Nat), off + k ≤ pool.size → (∀ t < k, ((pool[off + t]?).getD 0).toNat < b) →
      ∃ bs, extractBoundedPoolChildren? pool b off k = some bs
  | 0, _, _, _ => ⟨[], rfl⟩
  | k + 1, off, hle, hlt => by
    have hoff : off < pool.size := by omega
    have h0 := hlt 0 (by omega)
    simp only [Nat.add_zero, Array.getElem?_eq_getElem hoff, Option.getD_some] at h0
    obtain ⟨bs, hbs⟩ := extractBounded_exists pool b k (off + 1) (by omega) (fun t ht => by
      have := hlt (t + 1) (by omega)
      rwa [show off + (t + 1) = off + 1 + t by omega] at this)
    exact ⟨_, extractBounded_succ hoff h0 hbs⟩

private theorem extractBounded_split (pool : Array UInt32) (b : Nat) :
    ∀ (k off : Nat) (bs : List { c : Nat // c < b }),
      extractBoundedPoolChildren? pool b off (k + 1) = some bs →
      ∃ init last, splitBoundedInitLast? bs = some (init, last) ∧
        extractBoundedPoolChildren? pool b off k = some init ∧
        last.val = ((pool[off + k]?).getD 0).toNat
  | 0, off, bs, h => by
    obtain ⟨hoff, hc, rest, hrest, rfl⟩ := extractBounded_succ_inv h
    have : rest = [] := by simpa [extractBoundedPoolChildren?] using hrest.symm
    subst this
    exact ⟨[], _, rfl, rfl, by simp [Array.getElem?_eq_getElem hoff]⟩
  | k + 1, off, bs, h => by
    obtain ⟨hoff, hc, rest, hrest, rfl⟩ := extractBounded_succ_inv h
    obtain ⟨init, last, hsp, hext, hlast⟩ := extractBounded_split pool b k (off + 1) rest hrest
    obtain ⟨_, _, y, zs, hrest2, rfl⟩ := extractBounded_succ_inv hrest
    refine ⟨_ :: init, last, ?_, extractBounded_succ hoff hc hext, ?_⟩
    · simp only [splitBoundedInitLast?, hsp]
    · rw [hlast, show off + 1 + k = off + (k + 1) by omega]

private theorem nodeOp_symRef_of_ofUInt16? {u : UInt16}
    (h : NodeOp.ofUInt16? u = some .symRef) : u = NodeOp.symRef.toUInt16 := by
  unfold NodeOp.ofUInt16? at h
  split at h <;> cases h <;> rfl

private theorem lawfulBEq_arityCode : LawfulBEq ArityCode where
  eq_of_beq {a b} h := by cases a <;> cases b <;> first | rfl | cases h
  rfl {a} := by cases a <;> rfl

private theorem lawfulBEq_symKind : LawfulBEq SymKind where
  eq_of_beq {a b} h := by cases a <;> cases b <;> first | rfl | cases h
  rfl {a} := by cases a <;> rfl

private theorem lawfulBEq_nodeOp : LawfulBEq NodeOp where
  eq_of_beq {a b} h :=
    have hidx : a.ctorIdx = b.ctorIdx := _root_.of_decide_eq_true h
    (NodeOp.ofNat_ctorIdx a).symm.trans
      ((congrArg NodeOp.ofNat hidx).trans (NodeOp.ofNat_ctorIdx b))
  rfl {a} := by change decide (a.ctorIdx = a.ctorIdx) = true; simp

private theorem resolveBinders_of_decode {p q : SundanceProb} (d : DagView)
    (hd_node : ∀ j < p.nodes.size, d.nodeRec? j = p.nodes[j]?)
    (hd_sym : ∀ j, d.symRec? j = p.syms[j]?)
    (hdSort : ∀ sid σ, resolveSort p.sorts sid = some σ → d.sortOfExt sid = σ)
    (hpool : ∀ t < p.pool.size, q.pool[t]? = p.pool[t]?) {b : Nat} (hb : b ≤ p.nodes.size) :
    ∀ (k off : Nat) (bs : List { c : Nat // c < b }) (vs : List (Nat × SmtSort)),
      extractBoundedPoolChildren? q.pool b off k = some bs →
      decodeBinderVars (probToDag p) off k = some vs → off + k ≤ p.pool.size →
      d.resolveBinderVarsExt? (bs.map Subtype.val) = some vs
  | 0, _, bs, vs, hbs, hvs, _ => by
    simp only [extractBoundedPoolChildren?, Option.some.injEq] at hbs
    simp only [decodeBinderVars, Option.some.injEq] at hvs
    subst hbs hvs; rfl
  | k + 1, off, bs, vs, hbs, hvs, hle => by
    haveI := lawfulBEq_arityCode
    haveI := lawfulBEq_symKind
    haveI := lawfulBEq_nodeOp
    have hoffP : off < p.pool.size := by omega
    have hq := hpool off hoffP
    obtain ⟨hoffQ, hc, rest, hrest, rfl⟩ := extractBounded_succ_inv hbs
    have hqv : q.pool[off] = p.pool[off] := by
      have := hq; rw [Array.getElem?_eq_getElem hoffQ, Array.getElem?_eq_getElem hoffP] at this
      exact Option.some.inj this
    unfold decodeBinderVars at hvs
    have hpoolDag : (probToDag p).pool = p.pool := rfl
    have hnodesDag : (probToDag p).nodes = p.nodes := rfl
    have hsymsDag : (probToDag p).syms = p.syms := rfl
    have hsortsDag : (probToDag p).sorts = p.sorts := rfl
    rw [hpoolDag, Array.getElem?_eq_getElem hoffP] at hvs
    simp only [Option.bind_eq_bind, Option.bind_some, hnodesDag] at hvs
    rw [hqv] at hc
    cases hvn : p.nodes[p.pool[off].toNat]? with
    | none => rw [hvn] at hvs; cases hvs
    | some vn =>
      rw [hvn] at hvs
      simp only [Option.bind_some] at hvs
      split at hvs
      · cases hvs
      · rename_i hchk
        simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Classical.not_not] at hchk
        obtain ⟨⟨har, hop⟩, ha1⟩ := hchk
        rw [hsymsDag] at hvs
        cases hsr : p.syms[vn.a0.toNat]? with
        | none => rw [hsr] at hvs; cases hvs
        | some sr =>
          rw [hsr] at hvs
          simp only [Option.bind_some] at hvs
          split at hvs
          · cases hvs
          · rename_i hchk2
            simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or,
              Classical.not_not] at hchk2
            obtain ⟨⟨hk, har0⟩, hret⟩ := hchk2
            rw [hsortsDag] at hvs
            cases hσ : resolveSort p.sorts sr.retSort.toNat with
            | none => rw [hσ] at hvs; cases hvs
            | some σ =>
              rw [hσ] at hvs
              simp only [Option.bind_some] at hvs
              cases hrv : decodeBinderVars (probToDag p) (off + 1) k with
              | none => rw [hrv] at hvs; cases hvs
              | some rvs =>
                rw [hrv] at hvs
                simp only [Option.bind_some, Option.some.injEq] at hvs
                subst hvs
                have ihr := resolveBinders_of_decode d hd_node hd_sym hdSort hpool hb k
                  (off + 1) rest rvs hrest hrv (by omega)
                have hnode : d.nodeRec? (p.pool[off].toNat) = some vn :=
                  (hd_node _ (by omega)).trans hvn
                have hopEq := nodeOp_symRef_of_ofUInt16? hop
                have hsortEq : d.sortOfExt vn.sortId.toNat = σ := by
                  rw [← hret]; exact hdSort _ _ hσ
                simp only [List.map_cons, DagView.resolveBinderVarsExt?,
                  DagView.varBinderAtExt?, hqv, hnode, har, hopEq, ha1, hd_sym, hsr,
                  hk, har0, hret, hsortEq, ihr, bne_self_eq_false, Bool.or_self,
                  Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.and_self,
                  Option.bind_eq_bind, Option.bind_some]

private theorem evalSymApply_imp_liftModelExt {p q : SundanceProb}
    (hf : ProbExtendsFacts p q) (hSig : q.toProb.sigExt = probToSig p)
    (M : Model (probToSig p)) (symId : Nat)
    (dvs : List (DynVal M.R M.U M.D)) (dv : DynVal M.R M.U M.D)
    (hevS : evalSymApply M symId (dvs.map Option.some) = some dv) :
    let Mq : Model q.toProb.sigExt := transportModel hSig.symm M
    let d : DagView := DagView.ofProb q.toProb
    ∃ hSym : symId < d.nSyms,
      (do
        let argsVal ← castDynArgs?
          (d.sigExt.funs.get ⟨symId, by rw [d.sigExt_funs_length]; exact hSym⟩).args dvs
        some (⟨(d.sigExt.funs.get ⟨symId, by rw [d.sigExt_funs_length]; exact hSym⟩).ret,
          (d.liftModelExt Mq).symApply
            ⟨symId, by rw [d.sigExt_funs_length]; exact hSym⟩ argsVal⟩ :
          DynVal M.R M.U M.D)) = some dv := by
  intro Mq d
  have hd_nSyms : d.nSyms = p.syms.size := by
    simp [d, DagView.ofProb, DagView.nSyms, SundanceProb.toProb, hf.syms, emptyCert]
  have hqFunsLen : q.toProb.sigExt.funs.length = p.syms.size := by
    simp [Prob.sigExt, SundanceProb.toProb, hf.syms]
  have hLiftApply : ∀ (hSym : symId < d.nSyms),
      let fIdx : Fin d.sigExt.funs.length :=
        ⟨symId, by rw [d.sigExt_funs_length]; exact hSym⟩
      let fIdx0 : Fin q.toProb.sigExt.funs.length :=
        ⟨symId, by rw [hqFunsLen, ← hd_nSyms]; exact hSym⟩
      (do
        let argsVal ← castDynArgs? (d.sigExt.funs.get fIdx).args dvs
        some (⟨(d.sigExt.funs.get fIdx).ret,
          (d.liftModelExt Mq).symApply fIdx argsVal⟩ : DynVal M.R M.U M.D)) =
      (do
        let argsVal ← castDynArgs? (q.toProb.sigExt.funs.get fIdx0).args dvs
        some (⟨(q.toProb.sigExt.funs.get fIdx0).ret,
          Mq.symApply fIdx0 argsVal⟩ : DynVal M.R M.U M.D)) := by
    intro hSym fIdx fIdx0
    have hlt0 : symId < q.toProb.sigExt.funs.length := fIdx0.2
    have hfunEq : q.toProb.sigExt.funs.get fIdx0 = d.sigExt.funs.get fIdx :=
      (funs_get_eq_of_take d.sigExt_funs_take hlt0).symm
    have hsymEq : (d.liftModelExt Mq).sym fIdx = hfunEq ▸ Mq.sym fIdx0 := by
      simp only [DagView.liftModelExt, Cpc.Wire.liftModel, d, DagView.ofProb, hlt0,
        ↓reduceDIte, fIdx, fIdx0]
    have hHelper : ∀ {fs0 fs1 : FunSig} (hfEq : fs0 = fs1)
        (g0 : FunVal M.R M.U M.D fs0.args fs0.ret)
        (g1 : FunVal M.R M.U M.D fs1.args fs1.ret),
        g1 = hfEq ▸ g0 →
        (do let av ← castDynArgs? fs1.args dvs; some (⟨fs1.ret, FunVal.apply g1 av⟩ :
          DynVal M.R M.U M.D)) =
        (do let av ← castDynArgs? fs0.args dvs; some (⟨fs0.ret, FunVal.apply g0 av⟩ :
          DynVal M.R M.U M.D)) := by
      intro fs0 fs1 hfEq g0 g1 hgEq; subst hfEq; subst hgEq; rfl
    exact hHelper hfunEq (Mq.sym fIdx0) ((d.liftModelExt Mq).sym fIdx) hsymEq
  have hTransApply : ∀ (hltQ : symId < q.toProb.sigExt.funs.length)
      (hltP : symId < (probToSig p).funs.length),
      (do
        let argsVal ← castDynArgs? (q.toProb.sigExt.funs.get ⟨symId, hltQ⟩).args dvs
        some (⟨(q.toProb.sigExt.funs.get ⟨symId, hltQ⟩).ret,
          Mq.symApply ⟨symId, hltQ⟩ argsVal⟩ : DynVal M.R M.U M.D)) =
      (do
        let argsVal ← castDynArgs? ((probToSig p).funs.get ⟨symId, hltP⟩).args dvs
        some (⟨((probToSig p).funs.get ⟨symId, hltP⟩).ret,
          M.symApply ⟨symId, hltP⟩ argsVal⟩ : DynVal M.R M.U M.D)) := by
    intro hltQ hltP
    have hGen : ∀ (s1 s2 : Sig) (hE : s1 = s2) (M1 : Model s1)
        (h1 : symId < s1.funs.length) (h2 : symId < s2.funs.length)
        (dvs' : List (DynVal M1.R M1.U M1.D)),
        (do
          let av ← castDynArgs? (s2.funs.get ⟨symId, h2⟩).args dvs'
          some (⟨(s2.funs.get ⟨symId, h2⟩).ret,
            (transportModel hE M1).symApply ⟨symId, h2⟩ av⟩ : DynVal M1.R M1.U M1.D)) =
        (do
          let av ← castDynArgs? (s1.funs.get ⟨symId, h1⟩).args dvs'
          some (⟨(s1.funs.get ⟨symId, h1⟩).ret,
            M1.symApply ⟨symId, h1⟩ av⟩ : DynVal M1.R M1.U M1.D)) := by
      intro s1 s2 hE M1 h1 h2 dvs'; subst hE; rfl
    exact hGen (probToSig p) q.toProb.sigExt hSig.symm M hltP hltQ dvs
  unfold evalSymApply at hevS
  split at hevS
  · rename_i hltP
    have hSym : symId < d.nSyms := by
      rw [hd_nSyms]; simpa [probToSig, dagToSig, probToDag] using hltP
    have hltQ : symId < q.toProb.sigExt.funs.length := by
      rw [hqFunsLen, ← hd_nSyms]; exact hSym
    refine ⟨hSym, ?_⟩
    rw [hLiftApply hSym, hTransApply hltQ hltP]
    dsimp only at hevS
    cases hba : buildArgsVal? ((probToSig p).funs.get ⟨symId, hltP⟩).args
        (dvs.map Option.some) with
    | none => rw [hba] at hevS; cases hevS
    | some av =>
      rw [hba] at hevS
      simp only [Option.some.injEq] at hevS
      rw [castDynArgs?_of_buildArgsVal? hba]
      simpa [Option.bind_some] using hevS
  · cases hevS

private theorem evalDagNode_imp_evalNodeExt?_aux {nU : Nat} {bvs ds : List Nat}
    {p q : SundanceProb} (hwf : TacticProbWf nU bvs ds p) (hf : ProbExtendsFacts p q)
    (hSig : q.toProb.sigExt = probToSig p) (M : Model (probToSig p))
    (hBody : ∀ (j : Nat) (r : NodeRec), p.nodes[j]? = some r → r.ar = .pooled →
      NodeOp.ofUInt16? r.op = some .forallOp → ∀ ρ : Spec.VarEnv M, ∃ P,
        evalDagNode (probToDag p) M ρ ((p.pool[r.a0.toNat + (r.a1.toNat - 1)]?.getD 0).toNat) =
          some ⟨.bool, P⟩) :
    let Mq : Model q.toProb.sigExt := transportModel hSig.symm M
    let d : DagView := DagView.ofProb q.toProb
    ∀ i < p.nodes.size, ∀ (ρ : Spec.VarEnv M) (env : Cpc.Wire.VarEnv M.R M.U M.D),
      VarRel M ρ env → ∀ (dv : DynVal M.R M.U M.D),
      evalDagNode (probToDag p) M ρ i = some dv →
      d.evalNodeExt? (d.liftModelExt Mq) i env = some dv := by
  intro Mq d
  obtain ⟨xn, hxn⟩ := hf.nodes
  obtain ⟨xp, hxp⟩ := hf.pool
  obtain ⟨xl, hxl⟩ := hf.lits
  have hd_nSyms : d.nSyms = p.syms.size := by
    simp [d, DagView.ofProb, DagView.nSyms, SundanceProb.toProb, hf.syms, emptyCert]
  have hd_node : ∀ j < p.nodes.size, d.nodeRec? j = p.nodes[j]? := by
    intro j hj
    have hlt : j < (p.nodes ++ xn).size := by simp; omega
    simp only [d, DagView.ofProb, DagView.nodeRec?, SundanceProb.toProb, hxn, hlt, ↓reduceDIte,
      Array.getElem?_eq_getElem hj, Array.getElem_append_left hj]
  have hd_sym : ∀ j, d.symRec? j = p.syms[j]? := by
    intro j
    simp only [d, DagView.ofProb, DagView.symRec?, SundanceProb.toProb, hf.syms, emptyCert]
    by_cases hj : j < p.syms.size <;> simp [hj]
  have hpoolEq : ∀ t < p.pool.size, q.pool[t]? = p.pool[t]? := by
    intro t ht; rw [hxp]; exact Array.getElem?_append_left ht
  have hdSort : ∀ sid σ, resolveSort p.sorts sid = some σ → d.sortOfExt sid = σ := by
    intro sid σ hs
    unfold DagView.sortOfExt DagView.resolvedSortsExt
    dsimp only [d, DagView.ofProb, SundanceProb.toProb, emptyCert,
      List.toList_toArray, List.append_nil, resolveSortsTotalMode]
    rw [hf.sorts, hwf.sorts, resolvedSortsExt_mkSorts_getElem? hwf.tab]
    rw [hwf.sorts] at hs; simp [hs]
  have hd_pool : ∀ j < p.nodes.size, d.poolForNode j = q.pool := by
    intro j hj
    have hlt : j < (p.nodes ++ xn).size := by simp; omega
    simp only [d, DagView.ofProb, DagView.poolForNode, SundanceProb.toProb, hxn, hlt, ↓reduceIte]
  have hd_lits : ∀ j < p.nodes.size, d.litsForNode j = q.lits := by
    intro j hj
    have hlt : j < (p.nodes ++ xn).size := by simp; omega
    simp only [d, DagView.ofProb, DagView.litsForNode, SundanceProb.toProb, hxn, hlt, ↓reduceIte]
  have hEvalSym : ∀ (symId : Nat) (dvs : List (DynVal M.R M.U M.D)) (dv : DynVal M.R M.U M.D),
      evalSymApply M symId (dvs.map Option.some) = some dv →
      ∃ hSym : symId < d.nSyms,
        (do
          let argsVal ← castDynArgs?
            (d.sigExt.funs.get ⟨symId, by rw [d.sigExt_funs_length]; exact hSym⟩).args dvs
          some (⟨(d.sigExt.funs.get ⟨symId, by rw [d.sigExt_funs_length]; exact hSym⟩).ret,
            (d.liftModelExt Mq).symApply
              ⟨symId, by rw [d.sigExt_funs_length]; exact hSym⟩ argsVal⟩ :
            DynVal M.R M.U M.D)) = some dv :=
    evalSymApply_imp_liftModelExt hf hSig M
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi ρ env hrel dv hev
    have hev0 := hev
    rw [evalNodeExt?_eq d (d.liftModelExt Mq) i env]
    unfold evalDagStepExt?
    cases hndSome : p.nodes[i]? with
    | none => exact absurd hndSome (by rw [Array.getElem?_eq_getElem hi]; simp)
    | some r =>
      have hnd : d.nodeRec? i = some r := (hd_node i hi).trans hndSome
      have hrMem : r ∈ p.nodes.toList := Array.mem_toList_iff.mpr (Array.mem_of_getElem? hndSome)
      have hrWf' := hwf.nodesOk r hrMem
      conv at hev => lhs; unfold evalDagNode
      have hndDag : (probToDag p).nodes[i]? = some r := hndSome
      rw [hndDag] at hev
      dsimp only at hev
      cases hop : NodeOp.ofUInt16? r.op with
      | none => rw [hop] at hev; cases hev
      | some op =>
        rw [hop] at hev
        cases hsort : resolveSort p.sorts r.sortId.toNat with
        | none =>
          have hsortDag : resolveSort (probToDag p).sorts r.sortId.toNat = none := hsort
          rw [hsortDag] at hev; cases hev
        | some resSort =>
          have hsortDag : resolveSort (probToDag p).sorts r.sortId.toNat = some resSort := hsort
          rw [hsortDag] at hev
          dsimp only at hev
          have hdeclSort : d.nodeSortExt i = resSort := by
            unfold DagView.nodeSortExt DagView.sortOfExt DagView.resolvedSortsExt
            rw [hnd]
            dsimp only [d, DagView.ofProb, SundanceProb.toProb, emptyCert,
              List.toList_toArray, List.append_nil, resolveSortsTotalMode]
            rw [hf.sorts, hwf.sorts, resolvedSortsExt_mkSorts_getElem? hwf.tab]
            rw [hwf.sorts] at hsort; simp [hsort]
          simp only [bind, Option.bind, hnd, hop, hdeclSort, hd_pool i hi, hd_lits i hi]
          cases har : r.ar with
          | pooled =>
            rcases hrWf' with hrWf | ⟨_, hfop⟩
            · rw [har] at hev; dsimp only at hev ⊢
              obtain ⟨op', hop', hPooled⟩ := hrWf.1 har
              rw [hop] at hop'; cases hop'
              have hpoolDag : (probToDag p).pool = p.pool := rfl
              rw [hpoolDag] at hev
              cases op with
              | ite =>
                split at hev
                · rename_i hPoolOk
                  dsimp only at hev
                  obtain ⟨c, σ, t, e, hvals, rfl⟩ := evalPooledOp_ite_some hev
                  obtain ⟨bArgs, dvs, hExtB, hEvB, hMapB⟩ :=
                    poolChildren_bridge p.pool q.pool xp hxp
                      (fun m => evalDagNode (probToDag p) M ρ m)
                      (fun m => d.evalNodeExt? (d.liftModelExt Mq) m env)
                      (fun m hm v hv => ih m hm (by omega) ρ env hrel v hv)
                      r.a0.toNat r.a1.toNat hPoolOk
                      (by rw [hvals]; simp)
                  rw [hvals] at hMapB
                  have hdvs : dvs = [⟨.bool, c⟩, ⟨σ, t⟩, ⟨σ, e⟩] := by
                    rcases dvs with _ | ⟨d0, _ | ⟨d1, _ | ⟨d2, _ | _⟩⟩⟩ <;> simp at hMapB
                    obtain ⟨rfl, rfl, rfl⟩ := hMapB; rfl
                  subst hdvs
                  have hne1 : (NodeOp.ite == NodeOp.dtUpdater) = false := by decide
                  have hne2 :
                      (NodeOp.ite == NodeOp.forallOp || NodeOp.ite == NodeOp.existsOp) = false := by
                    decide
                  simp only [hne1, hne2, Bool.false_eq_true, ↓reduceIte, hExtB]
                  have hEvB' : evalBoundedList?
                      (fun y _ => d.evalNodeExt? (d.liftModelExt Mq) y env) bArgs =
                      some [⟨.bool, c⟩, ⟨σ, t⟩, ⟨σ, e⟩] := hEvB
                  rw [hEvB']
                  exact evalDagPureOp?_ite d (d.liftModelExt Mq) resSort (bArgs.map Subtype.val)
                    c σ t e
                · cases hev
              | _ => simp [isTacticPooledOp] at hPooled
            · have hopF : op = .forallOp := Option.some.inj (hop.symm.trans hfop)
              subst hopF
              obtain ⟨vs, ha1, hleP, hbodyLt, hdec, _, hall⟩ :=
                evalDagNode_forall (dag := probToDag p) hndSome har hfop hev0
              obtain ⟨_, _, hch, _⟩ := hwf.forallOk i r hndSome har hfop
              rw [hall ρ] at hev0
              cases hev0
              have hleQ : r.a0.toNat + r.a1.toNat ≤ q.pool.size := by
                rw [hxp, Array.size_append]; omega
              obtain ⟨bs, hbs⟩ := extractBounded_exists q.pool i r.a1.toNat r.a0.toNat hleQ
                (fun t ht => by rw [hpoolEq _ (by omega)]; exact hch t ht)
              have hk1 : r.a1.toNat - 1 + 1 = r.a1.toNat := by omega
              obtain ⟨init, last, hsp, hextI, hlast⟩ :=
                extractBounded_split q.pool i (r.a1.toNat - 1) r.a0.toNat bs
                  (by rw [hk1]; exact hbs)
              have hres := resolveBinders_of_decode d hd_node hd_sym hdSort hpoolEq
                (Nat.le_of_lt hi) _ _ init vs hextI hdec (by omega)
              have hlastEq : last.val = (p.pool[r.a0.toNat + (r.a1.toNat - 1)]?.getD 0).toNat := by
                rw [hlast, hpoolEq _ (by omega)]
              have hTot : ∀ env' : Cpc.Wire.VarEnv Mq.R Mq.U Mq.D, ∃ P : Prop,
                  d.evalNodeExt? (d.liftModelExt Mq) last.1 env' = some ⟨.bool, P⟩ := by
                intro env'
                obtain ⟨P, hP⟩ := hBody i r hndSome har hfop
                  (fun v σ => (env' v σ).getD (M.defaultVal σ))
                exact ⟨P, ih last.1 last.2 (by omega) _ env' (VarRel.ofEnv M env') _
                  (by rw [hlastEq]; exact hP)⟩
              have hnu : (NodeOp.forallOp == NodeOp.dtUpdater) = false := rfl
              have hfa : (NodeOp.forallOp == NodeOp.forallOp) = true := rfl
              simp only [hnu, hfa, Bool.false_eq_true, Bool.true_or, ↓reduceIte, hbs, hsp, hres]
              simp only [eq_true hTot, ↓reduceIte]
              refine congrArg (fun P : Prop => (some ⟨.bool, P⟩ : Option (DynVal M.R M.U M.D)))
                (propext ?_)
              refine (evalForall_iff_vars vs _ _ ρ env hrel (fun ρ' env' hr' => ?_)).symm
              obtain ⟨P, hP⟩ := hBody i r hndSome har hfop ρ'
              have hc := ih last.1 last.2 (by omega) ρ' env' hr' _ (by rw [hlastEq]; exact hP)
              have hP' : evalDagNode (probToDag p) M ρ'
                  (((probToDag p).pool[r.a0.toNat + (r.a1.toNat - 1)]?.getD 0).toNat) =
                    some ⟨.bool, P⟩ := hP
              rw [hP', hc]
              exact Iff.rfl
          | inline0 =>
            rw [har] at hev; dsimp only at hev
            cases op with
            | boolTrue =>
              cases resSort with
              | bool =>
                dsimp only at hev; split at hev
                · injection hev with hev; rw [← hev]
                  unfold evalDagPureOp? evalTheoryOp? toTheoryModel; rfl
                · cases hev
              | _ => cases hev
            | boolFalse =>
              cases resSort with
              | bool =>
                dsimp only at hev; split at hev
                · injection hev with hev; rw [← hev]
                  unfold evalDagPureOp? evalTheoryOp? toTheoryModel; rfl
                · cases hev
              | _ => cases hev
            | _ => cases hev
          | symRef =>
            rw [har] at hev; dsimp only at hev
            split at hev
            · cases hev
            · rename_i hnotBad
              simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Classical.not_not] at hnotBad
              have hsymsDag : (probToDag p).syms = p.syms := rfl
              rw [hsymsDag] at hev
              cases hsrec : p.syms[r.a0.toNat]? with
              | none => rw [hsrec] at hev; cases hev
              | some sr =>
                rw [hsrec] at hev; dsimp only at hev
                split at hev
                · cases hev
                · rename_i hArRet
                  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or,
                    Classical.not_not] at hArRet
                  have hSymLt : r.a0.toNat < d.nSyms := by
                    rw [hd_nSyms]
                    obtain ⟨hlt, _⟩ := Array.getElem?_eq_some_iff.mp hsrec
                    exact hlt
                  by_cases hsrVar : sr.kind = .varSym
                  · have hisVar : (sr.kind == .varSym) = true := by rw [hsrVar]; rfl
                    simp only [hisVar, ↓reduceIte] at hev
                    simp only [hnotBad.1, hnotBad.2, bne_self_eq_false, Bool.or_self,
                      Bool.false_eq_true, ↓reduceIte, hSymLt, ↓reduceDIte, hd_sym, hsrec,
                      hArRet.1, hisVar]
                    rw [hdeclSort, ← hev]
                    exact congrArg (fun x => (some ⟨resSort, x⟩ : Option (DynVal M.R M.U M.D)))
                      (hrel r.a0.toNat resSort)
                  have hnotVar : (sr.kind == .varSym) = false := by
                    cases hk : sr.kind <;> first | exact absurd hk hsrVar | decide
                  simp only [hnotVar, Bool.false_eq_true, ↓reduceIte] at hev
                  obtain ⟨hSym, hAppEq⟩ := hEvalSym r.a0.toNat [] dv hev
                  simp only [hnotBad.1, hnotBad.2, bne_self_eq_false, Bool.or_self,
                    Bool.false_eq_true, ↓reduceIte, hSym, ↓reduceDIte, hd_sym, hsrec,
                    hArRet.1, hnotVar]
                  exact hAppEq
          | literal =>
            have hrWf := hrWf'.resolve_right (fun h => ArityCode.noConfusion (har.symm.trans h.1))
            rw [har] at hev; dsimp only at hev
            have hlitsDag : (probToDag p).lits = p.lits := rfl
            rw [hlitsDag] at hev
            split at hev
            · rename_i hLitLe
              have hLitLeQ : r.a0.toNat + r.a1.toNat ≤ q.lits.size := by
                rw [hxl, Array.size_append]; omega
              obtain ⟨limbs, hExt, hNat⟩ :=
                extractLitLimbs?_decodeLimbsNat q.lits r.a0.toNat r.a1.toNat hLitLeQ
              have hDecEq : decodeLimbsNat q.lits r.a0.toNat r.a1.toNat =
                  decodeLimbsNat p.lits r.a0.toNat r.a1.toNat := by
                rw [hxl]; exact decodeLimbsNat_append_left p.lits xl _ _ hLitLe
              dsimp only
              rw [hExt]
              obtain ⟨op', hop', hlitOk⟩ := hrWf.2.2.2.2 har
              rw [hop] at hop'; cases hop'
              cases op <;> try (simp [isTacticLitOp] at hlitOk; done)
              · cases resSort with
                | int =>
                  dsimp only at hev ⊢; injection hev with hev
                  rw [← hev, hNat, hDecEq]; rfl
                | _ => cases hev
              · cases resSort with
                | int =>
                  dsimp only at hev ⊢; split at hev
                  · injection hev with hev
                    rw [← hev, hNat, hDecEq]; rfl
                  · cases hev
                | _ => cases hev
              · cases resSort with
                | bv w =>
                  dsimp only at hev ⊢; injection hev with hev
                  rw [← hev, hNat, hDecEq]; rfl
                | _ => cases hev
            · cases hev
          | inline1 =>
            have hrWf := hrWf'.resolve_right (fun h => ArityCode.noConfusion (har.symm.trans h.1))
            rw [har] at hev; dsimp only at hev ⊢
            obtain ⟨op', hop', hOpUn⟩ := hrWf.2.2.1 har
            rw [hop] at hop'; cases hop'
            split at hev
            · rename_i hc0
              cases hev0 : evalDagNode (probToDag p) M ρ r.a0.toNat with
              | none => rw [hev0] at hev; cases hev
              | some v0 =>
                rw [hev0] at hev; dsimp only at hev
                have hih0 := ih r.a0.toNat hc0 (by omega) ρ env hrel v0 hev0
                simp only [hc0, ↓reduceDIte, hih0]
                exact evalUnaryOp_imp_evalDagPureOp? d M (d.liftModelExt Mq) rfl rfl rfl
                  op resSort r.a1 r.a0.toNat v0 dv hOpUn hev
            · cases hev
          | inline2 =>
            have hrWf := hrWf'.resolve_right (fun h => ArityCode.noConfusion (har.symm.trans h.1))
            rw [har] at hev; dsimp only at hev ⊢
            obtain ⟨op', hop', hOpBin⟩ := hrWf.2.2.2.1 har
            rw [hop] at hop'; cases hop'
            obtain ⟨hnotDt, hnotIdx⟩ := tacticBinaryOp_not_dt_or_idx hOpBin
            simp only [hnotDt, Bool.false_eq_true, ↓reduceIte]
            split at hev
            · rename_i hc0
              split at hev
              · rename_i hc1
                simp only [hnotIdx, Bool.false_eq_true, ↓reduceIte] at hev
                cases hev0 : evalDagNode (probToDag p) M ρ r.a0.toNat with
                | none => rw [hev0] at hev; cases hev
                | some v0 =>
                  cases hev1 : evalDagNode (probToDag p) M ρ r.a1.toNat with
                  | none => rw [hev0, hev1] at hev; cases hev
                  | some v1 =>
                    rw [hev0, hev1] at hev; dsimp only at hev
                    have hih0 := ih r.a0.toNat hc0 (by omega) ρ env hrel v0 hev0
                    have hih1 := ih r.a1.toNat hc1 (by omega) ρ env hrel v1 hev1
                    simp only [hc0, hc1, ↓reduceDIte, hih0, hih1]
                    exact evalBinaryOp_imp_evalDagPureOp? d M (d.liftModelExt Mq) rfl rfl rfl
                      op resSort r.a0.toNat r.a1.toNat v0 v1 dv hOpBin hev
              · cases hev
            · cases hev
          | symApp =>
            have hrWf := hrWf'.resolve_right (fun h => ArityCode.noConfusion (har.symm.trans h.1))
            rw [har] at hev; dsimp only at hev ⊢
            have hpoolDag : (probToDag p).pool = p.pool := rfl
            rw [hpoolDag] at hev
            obtain ⟨hopSymRec, ha1Ge2⟩ := hrWf.2.1 har
            have hopSym : op = .symApp := by rw [hop] at hopSymRec; cases hopSymRec; rfl
            split at hev
            · rename_i hPoolOk
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hPoolOk
              have hPoolLeQ : r.a0.toNat + r.a1.toNat ≤ q.pool.size := by
                rw [hxp, Array.size_append]; omega
              have hOffQ : r.a0.toNat < q.pool.size := by omega
              have hOffP : r.a0.toNat < p.pool.size := by omega
              have hallSome : ∀ x ∈ ((p.pool.extract (r.a0.toNat + 1)
                  (r.a0.toNat + r.a1.toNat)).toList.map fun cid =>
                    if _ : cid.toNat < i then
                      evalDagNode (probToDag p) M ρ cid.toNat
                    else none), x.isSome = true := by
                unfold evalSymApply at hev
                by_cases hltSym : (p.pool.getD r.a0.toNat 0).toNat < (probToSig p).funs.length
                · simp only [hltSym, ↓reduceDIte] at hev
                  cases hba : buildArgsVal? ((probToSig p).funs.get ⟨_, hltSym⟩).args _ with
                  | none => rw [hba] at hev; cases hev
                  | some _ => exact buildArgsVal?_all_isSome hba
                · simp only [hltSym, ↓reduceDIte] at hev; cases hev
              have hArith : r.a0.toNat + 1 + (r.a1.toNat - 1) = r.a0.toNat + r.a1.toNat := by omega
              obtain ⟨bArgs, dvs, hExtB, hEvB, hMapB⟩ :=
                poolChildren_bridge p.pool q.pool xp hxp
                  (fun m => evalDagNode (probToDag p) M ρ m)
                  (fun m => d.evalNodeExt? (d.liftModelExt Mq) m env)
                  (fun m hm v hv => ih m hm (by omega) ρ env hrel v hv)
                  (r.a0.toNat + 1) (r.a1.toNat - 1) (by omega) (by rwa [hArith])
              rw [← hArith, hMapB] at hev
              obtain ⟨hSym, hAppEq⟩ := hEvalSym (p.pool.getD r.a0.toNat 0).toNat dvs dv hev
              have hnotBad :
                  (op != .symApp || decide (r.a1.toNat < 2) ||
                    decide (r.a0.toNat + r.a1.toNat > q.pool.size)) = false := by
                have h1 : (op != .symApp) = false := by rw [hopSym]; rfl
                have h2 : decide (r.a1.toNat < 2) = false := decide_eq_false (by omega)
                have h3 : decide (r.a0.toNat + r.a1.toNat > q.pool.size) = false :=
                  decide_eq_false (by omega)
                rw [h1, h2, h3]; rfl
              have hqSym : q.pool[r.a0.toNat].toNat = (p.pool.getD r.a0.toNat 0).toNat := by
                simp [hxp, Array.getD, hOffP, Array.getElem_append_left hOffP]
              have hSymQ : q.pool[r.a0.toNat].toNat < d.nSyms := hqSym ▸ hSym
              have hEvB' : evalBoundedList?
                  (fun y _ => d.evalNodeExt? (d.liftModelExt Mq) y env) bArgs = some dvs := hEvB
              simp only [hnotBad, Bool.false_eq_true, ↓reduceIte, hOffQ, ↓reduceDIte, hSymQ,
                hExtB, hEvB']
              have hFinEq : ∀ (k1 k2 : Nat)
                  (h1 : k1 < d.sigExt.funs.length) (h2 : k2 < d.sigExt.funs.length), k1 = k2 →
                  (do let argsVal ← castDynArgs? (d.sigExt.funs.get ⟨k1, h1⟩).args dvs
                      some (⟨(d.sigExt.funs.get ⟨k1, h1⟩).ret,
                        (d.liftModelExt Mq).symApply ⟨k1, h1⟩ argsVal⟩ :
                        DynVal M.R M.U M.D)) =
                  (do let argsVal ← castDynArgs? (d.sigExt.funs.get ⟨k2, h2⟩).args dvs
                      some (⟨(d.sigExt.funs.get ⟨k2, h2⟩).ret,
                        (d.liftModelExt Mq).symApply ⟨k2, h2⟩ argsVal⟩ :
                        DynVal M.R M.U M.D)) := by
                intro k1 k2 h1 h2 hk; subst hk; rfl
              have hIdxEq : ∀ (pp : Array UInt32) (hOffPP : r.a0.toNat < pp.size),
                  pp = q.pool → pp[r.a0.toNat].toNat = (p.pool.getD r.a0.toNat 0).toNat := by
                intro pp hOffPP hpp; subst hpp; exact hqSym
              exact (hFinEq _ _ _ _ (hIdxEq (d.poolForNode i) _ (hd_pool i hi))).trans hAppEq
            · cases hev

/-- The checker's datatype declarations of `q` are the raw declarations of `p`. -/
private theorem wireProbToDtDecls_eq {nU : Nat} {bvs ds : List Nat} {p q : SundanceProb}
    (hwf : TacticProbWf nU bvs ds p) (hf : ProbExtendsFacts p q)
    (hdts : decodeDtTable? q.dtRaw = some q.dts) :
    Cpc.Wire.probToDtDecls q.toProb = probToDtDeclsRaw p := by
  unfold Cpc.Wire.probToDtDecls probToDtDeclsRaw
  simp only [SundanceProb.toProb, hf.sorts, hwf.sorts, tableMode_mkSorts hwf.tab, hdts, hf.dts,
    resolvedSortsExt_mkSorts_getElem? hwf.tab]
  rfl

private theorem dtModelAxioms_transport {s1 s2 : Sig} (h : s1 = s2) {dts : List DtDecl}
    {M : Model s1} (hM : DtModelAxioms s1 dts M) : DtModelAxioms s2 dts (transportModel h M) := by
  cases h; exact hM

/-- Semantic transfer against the raw datatype declarations: a model of `p`'s asserts satisfying
the datatype axioms of `probToDtDeclsRaw p` contradicts `q.toProb.UnsatDt`. -/
theorem probExtends_unsatDt_raw {g : Goal} {p q : SundanceProb}
    (he : encode g = some p) (hext : probExtends p q = true)
    (hlems : q.lemmas = #[]) (hdts : decodeDtTable? q.dtRaw = some q.dts)
    (hunsat : q.toProb.UnsatDt) (M : Model (probToSig p))
    (hMdt : DtModelAxioms (probToSig p) (probToDtDeclsRaw p) M)
    (hMas : ∀ tid ∈ p.asserts.toList, evalBoolNode (probToDag p) M (defaultVarEnv M) tid) :
    False := by
  have hf := probExtends_facts hext
  have hwf := encode_tacticWf he
  have hargLt := encode_syms_argSorts_lt he
  have hSig := sigExt_eq_probToSig hwf hf hargLt
  have hBody : ∀ (j : Nat) (r : NodeRec), p.nodes[j]? = some r → r.ar = .pooled →
      NodeOp.ofUInt16? r.op = some .forallOp → ∀ ρ : Spec.VarEnv M, ∃ P,
        evalDagNode (probToDag p) M ρ ((p.pool[r.a0.toNat + (r.a1.toNat - 1)]?.getD 0).toNat) =
          some ⟨.bool, P⟩ := by
    intro j r hr har hfop ρ
    obtain ⟨_, _, _, a, ha, haj⟩ := hwf.forallOk j r hr har hfop
    have hb := hMas a ha
    unfold evalBoolNode at hb
    rw [haj] at hb
    cases hev : evalDagNode (probToDag p) M (defaultVarEnv M) j with
    | none => rw [hev] at hb; cases hb
    | some dv =>
      obtain ⟨vs, -, -, -, -, -, hall⟩ := evalDagNode_forall (dag := probToDag p) hr har hfop hev
      rw [hall] at hb
      have hX := hb (defaultArgs M _)
      dsimp only at hX
      cases hb1 : evalDagNode (probToDag p) M ((defaultVarEnv M).updateList vs (defaultArgs M _))
          (((probToDag p).pool[r.a0.toNat + (r.a1.toNat - 1)]?.getD 0).toNat) with
      | none => rw [hb1] at hX; exact hX.elim
      | some dv1 =>
        rcases dv1 with ⟨σ, v⟩
        cases σ with
        | bool =>
          obtain ⟨v', hv'⟩ := evalDagNode_shape hwf M _ _ ρ .bool v hb1
          exact ⟨v', hv'⟩
        | _ => rw [hb1] at hX; exact hX.elim
  let Mq : Model q.toProb.sigExt := transportModel hSig.symm M
  refine hunsat Mq ?_ ⟨?_, ?_⟩
  · rw [wireProbToDtDecls_eq hwf hf hdts]
    exact dtModelAxioms_transport hSig.symm hMdt
  · intro tid htid
    have htidP : tid ∈ p.asserts.toList := by
      simpa [SundanceProb.toProb, hf.asserts] using htid
    have hltP : tid.toNat < p.nodes.size := hf.assertsOk tid htidP
    obtain ⟨xn, hxn⟩ := hf.nodes
    have hltQ : tid.toNat < q.toProb.nodes.size := by
      simp [SundanceProb.toProb, hxn]; omega
    refine ⟨hltQ, ?_⟩
    have hbool := hMas tid htidP
    unfold evalBoolNode at hbool
    cases hev : evalDagNode (probToDag p) M (defaultVarEnv M) tid.toNat with
    | none => rw [hev] at hbool; cases hbool
    | some dv =>
      rw [hev] at hbool
      rcases dv with ⟨σ, v⟩
      cases σ with
      | bool =>
        have hevQ : (DagView.ofProb q.toProb).evalNodeExt?
            ((DagView.ofProb q.toProb).liftModelExt Mq) tid.toNat VarEnv.empty = some ⟨.bool, v⟩ :=
          evalDagNode_imp_evalNodeExt?_aux hwf hf hSig M hBody tid.toNat hltP
            (defaultVarEnv M) Cpc.Wire.VarEnv.empty (VarRel.empty M) ⟨.bool, v⟩ hev
        unfold Prob.holdsTermExt DagView.holdsTermExt DagView.holdsNodeExt
        rw [hevQ]
        exact hbool
      | int | real | bv _ | array _ _ | usort _ | seq _ | char | regLan | dt _ =>
        cases hbool
  · intro tid htid
    simp [SundanceProb.toProb, hlems] at htid

private theorem wireProbToDtDecls_nil {q : SundanceProb}
    (hdts : decodeDtTable? q.dtRaw = some #[]) :
    Cpc.Wire.probToDtDecls q.toProb = [] := by
  unfold Cpc.Wire.probToDtDecls
  simp only [SundanceProb.toProb, hdts]
  cases resolveSortTableMode? .fullDtQuant q.sorts.toList #[] <;> simp

/-- Semantic transfer from the unified `CheckCoreExt` postcondition (`q.toProb.UnsatDt`)
to `SundanceUnsat p` for any encoded goal `p` without datatypes extended by a lemma-free `q`. -/
theorem probExtends_unsatDt {g : Goal} {p q : SundanceProb}
    (he : encode g = some p) (hext : probExtends p q = true)
    (hlems : q.lemmas = #[]) (hpd : p.dts = #[]) (hdts : decodeDtTable? q.dtRaw = some #[])
    (hunsat : q.toProb.UnsatDt) : SundanceUnsat p := by
  intro M hM
  have hqd : q.dts = #[] := by rw [(probExtends_facts hext).dts, hpd]
  refine probExtends_unsatDt_raw he hext hlems (by rw [hqd]; exact hdts) hunsat M ?_ hM.2
  have hnil : probToDtDeclsRaw p = [] := by simp [probToDtDeclsRaw, hpd]
  rw [hnil]
  exact dtModelAxioms_nil _ _

/-! ## 2. Unified `CheckCoreExt` Refutation Soundness (`<= std3`) -/

/-- **Unified `CheckCoreExt` refutation soundness for `by sundance` (`<= std3`)**:
a verified run of the `checkCoreExtSundanceProc` checker returning `rc = 1#64` refutes
`g.Holds c` whenever `checkProbExt g ins[0] = true`. -/
theorem checkCoreExt_refute (g : Goal) (ins : NativeInputs) (obs : NativeObs)
    (hpost : checkCoreExtSundancePost ins obs) (hrc : obs.rc = 1#64) (h0 : 0 < ins.size)
    (hchk : checkProbExt g ins[0] = true) (c : Ctx) (hc : g.Holds c)
    (hdt : g.DtOk c) : False := by
  obtain ⟨_, _, pCpc, rom, _, hsp, _, _, hunsat⟩ := hpost.2 hrc
  cases he : encode g with
  | none => simp [checkProbExt, he] at hchk
  | some p =>
    cases hdec : decodeProbBytes? ins[0] with
    | none => simp [checkProbExt, he, hdec] at hchk
    | some q =>
      simp only [checkProbExt, he, hdec, Bool.and_eq_true, List.isEmpty_iff] at hchk
      obtain ⟨hext, hlemsL⟩ := hchk
      have hlems : q.lemmas = #[] := Array.toList_inj.mp (by simpa using hlemsL)
      obtain ⟨hpEq, _⟩ := splitIn0_eq_decodeProbBytes? hsp hdec
      subst hpEq
      obtain ⟨M, hMdt, hMas⟩ := encode_model he c hc hdt.encDtOk
      exact probExtends_unsatDt_raw he hext hlems (decodeProbBytes?_dtRaw hdec) hunsat M hMdt hMas

/-- `checkCoreExt_refute` with the kernel-fast `checkProbExtNat` check for a `SizedBytes` input
`ins[0] = ⟨len, n⟩` (`<= std3`). -/
theorem checkCoreExt_refute_sized (g : Goal) (ins : NativeInputs) (obs : NativeObs)
    (hpost : checkCoreExtSundancePost ins obs) (hrc : obs.rc = 1#64) (h0 : 0 < ins.size)
    (len n : Nat) (hins : ins[0] = SizedBytes.toList ⟨len, n⟩)
    (hchk : checkProbExtNat g len n = true) (c : Ctx) (hc : g.Holds c)
    (hdt : g.DtOk c) : False :=
  checkCoreExt_refute g ins obs hpost hrc h0
    (by rw [hins, ← checkProbExtNat_eq]; exact hchk) c hc hdt

/-- `checkCoreExt_refute` with the `O(|p| log |p|)` prefix-only `checkProbPrefixExtNat` check for
a `SizedBytes` input `ins[0] = ⟨len, n⟩` (`<= std3`). -/
theorem checkCoreExt_refute_prefix_sized (g : Goal) (ins : NativeInputs) (obs : NativeObs)
    (hpost : checkCoreExtSundancePost ins obs) (hrc : obs.rc = 1#64) (h0 : 0 < ins.size)
    (len n : Nat) (hins : ins[0] = SizedBytes.toList ⟨len, n⟩)
    (hchk : checkProbPrefixExtNat g len n = true) (c : Ctx) (hc : g.Holds c)
    (hdt : g.DtOk c) : False := by
  obtain ⟨_, _, pCpc, rom, _, hsp, _, _, hunsat⟩ := hpost.2 hrc
  cases he : encode g with
  | none => simp [checkProbPrefixExtNat, he] at hchk
  | some p =>
    simp only [checkProbPrefixExtNat, he] at hchk
    rw [hins] at hsp
    obtain ⟨q, hdec, hqEq, _⟩ := decodeProbBytes?_of_splitIn0_prefix hsp hchk
    obtain ⟨hext, hlems⟩ := checkProbPrefixNat_of_decodeProbBytes? hdec hchk
    rw [← hqEq] at hunsat
    obtain ⟨M, hMdt, hMas⟩ := encode_model he c hc hdt.encDtOk
    exact probExtends_unsatDt_raw he hext hlems (decodeProbBytes?_dtRaw hdec) hunsat M hMdt hMas

#assert_std3 splitIn0_eq_decodeProbBytes?
#assert_std3 encode_tacticWf
#assert_std3 probExtends_unsatDt_raw
#assert_std3 probExtends_unsatDt
#assert_std3 checkCoreExt_refute
#assert_std3 checkCoreExt_refute_sized
#assert_std3 checkCoreExt_refute_prefix_sized

end -- public section

end LeanQbe.T.Examples.Sundance.Tactic
