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

private theorem checkProbExtNat_eq (g : Goal) (len n : Nat) :
    checkProbExtNat g len n = checkProbExt g (SizedBytes.toList ⟨len, n⟩) := by
  simp only [checkProbExtNat, checkProbExt, decodeProbNat?_eq]

/-- Exact wire agreement between `Cpc.Wire.splitIn0` and `Sundance.Ref.decodeProbBytes?`:
when both succeed on `bs`, `rom = []` and `p = q.toProb`. -/
public theorem splitIn0_eq_decodeProbBytes? {bs : List UInt8} {p : Prob} {rom : List UInt8}
    {q : SundanceProb}
    (hsp : splitIn0 bs = some (p, rom)) (hdec : decodeProbBytes? bs = some q) :
    p = q.toProb ∧ rom = [] := by
  obtain ⟨_, _, hoT, hcat, _, hHdrDec, hSortsDec, hSymsDec, hNodesDec, hPoolDec, hLitsDec,
    hAssertsDec, hLemmasDec, hDtDec⟩ := splitIn0_decode_sections hsp
  subst hcat
  unfold decodeProbBytes? at hdec
  simp only [bind, Option.bind, hHdrDec, ProbHeader.ofWords?_toWords] at hdec
  obtain ⟨_, hdec⟩ := cond_false_none_eq_some hdec
  obtain ⟨_, hdec⟩ := cond_false_none_eq_some hdec
  obtain ⟨hLenEq, hdec⟩ := cond_false_none_eq_some hdec
  simp only [bne_eq_false_iff_eq, List.length_append, ← hoT] at hLenEq
  have hrom : rom = [] := List.eq_nil_of_length_eq_zero (by omega)
  simp only [hSortsDec, hSymsDec, hNodesDec, hPoolDec, hLitsDec, hAssertsDec,
    hLemmasDec, hDtDec] at hdec
  rcases hdts : decodeDtTable? p.dt with _ | dts
  · simp [hdts] at hdec
  simp only [hdts] at hdec; cases hdec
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
    refine ⟨lits[off] :: rest, by simp [extractLitLimbs?, hlt, hrest], ?_⟩
    simp only [limbsToNat, decodeLimbsNat, Array.getD, hlt, ↓reduceDIte, hnat, Nat.mul_comm]; rfl

private theorem decodeLimbsNat_append_left (lits xl : Array UInt64) :
    ∀ (off k : Nat), off + k ≤ lits.size →
      decodeLimbsNat (lits ++ xl) off k = decodeLimbsNat lits off k
  | _, 0, _ => rfl
  | off, k + 1, hle => by
    have hltP : off < lits.size := by omega
    have hltA : off < (lits ++ xl).size := by rw [Array.size_append]; omega
    unfold decodeLimbsNat
    rw [Array.getD, Array.getD]
    simp only [hltA, hltP, ↓reduceDIte, decodeLimbsNat_append_left lits xl (off + 1) k (by omega)]
    exact congrArg (fun u : UInt64 => u.toNat + 2 ^ 64 * decodeLimbsNat lits (off + 1) k)
      (Array.getElem_append_left hltP)

private theorem castDynArgs?_of_buildArgsVal? {sig : Sig} {M : Model sig} :
    ∀ {dom : List SmtSort} {dvs : List (DynVal M.R M.U M.D)} {args : M.Args dom},
      buildArgsVal? dom (dvs.map Option.some) = some args →
      castDynArgs? dom dvs = some args
  | [], [], _, h => by cases h; rfl
  | σ :: σs, ⟨σ', v⟩ :: dvs, _, h => by
    simp only [List.map_cons, buildArgsVal?, castVal?, bind, Option.bind] at h
    by_cases heq : σ' = σ
    · subst heq; simp only [↓reduceDIte] at h
      rcases hrest : buildArgsVal? σs (dvs.map Option.some) with _ | rest
      · simp [hrest] at h
      simp only [hrest] at h; cases h
      simp only [castDynArgs?, castDynVal?, ↓reduceDIte, bind, Option.bind,
        castDynArgs?_of_buildArgsVal? hrest]
    · simp only [heq, ↓reduceDIte] at h; cases h
  | [], _ :: _, _, h | _ :: _, [], _, h => by cases h

private theorem buildArgsVal?_all_isSome {sig : Sig} {M : Model sig} :
    ∀ {dom : List SmtSort} {xs : List (Option (DynVal M.R M.U M.D))} {av : M.Args dom},
      buildArgsVal? dom xs = some av → ∀ x ∈ xs, x.isSome = true
  | [], xs, _, hba, _, hx => by cases xs <;> cases hba; cases hx
  | _ :: _, [], _, hba, _, _ => by cases hba
  | σ :: σs, y :: ys, _, hba, x, hx => by
    simp only [buildArgsVal?, bind, Option.bind] at hba
    rcases hy : castVal? σ y with _ | vy
    · simp [hy] at hba
    simp only [hy] at hba
    rcases hys : buildArgsVal? σs ys with _ | avs
    · simp [hys] at hba
    rcases List.mem_cons.mp hx with rfl | hx
    · cases x
      · cases hy
      · rfl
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
  cases M1; cases M2
  dsimp only at hR hU hD; subst hR; subst hU; subst hD
  rcases v0 with ⟨σ0, x0⟩
  cases op <;> try (cases hop; done)
  case not | intNegOp =>
    cases σ0 <;> (try (cases hev; done))
    unfold evalUnaryOp at hev; injection hev with hev; rw [← hev]
    unfold evalDagPureOp? Cpc.Wire.evalPureOpWith? evalTheoryOp? toTheoryModel
    dsimp only [evalUnaryOp?, castDynList?, castDynVal?, bind, Option.bind]
    simp only [↓reduceDIte]
  case bvnot | bvneg =>
    cases σ0 <;> (try (cases hev; done))
    unfold evalUnaryOp at hev; injection hev with hev; rw [← hev]
    unfold evalDagPureOp? Cpc.Wire.evalPureOpWith? evalTheoryOp? toTheoryModel; rfl

private theorem evalBvDite_eq_some {R : Type} {U D : Nat → Type} {τ : SmtSort}
    (f : ∀ {w : Nat}, BitVec w → BitVec w → Value R U D τ)
    {w₀ w₁ : Nat} {x₀ : BitVec w₀} {x₁ : BitVec w₁} {dv : DynVal R U D}
    (hev : (if h : w₀ = w₁ then some (⟨τ, f (h ▸ x₀) x₁⟩ : DynVal R U D) else none) = some dv) :
    ∃ h : w₀ = w₁, dv = ⟨τ, f (h ▸ x₀) x₁⟩ := by
  by_cases h : w₀ = w₁
  · subst h; simp only [↓reduceDIte, Option.some.injEq] at hev; exact ⟨rfl, hev.symm⟩
  · simp [h] at hev

private theorem evalBvDite_same_eq_some {R : Type} {U D : Nat → Type}
    (f : ∀ {w : Nat}, BitVec w → BitVec w → BitVec w)
    {w₀ w₁ : Nat} {x₀ : BitVec w₀} {x₁ : BitVec w₁} {dv : DynVal R U D}
    (hev : (if h : w₀ = w₁ then some (⟨.bv w₁, f (h ▸ x₀) x₁⟩ : DynVal R U D) else none) =
      some dv) :
    ∃ h : w₀ = w₁, dv = ⟨.bv w₁, f (h ▸ x₀) x₁⟩ := by
  by_cases h : w₀ = w₁
  · subst h; simp only [↓reduceDIte, Option.some.injEq] at hev; exact ⟨rfl, hev.symm⟩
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
  cases M1; cases M2
  dsimp only at hR hU hD; subst hR; subst hU; subst hD
  rcases v0 with ⟨σ0, x0⟩; rcases v1 with ⟨σ1, x1⟩
  cases op <;> try (cases hop; done)
  case and | or | intAdd | intMul =>
    cases σ0 <;> cases σ1 <;> (try (cases hev; done))
    unfold evalBinaryOp at hev; injection hev with hev; rw [← hev]
    unfold evalDagPureOp? Cpc.Wire.evalPureOpWith? evalTheoryOp? toTheoryModel
    dsimp only [evalBinaryOp?, castDynList?, castDynVal?, bind, Option.bind]
    simp only [↓reduceDIte, foldLeft1]
  case implies | intSub | intLe | intLt =>
    cases σ0 <;> cases σ1 <;> (try (cases hev; done))
    unfold evalBinaryOp at hev; injection hev with hev; rw [← hev]
    unfold evalDagPureOp? Cpc.Wire.evalPureOpWith? evalTheoryOp? toTheoryModel
    dsimp only [evalBinaryOp?, castDynList?, castDynVal?, bind, Option.bind]
    simp only [↓reduceDIte]
  case eq =>
    by_cases hσEq : σ0 = σ1
    · subst hσEq; rw [evalBinaryOp_eq] at hev; injection hev with hev; rw [← hev]
      unfold evalDagPureOp? Cpc.Wire.evalPureOpWith? evalTheoryOp? toTheoryModel
      dsimp only [castDynList?, castDynVal?, bind, Option.bind]
      simp only [↓reduceDIte]
    · dsimp only [evalBinaryOp] at hev; rw [dite_eq_right hσEq] at hev; cases hev
  case bvand | bvor | bvxor | bvadd | bvmul =>
    cases σ0 <;> cases σ1 <;> (try (cases hev; done))
    unfold evalBinaryOp at hev; dsimp only at hev
    obtain ⟨hEq, hdv⟩ := evalBvDite_same_eq_some _ hev; clear hev; subst hEq; subst hdv
    unfold evalDagPureOp? Cpc.Wire.evalPureOpWith? evalTheoryOp? toTheoryModel
    dsimp only [castDynList?, castDynVal?, bind, Option.bind]
    simp only [↓reduceDIte, foldLeft1]
  case bvsub | bvudiv | bvurem | bvsdiv | bvsrem | bvsmod | bvshl | bvlshr | bvashr =>
    cases σ0 <;> cases σ1 <;> (try (cases hev; done))
    unfold evalBinaryOp at hev; dsimp only at hev
    obtain ⟨hEq, hdv⟩ := evalBvDite_same_eq_some _ hev; clear hev; subst hEq; subst hdv
    unfold evalDagPureOp? Cpc.Wire.evalPureOpWith? evalTheoryOp? toTheoryModel
    dsimp only [castDynVal?, bind, Option.bind]; simp only [↓reduceDIte]
  case bvconcat =>
    cases σ0 <;> cases σ1 <;> (try (cases hev; done))
    unfold evalBinaryOp at hev; injection hev with hev; rw [← hev]
    unfold evalDagPureOp? Cpc.Wire.evalPureOpWith? evalTheoryOp? toTheoryModel; rfl
  case bvult | bvule | bvslt | bvsle =>
    cases σ0 <;> cases σ1 <;> (try (cases hev; done))
    unfold evalBinaryOp at hev; dsimp only at hev
    obtain ⟨hEq, hdv⟩ := evalBvDite_eq_some (τ := .bool) _ hev; clear hev; subst hEq; subst hdv
    unfold evalDagPureOp? Cpc.Wire.evalPureOpWith? evalTheoryOp? toTheoryModel
    dsimp only [castDynVal?, bind, Option.bind]; simp only [↓reduceDIte]

private theorem evalPooledOp_ite_some {sig : Sig} {dag : DagTable} {M : Model sig}
    {rs : SmtSort} {ids : List Nat} {vals : List (Option (DynVal M.R M.U M.D))}
    {dv : DynVal M.R M.U M.D} (h : evalPooledOp dag M .ite rs ids vals = some dv) :
    ∃ (c : Prop) (σ : SmtSort) (t e : Value M.R M.U M.D σ),
      vals = [some ⟨.bool, c⟩, some ⟨σ, t⟩, some ⟨σ, e⟩] ∧ dv = ⟨σ, Ops.Core.smtIte c t e⟩ := by
  unfold evalPooledOp at h
  rcases vals with _ | ⟨_ | ⟨σc, c⟩, tail1⟩
  · cases h
  · cases h
  cases σc <;> try (cases h; done)
  rcases tail1 with _ | ⟨_ | ⟨σ₁, t⟩, _ | ⟨_ | ⟨σ₂, e⟩, _ | ⟨_, _⟩⟩⟩ <;> try (cases h; done)
  dsimp only at h
  by_cases hσ : σ₁ = σ₂
  · subst hσ; rw [dite_eq_left rfl] at h
    exact ⟨c, σ₁, t, e, rfl, (Option.some.inj h).symm⟩
  · rw [dite_eq_right hσ] at h; cases h

private theorem evalDagPureOp?_ite {sig : Sig} (d : DagView) (M : Model sig) (declSort : SmtSort)
    (children : List Nat) (c : Prop) (σ : SmtSort) (t e : Value M.R M.U M.D σ) :
    evalDagPureOp? d M .ite declSort children [⟨.bool, c⟩, ⟨σ, t⟩, ⟨σ, e⟩] =
      some ⟨σ, Ops.Core.smtIte c t e⟩ := by
  unfold evalDagPureOp? Cpc.Wire.evalPureOpWith? evalTheoryOp? toTheoryModel
  dsimp only [castDynVal?, bind, Option.bind]; simp only [↓reduceDIte]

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
    exact ⟨[], [], rfl, rfl, by rw [Array.extract_eq_empty_iff.mpr (by omega)]; rfl⟩
  | succ cnt ihc =>
    intro hle hall
    have hOffLt : off < pp.size := by omega
    have hOffLtQ : off < qp.size := by rw [hxp, Array.size_append]; omega
    have hExtSplit : (pp.extract off (off + (cnt + 1))).toList =
        pp[off] :: (pp.extract (off + 1) (off + 1 + cnt)).toList := by
      rw [Array.toList_extract, Array.toList_extract]
      simp only [List.extract_eq_take_drop, show off + (cnt + 1) - off = cnt + 1 by omega,
        show off + 1 + cnt - (off + 1) = cnt by omega]
      rw [List.drop_eq_getElem_cons (by simpa using hOffLt), List.take_succ_cons]; rfl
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
      obtain ⟨bRest, dvsRest, hExtR, hEvR, hMapR⟩ :=
        ihc (off + 1) (by omega) (fun x hx => hall x (List.mem_cons_of_mem _ hx))
      have hqGet : qp[off] = pp[off] := by simp [hxp, Array.getElem_append_left hOffLt]
      refine ⟨⟨qp[off].toNat, hqGet ▸ hcidLt⟩ :: bRest, v0 :: dvsRest,
        by simp [extractBoundedPoolChildren?, hOffLtQ, hqGet, hcidLt, hExtR],
        by simp only [evalBoundedList?, hqGet, hfg pp[off].toNat hcidLt v0 hv0, hEvR,
             bind, Option.bind],
        congrArg (List.cons (some v0)) hMapR⟩

/-! ### Environments, `forall` nodes and environment-independence of evaluation -/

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
    · simp [hσ, show ¬ σ' = σ from fun h => hσ h.symm, h v' σ']
  · simp [hv, h v' σ']

private theorem evalForall_iff_vars {sig : Sig} {M : Model sig} :
    ∀ (vs : List (Nat × SmtSort)) (A : Spec.VarEnv M → Prop)
      (B : Cpc.Wire.VarEnv M.R M.U M.D → Prop) (ρ : Spec.VarEnv M)
      (env : Cpc.Wire.VarEnv M.R M.U M.D), VarRel M ρ env →
      (∀ ρ' env', VarRel M ρ' env' → (A ρ' ↔ B env')) →
      (evalForall M vs A ρ ↔ evalForallVars vs B env)
  | [], A, B, ρ, env, h, hAB =>
    ⟨fun hA => (hAB ρ env h).1 (hA .nil), fun hB args => by cases args; exact (hAB ρ env h).2 hB⟩
  | (v, σ) :: vs, A, B, ρ, env, h, hAB => by
    simp only [evalForallVars]
    have ih := fun x =>
      evalForall_iff_vars vs A B (ρ.update v σ x) (env.bind v σ x) (h.bind v σ x) hAB
    exact ⟨fun hA x => (ih x).1 fun args => hA (.cons x args),
      fun hB args => by cases args with | cons x xs => exact (ih x).2 (hB x) xs⟩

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
  cases op <;> (try (cases hop; done)) <;> cases σ <;> (try (cases h; done)) <;>
    exact sig_shape h _

private theorem dite_bv_shape {sig : Sig} {M : Model sig} {w₁ w₂ : Nat} {ρ : SmtSort}
    (f : BitVec w₂ → BitVec w₂ → M.Val ρ)
    (a a' : BitVec w₁) (b b' : BitVec w₂) {τ : SmtSort} {w : M.Val τ}
    (h : (if hw : w₁ = w₂ then some (⟨ρ, f (hw ▸ a) b⟩ : Σ s, M.Val s) else none) =
      some ⟨τ, w⟩) :
    ∃ w', (if hw : w₁ = w₂ then some (⟨ρ, f (hw ▸ a') b'⟩ : Σ s, M.Val s) else none) =
      some ⟨τ, w'⟩ := by
  by_cases hw : w₁ = w₂
  · subst hw; simp only [↓reduceDIte] at h ⊢; exact sig_shape h _
  · simp [hw] at h

private theorem evalBinaryOp_shape {sig : Sig} (M : Model sig) {op : NodeOp}
    (hop : isTacticBinaryOp op = true) {σ₁ σ₂ τ : SmtSort} (a a' : M.Val σ₁) (b b' : M.Val σ₂)
    (w : M.Val τ) (h : evalBinaryOp M op ⟨σ₁, a⟩ ⟨σ₂, b⟩ = some ⟨τ, w⟩) :
    ∃ w', evalBinaryOp M op ⟨σ₁, a'⟩ ⟨σ₂, b'⟩ = some ⟨τ, w'⟩ := by
  cases op <;> try (cases hop; done)
  case eq =>
    dsimp only [evalBinaryOp] at h ⊢
    by_cases hσ : σ₁ = σ₂
    · subst hσ; rw [dite_eq_left rfl] at h ⊢; exact sig_shape h _
    · rw [dite_eq_right hσ] at h; cases h
  case and | or | implies | intAdd | intSub | intMul | intLe | intLt | bvconcat =>
    cases σ₁ <;> (try (cases h; done))
    cases σ₂ <;> (try (cases h; done))
    exact sig_shape h _
  all_goals
    cases σ₁ <;> (try (cases h; done))
    cases σ₂ <;> (try (cases h; done))
    exact dite_bv_shape _ a a' b b' h

private theorem castVal?_shape {sig : Sig} {M : Model sig} {σ τ : SmtSort} {x : M.Val τ}
    {y : M.Val σ} (h : castVal? σ (some ⟨τ, x⟩) = some y) (x' : M.Val τ) :
    ∃ y', castVal? σ (some ⟨τ, x'⟩) = some y' := by
  by_cases hτ : τ = σ
  · subst hτ; exact ⟨x', by simp [castVal?]⟩
  · simp [castVal?, hτ] at h

private theorem buildArgsVal?_shape {sig : Sig} {M : Model sig} {α : Type}
    (f f' : α → Option (Σ σ, M.Val σ)) :
    ∀ (dom : List SmtSort) (ids : List α) (X : M.Args dom),
      (∀ c ∈ ids, ∀ σ x, f c = some ⟨σ, x⟩ → ∃ x', f' c = some ⟨σ, x'⟩) →
      buildArgsVal? dom (ids.map f) = some X → ∃ X', buildArgsVal? dom (ids.map f') = some X'
  | [], [], _, _, _ => ⟨.nil, rfl⟩
  | σ :: σs, c :: cs, _, hf, h => by
    simp only [List.map_cons, buildArgsVal?, bind, Option.bind] at h ⊢
    rcases hcast : castVal? σ (f c) with _ | y
    · simp [hcast] at h
    simp only [hcast] at h
    rcases hb : buildArgsVal? σs (cs.map f) with _ | Xs
    · simp [hb] at h
    cases hc : f c with
    | none => rw [hc] at hcast; cases hcast
    | some v =>
      rw [hc] at hcast; obtain ⟨τ, x⟩ := v
      obtain ⟨x', hx'⟩ := hf c List.mem_cons_self τ x hc
      obtain ⟨y', hy'⟩ := castVal?_shape hcast x'
      obtain ⟨Xs', hXs'⟩ := buildArgsVal?_shape f f' σs cs Xs
        (fun c hc => hf c (List.mem_cons_of_mem _ hc)) hb
      rw [hx', hy']; dsimp only [bind, Option.bind]; rw [hXs']; exact ⟨_, rfl⟩
  | [], _ :: _, _, _, h | _ :: _, [], _, _, h => by cases h

private theorem evalSymApply_shape {sig : Sig} (M : Model sig) (symId : Nat) {α : Type}
    (f f' : α → Option (Σ σ, M.Val σ)) (ids : List α)
    (hf : ∀ c ∈ ids, ∀ σ x, f c = some ⟨σ, x⟩ → ∃ x', f' c = some ⟨σ, x'⟩) {τ : SmtSort}
    {w : M.Val τ} (h : evalSymApply M symId (ids.map f) = some ⟨τ, w⟩) :
    ∃ w', evalSymApply M symId (ids.map f') = some ⟨τ, w'⟩ := by
  unfold evalSymApply at h ⊢
  by_cases hlt : symId < sig.funs.length
  · simp only [hlt, ↓reduceDIte] at h ⊢
    cases hX : buildArgsVal? (sig.funs.get ⟨symId, hlt⟩).args (ids.map f) with
    | none => rw [hX] at h; cases h
    | some X =>
      rw [hX] at h
      obtain ⟨X', hX'⟩ := buildArgsVal?_shape f f' _ ids X hf hX
      rw [hX']; exact sig_shape h _
  · simp [hlt] at h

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
        else none := fun ρ' => by
    conv => lhs; unfold evalDagNode
    rw [hr]; dsimp only; rw [hop]
    cases resolveSort dag.sorts r.sortId.toNat with
    | none => rfl
    | some _ => dsimp only; rw [har]; rfl
  rw [hgen ρ] at h
  cases hs : resolveSort dag.sorts r.sortId.toNat with
  | none => rw [hs] at h; cases h
  | some rs =>
    rw [hs] at h; dsimp only at h
    obtain ⟨hpb, h⟩ := ite_none_eq_some h
    obtain ⟨h2, h⟩ := ite_none_eq_some h
    by_cases hb : (dag.pool[r.a0.toNat + (r.a1.toNat - 1)]?.getD 0).toNat < j
    · simp only [hb, ↓reduceDIte] at h
      cases hvs : decodeBinderVars dag r.a0.toNat (r.a1.toNat - 1) with
      | none => rw [hvs] at h; cases h
      | some vs =>
        rw [hvs] at h; dsimp only at h
        obtain ⟨hrs, _⟩ := ite_some_none_eq_some h
        have hrs' : rs = .bool := by simpa using hrs
        subst hrs'
        refine ⟨vs, h2, hpb, hb, rfl, rfl, fun ρ' => ?_⟩
        rw [hgen ρ', hs]
        simp only [hpb, h2, hb, hvs, ↓reduceIte, ↓reduceDIte, beq_self_eq_true]
    · simp [hb] at h

private theorem map_children_shape {sig : Sig} {M : Model sig} {i : Nat}
    (f f' : Nat → Option (DynVal M.R M.U M.D))
    (hff : ∀ m < i, ∀ σ v, f m = some ⟨σ, v⟩ → ∃ v', f' m = some ⟨σ, v'⟩) :
    ∀ (l : List UInt32) (ws : List (DynVal M.R M.U M.D)),
      l.map (fun cid => if _ : cid.toNat < i then f cid.toNat else none) = ws.map some →
      ∃ ws' : List (DynVal M.R M.U M.D),
        l.map (fun cid => if _ : cid.toNat < i then f' cid.toNat else none) = ws'.map some ∧
          ws'.map (·.1) = ws.map (·.1)
  | [], [], _ => ⟨[], rfl, rfl⟩
  | [], _ :: _, h | _ :: _, [], h => by simp at h
  | c :: l, ⟨σ, v⟩ :: ws, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨ws', h', hs'⟩ := map_children_shape f f' hff l ws h2
    by_cases hc : c.toNat < i
    · simp only [hc, ↓reduceDIte] at h1
      obtain ⟨v', hv'⟩ := hff _ hc σ v h1
      exact ⟨⟨σ, v'⟩ :: ws', by simp only [List.map_cons, hc, ↓reduceDIte, hv', h'],
        by simp [hs']⟩
    · simp [hc] at h1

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
      · rw [evalDagNode.eq_def, hndDag, hnd] at hev ⊢; dsimp only at hev ⊢
        cases hop : NodeOp.ofUInt16? r.op with
        | none => rw [hop] at hev; cases hev
        | some op =>
          rw [hop] at hev
          cases hsort : resolveSort (probToDag p).sorts r.sortId.toNat with
          | none => rw [hsort] at hev; cases hev
          | some resSort =>
            rw [hsort] at hev; dsimp only at hev ⊢
            cases har : r.ar with
            | pooled =>
              obtain ⟨op', hop', hPooled⟩ := hrOk.1 har
              rw [hop] at hop'; cases hop'; rw [har] at hev; dsimp only at hev ⊢
              cases op <;> try (cases hPooled; done)
              obtain ⟨hPoolOk, hev⟩ := ite_none_eq_some hev
              simp only [hPoolOk, ↓reduceIte]
              obtain ⟨c, σ', t, e, hvals, hdv⟩ := evalPooledOp_ite_some hev
              obtain ⟨ws', hws', hsrt⟩ := map_children_shape
                (evalDagNode (probToDag p) M ρ) (evalDagNode (probToDag p) M ρ')
                (fun m hm σ v hv => ih m hm ρ ρ' σ v hv) _ [⟨.bool, c⟩, ⟨σ', t⟩, ⟨σ', e⟩]
                (by rw [hvals]; rfl)
              rcases ws' with _ | ⟨⟨s0, c'⟩, _ | ⟨⟨s1, t'⟩, _ | ⟨⟨s2, e'⟩, _ | _⟩⟩⟩ <;>
                simp at hsrt
              obtain ⟨rfl, rfl, rfl⟩ := hsrt
              injection hdv with h1 _; subst h1; rw [hws']
              exact ⟨Ops.Core.smtIte c' t' e', by dsimp only [evalPooledOp]; exact dite_eq_left rfl⟩
            | inline0 | literal => rw [har] at hev; exact ⟨v, hev⟩
            | symRef =>
              rw [har] at hev; dsimp only at hev ⊢
              obtain ⟨hc, hev⟩ := cond_false_none_eq_some hev
              simp only [hc, ↓reduceIte, Bool.false_eq_true]
              cases hs : (probToDag p).syms[r.a0.toNat]? with
              | none => rw [hs] at hev; cases hev
              | some sr =>
                rw [hs] at hev; dsimp only at hev ⊢
                obtain ⟨hc2, hev⟩ := cond_false_none_eq_some hev
                simp only [hc2, ↓reduceIte, Bool.false_eq_true]
                by_cases hv : (sr.kind == .varSym) = true
                · simp only [hv, ↓reduceIte] at hev ⊢; exact sig_shape hev _
                · simp only [hv] at hev ⊢; exact ⟨v, hev⟩
            | inline1 =>
              rw [har] at hev; dsimp only at hev ⊢
              obtain ⟨op', hop', hun⟩ := hrOk.2.2.1 har
              rw [hop] at hop'; cases hop'
              by_cases hc : r.a0.toNat < i
              · simp only [hc, ↓reduceDIte] at hev ⊢
                cases h0 : evalDagNode (probToDag p) M ρ r.a0.toNat with
                | none => rw [h0] at hev; cases hev
                | some v0 =>
                  obtain ⟨σ0, x0⟩ := v0; rw [h0] at hev
                  obtain ⟨x0', h0'⟩ := ih _ hc ρ ρ' σ0 x0 h0
                  rw [h0']; exact evalUnaryOp_shape M hun _ _ x0 x0' v hev
              · simp [hc] at hev
            | inline2 =>
              rw [har] at hev; dsimp only at hev ⊢
              obtain ⟨op', hop', hbin⟩ := hrOk.2.2.2.1 har
              rw [hop] at hop'; cases hop'
              have hidx := (tacticBinaryOp_not_dt_or_idx hbin).2
              by_cases hc0 : r.a0.toNat < i
              · by_cases hc1 : r.a1.toNat < i
                · simp only [hc0, hc1, ↓reduceDIte, hidx, Bool.false_eq_true, ↓reduceIte] at hev ⊢
                  cases h0 : evalDagNode (probToDag p) M ρ r.a0.toNat with
                  | none => rw [h0] at hev; cases hev
                  | some v0 =>
                    cases h1 : evalDagNode (probToDag p) M ρ r.a1.toNat with
                    | none => rw [h0, h1] at hev; cases hev
                    | some v1 =>
                      obtain ⟨σ0, x0⟩ := v0; obtain ⟨σ1, x1⟩ := v1; rw [h0, h1] at hev
                      obtain ⟨x0', h0'⟩ := ih _ hc0 ρ ρ' σ0 x0 h0
                      obtain ⟨x1', h1'⟩ := ih _ hc1 ρ ρ' σ1 x1 h1
                      rw [h0', h1']; exact evalBinaryOp_shape M hbin x0 x0' x1 x1' v hev
                · simp [hc0, hc1] at hev
              · simp [hc0] at hev
            | symApp =>
              rw [har] at hev; dsimp only at hev ⊢
              obtain ⟨hc, hev⟩ := ite_none_eq_some hev
              simp only [hc, ↓reduceIte]
              refine evalSymApply_shape M _ _ _ _ (fun c _ τ x hx => ?_) hev
              by_cases hci : c.toNat < i
              · simp only [hci, ↓reduceDIte] at hx ⊢; exact ih _ hci ρ ρ' τ x hx
              · simp [hci] at hx
      · obtain ⟨vs, -, -, -, -, -, hall⟩ := evalDagNode_forall hnd hpool hfop hev
        have h1 := hall ρ; rw [hev] at h1
        injection h1 with h1; injection h1 with h1 _; subst h1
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
  rw [extractBoundedPoolChildren?.eq_def]; simp only [hoff, hc, h, ↓reduceDIte]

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
    cases hrest
    exact ⟨[], _, rfl, rfl, by simp [Array.getElem?_eq_getElem hoff]⟩
  | k + 1, off, bs, h => by
    obtain ⟨hoff, hc, rest, hrest, rfl⟩ := extractBounded_succ_inv h
    obtain ⟨init, last, hsp, hext, hlast⟩ := extractBounded_split pool b k (off + 1) rest hrest
    obtain ⟨_, _, y, zs, _, rfl⟩ := extractBounded_succ_inv hrest
    exact ⟨_ :: init, last, by simp only [splitBoundedInitLast?, hsp],
      extractBounded_succ hoff hc hext,
      by rw [hlast, show off + 1 + k = off + (k + 1) by omega]⟩

private theorem nodeOp_symRef_of_ofUInt16? {u : UInt16}
    (h : NodeOp.ofUInt16? u = some .symRef) : u = NodeOp.symRef.toUInt16 :=
  (NodeOp.toUInt16_of_ofUInt16? h).symm

private theorem lawfulBEq_arityCode : LawfulBEq ArityCode where
  eq_of_beq {a b} h := by cases a <;> cases b <;> first | rfl | cases h
  rfl {a} := by cases a <;> rfl

private theorem lawfulBEq_symKind : LawfulBEq SymKind where
  eq_of_beq {a b} h := by cases a <;> cases b <;> first | rfl | cases h
  rfl {a} := by cases a <;> rfl

private theorem lawfulBEq_nodeOp : LawfulBEq NodeOp where
  eq_of_beq {a b} h :=
    (NodeOp.ofNat_ctorIdx a).symm.trans
      ((congrArg NodeOp.ofNat (_root_.of_decide_eq_true h)).trans (NodeOp.ofNat_ctorIdx b))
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
  | 0, _, bs, vs, hbs, hvs, _ => by cases hbs; cases hvs; rfl
  | k + 1, off, bs, vs, hbs, hvs, hle => by
    haveI := lawfulBEq_arityCode
    haveI := lawfulBEq_symKind
    haveI := lawfulBEq_nodeOp
    have hoffP : off < p.pool.size := by omega
    obtain ⟨hoffQ, hc, rest, hrest, rfl⟩ := extractBounded_succ_inv hbs
    have hqv : q.pool[off] = p.pool[off] := by
      have := hpool off hoffP
      rw [Array.getElem?_eq_getElem hoffQ, Array.getElem?_eq_getElem hoffP] at this
      exact Option.some.inj this
    unfold decodeBinderVars at hvs
    have hpoolDag : (probToDag p).pool = p.pool := rfl
    have hnodesDag : (probToDag p).nodes = p.nodes := rfl
    have hsymsDag : (probToDag p).syms = p.syms := rfl
    have hsortsDag : (probToDag p).sorts = p.sorts := rfl
    rw [hpoolDag, Array.getElem?_eq_getElem hoffP] at hvs
    simp only [Option.bind_eq_bind, Option.bind_some, hnodesDag, hsymsDag, hsortsDag] at hvs
    rw [hqv] at hc
    obtain ⟨vn, hvn, hvs⟩ := Option.bind_eq_some_iff.mp hvs
    obtain ⟨hchk, hvs⟩ := cond_false_none_eq_some hvs
    simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hchk
    obtain ⟨⟨har, hop⟩, ha1⟩ := hchk
    obtain ⟨sr, hsr, hvs⟩ := Option.bind_eq_some_iff.mp hvs
    obtain ⟨hchk2, hvs⟩ := cond_false_none_eq_some hvs
    simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hchk2
    obtain ⟨⟨hk, har0⟩, hret⟩ := hchk2
    obtain ⟨σ, hσ, hvs⟩ := Option.bind_eq_some_iff.mp hvs
    obtain ⟨rvs, hrv, hvs⟩ := Option.bind_eq_some_iff.mp hvs
    cases hvs
    have ihr := resolveBinders_of_decode d hd_node hd_sym hdSort hpool hb k
      (off + 1) rest rvs hrest hrv (by omega)
    have hnode : d.nodeRec? (p.pool[off].toNat) = some vn := (hd_node _ (by omega)).trans hvn
    have hopEq := nodeOp_symRef_of_ofUInt16? hop
    have hsortEq : d.sortOfExt vn.sortId.toNat = σ := by rw [← hret]; exact hdSort _ _ hσ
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
      let fIdx : Fin d.sigExt.funs.length := ⟨symId, by rw [d.sigExt_funs_length]; exact hSym⟩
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
      rintro fs0 _ rfl g0 _ rfl; rfl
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
      rintro s1 _ rfl _ _ _ _; rfl
    exact hGen (probToSig p) q.toProb.sigExt hSig.symm M hltP hltQ dvs
  unfold evalSymApply at hevS
  by_cases hltP : symId < (probToSig p).funs.length
  · simp only [hltP, ↓reduceDIte] at hevS
    have hSym : symId < d.nSyms := by
      rw [hd_nSyms]; simpa [probToSig, dagToSig, probToDag] using hltP
    have hltQ : symId < q.toProb.sigExt.funs.length := by rw [hqFunsLen, ← hd_nSyms]; exact hSym
    refine ⟨hSym, ?_⟩
    rw [hLiftApply hSym, hTransApply hltQ hltP]
    rcases hba : buildArgsVal? ((probToSig p).funs.get ⟨symId, hltP⟩).args
        (dvs.map Option.some) with _ | av
    · rw [hba] at hevS; cases hevS
    rw [hba] at hevS
    rw [castDynArgs?_of_buildArgsVal? hba]
    simpa [bind, Option.bind] using hevS
  · simp [hltP] at hevS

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
  have hd_node : ∀ j < p.nodes.size, d.nodeRec? j = p.nodes[j]? := fun j hj => by
    have hlt : j < (p.nodes ++ xn).size := by simp; omega
    simp only [d, DagView.ofProb, DagView.nodeRec?, SundanceProb.toProb, hxn, hlt, ↓reduceDIte,
      Array.getElem?_eq_getElem hj, Array.getElem_append_left hj]
  have hd_sym : ∀ j, d.symRec? j = p.syms[j]? := fun j => by
    simp only [d, DagView.ofProb, DagView.symRec?, SundanceProb.toProb, hf.syms, emptyCert]
    by_cases hj : j < p.syms.size <;> simp [hj]
  have hpoolEq : ∀ t < p.pool.size, q.pool[t]? = p.pool[t]? := fun t ht => by
    rw [hxp]; exact Array.getElem?_append_left ht
  have hdSort : ∀ sid σ, resolveSort p.sorts sid = some σ → d.sortOfExt sid = σ :=
    fun sid σ hs => by
      unfold DagView.sortOfExt DagView.resolvedSortsExt
      dsimp only [d, DagView.ofProb, SundanceProb.toProb, emptyCert,
        List.toList_toArray, List.append_nil, resolveSortsTotalMode]
      rw [hf.sorts, hwf.sorts, resolvedSortsExt_mkSorts_getElem? hwf.tab]
      rw [hwf.sorts] at hs; simp [hs]
  have hd_pool : ∀ j < p.nodes.size, d.poolForNode j = q.pool := fun j hj => by
    have hlt : j < (p.nodes ++ xn).size := by simp; omega
    simp only [d, DagView.ofProb, DagView.poolForNode, SundanceProb.toProb, hxn, hlt, ↓reduceIte]
  have hd_lits : ∀ j < p.nodes.size, d.litsForNode j = q.lits := fun j hj => by
    have hlt : j < (p.nodes ++ xn).size := by simp; omega
    simp only [d, DagView.ofProb, DagView.litsForNode, SundanceProb.toProb, hxn, hlt, ↓reduceIte]
  have hEvalSym := evalSymApply_imp_liftModelExt hf hSig M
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
      have hrWf' := hwf.nodesOk r (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hndSome))
      conv at hev => lhs; unfold evalDagNode
      have hndDag : (probToDag p).nodes[i]? = some r := hndSome
      rw [hndDag] at hev; dsimp only at hev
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
          rw [hsortDag] at hev; dsimp only at hev
          have hdeclSort : d.nodeSortExt i = resSort := by
            unfold DagView.nodeSortExt; rw [hnd]; exact hdSort _ _ hsort
          simp only [bind, Option.bind, hnd, hop, hdeclSort, hd_pool i hi, hd_lits i hi]
          cases har : r.ar with
          | pooled =>
            rcases hrWf' with hrWf | ⟨_, hfop⟩
            · rw [har] at hev; dsimp only at hev ⊢
              obtain ⟨op', hop', hPooled⟩ := hrWf.1 har
              rw [hop] at hop'; cases hop'
              have hpoolDag : (probToDag p).pool = p.pool := rfl
              rw [hpoolDag] at hev
              cases op <;> try (cases hPooled; done)
              obtain ⟨hPoolOk, hev⟩ := ite_none_eq_some hev
              obtain ⟨c, σ, t, e, hvals, rfl⟩ := evalPooledOp_ite_some hev
              obtain ⟨bArgs, dvs, hExtB, hEvB, hMapB⟩ :=
                poolChildren_bridge p.pool q.pool xp hxp
                  (evalDagNode (probToDag p) M ρ)
                  (fun m => d.evalNodeExt? (d.liftModelExt Mq) m env)
                  (fun m hm v hv => ih m hm (by omega) ρ env hrel v hv)
                  r.a0.toNat r.a1.toNat hPoolOk (by rw [hvals]; simp)
              rw [hvals] at hMapB
              have hdvs : dvs = [⟨.bool, c⟩, ⟨σ, t⟩, ⟨σ, e⟩] := by
                rcases dvs with _ | ⟨d0, _ | ⟨d1, _ | ⟨d2, _ | _⟩⟩⟩ <;> simp at hMapB
                obtain ⟨rfl, rfl, rfl⟩ := hMapB; rfl
              subst hdvs
              simp only [show (NodeOp.ite == NodeOp.dtUpdater) = false by decide,
                show (NodeOp.ite == NodeOp.forallOp || NodeOp.ite == NodeOp.existsOp) = false by
                  decide, Bool.false_eq_true, ↓reduceIte, hExtB]
              have hEvB' : evalBoundedList?
                  (fun y _ => d.evalNodeExt? (d.liftModelExt Mq) y env) bArgs =
                  some [⟨.bool, c⟩, ⟨σ, t⟩, ⟨σ, e⟩] := hEvB
              rw [hEvB']
              exact evalDagPureOp?_ite d (d.liftModelExt Mq) resSort (bArgs.map Subtype.val)
                c σ t e
            · cases Option.some.inj (hop.symm.trans hfop)
              obtain ⟨vs, ha1, hleP, hbodyLt, hdec, _, hall⟩ :=
                evalDagNode_forall (dag := probToDag p) hndSome har hfop hev0
              obtain ⟨_, _, hch, _⟩ := hwf.forallOk i r hndSome har hfop
              rw [hall ρ] at hev0; cases hev0
              have hleQ : r.a0.toNat + r.a1.toNat ≤ q.pool.size := by
                rw [hxp, Array.size_append]; omega
              obtain ⟨bs, hbs⟩ := extractBounded_exists q.pool i r.a1.toNat r.a0.toNat hleQ
                (fun t ht => by rw [hpoolEq _ (by omega)]; exact hch t ht)
              obtain ⟨init, last, hsp, hextI, hlast⟩ :=
                extractBounded_split q.pool i (r.a1.toNat - 1) r.a0.toNat bs
                  (by rw [show r.a1.toNat - 1 + 1 = r.a1.toNat by omega]; exact hbs)
              have hres := resolveBinders_of_decode d hd_node hd_sym hdSort hpoolEq
                (Nat.le_of_lt hi) _ _ init vs hextI hdec (by omega)
              have hlastEq : last.val = (p.pool[r.a0.toNat + (r.a1.toNat - 1)]?.getD 0).toNat := by
                rw [hlast, hpoolEq _ (by omega)]
              have hTot : ∀ env' : Cpc.Wire.VarEnv Mq.R Mq.U Mq.D, ∃ P : Prop,
                  d.evalNodeExt? (d.liftModelExt Mq) last.1 env' = some ⟨.bool, P⟩ := fun env' => by
                obtain ⟨P, hP⟩ := hBody i r hndSome har hfop
                  (fun v σ => (env' v σ).getD (M.defaultVal σ))
                exact ⟨P, ih last.1 last.2 (by omega) _ env' (VarRel.ofEnv M env') _
                  (by rw [hlastEq]; exact hP)⟩
              simp only [show (NodeOp.forallOp == NodeOp.dtUpdater) = false from rfl,
                show (NodeOp.forallOp == NodeOp.forallOp) = true from rfl,
                Bool.false_eq_true, Bool.true_or, ↓reduceIte, hbs, hsp, hres, eq_true hTot]
              refine congrArg (fun P : Prop => (some ⟨.bool, P⟩ : Option (DynVal M.R M.U M.D)))
                (propext ((evalForall_iff_vars vs _ _ ρ env hrel fun ρ' env' hr' => ?_).symm))
              obtain ⟨P, hP⟩ := hBody i r hndSome har hfop ρ'
              have hc := ih last.1 last.2 (by omega) ρ' env' hr' _ (by rw [hlastEq]; exact hP)
              have hP' : evalDagNode (probToDag p) M ρ'
                  (((probToDag p).pool[r.a0.toNat + (r.a1.toNat - 1)]?.getD 0).toNat) =
                    some ⟨.bool, P⟩ := hP
              rw [hP', hc]; exact Iff.rfl
          | inline0 =>
            rw [har] at hev; dsimp only at hev ⊢
            cases op with
            | boolTrue | boolFalse =>
              cases resSort <;> try (cases hev; done)
              obtain ⟨_, rfl⟩ := ite_some_none_eq_some hev
              unfold evalDagPureOp? Cpc.Wire.evalPureOpWith? evalTheoryOp? toTheoryModel; rfl
            | _ => cases hev
          | symRef =>
            rw [har] at hev; dsimp only at hev
            obtain ⟨hnotBad, hev⟩ := cond_false_none_eq_some hev
            simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hnotBad
            have hsymsDag : (probToDag p).syms = p.syms := rfl
            rw [hsymsDag] at hev
            cases hsrec : p.syms[r.a0.toNat]? with
            | none => rw [hsrec] at hev; cases hev
            | some sr =>
              rw [hsrec] at hev; dsimp only at hev
              obtain ⟨hArRet, hev⟩ := cond_false_none_eq_some hev
              simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hArRet
              have hSymLt : r.a0.toNat < d.nSyms := by
                rw [hd_nSyms]; exact lt_of_getElem? hsrec
              by_cases hsrVar : sr.kind = .varSym
              · have hisVar : (sr.kind == .varSym) = true := by rw [hsrVar]; rfl
                simp only [hisVar, ↓reduceIte] at hev
                simp only [hnotBad.1, hnotBad.2, bne_self_eq_false, Bool.or_self,
                  Bool.false_eq_true, ↓reduceIte, hSymLt, ↓reduceDIte, hd_sym, hsrec,
                  hArRet.1, hisVar]
                rw [hdeclSort, ← hev]
                exact congrArg (fun x => (some ⟨resSort, x⟩ : Option (DynVal M.R M.U M.D)))
                  (hrel r.a0.toNat resSort)
              · have hnotVar : (sr.kind == .varSym) = false := by
                  cases hk : sr.kind <;> first | exact absurd hk hsrVar | decide
                simp only [hnotVar, Bool.false_eq_true, ↓reduceIte] at hev
                obtain ⟨_, hAppEq⟩ := hEvalSym r.a0.toNat [] dv hev
                simp only [hnotBad.1, hnotBad.2, bne_self_eq_false, Bool.or_self,
                  Bool.false_eq_true, ↓reduceIte, hSymLt, ↓reduceDIte, hd_sym, hsrec,
                  hArRet.1, hnotVar]
                exact hAppEq
          | literal =>
            have hrWf := hrWf'.resolve_right (fun h => ArityCode.noConfusion (har.symm.trans h.1))
            rw [har] at hev; dsimp only at hev
            have hlitsDag : (probToDag p).lits = p.lits := rfl
            rw [hlitsDag] at hev
            obtain ⟨hLitLe, hev⟩ := ite_none_eq_some hev
            have hLitLeQ : r.a0.toNat + r.a1.toNat ≤ q.lits.size := by
              rw [hxl, Array.size_append]; omega
            obtain ⟨limbs, hExt, hNat⟩ :=
              extractLitLimbs?_decodeLimbsNat q.lits r.a0.toNat r.a1.toNat hLitLeQ
            have hDecEq : decodeLimbsNat q.lits r.a0.toNat r.a1.toNat =
                decodeLimbsNat p.lits r.a0.toNat r.a1.toNat := by
              rw [hxl]; exact decodeLimbsNat_append_left p.lits xl _ _ hLitLe
            dsimp only; rw [hExt]
            obtain ⟨op', hop', hlitOk⟩ := hrWf.2.2.2.2 har
            rw [hop] at hop'; cases hop'
            cases op <;> try (cases hlitOk; done)
            · cases resSort <;> try (cases hev; done)
              dsimp only at hev ⊢; injection hev with hev; rw [← hev, hNat, hDecEq]; rfl
            · cases resSort <;> try (cases hev; done)
              dsimp only at hev ⊢
              obtain ⟨_, rfl⟩ := ite_some_none_eq_some hev
              rw [hNat, hDecEq]; rfl
            · cases resSort <;> try (cases hev; done)
              dsimp only at hev ⊢; injection hev with hev; rw [← hev, hNat, hDecEq]; rfl
          | inline1 =>
            have hrWf := hrWf'.resolve_right (fun h => ArityCode.noConfusion (har.symm.trans h.1))
            rw [har] at hev; dsimp only at hev ⊢
            obtain ⟨op', hop', hOpUn⟩ := hrWf.2.2.1 har
            rw [hop] at hop'; cases hop'
            by_cases hc0 : r.a0.toNat < i
            · simp only [hc0, ↓reduceDIte] at hev ⊢
              cases hev0 : evalDagNode (probToDag p) M ρ r.a0.toNat with
              | none => rw [hev0] at hev; cases hev
              | some v0 =>
                rw [hev0] at hev; dsimp only at hev
                rw [ih r.a0.toNat hc0 (by omega) ρ env hrel v0 hev0]
                exact evalUnaryOp_imp_evalDagPureOp? d M (d.liftModelExt Mq) rfl rfl rfl
                  op resSort r.a1 r.a0.toNat v0 dv hOpUn hev
            · simp [hc0] at hev
          | inline2 =>
            have hrWf := hrWf'.resolve_right (fun h => ArityCode.noConfusion (har.symm.trans h.1))
            rw [har] at hev; dsimp only at hev ⊢
            obtain ⟨op', hop', hOpBin⟩ := hrWf.2.2.2.1 har
            rw [hop] at hop'; cases hop'
            obtain ⟨hnotDt, hnotIdx⟩ := tacticBinaryOp_not_dt_or_idx hOpBin
            simp only [hnotDt, Bool.false_eq_true, ↓reduceIte]
            by_cases hc0 : r.a0.toNat < i
            · by_cases hc1 : r.a1.toNat < i
              · simp only [hc0, hc1, ↓reduceDIte, hnotIdx, Bool.false_eq_true, ↓reduceIte] at hev ⊢
                cases hev0 : evalDagNode (probToDag p) M ρ r.a0.toNat with
                | none => rw [hev0] at hev; cases hev
                | some v0 =>
                  cases hev1 : evalDagNode (probToDag p) M ρ r.a1.toNat with
                  | none => rw [hev0, hev1] at hev; cases hev
                  | some v1 =>
                    rw [hev0, hev1] at hev; dsimp only at hev
                    rw [ih r.a0.toNat hc0 (by omega) ρ env hrel v0 hev0,
                      ih r.a1.toNat hc1 (by omega) ρ env hrel v1 hev1]
                    exact evalBinaryOp_imp_evalDagPureOp? d M (d.liftModelExt Mq) rfl rfl rfl
                      op resSort r.a0.toNat r.a1.toNat v0 v1 dv hOpBin hev
              · simp [hc0, hc1] at hev
            · simp [hc0] at hev
          | symApp =>
            have hrWf := hrWf'.resolve_right (fun h => ArityCode.noConfusion (har.symm.trans h.1))
            rw [har] at hev; dsimp only at hev ⊢
            have hpoolDag : (probToDag p).pool = p.pool := rfl
            rw [hpoolDag] at hev
            obtain ⟨hopSymRec, ha1Ge2⟩ := hrWf.2.1 har
            have hopSym : op = .symApp := Option.some.inj (hop.symm.trans hopSymRec)
            obtain ⟨hPoolOk, hev⟩ := ite_none_eq_some hev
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
              · rw [dite_eq_left hltSym] at hev; dsimp only at hev
                rcases hba : buildArgsVal? ((probToSig p).funs.get ⟨_, hltSym⟩).args
                    ((p.pool.extract (r.a0.toNat + 1) (r.a0.toNat + r.a1.toNat)).toList.map
                      fun cid => if _ : cid.toNat < i then evalDagNode (probToDag p) M ρ cid.toNat
                        else none) with _ | av
                · rw [hba] at hev; cases hev
                exact buildArgsVal?_all_isSome hba
              · rw [dite_eq_right hltSym] at hev; cases hev
            have hArith : r.a0.toNat + 1 + (r.a1.toNat - 1) = r.a0.toNat + r.a1.toNat := by omega
            obtain ⟨bArgs, dvs, hExtB, hEvB, hMapB⟩ :=
              poolChildren_bridge p.pool q.pool xp hxp
                (evalDagNode (probToDag p) M ρ) (fun m => d.evalNodeExt? (d.liftModelExt Mq) m env)
                (fun m hm v hv => ih m hm (by omega) ρ env hrel v hv)
                (r.a0.toNat + 1) (r.a1.toNat - 1) (by omega) (by rwa [hArith])
            rw [← hArith, hMapB] at hev
            obtain ⟨hSym, hAppEq⟩ := hEvalSym (p.pool.getD r.a0.toNat 0).toNat dvs dv hev
            have hnotBad :
                (op != .symApp || decide (r.a1.toNat < 2) ||
                  decide (r.a0.toNat + r.a1.toNat > q.pool.size)) = false := by
              rw [show (op != .symApp) = false by rw [hopSym]; rfl,
                decide_eq_false (by omega), decide_eq_false (by omega)]; rfl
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
              rintro k1 _ _ _ rfl; rfl
            have hIdxEq : ∀ (pp : Array UInt32) (_ : r.a0.toNat < pp.size),
                pp = q.pool → pp[r.a0.toNat].toNat = (p.pool.getD r.a0.toNat 0).toNat := by
              rintro _ _ rfl; exact hqSym
            exact (hFinEq _ _ _ _ (hIdxEq (d.poolForNode i) _ (hd_pool i hi))).trans hAppEq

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
public theorem probExtends_unsatDt_raw {g : Goal} {p q : SundanceProb}
    (he : encode g = some p) (hext : probExtends p q = true)
    (hlems : q.lemmas = #[]) (hdts : decodeDtTable? q.dtRaw = some q.dts)
    (hunsat : q.toProb.UnsatDt) (M : Model (probToSig p))
    (hMdt : DtModelAxioms (probToSig p) (probToDtDeclsRaw p) M)
    (hMas : ∀ tid ∈ p.asserts.toList, evalBoolNode (probToDag p) M (defaultVarEnv M) tid) :
    False := by
  have hf := probExtends_facts hext
  have hwf := encode_tacticWf he
  have hSig := sigExt_eq_probToSig hwf hf (encode_syms_argSorts_lt he)
  have hBody : ∀ (j : Nat) (r : NodeRec), p.nodes[j]? = some r → r.ar = .pooled →
      NodeOp.ofUInt16? r.op = some .forallOp → ∀ ρ : Spec.VarEnv M, ∃ P,
        evalDagNode (probToDag p) M ρ ((p.pool[r.a0.toNat + (r.a1.toNat - 1)]?.getD 0).toNat) =
          some ⟨.bool, P⟩ := by
    intro j r hr har hfop ρ
    obtain ⟨_, _, _, a, ha, haj⟩ := hwf.forallOk j r hr har hfop
    have hb := hMas a ha; unfold evalBoolNode at hb; rw [haj] at hb
    cases hev : evalDagNode (probToDag p) M (defaultVarEnv M) j with
    | none => rw [hev] at hb; cases hb
    | some dv =>
      obtain ⟨vs, -, -, -, -, -, hall⟩ := evalDagNode_forall (dag := probToDag p) hr har hfop hev
      rw [hall] at hb
      have hX := hb (defaultArgs M _); dsimp only at hX
      cases hb1 : evalDagNode (probToDag p) M ((defaultVarEnv M).updateList vs (defaultArgs M _))
          (((probToDag p).pool[r.a0.toNat + (r.a1.toNat - 1)]?.getD 0).toNat) with
      | none => rw [hb1] at hX; exact hX.elim
      | some dv1 =>
        rcases dv1 with ⟨σ, v⟩
        cases σ with
        | bool => exact evalDagNode_shape hwf M _ _ ρ .bool v hb1
        | _ => rw [hb1] at hX; exact hX.elim
  let Mq : Model q.toProb.sigExt := transportModel hSig.symm M
  refine hunsat Mq (wireProbToDtDecls_eq hwf hf hdts ▸ dtModelAxioms_transport hSig.symm hMdt)
    ⟨fun tid htid => ?_, fun tid htid => by simp [SundanceProb.toProb, hlems] at htid⟩
  have htidP : tid ∈ p.asserts.toList := by simpa [SundanceProb.toProb, hf.asserts] using htid
  have hltP : tid.toNat < p.nodes.size := hf.assertsOk tid htidP
  obtain ⟨xn, hxn⟩ := hf.nodes
  refine ⟨by simp [SundanceProb.toProb, hxn]; omega, ?_⟩
  have hbool := hMas tid htidP; unfold evalBoolNode at hbool
  cases hev : evalDagNode (probToDag p) M (defaultVarEnv M) tid.toNat with
  | none => rw [hev] at hbool; cases hbool
  | some dv =>
    rw [hev] at hbool; rcases dv with ⟨σ, v⟩
    cases σ with
    | bool =>
      have hevQ : (DagView.ofProb q.toProb).evalNodeExt?
          ((DagView.ofProb q.toProb).liftModelExt Mq) tid.toNat VarEnv.empty =
          some ⟨.bool, v⟩ :=
        evalDagNode_imp_evalNodeExt?_aux hwf hf hSig M hBody tid.toNat hltP
          (defaultVarEnv M) Cpc.Wire.VarEnv.empty (VarRel.empty M) ⟨.bool, v⟩ hev
      unfold Prob.holdsTermExt DagView.holdsTermExt DagView.holdsNodeExt
      rw [hevQ]
      exact hbool
    | _ => cases hbool

/-- Semantic transfer from the unified `CheckCoreExt` postcondition (`q.toProb.UnsatDt`)
to `SundanceUnsat p` for any encoded goal `p` without datatypes extended by a lemma-free `q`. -/
public theorem probExtends_unsatDt {g : Goal} {p q : SundanceProb}
    (he : encode g = some p) (hext : probExtends p q = true)
    (hlems : q.lemmas = #[]) (hpd : p.dts = #[]) (hdts : decodeDtTable? q.dtRaw = some #[])
    (hunsat : q.toProb.UnsatDt) : SundanceUnsat p := by
  intro M hM
  have hqd : q.dts = #[] := by rw [(probExtends_facts hext).dts, hpd]
  refine probExtends_unsatDt_raw he hext hlems (hqd ▸ hdts) hunsat M ?_ hM.2
  rw [show probToDtDeclsRaw p = [] by simp [probToDtDeclsRaw, hpd]]
  exact dtModelAxioms_nil _ _

/-! ## 2. Unified `CheckCoreExt` Refutation Soundness (`<= std3`) -/

/-- **Unified `CheckCoreExt` refutation soundness for `by sundance` (`<= std3`)**:
a verified run of the `checkCoreExtSundanceProc` checker returning `rc = 1#64` refutes
`g.Holds c` whenever `checkProbExt g ins[0] = true`. -/
public theorem checkCoreExt_refute (g : Goal) (ins : NativeInputs) (obs : NativeObs)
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
      obtain ⟨rfl, _⟩ := splitIn0_eq_decodeProbBytes? hsp hdec
      obtain ⟨M, hMdt, hMas⟩ := encode_model he c hc hdt.encDtOk
      exact probExtends_unsatDt_raw he hext hlems (decodeProbBytes?_dtRaw hdec) hunsat M hMdt hMas

/-- `checkCoreExt_refute` with the kernel-fast `checkProbExtNat` check for a `SizedBytes` input
`ins[0] = ⟨len, n⟩` (`<= std3`). -/
public theorem checkCoreExt_refute_sized (g : Goal) (ins : NativeInputs) (obs : NativeObs)
    (hpost : checkCoreExtSundancePost ins obs) (hrc : obs.rc = 1#64) (h0 : 0 < ins.size)
    (len n : Nat) (hins : ins[0] = SizedBytes.toList ⟨len, n⟩)
    (hchk : checkProbExtNat g len n = true) (c : Ctx) (hc : g.Holds c)
    (hdt : g.DtOk c) : False :=
  checkCoreExt_refute g ins obs hpost hrc h0
    (by rw [hins, ← checkProbExtNat_eq]; exact hchk) c hc hdt

/-- `checkCoreExt_refute` with the `O(|p| log |p|)` prefix-only `checkProbPrefixExtNat` check for
a `SizedBytes` input `ins[0] = ⟨len, n⟩` (`<= std3`). -/
public theorem checkCoreExt_refute_prefix_sized (g : Goal) (ins : NativeInputs) (obs : NativeObs)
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

end LeanQbe.T.Examples.Sundance.Tactic
