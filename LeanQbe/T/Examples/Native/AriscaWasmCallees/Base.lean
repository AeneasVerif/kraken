/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Wasm.OrderAcyclic

/-!
# Boolean Callee-Table Acyclicity Helpers (`AriscaWasmCallees.Base`)

Verifies per-shard direct `.call` over-approximation tables via zero-allocation boolean
`wasmSeqCallsPred` checks (`checkFuncsCallees`) and reduces `wasmOrderAcyclic` to a pure `Nat`
table check (`calleesOrderAcyclic`) without repeating bytecode decoding.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Native.AriscaWasmCallees

open LeanQbe.T LeanQbe.T.Wasm

mutual
private theorem wasmInstrCallsPred_mono {p q : Nat → Bool}
    (hpq : ∀ j, p j = true → q j = true) (i : WInstr)
    (h : wasmInstrCallsPred p i = true) : wasmInstrCallsPred q i = true := by
  cases i with
  | block _ body => exact wasmSeqCallsPred_mono hpq body h
  | loop _ body => exact wasmSeqCallsPred_mono hpq body h
  | if_ _ t e =>
    dsimp only [wasmInstrCallsPred] at h ⊢
    rcases Bool.and_eq_true_iff.mp h with ⟨ht, he⟩
    exact Bool.and_eq_true_iff.mpr
      ⟨wasmSeqCallsPred_mono hpq t ht, wasmSeqCallsPred_mono hpq e he⟩
  | call fnIdx => exact hpq fnIdx h
  | _ => rfl

private theorem wasmSeqCallsPred_mono {p q : Nat → Bool}
    (hpq : ∀ j, p j = true → q j = true) :
    ∀ (is : List WInstr), wasmSeqCallsPred p is = true → wasmSeqCallsPred q is = true
  | [], _ => rfl
  | i :: rest, h => by
    dsimp only [wasmSeqCallsPred] at h ⊢
    rcases Bool.and_eq_true_iff.mp h with ⟨hi, hr⟩
    exact Bool.and_eq_true_iff.mpr
      ⟨wasmInstrCallsPred_mono hpq i hi, wasmSeqCallsPred_mono hpq rest hr⟩
end

/-- Zero-allocation boolean check that each function in `fs` only calls targets in `cs ∈ tbl`. -/
@[expose] public def checkFuncsCallees : List WFunc → List (List Nat) → Bool
  | [], [] => true
  | f :: fs, cs :: tbl =>
      wasmSeqCallsPred (fun j => cs.elem j) f.body && checkFuncsCallees fs tbl
  | _, _ => false

/-- Concatenate two validated `(fs, tbl)` callee-table shards. -/
public theorem checkFuncsCallees_append :
    ∀ {fs₁ fs₂ : List WFunc} {tbl₁ tbl₂ : List (List Nat)},
      checkFuncsCallees fs₁ tbl₁ = true →
      checkFuncsCallees fs₂ tbl₂ = true →
      checkFuncsCallees (fs₁ ++ fs₂) (tbl₁ ++ tbl₂) = true
  | [], _, [], _, _, h2 => h2
  | [], _, _ :: _, _, h1, _ => by simp [checkFuncsCallees] at h1
  | _ :: _, _, [], _, h1, _ => by simp [checkFuncsCallees] at h1
  | _ :: _, _, _ :: _, _, h1, h2 => by
    simp only [List.cons_append, checkFuncsCallees, Bool.and_eq_true] at h1 ⊢
    exact ⟨h1.1, checkFuncsCallees_append h1.2 h2⟩

private theorem checkFuncsCallees_get :
    ∀ {fs : List WFunc} {tbl : List (List Nat)} {idx : Nat} {cs : List Nat},
      checkFuncsCallees fs tbl = true →
      tbl[idx]? = some cs →
      ∃ f, fs[idx]? = some f ∧ wasmSeqCallsPred (fun j => cs.elem j) f.body = true
  | [], [], idx, _, _, htbl => by simp at htbl
  | [], _ :: _, _, _, hchk, _ => by simp [checkFuncsCallees] at hchk
  | _ :: _, [], _, _, hchk, _ => by simp [checkFuncsCallees] at hchk
  | f :: _, cs₀ :: _, 0, cs, hchk, htbl => by
    simp only [checkFuncsCallees, Bool.and_eq_true] at hchk
    simp only [List.getElem?_cons_zero, Option.some.injEq] at htbl
    subst htbl
    exact ⟨f, rfl, hchk.1⟩
  | _ :: fs, _ :: tbl, idx + 1, cs, hchk, htbl => by
    simp only [checkFuncsCallees, Bool.and_eq_true] at hchk
    simp only [List.getElem?_cons_succ] at htbl ⊢
    exact checkFuncsCallees_get hchk.2 htbl

/-- Pure `Nat` topological acyclicity loop over a precomputed callee table `tbl`. -/
@[expose] public def calleesOrderAcyclicAux (seen : List Nat) (tbl : List (List Nat)) :
    List Nat → Bool
  | [] => true
  | idx :: rest =>
    match tbl[idx]? with
    | some cs => cs.all (fun j => seen.elem j) &&
        calleesOrderAcyclicAux (idx :: seen) tbl rest
    | none => false

/-- Pure `Nat` topological acyclicity predicate over `tbl` along `order`. -/
@[expose] public def calleesOrderAcyclic (tbl : List (List Nat)) (order : List Nat) : Bool :=
  calleesOrderAcyclicAux [] tbl order

private theorem wasmOrderAcyclicAux_of_callees {m : WModule} {tbl : List (List Nat)}
    (hchk : checkFuncsCallees m.funcs tbl = true) :
    ∀ (order seen : List Nat),
      calleesOrderAcyclicAux seen tbl order = true →
      wasmOrderAcyclicAux seen m order = true
  | [], _, _ => rfl
  | idx :: rest, seen, ha => by
    simp only [calleesOrderAcyclicAux] at ha
    cases htbl : tbl[idx]? with
    | none => simp [htbl] at ha
    | some cs =>
      simp only [htbl, Bool.and_eq_true] at ha
      obtain ⟨f, hf, hfpred⟩ := checkFuncsCallees_get hchk htbl
      have hsub : ∀ j, cs.elem j = true → seen.elem j = true := fun j hj =>
        List.all_eq_true.mp ha.1 j (List.elem_iff.mp hj)
      simp only [wasmOrderAcyclicAux, hf, Bool.and_eq_true]
      exact ⟨wasmSeqCallsPred_mono hsub f.body hfpred,
        wasmOrderAcyclicAux_of_callees hchk rest (idx :: seen) ha.2⟩

/-- Prove `wasmOrderAcyclic m order = true` from `checkFuncsCallees m.funcs tbl = true` and
`calleesOrderAcyclic tbl order = true`. -/
public theorem wasmOrderAcyclic_of_callees {m : WModule} {tbl : List (List Nat)}
    {order : List Nat} (hchk : checkFuncsCallees m.funcs tbl = true)
    (hacyc : calleesOrderAcyclic tbl order = true) :
    wasmOrderAcyclic m order = true :=
  wasmOrderAcyclicAux_of_callees hchk order [] hacyc

end LeanQbe.T.Examples.Native.AriscaWasmCallees
