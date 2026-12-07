/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Wasm.Safety

/-!
# Topological-Order Acyclicity for Lowered Wasm Modules (`LeanQbe.T.Wasm.OrderAcyclic`)

Proves `lowerModule_order_checkAcyclic`: ANY validated Wasm module `m` ordered along a
duplicate-free callee-first function-index permutation `order` (`wasmOrderAcyclic m order = true`)
lowers to an acyclic QBE `Module` (`checkAcyclic = true`) using only syntactic Wasm AST inspection
(zero kernel reduction of PHOAS `lowerSeq`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Wasm

open LeanQbe.T

/-- Check that every index in `order` is in bounds of `m.funcs` and only calls indices already in
`seen`. -/
@[expose] def wasmOrderAcyclicAux (seen : List Nat) (m : WModule) : List Nat → Bool
  | [] => true
  | idx :: rest =>
    match m.funcs[idx]? with
    | some f => wasmSeqCallsPred (fun j => seen.elem j) f.body &&
        wasmOrderAcyclicAux (idx :: seen) m rest
    | none => false

/-- Decidable syntactic acyclicity check on `m` along an arbitrary topological index order `order`.
-/
@[expose] def wasmOrderAcyclic (m : WModule) (order : List Nat) : Bool :=
  wasmOrderAcyclicAux [] m order

private theorem wasmOrderAcyclicAux_spec (m : WModule) :
    ∀ (order seen : List Nat), wasmOrderAcyclicAux seen m order = true →
      (∀ i ∈ order, ∃ f, m.funcs[i]? = some f) ∧
      ∀ (pre : List Nat) (idx : Nat) (post : List Nat), order = pre ++ idx :: post →
        ∃ f, m.funcs[idx]? = some f ∧
          wasmSeqCallsPred (fun j => (pre.reverse ++ seen).elem j) f.body = true
  | [], _, _ => ⟨fun _ h => (by cases h), fun pre _ _ h => by cases pre <;> simp at h⟩
  | x :: rest, seen, ha => by
    simp only [wasmOrderAcyclicAux] at ha
    cases hx : m.funcs[x]? with
    | none => simp [hx] at ha
    | some fx =>
      simp only [hx, Bool.and_eq_true] at ha
      obtain ⟨hrestAll, hrestSplit⟩ := wasmOrderAcyclicAux_spec m rest (x :: seen) ha.2
      refine ⟨fun i hi => ?_, fun pre idx post hsp => ?_⟩
      · rcases List.mem_cons.mp hi with rfl | hi'
        · exact ⟨fx, hx⟩
        · exact hrestAll i hi'
      · cases pre with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at hsp
          rcases hsp with ⟨rfl, _⟩
          exact ⟨fx, hx, by simpa using ha.1⟩
        | cons p pre' =>
          simp only [List.cons_append, List.cons.injEq] at hsp
          rcases hsp with ⟨rfl, hrestEq⟩
          obtain ⟨f, hf, hp⟩ := hrestSplit pre' idx post hrestEq
          refine ⟨f, hf, ?_⟩
          simpa [List.reverse_cons, List.append_assoc] using hp

private theorem filterMap_length_of_some {α β : Type} (f : α → Option β) :
    ∀ (xs : List α), (∀ x ∈ xs, ∃ y, f x = some y) → (xs.filterMap f).length = xs.length
  | [], _ => rfl
  | x :: rest, hall => by
    obtain ⟨y, hy⟩ := hall x (by simp)
    simp only [List.filterMap_cons, hy, List.length_cons]
    exact congrArg (· + 1) (filterMap_length_of_some f rest fun z hz => hall z (by simp [hz]))

private theorem idx_eq_of_namesNodup {fs : List WFunc} (hnd : (fs.map WFunc.name).Nodup) :
    ∀ {i j : Nat} {f g : WFunc}, fs[i]? = some f → fs[j]? = some g → f.name = g.name → i = j := by
  induction fs with
  | nil => intro i _ _ _ hi; simp at hi
  | cons a rest ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hnd
    intro i j f g hi hj hnm
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi
        simp only [List.getElem?_cons_succ] at hj
        exact absurd hnm.symm (hnd.1 g (List.mem_of_getElem? hj))
    | succ i' =>
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hj; subst hj
        simp only [List.getElem?_cons_succ] at hi
        exact absurd hnm (hnd.1 f (List.mem_of_getElem? hi))
      | succ j' =>
        simp only [List.getElem?_cons_succ] at hi hj
        exact congrArg (· + 1) (ih hnd.2 hi hj hnm)

private theorem filterMap_names_nodup {m : WModule} (hfnd : (m.funcs.map WFunc.name).Nodup) :
    ∀ (xs : List Nat), xs.Nodup → (∀ i ∈ xs, ∃ f, m.funcs[i]? = some f) →
      ((xs.filterMap (fun i => m.funcs[i]?)).map WFunc.name).Nodup
  | [], _, _ => List.nodup_nil
  | i :: rest, hnd, hall => by
    rw [List.nodup_cons] at hnd
    obtain ⟨f, hf⟩ := hall i (by simp)
    simp only [List.filterMap_cons, hf, List.map_cons, List.nodup_cons]
    refine ⟨?_, filterMap_names_nodup hfnd rest hnd.2 fun j hj => hall j (by simp [hj])⟩
    intro hmem
    obtain ⟨g, hg, hname⟩ := List.mem_map.mp hmem
    obtain ⟨j, hj, hgetj⟩ := List.mem_filterMap.mp hg
    exact hnd.1 ((idx_eq_of_namesNodup hfnd hf hgetj hname.symm) ▸ hj)

/-- Universal topological-order acyclicity theorem: ANY validated Wasm module `m` ordered along a
duplicate-free callee-first index permutation `order` (`wasmOrderAcyclic m order = true`) lowers to
an acyclic QBE `Module` (`checkAcyclic = true`) without kernel reduction of `lowerSeq`. -/
theorem lowerModule_order_checkAcyclic {m : WModule} {order : List Nat}
    (hv : validateModule m = true) (hnd : order.Nodup) (hord : wasmOrderAcyclic m order = true) :
    ({ fns := (order.filterMap (fun i => m.funcs[i]?)).map (lowerFn m),
       externs := [], exits := [] } : Module).checkAcyclic = true := by
  obtain ⟨hall, hsplit⟩ := wasmOrderAcyclicAux_spec m order [] hord
  let orderedFns : List Fn := (order.filterMap (fun i => m.funcs[i]?)).map (lowerFn m)
  have hfnd : (m.funcs.map WFunc.name).Nodup := by
    simpa [Module.namesNodup, Module.names, lowerModule, Function.comp_def, lowerFn] using
      lowerModule_namesNodup hv
  have hnamesNd : (orderedFns.map Fn.name).Nodup := by
    have heq : orderedFns.map Fn.name =
        (order.filterMap (fun i => m.funcs[i]?)).map WFunc.name := by
      simp only [orderedFns, List.map_map]; rfl
    rw [heq]; exact filterMap_names_nodup hfnd order hnd hall
  have hcalls : Module.checkFnsCallsOk [] [] [] orderedFns = true := by
    refine checkFnsCallsOk_of_forall [] [] [] orderedFns fun preFns fn postFns hsp => ?_
    have hlenAll : orderedFns.length = order.length := by
      rw [List.length_map, filterMap_length_of_some _ order hall]
    have hk : preFns.length < order.length := by
      rw [← hlenAll, hsp, List.length_append, List.length_cons]; omega
    let k := preFns.length
    have hordSplit : order = order.take k ++ order[k] :: order.drop (k + 1) := by
      rw [← List.drop_eq_getElem_cons hk, List.take_append_drop]
    obtain ⟨f, hf, hp⟩ := hsplit (order.take k) order[k] (order.drop (k + 1)) hordSplit
    have hsplit2 : orderedFns =
        ((order.take k).filterMap (fun i => m.funcs[i]?)).map (lowerFn m) ++
          lowerFn m f ::
            ((order.drop (k + 1)).filterMap (fun i => m.funcs[i]?)).map (lowerFn m) := by
      dsimp only [orderedFns]; conv => lhs; rw [hordSplit]
      simp only [List.filterMap_append, List.filterMap_cons, hf, List.map_append, List.map_cons]
    have hlenEq : preFns.length =
        (((order.take k).filterMap (fun i => m.funcs[i]?)).map (lowerFn m)).length := by
      have hallTake : ∀ i ∈ order.take k, ∃ g, m.funcs[i]? = some g :=
        fun i hi => hall i (List.mem_of_mem_take hi)
      rw [List.length_map, filterMap_length_of_some _ _ hallTake,
        List.length_take, Nat.min_eq_left (Nat.le_of_lt hk)]
    have hpreEq : preFns = ((order.take k).filterMap (fun i => m.funcs[i]?)).map (lowerFn m) := by
      have h1 := congrArg (List.take preFns.length) (hsp.symm.trans hsplit2)
      rw [List.take_left] at h1; rw [hlenEq, List.take_left] at h1; exact h1
    have hfnEq : fn = lowerFn m f := by
      have h1 := congrArg (List.drop preFns.length) (hsp.symm.trans hsplit2)
      rw [List.drop_left] at h1; rw [hlenEq, List.drop_left] at h1; exact (List.cons.inj h1).1
    subst hfnEq
    refine lowerFn_callsOk_pred m f (fun j => ((order.take k).reverse ++ []).elem j)
      (preFns.map Fn.sig ++ []) [] hp ?_
    intro fnIdx callee ft hmem hget hft
    simp only [List.append_nil] at hmem ⊢
    have hmemTake : fnIdx ∈ order.take k := List.mem_reverse.mp (List.elem_iff.mp hmem)
    have hcalMem : lowerFn m callee ∈ preFns := by
      rw [hpreEq]
      exact List.mem_map.mpr ⟨callee, List.mem_filterMap.mpr ⟨fnIdx, hmemTake, hget⟩, rfl⟩
    have hsig : (lowerFn m callee).sig ∈ preFns.map Fn.sig :=
      List.mem_map.mpr ⟨lowerFn m callee, hcalMem, rfl⟩
    simpa [Fn.sig, lowerFn, hft] using hsig
  simp only [Module.checkAcyclic, Module.checkNamesNodup, Bool.and_eq_true, Module.names,
    List.map_nil, List.append_nil]
  exact ⟨listNodup_iff.mpr hnamesNd, by simpa using hcalls⟩

end LeanQbe.T.Wasm
