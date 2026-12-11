/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.IrPrepass

/-!
# FastInterp Parallel Prepass & Bucket Combinators (`LeanQbe.T.FastInterp.ParallelCompile`)

Deterministic `Task.spawn`-parallel combinators (`parMapListCore`, `lptAssign`,
`parEvalFinLptCore`) and certified parallel wrappers for `IrPrepass`:
* `fiPrepassNoInlPar` / `fiPrepassPar`: parallel `fiPrepassFn` over `Module.fns`.

Each wrapper embeds subtype witnesses (`{ v // v = spec i }`) inside `Task` results so the main
thread reconstructs the exact sequential output (`_eq` theorems proved with zero extra axioms,
`<= std3`, `0` `unsafe`).
-/

set_option autoImplicit false

namespace LeanQbe.T.FastInterp

universe u v

/-- Minimum function count required before spawning parallel worker tasks. -/
@[expose] public def defaultParThreshold : Nat := 16

/-- Default worker task bucket count for `Task.spawn` parallel passes. -/
@[expose] public def defaultParWorkers : Nat := 24

/-! ## Certified Parallel Bucket Combinators -/

/-- Element of `xs` paired with its index and membership witness for parallel list mapping. -/
public structure ParListItem {α : Type u} (xs : List α) where
  idx : Nat
  elem : α
  hMem : xs[idx]? = some elem

/-- Worker output element for `parMapListCore` carrying `xs[idx]?.map g = some out`. -/
public structure ParListDone {α : Type u} {β : Type v} (xs : List α) (g : α → β) where
  idx : Nat
  out : β
  hOut : xs[idx]?.map g = some out

public theorem drop_head_eq_getElem? {α : Type u} (xs : List α) (k : Nat) (y : α)
    (ys : List α) (h : xs.drop k = y :: ys) : xs[k]? = some y := by
  have h0 : (xs.drop k)[0]? = some y := by rw [h]; rfl
  simpa [List.getElem?_drop] using h0

public theorem drop_tail_step {α : Type u} (xs : List α) (k : Nat) (y : α) (ys : List α)
    (h : xs.drop k = y :: ys) : xs.drop (k + 1) = ys := by
  have h1 : (xs.drop k).tail = ys := by rw [h]; rfl
  simpa [List.tail_drop] using h1

@[expose] public def groupListStridedAux {α : Type u} (xs : List α) (kBucket : Nat)
    (hk : 0 < kBucket) : (k : Nat) → (ys : List α) → xs.drop k = ys →
    Array (Array (ParListItem xs)) → Array (Array (ParListItem xs))
  | _, [], _, buckets => buckets
  | k, y :: ys, hDrop, buckets =>
    let b := k % kBucket
    let hGet : xs[k]? = some y := drop_head_eq_getElem? xs k y ys hDrop
    let item : ParListItem xs := ⟨k, y, hGet⟩
    let buckets' := buckets.modify b (·.push item)
    groupListStridedAux xs kBucket hk (k + 1) ys (drop_tail_step xs k y ys hDrop) buckets'

@[expose] public def rebuildMappedList {α : Type u} {β : Type v} (xs : List α) (g : α → β)
    (slots : Array (Option (ParListDone xs g))) :
    (i : Nat) → (hi : i ≤ xs.length) → (acc : List β) → acc = (xs.drop i).map g →
    { ys : List β // ys = xs.map g }
  | 0, _, acc, hAcc => ⟨acc, by simpa using hAcc⟩
  | i + 1, hi, acc, hAcc =>
    let hLt : i < xs.length := Nat.lt_of_lt_of_le (Nat.lt_succ_self i) hi
    let x := xs[i]'hLt
    let outVal : β :=
      match slots[i]? with
      | some (some d) => if d.idx = i then d.out else g x
      | _ => g x
    have hOutVal : outVal = g x := by
      dsimp only [outVal]
      split
      · next d _ =>
        split
        · next hIdx =>
          have hSome : xs[i]?.map g = some d.out := hIdx ▸ d.hOut
          have hGet : xs[i]? = some x := List.getElem?_eq_getElem hLt
          rw [hGet, Option.map_some] at hSome
          exact (Option.some.inj hSome).symm
        · rfl
      · rfl
    have hCons : outVal :: acc = (xs.drop i).map g := by
      rw [hOutVal, hAcc, ← List.map_cons, List.getElem_cons_drop hLt]
    rebuildMappedList xs g slots i (Nat.le_of_lt hLt) (outVal :: acc) hCons

/-- Map `g` over `xs` across `workers` strided `Task.spawn` buckets, returning
`{ ys // ys = xs.map g }` with zero axioms beyond standard Lean foundations. -/
@[expose] public def parMapListCore {α : Type u} {β : Type v}
    (workers threshold : Nat) (g : α → β)
    (mkWorker : Unit → { f : α → β // ∀ a, f a = g a }) (xs : List α) :
    { ys : List β // ys = xs.map g } :=
  if workers ≤ 1 || xs.length < threshold then
    ⟨xs.map g, rfl⟩
  else
    let hk : 0 < max 1 workers := Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left 1 workers)
    let buckets :=
      groupListStridedAux xs (max 1 workers) hk 0 xs rfl (Array.replicate (max 1 workers) #[])
    let tasks := buckets.map fun (b : Array (ParListItem xs)) =>
      Task.spawn (fun () =>
        let wf := mkWorker ()
        b.map fun (item : ParListItem xs) =>
          let v := wf.1 item.elem
          (⟨item.idx, v, by
            rw [item.hMem, Option.map_some]
            exact congrArg some (wf.2 item.elem).symm⟩ : ParListDone xs g))
    let slots := Id.run do
      let mut out : Array (Option (ParListDone xs g)) := Array.replicate xs.length none
      for t in tasks do
        for d in t.get do
          out := out.setIfInBounds d.idx (some d)
      return out
    rebuildMappedList xs g slots xs.length (Nat.le_refl _) [] (by simp)

/-- Greedy Longest-Processing-Time-first bucket scheduler over scalar function costs. -/
@[expose] public def lptAssign (costs : Array Nat) (numBuckets : Nat) : Array (Array Nat) :=
    Id.run do
  let k := max 1 numBuckets
  let n := costs.size
  let idxs := (Array.range n).qsort fun i j =>
    let ci := costs.getD i 0
    let cj := costs.getD j 0
    if ci != cj then ci > cj else i < j
  let mut bCosts := Array.replicate k 0
  let mut buckets : Array (Array Nat) := Array.replicate k #[]
  for idx in idxs do
    let mut best := 0
    let mut bestC := bCosts.getD 0 0
    for b in [1:k] do
      let c := bCosts.getD b 0
      if c < bestC then
        best := b
        bestC := c
    buckets := buckets.modify best (·.push idx)
    bCosts := bCosts.setIfInBounds best (bestC + costs.getD idx 0)
  return buckets

/-- Input bucket item for `parEvalFinLptCore` carrying `item = mkItem idx`. -/
public structure ParFinIn {δ : Type} (n : Nat) (mkItem : Fin n → δ) where
  idx : Fin n
  item : δ
  hItem : item = mkItem idx

/-- Worker output element for `parEvalFinLptCore` carrying `val = g idx`. -/
public structure ParFinDone {α : Type} (n : Nat) (g : Fin n → α) where
  idx : Fin n
  val : α
  hVal : val = g idx

/-- Evaluate `g : Fin n → α` across LPT-balanced `Task.spawn` buckets using `mkItem` and per-task
isolated state initialized by `mkWorker`. -/
@[expose] public def parEvalFinLptCore {α δ : Type} (workers threshold : Nat)
    (costs : Array Nat) (n : Nat) (g : Fin n → α) (mkItem : Fin n → δ)
    (mkWorker : Unit → { f : δ → α // ∀ i : Fin n, f (mkItem i) = g i }) :
    { arr : Array α // arr = Array.ofFn g } :=
  if workers ≤ 1 || n < threshold then
    ⟨Array.ofFn g, rfl⟩
  else
    let buckets := lptAssign costs workers
    let tasks := buckets.map fun (rawB : Array Nat) =>
      let b : Array (ParFinIn n mkItem) := rawB.filterMap fun i =>
        if h : i < n then
          let fi : Fin n := ⟨i, h⟩
          some ⟨fi, mkItem fi, rfl⟩
        else none
      Task.spawn (fun () =>
        let wf := mkWorker ()
        b.map fun (p : ParFinIn n mkItem) =>
          (⟨p.1, wf.1 p.2, by rw [p.3, wf.2 p.1]⟩ : ParFinDone n g))
    let slots := Id.run do
      let mut out : Array (Option (ParFinDone n g)) := Array.replicate n none
      for t in tasks do
        for d in t.get do
          out := out.setIfInBounds d.idx.1 (some d)
      return out
    let arr : Array α := Array.ofFn fun i : Fin n =>
      match slots[i.1]? with
      | some (some d) => if d.idx = i then d.val else g i
      | _ => g i
    have hEq : arr = Array.ofFn g := by
      dsimp only [arr]
      congr 1
      funext i
      split
      · next d _ =>
        split
        · next h => exact h ▸ d.hVal
        · rfl
      · rfl
    ⟨arr, hEq⟩

/-! ## Parallel `IrPrepass` -/

/-- Parallel variant of `fiPrepassNoInl` mapping `fiPrepassFn` across `M.fns`. -/
@[expose] public def fiPrepassNoInlPar (M : Module)
    (workers : Nat := defaultParWorkers) (threshold : Nat := defaultParThreshold) : Module :=
  let res :=
    parMapListCore workers threshold fiPrepassFn (fun () => ⟨fiPrepassFn, fun _ => rfl⟩) M.fns
  { M with fns := res.1 }

/-- `fiPrepassNoInlPar` produces a `Module` equal to `fiPrepassNoInl M`. -/
public theorem fiPrepassNoInlPar_eq (M : Module)
    (workers : Nat := defaultParWorkers) (threshold : Nat := defaultParThreshold) :
    fiPrepassNoInlPar M workers threshold = fiPrepassNoInl M := by
  dsimp only [fiPrepassNoInlPar, fiPrepassNoInl, Module.mapFns]
  have h := (parMapListCore workers threshold fiPrepassFn
    (fun () => ⟨fiPrepassFn, fun _ => rfl⟩) M.fns).2
  rw [h]

/-- Parallel variant of `fiPrepass`: runs `M.inlinePlan plan` sequentially, then maps
`fiPrepassFn` in parallel across the resulting function list. -/
@[expose] public def fiPrepassPar (plan : InlPlan) (M : Module)
    (workers : Nat := defaultParWorkers) (threshold : Nat := defaultParThreshold) : Module :=
  fiPrepassNoInlPar (M.inlinePlan plan) workers threshold

/-- `fiPrepassPar` produces the exact same `Module` as `fiPrepass plan M`. -/
public theorem fiPrepassPar_eq (plan : InlPlan) (M : Module)
    (workers : Nat := defaultParWorkers) (threshold : Nat := defaultParThreshold) :
    fiPrepassPar plan M workers threshold = fiPrepass plan M := by
  dsimp only [fiPrepassPar, fiPrepass]
  exact fiPrepassNoInlPar_eq (M.inlinePlan plan) workers threshold

end LeanQbe.T.FastInterp
