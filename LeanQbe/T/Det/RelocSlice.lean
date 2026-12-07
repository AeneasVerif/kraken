/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Det.RelocLockstep

/-!
# Derived Partition & Name-Lookup Helpers for Sharded Relocation Checks (`Det.RelocSlice`)

Eliminates hardcoded `take`/`drop` slice boundaries and numeric `fns[k]` index literals in
sharded `fnsRelocChecked` proofs:
- `sliceStart` / `slicePart k i xs`: divides any `List` of length `n` into `k` balanced
  contiguous slices `[i * n / k, (i + 1) * n / k)` without inspecting element bodies.
- `fnsRelocChecked_of_sliceParts` & `fnsRelocChecked_parts{2..6}`: reassemble per-slice
  `t_kernel_rfl` certificates into `fnsRelocChecked ... xs = true` regardless of `xs.length`.
- `mem_slicePart_2`: membership cover for 2-way module splits across shards.
- `findFnByName` / `findFnByName_mem` / `findFnByName_name`: name-based `Fn` lookup replacing
  brittle `fns[k]` index literals.
-/

set_option autoImplicit false

namespace LeanQbe.T

@[expose] public section

/-! ## 1. Derived Balanced List Partitions (`slicePart`) -/

/-- Starting index of partition `i` when splitting a list of length `n` into `k` balanced slices. -/
def sliceStart (n k i : Nat) : Nat := i * n / k

/-- The `i`-th balanced slice (`0 ≤ i < k`) of `xs` when partitioned into `k` contiguous parts. -/
def slicePart {α : Type _} (k i : Nat) (xs : List α) : List α :=
  (xs.drop (sliceStart xs.length k i)).take
    (sliceStart xs.length k (i + 1) - sliceStart xs.length k i)

/-! ## 2. Name-Based `Fn` Lookup (`findFnByName`) -/

/-- Look up a function by name in `xs` (reducible to the concrete `Fn` entry by `rfl`). -/
def findFnByName (xs : List Fn) (name : Sym) : Fn :=
  (xs.find? fun fn => fn.name == name).getD ⟨name, [], [], fun _ _ _ => .hlt⟩

end

public section

private theorem sliceStart_zero (n k : Nat) : sliceStart n k 0 = 0 := by
  simp [sliceStart]

private theorem sliceStart_self (n k : Nat) (hk : 0 < k) : sliceStart n k k = n := by
  simp [sliceStart, Nat.mul_div_cancel_left n hk]

private theorem sliceStart_mono (n k i : Nat) : sliceStart n k i ≤ sliceStart n k (i + 1) :=
  Nat.div_le_div_right (Nat.mul_le_mul_right n (Nat.le_succ i))

theorem fnsRelocChecked_sliceStep {cfg : RelocCfg} {tbl : SigTable}
    {hintsOf : Sym → BlockHints} {xs : List Fn} (k i : Nat)
    (h1 : fnsRelocChecked cfg tbl hintsOf (slicePart k i xs) = true)
    (h2 : fnsRelocChecked cfg tbl hintsOf (xs.drop (sliceStart xs.length k (i + 1))) = true) :
    fnsRelocChecked cfg tbl hintsOf (xs.drop (sliceStart xs.length k i)) = true := by
  have hle := sliceStart_mono xs.length k i
  refine fnsRelocChecked_drop_split (sliceStart xs.length k i)
    (sliceStart xs.length k (i + 1) - sliceStart xs.length k i) h1 ?_
  rw [Nat.add_sub_cancel' hle]
  exact h2

theorem fnsRelocChecked_sliceEnd {cfg : RelocCfg} {tbl : SigTable}
    {hintsOf : Sym → BlockHints} {xs : List Fn} (k : Nat) (hk : 0 < k) :
    fnsRelocChecked cfg tbl hintsOf (xs.drop (sliceStart xs.length k k)) = true := by
  rw [sliceStart_self xs.length k hk, List.drop_length]
  rfl

private theorem fnsRelocChecked_sliceFrom {cfg : RelocCfg} {tbl : SigTable}
    {hintsOf : Sym → BlockHints} {xs : List Fn} (k : Nat) (hk : 0 < k)
    (h : ∀ i, i < k → fnsRelocChecked cfg tbl hintsOf (slicePart k i xs) = true) :
    ∀ d, d ≤ k →
      fnsRelocChecked cfg tbl hintsOf (xs.drop (sliceStart xs.length k (k - d))) = true
  | 0, _ => by
      rw [Nat.sub_zero]
      exact fnsRelocChecked_sliceEnd k hk
  | d + 1, hd => by
      have hlt : k - (d + 1) < k := by omega
      have hsucc : k - (d + 1) + 1 = k - d := by omega
      refine fnsRelocChecked_sliceStep k (k - (d + 1)) (h _ hlt) ?_
      rw [hsucc]
      exact fnsRelocChecked_sliceFrom k hk h d (by omega)

/-- Reassemble `k` balanced `slicePart k i xs` certificates into `fnsRelocChecked ... xs = true`. -/
theorem fnsRelocChecked_of_sliceParts {cfg : RelocCfg} {tbl : SigTable}
    {hintsOf : Sym → BlockHints} {xs : List Fn} (k : Nat) (hk : 0 < k)
    (h : ∀ i, i < k → fnsRelocChecked cfg tbl hintsOf (slicePart k i xs) = true) :
    fnsRelocChecked cfg tbl hintsOf xs = true := by
  have h0 := fnsRelocChecked_sliceFrom k hk h k (Nat.le_refl k)
  rw [Nat.sub_self, sliceStart_zero, List.drop_zero] at h0
  exact h0

theorem fnsRelocChecked_parts2 {cfg : RelocCfg} {tbl : SigTable}
    {hintsOf : Sym → BlockHints} {xs : List Fn}
    (h0 : fnsRelocChecked cfg tbl hintsOf (slicePart 2 0 xs) = true)
    (h1 : fnsRelocChecked cfg tbl hintsOf (slicePart 2 1 xs) = true) :
    fnsRelocChecked cfg tbl hintsOf xs = true := by
  have hs := fnsRelocChecked_sliceStep 2 0 h0
    (fnsRelocChecked_sliceStep 2 1 h1 (fnsRelocChecked_sliceEnd 2 (by decide)))
  simpa only [sliceStart_zero, List.drop_zero] using hs

theorem fnsRelocChecked_parts3 {cfg : RelocCfg} {tbl : SigTable}
    {hintsOf : Sym → BlockHints} {xs : List Fn}
    (h0 : fnsRelocChecked cfg tbl hintsOf (slicePart 3 0 xs) = true)
    (h1 : fnsRelocChecked cfg tbl hintsOf (slicePart 3 1 xs) = true)
    (h2 : fnsRelocChecked cfg tbl hintsOf (slicePart 3 2 xs) = true) :
    fnsRelocChecked cfg tbl hintsOf xs = true := by
  have hs := fnsRelocChecked_sliceStep 3 0 h0
    (fnsRelocChecked_sliceStep 3 1 h1
      (fnsRelocChecked_sliceStep 3 2 h2 (fnsRelocChecked_sliceEnd 3 (by decide))))
  simpa only [sliceStart_zero, List.drop_zero] using hs

theorem fnsRelocChecked_parts4 {cfg : RelocCfg} {tbl : SigTable}
    {hintsOf : Sym → BlockHints} {xs : List Fn}
    (h0 : fnsRelocChecked cfg tbl hintsOf (slicePart 4 0 xs) = true)
    (h1 : fnsRelocChecked cfg tbl hintsOf (slicePart 4 1 xs) = true)
    (h2 : fnsRelocChecked cfg tbl hintsOf (slicePart 4 2 xs) = true)
    (h3 : fnsRelocChecked cfg tbl hintsOf (slicePart 4 3 xs) = true) :
    fnsRelocChecked cfg tbl hintsOf xs = true := by
  have hs := fnsRelocChecked_sliceStep 4 0 h0
    (fnsRelocChecked_sliceStep 4 1 h1
      (fnsRelocChecked_sliceStep 4 2 h2
        (fnsRelocChecked_sliceStep 4 3 h3 (fnsRelocChecked_sliceEnd 4 (by decide)))))
  simpa only [sliceStart_zero, List.drop_zero] using hs

theorem fnsRelocChecked_parts5 {cfg : RelocCfg} {tbl : SigTable}
    {hintsOf : Sym → BlockHints} {xs : List Fn}
    (h0 : fnsRelocChecked cfg tbl hintsOf (slicePart 5 0 xs) = true)
    (h1 : fnsRelocChecked cfg tbl hintsOf (slicePart 5 1 xs) = true)
    (h2 : fnsRelocChecked cfg tbl hintsOf (slicePart 5 2 xs) = true)
    (h3 : fnsRelocChecked cfg tbl hintsOf (slicePart 5 3 xs) = true)
    (h4 : fnsRelocChecked cfg tbl hintsOf (slicePart 5 4 xs) = true) :
    fnsRelocChecked cfg tbl hintsOf xs = true := by
  have hs := fnsRelocChecked_sliceStep 5 0 h0
    (fnsRelocChecked_sliceStep 5 1 h1
      (fnsRelocChecked_sliceStep 5 2 h2
        (fnsRelocChecked_sliceStep 5 3 h3
          (fnsRelocChecked_sliceStep 5 4 h4 (fnsRelocChecked_sliceEnd 5 (by decide))))))
  simpa only [sliceStart_zero, List.drop_zero] using hs

theorem fnsRelocChecked_parts6 {cfg : RelocCfg} {tbl : SigTable}
    {hintsOf : Sym → BlockHints} {xs : List Fn}
    (h0 : fnsRelocChecked cfg tbl hintsOf (slicePart 6 0 xs) = true)
    (h1 : fnsRelocChecked cfg tbl hintsOf (slicePart 6 1 xs) = true)
    (h2 : fnsRelocChecked cfg tbl hintsOf (slicePart 6 2 xs) = true)
    (h3 : fnsRelocChecked cfg tbl hintsOf (slicePart 6 3 xs) = true)
    (h4 : fnsRelocChecked cfg tbl hintsOf (slicePart 6 4 xs) = true)
    (h5 : fnsRelocChecked cfg tbl hintsOf (slicePart 6 5 xs) = true) :
    fnsRelocChecked cfg tbl hintsOf xs = true := by
  have hs := fnsRelocChecked_sliceStep 6 0 h0
    (fnsRelocChecked_sliceStep 6 1 h1
      (fnsRelocChecked_sliceStep 6 2 h2
        (fnsRelocChecked_sliceStep 6 3 h3
          (fnsRelocChecked_sliceStep 6 4 h4
            (fnsRelocChecked_sliceStep 6 5 h5 (fnsRelocChecked_sliceEnd 6 (by decide)))))))
  simpa only [sliceStart_zero, List.drop_zero] using hs

/-- Every element of `xs` lies in either half of `slicePart 2`. -/
theorem mem_slicePart_2 {α : Type _} {xs : List α} {x : α} (hx : x ∈ xs) :
    x ∈ slicePart 2 0 xs ∨ x ∈ slicePart 2 1 xs := by
  have h : slicePart 2 0 xs ++ slicePart 2 1 xs = xs := by
    dsimp only [slicePart, sliceStart]
    rw [Nat.zero_mul, Nat.zero_div, List.drop_zero, Nat.sub_zero, Nat.one_mul,
        show 2 * xs.length / 2 = xs.length from Nat.mul_div_cancel_left _ (by decide)]
    have hlen : (xs.drop (xs.length / 2)).length = xs.length - xs.length / 2 := List.length_drop
    rw [← hlen, List.take_length, List.take_append_drop]
  rw [← h] at hx
  exact List.mem_append.mp hx

theorem findFnByName_mem {xs : List Fn} {name : Sym}
    (h : (xs.find? fun fn => fn.name == name).isSome = true) :
    findFnByName xs name ∈ xs := by
  dsimp only [findFnByName]
  cases hf : xs.find? (fun fn => fn.name == name) with
  | none => rw [hf] at h; cases h
  | some fn => exact List.mem_of_find?_eq_some hf

theorem findFnByName_name {xs : List Fn} {name : Sym}
    (h : (xs.find? fun fn => fn.name == name).isSome = true) :
    (findFnByName xs name).name = name := by
  dsimp only [findFnByName]
  cases hf : xs.find? (fun fn => fn.name == name) with
  | none => rw [hf] at h; cases h
  | some fn =>
      have hfn := List.find?_some (p := fun f : Fn => f.name == name) hf
      exact beq_iff_eq.mp hfn

end

end LeanQbe.T
