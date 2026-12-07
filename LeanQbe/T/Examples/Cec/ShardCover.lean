/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Ref.Aig
public import LeanQbe.T.Examples.Cec.Ref.Miter
public import LeanQbe.T.Examples.Cec.Ref.Wire
public import LeanQbe.T.Examples.Cec.Seq.Model
public import LeanQbe.T.Examples.Cec.Seq.StepMiter
public import LeanQbe.T.Examples.Cec.Seq.Aiger
public import LeanQbe.T.Examples.Cec.Seq.AigerMiter

/-!
# Verified Multi-Core CEC Compare-Point Sharding & COI-Trim Soundness (`Cec.ShardCover`)

Pure-Lean (`<= std3`, `0` C0/WP/ISA imports) algebraic compare-point sharding and COI-trim
certificate verification for multi-core CEC parallelism:
- `selectOuts` / `sliceOuts`: index- and range-based output subset selectors.
- `MiterEquiv.of_cover`, `MiterEquiv.of_index_cover`, `MiterEquiv.of_range_cover`,
  `MiterEquiv.of_mask_cover`, `MiterEquiv.of_remap_cover`, `MiterEquiv.of_trim_cover`:
  exact-`orig` and COI-remapped shard composition theorems.
- `MiterNonEquiv.of_subset`, `MiterNonEquiv.of_selectOuts`, `MiterNonEquiv.of_remap_sub`:
  early-exit counterexample lifting from any single failing shard.
- `TraceEquiv.of_shard_cover`, `TraceEquiv.of_aiger_shard_cover`,
  `TraceEquiv.of_aiger_range_cover`, `TraceEquiv.of_aiger_mask_cover`,
  `TraceEquiv.of_aiger_trim_cover`: lift sharded combinational `MiterEquiv` proofs to
  infinite-horizon sequential `TraceEquiv`.
- `checkRangeCover` (`O(k)`) and `Trie4`-backed `checkMaskCover` (`O(N log₄(N/64))` up to
  `1,048,576 = cecMaxOut` compare points) with kernel-fast soundness proofs.
- `checkTrimWitness` + `trimCoi_sound`: pure-Lean verification of untrusted COI-trimmed shards
  and `origIdx` remap tables in `O(|orig| + |sub| log₄ |sub|)` kernel reduction steps.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.ShardCover

open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq

public section

/-! ## 1. Output Subsets & `O(k)` Contiguous Range Coverage -/

/-- Select elements of `outs` at valid positions listed in `idxs`. -/
@[expose] def selectOuts {α : Type} (outs : List α) (idxs : List Nat) : List α :=
  idxs.filterMap fun j => outs[j]?

/-- Slice contiguous half-open range `[lo, hi)` from `outs`. -/
@[expose] def sliceOuts {α : Type} (outs : List α) (lo hi : Nat) : List α :=
  (outs.drop lo).take (hi - lo)

theorem getElem_mem_selectOuts {α : Type} (outs : List α) {idxs : List Nat} {j : Nat}
    (hj : j < outs.length) (hmem : j ∈ idxs) :
    outs[j]'hj ∈ selectOuts outs idxs := by
  unfold selectOuts
  exact List.mem_filterMap.mpr ⟨j, hmem, List.getElem?_eq_getElem hj⟩

theorem mem_of_mem_selectOuts {α : Type} {outs : List α} {idxs : List Nat} {x : α}
    (hx : x ∈ selectOuts outs idxs) : x ∈ outs := by
  unfold selectOuts at hx
  rcases List.mem_filterMap.mp hx with ⟨j, _, hj⟩
  exact List.mem_of_getElem? hj

theorem getElem_mem_sliceOuts {α : Type} (outs : List α) {lo hi j : Nat}
    (hlo : lo ≤ j) (hhi : j < hi) (hj : j < outs.length) :
    outs[j]'hj ∈ sliceOuts outs lo hi := by
  unfold sliceOuts
  have hlt : j - lo < ((outs.drop lo).take (hi - lo)).length := by
    rw [List.length_take, List.length_drop]
    omega
  have heq : ((outs.drop lo).take (hi - lo))[j - lo]'hlt = outs[j]'hj := by
    rw [List.getElem_take, List.getElem_drop]
    congr 1
    omega
  rw [← heq]
  exact List.getElem_mem hlt

/-- Advance the covered prefix `[0, cur)` across ordered/overlapping half-open ranges `[lo, hi)`. -/
@[expose] def checkRangeCoverAux (cur : Nat) : List (Nat × Nat) → Nat
  | [] => cur
  | (lo, hi) :: rest =>
    if lo ≤ cur then checkRangeCoverAux (max cur hi) rest else cur

/-- `O(k)` check that `ranges` cover `[0, nOut)` without gaps (overlaps permitted). -/
@[expose] def checkRangeCover (nOut : Nat) (ranges : List (Nat × Nat)) : Bool :=
  decide (nOut ≤ checkRangeCoverAux 0 ranges)

private theorem checkRangeCoverAux_sound (cur : Nat) (ranges : List (Nat × Nat))
    {j : Nat} (hlo : cur ≤ j) (hhi : j < checkRangeCoverAux cur ranges) :
    ∃ r ∈ ranges, r.1 ≤ j ∧ j < r.2 := by
  induction ranges generalizing cur with
  | nil =>
    simp only [checkRangeCoverAux] at hhi
    omega
  | cons r rest ih =>
    rcases r with ⟨lo, hi⟩
    simp only [checkRangeCoverAux] at hhi
    split at hhi
    · next hle =>
      by_cases hj : j < hi
      · exact ⟨(lo, hi), List.mem_cons_self, by omega, hj⟩
      · rcases ih (max cur hi) (by omega) hhi with ⟨r', hr', h1, h2⟩
        exact ⟨r', List.mem_cons_of_mem _ hr', h1, h2⟩
    · omega

/-- Soundness of `O(k)` `checkRangeCover`. -/
theorem checkRangeCover_sound {nOut : Nat} {ranges : List (Nat × Nat)}
    (h : checkRangeCover nOut ranges = true) :
    ∀ j < nOut, ∃ r ∈ ranges, r.1 ≤ j ∧ j < r.2 := by
  intro j hj
  unfold checkRangeCover at h
  simp only [decide_eq_true_eq] at h
  exact checkRangeCoverAux_sound 0 ranges (Nat.zero_le j) (Nat.lt_of_lt_of_le hj h)

/-! ## 2. Polymorphic Depth-Bounded 4-Way Persistent Trie (`Trie4`) -/

/-- Persistent 4-way trie for `O(log₄ N)` kernel-fast lookup and functional update. -/
inductive Trie4 (α : Type) where
  | empty
  | leaf (v : α)
  | node (c0 c1 c2 c3 : Trie4 α)
  deriving Repr, DecidableEq

/-- Look up `idx` in `t`, returning `defVal` on unpopulated branches. -/
@[expose] def Trie4.get {α : Type} (defVal : α) : Trie4 α → Nat → α
  | .empty, _ => defVal
  | .leaf v, _ => v
  | .node c0 c1 c2 c3, idx =>
    let q := idx / 4
    match idx % 4 with
    | 0 => c0.get defVal q
    | 1 => c1.get defVal q
    | 2 => c2.get defVal q
    | _ => c3.get defVal q

/-- Apply `f` at index `idx < 4 ^ d` in `t` at depth `d`, initializing empty slots to `defVal`. -/
@[expose] def Trie4.modify {α : Type} (defVal : α) (f : α → α) :
    Nat → Trie4 α → Nat → Trie4 α
  | 0, .leaf v, _ => .leaf (f v)
  | 0, _, _ => .leaf (f defVal)
  | d + 1, .empty, idx =>
    let q := idx / 4
    match idx % 4 with
    | 0 => .node (Trie4.modify defVal f d .empty q) .empty .empty .empty
    | 1 => .node .empty (Trie4.modify defVal f d .empty q) .empty .empty
    | 2 => .node .empty .empty (Trie4.modify defVal f d .empty q) .empty
    | _ => .node .empty .empty .empty (Trie4.modify defVal f d .empty q)
  | d + 1, .node c0 c1 c2 c3, idx =>
    let q := idx / 4
    match idx % 4 with
    | 0 => .node (Trie4.modify defVal f d c0 q) c1 c2 c3
    | 1 => .node c0 (Trie4.modify defVal f d c1 q) c2 c3
    | 2 => .node c0 c1 (Trie4.modify defVal f d c2 q) c3
    | _ => .node c0 c1 c2 (Trie4.modify defVal f d c3 q)
  | _, .leaf v, _ => .leaf v

/-- Set index `idx < 4 ^ d` to `v` in `t` at depth `d`. -/
@[expose] def Trie4.set {α : Type} (defVal v : α) (d : Nat) (t : Trie4 α) (idx : Nat) : Trie4 α :=
  t.modify defVal (fun _ => v) d idx

/-- Structural invariant: every `.leaf` sits at exact depth `d`, while `.empty` may sit anywhere. -/
inductive Trie4.DepthOk {α : Type} : Nat → Trie4 α → Prop where
  | empty (d : Nat) : Trie4.DepthOk d .empty
  | leaf (v : α) : Trie4.DepthOk 0 (.leaf v)
  | node {d : Nat} {c0 c1 c2 c3 : Trie4 α} :
      Trie4.DepthOk d c0 → Trie4.DepthOk d c1 → Trie4.DepthOk d c2 → Trie4.DepthOk d c3 →
      Trie4.DepthOk (d + 1) (.node c0 c1 c2 c3)

theorem Trie4.get_empty {α : Type} (defVal : α) (idx : Nat) :
    (Trie4.empty : Trie4 α).get defVal idx = defVal := rfl

theorem Trie4.depthOk_modify {α : Type} (defVal : α) (f : α → α) :
    ∀ {d : Nat} {t : Trie4 α} (_ht : t.DepthOk d) (idx : Nat),
      (t.modify defVal f d idx).DepthOk d
  | 0, .empty, _, _ => .leaf _
  | 0, .leaf _, _, _ => .leaf _
  | d + 1, .empty, _, idx => by
    unfold Trie4.modify
    dsimp only
    split
    · exact .node (depthOk_modify defVal f (.empty d) _) (.empty d) (.empty d) (.empty d)
    · exact .node (.empty d) (depthOk_modify defVal f (.empty d) _) (.empty d) (.empty d)
    · exact .node (.empty d) (.empty d) (depthOk_modify defVal f (.empty d) _) (.empty d)
    · exact .node (.empty d) (.empty d) (.empty d) (depthOk_modify defVal f (.empty d) _)
  | d + 1, .node c0 c1 c2 c3, .node h0 h1 h2 h3, idx => by
    unfold Trie4.modify
    dsimp only
    split
    · exact .node (depthOk_modify defVal f h0 _) h1 h2 h3
    · exact .node h0 (depthOk_modify defVal f h1 _) h2 h3
    · exact .node h0 h1 (depthOk_modify defVal f h2 _) h3
    · exact .node h0 h1 h2 (depthOk_modify defVal f h3 _)

private theorem mod4_cases (n : Nat) : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by
  omega

private theorem div4_lt {n d : Nat} (h : n < 4 ^ (d + 1)) : n / 4 < 4 ^ d := by
  rw [Nat.pow_succ] at h
  omega

private theorem eq_of_div4_mod4 {a b : Nat} (hd : a / 4 = b / 4) (hm : a % 4 = b % 4) : a = b := by
  omega

theorem Trie4.get_modify {α : Type} (defVal : α) (f : α → α) :
    ∀ {d : Nat} {t : Trie4 α} (_ht : t.DepthOk d) {idx key : Nat}
      (_hidx : idx < 4 ^ d) (_hkey : key < 4 ^ d),
      (t.modify defVal f d idx).get defVal key =
        if key = idx then f (t.get defVal key) else t.get defVal key
  | 0, .empty, _, idx, key, hidx, hkey => by
    have h1 : idx = 0 := by simp at hidx; omega
    have h2 : key = 0 := by simp at hkey; omega
    subst h1 h2; rfl
  | 0, .leaf v, _, idx, key, hidx, hkey => by
    have h1 : idx = 0 := by simp at hidx; omega
    have h2 : key = 0 := by simp at hkey; omega
    subst h1 h2; rfl
  | d + 1, .empty, _, idx, key, hidx, hkey => by
    have hqi : idx / 4 < 4 ^ d := div4_lt hidx
    have hqk : key / 4 < 4 ^ d := div4_lt hkey
    rcases mod4_cases idx with hi | hi | hi | hi <;>
    rcases mod4_cases key with hk | hk | hk | hk <;>
    simp only [Trie4.modify, Trie4.get, hi, hk]
    all_goals
      try (
        have hne : key ≠ idx := by omega
        simp [hne])
    all_goals
      rw [Trie4.get_modify defVal f (.empty d) hqi hqk]
      by_cases hq : key / 4 = idx / 4
      · have heq : key = idx := eq_of_div4_mod4 hq (by omega)
        simp [heq, Trie4.get]
      · have hne : key ≠ idx := fun h => hq (by rw [h])
        simp [hq, hne, Trie4.get]
  | d + 1, .node c0 c1 c2 c3, .node h0 h1 h2 h3, idx, key, hidx, hkey => by
    have hqi : idx / 4 < 4 ^ d := div4_lt hidx
    have hqk : key / 4 < 4 ^ d := div4_lt hkey
    rcases mod4_cases idx with hi | hi | hi | hi <;>
    rcases mod4_cases key with hk | hk | hk | hk <;>
    simp only [Trie4.modify, Trie4.get, hi, hk]
    all_goals
      try (
        have hne : key ≠ idx := by omega
        simp [hne])
    · rw [Trie4.get_modify defVal f h0 hqi hqk]
      by_cases hq : key / 4 = idx / 4
      · simp [eq_of_div4_mod4 hq (by omega)]
      · simp [hq, show key ≠ idx from fun h => hq (by rw [h])]
    · rw [Trie4.get_modify defVal f h1 hqi hqk]
      by_cases hq : key / 4 = idx / 4
      · simp [eq_of_div4_mod4 hq (by omega)]
      · simp [hq, show key ≠ idx from fun h => hq (by rw [h])]
    · rw [Trie4.get_modify defVal f h2 hqi hqk]
      by_cases hq : key / 4 = idx / 4
      · simp [eq_of_div4_mod4 hq (by omega)]
      · simp [hq, show key ≠ idx from fun h => hq (by rw [h])]
    · rw [Trie4.get_modify defVal f h3 hqi hqk]
      by_cases hq : key / 4 = idx / 4
      · simp [eq_of_div4_mod4 hq (by omega)]
      · simp [hq, show key ≠ idx from fun h => hq (by rw [h])]

theorem Trie4.depthOk_set {α : Type} (defVal v : α) {d : Nat} {t : Trie4 α}
    (ht : t.DepthOk d) (idx : Nat) : (t.set defVal v d idx).DepthOk d :=
  Trie4.depthOk_modify defVal (fun _ => v) ht idx

theorem Trie4.get_set {α : Type} (defVal v : α) {d : Nat} {t : Trie4 α}
    (ht : t.DepthOk d) {idx key : Nat} (hidx : idx < 4 ^ d) (hkey : key < 4 ^ d) :
    (t.set defVal v d idx).get defVal key = if key = idx then v else t.get defVal key :=
  Trie4.get_modify defVal (fun _ => v) ht hidx hkey

/-! ## 3. `O(N log₄(N/64))` `Trie4` Bitmask Coverage Checker (`checkMaskCover`) -/

/-- Depth `7` over `UInt64` leaves: `4^7 × 64 = 1,048,576 = cecMaxOut` compare points. -/
@[expose] def maskTrieDepth : Nat := 7

/-- Set bit `j` in bitmask trie `t` when `j < nOut`. -/
@[expose] def markIndex (nOut : Nat) (t : Trie4 UInt64) (j : Nat) : Trie4 UInt64 :=
  if j < nOut then
    t.modify 0 (fun w => w ||| ((1 : UInt64) <<< UInt64.ofNat (j % 64))) maskTrieDepth (j / 64)
  else
    t

/-- Mark all indices in one shard `idxs`. -/
@[expose] def markShard (nOut : Nat) (t : Trie4 UInt64) : List Nat → Trie4 UInt64
  | [] => t
  | j :: rest => markShard nOut (markIndex nOut t j) rest

/-- Mark all indices across all shards. -/
@[expose] def markShards (nOut : Nat) (t : Trie4 UInt64) : List (List Nat) → Trie4 UInt64
  | [] => t
  | idxs :: rest => markShards nOut (markShard nOut t idxs) rest

/-- Verify that every full 64-bit word `0 .. k - 1` has all 64 bits set. -/
@[expose] def checkFullWords (t : Trie4 UInt64) : Nat → Bool
  | 0 => true
  | k + 1 => (t.get 0 k == 0xFFFFFFFFFFFFFFFF) && checkFullWords t k

/-- `O(N log₄(N/64))` coverage checker for arbitrary non-contiguous / overlapping shard clusters
covering `[0, nOut)` up to `nOut ≤ cecMaxOut = 1,048,576`. -/
@[expose] def checkMaskCover (nOut : Nat) (shards : List (List Nat)) : Bool :=
  if nOut ≤ cecMaxOut then
    let t := markShards nOut .empty shards
    let fullWords := nOut / 64
    let rem := nOut % 64
    let fullOk := checkFullWords t fullWords
    if rem == 0 then fullOk
    else
      let tailMask : UInt64 := ((1 : UInt64) <<< UInt64.ofNat rem) - 1
      fullOk && ((t.get 0 fullWords &&& tailMask) == tailMask)
  else
    false

private def BitCovered (t : Trie4 UInt64) (j : Nat) : Prop :=
  (t.get 0 (j / 64)).toNat.testBit (j % 64) = true

private theorem u64_one_shl_toNat {b : Nat} (hb : b < 64) :
    ((1 : UInt64) <<< UInt64.ofNat b).toNat = 2 ^ b := by
  rw [UInt64.toNat_shiftLeft]
  have hb64 : (UInt64.ofNat b).toNat % 64 = b := by
    rw [UInt64.toNat_ofNat']
    have : b < 2 ^ 64 := Nat.lt_trans hb (by decide)
    rw [Nat.mod_eq_of_lt this, Nat.mod_eq_of_lt hb]
  rw [hb64, show (1 : UInt64).toNat = 1 from rfl, Nat.shiftLeft_eq, Nat.one_mul]
  have hlt : 2 ^ b < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hb
  exact Nat.mod_eq_of_lt hlt

private theorem u64_or_shl_testBit (w : UInt64) {b k : Nat} (hb : b < 64) :
    (w ||| ((1 : UInt64) <<< UInt64.ofNat b)).toNat.testBit k =
      (w.toNat.testBit k || decide (b = k)) := by
  rw [UInt64.toNat_or, Nat.testBit_or, u64_one_shl_toNat hb, Nat.testBit_two_pow]

private theorem u64_allOnes_testBit {k : Nat} (hk : k < 64) :
    (0xFFFFFFFFFFFFFFFF : UInt64).toNat.testBit k = true := by
  have h : (0xFFFFFFFFFFFFFFFF : UInt64).toNat = 2 ^ 64 - 1 := by decide
  rw [h, Nat.testBit_two_pow_sub_one]
  exact decide_eq_true hk

private theorem u64_tailMask_testBit {rem k : Nat} (hrem : rem < 64) (hk : k < rem) :
    (((1 : UInt64) <<< UInt64.ofNat rem) - 1 : UInt64).toNat.testBit k = true := by
  have hpos : 1 ≤ ((1 : UInt64) <<< UInt64.ofNat rem).toNat := by
    rw [u64_one_shl_toNat hrem]
    exact Nat.one_le_two_pow
  have hsub : (((1 : UInt64) <<< UInt64.ofNat rem) - 1 : UInt64).toNat = 2 ^ rem - 1 := by
    rw [UInt64.toNat_sub_of_le _ _ (by simpa [UInt64.le_iff_toNat_le] using hpos)]
    rw [u64_one_shl_toNat hrem]
    rfl
  rw [hsub, Nat.testBit_two_pow_sub_one]
  exact decide_eq_true hk

private theorem markIndex_depthOk {nOut : Nat} {t : Trie4 UInt64}
    (ht : t.DepthOk maskTrieDepth) (j : Nat) :
    (markIndex nOut t j).DepthOk maskTrieDepth := by
  unfold markIndex
  split
  · exact Trie4.depthOk_modify _ _ ht _
  · exact ht

private theorem markShard_depthOk {nOut : Nat} {t : Trie4 UInt64}
    (ht : t.DepthOk maskTrieDepth) (idxs : List Nat) :
    (markShard nOut t idxs).DepthOk maskTrieDepth := by
  induction idxs generalizing t with
  | nil => exact ht
  | cons j rest ih => exact ih (markIndex_depthOk ht j)

private theorem markShards_depthOk {nOut : Nat} {t : Trie4 UInt64}
    (ht : t.DepthOk maskTrieDepth) (shards : List (List Nat)) :
    (markShards nOut t shards).DepthOk maskTrieDepth := by
  induction shards generalizing t with
  | nil => exact ht
  | cons idxs rest ih => exact ih (markShard_depthOk ht idxs)

private theorem bitCovered_markIndex {nOut : Nat} (hmax : nOut ≤ cecMaxOut)
    {t : Trie4 UInt64} (ht : t.DepthOk maskTrieDepth) (j : Nat) {k : Nat} (hk : k < nOut)
    (hcov : BitCovered (markIndex nOut t j) k) :
    k = j ∨ BitCovered t k := by
  unfold BitCovered markIndex at hcov
  split at hcov
  · next hj =>
    have hjw : j / 64 < 4 ^ maskTrieDepth := by
      unfold cecMaxOut at hmax; unfold maskTrieDepth; omega
    have hkw : k / 64 < 4 ^ maskTrieDepth := by
      unfold cecMaxOut at hmax; unfold maskTrieDepth; omega
    rw [Trie4.get_modify 0 _ ht hjw hkw] at hcov
    split at hcov
    · next hq =>
      rw [u64_or_shl_testBit _ (Nat.mod_lt j (by decide))] at hcov
      rcases Bool.or_eq_true_iff.mp hcov with h1 | h2
      · exact Or.inr h1
      · simp only [decide_eq_true_eq] at h2
        exact Or.inl (by omega)
    · exact Or.inr hcov
  · exact Or.inr hcov

private theorem bitCovered_markShard {nOut : Nat} (hmax : nOut ≤ cecMaxOut)
    {t : Trie4 UInt64} (ht : t.DepthOk maskTrieDepth) (idxs : List Nat) {k : Nat} (hk : k < nOut)
    (hcov : BitCovered (markShard nOut t idxs) k) :
    k ∈ idxs ∨ BitCovered t k := by
  induction idxs generalizing t with
  | nil => exact Or.inr hcov
  | cons j rest ih =>
    simp only [markShard] at hcov
    rcases ih (markIndex_depthOk ht j) hcov with hmem | hcov'
    · exact Or.inl (List.mem_cons_of_mem j hmem)
    · rcases bitCovered_markIndex hmax ht j hk hcov' with rfl | hcov0
      · exact Or.inl List.mem_cons_self
      · exact Or.inr hcov0

private theorem bitCovered_markShards {nOut : Nat} (hmax : nOut ≤ cecMaxOut)
    {t : Trie4 UInt64} (ht : t.DepthOk maskTrieDepth) (shards : List (List Nat))
    {k : Nat} (hk : k < nOut) (hcov : BitCovered (markShards nOut t shards) k) :
    (∃ idxs ∈ shards, k ∈ idxs) ∨ BitCovered t k := by
  induction shards generalizing t with
  | nil => exact Or.inr hcov
  | cons idxs rest ih =>
    simp only [markShards] at hcov
    rcases ih (markShard_depthOk ht idxs) hcov with ⟨s, hs, hks⟩ | hcov'
    · exact Or.inl ⟨s, List.mem_cons_of_mem idxs hs, hks⟩
    · rcases bitCovered_markShard hmax ht idxs hk hcov' with hmem | hcov0
      · exact Or.inl ⟨idxs, List.mem_cons_self, hmem⟩
      · exact Or.inr hcov0

private theorem checkFullWords_sound {t : Trie4 UInt64} {n w : Nat}
    (h : checkFullWords t n = true) (hw : w < n) :
    t.get 0 w = 0xFFFFFFFFFFFFFFFF := by
  induction n with
  | zero => omega
  | succ m ih =>
    simp only [checkFullWords, Bool.and_eq_true, beq_iff_eq] at h
    by_cases hwm : w = m
    · subst hwm; exact h.1
    · exact ih h.2 (by omega)

/-- Soundness of `O(N log₄(N/64))` `Trie4` bitmask coverage checker `checkMaskCover`. -/
theorem checkMaskCover_sound {nOut : Nat} {shards : List (List Nat)}
    (h : checkMaskCover nOut shards = true) :
    ∀ j < nOut, ∃ idxs ∈ shards, j ∈ idxs := by
  unfold checkMaskCover at h
  split at h
  · next hmax =>
    dsimp only at h
    let t := markShards nOut .empty shards
    intro j hj
    have hbc : BitCovered t j := by
      unfold BitCovered
      by_cases hfw : j / 64 < nOut / 64
      · have hfull : checkFullWords t (nOut / 64) = true := by
          split at h
          · exact h
          · exact (Bool.and_eq_true _ _ |>.mp h).1
        rw [checkFullWords_sound hfull hfw]
        exact u64_allOnes_testBit (Nat.mod_lt j (by decide))
      · have hq : j / 64 = nOut / 64 := by omega
        have hrem_ne : (nOut % 64 == 0) = false := beq_false_of_ne (by omega)
        simp only [hrem_ne, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h
        rw [hq]
        let mask : UInt64 := ((1 : UInt64) <<< UInt64.ofNat (nOut % 64)) - 1
        have htb : mask.toNat.testBit (j % 64) = true :=
          u64_tailMask_testBit (Nat.mod_lt nOut (by decide)) (by omega)
        have hand : (t.get 0 (nOut / 64) &&& mask).toNat.testBit (j % 64) = true := by
          have hm : t.get 0 (nOut / 64) &&& mask = mask := h.2
          rw [hm]; exact htb
        rw [UInt64.toNat_and, Nat.testBit_and] at hand
        exact (Bool.and_eq_true _ _ |>.mp hand).1
    rcases bitCovered_markShards hmax (.empty maskTrieDepth) shards hj hbc with hmem | hemp
    · exact hmem
    · simp [BitCovered, Trie4.get] at hemp
  · simp at h

/-! ## 4. Pure-Lean COI-Trim Certificate Verification (`checkTrimWitness` & `trimCoi_sound`) -/

/-- Depth `13` over `Nat` leaves: `4^13 = 67,108,864 = cecMaxNodes`. -/
@[expose] def nodeTrieDepth : Nat := 13

/-- Depth `10` over `Option (UInt32 × UInt32)` leaves: `4^10 = 1,048,576 = cecMaxOut`. -/
@[expose] def outTrieDepth : Nat := 10

/-- Lift a node ID from trimmed shard `sub` back to full miter `orig` via array `origIdx`. -/
@[expose] def liftNode (A : Nat) (origIdx : Array Nat) (nd : Nat) : Nat :=
  if nd ≤ A then nd else A + 1 + origIdx.getD (nd - (A + 1)) 0

/-- Lift a literal from trimmed shard `sub` back to full miter `orig` via array `origIdx`. -/
@[expose] def liftLit (A : Nat) (origIdx : Array Nat) (l : UInt32) : UInt32 :=
  UInt32.ofNat (2 * liftNode A origIdx (l >>> 1).toNat) ^^^ (l &&& 1)

/-- Lift a node ID from trimmed shard `sub` back to `orig` via `Trie4 Nat` lookup table. -/
@[expose] def liftNodeTrie (A : Nat) (idxTrie : Trie4 Nat) (nd : Nat) : Nat :=
  if nd ≤ A then nd else A + 1 + idxTrie.get 0 (nd - (A + 1))

/-- Lift a literal from trimmed shard `sub` back to `orig` via `Trie4 Nat` lookup table. -/
@[expose] def liftLitTrie (A : Nat) (idxTrie : Trie4 Nat) (l : UInt32) : UInt32 :=
  UInt32.ofNat (2 * liftNodeTrie A idxTrie (l >>> 1).toNat) ^^^ (l &&& 1)

/-- Monotone two-pointer gate checker building `idxTrie` on the fly in
`O(|orig| + |sub| log₄ |sub|)` kernel reduction steps. -/
@[expose] def checkTrimGates (A : Nat) (origRest : List (UInt32 × UInt32)) (oPos j : Nat)
    (idxTrie : Trie4 Nat) :
    List (UInt32 × UInt32) → List Nat → Option (Trie4 Nat)
  | [], [] => some idxTrie
  | sg :: sgRest, oi :: oiRest =>
    if oPos ≤ oi then
      match origRest.drop (oi - oPos) with
      | [] => none
      | og :: origTail =>
        if (sg.1 >>> 1).toNat < A + 1 + j && (sg.2 >>> 1).toNat < A + 1 + j &&
            liftLitTrie A idxTrie sg.1 == og.1 && liftLitTrie A idxTrie sg.2 == og.2 then
          checkTrimGates A origTail (oi + 1) (j + 1)
            (idxTrie.set 0 oi nodeTrieDepth j) sgRest oiRest
        else
          none
    else
      none
  | _, _ => none

/-- Check whether `xs` is strictly increasing from lower bound `lb`. -/
@[expose] def isStrictlyInc (lb : Nat) : List Nat → Bool
  | [] => true
  | x :: rest => if lb ≤ x then isStrictlyInc (x + 1) rest else false

/-- `O(|origOuts|)` sorted two-pointer output checker for strictly increasing `outIdxs`. -/
@[expose] def checkTrimOutsSorted (A subLen : Nat) (idxTrie : Trie4 Nat)
    (origRest : List (UInt32 × UInt32)) (oPos : Nat) :
    List (UInt32 × UInt32) → List Nat → Bool
  | [], [] => true
  | q :: qs, oi :: ois =>
    if oPos ≤ oi then
      match origRest.drop (oi - oPos) with
      | [] => false
      | op :: origTail =>
        (q.1 >>> 1).toNat < subLen && (q.2 >>> 1).toNat < subLen &&
        liftLitTrie A idxTrie q.1 == op.1 && liftLitTrie A idxTrie q.2 == op.2 &&
        checkTrimOutsSorted A subLen idxTrie origTail (oi + 1) qs ois
    else
      false
  | _, _ => false

/-- Populate a `Trie4` lookup table mapping `idx ↦ some origOuts[idx]`. -/
@[expose] def buildOutTrie (idx : Nat) (t : Trie4 (Option (UInt32 × UInt32))) :
    List (UInt32 × UInt32) → Trie4 (Option (UInt32 × UInt32))
  | [] => t
  | op :: rest => buildOutTrie (idx + 1) (t.set none (some op) outTrieDepth idx) rest

/-- `O(|outIdxs| log₄ |origOuts|)` output checker supporting arbitrary unsorted `outIdxs`. -/
@[expose] def checkTrimOutsTrie (A subLen nOrigOut : Nat) (idxTrie : Trie4 Nat)
    (outTrie : Trie4 (Option (UInt32 × UInt32))) :
    List (UInt32 × UInt32) → List Nat → Bool
  | [], [] => true
  | q :: qs, oi :: ois =>
    if oi < nOrigOut then
      match outTrie.get none oi with
      | none => false
      | some op =>
        (q.1 >>> 1).toNat < subLen && (q.2 >>> 1).toNat < subLen &&
        liftLitTrie A idxTrie q.1 == op.1 && liftLitTrie A idxTrie q.2 == op.2 &&
        checkTrimOutsTrie A subLen nOrigOut idxTrie outTrie qs ois
    else
      false
  | _, _ => false

/-- Decidable pure-Lean COI-trim certificate checker (never trusts external trimmers):
verifies `sub.orig.A == orig.A`, `orig` node-count bound, topological well-formedness of `sub`,
lifted gate agreement along `origIdx`, and lifted output agreement along `outIdxs`. -/
@[expose] def checkTrimWitness (orig : Aig) (origOuts : List (UInt32 × UInt32))
    (sub : CecProb) (origIdx outIdxs : List Nat) : Bool :=
  if sub.orig.A == orig.A && orig.A + 1 + orig.nodes.size < cecMaxNodes then
    match checkTrimGates orig.A orig.nodes.toList 0 0 .empty sub.orig.nodes.toList origIdx with
    | none => false
    | some idxTrie =>
      let subLen := orig.A + 1 + sub.orig.nodes.size
      if isStrictlyInc 0 outIdxs then
        checkTrimOutsSorted orig.A subLen idxTrie origOuts 0 sub.outs outIdxs
      else if origOuts.length ≤ cecMaxOut then
        let outTrie := buildOutTrie 0 .empty origOuts
        checkTrimOutsTrie orig.A subLen origOuts.length idxTrie outTrie sub.outs outIdxs
      else
        false
  else
    false

private theorem drop_eq_cons_iff {α : Type} (xs : List α) {k : Nat} {y : α} {ys : List α}
    (h : xs.drop k = y :: ys) :
    ∃ hk : k < xs.length, xs[k]'hk = y ∧ ys = xs.drop (k + 1) := by
  have hlt : k < xs.length :=
    match Nat.lt_or_ge k xs.length with
    | Or.inl hlt => hlt
    | Or.inr hge => by
      have hnil : xs.drop k = [] := List.drop_eq_nil_of_le hge
      rw [hnil] at h
      cases h
  have hcons := List.drop_eq_getElem_cons hlt
  rw [h] at hcons
  injection hcons with h1 h2
  exact ⟨hlt, h1.symm, h2⟩

private theorem liftNodeTrie_set_lt (A : Nat) {t : Trie4 Nat} (ht : t.DepthOk nodeTrieDepth)
    {oi j nd : Nat} (hj : j < 4 ^ nodeTrieDepth) (hnd : nd < A + 1 + j) :
    liftNodeTrie A (t.set 0 oi nodeTrieDepth j) nd = liftNodeTrie A t nd := by
  unfold liftNodeTrie
  split
  · rfl
  · have hlt : nd - (A + 1) < j := by omega
    rw [Trie4.get_set 0 oi ht hj (Nat.lt_trans hlt hj)]
    simp [Nat.ne_of_lt hlt]

private theorem liftLitTrie_set_lt (A : Nat) {t : Trie4 Nat} (ht : t.DepthOk nodeTrieDepth)
    {oi j : Nat} {l : UInt32} (hj : j < 4 ^ nodeTrieDepth) (hl : (l >>> 1).toNat < A + 1 + j) :
    liftLitTrie A (t.set 0 oi nodeTrieDepth j) l = liftLitTrie A t l := by
  unfold liftLitTrie
  rw [liftNodeTrie_set_lt A ht hj hl]

private theorem checkTrimGates_inv {orig : Aig} (hmax : orig.A + 1 + orig.nodes.size < cecMaxNodes)
    (subNodes : List (UInt32 × UInt32)) :
    ∀ (subRest : List (UInt32 × UInt32)) (idxRest : List Nat) (oPos j : Nat)
      (t res : Trie4 Nat),
      oPos ≤ orig.nodes.size →
      j ≤ oPos →
      j ≤ subNodes.length →
      subRest = subNodes.drop j →
      t.DepthOk nodeTrieDepth →
      (∀ r (_hr : r < j), t.get 0 r < orig.nodes.size) →
      (∀ r (_hr : r < j) (hrs : r < subNodes.length),
        (subNodes[r].1 >>> 1).toNat < orig.A + 1 + r ∧
        (subNodes[r].2 >>> 1).toNat < orig.A + 1 + r ∧
        liftLitTrie orig.A t subNodes[r].1 = orig.nodes.toList[t.get 0 r]!.1 ∧
        liftLitTrie orig.A t subNodes[r].2 = orig.nodes.toList[t.get 0 r]!.2) →
      checkTrimGates orig.A (orig.nodes.toList.drop oPos) oPos j t subRest idxRest = some res →
      j + subRest.length = subNodes.length ∧
      res.DepthOk nodeTrieDepth ∧
      (∀ r (_hr : r < subNodes.length), res.get 0 r < orig.nodes.size) ∧
      (∀ r (hr : r < subNodes.length),
        (subNodes[r].1 >>> 1).toNat < orig.A + 1 + r ∧
        (subNodes[r].2 >>> 1).toNat < orig.A + 1 + r ∧
        liftLitTrie orig.A res subNodes[r].1 = orig.nodes.toList[res.get 0 r]!.1 ∧
        liftLitTrie orig.A res subNodes[r].2 = orig.nodes.toList[res.get 0 r]!.2) := by
  intro subRest
  induction subRest with
  | nil =>
    intro idxRest oPos j t res _ _ hjsub hdrop ht hbd hgates hchk
    cases idxRest with
    | cons _ _ => simp [checkTrimGates] at hchk
    | nil =>
      simp only [checkTrimGates, Option.some.injEq] at hchk
      subst hchk
      have hjge : subNodes.length ≤ j := List.drop_eq_nil_iff.mp hdrop.symm
      have hj_eq : j = subNodes.length := by omega
      refine ⟨by simp [hj_eq], ht, fun r hr => hbd r (by omega), fun r hr => hgates r (by omega) hr⟩
  | cons sg sgRest ih =>
    intro idxRest oPos j t res hoPos hjle hjsub hdrop ht hbd hgates hchk
    cases idxRest with
    | nil => simp [checkTrimGates] at hchk
    | cons oi oiRest =>
      unfold checkTrimGates at hchk
      split at hchk
      · next hle =>
        rw [List.drop_drop] at hchk
        have hsum : oPos + (oi - oPos) = oi := by omega
        rw [hsum] at hchk
        cases hdo : orig.nodes.toList.drop oi with
        | nil => simp only [hdo] at hchk; simp at hchk
        | cons og origTail =>
          simp only [hdo] at hchk
          obtain ⟨hoi_lt, hog_eq, htail_eq⟩ := drop_eq_cons_iff orig.nodes.toList hdo
          have hoi_sz : oi < orig.nodes.size := by simpa using hoi_lt
          split at hchk
          · next hcond =>
            simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
            obtain ⟨⟨⟨h1, h2⟩, hl1⟩, hl2⟩ := hcond
            obtain ⟨hj_lt, hsg_eq, hrest_eq⟩ := drop_eq_cons_iff subNodes hdrop.symm
            have hj4 : j < 4 ^ nodeTrieDepth := by
              unfold cecMaxNodes at hmax; unfold nodeTrieDepth; omega
            let t' := t.set 0 oi nodeTrieDepth j
            have ht' : t'.DepthOk nodeTrieDepth := Trie4.depthOk_set 0 oi ht j
            have hbd' : ∀ r < j + 1, t'.get 0 r < orig.nodes.size := by
              intro r hr
              have hr4 : r < 4 ^ nodeTrieDepth := by omega
              dsimp only [t']
              rw [Trie4.get_set 0 oi ht hj4 hr4]
              by_cases hrj : r = j
              · simp [hrj, hoi_sz]
              · simp [hrj]; exact hbd r (by omega)
            have hgates' : ∀ r (hr : r < j + 1) (hrs : r < subNodes.length),
                (subNodes[r].1 >>> 1).toNat < orig.A + 1 + r ∧
                (subNodes[r].2 >>> 1).toNat < orig.A + 1 + r ∧
                liftLitTrie orig.A t' subNodes[r].1 = orig.nodes.toList[t'.get 0 r]!.1 ∧
                liftLitTrie orig.A t' subNodes[r].2 = orig.nodes.toList[t'.get 0 r]!.2 := by
              intro r hr hrs
              have hr4 : r < 4 ^ nodeTrieDepth := by omega
              dsimp only [t']
              rw [Trie4.get_set 0 oi ht hj4 hr4]
              by_cases hrj : r = j
              · subst hrj
                simp only [↓reduceIte, hsg_eq]
                have hget : orig.nodes.toList[oi]! = og := by
                  rw [← hog_eq, getElem!_pos orig.nodes.toList oi hoi_lt]
                rw [hget, liftLitTrie_set_lt orig.A ht hj4 h1, liftLitTrie_set_lt orig.A ht hj4 h2]
                exact ⟨h1, h2, hl1, hl2⟩
              · simp only [hrj, ↓reduceIte]
                obtain ⟨g1, g2, gl1, gl2⟩ := hgates r (by omega) hrs
                rw [liftLitTrie_set_lt orig.A ht hj4 (by omega),
                    liftLitTrie_set_lt orig.A ht hj4 (by omega)]
                exact ⟨g1, g2, gl1, gl2⟩
            rw [htail_eq] at hchk
            obtain ⟨hlen, hres_ok, hres_bd, hres_g⟩ :=
              ih oiRest (oi + 1) (j + 1) t' res (by omega) (by omega) (by omega) hrest_eq ht' hbd'
                hgates' hchk
            exact ⟨by simp only [List.length_cons]; omega, hres_ok, hres_bd, hres_g⟩
          · simp at hchk
      · simp at hchk

private theorem checkTrimOutsSorted_sound (A subLen : Nat) (idxTrie : Trie4 Nat)
    (origOuts : List (UInt32 × UInt32)) :
    ∀ (oPos : Nat) (subOuts : List (UInt32 × UInt32)) (outIdxs : List Nat),
      checkTrimOutsSorted A subLen idxTrie (origOuts.drop oPos) oPos subOuts outIdxs = true →
      subOuts.length = outIdxs.length ∧
      ∀ k (hk : k < outIdxs.length) (hks : k < subOuts.length),
        ∃ hok : outIdxs[k]'hk < origOuts.length,
          let q := subOuts[k]'hks
          (q.1 >>> 1).toNat < subLen ∧ (q.2 >>> 1).toNat < subLen ∧
          liftLitTrie A idxTrie q.1 = (origOuts[outIdxs[k]'hk]'hok).1 ∧
          liftLitTrie A idxTrie q.2 = (origOuts[outIdxs[k]'hk]'hok).2 := by
  intro oPos subOuts
  induction subOuts generalizing oPos with
  | nil =>
    intro outIdxs h
    cases outIdxs with
    | nil => exact ⟨rfl, fun _ hk => absurd hk (by simp)⟩
    | cons _ _ => simp [checkTrimOutsSorted] at h
  | cons q qs ih =>
    intro outIdxs h
    cases outIdxs with
    | nil => simp [checkTrimOutsSorted] at h
    | cons oi ois =>
      unfold checkTrimOutsSorted at h
      split at h
      · next hle =>
        rw [List.drop_drop, show oPos + (oi - oPos) = oi from by omega] at h
        cases hdo : origOuts.drop oi with
        | nil => simp only [hdo] at h; simp at h
        | cons op origTail =>
          simp only [hdo] at h
          obtain ⟨hoi, hop, htail⟩ := drop_eq_cons_iff origOuts hdo
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
          obtain ⟨⟨⟨⟨h1, h2⟩, hl1⟩, hl2⟩, hrest⟩ := h
          rw [htail] at hrest
          obtain ⟨hlen, hrec⟩ := ih (oi + 1) ois hrest
          refine ⟨by simp [hlen], fun k hk hks => ?_⟩
          cases k with
          | zero =>
            refine ⟨hoi, h1, h2, ?_, ?_⟩
            · simpa [hop] using hl1
            · simpa [hop] using hl2
          | succ k' =>
            simpa using hrec k' (by simpa using hk) (by simpa using hks)
      · simp at h

private theorem buildOutTrie_spec (origOuts : List (UInt32 × UInt32))
    (hmax : origOuts.length ≤ cecMaxOut) :
    ∀ (idx : Nat) (t : Trie4 (Option (UInt32 × UInt32))) (rest : List (UInt32 × UInt32)),
      rest = origOuts.drop idx →
      t.DepthOk outTrieDepth →
      (∀ k (_hk : k < idx), t.get none k = origOuts[k]?) →
      (buildOutTrie idx t rest).DepthOk outTrieDepth ∧
      ∀ k (hk : k < origOuts.length),
        (buildOutTrie idx t rest).get none k = some (origOuts[k]'hk) := by
  intro idx t rest
  induction rest generalizing idx t with
  | nil =>
    intro hdrop ht hprev
    have hle : origOuts.length ≤ idx := List.drop_eq_nil_iff.mp hdrop.symm
    refine ⟨ht, fun k hk => ?_⟩
    simp only [buildOutTrie]
    rw [hprev k (by omega), List.getElem?_eq_getElem hk]
  | cons op rest ih =>
    intro hdrop ht hprev
    obtain ⟨hidx, hop, htail⟩ := drop_eq_cons_iff origOuts hdrop.symm
    have hidx4 : idx < 4 ^ outTrieDepth := by
      unfold cecMaxOut at hmax; unfold outTrieDepth; omega
    let t' := t.set none (some op) outTrieDepth idx
    have ht' : t'.DepthOk outTrieDepth := Trie4.depthOk_set none (some op) ht idx
    have hprev' : ∀ k < idx + 1, t'.get none k = origOuts[k]? := by
      intro k hk
      have hk4 : k < 4 ^ outTrieDepth := by omega
      dsimp only [t']
      rw [Trie4.get_set none (some op) ht hidx4 hk4]
      by_cases hki : k = idx
      · subst hki; simp [List.getElem?_eq_getElem hidx, hop]
      · simp [hki]; exact hprev k (by omega)
    exact ih (idx + 1) t' htail ht' hprev'

private theorem checkTrimOutsTrie_sound (A subLen : Nat) (idxTrie : Trie4 Nat)
    (origOuts : List (UInt32 × UInt32)) (outTrie : Trie4 (Option (UInt32 × UInt32)))
    (htrie : ∀ k (hk : k < origOuts.length), outTrie.get none k = some (origOuts[k]'hk)) :
    ∀ (subOuts : List (UInt32 × UInt32)) (outIdxs : List Nat),
      checkTrimOutsTrie A subLen origOuts.length idxTrie outTrie subOuts outIdxs = true →
      subOuts.length = outIdxs.length ∧
      ∀ k (hk : k < outIdxs.length) (hks : k < subOuts.length),
        ∃ hok : outIdxs[k]'hk < origOuts.length,
          let q := subOuts[k]'hks
          (q.1 >>> 1).toNat < subLen ∧ (q.2 >>> 1).toNat < subLen ∧
          liftLitTrie A idxTrie q.1 = (origOuts[outIdxs[k]'hk]'hok).1 ∧
          liftLitTrie A idxTrie q.2 = (origOuts[outIdxs[k]'hk]'hok).2 := by
  intro subOuts
  induction subOuts with
  | nil =>
    intro outIdxs h
    cases outIdxs with
    | nil => exact ⟨rfl, fun _ hk => absurd hk (by simp)⟩
    | cons _ _ => simp [checkTrimOutsTrie] at h
  | cons q qs ih =>
    intro outIdxs h
    cases outIdxs with
    | nil => simp [checkTrimOutsTrie] at h
    | cons oi ois =>
      unfold checkTrimOutsTrie at h
      split at h
      · next hoi =>
        rw [htrie oi hoi] at h
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
        obtain ⟨⟨⟨⟨h1, h2⟩, hl1⟩, hl2⟩, hrest⟩ := h
        obtain ⟨hlen, hrec⟩ := ih ois hrest
        refine ⟨by simp [hlen], fun k hk hks => ?_⟩
        cases k with
        | zero => exact ⟨hoi, h1, h2, hl1, hl2⟩
        | succ k' => simpa using hrec k' (by simpa using hk) (by simpa using hks)
      · simp at h

private theorem evalLit_liftLitTrie {orig sub : Aig} {idxTrie : Trie4 Nat} {ρ : Nat → Bool}
    (hmax : orig.A + 1 + orig.nodes.size < cecMaxNodes)
    (hbd : ∀ r < sub.nodes.size, idxTrie.get 0 r < orig.nodes.size)
    (heval : ∀ nd < orig.A + 1 + sub.nodes.size,
      sub.evalNode ρ nd = orig.evalNode ρ (liftNodeTrie orig.A idxTrie nd))
    {l : UInt32} (hl : (l >>> 1).toNat < orig.A + 1 + sub.nodes.size) :
    orig.evalLit ρ (liftLitTrie orig.A idxTrie l) = sub.evalLit ρ l := by
  have hln_lt : liftNodeTrie orig.A idxTrie (l >>> 1).toNat < orig.A + 1 + orig.nodes.size := by
    unfold liftNodeTrie
    split
    · omega
    · have := hbd ((l >>> 1).toNat - (orig.A + 1)) (by omega); omega
  have h2lt : 2 * liftNodeTrie orig.A idxTrie (l >>> 1).toNat < 2 ^ 32 := by
    unfold cecMaxNodes at hmax; omega
  unfold liftLitTrie Aig.evalLit
  rw [u32_xor_and1_lsr1, u32_xor_and1_and1,
      u32_ofNat_two_mul_lsr1 h2lt, u32_ofNat_two_mul_and1 h2lt, ← heval _ hl]
  simp

/-- Pure-Lean soundness of COI-trim certificate `checkTrimWitness` (`<= std3`):
for any well-formed `orig : Aig`, a passing certificate guarantees `sub.orig.Wf` and exact
semantic agreement of every trimmed shard output with its corresponding `origOuts[outIdxs[k]]`. -/
theorem trimCoi_sound {orig : Aig} (hOrigWf : orig.Wf) {origOuts : List (UInt32 × UInt32)}
    {sub : CecProb} {origIdx outIdxs : List Nat}
    (hchk : checkTrimWitness orig origOuts sub origIdx outIdxs = true) :
    sub.orig.Wf ∧
    ∀ k (hk : k < outIdxs.length),
      outIdxs[k]'hk < origOuts.length ∧
      ∃ q ∈ sub.outs, ∀ ρ : Nat → Bool,
        sub.orig.evalLit ρ q.1 = orig.evalLit ρ (origOuts.getD (outIdxs[k]'hk) (0, 0)).1 ∧
        sub.orig.evalLit ρ q.2 = orig.evalLit ρ (origOuts.getD (outIdxs[k]'hk) (0, 0)).2 := by
  unfold checkTrimWitness at hchk
  split at hchk
  · next hhdr =>
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hhdr
    obtain ⟨hA, hmax⟩ := hhdr
    cases hg : checkTrimGates orig.A orig.nodes.toList 0 0 .empty sub.orig.nodes.toList origIdx with
    | none => simp only [hg] at hchk; simp at hchk
    | some idxTrie =>
      simp only [hg] at hchk
      have hg0 : checkTrimGates orig.A (orig.nodes.toList.drop 0) 0 0 .empty
          sub.orig.nodes.toList origIdx = some idxTrie := hg
      obtain ⟨_, _, hbd_list, hgates⟩ :=
        checkTrimGates_inv hmax sub.orig.nodes.toList sub.orig.nodes.toList origIdx 0 0 .empty
          idxTrie (Nat.zero_le _) (Nat.le_refl _) (Nat.zero_le _) (by simp) (.empty nodeTrieDepth)
          (fun _ hr => absurd hr (by omega)) (fun _ hr _ => absurd hr (by omega)) hg0
      have hbd : ∀ r < sub.orig.nodes.size, idxTrie.get 0 r < orig.nodes.size := fun r hr =>
        hbd_list r (by simpa using hr)
      have hSubWf : sub.orig.Wf := by
        intro r hr
        have hgr := hgates r (by simpa using hr)
        rw [hA]
        exact ⟨by simpa using hgr.1, by simpa using hgr.2.1⟩
      have heval : ∀ (ρ : Nat → Bool) (nd : Nat), nd < orig.A + 1 + sub.orig.nodes.size →
          sub.orig.evalNode ρ nd = orig.evalNode ρ (liftNodeTrie orig.A idxTrie nd) := by
        intro ρ nd
        induction nd using Nat.strongRecOn with
        | ind nd ih =>
          intro hnd
          by_cases h0 : nd = 0
          · subst h0
            simp [liftNodeTrie, Aig.evalNode_zero]
          · by_cases ha : nd ≤ orig.A
            · simp only [liftNodeTrie, ha, ↓reduceIte]
              rw [Aig.evalNode_atom sub.orig ρ (by omega) (by omega),
                  Aig.evalNode_atom orig ρ (by omega) ha]
            · let r := nd - (orig.A + 1)
              have hr : r < sub.orig.nodes.size := by omega
              have hnd_eq : nd = sub.orig.A + 1 + r := by omega
              have hoi : idxTrie.get 0 r < orig.nodes.size := hbd r hr
              have hln : liftNodeTrie orig.A idxTrie nd = orig.A + 1 + idxTrie.get 0 r := by
                unfold liftNodeTrie
                simp only [ha, ↓reduceIte]
                rfl
              rw [hln, hnd_eq, Aig.evalNode_gate hSubWf ρ hr, Aig.evalNode_gate hOrigWf ρ hoi]
              have hgr := hgates r (by simpa using hr)
              have hg1 : (sub.orig.nodes[r].1 >>> 1).toNat < orig.A + 1 + r := by simpa using hgr.1
              have hg2 : (sub.orig.nodes[r].2 >>> 1).toNat < orig.A + 1 + r := by
                simpa using hgr.2.1
              have hl1 : liftLitTrie orig.A idxTrie sub.orig.nodes[r].1 =
                  orig.nodes[idxTrie.get 0 r].1 := by
                have := hgr.2.2.1
                rw [getElem!_pos orig.nodes.toList (idxTrie.get 0 r) (by simpa using hoi)] at this
                simpa using this
              have hl2 : liftLitTrie orig.A idxTrie sub.orig.nodes[r].2 =
                  orig.nodes[idxTrie.get 0 r].2 := by
                have := hgr.2.2.2
                rw [getElem!_pos orig.nodes.toList (idxTrie.get 0 r) (by simpa using hoi)] at this
                simpa using this
              have hev_lt : ∀ m < orig.A + 1 + r,
                  sub.orig.evalNode ρ m = orig.evalNode ρ (liftNodeTrie orig.A idxTrie m) :=
                fun m hm => ih m (by omega) (by omega)
              have hlit_lt : ∀ l : UInt32, (l >>> 1).toNat < orig.A + 1 + r →
                  sub.orig.evalLit ρ l = orig.evalLit ρ (liftLitTrie orig.A idxTrie l) := by
                intro l hl
                have hln_lt : liftNodeTrie orig.A idxTrie (l >>> 1).toNat <
                    orig.A + 1 + orig.nodes.size := by
                  unfold liftNodeTrie
                  split
                  · omega
                  · have := hbd ((l >>> 1).toNat - (orig.A + 1)) (by omega); omega
                have h2lt : 2 * liftNodeTrie orig.A idxTrie (l >>> 1).toNat < 2 ^ 32 := by
                  unfold cecMaxNodes at hmax; omega
                unfold liftLitTrie Aig.evalLit
                rw [u32_xor_and1_lsr1, u32_xor_and1_and1,
                    u32_ofNat_two_mul_lsr1 h2lt, u32_ofNat_two_mul_and1 h2lt, hev_lt _ hl]
                simp
              rw [hlit_lt _ hg1, hlit_lt _ hg2, hl1, hl2]
      have houts : sub.outs.length = outIdxs.length ∧
          ∀ k (hk : k < outIdxs.length) (hks : k < sub.outs.length),
            ∃ hok : outIdxs[k]'hk < origOuts.length,
              let q := sub.outs[k]'hks
              (q.1 >>> 1).toNat < orig.A + 1 + sub.orig.nodes.size ∧
              (q.2 >>> 1).toNat < orig.A + 1 + sub.orig.nodes.size ∧
              liftLitTrie orig.A idxTrie q.1 = (origOuts[outIdxs[k]'hk]'hok).1 ∧
              liftLitTrie orig.A idxTrie q.2 = (origOuts[outIdxs[k]'hk]'hok).2 := by
        split at hchk
        · exact checkTrimOutsSorted_sound orig.A (orig.A + 1 + sub.orig.nodes.size)
            idxTrie origOuts 0 sub.outs outIdxs hchk
        · split at hchk
          · next hmaxOut =>
            have hbt := (buildOutTrie_spec origOuts hmaxOut 0 .empty origOuts (by simp)
              (.empty outTrieDepth) (fun _ hk => absurd hk (by omega))).2
            exact checkTrimOutsTrie_sound orig.A (orig.A + 1 + sub.orig.nodes.size)
              idxTrie origOuts (buildOutTrie 0 .empty origOuts) hbt sub.outs outIdxs hchk
          · simp at hchk
      refine ⟨hSubWf, fun k hk => ?_⟩
      have hk_sub : k < sub.outs.length := by rw [houts.1]; exact hk
      obtain ⟨hok, hq1, hq2, hl1, hl2⟩ := houts.2 k hk hk_sub
      refine ⟨hok, sub.outs[k]'hk_sub, List.getElem_mem hk_sub, fun ρ => ?_⟩
      have hgetD : origOuts.getD (outIdxs[k]'hk) (0, 0) = origOuts[outIdxs[k]'hk]'hok := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hok]
      rw [hgetD]
      have e1 := evalLit_liftLitTrie hmax hbd (heval ρ) hq1
      have e2 := evalLit_liftLitTrie hmax hbd (heval ρ) hq2
      rw [hl1] at e1
      rw [hl2] at e2
      exact ⟨e1.symm, e2.symm⟩
  · simp at hchk

end

end LeanQbe.T.Examples.Cec.ShardCover

/-! ## 5. Combinational `MiterEquiv` & `MiterNonEquiv` Shard Composition -/

namespace LeanQbe.T.Examples.Cec.Ref

open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.ShardCover

public section

/-- Exact-`orig` cover composition: if `shards` share `m.orig`, cover every pair in `m.outs`,
and each shard satisfies `MiterEquiv`, then `MiterEquiv m` holds. -/
theorem MiterEquiv.of_cover (m : CecMiter) (shards : List CecMiter)
    (hsame : ∀ s ∈ shards, s.orig = m.orig)
    (hcov : ∀ p ∈ m.outs, ∃ s ∈ shards, p ∈ s.outs)
    (hshards : ∀ s ∈ shards, MiterEquiv s) :
    MiterEquiv m :=
  shard_equiv_of_all_outputs m shards hsame hcov hshards

/-- Index-subset cover composition for arbitrary (non-contiguous / overlapping) shards sharing
`m.orig`. -/
theorem MiterEquiv.of_index_cover (m : CecMiter) (shardIdxs : List (List Nat))
    (hcov : ∀ j < m.outs.length, ∃ idxs ∈ shardIdxs, j ∈ idxs)
    (hshards : ∀ idxs ∈ shardIdxs, MiterEquiv ⟨m.orig, selectOuts m.outs idxs⟩) :
    MiterEquiv m := by
  intro ρ p hp
  rcases List.mem_iff_getElem.mp hp with ⟨j, hj, rfl⟩
  rcases hcov j hj with ⟨idxs, hidxs, hjmem⟩
  exact hshards idxs hidxs ρ (m.outs[j]'hj) (getElem_mem_selectOuts m.outs hj hjmem)

/-- `O(k)` contiguous range-cover composition using `checkRangeCover` and `sliceOuts`. -/
theorem MiterEquiv.of_range_cover (m : CecMiter) (ranges : List (Nat × Nat))
    (hcov : checkRangeCover m.outs.length ranges = true)
    (hshards : ∀ r ∈ ranges, MiterEquiv ⟨m.orig, sliceOuts m.outs r.1 r.2⟩) :
    MiterEquiv m := by
  intro ρ p hp
  rcases List.mem_iff_getElem.mp hp with ⟨j, hj, rfl⟩
  rcases checkRangeCover_sound hcov j hj with ⟨r, hr, hlo, hhi⟩
  exact hshards r hr ρ (m.outs[j]'hj) (getElem_mem_sliceOuts m.outs hlo hhi hj)

/-- `O(N log₄(N/64))` bitmask cover composition using `checkMaskCover` and `selectOuts`. -/
theorem MiterEquiv.of_mask_cover (m : CecMiter) (shardIdxs : List (List Nat))
    (hcov : checkMaskCover m.outs.length shardIdxs = true)
    (hshards : ∀ idxs ∈ shardIdxs, MiterEquiv ⟨m.orig, selectOuts m.outs idxs⟩) :
    MiterEquiv m :=
  MiterEquiv.of_index_cover m shardIdxs (checkMaskCover_sound hcov) hshards

/-- General remapped-shard cover composition (supports COI-trimmed and gate-renumbered shards
whose output literals `q ∈ s.outs` differ numerically from `p ∈ m.outs`). -/
theorem MiterEquiv.of_remap_cover (m : CecMiter) (shards : List CecMiter)
    (hcov : ∀ p ∈ m.outs, ∃ s ∈ shards, ∃ q ∈ s.outs,
      ∀ ρ : Nat → Bool, s.orig.evalLit ρ q.1 = m.orig.evalLit ρ p.1 ∧
                        s.orig.evalLit ρ q.2 = m.orig.evalLit ρ p.2)
    (hshards : ∀ s ∈ shards, MiterEquiv s) :
    MiterEquiv m := by
  intro ρ p hp
  rcases hcov p hp with ⟨s, hs, q, hqs, hagree⟩
  have heq := hshards s hs ρ q hqs
  have hag := hagree ρ
  rw [← hag.1, ← hag.2]
  exact heq

/-- End-to-end COI-trimmed shard composition: combines `checkMaskCover` + `checkTrimWitness` +
`trimCoi_sound` + `MiterEquiv.of_remap_cover` to lift `k` trimmed shards to full `MiterEquiv m`. -/
theorem MiterEquiv.of_trim_cover (m : CecMiter) (hOrigWf : m.orig.Wf)
    (shards : List (CecProb × List Nat × List Nat))
    (hcov : checkMaskCover m.outs.length (shards.map fun s => s.2.2) = true)
    (htrim : ∀ s ∈ shards, checkTrimWitness m.orig m.outs s.1 s.2.1 s.2.2 = true)
    (hshards : ∀ s ∈ shards, MiterEquiv s.1.toMiter) :
    MiterEquiv m := by
  refine MiterEquiv.of_remap_cover m (shards.map fun s => s.1.toMiter) ?_ ?_
  · intro p hp
    rcases List.mem_iff_getElem.mp hp with ⟨j, hj, rfl⟩
    rcases checkMaskCover_sound hcov j hj with ⟨outIdxs, houtMem, hjMem⟩
    rcases List.mem_map.mp houtMem with ⟨s, hs, rfl⟩
    rcases List.mem_iff_getElem.mp hjMem with ⟨k, hk, hjk⟩
    have hts := (trimCoi_sound hOrigWf (htrim s hs)).2 k hk
    rcases hts.2 with ⟨q, hq, hagree⟩
    refine ⟨s.1.toMiter, List.mem_map.mpr ⟨s, hs, rfl⟩, q, hq, fun ρ => ?_⟩
    have hag := hagree ρ
    have hgetD : m.outs.getD (s.2.2[k]'hk) (0, 0) = m.outs[j]'hj := by
      simp [hjk, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    rw [hgetD] at hag
    exact hag
  · intro sm hsm
    rcases List.mem_map.mp hsm with ⟨s, hs, rfl⟩
    exact hshards s hs

/-- Early-exit counterexample lifting from any single exact-`orig` subset shard. -/
theorem MiterNonEquiv.of_subset {m s : CecMiter}
    (hsame : s.orig = m.orig)
    (hsub : ∀ p ∈ s.outs, p ∈ m.outs)
    (hneq : MiterNonEquiv s) :
    MiterNonEquiv m := by
  rcases hneq with ⟨ρ, p, hp, hne⟩
  rw [hsame] at hne
  exact ⟨ρ, p, hsub p hp, hne⟩

/-- Early-exit counterexample lifting from an index-selected shard `selectOuts m.outs idxs`. -/
theorem MiterNonEquiv.of_selectOuts {m : CecMiter} {idxs : List Nat}
    (hneq : MiterNonEquiv ⟨m.orig, selectOuts m.outs idxs⟩) :
    MiterNonEquiv m :=
  MiterNonEquiv.of_subset (m := m) (s := ⟨m.orig, selectOuts m.outs idxs⟩) rfl
    (fun _ hp => mem_of_mem_selectOuts hp) hneq

/-- Early-exit counterexample lifting from any remapped / COI-trimmed failing shard. -/
theorem MiterNonEquiv.of_remap_sub {m s : CecMiter}
    (hsub : ∀ q ∈ s.outs, ∃ p ∈ m.outs,
      ∀ ρ : Nat → Bool, s.orig.evalLit ρ q.1 = m.orig.evalLit ρ p.1 ∧
                        s.orig.evalLit ρ q.2 = m.orig.evalLit ρ p.2)
    (hneq : MiterNonEquiv s) :
    MiterNonEquiv m := by
  rcases hneq with ⟨ρ, q, hq, hne⟩
  rcases hsub q hq with ⟨p, hp, hagree⟩
  have hag := hagree ρ
  rw [hag.1, hag.2] at hne
  exact ⟨ρ, p, hp, hne⟩

end

end LeanQbe.T.Examples.Cec.Ref

/-! ## 6. Infinite-Horizon Sequential `TraceEquiv` Shard Composition -/

namespace LeanQbe.T.Examples.Cec.Seq

open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.ShardCover

public section

/-- Lift any remapped combinational shard cover of an `AigStepMiter` directly to infinite-horizon
cycle-for-cycle sequential `TraceEquiv`. -/
theorem TraceEquiv.of_shard_cover {gold impl : SeqCircuit}
    {hIn : impl.nIn = gold.nIn} {hOut : impl.nOut = gold.nOut}
    (rc : RegCorr gold.nReg impl.nReg)
    (Inv : Bits gold.nReg → Bits impl.nReg → Prop)
    {m : CecMiter} (haig : AigStepMiter gold impl hIn hOut rc Inv m)
    (shards : List CecMiter)
    (hcov : ∀ p ∈ m.outs, ∃ s ∈ shards, ∃ q ∈ s.outs,
      ∀ ρ : Nat → Bool, s.orig.evalLit ρ q.1 = m.orig.evalLit ρ p.1 ∧
                        s.orig.evalLit ρ q.2 = m.orig.evalLit ρ p.2)
    (hshards : ∀ s ∈ shards, MiterEquiv s) :
    TraceEquiv gold impl hIn hOut (fun sG sI => rc.Rel sG sI ∧ Inv sG sI) :=
  aig_stepMiter_implies_traceEquiv rc Inv haig
    (MiterEquiv.of_remap_cover m shards hcov hshards)

/-- Lift any remapped combinational shard cover of an AIGER step miter `buildStepMiterProb`
to full cycle-for-cycle sequential `TraceEquiv`. -/
theorem TraceEquiv.of_aiger_shard_cover {g0 g1 : AigerSeq} (hwf0 : g0.Wf) (hwf1 : g1.Wf)
    {rm : RMap} (hrm : rm.Wf g0.I g0.L g1.L) {p : CecProb}
    (hp : buildStepMiterProb g0 g1 rm = some p)
    (hIn : g1.I = g0.I) (hOut : g1.O = g0.O)
    (shards : List CecMiter)
    (hcov : ∀ q ∈ p.outs, ∃ s ∈ shards, ∃ r ∈ s.outs,
      ∀ ρ : Nat → Bool, s.orig.evalLit ρ r.1 = p.orig.evalLit ρ q.1 ∧
                        s.orig.evalLit ρ r.2 = p.orig.evalLit ρ q.2)
    (hshards : ∀ s ∈ shards, MiterEquiv s) :
    TraceEquiv (g0.toSeqCircuit rm.piConsts) (g1.toSeqCircuit rm.piConsts)
      hIn hOut (rm.toRegCorr g0.L g1.L hrm).Rel :=
  aigPair_stepMiter_implies_traceEquiv hwf0 hwf1 hrm hp hIn hOut
    (MiterEquiv.of_remap_cover p.toMiter shards hcov hshards)

/-- Lift `O(k)` contiguous range-sharded combinational proofs of `buildStepMiterProb` to
infinite-horizon `TraceEquiv`. -/
theorem TraceEquiv.of_aiger_range_cover {g0 g1 : AigerSeq} (hwf0 : g0.Wf) (hwf1 : g1.Wf)
    {rm : RMap} (hrm : rm.Wf g0.I g0.L g1.L) {p : CecProb}
    (hp : buildStepMiterProb g0 g1 rm = some p)
    (hIn : g1.I = g0.I) (hOut : g1.O = g0.O)
    (ranges : List (Nat × Nat))
    (hcov : checkRangeCover p.outs.length ranges = true)
    (hshards : ∀ r ∈ ranges, MiterEquiv ⟨p.orig, sliceOuts p.outs r.1 r.2⟩) :
    TraceEquiv (g0.toSeqCircuit rm.piConsts) (g1.toSeqCircuit rm.piConsts)
      hIn hOut (rm.toRegCorr g0.L g1.L hrm).Rel :=
  aigPair_stepMiter_implies_traceEquiv hwf0 hwf1 hrm hp hIn hOut
    (MiterEquiv.of_range_cover p.toMiter ranges hcov hshards)

/-- Lift `O(N log₄(N/64))` bitmask-covered non-contiguous shard proofs of `buildStepMiterProb`
to infinite-horizon `TraceEquiv`. -/
theorem TraceEquiv.of_aiger_mask_cover {g0 g1 : AigerSeq} (hwf0 : g0.Wf) (hwf1 : g1.Wf)
    {rm : RMap} (hrm : rm.Wf g0.I g0.L g1.L) {p : CecProb}
    (hp : buildStepMiterProb g0 g1 rm = some p)
    (hIn : g1.I = g0.I) (hOut : g1.O = g0.O)
    (shardIdxs : List (List Nat))
    (hcov : checkMaskCover p.outs.length shardIdxs = true)
    (hshards : ∀ idxs ∈ shardIdxs, MiterEquiv ⟨p.orig, selectOuts p.outs idxs⟩) :
    TraceEquiv (g0.toSeqCircuit rm.piConsts) (g1.toSeqCircuit rm.piConsts)
      hIn hOut (rm.toRegCorr g0.L g1.L hrm).Rel :=
  aigPair_stepMiter_implies_traceEquiv hwf0 hwf1 hrm hp hIn hOut
    (MiterEquiv.of_mask_cover p.toMiter shardIdxs hcov hshards)

/-- Lift COI-trimmed parallel shard proofs of `buildStepMiterProb` (verified via `checkMaskCover`
+ `checkTrimWitness` + `trimCoi_sound`) to infinite-horizon `TraceEquiv`. -/
theorem TraceEquiv.of_aiger_trim_cover {g0 g1 : AigerSeq} (hwf0 : g0.Wf) (hwf1 : g1.Wf)
    {rm : RMap} (hrm : rm.Wf g0.I g0.L g1.L) {p : CecProb}
    (hp : buildStepMiterProb g0 g1 rm = some p)
    (hIn : g1.I = g0.I) (hOut : g1.O = g0.O)
    (shards : List (CecProb × List Nat × List Nat))
    (hcov : checkMaskCover p.outs.length (shards.map fun s => s.2.2) = true)
    (htrim : ∀ s ∈ shards, checkTrimWitness p.orig p.outs s.1 s.2.1 s.2.2 = true)
    (hshards : ∀ s ∈ shards, MiterEquiv s.1.toMiter) :
    TraceEquiv (g0.toSeqCircuit rm.piConsts) (g1.toSeqCircuit rm.piConsts)
      hIn hOut (rm.toRegCorr g0.L g1.L hrm).Rel :=
  aigPair_stepMiter_implies_traceEquiv hwf0 hwf1 hrm hp hIn hOut
    (MiterEquiv.of_trim_cover p.toMiter (buildStepMiterProb_wf hwf0 hwf1 hrm hp).orig_wf
      shards hcov htrim hshards)

end

end LeanQbe.T.Examples.Cec.Seq
