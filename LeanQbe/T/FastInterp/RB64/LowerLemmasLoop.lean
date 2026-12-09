/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.RB64.LowerLemmasWin

/-!
# Slice, Loop & Packing Invariants for `RB64.Lower` (`RB64.LowerLemmasLoop`)

Proves `<= std3` structural invariants for `extractSlice`, `computeTargets`, `fillPcMap`,
`pushList`, `lowerSliceLoop`, `fnPrivOkLoop`, `lowerFnSlice0`, `packLoweredSlices`, and
`lowerWithStats`, bundled into `LowerCtx` for `RB64.LowerLemmas`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.FastInterp.RB64

open LeanQbe.T
open LeanQbe.T.FastInterp

/-! ## 1. Array Helpers (`extractSlice`, `computeTargets`, `fillPcMap`, `pushList`) -/

theorem extractSlice_size (code : Array RB64.Instr) (fn : RB64.FnInfo) :
    (extractSlice code fn).size = fn.codeLen.toNat := by
  simp [extractSlice]

theorem extractSlice_getElem (code : Array RB64.Instr) (fn : RB64.FnInfo) {k : Nat}
    (hk : k < fn.codeLen.toNat) :
    (extractSlice code fn)[k]'(by rw [extractSlice_size]; exact hk) =
      code.getD (fn.entry.toNat + k) .trap := by
  simp [extractSlice]

theorem extractSlice_code_getElem? {code : Array RB64.Instr} {fn : RB64.FnInfo}
    (hbd : fn.entry.toNat + fn.codeLen.toNat ≤ code.size) {k : Nat} (hk : k < fn.codeLen.toNat) :
    code[fn.entry.toNat + k]? =
      some ((extractSlice code fn)[k]'(by rw [extractSlice_size]; exact hk)) := by
  rw [extractSlice_getElem code fn hk, Array.getElem?_eq_getElem (by omega)]
  simp [Array.getD, show fn.entry.toNat + k < code.size by omega]

theorem array_setIfInBounds_size {α : Type} (xs : Array α) (i : Nat) (v : α) :
    (xs.setIfInBounds i v).size = xs.size := by
  unfold Array.setIfInBounds; split <;> simp

theorem array_getD_setIfInBounds_self {α : Type} (xs : Array α) {i : Nat} (hi : i < xs.size)
    (v d : α) : (xs.setIfInBounds i v).getD i d = v := by
  simp [Array.setIfInBounds, Array.getD, hi]

theorem array_getD_setIfInBounds_ne {α : Type} (xs : Array α) {i j : Nat} (hne : i ≠ j)
    (v d : α) : (xs.setIfInBounds i v).getD j d = xs.getD j d := by
  by_cases hi : i < xs.size
  · simp only [Array.setIfInBounds, hi, ↓reduceDIte, Array.getD, Array.size_set]
    by_cases hj : j < xs.size
    · simp [hj, Array.getElem_set_ne hi hj hne]
    · simp [hj]
  · simp [Array.setIfInBounds, hi]

private theorem computeTargets_step_size (entry : Nat) (arr : Array Bool) (ins : RB64.Instr) :
    (match ins.tgt? with
     | none => arr
     | some tgt =>
       if entry ≤ tgt.toNat then arr.setIfInBounds (tgt.toNat - entry) true else arr).size =
      arr.size := by
  cases h : ins.tgt? with
  | none => rfl
  | some tgt =>
    dsimp only
    split
    · exact array_setIfInBounds_size _ _ _
    · rfl

private theorem computeTargets_step_mono (entry : Nat) (arr : Array Bool) (ins : RB64.Instr)
    {t : Nat} (ht : arr.getD t false = true) :
    (match ins.tgt? with
     | none => arr
     | some tgt =>
       if entry ≤ tgt.toNat then arr.setIfInBounds (tgt.toNat - entry) true else arr).getD
        t false = true := by
  cases h : ins.tgt? with
  | none => exact ht
  | some tgt =>
    dsimp only
    split
    · by_cases hlt : tgt.toNat - entry < arr.size
      · by_cases heq : tgt.toNat - entry = t
        · subst heq; exact array_getD_setIfInBounds_self arr hlt true false
        · rw [array_getD_setIfInBounds_ne arr heq]; exact ht
      · simp [Array.setIfInBounds, hlt, ht]
    · exact ht

private theorem computeTargets_foldl_inv (entry : Nat) :
    ∀ (xs : List RB64.Instr) (arr : Array Bool),
      let res := xs.foldl (fun a ins =>
        match ins.tgt? with
        | none => a
        | some tgt => if entry ≤ tgt.toNat then a.setIfInBounds (tgt.toNat - entry) true else a) arr
      res.size = arr.size ∧
      (∀ t, arr.getD t false = true → res.getD t false = true) ∧
      (∀ ins ∈ xs, ∀ tgt, ins.tgt? = some tgt → entry ≤ tgt.toNat →
        tgt.toNat - entry < arr.size → res.getD (tgt.toNat - entry) false = true)
  | [], arr => ⟨rfl, fun _ h => h, fun _ h => by cases h⟩
  | ins :: xs, arr => by
    dsimp only [List.foldl]
    let arr1 := match ins.tgt? with
      | none => arr
      | some tgt => if entry ≤ tgt.toNat then arr.setIfInBounds (tgt.toNat - entry) true else arr
    have hsz1 : arr1.size = arr.size := computeTargets_step_size entry arr ins
    have ih := computeTargets_foldl_inv entry xs arr1
    refine ⟨ih.1.trans hsz1, fun t ht => ih.2.1 t (computeTargets_step_mono entry arr ins ht), ?_⟩
    intro ins' hmem tgt htgt hge hlt
    rcases List.mem_cons.mp hmem with rfl | htail
    · apply ih.2.1
      dsimp only [arr1]
      rw [htgt]; dsimp only
      simp only [hge, ↓reduceIte]
      exact array_getD_setIfInBounds_self arr hlt true false
    · exact ih.2.2 ins' htail tgt htgt hge (by omega)

theorem computeTargets_size (entry : Nat) (slice : Array RB64.Instr) :
    (computeTargets entry slice).size = slice.size := by
  unfold computeTargets
  rw [← Array.foldl_toList]
  have h := (computeTargets_foldl_inv entry slice.toList (Array.replicate slice.size false)).1
  rw [Array.size_replicate] at h
  exact h

theorem computeTargets_hit (entry : Nat) (slice : Array RB64.Instr) {i : Nat}
    (hi : i < slice.size) {tgt : UInt32} (htgt : (slice[i]'hi).tgt? = some tgt)
    (hge : entry ≤ tgt.toNat) (hlt : tgt.toNat - entry < slice.size) :
    (computeTargets entry slice).getD (tgt.toNat - entry) false = true := by
  unfold computeTargets
  rw [← Array.foldl_toList]
  have h := (computeTargets_foldl_inv entry slice.toList (Array.replicate slice.size false)).2.2
  have hmem : slice[i]'hi ∈ slice.toList := Array.mem_toList_iff.mpr (Array.getElem_mem hi)
  exact h (slice[i]'hi) hmem tgt htgt hge (by simp; exact hlt)

theorem fillPcMap_size (pm : Array Nat) (k len val : Nat) :
    (fillPcMap pm k len val).size = pm.size := by
  induction len generalizing pm k with
  | zero => rfl
  | succ r ih => dsimp only [fillPcMap]; rw [ih, array_setIfInBounds_size]

theorem fillPcMap_getD_lt (pm : Array Nat) (k len val : Nat) {i : Nat} (hi : i < k) :
    (fillPcMap pm k len val).getD i 0 = pm.getD i 0 := by
  induction len generalizing pm k with
  | zero => rfl
  | succ r ih =>
    dsimp only [fillPcMap]
    rw [ih _ (k + 1) (by omega), array_getD_setIfInBounds_ne pm (by omega)]

theorem fillPcMap_getD_in (pm : Array Nat) (k len val : Nat) {i : Nat}
    (hlo : k ≤ i) (hhi : i < k + len) (hbd : i < pm.size) :
    (fillPcMap pm k len val).getD i 0 = val := by
  induction len generalizing pm k with
  | zero => omega
  | succ r ih =>
    dsimp only [fillPcMap]
    by_cases heq : i = k
    · subst heq
      rw [fillPcMap_getD_lt _ (i + 1) r val (by omega),
        array_getD_setIfInBounds_self pm hbd val 0]
    · exact ih _ (k + 1) (by omega) (by omega) (by rw [array_setIfInBounds_size]; exact hbd)

theorem pushList_size (out : Array FastInterp.Instr) (fis : List FastInterp.Instr) :
    (pushList out fis).size = out.size + fis.length := by
  induction fis generalizing out with
  | nil => simp [pushList]
  | cons x xs ih => dsimp only [pushList]; rw [ih, Array.size_push]; simp; omega

theorem pushList_getElem?_lt (out : Array FastInterp.Instr) (fis : List FastInterp.Instr)
    {j : Nat} (hj : j < out.size) : (pushList out fis)[j]? = out[j]? := by
  induction fis generalizing out with
  | nil => rfl
  | cons x xs ih =>
    dsimp only [pushList]
    rw [ih _ (by rw [Array.size_push]; omega), Array.getElem?_push_lt hj,
      ← Array.getElem?_eq_getElem hj]

theorem pushList_getElem?_in (out : Array FastInterp.Instr) (fis : List FastInterp.Instr)
    {j : Nat} (hj : j < fis.length) : (pushList out fis)[out.size + j]? = fis[j]? := by
  induction fis generalizing out j with
  | nil => cases hj
  | cons x xs ih =>
    dsimp only [pushList]
    cases j with
    | zero =>
      rw [Nat.add_zero, pushList_getElem?_lt _ xs (by rw [Array.size_push]; omega),
        Array.getElem?_push_size]; rfl
    | succ j' =>
      have h1 := ih (out.push x) (j := j') (by simpa using hj)
      rw [Array.size_push] at h1
      simpa [Nat.add_assoc, Nat.add_comm 1 j'] using h1

theorem pushList_mem_of_range (out : Array FastInterp.Instr) (fis : List FastInterp.Instr)
    {j : Nat} (hlo : out.size ≤ j) (hhi : j < (pushList out fis).size) :
    (pushList out fis)[j]'hhi ∈ fis := by
  have hsz := pushList_size out fis
  have hlt : j - out.size < fis.length := by omega
  have hget := pushList_getElem?_in out fis hlt
  rw [show out.size + (j - out.size) = j by omega, Array.getElem?_eq_getElem hhi,
    List.getElem?_eq_getElem hlt, Option.some.injEq] at hget
  rw [hget]
  exact List.getElem_mem hlt

theorem foldl_push_eq_append {α : Type} (xs acc : Array α) :
    xs.foldl Array.push acc = acc ++ xs := by
  rw [← Array.foldl_toList]
  have h : ∀ (l : List α) (a : Array α), l.foldl Array.push a = a ++ l.toArray := by
    intro l
    induction l with
    | nil => intro a; simp
    | cons x xs ih =>
      intro a
      dsimp only [List.foldl]
      rw [ih (a.push x)]
      apply Array.ext_iff.mpr
      simp
  simpa using h xs.toList acc

/-! ## 2. Chunk Partition & `lowerSliceLoop` Invariant -/

/-- Number of RB64 instructions consumed at chunk start `k`. -/
@[expose] def chunkLen (useWin : Bool) (slice : Array RB64.Instr) (targets : Array Bool)
    (privBase : Slot) (k : Nat) : Nat :=
  if useWin then
    match tryWindow slice targets privBase k with
    | some (len, _, _) => if 0 < len then len else 1
    | none => 1
  else 1

/-- FastInterp instructions emitted for the chunk starting at `k`. -/
@[expose] def chunkFis (useWin : Bool) (slice : Array RB64.Instr) (targets : Array Bool)
    (privBase scratch : Slot) (k : Nat) (hk : k < slice.size) : List FastInterp.Instr :=
  if useWin then
    match tryWindow slice targets privBase k with
    | some (len, _, fis) => if 0 < len then fis else lowerOne scratch (slice[k]'hk)
    | none => lowerOne scratch (slice[k]'hk)
  else lowerOne scratch (slice[k]'hk)

/-- `c` is a chunk boundary reachable from `k` by stepping `chunkLen`. -/
inductive IsChunkFrom (useWin : Bool) (slice : Array RB64.Instr) (targets : Array Bool)
    (privBase : Slot) (k : Nat) : Nat → Prop where
  | self : IsChunkFrom useWin slice targets privBase k k
  | step {c : Nat} (hc : c < slice.size)
      (h : IsChunkFrom useWin slice targets privBase k c) :
      IsChunkFrom useWin slice targets privBase k (c + chunkLen useWin slice targets privBase c)

/-- `c` is a valid chunk boundary starting from offset `0`. -/
abbrev IsChunkAt (useWin : Bool) (slice : Array RB64.Instr) (targets : Array Bool)
    (privBase : Slot) (c : Nat) : Prop :=
  IsChunkFrom useWin slice targets privBase 0 c

theorem chunkLen_bounds (useWin : Bool) (slice : Array RB64.Instr) (targets : Array Bool)
    (privBase : Slot) {k : Nat} (hk : k < slice.size) :
    1 ≤ chunkLen useWin slice targets privBase k ∧
    k + chunkLen useWin slice targets privBase k ≤ slice.size := by
  unfold chunkLen
  cases useWin
  · simp; omega
  · simp only [↓reduceIte]
    cases hw : tryWindow slice targets privBase k with
    | none => simp; omega
    | some r =>
      rcases r with ⟨len, kind, fis⟩
      have hp := tryWindow_props hw
      have hpos : 0 < len := by have := hp.len_lo; omega
      simp only [hpos, ↓reduceIte]
      exact ⟨by have := hp.len_lo; omega, hp.in_bounds⟩

theorem chunkFis_nonempty (useWin : Bool) (slice : Array RB64.Instr) (targets : Array Bool)
    (privBase scratch : Slot) {k : Nat} (hk : k < slice.size) :
    0 < (chunkFis useWin slice targets privBase scratch k hk).length := by
  unfold chunkFis
  cases useWin
  · exact lowerOne_nonempty scratch _
  · simp only [↓reduceIte]
    cases hw : tryWindow slice targets privBase k with
    | none => exact lowerOne_nonempty scratch _
    | some r =>
      rcases r with ⟨len, kind, fis⟩
      have hp := tryWindow_props hw
      have hpos : 0 < len := by have := hp.len_lo; omega
      simp only [hpos, ↓reduceIte]
      exact hp.fis_nonempty

theorem isChunkFrom_ge {useWin slice targets privBase k c}
    (h : IsChunkFrom useWin slice targets privBase k c) : k ≤ c := by
  induction h with
  | self => exact Nat.le_refl _
  | step hc _ ih =>
    have hb := (chunkLen_bounds useWin slice targets privBase hc).1
    omega

theorem isChunkFrom_trans {useWin slice targets privBase a b c}
    (h1 : IsChunkFrom useWin slice targets privBase a b)
    (h2 : IsChunkFrom useWin slice targets privBase b c) :
    IsChunkFrom useWin slice targets privBase a c := by
  induction h2 with
  | self => exact h1
  | step hc _ ih => exact .step hc ih

private theorem noInteriorTgt_false {targets : Array Bool} {k len t : Nat}
    (hno : noInteriorTgt targets k len = true) (hlo : k < t) (hhi : t < k + len)
    (ht_lt : t < targets.size) :
    targets.getD t false = false := by
  have hgd : targets.getD t true = targets.getD t false := by
    simp [Array.getD, ht_lt]
  unfold noInteriorTgt at hno
  match len with
  | 0 | 1 => omega
  | 2 =>
    have ht1 : t = k + 1 := by omega
    subst ht1
    simp only [Bool.not_eq_true'] at hno
    rw [← hgd]; exact hno
  | 3 =>
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hno
    have hcases : t = k + 1 ∨ t = k + 2 := by omega
    rcases hcases with rfl | rfl
    · rw [← hgd]; exact hno.1
    · rw [← hgd]; exact hno.2
  | 4 =>
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hno
    have hcases : t = k + 1 ∨ t = k + 2 ∨ t = k + 3 := by omega
    rcases hcases with rfl | rfl | rfl
    · rw [← hgd]; exact hno.1.1
    · rw [← hgd]; exact hno.1.2
    · rw [← hgd]; exact hno.2
  | _ + 5 => simp at hno

private theorem isChunkAt_of_target_aux (useWin : Bool) (slice : Array RB64.Instr)
    (targets : Array Bool) (privBase : Slot) (htsz : targets.size = slice.size)
    {t : Nat} (ht_lt : t < slice.size) (ht_hit : targets.getD t false = true) :
    ∀ (rem k : Nat), slice.size - k ≤ rem → k ≤ t →
      IsChunkAt useWin slice targets privBase k →
      IsChunkAt useWin slice targets privBase t
  | 0, k, hrem, hle, hk => by omega
  | rem + 1, k, hrem, hle, hk => by
    by_cases heq : k = t
    · subst heq; exact hk
    · have hk_lt : k < slice.size := by omega
      have hlen_b := chunkLen_bounds useWin slice targets privBase hk_lt
      have hstep : IsChunkAt useWin slice targets privBase
          (k + chunkLen useWin slice targets privBase k) := .step hk_lt hk
      have hle' : k + chunkLen useWin slice targets privBase k ≤ t := by
        cases hlt_t : decide (t < k + chunkLen useWin slice targets privBase k) with
        | false =>
          have : ¬ t < k + chunkLen useWin slice targets privBase k := by
            intro h; rw [decide_eq_true h] at hlt_t; cases hlt_t
          omega
        | true =>
          exfalso
          have hlt_t' := decide_eq_true_eq.mp hlt_t
          unfold chunkLen at hlt_t'
          cases useWin
          · simp at hlt_t'; omega
          · simp only [↓reduceIte] at hlt_t'
            cases hw : tryWindow slice targets privBase k with
            | none => rw [hw] at hlt_t'; dsimp only at hlt_t'; omega
            | some r =>
              rcases r with ⟨len, kind, fis⟩
              rw [hw] at hlt_t'
              have hp := tryWindow_props hw
              have hpos : 0 < len := by have := hp.len_lo; omega
              simp only [hpos, ↓reduceIte] at hlt_t'
              have hfalse := noInteriorTgt_false hp.no_interior (by omega) hlt_t' (by omega)
              rw [ht_hit] at hfalse; cases hfalse
      exact isChunkAt_of_target_aux useWin slice targets privBase htsz ht_lt ht_hit
        rem (k + chunkLen useWin slice targets privBase k) (by omega) hle' hstep

theorem isChunkAt_of_target (useWin : Bool) (slice : Array RB64.Instr) (targets : Array Bool)
    (privBase : Slot) (htsz : targets.size = slice.size)
    {t : Nat} (ht_lt : t < slice.size) (ht_hit : targets.getD t false = true) :
    IsChunkAt useWin slice targets privBase t :=
  isChunkAt_of_target_aux useWin slice targets privBase htsz ht_lt ht_hit slice.size 0
    (Nat.le_refl _) (Nat.zero_le _) .self

private theorem isChunkAt_privOkLoop {fns : Array RB64.FnInfo} {fn : RB64.FnInfo}
    {slice : Array RB64.Instr} {targets : Array Bool} {c : Nat}
    (h0 : fnPrivOkLoop fns fn slice targets 0 = true)
    (hc : IsChunkAt true slice targets fn.privBase c) :
    fnPrivOkLoop fns fn slice targets c = true := by
  induction hc with
  | self => exact h0
  | step hk _ ih =>
    unfold fnPrivOkLoop at ih
    simp only [hk, ↓reduceDIte] at ih
    unfold chunkLen
    simp only [↓reduceIte]
    cases hw : tryWindow slice targets fn.privBase _ with
    | none =>
      rw [hw] at ih
      simp only [Bool.and_eq_true] at ih
      exact ih.2
    | some r =>
      rcases r with ⟨len, kind, fis⟩
      rw [hw] at ih
      have hp := tryWindow_props hw
      have hpos : 0 < len := by have := hp.len_lo; omega
      simp only [hpos, ↓reduceIte] at ih ⊢
      exact ih

theorem isChunkAt_privFree {fns : Array RB64.FnInfo} {fn : RB64.FnInfo}
    {slice : Array RB64.Instr} {targets : Array Bool} {c : Nat}
    (h0 : fnPrivOkLoop fns fn slice targets 0 = true)
    (hc : IsChunkAt true slice targets fn.privBase c)
    (hlt : c < slice.size)
    (hnone : tryWindow slice targets fn.privBase c = none) :
    (slice[c]'hlt).privFree fns fn = true := by
  have hloop := isChunkAt_privOkLoop h0 hc
  unfold fnPrivOkLoop at hloop
  simp only [hlt, ↓reduceDIte, hnone, Bool.and_eq_true] at hloop
  exact hloop.1

private theorem isChunkAt_last_aux (useWin : Bool) (slice : Array RB64.Instr)
    (targets : Array Bool) (privBase : Slot) (hpos : 0 < slice.size)
    (hterm : (slice[slice.size - 1]'(by omega)).isTerminator = true) :
    ∀ (rem k : Nat), slice.size - k ≤ rem → k ≤ slice.size - 1 →
      IsChunkAt useWin slice targets privBase k →
      IsChunkAt useWin slice targets privBase (slice.size - 1)
  | 0, k, hrem, hle, _ => by omega
  | rem + 1, k, hrem, hle, hk => by
    by_cases heq : k = slice.size - 1
    · subst heq; exact hk
    · have hk_lt : k < slice.size := by omega
      have hlen_b := chunkLen_bounds useWin slice targets privBase hk_lt
      have hle' : k + chunkLen useWin slice targets privBase k ≤ slice.size - 1 := by
        cases hcases : decide (k + chunkLen useWin slice targets privBase k = slice.size) with
        | false =>
          have hne : k + chunkLen useWin slice targets privBase k ≠ slice.size := by
            intro h; rw [decide_eq_true h] at hcases; cases hcases
          omega
        | true =>
          exfalso
          have heq_sz := decide_eq_true_eq.mp hcases
          unfold chunkLen at heq_sz
          cases useWin
          · simp at heq_sz; omega
          · simp only [↓reduceIte] at heq_sz
            cases hw : tryWindow slice targets privBase k with
            | none => rw [hw] at heq_sz; dsimp only at heq_sz; omega
            | some r =>
              rcases r with ⟨len, kind, fis⟩
              rw [hw] at heq_sz
              have hp := tryWindow_props hw
              have hlpos : 0 < len := by have := hp.len_lo; omega
              simp only [hlpos, ↓reduceIte] at heq_sz
              have hnt := hp.last_not_term
              have hidx : slice[k + len - 1]'(by omega) = slice[slice.size - 1]'(by omega) := by
                congr 1; omega
              rw [hidx, hterm] at hnt; cases hnt
      exact isChunkAt_last_aux useWin slice targets privBase hpos hterm rem
        (k + chunkLen useWin slice targets privBase k) (by omega) hle' (.step hk_lt hk)

theorem isChunkAt_last_of_term (useWin : Bool) (slice : Array RB64.Instr) (targets : Array Bool)
    (privBase : Slot) (hpos : 0 < slice.size)
    (hterm : (slice[slice.size - 1]'(by omega)).isTerminator = true) :
    IsChunkAt useWin slice targets privBase (slice.size - 1) ∧
    tryWindow slice targets privBase (slice.size - 1) = none := by
  refine ⟨isChunkAt_last_aux useWin slice targets privBase hpos hterm slice.size 0
    (Nat.le_refl _) (by omega) .self, ?_⟩
  cases hw : tryWindow slice targets privBase (slice.size - 1) with
  | none => rfl
  | some r =>
    rcases r with ⟨len, kind, fis⟩
    have hp := tryWindow_props hw
    have := hp.len_lo; have := hp.in_bounds
    omega

/-- Invariant package returned by `lowerSliceLoop_inv`. -/
structure LoopInv (useWin : Bool) (slice : Array RB64.Instr) (targets : Array Bool)
    (privBase scratch : Slot) (k : Nat) (out : Array FastInterp.Instr) (pm : Array Nat)
    (rawOut : Array FastInterp.Instr) (pmOut : Array Nat) : Prop where
  sz_ge : out.size ≤ rawOut.size
  sz_gt : k < slice.size → out.size < rawOut.size
  pm_sz : pmOut.size = slice.size
  out_prefix : ∀ j, j < out.size → rawOut[j]? = out[j]?
  pm_prefix : ∀ i, i < k → pmOut.getD i 0 = pm.getD i 0
  pm_entry : k < slice.size → pmOut.getD k 0 = out.size
  pm_lt : ∀ i, k ≤ i → i < slice.size → pmOut.getD i 0 < rawOut.size
  chunk_at : ∀ c (hc : c < slice.size),
    IsChunkFrom useWin slice targets privBase k c →
    let fis := chunkFis useWin slice targets privBase scratch c hc
    let len := chunkLen useWin slice targets privBase c
    pmOut.getD c 0 + fis.length ≤ rawOut.size ∧
    FiCodeSliceAt rawOut (pmOut.getD c 0) fis ∧
    (c + len < slice.size → pmOut.getD (c + len) 0 = pmOut.getD c 0 + fis.length) ∧
    (c + len = slice.size → pmOut.getD c 0 + fis.length = rawOut.size)
  out_origin : ∀ j, out.size ≤ j → (hj : j < rawOut.size) →
    ∃ c, ∃ hc : c < slice.size,
      IsChunkFrom useWin slice targets privBase k c ∧
      (rawOut[j]'hj) ∈ chunkFis useWin slice targets privBase scratch c hc

private theorem lowerSliceLoop_step_eq (useWin : Bool) (slice : Array RB64.Instr)
    (targets : Array Bool) (privBase scratch : Slot) {k : Nat} (hk : k < slice.size)
    (out : Array FastInterp.Instr) (pm : Array Nat) (st : WindowStats) :
    let len := chunkLen useWin slice targets privBase k
    let fis := chunkFis useWin slice targets privBase scratch k hk
    let pm1 := fillPcMap pm k len out.size
    ∃ st1,
      lowerSliceLoop useWin slice targets privBase scratch k out pm st =
        lowerSliceLoop useWin slice targets privBase scratch (k + len)
          (pushList out fis) pm1 st1 := by
  dsimp only
  unfold chunkLen chunkFis
  cases useWin
  · refine ⟨st, ?_⟩
    conv => lhs; unfold lowerSliceLoop
    simp only [hk, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte, fillPcMap]
  · simp only [↓reduceIte]
    cases hw : tryWindow slice targets privBase k with
    | none =>
      refine ⟨st, ?_⟩
      conv => lhs; unfold lowerSliceLoop
      simp only [hk, ↓reduceDIte, hw, fillPcMap, ↓reduceIte]
    | some r =>
      rcases r with ⟨len, kind, fis⟩
      have hp := tryWindow_props hw
      have hpos : 0 < len := by have := hp.len_lo; omega
      refine ⟨st.bump kind, ?_⟩
      conv => lhs; unfold lowerSliceLoop
      simp only [hk, ↓reduceDIte, hw, hpos, ↓reduceIte]

private theorem isChunkFrom_cases {useWin slice targets privBase k c}
    (hk : k < slice.size) (h : IsChunkFrom useWin slice targets privBase k c) :
    c = k ∨ IsChunkFrom useWin slice targets privBase
      (k + chunkLen useWin slice targets privBase k) c := by
  induction h with
  | self => exact Or.inl rfl
  | step hc hprev ih =>
    rcases ih with rfl | htail
    · exact Or.inr .self
    · exact Or.inr (.step hc htail)

theorem lowerSliceLoop_inv (useWin : Bool) (slice : Array RB64.Instr) (targets : Array Bool)
    (privBase scratch : Slot) :
    ∀ (rem k : Nat) (out : Array FastInterp.Instr) (pm : Array Nat) (st : WindowStats),
      slice.size - k ≤ rem → pm.size = slice.size →
      let res := lowerSliceLoop useWin slice targets privBase scratch k out pm st
      LoopInv useWin slice targets privBase scratch k out pm res.1 res.2.1
  | 0, k, out, pm, st, hrem, hpmsz => by
    have hge : ¬ k < slice.size := by omega
    dsimp only
    unfold lowerSliceLoop
    simp only [hge, ↓reduceDIte]
    exact ⟨Nat.le_refl _, fun h => absurd h hge, hpmsz, fun _ _ => rfl, fun _ _ => rfl,
      fun h => absurd h hge, fun _ h1 h2 => by omega,
      fun _ hc hfrom => by have := isChunkFrom_ge hfrom; omega,
      fun _ h1 h2 => by omega⟩
  | rem + 1, k, out, pm, st, hrem, hpmsz => by
    by_cases hk : k < slice.size
    · obtain ⟨st1, hstep⟩ :=
        lowerSliceLoop_step_eq useWin slice targets privBase scratch hk out pm st
      let len := chunkLen useWin slice targets privBase k
      let fis := chunkFis useWin slice targets privBase scratch k hk
      let out1 := pushList out fis
      let pm1 := fillPcMap pm k len out.size
      have hlb := chunkLen_bounds useWin slice targets privBase hk
      have hfn := chunkFis_nonempty useWin slice targets privBase scratch hk
      have ih := lowerSliceLoop_inv useWin slice targets privBase scratch rem (k + len) out1 pm1 st1
        (by omega) (by rw [fillPcMap_size]; exact hpmsz)
      dsimp only at ih ⊢
      rw [hstep]
      let res := lowerSliceLoop useWin slice targets privBase scratch (k + len) out1 pm1 st1
      change LoopInv useWin slice targets privBase scratch k out pm res.1 res.2.1
      have hout1_sz : out1.size = out.size + fis.length := pushList_size out fis
      have hfis_pos : 0 < fis.length := hfn
      have hres_sz : out.size + fis.length ≤ res.1.size := by
        have h1 : out1.size ≤ res.1.size := ih.sz_ge
        omega
      refine ⟨by omega, fun _ => by omega, ih.pm_sz, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro j hj
        rw [ih.out_prefix j (by omega), pushList_getElem?_lt out fis hj]
      · intro i hi
        rw [ih.pm_prefix i (by omega), fillPcMap_getD_lt pm k len out.size hi]
      · intro _
        rw [ih.pm_prefix k (by omega),
          fillPcMap_getD_in pm k len out.size (Nat.le_refl _) (by omega)
          (by omega)]
      · intro i hlo hhi
        by_cases hilt : i < k + len
        · rw [ih.pm_prefix i hilt, fillPcMap_getD_in pm k len out.size hlo hilt (by omega)]
          omega
        · exact ih.pm_lt i (by omega) hhi
      · intro c hc hfrom
        rcases isChunkFrom_cases hk hfrom with rfl | htail
        · have hpm_c : res.2.1.getD c 0 = out.size := by
            rw [ih.pm_prefix c (by omega),
              fillPcMap_getD_in pm c len out.size (Nat.le_refl _) (by omega) (by omega)]
          have hfis_eq : chunkFis useWin slice targets privBase scratch c hc = fis := rfl
          refine ⟨by rw [hpm_c, hfis_eq]; omega, ?_, ?_, ?_⟩
          · intro j hj
            rw [hfis_eq] at hj ⊢
            rw [hpm_c, ih.out_prefix (out.size + j) (by omega), pushList_getElem?_in out fis hj]
          · intro hnext
            rw [hpm_c, hfis_eq, ih.pm_entry hnext, hout1_sz]
          · intro hend
            have hge' : ¬ (c + len) < slice.size := by omega
            have hres_eq : res = (out1, pm1, st1) := by
              dsimp only [res]; unfold lowerSliceLoop; simp [hge']
            rw [hpm_c, hfis_eq, hres_eq, hout1_sz]
        · exact ih.chunk_at c hc htail
      · intro j hjlo hjhi
        by_cases hj1 : j < out1.size
        · refine ⟨k, hk, .self, ?_⟩
          have hget : res.1[j]? = out1[j]? := ih.out_prefix j hj1
          rw [Array.getElem?_eq_getElem hjhi, Array.getElem?_eq_getElem hj1,
            Option.some.injEq] at hget
          rw [hget]
          exact pushList_mem_of_range out fis hjlo hj1
        · obtain ⟨c, hc, hfrom, hmem⟩ := ih.out_origin j (by omega) hjhi
          exact ⟨c, hc, isChunkFrom_trans (.step hk .self) hfrom, hmem⟩
    · dsimp only
      unfold lowerSliceLoop
      simp only [hk, ↓reduceDIte]
      exact ⟨Nat.le_refl _, fun h => absurd h hk, hpmsz, fun _ _ => rfl, fun _ _ => rfl,
        fun h => absurd h hk, fun _ h1 h2 => by omega,
        fun _ hc hfrom => by have := isChunkFrom_ge hfrom; omega,
        fun _ h1 h2 => by omega⟩

/-! ## 3. `lowerFnSlice0`, `packLoweredSlices`, `lowerWithStats` & `LowerCtx` -/

/-- Prefix sum of lowered slice sizes before index `idx`. -/
@[expose] def prefixLoweredSize
    (lowered : Array (Array FastInterp.Instr × UInt16 × WindowStats)) (idx : Nat) : Nat :=
  (lowered.toList.take idx).foldl (fun acc p => acc + p.1.size) 0

private theorem foldl_add_shift {α : Type} (f : α → Nat) :
    ∀ (xs : List α) (a : Nat), xs.foldl (fun acc x => acc + f x) a =
      a + xs.foldl (fun acc x => acc + f x) 0
  | [], a => by simp
  | x :: xs, a => by
    dsimp only [List.foldl]
    rw [foldl_add_shift f xs (a + f x), foldl_add_shift f xs (0 + f x)]
    omega

private theorem prefixLoweredSize_succ
    (lowered : Array (Array FastInterp.Instr × UInt16 × WindowStats)) {i : Nat}
    (hi : i < lowered.size) :
    prefixLoweredSize lowered (i + 1) = prefixLoweredSize lowered i + (lowered[i]'hi).1.size := by
  unfold prefixLoweredSize
  have htake : lowered.toList.take (i + 1) = lowered.toList.take i ++ [lowered[i]'hi] := by
    rw [List.take_succ_eq_append_getElem (by simpa using hi)]
    rfl
  rw [htake, List.foldl_append]
  rfl

private theorem prefixLoweredSize_end
    (lowered : Array (Array FastInterp.Instr × UInt16 × WindowStats)) :
    prefixLoweredSize lowered lowered.size = lowered.foldl (fun acc p => acc + p.1.size) 0 := by
  unfold prefixLoweredSize
  rw [← Array.foldl_toList, List.take_of_length_le (by simp)]

private theorem prefixLoweredSize_mono
    (lowered : Array (Array FastInterp.Instr × UInt16 × WindowStats)) {a b : Nat}
    (hab : a ≤ b) (hb : b ≤ lowered.size) :
    prefixLoweredSize lowered a ≤ prefixLoweredSize lowered b := by
  induction hab with
  | refl => exact Nat.le_refl _
  | @step m hm ih =>
    rw [prefixLoweredSize_succ lowered (by omega)]
    have := ih (by omega); omega

private theorem prefixLoweredSize_le_tot
    (lowered : Array (Array FastInterp.Instr × UInt16 × WindowStats)) {i : Nat}
    (hi : i ≤ lowered.size) :
    prefixLoweredSize lowered i ≤ lowered.foldl (fun acc p => acc + p.1.size) 0 := by
  rw [← prefixLoweredSize_end]
  exact prefixLoweredSize_mono lowered hi (Nat.le_refl _)

private theorem packLoweredSlices_go_inv (fnNames : Array String) (origFns : Array RB64.FnInfo)
    (lowered : Array (Array FastInterp.Instr × UInt16 × WindowStats))
    (hsz : lowered.size = origFns.size)
    (htot : lowered.foldl (fun acc p => acc + p.1.size) 0 < 2 ^ 32) :
    ∀ (rem i : Nat) (codeAcc : Array FastInterp.Instr) (fnsAcc : Array FastInterp.FnInfo)
      (stAcc : WindowStats) (_hrem : origFns.size - i ≤ rem)
      (hile : i ≤ origFns.size)
      (_hcsz : codeAcc.size = prefixLoweredSize lowered i)
      (hfsz : fnsAcc.size = i),
      (∀ j (hj : j < i),
        let fn := origFns[j]'(by omega)
        let lo := lowered[j]'(by omega)
        let ent := prefixLoweredSize lowered j
        fnsAcc[j]? = some (fn.toFI (UInt32.ofNat ent) (UInt32.ofNat lo.1.size) lo.2.1) ∧
        ∀ m (hm : m < lo.1.size),
          codeAcc[ent + m]? = some ((FastInterp.remapFnSlice lo.1 0 ent)[m]'(by
            rw [remapFnSlice_size]; exact hm))) →
      let res := packLoweredSlices.go fnNames origFns lowered i (prefixLoweredSize lowered i)
        codeAcc fnsAcc stAcc
      res.1.fnNames = fnNames ∧
      res.1.fns.size = origFns.size ∧
      res.1.code.size = lowered.foldl (fun acc p => acc + p.1.size) 0 ∧
      ∀ j (hj : j < origFns.size),
        let fn := origFns[j]'hj
        let lo := lowered[j]'(by omega)
        let ent := prefixLoweredSize lowered j
        res.1.fns[j]? = some (fn.toFI (UInt32.ofNat ent) (UInt32.ofNat lo.1.size) lo.2.1) ∧
        ∀ m (hm : m < lo.1.size),
          res.1.code[ent + m]? = some ((FastInterp.remapFnSlice lo.1 0 ent)[m]'(by
            rw [remapFnSlice_size]; exact hm))
  | 0, i, codeAcc, fnsAcc, stAcc, hrem, hile, hcsz, hfsz, hprev => by
    have hi_eq : i = origFns.size := by omega
    subst hi_eq
    dsimp only
    unfold packLoweredSlices.go
    simp only [Nat.lt_irrefl, ↓reduceDIte]
    exact ⟨trivial, hfsz, by rw [hcsz, ← hsz, prefixLoweredSize_end], hprev⟩
  | rem + 1, i, codeAcc, fnsAcc, stAcc, hrem, hile, hcsz, hfsz, hprev => by
    dsimp only
    by_cases hi : i < origFns.size
    · have hli : i < lowered.size := by omega
      let lo := lowered[i]'hli
      let ent := prefixLoweredSize lowered i
      let remapped := FastInterp.remapFnSlice lo.1 0 ent
      have hrm_sz : remapped.size = lo.1.size := remapFnSlice_size lo.1 0 ent
      have hnext_ent : ent + remapped.size = prefixLoweredSize lowered (i + 1) := by
        rw [hrm_sz, prefixLoweredSize_succ lowered hli]
      have hcode_eq : remapped.foldl Array.push codeAcc = codeAcc ++ remapped :=
        foldl_push_eq_append remapped codeAcc
      have hstep : packLoweredSlices.go fnNames origFns lowered i ent codeAcc fnsAcc stAcc =
          packLoweredSlices.go fnNames origFns lowered (i + 1) (prefixLoweredSize lowered (i + 1))
            (codeAcc ++ remapped)
            (fnsAcc.push ((origFns[i]'hi).toFI (UInt32.ofNat ent)
              (UInt32.ofNat remapped.size) lo.2.1))
            (stAcc.add lo.2.2) := by
        conv => lhs; unfold packLoweredSlices.go
        simp only [hi, ↓reduceDIte, hli]
        change packLoweredSlices.go fnNames origFns lowered (i + 1) (ent + remapped.size)
          (remapped.foldl Array.push codeAcc)
          (fnsAcc.push ((origFns[i]'hi).toFI (UInt32.ofNat ent)
            (UInt32.ofNat remapped.size) lo.2.1))
          (stAcc.add lo.2.2) = _
        rw [hnext_ent, hcode_eq]
      rw [hstep]
      apply packLoweredSlices_go_inv fnNames origFns lowered hsz htot rem (i + 1)
        (codeAcc ++ remapped)
        (fnsAcc.push ((origFns[i]'hi).toFI (UInt32.ofNat ent) (UInt32.ofNat remapped.size) lo.2.1))
        (stAcc.add lo.2.2) (by omega) (by omega)
        (by rw [Array.size_append, hcsz, hnext_ent]) (by rw [Array.size_push, hfsz])
      intro j hj
      by_cases hjlt : j < i
      · obtain ⟨hfnj, hcj⟩ := hprev j hjlt
        have hent_lt : prefixLoweredSize lowered j + (lowered[j]'(by omega)).1.size ≤
            prefixLoweredSize lowered i := by
          have h1 := prefixLoweredSize_succ lowered (i := j) (by omega)
          have hle := prefixLoweredSize_mono lowered (a := j + 1) (b := i) (by omega) (by omega)
          omega
        refine ⟨by rw [Array.getElem?_push_lt (by omega), ← Array.getElem?_eq_getElem (by omega)]
                   exact hfnj,
          fun m hm => ?_⟩
        rw [Array.getElem?_append_left (by omega)]
        exact hcj m hm
      · have hjeq : j = i := by omega
        subst hjeq
        refine ⟨?_, fun m hm => ?_⟩
        · have hpush : (fnsAcc.push ((origFns[j]'hi).toFI (UInt32.ofNat ent)
              (UInt32.ofNat remapped.size) lo.2.1))[j]? =
              some ((origFns[j]'hi).toFI (UInt32.ofNat ent)
                (UInt32.ofNat remapped.size) lo.2.1) := by
            have := @Array.getElem?_push_size _ fnsAcc
              ((origFns[j]'hi).toFI (UInt32.ofNat ent) (UInt32.ofNat remapped.size) lo.2.1)
            simpa [hfsz] using this
          rw [hpush, hrm_sz]
        · rw [Array.getElem?_append_right (by omega),
            show prefixLoweredSize lowered j + m - codeAcc.size = m by omega,
            Array.getElem?_eq_getElem (by rw [hrm_sz]; exact hm)]
    · unfold packLoweredSlices.go
      simp only [hi, ↓reduceDIte]
      have hi_eq : i = origFns.size := by omega
      subst hi_eq
      exact ⟨trivial, hfsz, by rw [hcsz, ← hsz, prefixLoweredSize_end], hprev⟩

theorem lowerWithStats_loop_inv (R : RB64.Prog) :
    ∀ (rem i : Nat) (acc lowered : Array (Array FastInterp.Instr × UInt16 × WindowStats))
      (_hrem : R.fns.size - i ≤ rem) (hile : i ≤ R.fns.size) (hasz : acc.size = i),
      (∀ j (hj : j < i),
        lowerFnSlice0 R.fns j (R.fns[j]'(by omega)) (extractSlice R.code (R.fns[j]'(by omega))) =
          .ok (acc[j]'(by omega))) →
      lowerWithStats.loop R i acc = .ok lowered →
      lowered.size = R.fns.size ∧
      ∀ j (hj : j < R.fns.size) (hlj : j < lowered.size),
        lowerFnSlice0 R.fns j (R.fns[j]'hj) (extractSlice R.code (R.fns[j]'hj)) =
          .ok (lowered[j]'hlj)
  | 0, i, acc, lowered, hrem, hile, hasz, hprev, hok => by
    have hi_eq : i = R.fns.size := by omega
    subst hi_eq
    unfold lowerWithStats.loop at hok
    simp only [Nat.lt_irrefl, ↓reduceDIte, Except.ok.injEq] at hok
    subst hok
    exact ⟨hasz, fun j hj _ => hprev j hj⟩
  | rem + 1, i, acc, lowered, hrem, hile, hasz, hprev, hok => by
    unfold lowerWithStats.loop at hok
    by_cases hi : i < R.fns.size
    · simp only [hi, ↓reduceDIte] at hok
      cases hfn : lowerFnSlice0 R.fns i (R.fns[i]'hi) (extractSlice R.code (R.fns[i]'hi)) with
      | error e => rw [hfn] at hok; cases hok
      | ok res =>
        rw [hfn] at hok
        apply lowerWithStats_loop_inv R rem (i + 1) (acc.push res) lowered
          (by omega) (by omega) (by rw [Array.size_push, hasz]) _ hok
        intro j hj
        by_cases hjlt : j < i
        · rw [Array.getElem_push_lt (by omega)]; exact hprev j hjlt
        · have hjeq : j = i := by omega
          subst hjeq
          have hpush : (acc.push res)[j]'(by rw [Array.size_push]; omega) = res := by
            have := @Array.getElem_push_eq _ acc res
            simpa [hasz] using this
          rw [hpush]; exact hfn
    · have hi_eq : i = R.fns.size := by omega
      subst hi_eq
      simp only [Nat.lt_irrefl, ↓reduceDIte, Except.ok.injEq] at hok
      subst hok
      exact ⟨hasz, fun j hj _ => hprev j hj⟩

/-- Per-function lowered slice bundle unpacked from `lowerFnSlice0`. -/
structure FnLowerData (R : RB64.Prog) (idx : Nat) (hidx : idx < R.fns.size) where
  sl0 : Array FastInterp.Instr
  ns' : UInt16
  st : WindowStats
  hres : lowerFnSlice0 R.fns idx (R.fns[idx]'hidx) (extractSlice R.code (R.fns[idx]'hidx)) =
    .ok (sl0, ns', st)

namespace FnLowerData

variable {R : RB64.Prog} {idx : Nat} {hidx : idx < R.fns.size}

@[expose] def rFn (_d : FnLowerData R idx hidx) : RB64.FnInfo := R.fns[idx]'hidx
@[expose] def slice (d : FnLowerData R idx hidx) : Array RB64.Instr := extractSlice R.code d.rFn
@[expose] def targets (d : FnLowerData R idx hidx) : Array Bool :=
  computeTargets d.rFn.entry.toNat d.slice
@[expose] def useWin (d : FnLowerData R idx hidx) : Bool := fnPrivOk R.fns d.rFn d.slice d.targets
@[expose] def scratch (d : FnLowerData R idx hidx) : Slot :=
  if d.useWin then d.rFn.privBase else d.rFn.numSlots
@[expose] def loopRes (d : FnLowerData R idx hidx) :
    Array FastInterp.Instr × Array Nat × WindowStats :=
  lowerSliceLoop d.useWin d.slice d.targets d.rFn.privBase d.scratch 0
    (Array.mkEmpty d.slice.size) (Array.replicate d.slice.size 0) {}
@[expose] def rawOut (d : FnLowerData R idx hidx) : Array FastInterp.Instr := d.loopRes.1
@[expose] def pcMap (d : FnLowerData R idx hidx) : Array Nat := d.loopRes.2.1

variable (d : FnLowerData R idx hidx)
include d

theorem basic_props :
    d.rFn.arity.toNat ≤ d.rFn.privBase.toNat ∧
    d.rFn.privBase.toNat ≤ d.rFn.numSlots.toNat ∧
    d.rFn.numSlots.toNat ≤ d.ns'.toNat ∧
    d.ns'.toNat < 65536 ∧
    (d.slice.any needsScratch = true → d.scratch.toNat < d.ns'.toNat) ∧
    d.sl0 = d.rawOut.map (FastInterp.remapInstr d.pcMap d.rFn.entry.toNat 0) := by
  have h := d.hres
  unfold lowerFnSlice0 at h
  by_cases hpb : (d.rFn.arity.toNat ≤ d.rFn.privBase.toNat &&
      d.rFn.privBase.toNat ≤ d.rFn.numSlots.toNat) = true
  · have hpb1 : d.rFn.arity.toNat ≤ d.rFn.privBase.toNat ∧
        d.rFn.privBase.toNat ≤ d.rFn.numSlots.toNat := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hpb; exact hpb
    let outNs : Nat :=
      if d.useWin then
        if d.slice.any needsScratch && d.rFn.privBase == d.rFn.numSlots then
          d.rFn.numSlots.toNat + 1
        else d.rFn.numSlots.toNat
      else
        if d.slice.any needsScratch then d.rFn.numSlots.toNat + 1 else d.rFn.numSlots.toNat
    change (if (!(decide (d.rFn.arity.toNat ≤ d.rFn.privBase.toNat) &&
        decide (d.rFn.privBase.toNat ≤ d.rFn.numSlots.toNat))) then
      Except.error (LowerError.invalidPrivBase idx)
      else if (!(decide (outNs < 65536))) then Except.error (LowerError.slotOverflow idx)
      else Except.ok (d.rawOut.map (FastInterp.remapInstr d.pcMap d.rFn.entry.toNat 0),
        UInt16.ofNat outNs, d.loopRes.2.2)) = Except.ok (d.sl0, d.ns', d.st) at h
    rw [hpb] at h
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    by_cases h65 : outNs < 65536
    · rw [decide_eq_true h65] at h
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨hsl0, hns_eq0, _⟩ := h
      have hsz16 : UInt16.size = 65536 := rfl
      have hns_nat : d.ns'.toNat = outNs := by
        rw [← hns_eq0, UInt16.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      refine ⟨hpb1.1, hpb1.2, ?_, by omega, ?_, hsl0.symm⟩
      · rw [hns_nat]; dsimp only [outNs]; split <;> split <;> omega
      · intro hany
        rw [hns_nat]; dsimp only [scratch, outNs]
        cases hu : d.useWin
        · simp only [Bool.false_eq_true, ↓reduceIte, hany]; omega
        · simp only [↓reduceIte, hany, Bool.true_and]
          by_cases heq : (d.rFn.privBase == d.rFn.numSlots) = true
          · simp only [heq, ↓reduceIte]
            have := congrArg UInt16.toNat (beq_iff_eq.mp heq); omega
          · have hne : d.rFn.privBase ≠ d.rFn.numSlots := fun hh => heq (beq_iff_eq.mpr hh)
            have hne_nat := slot_toNat_ne_of_ne hne
            have heqf : (d.rFn.privBase == d.rFn.numSlots) = false := Bool.eq_false_iff.mpr heq
            simp only [heqf, Bool.false_eq_true, ↓reduceIte]
            have := hpb1.2; omega
    · rw [decide_eq_false h65] at h
      simp only [Bool.not_false, ↓reduceIte] at h; cases h
  · simp only [rFn] at hpb
    have hpbf : (decide ((R.fns[idx]'hidx).arity.toNat ≤ (R.fns[idx]'hidx).privBase.toNat) &&
        decide ((R.fns[idx]'hidx).privBase.toNat ≤ (R.fns[idx]'hidx).numSlots.toNat)) = false :=
      Bool.eq_false_iff.mpr hpb
    simp only [hpbf, Bool.not_false, ↓reduceIte] at h; cases h

theorem loop_inv :
    LoopInv d.useWin d.slice d.targets d.rFn.privBase d.scratch 0
      (Array.mkEmpty d.slice.size) (Array.replicate d.slice.size 0) d.rawOut d.pcMap :=
  lowerSliceLoop_inv d.useWin d.slice d.targets d.rFn.privBase d.scratch
    d.slice.size 0 (Array.mkEmpty d.slice.size) (Array.replicate d.slice.size 0) {}
    (Nat.le_refl _) (by simp)

theorem scratch_lt_of_needs {k : Nat} (hk : k < d.slice.size)
    (hneed : needsScratch (d.slice[k]'hk) = true) :
    d.scratch.toNat < d.ns'.toNat := by
  apply d.basic_props.2.2.2.2.1
  rw [Array.any_eq_true]
  exact ⟨k, hk, hneed⟩

theorem privFree_at_nonWin (hwf : R.wf = true) {k : Nat} (hk : k < d.slice.size)
    (hchk : IsChunkAt d.useWin d.slice d.targets d.rFn.privBase k)
    (hnoWin : d.useWin = false ∨ tryWindow d.slice d.targets d.rFn.privBase k = none) :
    (d.slice[k]'hk).privFree R.fns { d.rFn with privBase := d.scratch } = true := by
  cases hu : d.useWin
  · simp only [scratch, hu, Bool.false_eq_true, ↓reduceIte]
    have hmem_fn : R.fns[idx]'hidx ∈ R.fns.toList :=
      Array.mem_toList_iff.mpr (Array.getElem_mem hidx)
    have hprops := prog_wf_fn_props hwf hmem_fn
    have hk_cl : k < d.rFn.codeLen.toNat := by simpa [slice, extractSlice_size] using hk
    obtain ⟨ins, hget, hwf_ins⟩ := wfRange_getElem d.rFn.entry.toNat d.rFn.codeLen.toNat
      (d.rFn.entry.toNat + k) hprops.2.2.2.2.2 (by omega) (by omega)
    have hget2 := extractSlice_code_getElem? hprops.2.2.1 hk_cl
    change R.code[(R.fns[idx]'hidx).entry.toNat + k]? = some ins at hget
    rw [hget] at hget2; cases hget2
    exact privFree_of_wf hwf_ins
  · rcases hnoWin with hfalse | hnone
    · rw [hu] at hfalse; cases hfalse
    · simp only [scratch, hu, ↓reduceIte]
      have hpriv : fnPrivOk R.fns d.rFn d.slice d.targets = true := hu
      unfold fnPrivOk at hpriv
      simp only [Bool.and_eq_true] at hpriv
      rw [hu] at hchk
      exact isChunkAt_privFree hpriv.2 hchk hk hnone

end FnLowerData

/-- Complete unpacked lowering context for `RB64.lower R = .ok P`. -/
structure LowerCtx (R : RB64.Prog) (P : FastInterp.Prog) where
  hwf : R.wf = true
  lowered : Array (Array FastInterp.Instr × UInt16 × WindowStats)
  hlow_sz : lowered.size = R.fns.size
  hlow_fn : ∀ idx (hidx : idx < R.fns.size),
    lowerFnSlice0 R.fns idx (R.fns[idx]'hidx) (extractSlice R.code (R.fns[idx]'hidx)) =
      .ok (lowered[idx]'(by omega))
  htot : lowered.foldl (fun acc p => acc + p.1.size) 0 < 2 ^ 32
  hfns_lt : R.fns.size < 2 ^ 32
  hfnNames : P.fnNames = R.fnNames
  hfns_sz : P.fns.size = R.fns.size
  hcode_sz : P.code.size = lowered.foldl (fun acc p => acc + p.1.size) 0
  hpack : ∀ idx (hidx : idx < R.fns.size),
    let fn := R.fns[idx]'hidx
    let lo := lowered[idx]'(by omega)
    let ent := prefixLoweredSize lowered idx
    P.fns[idx]? = some (fn.toFI (UInt32.ofNat ent) (UInt32.ofNat lo.1.size) lo.2.1) ∧
    ∀ m (hm : m < lo.1.size),
      P.code[ent + m]? = some ((FastInterp.remapFnSlice lo.1 0 ent)[m]'(by
        rw [remapFnSlice_size]; exact hm))

def lowerCtx_of_lower {R : RB64.Prog} {P : FastInterp.Prog}
    (hwf : R.wf = true) (hl : RB64.lower R = .ok P) : LowerCtx R P := by
  unfold RB64.lower at hl
  cases hws : lowerWithStats R with
  | error e => rw [hws] at hl; cases hl
  | ok pair =>
    rw [hws] at hl
    have hP : P = pair.1 := by simpa [Except.map] using hl.symm
    subst hP
    unfold lowerWithStats at hws
    simp only [hwf, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hws
    cases hloop : lowerWithStats.loop R 0 (Array.mkEmpty R.fns.size) with
    | error e => rw [hloop] at hws; cases hws
    | ok lowered =>
      rw [hloop] at hws
      have hlinv := lowerWithStats_loop_inv R R.fns.size 0
        (Array.mkEmpty R.fns.size) lowered (Nat.le_refl _) (Nat.zero_le _) rfl
        (fun _ hj => by omega) hloop
      unfold packLoweredSlices at hws
      dsimp only at hws
      split at hws
      · cases hws
      · next hguard =>
        have hguard' : lowered.foldl (fun acc p => acc + p.1.size) 0 < 2 ^ 32 ∧
            R.fns.size < 2 ^ 32 := by
          simp only [Bool.not_eq_true', Bool.and_eq_false_iff, not_or] at hguard
          exact ⟨by cases hc : decide (lowered.foldl (fun acc p => acc + p.1.size) 0 < 2 ^ 32) <;>
              simp_all,
            by cases hc : decide (R.fns.size < 2 ^ 32) <;> simp_all⟩
        cases hws
        have hgo := packLoweredSlices_go_inv R.fnNames R.fns lowered hlinv.1 hguard'.1
          R.fns.size 0 (Array.mkEmpty (lowered.foldl (fun acc p => acc + p.1.size) 0))
          (Array.mkEmpty R.fns.size) {}
          (Nat.le_refl _) (Nat.zero_le _) rfl rfl (fun _ hj => by omega)
        exact ⟨hwf, lowered, hlinv.1, fun idx hidx => hlinv.2 idx hidx (hlinv.1 ▸ hidx),
          hguard'.1, hguard'.2, hgo.1, hgo.2.1, hgo.2.2.1, hgo.2.2.2⟩

namespace LowerCtx

variable {R : RB64.Prog} {P : FastInterp.Prog} (ctx : LowerCtx R P)
include ctx

@[expose] def fnData {idx : Nat} (hidx : idx < R.fns.size) : FnLowerData R idx hidx :=
  let lo := ctx.lowered[idx]'(ctx.hlow_sz ▸ hidx)
  ⟨lo.1, lo.2.1, lo.2.2, ctx.hlow_fn idx hidx⟩

@[expose] def pFn {idx : Nat} (hidx : idx < R.fns.size) : FastInterp.FnInfo :=
  P.fns[idx]'(ctx.hfns_sz ▸ hidx)

@[expose] def fnEntry {idx : Nat} (_hidx : idx < R.fns.size) : Nat :=
  prefixLoweredSize ctx.lowered idx

theorem fnEntry_add_le {idx : Nat} (hidx : idx < R.fns.size) :
    ctx.fnEntry hidx + (ctx.fnData hidx).sl0.size ≤ P.code.size := by
  have hlow_sz := ctx.hlow_sz
  rw [ctx.hcode_sz]
  have hsucc := prefixLoweredSize_succ ctx.lowered (i := idx) (by omega)
  have hle := prefixLoweredSize_le_tot ctx.lowered (i := idx + 1) (by omega)
  dsimp only [fnEntry, fnData]
  omega

theorem pFn_fields {idx : Nat} (hidx : idx < R.fns.size) :
    (ctx.pFn hidx).entry.toNat = ctx.fnEntry hidx ∧
    (ctx.pFn hidx).codeLen.toNat = (ctx.fnData hidx).sl0.size ∧
    (ctx.pFn hidx).arity = (R.fns[idx]'hidx).arity ∧
    (ctx.pFn hidx).retCount = (R.fns[idx]'hidx).retCount ∧
    (ctx.pFn hidx).numSlots = (ctx.fnData hidx).ns' := by
  have hp0 := (ctx.hpack idx hidx).1
  rw [Array.getElem?_eq_getElem (ctx.hfns_sz ▸ hidx), Option.some.injEq] at hp0
  have hle := ctx.fnEntry_add_le hidx
  have hcsz : P.code.size < 2 ^ 32 := ctx.hcode_sz ▸ ctx.htot
  have h32 : UInt32.size = 2 ^ 32 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change (P.fns[idx]'(ctx.hfns_sz ▸ hidx)).entry.toNat = _
    rw [hp0]; dsimp only [RB64.FnInfo.toFI, fnEntry]
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by dsimp only [fnEntry] at hle; omega)]
  · change (P.fns[idx]'(ctx.hfns_sz ▸ hidx)).codeLen.toNat = _
    rw [hp0]; dsimp only [RB64.FnInfo.toFI, fnData]
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by dsimp only [fnData] at hle; omega)]
  · change (P.fns[idx]'(ctx.hfns_sz ▸ hidx)).arity = _; rw [hp0]; rfl
  · change (P.fns[idx]'(ctx.hfns_sz ▸ hidx)).retCount = _; rw [hp0]; rfl
  · change (P.fns[idx]'(ctx.hfns_sz ▸ hidx)).numSlots = _; rw [hp0]; rfl

theorem fnsCompat : FnsCompat R.fns P.fns := by
  intro idx rInfo hget
  have hidx : idx < R.fns.size := by
    cases Nat.lt_or_ge idx R.fns.size with
    | inl h => exact h
    | inr h => rw [Array.getElem?_eq_none h] at hget; cases hget
  rw [Array.getElem?_eq_getElem hidx, Option.some.injEq] at hget
  subst hget
  have hf := ctx.pFn_fields hidx
  exact ⟨ctx.pFn hidx, Array.getElem?_eq_getElem (ctx.hfns_sz ▸ hidx), hf.2.2.1, hf.2.2.2.1⟩

/-- Combined per-function instruction remapper (`remapInstr` followed by `remapFnSlice`). -/
@[expose] def fnRemap {idx : Nat} (hidx : idx < R.fns.size) (ins : FastInterp.Instr) :
    FastInterp.Instr :=
  let d := ctx.fnData hidx
  let ins0 := FastInterp.remapInstr d.pcMap d.rFn.entry.toNat 0 ins
  let ent := ctx.fnEntry hidx
  if 0 == ent then ins0
  else
    match FastInterp.jmpTgtLocal? 0 d.sl0.size ins0 with
    | some tOff => FastInterp.jmpSetTgt ins0 (UInt32.ofNat (ent + tOff))
    | none => ins0

/-- Combined per-function target PC remapper. -/
@[expose] def fnRemapTgt {idx : Nat} (hidx : idx < R.fns.size) (tgt : UInt32) : UInt32 :=
  let d := ctx.fnData hidx
  UInt32.ofNat (ctx.fnEntry hidx + d.pcMap.getD (tgt.toNat - d.rFn.entry.toNat) 0)

theorem fnRemapTgt_toNat {idx : Nat} (hidx : idx < R.fns.size) {tgt : UInt32}
    (htr : RB64.tgtInRange (R.fns[idx]'hidx) tgt = true) :
    let d := ctx.fnData hidx
    (ctx.fnRemapTgt hidx tgt).toNat =
      ctx.fnEntry hidx + d.pcMap.getD (tgt.toNat - d.rFn.entry.toNat) 0 ∧
    d.pcMap.getD (tgt.toNat - d.rFn.entry.toNat) 0 < d.rawOut.size ∧
    FastInterp.tgtInRange (ctx.pFn hidx) (ctx.fnRemapTgt hidx tgt) = true := by
  simp only [RB64.tgtInRange, Bool.and_eq_true, decide_eq_true_eq] at htr
  let d := ctx.fnData hidx
  have hrFn_eq : d.rFn = R.fns[idx]'hidx := rfl
  have hlt_sl : tgt.toNat - d.rFn.entry.toNat < d.slice.size := by
    dsimp only [d, FnLowerData.slice]; rw [extractSlice_size, hrFn_eq]; omega
  have hpm_lt : d.pcMap.getD (tgt.toNat - d.rFn.entry.toNat) 0 < d.rawOut.size :=
    d.loop_inv.pm_lt _ (Nat.zero_le _) hlt_sl
  have hsl0_sz : d.sl0.size = d.rawOut.size := by rw [d.basic_props.2.2.2.2.2]; simp
  have hle : ctx.fnEntry hidx + d.sl0.size ≤ P.code.size := ctx.fnEntry_add_le hidx
  have hcsz : P.code.size < 2 ^ 32 := ctx.hcode_sz ▸ ctx.htot
  have h32 : UInt32.size = 2 ^ 32 := rfl
  have htonat : (ctx.fnRemapTgt hidx tgt).toNat =
      ctx.fnEntry hidx + d.pcMap.getD (tgt.toNat - d.rFn.entry.toNat) 0 := by
    dsimp only [fnRemapTgt]
    change (UInt32.ofNat (ctx.fnEntry hidx +
      d.pcMap.getD (tgt.toNat - d.rFn.entry.toNat) 0)).toNat = _
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hpf := ctx.pFn_fields hidx
  refine ⟨htonat, hpm_lt, ?_⟩
  simp only [FastInterp.tgtInRange, Bool.and_eq_true, decide_eq_true_eq, hpf.1, hpf.2.1, htonat]
  change ctx.fnEntry hidx ≤ ctx.fnEntry hidx + d.pcMap.getD (tgt.toNat - d.rFn.entry.toNat) 0 ∧
    ctx.fnEntry hidx + d.pcMap.getD (tgt.toNat - d.rFn.entry.toNat) 0 <
      ctx.fnEntry hidx + d.sl0.size
  omega

theorem fnRemap_compat {idx : Nat} (hidx : idx < R.fns.size) :
    RemapCompatOn (fun t => RB64.tgtInRange (R.fns[idx]'hidx) t = true)
      (ctx.fnRemap hidx) (ctx.fnRemapTgt hidx) := by
  intro ins
  let d := ctx.fnData hidx
  have hsl0_sz : d.sl0.size = d.rawOut.size := by rw [d.basic_props.2.2.2.2.2]; simp
  have hle : ctx.fnEntry hidx + d.sl0.size ≤ P.code.size := ctx.fnEntry_add_le hidx
  have hcsz : P.code.size < 2 ^ 32 := ctx.hcode_sz ▸ ctx.htot
  have h32 : UInt32.size = 2 ^ 32 := rfl
  constructor
  · intro hnone
    dsimp only [fnRemap]
    rw [remapInstr_nonTgt _ _ _ hnone]
    split
    · rfl
    · simp [FastInterp.jmpTgtLocal?, hnone]
  · intro tgt htgt htr
    dsimp only [fnRemap]
    rw [remapInstr_tgt _ _ _ htgt, Nat.zero_add]
    have hpm_lt : d.pcMap.getD (tgt.toNat - d.rFn.entry.toNat) 0 < d.rawOut.size :=
      (ctx.fnRemapTgt_toNat hidx htr).2.1
    have ht0_nat : (UInt32.ofNat (d.pcMap.getD (tgt.toNat - d.rFn.entry.toNat) 0)).toNat =
        d.pcMap.getD (tgt.toNat - d.rFn.entry.toNat) 0 := by
      rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    split
    · next h0 =>
      have h0' : ctx.fnEntry hidx = 0 := (beq_iff_eq.mp h0).symm
      dsimp only [fnRemapTgt]; rw [h0', Nat.zero_add]
    · have hjmp : FastInterp.instrTgt? (FastInterp.jmpSetTgt ins
          (UInt32.ofNat (d.pcMap.getD (tgt.toNat - d.rFn.entry.toNat) 0))) =
          some (UInt32.ofNat (d.pcMap.getD (tgt.toNat - d.rFn.entry.toNat) 0)) := by
        cases ins <;> simp only [FastInterp.instrTgt?] at htgt <;> cases htgt <;> rfl
      have hpm_lt_sl0 : d.pcMap.getD (tgt.toNat - d.rFn.entry.toNat) 0 < d.sl0.size := by omega
      have hloc : FastInterp.jmpTgtLocal? 0 d.sl0.size
          (FastInterp.jmpSetTgt ins
            (UInt32.ofNat (d.pcMap.getD (tgt.toNat - d.rFn.entry.toNat) 0))) =
          some (d.pcMap.getD (tgt.toNat - d.rFn.entry.toNat) 0) := by
        simp only [FastInterp.jmpTgtLocal?, hjmp, ht0_nat, Nat.sub_zero, ge_iff_le,
          Nat.zero_le, decide_true, Bool.true_and, hpm_lt_sl0, ↓reduceIte]
      dsimp only [d] at hloc
      rw [hloc]; dsimp only
      have htwice : ∀ x t1 t2, FastInterp.jmpSetTgt (FastInterp.jmpSetTgt x t1) t2 =
          FastInterp.jmpSetTgt x t2 := fun x _ _ => by cases x <;> rfl
      rw [htwice]; rfl

theorem code_get_remapped {idx : Nat} (hidx : idx < R.fns.size) {m : Nat}
    (hm : m < (ctx.fnData hidx).rawOut.size) :
    P.code[ctx.fnEntry hidx + m]? =
      some (ctx.fnRemap hidx ((ctx.fnData hidx).rawOut[m]'hm)) := by
  let d := ctx.fnData hidx
  have hsl0_eq : d.sl0 = d.rawOut.map (FastInterp.remapInstr d.pcMap d.rFn.entry.toNat 0) :=
    d.basic_props.2.2.2.2.2
  have hm' : m < d.sl0.size := by rw [hsl0_eq, Array.size_map]; exact hm
  have hp := (ctx.hpack idx hidx).2 m hm'
  dsimp only [fnEntry]
  rw [hp, remapFnSlice_getElem (ctx.lowered[idx]'(ctx.hlow_sz ▸ hidx)).1 0 _ hm']
  dsimp only [fnRemap, fnEntry]
  have hget_sl0 : (ctx.lowered[idx]'(ctx.hlow_sz ▸ hidx)).1[m]'hm' =
      FastInterp.remapInstr d.pcMap d.rFn.entry.toNat 0 (d.rawOut[m]'hm) := by
    have : d.sl0[m]? =
        some (FastInterp.remapInstr d.pcMap d.rFn.entry.toNat 0 (d.rawOut[m]'hm)) := by
      rw [hsl0_eq, Array.getElem?_map, Array.getElem?_eq_getElem hm]; rfl
    rw [Array.getElem?_eq_getElem hm', Option.some.injEq] at this
    exact this
  congr 1
  rw [hget_sl0]
  rfl

theorem codeSlice_at_chunk {idx : Nat} (hidx : idx < R.fns.size) {k : Nat}
    (hk : k < (ctx.fnData hidx).slice.size)
    (hchk : IsChunkAt (ctx.fnData hidx).useWin (ctx.fnData hidx).slice
      (ctx.fnData hidx).targets (ctx.fnData hidx).rFn.privBase k) :
    let d := ctx.fnData hidx
    let fis := chunkFis d.useWin d.slice d.targets d.rFn.privBase d.scratch k hk
    FiCodeSliceAt P.code (ctx.fnEntry hidx + d.pcMap.getD k 0) (fis.map (ctx.fnRemap hidx)) := by
  dsimp only
  let d := ctx.fnData hidx
  have hca := d.loop_inv.chunk_at k hk hchk
  have hca1 : d.pcMap.getD k 0 +
      (chunkFis d.useWin d.slice d.targets d.rFn.privBase d.scratch k hk).length ≤ d.rawOut.size :=
    hca.1
  dsimp only [d] at hca1
  intro j hj
  rw [List.length_map] at hj
  have hpm_lt : d.pcMap.getD k 0 + j < d.rawOut.size := by dsimp only [d]; omega
  have hraw := hca.2.1 j hj
  rw [Array.getElem?_eq_getElem hpm_lt, List.getElem?_eq_getElem hj, Option.some.injEq] at hraw
  rw [Nat.add_assoc, ctx.code_get_remapped hidx hpm_lt, hraw,
    List.getElem?_map, List.getElem?_eq_getElem hj]; rfl

end LowerCtx

end LeanQbe.T.FastInterp.RB64
