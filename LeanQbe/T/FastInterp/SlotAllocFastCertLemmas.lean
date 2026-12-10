/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.SlotAllocWfLemmas
public import LeanQbe.T.FastInterp.Entry
import LeanQbe.T.FastInterp.FuseLiveLemmas

/-!
# Fast Copy-Prop Certificate Validator Soundness (`LeanQbe.T.FastInterp.SlotAllocFastCertLemmas`)

Soundness proof bridging the fast empty-row-aware validator `checkCopyPropCertFast` to the
dense certificate specification `checkCopyPropCert ... (padCert ns ns' cert)`.
-/

set_option autoImplicit false

namespace LeanQbe.T.FastInterp

open LeanQbe.T

public theorem array_getD_setIfInBounds_eq {α : Type} (xs : Array α) (i : Nat) (v d : α)
    (hi : i < xs.size) : (xs.setIfInBounds i v).getD i d = v := by
  simp [Array.setIfInBounds, hi, Array.getD]

public theorem array_getD_setIfInBounds_ne {α : Type} (xs : Array α) (i j : Nat) (v d : α)
    (hne : j ≠ i) : (xs.setIfInBounds i v).getD j d = xs.getD j d := by
  by_cases hi : i < xs.size
  · simp only [Array.setIfInBounds, hi, ↓reduceDIte, Array.getD, Array.size_set]
    by_cases hj : j < xs.size
    · simp [hj, hne.symm]
    · simp [hj]
  · simp [Array.setIfInBounds, hi]

public theorem array_size_setIfInBounds {α : Type} (xs : Array α) (i : Nat) (v : α) :
    (xs.setIfInBounds i v).size = xs.size := by
  by_cases hi : i < xs.size <;> simp [Array.setIfInBounds, hi]

public theorem any_isSome_false_getD {α : Type} (xs : Array (Option α)) {i : Nat}
    (hany : xs.any Option.isSome = false) (hi : i < xs.size) : xs.getD i none = none := by
  cases h : xs.getD i none with
  | none => rfl
  | some v =>
    have htr : xs.any Option.isSome = true := by
      rw [Array.any_iff_exists]
      simp only [Array.getD, hi, ↓reduceDIte] at h
      have hx : xs[i]'hi = some v := h
      exact ⟨i, hi, Nat.zero_le i, hi, by simp [hx]⟩
    rw [htr] at hany; cases hany

public theorem peKill_size (dst : Slot) (pe : Array (Option Slot)) :
    (peKill dst pe).size = pe.size := by
  unfold peKill; split <;> simp

public theorem peKillRange_size (base count : Nat) (pe : Array (Option Slot)) :
    (peKillRange base count pe).size = pe.size := by
  unfold peKillRange; split <;> simp

public theorem array_map_getD {α β : Type} (f : α → β) (xs : Array α) (d0 : α) (d1 : β)
    (i : Nat) (hi : i < xs.size) : (xs.map f).getD i d1 = f (xs.getD i d0) := by
  simp [Array.getD, hi]

public theorem array_range_getD (n i : Nat) (hi : i < n) :
    (Array.range n).getD i 0 = i := by
  simp [Array.getD, hi]

private theorem array_ext_getD {α : Type} [Inhabited α] (xs ys : Array α) (d : α)
    (hsz : xs.size = ys.size) (hget : ∀ i, i < xs.size → xs.getD i d = ys.getD i d) :
    xs = ys := by
  apply Array.ext hsz
  intro i hix hiy
  have h := hget i hix
  simp [Array.getD, hix, hiy] at h; exact h

private theorem replicate_any_isSome_false {α : Type} (n : Nat) :
    (Array.replicate n (none : Option α)).any Option.isSome = false := by
  cases h : (Array.replicate n (none : Option α)).any Option.isSome with
  | false => rfl
  | true => rw [Array.any_iff_exists] at h; rcases h with ⟨i, _, _, _, hm⟩; simp at hm

private theorem replicate_any_id_false (n : Nat) : (Array.replicate n false).any id = false := by
  cases h : (Array.replicate n false).any id with
  | false => rfl
  | true => rw [Array.any_iff_exists] at h; rcases h with ⟨i, _, _, _, hm⟩; simp at hm

private theorem any_bool_false_getD (xs : Array Bool) {i : Nat} (hany : xs.any id = false)
    (hi : i < xs.size) : xs.getD i false = false := by
  cases h : xs.getD i false with
  | false => rfl
  | true =>
    have : xs.any id = true := by
      rw [Array.any_iff_exists]
      exact ⟨i, hi, Nat.zero_le i, hi, by simpa [Array.getD, hi] using h⟩
    rw [this] at hany; cases hany

private theorem array_empty_any_isSome_false {α : Type} (xs : Array (Option α))
    (he : xs.isEmpty = true) : xs.any Option.isSome = false := by
  have h0 : xs.size = 0 := by simpa [Array.isEmpty] using he
  cases hy : xs.any Option.isSome
  · rfl
  · rw [Array.any_iff_exists] at hy; rcases hy with ⟨_, hi, _⟩; omega

private theorem empty_getD {α : Type} (xs : Array α) (he : xs.isEmpty = true) (i : Nat) (d : α) :
    xs.getD i d = d := by
  have h0 : xs.size = 0 := by simpa [Array.isEmpty] using he
  rw [Array.getD]; exact dite_eq_right (fun hlt => False.elim (by omega))

private theorem padOpt_of_size {α : Type} (sz : Nat) (xs : Array (Option α)) (h : xs.size = sz) :
    padOpt sz xs = xs := by unfold padOpt; simp [h]

private theorem padOpt_of_empty {α : Type} (sz : Nat) (xs : Array (Option α))
    (he : xs.isEmpty = true) : padOpt sz xs = Array.replicate sz none := by
  have h0 : xs.size = 0 := by simpa [Array.isEmpty] using he
  unfold padOpt; split
  · next hsz =>
    have hnsz : sz = 0 := by have := beq_iff_eq.mp hsz; omega
    subst hnsz; exact array_ext_getD _ _ none (by simp [h0]) (fun _ hi => by omega)
  · rfl

private theorem padOpt_size {α : Type} (sz : Nat) (xs : Array (Option α))
    (h : xs.isEmpty = true ∨ xs.size = sz) : (padOpt sz xs).size = sz := by
  rcases h with he | hs
  · rw [padOpt_of_empty sz xs he]; simp
  · rw [padOpt_of_size sz xs hs]; exact hs

private theorem padOpt_getD {α : Type} (sz : Nat) (xs : Array (Option α))
    (h : xs.isEmpty = true ∨ xs.size = sz) (i : Nat) :
    (padOpt sz xs).getD i none = xs.getD i none := by
  rcases h with he | hs
  · have h0 : xs.size = 0 := by simpa [Array.isEmpty] using he
    rw [padOpt_of_empty sz xs he]; simp [Array.getD, h0]
  · rw [padOpt_of_size sz xs hs]

private theorem padOpt_eq_ensureOpt {α : Type} (sz : Nat) (xs : Array (Option α)) :
    padOpt sz xs = ensureOpt sz xs := rfl

private theorem padBool_of_size (sz : Nat) (xs : Array Bool) (h : xs.size = sz) :
    padBool sz xs = xs := by unfold padBool; simp [h]

private theorem padBool_of_empty (sz : Nat) (xs : Array Bool) (he : xs.isEmpty = true) :
    padBool sz xs = Array.replicate sz false := by
  have h0 : xs.size = 0 := by simpa [Array.isEmpty] using he
  unfold padBool; split
  · next hsz =>
    have hnsz : sz = 0 := by have := beq_iff_eq.mp hsz; omega
    subst hnsz; exact array_ext_getD _ _ false (by simp [h0]) (fun _ hi => by omega)
  · rfl

private theorem padBool_size (sz : Nat) (xs : Array Bool)
    (h : xs.isEmpty = true ∨ xs.size = sz) : (padBool sz xs).size = sz := by
  rcases h with he | hs
  · rw [padBool_of_empty sz xs he]; simp
  · rw [padBool_of_size sz xs hs]; exact hs

private theorem padBool_getD (sz : Nat) (xs : Array Bool)
    (h : xs.isEmpty = true ∨ xs.size = sz) (i : Nat) :
    (padBool sz xs).getD i false = xs.getD i false := by
  rcases h with he | hs
  · have h0 : xs.size = 0 := by simpa [Array.isEmpty] using he
    rw [padBool_of_empty sz xs he]; simp [Array.getD, h0]
  · rw [padBool_of_size sz xs hs]

private theorem replicate_set_none {α : Type} (n idx : Nat) :
    (Array.replicate n (none : Option α)).setIfInBounds idx none = Array.replicate n none := by
  apply array_ext_getD _ _ none (by rw [array_size_setIfInBounds])
  intro i hi
  by_cases hid : i = idx
  · subst hid; rw [array_getD_setIfInBounds_eq _ _ _ _ (by simpa using hi)]; simp [Array.getD]
  · rw [array_getD_setIfInBounds_ne _ _ _ _ _ hid]

private theorem clearOptRange_size {α : Type} (b c : Nat) (xs : Array (Option α)) :
    (clearOptRange b c xs).size = xs.size := by
  unfold clearOptRange; split <;> simp

private theorem peKill_hsz (dst : Slot) (ns' : Nat) (pe : Array (Option Slot))
    (h : pe.isEmpty = true ∨ pe.size = ns') :
    (peKill dst pe).isEmpty = true ∨ (peKill dst pe).size = ns' := by
  rw [show (peKill dst pe).isEmpty = pe.isEmpty from by simp [Array.isEmpty, peKill_size],
    peKill_size]
  exact h

private theorem padOpt_clearOptRange {α : Type} (b c sz : Nat) (xs : Array (Option α))
    (h : xs.isEmpty = true ∨ xs.size = sz) :
    padOpt sz (if xs.isEmpty then xs else clearOptRange b c xs) =
      clearOptRange b c (padOpt sz xs) := by
  by_cases he : xs.isEmpty = true
  · rw [ite_eq_left he]; rw [padOpt_of_empty sz xs he]
    unfold clearOptRange
    have hfa : (Array.replicate sz (none : Option α)).any Option.isSome = false :=
      replicate_any_isSome_false sz
    simp only [hfa, Bool.not_false, ↓reduceIte]
  · have hs : xs.size = sz := h.resolve_left (by simp [he])
    rw [ite_eq_right he]
    rw [padOpt_of_size sz _ (by rw [clearOptRange_size, hs]), padOpt_of_size sz xs hs]

private theorem padOpt_peKill (dst : Slot) (ns' : Nat) (pe : Array (Option Slot))
    (h : pe.isEmpty = true ∨ pe.size = ns') :
    padOpt ns' (peKill dst pe) = peKill dst (padOpt ns' pe) := by
  by_cases he : pe.isEmpty = true
  · have hpk : peKill dst pe = pe := by
      unfold peKill; simp [array_empty_any_isSome_false pe he]
    rw [hpk, padOpt_of_empty ns' pe he]; unfold peKill
    have hfa : (Array.replicate ns' (none : Option Slot)).any Option.isSome = false :=
      replicate_any_isSome_false ns'
    simp only [hfa, Bool.not_false, ↓reduceIte]
  · have hs : pe.size = ns' := h.resolve_left (by simp [he])
    rw [padOpt_of_size ns' _ (by rw [peKill_size, hs]), padOpt_of_size ns' pe hs]

private theorem padOpt_peKillRange (b c ns' : Nat) (pe : Array (Option Slot))
    (h : pe.isEmpty = true ∨ pe.size = ns') :
    padOpt ns' (peKillRange b c pe) = peKillRange b c (padOpt ns' pe) := by
  by_cases he : pe.isEmpty = true
  · have hpk : peKillRange b c pe = pe := by
      unfold peKillRange; simp [array_empty_any_isSome_false pe he]
    rw [hpk, padOpt_of_empty ns' pe he]; unfold peKillRange
    have hfa : (Array.replicate ns' (none : Option Slot)).any Option.isSome = false :=
      replicate_any_isSome_false ns'
    simp only [hfa, Bool.not_false, ↓reduceIte]
  · have hs : pe.size = ns' := h.resolve_left (by simp [he])
    rw [padOpt_of_size ns' _ (by rw [peKillRange_size, hs]), padOpt_of_size ns' pe hs]

private theorem nextOutVCFast_spec (fns : Array FnInfo) (ns : Nat)
    (vc : Array (Option UInt64)) (ins : Instr) (h : vc.isEmpty = true ∨ vc.size = ns) :
    ((nextOutVCFast fns ns vc ins).isEmpty = true ∨ (nextOutVCFast fns ns vc ins).size = ns) ∧
      padOpt ns (nextOutVCFast fns ns vc ins) = nextOutVC fns (padOpt ns vc) ins := by
  unfold nextOutVCFast nextOutVC
  dsimp only
  have hvcf : (fun s : Slot => vc.getD s.toNat none) =
      (fun s : Slot => (padOpt ns vc).getD s.toNat none) :=
    funext fun s => (padOpt_getD ns vc h s.toNat).symm
  rw [← hvcf]; clear hvcf
  split
  · next i _ _ =>
    by_cases he : vc.isEmpty = true
    · rw [ite_eq_left he]
      exact ⟨Or.inl he, by rw [padOpt_of_empty ns vc he, replicate_set_none]⟩
    · have hs : vc.size = ns := h.resolve_left (by simp [he])
      rw [ite_eq_right he]
      have hsz : (vc.setIfInBounds i.toNat none).size = ns := by rw [array_size_setIfInBounds, hs]
      exact ⟨Or.inr hsz, by rw [padOpt_of_size ns _ hsz, padOpt_of_size ns vc hs]⟩
  · next fnIdx _ retB =>
    by_cases he : vc.isEmpty = true
    · rw [ite_eq_left he]
      refine ⟨Or.inl he, ?_⟩
      cases fns[fnIdx.toNat]? with
      | none => rfl
      | some callee =>
        have hc := padOpt_clearOptRange retB.toNat callee.retCount.toNat ns vc (Or.inl he)
        rw [ite_eq_left he] at hc; exact hc
    · have hs : vc.size = ns := h.resolve_left (by simp [he])
      rw [ite_eq_right he]
      cases fns[fnIdx.toNat]? with
      | none => exact ⟨Or.inr hs, by rw [padOpt_of_size ns vc hs]⟩
      | some callee =>
        have hsz : (clearOptRange retB.toNat callee.retCount.toNat vc).size = ns := by
          rw [clearOptRange_size, hs]
        exact ⟨Or.inr hsz, by rw [padOpt_of_size ns _ hsz, padOpt_of_size ns vc hs]⟩
  · next _ _ _ retB _ retCount =>
    by_cases he : vc.isEmpty = true
    · rw [ite_eq_left he]
      refine ⟨Or.inl he, ?_⟩
      have hc := padOpt_clearOptRange retB.toNat retCount.toNat ns vc (Or.inl he)
      rw [ite_eq_left he] at hc; exact hc
    · have hs : vc.size = ns := h.resolve_left (by simp [he])
      rw [ite_eq_right he]
      have hsz : (clearOptRange retB.toNat retCount.toNat vc).size = ns := by
        rw [clearOptRange_size, hs]
      exact ⟨Or.inr hsz, by rw [padOpt_of_size ns _ hsz, padOpt_of_size ns vc hs]⟩
  · cases instrDef1? ins with
    | some sd1 =>
      cases instrDef0? ins with
      | some sd0 =>
        dsimp only
        by_cases he : vc.isEmpty = true
        · rw [ite_eq_left he]
          exact ⟨Or.inl he, by
            rw [padOpt_of_empty ns vc he, replicate_set_none, replicate_set_none]⟩
        · have hs : vc.size = ns := h.resolve_left (by simp [he])
          rw [ite_eq_right he]
          have hsz :
              ((vc.setIfInBounds sd0.toNat none).setIfInBounds sd1.toNat none).size = ns := by
            rw [array_size_setIfInBounds, array_size_setIfInBounds, hs]
          exact ⟨Or.inr hsz, by rw [padOpt_of_size ns _ hsz, padOpt_of_size ns vc hs]⟩
      | none => exact ⟨h, rfl⟩
    | none =>
      cases instrDef0? ins with
      | some sd0 =>
        dsimp only
        cases hcv : evalConstInstr (fun s => vc.getD s.toNat none) ins with
        | some c =>
          have hsz : ((ensureOpt ns vc).setIfInBounds sd0.toNat (some c)).size = ns := by
            rw [array_size_setIfInBounds, ← padOpt_eq_ensureOpt, padOpt_size ns vc h]
          exact ⟨Or.inr hsz, by rw [padOpt_of_size ns _ hsz, ← padOpt_eq_ensureOpt]⟩
        | none =>
          by_cases he : vc.isEmpty = true
          · rw [ite_eq_left he]
            exact ⟨Or.inl he, by rw [padOpt_of_empty ns vc he, replicate_set_none]⟩
          · have hs : vc.size = ns := h.resolve_left (by simp [he])
            rw [ite_eq_right he]
            have hsz : (vc.setIfInBounds sd0.toNat none).size = ns := by
              rw [array_size_setIfInBounds, hs]
            exact ⟨Or.inr hsz, by rw [padOpt_of_size ns _ hsz, padOpt_of_size ns vc hs]⟩
      | none => exact ⟨h, rfl⟩

private theorem nextOutPhysFast_copy_spec (ns' : Nat) (d0 a' : Slot)
    (pc : Array (Option UInt64)) (pe : Array (Option Slot))
    (hpc : pc.isEmpty = true ∨ pc.size = ns') (hpe : pe.isEmpty = true ∨ pe.size = ns') :
    let root := (pe.getD a'.toNat none).getD a'
    let c? := match pc.getD a'.toNat none with
      | some c => some c
      | none => match pc.getD root.toNat none with
        | some c => some c
        | none => if d0 == root then pc.getD d0.toNat none else none
    let pc' := match c? with
      | some c => (ensureOpt ns' pc).setIfInBounds d0.toNat (some c)
      | none => if pc.isEmpty then pc else pc.setIfInBounds d0.toNat none
    let pe' := if d0 == root then pe
      else (ensureOpt ns' (peKill d0 pe)).setIfInBounds d0.toNat (some root)
    let pcP := padOpt ns' pc
    let peP := padOpt ns' pe
    let rootP := (peP.getD a'.toNat none).getD a'
    let c?P := match pcP.getD a'.toNat none with
      | some c => some c
      | none => match pcP.getD rootP.toNat none with
        | some c => some c
        | none => if d0 == rootP then pcP.getD d0.toNat none else none
    (pc'.isEmpty = true ∨ pc'.size = ns') ∧ (pe'.isEmpty = true ∨ pe'.size = ns') ∧
      (padOpt ns' pc', padOpt ns' pe') =
        (pcP.setIfInBounds d0.toNat c?P,
         if d0 == rootP then peP
         else (peKill d0 peP).setIfInBounds d0.toNat (some rootP)) := by
  have hpe' := peKill_hsz d0 ns' pe hpe
  have hroot : (padOpt ns' pe).getD a'.toNat none = pe.getD a'.toNat none :=
    padOpt_getD ns' pe hpe a'.toNat
  have hpa : (padOpt ns' pc).getD a'.toNat none = pc.getD a'.toNat none :=
    padOpt_getD ns' pc hpc a'.toNat
  have hpr : (padOpt ns' pc).getD ((pe.getD a'.toNat none).getD a').toNat none =
      pc.getD ((pe.getD a'.toNat none).getD a').toNat none :=
    padOpt_getD ns' pc hpc _
  have hpd : (padOpt ns' pc).getD d0.toNat none = pc.getD d0.toNat none :=
    padOpt_getD ns' pc hpc d0.toNat
  refine ⟨?_, ?_, Prod.ext ?_ ?_⟩
  · split
    · exact Or.inr (by rw [array_size_setIfInBounds, ← padOpt_eq_ensureOpt, padOpt_size ns' pc hpc])
    · by_cases he : pc.isEmpty = true
      · rw [ite_eq_left he]; exact hpc
      · have hs := hpc.resolve_left (by simp [he])
        rw [ite_eq_right he]; exact Or.inr (by rw [array_size_setIfInBounds, hs])
  · by_cases hdr : (d0 == (pe.getD a'.toNat none).getD a') = true
    · simp only [hdr, ↓reduceIte]; exact hpe
    · simp only [hdr, Bool.false_eq_true, ↓reduceIte]
      exact Or.inr (by rw [array_size_setIfInBounds, ← padOpt_eq_ensureOpt, padOpt_size ns' _ hpe'])
  · dsimp only; rw [hroot, hpa, hpr, hpd]
    cases hc : match pc.getD a'.toNat none with
      | some c => some c
      | none => match pc.getD ((pe.getD a'.toNat none).getD a').toNat none with
        | some c => some c
        | none => if d0 == (pe.getD a'.toNat none).getD a' then pc.getD d0.toNat none else none with
    | some c =>
      have hsz : ((ensureOpt ns' pc).setIfInBounds d0.toNat (some c)).size = ns' := by
        rw [array_size_setIfInBounds, ← padOpt_eq_ensureOpt, padOpt_size ns' pc hpc]
      rw [padOpt_of_size ns' _ hsz, ← padOpt_eq_ensureOpt]
    | none =>
      by_cases he : pc.isEmpty = true
      · rw [ite_eq_left he, padOpt_of_empty ns' pc he, replicate_set_none]
      · have hs := hpc.resolve_left (by simp [he])
        have hsz : (pc.setIfInBounds d0.toNat none).size = ns' := by
          rw [array_size_setIfInBounds, hs]
        rw [ite_eq_right he, padOpt_of_size ns' _ hsz, padOpt_of_size ns' pc hs]
  · dsimp only; rw [hroot]
    by_cases hdr : (d0 == (pe.getD a'.toNat none).getD a') = true
    · simp only [hdr, ↓reduceIte]
    · simp only [hdr, Bool.false_eq_true, ↓reduceIte]
      have hsz : ((ensureOpt ns' (peKill d0 pe)).setIfInBounds d0.toNat
          (some ((pe.getD a'.toNat none).getD a'))).size = ns' := by
        rw [array_size_setIfInBounds, ← padOpt_eq_ensureOpt, padOpt_size ns' _ hpe']
      rw [padOpt_of_size ns' _ hsz, ← padOpt_eq_ensureOpt, padOpt_peKill d0 ns' pe hpe]

private theorem nextOutPhysFast_spec (fns : Array FnInfo) (ns' : Nat)
    (pc : Array (Option UInt64)) (pe : Array (Option Slot)) (ins' : Instr)
    (hpc : pc.isEmpty = true ∨ pc.size = ns') (hpe : pe.isEmpty = true ∨ pe.size = ns') :
    let r := nextOutPhysFast fns ns' pc pe ins'
    (r.1.isEmpty = true ∨ r.1.size = ns') ∧ (r.2.isEmpty = true ∨ r.2.size = ns') ∧
      (padOpt ns' r.1, padOpt ns' r.2) = nextOutPhys fns (padOpt ns' pc) (padOpt ns' pe) ins' := by
  unfold nextOutPhysFast nextOutPhys
  split
  · next d0 imm =>
    have hpc' : ((ensureOpt ns' pc).setIfInBounds d0.toNat (some imm)).size = ns' := by
      rw [array_size_setIfInBounds, ← padOpt_eq_ensureOpt, padOpt_size ns' pc hpc]
    have hpc_get : (padOpt ns' pc).getD d0.toNat none = pc.getD d0.toNat none :=
      padOpt_getD ns' pc hpc d0.toNat
    refine ⟨Or.inr hpc', ?_, Prod.ext ?_ ?_⟩
    · by_cases heq : (pc.getD d0.toNat none == some imm) = true
      · rw [ite_eq_left heq]; exact hpe
      · rw [ite_eq_right heq]; exact peKill_hsz d0 ns' pe hpe
    · rw [padOpt_of_size ns' _ hpc', ← padOpt_eq_ensureOpt]
    · rw [hpc_get]
      by_cases heq : (pc.getD d0.toNat none == some imm) = true
      · simp only [heq, ↓reduceIte]
      · simp only [heq, Bool.false_eq_true, ↓reduceIte, padOpt_peKill d0 ns' pe hpe]
  · next d0 a' => exact nextOutPhysFast_copy_spec ns' d0 a' pc pe hpc hpe
  · next d0 a' => exact nextOutPhysFast_copy_spec ns' d0 a' pc pe hpc hpe
  · next fnIdx _ retB =>
    by_cases hboth : pc.isEmpty = true ∧ pe.isEmpty = true
    · rw [ite_eq_left (by simp [hboth.1, hboth.2])]
      refine ⟨hpc, hpe, ?_⟩
      cases fns[fnIdx.toNat]? with
      | none => rfl
      | some callee =>
        have hc := padOpt_clearOptRange retB.toNat callee.retCount.toNat ns' pc (Or.inl hboth.1)
        rw [ite_eq_left hboth.1] at hc
        have hpk : peKillRange retB.toNat callee.retCount.toNat pe = pe := by
          unfold peKillRange; simp [array_empty_any_isSome_false pe hboth.2]
        have hp := padOpt_peKillRange retB.toNat callee.retCount.toNat ns' pe (Or.inl hboth.2)
        rw [hpk] at hp
        exact Prod.ext hc hp
    · have hne : (pc.isEmpty && pe.isEmpty) = false := by
        cases h1 : pc.isEmpty <;> cases h2 : pe.isEmpty <;> simp_all
      rw [ite_eq_right (by simp [hne])]
      cases fns[fnIdx.toNat]? with
      | none => exact ⟨hpc, hpe, rfl⟩
      | some callee =>
        have hc := padOpt_clearOptRange retB.toNat callee.retCount.toNat ns' pc hpc
        have hp := padOpt_peKillRange retB.toNat callee.retCount.toNat ns' pe hpe
        refine ⟨?_, ?_, Prod.ext ?_ hp⟩
        · by_cases hec : pc.isEmpty = true
          · unfold clearOptRange; simp [array_empty_any_isSome_false pc hec, hec]
          · right; rw [clearOptRange_size]; exact hpc.resolve_left (by simp [hec])
        · rw [show (peKillRange _ _ pe).isEmpty = pe.isEmpty from by
              simp [Array.isEmpty, peKillRange_size],
            peKillRange_size]; exact hpe
        · by_cases hec : pc.isEmpty = true
          · rw [ite_eq_left hec] at hc; unfold clearOptRange
            simp only [array_empty_any_isSome_false pc hec, Bool.not_false, ↓reduceIte]
            exact hc
          · rw [ite_eq_right hec] at hc; exact hc
  · next _ _ _ retB _ retCount =>
    by_cases hboth : pc.isEmpty = true ∧ pe.isEmpty = true
    · rw [ite_eq_left (by simp [hboth.1, hboth.2])]
      refine ⟨hpc, hpe, ?_⟩
      have hc := padOpt_clearOptRange retB.toNat retCount.toNat ns' pc (Or.inl hboth.1)
      rw [ite_eq_left hboth.1] at hc
      have hpk : peKillRange retB.toNat retCount.toNat pe = pe := by
        unfold peKillRange; simp [array_empty_any_isSome_false pe hboth.2]
      have hp := padOpt_peKillRange retB.toNat retCount.toNat ns' pe (Or.inl hboth.2)
      rw [hpk] at hp
      exact Prod.ext hc hp
    · have hne : (pc.isEmpty && pe.isEmpty) = false := by
        cases h1 : pc.isEmpty <;> cases h2 : pe.isEmpty <;> simp_all
      rw [ite_eq_right (by simp [hne])]
      have hc := padOpt_clearOptRange retB.toNat retCount.toNat ns' pc hpc
      have hp := padOpt_peKillRange retB.toNat retCount.toNat ns' pe hpe
      refine ⟨?_, ?_, Prod.ext ?_ hp⟩
      · by_cases hec : pc.isEmpty = true
        · unfold clearOptRange; simp [array_empty_any_isSome_false pc hec, hec]
        · right; rw [clearOptRange_size]; exact hpc.resolve_left (by simp [hec])
      · rw [show (peKillRange _ _ pe).isEmpty = pe.isEmpty from by
            simp [Array.isEmpty, peKillRange_size],
          peKillRange_size]; exact hpe
      · by_cases hec : pc.isEmpty = true
        · rw [ite_eq_left hec] at hc; unfold clearOptRange
          simp only [array_empty_any_isSome_false pc hec, Bool.not_false, ↓reduceIte]
          exact hc
        · rw [ite_eq_right hec] at hc; exact hc
  · dsimp only
    cases instrDef1? ins' with
    | some d1 =>
      cases instrDef0? ins' with
      | some d0 =>
        dsimp only
        refine ⟨?_, ?_, Prod.ext ?_ ?_⟩
        · by_cases he : pc.isEmpty = true
          · rw [ite_eq_left he]; exact hpc
          · have hs := hpc.resolve_left (by simp [he])
            rw [ite_eq_right he]
            exact Or.inr (by rw [array_size_setIfInBounds, array_size_setIfInBounds, hs])
        · by_cases he : pe.isEmpty = true
          · rw [ite_eq_left he]; exact hpe
          · rw [ite_eq_right he]; exact peKill_hsz d1 ns' _ (peKill_hsz d0 ns' pe hpe)
        · dsimp only
          by_cases he : pc.isEmpty = true
          · rw [ite_eq_left he, padOpt_of_empty ns' pc he, replicate_set_none, replicate_set_none]
          · have hs := hpc.resolve_left (by simp [he])
            have hsz :
                ((pc.setIfInBounds d0.toNat none).setIfInBounds d1.toNat none).size = ns' := by
              rw [array_size_setIfInBounds, array_size_setIfInBounds, hs]
            rw [ite_eq_right he, padOpt_of_size ns' _ hsz, padOpt_of_size ns' pc hs]
        · dsimp only
          by_cases he : pe.isEmpty = true
          · rw [ite_eq_left he]
            have h1 := padOpt_peKill d0 ns' pe (Or.inl he)
            have h2 := padOpt_peKill d1 ns' (peKill d0 pe) (peKill_hsz d0 ns' pe (Or.inl he))
            have hpk0 : peKill d0 pe = pe := by
              unfold peKill; simp [array_empty_any_isSome_false pe he]
            have hpk1 : peKill d1 pe = pe := by
              unfold peKill; simp [array_empty_any_isSome_false pe he]
            rw [hpk0] at h1 h2; rw [hpk1] at h2
            calc padOpt ns' pe = peKill d1 (padOpt ns' pe) := h2
              _ = peKill d1 (peKill d0 (padOpt ns' pe)) := congrArg (peKill d1) h1
          · have hs := hpe.resolve_left (by simp [he])
            have hsz : (peKill d1 (peKill d0 pe)).size = ns' := by
              rw [peKill_size, peKill_size, hs]
            rw [ite_eq_right he, padOpt_of_size ns' _ hsz, padOpt_of_size ns' pe hs]
      | none => exact ⟨hpc, hpe, rfl⟩
    | none =>
      cases instrDef0? ins' with
      | some d0 =>
        dsimp only
        refine ⟨?_, peKill_hsz d0 ns' pe hpe, Prod.ext ?_ (padOpt_peKill d0 ns' pe hpe)⟩
        · by_cases he : pc.isEmpty = true
          · rw [ite_eq_left he]; exact hpc
          · have hs := hpc.resolve_left (by simp [he])
            rw [ite_eq_right he]; exact Or.inr (by rw [array_size_setIfInBounds, hs])
        · by_cases he : pc.isEmpty = true
          · rw [ite_eq_left he, padOpt_of_empty ns' pc he, replicate_set_none]
          · have hs := hpc.resolve_left (by simp [he])
            have hsz : (pc.setIfInBounds d0.toNat none).size = ns' := by
              rw [array_size_setIfInBounds, hs]
            rw [ite_eq_right he, padOpt_of_size ns' _ hsz, padOpt_of_size ns' pc hs]
      | none => exact ⟨hpc, hpe, rfl⟩

private theorem stepMovIPrefixFast_eq (pre : Array Instr) (ns' : Nat) :
    ∀ fuel j pc pe touched,
      (pc.isEmpty = true ∨ pc.size = ns') → (pe.isEmpty = true ∨ pe.size = ns') →
      let r := stepMovIPrefixFast pre ns' j fuel pc pe touched
      (r.2.1.isEmpty = true ∨ r.2.1.size = ns') ∧
      (r.2.2.1.isEmpty = true ∨ r.2.2.1.size = ns') ∧
      (r.1, padOpt ns' r.2.1, padOpt ns' r.2.2.1, r.2.2.2) =
        stepMovIPrefix pre j fuel (padOpt ns' pc) (padOpt ns' pe) touched
  | 0, _, _, _, _, hpc, hpe => ⟨hpc, hpe, rfl⟩
  | f + 1, j, pc, pe, touched, hpc, hpe => by
    simp only [stepMovIPrefixFast, stepMovIPrefix]
    cases hpre : pre[j]? with
    | none => exact ⟨hpc, hpe, rfl⟩
    | some ins =>
      cases ins with
      | movI dst imm =>
        have hpc' : ((ensureOpt ns' pc).setIfInBounds dst.toNat (some imm)).size = ns' := by
          rw [array_size_setIfInBounds, ← padOpt_eq_ensureOpt, padOpt_size ns' pc hpc]
        have hpe' : (if pc.getD dst.toNat none == some imm then pe else peKill dst pe).isEmpty =
            true ∨
            (if pc.getD dst.toNat none == some imm then pe else peKill dst pe).size = ns' := by
          by_cases heq : (pc.getD dst.toNat none == some imm) = true
          · rw [ite_eq_left heq]; exact hpe
          · rw [ite_eq_right heq]; exact peKill_hsz dst ns' pe hpe
        have ih := stepMovIPrefixFast_eq pre ns' f (j + 1) _ _
          (touched.setIfInBounds dst.toNat true)
          (Or.inr hpc') hpe'
        dsimp only
        rw [padOpt_getD ns' pc hpc dst.toNat]
        by_cases heq : (pc.getD dst.toNat none == some imm) = true
        · simp only [heq, ↓reduceIte] at ih ⊢
          rwa [padOpt_of_size ns' _ hpc', ← padOpt_eq_ensureOpt] at ih
        · simp only [heq, Bool.false_eq_true, ↓reduceIte] at ih ⊢
          rwa [padOpt_of_size ns' _ hpc', padOpt_peKill dst ns' pe hpe, ← padOpt_eq_ensureOpt] at ih
      | _ => exact ⟨hpc, hpe, rfl⟩

private theorem allBelow_of_forall (n : Nat) (p : Nat → Bool)
    (h : ∀ i, i < n → p i = true) : allBelow n p = true :=
  (allBelow_iff n p).mpr h

private theorem optSubAux_spec {α : Type} [BEq α] (sub sup : Array (Option α)) (i n : Nat)
    (h : optSubAux sub sup i n = true) :
    ∀ k, i ≤ k → k < n → ∀ c, sub.getD k none = some c → (sup.getD k none == some c) = true := by
  unfold optSubAux at h
  by_cases hin : i < n
  · rw [dite_eq_left hin] at h
    intro k hik hkn c hsc
    by_cases hki : k = i
    · subst hki; rw [hsc] at h; dsimp only at h
      by_cases heq : (sup.getD k none == some c) = true
      · exact heq
      · rw [ite_eq_right heq] at h; cases h
    · cases hm : sub.getD i none with
      | none =>
        rw [hm] at h
        exact optSubAux_spec sub sup (i + 1) n h k (by omega) hkn c hsc
      | some c0 =>
        rw [hm] at h; dsimp only at h
        by_cases heq : (sup.getD i none == some c0) = true
        · rw [ite_eq_left heq] at h
          exact optSubAux_spec sub sup (i + 1) n h k (by omega) hkn c hsc
        · rw [ite_eq_right heq] at h; cases h
  · intro _ hik hkn; omega
termination_by n - i

private theorem optSub_spec {α : Type} [BEq α] (n : Nat) (sub sup : Array (Option α))
    (hsz : sub.isEmpty = true ∨ sub.size = n) (h : optSub sub sup n = true)
    (k : Nat) (hk : k < n) (c : α) (hsc : (padOpt n sub).getD k none = some c) :
    (sup.getD k none == some c) = true := by
  rw [padOpt_getD n sub hsz k] at hsc
  unfold optSub at h; rcases Bool.or_eq_true _ _ |>.mp h with he | ha
  · rw [empty_getD sub he] at hsc; cases hsc
  · exact optSubAux_spec sub sup 0 n ha k (Nat.zero_le _) hk c hsc

private theorem checkDefdAux_spec (lrow : Array Bool) (vc : Array (Option UInt64))
    (df : Array Bool) (i n : Nat) (h : checkDefdAux lrow vc df i n = true) :
    ∀ k, i ≤ k → k < n →
      (if df.getD k false then lrow.getD k false && (vc.getD k none).isSome else true) = true := by
  unfold checkDefdAux at h
  by_cases hin : i < n
  · rw [dite_eq_left hin] at h
    by_cases hbad : (df.getD i false && (!(lrow.getD i false) || (vc.getD i none).isNone)) = true
    · rw [ite_eq_left hbad] at h; cases h
    · rw [ite_eq_right hbad] at h
      intro k hik hkn
      by_cases hki : k = i
      · subst hki
        by_cases hdk : df.getD k false = true
        · rw [ite_eq_left hdk]
          cases hl : lrow.getD k false <;> cases hvn : vc.getD k none <;>
            simp [hdk, hl, hvn] at hbad ⊢
        · rw [ite_eq_right hdk]
      · exact checkDefdAux_spec lrow vc df (i + 1) n h k (by omega) hkn
  · intro _ hik hkn; omega
termination_by n - i

private theorem checkPeBoundsAux_spec (pe : Array (Option Slot)) (i ns' : Nat)
    (h : checkPeBoundsAux pe i ns' = true) :
    ∀ p, i ≤ p → p < ns' → ∀ q, pe.getD p none = some q → q.toNat < ns' := by
  unfold checkPeBoundsAux at h
  by_cases hin : i < ns'
  · rw [dite_eq_left hin] at h
    intro p hip hpn q hpq
    by_cases hpi : p = i
    · subst hpi; rw [hpq] at h; dsimp only at h
      by_cases hq : q.toNat < ns'
      · exact hq
      · simp [hq] at h
    · cases hm : pe.getD i none with
      | none => rw [hm] at h; exact checkPeBoundsAux_spec pe (i + 1) ns' h p (by omega) hpn q hpq
      | some q0 =>
        rw [hm] at h; dsimp only at h
        by_cases hq : q0.toNat < ns'
        · rw [ite_eq_left hq] at h
          exact checkPeBoundsAux_spec pe (i + 1) ns' h p (by omega) hpn q hpq
        · rw [ite_eq_right hq] at h; cases h
  · intro _ hip hpn; omega
termination_by ns' - i

private theorem buildLiveListAux_mem (lrow : Array Bool) (n i : Nat) (acc : Array Nat) :
    (∀ x, x ∈ acc → x ∈ buildLiveListAux lrow i n acc) ∧
    (∀ v, i ≤ v → v < n → lrow.getD v false = true → v ∈ buildLiveListAux lrow i n acc) := by
  unfold buildLiveListAux
  by_cases hin : i < n
  · rw [dite_eq_left hin]
    have ih := buildLiveListAux_mem lrow n (i + 1) (if lrow.getD i false then acc.push i else acc)
    refine ⟨fun x hx => ih.1 x ?_, fun v hiv hvn hlv => ?_⟩
    · by_cases hi : lrow.getD i false = true
      · rw [ite_eq_left hi]; exact Array.mem_push.mpr (Or.inl hx)
      · rw [ite_eq_right hi]; exact hx
    · by_cases hvi : v = i
      · subst hvi; exact ih.1 v (by rw [ite_eq_left hlv]; exact Array.mem_push.mpr (Or.inr rfl))
      · exact ih.2 v (by omega) hvn hlv
  · rw [dite_eq_right hin]
    exact ⟨fun _ h => h, fun _ _ _ _ => by omega⟩
termination_by n - i

private theorem checkTouchedAux_spec (ll : Array Nat) (df touched : Array Bool) (row : Array Slot) :
    ∀ idx, checkTouchedAux ll df touched row idx = true →
      ∀ k (hk : k < ll.size), idx ≤ k →
        !(df.getD ll[k] false) = true → !(touched.getD (row.getD ll[k] 0).toNat false) = true := by
  intro idx h k hk hik hnd
  unfold checkTouchedAux at h
  by_cases hlt : idx < ll.size
  · rw [dite_eq_left hlt] at h
    by_cases hbad :
        (!(df.getD ll[idx] false) && touched.getD (row.getD ll[idx] 0).toNat false) = true
    · rw [ite_eq_left hbad] at h; cases h
    · rw [ite_eq_right hbad] at h
      by_cases hki : k = idx
      · subst hki; cases ht : touched.getD (row.getD ll[k] 0).toNat false <;> simp_all
      · exact checkTouchedAux_spec ll df touched row (idx + 1) h k hk (by omega) hnd
  · omega
termination_by idx _ _ _ _ => ll.size - idx

private theorem checkTouchedAux_mem (ll : Array Nat) (df touched : Array Bool) (row : Array Slot)
    (h : checkTouchedAux ll df touched row 0 = true)
    (v : Nat) (hv : v ∈ ll) (hnd : !(df.getD v false) = true) :
    !(touched.getD (row.getD v 0).toNat false) = true := by
  rw [Array.mem_iff_getElem] at hv; rcases hv with ⟨k, hk, hkv⟩
  subst hkv; exact checkTouchedAux_spec ll df touched row 0 h k hk (Nat.zero_le _) hnd

private def dfPreStep (vc pcA : Array (Option UInt64)) (row : Array Slot) (i : Nat)
    (df : Array Bool) : Array Bool :=
  if df.getD i false then
    match vc.getD i none, pcA.getD (row.getD i 0).toNat none with
    | some c1, some c2 => if c1 == c2 then df.setIfInBounds i false else df
    | _, _ => df
  else df

private theorem dfPreStep_size (vc pcA : Array (Option UInt64)) (row : Array Slot) (i : Nat)
    (df : Array Bool) : (dfPreStep vc pcA row i df).size = df.size := by
  unfold dfPreStep
  by_cases hdf : df.getD i false = true
  · rw [ite_eq_left hdf]
    cases vc.getD i none <;> cases pcA.getD (row.getD i 0).toNat none <;> simp only
    case some.some c1 c2 =>
      by_cases hc : (c1 == c2) = true
      · rw [ite_eq_left hc, array_size_setIfInBounds]
      · rw [ite_eq_right hc]
  · rw [ite_eq_right hdf]

private theorem dfPreStep_getD_ne (vc pcA : Array (Option UInt64)) (row : Array Slot) (i k : Nat)
    (df : Array Bool) (hki : k ≠ i) :
    (dfPreStep vc pcA row i df).getD k false = df.getD k false := by
  unfold dfPreStep
  by_cases hdf : df.getD i false = true
  · rw [ite_eq_left hdf]
    cases vc.getD i none <;> cases pcA.getD (row.getD i 0).toNat none <;> simp only
    case some.some c1 c2 =>
      by_cases hc : (c1 == c2) = true
      · rw [ite_eq_left hc, array_getD_setIfInBounds_ne _ _ _ _ _ hki]
      · rw [ite_eq_right hc]
  · rw [ite_eq_right hdf]

private theorem dfPreStep_getD_eq (vc pcA : Array (Option UInt64)) (row : Array Slot) (k : Nat)
    (df : Array Bool) (hk : k < df.size) :
    (dfPreStep vc pcA row k df).getD k false =
      (df.getD k false && match vc.getD k none, pcA.getD (row.getD k 0).toNat none with
        | some c1, some c2 => c1 != c2 | _, _ => true) := by
  unfold dfPreStep
  by_cases hdf : df.getD k false = true
  · rw [ite_eq_left hdf]
    cases hvc : vc.getD k none <;> cases hpc : pcA.getD (row.getD k 0).toNat none <;>
      first | (rw [hdf]; rfl) | dsimp only
    case some.some c1 c2 =>
      by_cases heq : c1 = c2
      · subst heq
        rw [ite_eq_left (by simp), array_getD_setIfInBounds_eq _ _ _ _ hk, hdf]
        simp
      · have hbeq : (c1 == c2) = false := beq_false_of_ne heq
        have hbne : (c1 != c2) = true := bne_iff_ne.mpr heq
        rw [ite_eq_right (by simp [hbeq]), hdf, hbne]; rfl
  · rw [ite_eq_right hdf]; simp [Bool.eq_false_iff.mpr hdf]

private theorem dfPreClearAux_size (ns : Nat) (vc pcA : Array (Option UInt64))
    (row : Array Slot) (i : Nat) (df : Array Bool) :
    (dfPreClearAux ns vc pcA row i df).size = df.size := by
  unfold dfPreClearAux
  by_cases hin : i < ns
  · rw [dite_eq_left hin]
    change (dfPreClearAux ns vc pcA row (i + 1) (dfPreStep vc pcA row i df)).size = df.size
    rw [dfPreClearAux_size ns vc pcA row (i + 1), dfPreStep_size]
  · rw [dite_eq_right hin]
termination_by ns - i

private theorem dfPreClearAux_getD_ge (ns : Nat) (vc pcA : Array (Option UInt64))
    (row : Array Slot) (k i : Nat) (df : Array Bool) (hik : i > k) :
    (dfPreClearAux ns vc pcA row i df).getD k false = df.getD k false := by
  unfold dfPreClearAux
  by_cases hin : i < ns
  · rw [dite_eq_left hin]
    change (dfPreClearAux ns vc pcA row (i + 1) (dfPreStep vc pcA row i df)).getD k false =
      df.getD k false
    rw [dfPreClearAux_getD_ge ns vc pcA row k (i + 1) _ (by omega),
      dfPreStep_getD_ne _ _ _ _ _ _ (by omega)]
  · rw [dite_eq_right hin]
termination_by ns - i

private theorem dfPreClearAux_getD (ns : Nat) (vc pcA : Array (Option UInt64))
    (row : Array Slot) (k : Nat) (hk : k < ns) (i : Nat) (df : Array Bool)
    (hkdf : k < df.size) (hik : i ≤ k) :
    (dfPreClearAux ns vc pcA row i df).getD k false =
      (df.getD k false && match vc.getD k none, pcA.getD (row.getD k 0).toNat none with
        | some c1, some c2 => c1 != c2 | _, _ => true) := by
  unfold dfPreClearAux
  by_cases hin : i < ns
  · rw [dite_eq_left hin]
    change (dfPreClearAux ns vc pcA row (i + 1) (dfPreStep vc pcA row i df)).getD k false = _
    by_cases hki : k = i
    · subst hki
      rw [dfPreClearAux_getD_ge ns vc pcA row k (k + 1) _ (by omega),
        dfPreStep_getD_eq _ _ _ _ _ hkdf]
    · rw [dfPreClearAux_getD ns vc pcA row k hk (i + 1) _
          (by rw [dfPreStep_size]; exact hkdf) (by omega),
        dfPreStep_getD_ne _ _ _ _ _ _ hki]
  · omega
termination_by ns - i

private theorem dfPre_padBool_eq (ns : Nat) (vc pcA : Array (Option UInt64)) (row : Array Slot)
    (df : Array Bool) (hdf : df.isEmpty = true ∨ df.size = ns)
    (hvc : vc.isEmpty = true ∨ vc.size = ns) :
    let df' := padBool ns df
    padBool ns (if df.isEmpty then df else dfPreClearAux ns vc pcA row 0 df) =
      if !(df'.any id) then df'
      else (Array.range ns).map fun v =>
        df'.getD v false &&
          match (padOpt ns vc).getD v none, pcA.getD (row.getD v 0).toNat none with
          | some c1, some c2 => c1 != c2
          | _, _ => true := by
  dsimp only
  by_cases he : df.isEmpty = true
  · have hrep := padBool_of_empty ns df he
    have ha : (padBool ns df).any id = false := by rw [hrep]; exact replicate_any_id_false ns
    rw [ite_eq_left he, ite_eq_left (by rw [ha]; rfl)]
  · have hs : df.size = ns := hdf.resolve_left (by simp [he])
    have hdf' : padBool ns df = df := padBool_of_size ns df hs
    have haux_sz : (dfPreClearAux ns vc pcA row 0 df).size = ns := by
      rw [dfPreClearAux_size, hs]
    rw [ite_eq_right he, padBool_of_size ns _ haux_sz, hdf']
    apply array_ext_getD _ _ false
    · split <;> simp [haux_sz, hs]
    · intro k hk
      have hk_ns : k < ns := by rwa [haux_sz] at hk
      rw [dfPreClearAux_getD ns vc pcA row k hk_ns 0 df (by rw [hs]; exact hk_ns) (Nat.zero_le _)]
      by_cases hany : df.any id = true
      · rw [ite_eq_right (by rw [hany]; decide),
          array_map_getD _ _ 0 false k (by simp [hk_ns]), array_range_getD _ k hk_ns,
          padOpt_getD ns vc hvc k]
      · have haf : df.any id = false := Bool.eq_false_iff.mpr hany
        rw [ite_eq_left (by rw [haf]; rfl),
          any_bool_false_getD df haf (by rw [hs]; exact hk_ns)]
        rfl

private theorem checkFrameAux_spec (fns : Array FnInfo) (ll : Array Nat) (nextDF : Array Bool)
    (nextRow : Array Slot) (ins : Instr) (row : Array Slot) (dfPre : Array Bool)
    (outVC outPC : Array (Option UInt64)) (outPE : Array (Option Slot))
    (skipped isFoldBr : Bool) (d0 d1 retB : Slot) (idx : Nat)
    (h : checkFrameAux fns ll nextDF nextRow ins row dfPre outVC outPC outPE
      skipped isFoldBr d0 d1 retB idx = true) :
    ∀ k (hk : k < ll.size), idx ≤ k →
      checkEdgeLiveVar fns ins row dfPre outVC outPC outPE skipped isFoldBr
        d0 d1 retB nextDF nextRow ll[k] = true := by
  unfold checkFrameAux at h
  by_cases hlt : idx < ll.size
  · rw [dite_eq_left hlt] at h
    by_cases hc : checkEdgeLiveVar fns ins row dfPre outVC outPC outPE skipped isFoldBr
        d0 d1 retB nextDF nextRow ll[idx] = true
    · rw [ite_eq_left hc] at h
      intro k hk hik
      by_cases hki : k = idx
      · subst hki; exact hc
      · exact checkFrameAux_spec fns ll nextDF nextRow ins row dfPre outVC outPC outPE
          skipped isFoldBr d0 d1 retB (idx + 1) h k hk (by omega)
    · rw [ite_eq_right hc] at h; cases h
  · intro _ hk hik; omega
termination_by ll.size - idx

private theorem checkFrameAux_mem (fns : Array FnInfo) (ll : Array Nat) (nextDF : Array Bool)
    (nextRow : Array Slot) (ins : Instr) (row : Array Slot) (dfPre : Array Bool)
    (outVC outPC : Array (Option UInt64)) (outPE : Array (Option Slot))
    (skipped isFoldBr : Bool) (d0 d1 retB : Slot)
    (h : checkFrameAux fns ll nextDF nextRow ins row dfPre outVC outPC outPE
      skipped isFoldBr d0 d1 retB 0 = true) :
    ∀ v, v ∈ ll → checkEdgeLiveVar fns ins row dfPre outVC outPC outPE skipped isFoldBr
      d0 d1 retB nextDF nextRow v = true := by
  intro v hv; rw [Array.mem_iff_getElem] at hv; rcases hv with ⟨k, hk, hkv⟩; subst hkv
  exact checkFrameAux_spec fns ll nextDF nextRow ins row dfPre outVC outPC outPE
    skipped isFoldBr d0 d1 retB 0 h k hk (Nat.zero_le _)

private theorem checkSuccEdgeFast_sound (fns : Array FnInfo) (n ns ns' : Nat)
    (liveIn : Array (Array Bool)) (cmap : Array (Array Slot)) (cert : CopyPropCert)
    (ins : Instr) (row : Array Slot) (dfPre : Array Bool)
    (outVC outPC : Array (Option UInt64)) (outPE : Array (Option Slot))
    (skipped isFoldBr : Bool) (d0 d1 retB : Slot) (s : Nat)
    (hsn : s < n) (hsz_vc : cert.vConst.size = n) (hsz_df : cert.defd.size = n)
    (hsz_pc : cert.pConst.size = n) (hsz_pe : cert.pEq.size = n)
    (hs_vc : (cert.vConst.getD s #[]).isEmpty = true ∨ (cert.vConst.getD s #[]).size = ns)
    (hs_df : (cert.defd.getD s #[]).isEmpty = true ∨ (cert.defd.getD s #[]).size = ns)
    (hs_pc : (cert.pConst.getD s #[]).isEmpty = true ∨ (cert.pConst.getD s #[]).size = ns')
    (hs_pe : (cert.pEq.getD s #[]).isEmpty = true ∨ (cert.pEq.getD s #[]).size = ns')
    (hovc : outVC.isEmpty = true ∨ outVC.size = ns)
    (hopc : outPC.isEmpty = true ∨ outPC.size = ns')
    (hope : outPE.isEmpty = true ∨ outPE.size = ns')
    (hdfp : dfPre.isEmpty = true ∨ dfPre.size = ns)
    (hfast : checkSuccEdgeFast fns ns ns'
      ((liveIn.map fun lr => buildLiveListAux lr 0 ns #[]).getD s #[]) cmap cert ins row
      dfPre outVC outPC outPE skipped isFoldBr d0 d1 retB s = true) :
    checkCertSuccEdge fns ns ns' liveIn cmap (padCert ns ns' cert) ins row (padBool ns dfPre)
      (padOpt ns outVC) (padOpt ns' outPC) (padOpt ns' outPE)
      skipped isFoldBr d0 d1 retB s = true := by
  unfold checkSuccEdgeFast at hfast
  simp only [Bool.and_eq_true] at hfast
  rcases hfast with ⟨⟨⟨⟨hr, h1⟩, h2⟩, h3⟩, h4⟩
  unfold checkCertSuccEdge padCert; dsimp only
  rw [array_map_getD _ cert.vConst #[] #[] s (by omega),
    array_map_getD _ cert.pConst #[] #[] s (by omega),
    array_map_getD _ cert.pEq #[] #[] s (by omega),
    array_map_getD _ cert.defd #[] #[] s (by omega)]
  have h1'' : allBelow ns (fun v => match (padOpt ns (cert.vConst.getD s #[])).getD v none with
      | none => true | some c => (padOpt ns outVC).getD v none == some c) = true := by
    refine allBelow_of_forall ns _ fun v hv => ?_
    rw [padOpt_getD ns outVC hovc v]
    cases hm : (padOpt ns (cert.vConst.getD s #[])).getD v none with
    | none => rfl
    | some c => exact optSub_spec ns (cert.vConst.getD s #[]) outVC hs_vc h1 v hv c hm
  have h2'' : allBelow ns' (fun p => match (padOpt ns' (cert.pConst.getD s #[])).getD p none with
      | none => true | some c => (padOpt ns' outPC).getD p none == some c) = true := by
    refine allBelow_of_forall ns' _ fun p hp => ?_
    rw [padOpt_getD ns' outPC hopc p]
    cases hm : (padOpt ns' (cert.pConst.getD s #[])).getD p none with
    | none => rfl
    | some c => exact optSub_spec ns' (cert.pConst.getD s #[]) outPC hs_pc h2 p hp c hm
  have h3'' : allBelow ns' (fun p => match (padOpt ns' (cert.pEq.getD s #[])).getD p none with
      | none => true | some q => (padOpt ns' outPE).getD p none == some q) = true := by
    refine allBelow_of_forall ns' _ fun p hp => ?_
    rw [padOpt_getD ns' outPE hope p]
    cases hm : (padOpt ns' (cert.pEq.getD s #[])).getD p none with
    | none => rfl
    | some q => exact optSub_spec ns' (cert.pEq.getD s #[]) outPE hs_pe h3 p hp q hm
  have h4'' : allBelow ns (fun v => if !(liveIn.getD s #[]).getD v false then true else
      checkEdgeLiveVar fns ins row (padBool ns dfPre) (padOpt ns outVC) (padOpt ns' outPC)
        (padOpt ns' outPE) skipped isFoldBr d0 d1 retB (padBool ns (cert.defd.getD s #[]))
        (cmap.getD s #[]) v) = true := by
    refine allBelow_of_forall ns _ fun v hv => ?_
    by_cases hlv : (liveIn.getD s #[]).getD v false = true
    · have hs_li : s < liveIn.size :=
        match Nat.lt_or_ge s liveIn.size with
        | .inl h => h
        | .inr h => by simp [Array.getD, Nat.not_lt_of_ge h] at hlv
      have hmem : v ∈ (liveIn.map fun lr => buildLiveListAux lr 0 ns #[]).getD s #[] := by
        rw [array_map_getD _ liveIn #[] #[] s hs_li]
        exact (buildLiveListAux_mem (liveIn.getD s #[]) ns 0 #[]).2 v (Nat.zero_le _) hv
          (by simpa [Array.getD, hs_li] using hlv)
      have hv_ok := checkFrameAux_mem fns _ _ _ _ _ _ _ _ _ _ _ _ _ _ h4 v hmem
      simp only [hlv, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      unfold checkEdgeLiveVar at hv_ok ⊢
      simpa only [padBool_getD ns _ hs_df, padBool_getD ns _ hdfp,
        padOpt_getD ns _ hovc, padOpt_getD ns' _ hopc, padOpt_getD ns' _ hope] using hv_ok
    · rw [Bool.eq_false_iff.mpr hlv]; rfl
  simp only [Bool.and_eq_true]
  refine ⟨hr, ⟨⟨⟨h1'', h2''⟩, h3''⟩, ?_⟩⟩
  refine allBelow_of_forall ns _ fun v hv => ?_
  have hv_ok := (allBelow_iff _ _).mp h4'' v hv
  dsimp only [checkEdgeLiveVar] at hv_ok
  by_cases hlv : (liveIn.getD s #[]).getD v false = true
  · simp only [hlv, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hv_ok ⊢
    exact hv_ok
  · simp only [Bool.eq_false_iff.mpr hlv, Bool.not_false, Bool.true_or, ↓reduceIte]

private theorem checkSuccsFast_sound (fns : Array FnInfo) (n ns ns' : Nat)
    (liveIn : Array (Array Bool)) (cmap : Array (Array Slot)) (cert : CopyPropCert)
    (ins : Instr) (row : Array Slot) (dfPre : Array Bool)
    (outVC outPC : Array (Option UInt64)) (outPE : Array (Option Slot))
    (isFoldBr : Bool) (d0 d1 retB : Slot)
    (hsz_vc : cert.vConst.size = n) (hsz_df : cert.defd.size = n)
    (hsz_pc : cert.pConst.size = n) (hsz_pe : cert.pEq.size = n)
    (hreach_sz : ∀ s, s < n → cert.reach.getD s false = true →
      ((cert.vConst.getD s #[]).isEmpty = true ∨ (cert.vConst.getD s #[]).size = ns) ∧
      ((cert.defd.getD s #[]).isEmpty = true ∨ (cert.defd.getD s #[]).size = ns) ∧
      ((cert.pConst.getD s #[]).isEmpty = true ∨ (cert.pConst.getD s #[]).size = ns') ∧
      ((cert.pEq.getD s #[]).isEmpty = true ∨ (cert.pEq.getD s #[]).size = ns'))
    (hovc : outVC.isEmpty = true ∨ outVC.size = ns)
    (hopc : outPC.isEmpty = true ∨ outPC.size = ns')
    (hope : outPE.isEmpty = true ∨ outPE.size = ns')
    (hdfp : dfPre.isEmpty = true ∨ dfPre.size = ns) :
    ∀ succs, checkSuccsFast fns n ns ns'
      (liveIn.map fun lr => buildLiveListAux lr 0 ns #[]) cmap cert ins row dfPre
      outVC outPC outPE isFoldBr d0 d1 retB succs = true →
      succs.all (fun s => s < n &&
        checkCertSuccEdge fns ns ns' liveIn cmap (padCert ns ns' cert) ins row (padBool ns dfPre)
          (padOpt ns outVC) (padOpt ns' outPC) (padOpt ns' outPE)
          false isFoldBr d0 d1 retB s) = true
  | [], _ => rfl
  | s :: rest, h => by
    unfold checkSuccsFast at h; simp only [Bool.and_eq_true] at h
    rcases h with ⟨⟨hsn, hs⟩, hrest⟩
    have hsn' : s < n := decide_eq_true_eq.mp hsn
    have hr : cert.reach.getD s false = true := by
      unfold checkSuccEdgeFast at hs; simp only [Bool.and_eq_true] at hs; exact hs.1.1.1.1
    have ⟨hsv, hsd, hsp, hspe⟩ := hreach_sz s hsn' hr
    have hse := checkSuccEdgeFast_sound fns n ns ns' liveIn cmap cert ins row dfPre
      outVC outPC outPE false isFoldBr d0 d1 retB s hsn' hsz_vc hsz_df hsz_pc hsz_pe
      hsv hsd hsp hspe hovc hopc hope hdfp hs
    simp [List.all_cons, hsn', hse,
      checkSuccsFast_sound fns n ns ns' liveIn cmap cert ins row dfPre
        outVC outPC outPE isFoldBr d0 d1 retB hsz_vc hsz_df hsz_pc hsz_pe
        hreach_sz hovc hopc hope hdfp rest hrest]

private theorem checkAllStepsFast_forall (fns : Array FnInfo) (fn fn' : FnInfo)
    (slice pre : Array Instr) (liveIn : Array (Array Bool)) (liveIdx : Array (Array Nat))
    (cmap : Array (Array Slot)) (pcMap : Array Nat) (cert : CopyPropCert) :
    ∀ k n, checkAllStepsFast fns fn fn' slice pre liveIn liveIdx cmap pcMap cert k n = true →
      ∀ i, k ≤ i → i < n → cert.reach.getD i false = true →
        checkCertStepFast fns fn fn' slice pre liveIn liveIdx cmap pcMap cert i = true
  | k, n, h, i, hki, hin, hr => by
    unfold checkAllStepsFast at h
    by_cases hkn : k < n
    · rw [dite_eq_left hkn] at h
      dsimp only at h
      by_cases hok : (if !(cert.reach.getD k false) then true
          else checkCertStepFast fns fn fn' slice pre liveIn liveIdx cmap pcMap cert k) = true
      · rw [ite_eq_left hok] at h
        by_cases hik : i = k
        · subst hik; rw [hr] at hok; exact hok
        · exact checkAllStepsFast_forall fns fn fn' slice pre liveIn liveIdx cmap pcMap cert
            (k + 1) n h i (by omega) hin hr
      · rw [ite_eq_right hok] at h; cases h
    · omega
termination_by k n _ _ _ _ _ => n - k

private theorem checkCertStepFast_nskip_body (fns : Array FnInfo) (fn fn' : FnInfo)
    (slice pre : Array Instr) (liveIn : Array (Array Bool))
    (cmap : Array (Array Slot)) (pcMap : Array Nat) (cert : CopyPropCert)
    (k : Nat) (ins : Instr)
    (hsz_vc : cert.vConst.size = slice.size) (hsz_df : cert.defd.size = slice.size)
    (hsz_pc : cert.pConst.size = slice.size) (hsz_pe : cert.pEq.size = slice.size)
    (hk_vc : (cert.vConst.getD k #[]).isEmpty = true ∨
      (cert.vConst.getD k #[]).size = fn.numSlots.toNat)
    (hk_df : (cert.defd.getD k #[]).isEmpty = true ∨
      (cert.defd.getD k #[]).size = fn.numSlots.toNat)
    (hreach_sz : ∀ s, s < slice.size → cert.reach.getD s false = true →
      ((cert.vConst.getD s #[]).isEmpty = true ∨
        (cert.vConst.getD s #[]).size = fn.numSlots.toNat) ∧
      ((cert.defd.getD s #[]).isEmpty = true ∨ (cert.defd.getD s #[]).size = fn.numSlots.toNat) ∧
      ((cert.pConst.getD s #[]).isEmpty = true ∨
        (cert.pConst.getD s #[]).size = fn'.numSlots.toNat) ∧
      ((cert.pEq.getD s #[]).isEmpty = true ∨ (cert.pEq.getD s #[]).size = fn'.numSlots.toNat))
    (j : Nat) (pcAF : Array (Option UInt64)) (peAF : Array (Option Slot))
    (tF : Array Bool) (htF : Bool)
    (hpcA_sz : pcAF.isEmpty = true ∨ pcAF.size = fn'.numSlots.toNat)
    (hpeA_sz : peAF.isEmpty = true ∨ peAF.size = fn'.numSlots.toNat)
    (hbody : (match pre[j]? with
      | none => false
      | some ins' =>
        (!htF || checkTouchedAux
          ((liveIn.map fun lr => buildLiveListAux lr 0 fn.numSlots.toNat #[]).getD k #[])
          (cert.defd.getD k #[]) tF (cmap.getD k #[]) 0) &&
        let dfPre := if (cert.defd.getD k #[]).isEmpty then cert.defd.getD k #[]
          else dfPreClearAux fn.numSlots.toNat (cert.vConst.getD k #[]) pcAF (cmap.getD k #[]) 0
            (cert.defd.getD k #[])
        let matOk := fun s : Slot => !(dfPre.getD s.toNat false)
        let d0 := (instrDef0? ins').getD 0
        let d1 := (instrDef1? ins').getD 0
        let argB := (instrCallBases ins').1
        let retB := (instrCallBases ins').2
        let resB := instrRetBase ins'
        let vcf := fun s : Slot => (cert.vConst.getD k #[]).getD s.toNat none
        let isFoldBr := constBranchDir vcf ins == some true && ins' == .jmp ((instrTgt? ins).getD 0)
        let succs := if isFoldBr then
            match instrTgt? ins with | some tgt => [tgt.toNat - fn.entry.toNat] | none => []
          else instrSuccs fn.entry.toNat slice.size k ins
        let outVC := nextOutVCFast fns fn.numSlots.toNat (cert.vConst.getD k #[]) ins
        let outP := nextOutPhysFast fns fn'.numSlots.toNat pcAF peAF ins'
        ins'.wf fns fn' &&
        checkSpecWithUses fns fn vcf matOk (cmap.getD k #[]) d0 d1 argB retB resB ins ins' &&
        (match instrTgt? ins' with
          | none => true
          | some tgt => fn.entry.toNat ≤ tgt.toNat && tgt.toNat - fn.entry.toNat < slice.size) &&
        (if k + 1 < slice.size then (isTerm ins' || pcMap.getD (k + 1) 0 == j + 1)
         else isTerm ins') &&
        checkSuccsFast fns slice.size fn.numSlots.toNat fn'.numSlots.toNat
          (liveIn.map fun lr => buildLiveListAux lr 0 fn.numSlots.toNat #[]) cmap cert ins
          (cmap.getD k #[]) dfPre outVC outP.1 outP.2 isFoldBr d0 d1 retB succs) = true) :
    (match pre[j]? with
      | none => false
      | some ins' =>
        let dfPre := if !((padBool fn.numSlots.toNat (cert.defd.getD k #[])).any id)
          then padBool fn.numSlots.toNat (cert.defd.getD k #[])
          else (Array.range fn.numSlots.toNat).map fun v =>
            (padBool fn.numSlots.toNat (cert.defd.getD k #[])).getD v false &&
            match (padOpt fn.numSlots.toNat (cert.vConst.getD k #[])).getD v none,
                  (padOpt fn'.numSlots.toNat pcAF).getD ((cmap.getD k #[]).getD v 0).toNat none with
            | some c1, some c2 => c1 != c2 | _, _ => true
        let matOk := fun s : Slot => !(dfPre.getD s.toNat false)
        let d0 := (instrDef0? ins').getD 0
        let d1 := (instrDef1? ins').getD 0
        let argB := (instrCallBases ins').1
        let retB := (instrCallBases ins').2
        let resB := instrRetBase ins'
        let vcf := fun s : Slot => (cert.vConst.getD k #[]).getD s.toNat none
        let isFoldBr := constBranchDir vcf ins == some true && ins' == .jmp ((instrTgt? ins).getD 0)
        let succs := if isFoldBr then
            match instrTgt? ins with | some tgt => [tgt.toNat - fn.entry.toNat] | none => []
          else instrSuccs fn.entry.toNat slice.size k ins
        let outVC := nextOutVC fns (padOpt fn.numSlots.toNat (cert.vConst.getD k #[])) ins
        let outP := nextOutPhys fns
          (padOpt fn'.numSlots.toNat pcAF) (padOpt fn'.numSlots.toNat peAF) ins'
        (if !htF then true else allBelow fn.numSlots.toNat fun v =>
          if (liveIn.getD k #[]).getD v false &&
              !(padBool fn.numSlots.toNat (cert.defd.getD k #[])).getD v false
          then !(tF.getD ((cmap.getD k #[]).getD v 0).toNat false) else true) &&
        ins'.wf fns fn' &&
        checkSpecWithUses fns fn vcf matOk (cmap.getD k #[]) d0 d1 argB retB resB ins ins' &&
        (match instrTgt? ins' with
          | none => true
          | some tgt => fn.entry.toNat ≤ tgt.toNat && tgt.toNat - fn.entry.toNat < slice.size) &&
        (if k + 1 < slice.size then (isTerm ins' || pcMap.getD (k + 1) 0 == j + 1)
         else isTerm ins') &&
        succs.all fun s =>
          s < slice.size &&
          checkCertSuccEdge fns fn.numSlots.toNat fn'.numSlots.toNat liveIn cmap
            (padCert fn.numSlots.toNat fn'.numSlots.toNat cert) ins (cmap.getD k #[]) dfPre
            outVC outP.1 outP.2 false isFoldBr d0 d1 retB s) = true := by
  let ns := fn.numSlots.toNat; let ns' := fn'.numSlots.toNat
  cases hpre : pre[j]? with
  | none => rw [hpre] at hbody; cases hbody
  | some ins' =>
    rw [hpre] at hbody
    dsimp only at hbody ⊢
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
      Bool.and_eq_true, Bool.and_eq_true] at hbody
    rcases hbody with ⟨htouch, ⟨⟨⟨⟨hwf', hspec⟩, htgt⟩, hfall⟩, hsuccs⟩⟩
    have hvcf_eq : (fun s : Slot => (cert.vConst.getD k #[]).getD s.toNat none) =
        (fun s : Slot => (padOpt ns (cert.vConst.getD k #[])).getD s.toNat none) := by
      funext s; exact (padOpt_getD ns _ hk_vc s.toNat).symm
    have hnc : (if !htF then true else allBelow ns fun v =>
        if (liveIn.getD k #[]).getD v false && !(padBool ns (cert.defd.getD k #[])).getD v false
        then !(tF.getD ((cmap.getD k #[]).getD v 0).toNat false) else true) = true := by
      by_cases htf : htF = true
      · rw [show (!htF) = false from by simp [htf]]
        have htf' : (!htF || checkTouchedAux _ _ _ _ 0) = true := htouch
        simp only [htf, Bool.not_true, Bool.false_or] at htf'
        refine allBelow_of_forall ns _ fun v hv => ?_
        rw [padBool_getD ns _ hk_df v]
        by_cases hlv : (liveIn.getD k #[]).getD v false = true
        · by_cases hdf : (cert.defd.getD k #[]).getD v false = true
          · rw [hlv, hdf]; rfl
          · have hk_li : k < liveIn.size :=
              match Nat.lt_or_ge k liveIn.size with
              | .inl h => h
              | .inr h => by simp [Array.getD, Nat.not_lt_of_ge h] at hlv
            have hmem : v ∈ (liveIn.map fun lr => buildLiveListAux lr 0 ns #[]).getD k #[] := by
              rw [array_map_getD _ liveIn #[] #[] k hk_li]
              exact (buildLiveListAux_mem (liveIn.getD k #[]) ns 0 #[]).2 v (Nat.zero_le _) hv
                (by simpa [Array.getD, hk_li] using hlv)
            have hndf : !(cert.defd.getD k #[]).getD v false = true := by
              rw [Bool.eq_false_iff.mpr hdf]; rfl
            have hok := checkTouchedAux_mem _ _ _ _ htf' v hmem hndf
            rw [hlv, Bool.eq_false_iff.mpr hdf, Bool.not_false, Bool.and_true, ite_eq_left rfl]
            cases ht : tF.getD ((cmap.getD k #[]).getD v 0).toNat false with
            | false => rfl
            | true => rw [ht] at hok; simp at hok
        · rw [Bool.eq_false_iff.mpr hlv]; rfl
      · rw [show (!htF) = true from by simp [Bool.eq_false_iff.mpr htf]]; rfl
    have hdfp_eq := dfPre_padBool_eq ns (cert.vConst.getD k #[]) pcAF
      (cmap.getD k #[]) (cert.defd.getD k #[]) hk_df hk_vc
    have hdfp_sz : (if (cert.defd.getD k #[]).isEmpty then cert.defd.getD k #[]
        else dfPreClearAux ns (cert.vConst.getD k #[]) pcAF (cmap.getD k #[]) 0
          (cert.defd.getD k #[])).isEmpty = true ∨
        (if (cert.defd.getD k #[]).isEmpty then cert.defd.getD k #[]
        else dfPreClearAux ns (cert.vConst.getD k #[]) pcAF (cmap.getD k #[]) 0
          (cert.defd.getD k #[])).size = ns := by
      by_cases he : (cert.defd.getD k #[]).isEmpty = true
      · rw [ite_eq_left he]; exact Or.inl he
      · rw [ite_eq_right he]
        right; rw [dfPreClearAux_size]; exact hk_df.resolve_left he
    have hdfp_eq' : padBool ns (if (cert.defd.getD k #[]).isEmpty then cert.defd.getD k #[]
        else dfPreClearAux ns (cert.vConst.getD k #[]) pcAF (cmap.getD k #[]) 0
          (cert.defd.getD k #[])) =
        (if !((padBool ns (cert.defd.getD k #[])).any id) then padBool ns (cert.defd.getD k #[])
         else (Array.range ns).map fun v => (padBool ns (cert.defd.getD k #[])).getD v false &&
           match (padOpt ns (cert.vConst.getD k #[])).getD v none,
                 (padOpt ns' pcAF).getD ((cmap.getD k #[]).getD v 0).toNat none with
           | some c1, some c2 => c1 != c2 | _, _ => true) := by
      rw [hdfp_eq]
      simp only [padOpt_getD ns' pcAF hpcA_sz]
    have hdfp_get : ∀ s : Slot,
        (if !((padBool ns (cert.defd.getD k #[])).any id) then padBool ns (cert.defd.getD k #[])
         else (Array.range ns).map fun v => (padBool ns (cert.defd.getD k #[])).getD v false &&
           match (padOpt ns (cert.vConst.getD k #[])).getD v none,
                 (padOpt ns' pcAF).getD ((cmap.getD k #[]).getD v 0).toNat none with
           | some c1, some c2 => c1 != c2 | _, _ => true).getD s.toNat false =
        (if (cert.defd.getD k #[]).isEmpty then cert.defd.getD k #[]
         else dfPreClearAux ns (cert.vConst.getD k #[]) pcAF (cmap.getD k #[]) 0
          (cert.defd.getD k #[])).getD s.toNat false := by
      intro s
      rw [← hdfp_eq', padBool_getD ns _ hdfp_sz s.toNat]
    have hovc := nextOutVCFast_spec fns ns (cert.vConst.getD k #[]) ins hk_vc
    have hop := nextOutPhysFast_spec fns ns' pcAF peAF ins' hpcA_sz hpeA_sz
    have hsuccs' := checkSuccsFast_sound fns slice.size ns ns' liveIn cmap cert
      ins (cmap.getD k #[]) _ _ _ _ _ _ _ _ hsz_vc hsz_df hsz_pc hsz_pe
      hreach_sz hovc.1 hop.1 hop.2.1 hdfp_sz _ hsuccs
    have hspec' : checkSpecWithUses fns fn
        (fun s => (cert.vConst.getD k #[]).getD s.toNat none)
        (fun s => !((if !((padBool ns (cert.defd.getD k #[])).any id)
          then padBool ns (cert.defd.getD k #[])
          else (Array.range ns).map fun v => (padBool ns (cert.defd.getD k #[])).getD v false &&
            match (padOpt ns (cert.vConst.getD k #[])).getD v none,
                  (padOpt ns' pcAF).getD ((cmap.getD k #[]).getD v 0).toNat none with
            | some c1, some c2 => c1 != c2 | _, _ => true).getD s.toNat false))
        (cmap.getD k #[]) ((instrDef0? ins').getD 0) ((instrDef1? ins').getD 0)
        (instrCallBases ins').1 (instrCallBases ins').2 (instrRetBase ins')
        ins ins' = true := by
      simpa only [hdfp_get] using hspec
    have hop1 : padOpt ns' (nextOutPhysFast fns ns' pcAF peAF ins').1 =
        (nextOutPhys fns (padOpt ns' pcAF) (padOpt ns' peAF) ins').1 := congrArg Prod.fst hop.2.2
    have hop2 : padOpt ns' (nextOutPhysFast fns ns' pcAF peAF ins').2 =
        (nextOutPhys fns (padOpt ns' pcAF) (padOpt ns' peAF) ins').2 := congrArg Prod.snd hop.2.2
    rw [hovc.2, hop1, hop2, hdfp_eq'] at hsuccs'
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true]
    exact ⟨⟨⟨⟨⟨hnc, hwf'⟩, hspec'⟩, htgt⟩, hfall⟩, hsuccs'⟩

private theorem checkCertStepFast_sound (fns : Array FnInfo) (fn fn' : FnInfo)
    (slice pre : Array Instr) (liveIn : Array (Array Bool))
    (cmap : Array (Array Slot)) (pcMap : Array Nat) (cert : CopyPropCert) (k : Nat)
    (hkn : k < slice.size)
    (hsz_vc : cert.vConst.size = slice.size) (hsz_df : cert.defd.size = slice.size)
    (hsz_pc : cert.pConst.size = slice.size) (hsz_pe : cert.pEq.size = slice.size)
    (hreach_sz : ∀ s, s < slice.size → cert.reach.getD s false = true →
      ((cert.vConst.getD s #[]).isEmpty = true ∨
        (cert.vConst.getD s #[]).size = fn.numSlots.toNat) ∧
      ((cert.defd.getD s #[]).isEmpty = true ∨ (cert.defd.getD s #[]).size = fn.numSlots.toNat) ∧
      ((cert.pConst.getD s #[]).isEmpty = true ∨
        (cert.pConst.getD s #[]).size = fn'.numSlots.toNat) ∧
      ((cert.pEq.getD s #[]).isEmpty = true ∨ (cert.pEq.getD s #[]).size = fn'.numSlots.toNat))
    (hstep : checkCertStepFast fns fn fn' slice pre liveIn
      (liveIn.map fun lr => buildLiveListAux lr 0 fn.numSlots.toNat #[])
      cmap pcMap cert k = true) :
    let ns := fn.numSlots.toNat; let ns' := fn'.numSlots.toNat
    let lrow := liveIn.getD k #[]
    let vc := (padCert ns ns' cert).vConst.getD k #[]
    let df := (padCert ns ns' cert).defd.getD k #[]
    let pc := (padCert ns ns' cert).pConst.getD k #[]
    let pe := (padCert ns ns' cert).pEq.getD k #[]
    vc.size = ns ∧ df.size = ns ∧ pc.size = ns' ∧ pe.size = ns' ∧
    allBelow ns (fun v =>
      if df.getD v false then lrow.getD v false && (vc.getD v none).isSome else true) = true ∧
    allBelow ns' (fun p =>
      match pe.getD p none with | none => true | some q => q.toNat < ns') = true ∧
    checkCertStep fns fn fn' slice pre liveIn cmap pcMap (padCert ns ns' cert) k = true := by
  unfold checkCertStepFast at hstep
  dsimp only at hstep
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
    Bool.and_eq_true, Bool.and_eq_true] at hstep
  rcases hstep with ⟨⟨⟨⟨⟨⟨hk_vcB, hk_dfB⟩, hk_pcB⟩, hk_peB⟩, hdf_chkB⟩, hpe_chkB⟩, hrest⟩
  have hk_vc : (cert.vConst.getD k #[]).isEmpty = true ∨
      (cert.vConst.getD k #[]).size = fn.numSlots.toNat := by
    simpa only [Bool.or_eq_true, beq_iff_eq] using hk_vcB
  have hk_df : (cert.defd.getD k #[]).isEmpty = true ∨
      (cert.defd.getD k #[]).size = fn.numSlots.toNat := by
    simpa only [Bool.or_eq_true, beq_iff_eq] using hk_dfB
  have hk_pc : (cert.pConst.getD k #[]).isEmpty = true ∨
      (cert.pConst.getD k #[]).size = fn'.numSlots.toNat := by
    simpa only [Bool.or_eq_true, beq_iff_eq] using hk_pcB
  have hk_pe : (cert.pEq.getD k #[]).isEmpty = true ∨
      (cert.pEq.getD k #[]).size = fn'.numSlots.toNat := by
    simpa only [Bool.or_eq_true, beq_iff_eq] using hk_peB
  have hdf_chk := Bool.or_eq_true _ _ |>.mp hdf_chkB
  have hpe_chk := Bool.or_eq_true _ _ |>.mp hpe_chkB
  let ns := fn.numSlots.toNat; let ns' := fn'.numSlots.toNat
  have hvc_s := padOpt_size ns (cert.vConst.getD k #[]) hk_vc
  have hdf_s := padBool_size ns (cert.defd.getD k #[]) hk_df
  have hpc_s := padOpt_size ns' (cert.pConst.getD k #[]) hk_pc
  have hpe_s := padOpt_size ns' (cert.pEq.getD k #[]) hk_pe
  have hvc_m : (padCert ns ns' cert).vConst.getD k #[] = padOpt ns (cert.vConst.getD k #[]) :=
    array_map_getD _ _ #[] #[] k (by omega)
  have hdf_m : (padCert ns ns' cert).defd.getD k #[] = padBool ns (cert.defd.getD k #[]) :=
    array_map_getD _ _ #[] #[] k (by omega)
  have hpc_m : (padCert ns ns' cert).pConst.getD k #[] = padOpt ns' (cert.pConst.getD k #[]) :=
    array_map_getD _ _ #[] #[] k (by omega)
  have hpe_m : (padCert ns ns' cert).pEq.getD k #[] = padOpt ns' (cert.pEq.getD k #[]) :=
    array_map_getD _ _ #[] #[] k (by omega)
  refine ⟨hvc_m ▸ hvc_s, hdf_m ▸ hdf_s, hpc_m ▸ hpc_s, hpe_m ▸ hpe_s, ?_, ?_, ?_⟩
  · refine allBelow_of_forall ns _ fun v hv => ?_
    rw [hdf_m, hvc_m, padBool_getD ns _ hk_df v, padOpt_getD ns _ hk_vc v]
    rcases hdf_chk with he | hc
    · rw [empty_getD _ he]; rfl
    · exact checkDefdAux_spec _ _ _ 0 ns hc v (Nat.zero_le _) hv
  · refine allBelow_of_forall ns' _ fun p hp => ?_
    rw [hpe_m, padOpt_getD ns' _ hk_pe p]
    cases hm : (cert.pEq.getD k #[]).getD p none with
    | none => rfl
    | some q =>
      rcases hpe_chk with he | hc
      · rw [empty_getD _ he] at hm; cases hm
      · exact decide_eq_true (checkPeBoundsAux_spec _ 0 ns' hc p (Nat.zero_le _) hp q hm)
  · unfold checkCertStep; dsimp only
    rw [hvc_m, hdf_m, hpc_m, hpe_m]
    have hvcf_eq : (fun s : Slot => (cert.vConst.getD k #[]).getD s.toNat none) =
        (fun s : Slot => (padOpt ns (cert.vConst.getD k #[])).getD s.toNat none) := by
      funext s; exact (padOpt_getD ns _ hk_vc s.toNat).symm
    generalize slice.getD k .trap = ins at hrest ⊢
    by_cases hskip : (k + 1 < slice.size && pcMap.getD (k + 1) 0 == pcMap.getD k 0) = true
    · rw [ite_eq_left hskip, Bool.and_eq_true] at hrest
      rw [ite_eq_left hskip]
      rcases hrest with ⟨hcan, hedge⟩
      rw [← hvcf_eq]
      have hovc := nextOutVCFast_spec fns ns (cert.vConst.getD k #[]) ins hk_vc
      have hsucc_lt : k + 1 < slice.size := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hskip; exact hskip.1
      have hr1 : cert.reach.getD (k + 1) false = true := by
        unfold checkSuccEdgeFast at hedge
        simp only [Bool.and_eq_true] at hedge; exact hedge.1.1.1.1
      have ⟨h1v, h1d, h1p, h1pe⟩ := hreach_sz (k + 1) hsucc_lt hr1
      by_cases hcb : (constBranchDir
        (fun s => (cert.vConst.getD k #[]).getD s.toNat none) ins == some false) = true
      · rw [ite_eq_left hcb] at hedge
        rw [ite_eq_left hcb]
        have hedge' := checkSuccEdgeFast_sound fns slice.size ns ns' liveIn cmap cert
          ins (cmap.getD k #[]) (cert.defd.getD k #[]) (cert.vConst.getD k #[])
          (cert.pConst.getD k #[]) (cert.pEq.getD k #[]) true false 0 0 0 (k + 1)
          hsucc_lt hsz_vc hsz_df hsz_pc hsz_pe h1v h1d h1p h1pe
          hk_vc hk_pc hk_pe hk_df hedge
        simp only [Bool.and_eq_true]; exact ⟨hcan, hedge'⟩
      · rw [ite_eq_right hcb] at hedge
        rw [ite_eq_right hcb, ← hovc.2]
        have hedge' := checkSuccEdgeFast_sound fns slice.size ns ns' liveIn cmap cert
          ins (cmap.getD k #[]) (cert.defd.getD k #[])
          (nextOutVCFast fns ns (cert.vConst.getD k #[]) ins)
          (cert.pConst.getD k #[]) (cert.pEq.getD k #[]) true false 0 0 0 (k + 1)
          hsucc_lt hsz_vc hsz_df hsz_pc hsz_pe h1v h1d h1p h1pe
          hovc.1 hk_pc hk_pe hk_df hedge
        simp only [Bool.and_eq_true]; exact ⟨hcan, hedge'⟩
    · rw [ite_eq_right hskip] at hrest
      rw [ite_eq_right hskip, ← hvcf_eq]
      have hpfx := stepMovIPrefixFast_eq pre fn'.numSlots.toNat (pre.size - pcMap.getD k 0)
        (pcMap.getD k 0) (cert.pConst.getD k #[]) (cert.pEq.getD k #[])
        (Array.replicate fn'.numSlots.toNat false) hk_pc hk_pe
      dsimp only at hpfx
      let hasPfx : Bool :=
        !(evalConstInstr (fun s => (cert.vConst.getD k #[]).getD s.toNat none) ins).isSome &&
          constBranchDir (fun s => (cert.vConst.getD k #[]).getD s.toNat none) ins != some true &&
          isMovIOpt pre[pcMap.getD k 0]?
      by_cases hp : hasPfx = true
      · rw [ite_eq_left hp] at hrest
        rw [ite_eq_left hp, ← hpfx.2.2]
        dsimp only at hrest ⊢
        exact checkCertStepFast_nskip_body fns fn fn' slice pre liveIn cmap pcMap cert k ins
          hsz_vc hsz_df hsz_pc hsz_pe hk_vc hk_df hreach_sz
          _ _ _ _ true hpfx.1 hpfx.2.1 hrest
      · rw [ite_eq_right hp] at hrest
        rw [ite_eq_right hp]
        dsimp only at hrest ⊢
        exact checkCertStepFast_nskip_body fns fn fn' slice pre liveIn cmap pcMap cert k ins
          hsz_vc hsz_df hsz_pc hsz_pe hk_vc hk_df hreach_sz
          (pcMap.getD k 0) (cert.pConst.getD k #[]) (cert.pEq.getD k #[]) #[] false
          hk_pc hk_pe hrest

public theorem checkCopyPropCertFast_sound (fns : Array FnInfo) (fn fn' : FnInfo)
    (slice pre : Array Instr) (liveIn : Array (Array Bool)) (cmap : Array (Array Slot))
    (pcMap : Array Nat) (cert : CopyPropCert)
    (h : checkCopyPropCertFast fns fn fn' slice pre liveIn cmap pcMap cert = true) :
    checkCopyPropCert fns fn fn' slice pre liveIn cmap pcMap
      (padCert fn.numSlots.toNat fn'.numSlots.toNat cert) = true := by
  unfold checkCopyPropCertFast at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hsz_r, hsz_vc⟩, hsz_df⟩, hsz_pc⟩, hsz_pe⟩, hr0⟩,
    h0vc⟩, h0df⟩, h0pc⟩, h0pe⟩, hall⟩
  let ns := fn.numSlots.toNat; let ns' := fn'.numSlots.toNat
  have hreach_sz : ∀ s, s < slice.size → cert.reach.getD s false = true →
      ((cert.vConst.getD s #[]).isEmpty = true ∨ (cert.vConst.getD s #[]).size = ns) ∧
      ((cert.defd.getD s #[]).isEmpty = true ∨ (cert.defd.getD s #[]).size = ns) ∧
      ((cert.pConst.getD s #[]).isEmpty = true ∨ (cert.pConst.getD s #[]).size = ns') ∧
      ((cert.pEq.getD s #[]).isEmpty = true ∨ (cert.pEq.getD s #[]).size = ns') := by
    intro s hs hr
    have hst := checkAllStepsFast_forall fns fn fn' slice pre liveIn _ cmap pcMap cert 0 slice.size
      hall s (Nat.zero_le _) hs hr
    unfold checkCertStepFast at hst
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hst
    exact ⟨hst.1.1.1.1.1.1, hst.1.1.1.1.1.2, hst.1.1.1.1.2, hst.1.1.1.2⟩
  have ⟨h0_v, h0_d, h0_p, h0_e⟩ :
      ((cert.vConst.getD 0 #[]).isEmpty = true ∨ (cert.vConst.getD 0 #[]).size = ns) ∧
      ((cert.defd.getD 0 #[]).isEmpty = true ∨ (cert.defd.getD 0 #[]).size = ns) ∧
      ((cert.pConst.getD 0 #[]).isEmpty = true ∨ (cert.pConst.getD 0 #[]).size = ns') ∧
      ((cert.pEq.getD 0 #[]).isEmpty = true ∨ (cert.pEq.getD 0 #[]).size = ns') :=
    ⟨Or.imp id And.left h0vc, Or.imp id And.left h0df,
     Or.imp id And.left h0pc, Or.imp id And.left h0pe⟩
  have h0_pos : 0 < slice.size :=
    match Nat.lt_or_ge 0 slice.size with
    | .inl h => h
    | .inr h => by
      have : slice.size = 0 := by omega
      rw [this] at hsz_r; simp [Array.getD, hsz_r] at hr0
  unfold checkCopyPropCert padCert; dsimp only
  simp only [Array.size_map, hsz_r, hsz_vc, hsz_df, hsz_pc, hsz_pe, beq_self_eq_true, hr0,
    Bool.and_eq_true, Bool.true_and, Bool.and_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · refine allBelow_of_forall ns _ fun v hv => ?_
    rw [array_map_getD _ _ #[] #[] 0 (by omega), array_map_getD _ _ #[] #[] 0 (by omega),
      padOpt_getD ns _ h0_v v, padBool_getD ns _ h0_d v]
    have hv1 : (cert.vConst.getD 0 #[]).getD v none == none := by
      rcases h0vc with he | ⟨_, hb⟩
      · rw [empty_getD _ he]; rfl
      · exact (allBelow_iff ns _).mp hb v hv
    have hv2 : !((cert.defd.getD 0 #[]).getD v false) = true := by
      rcases h0df with he | ⟨_, hb⟩
      · rw [empty_getD _ he]; rfl
      · exact (allBelow_iff ns _).mp hb v hv
    rw [Bool.and_eq_true]; exact ⟨hv1, hv2⟩
  · refine allBelow_of_forall ns' _ fun p hp => ?_
    rw [array_map_getD _ _ #[] #[] 0 (by omega), array_map_getD _ _ #[] #[] 0 (by omega),
      padOpt_getD ns' _ h0_p p, padOpt_getD ns' _ h0_e p]
    have hp1 : (cert.pConst.getD 0 #[]).getD p none == none := by
      rcases h0pc with he | ⟨_, hb⟩
      · rw [empty_getD _ he]; rfl
      · exact (allBelow_iff ns' _).mp hb p hp
    have hp2 : (cert.pEq.getD 0 #[]).getD p none == none := by
      rcases h0pe with he | ⟨_, hb⟩
      · rw [empty_getD _ he]; rfl
      · exact (allBelow_iff ns' _).mp hb p hp
    rw [Bool.and_eq_true]; exact ⟨hp1, hp2⟩
  · refine allBelow_of_forall slice.size _ fun k hk => ?_
    cases hrk : cert.reach.getD k false with
    | false => rfl
    | true =>
      have hst := checkAllStepsFast_forall fns fn fn' slice pre liveIn _
        cmap pcMap cert 0 slice.size
        hall k (Nat.zero_le _) hk hrk
      have hs := checkCertStepFast_sound fns fn fn' slice pre liveIn cmap pcMap cert k hk
        hsz_vc hsz_df hsz_pc hsz_pe hreach_sz hst
      dsimp only at hs
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq]
      exact ⟨⟨⟨⟨⟨⟨hs.1, hs.2.1⟩, hs.2.2.1⟩, hs.2.2.2.1⟩, hs.2.2.2.2.1⟩, hs.2.2.2.2.2.1⟩,
        hs.2.2.2.2.2.2⟩

end LeanQbe.T.FastInterp
