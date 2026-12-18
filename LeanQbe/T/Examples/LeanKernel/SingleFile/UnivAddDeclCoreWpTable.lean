/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpBase
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Linear-Probing `LkEnv` Table Invariant (`UnivAddDeclCoreWpTable`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `<= std3`, `#assert_std3` on
100% of public declarations, `0` `sorry`, `0` `maxHeartbeats`) open-addressed linear-probing
hash-table invariants for `LkEnv`:

- `entryToSlot`, `slotToEntry`, `lkEnvEntriesMem_eq_lkEnvSlots`, `lkEnvSlots_eq_lkEnvEntriesMem`,
- `probeDist`, `LkEnvProbeWf`, `lkEnvProbeWf_nil`, `lkEnvProbeWf_replicate_empty`,
- `lkEnvFindSlot_ne_none_of_probeWf`, `lkEnvFindSlot_some_props`,
- `lkEnvRehashInsertOne_props`, `lkEnvRehashFold_props`, `lkEnvFindInsertSlot_set_props`,
- `cleanBit_and3_eq`, `lkEnvSetEntryClean_preserves_slots_wf`,
- `lkEnvLiveMemWf`, `lkEnvLiveMemWf_to_liveMem`, `lkEnvLiveMemWf_mono_on`, `lkEnvLiveMemWf_mono`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpTable

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsEnv
open LeanQbe.T.Examples.LeanKernel.Env.ProofsEnvMut
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpBase

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivAddDeclCoreWpTable leaked arch imports: {arch.toList}"

public section
/-! ## 3. Linear-Probing `LkEnv` Table Invariant (`LkEnvProbeWf`, `lkEnvLiveMemWf`) -/

/-- Conversion between `Env.Spec.LkEnvEntryVal` and `Env.ProofsEnv.LkEnvSlot`. -/
@[expose] def entryToSlot (e : LkEnvEntryVal) : LkEnvSlot :=
  ⟨e.name, e.hash, e.cinfo, e.state⟩

/-- Inverse conversion between `Env.ProofsEnv.LkEnvSlot` and `Env.Spec.LkEnvEntryVal`. -/
@[expose] def slotToEntry (s : LkEnvSlot) : LkEnvEntryVal :=
  ⟨s.name, s.hash, s.cinfo, s.state⟩

theorem slotToEntry_entryToSlot (e : LkEnvEntryVal) : slotToEntry (entryToSlot e) = e := rfl
theorem entryToSlot_slotToEntry (s : LkEnvSlot) : entryToSlot (slotToEntry s) = s := rfl

theorem lkEnvEntriesMem_eq_lkEnvSlots (base : BitVec 64) (slots : List LkEnvEntryVal) :
    lkEnvEntriesMem base slots = lkEnvSlots base (slots.map entryToSlot) := by
  induction slots generalizing base with
  | nil => rfl
  | cons e es ih =>
    simp only [lkEnvEntriesMem, List.map_cons, lkEnvSlots, LkEnvEntryVal.atPtr, LkEnvSlot.atPtr,
      entryToSlot]
    rw [ih]

theorem lkEnvSlots_eq_lkEnvEntriesMem (base : BitVec 64) (slots : List LkEnvSlot) :
    lkEnvSlots base slots = lkEnvEntriesMem base (slots.map slotToEntry) := by
  rw [lkEnvEntriesMem_eq_lkEnvSlots, List.map_map]
  have h : entryToSlot ∘ slotToEntry = id := by funext s; rfl
  rw [h, List.map_id]

/-- Cyclic linear-probe distance from `start % cap` to `target` modulo `cap`. -/
@[expose] def probeDist (cap start target : Nat) : Nat :=
  (target + cap - start % cap) % cap

/-- Open-addressed linear-probing completeness invariant: every `USED` slot `slots[j]` has no
`EMPTY` (`(state &&& 3#64) = 0#64`) slot strictly before `j` on the cyclic probe path from
`slots[j].hash.toNat % slots.length`. -/
@[expose] def LkEnvProbeWf (slots : List LkEnvSlot) : Prop :=
  ∀ (j : Nat) (hj : j < slots.length),
    (slots[j].state &&& 3#64) = 1#64 →
    let cap := slots.length
    let start := slots[j].hash.toNat % cap
    ∀ (d : Nat), d < probeDist cap start j →
      ((slots[(start + d) % cap]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le j) hj))).state &&&
        3#64) ≠ 0#64

theorem lkEnvProbeWf_nil : LkEnvProbeWf [] := fun _ hj => by cases hj

theorem lkEnvProbeWf_replicate_empty (n : Nat) :
    LkEnvProbeWf (List.replicate n LkEnvSlot.empty) := by
  intro j hj hu
  rw [List.getElem_replicate] at hu
  exact absurd hu (by decide)

private theorem probeDist_zero_iff {cap s t : Nat} (hs : s < cap) (ht : t < cap) :
    probeDist cap s t = 0 ↔ s = t := by
  unfold probeDist; rw [Nat.mod_eq_of_lt hs]
  constructor
  · intro h0
    by_cases hle : s ≤ t
    · have e : t + cap - s = (t - s) + cap := by omega
      rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h0; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at h0; omega
  · rintro rfl; rw [Nat.add_sub_cancel_left, Nat.mod_self]

private theorem probeDist_step {cap s t : Nat} (hs : s < cap) (ht : t < cap) (hne : s ≠ t) :
    probeDist cap ((s + 1) % cap) t + 1 = probeDist cap s t := by
  unfold probeDist
  have hpos : 0 < cap := by omega
  rw [Nat.mod_eq_of_lt hs, Nat.mod_mod]
  by_cases h1 : s + 1 = cap
  · rw [h1, Nat.mod_self, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt ht]
    have e : t + cap - s = t + 1 := by omega
    rw [e, Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.mod_eq_of_lt (by omega : s + 1 < cap)]
    by_cases hle : s + 1 ≤ t
    · have e1 : t + cap - (s + 1) = (t - (s + 1)) + cap := by omega
      have e2 : t + cap - s = (t - s) + cap := by omega
      rw [e1, e2, Nat.add_mod_right, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega

/-- Key linear-probing completeness theorem: under `LkEnvProbeWf`, `lkEnvFindSlot` NEVER returns
`none` when a matching `USED` slot `j` exists in `slots`! -/
theorem lkEnvFindSlot_ne_none_of_probeWf {slots : List LkEnvSlot} {kns : Nat → Option LkName}
    {cap h : BitVec 64} {qnm : LkName} {j : Nat}
    (hcap0 : cap ≠ 0#64) (hpow : (cap &&& (cap - 1#64)) = 0#64) (hlen : slots.length = cap.toNat)
    (hpwf : LkEnvProbeWf slots) (hj : j < slots.length)
    (hused : (slots[j].state &&& 3#64) = 1#64) (hhash : slots[j].hash = h)
    (hkn : kns j = some qnm) :
    lkEnvFindSlot slots kns h qnm (cap - 1#64) (h &&& (cap - 1#64)) cap.toNat ≠ none := by
  have hcapPos : 0 < cap.toNat := by
    by_cases h0 : cap.toNat = 0
    · exact absurd (BitVec.eq_of_toNat_eq h0) hcap0
    · omega
  have haux : ∀ (k : Nat) (idx : BitVec 64) (fuel : Nat),
      idx.toNat < cap.toNat → k < fuel → probeDist cap.toNat idx.toNat j = k →
      (∀ d, d < k →
        ((slots[(idx.toNat + d) % cap.toNat]'(by rw [hlen]; exact Nat.mod_lt _ hcapPos)).state &&&
          3#64) ≠ 0#64) →
      lkEnvFindSlot slots kns h qnm (cap - 1#64) idx fuel ≠ none := by
    intro k
    induction k with
    | zero =>
      intro idx fuel hilt hltf hpd _
      cases fuel with
      | zero => omega
      | succ f' =>
        have heq : idx.toNat = j := (probeDist_zero_iff hilt (hlen ▸ hj)).mp hpd
        unfold lkEnvFindSlot
        rw [List.getElem?_eq_getElem (by omega)]; dsimp only
        have hst1 : ((slots[idx.toNat]'(by omega)).state &&& 3#64) = 1#64 := by
          simpa [heq] using hused
        have hst0 : ((slots[idx.toNat]'(by omega)).state &&& 3#64) ≠ 0#64 := by
          rw [hst1]; decide
        have hh1 : (slots[idx.toNat]'(by omega)).hash = h := by simpa [heq] using hhash
        have hk1 : kns idx.toNat = some qnm := by simpa [heq] using hkn
        rw [ite_eq_right hst0, ite_eq_left ⟨hst1, hh1, hk1⟩]; intro hc; cases hc
    | succ k' ih =>
      intro idx fuel hilt hltf hpd hne0
      cases fuel with
      | zero => omega
      | succ f' =>
        have hne : idx.toNat ≠ j := fun he => by
          rw [(probeDist_zero_iff hilt (hlen ▸ hj)).mpr he] at hpd; omega
        unfold lkEnvFindSlot
        rw [List.getElem?_eq_getElem (by omega)]; dsimp only
        have hcurNe : ((slots[idx.toNat]'(by omega)).state &&& 3#64) ≠ 0#64 := by
          have h0 := hne0 0 (Nat.zero_lt_succ _)
          simpa [Nat.add_zero, Nat.mod_eq_of_lt hilt] using h0
        rw [ite_eq_right hcurNe]
        split
        · intro hc; cases hc
        · have hnxtEq := bv64_next_mod_eq hcap0 hpow hilt cap.isLt
          have hnxtLt : ((idx + 1#64) &&& (cap - 1#64)).toNat < cap.toNat :=
            bv64_and_mask_lt hcap0 hpow
          have hpd' : probeDist cap.toNat ((idx + 1#64) &&& (cap - 1#64)).toNat j = k' := by
            rw [hnxtEq]
            have hs := probeDist_step hilt (hlen ▸ hj) hne; omega
          refine ih ((idx + 1#64) &&& (cap - 1#64)) f' hnxtLt (by omega) hpd' fun d hd => ?_
          have hmod : (((idx + 1#64) &&& (cap - 1#64)).toNat + d) % cap.toNat =
              (idx.toNat + (d + 1)) % cap.toNat := by
            rw [hnxtEq, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
              show idx.toNat + 1 + d = idx.toNat + (d + 1) by omega]
          have h1 := hne0 (d + 1) (Nat.succ_lt_succ hd)
          simpa only [hmod] using h1
  have hstEq : (h &&& (cap - 1#64)).toNat = h.toNat % cap.toNat := bv64_and_mask_eq_mod hcap0 hpow
  have hstLt : (h &&& (cap - 1#64)).toNat < cap.toNat := bv64_and_mask_lt hcap0 hpow
  have hpdLt : probeDist cap.toNat (h &&& (cap - 1#64)).toNat j < cap.toNat :=
    Nat.mod_lt _ hcapPos
  refine haux (probeDist cap.toNat (h &&& (cap - 1#64)).toNat j) (h &&& (cap - 1#64)) cap.toNat
    hstLt hpdLt rfl fun d hd => ?_
  have h1 := hpwf j hj hused d
  have hpdEq : probeDist cap.toNat (h &&& (cap - 1#64)).toNat j =
      probeDist slots.length (slots[j].hash.toNat % slots.length) j := by
    rw [hstEq, hlen, hhash]
  rw [hpdEq] at hd
  have h2 := h1 hd
  have hmod : ((h &&& (cap - 1#64)).toNat + d) % cap.toNat =
      (slots[j].hash.toNat % slots.length + d) % slots.length := by
    rw [hstEq, hlen, hhash]
  simpa only [hmod] using h2

/-- Soundness of `lkEnvFindSlot` returning `some j`: `j` is in bounds, `USED`, matching `h` and
`kns j = some qnm`. -/
theorem lkEnvFindSlot_some_props {slots : List LkEnvSlot} {kns : Nat → Option LkName}
    {h mask : BitVec 64} {qnm : LkName} :
    ∀ {idx : BitVec 64} {fuel j : Nat},
      lkEnvFindSlot slots kns h qnm mask idx fuel = some j →
      ∃ hj : j < slots.length,
        (slots[j].state &&& 3#64) = 1#64 ∧ slots[j].hash = h ∧ kns j = some qnm := by
  intro idx fuel
  induction fuel generalizing idx with
  | zero => intro _ hc; cases hc
  | succ f ih =>
    intro j hc
    unfold lkEnvFindSlot at hc
    cases hg : slots[idx.toNat]? with
    | none => rw [hg] at hc; cases hc
    | some s =>
      rw [hg] at hc; dsimp only at hc
      by_cases h0 : (s.state &&& 3#64) = 0#64
      · rw [ite_eq_left h0] at hc; cases hc
      rw [ite_eq_right h0] at hc
      by_cases h1 : (s.state &&& 3#64) = 1#64 ∧ s.hash = h ∧ kns idx.toNat = some qnm
      · rw [ite_eq_left h1] at hc; injection hc with heq; subst heq
        have ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp hg
        exact ⟨hlt, hget ▸ h1.1, hget ▸ h1.2.1, h1.2.2⟩
      · rw [ite_eq_right h1] at hc; exact ih hc

private theorem lkEnvProbeWf_set_used {slots : List LkEnvSlot} {i : Nat} {s : LkEnvSlot}
    (hpwf : LkEnvProbeWf slots) (hi : i < slots.length) (hused : (s.state &&& 3#64) = 1#64)
    (hchain : ∀ d, d < probeDist slots.length (s.hash.toNat % slots.length) i →
      ((slots[(s.hash.toNat % slots.length + d) % slots.length]'(Nat.mod_lt _
        (Nat.lt_of_le_of_lt (Nat.zero_le i) hi))).state &&& 3#64) ≠ 0#64) :
    LkEnvProbeWf (slots.set i s) := by
  unfold LkEnvProbeWf; intro j hj hju; dsimp only; intro d hd
  have hlen : (slots.set i s).length = slots.length := List.length_set
  have hlt : j < slots.length := hlen ▸ hj
  have hpos : 0 < slots.length := Nat.lt_of_le_of_lt (Nat.zero_le j) hlt
  have hidxLt : ((slots.set i s)[j].hash.toNat % (slots.set i s).length + d) %
      (slots.set i s).length < slots.length := by rw [hlen]; exact Nat.mod_lt _ hpos
  let kIdx := ((slots.set i s)[j].hash.toNat % (slots.set i s).length + d) % (slots.set i s).length
  change ((slots.set i s)[kIdx]'(hlen.symm ▸ hidxLt)).state &&& 3#64 ≠ 0#64
  by_cases hkeq : i = kIdx
  · simp only [← hkeq, List.getElem_set_self, hused]; decide
  · simp only [List.getElem_set_ne hkeq]
    dsimp only [kIdx]
    by_cases hji : j = i
    · subst hji
      simp only [List.getElem_set_self, hlen] at hd ⊢
      exact hchain d hd
    · have hij : i ≠ j := Ne.symm hji
      simp only [List.getElem_set_ne hij, hlen] at hju hd ⊢
      exact hpwf j hlt hju d hd

private theorem lkEnvCountUsed_set_nonused :
    ∀ (xs : List LkEnvSlot) (dst : Nat) (s : LkEnvSlot) (hdst : dst < xs.length),
      ((xs[dst]'hdst).state &&& 3#64) ≠ 1#64 →
      (s.state &&& 3#64) = 1#64 →
      lkEnvCountUsed (xs.set dst s) = lkEnvCountUsed xs + 1
  | [], _, _, hdst, _, _ => by cases hdst
  | x :: xs, 0, s, _, hne, hused => by
    simp only [List.getElem_cons_zero] at hne
    simp only [lkEnvCountUsed, List.set_cons_zero, List.countP_cons, beq_iff_eq, hused,
      ↓reduceIte, hne]
  | x :: xs, k + 1, s, hdst, hne, hused => by
    simp only [List.getElem_cons_succ] at hne
    simp only [lkEnvCountUsed, List.set_cons_succ, List.countP_cons]
    have hsub := lkEnvCountUsed_set_nonused xs k s (Nat.lt_of_succ_lt_succ hdst) hne hused
    simp only [lkEnvCountUsed] at hsub; omega

/-- Preservation of `USED` membership, `LkEnvCountUsed`, and `LkEnvProbeWf` under
`lkEnvRehashInsertOne` whenever `lkEnvCountUsed acc < acc.length`. -/
theorem lkEnvRehashInsertOne_props {acc : List LkEnvSlot} {cap : BitVec 64} {s : LkEnvSlot}
    (hcap0 : cap ≠ 0#64) (hpow : (cap &&& (cap - 1#64)) = 0#64) (hlen : acc.length = cap.toNat)
    (hlt : lkEnvCountUsed acc < acc.length) (hused : (s.state &&& 3#64) = 1#64)
    (hpwf : LkEnvProbeWf acc) :
    let res := lkEnvRehashInsertOne acc (cap - 1#64) s (s.hash &&& (cap - 1#64)) cap.toNat
    res.length = acc.length ∧
    lkEnvCountUsed res = lkEnvCountUsed acc + 1 ∧
    LkEnvProbeWf res ∧
    (∀ ent, (ent ∈ res ∧ (ent.state &&& 3#64) = 1#64) ↔
      ent = s ∨ (ent ∈ acc ∧ (ent.state &&& 3#64) = 1#64)) := by
  have hcapPos : 0 < cap.toNat := by
    by_cases h0 : cap.toNat = 0
    · exact absurd (BitVec.eq_of_toNat_eq h0) hcap0
    · omega
  have hExFree : ∃ (j : Nat) (hj : j < acc.length), ((acc[j]'hj).state &&& 3#64) ≠ 1#64 := by
    clear hpwf hlen hcap0 hpow hcapPos
    induction acc with
    | nil => simp at hlt
    | cons x xs ih =>
      by_cases h1 : (x.state &&& 3#64) = 1#64
      · simp only [lkEnvCountUsed, List.countP_cons, beq_iff_eq, h1, ↓reduceIte,
          List.length_cons] at hlt
        obtain ⟨j, hj, hnj⟩ := ih (by unfold lkEnvCountUsed; omega)
        exact ⟨j + 1, Nat.succ_lt_succ hj, hnj⟩
      · exact ⟨0, Nat.zero_lt_succ _, h1⟩
  obtain ⟨jFree, hjFree, hFreeNe⟩ := hExFree
  have hStep : ∀ (k : Nat) (idx : BitVec 64) (fuel : Nat),
      idx.toNat < cap.toNat →
      k < fuel →
      (∃ (jf : Nat) (hjf : jf < cap.toNat),
        ((acc[jf]'(hlen ▸ hjf)).state &&& 3#64) ≠ 1#64 ∧ probeDist cap.toNat idx.toNat jf = k) →
      (∀ d, d < probeDist cap.toNat (s.hash.toNat % cap.toNat) idx.toNat →
        ((acc[(s.hash.toNat % cap.toNat + d) % cap.toNat]'(by
            rw [hlen]; exact Nat.mod_lt _ hcapPos)).state &&& 3#64) = 1#64) →
      let res := lkEnvRehashInsertOne acc (cap - 1#64) s idx fuel
      ∃ (dst : Nat) (hdst : dst < acc.length), ((acc[dst]'hdst).state &&& 3#64) ≠ 1#64 ∧
        res = acc.set dst s ∧
        ∀ d, d < probeDist acc.length (s.hash.toNat % acc.length) dst →
          ((acc[(s.hash.toNat % acc.length + d) % acc.length]'(Nat.mod_lt _
            (by omega))).state &&& 3#64) ≠ 0#64 := by
    intro k
    induction k with
    | zero =>
      intro idx fuel hilt hltf ⟨jf, hjf, hneF, hpd0⟩ hprev
      cases fuel with
      | zero => omega
      | succ f' =>
        have heq : idx.toNat = jf := (probeDist_zero_iff hilt hjf).mp hpd0
        unfold lkEnvRehashInsertOne
        rw [List.getElem?_eq_getElem (by omega)]; dsimp only
        have hnu : ((acc[idx.toNat]'(by omega)).state &&& 3#64) ≠ 1#64 := by
          simpa [heq] using hneF
        rw [ite_eq_right hnu]
        refine ⟨idx.toNat, by omega, hnu, rfl, fun d hd => ?_⟩
        simp only [hlen] at hd ⊢
        have h1 := hprev d hd
        rw [h1]; decide
    | succ k' ih =>
      intro idx fuel hilt hltf ⟨jf, hjf, hneF, hpdS⟩ hprev
      cases fuel with
      | zero => omega
      | succ f' =>
        unfold lkEnvRehashInsertOne
        rw [List.getElem?_eq_getElem (by omega)]; dsimp only
        by_cases hu : ((acc[idx.toNat]'(by omega)).state &&& 3#64) = 1#64
        · rw [ite_eq_left hu]
          have hne : idx.toNat ≠ jf := fun he => by
            rw [(probeDist_zero_iff hilt hjf).mpr he] at hpdS; omega
          have hnxtEq := bv64_next_mod_eq hcap0 hpow hilt cap.isLt
          have hnxtLt : ((idx + 1#64) &&& (cap - 1#64)).toNat < cap.toNat :=
            bv64_and_mask_lt hcap0 hpow
          have hpd' : probeDist cap.toNat ((idx + 1#64) &&& (cap - 1#64)).toNat jf = k' := by
            rw [hnxtEq]; have hs := probeDist_step hilt hjf hne; omega
          have hstartLt : s.hash.toNat % cap.toNat < cap.toNat := Nat.mod_lt _ hcapPos
          have hnxtNeStart : ((idx + 1#64) &&& (cap - 1#64)).toNat ≠ s.hash.toNat % cap.toNat →
              probeDist cap.toNat (s.hash.toNat % cap.toNat)
                ((idx + 1#64) &&& (cap - 1#64)).toNat =
              probeDist cap.toNat (s.hash.toNat % cap.toNat) idx.toNat + 1 := by
            intro hns
            rw [hnxtEq] at hns ⊢
            unfold probeDist; rw [Nat.mod_eq_of_lt hstartLt]
            generalize s.hash.toNat % cap.toNat = sm at hstartLt hns ⊢
            have h1 : (idx.toNat + 1) % cap.toNat =
                if idx.toNat + 1 = cap.toNat then 0 else idx.toNat + 1 := by
              by_cases he : idx.toNat + 1 = cap.toNat
              · rw [ite_eq_left he, he, Nat.mod_self]
              · rw [ite_eq_right he, Nat.mod_eq_of_lt (by omega)]
            rw [h1] at hns ⊢
            by_cases he : idx.toNat + 1 = cap.toNat
            · rw [ite_eq_left he] at hns ⊢
              rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : cap.toNat - sm < cap.toNat)]
              have e2 : idx.toNat + cap.toNat - sm = (cap.toNat - 1 - sm) + cap.toNat := by omega
              rw [e2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
            · rw [ite_eq_right he] at hns ⊢
              by_cases hle : sm ≤ idx.toNat
              · have e1 : idx.toNat + 1 + cap.toNat - sm =
                    (idx.toNat + 1 - sm) + cap.toNat := by omega
                have e2 : idx.toNat + cap.toNat - sm =
                    (idx.toNat - sm) + cap.toNat := by omega
                rw [e1, e2, Nat.add_mod_right, Nat.add_mod_right,
                  Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
              · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
          refine ih ((idx + 1#64) &&& (cap - 1#64)) f' hnxtLt (by omega) ⟨jf, hjf, hneF, hpd'⟩
            fun d hd => ?_
          by_cases hns : ((idx + 1#64) &&& (cap - 1#64)).toNat = s.hash.toNat % cap.toNat
          · rw [hns, (probeDist_zero_iff hstartLt hstartLt).mpr rfl] at hd; omega
          · rw [hnxtNeStart hns] at hd
            by_cases hdl : d < probeDist cap.toNat (s.hash.toNat % cap.toNat) idx.toNat
            · exact hprev d hdl
            · have hdEq : d = probeDist cap.toNat (s.hash.toNat % cap.toNat) idx.toNat := by omega
              subst hdEq
              have hidxEq : (s.hash.toNat % cap.toNat +
                  probeDist cap.toNat (s.hash.toNat % cap.toNat) idx.toNat) % cap.toNat =
                  idx.toNat := by
                unfold probeDist; rw [Nat.mod_eq_of_lt hstartLt]
                generalize s.hash.toNat % cap.toNat = sm at hstartLt ⊢
                by_cases hle : sm ≤ idx.toNat
                · have e1 : idx.toNat + cap.toNat - sm = (idx.toNat - sm) + cap.toNat := by omega
                  have hm1 : (idx.toNat - sm) % cap.toNat = idx.toNat - sm :=
                    Nat.mod_eq_of_lt (by omega)
                  rw [e1, Nat.add_mod_right, hm1, Nat.add_sub_of_le hle, Nat.mod_eq_of_lt hilt]
                · have hm1 : (idx.toNat + cap.toNat - sm) % cap.toNat =
                      idx.toNat + cap.toNat - sm := Nat.mod_eq_of_lt (by omega)
                  rw [hm1,
                    show sm + (idx.toNat + cap.toNat - sm) = idx.toNat + cap.toNat by omega,
                    Nat.add_mod_right, Nat.mod_eq_of_lt hilt]
              simpa only [hidxEq] using hu
        · rw [ite_eq_right hu]
          refine ⟨idx.toNat, by omega, hu, rfl, fun d hd => ?_⟩
          simp only [hlen] at hd ⊢; have h1 := hprev d hd; rw [h1]; decide
  have hstEq : (s.hash &&& (cap - 1#64)).toNat = s.hash.toNat % cap.toNat :=
    bv64_and_mask_eq_mod hcap0 hpow
  have hstLt : (s.hash &&& (cap - 1#64)).toNat < cap.toNat := bv64_and_mask_lt hcap0 hpow
  have hpdLt : probeDist cap.toNat (s.hash &&& (cap - 1#64)).toNat jFree < cap.toNat :=
    Nat.mod_lt _ hcapPos
  obtain ⟨dst, hdstLt, hdstNe, hresEq, hchain⟩ :=
    hStep (probeDist cap.toNat (s.hash &&& (cap - 1#64)).toNat jFree) (s.hash &&& (cap - 1#64))
      cap.toNat hstLt hpdLt ⟨jFree, by omega, hFreeNe, rfl⟩ (by
        intro d hd
        rw [hstEq, (probeDist_zero_iff (Nat.mod_lt _ hcapPos) (Nat.mod_lt _ hcapPos)).mpr rfl] at hd
        omega)
  dsimp only
  rw [hresEq]
  refine ⟨List.length_set, lkEnvCountUsed_set_nonused acc dst s hdstLt hdstNe hused,
    lkEnvProbeWf_set_used hpwf hdstLt hused hchain, ?_⟩
  intro ent
  constructor
  · rintro ⟨hmem, hentU⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hmem
    have hk' : k < acc.length := by simpa using hk
    by_cases hkd : dst = k
    · left; subst hkd; simp [List.getElem_set_self]
    · right; simp only [List.getElem_set_ne hkd] at hentU ⊢
      exact ⟨List.getElem_mem hk', hentU⟩
  · rintro (rfl | ⟨hmem, hentU⟩)
    · exact ⟨List.mem_iff_getElem.mpr ⟨dst, by simpa using hdstLt, by simp⟩, hused⟩
    · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hmem
      have hkd : dst ≠ k := fun he => by subst he; exact hdstNe hentU
      exact ⟨List.mem_iff_getElem.mpr ⟨k, by simpa using hk, by simp [List.getElem_set_ne hkd]⟩,
        hentU⟩

/-- Complete preservation theorem for `lkEnvRehashFold`: preserves length, `lkEnvCountUsed`,
`LkEnvProbeWf`, and exact `USED`-slot membership! -/
theorem lkEnvRehashFold_props {newCap : BitVec 64} {oldSlots : List LkEnvSlot}
    (hnc0 : newCap ≠ 0#64) (hpow : (newCap &&& (newCap - 1#64)) = 0#64)
    (hlt : lkEnvCountUsed oldSlots < newCap.toNat) :
    let res := lkEnvRehashFold newCap (List.replicate newCap.toNat LkEnvSlot.empty) oldSlots
    res.length = newCap.toNat ∧
    lkEnvCountUsed res = lkEnvCountUsed oldSlots ∧
    LkEnvProbeWf res ∧
    (∀ ent, (ent ∈ res ∧ (ent.state &&& 3#64) = 1#64) ↔
      (ent ∈ oldSlots ∧ (ent.state &&& 3#64) = 1#64)) := by
  have hGen : ∀ (rest acc : List LkEnvSlot),
      acc.length = newCap.toNat →
      lkEnvCountUsed acc + lkEnvCountUsed rest < newCap.toNat →
      LkEnvProbeWf acc →
      let res := lkEnvRehashFold newCap acc rest
      res.length = newCap.toNat ∧
      lkEnvCountUsed res = lkEnvCountUsed acc + lkEnvCountUsed rest ∧
      LkEnvProbeWf res ∧
      (∀ ent, (ent ∈ res ∧ (ent.state &&& 3#64) = 1#64) ↔
        (ent ∈ acc ∧ (ent.state &&& 3#64) = 1#64) ∨
        (ent ∈ rest ∧ (ent.state &&& 3#64) = 1#64)) := by
    intro rest
    induction rest with
    | nil =>
      intro acc hlen _ hpwf
      dsimp only [lkEnvRehashFold]
      exact ⟨hlen, by simp [lkEnvCountUsed], hpwf, fun ent => by simp⟩
    | cons s ss ih =>
      intro acc hlen hsum hpwf
      dsimp only [lkEnvRehashFold]
      by_cases hu : (s.state &&& 3#64) = 1#64
      · rw [ite_eq_left hu]
        have hcs : lkEnvCountUsed (s :: ss) = lkEnvCountUsed ss + 1 := by
          simp [lkEnvCountUsed, hu]
        obtain ⟨hl1, hc1, hp1, hm1⟩ :=
          lkEnvRehashInsertOne_props hnc0 hpow hlen (by omega) hu hpwf
        obtain ⟨hl2, hc2, hp2, hm2⟩ := ih _ (hl1.trans hlen) (by omega) hp1
        refine ⟨hl2, by omega, hp2, fun ent => ?_⟩
        rw [hm2 ent, hm1 ent]
        simp only [List.mem_cons]
        constructor
        · rintro ((rfl | hacc) | hss)
          · exact Or.inr ⟨Or.inl rfl, hu⟩
          · exact Or.inl hacc
          · exact Or.inr ⟨Or.inr hss.1, hss.2⟩
        · rintro (hacc | ⟨rfl | hss, hentU⟩)
          · exact Or.inl (Or.inr hacc)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr ⟨hss, hentU⟩
      · rw [ite_eq_right hu]
        have hcs : lkEnvCountUsed (s :: ss) = lkEnvCountUsed ss := by
          simp [lkEnvCountUsed, hu]
        obtain ⟨hl2, hc2, hp2, hm2⟩ := ih acc hlen (by omega) hpwf
        refine ⟨hl2, by omega, hp2, fun ent => ?_⟩
        rw [hm2 ent]
        simp only [List.mem_cons]
        constructor
        · rintro (hacc | hss)
          · exact Or.inl hacc
          · exact Or.inr ⟨Or.inr hss.1, hss.2⟩
        · rintro (hacc | ⟨rfl | hss, hentU⟩)
          · exact Or.inl hacc
          · exact absurd hentU hu
          · exact Or.inr ⟨hss, hentU⟩
  have hEmptyCount : lkEnvCountUsed (List.replicate newCap.toNat LkEnvSlot.empty) = 0 := by
    induction newCap.toNat with
    | zero => rfl
    | succ k ih =>
      simp only [lkEnvCountUsed, List.replicate_succ, List.countP_cons, LkEnvSlot.empty] at ih ⊢
      exact ih
  obtain ⟨h1, h2, h3, h4⟩ := hGen oldSlots (List.replicate newCap.toNat LkEnvSlot.empty)
    (List.length_replicate) (by omega) (lkEnvProbeWf_replicate_empty _)
  refine ⟨h1, by omega, h3, fun ent => ?_⟩
  rw [h4 ent]
  constructor
  · rintro (⟨hmem, hu⟩ | h)
    · rw [List.mem_replicate] at hmem; rw [hmem.2] at hu; exact absurd hu (by decide)
    · exact h
  · exact Or.inr

/-- Every non-`USED` slot in `lkEnvRehashFold newCap (replicate newCap empty) oldSlots` still has
`name = 0#64` (it was never overwritten from `LkEnvSlot.empty`). -/
theorem lkEnvRehashFold_unused_name_zero {newCap : BitVec 64} {oldSlots : List LkEnvSlot} :
    ∀ ent ∈ lkEnvRehashFold newCap (List.replicate newCap.toNat LkEnvSlot.empty) oldSlots,
      (ent.state &&& 3#64) ≠ 1#64 → ent.name = 0#64 := by
  have hIns : ∀ (slots : List LkEnvSlot) (mask idx : BitVec 64) (s : LkEnvSlot) (fuel : Nat),
      (s.state &&& 3#64) = 1#64 →
      (∀ e ∈ slots, (e.state &&& 3#64) ≠ 1#64 → e.name = 0#64) →
      ∀ e ∈ lkEnvRehashInsertOne slots mask s idx fuel,
        (e.state &&& 3#64) ≠ 1#64 → e.name = 0#64 := by
    intro slots mask idx s fuel hsU hbase
    induction fuel generalizing idx with
    | zero => exact hbase
    | succ f ih =>
      intro e he hne; unfold lkEnvRehashInsertOne at he
      cases hget : slots[idx.toNat]? with
      | none => rw [hget] at he; exact hbase e he hne
      | some cur =>
        rw [hget] at he; dsimp only at he
        by_cases hu : (cur.state &&& 3#64) = 1#64
        · rw [ite_eq_left hu] at he; exact ih _ e he hne
        · rw [ite_eq_right hu] at he
          have hi : idx.toNat < slots.length := by
            cases Nat.lt_or_ge idx.toNat slots.length with
            | inl h => exact h
            | inr h => rw [List.getElem?_eq_none h] at hget; cases hget
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
          rw [List.length_set] at hj
          by_cases hji : j = idx.toNat
          · subst hji; rw [List.getElem_set_self] at hne; exact absurd hsU hne
          · rw [List.getElem_set_ne (Ne.symm hji)] at hne ⊢
            exact hbase (slots[j]'hj) (List.getElem_mem hj) hne
  have hFold : ∀ (rest acc : List LkEnvSlot),
      (∀ e ∈ acc, (e.state &&& 3#64) ≠ 1#64 → e.name = 0#64) →
      ∀ e ∈ lkEnvRehashFold newCap acc rest, (e.state &&& 3#64) ≠ 1#64 → e.name = 0#64 := by
    intro rest
    induction rest with
    | nil => intro acc h; exact h
    | cons s ss ih =>
      intro acc h e he hne; dsimp only [lkEnvRehashFold] at he
      by_cases hu : (s.state &&& 3#64) = 1#64
      · rw [ite_eq_left hu] at he
        exact ih _ (hIns acc _ _ s _ hu h) e he hne
      · rw [ite_eq_right hu] at he; exact ih acc h e he hne
  exact hFold oldSlots _ fun e he _ => by
    rw [List.mem_replicate] at he; rw [he.2]; rfl

/-- Soundness & `LkEnvProbeWf` preservation for `lkEnvFindInsertSlot`: whenever it returns
`some (dst, reusedTomb)`, `dst < cap`, `slots[dst]` is NOT `USED`, and writing a `USED` entry
at `dst` preserves `LkEnvProbeWf`, increments `lkEnvCountUsed` by 1, and adds exactly that entry. -/
theorem lkEnvFindInsertSlot_set_props {slots : List LkEnvSlot} {cap name h cinfo : BitVec 64}
    {dst : BitVec 64} {reusedTomb : Bool}
    (hcap0 : cap ≠ 0#64) (hpow : (cap &&& (cap - 1#64)) = 0#64) (hlen : slots.length = cap.toNat)
    (hpwf : LkEnvProbeWf slots)
    (hfind : lkEnvFindInsertSlot slots (cap - 1#64) (h &&& (cap - 1#64)) cap cap cap.toNat =
      some (dst, reusedTomb)) :
    let sNew : LkEnvSlot := ⟨name, h, cinfo, 1#64⟩
    let slots' := slots.set dst.toNat sNew
    ∃ hdst : dst.toNat < slots.length,
      (slots[dst.toNat].state &&& 3#64) ≠ 1#64 ∧
      slots'.length = slots.length ∧
      lkEnvCountUsed slots' = lkEnvCountUsed slots + 1 ∧
      LkEnvProbeWf slots' ∧
      (∀ ent, (ent ∈ slots' ∧ (ent.state &&& 3#64) = 1#64) ↔
        ent = sNew ∨ (ent ∈ slots ∧ (ent.state &&& 3#64) = 1#64)) := by
  have hcapPos : 0 < cap.toNat := by
    by_cases h0 : cap.toNat = 0
    · exact absurd (BitVec.eq_of_toNat_eq h0) hcap0
    · omega
  have hstartLt : h.toNat % cap.toNat < cap.toNat := Nat.mod_lt _ hcapPos
  have haux : ∀ (fuel : Nat) (idx ft : BitVec 64),
      idx.toNat < cap.toNat →
      fuel ≤ cap.toNat →
      (idx.toNat = (h.toNat % cap.toNat + (cap.toNat - fuel)) % cap.toNat) →
      (∀ d, d < cap.toNat - fuel →
        ((slots[(h.toNat % cap.toNat + d) % cap.toNat]'(by
            rw [hlen]; exact Nat.mod_lt _ hcapPos)).state &&& 3#64) ≠ 0#64) →
      (ft = cap ∨
        (∃ hft : ft.toNat < cap.toNat,
          ((slots[ft.toNat]'(by omega)).state &&& 3#64) = 2#64 ∧
          probeDist cap.toNat (h.toNat % cap.toNat) ft.toNat < cap.toNat - fuel)) →
      lkEnvFindInsertSlot slots (cap - 1#64) idx cap ft fuel = some (dst, reusedTomb) →
      ∃ hdst : dst.toNat < slots.length,
        (slots[dst.toNat].state &&& 3#64) ≠ 1#64 ∧
        ∀ d, d < probeDist slots.length (h.toNat % slots.length) dst.toNat →
          ((slots[(h.toNat % slots.length + d) % slots.length]'(Nat.mod_lt _
            (by omega))).state &&& 3#64) ≠ 0#64 := by
    intro fuel
    induction fuel with
    | zero =>
      intro idx ft _ _ _ hprev hft hres
      unfold lkEnvFindInsertSlot at hres
      by_cases hlt : ft.toNat < cap.toNat
      · rw [ite_eq_left hlt] at hres
        injection hres with hp; injection hp with hd _; subst hd
        rcases hft with rfl | ⟨hftLt, hft2, hftPd⟩
        · exact absurd hlt (Nat.lt_irrefl _)
        · refine ⟨by omega, by rw [hft2]; decide, fun d hd => ?_⟩
          simp only [hlen] at hd ⊢; exact hprev d (by omega)
      · rw [ite_eq_right hlt] at hres; cases hres
    | succ f ih =>
      intro idx ft hilt hfle hidxEq hprev hft hres
      unfold lkEnvFindInsertSlot at hres
      rw [List.getElem?_eq_getElem (by omega)] at hres; dsimp only at hres
      have hpdHelper : probeDist cap.toNat (h.toNat % cap.toNat) idx.toNat =
          cap.toNat - (f + 1) := by
        rw [hidxEq]; unfold probeDist; rw [Nat.mod_eq_of_lt hstartLt]
        generalize h.toNat % cap.toNat = hm at hstartLt ⊢
        have hltS : cap.toNat - (f + 1) < cap.toNat := by omega
        by_cases hwrap : hm + (cap.toNat - (f + 1)) < cap.toNat
        · rw [Nat.mod_eq_of_lt hwrap,
            show hm + (cap.toNat - (f + 1)) + cap.toNat - hm =
              (cap.toNat - (f + 1)) + cap.toNat by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hltS]
        · have e1 : (hm + (cap.toNat - (f + 1))) % cap.toNat =
              hm + (cap.toNat - (f + 1)) - cap.toNat := by
            have := Nat.mod_eq_sub_mod (by omega : cap.toNat ≤ hm + (cap.toNat - (f + 1)))
            rw [this, Nat.mod_eq_of_lt (by omega)]
          rw [e1, show hm + (cap.toNat - (f + 1)) - cap.toNat + cap.toNat - hm =
              cap.toNat - (f + 1) by omega, Nat.mod_eq_of_lt hltS]
      by_cases hst0 : ((slots[idx.toNat]'(by omega)).state &&& 3#64) = 0#64
      · rw [ite_eq_left hst0] at hres
        by_cases hlt : ft.toNat < cap.toNat
        · rw [ite_eq_left hlt] at hres
          injection hres with hp; injection hp with hd _; subst hd
          rcases hft with rfl | ⟨hftLt, hft2, hftPd⟩
          · exact absurd hlt (Nat.lt_irrefl _)
          · refine ⟨by omega, by rw [hft2]; decide, fun d hd => ?_⟩
            simp only [hlen] at hd ⊢; exact hprev d (by omega)
        · rw [ite_eq_right hlt] at hres
          injection hres with hp; injection hp with hd _; subst hd
          refine ⟨by omega, by rw [hst0]; decide, fun d hd => ?_⟩
          simp only [hlen] at hd ⊢
          rw [hpdHelper] at hd; exact hprev d hd
      · rw [ite_eq_right hst0] at hres
        have hnxtEq := bv64_next_mod_eq hcap0 hpow hilt cap.isLt
        have hnxtLt : ((idx + 1#64) &&& (cap - 1#64)).toNat < cap.toNat :=
          bv64_and_mask_lt hcap0 hpow
        have hnxtIdx : ((idx + 1#64) &&& (cap - 1#64)).toNat =
            (h.toNat % cap.toNat + (cap.toNat - f)) % cap.toNat := by
          rw [hnxtEq, hidxEq, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
            show h.toNat % cap.toNat + (cap.toNat - (f + 1)) + 1 =
              h.toNat % cap.toNat + (cap.toNat - f) by omega]
        have hprev' : ∀ d, d < cap.toNat - f →
            ((slots[(h.toNat % cap.toNat + d) % cap.toNat]'(by
                rw [hlen]; exact Nat.mod_lt _ hcapPos)).state &&& 3#64) ≠ 0#64 := by
          intro d hd
          by_cases hd0 : d < cap.toNat - (f + 1)
          · exact hprev d hd0
          · have hdEq : d = cap.toNat - (f + 1) := by omega
            subst hdEq; simpa only [← hidxEq] using hst0
        let ftNext : BitVec 64 :=
          if ((slots[idx.toNat]'(by omega)).state &&& 3#64) = 2#64 ∧ ft = cap then idx else ft
        have hft' : ftNext = cap ∨
            (∃ hft0 : ftNext.toNat < cap.toNat,
              ((slots[ftNext.toNat]'(by omega)).state &&& 3#64) = 2#64 ∧
              probeDist cap.toNat (h.toNat % cap.toNat) ftNext.toNat < cap.toNat - f) := by
          by_cases ht2 : ((slots[idx.toNat]'(by omega)).state &&& 3#64) = 2#64 ∧ ft = cap
          · have hfn : ftNext = idx := ite_eq_left ht2
            right; refine ⟨hfn ▸ hilt, ?_, ?_⟩
            · simpa only [hfn] using ht2.1
            · rw [hfn, hpdHelper]; omega
          · have hfn : ftNext = ft := ite_eq_right ht2
            rcases hft with rfl | ⟨hftLt, hft2, hftPd⟩
            · exact Or.inl hfn
            · right; refine ⟨hfn ▸ hftLt, ?_, ?_⟩
              · simpa only [hfn] using hft2
              · rw [hfn]; omega
        exact ih ((idx + 1#64) &&& (cap - 1#64)) ftNext hnxtLt (by omega) hnxtIdx hprev' hft' hres
  have hstEq : (h &&& (cap - 1#64)).toNat = h.toNat % cap.toNat := bv64_and_mask_eq_mod hcap0 hpow
  obtain ⟨hdst, hdstNe, hchain⟩ := haux cap.toNat (h &&& (cap - 1#64)) cap
    (bv64_and_mask_lt hcap0 hpow) (Nat.le_refl _)
    (by rw [Nat.sub_self, Nat.add_zero, Nat.mod_mod, hstEq])
    (fun d hd => by omega) (Or.inl rfl) hfind
  dsimp only
  have h1u : ((⟨name, h, cinfo, 1#64⟩ : LkEnvSlot).state &&& 3#64) = 1#64 :=
    show (1#64 &&& 3#64) = 1#64 from by decide
  refine ⟨hdst, hdstNe, List.length_set,
    lkEnvCountUsed_set_nonused slots dst.toNat ⟨name, h, cinfo, 1#64⟩ hdst hdstNe h1u,
    lkEnvProbeWf_set_used hpwf hdst h1u hchain, ?_⟩
  intro ent
  constructor
  · rintro ⟨hmem, hentU⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hmem
    have hk' : k < slots.length := by simpa using hk
    by_cases hkd : dst.toNat = k
    · left; subst hkd; simp [List.getElem_set_self]
    · right; simp only [List.getElem_set_ne hkd] at hentU ⊢
      exact ⟨List.getElem_mem hk', hentU⟩
  · rintro (rfl | ⟨hmem, hentU⟩)
    · exact ⟨List.mem_iff_getElem.mpr ⟨dst.toNat, by simpa using hdst, by simp⟩, h1u⟩
    · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hmem
      have hkd : dst.toNat ≠ k := fun he => by subst he; exact hdstNe hentU
      exact ⟨List.mem_iff_getElem.mpr ⟨k, by simpa using hk, by simp [List.getElem_set_ne hkd]⟩,
        hentU⟩

/-- Setting the `LK_ENTRY_STD3_CLEAN` bit (bit 32) on any slot leaves `(state &&& 3#64)`
identical! -/
theorem cleanBit_and3_eq (st : BitVec 64) :
    ((st ||| 0x0000000100000000#64) &&& 3#64) = (st &&& 3#64) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
  have h1 : ∀ k : Fin 64, ((0x0000000100000000#64 : BitVec 64).getLsbD k.val &&
      (3#64 : BitVec 64).getLsbD k.val) = false := by decide
  have hk := h1 ⟨i, hi⟩
  cases h3 : (3#64 : BitVec 64).getLsbD i <;> simp_all

/-- Setting bit 32 on slot `j` preserves `LkEnvProbeWf` and `lkEnvCountUsed` identically. -/
theorem lkEnvSetEntryClean_preserves_slots_wf {slots : List LkEnvSlot} {j : Nat}
    (hj : j < slots.length) (hpwf : LkEnvProbeWf slots) :
    let s := slots[j]!
    let slots' := slots.set j { s with state := s.state ||| 0x0000000100000000#64 }
    slots'.length = slots.length ∧
    lkEnvCountUsed slots' = lkEnvCountUsed slots ∧
    LkEnvProbeWf slots' ∧
    (∀ i (hi : i < slots.length),
      (slots'[i]'(by simpa [slots'] using hi)).name = slots[i].name ∧
      (slots'[i]'(by simpa [slots'] using hi)).hash = slots[i].hash ∧
      (slots'[i]'(by simpa [slots'] using hi)).cinfo = slots[i].cinfo ∧
      ((slots'[i]'(by simpa [slots'] using hi)).state &&& 3#64) = (slots[i].state &&& 3#64)) := by
  have hsEq : slots[j]! = slots[j] := by
    simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  let s := slots[j]!
  let slots' := slots.set j { s with state := s.state ||| 0x0000000100000000#64 }
  have hElem : ∀ i (hi : i < slots.length),
      (slots'[i]'(by simpa [slots'] using hi)).name = slots[i].name ∧
      (slots'[i]'(by simpa [slots'] using hi)).hash = slots[i].hash ∧
      (slots'[i]'(by simpa [slots'] using hi)).cinfo = slots[i].cinfo ∧
      ((slots'[i]'(by simpa [slots'] using hi)).state &&& 3#64) = (slots[i].state &&& 3#64) := by
    intro i hi
    by_cases hji : j = i
    · subst hji; simp [slots', s, List.getElem_set_self, hsEq, cleanBit_and3_eq]
    · simp [slots', List.getElem_set_ne hji]
  refine ⟨List.length_set, ?_, ?_, hElem⟩
  · have hEqCnt : ∀ (xs ys : List LkEnvSlot) (hl : xs.length = ys.length),
        (∀ i (hi : i < xs.length),
          ((xs[i]'hi).state &&& 3#64) = ((ys[i]'(hl ▸ hi)).state &&& 3#64)) →
        lkEnvCountUsed xs = lkEnvCountUsed ys := by
      intro xs; induction xs with
      | nil => intro ys hl _; cases ys; rfl; simp at hl
      | cons a as ih =>
        intro ys hl hall; cases ys with
        | nil => simp at hl
        | cons b bs =>
          have h0 : (a.state &&& 3#64) = (b.state &&& 3#64) := hall 0 (Nat.zero_lt_succ _)
          have hr := ih bs (by simpa using hl) (fun i hi => hall (i + 1) (Nat.succ_lt_succ hi))
          simp only [lkEnvCountUsed, List.countP_cons, h0] at hr ⊢
          omega
    exact hEqCnt slots' slots List.length_set
      (fun i hi => (hElem i (by simpa [slots'] using hi)).2.2.2)
  · unfold LkEnvProbeWf; intro i hi hiu; dsimp only; intro d hd
    have hi' : i < slots.length := by simpa [slots'] using hi
    have he := hElem i hi'
    have hiu' : (slots[i].state &&& 3#64) = 1#64 := he.2.2.2.symm.trans hiu
    have hlen' : slots'.length = slots.length := List.length_set
    have hhash' : (slots'[i]'hi).hash = slots[i].hash := he.2.1
    have hpos : 0 < slots.length := Nat.lt_of_le_of_lt (Nat.zero_le i) hi'
    have hidxLt : (slots[i].hash.toNat % slots.length + d) % slots.length < slots.length :=
      Nat.mod_lt _ hpos
    change d < probeDist slots'.length ((slots'[i]'hi).hash.toNat % slots'.length) i at hd
    rw [hlen', hhash'] at hd
    change ((slots'[((slots'[i]'hi).hash.toNat % slots'.length + d) % slots'.length]'(by
      rw [hlen', hhash']; exact hidxLt)).state &&& 3#64) ≠ 0#64
    simp only [hlen', hhash']
    rw [(hElem _ hidxLt).2.2.2]
    exact hpwf i hi' hiu' d hd

/-- Well-formed linear-probing `LkEnv` spatial invariant extending `UnivHeapDen.lkEnvLiveMem`
with power-of-2 capacity, `LkEnvProbeWf`, exact `lkEnvCountUsed = len`, and optional `MultiHeap`
entry-array capacity/tail-slack accounting (required for `lk_env_rehash`). -/
@[expose] def lkEnvLiveMemWf (H : LkHeapMap) (envPtr : BitVec 64) (lkenv : LkEnv)
    (m : Mem 64) : Prop :=
  envPtr ≠ 0#64 ∧
  ∃ (entries cap len tomb ver upGen : BitVec 64) (qi tl : BitVec 32)
    (slots : List LkEnvSlot) (entAlloc : Nat),
    ((qi &&& 1#32) != 0#32) = lkenv.quotInit ∧ tl.toNat = lkenv.trustLevel ∧
    slots.length = cap.toNat ∧
    (cap = 0#64 → entries = 0#64 ∧ len = 0#64) ∧
    (cap ≠ 0#64 → entries ≠ 0#64 ∧ (cap &&& (cap - 1#64)) = 0#64 ∧ cap.toNat < 2 ^ 59 ∧
      cap.toNat * 32 ≤ entAlloc ∧ entAlloc ≤ 2 ^ 64) ∧
    lkEnvCountUsed slots = len.toNat ∧
    LkEnvProbeWf slots ∧
    (∀ ent ∈ slots, (ent.state &&& 3#64) = 1#64 →
      ∃ (nm : LkName) (ci : LkConstInfo),
        LiveNameIn H ent.name nm ∧ ent.hash = nm.hash ∧
        LiveCInfoIn H ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci) ∧
    (∀ nm ci, lkenv.find? nm = some ci →
      ∃ ent ∈ slots, (ent.state &&& 3#64) = 1#64 ∧
        LiveNameIn H ent.name nm ∧ ent.hash = nm.hash ∧ LiveCInfoIn H ent.cinfo ci) ∧
    (lkEnvFullMem envPtr entries cap len tomb qi tl ver 0#64 upGen ⋆
     (if cap = 0#64 then emp
      else lkEnvSlots entries slots ⋆
           region (entries + BitVec.ofNat 64 (cap.toNat * 32)) (entAlloc - cap.toNat * 32))) m

theorem lkEnvLiveMemWf_to_liveMem {H : LkHeapMap} {envPtr : BitVec 64} {lkenv : LkEnv}
    {m : Mem 64} (h : lkEnvLiveMemWf H envPtr lkenv m) :
    ∃ F, (lkEnvLiveMem H envPtr lkenv ⋆ F) m := by
  rcases h with ⟨h0, es, cap, len, tomb, ver, upGen, qi, tl, slots, entAlloc,
    hq, htl, hsl, hc0, hcne, _, _, hsnd, hcmp, hm⟩
  by_cases hcz : cap = 0#64
  · refine ⟨emp, ?_⟩; rw [sep_emp]
    refine ⟨h0, es, cap, len, tomb, ver, upGen, qi, tl, slots.map slotToEntry,
      hq, htl, by simp [hsl], fun hne => absurd hcz hne, ?_, ?_, ?_⟩
    · intro ent hmem hst
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hmem; exact hsnd s hs hst
    · intro nm ci hf
      obtain ⟨s, hs, hst, hnm, hh, hci⟩ := hcmp nm ci hf
      exact ⟨slotToEntry s, List.mem_map_of_mem hs, hst, hnm, hh, hci⟩
    · rw [ite_eq_left hcz] at hm ⊢; rw [sep_emp] at hm ⊢
      dsimp only [lkEnvFullMem] at hm; exact hm
  · refine ⟨region (es + BitVec.ofNat 64 (cap.toNat * 32)) (entAlloc - cap.toNat * 32), ?_⟩
    rw [ite_eq_right hcz] at hm
    have hsplit : ((lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
        lkEnvEntriesMem es (slots.map slotToEntry)) ⋆
        region (es + BitVec.ofNat 64 (cap.toNat * 32)) (entAlloc - cap.toNat * 32)) m := by
      rw [← lkEnvSlots_eq_lkEnvEntriesMem, sep_assoc]
      exact hm
    obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hsplit
    refine sep_iff.mpr ⟨m1, m2, hu, hd, ?_, h2⟩
    refine ⟨h0, es, cap, len, tomb, ver, upGen, qi, tl, slots.map slotToEntry,
      hq, htl, by simp [hsl], fun hne => (hcne hne).1, ?_, ?_, ?_⟩
    · intro ent hmem hst
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hmem; exact hsnd s hs hst
    · intro nm ci hf
      obtain ⟨s, hs, hst, hnm, hh, hci⟩ := hcmp nm ci hf
      exact ⟨slotToEntry s, List.mem_map_of_mem hs, hst, hnm, hh, hci⟩
    · rw [ite_eq_right hcz]; dsimp only [lkEnvFullMem] at h1; exact h1

theorem lkEnvLiveMemWf_mono_on {S : BitVec 64 → Prop} {H H' : LkHeapMap}
    (hm : LkHeapLeOn S H H') (hcl : HeapClosed H S)
    {envPtr : BitVec 64} {lkenv : LkEnv} {m : Mem 64}
    (hcovNm : ∀ p nm, LiveNameIn H p nm → lkenv.find? nm ≠ none → S p)
    (hcovCi : ∀ p ci, LiveCInfoIn H p ci → (∃ nm, lkenv.find? nm = some ci) → S p)
    (h : lkEnvLiveMemWf H envPtr lkenv m) : lkEnvLiveMemWf H' envPtr lkenv m := by
  rcases h with ⟨h0, es, cap, len, tomb, ver, upGen, qi, tl, slots, entAlloc,
    hq, htl, hsl, hc0, hcne, hcnt, hpwf, hsnd, hcmp, hmem⟩
  refine ⟨h0, es, cap, len, tomb, ver, upGen, qi, tl, slots, entAlloc,
    hq, htl, hsl, hc0, hcne, hcnt, hpwf, ?_, ?_, hmem⟩
  · intro ent hent hst
    obtain ⟨nm, ci, hnm, hh, hci, hcnm, hf⟩ := hsnd ent hent hst
    exact ⟨nm, ci,
      liveNameIn_mono_on hm hcl (hcovNm ent.name nm hnm (by simp [hf])) hnm, hh,
      liveCInfoIn_mono_on hm hcl (hcovCi ent.cinfo ci hci ⟨nm, hf⟩) hci, hcnm, hf⟩
  · intro nm ci hf
    obtain ⟨ent, hent, hst, hnm, hh, hci⟩ := hcmp nm ci hf
    exact ⟨ent, hent, hst,
      liveNameIn_mono_on hm hcl (hcovNm ent.name nm hnm (by simp [hf])) hnm, hh,
      liveCInfoIn_mono_on hm hcl (hcovCi ent.cinfo ci hci ⟨nm, hf⟩) hci⟩

theorem lkEnvLiveMemWf_mono {H H' : LkHeapMap} (hm : H ⊆_heap H')
    {envPtr : BitVec 64} {lkenv : LkEnv} {m : Mem 64}
    (h : lkEnvLiveMemWf H envPtr lkenv m) : lkEnvLiveMemWf H' envPtr lkenv m :=
  lkEnvLiveMemWf_mono_on hm (heapClosed_true H) (fun _ _ _ _ => trivial)
    (fun _ _ _ _ => trivial) h

end

/-! ## `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 entryToSlot
#assert_std3 slotToEntry
#assert_std3 slotToEntry_entryToSlot
#assert_std3 entryToSlot_slotToEntry
#assert_std3 lkEnvEntriesMem_eq_lkEnvSlots
#assert_std3 lkEnvSlots_eq_lkEnvEntriesMem
#assert_std3 probeDist
#assert_std3 LkEnvProbeWf
#assert_std3 lkEnvProbeWf_nil
#assert_std3 lkEnvProbeWf_replicate_empty
#assert_std3 lkEnvFindSlot_ne_none_of_probeWf
#assert_std3 lkEnvFindSlot_some_props
#assert_std3 lkEnvRehashInsertOne_props
#assert_std3 lkEnvRehashFold_props
#assert_std3 lkEnvRehashFold_unused_name_zero
#assert_std3 lkEnvFindInsertSlot_set_props
#assert_std3 cleanBit_and3_eq
#assert_std3 lkEnvSetEntryClean_preserves_slots_wf
#assert_std3 lkEnvLiveMemWf
#assert_std3 lkEnvLiveMemWf_to_liveMem
#assert_std3 lkEnvLiveMemWf_mono_on
#assert_std3 lkEnvLiveMemWf_mono

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpTable
