/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Arm64.IselPairLemmas
public import LeanQbe.T.Arm64.Isel
public import LeanQbe.T.Arm64.Frame

/-!
# Paired Target Lifting & `lowerFn_pair_correct` (`IselPairLemmas2`)

Assembles `pairMach : Machine`, proves bidirectional execution bisimulation against
`armMach` (`eventually_pair_of_arm`, `arm_of_eventually_pair`), lifts `armGpr` / `armFrame`
specifications to `pairTarget : Target`, and proves `lowerFn_pair_correct` /
`compileFn_pair_correct`.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.Arm64

open Std
open LeanQbe.T

/-! ## 1. `pairMach` and Execution Bisimulation -/

/-- Helper for `pairChunkAt?` scanning `pairChunks hp.origCode` with current index `idx`. -/
def pairChunkAtAux (hp : PairHost) (a : Int64) (idx : Nat) : List PairChunk → Option Nat
  | [] => none
  | .single _ :: rest => pairChunkAtAux hp a (idx + 1) rest
  | .paired _ _ _ _ :: rest =>
    if @Host.addrOf hp.base (hp.k0 + idx) == a then some idx
    else pairChunkAtAux hp a (idx + 1) rest

/-- Lookup whether base address `a` starts a `.paired` chunk in `pairChunks hp.origCode`. -/
def pairChunkAt? (hp : PairHost) (a : Int64) : Option Nat :=
  pairChunkAtAux hp a 0 (pairChunks hp.origCode)

/-- Small-step relation of `pairMach`. -/
def pairStep (hp : PairHost) (st : PairState) (post : PairState → Prop) : Prop :=
  letI := hp.base
  match st.pc with
  | .mid cIdx =>
    match (pairChunks hp.origCode)[cIdx]? with
    | some (.paired _ d2 _ _) =>
      (d2.interp st.data
        ⟨Host.addrOf (hp.k0 + cIdx), Host.addrOf (hp.k0 + cIdx + 1)⟩
        (fun s' => .done ⟨s', Host.addrOf (hp.k0 + cIdx + 1)⟩)
        (fun a' s' => .done ⟨s', a'⟩)).All
          (fun ms => post ⟨ms.data, .real ms.pc⟩)
    | _ => False
  | .real a =>
    match pairChunkAt? hp a with
    | none =>
      armMach.step hp.base ⟨st.data, a⟩ (fun ms => post ⟨ms.data, .real ms.pc⟩)
    | some cIdx =>
      match (pairChunks hp.origCode)[cIdx]? with
      | some (.paired d1 _ _ _) =>
        (d1.interp st.data
          ⟨a, Host.addrOf (hp.k0 + cIdx + 1)⟩
          (fun s' => .done ⟨s', Host.addrOf (hp.k0 + cIdx + 1)⟩)
          (fun a' s' => .done ⟨s', a'⟩)).All
            (fun ms => post ⟨ms.data, .mid cIdx⟩)
      | _ => False

/-- Paired-execution machine matching `armMach`'s data/register/memory/condition signatures. -/
@[reducible] def pairMach : Machine Reg Empty ArmCond Directive where
  MData := MachineData
  Addr := PairAddr
  State := PairState
  Host := PairHost
  getGpr := armMach.getGpr
  getVec := armMach.getVec
  evalCond := armMach.evalCond
  mem := armMach.mem
  mkState s a := ⟨s, a⟩
  pc st := st.pc
  data st := st.data
  pc_mk _ _ := rfl
  data_mk _ _ := rfl
  mk_eta _ := rfl
  prog := origProg
  addrOf := pairAddrOf
  labelAddr hp l := .real (armMach.labelAddr hp.base l)
  addrBits
    | .real a => a.toBitVec
    | .mid _ => 0#64
  ofBits bv := .real (Int64.ofBitVec bv)
  addrValid
    | .real _ => True
    | .mid _ => False
  addrBits_ofBits bv := Int64.toBitVec_ofBitVec bv
  ofBits_addrBits := fun {a} h => by
    cases a with
    | real a' => exact congrArg PairAddr.real (Int64.ofBitVec_toBitVec a')
    | mid _ => exact False.elim h
  addrValid_ofBits _ := trivial
  addrValid_labelAddr _ _ := trivial
  step := pairStep

/-- Lift a base-machine postcondition to `pairMach` (requiring termination at a `.real` address). -/
def PairPost (P : MachineState → Prop) : PairState → Prop
  | ⟨d, .real a⟩ => P ⟨d, a⟩
  | ⟨_, .mid _⟩ => False

private def SimInv (hp : PairHost) (P : MachineState → Prop) : PairState → Prop
  | ⟨d, .real a⟩ => Eventually (armMach.step hp.base) P ⟨d, a⟩
  | ⟨d, .mid cIdx⟩ =>
    letI := hp.base
    match (pairChunks hp.origCode)[cIdx]? with
    | some (.paired _ d2 _ _) =>
      (d2.interp d
        ⟨Host.addrOf (hp.k0 + cIdx), Host.addrOf (hp.k0 + cIdx + 1)⟩
        (fun s' => .done ⟨s', Host.addrOf (hp.k0 + cIdx + 1)⟩)
        (fun a' s' => .done ⟨s', a'⟩)).All
          (fun ms => Eventually (armMach.step hp.base) P ms)
    | _ => False

private theorem pairChunkAtAux_some (hp : PairHost) (a : Int64) (idx : Nat)
    (cs : List PairChunk) {cIdx : Nat}
    (h : pairChunkAtAux hp a idx cs = some cIdx) :
    idx ≤ cIdx ∧
      (∃ d1 d2 dp hpair, cs[cIdx - idx]? = some (.paired d1 d2 dp hpair)) ∧
      @Host.addrOf hp.base (hp.k0 + cIdx) = a := by
  induction cs generalizing idx with
  | nil => simp [pairChunkAtAux] at h
  | cons ch rest ih =>
    cases ch with
    | single _ =>
      obtain ⟨hle, hch, ha⟩ := ih (idx + 1) h
      refine ⟨by omega, ?_, ha⟩
      simpa [show cIdx - idx = (cIdx - (idx + 1)) + 1 from by omega] using hch
    | paired d1 d2 dp hpair =>
      dsimp only [pairChunkAtAux] at h
      split at h
      · rename_i heq
        cases h
        exact ⟨Nat.le_refl _, ⟨d1, d2, dp, hpair, by simp⟩, by simpa using heq⟩
      · obtain ⟨hle, hch, ha⟩ := ih (idx + 1) h
        refine ⟨by omega, ?_, ha⟩
        simpa [show cIdx - idx = (cIdx - (idx + 1)) + 1 from by omega] using hch

theorem pairChunkAt?_some (hp : PairHost) {a : Int64} {cIdx : Nat}
    (h : pairChunkAt? hp a = some cIdx) :
    (∃ d1 d2 dp hpair, (pairChunks hp.origCode)[cIdx]? = some (.paired d1 d2 dp hpair)) ∧
      @Host.addrOf hp.base (hp.k0 + cIdx) = a := by
  obtain ⟨_, hch, ha⟩ := pairChunkAtAux_some hp a 0 (pairChunks hp.origCode) h
  exact ⟨by simpa using hch, ha⟩

theorem pairChunks_paired_prog (hp : PairHost) {cIdx : Nat} {ch : PairChunk}
    (hc : (pairChunks hp.origCode)[cIdx]? = some ch) :
    hp.base.prog[hp.k0 + cIdx]? = some ch.paired1 := by
  have hlt : cIdx < (pairChunks hp.origCode).length := (List.getElem?_eq_some_iff.mp hc).1
  have hltp : cIdx < (pairDirs hp.origCode).length := by rw [← pairChunks_paired]; simp [hlt]
  have hin := List.isInfixAt_iff_getElem?.mp hp.hInfix cIdx hltp
  have heq : (pairDirs hp.origCode)[cIdx]? = some ch.paired1 := by
    rw [← pairChunks_paired, List.getElem?_map, hc]; rfl
  rw [List.getElem?_eq_getElem hltp, Option.some.injEq] at heq
  rw [hin, heq]

private theorem pairChunkAtAux_none_of_instr (hp : PairHost) {j : Nat} {ins : Instr}
    (hj : hp.base.prog[j]? = some (.instr ins))
    (idx : Nat) (cs : List PairChunk)
    (hdrop : (pairChunks hp.origCode).drop idx = cs)
    (hne : ∀ {cIdx d1 d2 dp hpair}, idx ≤ cIdx →
      (pairChunks hp.origCode)[cIdx]? = some (.paired d1 d2 dp hpair) → j ≠ hp.k0 + cIdx) :
    pairChunkAtAux hp (@Host.addrOf hp.base j) idx cs = none := by
  induction cs generalizing idx with
  | nil => rfl
  | cons ch rest ih =>
    have hget : (pairChunks hp.origCode)[idx]? = some ch := by
      have := congrArg (·[0]?) hdrop
      simpa using this
    have hrest : (pairChunks hp.origCode).drop (idx + 1) = rest := by
      rw [← List.drop_drop, hdrop]; rfl
    cases ch with
    | single _ =>
      exact ih (idx + 1) hrest fun _ hch => hne (by omega) hch
    | paired d1 d2 dp hpair =>
      dsimp only [pairChunkAtAux]
      have hneAddr : @Host.addrOf hp.base (hp.k0 + idx) ≠ @Host.addrOf hp.base j := by
        intro heq
        have hpidx := pairChunks_paired_prog hp hget
        obtain ⟨_, _, ip, rfl⟩ := pairStep_isInstr hpair
        have hinj := host_addrOf_instr_inj hp.base hpidx hj heq
        exact hne (Nat.le_refl _) hget hinj.symm
      rw [ite_eq_right_iff.mpr fun h => absurd (beq_iff_eq.mp h) hneAddr]
      exact ih (idx + 1) hrest fun _ hch => hne (by omega) hch

theorem pairChunkAt?_none_of_instr (hp : PairHost) {j : Nat} {ins : Instr}
    (hj : hp.base.prog[j]? = some (.instr ins))
    (hne : ∀ {cIdx d1 d2 dp hpair},
      (pairChunks hp.origCode)[cIdx]? = some (.paired d1 d2 dp hpair) → j ≠ hp.k0 + cIdx) :
    pairChunkAt? hp (@Host.addrOf hp.base j) = none :=
  pairChunkAtAux_none_of_instr hp hj 0 (pairChunks hp.origCode) rfl fun _ hch => hne hch

theorem pairChunkAt?_paired (hp : PairHost) {cIdx : Nat} {d1 d2 dp : Directive}
    {hpair : pairStep? d1 d2 = some dp}
    (hc : (pairChunks hp.origCode)[cIdx]? = some (.paired d1 d2 dp hpair)) :
    pairChunkAt? hp (@Host.addrOf hp.base (hp.k0 + cIdx)) = some cIdx := by
  have hp_at := pairChunks_paired_prog hp hc
  obtain ⟨_, _, ip, rfl⟩ := pairStep_isInstr hpair
  have hscan : ∀ (idx : Nat) (cs : List PairChunk),
      (pairChunks hp.origCode).drop idx = cs → idx ≤ cIdx →
      pairChunkAtAux hp (@Host.addrOf hp.base (hp.k0 + cIdx)) idx cs = some cIdx := by
    intro idx cs hdrop hle
    induction cs generalizing idx with
    | nil =>
      have := congrArg List.length hdrop
      have hlt := (List.getElem?_eq_some_iff.mp hc).1
      simp at this; omega
    | cons ch rest ih =>
      have hget : (pairChunks hp.origCode)[idx]? = some ch := by
        have := congrArg (·[0]?) hdrop
        simpa using this
      have hrest : (pairChunks hp.origCode).drop (idx + 1) = rest := by
        rw [← List.drop_drop, hdrop]; rfl
      cases ch with
      | single _ =>
        have hne : idx ≠ cIdx := fun e => by subst e; rw [hget] at hc; cases hc
        exact ih (idx + 1) hrest (by omega)
      | paired d1' d2' dp' hpair' =>
        dsimp only [pairChunkAtAux]
        by_cases he : idx = cIdx
        · subst he
          simp
        · have hpidx := pairChunks_paired_prog hp hget
          obtain ⟨_, _, ip', rfl⟩ := pairStep_isInstr hpair'
          have hneAddr :
              @Host.addrOf hp.base (hp.k0 + idx) ≠ @Host.addrOf hp.base (hp.k0 + cIdx) := by
            intro heq
            have hinj := host_addrOf_instr_inj hp.base hpidx hp_at heq
            exact he (by omega)
          rw [ite_eq_right_iff.mpr fun h => absurd (beq_iff_eq.mp h) hneAddr]
          exact ih (idx + 1) hrest (by omega)
  exact hscan 0 (pairChunks hp.origCode) rfl (Nat.zero_le _)

theorem effects_all_mono {eff : Effects} {P Q : MachineState → Prop}
    (h : eff.All P) (hm : ∀ st, P st → Q st) : eff.All Q := by
  induction eff with
  | done a => exact hm a h
  | unimplemented _ => exact h
  | unaligned_sp _ => exact h
  | nonmem_load _ _ _ _ => exact h
  | nonmem_store _ _ _ _ => exact h
  | undefined _ ih => exact fun v => ih v (h v)
  | require_read_access _ _ _ ih => exact ih () h
  | require_write_access _ _ _ ih => exact ih () h
  | require_exec_access _ _ ih => exact ih () h

theorem step1_mono [Layout] {e : Executable} {st : MachineState} {P Q : MachineState → Prop}
    (h : step1 e st P) (hm : ∀ st', P st' → Q st') : step1 e st Q :=
  effects_all_mono h hm

theorem pairStep_mono {hp : PairHost} {st : PairState} {P Q : PairState → Prop}
    (h : pairStep hp st P) (hm : ∀ st', P st' → Q st') : pairStep hp st Q := by
  letI := hp.base
  rcases st with ⟨d, pc⟩
  dsimp only [pairStep] at h ⊢
  cases pc with
  | mid cIdx =>
    cases hch : (pairChunks hp.origCode)[cIdx]? with
    | none => simp [hch] at h
    | some ch =>
      cases ch with
      | single _ => simp [hch] at h
      | paired _ _ _ _ =>
        simp only [hch] at h ⊢
        exact effects_all_mono h fun ms hms => hm _ hms
  | real a =>
    cases hca : pairChunkAt? hp a with
    | none =>
      simp only [hca] at h ⊢
      exact step1_mono h fun ms hms => hm _ hms
    | some cIdx =>
      simp only [hca] at h ⊢
      cases hch : (pairChunks hp.origCode)[cIdx]? with
      | none => simp [hch] at h
      | some ch =>
        cases ch with
        | single _ => simp [hch] at h
        | paired _ _ _ _ =>
          simp only [hch] at h ⊢
          exact effects_all_mono h fun ms hms => hm _ hms

theorem eventually_pair_of_arm (hp : PairHost) {P : MachineState → Prop} {st : MachineState}
    (h : Eventually (armMach.step hp.base) P st) :
    Eventually (pairMach.step hp) (PairPost P) ⟨st.data, .real st.pc⟩ := by
  letI := hp.base
  induction h with
  | done st' hp' => exact Eventually.done _ hp'
  | step st' _ hs _ ih =>
    rcases st' with ⟨d', a'⟩
    cases hca : pairChunkAt? hp a' with
    | none =>
      refine step_cps (pairMach.step hp) (PairPost P) ⟨d', .real a'⟩ ?_
      dsimp only [pairMach, pairStep]
      rw [hca]
      exact step1_mono hs fun ms hms => ih ms hms
    | some cIdx =>
      obtain ⟨⟨d1, d2, dp, hpair, hc⟩, ha⟩ := pairChunkAt?_some hp hca
      have hpur := pairStep_isPureDir hpair
      have hp_at := pairChunks_paired_prog hp hc
      obtain ⟨_, _, ip, rfl⟩ := pairStep_isInstr hpair
      have hpos : 0 < Host.layout.size (.instr ip) (hp.k0 + cIdx) := Host.layout.instrSize_pos _
      have hs' := hs
      change step1 Host.exe ⟨d', a'⟩ _ at hs'
      rw [← ha, Host.step1_iff_interp hp_at hpos] at hs'
      have hs_pair :
          (d1.interp d' ⟨Host.addrOf (hp.k0 + cIdx), Host.addrOf (hp.k0 + cIdx + 1)⟩
            (fun s₁ => d2.interp s₁ ⟨Host.addrOf (hp.k0 + cIdx), Host.addrOf (hp.k0 + cIdx + 1)⟩
              (fun s' => .done ⟨s', Host.addrOf (hp.k0 + cIdx + 1)⟩)
              (fun a' s' => .done ⟨s', a'⟩))
            (fun a' s' => .done ⟨s', a'⟩)).All
              (fun ms => Eventually (pairMach.step hp) (PairPost P) ⟨ms.data, .real ms.pc⟩) := by
        refine (pairStep_effects_iff hpair
          ⟨Host.addrOf (hp.k0 + cIdx), Host.addrOf (hp.k0 + cIdx + 1)⟩
          ⟨Host.addrOf (hp.k0 + cIdx), Host.addrOf (hp.k0 + cIdx + 1)⟩
          ⟨Host.addrOf (hp.k0 + cIdx), Host.addrOf (hp.k0 + cIdx + 1)⟩
          d' (fun s' => .done ⟨s', Host.addrOf (hp.k0 + cIdx + 1)⟩)
          (fun a' s' => .done ⟨s', a'⟩)
          (fun a' s' => .done ⟨s', a'⟩)
          (fun a' s' => .done ⟨s', a'⟩)
          (fun ms => Eventually (pairMach.step hp) (PairPost P) ⟨ms.data, .real ms.pc⟩)).mpr ?_
        exact effects_all_mono hs' fun ms hms => ih ms hms
      have hcomp :
          (d1.interp d' ⟨a', Host.addrOf (hp.k0 + cIdx + 1)⟩
            (fun s₁ => .done ⟨s₁, Host.addrOf (hp.k0 + cIdx + 1)⟩)
            (fun a' s' => .done ⟨s', a'⟩)).All
              (fun ms =>
                (d2.interp ms.data ⟨Host.addrOf (hp.k0 + cIdx), Host.addrOf (hp.k0 + cIdx + 1)⟩
                  (fun s' => .done ⟨s', Host.addrOf (hp.k0 + cIdx + 1)⟩)
                  (fun a' s' => .done ⟨s', a'⟩)).All
                    (fun ms' =>
                      Eventually (pairMach.step hp) (PairPost P) ⟨ms'.data, .real ms'.pc⟩)) := by
        refine (isPureDir_all_iff hpur.1 d'
          ⟨Host.addrOf (hp.k0 + cIdx), Host.addrOf (hp.k0 + cIdx + 1)⟩
          ⟨a', Host.addrOf (hp.k0 + cIdx + 1)⟩
          _ _ _ _ _ _ fun s₁ => ?_).mp hs_pair
        rfl
      refine step_cps (pairMach.step hp) (PairPost P) ⟨d', .real a'⟩ ?_
      dsimp only [pairMach, pairStep]
      rw [hca]; dsimp only; rw [hc]
      exact effects_all_mono hcomp fun ms hms =>
        step_cps (pairMach.step hp) (PairPost P) ⟨ms.data, .mid cIdx⟩
          (by dsimp only [pairMach, pairStep]; rw [hc]; exact hms)

private theorem arm_of_eventually_pair_aux (hp : PairHost) {P : MachineState → Prop}
    {st : PairState} (h : Eventually (pairMach.step hp) (PairPost P) st) : SimInv hp P st := by
  letI := hp.base
  induction h with
  | done st' hq =>
    rcases st' with ⟨d, pc⟩
    cases pc with
    | real a => exact Eventually.done (⟨d, a⟩ : MachineState) hq
    | mid cIdx => exact False.elim hq
  | step st' _ hs _ ih =>
    rcases st' with ⟨d, pc⟩
    cases pc with
    | mid cIdx =>
      dsimp only [pairMach, pairStep] at hs
      dsimp only [SimInv]
      cases hch : (pairChunks hp.origCode)[cIdx]? with
      | none => simp [hch] at hs
      | some ch =>
        cases ch with
        | single _ => simp [hch] at hs
        | paired _ _ _ _ =>
          simp only [hch] at hs ⊢
          exact effects_all_mono hs fun ms hms => ih ⟨ms.data, .real ms.pc⟩ hms
    | real a =>
      dsimp only [SimInv]
      cases hca : pairChunkAt? hp a with
      | none =>
        dsimp only [pairMach, pairStep] at hs
        rw [hca] at hs
        dsimp only at hs
        refine step_cps (armMach.step hp.base) P ⟨d, a⟩ ?_
        exact step1_mono hs fun ms hms => ih ⟨ms.data, .real ms.pc⟩ hms
      | some cIdx =>
        obtain ⟨⟨d1, d2, dp, hpair, hc⟩, ha⟩ := pairChunkAt?_some hp hca
        have hpur := pairStep_isPureDir hpair
        have hp_at := pairChunks_paired_prog hp hc
        obtain ⟨_, _, ip, rfl⟩ := pairStep_isInstr hpair
        have hpos : 0 < Host.layout.size (.instr ip) (hp.k0 + cIdx) := Host.layout.instrSize_pos _
        dsimp only [pairMach, pairStep] at hs
        rw [hca] at hs
        dsimp only at hs
        rw [hc] at hs
        have hcomp :
            (d1.interp d ⟨a, Host.addrOf (hp.k0 + cIdx + 1)⟩
              (fun s₁ => .done ⟨s₁, Host.addrOf (hp.k0 + cIdx + 1)⟩)
              (fun a' s' => .done ⟨s', a'⟩)).All
                (fun ms =>
                  (d2.interp ms.data ⟨Host.addrOf (hp.k0 + cIdx), Host.addrOf (hp.k0 + cIdx + 1)⟩
                    (fun s' => .done ⟨s', Host.addrOf (hp.k0 + cIdx + 1)⟩)
                    (fun a' s' => .done ⟨s', a'⟩)).All
                      (fun ms' => Eventually (armMach.step hp.base) P ms')) := by
          refine effects_all_mono hs fun ms hms => ?_
          have hmid := ih ⟨ms.data, .mid cIdx⟩ hms
          dsimp only [SimInv] at hmid
          rw [hc] at hmid
          exact hmid
        have hjoined :
            (d1.interp d ⟨Host.addrOf (hp.k0 + cIdx), Host.addrOf (hp.k0 + cIdx + 1)⟩
              (fun s₁ => d2.interp s₁ ⟨Host.addrOf (hp.k0 + cIdx), Host.addrOf (hp.k0 + cIdx + 1)⟩
                (fun s' => .done ⟨s', Host.addrOf (hp.k0 + cIdx + 1)⟩)
                (fun a' s' => .done ⟨s', a'⟩))
              (fun a' s' => .done ⟨s', a'⟩)).All
                (fun ms => Eventually (armMach.step hp.base) P ms) := by
          refine (isPureDir_all_iff hpur.1 d
            ⟨a, Host.addrOf (hp.k0 + cIdx + 1)⟩
            ⟨Host.addrOf (hp.k0 + cIdx), Host.addrOf (hp.k0 + cIdx + 1)⟩
            _ _ _ _ _ _ fun s₁ => ?_).mp hcomp
          rfl
        have hdp := (pairStep_effects_iff hpair
          ⟨Host.addrOf (hp.k0 + cIdx), Host.addrOf (hp.k0 + cIdx + 1)⟩
          ⟨Host.addrOf (hp.k0 + cIdx), Host.addrOf (hp.k0 + cIdx + 1)⟩
          ⟨Host.addrOf (hp.k0 + cIdx), Host.addrOf (hp.k0 + cIdx + 1)⟩
          d (fun s' => .done ⟨s', Host.addrOf (hp.k0 + cIdx + 1)⟩)
          (fun a' s' => .done ⟨s', a'⟩)
          (fun a' s' => .done ⟨s', a'⟩)
          (fun a' s' => .done ⟨s', a'⟩)
          (fun ms => Eventually (armMach.step hp.base) P ms)).mp hjoined
        refine step_cps (armMach.step hp.base) P ⟨d, a⟩ ?_
        rw [← ha]
        exact (Host.step1_iff_interp hp_at hpos).mpr hdp

theorem arm_of_eventually_pair (hp : PairHost) {P : MachineState → Prop}
    {s : MachineData} {a : Int64} (h : Eventually (pairMach.step hp) (PairPost P) ⟨s, .real a⟩) :
    Eventually (armMach.step hp.base) P ⟨s, a⟩ :=
  arm_of_eventually_pair_aux hp h

/-! ## 2. Positional Correspondence, Straight-Line `FallsTo` Lifting, and Jump/Label Lifting -/

def baseIdxOf (hp : PairHost) (i : Nat) : Nat :=
  if i < hp.k0 then i
  else match mapChunksPos (pairChunks hp.origCode) 0 (i - hp.k0) with
    | .inl cIdx => hp.k0 + cIdx
    | .inr cIdx => hp.k0 + cIdx

private theorem origProg_single_step {hp : PairHost} {idx : Nat} {d : Directive}
    (hget : (origProg hp)[idx]? = some d) (hnp : pairCand? d = none) :
    hp.base.prog[baseIdxOf hp idx]? = some d ∧
      baseIdxOf hp (idx + 1) = baseIdxOf hp idx + 1 ∧
      pairAddrOf hp idx = .real (@Host.addrOf hp.base (baseIdxOf hp idx)) ∧
      pairAddrOf hp (idx + 1) = .real (@Host.addrOf hp.base (baseIdxOf hp (idx + 1))) := by
  have hle : hp.k0 + (pairDirs hp.origCode).length ≤ hp.base.prog.length := hp.hk0
  have hlen_p : (pairChunks hp.origCode).length = (pairDirs hp.origCode).length := by
    rw [← pairChunks_paired, List.length_map]
  have hlen_o : ((pairChunks hp.origCode).flatMap PairChunk.orig).length = hp.origCode.length :=
    congrArg List.length (pairChunks_orig hp.origCode)
  by_cases hlt0 : idx < hp.k0
  · have hprog : hp.base.prog[idx]? = some d := by
      have ht : (hp.base.prog.take hp.k0).length = hp.k0 := List.length_take_of_le (by omega)
      have hsub : (origProg hp)[idx]? = (hp.base.prog.take hp.k0)[idx]? := by
        rw [origProg, List.append_assoc, List.getElem?_append_left (by rw [ht]; exact hlt0)]
      rw [hget] at hsub
      simpa [List.getElem?_take_of_lt hlt0] using hsub.symm
    have h0 : mapChunksPos (pairChunks hp.origCode) 0 0 = .inl 0 := by
      cases hcs : pairChunks hp.origCode with | nil => rfl | cons ch _ => cases ch <;> rfl
    by_cases hlt1 : idx + 1 < hp.k0
    · simp [baseIdxOf, pairAddrOf, hlt0, hlt1, hprog]
    · have heq : idx + 1 = hp.k0 := by omega
      simp [baseIdxOf, pairAddrOf, hlt0, heq, h0, hprog]
  · have hge0 : hp.k0 ≤ idx := Nat.le_of_not_lt hlt0
    let off := idx - hp.k0
    have hoff_eq : idx - hp.k0 = off := rfl
    by_cases hoff : off < hp.origCode.length
    · have hget_o : ((pairChunks hp.origCode).flatMap PairChunk.orig)[off]? = some d := by
        rw [pairChunks_orig]
        have := List.isInfixAt_iff_getElem?.mp (origCode_infix_origProg hp) off hoff
        rw [show hp.k0 + off = idx from by omega, hget] at this
        simpa [List.getElem?_eq_getElem hoff] using this.symm
      cases hm : mapChunksPos (pairChunks hp.origCode) 0 off with
      | inr cIdx =>
        obtain ⟨_, _, d1, d2, dp, hpair, _, hflat, _, _⟩ := mapChunksPos_inr_spec _ off cIdx hm
        rw [hget_o, Option.some.injEq] at hflat
        subst hflat
        dsimp only [pairStep?] at hpair
        cases hc2 : pairCand? d <;> simp [hc2] at hpair
        simp [hnp] at hc2
      | inl cIdx =>
        obtain ⟨hclt, hspec⟩ := mapChunksPos_inl_spec _ off cIdx (by omega) hm
        cases hch : (pairChunks hp.origCode)[cIdx]? with
        | none => simp [hch] at hspec
        | some ch =>
          cases ch with
          | paired d1 d2 dp hpair =>
            simp only [hch] at hspec
            rw [hget_o, Option.some.injEq] at hspec
            rcases hspec with ⟨hd1, _⟩
            subst hd1
            dsimp only [pairStep?] at hpair
            cases hc1 : pairCand? d <;> simp [hc1] at hpair
            simp [hnp] at hc1
          | single d' =>
            simp only [hch] at hspec
            rcases hspec with ⟨hflat, _, hnext⟩
            rw [hget_o, Option.some.injEq] at hflat
            subst hflat
            have hprog : hp.base.prog[hp.k0 + cIdx]? = some d := by
              simpa [PairChunk.paired1] using pairChunks_paired_prog hp hch
            have hlt1 : ¬(idx + 1 < hp.k0) := by omega
            have hsub1 : idx + 1 - hp.k0 = off + 1 := by omega
            simp [baseIdxOf, pairAddrOf, hlt0, hlt1, hoff_eq, hm, hsub1, hnext, hprog,
              Nat.add_assoc]
    · have hge_o : hp.origCode.length ≤ off := Nat.le_of_not_lt hoff
      let m := off - hp.origCode.length
      have hidx_eq : idx = hp.k0 + hp.origCode.length + m := by omega
      have hprog : hp.base.prog[hp.k0 + (pairDirs hp.origCode).length + m]? = some d := by
        have hlen_t : ((hp.base.prog.take hp.k0) ++ hp.origCode).length =
            hp.k0 + hp.origCode.length := by
          rw [List.length_append, List.length_take_of_le (by omega)]
        have hsub : (origProg hp)[idx]? =
            (hp.base.prog.drop (hp.k0 + (pairDirs hp.origCode).length))[m]? := by
          rw [origProg, List.getElem?_append_right (by rw [hlen_t]; omega), hlen_t, hidx_eq]
          simp [Nat.add_sub_cancel_left]
        rw [hget, List.getElem?_drop] at hsub
        exact hsub.symm
      have hm0 : mapChunksPos (pairChunks hp.origCode) 0 off =
          .inl ((pairChunks hp.origCode).length + m) := by
        rw [show off = ((pairChunks hp.origCode).flatMap PairChunk.orig).length + m from by omega]
        exact mapChunksPos_past _ m
      have hm1 : mapChunksPos (pairChunks hp.origCode) 0 (idx + 1 - hp.k0) =
          .inl ((pairChunks hp.origCode).length + (m + 1)) := by
        rw [show idx + 1 - hp.k0 =
            ((pairChunks hp.origCode).flatMap PairChunk.orig).length + (m + 1)
          from by omega]
        exact mapChunksPos_past _ (m + 1)
      have hlt1 : ¬(idx + 1 < hp.k0) := by omega
      have hb0 : baseIdxOf hp idx = hp.k0 + (pairDirs hp.origCode).length + m := by
        dsimp only [baseIdxOf]
        simp only [hlt0, ↓reduceIte, hoff_eq, hm0, hlen_p, Nat.add_assoc]
      have hb1 : baseIdxOf hp (idx + 1) = hp.k0 + (pairDirs hp.origCode).length + (m + 1) := by
        dsimp only [baseIdxOf]
        simp only [hlt1, ↓reduceIte, hm1, hlen_p, Nat.add_assoc]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rwa [hb0]
      · rw [hb0, hb1]; omega
      · simp only [pairAddrOf, hlt0, ↓reduceIte, hoff_eq, hm0, hlen_p, Nat.add_assoc, hb0]
      · simp only [pairAddrOf, hlt1, ↓reduceIte, hm1, hlen_p, Nat.add_assoc, hb1]

private theorem origProg_pure_step {hp : PairHost} {idx : Nat} {d : Directive}
    (hget : (origProg hp)[idx]? = some d) (hpure : isPureDir d = true)
    (L : Labels) (a0 a1 : Int64) (sd : MachineData) (post : PairState → Prop)
    (hrun : (letI := L; d.interp sd ⟨a0, a1⟩
      (fun s' => .done ⟨s', a1⟩) (fun a' s' => .done ⟨s', a'⟩)).All
        (fun ms => post ⟨ms.data, pairAddrOf hp (idx + 1)⟩)) :
    pairMach.step hp ⟨sd, pairAddrOf hp idx⟩ post := by
  cases hd : d with
  | label _ | byteArray _ | word _ _ => simp [hd, isPureDir] at hpure
  | instr ins =>
    rw [hd] at hget hrun
    have hle : hp.k0 + (pairDirs hp.origCode).length ≤ hp.base.prog.length := hp.hk0
    have hlen_p : (pairChunks hp.origCode).length = (pairDirs hp.origCode).length := by
      rw [← pairChunks_paired, List.length_map]
    have hlen_o : ((pairChunks hp.origCode).flatMap PairChunk.orig).length = hp.origCode.length :=
      congrArg List.length (pairChunks_orig hp.origCode)
    letI := hp.base
    by_cases hlt0 : idx < hp.k0
    · have hprog : hp.base.prog[idx]? = some (.instr ins) := by
        have ht : (hp.base.prog.take hp.k0).length = hp.k0 := List.length_take_of_le (by omega)
        have hsub : (origProg hp)[idx]? = (hp.base.prog.take hp.k0)[idx]? := by
          rw [origProg, List.append_assoc, List.getElem?_append_left (by rw [ht]; exact hlt0)]
        rw [hget] at hsub
        simpa [List.getElem?_take_of_lt hlt0] using hsub.symm
      have hnone := pairChunkAt?_none_of_instr hp hprog fun _ => by omega
      have ha1 : pairAddrOf hp (idx + 1) = .real (Host.addrOf (idx + 1)) := by
        by_cases hlt1 : idx + 1 < hp.k0
        · simp [pairAddrOf, hlt1]
        · have heq : idx + 1 = hp.k0 := by omega
          have h0 : mapChunksPos (pairChunks hp.origCode) 0 0 = .inl 0 := by
            cases hcs : pairChunks hp.origCode with | nil => rfl | cons ch _ => cases ch <;> rfl
          simp [pairAddrOf, heq, h0]
      dsimp only [pairMach, pairStep, hostStep]
      simp only [pairAddrOf, hlt0, ↓reduceIte, hnone]
      have hpos : 0 < Host.layout.size (.instr ins) idx := Host.layout.instrSize_pos _
      rw [Host.step1_iff_interp hprog hpos]
      have hpure' : isPureDir (.instr ins) = true := hd ▸ hpure
      exact (isPureDir_all_iff_labels L (Executable.labels Host.exe) hpure' sd ⟨a0, a1⟩
        ⟨Host.addrOf idx, Host.addrOf (idx + 1)⟩
        (fun s' => .done ⟨s', a1⟩) (fun s' => .done ⟨s', Host.addrOf (idx + 1)⟩)
        (fun a' s' => .done ⟨s', a'⟩) (fun a' s' => .done ⟨s', a'⟩)
        (fun ms => post ⟨ms.data, pairAddrOf hp (idx + 1)⟩)
        (fun ms => post ⟨ms.data, .real ms.pc⟩)
        fun s' => by simp [ha1, Effects.All]).mp hrun
    · have hge0 : hp.k0 ≤ idx := Nat.le_of_not_lt hlt0
      let off := idx - hp.k0
      have hoff_eq : idx - hp.k0 = off := rfl
      have hpure' : isPureDir (.instr ins) = true := hd ▸ hpure
      by_cases hoff : off < hp.origCode.length
      · have hget_o :
            ((pairChunks hp.origCode).flatMap PairChunk.orig)[off]? = some (.instr ins) := by
          rw [pairChunks_orig]
          have := List.isInfixAt_iff_getElem?.mp (origCode_infix_origProg hp) off hoff
          rw [show hp.k0 + off = idx from by omega, hget] at this
          simpa [List.getElem?_eq_getElem hoff] using this.symm
        cases hm : mapChunksPos (pairChunks hp.origCode) 0 off with
        | inr cIdx =>
          obtain ⟨_, _, d1, d2, dp, hpair, hch, hflat, _, hnext⟩ :=
            mapChunksPos_inr_spec _ off cIdx hm
          rw [hget_o, Option.some.injEq] at hflat
          subst hflat
          have ha1 : pairAddrOf hp (idx + 1) = .real (Host.addrOf (hp.k0 + cIdx + 1)) := by
            have hsub1 : idx + 1 - hp.k0 = off + 1 := by omega
            simp [pairAddrOf, show ¬(idx + 1 < hp.k0) from by omega, hsub1, hnext, Nat.add_assoc]
          dsimp only [pairMach, pairStep, hostStep]
          simp only [pairAddrOf, hlt0, ↓reduceIte, hoff_eq, hm, hch]
          exact (isPureDir_all_iff_labels L (Executable.labels Host.exe) hpure' sd ⟨a0, a1⟩
            ⟨Host.addrOf (hp.k0 + cIdx), Host.addrOf (hp.k0 + cIdx + 1)⟩
            (fun s' => .done ⟨s', a1⟩)
            (fun s' => .done ⟨s', Host.addrOf (hp.k0 + cIdx + 1)⟩)
            (fun a' s' => .done ⟨s', a'⟩) (fun a' s' => .done ⟨s', a'⟩)
            (fun ms => post ⟨ms.data, pairAddrOf hp (idx + 1)⟩)
            (fun ms => post ⟨ms.data, .real ms.pc⟩)
            fun s' => by simp [ha1, Effects.All]).mp hrun
        | inl cIdx =>
          obtain ⟨_, hspec⟩ := mapChunksPos_inl_spec _ off cIdx (by omega) hm
          cases hch : (pairChunks hp.origCode)[cIdx]? with
          | none => simp [hch] at hspec
          | some ch =>
            cases ch with
            | single d' =>
              simp only [hch] at hspec
              rcases hspec with ⟨hflat, _, hnext⟩
              rw [hget_o, Option.some.injEq] at hflat
              subst hflat
              have hprog : hp.base.prog[hp.k0 + cIdx]? = some (.instr ins) := by
                simpa [PairChunk.paired1] using pairChunks_paired_prog hp hch
              have hnone : pairChunkAt? hp (Host.addrOf (hp.k0 + cIdx)) = none := by
                refine pairChunkAt?_none_of_instr hp hprog fun {cIdx'} _ _ _ _ hch' => ?_
                have hne : cIdx' ≠ cIdx := fun e => by subst e; rw [hch] at hch'; cases hch'
                omega
              have ha1 : pairAddrOf hp (idx + 1) = .real (Host.addrOf (hp.k0 + cIdx + 1)) := by
                have hsub1 : idx + 1 - hp.k0 = off + 1 := by omega
                simp [pairAddrOf, show ¬(idx + 1 < hp.k0) from by omega, hsub1, hnext,
                  Nat.add_assoc]
              dsimp only [pairMach, pairStep, hostStep]
              simp only [pairAddrOf, hlt0, ↓reduceIte, hoff_eq, hm, hnone]
              have hpos : 0 < Host.layout.size (.instr ins) (hp.k0 + cIdx) :=
                Host.layout.instrSize_pos _
              rw [Host.step1_iff_interp hprog hpos]
              exact (isPureDir_all_iff_labels L (Executable.labels Host.exe) hpure' sd ⟨a0, a1⟩
                ⟨Host.addrOf (hp.k0 + cIdx), Host.addrOf (hp.k0 + cIdx + 1)⟩
                (fun s' => .done ⟨s', a1⟩)
                (fun s' => .done ⟨s', Host.addrOf (hp.k0 + cIdx + 1)⟩)
                (fun a' s' => .done ⟨s', a'⟩) (fun a' s' => .done ⟨s', a'⟩)
                (fun ms => post ⟨ms.data, pairAddrOf hp (idx + 1)⟩)
                (fun ms => post ⟨ms.data, .real ms.pc⟩)
                fun s' => by simp [ha1, Effects.All]).mp hrun
            | paired d1 d2 dp hpair =>
              simp only [hch] at hspec
              rcases hspec with ⟨hflat, hnext⟩
              rw [hget_o, Option.some.injEq] at hflat
              subst hflat
              have hca := pairChunkAt?_paired hp hch
              have ha1 : pairAddrOf hp (idx + 1) = .mid cIdx := by
                have hsub1 : idx + 1 - hp.k0 = off + 1 := by omega
                simp [pairAddrOf, show ¬(idx + 1 < hp.k0) from by omega, hsub1, hnext]
              dsimp only [pairMach, pairStep, hostStep]
              simp only [pairAddrOf, hlt0, ↓reduceIte, hoff_eq, hm, hca, hch]
              exact (isPureDir_all_iff_labels L (Executable.labels Host.exe) hpure' sd ⟨a0, a1⟩
                ⟨Host.addrOf (hp.k0 + cIdx), Host.addrOf (hp.k0 + cIdx + 1)⟩
                (fun s' => .done ⟨s', a1⟩)
                (fun s' => .done ⟨s', Host.addrOf (hp.k0 + cIdx + 1)⟩)
                (fun a' s' => .done ⟨s', a'⟩) (fun a' s' => .done ⟨s', a'⟩)
                (fun ms => post ⟨ms.data, pairAddrOf hp (idx + 1)⟩)
                (fun ms => post ⟨ms.data, .mid cIdx⟩)
                fun s' => by simp [ha1, Effects.All]).mp hrun
      · have hge_o : hp.origCode.length ≤ off := Nat.le_of_not_lt hoff
        let m := off - hp.origCode.length
        have hidx_eq : idx = hp.k0 + hp.origCode.length + m := by omega
        let j := hp.k0 + (pairDirs hp.origCode).length + m
        have hprog : hp.base.prog[j]? = some (.instr ins) := by
          have hlen_t : ((hp.base.prog.take hp.k0) ++ hp.origCode).length =
              hp.k0 + hp.origCode.length := by
            rw [List.length_append, List.length_take_of_le (by omega)]
          have hsub : (origProg hp)[idx]? =
              (hp.base.prog.drop (hp.k0 + (pairDirs hp.origCode).length))[m]? := by
            rw [origProg, List.getElem?_append_right (by rw [hlen_t]; omega), hlen_t, hidx_eq]
            simp [Nat.add_sub_cancel_left]
          rw [hget, List.getElem?_drop] at hsub
          exact hsub.symm
        have hnone := pairChunkAt?_none_of_instr hp hprog fun {cIdx'} _ _ _ _ hch' => by
          have hlt' := (List.getElem?_eq_some_iff.mp hch').1
          omega
        have hm0 : mapChunksPos (pairChunks hp.origCode) 0 off =
            .inl ((pairChunks hp.origCode).length + m) := by
          rw [show off = ((pairChunks hp.origCode).flatMap PairChunk.orig).length + m from by omega]
          exact mapChunksPos_past _ m
        have hm1 : mapChunksPos (pairChunks hp.origCode) 0 (idx + 1 - hp.k0) =
            .inl ((pairChunks hp.origCode).length + (m + 1)) := by
          rw [show idx + 1 - hp.k0 =
            ((pairChunks hp.origCode).flatMap PairChunk.orig).length + (m + 1) from by omega]
          exact mapChunksPos_past _ (m + 1)
        have ha1 : pairAddrOf hp (idx + 1) = .real (Host.addrOf (j + 1)) := by
          simp [pairAddrOf, show ¬(idx + 1 < hp.k0) from by omega, hm1, j, hlen_p, Nat.add_assoc]
        have hj_eq : hp.k0 + ((pairChunks hp.origCode).length + m) = j := by omega
        dsimp only [pairMach, pairStep, hostStep]
        simp only [pairAddrOf, hlt0, ↓reduceIte, hoff_eq, hm0, hj_eq, hnone]
        have hpos : 0 < Host.layout.size (.instr ins) j := Host.layout.instrSize_pos _
        rw [Host.step1_iff_interp hprog hpos]
        exact (isPureDir_all_iff_labels L (Executable.labels Host.exe) hpure' sd ⟨a0, a1⟩
          ⟨Host.addrOf j, Host.addrOf (j + 1)⟩
          (fun s' => .done ⟨s', a1⟩) (fun s' => .done ⟨s', Host.addrOf (j + 1)⟩)
          (fun a' s' => .done ⟨s', a'⟩) (fun a' s' => .done ⟨s', a'⟩)
          (fun ms => post ⟨ms.data, pairAddrOf hp (idx + 1)⟩)
          (fun ms => post ⟨ms.data, .real ms.pc⟩)
          fun s' => by simp [ha1, Effects.All]).mp hrun

theorem lift_local_fallsTo {hp : PairHost} {k : Nat} {c : List Directive}
    {gClob : List Reg} {vClob : List Empty} {fClob : FlagMask}
    {s : MachineData} {Q : MachineData → Prop} {post : PairState → Prop}
    (hpure : ∀ d ∈ c, isPureDir d = true) (hlen : c.length < 2 ^ 64)
    (hfalls : ∀ {h : armMach.Host} {k' : Nat} {post' : MachineState → Prop},
      armMach.FallsTo armCondReads h k' c gClob vClob fClob s Q post') :
    pairMach.FallsTo armCondReads hp k c gClob vClob fClob s Q post := by
  intro hc hk
  let hl := unitHost c hpure hlen
  letI := hl
  have hc_hl : c.IsInfixAt (armMach.prog hl) 0 := by
    rw [List.isInfixAt_iff_getElem?]
    intro i hi
    rw [Nat.zero_add]
    exact List.getElem?_eq_getElem hi
  let post' : MachineState → Prop := fun st =>
    ∃ s', st = ⟨s', Host.addrOf c.length⟩ ∧ Q s' ∧
      armMach.Frame armCondReads s s' gClob vClob fClob
  have hevt : Eventually (step1 Host.exe) post' ⟨s, Host.addrOf 0⟩ :=
    hfalls hc_hl fun s' hq hfr => Eventually.done _ ⟨s', by simp, hq, hfr⟩
  suffices hmain : ∀ (st : MachineState), Eventually (step1 Host.exe) post' st →
      ∀ i ≤ c.length, st.pc = Host.addrOf i →
        Eventually (pairMach.step hp) post ⟨st.data, pairAddrOf hp (k + i)⟩ from
    hmain ⟨s, Host.addrOf 0⟩ hevt 0 (Nat.zero_le _) rfl
  intro st he
  induction he with
  | done st' hpost =>
    obtain ⟨s', rfl, hq, hfr⟩ := hpost
    intro i hi hpc
    have hieq := unitHost_addrOf_inj hpure hlen hi (Nat.le_refl _) hpc.symm
    subst hieq
    exact hk s' hq hfr
  | step st' mid_p hs _ ih =>
    intro i hi hpc
    rcases Nat.eq_or_lt_of_le hi with rfl | hlt
    · have hs' : step1 Host.exe ⟨st'.data, Host.addrOf c.length⟩ mid_p := by
        rcases st' with ⟨sd, sp⟩; cases hpc; exact hs
      have hmid := (unitHost_step1_end hpure hlen).mp hs'
      exact ih ⟨st'.data, Host.addrOf c.length⟩ hmid c.length (Nat.le_refl _) rfl
    · have hget_c := List.getElem?_eq_getElem hlt
      have hget_orig : (origProg hp)[k + i]? = some c[i] := by
        simpa [hget_c] using List.isInfixAt_iff_getElem?.mp hc i hlt
      have hd_pure := hpure c[i] (List.getElem_mem hlt)
      have hpos : 0 < Host.layout.size c[i] i := by
        rw [unitHost_size hpure hlen hget_c]; decide
      have hs' : step1 Host.exe ⟨st'.data, Host.addrOf i⟩ mid_p := by
        rcases st' with ⟨sd, sp⟩; cases hpc; exact hs
      rw [Host.step1_iff_interp (show Host.prog[i]? = some c[i] from hget_c) hpos] at hs'
      have hcont :
          (c[i].interp st'.data ⟨Host.addrOf i, Host.addrOf (i + 1)⟩
            (fun s' => .done ⟨s', Host.addrOf (i + 1)⟩)
            (fun a' s' => .done ⟨s', a'⟩)).All
              (fun ms =>
                Eventually (pairMach.step hp) post ⟨ms.data, pairAddrOf hp (k + i + 1)⟩) := by
        have hshift :
            (c[i].interp st'.data ⟨Host.addrOf i, Host.addrOf (i + 1)⟩
              (fun s' => .done ⟨s', Host.addrOf (i + 1)⟩)
              (fun a' s' => .done ⟨s', a'⟩)).All
                (fun ms => mid_p ⟨ms.data, Host.addrOf (i + 1)⟩) := by
          refine (isPureDir_all_iff hd_pure st'.data
            ⟨Host.addrOf i, Host.addrOf (i + 1)⟩
            ⟨Host.addrOf i, Host.addrOf (i + 1)⟩
            (fun s' => .done ⟨s', Host.addrOf (i + 1)⟩)
            (fun s' => .done ⟨s', Host.addrOf (i + 1)⟩)
            (fun a' s' => .done ⟨s', a'⟩) (fun a' s' => .done ⟨s', a'⟩)
            mid_p (fun ms => mid_p ⟨ms.data, Host.addrOf (i + 1)⟩)
            (fun _ => Iff.rfl)).mp hs'
        exact effects_all_mono hshift fun ms hm => by
          simpa [Nat.add_assoc] using ih ⟨ms.data, Host.addrOf (i + 1)⟩ hm (i + 1) hlt rfl
      refine step_cps (pairMach.step hp) post ⟨st'.data, pairAddrOf hp (k + i)⟩ ?_
      exact origProg_pure_step hget_orig hd_pure (inferInstance : Labels)
        (Host.addrOf i) (Host.addrOf (i + 1)) st'.data _ hcont

theorem nonpair_infix_map {hp : PairHost} {k : Nat} {c : List Directive}
    (hc : c.IsInfixAt (origProg hp) k) (hne : c ≠ [])
    (hnp : ∀ d ∈ c, pairCand? d = none) :
    c.IsInfixAt (armMach.prog hp.base) (baseIdxOf hp k) ∧
      pairAddrOf hp k = .real (@Host.addrOf hp.base (baseIdxOf hp k)) ∧
      pairAddrOf hp (k + c.length) = .real (@Host.addrOf hp.base (baseIdxOf hp k + c.length)) := by
  have hwalk : ∀ m ≤ c.length,
      baseIdxOf hp (k + m) = baseIdxOf hp k + m ∧
      pairAddrOf hp (k + m) = .real (@Host.addrOf hp.base (baseIdxOf hp k + m)) ∧
      (∀ hm : m < c.length, hp.base.prog[baseIdxOf hp k + m]? = some c[m]) := by
    intro m hm
    induction m with
    | zero =>
      have hpos : 0 < c.length := List.length_pos_iff.mpr hne
      have h0 : (origProg hp)[k]? = some c[0] := by
        simpa [List.getElem?_eq_getElem hpos] using List.isInfixAt_iff_getElem?.mp hc 0 hpos
      have hnp0 := hnp c[0] (List.getElem_mem hpos)
      obtain ⟨hp0, _, ha0, _⟩ := origProg_single_step h0 hnp0
      exact ⟨rfl, ha0, fun _ => hp0⟩
    | succ m' ih =>
      obtain ⟨hb', _, _⟩ := ih (by omega)
      have hm' : m' < c.length := by omega
      have hget_m : (origProg hp)[k + m']? = some c[m'] := by
        simpa [List.getElem?_eq_getElem hm'] using List.isInfixAt_iff_getElem?.mp hc m' hm'
      have hnpm := hnp c[m'] (List.getElem_mem hm')
      obtain ⟨_, hstep, _, ha1⟩ := origProg_single_step hget_m hnpm
      have hb1 : baseIdxOf hp (k + (m' + 1)) = baseIdxOf hp k + (m' + 1) := by
        rw [show k + (m' + 1) = (k + m') + 1 from by omega, hstep, hb']; omega
      have ha1' : pairAddrOf hp (k + (m' + 1)) =
          .real (@Host.addrOf hp.base (baseIdxOf hp k + (m' + 1))) := by
        rw [show k + (m' + 1) = (k + m') + 1 from by omega, ha1, hstep, hb',
          show baseIdxOf hp k + m' + 1 = baseIdxOf hp k + (m' + 1) from by omega]
      refine ⟨hb1, ha1', fun hlt1 => ?_⟩
      have hget_s : (origProg hp)[k + (m' + 1)]? = some c[m' + 1] := by
        simpa [List.getElem?_eq_getElem hlt1] using List.isInfixAt_iff_getElem?.mp hc (m' + 1) hlt1
      have hnps := hnp c[m' + 1] (List.getElem_mem hlt1)
      obtain ⟨hps, _, _, _⟩ := origProg_single_step hget_s hnps
      rwa [hb1] at hps
  obtain ⟨_, ha0, _⟩ := hwalk 0 (Nat.zero_le _)
  obtain ⟨_, hac, _⟩ := hwalk c.length (Nat.le_refl _)
  refine ⟨List.isInfixAt_iff_getElem?.mpr fun i hi => ?_, ha0, hac⟩
  exact (hwalk i (Nat.le_of_lt hi)).2.2 hi

private def chunkVal : Nat ⊕ Nat → Nat
  | .inl c => c
  | .inr c => c

private theorem mapChunksPos_ge (cs : List PairChunk) (cIdx off : Nat) :
    cIdx ≤ chunkVal (mapChunksPos cs cIdx off) := by
  induction cs generalizing cIdx off with
  | nil => simp [mapChunksPos, chunkVal]
  | cons ch rest ih =>
    cases ch with
    | single _ =>
      cases off with
      | zero => simp [mapChunksPos, chunkVal]
      | succ o => exact Nat.le_trans (by omega) (ih (cIdx + 1) o)
    | paired _ _ _ _ =>
      cases off with
      | zero => simp [mapChunksPos, chunkVal]
      | succ o =>
        cases o with
        | zero => simp [mapChunksPos, chunkVal]
        | succ o' => exact Nat.le_trans (by omega) (ih (cIdx + 1) o')

private theorem mapChunksPos_mono (cs : List PairChunk) {cIdx off1 off2 : Nat} (hle : off1 ≤ off2) :
    chunkVal (mapChunksPos cs cIdx off1) ≤ chunkVal (mapChunksPos cs cIdx off2) := by
  induction cs generalizing cIdx off1 off2 with
  | nil => simpa [mapChunksPos, chunkVal] using hle
  | cons ch rest ih =>
    cases ch with
    | single _ =>
      cases off1 with
      | zero =>
        cases off2 with
        | zero => exact Nat.le_refl _
        | succ o2 =>
          simpa [mapChunksPos, chunkVal] using
            Nat.le_trans (Nat.le_succ cIdx) (mapChunksPos_ge rest (cIdx + 1) o2)
      | succ o1 =>
        cases off2 with
        | zero => omega
        | succ o2 => exact ih (by omega)
    | paired _ _ _ _ =>
      cases off1 with
      | zero =>
        cases off2 with
        | zero => exact Nat.le_refl _
        | succ o2 =>
          cases o2 with
          | zero => exact Nat.le_refl _
          | succ o2' =>
            simpa [mapChunksPos, chunkVal] using
              Nat.le_trans (Nat.le_succ cIdx) (mapChunksPos_ge rest (cIdx + 1) o2')
      | succ o1 =>
        cases o1 with
        | zero =>
          cases off2 with
          | zero => omega
          | succ o2 =>
            cases o2 with
            | zero => exact Nat.le_refl _
            | succ o2' =>
              simpa [mapChunksPos, chunkVal] using
                Nat.le_trans (Nat.le_succ cIdx) (mapChunksPos_ge rest (cIdx + 1) o2')
        | succ o1' =>
          cases off2 with
          | zero => omega
          | succ o2 =>
            cases o2 with
            | zero => omega
            | succ o2' => exact ih (by omega)

private theorem baseIdxOf_lt_origCode_bound (hp : PairHost) {k : Nat}
    (hk : k < hp.k0 + hp.origCode.length) :
    baseIdxOf hp k < hp.k0 + (pairDirs hp.origCode).length := by
  by_cases hlt0 : k < hp.k0
  · simp [baseIdxOf, hlt0]
    have hzero : 0 ≤ (pairDirs hp.origCode).length := Nat.zero_le _
    omega
  · have hoff : k - hp.k0 < ((pairChunks hp.origCode).flatMap PairChunk.orig).length := by
      rw [pairChunks_orig]; omega
    have hlen_p : (pairChunks hp.origCode).length = (pairDirs hp.origCode).length := by
      rw [← pairChunks_paired, List.length_map]
    dsimp only [baseIdxOf]
    simp only [hlt0, ↓reduceIte]
    cases hm : mapChunksPos (pairChunks hp.origCode) 0 (k - hp.k0) with
    | inl cIdx =>
      dsimp only
      obtain ⟨hlt, _⟩ := mapChunksPos_inl_spec _ _ _ hoff hm
      omega
    | inr cIdx =>
      dsimp only
      obtain ⟨hlt, _⟩ := mapChunksPos_inr_spec _ _ _ hm
      omega

theorem origProg_labelAddr_eq {hp : PairHost} {k : Nat} {l : Sym}
    (hk : (origProg hp)[k]? = some (.label l))
    (hf : ∀ j < k, (origProg hp)[j]? ≠ some (.label l)) :
    pairMach.labelAddr hp l = pairMach.addrOf hp k := by
  obtain ⟨hbase, _, ha, _⟩ := origProg_single_step hk rfl
  have hf_base : ∀ j' < baseIdxOf hp k, hp.base.prog[j']? ≠ some (.label l) := by
    intro j' hj' heq
    have hle : hp.k0 + (pairDirs hp.origCode).length ≤ hp.base.prog.length := hp.hk0
    have hlen_p : (pairChunks hp.origCode).length = (pairDirs hp.origCode).length := by
      rw [← pairChunks_paired, List.length_map]
    by_cases hj0 : j' < hp.k0
    · have hklt : j' < k := by
        by_cases hlt0 : k < hp.k0
        · simp [baseIdxOf, hlt0] at hj'; exact hj'
        · omega
      have ho : (origProg hp)[j']? = some (.label l) := by
        have ht : (hp.base.prog.take hp.k0).length = hp.k0 := List.length_take_of_le (by omega)
        have hsub : (origProg hp)[j']? = (hp.base.prog.take hp.k0)[j']? := by
          rw [origProg, List.append_assoc, List.getElem?_append_left (by rw [ht]; exact hj0)]
        rw [hsub, List.getElem?_take_of_lt hj0, heq]
      exact hf j' hklt ho
    · by_cases hjp : j' < hp.k0 + (pairDirs hp.origCode).length
      · have hnotk0 : ¬(k < hp.k0) := fun h => by simp [baseIdxOf, h] at hj'; omega
        let cIdx := j' - hp.k0
        have hc_lt : cIdx < (pairDirs hp.origCode).length := by omega
        have hget_p :
            ((pairChunks hp.origCode).map PairChunk.paired1)[cIdx]? = some (.label l) := by
          rw [pairChunks_paired]
          have := List.isInfixAt_iff_getElem?.mp hp.hInfix cIdx hc_lt
          rw [show hp.k0 + cIdx = j' from by omega, heq] at this
          simpa [List.getElem?_eq_getElem hc_lt] using this.symm
        obtain ⟨off, hoff_lt, hmap_off, hoff_get⟩ := mapChunksPos_label_preimage _ hget_p
        have hlen_o :
            ((pairChunks hp.origCode).flatMap PairChunk.orig).length = hp.origCode.length :=
          congrArg List.length (pairChunks_orig hp.origCode)
        have hoff_lt_o : off < hp.origCode.length := by omega
        have hmono : ¬(k - hp.k0 ≤ off) := by
          intro hle_ko
          have hm := mapChunksPos_mono (pairChunks hp.origCode) (cIdx := 0) hle_ko
          rw [hmap_off, chunkVal] at hm
          dsimp only [baseIdxOf] at hj'
          simp only [hnotk0, ↓reduceIte] at hj'
          cases hm2 : mapChunksPos (pairChunks hp.origCode) 0 (k - hp.k0) with
          | inl c => rw [hm2, chunkVal] at hm; rw [hm2] at hj'; dsimp only at hj'; omega
          | inr c => rw [hm2, chunkVal] at hm; rw [hm2] at hj'; dsimp only at hj'; omega
        have hj_lt_k : hp.k0 + off < k := by omega
        have ho : (origProg hp)[hp.k0 + off]? = some (.label l) := by
          have := List.isInfixAt_iff_getElem?.mp (origCode_infix_origProg hp) off hoff_lt_o
          rw [pairChunks_orig, List.getElem?_eq_getElem hoff_lt_o] at hoff_get
          simpa [hoff_get] using this
        exact hf (hp.k0 + off) hj_lt_k ho
      · have hkge : hp.k0 + hp.origCode.length ≤ k := Nat.le_of_not_lt fun hlt => by
          have hlt_b := baseIdxOf_lt_origCode_bound hp hlt
          omega
        let m' := j' - (hp.k0 + (pairDirs hp.origCode).length)
        let m := k - (hp.k0 + hp.origCode.length)
        have hkm : k = hp.k0 + hp.origCode.length + m := by omega
        have hbm : baseIdxOf hp k = hp.k0 + (pairDirs hp.origCode).length + m := by
          dsimp only [baseIdxOf]
          simp only [show ¬(k < hp.k0) from by omega, ↓reduceIte]
          have hm1 : mapChunksPos (pairChunks hp.origCode) 0 (k - hp.k0) =
              .inl ((pairChunks hp.origCode).length + m) := by
            rw [show k - hp.k0 = ((pairChunks hp.origCode).flatMap PairChunk.orig).length + m by
              rw [pairChunks_orig]; omega]
            exact mapChunksPos_past _ m
          rw [hm1]; dsimp only; rw [hlen_p]; omega
        have hm'_lt : m' < m := by omega
        have ho : (origProg hp)[hp.k0 + hp.origCode.length + m']? = some (.label l) := by
          have hlen_t : ((hp.base.prog.take hp.k0) ++ hp.origCode).length =
              hp.k0 + hp.origCode.length := by
            rw [List.length_append, List.length_take_of_le (by omega)]
          rw [origProg, List.getElem?_append_right (by rw [hlen_t]; omega), hlen_t]
          simp only [Nat.add_sub_cancel_left, List.getElem?_drop]
          rw [show hp.k0 + (pairDirs hp.origCode).length + m' = j' from by omega]
          exact heq
        exact hf (hp.k0 + hp.origCode.length + m') (by omega) ho
  dsimp only [pairMach, pairStep, armMach, hostLabel]
  letI := hp.base
  rw [Host.label_eq_addrOf hbase hf_base, ha]

theorem origProg_label_spec {hp : PairHost} {k : Nat} {l : Sym}
    {s : MachineData} {post : PairState → Prop}
    (hk : (origProg hp)[k]? = some (.label l))
    (hrun : pairMach.Run hp (k + 1) s post) :
    pairMach.Run hp k s post := by
  obtain ⟨hbase, hstep, ha0, ha1⟩ := origProg_single_step hk rfl
  letI := hp.base
  have had : Host.addrOf (baseIdxOf hp k + 1) = Host.addrOf (baseIdxOf hp k) := by
    rw [Host.addrOf_succ hbase]
    simp [Kraken.Layout.size]
  change Eventually (pairMach.step hp) post ⟨s, pairAddrOf hp k⟩
  change Eventually (pairMach.step hp) post ⟨s, pairAddrOf hp (k + 1)⟩ at hrun
  rw [ha1, hstep, had] at hrun
  rw [ha0]
  exact hrun

def pairFramePreds : FramePreds pairMach where
  RetAddr sp ra m := match ra with
    | .real a => armFramePreds.RetAddr sp a m
    | .mid _ => False
  raReg s ra := match ra with
    | .real a => armFramePreds.raReg s a
    | .mid _ => False
  spEntry := armFramePreds.spEntry
  spOk := armFramePreds.spOk
  Saved sp ra ns m := match ra with
    | .real a => armFramePreds.Saved sp a ns m
    | .mid _ => False
  CsFrame sp ra ns savedVals m := match ra with
    | .real a => armFramePreds.CsFrame sp a ns savedVals m
    | .mid _ => False

end LeanQbe.T.Arm64
