/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio.StaticKahnCert

/-!
# Full `StaticKahn3` Instantiation & Constructive Wave Schedule (`X25519_3Bio.StaticKahnInst`)

Lifts the compact non-local Kahn certificate (`StaticKahnCert`) across all `.local` steps of
`(c0Tags, c1Tags, c2Tags)` to construct:
1. `x25519StaticKahn3 : StaticKahn3` (with `outF2Base = 8519`, `lastF3Idx = 6128`),
2. `x25519StaticKahn3_lastPc`: C0's final instruction is at `0x0ef8#32`,
3. Compositional `.coreStep`-only unblocked `StaticWave` advancing `(0, 0, 0)` to `(N0, N1, N2)`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa

/-! ## 1. Relative FIFO/Event Wave Simulator (`runRelWave` → `StaticWave`) -/

private structure FifoEvState where
  f0 : Nat
  f1 : Nat
  f2 : Nat
  f3 : Nat
  e0 : Nat
  e1 : Nat
  e2 : Nat
  deriving DecidableEq

private def FifoEvState.getF (s : FifoEvState) (f : FifoId) : Nat :=
  match f.val with
  | 0 => s.f0
  | 1 => s.f1
  | 2 => s.f2
  | _ => s.f3

private def FifoEvState.getE (s : FifoEvState) (b : Fin 3) : Nat :=
  match b.val with
  | 0 => s.e0
  | 1 => s.e1
  | _ => s.e2

private def stepFifoEv (s : FifoEvState) : CommTag → Option FifoEvState
  | .push f =>
    match f.val with
    | 0 => if s.f0 < 8 then some { s with f0 := s.f0 + 1 } else none
    | 1 => if s.f1 < 8 then some { s with f1 := s.f1 + 1 } else none
    | 2 => if s.f2 < 8 then some { s with f2 := s.f2 + 1 } else none
    | _ => if s.f3 < 8 then some { s with f3 := s.f3 + 1 } else none
  | .pop f =>
    match f.val with
    | 0 => if 0 < s.f0 then some { s with f0 := s.f0 - 1 } else none
    | 1 => if 0 < s.f1 then some { s with f1 := s.f1 - 1 } else none
    | 2 => if 0 < s.f2 then some { s with f2 := s.f2 - 1 } else none
    | _ => if 0 < s.f3 then some { s with f3 := s.f3 - 1 } else none
  | .setEv b =>
    match b.val with
    | 0 => some { s with e0 := s.e0 + 1 }
    | 1 => some { s with e1 := s.e1 + 1 }
    | _ => some { s with e2 := s.e2 + 1 }
  | .clrEv b =>
    match b.val with
    | 0 => if 0 < s.e0 then some { s with e0 := s.e0 - 1 } else none
    | 1 => if 0 < s.e1 then some { s with e1 := s.e1 - 1 } else none
    | _ => if 0 < s.e2 then some { s with e2 := s.e2 - 1 } else none
  | .waitEv b =>
    match b.val with
    | 0 => if 0 < s.e0 then some s else none
    | 1 => if 0 < s.e1 then some s else none
    | _ => if 0 < s.e2 then some s else none
  | .local | .readClk | .halt => some s

private def runRelWave : List CommTag → List CommTag → List CommTag →
    List (Fin 3) → FifoEvState → Option FifoEvState
  | t0, t1, t2, [], s => if t0.isEmpty && t1.isEmpty && t2.isEmpty then some s else none
  | t0, t1, t2, c :: rest, s =>
    match c.val with
    | 0 => match t0 with
      | t :: t0' => (stepFifoEv s t).bind (runRelWave t0' t1 t2 rest)
      | [] => none
    | 1 => match t1 with
      | t :: t1' => (stepFifoEv s t).bind (runRelWave t0 t1' t2 rest)
      | [] => none
    | _ => match t2 with
      | t :: t2' => (stepFifoEv s t).bind (runRelWave t0 t1 t2' rest)
      | [] => none

private theorem runRelWave_append {a0 a1 a2 b0 b1 b2 : List CommTag}
    {w1 w2 : List (Fin 3)} {s0 s1 s2 : FifoEvState}
    (h1 : runRelWave a0 a1 a2 w1 s0 = some s1)
    (h2 : runRelWave b0 b1 b2 w2 s1 = some s2) :
    runRelWave (a0 ++ b0) (a1 ++ b1) (a2 ++ b2) (w1 ++ w2) s0 = some s2 := by
  induction w1 generalizing a0 a1 a2 s0 with
  | nil =>
    simp only [runRelWave, Bool.and_eq_true, List.isEmpty_iff] at h1
    split at h1
    · rename_i hem
      rcases hem with ⟨⟨rfl, rfl⟩, rfl⟩
      cases h1
      simpa using h2
    · cases h1
  | cons c rest ih =>
    simp only [List.cons_append, runRelWave] at h1 ⊢
    rcases c with ⟨_ | _ | _ | _, hc⟩
    · cases a0 with
      | nil => cases h1
      | cons t a0' =>
        simp only [List.cons_append] at h1 ⊢
        cases hst : stepFifoEv s0 t with
        | none => simp [hst] at h1
        | some s' =>
          simp only [hst, Option.bind_some] at h1 ⊢
          exact ih h1
    · cases a1 with
      | nil => cases h1
      | cons t a1' =>
        simp only [List.cons_append] at h1 ⊢
        cases hst : stepFifoEv s0 t with
        | none => simp [hst] at h1
        | some s' =>
          simp only [hst, Option.bind_some] at h1 ⊢
          exact ih h1
    · cases a2 with
      | nil => cases h1
      | cons t a2' =>
        simp only [List.cons_append] at h1 ⊢
        cases hst : stepFifoEv s0 t with
        | none => simp [hst] at h1
        | some s' =>
          simp only [hst, Option.bind_some] at h1 ⊢
          exact ih h1
    · omega

private theorem runRelWave_replicate (n : Nat) {t0 t1 t2 : List CommTag} {w : List (Fin 3)}
    {s : FifoEvState} (h : runRelWave t0 t1 t2 w s = some s) :
    runRelWave (List.replicate n t0).flatten (List.replicate n t1).flatten
      (List.replicate n t2).flatten (List.replicate n w).flatten s = some s := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, List.flatten_cons]
    exact runRelWave_append h ih

private theorem runRelWave_ofFn {n : Nat} {f0 f1 f2 : Nat → List CommTag} {w : List (Fin 3)}
    {s : FifoEvState} (h : ∀ i < n, runRelWave (f0 i) (f1 i) (f2 i) w s = some s) :
    runRelWave (List.ofFn fun i : Fin n => f0 i.val).flatten
      (List.ofFn fun i : Fin n => f1 i.val).flatten
      (List.ofFn fun i : Fin n => f2 i.val).flatten
      (List.replicate n w).flatten s = some s := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have hOfFn : ∀ (g : Nat → List CommTag),
        (List.ofFn fun i : Fin (k + 1) => g i.val).flatten =
          (List.ofFn fun i : Fin k => g i.val).flatten ++ g k := by
      intro g
      have h1 : (List.ofFn fun i : Fin (k + 1) => g i.val) =
          (List.ofFn fun i : Fin k => g i.val) ++ [g k] := by
        apply List.ext_getElem
        · simp
        · intro j hj1 hj2
          have hj : j < k + 1 := by simpa using hj1
          rw [List.getElem_ofFn]
          by_cases hlt : j < k
          · rw [List.getElem_append_left (by simp [hlt]), List.getElem_ofFn]
          · have hjk : j = k := by omega
            subst hjk
            rw [List.getElem_append_right (by simp)]
            simp
      rw [h1, List.flatten_append, List.flatten_singleton]
    have hRep : (List.replicate (k + 1) w).flatten = (List.replicate k w).flatten ++ w := by
      rw [List.replicate_succ', List.flatten_append, List.flatten_singleton]
    rw [hOfFn f0, hOfFn f1, hOfFn f2, hRep]
    exact runRelWave_append (ih fun i hi => h i (by omega)) (h k (Nat.lt_succ_self k))

private def StateMatches (t0 t1 t2 : List CommTag) (p0 p1 p2 : Nat) (s : FifoEvState) : Prop :=
  (∀ f : FifoId,
    countPop t0 f p0 + countPop t1 f p1 + countPop t2 f p2 + s.getF f =
      x25519InitFifoLen f + countPush t0 f p0 + countPush t1 f p1 + countPush t2 f p2) ∧
  (∀ b : Fin 3,
    countClrEv t0 b p0 + countClrEv t1 b p1 + countClrEv t2 b p2 + s.getE b =
      countSetEv t0 b p0 + countSetEv t1 b p1 + countSetEv t2 b p2)

private theorem fin4_cases' (f : FifoId) : f = 0 ∨ f = 1 ∨ f = 2 ∨ f = 3 := by
  rcases f with ⟨_ | _ | _ | _ | _, hf⟩
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr (.inl rfl))
  · exact .inr (.inr (.inr rfl))
  · omega

private theorem fin3_cases' (b : Fin 3) : b = 0 ∨ b = 1 ∨ b = 2 := by
  rcases b with ⟨_ | _ | _ | _, hb⟩
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr rfl)
  · omega

private theorem kahnTagEnabled_of_stepFifoEv {t0 t1 t2 : List CommTag} {p0 p1 p2 : Nat}
    {s s' : FifoEvState} {t : CommTag}
    (hm : StateMatches t0 t1 t2 p0 p1 p2 s) (hst : stepFifoEv s t = some s') :
    kahnTagEnabled t0 t1 t2 p0 p1 p2 t := by
  cases t with
  | push f =>
    have hf := hm.1 f
    simp only [kahnTagEnabled]
    rcases fin4_cases' f with rfl | rfl | rfl | rfl <;>
    · simp only [stepFifoEv, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (3 : FifoId).val = 3 from rfl, FifoEvState.getF] at hst hf
      split at hst
      · unfold bioFifoDepth
        omega
      · cases hst
  | pop f =>
    have hf := hm.1 f
    simp only [kahnTagEnabled]
    rcases fin4_cases' f with rfl | rfl | rfl | rfl <;>
    · simp only [stepFifoEv, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (3 : FifoId).val = 3 from rfl, FifoEvState.getF] at hst hf
      split at hst
      · omega
      · cases hst
  | waitEv b =>
    have hb := hm.2 b
    simp only [kahnTagEnabled]
    rcases fin3_cases' b with rfl | rfl | rfl <;>
    · simp only [stepFifoEv, Fin.val_zero, Fin.val_one, Fin.val_two, FifoEvState.getE] at hst hb
      split at hst
      · omega
      · cases hst
  | _ => trivial

private theorem stepFifoEv_getF_getE {s s' : FifoEvState} {t : CommTag}
    (hst : stepFifoEv s t = some s') :
    (∀ f : FifoId,
      (if t == .pop f then 1 else 0) + s'.getF f =
        s.getF f + (if t == .push f then 1 else 0)) ∧
    (∀ b : Fin 3,
      (if t == .clrEv b then 1 else 0) + s'.getE b =
        s.getE b + (if t == .setEv b then 1 else 0)) := by
  cases t with
  | push f' =>
    rcases fin4_cases' f' with rfl | rfl | rfl | rfl <;>
    · simp only [stepFifoEv, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (3 : FifoId).val = 3 from rfl] at hst
      split at hst
      · cases hst
        exact ⟨fun f => by rcases fin4_cases' f with
          rfl | rfl | rfl | rfl <;> simp [FifoEvState.getF],
          fun b => by rcases fin3_cases' b with rfl | rfl | rfl <;> simp [FifoEvState.getE]⟩
      · cases hst
  | pop f' =>
    rcases fin4_cases' f' with rfl | rfl | rfl | rfl <;>
    · simp only [stepFifoEv, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (3 : FifoId).val = 3 from rfl] at hst
      split at hst
      · cases hst
        exact ⟨fun f => by rcases fin4_cases' f with
          rfl | rfl | rfl | rfl <;> simp [FifoEvState.getF] <;> omega,
          fun b => by rcases fin3_cases' b with rfl | rfl | rfl <;> simp [FifoEvState.getE]⟩
      · cases hst
  | setEv b' =>
    rcases fin3_cases' b' with rfl | rfl | rfl <;>
    · simp only [stepFifoEv, Fin.val_zero, Fin.val_one, Fin.val_two] at hst
      cases hst
      exact ⟨fun f => by rcases fin4_cases' f with
        rfl | rfl | rfl | rfl <;> simp [FifoEvState.getF],
        fun b => by rcases fin3_cases' b with rfl | rfl | rfl <;> simp [FifoEvState.getE]⟩
  | clrEv b' =>
    rcases fin3_cases' b' with rfl | rfl | rfl <;>
    · simp only [stepFifoEv, Fin.val_zero, Fin.val_one, Fin.val_two] at hst
      split at hst
      · cases hst
        exact ⟨fun f => by rcases fin4_cases' f with
          rfl | rfl | rfl | rfl <;> simp [FifoEvState.getF],
          fun b => by rcases fin3_cases' b with
            rfl | rfl | rfl <;> simp [FifoEvState.getE] <;> omega⟩
      · cases hst
  | waitEv b' =>
    rcases fin3_cases' b' with rfl | rfl | rfl <;>
    · simp only [stepFifoEv, Fin.val_zero, Fin.val_one, Fin.val_two] at hst
      split at hst
      · cases hst
        exact ⟨fun f => by rcases fin4_cases' f with
          rfl | rfl | rfl | rfl <;> simp [FifoEvState.getF],
          fun b => by rcases fin3_cases' b with rfl | rfl | rfl <;> simp [FifoEvState.getE]⟩
      · cases hst
  | _ =>
    cases hst
    exact ⟨fun f => by rcases fin4_cases' f with rfl | rfl | rfl | rfl <;> simp [FifoEvState.getF],
      fun b => by rcases fin3_cases' b with rfl | rfl | rfl <;> simp [FifoEvState.getE]⟩

private theorem count_take_step (ts : List CommTag) (x : CommTag) {p : Nat} (hp : p < ts.length) :
    (ts.take (p + 1)).count x = (ts.take p).count x + if ts[p]'hp == x then 1 else 0 := by
  rw [List.take_succ_eq_append_getElem hp, List.count_append, List.count_singleton]

private theorem stateMatches_step0 {t0 t1 t2 : List CommTag} {p0 p1 p2 : Nat}
    {s s' : FifoEvState} (hp : p0 < t0.length)
    (hm : StateMatches t0 t1 t2 p0 p1 p2 s) (hst : stepFifoEv s (t0[p0]'hp) = some s') :
    StateMatches t0 t1 t2 (p0 + 1) p1 p2 s' := by
  have ⟨hF, hE⟩ := stepFifoEv_getF_getE hst
  refine ⟨fun f => ?_, fun b => ?_⟩
  · have hmF := hm.1 f
    have hff := hF f
    unfold countPop countPush at hmF ⊢
    rw [count_take_step t0 (.pop f) hp, count_take_step t0 (.push f) hp]
    omega
  · have hmE := hm.2 b
    have hee := hE b
    unfold countClrEv countSetEv at hmE ⊢
    rw [count_take_step t0 (.clrEv b) hp, count_take_step t0 (.setEv b) hp]
    omega

private theorem stateMatches_step1 {t0 t1 t2 : List CommTag} {p0 p1 p2 : Nat}
    {s s' : FifoEvState} (hp : p1 < t1.length)
    (hm : StateMatches t0 t1 t2 p0 p1 p2 s) (hst : stepFifoEv s (t1[p1]'hp) = some s') :
    StateMatches t0 t1 t2 p0 (p1 + 1) p2 s' := by
  have ⟨hF, hE⟩ := stepFifoEv_getF_getE hst
  refine ⟨fun f => ?_, fun b => ?_⟩
  · have hmF := hm.1 f
    have hff := hF f
    unfold countPop countPush at hmF ⊢
    rw [count_take_step t1 (.pop f) hp, count_take_step t1 (.push f) hp]
    omega
  · have hmE := hm.2 b
    have hee := hE b
    unfold countClrEv countSetEv at hmE ⊢
    rw [count_take_step t1 (.clrEv b) hp, count_take_step t1 (.setEv b) hp]
    omega

private theorem stateMatches_step2 {t0 t1 t2 : List CommTag} {p0 p1 p2 : Nat}
    {s s' : FifoEvState} (hp : p2 < t2.length)
    (hm : StateMatches t0 t1 t2 p0 p1 p2 s) (hst : stepFifoEv s (t2[p2]'hp) = some s') :
    StateMatches t0 t1 t2 p0 p1 (p2 + 1) s' := by
  have ⟨hF, hE⟩ := stepFifoEv_getF_getE hst
  refine ⟨fun f => ?_, fun b => ?_⟩
  · have hmF := hm.1 f
    have hff := hF f
    unfold countPop countPush at hmF ⊢
    rw [count_take_step t2 (.pop f) hp, count_take_step t2 (.push f) hp]
    omega
  · have hmE := hm.2 b
    have hee := hE b
    unfold countClrEv countSetEv at hmE ⊢
    rw [count_take_step t2 (.clrEv b) hp, count_take_step t2 (.setEv b) hp]
    omega

private theorem staticWave_of_runRelWave_aux (t0 t1 t2 : List CommTag) :
    ∀ (w : List (Fin 3)) (p0 p1 p2 : Nat) (s sEnd : FifoEvState),
      p0 ≤ t0.length → p1 ≤ t1.length → p2 ≤ t2.length →
      StateMatches t0 t1 t2 p0 p1 p2 s →
      runRelWave (t0.drop p0) (t1.drop p1) (t2.drop p2) w s = some sEnd →
      StaticWave t0 t1 t2 w (p0, p1, p2) (t0.length, t1.length, t2.length)
  | [], p0, p1, p2, s, sEnd, h0, h1, h2, _, hrun => by
    simp only [runRelWave, Bool.and_eq_true, List.isEmpty_iff] at hrun
    split at hrun
    · rename_i hem
      rcases hem with ⟨⟨hd0, hd1⟩, hd2⟩
      have he0 : p0 = t0.length := by
        have := List.drop_eq_nil_iff.mp hd0
        omega
      have he1 : p1 = t1.length := by
        have := List.drop_eq_nil_iff.mp hd1
        omega
      have he2 : p2 = t2.length := by
        have := List.drop_eq_nil_iff.mp hd2
        omega
      subst he0 he1 he2
      exact .nil _
    · cases hrun
  | c :: rest, p0, p1, p2, s, sEnd, h0, h1, h2, hm, hrun => by
    simp only [runRelWave] at hrun
    rcases fin3_cases' c with rfl | rfl | rfl
    · by_cases hp : p0 < t0.length
      · rw [List.drop_eq_getElem_cons hp] at hrun
        cases hst : stepFifoEv s (t0[p0]'hp) with
        | none => simp [hst] at hrun
        | some s' =>
          simp only [hst, Option.bind_some] at hrun
          exact .step0 hp (kahnTagEnabled_of_stepFifoEv hm hst)
            (staticWave_of_runRelWave_aux t0 t1 t2 rest (p0 + 1) p1 p2 s' sEnd
              (by omega) h1 h2 (stateMatches_step0 hp hm hst) hrun)
      · rw [List.drop_eq_nil_iff.mpr (show t0.length ≤ p0 by omega)] at hrun
        cases hrun
    · by_cases hp : p1 < t1.length
      · rw [List.drop_eq_getElem_cons hp] at hrun
        cases hst : stepFifoEv s (t1[p1]'hp) with
        | none => simp [hst] at hrun
        | some s' =>
          simp only [hst, Option.bind_some] at hrun
          exact .step1 hp (kahnTagEnabled_of_stepFifoEv hm hst)
            (staticWave_of_runRelWave_aux t0 t1 t2 rest p0 (p1 + 1) p2 s' sEnd
              h0 (by omega) h2 (stateMatches_step1 hp hm hst) hrun)
      · rw [List.drop_eq_nil_iff.mpr (show t1.length ≤ p1 by omega)] at hrun
        cases hrun
    · by_cases hp : p2 < t2.length
      · rw [List.drop_eq_getElem_cons hp] at hrun
        cases hst : stepFifoEv s (t2[p2]'hp) with
        | none => simp [hst] at hrun
        | some s' =>
          simp only [hst, Option.bind_some] at hrun
          exact .step2 hp (kahnTagEnabled_of_stepFifoEv hm hst)
            (staticWave_of_runRelWave_aux t0 t1 t2 rest p0 p1 (p2 + 1) s' sEnd
              h0 h1 (by omega) (stateMatches_step2 hp hm hst) hrun)
      · rw [List.drop_eq_nil_iff.mpr (show t2.length ≤ p2 by omega)] at hrun
        cases hrun

private theorem staticWave_of_runRelWave {t0 t1 t2 : List CommTag} {w : List (Fin 3)}
    {sEnd : FifoEvState}
    (hrun : runRelWave t0 t1 t2 w ⟨8, 8, 0, 0, 0, 0, 0⟩ = some sEnd) :
    StaticWave t0 t1 t2 w (0, 0, 0) (t0.length, t1.length, t2.length) :=
  staticWave_of_runRelWave_aux t0 t1 t2 w 0 0 0 ⟨8, 8, 0, 0, 0, 0, 0⟩ sEnd
    (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
    ⟨fun f => by rcases fin4_cases' f with rfl | rfl | rfl | rfl <;> rfl,
     fun b => by rcases fin3_cases' b with rfl | rfl | rfl <;> rfl⟩
    (by simpa using hrun)

/-! ## 2. Phase-by-Phase Non-Local Wave for `(c0NlAll, c1NlAll, c2NlAll)` -/

private def nlWaveStageA : List (Fin 3) :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def nlWaveInit : List (Fin 3) :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2,
   2, 2, 2, 2]

private def nlWaveLadderRound : List (Fin 3) :=
  [0, 1, 1, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 1, 1, 0, 0, 1, 1, 1, 0, 0, 1, 1, 1, 0, 0, 1, 1, 1,
   0, 0, 1, 1, 1, 0, 0, 1, 1, 1, 0, 1, 2, 1, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 0, 1, 2, 1,
   1, 0, 0, 1, 2, 1, 1, 0, 0, 1, 2, 1, 1, 0, 0, 1, 2, 1, 1, 0, 0, 1, 2, 1, 1, 0, 0, 1, 2, 1,
   1, 0, 0, 1, 2, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0,
   2, 0, 0, 1, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 2, 1, 1, 2, 1, 1, 2, 1, 1, 2, 1, 1, 2, 1,
   1, 2, 1, 1, 2, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1,
   1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2]

private def nlWaveFswSgInit : List (Fin 3) :=
  [0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0,
   0, 1, 1, 0, 1, 2, 2, 1, 1, 2, 1, 1, 2, 1, 1, 2, 1, 1, 2, 1, 1, 2, 1, 1, 2, 1, 1, 2, 1, 1,
   2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 1]

private def nlWaveSgPairFull : List (Fin 3) :=
  [1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 0, 0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 0, 0,
   1, 1, 2, 2, 2, 2, 2, 2, 2, 2]

private def nlWaveSgPairLast : List (Fin 3) :=
  [1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 0, 0, 1, 1, 1, 1, 1, 0, 1, 0, 0, 2, 2, 2, 2, 2, 2]

private def nlWaveFin : List (Fin 3) :=
  [2, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2,
   2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0]

private theorem relWave_stageA :
    runRelWave c0NlStageA [] [] nlWaveStageA ⟨8, 8, 0, 0, 0, 0, 0⟩ =
      some ⟨0, 0, 0, 0, 1, 0, 0⟩ := by
  decide

private theorem relWave_init :
    runRelWave c0NlStageBInit c1NlStart c2NlStart nlWaveInit ⟨0, 0, 0, 0, 1, 0, 0⟩ =
      some ⟨0, 0, 0, 0, 1, 0, 0⟩ := by
  decide

private theorem relWave_lr1 :
    runRelWave (c0NlLadderRound 1) c1NlLadderRound (c2NlLadderRound 1) nlWaveLadderRound
      ⟨0, 0, 0, 0, 1, 0, 0⟩ = some ⟨0, 0, 0, 0, 1, 0, 0⟩ := by
  decide

private theorem relWave_lr2 :
    runRelWave (c0NlLadderRound 2) c1NlLadderRound (c2NlLadderRound 2) nlWaveLadderRound
      ⟨0, 0, 0, 0, 1, 0, 0⟩ = some ⟨0, 0, 0, 0, 1, 0, 0⟩ := by
  decide

private theorem relWave_fswSgInit :
    runRelWave c0NlFswSgInit c1NlFswSgInit c2NlFswSgInit nlWaveFswSgInit
      ⟨0, 0, 0, 0, 1, 0, 0⟩ = some ⟨0, 0, 0, 0, 1, 0, 0⟩ := by
  decide

private theorem relWave_sgPairFull :
    runRelWave (c0NlSgFull ++ c0NlSgFull) (c1NlSgFull ++ c1NlSgFull) c2NlSgPairFull
      nlWaveSgPairFull ⟨0, 0, 0, 0, 1, 0, 0⟩ = some ⟨0, 0, 0, 0, 1, 0, 0⟩ := by
  decide

private theorem relWave_sgPairLast :
    runRelWave (c0NlSgFull ++ c0NlSgLast) (c1NlSgFull ++ c1NlSgLast) c2NlSgPairLast
      nlWaveSgPairLast ⟨0, 0, 0, 0, 1, 0, 0⟩ = some ⟨0, 0, 1, 0, 1, 0, 0⟩ := by
  decide

private theorem relWave_fin :
    runRelWave (c0NlStageBFin ++ c0NlStageC) [] c2NlFin nlWaveFin
      ⟨0, 0, 1, 0, 1, 0, 0⟩ = some ⟨0, 0, 8, 1, 1, 0, 0⟩ := by
  decide

private theorem flatten_replicate_19 {α : Type} (l : List α) :
    (List.replicate 19 l).flatten = (List.replicate 9 (l ++ l)).flatten ++ l := by
  have hPair : ∀ k, (List.replicate (2 * k) l).flatten = (List.replicate k (l ++ l)).flatten := by
    intro k
    induction k with
    | zero => rfl
    | succ m ih =>
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, List.replicate_succ, List.replicate_succ,
        List.flatten_cons, List.flatten_cons, List.replicate_succ, List.flatten_cons, ih,
        List.append_assoc]
  rw [show (19 : Nat) = 18 + 1 by omega, List.replicate_succ', List.flatten_append,
    List.flatten_singleton, show (18 : Nat) = 2 * 9 by omega, hPair 9]

private theorem ofFn_const_eq' {α : Type} (n : Nat) (x : α) :
    (List.ofFn fun _ : Fin n => x) = List.replicate n x := by
  apply List.ext_getElem <;> simp

private noncomputable def nlWaveAll : List (Fin 3) :=
  ((((((nlWaveStageA ++ nlWaveInit) ++ (List.replicate 255 nlWaveLadderRound).flatten) ++
    nlWaveFswSgInit) ++ (List.replicate 9 nlWaveSgPairFull).flatten) ++
    nlWaveSgPairLast) ++ nlWaveFin)

private theorem nlWaveAll_staticWave :
    StaticWave c0NlAll c1NlAll c2NlAll nlWaveAll (0, 0, 0)
      (c0NlAll.length, c1NlAll.length, c2NlAll.length) := by
  apply staticWave_of_runRelWave (sEnd := ⟨0, 0, 8, 1, 1, 0, 0⟩)
  have hLr : runRelWave
      (List.ofFn fun r : Fin 255 => c0NlLadderRound (ladderEvFin3 r.val)).flatten
      (List.replicate 255 c1NlLadderRound).flatten
      (List.ofFn fun r : Fin 255 => c2NlLadderRound (ladderEvFin3 r.val)).flatten
      (List.replicate 255 nlWaveLadderRound).flatten ⟨0, 0, 0, 0, 1, 0, 0⟩ =
      some ⟨0, 0, 0, 0, 1, 0, 0⟩ := by
    have h1Eq : (List.ofFn fun _ : Fin 255 => c1NlLadderRound).flatten =
        (List.replicate 255 c1NlLadderRound).flatten :=
      congrArg List.flatten (ofFn_const_eq' 255 c1NlLadderRound)
    have hOf : runRelWave
        (List.ofFn fun r : Fin 255 => c0NlLadderRound (ladderEvFin3 r.val)).flatten
        (List.ofFn fun _ : Fin 255 => c1NlLadderRound).flatten
        (List.ofFn fun r : Fin 255 => c2NlLadderRound (ladderEvFin3 r.val)).flatten
        (List.replicate 255 nlWaveLadderRound).flatten ⟨0, 0, 0, 0, 1, 0, 0⟩ =
        some ⟨0, 0, 0, 0, 1, 0, 0⟩ :=
      runRelWave_ofFn
        (f0 := fun r => c0NlLadderRound (ladderEvFin3 r))
        (f1 := fun _ => c1NlLadderRound)
        (f2 := fun r => c2NlLadderRound (ladderEvFin3 r))
        fun i _ => by
          unfold ladderEvFin3
          split
          · exact relWave_lr1
          · exact relWave_lr2
    rw [← h1Eq]
    exact hOf
  have hSg9 := runRelWave_replicate 9 relWave_sgPairFull
  have hAll :=
    runRelWave_append
      (runRelWave_append
        (runRelWave_append
          (runRelWave_append
            (runRelWave_append (runRelWave_append relWave_stageA relWave_init) hLr)
            relWave_fswSgInit)
          hSg9)
        relWave_sgPairLast)
      relWave_fin
  have h0 : c0NlAll =
      ((((((c0NlStageA ++ c0NlStageBInit) ++
        (List.ofFn fun r : Fin 255 => c0NlLadderRound (ladderEvFin3 r.val)).flatten) ++
        c0NlFswSgInit) ++ (List.replicate 9 (c0NlSgFull ++ c0NlSgFull)).flatten) ++
        (c0NlSgFull ++ c0NlSgLast)) ++ (c0NlStageBFin ++ c0NlStageC)) := by
    unfold c0NlAll
    rw [flatten_replicate_19 c0NlSgFull]
    simp only [List.append_assoc]
  have h1 : c1NlAll =
      (((((([] ++ c1NlStart) ++ (List.replicate 255 c1NlLadderRound).flatten) ++
        c1NlFswSgInit) ++ (List.replicate 9 (c1NlSgFull ++ c1NlSgFull)).flatten) ++
        (c1NlSgFull ++ c1NlSgLast)) ++ []) := by
    unfold c1NlAll
    rw [flatten_replicate_19 c1NlSgFull]
    simp only [List.nil_append, List.append_nil, List.append_assoc]
  have h2 : c2NlAll =
      (((((([] ++ c2NlStart) ++
        (List.ofFn fun r : Fin 255 => c2NlLadderRound (ladderEvFin3 r.val)).flatten) ++
        c2NlFswSgInit) ++ (List.replicate 9 c2NlSgPairFull).flatten) ++
        c2NlSgPairLast) ++ c2NlFin) := by
    unfold c2NlAll
    simp only [List.nil_append, List.append_assoc]
  unfold nlWaveAll
  rw [h0, h1, h2]
  exact hAll

/-! ## 3. Lifting Non-Local `StaticWave` to Full `(c0Tags, c1Tags, c2Tags)` -/

private theorem countPush_eq_nl (ts : List CommTag) (f : FifoId) (p : Nat) :
    countPush ts f p = countPush (nonLoc ts) f (nonLocBefore ts p) :=
  count_take_eq_nonLoc ts (fun h => by cases h) p

private theorem countPop_eq_nl (ts : List CommTag) (f : FifoId) (p : Nat) :
    countPop ts f p = countPop (nonLoc ts) f (nonLocBefore ts p) :=
  count_take_eq_nonLoc ts (fun h => by cases h) p

private theorem countSetEv_eq_nl (ts : List CommTag) (b : Fin 3) (p : Nat) :
    countSetEv ts b p = countSetEv (nonLoc ts) b (nonLocBefore ts p) :=
  count_take_eq_nonLoc ts (fun h => by cases h) p

private theorem countClrEv_eq_nl (ts : List CommTag) (b : Fin 3) (p : Nat) :
    countClrEv ts b p = countClrEv (nonLoc ts) b (nonLocBefore ts p) :=
  count_take_eq_nonLoc ts (fun h => by cases h) p

private theorem kahnTagEnabled_eq_nl (t0 t1 t2 : List CommTag) (p0 p1 p2 : Nat) (tag : CommTag) :
    kahnTagEnabled t0 t1 t2 p0 p1 p2 tag =
      kahnTagEnabled (nonLoc t0) (nonLoc t1) (nonLoc t2)
        (nonLocBefore t0 p0) (nonLocBefore t1 p1) (nonLocBefore t2 p2) tag := by
  cases tag with
  | push f =>
    simp only [kahnTagEnabled]
    rw [countPush_eq_nl t0, countPush_eq_nl t1, countPush_eq_nl t2,
      countPop_eq_nl t0, countPop_eq_nl t1, countPop_eq_nl t2]
  | pop f =>
    simp only [kahnTagEnabled]
    rw [countPush_eq_nl t0, countPush_eq_nl t1, countPush_eq_nl t2,
      countPop_eq_nl t0, countPop_eq_nl t1, countPop_eq_nl t2]
  | waitEv b =>
    simp only [kahnTagEnabled]
    rw [countSetEv_eq_nl t0, countSetEv_eq_nl t1, countSetEv_eq_nl t2,
      countClrEv_eq_nl t0, countClrEv_eq_nl t1, countClrEv_eq_nl t2]
  | _ => rfl

private theorem drainLocals0 (t0 t1 t2 : List CommTag) (p0 p1 p2 : Nat) (hp0 : p0 ≤ t0.length) :
    ∃ p0' w, p0 ≤ p0' ∧ p0' ≤ t0.length ∧
      nonLocBefore t0 p0' = nonLocBefore t0 p0 ∧
      StaticWave t0 t1 t2 w (p0, p1, p2) (p0', p1, p2) ∧
      (∀ hp : p0' < t0.length, t0[p0']'hp ≠ .local) := by
  suffices ∀ n p0, t0.length - p0 = n → p0 ≤ t0.length →
      ∃ p0' w, p0 ≤ p0' ∧ p0' ≤ t0.length ∧
        nonLocBefore t0 p0' = nonLocBefore t0 p0 ∧
        StaticWave t0 t1 t2 w (p0, p1, p2) (p0', p1, p2) ∧
        (∀ hp : p0' < t0.length, t0[p0']'hp ≠ .local) from
    this (t0.length - p0) p0 rfl hp0
  intro n
  induction n with
  | zero =>
    intro p0 hEq hle
    exact ⟨p0, [], Nat.le_refl _, hle, rfl, .nil _, fun hp => by omega⟩
  | succ k ih =>
    intro p0 hEq hle
    have hp : p0 < t0.length := by omega
    by_cases hloc : t0[p0]'hp = .local
    · obtain ⟨p0', w, h1, h2, hnl, hw, hne⟩ := ih (p0 + 1) (by omega) (by omega)
      have hnlStep : nonLocBefore t0 (p0 + 1) = nonLocBefore t0 p0 := by
        rw [nonLocBefore_succ t0 hp, hloc]
        simp
      refine ⟨p0', 0 :: w, by omega, h2, hnl.trans hnlStep,
        .step0 hp (by rw [hloc]; trivial) hw, hne⟩
    · exact ⟨p0, [], Nat.le_refl _, hle, rfl, .nil _, fun _ => hloc⟩

private theorem drainLocals1 (t0 t1 t2 : List CommTag) (p0 p1 p2 : Nat) (hp1 : p1 ≤ t1.length) :
    ∃ p1' w, p1 ≤ p1' ∧ p1' ≤ t1.length ∧
      nonLocBefore t1 p1' = nonLocBefore t1 p1 ∧
      StaticWave t0 t1 t2 w (p0, p1, p2) (p0, p1', p2) ∧
      (∀ hp : p1' < t1.length, t1[p1']'hp ≠ .local) := by
  suffices ∀ n p1, t1.length - p1 = n → p1 ≤ t1.length →
      ∃ p1' w, p1 ≤ p1' ∧ p1' ≤ t1.length ∧
        nonLocBefore t1 p1' = nonLocBefore t1 p1 ∧
        StaticWave t0 t1 t2 w (p0, p1, p2) (p0, p1', p2) ∧
        (∀ hp : p1' < t1.length, t1[p1']'hp ≠ .local) from
    this (t1.length - p1) p1 rfl hp1
  intro n
  induction n with
  | zero =>
    intro p1 hEq hle
    exact ⟨p1, [], Nat.le_refl _, hle, rfl, .nil _, fun hp => by omega⟩
  | succ k ih =>
    intro p1 hEq hle
    have hp : p1 < t1.length := by omega
    by_cases hloc : t1[p1]'hp = .local
    · obtain ⟨p1', w, h1, h2, hnl, hw, hne⟩ := ih (p1 + 1) (by omega) (by omega)
      have hnlStep : nonLocBefore t1 (p1 + 1) = nonLocBefore t1 p1 := by
        rw [nonLocBefore_succ t1 hp, hloc]
        simp
      refine ⟨p1', 1 :: w, by omega, h2, hnl.trans hnlStep,
        .step1 hp (by rw [hloc]; trivial) hw, hne⟩
    · exact ⟨p1, [], Nat.le_refl _, hle, rfl, .nil _, fun _ => hloc⟩

private theorem drainLocals2 (t0 t1 t2 : List CommTag) (p0 p1 p2 : Nat) (hp2 : p2 ≤ t2.length) :
    ∃ p2' w, p2 ≤ p2' ∧ p2' ≤ t2.length ∧
      nonLocBefore t2 p2' = nonLocBefore t2 p2 ∧
      StaticWave t0 t1 t2 w (p0, p1, p2) (p0, p1, p2') ∧
      (∀ hp : p2' < t2.length, t2[p2']'hp ≠ .local) := by
  suffices ∀ n p2, t2.length - p2 = n → p2 ≤ t2.length →
      ∃ p2' w, p2 ≤ p2' ∧ p2' ≤ t2.length ∧
        nonLocBefore t2 p2' = nonLocBefore t2 p2 ∧
        StaticWave t0 t1 t2 w (p0, p1, p2) (p0, p1, p2') ∧
        (∀ hp : p2' < t2.length, t2[p2']'hp ≠ .local) from
    this (t2.length - p2) p2 rfl hp2
  intro n
  induction n with
  | zero =>
    intro p2 hEq hle
    exact ⟨p2, [], Nat.le_refl _, hle, rfl, .nil _, fun hp => by omega⟩
  | succ k ih =>
    intro p2 hEq hle
    have hp : p2 < t2.length := by omega
    by_cases hloc : t2[p2]'hp = .local
    · obtain ⟨p2', w, h1, h2, hnl, hw, hne⟩ := ih (p2 + 1) (by omega) (by omega)
      have hnlStep : nonLocBefore t2 (p2 + 1) = nonLocBefore t2 p2 := by
        rw [nonLocBefore_succ t2 hp, hloc]
        simp
      refine ⟨p2', 2 :: w, by omega, h2, hnl.trans hnlStep,
        .step2 hp (by rw [hloc]; trivial) hw, hne⟩
    · exact ⟨p2, [], Nat.le_refl _, hle, rfl, .nil _, fun _ => hloc⟩

private theorem lt_length_of_nonLocBefore_lt (ts : List CommTag) {p : Nat}
    (h : nonLocBefore ts p < (nonLoc ts).length) : p < ts.length := by
  by_cases hlt : p < ts.length
  · exact hlt
  · have := nonLocBefore_end ts (Nat.le_of_not_lt hlt)
    omega

private theorem staticWave_lift_nonLoc_aux (t0 t1 t2 : List CommTag)
    {wNl : List (Fin 3)} {s0 sEnd : Nat × Nat × Nat}
    (hW : StaticWave (nonLoc t0) (nonLoc t1) (nonLoc t2) wNl s0 sEnd)
    (hEnd : sEnd = ((nonLoc t0).length, (nonLoc t1).length, (nonLoc t2).length)) :
    ∀ p0 p1 p2, p0 ≤ t0.length → p1 ≤ t1.length → p2 ≤ t2.length →
      nonLocBefore t0 p0 = s0.1 → nonLocBefore t1 p1 = s0.2.1 → nonLocBefore t2 p2 = s0.2.2 →
      ∃ wFull, StaticWave t0 t1 t2 wFull (p0, p1, p2) (t0.length, t1.length, t2.length) := by
  induction hW with
  | nil s =>
    intro p0 p1 p2 h0 h1 h2 hn0 hn1 hn2
    have hE0 : s.1 = (nonLoc t0).length := congrArg Prod.fst hEnd
    have hE1 : s.2.1 = (nonLoc t1).length := congrArg (fun x => x.2.1) hEnd
    have hE2 : s.2.2 = (nonLoc t2).length := congrArg (fun x => x.2.2) hEnd
    obtain ⟨p0', w0, _, h0', he0, hw0, hne0⟩ := drainLocals0 t0 t1 t2 p0 p1 p2 h0
    obtain ⟨p1', w1, _, h1', he1, hw1, hne1⟩ := drainLocals1 t0 t1 t2 p0' p1 p2 h1
    obtain ⟨p2', w2, _, h2', he2, hw2, hne2⟩ := drainLocals2 t0 t1 t2 p0' p1' p2 h2
    have hEq0 : p0' = t0.length := by
      by_cases hlt : p0' < t0.length
      · obtain ⟨hq, _⟩ := nonLoc_getElem_of_ne_local t0 hlt (hne0 hlt)
        omega
      · omega
    have hEq1 : p1' = t1.length := by
      by_cases hlt : p1' < t1.length
      · obtain ⟨hq, _⟩ := nonLoc_getElem_of_ne_local t1 hlt (hne1 hlt)
        omega
      · omega
    have hEq2 : p2' = t2.length := by
      by_cases hlt : p2' < t2.length
      · obtain ⟨hq, _⟩ := nonLoc_getElem_of_ne_local t2 hlt (hne2 hlt)
        omega
      · omega
    subst hEq0 hEq1 hEq2
    exact ⟨w0 ++ w1 ++ w2, (hw0.trans hw1).trans hw2⟩
  | @step0 q0 q1 q2 _ _ hp hen _ ih =>
    intro p0 p1 p2 h0 h1 h2 hn0 hn1 hn2
    dsimp only at hn0 hn1 hn2
    obtain ⟨p0', w0, _, h0', he0, hw0, hne0⟩ := drainLocals0 t0 t1 t2 p0 p1 p2 h0
    have hlt : p0' < t0.length := lt_length_of_nonLocBefore_lt t0 (by omega)
    obtain ⟨hq, hGet⟩ := nonLoc_getElem_of_ne_local t0 hlt (hne0 hlt)
    have hTagEq : t0[p0']'hlt = (nonLoc t0)[q0]'hp := by
      rw [← hGet]
      congr 1
      omega
    have hen' : kahnTagEnabled t0 t1 t2 p0' p1 p2 (t0[p0']'hlt) := by
      rw [kahnTagEnabled_eq_nl, hTagEq, he0, hn0, hn1, hn2]
      exact hen
    have hnlNext : nonLocBefore t0 (p0' + 1) = q0 + 1 := by
      rw [nonLocBefore_succ t0 hlt, bne_iff_ne.mpr (hne0 hlt)]
      simp only [↓reduceIte]
      omega
    obtain ⟨wRest, hwRest⟩ := ih hEnd (p0' + 1) p1 p2 (by omega) h1 h2 hnlNext hn1 hn2
    exact ⟨w0 ++ (0 :: wRest), hw0.trans (.step0 hlt hen' hwRest)⟩
  | @step1 q0 q1 q2 _ _ hp hen _ ih =>
    intro p0 p1 p2 h0 h1 h2 hn0 hn1 hn2
    dsimp only at hn0 hn1 hn2
    obtain ⟨p1', w1, _, h1', he1, hw1, hne1⟩ := drainLocals1 t0 t1 t2 p0 p1 p2 h1
    have hlt : p1' < t1.length := lt_length_of_nonLocBefore_lt t1 (by omega)
    obtain ⟨hq, hGet⟩ := nonLoc_getElem_of_ne_local t1 hlt (hne1 hlt)
    have hTagEq : t1[p1']'hlt = (nonLoc t1)[q1]'hp := by
      rw [← hGet]
      congr 1
      omega
    have hen' : kahnTagEnabled t0 t1 t2 p0 p1' p2 (t1[p1']'hlt) := by
      rw [kahnTagEnabled_eq_nl, hTagEq, hn0, he1, hn1, hn2]
      exact hen
    have hnlNext : nonLocBefore t1 (p1' + 1) = q1 + 1 := by
      rw [nonLocBefore_succ t1 hlt, bne_iff_ne.mpr (hne1 hlt)]
      simp only [↓reduceIte]
      omega
    obtain ⟨wRest, hwRest⟩ := ih hEnd p0 (p1' + 1) p2 h0 (by omega) h2 hn0 hnlNext hn2
    exact ⟨w1 ++ (1 :: wRest), hw1.trans (.step1 hlt hen' hwRest)⟩
  | @step2 q0 q1 q2 _ _ hp hen _ ih =>
    intro p0 p1 p2 h0 h1 h2 hn0 hn1 hn2
    dsimp only at hn0 hn1 hn2
    obtain ⟨p2', w2, _, h2', he2, hw2, hne2⟩ := drainLocals2 t0 t1 t2 p0 p1 p2 h2
    have hlt : p2' < t2.length := lt_length_of_nonLocBefore_lt t2 (by omega)
    obtain ⟨hq, hGet⟩ := nonLoc_getElem_of_ne_local t2 hlt (hne2 hlt)
    have hTagEq : t2[p2']'hlt = (nonLoc t2)[q2]'hp := by
      rw [← hGet]
      congr 1
      omega
    have hen' : kahnTagEnabled t0 t1 t2 p0 p1 p2' (t2[p2']'hlt) := by
      rw [kahnTagEnabled_eq_nl, hTagEq, hn0, hn1, he2, hn2]
      exact hen
    have hnlNext : nonLocBefore t2 (p2' + 1) = q2 + 1 := by
      rw [nonLocBefore_succ t2 hlt, bne_iff_ne.mpr (hne2 hlt)]
      simp only [↓reduceIte]
      omega
    obtain ⟨wRest, hwRest⟩ := ih hEnd p0 p1 (p2' + 1) h0 h1 (by omega) hn0 hn1 hnlNext
    exact ⟨w2 ++ (2 :: wRest), hw2.trans (.step2 hlt hen' hwRest)⟩

private theorem x25519_full_wave_exists :
    ∃ w : List (Fin 3), StaticWave c0Tags c1Tags c2Tags w (0, 0, 0)
      (c0Tags.length, c1Tags.length, c2Tags.length) := by
  have hNl : StaticWave (nonLoc c0Tags) (nonLoc c1Tags) (nonLoc c2Tags) nlWaveAll (0, 0, 0)
      ((nonLoc c0Tags).length, (nonLoc c1Tags).length, (nonLoc c2Tags).length) := by
    rw [nonLoc_c0Tags, nonLoc_c1Tags, nonLoc_c2Tags]
    exact nlWaveAll_staticWave
  exact staticWave_lift_nonLoc_aux c0Tags c1Tags c2Tags hNl rfl 0 0 0
    (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) rfl rfl rfl

/-! ## 4. Clock/Halt Pin Lemmas & `StaticKahn3` Instantiation -/

private theorem c0RefStageC_len : c0RefStageC.length = 7 := rfl

private theorem c0RefStageB_cons :
    ∃ rest, c0RefStageB = (0x0b72#32, .readClk 0#30) :: rest := by
  have h0 : ∃ r0, c0RefStageBInit = (0x0b72#32, .readClk 0#30) :: r0 := by
    unfold c0RefStageBInit c0StageBInitEvs
    exact ⟨_, rfl⟩
  obtain ⟨r0, hr0⟩ := h0
  unfold c0RefStageB
  rw [hr0]
  exact ⟨_, rfl⟩

private theorem c0RefStageB_pos : 0 < c0RefStageB.length := by
  obtain ⟨rest, h⟩ := c0RefStageB_cons
  rw [h]
  exact Nat.zero_lt_succ _

private theorem c0RefAB_len :
    (c0RefStageA ++ c0RefStageB).length = c0RefStageA.length + c0RefStageB.length :=
  List.length_append

private theorem c0RefAll_len :
    c0RefAll.length = c0RefStageA.length + c0RefStageB.length + 7 := by
  have h1 : c0RefAll.length = (c0RefStageA ++ c0RefStageB).length + c0RefStageC.length :=
    List.length_append
  rw [h1, c0RefAB_len, c0RefStageC_len]

private theorem c0Tags_len_eq :
    c0Tags.length = c0RefStageA.length + c0RefStageB.length + 7 := by
  have h1 : c0Tags.length = c0RefAll.length := List.length_map ..
  rw [h1, c0RefAll_len]

private theorem lt_of_eq_add7 {a b n : Nat} (h : n = a + b + 7) : a + b < n := by omega
private theorem lt_of_pos_add7 {a b n : Nat} (hb : 0 < b) (h : n = a + b + 7) : a < n := by omega
private theorem lt_add_of_pos' {a b : Nat} (hb : 0 < b) : a < a + b := by omega
private theorem pos_of_eq_add7 {a b n : Nat} (h : n = a + b + 7) : 0 < n := by omega
private theorem sub1_lt_of_eq_add7 {a b n m : Nat} (h1 : n = a + b + 7) (h2 : m = a + b + 7) :
    n - 1 < m := by omega
private theorem sub1_eq_add6 {a b n k : Nat} (h1 : n = a + b + 7) (h2 : k = a + b) :
    n - 1 = k + 6 := by omega
private theorem eq_add_zero_of_eq {a b k : Nat} (h : k = a + b) : a + b = k + 0 := by omega

private theorem c0IdxClk0_lt_refAll : c0RefStageA.length < c0RefAll.length :=
  lt_of_pos_add7 c0RefStageB_pos c0RefAll_len

private theorem c0IdxClk1_lt_refAll : c0RefStageA.length + c0RefStageB.length < c0RefAll.length :=
  lt_of_eq_add7 c0RefAll_len

private theorem c0IdxClk0_lt_tags : c0RefStageA.length < c0Tags.length :=
  lt_of_pos_add7 c0RefStageB_pos c0Tags_len_eq

private theorem c0IdxClk1_lt_tags : c0RefStageA.length + c0RefStageB.length < c0Tags.length :=
  lt_of_eq_add7 c0Tags_len_eq

private theorem c0Tags_pos : 0 < c0Tags.length :=
  pos_of_eq_add7 c0Tags_len_eq

private theorem c0Tags_last_lt_tags : c0Tags.length - 1 < c0Tags.length :=
  Nat.sub_lt c0Tags_pos (by decide)

private theorem c0Tags_last_lt_refAll : c0Tags.length - 1 < c0RefAll.length :=
  sub1_lt_of_eq_add7 c0Tags_len_eq c0RefAll_len

private theorem list_getElem_eq_of_eq {α : Type} {l₁ l₂ : List α} (hl : l₁ = l₂)
    (i : Nat) (h1 : i < l₁.length) (h2 : i < l₂.length) :
    l₁[i]'h1 = l₂[i]'h2 := by
  subst hl; rfl

private theorem list_getElem_map_eq {α β : Type} (f : α → β) (l : List α) (i : Nat)
    (h1 : i < (l.map f).length) (h2 : i < l.length) :
    (l.map f)[i]'h1 = f (l[i]'h2) :=
  List.getElem_map ..

private theorem list_getElem_append_right_eq {α : Type} (xs ys : List α) (k : Nat) {i : Nat}
    (hi : i < (xs ++ ys).length) (hk : k < ys.length) (heq : i = xs.length + k) :
    (xs ++ ys)[i]'hi = ys[k]'hk := by
  subst heq
  rw [List.getElem_append_right (Nat.le_add_right _ _)]
  simp only [Nat.add_sub_cancel_left]

private theorem c0Tags_def : c0Tags = c0RefAll.map (fun e => evToTag e.2) := rfl
private theorem c0Pcs_def : c0Pcs = c0RefAll.map Prod.fst := rfl
private theorem c0RefAll_def : c0RefAll = (c0RefStageA ++ c0RefStageB) ++ c0RefStageC := rfl

private theorem getElem_c0Tags (i : Nat) (h1 : i < c0Tags.length) (h2 : i < c0RefAll.length) :
    c0Tags[i]'h1 = evToTag (c0RefAll[i]'h2).2 :=
  (list_getElem_eq_of_eq c0Tags_def i h1 (by rw [← c0Tags_def]; exact h1)).trans
    (list_getElem_map_eq (fun e => evToTag e.2) c0RefAll i _ h2)

private theorem getElem_c0Pcs (i : Nat) (h1 : i < c0Pcs.length) (h2 : i < c0RefAll.length) :
    c0Pcs[i]'h1 = (c0RefAll[i]'h2).1 :=
  (list_getElem_eq_of_eq c0Pcs_def i h1 (by rw [← c0Pcs_def]; exact h1)).trans
    (list_getElem_map_eq Prod.fst c0RefAll i _ h2)

private theorem c0Tags_getElem_clk0 :
    c0Tags[c0RefStageA.length]'c0IdxClk0_lt_tags = .readClk := by
  have h0 : c0RefAll[c0RefStageA.length]'c0IdxClk0_lt_refAll = (0x0b72#32, .readClk 0#30) := by
    obtain ⟨rest, hB⟩ := c0RefStageB_cons
    have hEq : c0RefAll = c0RefStageA ++ ((0x0b72#32, .readClk 0#30) :: (rest ++ c0RefStageC)) := by
      have h1 : c0RefAll = c0RefStageA ++ (c0RefStageB ++ c0RefStageC) :=
        c0RefAll_def.trans (List.append_assoc c0RefStageA c0RefStageB c0RefStageC)
      rw [h1, hB]
      rfl
    have hlt' : c0RefStageA.length <
        (c0RefStageA ++ ((0x0b72#32, .readClk 0#30) :: (rest ++ c0RefStageC))).length := by
      rw [← hEq]; exact c0IdxClk0_lt_refAll
    exact (list_getElem_eq_of_eq hEq c0RefStageA.length c0IdxClk0_lt_refAll hlt').trans
      (list_getElem_append_right_eq c0RefStageA ((0x0b72#32, .readClk 0#30) :: (rest ++
        c0RefStageC))
        0 hlt' (Nat.zero_lt_succ _) (Nat.add_zero c0RefStageA.length).symm)
  exact (getElem_c0Tags c0RefStageA.length c0IdxClk0_lt_tags c0IdxClk0_lt_refAll).trans <|
    (congrArg (fun e => evToTag e.2) h0).trans rfl

private theorem list_lt_of_eq {α : Type} {l₁ l₂ : List α} (hl : l₁ = l₂) {i : Nat}
    (h : i < l₁.length) : i < l₂.length := hl ▸ h

private theorem eq_trans_evToTag {t t' : CommTag} {e₁ e₂ : BitVec 32 × CommEvent}
    (h1 : t = evToTag e₁.2) (h2 : e₁ = e₂) (h3 : evToTag e₂.2 = t') : t = t' := by
  subst h2; exact h1.trans h3

private theorem c0Tags_getElem_clk1 :
    @GetElem.getElem (List CommTag) Nat CommTag (fun xs i => i < xs.length) _ c0Tags
      (c0RefStageA.length + c0RefStageB.length) c0IdxClk1_lt_tags = .readClk := by
  have hlt' : c0RefStageA.length + c0RefStageB.length <
      ((c0RefStageA ++ c0RefStageB) ++ c0RefStageC).length :=
    list_lt_of_eq c0RefAll_def c0IdxClk1_lt_refAll
  have h1 : @GetElem.getElem (List (BitVec 32 × CommEvent)) Nat (BitVec 32 × CommEvent)
      (fun xs i => i < xs.length) _ c0RefAll (c0RefStageA.length + c0RefStageB.length)
      c0IdxClk1_lt_refAll = (0x0eec#32, .readClk 0#30) :=
    (list_getElem_eq_of_eq c0RefAll_def (c0RefStageA.length + c0RefStageB.length)
      c0IdxClk1_lt_refAll hlt').trans <|
      (list_getElem_append_right_eq (c0RefStageA ++ c0RefStageB) c0RefStageC 0 hlt'
        (by rw [c0RefStageC_len]; decide) (eq_add_zero_of_eq c0RefAB_len)).trans rfl
  exact eq_trans_evToTag
    (getElem_c0Tags (c0RefStageA.length + c0RefStageB.length) c0IdxClk1_lt_tags c0IdxClk1_lt_refAll)
    h1 rfl

private theorem c0RefAll_getElem_last :
    @GetElem.getElem (List (BitVec 32 × CommEvent)) Nat (BitVec 32 × CommEvent)
      (fun xs i => i < xs.length) _ c0RefAll (c0Tags.length - 1) c0Tags_last_lt_refAll =
      (0x0ef8#32, .halt) := by
  have hlt' : c0Tags.length - 1 < ((c0RefStageA ++ c0RefStageB) ++ c0RefStageC).length :=
    list_lt_of_eq c0RefAll_def c0Tags_last_lt_refAll
  exact (list_getElem_eq_of_eq c0RefAll_def (c0Tags.length - 1) c0Tags_last_lt_refAll hlt').trans <|
    (list_getElem_append_right_eq (c0RefStageA ++ c0RefStageB) c0RefStageC 6 hlt'
      (by rw [c0RefStageC_len]; decide) (sub1_eq_add6 c0Tags_len_eq c0RefAB_len)).trans rfl

private theorem c0Tags_getElem_last :
    @GetElem.getElem (List CommTag) Nat CommTag (fun xs i => i < xs.length) _ c0Tags
      (c0Tags.length - 1) c0Tags_last_lt_tags = .halt :=
  eq_trans_evToTag
    (getElem_c0Tags (c0Tags.length - 1) c0Tags_last_lt_tags c0Tags_last_lt_refAll)
    c0RefAll_getElem_last rfl

private theorem c0Pcs_last_lt_pcs : c0Tags.length - 1 < c0Pcs.length :=
  Nat.lt_of_lt_of_eq c0Tags_last_lt_tags c0Pcs_len.symm

private theorem c0Pcs_getElem_last :
    @GetElem.getElem (List (BitVec 32)) Nat (BitVec 32) (fun xs i => i < xs.length) _ c0Pcs
      (c0Tags.length - 1) c0Pcs_last_lt_pcs = 0x0ef8#32 :=
  (getElem_c0Pcs (c0Tags.length - 1) c0Pcs_last_lt_pcs c0Tags_last_lt_refAll).trans <|
    congrArg Prod.fst c0RefAll_getElem_last

private theorem eq_of_nonLocBefore_eq {ts : List CommTag} {i j : Nat}
    (hi : i < ts.length) (hj : j < ts.length)
    (hni : ts[i]'hi ≠ .local) (hnj : ts[j]'hj ≠ .local)
    (heq : nonLocBefore ts i = nonLocBefore ts j) : i = j := by
  by_cases hlt : i < j
  · have h1 := nonLocBefore_succ ts hi
    have h2 := nonLocBefore_mono ts (show i + 1 ≤ j by omega)
    simp only [bne_iff_ne.mpr hni, ↓reduceIte] at h1
    omega
  · by_cases hgt : j < i
    · have h1 := nonLocBefore_succ ts hj
      have h2 := nonLocBefore_mono ts (show j + 1 ≤ i by omega)
      simp only [bne_iff_ne.mpr hnj, ↓reduceIte] at h1
      omega
    · omega

private theorem nonLocBefore_c0_clk0 : nonLocBefore c0Tags c0RefStageA.length = 17 := by
  have hTake : c0Tags.take c0RefStageA.length = c0RefStageA.map (fun e => evToTag e.2) := by
    have hAssoc : c0RefAll = c0RefStageA ++ (c0RefStageB ++ c0RefStageC) :=
      c0RefAll_def.trans (List.append_assoc c0RefStageA c0RefStageB c0RefStageC)
    have hMap : c0Tags = c0RefStageA.map (fun e => evToTag e.2) ++
        (c0RefStageB ++ c0RefStageC).map (fun e => evToTag e.2) :=
      c0Tags_def.trans (by rw [hAssoc, List.map_append])
    have hLen : (c0RefStageA.map (fun e => evToTag e.2)).length = c0RefStageA.length :=
      List.length_map ..
    have hTakeEq : ∀ {α : Type} (xs ys : List α) (n : Nat),
        xs.length = n → (xs ++ ys).take n = xs := fun xs ys n hn => by
      subst hn
      rw [List.take_append_of_le_length (Nat.le_refl _), List.take_of_length_le (Nat.le_refl _)]
    exact (congrArg (fun l => l.take c0RefStageA.length) hMap).trans
      (hTakeEq _ _ c0RefStageA.length hLen)
  unfold nonLocBefore
  rw [hTake]
  change (evsNonLoc c0RefStageA).length = 17
  have hEq : evsNonLoc c0RefStageA = c0NlStageA := by
    unfold c0RefStageA c0StageAEvs z8 evsNonLoc nonLoc
    simp only [List.map_append, List.filter_append]
    have hLoc : ∀ pcs, (c0LocEvs pcs |>.map (fun e => evToTag e.2)).filter (· != .local) = [] :=
      fun pcs => nonLoc_of_allLocalEvs (allLocalEvs_map_local pcs _)
    simp only [hLoc, List.nil_append]
    rfl
  rw [hEq, c0NlStageA_len]

private theorem nonLocBefore_c0_clk1 :
    nonLocBefore c0Tags (c0RefStageA.length + c0RefStageB.length) = 15494 := by
  have hDrop : c0Tags.drop (c0RefStageA.length + c0RefStageB.length) =
      c0RefStageC.map (fun e => evToTag e.2) := by
    have hMap : c0Tags = (c0RefStageA ++ c0RefStageB).map (fun e => evToTag e.2) ++
        c0RefStageC.map (fun e => evToTag e.2) :=
      c0Tags_def.trans (by rw [c0RefAll_def, List.map_append])
    have hLen : ((c0RefStageA ++ c0RefStageB).map (fun e => evToTag e.2)).length =
        c0RefStageA.length + c0RefStageB.length :=
      (List.length_map ..).trans c0RefAB_len
    have hDropEq : ∀ {α : Type} (xs ys : List α) (n : Nat),
        xs.length = n → (xs ++ ys).drop n = ys := fun xs ys n hn => by
      subst hn
      rw [List.drop_append_of_le_length (Nat.le_refl _), List.drop_length, List.nil_append]
    exact (congrArg (fun l => l.drop (c0RefStageA.length + c0RefStageB.length)) hMap).trans
      (hDropEq _ _ (c0RefStageA.length + c0RefStageB.length) hLen)
  have hTot : (nonLoc c0Tags).length = 15497 := by
    rw [nonLoc_c0Tags, c0NlAll_len]
  have hSplit : nonLoc c0Tags =
      nonLoc (c0Tags.take (c0RefStageA.length + c0RefStageB.length)) ++
      nonLoc (c0Tags.drop (c0RefStageA.length + c0RefStageB.length)) := by
    rw [← nonLoc_append, List.take_append_drop]
  have hLen := congrArg List.length hSplit
  rw [hTot, List.length_append, hDrop] at hLen
  have hC : (nonLoc (c0RefStageC.map fun e => evToTag e.2)).length = 3 := rfl
  unfold nonLocBefore
  omega

private theorem nonLocBefore_c0_last : nonLocBefore c0Tags (c0Tags.length - 1) = 15496 := by
  have h1 := nonLocBefore_succ c0Tags c0Tags_last_lt_tags
  have hEq : c0Tags.length - 1 + 1 = c0Tags.length := Nat.sub_add_cancel c0Tags_pos
  rw [hEq, nonLocBefore_end c0Tags (Nat.le_refl _), nonLoc_c0Tags, c0NlAll_len,
    c0Tags_getElem_last] at h1
  simp only [bne_iff_ne.mpr (by decide : CommTag.halt ≠ .local), ↓reduceIte] at h1
  omega

private theorem c0NlAt_readClk_eq {k : Nat} (hk : k < 15497) (ht : c0NlAt k = .readClk) :
    k = 17 ∨ k = 15494 := by
  have hlt : k < c0NlAll.length := by
    rw [c0NlAll_len]
    exact hk
  have hStep : c0NlCnt .readClk (k + 1) = c0NlCnt .readClk k + 1 := by
    rw [← c0NlAll_take_count _ (k + 1) (by omega), ← c0NlAll_take_count _ k (by omega),
      List.take_succ_eq_append_getElem hlt, List.count_append, List.count_singleton,
      c0NlAll_getElem k hlt, ht, beq_self_eq_true]
    simp
  have hMono : ∀ {a b : Nat}, a ≤ b → b ≤ 15497 → c0NlCnt .readClk a ≤ c0NlCnt .readClk b := by
    intro a b hab hb
    rw [← c0NlAll_take_count _ a (by omega), ← c0NlAll_take_count _ b hb]
    exact count_take_mono c0NlAll .readClk hab
  by_cases h1 : k < 17
  · have := hMono (by omega : k + 1 ≤ 17) (by decide)
    rw [show c0NlCnt .readClk 17 = 0 by decide] at this
    omega
  · by_cases h2 : k = 17
    · exact .inl h2
    · by_cases h3 : k < 15494
      · have ha := hMono (by omega : 18 ≤ k) (by omega)
        have hb := hMono (by omega : k + 1 ≤ 15494) (by decide)
        rw [show c0NlCnt .readClk 18 = 1 by decide] at ha
        rw [show c0NlCnt .readClk 15494 = 1 by decide] at hb
        omega
      · by_cases h4 : k = 15494
        · exact .inr h4
        · have ha := hMono (by omega : 15495 ≤ k) (by omega)
          have hb := hMono (by omega : k + 1 ≤ 15497) (Nat.le_refl _)
          rw [show c0NlCnt .readClk 15495 = 2 by decide] at ha
          rw [show c0NlCnt .readClk 15497 = 2 by decide] at hb
          omega

private theorem c0NlAt_halt_eq {k : Nat} (hk : k < 15497) (ht : c0NlAt k = .halt) :
    k = 15496 := by
  have hlt : k < c0NlAll.length := by
    rw [c0NlAll_len]
    exact hk
  have hStep : c0NlCnt .halt (k + 1) = c0NlCnt .halt k + 1 := by
    rw [← c0NlAll_take_count _ (k + 1) (by omega), ← c0NlAll_take_count _ k (by omega),
      List.take_succ_eq_append_getElem hlt, List.count_append, List.count_singleton,
      c0NlAll_getElem k hlt, ht, beq_self_eq_true]
    simp
  by_cases h1 : k < 15496
  · have hle : c0NlCnt .halt (k + 1) ≤ c0NlCnt .halt 15496 := by
      rw [← c0NlAll_take_count _ (k + 1) (by omega), ← c0NlAll_take_count _ 15496 (by decide)]
      exact count_take_mono c0NlAll .halt (by omega)
    rw [show c0NlCnt .halt 15496 = 0 by decide] at hle
    omega
  · omega

private theorem c1Tags_no_tag {x : CommTag} (hne : x ≠ .local) (h0 : c1NlCnt x 22932 = 0)
    (i : Nat) (hi : i < c1Tags.length) : c1Tags[i]'hi ≠ x := by
  intro ht
  obtain ⟨hq, hGet⟩ := nonLoc_getElem_of_ne_local c1Tags hi (ht ▸ hne)
  have hq' : nonLocBefore c1Tags i < c1NlAll.length := by
    rwa [nonLoc_c1Tags] at hq
  have hStep : (c1NlAll.take (nonLocBefore c1Tags i + 1)).count x =
      (c1NlAll.take (nonLocBefore c1Tags i)).count x + 1 := by
    rw [List.take_succ_eq_append_getElem hq', List.count_append, List.count_singleton]
    have hEq : c1NlAll[nonLocBefore c1Tags i]'hq' = x := by
      rw [← ht, ← hGet]
      simp only [nonLoc_c1Tags]
    rw [hEq, beq_self_eq_true]
    simp
  have hle := count_take_mono c1NlAll x (show nonLocBefore c1Tags i + 1 ≤ 22932 by
    rw [c1NlAll_len] at hq'
    omega)
  rw [c1NlAll_take_count x 22932 (Nat.le_refl _), h0] at hle
  omega

private theorem c2Tags_no_tag {x : CommTag} (hne : x ≠ .local) (h0 : c2NlCnt x 12888 = 0)
    (i : Nat) (hi : i < c2Tags.length) : c2Tags[i]'hi ≠ x := by
  intro ht
  obtain ⟨hq, hGet⟩ := nonLoc_getElem_of_ne_local c2Tags hi (ht ▸ hne)
  have hq' : nonLocBefore c2Tags i < c2NlAll.length := by
    rwa [nonLoc_c2Tags] at hq
  have hStep : (c2NlAll.take (nonLocBefore c2Tags i + 1)).count x =
      (c2NlAll.take (nonLocBefore c2Tags i)).count x + 1 := by
    rw [List.take_succ_eq_append_getElem hq', List.count_append, List.count_singleton]
    have hEq : c2NlAll[nonLocBefore c2Tags i]'hq' = x := by
      rw [← ht, ← hGet]
      simp only [nonLoc_c2Tags]
    rw [hEq, beq_self_eq_true]
    simp
  have hle := count_take_mono c2NlAll x (show nonLocBefore c2Tags i + 1 ≤ 12888 by
    rw [c2NlAll_len] at hq'
    omega)
  rw [c2NlAll_take_count x 12888 (Nat.le_refl _), h0] at hle
  omega

private theorem nl_count_bridge (p0 p1 p2 : Nat) :
    (∀ f : FifoId,
      countPush c0Tags f p0 = nlPush 0 f (nonLocBefore c0Tags p0) ∧
      countPush c1Tags f p1 = nlPush 1 f (nonLocBefore c1Tags p1) ∧
      countPush c2Tags f p2 = nlPush 2 f (nonLocBefore c2Tags p2) ∧
      countPop c0Tags f p0 = nlPop 0 f (nonLocBefore c0Tags p0) ∧
      countPop c1Tags f p1 = nlPop 1 f (nonLocBefore c1Tags p1) ∧
      countPop c2Tags f p2 = nlPop 2 f (nonLocBefore c2Tags p2)) ∧
    (∀ b : Fin 3,
      countSetEv c0Tags b p0 = nlSet 0 b (nonLocBefore c0Tags p0) ∧
      countSetEv c1Tags b p1 = nlSet 1 b (nonLocBefore c1Tags p1) ∧
      countSetEv c2Tags b p2 = nlSet 2 b (nonLocBefore c2Tags p2) ∧
      countClrEv c0Tags b p0 = nlClr 0 b (nonLocBefore c0Tags p0) ∧
      countClrEv c1Tags b p1 = nlClr 1 b (nonLocBefore c1Tags p1) ∧
      countClrEv c2Tags b p2 = nlClr 2 b (nonLocBefore c2Tags p2)) := by
  have h0 := nonLocBefore_le c0Tags p0
  have h1 := nonLocBefore_le c1Tags p1
  have h2 := nonLocBefore_le c2Tags p2
  rw [nonLoc_c0Tags, c0NlAll_len] at h0
  rw [nonLoc_c1Tags, c1NlAll_len] at h1
  rw [nonLoc_c2Tags, c2NlAll_len] at h2
  refine ⟨fun f => ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, fun b => ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [countPush_eq_nl, nonLoc_c0Tags]; exact c0NlAll_take_count (.push f) _ h0
  · rw [countPush_eq_nl, nonLoc_c1Tags]; exact c1NlAll_take_count (.push f) _ h1
  · rw [countPush_eq_nl, nonLoc_c2Tags]; exact c2NlAll_take_count (.push f) _ h2
  · rw [countPop_eq_nl, nonLoc_c0Tags]; exact c0NlAll_take_count (.pop f) _ h0
  · rw [countPop_eq_nl, nonLoc_c1Tags]; exact c1NlAll_take_count (.pop f) _ h1
  · rw [countPop_eq_nl, nonLoc_c2Tags]; exact c2NlAll_take_count (.pop f) _ h2
  · rw [countSetEv_eq_nl, nonLoc_c0Tags]; exact c0NlAll_take_count (.setEv b) _ h0
  · rw [countSetEv_eq_nl, nonLoc_c1Tags]; exact c1NlAll_take_count (.setEv b) _ h1
  · rw [countSetEv_eq_nl, nonLoc_c2Tags]; exact c2NlAll_take_count (.setEv b) _ h2
  · rw [countClrEv_eq_nl, nonLoc_c0Tags]; exact c0NlAll_take_count (.clrEv b) _ h0
  · rw [countClrEv_eq_nl, nonLoc_c1Tags]; exact c1NlAll_take_count (.clrEv b) _ h1
  · rw [countClrEv_eq_nl, nonLoc_c2Tags]; exact c2NlAll_take_count (.clrEv b) _ h2

private theorem nlInv_init : NlInv 0 0 0 := by
  refine ⟨by decide, by decide, by decide, fun f => ?_, fun b => ?_,
    fun h => by omega, fun _ _ h => by omega, fun h => by omega, fun h => by omega,
    fun h => by omega, fun h => by omega⟩
  · rcases fin4_cases' f with rfl | rfl | rfl | rfl <;> decide
  · rcases fin3_cases' b with rfl | rfl | rfl <;> decide

private theorem c0NlAt_of_tag {p0 : Nat} (hp : p0 < c0Tags.length)
    (hne : c0Tags[p0]'hp ≠ .local) :
    nonLocBefore c0Tags p0 < 15497 ∧ c0NlAt (nonLocBefore c0Tags p0) = c0Tags[p0]'hp := by
  obtain ⟨hq, hGet⟩ := nonLoc_getElem_of_ne_local c0Tags hp hne
  have hq' : nonLocBefore c0Tags p0 < c0NlAll.length := by
    rwa [nonLoc_c0Tags] at hq
  refine ⟨by rwa [c0NlAll_len] at hq', ?_⟩
  rw [← c0NlAll_getElem _ hq', ← hGet]
  simp only [nonLoc_c0Tags]

private theorem c1NlAt_of_tag {p1 : Nat} (hp : p1 < c1Tags.length)
    (hne : c1Tags[p1]'hp ≠ .local) :
    nonLocBefore c1Tags p1 < 22932 ∧ c1NlAt (nonLocBefore c1Tags p1) = c1Tags[p1]'hp := by
  obtain ⟨hq, hGet⟩ := nonLoc_getElem_of_ne_local c1Tags hp hne
  have hq' : nonLocBefore c1Tags p1 < c1NlAll.length := by
    rwa [nonLoc_c1Tags] at hq
  refine ⟨by rwa [c1NlAll_len] at hq', ?_⟩
  rw [← c1NlAll_getElem _ hq', ← hGet]
  simp only [nonLoc_c1Tags]

private theorem c2NlAt_of_tag {p2 : Nat} (hp : p2 < c2Tags.length)
    (hne : c2Tags[p2]'hp ≠ .local) :
    nonLocBefore c2Tags p2 < 12888 ∧ c2NlAt (nonLocBefore c2Tags p2) = c2Tags[p2]'hp := by
  obtain ⟨hq, hGet⟩ := nonLoc_getElem_of_ne_local c2Tags hp hne
  have hq' : nonLocBefore c2Tags p2 < c2NlAll.length := by
    rwa [nonLoc_c2Tags] at hq
  refine ⟨by rwa [c2NlAll_len] at hq', ?_⟩
  rw [← c2NlAll_getElem _ hq', ← hGet]
  simp only [nonLoc_c2Tags]

private theorem list_getElem_idx_eq {α : Type} (l : List α) {i j : Nat} (hij : i = j)
    (hi : i < l.length) (hj : j < l.length) : l[i]'hi = l[j]'hj := by
  subst hij; rfl

public section

/-- Public wave-existence witness for `x25519StaticKahn3`. -/
theorem x25519_full_wave_exists_pub :
    ∃ w : List (Fin 3), StaticWave c0Tags c1Tags c2Tags w (0, 0, 0)
      (c0Tags.length, c1Tags.length, c2Tags.length) :=
  x25519_full_wave_exists

theorem x25519StaticKahn3_hClkLt0 :
    c0RefStageA.length < c0RefStageA.length + c0RefStageB.length :=
  lt_add_of_pos' c0RefStageB_pos

theorem x25519StaticKahn3_hClkLt1 :
    c0RefStageA.length + c0RefStageB.length < c0Tags.length :=
  c0IdxClk1_lt_tags

theorem x25519StaticKahn3_hClk0Tag :
    @GetElem.getElem (List CommTag) Nat CommTag (fun xs i => i < xs.length) _ c0Tags
      c0RefStageA.length (Nat.lt_trans x25519StaticKahn3_hClkLt0 x25519StaticKahn3_hClkLt1) =
      .readClk :=
  c0Tags_getElem_clk0

theorem x25519StaticKahn3_hClk1Tag :
    @GetElem.getElem (List CommTag) Nat CommTag (fun xs i => i < xs.length) _ c0Tags
      (c0RefStageA.length + c0RefStageB.length) x25519StaticKahn3_hClkLt1 = .readClk :=
  c0Tags_getElem_clk1

theorem x25519StaticKahn3_hNoOtherClk0 :
    ∀ i (hi : i < c0Tags.length), c0Tags[i]'hi = .readClk →
      i = c0RefStageA.length ∨ i = c0RefStageA.length + c0RefStageB.length := fun i hi ht => by
  have ⟨hk, hAt⟩ := c0NlAt_of_tag hi (ht ▸ by decide)
  rw [ht] at hAt
  rcases c0NlAt_readClk_eq hk hAt with h17 | h15494
  · left
    exact eq_of_nonLocBefore_eq hi c0IdxClk0_lt_tags
      (ht ▸ by decide) (c0Tags_getElem_clk0 ▸ by decide) (h17.trans nonLocBefore_c0_clk0.symm)
  · right
    exact eq_of_nonLocBefore_eq hi c0IdxClk1_lt_tags
      (ht ▸ by decide) (fun h => by cases c0Tags_getElem_clk1.symm.trans h)
      (h15494.trans nonLocBefore_c0_clk1.symm)

theorem x25519StaticKahn3_hNoClk1 : ∀ i (hi : i < c1Tags.length), c1Tags[i]'hi ≠ .readClk :=
  c1Tags_no_tag (by decide) (by decide)

theorem x25519StaticKahn3_hNoClk2 : ∀ i (hi : i < c2Tags.length), c2Tags[i]'hi ≠ .readClk :=
  c2Tags_no_tag (by decide) (by decide)

theorem x25519StaticKahn3_hPos0 : 0 < c0Tags.length := c0Tags_pos

theorem x25519StaticKahn3_hHalt0 :
    ∀ i (hi : i < c0Tags.length), c0Tags[i]'hi = .halt ↔ i + 1 = c0Tags.length := fun i hi => by
  constructor
  · intro ht
    have ⟨hk, hAt⟩ := c0NlAt_of_tag hi (ht ▸ by decide)
    rw [ht] at hAt
    have h15496 := c0NlAt_halt_eq hk hAt
    have hEq := eq_of_nonLocBefore_eq hi c0Tags_last_lt_tags
      (ht ▸ by decide) (fun h => by cases c0Tags_getElem_last.symm.trans h)
      (h15496.trans nonLocBefore_c0_last.symm)
    exact (congrArg (· + 1) hEq).trans (Nat.sub_add_cancel c0Tags_pos)
  · intro hLast
    have hEq : i = c0Tags.length - 1 :=
      (Nat.add_sub_cancel i 1).symm.trans (congrArg (· - 1) hLast)
    exact (list_getElem_idx_eq c0Tags hEq hi c0Tags_last_lt_tags).trans c0Tags_getElem_last

theorem x25519StaticKahn3_hNoHalt1 : ∀ i (hi : i < c1Tags.length), c1Tags[i]'hi ≠ .halt :=
  c1Tags_no_tag (by decide) (by decide)

theorem x25519StaticKahn3_hNoHalt2 : ∀ i (hi : i < c2Tags.length), c2Tags[i]'hi ≠ .halt :=
  c2Tags_no_tag (by decide) (by decide)

theorem x25519StaticKahn3_hInit :
    0 ≤ c0Tags.length ∧ 0 ≤ c1Tags.length ∧ 0 ≤ c2Tags.length ∧
    NlInv (nonLocBefore c0Tags 0) (nonLocBefore c1Tags 0) (nonLocBefore c2Tags 0) :=
  ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, nlInv_init⟩

theorem x25519StaticKahn3_hFifoBounds :
    ∀ p0 p1 p2,
      (p0 ≤ c0Tags.length ∧ p1 ≤ c1Tags.length ∧ p2 ≤ c2Tags.length ∧
        NlInv (nonLocBefore c0Tags p0) (nonLocBefore c1Tags p1) (nonLocBefore c2Tags p2)) →
      ∀ f : FifoId,
        let w := x25519InitFifoLen f + countPush c0Tags f p0 + countPush c1Tags f p1 +
          countPush c2Tags f p2
        let r := countPop c0Tags f p0 + countPop c1Tags f p1 + countPop c2Tags f p2
        r ≤ w ∧ w ≤ r + bioFifoDepth := fun p0 p1 p2 h f => by
  have ⟨hF, _⟩ := nl_count_bridge p0 p1 p2
  rcases hF f with ⟨hp0, hp1, hp2, hr0, hr1, hr2⟩
  simpa only [hp0, hp1, hp2, hr0, hr1, hr2, nlTotPop, nlTotPush] using h.2.2.2.2.2.2.1 f

theorem x25519StaticKahn3_hEvBounds :
    ∀ p0 p1 p2,
      (p0 ≤ c0Tags.length ∧ p1 ≤ c1Tags.length ∧ p2 ≤ c2Tags.length ∧
        NlInv (nonLocBefore c0Tags p0) (nonLocBefore c1Tags p1) (nonLocBefore c2Tags p2)) →
      ∀ b : Fin 3,
        let s := countSetEv c0Tags b p0 + countSetEv c1Tags b p1 + countSetEv c2Tags b p2
        let c := countClrEv c0Tags b p0 + countClrEv c1Tags b p1 + countClrEv c2Tags b p2
        c ≤ s ∧ s ≤ c + 1 := fun p0 p1 p2 h b => by
  have ⟨_, hE⟩ := nl_count_bridge p0 p1 p2
  rcases hE b with ⟨hs0, hs1, hs2, hc0, hc1, hc2⟩
  simpa only [hs0, hs1, hs2, hc0, hc1, hc2, nlTotClr, nlTotSet] using h.2.2.2.2.2.2.2.1 b

end

@[expose] public section

noncomputable def x25519PushIdx (cid : Fin 3) (f : FifoId) (p : Nat) : Nat :=
  nlPushIdx cid f (nonLocBefore (match cid.val with | 0 => c0Tags | 1 => c1Tags | _ => c2Tags) p)

noncomputable def x25519PopIdx (cid : Fin 3) (f : FifoId) (p : Nat) : Nat :=
  nlPopIdx cid f (nonLocBefore (match cid.val with | 0 => c0Tags | 1 => c1Tags | _ => c2Tags) p)

noncomputable def x25519WaitObs (cid : Fin 3) (p : Nat) : BitVec 24 :=
  nlWaitObs cid (nonLocBefore (match cid.val with | 0 => c0Tags | 1 => c1Tags | _ => c2Tags) p)

noncomputable def x25519SInv (p0 p1 p2 : Nat) : Prop :=
  p0 ≤ c0Tags.length ∧ p1 ≤ c1Tags.length ∧ p2 ≤ c2Tags.length ∧
  NlInv (nonLocBefore c0Tags p0) (nonLocBefore c1Tags p1) (nonLocBefore c2Tags p2)

end

public section

theorem x25519StaticKahn3_hPushIdx :
    ∀ p0 p1 p2, x25519SInv p0 p1 p2 →
      ∀ (cid : Fin 3) (f : FifoId),
        let ts := match cid.val with | 0 => c0Tags | 1 => c1Tags | _ => c2Tags
        let p := match cid.val with | 0 => p0 | 1 => p1 | _ => p2
        (hp : p < ts.length) → ts[p]'hp = .push f →
        x25519InitFifoLen f + countPush c0Tags f p0 + countPush c1Tags f p1 +
          countPush c2Tags f p2 = x25519PushIdx cid f p := fun p0 p1 p2 h cid f => by
  have ⟨hF, _⟩ := nl_count_bridge p0 p1 p2
  rcases hF f with ⟨hp0, hp1, hp2, _, _, _⟩
  rcases fin3_cases' cid with rfl | rfl | rfl
  · change (hp : p0 < c0Tags.length) → c0Tags[p0]'hp = .push f →
      _ = nlPushIdx 0 f (nonLocBefore c0Tags p0)
    intro hp ht
    have ⟨hk, hAt⟩ := c0NlAt_of_tag hp (by rw [ht]; intro hc; cases hc)
    rw [ht] at hAt
    simpa only [hp0, hp1, hp2, nlTotPush] using nl_hPushIdx h.2.2.2 0 f hk hAt
  · change (hp : p1 < c1Tags.length) → c1Tags[p1]'hp = .push f →
      _ = nlPushIdx 1 f (nonLocBefore c1Tags p1)
    intro hp ht
    have ⟨hk, hAt⟩ := c1NlAt_of_tag hp (by rw [ht]; intro hc; cases hc)
    rw [ht] at hAt
    simpa only [hp0, hp1, hp2, nlTotPush] using nl_hPushIdx h.2.2.2 1 f hk hAt
  · change (hp : p2 < c2Tags.length) → c2Tags[p2]'hp = .push f →
      _ = nlPushIdx 2 f (nonLocBefore c2Tags p2)
    intro hp ht
    have ⟨hk, hAt⟩ := c2NlAt_of_tag hp (by rw [ht]; intro hc; cases hc)
    rw [ht] at hAt
    simpa only [hp0, hp1, hp2, nlTotPush] using nl_hPushIdx h.2.2.2 2 f hk hAt

theorem x25519StaticKahn3_hPopIdx :
    ∀ p0 p1 p2, x25519SInv p0 p1 p2 →
      ∀ (cid : Fin 3) (f : FifoId),
        let ts := match cid.val with | 0 => c0Tags | 1 => c1Tags | _ => c2Tags
        let p := match cid.val with | 0 => p0 | 1 => p1 | _ => p2
        (hp : p < ts.length) → ts[p]'hp = .pop f →
        countPop c0Tags f p0 + countPop c1Tags f p1 + countPop c2Tags f p2 =
          x25519PopIdx cid f p := fun p0 p1 p2 h cid f => by
  have ⟨hF, _⟩ := nl_count_bridge p0 p1 p2
  rcases hF f with ⟨_, _, _, hr0, hr1, hr2⟩
  rcases fin3_cases' cid with rfl | rfl | rfl
  · change (hp : p0 < c0Tags.length) → c0Tags[p0]'hp = .pop f →
      _ = nlPopIdx 0 f (nonLocBefore c0Tags p0)
    intro hp ht
    have ⟨hk, hAt⟩ := c0NlAt_of_tag hp (by rw [ht]; intro hc; cases hc)
    rw [ht] at hAt
    simpa only [hr0, hr1, hr2, nlTotPop] using nl_hPopIdx h.2.2.2 0 f hk hAt
  · change (hp : p1 < c1Tags.length) → c1Tags[p1]'hp = .pop f →
      _ = nlPopIdx 1 f (nonLocBefore c1Tags p1)
    intro hp ht
    have ⟨hk, hAt⟩ := c1NlAt_of_tag hp (by rw [ht]; intro hc; cases hc)
    rw [ht] at hAt
    simpa only [hr0, hr1, hr2, nlTotPop] using nl_hPopIdx h.2.2.2 1 f hk hAt
  · change (hp : p2 < c2Tags.length) → c2Tags[p2]'hp = .pop f →
      _ = nlPopIdx 2 f (nonLocBefore c2Tags p2)
    intro hp ht
    have ⟨hk, hAt⟩ := c2NlAt_of_tag hp (by rw [ht]; intro hc; cases hc)
    rw [ht] at hAt
    simpa only [hr0, hr1, hr2, nlTotPop] using nl_hPopIdx h.2.2.2 2 f hk hAt

theorem x25519StaticKahn3_hSetEv0 :
    ∀ p0 p1 p2, x25519SInv p0 p1 p2 →
      ∀ (cid : Fin 3) (b : Fin 3),
        let ts := match cid.val with | 0 => c0Tags | 1 => c1Tags | _ => c2Tags
        let p := match cid.val with | 0 => p0 | 1 => p1 | _ => p2
        (hp : p < ts.length) → ts[p]'hp = .setEv b →
        countSetEv c0Tags b p0 + countSetEv c1Tags b p1 + countSetEv c2Tags b p2 =
          countClrEv c0Tags b p0 + countClrEv c1Tags b p1 + countClrEv c2Tags b p2 :=
    fun p0 p1 p2 h cid b => by
  have ⟨_, hE⟩ := nl_count_bridge p0 p1 p2
  rcases hE b with ⟨hs0, hs1, hs2, hc0, hc1, hc2⟩
  rcases fin3_cases' cid with rfl | rfl | rfl
  · change (hp : p0 < c0Tags.length) → c0Tags[p0]'hp = .setEv b → _
    intro hp ht
    have ⟨hk, hAt⟩ := c0NlAt_of_tag hp (by rw [ht]; intro hc; cases hc)
    rw [ht] at hAt
    simpa only [hs0, hs1, hs2, hc0, hc1, hc2, nlTotSet,
      nlTotClr] using nl_hSetEv0 h.2.2.2 0 b hk hAt
  · change (hp : p1 < c1Tags.length) → c1Tags[p1]'hp = .setEv b → _
    intro hp ht
    have ⟨hk, hAt⟩ := c1NlAt_of_tag hp (by rw [ht]; intro hc; cases hc)
    rw [ht] at hAt
    simpa only [hs0, hs1, hs2, hc0, hc1, hc2, nlTotSet,
      nlTotClr] using nl_hSetEv0 h.2.2.2 1 b hk hAt
  · change (hp : p2 < c2Tags.length) → c2Tags[p2]'hp = .setEv b → _
    intro hp ht
    have ⟨hk, hAt⟩ := c2NlAt_of_tag hp (by rw [ht]; intro hc; cases hc)
    rw [ht] at hAt
    simpa only [hs0, hs1, hs2, hc0, hc1, hc2, nlTotSet,
      nlTotClr] using nl_hSetEv0 h.2.2.2 2 b hk hAt

theorem x25519StaticKahn3_hClrEv1 :
    ∀ p0 p1 p2, x25519SInv p0 p1 p2 →
      ∀ (cid : Fin 3) (b : Fin 3),
        let ts := match cid.val with | 0 => c0Tags | 1 => c1Tags | _ => c2Tags
        let p := match cid.val with | 0 => p0 | 1 => p1 | _ => p2
        (hp : p < ts.length) → ts[p]'hp = .clrEv b →
        countSetEv c0Tags b p0 + countSetEv c1Tags b p1 + countSetEv c2Tags b p2 =
          countClrEv c0Tags b p0 + countClrEv c1Tags b p1 + countClrEv c2Tags b p2 + 1 :=
    fun p0 p1 p2 h cid b => by
  have ⟨_, hE⟩ := nl_count_bridge p0 p1 p2
  rcases hE b with ⟨hs0, hs1, hs2, hc0, hc1, hc2⟩
  rcases fin3_cases' cid with rfl | rfl | rfl
  · change (hp : p0 < c0Tags.length) → c0Tags[p0]'hp = .clrEv b → _
    intro hp ht
    have ⟨hk, hAt⟩ := c0NlAt_of_tag hp (by rw [ht]; intro hc; cases hc)
    rw [ht] at hAt
    simpa only [hs0, hs1, hs2, hc0, hc1, hc2, nlTotSet,
      nlTotClr] using nl_hClrEv1 h.2.2.2 0 b hk hAt
  · change (hp : p1 < c1Tags.length) → c1Tags[p1]'hp = .clrEv b → _
    intro hp ht
    have ⟨hk, hAt⟩ := c1NlAt_of_tag hp (by rw [ht]; intro hc; cases hc)
    rw [ht] at hAt
    simpa only [hs0, hs1, hs2, hc0, hc1, hc2, nlTotSet,
      nlTotClr] using nl_hClrEv1 h.2.2.2 1 b hk hAt
  · change (hp : p2 < c2Tags.length) → c2Tags[p2]'hp = .clrEv b → _
    intro hp ht
    have ⟨hk, hAt⟩ := c2NlAt_of_tag hp (by rw [ht]; intro hc; cases hc)
    rw [ht] at hAt
    simpa only [hs0, hs1, hs2, hc0, hc1, hc2, nlTotSet,
      nlTotClr] using nl_hClrEv1 h.2.2.2 2 b hk hAt

theorem x25519StaticKahn3_hWaitObs :
    ∀ p0 p1 p2, x25519SInv p0 p1 p2 →
      ∀ (cid : Fin 3) (b : Fin 3),
        let ts := match cid.val with | 0 => c0Tags | 1 => c1Tags | _ => c2Tags
        let p := match cid.val with | 0 => p0 | 1 => p1 | _ => p2
        (hp : p < ts.length) → ts[p]'hp = .waitEv b →
        countClrEv c0Tags b p0 + countClrEv c1Tags b p1 + countClrEv c2Tags b p2 <
          countSetEv c0Tags b p0 + countSetEv c1Tags b p1 + countSetEv c2Tags b p2 →
        packEvBits
          (decide (countClrEv c0Tags 0 p0 + countClrEv c1Tags 0 p1 + countClrEv c2Tags 0 p2 <
                   countSetEv c0Tags 0 p0 + countSetEv c1Tags 0 p1 + countSetEv c2Tags 0 p2))
          (decide (countClrEv c0Tags 1 p0 + countClrEv c1Tags 1 p1 + countClrEv c2Tags 1 p2 <
                   countSetEv c0Tags 1 p0 + countSetEv c1Tags 1 p1 + countSetEv c2Tags 1 p2))
          (decide (countClrEv c0Tags 2 p0 + countClrEv c1Tags 2 p1 + countClrEv c2Tags 2 p2 <
                   countSetEv c0Tags 2 p0 + countSetEv c1Tags 2 p1 + countSetEv c2Tags 2 p2)) =
          x25519WaitObs cid p := fun p0 p1 p2 h cid b => by
  have ⟨_, hE⟩ := nl_count_bridge p0 p1 p2
  have hE0 := hE 0; have hE1 := hE 1; have hE2 := hE 2; have hEb := hE b
  rcases fin3_cases' cid with rfl | rfl | rfl
  · change (hp : p0 < c0Tags.length) → c0Tags[p0]'hp = .waitEv b → _ →
      _ = nlWaitObs 0 (nonLocBefore c0Tags p0)
    intro hp ht hEn
    have ⟨hk, hAt⟩ := c0NlAt_of_tag hp (by rw [ht]; intro hc; cases hc)
    rw [ht] at hAt
    have hEn' : nlTotClr b (nonLocBefore c0Tags p0) (nonLocBefore c1Tags p1)
        (nonLocBefore c2Tags p2) <
        nlTotSet b (nonLocBefore c0Tags p0) (nonLocBefore c1Tags p1)
        (nonLocBefore c2Tags p2) := by
      simpa only [hEb.1, hEb.2.1, hEb.2.2.1, hEb.2.2.2.1, hEb.2.2.2.2.1, hEb.2.2.2.2.2,
        nlTotClr, nlTotSet] using hEn
    have hRes := nl_hWaitObs h.2.2.2 0 b hk hAt hEn'
    simp only [hE0.1, hE0.2.1, hE0.2.2.1, hE0.2.2.2.1, hE0.2.2.2.2.1, hE0.2.2.2.2.2,
      hE1.1, hE1.2.1, hE1.2.2.1, hE1.2.2.2.1, hE1.2.2.2.2.1, hE1.2.2.2.2.2,
      hE2.1, hE2.2.1, hE2.2.2.1, hE2.2.2.2.1, hE2.2.2.2.2.1, hE2.2.2.2.2.2]
    exact hRes
  · change (hp : p1 < c1Tags.length) → c1Tags[p1]'hp = .waitEv b → _ →
      _ = nlWaitObs 1 (nonLocBefore c1Tags p1)
    intro hp ht hEn
    have ⟨hk, hAt⟩ := c1NlAt_of_tag hp (by rw [ht]; intro hc; cases hc)
    rw [ht] at hAt
    have hEn' : nlTotClr b (nonLocBefore c0Tags p0) (nonLocBefore c1Tags p1)
        (nonLocBefore c2Tags p2) <
        nlTotSet b (nonLocBefore c0Tags p0) (nonLocBefore c1Tags p1)
        (nonLocBefore c2Tags p2) := by
      simpa only [hEb.1, hEb.2.1, hEb.2.2.1, hEb.2.2.2.1, hEb.2.2.2.2.1, hEb.2.2.2.2.2,
        nlTotClr, nlTotSet] using hEn
    have hRes := nl_hWaitObs h.2.2.2 1 b hk hAt hEn'
    simp only [hE0.1, hE0.2.1, hE0.2.2.1, hE0.2.2.2.1, hE0.2.2.2.2.1, hE0.2.2.2.2.2,
      hE1.1, hE1.2.1, hE1.2.2.1, hE1.2.2.2.1, hE1.2.2.2.2.1, hE1.2.2.2.2.2,
      hE2.1, hE2.2.1, hE2.2.2.1, hE2.2.2.2.1, hE2.2.2.2.2.1, hE2.2.2.2.2.2]
    exact hRes
  · change (hp : p2 < c2Tags.length) → c2Tags[p2]'hp = .waitEv b → _ →
      _ = nlWaitObs 2 (nonLocBefore c2Tags p2)
    intro hp ht hEn
    have ⟨hk, hAt⟩ := c2NlAt_of_tag hp (by rw [ht]; intro hc; cases hc)
    rw [ht] at hAt
    have hEn' : nlTotClr b (nonLocBefore c0Tags p0) (nonLocBefore c1Tags p1)
        (nonLocBefore c2Tags p2) <
        nlTotSet b (nonLocBefore c0Tags p0) (nonLocBefore c1Tags p1)
        (nonLocBefore c2Tags p2) := by
      simpa only [hEb.1, hEb.2.1, hEb.2.2.1, hEb.2.2.2.1, hEb.2.2.2.2.1, hEb.2.2.2.2.2,
        nlTotClr, nlTotSet] using hEn
    have hRes := nl_hWaitObs h.2.2.2 2 b hk hAt hEn'
    simp only [hE0.1, hE0.2.1, hE0.2.2.1, hE0.2.2.2.1, hE0.2.2.2.2.1, hE0.2.2.2.2.2,
      hE1.1, hE1.2.1, hE1.2.2.1, hE1.2.2.2.1, hE1.2.2.2.2.1, hE1.2.2.2.2.2,
      hE2.1, hE2.2.1, hE2.2.2.1, hE2.2.2.2.1, hE2.2.2.2.2.1, hE2.2.2.2.2.2]
    exact hRes

theorem x25519StaticKahn3_hBeforeClk1 :
    ∀ p0 p1 p2,
      (p0 ≤ c0Tags.length ∧ p1 ≤ c1Tags.length ∧ p2 ≤ c2Tags.length ∧
        NlInv (nonLocBefore c0Tags p0) (nonLocBefore c1Tags p1) (nonLocBefore c2Tags p2)) →
      p0 ≤ c0RefStageA.length + c0RefStageB.length →
      x25519InitFifoLen 3 + countPush c0Tags 3 p0 + countPush c1Tags 3 p1 +
        countPush c2Tags 3 p2 ≤ 6128 := fun p0 p1 p2 h hLe => by
  have ⟨hF, _⟩ := nl_count_bridge p0 p1 p2
  rcases hF 3 with ⟨hp0, hp1, hp2, _, _, _⟩
  have hNlLe : nonLocBefore c0Tags p0 ≤ 15494 := by
    have := nonLocBefore_mono c0Tags hLe
    rwa [nonLocBefore_c0_clk1] at this
  simpa only [hp0, hp1, hp2, nlTotPush] using nl_hBeforeClk1 h.2.2.2 hNlLe

theorem x25519StaticKahn3_hDoneFifos :
    ∀ p0 p1 p2,
      (p0 ≤ c0Tags.length ∧ p1 ≤ c1Tags.length ∧ p2 ≤ c2Tags.length ∧
        NlInv (nonLocBefore c0Tags p0) (nonLocBefore c1Tags p1) (nonLocBefore c2Tags p2)) →
      p0 = c0Tags.length →
      (countPop c0Tags 2 p0 + countPop c1Tags 2 p1 + countPop c2Tags 2 p2 = 8519 ∧
       x25519InitFifoLen 2 + countPush c0Tags 2 p0 + countPush c1Tags 2 p1 +
         countPush c2Tags 2 p2 = 8519 + 8) ∧
      (countPop c0Tags 3 p0 + countPop c1Tags 3 p1 + countPop c2Tags 3 p2 = 6128 ∧
       x25519InitFifoLen 3 + countPush c0Tags 3 p0 + countPush c1Tags 3 p1 +
         countPush c2Tags 3 p2 = 6128 + 1) := fun p0 p1 p2 h hDone => by
  have ⟨hF, _⟩ := nl_count_bridge p0 p1 p2
  rcases hF 2 with ⟨hp02, hp12, hp22, hr02, hr12, hr22⟩
  rcases hF 3 with ⟨hp03, hp13, hp23, hr03, hr13, hr23⟩
  have hNlDone : nonLocBefore c0Tags p0 = 15497 := by
    rw [hDone, nonLocBefore_end c0Tags (Nat.le_refl _), nonLoc_c0Tags, c0NlAll_len]
  simpa only [hp02, hp12, hp22, hr02, hr12, hr22, hp03, hp13, hp23, hr03, hr13, hr23,
    nlTotPush, nlTotPop] using nl_hDoneFifos h.2.2.2 hNlDone

theorem x25519StaticKahn3_hStep0 :
    ∀ p0 p1 p2,
      (p0 ≤ c0Tags.length ∧ p1 ≤ c1Tags.length ∧ p2 ≤ c2Tags.length ∧
        NlInv (nonLocBefore c0Tags p0) (nonLocBefore c1Tags p1) (nonLocBefore c2Tags p2)) →
      (hp : p0 < c0Tags.length) →
      (match c0Tags[p0]'hp with
        | .push f =>
          x25519InitFifoLen f + countPush c0Tags f p0 + countPush c1Tags f p1 +
            countPush c2Tags f p2 <
            countPop c0Tags f p0 + countPop c1Tags f p1 + countPop c2Tags f p2 + bioFifoDepth
        | .pop f =>
          countPop c0Tags f p0 + countPop c1Tags f p1 + countPop c2Tags f p2 <
            x25519InitFifoLen f + countPush c0Tags f p0 + countPush c1Tags f p1 +
              countPush c2Tags f p2
        | .waitEv b =>
          countClrEv c0Tags b p0 + countClrEv c1Tags b p1 + countClrEv c2Tags b p2 <
            countSetEv c0Tags b p0 + countSetEv c1Tags b p1 + countSetEv c2Tags b p2
        | _ => True) →
      p0 + 1 ≤ c0Tags.length ∧ p1 ≤ c1Tags.length ∧ p2 ≤ c2Tags.length ∧
        NlInv (nonLocBefore c0Tags (p0 + 1)) (nonLocBefore c1Tags p1) (nonLocBefore c2Tags p2) :=
    fun p0 p1 p2 h hp hEn => by
  refine ⟨Nat.succ_le_of_lt hp, h.2.1, h.2.2.1, ?_⟩
  rw [nonLocBefore_succ c0Tags hp]
  by_cases hloc : c0Tags[p0]'hp = .local
  · simp only [hloc, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    exact h.2.2.2
  · simp only [bne_iff_ne.mpr hloc, ↓reduceIte]
    have ⟨hk, hAt⟩ := c0NlAt_of_tag hp hloc
    have ⟨hF, hE⟩ := nl_count_bridge p0 p1 p2
    refine nl_hStep0 h.2.2.2 hk ?_
    rw [hAt]
    cases ht : c0Tags[p0]'hp with
    | push f =>
      rw [ht] at hEn
      rcases hF f with ⟨hp0, hp1, hp2, hr0, hr1, hr2⟩
      simpa only [nlTagEnabled, nlTotPush, nlTotPop, hp0, hp1, hp2, hr0, hr1, hr2] using hEn
    | pop f =>
      rw [ht] at hEn
      rcases hF f with ⟨hp0, hp1, hp2, hr0, hr1, hr2⟩
      simpa only [nlTagEnabled, nlTotPush, nlTotPop, hp0, hp1, hp2, hr0, hr1, hr2] using hEn
    | waitEv b =>
      rw [ht] at hEn
      rcases hE b with ⟨hs0, hs1, hs2, hc0, hc1, hc2⟩
      simpa only [nlTagEnabled, nlTotSet, nlTotClr, hs0, hs1, hs2, hc0, hc1, hc2] using hEn
    | _ => trivial

theorem x25519StaticKahn3_hStep1 :
    ∀ p0 p1 p2,
      (p0 ≤ c0Tags.length ∧ p1 ≤ c1Tags.length ∧ p2 ≤ c2Tags.length ∧
        NlInv (nonLocBefore c0Tags p0) (nonLocBefore c1Tags p1) (nonLocBefore c2Tags p2)) →
      (hp : p1 < c1Tags.length) →
      (match c1Tags[p1]'hp with
        | .push f =>
          x25519InitFifoLen f + countPush c0Tags f p0 + countPush c1Tags f p1 +
            countPush c2Tags f p2 <
            countPop c0Tags f p0 + countPop c1Tags f p1 + countPop c2Tags f p2 + bioFifoDepth
        | .pop f =>
          countPop c0Tags f p0 + countPop c1Tags f p1 + countPop c2Tags f p2 <
            x25519InitFifoLen f + countPush c0Tags f p0 + countPush c1Tags f p1 +
              countPush c2Tags f p2
        | .waitEv b =>
          countClrEv c0Tags b p0 + countClrEv c1Tags b p1 + countClrEv c2Tags b p2 <
            countSetEv c0Tags b p0 + countSetEv c1Tags b p1 + countSetEv c2Tags b p2
        | _ => True) →
      p0 ≤ c0Tags.length ∧ p1 + 1 ≤ c1Tags.length ∧ p2 ≤ c2Tags.length ∧
        NlInv (nonLocBefore c0Tags p0) (nonLocBefore c1Tags (p1 + 1)) (nonLocBefore c2Tags p2) :=
    fun p0 p1 p2 h hp hEn => by
  refine ⟨h.1, Nat.succ_le_of_lt hp, h.2.2.1, ?_⟩
  rw [nonLocBefore_succ c1Tags hp]
  by_cases hloc : c1Tags[p1]'hp = .local
  · simp only [hloc, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    exact h.2.2.2
  · simp only [bne_iff_ne.mpr hloc, ↓reduceIte]
    have ⟨hk, hAt⟩ := c1NlAt_of_tag hp hloc
    have ⟨hF, hE⟩ := nl_count_bridge p0 p1 p2
    refine nl_hStep1 h.2.2.2 hk ?_
    rw [hAt]
    cases ht : c1Tags[p1]'hp with
    | push f =>
      rw [ht] at hEn
      rcases hF f with ⟨hp0, hp1, hp2, hr0, hr1, hr2⟩
      simpa only [nlTagEnabled, nlTotPush, nlTotPop, hp0, hp1, hp2, hr0, hr1, hr2] using hEn
    | pop f =>
      rw [ht] at hEn
      rcases hF f with ⟨hp0, hp1, hp2, hr0, hr1, hr2⟩
      simpa only [nlTagEnabled, nlTotPush, nlTotPop, hp0, hp1, hp2, hr0, hr1, hr2] using hEn
    | waitEv b =>
      rw [ht] at hEn
      rcases hE b with ⟨hs0, hs1, hs2, hc0, hc1, hc2⟩
      simpa only [nlTagEnabled, nlTotSet, nlTotClr, hs0, hs1, hs2, hc0, hc1, hc2] using hEn
    | _ => trivial

theorem x25519StaticKahn3_hStep2 :
    ∀ p0 p1 p2,
      (p0 ≤ c0Tags.length ∧ p1 ≤ c1Tags.length ∧ p2 ≤ c2Tags.length ∧
        NlInv (nonLocBefore c0Tags p0) (nonLocBefore c1Tags p1) (nonLocBefore c2Tags p2)) →
      (hp : p2 < c2Tags.length) →
      (match c2Tags[p2]'hp with
        | .push f =>
          x25519InitFifoLen f + countPush c0Tags f p0 + countPush c1Tags f p1 +
            countPush c2Tags f p2 <
            countPop c0Tags f p0 + countPop c1Tags f p1 + countPop c2Tags f p2 + bioFifoDepth
        | .pop f =>
          countPop c0Tags f p0 + countPop c1Tags f p1 + countPop c2Tags f p2 <
            x25519InitFifoLen f + countPush c0Tags f p0 + countPush c1Tags f p1 +
              countPush c2Tags f p2
        | .waitEv b =>
          countClrEv c0Tags b p0 + countClrEv c1Tags b p1 + countClrEv c2Tags b p2 <
            countSetEv c0Tags b p0 + countSetEv c1Tags b p1 + countSetEv c2Tags b p2
        | _ => True) →
      p0 ≤ c0Tags.length ∧ p1 ≤ c1Tags.length ∧ p2 + 1 ≤ c2Tags.length ∧
        NlInv (nonLocBefore c0Tags p0) (nonLocBefore c1Tags p1) (nonLocBefore c2Tags (p2 + 1)) :=
    fun p0 p1 p2 h hp hEn => by
  refine ⟨h.1, h.2.1, Nat.succ_le_of_lt hp, ?_⟩
  rw [nonLocBefore_succ c2Tags hp]
  by_cases hloc : c2Tags[p2]'hp = .local
  · simp only [hloc, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    exact h.2.2.2
  · simp only [bne_iff_ne.mpr hloc, ↓reduceIte]
    have ⟨hk, hAt⟩ := c2NlAt_of_tag hp hloc
    have ⟨hF, hE⟩ := nl_count_bridge p0 p1 p2
    refine nl_hStep2 h.2.2.2 hk ?_
    rw [hAt]
    cases ht : c2Tags[p2]'hp with
    | push f =>
      rw [ht] at hEn
      rcases hF f with ⟨hp0, hp1, hp2, hr0, hr1, hr2⟩
      simpa only [nlTagEnabled, nlTotPush, nlTotPop, hp0, hp1, hp2, hr0, hr1, hr2] using hEn
    | pop f =>
      rw [ht] at hEn
      rcases hF f with ⟨hp0, hp1, hp2, hr0, hr1, hr2⟩
      simpa only [nlTagEnabled, nlTotPush, nlTotPop, hp0, hp1, hp2, hr0, hr1, hr2] using hEn
    | waitEv b =>
      rw [ht] at hEn
      rcases hE b with ⟨hs0, hs1, hs2, hc0, hc1, hc2⟩
      simpa only [nlTagEnabled, nlTotSet, nlTotClr, hs0, hs1, hs2, hc0, hc1, hc2] using hEn
    | _ => trivial

end

@[expose] public section

/-- Complete static 3-core Kahn certificate for `x25519_3bio` (`mask = 7#4`). -/
noncomputable def x25519StaticKahn3 : StaticKahn3 where
  tags0 := c0Tags
  tags1 := c1Tags
  tags2 := c2Tags
  pcs0 := c0Pcs
  pcs1 := c1Pcs
  pcs2 := c2Pcs
  hLen0 := c0Pcs_len
  hLen1 := c1Pcs_len
  hLen2 := c2Pcs_len
  idxClk0 := c0RefStageA.length
  idxClk1 := c0RefStageA.length + c0RefStageB.length
  hClkLt0 := x25519StaticKahn3_hClkLt0
  hClkLt1 := x25519StaticKahn3_hClkLt1
  hClk0Tag := x25519StaticKahn3_hClk0Tag
  hClk1Tag := x25519StaticKahn3_hClk1Tag
  hNoOtherClk0 := x25519StaticKahn3_hNoOtherClk0
  hNoClk1 := x25519StaticKahn3_hNoClk1
  hNoClk2 := x25519StaticKahn3_hNoClk2
  hPos0 := x25519StaticKahn3_hPos0
  hHalt0 := x25519StaticKahn3_hHalt0
  hNoHalt1 := x25519StaticKahn3_hNoHalt1
  hNoHalt2 := x25519StaticKahn3_hNoHalt2
  pushIdx := x25519PushIdx
  popIdx := x25519PopIdx
  waitObs := x25519WaitObs
  outF2Base := 8519
  lastF3Idx := 6128
  SInv := x25519SInv
  hInit := x25519StaticKahn3_hInit
  hBounds := fun _ _ _ h => ⟨h.1, h.2.1, h.2.2.1⟩
  hFifoBounds := x25519StaticKahn3_hFifoBounds
  hEvBounds := x25519StaticKahn3_hEvBounds
  hPushIdx := x25519StaticKahn3_hPushIdx
  hPopIdx := x25519StaticKahn3_hPopIdx
  hSetEv0 := x25519StaticKahn3_hSetEv0
  hClrEv1 := x25519StaticKahn3_hClrEv1
  hWaitObs := x25519StaticKahn3_hWaitObs
  hBeforeClk1 := x25519StaticKahn3_hBeforeClk1
  hDoneFifos := x25519StaticKahn3_hDoneFifos
  hStep0 := x25519StaticKahn3_hStep0
  hStep1 := x25519StaticKahn3_hStep1
  hStep2 := x25519StaticKahn3_hStep2
  waveSched := Classical.choose x25519_full_wave_exists_pub
  hWaveEnd := Classical.choose_spec x25519_full_wave_exists_pub

end

private theorem lastPc_of_eq {pcs₁ pcs₂ : List (BitVec 32)} {t₁ t₂ : List CommTag}
    (hp : pcs₁ = pcs₂) (ht : t₁ = t₂) (h1 : t₁.length - 1 < pcs₁.length)
    (h2 : t₂.length - 1 < pcs₂.length) :
    pcs₁[t₁.length - 1]'h1 = pcs₂[t₂.length - 1]'h2 := by
  subst hp; subst ht; rfl

private theorem x25519StaticKahn3_pcs0_eq : x25519StaticKahn3.pcs0 = c0Pcs := rfl
private theorem x25519StaticKahn3_tags0_eq : x25519StaticKahn3.tags0 = c0Tags := rfl

public section

/-- Core 0's final instruction PC in `x25519StaticKahn3` is `0x0ef8#32`. -/
theorem x25519StaticKahn3_lastPc :
    @GetElem.getElem (List (BitVec 32)) Nat (BitVec 32) (fun xs i => i < xs.length) _
      x25519StaticKahn3.pcs0 (x25519StaticKahn3.tags0.length - 1)
      (Nat.lt_of_lt_of_eq (Nat.sub_lt x25519StaticKahn3.hPos0 (by decide))
        x25519StaticKahn3.hLen0.symm) = 0x0ef8#32 :=
  (lastPc_of_eq x25519StaticKahn3_pcs0_eq x25519StaticKahn3_tags0_eq
    (Nat.lt_of_lt_of_eq (Nat.sub_lt x25519StaticKahn3.hPos0 (by decide))
      x25519StaticKahn3.hLen0.symm) c0Pcs_last_lt_pcs).trans c0Pcs_getElem_last

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio
