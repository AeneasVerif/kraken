/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio.KahnSkelEngine

/-!
# Periodic 3-Zone Arithmetic & Causal-Clock Lifting (`Ed25519_3Bio.KahnSkelBase`)

Unpacks `checkSkMatches3` + `checkPeriodicSkel3With` into `CertFacts`, and proves the 3-zone
periodic lifting lemmas (`zoneOf_spec`, `fullSk_getElem_zone`, `prefixCounts_shift_in_win`,
`needN_at_shift`, `hiN_at_shift`, `needN_mono`, `hiN_sound`, `tot_shift_in_win`,
`step_counts_effect`, `causal_step_of_bound`) for arbitrary `N ≥ 3`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto

@[expose] public section

/-! ## 1. Elementary `Fin 3` / `progGet` / `progInc` / `tripleLe` Helpers -/

theorem progGet_inc_same_ks (q : Nat × Nat × Nat) (c : Fin 3) :
    progGet (progInc q c) c = progGet q c + 1 := by
  rcases c with ⟨n, hn⟩
  match n, hn with | 0, _ | 1, _ | 2, _ => rfl

theorem progGet_inc_ne_ks (q : Nat × Nat × Nat) {c d : Fin 3} (hne : d ≠ c) :
    progGet (progInc q c) d = progGet q d := by
  rcases c with ⟨a, ha⟩
  rcases d with ⟨b, hb⟩
  have hab : b ≠ a := fun h => hne (Fin.ext h)
  match a, ha, b, hb with
  | 0, _, 0, _ | 1, _, 1, _ | 2, _, 2, _ => exact absurd rfl hab
  | 0, _, 1, _ | 0, _, 2, _ | 1, _, 0, _ | 1, _, 2, _ | 2, _, 0, _ | 2, _, 1, _ => rfl

theorem tripleLe_iff (a b : Nat × Nat × Nat) :
    tripleLe a b = true ↔ ∀ d : Fin 3, progGet a d ≤ progGet b d := by
  simp only [tripleLe, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨h0, h1⟩, h2⟩ ⟨n, hn⟩
    match n, hn with | 0, _ => exact h0 | 1, _ => exact h1 | 2, _ => exact h2
  · intro h
    exact ⟨⟨h 0, h 1⟩, h 2⟩

theorem sum3_step_same (f : Fin 3 → Nat → Nat) (q : Nat × Nat × Nat) (c : Fin 3) :
    let q' := progInc q c
    f 0 q'.1 + f 1 q'.2.1 + f 2 q'.2.2 + f c (progGet q c) =
      f 0 q.1 + f 1 q.2.1 + f 2 q.2.2 + f c (progGet q c + 1) := by
  dsimp only
  have hDisj : c = 0 ∨ c = 1 ∨ c = 2 := by
    rcases c with ⟨n, hn⟩
    match n, hn with
    | 0, _ => exact .inl rfl
    | 1, _ => exact .inr (.inl rfl)
    | 2, _ => exact .inr (.inr rfl)
  rcases hDisj with rfl | rfl | rfl
  · change f 0 (q.1 + 1) + f 1 q.2.1 + f 2 q.2.2 + f 0 q.1 =
      f 0 q.1 + f 1 q.2.1 + f 2 q.2.2 + f 0 (q.1 + 1); omega
  · change f 0 q.1 + f 1 (q.2.1 + 1) + f 2 q.2.2 + f 1 q.2.1 =
      f 0 q.1 + f 1 q.2.1 + f 2 q.2.2 + f 1 (q.2.1 + 1); omega
  · change f 0 q.1 + f 1 q.2.1 + f 2 (q.2.2 + 1) + f 2 q.2.2 =
      f 0 q.1 + f 1 q.2.1 + f 2 q.2.2 + f 2 (q.2.2 + 1); omega

theorem sum3_le {a0 a1 a2 b0 b1 b2 : Nat}
    (h0 : a0 ≤ b0) (h1 : a1 ≤ b1) (h2 : a2 ≤ b2) :
    a0 + a1 + a2 ≤ b0 + b1 + b2 := by
  omega

/-! ## 2. Unpacked `M = 3` Certificate Facts (`CertFacts`) -/

/-- Unpacked propositional consequences of `checkSkMatches3` and `checkPeriodicSkel3With`. -/
structure CertFacts (P : PeriodicSkel) (sk0 sk1 sk2 : BTree SkelOp) (C : SkelCert3) : Prop where
  lrep_pos : ∀ c : Fin 3, 0 < (P.repSk c).length
  l3_bound : ∀ c : Fin 3, P.lenN 3 c + 1 ≤ 4096
  skT_eq : ∀ (c : Fin 3) (k : Nat) (hk : k < P.lenN 3 c),
    (match c.val with | 0 => sk0 | 1 => sk1 | _ => sk2).get .halt k =
      (P.fullSk 3 c)[k]'(by rw [P.fullSk_length]; exact hk)
  cnt_eq : ∀ (c : Fin 3) (k : Nat), k ≤ P.lenN 3 c →
    (C.cnt c).get .zero k = prefixCounts (P.fullSk 3 c) k
  need3_zero : ∀ c : Fin 3, (C.need c).get (0, 0, 0) 0 = (0, 0, 0)
  need3_self : ∀ (c : Fin 3) (k : Nat), k ≤ P.lenN 3 c →
    progGet ((C.need c).get (0, 0, 0) k) c = k
  need3_mono : ∀ (c d : Fin 3) {k₁ k₂ : Nat}, k₁ ≤ k₂ → k₂ ≤ P.lenN 3 c →
    progGet ((C.need c).get (0, 0, 0) k₁) d ≤ progGet ((C.need c).get (0, 0, 0) k₂) d
  hi3_le : ∀ (c d : Fin 3) (k : Nat), k ≤ P.lenN 3 c →
    progGet ((C.hi c).get (0, 0, 0) k) d ≤ P.lenN 3 d
  hi3_sound : ∀ (c d : Fin 3) (k kd : Nat), k ≤ P.lenN 3 c → kd ≤ P.lenN 3 d →
    progGet ((C.need d).get (0, 0, 0) kd) c ≤ k →
    kd ≤ progGet ((C.hi c).get (0, 0, 0) k) d
  need3_r1 : ∀ (c : Fin 3) (off : Nat), off < (P.repSk c).length →
    (C.need c).get (0, 0, 0) ((P.preSk c).length + (P.repSk c).length + off) =
      P.shiftTriple 1 ((C.need c).get (0, 0, 0) ((P.preSk c).length + off))
  need3_r2 : ∀ (c : Fin 3) (off : Nat), off < (P.repSk c).length →
    (C.need c).get (0, 0, 0) ((P.preSk c).length + 2 * (P.repSk c).length + off) =
      P.shiftTriple 1 ((C.need c).get (0, 0, 0) ((P.preSk c).length + (P.repSk c).length + off))
  need3_bd : ∀ c : Fin 3,
    (C.need c).get (0, 0, 0) ((P.preSk c).length + 2 * (P.repSk c).length) =
      P.shiftTriple 1 ((C.need c).get (0, 0, 0) ((P.preSk c).length + (P.repSk c).length))
  hi3_r1 : ∀ (c : Fin 3) (off : Nat), off < (P.repSk c).length →
    (C.hi c).get (0, 0, 0) ((P.preSk c).length + (P.repSk c).length + off) =
      P.shiftTriple 1 ((C.hi c).get (0, 0, 0) ((P.preSk c).length + off))
  hi3_bd : ∀ c : Fin 3,
    (C.hi c).get (0, 0, 0) ((P.preSk c).length + 2 * (P.repSk c).length) =
      P.shiftTriple 1 ((C.hi c).get (0, 0, 0) ((P.preSk c).length + (P.repSk c).length))
  end_win2 : ∀ (c d : Fin 3),
    inZoneWin P 2 d (progGet ((C.need c).get (0, 0, 0) (P.lenN 3 c)) d) = true ∧
    inZoneWin P 2 d (progGet ((C.hi c).get (0, 0, 0) (P.lenN 3 c)) d) = true
  need3_end0 : (C.need 0).get (0, 0, 0) (P.lenN 3 0) = (P.lenN 3 0, P.lenN 3 1, P.lenN 3 2)
  rep_pu : ∀ f : FifoId,
    (listCounts (P.repSk 0)).pu f + (listCounts (P.repSk 1)).pu f +
      (listCounts (P.repSk 2)).pu f = P.repDeltaF.get f
  rep_po : ∀ f : FifoId,
    (listCounts (P.repSk 0)).po f + (listCounts (P.repSk 1)).po f +
      (listCounts (P.repSk 2)).po f = P.repDeltaF.get f
  rep_ev : ∀ b : Fin 5,
    (listCounts (P.repSk 0)).es b + (listCounts (P.repSk 1)).es b +
      (listCounts (P.repSk 2)).es b =
    (listCounts (P.repSk 0)).ec b + (listCounts (P.repSk 1)).ec b +
      (listCounts (P.repSk 2)).ec b
  step3_ok : ∀ (c : Fin 3) (k : Nat) (hk : k < P.lenN 3 c),
    checkStep3 P C c k ((P.fullSk 3 c)[k]'(by rw [P.fullSk_length]; exact hk)) = true
  sched_pre : checkSchedFrag P (fun c => match c.val with | 0 => sk0 | 1 => sk1 | _ => sk2) C
    P.preSched (0, 0, 0) = some ((P.preSk 0).length, (P.preSk 1).length, (P.preSk 2).length)
  sched_rep : checkSchedFrag P (fun c => match c.val with | 0 => sk0 | 1 => sk1 | _ => sk2) C
    P.repSched ((P.preSk 0).length, (P.preSk 1).length, (P.preSk 2).length) =
    some (P.shiftTriple 1 ((P.preSk 0).length, (P.preSk 1).length, (P.preSk 2).length))
  sched_post : checkSchedFrag P (fun c => match c.val with | 0 => sk0 | 1 => sk1 | _ => sk2) C
    P.postSched (P.shiftTriple 3 ((P.preSk 0).length, (P.preSk 1).length, (P.preSk 2).length)) =
    some (P.lenN 3 0, P.lenN 3 1, P.lenN 3 2)

theorem unpackCertFacts (P : PeriodicSkel) (sk0 sk1 sk2 : BTree SkelOp) (C : SkelCert3)
    (hSk : checkSkMatches3 P sk0 sk1 sk2 = true)
    (hCert : checkPeriodicSkel3With P sk0 sk1 sk2 C = true) :
    CertFacts P sk0 sk1 sk2 C := by
  simp only [checkSkMatches3, Bool.and_eq_true] at hSk
  have hSkT : ∀ (c : Fin 3) (k : Nat) (hk : k < P.lenN 3 c),
      (match c.val with | 0 => sk0 | 1 => sk1 | _ => sk2).get .halt k =
        (P.fullSk 3 c)[k]'(by rw [P.fullSk_length]; exact hk) := by
    intro ⟨n, hn⟩ k hk
    have hk' : k < (P.fullSk 3 ⟨n, hn⟩).length := by rw [P.fullSk_length]; exact hk
    match n, hn with
    | 0, _ => simpa using checkSkMatchesAux_sound sk0 0 (P.fullSk 3 0) hSk.1.1 k hk'
    | 1, _ => simpa using checkSkMatchesAux_sound sk1 0 (P.fullSk 3 1) hSk.1.2 k hk'
    | 2, _ => simpa using checkSkMatchesAux_sound sk2 0 (P.fullSk 3 2) hSk.2 k hk'
  dsimp only [checkPeriodicSkel3With] at hCert
  simp only [Bool.and_eq_true] at hCert
  rcases hCert with ⟨⟨⟨⟨⟨hc0, hcBound⟩, hcEnd⟩, hcDelta⟩, hcSteps⟩, hcSched⟩
  have hC0All := fin3All_true hc0
  have hLrep : ∀ c : Fin 3, 0 < (P.repSk c).length := fun c => by
    have h := hC0All c
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1.1.1.1
  have hL3Bd : ∀ c : Fin 3, P.lenN 3 c + 1 ≤ 4096 := fun c => by
    have h := hC0All c
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1.1.1.2
  have hCntEq : ∀ (c : Fin 3) (k : Nat), k ≤ P.lenN 3 c →
      (C.cnt c).get .zero k = prefixCounts (P.fullSk 3 c) k := by
    intro c k hk
    have h := hC0All c
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    have hStepAll := natAll_true (by have := hL3Bd c; omega) h.1.1.2
    induction k with
    | zero => exact h.1.1.1.2
    | succ m ih =>
      have hm : m < P.lenN 3 c := by omega
      have hs := hStepAll m hm
      simp only [beq_iff_eq] at hs
      rw [hs, ih (by omega),
        prefixCounts_step (P.fullSk 3 c) m (by rw [P.fullSk_length]; exact hm)]
      congr 1
      rcases c with ⟨n, hn⟩
      match n, hn with
      | 0, _ => exact hSkT 0 m hm
      | 1, _ => exact hSkT 1 m hm
      | 2, _ => exact hSkT 2 m hm
  have hNeedZero : ∀ c : Fin 3, (C.need c).get (0, 0, 0) 0 = (0, 0, 0) := fun c => by
    have h := hC0All c
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact h.1.2
  have hKAll : ∀ (c : Fin 3) (k : Nat), k ≤ P.lenN 3 c →
      progGet ((C.need c).get (0, 0, 0) k) c = k ∧
      (k = P.lenN 3 c ∨
        ∀ d : Fin 3, progGet ((C.need c).get (0, 0, 0) k) d ≤
          progGet ((C.need c).get (0, 0, 0) (k + 1)) d) ∧
      ∀ d : Fin 3,
        let hd := progGet ((C.hi c).get (0, 0, 0) k) d
        hd ≤ P.lenN 3 d ∧
        (hd = P.lenN 3 d ∨ k < progGet ((C.need d).get (0, 0, 0) (hd + 1)) c) := by
    intro c k hk
    have h := hC0All c
    simp only [Bool.and_eq_true] at h
    have ha := natAll_true (hL3Bd c) h.2 k (by omega)
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, tripleLe_iff] at ha
    refine ⟨ha.1.1, ha.1.2, fun d => ?_⟩
    have hd := fin3All_true ha.2 d
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hd
    exact hd
  have hMono : ∀ (c d : Fin 3) {k₁ k₂ : Nat}, k₁ ≤ k₂ → k₂ ≤ P.lenN 3 c →
      progGet ((C.need c).get (0, 0, 0) k₁) d ≤ progGet ((C.need c).get (0, 0, 0) k₂) d := by
    intro c d k₁ k₂ hle hbd
    induction k₂ with
    | zero =>
      have h0 : k₁ = 0 := by omega
      subst h0
      exact Nat.le_refl _
    | succ m ih =>
      by_cases heq : k₁ = m + 1
      · subst heq
        exact Nat.le_refl _
      · have h1 := ih (by omega) (by omega)
        have h2 := (hKAll c m (by omega)).2.1
        rcases h2 with hEq | hLe
        · omega
        · exact Nat.le_trans h1 (hLe d)
  have hHiSound : ∀ (c d : Fin 3) (k kd : Nat), k ≤ P.lenN 3 c → kd ≤ P.lenN 3 d →
      progGet ((C.need d).get (0, 0, 0) kd) c ≤ k →
      kd ≤ progGet ((C.hi c).get (0, 0, 0) k) d := by
    intro c d k kd hk hkd hle
    have ⟨_, hDisj⟩ := (hKAll c k hk).2.2 d
    rcases hDisj with hEnd | hLt
    · rw [hEnd]
      exact hkd
    · exact Classical.byContradiction fun hgt => by
        have h1 : progGet ((C.hi c).get (0, 0, 0) k) d + 1 ≤ kd := by omega
        have h2 := hMono d c h1 hkd
        omega
  have hBAll := fin3All_true hcBound
  have hB1 : ∀ c : Fin 3,
      (C.need c).get (0, 0, 0) ((P.preSk c).length + 2 * (P.repSk c).length) =
        P.shiftTriple 1 ((C.need c).get (0, 0, 0) ((P.preSk c).length + (P.repSk c).length)) ∧
      (C.hi c).get (0, 0, 0) ((P.preSk c).length + 2 * (P.repSk c).length) =
        P.shiftTriple 1 ((C.hi c).get (0, 0, 0) ((P.preSk c).length + (P.repSk c).length)) ∧
      (∀ off < (P.repSk c).length,
        (C.need c).get (0, 0, 0) ((P.preSk c).length + (P.repSk c).length + off) =
          P.shiftTriple 1 ((C.need c).get (0, 0, 0) ((P.preSk c).length + off)) ∧
        (C.need c).get (0, 0, 0) ((P.preSk c).length + 2 * (P.repSk c).length + off) =
          P.shiftTriple 1 ((C.need c).get (0, 0, 0)
            ((P.preSk c).length + (P.repSk c).length + off)) ∧
        (C.hi c).get (0, 0, 0) ((P.preSk c).length + (P.repSk c).length + off) =
          P.shiftTriple 1 ((C.hi c).get (0, 0, 0) ((P.preSk c).length + off))) ∧
      (∀ d, inZoneWin P 2 d (progGet ((C.need c).get (0, 0, 0) (P.lenN 3 c)) d) = true ∧
            inZoneWin P 2 d (progGet ((C.hi c).get (0, 0, 0) (P.lenN 3 c)) d) = true) := by
    intro c
    have h := hBAll c
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    have hLrepBd : (P.repSk c).length ≤ 4096 := by
      have := hL3Bd c
      simp only [PeriodicSkel.lenN] at this
      omega
    refine ⟨h.1.1.1.1, h.1.1.1.2, fun off hoff => ?_, fun d =>
      ⟨fin3All_true h.1.2 d, fin3All_true h.2 d⟩⟩
    have ho := natAll_true hLrepBd h.1.1.2 off hoff
    simp only [Bool.and_eq_true, beq_iff_eq] at ho
    exact ⟨ho.1.1, ho.1.2, ho.2⟩
  simp only [beq_iff_eq] at hcEnd hcDelta hcSched
  have hDeltaF := fin4All_true hcDelta.1
  have hDeltaE := fin5All_true hcDelta.2
  refine ⟨hLrep, hL3Bd, hSkT, hCntEq, hNeedZero, fun c k hk => (hKAll c k hk).1, hMono,
    fun c d k hk => ((hKAll c k hk).2.2 d).1, hHiSound,
    fun c off ho => ((hB1 c).2.2.1 off ho).1,
    fun c off ho => ((hB1 c).2.2.1 off ho).2.1,
    fun c => (hB1 c).1,
    fun c off ho => ((hB1 c).2.2.1 off ho).2.2,
    fun c => (hB1 c).2.1,
    fun c d => (hB1 c).2.2.2 d,
    hcEnd,
    fun f => by
      have hf := hDeltaF f
      simp only [Bool.and_eq_true, beq_iff_eq, CoreCounts.add_pu] at hf
      omega,
    fun f => by
      have hf := hDeltaF f
      simp only [Bool.and_eq_true, beq_iff_eq, CoreCounts.add_po] at hf
      omega,
    fun b => by
      have hb := hDeltaE b
      simp only [beq_iff_eq, CoreCounts.add_es, CoreCounts.add_ec] at hb
      omega,
    fun c k hk => ?_,
    hcSched.1.1, hcSched.1.2, hcSched.2⟩
  have hcs := natAll_true (by have := hL3Bd c; omega) (fin3All_true hcSteps c) k hk
  rcases c with ⟨n, hn⟩
  match n, hn with
  | 0, _ => have hEq := hSkT 0 k hk; exact (congrArg (checkStep3 P C 0 k) hEq).symm.trans hcs
  | 1, _ => have hEq := hSkT 1 k hk; exact (congrArg (checkStep3 P C 1 k) hEq).symm.trans hcs
  | 2, _ => have hEq := hSkT 2 k hk; exact (congrArg (checkStep3 P C 2 k) hEq).symm.trans hcs

/-! ## 3. 3-Zone Arithmetic & Periodic Shift Lemmas (`N ≥ 3`) -/

theorem zoneOf_spec (P : PeriodicSkel) {N : Nat} (hN : 3 ≤ N) (c : Fin 3)
    (hPos : 0 < (P.repSk c).length) {k : Nat} (hk : k ≤ P.lenN N c) :
    let (k3, s) := P.zoneOf N c k
    k = k3 + s * (P.repSk c).length ∧
    s ≤ N - 3 ∧
    k3 ≤ P.lenN 3 c ∧
    (k < (P.preSk c).length + (P.repSk c).length →
      s = 0 ∧ k3 = k ∧ zoneIdxOf P c k3 = 0) ∧
    ((P.preSk c).length + (P.repSk c).length ≤ k →
      k < (P.preSk c).length + (N - 1) * (P.repSk c).length →
      (P.preSk c).length + (P.repSk c).length ≤ k3 ∧
      k3 < (P.preSk c).length + 2 * (P.repSk c).length ∧
      s ≤ N - 3 ∧ zoneIdxOf P c k3 = 1) ∧
    ((P.preSk c).length + (N - 1) * (P.repSk c).length ≤ k →
      s = N - 3 ∧ (P.preSk c).length + 2 * (P.repSk c).length ≤ k3 ∧
      (k < P.lenN N c → k3 < P.lenN 3 c ∧ zoneIdxOf P c k3 = 2)) := by
  dsimp only [PeriodicSkel.zoneOf, PeriodicSkel.lenN, zoneIdxOf] at hk ⊢
  by_cases h0 : k < (P.preSk c).length + (P.repSk c).length
  · simp only [h0, ↓reduceIte]
    refine ⟨by omega, by omega, by omega, fun _ => ⟨trivial, trivial, trivial⟩,
      fun h => by omega, fun h => by
        have h1 : 2 * (P.repSk c).length ≤ (N - 1) * (P.repSk c).length :=
          Nat.mul_le_mul_right (P.repSk c).length (by omega)
        omega⟩
  · by_cases h1 : k < (P.preSk c).length + (N - 1) * (P.repSk c).length
    · simp only [h0, h1, ↓reduceIte]
      have hdm := Nat.div_add_mod (k - (P.preSk c).length) (P.repSk c).length
      have hmod := Nat.mod_lt (k - (P.preSk c).length) hPos
      have hq1 : 1 ≤ (k - (P.preSk c).length) / (P.repSk c).length :=
        Classical.byContradiction fun hlt => by
          have hq0 : (k - (P.preSk c).length) / (P.repSk c).length = 0 :=
            Nat.lt_one_iff.mp (Nat.lt_of_not_ge hlt)
          rw [hq0, Nat.mul_zero, Nat.zero_add] at hdm
          omega
      have hqhi : (k - (P.preSk c).length) / (P.repSk c).length < N - 1 :=
        Classical.byContradiction fun hge => by
          have hmul := Nat.mul_le_mul_right (P.repSk c).length
            (show N - 1 ≤ (k - (P.preSk c).length) / (P.repSk c).length by omega)
          rw [Nat.mul_comm] at hdm
          omega
      have hEq : k = (P.preSk c).length + (P.repSk c).length +
          (k - (P.preSk c).length) % (P.repSk c).length +
          ((k - (P.preSk c).length) / (P.repSk c).length - 1) * (P.repSk c).length := by
        have h1' : ((k - (P.preSk c).length) / (P.repSk c).length - 1) * (P.repSk c).length +
            (P.repSk c).length =
            ((k - (P.preSk c).length) / (P.repSk c).length) * (P.repSk c).length := by
          have := Nat.add_mul ((k - (P.preSk c).length) / (P.repSk c).length - 1) 1
            (P.repSk c).length
          rw [Nat.one_mul, show (k - (P.preSk c).length) / (P.repSk c).length - 1 + 1 =
            (k - (P.preSk c).length) / (P.repSk c).length by omega] at this
          omega
        rw [Nat.mul_comm] at hdm
        omega
      have hGe3 : 3 * (P.repSk c).length ≤ N * (P.repSk c).length :=
        Nat.mul_le_mul_right (P.repSk c).length hN
      refine ⟨hEq, by omega, by omega, fun h => h.elim,
        fun _ _ => ⟨by omega, by omega, by omega, by
          simp only [show ¬((P.preSk c).length + (P.repSk c).length +
              (k - (P.preSk c).length) % (P.repSk c).length <
              (P.preSk c).length + (P.repSk c).length) by omega, ↓reduceIte,
            show (P.preSk c).length + (P.repSk c).length +
              (k - (P.preSk c).length) % (P.repSk c).length <
              (P.preSk c).length + 2 * (P.repSk c).length by omega]⟩, fun h => by omega⟩
    · simp only [h0, h1, ↓reduceIte]
      have hmul : (N - 3) * (P.repSk c).length + 2 * (P.repSk c).length =
          (N - 1) * (P.repSk c).length := by
        rw [← Nat.add_mul, show N - 3 + 2 = N - 1 by omega]
      have hmul3 : (N - 3) * (P.repSk c).length + 3 * (P.repSk c).length =
          N * (P.repSk c).length := by
        rw [← Nat.add_mul, show N - 3 + 3 = N by omega]
      refine ⟨by omega, Nat.le_refl _, by omega, fun h => h.elim, fun _ h => h.elim,
        fun _ => ⟨trivial, by omega, fun hlt => ⟨by omega, by
          simp only [show ¬(k - (N - 3) * (P.repSk c).length <
              (P.preSk c).length + (P.repSk c).length) by omega, ↓reduceIte,
            show ¬(k - (N - 3) * (P.repSk c).length <
              (P.preSk c).length + 2 * (P.repSk c).length) by omega]⟩⟩⟩

theorem fullSk_getElem_split (P : PeriodicSkel) (N : Nat) (c : Fin 3)
    (hPos : 0 < (P.repSk c).length) (k : Nat) (hk : k < P.lenN N c) :
    let lp := (P.preSk c).length
    let lr := (P.repSk c).length
    let el := (P.fullSk N c)[k]'(by rw [P.fullSk_length]; exact hk)
    (k < lp → ∃ h : k < lp, el = (P.preSk c)[k]'h) ∧
    (lp ≤ k → k < lp + N * lr →
      let r := (k - lp) / lr
      let off := (k - lp) % lr
      ∃ _hr : r < N, ∃ ho : off < lr,
        el = shiftSkelOp (scaleVec4 r P.repDeltaF) ((P.repSk c)[off]'ho)) ∧
    (lp + N * lr ≤ k →
      ∃ h : k - (lp + N * lr) < (P.postSk c).length,
        el = shiftSkelOp (scaleVec4 (N - 3) P.repDeltaF)
          ((P.postSk c)[k - (lp + N * lr)]'h)) := by
  dsimp only
  have hRepLen : (repeatShiftOps P.repDeltaF (P.repSk c) N).length = N * (P.repSk c).length :=
    repeatShiftOps_length _ _ _
  have hPreRepLen : (P.preSk c ++ repeatShiftOps P.repDeltaF (P.repSk c) N).length =
      (P.preSk c).length + N * (P.repSk c).length := by
    rw [List.length_append, hRepLen]
  refine ⟨fun hlt => ⟨hlt, ?_⟩, fun hlo hhi => ?_, fun hge => ?_⟩
  · simp only [PeriodicSkel.fullSk]
    rw [List.getElem_append_left (by rw [hPreRepLen]; omega), List.getElem_append_left hlt]
  · have hmod := Nat.mod_lt (k - (P.preSk c).length) hPos
    have hdm := Nat.div_add_mod (k - (P.preSk c).length) (P.repSk c).length
    have hr : (k - (P.preSk c).length) / (P.repSk c).length < N :=
      Classical.byContradiction fun hge' => by
        have := Nat.mul_le_mul_right (P.repSk c).length
          (show N ≤ (k - (P.preSk c).length) / (P.repSk c).length by omega)
        rw [Nat.mul_comm] at hdm
        omega
    refine ⟨hr, hmod, ?_⟩
    simp only [PeriodicSkel.fullSk]
    rw [List.getElem_append_left (by rw [hPreRepLen]; omega), List.getElem_append_right hlo]
    have hIdx : k - (P.preSk c).length =
        (k - (P.preSk c).length) / (P.repSk c).length * (P.repSk c).length +
        (k - (P.preSk c).length) % (P.repSk c).length := by
      rw [Nat.mul_comm] at hdm
      omega
    have hR := repeatShiftOpsAux_getElem P.repDeltaF (P.repSk c) N 0
      ((k - (P.preSk c).length) / (P.repSk c).length)
      ((k - (P.preSk c).length) % (P.repSk c).length) hr hmod
      (by rw [repeatShiftOpsAux_length]; omega)
    simp only [Nat.zero_add] at hR
    dsimp only [repeatShiftOps]
    have hCongr : ∀ {l : List SkelOp} {i j : Nat} {hi : i < l.length} {hj : j < l.length},
        i = j → l[i]'hi = l[j]'hj := fun h => by subst h; rfl
    exact (hCongr hIdx).trans hR
  · have hpo : k - ((P.preSk c).length + N * (P.repSk c).length) < (P.postSk c).length := by
      simp only [PeriodicSkel.lenN] at hk
      omega
    refine ⟨hpo, ?_⟩
    simp only [PeriodicSkel.fullSk]
    rw [List.getElem_append_right (by rw [hPreRepLen]; exact hge), List.getElem_map]
    have hCongr : ∀ {l : List SkelOp} {i j : Nat} {hi : i < l.length} {hj : j < l.length},
        i = j → l[i]'hi = l[j]'hj := fun h => by subst h; rfl
    exact congrArg (shiftSkelOp (scaleVec4 (N - 3) P.repDeltaF))
      (hCongr (by rw [hPreRepLen]))

theorem shiftSkelOp_add (a b : Nat) (dF : Vec4 Nat) (op : SkelOp) :
    shiftSkelOp (scaleVec4 a dF) (shiftSkelOp (scaleVec4 b dF) op) =
      shiftSkelOp (scaleVec4 (b + a) dF) op := by
  cases op with
  | push f idx any => simp only [shiftSkelOp, scaleVec4_get, Nat.add_mul, Nat.add_assoc]
  | pop f idx => simp only [shiftSkelOp, scaleVec4_get, Nat.add_mul, Nat.add_assoc]
  | evSet _ | evClr _ | evWait _ | halt => rfl

theorem fullSk_getElem_zone (P : PeriodicSkel) {N : Nat} (hN : 3 ≤ N) (c : Fin 3)
    (hPos : 0 < (P.repSk c).length) {k : Nat} (hk : k < P.lenN N c) :
    let (k3, s) := P.zoneOf N c k
    ∃ hk3 : k3 < P.lenN 3 c,
      (P.fullSk N c)[k]'(by rw [P.fullSk_length]; exact hk) =
        shiftSkelOp (scaleVec4 s P.repDeltaF)
          ((P.fullSk 3 c)[k3]'(by rw [P.fullSk_length]; exact hk3)) := by
  have hz := zoneOf_spec P hN c hPos (Nat.le_of_lt hk)
  rcases hzo : P.zoneOf N c k with ⟨k3, s⟩
  rw [hzo] at hz
  obtain ⟨hEq, hs, _, hz0, hz1, hz2⟩ := hz
  have hSN := fullSk_getElem_split P N c hPos k hk
  by_cases h0 : k < (P.preSk c).length + (P.repSk c).length
  · obtain ⟨hs0, hk3Eq, _⟩ := hz0 h0
    subst hs0
    rw [hk3Eq]
    have hk3 : k < P.lenN 3 c := by simp only [PeriodicSkel.lenN]; omega
    refine ⟨hk3, ?_⟩
    have hS3 := fullSk_getElem_split P 3 c hPos k hk3
    have hSh0 : ∀ op, shiftSkelOp (scaleVec4 0 P.repDeltaF) op = op := fun op => by
      cases op <;> simp [shiftSkelOp, scaleVec4_get]
    rw [hSh0]
    by_cases hp : k < (P.preSk c).length
    · obtain ⟨_, he1⟩ := hSN.1 hp
      obtain ⟨_, he2⟩ := hS3.1 hp
      rw [he1, he2]
    · obtain ⟨_, _, he1⟩ := hSN.2.1 (by omega)
        (by have := Nat.mul_le_mul_right (P.repSk c).length (show 1 ≤ N by omega); omega)
      obtain ⟨_, _, he2⟩ := hS3.2.1 (by omega) (by omega)
      rw [he1, he2]
  · by_cases h1 : k < (P.preSk c).length + (N - 1) * (P.repSk c).length
    · obtain ⟨hlo3, hhi3, _, _⟩ := hz1 (by omega) h1
      have hk3 : k3 < P.lenN 3 c := by simp only [PeriodicSkel.lenN]; omega
      refine ⟨hk3, ?_⟩
      have hS3 := fullSk_getElem_split P 3 c hPos k3 hk3
      have hhiN : k < (P.preSk c).length + N * (P.repSk c).length := by
        have := Nat.mul_le_mul_right (P.repSk c).length (show N - 1 ≤ N by omega)
        omega
      obtain ⟨_, _, he1⟩ := hSN.2.1 (by omega) hhiN
      obtain ⟨_, _, he2⟩ := hS3.2.1 (by omega) (by omega)
      have hModEq : (k - (P.preSk c).length) % (P.repSk c).length =
          (k3 - (P.preSk c).length) % (P.repSk c).length := by
        have : k - (P.preSk c).length = (k3 - (P.preSk c).length) + s * (P.repSk c).length := by
          omega
        rw [this, Nat.add_mul_mod_self_right]
      have hDiv3 : (k3 - (P.preSk c).length) / (P.repSk c).length = 1 := by
        have h1' : k3 - (P.preSk c).length =
            (k3 - (P.preSk c).length - (P.repSk c).length) + 1 * (P.repSk c).length := by omega
        rw [h1', Nat.add_mul_div_right _ _ hPos, Nat.div_eq_of_lt (by omega)]
      have hDivN : (k - (P.preSk c).length) / (P.repSk c).length = 1 + s := by
        have : k - (P.preSk c).length = (k3 - (P.preSk c).length) + s * (P.repSk c).length := by
          omega
        rw [this, Nat.add_mul_div_right _ _ hPos, hDiv3]
      rw [he1, he2, shiftSkelOp_add, hDiv3, hDivN]
      simp only [hModEq]
    · obtain ⟨rfl, hlo3, hlt3⟩ := hz2 (by omega)
      have hk3 : k3 < P.lenN 3 c := (hlt3 hk).1
      refine ⟨hk3, ?_⟩
      have hS3 := fullSk_getElem_split P 3 c hPos k3 hk3
      have hmul3 : (N - 3) * (P.repSk c).length + 3 * (P.repSk c).length =
          N * (P.repSk c).length := by
        rw [← Nat.add_mul, show N - 3 + 3 = N by omega]
      by_cases hltR : k < (P.preSk c).length + N * (P.repSk c).length
      · obtain ⟨_, _, he1⟩ := hSN.2.1 (by omega) hltR
        obtain ⟨_, _, he2⟩ := hS3.2.1 (by omega) (by omega)
        have hModEq : (k - (P.preSk c).length) % (P.repSk c).length =
            (k3 - (P.preSk c).length) % (P.repSk c).length := by
          have : k - (P.preSk c).length =
              (k3 - (P.preSk c).length) + (N - 3) * (P.repSk c).length := by omega
          rw [this, Nat.add_mul_mod_self_right]
        have hDiv3 : (k3 - (P.preSk c).length) / (P.repSk c).length = 2 := by
          have h1' : k3 - (P.preSk c).length =
              (k3 - (P.preSk c).length - 2 * (P.repSk c).length) + 2 * (P.repSk c).length := by
            omega
          rw [h1', Nat.add_mul_div_right _ _ hPos, Nat.div_eq_of_lt (by omega)]
        have hDivN : (k - (P.preSk c).length) / (P.repSk c).length = 2 + (N - 3) := by
          have : k - (P.preSk c).length =
              (k3 - (P.preSk c).length) + (N - 3) * (P.repSk c).length := by omega
          rw [this, Nat.add_mul_div_right _ _ hPos, hDiv3]
        rw [he1, he2, shiftSkelOp_add, hDiv3, hDivN]
        simp only [hModEq]
      · obtain ⟨_, he1⟩ := hSN.2.2 (by omega)
        obtain ⟨_, he2⟩ := hS3.2.2 (by omega)
        have hSubEq : k - ((P.preSk c).length + N * (P.repSk c).length) =
            k3 - ((P.preSk c).length + 3 * (P.repSk c).length) := by omega
        rw [he1, he2, shiftSkelOp_add, Nat.sub_self, Nat.zero_add]
        simp only [hSubEq]

theorem prefixCounts_fullSk (P : PeriodicSkel) (N : Nat) (c : Fin 3)
    (hPos : 0 < (P.repSk c).length) {k : Nat} (_hk : k ≤ P.lenN N c) :
    (k ≤ (P.preSk c).length → prefixCounts (P.fullSk N c) k = prefixCounts (P.preSk c) k) ∧
    ((P.preSk c).length ≤ k → k ≤ (P.preSk c).length + N * (P.repSk c).length →
      prefixCounts (P.fullSk N c) k =
        (listCounts (P.preSk c)).add
          (((listCounts (P.repSk c)).scale ((k - (P.preSk c).length) / (P.repSk c).length)).add
            (prefixCounts (P.repSk c) ((k - (P.preSk c).length) % (P.repSk c).length)))) ∧
    ((P.preSk c).length + N * (P.repSk c).length ≤ k →
      prefixCounts (P.fullSk N c) k =
        (listCounts (P.preSk c)).add
          (((listCounts (P.repSk c)).scale N).add
            (prefixCounts (P.postSk c) (k - ((P.preSk c).length + N * (P.repSk c).length))))) := by
  have hRepLen : (repeatShiftOps P.repDeltaF (P.repSk c) N).length = N * (P.repSk c).length :=
    repeatShiftOps_length _ _ _
  have hPreRepLen : (P.preSk c ++ repeatShiftOps P.repDeltaF (P.repSk c) N).length =
      (P.preSk c).length + N * (P.repSk c).length := by
    rw [List.length_append, hRepLen]
  refine ⟨fun hle => ?_, fun hlo hhi => ?_, fun hge => ?_⟩
  · simp only [prefixCounts, PeriodicSkel.fullSk]
    rw [List.take_append_of_le_length (by rw [hPreRepLen]; omega),
      List.take_append_of_le_length hle]
  · simp only [prefixCounts, PeriodicSkel.fullSk]
    rw [List.take_append_of_le_length (by rw [hPreRepLen]; omega),
      List.take_append, List.take_of_length_le hlo, listCounts_append]
    have hdm := Nat.div_add_mod (k - (P.preSk c).length) (P.repSk c).length
    have hmod := Nat.mod_lt (k - (P.preSk c).length) hPos
    have hr : (k - (P.preSk c).length) / (P.repSk c).length ≤ N :=
      Classical.byContradiction fun hgt => by
        have := Nat.mul_le_mul_right (P.repSk c).length
          (show N + 1 ≤ (k - (P.preSk c).length) / (P.repSk c).length by omega)
        rw [Nat.mul_comm] at hdm
        rw [Nat.add_mul, Nat.one_mul] at this
        omega
    have hIdx : k - (P.preSk c).length =
        (k - (P.preSk c).length) / (P.repSk c).length * (P.repSk c).length +
        (k - (P.preSk c).length) % (P.repSk c).length := by
      rw [Nat.mul_comm] at hdm
      omega
    congr 1
    have hT := repeatShiftOpsAux_take P.repDeltaF (P.repSk c) N 0
      ((k - (P.preSk c).length) / (P.repSk c).length)
      ((k - (P.preSk c).length) % (P.repSk c).length) hr (Nat.le_of_lt hmod) (by omega)
    rw [← hIdx] at hT
    exact hT
  · simp only [prefixCounts, PeriodicSkel.fullSk]
    rw [List.take_append, List.take_of_length_le (by rw [hPreRepLen]; exact hge),
      hPreRepLen, listCounts_append, listCounts_append,
      ← List.map_take, listCounts_map_shift]
    have hRepAll : listCounts (repeatShiftOps P.repDeltaF (P.repSk c) N) =
        (listCounts (P.repSk c)).scale N := by
      have h := repeatShiftOpsAux_take P.repDeltaF (P.repSk c) N 0 N 0 (Nat.le_refl N)
        (Nat.zero_le _) (by omega)
      simp only [Nat.add_zero] at h
      have hTake : (repeatShiftOpsAux P.repDeltaF (P.repSk c) N 0).take
          (N * (P.repSk c).length) = repeatShiftOps P.repDeltaF (P.repSk c) N :=
        List.take_of_length_le (by rw [repeatShiftOpsAux_length]; exact Nat.le_refl _)
      rw [hTake] at h
      simp only [prefixCounts, List.take_zero, listCounts, List.foldl_nil,
        CoreCounts.add_zero_right] at h
      exact h
    rw [hRepAll, CoreCounts.add_assoc]

theorem prefixCounts_shift_in_win (P : PeriodicSkel) {N : Nat} (hN : 3 ≤ N) (d : Fin 3)
    (hPos : 0 < (P.repSk d).length) (z s j3 : Nat) (hz : z = 0 ∨ z = 1 ∨ z = 2) (hs : s ≤ N - 3)
    (hzs : (z = 0 → s = 0) ∧ (z = 2 → s = N - 3))
    (hWin : inZoneWin P z d j3 = true) :
    j3 + s * (P.repSk d).length ≤ P.lenN N d ∧
    prefixCounts (P.fullSk N d) (j3 + s * (P.repSk d).length) =
      (prefixCounts (P.fullSk 3 d) j3).add ((listCounts (P.repSk d)).scale s) := by
  have hAddScale : ∀ (a b : Nat) (x : CoreCounts),
      (x.scale a).add (x.scale b) = x.scale (a + b) := fun a b x => by
    cases x
    simp [CoreCounts.add, CoreCounts.scale, Nat.add_mul]
  have hAddComm : ∀ (a b : CoreCounts), a.add b = b.add a := fun a b => by
    cases a
    cases b
    simp [CoreCounts.add, Nat.add_comm]
  have hScaleZero : ∀ (x y : CoreCounts), x.add (y.scale 0) = x := fun x y => by
    cases x
    cases y
    simp [CoreCounts.add, CoreCounts.scale]
  dsimp only [inZoneWin] at hWin
  rcases hz with rfl | rfl | rfl
  · have hs0 : s = 0 := hzs.1 rfl
    subst hs0
    simp only [beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at hWin
    have hbdN : j3 + 0 * (P.repSk d).length ≤ P.lenN N d := by
      have := Nat.mul_le_mul_right (P.repSk d).length hN
      simp only [PeriodicSkel.lenN]
      omega
    refine ⟨hbdN, ?_⟩
    rw [Nat.zero_mul, Nat.add_zero, hScaleZero]
    have hPN := prefixCounts_fullSk P N d hPos (k := j3)
      (by rw [Nat.zero_mul, Nat.add_zero] at hbdN; exact hbdN)
    have hP3 := prefixCounts_fullSk P 3 d hPos (k := j3)
      (by simp only [PeriodicSkel.lenN]; omega)
    by_cases hlp : j3 ≤ (P.preSk d).length
    · rw [hPN.1 hlp, hP3.1 hlp]
    · rw [hPN.2.1 (by omega)
            (by have := Nat.mul_le_mul_right (P.repSk d).length hN; omega),
          hP3.2.1 (by omega) (by omega)]
  · simp only [show (1 == 0) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
      Bool.and_eq_true, decide_eq_true_eq] at hWin
    have hmul : (s + 3) * (P.repSk d).length ≤ N * (P.repSk d).length :=
      Nat.mul_le_mul_right (P.repSk d).length (by omega)
    rw [Nat.add_mul] at hmul
    have hbdN : j3 + s * (P.repSk d).length ≤ P.lenN N d := by
      simp only [PeriodicSkel.lenN]
      omega
    refine ⟨hbdN, ?_⟩
    have hPN := prefixCounts_fullSk P N d hPos hbdN
    have hP3 := prefixCounts_fullSk P 3 d hPos (k := j3)
      (by simp only [PeriodicSkel.lenN]; omega)
    rw [hPN.2.1 (by omega) (by omega), hP3.2.1 (by omega) (by omega)]
    have hDiv : (j3 + s * (P.repSk d).length - (P.preSk d).length) / (P.repSk d).length =
        (j3 - (P.preSk d).length) / (P.repSk d).length + s := by
      rw [show j3 + s * (P.repSk d).length - (P.preSk d).length =
        (j3 - (P.preSk d).length) + s * (P.repSk d).length by omega,
        Nat.add_mul_div_right _ _ hPos]
    have hMod : (j3 + s * (P.repSk d).length - (P.preSk d).length) % (P.repSk d).length =
        (j3 - (P.preSk d).length) % (P.repSk d).length := by
      rw [show j3 + s * (P.repSk d).length - (P.preSk d).length =
        (j3 - (P.preSk d).length) + s * (P.repSk d).length by omega,
        Nat.add_mul_mod_self_right]
    rw [hDiv, hMod, ← hAddScale, CoreCounts.add_assoc, CoreCounts.add_assoc]
    congr 1
    rw [CoreCounts.add_assoc,
      hAddComm (prefixCounts (P.repSk d) ((j3 - (P.preSk d).length) % (P.repSk d).length)),
      ← CoreCounts.add_assoc]
  · have hs2 : s = N - 3 := hzs.2 rfl
    subst hs2
    simp only [show (2 == 0) = false from rfl, show (2 == 1) = false from rfl,
      Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hWin
    have hmul3 : (N - 3) * (P.repSk d).length + 3 * (P.repSk d).length =
        N * (P.repSk d).length := by
      rw [← Nat.add_mul, show N - 3 + 3 = N by omega]
    have hbdN : j3 + (N - 3) * (P.repSk d).length ≤ P.lenN N d := by
      have := hWin.2
      simp only [PeriodicSkel.lenN] at this ⊢
      omega
    refine ⟨hbdN, ?_⟩
    have hPN := prefixCounts_fullSk P N d hPos hbdN
    have hP3 := prefixCounts_fullSk P 3 d hPos hWin.2
    by_cases hle3 : j3 ≤ (P.preSk d).length + 3 * (P.repSk d).length
    · rw [hPN.2.1 (by omega) (by omega), hP3.2.1 (by omega) hle3]
      have hDiv : (j3 + (N - 3) * (P.repSk d).length - (P.preSk d).length) / (P.repSk d).length =
          (j3 - (P.preSk d).length) / (P.repSk d).length + (N - 3) := by
        rw [show j3 + (N - 3) * (P.repSk d).length - (P.preSk d).length =
          (j3 - (P.preSk d).length) + (N - 3) * (P.repSk d).length by omega,
          Nat.add_mul_div_right _ _ hPos]
      have hMod : (j3 + (N - 3) * (P.repSk d).length - (P.preSk d).length) % (P.repSk d).length =
          (j3 - (P.preSk d).length) % (P.repSk d).length := by
        rw [show j3 + (N - 3) * (P.repSk d).length - (P.preSk d).length =
          (j3 - (P.preSk d).length) + (N - 3) * (P.repSk d).length by omega,
          Nat.add_mul_mod_self_right]
      rw [hDiv, hMod, ← hAddScale, CoreCounts.add_assoc, CoreCounts.add_assoc]
      congr 1
      rw [CoreCounts.add_assoc,
        hAddComm (prefixCounts (P.repSk d) ((j3 - (P.preSk d).length) % (P.repSk d).length)),
        ← CoreCounts.add_assoc]
    · rw [hPN.2.2 (by omega), hP3.2.2 (by omega)]
      have hSub : j3 + (N - 3) * (P.repSk d).length -
          ((P.preSk d).length + N * (P.repSk d).length) =
          j3 - ((P.preSk d).length + 3 * (P.repSk d).length) := by omega
      rw [hSub, show N = 3 + (N - 3) by omega, ← hAddScale, CoreCounts.add_assoc,
        CoreCounts.add_assoc, CoreCounts.add_assoc]
      congr 1
      congr 1
      rw [hAddComm, Nat.add_sub_cancel_left]

/-! ## 4. Lifted `needN`, `hiN`, & Count-Step Lemmas (`N ≥ 3`) -/

theorem needN_at_shift (P : PeriodicSkel) {sk0 sk1 sk2 C} (F : CertFacts P sk0 sk1 sk2 C)
    {N : Nat} (hN : 3 ≤ N) (c : Fin 3) (z s j3 : Nat) (hz : z = 0 ∨ z = 1 ∨ z = 2)
    (hs : s ≤ N - 3) (hzs : (z = 0 → s = 0) ∧ (z = 2 → s = N - 3))
    (hj : (z = 0 → j3 ≤ (P.preSk c).length + 2 * (P.repSk c).length) ∧
          (z = 1 → (P.preSk c).length ≤ j3 ∧ j3 ≤ (P.preSk c).length + 2 * (P.repSk c).length) ∧
          (z = 2 → (P.preSk c).length + (P.repSk c).length ≤ j3 ∧ j3 ≤ P.lenN 3 c)) :
    P.needN C N c (j3 + s * (P.repSk c).length) =
      P.shiftTriple s ((C.need c).get (0, 0, 0) j3) := by
  have hPos := F.lrep_pos c
  have hShiftAdd : ∀ a b t, P.shiftTriple a (P.shiftTriple b t) = P.shiftTriple (b + a) t := by
    intro a b ⟨t0, t1, t2⟩
    simp only [PeriodicSkel.shiftTriple, Nat.add_mul, Nat.add_assoc]
  have hShift0 : ∀ t, P.shiftTriple 0 t = t := fun ⟨_, _, _⟩ => by
    simp [PeriodicSkel.shiftTriple]
  unfold PeriodicSkel.needN
  rcases hz with rfl | rfl | rfl
  · have hs0 : s = 0 := hzs.1 rfl
    subst hs0
    simp only [Nat.zero_mul, Nat.add_zero, hShift0]
    have hbd := hj.1 rfl
    dsimp only [PeriodicSkel.zoneOf]
    by_cases h0 : j3 < (P.preSk c).length + (P.repSk c).length
    · simp only [h0, ↓reduceIte, hShift0]
    · by_cases h1 : j3 < (P.preSk c).length + (N - 1) * (P.repSk c).length
      · simp only [h0, h1, ↓reduceIte]
        by_cases h2 : j3 < (P.preSk c).length + 2 * (P.repSk c).length
        · have hq : (j3 - (P.preSk c).length) / (P.repSk c).length = 1 := by
            rw [show j3 - (P.preSk c).length =
              (j3 - (P.preSk c).length - (P.repSk c).length) + 1 * (P.repSk c).length by omega,
              Nat.add_mul_div_right _ _ hPos, Nat.div_eq_of_lt (by omega), Nat.zero_add]
          have hm : (j3 - (P.preSk c).length) % (P.repSk c).length =
              j3 - (P.preSk c).length - (P.repSk c).length := by
            have hE : j3 - (P.preSk c).length =
                (j3 - (P.preSk c).length - (P.repSk c).length) + 1 * (P.repSk c).length := by
              omega
            exact (congrArg (· % (P.repSk c).length) hE).trans
              (by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)])
          rw [hq, hm, Nat.sub_self, hShift0,
            show (P.preSk c).length + (P.repSk c).length +
              (j3 - (P.preSk c).length - (P.repSk c).length) = j3 by omega]
        · have heq : j3 = (P.preSk c).length + 2 * (P.repSk c).length := by omega
          subst heq
          have hq : ((P.preSk c).length + 2 * (P.repSk c).length - (P.preSk c).length) /
              (P.repSk c).length = 2 := by
            rw [Nat.add_sub_cancel_left, Nat.mul_div_cancel _ hPos]
          have hm : ((P.preSk c).length + 2 * (P.repSk c).length - (P.preSk c).length) %
              (P.repSk c).length = 0 := by
            rw [Nat.add_sub_cancel_left, Nat.mul_mod_left]
          rw [hq, hm, Nat.add_zero, show (2 : Nat) - 1 = 1 from rfl, ← F.need3_bd c]
      · simp only [h0, h1, ↓reduceIte]
        have hN3 : N = 3 := Classical.byContradiction fun hne => by
          have := Nat.mul_le_mul_right (P.repSk c).length (show 3 ≤ N - 1 by omega)
          omega
        subst hN3
        simp only [Nat.sub_self, Nat.zero_mul, Nat.sub_zero, hShift0]
  · obtain ⟨hlo, hhi⟩ := hj.2.1 rfl
    have hmulHi : (N - 1) * (P.repSk c).length =
        (N - 3) * (P.repSk c).length + 2 * (P.repSk c).length := by
      rw [← Nat.add_mul, show N - 3 + 2 = N - 1 by omega]
    dsimp only [PeriodicSkel.zoneOf]
    by_cases h0 : j3 + s * (P.repSk c).length < (P.preSk c).length + (P.repSk c).length
    · simp only [h0, ↓reduceIte, hShift0]
      have hs0 : s = 0 := Classical.byContradiction fun hne => by
        have := Nat.mul_le_mul_right (P.repSk c).length (show 1 ≤ s by omega)
        omega
      subst hs0
      simp only [Nat.zero_mul, Nat.add_zero, hShift0]
    · by_cases h1 : j3 + s * (P.repSk c).length <
          (P.preSk c).length + (N - 1) * (P.repSk c).length
      · simp only [h0, h1, ↓reduceIte]
        by_cases hlt1 : j3 < (P.preSk c).length + (P.repSk c).length
        · have hs1 : 1 ≤ s := Classical.byContradiction fun h0' => by
            have : s = 0 := by omega
            subst this
            omega
          have hq : (j3 + s * (P.repSk c).length - (P.preSk c).length) /
              (P.repSk c).length = s := by
            rw [show j3 + s * (P.repSk c).length - (P.preSk c).length =
              (j3 - (P.preSk c).length) + s * (P.repSk c).length by omega,
              Nat.add_mul_div_right _ _ hPos, Nat.div_eq_of_lt (by omega), Nat.zero_add]
          have hm : (j3 + s * (P.repSk c).length - (P.preSk c).length) %
              (P.repSk c).length = j3 - (P.preSk c).length := by
            rw [show j3 + s * (P.repSk c).length - (P.preSk c).length =
              (j3 - (P.preSk c).length) + s * (P.repSk c).length by omega,
              Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
          rw [hq, hm, F.need3_r1 c (j3 - (P.preSk c).length) (by omega), hShiftAdd,
            show (P.preSk c).length + (j3 - (P.preSk c).length) = j3 by omega,
            show 1 + (s - 1) = s by omega]
        · by_cases hlt2 : j3 < (P.preSk c).length + 2 * (P.repSk c).length
          · have hq : (j3 + s * (P.repSk c).length - (P.preSk c).length) /
                (P.repSk c).length = s + 1 := by
              rw [show j3 + s * (P.repSk c).length - (P.preSk c).length =
                (j3 - (P.preSk c).length - (P.repSk c).length) + (s + 1) * (P.repSk c).length by
                rw [Nat.succ_mul]; omega,
                Nat.add_mul_div_right _ _ hPos, Nat.div_eq_of_lt (by omega), Nat.zero_add]
            have hm : (j3 + s * (P.repSk c).length - (P.preSk c).length) %
                (P.repSk c).length = j3 - (P.preSk c).length - (P.repSk c).length := by
              rw [show j3 + s * (P.repSk c).length - (P.preSk c).length =
                (j3 - (P.preSk c).length - (P.repSk c).length) + (s + 1) * (P.repSk c).length by
                rw [Nat.succ_mul]; omega,
                Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
            rw [hq, hm, Nat.add_sub_cancel,
              show (P.preSk c).length + (P.repSk c).length +
                (j3 - (P.preSk c).length - (P.repSk c).length) = j3 by omega]
          · have heq : j3 = (P.preSk c).length + 2 * (P.repSk c).length := by omega
            subst heq
            have hq : ((P.preSk c).length + 2 * (P.repSk c).length +
                s * (P.repSk c).length - (P.preSk c).length) / (P.repSk c).length = s + 2 := by
              rw [show (P.preSk c).length + 2 * (P.repSk c).length + s * (P.repSk c).length -
                (P.preSk c).length = (s + 2) * (P.repSk c).length by rw [Nat.add_mul]; omega,
                Nat.mul_div_cancel _ hPos]
            have hm : ((P.preSk c).length + 2 * (P.repSk c).length +
                s * (P.repSk c).length - (P.preSk c).length) % (P.repSk c).length = 0 := by
              rw [show (P.preSk c).length + 2 * (P.repSk c).length + s * (P.repSk c).length -
                (P.preSk c).length = (s + 2) * (P.repSk c).length by rw [Nat.add_mul]; omega,
                Nat.mul_mod_left]
            simp only [hq, hm, Nat.add_zero, show s + 2 - 1 = 1 + s by omega, ← hShiftAdd,
              F.need3_bd c]
      · simp only [h0, h1, ↓reduceIte]
        have hsEq : s = N - 3 ∧ j3 = (P.preSk c).length + 2 * (P.repSk c).length := by
          have : s * (P.repSk c).length ≤ (N - 3) * (P.repSk c).length :=
            Nat.mul_le_mul_right (P.repSk c).length hs
          by_cases hlt : s < N - 3
          · have := Nat.mul_le_mul_right (P.repSk c).length (show s + 1 ≤ N - 3 by omega)
            rw [Nat.succ_mul] at this
            omega
          · omega
        rcases hsEq with ⟨rfl, rfl⟩
        rw [Nat.add_sub_cancel]
  · have hs2 : s = N - 3 := hzs.2 rfl
    subst hs2
    obtain ⟨hlo, hhi⟩ := hj.2.2 rfl
    have hmulHi : (N - 1) * (P.repSk c).length =
        (N - 3) * (P.repSk c).length + 2 * (P.repSk c).length := by
      rw [← Nat.add_mul, show N - 3 + 2 = N - 1 by omega]
    dsimp only [PeriodicSkel.zoneOf]
    by_cases hlt2 : j3 < (P.preSk c).length + 2 * (P.repSk c).length
    · have h0 : ¬(j3 + (N - 3) * (P.repSk c).length <
          (P.preSk c).length + (P.repSk c).length) := by omega
      have h1 : j3 + (N - 3) * (P.repSk c).length <
          (P.preSk c).length + (N - 1) * (P.repSk c).length := by omega
      simp only [h0, h1, ↓reduceIte]
      have hq : (j3 + (N - 3) * (P.repSk c).length - (P.preSk c).length) /
          (P.repSk c).length = (N - 3) + 1 := by
        rw [show j3 + (N - 3) * (P.repSk c).length - (P.preSk c).length =
          (j3 - (P.preSk c).length - (P.repSk c).length) +
            ((N - 3) + 1) * (P.repSk c).length by rw [Nat.succ_mul]; omega,
          Nat.add_mul_div_right _ _ hPos, Nat.div_eq_of_lt (by omega), Nat.zero_add]
      have hm : (j3 + (N - 3) * (P.repSk c).length - (P.preSk c).length) %
          (P.repSk c).length = j3 - (P.preSk c).length - (P.repSk c).length := by
        rw [show j3 + (N - 3) * (P.repSk c).length - (P.preSk c).length =
          (j3 - (P.preSk c).length - (P.repSk c).length) +
            ((N - 3) + 1) * (P.repSk c).length by rw [Nat.succ_mul]; omega,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      rw [hq, hm, Nat.add_sub_cancel,
        show (P.preSk c).length + (P.repSk c).length +
          (j3 - (P.preSk c).length - (P.repSk c).length) = j3 by omega]
    · have h0 : ¬(j3 + (N - 3) * (P.repSk c).length <
          (P.preSk c).length + (P.repSk c).length) := by omega
      have h1 : ¬(j3 + (N - 3) * (P.repSk c).length <
          (P.preSk c).length + (N - 1) * (P.repSk c).length) := by omega
      simp only [h0, h1, ↓reduceIte, Nat.add_sub_cancel]

theorem hiN_at_shift (P : PeriodicSkel) {sk0 sk1 sk2 C} (F : CertFacts P sk0 sk1 sk2 C)
    {N : Nat} (hN : 3 ≤ N) (c : Fin 3) (z s j3 : Nat) (hz : z = 0 ∨ z = 1 ∨ z = 2)
    (hs : s ≤ N - 3) (hzs : (z = 0 → s = 0) ∧ (z = 2 → s = N - 3))
    (hj : (z = 0 → j3 < (P.preSk c).length + 2 * (P.repSk c).length) ∧
          (z = 1 → (P.preSk c).length ≤ j3 ∧ j3 < (P.preSk c).length + 2 * (P.repSk c).length) ∧
          (z = 2 → (P.preSk c).length + (P.repSk c).length ≤ j3 ∧ j3 ≤ P.lenN 3 c)) :
    P.hiN C N c (j3 + s * (P.repSk c).length) =
      P.shiftTriple s ((C.hi c).get (0, 0, 0) j3) := by
  have hPos := F.lrep_pos c
  have hShiftAdd : ∀ a b t, P.shiftTriple a (P.shiftTriple b t) = P.shiftTriple (b + a) t := by
    intro a b ⟨t0, t1, t2⟩
    simp only [PeriodicSkel.shiftTriple, Nat.add_mul, Nat.add_assoc]
  have hShift0 : ∀ t, P.shiftTriple 0 t = t := fun ⟨_, _, _⟩ => by
    simp [PeriodicSkel.shiftTriple]
  unfold PeriodicSkel.hiN
  rcases hz with rfl | rfl | rfl
  · have hs0 : s = 0 := hzs.1 rfl
    subst hs0
    simp only [Nat.zero_mul, Nat.add_zero, hShift0]
    have hbd := hj.1 rfl
    have hmul : 2 * (P.repSk c).length ≤ (N - 1) * (P.repSk c).length :=
      Nat.mul_le_mul_right (P.repSk c).length (by omega)
    dsimp only [PeriodicSkel.zoneOf]
    by_cases h0 : j3 < (P.preSk c).length + (P.repSk c).length
    · simp only [h0, ↓reduceIte, hShift0]
    · have h1 : j3 < (P.preSk c).length + (N - 1) * (P.repSk c).length := by omega
      simp only [h0, h1, ↓reduceIte]
      have hq : (j3 - (P.preSk c).length) / (P.repSk c).length = 1 := by
        rw [show j3 - (P.preSk c).length =
          (j3 - (P.preSk c).length - (P.repSk c).length) + 1 * (P.repSk c).length by omega,
          Nat.add_mul_div_right _ _ hPos, Nat.div_eq_of_lt (by omega), Nat.zero_add]
      have hm : (j3 - (P.preSk c).length) % (P.repSk c).length =
          j3 - (P.preSk c).length - (P.repSk c).length := by
        have hE : j3 - (P.preSk c).length =
            (j3 - (P.preSk c).length - (P.repSk c).length) + 1 * (P.repSk c).length := by
          omega
        exact (congrArg (· % (P.repSk c).length) hE).trans
          (by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)])
      rw [hq, hm, Nat.sub_self, hShift0,
        show (P.preSk c).length + (P.repSk c).length +
          (j3 - (P.preSk c).length - (P.repSk c).length) = j3 by omega]
  · obtain ⟨hlo, hhi⟩ := hj.2.1 rfl
    have hmulHi : (N - 1) * (P.repSk c).length =
        (N - 3) * (P.repSk c).length + 2 * (P.repSk c).length := by
      rw [← Nat.add_mul, show N - 3 + 2 = N - 1 by omega]
    have hsMul : s * (P.repSk c).length ≤ (N - 3) * (P.repSk c).length :=
      Nat.mul_le_mul_right (P.repSk c).length hs
    have h1 : j3 + s * (P.repSk c).length <
        (P.preSk c).length + (N - 1) * (P.repSk c).length := by omega
    dsimp only [PeriodicSkel.zoneOf]
    by_cases h0 : j3 + s * (P.repSk c).length < (P.preSk c).length + (P.repSk c).length
    · simp only [h0, ↓reduceIte, hShift0]
      have hs0 : s = 0 := Classical.byContradiction fun hne => by
        have := Nat.mul_le_mul_right (P.repSk c).length (show 1 ≤ s by omega)
        omega
      subst hs0
      simp only [Nat.zero_mul, Nat.add_zero, hShift0]
    · simp only [h0, h1, ↓reduceIte]
      by_cases hlt1 : j3 < (P.preSk c).length + (P.repSk c).length
      · have hs1 : 1 ≤ s := Classical.byContradiction fun h0' => by
          have : s = 0 := by omega
          subst this
          omega
        have hq : (j3 + s * (P.repSk c).length - (P.preSk c).length) /
            (P.repSk c).length = s := by
          rw [show j3 + s * (P.repSk c).length - (P.preSk c).length =
            (j3 - (P.preSk c).length) + s * (P.repSk c).length by omega,
            Nat.add_mul_div_right _ _ hPos, Nat.div_eq_of_lt (by omega), Nat.zero_add]
        have hm : (j3 + s * (P.repSk c).length - (P.preSk c).length) %
            (P.repSk c).length = j3 - (P.preSk c).length := by
          rw [show j3 + s * (P.repSk c).length - (P.preSk c).length =
            (j3 - (P.preSk c).length) + s * (P.repSk c).length by omega,
            Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        rw [hq, hm, F.hi3_r1 c (j3 - (P.preSk c).length) (by omega), hShiftAdd,
          show (P.preSk c).length + (j3 - (P.preSk c).length) = j3 by omega,
          show 1 + (s - 1) = s by omega]
      · have hq : (j3 + s * (P.repSk c).length - (P.preSk c).length) /
            (P.repSk c).length = s + 1 := by
          rw [show j3 + s * (P.repSk c).length - (P.preSk c).length =
            (j3 - (P.preSk c).length - (P.repSk c).length) + (s + 1) * (P.repSk c).length by
            rw [Nat.succ_mul]; omega,
            Nat.add_mul_div_right _ _ hPos, Nat.div_eq_of_lt (by omega), Nat.zero_add]
        have hm : (j3 + s * (P.repSk c).length - (P.preSk c).length) %
            (P.repSk c).length = j3 - (P.preSk c).length - (P.repSk c).length := by
          rw [show j3 + s * (P.repSk c).length - (P.preSk c).length =
            (j3 - (P.preSk c).length - (P.repSk c).length) + (s + 1) * (P.repSk c).length by
            rw [Nat.succ_mul]; omega,
            Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        rw [hq, hm, Nat.add_sub_cancel,
          show (P.preSk c).length + (P.repSk c).length +
            (j3 - (P.preSk c).length - (P.repSk c).length) = j3 by omega]
  · have hs2 : s = N - 3 := hzs.2 rfl
    subst hs2
    obtain ⟨hlo, hhi⟩ := hj.2.2 rfl
    have hmulHi : (N - 1) * (P.repSk c).length =
        (N - 3) * (P.repSk c).length + 2 * (P.repSk c).length := by
      rw [← Nat.add_mul, show N - 3 + 2 = N - 1 by omega]
    dsimp only [PeriodicSkel.zoneOf]
    by_cases hlt2 : j3 < (P.preSk c).length + 2 * (P.repSk c).length
    · have h0 : ¬(j3 + (N - 3) * (P.repSk c).length <
          (P.preSk c).length + (P.repSk c).length) := by omega
      have h1 : j3 + (N - 3) * (P.repSk c).length <
          (P.preSk c).length + (N - 1) * (P.repSk c).length := by omega
      simp only [h0, h1, ↓reduceIte]
      have hq : (j3 + (N - 3) * (P.repSk c).length - (P.preSk c).length) /
          (P.repSk c).length = (N - 3) + 1 := by
        rw [show j3 + (N - 3) * (P.repSk c).length - (P.preSk c).length =
          (j3 - (P.preSk c).length - (P.repSk c).length) +
            ((N - 3) + 1) * (P.repSk c).length by rw [Nat.succ_mul]; omega,
          Nat.add_mul_div_right _ _ hPos, Nat.div_eq_of_lt (by omega), Nat.zero_add]
      have hm : (j3 + (N - 3) * (P.repSk c).length - (P.preSk c).length) %
          (P.repSk c).length = j3 - (P.preSk c).length - (P.repSk c).length := by
        rw [show j3 + (N - 3) * (P.repSk c).length - (P.preSk c).length =
          (j3 - (P.preSk c).length - (P.repSk c).length) +
            ((N - 3) + 1) * (P.repSk c).length by rw [Nat.succ_mul]; omega,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      rw [hq, hm, Nat.add_sub_cancel,
        show (P.preSk c).length + (P.repSk c).length +
          (j3 - (P.preSk c).length - (P.repSk c).length) = j3 by omega]
    · have h0 : ¬(j3 + (N - 3) * (P.repSk c).length <
          (P.preSk c).length + (P.repSk c).length) := by omega
      have h1 : ¬(j3 + (N - 3) * (P.repSk c).length <
          (P.preSk c).length + (N - 1) * (P.repSk c).length) := by omega
      simp only [h0, h1, ↓reduceIte, Nat.add_sub_cancel]

theorem needN_mono (P : PeriodicSkel) {sk0 sk1 sk2 C} (F : CertFacts P sk0 sk1 sk2 C)
    {N : Nat} (hN : 3 ≤ N) (c d : Fin 3) {a b : Nat} (hle : a ≤ b) (hb : b ≤ P.lenN N c) :
    progGet (P.needN C N c a) d ≤ progGet (P.needN C N c b) d := by
  have hza := zoneOf_spec P hN c (F.lrep_pos c) (Nat.le_trans hle hb)
  have hzb := zoneOf_spec P hN c (F.lrep_pos c) hb
  rcases hoa : P.zoneOf N c a with ⟨a3, sa⟩
  rcases hob : P.zoneOf N c b with ⟨b3, sb⟩
  rw [hoa] at hza
  rw [hob] at hzb
  unfold PeriodicSkel.needN
  rw [hoa, hob, P.progGet_shiftTriple, P.progGet_shiftTriple]
  by_cases hEq : sa = sb
  · subst hEq
    have h1 : a3 ≤ b3 := by omega
    have h2 := F.need3_mono c d h1 hzb.2.2.1
    omega
  · by_cases hLtS : sa < sb
    · have haLt2 : a3 < (P.preSk c).length + 2 * (P.repSk c).length := by
        by_cases ha0 : a < (P.preSk c).length + (P.repSk c).length
        · have := (hza.2.2.2.1 ha0).2.1
          omega
        · have hNot2 : ¬((P.preSk c).length + (N - 1) * (P.repSk c).length ≤ a) := fun h => by
            have := (hza.2.2.2.2.2 h).1
            omega
          exact (hza.2.2.2.2.1 (by omega) (by omega)).2.1
      have hbGe1 : (P.preSk c).length + (P.repSk c).length ≤ b3 := by
        have hNot0 : ¬(b < (P.preSk c).length + (P.repSk c).length) := fun h => by
          have := (hzb.2.2.2.1 h).1
          omega
        by_cases hb1 : b < (P.preSk c).length + (N - 1) * (P.repSk c).length
        · exact (hzb.2.2.2.2.1 (by omega) hb1).1
        · have := (hzb.2.2.2.2.2 (by omega)).2.1
          omega
      have hA2 : progGet ((C.need c).get (0, 0, 0) a3) d ≤
          progGet ((C.need c).get (0, 0, 0) ((P.preSk c).length + 2 * (P.repSk c).length)) d :=
        F.need3_mono c d (by omega) (by simp only [PeriodicSkel.lenN]; omega)
      have hB1 : progGet ((C.need c).get (0, 0, 0)
          ((P.preSk c).length + (P.repSk c).length)) d ≤
          progGet ((C.need c).get (0, 0, 0) b3) d :=
        F.need3_mono c d hbGe1 hzb.2.2.1
      rw [F.need3_bd c, P.progGet_shiftTriple, Nat.one_mul] at hA2
      have hMul := Nat.mul_le_mul_right (P.repSk d).length (show sa + 1 ≤ sb by omega)
      rw [Nat.succ_mul] at hMul
      omega
    · have hNotA0 : ¬(a < (P.preSk c).length + (P.repSk c).length) := fun h => by
        have := (hza.2.2.2.1 h).1
        omega
      have hNotB2 : ¬((P.preSk c).length + (N - 1) * (P.repSk c).length ≤ b) := fun h => by
        have := (hzb.2.2.2.2.2 h).1
        omega
      have haGe1 : (P.preSk c).length + (P.repSk c).length ≤ a3 := by
        by_cases ha1 : a < (P.preSk c).length + (N - 1) * (P.repSk c).length
        · exact (hza.2.2.2.2.1 (by omega) ha1).1
        · have := (hza.2.2.2.2.2 (by omega)).2.1
          omega
      have hbLt2 : b3 < (P.preSk c).length + 2 * (P.repSk c).length := by
        by_cases hb0 : b < (P.preSk c).length + (P.repSk c).length
        · have := (hzb.2.2.2.1 hb0).2.1
          omega
        · exact (hzb.2.2.2.2.1 (by omega) (by omega)).2.1
      have hMul := Nat.mul_le_mul_right (P.repSk c).length (show sb + 1 ≤ sa by omega)
      rw [Nat.succ_mul] at hMul
      omega

theorem inWin_of_step_or_end (P : PeriodicSkel) {sk0 sk1 sk2 C}
    (F : CertFacts P sk0 sk1 sk2 C) (c d : Fin 3) {k3 : Nat} (hk3 : k3 ≤ P.lenN 3 c) :
    let z := if k3 < (P.preSk c).length + (P.repSk c).length then 0
             else if k3 < (P.preSk c).length + 2 * (P.repSk c).length then 1 else 2
    inZoneWin P z d (progGet ((C.need c).get (0, 0, 0) k3) d) = true ∧
    inZoneWin P z d (progGet ((C.hi c).get (0, 0, 0) k3) d) = true := by
  by_cases hlt : k3 < P.lenN 3 c
  · have hs := F.step3_ok c k3 hlt
    dsimp only [checkStep3] at hs
    simp only [Bool.and_eq_true] at hs
    have hw := fin3All_true hs.1 d
    simp only [Bool.and_eq_true] at hw
    exact ⟨hw.1.1, hw.2⟩
  · have heq : k3 = P.lenN 3 c := by omega
    subst heq
    have h2 : ¬(P.lenN 3 c < (P.preSk c).length + (P.repSk c).length) ∧
              ¬(P.lenN 3 c < (P.preSk c).length + 2 * (P.repSk c).length) := by
      have := F.lrep_pos c
      simp only [PeriodicSkel.lenN]
      omega
    simp only [h2.1, h2.2, ↓reduceIte]
    exact F.end_win2 c d

theorem hiN_sound (P : PeriodicSkel) {sk0 sk1 sk2 C} (F : CertFacts P sk0 sk1 sk2 C)
    {N : Nat} (hN : 3 ≤ N) (c d : Fin 3) {k kd : Nat}
    (hk : k ≤ P.lenN N c) (hkd : kd ≤ P.lenN N d)
    (hle : progGet (P.needN C N d kd) c ≤ k) :
    kd ≤ progGet (P.hiN C N c k) d := by
  have hzC := zoneOf_spec P hN c (F.lrep_pos c) hk
  have hzD := zoneOf_spec P hN d (F.lrep_pos d) hkd
  rcases hoC : P.zoneOf N c k with ⟨k3, s⟩
  rcases hoD : P.zoneOf N d kd with ⟨kd3, sd⟩
  rw [hoC] at hzC
  rw [hoD] at hzD
  obtain ⟨hEqC, hsLe, hk3Le, hC0, hC1, hC2⟩ := hzC
  obtain ⟨hEqD, hsdLe, hkd3Le, hD0, hD1, hD2⟩ := hzD
  have hNeedEq : progGet (P.needN C N d kd) c =
      progGet ((C.need d).get (0, 0, 0) kd3) c + sd * (P.repSk c).length := by
    unfold PeriodicSkel.needN
    rw [hoD, P.progGet_shiftTriple]
  have hHiEq : progGet (P.hiN C N c k) d =
      progGet ((C.hi c).get (0, 0, 0) k3) d + s * (P.repSk d).length := by
    unfold PeriodicSkel.hiN
    rw [hoC, P.progGet_shiftTriple]
  rw [hNeedEq] at hle
  rw [hHiEq, hEqD]
  have hWinC := inWin_of_step_or_end P F c d hk3Le
  have hWinD := inWin_of_step_or_end P F d c hkd3Le
  by_cases hEqS : sd = s
  · subst hEqS
    have h1 : progGet ((C.need d).get (0, 0, 0) kd3) c ≤ k3 := by omega
    have h2 := F.hi3_sound c d k3 kd3 hk3Le hkd3Le h1
    omega
  · by_cases hGt : s < sd
    · have hNotD0 : ¬(kd < (P.preSk d).length + (P.repSk d).length) := fun h => by
        have := (hD0 h).1
        omega
      have hNotC2 : ¬((P.preSk c).length + (N - 1) * (P.repSk c).length ≤ k) := fun h => by
        have := (hC2 h).1
        omega
      have hk3Lt2 : k3 < (P.preSk c).length + 2 * (P.repSk c).length := by
        by_cases hc0 : k < (P.preSk c).length + (P.repSk c).length
        · have := (hC0 hc0).2.1
          omega
        · exact (hC1 (by omega) (by omega)).2.1
      by_cases hD2' : (P.preSk d).length + (N - 1) * (P.repSk d).length ≤ kd
      · obtain ⟨_, hkd3Ge2, _⟩ := hD2 hD2'
        have hWinD2 : (P.preSk c).length + (P.repSk c).length ≤
            progGet ((C.need d).get (0, 0, 0) kd3) c := by
          have hw := hWinD.1
          simp only [show ¬(kd3 < (P.preSk d).length + (P.repSk d).length) by omega,
            show ¬(kd3 < (P.preSk d).length + 2 * (P.repSk d).length) by omega,
            ↓reduceIte, inZoneWin, show (2 == 0) = false from rfl, show (2 == 1) = false from rfl,
            Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hw
          exact hw.1
        have := Nat.mul_le_mul_right (P.repSk c).length (show s + 1 ≤ sd by omega)
        rw [Nat.succ_mul] at this
        omega
      · obtain ⟨hkd3Ge1, hkd3Lt2, _, _⟩ := hD1 (by omega) (by omega)
        have hWinD1 : (P.preSk c).length ≤ progGet ((C.need d).get (0, 0, 0) kd3) c := by
          have hw := hWinD.1
          simp only [show ¬(kd3 < (P.preSk d).length + (P.repSk d).length) by omega, hkd3Lt2,
            ↓reduceIte, inZoneWin, show (1 == 0) = false from rfl, beq_self_eq_true,
            Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hw
          exact hw.1
        by_cases hGt2 : s + 2 ≤ sd
        · have := Nat.mul_le_mul_right (P.repSk c).length hGt2
          rw [Nat.add_mul] at this
          omega
        · have hsdEq : sd = s + 1 := by omega
          subst hsdEq
          have hOff : kd3 - ((P.preSk d).length + (P.repSk d).length) < (P.repSk d).length := by
            omega
          have hShift := F.need3_r2 d (kd3 - ((P.preSk d).length + (P.repSk d).length)) hOff
          have hIdx1 : (P.preSk d).length + (P.repSk d).length +
              (kd3 - ((P.preSk d).length + (P.repSk d).length)) = kd3 := by omega
          have hIdx2 : (P.preSk d).length + 2 * (P.repSk d).length +
              (kd3 - ((P.preSk d).length + (P.repSk d).length)) =
              kd3 + (P.repSk d).length := by omega
          rw [hIdx1, hIdx2] at hShift
          have hN2 : progGet ((C.need d).get (0, 0, 0) (kd3 + (P.repSk d).length)) c =
              progGet ((C.need d).get (0, 0, 0) kd3) c + (P.repSk c).length := by
            rw [hShift, P.progGet_shiftTriple, Nat.one_mul]
          have h1 : progGet ((C.need d).get (0, 0, 0) (kd3 + (P.repSk d).length)) c ≤ k3 := by
            rw [hN2]
            rw [Nat.succ_mul] at hle
            omega
          have h2 := F.hi3_sound c d k3 (kd3 + (P.repSk d).length) hk3Le
            (by simp only [PeriodicSkel.lenN]; omega) h1
          rw [Nat.succ_mul]
          omega
    · have hLt : sd < s := by omega
      have hNotC0 : ¬(k < (P.preSk c).length + (P.repSk c).length) := fun h => by
        have := (hC0 h).1
        omega
      have hNotD2 : ¬((P.preSk d).length + (N - 1) * (P.repSk d).length ≤ kd) := fun h => by
        have := (hD2 h).1
        omega
      have hkd3Lt2 : kd3 < (P.preSk d).length + 2 * (P.repSk d).length := by
        by_cases hd0 : kd < (P.preSk d).length + (P.repSk d).length
        · have := (hD0 hd0).2.1
          omega
        · exact (hD1 (by omega) (by omega)).2.1
      have hHiGeLpd : (P.preSk d).length ≤ progGet ((C.hi c).get (0, 0, 0) k3) d := by
        have hw := hWinC.2
        by_cases hc1 : k < (P.preSk c).length + (N - 1) * (P.repSk c).length
        · obtain ⟨hk3Ge1, hk3Lt2, _, _⟩ := hC1 (by omega) hc1
          simp only [show ¬(k3 < (P.preSk c).length + (P.repSk c).length) by omega, hk3Lt2,
            ↓reduceIte, inZoneWin, show (1 == 0) = false from rfl, beq_self_eq_true,
            Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hw
          exact hw.1
        · obtain ⟨_, hk3Ge2, _⟩ := hC2 (by omega)
          simp only [show ¬(k3 < (P.preSk c).length + (P.repSk c).length) by omega,
            show ¬(k3 < (P.preSk c).length + 2 * (P.repSk c).length) by omega,
            ↓reduceIte, inZoneWin, show (2 == 0) = false from rfl, show (2 == 1) = false from rfl,
            Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hw
          omega
      by_cases hLt2 : sd + 2 ≤ s
      · have := Nat.mul_le_mul_right (P.repSk d).length hLt2
        rw [Nat.add_mul] at this
        omega
      · have hsEq : s = sd + 1 := by omega
        subst hsEq
        by_cases hd0 : kd < (P.preSk d).length + (P.repSk d).length
        · have := (hD0 hd0).2.1
          rw [Nat.succ_mul]
          omega
        · obtain ⟨hkd3Ge1, _, _, _⟩ := hD1 (by omega) (by omega)
          have hOff : kd3 - ((P.preSk d).length + (P.repSk d).length) < (P.repSk d).length := by
            omega
          have hShift := F.need3_r1 d (kd3 - ((P.preSk d).length + (P.repSk d).length)) hOff
          have hIdx1 : (P.preSk d).length + (P.repSk d).length +
              (kd3 - ((P.preSk d).length + (P.repSk d).length)) = kd3 := by omega
          have hIdx0 : (P.preSk d).length +
              (kd3 - ((P.preSk d).length + (P.repSk d).length)) =
              kd3 - (P.repSk d).length := by omega
          rw [hIdx1, hIdx0] at hShift
          have hN0 : progGet ((C.need d).get (0, 0, 0) kd3) c =
              progGet ((C.need d).get (0, 0, 0) (kd3 - (P.repSk d).length)) c +
                (P.repSk c).length := by
            rw [hShift, P.progGet_shiftTriple, Nat.one_mul]
          have h1 : progGet ((C.need d).get (0, 0, 0) (kd3 - (P.repSk d).length)) c ≤ k3 := by
            rw [hN0] at hle
            rw [Nat.add_mul, Nat.one_mul] at hEqC
            omega
          have h2 := F.hi3_sound c d k3 (kd3 - (P.repSk d).length) hk3Le (by omega) h1
          rw [Nat.add_mul, Nat.one_mul]
          omega

theorem tot_shift_in_win (P : PeriodicSkel) {sk0 sk1 sk2 C}
    (F : CertFacts P sk0 sk1 sk2 C) {N : Nat} (hN : 3 ≤ N) (z s : Nat)
    (hz : z = 0 ∨ z = 1 ∨ z = 2) (hs : s ≤ N - 3)
    (hzs : (z = 0 → s = 0) ∧ (z = 2 → s = N - 3))
    (j0 j1 j2 : Nat)
    (hw0 : inZoneWin P z 0 j0 = true) (hw1 : inZoneWin P z 1 j1 = true)
    (hw2 : inZoneWin P z 2 j2 = true) :
    let q := P.shiftTriple s (j0, j1, j2)
    (∀ f, P.totPu N q f = P.initPush.get f + ((C.cnt 0).get .zero j0).pu f +
        ((C.cnt 1).get .zero j1).pu f + ((C.cnt 2).get .zero j2).pu f +
        s * P.repDeltaF.get f) ∧
    (∀ f, P.totPo N q f = ((C.cnt 0).get .zero j0).po f +
        ((C.cnt 1).get .zero j1).po f + ((C.cnt 2).get .zero j2).po f +
        s * P.repDeltaF.get f) ∧
    (∀ b, P.totEs N q b = ((C.cnt 0).get .zero j0).es b +
        ((C.cnt 1).get .zero j1).es b + ((C.cnt 2).get .zero j2).es b +
        s * ((listCounts (P.repSk 0)).es b + (listCounts (P.repSk 1)).es b +
          (listCounts (P.repSk 2)).es b)) ∧
    (∀ b, P.totEc N q b = ((C.cnt 0).get .zero j0).ec b +
        ((C.cnt 1).get .zero j1).ec b + ((C.cnt 2).get .zero j2).ec b +
        s * ((listCounts (P.repSk 0)).es b + (listCounts (P.repSk 1)).es b +
          (listCounts (P.repSk 2)).es b)) := by
  have hWinLe : ∀ d j, inZoneWin P z d j = true → j ≤ P.lenN 3 d := fun d j hw => by
    dsimp only [inZoneWin, PeriodicSkel.lenN] at hw ⊢
    rcases hz with rfl | rfl | rfl
    · simp only [beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at hw
      omega
    · simp only [show (1 == 0) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
        Bool.and_eq_true, decide_eq_true_eq] at hw
      omega
    · simp only [show (2 == 0) = false from rfl, show (2 == 1) = false from rfl,
        Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hw
      exact of_decide_eq_true hw.2
  have h0 := prefixCounts_shift_in_win P hN 0 (F.lrep_pos 0) z s j0 hz hs hzs hw0
  have h1 := prefixCounts_shift_in_win P hN 1 (F.lrep_pos 1) z s j1 hz hs hzs hw1
  have h2 := prefixCounts_shift_in_win P hN 2 (F.lrep_pos 2) z s j2 hz hs hzs hw2
  have hc0 := F.cnt_eq 0 j0 (hWinLe 0 j0 hw0)
  have hc1 := F.cnt_eq 1 j1 (hWinLe 1 j1 hw1)
  have hc2 := F.cnt_eq 2 j2 (hWinLe 2 j2 hw2)
  refine ⟨fun f => ?_, fun f => ?_, fun b => ?_, fun b => ?_⟩
  · dsimp only [PeriodicSkel.totPu, PeriodicSkel.shiftTriple]
    rw [h0.2, h1.2, h2.2, ← hc0, ← hc1, ← hc2]
    simp only [CoreCounts.add_pu, CoreCounts.scale_pu, ← F.rep_pu f, Nat.mul_add]
    omega
  · dsimp only [PeriodicSkel.totPo, PeriodicSkel.shiftTriple]
    rw [h0.2, h1.2, h2.2, ← hc0, ← hc1, ← hc2]
    simp only [CoreCounts.add_po, CoreCounts.scale_po, ← F.rep_po f, Nat.mul_add]
    omega
  · dsimp only [PeriodicSkel.totEs, PeriodicSkel.shiftTriple]
    rw [h0.2, h1.2, h2.2, ← hc0, ← hc1, ← hc2]
    simp only [CoreCounts.add_es, CoreCounts.scale_es, Nat.mul_add]
    omega
  · dsimp only [PeriodicSkel.totEc, PeriodicSkel.shiftTriple]
    rw [h0.2, h1.2, h2.2, ← hc0, ← hc1, ← hc2]
    simp only [CoreCounts.add_ec, CoreCounts.scale_ec, Nat.mul_add]
    have hEv := F.rep_ev b
    have hMul : s * ((listCounts (P.repSk 0)).es b + (listCounts (P.repSk 1)).es b +
        (listCounts (P.repSk 2)).es b) =
        s * ((listCounts (P.repSk 0)).ec b + (listCounts (P.repSk 1)).ec b +
        (listCounts (P.repSk 2)).ec b) := congrArg (s * ·) hEv
    simp only [Nat.mul_add] at hMul
    omega

private theorem coreCounts_step_pu (op : SkelOp) (cc : CoreCounts) (f : FifoId) :
    (CoreCounts.step op cc).pu f =
      match op with
      | .push fid _ _ => if f = fid then cc.pu f + 1 else cc.pu f
      | _ => cc.pu f := by
  cases op with
  | push fid _ _ =>
    rcases f with ⟨a, ha⟩
    rcases fid with ⟨b, hb⟩
    match a, ha, b, hb with
    | 0, _, 0, _ | 1, _, 1, _ | 2, _, 2, _ | 3, _, 3, _ => rfl
    | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _ | 1, _, 0, _ | 1, _, 2, _ | 1, _, 3, _
    | 2, _, 0, _ | 2, _, 1, _ | 2, _, 3, _ | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ =>
      dsimp only
      rw [ite_eq_right_iff.mpr fun h => by injection h; omega]
      rfl
  | pop fid _ =>
    rcases fid with ⟨b, hb⟩
    rcases f with ⟨a, ha⟩
    match b, hb, a, ha with
    | 0, _, 0, _ | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _
    | 1, _, 0, _ | 1, _, 1, _ | 1, _, 2, _ | 1, _, 3, _
    | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _ | 2, _, 3, _
    | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ | 3, _, 3, _ => rfl
  | evSet e =>
    rcases e with ⟨b, hb⟩
    rcases f with ⟨a, ha⟩
    match b, hb, a, ha with
    | 0, _, 0, _ | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _
    | 1, _, 0, _ | 1, _, 1, _ | 1, _, 2, _ | 1, _, 3, _
    | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _ | 2, _, 3, _
    | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ | 3, _, 3, _
    | 4, _, 0, _ | 4, _, 1, _ | 4, _, 2, _ | 4, _, 3, _ => rfl
  | evClr e =>
    rcases e with ⟨b, hb⟩
    rcases f with ⟨a, ha⟩
    match b, hb, a, ha with
    | 0, _, 0, _ | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _
    | 1, _, 0, _ | 1, _, 1, _ | 1, _, 2, _ | 1, _, 3, _
    | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _ | 2, _, 3, _
    | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ | 3, _, 3, _
    | 4, _, 0, _ | 4, _, 1, _ | 4, _, 2, _ | 4, _, 3, _ => rfl
  | evWait _ | halt => rfl

private theorem coreCounts_step_po (op : SkelOp) (cc : CoreCounts) (f : FifoId) :
    (CoreCounts.step op cc).po f =
      match op with
      | .pop fid _ => if f = fid then cc.po f + 1 else cc.po f
      | _ => cc.po f := by
  cases op with
  | pop fid _ =>
    rcases f with ⟨a, ha⟩
    rcases fid with ⟨b, hb⟩
    match a, ha, b, hb with
    | 0, _, 0, _ | 1, _, 1, _ | 2, _, 2, _ | 3, _, 3, _ => rfl
    | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _ | 1, _, 0, _ | 1, _, 2, _ | 1, _, 3, _
    | 2, _, 0, _ | 2, _, 1, _ | 2, _, 3, _ | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ =>
      dsimp only
      rw [ite_eq_right_iff.mpr fun h => by injection h; omega]
      rfl
  | push fid _ _ =>
    rcases fid with ⟨b, hb⟩
    rcases f with ⟨a, ha⟩
    match b, hb, a, ha with
    | 0, _, 0, _ | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _
    | 1, _, 0, _ | 1, _, 1, _ | 1, _, 2, _ | 1, _, 3, _
    | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _ | 2, _, 3, _
    | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ | 3, _, 3, _ => rfl
  | evSet e =>
    rcases e with ⟨b, hb⟩
    rcases f with ⟨a, ha⟩
    match b, hb, a, ha with
    | 0, _, 0, _ | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _
    | 1, _, 0, _ | 1, _, 1, _ | 1, _, 2, _ | 1, _, 3, _
    | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _ | 2, _, 3, _
    | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ | 3, _, 3, _
    | 4, _, 0, _ | 4, _, 1, _ | 4, _, 2, _ | 4, _, 3, _ => rfl
  | evClr e =>
    rcases e with ⟨b, hb⟩
    rcases f with ⟨a, ha⟩
    match b, hb, a, ha with
    | 0, _, 0, _ | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _
    | 1, _, 0, _ | 1, _, 1, _ | 1, _, 2, _ | 1, _, 3, _
    | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _ | 2, _, 3, _
    | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ | 3, _, 3, _
    | 4, _, 0, _ | 4, _, 1, _ | 4, _, 2, _ | 4, _, 3, _ => rfl
  | evWait _ | halt => rfl

private theorem coreCounts_step_es (op : SkelOp) (cc : CoreCounts) (b : Fin 5) :
    (CoreCounts.step op cc).es b =
      match op with
      | .evSet e => if b = e then cc.es b + 1 else cc.es b
      | _ => cc.es b := by
  cases op with
  | evSet e =>
    rcases b with ⟨a, ha⟩
    rcases e with ⟨b', hb'⟩
    match a, ha, b', hb' with
    | 0, _, 0, _ | 1, _, 1, _ | 2, _, 2, _ | 3, _, 3, _ | 4, _, 4, _ => rfl
    | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _ | 0, _, 4, _
    | 1, _, 0, _ | 1, _, 2, _ | 1, _, 3, _ | 1, _, 4, _
    | 2, _, 0, _ | 2, _, 1, _ | 2, _, 3, _ | 2, _, 4, _
    | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ | 3, _, 4, _
    | 4, _, 0, _ | 4, _, 1, _ | 4, _, 2, _ | 4, _, 3, _ =>
      dsimp only
      rw [ite_eq_right_iff.mpr fun h => by injection h; omega]
      rfl
  | push fid _ _ =>
    rcases fid with ⟨b', hb'⟩
    rcases b with ⟨a, ha⟩
    match b', hb', a, ha with
    | 0, _, 0, _ | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _ | 0, _, 4, _
    | 1, _, 0, _ | 1, _, 1, _ | 1, _, 2, _ | 1, _, 3, _ | 1, _, 4, _
    | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _ | 2, _, 3, _ | 2, _, 4, _
    | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ | 3, _, 3, _ | 3, _, 4, _ => rfl
  | pop fid _ =>
    rcases fid with ⟨b', hb'⟩
    rcases b with ⟨a, ha⟩
    match b', hb', a, ha with
    | 0, _, 0, _ | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _ | 0, _, 4, _
    | 1, _, 0, _ | 1, _, 1, _ | 1, _, 2, _ | 1, _, 3, _ | 1, _, 4, _
    | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _ | 2, _, 3, _ | 2, _, 4, _
    | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ | 3, _, 3, _ | 3, _, 4, _ => rfl
  | evClr e =>
    rcases e with ⟨b', hb'⟩
    rcases b with ⟨a, ha⟩
    match b', hb', a, ha with
    | 0, _, 0, _ | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _ | 0, _, 4, _
    | 1, _, 0, _ | 1, _, 1, _ | 1, _, 2, _ | 1, _, 3, _ | 1, _, 4, _
    | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _ | 2, _, 3, _ | 2, _, 4, _
    | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ | 3, _, 3, _ | 3, _, 4, _
    | 4, _, 0, _ | 4, _, 1, _ | 4, _, 2, _ | 4, _, 3, _ | 4, _, 4, _ => rfl
  | evWait _ | halt => rfl

private theorem coreCounts_step_ec (op : SkelOp) (cc : CoreCounts) (b : Fin 5) :
    (CoreCounts.step op cc).ec b =
      match op with
      | .evClr e => if b = e then cc.ec b + 1 else cc.ec b
      | _ => cc.ec b := by
  cases op with
  | evClr e =>
    rcases b with ⟨a, ha⟩
    rcases e with ⟨b', hb'⟩
    match a, ha, b', hb' with
    | 0, _, 0, _ | 1, _, 1, _ | 2, _, 2, _ | 3, _, 3, _ | 4, _, 4, _ => rfl
    | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _ | 0, _, 4, _
    | 1, _, 0, _ | 1, _, 2, _ | 1, _, 3, _ | 1, _, 4, _
    | 2, _, 0, _ | 2, _, 1, _ | 2, _, 3, _ | 2, _, 4, _
    | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ | 3, _, 4, _
    | 4, _, 0, _ | 4, _, 1, _ | 4, _, 2, _ | 4, _, 3, _ =>
      dsimp only
      rw [ite_eq_right_iff.mpr fun h => by injection h; omega]
      rfl
  | push fid _ _ =>
    rcases fid with ⟨b', hb'⟩
    rcases b with ⟨a, ha⟩
    match b', hb', a, ha with
    | 0, _, 0, _ | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _ | 0, _, 4, _
    | 1, _, 0, _ | 1, _, 1, _ | 1, _, 2, _ | 1, _, 3, _ | 1, _, 4, _
    | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _ | 2, _, 3, _ | 2, _, 4, _
    | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ | 3, _, 3, _ | 3, _, 4, _ => rfl
  | pop fid _ =>
    rcases fid with ⟨b', hb'⟩
    rcases b with ⟨a, ha⟩
    match b', hb', a, ha with
    | 0, _, 0, _ | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _ | 0, _, 4, _
    | 1, _, 0, _ | 1, _, 1, _ | 1, _, 2, _ | 1, _, 3, _ | 1, _, 4, _
    | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _ | 2, _, 3, _ | 2, _, 4, _
    | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ | 3, _, 3, _ | 3, _, 4, _ => rfl
  | evSet e =>
    rcases e with ⟨b', hb'⟩
    rcases b with ⟨a, ha⟩
    match b', hb', a, ha with
    | 0, _, 0, _ | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _ | 0, _, 4, _
    | 1, _, 0, _ | 1, _, 1, _ | 1, _, 2, _ | 1, _, 3, _ | 1, _, 4, _
    | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _ | 2, _, 3, _ | 2, _, 4, _
    | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ | 3, _, 3, _ | 3, _, 4, _
    | 4, _, 0, _ | 4, _, 1, _ | 4, _, 2, _ | 4, _, 3, _ | 4, _, 4, _ => rfl
  | evWait _ | halt => rfl

theorem step_counts_effect (P : PeriodicSkel) (N : Nat) (q : Nat × Nat × Nat) (c : Fin 3)
    (hk : progGet q c < P.lenN N c) :
    let q' := progInc q c
    let op := (P.fullSk N c)[progGet q c]'(by rw [P.fullSk_length]; exact hk)
    (∀ f, P.totPu N q' f =
      match op with | .push fid _ _ => if f = fid then P.totPu N q f + 1 else P.totPu N q f
                    | _ => P.totPu N q f) ∧
    (∀ f, P.totPo N q' f =
      match op with | .pop fid _ => if f = fid then P.totPo N q f + 1 else P.totPo N q f
                    | _ => P.totPo N q f) ∧
    (∀ b, P.totEs N q' b =
      match op with | .evSet e => if b = e then P.totEs N q b + 1 else P.totEs N q b
                    | _ => P.totEs N q b) ∧
    (∀ b, P.totEc N q' b =
      match op with | .evClr e => if b = e then P.totEc N q b + 1 else P.totEc N q b
                    | _ => P.totEc N q b) := by
  dsimp only
  have hStep := prefixCounts_step (P.fullSk N c) (progGet q c) (by rw [P.fullSk_length]; exact hk)
  refine ⟨fun f => ?_, fun f => ?_, fun b => ?_, fun b => ?_⟩
  · have h := sum3_step_same (fun d j => (prefixCounts (P.fullSk N d) j).pu f) q c
    dsimp only at h
    have hs := (congrArg (fun x => x.pu f) hStep).trans (coreCounts_step_pu _ _ f)
    dsimp only [PeriodicSkel.totPu] at h ⊢
    generalize (P.fullSk N c)[progGet q c]'(by rw [P.fullSk_length]; exact hk) = op at hs ⊢
    cases op with
    | push fid _ _ =>
      dsimp only at hs ⊢
      by_cases hEq : f = fid
      · subst hEq
        simp only [↓reduceIte] at hs ⊢
        omega
      · simp only [hEq, ↓reduceIte] at hs ⊢
        omega
    | pop _ _ | evSet _ | evClr _ | evWait _ | halt =>
      dsimp only at hs ⊢
      omega
  · have h := sum3_step_same (fun d j => (prefixCounts (P.fullSk N d) j).po f) q c
    dsimp only at h
    have hs := (congrArg (fun x => x.po f) hStep).trans (coreCounts_step_po _ _ f)
    dsimp only [PeriodicSkel.totPo] at h ⊢
    generalize (P.fullSk N c)[progGet q c]'(by rw [P.fullSk_length]; exact hk) = op at hs ⊢
    cases op with
    | pop fid _ =>
      dsimp only at hs ⊢
      by_cases hEq : f = fid
      · subst hEq
        simp only [↓reduceIte] at hs ⊢
        omega
      · simp only [hEq, ↓reduceIte] at hs ⊢
        omega
    | push _ _ _ | evSet _ | evClr _ | evWait _ | halt =>
      dsimp only at hs ⊢
      omega
  · have h := sum3_step_same (fun d j => (prefixCounts (P.fullSk N d) j).es b) q c
    dsimp only at h
    have hs := (congrArg (fun x => x.es b) hStep).trans (coreCounts_step_es _ _ b)
    dsimp only [PeriodicSkel.totEs] at h ⊢
    generalize (P.fullSk N c)[progGet q c]'(by rw [P.fullSk_length]; exact hk) = op at hs ⊢
    cases op with
    | evSet e =>
      dsimp only at hs ⊢
      by_cases hEq : b = e
      · subst hEq
        simp only [↓reduceIte] at hs ⊢
        omega
      · simp only [hEq, ↓reduceIte] at hs ⊢
        omega
    | push _ _ _ | pop _ _ | evClr _ | evWait _ | halt =>
      dsimp only at hs ⊢
      omega
  · have h := sum3_step_same (fun d j => (prefixCounts (P.fullSk N d) j).ec b) q c
    dsimp only at h
    have hs := (congrArg (fun x => x.ec b) hStep).trans (coreCounts_step_ec _ _ b)
    dsimp only [PeriodicSkel.totEc] at h ⊢
    generalize (P.fullSk N c)[progGet q c]'(by rw [P.fullSk_length]; exact hk) = op at hs ⊢
    cases op with
    | evClr e =>
      dsimp only at hs ⊢
      by_cases hEq : b = e
      · subst hEq
        simp only [↓reduceIte] at hs ⊢
        omega
      · simp only [hEq, ↓reduceIte] at hs ⊢
        omega
    | push _ _ _ | pop _ _ | evSet _ | evWait _ | halt =>
      dsimp only at hs ⊢
      omega

theorem causal_step_of_bound (P : PeriodicSkel) {sk0 sk1 sk2 C}
    (F : CertFacts P sk0 sk1 sk2 C) {N : Nat} (hN : 3 ≤ N)
    {q : Nat × Nat × Nat} (_hLe : ∀ d : Fin 3, progGet q d ≤ P.lenN N d)
    (hCau : P.CausalAt C N q) (c : Fin 3) (hk : progGet q c < P.lenN N c)
    (hNext : ∀ d : Fin 3, d ≠ c → progGet (P.needN C N c (progGet q c + 1)) d ≤ progGet q d) :
    P.CausalAt C N (progInc q c) := by
  intro c' d
  by_cases hc' : c' = c
  · subst hc'
    rw [progGet_inc_same_ks]
    by_cases hd : d = c'
    · subst hd
      rw [progGet_inc_same_ks]
      have hz := zoneOf_spec P hN d (F.lrep_pos d) (show progGet q d + 1 ≤ P.lenN N d by omega)
      rcases ho : P.zoneOf N d (progGet q d + 1) with ⟨k3, s⟩
      rw [ho] at hz
      unfold PeriodicSkel.needN
      rw [ho, P.progGet_shiftTriple, F.need3_self d k3 hz.2.2.1, ← hz.1]
      exact Nat.le_refl _
    · rw [progGet_inc_ne_ks _ hd]
      exact hNext d hd
  · rw [progGet_inc_ne_ks _ hc']
    by_cases hd : d = c
    · subst hd
      rw [progGet_inc_same_ks]
      exact Nat.le_trans (hCau c' d) (Nat.le_succ _)
    · rw [progGet_inc_ne_ks _ hd]
      exact hCau c' d

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio
