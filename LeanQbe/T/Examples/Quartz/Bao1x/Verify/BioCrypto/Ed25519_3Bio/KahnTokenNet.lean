/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio.TraceCtIndep

/-!
# Compressed IO-Channel Projection & Schedule-Lifting Engine (`Ed25519_3Bio.KahnTokenNet`)

Zero-Kraken-TCB abstraction that strips all `.pure` and `.readClk` steps (~97% of the ~50k
instructions) from each core's `BioIoOp` trace before proving arbitrary-interleaving `commInv`,
`comm_step`, and `SchedUnblocked`:
1. `ioOfTrace` & `ioPos`: exact index correspondence between full per-core traces `tr c` and
   compressed channel/event traces `io c := ioOfTrace (tr c)`.
2. `expandIoSched`: deterministic expansion of a compressed IO-level schedule `ioSched` into a
   full instruction-level `waveSched` satisfying `SchedUnblocked` and reaching all core ends.
3. Closed-form `ioOfTrace_*` reductions for all verified shared & Core 2 subroutines.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto

@[expose] public section

/-! ## 1. Compressed IO Trace Projection (`ioOfTrace`, `ioPos`) -/

/-- Whether a `BioIoOp` interacts with shared BIO FIFOs, events, or halt. -/
def isCommOp : BioIoOp → Bool
  | .pure => false
  | .readClk => false
  | _ => true

/-- Compress a full instruction IO trace to only its shared-channel/event/halt operations. -/
def ioOfTrace (tr : List (BitVec 32 × BioIoOp)) : List BioIoOp :=
  (tr.map Prod.snd).filter isCommOp

/-- Number of shared-channel/event/halt operations executed in the first `k` steps of `tr`. -/
def ioPos (tr : List (BitVec 32 × BioIoOp)) (k : Nat) : Nat :=
  (ioOfTrace (tr.take k)).length

/-- Project a 3-core instruction progress triple `p` to its compressed IO progress triple. -/
def ioProg (tr : Fin 3 → List (BitVec 32 × BioIoOp)) (p : Nat × Nat × Nat) : Nat × Nat × Nat :=
  (ioPos (tr 0) p.1, ioPos (tr 1) p.2.1, ioPos (tr 2) p.2.2)

theorem ioOfTrace_nil : ioOfTrace [] = [] := rfl

theorem ioOfTrace_cons (e : BitVec 32 × BioIoOp) (rest : List (BitVec 32 × BioIoOp)) :
    ioOfTrace (e :: rest) =
      if isCommOp e.2 then e.2 :: ioOfTrace rest else ioOfTrace rest := by
  simp only [ioOfTrace, List.map_cons, List.filter_cons]

theorem ioOfTrace_append (a b : List (BitVec 32 × BioIoOp)) :
    ioOfTrace (a ++ b) = ioOfTrace a ++ ioOfTrace b := by
  simp only [ioOfTrace, List.map_append, List.filter_append]

theorem ioPos_zero (tr : List (BitVec 32 × BioIoOp)) : ioPos tr 0 = 0 := rfl

theorem ioPos_length (tr : List (BitVec 32 × BioIoOp)) :
    ioPos tr tr.length = (ioOfTrace tr).length := by
  simp only [ioPos, List.take_length]

theorem ioPos_le (tr : List (BitVec 32 × BioIoOp)) (k : Nat) :
    ioPos tr k ≤ (ioOfTrace tr).length := by
  have h := congrArg (fun l => (ioOfTrace l).length) (List.take_append_drop k tr).symm
  rw [ioOfTrace_append, List.length_append] at h
  change (ioOfTrace (tr.take k)).length ≤ _
  omega

theorem ioPos_step_of_false (tr : List (BitVec 32 × BioIoOp)) (k : Nat) (hk : k < tr.length)
    (hf : isCommOp (tr[k]'hk).2 = false) :
    ioPos tr (k + 1) = ioPos tr k := by
  simp only [ioPos, List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some,
    ioOfTrace_append, ioOfTrace_cons, hf, Bool.false_eq_true, ↓reduceIte, ioOfTrace_nil,
    List.length_append, List.length_nil, Nat.add_zero]

theorem ioPos_step_of_true (tr : List (BitVec 32 × BioIoOp)) (k : Nat) (hk : k < tr.length)
    (ht : isCommOp (tr[k]'hk).2 = true) :
    ioPos tr (k + 1) = ioPos tr k + 1 ∧
    ∃ hlt : ioPos tr k < (ioOfTrace tr).length,
      (ioOfTrace tr)[ioPos tr k]'hlt = (tr[k]'hk).2 := by
  have hSplit : tr = tr.take k ++ [(tr[k]'hk)] ++ tr.drop (k + 1) := by
    have h1 := (List.take_append_drop (k + 1) tr).symm
    have h2 : tr.take (k + 1) = tr.take k ++ [tr[k]'hk] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hk]
      rfl
    rw [h2] at h1
    exact h1
  have hStep : ioPos tr (k + 1) = ioPos tr k + 1 := by
    simp only [ioPos, List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some,
      ioOfTrace_append, ioOfTrace_cons, ht, ↓reduceIte, ioOfTrace_nil, List.length_append,
      List.length_cons, List.length_nil]
  have hIo : ioOfTrace tr =
      ioOfTrace (tr.take k) ++ [(tr[k]'hk).2] ++ ioOfTrace (tr.drop (k + 1)) := by
    have h := congrArg ioOfTrace hSplit
    simpa only [ioOfTrace_append, ioOfTrace_cons, ht, ↓reduceIte, ioOfTrace_nil] using h
  have hlt : ioPos tr k < (ioOfTrace tr).length := by
    rw [hIo]
    simp only [ioPos, List.length_append, List.length_cons, List.length_nil]
    omega
  refine ⟨hStep, hlt, ?_⟩
  have h1 : (ioOfTrace tr)[ioPos tr k]? = some (tr[k]'hk).2 := by
    rw [hIo, List.append_assoc,
      List.getElem?_append_right (show (ioOfTrace (tr.take k)).length ≤ ioPos tr k from
        Nat.le_refl _)]
    simp [ioPos]
  rw [List.getElem?_eq_getElem hlt] at h1
  exact Option.some.inj h1

theorem progGet_ioProg (tr : Fin 3 → List (BitVec 32 × BioIoOp)) (p : Nat × Nat × Nat)
    (c : Fin 3) :
    progGet (ioProg tr p) c = ioPos (tr c) (progGet p c) := by
  rcases c with ⟨n, hn⟩
  match n, hn with | 0, _ | 1, _ | 2, _ => rfl

theorem ioProg_inc_of_false (tr : Fin 3 → List (BitVec 32 × BioIoOp)) (p : Nat × Nat × Nat)
    (c : Fin 3) (hk : progGet p c < (tr c).length)
    (hf : isCommOp ((tr c)[progGet p c]'hk).2 = false) :
    ioProg tr (progInc p c) = ioProg tr p := by
  rcases c with ⟨n, hn⟩
  match n, hn with
  | 0, _ =>
    change (ioPos (tr 0) (p.1 + 1), ioPos (tr 1) p.2.1, ioPos (tr 2) p.2.2) = ioProg tr p
    rw [ioPos_step_of_false (tr 0) p.1 hk hf]
    rfl
  | 1, _ =>
    change (ioPos (tr 0) p.1, ioPos (tr 1) (p.2.1 + 1), ioPos (tr 2) p.2.2) = ioProg tr p
    rw [ioPos_step_of_false (tr 1) p.2.1 hk hf]
    rfl
  | 2, _ =>
    change (ioPos (tr 0) p.1, ioPos (tr 1) p.2.1, ioPos (tr 2) (p.2.2 + 1)) = ioProg tr p
    rw [ioPos_step_of_false (tr 2) p.2.2 hk hf]
    rfl

theorem ioProg_inc_of_true (tr : Fin 3 → List (BitVec 32 × BioIoOp)) (p : Nat × Nat × Nat)
    (c : Fin 3) (hk : progGet p c < (tr c).length)
    (ht : isCommOp ((tr c)[progGet p c]'hk).2 = true) :
    ioProg tr (progInc p c) = progInc (ioProg tr p) c := by
  rcases c with ⟨n, hn⟩
  match n, hn with
  | 0, _ =>
    change (ioPos (tr 0) (p.1 + 1), ioPos (tr 1) p.2.1, ioPos (tr 2) p.2.2) =
      (ioPos (tr 0) p.1 + 1, ioPos (tr 1) p.2.1, ioPos (tr 2) p.2.2)
    rw [(ioPos_step_of_true (tr 0) p.1 hk ht).1]
  | 1, _ =>
    change (ioPos (tr 0) p.1, ioPos (tr 1) (p.2.1 + 1), ioPos (tr 2) p.2.2) =
      (ioPos (tr 0) p.1, ioPos (tr 1) p.2.1 + 1, ioPos (tr 2) p.2.2)
    rw [(ioPos_step_of_true (tr 1) p.2.1 hk ht).1]
  | 2, _ =>
    change (ioPos (tr 0) p.1, ioPos (tr 1) p.2.1, ioPos (tr 2) (p.2.2 + 1)) =
      (ioPos (tr 0) p.1, ioPos (tr 1) p.2.1, ioPos (tr 2) p.2.2 + 1)
    rw [(ioPos_step_of_true (tr 2) p.2.2 hk ht).1]

/-! ## 2. Compressed-IO Schedule Expansion (`expandIoSched`) & Lifting -/

/-- Number of leading non-comm (`.pure` / `.readClk`) instructions in `l`. -/
def purePrefixLen : List (BitVec 32 × BioIoOp) → Nat
  | [] => 0
  | e :: rest => if isCommOp e.2 then 0 else purePrefixLen rest + 1

theorem purePrefixLen_le (l : List (BitVec 32 × BioIoOp)) : purePrefixLen l ≤ l.length := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons e rest ih =>
    simp only [purePrefixLen, List.length_cons]
    cases isCommOp e.2 <;> simp <;> omega

theorem purePrefixLen_lt_of_comm (l : List (BitVec 32 × BioIoOp)) (hne : ioOfTrace l ≠ []) :
    purePrefixLen l < l.length ∧
    ∀ (hlt : purePrefixLen l < l.length), isCommOp (l[purePrefixLen l]'hlt).2 = true := by
  induction l with
  | nil => exact absurd rfl hne
  | cons e rest ih =>
    cases h : isCommOp e.2 with
    | true =>
      simp only [purePrefixLen, h, ↓reduceIte, List.length_cons]
      exact ⟨Nat.zero_lt_succ _, fun _ => h⟩
    | false =>
      have hne' : ioOfTrace rest ≠ [] := by
        simpa [ioOfTrace_cons, h] using hne
      obtain ⟨hlt, hcomm⟩ := ih hne'
      simp only [purePrefixLen, h, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      exact ⟨Nat.succ_lt_succ hlt, fun _ => hcomm hlt⟩

theorem purePrefixLen_all_pure (l : List (BitVec 32 × BioIoOp)) (i : Nat)
    (hi : i < purePrefixLen l) :
    isCommOp (l[i]'(Nat.lt_of_lt_of_le hi (purePrefixLen_le l))).2 = false := by
  induction l generalizing i with
  | nil => cases hi
  | cons e rest ih =>
    cases h : isCommOp e.2 with
    | true =>
      simp only [purePrefixLen, h, ↓reduceIte] at hi
      omega
    | false =>
      simp only [purePrefixLen, h, Bool.false_eq_true, ↓reduceIte] at hi
      cases i with
      | zero => exact h
      | succ i' => exact ih i' (Nat.lt_of_succ_lt_succ hi)

theorem purePrefixLen_eq_len_of_nil (l : List (BitVec 32 × BioIoOp)) (he : ioOfTrace l = []) :
    purePrefixLen l = l.length := by
  induction l with
  | nil => rfl
  | cons e rest ih =>
    cases h : isCommOp e.2 with
    | true =>
      simp [ioOfTrace_cons, h] at he
    | false =>
      simp only [purePrefixLen, h, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      rw [ih (by simpa [ioOfTrace_cons, h] using he)]

/-- Unblockedness predicate on compressed IO traces `io : Fin 3 → List BioIoOp`. -/
def IoSchedUnblocked (io : Fin 3 → List BioIoOp)
    (IoInv : Nat × Nat × Nat → BioSharedState → Prop) :
    List (Fin 3) → Nat × Nat × Nat → Prop
  | [], _ => True
  | c :: rest, q =>
    ∃ hq : progGet q c < (io c).length,
      (∀ sh, IoInv q sh →
        match (io c)[progGet q c]'hq with
        | .fifoPush fid _ | .fifoPushAny fid => (sh.fifos.get fid).writable = true
        | .fifoPop fid _ => (sh.fifos.get fid).readable = true
        | .evWait mask => (mask &&& sh.aggregatedEvents) ≠ 0#32
        | _ => True) ∧
      IoSchedUnblocked io IoInv rest (progInc q c)

/-- Expand a compressed IO schedule `ioSched` starting from instruction progress `p` into a full
instruction-level schedule by prepending each core's leading pure run before every comm op and
appending trailing pure tails at the end. -/
def expandIoSchedAux (tr : Fin 3 → List (BitVec 32 × BioIoOp)) :
    List (Fin 3) → Nat × Nat × Nat → List (Fin 3)
  | [], p =>
    List.replicate ((tr 0).length - p.1) 0 ++
    List.replicate ((tr 1).length - p.2.1) 1 ++
    List.replicate ((tr 2).length - p.2.2) 2
  | c :: rest, p =>
    let k := purePrefixLen ((tr c).drop (progGet p c))
    let p' := schedProgress (List.replicate (k + 1) c) p
    List.replicate (k + 1) c ++ expandIoSchedAux tr rest p'

/-- Full instruction-level schedule expanded from compressed `ioSched`. -/
def expandIoSched (tr : Fin 3 → List (BitVec 32 × BioIoOp)) (ioSched : List (Fin 3)) :
    List (Fin 3) :=
  expandIoSchedAux tr ioSched (0, 0, 0)

private theorem isCommOp_false_disj (op : BioIoOp) (hf : isCommOp op = false) :
    op = .pure ∨ op = .readClk := by
  cases op <;> simp [isCommOp] at hf <;> simp

private theorem ioPos_add_pure_eq (tr : List (BitVec 32 × BioIoOp)) (m : Nat) :
    ∀ (k : Nat) (hle : m + k ≤ tr.length),
      (∀ i (hi : i < k), isCommOp (tr[m + i]'(by omega)).2 = false) →
      ioPos tr (m + k) = ioPos tr m := by
  intro k
  induction k with
  | zero =>
    intro _ _
    rfl
  | succ k' ih =>
    intro hle hall
    have h1 := ioPos_step_of_false tr (m + k') (by omega) (hall k' (Nat.lt_succ_self k'))
    rw [show m + (k' + 1) = (m + k') + 1 by omega, h1]
    exact ih (by omega) (fun i hi => hall i (Nat.lt_succ_of_lt hi))

private theorem schedProgress_add_self (c : Fin 3) (n : Nat) (p : Nat × Nat × Nat) :
    ∀ d : Fin 3, progGet (schedProgress (List.replicate n c) p) d =
      if d = c then progGet p d + n else progGet p d := by
  intro d
  obtain ⟨hSame, hOther⟩ := schedProgress_replicate c n p
  by_cases h : d = c
  · subst h
    simpa using hSame
  · simp [h, hOther d h]

private theorem ioProg_replicate_pure (tr : Fin 3 → List (BitVec 32 × BioIoOp))
    (c : Fin 3) (n : Nat) (p : Nat × Nat × Nat)
    (hle : progGet p c + n ≤ (tr c).length)
    (hpure : ∀ i (hi : i < n), isCommOp ((tr c)[progGet p c + i]'(by omega)).2 = false) :
    ioProg tr (schedProgress (List.replicate n c) p) = ioProg tr p := by
  have hEq : ∀ d : Fin 3,
      ioPos (tr d) (progGet (schedProgress (List.replicate n c) p) d) =
        ioPos (tr d) (progGet p d) := by
    intro d
    rw [schedProgress_add_self]
    split
    · next h =>
      subst h
      exact ioPos_add_pure_eq (tr d) (progGet p d) n hle hpure
    · rfl
  have h0 := hEq 0
  have h1 := hEq 1
  have h2 := hEq 2
  exact Prod.ext h0 (Prod.ext h1 h2)

theorem expandIoSchedAux_spec (tr : Fin 3 → List (BitVec 32 × BioIoOp))
    (IoInv : Nat × Nat × Nat → BioSharedState → Prop)
    (ioSched : List (Fin 3)) (p : Nat × Nat × Nat)
    (hLe : ∀ c : Fin 3, progGet p c ≤ (tr c).length)
    (hUnb : IoSchedUnblocked (fun c => ioOfTrace (tr c)) IoInv ioSched (ioProg tr p))
    (hEnd : ∀ c : Fin 3,
      progGet (schedProgress ioSched (ioProg tr p)) c = (ioOfTrace (tr c)).length) :
    SchedUnblocked tr (fun p' sh => IoInv (ioProg tr p') sh)
      (expandIoSchedAux tr ioSched p) p ∧
    (∀ c : Fin 3,
      progGet (schedProgress (expandIoSchedAux tr ioSched p) p) c = (tr c).length) ∧
    (expandIoSchedAux tr ioSched p).length =
      ((tr 0).length - p.1) + ((tr 1).length - p.2.1) + ((tr 2).length - p.2.2) := by
  induction ioSched generalizing p with
  | nil =>
    dsimp only [expandIoSchedAux]
    have hDropNil : ∀ c : Fin 3, ioOfTrace ((tr c).drop (progGet p c)) = [] := by
      intro c
      have he := hEnd c
      simp only [schedProgress, progGet_ioProg] at he
      have hSp := congrArg List.length
        (show ioOfTrace (tr c) =
            ioOfTrace ((tr c).take (progGet p c)) ++ ioOfTrace ((tr c).drop (progGet p c)) by
          rw [← ioOfTrace_append, List.take_append_drop])
      simp only [List.length_append] at hSp
      have h0 : (ioOfTrace ((tr c).drop (progGet p c))).length = 0 := by
        change (ioOfTrace ((tr c).take (progGet p c))).length = (ioOfTrace (tr c)).length at he
        omega
      exact List.eq_nil_of_length_eq_zero h0
    have hTailPure : ∀ (c : Fin 3) (i : Nat) (hi : i < (tr c).length - progGet p c),
        isCommOp ((tr c)[progGet p c + i]'(by have := hLe c; omega)).2 = false := by
      intro c i hi
      have hlen := purePrefixLen_eq_len_of_nil _ (hDropNil c)
      have hDropLen : ((tr c).drop (progGet p c)).length = (tr c).length - progGet p c :=
        List.length_drop
      have h1 := purePrefixLen_all_pure ((tr c).drop (progGet p c)) i (by omega)
      simpa [List.getElem_drop] using h1
    have hL0 : p.1 ≤ (tr 0).length := hLe 0
    have hL1 : p.2.1 ≤ (tr 1).length := hLe 1
    have hL2 : p.2.2 ≤ (tr 2).length := hLe 2
    have hU0 : SchedUnblocked tr (fun p' sh => IoInv (ioProg tr p') sh)
        (List.replicate ((tr 0).length - p.1) 0) p := by
      apply schedUnblocked_pure_replicate _ _ 0 _ p (by change p.1 + _ ≤ _; omega)
      intro i hi
      rcases isCommOp_false_disj _ (hTailPure 0 i hi) with h | h
      · exact .inl h
      · exact .inr (.inl h)
    let p1 := schedProgress (List.replicate ((tr 0).length - p.1) 0) p
    have hp1 : progGet p1 0 = (tr 0).length ∧ progGet p1 1 = p.2.1 ∧ progGet p1 2 = p.2.2 := by
      have h0 := schedProgress_add_self 0 ((tr 0).length - p.1) p
      refine ⟨?_, ?_, ?_⟩
      · have h := h0 0
        simp only [↓reduceIte] at h
        change progGet p1 0 = _
        rw [h]
        change p.1 + ((tr 0).length - p.1) = _
        omega
      · have h := h0 1
        simp only [show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte] at h
        exact h
      · have h := h0 2
        simp only [show (2 : Fin 3) ≠ 0 by decide, ↓reduceIte] at h
        exact h
    have hU1 : SchedUnblocked tr (fun p' sh => IoInv (ioProg tr p') sh)
        (List.replicate ((tr 1).length - p.2.1) 1) p1 := by
      apply schedUnblocked_pure_replicate _ _ 1 _ p1 (by rw [hp1.2.1]; omega)
      intro i hi
      have h := hTailPure 1 i hi
      simp only [hp1.2.1]
      rcases isCommOp_false_disj _ h with h' | h'
      · exact .inl h'
      · exact .inr (.inl h')
    let p2 := schedProgress (List.replicate ((tr 1).length - p.2.1) 1) p1
    have hp2 : progGet p2 0 = (tr 0).length ∧ progGet p2 1 = (tr 1).length ∧
        progGet p2 2 = p.2.2 := by
      have h1 := schedProgress_add_self 1 ((tr 1).length - p.2.1) p1
      refine ⟨?_, ?_, ?_⟩
      · have h := h1 0
        simp only [show (0 : Fin 3) ≠ 1 by decide, ↓reduceIte] at h
        exact h.trans hp1.1
      · have h := h1 1
        simp only [↓reduceIte, hp1.2.1] at h
        change progGet p2 1 = _
        rw [h]
        omega
      · have h := h1 2
        simp only [show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte] at h
        exact h.trans hp1.2.2
    have hU2 : SchedUnblocked tr (fun p' sh => IoInv (ioProg tr p') sh)
        (List.replicate ((tr 2).length - p.2.2) 2) p2 := by
      apply schedUnblocked_pure_replicate _ _ 2 _ p2 (by rw [hp2.2.2]; omega)
      intro i hi
      have h := hTailPure 2 i hi
      simp only [hp2.2.2]
      rcases isCommOp_false_disj _ h with h' | h'
      · exact .inl h'
      · exact .inr (.inl h')
    refine ⟨schedUnblocked_append _ _ _ _ p (schedUnblocked_append _ _ _ _ p hU0 hU1)
        (by rw [schedProgress_append]; exact hU2), fun c => ?_, by
        simp only [List.length_append, List.length_replicate]⟩
    rw [schedProgress_append, schedProgress_append]
    have h2 := schedProgress_add_self 2 ((tr 2).length - p.2.2) p2
    rcases c with ⟨n, hn⟩
    match n, hn with
    | 0, _ =>
      have h := h2 0
      simp only [show (0 : Fin 3) ≠ 2 by decide, ↓reduceIte] at h
      exact h.trans hp2.1
    | 1, _ =>
      have h := h2 1
      simp only [show (1 : Fin 3) ≠ 2 by decide, ↓reduceIte] at h
      exact h.trans hp2.2.1
    | 2, hn' =>
      have h := h2 2
      simp only [↓reduceIte, hp2.2.2] at h
      have hEq : (⟨2, hn'⟩ : Fin 3) = 2 := rfl
      rw [hEq, h]
      omega
  | cons c rest ih =>
    rcases hUnb with ⟨hq, hGuard, hRestUnb⟩
    dsimp only [expandIoSchedAux]
    let k := purePrefixLen ((tr c).drop (progGet p c))
    have hDropNe : ioOfTrace ((tr c).drop (progGet p c)) ≠ [] := by
      intro hNil
      have hSp := congrArg List.length
        (show ioOfTrace (tr c) =
            ioOfTrace ((tr c).take (progGet p c)) ++ ioOfTrace ((tr c).drop (progGet p c)) by
          rw [← ioOfTrace_append, List.take_append_drop])
      rw [hNil, List.append_nil] at hSp
      rw [progGet_ioProg] at hq
      change (ioOfTrace ((tr c).take (progGet p c))).length < (ioOfTrace (tr c)).length at hq
      omega
    obtain ⟨hkLtDrop, hkComm⟩ := purePrefixLen_lt_of_comm _ hDropNe
    have hDropLen : ((tr c).drop (progGet p c)).length = (tr c).length - progGet p c :=
      List.length_drop
    have hLeC := hLe c
    have hkLt : progGet p c + k < (tr c).length := by omega
    have hPureK : ∀ i (hi : i < k),
        isCommOp ((tr c)[progGet p c + i]'(by omega)).2 = false := by
      intro i hi
      have h1 := purePrefixLen_all_pure ((tr c).drop (progGet p c)) i hi
      simpa [List.getElem_drop] using h1
    have hCommK : isCommOp ((tr c)[progGet p c + k]'hkLt).2 = true := by
      have h1 := hkComm hkLtDrop
      simpa [List.getElem_drop] using h1
    let pMid := schedProgress (List.replicate k c) p
    have hpMidSame : progGet pMid c = progGet p c + k := (schedProgress_replicate c k p).1
    have hpMidIo : ioProg tr pMid = ioProg tr p :=
      ioProg_replicate_pure tr c k p (by omega) hPureK
    have hRepSplit : List.replicate (k + 1) c = List.replicate k c ++ [c] :=
      List.replicate_succ'
    have hNextEq : schedProgress (List.replicate (k + 1) c) p = progInc pMid c := by
      rw [hRepSplit, schedProgress_append]
      have hSingle : ∀ (d : Fin 3) (q : Nat × Nat × Nat),
          schedProgress [d] q = progInc q d := fun d q => by
        rcases d with ⟨n, hn⟩
        match n, hn with | 0, _ | 1, _ | 2, _ => rfl
      exact hSingle c pMid
    have hIoNext : ioProg tr (schedProgress (List.replicate (k + 1) c) p) =
        progInc (ioProg tr p) c := by
      rw [hNextEq, ioProg_inc_of_true tr pMid c (by rw [hpMidSame]; exact hkLt)
        (by simpa [hpMidSame] using hCommK), hpMidIo]
    have hLeNext : ∀ d : Fin 3,
        progGet (schedProgress (List.replicate (k + 1) c) p) d ≤ (tr d).length := by
      intro d
      rw [schedProgress_add_self]
      split
      · next h => subst h; omega
      · exact hLe d
    have hEndNext : ∀ d : Fin 3,
        progGet (schedProgress rest (ioProg tr (schedProgress (List.replicate (k + 1) c) p))) d =
          (ioOfTrace (tr d)).length := by
      rw [hIoNext]
      intro d
      have he := hEnd d
      have hSp : schedProgress (c :: rest) (ioProg tr p) =
          schedProgress rest (progInc (ioProg tr p) c) := by
        rcases c with ⟨n, hn⟩
        match n, hn with | 0, _ | 1, _ | 2, _ => rfl
      rw [← hSp]
      exact he
    obtain ⟨hRestU, hRestEnd, hRestLen⟩ :=
      ih _ hLeNext (hIoNext.symm ▸ hRestUnb) hEndNext
    have hPureU : SchedUnblocked tr (fun p' sh => IoInv (ioProg tr p') sh)
        (List.replicate k c) p := by
      apply schedUnblocked_pure_replicate _ _ c k p (by omega)
      intro i hi
      rcases isCommOp_false_disj _ (hPureK i hi) with h | h
      · exact .inl h
      · exact .inr (.inl h)
    have hOneU : SchedUnblocked tr (fun p' sh => IoInv (ioProg tr p') sh) [c] pMid := by
      refine ⟨by rw [hpMidSame]; exact hkLt, fun sh hI => ?_, trivial⟩
      dsimp only at hI
      rw [hpMidIo] at hI
      have hG := hGuard sh hI
      obtain ⟨_, hlt, hElem⟩ :=
        ioPos_step_of_true (tr c) (progGet pMid c) (by rw [hpMidSame]; exact hkLt)
          (by simpa [hpMidSame] using hCommK)
      have hPosEq : progGet (ioProg tr p) c = ioPos (tr c) (progGet pMid c) := by
        rw [← hpMidIo, progGet_ioProg]
      have hOpEq : ((tr c)[progGet pMid c]'(by rw [hpMidSame]; exact hkLt)).2 =
          (ioOfTrace (tr c))[progGet (ioProg tr p) c]'hq := by
        have hEq1 : (ioOfTrace (tr c))[ioPos (tr c) (progGet pMid c)]'hlt =
            (ioOfTrace (tr c))[progGet (ioProg tr p) c]'hq := by
          congr 1
          exact hPosEq.symm
        exact hElem.symm.trans hEq1
      rw [hOpEq]
      exact hG
    have hBlockU : SchedUnblocked tr (fun p' sh => IoInv (ioProg tr p') sh)
        (List.replicate (k + 1) c) p := by
      rw [hRepSplit]
      exact schedUnblocked_append _ _ _ _ p hPureU hOneU
    refine ⟨schedUnblocked_append _ _ _ _ p hBlockU hRestU, fun d => ?_, ?_⟩
    · rw [schedProgress_append]
      exact hRestEnd d
    · rw [List.length_append, List.length_replicate, hRestLen]
      have hP0 := schedProgress_add_self c (k + 1) p 0
      have hP1 := schedProgress_add_self c (k + 1) p 1
      have hP2 := schedProgress_add_self c (k + 1) p 2
      have hL0 : p.1 ≤ (tr 0).length := hLe 0
      have hL1 : p.2.1 ≤ (tr 1).length := hLe 1
      have hL2 : p.2.2 ≤ (tr 2).length := hLe 2
      have hcDisj : c = 0 ∨ c = 1 ∨ c = 2 := by
        rcases c with ⟨n, hn⟩
        match n, hn with
        | 0, _ => exact .inl rfl
        | 1, _ => exact .inr (.inl rfl)
        | 2, _ => exact .inr (.inr rfl)
      rcases hcDisj with rfl | rfl | rfl
      · simp only [↓reduceIte] at hP0
        simp only [show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte] at hP1
        simp only [show (2 : Fin 3) ≠ 0 by decide, ↓reduceIte] at hP2
        change (schedProgress (List.replicate (k + 1) 0) p).1 = p.1 + (k + 1) at hP0
        change (schedProgress (List.replicate (k + 1) 0) p).2.1 = p.2.1 at hP1
        change (schedProgress (List.replicate (k + 1) 0) p).2.2 = p.2.2 at hP2
        change p.1 + k < (tr 0).length at hkLt
        omega
      · simp only [show (0 : Fin 3) ≠ 1 by decide, ↓reduceIte] at hP0
        simp only [↓reduceIte] at hP1
        simp only [show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte] at hP2
        change (schedProgress (List.replicate (k + 1) 1) p).1 = p.1 at hP0
        change (schedProgress (List.replicate (k + 1) 1) p).2.1 = p.2.1 + (k + 1) at hP1
        change (schedProgress (List.replicate (k + 1) 1) p).2.2 = p.2.2 at hP2
        change p.2.1 + k < (tr 1).length at hkLt
        omega
      · simp only [show (0 : Fin 3) ≠ 2 by decide, ↓reduceIte] at hP0
        simp only [show (1 : Fin 3) ≠ 2 by decide, ↓reduceIte] at hP1
        simp only [↓reduceIte] at hP2
        change (schedProgress (List.replicate (k + 1) 2) p).1 = p.1 at hP0
        change (schedProgress (List.replicate (k + 1) 2) p).2.1 = p.2.1 at hP1
        change (schedProgress (List.replicate (k + 1) 2) p).2.2 = p.2.2 + (k + 1) at hP2
        change p.2.2 + k < (tr 2).length at hkLt
        omega

/-- Top-level compressed-IO schedule lifting theorem from `(0, 0, 0)` to all core ends. -/
theorem expandIoSched_spec (tr : Fin 3 → List (BitVec 32 × BioIoOp))
    (IoInv : Nat × Nat × Nat → BioSharedState → Prop)
    (ioSched : List (Fin 3))
    (hUnb : IoSchedUnblocked (fun c => ioOfTrace (tr c)) IoInv ioSched (0, 0, 0))
    (hEnd : ∀ c : Fin 3,
      progGet (schedProgress ioSched (0, 0, 0)) c = (ioOfTrace (tr c)).length) :
    SchedUnblocked tr (fun p' sh => IoInv (ioProg tr p') sh)
      (expandIoSched tr ioSched) (0, 0, 0) ∧
    (∀ c : Fin 3,
      progGet (schedProgress (expandIoSched tr ioSched) (0, 0, 0)) c = (tr c).length) ∧
    (expandIoSched tr ioSched).length =
      (tr 0).length + (tr 1).length + (tr 2).length := by
  have h := expandIoSchedAux_spec tr IoInv ioSched (0, 0, 0)
    (fun c => by
      rcases c with ⟨n, hn⟩
      match n, hn with | 0, _ | 1, _ | 2, _ => exact Nat.zero_le _)
    hUnb hEnd
  simpa [expandIoSched] using h

/-! ## 3. Closed-Form `ioOfTrace` Reductions for Shared & Per-Core Subroutines -/

/-- 7-first rotation `[w7, w0, w1, w2, w3, w4, w5, w6]` used by `fifoPush7f*` & `fe_dbl` FIFO. -/
def rot7f (ws : List (BitVec 32)) : List (BitVec 32) :=
  ws.getD 7 0#32 :: ws.take 7

theorem ioOfTrace_pureOffs (b : Nat) (offs : List Nat) :
    ioOfTrace (pureOffsTrace b offs) = [] := by
  induction offs with
  | nil => rfl
  | cons _ _ ih =>
    simp only [pureOffsTrace, List.map_cons, ioOfTrace_cons, isCommOp, Bool.false_eq_true,
      ↓reduceIte]
    exact ih

private theorem ioOfTrace_p2Step (b : Nat) (j : Fin 4) : ioOfTrace (p2StepTrace b j) = [] := by
  simp only [p2StepTrace, ioOfTrace_append, ioOfTrace_pureOffs, List.nil_append]

private theorem ioOfTrace_mulPassBody (b : Nat) : ioOfTrace (mulPassBodyTrace b) = [] := by
  simp only [mulPassBodyTrace, mulHalf1Trace, mulHalf2Trace, ioOfTrace_append,
    ioOfTrace_pureOffs, ioOfTrace_p2Step, ioOfTrace_cons, ioOfTrace_nil, isCommOp,
    Bool.false_eq_true, ↓reduceIte, List.append_nil]

private theorem ioOfTrace_mulRed (b : Nat) : ioOfTrace (mulRedTrace b) = [] := by
  simp only [mulRedTrace, ioOfTrace_append, ioOfTrace_pureOffs, ioOfTrace_cons,
    ioOfTrace_nil, isCommOp, Bool.false_eq_true, ↓reduceIte, List.append_nil]

theorem ioOfTrace_feMulMem (c : Fin 3) : ioOfTrace (feMulMemTrace c) = [] := by
  simp only [feMulMemTrace, ioOfTrace_append, ioOfTrace_pureOffs, ioOfTrace_mulPassBody,
    ioOfTrace_mulRed, ioOfTrace_cons, ioOfTrace_nil, isCommOp, Bool.false_eq_true, ↓reduceIte,
    List.append_nil]

theorem ioOfTrace_feSqr (c : Fin 3) : ioOfTrace (feSqrTrace c) = [] := by
  simp only [feSqrTrace, ioOfTrace_cons, isCommOp, Bool.false_eq_true, ↓reduceIte,
    ioOfTrace_feMulMem]

theorem ioOfTrace_feMulFifo (c : Fin 3) (ws : List (BitVec 32)) (hw : ws.length = 8) :
    ioOfTrace (feMulFifoTrace c ws) = ws.map (.fifoPop (mulFifoId c)) := by
  match ws, hw with
  | [_, _, _, _, _, _, _, _], _ =>
    simp only [feMulFifoTrace, mulFifoLoadTrace, ioOfTrace_append, ioOfTrace_pureOffs,
      ioOfTrace_mulPassBody, ioOfTrace_mulRed, ioOfTrace_cons, ioOfTrace_nil, isCommOp,
      Bool.false_eq_true, ↓reduceIte, List.append_nil, List.nil_append, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, List.map_cons,
      List.map_nil, List.cons_append]

theorem ioOfTrace_fifoPop2x (base : Nat) (fid : FifoId) (ws : List (BitVec 32))
    (hw : ws.length = 8) :
    ioOfTrace (fifoPop2xTrace base fid ws) = ws.map (.fifoPop fid) := by
  match ws, hw with
  | [_, _, _, _, _, _, _, _], _ => rfl

theorem ioOfTrace_fifoPush2x (base : Nat) (fid : FifoId) (ws : List (BitVec 32))
    (hw : ws.length = 8) :
    ioOfTrace (fifoPush2xTrace base fid ws) = ws.map (.fifoPush fid) := by
  match ws, hw with
  | [_, _, _, _, _, _, _, _], _ => rfl

theorem ioOfTrace_fifoPush7f2x (base : Nat) (fid : FifoId) (ws : List (BitVec 32))
    (hw : ws.length = 8) :
    ioOfTrace (fifoPush7f2xTrace base fid ws) = (rot7f ws).map (.fifoPush fid) := by
  match ws, hw with
  | [_, _, _, _, _, _, _, _], _ => rfl

theorem ioOfTrace_fifoPushC (base : Nat) (fid : FifoId) (ws : List (BitVec 32))
    (hw : ws.length = 8) :
    ioOfTrace (fifoPushCTrace base fid ws) = ws.map (.fifoPush fid) := by
  match ws, hw with
  | [_, _, _, _, _, _, _, _], _ => rfl

theorem ioOfTrace_fifoPush7fC (base : Nat) (fid : FifoId) (ws : List (BitVec 32))
    (hw : ws.length = 8) :
    ioOfTrace (fifoPush7fCTrace base fid ws) = (rot7f ws).map (.fifoPush fid) := by
  match ws, hw with
  | [_, _, _, _, _, _, _, _], _ => rfl

theorem ioOfTrace_fifoPopC (base : Nat) (fid : FifoId) (ws : List (BitVec 32))
    (hw : ws.length = 8) :
    ioOfTrace (fifoPopCTrace base fid ws) = ws.map (.fifoPop fid) := by
  match ws, hw with
  | [_, _, _, _, _, _, _, _], _ => rfl

theorem ioOfTrace_waitEv (base : Nat) (hasNop : Bool) (mask : BitVec 32) :
    ioOfTrace (waitEvTrace base hasNop mask) =
      [.evWait mask, .evClr (mask.extractLsb' 0 24)] := by
  cases hasNop <;> rfl

theorem ioOfTrace_c2TblA2 : ioOfTrace c2TblA2Trace = [] := rfl

theorem ioOfTrace_feDblMem : ioOfTrace feDblMemTrace = [] := by
  simp only [feDblMemTrace, ioOfTrace_pureOffs]

theorem ioOfTrace_feDblFifo (ws : List (BitVec 32)) (hw : ws.length = 8) :
    ioOfTrace (feDblFifoTrace ws) = (rot7f ws).map (.fifoPop ⟨3, by decide⟩) := by
  match ws, hw with
  | [_, _, _, _, _, _, _, _], _ => rfl

private theorem ioOfTrace_c2AddPrefold7 : ioOfTrace c2AddPrefold7Trace = [] := by
  simp only [c2AddPrefold7Trace, ioOfTrace_pureOffs]

theorem ioOfTrace_c2MaddFg (f g : List (BitVec 32)) (hf : f.length = 8) (hg : g.length = 8) :
    ioOfTrace (c2MaddFgTrace f g) =
      (List.zipWith (fun a b =>
        [.fifoPush ⟨2, by decide⟩ a, .fifoPush ⟨3, by decide⟩ b]) f g).flatten ++
      [.evSet 1#24, .evSet 4#24] := by
  match f, hf, g, hg with
  | [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _ =>
    simp only [c2MaddFgTrace, fgPushTrace, fgLoopTrace, ioOfTrace_append, ioOfTrace_pureOffs,
      ioOfTrace_c2AddPrefold7, ioOfTrace_feMulMem, ioOfTrace_cons, isCommOp, Bool.false_eq_true,
      ↓reduceIte, List.append_nil, List.nil_append, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, List.take_succ_cons, List.take_zero,
      List.zipWith_cons_cons, List.zipWith_nil_left, List.flatten_cons, List.flatten_nil,
      List.cons_append, List.append_assoc]

theorem ioOfTrace_c2W0Add (x y : List (BitVec 32)) (hx : x.length = 8) (hy : y.length = 8) :
    ioOfTrace (c2W0AddTrace x y) =
      .fifoPop ⟨2, by decide⟩ (x.getD 7 0#32) :: .fifoPop ⟨3, by decide⟩ (y.getD 7 0#32) ::
      (List.zipWith (fun a b => [.fifoPop ⟨2, by decide⟩ a, .fifoPop ⟨3, by decide⟩ b])
        (x.take 7) (y.take 7)).flatten := by
  match x, hx, y, hy with
  | [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _ =>
    simp only [c2W0AddTrace, c2W0AddLoopTrace, c2W0AddIterTrace, ioOfTrace_append,
      ioOfTrace_pureOffs, ioOfTrace_c2AddPrefold7, ioOfTrace_cons, isCommOp,
      Bool.false_eq_true, ↓reduceIte, List.append_nil, List.nil_append, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, List.take_succ_cons,
      List.take_zero, List.zipWith_cons_cons, List.zipWith_nil_left, List.flatten_cons,
      List.flatten_nil, List.cons_append]

theorem ioOfTrace_c2W1W2 (g f' : List (BitVec 32)) (hg : g.length = 8) (hf : f'.length = 8) :
    ioOfTrace (c2W1W2DblAddTrace g f') =
      .fifoPop ⟨3, by decide⟩ (g.getD 7 0#32) ::
      (List.zipWith (fun a b => [.fifoPop ⟨3, by decide⟩ a, .fifoPush ⟨0, by decide⟩ b])
        (g.take 7) (f'.take 7)).flatten ++
      [.fifoPush ⟨0, by decide⟩ (f'.getD 7 0#32)] ++
      f'.map (.fifoPush ⟨3, by decide⟩) := by
  match g, hg, f', hf with
  | [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _ =>
    simp only [c2W1W2DblAddTrace, c2W1W2LoopTrace, c2W1W2IterTrace, ioOfTrace_append,
      ioOfTrace_pureOffs, ioOfTrace_cons, ioOfTrace_nil, isCommOp, Bool.false_eq_true, ↓reduceIte,
      List.append_nil, List.nil_append, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, List.take_succ_cons, List.take_zero,
      List.zipWith_cons_cons, List.zipWith_nil_left, List.flatten_cons, List.flatten_nil,
      List.map_cons, List.map_nil, List.cons_append]
    rw [ioOfTrace_fifoPushC _ _ _ rfl]
    rfl

private theorem ioOfTrace_c2Inv2Loop (ws : List (BitVec 32)) :
    ioOfTrace (c2Inv2LoopTrace ws) = ws.map (.fifoPush ⟨0, by decide⟩) := by
  induction ws with
  | nil => rfl
  | cons w rest ih =>
    simp only [c2Inv2LoopTrace, ioOfTrace_cons, isCommOp, Bool.false_eq_true, ↓reduceIte,
      List.cons_append, List.nil_append, List.map_cons, ih]

theorem ioOfTrace_c2Phase4Prep (z : List (BitVec 32)) (hz : z.length = 8) :
    ioOfTrace (c2Phase4PrepTrace z) =
      z.map (.fifoPush ⟨1, by decide⟩) ++
      c2ConstInv2Words.map (.fifoPush ⟨0, by decide⟩) := by
  match z, hz with
  | [_, _, _, _, _, _, _, _], _ =>
    simp only [c2Phase4PrepTrace, c2SgZLoopTrace, ioOfTrace_append, ioOfTrace_pureOffs,
      ioOfTrace_c2Inv2Loop, ioOfTrace_cons, ioOfTrace_nil, isCommOp, Bool.false_eq_true,
      ↓reduceIte, List.append_nil, List.nil_append, List.map_cons, List.map_nil,
      List.cons_append]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio
