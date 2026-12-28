/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.BaoWeb3Plus1.X25519Cluster012Spec

/-!
# Hardware Contention-Freedom Helpers for `X25519_3Bio` (`BaoWeb3Plus1.X25519Cluster012Contention`)

Private-helper module proving `kahnMatches_contention_free`:
1. `PriorityDemuxRaceFree` (`x28`/`x29`) across Cores `0..2`.
2. 4-FIFO `FifoSingleWriterReaderFree` across Cores `0..2` and ALL 4 FIFOs `0..3` via generic
   `staticKahn3_no_two_push_pop` + `x25519StaticKahn3_kahn_progress`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.BaoWeb3Plus1

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio

private theorem count_take_succ_eq (ts : List CommTag) (x : CommTag) {p : Nat}
    (hp : p < ts.length) :
    (ts.take (p + 1)).count x = (ts.take p).count x + if ts[p]'hp == x then 1 else 0 := by
  rw [List.take_succ_eq_append_getElem hp, List.count_append, List.count_singleton]

private theorem staticKahn3_no_two_push_pop (sk : StaticKahn3)
    (hProg : ∀ {p0 p1 p2}, sk.SInv p0 p1 p2 →
      (p0 < sk.tags0.length ∨ p1 < sk.tags1.length ∨ p2 < sk.tags2.length) →
      (∃ h0 : p0 < sk.tags0.length,
        kahnTagEnabled sk.tags0 sk.tags1 sk.tags2 p0 p1 p2 (sk.tags0[p0]'h0)) ∨
      (∃ h1 : p1 < sk.tags1.length,
        kahnTagEnabled sk.tags0 sk.tags1 sk.tags2 p0 p1 p2 (sk.tags1[p1]'h1)) ∨
      (∃ h2 : p2 < sk.tags2.length,
        kahnTagEnabled sk.tags0 sk.tags1 sk.tags2 p0 p1 p2 (sk.tags2[p2]'h2)))
    (f : FifoId) (isPush : Bool) :
    let tag : CommTag := if isPush then .push f else .pop f
    ∀ (N p0 p1 p2 : Nat),
      (sk.tags0.length - p0) + (sk.tags1.length - p1) + (sk.tags2.length - p2) = N →
      sk.SInv p0 p1 p2 →
      ∀ (c₁ c₂ : Fin 3), c₁ ≠ c₂ →
        (∃ h1 : (match c₁.val with | 0 => p0 | 1 => p1 | _ => p2) <
            (match c₁.val with | 0 => sk.tags0 | 1 => sk.tags1 | _ => sk.tags2).length,
          (match c₁.val with | 0 => sk.tags0 | 1 => sk.tags1 | _ => sk.tags2)[
            match c₁.val with | 0 => p0 | 1 => p1 | _ => p2]'h1 = tag) →
        (∃ h2 : (match c₂.val with | 0 => p0 | 1 => p1 | _ => p2) <
            (match c₂.val with | 0 => sk.tags0 | 1 => sk.tags1 | _ => sk.tags2).length,
          (match c₂.val with | 0 => sk.tags0 | 1 => sk.tags1 | _ => sk.tags2)[
            match c₂.val with | 0 => p0 | 1 => p1 | _ => p2]'h2 = tag) →
        False := by
  intro tag N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro p0 p1 p2 hN hS c₁ c₂ hne ⟨h1, ht1⟩ ⟨h2, ht2⟩
    have hBnd := sk.hBounds p0 p1 p2 hS
    have hAt : ∀ (c : Fin 3) (hc : (match c.val with | 0 => p0 | 1 => p1 | _ => p2) <
        (match c.val with | 0 => sk.tags0 | 1 => sk.tags1 | _ => sk.tags2).length),
        (match c.val with | 0 => sk.tags0 | 1 => sk.tags1 | _ => sk.tags2)[
          match c.val with | 0 => p0 | 1 => p1 | _ => p2]'hc = tag →
        kahnTagEnabled sk.tags0 sk.tags1 sk.tags2 p0 p1 p2 tag →
        ∀ c' : Fin 3, c' ≠ c →
        (hc' : (match c'.val with | 0 => p0 | 1 => p1 | _ => p2) <
          (match c'.val with | 0 => sk.tags0 | 1 => sk.tags1 | _ => sk.tags2).length) →
        (match c'.val with | 0 => sk.tags0 | 1 => sk.tags1 | _ => sk.tags2)[
          match c'.val with | 0 => p0 | 1 => p1 | _ => p2]'hc' = tag → False := by
      intro c hc htc hEn c' hne' hc' htc'
      have hC012 : c = 0 ∨ c = 1 ∨ c = 2 := by
        rcases c with ⟨_ | _ | _ | _, hn⟩
        · exact .inl rfl
        · exact .inr (.inl rfl)
        · exact .inr (.inr rfl)
        · omega
      have hStepS : sk.SInv (if c = 0 then p0 + 1 else p0) (if c = 1 then p1 + 1 else p1)
          (if c = 2 then p2 + 1 else p2) := by
        rcases hC012 with rfl | rfl | rfl
        · exact sk.hStep0 p0 p1 p2 hS hc (htc ▸ hEn)
        · exact sk.hStep1 p0 p1 p2 hS hc (htc ▸ hEn)
        · exact sk.hStep2 p0 p1 p2 hS hc (htc ▸ hEn)
      cases isPush with
      | true =>
        have hP0 := sk.hPushIdx p0 p1 p2 hS c' f hc' htc'
        have hP1 := sk.hPushIdx _ _ _ hStepS c' f
          (by rcases hC012 with rfl | rfl | rfl <;> rcases c' with ⟨_ | _ | _ | _, _⟩ <;>
            first | omega | exact absurd rfl hne' | exact hc')
          (by rcases hC012 with rfl | rfl | rfl <;> rcases c' with ⟨_ | _ | _ | _, _⟩ <;>
            first | omega | exact absurd rfl hne' | exact htc')
        have hEqIdx : sk.pushIdx c' f
            (match c'.val with
             | 0 => if c = 0 then p0 + 1 else p0
             | 1 => if c = 1 then p1 + 1 else p1
             | _ => if c = 2 then p2 + 1 else p2) =
            sk.pushIdx c' f (match c'.val with | 0 => p0 | 1 => p1 | _ => p2) := by
          rcases hC012 with rfl | rfl | rfl <;> rcases c' with ⟨_ | _ | _ | _, _⟩ <;>
            first | omega | exact absurd rfl hne' | rfl
        have hEqCnt := hP1.trans (hEqIdx.trans hP0.symm)
        rcases hC012 with rfl | rfl | rfl
        · simp only [countPush, ↓reduceIte, show ¬((0 : Fin 3) = 1) by decide,
            show ¬((0 : Fin 3) = 2) by decide] at hEqCnt
          simp only [Fin.val_zero] at hc htc
          rw [count_take_succ_eq _ (.push f) hc, htc] at hEqCnt
          simp [tag] at hEqCnt
        · simp only [countPush, ↓reduceIte, show ¬((1 : Fin 3) = 0) by decide,
            show ¬((1 : Fin 3) = 2) by decide] at hEqCnt
          simp only [Fin.val_one] at hc htc
          rw [count_take_succ_eq _ (.push f) hc, htc] at hEqCnt
          simp [tag] at hEqCnt
        · simp only [countPush, ↓reduceIte, show ¬((2 : Fin 3) = 0) by decide,
            show ¬((2 : Fin 3) = 1) by decide] at hEqCnt
          simp only [Fin.val_two] at hc htc
          rw [count_take_succ_eq _ (.push f) hc, htc] at hEqCnt
          simp [tag] at hEqCnt
      | false =>
        have hP0 := sk.hPopIdx p0 p1 p2 hS c' f hc' htc'
        have hP1 := sk.hPopIdx _ _ _ hStepS c' f
          (by rcases hC012 with rfl | rfl | rfl <;> rcases c' with ⟨_ | _ | _ | _, _⟩ <;>
            first | omega | exact absurd rfl hne' | exact hc')
          (by rcases hC012 with rfl | rfl | rfl <;> rcases c' with ⟨_ | _ | _ | _, _⟩ <;>
            first | omega | exact absurd rfl hne' | exact htc')
        have hEqIdx : sk.popIdx c' f
            (match c'.val with
             | 0 => if c = 0 then p0 + 1 else p0
             | 1 => if c = 1 then p1 + 1 else p1
             | _ => if c = 2 then p2 + 1 else p2) =
            sk.popIdx c' f (match c'.val with | 0 => p0 | 1 => p1 | _ => p2) := by
          rcases hC012 with rfl | rfl | rfl <;> rcases c' with ⟨_ | _ | _ | _, _⟩ <;>
            first | omega | exact absurd rfl hne' | rfl
        have hEqCnt := hP1.trans (hEqIdx.trans hP0.symm)
        rcases hC012 with rfl | rfl | rfl
        · simp only [countPop, ↓reduceIte, show ¬((0 : Fin 3) = 1) by decide,
            show ¬((0 : Fin 3) = 2) by decide] at hEqCnt
          simp only [Fin.val_zero] at hc htc
          rw [count_take_succ_eq _ (.pop f) hc, htc] at hEqCnt
          simp [tag] at hEqCnt
        · simp only [countPop, ↓reduceIte, show ¬((1 : Fin 3) = 0) by decide,
            show ¬((1 : Fin 3) = 2) by decide] at hEqCnt
          simp only [Fin.val_one] at hc htc
          rw [count_take_succ_eq _ (.pop f) hc, htc] at hEqCnt
          simp [tag] at hEqCnt
        · simp only [countPop, ↓reduceIte, show ¬((2 : Fin 3) = 0) by decide,
            show ¬((2 : Fin 3) = 1) by decide] at hEqCnt
          simp only [Fin.val_two] at hc htc
          rw [count_take_succ_eq _ (.pop f) hc, htc] at hEqCnt
          simp [tag] at hEqCnt
    by_cases hEn : kahnTagEnabled sk.tags0 sk.tags1 sk.tags2 p0 p1 p2 tag
    · exact hAt c₁ h1 ht1 hEn c₂ hne.symm h2 ht2
    · have hRem : p0 < sk.tags0.length ∨ p1 < sk.tags1.length ∨ p2 < sk.tags2.length := by
        rcases c₁ with ⟨_ | _ | _ | _, _⟩
        · exact .inl h1
        · exact .inr (.inl h1)
        · exact .inr (.inr h1)
        · omega
      rcases hProg hS hRem with ⟨hp0, hE0⟩ | ⟨hp1, hE1⟩ | ⟨hp2, hE2⟩
      · have hne1 : c₁ ≠ 0 := fun h => by
          subst h
          exact hEn (ht1 ▸ hE0)
        have hne2 : c₂ ≠ 0 := fun h => by
          subst h
          exact hEn (ht2 ▸ hE0)
        exact ih (N - 1) (by omega) (p0 + 1) p1 p2 (by omega) (sk.hStep0 p0 p1 p2 hS hp0 hE0)
          c₁ c₂ hne
          (by rcases c₁ with ⟨_ | _ | _ | _, _⟩ <;>
            first | omega | exact absurd rfl hne1 | exact ⟨h1, ht1⟩)
          (by rcases c₂ with ⟨_ | _ | _ | _, _⟩ <;>
            first | omega | exact absurd rfl hne2 | exact ⟨h2, ht2⟩)
      · have hne1 : c₁ ≠ 1 := fun h => by
          subst h
          exact hEn (ht1 ▸ hE1)
        have hne2 : c₂ ≠ 1 := fun h => by
          subst h
          exact hEn (ht2 ▸ hE1)
        exact ih (N - 1) (by omega) p0 (p1 + 1) p2 (by omega) (sk.hStep1 p0 p1 p2 hS hp1 hE1)
          c₁ c₂ hne
          (by rcases c₁ with ⟨_ | _ | _ | _, _⟩ <;>
            first | omega | exact absurd rfl hne1 | exact ⟨h1, ht1⟩)
          (by rcases c₂ with ⟨_ | _ | _ | _, _⟩ <;>
            first | omega | exact absurd rfl hne2 | exact ⟨h2, ht2⟩)
      · have hne1 : c₁ ≠ 2 := fun h => by
          subst h
          exact hEn (ht1 ▸ hE2)
        have hne2 : c₂ ≠ 2 := fun h => by
          subst h
          exact hEn (ht2 ▸ hE2)
        exact ih (N - 1) (by omega) p0 p1 (p2 + 1) (by omega) (sk.hStep2 p0 p1 p2 hS hp2 hE2)
          c₁ c₂ hne
          (by rcases c₁ with ⟨_ | _ | _ | _, _⟩ <;>
            first | omega | exact absurd rfl hne1 | exact ⟨h1, ht1⟩)
          (by rcases c₂ with ⟨_ | _ | _ | _, _⟩ <;>
            first | omega | exact absurd rfl hne2 | exact ⟨h2, ht2⟩)

private theorem fifoTag_of_decode {ci : CoreImg} {cid : CoreId} {s : BioSystem} {t : CommTag}
    (hload : ci.Loaded (s.shared.imems.get cid))
    (hin : pcInText ci (s.cores.get cid).pc = true)
    (hnp : (s.cores.get cid).pendingWb = none)
    (hchk : checkPcTagFifo ci (s.cores.get cid).pc t = true) :
    (∀ f : FifoId, CoreWritesFifo cid f s → t = .push f) ∧
    (∀ f : FifoId, CoreReadsFifo cid f s → t = .pop f) := by
  have hdec := decode_of_pcInText (cid := cid) hload hin
  unfold checkPcTagFifo at hchk
  cases hd : ci.decodeAt (s.cores.get cid).pc.toNat with
  | none =>
    refine ⟨fun f hw => ?_, fun f hr => ?_⟩
    · rcases hw with ⟨_, _, hw⟩
      rw [hnp] at hw
      dsimp only at hw
      rw [hdec, hd] at hw
      exact hw.elim
    · rcases hr with ⟨_, _, _, hr⟩
      change (match bioDecode _ _ with
        | some d => (bioFifoRdMask d).getLsbD f.val = true | none => False) at hr
      rw [hdec, hd] at hr
      exact hr.elim
  | some d =>
    simp only [hd, Bool.and_eq_true] at hchk
    refine ⟨fun f hw => ?_, fun f hr => ?_⟩
    · rcases hw with ⟨_, _, hw⟩
      rw [hnp] at hw
      dsimp only at hw
      rw [hdec, hd] at hw
      cases hrd : d.rd with
      | none => simp [hrd] at hw
      | some rd =>
        have hwr := hchk.1
        simp only [hrd] at hw hwr
        rw [hw] at hwr
        exact beq_iff_eq.mp hwr
    · rcases hr with ⟨_, _, _, hr⟩
      change (match bioDecode _ _ with
        | some d => (bioFifoRdMask d).getLsbD f.val = true | none => False) at hr
      rw [hdec, hd] at hr
      have hrm := hchk.2
      simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hrm
      rcases f with ⟨_ | _ | _ | _ | _, hf⟩
      · exact hrm.1.1.1.resolve_left (by simp [hr])
      · exact hrm.1.1.2.resolve_left (by simp [hr])
      · exact hrm.1.2.resolve_left (by simp [hr])
      · exact hrm.2.resolve_left (by simp [hr])
      · omega

private theorem evMeta_of_decode {ci : CoreImg} {cid : CoreId} {s : BioSystem}
    {allowSet allowClr : Bool} {evSetPc : Nat}
    (hload : ci.Loaded (s.shared.imems.get cid))
    (hnp : (s.cores.get cid).pendingWb = none)
    (hchk : checkPcMemAndEv ci allowSet allowClr evSetPc (s.cores.get cid).pc = true) :
    (CoreWritesEvSet cid s → allowSet = true ∧ (s.cores.get cid).pc.toNat = evSetPc) ∧
    (CoreWritesEvClr cid s → allowClr = true) := by
  unfold checkPcMemAndEv at hchk
  simp only [Bool.and_eq_true] at hchk
  have hdec := decode_of_pcInText (cid := cid) hload hchk.1
  have hmeta := hchk.2
  cases hd : ci.decodeAt (s.cores.get cid).pc.toNat with
  | none =>
    refine ⟨fun hw => ?_, fun hw => ?_⟩
    · rcases hw with ⟨_, _, hw⟩
      rw [hnp] at hw
      dsimp only at hw
      rw [hdec, hd] at hw
      exact hw.elim
    · rcases hw with ⟨_, _, hw⟩
      rw [hnp] at hw
      dsimp only at hw
      rw [hdec, hd] at hw
      exact hw.elim
  | some d =>
    simp only [hd, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hmeta
    refine ⟨fun hw => ?_, fun hw => ?_⟩
    · rcases hw with ⟨_, _, hw⟩
      rw [hnp] at hw
      dsimp only at hw
      rw [hdec, hd] at hw
      exact hmeta.1.2.resolve_left (fun h => h hw)
    · rcases hw with ⟨_, _, hw⟩
      rw [hnp] at hw
      dsimp only at hw
      rw [hdec, hd] at hw
      exact hmeta.2.resolve_left (fun h => h hw)

private theorem c2NlCnt_push2_zero_of_lt {k2 : Nat} (hk : k2 < 12784) :
    c2NlCnt (.push 2) k2 = 0 := by
  have hS : c2NlStart.count (.push 2) = 0 := by decide
  have hL1 : (c2NlLadderRound 1).count (.push 2) = 0 := by decide
  have hL2 : (c2NlLadderRound 2).count (.push 2) = 0 := by decide
  have hF : c2NlFswSgInit.count (.push 2) = 0 := by decide
  have hTake0 : ∀ (xs : List CommTag) (m : Nat), xs.count (.push 2) = 0 →
      (xs.take m).count (.push 2) = 0 := fun xs m hz => by
    have hle : (xs.take m).count (.push 2) ≤ xs.count (.push 2) := by
      have h := congrArg (List.count (.push 2)) (List.take_append_drop m xs)
      rw [List.count_append] at h
      omega
    omega
  unfold c2NlCnt
  split
  · exact hTake0 _ _ hS
  · rw [hS, Nat.zero_add]
    split
    · dsimp only
      simp only [Nat.zero_add]
      split
      · have hLr : (c2NlLadderRound (ladderEvFin3 ((k2 - 8) / 50))).count (.push 2) = 0 := by
          unfold ladderEvFin3
          split
          · exact hL1
          · exact hL2
        exact hTake0 _ _ hLr
      · rfl
    · simp only [Nat.zero_add, ite_eq_left (by omega : k2 ≤ 12784)]
      exact hTake0 _ _ hF

private theorem c2NlCnt_pop2_pos_of_pos {k2 : Nat} (hpos : 0 < k2) :
    0 < c2NlCnt (.pop 2) k2 := by
  have hS1 : (c2NlStart.take 1).count (.pop 2) = 1 := by decide
  have hS : c2NlStart.count (.pop 2) = 8 := by decide
  unfold c2NlCnt
  split
  · have h := congrArg (List.count (.pop 2)) (List.take_append_drop 1 (c2NlStart.take k2))
    rw [List.count_append, List.take_take, Nat.min_eq_left hpos, hS1] at h
    omega
  · rw [hS]
    omega

private theorem x25519_no_evSet_0_and_2 {p0 p1 p2 : Nat}
    (hS : x25519StaticKahn3.SInv p0 p1 p2)
    (hp0 : p0 < c0RefAll.length) (hp2 : p2 < c2RefAll.length)
    (h0 : (c0RefAll[p0]'hp0).1 = 0x0b70#32)
    (h2 : (c2RefAll[p2]'hp2).1 = 0x0c12#32) : False := by
  have hTag0 : c0Tags[p0]'(by simpa [c0Tags] using hp0) = .setEv 0 := by
    simpa [c0Tags] using c0RefAll_0b70_is_setEv0 _ (List.getElem_mem hp0) h0
  have hNl := hS.2.2.2
  have hSetEq := x25519StaticKahn3_hSetEv0 p0 p1 p2 hS 0 0 (by simpa [c0Tags] using hp0) hTag0
  have hCnt0 : ∀ x : CommTag, x ≠ .local →
      (c0Tags.take p0).count x = c0NlCnt x (nonLocBefore c0Tags p0) := fun x hx => by
    rw [count_take_eq_nonLoc c0Tags hx p0, nonLoc_c0Tags, c0NlAll_take_count x _ hNl.1]
  have hCnt1 : ∀ x : CommTag, x ≠ .local →
      (c1Tags.take p1).count x = c1NlCnt x (nonLocBefore c1Tags p1) := fun x hx => by
    rw [count_take_eq_nonLoc c1Tags hx p1, nonLoc_c1Tags, c1NlAll_take_count x _ hNl.2.1]
  have hCnt2 : ∀ x : CommTag, x ≠ .local →
      (c2Tags.take p2).count x = c2NlCnt x (nonLocBefore c2Tags p2) := fun x hx => by
    rw [count_take_eq_nonLoc c2Tags hx p2, nonLoc_c2Tags, c2NlAll_take_count x _ hNl.2.2.1]
  have hleTake : ∀ (ts : List CommTag) (m : Nat),
      (ts.take m).count (.clrEv 0) ≤ ts.count (.clrEv 0) := fun ts m => by
    have h := congrArg (List.count (.clrEv 0)) (List.take_append_drop m ts)
    rw [List.count_append] at h
    omega
  have hClr0 : countClrEv c0Tags 0 p0 = 0 ∧ countClrEv c1Tags 0 p1 = 0 ∧
      countClrEv c2Tags 0 p2 = 0 := by
    have hno0 : c0Tags.count (.clrEv 0) = 0 := by
      rw [count_eq_nonLoc c0Tags (by decide), nonLoc_c0Tags,
        ← List.take_length (l := c0NlAll), c0NlAll_len, c0NlAll_take_count _ 15497 (Nat.le_refl _)]
      decide
    have hno1 : c1Tags.count (.clrEv 0) = 0 := by
      rw [count_eq_nonLoc c1Tags (by decide), nonLoc_c1Tags,
        ← List.take_length (l := c1NlAll), c1NlAll_len, c1NlAll_take_count _ 22932 (Nat.le_refl _)]
      decide
    have hno2 : c2Tags.count (.clrEv 0) = 0 := by
      rw [count_eq_nonLoc c2Tags (by decide), nonLoc_c2Tags,
        ← List.take_length (l := c2NlAll), c2NlAll_len, c2NlAll_take_count _ 12888 (Nat.le_refl _)]
      decide
    refine ⟨?_, ?_, ?_⟩
    · have := hleTake c0Tags p0
      unfold countClrEv
      omega
    · have := hleTake c1Tags p1
      unfold countClrEv
      omega
    · have := hleTake c2Tags p2
      unfold countClrEv
      omega
  have hk0Set0 : c0NlCnt (.setEv 0) (nonLocBefore c0Tags p0) = 0 := by
    rw [← hCnt0 (.setEv 0) (by decide)]
    unfold countSetEv at hSetEq
    rw [hClr0.1, hClr0.2.1, hClr0.2.2] at hSetEq
    omega
  have hk0Lt : nonLocBefore c0Tags p0 < 17 := by
    by_cases hlt : nonLocBefore c0Tags p0 < 17
    · exact hlt
    · exfalso
      have hSA : c0NlStageA.count (.setEv 0) = 1 := by decide
      have hpos : 0 < c0NlCnt (.setEv 0) (nonLocBefore c0Tags p0) := by
        unfold c0NlCnt
        split
        · have heq : nonLocBefore c0Tags p0 = 17 := by omega
          rw [heq]
          have hT : c0NlStageA.take 17 = c0NlStageA := by decide
          rw [hT, hSA]
          omega
        · rw [hSA]
          omega
      omega
  have hk1Zero : nonLocBefore c1Tags p1 = 0 := by
    have h1 := hNl.2.2.2.2.2.1
    omega
  have hk2Lt : nonLocBefore c2Tags p2 < 12784 := by
    have h1 := hNl.2.2.2.2.2.2.2.1
    omega
  have hc0P2 : c0NlCnt (.push 2) (nonLocBefore c0Tags p0) = 0 := by
    unfold c0NlCnt
    rw [ite_eq_left (by omega)]
    have hSA : c0NlStageA.count (.push 2) = 0 := by decide
    have hle : (c0NlStageA.take (nonLocBefore c0Tags p0)).count (.push 2) ≤
        c0NlStageA.count (.push 2) := by
      have h := congrArg (List.count (.push 2))
        (List.take_append_drop (nonLocBefore c0Tags p0) c0NlStageA)
      rw [List.count_append] at h
      omega
    omega
  have hc1P2 : c1NlCnt (.push 2) 0 = 0 := by decide
  have hc2P2 : c2NlCnt (.push 2) (nonLocBefore c2Tags p2) = 0 := c2NlCnt_push2_zero_of_lt hk2Lt
  have hFb2 := (hNl.2.2.2.1 2).1
  simp only [nlTotPop, nlTotPush, nlPop, nlPush, Fin.val_zero, Fin.val_one, Fin.val_two,
    hk1Zero, hc0P2, hc1P2, hc2P2, x25519InitFifoLen] at hFb2
  have hk2Zero : nonLocBefore c2Tags p2 = 0 := by
    by_cases hz : nonLocBefore c2Tags p2 = 0
    · exact hz
    · exfalso
      have hpos := c2NlCnt_pop2_pos_of_pos (k2 := nonLocBefore c2Tags p2) (by omega)
      omega
  have hp2Lt : p2 < c2RefStart.length := by
    by_cases hlt : p2 < c2RefStart.length
    · exact hlt
    · exfalso
      have hmono := nonLocBefore_mono c2Tags (show c2RefStart.length ≤ p2 by omega)
      have hS8 : 0 < nonLocBefore c2Tags c2RefStart.length := by
        have hT : c2Tags.take c2RefStart.length = c2RefStart.map (fun e => evToTag e.2) := by
          unfold c2Tags c2RefAll
          simp only [List.map_append, List.append_assoc, List.take_append_of_le_length,
            List.length_map, Nat.le_refl]
          rw [← List.length_map (f := fun e : W32 × CommEvent => evToTag e.2), List.take_length]
        unfold nonLocBefore
        rw [hT]
        decide
      omega
  have hMemS : c2RefAll[p2]'hp2 ∈ c2RefStart := by
    have hEq : c2RefAll[p2]'hp2 = c2RefStart[p2]'hp2Lt := by
      unfold c2RefAll
      simp only [List.append_assoc]
      exact List.getElem_append_left hp2Lt
    rw [hEq]
    exact List.getElem_mem hp2Lt
  exact c2RefStart_no_0c12 _ hMemS h2

@[expose] public section

theorem kahnMatches_contention_free {inp : List W32 × List W32} {bio0 : BioSystem}
    {clk0 clk1 : BitVec 30} {p0 p1 p2 : Nat} {s : BioSystem}
    (hm : KahnMatches x25519KahnRun3 inp bio0 clk0 clk1 p0 p1 p2 (isolate012 s))
    (hImLd : TargetImemsLoaded .x25519_3bio s.shared.imems) :
    ((∀ c₁ c₂, c₁ ≠ 3 → c₂ ≠ 3 → CoreWritesEvSet c₁ s → CoreWritesEvSet c₂ s → c₁ = c₂) ∧
     (∀ c₁ c₂, c₁ ≠ 3 → c₂ ≠ 3 → CoreWritesEvClr c₁ s → CoreWritesEvClr c₂ s → c₁ = c₂)) ∧
    (∀ f : FifoId,
     (∀ c₁ c₂, c₁ ≠ 3 → c₂ ≠ 3 → CoreWritesFifo c₁ f s → CoreWritesFifo c₂ f s → c₁ = c₂) ∧
     (∀ c₁ c₂, c₁ ≠ 3 → c₂ ≠ 3 → CoreReadsFifo c₁ f s → CoreReadsFifo c₂ f s → c₁ = c₂)) := by
  have ⟨hL0, hL1, hL2⟩ := (targetImemsLoaded_x25519_3bio_iff _).mp hImLd
  have hS := hm.2.2.2.1
  have hBnd := x25519KahnRun3.sk.hBounds p0 p1 p2 hS
  have hIso := dmaStateEq012_isolate012 s
  have hC0Info : ∀ (h0 : CoreWritesEvSet 0 s ∨ CoreWritesEvClr 0 s ∨
      (∃ f, CoreWritesFifo 0 f s) ∨ (∃ f, CoreReadsFifo 0 f s)),
      ∃ hp : p0 < x25519KahnRun3.sk.tags0.length,
        (s.cores.get 0).pendingWb = none ∧
        (s.cores.get 0).pc = x25519KahnRun3.sk.pcs0[p0]'(x25519KahnRun3.sk.hLen0 ▸ hp) := by
    intro hAny
    by_cases hp : p0 < x25519KahnRun3.sk.tags0.length
    · have hSpec := (core0At_stepSpec x25519KahnRun3_lastPc hm.2.2.2.2.1 hBnd.1).2 hp 0#30
      rw [← hIso.1 0 (by decide)] at hSpec
      obtain ⟨hpc, _, _, _, _, hSt, _⟩ := hSpec
      exact ⟨hp, hSt.2.2.2.1, hpc⟩
    · have htr := ((core0At_stepSpec x25519KahnRun3_lastPc hm.2.2.2.2.1 hBnd.1).1 (by omega)).1
      rw [← hIso.1 0 (by decide)] at htr
      rcases hAny with h1 | h1 | ⟨_, h1⟩ | ⟨_, h1⟩
      · exact absurd h1.2.1 (by simp [htr])
      · exact absurd h1.2.1 (by simp [htr])
      · exact absurd h1.2.1 (by simp [htr])
      · exact absurd h1.2.1 (by simp [htr])
  have hC1Info : ∀ (h1 : CoreWritesEvSet 1 s ∨ CoreWritesEvClr 1 s ∨
      (∃ f, CoreWritesFifo 1 f s) ∨ (∃ f, CoreReadsFifo 1 f s)),
      ∃ hp : p1 < x25519KahnRun3.sk.tags1.length,
        (s.cores.get 1).pendingWb = none ∧
        (s.cores.get 1).pc = x25519KahnRun3.sk.pcs1[p1]'(x25519KahnRun3.sk.hLen1 ▸ hp) := by
    intro hAny
    by_cases hp : p1 < x25519KahnRun3.sk.tags1.length
    · have hSpec := (workerAt_stepSpec x25519KahnRun3.sk.hLen1 hm.2.2.2.2.2.1).2 hp clk1
      rw [← hIso.1 1 (by decide)] at hSpec
      obtain ⟨hpc, _, _, _, _, hSt, _⟩ := hSpec
      exact ⟨hp, hSt.2.2.2.1, hpc⟩
    · have hPk := (workerAt_stepSpec x25519KahnRun3.sk.hLen1 hm.2.2.2.2.2.1).1 (by omega)
      rw [← hIso.1 1 (by decide)] at hPk
      have hNo := c1Park_no_ev_fifo hL1 hPk.1.2.1 hPk.2
      rcases hAny with h | h | ⟨f, h⟩ | ⟨f, h⟩
      · exact absurd h hNo.1
      · exact absurd h hNo.2.1
      · exact absurd h (hNo.2.2 f).1
      · exact absurd h (hNo.2.2 f).2
  have hC2Info : ∀ (h2 : CoreWritesEvSet 2 s ∨ CoreWritesEvClr 2 s ∨
      (∃ f, CoreWritesFifo 2 f s) ∨ (∃ f, CoreReadsFifo 2 f s)),
      ∃ hp : p2 < x25519KahnRun3.sk.tags2.length,
        (s.cores.get 2).pendingWb = none ∧
        (s.cores.get 2).pc = x25519KahnRun3.sk.pcs2[p2]'(x25519KahnRun3.sk.hLen2 ▸ hp) := by
    intro hAny
    by_cases hp : p2 < x25519KahnRun3.sk.tags2.length
    · have hSpec := (workerAt_stepSpec x25519KahnRun3.sk.hLen2 hm.2.2.2.2.2.2.1).2 hp clk1
      rw [← hIso.1 2 (by decide)] at hSpec
      obtain ⟨hpc, _, _, _, _, hSt, _⟩ := hSpec
      exact ⟨hp, hSt.2.2.2.1, hpc⟩
    · have hPk := (workerAt_stepSpec x25519KahnRun3.sk.hLen2 hm.2.2.2.2.2.2.1).1 (by omega)
      rw [← hIso.1 2 (by decide)] at hPk
      have hNo := c2Park_no_ev_fifo hL2 hPk.1.2.1 hPk.2
      rcases hAny with h | h | ⟨f, h⟩ | ⟨f, h⟩
      · exact absurd h hNo.1
      · exact absurd h hNo.2.1
      · exact absurd h (hNo.2.2 f).1
      · exact absurd h (hNo.2.2 f).2
  have hNoSet1 : ¬ CoreWritesEvSet 1 s := fun hw => by
    obtain ⟨hp, hnp, hpc⟩ := hC1Info (.inl hw)
    have hm1 := (evMeta_of_decode hL1 hnp (hpc ▸ c1Pcs_elem_ok _)).1 hw
    cases hm1.1
  have hNoClr1 : ¬ CoreWritesEvClr 1 s := fun hw => by
    obtain ⟨hp, hnp, hpc⟩ := hC1Info (.inr (.inl hw))
    have hm1 := (evMeta_of_decode hL1 hnp (hpc ▸ c1Pcs_elem_ok _)).2 hw
    cases hm1
  have hNoClr2 : ¬ CoreWritesEvClr 2 s := fun hw => by
    obtain ⟨hp, hnp, hpc⟩ := hC2Info (.inr (.inl hw))
    have hm2 := (evMeta_of_decode hL2 hnp (hpc ▸ c2Pcs_elem_ok _)).2 hw
    cases hm2
  have hSStatic : x25519StaticKahn3.SInv p0 p1 p2 := by
    rwa [← x25519KahnRun3_sk_eq]
  have hGetEq : ∀ {α : Type} {a b : List α} (hab : a = b) {i : Nat}
      (ha : i < a.length) (hb : i < b.length), a[i]'ha = b[i]'hb := by
    intro _ _ _ hab _ _ _
    subst hab
    rfl
  have hNoSet02 : ¬ (CoreWritesEvSet 0 s ∧ CoreWritesEvSet 2 s) := fun ⟨hw0, hw2⟩ => by
    obtain ⟨hp0, hnp0, hpc0⟩ := hC0Info (.inl hw0)
    obtain ⟨hp2, hnp2, hpc2⟩ := hC2Info (.inl hw2)
    have hpc0Eq : (s.cores.get 0).pc = 0x0b70#32 := BitVec.eq_of_toNat_eq
      ((evMeta_of_decode hL0 hnp0 (hpc0 ▸ c0Pcs_elem_ok _)).1 hw0).2
    have hpc2Eq : (s.cores.get 2).pc = 0x0c12#32 := BitVec.eq_of_toNat_eq
      ((evMeta_of_decode hL2 hnp2 (hpc2 ▸ c2Pcs_elem_ok _)).1 hw2).2
    have hp0' : p0 < c0RefAll.length := by
      simpa [x25519KahnRun3_sk_eq, x25519StaticKahn3, c0Tags] using hp0
    have hp2' : p2 < c2RefAll.length := by
      simpa [x25519KahnRun3_sk_eq, x25519StaticKahn3, c2Tags] using hp2
    have h0Ref : (c0RefAll[p0]'hp0').1 = 0x0b70#32 := by
      have h1 : x25519KahnRun3.sk.pcs0[p0]'(x25519KahnRun3.sk.hLen0 ▸ hp0) =
          (c0RefAll[p0]'hp0').1 := by
        have hEq := hGetEq (congrArg StaticKahn3.pcs0 x25519KahnRun3_sk_eq)
          (x25519KahnRun3.sk.hLen0 ▸ hp0) (by simpa [x25519StaticKahn3, c0Pcs] using hp0')
        simpa [x25519StaticKahn3, c0Pcs] using hEq
      rw [← h1, ← hpc0, hpc0Eq]
    have h2Ref : (c2RefAll[p2]'hp2').1 = 0x0c12#32 := by
      have h1 : x25519KahnRun3.sk.pcs2[p2]'(x25519KahnRun3.sk.hLen2 ▸ hp2) =
          (c2RefAll[p2]'hp2').1 := by
        have hEq := hGetEq (congrArg StaticKahn3.pcs2 x25519KahnRun3_sk_eq)
          (x25519KahnRun3.sk.hLen2 ▸ hp2) (by simpa [x25519StaticKahn3, c2Pcs] using hp2')
        simpa [x25519StaticKahn3, c2Pcs] using hEq
      rw [← h1, ← hpc2, hpc2Eq]
    exact x25519_no_evSet_0_and_2 hSStatic hp0' hp2' h0Ref h2Ref
  have hFin3 : ∀ (cid : CoreId), cid ≠ 3 → cid.val < 3 := fun cid hc3 => by
    have hne : cid.val ≠ 3 := fun hv => hc3 (Fin.ext hv)
    have := cid.isLt
    omega
  have hFifoTag : ∀ (cid : CoreId) (hc3 : cid ≠ 3) (f : FifoId) (isPush : Bool),
      (if isPush then CoreWritesFifo cid f s else CoreReadsFifo cid f s) →
      let cid3 : Fin 3 := ⟨cid.val, hFin3 cid hc3⟩
      ∃ hp : (match cid3.val with | 0 => p0 | 1 => p1 | _ => p2) <
          (match cid3.val with
           | 0 => x25519StaticKahn3.tags0
           | 1 => x25519StaticKahn3.tags1
           | _ => x25519StaticKahn3.tags2).length,
        (match cid3.val with
         | 0 => x25519StaticKahn3.tags0
         | 1 => x25519StaticKahn3.tags1
         | _ => x25519StaticKahn3.tags2)[
          match cid3.val with | 0 => p0 | 1 => p1 | _ => p2]'hp =
          (if isPush then .push f else .pop f) := by
    intro cid hc3 f isPush hFR
    have hC012 : cid = 0 ∨ cid = 1 ∨ cid = 2 := by
      rcases cid with ⟨_ | _ | _ | _ | _, hn⟩
      · exact .inl rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inr rfl)
      · exact absurd rfl hc3
      · omega
    rcases hC012 with rfl | rfl | rfl
    · have hAny : CoreWritesEvSet 0 s ∨ CoreWritesEvClr 0 s ∨
          (∃ f, CoreWritesFifo 0 f s) ∨ (∃ f, CoreReadsFifo 0 f s) := by
        cases isPush
        · exact .inr (.inr (.inr ⟨f, hFR⟩))
        · exact .inr (.inr (.inl ⟨f, hFR⟩))
      obtain ⟨hp, hnp, hpc⟩ := hC0Info hAny
      have hin : pcInText c0Img (s.cores.get 0).pc = true :=
        (Bool.and_eq_true _ _ |>.mp (hpc ▸ c0Pcs_elem_ok _)).1
      have hpS : p0 < x25519StaticKahn3.tags0.length := by
        simpa [x25519KahnRun3_sk_eq] using hp
      have hp' : p0 < c0RefAll.length := by simpa [x25519StaticKahn3, c0Tags] using hpS
      have hpcE : (s.cores.get 0).pc = (c0RefAll[p0]'hp').1 := by
        have hEq := hGetEq (congrArg StaticKahn3.pcs0 x25519KahnRun3_sk_eq)
          (x25519KahnRun3.sk.hLen0 ▸ hp) (by simpa [x25519StaticKahn3, c0Pcs] using hp')
        rw [hpc]
        simpa [x25519StaticKahn3, c0Pcs] using hEq
      have hchk :
          checkPcTagFifo c0Img (s.cores.get 0).pc (x25519StaticKahn3.tags0[p0]'hpS) = true := by
        have htgE : x25519StaticKahn3.tags0[p0]'hpS = evToTag (c0RefAll[p0]'hp').2 := by
          simp [x25519StaticKahn3, c0Tags]
        rw [hpcE, htgE]
        exact c0RefAll_fifo_tag_ok _ (List.getElem_mem hp')
      have hRes := fifoTag_of_decode hL0 hin hnp hchk
      cases isPush
      · exact ⟨hpS, hRes.2 f hFR⟩
      · exact ⟨hpS, hRes.1 f hFR⟩
    · have hAny : CoreWritesEvSet 1 s ∨ CoreWritesEvClr 1 s ∨
          (∃ f, CoreWritesFifo 1 f s) ∨ (∃ f, CoreReadsFifo 1 f s) := by
        cases isPush
        · exact .inr (.inr (.inr ⟨f, hFR⟩))
        · exact .inr (.inr (.inl ⟨f, hFR⟩))
      obtain ⟨hp, hnp, hpc⟩ := hC1Info hAny
      have hin : pcInText c1Img (s.cores.get 1).pc = true :=
        (Bool.and_eq_true _ _ |>.mp (hpc ▸ c1Pcs_elem_ok _)).1
      have hpS : p1 < x25519StaticKahn3.tags1.length := by
        simpa [x25519KahnRun3_sk_eq] using hp
      have hp' : p1 < c1RefAll.length := by simpa [x25519StaticKahn3, c1Tags] using hpS
      have hpcE : (s.cores.get 1).pc = (c1RefAll[p1]'hp').1 := by
        have hEq := hGetEq (congrArg StaticKahn3.pcs1 x25519KahnRun3_sk_eq)
          (x25519KahnRun3.sk.hLen1 ▸ hp) (by simpa [x25519StaticKahn3, c1Pcs] using hp')
        rw [hpc]
        simpa [x25519StaticKahn3, c1Pcs] using hEq
      have hchk :
          checkPcTagFifo c1Img (s.cores.get 1).pc (x25519StaticKahn3.tags1[p1]'hpS) = true := by
        have htgE : x25519StaticKahn3.tags1[p1]'hpS = evToTag (c1RefAll[p1]'hp').2 := by
          simp [x25519StaticKahn3, c1Tags]
        rw [hpcE, htgE]
        exact c1RefAll_fifo_tag_ok _ (List.getElem_mem hp')
      have hRes := fifoTag_of_decode hL1 hin hnp hchk
      cases isPush
      · exact ⟨hpS, hRes.2 f hFR⟩
      · exact ⟨hpS, hRes.1 f hFR⟩
    · have hAny : CoreWritesEvSet 2 s ∨ CoreWritesEvClr 2 s ∨
          (∃ f, CoreWritesFifo 2 f s) ∨ (∃ f, CoreReadsFifo 2 f s) := by
        cases isPush
        · exact .inr (.inr (.inr ⟨f, hFR⟩))
        · exact .inr (.inr (.inl ⟨f, hFR⟩))
      obtain ⟨hp, hnp, hpc⟩ := hC2Info hAny
      have hin : pcInText c2Img (s.cores.get 2).pc = true :=
        (Bool.and_eq_true _ _ |>.mp (hpc ▸ c2Pcs_elem_ok _)).1
      have hpS : p2 < x25519StaticKahn3.tags2.length := by
        simpa [x25519KahnRun3_sk_eq] using hp
      have hp' : p2 < c2RefAll.length := by simpa [x25519StaticKahn3, c2Tags] using hpS
      have hpcE : (s.cores.get 2).pc = (c2RefAll[p2]'hp').1 := by
        have hEq := hGetEq (congrArg StaticKahn3.pcs2 x25519KahnRun3_sk_eq)
          (x25519KahnRun3.sk.hLen2 ▸ hp) (by simpa [x25519StaticKahn3, c2Pcs] using hp')
        rw [hpc]
        simpa [x25519StaticKahn3, c2Pcs] using hEq
      have hchk :
          checkPcTagFifo c2Img (s.cores.get 2).pc (x25519StaticKahn3.tags2[p2]'hpS) = true := by
        have htgE : x25519StaticKahn3.tags2[p2]'hpS = evToTag (c2RefAll[p2]'hp').2 := by
          simp [x25519StaticKahn3, c2Tags]
        rw [hpcE, htgE]
        exact c2RefAll_fifo_tag_ok _ (List.getElem_mem hp')
      have hRes := fifoTag_of_decode hL2 hin hnp hchk
      cases isPush
      · exact ⟨hpS, hRes.2 f hFR⟩
      · exact ⟨hpS, hRes.1 f hFR⟩
  have hCoreCases : ∀ c : CoreId, c ≠ 3 → c = 0 ∨ c = 1 ∨ c = 2 := fun c hc => by
    rcases c with ⟨_ | _ | _ | _ | _, _⟩
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)
    · exact absurd rfl hc
    · omega
  refine ⟨⟨fun c₁ c₂ h1 h2 hw1 hw2 => ?_, fun c₁ c₂ h1 h2 hw1 hw2 => ?_⟩,
    fun f => ⟨fun c₁ c₂ h1 h2 hw1 hw2 => ?_, fun c₁ c₂ h1 h2 hr1 hr2 => ?_⟩⟩
  · rcases hCoreCases c₁ h1 with rfl | rfl | rfl <;>
      rcases hCoreCases c₂ h2 with rfl | rfl | rfl
    · rfl
    · exact absurd hw2 hNoSet1
    · exact absurd ⟨hw1, hw2⟩ hNoSet02
    · exact absurd hw1 hNoSet1
    · rfl
    · exact absurd hw1 hNoSet1
    · exact absurd ⟨hw2, hw1⟩ hNoSet02
    · exact absurd hw2 hNoSet1
    · rfl
  · rcases hCoreCases c₁ h1 with rfl | rfl | rfl <;>
      rcases hCoreCases c₂ h2 with rfl | rfl | rfl
    · rfl
    · exact absurd hw2 hNoClr1
    · exact absurd hw2 hNoClr2
    · exact absurd hw1 hNoClr1
    · rfl
    · exact absurd hw1 hNoClr1
    · exact absurd hw1 hNoClr2
    · exact absurd hw1 hNoClr2
    · rfl
  · by_cases heq : c₁ = c₂
    · exact heq
    · exfalso
      have hne3 : (⟨c₁.val, hFin3 c₁ h1⟩ : Fin 3) ≠ ⟨c₂.val, hFin3 c₂ h2⟩ :=
        fun h => heq (Fin.ext (congrArg (fun x : Fin 3 => x.val) h))
      exact staticKahn3_no_two_push_pop x25519StaticKahn3
        (fun hSi hRem => x25519StaticKahn3_kahn_progress hSi hRem) f true _ p0 p1 p2 rfl hSStatic
        ⟨c₁.val, hFin3 c₁ h1⟩ ⟨c₂.val, hFin3 c₂ h2⟩ hne3
        (hFifoTag c₁ h1 f true hw1) (hFifoTag c₂ h2 f true hw2)
  · by_cases heq : c₁ = c₂
    · exact heq
    · exfalso
      have hne3 : (⟨c₁.val, hFin3 c₁ h1⟩ : Fin 3) ≠ ⟨c₂.val, hFin3 c₂ h2⟩ :=
        fun h => heq (Fin.ext (congrArg (fun x : Fin 3 => x.val) h))
      exact staticKahn3_no_two_push_pop x25519StaticKahn3
        (fun hSi hRem => x25519StaticKahn3_kahn_progress hSi hRem) f false _ p0 p1 p2 rfl hSStatic
        ⟨c₁.val, hFin3 c₁ h1⟩ ⟨c₂.val, hFin3 c₂ h2⟩ hne3
        (hFifoTag c₁ h1 f false hr1) (hFifoTag c₂ h2 f false hr2)

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.BaoWeb3Plus1
