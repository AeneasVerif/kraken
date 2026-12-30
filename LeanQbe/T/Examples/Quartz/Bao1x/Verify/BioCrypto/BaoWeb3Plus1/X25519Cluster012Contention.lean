/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.BaoWeb3Plus1.X25519Cluster012Spec

/-!
# Hardware Contention-Freedom Helpers for `X25519_3Bio` (`BaoWeb3Plus1.X25519Cluster012Contention`)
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
      have hC012 : c = 0 ∨ c = 1 ∨ c = 2 := by rcases c with ⟨_ | _ | _ | _, _⟩ <;> first | omega |
        simp
      have hStepS : sk.SInv (if c = 0 then p0 + 1 else p0) (if c = 1 then p1 + 1 else p1)
          (if c = 2 then p2 + 1 else p2) := by
        rcases hC012 with rfl | rfl | rfl
        · exact sk.hStep0 p0 p1 p2 hS hc (htc ▸ hEn)
        · exact sk.hStep1 p0 p1 p2 hS hc (htc ▸ hEn)
        · exact sk.hStep2 p0 p1 p2 hS hc (htc ▸ hEn)
      have hEqCnt : (sk.tags0.take (if c = 0 then p0 + 1 else p0)).count tag +
          (sk.tags1.take (if c = 1 then p1 + 1 else p1)).count tag +
          (sk.tags2.take (if c = 2 then p2 + 1 else p2)).count tag =
          (sk.tags0.take p0).count tag + (sk.tags1.take p1).count tag +
            (sk.tags2.take p2).count tag := by
        cases isPush
        · have hP0 := sk.hPopIdx p0 p1 p2 hS c' f hc' htc'
          have hP1 := sk.hPopIdx _ _ _ hStepS c' f
            (by rcases hC012 with rfl | rfl | rfl <;> rcases c' with ⟨_ | _ | _ | _, _⟩ <;>
              first | omega | exact absurd rfl hne' | exact hc')
            (by rcases hC012 with rfl | rfl | rfl <;> rcases c' with ⟨_ | _ | _ | _, _⟩ <;>
              first | omega | exact absurd rfl hne' | exact htc')
          have hEq := hP1.trans ((by
            rcases hC012 with rfl | rfl | rfl <;> rcases c' with ⟨_ | _ | _ | _, _⟩ <;>
              first | omega | exact absurd rfl hne' | rfl
            : sk.popIdx c' f _ = sk.popIdx c' f _).trans hP0.symm)
          simpa [tag, countPop] using hEq
        · have hP0 := sk.hPushIdx p0 p1 p2 hS c' f hc' htc'
          have hP1 := sk.hPushIdx _ _ _ hStepS c' f
            (by rcases hC012 with rfl | rfl | rfl <;> rcases c' with ⟨_ | _ | _ | _, _⟩ <;>
              first | omega | exact absurd rfl hne' | exact hc')
            (by rcases hC012 with rfl | rfl | rfl <;> rcases c' with ⟨_ | _ | _ | _, _⟩ <;>
              first | omega | exact absurd rfl hne' | exact htc')
          have hEq : sk.totPush f (if c = 0 then p0 + 1 else p0) (if c =
            1 then p1 + 1 else p1) (if c = 2 then p2 + 1 else p2) =
              sk.totPush f p0 p1 p2 := by
            rcases hC012 with rfl | rfl | rfl <;> rcases c' with ⟨_ | _ | _ | _, _⟩ <;>
              first | omega | exact absurd rfl hne' | exact hP1.trans hP0.symm
          unfold StaticKahn3.totPush countPush at hEq
          have hEq' : ((sk.tags0.take (if c = 0 then p0 + 1 else p0)).count tag +
              (sk.tags1.take (if c = 1 then p1 + 1 else p1)).count tag +
              (sk.tags2.take (if c = 2 then p2 + 1 else p2)).count tag) =
              ((sk.tags0.take p0).count tag + (sk.tags1.take p1).count tag +
                (sk.tags2.take p2).count tag) := by
            simp only [tag, ↓reduceIte]
            omega
          exact hEq'
      rcases hC012 with rfl | rfl | rfl <;> (
        simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at hc htc
        simp only [↓reduceIte, show ¬((0 : Fin 3) = 1) by decide, show ¬((0 : Fin 3) = 2) by decide,
          show ¬((1 : Fin 3) = 0) by decide, show ¬((1 : Fin 3) = 2) by decide,
          show ¬((2 : Fin 3) = 0) by decide, show ¬((2 : Fin 3) = 1) by decide] at hEqCnt
        rw [count_take_succ_eq _ tag hc, htc] at hEqCnt
        simp at hEqCnt)
    by_cases hEn : kahnTagEnabled sk.tags0 sk.tags1 sk.tags2 p0 p1 p2 tag
    · exact hAt c₁ h1 ht1 hEn c₂ hne.symm h2 ht2
    · have hRem : p0 < sk.tags0.length ∨ p1 < sk.tags1.length ∨ p2 < sk.tags2.length := by
        rcases c₁ with ⟨_ | _ | _ | _, _⟩ <;>
          first | exact .inl h1 | exact .inr (.inl h1) | exact .inr (.inr h1) | omega
      have hStep : ∀ (c : Fin 3) (q0 q1 q2 : Nat),
          q0 = (if c = 0 then p0 + 1 else p0) → q1 = (if c = 1 then p1 + 1 else p1) →
          q2 = (if c = 2 then p2 + 1 else p2) →
          (hc : (match c.val with | 0 => p0 | 1 => p1 | _ => p2) <
            (match c.val with | 0 => sk.tags0 | 1 => sk.tags1 | _ => sk.tags2).length) →
          kahnTagEnabled sk.tags0 sk.tags1 sk.tags2 p0 p1 p2
            ((match c.val with | 0 => sk.tags0 | 1 => sk.tags1 | _ => sk.tags2)[
              match c.val with | 0 => p0 | 1 => p1 | _ => p2]'hc) →
          (sk.tags0.length - q0) + (sk.tags1.length - q1) + (sk.tags2.length - q2) = N - 1 →
          0 < N → sk.SInv q0 q1 q2 → False := fun c q0 q1 q2 hq0 hq1 hq2 hc hEc hN' hPos hS' => by
        subst hq0 hq1 hq2
        have hne1 : c₁ ≠ c := fun h => by
          subst h
          exact hEn (ht1 ▸ hEc)
        have hne2 : c₂ ≠ c := fun h => by
          subst h
          exact hEn (ht2 ▸ hEc)
        exact ih (N - 1) (by omega) _ _ _ hN' hS' c₁ c₂ hne
          (by rcases c with ⟨_ | _ | _ | _, _⟩ <;> rcases c₁ with ⟨_ | _ | _ | _, _⟩ <;>
            first | omega | exact absurd rfl hne1 | exact ⟨h1, ht1⟩)
          (by rcases c with ⟨_ | _ | _ | _, _⟩ <;> rcases c₂ with ⟨_ | _ | _ | _, _⟩ <;>
            first | omega | exact absurd rfl hne2 | exact ⟨h2, ht2⟩)
      rcases hProg hS hRem with ⟨hp0, hE0⟩ | ⟨hp1, hE1⟩ | ⟨hp2, hE2⟩
      · exact hStep 0 (p0 + 1) p1 p2 rfl rfl rfl hp0 hE0 (by omega) (by omega)
          (sk.hStep0 p0 p1 p2 hS hp0 hE0)
      · exact hStep 1 p0 (p1 + 1) p2 rfl rfl rfl hp1 hE1 (by omega) (by omega)
          (sk.hStep1 p0 p1 p2 hS hp1 hE1)
      · exact hStep 2 p0 p1 (p2 + 1) rfl rfl rfl hp2 hE2 (by omega) (by omega)
          (sk.hStep2 p0 p1 p2 hS hp2 hE2)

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
    exact ⟨fun _ ⟨_, _, hw⟩ =>
      by
        rw [hnp] at hw
        dsimp only at hw
        rw [hdec, hd] at hw
        exact hw.elim,
      fun f ⟨_, _, _, hr⟩ => by
        change (match bioDecode _ _ with
          | some d => (bioFifoRdMask d).getLsbD f.val = true
          | none => False) at hr
        rw [hdec, hd] at hr
        exact hr.elim⟩
  | some d =>
    simp only [hd, Bool.and_eq_true] at hchk
    refine ⟨fun f ⟨_, _, hw⟩ => ?_, fun f ⟨_, _, _, hr⟩ => ?_⟩
    · rw [hnp] at hw
      dsimp only at hw
      rw [hdec, hd] at hw
      cases hrd : d.rd with
      | none => simp [hrd] at hw
      | some _ =>
        have hwr := hchk.1
        simp only [hrd] at hw hwr
        rw [hw] at hwr
        exact beq_iff_eq.mp hwr
    · change (match bioDecode _ _ with
        | some d => (bioFifoRdMask d).getLsbD f.val = true
        | none => False) at hr
      rw [hdec, hd] at hr
      have hrm := hchk.2
      simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hrm
      rcases f with ⟨_ | _ | _ | _ | _, _⟩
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
    exact ⟨fun ⟨_, _, hw⟩ =>
      by
        rw [hnp] at hw
        dsimp only at hw
        rw [hdec, hd] at hw
        exact hw.elim,
      fun ⟨_, _, hw⟩ => by
        rw [hnp] at hw
        dsimp only at hw
        rw [hdec, hd] at hw
        exact hw.elim⟩
  | some d =>
    simp only [hd, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hmeta
    exact ⟨fun ⟨_, _, hw⟩ => by
        rw [hnp] at hw
        dsimp only at hw
        rw [hdec, hd] at hw
        exact hmeta.1.2.resolve_left (fun h => h hw),
      fun ⟨_, _, hw⟩ => by
        rw [hnp] at hw
        dsimp only at hw
        rw [hdec, hd] at hw
        exact hmeta.2.resolve_left (fun h => h hw)⟩

private theorem count_take_le (ts : List CommTag) (x : CommTag) (m : Nat) :
    (ts.take m).count x ≤ ts.count x := by
  have h := congrArg (List.count x) (List.take_append_drop m ts)
  rw [List.count_append] at h
  omega

private theorem c2NlCnt_push2_zero_of_lt {k2 : Nat} (hk : k2 < 12784) :
    c2NlCnt (.push 2) k2 = 0 := by
  have hS : c2NlStart.count (.push 2) = 0 := by decide
  have hL1 : (c2NlLadderRound 1).count (.push 2) = 0 := by decide
  have hL2 : (c2NlLadderRound 2).count (.push 2) = 0 := by decide
  have hF : c2NlFswSgInit.count (.push 2) = 0 := by decide
  have hT0 : ∀ (xs : List CommTag) (m : Nat), xs.count (.push 2) = 0 → (xs.take m).count (.push 2) =
    0 :=
    fun xs m hz => by
      have := count_take_le xs (.push 2) m
      omega
  unfold c2NlCnt
  split
  · exact hT0 _ _ hS
  · rw [hS, Nat.zero_add]
    split
    · dsimp only
      simp only [Nat.zero_add]
      split
      · exact hT0 _ _ (by
          unfold ladderEvFin3
          split
          exact hL1
          exact hL2)
      · rfl
    · simp only [Nat.zero_add, ite_eq_left (by omega : k2 ≤ 12784)]
      exact hT0 _ _ hF

private theorem x25519_no_evSet_0_and_2 {p0 p1 p2 : Nat}
    (hS : x25519StaticKahn3.SInv p0 p1 p2)
    (hp0 : p0 < c0RefAll.length) (hp2 : p2 < c2RefAll.length)
    (h0 : (c0RefAll[p0]'hp0).1 = 0x0b70#32)
    (h2 : (c2RefAll[p2]'hp2).1 = 0x0c12#32) : False := by
  have hTag0 : c0Tags[p0]'(by simpa [c0Tags] using hp0) = .setEv 0 := by
    simpa [c0Tags] using c0RefAll_0b70_is_setEv0 _ (List.getElem_mem hp0) h0
  have hNl := hS.2.2.2
  have hSetEq := x25519StaticKahn3_hSetEv0 p0 p1 p2 hS 0 0 (by simpa [c0Tags] using hp0) hTag0
  have hno0 : c0Tags.count (.clrEv 0) = 0 := by
    rw [count_eq_nonLoc c0Tags (by decide), nonLoc_c0Tags, ← List.take_length (l := c0NlAll),
      c0NlAll_len, c0NlAll_take_count _ 15497 (Nat.le_refl _)]
    decide
  have hno1 : c1Tags.count (.clrEv 0) = 0 := by
    rw [count_eq_nonLoc c1Tags (by decide), nonLoc_c1Tags, ← List.take_length (l := c1NlAll),
      c1NlAll_len, c1NlAll_take_count _ 22932 (Nat.le_refl _)]
    decide
  have hno2 : c2Tags.count (.clrEv 0) = 0 := by
    rw [count_eq_nonLoc c2Tags (by decide), nonLoc_c2Tags, ← List.take_length (l := c2NlAll),
      c2NlAll_len, c2NlAll_take_count _ 12888 (Nat.le_refl _)]
    decide
  have hClr0 : countClrEv c0Tags 0 p0 = 0 ∧ countClrEv c1Tags 0 p1 = 0 ∧ countClrEv c2Tags 0 p2 =
    0 :=
    ⟨by
       have := count_take_le c0Tags (.clrEv 0) p0
       unfold countClrEv
       omega,
     by
       have := count_take_le c1Tags (.clrEv 0) p1
       unfold countClrEv
       omega,
     by
       have := count_take_le c2Tags (.clrEv 0) p2
       unfold countClrEv
       omega⟩
  have hk0Set0 : c0NlCnt (.setEv 0) (nonLocBefore c0Tags p0) = 0 := by
    rw [← c0NlAll_take_count (.setEv 0) _ hNl.1, ← nonLoc_c0Tags,
      ← count_take_eq_nonLoc c0Tags (by decide) p0]
    unfold countSetEv at hSetEq
    rw [hClr0.1, hClr0.2.1, hClr0.2.2] at hSetEq
    omega
  have hk0Lt : nonLocBefore c0Tags p0 < 17 := Classical.byContradiction fun hge => by
    have hSA : c0NlStageA.count (.setEv 0) = 1 := by decide
    have hpos : 0 < c0NlCnt (.setEv 0) (nonLocBefore c0Tags p0) := by
      unfold c0NlCnt
      split
      · rw [show nonLocBefore c0Tags p0 = 17 by omega, show c0NlStageA.take 17 =
          c0NlStageA by decide, hSA]
        omega
      · rw [hSA]
        omega
    omega
  have hk1Zero : nonLocBefore c1Tags p1 = 0 := by
    have := hNl.2.2.2.2.2.1
    omega
  have hk2Lt : nonLocBefore c2Tags p2 < 12784 := by
    have := hNl.2.2.2.2.2.2.2.1
    omega
  have hc0P2 : c0NlCnt (.push 2) (nonLocBefore c0Tags p0) = 0 := by
    unfold c0NlCnt
    rw [ite_eq_left (by omega)]
    have hSA : c0NlStageA.count (.push 2) = 0 := by decide
    have := count_take_le c0NlStageA (.push 2) (nonLocBefore c0Tags p0)
    omega
  have hc1P2 : c1NlCnt (.push 2) 0 = 0 := by decide
  have hc2P2 := c2NlCnt_push2_zero_of_lt hk2Lt
  have hFb2 := (hNl.2.2.2.1 2).1
  simp only [nlTotPop, nlTotPush, nlPop, nlPush, Fin.val_zero, Fin.val_one, Fin.val_two,
    hk1Zero, hc0P2, hc1P2, hc2P2, x25519InitFifoLen] at hFb2
  have hk2Zero : nonLocBefore c2Tags p2 = 0 := Classical.byContradiction fun hne => by
    have hpos : 0 < c2NlCnt (.pop 2) (nonLocBefore c2Tags p2) := by
      have hS1 : (c2NlStart.take 1).count (.pop 2) = 1 := by decide
      have hS8 : c2NlStart.count (.pop 2) = 8 := by decide
      unfold c2NlCnt
      split
      · have h := congrArg (List.count (.pop 2))
          (List.take_append_drop 1 (c2NlStart.take (nonLocBefore c2Tags p2)))
        rw [List.count_append, List.take_take, Nat.min_eq_left (by omega), hS1] at h
        omega
      · rw [hS8]
        omega
    omega
  have hp2Lt : p2 < c2RefStart.length := Classical.byContradiction fun hge => by
    have hmono := nonLocBefore_mono c2Tags (show c2RefStart.length ≤ p2 by omega)
    have hT : c2Tags.take c2RefStart.length = c2RefStart.map (fun e => evToTag e.2) := by
      unfold c2Tags c2RefAll
      simp only [List.map_append, List.append_assoc, List.take_append_of_le_length, List.length_map,
        Nat.le_refl]
      rw [← List.length_map (f := fun e : W32 × CommEvent => evToTag e.2), List.take_length]
    have hS8 : 0 < nonLocBefore c2Tags c2RefStart.length := by
      unfold nonLocBefore
      rw [hT]
      decide
    omega
  have hMemS : c2RefAll[p2]'hp2 ∈ c2RefStart := by
    rw [show c2RefAll[p2]'hp2 = c2RefStart[p2]'hp2Lt by
      unfold c2RefAll
      simp only [List.append_assoc]
      exact List.getElem_append_left hp2Lt]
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
  have hC0Info : ∀ (_ : CoreWritesEvSet 0 s ∨ CoreWritesEvClr 0 s ∨ (∃ f, CoreWritesFifo 0 f s) ∨
    (∃ f, CoreReadsFifo 0 f s)),
      ∃ hp : p0 < x25519KahnRun3.sk.tags0.length,
        (s.cores.get 0).pendingWb = none ∧ (s.cores.get 0).pc =
          x25519KahnRun3.sk.pcs0[p0]'(x25519KahnRun3.sk.hLen0 ▸ hp) := fun hAny => by
    by_cases hp : p0 < x25519KahnRun3.sk.tags0.length
    · have hSpec := (core0At_stepSpec x25519KahnRun3_lastPc hm.2.2.2.2.1 hBnd.1).2 hp 0#30
      rw [← hIso.1 0 (by decide)] at hSpec
      obtain ⟨hpc, _, _, _, _, hSt, _⟩ := hSpec
      exact ⟨hp, hSt.2.2.2.1, hpc⟩
    · have htr := ((core0At_stepSpec x25519KahnRun3_lastPc hm.2.2.2.2.1 hBnd.1).1 (by omega)).1
      rw [← hIso.1 0 (by decide)] at htr
      rcases hAny with h1 | h1 | ⟨_, h1⟩ | ⟨_, h1⟩ <;> exact absurd h1.2.1 (by simp [htr])
  have hWInfo : ∀ {ci : CoreImg} {cid : CoreId} {cid3 : Fin 3} {pcs : List W32}
      {tags : List CommTag} {preLen : Nat} {parkPc : W32} {pw : Nat} (hc3 : cid ≠ 3)
      (hLen : pcs.length = tags.length), pw ≤ tags.length →
      WorkerAt x25519KahnRun3 ci cid cid3 pcs tags preLen parkPc inp bio0 clk0 pw
        ((isolate012 s).cores.get cid) ((isolate012 s).shared.imems.get cid) →
      ((s.cores.get cid).pendingWb = none → (s.cores.get cid).pc = parkPc →
        ¬ CoreWritesEvSet cid s ∧ ¬ CoreWritesEvClr cid s ∧
        ∀ f, ¬ CoreWritesFifo cid f s ∧ ¬ CoreReadsFifo cid f s) →
      (CoreWritesEvSet cid s ∨ CoreWritesEvClr cid s ∨ (∃ f, CoreWritesFifo cid f s) ∨
        (∃ f, CoreReadsFifo cid f s)) →
      ∃ hp : pw < tags.length,
        (s.cores.get cid).pendingWb = none ∧ (s.cores.get cid).pc = pcs[pw]'(hLen ▸ hp) :=
    fun {ci cid cid3 pcs tags preLen parkPc pw} hc3 hLen hLe hW hParkNo hAny => by
      by_cases hp : pw < tags.length
      · have hSpec := (workerAt_stepSpec hLen hW).2 hp clk1
        rw [← hIso.1 cid hc3] at hSpec
        obtain ⟨hpc, _, _, _, _, hSt, _⟩ := hSpec
        exact ⟨hp, hSt.2.2.2.1, hpc⟩
      · have hPk := (workerAt_stepSpec hLen hW).1 (by omega)
        rw [← hIso.1 cid hc3] at hPk
        have hNo := hParkNo hPk.1.2.1 hPk.2
        rcases hAny with h | h | ⟨f, h⟩ | ⟨f, h⟩
        · exact absurd h hNo.1
        · exact absurd h hNo.2.1
        · exact absurd h (hNo.2.2 f).1
        · exact absurd h (hNo.2.2 f).2
  have hC1Info := hWInfo (by decide) x25519KahnRun3.sk.hLen1 hBnd.2.1 hm.2.2.2.2.2.1
    (c1Park_no_ev_fifo hL1)
  have hC2Info := hWInfo (by decide) x25519KahnRun3.sk.hLen2 hBnd.2.2 hm.2.2.2.2.2.2.1
    (c2Park_no_ev_fifo hL2)
  have hNoSet1 : ¬ CoreWritesEvSet 1 s := fun hw => by
    obtain ⟨_, hnp, hpc⟩ := hC1Info (.inl hw)
    cases ((evMeta_of_decode hL1 hnp (hpc ▸ c1Pcs_elem_ok _)).1 hw).1
  have hNoClr1 : ¬ CoreWritesEvClr 1 s := fun hw => by
    obtain ⟨_, hnp, hpc⟩ := hC1Info (.inr (.inl hw))
    cases (evMeta_of_decode hL1 hnp (hpc ▸ c1Pcs_elem_ok _)).2 hw
  have hNoClr2 : ¬ CoreWritesEvClr 2 s := fun hw => by
    obtain ⟨_, hnp, hpc⟩ := hC2Info (.inr (.inl hw))
    cases (evMeta_of_decode hL2 hnp (hpc ▸ c2Pcs_elem_ok _)).2 hw
  have hSStatic : x25519StaticKahn3.SInv p0 p1 p2 := by rwa [← x25519KahnRun3_sk_eq]
  have hGetEq : ∀ {α : Type} {a b : List α} (_ : a =
    b) {i : Nat} (ha : i < a.length) (hb : i < b.length), a[i]'ha = b[i]'hb :=
    fun hab _ _ _ => by
      subst hab
      rfl
  have hNoSet02 : ¬ (CoreWritesEvSet 0 s ∧ CoreWritesEvSet 2 s) := fun ⟨hw0, hw2⟩ => by
    obtain ⟨hp0, hnp0, hpc0⟩ := hC0Info (.inl hw0)
    obtain ⟨hp2, hnp2, hpc2⟩ := hC2Info (.inl hw2)
    have hpc0Eq : (s.cores.get 0).pc = 0x0b70#32 :=
      BitVec.eq_of_toNat_eq ((evMeta_of_decode hL0 hnp0 (hpc0 ▸ c0Pcs_elem_ok _)).1 hw0).2
    have hpc2Eq : (s.cores.get 2).pc = 0x0c12#32 :=
      BitVec.eq_of_toNat_eq ((evMeta_of_decode hL2 hnp2 (hpc2 ▸ c2Pcs_elem_ok _)).1 hw2).2
    have hp0' : p0 < c0RefAll.length := by simpa [x25519KahnRun3_sk_eq, x25519StaticKahn3,
      c0Tags] using hp0
    have hp2' : p2 < c2RefAll.length := by simpa [x25519KahnRun3_sk_eq, x25519StaticKahn3,
      c2Tags] using hp2
    have h0Ref : (c0RefAll[p0]'hp0').1 = 0x0b70#32 := by
      have h1 : x25519KahnRun3.sk.pcs0[p0]'(x25519KahnRun3.sk.hLen0 ▸ hp0) =
        (c0RefAll[p0]'hp0').1 := by
        simpa [x25519StaticKahn3,
          c0Pcs] using hGetEq (congrArg StaticKahn3.pcs0 x25519KahnRun3_sk_eq)
            (x25519KahnRun3.sk.hLen0 ▸ hp0) (by simpa [x25519StaticKahn3, c0Pcs] using hp0')
      rw [← h1, ← hpc0, hpc0Eq]
    have h2Ref : (c2RefAll[p2]'hp2').1 = 0x0c12#32 := by
      have h1 : x25519KahnRun3.sk.pcs2[p2]'(x25519KahnRun3.sk.hLen2 ▸ hp2) =
        (c2RefAll[p2]'hp2').1 := by
        simpa [x25519StaticKahn3,
          c2Pcs] using hGetEq (congrArg StaticKahn3.pcs2 x25519KahnRun3_sk_eq)
            (x25519KahnRun3.sk.hLen2 ▸ hp2) (by simpa [x25519StaticKahn3, c2Pcs] using hp2')
      rw [← h1, ← hpc2, hpc2Eq]
    exact x25519_no_evSet_0_and_2 hSStatic hp0' hp2' h0Ref h2Ref
  have hFin3 : ∀ (cid : CoreId), cid ≠ 3 → cid.val < 3 := fun cid hc3 => by
    have : cid.val ≠ 3 := fun hv => hc3 (Fin.ext hv)
    have := cid.isLt
    omega
  have hCoreCases : ∀ c : CoreId, c ≠ 3 → c = 0 ∨ c = 1 ∨ c = 2 := fun c hc => by
    rcases c with ⟨_ | _ | _ | _ | _, _⟩ <;> first | exact absurd rfl hc | omega | simp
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
    have hAnyOf : ∀ {c : CoreId}, (if isPush then CoreWritesFifo c f s else CoreReadsFifo c f s) →
        CoreWritesEvSet c s ∨ CoreWritesEvClr c s ∨ (∃ f, CoreWritesFifo c f s) ∨
          (∃ f, CoreReadsFifo c f s) :=
      fun h => by cases isPush with | false => exact .inr (.inr (.inr ⟨f, h⟩)) | true =>
        exact .inr (.inr (.inl ⟨f, h⟩))
    have hCoreTag : ∀ {ci : CoreImg} {cid : CoreId} {aS aC : Bool} {evPc p : Nat}
        {tagsK tagsS : List CommTag} {pcsK : List W32} {ref : List (W32 × CommEvent)}
        (hLen : pcsK.length = tagsK.length),
        ci.Loaded (s.shared.imems.get cid) →
        tagsK = tagsS → tagsS = ref.map (fun e => evToTag e.2) →
        pcsK = ref.map Prod.fst →
        (∀ hp : p < pcsK.length, checkPcMemAndEv ci aS aC evPc (pcsK[p]'hp) = true) →
        (∀ e ∈ ref, checkPcTagFifo ci e.1 (evToTag e.2) = true) →
        (∃ hp : p < tagsK.length,
          (s.cores.get cid).pendingWb = none ∧ (s.cores.get cid).pc = pcsK[p]'(hLen ▸ hp)) →
        (if isPush then CoreWritesFifo cid f s else CoreReadsFifo cid f s) →
        ∃ hpS : p < tagsS.length, tagsS[p]'hpS = if isPush then .push f else .pop f := by
      intro ci cid aS aC evPc p tagsK tagsS pcsK ref hLen hLd hTk hTs hPcs hPcOk hTagOk hInf hFR'
      obtain ⟨hp, hnp, hpc⟩ := hInf
      have hin := (Bool.and_eq_true _ _ |>.mp (hpc ▸ hPcOk _)).1
      have hpS : p < tagsS.length := hTk ▸ hp
      have hp' : p < ref.length := by simpa [hTs] using hpS
      have hpcE : (s.cores.get cid).pc = (ref[p]'hp').1 := by
        rw [hpc]
        exact (hGetEq hPcs (hLen ▸ hp) (by simpa using hp')).trans (List.getElem_map ..)
      have hRes := fifoTag_of_decode (t := tagsS[p]'hpS) hLd hin hnp (by
        rw [hpcE, show tagsS[p]'hpS = evToTag (ref[p]'hp').2 by simp [hTs]]
        exact hTagOk _ (List.getElem_mem hp'))
      cases isPush with
      | false => exact ⟨hpS, hRes.2 f hFR'⟩
      | true => exact ⟨hpS, hRes.1 f hFR'⟩
    rcases hCoreCases cid hc3 with rfl | rfl | rfl
    · exact hCoreTag x25519KahnRun3.sk.hLen0 hL0
        (congrArg StaticKahn3.tags0 x25519KahnRun3_sk_eq) rfl
        (congrArg StaticKahn3.pcs0 x25519KahnRun3_sk_eq) c0Pcs_elem_ok c0RefAll_fifo_tag_ok
        (hC0Info (hAnyOf hFR)) hFR
    · exact hCoreTag x25519KahnRun3.sk.hLen1 hL1
        (congrArg StaticKahn3.tags1 x25519KahnRun3_sk_eq) rfl
        (congrArg StaticKahn3.pcs1 x25519KahnRun3_sk_eq) c1Pcs_elem_ok c1RefAll_fifo_tag_ok
        (hC1Info (hAnyOf hFR)) hFR
    · exact hCoreTag x25519KahnRun3.sk.hLen2 hL2
        (congrArg StaticKahn3.tags2 x25519KahnRun3_sk_eq) rfl
        (congrArg StaticKahn3.pcs2 x25519KahnRun3_sk_eq) c2Pcs_elem_ok c2RefAll_fifo_tag_ok
        (hC2Info (hAnyOf hFR)) hFR
  have hFifoUnique : ∀ (f : FifoId) (isPush : Bool) (c₁ c₂ : CoreId) (h1 : c₁ ≠ 3) (h2 : c₂ ≠ 3),
      (if isPush then CoreWritesFifo c₁ f s else CoreReadsFifo c₁ f s) →
      (if isPush then CoreWritesFifo c₂ f s else CoreReadsFifo c₂ f s) → c₁ = c₂ :=
    fun f isPush c₁ c₂ h1 h2 hw1 hw2 => Classical.byContradiction fun hne =>
      staticKahn3_no_two_push_pop x25519StaticKahn3
        (fun hSi hRem => x25519StaticKahn3_kahn_progress hSi hRem) f isPush _ p0 p1 p2 rfl hSStatic
        ⟨c₁.val, hFin3 c₁ h1⟩ ⟨c₂.val, hFin3 c₂ h2⟩
        (fun h => hne (Fin.ext (congrArg (Fin.val (n := 3)) h)))
        (hFifoTag c₁ h1 f isPush hw1) (hFifoTag c₂ h2 f isPush hw2)
  refine ⟨⟨fun c₁ c₂ h1 h2 hw1 hw2 => by
      rcases hCoreCases c₁ h1 with rfl | rfl | rfl <;> rcases hCoreCases c₂ h2 with rfl | rfl | rfl
      all_goals first | rfl | exact absurd hw1 hNoSet1 | exact absurd hw2 hNoSet1 |
        exact (hNoSet02 ⟨hw1, hw2⟩).elim | exact (hNoSet02 ⟨hw2, hw1⟩).elim,
    fun c₁ c₂ h1 h2 hw1 hw2 => by
      rcases hCoreCases c₁ h1 with rfl | rfl | rfl <;> rcases hCoreCases c₂ h2 with rfl | rfl | rfl
      all_goals first | rfl | exact absurd hw1 hNoClr1 | exact absurd hw2 hNoClr1 |
        exact absurd hw1 hNoClr2 | exact absurd hw2 hNoClr2⟩,
    fun f => ⟨fun c₁ c₂ h1 h2 => hFifoUnique f true c₁ c₂ h1 h2, fun c₁ c₂ h1 h2 =>
      hFifoUnique f false c₁ c₂ h1 h2⟩⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.BaoWeb3Plus1
