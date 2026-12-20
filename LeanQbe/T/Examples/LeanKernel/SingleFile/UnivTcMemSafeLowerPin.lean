/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcMemSafeLowerPin

open LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T hiding VEnv
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDecOom
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpCore (LkHeapTcWf LkDecNonFreeAt)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
  hiding LkHeapNoDanglingH LkLiveObjAtH LiveFootprint liveExprIn_heap_some
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase hiding LkHeapMpzWf
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBase
open scoped LeanQbe.T.FC

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcMemSafeLowerPin leaked arch imports: {arch.toList}"

/-! ## 1. Exact-RC `H0 ⊆_heap H'` Preservation Across `lk_dec` -/

private theorem lkInDeg_congr_f {H1 H2 : LkHeapMap} :
    ∀ (xs : List (BitVec 64)) (p : BitVec 64),
      (∀ q ∈ xs, ∀ o1, H1 q = some o1 → ∃ o2, H2 q = some o2 ∧ o1.pay = o2.pay) →
      (∀ q ∈ xs, H1 q = none → H2 q = none) →
      lkInDeg H1 xs p = lkInDeg H2 xs p
  | [], _, _, _ => rfl
  | q :: qs, p, h1, h2 => by
    dsimp only [lkInDeg]
    rw [lkInDeg_congr_f qs p (fun x hx => h1 x (List.mem_cons_of_mem _ hx))
      (fun x hx => h2 x (List.mem_cons_of_mem _ hx))]
    cases hq1 : H1 q with
    | none => rw [h2 q List.mem_cons_self hq1]
    | some o1 =>
      obtain ⟨o2, hq2, hpe⟩ := h1 q List.mem_cons_self o1 hq1
      rw [hq2]; dsimp only; rw [hpe]

private theorem lkInDeg_le_of_sub_f {H0 H : LkHeapMap} (hle : H0 ⊆_heap H) :
    ∀ (xs ys : List (BitVec 64)) (p : BitVec 64),
      xs.Nodup → ys.Nodup →
      (∀ x ∈ xs, ∃ o, H0 x = some o) → (∀ x ∈ xs, x ∈ ys) →
      lkInDeg H0 xs p ≤ lkInDeg H ys p := by
  intro xs; induction xs with
  | nil => intro _ _ _ _ _ _; exact Nat.zero_le _
  | cons a rest ih =>
    intro ys p hndX hndY hdom hsub
    rw [List.nodup_cons] at hndX
    obtain ⟨oa, hoa⟩ := hdom a List.mem_cons_self
    obtain ⟨oa', hoa', hpa, _⟩ := hle a oa trivial hoa
    have haMem : a ∈ ys := hsub a List.mem_cons_self
    have hsplit : lkInDeg H ys p = oa'.pay.children.count p + lkInDeg H (ys.erase a) p := by
      clear ih hndX hdom hsub hoa hpa
      induction ys with
      | nil => cases haMem
      | cons y yt ihy =>
        rw [List.nodup_cons] at hndY
        by_cases hya : y = a
        · subst hya; simp only [List.erase_cons_head, lkInDeg, hoa']
        · have hmem' : a ∈ yt := (List.mem_cons.mp haMem).resolve_left (Ne.symm hya)
          rw [List.erase_cons_tail (by simp [hya])]
          dsimp only [lkInDeg]; rw [ihy hndY.2 hmem']; omega
    have hih := ih (ys.erase a) p hndX.2 (List.Nodup.erase a hndY)
      (fun x hx => hdom x (List.mem_cons_of_mem _ hx))
      (fun x hx => (List.mem_erase_of_ne (fun (heq : x = a) => hndX.1 (heq ▸ hx))).mpr
        (hsub x (List.mem_cons_of_mem _ hx)))
    dsimp only [lkInDeg]; rw [hoa, hsplit]; dsimp only; rw [hpa]; omega

private theorem lkInDeg_erase_eq_f {H : LkHeapMap} {c : BitVec 64} {ec : LkHeapObj}
    (hc : H c = some ec) (p : BitVec 64) {xs : List (BitVec 64)}
    (hnd : xs.Nodup) (hmem : c ∈ xs) :
    lkInDeg H xs p = ec.pay.children.count p + lkInDeg (H.erase c) (xs.erase c) p := by
  induction xs with
  | nil => cases hmem
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    by_cases hac : a = c
    · subst hac; simp only [List.erase_cons_head, lkInDeg, hc]
      have hcg := lkInDeg_congr_f (H1 := H) (H2 := H.erase a) rest p
        (fun q hq o1 h1 =>
          ⟨o1, by simp [LkHeapMap.erase, show q ≠ a from fun h => hnd.1 (h ▸ hq), h1], rfl⟩)
        (fun q hq h1 => by simp [LkHeapMap.erase, show q ≠ a from fun h => hnd.1 (h ▸ hq), h1])
      omega
    · have hcm : c ∈ rest := (List.mem_cons.mp hmem).resolve_left (Ne.symm hac)
      rw [List.erase_cons_tail (by simp [hac])]
      dsimp only [lkInDeg]; rw [LkHeapMap.erase, ite_eq_right hac, ih hnd.2 hcm]; omega

private def lkQChildCnt_f (Hq : LkHeapMap) : List (BitVec 64) → BitVec 64 → Nat
  | [], _ => 0
  | q :: qs, p =>
    (match Hq q with | some o => o.pay.children.count p | none => 0) + lkQChildCnt_f Hq qs p

private theorem lkQChildCnt_congr_f {Hq1 Hq2 : LkHeapMap} :
    ∀ (Q : List (BitVec 64)) (p : BitVec 64),
      (∀ q ∈ Q, Hq1 q = Hq2 q) → lkQChildCnt_f Hq1 Q p = lkQChildCnt_f Hq2 Q p
  | [], _, _ => rfl
  | q :: qs, p, heq => by
    dsimp only [lkQChildCnt_f]
    rw [heq q List.mem_cons_self,
      lkQChildCnt_congr_f qs p fun x hx => heq x (List.mem_cons_of_mem _ hx)]

private theorem lkQChildCnt_append_f (Hq : LkHeapMap) :
    ∀ (Q1 Q2 : List (BitVec 64)) (p : BitVec 64),
      lkQChildCnt_f Hq (Q1 ++ Q2) p = lkQChildCnt_f Hq Q1 p + lkQChildCnt_f Hq Q2 p
  | [], _, _ => by simp [lkQChildCnt_f]
  | _ :: qs, Q2, p => by
    simp only [List.cons_append, lkQChildCnt_f, lkQChildCnt_append_f Hq qs]; omega

public section

/-- Strong pin witness on `H0`: EVERY live object (including sticky objects!) satisfies
`0 < lkInDeg H0 addrs0 p + R_pin1 p`, so `H0 ⊆_heap H` alone (ZERO sticky preservation!) blocks
any `lk_dec` of extra refs from freeing ANY object in `H0`! -/
@[expose] def LkStrongPinBase (H0 : LkHeapMap) (R_pin1 : BitVec 64 → Nat) : Prop :=
  ∃ addrs0, addrs0.Nodup ∧ (∀ q, (∃ o, H0 q = some o) ↔ q ∈ addrs0) ∧
    ∀ p o0, H0 p = some o0 → 0 < lkInDeg H0 addrs0 p + R_pin1 p

end

private theorem lkHeapLe_erase_none_f {H0 H : LkHeapMap} {addrs : List (BitVec 64)}
    {R_pin1 R_cur : BitVec 64 → Nat} {c : BitVec 64} {ec : LkHeapObj}
    (hPin : LkStrongPinBase H0 R_pin1) (hle : H0 ⊆_heap H)
    (hacc : LkRcAcc H addrs R_cur) (hHc : H c = some ec)
    (hlast : lkRcIsLastRef ec.hdr.rc = true) (hRgt : R_pin1 c < R_cur c) : H0 c = none := by
  cases h0 : H0 c with
  | none => rfl
  | some o0 =>
    exfalso; obtain ⟨addrs0, hnd0, hdom0, hpos0⟩ := hPin
    have hpos := hpos0 c o0 h0
    rcases hacc.2.2 c ec hHc with hsk | ⟨hb, _, hub⟩
    · rw [hsk] at hlast; exact absurd hlast (by decide)
    · have hdeg := lkInDeg_le_of_sub_f hle addrs0 addrs c hnd0 hacc.1
        (fun x hx => (hdom0 x).mpr hx)
        (fun x hx => let ⟨ox, hox⟩ := (hdom0 x).mpr hx
          let ⟨ox', hox', _⟩ := hle x ox trivial hox; (hacc.2.1 x).mp ⟨ox', hox'⟩)
      unfold lkRcIsLastRef at hlast; simp only [Bool.or_eq_true, beq_iff_eq] at hlast
      rcases hlast with h1 | hmt
      · rw [h1] at hb; change _ ≤ 1 at hb; omega
      · rw [hmt] at hub; exact absurd hub (by decide)

private theorem lkHeapLe_erase_of_none_f {H0 H : LkHeapMap} {c : BitVec 64}
    (hle : H0 ⊆_heap H) (hnone : H0 c = none) : H0 ⊆_heap H.erase c := fun p o0 _ h0 => by
  have hne : p ≠ c := fun h => by rw [h, hnone] at h0; cases h0
  obtain ⟨o, ho, hr⟩ := hle p o0 trivial h0
  exact ⟨o, by simp [LkHeapMap.erase, hne, ho], hr⟩

private def HeapLeDropInv_f (H0 : LkHeapMap) (R : BitVec 64 → Nat) (H Hq : LkHeapMap)
    (addrs Q rem : List (BitVec 64)) : Prop :=
  H0 ⊆_heap H ∧ Q.Nodup ∧ (∀ q, (∃ o, Hq q = some o) ↔ q ∈ Q) ∧
  (∀ p, H p = none ∨ Hq p = none) ∧
  LkRcAcc H addrs (fun p => R p + rem.count p + lkQChildCnt_f Hq Q p)

private theorem heapLeDropInv_child_f {H0 H Hq : LkHeapMap} {R_pin1 R : BitVec 64 → Nat}
    {addrs Q cs : List (BitVec 64)} {c : BitVec 64}
    {P : LkHeapMap → List (BitVec 64) → LkHeapMap → Prop}
    (hPin : LkStrongPinBase H0 R_pin1) (hRge : ∀ q, R_pin1 q ≤ R q)
    (hinv : HeapLeDropInv_f H0 R H Hq addrs Q (c :: cs))
    (hstep : LkDecChildOomPost H Hq LkPersistMap.empty Q c P) :
    LkDecChildOomPost H Hq LkPersistMap.empty Q c fun H1 Q1 Hq1 =>
      P H1 Q1 Hq1 ∧ ∃ addrs1, HeapLeDropInv_f H0 R H1 Hq1 addrs1 Q1 cs := by
  obtain ⟨hle0, hqnd, hdomQ, hdisj, hacc⟩ := hinv
  unfold LkDecChildOomPost at hstep ⊢
  by_cases hskip : c = 0#64 ∨ isTaggedScalar c = true
  · rw [ite_eq_left hskip] at hstep ⊢
    exact ⟨hstep, addrs, hle0, hqnd, hdomQ, hdisj,
      lkRcAcc_weaken_R (fun p => by simp only [List.count_cons]; split <;> omega) hacc⟩
  · rw [ite_eq_right hskip] at hstep ⊢; dsimp only [LkPersistMap.empty] at hstep ⊢
    cases hHc : H c with
    | none => rw [hHc] at hstep; exact False.elim hstep
    | some ec =>
      rw [hHc] at hstep; dsimp only at hstep ⊢
      by_cases hlast : lkRcIsLastRef ec.hdr.rc = true
      · rw [ite_eq_left hlast] at hstep ⊢; rcases hstep with ⟨hp1, hp2⟩; constructor
        · have hcNotQ : c ∉ Q := fun hm =>
            let ⟨oq, hoq⟩ := (hdomQ c).mpr hm
            (hdisj c).elim (fun hn => by rw [hHc] at hn; cases hn)
              (fun hn => by rw [hoq] at hn; cases hn)
          refine ⟨hp1, addrs.erase c, ?_, ?_, ?_, ?_, ?_⟩
          · have hRgt : R_pin1 c < R c + (c :: cs).count c + lkQChildCnt_f Hq Q c := by
              have := hRge c; simp only [List.count_cons, beq_self_eq_true, ↓reduceIte]; omega
            exact lkHeapLe_erase_of_none_f hle0
              (lkHeapLe_erase_none_f hPin hle0 hacc hHc hlast hRgt)
          · rw [List.nodup_append]; exact ⟨hqnd, List.Pairwise.cons (fun _ h => by cases h) .nil,
              fun x hx y hy heq => by simp at hy; subst hy; subst heq; exact hcNotQ hx⟩
          · intro q; by_cases hqc : q = c
            · subst hqc; simp [LkHeapMap.insert]
            · simp only [LkHeapMap.insert, hqc, ↓reduceIte, List.mem_append, List.mem_singleton,
                or_false]; exact hdomQ q
          · intro p; by_cases hpc : p = c
            · subst hpc; exact Or.inl (by simp [LkHeapMap.erase])
            · simp only [LkHeapMap.erase, LkHeapMap.insert, hpc, ↓reduceIte]; exact hdisj p
          · have hcMem : c ∈ addrs := (hacc.2.1 c).mp ⟨ec, hHc⟩
            refine ⟨List.Nodup.erase c hacc.1, fun p => ?_, fun p o ho => ?_⟩
            · by_cases hpc : p = c
              · subst hpc; exact ⟨fun ⟨_, h⟩ => by simp [LkHeapMap.erase] at h,
                  fun hm => absurd hm (List.Nodup.not_mem_erase hacc.1)⟩
              · simp only [LkHeapMap.erase, hpc, ↓reduceIte, List.mem_erase_of_ne hpc]
                exact hacc.2.1 p
            · have hpc : p ≠ c := fun h => by subst h; simp [LkHeapMap.erase] at ho
              simp only [LkHeapMap.erase, hpc, ↓reduceIte] at ho
              have hindEq := lkInDeg_erase_eq_f hHc p hacc.1 hcMem
              have hqEq : lkQChildCnt_f (Hq.insert c ec) (Q ++ [c]) p =
                  lkQChildCnt_f Hq Q p + ec.pay.children.count p := by
                rw [lkQChildCnt_append_f]
                have h1 := lkQChildCnt_congr_f (Hq1 := Hq.insert c ec) (Hq2 := Hq) Q p
                  fun q hq => by simp [LkHeapMap.insert, show q ≠ c from fun h => hcNotQ (h ▸ hq)]
                rw [h1]; dsimp only [lkQChildCnt_f]; simp [LkHeapMap.insert]
              rcases hacc.2.2 p o ho with hsk | ⟨hb, hpos, hub⟩
              · exact Or.inl hsk
              · right; dsimp only at hb ⊢; rw [hqEq]
                have hcntC : (c :: cs).count p = cs.count p := by
                  rw [List.count_cons, beq_false_of_ne (Ne.symm hpc)]; simp
                rw [hcntC] at hb; omega
        · let ecF : LkHeapObj := { ec with hdr := { ec.hdr with rc := lkRcStuckSt } }
          let H1 : LkHeapMap := H.insert c ecF
          have hdomF : ∀ p, (∃ x, H1 p = some x) ↔ (∃ x, H p = some x) := fun p => by
            by_cases hpc : p = c
            · subst hpc; simp [H1, LkHeapMap.insert, hHc]
            · simp [H1, LkHeapMap.insert, hpc]
          have hdegF : ∀ p, lkInDeg H1 addrs p = lkInDeg H addrs p := fun p =>
            lkInDeg_congr_f addrs p
              (fun q _ o1 h1 => by
                by_cases hqc : q = c
                · subst hqc; simp only [H1, LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at h1
                  subst h1; exact ⟨ec, hHc, rfl⟩
                · simp only [H1, LkHeapMap.insert, hqc, ↓reduceIte] at h1; exact ⟨o1, h1, rfl⟩)
              (fun q _ h1 => by
                by_cases hqc : q = c
                · subst hqc; simp [H1, LkHeapMap.insert] at h1
                · simp only [H1, LkHeapMap.insert, hqc, ↓reduceIte] at h1; exact h1)
          refine ⟨hp2, addrs, (fun p o0 _ h0 => ?_), hqnd, hdomQ,
            fun p => (hdisj p).imp (fun hn => by
              cases h1 : H1 p with
              | none => exact h1
              | some x => obtain ⟨y, hy⟩ := (hdomF p).mp ⟨x, h1⟩; rw [hn] at hy; cases hy) id,
            ⟨hacc.1, fun p => (hdomF p).trans (hacc.2.1 p), fun p o ho => ?_⟩⟩
          · obtain ⟨o, ho, h1, h2, h3, h4⟩ := hle0 p o0 trivial h0
            by_cases hpc : p = c
            · subst hpc; have heq : ec = o := Option.some.inj (hHc.symm.trans ho)
              subst heq
              exact ⟨ecF, by simp only [LkHeapMap.insert, ↓reduceIte]; rfl, h1, h2, h3, h4⟩
            · exact ⟨o, by simp [LkHeapMap.insert, hpc, ho], h1, h2, h3, h4⟩
          · by_cases hpc : p = c
            · subst hpc; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at ho
              subst ho; exact Or.inl rfl
            · simp only [LkHeapMap.insert, hpc, ↓reduceIte] at ho; rw [hdegF p]
              have hcntC : (c :: cs).count p = cs.count p := by
                rw [List.count_cons, beq_false_of_ne (Ne.symm hpc)]; simp
              rcases hacc.2.2 p o ho with hsk | ⟨hb, hpos, hub⟩
              · exact Or.inl hsk
              · right; dsimp only at hb ⊢; rw [hcntC] at hb; exact ⟨hb, hpos, hub⟩
      · have hnf : lkRcIsLastRef ec.hdr.rc = false := Bool.eq_false_iff.mpr hlast
        rw [ite_eq_right hlast] at hstep ⊢
        have hdecAcc := lkRcAcc_dec_shared
          (R := fun p => R p + cs.count p + lkQChildCnt_f Hq Q p)
          (by have hEq : rcAdd1 (fun p => R p + cs.count p + lkQChildCnt_f Hq Q p) c =
                  (fun p => R p + (c :: cs).count p + lkQChildCnt_f Hq Q p) := by
                funext p; unfold rcAdd1; rw [List.count_cons]; by_cases hpc : p = c
                · subst hpc; simp; omega
                · rw [beq_false_of_ne (Ne.symm hpc), ite_eq_right hpc]; simp
              rwa [hEq]) hHc hnf
        refine ⟨hstep, addrs, hle0.trans (lkHeapLe_of_decSharedAt H c), hqnd, hdomQ, fun p =>
          (hdisj p).imp (fun hn => by
            cases hd : (H.decSharedAt c) p with
            | none => rfl
            | some x => obtain ⟨y, hy⟩ := (hacc.2.1 p).mpr ((hdecAcc.2.1 p).mp ⟨x, hd⟩)
                        rw [hn] at hy; cases hy) id, hdecAcc⟩

private theorem heapLeDropInv_children_f {H0 : LkHeapMap} {R_pin1 R : BitVec 64 → Nat}
    (hPin : LkStrongPinBase H0 R_pin1) (hRge : ∀ q, R_pin1 q ≤ R q) :
    ∀ {cs : List (BitVec 64)} {H Hq : LkHeapMap} {addrs Q : List (BitVec 64)}
      {P : LkHeapMap → List (BitVec 64) → LkHeapMap → Prop},
      HeapLeDropInv_f H0 R H Hq addrs Q cs →
      LkDecChildrenOomPost LkPersistMap.empty H Q Hq cs P →
      LkDecChildrenOomPost LkPersistMap.empty H Q Hq cs fun H1 Q1 Hq1 =>
        P H1 Q1 Hq1 ∧ ∃ addrs1, HeapLeDropInv_f H0 R H1 Hq1 addrs1 Q1 []
  | [], _, _, addrs, _, _, hinv, hstep => ⟨hstep, addrs, hinv⟩
  | _ :: _, _, _, _, _, _, hinv, hstep =>
    lkDecChildOomPost_mono (heapLeDropInv_child_f hPin hRge hinv hstep) fun _ _ _ ⟨hp, _, hi⟩ =>
      heapLeDropInv_children_f hPin hRge hi hp

private theorem lkWorklistDropOomSafe_conj_heapLe_f {H0 : LkHeapMap} {R_pin1 R : BitVec 64 → Nat}
    {PostH : LkHeapMap → Prop} (hPin : LkStrongPinBase H0 R_pin1) (hRge : ∀ q, R_pin1 q ≤ R q) :
    ∀ {k : Nat} {cur : BitVec 64} {oc : LkHeapObj} {H Hq : LkHeapMap} {addrs Q : List (BitVec 64)},
      HeapLeDropInv_f H0 R H Hq addrs Q oc.pay.children →
      LkWorklistDropOomSafe LkPersistMap.empty PostH k cur oc H Q Hq →
      LkWorklistDropOomSafe LkPersistMap.empty (fun H' => PostH H' ∧ H0 ⊆_heap H')
        k cur oc H Q Hq
  | 0, _, _, _, _, _, _, hinv, hdrop =>
    lkDecChildrenOomPost_mono (heapLeDropInv_children_f hPin hRge hinv hdrop)
      fun _ _ _ ⟨⟨hq, hhq, hP⟩, _, hinv1⟩ => ⟨hq, hhq, hP, hinv1.1⟩
  | _ + 1, _, _, _, _, _, _, hinv, hdrop =>
    lkDecChildrenOomPost_mono (heapLeDropInv_children_f hPin hRge hinv hdrop)
      fun H1 Q1 Hq1 ⟨hbr, addrs1, hinv1⟩ => by
      rcases hbr with ⟨hq, hhq, hP⟩ | ⟨Q1', nxt, onxt, hQ1eq, hqnxt, hnext⟩
      · exact Or.inl ⟨hq, hhq, hP, hinv1.1⟩
      · refine Or.inr ⟨Q1', nxt, onxt, hQ1eq, hqnxt, ?_⟩
        obtain ⟨hle1, hqnd1, hdomQ1, hdisj1, hacc1⟩ := hinv1
        subst hQ1eq
        have hqndSplit : Q1'.Nodup ∧ nxt ∉ Q1' := by
          rw [List.nodup_append] at hqnd1
          exact ⟨hqnd1.1, fun hm => hqnd1.2.2 nxt hm nxt List.mem_cons_self rfl⟩
        have hqPopEq : ∀ p, lkQChildCnt_f Hq1 (Q1' ++ [nxt]) p =
            onxt.pay.children.count p + lkQChildCnt_f (Hq1.erase nxt) Q1' p := fun p => by
          rw [lkQChildCnt_append_f]
          have h1 := lkQChildCnt_congr_f (Hq1 := Hq1) (Hq2 := Hq1.erase nxt) Q1' p fun q hq => by
            simp [LkHeapMap.erase, show q ≠ nxt from fun h => hqndSplit.2 (h ▸ hq)]
          rw [h1]; dsimp only [lkQChildCnt_f]; rw [hqnxt]; dsimp only; omega
        have hinvNext : HeapLeDropInv_f H0 R H1 (Hq1.erase nxt) addrs1 Q1' onxt.pay.children := by
          refine ⟨hle1, hqndSplit.1, fun q => ?_, fun p => ?_,
            ⟨hacc1.1, hacc1.2.1, fun p o ho => ?_⟩⟩
          · by_cases hqn : q = nxt
            · subst hqn; exact ⟨fun ⟨_, h⟩ => by simp [LkHeapMap.erase] at h,
                fun hm => absurd hm hqndSplit.2⟩
            · simp only [LkHeapMap.erase, hqn, ↓reduceIte]
              have h0 := hdomQ1 q
              simp only [List.mem_append, List.mem_singleton, hqn, or_false] at h0; exact h0
          · by_cases hpn : p = nxt
            · subst hpn; exact Or.inr (by simp [LkHeapMap.erase])
            · simp only [LkHeapMap.erase, hpn, ↓reduceIte]; exact hdisj1 p
          · rcases hacc1.2.2 p o ho with hsk | ⟨hb, hpos, hub⟩
            · exact Or.inl hsk
            · right; simp only [List.count_nil, Nat.add_zero] at hb; rw [hqPopEq p] at hb
              dsimp only at hb ⊢; omega
        exact lkWorklistDropOomSafe_conj_heapLe_f hPin hRge hinvNext hnext

public section

theorem lkAlgRc_strongPin_init {M : Nat} {H0 : LkHeapMap} {R0 : BitVec 64 → Nat}
    (hSt : LkAlgRcState M H0 R0) :
    ∃ R_pin1 : BitVec 64 → Nat,
      (∀ p, R0 p ≤ R_pin1 p) ∧ LkStrongPinBase H0 R_pin1 ∧ LkAlgRcState M H0 R_pin1 := by
  rcases hSt with ⟨hwf, hnd, htc, hmpz, hmpzB, hcs, ⟨addrs0, hacc0⟩, hRlive⟩
  let R_pin1 : BitVec 64 → Nat := fun p =>
    R0 p + match H0 p with
      | none => 0
      | some o0 => if o0.hdr.rc = lkRcStuckSt then 1
                   else o0.hdr.rc.toNat - (lkInDeg H0 addrs0 p + R0 p)
  have hacc1 : LkRcAcc H0 addrs0 R_pin1 := ⟨hacc0.1, hacc0.2.1, fun p o0 h0 => by
    rcases hacc0.2.2 p o0 h0 with hsk | ⟨hb, hpos, hub⟩
    · exact Or.inl hsk
    · right; dsimp only [R_pin1]; rw [h0]; dsimp only
      rw [ite_eq_right (fun h => by rw [h] at hub; revert hub; decide)]; omega⟩
  have hpos1 : ∀ p o0, H0 p = some o0 → 0 < lkInDeg H0 addrs0 p + R_pin1 p := fun p o0 h0 => by
    dsimp only [R_pin1]; rw [h0]; dsimp only
    rcases hacc0.2.2 p o0 h0 with hsk | ⟨hb, hpos, hub⟩
    · rw [ite_eq_left hsk]; omega
    · rw [ite_eq_right (fun h => by rw [h] at hub; revert hub; decide)]; omega
  have hRlive1 : ∀ p, rcSupp R_pin1 p → LkLiveObjAtH H0 p := fun p hp => by
    unfold rcSupp at hp; dsimp only [R_pin1] at hp
    cases h0 : H0 p with
    | none => rw [h0] at hp; exact hRlive p (by unfold rcSupp; omega)
    | some o0 => exact Or.inr (Or.inr ⟨o0, h0⟩)
  exact ⟨R_pin1, fun p => Nat.le_add_right _ _, ⟨addrs0, hacc0.1, hacc0.2.1, hpos1⟩,
    ⟨hwf, hnd, htc, hmpz, hmpzB, hcs, ⟨addrs0, hacc1⟩, hRlive1⟩⟩

theorem heapReach_of_heapLe_l {H0 H1 : LkHeapMap} {R : BitVec 64 → Prop}
    (hle : H0 ⊆_heap H1) : ∀ {p}, HeapReach H0 R p → HeapReach H1 R p := by
  intro p hp
  induction hp with
  | root h => exact TwoZoneReach.root h
  | step _ hstep ih =>
    rcases hstep with ⟨t, objs, sc, hc, hmem⟩ | ⟨elems, harr, hmem⟩
    · exact TwoZoneReach.step ih (Or.inl ⟨t, objs, sc,
        lkTwoZoneCtor_monoOn hle.to_lkHeapMonoOn trivial hc, hmem⟩)
    · rcases harr with ⟨h0, hns, ⟨o, cap, ho, ht, hpay⟩ | ⟨_, _, _, hp', _⟩⟩
      · obtain ⟨o', ho', hpe, hte, _⟩ := hle _ o trivial ho
        exact TwoZoneReach.step ih
          (Or.inr ⟨elems, ⟨h0, hns, Or.inl ⟨o', cap, ho', by rw [hte]; exact ht, hpe.trans hpay⟩⟩,
            hmem⟩)
      · cases hp'

theorem lkAlgRc_dec_strongPin {M : Nat} {rt o : BitVec 64} {H0 H : LkHeapMap}
    {R_pin1 R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i32]} {X : XPost}
    (hFr : LkExtFramed ext F)
    (hPin : LkStrongPinBase H0 R_pin1) (hLe0 : H0 ⊆_heap H) (hRge : ∀ q, R_pin1 q ≤ R q)
    (hSt : LkAlgRcState M H (rcAdd1 R o))
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m', H0 ⊆_heap H' → LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      LkAlgRcState M H' R →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (r, ()) m') :
    lkDecExtCoreSpec (rt, o, ()) m Q X := by
  rcases hSt with ⟨hwf, hnd, htc, hmpz, hmpzB, hcs, hrc, hRlive⟩
  have hR0live : ∀ p, rcSupp R p → LkLiveObjAtH H p := fun p hp =>
    hRlive p (rcSupp_sub_add1 R o p hp)
  by_cases hskip : o = 0#64 ∨ isTaggedScalar o = true
  · have hnf : LkDecNonFreeAt H o := hskip.elim Or.inl (Or.inr ∘ Or.inl)
    have hEq : H.decSharedAt o = H := by
      unfold LkHeapMap.decSharedAt; cases ho : H o with
      | none => rfl
      | some eo =>
        rcases hskip with rfl | hsc
        · exact False.elim ((hwf 0#64 eo ho).1 rfl)
        · rw [(hwf o eo ho).2] at hsc; cases hsc
    refine lkTwoZoneExt_dec_nonfree_step hFr hm hnf fun m' hm' => ?_
    rw [hEq] at hm'
    exact hQ 0#32 H m' hLe0 (LkHeapLeOn.refl _ H)
      ⟨hwf, hnd, htc, hmpz, hmpzB, hcs, lkRcInv_weaken_R (rc_le_add1 R o) hrc, hR0live⟩ hm'
  · have hoLive : LkLiveObjAtH H o := hRlive o (rcAdd1_self_pos R o)
    obtain ⟨eo, heo⟩ : ∃ eo, H o = some eo := by
      rcases hoLive with rfl | hsc | h
      · exact absurd (Or.inl rfl) hskip
      · exact absurd (Or.inr hsc) hskip
      · exact h
    obtain ⟨addrs, hacc⟩ := hrc
    by_cases hlast : lkRcIsLastRef eo.hdr.rc = true
    · have hdrop0 := lkRcAcc_drop_oom_safe hwf hnd hacc heo hlast
      have hoNone0 : H0 o = none := lkHeapLe_erase_none_f hPin hLe0 hacc heo hlast
        (by have := hRge o; unfold rcAdd1; rw [ite_eq_left rfl]; omega)
      have hoMem : o ∈ addrs := (hacc.2.1 o).mp ⟨eo, heo⟩
      have hpinInv0 : HeapLeDropInv_f H0 R (H.erase o) LkHeapMap.empty (addrs.erase o) []
          eo.pay.children := by
        refine ⟨lkHeapLe_erase_of_none_f hLe0 hoNone0, List.nodup_nil,
          fun q => ⟨(fun ⟨_, h⟩ => by cases h), (fun hm => by cases hm)⟩, fun _ => Or.inr rfl,
          ⟨List.Nodup.erase o hacc.1, fun p => ?_, fun p op hp => ?_⟩⟩
        · by_cases hpo : p = o
          · subst hpo; exact ⟨fun ⟨_, h⟩ => by simp [LkHeapMap.erase] at h,
              fun hm => absurd hm (List.Nodup.not_mem_erase hacc.1)⟩
          · simp only [LkHeapMap.erase, hpo, ↓reduceIte, List.mem_erase_of_ne hpo]; exact hacc.2.1 p
        · have hpo : p ≠ o := fun h => by subst h; simp [LkHeapMap.erase] at hp
          simp only [LkHeapMap.erase, hpo, ↓reduceIte] at hp
          have hindEq := lkInDeg_erase_eq_f heo p hacc.1 hoMem
          rcases hacc.2.2 p op hp with hsk | ⟨hb, hpos, hub⟩
          · exact Or.inl hsk
          · right; unfold rcAdd1 at hb; rw [ite_eq_right hpo, Nat.add_zero] at hb
            dsimp only [lkQChildCnt_f]; omega
      have hdrop := lkWorklistDropOomSafe_conj_heapLe_f hPin hRge hpinInv0 hdrop0
      refine lkTwoZoneExt_dec_free_step hFr hm heo hlast hdrop fun H' m' ⟨hPost, hLe'⟩ hm' => ?_
      obtain ⟨hwf', hnd', hrc', hsub', hleR⟩ := hPost
      have hRlive' : ∀ p, rcSupp R p → LkLiveObjAtH H' p := fun p hp =>
        (hR0live p hp).elim Or.inl fun h1 => h1.elim (Or.inr ∘ Or.inl) fun ⟨oq, hoq⟩ =>
          let ⟨oq', hoq', _⟩ := hleR p oq (TwoZoneReach.root hp) hoq; Or.inr (Or.inr ⟨oq', hoq'⟩)
      have htc' : LkHeapTcWf M H' :=
        ⟨fun p o' a s d ls c hp' hpay =>
            let ⟨o0, ho0, hpe, _⟩ := hsub' p o' hp'; htc.1 p o0 a s d ls c ho0 (hpe ▸ hpay),
         hnd', fun p e he =>
           htc.2.2 p e (liveExprIn_mono_on (fun q o1 _ hq1 =>
             let ⟨o0, ho0, hpe, hte, hoe, hce, _⟩ := hsub' q o1 hq1
             ⟨o0, ho0, hpe.symm, hte.symm, hoe.symm, hce.symm⟩)
            (fun _ _ _ _ => trivial) trivial he)⟩
      have hmpz' : LkHeapMpzWf H' := fun p o' a s d ls c hp' hpay =>
        let ⟨o0, ho0, hpe, _⟩ := hsub' p o' hp'; hmpz p o0 a s d ls c ho0 (hpe ▸ hpay)
      have hmpzB' : LkHeapMpzBoundWf H' := fun p o' a s d ls c hp' hpay =>
        let ⟨o0, ho0, hpe, _⟩ := hsub' p o' hp'; hmpzB p o0 a s d ls c ho0 (hpe ▸ hpay)
      have hcs' : ∀ p o', H' p = some o' → LkObjCsSzWf o' := fun p o' hp' objs sc hpay => by
        obtain ⟨o0, ho0, hpe, _, _, hcse, hcape⟩ := hsub' p o' hp'
        rw [hcse, hcape]; exact hcs p o0 ho0 objs sc (hpe ▸ hpay)
      exact hQ 1#32 H' m' hLe' hleR ⟨hwf', hnd', htc', hmpz', hmpzB', hcs', hrc', hRlive'⟩ hm'
    · have hnf : lkRcIsLastRef eo.hdr.rc = false := Bool.eq_false_iff.mpr hlast
      have hle := lkHeapLe_of_decSharedAt H o
      have hup : ∀ q, LkLiveObjAtH H q → LkLiveObjAtH (H.decSharedAt o) q := fun q hq =>
        hq.elim Or.inl fun h1 => h1.elim (Or.inr ∘ Or.inl) fun ⟨oq, hoq⟩ =>
          let ⟨oq', hoq', _⟩ := hle q oq trivial hoq; Or.inr (Or.inr ⟨oq', hoq'⟩)
      have hdecF : ∀ ox : LkHeapObj,
          (lkDecRc1 ox.hdr).tag = ox.hdr.tag ∧ (lkDecRc1 ox.hdr).other = ox.hdr.other ∧
          (lkDecRc1 ox.hdr).csSz = ox.hdr.csSz := fun ox => by
        unfold lkDecRc1
        split
        · exact ⟨rfl, rfl, rfl⟩
        · split <;> exact ⟨rfl, rfl, rfl⟩
      have hleBack : H.decSharedAt o ⊆_heap H := fun q o' _ hq => by
        unfold LkHeapMap.decSharedAt at hq; cases ho0 : H o with
        | none => rw [ho0] at hq; exact ⟨o', hq, rfl, rfl, rfl, rfl⟩
        | some ox =>
          rw [ho0] at hq; by_cases hqo : q = o
          · subst hqo; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq
            subst hq; obtain ⟨ht, ho1, hc⟩ := hdecF ox
            exact ⟨ox, ho0, rfl, ht.symm, ho1.symm, hc.symm⟩
          · simp only [LkHeapMap.insert, hqo, ↓reduceIte] at hq; exact ⟨o', hq, rfl, rfl, rfl, rfl⟩
      have hwf' : LkHeapWf (H.decSharedAt o) := fun q o' hq =>
        let ⟨o0, ho0, _⟩ := hleBack q o' trivial hq; hwf q o0 ho0
      have hnd' : LkHeapNoDanglingH (H.decSharedAt o) := fun q o' hq c hc =>
        let ⟨o0, ho0, hpe, _⟩ := hleBack q o' trivial hq; hup c (hnd q o0 ho0 c (hpe ▸ hc))
      have hmpz' : LkHeapMpzWf (H.decSharedAt o) := fun q o' a s d ls c hq hpay =>
        let ⟨o0, ho0, hpe, _⟩ := hleBack q o' trivial hq; hmpz q o0 a s d ls c ho0 (hpe ▸ hpay)
      have hmpzB' : LkHeapMpzBoundWf (H.decSharedAt o) := fun q o' a s d ls c hq hpay =>
        let ⟨o0, ho0, hpe, _⟩ := hleBack q o' trivial hq; hmpzB q o0 a s d ls c ho0 (hpe ▸ hpay)
      have htc' : LkHeapTcWf M (H.decSharedAt o) :=
        ⟨hmpzB', hnd', fun q e he =>
          htc.2.2 q e (liveExprIn_mono_on hleBack (fun _ _ _ _ => trivial) trivial he)⟩
      have hcs' : ∀ q o', (H.decSharedAt o) q = some o' → LkObjCsSzWf o' := fun q o' hq => by
        unfold LkHeapMap.decSharedAt at hq; rw [heo] at hq
        by_cases hqo : q = o
        · subst hqo; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq
          subst hq; intro objs sc hpay
          rw [(hdecF eo).2.2]; exact hcs q eo heo objs sc hpay
        · simp only [LkHeapMap.insert, hqo, ↓reduceIte] at hq; exact hcs q o' hq
      refine lkTwoZoneExt_dec_nonfree_step hFr hm (Or.inr (Or.inr ⟨eo, heo, hnf⟩)) fun m' hm' => ?_
      exact hQ 0#32 (H.decSharedAt o) m' (hLe0.trans hle) hle.to_on
        ⟨hwf', hnd', htc', hmpz', hmpzB', hcs',
          ⟨addrs, lkRcAcc_dec_shared hacc heo hnf⟩, fun q hq => hup q (hR0live q hq)⟩ hm'


end

#assert_std3 LkStrongPinBase
#assert_std3 lkAlgRc_strongPin_init
#assert_std3 heapReach_of_heapLe_l
#assert_std3 lkAlgRc_dec_strongPin

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcMemSafeLowerPin
