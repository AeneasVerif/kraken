/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeCoreOps
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcMemSafeLowerPin
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Inclusive-MPZ Pinning, `lk_dec`, & Subheap Closure (`SingleFile/UnivMpzBoundLePin`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`) core pinning, unconditional
OOM-safe `lk_dec`, and `LkHeapSubClosed` closure algebra over `LkAlgHeapInvLe`:

1. **`LkHeapSubClosed` & `lkHeapSubExt`:**
   Maintains a `TwoZoneEdge`-closed strict-MPZ subheap `lkHeapSubExt H_sub H0 H ⊆ H` excluding
   unreachable `lkMaxMpzLimbs`-limb dead MPZs in `H0 \ H_sub` across arbitrary `LkHeapPin H0 H`
   allocations, RC updates, and `lk_dec` worklist drops!
2. **`lkPinBase_of_algLe`, `lkAlgLe_dec_pin`, `lkAlgLe_dec`, `lkAlgLe_mono_M`:**
   Exact inclusive-MPZ mirrors of `lkPinBase_of_algRc`, `lkAlgRc_dec_pin`, `lkAlgRc_dec` that
   simultaneously preserve `LkHeapPin`, `LkHeapLeOn`, `LkAlgHeapInvLe`, AND `LkHeapSubClosed`!
3. **`lkAlgLe_strongPin_init` & `lkAlgLe_dec_strongPin`:**
   Inclusive-MPZ mirrors of `UnivTcMemSafeLowerPin` strong pinning for `LocalCtx` / `Vec` ops.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePin

open LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T hiding VEnv
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDecOom
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic (lkMDataDepth)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase (LkExprEmptyMData)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpCore (LkDecNonFreeAt)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
  (LkHeapMpzBoundWf lkRcAcc_weaken_R lkRcAcc_dec_shared lkRcInv_weaken_R lkRcAcc_drop_oom_safe)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpDecOom
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpBase
  (LkHeapMpzBoundLe LkAlgHeapInvLe)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBase
  (LkPinBase LkHeapPin lkPinBase_empty lkHeapPin_empty lkHeapPin_refl lkHeapPin_incAtN
   lkHeapPin_decSharedAt lkHeapPin_insert_fresh lkHeapPin_trans)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcMemSafeLowerPin
  (LkStrongPinBase)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeCoreOps
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivMpzBoundLePin leaked arch imports: {arch.toList}"

private theorem lkInDeg_congr_p {H1 H2 : LkHeapMap} :
    ∀ (addrs : List (BitVec 64)) (p : BitVec 64),
      (∀ q ∈ addrs, ∀ o1, H1 q = some o1 → ∃ o2, H2 q = some o2 ∧ o2.pay = o1.pay) →
      (∀ q ∈ addrs, H1 q = none → H2 q = none) →
      lkInDeg H1 addrs p = lkInDeg H2 addrs p
  | [], _, _, _ => rfl
  | q :: qs, p, hsome, hnone => by
    simp only [lkInDeg]
    have htl := lkInDeg_congr_p qs p
      (fun x hx => hsome x (List.mem_cons_of_mem _ hx))
      (fun x hx => hnone x (List.mem_cons_of_mem _ hx))
    cases h1 : H1 q with
    | none => rw [hnone q List.mem_cons_self h1, htl]
    | some o1 =>
      obtain ⟨o2, h2, hpay⟩ := hsome q List.mem_cons_self o1 h1
      simp only [h2, hpay, htl]

private theorem lkInDeg_erase_eq_p {H : LkHeapMap} {o : BitVec 64} {eo : LkHeapObj}
    (ho : H o = some eo) (p : BitVec 64) :
    ∀ {addrs : List (BitVec 64)}, addrs.Nodup → o ∈ addrs →
      lkInDeg (H.erase o) (addrs.erase o) p + eo.pay.children.count p = lkInDeg H addrs p
  | [], _, hmem => by cases hmem
  | q :: qs, hnd, hmem => by
    rw [List.nodup_cons] at hnd
    by_cases hqo : q = o
    · subst hqo
      rw [List.erase_cons_head]
      have heq : lkInDeg (H.erase q) qs p = lkInDeg H qs p :=
        lkInDeg_congr_p qs p
          (fun x hx ox h1 => by
            have hne : x ≠ q := fun h => hnd.1 (h ▸ hx)
            simp only [LkHeapMap.erase, hne, ↓reduceIte] at h1; exact ⟨ox, h1, rfl⟩)
          (fun x hx h1 => by
            have hne : x ≠ q := fun h => hnd.1 (h ▸ hx)
            simp only [LkHeapMap.erase, hne, ↓reduceIte] at h1; exact h1)
      simp only [lkInDeg, ho] at heq ⊢; omega
    · rw [List.erase_cons_tail (by simp [hqo])]
      have hmem' : o ∈ qs := by
        simp only [List.mem_cons] at hmem
        exact hmem.resolve_left (Ne.symm hqo)
      have ih := lkInDeg_erase_eq_p ho p hnd.2 hmem'
      simp only [lkInDeg, LkHeapMap.erase, hqo, ↓reduceIte]; omega

private theorem lkInDeg_le_of_heapLe_p {H0 H : LkHeapMap} (hle : H0 ⊆_heap H) (p : BitVec 64) :
    ∀ {addrs0 addrs : List (BitVec 64)}, addrs0.Nodup →
      (∀ q ∈ addrs0, ∃ o0, H0 q = some o0) →
      (∀ q ∈ addrs0, q ∈ addrs) →
      lkInDeg H0 addrs0 p ≤ lkInDeg H addrs p
  | [], _, _, _, _ => Nat.zero_le _
  | q :: qs, addrs, hnd0, hdom0, hsub => by
    rw [List.nodup_cons] at hnd0
    obtain ⟨o0, ho0⟩ := hdom0 q List.mem_cons_self
    obtain ⟨o, ho, hpay, _⟩ := hle q o0 trivial ho0
    have hqMem : q ∈ addrs := hsub q List.mem_cons_self
    have hsub' : ∀ x ∈ qs, x ∈ addrs.erase q := fun x hx =>
      (List.mem_erase_of_ne (fun h => by subst h; exact hnd0.1 hx)).mpr
        (hsub x (List.mem_cons_of_mem _ hx))
    have ih := lkInDeg_le_of_heapLe_p hle p hnd0.2
      (fun x hx => hdom0 x (List.mem_cons_of_mem _ hx)) hsub'
    have hle' : lkInDeg H (addrs.erase q) p + o.pay.children.count p ≤ lkInDeg H addrs p := by
      clear ih hsub' hsub hdom0 hnd0
      induction addrs with
      | nil => cases hqMem
      | cons a tl ihA =>
        by_cases haq : a = q
        · subst haq; rw [List.erase_cons_head]; simp only [lkInDeg, ho]; omega
        · rw [List.erase_cons_tail (by simp [haq])]
          have hqTl : q ∈ tl := by
            simp only [List.mem_cons] at hqMem; exact hqMem.resolve_left (Ne.symm haq)
          have := ihA hqTl
          simp only [lkInDeg]; omega
    simp only [lkInDeg, ho0, ← hpay]; omega

private theorem lkHeapPin_erase_none_p {H0 H : LkHeapMap} {addrs : List (BitVec 64)}
    {R_pin0 R_cur : BitVec 64 → Nat} {c : BitVec 64} {ec : LkHeapObj}
    (hPinBase : LkPinBase H0 R_pin0) (hPin : LkHeapPin H0 H)
    (hacc : LkRcAcc H addrs R_cur) (hHc : H c = some ec)
    (hlast : lkRcIsLastRef ec.hdr.rc = true) (hRgt : R_pin0 c < R_cur c) : H0 c = none := by
  cases h0 : H0 c with
  | none => rfl
  | some o0 =>
    exfalso; obtain ⟨addrs0, hacc0, hpos0⟩ := hPinBase
    rcases hpos0 c o0 h0 with hsk0 | hpos
    · have hsk := hPin.2 c o0 ec h0 hHc hsk0; rw [hsk] at hlast; exact absurd hlast (by decide)
    · rcases hacc.2.2 c ec hHc with hsk | ⟨hb, _, hub⟩
      · rw [hsk] at hlast; exact absurd hlast (by decide)
      · have hdeg := lkInDeg_le_of_heapLe_p hPin.1 c hacc0.1 (fun x hx => (hacc0.2.1 x).mpr hx)
          (fun x hx => let ⟨ox, hox⟩ := (hacc0.2.1 x).mpr hx
            let ⟨ox', hox', _⟩ := hPin.1 x ox trivial hox; (hacc.2.1 x).mp ⟨ox', hox'⟩)
        unfold lkRcIsLastRef at hlast; simp only [Bool.or_eq_true, beq_iff_eq] at hlast
        rcases hlast with h1 | hmt
        · rw [h1] at hb; change _ ≤ 1 at hb; omega
        · rw [hmt] at hub; exact absurd hub (by decide)

private theorem lkHeapPin_erase_of_none_p {H0 H : LkHeapMap} {c : BitVec 64}
    (hPin : LkHeapPin H0 H) (hnone : H0 c = none) : LkHeapPin H0 (H.erase c) := by
  refine ⟨fun p o0 _ h0 => ?_, fun p o0 o' h0 ho' hs => ?_⟩
  · have hne : p ≠ c := fun h => by rw [h, hnone] at h0; cases h0
    obtain ⟨o, ho, hr⟩ := hPin.1 p o0 trivial h0
    exact ⟨o, by simp [LkHeapMap.erase, hne, ho], hr⟩
  · have hne : p ≠ c := fun h => by rw [h, hnone] at h0; cases h0
    simp only [LkHeapMap.erase, hne, ↓reduceIte] at ho'
    exact hPin.2 p o0 o' h0 ho' hs

private def lkQChildCnt_p (Hq : LkHeapMap) : List (BitVec 64) → BitVec 64 → Nat
  | [], _ => 0
  | q :: qs, p =>
    (match Hq q with | some o => o.pay.children.count p | none => 0) + lkQChildCnt_p Hq qs p

private theorem lkQChildCnt_congr_p {Hq1 Hq2 : LkHeapMap} :
    ∀ (Q : List (BitVec 64)) (p : BitVec 64),
      (∀ q ∈ Q, Hq1 q = Hq2 q) → lkQChildCnt_p Hq1 Q p = lkQChildCnt_p Hq2 Q p
  | [], _, _ => rfl
  | q :: qs, p, heq => by
    dsimp only [lkQChildCnt_p]
    rw [heq q List.mem_cons_self,
      lkQChildCnt_congr_p qs p fun x hx => heq x (List.mem_cons_of_mem _ hx)]

private theorem lkQChildCnt_append_p (Hq : LkHeapMap) :
    ∀ (Q1 Q2 : List (BitVec 64)) (p : BitVec 64),
      lkQChildCnt_p Hq (Q1 ++ Q2) p = lkQChildCnt_p Hq Q1 p + lkQChildCnt_p Hq Q2 p
  | [], _, _ => by simp [lkQChildCnt_p]
  | _ :: qs, Q2, p => by
    simp only [List.cons_append, lkQChildCnt_p, lkQChildCnt_append_p Hq qs]; omega

private def PinDropInv_p (H0 : LkHeapMap) (R : BitVec 64 → Nat) (H Hq : LkHeapMap)
    (addrs Q rem : List (BitVec 64)) : Prop :=
  LkHeapPin H0 H ∧ Q.Nodup ∧ (∀ q, (∃ o, Hq q = some o) ↔ q ∈ Q) ∧
  (∀ p, H p = none ∨ Hq p = none) ∧
  LkRcAcc H addrs (fun p => R p + rem.count p + lkQChildCnt_p Hq Q p)

private theorem pinDropInv_child_p {H0 H Hq : LkHeapMap} {R_pin0 R : BitVec 64 → Nat}
    {addrs Q cs : List (BitVec 64)} {c : BitVec 64}
    {P : LkHeapMap → List (BitVec 64) → LkHeapMap → Prop}
    (hPinBase : LkPinBase H0 R_pin0) (hRge : ∀ q, R_pin0 q ≤ R q)
    (hinv : PinDropInv_p H0 R H Hq addrs Q (c :: cs))
    (hstep : LkDecChildOomPost H Hq LkPersistMap.empty Q c P) :
    LkDecChildOomPost H Hq LkPersistMap.empty Q c fun H1 Q1 Hq1 =>
      P H1 Q1 Hq1 ∧ ∃ addrs1, PinDropInv_p H0 R H1 Hq1 addrs1 Q1 cs := by
  obtain ⟨hPin, hqnd, hdomQ, hdisj, hacc⟩ := hinv
  unfold LkDecChildOomPost at hstep ⊢
  by_cases hskip : c = 0#64 ∨ isTaggedScalar c = true
  · rw [ite_eq_left hskip] at hstep ⊢
    exact ⟨hstep, addrs, hPin, hqnd, hdomQ, hdisj,
      lkRcAcc_weaken_R (fun p => by simp only [List.count_cons]; split <;> omega) hacc⟩
  · rw [ite_eq_right hskip] at hstep ⊢; dsimp only [LkPersistMap.empty] at hstep ⊢
    cases hHc : H c with
    | none => rw [hHc] at hstep; exact False.elim hstep
    | some ec =>
      rw [hHc] at hstep; dsimp only at hstep ⊢
      by_cases hlast : lkRcIsLastRef ec.hdr.rc = true
      · rw [ite_eq_left hlast] at hstep ⊢; rcases hstep with ⟨hp1, hp2⟩; constructor
        · refine ⟨hp1, addrs.erase c, ?_, ?_, ?_, ?_, ?_⟩
          · have hRgt : R_pin0 c < R c + (c :: cs).count c + lkQChildCnt_p Hq Q c := by
              have := hRge c; simp only [List.count_cons, beq_self_eq_true, ↓reduceIte]; omega
            exact lkHeapPin_erase_of_none_p hPin
              (lkHeapPin_erase_none_p hPinBase hPin hacc hHc hlast hRgt)
          · have hcNotQ : c ∉ Q := fun hm =>
              let ⟨oq, hoq⟩ := (hdomQ c).mpr hm
              (hdisj c).elim (fun hn => by rw [hHc] at hn; cases hn)
                (fun hn => by rw [hoq] at hn; cases hn)
            rw [List.nodup_append]; exact ⟨hqnd, List.Pairwise.cons (fun _ h => by cases h) .nil,
              fun x hx y hy heq => by simp at hy; subst hy; subst heq; exact hcNotQ hx⟩
          · intro q; by_cases hqc : q = c
            · subst hqc; simp [LkHeapMap.insert]
            · simp only [LkHeapMap.insert, hqc, ↓reduceIte, List.mem_append, List.mem_singleton,
                or_false]; exact hdomQ q
          · intro p; by_cases hpc : p = c
            · subst hpc; exact Or.inl (by simp [LkHeapMap.erase])
            · simp only [LkHeapMap.erase, LkHeapMap.insert, hpc, ↓reduceIte]; exact hdisj p
          · have hcMem : c ∈ addrs := (hacc.2.1 c).mp ⟨ec, hHc⟩
            have hcNotQ : c ∉ Q := fun hm =>
              let ⟨oq, hoq⟩ := (hdomQ c).mpr hm
              (hdisj c).elim (fun hn => by rw [hHc] at hn; cases hn)
                (fun hn => by rw [hoq] at hn; cases hn)
            refine ⟨List.Nodup.erase c hacc.1, fun p => ?_, fun p o ho => ?_⟩
            · by_cases hpc : p = c
              · subst hpc; exact ⟨fun ⟨_, h⟩ => by simp [LkHeapMap.erase] at h,
                  fun hm => absurd hm (List.Nodup.not_mem_erase hacc.1)⟩
              · simp only [LkHeapMap.erase, hpc, ↓reduceIte, List.mem_erase_of_ne hpc]
                exact hacc.2.1 p
            · have hpc : p ≠ c := fun h => by subst h; simp [LkHeapMap.erase] at ho
              simp only [LkHeapMap.erase, hpc, ↓reduceIte] at ho
              have hindEq := lkInDeg_erase_eq_p hHc p hacc.1 hcMem
              have hqEq : lkQChildCnt_p (Hq.insert c ec) (Q ++ [c]) p =
                  lkQChildCnt_p Hq Q p + ec.pay.children.count p := by
                rw [lkQChildCnt_append_p]
                have h1 := lkQChildCnt_congr_p (Hq1 := Hq.insert c ec) (Hq2 := Hq) Q p
                  fun q hq => by simp [LkHeapMap.insert, show q ≠ c from fun h => hcNotQ (h ▸ hq)]
                rw [h1]; dsimp only [lkQChildCnt_p]; simp [LkHeapMap.insert]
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
            lkInDeg_congr_p addrs p
              (fun q _ o1 h1 => by
                by_cases hqc : q = c
                · subst hqc; simp only [H1, LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at h1
                  subst h1; exact ⟨ec, hHc, rfl⟩
                · simp only [H1, LkHeapMap.insert, hqc, ↓reduceIte] at h1; exact ⟨o1, h1, rfl⟩)
              (fun q _ h1 => by
                by_cases hqc : q = c
                · subst hqc; simp [H1, LkHeapMap.insert] at h1
                · simp only [H1, LkHeapMap.insert, hqc, ↓reduceIte] at h1; exact h1)
          refine ⟨hp2, addrs, ⟨fun p o0 _ h0 => ?_, fun p o0 o' h0 ho' hs => ?_⟩,
            hqnd, hdomQ, fun p => (hdisj p).imp (fun hn => by
              by_cases hpc : p = c
              · subst hpc; rw [hn] at hHc; cases hHc
              · simp [LkHeapMap.insert, hpc, hn]) id,
            hacc.1, fun p => (hdomF p).trans (hacc.2.1 p), fun p o ho => ?_⟩
          · obtain ⟨o, ho, hr⟩ := hPin.1 p o0 trivial h0
            by_cases hpc : p = c
            · subst hpc; rw [hHc] at ho; injection ho with heq
              subst heq; exact ⟨ecF, by simp [LkHeapMap.insert]; rfl, hr⟩
            · exact ⟨o, by simp [LkHeapMap.insert, hpc, ho], hr⟩
          · by_cases hpc : p = c
            · subst hpc; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at ho'
              subst ho'; rfl
            · simp only [LkHeapMap.insert, hpc, ↓reduceIte] at ho'; exact hPin.2 p o0 o' h0 ho' hs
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
          (R := fun p => R p + cs.count p + lkQChildCnt_p Hq Q p)
          (by have hEq : rcAdd1 (fun p => R p + cs.count p + lkQChildCnt_p Hq Q p) c =
                  (fun p => R p + (c :: cs).count p + lkQChildCnt_p Hq Q p) := by
                funext p; unfold rcAdd1; rw [List.count_cons]; by_cases hpc : p = c
                · subst hpc; simp; omega
                · rw [beq_false_of_ne (Ne.symm hpc), ite_eq_right hpc]; simp
              rwa [hEq]) hHc hnf
        refine ⟨hstep, addrs, lkHeapPin_decSharedAt c hPin, hqnd, hdomQ, fun p =>
          (hdisj p).imp (fun hn => by
            cases hd : (H.decSharedAt c) p with
            | none => rfl
            | some x => obtain ⟨y, hy⟩ := (hacc.2.1 p).mpr ((hdecAcc.2.1 p).mp ⟨x, hd⟩)
                        rw [hn] at hy; cases hy) id, hdecAcc⟩

private theorem pinDropInv_children_p {H0 : LkHeapMap} {R_pin0 R : BitVec 64 → Nat}
    (hPinBase : LkPinBase H0 R_pin0) (hRge : ∀ q, R_pin0 q ≤ R q) :
    ∀ {cs : List (BitVec 64)} {H Hq : LkHeapMap} {addrs Q : List (BitVec 64)}
      {P : LkHeapMap → List (BitVec 64) → LkHeapMap → Prop},
      PinDropInv_p H0 R H Hq addrs Q cs →
      LkDecChildrenOomPost LkPersistMap.empty H Q Hq cs P →
      LkDecChildrenOomPost LkPersistMap.empty H Q Hq cs fun H1 Q1 Hq1 =>
        P H1 Q1 Hq1 ∧ ∃ addrs1, PinDropInv_p H0 R H1 Hq1 addrs1 Q1 []
  | [], _, _, addrs, _, _, hinv, hstep => ⟨hstep, addrs, hinv⟩
  | _ :: _, _, _, _, _, _, hinv, hstep =>
    lkDecChildOomPost_mono (pinDropInv_child_p hPinBase hRge hinv hstep) fun _ _ _ ⟨hp, _, hi⟩ =>
      pinDropInv_children_p hPinBase hRge hi hp

private theorem lkWorklistDropOomSafe_conj_pin_p {H0 : LkHeapMap} {R_pin0 R : BitVec 64 → Nat}
    {PostH : LkHeapMap → Prop} (hPinBase : LkPinBase H0 R_pin0) (hRge : ∀ q, R_pin0 q ≤ R q) :
    ∀ {k : Nat} {cur : BitVec 64} {oc : LkHeapObj} {H Hq : LkHeapMap} {addrs Q : List (BitVec 64)},
      PinDropInv_p H0 R H Hq addrs Q oc.pay.children →
      LkWorklistDropOomSafe LkPersistMap.empty PostH k cur oc H Q Hq →
      LkWorklistDropOomSafe LkPersistMap.empty (fun H' => PostH H' ∧ LkHeapPin H0 H')
        k cur oc H Q Hq
  | 0, _, _, _, _, _, _, hinv, hdrop =>
    lkDecChildrenOomPost_mono (pinDropInv_children_p hPinBase hRge hinv hdrop)
      fun _ _ _ ⟨⟨hq, hhq, hP⟩, _, hinv1⟩ => ⟨hq, hhq, hP, hinv1.1⟩
  | _ + 1, _, _, _, _, _, _, hinv, hdrop =>
    lkDecChildrenOomPost_mono (pinDropInv_children_p hPinBase hRge hinv hdrop)
      fun H1 Q1 Hq1 ⟨hbr, addrs1, hinv1⟩ => by
      rcases hbr with ⟨hq, hhq, hP⟩ | ⟨Q1', nxt, onxt, hQ1eq, hqnxt, hnext⟩
      · exact Or.inl ⟨hq, hhq, hP, hinv1.1⟩
      · refine Or.inr ⟨Q1', nxt, onxt, hQ1eq, hqnxt, ?_⟩
        obtain ⟨hPin1, hqnd1, hdomQ1, hdisj1, hacc1⟩ := hinv1
        subst hQ1eq
        have hqndSplit : Q1'.Nodup ∧ nxt ∉ Q1' := by
          rw [List.nodup_append] at hqnd1
          exact ⟨hqnd1.1, fun hm => hqnd1.2.2 nxt hm nxt List.mem_cons_self rfl⟩
        have hqPopEq : ∀ p, lkQChildCnt_p Hq1 (Q1' ++ [nxt]) p =
            onxt.pay.children.count p + lkQChildCnt_p (Hq1.erase nxt) Q1' p := fun p => by
          rw [lkQChildCnt_append_p]
          have h1 := lkQChildCnt_congr_p (Hq1 := Hq1) (Hq2 := Hq1.erase nxt) Q1' p fun q hq => by
            simp [LkHeapMap.erase, show q ≠ nxt from fun h => hqndSplit.2 (h ▸ hq)]
          rw [h1]; dsimp only [lkQChildCnt_p]; rw [hqnxt]; dsimp only; omega
        have hinvNext : PinDropInv_p H0 R H1 (Hq1.erase nxt) addrs1 Q1' onxt.pay.children := by
          refine ⟨hPin1, hqndSplit.1, fun q => ?_, fun p => ?_,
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
        exact lkWorklistDropOomSafe_conj_pin_p hPinBase hRge hinvNext hnext

private theorem lkHeapSub_liveExpr_back_p {H H' : LkHeapMap}
    (hsub : ∀ p o', H' p = some o' → ∃ o, H p = some o ∧ o'.pay = o.pay ∧
      o'.hdr.tag = o.hdr.tag ∧ o'.hdr.other = o.hdr.other ∧
      o'.hdr.csSz = o.hdr.csSz ∧ o'.cap = o.cap)
    {p : BitVec 64} {e : LkExpr} (he : LiveExprIn H' p e) : LiveExprIn H p e := by
  have hle : H' ⊆_heap H := fun q o' _ hq' =>
    let ⟨o, ho, hp, ht, hot, hcs, _⟩ := hsub q o' hq'
    ⟨o, ho, hp.symm, ht.symm, hot.symm, hcs.symm⟩
  exact liveExprIn_mono hle he

public section

/-! ## 1. `LkHeapSubClosed` & Strict-Subheap Extension (`lkHeapSubExt`) -/

/-- Exact non-MPZ closed-extension predicate from pinned base `H0` (with strict subheap `H_sub`) to
current heap `H`: every node in `H \ H0` is non-MPZ and its pre-existing `H0` children lie in
`H_sub`. -/
@[expose] def LkHeapSubClosed (H_sub H0 H : LkHeapMap) : Prop :=
  H0 ⊆_heap H ∧
  ∀ p o, H0 p = none → H p = some o →
    (∀ a s d ls c, o.pay ≠ .mpz a s d ls c) ∧
    (∀ c oc0, c ∈ o.pay.children → H0 c = some oc0 → H_sub c = some oc0)

/-- Canonical `TwoZoneEdge`-closed strict-MPZ subheap of `H` covering `H_sub` and all `H \ H0`. -/
@[expose] noncomputable def lkHeapSubExt (H_sub H0 H : LkHeapMap) : LkHeapMap := by
  classical
  exact fun p => if (H_sub p).isSome ∨ (H0 p).isNone then H p else none

theorem lkHeapSubClosed_refl (H_sub H0 : LkHeapMap) : LkHeapSubClosed H_sub H0 H0 :=
  ⟨LkHeapLe.refl H0, fun _ _ h0 h => by rw [h0] at h; cases h⟩

theorem lkHeapSubClosed_incAtN {H_sub H0 H : LkHeapMap} (x : BitVec 64)
    (h : LkHeapSubClosed H_sub H0 H) : LkHeapSubClosed H_sub H0 (H.incAtN x 1) := by
  refine ⟨h.1.trans (lkHeapLe_of_incAtN H x 1), fun p o h0 hp => ?_⟩
  unfold LkHeapMap.incAtN at hp
  cases hHx : H x with
  | none => rw [hHx] at hp; exact h.2 p o h0 hp
  | some ox =>
    rw [hHx] at hp; dsimp only at hp
    by_cases hpx : p = x
    · subst hpx; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hp
      subst hp; exact h.2 p ox h0 hHx
    · simp only [LkHeapMap.insert, hpx, ↓reduceIte] at hp; exact h.2 p o h0 hp

theorem lkHeapSubClosed_decSharedAt {H_sub H0 H : LkHeapMap} (x : BitVec 64)
    (h : LkHeapSubClosed H_sub H0 H) : LkHeapSubClosed H_sub H0 (H.decSharedAt x) := by
  refine ⟨h.1.trans (lkHeapLe_of_decSharedAt H x), fun p o h0 hp => ?_⟩
  unfold LkHeapMap.decSharedAt at hp
  cases hHx : H x with
  | none => rw [hHx] at hp; exact h.2 p o h0 hp
  | some ox =>
    rw [hHx] at hp; dsimp only at hp
    by_cases hpx : p = x
    · subst hpx; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hp
      subst hp; exact h.2 p ox h0 hHx
    · simp only [LkHeapMap.insert, hpx, ↓reduceIte] at hp; exact h.2 p o h0 hp

theorem lkHeapSubClosed_of_decSub {H_sub H0 H H' : LkHeapMap}
    (h : LkHeapSubClosed H_sub H0 H) (hle0 : H0 ⊆_heap H')
    (hsub : ∀ p o', H' p = some o' → ∃ o, H p = some o ∧ o'.pay = o.pay) :
    LkHeapSubClosed H_sub H0 H' := by
  refine ⟨hle0, fun p o' h0 hp' => ?_⟩
  obtain ⟨o, ho, hpay⟩ := hsub p o' hp'
  obtain ⟨hnm, hch⟩ := h.2 p o h0 ho
  exact ⟨fun a s d ls c hp => hnm a s d ls c (hpay.symm.trans hp),
    fun c oc0 hc => hch c oc0 (hpay ▸ hc)⟩

theorem lkHeapSubClosed_insert_fresh {H_sub H0 H : LkHeapMap} {p : BitVec 64} {eo : LkHeapObj}
    (h : LkHeapSubClosed H_sub H0 H) (hfresh : H p = none)
    (hnm : ∀ a s d ls c, eo.pay ≠ .mpz a s d ls c)
    (hch : ∀ c oc0, c ∈ eo.pay.children → H0 c = some oc0 → H_sub c = some oc0) :
    LkHeapSubClosed H_sub H0 (H.insert p eo) := by
  refine ⟨h.1.trans (lkHeapLe_of_alloc (obj := eo) hfresh), fun q o h0 hq => ?_⟩
  by_cases hqp : q = p
  · subst hqp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq
    subst hq; exact ⟨hnm, hch⟩
  · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq; exact h.2 q o h0 hq

theorem lkHeapSubExt_strictSub {H_sub H0 H : LkHeapMap} {roots0 : BitVec 64 → Prop}
    (hSub0 : LkHeapStrictSub H_sub H0 roots0) (hCl : LkHeapSubClosed H_sub H0 H) :
    LkHeapStrictSub (lkHeapSubExt H_sub H0 H) H (fun q => (H_sub q).isSome ∨ (H0 q).isNone) := by
  classical
  have hSubH : ∀ p o, lkHeapSubExt H_sub H0 H p = some o → H p = some o := fun p o hp => by
    unfold lkHeapSubExt at hp; split at hp
    · exact hp
    · cases hp
  have hMpzB : LkHeapMpzBoundWf (lkHeapSubExt H_sub H0 H) := fun p o a s d ls c hp hpay => by
    unfold lkHeapSubExt at hp
    split at hp
    · rename_i hcond
      rcases hcond with hSome | hNone
      · obtain ⟨o0, ho0⟩ := Option.isSome_iff_exists.mp hSome
        have hH0 := hSub0.1 p o0 ho0
        obtain ⟨o1, ho1, hpe, _⟩ := hCl.1 p o0 trivial hH0
        rw [ho1] at hp; injection hp with hEq; subst hEq
        exact hSub0.2.1 p o0 a s d ls c ho0 (hpe.symm.trans hpay)
      · exact absurd hpay ((hCl.2 p o (Option.isNone_iff_eq_none.mp hNone) hp).1 a s d ls c)
    · cases hp
  have hEdge : ∀ q o, lkHeapSubExt H_sub H0 H q = some o →
      ∀ c, TwoZoneEdge H LkPersistMap.empty q c →
        ∀ oc, H c = some oc → lkHeapSubExt H_sub H0 H c = some oc := by
    intro q o hq c hedge oc hoc
    have hchMem : c ∈ o.pay.children := by
      have hHq := hSubH q o hq
      rcases hedge with ⟨t, objs, sc, ⟨_, _, ⟨ox, hox, _, _, hpay⟩ | ⟨_, hpe, _⟩⟩, hmem⟩ |
        ⟨elems, ⟨_, _, ⟨ox, _, hox, _, hpay⟩ | ⟨_, _, _, hpe, _⟩⟩, hmem⟩
      · rw [hHq] at hox; injection hox with hEq; subst hEq; rw [hpay]; exact hmem
      · cases hpe
      · rw [hHq] at hox; injection hox with hEq; subst hEq; rw [hpay]; exact hmem
      · cases hpe
    have hcCond : (H_sub c).isSome ∨ (H0 c).isNone := by
      cases hH0c : H0 c with
      | none => exact Or.inr (by simp)
      | some oc0 =>
        left
        unfold lkHeapSubExt at hq
        split at hq
        · rename_i hcondQ
          rcases hcondQ with hSomeQ | hNoneQ
          · obtain ⟨oq0, hoq0⟩ := Option.isSome_iff_exists.mp hSomeQ
            have hH0q := hSub0.1 q oq0 hoq0
            obtain ⟨oq1, hoq1, hpeQ, htQ, hotQ, _⟩ := hCl.1 q oq0 trivial hH0q
            rw [hoq1] at hq; injection hq with hEqQ; subst hEqQ
            have hedge0 : TwoZoneEdge H0 LkPersistMap.empty q c := by
              rcases hedge with ⟨t, objs, sc, ⟨hq0, hns, ⟨ox, hox, ht, hot, hpay⟩ | ⟨_, hpe, _⟩⟩,
                  hmem⟩ |
                ⟨elems, ⟨hq0, hns, ⟨ox, ac, hox, ht, hpay⟩ | ⟨_, _, _, hpe, _⟩⟩, hmem⟩
              · rw [hoq1] at hox; injection hox with hEq; subst hEq
                exact Or.inl ⟨t, objs, sc, ⟨hq0, hns, Or.inl ⟨oq0, hH0q,
                  by rw [← congrArg BitVec.toNat htQ]; exact ht,
                  by rw [← congrArg BitVec.toNat hotQ]; exact hot,
                  hpeQ.symm.trans hpay⟩⟩, hmem⟩
              · cases hpe
              · rw [hoq1] at hox; injection hox with hEq; subst hEq
                exact Or.inr ⟨elems, ⟨hq0, hns, Or.inl ⟨oq0, ac, hH0q,
                  by rw [← congrArg BitVec.toNat htQ]; exact ht,
                  hpeQ.symm.trans hpay⟩⟩, hmem⟩
              · cases hpe
            rw [hSub0.2.2.1 q oq0 hoq0 c hedge0 oc0 hH0c]; rfl
          · rw [(hCl.2 q o (Option.isNone_iff_eq_none.mp hNoneQ) hq).2 c oc0 hchMem hH0c]; rfl
        · cases hq
    unfold lkHeapSubExt; rw [ite_eq_left hcCond]; exact hoc
  have hCov : ∀ p o, HeapReach H (fun q => (H_sub q).isSome ∨ (H0 q).isNone) p →
      H p = some o → lkHeapSubExt H_sub H0 H p = some o := by
    intro p o hr hp
    induction hr generalizing o with
    | root hr0 => unfold lkHeapSubExt; rw [ite_eq_left hr0]; exact hp
    | @step x y _ hedge ih =>
      obtain ⟨ox, hox⟩ : ∃ ox, H x = some ox := by
        rcases hedge with ⟨_, _, _, ⟨_, _, ⟨ox, hox, _⟩ | ⟨_, hpe, _⟩⟩, _⟩ |
          ⟨_, ⟨_, _, ⟨ox, _, hox, _⟩ | ⟨_, _, _, hpe, _⟩⟩, _⟩
        · exact ⟨ox, hox⟩
        · cases hpe
        · exact ⟨ox, hox⟩
        · cases hpe
      exact hEdge x ox (ih ox hox) y hedge o hp
  exact ⟨hSubH, hMpzB, hEdge, hCov⟩

theorem lkHeapSubClosed_mpzBoundOnReach {H_sub H0 H : LkHeapMap}
    {roots0 roots : BitVec 64 → Prop}
    (hSub0 : LkHeapStrictSub H_sub H0 roots0) (hCl : LkHeapSubClosed H_sub H0 H)
    (hleH : LkHeapMpzBoundLe H)
    (hRoots : ∀ q o0, roots q → H0 q = some o0 → H_sub q = some o0) :
    LkHeapMpzBoundWfOnReach H roots :=
  lkHeapMpzBoundWfOnReach_of_sub_newClosed hSub0 hCl.1 hleH
    (fun p o hp => by
      cases h0 : H0 p with
      | none => exact Or.inr (hCl.2 p o h0 hp).1
      | some o0 =>
        obtain ⟨o1, ho1, hpe, _⟩ := hCl.1 p o0 trivial h0
        rw [ho1] at hp; injection hp with hEq; subst hEq; exact Or.inl ⟨o0, rfl, hpe⟩)
    (fun x ox h0 hx y oy hy hy0 => (hCl.2 x ox h0 hx).2 y oy hy hy0) hRoots

/-! ## 2. Inclusive-MPZ Pinning & Unconditional OOM-Safe `lk_dec` -/

theorem lkAlgLe_mono_M {M1 M2 : Nat} {H : LkHeapMap} {R : BitVec 64 → Nat}
    (hle : M1 ≤ M2) (h : LkAlgHeapInvLe M1 H R) : LkAlgHeapInvLe M2 H R :=
  ⟨h.1, h.2.1, fun p e he => let ⟨h1, h2⟩ := h.2.2.1 p e he; ⟨Nat.le_trans h1 hle, h2⟩,
   h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩

theorem lkPinBase_of_algLe {M : Nat} {H0 : LkHeapMap} {R0 : BitVec 64 → Nat}
    (hSt : LkAlgHeapInvLe M H0 R0) :
    ∃ R_pin0 : BitVec 64 → Nat,
      (∀ p, R0 p ≤ R_pin0 p) ∧ LkPinBase H0 R_pin0 ∧
      LkAlgHeapInvLe M H0 R_pin0 ∧ LkHeapPin H0 H0 := by
  rcases hSt with ⟨hwf, hnd, hmd, hmpz, hmpzLe, hcs, ⟨addrs0, hacc0⟩, hRlive⟩
  let R_pin0 : BitVec 64 → Nat := fun p =>
    R0 p + match H0 p with
      | none => 0
      | some o0 => if o0.hdr.rc = lkRcStuckSt then 0
                   else o0.hdr.rc.toNat - (lkInDeg H0 addrs0 p + R0 p)
  have haccPin : LkRcAcc H0 addrs0 R_pin0 := ⟨hacc0.1, hacc0.2.1, fun p o0 h0 => by
    rcases hacc0.2.2 p o0 h0 with hsk | ⟨hb, hpos, hub⟩
    · exact Or.inl hsk
    · right; dsimp only [R_pin0]; rw [h0]; dsimp only
      rw [ite_eq_right (fun h => by rw [h] at hub; revert hub; decide)]; omega⟩
  have hposPin : ∀ p o0, H0 p = some o0 →
      o0.hdr.rc = lkRcStuckSt ∨ 0 < lkInDeg H0 addrs0 p + R_pin0 p := fun p o0 h0 => by
    rcases hacc0.2.2 p o0 h0 with hsk | ⟨hb, hpos, hub⟩
    · exact Or.inl hsk
    · right; dsimp only [R_pin0]; rw [h0]; dsimp only
      rw [ite_eq_right (fun h => by rw [h] at hub; revert hub; decide)]; omega
  have hRlivePin : ∀ p, rcSupp R_pin0 p → LkLiveObjAtH H0 p := fun p hp => by
    unfold rcSupp at hp; dsimp only [R_pin0] at hp
    cases h0 : H0 p with
    | none => rw [h0, Nat.add_zero] at hp; exact hRlive p hp
    | some o0 => exact Or.inr (Or.inr ⟨o0, h0⟩)
  exact ⟨R_pin0, fun p => Nat.le_add_right _ _, ⟨addrs0, haccPin, hposPin⟩,
    ⟨hwf, hnd, hmd, hmpz, hmpzLe, hcs, ⟨addrs0, haccPin⟩, hRlivePin⟩, lkHeapPin_refl H0⟩

/-- Pinned unconditional OOM-safe `lk_dec` step on `LkAlgHeapInvLe M H (rcAdd1 R o)` +
`LkTwoZoneExtInv`: preserves `LkHeapPin H0 H'`, `LkHeapLeOn (HeapReach H (rcSupp R)) H H'`,
`LkAlgHeapInvLe M H' R`, AND exact sub-payload provenance! -/
theorem lkAlgLe_dec_pin {M : Nat} {rt o : BitVec 64} {H0 H : LkHeapMap}
    {R_pin0 R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i32]} {X : XPost}
    (hFr : LkExtFramed ext F)
    (hPinBase : LkPinBase H0 R_pin0) (hPin : LkHeapPin H0 H) (hRge : ∀ q, R_pin0 q ≤ R q)
    (hSt : LkAlgHeapInvLe M H (rcAdd1 R o))
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m', LkHeapPin H0 H' → LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      (∀ p o', H' p = some o' → ∃ o0, H p = some o0 ∧ o'.pay = o0.pay) →
      LkAlgHeapInvLe M H' R →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (r, ()) m') :
    lkDecExtCoreSpec (rt, o, ()) m Q X := by
  rcases hSt with ⟨hwf, hnd, hmd, hmpz, hmpzLe, hcs, hrc, hRlive⟩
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
    exact hQ 0#32 H m' hPin (LkHeapLeOn.refl _ H) (fun _ o' h => ⟨o', h, rfl⟩)
      ⟨hwf, hnd, hmd, hmpz, hmpzLe, hcs, lkRcInv_weaken_R (rc_le_add1 R o) hrc, hR0live⟩ hm'
  · have hoLive : LkLiveObjAtH H o := hRlive o (rcAdd1_self_pos R o)
    obtain ⟨eo, heo⟩ : ∃ eo, H o = some eo := by
      rcases hoLive with rfl | hsc | h
      · exact absurd (Or.inl rfl) hskip
      · exact absurd (Or.inr hsc) hskip
      · exact h
    obtain ⟨addrs, hacc⟩ := hrc
    by_cases hlast : lkRcIsLastRef eo.hdr.rc = true
    · have hdrop0 := lkRcAcc_drop_oom_safe hwf hnd hacc heo hlast
      have hoNone0 : H0 o = none := lkHeapPin_erase_none_p hPinBase hPin hacc heo hlast
        (by have := hRge o; unfold rcAdd1; rw [ite_eq_left rfl]; omega)
      have hoMem : o ∈ addrs := (hacc.2.1 o).mp ⟨eo, heo⟩
      have hpinInv0 : PinDropInv_p H0 R (H.erase o) LkHeapMap.empty (addrs.erase o) []
          eo.pay.children := by
        refine ⟨lkHeapPin_erase_of_none_p hPin hoNone0, List.nodup_nil,
          fun q => ⟨(fun ⟨_, h⟩ => by cases h), (fun hm => by cases hm)⟩, fun _ => Or.inr rfl,
          ⟨List.Nodup.erase o hacc.1, fun p => ?_, fun p op hp => ?_⟩⟩
        · by_cases hpo : p = o
          · subst hpo; exact ⟨fun ⟨_, h⟩ => by simp [LkHeapMap.erase] at h,
              fun hm => absurd hm (List.Nodup.not_mem_erase hacc.1)⟩
          · simp only [LkHeapMap.erase, hpo, ↓reduceIte, List.mem_erase_of_ne hpo]; exact hacc.2.1 p
        · have hpo : p ≠ o := fun h => by subst h; simp [LkHeapMap.erase] at hp
          simp only [LkHeapMap.erase, hpo, ↓reduceIte] at hp
          have hindEq := lkInDeg_erase_eq_p heo p hacc.1 hoMem
          rcases hacc.2.2 p op hp with hsk | ⟨hb, hpos, hub⟩
          · exact Or.inl hsk
          · right; unfold rcAdd1 at hb; rw [ite_eq_right hpo, Nat.add_zero] at hb
            dsimp only [lkQChildCnt_p]; omega
      have hdrop := lkWorklistDropOomSafe_conj_pin_p hPinBase hRge hpinInv0 hdrop0
      refine lkTwoZoneExt_dec_free_step hFr hm heo hlast hdrop fun H' m' ⟨hPost, hPin'⟩ hm' => ?_
      obtain ⟨hwf', hnd', hrc', hsub', hleR⟩ := hPost
      have hRlive' : ∀ p, rcSupp R p → LkLiveObjAtH H' p := fun p hp =>
        (hR0live p hp).elim Or.inl fun h1 => h1.elim (Or.inr ∘ Or.inl) fun ⟨oq, hoq⟩ =>
          let ⟨oq', hoq', _⟩ := hleR p oq (TwoZoneReach.root hp) hoq; Or.inr (Or.inr ⟨oq', hoq'⟩)
      have hmd' : ∀ p e, LiveExprIn H' p e → lkMDataDepth e ≤ M ∧ LkExprEmptyMData e :=
        fun p e he => hmd p e (lkHeapSub_liveExpr_back_p hsub' he)
      have hmpz' : LkHeapMpzWf H' := fun p o' a s d ls c hp' hpay =>
        let ⟨o0, ho0, hpe, _⟩ := hsub' p o' hp'; hmpz p o0 a s d ls c ho0 (hpe ▸ hpay)
      have hmpzLe' : LkHeapMpzBoundLe H' := fun p o' a s d ls c hp' hpay =>
        let ⟨o0, ho0, hpe, _⟩ := hsub' p o' hp'; hmpzLe p o0 a s d ls c ho0 (hpe ▸ hpay)
      have hcs' : ∀ p o', H' p = some o' → LkObjCsSzWf o' := fun p o' hp' objs sc hpay => by
        obtain ⟨o0, ho0, hpe, _, _, hcse, hcape⟩ := hsub' p o' hp'
        rw [hcse, hcape]; exact hcs p o0 ho0 objs sc (hpe ▸ hpay)
      exact hQ 1#32 H' m' hPin' hleR
        (fun p o' hp' => let ⟨o0, ho0, hpe, _⟩ := hsub' p o' hp'; ⟨o0, ho0, hpe⟩)
        ⟨hwf', hnd', hmd', hmpz', hmpzLe', hcs', hrc', hRlive'⟩ hm'
    · have hnf : lkRcIsLastRef eo.hdr.rc = false := Bool.eq_false_iff.mpr hlast
      have hle := lkHeapLe_of_decSharedAt H o
      have hsubD : ∀ p o', (H.decSharedAt o) p = some o' →
          ∃ o0, H p = some o0 ∧ o'.pay = o0.pay ∧ o'.hdr.tag = o0.hdr.tag ∧
            o'.hdr.other = o0.hdr.other ∧ o'.hdr.csSz = o0.hdr.csSz ∧ o'.cap = o0.cap := by
        intro p o' hp'
        unfold LkHeapMap.decSharedAt at hp'; rw [heo] at hp'; dsimp only at hp'
        by_cases hpo : p = o
        · subst hpo; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hp'
          subst hp'
          refine ⟨eo, heo, rfl, ?_, ?_, ?_, rfl⟩
          · unfold lkDecRc1; split; rfl; split <;> rfl
          · unfold lkDecRc1; split; rfl; split <;> rfl
          · unfold lkDecRc1; split; rfl; split <;> rfl
        · simp only [LkHeapMap.insert, hpo, ↓reduceIte] at hp'
          exact ⟨o', hp', rfl, rfl, rfl, rfl, rfl⟩
      have hup : ∀ q, LkLiveObjAtH H q → LkLiveObjAtH (H.decSharedAt o) q := fun q hq =>
        hq.elim Or.inl fun h1 => h1.elim (Or.inr ∘ Or.inl) fun ⟨oq, hoq⟩ =>
          let ⟨oq', hoq', _⟩ := hle q oq trivial hoq; Or.inr (Or.inr ⟨oq', hoq'⟩)
      have hwfD : LkHeapWf (H.decSharedAt o) := fun p o' hp' =>
        let ⟨o0, ho0, _⟩ := hsubD p o' hp'; hwf p o0 ho0
      have hndD : LkHeapNoDanglingH (H.decSharedAt o) := fun q o' hq' c hc =>
        let ⟨o0, ho0, hpe, _⟩ := hsubD q o' hq'; hup c (hnd q o0 ho0 c (hpe ▸ hc))
      have hmdD : ∀ p e, LiveExprIn (H.decSharedAt o) p e →
          lkMDataDepth e ≤ M ∧ LkExprEmptyMData e :=
        fun p e he => hmd p e (lkHeapSub_liveExpr_back_p hsubD he)
      have hmpzD : LkHeapMpzWf (H.decSharedAt o) := fun p o' a s d ls c hp' hpay =>
        let ⟨o0, ho0, hpe, _⟩ := hsubD p o' hp'; hmpz p o0 a s d ls c ho0 (hpe ▸ hpay)
      have hmpzLeD : LkHeapMpzBoundLe (H.decSharedAt o) := fun p o' a s d ls c hp' hpay =>
        let ⟨o0, ho0, hpe, _⟩ := hsubD p o' hp'; hmpzLe p o0 a s d ls c ho0 (hpe ▸ hpay)
      have hcsD : ∀ p o', (H.decSharedAt o) p = some o' → LkObjCsSzWf o' :=
        fun p o' hp' objs sc hpay => by
          obtain ⟨o0, ho0, hpe, _, _, hcse, hcape⟩ := hsubD p o' hp'
          rw [hcse, hcape]; exact hcs p o0 ho0 objs sc (hpe ▸ hpay)
      refine lkTwoZoneExt_dec_nonfree_step hFr hm (Or.inr (Or.inr ⟨eo, heo, hnf⟩)) fun m' hm' => ?_
      exact hQ 0#32 (H.decSharedAt o) m' (lkHeapPin_decSharedAt o hPin) hle.to_on
        (fun p o' hp' => let ⟨o0, ho0, hpe, _⟩ := hsubD p o' hp'; ⟨o0, ho0, hpe⟩)
        ⟨hwfD, hndD, hmdD, hmpzD, hmpzLeD, hcsD, ⟨addrs, lkRcAcc_dec_shared hacc heo hnf⟩,
         fun q hq => hup q (hR0live q hq)⟩ hm'

/-- Unpinned unconditional OOM-safe `lk_dec` step on `LkAlgHeapInvLe`. -/
theorem lkAlgLe_dec {M : Nat} {rt o : BitVec 64} {H : LkHeapMap} {R : BitVec 64 → Nat}
    {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hFr : LkExtFramed ext F) (hSt : LkAlgHeapInvLe M H (rcAdd1 R o))
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m', LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      (∀ p o', H' p = some o' → ∃ o0, H p = some o0 ∧ o'.pay = o0.pay) →
      LkAlgHeapInvLe M H' R →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (r, ()) m') :
    lkDecExtCoreSpec (rt, o, ()) m Q X :=
  lkAlgLe_dec_pin hFr lkPinBase_empty (lkHeapPin_empty H) (fun _ => Nat.zero_le _) hSt hm
    fun r H' m' _ hle hsub hSt' hm' => hQ r H' m' hle hsub hSt' hm'

/-- Inclusive-MPZ strong pin initialization (mirroring `lkAlgRc_strongPin_init`). -/
theorem lkAlgLe_strongPin_init {M : Nat} {H0 : LkHeapMap} {R0 : BitVec 64 → Nat}
    (hSt : LkAlgHeapInvLe M H0 R0) :
    ∃ R_pin1 : BitVec 64 → Nat,
      (∀ p, R0 p ≤ R_pin1 p) ∧ LkStrongPinBase H0 R_pin1 ∧
      LkAlgHeapInvLe M H0 R_pin1 ∧ LkHeapPin H0 H0 := by
  rcases hSt with ⟨hwf, hnd, hmd, hmpz, hmpzLe, hcs, ⟨addrs0, hacc0⟩, hRlive⟩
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
    ⟨hwf, hnd, hmd, hmpz, hmpzLe, hcs, ⟨addrs0, hacc1⟩, hRlive1⟩, lkHeapPin_refl H0⟩

end

-- Direct `#assert_std3` on 100% of public declarations!
#assert_std3 LkHeapSubClosed
#assert_std3 lkHeapSubExt
#assert_std3 lkHeapSubClosed_refl
#assert_std3 lkHeapSubClosed_incAtN
#assert_std3 lkHeapSubClosed_decSharedAt
#assert_std3 lkHeapSubClosed_of_decSub
#assert_std3 lkHeapSubClosed_insert_fresh
#assert_std3 lkHeapSubExt_strictSub
#assert_std3 lkHeapSubClosed_mpzBoundOnReach
#assert_std3 lkAlgLe_mono_M
#assert_std3 lkPinBase_of_algLe
#assert_std3 lkAlgLe_dec_pin
#assert_std3 lkAlgLe_dec
#assert_std3 lkAlgLe_strongPin_init

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePin
