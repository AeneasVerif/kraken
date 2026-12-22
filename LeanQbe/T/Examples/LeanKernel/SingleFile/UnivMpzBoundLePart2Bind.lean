/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeReach
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeEnv
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeCtors
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeAbstract
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart1Cache
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcMemSafeLowerBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcMemSafeLowerPin
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermAlgExt1
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermEnv
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpCtors
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpBindCore
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Reachable-MPZ Part 2 Binding Ops (`SingleFile/UnivMpzBoundLePart2Bind`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`) reachable-MPZ discharge of:
1. `msReach_buf_array64`, `msReach_objVec_array64`, and `msReach_lctxFindDeclFvar_spec`;
2. `lkExprNatsBound_abstractPure_live` and `lkExprNatsBound_lowerLooseBVarsPure_live`;
3. `msReach_lctxValidateFvars_ok`, `msReach_lctxMkPi_ok`, and `msReach_lctxMkLambda_ok` over
   `SfTcMemSafeInvAtMemReach cfg Ψ` inside closed zero-mock `sfMpzBoundLeCompiledEnv Ψ`!
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart2Bind

open Std.ExtHashMap LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T hiding VEnv
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDecOom
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Level
open LeanQbe.T.Examples.LeanKernel.Core.Expr
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.State
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic (lkMDataDepth)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase (LkExprEmptyMData)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpCore (LkHeapTcWf LkDecNonFreeAt)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
  hiding LkHeapNoDanglingH LkLiveObjAtH LiveFootprint liveExprIn_heap_some
    liveExprIn_ne_zero liveExprIn_liveObjAtH liveFootprint_reach
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase hiding LkHeapMpzWf
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBase
  hiding lkExprMkBinderExtSpec lkExprMkLetExtSpec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpCtors
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpInstCore (LkExprListLiveBvr)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpBase
  hiding rcAddList rcAddList_nil rcAddList_cons
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpBindCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermAlgExt1
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcMemSafeLowerBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcMemSafeLowerPin
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeCoreOps
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePin
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeCache
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeNats
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeReach
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeCtors
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeAbstract
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart1Cache
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeEnv
open scoped LeanQbe.T.FC

/-! ## 0. Architecture-Free Guard -/

meta section
#eval show Lean.Elab.Command.CommandElabM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivMpzBoundLePart2Bind leaked arch imports: {arch.toList}"
end

local macro "mem_extra_idx" n:num : tactic =>
  `(tactic| (unfold sfMpzBoundLeExtraSpecs
             iterate $n apply List.mem_cons_of_mem
             exact List.mem_cons_self))

/-! ## 1. Inclusive-MPZ Strong-Pin `lk_dec` & `NatsBound` Helpers -/

private theorem lkInDeg_congr_b {H1 H2 : LkHeapMap} :
    ∀ (xs : List (BitVec 64)) (p : BitVec 64),
      (∀ q ∈ xs, ∀ o1, H1 q = some o1 → ∃ o2, H2 q = some o2 ∧ o1.pay = o2.pay) →
      (∀ q ∈ xs, H1 q = none → H2 q = none) →
      lkInDeg H1 xs p = lkInDeg H2 xs p
  | [], _, _, _ => rfl
  | q :: qs, p, h1, h2 => by
    dsimp only [lkInDeg]
    rw [lkInDeg_congr_b qs p (fun x hx => h1 x (List.mem_cons_of_mem _ hx))
      (fun x hx => h2 x (List.mem_cons_of_mem _ hx))]
    cases hq1 : H1 q with
    | none => rw [h2 q List.mem_cons_self hq1]
    | some o1 =>
      obtain ⟨o2, hq2, hpe⟩ := h1 q List.mem_cons_self o1 hq1
      rw [hq2]; dsimp only; rw [hpe]

private theorem lkInDeg_le_of_sub_b {H0 H : LkHeapMap} (hle : H0 ⊆_heap H) :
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

private theorem lkInDeg_erase_eq_b {H : LkHeapMap} {c : BitVec 64} {ec : LkHeapObj}
    (hc : H c = some ec) (p : BitVec 64) {xs : List (BitVec 64)}
    (hnd : xs.Nodup) (hmem : c ∈ xs) :
    lkInDeg H xs p = ec.pay.children.count p + lkInDeg (H.erase c) (xs.erase c) p := by
  induction xs with
  | nil => cases hmem
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    by_cases hac : a = c
    · subst hac; simp only [List.erase_cons_head, lkInDeg, hc]
      have hcg := lkInDeg_congr_b (H1 := H) (H2 := H.erase a) rest p
        (fun q hq o1 h1 =>
          ⟨o1, by simp [LkHeapMap.erase, show q ≠ a from fun h => hnd.1 (h ▸ hq), h1], rfl⟩)
        (fun q hq h1 => by simp [LkHeapMap.erase, show q ≠ a from fun h => hnd.1 (h ▸ hq), h1])
      omega
    · have hcm : c ∈ rest := (List.mem_cons.mp hmem).resolve_left (Ne.symm hac)
      rw [List.erase_cons_tail (by simp [hac])]
      dsimp only [lkInDeg]; rw [LkHeapMap.erase, ite_eq_right hac, ih hnd.2 hcm]; omega

private def lkQChildCnt_b (Hq : LkHeapMap) : List (BitVec 64) → BitVec 64 → Nat
  | [], _ => 0
  | q :: qs, p =>
    (match Hq q with | some o => o.pay.children.count p | none => 0) + lkQChildCnt_b Hq qs p

private theorem lkQChildCnt_congr_b {Hq1 Hq2 : LkHeapMap} :
    ∀ (Q : List (BitVec 64)) (p : BitVec 64),
      (∀ q ∈ Q, Hq1 q = Hq2 q) → lkQChildCnt_b Hq1 Q p = lkQChildCnt_b Hq2 Q p
  | [], _, _ => rfl
  | q :: qs, p, heq => by
    dsimp only [lkQChildCnt_b]
    rw [heq q List.mem_cons_self,
      lkQChildCnt_congr_b qs p fun x hx => heq x (List.mem_cons_of_mem _ hx)]

private theorem lkQChildCnt_append_b (Hq : LkHeapMap) :
    ∀ (Q1 Q2 : List (BitVec 64)) (p : BitVec 64),
      lkQChildCnt_b Hq (Q1 ++ Q2) p = lkQChildCnt_b Hq Q1 p + lkQChildCnt_b Hq Q2 p
  | [], _, _ => by simp [lkQChildCnt_b]
  | _ :: qs, Q2, p => by
    simp only [List.cons_append, lkQChildCnt_b, lkQChildCnt_append_b Hq qs]; omega

private theorem lkHeapLe_erase_none_b {H0 H : LkHeapMap} {addrs : List (BitVec 64)}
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
    · have hdeg := lkInDeg_le_of_sub_b hle addrs0 addrs c hnd0 hacc.1
        (fun x hx => (hdom0 x).mpr hx)
        (fun x hx => let ⟨ox, hox⟩ := (hdom0 x).mpr hx
          let ⟨ox', hox', _⟩ := hle x ox trivial hox; (hacc.2.1 x).mp ⟨ox', hox'⟩)
      unfold lkRcIsLastRef at hlast; simp only [Bool.or_eq_true, beq_iff_eq] at hlast
      rcases hlast with h1 | hmt
      · rw [h1] at hb; change _ ≤ 1 at hb; omega
      · rw [hmt] at hub; exact absurd hub (by decide)

private theorem lkHeapLe_erase_of_none_b {H0 H : LkHeapMap} {c : BitVec 64}
    (hle : H0 ⊆_heap H) (hnone : H0 c = none) : H0 ⊆_heap H.erase c := fun p o0 _ h0 => by
  have hne : p ≠ c := fun h => by rw [h, hnone] at h0; cases h0
  obtain ⟨o, ho, hr⟩ := hle p o0 trivial h0
  exact ⟨o, by simp [LkHeapMap.erase, hne, ho], hr⟩

private def HeapLeDropInv_b (H0 : LkHeapMap) (R : BitVec 64 → Nat) (H Hq : LkHeapMap)
    (addrs Q rem : List (BitVec 64)) : Prop :=
  H0 ⊆_heap H ∧ Q.Nodup ∧ (∀ q, (∃ o, Hq q = some o) ↔ q ∈ Q) ∧
  (∀ p, H p = none ∨ Hq p = none) ∧
  LkRcAcc H addrs (fun p => R p + rem.count p + lkQChildCnt_b Hq Q p)

private theorem heapLeDropInv_child_b {H0 H Hq : LkHeapMap} {R_pin1 R : BitVec 64 → Nat}
    {addrs Q cs : List (BitVec 64)} {c : BitVec 64}
    {P : LkHeapMap → List (BitVec 64) → LkHeapMap → Prop}
    (hPin : LkStrongPinBase H0 R_pin1) (hRge : ∀ q, R_pin1 q ≤ R q)
    (hinv : HeapLeDropInv_b H0 R H Hq addrs Q (c :: cs))
    (hstep : LkDecChildOomPost H Hq LkPersistMap.empty Q c P) :
    LkDecChildOomPost H Hq LkPersistMap.empty Q c fun H1 Q1 Hq1 =>
      P H1 Q1 Hq1 ∧ ∃ addrs1, HeapLeDropInv_b H0 R H1 Hq1 addrs1 Q1 cs := by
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
          · have hRgt : R_pin1 c < R c + (c :: cs).count c + lkQChildCnt_b Hq Q c := by
              have := hRge c; simp only [List.count_cons, beq_self_eq_true, ↓reduceIte]; omega
            exact lkHeapLe_erase_of_none_b hle0
              (lkHeapLe_erase_none_b hPin hle0 hacc hHc hlast hRgt)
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
              have hindEq := lkInDeg_erase_eq_b hHc p hacc.1 hcMem
              have hqEq : lkQChildCnt_b (Hq.insert c ec) (Q ++ [c]) p =
                  lkQChildCnt_b Hq Q p + ec.pay.children.count p := by
                rw [lkQChildCnt_append_b]
                have h1 := lkQChildCnt_congr_b (Hq1 := Hq.insert c ec) (Hq2 := Hq) Q p
                  fun q hq => by simp [LkHeapMap.insert, show q ≠ c from fun h => hcNotQ (h ▸ hq)]
                rw [h1]; dsimp only [lkQChildCnt_b]; simp [LkHeapMap.insert]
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
            lkInDeg_congr_b addrs p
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
          (R := fun p => R p + cs.count p + lkQChildCnt_b Hq Q p)
          (by have hEq : rcAdd1 (fun p => R p + cs.count p + lkQChildCnt_b Hq Q p) c =
                  (fun p => R p + (c :: cs).count p + lkQChildCnt_b Hq Q p) := by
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

private theorem heapLeDropInv_children_b {H0 : LkHeapMap} {R_pin1 R : BitVec 64 → Nat}
    (hPin : LkStrongPinBase H0 R_pin1) (hRge : ∀ q, R_pin1 q ≤ R q) :
    ∀ {cs : List (BitVec 64)} {H Hq : LkHeapMap} {addrs Q : List (BitVec 64)}
      {P : LkHeapMap → List (BitVec 64) → LkHeapMap → Prop},
      HeapLeDropInv_b H0 R H Hq addrs Q cs →
      LkDecChildrenOomPost LkPersistMap.empty H Q Hq cs P →
      LkDecChildrenOomPost LkPersistMap.empty H Q Hq cs fun H1 Q1 Hq1 =>
        P H1 Q1 Hq1 ∧ ∃ addrs1, HeapLeDropInv_b H0 R H1 Hq1 addrs1 Q1 []
  | [], _, _, addrs, _, _, hinv, hstep => ⟨hstep, addrs, hinv⟩
  | _ :: _, _, _, _, _, _, hinv, hstep =>
    lkDecChildOomPost_mono (heapLeDropInv_child_b hPin hRge hinv hstep) fun _ _ _ ⟨hp, _, hi⟩ =>
      heapLeDropInv_children_b hPin hRge hi hp

private theorem lkWorklistDropOomSafe_conj_heapLe_b {H0 : LkHeapMap} {R_pin1 R : BitVec 64 → Nat}
    {PostH : LkHeapMap → Prop} (hPin : LkStrongPinBase H0 R_pin1) (hRge : ∀ q, R_pin1 q ≤ R q) :
    ∀ {k : Nat} {cur : BitVec 64} {oc : LkHeapObj} {H Hq : LkHeapMap} {addrs Q : List (BitVec 64)},
      HeapLeDropInv_b H0 R H Hq addrs Q oc.pay.children →
      LkWorklistDropOomSafe LkPersistMap.empty PostH k cur oc H Q Hq →
      LkWorklistDropOomSafe LkPersistMap.empty (fun H' => PostH H' ∧ H0 ⊆_heap H')
        k cur oc H Q Hq
  | 0, _, _, _, _, _, _, hinv, hdrop =>
    lkDecChildrenOomPost_mono (heapLeDropInv_children_b hPin hRge hinv hdrop)
      fun _ _ _ ⟨⟨hq, hhq, hP⟩, _, hinv1⟩ => ⟨hq, hhq, hP, hinv1.1⟩
  | _ + 1, _, _, _, _, _, _, hinv, hdrop =>
    lkDecChildrenOomPost_mono (heapLeDropInv_children_b hPin hRge hinv hdrop)
      fun H1 Q1 Hq1 ⟨hbr, addrs1, hinv1⟩ => by
      rcases hbr with ⟨hq, hhq, hP⟩ | ⟨Q1', nxt, onxt, hQ1eq, hqnxt, hnext⟩
      · exact Or.inl ⟨hq, hhq, hP, hinv1.1⟩
      · refine Or.inr ⟨Q1', nxt, onxt, hQ1eq, hqnxt, ?_⟩
        obtain ⟨hle1, hqnd1, hdomQ1, hdisj1, hacc1⟩ := hinv1
        subst hQ1eq
        have hqndSplit : Q1'.Nodup ∧ nxt ∉ Q1' := by
          rw [List.nodup_append] at hqnd1
          exact ⟨hqnd1.1, fun hm => hqnd1.2.2 nxt hm nxt List.mem_cons_self rfl⟩
        have hqPopEq : ∀ p, lkQChildCnt_b Hq1 (Q1' ++ [nxt]) p =
            onxt.pay.children.count p + lkQChildCnt_b (Hq1.erase nxt) Q1' p := fun p => by
          rw [lkQChildCnt_append_b]
          have h1 := lkQChildCnt_congr_b (Hq1 := Hq1) (Hq2 := Hq1.erase nxt) Q1' p fun q hq => by
            simp [LkHeapMap.erase, show q ≠ nxt from fun h => hqndSplit.2 (h ▸ hq)]
          rw [h1]; dsimp only [lkQChildCnt_b]; rw [hqnxt]; dsimp only; omega
        have hinvNext : HeapLeDropInv_b H0 R H1 (Hq1.erase nxt) addrs1 Q1' onxt.pay.children := by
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
        exact lkWorklistDropOomSafe_conj_heapLe_b hPin hRge hinvNext hnext

private theorem lkAlgLe_dec_strongPin {M : Nat} {rt o : BitVec 64} {H0 H : LkHeapMap}
    {R_pin1 R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i32]} {X : XPost}
    (hFr : LkExtFramed ext F)
    (hPin : LkStrongPinBase H0 R_pin1) (hLe0 : H0 ⊆_heap H) (hRge : ∀ q, R_pin1 q ≤ R q)
    (hSt : LkAlgHeapInvLe M H (rcAdd1 R o))
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m', H0 ⊆_heap H' → LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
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
    exact hQ 0#32 H m' hLe0 (LkHeapLeOn.refl _ H)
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
      have hoNone0 : H0 o = none := lkHeapLe_erase_none_b hPin hLe0 hacc heo hlast
        (by have := hRge o; unfold rcAdd1; rw [ite_eq_left rfl]; omega)
      have hoMem : o ∈ addrs := (hacc.2.1 o).mp ⟨eo, heo⟩
      have hpinInv0 : HeapLeDropInv_b H0 R (H.erase o) LkHeapMap.empty (addrs.erase o) []
          eo.pay.children := by
        refine ⟨lkHeapLe_erase_of_none_b hLe0 hoNone0, List.nodup_nil,
          fun q => ⟨(fun ⟨_, h⟩ => by cases h), (fun hm => by cases hm)⟩, fun _ => Or.inr rfl,
          ⟨List.Nodup.erase o hacc.1, fun p => ?_, fun p op hp => ?_⟩⟩
        · by_cases hpo : p = o
          · subst hpo; exact ⟨fun ⟨_, h⟩ => by simp [LkHeapMap.erase] at h,
              fun hm => absurd hm (List.Nodup.not_mem_erase hacc.1)⟩
          · simp only [LkHeapMap.erase, hpo, ↓reduceIte, List.mem_erase_of_ne hpo]; exact hacc.2.1 p
        · have hpo : p ≠ o := fun h => by subst h; simp [LkHeapMap.erase] at hp
          simp only [LkHeapMap.erase, hpo, ↓reduceIte] at hp
          have hindEq := lkInDeg_erase_eq_b heo p hacc.1 hoMem
          rcases hacc.2.2 p op hp with hsk | ⟨hb, hpos, hub⟩
          · exact Or.inl hsk
          · right; unfold rcAdd1 at hb; rw [ite_eq_right hpo, Nat.add_zero] at hb
            dsimp only [lkQChildCnt_b]; omega
      have hdrop := lkWorklistDropOomSafe_conj_heapLe_b hPin hRge hpinInv0 hdrop0
      refine lkTwoZoneExt_dec_free_step hFr hm heo hlast hdrop fun H' m' ⟨hPost, hLe'⟩ hm' => ?_
      obtain ⟨hwf', hnd', hrc', hsub', hleR⟩ := hPost
      have hRlive' : ∀ p, rcSupp R p → LkLiveObjAtH H' p := fun p hp =>
        (hR0live p hp).elim Or.inl fun h1 => h1.elim (Or.inr ∘ Or.inl) fun ⟨oq, hoq⟩ =>
          let ⟨oq', hoq', _⟩ := hleR p oq (TwoZoneReach.root hp) hoq; Or.inr (Or.inr ⟨oq', hoq'⟩)
      have hmd' : ∀ p e, LiveExprIn H' p e → lkMDataDepth e ≤ M ∧ LkExprEmptyMData e :=
        fun p e he => hmd p e (liveExprIn_mono_on (fun q o1 _ hq1 =>
          let ⟨o0, ho0, hpe, hte, hoe, hce, _⟩ := hsub' q o1 hq1
          ⟨o0, ho0, hpe.symm, hte.symm, hoe.symm, hce.symm⟩)
          (fun _ _ _ _ => trivial) trivial he)
      have hmpz' : LkHeapMpzWf H' := fun p o' a s d ls c hp' hpay =>
        let ⟨o0, ho0, hpe, _⟩ := hsub' p o' hp'; hmpz p o0 a s d ls c ho0 (hpe ▸ hpay)
      have hmpzLe' : LkHeapMpzBoundLe H' := fun p o' a s d ls c hp' hpay =>
        let ⟨o0, ho0, hpe, _⟩ := hsub' p o' hp'; hmpzLe p o0 a s d ls c ho0 (hpe ▸ hpay)
      have hcs' : ∀ p o', H' p = some o' → LkObjCsSzWf o' := fun p o' hp' objs sc hpay => by
        obtain ⟨o0, ho0, hpe, _, _, hcse, hcape⟩ := hsub' p o' hp'
        rw [hcse, hcape]; exact hcs p o0 ho0 objs sc (hpe ▸ hpay)
      exact hQ 1#32 H' m' hLe' hleR ⟨hwf', hnd', hmd', hmpz', hmpzLe', hcs', hrc', hRlive'⟩ hm'
    · have hnf : lkRcIsLastRef eo.hdr.rc = false := Bool.eq_false_iff.mpr hlast
      have hle := lkHeapLe_of_decSharedAt H o
      have hup : ∀ q, LkLiveObjAtH H q → LkLiveObjAtH (H.decSharedAt o) q := fun q hq =>
        hq.elim Or.inl fun h1 => h1.elim (Or.inr ∘ Or.inl) fun ⟨oq, hoq⟩ =>
          let ⟨oq', hoq', _⟩ := hle q oq trivial hoq; Or.inr (Or.inr ⟨oq', hoq'⟩)
      have hdecF : ∀ ox : LkHeapObj,
          (lkDecRc1 ox.hdr).tag = ox.hdr.tag ∧ (lkDecRc1 ox.hdr).other = ox.hdr.other ∧
          (lkDecRc1 ox.hdr).csSz = ox.hdr.csSz := fun ox => by
        unfold lkDecRc1; split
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
      have hmd' : ∀ q e, LiveExprIn (H.decSharedAt o) q e →
          lkMDataDepth e ≤ M ∧ LkExprEmptyMData e := fun q e he =>
        hmd q e (liveExprIn_mono_on hleBack (fun _ _ _ _ => trivial) trivial he)
      have hmpz' : LkHeapMpzWf (H.decSharedAt o) := fun q o' a s d ls c hq hpay =>
        let ⟨o0, ho0, hpe, _⟩ := hleBack q o' trivial hq; hmpz q o0 a s d ls c ho0 (hpe ▸ hpay)
      have hmpzLe' : LkHeapMpzBoundLe (H.decSharedAt o) := fun q o' a s d ls c hq hpay =>
        let ⟨o0, ho0, hpe, _⟩ := hleBack q o' trivial hq; hmpzLe q o0 a s d ls c ho0 (hpe ▸ hpay)
      have hcs' : ∀ q o', (H.decSharedAt o) q = some o' → LkObjCsSzWf o' := fun q o' hq => by
        unfold LkHeapMap.decSharedAt at hq; rw [heo] at hq
        by_cases hqo : q = o
        · subst hqo; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq
          subst hq; intro objs sc hpay
          rw [(hdecF eo).2.2]; exact hcs q eo heo objs sc hpay
        · simp only [LkHeapMap.insert, hqo, ↓reduceIte] at hq; exact hcs q o' hq
      refine lkTwoZoneExt_dec_nonfree_step hFr hm (Or.inr (Or.inr ⟨eo, heo, hnf⟩)) fun m' hm' => ?_
      exact hQ 0#32 (H.decSharedAt o) m' (hLe0.trans hle) hle.to_on
        ⟨hwf', hnd', hmd', hmpz', hmpzLe', hcs',
          ⟨addrs, lkRcAcc_dec_shared hacc heo hnf⟩, fun q hq => hup q (hR0live q hq)⟩ hm'

public section

/-- Any live `e.abstractPure off subst` preserves `LkExprNatsBound` from `LkExprNatsBound e`
(because every newly created `.bvar idx` in a `LiveExprIn` carries `idx < lkExprMaxBvr < 2^64`). -/
theorem lkExprNatsBound_abstractPure_live {H : LkHeapMap} :
    ∀ {e : LkExpr} {off : Nat} {subst : List LkExpr} {p : BitVec 64},
      LkExprNatsBound e → LiveExprIn H p (e.abstractPure off subst) →
      LkExprNatsBound (e.abstractPure off subst) := by
  intro e; induction e with
  | bvar _ | sort _ | const _ _ | lit _ =>
    intro off subst p hnb _
    unfold LkExpr.abstractPure; split <;> exact hnb
  | fvar id =>
    intro off subst p hnb hlive
    unfold LkExpr.abstractPure at hlive ⊢
    by_cases hem : subst.isEmpty = true
    · rw [ite_eq_left hem]; exact hnb
    · rw [ite_eq_right hem] at hlive ⊢; dsimp only at hlive ⊢
      cases hsc : lkAbstractScan off subst.length (.fvar id) subst 0 with
      | none => exact hnb
      | some idx =>
        rw [hsc] at hlive; dsimp only at hlive ⊢
        rcases hlive with ⟨_, _, _, hiLt⟩
        exact lkExprNatsBound_of_bvar_lt64 (by unfold lkExprMaxBvr at hiLt; omega)
  | mvar id =>
    intro off subst p hnb hlive
    unfold LkExpr.abstractPure at hlive ⊢
    by_cases hem : subst.isEmpty = true
    · rw [ite_eq_left hem]; exact hnb
    · rw [ite_eq_right hem] at hlive ⊢; dsimp only at hlive ⊢
      cases hsc : lkAbstractScan off subst.length (.mvar id) subst 0 with
      | none => exact hnb
      | some idx =>
        rw [hsc] at hlive; dsimp only at hlive ⊢
        rcases hlive with ⟨_, _, _, hiLt⟩
        exact lkExprNatsBound_of_bvar_lt64 (by unfold lkExprMaxBvr at hiLt; omega)
  | app f a ihf iha =>
    intro off subst p hnb hlive
    unfold LkExpr.abstractPure at hlive ⊢
    by_cases hem : subst.isEmpty = true
    · rw [ite_eq_left hem]; exact hnb
    · rw [ite_eq_right hem] at hlive ⊢
      rcases hlive with ⟨fp, ap, _, hf, ha⟩
      exact ⟨ihf hnb.1 hf, iha hnb.2 ha⟩
  | lam _ _ _ _ iht ihb | forallE _ _ _ _ iht ihb =>
    intro off subst p hnb hlive
    unfold LkExpr.abstractPure at hlive ⊢
    by_cases hem : subst.isEmpty = true
    · rw [ite_eq_left hem]; exact hnb
    · rw [ite_eq_right hem] at hlive ⊢
      rcases hlive with ⟨_, tp, bp, _, _, ht, hb⟩
      exact ⟨hnb.1, iht hnb.2.1 ht, ihb hnb.2.2 hb⟩
  | letE _ _ _ _ _ iht ihv ihb =>
    intro off subst p hnb hlive
    unfold LkExpr.abstractPure at hlive ⊢
    by_cases hem : subst.isEmpty = true
    · rw [ite_eq_left hem]; exact hnb
    · rw [ite_eq_right hem] at hlive ⊢
      rcases hlive with ⟨_, tp, vp, bp, _, _, ht, hv, hb⟩
      exact ⟨hnb.1, iht hnb.2.1 ht, ihv hnb.2.2.1 hv, ihb hnb.2.2.2 hb⟩
  | mdata _ _ ih =>
    intro off subst p hnb hlive
    unfold LkExpr.abstractPure at hlive ⊢
    by_cases hem : subst.isEmpty = true
    · rw [ite_eq_left hem]; exact hnb
    · rw [ite_eq_right hem] at hlive ⊢
      rcases hlive with ⟨_, ep, _, _, he⟩
      exact ih hnb he
  | proj _ _ _ ih =>
    intro off subst p hnb hlive
    unfold LkExpr.abstractPure at hlive ⊢
    by_cases hem : subst.isEmpty = true
    · rw [ite_eq_left hem]; exact hnb
    · rw [ite_eq_right hem] at hlive ⊢
      rcases hlive with ⟨_, _, ep, _, _, _, he⟩
      exact ⟨hnb.1, hnb.2.1, ih hnb.2.2 he⟩

/-- Any live `e.lowerLooseBVarsPure s d` preserves `LkExprNatsBound` from `LkExprNatsBound e`. -/
theorem lkExprNatsBound_lowerLooseBVarsPure_live {H : LkHeapMap} :
    ∀ {e : LkExpr} {s d : Nat} {p : BitVec 64},
      LkExprNatsBound e → LiveExprIn H p (e.lowerLooseBVarsPure s d) →
      LkExprNatsBound (e.lowerLooseBVarsPure s d) := by
  intro e; induction e with
  | bvar i =>
    intro s d p hnb hlive
    unfold LkExpr.lowerLooseBVarsPure at hlive ⊢
    by_cases hsd : d = 0 ∨ s < d
    · simp only [hsd, ↓reduceIte]; exact hnb
    · simp only [hsd, ↓reduceIte] at hlive ⊢
      by_cases hle : s ≤ i
      · simp only [hle, ↓reduceIte] at hlive ⊢
        rcases hlive with ⟨_, _, _, hiLt⟩
        exact lkExprNatsBound_of_bvar_lt64 (by unfold lkExprMaxBvr at hiLt; omega)
      · simp only [hle, ↓reduceIte]; exact hnb
  | fvar _ | mvar _ | sort _ | const _ _ | lit _ =>
    intro s d p hnb _
    unfold LkExpr.lowerLooseBVarsPure; split <;> exact hnb
  | app f a ihf iha =>
    intro s d p hnb hlive
    unfold LkExpr.lowerLooseBVarsPure at hlive ⊢
    by_cases hsd : d = 0 ∨ s < d
    · simp only [hsd, ↓reduceIte]; exact hnb
    · simp only [hsd, ↓reduceIte] at hlive ⊢
      rcases hlive with ⟨fp, ap, _, hf, ha⟩
      exact ⟨ihf hnb.1 hf, iha hnb.2 ha⟩
  | lam _ _ _ _ iht ihb | forallE _ _ _ _ iht ihb =>
    intro s d p hnb hlive
    unfold LkExpr.lowerLooseBVarsPure at hlive ⊢
    by_cases hsd : d = 0 ∨ s < d
    · simp only [hsd, ↓reduceIte]; exact hnb
    · simp only [hsd, ↓reduceIte] at hlive ⊢
      rcases hlive with ⟨_, tp, bp, _, _, ht, hb⟩
      exact ⟨hnb.1, iht hnb.2.1 ht, ihb hnb.2.2 hb⟩
  | letE _ _ _ _ _ iht ihv ihb =>
    intro s d p hnb hlive
    unfold LkExpr.lowerLooseBVarsPure at hlive ⊢
    by_cases hsd : d = 0 ∨ s < d
    · simp only [hsd, ↓reduceIte]; exact hnb
    · simp only [hsd, ↓reduceIte] at hlive ⊢
      rcases hlive with ⟨_, tp, vp, bp, _, _, ht, hv, hb⟩
      exact ⟨hnb.1, iht hnb.2.1 ht, ihv hnb.2.2.1 hv, ihb hnb.2.2.2 hb⟩
  | mdata _ _ ih =>
    intro s d p hnb hlive
    unfold LkExpr.lowerLooseBVarsPure at hlive ⊢
    by_cases hsd : d = 0 ∨ s < d
    · simp only [hsd, ↓reduceIte]; exact hnb
    · simp only [hsd, ↓reduceIte] at hlive ⊢
      rcases hlive with ⟨_, ep, _, _, he⟩
      exact ih hnb he
  | proj _ _ _ ih =>
    intro s d p hnb hlive
    unfold LkExpr.lowerLooseBVarsPure at hlive ⊢
    by_cases hsd : d = 0 ∨ s < d
    · simp only [hsd, ↓reduceIte]; exact hnb
    · simp only [hsd, ↓reduceIte] at hlive ⊢
      rcases hlive with ⟨_, _, ep, _, _, _, he⟩
      exact ⟨hnb.1, hnb.2.1, ih hnb.2.2 he⟩

/-- Extract `array64 data ptrs ⋆ Rarr` from `SfTcMemSafeInvAtMemReachEx` when `data ≠ 0`. -/
theorem msReach_buf_array64 {cfg rawBase extInv H R A F d k data capB ptrs m}
    (hm : SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H R
      (bufA A data capB) (bufF data capB ptrs F) d k m)
    (hd : data ≠ 0#64) : ∃ Rarr, (array64 data ptrs ⋆ Rarr) m := by
  rcases hm with ⟨mF, _, _, _, _, _, _, _, _, _, _, _, _, hmF, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem⟩
  rw [bufF, ite_eq_right hd] at hmF
  have h1 := sep_mono (P := Eq mF) (fun _ h => h ▸ hmF) (by fperm hmem)
  unfold u64VecMem at h1
  exact ⟨_, by fperm h1⟩

/-- Extract `array64 data ptrs ⋆ Rarr` from `ObjVecTok` + `SfTcMemSafeInvAtMemReachEx`
(`data ≠ 0`). -/
theorem msReach_objVec_array64 {cfg rawBase extInv H R A_base F_base A F data sz cap capB ptrs
    d k m} (htok : ObjVecTok A_base F_base data sz cap capB ptrs A F)
    (hm : SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H R A F d k m) (hd : data ≠ 0#64) :
    ∃ Rarr, (array64 data ptrs ⋆ Rarr) m := by
  obtain ⟨_, _, _, _, _, hAeq, hFeq⟩ := htok.2.2.2.2 hd
  rw [hAeq, hFeq] at hm
  exact msReach_buf_array64 (A := A_base) (F := F_base)
    (by rw [bufA, ite_eq_right hd, bufF, ite_eq_right hd]; exact hm) hd

/-- Discharge `lkLctxFindDeclFvarSpec (cfg.tc + 8#64, e, ())` directly from
`SfTcMemSafeInvAtMemReachEx` and `LiveExprIn H e eE`! -/
theorem msReach_lctxFindDeclFvar_spec {cfg rawBase extInv H R A F d k e eE m} {Q : Post [i64]}
    {X : XPost}
    (hm : SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H R A F d k m) (he : LiveExprIn H e eE)
    (hQ : ∀ dp, (dp ≠ 0#64 → ∃ fid, LiveLctxEntryMemSafe H dp fid) →
      Q (dp, ()) m) :
    lkLctxFindDeclFvarSpec (cfg.tc + 8#64, e, ()) m Q X := by
  have hinv := msReach_to_liveHeapInv hm
  have hwf := msReach_to_heapWf hm
  have hmpzB := msReach_to_mpzBound hm
  rcases hm with ⟨mF, _, _, H_real, dyn, cs, R_pin, R_ext, _, ngPfx, ngIdx, pfxNm, nodes, hmF, hAF,
    hFr, _, _, _, hSub, _, _, _, _, hwfR, hndR, _, _, _, _, _, _, _, _, _, _, _, _, _, hchR,
    _, _, _, hmem⟩
  have hch : LiveLctxChainMemSafe H nodes dyn.head :=
    liveLctxChainMemSafe_mono_on
      (fun q o hrq hq => ⟨o, hSub.2.2.2 q o hrq hq, rfl, rfl, rfl, rfl⟩)
      (heapClosed_reach H_real _)
      (TwoZoneReach.root (by unfold rcSupp msLocRc rcUnit; simp only [↓reduceIte]; omega)) hchR
  dsimp only [lkLctxFindDeclFvarSpec]
  have ⟨he0, hns, hhdr⟩ : e ≠ 0#64 ∧ isTaggedScalar e = false ∧
      ∃ o, H e = some o ∧ o.hdr.tag.toNat = lkExprTag eE := by
    have fromC : ∀ {tag objs sc}, LkTwoZoneCtor H LkPersistMap.empty e tag objs sc →
        tag = lkExprTag eE →
        e ≠ 0#64 ∧ isTaggedScalar e = false ∧
          ∃ o, H e = some o ∧ o.hdr.tag.toNat = lkExprTag eE := fun hc htag => by
      rcases hc with ⟨h0, hns, ⟨o, ho, ht, _, _⟩ | ⟨_, hp, _⟩⟩
      · exact ⟨h0, hns, o, ho, ht.trans htag⟩
      · cases hp
    cases eE with
    | bvar _ | fvar _ | mvar _ | sort _ | lit _ => rcases he with ⟨_, hc, _⟩; exact fromC hc rfl
    | const _ _ | app _ _ | mdata _ _ => rcases he with ⟨_, _, hc, _⟩; exact fromC hc rfl
    | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ =>
      rcases he with ⟨_, _, _, hc, _⟩; exact fromC hc rfl
    | letE _ _ _ _ _ => rcases he with ⟨_, _, _, _, hc, _⟩; exact fromC hc rfl
  rw [ite_eq_right (by intro h; rcases h with h | h | h
                       · exact cfg.tc8Ne h
                       · exact he0 h
                       · exact absurd h (by rw [hns]; decide))]
  obtain ⟨o, ho, htag⟩ := hhdr
  obtain ⟨Fo, hmO⟩ := lkLiveHeapInv_obj_sep hinv ho
  dsimp only [LkHeapObj.atPtr] at hmO
  refine ⟨o.hdr, _, by fperm hmO, ?_⟩
  by_cases hfv : o.hdr.tag ≠ 1#8
  · rw [ite_eq_left hfv]
    exact hQ 0#64 (fun h => absurd rfl h)
  · rw [ite_eq_right hfv]
    have htag1 : o.hdr.tag.toNat = 1 := by
      have : o.hdr.tag = 1#8 := Decidable.of_not_not hfv; rw [this]; rfl
    have heFvar : ∃ fid, eE = .fvar fid := by
      cases eE <;> simp only [lkExprTag] at htag <;> first | exact ⟨_, rfl⟩ | omega
    obtain ⟨fid, rfl⟩ := heFvar
    obtain ⟨fidp, hcF, hfid⟩ := he
    obtain ⟨_, _, _, _, _, hmF⟩ := liveCtor_sep hinv hcF
    rw [array64_cons, array64_nil] at hmF
    refine ⟨fidp, _, by fperm hmF, ?_⟩
    dsimp only [lkLctxFindDeclSpec]
    have hfid0 : fidp ≠ 0#64 := by
      cases fid with
      | anonymous => rw [hfid]; decide
      | str _ _ => rcases hfid with ⟨_, _, hc, _⟩; exact hc.1
      | num _ _ => rcases hfid with ⟨_, _, hc, _⟩; exact hc.1
    rw [ite_eq_right (by intro h; rcases h with h | h
                         · exact cfg.tc8Ne h
                         · exact hfid0 h)]
    obtain ⟨nds, hchAt, hall⟩ := liveLctxChainMemSafe_to_chainAt hinv hch
    have hLctxM : ∃ Rctx,
        (lkLocalCtxMem (cfg.tc + 8#64) dyn.head dyn.numIdx cfg.pool ⋆ Rctx) m := by
      unfold msTcFixedMem lkTypeCheckerMem at hmem
      exact ⟨_, by fperm hmem⟩
    obtain ⟨Rctx, hRctx⟩ := hLctxM
    refine ⟨LiveNatIn H, fid, dyn.head, dyn.numIdx, cfg.pool, nds, Rctx,
      lkNatPairCompat_of_liveHeapInv hinv hmpzB, lkNameMemAt_det_of_wf hwf,
      liveNameIn_to_lkNameMemAt hinv hfid, hRctx, hchAt, ?_⟩
    refine hQ (lkLctxChainLookup fid.hash fid nds) fun hne => ?_
    have hmemL : ∃ nd' ∈ nds, lkLctxChainLookup fid.hash fid nds = nd'.declPtr := by
      clear hall hchAt
      induction nds with
      | nil => simp [lkLctxChainLookup] at hne
      | cons a rest ih =>
        unfold lkLctxChainLookup at hne ⊢
        by_cases hh : a.hashVal = fid.hash
        · rw [ite_eq_left hh] at hne ⊢
          by_cases hb : (a.fvarName == fid) = true
          · rw [ite_eq_left hb]; exact ⟨a, List.mem_cons_self, rfl⟩
          · rw [ite_eq_right hb] at hne ⊢
            obtain ⟨x, hx, heq⟩ := ih hne
            exact ⟨x, List.mem_cons_of_mem _ hx, heq⟩
        · rw [ite_eq_right hh] at hne ⊢
          obtain ⟨x, hx, heq⟩ := ih hne
          exact ⟨x, List.mem_cons_of_mem _ hx, heq⟩
    obtain ⟨nd', hnd', heq⟩ := hmemL
    rw [heq]; exact ⟨nd'.fvarName, (hall nd' hnd').2.2.1⟩

end

/-! ## 2. Private Binding Loop & Validation Helpers -/

private theorem lkExprListLiveBvr_exists {H : LkHeapMap} :
    ∀ {ptrs : List (BitVec 64)}, (∀ p ∈ ptrs, ∃ eE, LiveExprIn H p eE) →
      ∃ es : List LkExpr, es.length = ptrs.length ∧ LkExprListLiveBvr H es ptrs
  | [], _ => ⟨[], rfl, trivial⟩
  | p :: rest, hall => by
    obtain ⟨eE, he⟩ := hall p List.mem_cons_self
    obtain ⟨es, hlen, hrest⟩ :=
      lkExprListLiveBvr_exists (fun q hq => hall q (List.mem_cons_of_mem _ hq))
    exact ⟨eE :: es, by simp [hlen], he, hrest⟩

private theorem lkExprListLiveBvr_take {H : LkHeapMap} :
    ∀ {es : List LkExpr} {ps : List (BitVec 64)} (k : Nat),
      LkExprListLiveBvr H es ps → LkExprListLiveBvr H (es.take k) (ps.take k)
  | _, _, 0, _ => trivial
  | [], [], _ + 1, _ => trivial
  | _ :: _, _ :: _, k + 1, ⟨h1, h2⟩ => ⟨h1, lkExprListLiveBvr_take k h2⟩
  | [], _ :: _, _ + 1, h => False.elim h
  | _ :: _, [], _ + 1, h => False.elim h

private theorem lkExprListLiveBvr_mono {H H' : LkHeapMap} (hle : H ⊆_heap H') :
    ∀ {es : List LkExpr} {ps : List (BitVec 64)},
      LkExprListLiveBvr H es ps → LkExprListLiveBvr H' es ps
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨h1, h2⟩ =>
    ⟨liveExprIn_mono_on hle.to_on (fun _ _ _ _ => trivial) trivial h1,
     lkExprListLiveBvr_mono hle h2⟩
  | [], _ :: _, h => False.elim h
  | _ :: _, [], h => False.elim h

private theorem scalarToBytes_i8_b (u : BitVec 8) :
    scalarToBytes i8 u = [u.toNat.toUInt8] := by
  have hall : ∀ b : BitVec 8, scalarToBytes i8 b = [b.toNat.toUInt8] := by decide
  exact hall u

private theorem msReach_validateList_ok {cfg rawBase extInv H R A F d k m} {Q : Post [i32]}
    (hm : SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H R A F d k m) :
    ∀ (ps : List (BitVec 64)), (∀ p ∈ ps, ∃ eE, LiveExprIn H p eE) →
      (∀ r, Q (r, ()) m) → lkLctxValidateFvarsList (cfg.tc + 8#64) ps m Q
  | [], _, hQ => hQ 1#32
  | p :: rest, hall, hQ => by
    dsimp only [lkLctxValidateFvarsList]
    obtain ⟨eE, he⟩ := hall p List.mem_cons_self
    refine msReach_lctxFindDeclFvar_spec hm he fun dp _ => ?_
    by_cases hdp : dp = 0#64
    · rw [ite_eq_left hdp]; exact hQ 0#32
    · rw [ite_eq_right hdp]
      exact msReach_validateList_ok hm rest (fun q hq => hall q (List.mem_cons_of_mem _ hq)) hQ

private theorem msReach_validateFvars_spec {cfg rawBase extInv H R A_base F_base A F data sz cap
    capB ptrs d k m} {Q : Post [i32]} {X : XPost}
    (htok : ObjVecTok A_base F_base data sz cap capB ptrs A F)
    (hm : SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H R A F d k m)
    (hptrs : ∀ p ∈ ptrs, ∃ eE, LiveExprIn H p eE)
    (hQ : ∀ r, Q (r, ()) m) :
    lkLctxValidateFvarsSpec (cfg.tc + 8#64, sz, data, ()) m Q X := by
  dsimp only [lkLctxValidateFvarsSpec]
  rw [ite_eq_right cfg.tc8Ne]
  by_cases hsz0 : sz = 0#64
  · rw [ite_eq_left hsz0]; exact hQ 1#32
  · rw [ite_eq_right hsz0]
    by_cases hd0 : data = 0#64
    · rw [ite_eq_left hd0]; exact hQ 0#32
    · rw [ite_eq_right hd0]
      obtain ⟨Rarr, hRarr⟩ := msReach_objVec_array64 htok hm hd0
      have hlen : ptrs.length = sz.toNat := htok.1.symm
      have hfit : ptrs.length * 8 < 2 ^ 64 := by
        have := htok.2.1; have := htok.2.2.1; omega
      exact ⟨ptrs, Rarr, hlen, hfit, hRarr, msReach_validateList_ok hm ptrs hptrs hQ⟩

private theorem array64_split_take_b (p : BitVec 64) :
    ∀ (xs : List (BitVec 64)) (k : Nat), k ≤ xs.length → 8 * xs.length < 2 ^ 64 →
      array64 p xs =
        (array64 p (xs.take k) ⋆ array64 (p + BitVec.ofNat 64 (k * 8)) (xs.drop k)) := by
  intro xs; induction xs generalizing p with
  | nil =>
    intro k hk _; simp at hk; subst hk; simp [array64]; funext m; rw [emp_sep]
  | cons a rest ih =>
    intro k hk hfit
    cases k with
    | zero =>
      simp only [List.take_zero, List.drop_zero, show BitVec.ofNat 64 (0 * 8) = 0#64 from rfl,
        BitVec.add_zero, array64_nil]
      funext m; rw [emp_sep]
    | succ k' =>
      simp only [List.take_succ_cons, List.drop_succ_cons, array64_cons]
      simp only [List.length_cons] at hk hfit
      have hsub := ih (p + 8) k' (by omega) (by omega)
      rw [hsub]
      have haddr : p + 8 + BitVec.ofNat 64 (k' * 8) = p + BitVec.ofNat 64 ((k' + 1) * 8) := by
        rw [BitVec.add_assoc]; congr 1
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat, show (8 : BitVec 64).toNat = 8 from rfl]
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
      rw [haddr]; funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

private theorem array64_det_b (p : BitVec 64) :
    ∀ {xs : List (BitVec 64)} {m1 m2 : Mem 64}, array64 p xs m1 → array64 p xs m2 → m1 = m2
  | [], _, _, h1, h2 => by
    simp only [array64_nil] at h1 h2
    exact (emp_iff.mp h1).trans (emp_iff.mp h2).symm
  | x :: rest, m1, m2, h1, h2 => by
    simp only [array64_cons] at h1 h2
    obtain ⟨a1, b1, rfl, _, ha1, hb1⟩ := sep_iff.mp h1
    obtain ⟨a2, b2, rfl, _, ha2, hb2⟩ := sep_iff.mp h2
    have ha : a1 = a2 := ha1.symm.trans ha2
    have hb : b1 = b2 := array64_det_b (p + 8#64) hb1 hb2
    rw [ha, hb]

private theorem lkExprMkBinderExtSpec_eq_b (tag : Nat) (seed : BitVec 32) :
    UnivAlgLctxWpBase.lkExprMkBinderExtSpec tag seed =
      UnivAlgExprWpBase.lkExprMkBinderExtSpec tag seed := rfl

private theorem lkExprMkLetExtSpec_eq_b :
    UnivAlgLctxWpBase.lkExprMkLetExtSpec = UnivAlgExprWpBase.lkExprMkLetExtSpec := rfl

private theorem liveNameIn_liveObjAt_b {H : LkHeapMap} {p : BitVec 64} {nm : LkName}
    (h : LiveNameIn H p nm) : LkLiveObjAtH H p := by
  cases nm with
  | anonymous => rw [h]; exact Or.inr (Or.inl (by decide))
  | str _ _ =>
    rcases h with ⟨_, _, hc, _⟩
    exact hc.2.2.elim (fun ⟨o, ho, _⟩ => Or.inr (Or.inr ⟨o, ho⟩)) (fun ⟨_, hp, _⟩ => nomatch hp)
  | num _ _ =>
    rcases h with ⟨_, _, hc, _⟩
    exact hc.2.2.elim (fun ⟨o, ho, _⟩ => Or.inr (Or.inr ⟨o, ho⟩)) (fun ⟨_, hp, _⟩ => nomatch hp)

private theorem msReach_lctxFindDecl_on_alg {cfg H0_sub H0 H ext F_rest dyn ngPfx ngIdx nodes}
    {R_tot : BitVec 64 → Nat} {fidp : BitVec 64} {fid : LkName} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hsub0 : ∀ p o, H0_sub p = some o → H0 p = some o) (hmpzB0 : LkHeapMpzBoundWf H0_sub)
    (hle0 : H0 ⊆_heap H)
    (hSt : LkAlgHeapInvLe cfg.M H R_tot)
    (hch0 : LiveLctxChainMemSafe H0_sub nodes dyn.head)
    (hfid0S : LiveNameIn H0_sub fidp fid)
    (hm : (LkTwoZoneExtInv cfg.rt H LkPersistMap.empty ext ⋆
      (msTcFixedMem cfg dyn ngPfx ngIdx ⋆ F_rest)) m)
    (hQ : ∀ dp, (dp ≠ 0#64 → ∃ fid', LiveLctxEntryMemSafe H0_sub dp fid' ∧
        LiveLctxEntryMemSafe H dp fid' ∧
        HeapReach H (fun q => q = dyn.head) dp) → Q (dp, ()) m) :
    lkLctxFindDeclSpec (cfg.tc + 8#64, fidp, ()) m Q X := by
  classical
  let H_sub_k : LkHeapMap := fun p => if (H0_sub p).isSome then H p else none
  have hSubK : ∀ p o, H_sub_k p = some o → H p = some o := fun p o hp => by
    unfold H_sub_k at hp; split at hp; exact hp; cases hp
  have hLe0K : H0_sub ⊆_heap H_sub_k := fun p o0 _ h0 => by
    obtain ⟨o, ho, hr⟩ := hle0 p o0 trivial (hsub0 p o0 h0)
    exact ⟨o, by dsimp only [H_sub_k]; rw [h0]; exact ho, hr⟩
  have hSubKLe : H_sub_k ⊆_heap H := fun p o _ hp => ⟨o, hSubK p o hp, rfl, rfl, rfl, rfl⟩
  have hwfK : LkHeapWf H_sub_k := fun p o hp => hSt.1 p o (hSubK p o hp)
  have hmpzBK : LkHeapMpzBoundWf H_sub_k := fun p o a s d ls c hp hpay => by
    unfold H_sub_k at hp; split at hp
    · rename_i hSome
      obtain ⟨o0, ho0⟩ := Option.isSome_iff_exists.mp hSome
      obtain ⟨o1, ho1, hpe, _⟩ := hle0 p o0 trivial (hsub0 p o0 ho0)
      rw [ho1] at hp; injection hp with hEq; subst hEq
      exact hmpzB0 p o0 a s d ls c ho0 (hpe.symm.trans hpay)
    · cases hp
  have hinvK := lkLiveHeapInv_of_sub (lkTwoZoneExt_to_liveHeapInv hm hSt.2.2.2.2.2.1) hSubK
  have hchK : LiveLctxChainMemSafe H_sub_k nodes dyn.head :=
    liveLctxChainMemSafe_mono_on hLe0K.to_on (fun _ _ _ _ => trivial) trivial hch0
  have hfidK : LiveNameIn H_sub_k fidp fid :=
    liveNameIn_mono_on hLe0K.to_on (fun _ _ _ _ => trivial) trivial hfid0S
  dsimp only [lkLctxFindDeclSpec]
  have hfid0 : fidp ≠ 0#64 := by
    cases fid with
    | anonymous => rw [hfidK]; decide
    | str _ _ => rcases hfidK with ⟨_, _, hc, _⟩; exact hc.1
    | num _ _ => rcases hfidK with ⟨_, _, hc, _⟩; exact hc.1
  rw [ite_eq_right (fun h => h.elim cfg.tc8Ne hfid0)]
  obtain ⟨nds, hchAt, hall⟩ := liveLctxChainMemSafe_to_chainAt hinvK hchK
  have hLctxM : ∃ Rctx,
      (lkLocalCtxMem (cfg.tc + 8#64) dyn.head dyn.numIdx cfg.pool ⋆ Rctx) m := by
    unfold msTcFixedMem lkTypeCheckerMem at hm; exact ⟨_, by fperm hm⟩
  obtain ⟨Rctx, hRctx⟩ := hLctxM
  refine ⟨LiveNatIn H_sub_k, fid, dyn.head, dyn.numIdx, cfg.pool, nds, Rctx,
    lkNatPairCompat_of_liveHeapInv hinvK hmpzBK, lkNameMemAt_det_of_wf hwfK,
    liveNameIn_to_lkNameMemAt hinvK hfidK, hRctx, hchAt, ?_⟩
  refine hQ (lkLctxChainLookup fid.hash fid nds) fun hne => ?_
  have hmemL : ∃ nd' ∈ nds, lkLctxChainLookup fid.hash fid nds = nd'.declPtr := by
    clear hall hchAt
    induction nds with
    | nil => simp [lkLctxChainLookup] at hne
    | cons a rest ih =>
      unfold lkLctxChainLookup at hne ⊢
      by_cases hh : a.hashVal = fid.hash
      · rw [ite_eq_left hh] at hne ⊢
        by_cases hb : (a.fvarName == fid) = true
        · rw [ite_eq_left hb]; exact ⟨a, List.mem_cons_self, rfl⟩
        · rw [ite_eq_right hb] at hne ⊢
          obtain ⟨x, hx, heq⟩ := ih hne; exact ⟨x, List.mem_cons_of_mem _ hx, heq⟩
      · rw [ite_eq_right hh] at hne ⊢
        obtain ⟨x, hx, heq⟩ := ih hne; exact ⟨x, List.mem_cons_of_mem _ hx, heq⟩
  obtain ⟨nd', hnd', heq⟩ := hmemL
  have hBack : H_sub_k ⊆_heap H0_sub := fun p o _ hp => by
    unfold H_sub_k at hp; split at hp
    · rename_i hSome
      obtain ⟨o0, ho0⟩ := Option.isSome_iff_exists.mp hSome
      obtain ⟨o1, ho1, hpe, hte, hoe, hce⟩ := hle0 p o0 trivial (hsub0 p o0 ho0)
      rw [ho1] at hp; injection hp with hEq; subst hEq
      exact ⟨o0, ho0, hpe.symm, hte.symm, hoe.symm, hce.symm⟩
    · cases hp
  have hentK := (hall nd' hnd').2.2.1
  rw [heq]
  exact ⟨nd'.fvarName,
    liveLctxEntryMemSafe_mono_on hBack.to_on (fun _ _ _ _ => trivial) trivial hentK,
    liveLctxEntryMemSafe_mono_on hSubKLe.to_on (fun _ _ _ _ => trivial) trivial hentK,
    heapReach_mono_le_sub hSubKLe _ (hall nd' hnd').2.2.2⟩

private theorem lkAlgLe_hasLooseBVar_b {M : Nat} {rt curR idx : BitVec 64} {H : LkHeapMap}
    {R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop} {curE : LkExpr} {m : Mem 64}
    {Q : Post [i32]} {X : XPost}
    (hSt : LkAlgHeapInvLe M H R) (hcur : LiveExprIn H curR curE) (hnb : LkExprNatsBound curE)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r m', (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m' → Q (r, ()) m') :
    lkExprHasLooseBVarHeapSpec (rt, curR, idx, ()) m Q X := by
  have hBcur :=
    liveExprIn_natsBound_mpzOnReach hSt.1 hSt.2.2.2.2.1 hcur (hSt.2.2.1 curR curE hcur).2 hnb
  let H_e := lkHeapReachPart H (Eq curR)
  have hSubE : LkHeapStrictSub H_e H (Eq curR) := lkHeapReachPart_strictSub hBcur
  have hpayWf : ∀ p o, H p = some o → o.pay.Wf o.hdr o.cap := by
    obtain ⟨_, _, _, _, _, _, _, hwfO, _, _, _⟩ := lkAlgRc_split_multiHeap hm
    exact hwfO
  let H_x := lkExprSubHeap H_e
  have hSubX : ∀ p o, H_x p = some o → H p = some o := fun p o hp =>
    hSubE.1 p o (lkExprSubHeap_sub p o hp)
  have hmpzX : LkHeapMpzBoundWf H_x := lkExprSubHeap_mpzBound hSubE.2.1
  obtain ⟨regs, live, addrsH, mR, Fsub, hndH, hdomH, hwfH, hwfOH, hmMH, hmSub, _, hRep⟩ :=
    lkAlgLe_split_multiHeap_sub hSt.1 hSubX hmpzX hm
  have hcurE : LiveExprIn H_x curR curE :=
    lkExprSubHeap_liveExpr (liveExprIn_of_strictSub hSubE (TwoZoneReach.root rfl) hcur)
  have htcX : LkHeapTcWf M H_x := lkExprSubHeap_tcWf hSubE hSt.1 hSt.2.1 hpayWf hSt.2.2.1
  exact ⟨M, H_x, addrsH, Fsub, curE, regs, live, mR, hndH, hdomH, hwfH, hwfOH, htcX,
    hmMH, hmSub, hcurE, fun res regs' m' _ hm' _ => hQ res m' (hRep regs' m' hm')⟩

private theorem msReach_binding_loop_ok {cfg H0_sub H0 ext F_mid F dyn ngPfx ngIdx
    nodes data} {ptrs : List (BitVec 64)} {es0 : List LkExpr}
    {R_pin1 : BitVec 64 → Nat} {isLam remDead : Bool}
    (hsub0 : ∀ p o, H0_sub p = some o → H0 p = some o) (hmpzB0 : LkHeapMpzBoundWf H0_sub)
    (hch0 : LiveLctxChainMemSafe H0_sub nodes dyn.head)
    (hfit : 8 * ptrs.length < 2 ^ 64)
    (hExtFr : LkExtFramed ext (msTcFixedMem cfg dyn ngPfx ngIdx ⋆ F_mid ⋆ F))
    (hFarr : ∀ mF, F mF → data ≠ 0#64 → ∃ Rf, (array64 data ptrs ⋆ Rf) mF)
    (hFsplit : ∀ (j : Nat), j ≤ ptrs.length → data ≠ 0#64 →
      ∃ F_sub : Mem 64 → Prop,
        (∀ m0, F m0 → (array64 data (ptrs.take j) ⋆ F_sub) m0) ∧
        (∀ m0, (array64 data (ptrs.take j) ⋆ F_sub) m0 → F m0))
    (hPin : LkStrongPinBase H0 R_pin1)
    (hBvr0 : LkExprListLiveBvr H0_sub es0 ptrs) (hesLen : es0.length = ptrs.length) :
    ∀ (k : Nat) (Hk : LkHeapMap) (curR : BitVec 64) (curE : LkExpr) (mk : Mem 64)
      {Q : Post [i64]},
      k ≤ ptrs.length → (k ≠ 0 → data ≠ 0#64) →
      H0 ⊆_heap Hk →
      LkAlgHeapInvLe cfg.M Hk (rcAdd1 R_pin1 curR) →
      LiveExprIn Hk curR curE → LkExprNatsBound curE →
      (LkTwoZoneExtInv cfg.rt Hk LkPersistMap.empty ext ⋆
        (msTcFixedMem cfg dyn ngPfx ngIdx ⋆ F_mid ⋆ F)) mk →
      (∀ res H' m', LkHeapLeOn (HeapReach Hk (rcSupp R_pin1)) Hk H' →
        LkAlgHeapInvLe cfg.M H' (if res = 0#64 then R_pin1 else rcAdd1 R_pin1 res) →
        (LkTwoZoneExtInv cfg.rt H' LkPersistMap.empty ext ⋆
          (msTcFixedMem cfg dyn ngPfx ngIdx ⋆ F_mid ⋆ F)) m' →
        (res ≠ 0#64 → ∃ rE, LiveExprIn H' res rE ∧ LkExprNatsBound rE) → Q (res, ()) m') →
      lkLctxMkBindingLoopExtSpec lkExprAbstractLeSpec lkExprHasLooseBVarHeapSpec
        lkExprLowerLooseBVarsLeSpec cfg.rt (cfg.tc + 8#64) cfg.pool data isLam
          remDead k curR mk Q := by
  intro k; induction k with
  | zero =>
    intro Hk curR curE mk Q _ _ _ hSt hcur hcurNb hm hQ
    dsimp only [lkLctxMkBindingLoopExtSpec]
    have hcur0 : curR ≠ 0#64 := liveExprIn_ne_zero hcur
    exact hQ curR Hk mk (LkHeapLeOn.refl _ Hk) (by rw [ite_eq_right hcur0]; exact hSt) hm
      (fun _ => ⟨curE, hcur, hcurNb⟩)
  | succ k ih =>
    intro Hk curR curE mk Q hkLe hneData hLe0 hSt hcur hcurNb hm hQ
    dsimp only [lkLctxMkBindingLoopExtSpec]
    have hdNe : data ≠ 0#64 := hneData (Nat.succ_ne_zero k)
    have hArrM : ∃ Rarr, (array64 data ptrs ⋆ Rarr) mk := by
      obtain ⟨m1, m2, rfl, hd, hm1, hm2⟩ := sep_iff.mp (by fperm hm : (F ⋆ _) mk)
      obtain ⟨Rf, hRf⟩ := hFarr m1 hm1 hdNe
      exact ⟨Rf ⋆ _, by
        have h0 : ((array64 data ptrs ⋆ Rf) ⋆ _) (m1 ∪ m2) :=
          sep_iff.mpr ⟨m1, m2, rfl, hd, hRf, hm2⟩
        fperm h0⟩
    obtain ⟨Rarr, hRarr⟩ := hArrM
    have hkLt : k < ptrs.length := by omega
    obtain ⟨Rf0, hRf0⟩ := array64_frame_rd64 hRarr k hkLt
    have haddrK : data + BitVec.ofNat 64 k * 8#64 = data + BitVec.ofNat 64 (k * 8) := by
      congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, show (8#64 : BitVec 64).toNat = 8 from rfl]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [← haddrK] at hRf0
    let fv := ptrs[k]'hkLt
    have hSub0Le : H0_sub ⊆_heap H0 := fun p o _ hp => ⟨o, hsub0 p o hp, rfl, rfl, rfl, rfl⟩
    have hBvr0Real : LkExprListLiveBvr H0 es0 ptrs := lkExprListLiveBvr_mono hSub0Le hBvr0
    have hfvLive0 : ∃ fvE, LiveExprIn H0_sub fv fvE := by
      have aux : ∀ {es : List LkExpr} {ps : List (BitVec 64)} (i : Nat) (hi : i < ps.length),
          LkExprListLiveBvr H0_sub es ps → ∃ eE, LiveExprIn H0_sub (ps[i]'hi) eE := by
        intro es; induction es with
        | nil => intro ps i hi h; cases ps with | nil => cases hi | cons _ _ => cases h
        | cons e er ihe =>
          intro ps i hi h; cases ps with
          | nil => cases hi
          | cons p pr =>
            cases i with
            | zero => exact ⟨e, h.1⟩
            | succ i' => exact ihe i' (by simp at hi; omega) h.2
      exact aux k hkLt hBvr0
    obtain ⟨fvE, hfvE0⟩ := hfvLive0
    have hfvE : LiveExprIn Hk fv fvE :=
      liveExprIn_mono_on (hSub0Le.trans hLe0).to_on (fun _ _ _ _ => trivial) trivial hfvE0
    have hfvNe0 : fv ≠ 0#64 := liveExprIn_ne_zero hfvE
    have hinvK := lkTwoZoneExt_to_liveHeapInv hm hSt.2.2.2.2.2.1
    have hfvTagM : ∃ hdr : LeanObjHdr, isTaggedScalar fv = false ∧ hdr.tag.toNat = lkExprTag fvE ∧
        ∃ Rh, (LeanObjHdr.bytesRep.atPtr fv hdr ⋆ Rh) mk := by
      have fromC : ∀ {tag objs sc}, LkTwoZoneCtor Hk LkPersistMap.empty fv tag objs sc →
          tag = lkExprTag fvE → ∃ hdr : LeanObjHdr, isTaggedScalar fv = false ∧
            hdr.tag.toNat = lkExprTag fvE ∧ ∃ Rh, (LeanObjHdr.bytesRep.atPtr fv hdr ⋆ Rh) mk :=
        fun hc ht => by
          obtain ⟨hdr, Rh, ht8, _, _, hmC⟩ := liveCtor_sep hinvK hc
          exact ⟨hdr, hc.2.1, ht8.trans ht, _, by fperm hmC⟩
      cases fvE with
      | bvar _ | fvar _ | mvar _ | sort _ | lit _ => rcases hfvE with ⟨_, hc, _⟩; exact fromC hc rfl
      | const _ _ | app _ _ | mdata _ _ => rcases hfvE with ⟨_, _, hc, _⟩; exact fromC hc rfl
      | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ =>
        rcases hfvE with ⟨_, _, _, hc, _⟩; exact fromC hc rfl
      | letE _ _ _ _ _ => rcases hfvE with ⟨_, _, _, _, hc, _⟩; exact fromC hc rfl
    obtain ⟨fvHdr, hfvNs, hfvTag, RhFv, hRhFv⟩ := hfvTagM
    refine ⟨fv, Rf0, hRf0, ?_⟩
    rw [ite_eq_right (by intro h; rcases h with h | h; exact hfvNe0 h; rw [hfvNs] at h; cases h)]
    dsimp only [lkObjTagSpec]; rw [ite_eq_right (by rw [hfvNs]; decide)]
    refine ⟨fvHdr, RhFv, hRhFv, ?_⟩
    have hFail : ∀ (Hcur : LkHeapMap) (mcur : Mem 64),
        LkHeapLeOn (HeapReach Hk (rcSupp R_pin1)) Hk Hcur →
        LkAlgHeapInvLe cfg.M Hcur (rcAdd1 R_pin1 curR) →
        (LkTwoZoneExtInv cfg.rt Hcur LkPersistMap.empty ext ⋆
          (msTcFixedMem cfg dyn ngPfx ngIdx ⋆ F_mid ⋆ F)) mcur →
        lkDecExtCoreSpec (cfg.rt, curR, ()) mcur (fun _ m' => Q (0#64, ()) m')
          (fun _ _ _ _ => False) := fun Hcur mcur hleCur hStCur hmCur =>
      lkAlgLe_dec hExtFr hStCur hmCur fun _ H' m' hle' _ hSt' hm' =>
        have hfpK := liveFootprint_reach hSt.2.1 (fun q hq =>
          hSt.2.2.2.2.2.2.2 q (rcSupp_sub_add1 R_pin1 curR q hq))
        hQ 0#64 H' m' (hleCur.trans (hle'.anti (heapReach_of_heapLeOn ⟨hfpK.2, hfpK.1⟩ hleCur
          (fun _ h => TwoZoneReach.root h)))) (by rw [ite_eq_left rfl]; exact hSt') hm'
          (fun h => absurd rfl h)
    by_cases hftag : fvHdr.tag.setWidth 32 ≠ 1#32
    · rw [ite_eq_left hftag]; exact hFail Hk mk (LkHeapLeOn.refl _ Hk) hSt hm
    · rw [ite_eq_right hftag]
      have htag1 : fvHdr.tag.toNat = 1 := by
        have h1 : fvHdr.tag.setWidth 32 = 1#32 := Decidable.of_not_not hftag
        have htn := congrArg BitVec.toNat h1
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := fvHdr.tag.isLt; omega)] at htn
        exact htn
      have hfvIsFvar : ∃ fid, fvE = .fvar fid := by
        cases fvE <;> simp only [lkExprTag] at hfvTag <;> first | exact ⟨_, rfl⟩ | omega
      obtain ⟨fid, rfl⟩ := hfvIsFvar
      obtain ⟨fidp, hcFv0, hfid0S⟩ := hfvE0
      have hcFv : LkTwoZoneCtor Hk LkPersistMap.empty fv 1 [fidp]
          (scalarToBytes i64 (LkExpr.fvar fid).data) :=
        lkTwoZoneCtor_monoOn (hSub0Le.trans hLe0).to_lkHeapMonoOn trivial hcFv0
      obtain ⟨_, _, _, _, _, hmFv⟩ := liveCtor_sep hinvK hcFv
      rw [array64_cons, array64_nil] at hmFv
      have hfv0 : fv + 8#64 + ((0#32).setWidth 64 <<< 3) = fv + 8#64 := by simp
      refine ⟨fidp, _, by rw [hfv0]; fperm hmFv, ?_⟩
      refine msReach_lctxFindDecl_on_alg hsub0 hmpzB0 hLe0 hSt hch0 hfid0S
        (by fperm hm : (LkTwoZoneExtInv cfg.rt Hk LkPersistMap.empty ext ⋆
          (msTcFixedMem cfg dyn ngPfx ngIdx ⋆ (F_mid ⋆ F))) mk) fun decl hdecl => ?_
      by_cases hd0 : decl = 0#64
      · rw [ite_eq_left hd0]; exact hFail Hk mk (LkHeapLeOn.refl _ Hk) hSt hm
      · rw [ite_eq_right hd0]
        obtain ⟨fid', hent0, hent, _⟩ := hdecl hd0
        have hRunAbs : ∀ {Ha : LkHeapMap} {Ra : BitVec 64 → Nat} {ep : BitVec 64} {eE : LkExpr}
            {ma : Mem 64} {Qa : Post [i64]},
            H0 ⊆_heap Ha → LkAlgHeapInvLe cfg.M Ha Ra → LiveExprIn Ha ep eE →
            (LkTwoZoneExtInv cfg.rt Ha LkPersistMap.empty ext ⋆
              (msTcFixedMem cfg dyn ngPfx ngIdx ⋆ F_mid ⋆ F)) ma →
            (∀ r H' m', Ha ⊆_heap H' →
              LkAlgHeapInvLe cfg.M H' (if r = 0#64 then Ra else rcAdd1 Ra r) →
              (LkTwoZoneExtInv cfg.rt H' LkPersistMap.empty ext ⋆
                (msTcFixedMem cfg dyn ngPfx ngIdx ⋆ F_mid ⋆ F)) m' →
              (r ≠ 0#64 → LiveExprIn H' r (eE.abstractPure 0 (es0.take k))) → Qa (r, ()) m') →
            lkExprAbstractLeSpec (cfg.rt, cfg.pool, ep, BitVec.ofNat 64 k, data, ()) ma Qa
              (fun _ _ _ _ => False) := by
          intro Ha Ra ep eE ma Qa hLeA hStA heA hmA hQa
          dsimp only [lkExprAbstractLeSpec]
          obtain ⟨F_sub, hFto, hFfrom⟩ := hFsplit k (by omega) hdNe
          let F_restA : Mem 64 → Prop := msTcFixedMem cfg dyn ngPfx ngIdx ⋆ F_mid ⋆ F_sub
          have hFrA : LkExtFramed ext (array64 data (ptrs.take k) ⋆ F_restA) :=
            fun q c hq m0 hm0 => by
              apply hExtFr q c hq m0
              dsimp only [F_restA] at hm0
              have h1 := sep_mono (P := array64 data (ptrs.take k) ⋆ F_sub) hFfrom (by fperm hm0)
              fperm h1
          have hmA' : (LkTwoZoneExtInv cfg.rt Ha LkPersistMap.empty ext ⋆
              array64 data (ptrs.take k) ⋆ F_restA) ma := by
            dsimp only [F_restA]
            have h1 := sep_mono (P := F) hFto (by fperm hmA); fperm h1
          have hBvrA := lkExprListLiveBvr_take k (lkExprListLiveBvr_mono hLeA hBvr0Real)
          refine ⟨cfg.M, Ha, Ra, ext, eE, es0.take k, ptrs.take k, F_restA,
            hFrA, hStA, heA, hBvrA, by simp [hesLen, Nat.min_eq_left (by omega : k ≤ ptrs.length),
              BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)],
            by simp [Nat.min_eq_left (by omega : k ≤ ptrs.length)]; omega, hmA',
            fun r H' m' hle' hSt' hm' hr => hQa r H' m' hle' hSt' (by
              dsimp only [F_restA] at hm'
              have h1 := sep_mono (P := array64 data (ptrs.take k) ⋆ F_sub) hFfrom (by fperm hm')
              fperm h1) hr⟩
        have hSub0K : H0_sub ⊆_heap Hk := hSub0Le.trans hLe0
        rcases hent0 with ⟨idxp, dfidp, unp, typ, _, un, tyE, bi, hcD0, _, _, hun0, hty0⟩ |
            ⟨idxp, dfidp, unp, typ, valp, _, un, tyE, valE, hcD0, _, _, hun0, hty0, hval0⟩
        · -- cdecl (tag 0)!
          have hunNb : LkNameNatsBound un := liveNameIn_to_natsBound hmpzB0 hun0
          have htyNb : LkExprNatsBound tyE := liveExprIn_to_natsBound hmpzB0 hty0
          have hcD := lkTwoZoneCtor_monoOn hSub0K.to_lkHeapMonoOn trivial hcD0
          have hun := liveNameIn_mono_on hSub0K.to_on (fun _ _ _ _ => trivial) trivial hun0
          have hty := liveExprIn_mono_on hSub0K.to_on (fun _ _ _ _ => trivial) trivial hty0
          obtain ⟨dhdr, _, hdTag, _, _, hmD⟩ := liveCtor_sep hinvK hcD
          have h16 : decl + 8#64 + 8 = decl + 16#64 := by rw [BitVec.add_assoc]; rfl
          have h24 : decl + 16#64 + 8 = decl + 24#64 := by rw [BitVec.add_assoc]; rfl
          have h32 : decl + 24#64 + 8 = decl + 32#64 := by rw [BitVec.add_assoc]; rfl
          have h40 : decl + BitVec.ofNat 64 (8 + [idxp, dfidp, unp, typ].length * 8) =
              decl + 40#64 := rfl
          rw [array64_cons, array64_cons, array64_cons, array64_cons, array64_nil,
            h16, h24, h32, h40, ← scalarToBytes_i8_b bi.toU8] at hmD
          have hd24 : decl + 8#64 + ((2#32).setWidth 64 <<< 3) = decl + 24#64 := by
            rw [BitVec.add_assoc]; rfl
          have hd32 : decl + 8#64 + ((3#32).setWidth 64 <<< 3) = decl + 32#64 := by
            rw [BitVec.add_assoc]; rfl
          refine ⟨unp, _, by rw [hd24]; fperm hmD, typ, _, by rw [hd32]; fperm hmD, ?_⟩
          dsimp only [lkObjTagSpec]; rw [ite_eq_right (by rw [hcD.2.1]; decide)]
          refine ⟨dhdr, _, by fperm hmD, ?_⟩
          have hdTag0 : dhdr.tag.setWidth 32 ≠ 1#32 := by
            intro h; have htn := congrArg BitVec.toNat h
            rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := dhdr.tag.isLt; omega),
              hdTag] at htn
            exact absurd htn (by decide)
          rw [ite_eq_right hdTag0]
          refine hRunAbs hLe0 hSt hty hm fun atype H1 m1 hle1 hSt1 hm1 hatype => ?_
          by_cases ha0 : atype = 0#64
          · rw [ite_eq_left ha0]; rw [ite_eq_left ha0] at hSt1
            exact hFail H1 m1 hle1.to_on hSt1 hm1
          · rw [ite_eq_right ha0]; rw [ite_eq_right ha0] at hSt1
            have hbiM : ∃ Rbi,
                (cell (t := i8) (decl + 8#64 + (32#32).setWidth 64) bi.toU8 ⋆ Rbi) m1 := by
              have hinv1 := lkTwoZoneExt_to_liveHeapInv hm1 hSt1.2.2.2.2.2.1
              have hcD1 := lkTwoZoneCtor_monoOn hle1.to_lkHeapMonoOn trivial hcD
              obtain ⟨_, _, _, _, _, hmD1⟩ := liveCtor_sep hinv1 hcD1
              rw [h40, ← scalarToBytes_i8_b bi.toU8,
                show bytes (decl + 40#64) (scalarToBytes i8 bi.toU8) =
                  cell (t := i8) (decl + 40#64) bi.toU8 from rfl] at hmD1
              have hd40 : decl + 8#64 + (32#32).setWidth 64 = decl + 40#64 := by
                rw [BitVec.add_assoc]; rfl
              refine ⟨_, by rw [hd40]; fperm hmD1⟩
            obtain ⟨Rbi, hRbi⟩ := hbiM
            refine ⟨bi.toU8, Rbi, hRbi, ?_⟩
            have hun1 : LiveNameIn H1 unp un :=
              liveNameIn_mono_on hle1.to_on (fun _ _ _ _ => trivial) trivial hun
            have hunLive1 : LkLiveObjAtH H1 unp := liveNameIn_liveObjAt_b hun1
            refine lkAlgLe_inc hSt1 hunLive1 hm1 fun m2 hle12 hSt2 hm2 => ?_
            have hEqSwap : rcAdd1 (rcAdd1 (rcAdd1 R_pin1 curR) atype) unp =
                rcAdd1 (rcAdd1 (rcAdd1 R_pin1 unp) atype) curR := by
              funext q; simp only [rcAdd1]; omega
            have hle02 : Hk ⊆_heap H1.incAtN unp 1 := hle1.trans hle12
            have hun2 := liveNameIn_mono_on hle02.to_on (fun _ _ _ _ => trivial) trivial hun
            have hat2 :=
              liveExprIn_mono_on hle12.to_on (fun _ _ _ _ => trivial) trivial (hatype ha0)
            have hatNb := lkExprNatsBound_abstractPure_live htyNb (hatype ha0)
            have hcur2 := liveExprIn_mono_on hle02.to_on (fun _ _ _ _ => trivial) trivial hcur
            have hEqIf1 : (if isLam then 6 else 7) = (if !isLam then 7 else 6) := by
              cases isLam <;> rfl
            have hEqIf2 : (if isLam then 29#32 else 31#32) = (if !isLam then 31#32 else 29#32) := by
              cases isLam <;> rfl
            rw [hEqIf1, hEqIf2, lkExprMkBinderExtSpec_eq_b]
            exact lkAlgLe_expr_mk_binder (!isLam) hExtFr lkPinBase_empty (lkHeapPin_empty _)
              (fun _ => Nat.zero_le _) (hEqSwap ▸ hSt2) hun2 hat2 hcur2 hm2
              fun nextR H3 m3 _ hle23 _ hSt3 hm3 hnext => by
                dsimp only
                have hleK3 : LkHeapLeOn (HeapReach Hk (rcSupp R_pin1)) Hk H3 :=
                  hle02.to_on.trans (hle23.anti (fun _ h => heapReach_of_heapLe_l hle02 h))
                by_cases hn0 : nextR = 0#64
                · rw [ite_eq_left hn0]; rw [ite_eq_left hn0] at hSt3
                  exact hQ 0#64 H3 m3 hleK3 (by rw [ite_eq_left rfl]; exact hSt3) hm3
                    (fun h => absurd rfl h)
                · rw [ite_eq_right hn0]; rw [ite_eq_right hn0] at hSt3
                  obtain ⟨hle23', hNextE⟩ := hnext hn0
                  have hleK3' : Hk ⊆_heap H3 := hle02.trans hle23'
                  have hNextNb : LkExprNatsBound
                      (if !isLam = true then .forallE un (tyE.abstractPure 0 (es0.take k)) curE bi
                       else .lam un (tyE.abstractPure 0 (es0.take k)) curE bi) := by
                    cases isLam <;> exact ⟨hunNb, hatNb, hcurNb⟩
                  exact ih H3 nextR _ m3 (by omega) (fun _ => hdNe) (hLe0.trans hleK3') hSt3 hNextE
                    hNextNb hm3 fun res H' m' hle3' hSt' hm' hres =>
                      hQ res H' m' (hleK3'.to_on.trans (hle3'.anti (fun _ h =>
                        heapReach_of_heapLe_l hleK3' h))) hSt' hm' hres
        · -- ldecl (tag 1)!
          have hunNb : LkNameNatsBound un := liveNameIn_to_natsBound hmpzB0 hun0
          have htyNb : LkExprNatsBound tyE := liveExprIn_to_natsBound hmpzB0 hty0
          have hvalNb : LkExprNatsBound valE := liveExprIn_to_natsBound hmpzB0 hval0
          have hcD := lkTwoZoneCtor_monoOn hSub0K.to_lkHeapMonoOn trivial hcD0
          have hun := liveNameIn_mono_on hSub0K.to_on (fun _ _ _ _ => trivial) trivial hun0
          have hty := liveExprIn_mono_on hSub0K.to_on (fun _ _ _ _ => trivial) trivial hty0
          have hval := liveExprIn_mono_on hSub0K.to_on (fun _ _ _ _ => trivial) trivial hval0
          obtain ⟨dhdr, _, hdTag, _, _, hmD⟩ := liveCtor_sep hinvK hcD
          have h16 : decl + 8#64 + 8 = decl + 16#64 := by rw [BitVec.add_assoc]; rfl
          have h24 : decl + 16#64 + 8 = decl + 24#64 := by rw [BitVec.add_assoc]; rfl
          have h32 : decl + 24#64 + 8 = decl + 32#64 := by rw [BitVec.add_assoc]; rfl
          rw [array64_cons, array64_cons, array64_cons, array64_cons, array64_cons, array64_nil,
            h16, h24, h32] at hmD
          have hd24 : decl + 8#64 + ((2#32).setWidth 64 <<< 3) = decl + 24#64 := by
            rw [BitVec.add_assoc]; rfl
          have hd32 : decl + 8#64 + ((3#32).setWidth 64 <<< 3) = decl + 32#64 := by
            rw [BitVec.add_assoc]; rfl
          refine ⟨unp, _, by rw [hd24]; fperm hmD, typ, _, by rw [hd32]; fperm hmD, ?_⟩
          dsimp only [lkObjTagSpec]; rw [ite_eq_right (by rw [hcD.2.1]; decide)]
          refine ⟨dhdr, _, by fperm hmD, ?_⟩
          have hdTag1 : dhdr.tag.setWidth 32 = 1#32 := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := dhdr.tag.isLt; omega)]
            exact hdTag
          rw [ite_eq_left hdTag1]
          have hContLet : ∀ (keep : BitVec 32) (m7 : Mem 64),
              (LkTwoZoneExtInv cfg.rt Hk LkPersistMap.empty ext ⋆
                (msTcFixedMem cfg dyn ngPfx ngIdx ⋆ F_mid ⋆ F)) m7 →
              (if keep ≠ 0#32 then
                lkExprAbstractLeSpec (cfg.rt, cfg.pool, typ, BitVec.ofNat 64 k, data, ()) m7
                  (fun (atype, ()) m8 =>
                    if atype = 0#64 then
                      lkDecExtCoreSpec (cfg.rt, curR, ()) m8 (fun _ m9 => Q (0#64, ()) m9)
                        (fun _ _ _ _ => False)
                    else
                      lkCtorGetSpec (decl, 4#32, ()) m8
                        (fun (dval, ()) m9 =>
                          lkExprAbstractLeSpec
                            (cfg.rt, cfg.pool, dval, BitVec.ofNat 64 k, data, ()) m9
                            (fun (aval, ()) m10 =>
                              if aval = 0#64 then
                                lkDecExtCoreSpec (cfg.rt, atype, ()) m10
                                  (fun _ m11 => lkDecExtCoreSpec (cfg.rt, curR, ()) m11
                                    (fun _ m12 => Q (0#64, ()) m12) (fun _ _ _ _ => False))
                                  (fun _ _ _ _ => False)
                              else
                                lkIncSpec (unp, ()) m10
                                  (fun () m11 =>
                                    lkExprMkLetExtSpec
                                      (cfg.rt, unp, atype, aval, curR, 0#32, ()) m11
                                      (fun (nextR, ()) m12 =>
                                        if nextR = 0#64 then Q (0#64, ()) m12
                                        else lkLctxMkBindingLoopExtSpec lkExprAbstractLeSpec
                                          lkExprHasLooseBVarHeapSpec lkExprLowerLooseBVarsLeSpec
                                          cfg.rt (cfg.tc + 8#64) cfg.pool data isLam
                                            remDead k nextR m12 Q)
                                      (fun _ _ _ _ => False))
                                  (fun _ _ _ _ => False))
                            (fun _ _ _ _ => False))
                        (fun _ _ _ _ => False))
                  (fun _ _ _ _ => False)
               else
                lkExprLowerLooseBVarsLeSpec (cfg.rt, curR, 1#64, 1#64, ()) m7
                  (fun (nextR, ()) m8 =>
                    if nextR = 0#64 then
                      lkDecExtCoreSpec (cfg.rt, curR, ()) m8 (fun _ m9 => Q (0#64, ()) m9)
                        (fun _ _ _ _ => False)
                    else
                      lkDecExtCoreSpec (cfg.rt, curR, ()) m8
                        (fun _ m9 => lkLctxMkBindingLoopExtSpec lkExprAbstractLeSpec
                          lkExprHasLooseBVarHeapSpec lkExprLowerLooseBVarsLeSpec
                          cfg.rt (cfg.tc + 8#64) cfg.pool data isLam remDead k nextR m9 Q)
                        (fun _ _ _ _ => False))
                  (fun _ _ _ _ => False)) := by
            intro keep m7 hm7
            by_cases hkeep : keep ≠ 0#32
            · rw [ite_eq_left hkeep]
              refine hRunAbs hLe0 hSt hty hm7 fun atype H1 m8 hle1 hSt1 hm8 hatype => ?_
              dsimp only
              by_cases ha0 : atype = 0#64
              · rw [ite_eq_left ha0]; rw [ite_eq_left ha0] at hSt1
                exact hFail H1 m8 hle1.to_on hSt1 hm8
              · rw [ite_eq_right ha0]; rw [ite_eq_right ha0] at hSt1
                have hvalM : ∃ Rv,
                    (cell64 (decl + 8#64 + ((4#32).setWidth 64 <<< 3)) valp ⋆ Rv) m8 := by
                  have hinv1 := lkTwoZoneExt_to_liveHeapInv hm8 hSt1.2.2.2.2.2.1
                  have hcD1 := lkTwoZoneCtor_monoOn hle1.to_lkHeapMonoOn trivial hcD
                  obtain ⟨_, _, _, _, _, hmD1⟩ := liveCtor_sep hinv1 hcD1
                  rw [array64_cons, array64_cons, array64_cons, array64_cons, array64_cons,
                    array64_nil, h16, h24, h32,
                    show decl + 32#64 + 8 = decl + 40#64 by rw [BitVec.add_assoc]; rfl] at hmD1
                  have hd40 : decl + 8#64 + ((4#32).setWidth 64 <<< 3) = decl + 40#64 := by
                    rw [BitVec.add_assoc]; rfl
                  refine ⟨_, by rw [hd40]; fperm hmD1⟩
                obtain ⟨Rv, hRv⟩ := hvalM
                refine ⟨valp, Rv, hRv, ?_⟩
                have hval1 := liveExprIn_mono_on hle1.to_on (fun _ _ _ _ => trivial) trivial hval
                refine hRunAbs (hLe0.trans hle1) hSt1 hval1 hm8
                  fun aval H2 m10 hle12 hSt2 hm10 haval => ?_
                dsimp only
                have hle02 := hle1.trans hle12
                by_cases hv0 : aval = 0#64
                · rw [ite_eq_left hv0]; rw [ite_eq_left hv0] at hSt2
                  refine lkAlgLe_dec hExtFr hSt2 hm10 fun _ H3 m11 hle23 _ hSt3 hm11 => ?_
                  refine lkAlgLe_dec hExtFr hSt3 hm11 fun _ H4 m12 hle34 _ hSt4 hm12 => ?_
                  have hfpK := liveFootprint_reach hSt.2.1 (fun q hq =>
                    hSt.2.2.2.2.2.2.2 q (rcSupp_sub_add1 R_pin1 curR q hq))
                  have hleK3 : LkHeapLeOn (HeapReach Hk (rcSupp R_pin1)) Hk H3 :=
                    hle02.to_on.trans (hle23.anti (fun q hq => heapReach_mono_root
                      (fun x hx => by simp only [rcSupp, rcAdd1] at hx ⊢; omega) q
                      (heapReach_of_heapLe_l hle02 hq)))
                  have hleK4 : LkHeapLeOn (HeapReach Hk (rcSupp R_pin1)) Hk H4 :=
                    hleK3.trans (hle34.anti (heapReach_of_heapLeOn ⟨hfpK.2, hfpK.1⟩ hleK3
                      (fun _ h => TwoZoneReach.root h)))
                  exact hQ 0#64 H4 m12 hleK4 (by rw [ite_eq_left rfl]; exact hSt4) hm12
                    (fun h => absurd rfl h)
                · rw [ite_eq_right hv0]; rw [ite_eq_right hv0] at hSt2
                  have hun2 := liveNameIn_mono_on hle02.to_on (fun _ _ _ _ => trivial) trivial hun
                  have hunLive2 : LkLiveObjAtH H2 unp := liveNameIn_liveObjAt_b hun2
                  refine lkAlgLe_inc hSt2 hunLive2 hm10 fun m11 hle23 hSt3 hm11 => ?_
                  have hEqSwap : rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R_pin1 curR) atype) aval) unp =
                      rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R_pin1 unp) atype) aval) curR := by
                    funext q; simp only [rcAdd1]; omega
                  have hle03 := hle02.trans hle23
                  have hun3 := liveNameIn_mono_on hle03.to_on (fun _ _ _ _ => trivial) trivial hun
                  have hat3 := liveExprIn_mono_on (hle12.trans hle23).to_on
                    (fun _ _ _ _ => trivial) trivial (hatype ha0)
                  have hav3 :=
                    liveExprIn_mono_on hle23.to_on (fun _ _ _ _ => trivial) trivial (haval hv0)
                  have hatNb := lkExprNatsBound_abstractPure_live htyNb (hatype ha0)
                  have havNb := lkExprNatsBound_abstractPure_live hvalNb (haval hv0)
                  have hcur3 := liveExprIn_mono_on hle03.to_on (fun _ _ _ _ => trivial) trivial hcur
                  rw [lkExprMkLetExtSpec_eq_b]
                  exact lkAlgLe_expr_mk_let (nd := false) hExtFr lkPinBase_empty (lkHeapPin_empty _)
                    (fun _ => Nat.zero_le _) (hEqSwap ▸ hSt3) hun3 hat3 hav3 hcur3 hm11
                    fun nextR H4 m12 _ hle34 _ hSt4 hm12 hnext => by
                      dsimp only
                      have hleK4 : LkHeapLeOn (HeapReach Hk (rcSupp R_pin1)) Hk H4 :=
                        hle03.to_on.trans (hle34.anti (fun _ h => heapReach_of_heapLe_l hle03 h))
                      by_cases hn0 : nextR = 0#64
                      · rw [ite_eq_left hn0]; rw [ite_eq_left hn0] at hSt4
                        exact hQ 0#64 H4 m12 hleK4 (by rw [ite_eq_left rfl]; exact hSt4) hm12
                          (fun h => absurd rfl h)
                      · rw [ite_eq_right hn0]; rw [ite_eq_right hn0] at hSt4
                        obtain ⟨hle34', hNextE⟩ := hnext hn0
                        have hleK4' : Hk ⊆_heap H4 := hle03.trans hle34'
                        have hNextNb : LkExprNatsBound
                            (.letE un (tyE.abstractPure 0 (es0.take k))
                              (valE.abstractPure 0 (es0.take k)) curE false) :=
                          ⟨hunNb, hatNb, havNb, hcurNb⟩
                        exact ih H4 nextR _ m12 (by omega) (fun _ => hdNe) (hLe0.trans hleK4') hSt4
                          hNextE hNextNb hm12 fun res H' m' hle4' hSt' hm' hres =>
                            hQ res H' m' (hleK4'.to_on.trans (hle4'.anti (fun _ h =>
                              heapReach_of_heapLe_l hleK4' h))) hSt' hm' hres
            · rw [ite_eq_right hkeep]
              dsimp only [lkExprLowerLooseBVarsLeSpec]
              refine ⟨cfg.M, Hk, rcAdd1 R_pin1 curR, ext, curE,
                msTcFixedMem cfg dyn ngPfx ngIdx ⋆ F_mid ⋆ F, hExtFr, hSt, hcur, hm7,
                fun nextR H8 m8 hPin8 hSt8 hm8 hnext => ?_⟩
              by_cases hn0 : nextR = 0#64
              · rw [ite_eq_left hn0]; rw [ite_eq_left hn0] at hSt8
                exact hFail H8 m8 hPin8.1.to_on hSt8 hm8
              · rw [ite_eq_right hn0]; rw [ite_eq_right hn0] at hSt8
                have hEqSwap :
                    rcAdd1 (rcAdd1 R_pin1 curR) nextR = rcAdd1 (rcAdd1 R_pin1 nextR) curR := by
                  funext q; simp only [rcAdd1]; omega
                have hNextNb := lkExprNatsBound_lowerLooseBVarsPure_live hcurNb (hnext hn0)
                refine lkAlgLe_dec_strongPin hExtFr hPin (hLe0.trans hPin8.1)
                  (fun q => by unfold rcAdd1; omega) (hEqSwap ▸ hSt8) hm8
                  fun _ H9 m9 hLe09 hle89 hSt9 hm9 => ?_
                have hleK9 : LkHeapLeOn (HeapReach Hk (rcSupp R_pin1)) Hk H9 :=
                  hPin8.1.to_on.trans (hle89.anti (fun q hq => heapReach_mono_root
                    (fun x hx => by simp only [rcSupp, rcAdd1] at hx ⊢; omega) q
                    (heapReach_of_heapLe_l hPin8.1 hq)))
                have hNext9 : LiveExprIn H9 nextR (curE.lowerLooseBVarsPure 1 1) :=
                  liveExprIn_mono_on hle89 (heapClosed_reach H8 _)
                    (TwoZoneReach.root (by simp only [rcSupp, rcAdd1, ↓reduceIte]; omega))
                    (hnext hn0)
                have hfpK := liveFootprint_reach hSt.2.1 (fun q hq =>
                  hSt.2.2.2.2.2.2.2 q (rcSupp_sub_add1 R_pin1 curR q hq))
                exact ih H9 nextR _ m9 (by omega) (fun _ => hdNe) hLe09 hSt9 hNext9 hNextNb hm9
                  fun res H' m' hle9' hSt' hm' hres =>
                    hQ res H' m' (hleK9.trans (hle9'.anti (heapReach_of_heapLeOn ⟨hfpK.2, hfpK.1⟩
                      hleK9 (fun _ h => TwoZoneReach.root h)))) hSt' hm' hres
          by_cases hrem : remDead = true
          · rw [ite_eq_left hrem]
            refine lkAlgLe_hasLooseBVar_b hSt hcur hcurNb hm fun has0 m7 hm7 => ?_
            by_cases h2 : has0 = 2#32
            · rw [ite_eq_left h2]; exact hFail Hk m7 (LkHeapLeOn.refl _ Hk) hSt hm7
            · rw [ite_eq_right h2]; exact hContLet has0 m7 hm7
          · rw [ite_eq_right hrem]; exact hContLet 1#32 mk hm

private theorem msReach_lctxMkBinding_spec {cfg rawBase extInv H R A_base F_base A F data sz cap
    capB ptrs body bodyE flags d k m} {Q : Post [i64]} {X : XPost}
    (htok : ObjVecTok A_base F_base data sz cap capB ptrs A F)
    (hm : SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H R A F d k m)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hptrs : ∀ p ∈ ptrs, ∃ eE, LiveExprIn H p eE)
    (hbody : LiveExprIn H body bodyE) (_hRbody : RcReachMs cfg.R_env R H body)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H' (if r = 0#64 then R else rcAdd1 R r)
        A F d k m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') :
    sfMsMkBindingLeSpec (cfg.rt, cfg.tc + 8#64, sz, data, body, flags, ()) m Q X := by
  dsimp only [sfMsMkBindingLeSpec, lkLctxMkBindingExtSpec]
  have hb0 : body ≠ 0#64 := liveExprIn_ne_zero hbody
  rw [ite_eq_right (fun h => h.elim cfg.tc8Ne hb0)]
  refine msReach_validateFvars_spec htok hm hptrs fun ok => ?_
  by_cases hok0 : ok = 0#32
  · rw [ite_eq_left hok0]
    exact hQ 0#64 H m (msStep_refl _ _ _) (by rw [ite_eq_left rfl]; exact hm)
      (fun h => absurd rfl h)
  · rw [ite_eq_right hok0]
    rcases hm with ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
      nodes, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
      hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3,
      hlen, hch, hlp, hng, hngIdx, hmem⟩
    let A_base0 := allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)
    let ext := allocMapUnion A_base0 A
    let F_mid : Mem 64 → Prop := cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt
    let R_tot0 := fun q => (msLocRc dyn cs R_pin ngPfx q + R_ext q) + rcFull cfg.R_env R q
    have hPoolM : ∃ Rp, (cell64 (cfg.tc + 8#64 + 16#64) cfg.pool ⋆ Rp) m := by
      unfold msTcFixedMem lkTypeCheckerMem lkLocalCtxMem at hmem; exact ⟨_, by fperm hmem⟩
    obtain ⟨Rp, hRp⟩ := hPoolM
    refine ⟨cfg.pool, Rp, hRp, ?_⟩
    have hLe0 : LkAlgHeapInvLe cfg.M H_real R_tot0 :=
      ⟨hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive⟩
    have hB0 : LkHeapMpzBoundWfOnReach H_real (rcSupp R_tot0) :=
      lkHeapStrictSub_to_mpzOnReach hSub hmpzLe
    have hbodyNb : LkExprNatsBound bodyE := liveExprIn_to_natsBound hSub.2.1 hbody
    have hbodyR : LiveExprIn H_real body bodyE := liveExprIn_mono (lkHeapStrictSub_le hSub) hbody
    have hch0 : LiveLctxChainMemSafe H nodes dyn.head :=
      liveLctxChainMemSafe_mono_on
        (fun q o hrq hq => ⟨o, hSub.2.2.2 q o hrq hq, rfl, rfl, rfl, rfl⟩)
        (heapClosed_reach H_real _)
        (TwoZoneReach.root (by unfold rcSupp msLocRc rcUnit; simp only [↓reduceIte]; omega))
        hch
    obtain ⟨R_pin1, hRge, hPin, hStPin, _⟩ := lkAlgLe_strongPin_init hLe0
    have hExtFr0 := msReachEx_extFramed (cfg := cfg) (H_real := H_real) (dyn := dyn)
      (ngPfx := ngPfx) (ngIdx := ngIdx) hRaw (extFramed hmExt) hcsWf hFr
    have hExtFr : LkExtFramed ext (msTcFixedMem cfg dyn ngPfx ngIdx ⋆ F_mid ⋆ Eq mF) :=
      fun q c hq m0 hm0 => hExtFr0 q c hq m0 (by dsimp only [F_mid] at hm0; fperm hm0)
    obtain ⟨es0, hesLen, hBvr0⟩ := lkExprListLiveBvr_exists hptrs
    have hBvr0Real := lkExprListLiveBvr_mono (lkHeapStrictSub_le hSub) hBvr0
    have hFarr : ∀ m0, Eq mF m0 → data ≠ 0#64 → ∃ Rf, (array64 data ptrs ⋆ Rf) m0 := by
      intro m0 hm0 hdNe; subst hm0
      obtain ⟨_, _, _, _, _, _, hFeq⟩ := htok.2.2.2.2 hdNe
      rw [hFeq] at hmF; unfold u64VecMem at hmF; exact ⟨_, by fperm hmF⟩
    have hfit : 8 * ptrs.length < 2 ^ 64 := by
      have := htok.1; have := htok.2.1; have := htok.2.2.1; omega
    have hFsplit : ∃ F_sub : Mem 64 → Prop,
        (∀ m0, Eq mF m0 → (array64 data ptrs ⋆ F_sub) m0) ∧
        (∀ m0, (array64 data ptrs ⋆ F_sub) m0 → Eq mF m0) := by
      by_cases hd0 : data = 0#64
      · obtain ⟨_, _, _, hptrs0, _, _⟩ := htok.2.2.2.1 hd0
        subst hptrs0; refine ⟨Eq mF, fun m0 hm0 => by rw [array64_nil, emp_sep]; exact hm0,
          fun m0 hm0 => by rw [array64_nil, emp_sep] at hm0; exact hm0⟩
      · obtain ⟨Rf, hRf⟩ := hFarr mF rfl hd0
        obtain ⟨m1, m2, hu, hd, hm1, hm2⟩ := sep_iff.mp hRf
        refine ⟨Eq m2, fun m0 hm0 => hm0 ▸ sep_iff.mpr ⟨m1, m2, hu, hd, hm1, rfl⟩,
          fun m0 hm0 => ?_⟩
        obtain ⟨ma, mb, hu', _, hma, hmb⟩ := sep_iff.mp hm0
        subst hmb; rw [← hu', ← hu, array64_det_b data hma hm1]
    obtain ⟨F_sub, hFto, hFfrom⟩ := hFsplit
    let F_restA : Mem 64 → Prop := msTcFixedMem cfg dyn ngPfx ngIdx ⋆ F_mid ⋆ F_sub
    have hFrA : LkExtFramed ext (array64 data ptrs ⋆ F_restA) :=
      fun q c hq m0 hm0 => by
        apply hExtFr q c hq m0; dsimp only [F_restA] at hm0
        have h1 := sep_mono (P := array64 data ptrs ⋆ F_sub) hFfrom (by fperm hm0); fperm h1
    have hmA' : (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty ext ⋆
        array64 data ptrs ⋆ F_restA) m := by
      dsimp only [F_restA, F_mid, ext, A_base0]
      have h1 := sep_mono (P := Eq mF) hFto (by fperm hmem); fperm h1
    dsimp only [lkExprAbstractLeSpec]
    refine ⟨cfg.M, H_real, R_pin1, ext, bodyE, es0, ptrs, F_restA,
      hFrA, hStPin, hbodyR, hBvr0Real, by rw [hesLen, htok.1], hfit, hmA',
      fun r0 H1 m2 hle01 hSt1 hm2 hr0 => ?_⟩
    have hm2U : (LkTwoZoneExtInv cfg.rt H1 LkPersistMap.empty ext ⋆
        (msTcFixedMem cfg dyn ngPfx ngIdx ⋆ F_mid ⋆ Eq mF)) m2 := by
      dsimp only [F_restA] at hm2
      have h1 := sep_mono (P := array64 data ptrs ⋆ F_sub) hFfrom (by fperm hm2); fperm h1
    by_cases hr00 : r0 = 0#64
    · rw [ite_eq_left hr00]; rw [ite_eq_left hr00] at hSt1
      have hLe1 : LkAlgHeapInvLe cfg.M H1 R_tot0 := lkAlgLe_weaken_R hRge hSt1
      have hB1 : LkHeapMpzBoundWfOnReach H1 (rcSupp R_tot0) :=
        lkHeapMpzBoundWfOnReach_of_leOn hLe1.1 hnd hLive hB0 (fun _ h => h) hle01.to_on
          hLe1.2.2.2.2.1
      let H1_sub := lkHeapReachPart H1 (rcSupp R_tot0)
      have hSub1 := lkHeapReachPart_strictSub hB1
      have hst01 : MsStep cfg.R_env R H H1_sub :=
        lkHeapStrictSub_msStep hSub hle01.to_on
          (fun q hq => by unfold rcSupp at hq ⊢; dsimp [R_tot0]; omega)
      exact hQ 0#64 H1_sub m2 hst01
        (msReachEx_repack_le extMono hmF hAF hFr hmExt hmEnv hRaw hdisjRE hdisjRC hdisjEC hdisjBA
          hnd hLive hcsWf hfl herr0 hlen hch hlp hng hngIdx hle01.to_on hLe1 hSub1
          (by dsimp only [F_mid, ext, A_base0] at hm2U; fperm hm2U)) (fun h => absurd rfl h)
    · rw [ite_eq_right hr00]; rw [ite_eq_right hr00] at hSt1
      have hFsplitEq : ∀ (j : Nat), j ≤ ptrs.length → data ≠ 0#64 →
          ∃ F_sub : Mem 64 → Prop,
            (∀ m0, Eq mF m0 → (array64 data (ptrs.take j) ⋆ F_sub) m0) ∧
            (∀ m0, (array64 data (ptrs.take j) ⋆ F_sub) m0 → Eq mF m0) := by
        intro j hj hdNe
        obtain ⟨Rf, hRf⟩ := hFarr mF rfl hdNe
        rw [array64_split_take_b data ptrs j hj hfit] at hRf
        obtain ⟨m1, m2, hu, hd, hm1, hm2⟩ := sep_iff.mp (by fperm hRf :
          (array64 data (ptrs.take j) ⋆
            (array64 (data + BitVec.ofNat 64 (j * 8)) (ptrs.drop j) ⋆ Rf)) mF)
        refine ⟨Eq m2, fun m0 hm0 => hm0 ▸ sep_iff.mpr ⟨m1, m2, hu, hd, hm1, rfl⟩,
          fun m0 hm0 => ?_⟩
        obtain ⟨ma, mb, hu', _, hma, hmb⟩ := sep_iff.mp hm0
        subst hmb; rw [← hu', ← hu, array64_det_b data hma hm1]
      have hneData : sz.toNat ≠ 0 → data ≠ 0#64 := fun hszNe hd0 => by
        obtain ⟨hsz0, _⟩ := htok.2.2.2.1 hd0; rw [hsz0] at hszNe; exact hszNe rfl
      have hr0Nb := lkExprNatsBound_abstractPure_live hbodyNb (hr0 hr00)
      exact msReach_binding_loop_ok hSub.1 hSub.2.1 hch0 hfit hExtFr hFarr hFsplitEq hPin
        hBvr0 hesLen sz.toNat H1 r0 _ m2 (by have := htok.1; omega) hneData hle01 hSt1
        (hr0 hr00) hr0Nb hm2U fun res H' m' hle1' hSt' hm' hres => by
          have hleTot : LkHeapLeOn (HeapReach H_real (rcSupp R_tot0)) H_real H' :=
            hle01.to_on.trans (hle1'.anti (fun q hq =>
              heapReach_of_heapLe_l hle01 (heapReach_mono_root (fun x hx =>
                Nat.lt_of_lt_of_le hx (hRge x)) q hq)))
          let R_tot' := if res = 0#64 then R_tot0 else rcAdd1 R_tot0 res
          have hRge' : ∀ q, R_tot' q ≤ (if res = 0#64 then R_pin1 else rcAdd1 R_pin1 res) q := by
            intro q; dsimp only [R_tot']; split
            · exact hRge q
            · unfold rcAdd1; have := hRge q; omega
          have hLe' : LkAlgHeapInvLe cfg.M H' R_tot' := lkAlgLe_weaken_R hRge' hSt'
          have hBbase : LkHeapMpzBoundWfOnReach H' (rcSupp R_tot0) :=
            lkHeapMpzBoundWfOnReach_of_leOn hLe'.1 hnd hLive hB0 (fun _ h => h) hleTot
              hLe'.2.2.2.2.1
          have hB' : LkHeapMpzBoundWfOnReach H' (rcSupp R_tot') := by
            dsimp only [R_tot']; by_cases hres0 : res = 0#64
            · rw [ite_eq_left hres0]; exact hBbase
            · rw [ite_eq_right hres0]
              obtain ⟨rE, hrE, hrNb⟩ := hres hres0
              exact lkHeapMpzBoundWfOnReach_rcAdd1 hBbase
                (liveExprIn_natsBound_mpzOnReach hLe'.1 hLe'.2.2.2.2.1 hrE
                  (hLe'.2.2.1 res rE hrE).2 hrNb)
          let H'_sub := lkHeapReachPart H' (rcSupp R_tot')
          have hSub' := lkHeapReachPart_strictSub hB'
          have hEqR := ms_rcAdd1_ite_eq (fun q => msLocRc dyn cs R_pin ngPfx q + R_ext q)
            cfg.R_env R res
          have hstTot : MsStep cfg.R_env R H H'_sub :=
            lkHeapStrictSub_msStep hSub hleTot (fun q hq => by
              unfold rcSupp at hq ⊢; dsimp only [R_tot']; split
              · dsimp only [R_tot0]; omega
              · unfold rcAdd1; dsimp only [R_tot0]; omega)
          exact hQ res H'_sub m' hstTot
            (msReachEx_repack_le extMono hmF hAF hFr hmExt hmEnv hRaw hdisjRE hdisjRC hdisjEC
              hdisjBA hnd hLive hcsWf hfl herr0 hlen hch hlp hng
              hngIdx hleTot (by rw [hEqR]; exact hLe') (by rw [hEqR]; exact hSub')
              (by dsimp only [F_mid, ext, A_base0] at hm'; fperm hm'))
            fun hres0 =>
              let ⟨rE, hrE, _⟩ := hres hres0
              ⟨rE, liveExprIn_mono_on
                (fun q o hrq hq => ⟨o, hSub'.2.2.2 q o hrq hq, rfl, rfl, rfl, rfl⟩)
                (heapClosed_reach H' _)
                (TwoZoneReach.root (by
                  dsimp only [R_tot']; rw [ite_eq_right hres0]; exact rcAdd1_self_pos _ res))
                hrE⟩

public section

/-- Part 2 (`lctxValidateFvars_ok`): real compiled `lk_lctx_validate_fvars` directly over
`SfTcMemSafeInvAtMemReachEx cfg rawBase extInv` inside `sfMpzBoundLeCompiledEnv Ψ`! -/
theorem msReach_lctxValidateFvars_ok {cfg rawBase extInv Ψ H R A_base F_base A F data sz cap capB
    ptrs d k m} {Q : Post [i32]}
    (htok : ObjVecTok A_base F_base data sz cap capB ptrs A F)
    (hm : SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H R A F d k m)
    (hptrs : ∀ p ∈ ptrs, ∃ eE, LiveExprIn H p eE)
    (hQ : ∀ r m', SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H R A F d k m' → Q (r, ()) m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_lctx_validate_fvars" [i64, i64, i64] [i32]
      (cfg.tc + 8#64, sz, data, ()) m Q (fun _ _ _ _ => False) :=
  sfMpzBoundLe_lift_full (sfFullCompiledTcEnv_algLctx Ψ).2.2.1 _ _ _ _
    (msReach_validateFvars_spec htok hm hptrs fun r => hQ r m hm)

/-- Part 2 (`lctxMkPi_ok`): real compiled `lk_lctx_mk_pi` (`Le` spec) directly over
`SfTcMemSafeInvAtMemReachEx cfg rawBase extInv` inside `sfMpzBoundLeCompiledEnv Ψ`! -/
theorem msReach_lctxMkPi_ok {cfg rawBase extInv Ψ H R A_base F_base A F data sz cap capB ptrs body
    bodyE remDead d k m} {Q : Post [i64]}
    (htok : ObjVecTok A_base F_base data sz cap capB ptrs A F)
    (hm : SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H R A F d k m)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hptrs : ∀ p ∈ ptrs, ∃ eE, LiveExprIn H p eE)
    (hbody : LiveExprIn H body bodyE) (_hRbody : RcReachMs cfg.R_env R H body)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H' (if r = 0#64 then R else rcAdd1 R r)
        A F d k m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_lctx_mk_pi" [i64, i64, i64, i64, i64, i32] [i64]
      (cfg.rt, cfg.tc + 8#64, sz, data, body, remDead, ()) m Q (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_extra (S := sfMsMkPiLeSpec) (by mem_extra_idx 28)
  dsimp only [sfMsMkPiLeSpec, lkLctxMkPiExtSpec]
  exact msReach_lctxMkBinding_spec (X := fun _ _ _ _ => False) htok hm
    (fun hle h => extMono hle h) (fun h => extFramed h) hptrs hbody _hRbody hQ

/-- Part 2 (`lctxMkLambda_ok`): real compiled `lk_lctx_mk_lambda` (`Le` spec) directly over
`SfTcMemSafeInvAtMemReachEx cfg rawBase extInv` inside `sfMpzBoundLeCompiledEnv Ψ`! -/
theorem msReach_lctxMkLambda_ok {cfg rawBase extInv Ψ H R A_base F_base A F data sz cap capB ptrs
    body bodyE remDead d k m} {Q : Post [i64]}
    (htok : ObjVecTok A_base F_base data sz cap capB ptrs A F)
    (hm : SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H R A F d k m)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hptrs : ∀ p ∈ ptrs, ∃ eE, LiveExprIn H p eE)
    (hbody : LiveExprIn H body bodyE) (_hRbody : RcReachMs cfg.R_env R H body)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H' (if r = 0#64 then R else rcAdd1 R r)
        A F d k m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_lctx_mk_lambda" [i64, i64, i64, i64, i64, i32] [i64]
      (cfg.rt, cfg.tc + 8#64, sz, data, body, remDead, ()) m Q (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_extra (S := sfMsMkLambdaLeSpec) (by mem_extra_idx 29)
  dsimp only [sfMsMkLambdaLeSpec, lkLctxMkLambdaExtSpec]
  exact msReach_lctxMkBinding_spec (X := fun _ _ _ _ => False) htok hm
    (fun hle h => extMono hle h) (fun h => extFramed h) hptrs hbody _hRbody hQ

end

-- Direct `#assert_std3` on 100% of public declarations!
#assert_std3 lkExprNatsBound_abstractPure_live
#assert_std3 lkExprNatsBound_lowerLooseBVarsPure_live
#assert_std3 msReach_buf_array64
#assert_std3 msReach_objVec_array64
#assert_std3 msReach_lctxFindDeclFvar_spec
#assert_std3 msReach_lctxValidateFvars_ok
#assert_std3 msReach_lctxMkPi_ok
#assert_std3 msReach_lctxMkLambda_ok

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart2Bind
