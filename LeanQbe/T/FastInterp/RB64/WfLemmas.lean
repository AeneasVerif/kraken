/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.RB64.Statements
public import LeanQbe.T.FastInterp.RB64.CompileLemmasCode
import LeanQbe.T.FastInterp.RB64.WfLemmasOp
import LeanQbe.T.FastInterp.RB64.SemLemmas
import LeanQbe.T.FastInterp.CodeAtLemmas
import LeanQbe.T.FastInterp.CodeLemmas
import LeanQbe.T.FastInterp.EnvRelLemmas

/-!
# Module Well-Formedness, Closure, `privOk`, and Slot Bounds (`WfLemmas`)

Proves the structural `RB64-PR3` contracts matching `LeanQbe.T.FastInterp.RB64.Statements`:
* `reqSlots_lt_of_compile`: `fnReqSlots (fnToTFlatFn fn) < 65536` for every `fn ∈ M.fns`.
* `compileModule_wf : CompileModuleWf` (`R.wf = true`, `R.closed = true`, `R.privOk = true`,
  `R.fnNames`, per-function `findFn` / `arity` / `retCount` / `privBase < numSlots < 65536`).
* `compileModule_fn_info`: full compiled function metadata and `RB64CodeAt` invariants for
  `CompileLemmas.lean`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.FastInterp.RB64

open LeanQbe.T
open LeanQbe.T.FastInterp
open LeanQbe.T.FastInterp.QbeToRB64

/-! ## 1. `tryWindow` / `fnPrivOkLoop` / `computeTargets` Structural Lemmas -/

/-- `W2'` 3-instruction prefix at local offset `k` of a function slice. -/
private def IsW2pAt (slice : Array RB64.Instr) (targets : Array Bool) (pb : Slot) (k : Nat) :
    Prop :=
  k + 3 ≤ slice.size ∧
  RB64.noInteriorTgt targets k 3 = true ∧
  ∃ (sext : Slot → Slot → RB64.Instr) (d sa sb : Slot),
    (sext = RB64.Instr.sextb ∨ sext = RB64.Instr.sexth ∨ sext = RB64.Instr.sextw) ∧
    d.toNat < pb.toNat ∧
    sa.toNat < pb.toNat ∧
    sb.toNat < pb.toNat ∧
    d ≠ sb ∧
    slice[k]? = some (sext d sa) ∧
    slice[k + 1]? = some (sext pb sb) ∧
    (slice[k + 2]? = some (.slt d d pb) ∨ slice[k + 2]? = some (.slt d pb d))

private def IsNormSext (pb : Slot) : RB64.Instr → Prop
  | .sextb d _ | .sexth d _ | .sextw d _ => d.toNat < pb.toNat
  | _ => False

private theorem matchSext?_isNormSext_eq {pb : Slot} {ins : RB64.Instr}
    {d a : Slot} {sh : UInt8} {m : UInt64} {lo hi : Int64}
    (hm : RB64.matchSext? ins = some (d, a, sh, m, lo, hi))
    (hn : IsNormSext pb ins) : d.toNat < pb.toNat := by
  cases ins with
  | sextb d' a' | sexth d' a' | sextw d' a' =>
    simp only [RB64.matchSext?, Option.some.injEq, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, _⟩; exact hn
  | _ => cases hm

private theorem tryWindow4_props {slice : Array RB64.Instr} {targets : Array Bool}
    {pb : Slot} {m len : Nat} {kind : WindowKind} {fis : List FastInterp.Instr}
    (h : RB64.tryWindow4 slice targets pb m = some (len, kind, fis)) :
    len = 4 ∧
    ∀ j, 1 ≤ j → j < len → ∀ hj : m + j < slice.size, ¬ IsNormSext pb (slice[m + j]'hj) := by
  dsimp only [RB64.tryWindow4] at h
  split at h
  · rename_i h4
    split at h
    · split at h
      · rename_i d a sh1 _ _ _ s b sh2 _ _ _ d1 x y d2 d3 h0 h1 h2 h3
        split at h
        · rename_i hcond
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
          have hlen : len = 4 := by
            split at h
            · simp only [Option.some.injEq, Prod.mk.injEq] at h; exact h.1.symm
            · split at h
              · simp only [Option.some.injEq, Prod.mk.injEq] at h; exact h.1.symm
              · cases h
          refine ⟨hlen, fun j hj1 hj2 hj hns => ?_⟩
          have hjcases : j = 1 ∨ j = 2 ∨ j = 3 := by omega
          rcases hjcases with rfl | rfl | rfl
          · have hlt := matchSext?_isNormSext_eq h1 hns
            have hpriv : pb.toNat ≤ s.toNat := hcond.1.2
            omega
          · rw [h2] at hns; exact hns
          · rw [h3] at hns; exact hns
        · cases h
      · cases h
    · cases h
  · cases h

private theorem tryWindow3_props {slice : Array RB64.Instr} {targets : Array Bool}
    {pb : Slot} {m len : Nat} {kind : WindowKind} {fis : List FastInterp.Instr}
    (h : RB64.tryWindow3 slice targets pb m = some (len, kind, fis)) :
    len = 3 ∧
    ∀ j, 1 ≤ j → j < len → ∀ hj : m + j < slice.size, ¬ IsNormSext pb (slice[m + j]'hj) := by
  dsimp only [RB64.tryWindow3] at h
  split at h
  · rename_i h3
    split at h
    · split at h
      · cases h
      · rename_i d0 a sh1 mask1 lo1 hi1 h0
        split at h
        · rename_i d1 d2 imm d3 d4 h1 h2
          split at h
          · simp only [Option.some.injEq, Prod.mk.injEq] at h
            refine ⟨h.1.symm, fun j hj1 hj2 hj hns => ?_⟩
            have : j = 1 ∨ j = 2 := by omega
            rcases this with rfl | rfl
            · rw [h1] at hns; exact hns
            · rw [h2] at hns; exact hns
          · cases h
        · split at h
          · cases h
          · rename_i s b sh2 _ _ _ h1
            split at h
            · cases h
            · rename_i hcond
              have hpriv : pb.toNat ≤ s.toNat := by
                cases hpf : decide (pb.toNat ≤ s.toNat) with
                | true => exact of_decide_eq_true hpf
                | false =>
                  exfalso; apply hcond
                  simp [hpf]
              split at h
              · rename_i d1 x y h2
                split at h
                · have hlen : len = 3 := by
                    split at h
                    · simp only [Option.some.injEq, Prod.mk.injEq] at h; exact h.1.symm
                    · split at h
                      · simp only [Option.some.injEq, Prod.mk.injEq] at h; exact h.1.symm
                      · cases h
                  refine ⟨hlen, fun j hj1 hj2 hj hns => ?_⟩
                  have : j = 1 ∨ j = 2 := by omega
                  rcases this with rfl | rfl
                  · have := matchSext?_isNormSext_eq h1 hns; omega
                  · rw [h2] at hns; exact hns
                · cases h
              · rename_i x y tgt h2
                split at h
                · simp only [Option.some.injEq, Prod.mk.injEq] at h
                  refine ⟨h.1.symm, fun j hj1 hj2 hj hns => ?_⟩
                  have : j = 1 ∨ j = 2 := by omega
                  rcases this with rfl | rfl
                  · have := matchSext?_isNormSext_eq h1 hns; omega
                  · rw [h2] at hns; exact hns
                · cases h
              · rename_i x y tgt h2
                split at h
                · simp only [Option.some.injEq, Prod.mk.injEq] at h
                  refine ⟨h.1.symm, fun j hj1 hj2 hj hns => ?_⟩
                  have : j = 1 ∨ j = 2 := by omega
                  rcases this with rfl | rfl
                  · have := matchSext?_isNormSext_eq h1 hns; omega
                  · rw [h2] at hns; exact hns
                · cases h
              · cases h
    · cases h
  · cases h

private theorem tryWindow2_props {slice : Array RB64.Instr} {targets : Array Bool}
    {pb : Slot} {m len : Nat} {kind : WindowKind} {fis : List FastInterp.Instr}
    (h : RB64.tryWindow2 slice targets pb m = some (len, kind, fis)) :
    len = 2 ∧
    ∀ j, 1 ≤ j → j < len → ∀ hj : m + j < slice.size, ¬ IsNormSext pb (slice[m + j]'hj) := by
  dsimp only [RB64.tryWindow2] at h
  split at h
  · rename_i h2
    split at h
    · split at h
      · rename_i d a sh mask lo hi d1 d2 imm _ h1
        split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          refine ⟨h.1.symm, fun j hj1 hj2 hj hns => ?_⟩
          have hj1' : j = 1 := by omega
          subst hj1'; rw [h1] at hns; exact hns
        · cases h
      · split at h
        · rename_i _ _ _ _ _ h1
          split at h
          · simp only [Option.some.injEq, Prod.mk.injEq] at h
            refine ⟨h.1.symm, fun j hj1 hj2 hj hns => ?_⟩
            have : j = 1 := by omega
            subst this; rw [h1] at hns; exact hns
          · cases h
        · rename_i _ _ _ _ _ h1
          split at h
          · split at h <;>
              (simp only [Option.some.injEq, Prod.mk.injEq] at h
               refine ⟨h.1.symm, fun j hj1 hj2 hj hns => ?_⟩
               have : j = 1 := by omega
               subst this; rw [h1] at hns; exact hns)
          · cases h
        · rename_i _ _ _ _ _ h1
          split at h
          · simp only [Option.some.injEq, Prod.mk.injEq] at h
            refine ⟨h.1.symm, fun j hj1 hj2 hj hns => ?_⟩
            have : j = 1 := by omega
            subst this; rw [h1] at hns; exact hns
          · cases h
        · rename_i _ _ _ _ _ h1
          split at h
          · simp only [Option.some.injEq, Prod.mk.injEq] at h
            refine ⟨h.1.symm, fun j hj1 hj2 hj hns => ?_⟩
            have : j = 1 := by omega
            subst this; rw [h1] at hns; exact hns
          · cases h
        · rename_i _ _ _ _ _ h1
          split at h
          · simp only [Option.some.injEq, Prod.mk.injEq] at h
            refine ⟨h.1.symm, fun j hj1 hj2 hj hns => ?_⟩
            have : j = 1 := by omega
            subst this; rw [h1] at hns; exact hns
          · cases h
        · rename_i _ _ _ _ _ h1
          split at h
          · simp only [Option.some.injEq, Prod.mk.injEq] at h
            refine ⟨h.1.symm, fun j hj1 hj2 hj hns => ?_⟩
            have : j = 1 := by omega
            subst this; rw [h1] at hns; exact hns
          · cases h
        · rename_i _ _ _ _ _ h1
          split at h
          · split at h
            · simp only [Option.some.injEq, Prod.mk.injEq] at h
              refine ⟨h.1.symm, fun j hj1 hj2 hj hns => ?_⟩
              have : j = 1 := by omega
              subst this; rw [h1] at hns; exact hns
            · cases h
          · cases h
        · rename_i _ _ _ _ _ h1
          split at h
          · simp only [Option.some.injEq, Prod.mk.injEq] at h
            refine ⟨h.1.symm, fun j hj1 hj2 hj hns => ?_⟩
            have : j = 1 := by omega
            subst this; rw [h1] at hns; exact hns
          · cases h
        · cases h
    · cases h
  · cases h

private theorem tryWindow_props {slice : Array RB64.Instr} {targets : Array Bool}
    {pb : Slot} {m len : Nat} {kind : WindowKind} {fis : List FastInterp.Instr}
    (h : RB64.tryWindow slice targets pb m = some (len, kind, fis)) :
    0 < len ∧
    ∀ j, 1 ≤ j → j < len → ∀ hj : m + j < slice.size, ¬ IsNormSext pb (slice[m + j]'hj) := by
  dsimp only [RB64.tryWindow] at h
  cases h4 : RB64.tryWindow4 slice targets pb m with
  | some r =>
    rw [h4] at h; injection h with heq; subst heq
    have hp := tryWindow4_props h4
    exact ⟨by omega, hp.2⟩
  | none =>
    rw [h4] at h
    cases h3 : RB64.tryWindow3 slice targets pb m with
    | some r =>
      rw [h3] at h; injection h with heq; subst heq
      have hp := tryWindow3_props h3
      exact ⟨by omega, hp.2⟩
    | none =>
      rw [h3] at h
      have hp := tryWindow2_props h
      exact ⟨by omega, hp.2⟩

private theorem tryWindow_of_isW2pAt {slice : Array RB64.Instr} {targets : Array Bool}
    {pb : Slot} {k : Nat} (hw : IsW2pAt slice targets pb k) :
    ∃ len kind fis, RB64.tryWindow slice targets pb k = some (len, kind, fis) ∧ 3 ≤ len := by
  dsimp only [RB64.tryWindow]
  cases h4 : RB64.tryWindow4 slice targets pb k with
  | some r =>
    rcases r with ⟨len, kind, fis⟩
    have hp := tryWindow4_props h4
    exact ⟨len, kind, fis, rfl, by omega⟩
  | none =>
    rcases hw with ⟨hk3, hno, sext, d, sa, sb, hsext, hd, hsa, hsb, hdsb, hs0, hs1, hs2⟩
    have h0 : slice[k]'(by omega) = sext d sa := by
      rw [Array.getElem?_eq_getElem (by omega)] at hs0; exact Option.some.inj hs0
    have h1 : slice[k + 1]'(by omega) = sext pb sb := by
      rw [Array.getElem?_eq_getElem (by omega)] at hs1; exact Option.some.inj hs1
    have hne : (d != sb) = true := bne_iff_ne.mpr hdsb
    have hpbLe : pb.toNat ≤ pb.toNat := Nat.le_refl _
    dsimp only [RB64.tryWindow3]
    simp only [hk3, ↓reduceDIte, hno, ↓reduceIte, h0, h1]
    rcases hs2 with hs2 | hs2
    · have h2 : slice[k + 2]'(by omega) = .slt d d pb := by
        rw [Array.getElem?_eq_getElem (by omega)] at hs2; exact Option.some.inj hs2
      rw [h2]
      rcases hsext with rfl | rfl | rfl <;>
        exact ⟨3, .w2p, _, by
          simp only [RB64.matchSext?, hd, hsa, hsb, hpbLe, hne, decide_true, bne_self_eq_false,
            beq_self_eq_true, Bool.not_true, Bool.false_or, Bool.and_true,
            Bool.false_eq_true, ↓reduceIte]
          rfl, Nat.le_refl _⟩
    · have h2 : slice[k + 2]'(by omega) = .slt d pb d := by
        rw [Array.getElem?_eq_getElem (by omega)] at hs2; exact Option.some.inj hs2
      rw [h2]
      have hdpb : (pb == d) = false := beq_false_of_ne (fun he => by
        have := congrArg UInt16.toNat he; omega)
      rcases hsext with rfl | rfl | rfl <;>
        exact ⟨3, .w2p, _, by
          simp only [RB64.matchSext?, hd, hsa, hsb, hpbLe, hne, hdpb, decide_true,
            bne_self_eq_false, beq_self_eq_true, Bool.not_true, Bool.false_or, Bool.and_true,
            Bool.false_eq_true, ↓reduceIte]
          rfl, Nat.le_refl _⟩

private theorem isW2pAt_isNormSext {slice : Array RB64.Instr} {targets : Array Bool}
    {pb : Slot} {k : Nat} (hw : IsW2pAt slice targets pb k) (hk : k < slice.size) :
    IsNormSext pb (slice[k]'hk) := by
  rcases hw with ⟨_, _, sext, d, sa, _, hsext, hd, _, _, _, hs0, _, _⟩
  have h0 : slice[k]'hk = sext d sa := by
    rw [Array.getElem?_eq_getElem hk] at hs0; exact Option.some.inj hs0
  rw [h0]
  rcases hsext with rfl | rfl | rfl <;> exact hd

private theorem fnPrivOkLoop_of_privSpec (fns : Array RB64.FnInfo) (fn : RB64.FnInfo)
    (slice : Array RB64.Instr) (targets : Array Bool)
    (hspec : ∀ p (hp : p < slice.size), (slice[p]'hp).privFree fns fn = false →
      ∃ k, (p = k + 1 ∨ p = k + 2) ∧ IsW2pAt slice targets fn.privBase k) :
    ∀ rem m, slice.size - m ≤ rem →
      (∀ k, IsW2pAt slice targets fn.privBase k → m ≠ k + 1 ∧ m ≠ k + 2) →
      RB64.fnPrivOkLoop fns fn slice targets m = true := by
  intro rem
  induction rem with
  | zero =>
    intro m hrem _
    have hge : ¬ m < slice.size := by omega
    rw [RB64.fnPrivOkLoop]; simp only [hge, ↓reduceDIte]
  | succ rem ih =>
    intro m hrem hnotInt
    rw [RB64.fnPrivOkLoop]
    by_cases hm : m < slice.size
    · simp only [hm, ↓reduceDIte]
      cases hw : RB64.tryWindow slice targets fn.privBase m with
      | none =>
        have hpf : (slice[m]'hm).privFree fns fn = true := by
          cases hpf0 : (slice[m]'hm).privFree fns fn with
          | true => rfl
          | false =>
            rcases hspec m hm hpf0 with ⟨k, hkEq, hwk⟩
            rcases hkEq with rfl | rfl
            · exact False.elim ((hnotInt k hwk).1 rfl)
            · exact False.elim ((hnotInt k hwk).2 rfl)
        simp only [hpf, Bool.true_and]
        apply ih (m + 1) (by omega)
        intro k hwk
        refine ⟨?_, ?_⟩
        · intro heq
          have hmk : m = k := by omega
          subst hmk
          rcases tryWindow_of_isW2pAt hwk with ⟨_, _, _, htw, _⟩
          rw [htw] at hw; cases hw
        · intro heq
          have : m = k + 1 := by omega
          exact (hnotInt k hwk).1 this
      | some r =>
        rcases r with ⟨len, kind, fis⟩
        have htp := tryWindow_props hw
        simp only [htp.1, ↓reduceIte]
        apply ih (m + len) (by omega)
        intro k hwk
        by_cases hmk : m = k
        · subst hmk
          rcases tryWindow_of_isW2pAt hwk with ⟨len', _, _, htw, hge3⟩
          rw [htw] at hw
          injection hw with heq; injection heq with hlenEq
          subst hlenEq; omega
        · by_cases hlt : k < m
          · have hne := hnotInt k hwk; omega
          · have hgt : m < k := by omega
            refine ⟨?_, ?_⟩ <;> intro heq
            · have hj1 : 1 ≤ k - m := by omega
              have hj2 : k - m < len := by omega
              have hkl : k < slice.size := by have := hwk.1; omega
              have hadd : m + (k - m) = k := by omega
              have hns := isW2pAt_isNormSext hwk hkl
              have hnot := htp.2 (k - m) hj1 hj2 (by omega)
              simp only [hadd] at hnot
              exact hnot hns
            · have hj1 : 1 ≤ k - m := by omega
              have hj2 : k - m < len := by omega
              have hkl : k < slice.size := by have := hwk.1; omega
              have hadd : m + (k - m) = k := by omega
              have hns := isW2pAt_isNormSext hwk hkl
              have hnot := htp.2 (k - m) hj1 hj2 (by omega)
              simp only [hadd] at hnot
              exact hnot hns
    · simp only [hm, ↓reduceDIte]

private theorem foldl_computeTargets_pres (entry p : Nat) :
    ∀ (xs : List RB64.Instr) (arr : Array Bool),
      p < arr.size → arr[p]? = some false →
      (∀ ins ∈ xs, ∀ tgt, ins.tgt? = some tgt → tgt.toNat ≠ entry + p) →
      let out := xs.foldl (fun a ins =>
        match ins.tgt? with
        | none => a
        | some tgt => if entry ≤ tgt.toNat then a.setIfInBounds (tgt.toNat - entry) true else a) arr
      out.size = arr.size ∧ out[p]? = some false
  | [], arr, _, hp, _ => ⟨rfl, hp⟩
  | ins :: rest, arr, hlt, hp, hne => by
    have hne0 := hne ins List.mem_cons_self
    have hneR : ∀ x ∈ rest, ∀ tgt, x.tgt? = some tgt → tgt.toNat ≠ entry + p :=
      fun x hx => hne x (List.mem_cons_of_mem ins hx)
    dsimp only [List.foldl]
    cases ht : ins.tgt? with
    | none => exact foldl_computeTargets_pres entry p rest arr hlt hp hneR
    | some tgt =>
      dsimp only
      split
      · rename_i hle
        have hneSub : tgt.toNat - entry ≠ p := by
          have := hne0 tgt ht; omega
        have hsz' : (arr.setIfInBounds (tgt.toNat - entry) true).size = arr.size :=
          Array.size_setIfInBounds
        have hp' : (arr.setIfInBounds (tgt.toNat - entry) true)[p]? = some false := by
          dsimp only [Array.setIfInBounds]
          split
          · simp only [Array.getElem?_set, hneSub, ↓reduceIte]; exact hp
          · exact hp
        have hrec := foldl_computeTargets_pres entry p rest
          (arr.setIfInBounds (tgt.toNat - entry) true) (by omega) hp' hneR
        exact ⟨hrec.1.trans hsz', hrec.2⟩
      · exact foldl_computeTargets_pres entry p rest arr hlt hp hneR

private theorem computeTargets_getD_false (entry p : Nat) (slice : Array RB64.Instr)
    (hp : p < slice.size)
    (hne : ∀ ins ∈ slice.toList, ∀ tgt, ins.tgt? = some tgt → tgt.toNat ≠ entry + p) :
    (RB64.computeTargets entry slice).getD p true = false := by
  dsimp only [RB64.computeTargets]
  rw [Array.getD_eq_getD_getElem?, ← Array.foldl_toList]
  have hinitSz : (Array.replicate slice.size false).size = slice.size := Array.size_replicate
  have hinitP : (Array.replicate slice.size false)[p]? = some false := by
    rw [Array.getElem?_eq_getElem (by omega), Array.getElem_replicate]
  have hf := (foldl_computeTargets_pres entry p slice.toList (Array.replicate slice.size false)
    (by omega) hinitP hne).2
  exact congrArg (Option.getD · true) hf

/-! ## 2. Target Boundaries (`IsBoundary`) and `emit` Well-Formedness + `privSpec` -/

mutual
/-- Set of PCs that can be jumped to internally inside `QbeToRB64.emit base privBase ctx tf`. -/
private def IsBoundary (base : Nat) (ctx : Ctx) {rs : List Ty} : TFlat rs → Nat → Prop
  | .let_ (ts := ts) op k, pc =>
    IsBoundary (base + QbeToRB64.sizeOp op) (ctx.pushDepth ts.length) k pc
  | .load t a k, pc =>
    IsBoundary (base + QbeToRB64.sizeLoad t a) (ctx.pushDepth 1) k pc
  | .store v a k, pc =>
    IsBoundary (base + QbeToRB64.sizeStore v a) ctx k pc
  | .call _ (as := as) bs _ k, pc =>
    IsBoundary (base + as.length + 1) (ctx.pushDepth bs.length) k pc
  | .jnz (.imm true) t _, pc => IsBoundary base ctx t pc
  | .jnz (.imm false) _ e, pc => IsBoundary base ctx e pc
  | .jnz (.var _) t e, pc =>
    let szE := QbeToRB64.size ctx.toDepth e
    pc = base + 1 + szE ∨ IsBoundary (base + 1) ctx e pc ∨ IsBoundary (base + 1 + szE) ctx t pc
  | .jump _ _, _ => False
  | .ret _, _ => False
  | .exit _ _, _ => False
  | .hlt, _ => False
  | .group bodies k, pc =>
    let ctx' := rb64GroupInnerCtx base ctx bodies k
    let kSize := QbeToRB64.size ctx'.toDepth k
    IsBoundary base ctx' k pc ∨ IsBlocksBoundary (base + kSize) ctx' bodies pc

private def IsBlocksBoundary (curPc : Nat) (ctx : Ctx) {rs : List Ty} :
    {sig : List (List Ty)} → TBlocks rs sig → Nat → Prop
  | _, .nil, _ => False
  | _, .cons (ts := ts) b bs, pc =>
    let szB := QbeToRB64.size (ctx.toDepth.pushDepth ts.length) b
    pc = curPc ∨ IsBoundary curPc (ctx.pushDepth ts.length) b pc ∨
      IsBlocksBoundary (curPc + szB) ctx bs pc
end

mutual
private theorem isBoundary_bounds (base : Nat) (ctx : Ctx) {rs : List Ty} :
    (tf : TFlat rs) → ∀ {pc}, IsBoundary base ctx tf pc →
      base ≤ pc ∧ pc < base + QbeToRB64.size ctx.toDepth tf
  | .let_ (ts := ts) op k, pc, h => by
    have ih := isBoundary_bounds (base + QbeToRB64.sizeOp op) (ctx.pushDepth ts.length) k h
    rw [ctx_pushDepth_toDepth] at ih
    dsimp only [QbeToRB64.size]; omega
  | .load t a k, pc, h => by
    have ih := isBoundary_bounds (base + QbeToRB64.sizeLoad t a) (ctx.pushDepth 1) k h
    rw [ctx_pushDepth_toDepth] at ih
    dsimp only [QbeToRB64.size]; omega
  | .store v a k, pc, h => by
    have ih := isBoundary_bounds (base + QbeToRB64.sizeStore v a) ctx k h
    dsimp only [QbeToRB64.size]; omega
  | .call _ (as := as) bs _ k, pc, h => by
    have ih := isBoundary_bounds (base + as.length + 1) (ctx.pushDepth bs.length) k h
    rw [ctx_pushDepth_toDepth] at ih
    dsimp only [QbeToRB64.size]; omega
  | .jnz (.imm true) t _, _, h => isBoundary_bounds base ctx t h
  | .jnz (.imm false) _ e, _, h => isBoundary_bounds base ctx e h
  | .jnz (.var _) t e, pc, h => by
    dsimp only [IsBoundary] at h
    dsimp only [QbeToRB64.size]
    have hpt := rb64_size_pos ctx.toDepth t
    rcases h with rfl | he | ht
    · omega
    · have := isBoundary_bounds (base + 1) ctx e he; omega
    · have := isBoundary_bounds (base + 1 + QbeToRB64.size ctx.toDepth e) ctx t ht; omega
  | .jump _ _, _, h => False.elim h
  | .ret _, _, h => False.elim h
  | .exit _ _, _, h => False.elim h
  | .hlt, _, h => False.elim h
  | .group bodies k, pc, h => by
    dsimp only [IsBoundary] at h
    have hto := rb64GroupInnerCtx_toDepth base ctx bodies k
    dsimp only [QbeToRB64.size, Ctx.toDepth]
    rw [← hto]
    rcases h with hk | hb
    · have := isBoundary_bounds base (rb64GroupInnerCtx base ctx bodies k) k hk; omega
    · have := isBlocksBoundary_bounds
        (base + QbeToRB64.size (rb64GroupInnerCtx base ctx bodies k).toDepth k)
        (rb64GroupInnerCtx base ctx bodies k) bodies hb
      omega

private theorem isBlocksBoundary_bounds (curPc : Nat) (ctx : Ctx) {rs : List Ty} :
    {sig : List (List Ty)} → (bodies : TBlocks rs sig) → ∀ {pc},
      IsBlocksBoundary curPc ctx bodies pc →
      curPc ≤ pc ∧ pc < curPc + QbeToRB64.sizeBlocks ctx.toDepth bodies
  | _, .nil, _, h => False.elim h
  | _, .cons (ts := ts) b bs, pc, h => by
    dsimp only [IsBlocksBoundary] at h
    dsimp only [QbeToRB64.sizeBlocks]
    have hpb := rb64_size_pos (ctx.toDepth.pushDepth ts.length) b
    rcases h with rfl | hb | hbs
    · omega
    · have := isBoundary_bounds curPc (ctx.pushDepth ts.length) b hb
      rw [ctx_pushDepth_toDepth] at this; omega
    · have := isBlocksBoundary_bounds
        (curPc + QbeToRB64.size (ctx.toDepth.pushDepth ts.length) b) ctx bs hbs
      omega
end

private theorem collectGroupLbls_mem_isBlocksBoundary {rs : List Ty} (ctx' : Ctx)
    (savedDepth : Nat) :
    {sig : List (List Ty)} → (bodies : TBlocks rs sig) → (curPc : Nat) →
    (acc : List LblInfo) →
    ∀ info ∈ QbeToRB64.collectGroupLbls ctx'.toDepth savedDepth bodies curPc acc,
      IsBlocksBoundary curPc ctx' bodies info.pc ∨ info ∈ acc
  | _, .nil, _, _, _, h => Or.inr h
  | _, .cons (ts := ts) b bs, curPc, acc, info, h => by
    dsimp only [QbeToRB64.collectGroupLbls] at h
    rcases collectGroupLbls_mem_isBlocksBoundary ctx' savedDepth bs
        (curPc + QbeToRB64.size (ctx'.toDepth.pushDepth ts.length) b)
        (⟨curPc, savedDepth, ts.length⟩ :: acc) info h with hb | hmem
    · exact Or.inl (Or.inr (Or.inr hb))
    · simp only [List.mem_cons] at hmem
      rcases hmem with rfl | hacc
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr hacc

private theorem collectGroupLbls_mem_bounds {rs : List Ty} (dctx' : DepthCtx) (savedDepth : Nat)
    (lo hi : Nat) :
    {sig : List (List Ty)} → (bodies : TBlocks rs sig) → (curPc : Nat) → (acc : List LblInfo) →
    lo ≤ curPc → curPc + QbeToRB64.sizeBlocks dctx' bodies ≤ hi →
    (∀ info ∈ acc, lo ≤ info.pc ∧ info.pc < hi) →
    ∀ info ∈ QbeToRB64.collectGroupLbls dctx' savedDepth bodies curPc acc,
      lo ≤ info.pc ∧ info.pc < hi
  | _, .nil, _, acc, _, _, hacc, info, hmem => hacc info hmem
  | _, .cons (ts := ts) b bs, curPc, acc, hlo, hhi, hacc, info, hmem => by
    dsimp only [QbeToRB64.collectGroupLbls] at hmem
    dsimp only [QbeToRB64.sizeBlocks] at hhi
    have hpos : 0 < QbeToRB64.size (dctx'.pushDepth ts.length) b := rb64_size_pos _ b
    apply collectGroupLbls_mem_bounds dctx' savedDepth lo hi bs _ _
      (by omega) (by omega) _ info hmem
    intro x hx; simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · dsimp only; exact ⟨hlo, by omega⟩
    · exact hacc x hx

/-- Combined emitted-list well-formedness, boundary-target, and `W2'`-private-slot invariant. -/
private def EmitWfPrivProp (fns : Array RB64.FnInfo) (caller : RB64.FnInfo)
    (base : Nat) (lbls : List LblInfo) (bnd : Nat → Prop) (xs : List RB64.Instr) : Prop :=
  (∀ ins ∈ xs, ins.wf fns caller = true) ∧
  (∀ ins ∈ xs, ∀ tgt, ins.tgt? = some tgt → bnd tgt.toNat ∨ ∃ info ∈ lbls, tgt.toNat = info.pc) ∧
  (∀ p (hp : p < xs.length), (xs[p]'hp).privFree fns caller = false →
    ∃ k, (p = k + 1 ∨ p = k + 2) ∧ k + 3 ≤ xs.length ∧
      ¬ bnd (base + k + 1) ∧ ¬ bnd (base + k + 2) ∧
      ∃ (sext : Slot → Slot → RB64.Instr) (d sa sb : Slot),
        (sext = RB64.Instr.sextb ∨ sext = RB64.Instr.sexth ∨ sext = RB64.Instr.sextw) ∧
        d.toNat < caller.privBase.toNat ∧
        sa.toNat < caller.privBase.toNat ∧
        sb.toNat < caller.privBase.toNat ∧
        d ≠ sb ∧
        xs[k]? = some (sext d sa) ∧
        xs[k + 1]? = some (sext caller.privBase sb) ∧
        (xs[k + 2]? = some (.slt d d caller.privBase) ∨
         xs[k + 2]? = some (.slt d caller.privBase d)))

private theorem emitWfPrivProp_append_prefix {fns : Array RB64.FnInfo} {caller : RB64.FnInfo}
    {base : Nat} {lbls : List LblInfo} {bnd : Nat → Prop} {pre suf : List RB64.Instr}
    (hpre : WfPrivNoTgts fns caller pre)
    (hsuf : EmitWfPrivProp fns caller (base + pre.length) lbls bnd suf) :
    EmitWfPrivProp fns caller base lbls bnd (pre ++ suf) := by
  refine ⟨fun ins hm => (List.mem_append.mp hm).elim (fun h => (hpre.2 ins h).1) (hsuf.1 ins),
    fun ins hm tgt ht => (List.mem_append.mp hm).elim
      (fun h => by rw [hpre.1 ins h] at ht; cases ht) (fun h => hsuf.2.1 ins h tgt ht),
    fun p hp hpf => ?_⟩
  by_cases hlt : p < pre.length
  · rw [List.getElem_append_left hlt] at hpf
    have := (hpre.2 _ (List.getElem_mem hlt)).2
    rw [this] at hpf; cases hpf
  · have hge : pre.length ≤ p := Nat.le_of_not_lt hlt
    rw [List.length_append] at hp
    rw [List.getElem_append_right hge] at hpf
    rcases hsuf.2.2 (p - pre.length) (by omega) hpf with
      ⟨k, hkEq, hk3, hb1, hb2, sext, d, sa, sb, hsext, hd, hsa, hsb, hdsb, g0, g1, g2⟩
    refine ⟨pre.length + k, by omega, by rw [List.length_append]; omega,
      by rwa [Nat.add_assoc, Nat.add_assoc] at hb1,
      by rwa [Nat.add_assoc, Nat.add_assoc] at hb2,
      sext, d, sa, sb, hsext, hd, hsa, hsb, hdsb, ?_, ?_, ?_⟩
    · rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]; exact g0
    · rw [Nat.add_assoc, List.getElem?_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left]; exact g1
    · rw [Nat.add_assoc, List.getElem?_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left]; exact g2

private theorem emitWfPrivProp_append_w2p {fns : Array RB64.FnInfo} {caller : RB64.FnInfo}
    (hpb : caller.privBase.toNat < caller.numSlots.toNat)
    {base : Nat} {lbls : List LblInfo} {bnd : Nat → Prop} {pre suf : List RB64.Instr}
    (hw2p : IsW2pSeq caller pre)
    (hbndGe : ∀ pc, bnd pc → base + pre.length ≤ pc)
    (hsuf : EmitWfPrivProp fns caller (base + pre.length) lbls bnd suf) :
    EmitWfPrivProp fns caller base lbls bnd (pre ++ suf) := by
  have hwn := isW2pSeq_wf_noTgts (fns := fns) hpb hw2p
  refine ⟨fun ins hm => (List.mem_append.mp hm).elim (hwn.2 ins) (hsuf.1 ins),
    fun ins hm tgt ht => (List.mem_append.mp hm).elim
      (fun h => by rw [hwn.1 ins h] at ht; cases ht) (fun h => hsuf.2.1 ins h tgt ht),
    fun p hp hpf => ?_⟩
  by_cases hlt : p < pre.length
  · rcases hw2p with ⟨sext, d, sa, sb, hsext, hd, hsa, hsb, hdsb, hxs⟩
    have hpre3 : 3 ≤ pre.length := by rcases hxs with rfl | rfl | rfl | rfl <;> simp
    have hnb1 : ¬ bnd (base + 0 + 1) := fun h => by have := hbndGe _ h; omega
    have hnb2 : ¬ bnd (base + 0 + 2) := fun h => by have := hbndGe _ h; omega
    have hp12 : p = 0 + 1 ∨ p = 0 + 2 := by
      rw [List.getElem_append_left hlt] at hpf
      rcases hxs with rfl | rfl | rfl | rfl
      · have : p = 0 ∨ p = 1 ∨ p = 2 := by simp at hlt; omega
        rcases this with rfl | rfl | rfl
        · exfalso; rcases hsext with rfl | rfl | rfl <;>
            (simp only [List.getElem_cons_zero, RB64.Instr.privFree, Bool.and_eq_false_iff,
              decide_eq_false_iff_not] at hpf; omega)
        · exact Or.inl rfl
        · exact Or.inr rfl
      · have : p = 0 ∨ p = 1 ∨ p = 2 := by simp at hlt; omega
        rcases this with rfl | rfl | rfl
        · exfalso; rcases hsext with rfl | rfl | rfl <;>
            (simp only [List.getElem_cons_zero, RB64.Instr.privFree, Bool.and_eq_false_iff,
              decide_eq_false_iff_not] at hpf; omega)
        · exact Or.inl rfl
        · exact Or.inr rfl
      · have : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 := by simp at hlt; omega
        rcases this with rfl | rfl | rfl | rfl
        · exfalso; rcases hsext with rfl | rfl | rfl <;>
            (simp only [List.getElem_cons_zero, RB64.Instr.privFree, Bool.and_eq_false_iff,
              decide_eq_false_iff_not] at hpf; omega)
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exfalso
          simp only [List.getElem_cons_succ, List.getElem_cons_zero, RB64.Instr.privFree,
            Bool.and_eq_false_iff, decide_eq_false_iff_not] at hpf; omega
      · have : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 := by simp at hlt; omega
        rcases this with rfl | rfl | rfl | rfl
        · exfalso; rcases hsext with rfl | rfl | rfl <;>
            (simp only [List.getElem_cons_zero, RB64.Instr.privFree, Bool.and_eq_false_iff,
              decide_eq_false_iff_not] at hpf; omega)
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exfalso
          simp only [List.getElem_cons_succ, List.getElem_cons_zero, RB64.Instr.privFree,
            Bool.and_eq_false_iff, decide_eq_false_iff_not] at hpf; omega
    refine ⟨0, hp12, by rw [List.length_append]; omega, hnb1, hnb2,
      sext, d, sa, sb, hsext, hd, hsa, hsb, hdsb, ?_, ?_, ?_⟩
    · rcases hxs with rfl | rfl | rfl | rfl <;> rfl
    · rcases hxs with rfl | rfl | rfl | rfl <;> rfl
    · rcases hxs with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
  · have hge : pre.length ≤ p := Nat.le_of_not_lt hlt
    rw [List.length_append] at hp
    rw [List.getElem_append_right hge] at hpf
    rcases hsuf.2.2 (p - pre.length) (by omega) hpf with
      ⟨k, hkEq, hk3, hb1, hb2, sext, d, sa, sb, hsext, hd, hsa, hsb, hdsb, g0, g1, g2⟩
    refine ⟨pre.length + k, by omega, by rw [List.length_append]; omega,
      by rwa [Nat.add_assoc, Nat.add_assoc] at hb1,
      by rwa [Nat.add_assoc, Nat.add_assoc] at hb2,
      sext, d, sa, sb, hsext, hd, hsa, hsb, hdsb, ?_, ?_, ?_⟩
    · rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]; exact g0
    · rw [Nat.add_assoc, List.getElem?_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left]; exact g1
    · rw [Nat.add_assoc, List.getElem?_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left]; exact g2

private theorem emitWfPrivProp_append_disjoint {fns : Array RB64.FnInfo} {caller : RB64.FnInfo}
    {base : Nat} {lbls : List LblInfo} {b1 b2 bAll : Nat → Prop} {xs ys : List RB64.Instr}
    (h1 : EmitWfPrivProp fns caller base lbls b1 xs)
    (h2 : EmitWfPrivProp fns caller (base + xs.length) lbls b2 ys)
    (hsub1 : ∀ pc, b1 pc → bAll pc)
    (hsub2 : ∀ pc, b2 pc → bAll pc)
    (hdisj1 : ∀ pc, base < pc → pc < base + xs.length → bAll pc → b1 pc)
    (hdisj2 : ∀ pc, base + xs.length < pc → pc < base + xs.length + ys.length → bAll pc → b2 pc) :
    EmitWfPrivProp fns caller base lbls bAll (xs ++ ys) := by
  refine ⟨fun ins hm => (List.mem_append.mp hm).elim (h1.1 ins) (h2.1 ins),
    fun ins hm tgt ht => (List.mem_append.mp hm).elim
      (fun h => (h1.2.1 ins h tgt ht).elim (fun hb => Or.inl (hsub1 _ hb)) Or.inr)
      (fun h => (h2.2.1 ins h tgt ht).elim (fun hb => Or.inl (hsub2 _ hb)) Or.inr),
    fun p hp hpf => ?_⟩
  by_cases hlt : p < xs.length
  · rw [List.getElem_append_left hlt] at hpf
    rcases h1.2.2 p hlt hpf with
      ⟨k, hkEq, hk3, hb1, hb2, sext, d, sa, sb, hsext, hd, hsa, hsb, hdsb, g0, g1, g2⟩
    refine ⟨k, hkEq, by rw [List.length_append]; omega,
      fun h => hb1 (hdisj1 _ (by omega) (by omega) h),
      fun h => hb2 (hdisj1 _ (by omega) (by omega) h),
      sext, d, sa, sb, hsext, hd, hsa, hsb, hdsb, ?_, ?_, ?_⟩
    · rw [List.getElem?_append_left (by omega)]; exact g0
    · rw [List.getElem?_append_left (by omega)]; exact g1
    · rw [List.getElem?_append_left (by omega)]; exact g2
  · have hge : xs.length ≤ p := Nat.le_of_not_lt hlt
    rw [List.length_append] at hp
    rw [List.getElem_append_right hge] at hpf
    rcases h2.2.2 (p - xs.length) (by omega) hpf with
      ⟨k, hkEq, hk3, hb1, hb2, sext, d, sa, sb, hsext, hd, hsa, hsb, hdsb, g0, g1, g2⟩
    refine ⟨xs.length + k, by omega, by rw [List.length_append]; omega,
      fun h => hb1 (by rw [Nat.add_assoc, Nat.add_assoc]; exact hdisj2 _ (by omega) (by omega) h),
      fun h => hb2 (by rw [Nat.add_assoc, Nat.add_assoc]; exact hdisj2 _ (by omega) (by omega) h),
      sext, d, sa, sb, hsext, hd, hsa, hsb, hdsb, ?_, ?_, ?_⟩
    · rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]; exact g0
    · rw [Nat.add_assoc, List.getElem?_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left]; exact g1
    · rw [Nat.add_assoc, List.getElem?_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left]; exact g2

private theorem pushTypes_len {α : Type} :
    ∀ (ts acc : List α), (pushTypes ts acc).length = acc.length + ts.length
  | [], acc => by simp [pushTypes]
  | _ :: ts, acc => by
    dsimp only [pushTypes]; rw [pushTypes_len ts _]; simp only [List.length_cons]; omega

private theorem slotOf_lt_priv {depth i pb : Nat} (hi : i < depth) (hdp : depth ≤ pb)
    (h65 : pb < 65536) : (slotOf depth i).toNat < pb := by
  have := (slotOf_toNat hi (by omega)).2; omega

private theorem rb64_tgtInRange_of_bounds {caller : RB64.FnInfo} {pc : Nat}
    (h1 : caller.entry.toNat ≤ pc) (h2 : pc < caller.entry.toNat + caller.codeLen.toNat)
    (h3 : caller.entry.toNat + caller.codeLen.toNat < 2 ^ 32) :
    RB64.tgtInRange caller (UInt32.ofNat pc) = true := by
  dsimp only [RB64.tgtInRange]
  rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨h1, h2⟩

mutual
private theorem emit_wf_privSpec (sigs : List SigEntry) (fnTable : List FnEntry)
    (fns : Array RB64.FnInfo) (caller : RB64.FnInfo) {rs : List Ty}
    (hrc : caller.retCount.toNat = rs.length)
    (hpb : caller.privBase.toNat < caller.numSlots.toNat) (h65 : caller.numSlots.toNat < 65536)
    (h32 : caller.entry.toNat + caller.codeLen.toNat < 2 ^ 32)
    (htbl : ∀ f as bs, sigs.any (SigEntry.beq (f, as, bs)) = true →
      ∃ idx callee, lookupFnIdx fnTable f as bs = some idx ∧ idx < 2 ^ 32 ∧
        fns[idx]? = some callee ∧ callee.arity.toNat = as.length ∧
        callee.retCount.toNat = bs.length) :
    (base : Nat) → (ctx : Ctx) → (Γ : List Ty) → (Δ : List (List Ty)) →
    (tf : TFlat rs) →
    ctx.fnTable = fnTable →
    Γ.length = ctx.depth →
    caller.entry.toNat ≤ base →
    base + QbeToRB64.size ctx.toDepth tf ≤ caller.entry.toNat + caller.codeLen.toNat →
    (∀ info ∈ ctx.lbls, caller.entry.toNat ≤ info.pc ∧
      info.pc < caller.entry.toNat + caller.codeLen.toNat) →
    tflatFiSupported sigs tf = true →
    tf.wfCheck Γ Δ = true →
    QbeToRB64.reqSlotsTFlat ctx.toDepth tf ≤ caller.privBase.toNat →
    EmitWfPrivProp fns caller base ctx.lbls (IsBoundary base ctx tf)
      (QbeToRB64.emit base caller.privBase.toNat ctx tf)
  | base, ctx, Γ, Δ, .let_ (ts := ts) op k, hft, hlenG, hlo, hhi, hlbls, hsup, hwfc, hreq => by
    simp only [tflatFiSupported, TFlat.wfCheck, Bool.and_eq_true] at hsup hwfc
    dsimp only [QbeToRB64.reqSlotsTFlat, QbeToRB64.size] at hreq hhi
    have hreqOp : QbeToRB64.opReqSlots ctx.depth op ≤ caller.privBase.toNat :=
      Nat.le_trans (Nat.le_max_left _ _) hreq
    have hreqK :
        QbeToRB64.reqSlotsTFlat (ctx.toDepth.pushDepth ts.length) k ≤ caller.privBase.toNat :=
      Nat.le_trans (Nat.le_max_right _ _) hreq
    have hop := emitOp_wf_priv fns caller hpb h65 ctx.depth op hsup.1
      (hlenG ▸ argsInScope_of_checkArgs hwfc.1) hreqOp
    have hlenOp := rb64_emitOp_length ctx.depth caller.privBase.toNat op
    have hih := emit_wf_privSpec sigs fnTable fns caller hrc hpb h65 h32 htbl
      (base + (QbeToRB64.emitOp ctx.depth caller.privBase.toNat op).length)
      (ctx.pushDepth ts.length) (pushTypes ts Γ) Δ k hft
      (by rw [pushTypes_len, hlenG]; rfl) (by omega)
      (by rw [ctx_pushDepth_toDepth, hlenOp]; omega) hlbls hsup.2 hwfc.2
      (by rw [ctx_pushDepth_toDepth]; exact hreqK)
    dsimp only [QbeToRB64.emit, IsBoundary]
    rw [← hlenOp]
    rcases hop.2 with hnorm | hw2p
    · exact emitWfPrivProp_append_prefix ⟨hop.1, hnorm⟩ hih
    · exact emitWfPrivProp_append_w2p hpb hw2p
        (fun pc hb => (isBoundary_bounds _ _ k hb).1) hih
  | base, ctx, Γ, Δ, .load t a k, hft, hlenG, hlo, hhi, hlbls, hsup, hwfc, hreq => by
    simp only [tflatFiSupported, TFlat.wfCheck, Bool.and_eq_true] at hsup hwfc
    dsimp only [QbeToRB64.reqSlotsTFlat, QbeToRB64.size] at hreq hhi
    have hld := emitLoad_wf_priv fns caller hpb h65 ctx.depth t a
      (hlenG ▸ argInScope_of_checkArg hwfc.1) (Nat.le_trans (Nat.le_max_left _ _) hreq)
    have hlenLd := rb64_emitLoad_length ctx.depth t a
    have hih := emit_wf_privSpec sigs fnTable fns caller hrc hpb h65 h32 htbl
      (base + (QbeToRB64.emitLoad ctx.depth t a).length)
      (ctx.pushDepth 1) (t :: Γ) Δ k hft
      (by simp [hlenG, Ctx.pushDepth]) (by omega)
      (by rw [ctx_pushDepth_toDepth, hlenLd]; omega) hlbls hsup.2 hwfc.2
      (by rw [ctx_pushDepth_toDepth]; exact Nat.le_trans (Nat.le_max_right _ _) hreq)
    dsimp only [QbeToRB64.emit, IsBoundary]
    rw [← hlenLd]
    exact emitWfPrivProp_append_prefix hld hih
  | base, ctx, Γ, Δ, .store v a k, hft, hlenG, hlo, hhi, hlbls, hsup, hwfc, hreq => by
    simp only [tflatFiSupported, TFlat.wfCheck, Bool.and_eq_true] at hsup hwfc
    dsimp only [QbeToRB64.reqSlotsTFlat, QbeToRB64.size] at hreq hhi
    have hst := emitStore_wf_priv fns caller hpb h65 ctx.depth v a
      (hlenG ▸ argInScope_of_checkArg hwfc.1.1) (hlenG ▸ argInScope_of_checkArg hwfc.1.2)
      (Nat.le_trans (Nat.le_max_left _ _) hreq)
    have hlenSt := rb64_emitStore_length ctx.depth v a
    have hih := emit_wf_privSpec sigs fnTable fns caller hrc hpb h65 h32 htbl
      (base + (QbeToRB64.emitStore ctx.depth v a).length)
      ctx Γ Δ k hft hlenG (by omega) (by rw [hlenSt]; omega) hlbls hsup.2 hwfc.2
      (Nat.le_trans (Nat.le_max_right _ _) hreq)
    dsimp only [QbeToRB64.emit, IsBoundary]
    rw [← hlenSt]
    exact emitWfPrivProp_append_prefix hst hih
  | base, ctx, Γ, Δ, .call f (as := as) bs args k,
      hft, hlenG, hlo, hhi, hlbls, hsup, hwfc, hreq => by
    simp only [tflatFiSupported, TFlat.wfCheck, Bool.and_eq_true] at hsup hwfc
    dsimp only [QbeToRB64.reqSlotsTFlat, QbeToRB64.size] at hreq hhi
    have hreqC : ctx.depth + max as.length bs.length ≤ caller.privBase.toNat :=
      Nat.le_trans (Nat.le_max_left _ _) hreq
    have hpre := emitArgsTo_wf_priv fns caller hpb h65 ctx.depth ctx.depth args
      (hlenG ▸ argsInScope_of_checkArgs hwfc.1) (by omega) (by omega)
    rcases htbl f as bs hsup.1 with ⟨idx, callee, hidx, hidx32, hgetC, harC, hrcC⟩
    have hlenPre := rb64_emitArgsTo_length ctx.depth ctx.depth args
    have hcallOk : WfPrivNoTgts fns caller [match lookupFnIdx ctx.fnTable f as bs with
        | some i =>
          RB64.Instr.bcall (UInt32.ofNat i) (UInt16.ofNat ctx.depth) (UInt16.ofNat ctx.depth)
        | none => RB64.Instr.trap] := by
      rw [hft, hidx]
      have hu32 : (UInt32.ofNat idx).toNat = idx := by
        rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hidx32]
      have hu16 := u16_toNat_ofNat_lt (by omega : ctx.depth < 65536)
      exact wfPrivNoTgts_singleton rfl
        (by simp only [RB64.Instr.wf, hu32, hgetC, hu16, harC, hrcC, Bool.and_eq_true,
              decide_eq_true_eq]; omega)
        (by simp only [RB64.Instr.privFree, hu32, hgetC, hu16, harC, hrcC, Bool.and_eq_true,
              decide_eq_true_eq]; omega)
    have hih := emit_wf_privSpec sigs fnTable fns caller hrc hpb h65 h32 htbl
      (base + (QbeToRB64.emitArgsTo ctx.depth ctx.depth args).length + 1)
      (ctx.pushDepth bs.length) (pushTypes bs Γ) Δ k hft
      (by rw [pushTypes_len, hlenG]; rfl) (by omega)
      (by rw [ctx_pushDepth_toDepth, hlenPre]; omega) hlbls hsup.2 hwfc.2
      (by rw [ctx_pushDepth_toDepth]; exact Nat.le_trans (Nat.le_max_right _ _) hreq)
    dsimp only [QbeToRB64.emit, IsBoundary]
    have hlenComb : (QbeToRB64.emitArgsTo ctx.depth ctx.depth args ++
        [match lookupFnIdx ctx.fnTable f as bs with
          | some i =>
            RB64.Instr.bcall (UInt32.ofNat i) (UInt16.ofNat ctx.depth) (UInt16.ofNat ctx.depth)
          | none => RB64.Instr.trap]).length = as.length + 1 := by
      rw [List.length_append, List.length_singleton, hlenPre]
    rw [show base + as.length + 1 =
      base + (QbeToRB64.emitArgsTo ctx.depth ctx.depth args ++
        [match lookupFnIdx ctx.fnTable f as bs with
          | some i =>
            RB64.Instr.bcall (UInt32.ofNat i) (UInt16.ofNat ctx.depth) (UInt16.ofNat ctx.depth)
          | none => RB64.Instr.trap]).length by rw [hlenComb]; omega]
    have hih' : EmitWfPrivProp fns caller
        (base + (QbeToRB64.emitArgsTo ctx.depth ctx.depth args ++
          [match lookupFnIdx ctx.fnTable f as bs with
            | some i =>
              RB64.Instr.bcall (UInt32.ofNat i) (UInt16.ofNat ctx.depth) (UInt16.ofNat ctx.depth)
            | none => RB64.Instr.trap]).length)
        (ctx.pushDepth bs.length).lbls
        (IsBoundary (base + (QbeToRB64.emitArgsTo ctx.depth ctx.depth args ++
          [match lookupFnIdx ctx.fnTable f as bs with
            | some i =>
              RB64.Instr.bcall (UInt32.ofNat i) (UInt16.ofNat ctx.depth) (UInt16.ofNat ctx.depth)
            | none => RB64.Instr.trap]).length) (ctx.pushDepth bs.length) k)
        (QbeToRB64.emit (base + (QbeToRB64.emitArgsTo ctx.depth ctx.depth args).length + 1)
          caller.privBase.toNat (ctx.pushDepth bs.length) k) := by
      rwa [hlenComb, ← hlenPre, Nat.add_assoc]
    exact emitWfPrivProp_append_prefix (wfPrivNoTgts_append hpre hcallOk) hih'
  | base, ctx, Γ, Δ, .jnz (.imm true) t _, hft, hlenG, hlo, hhi, hlbls, hsup, hwfc, hreq => by
    simp only [tflatFiSupported, TFlat.wfCheck, Bool.and_eq_true] at hsup hwfc
    exact emit_wf_privSpec sigs fnTable fns caller hrc hpb h65 h32 htbl base ctx Γ Δ t
      hft hlenG hlo hhi hlbls hsup.1 hwfc.1.2 hreq
  | base, ctx, Γ, Δ, .jnz (.imm false) _ e, hft, hlenG, hlo, hhi, hlbls, hsup, hwfc, hreq => by
    simp only [tflatFiSupported, TFlat.wfCheck, Bool.and_eq_true] at hsup hwfc
    exact emit_wf_privSpec sigs fnTable fns caller hrc hpb h65 h32 htbl base ctx Γ Δ e
      hft hlenG hlo hhi hlbls hsup.2 hwfc.2 hreq
  | base, ctx, Γ, Δ, .jnz (.var i) t e, hft, hlenG, hlo, hhi, hlbls, hsup, hwfc, hreq => by
    simp only [tflatFiSupported, TFlat.wfCheck, Bool.and_eq_true] at hsup hwfc
    dsimp only [QbeToRB64.reqSlotsTFlat, QbeToRB64.size] at hreq hhi
    have hdep : ctx.depth ≤ caller.privBase.toNat := Nat.le_trans (Nat.le_max_left _ _) hreq
    have hreqE : QbeToRB64.reqSlotsTFlat ctx.toDepth e ≤ caller.privBase.toNat :=
      Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) hreq)
    have hreqT : QbeToRB64.reqSlotsTFlat ctx.toDepth t ≤ caller.privBase.toNat :=
      Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) hreq)
    have hposT := rb64_size_pos ctx.toDepth t
    have hi : i < ctx.depth := hlenG ▸ argInScope_of_checkArg hwfc.1.1
    have hsl := slotOf_lt_priv hi hdep (by omega)
    let szE := QbeToRB64.size ctx.toDepth e
    have htgt := rb64_tgtInRange_of_bounds (caller := caller) (pc := base + 1 + szE)
      (by omega) (by omega) h32
    have hbrWf : (RB64.Instr.bnez (slotOf ctx.depth i) (UInt32.ofNat (base + 1 + szE))).wf
        fns caller = true := by
      simp only [RB64.Instr.wf, htgt, Bool.and_true, decide_eq_true_eq]; omega
    have hbrPf : (RB64.Instr.bnez (slotOf ctx.depth i) (UInt32.ofNat (base + 1 + szE))).privFree
        fns caller = true := by
      simp only [RB64.Instr.privFree, decide_eq_true_eq]; omega
    have hbrTgt : (UInt32.ofNat (base + 1 + szE)).toNat = base + 1 + szE := by
      rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hE := emit_wf_privSpec sigs fnTable fns caller hrc hpb h65 h32 htbl
      (base + 1) ctx Γ Δ e hft hlenG (by omega) (by omega) hlbls hsup.2 hwfc.2 hreqE
    have hT := emit_wf_privSpec sigs fnTable fns caller hrc hpb h65 h32 htbl
      (base + 1 + szE) ctx Γ Δ t hft hlenG (by omega) (by omega) hlbls hsup.1 hwfc.1.2 hreqT
    have hlenE : (QbeToRB64.emit (base + 1) caller.privBase.toNat ctx e).length = szE :=
      rb64_emit_length (base + 1) caller.privBase.toNat ctx e
    have hlenT : (QbeToRB64.emit (base + 1 + szE) caller.privBase.toNat ctx t).length =
        QbeToRB64.size ctx.toDepth t :=
      rb64_emit_length (base + 1 + szE) caller.privBase.toNat ctx t
    have hET : EmitWfPrivProp fns caller (base + 1) ctx.lbls
        (IsBoundary base ctx (.jnz (.var i) t e))
        (QbeToRB64.emit (base + 1) caller.privBase.toNat ctx e ++
         QbeToRB64.emit (base + 1 + szE) caller.privBase.toNat ctx t) := by
      have hT' : EmitWfPrivProp fns caller
          (base + 1 + (QbeToRB64.emit (base + 1) caller.privBase.toNat ctx e).length)
          ctx.lbls (IsBoundary (base + 1 + szE) ctx t)
          (QbeToRB64.emit (base + 1 + szE) caller.privBase.toNat ctx t) := by
        rw [hlenE]; exact hT
      exact emitWfPrivProp_append_disjoint hE hT'
        (fun _ h => Or.inr (Or.inl h)) (fun _ h => Or.inr (Or.inr h))
        (fun pc h1 h2 hall => by
          rcases hall with rfl | he | ht
          · omega
          · exact he
          · have := isBoundary_bounds _ _ t ht; omega)
        (fun pc h1 h2 hall => by
          rcases hall with rfl | he | ht
          · omega
          · have := isBoundary_bounds _ _ e he; omega
          · exact ht)
    dsimp only [QbeToRB64.emit]
    rw [List.append_assoc, List.singleton_append]
    refine ⟨fun ins hm => ?_, fun ins hm tgt ht => ?_, fun p hp hpf => ?_⟩
    · simp only [List.mem_cons] at hm
      rcases hm with rfl | hm; exact hbrWf; exact hET.1 ins hm
    · simp only [List.mem_cons] at hm
      rcases hm with rfl | hm
      · dsimp only [RB64.Instr.tgt?] at ht; injection ht with htEq; subst htEq
        exact Or.inl (Or.inl hbrTgt)
      · exact hET.2.1 ins hm tgt ht
    · cases p with
      | zero =>
        simp only [List.getElem_cons_zero] at hpf
        rw [hbrPf] at hpf; cases hpf
      | succ p' =>
        have hp' : p' < (QbeToRB64.emit (base + 1) caller.privBase.toNat ctx e ++
            QbeToRB64.emit (base + 1 + szE) caller.privBase.toNat ctx t).length := by
          simp only [List.length_cons] at hp; dsimp only [szE]; omega
        simp only [List.getElem_cons_succ] at hpf
        rcases hET.2.2 p' hp' hpf with
          ⟨k, hkEq, hk3, hb1, hb2, sext, d, sa, sb, hsext, hd, hsa, hsb, hdsb, g0, g1, g2⟩
        refine ⟨k + 1, by omega, by simp only [List.length_cons]; dsimp only [szE] at hk3; omega,
          by rw [show base + (k + 1) + 1 = base + 1 + k + 1 by omega]; exact hb1,
          by rw [show base + (k + 1) + 2 = base + 1 + k + 2 by omega]; exact hb2,
          sext, d, sa, sb, hsext, hd, hsa, hsb, hdsb, g0, g1, g2⟩
  | base, ctx, Γ, Δ, .jump j args, _, hlenG, _, _, hlbls, _, hwfc, hreq => by
    simp only [TFlat.wfCheck, Bool.and_eq_true] at hwfc
    dsimp only [QbeToRB64.reqSlotsTFlat, Ctx.toDepth] at hreq
    rw [listNatGet?_map_savedDepth] at hreq
    dsimp only [QbeToRB64.emit]
    cases hget : listLblGet? ctx.lbls j with
    | none =>
      refine ⟨fun ins h => (by simp only [List.mem_singleton] at h; subst h; rfl),
        fun ins h tgt ht => (by simp only [List.mem_singleton] at h; subst h; cases ht),
        fun p hp hpf => ?_⟩
      simp only [List.length_singleton] at hp
      have hp0 : p = 0 := by omega
      subst hp0; cases hpf
    | some info =>
      rw [hget] at hreq; dsimp only [Option.map] at hreq
      rw [listLblGet?_eq_getElem?] at hget
      have hmemInfo := List.mem_of_getElem? hget
      have hbd := hlbls info hmemInfo
      have hjm := emitJumpMoves_wf_priv fns caller hpb h65 ctx.depth info.savedDepth info.pc args
        (hlenG ▸ argsInScope_of_checkArgs hwfc.2) hreq
        (rb64_tgtInRange_of_bounds hbd.1 hbd.2 h32)
      refine ⟨fun ins hm => (hjm.2 ins hm).1, fun ins hm tgt ht => ?_, fun p hp hpf => ?_⟩
      · rcases hjm.1 ins hm with hnone | hsome
        · rw [hnone] at ht; cases ht
        · rw [hsome] at ht; injection ht with htEq; subst htEq
          exact Or.inr ⟨info, hmemInfo, by rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]⟩
      · have := (hjm.2 _ (List.getElem_mem hp)).2
        rw [this] at hpf; cases hpf
  | base, ctx, Γ, Δ, .ret vs, _, hlenG, _, _, _, _, hwfc, hreq => by
    dsimp only [TFlat.wfCheck] at hwfc
    dsimp only [QbeToRB64.reqSlotsTFlat] at hreq
    have hr := emitRet_wf_priv fns caller hpb h65 ctx.depth hrc vs
      (hlenG ▸ argsInScope_of_checkArgs hwfc) hreq
    exact ⟨fun ins hm => (hr.2 ins hm).1,
      fun ins hm tgt ht => (by rw [hr.1 ins hm] at ht; cases ht),
      fun p hp hpf => (by have := (hr.2 _ (List.getElem_mem hp)).2; rw [this] at hpf; cases hpf)⟩
  | _, _, _, _, .exit _ _, _, _, _, _, _, _, _, _
  | _, _, _, _, .hlt, _, _, _, _, _, _, _, _ => by
    exact ⟨fun ins h => (by simp only [QbeToRB64.emit, List.mem_singleton] at h; subst h; rfl),
      fun ins h tgt ht =>
        (by simp only [QbeToRB64.emit, List.mem_singleton] at h; subst h; cases ht),
      fun p hp hpf => (by
        simp only [QbeToRB64.emit, List.length_singleton] at hp
        have : p = 0 := by omega
        subst this; cases hpf)⟩
  | base, ctx, Γ, Δ, .group (sig := sig) bodies k,
      hft, hlenG, hlo, hhi, hlbls, hsup, hwfc, hreq => by
    simp only [tflatFiSupported, TFlat.wfCheck, Bool.and_eq_true] at hsup hwfc
    dsimp only [QbeToRB64.reqSlotsTFlat, QbeToRB64.size] at hreq hhi
    let dctx' : DepthCtx :=
      { depth := ctx.depth, lbls := pushGroupDepths ctx.depth sig (ctx.lbls.map (·.savedDepth)) }
    let ctx' := rb64GroupInnerCtx base ctx bodies k
    have hto : ctx'.toDepth = dctx' := rb64GroupInnerCtx_toDepth base ctx bodies k
    let kSize := QbeToRB64.size ctx'.toDepth k
    have hhi' : base + (kSize + QbeToRB64.sizeBlocks dctx' bodies) ≤
        caller.entry.toNat + caller.codeLen.toNat := by
      dsimp only [kSize]; rw [hto]; exact hhi
    have hlbls' : ∀ info ∈ ctx'.lbls,
        caller.entry.toNat ≤ info.pc ∧ info.pc < caller.entry.toNat + caller.codeLen.toNat := by
      have hkEq : QbeToRB64.size dctx' k = kSize := by dsimp only [kSize]; rw [hto]
      intro info hmem
      dsimp only [ctx', rb64GroupInnerCtx] at hmem
      exact collectGroupLbls_mem_bounds dctx' ctx.depth caller.entry.toNat
        (caller.entry.toNat + caller.codeLen.toNat) bodies (base + QbeToRB64.size dctx' k)
        ctx.lbls (by omega) (by rw [hkEq]; omega) hlbls info hmem
    have hK := emit_wf_privSpec sigs fnTable fns caller hrc hpb h65 h32 htbl
      base ctx' Γ (pushTypes sig Δ)
      k hft hlenG hlo (by omega) hlbls' hsup.2 hwfc.2
      (by rw [hto]; exact Nat.le_trans (Nat.le_max_left _ _) hreq)
    have hB := emitBlocks_wf_privSpec sigs fnTable fns caller hrc hpb h65 h32 htbl
      (base + kSize) ctx' Γ (pushTypes sig Δ) bodies hft hlenG (by omega)
      (by rw [hto]; omega) hlbls' hsup.1 hwfc.1
      (by rw [hto]; exact Nat.le_trans (Nat.le_max_right _ _) hreq)
    have hlenK : (QbeToRB64.emit base caller.privBase.toNat ctx' k).length = kSize :=
      rb64_emit_length base caller.privBase.toNat ctx' k
    have hB' : EmitWfPrivProp fns caller
        (base + (QbeToRB64.emit base caller.privBase.toNat ctx' k).length)
        ctx'.lbls (IsBlocksBoundary (base + kSize) ctx' bodies)
        (QbeToRB64.emitBlocks (base + kSize) caller.privBase.toNat ctx' bodies) := by
      rw [hlenK]; exact hB
    have hComb := emitWfPrivProp_append_disjoint hK hB'
      (fun _ h => Or.inl h) (fun _ h => Or.inr h)
      (fun pc h1 h2 hall => by
        rcases hall with hk | hb
        · exact hk
        · have := isBlocksBoundary_bounds _ _ bodies hb; omega)
      (fun pc h1 h2 hall => by
        rcases hall with hk | hb
        · have := isBoundary_bounds _ _ k hk; omega
        · exact hb)
    have hlblShift : ∀ info ∈ ctx'.lbls,
        IsBlocksBoundary (base + kSize) ctx' bodies info.pc ∨ info ∈ ctx.lbls := by
      intro info hmem
      have hmem' : info ∈ QbeToRB64.collectGroupLbls ctx'.toDepth ctx.depth bodies
          (base + kSize) ctx.lbls := by
        dsimp only [kSize]; rw [hto]; exact hmem
      exact collectGroupLbls_mem_isBlocksBoundary ctx' ctx.depth bodies (base + kSize) ctx.lbls
        info hmem'
    have hEmitEq : QbeToRB64.emit base caller.privBase.toNat ctx (.group bodies k) =
        QbeToRB64.emit base caller.privBase.toNat ctx' k ++
          QbeToRB64.emitBlocks (base + kSize) caller.privBase.toNat ctx' bodies := by
      dsimp only [QbeToRB64.emit, kSize]
      rw [hto]; rfl
    rw [hEmitEq]
    refine ⟨hComb.1, fun ins hm tgt ht => ?_, hComb.2.2⟩
    rcases hComb.2.1 ins hm tgt ht with hb | ⟨info, hinfo, hpcEq⟩
    · exact Or.inl hb
    · rcases hlblShift info hinfo with hbb | hout
      · exact Or.inl (Or.inr (hpcEq ▸ hbb))
      · exact Or.inr ⟨info, hout, hpcEq⟩

private theorem emitBlocks_wf_privSpec (sigs : List SigEntry) (fnTable : List FnEntry)
    (fns : Array RB64.FnInfo) (caller : RB64.FnInfo) {rs : List Ty}
    (hrc : caller.retCount.toNat = rs.length)
    (hpb : caller.privBase.toNat < caller.numSlots.toNat) (h65 : caller.numSlots.toNat < 65536)
    (h32 : caller.entry.toNat + caller.codeLen.toNat < 2 ^ 32)
    (htbl : ∀ f as bs, sigs.any (SigEntry.beq (f, as, bs)) = true →
      ∃ idx callee, lookupFnIdx fnTable f as bs = some idx ∧ idx < 2 ^ 32 ∧
        fns[idx]? = some callee ∧ callee.arity.toNat = as.length ∧
        callee.retCount.toNat = bs.length) :
    {sig : List (List Ty)} → (base : Nat) → (ctx : Ctx) →
    (Γ : List Ty) → (Δ : List (List Ty)) → (bodies : TBlocks rs sig) →
    ctx.fnTable = fnTable →
    Γ.length = ctx.depth →
    caller.entry.toNat ≤ base →
    base + QbeToRB64.sizeBlocks ctx.toDepth bodies ≤ caller.entry.toNat + caller.codeLen.toNat →
    (∀ info ∈ ctx.lbls, caller.entry.toNat ≤ info.pc ∧
      info.pc < caller.entry.toNat + caller.codeLen.toNat) →
    tblocksFiSupported sigs bodies = true →
    bodies.wfCheck Γ Δ = true →
    QbeToRB64.reqSlotsTBlocks ctx.toDepth bodies ≤ caller.privBase.toNat →
    EmitWfPrivProp fns caller base ctx.lbls (IsBlocksBoundary base ctx bodies)
      (QbeToRB64.emitBlocks base caller.privBase.toNat ctx bodies)
  | _, _, _, _, _, .nil, _, _, _, _, _, _, _, _ =>
    ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun _ hp => (by cases hp)⟩
  | _, base, ctx, Γ, Δ, .cons (ts := ts) b bs, hft, hlenG, hlo, hhi, hlbls, hsup, hwfc, hreq => by
    simp only [tblocksFiSupported, TBlocks.wfCheck, Bool.and_eq_true] at hsup hwfc
    dsimp only [QbeToRB64.reqSlotsTBlocks, QbeToRB64.sizeBlocks] at hreq hhi
    let szB := QbeToRB64.size (ctx.toDepth.pushDepth ts.length) b
    have hB := emit_wf_privSpec sigs fnTable fns caller hrc hpb h65 h32 htbl base
      (ctx.pushDepth ts.length) (pushTypes ts Γ) Δ b hft
      (by rw [pushTypes_len, hlenG]; rfl) hlo
      (by rw [ctx_pushDepth_toDepth]; omega) hlbls hsup.1 hwfc.1
      (by rw [ctx_pushDepth_toDepth]; exact Nat.le_trans (Nat.le_max_left _ _) hreq)
    have hlenB : (QbeToRB64.emit base caller.privBase.toNat (ctx.pushDepth ts.length) b).length =
        szB := by
      rw [rb64_emit_length, ctx_pushDepth_toDepth]
    have hBs := emitBlocks_wf_privSpec sigs fnTable fns caller hrc hpb h65 h32 htbl
      (base + szB) ctx Γ Δ bs hft hlenG (by omega) (by omega) hlbls hsup.2 hwfc.2
      (Nat.le_trans (Nat.le_max_right _ _) hreq)
    have hBs' : EmitWfPrivProp fns caller
        (base + (QbeToRB64.emit base caller.privBase.toNat (ctx.pushDepth ts.length) b).length)
        ctx.lbls (IsBlocksBoundary (base + szB) ctx bs)
        (QbeToRB64.emitBlocks (base + szB) caller.privBase.toNat ctx bs) := by
      rw [hlenB]; exact hBs
    dsimp only [QbeToRB64.emitBlocks]
    rw [hlenB]
    exact emitWfPrivProp_append_disjoint hB hBs'
      (fun _ h => Or.inr (Or.inl h)) (fun _ h => Or.inr (Or.inr h))
      (fun pc h1 h2 hall => by
        rcases hall with rfl | hb | hbs
        · omega
        · exact hb
        · have := isBlocksBoundary_bounds _ _ bs hbs; omega)
      (fun pc h1 h2 hall => by
        rcases hall with rfl | hb | hbs
        · omega
        · have := isBoundary_bounds _ _ b hb; rw [ctx_pushDepth_toDepth] at this; omega
        · exact hbs)
end

/-! ## 3. Function Code-Range Closure (`emit_last_isTerminator`) -/

private theorem list_getLast?_append_right {α : Type} (xs ys : List α) (hne : ys ≠ []) :
    (xs ++ ys).getLast? = ys.getLast? := by
  have hpos : 0 < ys.length := List.length_pos_iff.mpr hne
  rw [List.getLast?_eq_getElem?, List.getLast?_eq_getElem?, List.length_append,
    show xs.length + ys.length - 1 = xs.length + (ys.length - 1) by omega,
    List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

private theorem rb64_emitJumpMoves_last_isTerminator (depth dstBase tgtPc : Nat) :
    {ts : List Ty} → (args : Tup (Arg K) ts) →
    QbeToRB64.emitJumpMoves depth dstBase tgtPc args ≠ [] ∧
      ∃ ins, (QbeToRB64.emitJumpMoves depth dstBase tgtPc args).getLast? = some ins ∧
        ins.isTerminator = true := by
  intro ts args
  dsimp only [QbeToRB64.emitJumpMoves]
  split <;> (
    refine ⟨by simp, RB64.Instr.jmp (UInt32.ofNat tgtPc), ?_, rfl⟩
    rw [list_getLast?_append_right _ [RB64.Instr.jmp (UInt32.ofNat tgtPc)] (by simp)]; simp)

private theorem rb64_emitRet_last_isTerminator (depth : Nat) :
    {rs : List Ty} → (vs : Tup (Arg K) rs) →
    QbeToRB64.emitRet depth vs ≠ [] ∧
      ∃ ins, (QbeToRB64.emitRet depth vs).getLast? = some ins ∧ ins.isTerminator = true
  | [], () => ⟨by simp [QbeToRB64.emitRet], RB64.Instr.bret 0, by simp [QbeToRB64.emitRet], rfl⟩
  | [_], (.var i, ()) =>
    ⟨by simp [QbeToRB64.emitRet], RB64.Instr.bret (slotOf depth i),
      by simp [QbeToRB64.emitRet], rfl⟩
  | [_], (.imm _, ()) => by
    refine ⟨by simp [QbeToRB64.emitRet], RB64.Instr.bret (UInt16.ofNat depth), ?_, rfl⟩
    dsimp only [QbeToRB64.emitRet]
    rw [list_getLast?_append_right _ [RB64.Instr.bret (UInt16.ofNat depth)] (by simp)]; simp
  | _ :: _ :: _, _ => by
    refine ⟨by simp [QbeToRB64.emitRet], RB64.Instr.bret (UInt16.ofNat depth), ?_, rfl⟩
    dsimp only [QbeToRB64.emitRet]
    rw [list_getLast?_append_right _ [RB64.Instr.bret (UInt16.ofNat depth)] (by simp)]; simp

mutual
private theorem rb64_emit_last_isTerminator (base privBase : Nat) (ctx : Ctx) :
    {rs : List Ty} → (tf : TFlat rs) →
    QbeToRB64.emit base privBase ctx tf ≠ [] ∧
      ∃ ins, (QbeToRB64.emit base privBase ctx tf).getLast? = some ins ∧ ins.isTerminator = true
  | _, .let_ (ts := ts) op k => by
    have hk := rb64_emit_last_isTerminator
      (base + (QbeToRB64.emitOp ctx.depth privBase op).length) privBase (ctx.pushDepth ts.length) k
    refine ⟨by simp [QbeToRB64.emit, hk.1], ?_⟩
    dsimp only [QbeToRB64.emit]; rw [list_getLast?_append_right _ _ hk.1]; exact hk.2
  | _, .load t a k => by
    have hk := rb64_emit_last_isTerminator
      (base + (QbeToRB64.emitLoad ctx.depth t a).length) privBase (ctx.pushDepth 1) k
    refine ⟨by simp [QbeToRB64.emit, hk.1], ?_⟩
    dsimp only [QbeToRB64.emit]; rw [list_getLast?_append_right _ _ hk.1]; exact hk.2
  | _, .store v a k => by
    have hk := rb64_emit_last_isTerminator
      (base + (QbeToRB64.emitStore ctx.depth v a).length) privBase ctx k
    refine ⟨by simp [QbeToRB64.emit, hk.1], ?_⟩
    dsimp only [QbeToRB64.emit]; rw [list_getLast?_append_right _ _ hk.1]; exact hk.2
  | _, .call _ bs args k => by
    let pre := QbeToRB64.emitArgsTo ctx.depth ctx.depth args
    have hk := rb64_emit_last_isTerminator
      (base + pre.length + 1) privBase (ctx.pushDepth bs.length) k
    refine ⟨by simp [QbeToRB64.emit], ?_⟩
    dsimp only [QbeToRB64.emit]; rw [list_getLast?_append_right _ _ hk.1]; exact hk.2
  | _, .jnz (.imm true) t _ => rb64_emit_last_isTerminator base privBase ctx t
  | _, .jnz (.imm false) _ e => rb64_emit_last_isTerminator base privBase ctx e
  | _, .jnz (.var _) t e => by
    have ht := rb64_emit_last_isTerminator (base + 1 + QbeToRB64.size ctx.toDepth e) privBase ctx t
    refine ⟨by simp [QbeToRB64.emit], ?_⟩
    dsimp only [QbeToRB64.emit]; rw [list_getLast?_append_right _ _ ht.1]; exact ht.2
  | _, .jump j args => by
    dsimp only [QbeToRB64.emit]
    cases listLblGet? ctx.lbls j with
    | none => exact ⟨by simp, .trap, by simp, rfl⟩
    | some info => exact rb64_emitJumpMoves_last_isTerminator ctx.depth info.savedDepth info.pc args
  | _, .ret vs => rb64_emitRet_last_isTerminator ctx.depth vs
  | _, .exit _ _ => ⟨by simp [QbeToRB64.emit], .trap, by simp [QbeToRB64.emit], rfl⟩
  | _, .hlt => ⟨by simp [QbeToRB64.emit], .trap, by simp [QbeToRB64.emit], rfl⟩
  | rs, .group (sig := sig) bodies k => by
    match sig, bodies with
    | [], .nil =>
      have hk := rb64_emit_last_isTerminator base privBase
        (rb64GroupInnerCtx base ctx (TBlocks.nil (rs := rs)) k) k
      dsimp only [QbeToRB64.emit, QbeToRB64.emitBlocks]
      rw [List.append_nil]; exact hk
    | ts :: sig', .cons b bs =>
      let ctx' := rb64GroupInnerCtx base ctx (.cons (ts := ts) b bs) k
      let kSize := QbeToRB64.size ctx'.toDepth k
      have hb := rb64_emitBlocks_last_isTerminator (base + kSize) privBase ctx'
        (.cons (ts := ts) b bs) (by simp)
      have hEmitEq : QbeToRB64.emit base privBase ctx (.group (.cons (ts := ts) b bs) k) =
          QbeToRB64.emit base privBase ctx' k ++
            QbeToRB64.emitBlocks (base + kSize) privBase ctx' (.cons (ts := ts) b bs) := by
        dsimp only [QbeToRB64.emit, kSize]
        rw [rb64GroupInnerCtx_toDepth]
        rfl
      rw [hEmitEq]
      refine ⟨fun h => absurd (List.append_eq_nil_iff.mp h).2 hb.1, ?_⟩
      rw [list_getLast?_append_right _ _ hb.1]; exact hb.2

private theorem rb64_emitBlocks_last_isTerminator (base privBase : Nat) (ctx : Ctx) :
    {rs : List Ty} → {sig : List (List Ty)} → (bodies : TBlocks rs sig) → sig ≠ [] →
    QbeToRB64.emitBlocks base privBase ctx bodies ≠ [] ∧
      ∃ ins, (QbeToRB64.emitBlocks base privBase ctx bodies).getLast? = some ins ∧
        ins.isTerminator = true
  | _, _, .nil, hne => absurd rfl hne
  | _, _, .cons (ts := ts) (sig := sig') b bs, _ => by
    let codeB := QbeToRB64.emit base privBase (ctx.pushDepth ts.length) b
    have hb := rb64_emit_last_isTerminator base privBase (ctx.pushDepth ts.length) b
    match sig', bs with
    | [], .nil => simpa [QbeToRB64.emitBlocks] using hb
    | ts2 :: sig2, .cons b2 bs2 =>
      have hrest := rb64_emitBlocks_last_isTerminator (base + codeB.length) privBase ctx
        (.cons (ts := ts2) (sig := sig2) b2 bs2) (by simp)
      refine ⟨fun h => ?_, ?_⟩
      · dsimp only [QbeToRB64.emitBlocks] at h
        exact hb.1 (List.append_eq_nil_iff.mp h).1
      · rw [QbeToRB64.emitBlocks, list_getLast?_append_right _ _ hrest.1]; exact hrest.2
end

/-! ## 4. Loop Specification, `reqSlots_lt_of_compile`, and `compileModule_wf` -/

/-- Per-function compilation record produced by `QbeToRB64.compileModule`. -/
structure RB64CompiledTFlatFnSpec (R : RB64.Prog) (fnTable : List FnEntry)
    (idx : Nat) (fn : TFlatFn) (info : RB64.FnInfo) : Prop where
  getInfo : R.fns[idx]? = some info
  getName : R.fnNames[idx]? = some fn.name
  codeLenPos : 0 < info.codeLen.toNat
  codeBounds : info.entry.toNat + info.codeLen.toNat ≤ R.code.size
  codeLt32 : info.entry.toNat + info.codeLen.toNat < 2 ^ 32
  arityEq : info.arity.toNat = fn.as.length
  retCountEq : info.retCount.toNat = fn.rs.length
  privBaseEq : info.privBase.toNat = QbeToRB64.fnReqNormalSlots fn
  numSlotsEq : info.numSlots.toNat = QbeToRB64.fnReqSlots fn
  privLtSlots : info.privBase.toNat < info.numSlots.toNat
  arityLePriv : info.arity.toNat ≤ info.privBase.toNat
  reqSlotsLePriv : QbeToRB64.reqSlotsTFlat { depth := fn.as.length, lbls := [] } fn.body ≤
    info.privBase.toNat
  slotsLt65536 : info.numSlots.toNat < 65536
  codeAt : RB64CodeAt R info.entry.toNat info.privBase.toNat
    { depth := fn.as.length, lbls := [], fnTable := fnTable } fn.body
  codeLenEq : info.codeLen.toNat =
    (QbeToRB64.emit info.entry.toNat info.privBase.toNat
      { depth := fn.as.length, lbls := [], fnTable := fnTable } fn.body).length

private theorem bool_eq_true_of_not_eq_false {b : Bool} (h : ¬(!b) = true) : b = true := by
  cases b <;> simp_all

private theorem getElem?_array_push_lt {α : Type} (arr : Array α) (x : α) {i : Nat}
    (hi : i < arr.size) : (arr.push x)[i]? = arr[i]? := by
  have hne : i ≠ arr.size := by omega
  simp [Array.getElem?_push, hne]

private theorem compileTFlatFnsLoop_spec (fnTable : List FnEntry) :
    ∀ (rest : List TFlatFn) (codeAcc : Array RB64.Instr) (infoAcc : Array RB64.FnInfo)
      (nameAcc : Array String) {R : RB64.Prog},
    infoAcc.size = nameAcc.size →
    (∀ fn ∈ rest, fn.as.length < 65536 ∧ fn.rs.length < 65536) →
    QbeToRB64.compileTFlatFnsLoop fnTable rest codeAcc infoAcc nameAcc = .ok R →
    R.code.size < 2 ^ 32 ∧
    R.fns.size < 2 ^ 32 ∧
    R.fns.size = infoAcc.size + rest.length ∧
    R.fnNames.size = nameAcc.size + rest.length ∧
    codeAcc.size ≤ R.code.size ∧
    (∀ i, i < codeAcc.size → R.code[i]? = codeAcc[i]?) ∧
    (∀ i, i < infoAcc.size → R.fns[i]? = infoAcc[i]? ∧ R.fnNames[i]? = nameAcc[i]?) ∧
    (∀ j fn, j < rest.length → rest[j]? = some fn →
      ∃ info, RB64CompiledTFlatFnSpec R fnTable (infoAcc.size + j) fn info)
  | [], codeAcc, infoAcc, nameAcc, R, _, _, hloop => by
    dsimp only [QbeToRB64.compileTFlatFnsLoop] at hloop
    split at hloop; · cases hloop
    rename_i h32
    obtain rfl := Except.ok.inj hloop
    have h32' := bool_eq_true_of_not_eq_false h32
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h32'
    exact ⟨h32'.1, h32'.2, by simp, by simp, Nat.le_refl _, fun _ _ => rfl,
      fun _ _ => ⟨rfl, rfl⟩, fun j _ hj _ => by simp at hj⟩
  | fn :: rest, codeAcc, infoAcc, nameAcc, R, hsz, hlen65, hloop => by
    dsimp only [QbeToRB64.compileTFlatFnsLoop] at hloop
    have hfn65 := hlen65 fn List.mem_cons_self
    cases hstep : QbeToRB64.compileTFlatStep fnTable codeAcc.size fn with
    | error e => rw [hstep] at hloop; cases hloop
    | ok res =>
      rw [hstep] at hloop
      rcases res with ⟨codeArr, info, nm⟩
      dsimp only at hloop
      dsimp only [QbeToRB64.compileTFlatStep] at hstep
      split at hstep; · cases hstep
      rename_i hns
      split at hstep; · cases hstep
      rename_i hce
      cases hstep
      let normalSlots := QbeToRB64.fnReqNormalSlots fn
      let numSlots := normalSlots + QbeToRB64.privSlotCount
      let ctx0 : Ctx := { depth := fn.as.length, lbls := [], fnTable := fnTable }
      let fnCode := QbeToRB64.emit codeAcc.size normalSlots ctx0 fn.body
      have hns' : numSlots < 65536 := of_decide_eq_true (bool_eq_true_of_not_eq_false hns)
      have hce' : codeAcc.size + fnCode.length < 2 ^ 32 :=
        of_decide_eq_true (bool_eq_true_of_not_eq_false hce)
      let info0 : RB64.FnInfo := {
        entry := UInt32.ofNat codeAcc.size
        codeLen := UInt32.ofNat fnCode.length
        arity := UInt16.ofNat fn.as.length
        retCount := UInt16.ofNat fn.rs.length
        numSlots := UInt16.ofNat numSlots
        privBase := UInt16.ofNat normalSlots
      }
      change QbeToRB64.compileTFlatFnsLoop fnTable rest (codeAcc ++ fnCode.toArray)
        (infoAcc.push info0) (nameAcc.push fn.name) = .ok R at hloop
      have hinfoEntry : info0.entry.toNat = codeAcc.size := by
        dsimp only [info0]; rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      have hinfoLen : info0.codeLen.toNat = fnCode.length := by
        dsimp only [info0]; rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      have hinfoArity : info0.arity.toNat = fn.as.length := by
        dsimp only [info0]; rw [UInt16.toNat_ofNat', Nat.mod_eq_of_lt hfn65.1]
      have hinfoRet : info0.retCount.toNat = fn.rs.length := by
        dsimp only [info0]; rw [UInt16.toNat_ofNat', Nat.mod_eq_of_lt hfn65.2]
      have hinfoSlots : info0.numSlots.toNat = numSlots := by
        dsimp only [info0]; rw [UInt16.toNat_ofNat', Nat.mod_eq_of_lt hns']
      have hinfoPriv : info0.privBase.toNat = normalSlots := by
        dsimp only [info0]; rw [UInt16.toNat_ofNat', Nat.mod_eq_of_lt (by
          dsimp only [numSlots, QbeToRB64.privSlotCount] at hns'; omega)]
      have hlenPos : 0 < fnCode.length := by
        change 0 < (QbeToRB64.emit codeAcc.size normalSlots ctx0 fn.body).length
        rw [rb64_emit_length]; exact rb64_size_pos _ _
      have hih := compileTFlatFnsLoop_spec fnTable rest (codeAcc ++ fnCode.toArray)
        (infoAcc.push info0) (nameAcc.push fn.name) (by simp [hsz])
        (fun f hf => hlen65 f (List.mem_cons_of_mem fn hf)) hloop
      rcases hih with ⟨hc32, hf32, hfLen, hnLen, hcodeLe, hcodeAt, hprev, hrest⟩
      have hszArr : (codeAcc ++ fnCode.toArray).size = codeAcc.size + fnCode.length := by simp
      refine ⟨hc32, hf32, by rw [Array.size_push] at hfLen; simp only [List.length_cons]; omega,
        by rw [Array.size_push] at hnLen; simp only [List.length_cons]; omega,
        by omega,
        fun i hi => by rw [hcodeAt i (by omega), Array.getElem?_append_left hi],
        fun i hi => by
          have hi' : i < (infoAcc.push info0).size := by rw [Array.size_push]; omega
          rcases hprev i hi' with ⟨h1, h2⟩
          rw [getElem?_array_push_lt _ _ hi] at h1
          rw [getElem?_array_push_lt _ _ (hsz ▸ hi)] at h2
          exact ⟨h1, h2⟩,
        fun j fn' hj hget => ?_⟩
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
        subst hget
        have hidxInfo : infoAcc.size < (infoAcc.push info0).size := by simp
        have hpInfo : R.fns[infoAcc.size]? = some info0 := by
          rw [(hprev infoAcc.size hidxInfo).1, Array.getElem?_push_size]
        have hpName : R.fnNames[infoAcc.size]? = some fn.name := by
          have hpn := (hprev infoAcc.size hidxInfo).2
          rw [hsz] at hpn; rw [hsz, hpn, Array.getElem?_push_size]
        have hslice : RB64.CodeSliceAt R.code codeAcc.size fnCode := fun k hk => by
          rw [hcodeAt _ (by omega), Array.getElem?_append_right (Nat.le_add_right _ _)]
          simp [Nat.add_sub_cancel_left]
        refine ⟨info0, hpInfo, hpName, by omega, by omega, by omega, hinfoArity, hinfoRet,
          hinfoPriv, hinfoSlots,
          by dsimp only [numSlots, QbeToRB64.privSlotCount] at hinfoSlots; omega,
          by rw [hinfoArity, hinfoPriv]; exact Nat.le_max_left _ _,
          by rw [hinfoPriv]; exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _),
          by omega, ?_, ?_⟩
        · dsimp only [RB64CodeAt]; rw [hinfoEntry, hinfoPriv]; exact hslice
        · rw [hinfoEntry, hinfoPriv]; exact hinfoLen
      | succ j' =>
        simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj
        simp only [List.getElem?_cons_succ] at hget
        rcases hrest j' fn' hj hget with ⟨info', hs'⟩
        have heq : (infoAcc.push info0).size + j' = infoAcc.size + (j' + 1) := by
          rw [Array.size_push]; omega
        rw [heq] at hs'
        exact ⟨info', hs'⟩

private theorem tflatFiSupported_of_checkTFlatErr (sigs : List SigEntry) (fnName : String) :
    {rs : List Ty} → (tf : TFlat rs) →
    checkTFlatErr sigs fnName tf = .ok () → tflatFiSupported sigs tf = true
  | _, .let_ _ k, h => by
    dsimp only [checkTFlatErr] at h; dsimp only [tflatFiSupported]
    split at h
    · next hok =>
      simp only [hok, Bool.true_and]
      exact tflatFiSupported_of_checkTFlatErr sigs fnName k h
    · cases h
  | _, .load _ _ k, h => by
    dsimp only [checkTFlatErr] at h; dsimp only [tflatFiSupported]
    split at h
    · next hok =>
      simp only [hok, Bool.true_and]
      exact tflatFiSupported_of_checkTFlatErr sigs fnName k h
    · cases h
  | _, .store _ _ k, h => by
    dsimp only [checkTFlatErr] at h; dsimp only [tflatFiSupported]
    split at h
    · next hok =>
      simp only [hok, Bool.true_and]
      exact tflatFiSupported_of_checkTFlatErr sigs fnName k h
    · cases h
  | _, .call _ _ _ k, h => by
    dsimp only [checkTFlatErr] at h; dsimp only [tflatFiSupported]
    split at h
    · next hok =>
      simp only [hok, Bool.true_and]
      exact tflatFiSupported_of_checkTFlatErr sigs fnName k h
    · cases h
  | _, .jnz _ t e, h => by
    dsimp only [checkTFlatErr, bind, Except.bind] at h
    cases ht : checkTFlatErr sigs fnName t with
    | error _ => rw [ht] at h; cases h
    | ok u =>
      cases u; rw [ht] at h; simp only [tflatFiSupported, Bool.and_eq_true]
      exact ⟨tflatFiSupported_of_checkTFlatErr sigs fnName t ht,
        tflatFiSupported_of_checkTFlatErr sigs fnName e h⟩
  | _, .jump _ _, _ | _, .ret _, _ | _, .hlt, _ | _, .exit _ _, _ => rfl
  | _, .group bodies k, h => by
    dsimp only [checkTFlatErr, bind, Except.bind] at h
    cases hb : checkTBlocksErr sigs fnName bodies with
    | error _ => rw [hb] at h; cases h
    | ok u =>
      cases u; rw [hb] at h; simp only [tflatFiSupported, Bool.and_eq_true]
      exact ⟨tblocksFiSupported_of_checkTBlocksErr sigs fnName bodies hb,
        tflatFiSupported_of_checkTFlatErr sigs fnName k h⟩
where
  tblocksFiSupported_of_checkTBlocksErr (sigs : List SigEntry) (fnName : String) :
      {rs : List Ty} → {sig : List (List Ty)} → (bodies : TBlocks rs sig) →
      checkTBlocksErr sigs fnName bodies = .ok () → tblocksFiSupported sigs bodies = true
    | _, _, .nil, _ => rfl
    | _, _, .cons b bs, h => by
      dsimp only [checkTBlocksErr, bind, Except.bind] at h
      cases hb : checkTFlatErr sigs fnName b with
      | error _ => rw [hb] at h; cases h
      | ok u =>
        cases u; rw [hb] at h; simp only [tblocksFiSupported, Bool.and_eq_true]
        exact ⟨tflatFiSupported_of_checkTFlatErr sigs fnName b hb,
          tblocksFiSupported_of_checkTBlocksErr sigs fnName bs h⟩

private theorem reifyCheckFns_ok_iff (sigs : List SigEntry) :
    ∀ (fns : List Fn) (flatFns : List TFlatFn),
      reifyCheckFns sigs fns = .ok flatFns →
      flatFns = fns.map fnToTFlatFn ∧
      ∀ fn ∈ fns, fn.as.all tyFiSupported = true ∧
        fn.rs.all tyFiSupported = true ∧
        fn.as.length < 65536 ∧ fn.rs.length < 65536 ∧
        (reifyFunc fn.body).wfCheck (pushTypes fn.as []) [] = true ∧
        tflatFiSupported sigs (reifyFunc fn.body) = true
  | [], _, h => by
    dsimp only [reifyCheckFns] at h; obtain rfl := Except.ok.inj h
    exact ⟨rfl, fun _ hm => by simp at hm⟩
  | fn :: rest, _, h => by
    dsimp only [reifyCheckFns] at h
    cases h1 : reifyCheckFnErr sigs fn with
    | error _ => rw [h1] at h; cases h
    | ok ff =>
      rw [h1] at h
      cases h2 : reifyCheckFns sigs rest with
      | error _ => rw [h2] at h; cases h
      | ok rest' =>
        rw [h2] at h; obtain rfl := Except.ok.inj h
        have hspec1 : ff = fnToTFlatFn fn ∧ fn.as.all tyFiSupported = true ∧
            fn.rs.all tyFiSupported = true ∧ fn.as.length < 65536 ∧ fn.rs.length < 65536 ∧
            (reifyFunc fn.body).wfCheck (pushTypes fn.as []) [] = true ∧
            tflatFiSupported sigs (reifyFunc fn.body) = true := by
          dsimp only [reifyCheckFnErr] at h1
          cases hs : checkFnSigAndSlots fn.name fn.as fn.rs with
          | error _ => rw [hs] at h1; cases h1
          | ok u =>
            cases u; rw [hs] at h1; dsimp only at h1
            split at h1; · cases h1
            rename_i h3
            cases hchk : checkTFlatErr sigs fn.name (reifyFunc fn.body) with
            | error _ => rw [hchk] at h1; cases h1
            | ok u' =>
              cases u'; rw [hchk] at h1; obtain rfl := Except.ok.inj h1
              dsimp only [checkFnSigAndSlots] at hs
              split at hs; · cases hs
              rename_i hs1
              split at hs; · cases hs
              rename_i hs2
              have hs1' := bool_eq_true_of_not_eq_false hs1
              have hs2' := bool_eq_true_of_not_eq_false hs2
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hs1' hs2'
              exact ⟨rfl, hs1'.1, hs1'.2, hs2'.1, hs2'.2, bool_eq_true_of_not_eq_false h3,
                tflatFiSupported_of_checkTFlatErr sigs fn.name _ hchk⟩
        obtain ⟨hEqRest, hSpecRest⟩ := reifyCheckFns_ok_iff sigs rest rest' h2
        refine ⟨by rw [hspec1.1, hEqRest, List.map_cons], fun g hg => ?_⟩
        simp only [List.mem_cons] at hg
        rcases hg with rfl | hg
        · exact hspec1.2
        · exact hSpecRest g hg

private theorem mapIdx_map_comp {α β γ : Type _} (g : α → β) (f : Nat → β → γ) (xs : List α) :
    (xs.map g).mapIdx f = xs.mapIdx (fun i x => f i (g x)) := by
  apply List.ext_getElem?; intro i
  simp only [List.getElem?_mapIdx, List.getElem?_map]
  cases xs[i]? <;> rfl

private theorem compileModule_meta_aux {M : Module} {R : RB64.Prog}
    (h : QbeToRB64.compileModule M = .ok R) :
    let sigs := M.fns.map Fn.sig
    let fnTable := M.fns.mapIdx fun idx fn => (fn.name, idx, fn.as, fn.rs)
    M.externs = [] ∧ (R.fnNames.toList).Nodup ∧
    R.fnNames = (M.fns.map (·.name)).toArray ∧
    (∀ fn ∈ M.fns, fn.as.all tyFiSupported = true ∧ fn.rs.all tyFiSupported = true ∧
      fn.as.length < 65536 ∧ fn.rs.length < 65536 ∧
      (reifyFunc fn.body).wfCheck (pushTypes fn.as []) [] = true ∧
      tflatFiSupported sigs (reifyFunc fn.body) = true) ∧
    R.code.size < 2 ^ 32 ∧ R.fns.size < 2 ^ 32 ∧
    R.fns.size = M.fns.length ∧ R.fnNames.size = M.fns.length ∧
    (∀ idx fn, idx < M.fns.length → M.fns[idx]? = some fn →
      ∃ info, RB64CompiledTFlatFnSpec R fnTable idx (fnToTFlatFn fn) info) := by
  dsimp only [QbeToRB64.compileModule] at h
  split at h; · cases h
  rename_i hex
  split at h; · cases h
  rename_i hnd
  have hexEmpty : M.externs = [] := by
    have := bool_eq_true_of_not_eq_false hex
    cases h0 : M.externs <;> simp_all [List.isEmpty]
  have hnodup : M.namesNodup :=
    Module.namesNodup_of_checkNamesNodup (bool_eq_true_of_not_eq_false hnd)
  let sigs := M.fns.map Fn.sig
  cases hrf : reifyCheckFns sigs M.fns with
  | error _ => rw [hrf] at h; cases h
  | ok flatFns =>
    rw [hrf] at h; dsimp only at h
    obtain ⟨hFlatEq, hallSpec⟩ := reifyCheckFns_ok_iff sigs M.fns flatFns hrf
    have htblEq :
        flatFns.mapIdx (fun idx fn => (fn.name, idx, fn.as, fn.rs)) =
          M.fns.mapIdx (fun idx fn => (fn.name, idx, fn.as, fn.rs)) := by
      rw [hFlatEq, mapIdx_map_comp]; rfl
    have hloop := compileTFlatFnsLoop_spec
      (flatFns.mapIdx fun idx fn => (fn.name, idx, fn.as, fn.rs))
      flatFns #[] #[] #[] rfl
      (fun ff hm => by
        rw [hFlatEq] at hm
        obtain ⟨fn, hfn, rfl⟩ := List.mem_map.mp hm
        exact ⟨(hallSpec fn hfn).2.2.1, (hallSpec fn hfn).2.2.2.1⟩) h
    rcases hloop with ⟨hc32, hf32, hfLen, hnLen, _, _, _, hspec⟩
    have hfLen' : R.fns.size = M.fns.length := by
      rw [hfLen, Array.size_empty, Nat.zero_add, hFlatEq, List.length_map]
    have hnLen' : R.fnNames.size = M.fns.length := by
      rw [hnLen, Array.size_empty, Nat.zero_add, hFlatEq, List.length_map]
    have hspec' : ∀ idx fn, idx < M.fns.length → M.fns[idx]? = some fn →
        ∃ info, RB64CompiledTFlatFnSpec R (M.fns.mapIdx fun idx fn => (fn.name, idx, fn.as, fn.rs))
          idx (fnToTFlatFn fn) info := by
      intro idx fn hi hget
      have hff : flatFns[idx]? = some (fnToTFlatFn fn) := by
        rw [hFlatEq, List.getElem?_map, hget]; rfl
      have hlt : idx < flatFns.length := by rw [hFlatEq, List.length_map]; exact hi
      rcases hspec idx (fnToTFlatFn fn) hlt hff with ⟨info, hs⟩
      rw [Array.size_empty, Nat.zero_add, htblEq] at hs
      exact ⟨info, hs⟩
    have hnamesList : R.fnNames.toList = M.fns.map Fn.name := by
      apply List.ext_getElem?; intro i
      rw [Array.getElem?_toList]
      by_cases hi : i < M.fns.length
      · have hfg := List.getElem?_eq_getElem hi
        rcases hspec' i M.fns[i] hi hfg with ⟨_, hs⟩
        rw [hs.getName, List.getElem?_map, hfg]; rfl
      · rw [Array.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
    have hnamesArr : R.fnNames = (M.fns.map (·.name)).toArray := by
      rw [← hnamesList, Array.toArray_toList]
    have hnodupNames : (R.fnNames.toList).Nodup := by
      rw [hnamesList]
      dsimp only [Module.namesNodup, Module.names] at hnodup
      rw [hexEmpty, List.map_nil, List.append_nil] at hnodup
      exact hnodup
    exact ⟨hexEmpty, hnodupNames, hnamesArr, hallSpec, hc32, hf32, hfLen', hnLen', hspec'⟩

private theorem namesNodup_of_nodup : ∀ {l : List String}, l.Nodup → namesNodup l = true
  | [], _ => rfl
  | x :: xs, hnd => by
    simp only [List.nodup_cons] at hnd
    simp only [namesNodup, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not]
    exact ⟨hnd.1, namesNodup_of_nodup hnd.2⟩

private theorem wfRange_of_all {code : Array RB64.Instr} {fns : Array RB64.FnInfo}
    {caller : RB64.FnInfo} :
    ∀ (xs : List RB64.Instr) (start : Nat),
      RB64.CodeSliceAt code start xs →
      (∀ ins ∈ xs, ins.wf fns caller = true) →
      RB64.wfRange code fns caller start xs.length = true
  | [], _, _, _ => rfl
  | x :: xs, start, hslice, hall => by
    have hx : code[start]? = some x := RB64.codeSliceAt_head hslice
    have hwfX : x.wf fns caller = true := hall x List.mem_cons_self
    have htail : RB64.CodeSliceAt code (start + 1) xs := (RB64.codeSliceAt_cons.mp hslice).2
    have hrec := wfRange_of_all xs (start + 1) htail
      (fun y hy => hall y (List.mem_cons_of_mem x hy))
    simp only [List.length_cons, RB64.wfRange, hx, hwfX, hrec, Bool.true_and]

private theorem extractSlice_eq_toArray {code : Array RB64.Instr} {fn : RB64.FnInfo}
    {xs : List RB64.Instr} (hlen : fn.codeLen.toNat = xs.length)
    (hslice : RB64.CodeSliceAt code fn.entry.toNat xs) :
    RB64.extractSlice code fn = xs.toArray := by
  apply Array.ext
  · simp [RB64.extractSlice, hlen]
  · intro i hi1 hi2
    simp only [RB64.extractSlice, Array.getElem_map, Array.getElem_range]
    have hi : i < xs.length := by simpa using hi2
    have hg := hslice i hi
    rw [List.getElem?_eq_getElem hi] at hg
    simp only [Array.getD]
    split
    · next hlt =>
      rw [Array.getElem?_eq_getElem hlt, Option.some.injEq] at hg
      simpa using hg
    · next hge =>
      rw [Array.getElem?_eq_none (Nat.le_of_not_lt hge)] at hg; cases hg

private theorem getElem_eq_of_nodup {l : List String} (hnd : l.Nodup) {i j : Nat}
    (hi : i < l.length) (hj : j < l.length) (heq : l[i] = l[j]) : i = j := by
  induction l generalizing i j with
  | nil => simp at hi
  | cons y ys ih =>
    simp only [List.nodup_cons] at hnd
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        exact absurd (heq ▸ List.getElem_mem _) hnd.1
    | succ i' =>
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        exact absurd (heq.symm ▸ List.getElem_mem _) hnd.1
      | succ j' =>
        simp only [List.getElem_cons_succ] at heq
        exact congrArg Nat.succ (ih hnd.2 (by simp at hi; omega) (by simp at hj; omega) heq)

private theorem findIdx?_loop_eq : ∀ {arr : Array String} {x : String} {k idx : Nat},
    arr.toList.Nodup → k ≤ idx → idx < arr.size → arr[idx]? = some x →
    Array.findIdx?.loop (· == x) arr k = some idx := by
  intro arr x k idx hnd hk hlt hget
  have hdiff : ∀ d, idx = k + d → Array.findIdx?.loop (· == x) arr k = some idx := by
    intro d
    induction d generalizing k with
    | zero =>
      intro hd; subst hd; rw [Array.findIdx?.loop]; simp only [hlt, dite_true]
      have hkx : arr[idx] = x := by
        rw [Array.getElem?_eq_getElem hlt] at hget; exact Option.some.inj hget
      simp [hkx]
    | succ d' ih =>
      intro hd; rw [Array.findIdx?.loop]; have hklt : k < arr.size := by omega
      simp only [hklt, dite_true]
      have hne : arr[k] ≠ x := by
        intro heq
        have hidxget : arr[idx] = x := by
          rw [Array.getElem?_eq_getElem hlt] at hget; exact Option.some.inj hget
        have hdup : arr.toList[k] = arr.toList[idx] := by
          simp only [Array.getElem_toList]; exact heq.trans hidxget.symm
        have := getElem_eq_of_nodup hnd (by simpa using hklt) (by simpa using hlt) hdup; omega
      have hbeq : (arr[k] == x) = false := beq_false_of_ne hne
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]; exact ih (by omega) (by omega)
  exact hdiff (idx - k) (by omega)

/-- Every function in a successfully compiled module satisfies the pure `Nat` slot bound
`fnReqSlots (fnToTFlatFn fn) < 65536` (`fnReqNormalSlots + privSlotCount < 65536`). -/
theorem reqSlots_lt_of_compile {M : Module} {R : RB64.Prog}
    (hc : QbeToRB64.compileModule M = .ok R) {fn : Fn} (hfn : fn ∈ M.fns) :
    QbeToRB64.fnReqSlots (fnToTFlatFn fn) < 65536 := by
  have hm := compileModule_meta_aux hc
  rcases hm with ⟨_, _, _, _, _, _, _, _, hspec⟩
  rcases List.getElem_of_mem hfn with ⟨idx, hlt, hfeq⟩
  have hget : M.fns[idx]? = some fn := by rw [← hfeq]; exact List.getElem?_eq_getElem hlt
  rcases hspec idx fn hlt hget with ⟨info, hs⟩
  rw [← hs.numSlotsEq]
  exact hs.slotsLt65536

/-- Full structural well-formedness, closure, `privOk`, function names, and per-function slot
bounds of `QbeToRB64.compileModule` matching the frozen `PR3` `CompileModuleWf` contract. -/
theorem compileModule_wf : CompileModuleWf := by
  intro M R hc
  have hm := compileModule_meta_aux hc
  rcases hm with ⟨_, hnodupNames, hnamesArr, hallSpec, hc32, hf32, hfLen, hnLen, hspec⟩
  let sigs := M.fns.map Fn.sig
  let fnTable := M.fns.mapIdx fun idx fn => (fn.name, idx, fn.as, fn.rs)
  have htbl : ∀ f as bs, sigs.any (SigEntry.beq (f, as, bs)) = true →
      ∃ idx callee, lookupFnIdx fnTable f as bs = some idx ∧ idx < 2 ^ 32 ∧
        R.fns[idx]? = some callee ∧ callee.arity.toNat = as.length ∧
        callee.retCount.toNat = bs.length := by
    intro f as bs hany
    rcases lookupFn_eq_lookupFnIdx M f as bs hany with ⟨idx, fn, hlt, hget, _, hlu, h1, h2, _⟩
    rcases hspec idx fn hlt hget with ⟨callee, hs⟩
    exact ⟨idx, callee, hlu, by omega, hs.getInfo,
      hs.arityEq.trans (congrArg List.length h1),
      hs.retCountEq.trans (congrArg List.length h2)⟩
  have hallFnProp : ∀ idx (hi : idx < R.fns.size),
      let info := R.fns[idx]
      0 < info.codeLen.toNat ∧
      info.entry.toNat + info.codeLen.toNat ≤ R.code.size ∧
      info.arity.toNat ≤ info.privBase.toNat ∧
      info.privBase.toNat ≤ info.numSlots.toNat ∧
      RB64.wfRange R.code R.fns info info.entry.toNat info.codeLen.toNat = true ∧
      RB64.FnInfo.closed R.code info = true ∧
      RB64.fnPrivOk R.fns info (RB64.extractSlice R.code info)
        (RB64.computeTargets info.entry.toNat (RB64.extractSlice R.code info)) = true := by
    intro idx hi
    have hiM : idx < M.fns.length := by omega
    have hfnGet : M.fns[idx]? = some M.fns[idx] := List.getElem?_eq_getElem hiM
    rcases hspec idx M.fns[idx] hiM hfnGet with ⟨info, hs⟩
    dsimp only [fnToTFlatFn] at hs
    have hgetI : R.fns[idx] = info := by
      have := hs.getInfo; rw [Array.getElem?_eq_getElem hi] at this; exact Option.some.inj this
    dsimp only; rw [hgetI]
    have hmemFn : M.fns[idx] ∈ M.fns := List.getElem_mem hiM
    have hfnSpec := hallSpec M.fns[idx] hmemFn
    let ctx0 : Ctx := { depth := M.fns[idx].as.length, lbls := [], fnTable := fnTable }
    let xs := QbeToRB64.emit info.entry.toNat info.privBase.toNat ctx0 (reifyFunc M.fns[idx].body)
    have hCodeLenXs : info.codeLen.toNat = xs.length := hs.codeLenEq
    have hEmit := emit_wf_privSpec sigs fnTable R.fns info hs.retCountEq hs.privLtSlots
      hs.slotsLt65536 hs.codeLt32 htbl info.entry.toNat ctx0 (pushTypes M.fns[idx].as []) []
      (reifyFunc M.fns[idx].body) rfl (by simp [ctx0, pushTypes_len]) (Nat.le_refl _)
      (by
        rw [← rb64_emit_length info.entry.toNat info.privBase.toNat ctx0, ← hCodeLenXs]
        exact Nat.le_refl _)
      (fun _ hm => by cases hm) hfnSpec.2.2.2.2.2 hfnSpec.2.2.2.2.1 hs.reqSlotsLePriv
    have hCodeAtXs : RB64.CodeSliceAt R.code info.entry.toNat xs := hs.codeAt
    have hwfr : RB64.wfRange R.code R.fns info info.entry.toNat info.codeLen.toNat = true := by
      rw [hCodeLenXs]
      exact wfRange_of_all xs info.entry.toNat hCodeAtXs hEmit.1
    have hclosed : RB64.FnInfo.closed R.code info = true := by
      dsimp only [RB64.FnInfo.closed]
      have hlast := rb64_emit_last_isTerminator info.entry.toNat info.privBase.toNat ctx0
        (reifyFunc M.fns[idx].body)
      rcases hlast.2 with ⟨ins, hins, hterm⟩
      rw [List.getLast?_eq_getElem?] at hins
      have hpos : 0 < xs.length := by rw [← hCodeLenXs]; exact hs.codeLenPos
      have hget : R.code[info.entry.toNat + (xs.length - 1)]? = xs[xs.length - 1]? :=
        hCodeAtXs (xs.length - 1) (by omega)
      rw [hins] at hget
      rw [hCodeLenXs, show info.entry.toNat + xs.length - 1 = info.entry.toNat + (xs.length - 1)
        by omega, hget]
      exact hterm
    have hprivOk : RB64.fnPrivOk R.fns info (RB64.extractSlice R.code info)
        (RB64.computeTargets info.entry.toNat (RB64.extractSlice R.code info)) = true := by
      have hExt : RB64.extractSlice R.code info = xs.toArray :=
        extractSlice_eq_toArray hCodeLenXs hCodeAtXs
      dsimp only [RB64.fnPrivOk]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨hs.arityLePriv, Nat.le_of_lt hs.privLtSlots⟩, ?_⟩
      rw [hExt]
      apply fnPrivOkLoop_of_privSpec R.fns info xs.toArray
        (RB64.computeTargets info.entry.toNat xs.toArray) _ xs.toArray.size 0 (by simp)
        (fun k _ => by omega)
      intro p hp hpf
      have hp' : p < xs.length := by simpa using hp
      have hpf' : (xs[p]'hp').privFree R.fns info = false := by simpa using hpf
      rcases hEmit.2.2 p hp' hpf' with
        ⟨k, hkEq, hk3, hb1, hb2, sext, d, sa, sb, hsext, hd, hsa, hsb, hdsb, g0, g1, g2⟩
      change k + 3 ≤ xs.length at hk3
      have hno1 : (RB64.computeTargets info.entry.toNat xs.toArray).getD (k + 1) true = false := by
        apply computeTargets_getD_false info.entry.toNat (k + 1) xs.toArray
          (by rw [List.size_toArray]; omega)
        intro ins hm tgt ht heq
        have hm' : ins ∈ xs := by simpa using hm
        rcases hEmit.2.1 ins hm' tgt ht with hb | ⟨_, hmem, _⟩
        · rw [heq, ← Nat.add_assoc] at hb; exact hb1 hb
        · cases hmem
      have hno2 : (RB64.computeTargets info.entry.toNat xs.toArray).getD (k + 2) true = false := by
        apply computeTargets_getD_false info.entry.toNat (k + 2) xs.toArray
          (by rw [List.size_toArray]; omega)
        intro ins hm tgt ht heq
        have hm' : ins ∈ xs := by simpa using hm
        rcases hEmit.2.1 ins hm' tgt ht with hb | ⟨_, hmem, _⟩
        · rw [heq, ← Nat.add_assoc] at hb; exact hb2 hb
        · cases hmem
      refine ⟨k, hkEq, by rw [List.size_toArray]; omega,
        by simp [RB64.noInteriorTgt, hno1, hno2],
        sext, d, sa, sb, hsext, hd, hsa, hsb, hdsb,
        by simpa [List.getElem?_toArray] using g0,
        by simpa [List.getElem?_toArray] using g1,
        by simpa [List.getElem?_toArray] using g2⟩
    exact ⟨hs.codeLenPos, hs.codeBounds, hs.arityLePriv, Nat.le_of_lt hs.privLtSlots,
      hwfr, hclosed, hprivOk⟩
  refine ⟨?_, ?_, ?_, hnamesArr, ?_⟩
  · dsimp only [RB64.Prog.wf]
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Array.all_eq_true]
    refine ⟨⟨⟨⟨hfLen.trans hnLen.symm, hc32⟩, hf32⟩, namesNodup_of_nodup hnodupNames⟩,
      fun idx hi => ?_⟩
    have hp := hallFnProp idx hi
    exact ⟨⟨⟨⟨hp.1, hp.2.1⟩, hp.2.2.1⟩, hp.2.2.2.1⟩, hp.2.2.2.2.1⟩
  · dsimp only [RB64.Prog.closed]
    rw [Array.all_eq_true]
    exact fun idx hi => (hallFnProp idx hi).2.2.2.2.2.1
  · dsimp only [RB64.Prog.privOk]
    rw [Array.all_eq_true]
    exact fun idx hi => (hallFnProp idx hi).2.2.2.2.2.2
  · intro g hg
    rcases List.getElem_of_mem hg with ⟨idx, hlt, hfeq⟩
    have hget : M.fns[idx]? = some g := by rw [← hfeq]; exact List.getElem?_eq_getElem hlt
    rcases hspec idx g hlt hget with ⟨info, hs⟩
    have hfind : R.findFn g.name = some idx := by
      dsimp only [RB64.Prog.findFn, Array.findIdx?]
      exact findIdx?_loop_eq hnodupNames (Nat.zero_le idx) (by omega) hs.getName
    exact ⟨idx, info, hfind, hs.getInfo, hs.arityEq, hs.retCountEq, hs.privLtSlots, hs.slotsLt65536⟩

/-- Detailed compiled function metadata for every `fn ∈ M.fns` after `QbeToRB64.compileModule`,
used by `CompileLemmas.lean` to prove `CompileModuleSoundOfBundle`. -/
theorem compileModule_fn_info {M : Module} {R : RB64.Prog}
    (hc : QbeToRB64.compileModule M = .ok R) {fn : Fn} (hfn : fn ∈ M.fns) :
    ∃ idx info,
      M.fns[idx]? = some fn ∧
      R.fns[idx]? = some info ∧
      R.fnNames[idx]? = some fn.name ∧
      R.findFn fn.name = some idx ∧
      tflatFiSupported (M.fns.map Fn.sig) (reifyFunc fn.body) = true ∧
      info.codeLen.toNat = QbeToRB64.size { depth := fn.as.length, lbls := [] }
        (reifyFunc fn.body) ∧
      info.entry.toNat + info.codeLen.toNat ≤ R.code.size ∧
      info.entry.toNat + info.codeLen.toNat < 2 ^ 32 ∧
      info.arity.toNat = fn.as.length ∧
      info.retCount.toNat = fn.rs.length ∧
      info.arity.toNat ≤ info.privBase.toNat ∧
      info.privBase.toNat < info.numSlots.toNat ∧
      info.numSlots.toNat < 65536 ∧
      QbeToRB64.reqSlotsTFlat { depth := fn.as.length, lbls := [] } (reifyFunc fn.body) ≤
        info.privBase.toNat ∧
      RB64CodeAt R info.entry.toNat info.privBase.toNat
        { depth := fn.as.length, lbls := [],
          fnTable := M.fns.mapIdx fun idx fn => (fn.name, idx, fn.as, fn.rs) }
        (reifyFunc fn.body) := by
  have hm := compileModule_meta_aux hc
  rcases hm with ⟨_, hnodupNames, _, hallSpec, _, _, _, hnLen, hspec⟩
  rcases List.getElem_of_mem hfn with ⟨idx, hlt, hfeq⟩
  have hfnGet : M.fns[idx]? = some fn := by rw [← hfeq]; exact List.getElem?_eq_getElem hlt
  rcases hspec idx fn hlt hfnGet with ⟨info, hs⟩
  have hsup := hallSpec fn hfn
  have hfind : R.findFn fn.name = some idx := by
    dsimp only [RB64.Prog.findFn, Array.findIdx?]
    exact findIdx?_loop_eq hnodupNames (Nat.zero_le idx) (by omega) hs.getName
  exact ⟨idx, info, hfnGet, hs.getInfo, hs.getName, hfind, hsup.2.2.2.2.2,
    by rw [hs.codeLenEq, rb64_emit_length]; rfl,
    hs.codeBounds, hs.codeLt32, hs.arityEq, hs.retCountEq, hs.arityLePriv,
    hs.privLtSlots, hs.slotsLt65536, hs.reqSlotsLePriv, hs.codeAt⟩

/-- Unique function-name list extracted from a successful `QbeToRB64.compileModule`. -/
theorem compileModule_namesNodup {M : Module} {R : RB64.Prog}
    (hc : QbeToRB64.compileModule M = .ok R) : (M.fns.map Fn.name).Nodup := by
  have hm := compileModule_meta_aux hc
  rcases hm with ⟨_, hnodup, hnamesArr, _⟩
  have hEq : R.fnNames.toList = M.fns.map Fn.name := by rw [hnamesArr]
  rwa [← hEq]

end LeanQbe.T.FastInterp.RB64
