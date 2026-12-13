/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Spec.ModelIndWType

/-!
# Inductive Type Family, `PropNode`, & Constructor Soundness (`LeanKernel/Spec/ModelIndCtor`)

Completes the semantic inductive type formers `I_0 .. I_{M-1}` and constructor interpretations
`c_0 .. c_{N-1}` for any well-formed `VInductDecl` (`InductWFB InBound bud env decl okInd`)
(`0` `sorry`, `<= std3`):
- `PropNode`: Lean-level inductive proof tree for `level = 0` (`Prop`), with built-in structural
  recursion into `H.Val` and `PropNode.subsingleton_of_canLargeElim`,
- `ValidNR` ↔ `nrSet` equivalence, `shapeSet_mem_U`, `branchSet_mem_U`, `indW ∈ U level`, and
  `ValidNode.mem_indW` for `level ≥ 1`,
- Final inductive type family `indFamilyX` (`PropNode` squashed at `level = 0`, `sDisc (sep
ValidNode
  indW)` at `level ≥ 1`), proving `envModel_addIndTypes_final`,
- Constructor interpretations `ctorInterp` and `ctor_typing_ok`,
- Canonical semantic corollaries for `vFalseDecl` (`HasCanonicalFalse`), `vEqDecl` (`HasCanonicalEq`
  + `hEq0Out`), `vIffDecl` (`HasCanonicalIff`), and `vNonemptyDecl` (`HasCanonicalNonempty`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Spec.Model

open LeanQbe.T.Examples.LeanKernel.Spec

public section

/-! ## 1. `PropNode` for Impredicative `Prop` Inductives (`level = 0`) -/

/-- Direct Lean-universe inductive tree for `level = 0` (`Prop`) inductives: no `ZFSet` encoding
needed because `I_d` is squashed to `propTrue`/`propFalse` via `Nonempty (PropNode ...)`, while
`PropNode.rec` directly supports both small and `CanLargeElim` large elimination! -/
inductive PropNode.{u} {InBound : Nat → Prop} (H : SemHierarchy.{u} InBound)
    (M : ConstInterp H) (decl : VInductDecl) (v : Nat → Nat) (psRev : List H.Val) :
    Nat → List H.Val → Type u where
  | mk {d ci : Nat} (hd : d < decl.types.length) (hci : ci < decl.types[d].ctors.length)
      (nrRev : List H.Val)
      (hnr : ValidNR H M decl v psRev decl.types[d].ctors[ci] nrRev)
      (children : ∀ (t : Nat) (ht : t < (decl.recFieldsOf decl.types[d].ctors[ci]).length),
        let c := decl.types[d].ctors[ci]
        let entry := (decl.recFieldsOf c)[t]
        let prevRev := nrRev.drop (c.fields.length - entry.1)
        ∀ (xs : List H.Val), IsCanonTuple H M v (prevRev ++ psRev) entry.2.1 xs →
          PropNode H M decl v psRev entry.2.2.1
            (canonTele H M v psRev (decl.types.getD entry.2.2.1 ⟨.anonymous, [], []⟩).indices
              (entry.2.2.2.map (evalExpr H M v (xs.reverse ++ prevRev ++ psRev))))) :
      PropNode H M decl v psRev d
        (canonTele H M v psRev decl.types[d].indices
          (decl.types[d].ctors[ci].indices.map (evalExpr H M v (nrRev ++ psRev))))

/-- Subsingleton uniqueness of `PropNode` under the 1-constructor `CanLargeElim` criterion! -/
theorem PropNode.subsingleton_of_canLargeElim.{u} {InBound : Nat → Prop}
    {H : SemHierarchy.{u} InBound} {M : ConstInterp H} {decl : VInductDecl}
    {v : Nat → Nat} {psRev : List H.Val} {it : VInductType} {c : VInductCtor}
    (htypes : decl.types = [it]) (hctors : it.ctors = [c])
    (hsub : ∀ (i : Nat) (hi : i < c.fields.length),
      decl.hasIndOcc c.fields[i] = false →
      (∀ nrRev, ValidNR H M decl v psRev c nrRev →
        evalExpr H M v (nrRev.drop (c.fields.length - i) ++ psRev) c.fields[i] ∈
          ([H.propFalse, H.propTrue] : List H.Val)) ∨
      ∃ (k : Nat) (hk : k < c.indices.length),
        c.indices[k] = .bvar (c.fields.length - 1 - i) ∧
        ∀ (nrRev : List H.Val), ValidNR H M decl v psRev c nrRev →
          (canonTele H M v psRev it.indices
            (c.indices.map (evalExpr H M v (nrRev ++ psRev)))).getD k H.empty =
          H.canon (evalExpr H M v (nrRev.drop (c.fields.length - i) ++ psRev) c.fields[i])
            (nrRev.getD (c.fields.length - 1 - i) H.empty)) :
    ∀ {d : Nat} {idxs : List H.Val} (t1 t2 : PropNode H M decl v psRev d idxs), t1 = t2 := by
  suffices ∀ {d1 d2 : Nat} {idxs1 idxs2 : List H.Val}
      (t1 : PropNode H M decl v psRev d1 idxs1) (t2 : PropNode H M decl v psRev d2 idxs2),
      d1 = d2 → idxs1 = idxs2 → HEq t1 t2 by
    intro d idxs t1 t2
    exact eq_of_heq (this t1 t2 rfl rfl)
  intro d1 d2 idxs1 idxs2 t1
  induction t1 generalizing d2 idxs2 with
  | @mk d1 ci1 hd1 hci1 nr1 hnr1 ch1 ih1 =>
    intro t2 hdEq hidx0
    cases t2 with
    | @mk d2 ci2 hd2 hci2 nr2 hnr2 ch2 =>
      subst hdEq
      have hd10 : d1 = 0 := by simp [htypes] at hd1; omega
      have hci10 : ci1 = 0 := by subst hd10; simp [htypes, hctors] at hci1; omega
      have hci20 : ci2 = 0 := by subst hd10; simp [htypes, hctors] at hci2; omega
      subst hd10; subst hci10; subst hci20
      have hnr1len : nr1.length = c.fields.length := by simpa [htypes, hctors] using hnr1.1
      have hnr2len : nr2.length = c.fields.length := by simpa [htypes, hctors] using hnr2.1
      have hnrEq : nr1 = nr2 := by
        suffices ∀ (k : Nat), k ≤ c.fields.length →
            nr1.drop (c.fields.length - k) = nr2.drop (c.fields.length - k) by
          simpa using this c.fields.length (Nat.le_refl _)
        intro k
        induction k with
        | zero =>
          intro _
          simp [List.drop_eq_nil_of_le (Nat.le_of_eq hnr1len),
            List.drop_eq_nil_of_le (Nat.le_of_eq hnr2len)]
        | succ m ih =>
          intro hm
          have hlt : m < c.fields.length := hm
          have hprev := ih (Nat.le_of_lt hlt)
          have h1i := hnr1.2 m (by simpa [htypes, hctors] using hlt)
          have h2i := hnr2.2 m (by simpa [htypes, hctors] using hlt)
          simp only [htypes, hctors, List.getElem_cons_zero] at h1i h2i
          have hpos1 : c.fields.length - (m + 1) < nr1.length := by omega
          have hpos2 : c.fields.length - (m + 1) < nr2.length := by omega
          have hsubEq : c.fields.length - (m + 1) + 1 = c.fields.length - m := by omega
          rw [List.drop_eq_getElem_cons hpos1, List.drop_eq_getElem_cons hpos2, hsubEq, hprev]
          congr 1
          have hidx1 : nr1.getD (c.fields.length - 1 - m) H.empty = nr1[c.fields.length - (m +
            1)] := by
            have he : c.fields.length - 1 - m = c.fields.length - (m + 1) := by omega
            simp [List.getD, he, List.getElem?_eq_getElem hpos1]
          have hidx2 : nr2.getD (c.fields.length - 1 - m) H.empty = nr2[c.fields.length - (m +
            1)] := by
            have he : c.fields.length - 1 - m = c.fields.length - (m + 1) := by omega
            simp [List.getD, he, List.getElem?_eq_getElem hpos2]
          by_cases hocc : decl.hasIndOcc c.fields[m] = true
          · simp only [hocc, ↓reduceIte] at h1i h2i
            rw [← hidx1, ← hidx2, h1i, h2i]
          · have hno : decl.hasIndOcc c.fields[m] = false := by
              cases h0 : decl.hasIndOcc c.fields[m] with
              | false => rfl
              | true => exact False.elim (hocc h0)
            simp only [hno, Bool.false_eq_true, ↓reduceIte] at h1i h2i
            rcases hsub m hlt hno with hprop | ⟨idxK, _, _, hcanonK⟩
            · have hp2 := hprop nr2 (by simpa [htypes, hctors] using hnr2)
              rw [hprev] at h1i
              have hmemP : H.mem (evalExpr H M v (nr2.drop (c.fields.length - m) ++ psRev)
                  c.fields[m]) H.propSet := by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hp2
                exact H.mem_propSet.mpr hp2
              have hirr := H.prop_proof_irrel hmemP h1i.1 h2i.1
              rw [← hidx1, ← hidx2, hirr.1, hirr.2.1]
            · have hk1 := hcanonK nr1 (by simpa [htypes, hctors] using hnr1)
              have hk2 := hcanonK nr2 (by simpa [htypes, hctors] using hnr2)
              have hidxEq' : canonTele H M v psRev it.indices
                  (c.indices.map (evalExpr H M v (nr1 ++ psRev))) =
                canonTele H M v psRev it.indices
                  (c.indices.map (evalExpr H M v (nr2 ++ psRev))) := by
                simpa [htypes, hctors] using hidx0
              rw [← hidx1, ← hidx2, h1i.2, h2i.2, ← hk1, ← hk2, hidxEq']
      subst hnrEq
      have hchEq : ch1 = ch2 := by
        funext t ht xs hxs
        exact eq_of_heq (ih1 t ht xs hxs (ch2 t ht xs hxs) rfl rfl)
      subst hchEq
      exact HEq.rfl

/-! ## 2. `nrSet`, `shapeSet`, `branchSet`, & W-Type Carrier `indW ∈ U level` (`level ≥ 1`) -/

/-- Helper relating `recFieldsOf.go` entries to field positions in `fs`. -/
theorem recFieldsOf_go_mem {decl : VInductDecl} :
    ∀ (fi : Nat) (fs : List VExpr) (entry : Nat × List VExpr × Nat × List VExpr),
      entry ∈ VInductDecl.recFieldsOf.go decl fi fs →
      ∃ (k : Nat) (hk : k < fs.length),
        entry.1 = fi + k ∧
        decl.hasIndOcc fs[k] = true ∧
        decl.parseRecField (fi + k) fs[k] = some (entry.2.1, entry.2.2.1, entry.2.2.2) := by
  intro fi fs
  induction fs generalizing fi with
  | nil => intro _ hm; cases hm
  | cons F rest ih =>
    intro entry hm
    simp only [VInductDecl.recFieldsOf.go] at hm
    by_cases hocc : decl.hasIndOcc F = true
    · simp only [hocc, ↓reduceIte] at hm
      cases hp : decl.parseRecField fi F with
      | none =>
        rw [hp] at hm
        obtain ⟨k, hk, h1, h2, h3⟩ := ih (fi + 1) entry hm
        exact ⟨k + 1, Nat.succ_lt_succ hk, by omega, h2,
          by simpa [Nat.add_assoc, Nat.add_comm 1] using h3⟩
      | some res =>
        rw [hp] at hm
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact ⟨0, Nat.zero_lt_succ _, by omega, hocc, by simpa using hp⟩
        · obtain ⟨k, hk, h1, h2, h3⟩ := ih (fi + 1) entry hm'
          exact ⟨k + 1, Nat.succ_lt_succ hk, by omega, h2,
            by simpa [Nat.add_assoc, Nat.add_comm 1] using h3⟩
    · have hno : decl.hasIndOcc F = false := by
        cases h0 : decl.hasIndOcc F with | false => rfl | true => exact False.elim (hocc h0)
      simp only [hno, Bool.false_eq_true, ↓reduceIte] at hm
      obtain ⟨k, hk, h1, h2, h3⟩ := ih (fi + 1) entry hm
      exact ⟨k + 1, Nat.succ_lt_succ hk, by omega, h2,
        by simpa [Nat.add_assoc, Nat.add_comm 1] using h3⟩

/-- Evaluate `VExpr.bvars n off` in environment `ρ` when `off + n ≤ ρ.length`. -/
theorem evalExpr_bvars {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (M : ConstInterp H) (v : Nat → Nat) (ρ : List H.Val) :
    ∀ (n off : Nat), off + n ≤ ρ.length →
      (VExpr.bvars n off).map (evalExpr H M v ρ) = ((ρ.drop off).take n).reverse := by
  intro n
  induction n with
  | zero => intro off _; simp [VExpr.bvars]
  | succ k ih =>
    intro off hlen
    simp only [VExpr.bvars, List.map_cons, evalExpr, ih off (by omega)]
    have hlt : off + k < ρ.length := by omega
    have h1 : (ρ.drop off).take (k + 1) = (ρ.drop off).take k ++ [ρ[off + k]] := by
      have hklt : k < (ρ.drop off).length := by simp; omega
      rw [List.take_succ_eq_append_getElem hklt]
      simp [List.getElem_drop]
    rw [h1, List.reverse_append, List.reverse_singleton, List.singleton_append]
    simp [List.getD, List.getElem?_eq_getElem hlt]

private theorem nodup_getElem_inj {α : Type _} :
    ∀ {l : List α}, l.Nodup → ∀ {i j : Nat} (hi : i < l.length) (hj : j < l.length),
      l[i] = l[j] → i = j
  | [], _, i, _, hi, _, _ => False.elim (Nat.not_lt_zero i hi)
  | a :: rest, hnd, i, j, hi, hj, heq => by
    rw [List.nodup_cons] at hnd
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ k =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        exact False.elim (hnd.1 (heq ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hj)))
    | succ m =>
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        exact False.elim (hnd.1 (heq.symm ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hi)))
      | succ k =>
        simp only [List.getElem_cons_succ] at heq
        exact congrArg Nat.succ (nodup_getElem_inj hnd.2
          (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) heq)

/-- Core step lemma on `VCtorFieldsWFB` in the total-setoid model `M_W2` (when `level = k + 1`):
simultaneously proves `nrSetAux ∈ U (k + 1)`, exact membership characterization of `nrSetAux`,
`CtxRel` in `M_W2`, and `branchDom ∈ U (k + 1)` for every recursive field! -/
theorem ctorFields_w2_sound {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud : VBudget} {env : VEnv} {M : ConstInterp H} {decl : VInductDecl}
    {okInd : List Nat → Prop} {us : List Nat}
    (hcl : env.Closed) (huses : EnvUsesOnlyDeclared env) (hM : EnvModel H bud env M)
    (hwfb : InductWFB InBound bud env decl okInd)
    (hlen : us.length = decl.uvars) (hok : okInd us)
    {lev : Nat} (hlevEq : decl.level.eval (fun i => us.getD i 0) = lev + 1)
    {ps : List H.Val} (_hps : TeleRel H M (fun i => us.getD i 0) [] [] decl.params ps ps) :
    let v := fun i => us.getD i 0
    let hlevB : InBound (lev + 1) := hlevEq ▸ (hwfb.ok_valid us hlen hok).1
    let Uset := H.U (lev + 1) (Nat.succ_pos lev) hlevB
    let M2 := addIndTypesInterp H M decl (totalFamilyX H decl (semW2 H))
    ∀ (fi : Nat) (Γ fs : List VExpr) (sorts : List VLevel) (acc : H.Val) (P : List H.Val → Prop),
      VCtorFieldsWFB InBound (addIndTypesBudget bud decl okInd) decl (decl.addIndTypes env)
        v fi Γ fs sorts →
      H.mem acc Uset →
      (∀ e, H.mem e acc ↔ ∃ pre, pre.length = fi ∧ P pre ∧ e = encodeList H pre) →
      (∀ pre, pre.length = fi → P pre → CtxRel H M2 v Γ (pre ++ ps.reverse) (pre ++ ps.reverse)) →
      H.mem (nrSetAux H M decl v ps.reverse fi fs acc) Uset ∧
      (∀ e, H.mem e (nrSetAux H M decl v ps.reverse fi fs acc) ↔
        ∃ full, full.length = fi + fs.length ∧ P (full.drop fs.length) ∧
          (∀ (i : Nat) (hi : i < fs.length),
            let prevRev := full.drop (fs.length - i)
            let x := full.getD (fs.length - 1 - i) H.empty
            if decl.hasIndOcc fs[i] then x = H.empty
            else
              let T := evalExpr H M v (prevRev ++ ps.reverse) fs[i]
              H.mem x (H.car T) ∧ x = H.canon T x) ∧
          e = encodeList H full) ∧
      (∀ full, full.length = fi + fs.length → P (full.drop fs.length) →
        (∀ (i : Nat) (hi : i < fs.length),
          let prevRev := full.drop (fs.length - i)
          let x := full.getD (fs.length - 1 - i) H.empty
          if decl.hasIndOcc fs[i] then x = H.empty
          else
            let T := evalExpr H M v (prevRev ++ ps.reverse) fs[i]
            H.mem x (H.car T) ∧ x = H.canon T x) →
        CtxRel H M2 v (fs.reverse ++ Γ) (full ++ ps.reverse) (full ++ ps.reverse) ∧
        (∀ (i : Nat) (hi : i < fs.length) (recArgs : List VExpr) (j : Nat) (recIdxs : List VExpr),
          decl.hasIndOcc fs[i] = true →
          decl.parseRecField (fi + i) fs[i] = some (recArgs, j, recIdxs) →
          H.mem (branchDom H M v (full.drop (fs.length - i) ++ ps.reverse) recArgs) Uset)) := by
  intro v hlevB Uset M2
  have hG : H.Groth Uset := H.groth_U (lev + 1) (Nat.succ_pos lev) hlevB
  have hclInd : (decl.addIndTypes env).Closed :=
    VInductDecl.closed_addIndTypes hcl hwfb.wf.synth_closed
  have hM2 : EnvModel H (addIndTypesBudget bud decl okInd) (decl.addIndTypes env) M2 :=
    envModel_addIndTypes_total hcl huses hM hwfb fun us' _ _ hpos hb =>
      semW2_mem_groth (H.groth_U _ hpos hb)
  have hpwfb := (hwfb.ok_valid us hlen hok).2.1
  have hiwfb := (hwfb.ok_valid us hlen hok).2.2.1
  intro fi Γ fs sorts acc P hcf
  induction hcf generalizing acc P with
  | @nil fi Γ =>
    intro haccU haccIff hPctx
    refine ⟨haccU, fun e => ?_, fun full hlenF hP _ => ?_⟩
    · rw [nrSetAux, haccIff]
      constructor
      · rintro ⟨pre, h1, h2, rfl⟩
        exact ⟨pre, by simpa using h1, by simpa using h2,
          fun _ hi => False.elim (Nat.not_lt_zero _ hi), rfl⟩
      · rintro ⟨full, h1, h2, _, rfl⟩
        exact ⟨full, by simpa using h1, by simpa using h2, rfl⟩
    · refine ⟨by simpa using hPctx full (by simpa using hlenF) (by simpa using hP),
        fun _ hi => False.elim (Nat.not_lt_zero _ hi)⟩
  | @cons fi Γ F rest u us' _ hle hBu hFty hpos hrest ih =>
    intro haccU haccIff hPctx
    have huLe : u.eval v ≤ lev + 1 := by
      rcases hle with h1 | h0
      · rw [← hlevEq]; exact h1 v
      · have h := h0 v; rw [hlevEq] at h; cases h
    -- Soundness of `F : Sort u` for any valid `pre`!
    have hFsd : ∀ pre, pre.length = fi → P pre →
        H.mem (evalExpr H M2 v (pre ++ ps.reverse) F) (H.car (H.USetoid (u.eval v) hBu)) := by
      intro pre hpre hP
      have hsd := hFty.sound hclInd hM2 (hPctx pre hpre hP)
      have h1 := hsd.2.2
      rw [evalExpr_sort_inBound H M2 v _ u hBu, H.sEq_USetoid] at h1
      exact h1.1
    have hFmemU : ∀ pre, pre.length = fi → P pre →
        H.mem (H.car (evalExpr H M2 v (pre ++ ps.reverse) F)) Uset ∧
        H.IsSetoid (evalExpr H M2 v (pre ++ ps.reverse) F) := by
      intro pre hpre hP
      have hm := hFsd pre hpre hP
      have hmU := H.mem_USetoid_of_le huLe (hk2 := hlevB) hm
      have hU := (H.mem_USetoid_succ.mp hmU).1
      have hS := (H.mem_USetoid_succ.mp hmU).2
      exact ⟨car_mem_groth_of_mem hG hS hU, hS⟩
    -- Define `P'` for step `fi + 1`!
    let P' : List H.Val → Prop := fun xs =>
      match xs with
      | [] => False
      | x :: pre =>
        P pre ∧
        if decl.hasIndOcc F then x = H.empty
        else
          let T := evalExpr H M v (pre ++ ps.reverse) F
          H.mem x (H.car T) ∧ x = H.canon T x
    let nextAcc : H.Val :=
      if decl.hasIndOcc F then H.image (fun e => H.pair H.empty e) acc
      else H.sUnion (H.image (fun e =>
        let T := evalExpr H M v (decodeList H fi e ++ ps.reverse) F
        H.image (fun x => H.pair (H.canon T x) e) (H.car T)) acc)
    have hnextU : H.mem nextAcc Uset := by
      dsimp only [nextAcc]
      by_cases hocc : decl.hasIndOcc F = true
      · simp only [hocc, ↓reduceIte]
        exact hG.2.2.2.2.2.2 _ acc haccU fun e he => hG.pair_mem hG.2.1 (hG.1 e acc he haccU)
      · have hno : decl.hasIndOcc F = false := by
          cases h0 : decl.hasIndOcc F with | false => rfl | true => exact False.elim (hocc h0)
        simp only [hno, Bool.false_eq_true, ↓reduceIte]
        apply hG.2.2.2.1
        apply hG.2.2.2.2.2.2 _ acc haccU
        intro e he
        obtain ⟨pre, hpre, hP, rfl⟩ := (haccIff e).mp he
        have hdec : decodeList H fi (encodeList H pre) = pre := by
          rw [← hpre, decodeList_encodeList]
        rw [hdec]
        have hT2 := hFmemU pre hpre hP
        rw [evalExpr_addIndTypesInterp_noOcc _ _ hno] at hT2
        apply hG.2.2.2.2.2.2 _ _ hT2.1
        intro x hx
        have hcm : H.mem (H.canon _ x) (H.car (evalExpr H M v (pre ++ ps.reverse) F)) :=
          H.canon_mem hT2.2 hx
        exact hG.pair_mem (hG.1 _ _ hcm hT2.1) (hG.1 _ acc he haccU)
    have hnextIff : ∀ e', H.mem e' nextAcc ↔
        ∃ pre', pre'.length = fi + 1 ∧ P' pre' ∧ e' = encodeList H pre' := by
      intro e'
      dsimp only [nextAcc]
      by_cases hocc : decl.hasIndOcc F = true
      · simp only [hocc, ↓reduceIte, H.mem_image]
        constructor
        · rintro ⟨e0, he0, rfl⟩
          obtain ⟨pre, hpre, hP, rfl⟩ := (haccIff e0).mp he0
          exact ⟨H.empty :: pre, by simp [hpre], ⟨hP, by simp [hocc]⟩, rfl⟩
        · rintro ⟨pre', hlen', hP', rfl⟩
          cases pre' with
          | nil => cases hlen'
          | cons x pre =>
            simp only [P', hocc, ↓reduceIte] at hP'
            obtain ⟨hP, rfl⟩ := hP'
            exact ⟨encodeList H pre, (haccIff _).mpr ⟨pre, Nat.succ.inj hlen', hP, rfl⟩, rfl⟩
      · have hno : decl.hasIndOcc F = false := by
          cases h0 : decl.hasIndOcc F with | false => rfl | true => exact False.elim (hocc h0)
        simp only [hno, Bool.false_eq_true, ↓reduceIte, H.mem_sUnion]
        constructor
        · rintro ⟨s, hs, hes⟩
          obtain ⟨e0, he0, rfl⟩ := H.mem_image.mp hs
          obtain ⟨x, hx, rfl⟩ := H.mem_image.mp hes
          obtain ⟨pre, hpre, hP, rfl⟩ := (haccIff e0).mp he0
          have hdec : decodeList H fi (encodeList H pre) = pre := by
            rw [← hpre, decodeList_encodeList]
          rw [hdec] at hx ⊢
          have hT2 := hFmemU pre hpre hP
          rw [evalExpr_addIndTypesInterp_noOcc _ _ hno] at hT2
          refine ⟨H.canon (evalExpr H M v (pre ++ ps.reverse) F) x :: pre, by simp [hpre],
            ⟨hP, ?_⟩, rfl⟩
          simp only [hno, Bool.false_eq_true, ↓reduceIte]
          exact ⟨H.canon_mem hT2.2 hx, (H.canon_idemp hT2.2 hx).symm⟩
        · rintro ⟨pre', hlen', hP', rfl⟩
          cases pre' with
          | nil => cases hlen'
          | cons x pre =>
            simp only [P', hno, Bool.false_eq_true, ↓reduceIte] at hP'
            obtain ⟨hP, hxm, hxc⟩ := hP'
            have hpre : pre.length = fi := Nat.succ.inj hlen'
            have hdec : decodeList H fi (encodeList H pre) = pre := by
              rw [← hpre, decodeList_encodeList]
            refine ⟨_, H.mem_image.mpr ⟨encodeList H pre, (haccIff _).mpr ⟨pre, hpre, hP, rfl⟩,
              rfl⟩,
              H.mem_image.mpr ⟨x, by rwa [hdec], ?_⟩⟩
            rw [hdec, ← hxc]; rfl
    -- Helper: for a recursive field `F`, `evalExpr M2 F = curriedPi recArgs (sTotal semW2)`!
    have hRecEq : ∀ pre, pre.length = fi → P pre →
        ∀ recArgs j recIdxs, decl.parseRecField fi F = some (recArgs, j, recIdxs) →
        evalExpr H M2 v (pre ++ ps.reverse) F =
          curriedPi H M v (pre ++ ps.reverse) recArgs (fun _ => H.sTotal (semW2 H)) := by
      intro pre hpre hP recArgs j recIdxs hparse
      obtain ⟨hj, hArgsNo, hFeq, hRecLen, _⟩ := parseRecField_spec hparse
      have hFS : H.IsSetoid (evalExpr H M2 v (pre ++ ps.reverse) F) := (hFmemU pre hpre hP).2
      -- Step A: rewrite `evalExpr M2 F` via `hFeq` and `evalExpr_foralls`!
      have hpi1 : evalExpr H M2 v (pre ++ ps.reverse) F =
          curriedPi H M v (pre ++ ps.reverse) recArgs (fun ρ' =>
            evalExpr H M2 v ρ' (VExpr.apps (.const decl.types[j].name decl.indLvls)
              (VExpr.bvars decl.numParams (fi + recArgs.length) ++ recIdxs))) := by
        rw [hFeq, evalExpr_foralls]
        -- Since `recArgs` have `hasIndOcc = false`, `curriedPi` under `M2` equals `curriedPi` under
        -- `M`!
        suffices ∀ (ts : List VExpr) (ρ : List H.Val) (b : List H.Val → H.Val),
            (∀ a ∈ ts, decl.hasIndOcc a = false) →
            curriedPi H M2 v ρ ts b = curriedPi H M v ρ ts b from
          this recArgs (pre ++ ps.reverse) _ hArgsNo
        intro ts
        induction ts with
        | nil => intros; rfl
        | cons a rs iha =>
          intro ρ b hno'
          simp only [curriedPi]
          exact H.sPi_congr (evalExpr_addIndTypesInterp_noOcc _ _ (hno' a List.mem_cons_self))
            fun x _ => iha (x :: ρ) b fun y hy => hno' y (List.mem_cons_of_mem a hy)
      rw [hpi1] at hFS ⊢
      apply curriedPi_eq_const_of_isSetoid hFS
      intro ρ' hbodyS
      rw [evalExpr_apps_eq_foldApps] at hbodyS ⊢
      -- `M2.val decl.types[j].name (indLvls.map eval) = curriedLam ... (fun _ => sTotal semW2)`!
      have hmapLvls : decl.indLvls.map (VLevel.eval v) = us := by
        apply List.ext_getElem
        · simp [VInductDecl.indLvls, VLevel.params_length, hlen]
        · intro i _ hi2
          simp only [VInductDecl.indLvls, VLevel.params, List.map_map, List.getElem_map,
            List.getElem_range]
          change us.getD i 0 = us[i]
          simp [List.getD, List.getElem?_eq_getElem hi2]
      have hfind : decl.findIndIdx decl.types[j].name = some j := by
        have hnd : (decl.types.map VInductType.name).Nodup := by
          have h1 := hwfb.wf.names_nodup
          simp only [VInductDecl.allDeclaredNames, List.nodup_append] at h1
          exact h1.1.1
        cases hf : decl.findIndIdx decl.types[j].name with
        | none =>
          have hno := (findIndIdx_none_iff decl _).mp hf
          have hmem : decl.types[j].name ∈ decl.indNames :=
            List.mem_map.mpr ⟨decl.types[j], List.getElem_mem hj, rfl⟩
          rw [List.contains_iff_mem.mpr hmem] at hno; cases hno
        | some j' =>
          obtain ⟨hj', hnm⟩ := findIndIdx_some_getElem decl _ hf
          have heq : j' = j := nodup_getElem_inj hnd (by simpa using hj') (by simpa using hj)
            (by simpa using hnm)
          exact congrArg some heq
      have hconstEq : evalExpr H M2 v ρ' (.const decl.types[j].name decl.indLvls) =
          curriedLam H M v [] (decl.params ++ decl.types[j].indices) (fun _ =>
            H.sTotal (semW2 H)) := by
        simp only [evalExpr, hmapLvls, M2, addIndTypesInterp, hfind, List.getElem?_eq_getElem hj,
          totalFamilyX, hlevEq, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte]
        rfl
      rw [hconstEq] at hbodyS ⊢
      have hcomb := vTelescopeWFB_append hpwfb (by simpa using hiwfb _ (List.getElem_mem hj))
      have hargsLen : ((VExpr.bvars decl.numParams (fi + recArgs.length) ++ recIdxs).map
          (evalExpr H M2 v ρ')).length = (decl.params ++ decl.types[j].indices).length := by
        simp [VInductDecl.numParams, VExpr.bvars_length, hRecLen]
      exact (isSetoid_foldApps_curriedLam_inv hargsLen
        (fun k hk xs hxs => (hcomb.sound hcl hM k hk .nil hxs).2) hbodyS).2
    -- Prove `CtxRel` extends to `P'`!
    have hP'ctx : ∀ pre', pre'.length = fi + 1 → P' pre' →
        CtxRel H M2 v (F :: Γ) (pre' ++ ps.reverse) (pre' ++ ps.reverse) := by
      intro pre' hlen' hP'
      cases pre' with
      | nil => cases hlen'
      | cons x pre =>
        have hpre : pre.length = fi := Nat.succ.inj hlen'
        by_cases hocc : decl.hasIndOcc F = true
        · simp only [P', hocc, ↓reduceIte] at hP'
          obtain ⟨hP, rfl⟩ := hP'
          have hFS := (hFmemU pre hpre hP).2
          rcases hpos with hno | hsome
          · rw [hno] at hocc; cases hocc
          · cases hp : decl.parseRecField fi F with
            | none => rw [hp] at hsome; cases hsome
            | some res =>
              rcases res with ⟨recArgs, j, recIdxs⟩
              have hEq := hRecEq pre hpre hP recArgs j recIdxs hp
              have hem : H.mem H.empty (H.car (evalExpr H M2 v (pre ++ ps.reverse) F)) := by
                rw [hEq]
                exact empty_mem_curriedPi_sTotal_of_isSetoid (empty_mem_semW2 H) (hEq ▸ hFS)
              exact .cons (hPctx pre hpre hP) rfl hFS (hFS.sEq_refl hem)
        · have hno : decl.hasIndOcc F = false := by
            cases h0 : decl.hasIndOcc F with | false => rfl | true => exact False.elim (hocc h0)
          simp only [P', hno, Bool.false_eq_true, ↓reduceIte] at hP'
          obtain ⟨hP, hxm, _⟩ := hP'
          have hFS := (hFmemU pre hpre hP).2
          rw [evalExpr_addIndTypesInterp_noOcc _ _ hno] at hFS
          have hxm2 : H.mem x (H.car (evalExpr H M2 v (pre ++ ps.reverse) F)) := by
            rwa [evalExpr_addIndTypesInterp_noOcc _ _ hno]
          exact .cons (hPctx pre hpre hP) rfl
            (by rwa [evalExpr_addIndTypesInterp_noOcc _ _ hno])
            ((by rwa [evalExpr_addIndTypesInterp_noOcc _ _ hno] : H.IsSetoid _).sEq_refl hxm2)
    obtain ⟨hmemU, hiff, hctxRec⟩ := ih nextAcc P' hnextU hnextIff hP'ctx
    have hnrStep : nrSetAux H M decl v ps.reverse fi (F :: rest) acc =
        nrSetAux H M decl v ps.reverse (fi + 1) rest nextAcc := rfl
    rw [hnrStep]
    refine ⟨hmemU, fun e => ?_, fun full hlenF hP hfields => ?_⟩
    · rw [hiff e]
      constructor
      · rintro ⟨full, hlenF, hP', hrestF, rfl⟩
        have hlenF' : full.length = fi + (F :: rest).length := by
          simp only [List.length_cons] at hlenF ⊢; omega
        have hdropPos : rest.length < full.length := by omega
        have hdropEq : full.drop rest.length = full[rest.length] :: full.drop (rest.length + 1) :=
          List.drop_eq_getElem_cons hdropPos
        rw [hdropEq] at hP'
        refine ⟨full, hlenF', by simpa using hP'.1, fun i hi => ?_, rfl⟩
        cases i with
        | zero =>
          have hsub1 : (F :: rest).length - 1 - 0 = rest.length := by simp
          have hsub2 : (F :: rest).length - 0 = rest.length + 1 := by simp
          have hget : full.getD rest.length H.empty = full[rest.length] := by
            simp [List.getD, List.getElem?_eq_getElem hdropPos]
          dsimp only
          rw [hsub1, hsub2, hget]
          exact hP'.2
        | succ k =>
          have hk : k < rest.length := Nat.lt_of_succ_lt_succ hi
          have h1 := hrestF k hk
          have hs1 : (F :: rest).length - (k + 1) = rest.length - k := by simp
          have hs2 : (F :: rest).length - 1 - (k + 1) = rest.length - 1 - k := by simp; omega
          dsimp only
          rw [hs1, hs2]
          exact h1
      · rintro ⟨full, hlenF, hP, hfields, rfl⟩
        have hlenF' : full.length = fi + 1 + rest.length := by
          simp only [List.length_cons] at hlenF; omega
        have hdropPos : rest.length < full.length := by omega
        have hdropEq : full.drop rest.length = full[rest.length] :: full.drop (rest.length + 1) :=
          List.drop_eq_getElem_cons hdropPos
        have h0 := hfields 0 (Nat.zero_lt_succ _)
        have hsub1 : (F :: rest).length - 1 - 0 = rest.length := by simp
        have hsub2 : (F :: rest).length - 0 = rest.length + 1 := by simp
        have hget : full.getD rest.length H.empty = full[rest.length] := by
          simp [List.getD, List.getElem?_eq_getElem hdropPos]
        dsimp only at h0
        rw [hsub1, hsub2, hget] at h0
        have hP' : P' (full.drop rest.length) := by
          rw [hdropEq]
          exact ⟨by simpa using hP, h0⟩
        refine ⟨full, hlenF', hP', fun k hk => ?_, rfl⟩
        have h1 := hfields (k + 1) (Nat.succ_lt_succ hk)
        have hs1 : (F :: rest).length - (k + 1) = rest.length - k := by simp
        have hs2 : (F :: rest).length - 1 - (k + 1) = rest.length - 1 - k := by simp; omega
        dsimp only at h1
        rw [hs1, hs2] at h1
        exact h1
    · have hlenF' : full.length = fi + 1 + rest.length := by
        simp only [List.length_cons] at hlenF; omega
      have hdropPos : rest.length < full.length := by omega
      have hdropEq : full.drop rest.length = full[rest.length] :: full.drop (rest.length + 1) :=
        List.drop_eq_getElem_cons hdropPos
      have h0 := hfields 0 (Nat.zero_lt_succ _)
      have hsub1 : (F :: rest).length - 1 - 0 = rest.length := by simp
      have hsub2 : (F :: rest).length - 0 = rest.length + 1 := by simp
      have hget : full.getD rest.length H.empty = full[rest.length] := by
        simp [List.getD, List.getElem?_eq_getElem hdropPos]
      dsimp only at h0
      rw [hsub1, hsub2, hget] at h0
      have hP' : P' (full.drop rest.length) := by
        rw [hdropEq]
        exact ⟨by simpa using hP, h0⟩
      have hrestF : ∀ (k : Nat) (hk : k < rest.length),
          let prevRev := full.drop (rest.length - k)
          let x := full.getD (rest.length - 1 - k) H.empty
          if decl.hasIndOcc rest[k] then x = H.empty
          else
            let T := evalExpr H M v (prevRev ++ ps.reverse) rest[k]
            H.mem x (H.car T) ∧ x = H.canon T x := fun k hk => by
        have h1 := hfields (k + 1) (Nat.succ_lt_succ hk)
        have hs1 : (F :: rest).length - (k + 1) = rest.length - k := by simp
        have hs2 : (F :: rest).length - 1 - (k + 1) = rest.length - 1 - k := by simp; omega
        dsimp only at h1
        rw [hs1, hs2] at h1
        exact h1
      obtain ⟨hctx, hbr⟩ := hctxRec full hlenF' hP' hrestF
      refine ⟨by simpa [List.reverse_cons, List.append_assoc] using hctx,
        fun i hi recArgs j recIdxs hocc hparse => ?_⟩
      cases i with
      | zero =>
        have hpreLen : (full.drop (F :: rest).length).length = fi := by simp [hlenF]
        have hEq := hRecEq (full.drop (F :: rest).length) hpreLen hP recArgs j recIdxs hparse
        have hFinfo := hFmemU (full.drop (F :: rest).length) hpreLen hP
        rw [hEq] at hFinfo
        have hspec := branchDom_spec hG hFinfo.2 hFinfo.1
        simpa using hspec.1
      | succ k =>
        have hk : k < rest.length := Nat.lt_of_succ_lt_succ hi
        have hs1 : (F :: rest).length - (k + 1) = rest.length - k := by simp
        rw [hs1]
        exact hbr k hk recArgs j recIdxs hocc
          (by simpa [Nat.add_assoc, Nat.add_comm 1] using hparse)

/-- W-type existence & membership of `shapeSet`, `branchSet`, and `indW` at `level = lev + 1`! -/
theorem shape_branch_mem_U {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud : VBudget} {env : VEnv} {M : ConstInterp H} {decl : VInductDecl}
    {okInd : List Nat → Prop} {us : List Nat}
    (hcl : env.Closed) (huses : EnvUsesOnlyDeclared env) (hM : EnvModel H bud env M)
    (hwfb : InductWFB InBound bud env decl okInd)
    (hlen : us.length = decl.uvars) (hok : okInd us)
    {lev : Nat} (hlevEq : decl.level.eval (fun i => us.getD i 0) = lev + 1)
    {ps : List H.Val} (hps : TeleRel H M (fun i => us.getD i 0) [] [] decl.params ps ps) :
    let v := fun i => us.getD i 0
    let hlevB : InBound (lev + 1) := hlevEq ▸ (hwfb.ok_valid us hlen hok).1
    let Uset := H.U (lev + 1) (Nat.succ_pos lev) hlevB
    H.mem (shapeSet H M decl v ps.reverse) Uset ∧
    (∀ s, H.mem s (shapeSet H M decl v ps.reverse) →
      H.mem (branchSet H M decl v ps.reverse s) Uset) ∧
    (∀ d (hd : d < decl.types.length) ci (hci : ci < decl.types[d].ctors.length) nrRev,
      ValidNR H M decl v ps.reverse decl.types[d].ctors[ci] nrRev →
      H.mem (H.pair (H.pair (H.natVal d) (H.natVal ci)) (encodeList H nrRev))
        (shapeSet H M decl v ps.reverse)) := by
  intro v hlevB Uset
  have hG : H.Groth Uset := H.groth_U (lev + 1) (Nat.succ_pos lev) hlevB
  have hctorsWfb := (hwfb.ok_valid us hlen hok).2.2.2
  have hM2p : CtxRel H (addIndTypesInterp H M decl (totalFamilyX H decl (semW2 H))) v
      decl.params.reverse ps.reverse ps.reverse := by
    have h1 := hps.toCtxRel .nil
    -- `decl.params` has `hasIndOcc = false`!
    have hTeleUses : ∀ {Γ tele : List VExpr},
        (∀ T ∈ Γ, T.hasConst (fun n => (env.constants n).isNone) = false) →
        VTelescopeWF env decl.uvars Γ tele →
        ∀ A ∈ tele, A.hasConst (fun n => (env.constants n).isNone) = false := by
      intro Γ tele hΓ ht
      induction ht with
      | nil => intro _ h; cases h
      | cons hA _ ih =>
        have hAu := (isDefEq_usesOnlyDeclared huses hΓ hA).1
        intro B hB
        rcases List.mem_cons.mp hB with rfl | hB'
        · exact hAu
        · exact ih (fun T hT => by
            rcases List.mem_cons.mp hT with rfl | hT'
            · exact hAu
            · exact hΓ T hT') B hB'
    have hParamsNo : ∀ A ∈ decl.params, decl.hasIndOcc A = false := fun A hA => by
      apply hasConst_mono (q := fun n => (env.constants n).isNone) _
        (hTeleUses (fun _ h => False.elim (List.not_mem_nil h)) hwfb.wf.params_wf A hA)
      intro n hn
      have hmem : n ∈ decl.allDeclaredNames := by
        simp only [VInductDecl.allDeclaredNames, List.mem_append]
        exact Or.inl (Or.inl (List.contains_iff_mem.mp hn))
      rw [hwfb.wf.names_fresh n hmem]; rfl
    suffices ∀ {Γ : List VExpr} {ρ1 ρ2 : List H.Val},
        (∀ A ∈ Γ, decl.hasIndOcc A = false) →
        CtxRel H M v Γ ρ1 ρ2 →
        CtxRel H (addIndTypesInterp H M decl (totalFamilyX H decl (semW2 H))) v Γ ρ1 ρ2 by
      exact this (fun A hA => hParamsNo A (List.mem_reverse.mp hA)) (by
        simp only [List.append_nil] at h1; exact h1)
    intro Γ ρ1 ρ2 hno hctx
    induction hctx with
    | nil => exact .nil
    | cons _ hA hS hx ih =>
      have hAno := hno _ List.mem_cons_self
      exact .cons (ih fun B hB => hno B (List.mem_cons_of_mem _ hB))
        (by rw [evalExpr_addIndTypesInterp_noOcc _ _ hAno,
          evalExpr_addIndTypesInterp_noOcc _ _ hAno]; exact hA)
        (by rw [evalExpr_addIndTypesInterp_noOcc _ _ hAno]; exact hS)
        (by rw [evalExpr_addIndTypesInterp_noOcc _ _ hAno]; exact hx)
  have hctorInfo : ∀ d (hd : d < decl.types.length) ci (hci : ci < decl.types[d].ctors.length),
      let c := decl.types[d].ctors[ci]
      H.mem (nrSet H M decl v ps.reverse c) Uset ∧
      (∀ e, H.mem e (nrSet H M decl v ps.reverse c) ↔
        ∃ nrRev, ValidNR H M decl v ps.reverse c nrRev ∧ e = encodeList H nrRev) ∧
      (∀ nrRev, ValidNR H M decl v ps.reverse c nrRev →
        H.mem (branchSetOfCtor H M decl v ps.reverse c nrRev) Uset) := by
    intro d hd ci hci c
    have hcf := (hctorsWfb decl.types[d] (List.getElem_mem hd) c (List.getElem_mem hci)).1
    have hsd := ctorFields_w2_sound hcl huses hM hwfb hlen hok hlevEq hps
      0 decl.params.reverse c.fields c.fieldSorts (H.singleton H.empty) (fun _ => True) hcf
      (hG.singleton_mem hG.2.1)
      (fun e => by
        rw [H.mem_singleton]
        constructor
        · rintro rfl; exact ⟨[], rfl, trivial, rfl⟩
        · rintro ⟨pre, h0, _, rfl⟩; cases pre with | nil => rfl | cons _ _ => cases h0)
      (fun pre h0 _ => by cases pre with | nil => exact hM2p | cons _ _ => cases h0)
    refine ⟨hsd.1, fun e => ?_, fun nrRev hnr => ?_⟩
    · unfold nrSet
      rw [hsd.2.1 e]
      constructor
      · rintro ⟨full, h1, _, h2, rfl⟩; exact ⟨full, ⟨by simpa using h1, h2⟩, rfl⟩
      · rintro ⟨nrRev, hnr, rfl⟩; exact ⟨nrRev, by simpa using hnr.1, trivial, hnr.2, rfl⟩
    · have hbr := (hsd.2.2 nrRev (by simpa using hnr.1) trivial hnr.2).2
      apply listUnion_mem_groth hG
      intro s hs
      rw [List.mem_mapIdx] at hs
      obtain ⟨t, ht, rfl⟩ := hs
      have hmem := List.getElem_mem ht
      obtain ⟨k, hk, hr, hocc, hparse⟩ := recFieldsOf_go_mem 0 c.fields _ hmem
      simp only [Nat.zero_add] at hr hparse
      have hdomU := hbr k hk _ _ _ hocc (by simpa [hr] using hparse)
      rw [← hr] at hdomU
      apply hG.2.2.2.2.2.2 _ _ hdomU
      intro g hg
      exact hG.pair_mem (hG.natVal_mem t) (hG.1 g _ hg hdomU)
  refine ⟨?_, ?_, ?_⟩
  · apply listUnion_mem_groth hG
    intro s1 hs1
    rw [List.mem_mapIdx] at hs1
    obtain ⟨d, hd, rfl⟩ := hs1
    apply listUnion_mem_groth hG
    intro s2 hs2
    rw [List.mem_mapIdx] at hs2
    obtain ⟨ci, hci, rfl⟩ := hs2
    have hnrU := (hctorInfo d hd ci hci).1
    apply hG.2.2.2.2.2.2 _ _ hnrU
    intro nr hnr
    exact hG.pair_mem (hG.pair_mem (hG.natVal_mem d) (hG.natVal_mem ci)) (hG.1 nr _ hnr hnrU)
  · intro s hs
    rw [shapeSet, mem_listUnion] at hs
    obtain ⟨s1, hs1, hs1m⟩ := hs
    rw [List.mem_mapIdx] at hs1
    obtain ⟨d, hd, rfl⟩ := hs1
    rw [mem_listUnion] at hs1m
    obtain ⟨s2, hs2, hs2m⟩ := hs1m
    rw [List.mem_mapIdx] at hs2
    obtain ⟨ci, hci, rfl⟩ := hs2
    obtain ⟨nr, hnr, rfl⟩ := H.mem_image.mp hs2m
    obtain ⟨nrRev, hvalid, rfl⟩ := ((hctorInfo d hd ci hci).2.1 nr).mp hnr
    rw [branchSet_eq_of_tag hd hci nrRev hvalid.1]
    exact (hctorInfo d hd ci hci).2.2 nrRev hvalid
  · intro d hd ci hci nrRev hnr
    rw [shapeSet, mem_listUnion]
    refine ⟨_, List.mem_mapIdx.mpr ⟨d, hd, rfl⟩, mem_listUnion.mpr ⟨_,
      List.mem_mapIdx.mpr ⟨ci, hci, rfl⟩, H.mem_image.mpr ⟨encodeList H nrRev,
        ((hctorInfo d hd ci hci).2.1 _).mpr ⟨nrRev, hnr, rfl⟩, rfl⟩⟩⟩

/-- Canonical W-type carrier `indW` for `decl` at valuation `v` and canonical params `psRev`,
constructed inside `H.U (decl.level.eval v)` when `decl.level.eval v ≥ 1`. -/
@[expose] noncomputable def indW {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (M : ConstInterp H) (decl : VInductDecl) (v : Nat → Nat) (psRev : List H.Val) : H.Val :=
  let k := decl.level.eval v
  let S := shapeSet H M decl v psRev
  let B := branchSet H M decl v psRev
  @dite _ (∃ (hk : 1 ≤ k) (hb : InBound k),
      H.mem S (H.U k hk hb) ∧ ∀ s, H.mem s S → H.mem (B s) (H.U k hk hb))
    (Classical.propDecidable _)
    (fun h =>
      let hk := Classical.choose h
      let h1 := Classical.choose_spec h
      let hb := Classical.choose h1
      let h2 := Classical.choose_spec h1
      Classical.choose (H.wtype_exists (H.U k hk hb) (Or.inr ⟨k, hk, hb, rfl⟩) S B h2.1 h2.2))
    (fun _ => H.empty)

/-- Prop indicator returning `propTrue` if `P` holds and `propFalse` otherwise. -/
@[expose] noncomputable def propOfPred {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (P : Prop) : H.Val :=
  @dite _ P (Classical.propDecidable _) (fun _ => H.propTrue) (fun _ => H.propFalse)

theorem propOfPred_mem_propSet {InBound : Nat → Prop} (H : SemHierarchy InBound) (P : Prop) :
    H.mem (propOfPred H P) H.propSet := by
  unfold propOfPred
  split
  · exact H.mem_propSet.mpr (Or.inr rfl)
  · exact H.mem_propSet.mpr (Or.inl rfl)

theorem propOfPred_pos {InBound : Nat → Prop} (H : SemHierarchy InBound) {P : Prop} (h : P) :
    propOfPred H P = H.propTrue :=
  dite_eq_left h

theorem propOfPred_neg {InBound : Nat → Prop} (H : SemHierarchy InBound) {P : Prop} (h : ¬ P) :
    propOfPred H P = H.propFalse :=
  dite_eq_right h

/-- Final semantic inductive type family `indFamilyX`:
- At `level = 0`: `propOfPred (Nonempty (PropNode ...))`,
- At `level ≥ 1`: `sDisc (sep (ValidNode ...) indW)`.
Canonicalizes `ps` and `idxs`, so respectfulness of `≈` holds automatically! -/
@[expose] noncomputable def indFamilyX {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (M : ConstInterp H) (decl : VInductDecl) :
    Nat → List Nat → List H.Val → List H.Val → H.Val :=
  fun d us psRev idxsRev =>
    let v := fun i => us.getD i 0
    let psCanon := canonTele H M v [] decl.params psRev.reverse
    let idxsCanon := canonTele H M v psRev
      (decl.types.getD d ⟨.anonymous, [], []⟩).indices idxsRev.reverse
    if decl.level.eval v = 0 then
      propOfPred H (Nonempty (PropNode H M decl v psCanon.reverse d idxsCanon))
    else
      let W := indW H M decl v psCanon.reverse
      H.sDisc (H.sep (fun w => ValidNode H M decl v psCanon.reverse w d idxsCanon) W)

/-- Every `ValidNode` belongs to `indW` (for `level ≥ 1`), and `indW ∈ U level`! -/
theorem indW_spec {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud : VBudget} {env : VEnv} {M : ConstInterp H} {decl : VInductDecl}
    {okInd : List Nat → Prop} {us : List Nat}
    (hcl : env.Closed) (huses : EnvUsesOnlyDeclared env) (hM : EnvModel H bud env M)
    (hwfb : InductWFB InBound bud env decl okInd)
    (hlen : us.length = decl.uvars) (hok : okInd us)
    {lev : Nat} (hlevEq : decl.level.eval (fun i => us.getD i 0) = lev + 1)
    {ps : List H.Val} (hps : TeleRel H M (fun i => us.getD i 0) [] [] decl.params ps ps) :
    let v := fun i => us.getD i 0
    let hlevB : InBound (lev + 1) := hlevEq ▸ (hwfb.ok_valid us hlen hok).1
    let Uset := H.U (lev + 1) (Nat.succ_pos lev) hlevB
    H.mem (indW H M decl v ps.reverse) Uset ∧
    ∀ {w d idxs}, ValidNode H M decl v ps.reverse w d idxs →
      H.mem w (indW H M decl v ps.reverse) := by
  intro v hlevB Uset
  obtain ⟨hSU, hBU, hNRinS⟩ := shape_branch_mem_U hcl huses hM hwfb hlen hok hlevEq hps
  have hkpos : 1 ≤ decl.level.eval v := by
    change 1 ≤ decl.level.eval (fun i => us.getD i 0)
    rw [hlevEq]; exact Nat.succ_pos lev
  have hkb : InBound (decl.level.eval v) := (hwfb.ok_valid us hlen hok).1
  have hUeq : H.U (decl.level.eval v) hkpos hkb = Uset := by
    dsimp only [Uset]; congr 1
  have hex : ∃ (hk : 1 ≤ decl.level.eval v) (hb : InBound (decl.level.eval v)),
      H.mem (shapeSet H M decl v ps.reverse) (H.U (decl.level.eval v) hk hb) ∧
      ∀ s, H.mem s (shapeSet H M decl v ps.reverse) →
        H.mem (branchSet H M decl v ps.reverse s) (H.U (decl.level.eval v) hk hb) :=
    ⟨hkpos, hkb, hUeq.symm ▸ hSU, fun s hs => hUeq.symm ▸ hBU s hs⟩
  have hWdef : indW H M decl v ps.reverse =
      Classical.choose (H.wtype_exists
        (H.U (decl.level.eval v) (Classical.choose hex) (Classical.choose (Classical.choose_spec
          hex)))
        (Or.inr ⟨_, _, _, rfl⟩)
        (shapeSet H M decl v ps.reverse) (branchSet H M decl v ps.reverse)
        (Classical.choose_spec (Classical.choose_spec hex)).1
        (Classical.choose_spec (Classical.choose_spec hex)).2) := by
    unfold indW
    exact dite_eq_left hex
  have hWspec := Classical.choose_spec (H.wtype_exists
    (H.U (decl.level.eval v) (Classical.choose hex) (Classical.choose (Classical.choose_spec hex)))
    (Or.inr ⟨_, _, _, rfl⟩)
    (shapeSet H M decl v ps.reverse) (branchSet H M decl v ps.reverse)
    (Classical.choose_spec (Classical.choose_spec hex)).1
    (Classical.choose_spec (Classical.choose_spec hex)).2)
  rw [← hWdef] at hWspec
  refine ⟨?_, ?_⟩
  · have h1 := hWspec.1
    have hUeq' : H.U (decl.level.eval v) (Classical.choose hex)
        (Classical.choose (Classical.choose_spec hex)) = Uset := by
      dsimp only [Uset]; congr 1
    rwa [← hUeq']
  · intro w d idxs hvalid
    induction hvalid with
    | @mk d ci hd hci nrRev f hnr hfGraph hch ih =>
      let shape := H.pair (H.pair (H.natVal d) (H.natVal ci)) (encodeList H nrRev)
      have hsh : H.mem shape (shapeSet H M decl v ps.reverse) := hNRinS d hd ci hci nrRev hnr
      have hbrEq : branchSet H M decl v ps.reverse shape =
          branchSetOfCtor H M decl v ps.reverse decl.types[d].ctors[ci] nrRev :=
        branchSet_eq_of_tag hd hci nrRev hnr.1
      have hchildW : ∀ b, H.mem b (branchSet H M decl v ps.reverse shape) →
          H.mem (H.rawApp f b) (indW H M decl v ps.reverse) := by
        intro b hb
        rw [hbrEq, branchSetOfCtor, mem_listUnion] at hb
        obtain ⟨s, hs, hbs⟩ := hb
        rw [List.mem_mapIdx] at hs
        obtain ⟨t, ht, rfl⟩ := hs
        obtain ⟨g, hg, rfl⟩ := H.mem_image.mp hbs
        rw [branchDom, H.mem_sep] at hg
        obtain ⟨_, xs, hxs, rfl⟩ := hg
        exact ih t ht xs hxs
      have hsub : ∀ p, H.mem p f → ∃ b, H.mem b (branchSet H M decl v ps.reverse shape) ∧
          ∃ z, H.mem z (H.sUnion (indW H M decl v ps.reverse)) ∧
          p = H.insert (H.insert b H.empty)
            (H.insert (H.insert b (H.insert z H.empty)) H.empty) := by
        intro p hp
        rw [hfGraph, ← hbrEq] at hp
        obtain ⟨b, hb, z, hz, rfl⟩ := H.mem_rawLam.mp hp
        exact ⟨b, hb, z, H.mem_sUnion.mpr ⟨H.rawApp f b, hchildW b hb, hz⟩, rfl⟩
      exact hWspec.2.1 shape f hsh hsub hchildW

/-- The final inductive type family `indFamilyX` defines a valid `EnvModel` of `decl.addIndTypes
env`! -/
theorem envModel_addIndTypes_final {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud : VBudget} {env : VEnv} {M : ConstInterp H} {decl : VInductDecl}
    {okInd : List Nat → Prop}
    (hcl : env.Closed) (huses : EnvUsesOnlyDeclared env) (hM : EnvModel H bud env M)
    (hwfb : InductWFB InBound bud env decl okInd) :
    EnvModel H (addIndTypesBudget bud decl okInd) (decl.addIndTypes env)
      (addIndTypesInterp H M decl (indFamilyX H M decl)) := by
  apply envModel_addIndTypes hcl huses hM hwfb
  intro d hd us hlen hok v hlev ps1 ps2 idxs1 idxs2 hps hidxs
  have hpwfb := (hwfb.ok_valid us hlen hok).2.1
  have hpsCanonEq : canonTele H M v [] decl.params ps1 = canonTele H M v [] decl.params ps2 :=
    canonTele_eq_of_teleRel hps
  have hpsCanonRel : TeleRel H M v [] [] decl.params ps1 (canonTele H M v [] decl.params ps1) :=
    teleRel_canonTele (fun i hi ys1 ys2 hys => (hpwfb.sound hcl hM i hi .nil hys).1) hps
  have hpsCanonRefl : TeleRel H M v [] [] decl.params
      (canonTele H M v [] decl.params ps1) (canonTele H M v [] decl.params ps1) :=
    hpsCanonRel.symm.refl_left
  have hidxsCanonEq :
      canonTele H M v ps1.reverse decl.types[d].indices idxs1 =
      canonTele H M v ps2.reverse decl.types[d].indices idxs2 :=
    canonTele_eq_of_teleRel hidxs
  dsimp only [indFamilyX]
  have hgetD : decl.types.getD d ⟨.anonymous, [], []⟩ = decl.types[d] := by
    simp [List.getD, List.getElem?_eq_getElem hd]
  simp only [List.reverse_reverse, hgetD]
  refine ⟨?_, ?_⟩
  · by_cases hlv : decl.level.eval v = 0
    · have hlv' : decl.level.eval (fun i => us.getD i 0) = 0 := hlv
      have h0 : H.USetoid (decl.level.eval v) hlev = H.USetoid 0 H.inBound_zero := by congr 1
      rw [h0, H.mem_USetoid_zero]
      simp only [hlv', ↓reduceIte]
      exact propOfPred_mem_propSet H _
    · have hlv' : decl.level.eval (fun i => us.getD i 0) ≠ 0 := hlv
      simp only [hlv', ↓reduceIte]
      obtain ⟨lev, hlevEq⟩ := Nat.exists_eq_succ_of_ne_zero hlv
      change decl.level.eval (fun i => us.getD i 0) = lev + 1 at hlevEq
      have hlevB : InBound (lev + 1) := hlevEq ▸ hlev
      have hUeq : H.USetoid (decl.level.eval v) hlev = H.USetoid (lev + 1) hlevB := by congr 1
      rw [hUeq, H.mem_USetoid_succ]
      have hWU := (indW_spec hcl huses hM hwfb hlen hok hlevEq hpsCanonRefl).1
      have hG := H.groth_U (lev + 1) (Nat.succ_pos lev) hlevB
      have hsepU := hG.2.2.2.2.2.1
        (fun w => ValidNode H M decl v (canonTele H M v [] decl.params ps1).reverse w d
          (canonTele H M v ps1.reverse decl.types[d].indices idxs1))
        _ hWU
      refine ⟨hG.pair_mem hsepU (hG.diag_mem hsepU),
        H.isSetoid_sDisc (H.groth_UTop.1 _ _ hsepU (H.U_mem_UTop (lev +
          1) (Nat.succ_pos lev) hlevB))⟩
  · change (if decl.level.eval v = 0 then
        propOfPred H (Nonempty (PropNode H M decl v (canonTele H M v [] decl.params ps1).reverse d
          (canonTele H M v ps1.reverse decl.types[d].indices idxs1)))
      else
        H.sDisc (H.sep (fun w =>
          ValidNode H M decl v (canonTele H M v [] decl.params ps1).reverse w d
          (canonTele H M v ps1.reverse decl.types[d].indices idxs1))
          (indW H M decl v (canonTele H M v [] decl.params ps1).reverse))) =
      (if decl.level.eval v = 0 then
        propOfPred H (Nonempty (PropNode H M decl v (canonTele H M v [] decl.params ps2).reverse d
          (canonTele H M v ps2.reverse decl.types[d].indices idxs2)))
      else
        H.sDisc (H.sep (fun w =>
          ValidNode H M decl v (canonTele H M v [] decl.params ps2).reverse w d
          (canonTele H M v ps2.reverse decl.types[d].indices idxs2))
          (indW H M decl v (canonTele H M v [] decl.params ps2).reverse)))
    rw [hpsCanonEq, hidxsCanonEq]

/-! ## 3. Canonical Semantic Corollaries (`False`, `Eq`, `Iff`, `Nonempty`) -/

/-- Canonical `False` inductive declaration (matches `Spec.Cert.vFalseDecl` definitionally). -/
@[expose] def canonFalseDecl : VInductDecl :=
  { uvars := 0, params := [], level := .zero, largeElim := true, isK := false
  , types := [{ name := VName.mkStr1 "False", indices := [], ctors := [] }] }

/-- Canonical `Eq` inductive declaration (matches `Spec.Cert.vEqDecl` definitionally). -/
@[expose] def canonEqDecl : VInductDecl :=
  { uvars := 1, params := [.sort (.param 0), .bvar 0], level := .zero, largeElim := true
  , isK := true
  , types :=
      [{ name := vNameEq, indices := [.bvar 1]
       , ctors := [{ name := vNameEqRefl, fields := [], fieldSorts := [], indices :=
         [.bvar 0] }] }] }

/-- Canonical `Iff` inductive declaration (`Iff a b` with `Iff.intro : (a → b) → (b → a) → Iff a
b`). -/
@[expose] def canonIffDecl : VInductDecl :=
  { uvars := 0, params := [.sort .zero, .sort .zero], level := .zero, largeElim := true
  , isK := false
  , types :=
      [{ name := vNameIff, indices := []
       , ctors :=
           [{ name := VName.mkStr2 "Iff" "intro"
            , fields := [.forallE (.bvar 1) (.bvar 1), .forallE (.bvar 1) (.bvar 3)]
            , fieldSorts := [.zero, .zero], indices := [] }] }] }

/-- Canonical `Nonempty` inductive declaration (`Nonempty.{u} α` with `Nonempty.intro : α → Nonempty
α`). -/
@[expose] def canonNonemptyDecl : VInductDecl :=
  { uvars := 1, params := [.sort (.param 0)], level := .zero, largeElim := false, isK := false
  , types :=
      [{ name := vNameNonempty, indices := []
       , ctors :=
           [{ name := VName.mkStr2 "Nonempty" "intro"
            , fields := [.bvar 0], fieldSorts := [.param 0], indices := [] }] }] }

/-- Clean 1-line inversion lemma for `PropNode` avoiding dependent-index elimination friction. -/
theorem PropNode.inv.{u} {InBound : Nat → Prop} {H : SemHierarchy.{u} InBound}
    {M : ConstInterp H} {decl : VInductDecl} {v : Nat → Nat} {psRev : List H.Val}
    {d : Nat} {idxs : List H.Val} (t : PropNode H M decl v psRev d idxs) :
    ∃ (ci : Nat) (hd : d < decl.types.length) (hci : ci < decl.types[d].ctors.length)
      (nrRev : List H.Val),
      ValidNR H M decl v psRev decl.types[d].ctors[ci] nrRev ∧
      idxs = canonTele H M v psRev decl.types[d].indices
        (decl.types[d].ctors[ci].indices.map (evalExpr H M v (nrRev ++ psRev))) := by
  cases t with
  | mk hd hci nrRev hnr _ => exact ⟨_, hd, hci, nrRev, hnr, rfl⟩

/-- Any 0-constructor `Prop` inductive (such as `False`) evaluates to `H.propFalse`! -/
theorem indFamilyX_false {InBound : Nat → Prop} {H : SemHierarchy InBound}
    (M : ConstInterp H) :
    (addIndTypesInterp H M canonFalseDecl (indFamilyX H M canonFalseDecl)).val
      (VName.mkStr1 "False") [] = H.propFalse := by
  have hfind : canonFalseDecl.findIndIdx (VName.mkStr1 "False") = some 0 := by
    simp [canonFalseDecl, VInductDecl.findIndIdx, VInductDecl.findIndIdx.go]
  dsimp only [addIndTypesInterp]
  rw [hfind]
  simp only [canonFalseDecl, List.getElem?_cons_zero, List.append_nil, curriedLam,
    indFamilyX, VLevel.eval, ↓reduceIte]
  apply propOfPred_neg
  rintro ⟨t⟩
  obtain ⟨ci, _, hci, _, _, _⟩ := t.inv
  cases hci

/-- `canonEqDecl` yields `HasCanonicalEq` AND `rawApp (val Eq [0]) (USetoid 0) = H.empty`! -/
theorem indFamilyX_eq {InBound : Nat → Prop} {H : SemHierarchy InBound}
    (M : ConstInterp H) :
    let M' := addIndTypesInterp H M canonEqDecl (indFamilyX H M canonEqDecl)
    HasCanonicalEq H M' ∧
    H.rawApp (M'.val vNameEq [0]) (H.USetoid 0 H.inBound_zero) = H.empty := by
  intro M'
  have hfind : canonEqDecl.findIndIdx vNameEq = some 0 := by
    simp [canonEqDecl, VInductDecl.findIndIdx, VInductDecl.findIndIdx.go]
  have hM'eq : ∀ u (hu : InBound u),
      M'.val vNameEq [u] =
      H.rawLam (H.car (H.USetoid u hu)) (fun S =>
        H.rawLam (H.car S) fun a => H.rawLam (H.car S) fun b =>
          indFamilyX H M canonEqDecl 0 [u] [a, S] [b]) := by
    intro u hu
    dsimp only [M', addIndTypesInterp]
    rw [hfind]
    simp only [canonEqDecl, List.getElem?_cons_zero, List.cons_append, List.nil_append,
      curriedLam, evalExpr, VLevel.eval, List.getD_cons_zero, List.getD_cons_succ,
      evalSort_inBound H hu, List.length_singleton, List.drop_succ_cons, List.drop_zero,
      List.take_succ_cons, List.take_zero]
  refine ⟨?_, ?_⟩
  · intro u hu S a b hS ha hb
    have hSs := H.isSetoid_of_mem_USetoid hS
    rw [hM'eq u hu, H.rawApp_rawLam hS, H.rawApp_rawLam ha, H.rawApp_rawLam hb]
    have hcanS : H.canon (H.USetoid u hu) S = S :=
      (H.sEq_USetoid.mp (H.canon_sEq (H.isSetoid_USetoid u hu) hS)).2.symm
    have hbody : indFamilyX H M canonEqDecl 0 [u] [a, S] [b] =
        propOfPred H (Nonempty (PropNode H M canonEqDecl (fun i => [u].getD i 0)
          [H.canon S a, S] 0 [H.canon S b])) := by
      unfold indFamilyX
      simp only [canonEqDecl, VLevel.eval, ↓reduceIte, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.singleton_append, canonTele, evalExpr, evalSort_inBound H hu, hcanS,
        List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    rw [hbody]
    have hiff : Nonempty (PropNode H M canonEqDecl (fun i => [u].getD i 0)
        [H.canon S a, S] 0 [H.canon S b]) ↔ H.sEq S a b := by
      constructor
      · rintro ⟨t⟩
        obtain ⟨ci, _, hci, nrRev, hnr, hidx0⟩ := t.inv
        have hci0 : ci = 0 := by simp [canonEqDecl] at hci; omega
        subst hci0
        have hnr0 : nrRev = [] := by
          have hl := hnr.1; simp [canonEqDecl] at hl; exact hl
        subst hnr0
        simp only [canonEqDecl, List.getElem_cons_zero, List.map_cons, List.map_nil,
          List.nil_append, evalExpr, List.getD_cons_zero, List.getD_cons_succ, canonTele,
          List.cons.injEq, and_true] at hidx0
        have hca : H.sEq S a (H.canon S a) := H.canon_sEq hSs ha
        have hcb : H.sEq S b (H.canon S b) := H.canon_sEq hSs hb
        have hcc : H.canon S (H.canon S a) = H.canon S a := H.canon_idemp hSs ha
        rw [hcc] at hidx0
        exact hSs.sEq_trans hca (hidx0.symm ▸ hSs.sEq_symm hcb)
      · intro hab
        have heq : H.canon S (H.canon S a) = H.canon S b :=
          (H.canon_idemp hSs ha).trans (H.canon_eq_of_sEq hSs hab)
        have hnode : PropNode H M canonEqDecl (fun i => [u].getD i 0)
            [H.canon S a, S] 0 [H.canon S (H.canon S a)] := by
          have hmk := PropNode.mk (H := H) (M := M) (decl := canonEqDecl)
            (v := fun i => [u].getD i 0) (psRev := [H.canon S a, S])
            (d := 0) (ci := 0) (hd := Nat.zero_lt_one) (hci := Nat.zero_lt_one)
            (nrRev := []) (hnr := ⟨rfl, fun _ hi => False.elim (Nat.not_lt_zero _ hi)⟩)
            (children := fun _ ht => False.elim (Nat.not_lt_zero _ ht))
          simpa [canonEqDecl, evalExpr, canonTele] using hmk
        exact ⟨heq ▸ hnode⟩
    by_cases hab : H.sEq S a b
    · rw [dite_eq_left hab, propOfPred_pos H (hiff.mpr hab)]
    · rw [dite_eq_right hab, propOfPred_neg H fun h => hab (hiff.mp h)]
  · rw [hM'eq 0 H.inBound_zero]
    apply rawApp_rawLam_of_not_mem
    rw [H.mem_USetoid_zero]
    exact uSetoid_zero_not_mem_propSet H

/-- `canonNonemptyDecl` yields `HasCanonicalNonempty`! -/
theorem indFamilyX_nonempty {InBound : Nat → Prop} {H : SemHierarchy InBound}
    (M : ConstInterp H) :
    HasCanonicalNonempty H
      (addIndTypesInterp H M canonNonemptyDecl (indFamilyX H M canonNonemptyDecl)) := by
  intro u hu S hS
  have hSs := H.isSetoid_of_mem_USetoid hS
  have hfind : canonNonemptyDecl.findIndIdx vNameNonempty = some 0 := by
    simp [canonNonemptyDecl, VInductDecl.findIndIdx, VInductDecl.findIndIdx.go]
  have hcanS : H.canon (H.USetoid u hu) S = S :=
    (H.sEq_USetoid.mp (H.canon_sEq (H.isSetoid_USetoid u hu) hS)).2.symm
  have hval : (addIndTypesInterp H M canonNonemptyDecl (indFamilyX H M canonNonemptyDecl)).val
      vNameNonempty [u] = H.rawLam (H.car (H.USetoid u hu)) (fun S' =>
        indFamilyX H M canonNonemptyDecl 0 [u] [S'] []) := by
    dsimp only [addIndTypesInterp]
    rw [hfind]
    simp only [canonNonemptyDecl, List.getElem?_cons_zero, List.append_nil, curriedLam, evalExpr,
      VLevel.eval, List.getD_cons_zero, evalSort_inBound H hu, List.length_nil, List.drop_zero,
      List.take_zero]
  rw [hval, H.rawApp_rawLam hS]
  have hbody : indFamilyX H M canonNonemptyDecl 0 [u] [S] [] =
      propOfPred H (Nonempty (PropNode H M canonNonemptyDecl (fun i =>
        [u].getD i 0) [S] 0 [])) := by
    unfold indFamilyX
    simp only [canonNonemptyDecl, VLevel.eval, ↓reduceIte, List.reverse_cons, List.reverse_nil,
      List.nil_append, canonTele, evalExpr, evalSort_inBound H hu, hcanS, List.getD,
      List.getElem?_cons_zero, Option.getD_some]
  rw [hbody]
  have hiff : Nonempty (PropNode H M canonNonemptyDecl (fun i => [u].getD i 0) [S] 0 []) ↔
      ∃ x, H.mem x (H.car S) := by
    constructor
    · rintro ⟨t⟩
      obtain ⟨ci, _, hci, nrRev, hnr, _⟩ := t.inv
      have hci0 : ci = 0 := by simp [canonNonemptyDecl] at hci; omega
      subst hci0
      have hlen1 : nrRev.length = 1 := by simpa [canonNonemptyDecl] using hnr.1
      have h0' := hnr.2 0 Nat.zero_lt_one
      simp only [canonNonemptyDecl, List.getElem_cons_zero, VInductDecl.hasIndOcc,
        VExpr.hasConst, Bool.false_eq_true, ↓reduceIte, List.length_singleton, Nat.sub_zero,
        evalExpr] at h0'
      rw [List.drop_eq_nil_of_le (Nat.le_of_eq hlen1), List.nil_append, List.getD_cons_zero] at h0'
      exact ⟨_, h0'.1⟩
    · rintro ⟨x, hx⟩
      have hmk := PropNode.mk (H := H) (M := M) (decl := canonNonemptyDecl)
        (v := fun i => [u].getD i 0) (psRev := [S]) (d := 0) (ci := 0)
        (hd := Nat.zero_lt_one) (hci := Nat.zero_lt_one) (nrRev := [H.canon S x])
        (hnr := ⟨rfl, fun i hi => by
          have hi0 : i = 0 := by simp [canonNonemptyDecl] at hi; omega
          subst hi0
          simp only [canonNonemptyDecl, List.getElem_cons_zero, VInductDecl.hasIndOcc,
            VExpr.hasConst, Bool.false_eq_true, ↓reduceIte, List.length_singleton, Nat.sub_zero,
            List.drop_succ_cons, List.drop_zero, List.nil_append, evalExpr, List.getD_cons_zero]
          exact ⟨H.canon_mem hSs hx, (H.canon_idemp hSs hx).symm⟩⟩)
        (children := fun _ ht => False.elim (Nat.not_lt_zero _ ht))
      exact ⟨by simpa [canonNonemptyDecl, canonTele] using hmk⟩
  by_cases hex : ∃ x, H.mem x (H.car S)
  · rw [dite_eq_left hex, propOfPred_pos H (hiff.mpr hex)]
  · rw [dite_eq_right hex, propOfPred_neg H fun h => hex (hiff.mp h)]

/-- `canonIffDecl` yields `HasCanonicalIff`! -/
theorem indFamilyX_iff {InBound : Nat → Prop} {H : SemHierarchy InBound}
    (M : ConstInterp H) :
    HasCanonicalIff H
      (addIndTypesInterp H M canonIffDecl (indFamilyX H M canonIffDecl)) := by
  intro a b ha hb
  have haU : H.mem a (H.car (H.USetoid 0 H.inBound_zero)) := H.mem_USetoid_zero.mpr ha
  have hbU : H.mem b (H.car (H.USetoid 0 H.inBound_zero)) := H.mem_USetoid_zero.mpr hb
  have hcanA : H.canon (H.USetoid 0 H.inBound_zero) a = a :=
    (H.sEq_USetoid.mp (H.canon_sEq (H.isSetoid_USetoid 0 H.inBound_zero) haU)).2.symm
  have hcanB : H.canon (H.USetoid 0 H.inBound_zero) b = b :=
    (H.sEq_USetoid.mp (H.canon_sEq (H.isSetoid_USetoid 0 H.inBound_zero) hbU)).2.symm
  have hfind : canonIffDecl.findIndIdx vNameIff = some 0 := by
    simp [canonIffDecl, VInductDecl.findIndIdx, VInductDecl.findIndIdx.go]
  have hval : (addIndTypesInterp H M canonIffDecl (indFamilyX H M canonIffDecl)).val
      vNameIff [] = H.rawLam (H.car (H.USetoid 0 H.inBound_zero)) (fun a' =>
        H.rawLam (H.car (H.USetoid 0 H.inBound_zero)) fun b' =>
          indFamilyX H M canonIffDecl 0 [] [b', a'] []) := by
    dsimp only [addIndTypesInterp]
    rw [hfind]
    simp only [canonIffDecl, List.getElem?_cons_zero, List.append_nil, curriedLam, evalExpr,
      VLevel.eval, evalSort_inBound H H.inBound_zero, List.length_nil, List.drop_zero,
      List.take_zero]
  rw [hval, H.rawApp_rawLam haU, H.rawApp_rawLam hbU]
  have hbody : indFamilyX H M canonIffDecl 0 [] [b, a] [] =
      propOfPred H (Nonempty (PropNode H M canonIffDecl (fun i => [].getD i 0) [b, a] 0 [])) := by
    unfold indFamilyX
    simp only [canonIffDecl, VLevel.eval, ↓reduceIte, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.singleton_append, canonTele, evalExpr,
        evalSort_inBound H H.inBound_zero,
      hcanA, hcanB, List.getD, List.getElem?_cons_zero, Option.getD_some]
  rw [hbody]
  have hRab : H.IsRespFam a (fun _ => b) :=
    ⟨H.prop_isSetoid ha, fun _ _ => H.prop_isSetoid hb, fun _ _ _ => rfl⟩
  have hRba : H.IsRespFam b (fun _ => a) :=
    ⟨H.prop_isSetoid hb, fun _ _ => H.prop_isSetoid ha, fun _ _ _ => rfl⟩
  have hcolAB := H.sPi_prop_collapse hRab fun _ _ => hb
  have hcolBA := H.sPi_prop_collapse hRba fun _ _ => ha
  have hiff : Nonempty (PropNode H M canonIffDecl (fun i => [].getD i 0) [b, a] 0 []) ↔
      (a = H.propTrue ↔ b = H.propTrue) := by
    constructor
    · rintro ⟨t⟩
      obtain ⟨ci, _, hci, nrRev, hnr, _⟩ := t.inv
      have hci0 : ci = 0 := by simp [canonIffDecl] at hci; omega
      subst hci0
      have h0' := hnr.2 0 (by simp [canonIffDecl])
      have h1' := hnr.2 1 (by simp [canonIffDecl])
      have hlen2 : nrRev.length = 2 := by simpa [canonIffDecl] using hnr.1
      cases nrRev with
      | nil => cases hlen2
      | cons x1 rest =>
        cases rest with
        | nil => cases hlen2
        | cons x0 tail =>
          cases tail with
          | cons _ _ => cases hlen2
          | nil =>
            simp only [canonIffDecl, List.getElem_cons_zero, List.getElem_cons_succ,
              VInductDecl.hasIndOcc, VExpr.hasConst, Bool.or_false, Bool.false_eq_true,
              ↓reduceIte, List.length_cons, List.length_nil, Nat.sub_zero, List.drop_succ_cons,
              List.drop_zero, List.nil_append, List.cons_append, evalExpr, List.getD_cons_zero,
              List.getD_cons_succ] at h0' h1'
            have hABT : H.sPi a (fun _ => b) = H.propTrue :=
              (H.prop_proof_irrel hcolAB.1 h0'.1 h0'.1).2.2
            have hBAT : H.sPi b (fun _ => a) = H.propTrue :=
              (H.prop_proof_irrel hcolBA.1 h1'.1 h1'.1).2.2
            constructor
            · intro haT
              exact hcolAB.2.mp hABT H.empty (by
                rw [haT, SemHierarchy.propTrue, SemHierarchy.sDisc, H.car_mkSetoid,
                  H.mem_singleton])
            · intro hbT
              exact hcolBA.2.mp hBAT H.empty (by
                rw [hbT, SemHierarchy.propTrue, SemHierarchy.sDisc, H.car_mkSetoid,
                  H.mem_singleton])
    · intro habIff
      have hABT : H.sPi a (fun _ => b) = H.propTrue := hcolAB.2.mpr fun p hp =>
        habIff.mp (H.prop_proof_irrel ha hp hp).2.2
      have hBAT : H.sPi b (fun _ => a) = H.propTrue := hcolBA.2.mpr fun p hp =>
        habIff.mpr (H.prop_proof_irrel hb hp hp).2.2
      have heMem : H.mem H.empty (H.car H.propTrue) := by
        rw [SemHierarchy.propTrue, SemHierarchy.sDisc, H.car_mkSetoid, H.mem_singleton]
      have hcanE : H.canon H.propTrue H.empty = H.empty :=
        (H.sEq_sDisc.mp (H.canon_sEq H.isSetoid_propTrue heMem)).2.symm
      have hmk := PropNode.mk (H := H) (M := M) (decl := canonIffDecl)
        (v := fun i => [].getD i 0) (psRev := [b, a]) (d := 0) (ci := 0)
        (hd := Nat.zero_lt_one) (hci := Nat.zero_lt_one) (nrRev := [H.empty, H.empty])
        (hnr := ⟨rfl, fun i hi => by
          have hlt2 : i < 2 := by simpa [canonIffDecl] using hi
          match i, hlt2 with
          | 0, _ =>
            simp only [canonIffDecl, List.getElem_cons_zero, VInductDecl.hasIndOcc, VExpr.hasConst,
              Bool.or_false, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil,
              Nat.sub_zero, List.drop_succ_cons, List.drop_zero, List.nil_append, evalExpr,
              List.getD_cons_zero, List.getD_cons_succ, hABT]
            exact ⟨heMem, hcanE.symm⟩
          | 1, _ =>
            simp only [canonIffDecl, List.getElem_cons_succ, List.getElem_cons_zero,
              VInductDecl.hasIndOcc, VExpr.hasConst, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
              List.length_cons, List.length_nil]
            change H.mem H.empty (H.car (H.sPi b fun _ => a)) ∧
              H.empty = H.canon (H.sPi b fun _ => a) H.empty
            rw [hBAT]
            exact ⟨heMem, hcanE.symm⟩⟩)
        (children := fun _ ht => False.elim (Nat.not_lt_zero _ ht))
      exact ⟨by simpa [canonIffDecl, canonTele] using hmk⟩
  by_cases h : a = H.propTrue ↔ b = H.propTrue
  · rw [dite_eq_left h, propOfPred_pos H (hiff.mpr h)]
  · rw [dite_eq_right h, propOfPred_neg H fun hp => h (hiff.mp hp)]

end

end LeanQbe.T.Examples.LeanKernel.Spec.Model
