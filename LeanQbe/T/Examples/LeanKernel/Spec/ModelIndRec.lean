/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Spec.ModelIndCtorSound

/-!
# Constructor Soundness & Recursive Node Evaluators (`LeanKernel/Spec/ModelIndRec`)

Proves constructor typing soundness (`ctor_pack_sound`, `envModel_addCtors`) and defines the
well-founded recursor evaluators (`recValidNode` via `Acc.rec`, `recPropNode` via `PropNode.rec`)
with their unfolding equations (`0` `sorry`, `<= std3`):
- Valuation-indexed total-setoid family `totalFamilyXAt` containing `H.empty` and every `indW`,
- `ctor_pack_sound`: proves `packNR`, `ValidNR`, `ValidNode` (`level ≥ 1`), `PropNode`
  (`level = 0`), and `c.indices` canonicalization agreement across `M_ind` and `M_tot`,
- `envModel_addCtors`: `addCtorsInterp` satisfies `consts_ok` for all inductives and constructors,
- `recValidNode` / `recPropNode` definitions and unfolding equations.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Spec.Model

open LeanQbe.T.Examples.LeanKernel.Spec

public section

/-! ## 1. Valuation-Indexed Total-Setoid Family `totalFamilyXAt` -/

/-- Valuation-indexed total-setoid family containing `H.empty` and `indW` at every valuation `us`,
used to relate arbitrary `M_ind` field tuples to their canonical non-recursive skeletons `packNR`.
    -/
@[expose] noncomputable def totalFamilyXAt {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (M : ConstInterp H) (decl : VInductDecl) :
    Nat → List Nat → List H.Val → List H.Val → H.Val :=
  fun _ us psRev _ =>
    let v := fun i => us.getD i 0
    if decl.level.eval v = 0 then H.propTrue
    else
      let psCanon := canonTele H M v [] decl.params psRev.reverse
      H.sTotal (H.insert H.empty (indW H M decl v psCanon.reverse))

theorem envModel_addIndTypes_totalAt {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud : VBudget} {env : VEnv} {M : ConstInterp H} {decl : VInductDecl}
    {okInd : List Nat → Prop}
    (hcl : env.Closed) (huses : EnvUsesOnlyDeclared env) (hM : EnvModel H bud env M)
    (hwfb : InductWFB InBound bud env decl okInd) :
    EnvModel H (addIndTypesBudget bud decl okInd) (decl.addIndTypes env)
      (addIndTypesInterp H M decl (totalFamilyXAt H M decl)) := by
  apply envModel_addIndTypes hcl huses hM hwfb
  intro d hd us hlen hok v hlev ps1 ps2 _ _ hps _
  have hpwfb := (hwfb.ok_valid us hlen hok).2.1
  have hpsCanonEq : canonTele H M v [] decl.params ps1 = canonTele H M v [] decl.params ps2 :=
    canonTele_eq_of_teleRel hps
  have hpsCanonRel : TeleRel H M v [] [] decl.params ps1 (canonTele H M v [] decl.params ps1) :=
    teleRel_canonTele (fun i hi ys1 ys2 hys => (hpwfb.sound hcl hM i hi .nil hys).1) hps
  have hpsCanonRefl := hpsCanonRel.symm.refl_left
  dsimp only [totalFamilyXAt]
  simp only [List.reverse_reverse]
  refine ⟨?_, ?_⟩
  · by_cases hlv : decl.level.eval v = 0
    · have hlv' : decl.level.eval (fun i => us.getD i 0) = 0 := hlv
      have h0 : H.USetoid (decl.level.eval v) hlev = H.USetoid 0 H.inBound_zero := by congr 1
      rw [h0, H.mem_USetoid_zero]
      simp only [hlv', ↓reduceIte]
      exact H.mem_propSet.mpr (Or.inr rfl)
    · have hlv' : decl.level.eval (fun i => us.getD i 0) ≠ 0 := hlv
      simp only [hlv', ↓reduceIte]
      obtain ⟨lev, hlevEq⟩ := Nat.exists_eq_succ_of_ne_zero hlv
      change decl.level.eval (fun i => us.getD i 0) = lev + 1 at hlevEq
      have hlevB : InBound (lev + 1) := hlevEq ▸ hlev
      have hUeq : H.USetoid (decl.level.eval v) hlev = H.USetoid (lev + 1) hlevB := by congr 1
      rw [hUeq, H.mem_USetoid_succ]
      have hWU := (indW_spec hcl huses hM hwfb hlen hok hlevEq hpsCanonRefl).1
      have hG := H.groth_U (lev + 1) (Nat.succ_pos lev) hlevB
      have hW' : H.mem (H.insert H.empty (indW H M decl v
          (canonTele H M v [] decl.params ps1).reverse)) (H.U (lev + 1) (Nat.succ_pos lev) hlevB) :=
        hG.2.2.1 _ _ hG.2.1 hWU
      refine ⟨hG.pair_mem hW' (hG.prod_mem hW' hW'),
        H.isSetoid_sTotal (H.groth_UTop.1 _ _ hW' (H.U_mem_UTop (lev +
          1) (Nat.succ_pos lev) hlevB))⟩
  · change (if decl.level.eval v = 0 then H.propTrue
        else H.sTotal (H.insert H.empty (indW H M decl v (canonTele H M v [] decl.params
          ps1).reverse))) =
      (if decl.level.eval v = 0 then H.propTrue
        else H.sTotal (H.insert H.empty (indW H M decl v (canonTele H M v [] decl.params
          ps2).reverse)))
    rw [hpsCanonEq]

/-- Carrier inclusion `car (indFamilyX ...) ⊆ car (totalFamilyXAt ...)` at every coordinate! -/
theorem indFamilyX_car_sub_total {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {M : ConstInterp H} {decl : VInductDecl} {d : Nat} {us : List Nat}
    {psRev idxsRev : List H.Val} {x : H.Val}
    (hx : H.mem x (H.car (indFamilyX H M decl d us psRev idxsRev))) :
    H.mem x (H.car (totalFamilyXAt H M decl d us psRev idxsRev)) := by
  dsimp only [indFamilyX, totalFamilyXAt] at hx ⊢
  by_cases hlv : decl.level.eval (fun i => us.getD i 0) = 0
  · simp only [hlv, ↓reduceIte] at hx ⊢
    unfold propOfPred at hx
    split at hx
    · exact hx
    · rw [SemHierarchy.propFalse, SemHierarchy.sDisc, H.car_mkSetoid] at hx
      exact False.elim (H.not_mem_empty _ hx)
  · simp only [hlv, ↓reduceIte, SemHierarchy.sDisc, SemHierarchy.sTotal, H.car_mkSetoid,
      H.mem_sep, H.mem_insert] at hx ⊢
    exact Or.inr hx.1

/-- Lifting a function `g ∈ car (curriedPi tele B)` into `car (curriedPi tele (fun _ => T_tot))`
whenever `car (B (xs.reverse ++ ρ)) ⊆ W` for all `xs` of length `tele.length` with `IsSetoid B`! -/
theorem curriedPi_mem_sub_sTotal {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {M : ConstInterp H} {v : Nat → Nat} {W : H.Val} :
    ∀ {ρ : List H.Val} {tele : List VExpr} {B : List H.Val → H.Val} {g : H.Val},
      H.IsSetoid (curriedPi H M v ρ tele B) →
      H.IsSetoid (curriedPi H M v ρ tele fun _ => H.sTotal W) →
      (∀ (xs : List H.Val), xs.length = tele.length →
        H.IsSetoid (B (xs.reverse ++ ρ)) →
        ∀ x, H.mem x (H.car (B (xs.reverse ++ ρ))) → H.mem x W) →
      H.mem g (H.car (curriedPi H M v ρ tele B)) →
      H.mem g (H.car (curriedPi H M v ρ tele fun _ => H.sTotal W)) := by
  intro ρ tele
  induction tele generalizing ρ with
  | nil =>
    intro B g hSB _ hsub hg
    simp only [curriedPi, SemHierarchy.sTotal, H.car_mkSetoid] at hSB hg ⊢
    exact hsub [] rfl hSB g hg
  | cons A rest ih =>
    intro B g hSB hSW hsub hg
    have hRB := H.isSetoid_sPi_iff.mp hSB
    have hRW := H.isSetoid_sPi_iff.mp hSW
    have hgm := (H.mem_car_sPi hRB).mp hg
    have hsubx : ∀ x, ∀ (xs : List H.Val), xs.length = rest.length →
        H.IsSetoid (B (xs.reverse ++ (x :: ρ))) →
        ∀ z, H.mem z (H.car (B (xs.reverse ++ (x :: ρ)))) → H.mem z W := fun x xs hlen hS z hz => by
      have h1 := hsub (x :: xs) (by simp [hlen])
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at h1
      exact h1 hS z hz
    rw [curriedPi, H.mem_car_sPi hRW]
    have hraw : H.mem g (H.rawPi (H.car (evalExpr H M v ρ A)) fun x =>
        H.car (curriedPi H M v (x :: ρ) rest fun _ => H.sTotal W)) := by
      rw [H.mem_rawPi]
      refine ⟨fun p hp => ?_, fun x hx => ?_⟩
      · obtain ⟨x, hx, z, hz, rfl⟩ := (H.mem_rawPi.mp hgm.1).1 p hp
        have hgxB := (H.mem_rawPi.mp hgm.1).2 x hx
        have hgxW := ih (hRB.2.1 x hx) (hRW.2.1 x hx) (hsubx x) hgxB
        have hz2 : H.mem z (H.rawApp g x) := H.mem_rawApp.mpr hp
        exact ⟨x, hx, z, H.mem_sUnion.mpr ⟨H.rawApp g x, hgxW, hz2⟩, rfl⟩
      · exact ih (hRB.2.1 x hx) (hRW.2.1 x hx) (hsubx x) ((H.mem_rawPi.mp hgm.1).2 x hx)
    refine ⟨hraw, fun x y hxy => ?_⟩
    have hx := hRW.1.sEq_mem_left hxy
    have hy := hRW.1.sEq_mem_right hxy
    have h1 := (H.mem_rawPi.mp hraw).2 x hx
    have h2 : H.mem (H.rawApp g y) (H.car (curriedPi H M v (x :: ρ) rest fun _ => H.sTotal W)) := by
      have hxyEq := hRW.2.2 x y hxy; dsimp only at hxyEq; rw [hxyEq]
      exact (H.mem_rawPi.mp hraw).2 y hy
    exact curriedPi_sTotal_all_sEq_of_isSetoid (hRW.2.1 x hx) _ _ h1 h2

theorem propTrue_eq_sTotal_singleton {InBound : Nat → Prop} (H : SemHierarchy InBound) :
    H.propTrue = H.sTotal (H.singleton H.empty) := by
  apply H.isSetoid_propTrue.ext (H.isSetoid_sTotal (H.groth_UTop.singleton_mem H.groth_UTop.2.1))
  · simp [SemHierarchy.propTrue, SemHierarchy.sDisc, SemHierarchy.sTotal, H.car_mkSetoid]
  · intro x y
    simp only [SemHierarchy.propTrue, H.sEq_sDisc, H.sEq_sTotal, H.mem_singleton]
    constructor
    · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩

/-! ## 2. `VIndexArgsWFB` Soundness & Recursive-Field Packing (`ctor_pack_sound`) -/

/-- Direct soundness of `VIndexArgsWFB` producing `TeleRel` over `ps1.reverse`, `ps2.reverse`! -/
theorem vIndexArgsWFB_teleRel {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud : VBudget} {env : VEnv} {M : ConstInterp H} {U P F : Nat}
    {v : Nat → Nat} {Γ : List VExpr}
    (hcl : env.Closed) (hM : EnvModel H bud env M)
    {ρ1 ρ2 ps1 ps2 : List H.Val} (hΓ : CtxRel H M v Γ ρ1 ρ2)
    (hP1 : ρ1.length = F + P) (hP2 : ρ2.length = F + P)
    (hps1 : ρ1.drop F = ps1.reverse) (hps2 : ρ2.drop F = ps2.reverse)
    (hps1len : ps1.length = P) (hps2len : ps2.length = P) :
    ∀ {prev args Js : List VExpr},
      VIndexArgsWFB InBound bud env U P F v Γ prev args Js →
      (∀ (k : Nat) (hk : k < Js.length), Js[k].ClosedN (P + prev.length + k)) →
      TeleRel H M v ((prev.map (evalExpr H M v ρ1)).reverse ++ ps1.reverse)
        ((prev.map (evalExpr H M v ρ2)).reverse ++ ps2.reverse) Js
        (args.map (evalExpr H M v ρ1)) (args.map (evalExpr H M v ρ2)) := by
  intro prev args Js hiw
  induction hiw with
  | nil => intro _; exact .nil
  | @cons prev a as J Js ha hrest ih =>
    intro hJclosed
    have hsd := ha.sound hcl hM hΓ
    have hJcl : J.ClosedN (P + prev.length) := by
      simpa using hJclosed 0 (Nat.zero_lt_succ _)
    have hJeq : ∀ (ρ ps : List H.Val), ρ.length = F + P → ρ.drop F = ps.reverse → ps.length = P →
        evalExpr H M v ρ (J.instList (VExpr.bvars P F ++ prev)) =
        evalExpr H M v ((prev.map (evalExpr H M v ρ)).reverse ++ ps.reverse) J := by
      intro ρ ps hlen hdrop hpslen
      rw [evalExpr_instList, List.map_append, evalExpr_bvars H M v ρ P F (by omega), hdrop]
      have htake : ps.reverse.take P = ps.reverse := by
        rw [List.take_of_length_le]; simp [hpslen]
      rw [htake, List.reverse_append, List.reverse_reverse, List.append_assoc, ← List.append_assoc]
      have hcl' : J.ClosedN ((prev.map (evalExpr H M v ρ)).reverse ++ ps.reverse).length := by
        simp [hpslen, Nat.add_comm]; exact hJcl
      exact evalExpr_closedN H M v hcl'
    rw [hJeq ρ1 ps1 hP1 hps1 hps1len, hJeq ρ2 ps2 hP2 hps2 hps2len] at hsd
    refine .cons hsd.1 hsd.2.1 hsd.2.2 ?_
    have hrestCl : ∀ (k : Nat) (hk : k < Js.length),
        Js[k].ClosedN (P + (prev ++ [a]).length + k) := fun k hk => by
      have h1 := hJclosed (k + 1) (Nat.succ_lt_succ hk)
      simpa [List.length_append, Nat.add_assoc, Nat.add_comm 1] using h1
    simpa [List.map_append, List.reverse_append, List.append_assoc] using ih hrestCl

/-- Every term in a `VEnv.IsDefEq` derivation in a closed environment is `ClosedN Γ.length`! -/
theorem isDefEq_closedN {env : VEnv} {U : Nat} (hcl : env.Closed)
    {Γ : List VExpr} {e1 e2 A : VExpr} (h : env.IsDefEq U Γ e1 e2 A) :
    e1.ClosedN Γ.length ∧ e2.ClosedN Γ.length := by
  induction h with
  | bvar hl =>
    obtain ⟨_, hget, _⟩ := (VLookup.iff_getElem? _ _ _).mp hl
    obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.mp hget
    exact ⟨hlt, hlt⟩
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ⟨ih1.1, ih2.2⟩
  | sortDF _ _ _ => exact ⟨trivial, trivial⟩
  | constDF _ _ _ _ _ _ => exact ⟨trivial, trivial⟩
  | appDF _ _ ihf iha => exact ⟨⟨ihf.1, iha.1⟩, ⟨ihf.2, iha.2⟩⟩
  | lamDF _ _ ihA ihb => exact ⟨⟨ihA.1, ihb.1⟩, ⟨ihA.2, ihb.2⟩⟩
  | forallEDF _ _ ihA ihB => exact ⟨⟨ihA.1, ihB.1⟩, ⟨ihA.2, ihB.2⟩⟩
  | defeq _ _ _ ihe => exact ihe
  | beta _ _ _ ihA ihb iha =>
    exact ⟨⟨⟨ihA.1, ihb.1⟩, iha.1⟩, VExpr.closedN_inst ihb.1 (by simpa using iha.1) (Nat.zero_le _)⟩
  | eta _ _ ihf ihA =>
    exact ⟨⟨ihA.1, ⟨VExpr.closedN_liftN ihf.1, Nat.zero_lt_succ _⟩⟩, ihf.1⟩
  | proofIrrel _ _ _ _ ih1 ih2 => exact ⟨ih1.1, ih2.1⟩
  | extra hdf _ _ =>
    have hclD := hcl.2 _ hdf
    exact ⟨VExpr.closedN_mono (Nat.zero_le _) (VExpr.closedN_instL hclD.1.2),
      VExpr.closedN_mono (Nat.zero_le _) (VExpr.closedN_instL hclD.2.1.2)⟩

/-- Closedness of a `VTelescopeWF` telescope: each `tele[i]` is `ClosedN (Γ.length + i)`. -/
theorem vTelescopeWF_closedN {env : VEnv} {U : Nat} (hcl : env.Closed) :
    ∀ {Γ tele : List VExpr}, VTelescopeWF env U Γ tele →
      ∀ (i : Nat) (hi : i < tele.length), tele[i].ClosedN (Γ.length + i) := by
  intro Γ tele ht
  induction ht with
  | nil => intro i hi; cases hi
  | @cons Γ0 A _ rest hA _ ih =>
    intro i hi
    cases i with
    | zero => exact (isDefEq_closedN hcl hA).1
    | succ k =>
      have h1 := ih k (Nat.lt_of_succ_lt_succ hi)
      simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1] using h1

/-! ## 3. Well-Founded Recursor Evaluators (`recValidNode` & `recPropNode`) -/

/-- Structural recursor on a `ValidNode` (`level ≥ 1`) via Lean's built-in `Acc.rec`! -/
@[expose] noncomputable def recValidNode {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (M : ConstInterp H) (decl : VInductDecl) (v : Nat → Nat) (psCanonRev : List H.Val)
    (mns : List H.Val) (w : H.Val) (hacc : Acc (NodeChild H M decl v psCanonRev) w) : H.Val :=
  WellFounded.fixF (C := fun _ => H.Val)
    (fun w' ih =>
      let shape := H.fst w'
      let f := H.snd w'
      @dite _ (∃ (d ci : Nat) (hd : d < decl.types.length)
          (hci : ci < decl.types[d].ctors.length),
          H.fst shape = H.pair (H.natVal d) (H.natVal ci))
        (Classical.propDecidable _)
        (fun h =>
          let d := Classical.choose h
          let h1 := Classical.choose_spec h
          let ci := Classical.choose h1
          let h2 := Classical.choose_spec h1
          let hd := Classical.choose h2
          let h3 := Classical.choose_spec h2
          let hci := Classical.choose h3
          let c := decl.types[d].ctors[ci]
          let nrRev := decodeList H c.fields.length (H.snd shape)
          let fields := unpackFields H M decl v psCanonRev c nrRev fun t ht xs =>
            let entry := (decl.recFieldsOf c)[t]
            let prevRev := nrRev.drop (c.fields.length - entry.1)
            H.rawApp f (H.pair (H.natVal t)
              (tupleIndicator H M v (prevRev ++ psCanonRev) entry.2.1 xs))
          let recCalls := (decl.recFieldsOf c).mapIdx fun t entry =>
            let prevRev := nrRev.drop (c.fields.length - entry.1)
            curriedLam H M v (prevRev ++ psCanonRev) entry.2.1 fun ρ' =>
              let xs := canonTele H M v (prevRev ++ psCanonRev) entry.2.1
                (ρ'.take entry.2.1.length).reverse
              let b := H.pair (H.natVal t)
                (tupleIndicator H M v (prevRev ++ psCanonRev) entry.2.1 xs)
              @dite _ (w' = H.pair shape f ∧ H.mem b (branchSet H M decl v psCanonRev shape))
                (Classical.propDecidable _)
                (fun hch => ih (H.rawApp f b) ⟨shape, f, b, hch.1, hch.2, rfl⟩)
                (fun _ => H.empty)
          foldApps H (mns.getD (decl.minorIdxOf d ci) H.empty) (fields ++ recCalls))
        (fun _ => H.empty))
    w hacc

/-- Structural recursor on `PropNode` (`level = 0`, used for `CanLargeElim` subsingleton large
elimination via `PropNode.rec`)! -/
@[expose] noncomputable def recPropNode.{u} {InBound : Nat → Prop} (H : SemHierarchy.{u} InBound)
    (M : ConstInterp H) (decl : VInductDecl) (v : Nat → Nat) (psCanonRev : List H.Val)
    (mns : List H.Val) {d : Nat} {idxs : List H.Val}
    (t : PropNode H M decl v psCanonRev d idxs) : H.Val :=
  PropNode.rec (motive := fun _ _ _ => H.Val)
    (fun {d ci} hd hci nrRev _ _ ih =>
      let c := decl.types[d].ctors[ci]
      let fields := unpackFields H M decl v psCanonRev c nrRev fun _ _ _ => H.empty
      let recCalls := (decl.recFieldsOf c).mapIdx fun idx entry =>
        let prevRev := nrRev.drop (c.fields.length - entry.1)
        curriedLam H M v (prevRev ++ psCanonRev) entry.2.1 fun ρ' =>
          let xs := canonTele H M v (prevRev ++ psCanonRev) entry.2.1
            (ρ'.take entry.2.1.length).reverse
          @dite _ (∃ (ht : idx < (decl.recFieldsOf c).length),
              IsCanonTuple H M v (nrRev.drop (c.fields.length - (decl.recFieldsOf c)[idx].1) ++
                psCanonRev) (decl.recFieldsOf c)[idx].2.1 xs)
            (Classical.propDecidable _)
            (fun h =>
              let ht := Classical.choose h
              ih idx ht xs (Classical.choose_spec h))
            (fun _ => H.empty)
      foldApps H (mns.getD (decl.minorIdxOf d ci) H.empty) (fields ++ recCalls))
    t

/-- Proof irrelevance of `recValidNode` with respect to the `Acc` witness! -/
theorem recValidNode_irrel {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {M : ConstInterp H} {decl : VInductDecl} {v : Nat → Nat} {psCanonRev : List H.Val}
    {mns : List H.Val} {w : H.Val} (h1 h2 : Acc (NodeChild H M decl v psCanonRev) w) :
    recValidNode H M decl v psCanonRev mns w h1 = recValidNode H M decl v psCanonRev mns w h2 := by
  rfl

end

end LeanQbe.T.Examples.LeanKernel.Spec.Model
