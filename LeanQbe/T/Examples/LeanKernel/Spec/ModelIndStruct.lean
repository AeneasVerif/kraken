/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Spec.ModelIndIotaK

/-!
# Structure Projections, Structure-$\eta$, Unit-Eq, & `envModel_addInduct` (`Spec/ModelIndStruct`)

Completes semantic soundness for `VInductDecl.addInduct` (`0` `sorry`, `<= std3`):
- `evalExpr_mkStructProjs`: recursor-based projections `mkStructProjs` / `mkStructProj` recover
  the exact canonical unpacked fields `nr` of any structure value `s`,
- `projRedDefEqs_ok`: every `df ∈ decl.projRedDefEqs` holds semantically,
- `structEtaDefEq_ok`: if `decl.structEtaDefEq? = some df`, then `df` holds semantically,
- `unitEqDefEq_ok`: if `decl.unitEqDefEq? = some df`, then `df` holds semantically,
- `envUsesOnlyDeclared_addInduct`, `defEqSubtermOk_addInduct`, `envModel_addInduct`, and
  canonical hook corollaries (`False`, `Eq`, `Iff`, `Nonempty`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Spec.Model

open LeanQbe.T.Examples.LeanKernel.Spec

public section

/-! ## 1. Helper: Non-Recursive Structure Field Extraction -/

private theorem getD_append_left {α : Type _} (l1 l2 : List α) (d : α) {i : Nat}
    (hi : i < l1.length) : (l1 ++ l2).getD i d = l1.getD i d := by
  simp only [List.getD, List.getElem?_append_left hi]

/-- Helper: `e.instL (VLevel.params U)` evaluates identically under `v` when `e.LevelWF U`. -/
private theorem evalExpr_instL_params {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (M : ConstInterp H) (v : Nat → Nat) {U : Nat} {e : VExpr} (hwf : e.LevelWF U)
    (ρ : List H.Val) :
    evalExpr H M v ρ (e.instL (VLevel.params U)) = evalExpr H M v ρ e := by
  rw [VExpr.instL_id hwf]

/-- Helper: if `decl.isRec = false`, every constructor field has `decl.hasIndOcc = false` and
`decl.recFieldsOf c = []`. -/
theorem nonRec_fields_noOcc {decl : VInductDecl} (hnoRec : decl.isRec = false)
    {it : VInductType} (hit : it ∈ decl.types) {c : VInductCtor} (hc : c ∈ it.ctors) :
    (∀ f ∈ c.fields, decl.hasIndOcc f = false) ∧ decl.recFieldsOf c = [] := by
  have hall : ∀ f ∈ c.fields, decl.hasIndOcc f = false := by
    unfold VInductDecl.isRec at hnoRec
    rw [List.any_eq_false] at hnoRec
    have h1 := Bool.eq_false_iff.mpr (hnoRec it hit)
    rw [List.any_eq_false] at h1
    have h2 := Bool.eq_false_iff.mpr (h1 c hc)
    rw [List.any_eq_false] at h2
    intro f hf
    exact Bool.eq_false_iff.mpr (h2 f hf)
  refine ⟨hall, ?_⟩
  unfold VInductDecl.recFieldsOf
  suffices ∀ (base : Nat) (fs : List VExpr), (∀ f ∈ fs, decl.hasIndOcc f = false) →
      VInductDecl.recFieldsOf.go decl base fs = [] from this 0 c.fields hall
  intro base fs
  induction fs generalizing base with
  | nil => intro _; rfl
  | cons f rs ih =>
    intro hf
    simp only [VInductDecl.recFieldsOf.go, hf f List.mem_cons_self, Bool.false_eq_true, ↓reduceIte]
    exact ih (base + 1) (fun x hx => hf x (List.mem_cons_of_mem f hx))

/-- Helper: in a 1-type, 0-index, 1-ctor non-recursive structure with `largeElim = true`, every
inhabitant `s ∈ car (indFamilyX 0 us ps.reverse [])` has a unique canonical unpacked field list
`nr` satisfying `TeleRel` under `psCanon.reverse` (and `ps.reverse`)! -/
theorem struct_elem_unpack {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud : VBudget} {env : VEnv} {M : ConstInterp H} {decl : VInductDecl}
    {okInd : List Nat → Prop} {us : List Nat}
    (hcl : env.Closed) (huses : EnvUsesOnlyDeclared env) (hM : EnvModel H bud env M)
    (hsub : DefEqSubtermOk H bud env M)
    (hwfb : InductWFB InBound bud env decl okInd)
    (hlen : us.length = decl.uvars) (hok : okInd us)
    {it : VInductType} {c : VInductCtor}
    (hts : decl.types = [it]) (hidxs : it.indices = []) (hcs : it.ctors = [c])
    (hnoRec : decl.isRec = false) (hle : decl.largeElim = true)
    {ps : List H.Val} (hps : TeleRel H M (fun i => us.getD i 0) [] [] decl.params ps ps)
    {s : H.Val} (hs : H.mem s (H.car (indFamilyX H M decl 0 us ps.reverse []))) :
    let v := fun i => us.getD i 0
    let psCanon := canonTele H M v [] decl.params ps
    ∃ (nrRev : List H.Val),
      ValidNR H M decl v psCanon.reverse c nrRev ∧
      nrRev.length = c.fields.length ∧
      TeleRel H M v psCanon.reverse psCanon.reverse c.fields nrRev.reverse nrRev.reverse ∧
      TeleRel H M v ps.reverse ps.reverse c.fields nrRev.reverse nrRev.reverse ∧
      (if decl.level.eval v = 0 then
        s = H.empty ∧
        ∃ (pn : PropNode H M decl v psCanon.reverse 0 []),
          (∀ pn' : PropNode H M decl v psCanon.reverse 0 [], pn' = pn) ∧
          ∀ (mns : List H.Val),
            recPropNode H M decl v psCanon.reverse mns pn =
              foldApps H (mns.getD 0 H.empty) nrRev.reverse
      else
        ∃ (hval : ValidNode H M decl v psCanon.reverse s 0 []),
          s = H.pair (H.pair (H.pair (H.natVal 0) (H.natVal 0)) (encodeList H nrRev)) H.empty ∧
          ∀ (mns : List H.Val),
            recValidNode H M decl v psCanon.reverse mns s hval.acc =
              foldApps H (mns.getD 0 H.empty) nrRev.reverse) := by
  intro v psCanon
  have hd0 : 0 < decl.types.length := by rw [hts]; exact Nat.zero_lt_one
  have hit0 : decl.types[0]'hd0 = it := by simp [hts]
  have hci0 : 0 < (decl.types[0]'hd0).ctors.length := by rw [hit0, hcs]; exact Nat.zero_lt_one
  have hc0 : (decl.types[0]'hd0).ctors[0]'hci0 = c := by simp [hts, hcs]
  obtain ⟨hNoOcc, hRecNil⟩ := nonRec_fields_noOcc hnoRec (by rw [hts]; exact List.mem_cons_self)
    (by rw [hcs]; exact List.mem_cons_self)
  have hPwf := (hwfb.ok_valid us hlen hok).2.1
  have hpsCanonRel : TeleRel H M v [] [] decl.params ps psCanon :=
    teleRel_canonTele (fun i hi ys1 ys2 hys => (hPwf.sound hcl hM i hi .nil hys).1) hps
  have hpsCanonSelf : TeleRel H M v [] [] decl.params psCanon psCanon := hpsCanonRel.symm.refl_left
  have hpsCanIdemp : psCanon = canonTele H M v [] decl.params psCanon :=
    canonTele_eq_of_teleRel hpsCanonRel
  have hM_ind := envModel_addIndTypes_final hcl huses hM hwfb
  have hcl1 : (decl.addIndTypes env).Closed :=
    VInductDecl.closed_addIndTypes hcl hwfb.wf.synth_closed
  have hctorsWfb := (hwfb.ok_valid us hlen hok).2.2.2 it (by rw [hts]; exact List.mem_cons_self)
    c (by rw [hcs]; exact List.mem_cons_self)
  have hCtorTele := vCtorFieldsWFB_to_tele hctorsWfb.1
  have hParamsNo := decl_params_hasIndOcc_false huses hwfb.wf
  have hmi0 : decl.minorIdxOf 0 0 = 0 := by simp [VInductDecl.minorIdxOf]
  -- Helper: `unpackFields` on non-recursive `c` is literally `nrRev.reverse`!
  have hUnpackEq : ∀ (nrRev : List H.Val) (childFn : ∀ t,
    t < (decl.recFieldsOf c).length → List H.Val → H.Val),
      nrRev.length = c.fields.length →
      unpackFields H M decl v psCanon.reverse c nrRev childFn = nrRev.reverse := by
    intro nrRev childFn hnrL
    apply List.ext_getElem (by simp [unpackFields, hnrL])
    intro k hk1 hk2
    have hkF : k < c.fields.length := by simp [unpackFields] at hk1; exact hk1
    simp only [unpackFields, List.getElem_map, List.getElem_range]
    have hgetF : c.fields.getD k (.sort .zero) = c.fields[k] := by
      rw [List.getD, List.getElem?_eq_getElem hkF, Option.getD_some]
    rw [hgetF, hNoOcc _ (List.getElem_mem hkF)]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hkRev : c.fields.length - 1 - k < nrRev.length := by omega
    rw [List.getD, List.getElem?_eq_getElem hkRev, Option.getD_some, List.getElem_reverse]
    congr 1; omega
  -- Helper: from `ValidNR`, derive both `TeleRel`s (under `psCanon.reverse` and `ps.reverse`):
  have hNRtoTele : ∀ (nrRev : List H.Val), ValidNR H M decl v psCanon.reverse c nrRev →
      nrRev.length = c.fields.length ∧
      TeleRel H M v psCanon.reverse psCanon.reverse c.fields nrRev.reverse nrRev.reverse ∧
      TeleRel H M v ps.reverse ps.reverse c.fields nrRev.reverse nrRev.reverse := by
    intro nrRev hnr
    have hnrL : nrRev.length = c.fields.length := hnr.1
    have hUnp := unpackFields_sound hcl huses hM hsub hwfb hlen hok hd0 hci0
      hpsCanonSelf hpsCanIdemp (by rw [hc0]; exact hnr) (fun _ _ _ => H.empty)
      (fun t ht => by rw [hc0, hRecNil] at ht; cases ht)
    dsimp only at hUnp
    rw [hc0, hUnpackEq nrRev _ hnrL] at hUnp
    have hTcan : TeleRel H M v psCanon.reverse psCanon.reverse c.fields nrRev.reverse
      nrRev.reverse :=
      teleRel_congr_M (fun e he ρ => evalExpr_addIndTypesInterp_noOcc v ρ (hNoOcc e he)) hUnp.1
    -- Transfer `hTcan` from `psCanon.reverse` to `ps.reverse` via `hCtorTele.sound`:
    have hctxP : CtxRel H (addIndTypesInterp H M decl (indFamilyX H M decl)) v
        decl.params.reverse ps.reverse psCanon.reverse := by
      have h0 := (teleRel_congr_M (M1 := M) (M2 := addIndTypesInterp H M decl (indFamilyX H M decl))
        (fun e he ρ => (evalExpr_addIndTypesInterp_noOcc v ρ (hParamsNo e he)).symm)
          hpsCanonRel).toCtxRel .nil
      simpa [List.append_nil] using h0
    have hTps : TeleRel H M v ps.reverse ps.reverse c.fields nrRev.reverse nrRev.reverse := by
      have htr : ∀ (m : Nat) (hm : m ≤ c.fields.length),
          TeleRel H M v ps.reverse psCanon.reverse (c.fields.take m)
            (nrRev.reverse.take m) (nrRev.reverse.take m) := by
        intro m hm
        induction m with
        | zero => simp [TeleRel.nil]
        | succ m' ihm =>
          have hm' : m' < c.fields.length := hm
          have hpr := ihm (Nat.le_of_lt hm')
          have hprInd : TeleRel H (addIndTypesInterp H M decl (indFamilyX H M decl)) v
              ps.reverse psCanon.reverse (c.fields.take m') (nrRev.reverse.take m')
                (nrRev.reverse.take m') :=
            teleRel_congr_M (fun e he ρ =>
              (evalExpr_addIndTypesInterp_noOcc v ρ (hNoOcc e (List.mem_of_mem_take he))).symm) hpr
          have hD := hCtorTele.sound hcl1 hM_ind m' hm' hctxP hprInd
          rw [evalExpr_addIndTypesInterp_noOcc v _ (hNoOcc _ (List.getElem_mem hm')),
            evalExpr_addIndTypesInterp_noOcc v _ (hNoOcc _ (List.getElem_mem hm'))] at hD
          have hmr : m' < nrRev.reverse.length := by rw [List.length_reverse, hnrL]; omega
          have hck := (teleRel_getElem_sEq hTcan m' hm').2
          rw [List.getD, List.getElem?_eq_getElem hmr, Option.getD_some] at hck
          rw [List.take_succ_eq_append_getElem hm', List.take_succ_eq_append_getElem hmr]
          exact hpr.append (.cons hD.1 hD.2 (by rw [hD.1]; exact hck) .nil)
      have hfull := htr c.fields.length (Nat.le_refl _)
      have htk : nrRev.reverse.take c.fields.length = nrRev.reverse :=
        List.take_of_length_le (by rw [List.length_reverse, hnrL]; exact Nat.le_refl _)
      rw [List.take_length, htk] at hfull
      exact hfull.refl_left
    exact ⟨hnrL, hTcan, hTps⟩
  -- Split on `decl.level.eval v = 0`:
  by_cases hlev0 : decl.level.eval v = 0
  · dsimp only [indFamilyX] at hs
    have hgetD : decl.types.getD 0 ⟨.anonymous, [], []⟩ = it := by simp [hts]
    rw [ite_eq_left hlev0, List.reverse_reverse, hgetD, hidxs, List.reverse_nil] at hs
    have hcanNil : canonTele H M v ps.reverse [] [] = [] := rfl
    rw [hcanNil] at hs
    by_cases hne : Nonempty (PropNode H M decl v psCanon.reverse 0 [])
    · rw [propOfPred_pos H hne, SemHierarchy.propTrue, SemHierarchy.sDisc, H.car_mkSetoid,
        H.mem_singleton] at hs
      let pn0 := Classical.choice hne
      obtain ⟨ci', hd', hci', nrRev, hnr, _⟩ := pn0.inv
      have hci0' : ci' = 0 := by
        rw [hit0, hcs] at hci'; simp at hci'; omega
      subst hci0'
      rw [hc0] at hnr
      obtain ⟨hnrL, hTcan, hTps⟩ := hNRtoTele nrRev hnr
      have hCIdxsEmpty : c.indices = [] := by
        cases hcI : c.indices with
        | nil => rfl
        | cons _ _ =>
          have h0 := hctorsWfb.2
          rw [hidxs, hcI] at h0
          cases h0
      have heqI : canonTele H M v psCanon.reverse (decl.types[0]'hd0).indices
          (((decl.types[0]'hd0).ctors[0]'hci0).indices.map (evalExpr H M v (nrRev ++
            psCanon.reverse))) = [] := by
        rw [hc0, hit0, hidxs, hCIdxsEmpty]; rfl
      let pnRaw := PropNode.mk hd0 hci0 nrRev (by rw [hc0]; exact hnr)
        (fun t ht => False.elim (Nat.not_lt_zero t (by rw [hc0, hRecNil] at ht; exact ht)))
      let pn : PropNode H M decl v psCanon.reverse 0 [] :=
        cast (congrArg (PropNode H M decl v psCanon.reverse 0) heqI) pnRaw
      refine ⟨nrRev, hnr, hnrL, hTcan, hTps, ?_⟩
      rw [ite_eq_left hlev0]
      refine ⟨hs, pn, fun pn' => propNode_subsingleton_of_inductWFB hcl huses hM hwfb hlen hok
        hlev0 hle hpsCanonSelf hpsCanIdemp pn' pn, fun mns => ?_⟩
      have hrecEq : ∀ (isC : List H.Val) (heq : isC =
        []) (p : PropNode H M decl v psCanon.reverse 0 isC),
          recPropNode H M decl v psCanon.reverse mns (cast (congrArg (PropNode H M decl v
            psCanon.reverse 0) heq) p) =
          recPropNode H M decl v psCanon.reverse mns p := by
        rintro _ rfl _; rfl
      rw [hrecEq _ heqI pnRaw]
      dsimp only [pnRaw, recPropNode]
      have huf : unpackFields H M decl v psCanon.reverse ((decl.types[0]'hd0).ctors[0]'hci0) nrRev
          (fun _ _ _ => H.empty) = nrRev.reverse := by
        rw [hc0]; exact hUnpackEq nrRev _ hnrL
      have hrf : decl.recFieldsOf ((decl.types[0]'hd0).ctors[0]'hci0) = [] := by
        rw [hc0]; exact hRecNil
      have hml : ∀ {α β : Type _} (f : Nat → α → β) (l : List α), l = [] → l.mapIdx f = [] := by
        rintro _ _ _ _ rfl; rfl
      rw [hmi0, huf, hml _ _ hrf, List.append_nil]
    · rw [propOfPred_neg H hne, SemHierarchy.propFalse, SemHierarchy.sDisc, H.car_mkSetoid] at hs
      exact False.elim (H.not_mem_empty _ hs)
  · dsimp only [indFamilyX] at hs
    have hgetD : decl.types.getD 0 ⟨.anonymous, [], []⟩ = it := by simp [hts]
    rw [ite_eq_right hlev0, List.reverse_reverse, hgetD, hidxs, List.reverse_nil,
      SemHierarchy.sDisc, H.car_mkSetoid, H.mem_sep] at hs
    have hval : ValidNode H M decl v psCanon.reverse s 0 [] := hs.2
    have hvalInv : ∀ {w : H.Val} {d' : Nat} {is' : List H.Val},
        ValidNode H M decl v psCanon.reverse w d' is' →
        ∃ (ci' : Nat) (hd' : d' < decl.types.length) (hci' : ci' < decl.types[d'].ctors.length)
          (nrRev : List H.Val) (f : H.Val),
          w = H.pair (H.pair (H.pair (H.natVal d') (H.natVal ci')) (encodeList H nrRev)) f ∧
          ValidNR H M decl v psCanon.reverse decl.types[d'].ctors[ci'] nrRev ∧
          f = H.rawLam (branchSetOfCtor H M decl v psCanon.reverse decl.types[d'].ctors[ci'] nrRev)
            (fun b => H.rawApp f b) := by
      intro w d' is' h
      cases h with
      | @mk _ ci' hd' hci' nrRev f hnr hfEq _ => exact ⟨ci', hd', hci', nrRev, f, rfl, hnr, hfEq⟩
    obtain ⟨ci', hd', hci', nrRev, f, hsEq, hnr, hfEq⟩ := hvalInv hval
    have hci0' : ci' = 0 := by rw [hit0, hcs] at hci'; simp at hci'; omega
    subst hci0'
    rw [hc0] at hnr hfEq
    have hbrEmpty : branchSetOfCtor H M decl v psCanon.reverse c nrRev = H.empty := by
      simp [branchSetOfCtor, hRecNil, listUnion]
    have hfEmpty : f = H.empty := by
      rw [hbrEmpty] at hfEq
      rw [hfEq]
      apply H.ext; intro p
      refine ⟨fun hp => ?_, fun h => False.elim (H.not_mem_empty _ h)⟩
      obtain ⟨b, hb, _, _, _⟩ := H.mem_rawLam.mp hp
      exact False.elim (H.not_mem_empty _ hb)
    subst hfEmpty
    obtain ⟨hnrL, hTcan, hTps⟩ := hNRtoTele nrRev hnr
    refine ⟨nrRev, hnr, hnrL, hTcan, hTps, ?_⟩
    rw [ite_eq_right hlev0]
    refine ⟨hval, hsEq, fun mns => ?_⟩
    have hRecEq : recValidNode H M decl v psCanon.reverse mns s hval.acc =
        recValidNode H M decl v psCanon.reverse mns
          (H.pair (H.pair (H.pair (H.natVal 0) (H.natVal 0)) (encodeList H nrRev)) H.empty)
          (hsEq ▸ hval.acc) := by
      suffices ∀ (w' : H.Val) (h1 : Acc (NodeChild H M decl v psCanon.reverse) w'),
          w' = H.pair (H.pair (H.pair (H.natVal 0) (H.natVal 0)) (encodeList H nrRev)) H.empty →
          recValidNode H M decl v psCanon.reverse mns w' h1 =
            recValidNode H M decl v psCanon.reverse mns
              (H.pair (H.pair (H.pair (H.natVal 0) (H.natVal 0)) (encodeList H nrRev)) H.empty)
              (hsEq ▸ hval.acc) from this s hval.acc hsEq
      rintro _ _ rfl; rfl
    rw [hRecEq, recValidNode_mk_eq hd0 hci0 (by rw [hc0]; exact hnr)]
    dsimp only
    rw [hc0, hmi0, hUnpackEq nrRev _ hnrL, hRecNil]
    simp only [List.mapIdx_nil, List.append_nil]

/-! ## 2. Recursor-Based Structure Projections (`evalExpr_mkStructProjs`) -/

/-- Helper: `e.liftN n 0` lifted again by `m` equals `e.liftN (n + m) 0`. -/
private theorem liftN_liftN_zero (e : VExpr) : ∀ (n m k : Nat),
    (e.liftN n k).liftN m k = e.liftN (n + m) k := by
  induction e with
  | bvar i =>
    intro n m k
    by_cases h : k ≤ i
    · have h2 : k ≤ i + n := by omega
      simp only [VExpr.liftN, h, h2, ↓reduceIte, Nat.add_assoc]
    · simp only [VExpr.liftN, h, ↓reduceIte]
  | sort _ => intros; rfl
  | const _ _ => intros; rfl
  | app f a ihf iha => intro n m k; simp [VExpr.liftN, ihf, iha]
  | lam ty b iht ihb => intro n m k; simp [VExpr.liftN, iht, ihb]
  | forallE ty b iht ihb => intro n m k; simp [VExpr.liftN, iht, ihb]

/-- Helper for `evalExpr_mkStructProjs`: proves the projection motive satisfies `decl.motiveTele`.
-/
private theorem mkStructProjs_motive_tele {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud : VBudget} {env : VEnv} {M : ConstInterp H} {decl : VInductDecl}
    {okInd : List Nat → Prop} {us : List Nat}
    (hcl : env.Closed) (huses : EnvUsesOnlyDeclared env) (hM : EnvModel H bud env M)
    (hsub : DefEqSubtermOk H bud env M)
    (hwfb : InductWFB InBound bud env decl okInd)
    (hlen : us.length = decl.uvars) (hok : okInd us)
    {it : VInductType} {c : VInductCtor}
    (hts : decl.types = [it]) (hidxs : it.indices = []) (hcs : it.ctors = [c])
    (hnoRec : decl.isRec = false) (hle : decl.largeElim = true)
    {ps : List H.Val} (hps : TeleRel H M (fun i => us.getD i 0) [] [] decl.params ps ps)
    {i : Nat} (hiLt : i < c.fields.length) (hiSort : i < c.fieldSorts.length)
    {motVal : H.Val} {motFn : H.Val → H.Val}
    (hMotVal : motVal = H.rawLam (H.car (indFamilyX H M decl 0 us ps.reverse [])) motFn)
    (hMotBodyOf : ∀ (x : H.Val) (_hx : H.mem x (H.car (indFamilyX H M decl 0 us ps.reverse [])))
      (nrX : List H.Val),
      ValidNR H M decl (fun i => us.getD i 0) (canonTele H M (fun i =>
        us.getD i 0) [] decl.params ps).reverse c nrX →
      (if decl.level.eval (fun i => us.getD i 0) = 0 then True
       else x = H.pair (H.pair (H.pair (H.natVal 0) (H.natVal 0)) (encodeList H nrX)) H.empty) →
      motFn x = evalExpr H M (fun i =>
        us.getD i 0) ((nrX.reverse.take i).reverse ++ ps.reverse) c.fields[i])
    (hBu : InBound (c.fieldSorts[i].eval (fun j => us.getD j 0))) :
    let us_rec : List Nat := c.fieldSorts[i].eval (fun j => us.getD j 0) :: us
    let M_ctors := addCtorsInterp H M (addIndTypesInterp H M decl (indFamilyX H M decl)) decl
    TeleRel H M_ctors (fun j => us_rec.getD j 0) ps.reverse ps.reverse decl.motiveTele
      [motVal] [motVal] := by
  let v := fun i => us.getD i 0
  let M_ind := addIndTypesInterp H M decl (indFamilyX H M decl)
  let M_ctors := addCtorsInterp H M M_ind decl
  let psCanon := canonTele H M v [] decl.params ps
  have hd0 : 0 < decl.types.length := by rw [hts]; exact Nat.zero_lt_one
  have hit0 : decl.types[0]'hd0 = it := by simp [hts]
  have hci0 : 0 < (decl.types[0]'hd0).ctors.length := by rw [hit0, hcs]; exact Nat.zero_lt_one
  have hc0 : (decl.types[0]'hd0).ctors[0]'hci0 = c := by simp [hts, hcs]
  obtain ⟨hNoOcc, hRecNil⟩ := nonRec_fields_noOcc hnoRec (by rw [hts]; exact List.mem_cons_self)
    (by rw [hcs]; exact List.mem_cons_self)
  have hF_meta := decl_ctorFields_levelWF_and_indOnly huses hwfb.wf hd0 hci0
  rw [hc0] at hF_meta
  have hctorsWfb := (hwfb.ok_valid us hlen hok).2.2.2 it (by rw [hts]; exact List.mem_cons_self)
    c (by rw [hcs]; exact List.mem_cons_self)
  have hCtorTele := vCtorFieldsWFB_to_tele hctorsWfb.1
  have hcl1 : (decl.addIndTypes env).Closed :=
    VInductDecl.closed_addIndTypes hcl hwfb.wf.synth_closed
  have hMind : EnvModel H (addIndTypesBudget bud decl okInd) (decl.addIndTypes env) M_ind :=
    envModel_addIndTypes_final hcl huses hM hwfb
  have hParamsNo := decl_params_hasIndOcc_false huses hwfb.wf
  have hPwf := (hwfb.ok_valid us hlen hok).2.1
  have hpsCanonRel : TeleRel H M v [] [] decl.params ps psCanon :=
    teleRel_canonTele (fun i hi ys1 ys2 hys => (hPwf.sound hcl hM i hi .nil hys).1) hps
  have hpsCanonSelf : TeleRel H M v [] [] decl.params psCanon psCanon := hpsCanonRel.symm.refl_left
  have hpsCanIdemp : psCanon = canonTele H M v [] decl.params psCanon :=
    canonTele_eq_of_teleRel hpsCanonRel
  let u_i := c.fieldSorts[i].eval v
  let us_rec : List Nat := u_i :: us
  let v_rec : Nat → Nat := fun j => us_rec.getD j 0
  have hRecLen : us_rec.length = decl.recUvars := by
    simp [us_rec, VInductDecl.recUvars, hle, hlen]
  have hUsInd : usIndOfRec decl us_rec = us := by
    simp [usIndOfRec, hle, us_rec]
  have hElimU : elimUnivOfRec decl us_rec = u_i := by
    simp [elimUnivOfRec, hle, us_rec]
  have hIndS : H.IsSetoid (indFamilyX H M decl 0 us ps.reverse []) := by
    have h0 := (indFamilyX_eq_and_isSetoid hcl huses hM hwfb hlen hok hd0 hps
      (by rw [hit0, hidxs]; exact .nil)).2
    rwa [List.reverse_nil] at h0
  obtain ⟨_, _, hFieldWFB⟩ := vCtorFieldsWFB_getElem hctorsWfb.1 i hiLt
  have hMT : decl.motiveTele = [decl.motiveBase it] := by
    simp [VInductDecl.motiveTele, hts, VExpr.liftN_zero]
  rw [hMT]
  have hBelimRec : InBound (elimUnivOfRec decl us_rec) := by rw [hElimU]; exact hBu
  have hEvalM := evalExpr_motiveBase (M := M) huses hwfb.wf hRecLen hBelimRec hd0 ps.reverse
  dsimp only at hEvalM
  rw [hit0, hidxs, hUsInd, curriedPi] at hEvalM
  have hIndAppM : evalExpr H M_ind v ps.reverse
      (VExpr.apps (.const it.name decl.indLvls) (VExpr.bvars decl.numParams 0 ++ VExpr.bvars 0 0)) =
      indFamilyX H M decl 0 us ps.reverse [] := by
    rw [evalExpr_apps_foldApps, List.map_append, VExpr.bvars, List.map_nil, List.append_nil,
      evalExpr_const_indLvls H M_ind decl hlen]
    have hHead : M_ind.val it.name us =
        curriedLam H M v [] (decl.params ++ []) fun fullRev =>
          indFamilyX H M decl 0 us (fullRev.drop 0) (fullRev.take 0) := by
      have hf0 := findIndIdx_getElem hwfb.wf hd0
      rw [hit0] at hf0
      dsimp only [M_ind, addIndTypesInterp]
      rw [hf0]; dsimp only
      rw [List.getElem?_eq_getElem hd0, hit0]; dsimp only
      rw [hidxs]; rfl
    have hbP : (VExpr.bvars decl.numParams 0).map (evalExpr H M_ind v ps.reverse) = ps := by
      rw [evalExpr_bvars H M_ind v _ _ _
        (by rw [List.length_reverse, hps.length_left]; simp [VInductDecl.numParams]),
        List.drop_zero, List.take_of_length_le
          (by rw [List.length_reverse, hps.length_left]; exact Nat.le_refl _),
        List.reverse_reverse]
    rw [hHead, hbP, List.append_nil, foldApps_curriedLam H M v hps, List.append_nil,
      List.drop_zero, List.take_zero]
  have hUeq : H.USetoid (elimUnivOfRec decl us_rec) hBelimRec = H.USetoid u_i hBu := by
    congr 1
  have hBaseEq : evalExpr H M_ctors v_rec ps.reverse (decl.motiveBase it) =
      H.sPi (indFamilyX H M decl 0 us ps.reverse []) fun _ => H.USetoid u_i hBu := by
    rw [hEvalM, List.length_nil]
    exact H.sPi_congr hIndAppM fun _ _ => hUeq
  have hR : H.IsRespFam (indFamilyX H M decl 0 us ps.reverse []) (fun _ => H.USetoid u_i hBu) :=
    ⟨hIndS, fun _ _ => H.isSetoid_USetoid u_i hBu, fun _ _ _ => rfl⟩
  refine .cons rfl (by rw [hBaseEq]; exact H.isSetoid_sPi_of_resp hR) ?_ .nil
  rw [hBaseEq, hMotVal]
  apply H.sLam_sEq_sPi hR
  intro x1 x2 hx12
  have hx1 := hIndS.sEq_mem_left hx12
  have hx2 := hIndS.sEq_mem_right hx12
  obtain ⟨nr1, hnr1, hnr1L, hTcan1, hTps1, hSpec1⟩ :=
    struct_elem_unpack hcl huses hM hsub hwfb hlen hok hts hidxs hcs hnoRec hle hps hx1
  obtain ⟨nr2, hnr2, hnr2L, hTcan2, hTps2, hSpec2⟩ :=
    struct_elem_unpack hcl huses hM hsub hwfb hlen hok hts hidxs hcs hnoRec hle hps hx2
  have hSameNR : nr1 = nr2 := by
    by_cases hlev0 : decl.level.eval v = 0
    · rw [ite_eq_left hlev0] at hSpec1 hSpec2
      obtain ⟨_, pn1, huniq1, _⟩ := hSpec1
      obtain ⟨_, pn2, _, _⟩ := hSpec2
      -- Wait: `pn1` and `pn2` are equal, so their `nrRev` fields are equal!
      -- Even simpler: prove `nr1 = nr2` via `PropNode.subsingleton` directly on `PropNode.mk ...
      -- nr1` and `PropNode.mk ... nr2`!
      have hCIdxsEmpty : c.indices = [] := by
        cases hcI : c.indices with
        | nil => rfl
        | cons _ _ => have h0 := hctorsWfb.2; rw [hidxs, hcI] at h0; cases h0
      let hpn1 := PropNode.mk hd0 hci0 nr1 (by rw [hc0]; exact hnr1)
        (fun t ht => False.elim (Nat.not_lt_zero t (by rw [hc0, hRecNil] at ht; exact ht)))
      let hpn2 := PropNode.mk hd0 hci0 nr2 (by rw [hc0]; exact hnr2)
        (fun t ht => False.elim (Nat.not_lt_zero t (by rw [hc0, hRecNil] at ht; exact ht)))
      have heqI1 : canonTele H M v psCanon.reverse (decl.types[0]'hd0).indices
          (((decl.types[0]'hd0).ctors[0]'hci0).indices.map (evalExpr H M v (nr1 ++
            psCanon.reverse))) = [] := by
        rw [hc0, hit0, hidxs, hCIdxsEmpty]; rfl
      have heqI2 : canonTele H M v psCanon.reverse (decl.types[0]'hd0).indices
          (((decl.types[0]'hd0).ctors[0]'hci0).indices.map (evalExpr H M v (nr2 ++
            psCanon.reverse))) = [] := by
        rw [hc0, hit0, hidxs, hCIdxsEmpty]; rfl
      have hsubPn := propNode_subsingleton_of_inductWFB hcl huses hM hwfb hlen hok hlev0 hle
        hpsCanonSelf hpsCanIdemp
        (cast (congrArg (PropNode H M decl v psCanon.reverse 0) heqI1) hpn1)
        (cast (congrArg (PropNode H M decl v psCanon.reverse 0) heqI2) hpn2)
      have hExt : ∀ {is1 is2 : List H.Val} (e1 : is1 = []) (e2 : is2 = [])
          (p1 : PropNode H M decl v psCanon.reverse 0 is1)
          (p2 : PropNode H M decl v psCanon.reverse 0 is2),
          cast (congrArg (PropNode H M decl v psCanon.reverse 0) e1) p1 =
          cast (congrArg (PropNode H M decl v psCanon.reverse 0) e2) p2 →
          PropNode.rec (motive := fun _ _ _ => List H.Val) (fun _ _ nr _ _ _ => nr) p1 =
          PropNode.rec (motive := fun _ _ _ => List H.Val) (fun _ _ nr _ _ _ => nr) p2 := by
        rintro _ _ rfl rfl p1 p2 h; cases h; rfl
      exact hExt heqI1 heqI2 hpn1 hpn2 hsubPn
    · rw [ite_eq_right hlev0] at hSpec1 hSpec2
      have hxEq : x1 = x2 := by
        dsimp only [indFamilyX] at hx12
        rw [ite_eq_right hlev0, H.sEq_sDisc] at hx12; exact hx12.2
      have hpairEq : H.pair (H.pair (H.pair (H.natVal 0) (H.natVal 0)) (encodeList H nr1)) H.empty =
          H.pair (H.pair (H.pair (H.natVal 0) (H.natVal 0)) (encodeList H nr2)) H.empty :=
        hSpec1.2.1.symm.trans (hxEq.trans hSpec2.2.1)
      have hencEq := (H.pair_inj (H.pair_inj hpairEq).1).2
      exact encodeList_inj hencEq
  subst hSameNR
  have hStr1 : if decl.level.eval v = 0 then True
      else x1 = H.pair (H.pair (H.pair (H.natVal 0) (H.natVal 0)) (encodeList H nr1)) H.empty := by
    by_cases hlev0 : decl.level.eval v = 0
    · rw [ite_eq_left hlev0]; trivial
    · rw [ite_eq_right hlev0]; rw [ite_eq_right hlev0] at hSpec1; exact hSpec1.2.1
  have hStr2 : if decl.level.eval v = 0 then True
      else x2 = H.pair (H.pair (H.pair (H.natVal 0) (H.natVal 0)) (encodeList H nr1)) H.empty := by
    by_cases hlev0 : decl.level.eval v = 0
    · rw [ite_eq_left hlev0]; trivial
    · rw [ite_eq_right hlev0]; rw [ite_eq_right hlev0] at hSpec2; exact hSpec2.2.1
  rw [hMotBodyOf x1 hx1 nr1 hnr1 hStr1, hMotBodyOf x2 hx2 nr1 hnr1 hStr2, H.sEq_USetoid]
  refine ⟨?_, rfl⟩
  have hctxP : CtxRel H M_ind v decl.params.reverse ps.reverse ps.reverse := by
    have h0 := (teleRel_congr_M (M1 := M) (M2 := M_ind) (fun e he ρ =>
      (evalExpr_addIndTypesInterp_noOcc v ρ (hParamsNo e he)).symm) hps).toCtxRel .nil
    simpa [List.append_nil] using h0
  have hctxF : CtxRel H M_ind v ((c.fields.take i).reverse ++ decl.params.reverse)
      ((nr1.reverse.take i).reverse ++ ps.reverse) ((nr1.reverse.take i).reverse ++ ps.reverse) :=
        by
    have h1 : TeleRel H M_ind v ps.reverse ps.reverse (c.fields.take i)
        (nr1.reverse.take i) (nr1.reverse.take i) :=
      teleRel_congr_M (fun e he ρ =>
        (evalExpr_addIndTypesInterp_noOcc v ρ (hNoOcc e (List.mem_of_mem_take he))).symm)
        (teleRel_take (n := i) hTps1)
    exact h1.toCtxRel hctxP
  have hsd := hFieldWFB.sound hcl1 hMind hctxF
  have hseq := hsd.2.2
  rw [evalExpr_sort_inBound H M_ind _ _ _ hBu, H.sEq_USetoid,
    evalExpr_addIndTypesInterp_noOcc v _ (hNoOcc _ (List.getElem_mem hiLt))] at hseq
  exact hseq.1

/-- Helper for `evalExpr_mkStructProjs`: proves the projection minor satisfies `decl.minorTele`. -/
private theorem mkStructProjs_minor_tele {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud : VBudget} {env : VEnv} {M : ConstInterp H} {decl : VInductDecl}
    {okInd : List Nat → Prop} {us : List Nat}
    (hcl : env.Closed) (huses : EnvUsesOnlyDeclared env) (hM : EnvModel H bud env M)
    (hsub : DefEqSubtermOk H bud env M)
    (hwfb : InductWFB InBound bud env decl okInd)
    (hlen : us.length = decl.uvars) (hok : okInd us)
    {it : VInductType} {c : VInductCtor}
    (hts : decl.types = [it]) (hidxs : it.indices = []) (hcs : it.ctors = [c])
    (hnoRec : decl.isRec = false) (hle : decl.largeElim = true)
    {ps : List H.Val} (hps : TeleRel H M (fun i => us.getD i 0) [] [] decl.params ps ps)
    {i : Nat} (hiLt : i < c.fields.length) (hiSort : i < c.fieldSorts.length)
    {motVal : H.Val} {motFn : H.Val → H.Val}
    (hMotVal : motVal = H.rawLam (H.car (indFamilyX H M decl 0 us ps.reverse [])) motFn)
    (hMotBodyOf : ∀ (x : H.Val) (_hx : H.mem x (H.car (indFamilyX H M decl 0 us ps.reverse [])))
      (nrX : List H.Val),
      ValidNR H M decl (fun i => us.getD i 0) (canonTele H M (fun i =>
        us.getD i 0) [] decl.params ps).reverse c nrX →
      (if decl.level.eval (fun i => us.getD i 0) = 0 then True
       else x = H.pair (H.pair (H.pair (H.natVal 0) (H.natVal 0)) (encodeList H nrX)) H.empty) →
      motFn x = evalExpr H M (fun i =>
        us.getD i 0) ((nrX.reverse.take i).reverse ++ ps.reverse) c.fields[i])
    {minVal : H.Val}
    (hEvalMinor : minVal = curriedLam H M (fun j => us.getD j 0) ps.reverse c.fields fun fullRev =>
      fullRev.getD (c.fields.length - 1 - i) H.empty) :
    let us_rec : List Nat := c.fieldSorts[i].eval (fun j => us.getD j 0) :: us
    let M_ctors := addCtorsInterp H M (addIndTypesInterp H M decl (indFamilyX H M decl)) decl
    TeleRel H M_ctors (fun j => us_rec.getD j 0) ([motVal].reverse ++ ps.reverse)
      ([motVal].reverse ++ ps.reverse) decl.minorTele [minVal] [minVal] := by
  let v := fun i => us.getD i 0
  let M_ind := addIndTypesInterp H M decl (indFamilyX H M decl)
  let M_ctors := addCtorsInterp H M M_ind decl
  let psCanon := canonTele H M v [] decl.params ps
  have hd0 : 0 < decl.types.length := by rw [hts]; exact Nat.zero_lt_one
  have hit0 : decl.types[0]'hd0 = it := by simp [hts]
  have hci0 : 0 < (decl.types[0]'hd0).ctors.length := by rw [hit0, hcs]; exact Nat.zero_lt_one
  have hc0 : (decl.types[0]'hd0).ctors[0]'hci0 = c := by simp [hts, hcs]
  obtain ⟨hNoOcc, hRecNil⟩ := nonRec_fields_noOcc hnoRec (by rw [hts]; exact List.mem_cons_self)
    (by rw [hcs]; exact List.mem_cons_self)
  have hF_meta := decl_ctorFields_levelWF_and_indOnly huses hwfb.wf hd0 hci0
  rw [hc0] at hF_meta
  have hctorsWfb := (hwfb.ok_valid us hlen hok).2.2.2 it (by rw [hts]; exact List.mem_cons_self)
    c (by rw [hcs]; exact List.mem_cons_self)
  have hCtorTele := vCtorFieldsWFB_to_tele hctorsWfb.1
  have hcl1 : (decl.addIndTypes env).Closed :=
    VInductDecl.closed_addIndTypes hcl hwfb.wf.synth_closed
  have hMind : EnvModel H (addIndTypesBudget bud decl okInd) (decl.addIndTypes env) M_ind :=
    envModel_addIndTypes_final hcl huses hM hwfb
  have hParamsNo := decl_params_hasIndOcc_false huses hwfb.wf
  have hPwf := (hwfb.ok_valid us hlen hok).2.1
  have hpsCanonRel : TeleRel H M v [] [] decl.params ps psCanon :=
    teleRel_canonTele (fun i hi ys1 ys2 hys => (hPwf.sound hcl hM i hi .nil hys).1) hps
  have hpsCanonSelf : TeleRel H M v [] [] decl.params psCanon psCanon := hpsCanonRel.symm.refl_left
  have hpsCanIdemp : psCanon = canonTele H M v [] decl.params psCanon :=
    canonTele_eq_of_teleRel hpsCanonRel
  let u_i := c.fieldSorts[i].eval v
  let us_rec : List Nat := u_i :: us
  let v_rec : Nat → Nat := fun j => us_rec.getD j 0
  have hRecLen : us_rec.length = decl.recUvars := by
    simp [us_rec, VInductDecl.recUvars, hle, hlen]
  have hUsInd : usIndOfRec decl us_rec = us := by
    simp [usIndOfRec, hle, us_rec]
  have hElimU : elimUnivOfRec decl us_rec = u_i := by
    simp [elimUnivOfRec, hle, us_rec]
  have hAllC : decl.allCtors = [(0, c)] := by
    simp [VInductDecl.allCtors, VInductDecl.allCtors.go, hts, hcs]
  have hMT : decl.minorTele = [decl.minorBase 0 c] := by
    simp [VInductDecl.minorTele, hAllC, VExpr.liftN_zero]
  rw [hMT]
  -- Evaluate `decl.minorBase 0 c` at `evalExpr motiveExpr :: ps.reverse`:
  have hBaseEq : evalExpr H M_ctors v_rec (motVal :: ps.reverse)
      (decl.minorBase 0 c) =
      curriedPi H M v ps.reverse c.fields fun fullRev =>
        H.rawApp (motVal)
          (if decl.level.eval v = 0 then H.empty
           else packNode H M decl v psCanon.reverse 0 0 c (fullRev.take c.fields.length).reverse) :=
             by
    unfold VInductDecl.minorBase
    dsimp only
    rw [hRecNil, List.mapIdx_nil, List.append_nil, evalExpr_foralls]
    have hInd : ∀ (m : Nat) (k : Nat), k ≤ c.fields.length → m = c.fields.length - k →
        ∀ (ysRev : List H.Val), ysRev.length = k →
          TeleRel H M v ps.reverse ps.reverse (c.fields.take k) ysRev.reverse ysRev.reverse →
          curriedPi H M_ctors v_rec (ysRev ++ (motVal :: ps.reverse))
            ((c.fields.mapIdx fun j fj => (decl.shiftRec fj).liftN decl.types.length j).drop k)
            (fun ρ' => evalExpr H M_ctors v_rec ρ'
              (VExpr.apps (.bvar (0 + c.fields.length + (decl.types.length - 1 - 0)))
                (c.indices.map (fun idx =>
                  ((decl.shiftRec idx).liftN decl.types.length c.fields.length).liftN 0 0) ++
                  [VExpr.apps (.const c.name decl.indLvlsInRec)
                    (VExpr.bvars decl.numParams (0 + c.fields.length + decl.types.length) ++
                      VExpr.bvars c.fields.length 0)]))) =
          curriedPi H M v (ysRev ++ ps.reverse) (c.fields.drop k) fun fullRev =>
            H.rawApp (motVal)
              (if decl.level.eval v = 0 then H.empty
               else packNode H M decl v psCanon.reverse 0 0 c (fullRev.take
                 c.fields.length).reverse) := by
      intro m
      induction m with
      | zero =>
        intro k hkLe hm ysRev hky hysT
        have hkEq : k = c.fields.length := by omega
        subst hkEq
        rw [List.drop_of_length_le (by simp), List.drop_of_length_le (Nat.le_refl _),
          curriedPi, curriedPi]
        have hCIdxsEmpty : c.indices = [] := by
          cases hcI : c.indices with
          | nil => rfl
          | cons _ _ => have h0 := hctorsWfb.2; rw [hidxs, hcI] at h0; cases h0
        rw [hCIdxsEmpty, List.map_nil, List.nil_append, evalExpr_apps_foldApps,
          List.map_singleton, foldApps_cons, foldApps_nil]
        have hMotVar : evalExpr H M_ctors v_rec (ysRev ++ (motVal :: ps.reverse))
            (.bvar (0 + c.fields.length + (decl.types.length - 1 - 0))) =
            motVal := by
          simp only [evalExpr, hts, List.length_singleton]
          have hidx : 0 + c.fields.length + (1 - 1 - 0) = ysRev.length := by omega
          rw [hidx, List.getD, List.getElem?_append_right (Nat.le_refl _),
            Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
        have hCtorVal : evalExpr H M_ctors v_rec (ysRev ++ (motVal :: ps.reverse))
            (VExpr.apps (.const c.name decl.indLvlsInRec)
              (VExpr.bvars decl.numParams (0 + c.fields.length + decl.types.length) ++
                VExpr.bvars c.fields.length 0)) =
            (if decl.level.eval v = 0 then H.empty
             else packNode H M decl v psCanon.reverse 0 0 c ysRev.reverse) := by
          rw [evalExpr_apps_foldApps, List.map_append, evalExpr_const_indLvlsInRec hRecLen, hUsInd]
          have htot : (ysRev ++ (motVal :: ps.reverse)).length =
              c.fields.length + 1 + decl.numParams := by
            simp [hky, hps.length_left, VInductDecl.numParams]; omega
          have hP : (VExpr.bvars decl.numParams (0 + c.fields.length + decl.types.length)).map
              (evalExpr H M_ctors v_rec (ysRev ++ (motVal :: ps.reverse))) = ps := by
            rw [evalExpr_bvars H M_ctors v_rec _ _ _ (by rw [hts, List.length_singleton]; omega)]
            have hst : ysRev ++ (motVal :: ps.reverse) =
                (ysRev ++ [motVal]) ++ ps.reverse := by simp
            rw [hst, hts, List.length_singleton,
              List.drop_left' (by simp [hky]),
              List.take_of_length_le
                (by rw [List.length_reverse, hps.length_left]; exact Nat.le_refl _),
              List.reverse_reverse]
          have hF : (VExpr.bvars c.fields.length 0).map
              (evalExpr H M_ctors v_rec (ysRev ++ (motVal :: ps.reverse))) = ysRev.reverse := by
            rw [evalExpr_bvars H M_ctors v_rec _ _ _ (by omega), List.drop_zero,
              List.take_left' hky]
          rw [hP, hF]
          have hysInd : TeleRel H M_ind v ps.reverse ps.reverse c.fields ysRev.reverse
            ysRev.reverse := by
            rw [List.take_length] at hysT
            exact teleRel_congr_M (fun e he ρ =>
              (evalExpr_addIndTypesInterp_noOcc v ρ (hNoOcc e he)).symm) hysT
          rw [← addInductInterp_not_rec
            (by have h0 := ctor_not_rec_name hwfb.wf hd0 hci0; rwa [hc0] at h0)]
          have hca := addInductInterp_ctor_apply huses hwfb.wf hd0 hci0 us hps
            (by rw [hc0]; exact hysInd)
          dsimp only at hca
          rwa [hc0] at hca
        rw [hMotVar, hCtorVal, List.take_left' hky]
      | succ m' ihM =>
        intro k hkLe hm ysRev hky hysT
        have hkLt : k < c.fields.length := by omega
        have hshLt : k < (c.fields.mapIdx fun j fj =>
          (decl.shiftRec fj).liftN decl.types.length j).length := by
          simp [hkLt]
        rw [List.drop_eq_getElem_cons hshLt, List.drop_eq_getElem_cons hkLt, curriedPi, curriedPi]
        have hDomEq : evalExpr H M_ctors v_rec (ysRev ++ (motVal :: ps.reverse))
            (c.fields.mapIdx fun j fj => (decl.shiftRec fj).liftN decl.types.length j)[k] =
            evalExpr H M v (ysRev ++ ps.reverse) c.fields[k] := by
          simp only [List.getElem_mapIdx]
          have hst : ysRev ++ (motVal :: ps.reverse) =
              ysRev ++ [motVal] ++ ps.reverse := by simp
          rw [hst]
          have hl := evalExpr_liftN H M_ctors v_rec (decl.shiftRec c.fields[k])
            ysRev [motVal] ps.reverse
          rw [hky, List.length_singleton] at hl
          have hl1 : (decl.shiftRec c.fields[k]).liftN decl.types.length k =
              (decl.shiftRec c.fields[k]).liftN 1 k := by
            congr 1; rw [hts]; rfl
          rw [hl1, hl, evalExpr_shiftRec_eq hRecLen (hF_meta.1 _ (List.getElem_mem hkLt)).1,
            hUsInd, evalExpr_addCtorsInterp_indOnly hwfb.wf v _ (hF_meta.1 _ (List.getElem_mem
              hkLt)).2,
            evalExpr_addIndTypesInterp_noOcc v _ (hNoOcc _ (List.getElem_mem hkLt))]
        have hctxP : CtxRel H M_ind v decl.params.reverse ps.reverse ps.reverse := by
          have h0 := (teleRel_congr_M (M1 := M) (M2 := M_ind) (fun e he ρ =>
            (evalExpr_addIndTypesInterp_noOcc v ρ (hParamsNo e he)).symm) hps).toCtxRel .nil
          simpa [List.append_nil] using h0
        have hysInd : TeleRel H M_ind v ps.reverse ps.reverse (c.fields.take k) ysRev.reverse
          ysRev.reverse :=
          teleRel_congr_M (fun e he ρ =>
            (evalExpr_addIndTypesInterp_noOcc v ρ (hNoOcc e (List.mem_of_mem_take he))).symm) hysT
        have hDomS : H.IsSetoid (evalExpr H M v (ysRev ++ ps.reverse) c.fields[k]) := by
          have hD := (hCtorTele.sound hcl1 hMind k hkLt hctxP hysInd).2
          rwa [List.reverse_reverse,
            evalExpr_addIndTypesInterp_noOcc v _ (hNoOcc _ (List.getElem_mem hkLt))] at hD
        apply H.sPi_congr hDomEq
        intro x hx
        have hx' : H.mem x (H.car (evalExpr H M v (ysRev ++ ps.reverse) c.fields[k])) := hDomEq ▸ hx
        have hysT' : TeleRel H M v ps.reverse ps.reverse (c.fields.take (k + 1))
            (x :: ysRev).reverse (x :: ysRev).reverse := by
          rw [List.take_succ_eq_append_getElem hkLt, List.reverse_cons]
          exact hysT.append (.cons rfl (by rw [List.reverse_reverse]; exact hDomS)
            (by rw [List.reverse_reverse]; exact hDomS.sEq_refl hx') .nil)
        have hnext := ihM (k + 1) (by omega) (by omega) (x :: ysRev) (by simp [hky]) hysT'
        simpa only [List.cons_append] using hnext
    have h0 := hInd c.fields.length 0 (Nat.zero_le _) (by omega) [] rfl .nil
    simp only [List.nil_append, List.drop_zero, List.length_nil] at h0 ⊢
    exact h0
  simp only [List.reverse_singleton, List.singleton_append]
  have hLam := curriedLam_sEq_curriedPi (H := H) (M := M) (v := v) (ρ1 := ps.reverse) (ρ2 :=
    ps.reverse)
    (tele := c.fields)
    (ty := fun fullRev => H.rawApp (motVal)
      (if decl.level.eval v = 0 then H.empty
       else packNode H M decl v psCanon.reverse 0 0 c (fullRev.take c.fields.length).reverse))
    (body1 := fun fullRev => fullRev.getD (c.fields.length - 1 - i) H.empty)
    (body2 := fun fullRev => fullRev.getD (c.fields.length - 1 - i) H.empty)
    (fun ys1 ys2 hys => by
      have hlen1 : ys1.length = c.fields.length := hys.length_left
      have hlen2 : ys2.length = c.fields.length := hys.length_right
      rw [List.take_left' (by rw [List.length_reverse, hlen1]),
        List.take_left' (by rw [List.length_reverse, hlen2]),
        List.reverse_reverse, List.reverse_reverse]
      have hysInd : TeleRel H M_ind v ps.reverse ps.reverse c.fields ys1 ys2 :=
        teleRel_congr_M (fun e he ρ =>
          (evalExpr_addIndTypesInterp_noOcc v ρ (hNoOcc e he)).symm) hys
      have hPackY := ctor_pack_sound hcl huses hM hsub hwfb hlen hok hd0 hci0 hps
        (by rw [hc0]; exact hysInd)
      dsimp only at hPackY
      rw [hc0, hit0] at hPackY
      let nrY := packNR H M decl v psCanon.reverse c ys1
      have hCIdxsEmpty : c.indices = [] := by
        cases hcI : c.indices with
        | nil => rfl
        | cons _ _ => have h0 := hctorsWfb.2; rw [hidxs, hcI] at h0; cases h0
      -- Evaluate `H.rawApp motive (ctorVal)`:
      have hCtorMem1 : H.mem (if decl.level.eval v = 0 then H.empty
          else packNode H M decl v psCanon.reverse 0 0 c ys1)
          (H.car (indFamilyX H M decl 0 us ps.reverse [])) := by
        have h2 := hPackY.2.2.2.2
        by_cases hlev0 : decl.level.eval v = 0
        · rw [ite_eq_left hlev0] at h2 ⊢
          simp only [hCIdxsEmpty, List.map_nil, List.reverse_nil] at h2
          rw [h2.2, SemHierarchy.propTrue, SemHierarchy.sDisc, H.car_mkSetoid, H.mem_singleton]
        · rw [ite_eq_right hlev0] at h2 ⊢
          simp only [hCIdxsEmpty, List.map_nil, List.reverse_nil] at h2
          exact h2.2.2
      have hCtorEq12 : (if decl.level.eval v = 0 then H.empty
          else packNode H M decl v psCanon.reverse 0 0 c ys1) =
          (if decl.level.eval v = 0 then H.empty
           else packNode H M decl v psCanon.reverse 0 0 c ys2) := by
        by_cases hlev0 : decl.level.eval v = 0
        · rw [ite_eq_left hlev0, ite_eq_left hlev0]
        · rw [ite_eq_right hlev0, ite_eq_right hlev0]
          have h2 := hPackY.2.2.2.2; rw [ite_eq_right hlev0] at h2
          exact h2.1
      rw [← hCtorEq12, hMotVal, H.rawApp_rawLam hCtorMem1]
      have hStrY : if decl.level.eval v = 0 then True
          else (if decl.level.eval v = 0 then H.empty
            else packNode H M decl v psCanon.reverse 0 0 c ys1) =
            H.pair (H.pair (H.pair (H.natVal 0) (H.natVal 0)) (encodeList H nrY)) H.empty := by
        by_cases hlev0 : decl.level.eval v = 0
        · rw [ite_eq_left hlev0]; trivial
        · rw [ite_eq_right hlev0, ite_eq_right hlev0]
          unfold packNode
          dsimp only
          congr 1
          unfold packBranch
          dsimp only
          have hbrEmpty : branchSetOfCtor H M decl v psCanon.reverse c nrY = H.empty := by
            simp [branchSetOfCtor, hRecNil, listUnion]
          rw [show branchSetOfCtor H M decl v psCanon.reverse c (packNR H M decl v psCanon.reverse c
            ys1) = H.empty from hbrEmpty]
          apply H.ext; intro p
          refine ⟨fun hp => ?_, fun h => False.elim (H.not_mem_empty _ h)⟩
          obtain ⟨b, hb, _, _, _⟩ := H.mem_rawLam.mp hp
          exact False.elim (H.not_mem_empty _ hb)
      rw [hMotBodyOf _ hCtorMem1 nrY hPackY.2.1 hStrY]
      -- Show `evalExpr ... ((nrY.reverse.take i).reverse ++ ps.reverse) c.fields[i]` = `evalExpr
      -- ... ((ys1.take i).reverse ++ ps.reverse) c.fields[i]`!
      have hUnpY := unpackFields_teleRel_orig hcl huses hM hsub hwfb hlen hok hd0 hci0 hps
        (by rw [hc0]; exact hysInd.refl_left)
      dsimp only at hUnpY
      rw [hc0] at hUnpY
      have hnrYL : nrY.length = c.fields.length := hPackY.2.1.1
      have hUnpEqY : ∀ (childFn : ∀ t, t < (decl.recFieldsOf c).length → List H.Val → H.Val),
          unpackFields H M decl v psCanon.reverse c nrY childFn = nrY.reverse := by
        intro childFn
        apply List.ext_getElem (by simp [unpackFields, hnrYL])
        intro k hk1 hk2
        have hkF : k < c.fields.length := by simp [unpackFields] at hk1; exact hk1
        simp only [unpackFields, List.getElem_map, List.getElem_range]
        have hgetF' : c.fields.getD k (.sort .zero) = c.fields[k] := by
          rw [List.getD, List.getElem?_eq_getElem hkF, Option.getD_some]
        rw [hgetF', hNoOcc _ (List.getElem_mem hkF)]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hkRev : c.fields.length - 1 - k < nrY.length := by omega
        rw [List.getD, List.getElem?_eq_getElem hkRev, Option.getD_some, List.getElem_reverse]
        congr 1; omega
      rw [hUnpEqY _] at hUnpY
      have hctxPC : CtxRel H M_ind v decl.params.reverse psCanon.reverse ps.reverse := by
        have h0 := (teleRel_congr_M (M1 := M) (M2 := M_ind) (fun e he ρ =>
          (evalExpr_addIndTypesInterp_noOcc v ρ (hParamsNo e he)).symm) hpsCanonRel.symm).toCtxRel
            .nil
        simpa [List.append_nil] using h0
      have hDomY := hCtorTele.sound hcl1 hMind i hiLt hctxPC (teleRel_take (n := i) hUnpY)
      rw [evalExpr_addIndTypesInterp_noOcc v _ (hNoOcc _ (List.getElem_mem hiLt)),
        evalExpr_addIndTypesInterp_noOcc v _ (hNoOcc _ (List.getElem_mem hiLt))] at hDomY
      have hDomY1 : evalExpr H M v ((nrY.reverse.take i).reverse ++ ps.reverse) c.fields[i] =
          evalExpr H M v ((ys1.take i).reverse ++ ps.reverse) c.fields[i] := by
        have hctxP1 : CtxRel H M_ind v decl.params.reverse ps.reverse psCanon.reverse := by
          have h0 := (teleRel_congr_M (M1 := M) (M2 := M_ind) (fun e he ρ =>
            (evalExpr_addIndTypesInterp_noOcc v ρ (hParamsNo e he)).symm) hpsCanonRel).toCtxRel .nil
          simpa [List.append_nil] using h0
        have hUnpSelf : TeleRel H M_ind v ps.reverse psCanon.reverse (c.fields.take i)
            (ys1.take i) (nrY.reverse.take i) := (teleRel_take (n := i) hUnpY).symm
        have hD2 := hCtorTele.sound hcl1 hMind i hiLt hctxP1 hUnpSelf
        rw [evalExpr_addIndTypesInterp_noOcc v _ (hNoOcc _ (List.getElem_mem hiLt)),
          evalExpr_addIndTypesInterp_noOcc v _ (hNoOcc _ (List.getElem_mem hiLt))] at hD2
        -- Also compare `((nrY.reverse.take i).reverse ++ ps.reverse)` with `((nrY.reverse.take
        -- i).reverse ++ psCanon.reverse)`:
        have hD3 : evalExpr H M v ((nrY.reverse.take i).reverse ++ ps.reverse) c.fields[i] =
            evalExpr H M v ((nrY.reverse.take i).reverse ++ psCanon.reverse) c.fields[i] := by
          obtain ⟨_, _, _, _, hTpsY, _⟩ := struct_elem_unpack hcl huses hM hsub hwfb hlen hok
            hts hidxs hcs hnoRec hle hps hCtorMem1
          -- Transfer `nrY.reverse.take i` from `ps.reverse` to `psCanon.reverse`:
          have htr : ∀ (m : Nat) (hm : m ≤ i),
              TeleRel H M_ind v ps.reverse psCanon.reverse (c.fields.take m)
                (nrY.reverse.take m) (nrY.reverse.take m) := by
            intro m hm
            induction m with
            | zero => simp [TeleRel.nil]
            | succ m' ihm =>
              have hm' : m' < i := hm
              have hmF : m' < c.fields.length := by omega
              have hpr := ihm (Nat.le_of_lt hm')
              have hD' := hCtorTele.sound hcl1 hMind m' hmF hctxP1 hpr
              have hmR : m' < nrY.reverse.length := by rw [List.length_reverse, hnrYL]; omega
              have hck := (teleRel_getElem_sEq hUnpY.refl_left m' hmF).2
              rw [List.getD, List.getElem?_eq_getElem hmR, Option.getD_some] at hck
              rw [List.take_succ_eq_append_getElem hmF, List.take_succ_eq_append_getElem hmR]
              exact hpr.append (.cons hD'.1 hD'.2 (by rw [hD'.1]; exact hck) .nil)
          have hDm := hCtorTele.sound hcl1 hMind i hiLt hctxP1 (htr i (Nat.le_refl _))
          rw [evalExpr_addIndTypesInterp_noOcc v _ (hNoOcc _ (List.getElem_mem hiLt)),
            evalExpr_addIndTypesInterp_noOcc v _ (hNoOcc _ (List.getElem_mem hiLt))] at hDm
          exact hDm.1
        exact hD3.trans hDomY.1
      rw [hDomY1]
      have hElem := teleRel_getElem_sEq hys i hiLt
      have hget1 : (ys1.reverse ++ ps.reverse).getD (c.fields.length - 1 - i) H.empty =
        ys1.getD i H.empty := by
        have hlt1 : c.fields.length - 1 - i < ys1.reverse.length := by
          rw [List.length_reverse, hlen1]; omega
        rw [getD_append_left ys1.reverse ps.reverse H.empty hlt1,
          List.getD, List.getElem?_eq_getElem hlt1, Option.getD_some, List.getElem_reverse,
          List.getD, List.getElem?_eq_getElem (by omega : i < ys1.length), Option.getD_some]
        congr 1; omega
      have hget2 : (ys2.reverse ++ ps.reverse).getD (c.fields.length - 1 - i) H.empty =
        ys2.getD i H.empty := by
        have hlt2 : c.fields.length - 1 - i < ys2.reverse.length := by
          rw [List.length_reverse, hlen2]; omega
        rw [getD_append_left ys2.reverse ps.reverse H.empty hlt2,
          List.getD, List.getElem?_eq_getElem hlt2, Option.getD_some, List.getElem_reverse,
          List.getD, List.getElem?_eq_getElem (by omega : i < ys2.length), Option.getD_some]
        congr 1; omega
      rw [hget1, hget2]
      exact ⟨rfl, hElem.1, hElem.2⟩)
    (fun k hk ys1 ys2 hys => by
      have hctxP : CtxRel H M_ind v decl.params.reverse ps.reverse ps.reverse := by
        have h0 := (teleRel_congr_M (M1 := M) (M2 := M_ind) (fun e he ρ =>
          (evalExpr_addIndTypesInterp_noOcc v ρ (hParamsNo e he)).symm) hps).toCtxRel .nil
        simpa [List.append_nil] using h0
      have hysInd : TeleRel H M_ind v ps.reverse ps.reverse (c.fields.take k) ys1 ys2 :=
        teleRel_congr_M (fun e he ρ =>
          (evalExpr_addIndTypesInterp_noOcc v ρ (hNoOcc e (List.mem_of_mem_take he))).symm) hys
      have hD := hCtorTele.sound hcl1 hMind k hk hctxP hysInd
      rw [evalExpr_addIndTypesInterp_noOcc v _ (hNoOcc _ (List.getElem_mem hk)),
        evalExpr_addIndTypesInterp_noOcc v _ (hNoOcc _ (List.getElem_mem hk))] at hD
      exact hD)
  exact .cons rfl (by rw [hBaseEq]; exact hLam.2.1)
    (by rw [hBaseEq, hEvalMinor]; exact hLam.2.2) .nil

/-- Main structure-projection evaluation theorem: for any non-recursive large-eliminating
structure, `mkStructProjs ... sExpr n` evaluates to the exact first `n` canonical unpacked fields
`nr.take n` of `s = evalExpr sExpr`! -/
theorem evalExpr_mkStructProjs {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud : VBudget} {env : VEnv} {M : ConstInterp H} {decl : VInductDecl}
    {okInd : List Nat → Prop} {us : List Nat}
    (hcl : env.Closed) (huses : EnvUsesOnlyDeclared env) (hM : EnvModel H bud env M)
    (hsub : DefEqSubtermOk H bud env M)
    (hwfb : InductWFB InBound bud env decl okInd)
    (hlen : us.length = decl.uvars) (hok : okInd us)
    {it : VInductType} {c : VInductCtor}
    (hts : decl.types = [it]) (hidxs : it.indices = []) (hcs : it.ctors = [c])
    (hnoRec : decl.isRec = false) (hle : decl.largeElim = true)
    {ps : List H.Val} (hps : TeleRel H M (fun i => us.getD i 0) [] [] decl.params ps ps) :
    let v := fun i => us.getD i 0
    let M_rec := addInductInterp H M decl
    let psCanon := canonTele H M v [] decl.params ps
    ∀ (n : Nat) (_hn : n ≤ c.fields.length) (ρ : List H.Val)
      (pExprs : List VExpr) (sExpr : VExpr) (s : H.Val) (nrRev : List H.Val),
      (∀ extra : List H.Val,
        (pExprs.map fun p => p.liftN extra.length 0).map (evalExpr H M_rec v (extra ++ ρ)) = ps) →
      evalExpr H M_rec v ρ sExpr = s →
      H.mem s (H.car (indFamilyX H M decl 0 us ps.reverse [])) →
      ValidNR H M decl v psCanon.reverse c nrRev →
      (if decl.level.eval v = 0 then True
       else s = H.pair (H.pair (H.pair (H.natVal 0) (H.natVal 0)) (encodeList H nrRev)) H.empty) →
      (mkStructProjs it.name c.fields c.fieldSorts pExprs decl.indLvls sExpr n).map
        (evalExpr H M_rec v ρ) = nrRev.reverse.take n := by
  intro v M_rec psCanon
  let M_ind := addIndTypesInterp H M decl (indFamilyX H M decl)
  let M_ctors := addCtorsInterp H M M_ind decl
  have hd0 : 0 < decl.types.length := by rw [hts]; exact Nat.zero_lt_one
  have hit0 : decl.types[0]'hd0 = it := by simp [hts]
  have hci0 : 0 < (decl.types[0]'hd0).ctors.length := by rw [hit0, hcs]; exact Nat.zero_lt_one
  have hc0 : (decl.types[0]'hd0).ctors[0]'hci0 = c := by simp [hts, hcs]
  obtain ⟨hNoOcc, hRecNil⟩ := nonRec_fields_noOcc hnoRec (by rw [hts]; exact List.mem_cons_self)
    (by rw [hcs]; exact List.mem_cons_self)
  have hF_meta := decl_ctorFields_levelWF_and_indOnly huses hwfb.wf hd0 hci0
  rw [hc0] at hF_meta
  have hctorsWfb := (hwfb.ok_valid us hlen hok).2.2.2 it (by rw [hts]; exact List.mem_cons_self)
    c (by rw [hcs]; exact List.mem_cons_self)
  have hCtorTele := vCtorFieldsWFB_to_tele hctorsWfb.1
  have hcl1 : (decl.addIndTypes env).Closed :=
    VInductDecl.closed_addIndTypes hcl hwfb.wf.synth_closed
  have hMind : EnvModel H (addIndTypesBudget bud decl okInd) (decl.addIndTypes env) M_ind :=
    envModel_addIndTypes_final hcl huses hM hwfb
  have hParamsNo := decl_params_hasIndOcc_false huses hwfb.wf
  have hPwf := (hwfb.ok_valid us hlen hok).2.1
  have hpsCanonRel : TeleRel H M v [] [] decl.params ps psCanon :=
    teleRel_canonTele (fun i hi ys1 ys2 hys => (hPwf.sound hcl hM i hi .nil hys).1) hps
  have hpsCanonSelf : TeleRel H M v [] [] decl.params psCanon psCanon := hpsCanonRel.symm.refl_left
  have hpsCanIdemp : psCanon = canonTele H M v [] decl.params psCanon :=
    canonTele_eq_of_teleRel hpsCanonRel
  have hNotCtor0 : it.name ∉ decl.types.flatMap fun it' => it'.ctors.map VInductCtor.name := by
    have hnd := hwfb.wf.names_nodup
    simp only [VInductDecl.allDeclaredNames, List.nodup_append] at hnd
    intro hm
    exact hnd.1.2.2 it.name (List.mem_map.mpr ⟨it, by rw [hts]; exact List.mem_cons_self, rfl⟩)
      it.name hm rfl
  have hIndNotRec : it.name ∉ decl.types.map fun it' => it'.name.mkRec := by
    have h0 := ind_not_rec_name hwfb.wf hd0; rwa [hit0] at h0
  -- Closedness of each `c.fields[k]` at `P + k`:
  have hFieldClosed : ∀ (k : Nat) (hk : k < c.fields.length),
    c.fields[k].ClosedN (decl.numParams + k) := by
    have hCwf := (hwfb.wf.synth_closed.2.1 it (by rw [hts]; exact List.mem_cons_self)
      c (by rw [hcs]; exact List.mem_cons_self)).2
    have hPeel : ∀ (ts : List VExpr) (b : VExpr) (depth : Nat),
        (VExpr.foralls ts b).ClosedN depth →
        ∀ (m : Nat) (hm : m < ts.length), ts[m].ClosedN (depth + m) := by
      intro ts b; induction ts with
      | nil => intro _ _ m hm; cases hm
      | cons A rs ih =>
        intro depth hc m hm
        simp only [VExpr.foralls, List.foldr_cons, VExpr.ClosedN] at hc
        cases m with
        | zero => simpa using hc.1
        | succ m' =>
          have h1 := ih (depth + 1) hc.2 m' (Nat.lt_of_succ_lt_succ hm)
          simpa [Nat.add_assoc, Nat.add_comm 1] using h1
    intro k hk
    have h1 := hPeel (decl.params ++ c.fields) _ 0 hCwf (decl.params.length + k)
      (by rw [List.length_append]; exact Nat.add_lt_add_left hk _)
    simp only [List.getElem_append_right (Nat.le_add_right _ k), Nat.add_sub_cancel_left] at h1
    simpa only [VInductDecl.numParams, Nat.zero_add] using h1
  -- Evaluation of `indApp = (const it.name indLvls).apps pExprs` in `ρ`!
  have hEvalIndApp : ∀ (ρ : List H.Val) (pExprs : List VExpr),
      pExprs.map (evalExpr H M_rec v ρ) = ps →
      evalExpr H M_rec v ρ (VExpr.apps (.const it.name decl.indLvls) pExprs) =
        indFamilyX H M decl 0 us ps.reverse [] := by
    intro ρ pExprs hpEv
    rw [evalExpr_apps_foldApps, hpEv, evalExpr_const_indLvls H M_rec decl hlen,
      addInductInterp_not_rec hIndNotRec, addCtorsInterp_not_ctor hNotCtor0]
    have hHead : M_ind.val it.name us =
        curriedLam H M v [] (decl.params ++ []) fun fullRev =>
          indFamilyX H M decl 0 us (fullRev.drop 0) (fullRev.take 0) := by
      have hf0 := findIndIdx_getElem hwfb.wf hd0
      rw [hit0] at hf0
      dsimp only [M_ind, addIndTypesInterp]
      rw [hf0]; dsimp only
      rw [List.getElem?_eq_getElem hd0, hit0]; dsimp only
      rw [hidxs]; rfl
    rw [hHead, List.append_nil]
    rw [foldApps_curriedLam H M v hps, List.append_nil, List.drop_zero, List.take_zero]
  -- Induction on `n`:
  intro n
  induction n with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _; rfl
  | succ i ih =>
    intro hi ρ pExprs sExpr s nrRev hpEv hsEv hsMem hnr hStruct
    have hiLt : i < c.fields.length := hi
    have hprev := ih (Nat.le_of_lt hiLt) ρ pExprs sExpr s nrRev hpEv hsEv hsMem hnr hStruct
    simp only [mkStructProjs, List.map_append, List.map_singleton, hprev]
    have hnrLen : nrRev.length = c.fields.length := hnr.1
    have hiRev : i < nrRev.reverse.length := by rw [List.length_reverse, hnrLen]; exact hiLt
    rw [List.take_succ_eq_append_getElem hiRev]
    congr 1; congr 1
    -- Show the `i`-th projection evaluates to `nrRev.reverse[i]`!
    obtain ⟨hiSort, hBu, hFieldWFB⟩ := vCtorFieldsWFB_getElem hctorsWfb.1 i hiLt
    have hgetF : c.fields.getD i (.sort .zero) = c.fields[i] := by
      rw [List.getD, List.getElem?_eq_getElem hiLt, Option.getD_some]
    have hgetU : c.fieldSorts.getD i .zero = c.fieldSorts[i] := by
      rw [List.getD, List.getElem?_eq_getElem hiSort, Option.getD_some]
    have hUwf : c.fieldSorts[i].WF decl.uvars := by
      have hgen : ∀ (fi0 : Nat) (Γ fs' : List VExpr) (ss : List VLevel),
          VCtorFieldsWFB InBound (addIndTypesBudget bud decl okInd) decl (decl.addIndTypes env) v
            fi0 Γ fs' ss →
          ∀ (m : Nat) (hm : m < ss.length), ss[m].WF decl.uvars := by
        intro fi0 Γ fs' ss h
        induction h with
        | nil => intro m hm; cases hm
        | cons hwfU _ _ _ _ _ ih' =>
          intro m hm
          cases m with
          | zero => exact hwfU
          | succ m' => exact ih' m' (Nat.lt_of_succ_lt_succ hm)
      exact hgen 0 decl.params.reverse c.fields c.fieldSorts hctorsWfb.1 i hiSort
    let u_i := c.fieldSorts[i].eval v
    let us_rec := u_i :: us
    let v_rec := fun k => us_rec.getD k 0
    have hRecLen : us_rec.length = decl.recUvars := by
      simp [us_rec, VInductDecl.recUvars, hle, hlen]
    have hUsInd : usIndOfRec decl us_rec = us := by
      simp [usIndOfRec, us_rec, hle]
    have hElimU : elimUnivOfRec decl us_rec = u_i := by
      simp [elimUnivOfRec, us_rec, hle]
    have hRecLvls : ((c.fieldSorts.getD i .zero).inst decl.indLvls ::
      decl.indLvls).map (VLevel.eval v) = us_rec := by
      rw [hgetU, List.map_cons, VInductDecl.indLvls, VLevel.inst_id hUwf]
      congr 1
      apply List.ext_getElem (by simp [VLevel.params, hlen])
      intro k hk1 hk2
      simp only [List.getElem_map, VLevel.params, List.getElem_range,
        VLevel.eval, v, List.getD, List.getElem?_eq_getElem hk2, Option.getD_some]
    -- Evaluate `pExprs` at `ρ` (extra = []):
    have hpEv0 : pExprs.map (evalExpr H M_rec v ρ) = ps := by
      have h0 := hpEv []
      have hmap : pExprs.map (fun p => p.liftN ([] : List H.Val).length 0) = pExprs := by
        apply List.ext_getElem (by simp)
        intro k hk1 hk2; simp [VExpr.liftN_zero]
      rwa [hmap, List.nil_append] at h0
    -- Unfold the `i`-th projection expression:
    let params1 := pExprs.map fun p => p.liftN 1 0
    let prev1 := mkStructProjs it.name c.fields c.fieldSorts params1 decl.indLvls (.bvar 0) i
    let indApp := VExpr.apps (.const it.name decl.indLvls) pExprs
    let motiveBody := ((c.fields.getD i (.sort .zero)).instL decl.indLvls).instList (params1 ++
      prev1)
    let motiveExpr := VExpr.lam indApp motiveBody
    let fieldsAtParams := c.fields.mapIdx fun k fk =>
      (fk.instL decl.indLvls).instList (pExprs.map (fun p => p.liftN k 0) ++ VExpr.bvars k 0)
    let minorExpr := VExpr.lams fieldsAtParams (.bvar (c.fields.length - 1 - i))
    have hAppEq : evalExpr H M_rec v ρ
        (VExpr.apps (.const it.name.mkRec ((c.fieldSorts.getD i .zero).inst decl.indLvls ::
          decl.indLvls))
          (pExprs ++ [motiveExpr, minorExpr, sExpr])) =
        foldApps H (M_rec.val it.name.mkRec us_rec)
          (ps ++ [evalExpr H M_rec v ρ motiveExpr] ++ [evalExpr H M_rec v ρ minorExpr] ++ [] ++
            [s]) := by
      rw [evalExpr_apps_foldApps]
      simp only [evalExpr, hRecLvls, List.map_append, List.map_cons, List.map_nil, hpEv0, hsEv,
        List.append_nil, List.append_assoc, List.cons_append, List.nil_append]
    rw [hAppEq]
    -- Unpack `s` via `struct_elem_unpack` and relate its `nrRev'` to `nrRev`:
    have hIndS : H.IsSetoid (indFamilyX H M decl 0 us ps.reverse []) := by
      have h0 := (indFamilyX_eq_and_isSetoid hcl huses hM hwfb hlen hok hd0 hps
        (by rw [hit0, hidxs]; exact .nil)).2
      rwa [List.reverse_nil] at h0
    -- Prove `evalExpr motiveExpr` satisfies `TeleRel` for `decl.motiveTele`!
    have hMotVal : evalExpr H M_rec v ρ motiveExpr =
        H.rawLam (H.car (indFamilyX H M decl 0 us ps.reverse [])) fun x =>
          evalExpr H M_rec v (x :: ρ) motiveBody := by
      dsimp only [motiveExpr, evalExpr]
      rw [hEvalIndApp ρ pExprs hpEv0]
    have hMotBodyOf : ∀ (x : H.Val) (hx : H.mem x (H.car (indFamilyX H M decl 0 us ps.reverse [])))
        (nrX : List H.Val),
        ValidNR H M decl v psCanon.reverse c nrX →
        (if decl.level.eval v = 0 then True
         else x = H.pair (H.pair (H.pair (H.natVal 0) (H.natVal 0)) (encodeList H nrX)) H.empty) →
        evalExpr H M_rec v (x :: ρ) motiveBody =
          evalExpr H M v ((nrX.reverse.take i).reverse ++ ps.reverse) c.fields[i] := by
      intro x hx nrX hnrX hStrX
      have hp1 : ∀ extra : List H.Val,
          (params1.map fun p =>
            p.liftN extra.length 0).map (evalExpr H M_rec v (extra ++ (x :: ρ))) = ps := by
        intro extra
        have h1 := hpEv (extra ++ [x])
        have hmap : params1.map (fun p => p.liftN extra.length 0) =
            pExprs.map (fun p => p.liftN (extra ++ [x]).length 0) := by
          dsimp only [params1]; rw [List.map_map]
          apply List.map_congr_left; intro p _
          dsimp only [Function.comp]
          rw [liftN_liftN_zero, List.length_append, List.length_singleton, Nat.add_comm]
        rw [hmap]
        simpa only [List.append_assoc, List.singleton_append] using h1
      have hPrevX : prev1.map (evalExpr H M_rec v (x :: ρ)) = nrX.reverse.take i :=
        ih (Nat.le_of_lt hiLt) (x :: ρ) params1 (.bvar 0) x nrX hp1 rfl hx hnrX hStrX
      have hParX : params1.map (evalExpr H M_rec v (x :: ρ)) = ps := by
        have h0 := hp1 []
        have hmap : params1.map (fun p => p.liftN ([] : List H.Val).length 0) = params1 := by
          apply List.ext_getElem (by simp); intro k _ _; simp [VExpr.liftN_zero]
        rwa [hmap, List.nil_append] at h0
      dsimp only [motiveBody]
      rw [hgetF, VInductDecl.indLvls, VExpr.instL_id (hF_meta.1 _ (List.getElem_mem hiLt)).1,
        evalExpr_instList H M_rec v, List.map_append, hParX, hPrevX, List.reverse_append]
      have hlenPre : ((nrX.reverse.take i).reverse ++ ps.reverse).length = decl.numParams + i := by
        rw [List.length_append, List.length_reverse, List.length_reverse, List.length_take,
          List.length_reverse, hnrX.1, hps.length_left]
        dsimp only [VInductDecl.numParams]; omega
      rw [evalExpr_closedN H M_rec v (ρ := (nrX.reverse.take i).reverse ++ ps.reverse)
          (ρ' := x :: ρ) (by rw [hlenPre]; exact hFieldClosed i hiLt),
        evalExpr_addInductInterp_noRec v _ (hasConst_noRec_of_indOnly hwfb.wf (hF_meta.1 _
          (List.getElem_mem hiLt)).2),
        evalExpr_addCtorsInterp_indOnly hwfb.wf v _ (hF_meta.1 _ (List.getElem_mem hiLt)).2,
        evalExpr_addIndTypesInterp_noOcc v _ (hNoOcc _ (List.getElem_mem hiLt))]
    have hMotTele : TeleRel H M_ctors v_rec ps.reverse ps.reverse decl.motiveTele
        [evalExpr H M_rec v ρ motiveExpr] [evalExpr H M_rec v ρ motiveExpr] :=
      mkStructProjs_motive_tele hcl huses hM hsub hwfb hlen hok hts hidxs hcs hnoRec hle hps
        hiLt hiSort hMotVal hMotBodyOf hBu
    -- Prove `evalExpr minorExpr` equals `curriedLam H M v ps.reverse c.fields (fun ρ' => ρ'.getD
    -- (F-1-i) H.empty)`:
    have hEvalMinor : evalExpr H M_rec v ρ minorExpr =
        curriedLam H M v ps.reverse c.fields fun ρ' =>
          ρ'.getD (c.fields.length - 1 - i) H.empty := by
      have hInd : ∀ (m : Nat) (k : Nat), k ≤ c.fields.length → m = c.fields.length - k →
          ∀ (ysRev : List H.Val), ysRev.length = k →
            evalExpr H M_rec v (ysRev ++ ρ)
              (VExpr.lams (fieldsAtParams.drop k) (.bvar (c.fields.length - 1 - i))) =
            curriedLam H M v (ysRev ++ ps.reverse) (c.fields.drop k)
              fun ρ' => ρ'.getD (c.fields.length - 1 - i) H.empty := by
        intro m
        induction m with
        | zero =>
          intro k hkLe hm ysRev hky
          have hkEq : k = c.fields.length := by omega
          subst hkEq
          have hfl : fieldsAtParams.length = c.fields.length := by simp [fieldsAtParams]
          rw [List.drop_of_length_le (by rw [hfl]; exact Nat.le_refl _),
            List.drop_of_length_le (Nat.le_refl _), VExpr.lams, List.foldr_nil, curriedLam]
          simp only [evalExpr]
          have hlt : c.fields.length - 1 - i < ysRev.length := by omega
          rw [getD_append_left ysRev ρ H.empty hlt, getD_append_left ysRev ps.reverse H.empty hlt]
        | succ m' ihM =>
          intro k hkLe hm ysRev hky
          have hkLt : k < c.fields.length := by omega
          have hfkLt : k < fieldsAtParams.length := by simp [fieldsAtParams, hkLt]
          rw [List.drop_eq_getElem_cons hfkLt, List.drop_eq_getElem_cons hkLt, VExpr.lams,
            List.foldr_cons, evalExpr, curriedLam]
          have hDomEq : evalExpr H M_rec v (ysRev ++ ρ) fieldsAtParams[k] =
              evalExpr H M v (ysRev ++ ps.reverse) c.fields[k] := by
            simp only [fieldsAtParams, List.getElem_mapIdx]
            dsimp only [VInductDecl.indLvls]
            rw [VExpr.instL_id (hF_meta.1 _ (List.getElem_mem hkLt)).1,
              evalExpr_instList H M_rec v, List.map_append]
            have hpK : (pExprs.map fun p =>
              p.liftN k 0).map (evalExpr H M_rec v (ysRev ++ ρ)) = ps := by
              have h0 := hpEv ysRev; rwa [hky] at h0
            have hbK : (VExpr.bvars k 0).map (evalExpr H M_rec v (ysRev ++ ρ)) = ysRev.reverse := by
              rw [evalExpr_bvars H M_rec v _ _ _ (by rw [List.length_append, hky]; omega),
                List.drop_zero, List.take_left' hky]
            rw [hpK, hbK, List.reverse_append, List.reverse_reverse]
            have hlenPre : (ysRev ++ ps.reverse).length = decl.numParams + k := by
              rw [List.length_append, List.length_reverse, hky, hps.length_left]
              dsimp only [VInductDecl.numParams]; omega
            rw [evalExpr_closedN H M_rec v (ρ := ysRev ++ ps.reverse) (ρ' := ysRev ++ ρ)
                (by rw [hlenPre]; exact hFieldClosed k hkLt),
              evalExpr_addInductInterp_noRec v _ (hasConst_noRec_of_indOnly hwfb.wf (hF_meta.1 _
                (List.getElem_mem hkLt)).2),
              evalExpr_addCtorsInterp_indOnly hwfb.wf v _ (hF_meta.1 _ (List.getElem_mem hkLt)).2,
              evalExpr_addIndTypesInterp_noOcc v _ (hNoOcc _ (List.getElem_mem hkLt))]
          rw [hDomEq]
          congr 1; funext x
          have hnext := ihM (k + 1) (by omega) (by omega) (x :: ysRev) (by simp [hky])
          simpa only [VExpr.lams, List.cons_append] using hnext
      have h0 := hInd c.fields.length 0 (Nat.zero_le _) (by omega) [] rfl
      simpa only [List.nil_append, List.drop_zero] using h0
    -- Prove `evalExpr minorExpr` satisfies `TeleRel` for `decl.minorTele`!
    have hMinTele : TeleRel H M_ctors v_rec
        ([evalExpr H M_rec v ρ motiveExpr].reverse ++ ps.reverse)
        ([evalExpr H M_rec v ρ motiveExpr].reverse ++ ps.reverse)
        decl.minorTele [evalExpr H M_rec v ρ minorExpr] [evalExpr H M_rec v ρ minorExpr] :=
      mkStructProjs_minor_tele hcl huses hM hsub hwfb hlen hok hts hidxs hcs hnoRec hle hps
        hiLt hiSort hMotVal hMotBodyOf hEvalMinor
    -- Finally apply `addInductInterp_rec_apply`!
    have hRecApp := addInductInterp_rec_apply hcl huses hM hwfb hRecLen (by rw [hUsInd]; exact hok)
      hd0 (by rw [hUsInd]; exact hps) hMotTele hMinTele (by rw [hit0, hidxs]; exact .nil)
      (by rw [hUsInd]; exact hsMem)
    rw [hit0, hUsInd] at hRecApp
    rw [hRecApp]
    obtain ⟨nr', hnr', hnr'L, hTcan', hTps', hSpec'⟩ :=
      struct_elem_unpack hcl huses hM hsub hwfb hlen hok hts hidxs hcs hnoRec hle hps hsMem
    have hSameNR : nr' = nrRev := by
      by_cases hlev0 : decl.level.eval v = 0
      · have hCIdxsEmpty : c.indices = [] := by
          cases hcI : c.indices with
          | nil => rfl
          | cons _ _ => have h0 := hctorsWfb.2; rw [hidxs, hcI] at h0; cases h0
        let hpn1 := PropNode.mk hd0 hci0 nr' (by rw [hc0]; exact hnr')
          (fun t ht => False.elim (Nat.not_lt_zero t (by rw [hc0, hRecNil] at ht; exact ht)))
        let hpn2 := PropNode.mk hd0 hci0 nrRev (by rw [hc0]; exact hnr)
          (fun t ht => False.elim (Nat.not_lt_zero t (by rw [hc0, hRecNil] at ht; exact ht)))
        have heqI1 : canonTele H M v psCanon.reverse (decl.types[0]'hd0).indices
            (((decl.types[0]'hd0).ctors[0]'hci0).indices.map (evalExpr H M v (nr' ++
              psCanon.reverse))) = [] := by
          rw [hc0, hit0, hidxs, hCIdxsEmpty]; rfl
        have heqI2 : canonTele H M v psCanon.reverse (decl.types[0]'hd0).indices
            (((decl.types[0]'hd0).ctors[0]'hci0).indices.map (evalExpr H M v (nrRev ++
              psCanon.reverse))) = [] := by
          rw [hc0, hit0, hidxs, hCIdxsEmpty]; rfl
        have hsubPn := propNode_subsingleton_of_inductWFB hcl huses hM hwfb hlen hok hlev0 hle
          hpsCanonSelf hpsCanIdemp
          (cast (congrArg (PropNode H M decl v psCanon.reverse 0) heqI1) hpn1)
          (cast (congrArg (PropNode H M decl v psCanon.reverse 0) heqI2) hpn2)
        have hExt : ∀ {is1 is2 : List H.Val} (e1 : is1 = []) (e2 : is2 = [])
            (p1 : PropNode H M decl v psCanon.reverse 0 is1)
            (p2 : PropNode H M decl v psCanon.reverse 0 is2),
            cast (congrArg (PropNode H M decl v psCanon.reverse 0) e1) p1 =
            cast (congrArg (PropNode H M decl v psCanon.reverse 0) e2) p2 →
            PropNode.rec (motive := fun _ _ _ => List H.Val) (fun _ _ nr _ _ _ => nr) p1 =
            PropNode.rec (motive := fun _ _ _ => List H.Val) (fun _ _ nr _ _ _ => nr) p2 := by
          rintro _ _ rfl rfl p1 p2 h; cases h; rfl
        exact hExt heqI1 heqI2 hpn1 hpn2 hsubPn
      · rw [ite_eq_right hlev0] at hSpec' hStruct
        have hpairEq := hSpec'.2.1.symm.trans hStruct
        exact encodeList_inj (H.pair_inj (H.pair_inj hpairEq).1).2
    subst hSameNR
    have hFoldMinor : foldApps H (evalExpr H M_rec v ρ minorExpr) nr'.reverse = nr'.reverse[i] := by
      rw [hEvalMinor, foldApps_curriedLam H M v hTps']
      have hlt : c.fields.length - 1 - i < nr'.length := by omega
      rw [List.reverse_reverse, getD_append_left nr' ps.reverse H.empty hlt,
        List.getD, List.getElem?_eq_getElem hlt, Option.getD_some, List.getElem_reverse]
      congr 1; omega
    have hIdxsNil : canonTele H M v ps.reverse it.indices [] = [] := by rw [hidxs]; rfl
    rw [hIdxsNil]
    by_cases hlev0 : decl.level.eval v = 0
    · rw [ite_eq_left hlev0, ite_eq_left hle]
      rw [ite_eq_left hlev0] at hSpec'
      obtain ⟨_, pn, huniq, hrecPn⟩ := hSpec'
      rw [dite_eq_left ⟨pn⟩, huniq (Classical.choice ⟨pn⟩), hrecPn]
      simpa only [List.getD_cons_zero] using hFoldMinor
    · rw [ite_eq_right hlev0]
      rw [ite_eq_right hlev0] at hSpec'
      obtain ⟨hval, _, hrecVal⟩ := hSpec'
      rw [dite_eq_left hval, hrecVal]
      simpa only [List.getD_cons_zero] using hFoldMinor

end

end LeanQbe.T.Examples.LeanKernel.Spec.Model
