/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Spec.ModelIndRecSound

/-!
# Recursor Structural Induction Soundness (`Spec/ModelIndRecTyping`)

Proves (`0` `sorry`, `<= std3`):
1. `vTelescopeWFB_teleRel_recontext`: transfers `TeleRel` across equivalent outer contexts.
2. `decodeList_encodeList`, `recValidNode_mk_eq`, `packNode_unpackFields`: exact unfolding and
   round-trip reconstruction for `ValidNode`.
3. `recValidNode_sEq` (`level ≥ 1`), `recPropNode_sEq` (`level = 0 ∧ largeElim`), and
   `propNode_smallElim_true` (`level = 0 ∧ !largeElim`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Spec.Model

open LeanQbe.T.Examples.LeanKernel.Spec

public section

/-! ## 1. Context Transfer, `recValidNode_mk_eq`, & `packNode_unpackFields` -/

/-- Transfers `TeleRel` on a well-formed telescope across `CtxRel`-equivalent outer contexts! -/
theorem vTelescopeWFB_teleRel_recontext {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud : VBudget} {env : VEnv} {M : ConstInterp H} {U : Nat} {v : Nat → Nat}
    (hcl : env.Closed) (hM : EnvModel H bud env M) :
    ∀ {Γ tele : List VExpr},
      VTelescopeWFB InBound bud env U v Γ tele →
      ∀ {ρ1 ρ2 ρ0a ρ0b xs1 xs2 : List H.Val},
        CtxRel H M v Γ ρ1 ρ0a → CtxRel H M v Γ ρ2 ρ0b →
        TeleRel H M v ρ0a ρ0b tele xs1 xs2 →
        TeleRel H M v ρ1 ρ2 tele xs1 xs2 := by
  intro Γ tele ht
  induction ht with
  | nil => intro _ _ _ _ _ _ _ _ hxs; cases hxs; exact .nil
  | @cons Γ0 A u rest hBu hA _ ih =>
    intro ρ1 ρ2 ρ0a ρ0b xs1 xs2 h1 h2 hxs
    cases hxs with
    | @cons _ _ _ _ x1 x2 ys1 ys2 hA0 hAS0 hx12 htl =>
      have hs1 := (hA.sound hcl hM h1).2.2
      rw [evalExpr_sort_inBound H M v ρ1 u hBu, H.sEq_USetoid] at hs1
      have hs2 := (hA.sound hcl hM h2).2.2
      rw [evalExpr_sort_inBound H M v ρ2 u hBu, H.sEq_USetoid] at hs2
      have hA12 : evalExpr H M v ρ1 A = evalExpr H M v ρ2 A :=
        hs1.2.trans (hA0.trans hs2.2.symm)
      have hAS1 : H.IsSetoid (evalExpr H M v ρ1 A) := hs1.2.symm ▸ hAS0
      have hx12' : H.sEq (evalExpr H M v ρ1 A) x1 x2 := hs1.2.symm ▸ hx12
      have h1' : CtxRel H M v (A :: Γ0) (x1 :: ρ1) (x1 :: ρ0a) :=
        .cons h1 hs1.2 hAS1 (hAS1.sEq_refl (hAS1.sEq_mem_left hx12'))
      have h2' : CtxRel H M v (A :: Γ0) (x2 :: ρ2) (x2 :: ρ0b) := by
        have hAS2 : H.IsSetoid (evalExpr H M v ρ2 A) := hA12 ▸ hAS1
        exact .cons h2 hs2.2 hAS2 (hAS2.sEq_refl (hAS2.sEq_mem_right (hA12 ▸ hx12')))
      exact .cons hA12 hAS1 hx12' (ih h1' h2' htl)

/-- Exact unfolding of `recValidNode` on a `ValidNode.mk` constructor node! -/
theorem recValidNode_mk_eq {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {M : ConstInterp H} {decl : VInductDecl} {v : Nat → Nat} {psCanonRev : List H.Val}
    {mns : List H.Val} {d ci : Nat} (hd : d < decl.types.length)
    (hci : ci < decl.types[d].ctors.length) {nrRev : List H.Val} {f : H.Val}
    (hnr : ValidNR H M decl v psCanonRev decl.types[d].ctors[ci] nrRev)
    (hacc : Acc (NodeChild H M decl v psCanonRev)
      (H.pair (H.pair (H.pair (H.natVal d) (H.natVal ci)) (encodeList H nrRev)) f)) :
    let c := decl.types[d].ctors[ci]
    let shape := H.pair (H.pair (H.natVal d) (H.natVal ci)) (encodeList H nrRev)
    let w := H.pair shape f
    let fields := unpackFields H M decl v psCanonRev c nrRev fun t ht xs =>
      let entry := (decl.recFieldsOf c)[t]
      let prevRev := nrRev.drop (c.fields.length - entry.1)
      H.rawApp f (H.pair (H.natVal t) (tupleIndicator H M v (prevRev ++ psCanonRev) entry.2.1 xs))
    let recCalls := (decl.recFieldsOf c).mapIdx fun t entry =>
      let prevRev := nrRev.drop (c.fields.length - entry.1)
      curriedLam H M v (prevRev ++ psCanonRev) entry.2.1 fun ρ' =>
        let xs := canonTele H M v (prevRev ++ psCanonRev) entry.2.1
          (ρ'.take entry.2.1.length).reverse
        let b := H.pair (H.natVal t) (tupleIndicator H M v (prevRev ++ psCanonRev) entry.2.1 xs)
        @dite _ (w = H.pair shape f ∧ H.mem b (branchSet H M decl v psCanonRev shape))
          (Classical.propDecidable _)
          (fun hch' => recValidNode H M decl v psCanonRev mns (H.rawApp f b)
            (Acc.inv hacc ⟨shape, f, b, hch'.1, hch'.2, rfl⟩))
          (fun _ => H.empty)
    recValidNode H M decl v psCanonRev mns w hacc =
      foldApps H (mns.getD (decl.minorIdxOf d ci) H.empty) (fields ++ recCalls) := by
  intro c shape w fields recCalls
  have haccUnfold : recValidNode H M decl v psCanonRev mns w hacc =
      let sh := H.fst w
      let fn := H.snd w
      @dite _ (∃ (d' ci' : Nat) (hd' : d' < decl.types.length)
          (hci' : ci' < decl.types[d'].ctors.length),
          H.fst sh = H.pair (H.natVal d') (H.natVal ci'))
        (Classical.propDecidable _)
        (fun h =>
          let d' := Classical.choose h
          let h1 := Classical.choose_spec h
          let ci' := Classical.choose h1
          let h2 := Classical.choose_spec h1
          let hd' := Classical.choose h2
          let h3 := Classical.choose_spec h2
          let hci' := Classical.choose h3
          let c' := decl.types[d'].ctors[ci']
          let nr' := decodeList H c'.fields.length (H.snd sh)
          let fs' := unpackFields H M decl v psCanonRev c' nr' fun t ht xs =>
            let entry := (decl.recFieldsOf c')[t]
            let prevRev := nr'.drop (c'.fields.length - entry.1)
            H.rawApp fn (H.pair (H.natVal t) (tupleIndicator H M v (prevRev ++
              psCanonRev) entry.2.1 xs))
          let rcs' := (decl.recFieldsOf c').mapIdx fun t entry =>
            let prevRev := nr'.drop (c'.fields.length - entry.1)
            curriedLam H M v (prevRev ++ psCanonRev) entry.2.1 fun ρ' =>
              let xs := canonTele H M v (prevRev ++ psCanonRev) entry.2.1
                (ρ'.take entry.2.1.length).reverse
              let b := H.pair (H.natVal t) (tupleIndicator H M v (prevRev ++
                psCanonRev) entry.2.1 xs)
              @dite _ (w = H.pair sh fn ∧ H.mem b (branchSet H M decl v psCanonRev sh))
                (Classical.propDecidable _)
                (fun hch' => recValidNode H M decl v psCanonRev mns (H.rawApp fn b)
                  (Acc.inv hacc ⟨sh, fn, b, hch'.1, hch'.2, rfl⟩))
                (fun _ => H.empty)
          foldApps H (mns.getD (decl.minorIdxOf d' ci') H.empty) (fs' ++ rcs'))
        (fun _ => H.empty) := by unfold recValidNode; rw [WellFounded.fixF_eq]
  rw [haccUnfold]
  have hfstW : H.fst w = shape := H.fst_pair _ _
  have hsndW : H.snd w = f := H.snd_pair _ _
  have hfstSh : H.fst shape = H.pair (H.natVal d) (H.natVal ci) := H.fst_pair _ _
  have hsndSh : H.snd shape = encodeList H nrRev := H.snd_pair _ _
  have hex : ∃ (d' ci' : Nat) (hd' : d' < decl.types.length)
      (hci' : ci' < decl.types[d'].ctors.length),
      H.fst (H.fst w) = H.pair (H.natVal d') (H.natVal ci') :=
    ⟨d, ci, hd, hci, by rw [hfstW, hfstSh]⟩
  rw [dite_eq_left hex]
  have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec hex)))
  have hspecEq : H.pair (H.natVal d) (H.natVal ci) =
      H.pair (H.natVal (Classical.choose hex)) (H.natVal (Classical.choose (Classical.choose_spec
        hex))) := by
    rw [← hfstSh, ← hfstW]; exact hspec
  obtain ⟨hdN, hciN⟩ := H.pair_inj hspecEq
  have hdEq : Classical.choose hex = d := (H.natVal_inj hdN).symm
  have hciEq : Classical.choose (Classical.choose_spec hex) = ci := (H.natVal_inj hciN).symm
  suffices ∀ (d' ci' : Nat) (hd' : d' < decl.types.length) (hci' : ci' <
    decl.types[d'].ctors.length),
      d' = d → ci' = ci →
      let c' := decl.types[d'].ctors[ci']
      let nr' := decodeList H c'.fields.length (H.snd (H.fst w))
      let fs' := unpackFields H M decl v psCanonRev c' nr' fun t ht xs =>
        let entry := (decl.recFieldsOf c')[t]
        let prevRev := nr'.drop (c'.fields.length - entry.1)
        H.rawApp (H.snd w) (H.pair (H.natVal t) (tupleIndicator H M v (prevRev ++
          psCanonRev) entry.2.1 xs))
      let rcs' := (decl.recFieldsOf c').mapIdx fun t entry =>
        let prevRev := nr'.drop (c'.fields.length - entry.1)
        curriedLam H M v (prevRev ++ psCanonRev) entry.2.1 fun ρ' =>
          let xs := canonTele H M v (prevRev ++ psCanonRev) entry.2.1
            (ρ'.take entry.2.1.length).reverse
          let b := H.pair (H.natVal t) (tupleIndicator H M v (prevRev ++ psCanonRev) entry.2.1 xs)
          @dite _ (w = H.pair (H.fst w) (H.snd w) ∧
            H.mem b (branchSet H M decl v psCanonRev (H.fst w)))
            (Classical.propDecidable _)
            (fun hch' => recValidNode H M decl v psCanonRev mns (H.rawApp (H.snd w) b)
              (Acc.inv hacc ⟨H.fst w, H.snd w, b, hch'.1, hch'.2, rfl⟩))
            (fun _ => H.empty)
      foldApps H (mns.getD (decl.minorIdxOf d' ci') H.empty) (fs' ++ rcs') =
        foldApps H (mns.getD (decl.minorIdxOf d ci) H.empty) (fields ++ recCalls) from
    this _ _ _ _ hdEq hciEq
  rintro d' ci' hd' hci' hdeq hcieq
  subst hdeq; subst hcieq
  have hnrDec : decodeList H c.fields.length (H.snd (H.fst w)) = nrRev := by
    rw [hfstW, hsndSh, ← hnr.1]; exact decodeList_encodeList H nrRev
  suffices ∀ (sh fn : H.Val) (nr' : List H.Val), sh = shape → fn = f → nr' = nrRev →
      let fs' := unpackFields H M decl v psCanonRev c nr' fun t ht xs =>
        let entry := (decl.recFieldsOf c)[t]
        let prevRev := nr'.drop (c.fields.length - entry.1)
        H.rawApp fn (H.pair (H.natVal t) (tupleIndicator H M v (prevRev ++
          psCanonRev) entry.2.1 xs))
      let rcs' := (decl.recFieldsOf c).mapIdx fun t entry =>
        let prevRev := nr'.drop (c.fields.length - entry.1)
        curriedLam H M v (prevRev ++ psCanonRev) entry.2.1 fun ρ' =>
          let xs := canonTele H M v (prevRev ++ psCanonRev) entry.2.1
            (ρ'.take entry.2.1.length).reverse
          let b := H.pair (H.natVal t) (tupleIndicator H M v (prevRev ++ psCanonRev) entry.2.1 xs)
          @dite _ (w = H.pair sh fn ∧ H.mem b (branchSet H M decl v psCanonRev sh))
            (Classical.propDecidable _)
            (fun hch' => recValidNode H M decl v psCanonRev mns (H.rawApp fn b)
              (Acc.inv hacc ⟨sh, fn, b, hch'.1, hch'.2, rfl⟩))
            (fun _ => H.empty)
      foldApps H (mns.getD (decl.minorIdxOf d' ci') H.empty) (fs' ++ rcs') =
        foldApps H (mns.getD (decl.minorIdxOf d' ci') H.empty) (fields ++ recCalls) from
    this (H.fst w) (H.snd w) (decodeList H c.fields.length (H.snd (H.fst w))) hfstW hsndW hnrDec
  rintro _ _ _ rfl rfl rfl
  rfl

/-- Round-trip reconstruction: packing the unpacked fields of a `ValidNode.mk` recovers the exact
node `pair (pair (pair d ci) (encodeList nrRev)) f`! -/
theorem packNode_unpackFields {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {M : ConstInterp H} {decl : VInductDecl} {v : Nat → Nat} {psCanonRev : List H.Val}
    {d ci : Nat} (hd : d < decl.types.length) (hci : ci < decl.types[d].ctors.length)
    (hlev : decl.level.eval v ≠ 0) {nrRev : List H.Val} {f : H.Val}
    (hnr : ValidNR H M decl v psCanonRev decl.types[d].ctors[ci] nrRev)
    (hf_eq : f = H.rawLam (branchSetOfCtor H M decl v psCanonRev decl.types[d].ctors[ci] nrRev)
      (H.rawApp f)) :
    let c := decl.types[d].ctors[ci]
    let fields := unpackFields H M decl v psCanonRev c nrRev fun t ht xs =>
      let entry := (decl.recFieldsOf c)[t]
      let prevRev := nrRev.drop (c.fields.length - entry.1)
      H.rawApp f (H.pair (H.natVal t) (tupleIndicator H M v (prevRev ++ psCanonRev) entry.2.1 xs))
    packNode H M decl v psCanonRev d ci c fields =
      H.pair (H.pair (H.pair (H.natVal d) (H.natVal ci)) (encodeList H nrRev)) f := by
  intro c fields
  have hpackNR : packNR H M decl v psCanonRev c fields = nrRev := packNR_unpackFields hnr _
  unfold packNode
  dsimp only
  rw [hpackNR]
  congr 1
  rw [hf_eq]
  unfold packBranch
  dsimp only
  apply rawLam_congr_dom (congrArg (branchSetOfCtor H M decl v psCanonRev c) hpackNR)
  intro b hb
  rw [hpackNR, branchSetOfCtor, mem_listUnion] at hb
  obtain ⟨s, hs, hbs⟩ := hb
  rw [List.mem_mapIdx] at hs
  obtain ⟨t, ht, rfl⟩ := hs
  obtain ⟨g, hg, hbEq⟩ := H.mem_image.mp hbs
  subst hbEq
  have hgDom : H.mem g (branchDom H M v
      (nrRev.drop (c.fields.length - (decl.recFieldsOf c)[t].1) ++ psCanonRev)
      (decl.recFieldsOf c)[t].2.1) := hg
  rw [branchDom, H.mem_sep] at hg
  obtain ⟨_, xs, hxs, rfl⟩ := hg
  have hraw := rawApp_packBranch (H := H) (M := M) (decl := decl) (v := v)
    (psCanonRev := psCanonRev) (c := c) (vals :=
      fields) ht (hpackNR.symm ▸ hxs) (hpackNR.symm ▸ hgDom)
  have hdom : H.mem (H.pair (H.natVal t)
      (tupleIndicator H M v ((packNR H M decl v psCanonRev c fields).drop
        (c.fields.length - (decl.recFieldsOf c)[t].1) ++ psCanonRev)
        (decl.recFieldsOf c)[t].2.1 xs))
      (branchSetOfCtor H M decl v psCanonRev c (packNR H M decl v psCanonRev c fields)) := by
    rw [hpackNR, branchSetOfCtor, mem_listUnion]
    exact ⟨_, List.mem_mapIdx.mpr ⟨t, ht, rfl⟩, H.mem_image.mpr ⟨_, hgDom, rfl⟩⟩
  rw [packBranch, H.rawApp_rawLam hdom] at hraw
  have hpbEq : H.pair (H.natVal t)
      (tupleIndicator H M v ((packNR H M decl v psCanonRev c fields).drop
        (c.fields.length - (decl.recFieldsOf c)[t].1) ++ psCanonRev)
        (decl.recFieldsOf c)[t].2.1 xs) =
      H.pair (H.natVal t)
        (tupleIndicator H M v (nrRev.drop (c.fields.length - (decl.recFieldsOf c)[t].1) ++
          psCanonRev)
          (decl.recFieldsOf c)[t].2.1 xs) := by rw [hpackNR]
  rw [hpbEq] at hraw
  -- Evaluate `fields.getD entry.1 H.empty`!
  obtain ⟨hfi, hocc, hparse⟩ := recFieldsOf_spec decl c t ht
  obtain ⟨t', ht', hfindT, hentryEq⟩ := findRecFieldIdx_spec decl c _ hfi _ _ _ hocc hparse
  have htEq : t' = t := by
    have hnodupInj : ∀ {α : Type _} {l : List α}, l.Nodup →
        ∀ {i j : Nat} (hi : i < l.length) (hj : j < l.length), l[i] = l[j] → i = j := by
      intro α l hnd
      induction l with
      | nil => intro _ _ hi; cases hi
      | cons a rs ih =>
        rw [List.nodup_cons] at hnd
        intro i j hi hj heq
        cases i with
        | zero =>
          cases j with
          | zero => rfl
          | succ m =>
            simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
            exact False.elim (hnd.1 (heq ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hj)))
        | succ m =>
          cases j with
          | zero =>
            simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
            exact False.elim (hnd.1 (heq.symm ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hi)))
          | succ n =>
            simp only [List.getElem_cons_succ] at heq
            exact congrArg Nat.succ (ih hnd.2 (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ
              hj) heq)
    have hndFst : ((decl.recFieldsOf c).map Prod.fst).Nodup := by
      suffices ∀ (base : Nat) (fs : List VExpr),
          (∀ e ∈ VInductDecl.recFieldsOf.go decl base fs, base ≤ e.1) ∧
          ((VInductDecl.recFieldsOf.go decl base fs).map Prod.fst).Nodup from (this 0 c.fields).2
      intro base fs; induction fs generalizing base with
      | nil => exact ⟨fun _ h0 => False.elim (List.not_mem_nil h0), List.nodup_nil⟩
      | cons F rest ih =>
        obtain ⟨hge, hnd⟩ := ih (base + 1)
        have hge' : ∀ e ∈ VInductDecl.recFieldsOf.go decl (base + 1) rest, base ≤ e.1 :=
          fun e he => Nat.le_trans (Nat.le_succ _) (hge e he)
        have hnm : base ∉ (VInductDecl.recFieldsOf.go decl (base + 1) rest).map Prod.fst := by
          intro hm; obtain ⟨e, he, hE⟩ := List.mem_map.mp hm; have := hge e he; omega
        simp only [VInductDecl.recFieldsOf.go]
        by_cases hF : decl.hasIndOcc F = true
        · rw [ite_eq_left hF]
          cases decl.parseRecField base F with
          | none => exact ⟨hge', hnd⟩
          | some _ =>
            refine ⟨fun e he => ?_, List.nodup_cons.mpr ⟨hnm, hnd⟩⟩
            rcases List.mem_cons.mp he with rfl | htl
            · exact Nat.le_refl _
            · exact hge' e htl
        · rw [ite_eq_right hF]; exact ⟨hge', hnd⟩
    exact hnodupInj hndFst (by simp [ht']) (by simp [ht]) (by simp [congrArg Prod.fst hentryEq])
  subst htEq
  have hfl : (decl.recFieldsOf c)[t'].1 < fields.length := by rw [unpackFields_length]; exact hfi
  have hfieldVal : fields.getD (decl.recFieldsOf c)[t'].1 H.empty =
      curriedLam H M v (nrRev.drop (c.fields.length - (decl.recFieldsOf c)[t'].1) ++ psCanonRev)
        (decl.recFieldsOf c)[t'].2.1 fun ρ' =>
        let xs' := canonTele H M v (nrRev.drop (c.fields.length - (decl.recFieldsOf c)[t'].1) ++
          psCanonRev)
          (decl.recFieldsOf c)[t'].2.1 (ρ'.take (decl.recFieldsOf c)[t'].2.1.length).reverse
        H.rawApp f (H.pair (H.natVal t') (tupleIndicator H M v
          (nrRev.drop (c.fields.length - (decl.recFieldsOf c)[t'].1) ++ psCanonRev)
          (decl.recFieldsOf c)[t'].2.1 xs')) := by
    rw [List.getD, List.getElem?_eq_getElem hfl, Option.getD_some]
    simp only [fields, unpackFields, List.getElem_map, List.getElem_range]
    have hgetF : c.fields.getD (decl.recFieldsOf c)[t'].1 (.sort .zero) =
      c.fields[(decl.recFieldsOf c)[t'].1] := by
      rw [List.getD, List.getElem?_eq_getElem hfi, Option.getD_some]
    rw [hgetF, ite_eq_left hocc, ite_eq_right hlev, hfindT]
    dsimp only; rw [dite_eq_left ht']
  have hxs' : IsCanonTuple H M v
      (nrRev.drop (c.fields.length - (decl.recFieldsOf c)[t'].1) ++ psCanonRev)
      (decl.recFieldsOf c)[t'].2.1 xs := by
    simpa [List.get_eq_getElem] using hxs
  have hfold : foldApps H (fields.getD (decl.recFieldsOf c)[t'].1 H.empty) xs =
      H.rawApp f (H.pair (H.natVal t') (tupleIndicator H M v
        (nrRev.drop (c.fields.length - (decl.recFieldsOf c)[t'].1) ++ psCanonRev)
        (decl.recFieldsOf c)[t'].2.1 xs)) := by
    rw [hfieldVal, foldApps_curriedLam H M v hxs'.1]
    have htk : ((xs.reverse ++ (nrRev.drop (c.fields.length - (decl.recFieldsOf c)[t'].1) ++
      psCanonRev)).take
        (decl.recFieldsOf c)[t'].2.1.length).reverse = xs := by
      rw [← hxs'.1.length_left, take_reverse_append_len]
    dsimp only; rw [htk, ← hxs'.2]
  exact hraw.trans hfold

/-! ## 2. Structural Recursion Soundness (`recValidNode_sEq`, `recPropNode_sEq`,
    `propNode_smallElim_true`) -/

/-- Helper: extract `VTelescopeWFB` on `c.fields` from `VCtorFieldsWFB`. -/
theorem vCtorFieldsWFB_to_tele {InBound : Nat → Prop} {bud : VBudget} {decl : VInductDecl}
    {env : VEnv} {v : Nat → Nat} :
    ∀ {fi : Nat} {Γ fs : List VExpr} {ss : List VLevel},
      VCtorFieldsWFB InBound bud decl env v fi Γ fs ss →
      VTelescopeWFB InBound bud env decl.uvars v Γ fs
  | _, _, _, _, .nil => .nil
  | _, _, _, _, .cons _ _ hBs hF _ hrest => .cons hBs hF (vCtorFieldsWFB_to_tele hrest)

/-- Helper for `recField_recArgs_sound`: peels `SemTyped` through `foralls`/`apps` to obtain
`TeleRel` on `recIdxs` between `(fsX, psX, xsX)` and `(prevRev, psCanon, xsCan)`. -/
private theorem recField_recArgs_peelApps {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud : VBudget} {env : VEnv} {M : ConstInterp H} {decl : VInductDecl}
    {okInd : List Nat → Prop} {us : List Nat}
    (huses : EnvUsesOnlyDeclared env)
    (hwfb : InductWFB InBound bud env decl okInd)
    (hlen : us.length = decl.uvars) (hok : okInd us)
    {c : VInductCtor} {entry : Nat × List VExpr × Nat × List VExpr}
    {ps1 prevRev psCanon xsCan fsX psX xsX : List H.Val} {s : VLevel}
    (hfi : entry.1 < c.fields.length)
    (hjLt : entry.2.2.1 < decl.types.length)
    (hRecArgsNo : ∀ e ∈ entry.2.1, decl.hasIndOcc e = false)
    (hRecIdxsLen : entry.2.2.2.length = decl.types[entry.2.2.1].indices.length)
    (hRecIdxsNo : ∀ e ∈ entry.2.2.2, decl.hasIndOcc e = false)
    (hcl1 : (decl.addIndTypes env).Closed)
    (hMtot : EnvModel H (addIndTypesBudget bud decl okInd) (decl.addIndTypes env)
      (addIndTypesInterp H M decl (totalFamilyXAt H M decl)))
    (hPwf : VTelescopeWFB InBound bud env decl.uvars (fun i => us.getD i 0) [] decl.params)
    (hBs : InBound (s.eval (fun i => us.getD i 0)))
    (hps1Len : ps1.length = decl.params.length)
    (hpsCanonDef : psCanon = canonTele H M (fun i => us.getD i 0) [] decl.params ps1)
    (hprevLen : prevRev.length = entry.1)
    (hCanLen : xsCan.length = entry.2.1.length)
    (hfsXlen : fsX.length = c.fields.length)
    (hpsXlen : psX.length = decl.params.length)
    (hsemX : SemTyped H (decl.addIndTypes env)
      (addIndTypesInterp H M decl (totalFamilyXAt H M decl))
      (fun i => us.getD i 0) ((fsX.take entry.1).reverse ++ psX.reverse)
      (prevRev ++ psCanon.reverse)
      (ctxTypes H (addIndTypesInterp H M decl (totalFamilyXAt H M decl))
        (fun i => us.getD i 0) ((c.fields.take entry.1).reverse ++ decl.params.reverse)
        ((fsX.take entry.1).reverse ++ psX.reverse))
      (VExpr.foralls entry.2.1 (VExpr.apps (.const decl.types[entry.2.2.1].name decl.indLvls)
        (VExpr.bvars decl.numParams (entry.1 + entry.2.1.length) ++ entry.2.2.2)))
      (H.USetoid (s.eval (fun i => us.getD i 0)) hBs))
    (hxsX : TeleRel H M (fun i => us.getD i 0) ((fsX.take entry.1).reverse ++ psX.reverse)
      (prevRev ++ psCanon.reverse) entry.2.1 xsX xsCan) :
    let v := fun i => us.getD i 0
    TeleRel H M v psX.reverse psCanon.reverse decl.types[entry.2.2.1].indices
      (entry.2.2.2.map (evalExpr H M v (xsX.reverse ++ (fsX.take entry.1).reverse ++ psX.reverse)))
      (entry.2.2.2.map (evalExpr H M v (xsCan.reverse ++ prevRev ++ psCanon.reverse))) := by
  intro v
  let M_tot := addIndTypesInterp H M decl (totalFamilyXAt H M decl)
  let env1 := decl.addIndTypes env
  let bud1 := addIndTypesBudget bud decl okInd
  have hxsXtot : TeleRel H M_tot v ((fsX.take entry.1).reverse ++ psX.reverse)
      (prevRev ++ psCanon.reverse) entry.2.1 xsX xsCan :=
    teleRel_congr_M (fun e he ρ =>
      (evalExpr_addIndTypesInterp_noOcc v ρ (hRecArgsNo e he)).symm) hxsX
  have hbodyX : ∃ ρT' T_b,
      (∃ y0 y1, H.mem y0 (H.car T_b) ∧ H.mem y1 (H.car T_b) ∧ ¬ H.sEq T_b y0 y1) ∧
      SemTyped H env1 M_tot v (xsX.reverse ++ (fsX.take entry.1).reverse ++ psX.reverse)
        (xsCan.reverse ++ prevRev ++ psCanon.reverse) ρT'
        (VExpr.apps (.const decl.types[entry.2.2.1].name decl.indLvls)
          (VExpr.bvars decl.numParams (entry.1 + entry.2.1.length) ++ entry.2.2.2)) T_b := by
    suffices ∀ (ts : List VExpr) (body : VExpr) (ρ1 ρ2 ρT : List H.Val) (T : H.Val),
        (∃ y0 y1, H.mem y0 (H.car T) ∧ H.mem y1 (H.car T) ∧ ¬ H.sEq T y0 y1) →
        SemTyped H env1 M_tot v ρ1 ρ2 ρT (VExpr.foralls ts body) T →
        ∀ (ys1 ys2 : List H.Val), TeleRel H M_tot v ρ1 ρ2 ts ys1 ys2 →
          ∃ ρT' T_b,
            (∃ y0 y1, H.mem y0 (H.car T_b) ∧ H.mem y1 (H.car T_b) ∧ ¬ H.sEq T_b y0 y1) ∧
            SemTyped H env1 M_tot v (ys1.reverse ++ ρ1) (ys2.reverse ++ ρ2) ρT' body T_b by
      obtain ⟨ρT', T_b, h2b, hb⟩ := this entry.2.1 _ _ _ _ _ (uSetoid_two_distinct hBs) hsemX
        xsX xsCan hxsXtot
      exact ⟨ρT', T_b, h2b, by rwa [List.append_assoc, List.append_assoc]⟩
    intro ts; induction ts with
    | nil => intro body ρ1 ρ2 ρT T h2T hs ys1 ys2 hys; cases hys; exact ⟨ρT, T, h2T, hs⟩
    | cons A rs ihs =>
      intro body ρ1 ρ2 ρT T _ ⟨_, _, hB⟩ ys1 ys2 hys
      cases hys with
      | cons _ _ hy htl =>
        obtain ⟨T_B, h2B, hTB⟩ := hB _ _ hy
        obtain ⟨ρT', T_b, h2b, hb⟩ := ihs body _ _ _ T_B h2B hTB _ _ htl
        exact ⟨ρT', T_b, h2b, by simpa [List.reverse_cons, List.append_assoc] using hb⟩
  obtain ⟨ρT', T_b, h2b, hb⟩ := hbodyX
  have hIwfJ := (hwfb.ok_valid us hlen hok).2.2.1 decl.types[entry.2.2.1] (List.getElem_mem hjLt)
  have hJwf_comb : VTelescopeWFB InBound bud1 env1 decl.uvars v []
      (decl.params ++ decl.types[entry.2.2.1].indices) :=
    vTelescopeWFB_append (vTelescopeWFB_addIndTypes hwfb.wf hPwf)
      (by have h := vTelescopeWFB_addIndTypes (okInd := okInd) hwfb.wf hIwfJ; rwa [List.append_nil])
  have hLookupJ := addIndTypes_lookup_getElem hwfb.wf hjLt
  have hlevB : InBound (decl.level.eval v) := (hwfb.ok_valid us hlen hok).1
  have hIndTyEq : ∀ ρ,
    evalExpr H M_tot v ρ ((decl.indTypeExpr decl.types[entry.2.2.1]).instL decl.indLvls) =
      curriedPi H M_tot v [] (decl.params ++ decl.types[entry.2.2.1].indices)
        (fun _ => H.USetoid (decl.level.eval v) hlevB) := fun ρ => by
    have hwfInd := hcl1.1 _ _ hLookupJ
    have hcl0 := evalExpr_closedN H M_tot v (ρ := []) (ρ' := ρ)
      (VExpr.closedN_instL (ls := decl.indLvls) hwfInd.2)
    simp only [List.nil_append] at hcl0
    rw [hcl0, evalExpr_instL]
    have hlId : evalExpr H M_tot (fun i => (decl.indLvls.getD i .zero).eval v) []
        (decl.indTypeExpr decl.types[entry.2.2.1]) =
          evalExpr H M_tot v [] (decl.indTypeExpr decl.types[entry.2.2.1]) :=
      evalExpr_levelWF H M_tot hwfInd.1 (fun i hi => by
        simp only [VInductDecl.indLvls, VLevel.params, List.getD, List.getElem?_map,
          List.getElem?_range hi, Option.map_some, Option.getD_some, VLevel.eval]) []
    rw [hlId]; unfold VInductDecl.indTypeExpr; rw [evalExpr_foralls]
    suffices ∀ (ts : List VExpr) (ρ0 : List H.Val),
        curriedPi H M_tot v ρ0 ts (fun ρ' => evalExpr H M_tot v ρ' (.sort decl.level)) =
        curriedPi H M_tot v ρ0 ts (fun _ => H.USetoid (decl.level.eval v) hlevB) from
      this (decl.params ++ decl.types[entry.2.2.1].indices) []
    intro ts; induction ts with
    | nil => intro ρ0; exact evalExpr_sort_inBound H M_tot v ρ0 decl.level hlevB
    | cons _ _ ih0 => intro ρ0; simp only [curriedPi]; congr 1; funext x; exact ih0 (x :: ρ0)
  have hcurS : H.IsSetoid (curriedPi H M_tot v [] (decl.params ++ decl.types[entry.2.2.1].indices)
      (fun _ => H.USetoid (decl.level.eval v) hlevB)) := by
    have hmemJ : decl.indNames.contains decl.types[entry.2.2.1].name = true :=
      List.contains_iff_mem.mpr (List.mem_map.mpr ⟨decl.types[entry.2.2.1], List.getElem_mem hjLt,
        rfl⟩)
    have hokJ : bud1.okConst decl.types[entry.2.2.1].name us := by
      dsimp only [bud1, addIndTypesBudget]; rw [ite_eq_left hmemJ]; exact hok
    obtain ⟨hS, _⟩ := hMtot.consts_ok decl.types[entry.2.2.1].name _ us hLookupJ hlen hokJ
    have h0 := hIndTyEq []
    rw [evalExpr_instL] at h0
    have hlId : evalExpr H M_tot (fun i => (decl.indLvls.getD i .zero).eval v) []
        (decl.indTypeExpr decl.types[entry.2.2.1]) =
          evalExpr H M_tot v [] (decl.indTypeExpr decl.types[entry.2.2.1]) :=
      evalExpr_levelWF H M_tot (hcl1.1 _ _ hLookupJ).1 (fun i hi => by
        simp only [VInductDecl.indLvls, VLevel.params, List.getD, List.getElem?_map,
          List.getElem?_range hi, Option.map_some, Option.getD_some, VLevel.eval]) []
    rw [hlId] at h0; rwa [← h0]
  have hfTy : ∀ T_f, SemTyped H env1 M_tot v
      (xsX.reverse ++ (fsX.take entry.1).reverse ++ psX.reverse)
      (xsCan.reverse ++ prevRev ++ psCanon.reverse) ρT'
      (.const decl.types[entry.2.2.1].name decl.indLvls) T_f →
      T_f = curriedPi H M_tot v [] (decl.params ++ decl.types[entry.2.2.1].indices)
        (fun _ => H.USetoid (decl.level.eval v) hlevB) := fun T_f hsf => by
    simp only [SemTyped] at hsf
    rw [hLookupJ] at hsf
    exact hsf.trans (hIndTyEq [])
  have hargsLen : (VExpr.bvars decl.numParams (entry.1 + entry.2.1.length) ++ entry.2.2.2).length =
      (decl.params ++ decl.types[entry.2.2.1].indices).length := by
    rw [List.length_append, bvars_length, List.length_append]
    exact congrArg (decl.params.length + ·) hRecIdxsLen
  have hAppsTele := semTyped_apps_teleRel hcl1 hMtot hargsLen hJwf_comb .nil hb hfTy hcurS h2b
  have htkX : (fsX.take entry.1).length = entry.1 := by
    rw [List.length_take, hfsXlen]; exact Nat.min_eq_left (Nat.le_of_lt hfi)
  have hpsCanLen : psCanon.length = decl.params.length := by
    rw [hpsCanonDef]; exact canonTele_length H M v [] decl.params ps1 hps1Len
  have hbvs1 : (VExpr.bvars decl.numParams (entry.1 + entry.2.1.length)).map
      (evalExpr H M_tot v (xsX.reverse ++ (fsX.take entry.1).reverse ++ psX.reverse)) = psX := by
    have htl : (xsX.reverse ++ (fsX.take entry.1).reverse).length = entry.1 + entry.2.1.length := by
      rw [List.length_append, List.length_reverse, List.length_reverse, hxsX.length_left,
        htkX, Nat.add_comm]
    have htotLen : (xsX.reverse ++ (fsX.take entry.1).reverse ++ psX.reverse).length =
        (entry.1 + entry.2.1.length) + decl.numParams := by
      rw [List.length_append, htl, List.length_reverse, hpsXlen]; rfl
    rw [evalExpr_bvars H M_tot v _ decl.numParams (entry.1 + entry.2.1.length) (by omega),
      List.drop_left' htl,
      List.take_of_length_le (by rw [List.length_reverse, hpsXlen]; exact Nat.le_refl _),
      List.reverse_reverse]
  have hbvs2 : (VExpr.bvars decl.numParams (entry.1 + entry.2.1.length)).map
      (evalExpr H M_tot v (xsCan.reverse ++ prevRev ++ psCanon.reverse)) = psCanon := by
    have htl : (xsCan.reverse ++ prevRev).length = entry.1 + entry.2.1.length := by
      rw [List.length_append, List.length_reverse, hCanLen, hprevLen, Nat.add_comm]
    have htotLen : (xsCan.reverse ++ prevRev ++ psCanon.reverse).length =
        (entry.1 + entry.2.1.length) + decl.numParams := by
      rw [List.length_append, htl, List.length_reverse, hpsCanLen]; rfl
    rw [evalExpr_bvars H M_tot v _ decl.numParams (entry.1 + entry.2.1.length) (by omega),
      List.drop_left' htl,
      List.take_of_length_le (by rw [List.length_reverse, hpsCanLen]; exact Nat.le_refl _),
      List.reverse_reverse]
  rw [List.map_append, List.map_append, hbvs1, hbvs2] at hAppsTele
  obtain ⟨p1, p2, q1, q2, hsp1, hsp2, hp12, hIdxsRelTot⟩ := hAppsTele.split_append
  have hp1eq : p1 = psX := (List.append_inj_left hsp1 (by rw [hp12.length_left, hpsXlen])).symm
  have hp2eq : p2 = psCanon :=
    (List.append_inj_left hsp2 (by rw [hp12.length_right, hpsCanLen])).symm
  have hq1eq : q1 = entry.2.2.2.map (evalExpr H M_tot v (xsX.reverse ++
    (fsX.take entry.1).reverse ++ psX.reverse)) := by
    rw [hp1eq] at hsp1; exact (List.append_cancel_left hsp1).symm
  have hq2eq : q2 = entry.2.2.2.map (evalExpr H M_tot v (xsCan.reverse ++ prevRev ++
    psCanon.reverse)) := by
    rw [hp2eq] at hsp2; exact (List.append_cancel_left hsp2).symm
  rw [hp1eq, hp2eq, hq1eq, hq2eq, List.append_nil, List.append_nil] at hIdxsRelTot
  have hItJIndNo := decl_indices_hasIndOcc_false huses hwfb.wf decl.types[entry.2.2.1]
    (List.getElem_mem hjLt)
  have h1 := teleRel_congr_M (fun e he ρ =>
    evalExpr_addIndTypesInterp_noOcc v ρ (hItJIndNo e he)) hIdxsRelTot
  have hm1 : entry.2.2.2.map (evalExpr H M_tot v (xsX.reverse ++ (fsX.take entry.1).reverse ++
    psX.reverse)) =
      entry.2.2.2.map (evalExpr H M v (xsX.reverse ++ (fsX.take entry.1).reverse ++ psX.reverse)) :=
    List.map_congr_left fun e he => evalExpr_addIndTypesInterp_noOcc v _ (hRecIdxsNo e he)
  have hm2 : entry.2.2.2.map (evalExpr H M_tot v (xsCan.reverse ++ prevRev ++ psCanon.reverse)) =
      entry.2.2.2.map (evalExpr H M v (xsCan.reverse ++ prevRev ++ psCanon.reverse)) :=
    List.map_congr_left fun e he => evalExpr_addIndTypesInterp_noOcc v _ (hRecIdxsNo e he)
  rwa [hm1, hm2] at h1

/-- Helper: `recArgs` is respectful and setoid-valued over `(fs.take r).reverse ++ ps.reverse`
from `VCtorFieldsWFB` + `DefEqSubtermOk`! -/
theorem recField_recArgs_sound {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud : VBudget} {env : VEnv} {M : ConstInterp H} {decl : VInductDecl}
    {okInd : List Nat → Prop} {us : List Nat}
    (hcl : env.Closed) (huses : EnvUsesOnlyDeclared env) (hM : EnvModel H bud env M)
    (hsub : DefEqSubtermOk H bud env M)
    (hwfb : InductWFB InBound bud env decl okInd)
    (hlen : us.length = decl.uvars) (hok : okInd us)
    {d : Nat} (hd : d < decl.types.length) {ci : Nat} (hci : ci < decl.types[d].ctors.length)
    {t : Nat} (ht : t < (decl.recFieldsOf decl.types[d].ctors[ci]).length)
    {ps1 ps2 fs1 fs2 : List H.Val}
    (hps : TeleRel H M (fun i => us.getD i 0) [] [] decl.params ps1 ps2)
    (hfs : TeleRel H (addIndTypesInterp H M decl (indFamilyX H M decl))
      (fun i => us.getD i 0) ps1.reverse ps2.reverse decl.types[d].ctors[ci].fields fs1 fs2) :
    let v := fun i => us.getD i 0
    let c := decl.types[d].ctors[ci]
    let entry := (decl.recFieldsOf c)[t]
    let psCanon := canonTele H M v [] decl.params ps1
    let nrRev := packNR H M decl v psCanon.reverse c fs1
    let prevRev := nrRev.drop (c.fields.length - entry.1)
    (∀ (i : Nat) (hi : i < entry.2.1.length) (xs1 xs2 : List H.Val),
      TeleRel H M v ((fs1.take entry.1).reverse ++ ps1.reverse)
        ((fs2.take entry.1).reverse ++ ps2.reverse) (entry.2.1.take i) xs1 xs2 →
      evalExpr H M v (xs1.reverse ++ (fs1.take entry.1).reverse ++ ps1.reverse) entry.2.1[i] =
        evalExpr H M v (xs2.reverse ++ (fs2.take entry.1).reverse ++ ps2.reverse) entry.2.1[i] ∧
      evalExpr H M v (xs1.reverse ++ (fs1.take entry.1).reverse ++ ps1.reverse) entry.2.1[i] =
        evalExpr H M v (xs2.reverse ++ prevRev ++ psCanon.reverse) entry.2.1[i] ∧
      H.IsSetoid (evalExpr H M v (xs1.reverse ++ (fs1.take entry.1).reverse ++
        ps1.reverse) entry.2.1[i])) ∧
    (∀ (xs1 xs2 : List H.Val),
      TeleRel H M v ((fs1.take entry.1).reverse ++ ps1.reverse)
        ((fs2.take entry.1).reverse ++ ps2.reverse) entry.2.1 xs1 xs2 →
      let xsCan := canonTele H M v (prevRev ++ psCanon.reverse) entry.2.1 xs1
      let j := entry.2.2.1
      let itJ := decl.types.getD j ⟨.anonymous, [], []⟩
      IsCanonTuple H M v (prevRev ++ psCanon.reverse) entry.2.1 xsCan ∧
      xsCan = canonTele H M v (prevRev ++ psCanon.reverse) entry.2.1 xs2 ∧
      TeleRel H M v ps1.reverse psCanon.reverse itJ.indices
        (entry.2.2.2.map (evalExpr H M v (xs1.reverse ++ (fs1.take entry.1).reverse ++
          ps1.reverse)))
        (entry.2.2.2.map (evalExpr H M v (xsCan.reverse ++ prevRev ++ psCanon.reverse))) ∧
      TeleRel H M v ps2.reverse psCanon.reverse itJ.indices
        (entry.2.2.2.map (evalExpr H M v (xs2.reverse ++ (fs2.take entry.1).reverse ++
          ps2.reverse)))
        (entry.2.2.2.map (evalExpr H M v (xsCan.reverse ++ prevRev ++ psCanon.reverse))) ∧
      H.sEq (indFamilyX H M decl j us ps1.reverse
          (entry.2.2.2.map (evalExpr H M v (xs1.reverse ++ (fs1.take entry.1).reverse ++
            ps1.reverse))).reverse)
        (foldApps H (fs1.getD entry.1 H.empty) xs1)
        (foldApps H (fs2.getD entry.1 H.empty) xs2)) := by
  intro v c entry psCanon nrRev prevRev
  let M_ind := addIndTypesInterp H M decl (indFamilyX H M decl)
  let M_tot := addIndTypesInterp H M decl (totalFamilyXAt H M decl)
  let env1 := decl.addIndTypes env
  let bud1 := addIndTypesBudget bud decl okInd
  have hcl1 : env1.Closed := VInductDecl.closed_addIndTypes hcl hwfb.wf.synth_closed
  have hMtot : EnvModel H bud1 env1 M_tot := envModel_addIndTypes_totalAt hcl huses hM hwfb
  have hsub1 : DefEqSubtermOk H bud1 env1 M_tot := defEqSubtermOk_addIndTypes huses hwfb.wf hsub
  obtain ⟨hfi, _, hparse⟩ := recFieldsOf_spec decl c t ht
  obtain ⟨hjLt, hRecArgsNo, hFeq, hRecIdxsLen, hRecIdxsNo⟩ := parseRecField_spec hparse
  have hPwf := (hwfb.ok_valid us hlen hok).2.1
  have hParamsNo := decl_params_hasIndOcc_false huses hwfb.wf
  have hpsCanonEq : canonTele H M v [] decl.params ps2 = psCanon :=
    (canonTele_eq_of_teleRel hps).symm
  have hpsCanonRel1 : TeleRel H M v [] [] decl.params ps1 psCanon :=
    teleRel_canonTele (fun i hi ys1 ys2 hys => (hPwf.sound hcl hM i hi .nil hys).1) hps
  have hpsCanonRel2 : TeleRel H M v [] [] decl.params ps2 psCanon :=
    hpsCanonEq ▸ teleRel_canonTele (fun i hi ys1 ys2 hys =>
      (hPwf.sound hcl hM i hi .nil hys).1) hps.symm
  have hctorsWfb := (hwfb.ok_valid us hlen hok).2.2.2 decl.types[d] (List.getElem_mem hd)
    c (List.getElem_mem hci)
  have hctxPInd : CtxRel H M_ind v decl.params.reverse ([] ++ ps1.reverse) ([] ++ ps2.reverse) := by
    have h0 := (teleRel_congr_M (M1 := M) (M2 := M_ind) (fun e he ρ =>
      (evalExpr_addIndTypesInterp_noOcc v ρ (hParamsNo e he)).symm) hps).toCtxRel .nil
    simpa [List.append_nil] using h0
  have hctxPTot1 : CtxRel H M_tot v decl.params.reverse ([] ++ ps1.reverse) ([] ++
    psCanon.reverse) := by
    have h0 := (teleRel_congr_M (M1 := M) (M2 := M_tot) (fun e he ρ =>
      (evalExpr_addIndTypesInterp_noOcc v ρ (hParamsNo e he)).symm) hpsCanonRel1).toCtxRel .nil
    simpa [List.append_nil] using h0
  have hctxPTot2 : CtxRel H M_tot v decl.params.reverse ([] ++ ps2.reverse) ([] ++
    psCanon.reverse) := by
    have h0 := (teleRel_congr_M (M1 := M) (M2 := M_tot) (fun e he ρ =>
      (evalExpr_addIndTypesInterp_noOcc v ρ (hParamsNo e he)).symm) hpsCanonRel2).toCtxRel .nil
    simpa [List.append_nil] using h0
  have hpack := ctorFields_pack_indep hcl huses hM hwfb hlen hok hps
    0 decl.params.reverse c.fields c.fieldSorts hctorsWfb.1
    [] [] [] rfl rfl rfl hctxPInd hctxPTot1 hctxPTot2 fs1 fs2 (by simpa using hfs)
  have hnrLen : nrRev.length = c.fields.length := by
    have h := packNRAux_length H M decl v psCanon.reverse c.fields fs1 [] hfs.length_left
    simpa [nrRev, packNR] using h
  have htot1 : CtxRel H M_tot v (c.fields.reverse ++ decl.params.reverse)
      (fs1.reverse ++ ps1.reverse) (nrRev ++ psCanon.reverse) := by
    have h := hpack.2.1; rw [List.append_nil] at h; exact h
  have htot2 : CtxRel H M_tot v (c.fields.reverse ++ decl.params.reverse)
      (fs2.reverse ++ ps2.reverse) (nrRev ++ psCanon.reverse) := by
    have h := hpack.2.2.1; rw [← hpack.1, List.append_nil] at h; exact h
  have hdropCtx : (c.fields.reverse ++ decl.params.reverse).drop (c.fields.length - entry.1) =
      (c.fields.take entry.1).reverse ++ decl.params.reverse := by
    rw [List.drop_append_of_le_length (by simp), List.drop_reverse,
      Nat.sub_sub_self (Nat.le_of_lt hfi)]
  have hfl1 : fs1.length = c.fields.length := hfs.length_left
  have hfl2 : fs2.length = c.fields.length := hfs.length_right
  have hdrop1 : (fs1.reverse ++ ps1.reverse).drop (c.fields.length - entry.1) =
      (fs1.take entry.1).reverse ++ ps1.reverse := by
    rw [List.drop_append_of_le_length (by rw [List.length_reverse, hfl1]; exact Nat.sub_le _ _),
      List.drop_reverse, hfl1, Nat.sub_sub_self (Nat.le_of_lt hfi)]
  have hdrop2 : (fs2.reverse ++ ps2.reverse).drop (c.fields.length - entry.1) =
      (fs2.take entry.1).reverse ++ ps2.reverse := by
    rw [List.drop_append_of_le_length (by rw [List.length_reverse, hfl2]; exact Nat.sub_le _ _),
      List.drop_reverse, hfl2, Nat.sub_sub_self (Nat.le_of_lt hfi)]
  have hdropNR : (nrRev ++ psCanon.reverse).drop (c.fields.length - entry.1) =
      prevRev ++ psCanon.reverse :=
    List.drop_append_of_le_length (by rw [hnrLen]; exact Nat.sub_le _ _)
  have htot1_fi : CtxRel H M_tot v ((c.fields.take entry.1).reverse ++ decl.params.reverse)
      ((fs1.take entry.1).reverse ++ ps1.reverse) (prevRev ++ psCanon.reverse) := by
    have h := ctxRel_drop (n := c.fields.length - entry.1) htot1
    rwa [hdropCtx, hdrop1, hdropNR] at h
  have htot2_fi : CtxRel H M_tot v ((c.fields.take entry.1).reverse ++ decl.params.reverse)
      ((fs2.take entry.1).reverse ++ ps2.reverse) (prevRev ++ psCanon.reverse) := by
    have h := ctxRel_drop (n := c.fields.length - entry.1) htot2
    rwa [hdropCtx, hdrop2, hdropNR] at h
  obtain ⟨_, hBs, hFty⟩ := vCtorFieldsWFB_getElem hctorsWfb.1 entry.1 hfi
  have hsem1 := (hFty.semTyped hcl1 hMtot hsub1 htot1_fi).1
  have hsem2 := (hFty.semTyped hcl1 hMtot hsub1 htot2_fi).1
  rw [evalExpr_sort_inBound H M_tot v _ _ hBs, hFeq] at hsem1 hsem2
  -- Generic domain extraction from `SemTyped (VExpr.foralls ts body)`!
  have hDomGen : ∀ (ts : List VExpr) (body : VExpr) (ρ1 ρ1' ρ2 ρT : List H.Val) (T : H.Val),
      (∀ e ∈ ts, decl.hasIndOcc e = false) →
      SemTyped H env1 M_tot v ρ1 ρ2 ρT (VExpr.foralls ts body) T →
      ∀ (i : Nat) (hi : i < ts.length) (xs1 xs2 : List H.Val),
        TeleRel H M v ρ1 ρ1' (ts.take i) xs1 xs2 →
        evalExpr H M v (xs1.reverse ++ ρ1) ts[i] = evalExpr H M v (xs2.reverse ++ ρ2) ts[i] ∧
        H.IsSetoid (evalExpr H M v (xs1.reverse ++ ρ1) ts[i]) := by
    intro ts; induction ts with
    | nil => intro _ _ _ _ _ _ _ _ i hi; cases hi
    | cons A rs ihs =>
      intro body ρ1 ρ1' ρ2 ρT T hno ⟨hAeq, hAS, hB⟩ i hi xs1 xs2 hxs
      have hAno := hno A List.mem_cons_self
      rw [evalExpr_addIndTypesInterp_noOcc v ρ1 hAno,
        evalExpr_addIndTypesInterp_noOcc v ρ2 hAno] at hAeq
      rw [evalExpr_addIndTypesInterp_noOcc v ρ1 hAno] at hAS
      cases i with
      | zero => cases hxs; exact ⟨hAeq, hAS⟩
      | succ k =>
        cases hxs with
        | cons _ _ hx12 htl =>
          obtain ⟨T_B, _, hTB⟩ := hB _ _ (by rwa [evalExpr_addIndTypesInterp_noOcc v ρ1 hAno])
          have h1 := ihs body _ _ _ _ T_B (fun e he => hno e (List.mem_cons_of_mem _ he))
            hTB k (Nat.lt_of_succ_lt_succ hi) _ _ htl
          simpa [List.reverse_cons, List.append_assoc] using h1
  have hDom12 : ∀ (i : Nat) (hi : i < entry.2.1.length) (xs1 xs2 : List H.Val),
      TeleRel H M v ((fs1.take entry.1).reverse ++ ps1.reverse)
        ((fs2.take entry.1).reverse ++ ps2.reverse) (entry.2.1.take i) xs1 xs2 →
      evalExpr H M v (xs1.reverse ++ (fs1.take entry.1).reverse ++ ps1.reverse) entry.2.1[i] =
        evalExpr H M v (xs2.reverse ++ (fs2.take entry.1).reverse ++ ps2.reverse) entry.2.1[i] ∧
      evalExpr H M v (xs1.reverse ++ (fs1.take entry.1).reverse ++ ps1.reverse) entry.2.1[i] =
        evalExpr H M v (xs2.reverse ++ prevRev ++ psCanon.reverse) entry.2.1[i] ∧
      H.IsSetoid (evalExpr H M v (xs1.reverse ++ (fs1.take entry.1).reverse ++
        ps1.reverse) entry.2.1[i]) := by
    intro i hi xs1 xs2 hxs
    have h1 := hDomGen entry.2.1 _ _ _ _ _ _ hRecArgsNo hsem1 i hi xs1 xs2 hxs
    have h2 := hDomGen entry.2.1 _ _ _ _ _ _ hRecArgsNo hsem2 i hi xs2 xs2 hxs.symm.refl_left
    exact ⟨by simpa [List.append_assoc] using h1.1.trans h2.1.symm,
      by simpa [List.append_assoc] using h1.1,
      by simpa [List.append_assoc] using h1.2⟩
  refine ⟨hDom12, fun xs1 xs2 hxs => ?_⟩
  -- Build cross `TeleRel` from `fs1/fs2` to `prevRev`!
  have hCross1 : ∀ (ys1 ys2 : List H.Val),
      TeleRel H M v ((fs1.take entry.1).reverse ++ ps1.reverse)
        ((fs2.take entry.1).reverse ++ ps2.reverse) entry.2.1 ys1 ys2 →
      TeleRel H M v ((fs1.take entry.1).reverse ++ ps1.reverse)
        (prevRev ++ psCanon.reverse) entry.2.1 ys1 ys2 := by
    intro ys1 ys2 hys
    suffices ∀ (k : Nat) (hk : k ≤ entry.2.1.length),
        TeleRel H M v ((fs1.take entry.1).reverse ++ ps1.reverse)
          (prevRev ++ psCanon.reverse) (entry.2.1.take k) (ys1.take k) (ys2.take k) by
      have h := this entry.2.1.length (Nat.le_refl _)
      rwa [List.take_length, List.take_of_length_le (Nat.le_of_eq hys.length_left),
        List.take_of_length_le (Nat.le_of_eq hys.length_right)] at h
    intro k; induction k with
    | zero => intro _; exact .nil
    | succ r ihr =>
      intro hr
      have hprev := ihr (Nat.le_of_lt hr)
      have hdom := hDomGen entry.2.1 _ _ _ _ _ _ hRecArgsNo hsem1 r hr (ys1.take r) (ys2.take r)
        (teleRel_take hys)
      obtain ⟨_, hxr⟩ := teleRel_getElem_sEq hys r hr
      have hx1r : ys1.getD r H.empty = ys1[r]'(by rw [hys.length_left]; exact hr) := by
        rw [List.getD, List.getElem?_eq_getElem (by rw [hys.length_left]; exact hr),
          Option.getD_some]
      have hx2r : ys2.getD r H.empty = ys2[r]'(by rw [hys.length_right]; exact hr) := by
        rw [List.getD, List.getElem?_eq_getElem (by rw [hys.length_right]; exact hr),
          Option.getD_some]
      rw [hx1r, hx2r] at hxr
      rw [List.take_succ_eq_append_getElem hr,
        List.take_succ_eq_append_getElem (by rw [hys.length_left]; exact hr),
        List.take_succ_eq_append_getElem (by rw [hys.length_right]; exact hr)]
      exact hprev.append (.cons hdom.1 hdom.2 hxr .nil)
  have hCross11 : TeleRel H M v ((fs1.take entry.1).reverse ++ ps1.reverse)
      (prevRev ++ psCanon.reverse) entry.2.1 xs1 xs1 := by
    suffices ∀ (k : Nat) (hk : k ≤ entry.2.1.length),
        TeleRel H M v ((fs1.take entry.1).reverse ++ ps1.reverse)
          (prevRev ++ psCanon.reverse) (entry.2.1.take k) (xs1.take k) (xs1.take k) by
      have h := this entry.2.1.length (Nat.le_refl _)
      rwa [List.take_length, List.take_of_length_le (Nat.le_of_eq hxs.length_left)] at h
    intro k; induction k with
    | zero => intro _; exact .nil
    | succ r ihr =>
      intro hr
      have hprev := ihr (Nat.le_of_lt hr)
      have hdom := hDomGen entry.2.1 _ _ _ _ _ _ hRecArgsNo hsem1 r hr (xs1.take r) (xs1.take r)
        (teleRel_take hxs.refl_left)
      obtain ⟨_, hxr⟩ := teleRel_getElem_sEq hxs.refl_left r hr
      have hx1r : xs1.getD r H.empty = xs1[r]'(by rw [hxs.length_left]; exact hr) := by
        rw [List.getD, List.getElem?_eq_getElem (by rw [hxs.length_left]; exact hr),
          Option.getD_some]
      rw [hx1r] at hxr
      rw [List.take_succ_eq_append_getElem hr,
        List.take_succ_eq_append_getElem (by rw [hxs.length_left]; exact hr)]
      exact hprev.append (.cons hdom.1 hdom.2 hxr .nil)
  have hCross22 : TeleRel H M v ((fs2.take entry.1).reverse ++ ps2.reverse)
      (prevRev ++ psCanon.reverse) entry.2.1 xs2 xs2 := by
    suffices ∀ (k : Nat) (hk : k ≤ entry.2.1.length),
        TeleRel H M v ((fs2.take entry.1).reverse ++ ps2.reverse)
          (prevRev ++ psCanon.reverse) (entry.2.1.take k) (xs2.take k) (xs2.take k) by
      have h := this entry.2.1.length (Nat.le_refl _)
      rwa [List.take_length, List.take_of_length_le (Nat.le_of_eq hxs.length_right)] at h
    intro k; induction k with
    | zero => intro _; exact .nil
    | succ r ihr =>
      intro hr
      have hprev := ihr (Nat.le_of_lt hr)
      have hdom := hDomGen entry.2.1 _ _ _ _ _ _ hRecArgsNo hsem2 r hr (xs2.take r) (xs2.take r)
        (teleRel_take hxs.symm.refl_left)
      obtain ⟨_, hxr⟩ := teleRel_getElem_sEq hxs.symm.refl_left r hr
      have hx2r : xs2.getD r H.empty = xs2[r]'(by rw [hxs.length_right]; exact hr) := by
        rw [List.getD, List.getElem?_eq_getElem (by rw [hxs.length_right]; exact hr),
          Option.getD_some]
      rw [hx2r] at hxr
      rw [List.take_succ_eq_append_getElem hr,
        List.take_succ_eq_append_getElem (by rw [hxs.length_right]; exact hr)]
      exact hprev.append (.cons hdom.1 hdom.2 hxr .nil)
  have hPrev12 : TeleRel H M v (prevRev ++ psCanon.reverse) (prevRev ++ psCanon.reverse)
      entry.2.1 xs1 xs2 :=
    teleRel_trans hCross11.symm (hCross1 xs1 xs2 hxs)
  have hCanEq12 : canonTele H M v (prevRev ++ psCanon.reverse) entry.2.1 xs1 =
      canonTele H M v (prevRev ++ psCanon.reverse) entry.2.1 xs2 :=
    canonTele_eq_of_teleRel hPrev12
  have hDomPrev : ∀ (i : Nat) (hi : i < entry.2.1.length) (ys1 ys2 : List H.Val),
      TeleRel H M v (prevRev ++ psCanon.reverse) (prevRev ++ psCanon.reverse)
        (entry.2.1.take i) ys1 ys2 →
      evalExpr H M v (ys1.reverse ++ (prevRev ++ psCanon.reverse)) entry.2.1[i] =
        evalExpr H M v (ys2.reverse ++ (prevRev ++ psCanon.reverse)) entry.2.1[i] := by
    intro i hi ys1 ys2 hys
    have h1 := hDomGen entry.2.1 _ _ _ _ _ _ hRecArgsNo (semTyped_symm hsem1) i hi ys1 ys2 hys
    have h2 := hDomGen entry.2.1 _ _ _ _ _ _ hRecArgsNo (semTyped_symm hsem1) i hi ys2 ys2
      hys.symm.refl_left
    exact h1.1.trans h2.1.symm
  let xsCan := canonTele H M v (prevRev ++ psCanon.reverse) entry.2.1 xs1
  have hCanRel1 : TeleRel H M v (prevRev ++ psCanon.reverse) (prevRev ++ psCanon.reverse)
      entry.2.1 xs1 xsCan := teleRel_canonTele hDomPrev hPrev12
  have hCanRel2 : TeleRel H M v (prevRev ++ psCanon.reverse) (prevRev ++ psCanon.reverse)
      entry.2.1 xs2 xsCan := by
    have h := teleRel_canonTele hDomPrev hPrev12.symm
    rwa [← hCanEq12] at h
  have hCanTuple : IsCanonTuple H M v (prevRev ++ psCanon.reverse) entry.2.1 xsCan :=
    ⟨hCanRel1.symm.refl_left, canonTele_eq_of_teleRel hCanRel1⟩
  have hprevLen : prevRev.length = entry.1 := by
    dsimp only [prevRev]; rw [List.length_drop, hnrLen]; exact Nat.sub_sub_self (Nat.le_of_lt hfi)
  have hIdx1 := recField_recArgs_peelApps huses hwfb hlen hok hfi hjLt hRecArgsNo hRecIdxsLen
    hRecIdxsNo hcl1 hMtot hPwf hBs hps.length_left rfl hprevLen hCanTuple.1.length_left
    hfl1 hps.length_left hsem1 (teleRel_trans hCross11 hCanRel1)
  have hIdx2 := recField_recArgs_peelApps huses hwfb hlen hok hfi hjLt hRecArgsNo hRecIdxsLen
    hRecIdxsNo hcl1 hMtot hPwf hBs hps.length_left rfl hprevLen hCanTuple.1.length_left
    hfl2 hps.length_right hsem2 (teleRel_trans hCross22 hCanRel2)
  have hgetDJ : decl.types.getD entry.2.2.1 ⟨.anonymous, [], []⟩ = decl.types[entry.2.2.1] := by
    rw [List.getD, List.getElem?_eq_getElem hjLt, Option.getD_some]
  refine ⟨hCanTuple, hCanEq12, by rw [hgetDJ]; exact hIdx1, by rw [hgetDJ]; exact hIdx2, ?_⟩
  -- Finally: `foldApps fs1[r] xs1 ≈ foldApps fs2[r] xs2` in `indFamilyX ... ps1 recIdxs1`!
  obtain ⟨hfsFiS, hfsFi⟩ := teleRel_getElem_sEq hfs entry.1 hfi
  rw [hFeq, evalExpr_foralls] at hfsFiS hfsFi
  have hxsInd : TeleRel H M_ind v ((fs1.take entry.1).reverse ++ ps1.reverse)
      ((fs2.take entry.1).reverse ++ ps2.reverse) entry.2.1 xs1 xs2 :=
    teleRel_congr_M (fun e he ρ =>
      (evalExpr_addIndTypesInterp_noOcc v ρ (hRecArgsNo e he)).symm) hxs
  have hApp := (foldApps_sEq_curriedPi hfsFiS hfsFi hxsInd).2
  rw [← List.append_assoc] at hApp
  have hIndAppEq : evalExpr H M_ind v (xs1.reverse ++ (fs1.take entry.1).reverse ++ ps1.reverse)
      (VExpr.apps (.const decl.types[entry.2.2.1].name decl.indLvls)
        (VExpr.bvars decl.numParams (entry.1 + entry.2.1.length) ++ entry.2.2.2)) =
      indFamilyX H M decl entry.2.2.1 us ps1.reverse
        (entry.2.2.2.map (evalExpr H M v (xs1.reverse ++ (fs1.take entry.1).reverse ++
          ps1.reverse))).reverse := by
    rw [evalExpr_apps_foldApps, evalExpr_const_indLvls H M_ind decl hlen]
    have hfindJ := findIndIdx_getElem hwfb.wf hjLt
    have hHeadJ : M_ind.val decl.types[entry.2.2.1].name us =
        curriedLam H M v [] (decl.params ++ decl.types[entry.2.2.1].indices) (fun fullRev =>
          indFamilyX H M decl entry.2.2.1 us (fullRev.drop decl.types[entry.2.2.1].indices.length)
            (fullRev.take decl.types[entry.2.2.1].indices.length)) := by
      dsimp only [M_ind, addIndTypesInterp]; rw [hfindJ]; dsimp only
      rw [List.getElem?_eq_getElem hjLt]
    rw [hHeadJ, List.map_append]
    have htk1 : (fs1.take entry.1).length = entry.1 := by
      rw [List.length_take, hfl1]; exact Nat.min_eq_left (Nat.le_of_lt hfi)
    have hbvs1 : (VExpr.bvars decl.numParams (entry.1 + entry.2.1.length)).map
        (evalExpr H M_ind v (xs1.reverse ++ (fs1.take entry.1).reverse ++ ps1.reverse)) = ps1 := by
      have htl : (xs1.reverse ++ (fs1.take entry.1).reverse).length = entry.1 + entry.2.1.length :=
        by
        rw [List.length_append, List.length_reverse, List.length_reverse, hxs.length_left,
          htk1, Nat.add_comm]
      have htotLen : (xs1.reverse ++ (fs1.take entry.1).reverse ++ ps1.reverse).length =
          (entry.1 + entry.2.1.length) + decl.numParams := by
        rw [List.length_append, htl, List.length_reverse, hps.length_left]; rfl
      rw [evalExpr_bvars H M_ind v _ decl.numParams (entry.1 + entry.2.1.length) (by omega),
        List.drop_left' htl,
        List.take_of_length_le (by rw [List.length_reverse, hps.length_left]; exact Nat.le_refl _),
        List.reverse_reverse]
    have hm1 : entry.2.2.2.map (evalExpr H M_ind v (xs1.reverse ++ (fs1.take entry.1).reverse ++
      ps1.reverse)) =
        entry.2.2.2.map (evalExpr H M v (xs1.reverse ++ (fs1.take entry.1).reverse ++
          ps1.reverse)) :=
      List.map_congr_left fun e he => evalExpr_addIndTypesInterp_noOcc v _ (hRecIdxsNo e he)
    rw [hbvs1, hm1]
    have hPInd := hps.refl_left.append (by rw [List.append_nil]; exact hIdx1.refl_left)
    rw [foldApps_curriedLam H M v hPInd, List.append_nil, List.reverse_append,
      List.drop_left' (by rw [List.length_reverse, List.length_map]; exact hRecIdxsLen),
      List.take_left' (by rw [List.length_reverse, List.length_map]; exact hRecIdxsLen)]
  rwa [hIndAppEq] at hApp

/-- Two-codomain variant of `curriedLam_sEq_curriedPi` (allowing distinct `ty1` and `ty2` that
agree pointwise on `TeleRel`)! -/
theorem curriedLam_sEq_curriedPi2 {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {M : ConstInterp H} {v : Nat → Nat} :
    ∀ {ρ1 ρ2 : List H.Val} {tele : List VExpr}
      {body1 body2 ty1 ty2 : List H.Val → H.Val},
      (∀ xs1 xs2, TeleRel H M v ρ1 ρ2 tele xs1 xs2 →
        ty1 (xs1.reverse ++ ρ1) = ty2 (xs2.reverse ++ ρ2) ∧
        H.IsSetoid (ty1 (xs1.reverse ++ ρ1)) ∧
        H.sEq (ty1 (xs1.reverse ++ ρ1)) (body1 (xs1.reverse ++ ρ1)) (body2 (xs2.reverse ++ ρ2))) →
      (∀ (i : Nat) (hi : i < tele.length) xs1 xs2,
        TeleRel H M v ρ1 ρ2 (tele.take i) xs1 xs2 →
        evalExpr H M v (xs1.reverse ++ ρ1) tele[i] =
          evalExpr H M v (xs2.reverse ++ ρ2) tele[i] ∧
        H.IsSetoid (evalExpr H M v (xs1.reverse ++ ρ1) tele[i])) →
      curriedPi H M v ρ1 tele ty1 = curriedPi H M v ρ2 tele ty2 ∧
      H.IsSetoid (curriedPi H M v ρ1 tele ty1) ∧
      H.sEq (curriedPi H M v ρ1 tele ty1)
        (curriedLam H M v ρ1 tele body1) (curriedLam H M v ρ2 tele body2) := by
  intro ρ1 ρ2 tele
  induction tele generalizing ρ1 ρ2 with
  | nil => intro _ _ _ _ hbody _; exact hbody [] [] .nil
  | cons A rest ih =>
    intro body1 body2 ty1 ty2 hbody htele
    obtain ⟨hAeq, hAS⟩ := htele 0 (Nat.zero_lt_succ _) [] [] .nil
    change evalExpr H M v ρ1 A = evalExpr H M v ρ2 A at hAeq
    change H.IsSetoid (evalExpr H M v ρ1 A) at hAS
    have hstep : ∀ x1 x2, H.sEq (evalExpr H M v ρ1 A) x1 x2 →
        curriedPi H M v (x1 :: ρ1) rest ty1 = curriedPi H M v (x2 :: ρ2) rest ty2 ∧
        H.IsSetoid (curriedPi H M v (x1 :: ρ1) rest ty1) ∧
        H.sEq (curriedPi H M v (x1 :: ρ1) rest ty1)
          (curriedLam H M v (x1 :: ρ1) rest body1) (curriedLam H M v (x2 :: ρ2) rest body2) := by
      intro x1 x2 hx12
      apply ih
      · intro xs1 xs2 hxs
        have h1 := hbody (x1 :: xs1) (x2 :: xs2) (.cons hAeq hAS hx12 hxs)
        simpa [List.reverse_cons, List.append_assoc] using h1
      · intro i hi xs1 xs2 hxs
        have h1 := htele (i + 1) (Nat.succ_lt_succ hi) (x1 :: xs1) (x2 :: xs2)
          (.cons hAeq hAS hx12 hxs)
        simpa [List.reverse_cons, List.append_assoc] using h1
    have hstep11 : ∀ x1 x2, H.sEq (evalExpr H M v ρ1 A) x1 x2 →
        curriedPi H M v (x1 :: ρ1) rest ty1 = curriedPi H M v (x2 :: ρ1) rest ty1 :=
          fun x1 x2 hx12 =>
      (hstep x1 x2 hx12).1.trans (hstep x2 x2 (hAS.sEq_refl (hAS.sEq_mem_right hx12))).1.symm
    have hR1 : H.IsRespFam (evalExpr H M v ρ1 A) (fun x => curriedPi H M v (x :: ρ1) rest ty1) :=
      ⟨hAS, fun x hx => (hstep x x (hAS.sEq_refl hx)).2.1, hstep11⟩
    have hPiEq : H.sPi (evalExpr H M v ρ1 A) (fun x => curriedPi H M v (x :: ρ1) rest ty1) =
        H.sPi (evalExpr H M v ρ2 A) (fun x => curriedPi H M v (x :: ρ2) rest ty2) :=
      H.sPi_congr hAeq fun x hx => (hstep x x (hAS.sEq_refl hx)).1
    refine ⟨hPiEq, H.isSetoid_sPi_of_resp hR1, ?_⟩
    simp only [curriedLam]
    rw [← hAeq]
    exact H.sLam_sEq_sPi hR1 fun x y hxy => (hstep x y hxy).2.2

/-- Helper: `motiveTele_sEq` respects index tuples with the same `canonTele`! -/
private theorem motive_eq_of_same_canon {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud : VBudget} {env : VEnv} {M : ConstInterp H} {decl : VInductDecl}
    {okInd : List Nat → Prop} {us_rec : List Nat}
    (hcl : env.Closed) (huses : EnvUsesOnlyDeclared env) (hM : EnvModel H bud env M)
    (hwfb : InductWFB InBound bud env decl okInd)
    (hlen : us_rec.length = decl.recUvars) (hok : okInd (usIndOfRec decl us_rec))
    (hBelim : InBound (elimUnivOfRec decl us_rec))
    {ps1 ps2 ms1 ms2 : List H.Val}
    (hps : TeleRel H M (fun i => (usIndOfRec decl us_rec).getD i 0) [] [] decl.params ps1 ps2)
    (hms : TeleRel H (addCtorsInterp H M (addIndTypesInterp H M decl (indFamilyX H M decl)) decl)
      (fun i => us_rec.getD i 0) ps1.reverse ps2.reverse decl.motiveTele ms1 ms2)
    {d : Nat} (hd : d < decl.types.length)
    {idxsA idxsB : List H.Val}
    (hidxsA : TeleRel H M (fun i => (usIndOfRec decl us_rec).getD i 0)
      ps1.reverse ps1.reverse decl.types[d].indices idxsA idxsA)
    (hidxsB : TeleRel H M (fun i => (usIndOfRec decl us_rec).getD i 0)
      ps1.reverse ps1.reverse decl.types[d].indices idxsB idxsB)
    (hcanEq : canonTele H M (fun i => (usIndOfRec decl us_rec).getD i 0) ps1.reverse
        decl.types[d].indices idxsA =
      canonTele H M (fun i => (usIndOfRec decl us_rec).getD i 0) ps1.reverse
        decl.types[d].indices idxsB)
    {w : H.Val}
    (hw : H.mem w (H.car (indFamilyX H M decl d (usIndOfRec decl us_rec) ps1.reverse
      idxsA.reverse))) :
    foldApps H (ms1.getD d H.empty) (idxsA ++ [w]) =
      foldApps H (ms1.getD d H.empty) (idxsB ++ [w]) := by
  let us_ind := usIndOfRec decl us_rec
  let v_ind := fun i => us_ind.getD i 0
  have hIwfD := (hwfb.ok_valid us_ind (usIndOfRec_length decl hlen) hok).2.2.1
    decl.types[d] (List.getElem_mem hd)
  have hpsCtx : CtxRel H M v_ind decl.params.reverse ps1.reverse ps1.reverse := by
    have h0 := hps.refl_left.toCtxRel .nil; rw [List.append_nil, List.append_nil] at h0; exact h0
  have hAcan := teleRel_canonTele (fun i hi ys1 ys2 hys =>
    (hIwfD.sound hcl hM i hi hpsCtx hys).1) hidxsA
  have hBcan := teleRel_canonTele (fun i hi ys1 ys2 hys =>
    (hIwfD.sound hcl hM i hi hpsCtx hys).1) hidxsB
  have hAB : TeleRel H M v_ind ps1.reverse ps1.reverse decl.types[d].indices idxsA idxsB :=
    teleRel_trans hAcan (hcanEq.symm ▸ hBcan.symm)
  have hS : H.IsSetoid (indFamilyX H M decl d us_ind ps1.reverse idxsA.reverse) := by
    dsimp only [indFamilyX]
    by_cases hlev0 : decl.level.eval v_ind = 0
    · have h0 : decl.level.eval (fun i => us_ind.getD i 0) = 0 := hlev0
      rw [ite_eq_left h0]
      exact H.isSetoid_of_mem_USetoid
        ((H.mem_USetoid_zero (h0 := H.inBound_zero)).mpr (propOfPred_mem_propSet H _))
    · have h0 : ¬ decl.level.eval (fun i => us_ind.getD i 0) = 0 := hlev0
      rw [ite_eq_right h0]
      obtain ⟨lev, hlevEq⟩ := Nat.exists_eq_succ_of_ne_zero hlev0
      have hPwf := (hwfb.ok_valid us_ind (usIndOfRec_length decl hlen) hok).2.1
      have hpsCanRefl : TeleRel H M v_ind [] [] decl.params
          (canonTele H M v_ind [] decl.params ps1) (canonTele H M v_ind [] decl.params ps1) :=
        (teleRel_canonTele (fun i hi ys1 ys2 hys =>
          (hPwf.sound hcl hM i hi .nil hys).1) hps).symm.refl_left
      have hWU := (indW_spec hcl huses hM hwfb (usIndOfRec_length decl hlen) hok hlevEq
        hpsCanRefl).1
      rw [List.reverse_reverse]
      exact H.isSetoid_sDisc (H.groth_UTop.2.2.2.2.2.1 _ _ (H.groth_UTop.1 _ _ hWU (H.U_mem_UTop _ _
        _)))
  exact (motiveTele_sEq huses hwfb.wf hlen hBelim hps.refl_left hms.refl_left hd hAB (hS.sEq_refl
    hw)).1

/-- Structural recursion soundness for `level ≥ 1` (`recValidNode_sEq`)! -/
theorem recValidNode_sEq {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud : VBudget} {env : VEnv} {M : ConstInterp H} {decl : VInductDecl}
    {okInd : List Nat → Prop} {us_rec : List Nat}
    (hcl : env.Closed) (huses : EnvUsesOnlyDeclared env) (hM : EnvModel H bud env M)
    (hsub : DefEqSubtermOk H bud env M)
    (hwfb : InductWFB InBound bud env decl okInd)
    (hlen : us_rec.length = decl.recUvars)
    (hok : okInd (usIndOfRec decl us_rec))
    (hBelim : InBound (elimUnivOfRec decl us_rec))
    {lev : Nat} (hlevEq : decl.level.eval (fun i => (usIndOfRec decl us_rec).getD i 0) = lev + 1)
    {ps1 ps2 ms1 ms2 mns1 mns2 : List H.Val}
    (hps : TeleRel H M (fun i => (usIndOfRec decl us_rec).getD i 0) [] [] decl.params ps1 ps2)
    (hms : TeleRel H (addCtorsInterp H M (addIndTypesInterp H M decl (indFamilyX H M decl)) decl)
      (fun i => us_rec.getD i 0) ps1.reverse ps2.reverse decl.motiveTele ms1 ms2)
    (hmns : TeleRel H (addCtorsInterp H M (addIndTypesInterp H M decl (indFamilyX H M decl)) decl)
      (fun i => us_rec.getD i 0) (ms1.reverse ++ ps1.reverse) (ms2.reverse ++ ps2.reverse)
      decl.minorTele mns1 mns2) :
    let us_ind := usIndOfRec decl us_rec
    let v_ind := fun i => us_ind.getD i 0
    let psCanon := canonTele H M v_ind [] decl.params ps1
    ∀ {w : H.Val} {d : Nat} {idxsCanon : List H.Val}
      (hval : ValidNode H M decl v_ind psCanon.reverse w d idxsCanon)
      {hd : d < decl.types.length} {idxs1 idxs2 : List H.Val}
      (_hidxs : TeleRel H M v_ind ps1.reverse ps2.reverse decl.types[d].indices idxs1 idxs2)
      (_hidxsCan : canonTele H M v_ind ps1.reverse decl.types[d].indices idxs1 = idxsCanon),
      H.sEq (foldApps H (ms1.getD d H.empty) (idxs1 ++ [w]))
        (recValidNode H M decl v_ind psCanon.reverse mns1 w hval.acc)
        (recValidNode H M decl v_ind psCanon.reverse mns2 w hval.acc) := by
  intro us_ind v_ind psCanon
  have hlenInd : us_ind.length = decl.uvars := usIndOfRec_length decl hlen
  have hlevNe0 : decl.level.eval v_ind ≠ 0 := by
    change decl.level.eval (fun i => (usIndOfRec decl us_rec).getD i 0) ≠ 0
    rw [hlevEq]; exact Nat.succ_ne_zero lev
  let M_ind := addIndTypesInterp H M decl (indFamilyX H M decl)
  have hcl1 : (decl.addIndTypes env).Closed :=
    VInductDecl.closed_addIndTypes hcl hwfb.wf.synth_closed
  have hMind : EnvModel H (addIndTypesBudget bud decl okInd) (decl.addIndTypes env) M_ind :=
    envModel_addIndTypes_final hcl huses hM hwfb
  have hPwf := (hwfb.ok_valid us_ind hlenInd hok).2.1
  have hParamsNo := decl_params_hasIndOcc_false huses hwfb.wf
  have hpsCanRel1 : TeleRel H M v_ind [] [] decl.params ps1 psCanon :=
    teleRel_canonTele (fun i hi ys1 ys2 hys => (hPwf.sound hcl hM i hi .nil hys).1) hps
  have hpsCanEq : canonTele H M v_ind [] decl.params ps2 = psCanon :=
    (canonTele_eq_of_teleRel hps).symm
  have hpsCanRel2 : TeleRel H M v_ind [] [] decl.params ps2 psCanon :=
    hpsCanEq ▸ teleRel_canonTele (fun i hi ys1 ys2 hys =>
      (hPwf.sound hcl hM i hi .nil hys).1) hps.symm
  have hpsCanRefl : TeleRel H M v_ind [] [] decl.params psCanon psCanon := hpsCanRel1.symm.refl_left
  have hpsCanIdemp : psCanon = canonTele H M v_ind [] decl.params psCanon :=
    canonTele_eq_of_teleRel hpsCanRel1
  have hmsLen1 : ms1.length = decl.types.length := by
    simpa [VInductDecl.motiveTele] using hms.length_left
  have hmsLen2 : ms2.length = decl.types.length := by
    simpa [VInductDecl.motiveTele] using hms.length_right
  have hctxP1 : CtxRel H M_ind v_ind decl.params.reverse ps1.reverse psCanon.reverse := by
    have h0 := (teleRel_congr_M (M1 := M) (M2 := M_ind) (fun e he ρ =>
      (evalExpr_addIndTypesInterp_noOcc v_ind ρ (hParamsNo e he)).symm) hpsCanRel1).toCtxRel .nil
    rw [List.append_nil, List.append_nil, List.append_nil] at h0; exact h0
  have hctxP2 : CtxRel H M_ind v_ind decl.params.reverse ps2.reverse psCanon.reverse := by
    have h0 := (teleRel_congr_M (M1 := M) (M2 := M_ind) (fun e he ρ =>
      (evalExpr_addIndTypesInterp_noOcc v_ind ρ (hParamsNo e he)).symm) hpsCanRel2).toCtxRel .nil
    rw [List.append_nil, List.append_nil, List.append_nil] at h0; exact h0
  intro w d idxsCanon hval
  induction hval with
  | @mk d ci hd hci nrRev f hnr hf_eq hch ih =>
    intro _ idxs1 idxs2 hidxs hidxsCan
    let c := decl.types[d].ctors[ci]
    let shape := H.pair (H.pair (H.natVal d) (H.natVal ci)) (encodeList H nrRev)
    let w0 := H.pair shape f
    let childFn : ∀ (t : Nat), t < (decl.recFieldsOf c).length → List H.Val → H.Val :=
      fun t _ xs =>
        let entry := (decl.recFieldsOf c)[t]
        let prevRev := nrRev.drop (c.fields.length - entry.1)
        H.rawApp f (H.pair (H.natVal t) (tupleIndicator H M v_ind (prevRev ++
          psCanon.reverse) entry.2.1 xs))
    let fields := unpackFields H M decl v_ind psCanon.reverse c nrRev childFn
    have hchOk : ∀ (t : Nat) (ht : t < (decl.recFieldsOf c).length),
        let entry := (decl.recFieldsOf c)[t]
        let prevRev := nrRev.drop (c.fields.length - entry.1)
        ∀ (xs : List H.Val), IsCanonTuple H M v_ind (prevRev ++ psCanon.reverse) entry.2.1 xs →
          let j := entry.2.2.1
          let itJ := decl.types.getD j ⟨.anonymous, [], []⟩
          let recIdxsCanon := canonTele H M v_ind psCanon.reverse itJ.indices
            (entry.2.2.2.map (evalExpr H M v_ind (xs.reverse ++ prevRev ++ psCanon.reverse)))
          if decl.level.eval v_ind = 0 then
            Nonempty (PropNode H M decl v_ind psCanon.reverse j recIdxsCanon)
          else ValidNode H M decl v_ind psCanon.reverse (childFn t ht xs) j recIdxsCanon := by
      intro t ht entry prevRev xs hxs j itJ recIdxsCanon
      rw [ite_eq_right hlevNe0]
      exact hch t ht xs hxs
    obtain ⟨hTeleCan, hpackNR, hCIdxsCan⟩ := unpackFields_sound hcl huses hM hsub hwfb hlenInd hok
      hd hci hpsCanRefl hpsCanIdemp hnr childFn hchOk
    have hctorsWfb := (hwfb.ok_valid us_ind hlenInd hok).2.2.2 decl.types[d] (List.getElem_mem hd)
      c (List.getElem_mem hci)
    have hfs : TeleRel H M_ind v_ind ps1.reverse ps2.reverse c.fields fields fields :=
      vTelescopeWFB_teleRel_recontext hcl1 hMind (vCtorFieldsWFB_to_tele hctorsWfb.1) hctxP1 hctxP2
        hTeleCan
    have hpackW : packNode H M decl v_ind psCanon.reverse d ci c fields = w0 :=
      packNode_unpackFields hd hci hlevNe0 hnr hf_eq
    have hval0 : ValidNode H M decl v_ind psCanon.reverse w0 d _ :=
      ValidNode.mk hd hci hnr hf_eq hch
    let mkRcs := fun (mns : List H.Val) =>
      (decl.recFieldsOf c).mapIdx fun t entry =>
        let prevRev := nrRev.drop (c.fields.length - entry.1)
        curriedLam H M v_ind (prevRev ++ psCanon.reverse) entry.2.1 fun ρ' =>
          let xs := canonTele H M v_ind (prevRev ++ psCanon.reverse) entry.2.1
            (ρ'.take entry.2.1.length).reverse
          let b := H.pair (H.natVal t) (tupleIndicator H M v_ind (prevRev ++
            psCanon.reverse) entry.2.1 xs)
          @dite _ (w0 = H.pair shape f ∧ H.mem b (branchSet H M decl v_ind psCanon.reverse shape))
            (Classical.propDecidable _)
            (fun hch' => recValidNode H M decl v_ind psCanon.reverse mns (H.rawApp f b)
              (Acc.inv hval0.acc ⟨shape, f, b, hch'.1, hch'.2, rfl⟩))
            (fun _ => H.empty)
    have hUnf1 := recValidNode_mk_eq (mns := mns1) hd hci hnr hval0.acc
    have hUnf2 := recValidNode_mk_eq (mns := mns2) hd hci hnr hval0.acc
    have hihsOk : (mkRcs mns1).length = (decl.recFieldsOf c).length ∧
        (mkRcs mns2).length = (decl.recFieldsOf c).length ∧
        ∀ (t : Nat) (ht : t < (decl.recFieldsOf c).length),
          let entry := (decl.recFieldsOf c)[t]
          let ty1 := curriedPi H M v_ind ((fields.take entry.1).reverse ++
            ps1.reverse) entry.2.1 fun ρ' =>
            let xs := (ρ'.take entry.2.1.length).reverse
            foldApps H (ms1.getD entry.2.2.1 H.empty)
              (entry.2.2.2.map (evalExpr H M v_ind ρ') ++
                [foldApps H (fields.getD entry.1 H.empty) xs])
          let ty2 := curriedPi H M v_ind ((fields.take entry.1).reverse ++
            ps2.reverse) entry.2.1 fun ρ' =>
            let xs := (ρ'.take entry.2.1.length).reverse
            foldApps H (ms2.getD entry.2.2.1 H.empty)
              (entry.2.2.2.map (evalExpr H M v_ind ρ') ++
                [foldApps H (fields.getD entry.1 H.empty) xs])
          ty1 = ty2 ∧ H.IsSetoid ty1 ∧
            H.sEq ty1 ((mkRcs mns1).getD t H.empty) ((mkRcs mns2).getD t H.empty) := by
      refine ⟨by simp [mkRcs], by simp [mkRcs], fun t ht => ?_⟩
      let entry := (decl.recFieldsOf c)[t]
      let prevRev := nrRev.drop (c.fields.length - entry.1)
      obtain ⟨hfi, hocc, hparse⟩ := recFieldsOf_spec decl c t ht
      obtain ⟨hjLt, hRecArgsNo, _, _, _⟩ := parseRecField_spec hparse
      have hgetDJ : decl.types.getD entry.2.2.1 ⟨.anonymous, [], []⟩ = decl.types[entry.2.2.1] := by
        rw [List.getD, List.getElem?_eq_getElem hjLt, Option.getD_some]
      obtain ⟨hDom12, hRecStep⟩ :=
        recField_recArgs_sound hcl huses hM hsub hwfb hlenInd hok hd hci ht hps hfs
      obtain ⟨hDom11, _⟩ :=
        recField_recArgs_sound hcl huses hM hsub hwfb hlenInd hok hd hci ht hps.refl_left
        hfs.refl_left
      obtain ⟨hDom22, _⟩ :=
        recField_recArgs_sound hcl huses hM hsub hwfb hlenInd hok hd hci ht hps.symm.refl_left
        hfs.symm.refl_left
      have hnrEq1 : packNR H M decl v_ind psCanon.reverse c fields = nrRev := hpackNR
      have hnrEq2 : packNR H M decl v_ind (canonTele H M v_ind [] decl.params ps2).reverse c fields
        = nrRev := by
        rw [hpsCanEq]; exact hpackNR
      have hLamMove : ∀ (mns : List H.Val) (psX : List H.Val)
          (hDomX : ∀ (i : Nat) (hi : i < entry.2.1.length) (xs : List H.Val),
            TeleRel H M v_ind ((fields.take entry.1).reverse ++ psX.reverse)
              ((fields.take entry.1).reverse ++ psX.reverse) (entry.2.1.take i) xs xs →
            evalExpr H M v_ind (xs.reverse ++ (fields.take entry.1).reverse ++
              psX.reverse) entry.2.1[i] =
              evalExpr H M v_ind (xs.reverse ++ prevRev ++ psCanon.reverse) entry.2.1[i] ∧
            H.IsSetoid (evalExpr H M v_ind (xs.reverse ++ (fields.take entry.1).reverse ++
              psX.reverse) entry.2.1[i])),
          (mkRcs mns).getD t H.empty =
            curriedLam H M v_ind ((fields.take entry.1).reverse ++ psX.reverse) entry.2.1 fun ρ' =>
              let xs := canonTele H M v_ind (prevRev ++ psCanon.reverse) entry.2.1
                (ρ'.take entry.2.1.length).reverse
              let b := H.pair (H.natVal t) (tupleIndicator H M v_ind (prevRev ++
                psCanon.reverse) entry.2.1 xs)
              @dite _ (w0 = H.pair shape f ∧
                H.mem b (branchSet H M decl v_ind psCanon.reverse shape))
                (Classical.propDecidable _)
                (fun hch' => recValidNode H M decl v_ind psCanon.reverse mns (H.rawApp f b)
                  (Acc.inv hval0.acc ⟨shape, f, b, hch'.1, hch'.2, rfl⟩))
                (fun _ => H.empty) := by
        intro mns psX hDomX
        rw [List.getD, List.getElem?_eq_getElem (by simp [mkRcs, ht]), Option.getD_some]
        simp only [mkRcs, List.getElem_mapIdx]
        symm
        apply curriedLam_congr_tele
        · intro i hi xs hxs
          have h := hDomX i hi xs hxs
          simpa [List.append_assoc] using h.1
        · intro xs hxs
          have h1 : ((xs.reverse ++ ((fields.take entry.1).reverse ++
            psX.reverse)).take entry.2.1.length).reverse = xs := by
            rw [← hxs.length_left, take_reverse_append_len]
          have h2 : ((xs.reverse ++ (prevRev ++ psCanon.reverse)).take entry.2.1.length).reverse =
            xs := by
            rw [← hxs.length_left, take_reverse_append_len]
          rw [h1, h2]
        · intro i hi xs hxs
          have h := hDomX i hi xs hxs
          simpa [List.append_assoc] using h.2
      have hrc1 := hLamMove mns1 ps1 (fun i hi xs hxs => by
        have h := hDom11 i hi xs xs hxs
        have h1 := h.2.1; rw [hnrEq1] at h1
        exact ⟨h1, h.2.2⟩)
      have hrc2 := hLamMove mns2 ps2 (fun i hi xs hxs => by
        have h := hDom22 i hi xs xs hxs
        have h1 := h.2.1; rw [hnrEq2, hpsCanEq] at h1
        exact ⟨h1, h.2.2⟩)
      rw [hrc1, hrc2]
      apply curriedLam_sEq_curriedPi2
      · intro xs1 xs2 hxs
        obtain ⟨hCanTuple, hCanEq12, hIdx1, hIdx2, hAppEq⟩ := hRecStep xs1 xs2 hxs
        have hCanTuple' : IsCanonTuple H M v_ind (prevRev ++ psCanon.reverse) entry.2.1
            (canonTele H M v_ind (prevRev ++ psCanon.reverse) entry.2.1 xs1) := by
          rwa [hnrEq1] at hCanTuple
        have hCanEq12' : canonTele H M v_ind (prevRev ++ psCanon.reverse) entry.2.1 xs1 =
            canonTele H M v_ind (prevRev ++ psCanon.reverse) entry.2.1 xs2 := by
          rwa [hnrEq1] at hCanEq12
        have hIdx1' : TeleRel H M v_ind ps1.reverse psCanon.reverse decl.types[entry.2.2.1].indices
            (entry.2.2.2.map (evalExpr H M v_ind (xs1.reverse ++ (fields.take entry.1).reverse ++
              ps1.reverse)))
            (entry.2.2.2.map (evalExpr H M v_ind
              ((canonTele H M v_ind (prevRev ++ psCanon.reverse) entry.2.1 xs1).reverse ++
                prevRev ++ psCanon.reverse))) := by
          rwa [hnrEq1, hgetDJ] at hIdx1
        have hIdx2' : TeleRel H M v_ind ps2.reverse psCanon.reverse decl.types[entry.2.2.1].indices
            (entry.2.2.2.map (evalExpr H M v_ind (xs2.reverse ++ (fields.take entry.1).reverse ++
              ps2.reverse)))
            (entry.2.2.2.map (evalExpr H M v_ind
              ((canonTele H M v_ind (prevRev ++ psCanon.reverse) entry.2.1 xs1).reverse ++
                prevRev ++ psCanon.reverse))) := by
          rwa [hnrEq1, hgetDJ] at hIdx2
        have hIdx12 : TeleRel H M v_ind ps1.reverse ps2.reverse decl.types[entry.2.2.1].indices
            (entry.2.2.2.map (evalExpr H M v_ind (xs1.reverse ++ (fields.take entry.1).reverse ++
              ps1.reverse)))
            (entry.2.2.2.map (evalExpr H M v_ind (xs2.reverse ++ (fields.take entry.1).reverse ++
              ps2.reverse))) :=
          teleRel_trans hIdx1' hIdx2'.symm
        -- Check `foldApps fields[entry.1] xs1 = childFn t ht xsCan`!
        let xsCan := canonTele H M v_ind (prevRev ++ psCanon.reverse) entry.2.1 xs1
        let b := H.pair (H.natVal t) (tupleIndicator H M v_ind (prevRev ++
          psCanon.reverse) entry.2.1 xsCan)
        have hfieldVal : fields.getD entry.1 H.empty =
            curriedLam H M v_ind (prevRev ++ psCanon.reverse) entry.2.1 fun ρ' =>
              let xs' := canonTele H M v_ind (prevRev ++ psCanon.reverse) entry.2.1
                (ρ'.take entry.2.1.length).reverse
              H.rawApp f (H.pair (H.natVal t) (tupleIndicator H M v_ind (prevRev ++
                psCanon.reverse) entry.2.1 xs')) := by
          obtain ⟨t', ht', hfindT, hentryEq⟩ :=
            findRecFieldIdx_spec decl c entry.1 hfi _ _ _ hocc hparse
          have htEq : t' = t := by
            have hnodupInj : ∀ {α : Type _} {l : List α}, l.Nodup →
                ∀ {i j : Nat} (hi : i < l.length) (hj : j < l.length), l[i] = l[j] → i = j := by
              intro α l hnd; induction l with
              | nil => intro _ _ hi; cases hi
              | cons a rs ihr =>
                rw [List.nodup_cons] at hnd; intro i j hi hj heq
                cases i with
                | zero => cases j with
                  | zero => rfl
                  | succ m =>
                    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
                    exact False.elim (hnd.1 (heq ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hj)))
                | succ m => cases j with
                  | zero =>
                    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
                    exact False.elim (hnd.1 (heq.symm ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ
                      hi)))
                  | succ n =>
                    simp only [List.getElem_cons_succ] at heq
                    exact congrArg Nat.succ (ihr hnd.2 (Nat.lt_of_succ_lt_succ hi)
                      (Nat.lt_of_succ_lt_succ hj) heq)
            have hndFst : ((decl.recFieldsOf c).map Prod.fst).Nodup := by
              suffices ∀ (base : Nat) (fs : List VExpr),
                  (∀ e ∈ VInductDecl.recFieldsOf.go decl base fs, base ≤ e.1) ∧
                  ((VInductDecl.recFieldsOf.go decl base fs).map Prod.fst).Nodup from (this 0
                    c.fields).2
              intro base fs; induction fs generalizing base with
              | nil => exact ⟨fun _ h0 => False.elim (List.not_mem_nil h0), List.nodup_nil⟩
              | cons F rest ihr =>
                obtain ⟨hge, hnd⟩ := ihr (base + 1)
                have hge' : ∀ e ∈ VInductDecl.recFieldsOf.go decl (base + 1) rest, base ≤ e.1 :=
                  fun e he => Nat.le_trans (Nat.le_succ _) (hge e he)
                have hnm : base ∉ (VInductDecl.recFieldsOf.go decl (base + 1) rest).map Prod.fst :=
                  by
                  intro hm; obtain ⟨e, he, hE⟩ := List.mem_map.mp hm; have := hge e he; omega
                simp only [VInductDecl.recFieldsOf.go]
                by_cases hF : decl.hasIndOcc F = true
                · rw [ite_eq_left hF]; cases decl.parseRecField base F with
                  | none => exact ⟨hge', hnd⟩
                  | some _ =>
                    refine ⟨fun e he => ?_, List.nodup_cons.mpr ⟨hnm, hnd⟩⟩
                    rcases List.mem_cons.mp he with rfl | htl
                    · exact Nat.le_refl _
                    · exact hge' e htl
                · rw [ite_eq_right hF]; exact ⟨hge', hnd⟩
            exact hnodupInj hndFst (by simp [ht']) (by simp [ht]) (by
              simp only [List.getElem_map]; exact congrArg Prod.fst hentryEq)
          subst htEq
          have hfl : entry.1 < fields.length := by rw [unpackFields_length]; exact hfi
          rw [List.getD, List.getElem?_eq_getElem hfl, Option.getD_some]
          simp only [fields, unpackFields, List.getElem_map, List.getElem_range]
          have hgetF : c.fields.getD entry.1 (.sort .zero) = c.fields[entry.1] := by
            rw [List.getD, List.getElem?_eq_getElem hfi, Option.getD_some]
          rw [hgetF, ite_eq_left hocc, ite_eq_right hlevNe0, hfindT]
          dsimp only; rw [dite_eq_left ht']
        have hfieldMove : fields.getD entry.1 H.empty =
            curriedLam H M v_ind ((fields.take entry.1).reverse ++ ps1.reverse) entry.2.1 fun ρ' =>
              let xs' := canonTele H M v_ind (prevRev ++ psCanon.reverse) entry.2.1
                (ρ'.take entry.2.1.length).reverse
              H.rawApp f (H.pair (H.natVal t) (tupleIndicator H M v_ind (prevRev ++
                psCanon.reverse) entry.2.1 xs')) := by
          rw [hfieldVal]; symm; apply curriedLam_congr_tele
          · intro i hi xs hxs0
            have h := hDom11 i hi xs xs hxs0
            have h1 := h.2.1; rw [hnrEq1] at h1
            rw [← List.append_assoc, ← List.append_assoc]; exact h1
          · intro xs hxs0
            have h1 : ((xs.reverse ++ ((fields.take entry.1).reverse ++
              ps1.reverse)).take entry.2.1.length).reverse = xs := by
              rw [← hxs0.length_left, take_reverse_append_len]
            have h2 : ((xs.reverse ++ (prevRev ++ psCanon.reverse)).take entry.2.1.length).reverse =
              xs := by
              rw [← hxs0.length_left, take_reverse_append_len]
            rw [h1, h2]
          · intro i hi xs hxs0
            have h := hDom11 i hi xs xs hxs0
            rw [← List.append_assoc]; exact h.2.2
        have hChildVal : foldApps H (fields.getD entry.1 H.empty) xs1 = H.rawApp f b := by
          rw [hfieldMove, foldApps_curriedLam H M v_ind hxs.refl_left]
          have h1 : ((xs1.reverse ++ ((fields.take entry.1).reverse ++
            ps1.reverse)).take entry.2.1.length).reverse = xs1 := by
            rw [← hxs.length_left, take_reverse_append_len]
          dsimp only; rw [h1]
        have hPiS := validNR_recField_w2_isSetoid hcl huses hM hwfb hlenInd hok hlevEq hd hci
          hpsCanRefl hnr ht
        have hbMem : H.mem b (branchSet H M decl v_ind psCanon.reverse shape) := by
          rw [branchSet_eq_of_tag hd hci nrRev hnr.1, branchSetOfCtor, mem_listUnion]
          exact ⟨_, List.mem_mapIdx.mpr ⟨t, ht, rfl⟩,
            H.mem_image.mpr ⟨_, tupleIndicator_mem_branchDom hPiS hCanTuple', rfl⟩⟩
        have hcond : w0 = H.pair shape f ∧
          H.mem b (branchSet H M decl v_ind psCanon.reverse shape) :=
          ⟨rfl, hbMem⟩
        have hMotiveEq := motiveTele_sEq huses hwfb.wf hlen hBelim hps hms hjLt hIdx12 hAppEq
        have htk1 : ((xs1.reverse ++ ((fields.take entry.1).reverse ++
          ps1.reverse)).take entry.2.1.length).reverse = xs1 := by
          rw [← hxs.length_left, take_reverse_append_len]
        have htk2 : ((xs2.reverse ++ ((fields.take entry.1).reverse ++
          ps2.reverse)).take entry.2.1.length).reverse = xs2 := by
          rw [← hxs.length_right, take_reverse_append_len]
        have hIH := ih t ht xsCan hCanTuple' (hd := hjLt) hIdx12 (by
          rw [canonTele_eq_of_teleRel hIdx1', hgetDJ])
        dsimp only
        rw [htk1, htk2, ← List.append_assoc, ← List.append_assoc]
        refine ⟨hMotiveEq.1, hMotiveEq.2.2, ?_⟩
        rw [← hCanEq12', dite_eq_left hcond, dite_eq_left hcond, hChildVal,
          recValidNode_irrel _ (hch t ht xsCan hCanTuple').acc,
          recValidNode_irrel _ (hch t ht xsCan hCanTuple').acc]
        exact hIH
      · intro i hi xs1 xs2 hxs
        have h := hDom12 i hi xs1 xs2 hxs
        rw [← List.append_assoc, ← List.append_assoc]
        exact ⟨h.1, h.2.2⟩
    obtain ⟨_, hMnEq⟩ := minorTele_sEq huses hwfb.wf hlen hps hmsLen1 hmsLen2 hmns hd hci hfs hihsOk
    rw [ite_eq_right hlevNe0, hpackW] at hMnEq
    rw [hUnf1, hUnf2]
    -- Match `foldApps ms1[d] (c_idxs_fields ++ [w0])` with `foldApps ms1[d] (idxs1 ++ [w0])`!
    have hCIdxsNo := (hwfb.wf.ctors_wf decl.types[d] (List.getElem_mem hd) c (List.getElem_mem
      hci)).2.1
    have hPackC := ctor_pack_sound hcl huses hM hsub hwfb hlenInd hok hd hci hps hfs
    have hCIdxsMap : c.indices.map (evalExpr H M_ind v_ind (fields.reverse ++ ps1.reverse)) =
        c.indices.map (evalExpr H M v_ind (fields.reverse ++ ps1.reverse)) :=
      List.map_congr_left fun e he => evalExpr_addIndTypesInterp_noOcc v_ind _ (hCIdxsNo e he)
    have hSameCan : canonTele H M v_ind ps1.reverse decl.types[d].indices
        (c.indices.map (evalExpr H M v_ind (fields.reverse ++ ps1.reverse))) =
        canonTele H M v_ind ps1.reverse decl.types[d].indices idxs1 := by
      rw [← hCIdxsMap, hPackC.2.2.1, hpackNR, hidxsCan]
    have hCIdxsRel : TeleRel H M v_ind ps1.reverse ps1.reverse decl.types[d].indices
        (c.indices.map (evalExpr H M v_ind (fields.reverse ++ ps1.reverse)))
        (c.indices.map (evalExpr H M v_ind (fields.reverse ++ ps1.reverse))) := by
      have hItDIndNo := decl_indices_hasIndOcc_false huses hwfb.wf decl.types[d] (List.getElem_mem
        hd)
      have hctx1 : CtxRel H M_ind v_ind (c.fields.reverse ++ decl.params.reverse)
          (fields.reverse ++ ps1.reverse) (fields.reverse ++ ps1.reverse) := by
        have hp1 : TeleRel H M_ind v_ind [] [] decl.params ps1 ps1 :=
          teleRel_congr_M (fun e he ρ =>
            (evalExpr_addIndTypesInterp_noOcc v_ind ρ (hParamsNo e he)).symm)
            hps.refl_left
        have h0 := (hp1.append (by rw [List.append_nil]; exact hfs.refl_left)).toCtxRel .nil
        simpa [List.reverse_append, List.append_nil] using h0
      have h1 := vIndexArgsWFB_teleRel hcl1 hMind hctx1
        (by rw [List.length_append, List.length_reverse, List.length_reverse, hfs.length_left,
          hps.length_left]; rfl)
        (by rw [List.length_append, List.length_reverse, List.length_reverse, hfs.length_left,
          hps.length_left]; rfl)
        (List.drop_left' (by rw [List.length_reverse, hfs.length_left]))
        (List.drop_left' (by rw [List.length_reverse, hfs.length_left]))
        (by simpa [VInductDecl.numParams] using hps.length_left)
        (by simpa [VInductDecl.numParams] using hps.length_left)
        hctorsWfb.2 (fun k hk => by
          have h0 := vTelescopeWF_closedN hcl (hwfb.wf.indices_wf decl.types[d] (List.getElem_mem
            hd)) k hk
          simpa [VInductDecl.numParams] using h0)
      rw [← hCIdxsMap]
      simpa [List.map_nil, List.reverse_nil, List.nil_append] using
        teleRel_congr_M (fun e he ρ => evalExpr_addIndTypesInterp_noOcc v_ind ρ (hItDIndNo e he)) h1
    have hwMem : H.mem w0 (H.car (indFamilyX H M decl d us_ind ps1.reverse
        (c.indices.map (evalExpr H M v_ind (fields.reverse ++ ps1.reverse))).reverse)) := by
      have h2 := hPackC.2.2.2.2
      rw [ite_eq_right hlevNe0] at h2
      have h3 := h2.2.2
      rwa [hpackW, hCIdxsMap] at h3
    have hMotiveMatch := motive_eq_of_same_canon hcl huses hM hwfb hlen hok hBelim hps hms hd
      hCIdxsRel hidxs.refl_left hSameCan hwMem
    rwa [hMotiveMatch] at hMnEq

/-- Structural recursion soundness for `level = 0 ∧ largeElim = true` (`recPropNode_sEq`)! -/
theorem recPropNode_sEq {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud : VBudget} {env : VEnv} {M : ConstInterp H} {decl : VInductDecl}
    {okInd : List Nat → Prop} {us_rec : List Nat}
    (hcl : env.Closed) (huses : EnvUsesOnlyDeclared env) (hM : EnvModel H bud env M)
    (hsub : DefEqSubtermOk H bud env M)
    (hwfb : InductWFB InBound bud env decl okInd)
    (hlen : us_rec.length = decl.recUvars)
    (hok : okInd (usIndOfRec decl us_rec))
    (hBelim : InBound (elimUnivOfRec decl us_rec))
    (hlev0 : decl.level.eval (fun i => (usIndOfRec decl us_rec).getD i 0) = 0)
    {ps1 ps2 ms1 ms2 mns1 mns2 : List H.Val}
    (hps : TeleRel H M (fun i => (usIndOfRec decl us_rec).getD i 0) [] [] decl.params ps1 ps2)
    (hms : TeleRel H (addCtorsInterp H M (addIndTypesInterp H M decl (indFamilyX H M decl)) decl)
      (fun i => us_rec.getD i 0) ps1.reverse ps2.reverse decl.motiveTele ms1 ms2)
    (hmns : TeleRel H (addCtorsInterp H M (addIndTypesInterp H M decl (indFamilyX H M decl)) decl)
      (fun i => us_rec.getD i 0) (ms1.reverse ++ ps1.reverse) (ms2.reverse ++ ps2.reverse)
      decl.minorTele mns1 mns2) :
    let us_ind := usIndOfRec decl us_rec
    let v_ind := fun i => us_ind.getD i 0
    let psCanon := canonTele H M v_ind [] decl.params ps1
    ∀ {d : Nat} {idxsCanon : List H.Val}
      (pn : PropNode H M decl v_ind psCanon.reverse d idxsCanon)
      {hd : d < decl.types.length} {idxs1 idxs2 : List H.Val}
      (_hidxs : TeleRel H M v_ind ps1.reverse ps2.reverse decl.types[d].indices idxs1 idxs2)
      (_hidxsCan : canonTele H M v_ind ps1.reverse decl.types[d].indices idxs1 = idxsCanon),
      H.sEq (foldApps H (ms1.getD d H.empty) (idxs1 ++ [H.empty]))
        (recPropNode H M decl v_ind psCanon.reverse mns1 pn)
        (recPropNode H M decl v_ind psCanon.reverse mns2 pn) := by
  intro us_ind v_ind psCanon
  have hlenInd : us_ind.length = decl.uvars := usIndOfRec_length decl hlen
  let M_ind := addIndTypesInterp H M decl (indFamilyX H M decl)
  have hcl1 : (decl.addIndTypes env).Closed :=
    VInductDecl.closed_addIndTypes hcl hwfb.wf.synth_closed
  have hMind : EnvModel H (addIndTypesBudget bud decl okInd) (decl.addIndTypes env) M_ind :=
    envModel_addIndTypes_final hcl huses hM hwfb
  have hPwf := (hwfb.ok_valid us_ind hlenInd hok).2.1
  have hParamsNo := decl_params_hasIndOcc_false huses hwfb.wf
  have hpsCanRel1 : TeleRel H M v_ind [] [] decl.params ps1 psCanon :=
    teleRel_canonTele (fun i hi ys1 ys2 hys => (hPwf.sound hcl hM i hi .nil hys).1) hps
  have hpsCanEq : canonTele H M v_ind [] decl.params ps2 = psCanon :=
    (canonTele_eq_of_teleRel hps).symm
  have hpsCanRel2 : TeleRel H M v_ind [] [] decl.params ps2 psCanon :=
    hpsCanEq ▸ teleRel_canonTele (fun i hi ys1 ys2 hys =>
      (hPwf.sound hcl hM i hi .nil hys).1) hps.symm
  have hpsCanRefl : TeleRel H M v_ind [] [] decl.params psCanon psCanon := hpsCanRel1.symm.refl_left
  have hpsCanIdemp : psCanon = canonTele H M v_ind [] decl.params psCanon :=
    canonTele_eq_of_teleRel hpsCanRel1
  have hmsLen1 : ms1.length = decl.types.length := by
    simpa [VInductDecl.motiveTele] using hms.length_left
  have hmsLen2 : ms2.length = decl.types.length := by
    simpa [VInductDecl.motiveTele] using hms.length_right
  have hctxP1 : CtxRel H M_ind v_ind decl.params.reverse ps1.reverse psCanon.reverse := by
    have h0 := (teleRel_congr_M (M1 := M) (M2 := M_ind) (fun e he ρ =>
      (evalExpr_addIndTypesInterp_noOcc v_ind ρ (hParamsNo e he)).symm) hpsCanRel1).toCtxRel .nil
    rw [List.append_nil, List.append_nil, List.append_nil] at h0; exact h0
  have hctxP2 : CtxRel H M_ind v_ind decl.params.reverse ps2.reverse psCanon.reverse := by
    have h0 := (teleRel_congr_M (M1 := M) (M2 := M_ind) (fun e he ρ =>
      (evalExpr_addIndTypesInterp_noOcc v_ind ρ (hParamsNo e he)).symm) hpsCanRel2).toCtxRel .nil
    rw [List.append_nil, List.append_nil, List.append_nil] at h0; exact h0
  intro d idxsCanon pn
  induction pn with
  | @mk d ci hd hci nrRev hnr ch ih =>
    intro _ idxs1 idxs2 hidxs hidxsCan
    let c := decl.types[d].ctors[ci]
    let fields := unpackFields H M decl v_ind psCanon.reverse c nrRev fun _ _ _ => H.empty
    have hchOk : ∀ (t : Nat) (ht : t < (decl.recFieldsOf c).length),
        let entry := (decl.recFieldsOf c)[t]
        let prevRev := nrRev.drop (c.fields.length - entry.1)
        ∀ (xs : List H.Val), IsCanonTuple H M v_ind (prevRev ++ psCanon.reverse) entry.2.1 xs →
          let j := entry.2.2.1
          let itJ := decl.types.getD j ⟨.anonymous, [], []⟩
          let recIdxsCanon := canonTele H M v_ind psCanon.reverse itJ.indices
            (entry.2.2.2.map (evalExpr H M v_ind (xs.reverse ++ prevRev ++ psCanon.reverse)))
          if decl.level.eval v_ind = 0 then
            Nonempty (PropNode H M decl v_ind psCanon.reverse j recIdxsCanon)
          else ValidNode H M decl v_ind psCanon.reverse H.empty j recIdxsCanon := by
      intro t ht entry prevRev xs hxs j itJ recIdxsCanon
      rw [ite_eq_left hlev0]
      exact ⟨ch t ht xs hxs⟩
    obtain ⟨hTeleCan, hpackNR, _⟩ := unpackFields_sound hcl huses hM hsub hwfb hlenInd hok
      hd hci hpsCanRefl hpsCanIdemp hnr (fun _ _ _ => H.empty) hchOk
    have hctorsWfb := (hwfb.ok_valid us_ind hlenInd hok).2.2.2 decl.types[d] (List.getElem_mem hd)
      c (List.getElem_mem hci)
    have hfs : TeleRel H M_ind v_ind ps1.reverse ps2.reverse c.fields fields fields :=
      vTelescopeWFB_teleRel_recontext hcl1 hMind (vCtorFieldsWFB_to_tele hctorsWfb.1) hctxP1 hctxP2
        hTeleCan
    let mkRcs := fun (mns : List H.Val) =>
      (decl.recFieldsOf c).mapIdx fun idx entry =>
        let prevRev := nrRev.drop (c.fields.length - entry.1)
        curriedLam H M v_ind (prevRev ++ psCanon.reverse) entry.2.1 fun ρ' =>
          let xs := canonTele H M v_ind (prevRev ++ psCanon.reverse) entry.2.1
            (ρ'.take entry.2.1.length).reverse
          @dite _ (∃ (ht : idx < (decl.recFieldsOf c).length),
              IsCanonTuple H M v_ind (nrRev.drop (c.fields.length - (decl.recFieldsOf c)[idx].1) ++
                psCanon.reverse) (decl.recFieldsOf c)[idx].2.1 xs)
            (Classical.propDecidable _)
            (fun h =>
              let ht := Classical.choose h
              recPropNode H M decl v_ind psCanon.reverse mns (ch idx ht xs (Classical.choose_spec
                h)))
            (fun _ => H.empty)
    have hihsOk : (mkRcs mns1).length = (decl.recFieldsOf c).length ∧
        (mkRcs mns2).length = (decl.recFieldsOf c).length ∧
        ∀ (t : Nat) (ht : t < (decl.recFieldsOf c).length),
          let entry := (decl.recFieldsOf c)[t]
          let ty1 := curriedPi H M v_ind ((fields.take entry.1).reverse ++
            ps1.reverse) entry.2.1 fun ρ' =>
            let xs := (ρ'.take entry.2.1.length).reverse
            foldApps H (ms1.getD entry.2.2.1 H.empty)
              (entry.2.2.2.map (evalExpr H M v_ind ρ') ++
                [foldApps H (fields.getD entry.1 H.empty) xs])
          let ty2 := curriedPi H M v_ind ((fields.take entry.1).reverse ++
            ps2.reverse) entry.2.1 fun ρ' =>
            let xs := (ρ'.take entry.2.1.length).reverse
            foldApps H (ms2.getD entry.2.2.1 H.empty)
              (entry.2.2.2.map (evalExpr H M v_ind ρ') ++
                [foldApps H (fields.getD entry.1 H.empty) xs])
          ty1 = ty2 ∧ H.IsSetoid ty1 ∧
            H.sEq ty1 ((mkRcs mns1).getD t H.empty) ((mkRcs mns2).getD t H.empty) := by
      refine ⟨by simp [mkRcs], by simp [mkRcs], fun t ht => ?_⟩
      let entry := (decl.recFieldsOf c)[t]
      let prevRev := nrRev.drop (c.fields.length - entry.1)
      obtain ⟨hfi, hocc, hparse⟩ := recFieldsOf_spec decl c t ht
      obtain ⟨hjLt, _, _, _, _⟩ := parseRecField_spec hparse
      have hgetDJ : decl.types.getD entry.2.2.1 ⟨.anonymous, [], []⟩ = decl.types[entry.2.2.1] := by
        rw [List.getD, List.getElem?_eq_getElem hjLt, Option.getD_some]
      obtain ⟨hDom12, hRecStep⟩ :=
        recField_recArgs_sound hcl huses hM hsub hwfb hlenInd hok hd hci ht hps hfs
      obtain ⟨hDom11, _⟩ :=
        recField_recArgs_sound hcl huses hM hsub hwfb hlenInd hok hd hci ht hps.refl_left
        hfs.refl_left
      obtain ⟨hDom22, _⟩ :=
        recField_recArgs_sound hcl huses hM hsub hwfb hlenInd hok hd hci ht hps.symm.refl_left
        hfs.symm.refl_left
      have hnrEq1 : packNR H M decl v_ind psCanon.reverse c fields = nrRev := hpackNR
      have hnrEq2 : packNR H M decl v_ind (canonTele H M v_ind [] decl.params ps2).reverse c fields
        = nrRev := by
        rw [hpsCanEq]; exact hpackNR
      have hLamMove : ∀ (mns : List H.Val) (psX : List H.Val)
          (hDomX : ∀ (i : Nat) (hi : i < entry.2.1.length) (xs : List H.Val),
            TeleRel H M v_ind ((fields.take entry.1).reverse ++ psX.reverse)
              ((fields.take entry.1).reverse ++ psX.reverse) (entry.2.1.take i) xs xs →
            evalExpr H M v_ind (xs.reverse ++ (fields.take entry.1).reverse ++
              psX.reverse) entry.2.1[i] =
              evalExpr H M v_ind (xs.reverse ++ prevRev ++ psCanon.reverse) entry.2.1[i] ∧
            H.IsSetoid (evalExpr H M v_ind (xs.reverse ++ (fields.take entry.1).reverse ++
              psX.reverse) entry.2.1[i])),
          (mkRcs mns).getD t H.empty =
            curriedLam H M v_ind ((fields.take entry.1).reverse ++ psX.reverse) entry.2.1 fun ρ' =>
              let xs := canonTele H M v_ind (prevRev ++ psCanon.reverse) entry.2.1
                (ρ'.take entry.2.1.length).reverse
              @dite _ (∃ (ht' : t < (decl.recFieldsOf c).length),
                  IsCanonTuple H M v_ind (nrRev.drop (c.fields.length -
                    (decl.recFieldsOf c)[t].1) ++
                    psCanon.reverse) (decl.recFieldsOf c)[t].2.1 xs)
                (Classical.propDecidable _)
                (fun h =>
                  let ht' := Classical.choose h
                  recPropNode H M decl v_ind psCanon.reverse mns (ch t ht' xs (Classical.choose_spec
                    h)))
                (fun _ => H.empty) := by
        intro mns psX hDomX
        rw [List.getD, List.getElem?_eq_getElem (by simp [mkRcs, ht]), Option.getD_some]
        simp only [mkRcs, List.getElem_mapIdx]
        symm; apply curriedLam_congr_tele
        · intro i hi xs hxs; simpa [List.append_assoc] using (hDomX i hi xs hxs).1
        · intro xs hxs
          have h1 : ((xs.reverse ++ ((fields.take entry.1).reverse ++
            psX.reverse)).take entry.2.1.length).reverse = xs := by
            rw [← hxs.length_left, take_reverse_append_len]
          have h2 : ((xs.reverse ++ (prevRev ++ psCanon.reverse)).take entry.2.1.length).reverse =
            xs := by
            rw [← hxs.length_left, take_reverse_append_len]
          rw [h1, h2]
        · intro i hi xs hxs; simpa [List.append_assoc] using (hDomX i hi xs hxs).2
      have hrc1 := hLamMove mns1 ps1 (fun i hi xs hxs => by
        have h := hDom11 i hi xs xs hxs
        have h1 := h.2.1; rw [hnrEq1] at h1
        exact ⟨h1, h.2.2⟩)
      have hrc2 := hLamMove mns2 ps2 (fun i hi xs hxs => by
        have h := hDom22 i hi xs xs hxs
        have h1 := h.2.1; rw [hnrEq2, hpsCanEq] at h1
        exact ⟨h1, h.2.2⟩)
      rw [hrc1, hrc2]
      apply curriedLam_sEq_curriedPi2
      · intro xs1 xs2 hxs
        obtain ⟨hCanTuple, hCanEq12, hIdx1, hIdx2, hAppEq⟩ := hRecStep xs1 xs2 hxs
        have hCanTuple' : IsCanonTuple H M v_ind (prevRev ++ psCanon.reverse) entry.2.1
            (canonTele H M v_ind (prevRev ++ psCanon.reverse) entry.2.1 xs1) := by
          rwa [hnrEq1] at hCanTuple
        have hCanEq12' : canonTele H M v_ind (prevRev ++ psCanon.reverse) entry.2.1 xs1 =
            canonTele H M v_ind (prevRev ++ psCanon.reverse) entry.2.1 xs2 := by
          rwa [hnrEq1] at hCanEq12
        have hIdx1' : TeleRel H M v_ind ps1.reverse psCanon.reverse decl.types[entry.2.2.1].indices
            (entry.2.2.2.map (evalExpr H M v_ind (xs1.reverse ++ (fields.take entry.1).reverse ++
              ps1.reverse)))
            (entry.2.2.2.map (evalExpr H M v_ind
              ((canonTele H M v_ind (prevRev ++ psCanon.reverse) entry.2.1 xs1).reverse ++
                prevRev ++ psCanon.reverse))) := by
          rwa [hnrEq1, hgetDJ] at hIdx1
        have hIdx2' : TeleRel H M v_ind ps2.reverse psCanon.reverse decl.types[entry.2.2.1].indices
            (entry.2.2.2.map (evalExpr H M v_ind (xs2.reverse ++ (fields.take entry.1).reverse ++
              ps2.reverse)))
            (entry.2.2.2.map (evalExpr H M v_ind
              ((canonTele H M v_ind (prevRev ++ psCanon.reverse) entry.2.1 xs1).reverse ++
                prevRev ++ psCanon.reverse))) := by
          rwa [hnrEq1, hgetDJ] at hIdx2
        have hIdx12 := teleRel_trans hIdx1' hIdx2'.symm
        let xsCan := canonTele H M v_ind (prevRev ++ psCanon.reverse) entry.2.1 xs1
        have hfieldEmpty : fields.getD entry.1 H.empty = H.empty := by
          have hfl : entry.1 < fields.length := by rw [unpackFields_length]; exact hfi
          rw [List.getD, List.getElem?_eq_getElem hfl, Option.getD_some]
          simp only [fields, unpackFields, List.getElem_map, List.getElem_range]
          have hgetF : c.fields.getD entry.1 (.sort .zero) = c.fields[entry.1] := by
            rw [List.getD, List.getElem?_eq_getElem hfi, Option.getD_some]
          rw [hgetF, ite_eq_left hocc, ite_eq_left hlev0]
        have hfoldEmpty : ∀ (ys : List H.Val), foldApps H H.empty ys = H.empty := by
          intro ys; induction ys with
          | nil => rfl
          | cons _ _ ihy => rw [foldApps_cons, H.rawApp_empty, ihy]
        have hMotiveEq := motiveTele_sEq huses hwfb.wf hlen hBelim hps hms hjLt hIdx12 hAppEq
        have htk1 : ((xs1.reverse ++ ((fields.take entry.1).reverse ++
          ps1.reverse)).take entry.2.1.length).reverse = xs1 := by
          rw [← hxs.length_left, take_reverse_append_len]
        have htk2 : ((xs2.reverse ++ ((fields.take entry.1).reverse ++
          ps2.reverse)).take entry.2.1.length).reverse = xs2 := by
          rw [← hxs.length_right, take_reverse_append_len]
        have hexCan : ∃ (ht' : t < (decl.recFieldsOf c).length),
            IsCanonTuple H M v_ind (nrRev.drop (c.fields.length - (decl.recFieldsOf c)[t].1) ++
              psCanon.reverse)
              (decl.recFieldsOf c)[t].2.1 xsCan := ⟨ht, hCanTuple'⟩
        have hIH := ih t ht xsCan hCanTuple' (hd := hjLt) hIdx12 (by
          rw [canonTele_eq_of_teleRel hIdx1', hgetDJ])
        dsimp only
        rw [htk1, htk2, ← List.append_assoc, ← List.append_assoc]
        refine ⟨hMotiveEq.1, hMotiveEq.2.2, ?_⟩
        rw [← hCanEq12', dite_eq_left hexCan, dite_eq_left hexCan, hfieldEmpty, hfoldEmpty]
        exact hIH
      · intro i hi xs1 xs2 hxs
        have h := hDom12 i hi xs1 xs2 hxs
        rw [← List.append_assoc, ← List.append_assoc]
        exact ⟨h.1, h.2.2⟩
    obtain ⟨_, hMnEq⟩ := minorTele_sEq huses hwfb.wf hlen hps hmsLen1 hmsLen2 hmns hd hci hfs hihsOk
    rw [ite_eq_left hlev0] at hMnEq
    have hCIdxsNo := (hwfb.wf.ctors_wf decl.types[d] (List.getElem_mem hd) c (List.getElem_mem
      hci)).2.1
    have hPackC := ctor_pack_sound hcl huses hM hsub hwfb hlenInd hok hd hci hps hfs
    have hCIdxsMap : c.indices.map (evalExpr H M_ind v_ind (fields.reverse ++ ps1.reverse)) =
        c.indices.map (evalExpr H M v_ind (fields.reverse ++ ps1.reverse)) :=
      List.map_congr_left fun e he => evalExpr_addIndTypesInterp_noOcc v_ind _ (hCIdxsNo e he)
    have hSameCan : canonTele H M v_ind ps1.reverse decl.types[d].indices
        (c.indices.map (evalExpr H M v_ind (fields.reverse ++ ps1.reverse))) =
        canonTele H M v_ind ps1.reverse decl.types[d].indices idxs1 := by
      rw [← hCIdxsMap, hPackC.2.2.1, hpackNR, hidxsCan]
    have hCIdxsRel : TeleRel H M v_ind ps1.reverse ps1.reverse decl.types[d].indices
        (c.indices.map (evalExpr H M v_ind (fields.reverse ++ ps1.reverse)))
        (c.indices.map (evalExpr H M v_ind (fields.reverse ++ ps1.reverse))) := by
      have hItDIndNo := decl_indices_hasIndOcc_false huses hwfb.wf decl.types[d] (List.getElem_mem
        hd)
      have hctx1 : CtxRel H M_ind v_ind (c.fields.reverse ++ decl.params.reverse)
          (fields.reverse ++ ps1.reverse) (fields.reverse ++ ps1.reverse) := by
        have hp1 : TeleRel H M_ind v_ind [] [] decl.params ps1 ps1 :=
          teleRel_congr_M (fun e he ρ =>
            (evalExpr_addIndTypesInterp_noOcc v_ind ρ (hParamsNo e he)).symm)
            hps.refl_left
        have h0 := (hp1.append (by rw [List.append_nil]; exact hfs.refl_left)).toCtxRel .nil
        simpa [List.reverse_append, List.append_nil] using h0
      have h1 := vIndexArgsWFB_teleRel hcl1 hMind hctx1
        (by rw [List.length_append, List.length_reverse, List.length_reverse, hfs.length_left,
          hps.length_left]; rfl)
        (by rw [List.length_append, List.length_reverse, List.length_reverse, hfs.length_left,
          hps.length_left]; rfl)
        (List.drop_left' (by rw [List.length_reverse, hfs.length_left]))
        (List.drop_left' (by rw [List.length_reverse, hfs.length_left]))
        (by simpa [VInductDecl.numParams] using hps.length_left)
        (by simpa [VInductDecl.numParams] using hps.length_left)
        hctorsWfb.2 (fun k hk => by
          have h0 := vTelescopeWF_closedN hcl (hwfb.wf.indices_wf decl.types[d] (List.getElem_mem
            hd)) k hk
          simpa [VInductDecl.numParams] using h0)
      rw [← hCIdxsMap]
      simpa [List.map_nil, List.reverse_nil, List.nil_append] using
        teleRel_congr_M (fun e he ρ => evalExpr_addIndTypesInterp_noOcc v_ind ρ (hItDIndNo e he)) h1
    have hwMem : H.mem H.empty (H.car (indFamilyX H M decl d us_ind ps1.reverse
        (c.indices.map (evalExpr H M v_ind (fields.reverse ++ ps1.reverse))).reverse)) := by
      have h2 := hPackC.2.2.2.2
      rw [ite_eq_left hlev0] at h2
      rw [← hCIdxsMap, h2.2, SemHierarchy.propTrue, SemHierarchy.sDisc, H.car_mkSetoid,
        H.mem_singleton]
    have hMotiveMatch := motive_eq_of_same_canon hcl huses hM hwfb hlen hok hBelim hps hms hd
      hCIdxsRel hidxs.refl_left hSameCan hwMem
    rwa [hMotiveMatch] at hMnEq

/-- Small-elimination soundness for `level = 0 ∧ largeElim = false` (`propNode_smallElim_true`):
whenever `PropNode ... d idxsCanon` exists, the motive evaluates to `H.propTrue`! -/
theorem propNode_smallElim_true {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud : VBudget} {env : VEnv} {M : ConstInterp H} {decl : VInductDecl}
    {okInd : List Nat → Prop} {us_rec : List Nat}
    (hcl : env.Closed) (huses : EnvUsesOnlyDeclared env) (hM : EnvModel H bud env M)
    (hsub : DefEqSubtermOk H bud env M)
    (hwfb : InductWFB InBound bud env decl okInd)
    (hlen : us_rec.length = decl.recUvars)
    (hok : okInd (usIndOfRec decl us_rec))
    (hlev0 : decl.level.eval (fun i => (usIndOfRec decl us_rec).getD i 0) = 0)
    (hleF : decl.largeElim = false)
    {ps1 ps2 ms1 ms2 mns1 mns2 : List H.Val}
    (hps : TeleRel H M (fun i => (usIndOfRec decl us_rec).getD i 0) [] [] decl.params ps1 ps2)
    (hms : TeleRel H (addCtorsInterp H M (addIndTypesInterp H M decl (indFamilyX H M decl)) decl)
      (fun i => us_rec.getD i 0) ps1.reverse ps2.reverse decl.motiveTele ms1 ms2)
    (hmns : TeleRel H (addCtorsInterp H M (addIndTypesInterp H M decl (indFamilyX H M decl)) decl)
      (fun i => us_rec.getD i 0) (ms1.reverse ++ ps1.reverse) (ms2.reverse ++ ps2.reverse)
      decl.minorTele mns1 mns2) :
    let us_ind := usIndOfRec decl us_rec
    let v_ind := fun i => us_ind.getD i 0
    let psCanon := canonTele H M v_ind [] decl.params ps1
    ∀ {d : Nat} {idxsCanon : List H.Val}
      (_pn : PropNode H M decl v_ind psCanon.reverse d idxsCanon)
      {hd : d < decl.types.length} {idxs1 idxs2 : List H.Val}
      (_hidxs : TeleRel H M v_ind ps1.reverse ps2.reverse decl.types[d].indices idxs1 idxs2)
      (_hidxsCan : canonTele H M v_ind ps1.reverse decl.types[d].indices idxs1 = idxsCanon),
      foldApps H (ms1.getD d H.empty) (idxs1 ++ [H.empty]) = H.propTrue := by
  intro us_ind v_ind psCanon
  have hElim0 : elimUnivOfRec decl us_rec = 0 := by simp [elimUnivOfRec, hleF]
  have hBelim : InBound (elimUnivOfRec decl us_rec) := by rw [hElim0]; exact H.inBound_zero
  intro d idxsCanon pn hd idxs1 idxs2 hidxs hidxsCan
  have hEq := recPropNode_sEq hcl huses hM hsub hwfb hlen hok hBelim hlev0 hps hms hmns pn hidxs
    hidxsCan
  have hIndMem : H.mem H.empty (H.car (indFamilyX H M decl d us_ind ps1.reverse idxs1.reverse)) :=
    by
    dsimp only [indFamilyX]
    rw [ite_eq_left hlev0, List.reverse_reverse, List.reverse_reverse]
    have hgetD : decl.types.getD d ⟨.anonymous, [], []⟩ = decl.types[d] := by
      rw [List.getD, List.getElem?_eq_getElem hd, Option.getD_some]
    rw [hgetD, hidxsCan, propOfPred_pos H ⟨pn⟩, SemHierarchy.propTrue, SemHierarchy.sDisc,
      H.car_mkSetoid, H.mem_singleton]
  have hSInd : H.IsSetoid (indFamilyX H M decl d us_ind ps1.reverse idxs1.reverse) := by
    dsimp only [indFamilyX]; rw [ite_eq_left hlev0]
    exact H.isSetoid_of_mem_USetoid ((H.mem_USetoid_zero (h0 :=
      H.inBound_zero)).mpr (propOfPred_mem_propSet H _))
  have hMot := motiveTele_sEq huses hwfb.wf hlen hBelim hps hms hd hidxs (hSInd.sEq_refl hIndMem)
  have hMemProp : H.mem (foldApps H (ms1.getD d H.empty) (idxs1 ++ [H.empty])) H.propSet := by
    have h1 := hMot.2.1
    have hU0 : H.USetoid (elimUnivOfRec decl us_rec) hBelim = H.USetoid 0 H.inBound_zero := by
      congr 1
    rw [hU0, H.mem_USetoid_zero (h0 := H.inBound_zero)] at h1
    exact h1
  rcases H.mem_propSet.mp hMemProp with hf | ht
  · rw [hf, SemHierarchy.propFalse, H.sEq_sDisc] at hEq
    exact False.elim (H.not_mem_empty _ hEq.1)
  · exact ht

end

end LeanQbe.T.Examples.LeanKernel.Spec.Model
