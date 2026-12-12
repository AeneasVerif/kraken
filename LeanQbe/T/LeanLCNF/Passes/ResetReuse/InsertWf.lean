module

public import LeanQbe.T.LeanLCNF.Passes.ResetReuse.Expand
public import LeanQbe.T.LeanLCNF.Passes.ResetReuse.InsertSound


/-!
# `NoOrphanReuse` Preservation & Complete `.reset`/`.reuse` Elimination (`InsertWf`)

Proves `insertResetReuse` -> `NoOrphanReuse []` preservation and `fbipCode_noResetReuse` /
`fbipDecl_noResetReuse` / `fbipMod_noResetReuse`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.LeanLCNF.Passes.ResetReuse

open LeanQbe.T
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Sem
open LeanQbe.T.LeanLCNF.Passes

/-! ## 1. `NoOrphanReuse` Preservation Across `insertResetReuse` and `fbipCode_noResetReuse` -/

mutual
theorem noOrphanReuse_of_noResetReuse :
    ∀ (c : LcCode) (toks : List Nat),
      codeHasResetReuse c = false → NoOrphanReuse toks c = true
  | .let_ _ _ v k, _, h => by
    simp only [codeHasResetReuse, Bool.or_eq_false_iff] at h
    cases v with
    | reset _ _ => simp [valHasResetReuse] at h
    | reuse _ _ _ _ => simp [valHasResetReuse] at h
    | _ => exact noOrphanReuse_of_noResetReuse k _ h.2
  | .jp _ _ body k, _, h => by
    simp only [codeHasResetReuse, Bool.or_eq_false_iff] at h
    simp only [NoOrphanReuse, Bool.and_eq_true]
    exact ⟨noOrphanReuse_of_noResetReuse body _ h.1, noOrphanReuse_of_noResetReuse k _ h.2⟩
  | .cases _ alts, toks, h => altsNoOrphanReuse_of_noResetReuse alts toks h
  | .oset _ _ _ k, toks, h | .uset _ _ _ k, toks, h | .sset _ _ _ _ _ k, toks, h
  | .setTag _ _ k, toks, h | .inc _ _ _ k, toks, h | .dec _ _ _ k, toks, h
  | .del _ k, toks, h => noOrphanReuse_of_noResetReuse k toks h
  | .jmp _ _, _, _ | .ret _, _, _ | .unreach, _, _ => rfl

theorem altsNoOrphanReuse_of_noResetReuse :
    ∀ (alts : List (LcPat × LcCode)) (toks : List Nat),
      altsHasResetReuse alts = false → altsNoOrphanReuse toks alts = true
  | [], _, _ => rfl
  | (_, b) :: rest, toks, h => by
    simp only [altsHasResetReuse, Bool.or_eq_false_iff] at h
    simp only [altsNoOrphanReuse, Bool.and_eq_true]
    exact ⟨noOrphanReuse_of_noResetReuse b toks h.1,
      altsNoOrphanReuse_of_noResetReuse rest toks h.2⟩
end

mutual
private theorem noOrphanReuse_mono :
    ∀ (c : LcCode) {t₁ t₂ : List Nat},
      (∀ x, t₁.contains x = true → t₂.contains x = true) →
      NoOrphanReuse t₁ c = true → NoOrphanReuse t₂ c = true
  | .let_ z ty v k, t₁, t₂, hsub, h => by
    by_cases hres : ∃ m o, v = .reset m o
    · rcases hres with ⟨m, o, rfl⟩
      simp only [NoOrphanReuse, Bool.and_eq_true] at h ⊢
      refine ⟨h.1, noOrphanReuse_mono k (fun x hx => ?_) h.2⟩
      simp only [List.contains_iff_mem, List.mem_cons, List.mem_filter] at hx ⊢
      rcases hx with rfl | ⟨hx1, hx2⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨List.contains_iff_mem.mp (hsub x (List.contains_iff_mem.mpr hx1)), hx2⟩
    · have hnr : ∀ m o, v ≠ .reset m o := fun m o hm => hres ⟨m, o, hm⟩
      by_cases hru : ∃ y ci u as, v = .reuse y ci u as
      · rcases hru with ⟨y, ci, u, as, rfl⟩
        simp only [NoOrphanReuse, Bool.and_eq_true] at h ⊢
        refine ⟨hsub y h.1, noOrphanReuse_mono k (fun x hx => ?_) h.2⟩
        simp only [List.contains_iff_mem, List.mem_filter] at hx ⊢
        exact ⟨List.contains_iff_mem.mp (hsub x (List.contains_iff_mem.mpr hx.1)), hx.2⟩
      · have hnru : ∀ y ci u as, v ≠ .reuse y ci u as :=
          fun y ci u as hm => hru ⟨y, ci, u, as, hm⟩
        have hv1 : NoOrphanReuse t₁ (.let_ z ty v k) = NoOrphanReuse (t₁.filter (· != z)) k := by
          cases v <;> first | rfl | (exfalso; exact hnr _ _ rfl) | (exfalso; exact hnru _ _ _ _ rfl)
        have hv2 : NoOrphanReuse t₂ (.let_ z ty v k) = NoOrphanReuse (t₂.filter (· != z)) k := by
          cases v <;> first | rfl | (exfalso; exact hnr _ _ rfl) | (exfalso; exact hnru _ _ _ _ rfl)
        rw [hv1] at h; rw [hv2]
        refine noOrphanReuse_mono k (fun x hx => ?_) h
        simp only [List.contains_iff_mem, List.mem_filter] at hx ⊢
        exact ⟨List.contains_iff_mem.mp (hsub x (List.contains_iff_mem.mpr hx.1)), hx.2⟩
  | .jp _ ps body k, _, _, hsub, h => by
    simp only [NoOrphanReuse, Bool.and_eq_true] at h ⊢
    refine ⟨noOrphanReuse_mono body (fun x hx => ?_) h.1, noOrphanReuse_mono k hsub h.2⟩
    simp only [List.contains_iff_mem, List.mem_filter] at hx ⊢
    exact ⟨List.contains_iff_mem.mp (hsub x (List.contains_iff_mem.mpr hx.1)), hx.2⟩
  | .cases _ alts, _, _, hsub, h => altsNoOrphanReuse_mono alts hsub h
  | .oset _ _ _ k, _, _, hsub, h | .uset _ _ _ k, _, _, hsub, h
  | .sset _ _ _ _ _ k, _, _, hsub, h | .setTag _ _ k, _, _, hsub, h
  | .inc _ _ _ k, _, _, hsub, h | .dec _ _ _ k, _, _, hsub, h | .del _ k, _, _, hsub, h =>
    noOrphanReuse_mono k hsub h
  | .jmp _ _, _, _, _, _ | .ret _, _, _, _, _ | .unreach, _, _, _, _ => rfl

private theorem altsNoOrphanReuse_mono :
    ∀ (alts : List (LcPat × LcCode)) {t₁ t₂ : List Nat},
      (∀ x, t₁.contains x = true → t₂.contains x = true) →
      altsNoOrphanReuse t₁ alts = true → altsNoOrphanReuse t₂ alts = true
  | [], _, _, _, _ => rfl
  | (_, b) :: rest, _, _, hsub, h => by
    simp only [altsNoOrphanReuse, Bool.and_eq_true] at h ⊢
    exact ⟨noOrphanReuse_mono b hsub h.1, altsNoOrphanReuse_mono rest hsub h.2⟩
end

private theorem sub_cons_filter_self (tok : Nat) (toks : List Nat) :
    ∀ x, toks.contains x = true → (tok :: toks.filter (· != tok)).contains x = true := by
  intro x hx
  simp only [List.contains_iff_mem, List.mem_cons, List.mem_filter] at hx ⊢
  by_cases hxt : x = tok
  · exact Or.inl hxt
  · exact Or.inr ⟨hx, bne_iff_ne.mpr hxt⟩

private theorem sub_filter_cons_ne {tok z : Nat} (hne : tok ≠ z) (toks : List Nat) :
    ∀ x, (tok :: (toks.filter (· != z)).filter (· != tok)).contains x = true →
      ((tok :: toks.filter (· != tok)).filter (· != z)).contains x = true := by
  intro x hx
  simp only [List.contains_iff_mem, List.mem_cons, List.mem_filter] at hx ⊢
  rcases hx with rfl | ⟨⟨hx1, hxz⟩, hxt⟩
  · exact ⟨Or.inl rfl, bne_iff_ne.mpr hne⟩
  · exact ⟨Or.inr ⟨hx1, hxt⟩, hxz⟩

private theorem finalizeReuseAlts_noOrphan (rcMode : Bool) (tok : Nat) :
    ∀ (alts : List (LcPat × LcCode × Bool)) (toks : List Nat),
      (∀ p ∈ alts, NoOrphanReuse toks p.2.1 = true) →
      altsNoOrphanReuse toks (finalizeReuseAlts rcMode tok alts) = true
  | [], _, _ => rfl
  | (pat, b, ch) :: rest, toks, hall => by
    have hb := hall (pat, b, ch) List.mem_cons_self
    have hr := finalizeReuseAlts_noOrphan rcMode tok rest toks
      (fun p hp => hall p (List.mem_cons_of_mem _ hp))
    simp only [finalizeReuseAlts, altsNoOrphanReuse, Bool.and_eq_true]
    refine ⟨?_, hr⟩
    cases ch || !rcMode <;> simp only [↓reduceIte, Bool.false_eq_true, NoOrphanReuse] <;> exact hb

mutual
private theorem substReuse_noOrphan (rcMode : Bool) (tok : Nat) (ci : LcCtor) (relaxed : Bool) :
    ∀ (c : LcCode) (toks : List Nat),
      codeMaxId c < tok → NoOrphanReuse toks c = true →
      NoOrphanReuse (tok :: toks.filter (· != tok)) (substReuse rcMode tok ci relaxed c).1 = true
  | .let_ z ty v k, toks, hmax, hno => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    have hzne : tok ≠ z := Nat.ne_of_gt hmax.1
    cases v with
    | ctor ci' ys =>
      simp only [NoOrphanReuse] at hno
      simp only [substReuse]
      split
      · simp only [NoOrphanReuse, List.contains_cons, beq_self_eq_true, Bool.true_or, Bool.true_and]
        refine noOrphanReuse_mono k (fun x hx => ?_) hno
        simp only [List.contains_iff_mem, List.mem_filter, List.mem_cons] at hx ⊢
        by_cases hxt : x = tok
        · exact ⟨Or.inl hxt, hx.2⟩
        · exact ⟨Or.inr ⟨hx.1, bne_iff_ne.mpr hxt⟩, hx.2⟩
      · simp only [NoOrphanReuse]
        exact noOrphanReuse_mono _ (sub_filter_cons_ne hzne toks)
          (substReuse_noOrphan rcMode tok ci relaxed k (toks.filter (· != z)) hmax.2.2 hno)
    | reset m orig =>
      simp only [NoOrphanReuse, Bool.and_eq_true] at hno
      simp only [substReuse]
      split
      · simp only [NoOrphanReuse, Bool.and_eq_true]
        refine ⟨hno.1, noOrphanReuse_mono k (fun x hx => ?_) hno.2⟩
        simp only [List.contains_iff_mem, List.mem_cons, List.mem_filter] at hx ⊢
        rcases hx with rfl | ⟨hx1, hxz⟩
        · exact Or.inl rfl
        · by_cases hxt : x = tok
          · exact Or.inr ⟨Or.inl hxt, hxz⟩
          · exact Or.inr ⟨Or.inr ⟨hx1, bne_iff_ne.mpr hxt⟩, hxz⟩
      · simp only [NoOrphanReuse, Bool.and_eq_true]
        refine ⟨hno.1, ?_⟩
        have ih := substReuse_noOrphan rcMode tok ci relaxed k
          (z :: toks.filter (· != z)) hmax.2.2 hno.2
        refine noOrphanReuse_mono _ (fun x hx => ?_) ih
        simp only [List.contains_iff_mem, List.mem_cons, List.mem_filter] at hx ⊢
        rcases hx with rfl | ⟨rfl | ⟨hx1, hxz⟩, hxt⟩
        · exact Or.inr ⟨Or.inl rfl, bne_iff_ne.mpr hzne⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨Or.inr ⟨hx1, hxt⟩, hxz⟩
    | reuse y ci' upd ys =>
      simp only [NoOrphanReuse, Bool.and_eq_true] at hno
      simp only [substReuse]
      split
      · simp only [NoOrphanReuse, Bool.and_eq_true]
        refine ⟨sub_cons_filter_self tok toks y hno.1,
          noOrphanReuse_mono k (fun x hx => ?_) hno.2⟩
        simp only [List.contains_iff_mem, List.mem_filter, List.mem_cons] at hx ⊢
        by_cases hxt : x = tok
        · exact ⟨Or.inl hxt, hx.2⟩
        · exact ⟨Or.inr ⟨hx.1, bne_iff_ne.mpr hxt⟩, hx.2⟩
      · simp only [NoOrphanReuse, Bool.and_eq_true]
        exact ⟨sub_cons_filter_self tok toks y hno.1,
          noOrphanReuse_mono _ (sub_filter_cons_ne hzne toks)
            (substReuse_noOrphan rcMode tok ci relaxed k (toks.filter (· != z)) hmax.2.2 hno.2)⟩
    | lit _ | erased | ap _ _ | oproj _ _ | uproj _ _ | sproj _ _ _
    | fap _ _ | pap _ _ | box _ _ | unbox _ | isShared _ =>
      simp only [NoOrphanReuse] at hno
      simp only [substReuse]
      split
      · simp only [NoOrphanReuse]
        refine noOrphanReuse_mono k (fun x hx => ?_) hno
        simp only [List.contains_iff_mem, List.mem_filter, List.mem_cons] at hx ⊢
        by_cases hxt : x = tok
        · exact ⟨Or.inl hxt, hx.2⟩
        · exact ⟨Or.inr ⟨hx.1, bne_iff_ne.mpr hxt⟩, hx.2⟩
      · simp only [NoOrphanReuse]
        exact noOrphanReuse_mono _ (sub_filter_cons_ne hzne toks)
          (substReuse_noOrphan rcMode tok ci relaxed k (toks.filter (· != z)) hmax.2.2 hno)
  | .inc _ _ _ k, toks, hmax, hno => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    exact substReuse_noOrphan rcMode tok ci relaxed k toks hmax.2 hno
  | .dec _ _ _ k, toks, hmax, hno => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    exact substReuse_noOrphan rcMode tok ci relaxed k toks hmax.2 hno
  | .uset _ _ _ k, toks, hmax, hno => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    simp only [substReuse]
    split
    · exact noOrphanReuse_mono _ (sub_cons_filter_self tok toks) hno
    · exact substReuse_noOrphan rcMode tok ci relaxed k toks hmax.2.2 hno
  | .sset _ _ _ _ _ k, toks, hmax, hno => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    simp only [substReuse]
    split
    · exact noOrphanReuse_mono _ (sub_cons_filter_self tok toks) hno
    · exact substReuse_noOrphan rcMode tok ci relaxed k toks hmax.2.2 hno
  | .cases _ alts, toks, hmax, hno => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    simp only [substReuse]
    split
    · exact finalizeReuseAlts_noOrphan rcMode tok _ _
        (substReuseAlts_noOrphan rcMode tok ci relaxed alts toks hmax.2 hno)
    · exact noOrphanReuse_mono _ (sub_cons_filter_self tok toks) hno
  | .jp _ _ _ _, toks, _, hno | .jmp _ _, toks, _, hno | .ret _, toks, _, hno
  | .unreach, toks, _, hno | .oset _ _ _ _, toks, _, hno | .setTag _ _ _, toks, _, hno
  | .del _ _, toks, _, hno => by
    simp only [substReuse]
    exact noOrphanReuse_mono _ (sub_cons_filter_self tok toks) hno

private theorem substReuseAlts_noOrphan (rcMode : Bool) (tok : Nat) (ci : LcCtor) (relaxed : Bool) :
    ∀ (alts : List (LcPat × LcCode)) (toks : List Nat),
      altsMaxId alts < tok → altsNoOrphanReuse toks alts = true →
      ∀ p ∈ (substReuseAlts rcMode tok ci relaxed alts).1,
        NoOrphanReuse (tok :: toks.filter (· != tok)) p.2.1 = true
  | [], _, _, _, _, hp => by simp only [substReuseAlts] at hp; nomatch hp
  | (_, b) :: rest, toks, hmax, hno, p, hp => by
    simp only [altsMaxId, Nat.max_lt] at hmax
    simp only [altsNoOrphanReuse, Bool.and_eq_true] at hno
    simp only [substReuseAlts] at hp
    rcases List.mem_cons.mp hp with rfl | hmem
    · exact substReuse_noOrphan rcMode tok ci relaxed b toks hmax.1 hno.1
    · exact substReuseAlts_noOrphan rcMode tok ci relaxed rest toks hmax.2 hno.2 p hmem
end

private theorem tryInsertPreRc_noOrphan (x : Nat) (ci : LcCtor) (relaxed : Bool)
    (c : LcCode) (toks : List Nat) (n : Nat) (hxlt : x < n) (hmax : codeMaxId c < n)
    (hno : NoOrphanReuse toks c = true) :
    let (c', n') := (tryInsertPreRc x ci relaxed c).run n
    n ≤ n' ∧ codeMaxId c' < n' ∧ NoOrphanReuse toks c' = true := by
  unfold tryInsertPreRc
  rw [passM_bind_run, freshId_run]
  dsimp only
  by_cases hch : (substReuse false n ci relaxed c).2 = true
  · simp only [hch, ↓reduceIte, passM_pure_run, NoOrphanReuse, Bool.and_eq_true]
    have hs := substReuse_maxId false n ci relaxed c (n := n + 1) (by omega) (by omega)
    have hne : (n != x) = true := bne_iff_ne.mpr (Nat.ne_of_gt hxlt)
    refine ⟨by omega, ?_, ⟨⟨rfl, rfl⟩, hne⟩,
      substReuse_noOrphan false n ci relaxed c toks hmax hno⟩
    simp only [codeMaxId, valMaxId, Nat.max_lt]
    exact ⟨by omega, by omega, hs⟩
  · have hchF := Bool.eq_false_iff.mpr hch
    simp only [hchF, Bool.false_eq_true, ↓reduceIte, passM_pure_run]
    exact ⟨by omega, by omega, hno⟩

mutual
private theorem insertAtDeathRc_noOrphan (x : Nat) (ci : LcCtor) (relaxed : Bool) :
    ∀ (c : LcCode) (toks : List Nat) (n : Nat),
      x < n → codeMaxId c < n → NoOrphanReuse toks c = true →
      let (c', n') := (insertAtDeathRc x ci relaxed c).run n
      n ≤ n' ∧ codeMaxId c' < n' ∧ NoOrphanReuse toks c' = true
  | .dec y m chk k, toks, n, hxlt, hmax, hno => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    rw [insertAtDeathRc_eq_1]
    by_cases hyx : (y == x) = true
    · simp only [hyx, ↓reduceIte]
      by_cases hc : (m == 1 && !codeUsesVar x k) = true
      · simp only [hc, ↓reduceIte, passM_bind_run, freshId_run]
        by_cases hch : (substReuse true n ci relaxed k).2 = true
        · simp only [hch, ↓reduceIte, passM_pure_run, NoOrphanReuse, Bool.and_eq_true]
          have hs := substReuse_maxId true n ci relaxed k (n := n + 1) (by omega) (by omega)
          have hne : (n != x) = true := bne_iff_ne.mpr (Nat.ne_of_gt hxlt)
          refine ⟨by omega, ?_, ⟨⟨rfl, rfl⟩, hne⟩,
            substReuse_noOrphan true n ci relaxed k toks hmax.2 hno⟩
          simp only [codeMaxId, valMaxId, Nat.max_lt]; exact ⟨by omega, by omega, hs⟩
        · have hchF := Bool.eq_false_iff.mpr hch
          simp only [hchF, Bool.false_eq_true, ↓reduceIte, passM_pure_run]
          exact ⟨by omega, by simp only [codeMaxId, Nat.max_lt]; omega, hno⟩
      · simp only [hc, Bool.false_eq_true, ↓reduceIte, passM_pure_run]
        exact ⟨Nat.le_refl n, by simp only [codeMaxId, Nat.max_lt]; omega, hno⟩
    · simp only [hyx, Bool.false_eq_true, ↓reduceIte, passM_bind_run, passM_pure_run]
      have ih := insertAtDeathRc_noOrphan x ci relaxed k toks n hxlt hmax.2 hno
      refine ⟨ih.1, ?_, ih.2.2⟩
      simp only [codeMaxId, Nat.max_lt]; exact ⟨Nat.lt_of_lt_of_le hmax.1 ih.1, ih.2.1⟩
  | .let_ z ty v k, toks, n, hxlt, hmax, hno => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    rw [insertAtDeathRc_eq_2]
    by_cases hst : (z == x || valIsCtorUsing x v || valIsOwnedUse x v) = true
    · simp only [hst, ↓reduceIte, passM_pure_run]
      exact ⟨Nat.le_refl n, by simp only [codeMaxId, Nat.max_lt]; exact hmax, hno⟩
    · simp only [hst, Bool.false_eq_true, ↓reduceIte, passM_bind_run, passM_pure_run]
      cases v with
      | reset m orig =>
        simp only [NoOrphanReuse, Bool.and_eq_true] at hno ⊢
        have ih := insertAtDeathRc_noOrphan x ci relaxed k (z :: toks.filter (· != z)) n
          hxlt hmax.2.2 hno.2
        refine ⟨ih.1, ?_, hno.1, ih.2.2⟩
        simp only [codeMaxId, Nat.max_lt]
        exact ⟨Nat.lt_of_lt_of_le hmax.1 ih.1, Nat.lt_of_lt_of_le hmax.2.1 ih.1, ih.2.1⟩
      | reuse y ci' upd ys =>
        simp only [NoOrphanReuse, Bool.and_eq_true] at hno ⊢
        have ih := insertAtDeathRc_noOrphan x ci relaxed k (toks.filter (· != z)) n
          hxlt hmax.2.2 hno.2
        refine ⟨ih.1, ?_, hno.1, ih.2.2⟩
        simp only [codeMaxId, Nat.max_lt]
        exact ⟨Nat.lt_of_lt_of_le hmax.1 ih.1, Nat.lt_of_lt_of_le hmax.2.1 ih.1, ih.2.1⟩
      | lit _ | erased | ap _ _ | ctor _ _ | oproj _ _ | uproj _ _ | sproj _ _ _
      | fap _ _ | pap _ _ | box _ _ | unbox _ | isShared _ =>
        simp only [NoOrphanReuse] at hno ⊢
        have ih := insertAtDeathRc_noOrphan x ci relaxed k (toks.filter (· != z)) n
          hxlt hmax.2.2 hno
        refine ⟨ih.1, ?_, ih.2.2⟩
        simp only [codeMaxId, Nat.max_lt]
        exact ⟨Nat.lt_of_lt_of_le hmax.1 ih.1, Nat.lt_of_lt_of_le hmax.2.1 ih.1, ih.2.1⟩
  | .inc y m chk k, toks, n, hxlt, hmax, hno => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    rw [insertAtDeathRc_eq_3]
    by_cases hyx : (y == x) = true
    · simp only [hyx, ↓reduceIte, passM_pure_run]
      exact ⟨Nat.le_refl n, by simp only [codeMaxId, Nat.max_lt]; exact hmax, hno⟩
    · simp only [hyx, Bool.false_eq_true, ↓reduceIte, passM_bind_run, passM_pure_run]
      have ih := insertAtDeathRc_noOrphan x ci relaxed k toks n hxlt hmax.2 hno
      refine ⟨ih.1, ?_, ih.2.2⟩
      simp only [codeMaxId, Nat.max_lt]; exact ⟨Nat.lt_of_lt_of_le hmax.1 ih.1, ih.2.1⟩
  | .cases discr alts, toks, n, hxlt, hmax, hno => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    rw [insertAtDeathRc_eq_4]
    by_cases hu : codeUsesVar x (.cases discr alts) = true
    · simp only [hu, ↓reduceIte]
      by_cases hdx : (discr == x) = true
      · simp only [hdx, ↓reduceIte, passM_pure_run]
        exact ⟨Nat.le_refl n, by simp only [codeMaxId, Nat.max_lt]; exact hmax, hno⟩
      · simp only [hdx, Bool.false_eq_true, ↓reduceIte, passM_bind_run, passM_pure_run]
        have ih := insertAtDeathRcAlts_noOrphan x ci relaxed alts toks n hxlt hmax.2 hno
        refine ⟨ih.1, ?_, ih.2.2⟩
        simp only [codeMaxId, Nat.max_lt]; exact ⟨Nat.lt_of_lt_of_le hmax.1 ih.1, ih.2.1⟩
    · simp only [hu, Bool.false_eq_true, ↓reduceIte, passM_pure_run]
      exact ⟨Nat.le_refl n, by simp only [codeMaxId, Nat.max_lt]; exact hmax, hno⟩
  | .jp _ _ _ _, _, n, _, hmax, hno | .jmp _ _, _, n, _, hmax, hno
  | .ret _, _, n, _, hmax, hno | .unreach, _, n, _, hmax, hno
  | .oset _ _ _ _, _, n, _, hmax, hno | .uset _ _ _ _, _, n, _, hmax, hno
  | .sset _ _ _ _ _ _, _, n, _, hmax, hno | .setTag _ _ _, _, n, _, hmax, hno
  | .del _ _, _, n, _, hmax, hno => by
    dsimp only [insertAtDeathRc]; rw [passM_pure_run]
    exact ⟨Nat.le_refl n, hmax, hno⟩

private theorem insertAtDeathRcAlts_noOrphan (x : Nat) (ci : LcCtor) (relaxed : Bool) :
    ∀ (alts : List (LcPat × LcCode)) (toks : List Nat) (n : Nat),
      x < n → altsMaxId alts < n → altsNoOrphanReuse toks alts = true →
      let (alts', n') := (insertAtDeathRcAlts x ci relaxed alts).run n
      n ≤ n' ∧ altsMaxId alts' < n' ∧ altsNoOrphanReuse toks alts' = true
  | [], _, n, _, _, _ => by
    rw [insertAtDeathRcAlts_eq_1, passM_pure_run]
    exact ⟨Nat.le_refl n, by simp only [altsMaxId]; omega, rfl⟩
  | (_, b) :: rest, toks, n, hxlt, hmax, hno => by
    simp only [altsMaxId, Nat.max_lt] at hmax
    simp only [altsNoOrphanReuse, Bool.and_eq_true] at hno
    rw [insertAtDeathRcAlts_eq_2, passM_bind_run, passM_bind_run, passM_pure_run]
    have ihB := insertAtDeathRc_noOrphan x ci relaxed b toks n hxlt hmax.1 hno.1
    let rb := (insertAtDeathRc x ci relaxed b).run n
    have ihR := insertAtDeathRcAlts_noOrphan x ci relaxed rest toks rb.2
      (Nat.lt_of_lt_of_le hxlt ihB.1) (Nat.lt_of_lt_of_le hmax.2 ihB.1) hno.2
    refine ⟨Nat.le_trans ihB.1 ihR.1, ?_, ?_⟩
    · simp only [altsMaxId, Nat.max_lt]; exact ⟨Nat.lt_of_lt_of_le ihB.2.1 ihR.1, ihR.2.1⟩
    · simp only [altsNoOrphanReuse, Bool.and_eq_true]; exact ⟨ihB.2.2, ihR.2.2⟩
end

mutual
private theorem insertAtDeathPreRcGo_noOrphan (x : Nat) (ci : LcCtor) (relaxed : Bool) :
    ∀ (c : LcCode) (toks : List Nat) (n : Nat),
      x < n → codeMaxId c < n → NoOrphanReuse toks c = true →
      let ((c', _), n') := (insertAtDeathPreRcGo x ci relaxed c).run n
      n ≤ n' ∧ codeMaxId c' < n' ∧ NoOrphanReuse toks c' = true
  | .cases discr alts, toks, n, hxlt, hmax, hno => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    rw [insertAtDeathPreRcGo_eq_1]
    by_cases hu : codeUsesVar x (.cases discr alts) = true
    · simp only [hu, ↓reduceIte]
      by_cases hdx : (discr == x) = true
      · simp only [hdx, ↓reduceIte, passM_pure_run]
        exact ⟨Nat.le_refl n, by simp only [codeMaxId, Nat.max_lt]; exact hmax, hno⟩
      · simp only [hdx, Bool.false_eq_true, ↓reduceIte, passM_bind_run, passM_pure_run]
        have ih := insertAtDeathPreRcAlts_noOrphan x ci relaxed alts toks n hxlt hmax.2 hno
        refine ⟨ih.1, ?_, ih.2.2⟩
        simp only [codeMaxId, Nat.max_lt]; exact ⟨Nat.lt_of_lt_of_le hmax.1 ih.1, ih.2.1⟩
    · simp only [hu, Bool.false_eq_true, ↓reduceIte, passM_pure_run]
      exact ⟨Nat.le_refl n, by simp only [codeMaxId, Nat.max_lt]; exact hmax, hno⟩
  | .jp j ps body k, toks, n, hxlt, hmax, hno => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    simp only [NoOrphanReuse, Bool.and_eq_true] at hno
    rw [insertAtDeathPreRcGo_eq_2]
    by_cases hsh : ps.any (·.id == x) = true
    · simp only [hsh, ↓reduceIte, passM_bind_run, passM_pure_run]
      have ihK := insertAtDeathPreRcGo_noOrphan x ci relaxed k toks n hxlt hmax.2.2.2 hno.2
      refine ⟨ihK.1, ?_, ?_⟩
      · simp only [codeMaxId, Nat.max_lt]
        exact ⟨Nat.lt_of_lt_of_le hmax.1 ihK.1, Nat.lt_of_lt_of_le hmax.2.1 ihK.1,
          Nat.lt_of_lt_of_le hmax.2.2.1 ihK.1, ihK.2.1⟩
      · simp only [NoOrphanReuse, Bool.and_eq_true]; exact ⟨hno.1, ihK.2.2⟩
    · have hshF := Bool.eq_false_iff.mpr hsh
      simp only [hshF, Bool.false_eq_true, ↓reduceIte, passM_bind_run, passM_pure_run]
      have ihK := insertAtDeathPreRcGo_noOrphan x ci relaxed k toks n hxlt hmax.2.2.2 hno.2
      let rk := (insertAtDeathPreRcGo x ci relaxed k).run n
      have ihB := insertAtDeathPreRcGo_noOrphan x ci relaxed body
        (toks.filter fun t => !ps.any (·.id == t)) rk.2
        (Nat.lt_of_lt_of_le hxlt ihK.1) (Nat.lt_of_lt_of_le hmax.2.2.1 ihK.1) hno.1
      refine ⟨Nat.le_trans ihK.1 ihB.1, ?_, ?_⟩
      · simp only [codeMaxId, Nat.max_lt]
        exact ⟨Nat.lt_of_lt_of_le hmax.1 (Nat.le_trans ihK.1 ihB.1),
          Nat.lt_of_lt_of_le hmax.2.1 (Nat.le_trans ihK.1 ihB.1),
          ihB.2.1, Nat.lt_of_lt_of_le ihK.2.1 ihB.1⟩
      · simp only [NoOrphanReuse, Bool.and_eq_true]; exact ⟨ihB.2.2, ihK.2.2⟩
  | .let_ z ty v k, toks, n, hxlt, hmax, hno => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    rw [insertAtDeathPreRcGo_eq_3]
    by_cases hct : valIsCtorUsing x v = true
    · simp only [hct, ↓reduceIte, passM_pure_run]
      exact ⟨Nat.le_refl n, by simp only [codeMaxId, Nat.max_lt]; exact hmax, hno⟩
    · simp only [hct, Bool.false_eq_true, ↓reduceIte]
      by_cases hzx : (z == x) = true
      · simp only [hzx, ↓reduceIte, passM_pure_run]
        exact ⟨Nat.le_refl n, by simp only [codeMaxId, Nat.max_lt]; exact hmax, hno⟩
      · simp only [hzx, Bool.false_eq_true, ↓reduceIte, passM_bind_run]
        let toksK : List Nat :=
          match v with
          | .reset _ _ => z :: toks.filter (· != z)
          | _ => toks.filter (· != z)
        have hnoK : NoOrphanReuse toksK k = true := by
          cases v <;> simp only [NoOrphanReuse, Bool.and_eq_true] at hno <;>
            first | exact hno.2 | exact hno
        have hwrap : ∀ {k1 : LcCode}, NoOrphanReuse toksK k1 = true →
            NoOrphanReuse toks (.let_ z ty v k1) = true := by
          intro k1 hk1
          cases v <;> simp only [NoOrphanReuse, Bool.and_eq_true] at hno ⊢ <;>
            first | exact ⟨hno.1, hk1⟩ | exact hk1
        have ihK := insertAtDeathPreRcGo_noOrphan x ci relaxed k toksK n hxlt hmax.2.2 hnoK
        let rk := (insertAtDeathPreRcGo x ci relaxed k).run n
        have hbase : n ≤ rk.2 ∧ codeMaxId (.let_ z ty v rk.1.1) < rk.2 ∧
            NoOrphanReuse toks (.let_ z ty v rk.1.1) = true := by
          refine ⟨ihK.1, ?_, hwrap ihK.2.2⟩
          simp only [codeMaxId, Nat.max_lt]
          exact ⟨Nat.lt_of_lt_of_le hmax.1 ihK.1, Nat.lt_of_lt_of_le hmax.2.1 ihK.1, ihK.2.1⟩
        by_cases hfnd : rk.1.2 = true
        · simp only [show ((insertAtDeathPreRcGo x ci relaxed k).run n) = rk from rfl,
            hfnd, ↓reduceIte, passM_pure_run]; exact hbase
        · have hfndF := Bool.eq_false_iff.mpr hfnd
          simp only [show ((insertAtDeathPreRcGo x ci relaxed k).run n) = rk from rfl,
            hfndF, Bool.false_eq_true, ↓reduceIte]
          by_cases hown : valIsOwnedUse x v = true
          · simp only [hown, ↓reduceIte, passM_pure_run]; exact hbase
          · simp only [hown, Bool.false_eq_true, ↓reduceIte]
            by_cases hvu : valUsesVar x v = true
            · simp only [hvu, ↓reduceIte, passM_bind_run, passM_pure_run]
              have htry := tryInsertPreRc_noOrphan x ci relaxed rk.1.1 toksK rk.2
                (Nat.lt_of_lt_of_le hxlt ihK.1) ihK.2.1 ihK.2.2
              refine ⟨Nat.le_trans ihK.1 htry.1, ?_, hwrap htry.2.2⟩
              simp only [codeMaxId, Nat.max_lt]
              exact ⟨Nat.lt_of_lt_of_le hmax.1 (Nat.le_trans ihK.1 htry.1),
                Nat.lt_of_lt_of_le hmax.2.1 (Nat.le_trans ihK.1 htry.1), htry.2.1⟩
            · simp only [hvu, Bool.false_eq_true, ↓reduceIte, passM_pure_run]; exact hbase
  | .uset z i y k, toks, n, hxlt, hmax, hno => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    rw [insertAtDeathPreRcGo_eq_4]
    by_cases hzx : (z == x) = true
    · simp only [hzx, ↓reduceIte, passM_pure_run]
      exact ⟨Nat.le_refl n, by simp only [codeMaxId, Nat.max_lt]; exact hmax, hno⟩
    · simp only [hzx, Bool.false_eq_true, ↓reduceIte, passM_bind_run]
      have ihK := insertAtDeathPreRcGo_noOrphan x ci relaxed k toks n hxlt hmax.2.2 hno
      let rk := (insertAtDeathPreRcGo x ci relaxed k).run n
      have hbase : n ≤ rk.2 ∧ codeMaxId (.uset z i y rk.1.1) < rk.2 ∧
          NoOrphanReuse toks (.uset z i y rk.1.1) = true := by
        refine ⟨ihK.1, ?_, ihK.2.2⟩
        simp only [codeMaxId, Nat.max_lt]
        exact ⟨Nat.lt_of_lt_of_le hmax.1 ihK.1, Nat.lt_of_lt_of_le hmax.2.1 ihK.1, ihK.2.1⟩
      by_cases hfnd : rk.1.2 = true
      · simp only [show ((insertAtDeathPreRcGo x ci relaxed k).run n) = rk from rfl,
          hfnd, ↓reduceIte, passM_pure_run]; exact hbase
      · have hfndF := Bool.eq_false_iff.mpr hfnd
        simp only [show ((insertAtDeathPreRcGo x ci relaxed k).run n) = rk from rfl,
          hfndF, Bool.false_eq_true, ↓reduceIte]
        by_cases hyx : (y == x) = true
        · simp only [hyx, ↓reduceIte, passM_bind_run, passM_pure_run]
          have htry := tryInsertPreRc_noOrphan x ci relaxed rk.1.1 toks rk.2
            (Nat.lt_of_lt_of_le hxlt ihK.1) ihK.2.1 ihK.2.2
          refine ⟨Nat.le_trans ihK.1 htry.1, ?_, htry.2.2⟩
          simp only [codeMaxId, Nat.max_lt]
          exact ⟨Nat.lt_of_lt_of_le hmax.1 (Nat.le_trans ihK.1 htry.1),
            Nat.lt_of_lt_of_le hmax.2.1 (Nat.le_trans ihK.1 htry.1), htry.2.1⟩
        · simp only [hyx, Bool.false_eq_true, ↓reduceIte, passM_pure_run]; exact hbase
  | .sset z m off y ty k, toks, n, hxlt, hmax, hno => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    rw [insertAtDeathPreRcGo_eq_5]
    by_cases hzx : (z == x) = true
    · simp only [hzx, ↓reduceIte, passM_pure_run]
      exact ⟨Nat.le_refl n, by simp only [codeMaxId, Nat.max_lt]; exact hmax, hno⟩
    · simp only [hzx, Bool.false_eq_true, ↓reduceIte, passM_bind_run]
      have ihK := insertAtDeathPreRcGo_noOrphan x ci relaxed k toks n hxlt hmax.2.2 hno
      let rk := (insertAtDeathPreRcGo x ci relaxed k).run n
      have hbase : n ≤ rk.2 ∧ codeMaxId (.sset z m off y ty rk.1.1) < rk.2 ∧
          NoOrphanReuse toks (.sset z m off y ty rk.1.1) = true := by
        refine ⟨ihK.1, ?_, ihK.2.2⟩
        simp only [codeMaxId, Nat.max_lt]
        exact ⟨Nat.lt_of_lt_of_le hmax.1 ihK.1, Nat.lt_of_lt_of_le hmax.2.1 ihK.1, ihK.2.1⟩
      by_cases hfnd : rk.1.2 = true
      · simp only [show ((insertAtDeathPreRcGo x ci relaxed k).run n) = rk from rfl,
          hfnd, ↓reduceIte, passM_pure_run]; exact hbase
      · have hfndF := Bool.eq_false_iff.mpr hfnd
        simp only [show ((insertAtDeathPreRcGo x ci relaxed k).run n) = rk from rfl,
          hfndF, Bool.false_eq_true, ↓reduceIte]
        by_cases hyx : (y == x) = true
        · simp only [hyx, ↓reduceIte, passM_bind_run, passM_pure_run]
          have htry := tryInsertPreRc_noOrphan x ci relaxed rk.1.1 toks rk.2
            (Nat.lt_of_lt_of_le hxlt ihK.1) ihK.2.1 ihK.2.2
          refine ⟨Nat.le_trans ihK.1 htry.1, ?_, htry.2.2⟩
          simp only [codeMaxId, Nat.max_lt]
          exact ⟨Nat.lt_of_lt_of_le hmax.1 (Nat.le_trans ihK.1 htry.1),
            Nat.lt_of_lt_of_le hmax.2.1 (Nat.le_trans ihK.1 htry.1), htry.2.1⟩
        · simp only [hyx, Bool.false_eq_true, ↓reduceIte, passM_pure_run]; exact hbase
  | .jmp _ _, _, n, _, hmax, hno | .ret _, _, n, _, hmax, hno | .unreach, _, n, _, hmax, hno
  | .oset _ _ _ _, _, n, _, hmax, hno | .setTag _ _ _, _, n, _, hmax, hno
  | .inc _ _ _ _, _, n, _, hmax, hno | .dec _ _ _ _, _, n, _, hmax, hno
  | .del _ _, _, n, _, hmax, hno => by
    dsimp only [insertAtDeathPreRcGo]; rw [passM_pure_run]
    exact ⟨Nat.le_refl n, hmax, hno⟩

private theorem insertAtDeathPreRcAlts_noOrphan (x : Nat) (ci : LcCtor) (relaxed : Bool) :
    ∀ (alts : List (LcPat × LcCode)) (toks : List Nat) (n : Nat),
      x < n → altsMaxId alts < n → altsNoOrphanReuse toks alts = true →
      let (alts', n') := (insertAtDeathPreRcAlts x ci relaxed alts).run n
      n ≤ n' ∧ altsMaxId alts' < n' ∧ altsNoOrphanReuse toks alts' = true
  | [], _, n, _, _, _ => by
    rw [insertAtDeathPreRcAlts_eq_1, passM_pure_run]
    exact ⟨Nat.le_refl n, by simp only [altsMaxId]; omega, rfl⟩
  | (pat, b) :: rest, toks, n, hxlt, hmax, hno => by
    simp only [altsMaxId, Nat.max_lt] at hmax
    simp only [altsNoOrphanReuse, Bool.and_eq_true] at hno
    have ihB0 := insertAtDeathPreRcGo_noOrphan x ci relaxed b toks n hxlt hmax.1 hno.1
    let rb0 := (insertAtDeathPreRcGo x ci relaxed b).run n
    let stepB : PassM LcCode :=
      if rb0.1.2 then pure rb0.1.1 else tryInsertPreRc x ci relaxed rb0.1.1
    have ihB :
        let rb := stepB.run rb0.2
        n ≤ rb.2 ∧ codeMaxId rb.1 < rb.2 ∧ NoOrphanReuse toks rb.1 = true := by
      dsimp only [stepB]
      by_cases hal : rb0.1.2 = true
      · simp only [hal, ↓reduceIte, passM_pure_run]; exact ihB0
      · have halF := Bool.eq_false_iff.mpr hal
        simp only [halF, Bool.false_eq_true, ↓reduceIte]
        have htry := tryInsertPreRc_noOrphan x ci relaxed rb0.1.1 toks rb0.2
          (Nat.lt_of_lt_of_le hxlt ihB0.1) ihB0.2.1 ihB0.2.2
        exact ⟨Nat.le_trans ihB0.1 htry.1, htry.2.1, htry.2.2⟩
    let rb := stepB.run rb0.2
    have ihR := insertAtDeathPreRcAlts_noOrphan x ci relaxed rest toks rb.2
      (Nat.lt_of_lt_of_le hxlt ihB.1) (Nat.lt_of_lt_of_le hmax.2 ihB.1) hno.2
    have hrunEq : (insertAtDeathPreRcAlts x ci relaxed ((pat, b) :: rest)).run n =
        let r := (insertAtDeathPreRcAlts x ci relaxed rest).run rb.2
        ((pat, rb.1) :: r.1, r.2) := by
      rw [insertAtDeathPreRcAlts_eq_2, passM_bind_run]
      dsimp only [rb, stepB, rb0]
      cases ((insertAtDeathPreRcGo x ci relaxed b).run n).1.2 <;> rfl
    rw [hrunEq]
    refine ⟨Nat.le_trans ihB.1 ihR.1, ?_, ?_⟩
    · simp only [altsMaxId, Nat.max_lt]; exact ⟨Nat.lt_of_lt_of_le ihB.2.1 ihR.1, ihR.2.1⟩
    · simp only [altsNoOrphanReuse, Bool.and_eq_true]; exact ⟨ihB.2.2, ihR.2.2⟩
end

private theorem insertAtDeathPreRc_noOrphan (x : Nat) (ci : LcCtor) (relaxed : Bool)
    (c : LcCode) (toks : List Nat) (n : Nat) (hxlt : x < n) (hmax : codeMaxId c < n)
    (hno : NoOrphanReuse toks c = true) :
    let (c', n') := (insertAtDeathPreRc x ci relaxed c).run n
    n ≤ n' ∧ codeMaxId c' < n' ∧ NoOrphanReuse toks c' = true := by
  unfold insertAtDeathPreRc
  rw [passM_bind_run]
  have ih0 := insertAtDeathPreRcGo_noOrphan x ci relaxed c toks n hxlt hmax hno
  let r0 := (insertAtDeathPreRcGo x ci relaxed c).run n
  by_cases hal : r0.1.2 = true
  · simp only [show ((insertAtDeathPreRcGo x ci relaxed c).run n) = r0 from rfl,
      hal, ↓reduceIte, passM_pure_run]
    exact ih0
  · have halF := Bool.eq_false_iff.mpr hal
    simp only [show ((insertAtDeathPreRcGo x ci relaxed c).run n) = r0 from rfl,
      halF, Bool.false_eq_true, ↓reduceIte]
    have htry := tryInsertPreRc_noOrphan x ci relaxed r0.1.1 toks r0.2
      (Nat.lt_of_lt_of_le hxlt ih0.1) ih0.2.1 ih0.2.2
    exact ⟨Nat.le_trans ih0.1 htry.1, htry.2.1, htry.2.2⟩

mutual
private theorem insertResetReusePassM_noOrphan (ctors : List LcCtor) (rcMode relaxed : Bool) :
    ∀ (c : LcCode) (already toks : List Nat) (n : Nat),
      codeMaxId c < n → NoOrphanReuse toks c = true →
      let (c', n') := (insertResetReusePassM ctors rcMode relaxed already c).run n
      n ≤ n' ∧ codeMaxId c' < n' ∧ NoOrphanReuse toks c' = true
  | .cases x alts, already, toks, n, hmax, hno => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    rw [insertResetReusePassM_eq_1, passM_bind_run, passM_pure_run]
    let skip := already.contains x
    let already' := if skip then already else x :: already
    have ih := insertResetReuseAltsM_noOrphan ctors rcMode relaxed already' skip x alts toks n
      hmax.1 hmax.2 hno
    refine ⟨ih.1, ?_, ih.2.2⟩
    simp only [codeMaxId, Nat.max_lt]; exact ⟨Nat.lt_of_lt_of_le hmax.1 ih.1, ih.2.1⟩
  | .jp _ ps body k, already, toks, n, hmax, hno => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    simp only [NoOrphanReuse, Bool.and_eq_true] at hno
    rw [insertResetReusePassM_eq_2, passM_bind_run, passM_bind_run, passM_pure_run]
    let alreadyB := ps.foldl (fun acc p => if p.borrow then p.id :: acc else acc) already
    have ihB := insertResetReusePassM_noOrphan ctors rcMode relaxed body alreadyB
      (toks.filter fun t => !ps.any (·.id == t)) n hmax.2.2.1 hno.1
    let rb := (insertResetReusePassM ctors rcMode relaxed alreadyB body).run n
    have ihK := insertResetReusePassM_noOrphan ctors rcMode relaxed k already toks rb.2
      (Nat.lt_of_lt_of_le hmax.2.2.2 ihB.1) hno.2
    refine ⟨Nat.le_trans ihB.1 ihK.1, ?_, ?_⟩
    · simp only [codeMaxId, Nat.max_lt]
      exact ⟨Nat.lt_of_lt_of_le hmax.1 (Nat.le_trans ihB.1 ihK.1),
        Nat.lt_of_lt_of_le hmax.2.1 (Nat.le_trans ihB.1 ihK.1),
        Nat.lt_of_lt_of_le ihB.2.1 ihK.1, ihK.2.1⟩
    · simp only [NoOrphanReuse, Bool.and_eq_true]; exact ⟨ihB.2.2, ihK.2.2⟩
  | .let_ z ty v k, already, toks, n, hmax, hno => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    rw [insertResetReusePassM_eq_3, passM_bind_run, passM_pure_run]
    let toksK : List Nat :=
      match v with
      | .reset _ _ => z :: toks.filter (· != z)
      | _ => toks.filter (· != z)
    have hnoK : NoOrphanReuse toksK k = true := by
      cases v <;> simp only [NoOrphanReuse, Bool.and_eq_true] at hno <;>
        first | exact hno.2 | exact hno
    have ih := insertResetReusePassM_noOrphan ctors rcMode relaxed k already toksK n hmax.2.2 hnoK
    refine ⟨ih.1, ?_, ?_⟩
    · simp only [codeMaxId, Nat.max_lt]
      exact ⟨Nat.lt_of_lt_of_le hmax.1 ih.1, Nat.lt_of_lt_of_le hmax.2.1 ih.1, ih.2.1⟩
    · have hk' := ih.2.2
      cases v <;> simp only [NoOrphanReuse, Bool.and_eq_true] at hno ⊢ <;>
        first | exact ⟨hno.1, hk'⟩ | exact hk'
  | .oset _ _ _ k, already, toks, n, hmax, hno => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    rw [insertResetReusePassM_eq_4, passM_bind_run, passM_pure_run]
    have ih := insertResetReusePassM_noOrphan ctors rcMode relaxed k already toks n hmax.2.2 hno
    refine ⟨ih.1, ?_, ih.2.2⟩
    simp only [codeMaxId, Nat.max_lt]
    exact ⟨Nat.lt_of_lt_of_le hmax.1 ih.1, Nat.lt_of_lt_of_le hmax.2.1 ih.1, ih.2.1⟩
  | .uset _ _ _ k, already, toks, n, hmax, hno => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    rw [insertResetReusePassM_eq_5, passM_bind_run, passM_pure_run]
    have ih := insertResetReusePassM_noOrphan ctors rcMode relaxed k already toks n hmax.2.2 hno
    refine ⟨ih.1, ?_, ih.2.2⟩
    simp only [codeMaxId, Nat.max_lt]
    exact ⟨Nat.lt_of_lt_of_le hmax.1 ih.1, Nat.lt_of_lt_of_le hmax.2.1 ih.1, ih.2.1⟩
  | .sset _ _ _ _ _ k, already, toks, n, hmax, hno => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    rw [insertResetReusePassM_eq_6, passM_bind_run, passM_pure_run]
    have ih := insertResetReusePassM_noOrphan ctors rcMode relaxed k already toks n hmax.2.2 hno
    refine ⟨ih.1, ?_, ih.2.2⟩
    simp only [codeMaxId, Nat.max_lt]
    exact ⟨Nat.lt_of_lt_of_le hmax.1 ih.1, Nat.lt_of_lt_of_le hmax.2.1 ih.1, ih.2.1⟩
  | .setTag _ _ k, already, toks, n, hmax, hno => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    rw [insertResetReusePassM_eq_7, passM_bind_run, passM_pure_run]
    have ih := insertResetReusePassM_noOrphan ctors rcMode relaxed k already toks n hmax.2 hno
    refine ⟨ih.1, ?_, ih.2.2⟩
    simp only [codeMaxId, Nat.max_lt]; exact ⟨Nat.lt_of_lt_of_le hmax.1 ih.1, ih.2.1⟩
  | .inc _ _ _ k, already, toks, n, hmax, hno => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    rw [insertResetReusePassM_eq_8, passM_bind_run, passM_pure_run]
    have ih := insertResetReusePassM_noOrphan ctors rcMode relaxed k already toks n hmax.2 hno
    refine ⟨ih.1, ?_, ih.2.2⟩
    simp only [codeMaxId, Nat.max_lt]; exact ⟨Nat.lt_of_lt_of_le hmax.1 ih.1, ih.2.1⟩
  | .dec _ _ _ k, already, toks, n, hmax, hno => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    rw [insertResetReusePassM_eq_9, passM_bind_run, passM_pure_run]
    have ih := insertResetReusePassM_noOrphan ctors rcMode relaxed k already toks n hmax.2 hno
    refine ⟨ih.1, ?_, ih.2.2⟩
    simp only [codeMaxId, Nat.max_lt]; exact ⟨Nat.lt_of_lt_of_le hmax.1 ih.1, ih.2.1⟩
  | .del _ k, already, toks, n, hmax, hno => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    rw [insertResetReusePassM_eq_10, passM_bind_run, passM_pure_run]
    have ih := insertResetReusePassM_noOrphan ctors rcMode relaxed k already toks n hmax.2 hno
    refine ⟨ih.1, ?_, ih.2.2⟩
    simp only [codeMaxId, Nat.max_lt]; exact ⟨Nat.lt_of_lt_of_le hmax.1 ih.1, ih.2.1⟩
  | .jmp _ _, _, _, n, hmax, hno | .ret _, _, _, n, hmax, hno
  | .unreach, _, _, n, hmax, hno => by
    dsimp only [insertResetReusePassM]; rw [passM_pure_run]
    exact ⟨Nat.le_refl n, hmax, hno⟩

private theorem insertResetReuseAltsM_noOrphan (ctors : List LcCtor) (rcMode relaxed : Bool)
    (already : List Nat) (skip : Bool) (x : Nat) :
    ∀ (alts : List (LcPat × LcCode)) (toks : List Nat) (n : Nat),
      x < n → altsMaxId alts < n → altsNoOrphanReuse toks alts = true →
      let (alts', n') := (insertResetReuseAltsM ctors rcMode relaxed already skip x alts).run n
      n ≤ n' ∧ altsMaxId alts' < n' ∧ altsNoOrphanReuse toks alts' = true
  | [], _, n, _, _, _ => by
    rw [insertResetReuseAltsM_eq_1, passM_pure_run]
    exact ⟨Nat.le_refl n, by simp only [altsMaxId]; omega, rfl⟩
  | (pat, b) :: rest, toks, n, hxlt, hmax, hno => by
    simp only [altsMaxId, Nat.max_lt] at hmax
    simp only [altsNoOrphanReuse, Bool.and_eq_true] at hno
    have ih1 := insertResetReusePassM_noOrphan ctors rcMode relaxed b already toks n hmax.1 hno.1
    let r1 := (insertResetReusePassM ctors rcMode relaxed already b).run n
    let step2 : PassM LcCode :=
      if skip then pure r1.1
      else match pat with
        | .dflt => pure r1.1
        | .ctor cidx cname =>
          match lookupCtor ctors cidx cname with
          | none => pure r1.1
          | some ci =>
            if ci.isScalar then pure r1.1
            else if rcMode then insertAtDeathRc x ci relaxed r1.1
            else insertAtDeathPreRc x ci relaxed r1.1
    have ih2 :
        let r2 := step2.run r1.2
        n ≤ r2.2 ∧ codeMaxId r2.1 < r2.2 ∧ NoOrphanReuse toks r2.1 = true := by
      dsimp only [step2]
      by_cases hsk : skip = true
      · simp only [hsk, ↓reduceIte, passM_pure_run]; exact ih1
      · have hskF := Bool.eq_false_iff.mpr hsk
        simp only [hskF, Bool.false_eq_true, ↓reduceIte]
        cases pat with
        | dflt => rw [passM_pure_run]; exact ih1
        | ctor cidx cname =>
          dsimp only
          cases hlu : lookupCtor ctors cidx cname with
          | none => rw [passM_pure_run]; exact ih1
          | some ci =>
            dsimp only
            by_cases hsc : ci.isScalar = true
            · simp only [hsc, ↓reduceIte, passM_pure_run]; exact ih1
            · have hscF := Bool.eq_false_iff.mpr hsc
              simp only [hscF, Bool.false_eq_true, ↓reduceIte]
              cases rcMode with
              | true =>
                simp only [↓reduceIte]
                have hd := insertAtDeathRc_noOrphan x ci relaxed r1.1 toks r1.2
                  (Nat.lt_of_lt_of_le hxlt ih1.1) ih1.2.1 ih1.2.2
                exact ⟨Nat.le_trans ih1.1 hd.1, hd.2.1, hd.2.2⟩
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                have hd := insertAtDeathPreRc_noOrphan x ci relaxed r1.1 toks r1.2
                  (Nat.lt_of_lt_of_le hxlt ih1.1) ih1.2.1 ih1.2.2
                exact ⟨Nat.le_trans ih1.1 hd.1, hd.2.1, hd.2.2⟩
    let r2 := step2.run r1.2
    have ihR := insertResetReuseAltsM_noOrphan ctors rcMode relaxed already skip x rest toks r2.2
      (Nat.lt_of_lt_of_le hxlt ih2.1) (Nat.lt_of_lt_of_le hmax.2 ih2.1) hno.2
    have hrunEq : (insertResetReuseAltsM ctors rcMode relaxed already skip x
          ((pat, b) :: rest)).run n =
        let r := (insertResetReuseAltsM ctors rcMode relaxed already skip x rest).run r2.2
        ((pat, r2.1) :: r.1, r.2) := by
      rw [insertResetReuseAltsM_eq_2, passM_bind_run]
      dsimp only [r2, step2, r1]
      cases skip
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases pat with
        | dflt => rfl
        | ctor cidx cname =>
          dsimp only
          cases lookupCtor ctors cidx cname with
          | none => rfl
          | some ci => dsimp only; cases ci.isScalar <;> cases rcMode <;> rfl
      · rfl
    rw [hrunEq]
    refine ⟨Nat.le_trans ih2.1 ihR.1, ?_, ?_⟩
    · simp only [altsMaxId, Nat.max_lt]; exact ⟨Nat.lt_of_lt_of_le ih2.2.1 ihR.1, ihR.2.1⟩
    · simp only [altsNoOrphanReuse, Bool.and_eq_true]; exact ⟨ih2.2.2, ihR.2.2⟩
end

/-- `insertResetReuseWithAt` preserves `NoOrphanReuse`. -/
theorem insertResetReuseWithAt_noOrphanReuse (ctors : List LcCtor) (borrowed : List Nat)
    {c : LcCode} (nextId : Nat) (hmax : codeMaxId c < nextId)
    (hno : NoOrphanReuse [] c = true) :
    NoOrphanReuse [] (insertResetReuseWithAt ctors borrowed c nextId).1 = true := by
  dsimp only [insertResetReuseWithAt]
  let rcMode := codeHasRcOps c
  have hp1 := insertResetReusePassM_noOrphan ctors rcMode false c
    (borrowed ++ codeCollectResets c) [] nextId hmax hno
  let r1 :=
    (insertResetReusePassM ctors rcMode false (borrowed ++ codeCollectResets c) c).run nextId
  have hp2 := insertResetReusePassM_noOrphan ctors rcMode true r1.1
    (borrowed ++ codeCollectResets r1.1) [] r1.2 hp1.2.1 hp1.2.2
  exact hp2.2.2

/-- `insertResetReuse` preserves `NoOrphanReuse []`. -/
theorem insertResetReuse_noOrphanReuse {c : LcCode} (hno : NoOrphanReuse [] c = true) :
    NoOrphanReuse [] (insertResetReuse c) = true :=
  insertResetReuseWithAt_noOrphanReuse (codeCollectCtors c) [] (codeMaxId c + 1)
    (Nat.lt_succ_self _) hno

/-- **Composed `fbipCode` Elimination Theorem**: `fbipCode c`
(`expandResetReuse (insertResetReuse c)`) eliminates 100% of `.reset` and `.reuse` instructions
on every `.reset`/`.reuse`-free input `c`. -/
theorem fbipCode_noResetReuse {c : LcCode} (h : codeHasResetReuse c = false) :
    codeHasResetReuse (fbipCode c) = false :=
  expandResetReuse_noResetReuse
    (insertResetReuse_noOrphanReuse (noOrphanReuse_of_noResetReuse c [] h))

/-- Declaration-level `fbipDecl` `.reset`/`.reuse` elimination theorem. -/
theorem fbipDecl_noResetReuse (ctors : List LcCtor) {d : LcDecl}
    (h : codeHasResetReuse d.body = false) :
    codeHasResetReuse (fbipDecl ctors d).body = false := by
  dsimp only [fbipDecl, expandResetReuseDecl, insertResetReuseDecl, declMaxId]
  have hseed1 : codeMaxId d.body < Nat.max (maxParamIds d.params) (codeMaxId d.body) + 1 :=
    Nat.lt_succ_of_le (Nat.le_max_right _ _)
  have hno1 := insertResetReuseWithAt_noOrphanReuse ctors
    ((d.params.filter (·.borrow)).map (·.id))
    (Nat.max (maxParamIds d.params) (codeMaxId d.body) + 1)
    hseed1 (noOrphanReuse_of_noResetReuse d.body [] h)
  refine expandResetReuseAt_noResetReuse (Nat.lt_succ_of_le (Nat.le_max_right _ _)) hno1

/-- Module-level `fbipMod` `.reset`/`.reuse` elimination theorem. -/
theorem fbipMod_noResetReuse {m : LcModule}
    (h : ∀ d ∈ m.decls, codeHasResetReuse d.body = false) :
    ∀ d' ∈ (fbipMod m).decls, codeHasResetReuse d'.body = false := by
  intro d' hd'
  dsimp only [fbipMod, expandResetReuseMod, insertResetReuseMod] at hd'
  rw [List.mem_map] at hd'
  obtain ⟨d1, hd1, rfl⟩ := hd'
  rw [List.mem_map] at hd1
  obtain ⟨d, hd, rfl⟩ := hd1
  exact fbipDecl_noResetReuse (modCollectCtors m) (h d hd)

end LeanQbe.T.LeanLCNF.Passes.ResetReuse

end
