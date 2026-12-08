module

public import LeanQbe.T.LeanLCNF.Passes.ResetReuse.Insert

/-!
# Tier-P & `PEval` Soundness of `insertResetReuse` (`Passes.ResetReuse.InsertSound`)

Proves `<= std3` pure value preservation (`PWp`, `PModuleOk`, `PModuleOkIdx`) and fuel-adequacy
`PEval` termination & outcome preservation (`insertResetReuse_peval_sound`,
`insertResetReuse_peval_eq`) for Lean 4's `insertResetReuse` compiler pass (`R` / `D` / `S`),
reusing shared metatheory from `Passes.PassKit`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.LeanLCNF.Passes.ResetReuse

open LeanQbe.T
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Sem
open LeanQbe.T.LeanLCNF.Passes

/-! ## 1. Tier-P `PWp` Soundness of `S` (`substReuse`) and `D` (`insertAtDeath*`) -/

mutual
private theorem substReuse_pwp {ar : PArity} {Δ : PEnv} (rcMode : Bool) (tok : Nat) (ci : LcCtor)
    (relaxed : Bool) :
    ∀ (c : LcCode) {J : PJEnv} {ρ : PValEnv} {Q : PPost} {X : PXPost},
      codeMaxId c < tok → (ρ tok).isSome = true →
      PWp ar Δ J ρ Q X c → PWp ar Δ J ρ Q X (substReuse rcMode tok ci relaxed c).1
  | .let_ z ty v k, J, ρ, Q, X, hmax, htok, h => by
    cases v with
    | ctor ci' ys =>
      simp only [codeMaxId, valMaxId, Nat.max_lt] at hmax
      have hzne : tok ≠ z := Nat.ne_of_gt hmax.1
      simp only [substReuse]
      split
      · rw [PWp.eq_1] at h ⊢
        dsimp only [PVal.wp] at h ⊢
        obtain ⟨tv, htv⟩ := Option.isSome_iff_exists.mp htok
        rw [htv]
        cases hev : ρ.evalArgs ys <;> simp [hev] at h ⊢
        exact h
      · rw [PWp.eq_1] at h ⊢
        refine PVal.wp_conseq (PEnv.le_refl Δ) (fun r hk => ?_) (fun _ hx => hx) h
        exact substReuse_pwp rcMode tok ci relaxed k hmax.2.2
          (by simp [PValEnv.set, hzne, htok]) hk
    | lit _ | erased | ap _ _ | oproj _ _ | uproj _ _ | sproj _ _ _
    | fap _ _ | pap _ _ | reset _ _ | reuse _ _ _ _ | box _ _ | unbox _ | isShared _ =>
      simp only [codeMaxId, Nat.max_lt] at hmax
      have hzne : tok ≠ z := Nat.ne_of_gt hmax.1
      simp only [substReuse]
      split
      · exact h
      · rw [PWp.eq_1] at h ⊢
        refine PVal.wp_conseq (PEnv.le_refl Δ) (fun r hk => ?_) (fun _ hx => hx) h
        exact substReuse_pwp rcMode tok ci relaxed k hmax.2.2
          (by simp [PValEnv.set, hzne, htok]) hk
  | .inc _ _ _ k, _, _, _, _, hmax, htok, h => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    simp only [substReuse]; rw [PWp.eq_11] at h ⊢
    exact substReuse_pwp rcMode tok ci relaxed k hmax.2 htok h
  | .dec _ _ _ k, _, _, _, _, hmax, htok, h => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    simp only [substReuse]; rw [PWp.eq_12] at h ⊢
    exact substReuse_pwp rcMode tok ci relaxed k hmax.2 htok h
  | .uset z i y k, _, ρ, _, _, hmax, htok, h => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    have hzne : tok ≠ z := Nat.ne_of_gt hmax.1
    simp only [substReuse]
    split
    · exact h
    · rw [PWp.eq_8] at h ⊢
      cases hz : ρ z <;> cases hy : ρ y <;> simp [hz, hy] at h ⊢
      rename_i xv yv
      cases hs : xv.setUsize i yv <;> simp [hs] at h ⊢
      exact substReuse_pwp rcMode tok ci relaxed k hmax.2.2
        (by simp [PValEnv.set, hzne, htok]) h
  | .sset z m off y ty k, _, ρ, _, _, hmax, htok, h => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    have hzne : tok ≠ z := Nat.ne_of_gt hmax.1
    simp only [substReuse]
    split
    · exact h
    · rw [PWp.eq_9] at h ⊢
      cases hz : ρ z <;> cases hy : ρ y <;> simp [hz, hy] at h ⊢
      rename_i xv yv
      cases hs : xv.setScalar m off ty yv <;> simp [hs] at h ⊢
      exact substReuse_pwp rcMode tok ci relaxed k hmax.2.2
        (by simp [PValEnv.set, hzne, htok]) h
  | .cases discr alts, _, ρ, _, _, hmax, htok, h => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    simp only [substReuse]
    split
    · rw [PWp.eq_4] at h ⊢
      cases ht : (ρ discr).bind PVal.tag? <;> simp [ht] at h ⊢
      exact substReuseAlts_ctor_pwp rcMode tok ci relaxed _ alts hmax.2 htok
        (substReuseAlts_dflt_pwp rcMode tok ci relaxed alts hmax.2 htok) h
    · exact h
  | .jp _ _ _ _, _, _, _, _, _, _, h | .jmp _ _, _, _, _, _, _, _, h
  | .ret _, _, _, _, _, _, _, h | .unreach, _, _, _, _, _, _, h
  | .oset _ _ _ _, _, _, _, _, _, _, h | .setTag _ _ _, _, _, _, _, _, _, h
  | .del _ _, _, _, _, _, _, _, h => by
    simp only [substReuse]; exact h

private theorem substReuseAlts_ctor_pwp {ar : PArity} {Δ : PEnv} (rcMode : Bool) (tok : Nat)
    (ci : LcCtor) (relaxed : Bool) (tag : Nat) :
    ∀ (alts : List (LcPat × LcCode)) {J : PJEnv} {ρ : PValEnv} {Q : PPost} {X : PXPost}
      {d₁ d₂ : Prop},
      altsMaxId alts < tok → (ρ tok).isSome = true → (d₁ → d₂) →
      PWpCtorAlts ar Δ J ρ Q X tag alts d₁ →
      PWpCtorAlts ar Δ J ρ Q X tag
        (finalizeReuseAlts rcMode tok (substReuseAlts rcMode tok ci relaxed alts).1) d₂
  | [], _, _, _, _, _, _, _, _, hd, h => by
    simp only [substReuseAlts, finalizeReuseAlts]; rw [PWpCtorAlts.eq_1] at h ⊢; exact hd h
  | (.ctor ci' _, b) :: rest, _, _, _, _, _, _, hmax, htok, hd, h => by
    simp only [altsMaxId, Nat.max_lt] at hmax
    simp only [substReuseAlts, finalizeReuseAlts]
    rw [PWpCtorAlts.eq_2] at h ⊢
    by_cases hci : ci' = tag
    · rw [ite_eq_left hci] at h ⊢
      have hb := substReuse_pwp rcMode tok ci relaxed b hmax.1 htok h
      cases (substReuse rcMode tok ci relaxed b).2 || !rcMode
      · simp only [Bool.false_eq_true, ↓reduceIte]; rw [PWp.eq_12]; exact hb
      · simp only [↓reduceIte]; exact hb
    · rw [ite_eq_right hci] at h ⊢
      exact substReuseAlts_ctor_pwp rcMode tok ci relaxed tag rest hmax.2 htok hd h
  | (.dflt, _) :: rest, _, _, _, _, _, _, hmax, htok, hd, h => by
    simp only [altsMaxId, Nat.max_lt] at hmax
    simp only [substReuseAlts, finalizeReuseAlts]
    rw [PWpCtorAlts.eq_3] at h ⊢
    exact substReuseAlts_ctor_pwp rcMode tok ci relaxed tag rest hmax.2 htok hd h

private theorem substReuseAlts_dflt_pwp {ar : PArity} {Δ : PEnv} (rcMode : Bool) (tok : Nat)
    (ci : LcCtor) (relaxed : Bool) :
    ∀ (alts : List (LcPat × LcCode)) {J : PJEnv} {ρ : PValEnv} {Q : PPost} {X : PXPost},
      altsMaxId alts < tok → (ρ tok).isSome = true →
      PWpDfltAlts ar Δ J ρ Q X alts →
      PWpDfltAlts ar Δ J ρ Q X
        (finalizeReuseAlts rcMode tok (substReuseAlts rcMode tok ci relaxed alts).1)
  | [], _, _, _, _, _, _, h => by rw [PWpDfltAlts.eq_1] at h; exact False.elim h
  | (.dflt, b) :: _, _, _, _, _, hmax, htok, h => by
    simp only [altsMaxId, Nat.max_lt] at hmax
    simp only [substReuseAlts, finalizeReuseAlts]
    rw [PWpDfltAlts.eq_2] at h ⊢
    have hb := substReuse_pwp rcMode tok ci relaxed b hmax.1 htok h
    cases (substReuse rcMode tok ci relaxed b).2 || !rcMode
    · simp only [Bool.false_eq_true, ↓reduceIte]; rw [PWp.eq_12]; exact hb
    · simp only [↓reduceIte]; exact hb
  | (.ctor _ _, _) :: rest, _, _, _, _, hmax, htok, h => by
    simp only [altsMaxId, Nat.max_lt] at hmax
    simp only [substReuseAlts, finalizeReuseAlts]
    rw [PWpDfltAlts.eq_3] at h ⊢
    exact substReuseAlts_dflt_pwp rcMode tok ci relaxed rest hmax.2 htok h
end

private theorem resetWrap_pwp {ar : PArity} {Δ : PEnv} (rcMode : Bool) (x tok : Nat) (ci : LcCtor)
    (relaxed : Bool) (k : LcCode) (hmax : codeMaxId k < tok)
    {J : PJEnv} {ρ : PValEnv} {Q : PPost} {X : PXPost}
    (hx : (ρ x).isSome = true) (hwp : PWp ar Δ J ρ Q X k) :
    PWp ar Δ J ρ Q X
      (.let_ tok .tobject (.reset ci.size x) (substReuse rcMode tok ci relaxed k).1) := by
  rw [PWp.eq_1]; dsimp only [PVal.wp]
  obtain ⟨xv, hxv⟩ := Option.isSome_iff_exists.mp hx
  rw [hxv]
  have hwp' : PWp ar Δ J (ρ.set tok .erased) Q X k :=
    PWp_env_agree k (fun u hu => by
      have hune : u ≠ tok := fun h => by
        subst h; rw [codeUsesVar_false_of_gt k hmax] at hu; cases hu
      simp [PValEnv.set, hune])
      (fun _ _ _ h => h) hwp
  exact substReuse_pwp rcMode tok ci relaxed k hmax (by simp [PValEnv.set]) hwp'

private theorem tryInsertPreRc_spec {ar : PArity} {Δ : PEnv} (x : Nat) (ci : LcCtor)
    (relaxed : Bool) (c : LcCode) (n : Nat) (_hxlt : x < n) (hmax : codeMaxId c < n) :
    let (c', n') := (tryInsertPreRc x ci relaxed c).run n
    n ≤ n' ∧ codeMaxId c' < n' ∧
    ∀ {J : PJEnv} {ρ : PValEnv} {Q : PPost} {X : PXPost},
      (ρ x).isSome = true → PWp ar Δ J ρ Q X c → PWp ar Δ J ρ Q X c' := by
  unfold tryInsertPreRc
  rw [passM_bind_run, freshId_run]
  by_cases hch : (substReuse false n ci relaxed c).2 = true
  · simp only [hch, ↓reduceIte, passM_pure_run]
    refine ⟨by omega, ?_, fun hx hwp => resetWrap_pwp false x n ci relaxed c hmax hx hwp⟩
    have hs := substReuse_maxId false n ci relaxed c (n := n + 1) (by omega) (by omega)
    simp only [codeMaxId, valMaxId, Nat.max_lt]
    exact ⟨by omega, by omega, hs⟩
  · have hchF := Bool.eq_false_iff.mpr hch
    simp only [hchF, Bool.false_eq_true, ↓reduceIte, passM_pure_run]
    exact ⟨by omega, by omega, fun _ hwp => hwp⟩

mutual
private theorem insertAtDeathRc_spec {ar : PArity} {Δ : PEnv} (x : Nat) (ci : LcCtor)
    (relaxed : Bool) :
    ∀ (c : LcCode) (n : Nat), x < n → codeMaxId c < n →
      let (c', n') := (insertAtDeathRc x ci relaxed c).run n
      n ≤ n' ∧ codeMaxId c' < n' ∧
      ∀ {J : PJEnv} {ρ : PValEnv} {Q : PPost} {X : PXPost},
        (ρ x).isSome = true → PWp ar Δ J ρ Q X c → PWp ar Δ J ρ Q X c'
  | .dec y m chk k, n, hxlt, hmax => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    rw [insertAtDeathRc.eq_1]
    by_cases hyx : (y == x) = true
    · simp only [hyx, ↓reduceIte]
      by_cases hcond : (m == 1 && !codeUsesVar x k) = true
      · simp only [hcond, ↓reduceIte, passM_bind_run, freshId_run]
        by_cases hch : (substReuse true n ci relaxed k).2 = true
        · simp only [hch, ↓reduceIte, passM_pure_run]
          refine ⟨by omega, ?_, fun hx hwp => ?_⟩
          · have hs := substReuse_maxId true n ci relaxed k (n := n + 1) (by omega) (by omega)
            simp only [codeMaxId, valMaxId, Nat.max_lt]; exact ⟨by omega, by omega, hs⟩
          · rw [PWp.eq_12] at hwp
            exact resetWrap_pwp true x n ci relaxed k hmax.2 hx hwp
        · have hchF := Bool.eq_false_iff.mpr hch
          simp only [hchF, Bool.false_eq_true, ↓reduceIte, passM_pure_run]
          exact ⟨by omega, by simp only [codeMaxId, Nat.max_lt]; omega, fun _ h => h⟩
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte, passM_pure_run]
        exact ⟨Nat.le_refl n, by simp only [codeMaxId, Nat.max_lt]; omega, fun _ h => h⟩
    · simp only [hyx, Bool.false_eq_true, ↓reduceIte, passM_bind_run, passM_pure_run]
      have ih := insertAtDeathRc_spec (ar := ar) (Δ := Δ) x ci relaxed k n hxlt hmax.2
      refine ⟨ih.1, ?_, fun hx hwp => ?_⟩
      · simp only [codeMaxId, Nat.max_lt]; exact ⟨Nat.lt_of_lt_of_le hmax.1 ih.1, ih.2.1⟩
      · rw [PWp.eq_12] at hwp ⊢; exact ih.2.2 hx hwp
  | .let_ z ty v k, n, hxlt, hmax => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    rw [insertAtDeathRc.eq_2]
    by_cases hstop : (z == x || valIsCtorUsing x v || valIsOwnedUse x v) = true
    · simp only [hstop, ↓reduceIte, passM_pure_run]
      exact ⟨Nat.le_refl n, by simp only [codeMaxId, Nat.max_lt]; exact hmax, fun _ h => h⟩
    · simp only [hstop, Bool.false_eq_true, ↓reduceIte, passM_bind_run, passM_pure_run]
      have hzx : x ≠ z := fun h => by subst h; simp at hstop
      have ih := insertAtDeathRc_spec (ar := ar) (Δ := Δ) x ci relaxed k n hxlt hmax.2.2
      refine ⟨ih.1, ?_, fun hx hwp => ?_⟩
      · simp only [codeMaxId, Nat.max_lt]
        exact ⟨Nat.lt_of_lt_of_le hmax.1 ih.1, Nat.lt_of_lt_of_le hmax.2.1 ih.1, ih.2.1⟩
      · rw [PWp.eq_1] at hwp ⊢
        exact PVal.wp_conseq (PEnv.le_refl Δ)
          (fun r hk => ih.2.2 (by simp [PValEnv.set, hzx, hx]) hk) (fun _ he => he) hwp
  | .inc y m chk k, n, hxlt, hmax => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    rw [insertAtDeathRc.eq_3]
    by_cases hyx : (y == x) = true
    · simp only [hyx, ↓reduceIte, passM_pure_run]
      exact ⟨Nat.le_refl n, by simp only [codeMaxId, Nat.max_lt]; exact hmax, fun _ h => h⟩
    · simp only [hyx, Bool.false_eq_true, ↓reduceIte, passM_bind_run, passM_pure_run]
      have ih := insertAtDeathRc_spec (ar := ar) (Δ := Δ) x ci relaxed k n hxlt hmax.2
      refine ⟨ih.1, ?_, fun hx hwp => ?_⟩
      · simp only [codeMaxId, Nat.max_lt]; exact ⟨Nat.lt_of_lt_of_le hmax.1 ih.1, ih.2.1⟩
      · rw [PWp.eq_11] at hwp ⊢; exact ih.2.2 hx hwp
  | .cases discr alts, n, hxlt, hmax => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    rw [insertAtDeathRc.eq_4]
    by_cases huse : codeUsesVar x (.cases discr alts) = true
    · simp only [huse, ↓reduceIte]
      by_cases hdx : (discr == x) = true
      · simp only [hdx, ↓reduceIte, passM_pure_run]
        exact ⟨Nat.le_refl n, by simp only [codeMaxId, Nat.max_lt]; exact hmax, fun _ h => h⟩
      · simp only [hdx, Bool.false_eq_true, ↓reduceIte, passM_bind_run, passM_pure_run]
        have ih := insertAtDeathRcAlts_spec (ar := ar) (Δ := Δ) x ci relaxed alts n hxlt hmax.2
        refine ⟨ih.1, ?_, fun {J ρ Q X} hx hwp => ?_⟩
        · simp only [codeMaxId, Nat.max_lt]; exact ⟨Nat.lt_of_lt_of_le hmax.1 ih.1, ih.2.1⟩
        · rw [PWp.eq_4] at hwp ⊢
          cases ht : (ρ discr).bind PVal.tag? <;> simp [ht] at hwp ⊢
          exact ih.2.2.1 _ hx (ih.2.2.2 hx) hwp
    · simp only [huse, Bool.false_eq_true, ↓reduceIte, passM_pure_run]
      exact ⟨Nat.le_refl n, by simp only [codeMaxId, Nat.max_lt]; exact hmax, fun _ h => h⟩
  | .jp _ _ _ _, n, _, hmax | .jmp _ _, n, _, hmax | .ret _, n, _, hmax
  | .unreach, n, _, hmax | .oset _ _ _ _, n, _, hmax | .uset _ _ _ _, n, _, hmax
  | .sset _ _ _ _ _ _, n, _, hmax | .setTag _ _ _, n, _, hmax | .del _ _, n, _, hmax => by
    simp only [insertAtDeathRc, passM_pure_run]
    exact ⟨Nat.le_refl n, hmax, fun _ h => h⟩

private theorem insertAtDeathRcAlts_spec {ar : PArity} {Δ : PEnv} (x : Nat) (ci : LcCtor)
    (relaxed : Bool) :
    ∀ (alts : List (LcPat × LcCode)) (n : Nat), x < n → altsMaxId alts < n →
      let (alts', n') := (insertAtDeathRcAlts x ci relaxed alts).run n
      n ≤ n' ∧ altsMaxId alts' < n' ∧
      (∀ (tag : Nat) {J : PJEnv} {ρ : PValEnv} {Q : PPost} {X : PXPost} {d₁ d₂ : Prop},
        (ρ x).isSome = true → (d₁ → d₂) →
        PWpCtorAlts ar Δ J ρ Q X tag alts d₁ → PWpCtorAlts ar Δ J ρ Q X tag alts' d₂) ∧
      (∀ {J : PJEnv} {ρ : PValEnv} {Q : PPost} {X : PXPost},
        (ρ x).isSome = true → PWpDfltAlts ar Δ J ρ Q X alts → PWpDfltAlts ar Δ J ρ Q X alts')
  | [], n, _, _ => by
    rw [insertAtDeathRcAlts.eq_1, passM_pure_run]
    refine ⟨Nat.le_refl n, by simp only [altsMaxId]; omega, fun _ => ?_, fun _ hdf => ?_⟩
    · intro _ _ _ _ _ _ _ hd h; rw [PWpCtorAlts.eq_1] at h ⊢; exact hd h
    · rw [PWpDfltAlts.eq_1] at hdf; exact False.elim hdf
  | (pat, b) :: rest, n, hxlt, hmax => by
    simp only [altsMaxId, Nat.max_lt] at hmax
    rw [insertAtDeathRcAlts.eq_2, passM_bind_run, passM_bind_run, passM_pure_run]
    have ihB := insertAtDeathRc_spec (ar := ar) (Δ := Δ) x ci relaxed b n hxlt hmax.1
    let rb := (insertAtDeathRc x ci relaxed b).run n
    have ihR := insertAtDeathRcAlts_spec (ar := ar) (Δ := Δ) x ci relaxed rest rb.2
      (Nat.lt_of_lt_of_le hxlt ihB.1) (Nat.lt_of_lt_of_le hmax.2 ihB.1)
    refine ⟨Nat.le_trans ihB.1 ihR.1, ?_, ?_, ?_⟩
    · simp only [altsMaxId, Nat.max_lt]
      exact ⟨Nat.lt_of_lt_of_le ihB.2.1 ihR.1, ihR.2.1⟩
    · intro tag J ρ Q X d₁ d₂ hx hd hct
      cases pat with
      | ctor ci' _ =>
        rw [PWpCtorAlts.eq_2] at hct ⊢
        by_cases hci : ci' = tag
        · rw [ite_eq_left hci] at hct ⊢; exact ihB.2.2 hx hct
        · rw [ite_eq_right hci] at hct ⊢; exact ihR.2.2.1 tag hx hd hct
      | dflt =>
        rw [PWpCtorAlts.eq_3] at hct ⊢; exact ihR.2.2.1 tag hx hd hct
    · intro J ρ Q X hx hdf
      cases pat with
      | dflt => rw [PWpDfltAlts.eq_2] at hdf ⊢; exact ihB.2.2 hx hdf
      | ctor _ _ => rw [PWpDfltAlts.eq_3] at hdf ⊢; exact ihR.2.2.2 hx hdf
end

private theorem pValEnv_bindAll_isSome_of_not_any (x : Nat) :
    ∀ (ps : List LcParam) (as : List PVal) (ρ : PValEnv),
      ps.any (·.id == x) = false → (ρ x).isSome = true →
      ((ρ.bindAll ps as) x).isSome = true
  | [], _, _, _, h => h
  | _ :: _, [], _, _, h => h
  | p :: ps, v :: vs, ρ, hnone, h => by
    simp only [List.any_cons, Bool.or_eq_false_iff] at hnone
    have hpne : x ≠ p.id := fun heq => by subst heq; simp at hnone
    exact pValEnv_bindAll_isSome_of_not_any x ps vs (ρ.set p.id v) hnone.2
      (by simp [PValEnv.set, hpne, h])

mutual
private theorem insertAtDeathPreRcGo_spec {ar : PArity} {Δ : PEnv} (x : Nat) (ci : LcCtor)
    (relaxed : Bool) :
    ∀ (c : LcCode) (n : Nat), x < n → codeMaxId c < n →
      let ((c', _), n') := (insertAtDeathPreRcGo x ci relaxed c).run n
      n ≤ n' ∧ codeMaxId c' < n' ∧
      ∀ {J : PJEnv} {ρ : PValEnv} {Q : PPost} {X : PXPost},
        (ρ x).isSome = true → PWp ar Δ J ρ Q X c → PWp ar Δ J ρ Q X c'
  | .cases discr alts, n, hxlt, hmax => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    rw [insertAtDeathPreRcGo.eq_1]
    by_cases huse : codeUsesVar x (.cases discr alts) = true
    · simp only [huse, ↓reduceIte]
      by_cases hdx : (discr == x) = true
      · simp only [hdx, ↓reduceIte, passM_pure_run]
        exact ⟨Nat.le_refl n, by simp only [codeMaxId, Nat.max_lt]; exact hmax, fun _ h => h⟩
      · simp only [hdx, Bool.false_eq_true, ↓reduceIte, passM_bind_run, passM_pure_run]
        have ih := insertAtDeathPreRcAlts_spec (ar := ar) (Δ := Δ) x ci relaxed alts n hxlt hmax.2
        refine ⟨ih.1, ?_, fun {J ρ Q X} hx hwp => ?_⟩
        · simp only [codeMaxId, Nat.max_lt]; exact ⟨Nat.lt_of_lt_of_le hmax.1 ih.1, ih.2.1⟩
        · rw [PWp.eq_4] at hwp ⊢
          cases ht : (ρ discr).bind PVal.tag? <;> simp [ht] at hwp ⊢
          exact ih.2.2.1 _ hx (ih.2.2.2 hx) hwp
    · simp only [huse, Bool.false_eq_true, ↓reduceIte, passM_pure_run]
      exact ⟨Nat.le_refl n, by simp only [codeMaxId, Nat.max_lt]; exact hmax, fun _ h => h⟩
  | .jp j ps body k, n, hxlt, hmax => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    rw [insertAtDeathPreRcGo.eq_2]
    by_cases hsh : ps.any (·.id == x) = true
    · simp only [hsh, ↓reduceIte, passM_bind_run, passM_pure_run]
      have ihK := insertAtDeathPreRcGo_spec (ar := ar) (Δ := Δ) x ci relaxed k n hxlt hmax.2.2.2
      refine ⟨ihK.1, ?_, fun hx hwp => ?_⟩
      · simp only [codeMaxId, Nat.max_lt]
        exact ⟨Nat.lt_of_lt_of_le hmax.1 ihK.1, Nat.lt_of_lt_of_le hmax.2.1 ihK.1,
          Nat.lt_of_lt_of_le hmax.2.2.1 ihK.1, ihK.2.1⟩
      · rw [PWp.eq_2] at hwp ⊢; intro Jj hcl; exact ihK.2.2 hx (hwp Jj hcl)
    · have hshF := Bool.eq_false_iff.mpr hsh
      simp only [hshF, Bool.false_eq_true, ↓reduceIte, passM_bind_run, passM_pure_run]
      have ihK := insertAtDeathPreRcGo_spec (ar := ar) (Δ := Δ) x ci relaxed k n hxlt hmax.2.2.2
      let rk := (insertAtDeathPreRcGo x ci relaxed k).run n
      have ihB := insertAtDeathPreRcGo_spec (ar := ar) (Δ := Δ) x ci relaxed body rk.2
        (Nat.lt_of_lt_of_le hxlt ihK.1) (Nat.lt_of_lt_of_le hmax.2.2.1 ihK.1)
      refine ⟨Nat.le_trans ihK.1 ihB.1, ?_, fun {J ρ Q X} hx hwp => ?_⟩
      · simp only [codeMaxId, Nat.max_lt]
        exact ⟨Nat.lt_of_lt_of_le hmax.1 (Nat.le_trans ihK.1 ihB.1),
          Nat.lt_of_lt_of_le hmax.2.1 (Nat.le_trans ihK.1 ihB.1),
          ihB.2.1, Nat.lt_of_lt_of_le ihK.2.1 ihB.1⟩
      · rw [PWp.eq_2] at hwp ⊢
        intro Jj hcl
        exact ihK.2.2 hx (hwp Jj fun as hlen hb =>
          hcl as hlen (ihB.2.2 (pValEnv_bindAll_isSome_of_not_any x ps as ρ hshF hx) hb))
  | .let_ z ty v k, n, hxlt, hmax => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    rw [insertAtDeathPreRcGo.eq_3]
    by_cases hct : valIsCtorUsing x v = true
    · simp only [hct, ↓reduceIte, passM_pure_run]
      exact ⟨Nat.le_refl n, by simp only [codeMaxId, Nat.max_lt]; exact hmax, fun _ h => h⟩
    · simp only [hct, Bool.false_eq_true, ↓reduceIte]
      by_cases hzx : (z == x) = true
      · simp only [hzx, ↓reduceIte, passM_pure_run]
        exact ⟨Nat.le_refl n, by simp only [codeMaxId, Nat.max_lt]; exact hmax, fun _ h => h⟩
      · simp only [hzx, Bool.false_eq_true, ↓reduceIte, passM_bind_run]
        have hzne : x ≠ z := fun h => by subst h; simp at hzx
        have ihK := insertAtDeathPreRcGo_spec (ar := ar) (Δ := Δ) x ci relaxed k n hxlt hmax.2.2
        let rk := (insertAtDeathPreRcGo x ci relaxed k).run n
        have hbase : n ≤ rk.2 ∧ codeMaxId (.let_ z ty v rk.1.1) < rk.2 ∧
            ∀ {J : PJEnv} {ρ : PValEnv} {Q : PPost} {X : PXPost},
              (ρ x).isSome = true → PWp ar Δ J ρ Q X (.let_ z ty v k) →
              PWp ar Δ J ρ Q X (.let_ z ty v rk.1.1) := by
          refine ⟨ihK.1, ?_, fun hx hwp => ?_⟩
          · simp only [codeMaxId, Nat.max_lt]
            exact ⟨Nat.lt_of_lt_of_le hmax.1 ihK.1, Nat.lt_of_lt_of_le hmax.2.1 ihK.1, ihK.2.1⟩
          · rw [PWp.eq_1] at hwp ⊢
            exact PVal.wp_conseq (PEnv.le_refl Δ)
              (fun r hk => ihK.2.2 (by simp [PValEnv.set, hzne, hx]) hk) (fun _ he => he) hwp
        by_cases hfnd : rk.1.2 = true
        · simp only [show ((insertAtDeathPreRcGo x ci relaxed k).run n) = rk from rfl,
            hfnd, ↓reduceIte, passM_pure_run]
          exact hbase
        · have hfndF := Bool.eq_false_iff.mpr hfnd
          simp only [show ((insertAtDeathPreRcGo x ci relaxed k).run n) = rk from rfl,
            hfndF, Bool.false_eq_true, ↓reduceIte]
          by_cases hown : valIsOwnedUse x v = true
          · simp only [hown, ↓reduceIte, passM_pure_run]; exact hbase
          · simp only [hown, Bool.false_eq_true, ↓reduceIte]
            by_cases hvu : valUsesVar x v = true
            · simp only [hvu, ↓reduceIte, passM_bind_run, passM_pure_run]
              have htry := tryInsertPreRc_spec (ar := ar) (Δ := Δ) x ci relaxed rk.1.1 rk.2
                (Nat.lt_of_lt_of_le hxlt ihK.1) ihK.2.1
              refine ⟨Nat.le_trans ihK.1 htry.1, ?_, fun {J ρ Q X} hx hwp => ?_⟩
              · simp only [codeMaxId, Nat.max_lt]
                exact ⟨Nat.lt_of_lt_of_le hmax.1 (Nat.le_trans ihK.1 htry.1),
                  Nat.lt_of_lt_of_le hmax.2.1 (Nat.le_trans ihK.1 htry.1), htry.2.1⟩
              · rw [PWp.eq_1] at hwp ⊢
                refine PVal.wp_conseq (PEnv.le_refl Δ) (fun r hk => ?_) (fun _ he => he) hwp
                have hx' : ((ρ.set z r) x).isSome = true := by simp [PValEnv.set, hzne, hx]
                exact htry.2.2 hx' (ihK.2.2 hx' hk)
            · simp only [hvu, Bool.false_eq_true, ↓reduceIte, passM_pure_run]; exact hbase
  | .uset z i y k, n, hxlt, hmax => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    rw [insertAtDeathPreRcGo.eq_4]
    by_cases hzx : (z == x) = true
    · simp only [hzx, ↓reduceIte, passM_pure_run]
      exact ⟨Nat.le_refl n, by simp only [codeMaxId, Nat.max_lt]; exact hmax, fun _ h => h⟩
    · simp only [hzx, Bool.false_eq_true, ↓reduceIte, passM_bind_run]
      have hzne : x ≠ z := fun h => by subst h; simp at hzx
      have ihK := insertAtDeathPreRcGo_spec (ar := ar) (Δ := Δ) x ci relaxed k n hxlt hmax.2.2
      let rk := (insertAtDeathPreRcGo x ci relaxed k).run n
      have hbase : n ≤ rk.2 ∧ codeMaxId (.uset z i y rk.1.1) < rk.2 ∧
          ∀ {J : PJEnv} {ρ : PValEnv} {Q : PPost} {X : PXPost},
            (ρ x).isSome = true → PWp ar Δ J ρ Q X (.uset z i y k) →
            PWp ar Δ J ρ Q X (.uset z i y rk.1.1) := by
        refine ⟨ihK.1, ?_, fun {J ρ Q X} hx hwp => ?_⟩
        · simp only [codeMaxId, Nat.max_lt]
          exact ⟨Nat.lt_of_lt_of_le hmax.1 ihK.1, Nat.lt_of_lt_of_le hmax.2.1 ihK.1, ihK.2.1⟩
        · rw [PWp.eq_8] at hwp ⊢
          cases hz0 : ρ z <;> cases hy0 : ρ y <;> simp [hz0, hy0] at hwp ⊢
          rename_i xv yv
          cases hs : xv.setUsize i yv <;> simp [hs] at hwp ⊢
          exact ihK.2.2 (by simp [PValEnv.set, hzne, hx]) hwp
      by_cases hfnd : rk.1.2 = true
      · simp only [show ((insertAtDeathPreRcGo x ci relaxed k).run n) = rk from rfl,
          hfnd, ↓reduceIte, passM_pure_run]
        exact hbase
      · have hfndF := Bool.eq_false_iff.mpr hfnd
        simp only [show ((insertAtDeathPreRcGo x ci relaxed k).run n) = rk from rfl,
          hfndF, Bool.false_eq_true, ↓reduceIte]
        by_cases hyx : (y == x) = true
        · simp only [hyx, ↓reduceIte, passM_bind_run, passM_pure_run]
          have htry := tryInsertPreRc_spec (ar := ar) (Δ := Δ) x ci relaxed rk.1.1 rk.2
            (Nat.lt_of_lt_of_le hxlt ihK.1) ihK.2.1
          refine ⟨Nat.le_trans ihK.1 htry.1, ?_, fun {J ρ Q X} hx hwp => ?_⟩
          · simp only [codeMaxId, Nat.max_lt]
            exact ⟨Nat.lt_of_lt_of_le hmax.1 (Nat.le_trans ihK.1 htry.1),
              Nat.lt_of_lt_of_le hmax.2.1 (Nat.le_trans ihK.1 htry.1), htry.2.1⟩
          · rw [PWp.eq_8] at hwp ⊢
            cases hz0 : ρ z <;> cases hy0 : ρ y <;> simp [hz0, hy0] at hwp ⊢
            rename_i xv yv
            cases hs : xv.setUsize i yv with
            | none => simp [hs] at hwp
            | some xv' =>
              simp only [hs] at hwp ⊢
              have hx' : ((ρ.set z xv') x).isSome = true := by simp [PValEnv.set, hzne, hx]
              exact htry.2.2 hx' (ihK.2.2 hx' hwp)
        · simp only [hyx, Bool.false_eq_true, ↓reduceIte, passM_pure_run]; exact hbase
  | .sset z m off y ty k, n, hxlt, hmax => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    rw [insertAtDeathPreRcGo.eq_5]
    by_cases hzx : (z == x) = true
    · simp only [hzx, ↓reduceIte, passM_pure_run]
      exact ⟨Nat.le_refl n, by simp only [codeMaxId, Nat.max_lt]; exact hmax, fun _ h => h⟩
    · simp only [hzx, Bool.false_eq_true, ↓reduceIte, passM_bind_run]
      have hzne : x ≠ z := fun h => by subst h; simp at hzx
      have ihK := insertAtDeathPreRcGo_spec (ar := ar) (Δ := Δ) x ci relaxed k n hxlt hmax.2.2
      let rk := (insertAtDeathPreRcGo x ci relaxed k).run n
      have hbase : n ≤ rk.2 ∧ codeMaxId (.sset z m off y ty rk.1.1) < rk.2 ∧
          ∀ {J : PJEnv} {ρ : PValEnv} {Q : PPost} {X : PXPost},
            (ρ x).isSome = true → PWp ar Δ J ρ Q X (.sset z m off y ty k) →
            PWp ar Δ J ρ Q X (.sset z m off y ty rk.1.1) := by
        refine ⟨ihK.1, ?_, fun {J ρ Q X} hx hwp => ?_⟩
        · simp only [codeMaxId, Nat.max_lt]
          exact ⟨Nat.lt_of_lt_of_le hmax.1 ihK.1, Nat.lt_of_lt_of_le hmax.2.1 ihK.1, ihK.2.1⟩
        · rw [PWp.eq_9] at hwp ⊢
          cases hz0 : ρ z <;> cases hy0 : ρ y <;> simp [hz0, hy0] at hwp ⊢
          rename_i xv yv
          cases hs : xv.setScalar m off ty yv <;> simp [hs] at hwp ⊢
          exact ihK.2.2 (by simp [PValEnv.set, hzne, hx]) hwp
      by_cases hfnd : rk.1.2 = true
      · simp only [show ((insertAtDeathPreRcGo x ci relaxed k).run n) = rk from rfl,
          hfnd, ↓reduceIte, passM_pure_run]
        exact hbase
      · have hfndF := Bool.eq_false_iff.mpr hfnd
        simp only [show ((insertAtDeathPreRcGo x ci relaxed k).run n) = rk from rfl,
          hfndF, Bool.false_eq_true, ↓reduceIte]
        by_cases hyx : (y == x) = true
        · simp only [hyx, ↓reduceIte, passM_bind_run, passM_pure_run]
          have htry := tryInsertPreRc_spec (ar := ar) (Δ := Δ) x ci relaxed rk.1.1 rk.2
            (Nat.lt_of_lt_of_le hxlt ihK.1) ihK.2.1
          refine ⟨Nat.le_trans ihK.1 htry.1, ?_, fun {J ρ Q X} hx hwp => ?_⟩
          · simp only [codeMaxId, Nat.max_lt]
            exact ⟨Nat.lt_of_lt_of_le hmax.1 (Nat.le_trans ihK.1 htry.1),
              Nat.lt_of_lt_of_le hmax.2.1 (Nat.le_trans ihK.1 htry.1), htry.2.1⟩
          · rw [PWp.eq_9] at hwp ⊢
            cases hz0 : ρ z <;> cases hy0 : ρ y <;> simp [hz0, hy0] at hwp ⊢
            rename_i xv yv
            cases hs : xv.setScalar m off ty yv with
            | none => simp [hs] at hwp
            | some xv' =>
              simp only [hs] at hwp ⊢
              have hx' : ((ρ.set z xv') x).isSome = true := by simp [PValEnv.set, hzne, hx]
              exact htry.2.2 hx' (ihK.2.2 hx' hwp)
        · simp only [hyx, Bool.false_eq_true, ↓reduceIte, passM_pure_run]; exact hbase
  | .jmp _ _, n, _, hmax | .ret _, n, _, hmax | .unreach, n, _, hmax
  | .oset _ _ _ _, n, _, hmax | .setTag _ _ _, n, _, hmax
  | .inc _ _ _ _, n, _, hmax | .dec _ _ _ _, n, _, hmax | .del _ _, n, _, hmax => by
    simp only [insertAtDeathPreRcGo, passM_pure_run]
    exact ⟨Nat.le_refl n, hmax, fun _ h => h⟩

private theorem insertAtDeathPreRcAlts_spec {ar : PArity} {Δ : PEnv} (x : Nat) (ci : LcCtor)
    (relaxed : Bool) :
    ∀ (alts : List (LcPat × LcCode)) (n : Nat), x < n → altsMaxId alts < n →
      let (alts', n') := (insertAtDeathPreRcAlts x ci relaxed alts).run n
      n ≤ n' ∧ altsMaxId alts' < n' ∧
      (∀ (tag : Nat) {J : PJEnv} {ρ : PValEnv} {Q : PPost} {X : PXPost} {d₁ d₂ : Prop},
        (ρ x).isSome = true → (d₁ → d₂) →
        PWpCtorAlts ar Δ J ρ Q X tag alts d₁ → PWpCtorAlts ar Δ J ρ Q X tag alts' d₂) ∧
      (∀ {J : PJEnv} {ρ : PValEnv} {Q : PPost} {X : PXPost},
        (ρ x).isSome = true → PWpDfltAlts ar Δ J ρ Q X alts → PWpDfltAlts ar Δ J ρ Q X alts')
  | [], n, _, _ => by
    rw [insertAtDeathPreRcAlts.eq_1, passM_pure_run]
    refine ⟨Nat.le_refl n, by simp only [altsMaxId]; omega, fun _ => ?_, fun _ hdf => ?_⟩
    · intro _ _ _ _ _ _ _ hd h; rw [PWpCtorAlts.eq_1] at h ⊢; exact hd h
    · rw [PWpDfltAlts.eq_1] at hdf; exact False.elim hdf
  | (pat, b) :: rest, n, hxlt, hmax => by
    simp only [altsMaxId, Nat.max_lt] at hmax
    have ihB0 := insertAtDeathPreRcGo_spec (ar := ar) (Δ := Δ) x ci relaxed b n hxlt hmax.1
    let rb0 := (insertAtDeathPreRcGo x ci relaxed b).run n
    let stepB : PassM LcCode :=
      if rb0.1.2 then pure rb0.1.1 else tryInsertPreRc x ci relaxed rb0.1.1
    have ihB :
        let rb := stepB.run rb0.2
        n ≤ rb.2 ∧ codeMaxId rb.1 < rb.2 ∧
        ∀ {J : PJEnv} {ρ : PValEnv} {Q : PPost} {X : PXPost},
          (ρ x).isSome = true → PWp ar Δ J ρ Q X b → PWp ar Δ J ρ Q X rb.1 := by
      by_cases hal : rb0.1.2 = true
      · simp only [stepB, hal, ↓reduceIte, passM_pure_run]; exact ihB0
      · have halF := Bool.eq_false_iff.mpr hal
        simp only [stepB, halF, Bool.false_eq_true, ↓reduceIte]
        have htry := tryInsertPreRc_spec (ar := ar) (Δ := Δ) x ci relaxed rb0.1.1 rb0.2
          (Nat.lt_of_lt_of_le hxlt ihB0.1) ihB0.2.1
        exact ⟨Nat.le_trans ihB0.1 htry.1, htry.2.1, fun hx hwp => htry.2.2 hx (ihB0.2.2 hx hwp)⟩
    let rb := stepB.run rb0.2
    have ihR := insertAtDeathPreRcAlts_spec (ar := ar) (Δ := Δ) x ci relaxed rest rb.2
      (Nat.lt_of_lt_of_le hxlt ihB.1) (Nat.lt_of_lt_of_le hmax.2 ihB.1)
    have hrunEq : (insertAtDeathPreRcAlts x ci relaxed ((pat, b) :: rest)).run n =
        let r := (insertAtDeathPreRcAlts x ci relaxed rest).run rb.2
        ((pat, rb.1) :: r.1, r.2) := by
      rw [insertAtDeathPreRcAlts.eq_2, passM_bind_run]
      dsimp only [rb, stepB, rb0]
      cases ((insertAtDeathPreRcGo x ci relaxed b).run n).1.2 <;> rfl
    rw [hrunEq]
    refine ⟨Nat.le_trans ihB.1 ihR.1, ?_, ?_, ?_⟩
    · simp only [altsMaxId, Nat.max_lt]
      exact ⟨Nat.lt_of_lt_of_le ihB.2.1 ihR.1, ihR.2.1⟩
    · intro tag J ρ Q X d₁ d₂ hx hd hct
      cases pat with
      | ctor ci' _ =>
        rw [PWpCtorAlts.eq_2] at hct ⊢
        by_cases hci : ci' = tag
        · rw [ite_eq_left hci] at hct ⊢; exact ihB.2.2 hx hct
        · rw [ite_eq_right hci] at hct ⊢; exact ihR.2.2.1 tag hx hd hct
      | dflt =>
        rw [PWpCtorAlts.eq_3] at hct ⊢; exact ihR.2.2.1 tag hx hd hct
    · intro J ρ Q X hx hdf
      cases pat with
      | dflt => rw [PWpDfltAlts.eq_2] at hdf ⊢; exact ihB.2.2 hx hdf
      | ctor _ _ => rw [PWpDfltAlts.eq_3] at hdf ⊢; exact ihR.2.2.2 hx hdf
end

private theorem insertAtDeathPreRc_spec {ar : PArity} {Δ : PEnv} (x : Nat) (ci : LcCtor)
    (relaxed : Bool) (c : LcCode) (n : Nat) (hxlt : x < n) (hmax : codeMaxId c < n) :
    let (c', n') := (insertAtDeathPreRc x ci relaxed c).run n
    n ≤ n' ∧ codeMaxId c' < n' ∧
    ∀ {J : PJEnv} {ρ : PValEnv} {Q : PPost} {X : PXPost},
      (ρ x).isSome = true → PWp ar Δ J ρ Q X c → PWp ar Δ J ρ Q X c' := by
  unfold insertAtDeathPreRc
  rw [passM_bind_run]
  have ih0 := insertAtDeathPreRcGo_spec (ar := ar) (Δ := Δ) x ci relaxed c n hxlt hmax
  let r0 := (insertAtDeathPreRcGo x ci relaxed c).run n
  by_cases hal : r0.1.2 = true
  · simp only [show ((insertAtDeathPreRcGo x ci relaxed c).run n) = r0 from rfl,
      hal, ↓reduceIte, passM_pure_run]
    exact ih0
  · have halF := Bool.eq_false_iff.mpr hal
    simp only [show ((insertAtDeathPreRcGo x ci relaxed c).run n) = r0 from rfl,
      halF, Bool.false_eq_true, ↓reduceIte]
    have htry := tryInsertPreRc_spec (ar := ar) (Δ := Δ) x ci relaxed r0.1.1 r0.2
      (Nat.lt_of_lt_of_le hxlt ih0.1) ih0.2.1
    exact ⟨Nat.le_trans ih0.1 htry.1, htry.2.1, fun hx hwp => htry.2.2 hx (ih0.2.2 hx hwp)⟩

/-! ## 2. Top-Level `insertResetReuse` Tier-P Soundness (`R`) -/

mutual
private theorem insertResetReusePassM_spec {ar : PArity} {Δ : PEnv}
    (ctors : List LcCtor) (rcMode relaxed : Bool) :
    ∀ (c : LcCode) (already : List Nat) (n : Nat), codeMaxId c < n →
      let (c', n') := (insertResetReusePassM ctors rcMode relaxed already c).run n
      n ≤ n' ∧ codeMaxId c' < n' ∧
      ∀ {J : PJEnv} {ρ : PValEnv} {Q : PPost} {X : PXPost},
        PWp ar Δ J ρ Q X c → PWp ar Δ J ρ Q X c'
  | .cases x alts, already, n, hmax => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    rw [insertResetReusePassM.eq_1, passM_bind_run, passM_pure_run]
    let skip := already.contains x
    let already' := if skip then already else x :: already
    have ih := insertResetReuseAltsM_spec (ar := ar) (Δ := Δ) ctors rcMode relaxed
      already' skip x alts n hmax.1 hmax.2
    refine ⟨ih.1, ?_, fun {J ρ Q X} hwp => ?_⟩
    · simp only [codeMaxId, Nat.max_lt]; exact ⟨Nat.lt_of_lt_of_le hmax.1 ih.1, ih.2.1⟩
    · rw [PWp.eq_4] at hwp ⊢
      cases ht : (ρ x).bind PVal.tag? with
      | none => simp [ht] at hwp
      | some tag =>
        simp only [ht] at hwp ⊢
        have hx : (ρ x).isSome = true := by
          cases hrx : ρ x with | none => simp [hrx] at ht | some _ => rfl
        exact ih.2.2.1 tag hx (ih.2.2.2 hx) hwp
  | .jp j ps body k, already, n, hmax => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    rw [insertResetReusePassM.eq_2, passM_bind_run, passM_bind_run, passM_pure_run]
    let alreadyB := ps.foldl (fun acc p => if p.borrow then p.id :: acc else acc) already
    have ihB := insertResetReusePassM_spec (ar := ar) (Δ := Δ) ctors rcMode relaxed
      body alreadyB n hmax.2.2.1
    let rb := (insertResetReusePassM ctors rcMode relaxed alreadyB body).run n
    have ihK := insertResetReusePassM_spec (ar := ar) (Δ := Δ) ctors rcMode relaxed
      k already rb.2 (Nat.lt_of_lt_of_le hmax.2.2.2 ihB.1)
    refine ⟨Nat.le_trans ihB.1 ihK.1, ?_, fun hwp => ?_⟩
    · simp only [codeMaxId, Nat.max_lt]
      exact ⟨Nat.lt_of_lt_of_le hmax.1 (Nat.le_trans ihB.1 ihK.1),
        Nat.lt_of_lt_of_le hmax.2.1 (Nat.le_trans ihB.1 ihK.1),
        Nat.lt_of_lt_of_le ihB.2.1 ihK.1, ihK.2.1⟩
    · rw [PWp.eq_2] at hwp ⊢
      intro Jj hcl
      exact ihK.2.2 (hwp Jj fun as hlen hb => hcl as hlen (ihB.2.2 hb))
  | .let_ z ty v k, already, n, hmax => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    rw [insertResetReusePassM.eq_3, passM_bind_run, passM_pure_run]
    have ih := insertResetReusePassM_spec (ar := ar) (Δ := Δ) ctors rcMode relaxed
      k already n hmax.2.2
    refine ⟨ih.1, ?_, fun hwp => ?_⟩
    · simp only [codeMaxId, Nat.max_lt]
      exact ⟨Nat.lt_of_lt_of_le hmax.1 ih.1, Nat.lt_of_lt_of_le hmax.2.1 ih.1, ih.2.1⟩
    · rw [PWp.eq_1] at hwp ⊢
      exact PVal.wp_conseq (PEnv.le_refl Δ) (fun _ hk => ih.2.2 hk) (fun _ he => he) hwp
  | .oset y i a k, already, n, hmax => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    rw [insertResetReusePassM.eq_4, passM_bind_run, passM_pure_run]
    have ih := insertResetReusePassM_spec (ar := ar) (Δ := Δ) ctors rcMode relaxed
      k already n hmax.2.2
    refine ⟨ih.1, ?_, fun {J ρ Q X} hwp => ?_⟩
    · simp only [codeMaxId, Nat.max_lt]
      exact ⟨Nat.lt_of_lt_of_le hmax.1 ih.1, Nat.lt_of_lt_of_le hmax.2.1 ih.1, ih.2.1⟩
    · rw [PWp.eq_7] at hwp ⊢
      cases h1 : ρ y <;> cases h2 : ρ.evalArg a <;> simp [h1, h2] at hwp ⊢
      rename_i xv yv
      cases hs : xv.setObj i yv <;> simp [hs] at hwp ⊢; exact ih.2.2 hwp
  | .uset y i z k, already, n, hmax => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    rw [insertResetReusePassM.eq_5, passM_bind_run, passM_pure_run]
    have ih := insertResetReusePassM_spec (ar := ar) (Δ := Δ) ctors rcMode relaxed
      k already n hmax.2.2
    refine ⟨ih.1, ?_, fun {J ρ Q X} hwp => ?_⟩
    · simp only [codeMaxId, Nat.max_lt]
      exact ⟨Nat.lt_of_lt_of_le hmax.1 ih.1, Nat.lt_of_lt_of_le hmax.2.1 ih.1, ih.2.1⟩
    · rw [PWp.eq_8] at hwp ⊢
      cases h1 : ρ y <;> cases h2 : ρ z <;> simp [h1, h2] at hwp ⊢
      rename_i xv zv
      cases hs : xv.setUsize i zv <;> simp [hs] at hwp ⊢; exact ih.2.2 hwp
  | .sset y m off z ty k, already, n, hmax => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    rw [insertResetReusePassM.eq_6, passM_bind_run, passM_pure_run]
    have ih := insertResetReusePassM_spec (ar := ar) (Δ := Δ) ctors rcMode relaxed
      k already n hmax.2.2
    refine ⟨ih.1, ?_, fun {J ρ Q X} hwp => ?_⟩
    · simp only [codeMaxId, Nat.max_lt]
      exact ⟨Nat.lt_of_lt_of_le hmax.1 ih.1, Nat.lt_of_lt_of_le hmax.2.1 ih.1, ih.2.1⟩
    · rw [PWp.eq_9] at hwp ⊢
      cases h1 : ρ y <;> cases h2 : ρ z <;> simp [h1, h2] at hwp ⊢
      rename_i xv zv
      cases hs : xv.setScalar m off ty zv <;> simp [hs] at hwp ⊢; exact ih.2.2 hwp
  | .setTag y cidx k, already, n, hmax => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    rw [insertResetReusePassM.eq_7, passM_bind_run, passM_pure_run]
    have ih := insertResetReusePassM_spec (ar := ar) (Δ := Δ) ctors rcMode relaxed
      k already n hmax.2
    refine ⟨ih.1, ?_, fun {J ρ Q X} hwp => ?_⟩
    · simp only [codeMaxId, Nat.max_lt]; exact ⟨Nat.lt_of_lt_of_le hmax.1 ih.1, ih.2.1⟩
    · rw [PWp.eq_10] at hwp ⊢
      cases hs : (ρ y).bind (·.setTag cidx) <;> simp [hs] at hwp ⊢; exact ih.2.2 hwp
  | .inc _ _ _ k, already, n, hmax => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    rw [insertResetReusePassM.eq_8, passM_bind_run, passM_pure_run]
    have ih := insertResetReusePassM_spec (ar := ar) (Δ := Δ) ctors rcMode relaxed
      k already n hmax.2
    refine ⟨ih.1, ?_, fun hwp => ?_⟩
    · simp only [codeMaxId, Nat.max_lt]; exact ⟨Nat.lt_of_lt_of_le hmax.1 ih.1, ih.2.1⟩
    · rw [PWp.eq_11] at hwp ⊢; exact ih.2.2 hwp
  | .dec _ _ _ k, already, n, hmax => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    rw [insertResetReusePassM.eq_9, passM_bind_run, passM_pure_run]
    have ih := insertResetReusePassM_spec (ar := ar) (Δ := Δ) ctors rcMode relaxed
      k already n hmax.2
    refine ⟨ih.1, ?_, fun hwp => ?_⟩
    · simp only [codeMaxId, Nat.max_lt]; exact ⟨Nat.lt_of_lt_of_le hmax.1 ih.1, ih.2.1⟩
    · rw [PWp.eq_12] at hwp ⊢; exact ih.2.2 hwp
  | .del _ k, already, n, hmax => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    rw [insertResetReusePassM.eq_10, passM_bind_run, passM_pure_run]
    have ih := insertResetReusePassM_spec (ar := ar) (Δ := Δ) ctors rcMode relaxed
      k already n hmax.2
    refine ⟨ih.1, ?_, fun hwp => ?_⟩
    · simp only [codeMaxId, Nat.max_lt]; exact ⟨Nat.lt_of_lt_of_le hmax.1 ih.1, ih.2.1⟩
    · rw [PWp.eq_13] at hwp ⊢; exact ih.2.2 hwp
  | .jmp _ _, _, n, hmax | .ret _, _, n, hmax | .unreach, _, n, hmax => by
    simp only [insertResetReusePassM, passM_pure_run]
    exact ⟨Nat.le_refl n, hmax, fun h => h⟩

private theorem insertResetReuseAltsM_spec {ar : PArity} {Δ : PEnv}
    (ctors : List LcCtor) (rcMode relaxed : Bool) (already : List Nat) (skip : Bool) (x : Nat) :
    ∀ (alts : List (LcPat × LcCode)) (n : Nat), x < n → altsMaxId alts < n →
      let (alts', n') := (insertResetReuseAltsM ctors rcMode relaxed already skip x alts).run n
      n ≤ n' ∧ altsMaxId alts' < n' ∧
      (∀ (tag : Nat) {J : PJEnv} {ρ : PValEnv} {Q : PPost} {X : PXPost} {d₁ d₂ : Prop},
        (ρ x).isSome = true → (d₁ → d₂) →
        PWpCtorAlts ar Δ J ρ Q X tag alts d₁ → PWpCtorAlts ar Δ J ρ Q X tag alts' d₂) ∧
      (∀ {J : PJEnv} {ρ : PValEnv} {Q : PPost} {X : PXPost},
        (ρ x).isSome = true → PWpDfltAlts ar Δ J ρ Q X alts → PWpDfltAlts ar Δ J ρ Q X alts')
  | [], n, _, _ => by
    rw [insertResetReuseAltsM.eq_1, passM_pure_run]
    refine ⟨Nat.le_refl n, by simp only [altsMaxId]; omega, fun _ => ?_, fun _ hdf => ?_⟩
    · intro _ _ _ _ _ _ _ hd h; rw [PWpCtorAlts.eq_1] at h ⊢; exact hd h
    · rw [PWpDfltAlts.eq_1] at hdf; exact False.elim hdf
  | (pat, b) :: rest, n, hxlt, hmax => by
    simp only [altsMaxId, Nat.max_lt] at hmax
    have ih1 := insertResetReusePassM_spec (ar := ar) (Δ := Δ) ctors rcMode relaxed b already n
      hmax.1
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
        n ≤ r2.2 ∧ codeMaxId r2.1 < r2.2 ∧
        ∀ {J : PJEnv} {ρ : PValEnv} {Q : PPost} {X : PXPost},
          (ρ x).isSome = true → PWp ar Δ J ρ Q X b → PWp ar Δ J ρ Q X r2.1 := by
      by_cases hsk : skip = true
      · simp only [step2, hsk, ↓reduceIte, passM_pure_run]
        exact ⟨ih1.1, ih1.2.1, fun _ h => ih1.2.2 h⟩
      · have hskF := Bool.eq_false_iff.mpr hsk
        simp only [step2, hskF, Bool.false_eq_true, ↓reduceIte]
        cases pat with
        | dflt => rw [passM_pure_run]; exact ⟨ih1.1, ih1.2.1, fun _ h => ih1.2.2 h⟩
        | ctor cidx cname =>
          cases hlu : lookupCtor ctors cidx cname with
          | none =>
            simp only [hlu, passM_pure_run]
            exact ⟨ih1.1, ih1.2.1, fun _ h => ih1.2.2 h⟩
          | some ci =>
            simp only [hlu]
            by_cases hsc : ci.isScalar = true
            · simp only [hsc, ↓reduceIte, passM_pure_run]
              exact ⟨ih1.1, ih1.2.1, fun _ h => ih1.2.2 h⟩
            · have hscF := Bool.eq_false_iff.mpr hsc
              simp only [hscF, Bool.false_eq_true, ↓reduceIte]
              cases rcMode with
              | true =>
                simp only [↓reduceIte]
                have hd := insertAtDeathRc_spec (ar := ar) (Δ := Δ) x ci relaxed r1.1 r1.2
                  (Nat.lt_of_lt_of_le hxlt ih1.1) ih1.2.1
                exact ⟨Nat.le_trans ih1.1 hd.1, hd.2.1, fun hx hwp => hd.2.2 hx (ih1.2.2 hwp)⟩
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                have hd := insertAtDeathPreRc_spec (ar := ar) (Δ := Δ) x ci relaxed r1.1 r1.2
                  (Nat.lt_of_lt_of_le hxlt ih1.1) ih1.2.1
                exact ⟨Nat.le_trans ih1.1 hd.1, hd.2.1, fun hx hwp => hd.2.2 hx (ih1.2.2 hwp)⟩
    let r2 := step2.run r1.2
    have ihR := insertResetReuseAltsM_spec (ar := ar) (Δ := Δ) ctors rcMode relaxed already skip x
      rest r2.2 (Nat.lt_of_lt_of_le hxlt ih2.1) (Nat.lt_of_lt_of_le hmax.2 ih2.1)
    have hrunEq : (insertResetReuseAltsM ctors rcMode relaxed already skip x
          ((pat, b) :: rest)).run n =
        let r := (insertResetReuseAltsM ctors rcMode relaxed already skip x rest).run r2.2
        ((pat, r2.1) :: r.1, r.2) := by
      rw [insertResetReuseAltsM.eq_2, passM_bind_run]
      dsimp only [r2, step2, r1]
      cases skip
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases pat with
        | dflt => rfl
        | ctor cidx cname =>
          dsimp only
          cases hlu : lookupCtor ctors cidx cname with
          | none => rfl
          | some ci =>
            dsimp only
            cases ci.isScalar <;> cases rcMode <;> rfl
      · rfl
    rw [hrunEq]
    refine ⟨Nat.le_trans ih2.1 ihR.1, ?_, ?_, ?_⟩
    · simp only [altsMaxId, Nat.max_lt]
      exact ⟨Nat.lt_of_lt_of_le ih2.2.1 ihR.1, ihR.2.1⟩
    · intro tag J ρ Q X d₁ d₂ hx hd hct
      cases pat with
      | ctor ci' _ =>
        rw [PWpCtorAlts.eq_2] at hct ⊢
        by_cases hci : ci' = tag
        · rw [ite_eq_left hci] at hct ⊢; exact ih2.2.2 hx hct
        · rw [ite_eq_right hci] at hct ⊢; exact ihR.2.2.1 tag hx hd hct
      | dflt =>
        rw [PWpCtorAlts.eq_3] at hct ⊢; exact ihR.2.2.1 tag hx hd hct
    · intro J ρ Q X hx hdf
      cases pat with
      | dflt => rw [PWpDfltAlts.eq_2] at hdf ⊢; exact ih2.2.2 hx hdf
      | ctor _ _ => rw [PWpDfltAlts.eq_3] at hdf ⊢; exact ihR.2.2.2 hx hdf
end

/-- `insertResetReuseWithAt` preserves Tier-P `PWp` and maintains `codeMaxId` below `nextId'`. -/
theorem insertResetReuseWithAt_pwp_sound {ar : PArity} {Δ : PEnv}
    (ctors : List LcCtor) (borrowed : List Nat) (c : LcCode) (nextId : Nat)
    (hmax : codeMaxId c < nextId) :
    let (c', nextId') := insertResetReuseWithAt ctors borrowed c nextId
    nextId ≤ nextId' ∧ codeMaxId c' < nextId' ∧
    ∀ {J : PJEnv} {ρ : PValEnv} {Q : PPost} {X : PXPost},
      PWp ar Δ J ρ Q X c → PWp ar Δ J ρ Q X c' := by
  dsimp only [insertResetReuseWithAt]
  let rcMode := codeHasRcOps c
  let already0 := borrowed ++ codeCollectResets c
  have hp1 := insertResetReusePassM_spec (ar := ar) (Δ := Δ) ctors rcMode false c already0 nextId
    hmax
  let r1 := (insertResetReusePassM ctors rcMode false already0 c).run nextId
  let already1 := borrowed ++ codeCollectResets r1.1
  have hp2 := insertResetReusePassM_spec (ar := ar) (Δ := Δ) ctors rcMode true r1.1 already1 r1.2
    hp1.2.1
  exact ⟨Nat.le_trans hp1.1 hp2.1, hp2.2.1, fun hwp => hp2.2.2 (hp1.2.2 hwp)⟩

/-- `insertResetReuseWith` preserves Tier-P pure weakest precondition `PWp` unconditionally. -/
theorem insertResetReuseWith_pwp_sound {ar : PArity} {Δ : PEnv} {J : PJEnv} {ρ : PValEnv}
    {Q : PPost} {X : PXPost} (ctors : List LcCtor) (borrowed : List Nat) {c : LcCode}
    (h : PWp ar Δ J ρ Q X c) :
    PWp ar Δ J ρ Q X (insertResetReuseWith ctors borrowed c) :=
  (insertResetReuseWithAt_pwp_sound ctors borrowed c (codeMaxId c + 1) (Nat.lt_succ_self _)).2.2 h

/-- **`insertResetReuse` Tier-P Soundness**: `insertResetReuse` preserves pure value semantics
`PWp` for every `c : LcCode` with zero syntactic side conditions. -/
theorem insertResetReuse_pwp_sound {ar : PArity} {Δ : PEnv} {J : PJEnv} {ρ : PValEnv}
    {Q : PPost} {X : PXPost} {c : LcCode} (h : PWp ar Δ J ρ Q X c) :
    PWp ar Δ J ρ Q X (insertResetReuse c) :=
  insertResetReuseWith_pwp_sound (codeCollectCtors c) [] h

/-! ## 3. Module-Level & `PEval` Adequacy Soundness (`PModuleOk`, `PModuleOkIdx`, `PEval`) -/

theorem decls_sig_insertResetReuseMod (m : LcModule) :
    (insertResetReuseMod m).decls.map (fun d => (d.name, d.params)) =
      m.decls.map (fun d => (d.name, d.params)) := by
  dsimp only [insertResetReuseMod, insertResetReuseDecl]
  rw [List.map_map]
  rfl

theorem modArityOf_insertResetReuseMod (m : LcModule) :
    modArityOf (insertResetReuseMod m) = modArityOf m := by
  funext f
  dsimp only [modArityOf, insertResetReuseMod]
  generalize modCollectCtors m = ctors
  generalize m.decls = ds
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.map_cons, List.find?_cons]
    have hnm : (insertResetReuseDecl ctors d).name = d.name := rfl
    have hps : (insertResetReuseDecl ctors d).params = d.params := rfl
    rw [hnm]
    cases d.name == f
    · exact ih
    · simp [hps]

/-- Module-level Tier-P preservation (`PModuleOk`) for `insertResetReuseMod`. -/
theorem insertResetReuse_pModuleOk {Δ : PEnv} {m : LcModule} (h : PModuleOk Δ m) :
    PModuleOk Δ (insertResetReuseMod m) := by
  intro d' hd' as Q X hlen hΔ
  rw [modArityOf_insertResetReuseMod]
  dsimp only [insertResetReuseMod] at hd'
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hd'
  dsimp only [insertResetReuseDecl] at hlen hΔ ⊢
  have hwp := h d hd as Q X hlen hΔ
  have hseed : codeMaxId d.body < declMaxId d + 1 := Nat.lt_succ_of_le (Nat.le_max_right _ _)
  exact (insertResetReuseWithAt_pwp_sound (modCollectCtors m) _ d.body _ hseed).2.2 hwp

/-- Measure-indexed module-level Tier-P preservation (`PModuleOkIdx`) for `insertResetReuseMod`. -/
theorem insertResetReuse_pModuleOkIdx {Δ : Nat → PEnv} {m : LcModule} (h : PModuleOkIdx Δ m) :
    PModuleOkIdx Δ (insertResetReuseMod m) := by
  refine ⟨h.1, fun k d' hd' as Q X hlen hΔ => ?_⟩
  rw [modArityOf_insertResetReuseMod]
  dsimp only [insertResetReuseMod] at hd'
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hd'
  dsimp only [insertResetReuseDecl] at hlen hΔ ⊢
  have hwp := h.2 k d hd as Q X hlen hΔ
  have hseed : codeMaxId d.body < declMaxId d + 1 := Nat.lt_succ_of_le (Nat.le_max_right _ _)
  exact (insertResetReuseWithAt_pwp_sound (modCollectCtors m) _ d.body _ hseed).2.2 hwp

/-- Forward `PEval` termination & postcondition preservation for `insertResetReuseMod`:
every terminating `PEval` execution on an `.isShared`-free module `m` with distinct declaration
names terminates on `insertResetReuseMod m` satisfying the same `OutcomeOk Q X`. -/
theorem insertResetReuse_peval_sound {m : LcModule} {shared : Bool}
    (hno : noIsSharedMod m = true)
    (hnd : (m.decls.map (·.name)).Nodup)
    {fuel : Nat} {fn : String} {args : List PVal} {Q : PPost} {X : PXPost} {out : POutcome}
    (hev : PEval fuel m fn args shared = some out) (hok : OutcomeOk Q X out) :
    ∃ fuel' out',
      PEval fuel' (insertResetReuseMod m) fn args shared = some out' ∧ OutcomeOk Q X out' :=
  PModuleOkIdx_peval_sound hno hnd (decls_sig_insertResetReuseMod m)
    insertResetReuse_pModuleOkIdx hev hok

/-- Exact `PEval` outcome preservation for `insertResetReuseMod`: every terminating evaluation
`PEval fuel m fn args shared = some out` evaluates to the exact same `some out` on
`insertResetReuseMod m`. -/
theorem insertResetReuse_peval_eq {m : LcModule} {shared : Bool}
    (hno : noIsSharedMod m = true)
    (hnd : (m.decls.map (·.name)).Nodup)
    {fuel : Nat} {fn : String} {args : List PVal} {out : POutcome}
    (hev : PEval fuel m fn args shared = some out) :
    ∃ fuel', PEval fuel' (insertResetReuseMod m) fn args shared = some out :=
  PModuleOkIdx_peval_eq hno hnd (decls_sig_insertResetReuseMod m)
    insertResetReuse_pModuleOkIdx hev

/-- Contract-based `PEval` execution soundness of `insertResetReuseMod` against any `PModuleOk`. -/
theorem insertResetReuse_peval_contract_sound {m : LcModule} {Δ : PEnv} (hm : PModuleOk Δ m)
    {fuel : Nat} {fn : String} {args : List PVal} {Q : PPost} {X : PXPost}
    {shared : Bool} {out : POutcome}
    (hspec : Δ fn args Q X)
    (hev : PEval fuel (insertResetReuseMod m) fn args shared = some out) :
    OutcomeOk Q X out :=
  PWp_sound_PEval (insertResetReuse_pModuleOk hm) hspec hev

/-- Measure-indexed contract-based `PEval` soundness for `insertResetReuseMod`. -/
theorem insertResetReuse_peval_idx_sound {m : LcModule} {Δ : Nat → PEnv}
    (hm : PModuleOkIdx Δ m)
    (depth : Nat) {fuel : Nat} {fn : String} {args : List PVal} {Q : PPost} {X : PXPost}
    {shared : Bool} {out : POutcome}
    (hspec : Δ depth fn args Q X)
    (hev : PEval fuel (insertResetReuseMod m) fn args shared = some out) :
    OutcomeOk Q X out :=
  PWp_sound_PEval_idx (insertResetReuse_pModuleOkIdx hm) depth hspec hev

/-! ## 4. `noIsSharedCode` Preservation Across `insertResetReuse` -/

private theorem finalizeReuseAlts_noIsShared (rcMode : Bool) (tok : Nat) :
    ∀ (alts : List (LcPat × LcCode × Bool)),
      (∀ p ∈ alts, noIsSharedCode p.2.1 = true) →
      noIsSharedAlts (finalizeReuseAlts rcMode tok alts) = true
  | [], _ => rfl
  | (pat, b, ch) :: rest, hall => by
    have hb := hall (pat, b, ch) List.mem_cons_self
    have hr := finalizeReuseAlts_noIsShared rcMode tok rest
      (fun p hp => hall p (List.mem_cons_of_mem _ hp))
    simp only [finalizeReuseAlts, noIsSharedAlts]
    cases ch || !rcMode <;> simp [noIsSharedCode, hb, hr]

mutual
private theorem substReuse_noIsShared (rcMode : Bool) (tok : Nat) (ci : LcCtor) (relaxed : Bool) :
    ∀ (c : LcCode), noIsSharedCode c = true →
      noIsSharedCode (substReuse rcMode tok ci relaxed c).1 = true
  | .let_ z ty v k, h => by
    simp only [noIsSharedCode, Bool.and_eq_true] at h
    cases v with
    | ctor ci' ys =>
      simp only [substReuse]
      split
      · simp [noIsSharedCode, noIsSharedVal, h.2]
      · simp [noIsSharedCode, noIsSharedVal, substReuse_noIsShared rcMode tok ci relaxed k h.2]
    | lit _ | erased | ap _ _ | oproj _ _ | uproj _ _ | sproj _ _ _
    | fap _ _ | pap _ _ | reset _ _ | reuse _ _ _ _ | box _ _ | unbox _ | isShared _ =>
      simp only [substReuse]
      split
      · simp [noIsSharedCode, h.1, h.2]
      · simp [noIsSharedCode, h.1, substReuse_noIsShared rcMode tok ci relaxed k h.2]
  | .inc _ _ _ k, h | .dec _ _ _ k, h => by
    simp only [substReuse, noIsSharedCode] at h ⊢
    exact substReuse_noIsShared rcMode tok ci relaxed k h
  | .uset _ _ _ k, h | .sset _ _ _ _ _ k, h => by
    simp only [noIsSharedCode] at h
    simp only [substReuse]
    split
    · exact h
    · exact substReuse_noIsShared rcMode tok ci relaxed k h
  | .cases _ alts, h => by
    simp only [noIsSharedCode] at h
    simp only [substReuse]
    split
    · exact finalizeReuseAlts_noIsShared rcMode tok _
        (substReuseAlts_noIsShared rcMode tok ci relaxed alts h)
    · exact h
  | .jp _ _ _ _, h | .jmp _ _, h | .ret _, h | .unreach, h
  | .oset _ _ _ _, h | .setTag _ _ _, h | .del _ _, h => by
    simp only [substReuse]; exact h

private theorem substReuseAlts_noIsShared (rcMode : Bool) (tok : Nat) (ci : LcCtor)
    (relaxed : Bool) :
    ∀ (alts : List (LcPat × LcCode)), noIsSharedAlts alts = true →
      ∀ p ∈ (substReuseAlts rcMode tok ci relaxed alts).1, noIsSharedCode p.2.1 = true
  | [], _, _, hp => by simp only [substReuseAlts] at hp; nomatch hp
  | (_, b) :: rest, h, p, hp => by
    simp only [noIsSharedAlts, Bool.and_eq_true] at h
    simp only [substReuseAlts] at hp
    rcases List.mem_cons.mp hp with rfl | hmem
    · exact substReuse_noIsShared rcMode tok ci relaxed b h.1
    · exact substReuseAlts_noIsShared rcMode tok ci relaxed rest h.2 p hmem
end

private theorem tryInsertPreRc_noIsShared (x : Nat) (ci : LcCtor) (relaxed : Bool)
    (c : LcCode) (n : Nat) (h : noIsSharedCode c = true) :
    noIsSharedCode ((tryInsertPreRc x ci relaxed c).run n).1 = true := by
  unfold tryInsertPreRc
  rw [passM_bind_run, freshId_run]
  dsimp only
  by_cases hch : (substReuse false n ci relaxed c).2 = true
  · simp only [hch, ↓reduceIte, passM_pure_run, noIsSharedCode, noIsSharedVal, Bool.true_and]
    exact substReuse_noIsShared false n ci relaxed c h
  · have hchF := Bool.eq_false_iff.mpr hch
    simp only [hchF, Bool.false_eq_true, ↓reduceIte, passM_pure_run]
    exact h

mutual
private theorem insertAtDeathRc_noIsShared (x : Nat) (ci : LcCtor) (relaxed : Bool) :
    ∀ (c : LcCode) (n : Nat), noIsSharedCode c = true →
      noIsSharedCode ((insertAtDeathRc x ci relaxed c).run n).1 = true
  | .dec y m chk k, n, h => by
    simp only [noIsSharedCode] at h
    rw [insertAtDeathRc.eq_1]
    by_cases hyx : (y == x) = true
    · simp only [hyx, ↓reduceIte]
      by_cases hc : (m == 1 && !codeUsesVar x k) = true
      · simp only [hc, ↓reduceIte, passM_bind_run, freshId_run]
        by_cases hch : (substReuse true n ci relaxed k).2 = true
        · simp only [hch, ↓reduceIte, passM_pure_run, noIsSharedCode, noIsSharedVal, Bool.true_and]
          exact substReuse_noIsShared true n ci relaxed k h
        · have hchF := Bool.eq_false_iff.mpr hch
          simp only [hchF, Bool.false_eq_true, ↓reduceIte, passM_pure_run, noIsSharedCode]
          exact h
      · simp only [hc, Bool.false_eq_true, ↓reduceIte, passM_pure_run, noIsSharedCode]
        exact h
    · simp only [hyx, Bool.false_eq_true, ↓reduceIte, passM_bind_run, passM_pure_run,
        noIsSharedCode]
      exact insertAtDeathRc_noIsShared x ci relaxed k n h
  | .let_ z ty v k, n, h => by
    simp only [noIsSharedCode, Bool.and_eq_true] at h
    rw [insertAtDeathRc.eq_2]
    by_cases hst : (z == x || valIsCtorUsing x v || valIsOwnedUse x v) = true
    · simp only [hst, ↓reduceIte, passM_pure_run, noIsSharedCode, Bool.and_eq_true]
      exact h
    · simp only [hst, Bool.false_eq_true, ↓reduceIte, passM_bind_run, passM_pure_run,
        noIsSharedCode, Bool.and_eq_true]
      exact ⟨h.1, insertAtDeathRc_noIsShared x ci relaxed k n h.2⟩
  | .inc y m chk k, n, h => by
    simp only [noIsSharedCode] at h
    rw [insertAtDeathRc.eq_3]
    by_cases hyx : (y == x) = true
    · simp only [hyx, ↓reduceIte, passM_pure_run, noIsSharedCode]; exact h
    · simp only [hyx, Bool.false_eq_true, ↓reduceIte, passM_bind_run, passM_pure_run,
        noIsSharedCode]
      exact insertAtDeathRc_noIsShared x ci relaxed k n h
  | .cases discr alts, n, h => by
    simp only [noIsSharedCode] at h
    rw [insertAtDeathRc.eq_4]
    by_cases hu : codeUsesVar x (.cases discr alts) = true
    · simp only [hu, ↓reduceIte]
      by_cases hdx : (discr == x) = true
      · simp only [hdx, ↓reduceIte, passM_pure_run, noIsSharedCode]; exact h
      · simp only [hdx, Bool.false_eq_true, ↓reduceIte, passM_bind_run, passM_pure_run,
          noIsSharedCode]
        exact insertAtDeathRcAlts_noIsShared x ci relaxed alts n h
    · simp only [hu, Bool.false_eq_true, ↓reduceIte, passM_pure_run, noIsSharedCode]; exact h
  | .jp _ _ _ _, _, h | .jmp _ _, _, h | .ret _, _, h | .unreach, _, h
  | .oset _ _ _ _, _, h | .uset _ _ _ _, _, h | .sset _ _ _ _ _ _, _, h
  | .setTag _ _ _, _, h | .del _ _, _, h => by
    simp only [insertAtDeathRc, passM_pure_run]; exact h

private theorem insertAtDeathRcAlts_noIsShared (x : Nat) (ci : LcCtor) (relaxed : Bool) :
    ∀ (alts : List (LcPat × LcCode)) (n : Nat), noIsSharedAlts alts = true →
      noIsSharedAlts ((insertAtDeathRcAlts x ci relaxed alts).run n).1 = true
  | [], _, _ => by rw [insertAtDeathRcAlts.eq_1, passM_pure_run]; rfl
  | (_, b) :: rest, n, h => by
    simp only [noIsSharedAlts, Bool.and_eq_true] at h
    rw [insertAtDeathRcAlts.eq_2, passM_bind_run, passM_bind_run, passM_pure_run]
    simp only [noIsSharedAlts, Bool.and_eq_true]
    exact ⟨insertAtDeathRc_noIsShared x ci relaxed b n h.1,
      insertAtDeathRcAlts_noIsShared x ci relaxed rest _ h.2⟩
end

mutual
private theorem insertAtDeathPreRcGo_noIsShared (x : Nat) (ci : LcCtor) (relaxed : Bool) :
    ∀ (c : LcCode) (n : Nat), noIsSharedCode c = true →
      noIsSharedCode ((insertAtDeathPreRcGo x ci relaxed c).run n).1.1 = true
  | .cases discr alts, n, h => by
    simp only [noIsSharedCode] at h
    rw [insertAtDeathPreRcGo.eq_1]
    by_cases hu : codeUsesVar x (.cases discr alts) = true
    · simp only [hu, ↓reduceIte]
      by_cases hdx : (discr == x) = true
      · simp only [hdx, ↓reduceIte, passM_pure_run, noIsSharedCode]; exact h
      · simp only [hdx, Bool.false_eq_true, ↓reduceIte, passM_bind_run, passM_pure_run,
          noIsSharedCode]
        exact insertAtDeathPreRcAlts_noIsShared x ci relaxed alts n h
    · simp only [hu, Bool.false_eq_true, ↓reduceIte, passM_pure_run, noIsSharedCode]; exact h
  | .jp j ps body k, n, h => by
    simp only [noIsSharedCode, Bool.and_eq_true] at h
    rw [insertAtDeathPreRcGo.eq_2]
    by_cases hsh : ps.any (·.id == x) = true
    · simp only [hsh, ↓reduceIte, passM_bind_run, passM_pure_run, noIsSharedCode, Bool.and_eq_true]
      exact ⟨h.1, insertAtDeathPreRcGo_noIsShared x ci relaxed k n h.2⟩
    · have hshF := Bool.eq_false_iff.mpr hsh
      simp only [hshF, Bool.false_eq_true, ↓reduceIte, passM_bind_run, passM_pure_run,
        noIsSharedCode, Bool.and_eq_true]
      exact ⟨insertAtDeathPreRcGo_noIsShared x ci relaxed body _ h.1,
        insertAtDeathPreRcGo_noIsShared x ci relaxed k n h.2⟩
  | .let_ z ty v k, n, h => by
    simp only [noIsSharedCode, Bool.and_eq_true] at h
    rw [insertAtDeathPreRcGo.eq_3]
    by_cases hct : valIsCtorUsing x v = true
    · simp only [hct, ↓reduceIte, passM_pure_run, noIsSharedCode, Bool.and_eq_true]; exact h
    · simp only [hct, Bool.false_eq_true, ↓reduceIte]
      by_cases hzx : (z == x) = true
      · simp only [hzx, ↓reduceIte, passM_pure_run, noIsSharedCode, Bool.and_eq_true]; exact h
      · simp only [hzx, Bool.false_eq_true, ↓reduceIte, passM_bind_run]
        have ihK := insertAtDeathPreRcGo_noIsShared x ci relaxed k n h.2
        let rk := (insertAtDeathPreRcGo x ci relaxed k).run n
        by_cases hfnd : rk.1.2 = true
        · simp only [show ((insertAtDeathPreRcGo x ci relaxed k).run n) = rk from rfl,
            hfnd, ↓reduceIte, passM_pure_run, noIsSharedCode, Bool.and_eq_true]
          exact ⟨h.1, ihK⟩
        · have hfndF := Bool.eq_false_iff.mpr hfnd
          simp only [show ((insertAtDeathPreRcGo x ci relaxed k).run n) = rk from rfl,
            hfndF, Bool.false_eq_true, ↓reduceIte]
          by_cases hown : valIsOwnedUse x v = true
          · simp only [hown, ↓reduceIte, passM_pure_run, noIsSharedCode, Bool.and_eq_true]
            exact ⟨h.1, ihK⟩
          · simp only [hown, Bool.false_eq_true, ↓reduceIte]
            by_cases hvu : valUsesVar x v = true
            · simp only [hvu, ↓reduceIte, passM_bind_run, passM_pure_run, noIsSharedCode,
                Bool.and_eq_true]
              exact ⟨h.1, tryInsertPreRc_noIsShared x ci relaxed rk.1.1 rk.2 ihK⟩
            · simp only [hvu, Bool.false_eq_true, ↓reduceIte, passM_pure_run, noIsSharedCode,
                Bool.and_eq_true]
              exact ⟨h.1, ihK⟩
  | .uset z i y k, n, h => by
    simp only [noIsSharedCode] at h
    rw [insertAtDeathPreRcGo.eq_4]
    by_cases hzx : (z == x) = true
    · simp only [hzx, ↓reduceIte, passM_pure_run, noIsSharedCode]; exact h
    · simp only [hzx, Bool.false_eq_true, ↓reduceIte, passM_bind_run]
      have ihK := insertAtDeathPreRcGo_noIsShared x ci relaxed k n h
      let rk := (insertAtDeathPreRcGo x ci relaxed k).run n
      by_cases hfnd : rk.1.2 = true
      · simp only [show ((insertAtDeathPreRcGo x ci relaxed k).run n) = rk from rfl,
          hfnd, ↓reduceIte, passM_pure_run, noIsSharedCode]
        exact ihK
      · have hfndF := Bool.eq_false_iff.mpr hfnd
        simp only [show ((insertAtDeathPreRcGo x ci relaxed k).run n) = rk from rfl,
          hfndF, Bool.false_eq_true, ↓reduceIte]
        by_cases hyx : (y == x) = true
        · simp only [hyx, ↓reduceIte, passM_bind_run, passM_pure_run, noIsSharedCode]
          exact tryInsertPreRc_noIsShared x ci relaxed rk.1.1 rk.2 ihK
        · simp only [hyx, Bool.false_eq_true, ↓reduceIte, passM_pure_run, noIsSharedCode]
          exact ihK
  | .sset z m off y ty k, n, h => by
    simp only [noIsSharedCode] at h
    rw [insertAtDeathPreRcGo.eq_5]
    by_cases hzx : (z == x) = true
    · simp only [hzx, ↓reduceIte, passM_pure_run, noIsSharedCode]; exact h
    · simp only [hzx, Bool.false_eq_true, ↓reduceIte, passM_bind_run]
      have ihK := insertAtDeathPreRcGo_noIsShared x ci relaxed k n h
      let rk := (insertAtDeathPreRcGo x ci relaxed k).run n
      by_cases hfnd : rk.1.2 = true
      · simp only [show ((insertAtDeathPreRcGo x ci relaxed k).run n) = rk from rfl,
          hfnd, ↓reduceIte, passM_pure_run, noIsSharedCode]
        exact ihK
      · have hfndF := Bool.eq_false_iff.mpr hfnd
        simp only [show ((insertAtDeathPreRcGo x ci relaxed k).run n) = rk from rfl,
          hfndF, Bool.false_eq_true, ↓reduceIte]
        by_cases hyx : (y == x) = true
        · simp only [hyx, ↓reduceIte, passM_bind_run, passM_pure_run, noIsSharedCode]
          exact tryInsertPreRc_noIsShared x ci relaxed rk.1.1 rk.2 ihK
        · simp only [hyx, Bool.false_eq_true, ↓reduceIte, passM_pure_run, noIsSharedCode]
          exact ihK
  | .jmp _ _, _, h | .ret _, _, h | .unreach, _, h
  | .oset _ _ _ _, _, h | .setTag _ _ _, _, h
  | .inc _ _ _ _, _, h | .dec _ _ _ _, _, h | .del _ _, _, h => by
    simp only [insertAtDeathPreRcGo, passM_pure_run]; exact h

private theorem insertAtDeathPreRcAlts_noIsShared (x : Nat) (ci : LcCtor) (relaxed : Bool) :
    ∀ (alts : List (LcPat × LcCode)) (n : Nat), noIsSharedAlts alts = true →
      noIsSharedAlts ((insertAtDeathPreRcAlts x ci relaxed alts).run n).1 = true
  | [], _, _ => by rw [insertAtDeathPreRcAlts.eq_1, passM_pure_run]; rfl
  | (pat, b) :: rest, n, h => by
    simp only [noIsSharedAlts, Bool.and_eq_true] at h
    have ihB0 := insertAtDeathPreRcGo_noIsShared x ci relaxed b n h.1
    let rb0 := (insertAtDeathPreRcGo x ci relaxed b).run n
    let stepB : PassM LcCode :=
      if rb0.1.2 then pure rb0.1.1 else tryInsertPreRc x ci relaxed rb0.1.1
    have ihB : noIsSharedCode (stepB.run rb0.2).1 = true := by
      dsimp only [stepB]
      by_cases hfl : rb0.1.2 = true
      · simp only [hfl, ↓reduceIte, passM_pure_run]; exact ihB0
      · have hflF := Bool.eq_false_iff.mpr hfl
        simp only [hflF, Bool.false_eq_true, ↓reduceIte]
        exact tryInsertPreRc_noIsShared x ci relaxed rb0.1.1 rb0.2 ihB0
    let rb := stepB.run rb0.2
    have hrunEq : (insertAtDeathPreRcAlts x ci relaxed ((pat, b) :: rest)).run n =
        let r := (insertAtDeathPreRcAlts x ci relaxed rest).run rb.2
        ((pat, rb.1) :: r.1, r.2) := by
      rw [insertAtDeathPreRcAlts.eq_2, passM_bind_run]
      dsimp only [rb, stepB, rb0]
      cases ((insertAtDeathPreRcGo x ci relaxed b).run n).1.2 <;> rfl
    rw [hrunEq]
    simp only [noIsSharedAlts, Bool.and_eq_true]
    exact ⟨ihB, insertAtDeathPreRcAlts_noIsShared x ci relaxed rest rb.2 h.2⟩
end

private theorem insertAtDeathPreRc_noIsShared (x : Nat) (ci : LcCtor) (relaxed : Bool)
    (c : LcCode) (n : Nat) (h : noIsSharedCode c = true) :
    noIsSharedCode ((insertAtDeathPreRc x ci relaxed c).run n).1 = true := by
  unfold insertAtDeathPreRc
  rw [passM_bind_run]
  have ih0 := insertAtDeathPreRcGo_noIsShared x ci relaxed c n h
  let r0 := (insertAtDeathPreRcGo x ci relaxed c).run n
  by_cases hfl : r0.1.2 = true
  · simp only [show ((insertAtDeathPreRcGo x ci relaxed c).run n) = r0 from rfl,
      hfl, ↓reduceIte, passM_pure_run]
    exact ih0
  · have hflF := Bool.eq_false_iff.mpr hfl
    simp only [show ((insertAtDeathPreRcGo x ci relaxed c).run n) = r0 from rfl,
      hflF, Bool.false_eq_true, ↓reduceIte]
    exact tryInsertPreRc_noIsShared x ci relaxed r0.1.1 r0.2 ih0

mutual
private theorem insertResetReusePassM_noIsShared
    (ctors : List LcCtor) (rcMode relaxed : Bool) :
    ∀ (c : LcCode) (already : List Nat) (n : Nat), noIsSharedCode c = true →
      noIsSharedCode ((insertResetReusePassM ctors rcMode relaxed already c).run n).1 = true
  | .cases x alts, already, n, h => by
    simp only [noIsSharedCode] at h
    rw [insertResetReusePassM.eq_1, passM_bind_run, passM_pure_run]
    exact insertResetReuseAltsM_noIsShared ctors rcMode relaxed _ _ x alts n h
  | .jp _ _ body k, already, n, h => by
    simp only [noIsSharedCode, Bool.and_eq_true] at h
    rw [insertResetReusePassM.eq_2, passM_bind_run, passM_bind_run, passM_pure_run]
    simp only [noIsSharedCode, Bool.and_eq_true]
    exact ⟨insertResetReusePassM_noIsShared ctors rcMode relaxed body _ n h.1,
      insertResetReusePassM_noIsShared ctors rcMode relaxed k _ _ h.2⟩
  | .let_ _ _ _ k, already, n, h => by
    simp only [noIsSharedCode, Bool.and_eq_true] at h
    rw [insertResetReusePassM.eq_3, passM_bind_run, passM_pure_run]
    simp only [noIsSharedCode, Bool.and_eq_true]
    exact ⟨h.1, insertResetReusePassM_noIsShared ctors rcMode relaxed k already n h.2⟩
  | .oset _ _ _ k, already, n, h => by
    rw [insertResetReusePassM.eq_4, passM_bind_run, passM_pure_run]
    exact insertResetReusePassM_noIsShared ctors rcMode relaxed k already n h
  | .uset _ _ _ k, already, n, h => by
    rw [insertResetReusePassM.eq_5, passM_bind_run, passM_pure_run]
    exact insertResetReusePassM_noIsShared ctors rcMode relaxed k already n h
  | .sset _ _ _ _ _ k, already, n, h => by
    rw [insertResetReusePassM.eq_6, passM_bind_run, passM_pure_run]
    exact insertResetReusePassM_noIsShared ctors rcMode relaxed k already n h
  | .setTag _ _ k, already, n, h => by
    rw [insertResetReusePassM.eq_7, passM_bind_run, passM_pure_run]
    exact insertResetReusePassM_noIsShared ctors rcMode relaxed k already n h
  | .inc _ _ _ k, already, n, h => by
    rw [insertResetReusePassM.eq_8, passM_bind_run, passM_pure_run]
    exact insertResetReusePassM_noIsShared ctors rcMode relaxed k already n h
  | .dec _ _ _ k, already, n, h => by
    rw [insertResetReusePassM.eq_9, passM_bind_run, passM_pure_run]
    exact insertResetReusePassM_noIsShared ctors rcMode relaxed k already n h
  | .del _ k, already, n, h => by
    rw [insertResetReusePassM.eq_10, passM_bind_run, passM_pure_run]
    exact insertResetReusePassM_noIsShared ctors rcMode relaxed k already n h
  | .jmp _ _, _, _, h | .ret _, _, _, h | .unreach, _, _, h => by
    simp only [insertResetReusePassM, passM_pure_run]; exact h

private theorem insertResetReuseAltsM_noIsShared
    (ctors : List LcCtor) (rcMode relaxed : Bool) (already : List Nat) (skip : Bool) (x : Nat) :
    ∀ (alts : List (LcPat × LcCode)) (n : Nat), noIsSharedAlts alts = true →
      noIsSharedAlts ((insertResetReuseAltsM ctors rcMode relaxed already skip x alts).run n).1 =
        true
  | [], _, _ => by rw [insertResetReuseAltsM.eq_1, passM_pure_run]; rfl
  | (pat, b) :: rest, n, h => by
    simp only [noIsSharedAlts, Bool.and_eq_true] at h
    have ih1 := insertResetReusePassM_noIsShared ctors rcMode relaxed b already n h.1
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
    have ih2 : noIsSharedCode (step2.run r1.2).1 = true := by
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
                exact insertAtDeathRc_noIsShared x ci relaxed r1.1 r1.2 ih1
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                exact insertAtDeathPreRc_noIsShared x ci relaxed r1.1 r1.2 ih1
    let r2 := step2.run r1.2
    have hrunEq : (insertResetReuseAltsM ctors rcMode relaxed already skip x
          ((pat, b) :: rest)).run n =
        let r := (insertResetReuseAltsM ctors rcMode relaxed already skip x rest).run r2.2
        ((pat, r2.1) :: r.1, r.2) := by
      rw [insertResetReuseAltsM.eq_2, passM_bind_run]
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
    simp only [noIsSharedAlts, Bool.and_eq_true]
    exact ⟨ih2,
      insertResetReuseAltsM_noIsShared ctors rcMode relaxed already skip x rest r2.2 h.2⟩
end

/-- `insertResetReuseWithAt` preserves `noIsSharedCode`. -/
theorem insertResetReuseWithAt_noIsShared (ctors : List LcCtor) (borrowed : List Nat)
    {c : LcCode} (nextId : Nat) (h : noIsSharedCode c = true) :
    noIsSharedCode (insertResetReuseWithAt ctors borrowed c nextId).1 = true := by
  dsimp only [insertResetReuseWithAt]
  let rcMode := codeHasRcOps c
  let r1 :=
    (insertResetReusePassM ctors rcMode false (borrowed ++ codeCollectResets c) c).run nextId
  have h1 : noIsSharedCode r1.1 = true :=
    insertResetReusePassM_noIsShared ctors rcMode false c (borrowed ++ codeCollectResets c) nextId h
  exact insertResetReusePassM_noIsShared ctors rcMode true r1.1
    (borrowed ++ codeCollectResets r1.1) r1.2 h1

/-- `insertResetReuse` preserves `noIsSharedCode`. -/
theorem insertResetReuse_noIsShared {c : LcCode} (h : noIsSharedCode c = true) :
    noIsSharedCode (insertResetReuse c) = true :=
  insertResetReuseWithAt_noIsShared (codeCollectCtors c) [] (codeMaxId c + 1) h

/-- `insertResetReuseMod` preserves `noIsSharedMod`. -/
theorem insertResetReuseMod_noIsShared {m : LcModule} (h : noIsSharedMod m = true) :
    noIsSharedMod (insertResetReuseMod m) = true := by
  dsimp only [noIsSharedMod, insertResetReuseMod] at h ⊢
  rw [List.all_map]
  refine List.all_eq_true.mpr fun d hd => ?_
  exact insertResetReuseWithAt_noIsShared (modCollectCtors m) _ _
    ((List.all_eq_true.mp h) d hd)

end LeanQbe.T.LeanLCNF.Passes.ResetReuse

end
