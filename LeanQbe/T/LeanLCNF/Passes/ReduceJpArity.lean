module

public import LeanQbe.T.LeanLCNF.Passes.ElimDead

/-!
# Verified Join-Point Arity Reduction & Simplification (`ReduceJpArity`)

Bottom-up join-point optimization pass over impure `LeanLCNF` (`LcCode`) combining:
1. **Unused join-point elimination**: drops `.jp j ps b k` when `j` is not jumped to in `k`.
2. **Dead join-point parameter elimination**: computes the parameter-usage mask of `b`, shrinks
   `ps` to `filterByMask keep ps`, and rewrites every non-shadowed `.jmp j as` in `b` and `k`
   to `.jmp j (filterByMask keep as)` (preserving recursive join points!).
3. **Trivial-jump simplification**:
   - Trivial return join points (`b = .ret a`) -> inlines `.ret (substParamArg ps as a)`.
   - Trivial forwarding join points (`b = .jmp j' targetArgs`, `j' ≠ j`) -> forwards directly to
     `.jmp j' (targetArgs.map (substParamArg ps as))`.
   - Trivial unreachable join points (`b = .unreach`) -> inlines `.unreach`.
4. **Single-use non-recursive join-point inlining**: when `j` is non-recursive and jumped to
   exactly once in `k` without variable or join-point capture, inlines `substCode (ps ↦ as) b`
   directly at the unique jump site and removes the `.jp` wrapper.

Proved unconditionally sound against `LeanQbe.T.LeanLCNF.Sem.PWp` (`reduceJpArity_sound`,
`<= std3`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.LeanLCNF.Passes

open LeanQbe.T
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Sem

/-! ## 1. Dead Join-Point Parameter Elimination -/

/-- Filter a list by a parallel boolean mask. -/
@[expose] def filterByMask {α : Type} : List Bool → List α → List α
  | b :: bs, x :: xs => if b then x :: filterByMask bs xs else filterByMask bs xs
  | _, _ => []

theorem filterByMask_length_eq {α β : Type} :
    ∀ {keep : List Bool} {xs : List α} {ys : List β},
      keep.length = xs.length → keep.length = ys.length →
      (filterByMask keep xs).length = (filterByMask keep ys).length
  | [], [], [], _, _ => rfl
  | b :: bs, x :: xs, y :: ys, h1, h2 => by
    simp only [List.length_cons, Nat.succ.injEq] at h1 h2
    dsimp only [filterByMask]
    cases b <;> simp [filterByMask_length_eq h1 h2]
  | [], _ :: _, _, h1, _ => by simp at h1
  | _ :: _, [], _, h1, _ => by simp at h1
  | [], [], _ :: _, _, h2 => by simp at h2
  | _ :: _, _ :: _, [], _, h2 => by simp at h2

theorem evalArgs_length_eq {ρ : PValEnv} :
    ∀ {as : List LcArg} {vs : List PVal},
      ρ.evalArgs as = some vs → vs.length = as.length
  | [], _, h => by cases h; rfl
  | a :: as, vs, h => by
    dsimp only [PValEnv.evalArgs] at h
    cases ha : ρ.evalArg a <;> cases has : ρ.evalArgs as <;> simp [ha, has] at h
    subst h; simp [evalArgs_length_eq has]

theorem evalArgs_filterByMask {ρ : PValEnv} :
    ∀ {keep : List Bool} {as : List LcArg} {vs : List PVal},
      keep.length = as.length → ρ.evalArgs as = some vs →
      ρ.evalArgs (filterByMask keep as) = some (filterByMask keep vs)
  | [], [], vs, _, hev => by cases hev; rfl
  | b :: bs, a :: as, vs, hlen, hev => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    dsimp only [PValEnv.evalArgs] at hev
    cases ha : ρ.evalArg a with
    | none => simp [ha] at hev
    | some v =>
      cases has : ρ.evalArgs as with
      | none => simp [ha, has] at hev
      | some vs' =>
        simp only [ha, has, Option.some.injEq] at hev; subst hev
        dsimp only [filterByMask]
        cases b
        · exact evalArgs_filterByMask hlen has
        · simp [PValEnv.evalArgs, ha, evalArgs_filterByMask hlen has]
  | [], _ :: _, _, hlen, _ => by simp at hlen
  | _ :: _, [], _, hlen, _ => by simp at hlen

theorem argsUseVar_filterByMask {y : Nat} :
    ∀ {keep : List Bool} {as : List LcArg},
      argsUseVar y (filterByMask keep as) = true → argsUseVar y as = true
  | [], _, h => by simp [filterByMask, argsUseVar] at h
  | _ :: _, [], h => by simp [filterByMask, argsUseVar] at h
  | b :: bs, a :: as, h => by
    dsimp only [filterByMask] at h
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      simp [argsUseVar, argsUseVar_filterByMask h]
    · simp only [↓reduceIte, argsUseVar, Bool.or_eq_true] at h
      rcases h with ha | has
      · simp [argsUseVar, ha]
      · simp [argsUseVar, argsUseVar_filterByMask has]

theorem bindAll_filterByMask_agree (body : LcCode) :
    ∀ {ps : List LcParam} {as : List PVal} {ρ₁ ρ₂ : PValEnv} {y : Nat},
      as.length = ps.length → codeUsesVar y body = true → ρ₁ y = ρ₂ y →
      ρ₁.bindAll ps as y =
        ρ₂.bindAll (filterByMask (ps.map fun p => codeUsesVar p.id body) ps)
          (filterByMask (ps.map fun p => codeUsesVar p.id body) as) y
  | [], [], _, _, _, _, _, heq => heq
  | p :: ps, v :: vs, ρ₁, ρ₂, y, hlen, hy, heq => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    simp only [List.map_cons, filterByMask]
    cases hp : codeUsesVar p.id body with
    | true =>
      simp only [↓reduceIte, PValEnv.bindAll]
      refine bindAll_filterByMask_agree body hlen hy ?_
      dsimp only [PValEnv.set]
      by_cases hyx : y = p.id <;> simp [hyx, heq]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, PValEnv.bindAll]
      have hne : y ≠ p.id := fun h0 => by rw [h0, hp] at hy; cases hy
      refine bindAll_filterByMask_agree body hlen hy ?_
      simp [PValEnv.set, hne, heq]

mutual
/-- Rewrite every non-shadowed `.jmp j as` (of arity `keep.length`) to filter `as` by `keep`. -/
@[expose] def rewriteJmpArgs (j : Nat) (keep : List Bool) : LcCode → LcCode
  | .let_ x ty v k => .let_ x ty v (rewriteJmpArgs j keep k)
  | .jp j' ps b k =>
    if j' == j then .jp j' ps b k
    else .jp j' ps (rewriteJmpArgs j keep b) (rewriteJmpArgs j keep k)
  | .jmp j' as =>
    if j' == j && as.length == keep.length then .jmp j' (filterByMask keep as)
    else .jmp j' as
  | .cases x alts => .cases x (rewriteJmpArgsAlts j keep alts)
  | .ret a => .ret a
  | .unreach => .unreach
  | .oset x i y k => .oset x i y (rewriteJmpArgs j keep k)
  | .uset x i y k => .uset x i y (rewriteJmpArgs j keep k)
  | .sset x n off y ty k => .sset x n off y ty (rewriteJmpArgs j keep k)
  | .setTag x cidx k => .setTag x cidx (rewriteJmpArgs j keep k)
  | .inc x n chk k => .inc x n chk (rewriteJmpArgs j keep k)
  | .dec x n chk k => .dec x n chk (rewriteJmpArgs j keep k)
  | .del x k => .del x (rewriteJmpArgs j keep k)

/-- Apply `rewriteJmpArgs` over `cases` alternatives. -/
@[expose] def rewriteJmpArgsAlts (j : Nat) (keep : List Bool) :
    List (LcPat × LcCode) → List (LcPat × LcCode)
  | [] => []
  | (p, b) :: rest => (p, rewriteJmpArgs j keep b) :: rewriteJmpArgsAlts j keep rest
end

mutual
private theorem codeUsesVar_rewriteJmpArgs (j : Nat) (keep : List Bool) (y : Nat) :
    ∀ (c : LcCode), codeUsesVar y (rewriteJmpArgs j keep c) = true → codeUsesVar y c = true
  | .let_ x ty v k, h => by
    simp only [rewriteJmpArgs, codeUsesVar, Bool.or_eq_true, Bool.and_eq_true] at h ⊢
    rcases h with hv | ⟨hne, hk⟩
    · exact Or.inl hv
    · exact Or.inr ⟨hne, codeUsesVar_rewriteJmpArgs j keep y k hk⟩
  | .jp j' ps b k, h => by
    dsimp only [rewriteJmpArgs] at h
    by_cases hjj : (j' == j) = true
    · rw [ite_eq_left hjj] at h; exact h
    · rw [ite_eq_right hjj] at h
      simp only [codeUsesVar, Bool.or_eq_true, Bool.and_eq_true] at h ⊢
      rcases h with ⟨hnp, hb⟩ | hk
      · exact Or.inl ⟨hnp, codeUsesVar_rewriteJmpArgs j keep y b hb⟩
      · exact Or.inr (codeUsesVar_rewriteJmpArgs j keep y k hk)
  | .jmp j' as, h => by
    dsimp only [rewriteJmpArgs] at h
    by_cases hc : (j' == j && as.length == keep.length) = true
    · rw [ite_eq_left hc] at h
      exact argsUseVar_filterByMask h
    · rw [ite_eq_right hc] at h; exact h
  | .cases x alts, h => by
    simp only [rewriteJmpArgs, codeUsesVar, Bool.or_eq_true] at h ⊢
    rcases h with hx | ha
    · exact Or.inl hx
    · exact Or.inr (altsUseVar_rewriteJmpArgs j keep y alts ha)
  | .ret _, h => h
  | .unreach, h => h
  | .oset x i z k, h => by
    simp only [rewriteJmpArgs, codeUsesVar, Bool.or_eq_true] at h ⊢
    rcases h with (hx | hz) | hk
    · exact Or.inl (Or.inl hx)
    · exact Or.inl (Or.inr hz)
    · exact Or.inr (codeUsesVar_rewriteJmpArgs j keep y k hk)
  | .uset x i z k, h => by
    simp only [rewriteJmpArgs, codeUsesVar, Bool.or_eq_true] at h ⊢
    rcases h with (hx | hz) | hk
    · exact Or.inl (Or.inl hx)
    · exact Or.inl (Or.inr hz)
    · exact Or.inr (codeUsesVar_rewriteJmpArgs j keep y k hk)
  | .sset x n off z ty k, h => by
    simp only [rewriteJmpArgs, codeUsesVar, Bool.or_eq_true] at h ⊢
    rcases h with (hx | hz) | hk
    · exact Or.inl (Or.inl hx)
    · exact Or.inl (Or.inr hz)
    · exact Or.inr (codeUsesVar_rewriteJmpArgs j keep y k hk)
  | .setTag x cidx k, h => by
    simp only [rewriteJmpArgs, codeUsesVar, Bool.or_eq_true] at h ⊢
    rcases h with hx | hk
    · exact Or.inl hx
    · exact Or.inr (codeUsesVar_rewriteJmpArgs j keep y k hk)
  | .inc x n chk k, h => by
    simp only [rewriteJmpArgs, codeUsesVar, Bool.or_eq_true] at h ⊢
    rcases h with hx | hk
    · exact Or.inl hx
    · exact Or.inr (codeUsesVar_rewriteJmpArgs j keep y k hk)
  | .dec x n chk k, h => by
    simp only [rewriteJmpArgs, codeUsesVar, Bool.or_eq_true] at h ⊢
    rcases h with hx | hk
    · exact Or.inl hx
    · exact Or.inr (codeUsesVar_rewriteJmpArgs j keep y k hk)
  | .del x k, h => by
    simp only [rewriteJmpArgs, codeUsesVar, Bool.or_eq_true] at h ⊢
    rcases h with hx | hk
    · exact Or.inl hx
    · exact Or.inr (codeUsesVar_rewriteJmpArgs j keep y k hk)

private theorem altsUseVar_rewriteJmpArgs (j : Nat) (keep : List Bool) (y : Nat) :
    ∀ (alts : List (LcPat × LcCode)),
      altsUseVar y (rewriteJmpArgsAlts j keep alts) = true → altsUseVar y alts = true
  | [], h => h
  | (_, b) :: rest, h => by
    simp only [rewriteJmpArgsAlts, altsUseVar, Bool.or_eq_true] at h ⊢
    rcases h with hb | hr
    · exact Or.inl (codeUsesVar_rewriteJmpArgs j keep y b hb)
    · exact Or.inr (altsUseVar_rewriteJmpArgs j keep y rest hr)
end

mutual
private theorem rewriteJmpArgs_sound {ar : PArity} {Δ : PEnv} {Q : PPost} {X : PXPost}
    (j : Nat) (keep : List Bool) :
    ∀ (c : LcCode) {J₁ J₂ : PJEnv},
      (∀ j', j' ≠ j → J₁ j' = J₂ j') →
      (∀ vs, J₁ j vs → vs.length = keep.length ∧ J₂ j (filterByMask keep vs)) →
      ∀ (ρ : PValEnv), PWp ar Δ J₁ ρ Q X c → PWp ar Δ J₂ ρ Q X (rewriteJmpArgs j keep c)
  | .let_ x ty v k, _, _, hne, hj, ρ, hwp =>
    PVal.wp_conseq (PEnv.le_refl Δ)
      (fun r hk => rewriteJmpArgs_sound j keep k hne hj (ρ.set x r) hk) (fun _ hx => hx) hwp
  | .jp j' ps b k, J₁, J₂, hne, hj, ρ, hwp => by
    dsimp only [rewriteJmpArgs]
    by_cases hjj : (j' == j) = true
    · rw [ite_eq_left hjj]
      have heq : j' = j := beq_iff_eq.mp hjj; subst heq
      dsimp only [PWp] at hwp ⊢
      intro Jj hcl
      have hsetEq : J₁.set j' Jj = J₂.set j' Jj := by
        funext i; dsimp only [PJEnv.set]
        by_cases hi : i = j'
        · simp [hi]
        · simp [hi, hne i hi]
      rw [← hsetEq]
      exact hwp Jj fun as hlen hb => hcl as hlen (hsetEq ▸ hb)
    · rw [ite_eq_right hjj]
      have hne' : j' ≠ j := fun h0 => hjj (by simp [h0])
      dsimp only [PWp] at hwp ⊢
      intro Jj hcl
      have hneS : ∀ i, i ≠ j → (J₁.set j' Jj) i = (J₂.set j' Jj) i := by
        intro i hi; dsimp only [PJEnv.set]
        by_cases hij : i = j' <;> simp [hij, hne i hi]
      have hjS : ∀ vs, (J₁.set j' Jj) j vs →
          vs.length = keep.length ∧ (J₂.set j' Jj) j (filterByMask keep vs) := by
        intro vs h; simp only [PJEnv.set, Ne.symm hne', ↓reduceIte] at h ⊢; exact hj vs h
      refine rewriteJmpArgs_sound j keep k hneS hjS ρ (hwp Jj fun as hlen hb => ?_)
      exact hcl as hlen (rewriteJmpArgs_sound j keep b hneS hjS (ρ.bindAll ps as) hb)
  | .jmp j' as, J₁, J₂, hne, hj, ρ, hwp => by
    dsimp only [rewriteJmpArgs, PWp] at hwp ⊢
    cases has : ρ.evalArgs as with
    | none => simp [has] at hwp
    | some vs =>
      simp only [has] at hwp
      by_cases hjj : j' = j
      · subst hjj
        obtain ⟨hvlen, hJ2⟩ := hj vs hwp
        have halen : as.length = keep.length := by rw [← evalArgs_length_eq has, hvlen]
        have hcnd : (j' == j' && as.length == keep.length) = true := by
          simp [halen]
        rw [ite_eq_left hcnd]
        dsimp only [PWp]
        rw [evalArgs_filterByMask halen.symm has]
        exact hJ2
      · have hcnd : (j' == j && as.length == keep.length) = false := by
          simp [beq_false_of_ne hjj]
        rw [ite_eq_right (by simp [hcnd])]
        dsimp only [PWp]
        rw [has, ← hne j' hjj]
        exact hwp
  | .cases x alts, _, _, hne, hj, ρ, hwp => by
    dsimp only [rewriteJmpArgs, PWp] at hwp ⊢
    cases ht : (ρ x).bind PVal.tag? with
    | none => simp [ht] at hwp
    | some tag =>
      simp only [ht] at hwp ⊢
      exact rewriteJmpArgsAlts_ctor_sound j keep alts hne hj
        (rewriteJmpArgsAlts_dflt_sound j keep alts hne hj ρ) ρ hwp
  | .ret _, _, _, _, _, _, hwp => hwp
  | .unreach, _, _, _, _, _, hwp => hwp
  | .oset x i y k, _, _, hne, hj, ρ, hwp => by
    dsimp only [rewriteJmpArgs, PWp] at hwp ⊢
    cases hx : ρ x <;> cases hy : ρ.evalArg y <;> simp [hx, hy] at hwp ⊢
    rename_i xv yv
    cases hs : xv.setObj i yv with
    | none => simp [hs] at hwp
    | some xv' => simp only [hs] at hwp ⊢; exact rewriteJmpArgs_sound j keep k hne hj _ hwp
  | .uset x i y k, _, _, hne, hj, ρ, hwp => by
    dsimp only [rewriteJmpArgs, PWp] at hwp ⊢
    cases hx : ρ x <;> cases hy : ρ y <;> simp [hx, hy] at hwp ⊢
    rename_i xv yv
    cases hs : xv.setUsize i yv with
    | none => simp [hs] at hwp
    | some xv' => simp only [hs] at hwp ⊢; exact rewriteJmpArgs_sound j keep k hne hj _ hwp
  | .sset x n off y ty k, _, _, hne, hj, ρ, hwp => by
    dsimp only [rewriteJmpArgs, PWp] at hwp ⊢
    cases hx : ρ x <;> cases hy : ρ y <;> simp [hx, hy] at hwp ⊢
    rename_i xv yv
    cases hs : xv.setScalar n off ty yv with
    | none => simp [hs] at hwp
    | some xv' => simp only [hs] at hwp ⊢; exact rewriteJmpArgs_sound j keep k hne hj _ hwp
  | .setTag x cidx k, _, _, hne, hj, ρ, hwp => by
    dsimp only [rewriteJmpArgs, PWp] at hwp ⊢
    cases hs : (ρ x).bind (·.setTag cidx) with
    | none => simp [hs] at hwp
    | some xv' => simp only [hs] at hwp ⊢; exact rewriteJmpArgs_sound j keep k hne hj _ hwp
  | .inc _ _ _ k, _, _, hne, hj, ρ, hwp => rewriteJmpArgs_sound j keep k hne hj ρ hwp
  | .dec _ _ _ k, _, _, hne, hj, ρ, hwp => rewriteJmpArgs_sound j keep k hne hj ρ hwp
  | .del _ k, _, _, hne, hj, ρ, hwp => rewriteJmpArgs_sound j keep k hne hj ρ hwp

private theorem rewriteJmpArgsAlts_ctor_sound {ar : PArity} {Δ : PEnv} {Q : PPost} {X : PXPost}
    (j : Nat) (keep : List Bool) {J₁ J₂ : PJEnv} {tag : Nat} :
    ∀ (alts : List (LcPat × LcCode)) {kD₁ kD₂ : Prop},
      (∀ j', j' ≠ j → J₁ j' = J₂ j') →
      (∀ vs, J₁ j vs → vs.length = keep.length ∧ J₂ j (filterByMask keep vs)) →
      (kD₁ → kD₂) →
      ∀ (ρ : PValEnv),
        PWpCtorAlts ar Δ J₁ ρ Q X tag alts kD₁ →
        PWpCtorAlts ar Δ J₂ ρ Q X tag (rewriteJmpArgsAlts j keep alts) kD₂
  | [], _, _, _, _, hkD, _, h => hkD h
  | (.ctor ci _, b) :: rest, _, _, hne, hj, hkD, ρ, hwp => by
    dsimp only [rewriteJmpArgsAlts, PWpCtorAlts] at hwp ⊢
    by_cases hci : ci = tag
    · rw [ite_eq_left hci] at hwp ⊢; exact rewriteJmpArgs_sound j keep b hne hj ρ hwp
    · rw [ite_eq_right hci] at hwp ⊢
      exact rewriteJmpArgsAlts_ctor_sound j keep rest hne hj hkD ρ hwp
  | (.dflt, _) :: rest, _, _, hne, hj, hkD, ρ, hwp =>
    rewriteJmpArgsAlts_ctor_sound j keep rest hne hj hkD ρ hwp

private theorem rewriteJmpArgsAlts_dflt_sound {ar : PArity} {Δ : PEnv} {Q : PPost} {X : PXPost}
    (j : Nat) (keep : List Bool) {J₁ J₂ : PJEnv} :
    ∀ (alts : List (LcPat × LcCode)),
      (∀ j', j' ≠ j → J₁ j' = J₂ j') →
      (∀ vs, J₁ j vs → vs.length = keep.length ∧ J₂ j (filterByMask keep vs)) →
      ∀ (ρ : PValEnv),
        PWpDfltAlts ar Δ J₁ ρ Q X alts →
        PWpDfltAlts ar Δ J₂ ρ Q X (rewriteJmpArgsAlts j keep alts)
  | [], _, _, _, h => False.elim h
  | (.dflt, b) :: _, hne, hj, ρ, hwp => rewriteJmpArgs_sound j keep b hne hj ρ hwp
  | (.ctor _ _, _) :: rest, hne, hj, ρ, hwp =>
    rewriteJmpArgsAlts_dflt_sound j keep rest hne hj ρ hwp
end

theorem elimDeadJpParams_sound {ar : PArity} {Δ : PEnv} {J : PJEnv} {ρ : PValEnv}
    {Q : PPost} {X : PXPost} (j : Nat) (ps : List LcParam) (b k : LcCode)
    (h : PWp ar Δ J ρ Q X (.jp j ps b k)) :
    let keep := ps.map fun p => codeUsesVar p.id b
    PWp ar Δ J ρ Q X (.jp j (filterByMask keep ps)
      (rewriteJmpArgs j keep b) (rewriteJmpArgs j keep k)) := by
  intro keep
  dsimp only [PWp] at h ⊢
  intro Jj' hcl'
  let Jj : List PVal → Prop := fun as => as.length = ps.length ∧ Jj' (filterByMask keep as)
  have hne : ∀ j', j' ≠ j → (J.set j Jj) j' = (J.set j Jj') j' := fun j' hne' => by
    simp [PJEnv.set, hne']
  have hj : ∀ vs, (J.set j Jj) j vs →
      vs.length = keep.length ∧ (J.set j Jj') j (filterByMask keep vs) := by
    intro vs hv
    simp only [PJEnv.set, ↓reduceIte, Jj] at hv ⊢
    exact ⟨by simp [keep, hv.1], hv.2⟩
  refine rewriteJmpArgs_sound j keep k hne hj ρ (h Jj fun as hlen hb => ?_)
  refine ⟨hlen, hcl' (filterByMask keep as) ?_ ?_⟩
  · exact filterByMask_length_eq (by simp [keep, hlen]) (by simp [keep])
  · have hb' := rewriteJmpArgs_sound j keep b hne hj (ρ.bindAll ps as) hb
    refine PWp_agree_var (rewriteJmpArgs j keep b) (fun y hy => ?_) hb'
    exact bindAll_filterByMask_agree b hlen (codeUsesVar_rewriteJmpArgs j keep y b hy) rfl

/-! ## 2. Trivial Join-Point Simplification (`.unreach`, `.ret`, `.jmp`) -/

/-- Substitute parameter list `ps` with arguments `as` (last matching param wins, matching
`PValEnv.bindAll`). -/
@[expose] def substParamVar (ps : List LcParam) (as : List LcArg) (x : Nat) : LcArg :=
  match ps, as with
  | p :: ps', a :: as' =>
    if paramsHasId x ps' then substParamVar ps' as' x
    else if p.id == x then a
    else substParamVar ps' as' x
  | _, _ => .var x

/-- Apply `substParamVar` to an `LcArg`. -/
@[expose] def substParamArg (ps : List LcParam) (as : List LcArg) : LcArg → LcArg
  | .erased => .erased
  | .var x => substParamVar ps as x

theorem evalArg_substParamVar {ρ ρk : PValEnv} :
    ∀ {ps : List LcParam} {as : List LcArg} {vs : List PVal} {x : Nat},
      as.length = ps.length → ρk.evalArgs as = some vs →
      (paramsHasId x ps = false → ρ x = ρk x) →
      ρ.bindAll ps vs x = ρk.evalArg (substParamVar ps as x)
  | [], [], vs, x, _, hev, hfree => by
    cases hev; exact hfree rfl
  | p :: ps', a0 :: as', vs, x, hlen, hev, hfree => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    dsimp only [PValEnv.evalArgs] at hev
    cases ha0 : ρk.evalArg a0 with
    | none => simp [ha0] at hev
    | some v0 =>
      cases has' : ρk.evalArgs as' with
      | none => simp [ha0, has'] at hev
      | some vs' =>
        simp only [ha0, has', Option.some.injEq] at hev; subst hev
        dsimp only [PValEnv.bindAll, substParamVar]
        cases htail : paramsHasId x ps' with
        | true =>
          simp only [↓reduceIte]
          exact evalArg_substParamVar hlen has' (fun h0 => by rw [htail] at h0; cases h0)
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [PValEnv.bindAll_of_not_mem htail]
          by_cases hpx : p.id = x
          · subst hpx
            simp [PValEnv.set, ha0]
          · simp only [beq_false_of_ne hpx, Bool.false_eq_true, ↓reduceIte, PValEnv.set,
              Ne.symm hpx]
            have hfree' : ρ x = ρk x := hfree (by simp [paramsHasId, beq_false_of_ne hpx, htail])
            have ih := evalArg_substParamVar (ρ := ρ) (ρk := ρk) hlen has' (fun _ => hfree')
            rwa [PValEnv.bindAll_of_not_mem htail] at ih
  | [], _ :: _, _, _, hlen, _, _ => by simp at hlen
  | _ :: _, [], _, _, hlen, _, _ => by simp at hlen

theorem evalArg_substParamArg {ρ ρk : PValEnv} {ps : List LcParam} {as : List LcArg}
    {vs : List PVal} {a : LcArg}
    (hlen : as.length = ps.length) (hev : ρk.evalArgs as = some vs)
    (hfree : ∀ y, argUsesVar y a = true → paramsHasId y ps = false → ρ y = ρk y) :
    (ρ.bindAll ps vs).evalArg a = ρk.evalArg (substParamArg ps as a) := by
  cases a with
  | erased => rfl
  | var x => exact evalArg_substParamVar hlen hev (hfree x (by simp [argUsesVar]))

theorem evalArgs_substParamArg {ρ ρk : PValEnv} {ps : List LcParam} {as : List LcArg}
    {vs : List PVal} (hlen : as.length = ps.length) (hev : ρk.evalArgs as = some vs) :
    ∀ {targets : List LcArg},
      (∀ y, argsUseVar y targets = true → paramsHasId y ps = false → ρ y = ρk y) →
      (ρ.bindAll ps vs).evalArgs targets = ρk.evalArgs (targets.map (substParamArg ps as))
  | [], _ => rfl
  | t :: ts, hfree => by
    simp only [List.map_cons, PValEnv.evalArgs]
    rw [evalArg_substParamArg hlen hev (fun y hy => hfree y (by simp [argsUseVar, hy])),
      evalArgs_substParamArg hlen hev (fun y hy => hfree y (by simp [argsUseVar, hy]))]

mutual
/-- Replace every non-shadowed `.jmp j as` with `.unreach`. -/
@[expose] def inlineUnreachJp (j : Nat) : LcCode → LcCode
  | .let_ x ty v k => .let_ x ty v (inlineUnreachJp j k)
  | .jp j' ps b k =>
    if j' == j then .jp j' ps b k
    else .jp j' ps (inlineUnreachJp j b) (inlineUnreachJp j k)
  | .jmp j' as => if j' == j then .unreach else .jmp j' as
  | .cases x alts => .cases x (inlineUnreachJpAlts j alts)
  | .ret a => .ret a
  | .unreach => .unreach
  | .oset x i y k => .oset x i y (inlineUnreachJp j k)
  | .uset x i y k => .uset x i y (inlineUnreachJp j k)
  | .sset x n off y ty k => .sset x n off y ty (inlineUnreachJp j k)
  | .setTag x cidx k => .setTag x cidx (inlineUnreachJp j k)
  | .inc x n chk k => .inc x n chk (inlineUnreachJp j k)
  | .dec x n chk k => .dec x n chk (inlineUnreachJp j k)
  | .del x k => .del x (inlineUnreachJp j k)

@[expose] def inlineUnreachJpAlts (j : Nat) : List (LcPat × LcCode) → List (LcPat × LcCode)
  | [] => []
  | (p, b) :: rest => (p, inlineUnreachJp j b) :: inlineUnreachJpAlts j rest
end

mutual
private theorem inlineUnreachJp_sound_go {ar : PArity} {Δ : PEnv} {Q : PPost} {X : PXPost}
    (j : Nat) :
    ∀ (c : LcCode) {J₁ J₂ : PJEnv},
      (∀ j', j' ≠ j → J₁ j' = J₂ j') →
      (∀ vs, J₁ j vs → X panicUnreachable) →
      ∀ (ρ : PValEnv), PWp ar Δ J₁ ρ Q X c → PWp ar Δ J₂ ρ Q X (inlineUnreachJp j c)
  | .let_ x ty v k, _, _, hne, hj, ρ, hwp =>
    PVal.wp_conseq (PEnv.le_refl Δ)
      (fun r hk => inlineUnreachJp_sound_go j k hne hj (ρ.set x r) hk) (fun _ hx => hx) hwp
  | .jp j' ps b k, J₁, J₂, hne, hj, ρ, hwp => by
    dsimp only [inlineUnreachJp]
    by_cases hjj : (j' == j) = true
    · rw [ite_eq_left hjj]
      have heq : j' = j := beq_iff_eq.mp hjj; subst heq
      dsimp only [PWp] at hwp ⊢
      intro Jj hcl
      have hsetEq : J₁.set j' Jj = J₂.set j' Jj := by
        funext i; dsimp only [PJEnv.set]; by_cases hi : i = j' <;> simp [hi, hne i]
      rw [← hsetEq]; exact hwp Jj fun as hlen hb => hcl as hlen (hsetEq ▸ hb)
    · rw [ite_eq_right hjj]
      have hne' : j' ≠ j := fun h0 => hjj (by simp [h0])
      dsimp only [PWp] at hwp ⊢
      intro Jj hcl
      have hneS : ∀ i, i ≠ j → (J₁.set j' Jj) i = (J₂.set j' Jj) i := by
        intro i hi; dsimp only [PJEnv.set]; by_cases hij : i = j' <;> simp [hij, hne i hi]
      have hjS : ∀ vs, (J₁.set j' Jj) j vs → X panicUnreachable := by
        intro vs hv; simp only [PJEnv.set, Ne.symm hne', ↓reduceIte] at hv; exact hj vs hv
      refine inlineUnreachJp_sound_go j k hneS hjS ρ (hwp Jj fun as hlen hb => ?_)
      exact hcl as hlen (inlineUnreachJp_sound_go j b hneS hjS (ρ.bindAll ps as) hb)
  | .jmp j' as, J₁, J₂, hne, hj, ρ, hwp => by
    dsimp only [inlineUnreachJp, PWp] at hwp ⊢
    cases has : ρ.evalArgs as with
    | none => simp [has] at hwp
    | some vs =>
      simp only [has] at hwp
      by_cases hjj : j' = j
      · subst hjj; simp only [beq_self_eq_true, ↓reduceIte]; exact hj vs hwp
      · simp only [beq_false_of_ne hjj, Bool.false_eq_true, ↓reduceIte, PWp, has, ← hne j' hjj]
        exact hwp
  | .cases x alts, _, _, hne, hj, ρ, hwp => by
    dsimp only [inlineUnreachJp, PWp] at hwp ⊢
    cases ht : (ρ x).bind PVal.tag? with
    | none => simp [ht] at hwp
    | some tag =>
      simp only [ht] at hwp ⊢
      exact inlineUnreachJpAlts_ctor_sound j alts hne hj
        (inlineUnreachJpAlts_dflt_sound j alts hne hj ρ) ρ hwp
  | .ret _, _, _, _, _, _, hwp => hwp
  | .unreach, _, _, _, _, _, hwp => hwp
  | .oset x i y k, _, _, hne, hj, ρ, hwp => by
    dsimp only [inlineUnreachJp, PWp] at hwp ⊢
    cases hx : ρ x <;> cases hy : ρ.evalArg y <;> simp [hx, hy] at hwp ⊢
    rename_i xv yv
    cases hs : xv.setObj i yv with
    | none => simp [hs] at hwp
    | some xv' => simp only [hs] at hwp ⊢; exact inlineUnreachJp_sound_go j k hne hj _ hwp
  | .uset x i y k, _, _, hne, hj, ρ, hwp => by
    dsimp only [inlineUnreachJp, PWp] at hwp ⊢
    cases hx : ρ x <;> cases hy : ρ y <;> simp [hx, hy] at hwp ⊢
    rename_i xv yv
    cases hs : xv.setUsize i yv with
    | none => simp [hs] at hwp
    | some xv' => simp only [hs] at hwp ⊢; exact inlineUnreachJp_sound_go j k hne hj _ hwp
  | .sset x n off y ty k, _, _, hne, hj, ρ, hwp => by
    dsimp only [inlineUnreachJp, PWp] at hwp ⊢
    cases hx : ρ x <;> cases hy : ρ y <;> simp [hx, hy] at hwp ⊢
    rename_i xv yv
    cases hs : xv.setScalar n off ty yv with
    | none => simp [hs] at hwp
    | some xv' => simp only [hs] at hwp ⊢; exact inlineUnreachJp_sound_go j k hne hj _ hwp
  | .setTag x cidx k, _, _, hne, hj, ρ, hwp => by
    dsimp only [inlineUnreachJp, PWp] at hwp ⊢
    cases hs : (ρ x).bind (·.setTag cidx) with
    | none => simp [hs] at hwp
    | some xv' => simp only [hs] at hwp ⊢; exact inlineUnreachJp_sound_go j k hne hj _ hwp
  | .inc _ _ _ k, _, _, hne, hj, ρ, hwp => inlineUnreachJp_sound_go j k hne hj ρ hwp
  | .dec _ _ _ k, _, _, hne, hj, ρ, hwp => inlineUnreachJp_sound_go j k hne hj ρ hwp
  | .del _ k, _, _, hne, hj, ρ, hwp => inlineUnreachJp_sound_go j k hne hj ρ hwp

private theorem inlineUnreachJpAlts_ctor_sound {ar : PArity} {Δ : PEnv} {Q : PPost} {X : PXPost}
    (j : Nat) {J₁ J₂ : PJEnv} {tag : Nat} :
    ∀ (alts : List (LcPat × LcCode)) {kD₁ kD₂ : Prop},
      (∀ j', j' ≠ j → J₁ j' = J₂ j') →
      (∀ vs, J₁ j vs → X panicUnreachable) →
      (kD₁ → kD₂) →
      ∀ (ρ : PValEnv),
        PWpCtorAlts ar Δ J₁ ρ Q X tag alts kD₁ →
        PWpCtorAlts ar Δ J₂ ρ Q X tag (inlineUnreachJpAlts j alts) kD₂
  | [], _, _, _, _, hkD, _, h => hkD h
  | (.ctor ci _, b) :: rest, _, _, hne, hj, hkD, ρ, hwp => by
    dsimp only [inlineUnreachJpAlts, PWpCtorAlts] at hwp ⊢
    by_cases hci : ci = tag
    · rw [ite_eq_left hci] at hwp ⊢; exact inlineUnreachJp_sound_go j b hne hj ρ hwp
    · rw [ite_eq_right hci] at hwp ⊢
      exact inlineUnreachJpAlts_ctor_sound j rest hne hj hkD ρ hwp
  | (.dflt, _) :: rest, _, _, hne, hj, hkD, ρ, hwp =>
    inlineUnreachJpAlts_ctor_sound j rest hne hj hkD ρ hwp

private theorem inlineUnreachJpAlts_dflt_sound {ar : PArity} {Δ : PEnv} {Q : PPost} {X : PXPost}
    (j : Nat) {J₁ J₂ : PJEnv} :
    ∀ (alts : List (LcPat × LcCode)),
      (∀ j', j' ≠ j → J₁ j' = J₂ j') →
      (∀ vs, J₁ j vs → X panicUnreachable) →
      ∀ (ρ : PValEnv),
        PWpDfltAlts ar Δ J₁ ρ Q X alts →
        PWpDfltAlts ar Δ J₂ ρ Q X (inlineUnreachJpAlts j alts)
  | [], _, _, _, h => False.elim h
  | (.dflt, b) :: _, hne, hj, ρ, hwp => inlineUnreachJp_sound_go j b hne hj ρ hwp
  | (.ctor _ _, _) :: rest, hne, hj, ρ, hwp =>
    inlineUnreachJpAlts_dflt_sound j rest hne hj ρ hwp
end

mutual
/-- Replace every non-shadowed `.jmp j as` (with `as.length == arity`) with a `LcCode`
computed from `as` via `mkTarget`. -/
@[expose] def replaceJp (j : Nat) (arity : Nat) (mkTarget : List LcArg → LcCode) :
    LcCode → LcCode
  | .let_ x ty v k => .let_ x ty v (replaceJp j arity mkTarget k)
  | .jp j' ps b k =>
    if j' == j then .jp j' ps b k
    else .jp j' ps (replaceJp j arity mkTarget b) (replaceJp j arity mkTarget k)
  | .jmp j' as =>
    if j' == j && as.length == arity then mkTarget as else .jmp j' as
  | .cases x alts => .cases x (replaceJpAlts j arity mkTarget alts)
  | .ret a => .ret a
  | .unreach => .unreach
  | .oset x i y k => .oset x i y (replaceJp j arity mkTarget k)
  | .uset x i y k => .uset x i y (replaceJp j arity mkTarget k)
  | .sset x n off y ty k => .sset x n off y ty (replaceJp j arity mkTarget k)
  | .setTag x cidx k => .setTag x cidx (replaceJp j arity mkTarget k)
  | .inc x n chk k => .inc x n chk (replaceJp j arity mkTarget k)
  | .dec x n chk k => .dec x n chk (replaceJp j arity mkTarget k)
  | .del x k => .del x (replaceJp j arity mkTarget k)

@[expose] def replaceJpAlts (j : Nat) (arity : Nat) (mkTarget : List LcArg → LcCode) :
    List (LcPat × LcCode) → List (LcPat × LcCode)
  | [] => []
  | (p, b) :: rest => (p, replaceJp j arity mkTarget b) :: replaceJpAlts j arity mkTarget rest
end

mutual
/-- Unified soundness of `replaceJp`: whenever `mkTarget as` is sound at every `.jmp j as`
occurring in `c` (tracked by invariant predicates `freeVar` on `ρ` and `freeJp` on `J`),
`replaceJp` preserves `PWp`. -/
private theorem replaceJp_sound_go {ar : PArity} {Δ : PEnv} {Q : PPost} {X : PXPost}
    (j arity : Nat) (mkTarget : List LcArg → LcCode)
    (freeVar : Nat → Bool) (freeJp : Nat → Bool)
    (ρ0 : PValEnv) (J0 : PJEnv) :
    ∀ (c : LcCode) {J₁ J₂ : PJEnv} {ρ : PValEnv},
      (∀ y, freeVar y = true → codeBindsOrMutates y c = false) →
      (∀ j', freeJp j' = true → codeBindsJp j' c = false) →
      (∀ y, freeVar y = true → ρ0 y = ρ y) →
      (∀ j', freeJp j' = true → J0 j' = J₂ j') →
      (∀ j', j' ≠ j → J₁ j' = J₂ j') →
      (∀ as vs (ρ' : PValEnv) (J' : PJEnv),
        (∀ y, freeVar y = true → ρ0 y = ρ' y) →
        (∀ j', freeJp j' = true → J0 j' = J' j') →
        ρ'.evalArgs as = some vs → J₁ j vs →
        vs.length = arity ∧ PWp ar Δ J' ρ' Q X (mkTarget as)) →
      PWp ar Δ J₁ ρ Q X c → PWp ar Δ J₂ ρ Q X (replaceJp j arity mkTarget c)
  | .let_ x ty v k, J₁, J₂, ρ, hfv, hfj, hρ, hJ0, hne, hmk, hwp => by
    dsimp only [replaceJp, PWp] at hwp ⊢
    refine PVal.wp_conseq (PEnv.le_refl Δ) (fun r hk => ?_) (fun _ hx => hx) hwp
    have hfvK : ∀ y, freeVar y = true → codeBindsOrMutates y k = false := fun y hy => by
      have h0 := hfv y hy
      simp only [codeBindsOrMutates, Bool.or_eq_false_iff] at h0; exact h0.2
    have hρ' : ∀ y, freeVar y = true → ρ0 y = (ρ.set x r) y := fun y hy => by
      have h0 := hfv y hy
      simp only [codeBindsOrMutates, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h0
      simp [PValEnv.set, Ne.symm h0.1, hρ y hy]
    exact replaceJp_sound_go j arity mkTarget freeVar freeJp ρ0 J0 k
      hfvK hfj hρ' hJ0 hne hmk hk
  | .jp j' ps b k, J₁, J₂, ρ, hfv, hfj, hρ, hJ0, hne, hmk, hwp => by
    dsimp only [replaceJp]
    by_cases hjj : (j' == j) = true
    · rw [ite_eq_left hjj]
      have heq : j' = j := beq_iff_eq.mp hjj; subst heq
      dsimp only [PWp] at hwp ⊢
      intro Jj hcl
      have hsetEq : J₁.set j' Jj = J₂.set j' Jj := by
        funext i; dsimp only [PJEnv.set]; by_cases hi : i = j' <;> simp [hi, hne i]
      rw [← hsetEq]; exact hwp Jj fun as hlen hb => hcl as hlen (hsetEq ▸ hb)
    · rw [ite_eq_right hjj]
      have hne' : j' ≠ j := fun h0 => hjj (by simp [h0])
      dsimp only [PWp] at hwp ⊢
      intro Jj hcl
      have hfvK : ∀ y, freeVar y = true → codeBindsOrMutates y k = false := fun y hy => by
        have h0 := hfv y hy
        simp only [codeBindsOrMutates, Bool.or_eq_false_iff] at h0; exact h0.2
      have hfvB : ∀ y, freeVar y = true → codeBindsOrMutates y b = false := fun y hy => by
        have h0 := hfv y hy
        simp only [codeBindsOrMutates, Bool.or_eq_false_iff] at h0; exact h0.1.2
      have hfjK : ∀ i, freeJp i = true → codeBindsJp i k = false := fun i hi => by
        have h0 := hfj i hi
        simp only [codeBindsJp, Bool.or_eq_false_iff] at h0; exact h0.2
      have hfjB : ∀ i, freeJp i = true → codeBindsJp i b = false := fun i hi => by
        have h0 := hfj i hi
        simp only [codeBindsJp, Bool.or_eq_false_iff] at h0; exact h0.1.2
      have hJ0' : ∀ i, freeJp i = true → J0 i = (J₂.set j' Jj) i := fun i hi => by
        have h0 := hfj i hi
        simp only [codeBindsJp, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h0
        simp [PJEnv.set, Ne.symm h0.1.1, hJ0 i hi]
      have hneS : ∀ i, i ≠ j → (J₁.set j' Jj) i = (J₂.set j' Jj) i := fun i hi => by
        dsimp only [PJEnv.set]; by_cases hij : i = j' <;> simp [hij, hne i hi]
      have hmkS : ∀ as vs (ρ' : PValEnv) (J' : PJEnv),
          (∀ y, freeVar y = true → ρ0 y = ρ' y) →
          (∀ i, freeJp i = true → J0 i = J' i) →
          ρ'.evalArgs as = some vs → (J₁.set j' Jj) j vs →
          vs.length = arity ∧ PWp ar Δ J' ρ' Q X (mkTarget as) := by
        intro as vs ρ' J' hρ' hJ' has hv
        simp only [PJEnv.set, Ne.symm hne', ↓reduceIte] at hv
        exact hmk as vs ρ' J' hρ' hJ' has hv
      refine replaceJp_sound_go j arity mkTarget freeVar freeJp ρ0 J0 k
        hfvK hfjK hρ hJ0' hneS hmkS (hwp Jj fun as hlen hb => ?_)
      have hρB : ∀ y, freeVar y = true → ρ0 y = (ρ.bindAll ps as) y := fun y hy => by
        have h0 := hfv y hy
        simp only [codeBindsOrMutates, Bool.or_eq_false_iff] at h0
        rw [PValEnv.bindAll_of_not_mem h0.1.1]; exact hρ y hy
      exact hcl as hlen (replaceJp_sound_go j arity mkTarget freeVar freeJp ρ0 J0 b
        hfvB hfjB hρB hJ0' hneS hmkS hb)
  | .jmp j' as, J₁, J₂, ρ, _, _, hρ, hJ0, hne, hmk, hwp => by
    dsimp only [replaceJp, PWp] at hwp ⊢
    cases has : ρ.evalArgs as with
    | none => simp [has] at hwp
    | some vs =>
      simp only [has] at hwp
      by_cases hjj : j' = j
      · subst hjj
        obtain ⟨hvlen, hmt⟩ := hmk as vs ρ J₂ hρ hJ0 has hwp
        have halen : as.length = arity := by rw [← evalArgs_length_eq has, hvlen]
        have hcnd : (j' == j' && as.length == arity) = true := by simp [halen]
        rw [ite_eq_left hcnd]; exact hmt
      · have hcnd : (j' == j && as.length == arity) = false := by simp [beq_false_of_ne hjj]
        rw [ite_eq_right (by simp [hcnd])]
        dsimp only [PWp]; rw [has, ← hne j' hjj]; exact hwp
  | .cases x alts, _, _, ρ, hfv, hfj, hρ, hJ0, hne, hmk, hwp => by
    dsimp only [replaceJp, PWp] at hwp ⊢
    cases ht : (ρ x).bind PVal.tag? with
    | none => simp [ht] at hwp
    | some tag =>
      simp only [ht] at hwp ⊢
      exact replaceJpAlts_ctor_sound j arity mkTarget freeVar freeJp ρ0 J0 alts
        (fun y hy => by simpa [codeBindsOrMutates] using hfv y hy)
        (fun i hi => by simpa [codeBindsJp] using hfj i hi)
        hρ hJ0 hne hmk
        (replaceJpAlts_dflt_sound j arity mkTarget freeVar freeJp ρ0 J0 alts
          (fun y hy => by simpa [codeBindsOrMutates] using hfv y hy)
          (fun i hi => by simpa [codeBindsJp] using hfj i hi)
          hρ hJ0 hne hmk)
        hwp
  | .ret _, _, _, _, _, _, _, _, _, _, hwp => hwp
  | .unreach, _, _, _, _, _, _, _, _, _, hwp => hwp
  | .oset x i y k, _, _, ρ, hfv, hfj, hρ, hJ0, hne, hmk, hwp => by
    dsimp only [replaceJp, PWp] at hwp ⊢
    cases hx : ρ x <;> cases hy : ρ.evalArg y <;> simp [hx, hy] at hwp ⊢
    rename_i xv yv
    cases hs : xv.setObj i yv with
    | none => simp [hs] at hwp
    | some xv' =>
      simp only [hs] at hwp ⊢
      have hfvK : ∀ z, freeVar z = true → codeBindsOrMutates z k = false := fun z hz => by
        have h0 := hfv z hz
        simp only [codeBindsOrMutates, Bool.or_eq_false_iff] at h0; exact h0.2
      have hρ' : ∀ z, freeVar z = true → ρ0 z = (ρ.set x xv') z := fun z hz => by
        have h0 := hfv z hz
        simp only [codeBindsOrMutates, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h0
        simp [PValEnv.set, Ne.symm h0.1, hρ z hz]
      exact replaceJp_sound_go j arity mkTarget freeVar freeJp ρ0 J0 k
        hfvK hfj hρ' hJ0 hne hmk hwp
  | .uset x i y k, _, _, ρ, hfv, hfj, hρ, hJ0, hne, hmk, hwp => by
    dsimp only [replaceJp, PWp] at hwp ⊢
    cases hx : ρ x <;> cases hy : ρ y <;> simp [hx, hy] at hwp ⊢
    rename_i xv yv
    cases hs : xv.setUsize i yv with
    | none => simp [hs] at hwp
    | some xv' =>
      simp only [hs] at hwp ⊢
      have hfvK : ∀ z, freeVar z = true → codeBindsOrMutates z k = false := fun z hz => by
        have h0 := hfv z hz
        simp only [codeBindsOrMutates, Bool.or_eq_false_iff] at h0; exact h0.2
      have hρ' : ∀ z, freeVar z = true → ρ0 z = (ρ.set x xv') z := fun z hz => by
        have h0 := hfv z hz
        simp only [codeBindsOrMutates, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h0
        simp [PValEnv.set, Ne.symm h0.1, hρ z hz]
      exact replaceJp_sound_go j arity mkTarget freeVar freeJp ρ0 J0 k
        hfvK hfj hρ' hJ0 hne hmk hwp
  | .sset x n off y ty k, _, _, ρ, hfv, hfj, hρ, hJ0, hne, hmk, hwp => by
    dsimp only [replaceJp, PWp] at hwp ⊢
    cases hx : ρ x <;> cases hy : ρ y <;> simp [hx, hy] at hwp ⊢
    rename_i xv yv
    cases hs : xv.setScalar n off ty yv with
    | none => simp [hs] at hwp
    | some xv' =>
      simp only [hs] at hwp ⊢
      have hfvK : ∀ z, freeVar z = true → codeBindsOrMutates z k = false := fun z hz => by
        have h0 := hfv z hz
        simp only [codeBindsOrMutates, Bool.or_eq_false_iff] at h0; exact h0.2
      have hρ' : ∀ z, freeVar z = true → ρ0 z = (ρ.set x xv') z := fun z hz => by
        have h0 := hfv z hz
        simp only [codeBindsOrMutates, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h0
        simp [PValEnv.set, Ne.symm h0.1, hρ z hz]
      exact replaceJp_sound_go j arity mkTarget freeVar freeJp ρ0 J0 k
        hfvK hfj hρ' hJ0 hne hmk hwp
  | .setTag x cidx k, _, _, ρ, hfv, hfj, hρ, hJ0, hne, hmk, hwp => by
    dsimp only [replaceJp, PWp] at hwp ⊢
    cases hs : (ρ x).bind (·.setTag cidx) with
    | none => simp [hs] at hwp
    | some xv' =>
      simp only [hs] at hwp ⊢
      have hfvK : ∀ z, freeVar z = true → codeBindsOrMutates z k = false := fun z hz => by
        have h0 := hfv z hz
        simp only [codeBindsOrMutates, Bool.or_eq_false_iff] at h0; exact h0.2
      have hρ' : ∀ z, freeVar z = true → ρ0 z = (ρ.set x xv') z := fun z hz => by
        have h0 := hfv z hz
        simp only [codeBindsOrMutates, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h0
        simp [PValEnv.set, Ne.symm h0.1, hρ z hz]
      exact replaceJp_sound_go j arity mkTarget freeVar freeJp ρ0 J0 k
        hfvK hfj hρ' hJ0 hne hmk hwp
  | .inc _ _ _ k, _, _, _, hfv, hfj, hρ, hJ0, hne, hmk, hwp =>
    replaceJp_sound_go j arity mkTarget freeVar freeJp ρ0 J0 k hfv hfj hρ hJ0 hne hmk hwp
  | .dec _ _ _ k, _, _, _, hfv, hfj, hρ, hJ0, hne, hmk, hwp =>
    replaceJp_sound_go j arity mkTarget freeVar freeJp ρ0 J0 k hfv hfj hρ hJ0 hne hmk hwp
  | .del _ k, _, _, _, hfv, hfj, hρ, hJ0, hne, hmk, hwp =>
    replaceJp_sound_go j arity mkTarget freeVar freeJp ρ0 J0 k hfv hfj hρ hJ0 hne hmk hwp

private theorem replaceJpAlts_ctor_sound {ar : PArity} {Δ : PEnv} {Q : PPost} {X : PXPost}
    (j arity : Nat) (mkTarget : List LcArg → LcCode)
    (freeVar : Nat → Bool) (freeJp : Nat → Bool)
    (ρ0 : PValEnv) (J0 : PJEnv) {J₁ J₂ : PJEnv} {ρ : PValEnv} {tag : Nat} :
    ∀ (alts : List (LcPat × LcCode)) {kD₁ kD₂ : Prop},
      (∀ y, freeVar y = true → altsBindOrMutate y alts = false) →
      (∀ i, freeJp i = true → altsBindJp i alts = false) →
      (∀ y, freeVar y = true → ρ0 y = ρ y) →
      (∀ i, freeJp i = true → J0 i = J₂ i) →
      (∀ i, i ≠ j → J₁ i = J₂ i) →
      (∀ as vs (ρ' : PValEnv) (J' : PJEnv),
        (∀ y, freeVar y = true → ρ0 y = ρ' y) →
        (∀ i, freeJp i = true → J0 i = J' i) →
        ρ'.evalArgs as = some vs → J₁ j vs →
        vs.length = arity ∧ PWp ar Δ J' ρ' Q X (mkTarget as)) →
      (kD₁ → kD₂) →
      PWpCtorAlts ar Δ J₁ ρ Q X tag alts kD₁ →
      PWpCtorAlts ar Δ J₂ ρ Q X tag (replaceJpAlts j arity mkTarget alts) kD₂
  | [], _, _, _, _, _, _, _, _, hkD, h => hkD h
  | (.ctor ci _, b) :: rest, _, _, hfv, hfj, hρ, hJ0, hne, hmk, hkD, hwp => by
    dsimp only [replaceJpAlts, PWpCtorAlts] at hwp ⊢
    by_cases hci : ci = tag
    · rw [ite_eq_left hci] at hwp ⊢
      exact replaceJp_sound_go j arity mkTarget freeVar freeJp ρ0 J0 b
        (fun y hy => by
          have h0 := hfv y hy; simp only [altsBindOrMutate, Bool.or_eq_false_iff] at h0; exact h0.1)
        (fun i hi => by
          have h0 := hfj i hi; simp only [altsBindJp, Bool.or_eq_false_iff] at h0; exact h0.1)
        hρ hJ0 hne hmk hwp
    · rw [ite_eq_right hci] at hwp ⊢
      exact replaceJpAlts_ctor_sound j arity mkTarget freeVar freeJp ρ0 J0 rest
        (fun y hy => by
          have h0 := hfv y hy; simp only [altsBindOrMutate, Bool.or_eq_false_iff] at h0; exact h0.2)
        (fun i hi => by
          have h0 := hfj i hi; simp only [altsBindJp, Bool.or_eq_false_iff] at h0; exact h0.2)
        hρ hJ0 hne hmk hkD hwp
  | (.dflt, _) :: rest, _, _, hfv, hfj, hρ, hJ0, hne, hmk, hkD, hwp =>
    replaceJpAlts_ctor_sound j arity mkTarget freeVar freeJp ρ0 J0 rest
      (fun y hy => by
        have h0 := hfv y hy; simp only [altsBindOrMutate, Bool.or_eq_false_iff] at h0; exact h0.2)
      (fun i hi => by
        have h0 := hfj i hi; simp only [altsBindJp, Bool.or_eq_false_iff] at h0; exact h0.2)
      hρ hJ0 hne hmk hkD hwp

private theorem replaceJpAlts_dflt_sound {ar : PArity} {Δ : PEnv} {Q : PPost} {X : PXPost}
    (j arity : Nat) (mkTarget : List LcArg → LcCode)
    (freeVar : Nat → Bool) (freeJp : Nat → Bool)
    (ρ0 : PValEnv) (J0 : PJEnv) {J₁ J₂ : PJEnv} {ρ : PValEnv} :
    ∀ (alts : List (LcPat × LcCode)),
      (∀ y, freeVar y = true → altsBindOrMutate y alts = false) →
      (∀ i, freeJp i = true → altsBindJp i alts = false) →
      (∀ y, freeVar y = true → ρ0 y = ρ y) →
      (∀ i, freeJp i = true → J0 i = J₂ i) →
      (∀ i, i ≠ j → J₁ i = J₂ i) →
      (∀ as vs (ρ' : PValEnv) (J' : PJEnv),
        (∀ y, freeVar y = true → ρ0 y = ρ' y) →
        (∀ i, freeJp i = true → J0 i = J' i) →
        ρ'.evalArgs as = some vs → J₁ j vs →
        vs.length = arity ∧ PWp ar Δ J' ρ' Q X (mkTarget as)) →
      PWpDfltAlts ar Δ J₁ ρ Q X alts →
      PWpDfltAlts ar Δ J₂ ρ Q X (replaceJpAlts j arity mkTarget alts)
  | [], _, _, _, _, _, _, h => False.elim h
  | (.dflt, b) :: _, hfv, hfj, hρ, hJ0, hne, hmk, hwp =>
    replaceJp_sound_go j arity mkTarget freeVar freeJp ρ0 J0 b
      (fun y hy => by
        have h0 := hfv y hy; simp only [altsBindOrMutate, Bool.or_eq_false_iff] at h0; exact h0.1)
      (fun i hi => by
        have h0 := hfj i hi; simp only [altsBindJp, Bool.or_eq_false_iff] at h0; exact h0.1)
      hρ hJ0 hne hmk hwp
  | (.ctor _ _, _) :: rest, hfv, hfj, hρ, hJ0, hne, hmk, hwp =>
    replaceJpAlts_dflt_sound j arity mkTarget freeVar freeJp ρ0 J0 rest
      (fun y hy => by
        have h0 := hfv y hy; simp only [altsBindOrMutate, Bool.or_eq_false_iff] at h0; exact h0.2)
      (fun i hi => by
        have h0 := hfj i hi; simp only [altsBindJp, Bool.or_eq_false_iff] at h0; exact h0.2)
      hρ hJ0 hne hmk hwp
end

/-- Safety check for inlining `.jp j ps (.ret a) k`. -/
@[expose] def canInlineRetJp (ps : List LcParam) (a : LcArg) (k : LcCode) : Bool :=
  match a with
  | .erased => true
  | .var y => paramsHasId y ps || !codeBindsOrMutates y k

/-- Safety check for forwarding `.jp j ps (.jmp j' targetArgs) k`. -/
@[expose] def canInlineFwdJp (j : Nat) (ps : List LcParam) (j' : Nat)
    (targetArgs : List LcArg) (k : LcCode) : Bool :=
  j' != j && !codeBindsJp j' k &&
  targetArgs.all fun a =>
    match a with
    | .erased => true
    | .var y => paramsHasId y ps || !codeBindsOrMutates y k

theorem inlineRetJp_sound {ar : PArity} {Δ : PEnv} {J : PJEnv} {ρ : PValEnv}
    {Q : PPost} {X : PXPost} (j : Nat) (ps : List LcParam) (a : LcArg) (k : LcCode)
    (hsafe : canInlineRetJp ps a k = true)
    (h : PWp ar Δ J ρ Q X (.jp j ps (.ret a) k)) :
    PWp ar Δ J ρ Q X (replaceJp j ps.length (fun as => .ret (substParamArg ps as a)) k) := by
  let Jj : List PVal → Prop := fun vs =>
    vs.length = ps.length ∧ PWp ar Δ J (ρ.bindAll ps vs) Q X (.ret a)
  have hk : PWp ar Δ (J.set j Jj) ρ Q X k :=
    h Jj fun as hlen hb => ⟨hlen, hb⟩
  refine replaceJp_sound_go j ps.length (fun as => .ret (substParamArg ps as a))
    (fun y => argUsesVar y a && !paramsHasId y ps) (fun _ => false) ρ J k
    (fun y hy => ?_) (fun _ h0 => by cases h0) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun i hi => by simp [PJEnv.set, hi]) (fun as vs ρ' J' hρ' _ has hv => ?_) hk
  · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hy
    cases a with
    | erased => simp [argUsesVar] at hy
    | var z =>
      simp only [argUsesVar, beq_iff_eq] at hy
      rcases hy with ⟨rfl, hnp⟩
      simpa [canInlineRetJp, hnp] using hsafe
  · simp only [PJEnv.set, ↓reduceIte, Jj] at hv
    refine ⟨hv.1, ?_⟩
    have halen : as.length = ps.length := by rw [← evalArgs_length_eq has, hv.1]
    have hret := hv.2
    dsimp only [PWp] at hret ⊢
    rw [← evalArg_substParamArg halen has fun y hy hnp => hρ' y (by simp [hy, hnp])]
    exact hret

theorem inlineFwdJp_sound {ar : PArity} {Δ : PEnv} {J : PJEnv} {ρ : PValEnv}
    {Q : PPost} {X : PXPost} (j : Nat) (ps : List LcParam) (j' : Nat)
    (targetArgs : List LcArg) (k : LcCode)
    (hsafe : canInlineFwdJp j ps j' targetArgs k = true)
    (h : PWp ar Δ J ρ Q X (.jp j ps (.jmp j' targetArgs) k)) :
    PWp ar Δ J ρ Q X
      (replaceJp j ps.length (fun as => .jmp j' (targetArgs.map (substParamArg ps as))) k) := by
  simp only [canInlineFwdJp, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true',
    List.all_eq_true] at hsafe
  rcases hsafe with ⟨⟨hneJ, hnbJ⟩, hall⟩
  let Jj : List PVal → Prop := fun vs =>
    vs.length = ps.length ∧ PWp ar Δ J (ρ.bindAll ps vs) Q X (.jmp j' targetArgs)
  have hk : PWp ar Δ (J.set j Jj) ρ Q X k := h Jj fun as hlen hb => by
    refine ⟨hlen, ?_⟩
    dsimp only [PWp] at hb ⊢
    cases has : (ρ.bindAll ps as).evalArgs targetArgs with
    | none => simp [has] at hb
    | some ws =>
      simp only [has, PJEnv.set, hneJ, ↓reduceIte] at hb ⊢
      exact hb
  refine replaceJp_sound_go j ps.length
    (fun as => .jmp j' (targetArgs.map (substParamArg ps as)))
    (fun y => argsUseVar y targetArgs && !paramsHasId y ps) (fun i => i == j') ρ J k
    (fun y hy => ?_) (fun i hi => by rw [beq_iff_eq.mp hi]; exact hnbJ)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun i hi => by simp [PJEnv.set, hi])
    (fun as vs ρ' J' hρ' hJ' has hv => ?_) hk
  · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hy
    have hmem : LcArg.var y ∈ targetArgs := by
      clear hall hneJ hnbJ hk h
      induction targetArgs with
      | nil => simp [argsUseVar] at hy
      | cons a rest ih =>
        simp only [argsUseVar, Bool.or_eq_true] at hy
        rcases hy.1 with ha | hr
        · cases a with
          | erased => simp [argUsesVar] at ha
          | var z =>
            have hz : z = y := beq_iff_eq.mp ha; subst hz; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih ⟨hr, hy.2⟩)
    have h1 := hall (.var y) hmem
    simpa [hy.2] using h1
  · simp only [PJEnv.set, ↓reduceIte, Jj] at hv
    refine ⟨hv.1, ?_⟩
    have halen : as.length = ps.length := by rw [← evalArgs_length_eq has, hv.1]
    have hjp := hv.2
    dsimp only [PWp] at hjp ⊢
    rw [← evalArgs_substParamArg halen has fun y hy hnp => hρ' y (by simp [hy, hnp])]
    rw [← hJ' j' (by simp)]
    exact hjp

/-! ## 3. Single-Use Non-Recursive Join-Point Inlining -/

mutual
/-- Count non-shadowed jumps to `j` in `c`. -/
@[expose] def countJpUses (j : Nat) : LcCode → Nat
  | .let_ _ _ _ k => countJpUses j k
  | .jp j' _ b k => if j' == j then 0 else countJpUses j b + countJpUses j k
  | .jmp j' _ => if j' == j then 1 else 0
  | .cases _ alts => countJpUsesAlts j alts
  | .oset _ _ _ k | .uset _ _ _ k | .sset _ _ _ _ _ k | .setTag _ _ k
  | .inc _ _ _ k | .dec _ _ _ k | .del _ k => countJpUses j k
  | .ret _ | .unreach => 0

@[expose] def countJpUsesAlts (j : Nat) : List (LcPat × LcCode) → Nat
  | [] => 0
  | (_, b) :: rest => countJpUses j b + countJpUsesAlts j rest
end

/-- Whether all parameter ids in `ps` are pairwise distinct. -/
@[expose] def paramsNodup : List LcParam → Bool
  | [] => true
  | p :: ps => !paramsHasId p.id ps && paramsNodup ps

/-- Extract variable ids from an argument list when every argument is `.var y`. -/
@[expose] def extractVarArgs? : List LcArg → Option (List Nat)
  | [] => some []
  | .var y :: rest => (extractVarArgs? rest).map (y :: ·)
  | .erased :: _ => none

mutual
/-- Check that no variable bound or mutated in `k` is a free variable of `b` outside `ps`. -/
@[expose] def codeNoFreeVarCapture (ps : List LcParam) (b : LcCode) : LcCode → Bool
  | .let_ x _ _ k => (paramsHasId x ps || !codeUsesVar x b) && codeNoFreeVarCapture ps b k
  | .jp _ ps' b' k' =>
    ps'.all (fun p => paramsHasId p.id ps || !codeUsesVar p.id b) &&
    codeNoFreeVarCapture ps b b' && codeNoFreeVarCapture ps b k'
  | .cases _ alts => altsNoFreeVarCapture ps b alts
  | .oset x _ _ k | .uset x _ _ k | .sset x _ _ _ _ k | .setTag x _ k =>
    (paramsHasId x ps || !codeUsesVar x b) && codeNoFreeVarCapture ps b k
  | .inc _ _ _ k | .dec _ _ _ k | .del _ k => codeNoFreeVarCapture ps b k
  | .jmp _ _ | .ret _ | .unreach => true

@[expose] def altsNoFreeVarCapture (ps : List LcParam) (b : LcCode) :
    List (LcPat × LcCode) → Bool
  | [] => true
  | (_, arm) :: rest => codeNoFreeVarCapture ps b arm && altsNoFreeVarCapture ps b rest
end

mutual
/-- Check that no join point bound in `k` is jumped to free in `b`. -/
@[expose] def codeNoFreeJpCapture (b : LcCode) : LcCode → Bool
  | .let_ _ _ _ k => codeNoFreeJpCapture b k
  | .jp j' _ b' k' => !codeUsesJp j' b && codeNoFreeJpCapture b b' && codeNoFreeJpCapture b k'
  | .cases _ alts => altsNoFreeJpCapture b alts
  | .oset _ _ _ k | .uset _ _ _ k | .sset _ _ _ _ _ k | .setTag _ _ k
  | .inc _ _ _ k | .dec _ _ _ k | .del _ k => codeNoFreeJpCapture b k
  | .jmp _ _ | .ret _ | .unreach => true

@[expose] def altsNoFreeJpCapture (b : LcCode) : List (LcPat × LcCode) → Bool
  | [] => true
  | (_, arm) :: rest => codeNoFreeJpCapture b arm && altsNoFreeJpCapture b rest
end

mutual
/-- Check that every non-shadowed `.jmp j as` in `k` passes variable arguments safe to substitute
into `b` (no shadowing of `ys` in `b`). -/
@[expose] def jmpsSafeToInline (j : Nat) (ps : List LcParam) (b : LcCode) : LcCode → Bool
  | .let_ _ _ _ k => jmpsSafeToInline j ps b k
  | .jp j' _ b' k' =>
    if j' == j then true
    else jmpsSafeToInline j ps b b' && jmpsSafeToInline j ps b k'
  | .jmp j' as =>
    if j' == j then
      match extractVarArgs? as with
      | some ys => as.length == ps.length && ys.all (fun y => !codeBindsOrMutates y b)
      | none => false
    else true
  | .cases _ alts => altsJmpsSafeToInline j ps b alts
  | .oset _ _ _ k | .uset _ _ _ k | .sset _ _ _ _ _ k | .setTag _ _ k
  | .inc _ _ _ k | .dec _ _ _ k | .del _ k => jmpsSafeToInline j ps b k
  | .ret _ | .unreach => true

@[expose] def altsJmpsSafeToInline (j : Nat) (ps : List LcParam) (b : LcCode) :
    List (LcPat × LcCode) → Bool
  | [] => true
  | (_, arm) :: rest => jmpsSafeToInline j ps b arm && altsJmpsSafeToInline j ps b rest
end

/-- Full decidable safety & profitability check for single-use non-recursive JP inlining. -/
@[expose] def canInlineSingleJp (j : Nat) (ps : List LcParam) (b k : LcCode) : Bool :=
  !codeUsesJp j b &&
  countJpUses j k == 1 &&
  paramsNodup ps &&
  ps.all (fun p => !codeMutatesVar p.id b) &&
  codeNoFreeVarCapture ps b k &&
  codeNoFreeJpCapture b k &&
  jmpsSafeToInline j ps b k

/-- Inline `b` at a `.jmp j as` site by substituting `ps ↦ ys`. -/
@[expose] def mkInlineBody (ps : List LcParam) (b : LcCode) (as : List LcArg) : LcCode :=
  match extractVarArgs? as with
  | some ys => substCode ((ps.map (·.id)).zip ys) b
  | none => .unreach

private theorem bindAll_zip_substVar {ρ ρk : PValEnv} :
    ∀ {ps : List LcParam} {as : List LcArg} {ys : List Nat} {vs : List PVal} {z : Nat},
      paramsNodup ps = true →
      as.length = ps.length →
      extractVarArgs? as = some ys →
      ρk.evalArgs as = some vs →
      (paramsHasId z ps = false → ρ z = ρk z) →
      ρ.bindAll ps vs z = ρk (substVar ((ps.map (·.id)).zip ys) z)
  | [], [], ys, vs, z, _, _, hex, hev, hfree => by
    cases hex; cases hev; exact hfree rfl
  | p :: ps', .erased :: _, _, _, _, _, _, hex, _, _ => by simp [extractVarArgs?] at hex
  | p :: ps', .var y :: as', ys, vs, z, hnd, hlen, hex, hev, hfree => by
    simp only [paramsNodup, Bool.and_eq_true, Bool.not_eq_true'] at hnd
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    dsimp only [extractVarArgs?] at hex
    cases hys' : extractVarArgs? as' with
    | none => simp [hys'] at hex
    | some ys' =>
      simp only [hys', Option.map_some, Option.some.injEq] at hex; subst hex
      dsimp only [PValEnv.evalArgs] at hev
      cases hy : ρk y with
      | none => simp [PValEnv.evalArg, hy] at hev
      | some v =>
        cases hvs' : ρk.evalArgs as' with
        | none => simp [PValEnv.evalArg, hy, hvs'] at hev
        | some vs' =>
          simp only [PValEnv.evalArg, hy, hvs', Option.some.injEq] at hev; subst hev
          simp only [PValEnv.bindAll, List.map_cons, List.zip_cons_cons]
          by_cases hzp : z = p.id
          · subst hzp
            rw [substVar_cons_eq, PValEnv.bindAll_of_not_mem hnd.1]
            simp [PValEnv.set, hy]
          · rw [substVar_cons_ne _ hzp]
            refine bindAll_zip_substVar hnd.2 hlen hys' hvs' fun hnm => ?_
            simp only [PValEnv.set, hzp, ↓reduceIte]
            exact hfree (by simp [paramsHasId, beq_false_of_ne (Ne.symm hzp), hnm])
  | [], _ :: _, _, _, _, _, hlen, _, _, _ => by simp at hlen
  | _ :: _, [], _, _, _, _, hlen, _, _, _ => by simp at hlen

private theorem mem_zip_snd {α β : Type} :
    ∀ {xs : List α} {ys : List β} {p : α × β}, p ∈ xs.zip ys → p.2 ∈ ys
  | [], _, _, h => by simp at h
  | _, [], _, h => by simp at h
  | _ :: xs, _ :: ys, p, h => by
    rcases List.mem_cons.mp h with rfl | htl
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_zip_snd htl)

private theorem mem_zip_fst {α β : Type} :
    ∀ {xs : List α} {ys : List β} {p : α × β}, p ∈ xs.zip ys → p.1 ∈ xs
  | [], _, _, h => by simp at h
  | _, [], _, h => by simp at h
  | _ :: xs, _ :: ys, p, h => by
    rcases List.mem_cons.mp h with rfl | htl
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_zip_fst htl)

mutual
private theorem noFreeVarCapture_implies {ps : List LcParam} {b : LcCode} :
    ∀ (k : LcCode), codeNoFreeVarCapture ps b k = true →
      ∀ y, codeUsesVar y b = true → paramsHasId y ps = false → codeBindsOrMutates y k = false
  | .let_ x _ _ k, h, y, hy, hnp => by
    simp only [codeNoFreeVarCapture, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
    have hne : x ≠ y := fun heq => by
      subst heq; rcases h.1 with hp | hu
      · rw [hnp] at hp; cases hp
      · rw [hy] at hu; cases hu
    simp [codeBindsOrMutates, beq_false_of_ne hne, noFreeVarCapture_implies k h.2 y hy hnp]
  | .jp _ ps' b' k', h, y, hy, hnp => by
    simp only [codeNoFreeVarCapture, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
      Bool.not_eq_true'] at h
    have hnp' : paramsHasId y ps' = false := by
      have h1 := h.1.1
      clear h
      induction ps' with
      | nil => rfl
      | cons p rest ih =>
        have hp := h1 p List.mem_cons_self
        have hne : p.id ≠ y := fun heq => by
          rw [heq] at hp; rcases hp with h0 | h0
          · rw [hnp] at h0; cases h0
          · rw [hy] at h0; cases h0
        simp [paramsHasId, beq_false_of_ne hne, ih fun q hq => h1 q (List.mem_cons_of_mem _ hq)]
    simp [codeBindsOrMutates, hnp', noFreeVarCapture_implies b' h.1.2 y hy hnp,
      noFreeVarCapture_implies k' h.2 y hy hnp]
  | .cases _ alts, h, y, hy, hnp => altsNoFreeVarCapture_implies alts h y hy hnp
  | .oset x _ _ k, h, y, hy, hnp => by
    simp only [codeNoFreeVarCapture, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
    have hne : x ≠ y := fun heq => by
      subst heq; rcases h.1 with hp | hu
      · rw [hnp] at hp; cases hp
      · rw [hy] at hu; cases hu
    simp [codeBindsOrMutates, beq_false_of_ne hne, noFreeVarCapture_implies k h.2 y hy hnp]
  | .uset x _ _ k, h, y, hy, hnp => by
    simp only [codeNoFreeVarCapture, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
    have hne : x ≠ y := fun heq => by
      subst heq; rcases h.1 with hp | hu
      · rw [hnp] at hp; cases hp
      · rw [hy] at hu; cases hu
    simp [codeBindsOrMutates, beq_false_of_ne hne, noFreeVarCapture_implies k h.2 y hy hnp]
  | .sset x _ _ _ _ k, h, y, hy, hnp => by
    simp only [codeNoFreeVarCapture, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
    have hne : x ≠ y := fun heq => by
      subst heq; rcases h.1 with hp | hu
      · rw [hnp] at hp; cases hp
      · rw [hy] at hu; cases hu
    simp [codeBindsOrMutates, beq_false_of_ne hne, noFreeVarCapture_implies k h.2 y hy hnp]
  | .setTag x _ k, h, y, hy, hnp => by
    simp only [codeNoFreeVarCapture, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
    have hne : x ≠ y := fun heq => by
      subst heq; rcases h.1 with hp | hu
      · rw [hnp] at hp; cases hp
      · rw [hy] at hu; cases hu
    simp [codeBindsOrMutates, beq_false_of_ne hne, noFreeVarCapture_implies k h.2 y hy hnp]
  | .inc _ _ _ k, h, y, hy, hnp => noFreeVarCapture_implies k h y hy hnp
  | .dec _ _ _ k, h, y, hy, hnp => noFreeVarCapture_implies k h y hy hnp
  | .del _ k, h, y, hy, hnp => noFreeVarCapture_implies k h y hy hnp
  | .jmp _ _, _, _, _, _ => rfl
  | .ret _, _, _, _, _ => rfl
  | .unreach, _, _, _, _ => rfl

private theorem altsNoFreeVarCapture_implies {ps : List LcParam} {b : LcCode} :
    ∀ (alts : List (LcPat × LcCode)), altsNoFreeVarCapture ps b alts = true →
      ∀ y, codeUsesVar y b = true → paramsHasId y ps = false → altsBindOrMutate y alts = false
  | [], _, _, _, _ => rfl
  | (_, c) :: rest, h, y, hy, hnp => by
    simp only [altsNoFreeVarCapture, Bool.and_eq_true] at h
    simp [altsBindOrMutate, noFreeVarCapture_implies c h.1 y hy hnp,
      altsNoFreeVarCapture_implies rest h.2 y hy hnp]
end

mutual
private theorem noFreeJpCapture_implies {b : LcCode} :
    ∀ (k : LcCode), codeNoFreeJpCapture b k = true →
      ∀ i, codeUsesJp i b = true → codeBindsJp i k = false
  | .let_ _ _ _ k, h, i, hi => noFreeJpCapture_implies k h i hi
  | .jp j' _ b' k', h, i, hi => by
    simp only [codeNoFreeJpCapture, Bool.and_eq_true, Bool.not_eq_true'] at h
    have hne : j' ≠ i := fun heq => by rw [heq, hi] at h; cases h.1.1
    simp [codeBindsJp, beq_false_of_ne hne, noFreeJpCapture_implies b' h.1.2 i hi,
      noFreeJpCapture_implies k' h.2 i hi]
  | .cases _ alts, h, i, hi => altsNoFreeJpCapture_implies alts h i hi
  | .oset _ _ _ k, h, i, hi => noFreeJpCapture_implies k h i hi
  | .uset _ _ _ k, h, i, hi => noFreeJpCapture_implies k h i hi
  | .sset _ _ _ _ _ k, h, i, hi => noFreeJpCapture_implies k h i hi
  | .setTag _ _ k, h, i, hi => noFreeJpCapture_implies k h i hi
  | .inc _ _ _ k, h, i, hi => noFreeJpCapture_implies k h i hi
  | .dec _ _ _ k, h, i, hi => noFreeJpCapture_implies k h i hi
  | .del _ k, h, i, hi => noFreeJpCapture_implies k h i hi
  | .jmp _ _, _, _, _ => rfl
  | .ret _, _, _, _ => rfl
  | .unreach, _, _, _ => rfl

private theorem altsNoFreeJpCapture_implies {b : LcCode} :
    ∀ (alts : List (LcPat × LcCode)), altsNoFreeJpCapture b alts = true →
      ∀ i, codeUsesJp i b = true → altsBindJp i alts = false
  | [], _, _, _ => rfl
  | (_, c) :: rest, h, i, hi => by
    simp only [altsNoFreeJpCapture, Bool.and_eq_true] at h
    simp [altsBindJp, noFreeJpCapture_implies c h.1 i hi,
      altsNoFreeJpCapture_implies rest h.2 i hi]
end

mutual
private theorem inlineSingleJp_go {ar : PArity} {Δ : PEnv} {Q : PPost} {X : PXPost}
    (j : Nat) (ps : List LcParam) (b : LcCode) (ρ0 : PValEnv) (J0 : PJEnv)
    (hnd : paramsNodup ps = true)
    (hpmut : ∀ p ∈ ps, codeMutatesVar p.id b = false) :
    ∀ (k : LcCode) {J₁ J₂ : PJEnv} {ρ : PValEnv},
      jmpsSafeToInline j ps b k = true →
      (∀ y, codeUsesVar y b = true → paramsHasId y ps = false → codeBindsOrMutates y k = false) →
      (∀ i, codeUsesJp i b = true → codeBindsJp i k = false) →
      (∀ y, codeUsesVar y b = true → paramsHasId y ps = false → ρ0 y = ρ y) →
      (∀ i, codeUsesJp i b = true → J0 i = J₂ i) →
      (∀ i, i ≠ j → J₁ i = J₂ i) →
      (∀ vs, J₁ j vs → vs.length = ps.length ∧ PWp ar Δ J0 (ρ0.bindAll ps vs) Q X b) →
      PWp ar Δ J₁ ρ Q X k →
      PWp ar Δ J₂ ρ Q X (replaceJp j ps.length (mkInlineBody ps b) k)
  | .let_ x ty v k, J₁, J₂, ρ, hs, hfv, hfj, hρ, hJ0, hne, hj, hwp => by
    dsimp only [replaceJp, PWp] at hwp ⊢
    refine PVal.wp_conseq (PEnv.le_refl Δ) (fun r hk => ?_) (fun _ hx => hx) hwp
    exact inlineSingleJp_go j ps b ρ0 J0 hnd hpmut k hs
      (fun y hy hnp => by
        have h0 := hfv y hy hnp; simp only [codeBindsOrMutates, Bool.or_eq_false_iff] at h0
        exact h0.2)
      hfj
      (fun y hy hnp => by
        have h0 := hfv y hy hnp
        simp only [codeBindsOrMutates, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h0
        simp [PValEnv.set, Ne.symm h0.1, hρ y hy hnp])
      hJ0 hne hj hk
  | .jp j' ps' b' k', J₁, J₂, ρ, hs, hfv, hfj, hρ, hJ0, hne, hj, hwp => by
    dsimp only [replaceJp]
    by_cases hjj : (j' == j) = true
    · rw [ite_eq_left hjj]
      have heq : j' = j := beq_iff_eq.mp hjj; subst heq
      dsimp only [PWp] at hwp ⊢
      intro Jj hcl
      have hsetEq : J₁.set j' Jj = J₂.set j' Jj := by
        funext i; dsimp only [PJEnv.set]; by_cases hi : i = j' <;> simp [hi, hne i]
      rw [← hsetEq]; exact hwp Jj fun as hlen hb => hcl as hlen (hsetEq ▸ hb)
    · rw [ite_eq_right hjj]
      dsimp only [jmpsSafeToInline] at hs
      rw [ite_eq_right hjj] at hs
      simp only [Bool.and_eq_true] at hs
      have hne' : j' ≠ j := fun h0 => hjj (by simp [h0])
      dsimp only [PWp] at hwp ⊢
      intro Jj hcl
      have hJ0' : ∀ i, codeUsesJp i b = true → J0 i = (J₂.set j' Jj) i := fun i hi => by
        have h0 := hfj i hi
        simp only [codeBindsJp, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h0
        simp [PJEnv.set, Ne.symm h0.1.1, hJ0 i hi]
      have hneS : ∀ i, i ≠ j → (J₁.set j' Jj) i = (J₂.set j' Jj) i := fun i hi => by
        dsimp only [PJEnv.set]; by_cases hij : i = j' <;> simp [hij, hne i hi]
      have hjS : ∀ vs, (J₁.set j' Jj) j vs →
          vs.length = ps.length ∧ PWp ar Δ J0 (ρ0.bindAll ps vs) Q X b := by
        intro vs hv; simp only [PJEnv.set, Ne.symm hne', ↓reduceIte] at hv; exact hj vs hv
      refine inlineSingleJp_go j ps b ρ0 J0 hnd hpmut k' hs.2
        (fun y hy hnp => by
          have h0 := hfv y hy hnp
          simp only [codeBindsOrMutates, Bool.or_eq_false_iff] at h0; exact h0.2)
        (fun i hi => by
          have h0 := hfj i hi
          simp only [codeBindsJp, Bool.or_eq_false_iff] at h0; exact h0.2)
        hρ hJ0' hneS hjS (hwp Jj fun as hlen hb => ?_)
      have hρB : ∀ y, codeUsesVar y b = true → paramsHasId y ps = false →
          ρ0 y = (ρ.bindAll ps' as) y := fun y hy hnp => by
        have h0 := hfv y hy hnp
        simp only [codeBindsOrMutates, Bool.or_eq_false_iff] at h0
        rw [PValEnv.bindAll_of_not_mem h0.1.1]; exact hρ y hy hnp
      exact hcl as hlen (inlineSingleJp_go j ps b ρ0 J0 hnd hpmut b' hs.1
        (fun y hy hnp => by
          have h0 := hfv y hy hnp
          simp only [codeBindsOrMutates, Bool.or_eq_false_iff] at h0; exact h0.1.2)
        (fun i hi => by
          have h0 := hfj i hi
          simp only [codeBindsJp, Bool.or_eq_false_iff] at h0; exact h0.1.2)
        hρB hJ0' hneS hjS hb)
  | .jmp j' as, J₁, J₂, ρ, hs, _, _, hρ, hJ0, hne, hj, hwp => by
    dsimp only [replaceJp, PWp] at hwp ⊢
    cases has : ρ.evalArgs as with
    | none => simp [has] at hwp
    | some vs =>
      simp only [has] at hwp
      by_cases hjj : j' = j
      · subst hjj
        obtain ⟨hvlen, hbody⟩ := hj vs hwp
        have halen : as.length = ps.length := by rw [← evalArgs_length_eq has, hvlen]
        have hcnd : (j' == j' && as.length == ps.length) = true := by simp [halen]
        rw [ite_eq_left hcnd]
        dsimp only [jmpsSafeToInline] at hs
        simp only [beq_self_eq_true, ↓reduceIte] at hs
        dsimp only [mkInlineBody]
        cases hex : extractVarArgs? as with
        | none => simp [hex] at hs
        | some ys =>
          simp only [hex, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hs
          have hbody' : PWp ar Δ J₂ (ρ0.bindAll ps vs) Q X b :=
            PWp_agree_jp b hJ0 (ρ0.bindAll ps vs) hbody
          refine PWp_substCode b ((ps.map (·.id)).zip ys) ?_ ?_ ?_ hbody'
          · intro z hz
            exact bindAll_zip_substVar hnd halen hex has (hρ z hz)
          · intro p hp
            exact hs.2 p.2 (mem_zip_snd hp)
          · intro p hp
            obtain ⟨q, hqm, hqid⟩ := List.mem_map.mp (mem_zip_fst hp)
            rw [← hqid]; exact hpmut q hqm
      · have hcnd : (j' == j && as.length == ps.length) = false := by simp [beq_false_of_ne hjj]
        rw [ite_eq_right (by simp [hcnd])]
        dsimp only [PWp]; rw [has, ← hne j' hjj]; exact hwp
  | .cases x alts, _, _, ρ, hs, hfv, hfj, hρ, hJ0, hne, hj, hwp => by
    dsimp only [replaceJp, PWp] at hwp ⊢
    cases ht : (ρ x).bind PVal.tag? with
    | none => simp [ht] at hwp
    | some tag =>
      simp only [ht] at hwp ⊢
      exact inlineSingleJpAlts_ctor j ps b ρ0 J0 hnd hpmut alts hs
        (fun y hy hnp => by simpa [codeBindsOrMutates] using hfv y hy hnp)
        (fun i hi => by simpa [codeBindsJp] using hfj i hi)
        hρ hJ0 hne hj
        (inlineSingleJpAlts_dflt j ps b ρ0 J0 hnd hpmut alts hs
          (fun y hy hnp => by simpa [codeBindsOrMutates] using hfv y hy hnp)
          (fun i hi => by simpa [codeBindsJp] using hfj i hi)
          hρ hJ0 hne hj)
        hwp
  | .ret _, _, _, _, _, _, _, _, _, _, _, hwp => hwp
  | .unreach, _, _, _, _, _, _, _, _, _, _, hwp => hwp
  | .oset x i y k, _, _, ρ, hs, hfv, hfj, hρ, hJ0, hne, hj, hwp => by
    dsimp only [replaceJp, PWp] at hwp ⊢
    cases hx : ρ x <;> cases hy : ρ.evalArg y <;> simp [hx, hy] at hwp ⊢
    rename_i xv yv
    cases hst : xv.setObj i yv with
    | none => simp [hst] at hwp
    | some xv' =>
      simp only [hst] at hwp ⊢
      exact inlineSingleJp_go j ps b ρ0 J0 hnd hpmut k hs
        (fun z hz hnp => by
          have h0 := hfv z hz hnp
          simp only [codeBindsOrMutates, Bool.or_eq_false_iff] at h0; exact h0.2)
        hfj
        (fun z hz hnp => by
          have h0 := hfv z hz hnp
          simp only [codeBindsOrMutates, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h0
          simp [PValEnv.set, Ne.symm h0.1, hρ z hz hnp])
        hJ0 hne hj hwp
  | .uset x i y k, _, _, ρ, hs, hfv, hfj, hρ, hJ0, hne, hj, hwp => by
    dsimp only [replaceJp, PWp] at hwp ⊢
    cases hx : ρ x <;> cases hy : ρ y <;> simp [hx, hy] at hwp ⊢
    rename_i xv yv
    cases hst : xv.setUsize i yv with
    | none => simp [hst] at hwp
    | some xv' =>
      simp only [hst] at hwp ⊢
      exact inlineSingleJp_go j ps b ρ0 J0 hnd hpmut k hs
        (fun z hz hnp => by
          have h0 := hfv z hz hnp
          simp only [codeBindsOrMutates, Bool.or_eq_false_iff] at h0; exact h0.2)
        hfj
        (fun z hz hnp => by
          have h0 := hfv z hz hnp
          simp only [codeBindsOrMutates, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h0
          simp [PValEnv.set, Ne.symm h0.1, hρ z hz hnp])
        hJ0 hne hj hwp
  | .sset x n off y ty k, _, _, ρ, hs, hfv, hfj, hρ, hJ0, hne, hj, hwp => by
    dsimp only [replaceJp, PWp] at hwp ⊢
    cases hx : ρ x <;> cases hy : ρ y <;> simp [hx, hy] at hwp ⊢
    rename_i xv yv
    cases hst : xv.setScalar n off ty yv with
    | none => simp [hst] at hwp
    | some xv' =>
      simp only [hst] at hwp ⊢
      exact inlineSingleJp_go j ps b ρ0 J0 hnd hpmut k hs
        (fun z hz hnp => by
          have h0 := hfv z hz hnp
          simp only [codeBindsOrMutates, Bool.or_eq_false_iff] at h0; exact h0.2)
        hfj
        (fun z hz hnp => by
          have h0 := hfv z hz hnp
          simp only [codeBindsOrMutates, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h0
          simp [PValEnv.set, Ne.symm h0.1, hρ z hz hnp])
        hJ0 hne hj hwp
  | .setTag x cidx k, _, _, ρ, hs, hfv, hfj, hρ, hJ0, hne, hj, hwp => by
    dsimp only [replaceJp, PWp] at hwp ⊢
    cases hst : (ρ x).bind (·.setTag cidx) with
    | none => simp [hst] at hwp
    | some xv' =>
      simp only [hst] at hwp ⊢
      exact inlineSingleJp_go j ps b ρ0 J0 hnd hpmut k hs
        (fun z hz hnp => by
          have h0 := hfv z hz hnp
          simp only [codeBindsOrMutates, Bool.or_eq_false_iff] at h0; exact h0.2)
        hfj
        (fun z hz hnp => by
          have h0 := hfv z hz hnp
          simp only [codeBindsOrMutates, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h0
          simp [PValEnv.set, Ne.symm h0.1, hρ z hz hnp])
        hJ0 hne hj hwp
  | .inc _ _ _ k, _, _, _, hs, hfv, hfj, hρ, hJ0, hne, hj, hwp =>
    inlineSingleJp_go j ps b ρ0 J0 hnd hpmut k hs hfv hfj hρ hJ0 hne hj hwp
  | .dec _ _ _ k, _, _, _, hs, hfv, hfj, hρ, hJ0, hne, hj, hwp =>
    inlineSingleJp_go j ps b ρ0 J0 hnd hpmut k hs hfv hfj hρ hJ0 hne hj hwp
  | .del _ k, _, _, _, hs, hfv, hfj, hρ, hJ0, hne, hj, hwp =>
    inlineSingleJp_go j ps b ρ0 J0 hnd hpmut k hs hfv hfj hρ hJ0 hne hj hwp

private theorem inlineSingleJpAlts_ctor {ar : PArity} {Δ : PEnv} {Q : PPost} {X : PXPost}
    (j : Nat) (ps : List LcParam) (b : LcCode) (ρ0 : PValEnv) (J0 : PJEnv)
    (hnd : paramsNodup ps = true)
    (hpmut : ∀ p ∈ ps, codeMutatesVar p.id b = false)
    {J₁ J₂ : PJEnv} {ρ : PValEnv} {tag : Nat} :
    ∀ (alts : List (LcPat × LcCode)) {kD₁ kD₂ : Prop},
      altsJmpsSafeToInline j ps b alts = true →
      (∀ y, codeUsesVar y b = true → paramsHasId y ps = false → altsBindOrMutate y alts = false) →
      (∀ i, codeUsesJp i b = true → altsBindJp i alts = false) →
      (∀ y, codeUsesVar y b = true → paramsHasId y ps = false → ρ0 y = ρ y) →
      (∀ i, codeUsesJp i b = true → J0 i = J₂ i) →
      (∀ i, i ≠ j → J₁ i = J₂ i) →
      (∀ vs, J₁ j vs → vs.length = ps.length ∧ PWp ar Δ J0 (ρ0.bindAll ps vs) Q X b) →
      (kD₁ → kD₂) →
      PWpCtorAlts ar Δ J₁ ρ Q X tag alts kD₁ →
      PWpCtorAlts ar Δ J₂ ρ Q X tag (replaceJpAlts j ps.length (mkInlineBody ps b) alts) kD₂
  | [], _, _, _, _, _, _, _, _, _, hkD, h => hkD h
  | (.ctor ci _, arm) :: rest, _, _, hs, hfv, hfj, hρ, hJ0, hne, hj, hkD, hwp => by
    simp only [altsJmpsSafeToInline, Bool.and_eq_true] at hs
    dsimp only [replaceJpAlts, PWpCtorAlts] at hwp ⊢
    by_cases hci : ci = tag
    · rw [ite_eq_left hci] at hwp ⊢
      exact inlineSingleJp_go j ps b ρ0 J0 hnd hpmut arm hs.1
        (fun y hy hnp => by
          have h0 := hfv y hy hnp; simp only [altsBindOrMutate, Bool.or_eq_false_iff] at h0
          exact h0.1)
        (fun i hi => by
          have h0 := hfj i hi; simp only [altsBindJp, Bool.or_eq_false_iff] at h0; exact h0.1)
        hρ hJ0 hne hj hwp
    · rw [ite_eq_right hci] at hwp ⊢
      exact inlineSingleJpAlts_ctor j ps b ρ0 J0 hnd hpmut rest hs.2
        (fun y hy hnp => by
          have h0 := hfv y hy hnp; simp only [altsBindOrMutate, Bool.or_eq_false_iff] at h0
          exact h0.2)
        (fun i hi => by
          have h0 := hfj i hi; simp only [altsBindJp, Bool.or_eq_false_iff] at h0; exact h0.2)
        hρ hJ0 hne hj hkD hwp
  | (.dflt, _) :: rest, _, _, hs, hfv, hfj, hρ, hJ0, hne, hj, hkD, hwp => by
    simp only [altsJmpsSafeToInline, Bool.and_eq_true] at hs
    exact inlineSingleJpAlts_ctor j ps b ρ0 J0 hnd hpmut rest hs.2
      (fun y hy hnp => by
        have h0 := hfv y hy hnp; simp only [altsBindOrMutate, Bool.or_eq_false_iff] at h0
        exact h0.2)
      (fun i hi => by
        have h0 := hfj i hi; simp only [altsBindJp, Bool.or_eq_false_iff] at h0; exact h0.2)
      hρ hJ0 hne hj hkD hwp

private theorem inlineSingleJpAlts_dflt {ar : PArity} {Δ : PEnv} {Q : PPost} {X : PXPost}
    (j : Nat) (ps : List LcParam) (b : LcCode) (ρ0 : PValEnv) (J0 : PJEnv)
    (hnd : paramsNodup ps = true)
    (hpmut : ∀ p ∈ ps, codeMutatesVar p.id b = false)
    {J₁ J₂ : PJEnv} {ρ : PValEnv} :
    ∀ (alts : List (LcPat × LcCode)),
      altsJmpsSafeToInline j ps b alts = true →
      (∀ y, codeUsesVar y b = true → paramsHasId y ps = false → altsBindOrMutate y alts = false) →
      (∀ i, codeUsesJp i b = true → altsBindJp i alts = false) →
      (∀ y, codeUsesVar y b = true → paramsHasId y ps = false → ρ0 y = ρ y) →
      (∀ i, codeUsesJp i b = true → J0 i = J₂ i) →
      (∀ i, i ≠ j → J₁ i = J₂ i) →
      (∀ vs, J₁ j vs → vs.length = ps.length ∧ PWp ar Δ J0 (ρ0.bindAll ps vs) Q X b) →
      PWpDfltAlts ar Δ J₁ ρ Q X alts →
      PWpDfltAlts ar Δ J₂ ρ Q X (replaceJpAlts j ps.length (mkInlineBody ps b) alts)
  | [], _, _, _, _, _, _, _, h => False.elim h
  | (.dflt, arm) :: _, hs, hfv, hfj, hρ, hJ0, hne, hj, hwp => by
    simp only [altsJmpsSafeToInline, Bool.and_eq_true] at hs
    exact inlineSingleJp_go j ps b ρ0 J0 hnd hpmut arm hs.1
      (fun y hy hnp => by
        have h0 := hfv y hy hnp; simp only [altsBindOrMutate, Bool.or_eq_false_iff] at h0
        exact h0.1)
      (fun i hi => by
        have h0 := hfj i hi; simp only [altsBindJp, Bool.or_eq_false_iff] at h0; exact h0.1)
      hρ hJ0 hne hj hwp
  | (.ctor _ _, _) :: rest, hs, hfv, hfj, hρ, hJ0, hne, hj, hwp => by
    simp only [altsJmpsSafeToInline, Bool.and_eq_true] at hs
    exact inlineSingleJpAlts_dflt j ps b ρ0 J0 hnd hpmut rest hs.2
      (fun y hy hnp => by
        have h0 := hfv y hy hnp; simp only [altsBindOrMutate, Bool.or_eq_false_iff] at h0
        exact h0.2)
      (fun i hi => by
        have h0 := hfj i hi; simp only [altsBindJp, Bool.or_eq_false_iff] at h0; exact h0.2)
      hρ hJ0 hne hj hwp
end

theorem inlineSingleJp_sound {ar : PArity} {Δ : PEnv} {J : PJEnv} {ρ : PValEnv}
    {Q : PPost} {X : PXPost} (j : Nat) (ps : List LcParam) (b k : LcCode)
    (hsafe : canInlineSingleJp j ps b k = true)
    (h : PWp ar Δ J ρ Q X (.jp j ps b k)) :
    PWp ar Δ J ρ Q X (replaceJp j ps.length (mkInlineBody ps b) k) := by
  simp only [canInlineSingleJp, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hsafe
  rcases hsafe with ⟨⟨⟨⟨⟨⟨hnrec, _⟩, hnd⟩, hpmut⟩, hfvCap⟩, hfjCap⟩, hjsafe⟩
  let Jj : List PVal → Prop := fun vs =>
    vs.length = ps.length ∧ PWp ar Δ J (ρ.bindAll ps vs) Q X b
  have hk : PWp ar Δ (J.set j Jj) ρ Q X k := h Jj fun as hlen hb => by
    refine ⟨hlen, PWp_agree_jp b (fun i hi => ?_) (ρ.bindAll ps as) hb⟩
    have hne : i ≠ j := fun heq => by rw [heq, hnrec] at hi; cases hi
    simp [PJEnv.set, hne]
  exact inlineSingleJp_go j ps b ρ J hnd hpmut k hjsafe
    (noFreeVarCapture_implies k hfvCap) (noFreeJpCapture_implies k hfjCap)
    (fun _ _ _ => rfl) (fun _ _ => rfl) (fun i hi => by simp [PJEnv.set, hi])
    (fun vs hv => by simpa [PJEnv.set, Jj] using hv) hk

/-! ## 4. Composed `reduceJpArity` Pass & Unconditional Soundness -/

/-- Simplify one join point `(j, ps, b, k)` after its subtrees `b` and `k` are optimized. -/
@[expose] def simplifyJp (j : Nat) (ps : List LcParam) (b k : LcCode) : LcCode :=
  if !codeUsesJp j k then k
  else
    let keep := ps.map fun p => codeUsesVar p.id b
    let (ps', b', k') :=
      if keep.any (· == false) then
        (filterByMask keep ps, rewriteJmpArgs j keep b, rewriteJmpArgs j keep k)
      else (ps, b, k)
    match b' with
    | .unreach => inlineUnreachJp j k'
    | .ret a =>
      if canInlineRetJp ps' a k' then
        replaceJp j ps'.length (fun as => .ret (substParamArg ps' as a)) k'
      else .jp j ps' b' k'
    | .jmp j' targetArgs =>
      if canInlineFwdJp j ps' j' targetArgs k' then
        replaceJp j ps'.length (fun as => .jmp j' (targetArgs.map (substParamArg ps' as))) k'
      else .jp j ps' b' k'
    | _ =>
      if canInlineSingleJp j ps' b' k' then
        replaceJp j ps'.length (mkInlineBody ps' b') k'
      else .jp j ps' b' k'

private theorem simplifyJp_sound {ar : PArity} {Δ : PEnv} {J : PJEnv} {ρ : PValEnv}
    {Q : PPost} {X : PXPost} (j : Nat) (ps : List LcParam) (b k : LcCode)
    (h : PWp ar Δ J ρ Q X (.jp j ps b k)) :
    PWp ar Δ J ρ Q X (simplifyJp j ps b k) := by
  dsimp only [simplifyJp]
  by_cases hunused : (!codeUsesJp j k) = true
  · rw [ite_eq_left hunused]
    simp only [Bool.not_eq_true'] at hunused
    have hk : PWp ar Δ (J.set j (fun _ => True)) ρ Q X k :=
      h (fun _ => True) (fun _ _ _ => trivial)
    refine PWp_agree_jp k (fun i hi => ?_) ρ hk
    have hne : i ≠ j := fun heq => by rw [heq, hunused] at hi; cases hi
    simp [PJEnv.set, hne]
  · rw [ite_eq_right hunused]
    have hstep : ∀ (ps' : List LcParam) (b' k' : LcCode),
        PWp ar Δ J ρ Q X (.jp j ps' b' k') →
        PWp ar Δ J ρ Q X (match b' with
          | .unreach => inlineUnreachJp j k'
          | .ret a =>
            if canInlineRetJp ps' a k' then
              replaceJp j ps'.length (fun as => .ret (substParamArg ps' as a)) k'
            else .jp j ps' b' k'
          | .jmp j' targetArgs =>
            if canInlineFwdJp j ps' j' targetArgs k' then
              replaceJp j ps'.length (fun as => .jmp j' (targetArgs.map (substParamArg ps' as))) k'
            else .jp j ps' b' k'
          | _ =>
            if canInlineSingleJp j ps' b' k' then
              replaceJp j ps'.length (mkInlineBody ps' b') k'
            else .jp j ps' b' k') := by
      intro ps' b' k' hjp
      cases b' with
      | unreach =>
        have hk' : PWp ar Δ (J.set j (fun _ => X panicUnreachable)) ρ Q X k' :=
          hjp (fun _ => X panicUnreachable) (fun _ _ hb => hb)
        exact inlineUnreachJp_sound_go j k' (fun i hi => by simp [PJEnv.set, hi])
          (fun _ hv => by simpa [PJEnv.set] using hv) ρ hk'
      | ret a =>
        dsimp only
        by_cases hs : canInlineRetJp ps' a k' = true
        · rw [ite_eq_left hs]; exact inlineRetJp_sound j ps' a k' hs hjp
        · rw [ite_eq_right hs]; exact hjp
      | jmp j' targetArgs =>
        dsimp only
        by_cases hs : canInlineFwdJp j ps' j' targetArgs k' = true
        · rw [ite_eq_left hs]; exact inlineFwdJp_sound j ps' j' targetArgs k' hs hjp
        · rw [ite_eq_right hs]; exact hjp
      | let_ _ _ _ _ | jp _ _ _ _ | cases _ _ | oset _ _ _ _ | uset _ _ _ _
      | sset _ _ _ _ _ _ | setTag _ _ _ | inc _ _ _ _ | dec _ _ _ _ | del _ _ =>
        dsimp only
        have hsingle : ∀ (b'' : LcCode), PWp ar Δ J ρ Q X (.jp j ps' b'' k') →
            PWp ar Δ J ρ Q X (if canInlineSingleJp j ps' b'' k' then
              replaceJp j ps'.length (mkInlineBody ps' b'') k'
            else .jp j ps' b'' k') := fun b'' h0 => by
          by_cases hs : canInlineSingleJp j ps' b'' k' = true
          · rw [ite_eq_left hs]; exact inlineSingleJp_sound j ps' b'' k' hs h0
          · rw [ite_eq_right hs]; exact h0
        exact hsingle _ hjp
    by_cases hmask : ((ps.map fun p => codeUsesVar p.id b).any (· == false)) = true
    · rw [ite_eq_left hmask]
      exact hstep _ _ _ (elimDeadJpParams_sound j ps b k h)
    · rw [ite_eq_right hmask]
      exact hstep ps b k h

mutual
/-- Bottom-up join-point arity-reduction & simplification pass on `LcCode`. -/
@[expose] def reduceJpArity : LcCode → LcCode
  | .let_ x ty v k => .let_ x ty v (reduceJpArity k)
  | .jp j ps b k => simplifyJp j ps (reduceJpArity b) (reduceJpArity k)
  | .jmp j as => .jmp j as
  | .cases x alts => .cases x (reduceJpArityAlts alts)
  | .ret a => .ret a
  | .unreach => .unreach
  | .oset x i y k => .oset x i y (reduceJpArity k)
  | .uset x i y k => .uset x i y (reduceJpArity k)
  | .sset x n off y ty k => .sset x n off y ty (reduceJpArity k)
  | .setTag x cidx k => .setTag x cidx (reduceJpArity k)
  | .inc x n chk k => .inc x n chk (reduceJpArity k)
  | .dec x n chk k => .dec x n chk (reduceJpArity k)
  | .del x k => .del x (reduceJpArity k)

/-- Apply `reduceJpArity` over `cases` alternatives. -/
@[expose] def reduceJpArityAlts : List (LcPat × LcCode) → List (LcPat × LcCode)
  | [] => []
  | (p, b) :: rest => (p, reduceJpArity b) :: reduceJpArityAlts rest
end

mutual
/-- Unconditional Tier-P soundness of `reduceJpArity` against `LeanQbe.T.LeanLCNF.Sem.PWp`. -/
theorem reduceJpArity_sound {ar : PArity} {Δ : PEnv} {Q : PPost} {X : PXPost} :
    ∀ (c : LcCode) {J : PJEnv} {ρ : PValEnv},
      PWp ar Δ J ρ Q X c → PWp ar Δ J ρ Q X (reduceJpArity c)
  | .let_ x ty v k, J, ρ, h =>
    PVal.wp_conseq (PEnv.le_refl Δ)
      (fun r hk => reduceJpArity_sound k hk) (fun _ hx => hx) h
  | .jp j ps b k, J, ρ, h => by
    dsimp only [reduceJpArity]
    refine simplifyJp_sound j ps (reduceJpArity b) (reduceJpArity k) ?_
    dsimp only [PWp] at h ⊢
    intro Jj hcl
    refine reduceJpArity_sound k (h Jj fun as hlen hb => ?_)
    exact hcl as hlen (reduceJpArity_sound b hb)
  | .jmp _ _, _, _, h => h
  | .cases x alts, J, ρ, h => by
    dsimp only [reduceJpArity, PWp] at h ⊢
    cases ht : (ρ x).bind PVal.tag? with
    | none => simp [ht] at h
    | some tag =>
      simp only [ht] at h ⊢
      exact reduceJpArityAlts_ctor_sound alts (reduceJpArityAlts_dflt_sound alts) h
  | .ret _, _, _, h => h
  | .unreach, _, _, h => h
  | .oset x i y k, J, ρ, h => by
    dsimp only [reduceJpArity, PWp] at h ⊢
    cases hx : ρ x <;> cases hy : ρ.evalArg y <;> simp [hx, hy] at h ⊢
    rename_i xv yv
    cases hs : xv.setObj i yv with
    | none => simp [hs] at h
    | some xv' => simp only [hs] at h ⊢; exact reduceJpArity_sound k h
  | .uset x i y k, J, ρ, h => by
    dsimp only [reduceJpArity, PWp] at h ⊢
    cases hx : ρ x <;> cases hy : ρ y <;> simp [hx, hy] at h ⊢
    rename_i xv yv
    cases hs : xv.setUsize i yv with
    | none => simp [hs] at h
    | some xv' => simp only [hs] at h ⊢; exact reduceJpArity_sound k h
  | .sset x n off y ty k, J, ρ, h => by
    dsimp only [reduceJpArity, PWp] at h ⊢
    cases hx : ρ x <;> cases hy : ρ y <;> simp [hx, hy] at h ⊢
    rename_i xv yv
    cases hs : xv.setScalar n off ty yv with
    | none => simp [hs] at h
    | some xv' => simp only [hs] at h ⊢; exact reduceJpArity_sound k h
  | .setTag x cidx k, J, ρ, h => by
    dsimp only [reduceJpArity, PWp] at h ⊢
    cases hs : (ρ x).bind (·.setTag cidx) with
    | none => simp [hs] at h
    | some xv' => simp only [hs] at h ⊢; exact reduceJpArity_sound k h
  | .inc _ _ _ k, _, _, h => reduceJpArity_sound k h
  | .dec _ _ _ k, _, _, h => reduceJpArity_sound k h
  | .del _ k, _, _, h => reduceJpArity_sound k h

private theorem reduceJpArityAlts_ctor_sound {ar : PArity} {Δ : PEnv} {J : PJEnv}
    {ρ : PValEnv} {Q : PPost} {X : PXPost} {tag : Nat} :
    ∀ (alts : List (LcPat × LcCode)) {kD₁ kD₂ : Prop}, (kD₁ → kD₂) →
      PWpCtorAlts ar Δ J ρ Q X tag alts kD₁ →
      PWpCtorAlts ar Δ J ρ Q X tag (reduceJpArityAlts alts) kD₂
  | [], _, _, hkD, h => hkD h
  | (.ctor ci _, b) :: rest, _, _, hkD, h => by
    dsimp only [reduceJpArityAlts, PWpCtorAlts] at h ⊢
    by_cases hci : ci = tag
    · rw [ite_eq_left hci] at h ⊢; exact reduceJpArity_sound b h
    · rw [ite_eq_right hci] at h ⊢; exact reduceJpArityAlts_ctor_sound rest hkD h
  | (.dflt, _) :: rest, _, _, hkD, h => reduceJpArityAlts_ctor_sound rest hkD h

private theorem reduceJpArityAlts_dflt_sound {ar : PArity} {Δ : PEnv} {J : PJEnv}
    {ρ : PValEnv} {Q : PPost} {X : PXPost} :
    ∀ (alts : List (LcPat × LcCode)),
      PWpDfltAlts ar Δ J ρ Q X alts →
      PWpDfltAlts ar Δ J ρ Q X (reduceJpArityAlts alts)
  | [], h => False.elim h
  | (.dflt, b) :: _, h => reduceJpArity_sound b h
  | (.ctor _ _, _) :: rest, h => reduceJpArityAlts_dflt_sound rest h
end

/-- Apply `reduceJpArity` to a single declaration. -/
@[expose] def reduceJpArityDecl (d : LcDecl) : LcDecl :=
  { d with body := reduceJpArity d.body }

/-- Apply `reduceJpArity` to every declaration in a module. -/
@[expose] def reduceJpArityModule (m : LcModule) : LcModule :=
  { m with decls := m.decls.map reduceJpArityDecl }

end LeanQbe.T.LeanLCNF.Passes
