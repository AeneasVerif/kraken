module

public import LeanQbe.T.LeanLCNF.Passes.Control.Lower1Sim

/-!
# Verified LCNF `cases` Optimization Pass (`CasesOpt`)

Implements and proves sound (`<= std3` directly against `LeanLCNF.LExprSem`):
- Shadowed duplicate `.dflt` branch elimination.
- All-`.unreach` `cases` collapse to `.unreach`.
- Unreachable `(pat, .unreach)` branch elimination.
- Single-alternative `cases` elimination (`CasesSingleAltElim`).
- Identical-branch `cases` elimination (`CasesMerge`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.LeanLCNF.Passes.Control

open LeanQbe.T
open LeanQbe.T.Frontend.C0
  (LExpr LVar LArg LOp LFlatCtx TFlatFn VEnv JEnv evalArgs lBlockIds lBlockSig)
open LeanQbe.T.LeanLCNF

/-! ## 3. `CasesOpt` Pass and `LExprSem` Soundness -/

@[expose] def isUnreachCode : LcCode → Bool
  | .unreach => true
  | _ => false

@[expose] def optCases (x : Nat) (alts : List (LcPat × LcCode)) : LcCode :=
  let ctors := alts.filter fun p => isCtorPat p.1
  let dflts := alts.filter fun p => !isCtorPat p.1
  let sorted := ctors ++ dflts.take 1
  match sorted with
  | [] => .cases x []
  | _ :: _ =>
    let live := sorted.filter fun p => !isUnreachCode p.2
    match live with
    | [] => .unreach
    | (_, b₀) :: rest =>
      if rest.all fun p => codeEq p.2 b₀ then b₀
      else .cases x live

mutual
/-- Optimize `cases` constructs throughout an `LcCode` tree. -/
@[expose] def casesOpt : LcCode → LcCode
  | .let_ x ty v k => mkLetKeepTail x ty v k (casesOpt k)
  | .jp j ps b k => .jp j ps (casesOpt b) (casesOpt k)
  | .jmp j as => .jmp j as
  | .cases x alts => optCases x (casesOptAlts alts)
  | .ret a => .ret a
  | .unreach => .unreach
  | .oset x i y k => .oset x i y (casesOpt k)
  | .uset x i y k => .uset x i y (casesOpt k)
  | .sset x n o y t k => .sset x n o y t (casesOpt k)
  | .setTag x c k => .setTag x c (casesOpt k)
  | .inc x n c k => .inc x n c (casesOpt k)
  | .dec x n c k => .dec x n c (casesOpt k)
  | .del x k => .del x (casesOpt k)

/-- Recursively optimize `cases` alternatives. -/
@[expose] def casesOptAlts : List (LcPat × LcCode) → List (LcPat × LcCode)
  | [] => []
  | (p, b) :: rest => (p, casesOpt b) :: casesOptAlts rest
end

/-- Apply `casesOpt` to one declaration. -/
@[expose] def casesOptDecl (d : LcDecl) : LcDecl :=
  { d with body := casesOpt d.body }

/-- Apply `casesOpt` across a whole module. -/
@[expose] def casesOptModule (m : LcModule) : LcModule :=
  { m with decls := m.decls.map casesOptDecl }

private theorem LMSim.of_unreach_sim {P : EnvPred} {n₁ n₂ m₂ : Nat} {act₁ act₂ : LM LExpr}
    {rt₂ : LArg} {e₂ : LExpr} {n₂' : Nat}
    (hunr : LMSim true P n₁ m₂ act₁
      (pure (.exit "lcnf_panic" [i64, i64] [rt₂, imm64 panicUnreachable])))
    (hrun₂ : act₂.run n₂ = .ok (e₂, n₂')) (hle₂ : n₂ ≤ n₂') :
    LMSim true P n₁ n₂ act₁ act₂ := by
  intro n₁' e₁ hrun₁
  obtain ⟨hle₁, _, _, hpure, _, hwp⟩ := hunr hrun₁
  rw [lm_pure_run, Except.ok.injEq, Prod.mk.injEq] at hpure; rcases hpure with ⟨rfl, _⟩
  refine ⟨hle₁, e₂, n₂', hrun₂, hle₂, fun Γ _ Q X ρ₁ J₁ ρ₂ J₂ m hnp hp hwp₁ => ?_⟩
  rcases hwp Γ Q X ρ₁ J₁ ρ₂ J₂ m hnp hp hwp₁ with ⟨xs, _, hX⟩
  exact False.elim (hnp rfl xs m hX)

private theorem dispatchAlts_take1_dflts (tag : LArg) (w : Nat) :
    ∀ (cs ds : List (LcPat × LM LExpr)),
      (∀ p ∈ cs, isCtorPat p.1 = true) → (∀ p ∈ ds, isCtorPat p.1 = false) →
      dispatchAlts tag w (cs ++ ds) = dispatchAlts tag w (cs ++ ds.take 1)
  | [], [], _, _ => rfl
  | [], [_], _, _ => rfl
  | [], (p, b) :: q :: r, _, hds => by
    have hp := hds (p, b) (List.mem_cons_self ..)
    cases p <;> simp [isCtorPat] at hp; rfl
  | [(p, b)], [], _, _ => rfl
  | [(p, b)], d :: dr, hcs, hds => by
    have hp := hcs (p, b) (List.mem_cons_self ..)
    cases p with
    | dflt => simp [isCtorPat] at hp
    | ctor ci ps =>
      have h0 := dispatchAlts_take1_dflts tag w [] (d :: dr) (by intro _ h; cases h) hds
      dsimp only [List.cons_append, List.nil_append, List.take] at h0 ⊢
      conv => lhs; unfold dispatchAlts
      conv => rhs; unfold dispatchAlts
      rw [h0]
  | (p, b) :: c2 :: cr, ds, hcs, hds => by
    have hp := hcs (p, b) (List.mem_cons_self ..)
    cases p with
    | dflt => simp [isCtorPat] at hp
    | ctor ci ps =>
      have ih := dispatchAlts_take1_dflts tag w (c2 :: cr) ds
        (fun x hx => hcs x (List.mem_cons_of_mem _ hx)) hds
      dsimp only [List.cons_append] at ih ⊢
      conv => lhs; unfold dispatchAlts
      conv => rhs; unfold dispatchAlts
      simp only [ih]

private theorem left_op1_collapse {P : EnvPred} {n₁ n₂ : Nat}
    (t : Ty) {sig : List Ty} (code : OpCode sig [t]) (as₁ : List LArg)
    (hex : ∀ (xs : Tup Val sig) (post : Tup Val [t] → Prop),
      code.wp xs post → ∃ val, post (val, ()))
    {k₁ : LArg → LM LExpr} {act₂ : LM LExpr}
    (hk : LMSim true (P.pushVar1 n₁ t) (n₁ + 1) n₂ (k₁ (.var n₁ t)) act₂) :
    LMSim true P n₁ n₂ (LeanLCNF.op1 t code as₁ k₁) act₂ := by
  intro n₁' e₁ h; dsimp only [LeanLCNF.op1] at h
  rw [lm_bind_run] at h; rcases h with ⟨v₁, m₁, hv₁, h1⟩
  rw [freshVar_run, Except.ok.injEq, Prod.mk.injEq] at hv₁; rcases hv₁ with ⟨rfl, rfl⟩
  rw [lm_bind_run] at h1; rcases h1 with ⟨body₁, q₁, hbody₁, hpure⟩
  rw [lm_pure_run, Except.ok.injEq, Prod.mk.injEq] at hpure; rcases hpure with ⟨rfl, rfl⟩
  obtain ⟨hq₁, e₂, n₂', hrun₂, hle₂, hwpk⟩ := hk hbody₁
  refine ⟨Nat.le_trans (Nat.le_succ _) hq₁, e₂, n₂', hrun₂, hle₂, ?_⟩
  intro Γ _ Q X ρ₁ J₁ ρ₂ J₂ m hnp hp ⟨_, xs, _, hop⟩
  obtain ⟨val, hval⟩ := hex xs _ hop
  exact hwpk Γ Q X (ρ₁.set n₁ t val) J₁ ρ₂ J₂ m hnp ⟨ρ₁, val, hp, rfl⟩ hval

private theorem left_loadAt_collapse {P : EnvPred} {n₁ n₂ : Nat}
    (t : Ty) (x₁ : LArg) (off : Nat) {k₁ : LArg → LM LExpr} {act₂ : LM LExpr}
    (hk : ∀ (P' : EnvPred) (m₁ : Nat) (r₁ : LArg), n₁ ≤ m₁ →
      (∀ {a b}, ArgSim P n₁ n₂ a b → ArgSim P' m₁ n₂ a b) →
      (∀ {ts a b}, LblSim P n₁ n₂ ts a b → LblSim P' m₁ n₂ ts a b) →
      LMSim true P' m₁ n₂ (k₁ r₁) act₂) :
    LMSim true P n₁ n₂ (loadAt t x₁ off k₁) act₂ := by
  have hLoad : ∀ (P₀ : EnvPred) (s₁ : Nat) (a₁ : LArg), n₁ ≤ s₁ →
      (∀ {a b}, ArgSim P n₁ n₂ a b → ArgSim P₀ s₁ n₂ a b) →
      (∀ {ts a b}, LblSim P n₁ n₂ ts a b → LblSim P₀ s₁ n₂ ts a b) →
      LMSim true P₀ s₁ n₂ (do let v ← freshVar t; pure (.load t a₁ v (← k₁ (vArg v)))) act₂ := by
    intro P₀ s₁ a₁ hs₁ hA₀ hL₀ n₁' e₁ h
    rw [lm_bind_run] at h; rcases h with ⟨v₁, m₁, hv₁, h1⟩
    rw [freshVar_run, Except.ok.injEq, Prod.mk.injEq] at hv₁; rcases hv₁ with ⟨rfl, rfl⟩
    rw [lm_bind_run] at h1; rcases h1 with ⟨body₁, q₁, hbody₁, hpure⟩
    rw [lm_pure_run, Except.ok.injEq, Prod.mk.injEq] at hpure; rcases hpure with ⟨rfl, rfl⟩
    obtain ⟨hq₁, e₂, n₂', hrun₂, hle₂, hwpk⟩ :=
      hk (P₀.pushVar1 s₁ t) (s₁ + 1) (.var s₁ t) (Nat.le_trans hs₁ (Nat.le_succ _))
        (fun h => (hA₀ h).pushVar1_old) (fun h => (hL₀ h).pushVar1_old (t := t)) hbody₁
    refine ⟨Nat.le_trans (Nat.le_succ _) hq₁, e₂, n₂', hrun₂, hle₂, ?_⟩
    intro Γ _ Q X ρ₁ J₁ ρ₂ J₂ m hnp hp ⟨_, _, _, val, _, hwpb⟩
    exact hwpk Γ Q X (ρ₁.set s₁ t val) J₁ ρ₂ J₂ m hnp ⟨ρ₁, val, hp, rfl⟩ hwpb
  intro n₁' e₁ h; dsimp only [loadAt, addrOf] at h
  by_cases h0 : (off == 0) = true
  · simp only [h0, ↓reduceIte] at h
    exact hLoad P n₁ x₁ (Nat.le_refl _) (fun h => h) (fun h => h) h
  · simp only [h0, Bool.false_eq_true, ↓reduceIte] at h
    exact left_op1_collapse i64 (.add i64) [x₁, imm64 off] (fun ⟨_, _, ()⟩ _ hp => ⟨_, hp⟩)
      (hLoad (P.pushVar1 n₁ i64) (n₁ + 1) (.var n₁ i64) (Nat.le_succ _)
        (fun h => h.pushVar1_old) (fun h => h.pushVar1_old (t := i64))) h

private theorem dispatchAlts_all_sim (tag₁ : LArg) (w : Nat) {act₂ : LM LExpr} :
    ∀ (s₁ : List (LcPat × LM LExpr)) {P : EnvPred} {n₁ n₂ : Nat},
      s₁ ≠ [] →
      (∀ z ∈ s₁, ∀ (P' : EnvPred) (m₁ : Nat), n₁ ≤ m₁ →
        (∀ {a b}, ArgSim P n₁ n₂ a b → ArgSim P' m₁ n₂ a b) →
        (∀ {ts a b}, LblSim P n₁ n₂ ts a b → LblSim P' m₁ n₂ ts a b) →
        LMSim true P' m₁ n₂ z.2 act₂) →
      LMSim true P n₁ n₂ (dispatchAlts tag₁ w s₁) act₂
  | [], _, _, _, hne, _ => False.elim (hne rfl)
  | [(p, b₁)], P, n₁, n₂, _, hall =>
    hall (p, b₁) (List.mem_singleton_self _) P n₁ (Nat.le_refl _) (fun h => h) (fun h => h)
  | (.dflt, b₁) :: _ :: _, P, n₁, n₂, _, hall =>
    hall (.dflt, b₁) (List.mem_cons_self ..) P n₁ (Nat.le_refl _) (fun h => h) (fun h => h)
  | (.ctor ci ps, b₁) :: q :: r, P, n₁, n₂, _, hall => by
    dsimp only [dispatchAlts]; unfold cmpOp
    refine left_op1_collapse .bool (sig := [.bits w, .bits w]) _ [tag₁, imm w ci]
      (fun ⟨_, _, ()⟩ _ hp => ⟨_, hp⟩) ?_
    intro n₁' e₁ h
    rw [lm_bind_run] at h; rcases h with ⟨eb₁, m₁, hb₁, h1⟩
    rw [lm_bind_run] at h1; rcases h1 with ⟨er₁, q₁, hr₁, hpure⟩
    rw [lm_pure_run, Except.ok.injEq, Prod.mk.injEq] at hpure; rcases hpure with ⟨rfl, rfl⟩
    let P₁ := P.pushVar1 n₁ .bool
    obtain ⟨hm₁, e₂, n₂', hrun₂, hle₂, hwpB⟩ :=
      hall (.ctor ci ps, b₁) (List.mem_cons_self ..) P₁ (n₁ + 1) (Nat.le_succ _)
        (fun h => h.pushVar1_old) (fun h => h.pushVar1_old (t := .bool)) hb₁
    obtain ⟨hq₁, e₂', _, hrun₂', _, hwpR⟩ :=
      dispatchAlts_all_sim (tag₁ := tag₁) (w := w) (act₂ := act₂)
        (q :: r) (P := P₁) (n₁ := m₁) (n₂ := n₂) (by simp)
        (fun z hz P' m' hm' hA hL =>
          hall z (List.mem_cons_of_mem _ hz) P' m' (by omega)
            (fun h => hA ((h.pushVar1_old (t := .bool)).mono hm₁ (Nat.le_refl _)
              fun _ _ _ _ hp => hp))
            (fun h => hL ((h.pushVar1_old (t := .bool)).mono hm₁ (Nat.le_refl _)
              fun _ _ _ _ hp => hp))) hr₁
    rw [hrun₂] at hrun₂'; injection hrun₂' with hp; rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
    refine ⟨Nat.le_trans hm₁ hq₁, e₂, n₂', hrun₂, hle₂, ?_⟩
    intro Γ _ Q X ρ₁ J₁ ρ₂ J₂ m hnp hp₁ ⟨b, _, htb, hfb⟩
    cases b
    · exact hwpR Γ Q X ρ₁ J₁ ρ₂ J₂ m hnp hp₁ (hfb rfl)
    · exact hwpB Γ Q X ρ₁ J₁ ρ₂ J₂ m hnp hp₁ (htb rfl)

private theorem dispatchAlts_witness_sim (tag₁ : LArg) (w : Nat) {rt₂ : LArg} {act₂ : LM LExpr} :
    ∀ (cs ds : List (LcPat × LM LExpr)) {P : EnvPred} {n₁ n₂ : Nat},
      (∀ p ∈ cs, isCtorPat p.1 = true) → ds.length ≤ 1 →
      (∃ z ∈ cs ++ ds, ∀ (P' : EnvPred) (m₁ : Nat), n₁ ≤ m₁ →
        (∀ {a b}, ArgSim P n₁ n₂ a b → ArgSim P' m₁ n₂ a b) →
        (∀ {ts a b}, LblSim P n₁ n₂ ts a b → LblSim P' m₁ n₂ ts a b) →
        LMSim true P' m₁ n₂ z.2 act₂) →
      (∀ z ∈ cs ++ ds,
        (∀ (P' : EnvPred) (m₁ : Nat), n₁ ≤ m₁ →
          (∀ {a b}, ArgSim P n₁ n₂ a b → ArgSim P' m₁ n₂ a b) →
          (∀ {ts a b}, LblSim P n₁ n₂ ts a b → LblSim P' m₁ n₂ ts a b) →
          LMSim true P' m₁ n₂ z.2 act₂) ∨
        (∀ (P' : EnvPred) (m₁ : Nat), n₁ ≤ m₁ →
          (∀ {a b}, ArgSim P n₁ n₂ a b → ArgSim P' m₁ n₂ a b) →
          (∀ {ts a b}, LblSim P n₁ n₂ ts a b → LblSim P' m₁ n₂ ts a b) →
          LMSim true P' m₁ n₂ z.2
            (pure (.exit "lcnf_panic" [i64, i64] [rt₂, imm64 panicUnreachable])))) →
      LMSim true P n₁ n₂ (dispatchAlts tag₁ w (cs ++ ds)) act₂ := by
  intro cs ds P n₁ n₂ hcs hds ⟨zw, hzw_mem, hzw⟩ hall
  have hne : cs ++ ds ≠ [] := by intro heq; rw [heq] at hzw_mem; cases hzw_mem
  have hmono : ∀ z ∈ cs ++ ds, ∀ m₁ m₁' e, n₁ ≤ m₁ → z.2.run m₁ = .ok (e, m₁') → m₁ ≤ m₁' := by
    intro z hz m₁ m₁' e hm₁ hrun
    rcases hall z hz with h1 | h2
    · exact (h1 P m₁ hm₁ (fun h => h.mono hm₁ (Nat.le_refl _) fun _ _ _ _ hp => hp)
        (fun h => h.mono hm₁ (Nat.le_refl _) fun _ _ _ _ hp => hp) hrun).1
    · exact (h2 P m₁ hm₁ (fun h => h.mono hm₁ (Nat.le_refl _) fun _ _ _ _ hp => hp)
        (fun h => h.mono hm₁ (Nat.le_refl _) fun _ _ _ _ hp => hp) hrun).1
  have hmem : ∀ (cs' : List (LcPat × LM LExpr)) {m₀ m' : Nat} {ed : LExpr},
      (∀ p ∈ cs', isCtorPat p.1 = true) → (∀ z ∈ cs' ++ ds, z ∈ cs ++ ds) → n₁ ≤ m₀ →
      (dispatchAlts tag₁ w (cs' ++ ds)).run m₀ = .ok (ed, m') →
      ∀ x ∈ cs' ++ ds, ∃ eb m₁ m₂, m₀ ≤ m₁ ∧ x.2.run m₁ = .ok (eb, m₂) := by
    intro cs'; induction cs' with
    | nil =>
      intro m₀ m' ed _ _ _ hrun x hx
      cases ds with
      | nil => cases hx
      | cons d dr =>
        cases dr with
        | nil =>
          simp only [List.nil_append, List.mem_singleton] at hrun hx; subst hx
          exact ⟨ed, m₀, m', Nat.le_refl _, hrun⟩
        | cons _ _ => simp at hds
    | cons c1 cr ih =>
      intro m₀ m' ed hcs' hsub hm₀ hrun x hx
      rcases c1 with ⟨p, b⟩
      have hp := hcs' (p, b) (List.mem_cons_self ..)
      cases p with
      | dflt => simp [isCtorPat] at hp
      | ctor ci ps =>
        cases htail : cr ++ ds with
        | nil =>
          have hcr : cr = [] := (List.append_eq_nil_iff.mp htail).1
          have hds0 : ds = [] := (List.append_eq_nil_iff.mp htail).2
          subst hcr hds0
          simp only [List.append_nil, List.mem_singleton] at hrun hx; subst hx
          exact ⟨ed, m₀, m', Nat.le_refl _, hrun⟩
        | cons q r =>
          have hrun' :
              (dispatchAlts tag₁ w ((.ctor ci ps, b) :: q :: r)).run m₀ = .ok (ed, m') := by
            simpa [List.cons_append, htail] using hrun
          dsimp only [dispatchAlts, cmpOp, LeanLCNF.op1] at hrun'
          rw [lm_bind_run] at hrun'; rcases hrun' with ⟨_, s₁, hfv, hr1⟩
          rw [freshVar_run, Except.ok.injEq, Prod.mk.injEq] at hfv; rcases hfv with ⟨rfl, rfl⟩
          rw [lm_bind_run] at hr1; rcases hr1 with ⟨_, _, hr2, _⟩
          rw [lm_bind_run] at hr2; rcases hr2 with ⟨eb₁, q₁, hb, hr3⟩
          rw [lm_bind_run] at hr3; rcases hr3 with ⟨ed₂, q₂, hrd, _⟩
          have hbq : m₀ + 1 ≤ q₁ :=
            hmono (.ctor ci ps, b) (hsub _ (List.mem_cons_self ..)) (m₀ + 1) q₁ eb₁ (by omega) hb
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact ⟨eb₁, m₀ + 1, q₁, Nat.le_succ _, hb⟩
          · rw [← htail] at hrd
            obtain ⟨eb, m₁, m₂, hm₁, hrx⟩ := ih (fun y hy => hcs' y (List.mem_cons_of_mem _ hy))
              (fun y hy => hsub y (List.mem_cons_of_mem _ hy)) (by omega) hrd x hx'
            exact ⟨eb, m₁, m₂, by omega, hrx⟩
  intro n₁' e₁ hrun
  obtain ⟨ew, mw₁, mw₂, hmw, hrw⟩ := hmem cs hcs (fun _ h => h) (Nat.le_refl _) hrun zw hzw_mem
  obtain ⟨_, e₂, n₂', hrun₂, hle₂, _⟩ :=
    hzw P mw₁ hmw (fun h => h.mono hmw (Nat.le_refl _) fun _ _ _ _ hp => hp)
      (fun h => h.mono hmw (Nat.le_refl _) fun _ _ _ _ hp => hp) hrw
  refine dispatchAlts_all_sim tag₁ w (cs ++ ds) hne (fun z hz P' m₁ hm₁ hA hL => ?_) hrun
  rcases hall z hz with h1 | h2
  · exact h1 P' m₁ hm₁ hA hL
  · exact LMSim.of_unreach_sim (h2 P' m₁ hm₁ hA hL) hrun₂ hle₂

private theorem lowerCases_collapse_sim {P : EnvPred} {n₁ n₂ : Nat}
    (c₁ : LCtx) (x : Nat) (alts₁ : List (LcPat × LM LExpr)) {rt₂ : LArg} {act₂ : LM LExpr}
    (hwit : ∃ z ∈ (alts₁.filter fun p => isCtorPat p.1) ++
        ((alts₁.filter fun p => !isCtorPat p.1).take 1),
      ∀ (P' : EnvPred) (m₁ : Nat), n₁ ≤ m₁ →
        (∀ {a b}, ArgSim P n₁ n₂ a b → ArgSim P' m₁ n₂ a b) →
        (∀ {ts a b}, LblSim P n₁ n₂ ts a b → LblSim P' m₁ n₂ ts a b) →
        LMSim true P' m₁ n₂ z.2 act₂)
    (hall : ∀ z ∈ (alts₁.filter fun p => isCtorPat p.1) ++
        ((alts₁.filter fun p => !isCtorPat p.1).take 1),
      (∀ (P' : EnvPred) (m₁ : Nat), n₁ ≤ m₁ →
        (∀ {a b}, ArgSim P n₁ n₂ a b → ArgSim P' m₁ n₂ a b) →
        (∀ {ts a b}, LblSim P n₁ n₂ ts a b → LblSim P' m₁ n₂ ts a b) →
        LMSim true P' m₁ n₂ z.2 act₂) ∨
      (∀ (P' : EnvPred) (m₁ : Nat), n₁ ≤ m₁ →
        (∀ {a b}, ArgSim P n₁ n₂ a b → ArgSim P' m₁ n₂ a b) →
        (∀ {ts a b}, LblSim P n₁ n₂ ts a b → LblSim P' m₁ n₂ ts a b) →
        LMSim true P' m₁ n₂ z.2
          (pure (.exit "lcnf_panic" [i64, i64] [rt₂, imm64 panicUnreachable])))) :
    LMSim true P n₁ n₂ (lowerCases c₁ x alts₁) act₂ := by
  rw [lowerCases_eq]
  cases hlu : c₁.vars.lookup x with
  | none => dsimp only [LCtx.var]; rw [hlu]; dsimp only [LeanLCNF.lfail]; intro _ _ h; cases h
  | some p =>
    rcases p with ⟨xa₁, xt⟩
    have hvx : (c₁.var x) = pure (xa₁, xt) := by dsimp only [LCtx.var]; rw [hlu]
    rw [hvx, pure_bind]; dsimp only
    let cs := alts₁.filter fun p => isCtorPat p.1
    let ds := alts₁.filter fun p => !isCtorPat p.1
    have hcs : ∀ p ∈ cs, isCtorPat p.1 = true := by
      intro p hp; simpa [cs, List.mem_filter] using (List.mem_filter.mp hp).2
    have hds : ∀ p ∈ ds, isCtorPat p.1 = false := by
      intro p hp; have h := (List.mem_filter.mp hp).2; simpa [Bool.not_eq_true'] using h
    have hds1 : (ds.take 1).length ≤ 1 := by rw [List.length_take]; exact Nat.min_le_left 1 _
    have hDisp : ∀ (P' : EnvPred) (m₁ : Nat) (t₁ : LArg) (w : Nat), n₁ ≤ m₁ →
        (∀ {a b}, ArgSim P n₁ n₂ a b → ArgSim P' m₁ n₂ a b) →
        (∀ {ts a b}, LblSim P n₁ n₂ ts a b → LblSim P' m₁ n₂ ts a b) →
        LMSim true P' m₁ n₂ (dispatchAlts t₁ w (cs ++ ds)) act₂ := by
      intro P' m₁ t₁ w hm₁ hA hL
      rw [dispatchAlts_take1_dflts t₁ w cs ds hcs hds]
      rcases hwit with ⟨zw, hzw_mem, hzw⟩
      exact dispatchAlts_witness_sim t₁ w cs (ds.take 1) hcs hds1
        ⟨zw, hzw_mem, fun P'' q₁ hq₁ hA' hL' =>
          hzw P'' q₁ (Nat.le_trans hm₁ hq₁) (fun h => hA' (hA h)) (fun h => hL' (hL h))⟩
        (fun z hz => (hall z hz).imp
          (fun h1 P'' q₁ hq₁ hA' hL' =>
            h1 P'' q₁ (Nat.le_trans hm₁ hq₁) (fun h => hA' (hA h)) (fun h => hL' (hL h)))
          (fun h2 P'' q₁ hq₁ hA' hL' =>
            h2 P'' q₁ (Nat.le_trans hm₁ hq₁) (fun h => hA' (hA h)) (fun h => hL' (hL h))))
    change LMSim true P n₁ n₂ (lowerCasesBody xa₁ xt (cs ++ ds)) act₂
    intro end₁₀ eOut₁₀ hrun₀
    rcases hsort : cs ++ ds with _ | ⟨⟨pa₁, ba₁⟩, _ | ⟨b₁, r₁⟩⟩
    · rcases hwit with ⟨zw, hzw_mem, _⟩
      have hcs0 : cs = [] := (List.append_eq_nil_iff.mp hsort).1
      have hds0 : ds = [] := (List.append_eq_nil_iff.mp hsort).2
      change zw ∈ cs ++ ds.take 1 at hzw_mem
      rw [hcs0, hds0] at hzw_mem; cases hzw_mem
    · have htake : cs ++ ds.take 1 = [(pa₁, ba₁)] := by
        cases hcs_c : cs with
        | nil =>
          rw [hcs_c] at hsort; simp only [List.nil_append] at hsort ⊢; rw [hsort]; rfl
        | cons c0 cr =>
          rw [hcs_c, List.cons_append, List.cons.injEq] at hsort
          rcases hsort with ⟨rfl, hnil⟩
          rw [(List.append_eq_nil_iff.mp hnil).1, (List.append_eq_nil_iff.mp hnil).2]; rfl
      rcases hwit with ⟨zw, hzw_mem, hzw⟩
      change zw ∈ cs ++ ds.take 1 at hzw_mem
      rw [htake, List.mem_singleton] at hzw_mem; subst hzw_mem
      rw [hsort] at hrun₀; dsimp only [lowerCasesBody] at hrun₀
      exact hzw P n₁ (Nat.le_refl _) (fun h => h) (fun h => h) hrun₀
    · rw [hsort] at hrun₀; dsimp only [lowerCasesBody] at hrun₀
      have hDisp' : ∀ (P' : EnvPred) (m₁ : Nat) (t₁ : LArg) (w : Nat), n₁ ≤ m₁ →
          (∀ {a b}, ArgSim P n₁ n₂ a b → ArgSim P' m₁ n₂ a b) →
          (∀ {ts a b}, LblSim P n₁ n₂ ts a b → LblSim P' m₁ n₂ ts a b) →
          LMSim true P' m₁ n₂ (dispatchAlts t₁ w ((pa₁, ba₁) :: b₁ :: r₁)) act₂ := by
        rw [← hsort]; exact hDisp
      revert end₁₀ eOut₁₀ hrun₀
      change LMSim true P n₁ n₂
        (if xt.isScalar then dispatchAlts xa₁ xt.width ((pa₁, ba₁) :: b₁ :: r₁)
         else if xt == LcTy.object then loadAt i8 xa₁ 7 fun t =>
           dispatchAlts t 8 ((pa₁, ba₁) :: b₁ :: r₁)
         else if xt == LcTy.tagged then lshr64 xa₁ (imm64 1) fun t =>
           dispatchAlts t 64 ((pa₁, ba₁) :: b₁ :: r₁)
         else isScalarObj xa₁ fun s =>
           withJoin1 i64 (fun t => dispatchAlts t 64 ((pa₁, ba₁) :: b₁ :: r₁)) fun j => do
             let ptr ← loadAt i8 xa₁ 7 fun t8 => convW 8 64 t8 fun t => pure (j t)
             let sc ← lshr64 xa₁ (imm64 1) fun t => pure (j t)
             pure (.jnz s sc ptr)) act₂
      split
      · exact hDisp' P n₁ xa₁ xt.width (Nat.le_refl _) (fun h => h) (fun h => h)
      · split
        · exact left_loadAt_collapse i8 xa₁ 7 fun P' m₁ t₁ hm₁ hA hL => hDisp' P' m₁ t₁ 8 hm₁ hA hL
        · split
          · exact left_op1_collapse i64 (.lshr i64) [xa₁, imm64 1] (fun ⟨_, _, ()⟩ _ hp => ⟨_, hp⟩)
              (hDisp' (P.pushVar1 n₁ i64) (n₁ + 1) (.var n₁ i64) 64 (Nat.le_succ _)
                (fun h => h.pushVar1_old) (fun h => h.pushVar1_old (t := i64)))
          · dsimp only [isScalarObj, withJoin1, withJoin]; unfold and64
            refine left_op1_collapse i64 (.and i64) [xa₁, imm64 1]
              (fun ⟨_, _, ()⟩ _ hp => ⟨_, hp⟩) ?_
            unfold cmpOp
            refine left_op1_collapse .bool (sig := [i64, i64]) _ [_, imm64 0]
              (fun ⟨_, _, ()⟩ _ hp => ⟨_, hp⟩) ?_
            intro end₁ eOut₁ hrun
            rw [lm_bind_run] at hrun; rcases hrun with ⟨lbl₁, s₁, hlbl, hr1⟩
            rw [fresh_run, Except.ok.injEq, Prod.mk.injEq] at hlbl; rcases hlbl with ⟨rfl, rfl⟩
            rw [lm_bind_run] at hr1; rcases hr1 with ⟨pvs₁, s₂, hpvs, hr2⟩
            rw [mapM_freshVar_run, Except.ok.injEq, Prod.mk.injEq] at hpvs
            rcases hpvs with ⟨rfl, rfl⟩
            rw [lm_bind_run] at hr2; rcases hr2 with ⟨blk₁, q₁, hblk₁, hr3⟩
            rw [lm_bind_run] at hr3; rcases hr3 with ⟨body₁, end₁', hbody₁, hpure⟩
            rw [lm_pure_run, Except.ok.injEq, Prod.mk.injEq] at hpure; rcases hpure with ⟨rfl, rfl⟩
            let P₂ := ((P.pushVar1 n₁ i64).pushVar1 (n₁ + 1) .bool).pushLbl1 (n₁ + 2) [i64]
            let P₃ := P₂.pushVar1 (n₁ + 3) i64
            dsimp only [mkFreshVars, List.map, vArg, List.length] at hblk₁
            obtain ⟨hq₁, e₂, n₂', hrun₂, hle₂, hwpBlk⟩ :=
              hDisp' P₃ (n₁ + 2 + 1 + 1) (.var (n₁ + 3) i64) 64 (by omega)
                (fun h => h.pushVar1_old.pushVar1_old.pushLbl1_old.pushVar1_old)
                (fun h => (((h.pushVar1_old (t := i64)).pushVar1_old
                  (t := .bool)).pushLbl1_old).pushVar1_old (t := i64)) hblk₁
            rw [lm_bind_run] at hbody₁; rcases hbody₁ with ⟨ptr₁, u₁, hptr₁, hbody₂⟩
            rw [lm_bind_run] at hbody₂; rcases hbody₂ with ⟨sc₁, v₁, hsc₁, hbp⟩
            rw [lm_pure_run, Except.ok.injEq, Prod.mk.injEq] at hbp; rcases hbp with ⟨rfl, rfl⟩
            simp only [loadAt, addrOf, add64, convW, lshr64, LeanLCNF.op1, freshVar, fresh,
              StateT.run, Bind.bind, StateT.bind, Except.bind, Pure.pure, StateT.pure, Except.pure,
              modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
              show (7 == 0) = false by decide, show (8 == 64) = false by decide,
              show (8 < 64) by decide, Bool.false_eq_true, ↓reduceIte,
              Except.ok.injEq, Prod.mk.injEq] at hptr₁ hsc₁
            rcases hptr₁ with ⟨rfl, rfl⟩; rcases hsc₁ with ⟨rfl, rfl⟩
            refine ⟨by omega, e₂, n₂', hrun₂, hle₂, ?_⟩
            intro Γ _ Q X ρ₁ J₁ ρ₂ J₂ m hnp hp12 hwpG
            let K₁ : Cont [i64] := fun _ m' => LExpr.wp Γ Q X e₂ ρ₂ J₂ m'
            dsimp only [LExpr.wp, LExpr.closed, lBlockSig, lBlockIds, List.map, JEnv.bind,
              mkFreshVars, VEnv.bind] at hwpG
            have hcl : ∀ (xs : Tup Val [i64]) (m' : Mem 64),
                LExpr.wp Γ Q X blk₁ (ρ₁.set (n₁ + 3) i64 xs.1) (J₁.set (n₁ + 2) [i64] K₁) m' →
                K₁ xs m' := fun ⟨tv, ()⟩ m' hwb =>
              hwpBlk Γ Q X (ρ₁.set (n₁ + 3) i64 tv) (J₁.set (n₁ + 2) [i64] K₁) ρ₂ J₂ m' hnp
                ⟨ρ₁, tv, ⟨J₁, K₁, hp12, rfl⟩, rfl⟩ hwb
            rcases hwpG (K₁, ()) ⟨hcl, trivial⟩ with ⟨b, _, htb, hfb⟩
            cases b
            · rcases hfb rfl with ⟨_, _, _, hadd⟩
              rcases hadd with ⟨_, _, _, _, _, ⟨_, _, _, _, hzext⟩⟩
              rcases hzext with ⟨k, xs, hget, _, hk⟩
              rw [jenv_get_set_self] at hget; injection hget with hkeq; subst hkeq; exact hk
            · rcases htb rfl with ⟨_, _, _, hsh⟩
              rcases hsh with ⟨k, xs, hget, _, hk⟩
              rw [jenv_get_set_self] at hget; injection hget with hkeq; subst hkeq; exact hk

private theorem eq_unreach_of_isUnreachCode {c : LcCode} (h : isUnreachCode c = true) :
    c = .unreach := by cases c <;> first | rfl | cases h

private theorem casesOptAlts_eq_map :
    ∀ (alts : List (LcPat × LcCode)),
      casesOptAlts alts = alts.map fun p => (p.1, casesOpt p.2)
  | [] => rfl
  | (_, _) :: rest => by simp [casesOptAlts, casesOptAlts_eq_map rest]

private theorem lowerAlts_eq_map (env : LEnv) (c : LCtx) :
    ∀ (alts : List (LcPat × LcCode)),
      lowerAlts env c alts = alts.map fun p => (p.1, lowerCode env c p.2)
  | [] => rfl
  | (_, _) :: rest => by simp [lowerAlts, lowerAlts_eq_map env c rest]

private theorem filter_map_fst {α β : Type} (f : LcPat → Bool) (g : α → β) :
    ∀ (xs : List (LcPat × α)),
      (xs.map fun p => (p.1, g p.2)).filter (fun p => f p.1) =
        (xs.filter fun p => f p.1).map fun p => (p.1, g p.2)
  | [] => rfl
  | (p, _) :: rest => by
    dsimp only [List.map, List.filter]
    cases f p <;> simp [filter_map_fst f g rest]

private theorem dispatchAlts_filter_live_sim (env : LEnv) (w : Nat) :
    ∀ (cs₁ ds₁ : List (LcPat × LcCode)) {d : Bool} {P : EnvPred} {n₁ n₂ : Nat}
      {c₁ c₂ : LCtx} {tag₁ tag₂ : LArg},
      (∀ p ∈ cs₁, isCtorPat p.1 = true) →
      ds₁.length ≤ 1 → (∀ p ∈ ds₁, isCtorPat p.1 = false) →
      (((cs₁ ++ ds₁).map fun (p, b) => (p, casesOpt b)).filter fun p => !isUnreachCode p.2) ≠ [] →
      ArgSim P n₁ n₂ tag₁ tag₂ → LCtxSim d P n₁ n₂ c₁ c₂ →
      (∀ z ∈ cs₁ ++ ds₁, ∀ (P' : EnvPred) (m₁ m₂ : Nat), n₁ ≤ m₁ → n₂ ≤ m₂ →
        (∀ {a b}, ArgSim P n₁ n₂ a b → ArgSim P' m₁ m₂ a b) →
        (∀ {ts a b}, LblSim P n₁ n₂ ts a b → LblSim P' m₁ m₂ ts a b) →
        LMSim true P' m₁ m₂ (lowerCode env c₁ z.2) (lowerCode env c₂ (casesOpt z.2))) →
      LMSim true P n₁ n₂
        (dispatchAlts tag₁ w (lowerAlts env c₁ (cs₁ ++ ds₁)))
        (dispatchAlts tag₂ w (lowerAlts env c₂
          (((cs₁ ++ ds₁).map fun (p, b) => (p, casesOpt b)).filter fun p => !isUnreachCode p.2)))
  | [], ds₁, d, P, n₁, n₂, c₁, c₂, tag₁, tag₂, _, hds_len, _, hlive, _, _, hIH => by
    cases ds₁ with
    | nil => exact False.elim (hlive rfl)
    | cons d0 dr =>
      cases dr with
      | cons _ _ => simp at hds_len
      | nil =>
        rcases d0 with ⟨p, b⟩
        simp only [List.nil_append, List.map, List.filter] at hlive
        cases hu : !isUnreachCode (casesOpt b)
        · simp [hu] at hlive
        · refine LMSim.congr rfl
            (show dispatchAlts tag₂ w _ = lowerCode env c₂ (casesOpt b) by
              simp only [List.nil_append, List.map, List.filter, hu, lowerAlts, dispatchAlts]) ?_
          exact hIH (p, b) (by simp) P n₁ n₂ (Nat.le_refl _) (Nat.le_refl _)
            (fun h => h) (fun h => h)
  | (p, b) :: cr, ds₁, d, P, n₁, n₂, c₁, c₂, tag₁, tag₂, hcs, hds_len, hds, hlive,
      htag, hc, hIH => by
    have hp := hcs (p, b) (List.mem_cons_self ..)
    cases p with
    | dflt => simp [isCtorPat] at hp
    | ctor ci ps =>
      let tail₁ := cr ++ ds₁
      let liveTail := (tail₁.map fun (p, b) => (p, casesOpt b)).filter fun p => !isUnreachCode p.2
      simp only [List.cons_append, List.map, List.filter] at hlive
      cases hu : isUnreachCode (casesOpt b)
      · cases hlt : liveTail with
        | nil =>
          have hlhs : dispatchAlts tag₁ w (lowerAlts env c₁ (((.ctor ci ps, b) :: cr) ++ ds₁)) =
              dispatchAlts tag₁ w
                ((((.ctor ci ps, b) :: cr).map fun p => (p.1, lowerCode env c₁ p.2)) ++
                 (ds₁.map fun p => (p.1, lowerCode env c₁ p.2))) := by
            rw [lowerAlts_eq_map, List.map_append]
          have hrhs : dispatchAlts tag₂ w (lowerAlts env c₂
              (((((.ctor ci ps, b) :: cr) ++ ds₁).map fun (p, b) => (p, casesOpt b)).filter
                fun p => !isUnreachCode p.2)) = lowerCode env c₂ (casesOpt b) := by
            simp only [List.cons_append, List.map, List.filter, hu, Bool.not_false]
            change dispatchAlts tag₂ w
              (lowerAlts env c₂ ((.ctor ci ps, casesOpt b) :: liveTail)) = _
            rw [hlt]; rfl
          refine LMSim.congr hlhs hrhs ?_
          have hcs_map : ∀ q ∈ ((.ctor ci ps, b) :: cr).map
              (fun p => (p.1, lowerCode env c₁ p.2)), isCtorPat q.1 = true := by
            intro q hq; rcases List.mem_map.mp hq with ⟨⟨qp, qb⟩, hqm, rfl⟩
            exact hcs (qp, qb) hqm
          have hds_map : (ds₁.map fun p => (p.1, lowerCode env c₁ p.2)).length ≤ 1 := by
            simpa using hds_len
          apply dispatchAlts_witness_sim (rt₂ := c₂.rt) tag₁ w _ _ hcs_map hds_map
            ⟨(.ctor ci ps, lowerCode env c₁ b), by simp,
             fun P' m₁ hm₁ hA hL =>
              hIH (.ctor ci ps, b) (List.mem_cons_self ..) P' m₁ n₂ hm₁ (Nat.le_refl _) hA hL⟩
          intro z hz
          rw [← List.map_append] at hz
          rcases List.mem_map.mp hz with ⟨⟨zp, zb⟩, hzm, rfl⟩
          rcases List.mem_cons.mp hzm with hhead | htail
          · injection hhead with _ hzb; rw [hzb]
            exact Or.inl fun P' m₁ hm₁ hA hL =>
              hIH (.ctor ci ps, b) (List.mem_cons_self ..) P' m₁ n₂ hm₁ (Nat.le_refl _) hA hL
          · right
            have hzu : isUnreachCode (casesOpt zb) = true := by
              cases hzu' : isUnreachCode (casesOpt zb)
              · have hmem : (zp, casesOpt zb) ∈ liveTail :=
                  List.mem_filter.mpr ⟨List.mem_map.mpr ⟨(zp, zb), htail, rfl⟩, by simp [hzu']⟩
                rw [hlt] at hmem; cases hmem
              · rfl
            intro P' m₁ hm₁ hA hL
            have hsim : LMSim true P' m₁ n₂ (lowerCode env c₁ zb)
                (lowerCode env c₂ (casesOpt zb)) :=
              hIH (zp, zb) (List.mem_cons_of_mem _ htail) P' m₁ n₂ hm₁ (Nat.le_refl _) hA hL
            have hunr : lowerCode env c₂ .unreach =
                pure (.exit "lcnf_panic" [i64, i64] [c₂.rt, imm64 panicUnreachable]) := by
              unfold lowerCode; rfl
            rw [eq_unreach_of_isUnreachCode hzu, hunr] at hsim; exact fun {_ _} h => hsim h
        | cons lq lr =>
          have htail_ne : tail₁ ≠ [] := by
            intro hnil; simp [liveTail, hnil] at hlt
          cases htail_eq : tail₁ with
          | nil => exact False.elim (htail_ne htail_eq)
          | cons tq tr =>
            have hlhs : dispatchAlts tag₁ w (lowerAlts env c₁ (((.ctor ci ps, b) :: cr) ++ ds₁)) =
                cmpOp .eq w tag₁ (imm w ci) (fun e => do
                  pure (.jnz e (← lowerCode env c₁ b) (← dispatchAlts tag₁ w
                    (lowerAlts env c₁ (tq :: tr))))) := by
              dsimp only [tail₁] at htail_eq
              simp only [List.cons_append, htail_eq, lowerAlts]; rfl
            have hrhs : dispatchAlts tag₂ w (lowerAlts env c₂
                (((((.ctor ci ps, b) :: cr) ++ ds₁).map fun (p, b) => (p, casesOpt b)).filter
                  fun p => !isUnreachCode p.2)) =
                cmpOp .eq w tag₂ (imm w ci) (fun e => do
                  pure (.jnz e (← lowerCode env c₂ (casesOpt b)) (← dispatchAlts tag₂ w
                    (lowerAlts env c₂ (lq :: lr))))) := by
              simp only [List.cons_append, List.map, List.filter, hu, Bool.not_false]
              change dispatchAlts tag₂ w (lowerAlts env c₂
                ((.ctor ci ps, casesOpt b) :: liveTail)) = _
              rw [hlt]; rfl
            refine LMSim.congr hlhs hrhs ?_
            apply cmpOp_sim .eq w htag (imm_sim ..); intro P₁ m₁ m₂ e₁ e₂ hm₁ hm₂ hA₁ hL₁ he
            apply LMSim.bind_jnz he
            · exact hIH (.ctor ci ps, b) (List.mem_cons_self ..) P₁ m₁ m₂ hm₁ hm₂ hA₁ hL₁
            · intro u₁ u₂ hu₁ hu₂
              have hne_tail : (((cr ++ ds₁).map fun (p, b) => (p, casesOpt b)).filter
                  fun p => !isUnreachCode p.2) ≠ [] := by
                change liveTail ≠ []; rw [hlt]; simp
              have hIH_tail : LMSim true P₁ u₁ u₂
                  (dispatchAlts tag₁ w (lowerAlts env c₁ (cr ++ ds₁)))
                  (dispatchAlts tag₂ w (lowerAlts env c₂
                    (((cr ++ ds₁).map fun (p, b) => (p, casesOpt b)).filter
                      fun p => !isUnreachCode p.2))) :=
                dispatchAlts_filter_live_sim env w cr ds₁
                  (P := P₁) (n₁ := u₁) (n₂ := u₂) (c₁ := c₁) (c₂ := c₂)
                  (tag₁ := tag₁) (tag₂ := tag₂)
                  (fun q hq => hcs q (List.mem_cons_of_mem _ hq)) hds_len hds hne_tail
                  ((hA₁ htag).mono hu₁ hu₂ fun _ _ _ _ hp => hp)
                  (hc.lift (fun h => (hA₁ h).mono hu₁ hu₂ fun _ _ _ _ hp => hp)
                    (fun h => (hL₁ h).mono hu₁ hu₂ fun _ _ _ _ hp => hp))
                  (fun z hz P' m₁' m₂' hm₁' hm₂' hA' hL' =>
                    hIH z (List.mem_cons_of_mem _ hz) P' m₁' m₂' (by omega) (by omega)
                      (fun h => hA' ((hA₁ h).mono hu₁ hu₂ fun _ _ _ _ hp => hp))
                      (fun h => hL' ((hL₁ h).mono hu₁ hu₂ fun _ _ _ _ hp => hp)))
              have hte1 : dispatchAlts tag₁ w (lowerAlts env c₁ (cr ++ ds₁)) =
                  dispatchAlts tag₁ w (lowerAlts env c₁ (tq :: tr)) := by
                dsimp only [tail₁] at htail_eq; rw [htail_eq]
              have hte2 : dispatchAlts tag₂ w (lowerAlts env c₂
                  (((cr ++ ds₁).map fun (p, b) => (p, casesOpt b)).filter
                    fun p => !isUnreachCode p.2)) =
                  dispatchAlts tag₂ w (lowerAlts env c₂ (lq :: lr)) := by
                change dispatchAlts tag₂ w (lowerAlts env c₂ liveTail) = _; rw [hlt]
              apply LMSim.congr hte1.symm hte2.symm; exact hIH_tail
      · simp only [hu, Bool.not_true] at hlive
        have htail_ne : tail₁ ≠ [] := by
          intro hnil; simp [tail₁] at hnil
          simp [hnil.1, hnil.2] at hlive
        cases htail_eq : tail₁ with
        | nil => exact False.elim (htail_ne htail_eq)
        | cons tq tr =>
          have hlhs : dispatchAlts tag₁ w (lowerAlts env c₁ (((.ctor ci ps, b) :: cr) ++ ds₁)) =
              cmpOp .eq w tag₁ (imm w ci) (fun e => do
                pure (.jnz e (← lowerCode env c₁ b) (← dispatchAlts tag₁ w
                  (lowerAlts env c₁ (tq :: tr))))) := by
            dsimp only [tail₁] at htail_eq
            simp only [List.cons_append, htail_eq, lowerAlts]; rfl
          have hrhs : dispatchAlts tag₂ w (lowerAlts env c₂
              (((((.ctor ci ps, b) :: cr) ++ ds₁).map fun (p, b) => (p, casesOpt b)).filter
                fun p => !isUnreachCode p.2)) =
              dispatchAlts tag₂ w (lowerAlts env c₂ liveTail) := by
            simp only [List.cons_append, List.map, List.filter, hu, Bool.not_true]
            rfl
          refine LMSim.congr hlhs hrhs ?_
          unfold cmpOp
          refine left_op1_collapse .bool (sig := [.bits w, .bits w]) _ [tag₁, imm w ci]
            (fun ⟨_, _, ()⟩ _ hp => ⟨_, hp⟩) ?_
          intro end₁ e₁ h
          rw [lm_bind_run] at h; rcases h with ⟨eb₁, m₁, hb₁, hr1⟩
          rw [lm_bind_run] at hr1; rcases hr1 with ⟨er₁, q₁, hr₁, hpure⟩
          rw [lm_pure_run, Except.ok.injEq, Prod.mk.injEq] at hpure; rcases hpure with ⟨rfl, rfl⟩
          let P₁ := P.pushVar1 n₁ .bool
          have hsimB : LMSim true P₁ (n₁ + 1) n₂ (lowerCode env c₁ b)
              (lowerCode env c₂ (casesOpt b)) :=
            hIH (.ctor ci ps, b) (List.mem_cons_self ..) P₁ (n₁ + 1) n₂
              (Nat.le_succ _) (Nat.le_refl _)
              (fun h => h.pushVar1_old) (fun h => h.pushVar1_old (t := .bool))
          rw [eq_unreach_of_isUnreachCode hu] at hsimB
          obtain ⟨hm₁, _, _, hpB, _, hwpB⟩ := hsimB hb₁
          dsimp only [lowerCode] at hpB
          rw [lm_pure_run, Except.ok.injEq, Prod.mk.injEq] at hpB; rcases hpB with ⟨rfl, _⟩
          have hIH_tail : LMSim true P₁ m₁ n₂
              (dispatchAlts tag₁ w (lowerAlts env c₁ (cr ++ ds₁)))
              (dispatchAlts tag₂ w (lowerAlts env c₂
                (((cr ++ ds₁).map fun (p, b) => (p, casesOpt b)).filter
                  fun p => !isUnreachCode p.2))) :=
            dispatchAlts_filter_live_sim env w cr ds₁
              (P := P₁) (n₁ := m₁) (n₂ := n₂) (c₁ := c₁) (c₂ := c₂)
              (tag₁ := tag₁) (tag₂ := tag₂)
              (fun q hq => hcs q (List.mem_cons_of_mem _ hq)) hds_len hds hlive
              ((htag.pushVar1_old (t := .bool)).mono hm₁ (Nat.le_refl _) fun _ _ _ _ hp => hp)
              (hc.lift (fun h => (h.pushVar1_old (t := .bool)).mono hm₁ (Nat.le_refl _)
                  fun _ _ _ _ hp => hp)
                (fun h => (h.pushVar1_old (t := .bool)).mono hm₁ (Nat.le_refl _)
                  fun _ _ _ _ hp => hp))
              (fun z hz P' m₁' m₂' hm₁' hm₂' hA' hL' =>
                hIH z (List.mem_cons_of_mem _ hz) P' m₁' m₂' (by omega) hm₂'
                  (fun h => hA' ((h.pushVar1_old (t := .bool)).mono hm₁ (Nat.le_refl _)
                    fun _ _ _ _ hp => hp))
                  (fun h => hL' ((h.pushVar1_old (t := .bool)).mono hm₁ (Nat.le_refl _)
                    fun _ _ _ _ hp => hp)))
          dsimp only [tail₁] at htail_eq
          have hr₁' : (dispatchAlts tag₁ w (lowerAlts env c₁ (cr ++ ds₁))).run m₁ = .ok (er₁, q₁) :=
            by simpa [htail_eq, lowerAlts] using hr₁
          obtain ⟨hq₁, e₂, n₂', hrun₂, hle₂, hwpR⟩ := hIH_tail hr₁'
          refine ⟨Nat.le_trans hm₁ hq₁, e₂, n₂', hrun₂, hle₂, ?_⟩
          intro Γ _ Q X ρ₁ J₁ ρ₂ J₂ m hnp hp₁ ⟨bv, _, htb, hfb⟩
          cases bv
          · exact hwpR Γ Q X ρ₁ J₁ ρ₂ J₂ m hnp hp₁ (hfb rfl)
          · rcases hwpB Γ Q X ρ₁ J₁ ρ₂ J₂ m hnp hp₁ (htb rfl) with ⟨xs, _, hX⟩
            exact False.elim (hnp rfl xs m hX)

theorem altsHaveSelfTail_eq_false_iff (fn : String) (ar : Nat) :
    ∀ (alts : List (LcPat × LcCode)),
      altsHaveSelfTail fn ar alts = false ↔ ∀ p ∈ alts, hasSelfTail fn ar p.2 = false
  | [] => by simp [altsHaveSelfTail]
  | (_, _) :: rest => by
    conv => lhs; unfold altsHaveSelfTail
    simp [Bool.or_eq_false_iff, altsHaveSelfTail_eq_false_iff fn ar rest]

private theorem list_filter_all_true {α : Type} (f : α → Bool) :
    ∀ (xs : List α), (∀ x ∈ xs, f x = true) → xs.filter f = xs
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.filter, h x (List.mem_cons_self ..),
      list_filter_all_true f xs fun y hy => h y (List.mem_cons_of_mem _ hy)]

private theorem list_filter_all_false {α : Type} (f : α → Bool) :
    ∀ (xs : List α), (∀ x ∈ xs, f x = false) → xs.filter f = []
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.filter, h x (List.mem_cons_self ..),
      list_filter_all_false f xs fun y hy => h y (List.mem_cons_of_mem _ hy)]

private theorem sorted_repartition_eq {α : Type} (cs ds : List (LcPat × α))
    (hcs : ∀ p ∈ cs, isCtorPat p.1 = true) (hds : ∀ p ∈ ds, isCtorPat p.1 = false) :
    ((cs ++ ds).filter fun p => isCtorPat p.1) ++
      ((cs ++ ds).filter fun p => !isCtorPat p.1) = cs ++ ds := by
  rw [List.filter_append, List.filter_append,
    list_filter_all_true _ cs hcs, list_filter_all_false _ ds hds,
    list_filter_all_false _ cs (fun p hp => by simp [hcs p hp]),
    list_filter_all_true _ ds (fun p hp => by simp [hds p hp]),
    List.append_nil, List.nil_append]

private theorem optCases_sim (env : LEnv) (x : Nat) (alts : List (LcPat × LcCode))
    {d : Bool} {P : EnvPred} {n₁ n₂ : Nat} {c₁ c₂ : LCtx}
    (hc : LCtxSim d P n₁ n₂ c₁ c₂)
    (hIH : ∀ p b, (p, b) ∈ alts → ∀ (P' : EnvPred) (m₁ m₂ : Nat) (c₁' c₂' : LCtx),
      LCtxSim d P' m₁ m₂ c₁' c₂' →
      (d = true → hasSelfTail c₂'.fn c₂'.params.length (casesOpt b) = false) →
      LMSim true P' m₁ m₂ (lowerCode env c₁' b) (lowerCode env c₂' (casesOpt b)))
    (hdrop : d = true →
      hasSelfTail c₂.fn c₂.params.length (optCases x (casesOptAlts alts)) = false) :
    LMSim true P n₁ n₂
      (lowerCases c₁ x (lowerAlts env c₁ alts))
      (lowerCode env c₂ (optCases x (casesOptAlts alts))) := by
  let cs₁ := alts.filter fun p => isCtorPat p.1
  let ds₁ := alts.filter fun p => !isCtorPat p.1
  let s₁ := cs₁ ++ ds₁.take 1
  have hcs₁ : ∀ p ∈ cs₁, isCtorPat p.1 = true := fun p hp => (List.mem_filter.mp hp).2
  have hds₁ : ∀ p ∈ ds₁, isCtorPat p.1 = false := fun p hp => by
    have h := (List.mem_filter.mp hp).2; simpa [Bool.not_eq_true'] using h
  have hsub₁ : ∀ z ∈ s₁, z ∈ alts := by
    intro z hz; rcases List.mem_append.mp hz with h1 | h2
    · exact (List.mem_filter.mp h1).1
    · exact (List.mem_filter.mp (List.mem_of_mem_take h2)).1
  have hsort_opt : ((casesOptAlts alts).filter fun p => isCtorPat p.1) ++
      (((casesOptAlts alts).filter fun p => !isCtorPat p.1).take 1) =
      s₁.map fun p => (p.1, casesOpt p.2) := by
    rw [casesOptAlts_eq_map, filter_map_fst isCtorPat,
      filter_map_fst (fun q => !isCtorPat q), ← List.map_take, ← List.map_append]
  have hsort_la : ((lowerAlts env c₁ alts).filter fun p => isCtorPat p.1) ++
      (((lowerAlts env c₁ alts).filter fun p => !isCtorPat p.1).take 1) =
      lowerAlts env c₁ s₁ := by
    rw [lowerAlts_eq_map, filter_map_fst isCtorPat,
      filter_map_fst (fun q => !isCtorPat q), ← List.map_take, ← List.map_append,
      ← lowerAlts_eq_map]
  have hunr_eq : lowerCode env c₂ .unreach =
      pure (.exit "lcnf_panic" [i64, i64] [c₂.rt, imm64 panicUnreachable]) := by
    unfold lowerCode; rfl
  cases hs₁ : s₁ with
  | nil =>
    have hcs0 : cs₁ = [] := (List.append_eq_nil_iff.mp hs₁).1
    have hds_t0 : ds₁.take 1 = [] := (List.append_eq_nil_iff.mp hs₁).2
    have hds0 : ds₁ = [] := by
      cases hds_c : ds₁ with
      | nil => rfl
      | cons _ _ => rw [hds_c] at hds_t0; cases hds_t0
    have hopt : optCases x (casesOptAlts alts) = .cases x [] := by
      dsimp only [optCases]; rw [hsort_opt, hs₁]; rfl
    rw [hopt]
    have hr2 : lowerCode env c₂ (.cases x []) = lowerCases c₂ x [] := by unfold lowerCode; rfl
    rw [hr2, lowerCases_eq, lowerCases_eq]
    apply lm_reader_sim (cvar_reader hc x); intro pA pB hpAB
    rcases pA with ⟨xa₁, xt₁⟩; rcases pB with ⟨xa₂, xt₂⟩; rcases hpAB with ⟨ht, _⟩
    dsimp only at ht ⊢; subst ht
    have hla0 : ((lowerAlts env c₁ alts).filter fun p => isCtorPat p.1) ++
        ((lowerAlts env c₁ alts).filter fun p => !isCtorPat p.1) = [] := by
      rw [lowerAlts_eq_map, filter_map_fst isCtorPat, filter_map_fst (fun q => !isCtorPat q)]
      change cs₁.map _ ++ ds₁.map _ = []; simp [hcs0, hds0]
    rw [hla0]; dsimp only [lowerCasesBody, List.filter, List.nil_append]; apply LMSim.hlt
  | cons shd stl =>
    cases hlive : (((shd :: stl).map fun p => (p.1, casesOpt p.2)).filter
        fun p => !isUnreachCode p.2) with
    | nil =>
      have hopt : optCases x (casesOptAlts alts) = .unreach := by
        unfold optCases; dsimp only; rw [hsort_opt, hs₁]
        have hm : (shd :: stl).map (fun p => (p.1, casesOpt p.2)) =
            (shd.1, casesOpt shd.2) :: stl.map (fun p => (p.1, casesOpt p.2)) := rfl
        rw [hm] at hlive ⊢; dsimp only; rw [hlive]
      rw [hopt]
      have hAllUnr : ∀ z ∈ shd :: stl, casesOpt z.2 = .unreach := by
        intro ⟨zp, zb⟩ hz
        cases hu : isUnreachCode (casesOpt zb)
        · have hm : (zp, casesOpt zb) ∈
              (((shd :: stl).map fun p => (p.1, casesOpt p.2)).filter
                fun p => !isUnreachCode p.2) :=
            List.mem_filter.mpr ⟨List.mem_map.mpr ⟨(zp, zb), hz, rfl⟩, by simp [hu]⟩
          rw [hlive] at hm; cases hm
        · exact eq_unreach_of_isUnreachCode hu
      apply lowerCases_collapse_sim (rt₂ := c₂.rt) c₁ x (lowerAlts env c₁ alts)
      · rw [hsort_la, hs₁]; dsimp only [lowerAlts]
        refine ⟨(shd.1, lowerCode env c₁ shd.2), List.mem_cons_self .., fun P' m₁ hm₁ hA hL => ?_⟩
        have hsim : LMSim true P' m₁ n₂ (lowerCode env c₁ shd.2)
            (lowerCode env c₂ (casesOpt shd.2)) :=
          hIH shd.1 shd.2 (hsub₁ shd (by rw [hs₁]; exact List.mem_cons_self ..))
            P' m₁ n₂ c₁ c₂ (hc.lift hA hL)
            (fun _ => by rw [hAllUnr shd (List.mem_cons_self ..)]; unfold hasSelfTail; rfl)
        rw [hAllUnr shd (List.mem_cons_self ..)] at hsim; exact fun {_ _} h => hsim h
      · intro z hz; rw [hsort_la, hs₁, lowerAlts_eq_map] at hz
        rcases List.mem_map.mp hz with ⟨⟨zp, zb⟩, hzm, rfl⟩
        left; intro P' m₁ hm₁ hA hL
        have hsim : LMSim true P' m₁ n₂ (lowerCode env c₁ zb)
            (lowerCode env c₂ (casesOpt zb)) :=
          hIH zp zb (hsub₁ (zp, zb) (by rw [hs₁]; exact hzm))
            P' m₁ n₂ c₁ c₂ (hc.lift hA hL)
            (fun _ => by rw [hAllUnr (zp, zb) hzm]; unfold hasSelfTail; rfl)
        rw [hAllUnr (zp, zb) hzm] at hsim; exact fun {_ _} h => hsim h
    | cons l0 lr =>
      rcases l0 with ⟨p₀, b₀⟩
      cases hall_eq : lr.all fun p => codeEq p.2 b₀ with
      | true =>
        have hopt : optCases x (casesOptAlts alts) = b₀ := by
          unfold optCases; dsimp only; rw [hsort_opt, hs₁]
          have hm : (shd :: stl).map (fun p => (p.1, casesOpt p.2)) =
              (shd.1, casesOpt shd.2) :: stl.map (fun p => (p.1, casesOpt p.2)) := rfl
          rw [hm] at hlive ⊢; dsimp only; rw [hlive]; simp [hall_eq]
        rw [hopt] at hdrop ⊢
        have hwit_mem : (p₀, b₀) ∈
            (((shd :: stl).map fun p => (p.1, casesOpt p.2)).filter
              fun p => !isUnreachCode p.2) := by
          rw [hlive]; exact List.mem_cons_self ..
        rcases List.mem_map.mp (List.mem_filter.mp hwit_mem).1 with ⟨⟨wp, wb⟩, hwm, hw_eq⟩
        have hwp_eq : wp = p₀ := (Prod.mk.inj hw_eq).1
        have hwb_eq : casesOpt wb = b₀ := (Prod.mk.inj hw_eq).2
        subst wp
        apply lowerCases_collapse_sim (rt₂ := c₂.rt) c₁ x (lowerAlts env c₁ alts)
        · rw [hsort_la, hs₁, lowerAlts_eq_map]
          refine ⟨(p₀, lowerCode env c₁ wb), List.mem_map.mpr ⟨(p₀, wb), hwm, rfl⟩,
            fun P' m₁ hm₁ hA hL => ?_⟩
          have hsim : LMSim true P' m₁ n₂ (lowerCode env c₁ wb)
              (lowerCode env c₂ (casesOpt wb)) :=
            hIH p₀ wb (hsub₁ (p₀, wb) (by rw [hs₁]; exact hwm))
              P' m₁ n₂ c₁ c₂ (hc.lift hA hL) (by rw [hwb_eq]; exact hdrop)
          rw [hwb_eq] at hsim; exact fun {_ _} h => hsim h
        · intro z hz; rw [hsort_la, hs₁, lowerAlts_eq_map] at hz
          rcases List.mem_map.mp hz with ⟨⟨zp, zb⟩, hzm, rfl⟩
          cases hu : isUnreachCode (casesOpt zb)
          · left; intro P' m₁ hm₁ hA hL
            have hzl : (zp, casesOpt zb) ∈ (p₀, b₀) :: lr := by
              rw [← hlive]
              exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨(zp, zb), hzm, rfl⟩, by simp [hu]⟩
            have hzb_eq : casesOpt zb = b₀ := by
              rcases List.mem_cons.mp hzl with hh | ht
              · exact (Prod.mk.inj hh).2
              · exact codeEq_eq _ _ (List.all_eq_true.mp hall_eq (zp, casesOpt zb) ht)
            have hsim : LMSim true P' m₁ n₂ (lowerCode env c₁ zb)
                (lowerCode env c₂ (casesOpt zb)) :=
              hIH zp zb (hsub₁ (zp, zb) (by rw [hs₁]; exact hzm))
                P' m₁ n₂ c₁ c₂ (hc.lift hA hL) (by rw [hzb_eq]; exact hdrop)
            rw [hzb_eq] at hsim; exact fun {_ _} h => hsim h
          · right; intro P' m₁ hm₁ hA hL
            have hsim : LMSim true P' m₁ n₂ (lowerCode env c₁ zb)
                (lowerCode env c₂ (casesOpt zb)) :=
              hIH zp zb (hsub₁ (zp, zb) (by rw [hs₁]; exact hzm))
                P' m₁ n₂ c₁ c₂ (hc.lift hA hL)
                (fun _ => by rw [eq_unreach_of_isUnreachCode hu]; unfold hasSelfTail; rfl)
            rw [eq_unreach_of_isUnreachCode hu, hunr_eq] at hsim; exact fun {_ _} h => hsim h
      | false =>
        cases lr with
        | nil => simp at hall_eq
        | cons l1 lrest =>
          have hopt : optCases x (casesOptAlts alts) = .cases x ((p₀, b₀) :: l1 :: lrest) := by
            unfold optCases; dsimp only; rw [hsort_opt, hs₁]
            have hm : (shd :: stl).map (fun p => (p.1, casesOpt p.2)) =
                (shd.1, casesOpt shd.2) :: stl.map (fun p => (p.1, casesOpt p.2)) := rfl
            rw [hm] at hlive ⊢; dsimp only; rw [hlive]; simp [hall_eq]
          rw [hopt] at hdrop ⊢
          have hr2 : lowerCode env c₂ (.cases x ((p₀, b₀) :: l1 :: lrest)) =
              lowerCases c₂ x (lowerAlts env c₂ ((p₀, b₀) :: l1 :: lrest)) := by
            unfold lowerCode; rfl
          rw [hr2, lowerCases_eq, lowerCases_eq]
          apply lm_reader_sim (cvar_reader hc x); intro pA pB hpAB
          rcases pA with ⟨xa₁, xt₁⟩; rcases pB with ⟨xa₂, xt₂⟩; rcases hpAB with ⟨ht, hx⟩
          dsimp only at ht hx ⊢; subst ht
          have hla_lhs : ((lowerAlts env c₁ alts).filter fun p => isCtorPat p.1) ++
              ((lowerAlts env c₁ alts).filter fun p => !isCtorPat p.1) =
              lowerAlts env c₁ (cs₁ ++ ds₁) := by
            rw [lowerAlts_eq_map, filter_map_fst isCtorPat,
              filter_map_fst (fun q => !isCtorPat q), ← List.map_append, ← lowerAlts_eq_map]
          have hlive_part : (((lowerAlts env c₂ ((p₀, b₀) :: l1 :: lrest)).filter
              fun p => isCtorPat p.1) ++
              ((lowerAlts env c₂ ((p₀, b₀) :: l1 :: lrest)).filter fun p => !isCtorPat p.1)) =
              lowerAlts env c₂ ((p₀, b₀) :: l1 :: lrest) := by
            rw [← hlive, ← hs₁]
            have hcs_m : ∀ q ∈ ((cs₁.map fun p => (p.1, casesOpt p.2)).filter
                fun p => !isUnreachCode p.2).map fun p => (p.1, lowerCode env c₂ p.2),
                isCtorPat q.1 = true := by
              intro q hq
              rcases List.mem_map.mp hq with ⟨⟨qp, qb⟩, hqf, rfl⟩
              rcases List.mem_map.mp (List.mem_filter.mp hqf).1 with ⟨⟨qp₀, _⟩, hqc, heq⟩
              injection heq with hp_eq _; subst hp_eq; exact hcs₁ _ hqc
            have hds_m : ∀ q ∈ (((ds₁.take 1).map fun p => (p.1, casesOpt p.2)).filter
                fun p => !isUnreachCode p.2).map fun p => (p.1, lowerCode env c₂ p.2),
                isCtorPat q.1 = false := by
              intro q hq
              rcases List.mem_map.mp hq with ⟨⟨qp, qb⟩, hqf, rfl⟩
              rcases List.mem_map.mp (List.mem_filter.mp hqf).1 with ⟨⟨qp₀, _⟩, hqd, heq⟩
              injection heq with hp_eq _; subst hp_eq
              exact hds₁ _ (List.mem_of_mem_take hqd)
            have heq_l : lowerAlts env c₂
                (((s₁.map fun p => (p.1, casesOpt p.2)).filter fun p => !isUnreachCode p.2)) =
                (((cs₁.map fun p => (p.1, casesOpt p.2)).filter
                  fun p => !isUnreachCode p.2).map fun p => (p.1, lowerCode env c₂ p.2)) ++
                ((((ds₁.take 1).map fun p => (p.1, casesOpt p.2)).filter
                  fun p => !isUnreachCode p.2).map fun p => (p.1, lowerCode env c₂ p.2)) := by
              dsimp only [s₁]; rw [lowerAlts_eq_map, List.map_append, List.filter_append,
                List.map_append]
            rw [heq_l]; exact sorted_repartition_eq _ _ hcs_m hds_m
          rw [hla_lhs, hlive_part]
          have hlen_s₁ : 2 ≤ s₁.length := by
            have h1 := List.length_filter_le (fun p => !isUnreachCode p.2)
              (s₁.map fun p => (p.1, casesOpt p.2))
            rw [hs₁] at h1 ⊢; rw [hlive] at h1
            simp only [List.length_map, List.length_cons] at h1 ⊢; omega
          have hlen_cd : 2 ≤ (lowerAlts env c₁ (cs₁ ++ ds₁)).length := by
            rw [lowerAlts_eq_map, List.length_map, List.length_append]
            dsimp only [s₁] at hlen_s₁; rw [List.length_append, List.length_take] at hlen_s₁
            omega
          rcases hcd_eq : lowerAlts env c₁ (cs₁ ++ ds₁) with _ | ⟨ca0, _ | ⟨ca1, car⟩⟩
          · rw [hcd_eq] at hlen_cd; cases hlen_cd
          · rw [hcd_eq] at hlen_cd; simp at hlen_cd
          · rcases ca0 with ⟨cap0, cab0⟩
            dsimp only [lowerAlts, lowerCasesBody]
            apply lowerCases_body_sim xt₁ hx; intro P' m₁ m₂ t₁ t₂ w hm₁ hm₂ hA hL ht
            have hdisp_lhs : dispatchAlts t₁ w ((cap0, cab0) :: ca1 :: car) =
                dispatchAlts t₁ w (lowerAlts env c₁ (cs₁ ++ ds₁.take 1)) := by
              rw [← hcd_eq, lowerAlts_eq_map, List.map_append,
                dispatchAlts_take1_dflts t₁ w _ _
                  (fun q hq => by
                    rcases List.mem_map.mp hq with ⟨⟨qp, _⟩, hqm, rfl⟩; exact hcs₁ _ hqm)
                  (fun q hq => by
                    rcases List.mem_map.mp hq with ⟨⟨qp, _⟩, hqm, rfl⟩; exact hds₁ _ hqm),
                ← List.map_take, ← List.map_append, ← lowerAlts_eq_map]
            have hmap_pair : (cs₁ ++ ds₁.take 1).map (fun (p, b) => (p, casesOpt b)) =
                (cs₁ ++ ds₁.take 1).map (fun p => (p.1, casesOpt p.2)) :=
              List.map_congr_left fun ⟨_, _⟩ _ => rfl
            have hdisp_rhs : dispatchAlts t₂ w
                ((p₀, lowerCode env c₂ b₀) :: (l1.1, lowerCode env c₂ l1.2) ::
                  lowerAlts env c₂ lrest) =
                dispatchAlts t₂ w (lowerAlts env c₂
                  (((cs₁ ++ ds₁.take 1).map fun (p, b) => (p, casesOpt b)).filter
                    fun p => !isUnreachCode p.2)) := by
              change dispatchAlts t₂ w (lowerAlts env c₂ ((p₀, b₀) :: l1 :: lrest)) = _
              rw [hmap_pair, ← hlive, ← hs₁]
            apply LMSim.congr hdisp_lhs hdisp_rhs
            exact dispatchAlts_filter_live_sim env w cs₁ (ds₁.take 1) hcs₁
              (by rw [List.length_take]; exact Nat.min_le_left 1 _)
              (fun q hq => hds₁ q (List.mem_of_mem_take hq))
              (by rw [hmap_pair]; change ((s₁.map _).filter _) ≠ []; rw [hs₁, hlive]; simp)
              ht (hc.lift hA hL)
              (fun ⟨zp, zb⟩ hz P'' m₁' m₂' hm₁' hm₂' hA' hL' =>
                hIH zp zb (hsub₁ (zp, zb) hz) P'' m₁' m₂' c₁ c₂
                  ((hc.lift hA hL).lift hA' hL')
                  (fun hd => by
                    have hdrop' := hdrop hd; unfold hasSelfTail at hdrop'
                    rw [altsHaveSelfTail_eq_false_iff] at hdrop'
                    cases hu : isUnreachCode (casesOpt zb)
                    · have hzl : (zp, casesOpt zb) ∈ (p₀, b₀) :: l1 :: lrest := by
                        rw [← hlive, ← hs₁]
                        exact List.mem_filter.mpr
                          ⟨List.mem_map.mpr ⟨(zp, zb), hz, rfl⟩, by simp [hu]⟩
                      exact hdrop' (zp, casesOpt zb) hzl
                    · rw [eq_unreach_of_isUnreachCode hu]; unfold hasSelfTail; rfl))

mutual
theorem casesOpt_sim (env : LEnv) :
    ∀ (code : LcCode) {d : Bool} {P : EnvPred} {n₁ n₂ : Nat} {c₁ c₂ : LCtx},
      LCtxSim d P n₁ n₂ c₁ c₂ →
      (d = true → hasSelfTail c₂.fn c₂.params.length (casesOpt code) = false) →
      LMSim true P n₁ n₂ (lowerCode env c₁ code) (lowerCode env c₂ (casesOpt code))
  | .let_ x ty v k, _, _, _, _, _, _, hc, hdrop =>
    lowerCode_mkLetKeepTail_sim env x ty v k (casesOpt k) hc
      (fun hr => by cases k <;> simp [isRetVar] at hr; rfl)
      (fun hd => by
        have h := hdrop hd; dsimp only [casesOpt] at h
        rw [mkLetKeepTail_hasSelfTail _ _ x ty v k (casesOpt k)
              (fun hr => by cases k <;> simp [isRetVar] at hr; rfl),
            Bool.or_eq_false_iff, ← hc.fn_eq, ← hc.params_eq] at h
        exact h.1)
      (fun _ _ _ _ _ _ _ hfn hps hc' =>
        casesOpt_sim env k hc' fun hd => by
          have h := hdrop hd; dsimp only [casesOpt] at h
          rw [mkLetKeepTail_hasSelfTail _ _ x ty v k (casesOpt k)
                (fun hr => by cases k <;> simp [isRetVar] at hr; rfl),
              Bool.or_eq_false_iff] at h
          rw [hfn, hps]; exact h.2)
  | .jp j ps b k, _, _, _, _, _, _, hc, hdrop =>
    lowerCode_jp_sim env j ps b (casesOpt b) k (casesOpt k) hc
      (fun _ _ _ _ _ _ _ hfn hps hc' =>
        casesOpt_sim env b hc' fun hd => by
          have h := hdrop hd; dsimp only [casesOpt] at h; unfold hasSelfTail at h
          rw [Bool.or_eq_false_iff] at h; rw [hfn, hps]; exact h.1)
      (fun _ _ _ _ _ _ _ hfn hps hc' =>
        casesOpt_sim env k hc' fun hd => by
          have h := hdrop hd; dsimp only [casesOpt] at h; unfold hasSelfTail at h
          rw [Bool.or_eq_false_iff] at h; rw [hfn, hps]; exact h.2)
  | .jmp j as, _, _, _, _, _, _, hc, _ => lowerCode_jmp_sim env j as hc
  | .cases x alts, _, _, _, _, c₁, c₂, hc, hdrop => by
    have hl : lowerCode env c₁ (.cases x alts) = lowerCases c₁ x (lowerAlts env c₁ alts) := by
      unfold lowerCode; rfl
    exact LMSim.congr hl rfl
      (optCases_sim env x alts hc (fun p b hm => casesOptAlts_sim env alts p b hm) hdrop)
  | .ret a, _, _, _, _, _, _, hc, _ => lowerCode_ret_sim env a hc
  | .unreach, _, _, _, _, _, _, hc, _ => lowerCode_unreach_sim env hc
  | .oset x i y k, _, _, _, _, _, _, hc, hdrop =>
    lowerCode_oset_sim env x i y k (casesOpt k) hc fun _ _ _ _ _ hA hL =>
      casesOpt_sim env k (hc.lift hA hL) fun hd => by
        have h := hdrop hd; dsimp only [casesOpt] at h; unfold hasSelfTail at h; exact h
  | .uset x i y k, _, _, _, _, _, _, hc, hdrop =>
    lowerCode_uset_sim env x i y k (casesOpt k) hc fun _ _ _ _ _ hA hL =>
      casesOpt_sim env k (hc.lift hA hL) fun hd => by
        have h := hdrop hd; dsimp only [casesOpt] at h; unfold hasSelfTail at h; exact h
  | .sset x n o y t k, _, _, _, _, _, _, hc, hdrop =>
    lowerCode_sset_sim env x n o y t k (casesOpt k) hc fun _ _ _ _ _ hA hL =>
      casesOpt_sim env k (hc.lift hA hL) fun hd => by
        have h := hdrop hd; dsimp only [casesOpt] at h; unfold hasSelfTail at h; exact h
  | .setTag x c k, _, _, _, _, _, _, hc, hdrop =>
    lowerCode_setTag_sim env x c k (casesOpt k) hc fun _ _ _ _ _ hA hL =>
      casesOpt_sim env k (hc.lift hA hL) fun hd => by
        have h := hdrop hd; dsimp only [casesOpt] at h; unfold hasSelfTail at h; exact h
  | .inc x n c k, _, _, _, _, _, _, hc, hdrop =>
    lowerCode_inc_sim env x n c k (casesOpt k) hc fun _ _ _ _ _ hA hL =>
      casesOpt_sim env k (hc.lift hA hL) fun hd => by
        have h := hdrop hd; dsimp only [casesOpt] at h; unfold hasSelfTail at h; exact h
  | .dec x n c k, _, _, _, _, _, _, hc, hdrop =>
    lowerCode_dec_sim env x n c k (casesOpt k) hc fun _ _ _ _ _ hA hL =>
      casesOpt_sim env k (hc.lift hA hL) fun hd => by
        have h := hdrop hd; dsimp only [casesOpt] at h; unfold hasSelfTail at h; exact h
  | .del x k, _, _, _, _, _, _, hc, hdrop =>
    lowerCode_del_sim env x k (casesOpt k) hc fun _ _ _ _ _ hA hL =>
      casesOpt_sim env k (hc.lift hA hL) fun hd => by
        have h := hdrop hd; dsimp only [casesOpt] at h; unfold hasSelfTail at h; exact h

theorem casesOptAlts_sim (env : LEnv) :
    ∀ (alts : List (LcPat × LcCode)) (p : LcPat) (b : LcCode),
      (p, b) ∈ alts → ∀ {d : Bool} (P' : EnvPred) (m₁ m₂ : Nat) (c₁' c₂' : LCtx),
        LCtxSim d P' m₁ m₂ c₁' c₂' →
        (d = true → hasSelfTail c₂'.fn c₂'.params.length (casesOpt b) = false) →
        LMSim true P' m₁ m₂ (lowerCode env c₁' b) (lowerCode env c₂' (casesOpt b))
  | [], _, _, h, _, _, _, _, _, _, _, _ => by cases h
  | (_, b₀) :: rest, p, b, h, _, P', m₁, m₂, c₁', c₂', hc', hdrop' => by
    rcases List.mem_cons.mp h with heq | htl
    · have hbeq : b = b₀ := (Prod.mk.inj heq).2; subst hbeq
      exact casesOpt_sim env b hc' hdrop'
    · exact casesOptAlts_sim env rest p b htl P' m₁ m₂ c₁' c₂' hc' hdrop'
end

/-- `casesOpt` preserves successful `Lower1.lowerCode` lowering. -/
theorem casesOpt_lower_ok (env : LEnv) (c : LCtx) (code : LcCode) (n n₁' : Nat) (e₁ : LExpr)
    (hwf : LCtxWf c n) (hrun : (lowerCode env c code).run n = .ok (e₁, n₁')) :
    ∃ e₂ n₂', (lowerCode env c (casesOpt code)).run n = .ok (e₂, n₂') := by
  obtain ⟨_, e₂, n₂', hrun₂, _, _⟩ :=
    casesOpt_sim env code hwf.toSim (fun hd => by cases hd) hrun
  exact ⟨e₂, n₂', hrun₂⟩

/-- Headline `LExprSem` forward weakest-precondition soundness of `casesOpt` (`<= std3`). -/
theorem casesOpt_sound (env : LEnv) (c : LCtx) (code : LcCode) (n n₁' : Nat) (e₁ : LExpr)
    (hwf : LCtxWf c n) (hrun : (lowerCode env c code).run n = .ok (e₁, n₁')) :
    ∃ e₂ n₂', (lowerCode env c (casesOpt code)).run n = .ok (e₂, n₂') ∧
      ∀ (Γ : Env) {rs : List Ty} (Q : Post rs) (X : XPost)
        (ρ : VEnv) (J : JEnv) (m : Mem 64),
        NoPanic X → LExpr.wp Γ Q X e₁ ρ J m → LExpr.wp Γ Q X e₂ ρ J m := by
  obtain ⟨_, e₂, n₂', hrun₂, _, hwp⟩ :=
    casesOpt_sim env code hwf.toSim (fun hd => by cases hd) hrun
  exact ⟨e₂, n₂', hrun₂, fun Γ {_} Q X ρ J m hnp h1 =>
    hwp Γ Q X ρ J ρ J m (fun _ => hnp) ⟨rfl, rfl⟩ h1⟩

/-- End-to-end `TFlatFn` / `Func.wp` soundness corollary of `casesOpt` via `LExprSem`. -/
theorem casesOpt_tflat_sound (env : LEnv) (c : LCtx) (code : LcCode)
    (n n₁' n₂' : Nat) (e₁ e₂ : LExpr) (name : Sym) (ps : List LVar) (ret : Ty)
    (fn₂ : Frontend.C0.TFlatFn)
    (hwf : LCtxWf c n) (hrun₁ : (lowerCode env c code).run n = .ok (e₁, n₁'))
    (hrun₂ : (lowerCode env c (casesOpt code)).run n = .ok (e₂, n₂'))
    (hfin : finishFn name ps ret e₂ = .ok fn₂) :
    ∃ tf : TFlat [ret],
      fn₂ = { name, as := ps.map (·.ty), rs := [ret], flat := tf } ∧
      ∀ (Γ : Env) (xs : Tup Val (ps.map (·.ty))) (m : Mem 64) (Q : Post [ret]) (X : XPost),
        NoPanic X →
        LExpr.wp Γ Q X e₁ (VEnv.empty.bind ps (ps.map (·.ty)) xs) JEnv.empty m →
        Func.wp Γ
          ({ name, as := ps.map (·.ty), rs := [ret], flat := tf } : Frontend.C0.TFlatFn).toFn.body
          xs m Q X := by
  obtain ⟨e₂', n₂'', hrun₂', hwp⟩ := casesOpt_sound env c code n n₁' e₁ hwf hrun₁
  rw [hrun₂] at hrun₂'; injection hrun₂' with hp; rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
  obtain ⟨tf, hfn, htf⟩ := finishFn_wp_of_lExpr hfin
  exact ⟨tf, hfn, fun Γ xs m Q X hnp h1 => htf Γ xs m Q X (hwp Γ Q X _ _ m hnp h1)⟩

end LeanQbe.T.LeanLCNF.Passes.Control
