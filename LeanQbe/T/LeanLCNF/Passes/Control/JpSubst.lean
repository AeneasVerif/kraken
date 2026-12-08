module

public import LeanQbe.T.LeanLCNF.Passes.Control.JpSim

/-!
# Alpha-Equivalence (`JpSim.alpha_jp`) & Variable Substitution (`JpSim.elim_immediate_jp`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.LeanLCNF.Passes.Control

open LeanQbe.T
open LeanQbe.T.Frontend.C0
  (LExpr LVar LArg LOp LFlatCtx TFlatFn VEnv JEnv evalArgs lBlockIds lBlockSig)
open LeanQbe.T.LeanLCNF

private theorem lm_same_of_track {m : Nat} {act₁ act₂ : LM LExpr}
    (ht : LMTrack none 0 m act₁ act₂) :
    ∀ {e m'}, act₁.run m = .ok (e, m') → act₂.run m = .ok (e, m') :=
  fun h => (ht trivial (Nat.zero_le _) h).2.2

theorem cvar_run_eq (c : LCtx) (x m : Nat) {p : LArg × LcTy} {s : Nat}
    (h : (c.var x).run m = .ok (p, s)) : m = s ∧ c.vars.lookup x = some p := by
  dsimp only [LCtx.var] at h
  cases hlu : c.vars.lookup x with
  | none => rw [hlu] at h; cases h
  | some q =>
    rw [hlu, lm_pure_run, Except.ok.injEq, Prod.mk.injEq] at h
    exact ⟨h.2, h.1 ▸ rfl⟩

theorem argAt_run_eq (c : LCtx) (a : LcArg) (t : LcTy) (m : Nat) {r : LArg} {s : Nat}
    (h : (argAt c a t).run m = .ok (r, s)) : m = s ∧ ∀ n, (argAt c a t).run n = .ok (r, n) := by
  cases a with
  | erased =>
    dsimp only [argAt] at h ⊢
    rw [lm_pure_run, Except.ok.injEq, Prod.mk.injEq] at h
    exact ⟨h.2, fun _ => h.1 ▸ rfl⟩
  | var x =>
    dsimp only [argAt] at h ⊢
    rw [lm_bind_run] at h; rcases h with ⟨⟨xa, xt⟩, u, hxv, h1⟩
    obtain ⟨rfl, hlu⟩ := cvar_run_eq c x m hxv
    dsimp only at h1
    by_cases hw : (xt.width == t.width) = true
    · simp only [hw, ↓reduceIte, lm_pure_run, Except.ok.injEq, Prod.mk.injEq] at h1
      refine ⟨h1.2, fun n => ?_⟩
      rw [← h1.1, lm_bind_run]
      exact ⟨(xa, xt), n, by dsimp [LCtx.var]; rw [hlu]; rfl, by simp [hw]; rfl⟩
    · simp only [hw, Bool.false_eq_true, ↓reduceIte] at h1; cases h1

theorem mapM_zip_argAt_run_eq (c : LCtx) :
    ∀ (as : List LcArg) (ts : List LcTy) {m rs s},
      ((as.zip ts).mapM fun (a, t) => argAt c a t).run m = .ok (rs, s) →
      m = s ∧ rs.length = (as.zip ts).length ∧
      ∀ n, ((as.zip ts).mapM fun (a, t) => argAt c a t).run n = .ok (rs, n)
  | [], _, _, _, _, h | _ :: _, [], _, _, _, h => by
    simp only [List.zip_nil_left, List.zip_nil_right, List.mapM_nil, lm_pure_run,
      Except.ok.injEq, Prod.mk.injEq] at h
    exact ⟨h.2, h.1 ▸ rfl, fun _ => h.1 ▸ rfl⟩
  | a :: as, t :: ts, m, _, s, h => by
    simp only [List.zip_cons_cons, List.mapM_cons] at h ⊢
    rw [lm_bind_run] at h; rcases h with ⟨r, u, hr, h1⟩
    obtain ⟨rfl, hr_all⟩ := argAt_run_eq c a t m hr
    rw [lm_bind_run] at h1; rcases h1 with ⟨tl, w, htl, hp⟩
    obtain ⟨rfl, hlen, htl_all⟩ := mapM_zip_argAt_run_eq c as ts htl
    rw [lm_pure_run, Except.ok.injEq, Prod.mk.injEq] at hp
    refine ⟨hp.2, hp.1 ▸ congrArg (· + 1) hlen, fun n => ?_⟩
    rw [← hp.1, lm_bind_run]; refine ⟨r, n, hr_all n, ?_⟩
    rw [lm_bind_run]; exact ⟨tl, n, htl_all n, rfl⟩

mutual
theorem lowerCode_bindersGe (env : LEnv) :
    ∀ (code : LcCode) (c : LCtx) (m : Nat) {e : LExpr} {m' : Nat},
      (lowerCode env c code).run m = .ok (e, m') →
      m ≤ m' ∧ lExprBindersGe m e = true
  | .let_ x ty v k, c, m, e, m', h => by
    conv at h => lhs; arg 1; unfold lowerCode
    cases hst : selfTailJump? c (.let_ x ty v k) with
    | some jump =>
      rw [hst] at h; unfold selfTailJump? at hst
      cases v <;> try (cases hst; done)
      cases hl : c.loop? <;> rw [hl] at hst
      · cases hst
      · dsimp only at hst
        split at hst
        · injection hst with hst'; subst hst'
          rw [lm_bind_run] at h; rcases h with ⟨args, s, ha, hp⟩
          obtain ⟨rfl, _, _⟩ := mapM_zip_argAt_run_eq c _ c.params ha
          rw [lm_pure_run, Except.ok.injEq, Prod.mk.injEq] at hp
          exact ⟨hp.2 ▸ Nat.le_refl _, hp.1 ▸ rfl⟩
        · cases hst
    | none =>
      rw [hst] at h
      have ht := lowerVal_track env c ty v none m m
        (fun r => lowerCode env (c.bind x r ty) k)
        (fun r => lowerCode env (c.bind x r ty) k)
        (fun u hu r _ _ _ _ h1 =>
          have ⟨hle, hge⟩ := lowerCode_bindersGe env k (c.bind x r ty) u h1
          ⟨hle, lExprBindersGe_mono hu _ hge, h1⟩)
        trivial (Nat.le_refl _) h
      exact ⟨ht.1, ht.2.1⟩
  | .jp j ps b k, c, m, e, m', h => by
    conv at h => lhs; arg 1; unfold lowerCode
    let ts := ps.map (·.ty.toTTy)
    have hpvs_eq : (ps.mapM fun p => freshVar p.ty.toTTy) = ts.mapM freshVar := by
      dsimp only [ts]; clear h; induction ps with
      | nil => rfl
      | cons p ps ih => simp only [List.map_cons, List.mapM_cons, ih]
    rw [lm_bind_run] at h; rcases h with ⟨lbl, s, hlbl, h1⟩
    rw [fresh_run, Except.ok.injEq, Prod.mk.injEq] at hlbl; rcases hlbl with ⟨rfl, rfl⟩
    rw [lm_bind_run] at h1; rcases h1 with ⟨pvs, u, hpvs, h2⟩
    rw [hpvs_eq, mapM_freshVar_run, Except.ok.injEq, Prod.mk.injEq] at hpvs
    rcases hpvs with ⟨rfl, rfl⟩
    rw [lm_bind_run] at h2; rcases h2 with ⟨eb, q, heb, h3⟩
    rw [lm_bind_run] at h3; rcases h3 with ⟨ek, r, hek, hp⟩
    rw [lm_pure_run, Except.ok.injEq, Prod.mk.injEq] at hp
    rcases hp with ⟨he_eq, hm_eq⟩; subst he_eq; subst hm_eq
    obtain ⟨hq, hgeb⟩ := lowerCode_bindersGe env b _ (m + 1 + ts.length) heb
    obtain ⟨hr, hgek⟩ := lowerCode_bindersGe env k _ q hek
    refine ⟨by omega, ?_⟩
    simp [lExprBindersGe, lBlocksBindersGe, mkFreshVars_all_ge ts (m + 1) m (by omega),
      lExprBindersGe_mono (by omega : m ≤ m + 1 + ts.length) eb hgeb,
      lExprBindersGe_mono (by omega : m ≤ q) ek hgek]
  | .jmp j as, c, m, e, m', h => by
    unfold lowerCode at h
    cases hj : c.jps.lookup j with
    | none => rw [hj] at h; cases h
    | some p =>
      rcases p with ⟨lbl, ts⟩; rw [hj] at h; dsimp only at h
      split at h
      · cases h
      · rw [lm_bind_run] at h; rcases h with ⟨args, s, ha, hp⟩
        obtain ⟨rfl, _, _⟩ := mapM_zip_argAt_run_eq c as ts ha
        rw [lm_pure_run, Except.ok.injEq, Prod.mk.injEq] at hp
        exact ⟨hp.2 ▸ Nat.le_refl _, hp.1 ▸ rfl⟩
  | .cases x alts, c, m, e, m', h => by
    unfold lowerCode at h
    have ht := lowerCases_track c x (lowerAlts_bindersGe env alts c m m (Nat.le_refl _))
      trivial (Nat.le_refl _) h
    exact ⟨ht.1, ht.2.1⟩
  | .ret a, c, m, e, m', h => by
    unfold lowerCode at h
    rw [lm_bind_run] at h; rcases h with ⟨r, s, hr, hp⟩
    obtain ⟨rfl, _⟩ := argAt_run_eq c a c.retTy m hr
    rw [lm_pure_run, Except.ok.injEq, Prod.mk.injEq] at hp
    exact ⟨hp.2 ▸ Nat.le_refl _, hp.1 ▸ rfl⟩
  | .unreach, _, m, _, _, h => by
    unfold lowerCode at h
    rw [lm_pure_run, Except.ok.injEq, Prod.mk.injEq] at h
    exact ⟨h.2 ▸ Nat.le_refl _, h.1 ▸ rfl⟩
  | .oset x i y k, c, m, e, m', h => by
    conv at h => lhs; arg 1; unfold lowerCode
    rw [lm_bind_run] at h; rcases h with ⟨⟨xa, _⟩, s, hxv, h1⟩
    obtain ⟨rfl, _⟩ := cvar_run_eq c x m hxv; dsimp only at h1
    rw [lm_bind_run] at h1; rcases h1 with ⟨ya, u, hyv, h2⟩
    obtain ⟨rfl, _⟩ := argAt_run_eq c y .tobject m hyv
    have ht := storeAt_track i64 ya xa (8 + 8 * i) none m m _ _
      (fun w hw _ _ _ _ h3 =>
        have ⟨hle, hge⟩ := lowerCode_bindersGe env k c w h3
        ⟨hle, lExprBindersGe_mono hw _ hge, h3⟩) trivial (Nat.le_refl _) h2
    exact ⟨ht.1, ht.2.1⟩
  | .uset x i y k, c, m, e, m', h => by
    conv at h => lhs; arg 1; unfold lowerCode
    rw [lm_bind_run] at h; rcases h with ⟨⟨ya, _⟩, s, hyv, h1⟩
    obtain ⟨rfl, _⟩ := cvar_run_eq c y m hyv; dsimp only at h1
    rw [lm_bind_run] at h1; rcases h1 with ⟨⟨xa, _⟩, u, hxv, h2⟩
    obtain ⟨rfl, _⟩ := cvar_run_eq c x m hxv; dsimp only at h2
    have ht := storeAt_track i64 ya xa (8 + 8 * i) none m m _ _
      (fun w hw _ _ _ _ h3 =>
        have ⟨hle, hge⟩ := lowerCode_bindersGe env k c w h3
        ⟨hle, lExprBindersGe_mono hw _ hge, h3⟩) trivial (Nat.le_refl _) h2
    exact ⟨ht.1, ht.2.1⟩
  | .sset x n o y t k, c, m, e, m', h => by
    conv at h => lhs; arg 1; unfold lowerCode
    rw [lm_bind_run] at h; rcases h with ⟨ya, s, hyv, h1⟩
    obtain ⟨rfl, _⟩ := argAt_run_eq c (.var y) t m hyv
    rw [lm_bind_run] at h1; rcases h1 with ⟨⟨xa, _⟩, u, hxv, h2⟩
    obtain ⟨rfl, _⟩ := cvar_run_eq c x m hxv; dsimp only at h2
    have ht := storeAt_track t.toTTy ya xa (8 + 8 * n + o) none m m _ _
      (fun w hw _ _ _ _ h3 =>
        have ⟨hle, hge⟩ := lowerCode_bindersGe env k c w h3
        ⟨hle, lExprBindersGe_mono hw _ hge, h3⟩) trivial (Nat.le_refl _) h2
    exact ⟨ht.1, ht.2.1⟩
  | .setTag x cidx k, c, m, e, m', h => by
    conv at h => lhs; arg 1; unfold lowerCode
    rw [lm_bind_run] at h; rcases h with ⟨⟨xa, _⟩, s, hxv, h1⟩
    obtain ⟨rfl, _⟩ := cvar_run_eq c x m hxv; dsimp only at h1
    have ht := storeAt_track i8 (imm 8 cidx) xa 7 none m m _ _
      (fun w hw _ _ _ _ h3 =>
        have ⟨hle, hge⟩ := lowerCode_bindersGe env k c w h3
        ⟨hle, lExprBindersGe_mono hw _ hge, h3⟩) trivial (Nat.le_refl _) h1
    exact ⟨ht.1, ht.2.1⟩
  | .inc x n chk k, c, m, e, m', h => by
    conv at h => lhs; arg 1; unfold lowerCode
    rw [lm_bind_run] at h; rcases h with ⟨⟨xa, xt⟩, s, hxv, h1⟩
    obtain ⟨rfl, _⟩ := cvar_run_eq c x m hxv; dsimp only at h1
    have ht := emitInc_track xa xt n chk none m m _ _
      (fun w hw _ _ _ _ h3 =>
        have ⟨hle, hge⟩ := lowerCode_bindersGe env k c w h3
        ⟨hle, lExprBindersGe_mono hw _ hge, h3⟩) trivial (Nat.le_refl _) h1
    exact ⟨ht.1, ht.2.1⟩
  | .dec x n chk k, c, m, e, m', h => by
    conv at h => lhs; arg 1; unfold lowerCode
    rw [lm_bind_run] at h; rcases h with ⟨⟨xa, xt⟩, s, hxv, h1⟩
    obtain ⟨rfl, _⟩ := cvar_run_eq c x m hxv; dsimp only at h1
    have ht := emitDec_track c.rt xa xt n chk none m m _ _
      (fun w hw _ _ _ _ h3 =>
        have ⟨hle, hge⟩ := lowerCode_bindersGe env k c w h3
        ⟨hle, lExprBindersGe_mono hw _ hge, h3⟩) trivial (Nat.le_refl _) h1
    exact ⟨ht.1, ht.2.1⟩
  | .del x k, c, m, e, m', h => by
    conv at h => lhs; arg 1; unfold lowerCode
    rw [lm_bind_run] at h; rcases h with ⟨⟨xa, _⟩, s, hxv, h1⟩
    obtain ⟨rfl, _⟩ := cvar_run_eq c x m hxv; dsimp only at h1
    have ht := call0_track "lcnf_free_obj" [i64, i64] [c.rt, xa] none m m _ _
      (fun w hw _ _ _ _ h3 =>
        have ⟨hle, hge⟩ := lowerCode_bindersGe env k c w h3
        ⟨hle, lExprBindersGe_mono hw _ hge, h3⟩) trivial (Nat.le_refl _) h1
    exact ⟨ht.1, ht.2.1⟩

theorem lowerAlts_bindersGe (env : LEnv) :
    ∀ (alts : List (LcPat × LcCode)) (c : LCtx) (base m : Nat),
      base ≤ m → AltsTrack none base m (lowerAlts env c alts) (lowerAlts env c alts)
  | [], _, _, _, _ => trivial
  | (_, b) :: rest, c, base, m, hbm =>
    ⟨rfl, fun u hu _ _ _ _ h1 =>
      have ⟨hle, hge⟩ := lowerCode_bindersGe env b c u h1
      ⟨hle, lExprBindersGe_mono (Nat.le_trans hbm hu) _ hge, h1⟩,
     lowerAlts_bindersGe env rest c base m hbm⟩
end

private theorem track0_step {env : LEnv} {c₁ c₂ : LCtx} {k₁ k₂ : LcCode} {w : Nat}
    (h : ∀ {e m'}, (lowerCode env c₁ k₁).run w = .ok (e, m') →
      (lowerCode env c₂ k₂).run w = .ok (e, m')) :
    LMTrack none 0 w (lowerCode env c₁ k₁) (lowerCode env c₂ k₂) :=
  fun _ _ _ _ h1 =>
    have ⟨hle, hge⟩ := lowerCode_bindersGe env k₁ c₁ w h1
    ⟨hle, lExprBindersGe_mono (Nat.zero_le w) _ hge, h h1⟩

private theorem AlphaCtx.toVarWidthEq {σ τ : List (Nat × Nat)} {bound next : Nat}
    {c₁ c₂ : LCtx} (ha : AlphaCtx σ τ bound next c₁ c₂) :
    VarWidthEq σ (fun z => decide (z < bound)) c₁ c₂ :=
  ⟨ha.fn_eq, ha.rt_eq, fun z hz a t₁ hlu => by
    rw [decide_eq_true_eq] at hz
    exact ⟨t₁, (ha.vars_eq z hz).symm.trans hlu, rfl⟩⟩

private theorem argUsesVar_lt_of_max {a : LcArg} {bound z : Nat}
    (hm : maxIdArg a < bound) (hu : argUsesVar z a = true) : z < bound := by
  cases a with
  | erased => cases hu
  | var x =>
    dsimp only [argUsesVar] at hu; rw [beq_iff_eq.mp hu]; exact hm

private theorem argsUseVar_lt_of_max :
    ∀ {as : List LcArg} {bound z : Nat},
      maxIdArgs as < bound → argsUseVar z as = true → z < bound
  | [], _, _, _, hu => by cases hu
  | a :: as, bound, z, hm, hu => by
    dsimp only [maxIdArgs, argsUseVar] at hm hu
    rw [Bool.or_eq_true] at hu
    rcases hu with h1 | h2
    · exact argUsesVar_lt_of_max (Nat.lt_of_le_of_lt (Nat.le_max_left ..) hm) h1
    · exact argsUseVar_lt_of_max (Nat.lt_of_le_of_lt (Nat.le_max_right ..) hm) h2

private theorem valUsesVar_lt_of_max {v : LcVal} {bound z : Nat}
    (hm : maxIdVal v < bound) (hu : valUsesVar z v = true) : z < bound := by
  cases v with
  | lit _ | erased => cases hu
  | ap f as =>
    dsimp only [maxIdVal, valUsesVar] at hm hu; rw [Bool.or_eq_true] at hu
    rcases hu with h1 | h2
    · rw [beq_iff_eq.mp h1]; exact Nat.lt_of_le_of_lt (Nat.le_max_left ..) hm
    · exact argsUseVar_lt_of_max (Nat.lt_of_le_of_lt (Nat.le_max_right ..) hm) h2
  | ctor _ as | fap _ as | pap _ as =>
    exact argsUseVar_lt_of_max hm hu
  | oproj _ w | uproj _ w | sproj _ _ w | reset _ w | box _ w | unbox w | isShared w =>
    dsimp only [maxIdVal, valUsesVar] at hm hu; rw [beq_iff_eq.mp hu]; exact hm
  | reuse w _ _ as =>
    dsimp only [maxIdVal, valUsesVar] at hm hu; rw [Bool.or_eq_true] at hu
    rcases hu with h1 | h2
    · rw [beq_iff_eq.mp h1]; exact Nat.lt_of_le_of_lt (Nat.le_max_left ..) hm
    · exact argsUseVar_lt_of_max (Nat.lt_of_le_of_lt (Nat.le_max_right ..) hm) h2

private theorem alphaRename_isSelfTail {σ τ : List (Nat × Nat)} {bound next : Nat}
    {c₁ c₂ : LCtx} (ha : AlphaCtx σ τ bound next c₁ c₂)
    (fn : String) (arity x : Nat) (ty : LcTy) (v : LcVal) (k : LcCode)
    (_hx : x < bound) (hk : maxIdCode k < bound) :
    isSelfTail fn arity
      (.let_ next ty (renVal σ v) (alphaRenameCode ((x, next) :: σ) τ (next + 1) k).1) =
    isSelfTail fn arity (.let_ x ty v k) := by
  cases v <;> try rfl
  rename_i f as; dsimp only [renVal]
  match k with
  | .ret .erased => rfl
  | .ret (.var y) =>
    dsimp only [maxIdCode, maxIdArg] at hk
    dsimp only [alphaRenameCode, renArg, isSelfTail]
    rw [renArgs_length]
    have heq : (next == renVar ((x, next) :: σ) y) = (x == y) := by
      dsimp only [renVar, List.lookup]
      cases hyx : y == x
      · have hne : x ≠ y := fun h => by rw [h, beq_self_eq_true] at hyx; cases hyx
        simp only [Option.getD, beq_eq_false_iff_ne.mpr hne]
        exact beq_eq_false_iff_ne.mpr (Nat.ne_of_gt (renVar_lt_next ha hk))
      · rw [beq_iff_eq.mp hyx]; simp [Option.getD]
    rw [heq]
  | .let_ _ _ _ k₁ =>
    dsimp only [alphaRenameCode]; rcases alphaRenameCode _ _ _ k₁ with ⟨_, _⟩; rfl
  | .jp _ ps₁ b₁ k₁ =>
    dsimp only [alphaRenameCode]
    rcases freshParams _ _ ps₁ with ⟨_, _, _⟩
    rcases alphaRenameCode _ _ _ b₁ with ⟨_, _⟩
    rcases alphaRenameCode _ _ _ k₁ with ⟨_, _⟩; rfl
  | .jmp .. => rfl
  | .cases _ alts₁ =>
    dsimp only [alphaRenameCode]; rcases alphaRenameAlts _ _ _ alts₁ with ⟨_, _⟩; rfl
  | .unreach => rfl
  | .oset _ _ _ k₁ | .uset _ _ _ k₁ | .sset _ _ _ _ _ k₁
  | .setTag _ _ k₁ | .inc _ _ _ k₁ | .dec _ _ _ k₁ | .del _ k₁ =>
    dsimp only [alphaRenameCode]; rcases alphaRenameCode _ _ _ k₁ with ⟨_, _⟩; rfl

private theorem alpha_cvar_ok {σ τ : List (Nat × Nat)} {bound next : Nat} {c₁ c₂ : LCtx}
    (ha : AlphaCtx σ τ bound next c₁ c₂) {x : Nat} (hx : x < bound) {n : Nat}
    {p : LArg × LcTy} {s : Nat} (h : (c₁.var x).run n = .ok (p, s)) :
    n = s ∧ (c₂.var (renVar σ x)).run n = .ok (p, n) := by
  obtain ⟨rfl, hlu⟩ := cvar_run_eq c₁ x n h
  exact ⟨rfl, by dsimp [LCtx.var]; rw [← ha.vars_eq x hx, hlu]; rfl⟩

mutual
private theorem alphaRenameCode_lower_ok (env : LEnv) :
    ∀ (code : LcCode) {σ τ : List (Nat × Nat)} {bound next : Nat} {c₁ c₂ : LCtx},
      maxIdCode code < bound →
      AlphaCtx σ τ bound next c₁ c₂ →
      ∀ {n : Nat} {e : LExpr} {n' : Nat},
        (lowerCode env c₁ code).run n = .ok (e, n') →
        (lowerCode env c₂ (alphaRenameCode σ τ next code).1).run n = .ok (e, n')
  | .let_ x ty v k, σ, τ, bound, next, c₁, c₂, hmax, ha, n, e, n', h => by
    simp only [maxIdCode, Nat.max_lt] at hmax; rcases hmax with ⟨hx, hv, hk⟩
    have his := alphaRename_isSelfTail ha c₂.fn c₂.params.length x ty v k hx hk
    dsimp only [alphaRenameCode]
    rcases hak : alphaRenameCode ((x, next) :: σ) τ (next + 1) k with ⟨k', next'⟩
    rw [hak] at his; dsimp only at his ⊢
    conv at h => lhs; arg 1; unfold lowerCode
    conv => lhs; arg 1; unfold lowerCode
    cases hst₁ : selfTailJump? c₁ (.let_ x ty v k) with
    | some jump₁ =>
      rw [hst₁] at h; unfold selfTailJump? at hst₁
      cases v <;> try (cases hst₁; done)
      rename_i f as
      cases hl₁ : c₁.loop? <;> rw [hl₁] at hst₁
      · cases hst₁
      · rename_i lbl; dsimp only at hst₁
        by_cases his₁ : isSelfTail c₁.fn c₁.params.length (.let_ x ty (.fap f as) k) = true
        · simp only [his₁, ↓reduceIte, Option.some.injEq] at hst₁; subst hst₁
          have his₂ : isSelfTail c₂.fn c₂.params.length
              (.let_ next ty (renVal σ (.fap f as)) k') = true := by
            rw [his, ← ha.fn_eq, ← ha.params_eq]; exact his₁
          have hl₂ : c₂.loop? = some lbl := ha.loop_eq.symm.trans hl₁
          have hst₂ : selfTailJump? c₂ (.let_ next ty (.fap f (renArgs σ as)) k') = some (do
              let args ← ((renArgs σ as).zip c₂.params).mapM fun (a, t) => argAt c₂ a t
              pure (.jump lbl (c₂.params.map LcTy.toTTy) args)) := by
            unfold selfTailJump?; dsimp only [renVal] at his₂; simp [hl₂, his₂]
          dsimp only [renVal]; rw [hst₂, ← ha.params_eq]
          exact lm_bind_ok_left
            (ren_mapM_zip_tys_ok ha.toVarWidthEq as c₁.params fun z hz =>
              decide_eq_true (argsUseVar_lt_of_max hv hz)) h
        · simp [his₁] at hst₁
    | none =>
      rw [hst₁] at h
      have hst₂ : selfTailJump? c₂ (.let_ next ty (renVal σ v) k') = none := by
        unfold selfTailJump? at hst₁ ⊢
        cases v <;> try rfl
        rename_i f as; dsimp only [renVal] at his ⊢
        rw [← ha.loop_eq]; cases hl₁ : c₁.loop?
        · rfl
        · rw [hl₁] at hst₁; dsimp only at hst₁ ⊢
          by_cases hcond : isSelfTail c₁.fn c₁.params.length (.let_ x ty (.fap f as) k) = true
          · simp [hcond] at hst₁
          · have hcond₂ : isSelfTail c₂.fn c₂.params.length
                (.let_ next ty (.fap f (renArgs σ as)) k') = false := by
              rw [his, ← ha.fn_eq, ← ha.params_eq]
              exact Bool.eq_false_iff.mpr hcond
            simp [hcond₂]
      rw [hst₂]
      have hmid : (lowerVal env c₁ ty v (fun r => lowerCode env (c₂.bind next r ty) k')).run n =
          .ok (e, n') :=
        lm_same_of_track (lowerVal_track env c₁ ty v none 0 n _ _
          fun _ _ r => track0_step fun h1 => by
            have h2 := alphaRenameCode_lower_ok env k hk (ha.pushVar hx r ty) h1
            rw [hak] at h2; exact h2) h
      exact lowerVal_renVal_ok env ha.toVarWidthEq ty v
        (fun z hz => decide_eq_true (valUsesVar_lt_of_max hv hz)) _ hmid
  | .jp j ps b k, σ, τ, bound, next, c₁, c₂, hmax, ha, n, e, n', h => by
    simp only [maxIdCode, Nat.max_lt] at hmax
    rcases hmax with ⟨hj, hps, hb_max, hk_max⟩
    dsimp only [alphaRenameCode]
    rcases hfp : freshParams σ (next + 1) ps with ⟨ps', σb, next1⟩
    rcases hab : alphaRenameCode σb ((j, next) :: τ) next1 b with ⟨b', next2⟩
    rcases hak : alphaRenameCode σ ((j, next) :: τ) next2 k with ⟨k', next3⟩
    dsimp only
    conv at h => lhs; arg 1; unfold lowerCode
    conv => lhs; arg 1; unfold lowerCode
    let ts := ps.map (·.ty.toTTy)
    have hpvs_eq : ∀ (qs : List LcParam),
        (qs.mapM fun p => freshVar p.ty.toTTy) =
          ((qs.map (·.ty)).map LcTy.toTTy).mapM freshVar := by
      intro qs; induction qs with
      | nil => rfl
      | cons q qs ih => simp only [List.map_cons, List.mapM_cons, ih]
    rw [lm_bind_run] at h; rcases h with ⟨lbl, s, hlbl, h1⟩
    rw [fresh_run, Except.ok.injEq, Prod.mk.injEq] at hlbl; rcases hlbl with ⟨rfl, rfl⟩
    rw [lm_bind_run] at h1; rcases h1 with ⟨pvs, u, hpvs, h2⟩
    rw [hpvs_eq ps] at hpvs
    have hts_eq : (ps.map (·.ty)).map LcTy.toTTy = ts := by
      dsimp only [ts]; clear h2 hpvs; induction ps <;> simp [*]
    rw [hts_eq, mapM_freshVar_run, Except.ok.injEq, Prod.mk.injEq] at hpvs
    rcases hpvs with ⟨rfl, rfl⟩
    rw [lm_bind_run] at h2; rcases h2 with ⟨eb, q, heb, h3⟩
    rw [lm_bind_run] at h3; rcases h3 with ⟨ek, r, hek, hpure⟩
    rw [lm_pure_run, Except.ok.injEq, Prod.mk.injEq] at hpure
    rcases hpure with ⟨he_eq, hn'_eq⟩; subst he_eq; subst hn'_eq
    have ha_jp := ha.pushJp hj n (ps.map (·.ty))
    have hlen : ((mkFreshVars ts (n + 1)).map vArg).length = ps.length := by
      rw [List.length_map, mkFreshVars_length]; simp [ts]
    have hspec := freshParams_spec ps σ ((j, next) :: τ) bound (next + 1)
      { c₁ with jps := (j, n, ps.map (·.ty)) :: c₁.jps }
      { c₂ with jps := (next, n, ps.map (·.ty)) :: c₂.jps }
      ((mkFreshVars ts (n + 1)).map vArg) hlen hps ha_jp
    rw [hfp] at hspec; rcases hspec with ⟨_, htys, hle1, ha_b⟩
    have heb' := alphaRenameCode_lower_ok env b hb_max ha_b heb
    rw [hab] at heb'; dsimp only at heb'
    have hle12 := alphaRenameCode_next_le b σb ((j, next) :: τ) next1
    rw [hab] at hle12; dsimp only at hle12
    have hek' := alphaRenameCode_lower_ok env k hk_max
      (ha_jp.mono_next (Nat.le_trans hle1 hle12)) hek
    rw [hak] at hek'; dsimp only at hek'
    rw [htys]
    rw [lm_bind_run]; refine ⟨n, n + 1, rfl, ?_⟩
    rw [lm_bind_run]; refine ⟨mkFreshVars ts (n + 1), n + 1 + ts.length, ?_, ?_⟩
    · rw [hpvs_eq ps', htys, hts_eq]; exact mapM_freshVar_run ts (n + 1)
    · rw [lm_bind_run]; refine ⟨eb, q, heb', ?_⟩
      rw [lm_bind_run]; exact ⟨ek, r, hek', rfl⟩
  | .jmp j as, σ, τ, bound, next, c₁, c₂, hmax, ha, n, e, n', h => by
    simp only [maxIdCode, Nat.max_lt] at hmax; rcases hmax with ⟨hj, has⟩
    dsimp only [alphaRenameCode]; unfold lowerCode at h ⊢
    rw [← ha.jps_eq j hj, ← ha.fn_eq, renArgs_length]
    cases hj₁ : c₁.jps.lookup j <;> rw [hj₁] at h
    · cases h
    · rename_i p; rcases p with ⟨lbl, ts⟩; dsimp only at h ⊢
      by_cases hbad : (as.length != ts.length) = true
      · simp only [hbad, ↓reduceIte] at h; cases h
      · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at h ⊢
        exact lm_bind_ok_left
          (ren_mapM_zip_tys_ok ha.toVarWidthEq as ts fun z hz =>
            decide_eq_true (argsUseVar_lt_of_max has hz)) h
  | .cases x alts, σ, τ, bound, next, c₁, c₂, hmax, ha, n, e, n', h => by
    simp only [maxIdCode, Nat.max_lt] at hmax; rcases hmax with ⟨hx, halts⟩
    dsimp only [alphaRenameCode]
    rcases haa : alphaRenameAlts σ τ next alts with ⟨alts', next'⟩
    dsimp only; unfold lowerCode at h ⊢
    have hmid : (lowerCases c₁ x (lowerAlts env c₂ alts')).run n = .ok (e, n') :=
      lm_same_of_track (lowerCases_track c₁ x
        (alphaRenameAlts_lower_ok env alts halts ha haa n)) h
    rw [lowerCases_eq] at hmid ⊢
    rw [lm_bind_run] at hmid ⊢; rcases hmid with ⟨p, s, hxv, hb⟩
    obtain ⟨rfl, hxv₂⟩ := alpha_cvar_ok ha hx hxv
    exact ⟨p, n, hxv₂, hb⟩
  | .ret a, σ, τ, bound, next, c₁, c₂, hmax, ha, n, e, n', h => by
    dsimp only [alphaRenameCode]; unfold lowerCode at h ⊢
    rw [← ha.ret_eq]
    exact lm_bind_ok_left
      (ren_argAt_ok ha.toVarWidthEq c₁.retTy fun z hz =>
        decide_eq_true (argUsesVar_lt_of_max hmax hz)) h
  | .unreach, _, _, _, _, _, _, _, ha, _, _, _, h => by
    dsimp only [alphaRenameCode]; unfold lowerCode at h ⊢; rw [← ha.rt_eq]; exact h
  | .oset x i y k, σ, τ, bound, next, c₁, c₂, hmax, ha, n, e, n', h => by
    simp only [maxIdCode, Nat.max_lt] at hmax; rcases hmax with ⟨hx, hy, hk⟩
    dsimp only [alphaRenameCode]
    rcases hak : alphaRenameCode σ τ next k with ⟨k', next'⟩; dsimp only
    conv at h => lhs; arg 1; unfold lowerCode
    conv => lhs; arg 1; unfold lowerCode
    rw [lm_bind_run] at h ⊢; rcases h with ⟨⟨xa, xt⟩, s, hxv, h1⟩
    obtain ⟨rfl, hxv₂⟩ := alpha_cvar_ok ha hx hxv
    refine ⟨(xa, xt), n, hxv₂, ?_⟩; dsimp only at h1 ⊢
    rw [lm_bind_run] at h1 ⊢; rcases h1 with ⟨ya, u, hyv, h2⟩
    refine ⟨ya, u, ren_argAt_ok ha.toVarWidthEq .tobject
      (fun z hz => decide_eq_true (argUsesVar_lt_of_max hy hz)) n ya u hyv, ?_⟩
    exact lm_same_of_track (storeAt_track i64 ya xa (8 + 8 * i) none 0 u _ _
      fun _ _ => track0_step fun h3 => by
        have h4 := alphaRenameCode_lower_ok env k hk ha h3; rw [hak] at h4; exact h4) h2
  | .uset x i y k, σ, τ, bound, next, c₁, c₂, hmax, ha, n, e, n', h => by
    simp only [maxIdCode, Nat.max_lt] at hmax; rcases hmax with ⟨hx, hy, hk⟩
    dsimp only [alphaRenameCode]
    rcases hak : alphaRenameCode σ τ next k with ⟨k', next'⟩; dsimp only
    conv at h => lhs; arg 1; unfold lowerCode
    conv => lhs; arg 1; unfold lowerCode
    rw [lm_bind_run] at h ⊢; rcases h with ⟨⟨ya, yt⟩, s, hyv, h1⟩
    obtain ⟨rfl, hyv₂⟩ := alpha_cvar_ok ha hy hyv
    refine ⟨(ya, yt), n, hyv₂, ?_⟩; dsimp only at h1 ⊢
    rw [lm_bind_run] at h1 ⊢; rcases h1 with ⟨⟨xa, xt⟩, u, hxv, h2⟩
    obtain ⟨rfl, hxv₂⟩ := alpha_cvar_ok ha hx hxv
    refine ⟨(xa, xt), n, hxv₂, ?_⟩; dsimp only at h2 ⊢
    exact lm_same_of_track (storeAt_track i64 ya xa (8 + 8 * i) none 0 n _ _
      fun _ _ => track0_step fun h3 => by
        have h4 := alphaRenameCode_lower_ok env k hk ha h3; rw [hak] at h4; exact h4) h2
  | .sset x m o y t k, σ, τ, bound, next, c₁, c₂, hmax, ha, n, e, n', h => by
    simp only [maxIdCode, Nat.max_lt] at hmax; rcases hmax with ⟨hx, hy, hk⟩
    dsimp only [alphaRenameCode]
    rcases hak : alphaRenameCode σ τ next k with ⟨k', next'⟩; dsimp only
    conv at h => lhs; arg 1; unfold lowerCode
    conv => lhs; arg 1; unfold lowerCode
    rw [lm_bind_run] at h ⊢; rcases h with ⟨ya, s, hyv, h1⟩
    have hy_ok : (argAt c₂ (.var (renVar σ y)) t).run n = .ok (ya, s) :=
      ren_argAt_ok ha.toVarWidthEq (a := .var y) t
        (fun z hz => decide_eq_true (argUsesVar_lt_of_max (a := .var y) hy hz)) n ya s hyv
    refine ⟨ya, s, hy_ok, ?_⟩
    rw [lm_bind_run] at h1 ⊢; rcases h1 with ⟨⟨xa, xt⟩, u, hxv, h2⟩
    obtain ⟨rfl, hxv₂⟩ := alpha_cvar_ok ha hx hxv
    refine ⟨(xa, xt), s, hxv₂, ?_⟩; dsimp only at h2 ⊢
    exact lm_same_of_track (storeAt_track t.toTTy ya xa (8 + 8 * m + o) none 0 s _ _
      fun _ _ => track0_step fun h3 => by
        have h4 := alphaRenameCode_lower_ok env k hk ha h3; rw [hak] at h4; exact h4) h2
  | .setTag x cidx k, σ, τ, bound, next, c₁, c₂, hmax, ha, n, e, n', h => by
    simp only [maxIdCode, Nat.max_lt] at hmax; rcases hmax with ⟨hx, hk⟩
    dsimp only [alphaRenameCode]
    rcases hak : alphaRenameCode σ τ next k with ⟨k', next'⟩; dsimp only
    conv at h => lhs; arg 1; unfold lowerCode
    conv => lhs; arg 1; unfold lowerCode
    rw [lm_bind_run] at h ⊢; rcases h with ⟨⟨xa, xt⟩, s, hxv, h1⟩
    obtain ⟨rfl, hxv₂⟩ := alpha_cvar_ok ha hx hxv
    refine ⟨(xa, xt), n, hxv₂, ?_⟩; dsimp only at h1 ⊢
    exact lm_same_of_track (storeAt_track i8 (imm 8 cidx) xa 7 none 0 n _ _
      fun _ _ => track0_step fun h3 => by
        have h4 := alphaRenameCode_lower_ok env k hk ha h3; rw [hak] at h4; exact h4) h1
  | .inc x m chk k, σ, τ, bound, next, c₁, c₂, hmax, ha, n, e, n', h => by
    simp only [maxIdCode, Nat.max_lt] at hmax; rcases hmax with ⟨hx, hk⟩
    dsimp only [alphaRenameCode]
    rcases hak : alphaRenameCode σ τ next k with ⟨k', next'⟩; dsimp only
    conv at h => lhs; arg 1; unfold lowerCode
    conv => lhs; arg 1; unfold lowerCode
    rw [lm_bind_run] at h ⊢; rcases h with ⟨⟨xa, xt⟩, s, hxv, h1⟩
    obtain ⟨rfl, hxv₂⟩ := alpha_cvar_ok ha hx hxv
    refine ⟨(xa, xt), n, hxv₂, ?_⟩; dsimp only at h1 ⊢
    exact lm_same_of_track (emitInc_track xa xt m chk none 0 n _ _
      fun _ _ => track0_step fun h3 => by
        have h4 := alphaRenameCode_lower_ok env k hk ha h3; rw [hak] at h4; exact h4) h1
  | .dec x m chk k, σ, τ, bound, next, c₁, c₂, hmax, ha, n, e, n', h => by
    simp only [maxIdCode, Nat.max_lt] at hmax; rcases hmax with ⟨hx, hk⟩
    dsimp only [alphaRenameCode]
    rcases hak : alphaRenameCode σ τ next k with ⟨k', next'⟩; dsimp only
    conv at h => lhs; arg 1; unfold lowerCode
    conv => lhs; arg 1; unfold lowerCode
    rw [← ha.rt_eq]
    rw [lm_bind_run] at h ⊢; rcases h with ⟨⟨xa, xt⟩, s, hxv, h1⟩
    obtain ⟨rfl, hxv₂⟩ := alpha_cvar_ok ha hx hxv
    refine ⟨(xa, xt), n, hxv₂, ?_⟩; dsimp only at h1 ⊢
    exact lm_same_of_track (emitDec_track c₁.rt xa xt m chk none 0 n _ _
      fun _ _ => track0_step fun h3 => by
        have h4 := alphaRenameCode_lower_ok env k hk ha h3; rw [hak] at h4; exact h4) h1
  | .del x k, σ, τ, bound, next, c₁, c₂, hmax, ha, n, e, n', h => by
    simp only [maxIdCode, Nat.max_lt] at hmax; rcases hmax with ⟨hx, hk⟩
    dsimp only [alphaRenameCode]
    rcases hak : alphaRenameCode σ τ next k with ⟨k', next'⟩; dsimp only
    conv at h => lhs; arg 1; unfold lowerCode
    conv => lhs; arg 1; unfold lowerCode
    rw [← ha.rt_eq]
    rw [lm_bind_run] at h ⊢; rcases h with ⟨⟨xa, xt⟩, s, hxv, h1⟩
    obtain ⟨rfl, hxv₂⟩ := alpha_cvar_ok ha hx hxv
    refine ⟨(xa, xt), n, hxv₂, ?_⟩; dsimp only at h1 ⊢
    exact lm_same_of_track (call0_track "lcnf_free_obj" [i64, i64] [c₁.rt, xa] none 0 n _ _
      fun _ _ => track0_step fun h3 => by
        have h4 := alphaRenameCode_lower_ok env k hk ha h3; rw [hak] at h4; exact h4) h1

private theorem alphaRenameAlts_lower_ok (env : LEnv) :
    ∀ (alts : List (LcPat × LcCode)) {σ τ : List (Nat × Nat)} {bound next : Nat}
      {c₁ c₂ : LCtx} {alts' : List (LcPat × LcCode)} {next' : Nat},
      maxIdAlts alts < bound →
      AlphaCtx σ τ bound next c₁ c₂ →
      alphaRenameAlts σ τ next alts = (alts', next') →
      ∀ (m : Nat), AltsTrack none 0 m (lowerAlts env c₁ alts) (lowerAlts env c₂ alts')
  | [], _, _, _, _, _, _, _, _, _, _, heq, _ => by
    dsimp only [alphaRenameAlts] at heq; injection heq with h1 _; subst h1; trivial
  | (p, b) :: rest, σ, τ, bound, next, c₁, c₂, _, _, hmax, ha, heq, m => by
    simp only [maxIdAlts, Nat.max_lt] at hmax; rcases hmax with ⟨hb_max, hr_max⟩
    dsimp only [alphaRenameAlts] at heq
    rcases hab : alphaRenameCode σ τ next b with ⟨b', next1⟩
    rcases har : alphaRenameAlts σ τ next1 rest with ⟨rest', next2⟩
    rw [hab, har] at heq; injection heq with h1 _; subst h1
    have hle1 := alphaRenameCode_next_le b σ τ next; rw [hab] at hle1; dsimp only at hle1
    refine ⟨rfl, fun _ _ => track0_step fun h1 => ?_,
      alphaRenameAlts_lower_ok env rest hr_max (ha.mono_next hle1) har m⟩
    have h2 := alphaRenameCode_lower_ok env b hb_max ha h1; rw [hab] at h2; exact h2
end

theorem freshParams_ids_ge :
    ∀ (ps : List LcParam) (σ : List (Nat × Nat)) (next : Nat) (p' : LcParam),
      p' ∈ (freshParams σ next ps).1 → next ≤ p'.id
  | [], _, _, _, h => by cases h
  | p :: ps, σ, next, p', h => by
    dsimp only [freshParams] at h
    rcases hfp : freshParams ((p.id, next) :: σ) (next + 1) ps with ⟨ps', σ', next'⟩
    rw [hfp] at h
    rcases List.mem_cons.mp h with rfl | htl
    · exact Nat.le_refl _
    · have ih := freshParams_ids_ge ps ((p.id, next) :: σ) (next + 1) p'
      rw [hfp] at ih; exact Nat.le_trans (Nat.le_succ _) (ih htl)

mutual
theorem alphaRenameCode_countJmp_zero (j base : Nat) (hjb : j < base) :
    ∀ (code : LcCode) (σ τ : List (Nat × Nat)) (next : Nat),
      base ≤ next →
      (∀ k v, τ.lookup k = some v → base ≤ v) →
      ((τ.lookup j).isSome = true ∨ countJmp j code = 0) →
      countJmp j (alphaRenameCode σ τ next code).1 = 0
  | .let_ x _ _ k, σ, τ, next, hbn, hτ, h0 => by
    dsimp only [alphaRenameCode]
    rcases hak : alphaRenameCode ((x, next) :: σ) τ (next + 1) k with ⟨k', _⟩
    have ih := alphaRenameCode_countJmp_zero j base hjb k ((x, next) :: σ) τ (next + 1)
      (Nat.le_trans hbn (Nat.le_succ _)) hτ h0
    rw [hak] at ih; exact ih
  | .jp j₁ ps b k, σ, τ, next, hbn, hτ, h0 => by
    dsimp only [alphaRenameCode]
    rcases hfp : freshParams σ (next + 1) ps with ⟨ps', σb, next1⟩
    rcases hab : alphaRenameCode σb ((j₁, next) :: τ) next1 b with ⟨b', next2⟩
    rcases hak : alphaRenameCode σ ((j₁, next) :: τ) next2 k with ⟨k', next3⟩
    have hfp_le : next + 1 ≤ next1 := by
      have haux : ∀ (qs : List LcParam) (s : List (Nat × Nat)) (m : Nat),
          m ≤ (freshParams s m qs).2.2 := by
        intro qs; induction qs with
        | nil => intro _ _; exact Nat.le_refl _
        | cons p qs ih =>
          intro s m; dsimp only [freshParams]
          rcases h1 : freshParams ((p.id, m) :: s) (m + 1) qs with ⟨_, _, n1⟩
          have ihn := ih ((p.id, m) :: s) (m + 1); rw [h1] at ihn
          dsimp only at ihn ⊢; omega
      have h0' := haux ps σ (next + 1); rw [hfp] at h0'; exact h0'
    have hle12 := alphaRenameCode_next_le b σb ((j₁, next) :: τ) next1
    rw [hab] at hle12; dsimp only at hle12
    have hτ' : ∀ k₀ v₀, (((j₁, next) :: τ).lookup k₀) = some v₀ → base ≤ v₀ := by
      intro k₀ v₀ hlu; dsimp only [List.lookup] at hlu
      cases hk₀ : k₀ == j₁
      · simp only [hk₀] at hlu; exact hτ k₀ v₀ hlu
      · simp only [hk₀, Option.some.injEq] at hlu; subst hlu; exact hbn
    have hne_jn : (j == next) = false :=
      beq_eq_false_iff_ne.mpr (Nat.ne_of_lt (Nat.lt_of_lt_of_le hjb hbn))
    dsimp only [countJmp] at h0 ⊢
    simp only [hne_jn, Bool.false_eq_true, ↓reduceIte]
    have hb0 : (((j₁, next) :: τ).lookup j).isSome = true ∨ countJmp j b = 0 := by
      dsimp only [List.lookup]
      cases hjj : j == j₁
      · simp only [hjj, Bool.false_eq_true, ↓reduceIte] at h0 ⊢
        rcases h0 with hs | hc
        · exact Or.inl hs
        · exact Or.inr (by omega)
      · exact Or.inl rfl
    have hk0 : (((j₁, next) :: τ).lookup j).isSome = true ∨ countJmp j k = 0 := by
      dsimp only [List.lookup]
      cases hjj : j == j₁
      · simp only [hjj, Bool.false_eq_true, ↓reduceIte] at h0 ⊢
        rcases h0 with hs | hc
        · exact Or.inl hs
        · exact Or.inr (by omega)
      · exact Or.inl rfl
    have ihb := alphaRenameCode_countJmp_zero j base hjb b σb ((j₁, next) :: τ) next1
      (by omega) hτ' hb0
    have ihk := alphaRenameCode_countJmp_zero j base hjb k σ ((j₁, next) :: τ) next2
      (by omega) hτ' hk0
    rw [hab] at ihb; rw [hak] at ihk; dsimp only at ihb ihk
    rw [ihb, ihk]
  | .jmp j₁ _, _, τ, _, _, hτ, h0 => by
    dsimp only [alphaRenameCode, countJmp, renJp] at h0 ⊢
    cases hlu : τ.lookup j₁ with
    | some v =>
      have hbv := hτ j₁ v hlu
      have hne : (j == v) = false :=
        beq_eq_false_iff_ne.mpr (Nat.ne_of_lt (Nat.lt_of_lt_of_le hjb hbv))
      simp [Option.getD, hne]
    | none =>
      dsimp only [Option.getD]
      by_cases hjj : (j == j₁) = true
      · rw [beq_iff_eq.mp hjj] at h0
        rcases h0 with hs | hc
        · rw [hlu] at hs; cases hs
        · simp at hc
      · simp [hjj]
  | .cases _ alts, σ, τ, next, hbn, hτ, h0 => by
    dsimp only [alphaRenameCode]
    rcases haa : alphaRenameAlts σ τ next alts with ⟨alts', _⟩
    have ih := alphaRenameAlts_countJmp_zero j base hjb alts σ τ next hbn hτ h0
    rw [haa] at ih; exact ih
  | .ret _, _, _, _, _, _, _ | .unreach, _, _, _, _, _, _ => rfl
  | .oset _ _ _ k, σ, τ, next, hbn, hτ, h0 | .uset _ _ _ k, σ, τ, next, hbn, hτ, h0
  | .sset _ _ _ _ _ k, σ, τ, next, hbn, hτ, h0 | .setTag _ _ k, σ, τ, next, hbn, hτ, h0
  | .inc _ _ _ k, σ, τ, next, hbn, hτ, h0 | .dec _ _ _ k, σ, τ, next, hbn, hτ, h0
  | .del _ k, σ, τ, next, hbn, hτ, h0 => by
    dsimp only [alphaRenameCode]
    rcases hak : alphaRenameCode σ τ next k with ⟨k', _⟩
    have ih := alphaRenameCode_countJmp_zero j base hjb k σ τ next hbn hτ h0
    rw [hak] at ih; exact ih

theorem alphaRenameAlts_countJmp_zero (j base : Nat) (hjb : j < base) :
    ∀ (alts : List (LcPat × LcCode)) (σ τ : List (Nat × Nat)) (next : Nat),
      base ≤ next →
      (∀ k v, τ.lookup k = some v → base ≤ v) →
      ((τ.lookup j).isSome = true ∨ countJmpAlts j alts = 0) →
      countJmpAlts j (alphaRenameAlts σ τ next alts).1 = 0
  | [], _, _, _, _, _, _ => rfl
  | (_, b) :: rest, σ, τ, next, hbn, hτ, h0 => by
    dsimp only [alphaRenameAlts]
    rcases hab : alphaRenameCode σ τ next b with ⟨b', next1⟩
    rcases har : alphaRenameAlts σ τ next1 rest with ⟨rest', next2⟩
    have hle1 := alphaRenameCode_next_le b σ τ next; rw [hab] at hle1; dsimp only at hle1
    dsimp only [countJmpAlts] at h0 ⊢
    have hb0 : (τ.lookup j).isSome = true ∨ countJmp j b = 0 := by
      rcases h0 with hs | hc
      · exact Or.inl hs
      · exact Or.inr (by omega)
    have hr0 : (τ.lookup j).isSome = true ∨ countJmpAlts j rest = 0 := by
      rcases h0 with hs | hc
      · exact Or.inl hs
      · exact Or.inr (by omega)
    have ihb := alphaRenameCode_countJmp_zero j base hjb b σ τ next hbn hτ hb0
    have ihr := alphaRenameAlts_countJmp_zero j base hjb rest σ τ next1 (by omega) hτ hr0
    rw [hab] at ihb; rw [har] at ihr; dsimp only at ihb ihr
    rw [ihb, ihr]
end

/-- Alpha-renaming a `.jp`'s parameters and body to fresh IDs `≥ base > maxId` preserves `JpSim`. -/
theorem JpSim.alpha_jp (env : LEnv) (j : Nat) (ps : List LcParam) (b k : LcCode)
    {base : Nat} (hps : maxIdParams ps < base) (hb : maxIdCode b < base) :
    let (ps', σ₀, next₀) := freshParams [] base ps
    let (b', _) := alphaRenameCode σ₀ [] next₀ b
    JpSim env (.jp j ps b k) (.jp j ps' b' k) := by
  rcases hfp : freshParams [] base ps with ⟨ps', σ₀, next₀⟩
  rcases hab : alphaRenameCode σ₀ [] next₀ b with ⟨b', next₁⟩
  dsimp only
  refine JpSim.of_single fun c n hwf n₁' e₁ hrun₁ => ?_
  obtain ⟨hle₁, _⟩ := lowerCode_bindersGe env (.jp j ps b k) c n hrun₁
  conv at hrun₁ => lhs; arg 1; unfold lowerCode
  let ts := ps.map (·.ty.toTTy)
  have hpvs_eq : ∀ (qs : List LcParam),
      (qs.mapM fun p => freshVar p.ty.toTTy) =
      ((qs.map (·.ty)).map LcTy.toTTy).mapM freshVar := by
    intro qs; induction qs with
    | nil => rfl
    | cons q qs ih => simp only [List.map_cons, List.mapM_cons, ih]
  have hts_eq : (ps.map (·.ty)).map LcTy.toTTy = ts := by
    dsimp only [ts]; induction ps <;> simp [*]
  rw [lm_bind_run] at hrun₁; rcases hrun₁ with ⟨lbl, s, hlbl, h1⟩
  rw [fresh_run, Except.ok.injEq, Prod.mk.injEq] at hlbl; rcases hlbl with ⟨rfl, rfl⟩
  rw [lm_bind_run] at h1; rcases h1 with ⟨pvs, u, hpvs, h2⟩
  rw [hpvs_eq ps, hts_eq, mapM_freshVar_run, Except.ok.injEq, Prod.mk.injEq] at hpvs
  rcases hpvs with ⟨rfl, rfl⟩
  rw [lm_bind_run] at h2; rcases h2 with ⟨eb₁, q₁, heb₁, h3⟩
  rw [lm_bind_run] at h3; rcases h3 with ⟨ek₁, r₁, hek₁, hp⟩
  rw [lm_pure_run, Except.ok.injEq, Prod.mk.injEq] at hp
  rcases hp with ⟨he₁_eq, hn₁_eq⟩; subst he₁_eq; subst hn₁_eq
  let c_jp : LCtx := { c with jps := (j, n, ps.map (·.ty)) :: c.jps }
  have ha₀ : AlphaCtx [] [] base base c_jp c_jp :=
    { hle := Nat.le_refl _, fn_eq := rfl, rt_eq := rfl, ret_eq := rfl
      params_eq := rfl, loop_eq := rfl
      σ_range := fun _ _ h => by cases h
      σ_inj := fun _ _ _ _ h => h
      vars_eq := fun _ _ => rfl
      τ_range := fun _ _ h => by cases h
      jps_eq := fun _ _ => rfl }
  have hlen : ((mkFreshVars ts (n + 1)).map vArg).length = ps.length := by
    rw [List.length_map, mkFreshVars_length]; simp [ts]
  have hspec := freshParams_spec ps [] [] base base c_jp c_jp
    ((mkFreshVars ts (n + 1)).map vArg) hlen hps ha₀
  rw [hfp] at hspec; rcases hspec with ⟨_, htys, _, ha_b⟩
  have heb₂ := alphaRenameCode_lower_ok env b hb ha_b heb₁
  rw [hab] at heb₂; dsimp only at heb₂
  refine ⟨hle₁, .group [(n, mkFreshVars ts (n + 1), eb₁)] ek₁, r₁, ?_, hle₁,
    fun _ _ _ _ _ _ _ _ _ _ ⟨rfl, rfl⟩ h1 => h1⟩
  conv => lhs; arg 1; unfold lowerCode
  rw [hab, htys]; dsimp only
  rw [lm_bind_run]; refine ⟨n, n + 1, rfl, ?_⟩
  rw [lm_bind_run]; refine ⟨mkFreshVars ts (n + 1), n + 1 + ts.length, ?_, ?_⟩
  · rw [hpvs_eq ps', htys, hts_eq]; exact mapM_freshVar_run ts (n + 1)
  · rw [lm_bind_run]; refine ⟨eb₁, q₁, heb₂, ?_⟩
    rw [lm_bind_run]; exact ⟨ek₁, r₁, hek₁, rfl⟩

/-! ## 5. Alpha-Safe Variable Substitution (`substVarCode`) and Immediate Join-Point Elimination -/

private structure SubstCtx (src dst : Nat) (c₁ c₂ : LCtx) : Prop where
  hne : src ≠ dst
  fn_eq : c₁.fn = c₂.fn
  rt_eq : c₁.rt = c₂.rt
  ret_eq : c₁.retTy = c₂.retTy
  params_eq : c₁.params = c₂.params
  loop_eq : c₁.loop? = c₂.loop?
  jps_eq : c₁.jps = c₂.jps
  other_vars : ∀ z, z ≠ src → c₁.vars.lookup z = c₂.vars.lookup z
  src_var : ∀ a t₁, c₁.vars.lookup src = some (a, t₁) →
    ∃ t₂, c₂.vars.lookup dst = some (a, t₂) ∧ t₂.width = t₁.width

private theorem SubstCtx.toVarWidthEq {src dst : Nat} {c₁ c₂ : LCtx}
    (hs : SubstCtx src dst c₁ c₂) : VarWidthEq [(src, dst)] (fun _ => true) c₁ c₂ :=
  ⟨hs.fn_eq, hs.rt_eq, fun z _ a t₁ hlu => by
    dsimp only [renVar, List.lookup]
    cases hzs : z == src
    · have hne : z ≠ src := fun h => by rw [h, beq_self_eq_true] at hzs; cases hzs
      exact ⟨t₁, (hs.other_vars z hne).symm.trans hlu, rfl⟩
    · rw [beq_iff_eq.mp hzs] at hlu
      exact hs.src_var a t₁ hlu⟩

private theorem SubstCtx.pushVar {src dst x : Nat} {c₁ c₂ : LCtx}
    (hxs : x ≠ src) (hxd : x ≠ dst) (r : LArg) (ty : LcTy)
    (hs : SubstCtx src dst c₁ c₂) :
    SubstCtx src dst (c₁.bind x r ty) (c₂.bind x r ty) :=
  { hs with
    other_vars := fun z hz => by
      dsimp only [LCtx.bind, List.lookup]
      cases hzx : z == x
      · exact hs.other_vars z hz
      · rfl
    src_var := fun a t₁ hlu => by
      dsimp only [LCtx.bind, List.lookup] at hlu ⊢
      have h1 : (src == x) = false := beq_eq_false_iff_ne.mpr hxs.symm
      have h2 : (dst == x) = false := beq_eq_false_iff_ne.mpr hxd.symm
      simp only [h1] at hlu; simp only [h2]
      exact hs.src_var a t₁ hlu }

private theorem SubstCtx.pushParams {src dst : Nat} :
    ∀ (ps : List LcParam) (args : List LArg) {c₁ c₂ : LCtx},
      paramsBindVar src ps = false →
      paramsBindVar dst ps = false →
      SubstCtx src dst c₁ c₂ →
      SubstCtx src dst (c₁.bindAll ps args) (c₂.bindAll ps args)
  | [], _, _, _, _, _, hs | _ :: _, [], _, _, _, _, hs => hs
  | p :: ps, a :: args, _, _, hps, hpd, hs => by
    dsimp only [paramsBindVar] at hps hpd
    rw [Bool.or_eq_false_iff] at hps hpd
    have hxs : p.id ≠ src := fun h => by rw [h, beq_self_eq_true] at hps; cases hps.1
    have hxd : p.id ≠ dst := fun h => by rw [h, beq_self_eq_true] at hpd; cases hpd.1
    dsimp only [LCtx.bindAll, List.zip_cons_cons, List.foldl_cons]
    exact SubstCtx.pushParams ps args hps.2 hpd.2 (hs.pushVar hxs hxd a p.ty)

private theorem SubstCtx.pushJp {src dst : Nat} {c₁ c₂ : LCtx} (entry : Nat × Nat × List LcTy)
    (hs : SubstCtx src dst c₁ c₂) :
    SubstCtx src dst { c₁ with jps := entry :: c₁.jps } { c₂ with jps := entry :: c₂.jps } :=
  { hs with jps_eq := congrArg (entry :: ·) hs.jps_eq }

private theorem subst_isSelfTail {src dst : Nat} (fn : String) (arity x : Nat)
    (ty : LcTy) (v : LcVal) (k : LcCode) (hxs : x ≠ src) (hxd : x ≠ dst) :
    isSelfTail fn arity (.let_ x ty (renVal [(src, dst)] v) (substVarCode src dst k)) =
    isSelfTail fn arity (.let_ x ty v k) := by
  cases v <;> try rfl
  rename_i f as; dsimp only [renVal]
  match k with
  | .ret .erased => rfl
  | .ret (.var y) =>
    dsimp only [substVarCode, renArg, isSelfTail]; rw [renArgs_length]
    have heq : (x == renVar [(src, dst)] y) = (x == y) := by
      dsimp only [renVar, List.lookup]
      cases hys : y == src
      · rfl
      · rw [beq_iff_eq.mp hys]
        simp [Option.getD, beq_eq_false_iff_ne.mpr hxd, beq_eq_false_iff_ne.mpr hxs]
    rw [heq]
  | .let_ .. | .jp .. | .jmp .. | .cases .. | .unreach
  | .oset .. | .uset .. | .sset .. | .setTag .. | .inc .. | .dec .. | .del .. => rfl

mutual
private theorem substVarCode_lower_ok (env : LEnv) :
    ∀ (code : LcCode) {src dst : Nat} {c₁ c₂ : LCtx},
      SubstCtx src dst c₁ c₂ →
      codeBindsVar src code = false →
      codeBindsVar dst code = false →
      codeReadsExactTy src code = false →
      ∀ {n : Nat} {e : LExpr} {n' : Nat},
        (lowerCode env c₁ code).run n = .ok (e, n') →
        (lowerCode env c₂ (substVarCode src dst code)).run n = .ok (e, n')
  | .let_ x ty v k, src, dst, c₁, c₂, hs, hbs, hbd, hrd, n, e, n', h => by
    dsimp only [codeBindsVar] at hbs hbd; rw [Bool.or_eq_false_iff] at hbs hbd
    have hxs : x ≠ src := fun he => by rw [he, beq_self_eq_true] at hbs; cases hbs.1
    have hxd : x ≠ dst := fun he => by rw [he, beq_self_eq_true] at hbd; cases hbd.1
    dsimp only [codeReadsExactTy] at hrd; simp only [hbs.1, Bool.false_eq_true, ↓reduceIte] at hrd
    have his := subst_isSelfTail c₂.fn c₂.params.length x ty v k hxs hxd
    dsimp only [substVarCode]; simp only [hbs.1, Bool.false_eq_true, ↓reduceIte]
    conv at h => lhs; arg 1; unfold lowerCode
    conv => lhs; arg 1; unfold lowerCode
    cases hst₁ : selfTailJump? c₁ (.let_ x ty v k) with
    | some jump₁ =>
      rw [hst₁] at h; unfold selfTailJump? at hst₁
      cases v <;> try (cases hst₁; done)
      rename_i f as
      cases hl₁ : c₁.loop? <;> rw [hl₁] at hst₁
      · cases hst₁
      · rename_i lbl; dsimp only at hst₁
        by_cases his₁ : isSelfTail c₁.fn c₁.params.length (.let_ x ty (.fap f as) k) = true
        · simp only [his₁, ↓reduceIte, Option.some.injEq] at hst₁; subst hst₁
          have his₂ : isSelfTail c₂.fn c₂.params.length
              (.let_ x ty (renVal [(src, dst)] (.fap f as)) (substVarCode src dst k)) = true := by
            rw [his, ← hs.fn_eq, ← hs.params_eq]; exact his₁
          have hl₂ : c₂.loop? = some lbl := hs.loop_eq.symm.trans hl₁
          have hst₂ : selfTailJump? c₂
              (.let_ x ty (.fap f (renArgs [(src, dst)] as)) (substVarCode src dst k)) =
              some (do
                let args ← ((renArgs [(src, dst)] as).zip c₂.params).mapM fun (a, t) => argAt c₂ a t
                pure (.jump lbl (c₂.params.map LcTy.toTTy) args)) := by
            unfold selfTailJump?; dsimp only [renVal] at his₂; simp [hl₂, his₂]
          dsimp only [renVal]; rw [hst₂, ← hs.params_eq]
          exact lm_bind_ok_left
            (ren_mapM_zip_tys_ok hs.toVarWidthEq as c₁.params fun _ _ => rfl) h
        · simp [his₁] at hst₁
    | none =>
      rw [hst₁] at h
      have hst₂ : selfTailJump? c₂
          (.let_ x ty (renVal [(src, dst)] v) (substVarCode src dst k)) = none := by
        unfold selfTailJump? at hst₁ ⊢
        cases v <;> try rfl
        rename_i f as; dsimp only [renVal] at his ⊢
        rw [← hs.loop_eq]; cases hl₁ : c₁.loop?
        · rfl
        · rw [hl₁] at hst₁; dsimp only at hst₁ ⊢
          by_cases hcond : isSelfTail c₁.fn c₁.params.length (.let_ x ty (.fap f as) k) = true
          · simp [hcond] at hst₁
          · have hcond₂ : isSelfTail c₂.fn c₂.params.length
                (.let_ x ty (.fap f (renArgs [(src, dst)] as)) (substVarCode src dst k)) =
                false := by
              rw [his, ← hs.fn_eq, ← hs.params_eq]
              exact Bool.eq_false_iff.mpr hcond
            simp [hcond₂]
      rw [hst₂]
      have hmid : (lowerVal env c₁ ty v
          (fun r => lowerCode env (c₂.bind x r ty) (substVarCode src dst k))).run n =
          .ok (e, n') :=
        lm_same_of_track (lowerVal_track env c₁ ty v none 0 n _ _
          fun _ _ r => track0_step fun h1 =>
            substVarCode_lower_ok env k (hs.pushVar hxs hxd r ty) hbs.2 hbd.2 hrd h1) h
      exact lowerVal_renVal_ok env hs.toVarWidthEq ty v (fun _ _ => rfl) _ hmid
  | .jp j ps b k, src, dst, c₁, c₂, hs, hbs, hbd, hrd, n, e, n', h => by
    dsimp only [codeBindsVar] at hbs hbd
    rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff] at hbs hbd
    dsimp only [codeReadsExactTy] at hrd
    simp only [hbs.1.1, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_false_iff] at hrd
    dsimp only [substVarCode]; simp only [hbs.1.1, Bool.false_eq_true, ↓reduceIte]
    conv at h => lhs; arg 1; unfold lowerCode
    conv => lhs; arg 1; unfold lowerCode
    rw [lm_bind_run] at h ⊢; rcases h with ⟨lbl, s, hlbl, h1⟩
    refine ⟨lbl, s, hlbl, ?_⟩
    rw [lm_bind_run] at h1 ⊢; rcases h1 with ⟨pvs, u, hpvs, h2⟩
    refine ⟨pvs, u, hpvs, ?_⟩
    rw [lm_bind_run] at h2 ⊢; rcases h2 with ⟨eb, q, heb, h3⟩
    have hs_jp := hs.pushJp (j, lbl, ps.map (·.ty))
    refine ⟨eb, q, substVarCode_lower_ok env b
      (hs_jp.pushParams ps (pvs.map vArg) hbs.1.1 hbd.1.1) hbs.1.2 hbd.1.2 hrd.1 heb, ?_⟩
    rw [lm_bind_run] at h3 ⊢; rcases h3 with ⟨ek, r, hek, hp⟩
    exact ⟨ek, r, substVarCode_lower_ok env k hs_jp hbs.2 hbd.2 hrd.2 hek, hp⟩
  | .jmp j as, src, dst, c₁, c₂, hs, _, _, _, n, e, n', h => by
    dsimp only [substVarCode]; unfold lowerCode at h ⊢
    rw [← hs.jps_eq, ← hs.fn_eq, renArgs_length]
    cases hj₁ : c₁.jps.lookup j <;> rw [hj₁] at h
    · cases h
    · rename_i p; rcases p with ⟨lbl, ts⟩; dsimp only at h ⊢
      by_cases hbad : (as.length != ts.length) = true
      · simp only [hbad, ↓reduceIte] at h; cases h
      · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at h ⊢
        exact lm_bind_ok_left
          (ren_mapM_zip_tys_ok hs.toVarWidthEq as ts fun _ _ => rfl) h
  | .cases x alts, src, dst, c₁, c₂, hs, hbs, hbd, hrd, n, e, n', h => by
    dsimp only [codeBindsVar] at hbs hbd
    dsimp only [codeReadsExactTy] at hrd; rw [Bool.or_eq_false_iff] at hrd
    have hxs : x ≠ src := fun he => by rw [he, beq_self_eq_true] at hrd; cases hrd.1
    have hrx : renVar [(src, dst)] x = x := by
      dsimp [renVar, List.lookup]; simp [beq_eq_false_iff_ne.mpr hxs]
    dsimp only [substVarCode]; rw [hrx]; unfold lowerCode at h ⊢
    have hmid : (lowerCases c₁ x (lowerAlts env c₂ (substVarAlts src dst alts))).run n =
        .ok (e, n') :=
      lm_same_of_track (lowerCases_track c₁ x
        (substVarAlts_lower_ok env alts hs hbs hbd hrd.2 n)) h
    rw [lowerCases_eq] at hmid ⊢
    have hcv : c₁.var x = c₂.var x := by dsimp [LCtx.var]; rw [hs.fn_eq, hs.other_vars x hxs]
    rw [← hcv]; exact hmid
  | .ret a, _, _, c₁, c₂, hs, _, _, _, _, _, _, h => by
    dsimp only [substVarCode]; unfold lowerCode at h ⊢
    rw [← hs.ret_eq]
    exact lm_bind_ok_left (ren_argAt_ok hs.toVarWidthEq c₁.retTy fun _ _ => rfl) h
  | .unreach, _, _, _, _, hs, _, _, _, _, _, _, h => by
    dsimp only [substVarCode]; unfold lowerCode at h ⊢; rw [← hs.rt_eq]; exact h
  | .oset x i y k, src, dst, c₁, c₂, hs, hbs, hbd, hrd, n, e, n', h => by
    dsimp only [substVarCode]
    conv at h => lhs; arg 1; unfold lowerCode
    conv => lhs; arg 1; unfold lowerCode
    rw [lm_bind_run] at h; rcases h with ⟨⟨xa, xt⟩, s, hxv, h1⟩
    obtain ⟨rfl, hlu₁⟩ := cvar_run_eq c₁ x n hxv; dsimp only at h1
    obtain ⟨xt₂, hlu₂, _⟩ := hs.toVarWidthEq.2.2 x rfl xa xt hlu₁
    rw [lm_bind_run]; refine ⟨(xa, xt₂), n, by dsimp [LCtx.var]; rw [hlu₂]; rfl, ?_⟩
    dsimp only; rw [lm_bind_run] at h1 ⊢; rcases h1 with ⟨ya, u, hyv, h2⟩
    refine ⟨ya, u, ren_argAt_ok hs.toVarWidthEq .tobject (fun _ _ => rfl) n ya u hyv, ?_⟩
    exact lm_same_of_track (storeAt_track i64 ya xa (8 + 8 * i) none 0 u _ _
      fun _ _ => track0_step fun h3 => substVarCode_lower_ok env k hs hbs hbd hrd h3) h2
  | .uset x i y k, src, dst, c₁, c₂, hs, hbs, hbd, hrd, n, e, n', h => by
    dsimp only [substVarCode]
    conv at h => lhs; arg 1; unfold lowerCode
    conv => lhs; arg 1; unfold lowerCode
    rw [lm_bind_run] at h; rcases h with ⟨⟨ya, yt⟩, s, hyv, h1⟩
    obtain ⟨rfl, hluy₁⟩ := cvar_run_eq c₁ y n hyv; dsimp only at h1
    obtain ⟨yt₂, hluy₂, _⟩ := hs.toVarWidthEq.2.2 y rfl ya yt hluy₁
    rw [lm_bind_run] at h1; rcases h1 with ⟨⟨xa, xt⟩, u, hxv, h2⟩
    obtain ⟨rfl, hlux₁⟩ := cvar_run_eq c₁ x n hxv; dsimp only at h2
    obtain ⟨xt₂, hlux₂, _⟩ := hs.toVarWidthEq.2.2 x rfl xa xt hlux₁
    rw [lm_bind_run]; refine ⟨(ya, yt₂), n, by dsimp [LCtx.var]; rw [hluy₂]; rfl, ?_⟩
    dsimp only; rw [lm_bind_run]; refine ⟨(xa, xt₂), n, by dsimp [LCtx.var]; rw [hlux₂]; rfl, ?_⟩
    exact lm_same_of_track (storeAt_track i64 ya xa (8 + 8 * i) none 0 n _ _
      fun _ _ => track0_step fun h3 => substVarCode_lower_ok env k hs hbs hbd hrd h3) h2
  | .sset x m o y t k, src, dst, c₁, c₂, hs, hbs, hbd, hrd, n, e, n', h => by
    dsimp only [substVarCode]
    conv at h => lhs; arg 1; unfold lowerCode
    conv => lhs; arg 1; unfold lowerCode
    rw [lm_bind_run] at h; rcases h with ⟨ya, s, hyv, h1⟩
    rw [lm_bind_run] at h1; rcases h1 with ⟨⟨xa, xt⟩, u, hxv, h2⟩
    obtain ⟨rfl, hlux₁⟩ := cvar_run_eq c₁ x s hxv; dsimp only at h2
    obtain ⟨xt₂, hlux₂, _⟩ := hs.toVarWidthEq.2.2 x rfl xa xt hlux₁
    rw [lm_bind_run]
    refine ⟨ya, s, ren_argAt_ok hs.toVarWidthEq (a := .var y) t (fun _ _ => rfl) n ya s hyv, ?_⟩
    rw [lm_bind_run]; refine ⟨(xa, xt₂), s, by dsimp [LCtx.var]; rw [hlux₂]; rfl, ?_⟩
    exact lm_same_of_track (storeAt_track t.toTTy ya xa (8 + 8 * m + o) none 0 s _ _
      fun _ _ => track0_step fun h3 => substVarCode_lower_ok env k hs hbs hbd hrd h3) h2
  | .setTag x cidx k, src, dst, c₁, c₂, hs, hbs, hbd, hrd, n, e, n', h => by
    dsimp only [substVarCode]
    conv at h => lhs; arg 1; unfold lowerCode
    conv => lhs; arg 1; unfold lowerCode
    rw [lm_bind_run] at h; rcases h with ⟨⟨xa, xt⟩, s, hxv, h1⟩
    obtain ⟨rfl, hlux₁⟩ := cvar_run_eq c₁ x n hxv; dsimp only at h1
    obtain ⟨xt₂, hlux₂, _⟩ := hs.toVarWidthEq.2.2 x rfl xa xt hlux₁
    rw [lm_bind_run]; refine ⟨(xa, xt₂), n, by dsimp [LCtx.var]; rw [hlux₂]; rfl, ?_⟩
    exact lm_same_of_track (storeAt_track i8 (imm 8 cidx) xa 7 none 0 n _ _
      fun _ _ => track0_step fun h3 => substVarCode_lower_ok env k hs hbs hbd hrd h3) h1
  | .inc x m chk k, src, dst, c₁, c₂, hs, hbs, hbd, hrd, n, e, n', h => by
    dsimp only [codeReadsExactTy] at hrd; rw [Bool.or_eq_false_iff] at hrd
    have hxs : x ≠ src := fun he => by rw [he, beq_self_eq_true] at hrd; cases hrd.1
    have hrx : renVar [(src, dst)] x = x := by
      dsimp [renVar, List.lookup]; simp [beq_eq_false_iff_ne.mpr hxs]
    have hcv : c₁.var x = c₂.var x := by dsimp [LCtx.var]; rw [hs.fn_eq, hs.other_vars x hxs]
    dsimp only [substVarCode]; rw [hrx]
    conv at h => lhs; arg 1; unfold lowerCode
    conv => lhs; arg 1; unfold lowerCode
    rw [← hcv]
    rw [lm_bind_run] at h ⊢; rcases h with ⟨⟨xa, xt⟩, s, hxv, h1⟩
    refine ⟨(xa, xt), s, hxv, ?_⟩; dsimp only at h1 ⊢
    exact lm_same_of_track (emitInc_track xa xt m chk none 0 s _ _
      fun _ _ => track0_step fun h3 => substVarCode_lower_ok env k hs hbs hbd hrd.2 h3) h1
  | .dec x m chk k, src, dst, c₁, c₂, hs, hbs, hbd, hrd, n, e, n', h => by
    dsimp only [codeReadsExactTy] at hrd; rw [Bool.or_eq_false_iff] at hrd
    have hxs : x ≠ src := fun he => by rw [he, beq_self_eq_true] at hrd; cases hrd.1
    have hrx : renVar [(src, dst)] x = x := by
      dsimp [renVar, List.lookup]; simp [beq_eq_false_iff_ne.mpr hxs]
    have hcv : c₁.var x = c₂.var x := by dsimp [LCtx.var]; rw [hs.fn_eq, hs.other_vars x hxs]
    dsimp only [substVarCode]; rw [hrx]
    conv at h => lhs; arg 1; unfold lowerCode
    conv => lhs; arg 1; unfold lowerCode
    rw [← hs.rt_eq, ← hcv]
    rw [lm_bind_run] at h ⊢; rcases h with ⟨⟨xa, xt⟩, s, hxv, h1⟩
    refine ⟨(xa, xt), s, hxv, ?_⟩; dsimp only at h1 ⊢
    exact lm_same_of_track (emitDec_track c₁.rt xa xt m chk none 0 s _ _
      fun _ _ => track0_step fun h3 => substVarCode_lower_ok env k hs hbs hbd hrd.2 h3) h1
  | .del x k, src, dst, c₁, c₂, hs, hbs, hbd, hrd, n, e, n', h => by
    dsimp only [substVarCode]
    conv at h => lhs; arg 1; unfold lowerCode
    conv => lhs; arg 1; unfold lowerCode
    rw [← hs.rt_eq]
    rw [lm_bind_run] at h; rcases h with ⟨⟨xa, xt⟩, s, hxv, h1⟩
    obtain ⟨rfl, hlux₁⟩ := cvar_run_eq c₁ x n hxv; dsimp only at h1
    obtain ⟨xt₂, hlux₂, _⟩ := hs.toVarWidthEq.2.2 x rfl xa xt hlux₁
    rw [lm_bind_run]; refine ⟨(xa, xt₂), n, by dsimp [LCtx.var]; rw [hlux₂]; rfl, ?_⟩
    exact lm_same_of_track (call0_track "lcnf_free_obj" [i64, i64] [c₁.rt, xa] none 0 n _ _
      fun _ _ => track0_step fun h3 => substVarCode_lower_ok env k hs hbs hbd hrd h3) h1

private theorem substVarAlts_lower_ok (env : LEnv) :
    ∀ (alts : List (LcPat × LcCode)) {src dst : Nat} {c₁ c₂ : LCtx},
      SubstCtx src dst c₁ c₂ →
      altsBindVar src alts = false →
      altsBindVar dst alts = false →
      altsReadExactTy src alts = false →
      ∀ (m : Nat),
        AltsTrack none 0 m (lowerAlts env c₁ alts) (lowerAlts env c₂ (substVarAlts src dst alts))
  | [], _, _, _, _, _, _, _, _, _ => trivial
  | (_, b) :: rest, src, dst, c₁, c₂, hs, hbs, hbd, hrd, m => by
    dsimp only [altsBindVar, altsReadExactTy] at hbs hbd hrd
    rw [Bool.or_eq_false_iff] at hbs hbd hrd
    exact ⟨rfl,
      fun _ _ => track0_step fun h1 => substVarCode_lower_ok env b hs hbs.1 hbd.1 hrd.1 h1,
      substVarAlts_lower_ok env rest hs hbs.2 hbd.2 hrd.2 m⟩
end

private theorem bindOneArg_lower_ok (env : LEnv) (c : LCtx) (p' : LcParam) (a : LcArg)
    (body : LcCode) {n : Nat} {ra : LArg}
    (ha : (argAt c a p'.ty).run n = .ok (ra, n))
    {e : LExpr} {n' : Nat}
    (hbody : (lowerCode env (c.bind p'.id ra p'.ty) body).run n = .ok (e, n')) :
    (lowerCode env c (bindOneArg p' a body)).run n = .ok (e, n') := by
  dsimp only [bindOneArg]
  by_cases huse : (!codeUsesVar p'.id body) = true
  · simp only [huse, ↓reduceIte]
    have hnu : codeUsesVar p'.id body = false := by simp at huse; exact huse
    rw [← lowerCode_bind_unused env c p'.id ra p'.ty body hnu]; exact hbody
  · simp only [huse, Bool.false_eq_true, ↓reduceIte]
    cases a with
    | erased =>
      dsimp only [argAt] at ha
      rw [lm_pure_run, Except.ok.injEq, Prod.mk.injEq] at ha
      rcases ha with ⟨hra, _⟩; subst hra
      conv => lhs; arg 1; unfold lowerCode
      have hst : selfTailJump? c (.let_ p'.id p'.ty .erased body) = none := rfl
      rw [hst]; exact hbody
    | var y =>
      dsimp only [argAt] at ha
      rw [lm_bind_run] at ha; rcases ha with ⟨⟨ya, yt⟩, _, hyv, h1⟩
      obtain ⟨_, hlu⟩ := cvar_run_eq c y n hyv
      dsimp only at h1
      by_cases hw : (yt.width == p'.ty.width) = true
      · simp only [hw, ↓reduceIte, lm_pure_run, Except.ok.injEq, Prod.mk.injEq] at h1
        rcases h1 with ⟨hra, _⟩; subst hra
        by_cases hcond : (!(p'.id == y) && !codeBindsVar p'.id body && !codeBindsVar y body &&
            !codeReadsExactTy p'.id body) = true
        · simp only [hcond, ↓reduceIte]
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
          rcases hcond with ⟨⟨⟨hne_b, hbp⟩, hby⟩, hrp⟩
          have hne : p'.id ≠ y := fun he => by rw [he, beq_self_eq_true] at hne_b; cases hne_b
          have hs : SubstCtx p'.id y (c.bind p'.id ya p'.ty) c :=
            { hne
              fn_eq := rfl, rt_eq := rfl, ret_eq := rfl
              params_eq := rfl, loop_eq := rfl, jps_eq := rfl
              other_vars := fun z hz => by
                dsimp [LCtx.bind, List.lookup]; simp [beq_eq_false_iff_ne.mpr hz]
              src_var := fun a₀ t₁ hlu₀ => by
                dsimp [LCtx.bind, List.lookup] at hlu₀
                simp only [beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hlu₀
                rcases hlu₀ with ⟨rfl, rfl⟩
                exact ⟨yt, hlu, beq_iff_eq.mp hw⟩ }
          exact substVarCode_lower_ok env body hs hbp hby hrp hbody
        · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
          conv => lhs; arg 1; unfold lowerCode
          have hst : selfTailJump? c (.let_ p'.id p'.ty (.box .erased y) body) = none := rfl
          rw [hst]; dsimp only [lowerVal]
          rw [lm_bind_run]
          exact ⟨(ya, yt), n, by dsimp [LCtx.var]; rw [hlu]; rfl, hbody⟩
      · simp only [hw, Bool.false_eq_true, ↓reduceIte] at h1; cases h1

private theorem bindParams_lower_ok (env : LEnv) (body : LcCode) :
    ∀ (ps' : List LcParam) (as : List LcArg) (c : LCtx) {n : Nat} {rs : List LArg},
      (∀ p' ∈ ps', maxIdArgs as < p'.id) →
      ((as.zip (ps'.map LcParam.ty)).mapM fun (a, t) => argAt c a t).run n = .ok (rs, n) →
      ∀ {e : LExpr} {n' : Nat},
        (lowerCode env (c.bindAll ps' rs) body).run n = .ok (e, n') →
        (lowerCode env c (bindParams ps' as body)).run n = .ok (e, n')
  | [], _, _, _, _, _, ha, _, _, hb => by
    simp only [List.map_nil, List.zip_nil_right, List.mapM_nil, lm_pure_run,
      Except.ok.injEq, Prod.mk.injEq] at ha
    rcases ha with ⟨hrs, _⟩; subst hrs; exact hb
  | _ :: _, [], _, _, _, _, ha, _, _, hb => by
    simp only [List.zip_nil_left, List.mapM_nil, lm_pure_run,
      Except.ok.injEq, Prod.mk.injEq] at ha
    rcases ha with ⟨hrs, _⟩; subst hrs; exact hb
  | p' :: ps', a :: as, c, n, _, hfresh, ha, e, n', hb => by
    simp only [List.map_cons, List.zip_cons_cons, List.mapM_cons] at ha
    rw [lm_bind_run] at ha; rcases ha with ⟨r, u, hr, h1⟩
    obtain ⟨rfl, _⟩ := argAt_run_eq c a p'.ty n hr
    rw [lm_bind_run] at h1; rcases h1 with ⟨tl, w, htl, hp⟩
    obtain ⟨rfl, _, _⟩ := mapM_zip_argAt_run_eq c as (ps'.map LcParam.ty) htl
    rw [lm_pure_run, Except.ok.injEq, Prod.mk.injEq] at hp
    rcases hp with ⟨hrs, _⟩; subst hrs
    dsimp only [LCtx.bindAll, List.zip_cons_cons, List.foldl_cons] at hb
    have hp'_gt : maxIdArgs as < p'.id := by
      have h := hfresh p' (List.mem_cons_self ..)
      simp only [maxIdArgs, Nat.max_lt] at h; exact h.2
    have htl_bind : ((as.zip (ps'.map LcParam.ty)).mapM
        fun (a₀, t₀) => argAt (c.bind p'.id r p'.ty) a₀ t₀).run n = .ok (tl, n) := by
      have hmap_eq : ∀ (as₀ : List LcArg) (ts₀ : List LcTy), maxIdArgs as₀ < p'.id →
          ((as₀.zip ts₀).mapM fun (a₀, t₀) => argAt (c.bind p'.id r p'.ty) a₀ t₀) =
          ((as₀.zip ts₀).mapM fun (a₀, t₀) => argAt c a₀ t₀) := by
        intro as₀; induction as₀ with
        | nil => intro _ _; rfl
        | cons a₀ as₀ ih =>
          intro ts₀ hlt; cases ts₀ with
          | nil => rfl
          | cons t₀ ts₀ =>
            simp only [List.zip_cons_cons, List.mapM_cons]
            simp only [maxIdArgs, Nat.max_lt] at hlt
            have ha₀_eq : argAt (c.bind p'.id r p'.ty) a₀ t₀ = argAt c a₀ t₀ := by
              cases a₀ with
              | erased => rfl
              | var z =>
                have hne : (z == p'.id) = false := beq_eq_false_iff_ne.mpr (Nat.ne_of_lt hlt.1)
                dsimp [argAt, LCtx.var, LCtx.bind, List.lookup]; simp [hne]
            rw [ha₀_eq, ih ts₀ hlt.2]
      rw [hmap_eq as (ps'.map LcParam.ty) hp'_gt]; exact htl
    have hrec := bindParams_lower_ok env body ps' as (c.bind p'.id r p'.ty)
      (fun q hq => by
        have h := hfresh q (List.mem_cons_of_mem _ hq)
        simp only [maxIdArgs, Nat.max_lt] at h; exact h.2)
      htl_bind hb
    exact bindOneArg_lower_ok env c p' a (bindParams ps' as body) hr hrec

private theorem argAt_wf {c : LCtx} {n : Nat} (hwf : LCtxWf c n) (a : LcArg) (t : LcTy)
    {r : LArg} (h : (argAt c a t).run n = .ok (r, n)) : argIdsBelow r n := by
  cases a with
  | erased =>
    dsimp only [argAt] at h
    rw [lm_pure_run, Except.ok.injEq, Prod.mk.injEq] at h
    exact h.1 ▸ trivial
  | var x =>
    dsimp only [argAt] at h; rw [lm_bind_run] at h; rcases h with ⟨⟨xa, xt⟩, _, hxv, h1⟩
    obtain ⟨_, hlu⟩ := cvar_run_eq c x n hxv; dsimp only at h1
    by_cases hw : (xt.width == t.width) = true
    · simp only [hw, ↓reduceIte, lm_pure_run, Except.ok.injEq, Prod.mk.injEq] at h1
      exact h1.1 ▸ hwf.2.1 x xa xt hlu
    · simp only [hw, Bool.false_eq_true, ↓reduceIte] at h1; cases h1

private theorem mapM_zip_argAt_wf {c : LCtx} {n : Nat} (hwf : LCtxWf c n) :
    ∀ (as : List LcArg) (ts : List LcTy) {rs : List LArg},
      ((as.zip ts).mapM fun (a, t) => argAt c a t).run n = .ok (rs, n) →
      ∀ r ∈ rs, argIdsBelow r n
  | [], _, _, h, _, hr | _ :: _, [], _, h, _, hr => by
    simp only [List.zip_nil_left, List.zip_nil_right, List.mapM_nil, lm_pure_run,
      Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.1] at hr; cases hr
  | a :: as, t :: ts, _, h, r₀, hr₀ => by
    simp only [List.zip_cons_cons, List.mapM_cons] at h
    rw [lm_bind_run] at h; rcases h with ⟨r, u, hr, h1⟩
    obtain ⟨rfl, _⟩ := argAt_run_eq c a t n hr
    rw [lm_bind_run] at h1; rcases h1 with ⟨tl, w, htl, hp⟩
    obtain ⟨rfl, _, _⟩ := mapM_zip_argAt_run_eq c as ts htl
    rw [lm_pure_run, Except.ok.injEq, Prod.mk.injEq] at hp; rw [← hp.1] at hr₀
    rcases List.mem_cons.mp hr₀ with rfl | hmem
    · exact argAt_wf hwf a t hr
    · exact mapM_zip_argAt_wf hwf as ts htl r₀ hmem

private theorem evalArgs_fresh_argsSim {ρ₁ : VEnv} {J₁ : JEnv} {n : Nat} :
    ∀ (ws : List Nat) (m : Nat) (ρ_acc : VEnv) (r₂s : List LArg)
      (xs : Tup Val (ws.map Ty.bits)),
      (∀ r ∈ r₂s, argIdsBelow r n) →
      evalArgs ρ₁ (ws.map Ty.bits) r₂s = some xs →
      ArgsSim
        (fun ρ_a J_a ρ_b J_b =>
          ρ_a = ρ_acc.bind (mkFreshVars (ws.map Ty.bits) m) (ws.map Ty.bits) xs ∧
          J_a = J₁ ∧ ρ_b = ρ₁ ∧ J_b = J₁)
        (m + ws.length) n ((mkFreshVars (ws.map Ty.bits) m).map vArg) r₂s
  | [], _, _, [], _, _, _ => trivial
  | [], _, _, _ :: _, _, _, hev => by cases hev
  | _ :: _, _, _, [], _, _, hev => by cases hev
  | w :: ws, m, ρ_acc, r₂ :: r₂s, (x, xs), hwf_rs, hev => by
    have ⟨hev₁, hev_tl⟩ :
        LArg.eval ρ₁ (.bits w) r₂ = some x ∧ evalArgs ρ₁ (ws.map Ty.bits) r₂s = some xs := by
      unfold evalArgs at hev; dsimp only [List.map] at hev
      cases h1 : LArg.eval ρ₁ (.bits w) r₂ with
      | none => rw [h1] at hev; cases hev
      | some x' =>
        cases h2 : evalArgs ρ₁ (ws.map Ty.bits) r₂s with
        | none => rw [h1, h2] at hev; cases hev
        | some xs' =>
          rw [h1, h2] at hev; injection hev with hp
          rcases Prod.mk.inj hp with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
    have ih := evalArgs_fresh_argsSim (J₁ := J₁) ws (m + 1) (ρ_acc.set m (.bits w) x) r₂s xs
      (fun r hr => hwf_rs r (List.mem_cons_of_mem _ hr)) hev_tl
    have hlen_eq : m + 1 + ws.length = m + (w :: ws).length := by simp; omega
    rw [hlen_eq] at ih
    refine ⟨⟨by dsimp [vArg, argIdsBelow]; omega,
      hwf_rs r₂ (List.mem_cons_self ..), ?_, ?_⟩, ih⟩
    · cases r₂ with
      | var id t' =>
        dsimp only [LArg.eval] at hev₁
        by_cases ht : t' = .bits w
        · subst ht; rfl
        · simp [ht] at hev₁
      | imm t' _ =>
        dsimp only [LArg.eval] at hev₁
        by_cases ht : t' = .bits w
        · subst ht; rfl
        · simp [ht] at hev₁
    · rintro _ _ _ _ ⟨rfl, _, rfl, _⟩ τ
      dsimp only [List.map, mkFreshVars, VEnv.bind, vArg]
      rw [larg_eval_bind_below (a := .var m (.bits w)) (n := m + 1) (Nat.lt_succ_self m) xs
        (fun b hb => (mkFreshVars_id_bounds (ws.map Ty.bits) (m + 1) b hb).1)]
      rw [larg_eval_vArg_set]
      cases r₂ with
      | var id t' =>
        dsimp only [LArg.eval] at hev₁ ⊢
        by_cases ht : t' = .bits w
        · subst ht; simp only [↓reduceIte] at hev₁
          by_cases hτ : Ty.bits w = τ
          · subst hτ; simp [hev₁]
          · simp [hτ]
        · simp [ht] at hev₁
      | imm t' val =>
        dsimp only [LArg.eval] at hev₁ ⊢
        by_cases ht : t' = .bits w
        · subst ht; simp only [↓reduceDIte, Option.some.injEq] at hev₁; subst hev₁
          by_cases hτ : Ty.bits w = τ
          · subst hτ; simp
          · simp [hτ]
        · simp [ht] at hev₁

theorem strip_jenv_wp (env : LEnv) (c : LCtx) (ps' : List LcParam) (b' : LcCode)
    {ts : List Ty} (hts : ts.length = ps'.length) {n q₁ : Nat} {eb₁ : LExpr} (hwf : LCtxWf c n)
    (heb₁ : (lowerCode env
      (c.bindAll ps' ((mkFreshVars ts (n + 1)).map vArg)) b').run
      (n + 1 + ts.length) = .ok (eb₁, q₁))
    {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {ρ : VEnv} {J : JEnv}
    (K : Cont ts) (m' : Mem 64)
    (hwp : LExpr.wp Γ Q X eb₁ ρ (J.set n ts K) m') :
    LExpr.wp Γ Q X eb₁ ρ J m' := by
  let _ := hts
  let nb := n + 1 + ts.length
  let P_st : EnvPred := fun ρ_a J_a ρ_b J_b => ρ_a = ρ_b ∧ ∀ l, l ≠ n → J_a l = J_b l
  have harg_st : ∀ {a}, argIdsBelow a nb → ArgSim P_st nb nb a a :=
    fun ha => ⟨ha, ha, rfl, fun _ _ _ _ hp _ => hp.1 ▸ rfl⟩
  have hlbl_st : ∀ {us l}, l < n → LblSim P_st nb nb us l l :=
    fun {us l} hl => ⟨by omega, by omega, fun _ J_a _ J_b hp k₁ hget => by
      have hne : l ≠ n := Nat.ne_of_lt hl
      exact ⟨k₁, by dsimp [JEnv.get] at hget ⊢; rw [← hp.2 l hne]; exact hget, fun _ _ h => h⟩⟩
  have hc_st : LCtxSim false P_st nb nb c c :=
    { fn_eq := rfl, ret_eq := rfl, params_eq := rfl
      rt_sim := harg_st (argIdsBelow_mono (by omega) hwf.1)
      vars_sim := fun x a t h => ⟨a, h, harg_st (argIdsBelow_mono (by omega) (hwf.2.1 x a t h))⟩
      jps_sim := fun j₀ l us h => ⟨l, h, hlbl_st (hwf.2.2.1 j₀ l us h)⟩
      loop_sim := by
        cases hl : c.loop?
        · trivial
        · dsimp only [LoopSim]; exact hlbl_st (hwf.2.2.2 _ hl) }
  have hpvs_sim : ArgsSim P_st nb nb ((mkFreshVars ts (n + 1)).map vArg)
      ((mkFreshVars ts (n + 1)).map vArg) := by
    have hmem : ∀ v ∈ mkFreshVars ts (n + 1), argIdsBelow (vArg v) nb := fun v hv => by
      have hb := (mkFreshVars_id_bounds ts (n + 1) v hv).2; dsimp [vArg, argIdsBelow]; omega
    generalize mkFreshVars ts (n + 1) = vs at hmem
    induction vs with
    | nil => trivial
    | cons v vs ih =>
      exact ⟨harg_st (hmem v (List.mem_cons_self ..)),
        ih (fun w hw => hmem w (List.mem_cons_of_mem _ hw))⟩
  obtain ⟨_, eb₂, _, heb₂, _, hsim⟩ :=
    (CodeSim.refl env b').2 (hc_st.bindAll ps' hpvs_sim) (fun hd => by cases hd) heb₁
  rw [heb₁] at heb₂; injection heb₂ with hp; rcases Prod.mk.inj hp with ⟨rfl, _⟩
  exact hsim Γ Q X ρ (J.set n ts K) ρ J m' (fun h => by cases h)
    ⟨rfl, fun l hne => by dsimp [JEnv.set]; simp [hne]⟩ hwp

/-- Eliminating `.jp j ps' b' (.jmp j as)` directly into `bindParams ps' as b'` is sound. -/
theorem JpSim.elim_immediate_jp (env : LEnv) (j : Nat) (ps' : List LcParam)
    (b' : LcCode) (as : List LcArg)
    (h0 : countJmp j b' = 0)
    (hfresh : ∀ p' ∈ ps', maxIdArgs as < p'.id) :
    JpSim env (.jp j ps' b' (.jmp j as)) (bindParams ps' as b') :=
  JpSim.of_single fun c n hwf n₁' e₁ hrun₁ => by
    obtain ⟨hle₁, _⟩ := lowerCode_bindersGe env (.jp j ps' b' (.jmp j as)) c n hrun₁
    conv at hrun₁ => lhs; arg 1; unfold lowerCode
    let ws := ps'.map (fun p => p.ty.width)
    let ts := ws.map Ty.bits
    have hts_aux : ∀ (qs : List LcParam),
        qs.map (fun p => p.ty.toTTy) = (qs.map (fun p => p.ty.width)).map Ty.bits := by
      intro qs; induction qs with
      | nil => rfl
      | cons p qs ih => simp only [List.map_cons]; rw [ih]; rfl
    have hts_eq : ps'.map (fun p => p.ty.toTTy) = ts := hts_aux ps'
    have hpvs_aux : ∀ (qs : List LcParam),
        (qs.mapM fun p => freshVar p.ty.toTTy) = (qs.map (fun p => p.ty.toTTy)).mapM freshVar := by
      intro qs; induction qs with
      | nil => rfl
      | cons p qs ih => simp only [List.map_cons, List.mapM_cons]; rw [ih]
    have hpvs_eq : (ps'.mapM fun p => freshVar p.ty.toTTy) = ts.mapM freshVar := by
      rw [hpvs_aux ps', hts_eq]
    rw [lm_bind_run] at hrun₁; rcases hrun₁ with ⟨lbl, s, hlbl, h1⟩
    rw [fresh_run, Except.ok.injEq, Prod.mk.injEq] at hlbl; rcases hlbl with ⟨rfl, rfl⟩
    rw [lm_bind_run] at h1; rcases h1 with ⟨pvs, u, hpvs, h2⟩
    rw [hpvs_eq, mapM_freshVar_run, Except.ok.injEq, Prod.mk.injEq] at hpvs
    rcases hpvs with ⟨rfl, rfl⟩
    rw [lm_bind_run] at h2; rcases h2 with ⟨eb₁, q₁, heb₁, h3⟩
    rw [lm_bind_run] at h3; rcases h3 with ⟨ek₁, r₁, hek₁, hp⟩
    rw [lm_pure_run, Except.ok.injEq, Prod.mk.injEq] at hp
    rcases hp with ⟨he₁_eq, hn₁_eq⟩; subst he₁_eq; subst hn₁_eq
    have hmap_ty : ps'.map (fun (p : LcParam) => p.ty) = ps'.map LcParam.ty := rfl
    have hbind_jps : ∀ (qs : List LcParam) (rs : List LArg) (ctx : LCtx),
        ({ ctx with jps := (j, n, ps'.map (fun (p : LcParam) => p.ty)) :: ctx.jps }).bindAll
          qs rs =
        { ctx.bindAll qs rs with
          jps := (j, n, ps'.map (fun (p : LcParam) => p.ty)) :: (ctx.bindAll qs rs).jps } := by
      intro qs; induction qs with
      | nil => intro _ _; rfl
      | cons q qs ih =>
        intro rs ctx; cases rs with
        | nil => rfl
        | cons r rs => dsimp [LCtx.bindAll, LCtx.bind]; exact ih rs (ctx.bind q.id r q.ty)
    rw [hbind_jps, lowerCode_jp_unused env _ j n (ps'.map (fun (p : LcParam) => p.ty)) b' h0]
      at heb₁
    -- Unpack `.jmp j as` at `hek₁`:
    unfold lowerCode at hek₁
    dsimp only [List.lookup] at hek₁; simp only [beq_self_eq_true] at hek₁
    rw [hmap_ty] at hek₁
    by_cases hlen_bad : (as.length != (ps'.map LcParam.ty).length) = true
    · simp only [hlen_bad, ↓reduceIte] at hek₁; cases hek₁
    · simp only [hlen_bad, Bool.false_eq_true, ↓reduceIte] at hek₁
      rw [lm_bind_run] at hek₁; rcases hek₁ with ⟨r₂s, s_jmp, hr₂s, hp_jmp⟩
      have harg_jps : ∀ (as₀ : List LcArg) (tys₀ : List LcTy),
          ((as₀.zip tys₀).mapM
            fun (a, t) => argAt { c with jps := (j, n, ps'.map LcParam.ty) :: c.jps } a t) =
          ((as₀.zip tys₀).mapM fun (a, t) => argAt c a t) := by
        intro as₀; induction as₀ with
        | nil => intro _; rfl
        | cons a₀ as₀ ih =>
          intro tys₀; cases tys₀ with
          | nil => rfl
          | cons t₀ tys₀ =>
            simp only [List.zip_cons_cons, List.mapM_cons]
            have ha₀ : argAt { c with jps := (j, n, ps'.map LcParam.ty) :: c.jps } a₀ t₀ =
                argAt c a₀ t₀ := by cases a₀ <;> rfl
            rw [ha₀, ih tys₀]
      rw [harg_jps as (ps'.map LcParam.ty)] at hr₂s
      obtain ⟨rfl, hr₂s_len, hr₂s_all⟩ := mapM_zip_argAt_run_eq c as (ps'.map LcParam.ty) hr₂s
      rw [lm_pure_run, Except.ok.injEq, Prod.mk.injEq] at hp_jmp
      rcases hp_jmp with ⟨hek_eq, hq₁_eq⟩; subst hek_eq; subst hq₁_eq
      have has_len : as.length = ps'.length := by
        have hb := Bool.eq_false_iff.mpr hlen_bad
        simp only [bne_eq_false_iff_eq, List.length_map] at hb; exact hb
      have hr₂s_plen : r₂s.length = ps'.length := by
        rw [hr₂s_len, List.length_zip, List.length_map, has_len, Nat.min_self]
      have hpvs_plen : ((mkFreshVars ts (n + 1)).map vArg).length = ps'.length := by
        rw [List.length_map, mkFreshVars_length]; simp [ts, ws]
      have hc_same : LCtxSameTypes c c :=
        ⟨rfl, rfl, rfl, rfl, fun _ a _ h => ⟨a, h⟩, fun _ l _ h => ⟨l, h⟩⟩
      obtain ⟨eb₂, q₂, heb₂⟩ := lowerCode_sameTypes_ok env b'
        (hc_same.bindAll ps' hpvs_plen hr₂s_plen) heb₁ n
      have hrun₂ := bindParams_lower_ok env b' ps' as c hfresh (hr₂s_all n) heb₂
      obtain ⟨hle₂, _⟩ := lowerCode_bindersGe env (bindParams ps' as b') c n hrun₂
      refine ⟨hle₁, eb₂, q₂, hrun₂, hle₂, fun Γ _ Q X ρ₁ J₁ _ _ m _ ⟨rfl, rfl⟩ hwpG => ?_⟩
      have hts_map : (ps'.map LcParam.ty).map LcTy.toTTy = ts := by
        rw [← hts_eq, List.map_map]; rfl
      rw [hts_map] at hwpG
      dsimp only [LExpr.wp, LExpr.closed, lBlockIds, lBlockSig, List.map, JEnv.bind] at hwpG
      rw [mkFreshVars_map_ty ts (n + 1)] at hwpG
      let K₁ : Cont ts := fun xs m' =>
        LExpr.wp Γ Q X eb₁ (ρ₁.bind (mkFreshVars ts (n + 1)) ts xs) J₁ m'
      have hcl₁ : ∀ xs m',
          LExpr.wp Γ Q X eb₁ (ρ₁.bind (mkFreshVars ts (n + 1)) ts xs)
            (J₁.set n ts K₁) m' → K₁ xs m' :=
        fun _ m' hw => strip_jenv_wp env c ps' b' (by simp [ts, ws]) hwf heb₁ K₁ m' hw
      have hwj := hwpG (K₁, ()) ⟨hcl₁, trivial⟩
      rcases hwj with ⟨K', xs, hget, hev, hk⟩
      rw [jenv_get_set_self] at hget; injection hget with hkeq; subst hkeq
      let nb := n + 1 + ts.length
      let P₀ : EnvPred := fun ρ_a J_a ρ_b J_b =>
        ρ_a = ρ₁.bind (mkFreshVars ts (n + 1)) ts xs ∧ J_a = J₁ ∧ ρ_b = ρ₁ ∧ J_b = J₁
      have harg₀ : ∀ {a}, argIdsBelow a n → ArgSim P₀ nb n a a :=
        fun ha => ⟨argIdsBelow_mono (by omega) ha, ha, rfl, fun _ _ _ _ hp τ => by
          rcases hp with ⟨rfl, _, rfl, _⟩
          exact (larg_eval_bind_below ha xs fun b hb =>
            Nat.le_trans (Nat.le_succ n) (mkFreshVars_id_bounds ts (n + 1) b hb).1).symm⟩
      have hlbl₀ : ∀ {us l}, l < n → LblSim P₀ nb n us l l :=
        fun hl => ⟨by omega, hl, fun _ _ _ _ hp k₀ hg => by
          rcases hp with ⟨_, rfl, _, rfl⟩
          exact ⟨k₀, hg, fun _ _ h => h⟩⟩
      have hc₀ : LCtxSim false P₀ nb n c c :=
        { fn_eq := rfl, ret_eq := rfl, params_eq := rfl
          rt_sim := harg₀ hwf.1
          vars_sim := fun x a t h => ⟨a, h, harg₀ (hwf.2.1 x a t h)⟩
          jps_sim := fun j₀ l us h => ⟨l, h, hlbl₀ (hwf.2.2.1 j₀ l us h)⟩
          loop_sim := by
            cases hl : c.loop?
            · trivial
            · dsimp only [LoopSim]; exact hlbl₀ (hwf.2.2.2 _ hl) }
      have hargs_sim : ArgsSim P₀ nb n ((mkFreshVars ts (n + 1)).map vArg) r₂s := by
        have h := evalArgs_fresh_argsSim (J₁ := J₁) ws (n + 1) ρ₁ r₂s xs
          (mapM_zip_argAt_wf hwf as (ps'.map LcParam.ty) (hr₂s_all n)) hev
        have hnb : n + 1 + ws.length = nb := by simp [nb, ts]
        rw [hnb] at h; exact h
      obtain ⟨_, eb₂', _, heb₂', _, hwp_sim⟩ :=
        (CodeSim.refl env b').2 (hc₀.bindAll ps' hargs_sim) (fun hd => by cases hd) heb₁
      rw [heb₂] at heb₂'; injection heb₂' with hp₂; rcases Prod.mk.inj hp₂ with ⟨rfl, _⟩
      exact hwp_sim Γ Q X (ρ₁.bind (mkFreshVars ts (n + 1)) ts xs) J₁ ρ₁ J₁ m
        (fun h => by cases h) ⟨rfl, rfl, rfl, rfl⟩ hk

end LeanQbe.T.LeanLCNF.Passes.Control
