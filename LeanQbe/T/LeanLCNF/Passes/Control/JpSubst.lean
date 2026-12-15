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

private theorem lmBind_mp {α β : Type} {m : LM α} {f : α → LM β} {n : Nat} {r : β × Nat}
    (h : (m >>= f).run n = .ok r) : ∃ a n₁, m.run n = .ok (a, n₁) ∧ (f a).run n₁ = .ok r := by
  dsimp only [StateT.run, Bind.bind, StateT.bind, Except.bind] at h
  cases hm : m.run n with
  | error e => rw [show m n = .error e from hm] at h; cases h
  | ok p => rw [show m n = .ok p from hm] at h; exact ⟨p.1, p.2, rfl, h⟩

private theorem lmBind_mpr {α β : Type} {m : LM α} {f : α → LM β} {n : Nat} {r : β × Nat}
    {a : α} {n₁ : Nat} (hm : m.run n = .ok (a, n₁)) (hf : (f a).run n₁ = .ok r) :
    (m >>= f).run n = .ok r := by
  dsimp only [StateT.run, Bind.bind, StateT.bind, Except.bind]
  rw [show m n = .ok (a, n₁) from hm]; exact hf

private theorem lmPure_eq {α : Type} {a b : α} {n m : Nat}
    (h : (pure a : LM α).run n = .ok (b, m)) : a = b ∧ n = m :=
  Prod.mk.inj (Except.ok.inj h)

private theorem lmFresh_eq {a n m : Nat} (h : fresh.run n = .ok (a, m)) : n = a ∧ n + 1 = m :=
  Prod.mk.inj (Except.ok.inj h)

private theorem lm_same_of_track {m : Nat} {act₁ act₂ : LM LExpr}
    (ht : LMTrack none 0 m act₁ act₂) :
    ∀ {e m'}, act₁.run m = .ok (e, m') → act₂.run m = .ok (e, m') :=
  fun h => (ht trivial (Nat.zero_le _) h).2.2

private theorem mapM_param_freshVar_eq :
    ∀ ps : List LcParam,
      (ps.mapM fun p => freshVar p.ty.toTTy) = (ps.map (·.ty.toTTy)).mapM freshVar
  | [] => rfl
  | _ :: ps => by simp only [List.map_cons, List.mapM_cons, mapM_param_freshVar_eq ps]

private theorem mapM_param_freshVar_run (ps : List LcParam) (m : Nat) :
    (ps.mapM fun p => freshVar p.ty.toTTy).run m =
      .ok (mkFreshVars (ps.map (·.ty.toTTy)) m, m + (ps.map (·.ty.toTTy)).length) := by
  rw [mapM_param_freshVar_eq ps]; exact mapM_freshVar_run _ m

private theorem map_ty_toTTy_eq :
    ∀ ps : List LcParam, (ps.map (·.ty)).map LcTy.toTTy = ps.map (·.ty.toTTy)
  | [] => rfl
  | _ :: ps => by simp only [List.map_cons, map_ty_toTTy_eq ps]

private theorem bindAll_jps_cons (entry : Nat × Nat × List LcTy) :
    ∀ (qs : List LcParam) (rs : List LArg) (ctx : LCtx),
      ({ ctx with jps := entry :: ctx.jps }).bindAll qs rs =
      { ctx.bindAll qs rs with jps := entry :: (ctx.bindAll qs rs).jps }
  | [], _, _ | _ :: _, [], _ => rfl
  | q :: qs, r :: rs, ctx => bindAll_jps_cons entry qs rs (ctx.bind q.id r q.ty)

private theorem freshParams_next_le :
    ∀ (ps : List LcParam) (s : List (Nat × Nat)) (n : Nat), n ≤ (freshParams s n ps).2.2
  | [], _, _ => Nat.le_refl _
  | p :: ps, s, n => by
    dsimp only [freshParams]
    exact Nat.le_trans (Nat.le_succ n) (freshParams_next_le ps ((p.id, n) :: s) (n + 1))

private theorem ne_of_beq_false {a b : Nat} (h : (a == b) = false) : a ≠ b :=
  fun he => by rw [he, beq_self_eq_true] at h; cases h

private theorem add_eq_zero_left {a b : Nat} (h : a + b = 0) : a = 0 :=
  (Nat.add_eq_zero_iff.mp h).1

private theorem add_eq_zero_right {a b : Nat} (h : a + b = 0) : b = 0 :=
  (Nat.add_eq_zero_iff.mp h).2

theorem cvar_run_eq (c : LCtx) (x m : Nat) {p : LArg × LcTy} {s : Nat}
    (h : (c.var x).run m = .ok (p, s)) : m = s ∧ c.vars.lookup x = some p := by
  dsimp only [LCtx.var] at h
  cases hlu : c.vars.lookup x with
  | none => rw [hlu] at h; cases h
  | some q =>
    rw [hlu] at h
    obtain ⟨rfl, rfl⟩ := lmPure_eq h
    exact ⟨rfl, rfl⟩

theorem argAt_run_eq (c : LCtx) (a : LcArg) (t : LcTy) (m : Nat) {r : LArg} {s : Nat}
    (h : (argAt c a t).run m = .ok (r, s)) : m = s ∧ ∀ n, (argAt c a t).run n = .ok (r, n) := by
  cases a with
  | erased =>
    dsimp only [argAt] at h ⊢
    obtain ⟨rfl, rfl⟩ := lmPure_eq h
    exact ⟨rfl, fun _ => rfl⟩
  | var x =>
    dsimp only [argAt] at h ⊢
    obtain ⟨⟨xa, xt⟩, u, hxv, h1⟩ := lmBind_mp h
    obtain ⟨rfl, hlu⟩ := cvar_run_eq c x m hxv
    dsimp only at h1
    by_cases hw : (xt.width == t.width) = true
    · rw [ite_eq_left hw] at h1
      obtain ⟨rfl, rfl⟩ := lmPure_eq h1
      refine ⟨rfl, fun n => lmBind_mpr (a := (xa, xt)) (by dsimp only [LCtx.var]; rw [hlu]; rfl) ?_⟩
      dsimp only; rw [ite_eq_left hw]; rfl
    · rw [ite_eq_right hw] at h1; cases h1

theorem mapM_zip_argAt_run_eq (c : LCtx) :
    ∀ (as : List LcArg) (ts : List LcTy) {m rs s},
      ((as.zip ts).mapM fun (a, t) => argAt c a t).run m = .ok (rs, s) →
      m = s ∧ rs.length = (as.zip ts).length ∧
      ∀ n, ((as.zip ts).mapM fun (a, t) => argAt c a t).run n = .ok (rs, n)
  | [], _, _, _, _, h | _ :: _, [], _, _, _, h => by
    simp only [List.zip_nil_left, List.zip_nil_right, List.mapM_nil] at h ⊢
    obtain ⟨rfl, rfl⟩ := lmPure_eq h
    exact ⟨rfl, rfl, fun _ => rfl⟩
  | a :: as, t :: ts, m, _, s, h => by
    simp only [List.zip_cons_cons, List.mapM_cons] at h ⊢
    obtain ⟨r, u, hr, h1⟩ := lmBind_mp h
    obtain ⟨rfl, hr_all⟩ := argAt_run_eq c a t m hr
    obtain ⟨tl, w, htl, hp⟩ := lmBind_mp h1
    obtain ⟨rfl, hlen, htl_all⟩ := mapM_zip_argAt_run_eq c as ts htl
    obtain ⟨rfl, rfl⟩ := lmPure_eq hp
    exact ⟨rfl, congrArg (· + 1) hlen, fun n =>
      lmBind_mpr (hr_all n) (lmBind_mpr (htl_all n) rfl)⟩

private theorem selfTailJump?_some_eq {c : LCtx} {x : Nat} {ty : LcTy} {v : LcVal} {k : LcCode}
    {jump : LM LExpr} (hst : selfTailJump? c (.let_ x ty v k) = some jump) :
    ∃ lbl f as, c.loop? = some lbl ∧ v = .fap f as ∧
      isSelfTail c.fn c.params.length (.let_ x ty (.fap f as) k) = true ∧
      jump = ((as.zip c.params).mapM fun (a, t) => argAt c a t) >>=
        fun args => pure (.jump lbl (c.params.map LcTy.toTTy) args) := by
  cases v with
  | fap f as =>
    dsimp only [selfTailJump?] at hst
    cases hl : c.loop? with
    | none => rw [hl] at hst; cases hst
    | some lbl =>
      rw [hl] at hst; dsimp only at hst
      by_cases his : isSelfTail c.fn c.params.length (.let_ x ty (.fap f as) k) = true
      · rw [ite_eq_left his] at hst
        injection hst with hj
        exact ⟨lbl, f, as, rfl, rfl, his, hj.symm⟩
      · rw [ite_eq_right his] at hst; cases hst
  | _ => cases hst

private theorem track_bindersGe_of {m : Nat} {act : LM LExpr} {e : LExpr} {m' : Nat}
    (ht : LMTrack none m m act act) (h : act.run m = .ok (e, m')) :
    m ≤ m' ∧ lExprBindersGe m e = true :=
  let r := ht trivial (Nat.le_refl _) h; ⟨r.1, r.2.1⟩

private theorem track_bindersGe_k {env : LEnv} {c : LCtx} {k : LcCode} {m : Nat}
    (hk : ∀ w {e m'}, (lowerCode env c k).run w = .ok (e, m') →
      w ≤ m' ∧ lExprBindersGe w e = true)
    {w : Nat} (hw : m ≤ w) :
    LMTrack none m w (lowerCode env c k) (lowerCode env c k) :=
  fun _ _ _ _ h3 =>
    let ⟨hle, hge⟩ := hk w h3; ⟨hle, lExprBindersGe_mono hw _ hge, h3⟩

mutual
theorem lowerCode_bindersGe (env : LEnv) :
    ∀ (code : LcCode) (c : LCtx) (m : Nat) {e : LExpr} {m' : Nat},
      (lowerCode env c code).run m = .ok (e, m') →
      m ≤ m' ∧ lExprBindersGe m e = true
  | .let_ x ty v k, c, m, e, m', h => by
    dsimp only [lowerCode] at h
    cases hst : selfTailJump? c (.let_ x ty v k) with
    | some jump =>
      rw [hst] at h
      obtain ⟨lbl, f, as, _, rfl, _, rfl⟩ := selfTailJump?_some_eq hst
      obtain ⟨args, s, ha, hp⟩ := lmBind_mp h
      obtain ⟨rfl, _, _⟩ := mapM_zip_argAt_run_eq c as c.params ha
      obtain ⟨rfl, rfl⟩ := lmPure_eq hp
      exact ⟨Nat.le_refl _, rfl⟩
    | none =>
      rw [hst] at h
      exact track_bindersGe_of (lowerVal_track env c ty v none m m _ _
        fun _ hu r => track_bindersGe_k (fun w => lowerCode_bindersGe env k (c.bind x r ty) w) hu) h
  | .jp j ps b k, c, m, e, m', h => by
    dsimp only [lowerCode] at h
    let ts := ps.map (·.ty.toTTy)
    obtain ⟨lbl, s, hlbl, h1⟩ := lmBind_mp h
    obtain ⟨rfl, rfl⟩ := lmFresh_eq hlbl
    obtain ⟨pvs, u, hpvs, h2⟩ := lmBind_mp h1
    rw [mapM_param_freshVar_run] at hpvs
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hpvs)
    obtain ⟨eb, q, heb, h3⟩ := lmBind_mp h2
    obtain ⟨ek, r, hek, hp⟩ := lmBind_mp h3
    obtain ⟨rfl, rfl⟩ := lmPure_eq hp
    obtain ⟨hq, hgeb⟩ := lowerCode_bindersGe env b _ (m + 1 + ts.length) heb
    obtain ⟨hr, hgek⟩ := lowerCode_bindersGe env k _ q hek
    have hm1 : m ≤ m + 1 := Nat.le_succ m
    have hm_len : m ≤ m + 1 + ts.length := Nat.le_trans hm1 (Nat.le_add_right _ _)
    have hm_q : m ≤ q := Nat.le_trans hm_len hq
    refine ⟨Nat.le_trans hm_q hr, ?_⟩
    dsimp only [lExprBindersGe, lBlocksBindersGe]
    rw [decide_eq_true (Nat.le_refl m), mkFreshVars_all_ge ts (m + 1) m hm1,
      lExprBindersGe_mono hm_len eb hgeb, lExprBindersGe_mono hm_q ek hgek]
    rfl
  | .jmp j as, c, m, e, m', h => by
    dsimp only [lowerCode] at h
    cases hj : c.jps.lookup j with
    | none => rw [hj] at h; cases h
    | some p =>
      rcases p with ⟨lbl, ts⟩; rw [hj] at h; dsimp only at h
      by_cases hne : (as.length != ts.length) = true
      · rw [ite_eq_left hne] at h; cases h
      · rw [ite_eq_right hne] at h
        obtain ⟨args, s, ha, hp⟩ := lmBind_mp h
        obtain ⟨rfl, _, _⟩ := mapM_zip_argAt_run_eq c as ts ha
        obtain ⟨rfl, rfl⟩ := lmPure_eq hp
        exact ⟨Nat.le_refl _, rfl⟩
  | .cases x alts, c, m, _, _, h =>
    track_bindersGe_of (lowerCases_track c x (lowerAlts_bindersGe env alts c m m (Nat.le_refl _))) h
  | .ret a, c, m, _, _, h => by
    dsimp only [lowerCode] at h
    obtain ⟨r, s, hr, hp⟩ := lmBind_mp h
    obtain ⟨rfl, _⟩ := argAt_run_eq c a c.retTy m hr
    obtain ⟨rfl, rfl⟩ := lmPure_eq hp
    exact ⟨Nat.le_refl _, rfl⟩
  | .unreach, _, m, _, _, h => by
    dsimp only [lowerCode] at h
    obtain ⟨rfl, rfl⟩ := lmPure_eq h
    exact ⟨Nat.le_refl _, rfl⟩
  | .oset x i y k, c, m, _, _, h => by
    dsimp only [lowerCode] at h
    obtain ⟨⟨xa, _⟩, _, hxv, h1⟩ := lmBind_mp h
    obtain ⟨rfl, _⟩ := cvar_run_eq c x m hxv
    obtain ⟨ya, _, hyv, h2⟩ := lmBind_mp h1
    obtain ⟨rfl, _⟩ := argAt_run_eq c y .tobject m hyv
    exact track_bindersGe_of (storeAt_track i64 ya xa (8 + 8 * i) none m m _ _
      fun _ hw => track_bindersGe_k (fun w => lowerCode_bindersGe env k c w) hw) h2
  | .uset x i y k, c, m, _, _, h => by
    dsimp only [lowerCode] at h
    obtain ⟨⟨ya, _⟩, _, hyv, h1⟩ := lmBind_mp h
    obtain ⟨rfl, _⟩ := cvar_run_eq c y m hyv
    obtain ⟨⟨xa, _⟩, _, hxv, h2⟩ := lmBind_mp h1
    obtain ⟨rfl, _⟩ := cvar_run_eq c x m hxv
    exact track_bindersGe_of (storeAt_track i64 ya xa (8 + 8 * i) none m m _ _
      fun _ hw => track_bindersGe_k (fun w => lowerCode_bindersGe env k c w) hw) h2
  | .sset x n o y t k, c, m, _, _, h => by
    dsimp only [lowerCode] at h
    obtain ⟨ya, _, hyv, h1⟩ := lmBind_mp h
    obtain ⟨rfl, _⟩ := argAt_run_eq c (.var y) t m hyv
    obtain ⟨⟨xa, _⟩, _, hxv, h2⟩ := lmBind_mp h1
    obtain ⟨rfl, _⟩ := cvar_run_eq c x m hxv
    exact track_bindersGe_of (storeAt_track t.toTTy ya xa (8 + 8 * n + o) none m m _ _
      fun _ hw => track_bindersGe_k (fun w => lowerCode_bindersGe env k c w) hw) h2
  | .setTag x cidx k, c, m, _, _, h => by
    dsimp only [lowerCode] at h
    obtain ⟨⟨xa, _⟩, _, hxv, h1⟩ := lmBind_mp h
    obtain ⟨rfl, _⟩ := cvar_run_eq c x m hxv
    exact track_bindersGe_of (storeAt_track i8 (imm 8 cidx) xa 7 none m m _ _
      fun _ hw => track_bindersGe_k (fun w => lowerCode_bindersGe env k c w) hw) h1
  | .inc x n chk k, c, m, _, _, h => by
    dsimp only [lowerCode] at h
    obtain ⟨⟨xa, xt⟩, _, hxv, h1⟩ := lmBind_mp h
    obtain ⟨rfl, _⟩ := cvar_run_eq c x m hxv
    exact track_bindersGe_of (emitInc_track xa xt n chk none m m _ _
      fun _ hw => track_bindersGe_k (fun w => lowerCode_bindersGe env k c w) hw) h1
  | .dec x n chk k, c, m, _, _, h => by
    dsimp only [lowerCode] at h
    obtain ⟨⟨xa, xt⟩, _, hxv, h1⟩ := lmBind_mp h
    obtain ⟨rfl, _⟩ := cvar_run_eq c x m hxv
    exact track_bindersGe_of (emitDec_track c.rt xa xt n chk none m m _ _
      fun _ hw => track_bindersGe_k (fun w => lowerCode_bindersGe env k c w) hw) h1
  | .del x k, c, m, _, _, h => by
    dsimp only [lowerCode] at h
    obtain ⟨⟨xa, _⟩, _, hxv, h1⟩ := lmBind_mp h
    obtain ⟨rfl, _⟩ := cvar_run_eq c x m hxv
    exact track_bindersGe_of (call0_track "lcnf_free_obj" [i64, i64] [c.rt, xa] none m m _ _
      fun _ hw => track_bindersGe_k (fun w => lowerCode_bindersGe env k c w) hw) h1

theorem lowerAlts_bindersGe (env : LEnv) :
    ∀ (alts : List (LcPat × LcCode)) (c : LCtx) (base m : Nat),
      base ≤ m → AltsTrack none base m (lowerAlts env c alts) (lowerAlts env c alts)
  | [], _, _, _, _ => trivial
  | (_, b) :: rest, c, base, m, hbm =>
    ⟨rfl, fun _ hu =>
      track_bindersGe_k (fun w => lowerCode_bindersGe env b c w) (Nat.le_trans hbm hu),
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
  ⟨ha.fn_eq, ha.rt_eq, fun z hz _ t₁ hlu =>
    ⟨t₁, (ha.vars_eq z (of_decide_eq_true hz)).symm.trans hlu, rfl⟩⟩

private theorem argUsesVar_lt_of_max {a : LcArg} {bound z : Nat}
    (hm : maxIdArg a < bound) (hu : argUsesVar z a = true) : z < bound := by
  cases a with
  | erased => cases hu
  | var x => dsimp only [argUsesVar] at hu; rw [beq_iff_eq.mp hu]; exact hm

private theorem argsUseVar_lt_of_max :
    ∀ {as : List LcArg} {bound z : Nat},
      maxIdArgs as < bound → argsUseVar z as = true → z < bound
  | [], _, _, _, hu => by cases hu
  | a :: as, bound, z, hm, hu => by
    dsimp only [maxIdArgs, argsUseVar] at hm hu
    rcases (Bool.or_eq_true _ _).mp hu with h1 | h2
    · exact argUsesVar_lt_of_max (Nat.lt_of_le_of_lt (Nat.le_max_left ..) hm) h1
    · exact argsUseVar_lt_of_max (Nat.lt_of_le_of_lt (Nat.le_max_right ..) hm) h2

private theorem valUsesVar_lt_of_max {v : LcVal} {bound z : Nat}
    (hm : maxIdVal v < bound) (hu : valUsesVar z v = true) : z < bound := by
  cases v with
  | lit _ | erased => cases hu
  | ap f as =>
    dsimp only [maxIdVal, valUsesVar] at hm hu
    rcases (Bool.or_eq_true _ _).mp hu with h1 | h2
    · rw [beq_iff_eq.mp h1]; exact Nat.lt_of_le_of_lt (Nat.le_max_left ..) hm
    · exact argsUseVar_lt_of_max (Nat.lt_of_le_of_lt (Nat.le_max_right ..) hm) h2
  | ctor _ as | fap _ as | pap _ as => exact argsUseVar_lt_of_max hm hu
  | oproj _ w | uproj _ w | sproj _ _ w | reset _ w | box _ w | unbox w | isShared w =>
    dsimp only [maxIdVal, valUsesVar] at hm hu; rw [beq_iff_eq.mp hu]; exact hm
  | reuse w _ _ as =>
    dsimp only [maxIdVal, valUsesVar] at hm hu
    rcases (Bool.or_eq_true _ _).mp hu with h1 | h2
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
      · have hne : x ≠ y := fun h => ne_of_beq_false hyx h.symm
        have hne2 : (next == (σ.lookup y).getD y) = false :=
          beq_eq_false_iff_ne.mpr (Nat.ne_of_gt (renVar_lt_next ha hk))
        rw [beq_eq_false_iff_ne.mpr hne]; exact hne2
      · rw [beq_iff_eq.mp hyx]; dsimp only [Option.getD]; rw [beq_self_eq_true, beq_self_eq_true]
    rw [heq]
  | .let_ _ _ _ k₁ =>
    dsimp only [alphaRenameCode]; rcases alphaRenameCode _ _ _ k₁ with ⟨_, _⟩; rfl
  | .jp _ ps₁ b₁ k₁ =>
    dsimp only [alphaRenameCode]
    rcases freshParams _ _ ps₁ with ⟨_, _, _⟩
    rcases alphaRenameCode _ _ _ b₁ with ⟨_, _⟩
    rcases alphaRenameCode _ _ _ k₁ with ⟨_, _⟩; rfl
  | .jmp .. | .unreach => rfl
  | .cases _ alts₁ =>
    dsimp only [alphaRenameCode]; rcases alphaRenameAlts _ _ _ alts₁ with ⟨_, _⟩; rfl
  | .oset _ _ _ k₁ | .uset _ _ _ k₁ | .sset _ _ _ _ _ k₁
  | .setTag _ _ k₁ | .inc _ _ _ k₁ | .dec _ _ _ k₁ | .del _ k₁ =>
    dsimp only [alphaRenameCode]; rcases alphaRenameCode _ _ _ k₁ with ⟨_, _⟩; rfl

private theorem ren_selfTail_let_ok {env : LEnv} {σ : List (Nat × Nat)} {on : Nat → Bool}
    {c₁ c₂ : LCtx} (hw : VarWidthEq σ on c₁ c₂)
    (hparams : c₁.params = c₂.params) (hloop : c₁.loop? = c₂.loop?)
    {x x' : Nat} {ty : LcTy} {v : LcVal} {k k' : LcCode}
    (hv : ∀ z, valUsesVar z v = true → on z = true)
    (his : isSelfTail c₂.fn c₂.params.length (.let_ x' ty (renVal σ v) k') =
      isSelfTail c₁.fn c₁.params.length (.let_ x ty v k))
    (hk : ∀ r {n e n'}, (lowerCode env (c₁.bind x r ty) k).run n = .ok (e, n') →
      (lowerCode env (c₂.bind x' r ty) k').run n = .ok (e, n'))
    {n : Nat} {e : LExpr} {n' : Nat}
    (h : (lowerCode env c₁ (.let_ x ty v k)).run n = .ok (e, n')) :
    (lowerCode env c₂ (.let_ x' ty (renVal σ v) k')).run n = .ok (e, n') := by
  dsimp only [lowerCode] at h ⊢
  cases hst₁ : selfTailJump? c₁ (.let_ x ty v k) with
  | some jump₁ =>
    rw [hst₁] at h
    obtain ⟨lbl, f, as, hl₁, rfl, his₁, rfl⟩ := selfTailJump?_some_eq hst₁
    have his₂ : isSelfTail c₂.fn c₂.params.length (.let_ x' ty (.fap f (renArgs σ as)) k') = true :=
      his.trans his₁
    have hst₂ : selfTailJump? c₂ (.let_ x' ty (.fap f (renArgs σ as)) k') = some (do
        let args ← ((renArgs σ as).zip c₂.params).mapM fun (a, t) => argAt c₂ a t
        pure (.jump lbl (c₂.params.map LcTy.toTTy) args)) := by
      dsimp only [selfTailJump?]; rw [← hloop, hl₁]; dsimp only; rw [ite_eq_left his₂]
    dsimp only [renVal]; rw [hst₂, ← hparams]
    exact lm_bind_ok_left (ren_mapM_zip_tys_ok hw as c₁.params hv) h
  | none =>
    rw [hst₁] at h
    have hst₂ : selfTailJump? c₂ (.let_ x' ty (renVal σ v) k') = none := by
      cases v with
      | fap f as =>
        dsimp only [renVal, selfTailJump?] at his hst₁ ⊢
        rw [← hloop]
        cases hl₁ : c₁.loop? with
        | none => rfl
        | some lbl =>
          rw [hl₁] at hst₁; dsimp only at hst₁ ⊢
          by_cases hcond : isSelfTail c₁.fn c₁.params.length (.let_ x ty (.fap f as) k) = true
          · rw [ite_eq_left hcond] at hst₁; cases hst₁
          · rw [ite_eq_right (his ▸ hcond)]
      | _ => rfl
    rw [hst₂]
    have hmid : (lowerVal env c₁ ty v (fun r => lowerCode env (c₂.bind x' r ty) k')).run n =
        .ok (e, n') :=
      lm_same_of_track (lowerVal_track env c₁ ty v none 0 n _ _ fun _ _ r => track0_step (hk r)) h
    exact lowerVal_renVal_ok env hw ty v hv _ hmid

private theorem ren_cvar_lookup_ok {σ : List (Nat × Nat)} {on : Nat → Bool} {c₁ c₂ : LCtx}
    (hw : VarWidthEq σ on c₁ c₂) {x : Nat} (hx : on x = true) {n s : Nat} {p : LArg × LcTy}
    (hxv : (c₁.var x).run n = .ok (p, s)) :
    n = s ∧ ∃ xt₂, (c₂.var (renVar σ x)).run n = .ok ((p.1, xt₂), n) := by
  obtain ⟨rfl, hlu₁⟩ := cvar_run_eq c₁ x n hxv
  obtain ⟨xt₂, hlu₂, _⟩ := hw.2.2 x hx p.1 p.2 hlu₁
  exact ⟨rfl, xt₂, by dsimp only [LCtx.var]; rw [hlu₂]; rfl⟩

private theorem ren_cvar_exact_ok {c₁ c₂ : LCtx} {x x' : Nat}
    (hlu_eq : c₁.vars.lookup x = c₂.vars.lookup x') {n : Nat} {p : LArg × LcTy} {s : Nat}
    (h : (c₁.var x).run n = .ok (p, s)) : n = s ∧ (c₂.var x').run n = .ok (p, n) := by
  obtain ⟨rfl, hlu⟩ := cvar_run_eq c₁ x n h
  exact ⟨rfl, by dsimp only [LCtx.var]; rw [← hlu_eq, hlu]; rfl⟩

mutual
private theorem alphaRenameCode_lower_ok (env : LEnv) :
    ∀ (code : LcCode) {σ τ : List (Nat × Nat)} {bound next : Nat} {c₁ c₂ : LCtx},
      maxIdCode code < bound →
      AlphaCtx σ τ bound next c₁ c₂ →
      ∀ {n : Nat} {e : LExpr} {n' : Nat},
        (lowerCode env c₁ code).run n = .ok (e, n') →
        (lowerCode env c₂ (alphaRenameCode σ τ next code).1).run n = .ok (e, n')
  | .let_ x ty v k, σ, τ, bound, next, c₁, c₂, hmax, ha, n, e, n', h => by
    dsimp only [maxIdCode] at hmax
    have hx : x < bound := (Nat.max_lt.mp hmax).1
    have hvk := Nat.max_lt.mp (Nat.max_lt.mp hmax).2
    have his := alphaRename_isSelfTail ha c₂.fn c₂.params.length x ty v k hx hvk.2
    rw [← ha.fn_eq, ← ha.params_eq] at his
    dsimp only [alphaRenameCode]
    rcases hak : alphaRenameCode ((x, next) :: σ) τ (next + 1) k with ⟨k', next'⟩
    rw [hak] at his
    exact ren_selfTail_let_ok ha.toVarWidthEq ha.params_eq ha.loop_eq
      (fun z hz => decide_eq_true (valUsesVar_lt_of_max hvk.1 hz))
      (by rw [← ha.fn_eq, ← ha.params_eq]; exact his)
      (fun r {_ _ _} h1 => by
        have h2 := alphaRenameCode_lower_ok env k hvk.2 (ha.pushVar hx r ty) h1
        rw [hak] at h2; exact h2) h
  | .jp j ps b k, σ, τ, bound, next, c₁, c₂, hmax, ha, n, e, n', h => by
    dsimp only [maxIdCode] at hmax
    have hj := (Nat.max_lt.mp hmax).1
    have hps_bk := Nat.max_lt.mp (Nat.max_lt.mp hmax).2
    have hbk := Nat.max_lt.mp hps_bk.2
    dsimp only [alphaRenameCode]
    rcases hfp : freshParams σ (next + 1) ps with ⟨ps', σb, next1⟩
    rcases hab : alphaRenameCode σb ((j, next) :: τ) next1 b with ⟨b', next2⟩
    rcases hak : alphaRenameCode σ ((j, next) :: τ) next2 k with ⟨k', next3⟩
    dsimp only [lowerCode] at h ⊢
    let ts := ps.map (·.ty.toTTy)
    obtain ⟨lbl, s, hlbl, h1⟩ := lmBind_mp h
    obtain ⟨rfl, rfl⟩ := lmFresh_eq hlbl
    obtain ⟨pvs, u, hpvs, h2⟩ := lmBind_mp h1
    rw [mapM_param_freshVar_run] at hpvs
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hpvs)
    obtain ⟨eb, q, heb, h3⟩ := lmBind_mp h2
    obtain ⟨ek, r, hek, hpure⟩ := lmBind_mp h3
    obtain ⟨rfl, rfl⟩ := lmPure_eq hpure
    have ha_jp := ha.pushJp hj n (ps.map (·.ty))
    have hlen : ((mkFreshVars ts (n + 1)).map vArg).length = ps.length := by
      rw [List.length_map, mkFreshVars_length, List.length_map]
    have hspec := freshParams_spec ps σ ((j, next) :: τ) bound (next + 1)
      { c₁ with jps := (j, n, ps.map (·.ty)) :: c₁.jps }
      { c₂ with jps := (next, n, ps.map (·.ty)) :: c₂.jps }
      ((mkFreshVars ts (n + 1)).map vArg) hlen hps_bk.1 ha_jp
    rw [hfp] at hspec; rcases hspec with ⟨_, htys, hle1, ha_b⟩
    have heb' := alphaRenameCode_lower_ok env b hbk.1 ha_b heb
    rw [hab] at heb'
    have hle12 := alphaRenameCode_next_le b σb ((j, next) :: τ) next1
    rw [hab] at hle12
    have hek' :=
      alphaRenameCode_lower_ok env k hbk.2 (ha_jp.mono_next (Nat.le_trans hle1 hle12)) hek
    rw [hak] at hek'
    rw [htys]
    have hts' : ps'.map (·.ty.toTTy) = ts := by
      rw [← map_ty_toTTy_eq ps', htys, map_ty_toTTy_eq ps]
    refine lmBind_mpr (a := n) (n₁ := n + 1) rfl ?_
    refine lmBind_mpr (a := mkFreshVars ts (n + 1)) (n₁ := n + 1 + ts.length)
      (by rw [mapM_param_freshVar_run, hts']) ?_
    exact lmBind_mpr heb' (lmBind_mpr hek' rfl)
  | .jmp j as, σ, τ, bound, next, c₁, c₂, hmax, ha, n, e, n', h => by
    dsimp only [maxIdCode] at hmax
    obtain ⟨hj, has⟩ := Nat.max_lt.mp hmax
    dsimp only [alphaRenameCode, lowerCode] at h ⊢
    rw [← ha.jps_eq j hj, ← ha.fn_eq, renArgs_length]
    cases hj₁ : c₁.jps.lookup j with
    | none => rw [hj₁] at h; cases h
    | some p =>
      rcases p with ⟨lbl, ts⟩; rw [hj₁] at h; dsimp only at h ⊢
      by_cases hbad : (as.length != ts.length) = true
      · rw [ite_eq_left hbad] at h; cases h
      · rw [ite_eq_right hbad] at h ⊢
        exact lm_bind_ok_left
          (ren_mapM_zip_tys_ok ha.toVarWidthEq as ts fun z hz =>
            decide_eq_true (argsUseVar_lt_of_max has hz)) h
  | .cases x alts, σ, τ, bound, next, c₁, c₂, hmax, ha, n, e, n', h => by
    dsimp only [maxIdCode] at hmax
    obtain ⟨hx, halts⟩ := Nat.max_lt.mp hmax
    dsimp only [alphaRenameCode]
    rcases haa : alphaRenameAlts σ τ next alts with ⟨alts', next'⟩
    dsimp only [lowerCode] at h ⊢
    have hmid : (lowerCases c₁ x (lowerAlts env c₂ alts')).run n = .ok (e, n') :=
      lm_same_of_track (lowerCases_track c₁ x
        (alphaRenameAlts_lower_ok env alts halts ha haa n)) h
    rw [lowerCases_eq] at hmid ⊢
    obtain ⟨p, s, hxv, hb⟩ := lmBind_mp hmid
    obtain ⟨rfl, hxv₂⟩ := ren_cvar_exact_ok (ha.vars_eq x hx) hxv
    exact lmBind_mpr hxv₂ hb
  | .ret a, σ, τ, bound, next, c₁, c₂, hmax, ha, n, e, n', h => by
    dsimp only [alphaRenameCode, lowerCode] at h ⊢
    rw [← ha.ret_eq]
    exact lm_bind_ok_left
      (ren_argAt_ok ha.toVarWidthEq c₁.retTy fun z hz =>
        decide_eq_true (argUsesVar_lt_of_max hmax hz)) h
  | .unreach, _, _, _, _, _, _, _, ha, _, _, _, h => by
    dsimp only [alphaRenameCode, lowerCode] at h ⊢; rw [← ha.rt_eq]; exact h
  | .oset x i y k, σ, τ, bound, next, c₁, c₂, hmax, ha, n, e, n', h => by
    dsimp only [maxIdCode] at hmax
    have hx := (Nat.max_lt.mp hmax).1
    obtain ⟨hy, hk⟩ := Nat.max_lt.mp (Nat.max_lt.mp hmax).2
    dsimp only [alphaRenameCode]
    rcases hak : alphaRenameCode σ τ next k with ⟨k', _⟩
    dsimp only [lowerCode] at h ⊢
    obtain ⟨⟨xa, xt⟩, s, hxv, h1⟩ := lmBind_mp h
    obtain ⟨rfl, xt₂, hxv₂⟩ := ren_cvar_lookup_ok ha.toVarWidthEq (decide_eq_true hx) hxv
    obtain ⟨ya, u, hyv, h2⟩ := lmBind_mp h1
    refine lmBind_mpr hxv₂ (lmBind_mpr (ren_argAt_ok ha.toVarWidthEq .tobject
      (fun z hz => decide_eq_true (argUsesVar_lt_of_max hy hz)) n ya u hyv) ?_)
    exact lm_same_of_track (storeAt_track i64 ya xa (8 + 8 * i) none 0 u _ _
      fun _ _ => track0_step fun h3 => by
        have h4 := alphaRenameCode_lower_ok env k hk ha h3; rw [hak] at h4; exact h4) h2
  | .uset x i y k, σ, τ, bound, next, c₁, c₂, hmax, ha, n, e, n', h => by
    dsimp only [maxIdCode] at hmax
    have hx := (Nat.max_lt.mp hmax).1
    obtain ⟨hy, hk⟩ := Nat.max_lt.mp (Nat.max_lt.mp hmax).2
    dsimp only [alphaRenameCode]
    rcases hak : alphaRenameCode σ τ next k with ⟨k', _⟩
    dsimp only [lowerCode] at h ⊢
    obtain ⟨⟨ya, yt⟩, s, hyv, h1⟩ := lmBind_mp h
    obtain ⟨rfl, yt₂, hyv₂⟩ := ren_cvar_lookup_ok ha.toVarWidthEq (decide_eq_true hy) hyv
    obtain ⟨⟨xa, xt⟩, u, hxv, h2⟩ := lmBind_mp h1
    obtain ⟨rfl, xt₂, hxv₂⟩ := ren_cvar_lookup_ok ha.toVarWidthEq (decide_eq_true hx) hxv
    refine lmBind_mpr hyv₂ (lmBind_mpr hxv₂ ?_)
    exact lm_same_of_track (storeAt_track i64 ya xa (8 + 8 * i) none 0 n _ _
      fun _ _ => track0_step fun h3 => by
        have h4 := alphaRenameCode_lower_ok env k hk ha h3; rw [hak] at h4; exact h4) h2
  | .sset x m o y t k, σ, τ, bound, next, c₁, c₂, hmax, ha, n, e, n', h => by
    dsimp only [maxIdCode] at hmax
    have hx := (Nat.max_lt.mp hmax).1
    obtain ⟨hy, hk⟩ := Nat.max_lt.mp (Nat.max_lt.mp hmax).2
    dsimp only [alphaRenameCode]
    rcases hak : alphaRenameCode σ τ next k with ⟨k', _⟩
    dsimp only [lowerCode] at h ⊢
    obtain ⟨ya, s, hyv, h1⟩ := lmBind_mp h
    obtain ⟨⟨xa, xt⟩, u, hxv, h2⟩ := lmBind_mp h1
    obtain ⟨rfl, xt₂, hxv₂⟩ := ren_cvar_lookup_ok ha.toVarWidthEq (decide_eq_true hx) hxv
    refine lmBind_mpr (ren_argAt_ok ha.toVarWidthEq (a := .var y) t
      (fun z hz => decide_eq_true (argUsesVar_lt_of_max (a := .var y) hy hz)) n ya s hyv)
      (lmBind_mpr hxv₂ ?_)
    exact lm_same_of_track (storeAt_track t.toTTy ya xa (8 + 8 * m + o) none 0 s _ _
      fun _ _ => track0_step fun h3 => by
        have h4 := alphaRenameCode_lower_ok env k hk ha h3; rw [hak] at h4; exact h4) h2
  | .setTag x cidx k, σ, τ, bound, next, c₁, c₂, hmax, ha, n, e, n', h => by
    dsimp only [maxIdCode] at hmax; obtain ⟨hx, hk⟩ := Nat.max_lt.mp hmax
    dsimp only [alphaRenameCode]; rcases hak : alphaRenameCode σ τ next k with ⟨k', _⟩
    dsimp only [lowerCode] at h ⊢
    obtain ⟨⟨xa, xt⟩, s, hxv, h1⟩ := lmBind_mp h
    obtain ⟨rfl, xt₂, hxv₂⟩ := ren_cvar_lookup_ok ha.toVarWidthEq (decide_eq_true hx) hxv
    exact lmBind_mpr hxv₂ (lm_same_of_track (storeAt_track i8 (imm 8 cidx) xa 7 none 0 n _ _
      fun _ _ => track0_step fun h3 => by
        have h4 := alphaRenameCode_lower_ok env k hk ha h3; rw [hak] at h4; exact h4) h1)
  | .inc x m chk k, σ, τ, bound, next, c₁, c₂, hmax, ha, n, e, n', h => by
    dsimp only [maxIdCode] at hmax; obtain ⟨hx, hk⟩ := Nat.max_lt.mp hmax
    dsimp only [alphaRenameCode]; rcases hak : alphaRenameCode σ τ next k with ⟨k', _⟩
    dsimp only [lowerCode] at h ⊢
    obtain ⟨⟨xa, xt⟩, s, hxv, h1⟩ := lmBind_mp h
    obtain ⟨rfl, hxv₂⟩ := ren_cvar_exact_ok (ha.vars_eq x hx) hxv
    exact lmBind_mpr hxv₂ (lm_same_of_track (emitInc_track xa xt m chk none 0 n _ _
      fun _ _ => track0_step fun h3 => by
        have h4 := alphaRenameCode_lower_ok env k hk ha h3; rw [hak] at h4; exact h4) h1)
  | .dec x m chk k, σ, τ, bound, next, c₁, c₂, hmax, ha, n, e, n', h => by
    dsimp only [maxIdCode] at hmax; obtain ⟨hx, hk⟩ := Nat.max_lt.mp hmax
    dsimp only [alphaRenameCode]; rcases hak : alphaRenameCode σ τ next k with ⟨k', _⟩
    dsimp only [lowerCode] at h ⊢; rw [← ha.rt_eq]
    obtain ⟨⟨xa, xt⟩, s, hxv, h1⟩ := lmBind_mp h
    obtain ⟨rfl, hxv₂⟩ := ren_cvar_exact_ok (ha.vars_eq x hx) hxv
    exact lmBind_mpr hxv₂ (lm_same_of_track (emitDec_track c₁.rt xa xt m chk none 0 n _ _
      fun _ _ => track0_step fun h3 => by
        have h4 := alphaRenameCode_lower_ok env k hk ha h3; rw [hak] at h4; exact h4) h1)
  | .del x k, σ, τ, bound, next, c₁, c₂, hmax, ha, n, e, n', h => by
    dsimp only [maxIdCode] at hmax; obtain ⟨hx, hk⟩ := Nat.max_lt.mp hmax
    dsimp only [alphaRenameCode]; rcases hak : alphaRenameCode σ τ next k with ⟨k', _⟩
    dsimp only [lowerCode] at h ⊢; rw [← ha.rt_eq]
    obtain ⟨⟨xa, xt⟩, s, hxv, h1⟩ := lmBind_mp h
    obtain ⟨rfl, xt₂, hxv₂⟩ := ren_cvar_lookup_ok ha.toVarWidthEq (decide_eq_true hx) hxv
    exact lmBind_mpr hxv₂ (lm_same_of_track
      (call0_track "lcnf_free_obj" [i64, i64] [c₁.rt, xa] none 0 n _ _
        fun _ _ => track0_step fun h3 => by
          have h4 := alphaRenameCode_lower_ok env k hk ha h3; rw [hak] at h4; exact h4) h1)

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
    dsimp only [maxIdAlts] at hmax; obtain ⟨hb_max, hr_max⟩ := Nat.max_lt.mp hmax
    dsimp only [alphaRenameAlts] at heq
    rcases hab : alphaRenameCode σ τ next b with ⟨b', next1⟩
    rcases har : alphaRenameAlts σ τ next1 rest with ⟨rest', next2⟩
    rw [hab, har] at heq; injection heq with h1 _; subst h1
    have hle1 := alphaRenameCode_next_le b σ τ next; rw [hab] at hle1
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
    have hfp_le := freshParams_next_le ps σ (next + 1)
    rcases hfp : freshParams σ (next + 1) ps with ⟨ps', σb, next1⟩
    rw [hfp] at hfp_le
    have hle12 := alphaRenameCode_next_le b σb ((j₁, next) :: τ) next1
    rcases hab : alphaRenameCode σb ((j₁, next) :: τ) next1 b with ⟨b', next2⟩
    rw [hab] at hle12
    rcases hak : alphaRenameCode σ ((j₁, next) :: τ) next2 k with ⟨k', next3⟩
    have hτ' : ∀ k₀ v₀, (((j₁, next) :: τ).lookup k₀) = some v₀ → base ≤ v₀ := by
      intro k₀ v₀ hlu; dsimp only [List.lookup] at hlu
      cases hk₀ : k₀ == j₁
      · rw [hk₀] at hlu; exact hτ k₀ v₀ hlu
      · rw [hk₀] at hlu; injection hlu with h; subst h; exact hbn
    have hne_jn : (j == next) = false :=
      beq_eq_false_iff_ne.mpr (Nat.ne_of_lt (Nat.lt_of_lt_of_le hjb hbn))
    dsimp only [countJmp] at h0 ⊢
    rw [hne_jn, ite_eq_right Bool.false_ne_true]
    have hbk0 : (((j₁, next) :: τ).lookup j).isSome = true ∨
        (countJmp j b = 0 ∧ countJmp j k = 0) := by
      dsimp only [List.lookup]
      cases hjj : j == j₁
      · rw [hjj, ite_eq_right Bool.false_ne_true] at h0
        rcases h0 with hs | hc
        · exact Or.inl hs
        · exact Or.inr ⟨add_eq_zero_left hc, add_eq_zero_right hc⟩
      · exact Or.inl rfl
    have hbn1 : base ≤ next1 := Nat.le_trans (Nat.le_trans hbn (Nat.le_succ _)) hfp_le
    have ihb := alphaRenameCode_countJmp_zero j base hjb b σb ((j₁, next) :: τ) next1
      hbn1 hτ' (hbk0.imp id And.left)
    have ihk := alphaRenameCode_countJmp_zero j base hjb k σ ((j₁, next) :: τ) next2
      (Nat.le_trans hbn1 hle12) hτ' (hbk0.imp id And.right)
    rw [hab] at ihb; rw [hak] at ihk
    dsimp only at ihb ihk; rw [ihb, ihk]
  | .jmp j₁ _, _, τ, _, _, hτ, h0 => by
    dsimp only [alphaRenameCode, countJmp, renJp] at h0 ⊢
    cases hlu : τ.lookup j₁ with
    | some v =>
      have hne : (j == v) = false :=
        beq_eq_false_iff_ne.mpr (Nat.ne_of_lt (Nat.lt_of_lt_of_le hjb (hτ j₁ v hlu)))
      dsimp only [Option.getD]; rw [ite_eq_right (Bool.eq_false_iff.mp hne)]
    | none =>
      dsimp only [Option.getD]
      by_cases hjj : (j == j₁) = true
      · rw [beq_iff_eq.mp hjj] at h0
        rcases h0 with hs | hc
        · rw [hlu] at hs; cases hs
        · rw [beq_self_eq_true, ite_eq_left rfl] at hc; cases hc
      · rw [ite_eq_right hjj]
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
    have hle1 := alphaRenameCode_next_le b σ τ next
    rcases hab : alphaRenameCode σ τ next b with ⟨b', next1⟩
    rw [hab] at hle1
    rcases har : alphaRenameAlts σ τ next1 rest with ⟨rest', next2⟩
    dsimp only [countJmpAlts] at h0 ⊢
    have ihb := alphaRenameCode_countJmp_zero j base hjb b σ τ next hbn hτ
      (h0.imp id add_eq_zero_left)
    have ihr := alphaRenameAlts_countJmp_zero j base hjb rest σ τ next1
      (Nat.le_trans hbn hle1) hτ (h0.imp id add_eq_zero_right)
    rw [hab] at ihb; rw [har] at ihr
    dsimp only at ihb ihr; rw [ihb, ihr]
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
  dsimp only [lowerCode] at hrun₁
  let ts := ps.map (·.ty.toTTy)
  obtain ⟨lbl, s, hlbl, h1⟩ := lmBind_mp hrun₁
  obtain ⟨rfl, rfl⟩ := lmFresh_eq hlbl
  obtain ⟨pvs, u, hpvs, h2⟩ := lmBind_mp h1
  rw [mapM_param_freshVar_run] at hpvs
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hpvs)
  obtain ⟨eb₁, q₁, heb₁, h3⟩ := lmBind_mp h2
  obtain ⟨ek₁, r₁, hek₁, hp⟩ := lmBind_mp h3
  obtain ⟨rfl, rfl⟩ := lmPure_eq hp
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
    rw [List.length_map, mkFreshVars_length, List.length_map]
  have hspec := freshParams_spec ps [] [] base base c_jp c_jp
    ((mkFreshVars ts (n + 1)).map vArg) hlen hps ha₀
  rw [hfp] at hspec; rcases hspec with ⟨_, htys, _, ha_b⟩
  have heb₂ := alphaRenameCode_lower_ok env b hb ha_b heb₁
  rw [hab] at heb₂
  refine ⟨hle₁, .group [(n, mkFreshVars ts (n + 1), eb₁)] ek₁, r₁, ?_, hle₁,
    fun _ _ _ _ _ _ _ _ _ _ ⟨rfl, rfl⟩ h1 => h1⟩
  dsimp only [lowerCode]
  rw [hab, htys]
  have hts' : ps'.map (·.ty.toTTy) = ts := by
    rw [← map_ty_toTTy_eq ps', htys, map_ty_toTTy_eq ps]
  refine lmBind_mpr (a := n) (n₁ := n + 1) rfl ?_
  refine lmBind_mpr (a := mkFreshVars ts (n + 1)) (n₁ := n + 1 + ts.length)
    (by rw [mapM_param_freshVar_run, hts']) ?_
  exact lmBind_mpr heb₂ (lmBind_mpr hek₁ rfl)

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
    · exact ⟨t₁, (hs.other_vars z (ne_of_beq_false hzs)).symm.trans hlu, rfl⟩
    · rw [beq_iff_eq.mp hzs] at hlu
      exact hs.src_var a t₁ hlu⟩

private theorem SubstCtx.pushVar {src dst x : Nat} {c₁ c₂ : LCtx}
    (hxs : x ≠ src) (hxd : x ≠ dst) (r : LArg) (ty : LcTy)
    (hs : SubstCtx src dst c₁ c₂) :
    SubstCtx src dst (c₁.bind x r ty) (c₂.bind x r ty) :=
  { hs with
    other_vars := fun z hz => by
      dsimp only [LCtx.bind, List.lookup]
      cases z == x
      · exact hs.other_vars z hz
      · rfl
    src_var := fun a t₁ hlu => by
      dsimp only [LCtx.bind, List.lookup] at hlu ⊢
      rw [beq_eq_false_iff_ne.mpr hxs.symm] at hlu
      rw [beq_eq_false_iff_ne.mpr hxd.symm]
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
    have hxs : p.id ≠ src := fun h => ne_of_beq_false hps.1 h.symm
    have hxd : p.id ≠ dst := fun h => ne_of_beq_false hpd.1 h.symm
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
      · rw [beq_iff_eq.mp hys]; dsimp only [Option.getD]
        rw [beq_eq_false_iff_ne.mpr hxd, beq_eq_false_iff_ne.mpr hxs]
    rw [heq]
  | .let_ .. | .jp .. | .jmp .. | .cases .. | .unreach
  | .oset .. | .uset .. | .sset .. | .setTag .. | .inc .. | .dec .. | .del .. => rfl

private theorem renVar_single_ne {src dst x : Nat} (hne : x ≠ src) :
    renVar [(src, dst)] x = x := by
  dsimp only [renVar, List.lookup]; rw [beq_eq_false_iff_ne.mpr hne]; rfl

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
    have hxs : x ≠ src := fun he => ne_of_beq_false hbs.1 he.symm
    have hxd : x ≠ dst := fun he => ne_of_beq_false hbd.1 he.symm
    dsimp only [codeReadsExactTy] at hrd
    rw [hbs.1, ite_eq_right Bool.false_ne_true] at hrd
    dsimp only [substVarCode]; rw [hbs.1, ite_eq_right Bool.false_ne_true]
    have his := subst_isSelfTail (src := src) (dst := dst) c₂.fn c₂.params.length x ty v k hxs hxd
    exact ren_selfTail_let_ok hs.toVarWidthEq hs.params_eq hs.loop_eq (fun _ _ => rfl)
      (by rw [his, ← hs.fn_eq, ← hs.params_eq])
      (fun r {_ _ _} h1 =>
        substVarCode_lower_ok env k (hs.pushVar hxs hxd r ty) hbs.2 hbd.2 hrd h1) h
  | .jp j ps b k, src, dst, c₁, c₂, hs, hbs, hbd, hrd, n, e, n', h => by
    dsimp only [codeBindsVar] at hbs hbd
    rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff] at hbs hbd
    dsimp only [codeReadsExactTy] at hrd
    rw [hbs.1.1, ite_eq_right Bool.false_ne_true, Bool.or_eq_false_iff] at hrd
    dsimp only [substVarCode]; rw [hbs.1.1, ite_eq_right Bool.false_ne_true]
    dsimp only [lowerCode] at h ⊢
    obtain ⟨lbl, s, hlbl, h1⟩ := lmBind_mp h
    obtain ⟨pvs, u, hpvs, h2⟩ := lmBind_mp h1
    obtain ⟨eb, q, heb, h3⟩ := lmBind_mp h2
    obtain ⟨ek, r, hek, hp⟩ := lmBind_mp h3
    have hs_jp := hs.pushJp (j, lbl, ps.map (·.ty))
    exact lmBind_mpr hlbl (lmBind_mpr hpvs (lmBind_mpr
      (substVarCode_lower_ok env b
        (hs_jp.pushParams ps (pvs.map vArg) hbs.1.1 hbd.1.1) hbs.1.2 hbd.1.2 hrd.1 heb)
      (lmBind_mpr (substVarCode_lower_ok env k hs_jp hbs.2 hbd.2 hrd.2 hek) hp)))
  | .jmp j as, src, dst, c₁, c₂, hs, _, _, _, n, e, n', h => by
    dsimp only [substVarCode, lowerCode] at h ⊢
    rw [← hs.jps_eq, ← hs.fn_eq, renArgs_length]
    cases hj₁ : c₁.jps.lookup j with
    | none => rw [hj₁] at h; cases h
    | some p =>
      rcases p with ⟨lbl, ts⟩; rw [hj₁] at h; dsimp only at h ⊢
      by_cases hbad : (as.length != ts.length) = true
      · rw [ite_eq_left hbad] at h; cases h
      · rw [ite_eq_right hbad] at h ⊢
        exact lm_bind_ok_left (ren_mapM_zip_tys_ok hs.toVarWidthEq as ts fun _ _ => rfl) h
  | .cases x alts, src, dst, c₁, c₂, hs, hbs, hbd, hrd, n, e, n', h => by
    dsimp only [codeBindsVar] at hbs hbd
    dsimp only [codeReadsExactTy] at hrd; rw [Bool.or_eq_false_iff] at hrd
    have hxs : x ≠ src := fun he => ne_of_beq_false hrd.1 he.symm
    dsimp only [substVarCode, lowerCode] at h ⊢
    rw [renVar_single_ne hxs]
    have hmid : (lowerCases c₁ x (lowerAlts env c₂ (substVarAlts src dst alts))).run n =
        .ok (e, n') :=
      lm_same_of_track (lowerCases_track c₁ x
        (substVarAlts_lower_ok env alts hs hbs hbd hrd.2 n)) h
    rw [lowerCases_eq] at hmid ⊢
    have hcv : c₁.var x = c₂.var x := by dsimp only [LCtx.var]; rw [hs.fn_eq, hs.other_vars x hxs]
    rw [← hcv]; exact hmid
  | .ret a, _, _, c₁, c₂, hs, _, _, _, _, _, _, h => by
    dsimp only [substVarCode, lowerCode] at h ⊢
    rw [← hs.ret_eq]
    exact lm_bind_ok_left (ren_argAt_ok hs.toVarWidthEq c₁.retTy fun _ _ => rfl) h
  | .unreach, _, _, _, _, hs, _, _, _, _, _, _, h => by
    dsimp only [substVarCode, lowerCode] at h ⊢; rw [← hs.rt_eq]; exact h
  | .oset x i y k, src, dst, c₁, c₂, hs, hbs, hbd, hrd, n, e, n', h => by
    dsimp only [substVarCode, lowerCode] at h ⊢
    obtain ⟨⟨xa, xt⟩, s, hxv, h1⟩ := lmBind_mp h
    obtain ⟨rfl, xt₂, hxv₂⟩ := ren_cvar_lookup_ok hs.toVarWidthEq rfl hxv
    obtain ⟨ya, u, hyv, h2⟩ := lmBind_mp h1
    exact lmBind_mpr hxv₂
      (lmBind_mpr (ren_argAt_ok hs.toVarWidthEq .tobject (fun _ _ => rfl) n ya u hyv)
      (lm_same_of_track (storeAt_track i64 ya xa (8 + 8 * i) none 0 u _ _
        fun _ _ => track0_step fun h3 => substVarCode_lower_ok env k hs hbs hbd hrd h3) h2))
  | .uset x i y k, src, dst, c₁, c₂, hs, hbs, hbd, hrd, n, e, n', h => by
    dsimp only [substVarCode, lowerCode] at h ⊢
    obtain ⟨⟨ya, yt⟩, s, hyv, h1⟩ := lmBind_mp h
    obtain ⟨rfl, yt₂, hyv₂⟩ := ren_cvar_lookup_ok hs.toVarWidthEq rfl hyv
    obtain ⟨⟨xa, xt⟩, u, hxv, h2⟩ := lmBind_mp h1
    obtain ⟨rfl, xt₂, hxv₂⟩ := ren_cvar_lookup_ok hs.toVarWidthEq rfl hxv
    exact lmBind_mpr hyv₂ (lmBind_mpr hxv₂
      (lm_same_of_track (storeAt_track i64 ya xa (8 + 8 * i) none 0 n _ _
        fun _ _ => track0_step fun h3 => substVarCode_lower_ok env k hs hbs hbd hrd h3) h2))
  | .sset x m o y t k, src, dst, c₁, c₂, hs, hbs, hbd, hrd, n, e, n', h => by
    dsimp only [substVarCode, lowerCode] at h ⊢
    obtain ⟨ya, s, hyv, h1⟩ := lmBind_mp h
    obtain ⟨⟨xa, xt⟩, u, hxv, h2⟩ := lmBind_mp h1
    obtain ⟨rfl, xt₂, hxv₂⟩ := ren_cvar_lookup_ok hs.toVarWidthEq rfl hxv
    exact lmBind_mpr (ren_argAt_ok hs.toVarWidthEq (a := .var y) t (fun _ _ => rfl) n ya s hyv)
      (lmBind_mpr hxv₂
        (lm_same_of_track (storeAt_track t.toTTy ya xa (8 + 8 * m + o) none 0 s _ _
          fun _ _ => track0_step fun h3 => substVarCode_lower_ok env k hs hbs hbd hrd h3) h2))
  | .setTag x cidx k, src, dst, c₁, c₂, hs, hbs, hbd, hrd, n, e, n', h => by
    dsimp only [substVarCode, lowerCode] at h ⊢
    obtain ⟨⟨xa, xt⟩, s, hxv, h1⟩ := lmBind_mp h
    obtain ⟨rfl, xt₂, hxv₂⟩ := ren_cvar_lookup_ok hs.toVarWidthEq rfl hxv
    exact lmBind_mpr hxv₂ (lm_same_of_track (storeAt_track i8 (imm 8 cidx) xa 7 none 0 n _ _
      fun _ _ => track0_step fun h3 => substVarCode_lower_ok env k hs hbs hbd hrd h3) h1)
  | .inc x m chk k, src, dst, c₁, c₂, hs, hbs, hbd, hrd, n, e, n', h => by
    dsimp only [codeReadsExactTy] at hrd; rw [Bool.or_eq_false_iff] at hrd
    have hxs : x ≠ src := fun he => ne_of_beq_false hrd.1 he.symm
    have hcv : c₁.var x = c₂.var x := by dsimp only [LCtx.var]; rw [hs.fn_eq, hs.other_vars x hxs]
    dsimp only [substVarCode, lowerCode] at h ⊢; rw [renVar_single_ne hxs, ← hcv]
    obtain ⟨⟨xa, xt⟩, s, hxv, h1⟩ := lmBind_mp h
    exact lmBind_mpr hxv (lm_same_of_track (emitInc_track xa xt m chk none 0 s _ _
      fun _ _ => track0_step fun h3 => substVarCode_lower_ok env k hs hbs hbd hrd.2 h3) h1)
  | .dec x m chk k, src, dst, c₁, c₂, hs, hbs, hbd, hrd, n, e, n', h => by
    dsimp only [codeReadsExactTy] at hrd; rw [Bool.or_eq_false_iff] at hrd
    have hxs : x ≠ src := fun he => ne_of_beq_false hrd.1 he.symm
    have hcv : c₁.var x = c₂.var x := by dsimp only [LCtx.var]; rw [hs.fn_eq, hs.other_vars x hxs]
    dsimp only [substVarCode, lowerCode] at h ⊢; rw [renVar_single_ne hxs, ← hs.rt_eq, ← hcv]
    obtain ⟨⟨xa, xt⟩, s, hxv, h1⟩ := lmBind_mp h
    exact lmBind_mpr hxv (lm_same_of_track (emitDec_track c₁.rt xa xt m chk none 0 s _ _
      fun _ _ => track0_step fun h3 => substVarCode_lower_ok env k hs hbs hbd hrd.2 h3) h1)
  | .del x k, src, dst, c₁, c₂, hs, hbs, hbd, hrd, n, e, n', h => by
    dsimp only [substVarCode, lowerCode] at h ⊢; rw [← hs.rt_eq]
    obtain ⟨⟨xa, xt⟩, s, hxv, h1⟩ := lmBind_mp h
    obtain ⟨rfl, xt₂, hxv₂⟩ := ren_cvar_lookup_ok hs.toVarWidthEq rfl hxv
    exact lmBind_mpr hxv₂ (lm_same_of_track
      (call0_track "lcnf_free_obj" [i64, i64] [c₁.rt, xa] none 0 n _ _
        fun _ _ => track0_step fun h3 => substVarCode_lower_ok env k hs hbs hbd hrd h3) h1)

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
  · rw [ite_eq_left huse]
    have hnu : codeUsesVar p'.id body = false := by
      cases hb : codeUsesVar p'.id body
      · rfl
      · rw [hb] at huse; cases huse
    rw [← lowerCode_bind_unused env c p'.id ra p'.ty body hnu]; exact hbody
  · rw [ite_eq_right huse]
    cases a with
    | erased =>
      dsimp only [argAt] at ha
      obtain ⟨rfl, _⟩ := lmPure_eq ha
      exact hbody
    | var y =>
      dsimp only [argAt] at ha
      obtain ⟨⟨ya, yt⟩, _, hyv, h1⟩ := lmBind_mp ha
      obtain ⟨_, hlu⟩ := cvar_run_eq c y n hyv
      dsimp only at h1 ⊢
      by_cases hw : (yt.width == p'.ty.width) = true
      · rw [ite_eq_left hw] at h1
        obtain ⟨rfl, _⟩ := lmPure_eq h1
        by_cases hcond : (!(p'.id == y) && !codeBindsVar p'.id body && !codeBindsVar y body &&
            !codeReadsExactTy p'.id body) = true
        · rw [ite_eq_left hcond]
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
          rcases hcond with ⟨⟨⟨hne_b, hbp⟩, hby⟩, hrp⟩
          have hs : SubstCtx p'.id y (c.bind p'.id ya p'.ty) c :=
            { hne := ne_of_beq_false hne_b
              fn_eq := rfl, rt_eq := rfl, ret_eq := rfl
              params_eq := rfl, loop_eq := rfl, jps_eq := rfl
              other_vars := fun z hz => by
                dsimp only [LCtx.bind, List.lookup]; rw [beq_eq_false_iff_ne.mpr hz]
              src_var := fun a₀ t₁ hlu₀ => by
                dsimp only [LCtx.bind, List.lookup] at hlu₀
                rw [beq_self_eq_true] at hlu₀
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hlu₀)
                exact ⟨yt, hlu, beq_iff_eq.mp hw⟩ }
          exact substVarCode_lower_ok env body hs hbp hby hrp hbody
        · rw [ite_eq_right hcond]
          dsimp only [lowerCode, selfTailJump?, lowerVal]
          exact lmBind_mpr (a := (ya, yt)) (by dsimp only [LCtx.var]; rw [hlu]; rfl) hbody
      · rw [ite_eq_right hw] at h1; cases h1

private theorem mapM_zip_argAt_bind_unused (c : LCtx) (x : Nat) (r : LArg) (ty : LcTy) :
    ∀ (as₀ : List LcArg) (ts₀ : List LcTy), maxIdArgs as₀ < x →
      ((as₀.zip ts₀).mapM fun (a₀, t₀) => argAt (c.bind x r ty) a₀ t₀) =
      ((as₀.zip ts₀).mapM fun (a₀, t₀) => argAt c a₀ t₀)
  | [], _, _ | _ :: _, [], _ => rfl
  | a₀ :: as₀, t₀ :: ts₀, hlt => by
    dsimp only [maxIdArgs] at hlt; obtain ⟨ha_lt, has_lt⟩ := Nat.max_lt.mp hlt
    simp only [List.zip_cons_cons, List.mapM_cons]
    have ha₀_eq : argAt (c.bind x r ty) a₀ t₀ = argAt c a₀ t₀ := by
      cases a₀ with
      | erased => rfl
      | var z =>
        dsimp only [maxIdArg] at ha_lt
        dsimp only [argAt, LCtx.var, LCtx.bind, List.lookup]
        rw [beq_eq_false_iff_ne.mpr (Nat.ne_of_lt ha_lt)]
    rw [ha₀_eq, mapM_zip_argAt_bind_unused c x r ty as₀ ts₀ has_lt]

private theorem bindParams_lower_ok (env : LEnv) (body : LcCode) :
    ∀ (ps' : List LcParam) (as : List LcArg) (c : LCtx) {n : Nat} {rs : List LArg},
      (∀ p' ∈ ps', maxIdArgs as < p'.id) →
      ((as.zip (ps'.map LcParam.ty)).mapM fun (a, t) => argAt c a t).run n = .ok (rs, n) →
      ∀ {e : LExpr} {n' : Nat},
        (lowerCode env (c.bindAll ps' rs) body).run n = .ok (e, n') →
        (lowerCode env c (bindParams ps' as body)).run n = .ok (e, n')
  | [], _, _, _, _, _, ha, _, _, hb => by
    simp only [List.map_nil, List.zip_nil_right, List.mapM_nil] at ha
    obtain ⟨rfl, _⟩ := lmPure_eq ha; exact hb
  | _ :: _, [], _, _, _, _, ha, _, _, hb => by
    simp only [List.zip_nil_left, List.mapM_nil] at ha
    obtain ⟨rfl, _⟩ := lmPure_eq ha; exact hb
  | p' :: ps', a :: as, c, n, _, hfresh, ha, e, n', hb => by
    simp only [List.map_cons, List.zip_cons_cons, List.mapM_cons] at ha
    obtain ⟨r, u, hr, h1⟩ := lmBind_mp ha
    obtain ⟨rfl, _⟩ := argAt_run_eq c a p'.ty n hr
    obtain ⟨tl, w, htl, hp⟩ := lmBind_mp h1
    obtain ⟨rfl, _, _⟩ := mapM_zip_argAt_run_eq c as (ps'.map LcParam.ty) htl
    obtain ⟨rfl, _⟩ := lmPure_eq hp
    dsimp only [LCtx.bindAll, List.zip_cons_cons, List.foldl_cons] at hb
    have hp'_gt : maxIdArgs as < p'.id :=
      (Nat.max_lt.mp (hfresh p' (List.mem_cons_self ..))).2
    have htl_bind : ((as.zip (ps'.map LcParam.ty)).mapM
        fun (a₀, t₀) => argAt (c.bind p'.id r p'.ty) a₀ t₀).run n = .ok (tl, n) := by
      rw [mapM_zip_argAt_bind_unused c p'.id r p'.ty as (ps'.map LcParam.ty) hp'_gt]; exact htl
    have hrec := bindParams_lower_ok env body ps' as (c.bind p'.id r p'.ty)
      (fun q hq => (Nat.max_lt.mp (hfresh q (List.mem_cons_of_mem _ hq))).2) htl_bind hb
    exact bindOneArg_lower_ok env c p' a (bindParams ps' as body) hr hrec

private theorem argAt_wf {c : LCtx} {n : Nat} (hwf : LCtxWf c n) (a : LcArg) (t : LcTy)
    {r : LArg} (h : (argAt c a t).run n = .ok (r, n)) : argIdsBelow r n := by
  cases a with
  | erased =>
    dsimp only [argAt] at h; obtain ⟨rfl, _⟩ := lmPure_eq h; trivial
  | var x =>
    dsimp only [argAt] at h
    obtain ⟨⟨xa, xt⟩, _, hxv, h1⟩ := lmBind_mp h
    obtain ⟨_, hlu⟩ := cvar_run_eq c x n hxv; dsimp only at h1
    by_cases hw : (xt.width == t.width) = true
    · rw [ite_eq_left hw] at h1; obtain ⟨rfl, _⟩ := lmPure_eq h1; exact hwf.2.1 x xa xt hlu
    · rw [ite_eq_right hw] at h1; cases h1

private theorem mapM_zip_argAt_wf {c : LCtx} {n : Nat} (hwf : LCtxWf c n) :
    ∀ (as : List LcArg) (ts : List LcTy) {rs : List LArg},
      ((as.zip ts).mapM fun (a, t) => argAt c a t).run n = .ok (rs, n) →
      ∀ r ∈ rs, argIdsBelow r n
  | [], _, _, h, _, hr | _ :: _, [], _, h, _, hr => by
    simp only [List.zip_nil_left, List.zip_nil_right, List.mapM_nil] at h
    obtain ⟨rfl, _⟩ := lmPure_eq h; cases hr
  | a :: as, t :: ts, _, h, r₀, hr₀ => by
    simp only [List.zip_cons_cons, List.mapM_cons] at h
    obtain ⟨r, u, hr, h1⟩ := lmBind_mp h
    obtain ⟨rfl, _⟩ := argAt_run_eq c a t n hr
    obtain ⟨tl, w, htl, hp⟩ := lmBind_mp h1
    obtain ⟨rfl, _, _⟩ := mapM_zip_argAt_run_eq c as ts htl
    obtain ⟨rfl, _⟩ := lmPure_eq hp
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
      dsimp only [List.map, evalArgs] at hev
      cases h1 : LArg.eval ρ₁ (.bits w) r₂ with
      | none => rw [h1] at hev; cases hev
      | some x' =>
        cases h2 : evalArgs ρ₁ (ws.map Ty.bits) r₂s with
        | none => rw [h1, h2] at hev; cases hev
        | some xs' =>
          rw [h1, h2] at hev
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hev); exact ⟨rfl, rfl⟩
    have ih := evalArgs_fresh_argsSim (J₁ := J₁) ws (m + 1) (ρ_acc.set m (.bits w) x) r₂s xs
      (fun r hr => hwf_rs r (List.mem_cons_of_mem _ hr)) hev_tl
    have hlen_eq : m + 1 + ws.length = m + (w :: ws).length := by
      rw [List.length_cons, Nat.add_assoc, Nat.add_comm 1 ws.length]
    rw [hlen_eq] at ih
    refine ⟨⟨Nat.lt_of_lt_of_le (Nat.lt_succ_self m) (hlen_eq ▸ Nat.le_add_right _ _),
      hwf_rs r₂ (List.mem_cons_self ..), ?_, ?_⟩, ih⟩
    · cases r₂ with
      | var _ t' =>
        dsimp only [LArg.eval] at hev₁
        by_cases ht : t' = .bits w
        · subst ht; rfl
        · rw [ite_eq_right ht] at hev₁; cases hev₁
      | imm t' _ =>
        dsimp only [LArg.eval] at hev₁
        by_cases ht : t' = .bits w
        · subst ht; rfl
        · rw [dite_eq_right ht] at hev₁; cases hev₁
    · rintro _ _ _ _ ⟨rfl, _, rfl, _⟩ τ
      dsimp only [List.map, mkFreshVars, VEnv.bind, vArg]
      rw [larg_eval_bind_below (a := .var m (.bits w)) (n := m + 1) (Nat.lt_succ_self m) xs
        (fun b hb => (mkFreshVars_id_bounds (ws.map Ty.bits) (m + 1) b hb).1)]
      rw [larg_eval_vArg_set]
      cases r₂ with
      | var id t' =>
        dsimp only [LArg.eval] at hev₁ ⊢
        by_cases ht : t' = .bits w
        · subst ht; rw [ite_eq_left rfl] at hev₁
          by_cases hτ : Ty.bits w = τ
          · subst hτ; rw [dite_eq_left rfl, ite_eq_left rfl]; exact hev₁
          · rw [dite_eq_right hτ, ite_eq_right hτ]
        · rw [ite_eq_right ht] at hev₁; cases hev₁
      | imm t' val =>
        dsimp only [LArg.eval] at hev₁ ⊢
        by_cases ht : t' = .bits w
        · subst ht; rw [dite_eq_left rfl] at hev₁
          injection hev₁ with hv; subst hv
          by_cases hτ : Ty.bits w = τ
          · subst hτ; rw [dite_eq_left rfl]
          · rw [dite_eq_right hτ]
        · rw [dite_eq_right ht] at hev₁; cases hev₁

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
  have hn_nb : n ≤ nb := Nat.le_trans (Nat.le_succ n) (Nat.le_add_right _ _)
  let P_st : EnvPred := fun ρ_a J_a ρ_b J_b => ρ_a = ρ_b ∧ ∀ l, l ≠ n → J_a l = J_b l
  have harg_st : ∀ {a}, argIdsBelow a nb → ArgSim P_st nb nb a a :=
    fun ha => ⟨ha, ha, rfl, fun _ _ _ _ hp _ => hp.1 ▸ rfl⟩
  have hlbl_st : ∀ {us l}, l < n → LblSim P_st nb nb us l l :=
    fun {us l} hl =>
      have hlnb := Nat.lt_of_lt_of_le hl hn_nb
      ⟨hlnb, hlnb, fun _ J_a _ J_b hp k₁ hget =>
        ⟨k₁, by dsimp only [JEnv.get] at hget ⊢; rw [← hp.2 l (Nat.ne_of_lt hl)]; exact hget,
         fun _ _ h => h⟩⟩
  have hc_st : LCtxSim false P_st nb nb c c :=
    { fn_eq := rfl, ret_eq := rfl, params_eq := rfl
      rt_sim := harg_st (argIdsBelow_mono hn_nb hwf.1)
      vars_sim := fun x a t h => ⟨a, h, harg_st (argIdsBelow_mono hn_nb (hwf.2.1 x a t h))⟩
      jps_sim := fun j₀ l us h => ⟨l, h, hlbl_st (hwf.2.2.1 j₀ l us h)⟩
      loop_sim := by
        cases hl : c.loop?
        · trivial
        · dsimp only [LoopSim]; exact hlbl_st (hwf.2.2.2 _ hl) }
  have hpvs_sim : ArgsSim P_st nb nb ((mkFreshVars ts (n + 1)).map vArg)
      ((mkFreshVars ts (n + 1)).map vArg) := by
    have hmem : ∀ v ∈ mkFreshVars ts (n + 1), argIdsBelow (vArg v) nb :=
      fun v hv => (mkFreshVars_id_bounds ts (n + 1) v hv).2
    generalize mkFreshVars ts (n + 1) = vs at hmem
    induction vs with
    | nil => trivial
    | cons v vs ih =>
      exact ⟨harg_st (hmem v (List.mem_cons_self ..)),
        ih (fun w hw => hmem w (List.mem_cons_of_mem _ hw))⟩
  obtain ⟨_, eb₂, _, heb₂, _, hsim⟩ :=
    (CodeSim.refl env b').2 (hc_st.bindAll ps' hpvs_sim) (fun hd => by cases hd) heb₁
  rw [heb₁] at heb₂; obtain ⟨rfl, _⟩ := Prod.mk.inj (Except.ok.inj heb₂)
  exact hsim Γ Q X ρ (J.set n ts K) ρ J m' (fun h => by cases h)
    ⟨rfl, fun l hne => by dsimp only [JEnv.set]; rw [ite_eq_right hne]⟩ hwp

private theorem mapM_zip_argAt_jps_cons (c : LCtx) (entry : Nat × Nat × List LcTy) :
    ∀ (as₀ : List LcArg) (tys₀ : List LcTy),
      ((as₀.zip tys₀).mapM fun (a, t) => argAt { c with jps := entry :: c.jps } a t) =
      ((as₀.zip tys₀).mapM fun (a, t) => argAt c a t)
  | [], _ | _ :: _, [] => rfl
  | a₀ :: as₀, t₀ :: tys₀ => by
    simp only [List.zip_cons_cons, List.mapM_cons]
    have ha₀ : argAt { c with jps := entry :: c.jps } a₀ t₀ = argAt c a₀ t₀ := by cases a₀ <;> rfl
    rw [ha₀, mapM_zip_argAt_jps_cons c entry as₀ tys₀]

/-- Eliminating `.jp j ps' b' (.jmp j as)` directly into `bindParams ps' as b'` is sound. -/
theorem JpSim.elim_immediate_jp (env : LEnv) (j : Nat) (ps' : List LcParam)
    (b' : LcCode) (as : List LcArg)
    (h0 : countJmp j b' = 0)
    (hfresh : ∀ p' ∈ ps', maxIdArgs as < p'.id) :
    JpSim env (.jp j ps' b' (.jmp j as)) (bindParams ps' as b') :=
  JpSim.of_single fun c n hwf n₁' e₁ hrun₁ => by
    obtain ⟨hle₁, _⟩ := lowerCode_bindersGe env (.jp j ps' b' (.jmp j as)) c n hrun₁
    dsimp only [lowerCode] at hrun₁
    let ws := ps'.map (fun p => p.ty.width)
    let ts := ws.map Ty.bits
    have hts_eq : ps'.map (fun p => p.ty.toTTy) = ts := by
      dsimp only [ts, ws]; rw [List.map_map]; rfl
    obtain ⟨lbl, s, hlbl, h1⟩ := lmBind_mp hrun₁
    obtain ⟨rfl, rfl⟩ := lmFresh_eq hlbl
    obtain ⟨pvs, u, hpvs, h2⟩ := lmBind_mp h1
    rw [mapM_param_freshVar_run, hts_eq] at hpvs
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hpvs)
    obtain ⟨eb₁, q₁, heb₁, h3⟩ := lmBind_mp h2
    obtain ⟨ek₁, r₁, hek₁, hp⟩ := lmBind_mp h3
    obtain ⟨rfl, rfl⟩ := lmPure_eq hp
    rw [bindAll_jps_cons, lowerCode_jp_unused env _ j n (ps'.map LcParam.ty) b' h0] at heb₁
    dsimp only [lowerCode, List.lookup] at hek₁
    have hmap_ty : ps'.map (fun p : LcParam => p.ty) = ps'.map LcParam.ty := rfl
    rw [beq_self_eq_true, hmap_ty] at hek₁
    dsimp only at hek₁
    by_cases hlen_bad : (as.length != (ps'.map LcParam.ty).length) = true
    · rw [ite_eq_left hlen_bad] at hek₁; cases hek₁
    · rw [ite_eq_right hlen_bad] at hek₁
      obtain ⟨r₂s, s_jmp, hr₂s, hp_jmp⟩ := lmBind_mp hek₁
      rw [mapM_zip_argAt_jps_cons] at hr₂s
      obtain ⟨rfl, hr₂s_len, hr₂s_all⟩ := mapM_zip_argAt_run_eq c as (ps'.map LcParam.ty) hr₂s
      obtain ⟨rfl, rfl⟩ := lmPure_eq hp_jmp
      have has_len : as.length = ps'.length := by
        have hb := Bool.eq_false_iff.mpr hlen_bad
        rw [bne_eq_false_iff_eq, List.length_map] at hb; exact hb
      have hr₂s_plen : r₂s.length = ps'.length := by
        rw [hr₂s_len, List.length_zip, List.length_map, has_len, Nat.min_self]
      have hts_len : ts.length = ps'.length := by rw [List.length_map, List.length_map]
      have hpvs_plen : ((mkFreshVars ts (n + 1)).map vArg).length = ps'.length := by
        rw [List.length_map, mkFreshVars_length, hts_len]
      have hc_same : LCtxSameTypes c c :=
        ⟨rfl, rfl, rfl, rfl, fun _ a _ h => ⟨a, h⟩, fun _ l _ h => ⟨l, h⟩⟩
      obtain ⟨eb₂, q₂, heb₂⟩ := lowerCode_sameTypes_ok env b'
        (hc_same.bindAll ps' hpvs_plen hr₂s_plen) heb₁ n
      have hrun₂ := bindParams_lower_ok env b' ps' as c hfresh (hr₂s_all n) heb₂
      obtain ⟨hle₂, _⟩ := lowerCode_bindersGe env (bindParams ps' as b') c n hrun₂
      refine ⟨hle₁, eb₂, q₂, hrun₂, hle₂, fun Γ _ Q X ρ₁ J₁ _ _ m _ ⟨rfl, rfl⟩ hwpG => ?_⟩
      have hts_map : (ps'.map LcParam.ty).map LcTy.toTTy = ts := by
        rw [map_ty_toTTy_eq, hts_eq]
      rw [hts_map] at hwpG
      dsimp only [LExpr.wp, LExpr.closed, lBlockIds, lBlockSig, List.map, JEnv.bind] at hwpG
      rw [mkFreshVars_map_ty ts (n + 1)] at hwpG
      let K₁ : Cont ts := fun xs m' =>
        LExpr.wp Γ Q X eb₁ (ρ₁.bind (mkFreshVars ts (n + 1)) ts xs) J₁ m'
      have hcl₁ : ∀ xs m',
          LExpr.wp Γ Q X eb₁ (ρ₁.bind (mkFreshVars ts (n + 1)) ts xs)
            (J₁.set n ts K₁) m' → K₁ xs m' :=
        fun _ m' hw => strip_jenv_wp env c ps' b' hts_len hwf heb₁ K₁ m' hw
      obtain ⟨K', xs, hget, hev, hk⟩ := hwpG (K₁, ()) ⟨hcl₁, trivial⟩
      rw [jenv_get_set_self] at hget; injection hget with hkeq; subst hkeq
      let nb := n + 1 + ts.length
      have hn_nb : n ≤ nb := Nat.le_trans (Nat.le_succ n) (Nat.le_add_right _ _)
      let P₀ : EnvPred := fun ρ_a J_a ρ_b J_b =>
        ρ_a = ρ₁.bind (mkFreshVars ts (n + 1)) ts xs ∧ J_a = J₁ ∧ ρ_b = ρ₁ ∧ J_b = J₁
      have harg₀ : ∀ {a}, argIdsBelow a n → ArgSim P₀ nb n a a :=
        fun ha => ⟨argIdsBelow_mono hn_nb ha, ha, rfl, fun _ _ _ _ hp τ => by
          rcases hp with ⟨rfl, _, rfl, _⟩
          exact (larg_eval_bind_below ha xs fun b hb =>
            Nat.le_trans (Nat.le_succ n) (mkFreshVars_id_bounds ts (n + 1) b hb).1).symm⟩
      have hlbl₀ : ∀ {us l}, l < n → LblSim P₀ nb n us l l :=
        fun hl => ⟨Nat.lt_of_lt_of_le hl hn_nb, hl, fun _ _ _ _ hp k₀ hg => by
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
        have hnb : n + 1 + ws.length = nb := congrArg (n + 1 + ·) (List.length_map ..).symm
        rw [hnb] at h; exact h
      obtain ⟨_, eb₂', _, heb₂', _, hwp_sim⟩ :=
        (CodeSim.refl env b').2 (hc₀.bindAll ps' hargs_sim) (fun hd => by cases hd) heb₁
      rw [heb₂] at heb₂'; obtain ⟨rfl, _⟩ := Prod.mk.inj (Except.ok.inj heb₂')
      exact hwp_sim Γ Q X (ρ₁.bind (mkFreshVars ts (n + 1)) ts xs) J₁ ρ₁ J₁ m
        (fun h => by cases h) ⟨rfl, rfl, rfl, rfl⟩ hk

end LeanQbe.T.LeanLCNF.Passes.Control
