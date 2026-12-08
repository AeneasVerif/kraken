module

public import LeanQbe.T.LeanLCNF.Passes.Control.LowerSim

/-!
# Relational `Lower1.lean` ↔ `LExprSem` Simulation Kit for LCNF Control Passes

Lifts `LowerSim` across `LCtx` (`LCtxSim`, `LCtxWf`), `lowerVal` (`lowerVal_sim`), `lowerCases`
(`dispatchAlts_sim`, `lowerCases_sim`), all `lowerCode` step constructors, and `finishFn`
(`finishFn_wp_of_lExpr`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.LeanLCNF.Passes.Control

open LeanQbe.T
open LeanQbe.T.Frontend.C0
  (LExpr LVar LArg LOp LFlatCtx TFlatFn VEnv JEnv evalArgs lBlockIds lBlockSig)
open LeanQbe.T.LeanLCNF

/-! ### `Lower1.lean` Context, Value, and Code Step Simulations -/

@[expose] def EnvPred.pushVar1 (P : EnvPred) (n₁ : Nat) (t : Ty) : EnvPred :=
  fun ρ₁' J₁ ρ₂ J₂ => ∃ (ρ₁ : VEnv) (v : Val t), P ρ₁ J₁ ρ₂ J₂ ∧ ρ₁' = ρ₁.set n₁ t v
@[expose] def EnvPred.pushLbl1 (P : EnvPred) (n₁ : Nat) (ts : List Ty) : EnvPred :=
  fun ρ₁ J₁' ρ₂ J₂ => ∃ (J₁ : JEnv) (K : Cont ts), P ρ₁ J₁ ρ₂ J₂ ∧ J₁' = J₁.set n₁ ts K
theorem ArgSim.pushVar1_old {P : EnvPred} {n₁ n₂ : Nat} {t : Ty} {a₁ a₂ : LArg}
    (h : ArgSim P n₁ n₂ a₁ a₂) : ArgSim (P.pushVar1 n₁ t) (n₁ + 1) n₂ a₁ a₂ := by
  refine ⟨argIdsBelow_mono (Nat.le_succ _) h.1, h.2.1, h.2.2.1, ?_⟩
  rintro _ J₁ ρ₂ J₂ ⟨ρ₁, _, hp, rfl⟩ τ
  rw [larg_eval_set_below h.1 (Nat.le_refl _)]; exact h.2.2.2 ρ₁ J₁ ρ₂ J₂ hp τ
theorem LblSim.pushVar1_old {P : EnvPred} {n₁ n₂ : Nat} {t : Ty} {ts : List Ty} {l₁ l₂ : Nat}
    (h : LblSim P n₁ n₂ ts l₁ l₂) : LblSim (P.pushVar1 n₁ t) (n₁ + 1) n₂ ts l₁ l₂ := by
  refine ⟨Nat.lt_succ_of_lt h.1, h.2.1, ?_⟩
  rintro _ J₁ ρ₂ J₂ ⟨ρ₁, _, hp, _⟩; exact h.2.2 ρ₁ J₁ ρ₂ J₂ hp
theorem ArgSim.pushLbl1_old {P : EnvPred} {n₁ n₂ : Nat} {ts : List Ty} {a₁ a₂ : LArg}
    (h : ArgSim P n₁ n₂ a₁ a₂) : ArgSim (P.pushLbl1 n₁ ts) (n₁ + 1) n₂ a₁ a₂ := by
  refine ⟨argIdsBelow_mono (Nat.le_succ _) h.1, h.2.1, h.2.2.1, ?_⟩
  rintro ρ₁ _ ρ₂ J₂ ⟨J₁, _, hp, _⟩; exact h.2.2.2 ρ₁ J₁ ρ₂ J₂ hp
theorem LblSim.pushLbl1_old {P : EnvPred} {n₁ n₂ : Nat} {us ts : List Ty} {l₁ l₂ : Nat}
    (h : LblSim P n₁ n₂ ts l₁ l₂) : LblSim (P.pushLbl1 n₁ us) (n₁ + 1) n₂ ts l₁ l₂ := by
  refine ⟨Nat.lt_succ_of_lt h.1, h.2.1, ?_⟩
  rintro ρ₁ _ ρ₂ J₂ ⟨J₁, _, hp, rfl⟩ k₁ hget
  rw [jenv_get_set_ne J₁ (Nat.ne_of_lt h.1)] at hget; exact h.2.2 ρ₁ J₁ ρ₂ J₂ hp k₁ hget

@[expose] def LoopSim (dropLoop : Bool) (P : EnvPred) (n₁ n₂ : Nat) (ts : List Ty) :
    Option Nat → Option Nat → Prop
  | none, none => True
  | some l₁, some l₂ => LblSim P n₁ n₂ ts l₁ l₂
  | some _, none => dropLoop = true
  | none, some _ => False

structure LCtxSim (dropLoop : Bool) (P : EnvPred) (n₁ n₂ : Nat) (c₁ c₂ : LCtx) : Prop where
  fn_eq : c₁.fn = c₂.fn
  ret_eq : c₁.retTy = c₂.retTy
  params_eq : c₁.params = c₂.params
  rt_sim : ArgSim P n₁ n₂ c₁.rt c₂.rt
  vars_sim : ∀ x a₁ t, c₁.vars.lookup x = some (a₁, t) →
    ∃ a₂, c₂.vars.lookup x = some (a₂, t) ∧ ArgSim P n₁ n₂ a₁ a₂
  jps_sim : ∀ j l₁ ts, c₁.jps.lookup j = some (l₁, ts) →
    ∃ l₂, c₂.jps.lookup j = some (l₂, ts) ∧ LblSim P n₁ n₂ (ts.map LcTy.toTTy) l₁ l₂
  loop_sim : LoopSim dropLoop P n₁ n₂ (c₁.params.map LcTy.toTTy) c₁.loop? c₂.loop?

theorem LCtxSim.lift {d : Bool} {P P' : EnvPred} {n₁ m₁ n₂ m₂ : Nat} {c₁ c₂ : LCtx}
    (hA : ∀ {a₁ a₂}, ArgSim P n₁ n₂ a₁ a₂ → ArgSim P' m₁ m₂ a₁ a₂)
    (hL : ∀ {ts l₁ l₂}, LblSim P n₁ n₂ ts l₁ l₂ → LblSim P' m₁ m₂ ts l₁ l₂)
    (hc : LCtxSim d P n₁ n₂ c₁ c₂) : LCtxSim d P' m₁ m₂ c₁ c₂ :=
  { fn_eq := hc.fn_eq, ret_eq := hc.ret_eq, params_eq := hc.params_eq, rt_sim := hA hc.rt_sim
    vars_sim := fun x a₁ t h => by
      obtain ⟨a₂, h₂, ha⟩ := hc.vars_sim x a₁ t h; exact ⟨a₂, h₂, hA ha⟩
    jps_sim := fun j l₁ ts h => by
      obtain ⟨l₂, h₂, hl⟩ := hc.jps_sim j l₁ ts h; exact ⟨l₂, h₂, hL hl⟩
    loop_sim := by
      have hl := hc.loop_sim
      cases h1 : c₁.loop? <;> cases h2 : c₂.loop? <;> simp only [h1, h2, LoopSim] at hl ⊢ <;>
        first | exact hl | exact hL hl }

theorem LCtxSim.bind {d : Bool} {P : EnvPred} {n₁ n₂ : Nat} {c₁ c₂ : LCtx}
    (x : Nat) (ty : LcTy) {r₁ r₂ : LArg} (hr : ArgSim P n₁ n₂ r₁ r₂)
    (hc : LCtxSim d P n₁ n₂ c₁ c₂) : LCtxSim d P n₁ n₂ (c₁.bind x r₁ ty) (c₂.bind x r₂ ty) :=
  { hc with
    vars_sim := fun y a₁ t h => by
      dsimp only [LCtx.bind, List.lookup] at h ⊢
      cases hy : y == x
      · simp only [hy] at h ⊢; exact hc.vars_sim y a₁ t h
      · simp only [hy, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩; exact ⟨r₂, rfl, hr⟩ }

theorem LCtxSim.bind_dup_right {d : Bool} {P : EnvPred} {n₁ n₂ : Nat} {c₁ c₂ : LCtx}
    (x : Nat) (ty : LcTy) (r₁ r₂ : LArg)
    (hc : LCtxSim d P n₁ n₂ (c₁.bind x r₁ ty) (c₂.bind x r₂ ty)) :
    LCtxSim d P n₁ n₂ (c₁.bind x r₁ ty) ((c₂.bind x r₂ ty).bind x r₂ ty) :=
  { hc with
    vars_sim := fun y a₁ t h => by
      obtain ⟨a₂, h₂, ha⟩ := hc.vars_sim y a₁ t h
      dsimp only [LCtx.bind, List.lookup] at h₂ ⊢
      cases hy : y == x <;> simp_all }

theorem LCtxSim.bindAll {d : Bool} {P : EnvPred} {n₁ n₂ : Nat} :
    ∀ (ps : List LcParam) {as₁ as₂ : List LArg} {c₁ c₂ : LCtx},
      ArgsSim P n₁ n₂ as₁ as₂ → LCtxSim d P n₁ n₂ c₁ c₂ →
      LCtxSim d P n₁ n₂ (c₁.bindAll ps as₁) (c₂.bindAll ps as₂)
  | [], _, _, _, _, _, hc => hc
  | _ :: _, [], [], _, _, _, hc => hc
  | p :: ps, _ :: _, _ :: _, _, _, ⟨ha, has⟩, hc => by
    dsimp only [LCtx.bindAll, List.zip_cons_cons, List.foldl_cons]
    exact LCtxSim.bindAll ps has (hc.bind p.id p.ty ha)
  | _ :: _, [], _ :: _, _, _, h, _ => False.elim h
  | _ :: _, _ :: _, [], _, _, h, _ => False.elim h

theorem LCtxSim.pushJp {d : Bool} {P : EnvPred} {n₁ n₂ : Nat} {c₁ c₂ : LCtx}
    (j : Nat) (ps : List LcParam) (hc : LCtxSim d P n₁ n₂ c₁ c₂) :
    LCtxSim d (P.pushLbl n₁ n₂ (ps.map (·.ty.toTTy))) (n₁ + 1) (n₂ + 1)
      { c₁ with jps := (j, n₁, ps.map (·.ty)) :: c₁.jps }
      { c₂ with jps := (j, n₂, ps.map (·.ty)) :: c₂.jps } := by
  have hc' := hc.lift (P' := P.pushLbl n₁ n₂ (ps.map (·.ty.toTTy)))
    (m₁ := n₁ + 1) (m₂ := n₂ + 1) (fun h => h.pushLbl_old) (fun h => h.pushLbl_old)
  refine { hc' with jps_sim := fun i l₁ ts h => ?_ }
  dsimp only [List.lookup] at h ⊢
  cases hi : i == j
  · simp only [hi] at h ⊢; exact hc'.jps_sim i l₁ ts h
  · simp only [hi, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    refine ⟨n₂, rfl, ?_⟩
    rw [List.map_map]; exact LblSim.pushLbl_new P n₁ n₂ (ps.map (·.ty.toTTy))

@[expose] def ReaderSim (n₁ n₂ : Nat) {α β : Type} (R : α → β → Prop) (m₁ : LM α) (m₂ : LM β) :
    Prop :=
  ∀ {a : α} {n₁' : Nat}, m₁.run n₁ = .ok (a, n₁') →
    n₁' = n₁ ∧ ∃ b, m₂.run n₂ = .ok (b, n₂) ∧ R a b

theorem lm_reader_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat} {α β : Type}
    {R : α → β → Prop} {m₁ : LM α} {m₂ : LM β} {f₁ : α → LM LExpr} {f₂ : β → LM LExpr}
    (hm : ReaderSim n₁ n₂ R m₁ m₂)
    (hf : ∀ a b, R a b → LMSim noPanic P n₁ n₂ (f₁ a) (f₂ b)) :
    LMSim noPanic P n₁ n₂ (m₁ >>= f₁) (m₂ >>= f₂) := by
  intro n₁' e₁ h; rw [lm_bind_run] at h; rcases h with ⟨a, m₁', ha, hfa⟩
  obtain ⟨rfl, b, hb, hr⟩ := hm ha
  obtain ⟨hle₁, e₂, n₂', hfb, hle₂, hwp⟩ := hf a b hr hfa
  refine ⟨hle₁, e₂, n₂', ?_, hle₂, hwp⟩; rw [lm_bind_run]; exact ⟨b, n₂, hb, hfb⟩

theorem cvar_reader {d : Bool} {P : EnvPred} {n₁ n₂ : Nat} {c₁ c₂ : LCtx}
    (hc : LCtxSim d P n₁ n₂ c₁ c₂) (x : Nat) :
    ReaderSim n₁ n₂ (fun p₁ p₂ => p₁.2 = p₂.2 ∧ ArgSim P n₁ n₂ p₁.1 p₂.1)
      (c₁.var x) (c₂.var x) := by
  intro ⟨a₁, t₁⟩ n₁' h; dsimp only [LCtx.var] at h ⊢
  cases hl : c₁.vars.lookup x with
  | none => rw [hl] at h; cases h
  | some r =>
    rw [hl, lm_pure_run, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
    obtain ⟨a₂, hl₂, ha⟩ := hc.vars_sim x a₁ t₁ hl
    rw [hl₂]; exact ⟨rfl, (a₂, t₁), rfl, rfl, ha⟩

theorem argAt_reader {d : Bool} {P : EnvPred} {n₁ n₂ : Nat} {c₁ c₂ : LCtx}
    (hc : LCtxSim d P n₁ n₂ c₁ c₂) (a : LcArg) (t : LcTy) :
    ReaderSim n₁ n₂ (ArgSim P n₁ n₂) (argAt c₁ a t) (argAt c₂ a t) := by
  intro v₁ n₁' h; cases a with
  | erased =>
    dsimp only [argAt] at h ⊢; rw [lm_pure_run, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; exact ⟨rfl, _, rfl, imm_sim ..⟩
  | var x =>
    dsimp only [argAt] at h ⊢; rw [lm_bind_run] at h; rcases h with ⟨⟨x₁, xt₁⟩, m₁, hx, hif⟩
    obtain ⟨rfl, ⟨x₂, xt₂⟩, hx₂, hteq, hsim⟩ := cvar_reader hc x hx; dsimp only at hteq hsim
    subst hteq; cases hw : xt₁.width == t.width
    · simp [hw] at hif; cases hif
    · simp only [hw, ↓reduceIte, lm_pure_run, Except.ok.injEq, Prod.mk.injEq] at hif
      rcases hif with ⟨rfl, rfl⟩
      refine ⟨rfl, x₂, ?_, hsim⟩; rw [lm_bind_run]; exact ⟨(x₂, xt₁), n₂, hx₂, by simp [hw]; rfl⟩

theorem argOwn_reader {d : Bool} {P : EnvPred} {n₁ n₂ : Nat} {c₁ c₂ : LCtx}
    (hc : LCtxSim d P n₁ n₂ c₁ c₂) (a : LcArg) :
    ReaderSim n₁ n₂ (ArgSim P n₁ n₂) (argOwn c₁ a) (argOwn c₂ a) := by
  intro v₁ n₁' h; cases a with
  | erased =>
    dsimp only [argOwn] at h ⊢; rw [lm_pure_run, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; exact ⟨rfl, _, rfl, imm64_sim ..⟩
  | var x =>
    dsimp only [argOwn] at h ⊢; rw [lm_bind_run] at h; rcases h with ⟨⟨x₁, xt₁⟩, m₁, hx, hp⟩
    obtain ⟨rfl, ⟨x₂, xt₂⟩, hx₂, _, hsim⟩ := cvar_reader hc x hx
    rw [lm_pure_run, Except.ok.injEq, Prod.mk.injEq] at hp; rcases hp with ⟨rfl, rfl⟩
    refine ⟨rfl, x₂, ?_, hsim⟩; rw [lm_bind_run]; exact ⟨(x₂, xt₂), n₂, hx₂, rfl⟩

theorem mapM_arg_reader {P : EnvPred} {n₁ n₂ : Nat} {γ : Type} :
    ∀ (xs : List γ) {g₁ g₂ : γ → LM LArg},
      (∀ x, ReaderSim n₁ n₂ (ArgSim P n₁ n₂) (g₁ x) (g₂ x)) →
      ReaderSim n₁ n₂ (ArgsSim P n₁ n₂) (xs.mapM g₁) (xs.mapM g₂)
  | [], _, _, _ => fun h => by
    simp only [List.mapM_nil, lm_pure_run, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; exact ⟨rfl, [], rfl, trivial⟩
  | x :: xs, g₁, g₂, hg => fun h => by
    simp only [List.mapM_cons, lm_bind_run] at h ⊢
    rcases h with ⟨y₁, m₁, hy₁, hrest⟩; rcases hrest with ⟨ys₁, q₁, hys₁, hp⟩
    rw [lm_pure_run, Except.ok.injEq, Prod.mk.injEq] at hp; rcases hp with ⟨rfl, rfl⟩
    obtain ⟨rfl, y₂, hy₂, hsy⟩ := hg x hy₁
    obtain ⟨rfl, ys₂, hys₂, hsys⟩ := mapM_arg_reader xs hg hys₁
    exact ⟨rfl, y₂ :: ys₂, ⟨y₂, n₂, hy₂, ys₂, n₂, hys₂, rfl⟩, hsy, hsys⟩

@[expose] def TypedArgsSim (P : EnvPred) (n₁ n₂ : Nat) :
    List (LArg × Ty) → List (LArg × Ty) → Prop
  | [], [] => True
  | (a₁, t₁) :: r₁, (a₂, t₂) :: r₂ => t₁ = t₂ ∧ ArgSim P n₁ n₂ a₁ a₂ ∧ TypedArgsSim P n₁ n₂ r₁ r₂
  | _, _ => False

theorem TypedArgsSim.lift {P P' : EnvPred} {n₁ m₁ n₂ m₂ : Nat}
    (hA : ∀ {a₁ a₂}, ArgSim P n₁ n₂ a₁ a₂ → ArgSim P' m₁ m₂ a₁ a₂) :
    ∀ {xs₁ xs₂}, TypedArgsSim P n₁ n₂ xs₁ xs₂ → TypedArgsSim P' m₁ m₂ xs₁ xs₂
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨ht, ha, hr⟩ => ⟨ht, hA ha, TypedArgsSim.lift hA hr⟩
  | [], _ :: _, h | _ :: _, [], h => False.elim h

theorem TypedArgsSim.of_i64 {P : EnvPred} {n₁ n₂ : Nat} :
    ∀ {as₁ as₂ : List LArg}, ArgsSim P n₁ n₂ as₁ as₂ →
      TypedArgsSim P n₁ n₂ (as₁.map (·, i64)) (as₂.map (·, i64))
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨ha, hr⟩ => ⟨rfl, ha, TypedArgsSim.of_i64 hr⟩
  | [], _ :: _, h | _ :: _, [], h => False.elim h

theorem TypedArgsSim.length {P : EnvPred} {n₁ n₂ : Nat} :
    ∀ {xs₁ xs₂}, TypedArgsSim P n₁ n₂ xs₁ xs₂ → xs₁.length = xs₂.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, ⟨_, _, hr⟩ => congrArg Nat.succ (TypedArgsSim.length hr)
  | [], _ :: _, h | _ :: _, [], h => False.elim h

theorem TypedArgsSim.take_drop {P : EnvPred} {n₁ n₂ : Nat} :
    ∀ (k : Nat) {xs₁ xs₂}, TypedArgsSim P n₁ n₂ xs₁ xs₂ →
      (xs₁.take k).map (·.2) = (xs₂.take k).map (·.2) ∧
      ArgsSim P n₁ n₂ ((xs₁.take k).map (·.1)) ((xs₂.take k).map (·.1)) ∧
      TypedArgsSim P n₁ n₂ (xs₁.drop k) (xs₂.drop k)
  | 0, _, _, h => ⟨rfl, trivial, h⟩
  | _ + 1, [], [], _ => ⟨rfl, trivial, trivial⟩
  | k + 1, (_, _) :: _, (_, _) :: _, ⟨ht, ha, hr⟩ => by
    subst ht
    obtain ⟨h1, h2, h3⟩ := TypedArgsSim.take_drop k hr
    exact ⟨congrArg (List.cons _) h1, ⟨ha, h2⟩, h3⟩
  | _ + 1, [], _ :: _, h | _ + 1, _ :: _, [], h => False.elim h

theorem spillExtras_sim {noPanic : Bool} :
    ∀ (i : Nat) {xs₁ xs₂ : List (LArg × Ty)} {P : EnvPred} {n₁ n₂ : Nat} {rt₁ rt₂ : LArg},
      ArgSim P n₁ n₂ rt₁ rt₂ → TypedArgsSim P n₁ n₂ xs₁ xs₂ →
      CPS0Sim noPanic P n₁ n₂ (spillExtras rt₁ i xs₁) (spillExtras rt₂ i xs₂)
  | _, [], [], _, _, _, _, _, _, _ => CPS0Sim.id
  | i, (_, t) :: _, (_, _) :: _, _, _, _, _, _, hrt, ⟨rfl, ha, hr⟩ =>
    CPS0Sim.comp (storeAt_sim t (rtExtraOff + 8 * i) ha hrt) fun _ _ _ _ _ hA _ =>
      spillExtras_sim (i + 1) (hA hrt) (hr.lift hA)
  | _, [], _ :: _, _, _, _, _, _, _, h | _, _ :: _, [], _, _, _, _, _, _, h => False.elim h

theorem callFn_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat}
    {rt₁ rt₂ : LArg} (sym : Sym) {args₁ args₂ : List (LArg × Ty)} (ret : Ty)
    (hrt : ArgSim P n₁ n₂ rt₁ rt₂) (hargs : TypedArgsSim P n₁ n₂ args₁ args₂) :
    CPS1Sim noPanic P n₁ n₂ (callFn rt₁ sym args₁ ret) (callFn rt₂ sym args₂ ret) := by
  intro k₁ k₂ hk; dsimp only [callFn]; rw [hargs.length]
  by_cases hgt : args₂.length > regArgs + rtExtraSlots
  · simp only [hgt, ↓reduceIte]; exact LMSim.lfail _ _
  · simp only [hgt, ↓reduceIte]
    obtain ⟨htys, hregs, hdrop⟩ := hargs.take_drop regArgs; rw [htys]
    apply spillExtras_sim 0 hrt hdrop; intro P₁ m₁ m₂ hm₁ hm₂ hA₁ hL₁
    apply call1_sim sym _ ret (ArgsSim.cons (hA₁ hrt) (ArgsSim.lift hA₁ hregs))
    intro P₂ q₁ q₂ r₁ r₂ hq₁ hq₂ hA₂ hL₂ hr
    exact hk P₂ q₁ q₂ r₁ r₂ (Nat.le_trans hm₁ hq₁) (Nat.le_trans hm₂ hq₂)
      (fun h => hA₂ (hA₁ h)) (fun h => hL₂ (hL₁ h)) hr

private theorem prebuilt1_cmp_jnz_true_sim {noPanic : Bool} {P : EnvPred} {q₁ q₂ : Nat}
    {tAct₁ tAct₂ : LM LExpr} (o : CmpOp) (w : Nat) {a₁ a₂ b₁ b₂ : LArg} {e₁ e₂ : LExpr}
    (ha : ArgSim P q₁ q₂ a₁ a₂) (hb : ArgSim P q₁ q₂ b₁ b₂) (ht : ∀ (P' : EnvPred),
      (∀ {x y}, ArgSim P q₁ q₂ x y → ArgSim P' q₁ q₂ x y) →
      (∀ {ts x y}, LblSim P q₁ q₂ ts x y → LblSim P' q₁ q₂ ts x y) →
      LMSim noPanic P' q₁ q₂ tAct₁ tAct₂)
    (he : ∀ (P' : EnvPred) (u₁ u₂ : Nat), q₁ ≤ u₁ → q₂ ≤ u₂ →
      (∀ {x y}, ArgSim P q₁ q₂ x y → ArgSim P' u₁ u₂ x y) →
      (∀ {ts x y}, LblSim P q₁ q₂ ts x y → LblSim P' u₁ u₂ ts x y) →
      ∀ (Γ : Env) {rs : List Ty} (Q : Post rs) (X : XPost)
        (ρ₁ : VEnv) (J₁ : JEnv) (ρ₂ : VEnv) (J₂ : JEnv) (m : Mem 64),
        (noPanic = true → NoPanic X) → P' ρ₁ J₁ ρ₂ J₂ →
        LExpr.wp Γ Q X e₁ ρ₁ J₁ m → LExpr.wp Γ Q X e₂ ρ₂ J₂ m) : LMSim noPanic P q₁ q₂
      (do let t ← tAct₁; cmpOp o w a₁ b₁ fun z => pure (.jnz z t e₁))
      (do let t ← tAct₂; cmpOp o w a₂ b₂ fun z => pure (.jnz z t e₂)) := by
  intro end₁ eOut₁ hrun; rw [lm_bind_run] at hrun; rcases hrun with ⟨ft₁, u₁, hft₁, hcmp⟩
  obtain ⟨hu₁, ft₂, u₂, hft₂, hu₂, _⟩ := ht P (fun h => h) (fun h => h) hft₁
  let P₃ := P.pushVar u₁ u₂ .bool
  obtain ⟨_, ft₂', _, hft₂', _, hwpft⟩ :=
    ht P₃ (fun h => h.pushVar_ge hu₁ hu₂) (fun h => h.pushVar_ge) hft₁
  rw [hft₂] at hft₂'; injection hft₂' with hp; rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
  have hTail : LMSim noPanic P u₁ u₂
      (cmpOp o w a₁ b₁ fun z => pure (.jnz z ft₁ e₁))
      (cmpOp o w a₂ b₂ fun z => pure (.jnz z ft₂ e₂)) := by
    refine op1_concrete_sim .bool (.cmp o (.bits w))
      (ArgsSim.two (ha.mono hu₁ hu₂ fun _ _ _ _ hp => hp)
        (hb.mono hu₁ hu₂ fun _ _ _ _ hp => hp)) ?_; intro z₁' ez₁ hz
    rw [lm_pure_run, Except.ok.injEq, Prod.mk.injEq] at hz; rcases hz with ⟨rfl, rfl⟩
    refine ⟨Nat.le_refl _, .jnz (.var u₂ .bool) ft₂ e₂, u₂ + 1, rfl, Nat.le_refl _, ?_⟩
    intro Γ _ Q X ρ₁ J₁ ρ₂ J₂ m hnp hp₃ ⟨b, hev, htb, hfb⟩
    have hok := ArgSim.pushVar_new P u₁ u₂ .bool
    exact ⟨b, by rw [hok.2.2.2 ρ₁ J₁ ρ₂ J₂ hp₃ .bool]; exact hev,
      fun hbt => hwpft Γ Q X ρ₁ J₁ ρ₂ J₂ m hnp hp₃ (htb hbt),
      fun hbf => he P₃ (u₁ + 1) (u₂ + 1) (by omega) (by omega)
        (fun h => (h.mono hu₁ hu₂ fun _ _ _ _ hp => hp).pushVar_old)
        (fun h => (h.mono hu₁ hu₂ fun _ _ _ _ hp => hp).pushVar_old)
        Γ Q X ρ₁ J₁ ρ₂ J₂ m hnp hp₃ (hfb hbf)⟩
  obtain ⟨hcmp₁, eOut₂, end₂, heOut₂, hcmp₂, hwpe⟩ := hTail hcmp
  refine ⟨Nat.le_trans hu₁ hcmp₁, eOut₂, end₂, ?_, Nat.le_trans hu₂ hcmp₂, hwpe⟩
  rw [lm_bind_run]; exact ⟨ft₂, u₂, hft₂, heOut₂⟩

theorem readOnceCell_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat} {rt₁ rt₂ : LArg}
    (slot : Nat) {b₁ b₂ : (LArg → LM LExpr) → LM LExpr} (hrt : ArgSim P n₁ n₂ rt₁ rt₂)
    (hb : ∀ (P' : EnvPred) (m₁ m₂ : Nat), n₁ ≤ m₁ → n₂ ≤ m₂ →
      (∀ {x y}, ArgSim P n₁ n₂ x y → ArgSim P' m₁ m₂ x y) →
      (∀ {ts x y}, LblSim P n₁ n₂ ts x y → LblSim P' m₁ m₂ ts x y) →
      CPS1Sim noPanic P' m₁ m₂ b₁ b₂) :
    CPS1Sim noPanic P n₁ n₂ (readOnceCell rt₁ slot b₁) (readOnceCell rt₂ slot b₂) := by
  intro k₁ k₂ hk; dsimp only [readOnceCell]
  apply loadAt_sim i64 (rtGlobalsOff + 8 * slot) hrt; intro P₁ m₁ m₂ g₁ g₂ hm₁ hm₂ hA₁ hL₁ hg
  refine withJoin1_sim i64 (fun P₂ q₁ q₂ l₁ l₂ hq₁ hq₂ hA₂ hL₂ hl => ?_)
    (fun P₂ q₁ q₂ r₁ r₂ hq₁ hq₂ hA₂ hL₂ hr =>
      hk P₂ q₁ q₂ r₁ r₂ (Nat.le_trans hm₁ hq₁) (Nat.le_trans hm₂ hq₂)
        (fun h => hA₂ (hA₁ h)) (fun h => hL₂ (hL₁ h)) hr)
  refine prebuilt1_cmp_jnz_true_sim .eq 64 (hA₂ hg) (imm64_sim ..)
    (fun P' hAT hLT => ?_)
    (fun P' _ _ _ _ hAE hLE _ _ _ _ _ _ _ _ _ _ hp hwp =>
      jump_wp_sim (hLE hl) (ArgsSim.one (hAE (hA₂ hg))) hp hwp)
  apply hb P' q₁ q₂ (Nat.le_trans hm₁ hq₁) (Nat.le_trans hm₂ hq₂)
    (fun h => hAT (hA₂ (hA₁ h))) (fun h => hLT (hL₂ (hL₁ h)))
  intro P₃ _ _ r₁ r₂ _ _ hA₃ hL₃ hr
  apply call0_sim "lcnf_mark_persistent" [i64, i64]
    (ArgsSim.two (hA₃ (hAT (hA₂ (hA₁ hrt)))) hr); intro P₄ _ _ _ _ hA₄ hL₄
  apply storeAt_sim i64 (rtGlobalsOff + 8 * slot) (hA₄ hr) (hA₄ (hA₃ (hAT (hA₂ (hA₁ hrt)))))
  intro _ _ _ _ _ hA₅ hL₅; exact LMSim.jump (hL₅ (hL₄ (hL₃ (hLT hl)))) (ArgsSim.one (hA₅ (hA₄ hr)))

private theorem prebuilt2_load0_cmp_jnz_sim {noPanic : Bool} {P : EnvPred} {q₁ q₂ : Nat}
    {tAct₁ tAct₂ fAct₁ fAct₂ : LM LExpr} {x₁ x₂ b₁ b₂ : LArg}
    (hx : ArgSim P q₁ q₂ x₁ x₂) (hb : ArgSim P q₁ q₂ b₁ b₂)
    (ht : ∀ (P' : EnvPred),
      (∀ {a b}, ArgSim P q₁ q₂ a b → ArgSim P' q₁ q₂ a b) →
      (∀ {ts a b}, LblSim P q₁ q₂ ts a b → LblSim P' q₁ q₂ ts a b) →
      LMSim noPanic P' q₁ q₂ tAct₁ tAct₂)
    (hf : ∀ (P' : EnvPred) (u₁ u₂ : Nat), q₁ ≤ u₁ → q₂ ≤ u₂ →
      (∀ {a b}, ArgSim P q₁ q₂ a b → ArgSim P' u₁ u₂ a b) →
      (∀ {ts a b}, LblSim P q₁ q₂ ts a b → LblSim P' u₁ u₂ ts a b) →
      LMSim noPanic P' u₁ u₂ fAct₁ fAct₂) : LMSim noPanic P q₁ q₂
      (do let ex ← tAct₁; let sh ← fAct₁
          loadAt i32 x₁ 0 fun rc => cmpOp .eq 32 rc b₁ fun e => pure (.jnz e ex sh))
      (do let ex ← tAct₂; let sh ← fAct₂
          loadAt i32 x₂ 0 fun rc => cmpOp .eq 32 rc b₂ fun e => pure (.jnz e ex sh)) := by
  intro end₁ eOut₁ hrun; rw [lm_bind_run] at hrun; rcases hrun with ⟨ex₁, u₁, hex₁, h1⟩
  rw [lm_bind_run] at h1; rcases h1 with ⟨sh₁, v₁, hsh₁, h2⟩
  obtain ⟨hu₁, ex₂, u₂, hex₂, hu₂, _⟩ := ht P (fun h => h) (fun h => h) hex₁
  obtain ⟨hv₁, sh₂, v₂, hsh₂, hv₂, _⟩ :=
    hf P u₁ u₂ hu₁ hu₂ (fun h => h.mono hu₁ hu₂ fun _ _ _ _ hp => hp)
      (fun h => h.mono hu₁ hu₂ fun _ _ _ _ hp => hp) hsh₁
  have hqv₁ : q₁ ≤ v₁ := Nat.le_trans hu₁ hv₁
  have hqv₂ : q₂ ≤ v₂ := Nat.le_trans hu₂ hv₂
  let P₃ := P.pushVar v₁ v₂ i32; let P₄ := P₃.pushVar (v₁ + 1) (v₂ + 1) .bool
  obtain ⟨_, ex₂', _, hex₂', _, hwpex⟩ :=
    ht P₄ (fun h => (h.pushVar_ge hqv₁ hqv₂).pushVar_ge (by omega) (by omega))
      (fun h => h.pushVar_ge.pushVar_ge) hex₁
  rw [hex₂] at hex₂'; injection hex₂' with hp1; rcases Prod.mk.inj hp1 with ⟨rfl, rfl⟩
  obtain ⟨_, sh₂', _, hsh₂', _, hwpsh⟩ :=
    hf P₄ u₁ u₂ hu₁ hu₂
      (fun h => ((h.mono hu₁ hu₂ fun _ _ _ _ hp => hp).pushVar_ge hv₁ hv₂).pushVar_ge
        (by omega) (by omega))
      (fun h => (h.mono hu₁ hu₂ fun _ _ _ _ hp => hp).pushVar_ge.pushVar_ge) hsh₁
  rw [hsh₂] at hsh₂'; injection hsh₂' with hp2; rcases Prod.mk.inj hp2 with ⟨rfl, rfl⟩
  have hTail : LMSim noPanic P v₁ v₂
      (loadAt i32 x₁ 0 fun rc => cmpOp .eq 32 rc b₁ fun e => pure (.jnz e ex₁ sh₁))
      (loadAt i32 x₂ 0 fun rc => cmpOp .eq 32 rc b₂ fun e => pure (.jnz e ex₂ sh₂)) := by
    dsimp only [loadAt, addrOf]; simp only [beq_self_eq_true, ↓reduceIte]
    intro end₁' e₁' hld; rw [lm_bind_run] at hld; rcases hld with ⟨rv₁, s₁, hrv₁, hld1⟩
    rw [freshVar_run, Except.ok.injEq, Prod.mk.injEq] at hrv₁; rcases hrv₁ with ⟨rfl, rfl⟩
    rw [lm_bind_run] at hld1; rcases hld1 with ⟨cb₁, z₁, hcb₁, hpure⟩
    rw [lm_pure_run, Except.ok.injEq, Prod.mk.injEq] at hpure; rcases hpure with ⟨rfl, rfl⟩
    have hCmp : LMSim noPanic P₃ (v₁ + 1) (v₂ + 1)
        (cmpOp .eq 32 (.var v₁ i32) b₁ fun e => pure (.jnz e ex₁ sh₁))
        (cmpOp .eq 32 (.var v₂ i32) b₂ fun e => pure (.jnz e ex₂ sh₂)) := by
      refine op1_concrete_sim .bool (.cmp .eq i32)
        (ArgsSim.two (ArgSim.pushVar_new P v₁ v₂ i32)
          ((hb.mono hqv₁ hqv₂ fun _ _ _ _ hp => hp).pushVar_old)) ?_
      intro z₁' ez₁ hz; rw [lm_pure_run, Except.ok.injEq, Prod.mk.injEq] at hz
      rcases hz with ⟨rfl, rfl⟩; refine ⟨Nat.le_refl _, _, v₂ + 2, rfl, Nat.le_refl _, ?_⟩
      intro Γ _ Q X ρ₁ J₁ ρ₂ J₂ m hnp hp₄ ⟨b, hev, htb, hfb⟩
      have hok := ArgSim.pushVar_new P₃ (v₁ + 1) (v₂ + 1) .bool
      exact ⟨b, by rw [hok.2.2.2 ρ₁ J₁ ρ₂ J₂ hp₄ .bool]; exact hev,
        fun hbt => hwpex Γ Q X ρ₁ J₁ ρ₂ J₂ m hnp hp₄ (htb hbt),
        fun hbf => hwpsh Γ Q X ρ₁ J₁ ρ₂ J₂ m hnp hp₄ (hfb hbf)⟩
    obtain ⟨hz₁, cb₂, z₂, hcb₂, hz₂, hwpcb⟩ := hCmp hcb₁
    refine ⟨by omega, .load i32 x₂ { id := v₂, name := "", ty := i32 } cb₂, z₂, ?_, by omega, ?_⟩
    · rw [lm_bind_run]; refine ⟨_, v₂ + 1, rfl, ?_⟩; rw [lm_bind_run]; exact ⟨cb₂, z₂, hcb₂, rfl⟩
    · intro Γ _ Q X ρ₁ J₁ ρ₂ J₂ m hnp hp ⟨_, p, hev, val, hload, hwpb⟩
      have hx' := hx.mono hqv₁ hqv₂ fun _ _ _ _ hp' => hp'
      exact ⟨rfl, p, by rw [hx'.2.2.2 ρ₁ J₁ ρ₂ J₂ hp i64]; exact hev, val, hload,
        hwpcb Γ Q X (ρ₁.set v₁ i32 val) J₁ (ρ₂.set v₂ i32 val) J₂ m hnp
          ⟨ρ₁, ρ₂, val, hp, rfl, rfl⟩ hwpb⟩
  obtain ⟨ht₁, eOut₂, end₂, heOut₂, ht₂, hwpe⟩ := hTail h2
  refine ⟨by omega, eOut₂, end₂, ?_, by omega, hwpe⟩
  rw [lm_bind_run]; refine ⟨ex₂, u₂, hex₂, ?_⟩; rw [lm_bind_run]; exact ⟨sh₂, v₂, hsh₂, heOut₂⟩

theorem lowerReset_sim {noPanic : Bool} {d : Bool} {P : EnvPred} {n₁ n₂ : Nat} {c₁ c₂ : LCtx}
    (n : Nat) {x₁ x₂ : LArg} (hc : LCtxSim d P n₁ n₂ c₁ c₂) (hx : ArgSim P n₁ n₂ x₁ x₂) :
    CPS1Sim noPanic P n₁ n₂ (lowerReset c₁ n x₁) (lowerReset c₂ n x₂) := by
  intro k₁ k₂ hk; dsimp only [lowerReset]
  refine withJoin1_sim i64 (fun P₁ q₁ q₂ l₁ l₂ _ _ hA₁ _ hl => ?_) hk
  have hDec : ∀ (i : Nat) (P' : EnvPred) (m₁ m₂ : Nat),
      ArgSim P' m₁ m₂ c₁.rt c₂.rt → ArgSim P' m₁ m₂ x₁ x₂ → LblSim P' m₁ m₂ [i64] l₁ l₂ →
      LMSim noPanic P' m₁ m₂
        (lowerReset.decFields c₁ n x₁ (fun r => .jump l₁ [i64] [r]) i)
        (lowerReset.decFields c₂ n x₂ (fun r => .jump l₂ [i64] [r]) i) := by
    intro i; induction i with
    | zero =>
      intro P' m₁ m₂ _ hx' hl'; dsimp only [lowerReset.decFields]
      exact LMSim.jump hl' (ArgsSim.one hx')
    | succ i ih =>
      intro P' m₁ m₂ hrt' hx' hl'; dsimp only [lowerReset.decFields]
      apply loadAt_sim i64 (8 + 8 * (n - 1 - i)) hx'; intro P₂ _ _ y₁ y₂ _ _ hA₂ hL₂ hy
      apply emitDec1_sim .tobject true (hA₂ hrt') hy; intro P₃ _ _ _ _ hA₃ hL₃
      apply storeAt_sim i64 (8 + 8 * (n - 1 - i)) (imm64_sim ..) (hA₃ (hA₂ hx'))
      intro P₄ u₁ u₂ _ _ hA₄ hL₄
      exact ih P₄ u₁ u₂ (hA₄ (hA₃ (hA₂ hrt'))) (hA₄ (hA₃ (hA₂ hx'))) (hL₄ (hL₃ (hL₂ hl')))
  apply prebuilt2_load0_cmp_jnz_sim (hA₁ hx) (imm_sim P₁ q₁ q₂ 32 1)
    (fun P' hAT hLT => hDec n P' q₁ q₂ (hAT (hA₁ hc.rt_sim)) (hAT (hA₁ hx)) (hLT hl))
  intro P' u₁ u₂ _ _ hAF hLF
  apply emitDec1_sim .object false (hAF (hA₁ hc.rt_sim)) (hAF (hA₁ hx))
  intro _ _ _ _ _ _ hL₂; exact LMSim.jump (hL₂ (hLF hl)) (ArgsSim.one (imm64_sim ..))

theorem lowerReuse_sim {noPanic : Bool} {d : Bool} {P : EnvPred} {n₁ n₂ : Nat} {c₁ c₂ : LCtx}
    {x₁ x₂ : LArg} (ci : LcCtor) (upd : Bool) {vs₁ vs₂ : List LArg}
    (hc : LCtxSim d P n₁ n₂ c₁ c₂) (hx : ArgSim P n₁ n₂ x₁ x₂) (hvs : ArgsSim P n₁ n₂ vs₁ vs₂) :
    CPS1Sim noPanic P n₁ n₂ (lowerReuse c₁ x₁ ci upd vs₁) (lowerReuse c₂ x₂ ci upd vs₂) := by
  intro k₁ k₂ hk; dsimp only [lowerReuse]
  apply isScalarObj_sim hx; intro P₁ m₁ m₂ s₁ s₂ hm₁ hm₂ hA₁ hL₁ hs
  refine withJoin1_sim i64 (fun P₂ q₁ q₂ l₁ l₂ _ _ hA₂ _ hl => ?_)
    (fun P₂ q₁ q₂ p₁ p₂ hq₁ hq₂ hA₂ hL₂ hp => ?_)
  · cases upd <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> apply LMSim.bind_jnz (hA₂ hs)
    · apply allocObj_sim ci.byteSize ci.header (hA₂ (hA₁ hc.rt_sim))
      intro _ _ _ p₁ p₂ _ _ _ hL₃ hp; exact LMSim.jump (hL₃ hl) (ArgsSim.one hp)
    · intro u₁ u₂ hu₁ hu₂
      exact LMSim.jump (hl.mono hu₁ hu₂ fun _ _ _ _ hp => hp)
        (ArgsSim.one ((hA₂ (hA₁ hx)).mono hu₁ hu₂ fun _ _ _ _ hp => hp))
    · apply allocObj_sim ci.byteSize ci.header (hA₂ (hA₁ hc.rt_sim))
      intro _ _ _ p₁ p₂ _ _ _ hL₃ hp; exact LMSim.jump (hL₃ hl) (ArgsSim.one hp)
    · intro u₁ u₂ hu₁ hu₂
      have hx' := (hA₂ (hA₁ hx)).mono hu₁ hu₂ fun _ _ _ _ hp => hp
      have hl' := hl.mono hu₁ hu₂ fun _ _ _ _ hp => hp
      apply storeAt_sim i8 7 (imm_sim ..) hx'
      intro _ _ _ _ _ hA₃ hL₃; exact LMSim.jump (hL₃ hl') (ArgsSim.one (hA₃ hx'))
  · apply storeFields_sim 8 hp (ArgsSim.lift (fun h => hA₂ (hA₁ h)) hvs)
    intro P₃ u₁ u₂ hu₁ hu₂ hA₃ hL₃
    exact hk P₃ u₁ u₂ p₁ p₂ (by omega) (by omega)
      (fun h => hA₃ (hA₂ (hA₁ h))) (fun h => hL₃ (hL₂ (hL₁ h))) (hA₃ hp)

private theorem mapM_typedArg_reader {d : Bool} {P : EnvPred} {n₁ n₂ : Nat} {c₁ c₂ : LCtx}
    (hc : LCtxSim d P n₁ n₂ c₁ c₂) :
    ∀ (ps : List (LcArg × LcParam)),
      ReaderSim n₁ n₂ (TypedArgsSim P n₁ n₂)
        (ps.mapM fun (a, p) => do pure (← argAt c₁ a p.ty, p.ty.toTTy))
        (ps.mapM fun (a, p) => do pure (← argAt c₂ a p.ty, p.ty.toTTy))
  | [] => fun h => by
    simp only [List.mapM_nil, lm_pure_run, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; exact ⟨rfl, [], rfl, trivial⟩
  | (a, p) :: ps => fun h => by
    simp only [List.mapM_cons, lm_bind_run] at h
    rcases h with ⟨y₁, m₁, hy₁, hrest⟩
    rcases hy₁ with ⟨v₁, s₁, hv₁, hp1⟩
    rw [lm_pure_run, Except.ok.injEq, Prod.mk.injEq] at hp1; rcases hp1 with ⟨rfl, rfl⟩
    rcases hrest with ⟨ys₁, q₁, hys₁, hp2⟩
    rw [lm_pure_run, Except.ok.injEq, Prod.mk.injEq] at hp2; rcases hp2 with ⟨rfl, rfl⟩
    obtain ⟨rfl, v₂, hv₂, hsv⟩ := argAt_reader hc a p.ty hv₁
    obtain ⟨rfl, ys₂, hys₂, hsys⟩ := mapM_typedArg_reader hc ps hys₁
    refine ⟨rfl, (v₂, p.ty.toTTy) :: ys₂, ?_, rfl, hsv, hsys⟩
    simp only [List.mapM_cons, lm_bind_run]
    exact ⟨(v₂, p.ty.toTTy), n₂, ⟨v₂, n₂, hv₂, rfl⟩, ys₂, n₂, hys₂, rfl⟩

theorem lowerFap_sim {noPanic : Bool} {d : Bool} {P : EnvPred} {n₁ n₂ : Nat} {c₁ c₂ : LCtx}
    (env : LEnv) (f : String) (as : List LcArg) (ty : LcTy) (hc : LCtxSim d P n₁ n₂ c₁ c₂) :
    CPS1Sim noPanic P n₁ n₂ (lowerFap env c₁ f as ty) (lowerFap env c₂ f as ty) := by
  intro k₁ k₂ hk; dsimp only [lowerFap]
  cases env.decls.lookup f with
  | none =>
    refine lm_reader_sim (mapM_arg_reader as (argOwn_reader hc)) fun _ _ has => ?_
    exact externPrim_sim f hc.rt_sim has hk
  | some decl =>
    by_cases hconst : (decl.params.isEmpty && !decl.retTy.isScalar) = true
    · simp only [hconst, ↓reduceIte]
      cases env.globals.lookup f with
      | none => exact LMSim.lfail _ _
      | some slot =>
        exact readOnceCell_sim slot hc.rt_sim
          (fun _ _ _ _ _ hA _ => call1_sim (mangleLc f) [i64] i64 (ArgsSim.one (hA hc.rt_sim))) hk
    · simp only [hconst, Bool.false_eq_true, ↓reduceIte]
      by_cases har : (as.length != decl.params.length) = true
      · simp only [har, ↓reduceIte]; exact LMSim.lfail _ _
      · simp only [har, Bool.false_eq_true, ↓reduceIte]
        refine lm_reader_sim (mapM_typedArg_reader hc (as.zip decl.params)) fun _ _ hargs => ?_
        apply callFn_sim (mangleLc f) decl.retTy.toTTy hc.rt_sim hargs
        intro P₁ m₁ m₂ r₁ r₂ hm₁ hm₂ hA₁ hL₁ hr
        apply convW_sim decl.retTy.width ty.width hr
        intro P₂ q₁ q₂ s₁ s₂ hq₁ hq₂ hA₂ hL₂ hs
        exact hk P₂ q₁ q₂ s₁ s₂ (Nat.le_trans hm₁ hq₁) (Nat.le_trans hm₂ hq₂)
          (fun h => hA₂ (hA₁ h)) (fun h => hL₂ (hL₁ h)) hs

theorem lowerPap_sim {noPanic : Bool} {d : Bool} {P : EnvPred} {n₁ n₂ : Nat} {c₁ c₂ : LCtx}
    (env : LEnv) (f : String) (as : List LcArg) (hc : LCtxSim d P n₁ n₂ c₁ c₂) :
    CPS1Sim noPanic P n₁ n₂ (lowerPap env c₁ f as) (lowerPap env c₂ f as) := by
  intro k₁ k₂ hk; dsimp only [lowerPap]
  cases env.funIds.lookup f with
  | none => exact LMSim.lfail _ _
  | some fid =>
    cases env.decls.lookup f with
    | none => exact LMSim.lfail _ _
    | some decl =>
      dsimp only
      refine lm_reader_sim (mapM_arg_reader as (argOwn_reader hc)) fun _ _ hvs => ?_
      apply allocObj_sim (24 + 8 * as.length)
        (1 + (24 + 8 * as.length) * 2 ^ 32 + closureTag * 2 ^ 56) hc.rt_sim
      intro P₁ m₁ m₂ p₁ p₂ hm₁ hm₂ hA₁ hL₁ hp
      apply storeAt_sim i64 8 (imm64_sim ..) hp; intro P₂ _ _ hs₁ hs₂ hA₂ hL₂
      apply storeAt_sim i32 16 (imm_sim ..) (hA₂ hp); intro P₃ _ _ hu₁ hu₂ hA₃ hL₃
      apply storeAt_sim i32 20 (imm_sim ..) (hA₃ (hA₂ hp)); intro P₄ _ _ hv₁ hv₂ hA₄ hL₄
      apply storeFields_sim 24 (hA₄ (hA₃ (hA₂ hp)))
        (ArgsSim.lift (fun h => hA₄ (hA₃ (hA₂ (hA₁ h)))) hvs)
      intro P₅ q₁ q₂ hq₁ hq₂ hA₅ hL₅
      exact hk P₅ q₁ q₂ p₁ p₂ (by omega) (by omega)
        (fun h => hA₅ (hA₄ (hA₃ (hA₂ (hA₁ h)))))
        (fun h => hL₅ (hL₄ (hL₃ (hL₂ (hL₁ h))))) (hA₅ (hA₄ (hA₃ (hA₂ hp))))

private theorem argsSim_map_imm64 (P : EnvPred) (n₁ n₂ : Nat) :
    ∀ (ns : List Nat), ArgsSim P n₁ n₂ (ns.map imm64) (ns.map imm64)
  | [] => trivial
  | _ :: ns => ⟨imm64_sim .., argsSim_map_imm64 P n₁ n₂ ns⟩

private theorem readBigNatLit_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat} {rt₁ rt₂ : LArg}
    (slot n : Nat) (hrt : ArgSim P n₁ n₂ rt₁ rt₂) :
    CPS1Sim noPanic P n₁ n₂ (readBigNatLit rt₁ slot n) (readBigNatLit rt₂ slot n) := by
  intro k₁ k₂ hk; unfold readBigNatLit
  refine readOnceCell_sim slot hrt (fun P' m₁ m₂ _ _ hA _ _ _ hdone => ?_) hk
  apply call1_sim "lcnf_nat_alloc" [i64, i64] i64 (ArgsSim.two (hA hrt) (imm64_sim ..))
  intro P₂ q₁ q₂ p₁ p₂ hq₁ hq₂ hA₂ hL₂ hp
  apply storeFields_sim 16 hp (argsSim_map_imm64 P₂ q₁ q₂ (natToLimbs n))
  intro P₃ u₁ u₂ hu₁ hu₂ hA₃ hL₃
  exact hdone P₃ u₁ u₂ p₁ p₂ (Nat.le_trans hq₁ hu₁) (Nat.le_trans hq₂ hu₂)
    (fun h => hA₃ (hA₂ h)) (fun h => hL₃ (hL₂ h)) (hA₃ hp)

private theorem readStrLit_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat} {rt₁ rt₂ : LArg}
    (slot : Nat) (s : String) (hrt : ArgSim P n₁ n₂ rt₁ rt₂) :
    CPS1Sim noPanic P n₁ n₂ (readStrLit rt₁ slot s) (readStrLit rt₂ slot s) := by
  intro k₁ k₂ hk; unfold readStrLit
  refine readOnceCell_sim slot hrt (fun P' m₁ m₂ _ _ hA _ _ _ hdone => ?_) hk
  apply call1_sim "lcnf_str_alloc" [i64, i64, i64] i64
    (ArgsSim.three (hA hrt) (imm64_sim ..) (imm64_sim ..))
  intro P₂ q₁ q₂ p₁ p₂ hq₁ hq₂ hA₂ hL₂ hp
  apply storeFields_sim 32 hp (argsSim_map_imm64 P₂ q₁ q₂ (packBytesLE s.toUTF8))
  intro P₃ u₁ u₂ hu₁ hu₂ hA₃ hL₃
  exact hdone P₃ u₁ u₂ p₁ p₂ (Nat.le_trans hq₁ hu₁) (Nat.le_trans hq₂ hu₂)
    (fun h => hA₃ (hA₂ h)) (fun h => hL₃ (hL₂ h)) (hA₃ hp)

private theorem lowerVal_lit_nat (env : LEnv) (c : LCtx) (ty : LcTy) (n : Nat)
    (k : LArg → LM LExpr) : lowerVal env c ty (.lit (.nat n)) k =
      if n < 2 ^ 63 then k (imm64 (2 * n + 1))
      else match env.bigNatLits.lookup n with
        | some slot => readBigNatLit c.rt slot n k
        | none => lfail s!"LeanLCNF ({c.fn}): big Nat literal {n} has no global slot" := rfl

private theorem lowerVal_lit_str (env : LEnv) (c : LCtx) (ty : LcTy) (s : String)
    (k : LArg → LM LExpr) : lowerVal env c ty (.lit (.str s)) k =
      match env.strLits.lookup s with
      | some slot => readStrLit c.rt slot s k
      | none => lfail s!"LeanLCNF ({c.fn}): string literal has no global slot" := rfl

theorem lowerVal_sim {noPanic : Bool} {d : Bool} {P : EnvPred} {n₁ n₂ : Nat} {c₁ c₂ : LCtx}
    (env : LEnv) (ty : LcTy) (v : LcVal) (hc : LCtxSim d P n₁ n₂ c₁ c₂) :
    CPS1Sim noPanic P n₁ n₂ (lowerVal env c₁ ty v) (lowerVal env c₂ ty v) := by
  intro k₁ k₂ hk; cases v with
  | lit l =>
    cases l with
    | nat n =>
      rw [lowerVal_lit_nat, lowerVal_lit_nat]
      split
      · exact CPS1Sim.pure (imm64_sim ..) hk
      · cases env.bigNatLits.lookup n with
        | none => exact LMSim.lfail _ _
        | some slot => exact readBigNatLit_sim slot n hc.rt_sim hk
    | scalar n => dsimp only [lowerVal]; exact CPS1Sim.pure (imm_sim ..) hk
    | str s =>
      rw [lowerVal_lit_str, lowerVal_lit_str]
      cases env.strLits.lookup s with
      | none => exact LMSim.lfail _ _
      | some slot => exact readStrLit_sim slot s hc.rt_sim hk
  | erased => dsimp only [lowerVal]; exact CPS1Sim.pure (imm_sim ..) hk
  | ap f as =>
    dsimp only [lowerVal]
    refine lm_reader_sim (cvar_reader hc f) fun ⟨fa₁, _⟩ ⟨fa₂, _⟩ ⟨_, hfa⟩ => ?_
    refine lm_reader_sim (mapM_arg_reader as (argOwn_reader hc)) fun _ _ hvs => ?_
    exact callFn_sim (applySym as.length) i64 hc.rt_sim
      (TypedArgsSim.of_i64 (ArgsSim.cons hfa hvs)) hk
  | ctor ci as =>
    dsimp only [lowerVal]
    by_cases hsc : ci.isScalar = true
    · simp only [hsc, ↓reduceIte]; exact CPS1Sim.pure (imm_sim ..) hk
    · simp only [hsc, Bool.false_eq_true, ↓reduceIte]
      refine lm_reader_sim (mapM_arg_reader as (fun a => argAt_reader hc a .tobject))
        fun _ _ hvs => ?_
      apply allocObj_sim ci.byteSize ci.header hc.rt_sim; intro P₁ m₁ m₂ p₁ p₂ hm₁ hm₂ hA₁ hL₁ hp
      apply storeFields_sim 8 hp (ArgsSim.lift hA₁ hvs); intro P₂ q₁ q₂ hq₁ hq₂ hA₂ hL₂
      exact hk P₂ q₁ q₂ p₁ p₂ (Nat.le_trans hm₁ hq₁) (Nat.le_trans hm₂ hq₂)
        (fun h => hA₂ (hA₁ h)) (fun h => hL₂ (hL₁ h)) (hA₂ hp)
  | oproj i x =>
    dsimp only [lowerVal]
    refine lm_reader_sim (cvar_reader hc x) fun _ _ ⟨_, hx⟩ => loadAt_sim i64 (8 + 8 * i) hx hk
  | uproj i x =>
    dsimp only [lowerVal]
    refine lm_reader_sim (cvar_reader hc x) fun _ _ ⟨_, hx⟩ => loadAt_sim i64 (8 + 8 * i) hx hk
  | sproj n off x =>
    dsimp only [lowerVal]
    refine lm_reader_sim (cvar_reader hc x) fun _ _ ⟨_, hx⟩ =>
      loadAt_sim ty.toTTy (8 + 8 * n + off) hx hk
  | fap f as => exact lowerFap_sim env f as ty hc hk
  | pap f as => exact lowerPap_sim env f as hc hk
  | reset n x =>
    dsimp only [lowerVal]
    refine lm_reader_sim (cvar_reader hc x) fun _ _ ⟨_, hx⟩ => lowerReset_sim n hc hx hk
  | reuse x ci upd as =>
    dsimp only [lowerVal]
    refine lm_reader_sim (mapM_arg_reader as (fun a => argAt_reader hc a .tobject))
      fun _ _ hvs => ?_
    refine lm_reader_sim (cvar_reader hc x) fun _ _ ⟨_, hx⟩ => lowerReuse_sim ci upd hc hx hvs hk
  | box t x =>
    dsimp only [lowerVal]
    refine lm_reader_sim (cvar_reader hc x) fun ⟨xa₁, _⟩ ⟨xa₂, _⟩ ⟨_, hx⟩ => ?_
    cases t <;> dsimp only
    (case uint64 => exact boxU64_sim hc.rt_sim hx hk)
    (case usize => exact boxU64_sim hc.rt_sim hx hk)
    (case float => exact boxU64_sim hc.rt_sim hx hk)
    (case uint8 =>
      apply convW_sim 8 64 hx; intro P₁ m₁ m₂ u₁ u₂ hm₁ hm₂ hA₁ hL₁ hu
      apply boxSmall_sim hu; intro P₂ q₁ q₂ r₁ r₂ hq₁ hq₂ hA₂ hL₂ hr
      exact hk P₂ q₁ q₂ r₁ r₂ (Nat.le_trans hm₁ hq₁) (Nat.le_trans hm₂ hq₂)
        (fun h => hA₂ (hA₁ h)) (fun h => hL₂ (hL₁ h)) hr)
    (case uint16 =>
      apply convW_sim 16 64 hx; intro P₁ m₁ m₂ u₁ u₂ hm₁ hm₂ hA₁ hL₁ hu
      apply boxSmall_sim hu; intro P₂ q₁ q₂ r₁ r₂ hq₁ hq₂ hA₂ hL₂ hr
      exact hk P₂ q₁ q₂ r₁ r₂ (Nat.le_trans hm₁ hq₁) (Nat.le_trans hm₂ hq₂)
        (fun h => hA₂ (hA₁ h)) (fun h => hL₂ (hL₁ h)) hr)
    (case uint32 =>
      apply convW_sim 32 64 hx; intro P₁ m₁ m₂ u₁ u₂ hm₁ hm₂ hA₁ hL₁ hu
      apply boxSmall_sim hu; intro P₂ q₁ q₂ r₁ r₂ hq₁ hq₂ hA₂ hL₂ hr
      exact hk P₂ q₁ q₂ r₁ r₂ (Nat.le_trans hm₁ hq₁) (Nat.le_trans hm₂ hq₂)
        (fun h => hA₂ (hA₁ h)) (fun h => hL₂ (hL₁ h)) hr)
    all_goals exact CPS1Sim.pure hx hk
  | unbox x =>
    dsimp only [lowerVal]
    refine lm_reader_sim (cvar_reader hc x) fun ⟨xa₁, _⟩ ⟨xa₂, _⟩ ⟨_, hx⟩ => ?_
    cases ty <;> dsimp only
    (case uint64 => exact loadAt_sim i64 8 hx hk)
    (case usize => exact loadAt_sim i64 8 hx hk)
    (case float => exact loadAt_sim i64 8 hx hk)
    all_goals
      apply lshr64_sim hx (imm64_sim ..); intro P₁ m₁ m₂ u₁ u₂ hm₁ hm₂ hA₁ hL₁ hu
      apply convW_sim 64 _ hu; intro P₂ q₁ q₂ r₁ r₂ hq₁ hq₂ hA₂ hL₂ hr
      exact hk P₂ q₁ q₂ r₁ r₂ (Nat.le_trans hm₁ hq₁) (Nat.le_trans hm₂ hq₂)
        (fun h => hA₂ (hA₁ h)) (fun h => hL₂ (hL₁ h)) hr
  | isShared x =>
    dsimp only [lowerVal]
    refine lm_reader_sim (cvar_reader hc x) fun _ _ ⟨_, hx⟩ => ?_
    apply loadAt_sim i32 0 hx; intro P₁ m₁ m₂ rc₁ rc₂ hm₁ hm₂ hA₁ hL₁ hrc
    apply cmpOp_sim .ne 32 hrc (imm_sim ..); intro P₂ q₁ q₂ b₁ b₂ hq₁ hq₂ hA₂ hL₂ hb
    apply boolToU8_sim hb; intro P₃ u₁ u₂ r₁ r₂ hu₁ hu₂ hA₃ hL₃ hr
    exact hk P₃ u₁ u₂ r₁ r₂ (by omega) (by omega)
      (fun h => hA₃ (hA₂ (hA₁ h))) (fun h => hL₃ (hL₂ (hL₁ h))) hr

@[expose] def isRetVar (x : Nat) : LcCode → Bool
  | .ret (.var y) => x == y
  | _ => false

@[expose] def isFapVal : LcVal → Bool
  | .fap _ _ => true
  | _ => false

@[expose] def mkLetKeepTail (x : Nat) (ty : LcTy) (v : LcVal) (kOrig kOpt : LcCode) : LcCode :=
  if isFapVal v && !isRetVar x kOrig && isRetVar x kOpt then
    .let_ x ty v (.let_ x ty (.box .erased x) kOpt)
  else .let_ x ty v kOpt

private theorem isSelfTail_let_eq (fn : String) (ar x : Nat) (ty : LcTy) (v : LcVal) (k : LcCode) :
    isSelfTail fn ar (.let_ x ty v k) =
      match v with
      | .fap f as => isRetVar x k && (f == fn && as.length == ar)
      | _ => false := by
  cases v <;> try rfl
  cases k with
  | ret a => cases a <;> simp [isSelfTail, isRetVar, Bool.and_assoc]
  | _ => rfl

theorem mkLetKeepTail_isSelfTail (fn : String) (ar x : Nat) (ty : LcTy) (v : LcVal)
    (k₁ k₂ : LcCode) (hret : isRetVar x k₁ = true → k₂ = k₁) :
    isSelfTail fn ar (mkLetKeepTail x ty v k₁ k₂) = isSelfTail fn ar (.let_ x ty v k₁) := by
  dsimp only [mkLetKeepTail]
  by_cases hr1 : isRetVar x k₁ = true
  · rw [hret hr1]; simp [hr1]
  · have hr1f : isRetVar x k₁ = false := Bool.eq_false_iff.mpr hr1
    cases v <;> simp only [isFapVal, hr1f, Bool.not_false, Bool.true_and, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte, isSelfTail_let_eq]
    cases hr2 : isRetVar x k₂ <;>
      simp only [Bool.false_eq_true, ↓reduceIte, isSelfTail_let_eq, hr2, Bool.false_and] <;>
      simp [isRetVar]

theorem mkLetKeepTail_hasSelfTail (fn : String) (ar x : Nat) (ty : LcTy) (v : LcVal)
    (k₁ k₂ : LcCode) (hret : isRetVar x k₁ = true → k₂ = k₁) :
    hasSelfTail fn ar (mkLetKeepTail x ty v k₁ k₂) =
      (isSelfTail fn ar (.let_ x ty v k₁) || hasSelfTail fn ar k₂) := by
  have his := mkLetKeepTail_isSelfTail fn ar x ty v k₁ k₂ hret
  dsimp only [mkLetKeepTail] at his ⊢
  by_cases hg : (isFapVal v && !isRetVar x k₁ && isRetVar x k₂) = true
  · simp only [hg, ↓reduceIte] at his ⊢
    conv => lhs; unfold hasSelfTail
    rw [his]; conv => lhs; arg 2; unfold hasSelfTail
    simp [isSelfTail]
  · simp only [hg, Bool.false_eq_true, ↓reduceIte] at his ⊢
    conv => lhs; unfold hasSelfTail
    rw [his]

private theorem selfTailJump?_of_false (c : LCtx) (code : LcCode)
    (h : isSelfTail c.fn c.params.length code = false) : selfTailJump? c code = none := by
  unfold selfTailJump?; cases code <;> try rfl
  rename_i _ _ v _; cases v <;> try rfl
  cases c.loop? <;> simp [h]

theorem lowerCode_mkLetKeepTail_sim {noPanic : Bool} {d : Bool} {P : EnvPred} {n₁ n₂ : Nat}
    {c₁ c₂ : LCtx} (env : LEnv) (x : Nat) (ty : LcTy) (v : LcVal) (k₁ k₂ : LcCode)
    (hc : LCtxSim d P n₁ n₂ c₁ c₂) (hret : isRetVar x k₁ = true → k₂ = k₁)
    (hdrop : d = true → isSelfTail c₁.fn c₁.params.length (.let_ x ty v k₁) = false)
    (hk : ∀ (P' : EnvPred) (m₁ m₂ : Nat) (c₁' c₂' : LCtx),
      n₁ ≤ m₁ → n₂ ≤ m₂ → c₂'.fn = c₂.fn → c₂'.params = c₂.params →
      LCtxSim d P' m₁ m₂ c₁' c₂' →
      LMSim noPanic P' m₁ m₂ (lowerCode env c₁' k₁) (lowerCode env c₂' k₂)) :
    LMSim noPanic P n₁ n₂
      (lowerCode env c₁ (.let_ x ty v k₁))
      (lowerCode env c₂ (mkLetKeepTail x ty v k₁ k₂)) := by
  by_cases his : isSelfTail c₁.fn c₁.params.length (.let_ x ty v k₁) = true
  · have hr1 : isRetVar x k₁ = true := by
      rw [isSelfTail_let_eq] at his; cases v <;> simp at his; exact his.1
    have hk_eq := hret hr1
    have hmk : mkLetKeepTail x ty v k₁ k₂ = .let_ x ty v k₁ := by
      rw [hk_eq]; simp [mkLetKeepTail, hr1]
    rw [hmk]
    have hd : d = false := by
      cases hd' : d with
      | false => rfl
      | true => rw [hdrop hd'] at his; cases his
    subst hd
    have his₂ : isSelfTail c₂.fn c₂.params.length (.let_ x ty v k₁) = true := by
      rw [← hc.fn_eq, ← hc.params_eq]; exact his
    cases v <;> try (simp [isSelfTail] at his; done)
    rename_i f as
    have hl := hc.loop_sim
    cases hl1 : c₁.loop? <;> cases hl2 : c₂.loop? <;> simp only [hl1, hl2, LoopSim] at hl
    · conv => lhs; unfold lowerCode
      conv => rhs; unfold lowerCode
      simp only [selfTailJump?, hl1, hl2]
      apply lowerVal_sim env ty (.fap f as) hc; intro P' m₁ m₂ r₁ r₂ hm₁ hm₂ hA hL hr
      conv => rhs; rw [← hk_eq]
      exact hk P' m₁ m₂ (c₁.bind x r₁ ty) (c₂.bind x r₂ ty) hm₁ hm₂ rfl rfl
        ((hc.lift hA hL).bind x ty hr)
    · cases hl
    · conv => lhs; unfold lowerCode
      conv => rhs; unfold lowerCode
      simp only [selfTailJump?, hl1, hl2, his, his₂, ↓reduceIte]
      rw [← hc.params_eq]
      refine lm_reader_sim (mapM_arg_reader (as.zip c₁.params) fun p => argAt_reader hc p.1 p.2)
        fun _ _ has => LMSim.jump hl has
  · have his1 : isSelfTail c₁.fn c₁.params.length (.let_ x ty v k₁) = false :=
      Bool.eq_false_iff.mpr his
    have his2 : isSelfTail c₂.fn c₂.params.length (mkLetKeepTail x ty v k₁ k₂) = false := by
      rw [← hc.fn_eq, ← hc.params_eq, mkLetKeepTail_isSelfTail _ _ x ty v k₁ k₂ hret]; exact his1
    conv => lhs; unfold lowerCode
    rw [selfTailJump?_of_false c₁ _ his1]; dsimp only
    by_cases hg : (isFapVal v && !isRetVar x k₁ && isRetVar x k₂) = true
    · have hmk : mkLetKeepTail x ty v k₁ k₂ = .let_ x ty v (.let_ x ty (.box .erased x) k₂) := by
        simp [mkLetKeepTail, hg]
      rw [hmk] at his2 ⊢
      conv => rhs; unfold lowerCode
      rw [selfTailJump?_of_false c₂ _ his2]; dsimp only
      apply lowerVal_sim env ty v hc; intro P' m₁ m₂ r₁ r₂ hm₁ hm₂ hA hL hr
      have hbox : lowerCode env (c₂.bind x r₂ ty) (.let_ x ty (.box .erased x) k₂) =
          lowerCode env ((c₂.bind x r₂ ty).bind x r₂ ty) k₂ := by
        conv => lhs; unfold lowerCode
        simp only [selfTailJump?, lowerVal, LCtx.var, LCtx.bind, List.lookup, beq_self_eq_true,
          pure_bind]
      conv => rhs; rw [hbox]
      exact hk P' m₁ m₂ (c₁.bind x r₁ ty) ((c₂.bind x r₂ ty).bind x r₂ ty) hm₁ hm₂ rfl rfl
        (((hc.lift hA hL).bind x ty hr).bind_dup_right x ty r₁ r₂)
    · have hmk : mkLetKeepTail x ty v k₁ k₂ = .let_ x ty v k₂ := by simp [mkLetKeepTail, hg]
      rw [hmk] at his2 ⊢
      conv => rhs; unfold lowerCode
      rw [selfTailJump?_of_false c₂ _ his2]; dsimp only
      apply lowerVal_sim env ty v hc; intro P' m₁ m₂ r₁ r₂ hm₁ hm₂ hA hL hr
      exact hk P' m₁ m₂ (c₁.bind x r₁ ty) (c₂.bind x r₂ ty) hm₁ hm₂ rfl rfl
        ((hc.lift hA hL).bind x ty hr)

private theorem bindAll_fn_params :
    ∀ (ps : List LcParam) (as : List LArg) (c : LCtx),
      (c.bindAll ps as).fn = c.fn ∧ (c.bindAll ps as).params = c.params
  | [], _, _ => ⟨rfl, rfl⟩
  | _ :: _, [], _ => ⟨rfl, rfl⟩
  | p :: ps, a :: as, c => by
    dsimp only [LCtx.bindAll, List.zip_cons_cons, List.foldl_cons]
    exact bindAll_fn_params ps as (c.bind p.id a p.ty)

private theorem mapM_param_freshVar_eq :
    ∀ (ps : List LcParam),
      (ps.mapM fun p => freshVar p.ty.toTTy) = (ps.map (·.ty.toTTy)).mapM freshVar
  | [] => rfl
  | p :: ps => by simp only [List.map_cons, List.mapM_cons, mapM_param_freshVar_eq ps]

private theorem mapM_param_freshVar_run (ps : List LcParam) (n : Nat) :
    (ps.mapM fun p => freshVar p.ty.toTTy).run n =
      .ok (mkFreshVars (ps.map (·.ty.toTTy)) n, n + (ps.map (·.ty.toTTy)).length) := by
  rw [mapM_param_freshVar_eq]; exact mapM_freshVar_run _ n

theorem lowerCode_jp_sim {noPanic : Bool} {d : Bool} {P : EnvPred} {n₁ n₂ : Nat}
    {c₁ c₂ : LCtx} (env : LEnv) (j : Nat) (ps : List LcParam) (b₁ b₂ k₁ k₂ : LcCode)
    (hc : LCtxSim d P n₁ n₂ c₁ c₂)
    (hb : ∀ (P' : EnvPred) (m₁ m₂ : Nat) (c₁' c₂' : LCtx),
      n₁ ≤ m₁ → n₂ ≤ m₂ → c₂'.fn = c₂.fn → c₂'.params = c₂.params →
      LCtxSim d P' m₁ m₂ c₁' c₂' →
      LMSim noPanic P' m₁ m₂ (lowerCode env c₁' b₁) (lowerCode env c₂' b₂))
    (hk : ∀ (P' : EnvPred) (m₁ m₂ : Nat) (c₁' c₂' : LCtx),
      n₁ ≤ m₁ → n₂ ≤ m₂ → c₂'.fn = c₂.fn → c₂'.params = c₂.params →
      LCtxSim d P' m₁ m₂ c₁' c₂' →
      LMSim noPanic P' m₁ m₂ (lowerCode env c₁' k₁) (lowerCode env c₂' k₂)) :
    LMSim noPanic P n₁ n₂
      (lowerCode env c₁ (.jp j ps b₁ k₁))
      (lowerCode env c₂ (.jp j ps b₂ k₂)) := by
  intro n₁' e₁ h; conv at h => lhs; unfold lowerCode
  conv => rhs; arg 1; unfold lowerCode
  let ts := ps.map (·.ty.toTTy)
  rw [lm_bind_run] at h; rcases h with ⟨lbl₁, s₁, hlbl₁, h1⟩
  rw [fresh_run, Except.ok.injEq, Prod.mk.injEq] at hlbl₁; rcases hlbl₁ with ⟨rfl, rfl⟩
  rw [lm_bind_run] at h1; rcases h1 with ⟨pvs₁, m₁, hpvs₁, h2⟩
  rw [mapM_param_freshVar_run, Except.ok.injEq, Prod.mk.injEq] at hpvs₁
  rcases hpvs₁ with ⟨rfl, rfl⟩
  rw [lm_bind_run] at h2; rcases h2 with ⟨eb₁, q₁, heb₁, h3⟩
  rw [lm_bind_run] at h3; rcases h3 with ⟨ek₁, r₁, hek₁, hpure⟩
  rw [lm_pure_run, Except.ok.injEq, Prod.mk.injEq] at hpure; rcases hpure with ⟨rfl, rfl⟩
  let Pl := P.pushLbl n₁ n₂ ts; let Pb := Pl.pushVars (n₁ + 1) (n₂ + 1) ts
  have hcJp := hc.pushJp j ps
  have hcBody := (hcJp.lift (P' := Pb) (m₁ := n₁ + 1 + ts.length) (m₂ := n₂ + 1 + ts.length)
    (fun h => h.pushVars_old) (fun h => h.pushVars_old)).bindAll ps
    (ArgSim.pushVars_new Pl ts (n₁ + 1) (n₂ + 1))
  have hfp := bindAll_fn_params ps ((mkFreshVars ts (n₂ + 1)).map vArg)
    { c₂ with jps := (j, n₂, ps.map (·.ty)) :: c₂.jps }
  obtain ⟨hq₁, eb₂, q₂, heb₂, hq₂, hwpB⟩ :=
    hb Pb (n₁ + 1 + ts.length) (n₂ + 1 + ts.length) _ _ (by omega) (by omega) hfp.1 hfp.2
      hcBody heb₁
  have hle₁ : n₁ + 1 ≤ q₁ := by omega
  have hle₂ : n₂ + 1 ≤ q₂ := by omega
  have hcK := hcJp.lift (P' := Pl) (m₁ := q₁) (m₂ := q₂)
    (fun h => h.mono hle₁ hle₂ fun _ _ _ _ hp => hp)
    (fun h => h.mono hle₁ hle₂ fun _ _ _ _ hp => hp)
  obtain ⟨hr₁, ek₂, r₂, hek₂, hr₂, hwpK⟩ :=
    hk Pl q₁ q₂
      { c₁ with jps := (j, n₁, ps.map (·.ty)) :: c₁.jps }
      { c₂ with jps := (j, n₂, ps.map (·.ty)) :: c₂.jps }
      (by omega) (by omega) rfl rfl hcK hek₁
  refine ⟨by omega, .group [(n₂, mkFreshVars ts (n₂ + 1), eb₂)] ek₂, r₂, ?_, by omega, ?_⟩
  · rw [lm_bind_run]; refine ⟨n₂, n₂ + 1, rfl, ?_⟩
    rw [lm_bind_run]; refine ⟨mkFreshVars ts (n₂ + 1), n₂ + 1 + ts.length,
      mapM_param_freshVar_run ps (n₂ + 1), ?_⟩
    rw [lm_bind_run]; refine ⟨eb₂, q₂, heb₂, ?_⟩
    rw [lm_bind_run]; exact ⟨ek₂, r₂, hek₂, rfl⟩
  · intro Γ _ Q X ρ₁ J₁ ρ₂ J₂ m hnp hp hwp
    exact group1_wp_sim (mkFreshVars_map_ty ts (n₁ + 1)) (mkFreshVars_map_ty ts (n₂ + 1))
      (fun xs m' K₂ hwb₁ =>
        hwpB Γ Q X (ρ₁.bind (mkFreshVars ts (n₁ + 1)) ts xs) (J₁.set n₁ ts K₂)
          (ρ₂.bind (mkFreshVars ts (n₂ + 1)) ts xs) (J₂.set n₂ ts K₂) m' hnp
          ⟨ρ₁, ρ₂, xs, ⟨J₁, J₂, K₂, hp, rfl, rfl⟩, rfl, rfl⟩ hwb₁)
      (fun K₂ hwk₁ =>
        hwpK Γ Q X ρ₁ (J₁.set n₁ ts K₂) ρ₂ (J₂.set n₂ ts K₂) m hnp
          ⟨J₁, J₂, K₂, hp, rfl, rfl⟩ hwk₁) hwp

theorem lowerCode_jmp_sim {noPanic : Bool} {d : Bool} {P : EnvPred} {n₁ n₂ : Nat}
    {c₁ c₂ : LCtx} (env : LEnv) (j : Nat) (as : List LcArg) (hc : LCtxSim d P n₁ n₂ c₁ c₂) :
    LMSim noPanic P n₁ n₂ (lowerCode env c₁ (.jmp j as)) (lowerCode env c₂ (.jmp j as)) := by
  unfold lowerCode
  cases h1 : c₁.jps.lookup j with
  | none => dsimp only; exact LMSim.lfail _ _
  | some p =>
    rcases p with ⟨l₁, ts⟩
    obtain ⟨l₂, h2, hl⟩ := hc.jps_sim j l₁ ts h1; rw [h2]; dsimp only
    by_cases har : (as.length != ts.length) = true
    · simp only [har, ↓reduceIte]; exact LMSim.lfail _ _
    · simp only [har, Bool.false_eq_true, ↓reduceIte]
      refine lm_reader_sim (mapM_arg_reader (as.zip ts) fun (a, t) => argAt_reader hc a t)
        fun _ _ has => LMSim.jump hl has

theorem lowerCode_ret_sim {noPanic : Bool} {d : Bool} {P : EnvPred} {n₁ n₂ : Nat}
    {c₁ c₂ : LCtx} (env : LEnv) (a : LcArg) (hc : LCtxSim d P n₁ n₂ c₁ c₂) :
    LMSim noPanic P n₁ n₂ (lowerCode env c₁ (.ret a)) (lowerCode env c₂ (.ret a)) := by
  unfold lowerCode; rw [← hc.ret_eq]
  exact lm_reader_sim (argAt_reader hc a c₁.retTy) fun _ _ ha => LMSim.ret (ArgsSim.one ha)

theorem lowerCode_unreach_sim {noPanic : Bool} {d : Bool} {P : EnvPred} {n₁ n₂ : Nat}
    {c₁ c₂ : LCtx} (env : LEnv) (hc : LCtxSim d P n₁ n₂ c₁ c₂) :
    LMSim noPanic P n₁ n₂ (lowerCode env c₁ .unreach) (lowerCode env c₂ .unreach) := by
  unfold lowerCode; exact LMSim.exit (ArgsSim.two hc.rt_sim (imm64_sim ..))

abbrev Cont0Sim (noPanic : Bool) (P : EnvPred) (n₁ n₂ : Nat) (a₁ a₂ : LM LExpr) : Prop :=
  ∀ (P' : EnvPred) (m₁ m₂ : Nat), n₁ ≤ m₁ → n₂ ≤ m₂ →
    (∀ {a b}, ArgSim P n₁ n₂ a b → ArgSim P' m₁ m₂ a b) →
    (∀ {ts a b}, LblSim P n₁ n₂ ts a b → LblSim P' m₁ m₂ ts a b) →
    LMSim noPanic P' m₁ m₂ a₁ a₂

theorem lowerCode_oset_sim {noPanic d : Bool} {P : EnvPred} {n₁ n₂ : Nat} {c₁ c₂ : LCtx}
    (env : LEnv) (x i : Nat) (y : LcArg) (k₁ k₂ : LcCode) (hc : LCtxSim d P n₁ n₂ c₁ c₂)
    (hk : Cont0Sim noPanic P n₁ n₂ (lowerCode env c₁ k₁) (lowerCode env c₂ k₂)) :
    LMSim noPanic P n₁ n₂
      (lowerCode env c₁ (.oset x i y k₁)) (lowerCode env c₂ (.oset x i y k₂)) := by
  conv => lhs; unfold lowerCode
  conv => rhs; unfold lowerCode
  exact lm_reader_sim (cvar_reader hc x) fun _ _ ⟨_, hx⟩ =>
    lm_reader_sim (argAt_reader hc y .tobject) fun _ _ hy => storeAt_sim i64 (8 + 8 * i) hy hx hk

theorem lowerCode_uset_sim {noPanic d : Bool} {P : EnvPred} {n₁ n₂ : Nat} {c₁ c₂ : LCtx}
    (env : LEnv) (x i y : Nat) (k₁ k₂ : LcCode) (hc : LCtxSim d P n₁ n₂ c₁ c₂)
    (hk : Cont0Sim noPanic P n₁ n₂ (lowerCode env c₁ k₁) (lowerCode env c₂ k₂)) :
    LMSim noPanic P n₁ n₂
      (lowerCode env c₁ (.uset x i y k₁)) (lowerCode env c₂ (.uset x i y k₂)) := by
  conv => lhs; unfold lowerCode
  conv => rhs; unfold lowerCode
  exact lm_reader_sim (cvar_reader hc y) fun _ _ ⟨_, hy⟩ =>
    lm_reader_sim (cvar_reader hc x) fun _ _ ⟨_, hx⟩ => storeAt_sim i64 (8 + 8 * i) hy hx hk

theorem lowerCode_sset_sim {noPanic d : Bool} {P : EnvPred} {n₁ n₂ : Nat} {c₁ c₂ : LCtx}
    (env : LEnv) (x n off y : Nat) (ty : LcTy) (k₁ k₂ : LcCode) (hc : LCtxSim d P n₁ n₂ c₁ c₂)
    (hk : Cont0Sim noPanic P n₁ n₂ (lowerCode env c₁ k₁) (lowerCode env c₂ k₂)) :
    LMSim noPanic P n₁ n₂
      (lowerCode env c₁ (.sset x n off y ty k₁)) (lowerCode env c₂ (.sset x n off y ty k₂)) := by
  conv => lhs; unfold lowerCode
  conv => rhs; unfold lowerCode
  exact lm_reader_sim (argAt_reader hc (.var y) ty) fun _ _ hy =>
    lm_reader_sim (cvar_reader hc x) fun _ _ ⟨_, hx⟩ =>
      storeAt_sim ty.toTTy (8 + 8 * n + off) hy hx hk

theorem lowerCode_setTag_sim {noPanic d : Bool} {P : EnvPred} {n₁ n₂ : Nat} {c₁ c₂ : LCtx}
    (env : LEnv) (x cidx : Nat) (k₁ k₂ : LcCode) (hc : LCtxSim d P n₁ n₂ c₁ c₂)
    (hk : Cont0Sim noPanic P n₁ n₂ (lowerCode env c₁ k₁) (lowerCode env c₂ k₂)) :
    LMSim noPanic P n₁ n₂
      (lowerCode env c₁ (.setTag x cidx k₁)) (lowerCode env c₂ (.setTag x cidx k₂)) := by
  conv => lhs; unfold lowerCode
  conv => rhs; unfold lowerCode
  exact lm_reader_sim (cvar_reader hc x) fun _ _ ⟨_, hx⟩ => storeAt_sim i8 7 (imm_sim ..) hx hk

theorem lowerCode_inc_sim {noPanic d : Bool} {P : EnvPred} {n₁ n₂ : Nat} {c₁ c₂ : LCtx}
    (env : LEnv) (x n : Nat) (chk : Bool) (k₁ k₂ : LcCode) (hc : LCtxSim d P n₁ n₂ c₁ c₂)
    (hk : Cont0Sim noPanic P n₁ n₂ (lowerCode env c₁ k₁) (lowerCode env c₂ k₂)) :
    LMSim noPanic P n₁ n₂
      (lowerCode env c₁ (.inc x n chk k₁)) (lowerCode env c₂ (.inc x n chk k₂)) := by
  conv => lhs; unfold lowerCode
  conv => rhs; unfold lowerCode
  refine lm_reader_sim (cvar_reader hc x) fun ⟨_, xt₁⟩ ⟨_, xt₂⟩ ⟨ht, hx⟩ => ?_
  dsimp only at ht hx; subst ht; exact emitInc_sim xt₁ n chk hx hk

theorem lowerCode_dec_sim {noPanic d : Bool} {P : EnvPred} {n₁ n₂ : Nat} {c₁ c₂ : LCtx}
    (env : LEnv) (x n : Nat) (chk : Bool) (k₁ k₂ : LcCode) (hc : LCtxSim d P n₁ n₂ c₁ c₂)
    (hk : Cont0Sim noPanic P n₁ n₂ (lowerCode env c₁ k₁) (lowerCode env c₂ k₂)) :
    LMSim noPanic P n₁ n₂
      (lowerCode env c₁ (.dec x n chk k₁)) (lowerCode env c₂ (.dec x n chk k₂)) := by
  conv => lhs; unfold lowerCode
  conv => rhs; unfold lowerCode
  refine lm_reader_sim (cvar_reader hc x) fun ⟨_, xt₁⟩ ⟨_, xt₂⟩ ⟨ht, hx⟩ => ?_
  dsimp only at ht hx; subst ht; exact emitDec_sim xt₁ chk n hc.rt_sim hx hk

theorem lowerCode_del_sim {noPanic d : Bool} {P : EnvPred} {n₁ n₂ : Nat} {c₁ c₂ : LCtx}
    (env : LEnv) (x : Nat) (k₁ k₂ : LcCode) (hc : LCtxSim d P n₁ n₂ c₁ c₂)
    (hk : Cont0Sim noPanic P n₁ n₂ (lowerCode env c₁ k₁) (lowerCode env c₂ k₂)) :
    LMSim noPanic P n₁ n₂ (lowerCode env c₁ (.del x k₁)) (lowerCode env c₂ (.del x k₂)) := by
  conv => lhs; unfold lowerCode
  conv => rhs; unfold lowerCode
  exact lm_reader_sim (cvar_reader hc x) fun _ _ ⟨_, hx⟩ =>
    call0_sim "lcnf_free_obj" [i64, i64] (ArgsSim.two hc.rt_sim hx) hk

/-! ### `dispatchAlts` & `lowerCases` Congruence and Collapse Simulations -/

@[expose] def AltsSim (noPanic : Bool) (P : EnvPred) (n₁ n₂ : Nat) :
    List (LcPat × LM LExpr) → List (LcPat × LM LExpr) → Prop
  | [], [] => True
  | (p₁, b₁) :: r₁, (p₂, b₂) :: r₂ =>
    p₁ = p₂ ∧
    (∀ (P' : EnvPred) (m₁ m₂ : Nat), n₁ ≤ m₁ → n₂ ≤ m₂ →
      (∀ {a b}, ArgSim P n₁ n₂ a b → ArgSim P' m₁ m₂ a b) →
      (∀ {ts a b}, LblSim P n₁ n₂ ts a b → LblSim P' m₁ m₂ ts a b) →
      LMSim noPanic P' m₁ m₂ b₁ b₂) ∧
    AltsSim noPanic P n₁ n₂ r₁ r₂
  | _, _ => False

theorem AltsSim.lift {noPanic : Bool} {P P' : EnvPred} {n₁ m₁ n₂ m₂ : Nat}
    (hm₁ : n₁ ≤ m₁) (hm₂ : n₂ ≤ m₂)
    (hA : ∀ {a b}, ArgSim P n₁ n₂ a b → ArgSim P' m₁ m₂ a b)
    (hL : ∀ {ts a b}, LblSim P n₁ n₂ ts a b → LblSim P' m₁ m₂ ts a b) :
    ∀ {as₁ as₂}, AltsSim noPanic P n₁ n₂ as₁ as₂ → AltsSim noPanic P' m₁ m₂ as₁ as₂
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨hp, hb, hr⟩ =>
    ⟨hp, fun P'' q₁ q₂ hq₁ hq₂ hA' hL' =>
      hb P'' q₁ q₂ (Nat.le_trans hm₁ hq₁) (Nat.le_trans hm₂ hq₂)
        (fun h => hA' (hA h)) (fun h => hL' (hL h)),
     AltsSim.lift hm₁ hm₂ hA hL hr⟩
  | [], _ :: _, h | _ :: _, [], h => False.elim h

theorem AltsSim.filter {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat} (f : LcPat → Bool) :
    ∀ {as₁ as₂}, AltsSim noPanic P n₁ n₂ as₁ as₂ →
      AltsSim noPanic P n₁ n₂ (as₁.filter fun p => f p.1) (as₂.filter fun p => f p.1)
  | [], [], _ => trivial
  | (p₁, _) :: _, (_, _) :: _, ⟨rfl, hb, hr⟩ => by
    dsimp only [List.filter]
    cases f p₁
    · exact AltsSim.filter f hr
    · exact ⟨rfl, hb, AltsSim.filter f hr⟩
  | [], _ :: _, h | _ :: _, [], h => False.elim h

theorem AltsSim.append {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat} :
    ∀ {xs₁ xs₂ ys₁ ys₂},
      AltsSim noPanic P n₁ n₂ xs₁ xs₂ → AltsSim noPanic P n₁ n₂ ys₁ ys₂ →
      AltsSim noPanic P n₁ n₂ (xs₁ ++ ys₁) (xs₂ ++ ys₂)
  | [], [], _, _, _, hy => hy
  | _ :: _, _ :: _, _, _, ⟨hp, hb, hx⟩, hy => ⟨hp, hb, AltsSim.append hx hy⟩
  | [], _ :: _, _, _, h, _ | _ :: _, [], _, _, h, _ => False.elim h

theorem dispatchAlts_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat} {tag₁ tag₂ : LArg} (w : Nat) :
    ∀ {as₁ as₂ : List (LcPat × LM LExpr)},
      ArgSim P n₁ n₂ tag₁ tag₂ → AltsSim noPanic P n₁ n₂ as₁ as₂ →
      LMSim noPanic P n₁ n₂ (dispatchAlts tag₁ w as₁) (dispatchAlts tag₂ w as₂)
  | [], [], _, _ => LMSim.hlt
  | [(_, b₁)], [(_, b₂)], _, ⟨_, hb, _⟩ =>
    hb P n₁ n₂ (Nat.le_refl _) (Nat.le_refl _) (fun h => h) (fun h => h)
  | (p₁, b₁) :: q₁ :: r₁, (_, b₂) :: q₂ :: r₂, htag, ⟨rfl, hb, hqr⟩ => by
    cases p₁ with
    | dflt =>
      dsimp only [dispatchAlts]
      exact hb P n₁ n₂ (Nat.le_refl _) (Nat.le_refl _) (fun h => h) (fun h => h)
    | ctor ci ps =>
      dsimp only [dispatchAlts]
      apply cmpOp_sim .eq w htag (imm_sim ..); intro P₁ m₁ m₂ e₁ e₂ hm₁ hm₂ hA₁ hL₁ he
      apply LMSim.bind_jnz he
      · exact hb P₁ m₁ m₂ hm₁ hm₂ hA₁ hL₁
      · intro u₁ u₂ hu₁ hu₂
        exact dispatchAlts_sim w
          ((hA₁ htag).mono hu₁ hu₂ fun _ _ _ _ hp => hp)
          (hqr.lift (Nat.le_trans hm₁ hu₁) (Nat.le_trans hm₂ hu₂)
            (fun h => (hA₁ h).mono hu₁ hu₂ fun _ _ _ _ hp => hp)
            (fun h => (hL₁ h).mono hu₁ hu₂ fun _ _ _ _ hp => hp))
  | [], _ :: _, _, h | _ :: _, [], _, h
  | [_], _ :: _ :: _, _, ⟨_, _, h⟩ | _ :: _ :: _, [_], _, ⟨_, _, h⟩ => False.elim h

@[expose] def isCtorPat : LcPat → Bool
  | .ctor _ _ => true
  | .dflt => false

theorem lowerCases_body_sim {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat}
    {xa₁ xa₂ : LArg} (xt : LcTy) {s₁ s₂ : List (LcPat × LM LExpr)}
    (hx : ArgSim P n₁ n₂ xa₁ xa₂)
    (hdisp : ∀ (P' : EnvPred) (m₁ m₂ : Nat) (t₁ t₂ : LArg) (w : Nat),
      n₁ ≤ m₁ → n₂ ≤ m₂ →
      (∀ {a b}, ArgSim P n₁ n₂ a b → ArgSim P' m₁ m₂ a b) →
      (∀ {ts a b}, LblSim P n₁ n₂ ts a b → LblSim P' m₁ m₂ ts a b) →
      ArgSim P' m₁ m₂ t₁ t₂ →
      LMSim noPanic P' m₁ m₂ (dispatchAlts t₁ w s₁) (dispatchAlts t₂ w s₂)) :
    LMSim noPanic P n₁ n₂
      (if xt.isScalar then dispatchAlts xa₁ xt.width s₁
       else if xt == .object then loadAt i8 xa₁ 7 fun t => dispatchAlts t 8 s₁
       else if xt == .tagged then lshr64 xa₁ (imm64 1) fun t => dispatchAlts t 64 s₁
       else isScalarObj xa₁ fun s =>
         withJoin1 i64 (fun t => dispatchAlts t 64 s₁) fun j => do
           let ptr ← loadAt i8 xa₁ 7 fun t8 => convW 8 64 t8 fun t => pure (j t)
           let sc ← lshr64 xa₁ (imm64 1) fun t => pure (j t)
           pure (.jnz s sc ptr))
      (if xt.isScalar then dispatchAlts xa₂ xt.width s₂
       else if xt == .object then loadAt i8 xa₂ 7 fun t => dispatchAlts t 8 s₂
       else if xt == .tagged then lshr64 xa₂ (imm64 1) fun t => dispatchAlts t 64 s₂
       else isScalarObj xa₂ fun s =>
         withJoin1 i64 (fun t => dispatchAlts t 64 s₂) fun j => do
           let ptr ← loadAt i8 xa₂ 7 fun t8 => convW 8 64 t8 fun t => pure (j t)
           let sc ← lshr64 xa₂ (imm64 1) fun t => pure (j t)
           pure (.jnz s sc ptr)) := by
  by_cases h1 : xt.isScalar = true
  · simp only [h1, ↓reduceIte]
    exact hdisp P n₁ n₂ xa₁ xa₂ xt.width (Nat.le_refl _) (Nat.le_refl _)
      (fun h => h) (fun h => h) hx
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : (xt == .object) = true
    · simp only [h2, ↓reduceIte]
      exact loadAt_sim i8 7 hx fun P' m₁ m₂ t₁ t₂ hm₁ hm₂ hA hL ht =>
        hdisp P' m₁ m₂ t₁ t₂ 8 hm₁ hm₂ hA hL ht
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      by_cases h3 : (xt == .tagged) = true
      · simp only [h3, ↓reduceIte]
        exact lshr64_sim hx (imm64_sim ..) fun P' m₁ m₂ t₁ t₂ hm₁ hm₂ hA hL ht =>
          hdisp P' m₁ m₂ t₁ t₂ 64 hm₁ hm₂ hA hL ht
      · simp only [h3, Bool.false_eq_true, ↓reduceIte]
        apply isScalarObj_sim hx; intro P₁ m₁ m₂ sc₁ sc₂ hm₁ hm₂ hA₁ hL₁ hsc
        refine withJoin1_sim i64 (fun P₂ q₁ q₂ l₁ l₂ _ _ hA₂ _ hl => ?_)
          (fun P₂ q₁ q₂ t₁ t₂ hq₁ hq₂ hA₂ hL₂ ht =>
            hdisp P₂ q₁ q₂ t₁ t₂ 64 (Nat.le_trans hm₁ hq₁) (Nat.le_trans hm₂ hq₂)
              (fun h => hA₂ (hA₁ h)) (fun h => hL₂ (hL₁ h)) ht)
        apply LMSim.bind_jnz_swap (hA₂ hsc)
        · apply loadAt_sim i8 7 (hA₂ (hA₁ hx)); intro _ _ _ t8₁ t8₂ _ _ _ hL₃ ht8
          apply convW_sim 8 64 ht8; intro _ _ _ t₁ t₂ _ _ _ hL₄ ht
          exact LMSim.jump (hL₄ (hL₃ hl)) (ArgsSim.one ht)
        · intro u₁ u₂ hu₁ hu₂
          have hx' := (hA₂ (hA₁ hx)).mono hu₁ hu₂ fun _ _ _ _ hp => hp
          have hl' := hl.mono hu₁ hu₂ fun _ _ _ _ hp => hp
          apply lshr64_sim hx' (imm64_sim ..); intro _ _ _ t₁ t₂ _ _ _ hL₃ ht
          exact LMSim.jump (hL₃ hl') (ArgsSim.one ht)

theorem LMSim.congr {noPanic : Bool} {P : EnvPred} {n₁ n₂ : Nat}
    {a₁ a₁' a₂ a₂' : LM LExpr} (h₁ : a₁ = a₁') (h₂ : a₂ = a₂')
    (h : LMSim noPanic P n₁ n₂ a₁' a₂') : LMSim noPanic P n₁ n₂ a₁ a₂ := h₁ ▸ h₂ ▸ h

private theorem lowerCases_match1_eq (p : LcPat × LM LExpr) :
    lowerCases.match_1 (fun _ => Bool) p (fun _ _ _ => true) (fun _ => false) = isCtorPat p.1 := by
  rcases p with ⟨pat, _⟩; cases pat <;> rfl

private theorem lowerCases_match4_eq (p : LcPat × LM LExpr) :
    lowerCases.match_4 (fun _ => Bool) p (fun _ => true) (fun _ => false) = !isCtorPat p.1 := by
  rcases p with ⟨pat, _⟩; cases pat <;> rfl

@[expose] def lowerCasesBody (xa : LArg) (xt : LcTy) (sorted : List (LcPat × LM LExpr)) :
    LM LExpr :=
  match sorted with
  | [] => pure LExpr.hlt
  | [(_, b)] => b
  | sorted =>
    if xt.isScalar then dispatchAlts xa xt.width sorted
    else if xt == LcTy.object then loadAt i8 xa 7 fun t => dispatchAlts t 8 sorted
    else if xt == LcTy.tagged then lshr64 xa (imm64 1) fun t => dispatchAlts t 64 sorted
    else isScalarObj xa fun s =>
      withJoin1 i64 (fun t => dispatchAlts t 64 sorted) fun j => do
        let ptr ← loadAt i8 xa 7 fun t8 => convW 8 64 t8 fun t => pure (j t)
        let sc ← lshr64 xa (imm64 1) fun t => pure (j t)
        pure (LExpr.jnz s sc ptr)

theorem lowerCases_eq (c : LCtx) (x : Nat) (alts : List (LcPat × LM LExpr)) :
    lowerCases c x alts = (c.var x >>= fun (xa, xt) =>
      lowerCasesBody xa xt
        ((alts.filter fun p => isCtorPat p.1) ++ (alts.filter fun p => !isCtorPat p.1))) := by
  unfold lowerCases lowerCasesBody; congr 1; funext ⟨xa, xt⟩
  dsimp only; simp only [lowerCases_match1_eq, lowerCases_match4_eq]
  rcases (alts.filter fun p => isCtorPat p.1) ++ (alts.filter fun p => !isCtorPat p.1) with
    _ | ⟨⟨_, _⟩, _ | ⟨_, _⟩⟩ <;> rfl

theorem lowerCases_sim {noPanic : Bool} {d : Bool} {P : EnvPred} {n₁ n₂ : Nat} {c₁ c₂ : LCtx}
    (x : Nat) {alts₁ alts₂ : List (LcPat × LM LExpr)}
    (hc : LCtxSim d P n₁ n₂ c₁ c₂) (halts : AltsSim noPanic P n₁ n₂ alts₁ alts₂) :
    LMSim noPanic P n₁ n₂ (lowerCases c₁ x alts₁) (lowerCases c₂ x alts₂) := by
  rw [lowerCases_eq, lowerCases_eq]
  apply lm_reader_sim (cvar_reader hc x); intro p₁ p₂ hp
  rcases p₁ with ⟨xa₁, xt₁⟩; rcases p₂ with ⟨xa₂, xt₂⟩; rcases hp with ⟨ht, hx⟩
  dsimp only at ht hx ⊢; subst ht
  have hsort : AltsSim noPanic P n₁ n₂
      ((alts₁.filter fun p => isCtorPat p.1) ++ (alts₁.filter fun p => !isCtorPat p.1))
      ((alts₂.filter fun p => isCtorPat p.1) ++ (alts₂.filter fun p => !isCtorPat p.1)) :=
    AltsSim.append (halts.filter isCtorPat) (halts.filter fun p => !isCtorPat p)
  intro n₁' e₁ hrun
  rcases h1 : (alts₁.filter fun p => isCtorPat p.1) ++ (alts₁.filter fun p => !isCtorPat p.1) with
    _ | ⟨⟨p₁, a₁⟩, _ | ⟨b₁, r₁⟩⟩ <;>
  rcases h2 : (alts₂.filter fun p => isCtorPat p.1) ++ (alts₂.filter fun p => !isCtorPat p.1) with
    _ | ⟨⟨p₂, a₂⟩, _ | ⟨b₂, r₂⟩⟩ <;>
  rw [h1, h2] at hsort <;> rw [h1] at hrun <;> dsimp only [lowerCasesBody] at hrun ⊢
  · exact LMSim.hlt hrun
  · exact False.elim hsort
  · exact False.elim hsort
  · exact False.elim hsort
  · exact hsort.2.1 P n₁ n₂ (Nat.le_refl _) (Nat.le_refl _) (fun h => h) (fun h => h) hrun
  · exact False.elim hsort.2.2
  · exact False.elim hsort
  · exact False.elim hsort.2.2
  · exact lowerCases_body_sim xt₁ hx (fun P' m₁ m₂ t₁ t₂ w hm₁ hm₂ hA hL ht =>
      dispatchAlts_sim w ht (hsort.lift hm₁ hm₂ hA hL)) hrun

/-- Equality environment predicate for top-level single-context soundness. -/
@[expose] def EqEnv : EnvPred := fun ρ₁ J₁ ρ₂ J₂ => ρ₁ = ρ₂ ∧ J₁ = J₂

/-- Well-scopedness of `c : LCtx` below fresh-ID counter `n`. -/
@[expose] def LCtxWf (c : LCtx) (n : Nat) : Prop :=
  argIdsBelow c.rt n ∧
  (∀ x a t, c.vars.lookup x = some (a, t) → argIdsBelow a n) ∧
  (∀ j l ts, c.jps.lookup j = some (l, ts) → l < n) ∧
  (∀ l, c.loop? = some l → l < n)

theorem LCtxWf.toSim {c : LCtx} {n : Nat} (h : LCtxWf c n) : LCtxSim false EqEnv n n c c :=
  { fn_eq := rfl, ret_eq := rfl, params_eq := rfl
    rt_sim := ⟨h.1, h.1, rfl, fun _ _ _ _ hp _ => by rw [hp.1]⟩
    vars_sim := fun x a t hlu =>
      ⟨a, hlu, h.2.1 x a t hlu, h.2.1 x a t hlu, rfl, fun _ _ _ _ hp _ => by rw [hp.1]⟩
    jps_sim := fun j l ts hlu =>
      ⟨l, hlu, h.2.2.1 j l ts hlu, h.2.2.1 j l ts hlu,
       fun _ _ _ _ hp k hk => ⟨k, by rw [← hp.2]; exact hk, fun _ _ h => h⟩⟩
    loop_sim := by
      cases hl : c.loop? with
      | none => trivial
      | some l =>
        exact ⟨h.2.2.2 l hl, h.2.2.2 l hl,
          fun _ _ _ _ hp k hk => ⟨k, by rw [← hp.2]; exact hk, fun _ _ h => h⟩⟩ }

/-- Bridge `Lower1.finishFn` to `Func.wp` of the lowered `TFlatFn` via `TFlatFn.wp_of_lExpr`. -/
theorem finishFn_wp_of_lExpr {name : Sym} {ps : List LVar} {ret : Ty} {body : LExpr}
    {fn : Frontend.C0.TFlatFn} (hfin : finishFn name ps ret body = .ok fn) :
    ∃ tf : TFlat [ret],
      fn = { name, as := ps.map (·.ty), rs := [ret], flat := tf } ∧
      ∀ (Γ : Env) (xs : Tup Val (ps.map (·.ty))) (m : Mem 64) (Q : Post [ret]) (X : XPost),
        LExpr.wp Γ Q X body (VEnv.empty.bind ps (ps.map (·.ty)) xs) JEnv.empty m →
        Func.wp Γ
          ({ name, as := ps.map (·.ty), rs := [ret], flat := tf } : Frontend.C0.TFlatFn).toFn.body
          xs m Q X := by
  dsimp only [finishFn, Bind.bind, Except.bind] at hfin
  cases hflat : Frontend.C0.lExprToTFlat (({} : LFlatCtx).pushVars ps) [ret] body with
  | error _ => rw [hflat] at hfin; cases hfin
  | ok tf =>
    rw [hflat] at hfin; dsimp only at hfin
    split at hfin
    · simp only [Pure.pure, Except.pure, Except.ok.injEq] at hfin
      exact ⟨tf, hfin.symm, fun Γ xs m Q X hwp =>
        Frontend.C0.TFlatFn.wp_of_lExpr hflat Γ xs m Q X hwp⟩
    · cases hfin

end LeanQbe.T.LeanLCNF.Passes.Control
