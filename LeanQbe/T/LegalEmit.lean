module

public import LeanQbe.T.LegalBaseLemmas
public import LeanQbe.T.Module

/-!
# Bundled straight-line legalizer combinators (`Emit`, `LegalEmitSpec`, `PhoasEmit*Spec`)

Provides a 7-constructor typed DAG/CPS builder `Emit inTys outTy` (plus private multi-output
`EmitN inTys outTys`) whose `.run` compiles *definitionally* (`rfl`) to `LeanQbe.T.Expr V L rs`
while verifying `isLegal`, `Wf`, `wp`, and `callsOk` in a single structural induction:

* Master theorems: `Emit.run_isLegal`, `Emit.run_wf`, `Emit.wp_mono`, `Emit.run_wp`,
  `Emit.run_callsOk`, and `Emit.bundle` / `Emit.bundlePure` returning 4-in-1 `LegalEmitSpec`.
* Definitional bridges (`*_eq_emit*`) and `LegalEmitSpec` bundles for the 6 `LegalBase`
  builders (`emitBoolCmp`, `emitBoolSelect`, `emitMaskToN`, `emitSextToW`, `emitTernlogBool`,
  `emitTernlogBits`).
* PHOAS-indexed 4-in-1 bundles (`PhoasEmitSpec`, `PhoasEmitNSpec`) hiding internal `Emit`/`EmitN`
  ASTs from downstream public `.olean` files for `emitCountModMul`, 128-bit lane/byte pack/unpack,
  `scalarBlendw*`, SHA-256 scalar round/msg builders, float-bitcast wrappers, `legalPcmpMaskBits`,
  and `scalarPermdOne` / 8-lane `permd`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T

/-! ## 1. Seven-constructor `Emit` DAG and single-induction 4-in-1 `LegalEmitSpec` bundle -/

/-- Typed straight-line legalizer DAG parameterized by input context `inTys`. -/
inductive Emit : List Ty → Ty → Type where
  | arg  {inTys : List Ty} {t : Ty} (i : Member t inTys) : Emit inTys t
  | imm  {inTys : List Ty} {t : Ty} (v : Val t) : Emit inTys t
  | op1  {inTys : List Ty} {a b : Ty} (code : OpCode [a] [b]) (e : Emit inTys a) :
      Emit inTys b
  | op2  {inTys : List Ty} {a b c : Ty} (code : OpCode [a, b] [c])
      (e₁ : Emit inTys a) (e₂ : Emit inTys b) : Emit inTys c
  | op3  {inTys : List Ty} {a b c d : Ty} (code : OpCode [a, b, c] [d])
      (e₁ : Emit inTys a) (e₂ : Emit inTys b) (e₃ : Emit inTys c) : Emit inTys d
  | let2 {inTys : List Ty} {a b r₁ r₂ c : Ty} (code : OpCode [a, b] [r₁, r₂])
      (e₁ : Emit inTys a) (e₂ : Emit inTys b) (body : Emit (r₁ :: r₂ :: inTys) c) :
      Emit inTys c
  | letE {inTys : List Ty} {a b : Ty} (rhs : Emit inTys a) (body : Emit (a :: inTys) b) :
      Emit inTys b

/-- Compile `Emit` into PHOAS `Expr V L rs` with zero runtime/wrapper overhead. -/
@[expose] def Emit.run {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} :
    {inTys : List Ty} → {t : Ty} → Emit inTys t →
    Tup (Arg V) inTys → (Arg V t → Expr V L rs) → Expr V L rs
  | _, _, .arg i, env, k => k (env.get i)
  | _, _, .imm v, _, k => k (.imm v)
  | _, _, .op1 code e, env, k =>
    e.run env fun x => .let_ (LeanQbe.T.op1 code x) fun (r, ()) => k (.var r)
  | _, _, .op2 code e₁ e₂, env, k =>
    e₁.run env fun x => e₂.run env fun y =>
      .let_ (LeanQbe.T.op2 code x y) fun (r, ()) => k (.var r)
  | _, _, .op3 code e₁ e₂ e₃, env, k =>
    e₁.run env fun x => e₂.run env fun y => e₃.run env fun z =>
      .let_ (LeanQbe.T.op3 code x y z) fun (r, ()) => k (.var r)
  | _, _, .let2 code e₁ e₂ body, env, k =>
    e₁.run env fun x => e₂.run env fun y =>
      .let_ (LeanQbe.T.op2 code x y) fun (lo, hi, ()) => body.run (.var lo, .var hi, env) k
  | _, _, .letE rhs body, env, k =>
    rhs.run env fun x => body.run (x, env) k

/-- Weakest-precondition semantics of an `Emit` program (supports both total and guarded ops). -/
@[expose] noncomputable def Emit.wp : {inTys : List Ty} → {t : Ty} → Emit inTys t →
    Tup Val inTys → (Val t → Prop) → Prop
  | _, _, .arg i, env, post => post (env.get i)
  | _, _, .imm v, _, post => post v
  | _, _, .op1 code e, env, post =>
    e.wp env fun x => OpCode.wp code (x, ()) fun (r, ()) => post r
  | _, _, .op2 code e₁ e₂, env, post =>
    e₁.wp env fun x => e₂.wp env fun y => OpCode.wp code (x, y, ()) fun (r, ()) => post r
  | _, _, .op3 code e₁ e₂ e₃, env, post =>
    e₁.wp env fun x => e₂.wp env fun y => e₃.wp env fun z =>
      OpCode.wp code (x, y, z, ()) fun (r, ()) => post r
  | _, _, .let2 code e₁ e₂ body, env, post =>
    e₁.wp env fun x => e₂.wp env fun y =>
      OpCode.wp code (x, y, ()) fun (lo, hi, ()) => body.wp (lo, hi, env) post
  | _, _, .letE rhs body, env, post =>
    rhs.wp env fun x => body.wp (x, env) post

/-- Single-pass target-legality condition for `Emit` (no `CtxExtends` threading needed). -/
@[expose]
noncomputable def Emit.IsLegal (target : LegalTarget) :
    {inTys : List Ty} → {t : Ty} → Emit inTys t → Prop
  | _, _, .arg _ => True
  | _, t, .imm _ => target.isLegalTy t = true
  | _, b, .op1 code e =>
    e.IsLegal target ∧ code.isPackBridge = false ∧
      target.isLegalOp code false = true ∧ target.isLegalTy b = true
  | _, c, .op2 code e₁ e₂ =>
    e₁.IsLegal target ∧ e₂.IsLegal target ∧ code.isPackBridge = false ∧
      (∀ u : Bool, target.isLegalOp code u = true) ∧ target.isLegalTy c = true
  | _, d, .op3 code e₁ e₂ e₃ =>
    e₁.IsLegal target ∧ e₂.IsLegal target ∧ e₃.IsLegal target ∧ code.isPackBridge = false ∧
      target.isLegalOp code false = true ∧ target.isLegalTy d = true
  | _, _, .let2 (r₁ := r₁) (r₂ := r₂) code e₁ e₂ body =>
    e₁.IsLegal target ∧ e₂.IsLegal target ∧ code.isPackBridge = false ∧
      target.isLegalOp code false = true ∧
      target.isLegalTy r₁ = true ∧ target.isLegalTy r₂ = true ∧ body.IsLegal target
  | _, _, .letE rhs body => rhs.IsLegal target ∧ body.IsLegal target

private theorem argsNormal_get {target : LegalTarget} {Γ : List (Ty × VarKind)} :
    ∀ {ts : List Ty} {env : Tup (Arg K) ts} {t : Ty},
      ArgsNormal target Γ env → (i : Member t ts) → ArgNormal target Γ t (env.get i)
  | _ :: _, (_, _), _, ⟨h, _⟩, .here => h
  | _ :: _, (_, _), _, ⟨_, hs⟩, .there i => argsNormal_get hs i

private theorem trel_get {α : Type} {f g : α → Type} {R : ∀ a, f a → g a → Prop}
    {ts : List α} {xs : Tup f ts} {ys : Tup g ts} {a : α}
    (h : TRel R xs ys) (i : Member a ts) : R a (xs.get i) (ys.get i) := by
  induction i with
  | here => exact (trel_cons_elim h).1
  | there _ ih => exact ih (trel_cons_elim h).2

private theorem valsTup_get :
    ∀ {ts : List Ty} (env : Tup (Arg Val) ts) {t : Ty} (i : Member t ts),
      (env.get i).val = (valsTup env).get i
  | _ :: _, (_, _), _, .here => rfl
  | _ :: _, (_, _), _, .there i => valsTup_get _ i

/-- Master theorem 1: every `Emit.IsLegal` program produces `TFlat.isLegal = true`. -/
theorem Emit.run_isLegal (target : LegalTarget) :
    ∀ {inTys : List Ty} {t : Ty} (e : Emit inTys t)
      {Γ : List (Ty × VarKind)} {Δ : List (List Ty)} {rs : List Ty}
      (env : Tup (Arg K) inTys),
      e.IsLegal target → ArgsNormal target Γ env →
      ∀ {k : Arg K t → Expr K KL rs},
        IsLegalCont target Γ Δ (fun Γ' r => ArgNormal target Γ' t r) k →
        (toTFlat (e.run env k) Γ.length Δ.length).isLegal target Γ Δ = true
  | _, _, .arg i, Γ, _, _, env, _, henv, _, hk =>
    hk Γ (env.get i) (CtxExtends.refl Γ) (argsNormal_get henv i)
  | _, _, .imm v, Γ, _, _, _, hleg, _, _, hk =>
    hk Γ (.imm v) (CtxExtends.refl Γ) hleg
  | _, b, .op1 code e, _, _, _, env, hleg, henv, _, hk => by
    obtain ⟨he, hne, hop, hb⟩ := hleg
    exact e.run_isLegal target env he henv fun Γ1 x h1 hx => by
      refine isLegal_let_op1_normal target code x _ hne hop hx hb ?_
      exact hk ((b, .normal) :: Γ1) (.var Γ1.length)
        (h1.trans (CtxExtends.cons _ _)) (ArgNormal.head target Γ1 hb)
  | _, c, .op2 code e₁ e₂, _, _, _, env, hleg, henv, _, hk => by
    obtain ⟨he1, he2, hne, hop, hc⟩ := hleg
    exact e₁.run_isLegal target env he1 henv fun Γ1 x h1 hx =>
      e₂.run_isLegal target env he2 (henv.mono h1) fun Γ2 y h2 hy => by
        refine isLegal_let_op2_normal target code x y _ hne (hop _) (hx.mono h2) hy hc ?_
        exact hk ((c, .normal) :: Γ2) (.var Γ2.length)
          ((h1.trans h2).trans (CtxExtends.cons _ _)) (ArgNormal.head target Γ2 hc)
  | _, d, .op3 code e₁ e₂ e₃, _, _, _, env, hleg, henv, _, hk => by
    obtain ⟨he1, he2, he3, hne, hop, hd⟩ := hleg
    exact e₁.run_isLegal target env he1 henv fun Γ1 x h1 hx =>
      e₂.run_isLegal target env he2 (henv.mono h1) fun Γ2 y h2 hy =>
        e₃.run_isLegal target env he3 ((henv.mono h1).mono h2) fun Γ3 z h3 hz => by
          refine isLegal_let_op3_normal target code x y z _ hne hop
            ((hx.mono h2).mono h3) (hy.mono h3) hz hd ?_
          exact hk ((d, .normal) :: Γ3) (.var Γ3.length)
            (((h1.trans h2).trans h3).trans (CtxExtends.cons _ _)) (ArgNormal.head target Γ3 hd)
  | _, _, .let2 (r₁ := r₁) (r₂ := r₂) code e₁ e₂ body, _, _, _, env, hleg, henv, _, hk => by
    obtain ⟨he1, he2, hne, hop, hr1, hr2, hbody⟩ := hleg
    exact e₁.run_isLegal target env he1 henv fun Γ1 x h1 hx =>
      e₂.run_isLegal target env he2 (henv.mono h1) fun Γ2 y h2 hy => by
        refine isLegal_let_op2_2res target code x y _ hne hop (hx.mono h2) hy hr1 hr2 ?_
        have hlo : ArgNormal target (pushNormal [r₁, r₂] Γ2) r₁ (.var Γ2.length) :=
          (ArgNormal.head target Γ2 hr1).mono (CtxExtends.cons (r₂, VarKind.normal) _)
        have hhi : ArgNormal target (pushNormal [r₁, r₂] Γ2) r₂ (.var (Γ2.length + 1)) :=
          ArgNormal.head target ((r₁, .normal) :: Γ2) hr2
        have hExt12 := (h1.trans h2).trans (CtxExtends.pushNormal [r₁, r₂] Γ2)
        exact body.run_isLegal target (.var Γ2.length, .var (Γ2.length + 1), env) hbody
          ⟨hlo, hhi, henv.mono hExt12⟩ fun Γ3 r h3 hr => hk Γ3 r (hExt12.trans h3) hr
  | _, _, .letE rhs body, _, _, _, env, hleg, henv, _, hk => by
    obtain ⟨hrhs, hbody⟩ := hleg
    exact rhs.run_isLegal target env hrhs henv fun _ x h1 hx =>
      body.run_isLegal target (x, env) hbody ⟨hx, henv.mono h1⟩ fun Γ2 r h2 hr =>
        hk Γ2 r (h1.trans h2) hr

/-- Master theorem 2: every `Emit` program is unconditionally `Wf`. -/
theorem Emit.run_wf :
    ∀ {inTys : List Ty} {t : Ty} (e : Emit inTys t)
      {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
      {G : Ctx V₁ V₂} {D : Ctx L₁ L₂}
      {env₁ : Tup (Arg V₁) inTys} {env₂ : Tup (Arg V₂) inTys},
      TRel (ArgRel G) env₁ env₂ →
      ∀ {k₁ : Arg V₁ t → Expr V₁ L₁ rs} {k₂ : Arg V₂ t → Expr V₂ L₂ rs},
        (∀ {G'}, (∀ p ∈ G, p ∈ G') → ∀ y₁ y₂, ArgRel G' t y₁ y₂ →
          Wf G' D (k₁ y₁) (k₂ y₂)) →
        Wf G D (e.run env₁ k₁) (e.run env₂ k₂)
  | _, _, .arg i, _, _, _, _, _, _, _, _, _, henv, _, _, hk =>
    hk (fun _ h => h) _ _ (trel_get henv i)
  | _, _, .imm _, _, _, _, _, _, _, _, _, _, _, _, _, hk =>
    hk (fun _ h => h) _ _ (.imm _)
  | _, _, .op1 code e, _, _, _, _, _, _, _, _, _, henv, _, _, hk =>
    e.run_wf henv fun h1 _ _ hx =>
      Wf.let1 code hx fun h2 r₁ r₂ hr => hk (sub_trans h1 h2) r₁ r₂ hr
  | _, _, .op2 code e₁ e₂, _, _, _, _, _, _, _, _, _, henv, _, _, hk =>
    e₁.run_wf henv fun h1 _ _ hx =>
      e₂.run_wf (TRel_argRel_weaken' h1 henv) fun h2 _ _ hy =>
        Wf.let2 code (hx.weaken h2) hy fun h3 r₁ r₂ hr =>
          hk (sub_trans h1 (sub_trans h2 h3)) r₁ r₂ hr
  | _, _, .op3 code e₁ e₂ e₃, _, _, _, _, _, _, _, _, _, henv, _, _, hk =>
    e₁.run_wf henv fun h1 _ _ hx =>
      e₂.run_wf (TRel_argRel_weaken' h1 henv) fun h2 _ _ hy =>
        e₃.run_wf (TRel_argRel_weaken' (sub_trans h1 h2) henv) fun h3 _ _ hz =>
          Wf.let3 code (hx.weaken (sub_trans h2 h3)) (hy.weaken h3) hz fun h4 r₁ r₂ hr =>
            hk (sub_trans h1 (sub_trans h2 (sub_trans h3 h4))) r₁ r₂ hr
  | _, _, .let2 code e₁ e₂ body, _, _, _, _, _, _, _, _, _, henv, _, _, hk =>
    e₁.run_wf henv fun h1 _ _ hx =>
      e₂.run_wf (TRel_argRel_weaken' h1 henv) fun h2 _ _ hy =>
        Wf.let2_2res code (hx.weaken h2) hy fun h3 _ _ _ _ hlo hhi =>
          have h123 := sub_trans h1 (sub_trans h2 h3)
          body.run_wf (.cons hlo (.cons hhi (TRel_argRel_weaken' h123 henv))) fun h4 r₁ r₂ hr =>
            hk (sub_trans h123 h4) r₁ r₂ hr
  | _, _, .letE rhs body, _, _, _, _, _, _, _, _, _, henv, _, _, hk =>
    rhs.run_wf henv fun h1 _ _ hx =>
      body.run_wf (.cons hx (TRel_argRel_weaken' h1 henv)) fun h2 r₁ r₂ hr =>
        hk (sub_trans h1 h2) r₁ r₂ hr

/-- Monotonicity of `Emit.wp` in its postcondition. -/
theorem Emit.wp_mono : ∀ {inTys : List Ty} {t : Ty} (e : Emit inTys t)
    {env : Tup Val inTys} {p q : Val t → Prop},
    (∀ v, p v → q v) → e.wp env p → e.wp env q
  | _, _, .arg _, _, _, _, hpq, h => hpq _ h
  | _, _, .imm _, _, _, _, hpq, h => hpq _ h
  | _, _, .op1 code e, _, _, _, hpq, h =>
    e.wp_mono (fun x hx => OpCode.wp_mono code (x, ()) (fun (r, ()) hr => hpq r hr) hx) h
  | _, _, .op2 code e₁ e₂, _, _, _, hpq, h =>
    e₁.wp_mono (fun x hx => e₂.wp_mono (fun y hy =>
      OpCode.wp_mono code (x, y, ()) (fun (r, ()) hr => hpq r hr) hy) hx) h
  | _, _, .op3 code e₁ e₂ e₃, _, _, _, hpq, h =>
    e₁.wp_mono (fun x hx => e₂.wp_mono (fun y hy => e₃.wp_mono (fun z hz =>
      OpCode.wp_mono code (x, y, z, ()) (fun (r, ()) hr => hpq r hr) hz) hy) hx) h
  | _, _, .let2 code e₁ e₂ body, _, _, _, hpq, h =>
    e₁.wp_mono (fun x hx => e₂.wp_mono (fun y hy =>
      OpCode.wp_mono code (x, y, ()) (fun (_, _, ()) hlh =>
        body.wp_mono hpq hlh) hy) hx) h
  | _, _, .letE rhs body, _, _, _, hpq, h =>
    rhs.wp_mono (fun _ hx => body.wp_mono hpq hx) h

/-- Master theorem 3: every `Emit` program satisfies `wp` w.r.t. `Emit.wp`. -/
theorem Emit.run_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64} :
    ∀ {inTys : List Ty} {t : Ty} (e : Emit inTys t)
      (env : Tup (Arg Val) inTys) {k : Arg Val t → Expr Val Cont rs},
      e.wp (valsTup env) (fun v => ∀ r : Arg Val t, r.val = v → LeanQbe.T.wp Γ Q X (k r) m) →
      LeanQbe.T.wp Γ Q X (e.run env k) m
  | _, _, .arg i, env, _, hpost => hpost (env.get i) (valsTup_get env i)
  | _, _, .imm v, _, _, hpost => hpost (.imm v) rfl
  | _, _, .op1 code e, env, _, hpost =>
    e.run_wp env <| e.wp_mono (fun x hx rx hrx => by
      dsimp only [LeanQbe.T.wp, Op.wp, vals, LeanQbe.T.op1]
      rw [hrx]
      exact OpCode.wp_mono code (x, ()) (fun (rv, ()) hrv => hrv (.var rv) rfl) hx) hpost
  | _, _, .op2 code e₁ e₂, env, _, hpost =>
    e₁.run_wp env <| e₁.wp_mono (fun x hx rx hrx =>
      e₂.run_wp env <| e₂.wp_mono (fun y hy ry hry => by
        dsimp only [LeanQbe.T.wp, Op.wp, vals, LeanQbe.T.op2]
        rw [hrx, hry]
        exact OpCode.wp_mono code (x, y, ()) (fun (rv, ()) hrv => hrv (.var rv) rfl) hy) hx) hpost
  | _, _, .op3 code e₁ e₂ e₃, env, _, hpost =>
    e₁.run_wp env <| e₁.wp_mono (fun x hx rx hrx =>
      e₂.run_wp env <| e₂.wp_mono (fun y hy ry hry =>
        e₃.run_wp env <| e₃.wp_mono (fun z hz rz hrz => by
          dsimp only [LeanQbe.T.wp, Op.wp, vals, LeanQbe.T.op3]
          rw [hrx, hry, hrz]
          exact OpCode.wp_mono code (x, y, z, ())
            (fun (rv, ()) hrv => hrv (.var rv) rfl) hz) hy) hx) hpost
  | _, _, .let2 code e₁ e₂ body, env, _, hpost =>
    e₁.run_wp env <| e₁.wp_mono (fun x hx rx hrx =>
      e₂.run_wp env <| e₂.wp_mono (fun y hy ry hry => by
        dsimp only [LeanQbe.T.wp, Op.wp, vals, LeanQbe.T.op2]
        rw [hrx, hry]
        exact OpCode.wp_mono code (x, y, ()) (fun (lo, hi, ()) hlh =>
          body.run_wp (.var lo, .var hi, env) hlh) hy) hx) hpost
  | _, _, .letE rhs body, env, _, hpost =>
    rhs.run_wp env <| rhs.wp_mono (fun _ hx rx hrx =>
      body.run_wp (rx, env) (by dsimp only [valsTup, Tup.map]; rw [hrx]; exact hx)) hpost

/-- Master theorem 4: every `Emit` program introduces no `.call` or `.exit` instructions. -/
theorem Emit.run_callsOk {allowed : List SigEntry} {exits : List Sym} {rs : List Ty} :
    ∀ {inTys : List Ty} {t : Ty} (e : Emit inTys t)
      (env : Tup (Arg (fun _ => Unit)) inTys)
      {k : Arg (fun _ => Unit) t → Expr (fun _ => Unit) (fun _ => Unit) rs},
      (∀ r, (k r).callsOk allowed exits) →
      (e.run env k).callsOk allowed exits
  | _, _, .arg i, env, _, hk => hk (env.get i)
  | _, _, .imm v, _, _, hk => hk (.imm v)
  | _, _, .op1 _ e, env, _, hk => e.run_callsOk env fun _ => hk (.var ())
  | _, _, .op2 _ e₁ e₂, env, _, hk =>
    e₁.run_callsOk env fun _ => e₂.run_callsOk env fun _ => hk (.var ())
  | _, _, .op3 _ e₁ e₂ e₃, env, _, hk =>
    e₁.run_callsOk env fun _ => e₂.run_callsOk env fun _ =>
      e₃.run_callsOk env fun _ => hk (.var ())
  | _, _, .let2 _ e₁ e₂ body, env, _, hk =>
    e₁.run_callsOk env fun _ => e₂.run_callsOk env fun _ =>
      body.run_callsOk (.var (), .var (), env) hk
  | _, _, .letE rhs body, env, _, hk =>
    rhs.run_callsOk env fun x => body.run_callsOk (x, env) hk

/-- Minimal target supporting `.bits w` (used to project `wf`/`wp` from width-indexed bundles). -/
@[expose] def LegalTarget.withWidth (w : Nat) : LegalTarget :=
  { LegalTarget.aarch64 with bitWidths := [w] }

/-- Bundled 4-in-1 specification record (`isLegal`, `Wf`, `wp`, `callsOk`) for an `Emit` builder. -/
structure LegalEmitSpec (target : LegalTarget) {inTys : List Ty} {t : Ty}
    (e : Emit inTys t) (sem : Tup Val inTys → (Val t → Prop) → Prop) : Prop where
  isLegal : ∀ {Γ Δ rs} (env : Tup (Arg K) inTys), ArgsNormal target Γ env →
    ∀ {k : Arg K t → Expr K KL rs},
      IsLegalCont target Γ Δ (fun Γ' r => ArgNormal target Γ' t r) k →
      (toTFlat (e.run env k) Γ.length Δ.length).isLegal target Γ Δ = true
  wf : ∀ {V₁ V₂ L₁ L₂ rs} {G : Ctx V₁ V₂} {D : Ctx L₁ L₂}
    {env₁ : Tup (Arg V₁) inTys} {env₂ : Tup (Arg V₂) inTys},
    TRel (ArgRel G) env₁ env₂ →
    ∀ {k₁ : Arg V₁ t → Expr V₁ L₁ rs} {k₂ : Arg V₂ t → Expr V₂ L₂ rs},
      (∀ {G'}, (∀ p ∈ G, p ∈ G') → ∀ y₁ y₂, ArgRel G' t y₁ y₂ → Wf G' D (k₁ y₁) (k₂ y₂)) →
      Wf G D (e.run env₁ k₁) (e.run env₂ k₂)
  wp : ∀ {Γ rs Q X m} (env : Tup (Arg Val) inTys) {k : Arg Val t → Expr Val Cont rs},
    sem (valsTup env) (fun v => ∀ r, r.val = v → LeanQbe.T.wp Γ Q X (k r) m) →
    LeanQbe.T.wp Γ Q X (e.run env k) m
  callsOk : ∀ {allowed exits rs} (env : Tup (Arg (fun _ => Unit)) inTys)
    {k : Arg (fun _ => Unit) t → Expr (fun _ => Unit) (fun _ => Unit) rs},
    (∀ r, (k r).callsOk allowed exits) →
    (e.run env k).callsOk allowed exits

/-- Derive `isLegal` for an existing PHOAS builder `rhs` equal to `e.run env k`. -/
theorem LegalEmitSpec.isLegal_eq {target : LegalTarget} {inTys : List Ty} {t : Ty}
    {e : Emit inTys t} {sem : Tup Val inTys → (Val t → Prop) → Prop}
    (h : LegalEmitSpec target e sem) {Γ Δ rs} (env : Tup (Arg K) inTys)
    (henv : ArgsNormal target Γ env) {k : Arg K t → Expr K KL rs}
    (hk : IsLegalCont target Γ Δ (fun Γ' r => ArgNormal target Γ' t r) k)
    {rhs : Expr K KL rs} (heq : e.run env k = rhs) :
    (toTFlat rhs Γ.length Δ.length).isLegal target Γ Δ = true :=
  heq ▸ h.isLegal env henv hk

/-- Derive `Wf` for an existing PHOAS builder `rhs₁`/`rhs₂` equal to `e.run envᵢ kᵢ`. -/
theorem LegalEmitSpec.wf_eq {target : LegalTarget} {inTys : List Ty} {t : Ty}
    {e : Emit inTys t} {sem : Tup Val inTys → (Val t → Prop) → Prop}
    (h : LegalEmitSpec target e sem) {V₁ V₂ L₁ L₂ rs} {G : Ctx V₁ V₂} {D : Ctx L₁ L₂}
    {env₁ : Tup (Arg V₁) inTys} {env₂ : Tup (Arg V₂) inTys}
    (henv : TRel (ArgRel G) env₁ env₂)
    {k₁ : Arg V₁ t → Expr V₁ L₁ rs} {k₂ : Arg V₂ t → Expr V₂ L₂ rs}
    (hk : ∀ {G'}, (∀ p ∈ G, p ∈ G') → ∀ y₁ y₂, ArgRel G' t y₁ y₂ →
      Wf G' D (k₁ y₁) (k₂ y₂))
    {rhs₁ : Expr V₁ L₁ rs} {rhs₂ : Expr V₂ L₂ rs}
    (heq₁ : e.run env₁ k₁ = rhs₁) (heq₂ : e.run env₂ k₂ = rhs₂) :
    Wf G D rhs₁ rhs₂ :=
  heq₁ ▸ heq₂ ▸ h.wf henv hk

/-- Derive `wp` for an existing PHOAS builder `rhs` equal to `e.run env k`. -/
theorem LegalEmitSpec.wp_eq {target : LegalTarget} {inTys : List Ty} {t : Ty}
    {e : Emit inTys t} {sem : Tup Val inTys → (Val t → Prop) → Prop}
    (h : LegalEmitSpec target e sem) {Γ rs Q X m} (env : Tup (Arg Val) inTys)
    {k : Arg Val t → Expr Val Cont rs}
    (hsem : sem (valsTup env) (fun v => ∀ r, r.val = v → LeanQbe.T.wp Γ Q X (k r) m))
    {rhs : Expr Val Cont rs} (heq : e.run env k = rhs) :
    LeanQbe.T.wp Γ Q X rhs m :=
  heq ▸ h.wp env hsem

/-- Derive `callsOk` for an existing PHOAS builder `rhs` equal to `e.run env k`. -/
theorem LegalEmitSpec.callsOk_eq {target : LegalTarget} {inTys : List Ty} {t : Ty}
    {e : Emit inTys t} {sem : Tup Val inTys → (Val t → Prop) → Prop}
    (h : LegalEmitSpec target e sem) {allowed exits rs}
    (env : Tup (Arg (fun _ => Unit)) inTys)
    {k : Arg (fun _ => Unit) t → Expr (fun _ => Unit) (fun _ => Unit) rs}
    (hk : ∀ r, (k r).callsOk allowed exits)
    {rhs : Expr (fun _ => Unit) (fun _ => Unit) rs} (heq : e.run env k = rhs) :
    rhs.callsOk allowed exits :=
  heq ▸ h.callsOk env hk

/-- Construct all four (`isLegal`, `wf`, `wp`, `callsOk`) from `(hleg : e.IsLegal target)` and a
pure semantic implication `hsem : sem → e.wp`. -/
theorem Emit.bundle (target : LegalTarget) {inTys : List Ty} {t : Ty} (e : Emit inTys t)
    {sem : Tup Val inTys → (Val t → Prop) → Prop}
    (hleg : e.IsLegal target)
    (hsem : ∀ env p, sem env p → e.wp env p) :
    LegalEmitSpec target e sem :=
  ⟨fun env henv _ hk => e.run_isLegal target env hleg henv hk,
   fun henv _ _ hk => e.run_wf henv hk,
   fun env _ hpost => e.run_wp env (hsem _ _ hpost),
   fun env _ hk => e.run_callsOk env hk⟩

/-- Construct `LegalEmitSpec` for a total deterministic semantics `f : Tup Val inTys → Val t`. -/
theorem Emit.bundlePure (target : LegalTarget) {inTys : List Ty} {t : Ty} (e : Emit inTys t)
    (f : Tup Val inTys → Val t)
    (hleg : e.IsLegal target)
    (hsem : ∀ env, e.wp env (fun r => r = f env)) :
    LegalEmitSpec target e (fun env p => p (f env)) :=
  e.bundle target hleg fun env _ hp =>
    e.wp_mono (fun r (hr : r = f env) => hr.symm ▸ hp) (hsem env)

/-! ## 2. `LegalBase` builders via `Emit` with `rfl` bridges -/

/-! ### `emitBoolCmp` -/

/-- `Emit` compilation of `LeanQbe.T.emitBoolCmp`. -/
@[expose] def boolCmpEmit : CmpOp → Emit [.bool, .bool] .bool
  | .eq => .op1 (.not .bool) (.op2 (.xor .bool) (.arg .here) (.arg (.there .here)))
  | .ne => .op2 (.xor .bool) (.arg .here) (.arg (.there .here))
  | .ult | .sgt => .op2 (.and .bool) (.op1 (.not .bool) (.arg .here)) (.arg (.there .here))
  | .ule | .sge => .op2 (.or .bool) (.op1 (.not .bool) (.arg .here)) (.arg (.there .here))
  | .ugt | .slt => .op2 (.and .bool) (.arg .here) (.op1 (.not .bool) (.arg (.there .here)))
  | .uge | .sle => .op2 (.or .bool) (.arg .here) (.op1 (.not .bool) (.arg (.there .here)))

/-- Exact definitional (`rfl` per `CmpOp`) correspondence with `emitBoolCmp`. -/
theorem boolCmpEmit_eq_emitBoolCmp {V L rs} (o : CmpOp) (a b : Arg V .bool)
    (k : Arg V .bool → Expr V L rs) :
    (boolCmpEmit o).run (a, b, ()) k = emitBoolCmp o a b k := by
  cases o <;> rfl

/-- Single-pass `isLegal + Wf + wp + callsOk` bundle for `boolCmpEmit`. -/
theorem boolCmpEmit_bundle (target : LegalTarget) (o : CmpOp) :
    LegalEmitSpec target (boolCmpEmit o) (fun (a, b, ()) p => p (o.evalBool a b)) :=
  (boolCmpEmit o).bundle target
    (by cases o <;>
      (dsimp only [boolCmpEmit, Emit.IsLegal, OpCode.isPackBridge,
        LegalTarget.isLegalOp, LegalTarget.isLegalTy]
       simp))
    (fun (a, b, ()) p hp => by
      dsimp only at hp; rw [← boolCmp_spec o a b] at hp
      cases o <;>
        (dsimp only [boolCmpEmit, Emit.wp, Tup.get, OpCode.wp, lift1, lift2] at hp ⊢
         exact hp))

/-! ### `emitBoolSelect` -/

/-- `Emit` compilation of `LeanQbe.T.emitBoolSelect`. -/
@[expose] def boolSelectEmit : Emit [.bool, .bool, .bool] .bool :=
  .op2 (.or .bool)
    (.op2 (.and .bool) (.arg .here) (.arg (.there .here)))
    (.op2 (.and .bool) (.op1 (.not .bool) (.arg .here)) (.arg (.there (.there .here))))

/-- Exact definitional (`rfl`) correspondence with `emitBoolSelect`. -/
theorem boolSelectEmit_eq_emitBoolSelect {V L rs} (c a b : Arg V .bool)
    (k : Arg V .bool → Expr V L rs) :
    boolSelectEmit.run (c, a, b, ()) k = emitBoolSelect c a b k := rfl

/-- Single-pass `isLegal + Wf + wp + callsOk` bundle for `boolSelectEmit`. -/
theorem boolSelectEmit_bundle (target : LegalTarget) :
    LegalEmitSpec target boolSelectEmit (fun (c, a, b, ()) p => p (if c then a else b)) :=
  boolSelectEmit.bundle target
    (by dsimp only [boolSelectEmit, Emit.IsLegal, OpCode.isPackBridge,
        LegalTarget.isLegalOp, LegalTarget.isLegalTy]; decide)
    (fun (c, a, b, ()) p hp => by
      cases c <;> cases a <;> cases b <;>
        (dsimp only [boolSelectEmit, Emit.wp, Tup.get, OpCode.wp, lift1, lift2] at hp ⊢
         exact hp))

/-! ### `emitMaskToN` -/

/-- `Emit` compilation of `LeanQbe.T.emitMaskToN`. -/
@[expose] def maskToNEmit (n w : Nat) : Emit [.bits w] (.bits w) :=
  if n == 0 then .imm 0#w
  else if w ≤ n then .arg .here
  else .op2 (.and (.bits w)) (.arg .here) (.imm (lowMask n w))

/-- Exact definitional (`rfl` per branch) correspondence with `emitMaskToN`. -/
theorem maskToNEmit_eq_emitMaskToN {V L rs} (n w : Nat) (x : Arg V (.bits w))
    (k : Arg V (.bits w) → Expr V L rs) :
    (maskToNEmit n w).run (x, ()) k = emitMaskToN n w x k := by
  dsimp only [maskToNEmit, emitMaskToN]
  split
  · rfl
  · split <;> rfl

/-- Target legality of `maskToNEmit n w` for any `n` whenever `w ∈ target.bitWidths`. -/
theorem maskToNEmit_isLegal (target : LegalTarget) {n w : Nat} (hw : w ∈ target.bitWidths) :
    (maskToNEmit n w).IsLegal target := by
  dsimp only [maskToNEmit]
  split
  · dsimp only [Emit.IsLegal, LegalTarget.isLegalTy]; simp [hw]
  · split
    · trivial
    · dsimp only [Emit.IsLegal, OpCode.isPackBridge, LegalTarget.isLegalOp,
        LegalTarget.isLegalTy]
      simp [hw]

/-- Single-pass `isLegal + Wf + wp + callsOk` bundle for `maskToNEmit`. -/
theorem maskToNEmit_bundle (target : LegalTarget) {n w : Nat} (hw : w ∈ target.bitWidths)
    (hnw : n ≤ w) :
    LegalEmitSpec target (maskToNEmit n w) (fun (x, ()) p => p ((x.setWidth n).setWidth w)) :=
  (maskToNEmit n w).bundle target (maskToNEmit_isLegal target hw)
    (fun (x, ()) p hp => by
      dsimp only [maskToNEmit]
      split
      · rename_i hn0; have : n = 0 := beq_iff_eq.mp hn0; subst this
        dsimp only [Emit.wp] at hp ⊢; rwa [setWidth_zero_setWidth] at hp
      · split
        · rename_i hle; have : n = w := Nat.le_antisymm hnw hle; subst this
          dsimp only [Emit.wp] at hp ⊢; rw [BitVec.setWidth_eq, BitVec.setWidth_eq] at hp; exact hp
        · dsimp only [Emit.wp, OpCode.wp, lift2] at hp ⊢
          rw [← lowMask_and hnw] at hp; exact hp)

/-! ### `emitSextToW` -/

/-- `Emit` compilation of `LeanQbe.T.emitSextToW`. -/
@[expose] def sextToWEmit (n w : Nat) : Emit [.bits w] (.bits w) :=
  if n == 0 || w ≤ n then .arg .here
  else
    let sh := BitVec.ofNat w (w - n)
    .op2 (.ashr (.bits w)) (.op2 (.shl (.bits w)) (.arg .here) (.imm sh)) (.imm sh)

/-- Exact definitional (`rfl` per branch) correspondence with `emitSextToW`. -/
theorem sextToWEmit_eq_emitSextToW {V L rs} (n w : Nat) (x : Arg V (.bits w))
    (k : Arg V (.bits w) → Expr V L rs) :
    (sextToWEmit n w).run (x, ()) k = emitSextToW n w x k := by
  dsimp only [sextToWEmit, emitSextToW]; split <;> rfl

/-- Target legality of `sextToWEmit n w` for any `n` whenever `w ∈ target.bitWidths`. -/
theorem sextToWEmit_isLegal (target : LegalTarget) {n w : Nat} (hw : w ∈ target.bitWidths) :
    (sextToWEmit n w).IsLegal target := by
  dsimp only [sextToWEmit]; split
  · trivial
  · dsimp only [Emit.IsLegal, OpCode.isPackBridge, LegalTarget.isLegalOp,
      LegalTarget.isLegalTy]
    simp [hw]

/-- Single-pass `isLegal + Wf + wp + callsOk` bundle for `sextToWEmit`. -/
theorem sextToWEmit_bundle (target : LegalTarget) {n w : Nat} (hw : w ∈ target.bitWidths)
    (hn0 : 0 < n) (hnw : n ≤ w) :
    LegalEmitSpec target (sextToWEmit n w)
      (fun (x, ()) p => ∃ a : BitVec n, x = a.setWidth w ∧ p (a.signExtend w)) :=
  (sextToWEmit n w).bundle target (sextToWEmit_isLegal target hw)
    (fun (x, ()) p ⟨a, hx, hp⟩ => by
      subst hx; dsimp only [sextToWEmit]; split
      · rename_i hskip
        have hn0f : (n == 0) = false := beq_false_of_ne (by omega)
        simp only [hn0f, Bool.false_or, decide_eq_true_eq] at hskip
        have heq : n = w := Nat.le_antisymm hnw hskip; subst heq
        dsimp only [Emit.wp] at hp ⊢
        rw [BitVec.signExtend_eq] at hp; change p (a.setWidth n); rw [BitVec.setWidth_eq]; exact hp
      · rename_i hnskip
        have hnwl : n < w := by
          have : ¬(n == 0 || decide (w ≤ n)) = true := hnskip
          simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at this; omega
        have hpow : w < 2 ^ w := @Nat.lt_pow_self w 2 (by decide)
        have hsh : (BitVec.ofNat w (w - n)).toNat % w = w - n := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans (by omega) hpow),
            Nat.mod_eq_of_lt (by omega)]
        dsimp only [Emit.wp, OpCode.wp, lift2] at hp ⊢
        change p ((a.setWidth w <<< ((BitVec.ofNat w (w - n)).toNat % w)).sshiftRight
          ((BitVec.ofNat w (w - n)).toNat % w))
        rw [hsh, signExtend_eq_shl_ashr hn0 hnwl a]
        exact hp)

/-! ### `emitTernlog` (`emitTernlogBool` and `emitTernlogBits`) -/

/-- Shared structural AST builder for `emitTernlog` (context order `[nc, nb, na, a, b, c]`). -/
def ternlogGo (t : Ty) (zeroVal : Val t) (imm : BitVec 8) :
    Nat → Option (Emit [t, t, t, t, t, t] t) → Emit [t, t, t, t, t, t] t
  | 0, some acc => acc
  | 0, none => .imm zeroVal
  | k + 1, acc =>
    let idx := 7 - k
    if imm.getLsbD idx then
      let pa : Emit _ t := if idx / 4 % 2 == 1 then .arg (.there (.there (.there .here)))
        else .arg (.there (.there .here))
      let pb : Emit _ t :=
        if idx / 2 % 2 == 1 then .arg (.there (.there (.there (.there .here))))
        else .arg (.there .here)
      let pc : Emit _ t :=
        if idx % 2 == 1 then .arg (.there (.there (.there (.there (.there .here)))))
        else .arg .here
      let term := .op2 (.and t) (.op2 (.and t) pa pb) pc
      let acc' := match acc with
        | none => term
        | some prev => .op2 (.or t) prev term
      ternlogGo t zeroVal imm k (some acc')
    else ternlogGo t zeroVal imm k acc

/-- Shared `Emit` compilation of `LeanQbe.T.emitTernlog`. -/
def ternlogEmit (t : Ty) (zeroVal onesVal : Val t) (imm : BitVec 8) : Emit [t, t, t] t :=
  if imm == 0#8 then .imm zeroVal
  else if imm == 0xff#8 then .imm onesVal
  else
    .letE (.op1 (.not t) (.arg .here)) <|
    .letE (.op1 (.not t) (.arg (.there (.there .here)))) <|
    .letE (.op1 (.not t) (.arg (.there (.there (.there (.there .here)))))) <|
      ternlogGo t zeroVal imm 8 none

/-- `Emit` compilation of `LeanQbe.T.emitTernlogBool`. -/
@[expose] def ternlogBoolEmit (imm : BitVec 8) : Emit [.bool, .bool, .bool] .bool :=
  ternlogEmit .bool false true imm

/-- `Emit` compilation of `LeanQbe.T.emitTernlogBits`. -/
@[expose]
def ternlogBitsEmit (w : Nat) (imm : BitVec 8) : Emit [.bits w, .bits w, .bits w] (.bits w) :=
  ternlogEmit (.bits w) 0#w (BitVec.allOnes w) imm

private theorem ite_arg_run {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    {inTys : List Ty} {t : Ty} (b : Bool) (i j : Member t inTys)
    (env : Tup (Arg V) inTys) (k : Arg V t → Expr V L rs) :
    (if b then Emit.arg i else Emit.arg j).run env k =
      k (if b then env.get i else env.get j) := by
  cases b <;> rfl

private theorem emitTernlog_go_step {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (t : Ty) (zeroVal : Val t) (imm : BitVec 8) (k : Arg V t → Expr V L rs)
    (idx : Nat) (acc : Option (Arg V t)) (a b c na nb nc : Arg V t) :
    emitTernlog.go t zeroVal imm k idx acc a b c na nb nc =
      if _ : idx ≥ 8 then
        match acc with
        | some res => k res
        | none => k (.imm zeroVal)
      else if _ : imm.getLsbD idx then
        let pa := if _ : idx / 4 % 2 == 1 then a else na
        let pb := if _ : idx / 2 % 2 == 1 then b else nb
        let pc := if _ : idx % 2 == 1 then c else nc
        .let_ (op2 (.and t) pa pb) fun (t1, ()) =>
        .let_ (op2 (.and t) (.var t1) pc) fun (term, ()) =>
        match acc with
        | none => emitTernlog.go t zeroVal imm k (idx + 1) (some (.var term)) a b c na nb nc
        | some prev =>
          .let_ (op2 (.or t) prev (.var term)) fun (acc', ()) =>
          emitTernlog.go t zeroVal imm k (idx + 1) (some (.var acc')) a b c na nb nc
      else emitTernlog.go t zeroVal imm k (idx + 1) acc a b c na nb nc := by
  delta emitTernlog.go emitTernlog.go._unary
  exact WellFounded.Nat.fix_eq _ _ _

private theorem ternlogGo_run_eq {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (t : Ty) (zeroVal : Val t) (imm : BitVec 8) (a b c : Arg V t) (na nb nc : V t)
    (k : Arg V t → Expr V L rs) :
    ∀ (d : Nat) (_hd : d ≤ 8) (acc : Option (Emit [t, t, t, t, t, t] t)),
      let env : Tup (Arg V) [t, t, t, t, t, t] := (.var nc, .var nb, .var na, a, b, c, ())
      (ternlogGo t zeroVal imm d acc).run env k =
        match acc with
        | none => emitTernlog.go t zeroVal imm k (8 - d) none a b c (.var na) (.var nb) (.var nc)
        | some prev => prev.run env fun p =>
            emitTernlog.go t zeroVal imm k (8 - d) (some p) a b c (.var na) (.var nb) (.var nc)
  | 0, _, none => by rw [emitTernlog_go_step]; rfl
  | 0, _, some prev => by dsimp only [ternlogGo]; congr 1; funext p; rw [emitTernlog_go_step]; rfl
  | d + 1, hd, acc => by
    have hlt : ¬ (8 - (d + 1) ≥ 8) := by omega
    have hidx : 7 - d = 8 - (d + 1) := by omega
    have hnext : 8 - (d + 1) + 1 = 8 - d := by omega
    dsimp only [ternlogGo]; rw [hidx]
    by_cases hbit : imm.getLsbD (8 - (d + 1)) = true
    · simp only [hbit, ↓reduceIte]
      cases acc with
      | none =>
        rw [ternlogGo_run_eq t zeroVal imm a b c na nb nc k d (by omega)]
        rw [emitTernlog_go_step t zeroVal imm k (8 - (d + 1)) none a b c
          (.var na) (.var nb) (.var nc)]
        simp only [hlt, ↓reduceDIte, hbit, dite_eq_ite, hnext]
        dsimp only [Emit.run]; simp only [ite_arg_run]; rfl
      | some prev =>
        rw [ternlogGo_run_eq t zeroVal imm a b c na nb nc k d (by omega)]
        dsimp only [Emit.run]; congr 1; funext p
        rw [emitTernlog_go_step t zeroVal imm k (8 - (d + 1)) (some p) a b c
          (.var na) (.var nb) (.var nc)]
        simp only [hlt, ↓reduceDIte, hbit, dite_eq_ite, hnext, ite_arg_run]; rfl
    · simp only [hbit, Bool.false_eq_true, ↓reduceIte]
      cases acc with
      | none =>
        rw [ternlogGo_run_eq t zeroVal imm a b c na nb nc k d (by omega)]
        rw [emitTernlog_go_step t zeroVal imm k (8 - (d + 1)) none a b c
          (.var na) (.var nb) (.var nc)]
        simp only [hlt, ↓reduceDIte, hbit, Bool.false_eq_true, hnext]
      | some prev =>
        rw [ternlogGo_run_eq t zeroVal imm a b c na nb nc k d (by omega)]
        dsimp only; congr 1; funext p
        rw [emitTernlog_go_step t zeroVal imm k (8 - (d + 1)) (some p) a b c
          (.var na) (.var nb) (.var nc)]
        simp only [hlt, ↓reduceDIte, hbit, Bool.false_eq_true, hnext]

private theorem ternlogEmit_eq_emitTernlog {V L rs} (t : Ty) (zeroVal onesVal : Val t)
    (imm : BitVec 8) (a b c : Arg V t) (k : Arg V t → Expr V L rs) :
    (ternlogEmit t zeroVal onesVal imm).run (a, b, c, ()) k =
      emitTernlog t zeroVal onesVal a b c imm k := by
  dsimp only [ternlogEmit, emitTernlog]
  split
  · rfl
  · split
    · rfl
    · dsimp only [Emit.run, Tup.get]
      congr 1; funext (na, _)
      congr 1; funext (nb, _)
      congr 1; funext (nc, _)
      exact ternlogGo_run_eq t zeroVal imm a b c na nb nc k 8 (Nat.le_refl _) none

/-- Exact correspondence between `(ternlogBoolEmit imm).run` and `emitTernlogBool`. -/
theorem ternlogBoolEmit_eq_emitTernlogBool {V L rs} (imm : BitVec 8) (a b c : Arg V .bool)
    (k : Arg V .bool → Expr V L rs) :
    (ternlogBoolEmit imm).run (a, b, c, ()) k = emitTernlogBool a b c imm k :=
  ternlogEmit_eq_emitTernlog .bool false true imm a b c k

/-- Exact correspondence between `(ternlogBitsEmit w imm).run` and `emitTernlogBits`. -/
theorem ternlogBitsEmit_eq_emitTernlogBits {V L rs} (w : Nat) (imm : BitVec 8)
    (a b c : Arg V (.bits w)) (k : Arg V (.bits w) → Expr V L rs) :
    (ternlogBitsEmit w imm).run (a, b, c, ()) k = emitTernlogBits w a b c imm k :=
  ternlogEmit_eq_emitTernlog (.bits w) 0#w (BitVec.allOnes w) imm a b c k

private theorem ternlogGo_isLegal (target : LegalTarget) (t : Ty) (zeroVal : Val t)
    (ht : target.isLegalTy t = true)
    (hand : ∀ u : Bool, target.isLegalOp (.and t) u = true)
    (hor : ∀ u : Bool, target.isLegalOp (.or t) u = true)
    (imm : BitVec 8) :
    ∀ k acc, (∀ e, acc = some e → e.IsLegal target) →
      (ternlogGo t zeroVal imm k acc).IsLegal target
  | 0, some e, h => h e rfl
  | 0, none, _ => ht
  | k + 1, acc, h => by
    dsimp only [ternlogGo]
    by_cases hbit : imm.getLsbD (7 - k) = true
    · simp only [hbit, ↓reduceIte]
      refine ternlogGo_isLegal target t zeroVal ht hand hor imm k _ fun e he => ?_
      cases he
      cases acc with
      | none =>
        refine ⟨⟨?_, ?_, rfl, hand, ht⟩, ?_, rfl, hand, ht⟩ <;> (split <;> trivial)
      | some prev =>
        refine ⟨h prev rfl, ⟨⟨?_, ?_, rfl, hand, ht⟩, ?_, rfl, hand, ht⟩, rfl, hor, ht⟩ <;>
          (split <;> trivial)
    · simp only [hbit]
      exact ternlogGo_isLegal target t zeroVal ht hand hor imm k acc h

private theorem ternlogEmit_isLegal (target : LegalTarget) (t : Ty) (zeroVal onesVal : Val t)
    (ht : target.isLegalTy t = true)
    (hnot : target.isLegalOp (.not t) false = true)
    (hand : ∀ u : Bool, target.isLegalOp (.and t) u = true)
    (hor : ∀ u : Bool, target.isLegalOp (.or t) u = true)
    (imm : BitVec 8) :
    (ternlogEmit t zeroVal onesVal imm).IsLegal target := by
  dsimp only [ternlogEmit]; split
  · exact ht
  · split
    · exact ht
    · exact ⟨⟨trivial, rfl, hnot, ht⟩, ⟨trivial, rfl, hnot, ht⟩, ⟨trivial, rfl, hnot, ht⟩,
        ternlogGo_isLegal target t zeroVal ht hand hor imm 8 none (fun _ h => by cases h)⟩

private theorem ternlogGo_wp (t : Ty) (zeroVal : Val t)
    (hzero : ∀ x : Val t, lift2 (· ||| ·) (· || ·) t zeroVal x = x)
    (imm : BitVec 8) (a b c : Val t) :
    let fnot := lift1 (~~~ ·) (! ·) t
    let fand := lift2 (· &&& ·) (· && ·) t
    let for_ := lift2 (· ||| ·) (· || ·) t
    ∀ k (_hk : k ≤ 8) acc (v0 : Val t),
      (∀ e p, acc = some e → p v0 → e.wp (fnot c, fnot b, fnot a, a, b, c, ()) p) →
      (acc = none → v0 = zeroVal) →
      ∀ p, p (([0, 1, 2, 3, 4, 5, 6, 7].drop (8 - k)).foldl (fun cur i =>
        if imm.getLsbD i then
          for_ cur (fand (fand (if i / 4 % 2 == 1 then a else fnot a)
                               (if i / 2 % 2 == 1 then b else fnot b))
                         (if i % 2 == 1 then c else fnot c))
        else cur) v0) →
      (ternlogGo t zeroVal imm k acc).wp (fnot c, fnot b, fnot a, a, b, c, ()) p
  | 0, _, some e, _, hacc, _, p, hp => hacc e p rfl hp
  | 0, _, none, _, _, hnone, p, hp => by
    dsimp only [ternlogGo, Emit.wp]; simpa [hnone rfl] using hp
  | k + 1, hk, acc, v0, hacc, hnone, p, hp => by
    have hdrop : [0, 1, 2, 3, 4, 5, 6, 7].drop (8 - (k + 1)) =
        (7 - k) :: [0, 1, 2, 3, 4, 5, 6, 7].drop (8 - k) := by
      rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · omega
    rw [hdrop, List.foldl_cons] at hp
    dsimp only [ternlogGo]
    by_cases hbit : imm.getLsbD (7 - k) = true
    · simp only [hbit, ↓reduceIte] at hp ⊢
      refine ternlogGo_wp t zeroVal hzero imm a b c k (by omega) _ _
        (fun e' q he' hq => ?_) (fun h => by cases h) p hp
      cases he'
      cases acc with
      | none =>
        have hv0 := hnone rfl; subst hv0; rw [hzero] at hq; dsimp only [Emit.wp]
        cases h1 : (7 - k) / 4 % 2 == 1 <;> cases h2 : (7 - k) / 2 % 2 == 1 <;>
          cases h3 : (7 - k) % 2 == 1 <;>
          (rw [h1, h2, h3] at hq
           simp only [Bool.false_eq_true, ↓reduceIte] at hq ⊢
           dsimp only [Emit.wp, OpCode.wp] at hq ⊢; exact hq)
      | some prev =>
        dsimp only [Emit.wp]; refine hacc prev _ rfl ?_
        cases h1 : (7 - k) / 4 % 2 == 1 <;> cases h2 : (7 - k) / 2 % 2 == 1 <;>
          cases h3 : (7 - k) % 2 == 1 <;>
          (rw [h1, h2, h3] at hq
           simp only [Bool.false_eq_true, ↓reduceIte] at hq ⊢
           dsimp only [Emit.wp, OpCode.wp] at hq ⊢; exact hq)
    · simp only [hbit] at hp ⊢
      exact ternlogGo_wp t zeroVal hzero imm a b c k (by omega) acc v0 hacc hnone p hp

/-- Single-pass `isLegal + Wf + wp + callsOk` bundle for `ternlogBoolEmit`. -/
theorem ternlogBoolEmit_bundle (target : LegalTarget) (imm : BitVec 8) :
    LegalEmitSpec target (ternlogBoolEmit imm)
      (fun (a, b, c, ()) p => p (ternaryLogicBool a b c imm)) :=
  (ternlogBoolEmit imm).bundle target
    (ternlogEmit_isLegal target .bool false true rfl rfl (fun _ => rfl) (fun _ => rfl) imm)
    (fun (a, b, c, ()) p hp => by
      dsimp only [ternlogBoolEmit, ternlogEmit]; split
      · rename_i h0; have := beq_iff_eq.mp h0; subst this
        dsimp only [Emit.wp, ternaryLogicBool] at hp ⊢; rw [BitVec.getLsbD_zero] at hp; exact hp
      · split
        · rename_i hff; have := beq_iff_eq.mp hff; subst this
          have hall : ∀ x y z : Bool, ternaryLogicBool x y z 0xff#8 = true := by decide
          dsimp only [Emit.wp] at hp ⊢; rwa [hall] at hp
        · dsimp only [Emit.wp, Tup.get, OpCode.wp]
          refine ternlogGo_wp .bool false (fun _ => rfl) imm a b c 8 (Nat.le_refl _) none false
            (fun _ _ h => by cases h) (fun _ => rfl) p ?_
          have hfold : ∀ (va vb vc : Bool) (im : BitVec 8),
              ([0, 1, 2, 3, 4, 5, 6, 7].foldl (fun cur i =>
                if im.getLsbD i then
                  cur || ((if i / 4 % 2 == 1 then va else !va) &&
                          (if i / 2 % 2 == 1 then vb else !vb) &&
                          (if i % 2 == 1 then vc else !vc))
                else cur) false) = ternaryLogicBool va vb vc im := by
            intro va vb vc im; cases va <;> cases vb <;> cases vc <;>
              (dsimp only [ternaryLogicBool]; simp)
          dsimp only [lift1, lift2]
          rw [show [0, 1, 2, 3, 4, 5, 6, 7].drop 0 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl, hfold]
          exact hp)

/-- Single-pass `isLegal + Wf + wp + callsOk` bundle for `ternlogBitsEmit`. -/
theorem ternlogBitsEmit_bundle (target : LegalTarget) {w : Nat} (hw : w ∈ target.bitWidths)
    (imm : BitVec 8) :
    LegalEmitSpec target (ternlogBitsEmit w imm)
      (fun (a, b, c, ()) p => p (ternaryLogic a b c imm)) :=
  (ternlogBitsEmit w imm).bundle target
    (ternlogEmit_isLegal target (.bits w) 0#w (BitVec.allOnes w)
      (by simpa [LegalTarget.isLegalTy] using hw)
      (by dsimp only [LegalTarget.isLegalOp]; simp [hw])
      (fun _ => by dsimp only [LegalTarget.isLegalOp]; simp [hw])
      (fun _ => by dsimp only [LegalTarget.isLegalOp]; simp [hw]) imm)
    (fun (a, b, c, ()) p hp => by
      dsimp only [ternlogBitsEmit, ternlogEmit]; split
      · rename_i h0; have := beq_iff_eq.mp h0; subst this
        dsimp only [Emit.wp] at hp ⊢; rwa [ternaryLogic_zero] at hp
      · split
        · rename_i hff; have := beq_iff_eq.mp hff; subst this
          dsimp only [Emit.wp] at hp ⊢; rwa [ternaryLogic_allOnes] at hp
        · dsimp only [Emit.wp, Tup.get, OpCode.wp]
          refine ternlogGo_wp (.bits w) 0#w (fun x => BitVec.zero_or (x := x)) imm a b c 8
            (Nat.le_refl _) none 0#w (fun _ _ h => by cases h) (fun _ => rfl) p ?_
          dsimp only [lift1, lift2]
          rw [show [0, 1, 2, 3, 4, 5, 6, 7].drop 0 = List.range 8 from rfl]
          exact hp)

/-! ## 3. PHOAS-indexed single- and multi-output bundles (`PhoasEmitSpec`, `PhoasEmitNSpec`) -/

/-- 4-in-1 specification directly over a single-output PHOAS builder (`legCond` guards only
`isLegal`, so `wf`, `wp`, and `callsOk` apply unconditionally without target hypotheses). -/
structure PhoasEmitSpec (target : LegalTarget) (legCond : Prop) (inTys : List Ty) (t : Ty)
    (build : ∀ {V : Ty → Type} {L : List Ty → Type} {rs : List Ty},
      Tup (Arg V) inTys → (Arg V t → Expr V L rs) → Expr V L rs)
    (sem : Tup Val inTys → (Val t → Prop) → Prop) : Prop where
  isLegal : legCond → ∀ {Γ Δ rs} (env : Tup (Arg K) inTys), ArgsNormal target Γ env →
    ∀ {k : Arg K t → Expr K KL rs},
      IsLegalCont target Γ Δ (fun Γ' r => ArgNormal target Γ' t r) k →
      (toTFlat (build env k) Γ.length Δ.length).isLegal target Γ Δ = true
  wf : ∀ {V₁ V₂ L₁ L₂ rs} {G : Ctx V₁ V₂} {D : Ctx L₁ L₂}
    {env₁ : Tup (Arg V₁) inTys} {env₂ : Tup (Arg V₂) inTys},
    TRel (ArgRel G) env₁ env₂ →
    ∀ {k₁ : Arg V₁ t → Expr V₁ L₁ rs} {k₂ : Arg V₂ t → Expr V₂ L₂ rs},
      (∀ {G'}, (∀ p ∈ G, p ∈ G') → ∀ y₁ y₂, ArgRel G' t y₁ y₂ → Wf G' D (k₁ y₁) (k₂ y₂)) →
      Wf G D (build env₁ k₁) (build env₂ k₂)
  wp : ∀ {Γ rs Q X m} (env : Tup (Arg Val) inTys) {k : Arg Val t → Expr Val Cont rs},
    sem (valsTup env) (fun v => ∀ r, r.val = v → LeanQbe.T.wp Γ Q X (k r) m) →
    LeanQbe.T.wp Γ Q X (build env k) m
  callsOk : ∀ {allowed exits rs} (env : Tup (Arg (fun _ => Unit)) inTys)
    {k : Arg (fun _ => Unit) t → Expr (fun _ => Unit) (fun _ => Unit) rs},
    (∀ r, (k r).callsOk allowed exits) →
    (build env k).callsOk allowed exits

/-- 4-in-1 specification directly over a multi-output PHOAS builder. -/
structure PhoasEmitNSpec (target : LegalTarget) (legCond : Prop) (inTys outTys : List Ty)
    (build : ∀ {V : Ty → Type} {L : List Ty → Type} {rs : List Ty},
      Tup (Arg V) inTys → (Tup (Arg V) outTys → Expr V L rs) → Expr V L rs)
    (sem : Tup Val inTys → (Tup Val outTys → Prop) → Prop) : Prop where
  isLegal : legCond → ∀ {Γ Δ rs} (env : Tup (Arg K) inTys), ArgsNormal target Γ env →
    ∀ {k : Tup (Arg K) outTys → Expr K KL rs},
      IsLegalCont target Γ Δ (fun Γ' ys => ArgsNormal target Γ' ys) k →
      (toTFlat (build env k) Γ.length Δ.length).isLegal target Γ Δ = true
  wf : ∀ {V₁ V₂ L₁ L₂ rs} {G : Ctx V₁ V₂} {D : Ctx L₁ L₂}
    {env₁ : Tup (Arg V₁) inTys} {env₂ : Tup (Arg V₂) inTys},
    TRel (ArgRel G) env₁ env₂ →
    ∀ {k₁ : Tup (Arg V₁) outTys → Expr V₁ L₁ rs} {k₂ : Tup (Arg V₂) outTys → Expr V₂ L₂ rs},
      (∀ {G'}, (∀ p ∈ G, p ∈ G') → ∀ ys₁ ys₂, TRel (ArgRel G') ys₁ ys₂ →
        Wf G' D (k₁ ys₁) (k₂ ys₂)) →
      Wf G D (build env₁ k₁) (build env₂ k₂)
  wp : ∀ {Γ rs Q X m} (env : Tup (Arg Val) inTys) {k : Tup (Arg Val) outTys → Expr Val Cont rs},
    sem (valsTup env) (fun vs => ∀ ys, valsTup ys = vs → LeanQbe.T.wp Γ Q X (k ys) m) →
    LeanQbe.T.wp Γ Q X (build env k) m
  callsOk : ∀ {allowed exits rs} (env : Tup (Arg (fun _ => Unit)) inTys)
    {k : Tup (Arg (fun _ => Unit)) outTys → Expr (fun _ => Unit) (fun _ => Unit) rs},
    (∀ ys, (k ys).callsOk allowed exits) →
    (build env k).callsOk allowed exits

private theorem Emit.phoasBundle (target : LegalTarget) (legCond : Prop)
    {inTys : List Ty} {t : Ty} (e : Emit inTys t)
    (build : ∀ {V : Ty → Type} {L : List Ty → Type} {rs : List Ty},
      Tup (Arg V) inTys → (Arg V t → Expr V L rs) → Expr V L rs)
    {sem : Tup Val inTys → (Val t → Prop) → Prop}
    (heq : ∀ {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
      (env : Tup (Arg V) inTys) (k : Arg V t → Expr V L rs), e.run env k = build env k)
    (hleg : legCond → e.IsLegal target)
    (hsem : ∀ env p, sem env p → e.wp env p) :
    PhoasEmitSpec target legCond inTys t build sem :=
  ⟨fun hc _ _ _ env henv _ hk => heq env _ ▸ e.run_isLegal target env (hleg hc) henv hk,
   fun henv k₁ k₂ hk => heq _ k₁ ▸ heq _ k₂ ▸ e.run_wf henv hk,
   fun env _ hpost => heq env _ ▸ e.run_wp env (hsem _ _ hpost),
   fun env _ hk => heq env _ ▸ e.run_callsOk env hk⟩

private theorem Emit.phoasBundlePure (target : LegalTarget) (legCond : Prop)
    {inTys : List Ty} {t : Ty} (e : Emit inTys t)
    (build : ∀ {V : Ty → Type} {L : List Ty → Type} {rs : List Ty},
      Tup (Arg V) inTys → (Arg V t → Expr V L rs) → Expr V L rs)
    (f : Tup Val inTys → Val t)
    (heq : ∀ {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
      (env : Tup (Arg V) inTys) (k : Arg V t → Expr V L rs), e.run env k = build env k)
    (hleg : legCond → e.IsLegal target)
    (hsem : ∀ env, e.wp env (fun r => r = f env)) :
    PhoasEmitSpec target legCond inTys t build (fun env p => p (f env)) :=
  e.phoasBundle target legCond build heq hleg fun env _ hp =>
    e.wp_mono (fun r (hr : r = f env) => hr.symm ▸ hp) (hsem env)

private inductive EmitAtom (inTys : List Ty) : Ty → Type where
  | arg {t : Ty} (i : Member t inTys) : EmitAtom inTys t
  | imm {t : Ty} (v : Val t) : EmitAtom inTys t

private noncomputable def EmitAtom.eval {V : Ty → Type} {inTys : List Ty} :
    {t : Ty} → EmitAtom inTys t → Tup (Arg V) inTys → Arg V t
  | _, .arg i, env => env.get i
  | _, .imm v, _ => .imm v

private noncomputable def EmitAtom.evalVal {inTys : List Ty} :
    {t : Ty} → EmitAtom inTys t → Tup Val inTys → Val t
  | _, .arg i, env => env.get i
  | _, .imm v, _ => v

private noncomputable def EmitAtom.evalTup {V : Ty → Type} {inTys : List Ty} :
    {outTys : List Ty} → Tup (EmitAtom inTys) outTys → Tup (Arg V) inTys → Tup (Arg V) outTys
  | [], (), _ => ()
  | _ :: _, (a, as), env => (a.eval env, EmitAtom.evalTup as env)

private noncomputable def EmitAtom.evalValTup {inTys : List Ty} :
    {outTys : List Ty} → Tup (EmitAtom inTys) outTys → Tup Val inTys → Tup Val outTys
  | [], (), _ => ()
  | _ :: _, (a, as), env => (a.evalVal env, EmitAtom.evalValTup as env)

private noncomputable def EmitAtom.TupIsLegal (target : LegalTarget) {inTys : List Ty} :
    {outTys : List Ty} → Tup (EmitAtom inTys) outTys → Prop
  | [], () => True
  | _ :: _, (.arg _, as) => EmitAtom.TupIsLegal target as
  | t :: _, (.imm _, as) => target.isLegalTy t = true ∧ EmitAtom.TupIsLegal target as

private inductive EmitN : List Ty → List Ty → Type where
  | ret  {inTys outTys : List Ty} (outs : Tup (EmitAtom inTys) outTys) : EmitN inTys outTys
  | letE {inTys : List Ty} {a : Ty} {outTys : List Ty}
      (rhs : Emit inTys a) (body : EmitN (a :: inTys) outTys) : EmitN inTys outTys
  | seq  {inTys midTys outTys : List Ty}
      (first : EmitN inTys midTys) (rest : EmitN (midTys ++ inTys) outTys) : EmitN inTys outTys

private noncomputable def EmitN.run {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} :
    {inTys outTys : List Ty} → EmitN inTys outTys →
    Tup (Arg V) inTys → (Tup (Arg V) outTys → Expr V L rs) → Expr V L rs
  | _, _, .ret outs, env, k => k (EmitAtom.evalTup outs env)
  | _, _, .letE rhs body, env, k => rhs.run env fun x => body.run (x, env) k
  | _, _, .seq first rest, env, k => first.run env fun mid => rest.run (tupAppend mid env) k

private noncomputable def EmitN.wp : {inTys outTys : List Ty} → EmitN inTys outTys →
    Tup Val inTys → (Tup Val outTys → Prop) → Prop
  | _, _, .ret outs, env, post => post (EmitAtom.evalValTup outs env)
  | _, _, .letE rhs body, env, post => rhs.wp env fun x => body.wp (x, env) post
  | _, _, .seq first rest, env, post =>
    first.wp env fun mid => rest.wp (tupAppend mid env) post

private noncomputable def EmitN.IsLegal (target : LegalTarget) :
    {inTys outTys : List Ty} → EmitN inTys outTys → Prop
  | _, _, .ret outs => EmitAtom.TupIsLegal target outs
  | _, _, .letE rhs body => rhs.IsLegal target ∧ body.IsLegal target
  | _, _, .seq first rest => first.IsLegal target ∧ rest.IsLegal target

private theorem argsNormal_tupAppend_local {target : LegalTarget} {Γ : List (Ty × VarKind)} :
    ∀ {as bs : List Ty} {xs : Tup (Arg K) as} {ys : Tup (Arg K) bs},
      ArgsNormal target Γ xs → ArgsNormal target Γ ys → ArgsNormal target Γ (tupAppend xs ys)
  | [], _, (), _, _, hy => hy
  | _ :: _, _, (_, _), _, hx, hy => ⟨hx.1, argsNormal_tupAppend_local hx.2 hy⟩

private theorem trel_tupAppend_local {V₁ V₂ : Ty → Type} {G : Ctx V₁ V₂} :
    ∀ {as bs : List Ty} {xs₁ : Tup (Arg V₁) as} {xs₂ : Tup (Arg V₂) as}
      {ys₁ : Tup (Arg V₁) bs} {ys₂ : Tup (Arg V₂) bs},
      TRel (ArgRel G) xs₁ xs₂ → TRel (ArgRel G) ys₁ ys₂ →
      TRel (ArgRel G) (tupAppend xs₁ ys₁) (tupAppend xs₂ ys₂)
  | [], _, (), (), _, _, _, hy => hy
  | _ :: _, _, _, _, _, _, hx, hy =>
    let c := trel_cons_elim hx
    .cons c.1 (trel_tupAppend_local c.2 hy)

private theorem valsTup_tupAppend_local :
    ∀ {as bs : List Ty} (xs : Tup (Arg Val) as) (ys : Tup (Arg Val) bs),
      valsTup (tupAppend xs ys) = tupAppend (valsTup xs) (valsTup ys)
  | [], _, (), _ => rfl
  | _ :: _, _, (x, xs), ys => congrArg (x.val, ·) (valsTup_tupAppend_local xs ys)

private theorem evalTup_argsNormal {target : LegalTarget} {Γ : List (Ty × VarKind)}
    {inTys : List Ty} {env : Tup (Arg K) inTys} (henv : ArgsNormal target Γ env) :
    ∀ {outTys : List Ty} (outs : Tup (EmitAtom inTys) outTys),
      EmitAtom.TupIsLegal target outs →
      ArgsNormal target Γ (EmitAtom.evalTup outs env)
  | [], (), _ => trivial
  | _ :: _, (.arg i, as), hleg => ⟨argsNormal_get henv i, evalTup_argsNormal henv as hleg⟩
  | _ :: _, (.imm _, as), hleg =>
    ⟨hleg.1, evalTup_argsNormal henv as hleg.2⟩

private theorem evalTup_trel {V₁ V₂ : Ty → Type} {G : Ctx V₁ V₂} {inTys : List Ty}
    {env₁ : Tup (Arg V₁) inTys} {env₂ : Tup (Arg V₂) inTys} (henv : TRel (ArgRel G) env₁ env₂) :
    ∀ {outTys : List Ty} (outs : Tup (EmitAtom inTys) outTys),
      TRel (ArgRel G) (EmitAtom.evalTup outs env₁) (EmitAtom.evalTup outs env₂)
  | [], () => .nil
  | _ :: _, (.arg i, as) => .cons (trel_get henv i) (evalTup_trel henv as)
  | _ :: _, (.imm v, as) => .cons (.imm v) (evalTup_trel henv as)

private theorem evalTup_valsTup {inTys : List Ty} (env : Tup (Arg Val) inTys) :
    ∀ {outTys : List Ty} (outs : Tup (EmitAtom inTys) outTys),
      valsTup (EmitAtom.evalTup outs env) = EmitAtom.evalValTup outs (valsTup env)
  | [], () => rfl
  | _ :: _, (.arg i, as) => Prod.ext (valsTup_get env i) (evalTup_valsTup env as)
  | _ :: _, (.imm _, as) => congrArg (_ , ·) (evalTup_valsTup env as)

private theorem EmitN.run_isLegal (target : LegalTarget) :
    ∀ {inTys outTys : List Ty} (e : EmitN inTys outTys)
      {Γ : List (Ty × VarKind)} {Δ : List (List Ty)} {rs : List Ty}
      (env : Tup (Arg K) inTys),
      e.IsLegal target → ArgsNormal target Γ env →
      ∀ {k : Tup (Arg K) outTys → Expr K KL rs},
        IsLegalCont target Γ Δ (fun Γ' ys => ArgsNormal target Γ' ys) k →
        (toTFlat (e.run env k) Γ.length Δ.length).isLegal target Γ Δ = true
  | _, _, .ret outs, Γ, _, _, _, hleg, henv, _, hk =>
    hk Γ _ (CtxExtends.refl Γ) (evalTup_argsNormal henv outs hleg)
  | _, _, .letE rhs body, _, _, _, env, hleg, henv, _, hk =>
    rhs.run_isLegal target env hleg.1 henv fun _ x h1 hx =>
      body.run_isLegal target (x, env) hleg.2 ⟨hx, henv.mono h1⟩ fun Γ2 ys h2 hys =>
        hk Γ2 ys (h1.trans h2) hys
  | _, _, .seq first rest, _, _, _, env, hleg, henv, _, hk =>
    first.run_isLegal target env hleg.1 henv fun _ mid h1 hmid =>
      rest.run_isLegal target (tupAppend mid env) hleg.2
        (argsNormal_tupAppend_local hmid (henv.mono h1)) fun Γ2 ys h2 hys =>
          hk Γ2 ys (h1.trans h2) hys

private theorem EmitN.run_wf :
    ∀ {inTys outTys : List Ty} (e : EmitN inTys outTys)
      {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
      {G : Ctx V₁ V₂} {D : Ctx L₁ L₂}
      {env₁ : Tup (Arg V₁) inTys} {env₂ : Tup (Arg V₂) inTys},
      TRel (ArgRel G) env₁ env₂ →
      ∀ {k₁ : Tup (Arg V₁) outTys → Expr V₁ L₁ rs} {k₂ : Tup (Arg V₂) outTys → Expr V₂ L₂ rs},
        (∀ {G'}, (∀ p ∈ G, p ∈ G') → ∀ ys₁ ys₂, TRel (ArgRel G') ys₁ ys₂ →
          Wf G' D (k₁ ys₁) (k₂ ys₂)) →
        Wf G D (e.run env₁ k₁) (e.run env₂ k₂)
  | _, _, .ret outs, _, _, _, _, _, _, _, _, _, henv, _, _, hk =>
    hk (fun _ h => h) _ _ (evalTup_trel henv outs)
  | _, _, .letE rhs body, _, _, _, _, _, _, _, _, _, henv, _, _, hk =>
    rhs.run_wf henv fun h1 _ _ hx =>
      body.run_wf (.cons hx (TRel_argRel_weaken' h1 henv)) fun h2 ys₁ ys₂ hys =>
        hk (sub_trans h1 h2) ys₁ ys₂ hys
  | _, _, .seq first rest, _, _, _, _, _, _, _, _, _, henv, _, _, hk =>
    first.run_wf henv fun h1 _ _ hmid =>
      rest.run_wf (trel_tupAppend_local hmid (TRel_argRel_weaken' h1 henv)) fun h2 ys₁ ys₂ hys =>
        hk (sub_trans h1 h2) ys₁ ys₂ hys

private theorem EmitN.wp_mono : ∀ {inTys outTys : List Ty} (e : EmitN inTys outTys)
    {env : Tup Val inTys} {p q : Tup Val outTys → Prop},
    (∀ vs, p vs → q vs) → e.wp env p → e.wp env q
  | _, _, .ret _, _, _, _, hpq, h => hpq _ h
  | _, _, .letE rhs body, _, _, _, hpq, h =>
    rhs.wp_mono (fun _ hx => body.wp_mono hpq hx) h
  | _, _, .seq first rest, _, _, _, hpq, h =>
    first.wp_mono (fun _ hm => rest.wp_mono hpq hm) h

private theorem EmitN.run_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64} :
    ∀ {inTys outTys : List Ty} (e : EmitN inTys outTys)
      (env : Tup (Arg Val) inTys) {k : Tup (Arg Val) outTys → Expr Val Cont rs},
      e.wp (valsTup env) (fun vs => ∀ ys, valsTup ys = vs → LeanQbe.T.wp Γ Q X (k ys) m) →
      LeanQbe.T.wp Γ Q X (e.run env k) m
  | _, _, .ret outs, env, _, hpost => hpost _ (evalTup_valsTup env outs)
  | _, _, .letE rhs body, env, _, hpost =>
    rhs.run_wp env <| rhs.wp_mono (fun _ hx rx hrx =>
      body.run_wp (rx, env) (by dsimp only [valsTup, Tup.map]; rw [hrx]; exact hx)) hpost
  | _, _, .seq first rest, env, _, hpost =>
    first.run_wp env <| first.wp_mono (fun _ hm rmid hrmid =>
      rest.run_wp (tupAppend rmid env) (by
        rw [valsTup_tupAppend_local, hrmid]; exact hm)) hpost

private theorem EmitN.run_callsOk {allowed : List SigEntry} {exits : List Sym} {rs : List Ty} :
    ∀ {inTys outTys : List Ty} (e : EmitN inTys outTys)
      (env : Tup (Arg (fun _ => Unit)) inTys)
      {k : Tup (Arg (fun _ => Unit)) outTys → Expr (fun _ => Unit) (fun _ => Unit) rs},
      (∀ ys, (k ys).callsOk allowed exits) →
      (e.run env k).callsOk allowed exits
  | _, _, .ret outs, env, _, hk => hk (EmitAtom.evalTup outs env)
  | _, _, .letE rhs body, env, _, hk =>
    rhs.run_callsOk env fun x => body.run_callsOk (x, env) hk
  | _, _, .seq first rest, env, _, hk =>
    first.run_callsOk env fun mid => rest.run_callsOk (tupAppend mid env) hk

private theorem EmitN.phoasBundle (target : LegalTarget) (legCond : Prop)
    {inTys outTys : List Ty} (e : EmitN inTys outTys)
    (build : ∀ {V : Ty → Type} {L : List Ty → Type} {rs : List Ty},
      Tup (Arg V) inTys → (Tup (Arg V) outTys → Expr V L rs) → Expr V L rs)
    {sem : Tup Val inTys → (Tup Val outTys → Prop) → Prop}
    (heq : ∀ {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
      (env : Tup (Arg V) inTys) (k : Tup (Arg V) outTys → Expr V L rs), e.run env k = build env k)
    (hleg : legCond → e.IsLegal target)
    (hsem : ∀ env p, sem env p → e.wp env p) :
    PhoasEmitNSpec target legCond inTys outTys build sem :=
  ⟨fun hc _ _ _ env henv _ hk => heq env _ ▸ e.run_isLegal target env (hleg hc) henv hk,
   fun henv k₁ k₂ hk => heq _ k₁ ▸ heq _ k₂ ▸ e.run_wf henv hk,
   fun env _ hp => heq env _ ▸ e.run_wp env (hsem _ _ hp),
   fun env _ hk => heq env _ ▸ e.run_callsOk env hk⟩

private theorem EmitN.phoasBundlePure (target : LegalTarget) (legCond : Prop)
    {inTys outTys : List Ty} (e : EmitN inTys outTys)
    (build : ∀ {V : Ty → Type} {L : List Ty → Type} {rs : List Ty},
      Tup (Arg V) inTys → (Tup (Arg V) outTys → Expr V L rs) → Expr V L rs)
    (f : Tup Val inTys → Tup Val outTys)
    (heq : ∀ {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
      (env : Tup (Arg V) inTys) (k : Tup (Arg V) outTys → Expr V L rs), e.run env k = build env k)
    (hleg : legCond → e.IsLegal target)
    (hsem : ∀ env, e.wp env (fun rs => rs = f env)) :
    PhoasEmitNSpec target legCond inTys outTys build (fun env p => p (f env)) :=
  e.phoasBundle target legCond build heq hleg fun env _ hp =>
    e.wp_mono (fun rs (hr : rs = f env) => hr.symm ▸ hp) (hsem env)

private abbrev m0 {t : Ty} {xs : List Ty} : Member t (t :: xs) := .here
private abbrev m1 {t x0 : Ty} {xs : List Ty} : Member t (x0 :: t :: xs) := .there m0
private abbrev m2 {t x0 x1 : Ty} {xs : List Ty} : Member t (x0 :: x1 :: t :: xs) := .there m1
private abbrev m3 {t x0 x1 x2 : Ty} {xs : List Ty} :
    Member t (x0 :: x1 :: x2 :: t :: xs) := .there m2
private abbrev m4 {t x0 x1 x2 x3 : Ty} {xs : List Ty} :
    Member t (x0 :: x1 :: x2 :: x3 :: t :: xs) := .there m3
private abbrev m5 {t x0 x1 x2 x3 x4 : Ty} {xs : List Ty} :
    Member t (x0 :: x1 :: x2 :: x3 :: x4 :: t :: xs) := .there m4
private abbrev m6 {t x0 x1 x2 x3 x4 x5 : Ty} {xs : List Ty} :
    Member t (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: t :: xs) := .there m5
private abbrev m7 {t x0 x1 x2 x3 x4 x5 x6 : Ty} {xs : List Ty} :
    Member t (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: t :: xs) := .there m6
private abbrev m8 {t x0 x1 x2 x3 x4 x5 x6 x7 : Ty} {xs : List Ty} :
    Member t (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: t :: xs) := .there m7
private abbrev m9 {t x0 x1 x2 x3 x4 x5 x6 x7 x8 : Ty} {xs : List Ty} :
    Member t (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: t :: xs) := .there m8
private abbrev m10 {t x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : Ty} {xs : List Ty} :
    Member t (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: t :: xs) := .there m9
private abbrev m11 {t x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 : Ty} {xs : List Ty} :
    Member t (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: t :: xs) :=
  .there m10
private abbrev m12 {t x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 : Ty} {xs : List Ty} :
    Member t (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: x11 :: t :: xs) :=
  .there m11
private abbrev m13 {t x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 : Ty} {xs : List Ty} :
    Member t (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: x11 :: x12 ::
      t :: xs) := .there m12
private abbrev m14 {t x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 : Ty} {xs : List Ty} :
    Member t (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: x11 :: x12 ::
      x13 :: t :: xs) := .there m13
private abbrev m15 {t x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Ty} {xs : List Ty} :
    Member t (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: x11 :: x12 ::
      x13 :: x14 :: t :: xs) := .there m14

/-! ## 4. Consolidated straight-line `LegalBase` and `LegalTrees` emitter bundles -/

/-! ### `emitCountModMul` -/

private noncomputable def countModMulEmit (w n : Nat) : Emit [.bits w] (.bits w) :=
  let s := Nat.log2 n
  let M := 2 ^ (w + s + 1) / n + 1
  let m := BitVec.ofNat w (M - 2 ^ w)
  .let2 (.umulw w) (.arg .here) (.imm m) <|
    let x : Emit [.bits w, .bits w, .bits w] (.bits w) := .arg (.there (.there .here))
    let hi : Emit [.bits w, .bits w, .bits w] (.bits w) := .arg (.there .here)
    let t2 := .op2 (.lshr (.bits w)) (.op2 (.sub (.bits w)) x hi) (.imm 1#w)
    let t3 := .op2 (.add (.bits w)) hi t2
    let q := .op2 (.lshr (.bits w)) t3 (.imm (BitVec.ofNat w s))
    let qn := .op2 (.mul (.bits w)) q (.imm (BitVec.ofNat w n))
    .op2 (.sub (.bits w)) x qn

/-- Pure value computed by `emitCountModMul w n`. -/
@[expose] noncomputable def countModMulPure (w n : Nat) (x : BitVec w) : BitVec w :=
  let s := Nat.log2 n
  let M := 2 ^ (w + s + 1) / n + 1
  let m := BitVec.ofNat w (M - 2 ^ w)
  let hi := BitVec.ofNat w (x.toNat * m.toNat / 2 ^ w)
  let t2 := (x - hi) >>> ((1#w : BitVec w).toNat % w)
  let q := (hi + t2) >>> ((BitVec.ofNat w s).toNat % w)
  x - q * BitVec.ofNat w n

/-- 4-in-1 bundle for `emitCountModMul`. -/
theorem emitCountModMul_bundle (target : LegalTarget) (w n : Nat) :
    PhoasEmitSpec target (w ∈ target.bitWidths ∧ 0 < w) [.bits w] (.bits w)
      (fun (x, ()) k => emitCountModMul w n x k)
      (fun (x, ()) p => p (countModMulPure w n x)) :=
  (countModMulEmit w n).phoasBundlePure target _ _ (fun (x, ()) => countModMulPure w n x)
    (fun (_, ()) _ => rfl)
    (fun ⟨hw, hwpos⟩ => by
      dsimp only [countModMulEmit, Emit.IsLegal, OpCode.isPackBridge,
        LegalTarget.isLegalOp, LegalTarget.isLegalTy]
      simp [hw, hwpos])
    (fun (_, ()) => rfl)

/-! ### 128-bit lane / byte converters (`words2ToDwords4`, `dwords4ToWords2`, `dwordToBytes4`,
`bytes4ToDword`) -/

private noncomputable def words2ToDwords4Emit : EmitN [i64, i64] [i32, i32, i32, i32] :=
  .letE (.op1 (.trunc 64 32) (.arg m0)) <|
  .letE (.op1 (.trunc 64 32) (.op2 (.lshr i64) (.arg m1) (.imm 32#64))) <|
  .letE (.op1 (.trunc 64 32) (.arg m3)) <|
  .letE (.op1 (.trunc 64 32) (.op2 (.lshr i64) (.arg m4) (.imm 32#64))) <|
  .ret (.arg m3, .arg m2, .arg m1, .arg m0, ())

/-- 4-in-1 bundle for `words2ToDwords4`. -/
theorem words2ToDwords4_bundle (target : LegalTarget) :
    PhoasEmitNSpec target (32 ∈ target.bitWidths ∧ 64 ∈ target.bitWidths)
      [i64, i64] [i32, i32, i32, i32]
      (fun (w0, w1, ()) k => words2ToDwords4 w0 w1 fun d0 d1 d2 d3 => k (d0, d1, d2, d3, ()))
      (fun (w0, w1, ()) p =>
        p (w0.setWidth 32, (w0 >>> 32).setWidth 32, w1.setWidth 32, (w1 >>> 32).setWidth 32, ())) :=
  words2ToDwords4Emit.phoasBundlePure target _ _
    (fun (w0, w1, ()) =>
      (w0.setWidth 32, (w0 >>> 32).setWidth 32, w1.setWidth 32, (w1 >>> 32).setWidth 32, ()))
    (fun (_, _, ()) _ => rfl)
    (fun ⟨h32, h64⟩ => by
      dsimp only [words2ToDwords4Emit, EmitN.IsLegal, Emit.IsLegal, EmitAtom.TupIsLegal,
        OpCode.isPackBridge, LegalTarget.isLegalOp, LegalTarget.isLegalTy]
      simp [h32, h64])
    (fun (_, _, ()) => by
      dsimp only [words2ToDwords4Emit, EmitN.wp, Emit.wp, OpCode.wp, lift2,
        EmitAtom.evalValTup, EmitAtom.evalVal, Tup.get]
      have hm : (32#64).toNat % 64 = 32 := by decide
      rw [hm]; rfl)

private noncomputable def dwords4ToWords2Emit : EmitN [i32, i32, i32, i32] [i64, i64] :=
  .letE (.op2 (.or i64) (.op1 (.zext 32 64) (.arg m0))
    (.op2 (.shl i64) (.op1 (.zext 32 64) (.arg m1)) (.imm 32#64))) <|
  .letE (.op2 (.or i64) (.op1 (.zext 32 64) (.arg m3))
    (.op2 (.shl i64) (.op1 (.zext 32 64) (.arg m4)) (.imm 32#64))) <|
  .ret (.arg m1, .arg m0, ())

/-- 4-in-1 bundle for `dwords4ToWords2`. -/
theorem dwords4ToWords2_bundle (target : LegalTarget) :
    PhoasEmitNSpec target (32 ∈ target.bitWidths ∧ 64 ∈ target.bitWidths)
      [i32, i32, i32, i32] [i64, i64]
      (fun (d0, d1, d2, d3, ()) k => dwords4ToWords2 d0 d1 d2 d3 fun w0 w1 => k (w0, w1, ()))
      (fun (d0, d1, d2, d3, ()) p =>
        p (d0.setWidth 64 ||| (d1.setWidth 64 <<< 32),
           d2.setWidth 64 ||| (d3.setWidth 64 <<< 32), ())) :=
  dwords4ToWords2Emit.phoasBundlePure target _ _
    (fun (d0, d1, d2, d3, ()) =>
      (d0.setWidth 64 ||| (d1.setWidth 64 <<< 32),
       d2.setWidth 64 ||| (d3.setWidth 64 <<< 32), ()))
    (fun (_, _, _, _, ()) _ => rfl)
    (fun ⟨h32, h64⟩ => by
      dsimp only [dwords4ToWords2Emit, EmitN.IsLegal, Emit.IsLegal, EmitAtom.TupIsLegal,
        OpCode.isPackBridge, LegalTarget.isLegalOp, LegalTarget.isLegalTy]
      simp [h32, h64])
    (fun (_, _, _, _, ()) => by
      dsimp only [dwords4ToWords2Emit, EmitN.wp, Emit.wp, OpCode.wp, lift2,
        EmitAtom.evalValTup, EmitAtom.evalVal, Tup.get]
      have hm : (32#64).toNat % 64 = 32 := by decide
      rw [hm]; rfl)

private noncomputable def dwordToBytes4Emit : EmitN [i32] [i8, i8, i8, i8] :=
  .letE (.op1 (.trunc 32 8) (.arg m0)) <|
  .letE (.op1 (.trunc 32 8) (.op2 (.lshr i32) (.arg m1) (.imm 8#32))) <|
  .letE (.op1 (.trunc 32 8) (.op2 (.lshr i32) (.arg m2) (.imm 16#32))) <|
  .letE (.op1 (.trunc 32 8) (.op2 (.lshr i32) (.arg m3) (.imm 24#32))) <|
  .ret (.arg m3, .arg m2, .arg m1, .arg m0, ())

/-- 4-in-1 bundle for `dwordToBytes4`. -/
theorem dwordToBytes4_bundle (target : LegalTarget) :
    PhoasEmitNSpec target (8 ∈ target.bitWidths ∧ 32 ∈ target.bitWidths)
      [i32] [i8, i8, i8, i8]
      (fun (d, ()) k => dwordToBytes4 d fun b0 b1 b2 b3 => k (b0, b1, b2, b3, ()))
      (fun (d, ()) p =>
        p (d.setWidth 8, (d >>> 8).setWidth 8, (d >>> 16).setWidth 8, (d >>> 24).setWidth 8, ())) :=
  dwordToBytes4Emit.phoasBundlePure target _ _
    (fun (d, ()) =>
      (d.setWidth 8, (d >>> 8).setWidth 8, (d >>> 16).setWidth 8, (d >>> 24).setWidth 8, ()))
    (fun (_, ()) _ => rfl)
    (fun ⟨h8, h32⟩ => by
      dsimp only [dwordToBytes4Emit, EmitN.IsLegal, Emit.IsLegal, EmitAtom.TupIsLegal,
        OpCode.isPackBridge, LegalTarget.isLegalOp, LegalTarget.isLegalTy]
      simp [h8, h32])
    (fun (_, ()) => by
      dsimp only [dwordToBytes4Emit, EmitN.wp, Emit.wp, OpCode.wp, lift2,
        EmitAtom.evalValTup, EmitAtom.evalVal, Tup.get]
      have h8 : (8#32).toNat % 32 = 8 := by decide
      have h16 : (16#32).toNat % 32 = 16 := by decide
      have h24 : (24#32).toNat % 32 = 24 := by decide
      rw [h8, h16, h24]; rfl)

private noncomputable def bytes4ToDwordAt {ctx : List Ty}
    (ib0 ib1 ib2 ib3 : Member i8 ctx) : Emit ctx i32 :=
  let o1 := .op2 (.or i32) (.op1 (.zext 8 32) (.arg ib0))
    (.op2 (.shl i32) (.op1 (.zext 8 32) (.arg ib1)) (.imm 8#32))
  let o2 := .op2 (.or i32) o1
    (.op2 (.shl i32) (.op1 (.zext 8 32) (.arg ib2)) (.imm 16#32))
  .op2 (.or i32) o2
    (.op2 (.shl i32) (.op1 (.zext 8 32) (.arg ib3)) (.imm 24#32))

/-- 4-in-1 bundle for `bytes4ToDword`. -/
theorem bytes4ToDword_bundle (target : LegalTarget) :
    PhoasEmitSpec target (8 ∈ target.bitWidths ∧ 32 ∈ target.bitWidths)
      [i8, i8, i8, i8] i32
      (fun (b0, b1, b2, b3, ()) k => bytes4ToDword b0 b1 b2 b3 k)
      (fun (b0, b1, b2, b3, ()) p =>
        p ((b0.setWidth 32 ||| (b1.setWidth 32 <<< 8)) |||
           (b2.setWidth 32 <<< 16) ||| (b3.setWidth 32 <<< 24))) :=
  ((bytes4ToDwordAt m0 m1 m2 m3 : Emit [i8, i8, i8, i8] i32)).phoasBundlePure
    target _ _
    (fun (b0, b1, b2, b3, ()) =>
      (b0.setWidth 32 ||| (b1.setWidth 32 <<< 8)) |||
      (b2.setWidth 32 <<< 16) ||| (b3.setWidth 32 <<< 24))
    (fun (_, _, _, _, ()) _ => rfl)
    (fun ⟨h8, h32⟩ => by
      dsimp only [bytes4ToDwordAt, Emit.IsLegal, OpCode.isPackBridge,
        LegalTarget.isLegalOp, LegalTarget.isLegalTy]
      simp [h8, h32])
    (fun (_, _, _, _, ()) => by
      dsimp only [bytes4ToDwordAt, Emit.wp, OpCode.wp, lift2, Tup.get]
      have h8 : (8#32).toNat % 32 = 8 := by decide
      have h16 : (16#32).toNat % 32 = 16 := by decide
      have h24 : (24#32).toNat % 32 = 24 := by decide
      rw [h8, h16, h24]; rfl)

/-! ### `scalarBlendwLane` & `scalarBlendw128` -/

private noncomputable def scalarBlendwLaneAt {ctx : List Ty} (imm : BitVec 8) (idx : Nat)
    (ia ib : Member i32 ctx) : Emit ctx i32 :=
  match imm.getLsbD (2 * idx), imm.getLsbD (2 * idx + 1) with
  | false, false => .arg ia
  | true, true => .arg ib
  | true, false =>
    .op2 (.or i32)
      (.op2 (.and i32) (.arg ia) (.imm 0xffff0000#32))
      (.op2 (.and i32) (.arg ib) (.imm 0x0000ffff#32))
  | false, true =>
    .op2 (.or i32)
      (.op2 (.and i32) (.arg ia) (.imm 0x0000ffff#32))
      (.op2 (.and i32) (.arg ib) (.imm 0xffff0000#32))

/-- Pure 32-bit lane evaluation of `scalarBlendwLane`. -/
@[expose] noncomputable def scalarBlendwLanePure (imm : BitVec 8) (idx : Nat)
    (ai bi : BitVec 32) : BitVec 32 :=
  match imm.getLsbD (2 * idx), imm.getLsbD (2 * idx + 1) with
  | false, false => ai
  | true, true => bi
  | true, false => (ai &&& 0xffff0000#32) ||| (bi &&& 0x0000ffff#32)
  | false, true => (ai &&& 0x0000ffff#32) ||| (bi &&& 0xffff0000#32)

private theorem scalarBlendwLaneAt_run {V L rs ctx} (imm : BitVec 8) (idx : Nat)
    (ia ib : Member i32 ctx) (env : Tup (Arg V) ctx) (k : Arg V i32 → Expr V L rs) :
    (scalarBlendwLaneAt imm idx ia ib).run env k =
      scalarBlendwLane imm idx (env.get ia) (env.get ib) k := by
  dsimp only [scalarBlendwLaneAt, scalarBlendwLane]
  cases imm.getLsbD (2 * idx) <;> cases imm.getLsbD (2 * idx + 1) <;> rfl

private theorem scalarBlendwLaneAt_isLegal (target : LegalTarget) (h32 : 32 ∈ target.bitWidths)
    {ctx : List Ty} (imm : BitVec 8) (idx : Nat) (ia ib : Member i32 ctx) :
    (scalarBlendwLaneAt imm idx ia ib).IsLegal target := by
  dsimp only [scalarBlendwLaneAt]
  cases imm.getLsbD (2 * idx) <;> cases imm.getLsbD (2 * idx + 1) <;>
    (dsimp only [Emit.IsLegal, OpCode.isPackBridge, LegalTarget.isLegalOp, LegalTarget.isLegalTy]
     try simp [h32])

private theorem scalarBlendwLaneAt_wp {ctx : List Ty} (imm : BitVec 8) (idx : Nat)
    (ia ib : Member i32 ctx) (env : Tup Val ctx) (p : BitVec 32 → Prop)
    (hp : p (scalarBlendwLanePure imm idx (env.get ia) (env.get ib))) :
    (scalarBlendwLaneAt imm idx ia ib).wp env p := by
  dsimp only [scalarBlendwLaneAt, scalarBlendwLanePure] at hp ⊢
  cases h0 : imm.getLsbD (2 * idx) <;> cases h1 : imm.getLsbD (2 * idx + 1) <;>
    (rw [h0, h1] at hp; dsimp only [Emit.wp, OpCode.wp, lift2] at hp ⊢; exact hp)

private noncomputable def scalarBlendw128Emit (imm : BitVec 8) :
    EmitN [i32, i32, i32, i32, i32, i32, i32, i32] [i32, i32, i32, i32] :=
  .letE (scalarBlendwLaneAt imm 0 m0 m4) <|
  .letE (scalarBlendwLaneAt imm 1 m2 m6) <|
  .letE (scalarBlendwLaneAt imm 2 m4 m8) <|
  .letE (scalarBlendwLaneAt imm 3 m6 m10) <|
  .ret (.arg m3, .arg m2, .arg m1, .arg m0, ())

/-- 4-in-1 bundle for `scalarBlendw128`. -/
theorem scalarBlendw128_bundle (target : LegalTarget) (imm : BitVec 8) :
    PhoasEmitNSpec target (32 ∈ target.bitWidths)
      [i32, i32, i32, i32, i32, i32, i32, i32] [i32, i32, i32, i32]
      (fun e k =>
        let b := e.2.2.2.2
        scalarBlendw128 imm e.1 e.2.1 e.2.2.1 e.2.2.2.1 b.1 b.2.1 b.2.2.1 b.2.2.2.1
          fun r0 r1 r2 r3 => k (r0, r1, r2, r3, ()))
      (fun e p =>
        let b := e.2.2.2.2
        p (scalarBlendwLanePure imm 0 e.1 b.1,
           scalarBlendwLanePure imm 1 e.2.1 b.2.1,
           scalarBlendwLanePure imm 2 e.2.2.1 b.2.2.1,
           scalarBlendwLanePure imm 3 e.2.2.2.1 b.2.2.2.1, ())) :=
  (scalarBlendw128Emit imm).phoasBundle target _ _
    (fun e k => by
      dsimp only [scalarBlendw128Emit, scalarBlendw128, EmitN.run]
      rw [scalarBlendwLaneAt_run]; congr 1; funext r0
      rw [scalarBlendwLaneAt_run]; congr 1; funext r1
      rw [scalarBlendwLaneAt_run]; congr 1; funext r2
      rw [scalarBlendwLaneAt_run]; rfl)
    (fun h32 => ⟨scalarBlendwLaneAt_isLegal target h32 imm 0 _ _,
      scalarBlendwLaneAt_isLegal target h32 imm 1 _ _,
      scalarBlendwLaneAt_isLegal target h32 imm 2 _ _,
      scalarBlendwLaneAt_isLegal target h32 imm 3 _ _, trivial⟩)
    (fun e p hp => by
      dsimp only [scalarBlendw128Emit, EmitN.wp]
      refine scalarBlendwLaneAt_wp imm 0 _ _ _ _ ?_
      refine scalarBlendwLaneAt_wp imm 1 _ _ _ _ ?_
      refine scalarBlendwLaneAt_wp imm 2 _ _ _ _ ?_
      refine scalarBlendwLaneAt_wp imm 3 _ _ _ _ ?_
      exact hp)

/-! ### SHA-256 scalar emitters (`emitShaMix3`, `emitShaCh`, `emitShaMaj`, `emitShaRound`,
`scalarSha256rnds2`, `scalarSha256msg1`, `scalarSha256msg2`) -/

private theorem bv32_mod {n : Nat} (_h : n < 32) : (BitVec.ofNat 32 n).toNat % 32 = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private noncomputable def shaMix3At {ctx : List Ty} :
    Bool → Nat → Nat → Nat → Member i32 ctx → Emit ctx i32
  | true, n1, n2, n3, ix =>
    .letE (.op2 (.rotr i32) (.arg ix) (.imm (BitVec.ofNat 32 n1))) <|
    .letE (.op2 (.rotr i32) (.arg (.there ix)) (.imm (BitVec.ofNat 32 n2))) <|
    .letE (.op2 (.lshr i32) (.arg (.there (.there ix))) (.imm (BitVec.ofNat 32 n3))) <|
    .op2 (.xor i32) (.op2 (.xor i32) (.arg (.there (.there .here))) (.arg (.there .here)))
      (.arg .here)
  | false, n1, n2, n3, ix =>
    .letE (.op2 (.rotr i32) (.arg ix) (.imm (BitVec.ofNat 32 n1))) <|
    .letE (.op2 (.rotr i32) (.arg (.there ix)) (.imm (BitVec.ofNat 32 n2))) <|
    .letE (.op2 (.rotr i32) (.arg (.there (.there ix))) (.imm (BitVec.ofNat 32 n3))) <|
    .op2 (.xor i32) (.op2 (.xor i32) (.arg (.there (.there .here))) (.arg (.there .here)))
      (.arg .here)

private noncomputable def shaChAt {ctx : List Ty} (ix iy iz : Member i32 ctx) : Emit ctx i32 :=
  .op2 (.xor i32) (.op2 (.and i32) (.arg ix) (.arg iy))
    (.op2 (.and i32) (.op1 (.not i32) (.arg ix)) (.arg iz))

private noncomputable def shaMajAt {ctx : List Ty} (ix iy iz : Member i32 ctx) : Emit ctx i32 :=
  .letE (.op2 (.and i32) (.arg ix) (.arg iy)) <|
  .letE (.op2 (.and i32) (.arg (.there ix)) (.arg (.there iz))) <|
  .letE (.op2 (.and i32) (.arg (.there (.there iy))) (.arg (.there (.there iz)))) <|
  .op2 (.xor i32) (.op2 (.xor i32) (.arg (.there (.there .here))) (.arg (.there .here)))
    (.arg .here)

private theorem shaMix3At_isLegal (target : LegalTarget) (h32 : 32 ∈ target.bitWidths)
    {ctx : List Ty} (thirdLshr : Bool) (n1 n2 n3 : Nat) (ix : Member i32 ctx) :
    (shaMix3At thirdLshr n1 n2 n3 ix).IsLegal target := by
  cases thirdLshr <;>
    (dsimp only [shaMix3At, Emit.IsLegal, OpCode.isPackBridge,
      LegalTarget.isLegalOp, LegalTarget.isLegalTy]; simp [h32])

private theorem shaChAt_isLegal (target : LegalTarget) (h32 : 32 ∈ target.bitWidths)
    {ctx : List Ty} (ix iy iz : Member i32 ctx) :
    (shaChAt ix iy iz).IsLegal target := by
  dsimp only [shaChAt, Emit.IsLegal, OpCode.isPackBridge,
    LegalTarget.isLegalOp, LegalTarget.isLegalTy]; simp [h32]

private theorem shaMajAt_isLegal (target : LegalTarget) (h32 : 32 ∈ target.bitWidths)
    {ctx : List Ty} (ix iy iz : Member i32 ctx) :
    (shaMajAt ix iy iz).IsLegal target := by
  dsimp only [shaMajAt, Emit.IsLegal, OpCode.isPackBridge,
    LegalTarget.isLegalOp, LegalTarget.isLegalTy]; simp [h32]

private noncomputable def shaRoundAt {ctx : List Ty}
    (ia ib ic id ie if_ ig ih iwk : Member i32 ctx) :
    EmitN ctx [i32, i32, i32, i32, i32, i32, i32, i32] :=
  let tExpr : Emit ctx i32 :=
    .op2 (.add i32) (.op2 (.add i32) (.op2 (.add i32)
      (shaChAt ie if_ ig) (shaMix3At false 6 11 25 ie)) (.arg iwk)) (.arg ih)
  .letE tExpr <|
  .letE (shaMajAt (.there ia) (.there ib) (.there ic)) <|
  .letE (shaMix3At false 2 13 22 (.there (.there ia))) <|
  .letE (.op2 (.add i32)
    (.op2 (.add i32) (.arg (.there (.there .here))) (.arg (.there .here))) (.arg .here)) <|
  .letE (.op2 (.add i32) (.arg (.there (.there (.there .here))))
    (.arg (.there (.there (.there (.there id)))))) <|
  let lift5 {u} (m : Member u ctx) : Member u (i32 :: i32 :: i32 :: i32 :: i32 :: ctx) :=
    .there (.there (.there (.there (.there m))))
  .ret (.arg (.there .here), .arg (lift5 ia), .arg (lift5 ib), .arg (lift5 ic),
        .arg .here, .arg (lift5 ie), .arg (lift5 if_), .arg (lift5 ig), ())

private theorem shaRoundAt_isLegal (target : LegalTarget) (h32 : 32 ∈ target.bitWidths)
    {ctx : List Ty} (ia ib ic id ie if_ ig ih iwk : Member i32 ctx) :
    (shaRoundAt ia ib ic id ie if_ ig ih iwk).IsLegal target := by
  refine ⟨?_, shaMajAt_isLegal target h32 _ _ _, shaMix3At_isLegal target h32 false 2 13 22 _,
    ?_, ?_, trivial⟩
  · have hc := shaChAt_isLegal target h32 ie if_ ig
    have hs := shaMix3At_isLegal target h32 false 6 11 25 ie
    dsimp only [Emit.IsLegal, OpCode.isPackBridge, LegalTarget.isLegalOp, LegalTarget.isLegalTy]
    simp [hc, hs, h32]
  · dsimp only [Emit.IsLegal, OpCode.isPackBridge, LegalTarget.isLegalOp, LegalTarget.isLegalTy]
    simp [h32]
  · dsimp only [Emit.IsLegal, OpCode.isPackBridge, LegalTarget.isLegalOp, LegalTarget.isLegalTy]
    simp [h32]

private theorem shaRoundAt_run {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    {ctx : List Ty} (ia ib ic id ie if_ ig ih iwk : Member i32 ctx)
    (env : Tup (Arg V) ctx)
    (k : Tup (Arg V) [i32, i32, i32, i32, i32, i32, i32, i32] → Expr V L rs) :
    (shaRoundAt ia ib ic id ie if_ ig ih iwk).run env k =
      emitShaRound (env.get ia) (env.get ib) (env.get ic) (env.get id)
        (env.get ie) (env.get if_) (env.get ig) (env.get ih) (env.get iwk)
        fun r0 r1 r2 r3 r4 r5 r6 r7 => k (r0, r1, r2, r3, r4, r5, r6, r7, ()) := rfl

private theorem shaRoundAt_wp {ctx : List Ty}
    (ia ib ic id ie if_ ig ih iwk : Member i32 ctx) (env : Tup Val ctx)
    (p : Tup Val [i32, i32, i32, i32, i32, i32, i32, i32] → Prop)
    (hp :
      let st := Sha256.State.round
        { a := env.get ia, b := env.get ib, c := env.get ic, d := env.get id,
          e := env.get ie, f := env.get if_, g := env.get ig, h := env.get ih } (env.get iwk)
      p (st.a, st.b, st.c, st.d, st.e, st.f, st.g, st.h, ())) :
    (shaRoundAt ia ib ic id ie if_ ig ih iwk).wp env p := by
  dsimp only [shaRoundAt, shaChAt, shaMajAt, shaMix3At, EmitN.wp, Emit.wp, OpCode.wp,
    lift1, lift2, EmitAtom.evalValTup, EmitAtom.evalVal, Tup.get,
    Sha256.State.round, Sha256.ch, Sha256.maj, Sha256.«Σ₀», Sha256.«Σ₁»] at hp ⊢
  simp only [bv32_mod (by decide : 6 < 32), bv32_mod (by decide : 11 < 32),
    bv32_mod (by decide : 25 < 32), bv32_mod (by decide : 2 < 32),
    bv32_mod (by decide : 13 < 32), bv32_mod (by decide : 22 < 32)]
  exact hp

private noncomputable def scalarSha256rnds2Emit :
    EmitN [i32, i32, i32, i32, i32, i32, i32, i32, i32, i32, i32, i32]
          [i32, i32, i32, i32] :=
  .seq (shaRoundAt m7 m6 m3 m2 m5 m4 m1 m0 m8) <|
  .seq (shaRoundAt m0 m1 m2 m3 m4 m5 m6 m7 (.there (.there m15))) <|
  .ret (.arg m12, .arg m4, .arg m8, .arg m0, ())

/-- 4-in-1 bundle for `scalarSha256rnds2`. -/
theorem scalarSha256rnds2_bundle (target : LegalTarget) :
    PhoasEmitNSpec target (32 ∈ target.bitWidths)
      [i32, i32, i32, i32, i32, i32, i32, i32, i32, i32, i32, i32]
      [i32, i32, i32, i32]
      (fun e k =>
        let ab := e.2.2.2.2
        let wk := ab.2.2.2.2
        scalarSha256rnds2 e.1 e.2.1 e.2.2.1 e.2.2.2.1 ab.1 ab.2.1 ab.2.2.1 ab.2.2.2.1
          wk.1 wk.2.1 wk.2.2.1 wk.2.2.2.1
          fun r0 r1 r2 r3 => k (r0, r1, r2, r3, ()))
      (fun e p =>
        let ab := e.2.2.2.2
        let wk := ab.2.2.2.2
        let s1 := Sha256.State.round
          { a := ab.2.2.2.1, b := ab.2.2.1, c := e.2.2.2.1, d := e.2.2.1,
            e := ab.2.1, f := ab.1, g := e.2.1, h := e.1 } wk.1
        let s2 := Sha256.State.round s1 wk.2.1
        p (s1.e, s2.e, s1.a, s2.a, ())) :=
  scalarSha256rnds2Emit.phoasBundle target _ _
    (fun e k => by
      dsimp only [scalarSha256rnds2Emit, scalarSha256rnds2, EmitN.run]
      rw [shaRoundAt_run]; apply congrArg; funext r0 r1 r2 r3 r4 r5 r6 r7
      rw [shaRoundAt_run]; rfl)
    (fun h32 => ⟨shaRoundAt_isLegal target h32 _ _ _ _ _ _ _ _ _,
      shaRoundAt_isLegal target h32 _ _ _ _ _ _ _ _ _, trivial⟩)
    (fun e p hp => by
      dsimp only [scalarSha256rnds2Emit, EmitN.wp]
      exact shaRoundAt_wp _ _ _ _ _ _ _ _ _ e _
        (shaRoundAt_wp _ _ _ _ _ _ _ _ _ _ _ hp))

private noncomputable def scalarSha256msg1Emit :
    EmitN [i32, i32, i32, i32, i32, i32, i32, i32] [i32, i32, i32, i32] :=
  .letE (.op2 (.add i32) (.arg m0) (shaMix3At true 7 18 3 m1)) <|
  .letE (.op2 (.add i32) (.arg m2) (shaMix3At true 7 18 3 m3)) <|
  .letE (.op2 (.add i32) (.arg m4) (shaMix3At true 7 18 3 m5)) <|
  .letE (.op2 (.add i32) (.arg m6) (shaMix3At true 7 18 3 m7)) <|
  .ret (.arg m3, .arg m2, .arg m1, .arg m0, ())

/-- 4-in-1 bundle for `scalarSha256msg1`. -/
theorem scalarSha256msg1_bundle (target : LegalTarget) :
    PhoasEmitNSpec target (32 ∈ target.bitWidths)
      [i32, i32, i32, i32, i32, i32, i32, i32] [i32, i32, i32, i32]
      (fun e k =>
        let b := e.2.2.2.2
        scalarSha256msg1 e.1 e.2.1 e.2.2.1 e.2.2.2.1 b.1 b.2.1 b.2.2.1 b.2.2.2.1
          fun r0 r1 r2 r3 => k (r0, r1, r2, r3, ()))
      (fun e p =>
        p (e.1 + Sha256.σ₀ e.2.1, e.2.1 + Sha256.σ₀ e.2.2.1,
           e.2.2.1 + Sha256.σ₀ e.2.2.2.1, e.2.2.2.1 + Sha256.σ₀ e.2.2.2.2.1, ())) :=
  scalarSha256msg1Emit.phoasBundlePure target _ _
    (fun e =>
      (e.get m0 + Sha256.σ₀ (e.get m1), e.get m1 + Sha256.σ₀ (e.get m2),
       e.get m2 + Sha256.σ₀ (e.get m3), e.get m3 + Sha256.σ₀ (e.get m4), ()))
    (fun _ _ => rfl)
    (fun h32 => by
      have hs := @shaMix3At_isLegal target h32
      dsimp only [scalarSha256msg1Emit, EmitN.IsLegal, EmitAtom.TupIsLegal]
      refine ⟨?_, ?_, ?_, ?_, trivial⟩ <;>
        (dsimp only [Emit.IsLegal, OpCode.isPackBridge, LegalTarget.isLegalOp,
          LegalTarget.isLegalTy]; simp [hs, h32]))
    (fun _ => by
      dsimp only [scalarSha256msg1Emit, shaMix3At, EmitN.wp, Emit.wp, OpCode.wp, lift2,
        EmitAtom.evalValTup, EmitAtom.evalVal, Tup.get, Sha256.σ₀]
      simp only [bv32_mod (by decide : 7 < 32),
        bv32_mod (by decide : 18 < 32), bv32_mod (by decide : 3 < 32)]
      rfl)

private noncomputable def scalarSha256msg2Emit :
    EmitN [i32, i32, i32, i32, i32, i32, i32, i32] [i32, i32, i32, i32] :=
  .letE (.op2 (.add i32) (.arg m0) (shaMix3At true 17 19 10 m6)) <|
  .letE (.op2 (.add i32) (.arg m2) (shaMix3At true 17 19 10 m8)) <|
  .letE (.op2 (.add i32) (.arg m4) (shaMix3At true 17 19 10 m1)) <|
  .letE (.op2 (.add i32) (.arg m6) (shaMix3At true 17 19 10 m1)) <|
  .ret (.arg m3, .arg m2, .arg m1, .arg m0, ())

/-- 4-in-1 bundle for `scalarSha256msg2`. -/
theorem scalarSha256msg2_bundle (target : LegalTarget) :
    PhoasEmitNSpec target (32 ∈ target.bitWidths)
      [i32, i32, i32, i32, i32, i32, i32, i32] [i32, i32, i32, i32]
      (fun e k =>
        let w := e.2.2.2.2
        scalarSha256msg2 e.1 e.2.1 e.2.2.1 e.2.2.2.1 w.1 w.2.1 w.2.2.1 w.2.2.2.1
          fun r0 r1 r2 r3 => k (r0, r1, r2, r3, ()))
      (fun e p =>
        let w := e.2.2.2.2
        let w16 := e.1 + Sha256.σ₁ w.2.2.1
        let w17 := e.2.1 + Sha256.σ₁ w.2.2.2.1
        p (w16, w17, e.2.2.1 + Sha256.σ₁ w16, e.2.2.2.1 + Sha256.σ₁ w17, ())) :=
  scalarSha256msg2Emit.phoasBundlePure target _ _
    (fun e =>
      let w16 := e.get m0 + Sha256.σ₁ (e.get m6)
      let w17 := e.get m1 + Sha256.σ₁ (e.get m7)
      (w16, w17, e.get m2 + Sha256.σ₁ w16, e.get m3 + Sha256.σ₁ w17, ()))
    (fun _ _ => rfl)
    (fun h32 => by
      have hs := @shaMix3At_isLegal target h32
      dsimp only [scalarSha256msg2Emit, EmitN.IsLegal, EmitAtom.TupIsLegal]
      refine ⟨?_, ?_, ?_, ?_, trivial⟩ <;>
        (dsimp only [Emit.IsLegal, OpCode.isPackBridge, LegalTarget.isLegalOp,
          LegalTarget.isLegalTy]; simp [hs, h32]))
    (fun _ => by
      dsimp only [scalarSha256msg2Emit, shaMix3At, EmitN.wp, Emit.wp, OpCode.wp, lift2,
        EmitAtom.evalValTup, EmitAtom.evalVal, Tup.get, Sha256.σ₁]
      simp only [bv32_mod (by decide : 17 < 32),
        bv32_mod (by decide : 19 < 32), bv32_mod (by decide : 10 < 32)]
      rfl)

/-! ### Float bitcast wrappers & `legalPcmpMaskBits` -/

private theorem bitcast_float_bits_isLegal (target : LegalTarget) {f : Fmt}
    (hf : f ∈ target.floatFmts) (hfw : f.width ∈ target.bitWidths) :
    target.isLegalOp (.bitcast (.float f) (.bits f.width) rfl) false = true ∧
      target.isLegalOp (.bitcast (.bits f.width) (.float f) rfl) false = true := by
  dsimp only [LegalTarget.isLegalOp, LegalTarget.isLegalTy]; simp [hf, hfw]

private noncomputable def floatBits1Emit (mkOp : (w : Nat) → OpCode [.bits w] [.bits w]) (f : Fmt) :
    Emit [Ty.float f] (Ty.float f) :=
  .op1 (.bitcast (.bits f.width) (.float f) rfl)
    (.op1 (mkOp f.width) (.op1 (.bitcast (.float f) (.bits f.width) rfl) (.arg .here)))

/-- 4-in-1 bundle for `legalFloatBits1`. -/
theorem legalFloatBits1_bundle (target : LegalTarget)
    (mkOp : (w : Nat) → OpCode [.bits w] [.bits w]) (f : Fmt) :
    PhoasEmitSpec target
      (f ∈ target.floatFmts ∧ f.width ∈ target.bitWidths ∧
        (mkOp f.width).isPackBridge = false ∧ target.isLegalOp (mkOp f.width) false = true)
      [Ty.float f] (Ty.float f)
      (fun (x, ()) k => legalFloatBits1 mkOp f x k)
      (fun (x, ()) p =>
        OpCode.wp (mkOp f.width) (ofBits (.bits f.width) (toBits (.float f) x), ())
          fun (br, ()) => p (ofBits (.float f) (toBits (.bits f.width) br))) :=
  (floatBits1Emit mkOp f).phoasBundle target _ _
    (fun (_, ()) _ => rfl)
    (fun ⟨hf, hfw, hnp, hop⟩ =>
      have ⟨hb1, hb2⟩ := bitcast_float_bits_isLegal target hf hfw
      have htf : target.isLegalTy (.float f) = true := decide_eq_true hf
      have htw : target.isLegalTy (.bits f.width) = true := decide_eq_true hfw
      ⟨⟨⟨trivial, rfl, hb1, htw⟩, hnp, hop, htw⟩, rfl, hb2, htf⟩)
    (fun (_, ()) _ hp => hp)

private noncomputable def floatBits2Emit (mkOp : (w : Nat) → OpCode [.bits w, .bits w] [.bits w])
    (f : Fmt) :
    Emit [Ty.float f, Ty.float f] (Ty.float f) :=
  .op1 (.bitcast (.bits f.width) (.float f) rfl)
    (.op2 (mkOp f.width)
      (.op1 (.bitcast (.float f) (.bits f.width) rfl) (.arg .here))
      (.op1 (.bitcast (.float f) (.bits f.width) rfl) (.arg (.there .here))))

/-- 4-in-1 bundle for `legalFloatBits2`. -/
theorem legalFloatBits2_bundle (target : LegalTarget)
    (mkOp : (w : Nat) → OpCode [.bits w, .bits w] [.bits w]) (f : Fmt) :
    PhoasEmitSpec target
      (f ∈ target.floatFmts ∧ f.width ∈ target.bitWidths ∧
        (mkOp f.width).isPackBridge = false ∧
        (∀ u, target.isLegalOp (mkOp f.width) u = true))
      [Ty.float f, Ty.float f] (Ty.float f)
      (fun (x, y, ()) k => legalFloatBits2 mkOp f x y k)
      (fun (x, y, ()) p =>
        OpCode.wp (mkOp f.width)
          (ofBits (.bits f.width) (toBits (.float f) x),
           ofBits (.bits f.width) (toBits (.float f) y), ())
          fun (br, ()) => p (ofBits (.float f) (toBits (.bits f.width) br))) :=
  (floatBits2Emit mkOp f).phoasBundle target _ _
    (fun (_, _, ()) _ => rfl)
    (fun ⟨hf, hfw, hnp, hop⟩ =>
      have ⟨hb1, hb2⟩ := bitcast_float_bits_isLegal target hf hfw
      have htf : target.isLegalTy (.float f) = true := decide_eq_true hf
      have htw : target.isLegalTy (.bits f.width) = true := decide_eq_true hfw
      ⟨⟨⟨trivial, rfl, hb1, htw⟩, ⟨trivial, rfl, hb1, htw⟩, hnp, hop, htw⟩, rfl, hb2, htf⟩)
    (fun (_, _, ()) _ hp => hp)

private noncomputable def floatBit2Emit (target : LegalTarget)
    (mkOp : (w : Nat) → OpCode [.bits w, .bits w] [.bits w])
    (mkFOp : (f : Fmt) → OpCode [.float f, .float f] [.float f]) (f : Fmt) :
    Emit [Ty.float f, Ty.float f] (Ty.float f) :=
  if target.scalarFloatBitwise then .op2 (mkFOp f) (.arg .here) (.arg (.there .here))
  else floatBits2Emit mkOp f

/-- 4-in-1 bundle for `legalFloatBit2`. -/
theorem legalFloatBit2_bundle (target : LegalTarget)
    (mkOp : (w : Nat) → OpCode [.bits w, .bits w] [.bits w])
    (mkFOp : (f : Fmt) → OpCode [.float f, .float f] [.float f]) (f : Fmt) :
    PhoasEmitSpec target
      (f ∈ target.floatFmts ∧ f.width ∈ target.bitWidths ∧
        (mkOp f.width).isPackBridge = false ∧ (mkFOp f).isPackBridge = false ∧
        (∀ u, target.isLegalOp (mkOp f.width) u = true) ∧
        (target.scalarFloatBitwise = true → ∀ u, target.isLegalOp (mkFOp f) u = true))
      [Ty.float f, Ty.float f] (Ty.float f)
      (fun (x, y, ()) k => legalFloatBit2 target mkOp mkFOp f x y k)
      (fun (x, y, ()) p =>
        if target.scalarFloatBitwise then
          OpCode.wp (mkFOp f) (x, y, ()) fun (r, ()) => p r
        else
          OpCode.wp (mkOp f.width)
            (ofBits (.bits f.width) (toBits (.float f) x),
             ofBits (.bits f.width) (toBits (.float f) y), ())
            fun (br, ()) => p (ofBits (.float f) (toBits (.bits f.width) br))) :=
  (floatBit2Emit target mkOp mkFOp f).phoasBundle target _ _
    (fun (_, _, ()) _ => by dsimp only [floatBit2Emit, legalFloatBit2]; split <;> rfl)
    (fun ⟨hf, hfw, hnp, hfnp, hop, hfop⟩ => by
      dsimp only [floatBit2Emit]
      by_cases hsb : target.scalarFloatBitwise = true
      · rw [ite_eq_left hsb]
        exact ⟨trivial, trivial, hfnp, hfop hsb, decide_eq_true hf⟩
      · rw [ite_eq_right hsb]
        have ⟨hb1, hb2⟩ := bitcast_float_bits_isLegal target hf hfw
        have htf : target.isLegalTy (.float f) = true := decide_eq_true hf
        have htw : target.isLegalTy (.bits f.width) = true := decide_eq_true hfw
        exact ⟨⟨⟨trivial, rfl, hb1, htw⟩, ⟨trivial, rfl, hb1, htw⟩, hnp, hop, htw⟩, rfl, hb2, htf⟩)
    (fun (x, y, ()) p hp => by
      dsimp only [floatBit2Emit] at hp ⊢
      by_cases hsb : target.scalarFloatBitwise = true
      · rw [ite_eq_left hsb] at hp ⊢; exact hp
      · rw [ite_eq_right hsb] at hp ⊢; exact hp)

private noncomputable def sextAtEmit {ctx : List Ty} (n w : Nat) (i : Member (Ty.bits w) ctx) :
    Emit ctx (Ty.bits w) :=
  if n == 0 || w ≤ n then .arg i
  else
    let sh := BitVec.ofNat w (w - n)
    .op2 (.ashr (.bits w)) (.op2 (.shl (.bits w)) (.arg i) (.imm sh)) (.imm sh)

private theorem sextAtEmit_isLegal (target : LegalTarget) {ctx : List Ty} {n w : Nat}
    (hw : w ∈ target.bitWidths) (i : Member (Ty.bits w) ctx) :
    (sextAtEmit n w i).IsLegal target := by
  dsimp only [sextAtEmit]; split
  · trivial
  · dsimp only [Emit.IsLegal, OpCode.isPackBridge, LegalTarget.isLegalOp, LegalTarget.isLegalTy]
    simp [hw]

private theorem sextAtEmit_wp {ctx : List Ty} {n w : Nat} (hn0 : 0 < n) (hnw : n ≤ w)
    (i : Member (Ty.bits w) ctx) (env : Tup Val ctx) (a : BitVec n)
    (ha : env.get i = a.setWidth w) (p : BitVec w → Prop) (hp : p (a.signExtend w)) :
    (sextAtEmit n w i).wp env p := by
  dsimp only [sextAtEmit]; split
  · rename_i hskip
    have hn0f : (n == 0) = false := beq_false_of_ne (by omega)
    simp only [hn0f, Bool.false_or, decide_eq_true_eq] at hskip
    have heq : n = w := Nat.le_antisymm hnw hskip; subst heq
    dsimp only [Emit.wp]; rw [ha, BitVec.setWidth_eq]; rwa [BitVec.signExtend_eq] at hp
  · rename_i hnskip
    have hnwl : n < w := by
      have : ¬(n == 0 || decide (w ≤ n)) = true := hnskip
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at this; omega
    have hpow : w < 2 ^ w := @Nat.lt_pow_self w 2 (by decide)
    have hsh : (BitVec.ofNat w (w - n)).toNat % w = w - n := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans (by omega) hpow),
        Nat.mod_eq_of_lt (by omega)]
    dsimp only [Emit.wp, OpCode.wp, lift2]; rw [ha]
    change p ((a.setWidth w <<< ((BitVec.ofNat w (w - n)).toNat % w)).sshiftRight
      ((BitVec.ofNat w (w - n)).toNat % w))
    rwa [hsh, signExtend_eq_shl_ashr hn0 hnwl a]

private noncomputable def pcmpFinishAt {ctx : List Ty} (o : CmpOp) (n w : Nat)
    (ia ib : Member (Ty.bits w) ctx) : Emit ctx (Ty.bits w) :=
  .op3 (.select (.bits w)) (.op2 (.cmp o (.bits w)) (.arg ia) (.arg ib))
    (.imm ((BitVec.allOnes n).setWidth w)) (.imm 0#w)

private theorem pcmpFinishAt_isLegal (target : LegalTarget) {ctx : List Ty} (o : CmpOp)
    (n : Nat) {w : Nat} (hw : w ∈ target.bitWidths) (hwpos : 0 < w)
    (ia ib : Member (Ty.bits w) ctx) :
    (pcmpFinishAt o n w ia ib).IsLegal target := by
  dsimp only [pcmpFinishAt, Emit.IsLegal, OpCode.isPackBridge,
    LegalTarget.isLegalOp, LegalTarget.isLegalTy]
  simp [hw, hwpos]

private noncomputable def pcmpMaskBitsEmit (target : LegalTarget) (o : CmpOp) (n : Nat) :
    Emit [Ty.bits (target.widenWidth n), Ty.bits (target.widenWidth n)]
      (Ty.bits (target.widenWidth n)) :=
  let w := target.widenWidth n
  if n == 0 then .imm 0#w
  else if n == w then pcmpFinishAt o n w m0 m1
  else
    let isSigned := match o with | .slt | .sle | .sgt | .sge => true | _ => false
    if isSigned then
      .letE (sextAtEmit n w m0) <| .letE (sextAtEmit n w m2) <| pcmpFinishAt o n w m1 m0
    else pcmpFinishAt o n w m0 m1

/-- 4-in-1 bundle for `legalPcmpMaskBits`. -/
theorem legalPcmpMaskBits_bundle (target : LegalTarget) (o : CmpOp) (n : Nat) :
    PhoasEmitSpec target
      (target.widenWidth n ∈ target.bitWidths ∧ 0 < target.widenWidth n)
      [Ty.bits (target.widenWidth n), Ty.bits (target.widenWidth n)]
      (Ty.bits (target.widenWidth n))
      (fun (x, y, ()) cont => legalPcmpMaskBits target o n x y cont)
      (fun (x, y, ()) p =>
        let w := target.widenWidth n
        if n == 0 then p 0#w
        else if n == w then
          p ((if o.evalBits x y then BitVec.allOnes n else 0#n).setWidth w)
        else
          match o with
          | .slt | .sle | .sgt | .sge =>
            0 < n ∧ n ≤ w ∧ ∃ a b : BitVec n, x = a.setWidth w ∧ y = b.setWidth w ∧
              p ((if o.evalBits (a.signExtend w) (b.signExtend w) then BitVec.allOnes n
                  else 0#n).setWidth w)
          | _ => p ((if o.evalBits x y then BitVec.allOnes n else 0#n).setWidth w)) :=
  (pcmpMaskBitsEmit target o n).phoasBundle target _ _
    (fun (x, y, ()) cont => by
      dsimp only [pcmpMaskBitsEmit, legalPcmpMaskBits]
      by_cases hn0 : (n == 0) = true
      · rw [ite_eq_left hn0, ite_eq_left hn0]; rfl
      · rw [ite_eq_right hn0, ite_eq_right hn0]
        by_cases hnw : (n == target.widenWidth n) = true
        · rw [ite_eq_left hnw, ite_eq_left hnw]; rfl
        · rw [ite_eq_right hnw, ite_eq_right hnw]
          cases o <;>
            (dsimp only
             first
               | rfl
               | (dsimp only [Emit.run, sextAtEmit, emitSextToW, Tup.get, m0, m1, m2]
                  by_cases hs : (n == 0 || decide (target.widenWidth n ≤ n)) = true
                  · simp only [hs, ↓reduceIte]; rfl
                  · simp only [hs, Bool.false_eq_true, ↓reduceIte]; rfl)))
    (fun ⟨hw, hwpos⟩ => by
      dsimp only [pcmpMaskBitsEmit]
      by_cases hn0 : (n == 0) = true
      · rw [ite_eq_left hn0]; exact decide_eq_true hw
      · rw [ite_eq_right hn0]
        by_cases hnw : (n == target.widenWidth n) = true
        · rw [ite_eq_left hnw]; exact pcmpFinishAt_isLegal target o n hw hwpos m0 m1
        · rw [ite_eq_right hnw]
          cases o <;> first
            | exact pcmpFinishAt_isLegal target _ n hw hwpos m0 m1
            | exact ⟨sextAtEmit_isLegal target hw m0, sextAtEmit_isLegal target hw m2,
                pcmpFinishAt_isLegal target _ n hw hwpos m1 m0⟩)
    (fun (x, y, ()) p hp => by
      let tw := Ty.bits (target.widenWidth n)
      have hfin : ∀ {ctx : List Ty} (ia ib : Member tw ctx) (env : Tup Val ctx),
          p ((if o.evalBits (env.get ia) (env.get ib) then BitVec.allOnes n else 0#n).setWidth
              (target.widenWidth n)) →
          (pcmpFinishAt o n (target.widenWidth n) ia ib).wp env p := by
        intro ctx ia ib env hq
        change p (if o.evalBits (env.get ia) (env.get ib) = true
          then (BitVec.allOnes n).setWidth (target.widenWidth n)
          else 0#(target.widenWidth n))
        by_cases h : o.evalBits (env.get ia) (env.get ib) = true
        · rw [ite_eq_left h] at hq ⊢; exact hq
        · rw [ite_eq_right h] at hq ⊢; rwa [BitVec.setWidth_zero] at hq
      dsimp only [pcmpMaskBitsEmit] at hp ⊢
      by_cases hn0 : (n == 0) = true
      · rw [ite_eq_left hn0] at hp ⊢; exact hp
      · rw [ite_eq_right hn0] at hp ⊢
        by_cases hnw : (n == target.widenWidth n) = true
        · rw [ite_eq_left hnw] at hp ⊢
          exact hfin (ctx := [tw, tw]) m0 m1 (x, y, ()) hp
        · rw [ite_eq_right hnw] at hp ⊢
          cases o <;> first
            | exact hfin (ctx := [tw, tw]) m0 m1 (x, y, ()) hp
            | (obtain ⟨hnpos, hle, a, b, hx, hy, hq⟩ := hp
               dsimp only [Emit.wp]
               exact sextAtEmit_wp (ctx := [tw, tw]) hnpos hle m0 (x, y, ()) a hx _ <|
                 sextAtEmit_wp (ctx := [tw, tw, tw]) hnpos hle m2
                   (a.signExtend _, x, y, ()) b hy _ <|
                   hfin (ctx := [tw, tw, tw, tw]) m1 m0
                     (b.signExtend _, a.signExtend _, x, y, ()) hq))

/-! ### `scalarPermdOne` & 8-lane `scalarPermd8` -/

private noncomputable def scalarPermdOneAt {ctx : List Ty} (w : Nat)
    (is0 is1 is2 is3 is4 is5 is6 is7 iidx : Member (Ty.bits w) ctx) : Emit ctx (Ty.bits w) :=
  let bitCond {c : List Ty} (im : Member (Ty.bits w) c) (mask : Nat) : Emit c .bool :=
    .op2 (.cmp .ne (.bits w))
      (.op2 (.and (.bits w)) (.arg im) (.imm (BitVec.ofNat w mask))) (.imm 0#w)
  let t1 {u : Ty} {c : List Ty} (m : Member u c) : Member u (Ty.bool :: c) := .there m
  let t5 {u : Ty} {c : List Ty} (m : Member u c) :
      Member u (Ty.bits w :: Ty.bits w :: Ty.bits w :: Ty.bits w :: Ty.bool :: c) :=
    .there (.there (.there (.there (.there m))))
  let t8 {u : Ty} {c : List Ty} (m : Member u c) :
      Member u (Ty.bits w :: Ty.bits w :: Ty.bool ::
        Ty.bits w :: Ty.bits w :: Ty.bits w :: Ty.bits w :: Ty.bool :: c) :=
    .there (.there (.there (t5 m)))
  .letE (bitCond iidx 1) <|
  .letE (.op3 (.select (.bits w)) (.arg .here) (.arg (t1 is1)) (.arg (t1 is0))) <|
  .letE (.op3 (.select (.bits w)) (.arg (.there .here))
    (.arg (.there (t1 is3))) (.arg (.there (t1 is2)))) <|
  .letE (.op3 (.select (.bits w)) (.arg (.there (.there .here)))
    (.arg (.there (.there (t1 is5)))) (.arg (.there (.there (t1 is4))))) <|
  .letE (.op3 (.select (.bits w)) (.arg (.there (.there (.there .here))))
    (.arg (.there (.there (.there (t1 is7))))) (.arg (.there (.there (.there (t1 is6)))))) <|
  .letE (bitCond (t5 iidx) 2) <|
  .letE (.op3 (.select (.bits w)) (.arg .here)
    (.arg (.there (.there (.there .here)))) (.arg (.there (.there (.there (.there .here)))))) <|
  .letE (.op3 (.select (.bits w)) (.arg (.there .here))
    (.arg (.there (.there .here))) (.arg (.there (.there (.there .here))))) <|
  .op3 (.select (.bits w)) (bitCond (t8 iidx) 4) (.arg .here) (.arg (.there .here))

/-- Pure 3-bit mux evaluation of `scalarPermdOne`. -/
@[expose] noncomputable def scalarPermdOnePure (w : Nat)
    (s0 s1 s2 s3 s4 s5 s6 s7 idx : BitVec w) : BitVec w :=
  let b0 := CmpOp.ne.evalBits (idx &&& BitVec.ofNat w 1) 0#w
  let p0 := if b0 then s1 else s0
  let p1 := if b0 then s3 else s2
  let p2 := if b0 then s5 else s4
  let p3 := if b0 then s7 else s6
  let b1 := CmpOp.ne.evalBits (idx &&& BitVec.ofNat w 2) 0#w
  let q0 := if b1 then p1 else p0
  let q1 := if b1 then p3 else p2
  let b2 := CmpOp.ne.evalBits (idx &&& BitVec.ofNat w 4) 0#w
  if b2 then q1 else q0

private theorem scalarPermdOneAt_isLegal (target : LegalTarget) {w : Nat}
    (hw : w ∈ target.bitWidths) (hwpos : 0 < w) {ctx : List Ty}
    (is0 is1 is2 is3 is4 is5 is6 is7 iidx : Member (Ty.bits w) ctx) :
    (scalarPermdOneAt w is0 is1 is2 is3 is4 is5 is6 is7 iidx).IsLegal target := by
  dsimp only [scalarPermdOneAt, Emit.IsLegal, OpCode.isPackBridge,
    LegalTarget.isLegalOp, LegalTarget.isLegalTy]
  simp [hw, hwpos]

private theorem scalarPermdOneAt_run {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    {ctx : List Ty} (w : Nat)
    (is0 is1 is2 is3 is4 is5 is6 is7 iidx : Member (Ty.bits w) ctx)
    (env : Tup (Arg V) ctx) (k : Arg V (Ty.bits w) → Expr V L rs) :
    (scalarPermdOneAt w is0 is1 is2 is3 is4 is5 is6 is7 iidx).run env k =
      scalarPermdOne w (env.get is0) (env.get is1) (env.get is2) (env.get is3)
        (env.get is4) (env.get is5) (env.get is6) (env.get is7) (env.get iidx) k := rfl

private theorem scalarPermdOneAt_wp {ctx : List Ty} (w : Nat)
    (is0 is1 is2 is3 is4 is5 is6 is7 iidx : Member (Ty.bits w) ctx)
    (env : Tup Val ctx) (p : BitVec w → Prop)
    (hp : p (scalarPermdOnePure w (env.get is0) (env.get is1) (env.get is2) (env.get is3)
      (env.get is4) (env.get is5) (env.get is6) (env.get is7) (env.get iidx))) :
    (scalarPermdOneAt w is0 is1 is2 is3 is4 is5 is6 is7 iidx).wp env p := hp

private abbrev Permd12 (w : Nat) : List Ty :=
  [Ty.bits w, Ty.bits w, Ty.bits w, Ty.bits w,
   Ty.bits w, Ty.bits w, Ty.bits w, Ty.bits w, Ty.bits w, Ty.bits w, Ty.bits w, Ty.bits w]

private abbrev Permd4 (w : Nat) : List Ty :=
  [Ty.bits w, Ty.bits w, Ty.bits w, Ty.bits w]

private noncomputable def scalarPermd4Emit (w : Nat) : EmitN (Permd12 w) (Permd4 w) :=
  .letE (scalarPermdOneAt w m4 m5 m6 m7 m8 m9 m10 m11 m0) <|
  .letE (scalarPermdOneAt w m5 m6 m7 m8 m9 m10 m11 m12 m2) <|
  .letE (scalarPermdOneAt w m6 m7 m8 m9 m10 m11 m12 m13 m4) <|
  .letE (scalarPermdOneAt w m7 m8 m9 m10 m11 m12 m13 m14 m6) <|
  .ret (.arg m3, .arg m2, .arg m1, .arg m0, ())

private theorem scalarPermd4_bundle (target : LegalTarget) (w : Nat) :
    PhoasEmitNSpec target (w ∈ target.bitWidths ∧ 0 < w) (Permd12 w) (Permd4 w)
      (fun e k =>
        let sl := e.2.2.2.2
        let sh := sl.2.2.2.2
        let run1 := scalarPermdOne w sl.1 sl.2.1 sl.2.2.1 sl.2.2.2.1
          sh.1 sh.2.1 sh.2.2.1 sh.2.2.2.1
        run1 e.1 fun r0 => run1 e.2.1 fun r1 =>
        run1 e.2.2.1 fun r2 => run1 e.2.2.2.1 fun r3 =>
        k (r0, r1, r2, r3, ()))
      (fun e p =>
        let sl := e.2.2.2.2
        let sh := sl.2.2.2.2
        let f := scalarPermdOnePure w sl.1 sl.2.1 sl.2.2.1 sl.2.2.2.1
          sh.1 sh.2.1 sh.2.2.1 sh.2.2.2.1
        p (f e.1, f e.2.1, f e.2.2.1, f e.2.2.2.1, ())) :=
  (scalarPermd4Emit w).phoasBundle target _ _
    (fun _ _ => by
      dsimp only [scalarPermd4Emit, EmitN.run]
      rw [scalarPermdOneAt_run]; apply congrArg; funext r0
      rw [scalarPermdOneAt_run]; apply congrArg; funext r1
      rw [scalarPermdOneAt_run]; apply congrArg; funext r2
      rw [scalarPermdOneAt_run]; rfl)
    (fun ⟨hw, hwpos⟩ =>
      ⟨scalarPermdOneAt_isLegal target hw hwpos _ _ _ _ _ _ _ _ _,
       scalarPermdOneAt_isLegal target hw hwpos _ _ _ _ _ _ _ _ _,
       scalarPermdOneAt_isLegal target hw hwpos _ _ _ _ _ _ _ _ _,
       scalarPermdOneAt_isLegal target hw hwpos _ _ _ _ _ _ _ _ _, trivial⟩)
    (fun e p hp => by
      dsimp only [scalarPermd4Emit, EmitN.wp]
      exact scalarPermdOneAt_wp w _ _ _ _ _ _ _ _ _ _ _ <|
        scalarPermdOneAt_wp w _ _ _ _ _ _ _ _ _ _ _ <|
        scalarPermdOneAt_wp w _ _ _ _ _ _ _ _ _ _ _ <|
        scalarPermdOneAt_wp w _ _ _ _ _ _ _ _ _ _ _ hp)

/-- 4-in-1 bundle for the 8-lane `scalarPermdOne` sequence inside `legalOpPermd`. -/
theorem scalarPermd8_bundle (target : LegalTarget) (w : Nat) :
    PhoasEmitNSpec target (w ∈ target.bitWidths ∧ 0 < w)
      [Ty.bits w, Ty.bits w, Ty.bits w, Ty.bits w, Ty.bits w, Ty.bits w, Ty.bits w, Ty.bits w,
       Ty.bits w, Ty.bits w, Ty.bits w, Ty.bits w, Ty.bits w, Ty.bits w, Ty.bits w, Ty.bits w]
      [Ty.bits w, Ty.bits w, Ty.bits w, Ty.bits w, Ty.bits w, Ty.bits w, Ty.bits w, Ty.bits w]
      (fun e k =>
        let ih := e.2.2.2.2
        let sl := ih.2.2.2.2
        let sh := sl.2.2.2.2
        let run1 := scalarPermdOne w sl.1 sl.2.1 sl.2.2.1 sl.2.2.2.1
          sh.1 sh.2.1 sh.2.2.1 sh.2.2.2.1
        run1 e.1 fun r0 => run1 e.2.1 fun r1 =>
        run1 e.2.2.1 fun r2 => run1 e.2.2.2.1 fun r3 =>
        run1 ih.1 fun r4 => run1 ih.2.1 fun r5 =>
        run1 ih.2.2.1 fun r6 => run1 ih.2.2.2.1 fun r7 =>
        k (r0, r1, r2, r3, r4, r5, r6, r7, ()))
      (fun e p =>
        let ih := e.2.2.2.2
        let sl := ih.2.2.2.2
        let sh := sl.2.2.2.2
        let f := scalarPermdOnePure w sl.1 sl.2.1 sl.2.2.1 sl.2.2.2.1
          sh.1 sh.2.1 sh.2.2.1 sh.2.2.2.1
        p (f e.1, f e.2.1, f e.2.2.1, f e.2.2.2.1,
           f ih.1, f ih.2.1, f ih.2.2.1, f ih.2.2.2.1, ())) := by
  have h4 := scalarPermd4_bundle target w
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hc Γ Δ rs e henv k hk
    let ih := e.2.2.2.2
    let hih := henv.2.2.2.2
    let hsrc := hih.2.2.2.2
    exact h4.isLegal hc (e.1, e.2.1, e.2.2.1, e.2.2.2.1, ih.2.2.2.2)
      ⟨henv.1, henv.2.1, henv.2.2.1, henv.2.2.2.1, hsrc⟩
      (k := fun (r0, r1, r2, r3, ()) =>
        let sl := ih.2.2.2.2; let sh := sl.2.2.2.2
        let run1 := scalarPermdOne w sl.1 sl.2.1 sl.2.2.1 sl.2.2.2.1
          sh.1 sh.2.1 sh.2.2.1 sh.2.2.2.1
        run1 ih.1 fun r4 => run1 ih.2.1 fun r5 =>
        run1 ih.2.2.1 fun r6 => run1 ih.2.2.2.1 fun r7 =>
        k (r0, r1, r2, r3, r4, r5, r6, r7, ()))
      fun Γ1 (r0, r1, r2, r3, ()) ext1 hrlo =>
      h4.isLegal hc (ih.1, ih.2.1, ih.2.2.1, ih.2.2.2.1, ih.2.2.2.2)
        ⟨hih.1.mono ext1, hih.2.1.mono ext1, hih.2.2.1.mono ext1, hih.2.2.2.1.mono ext1,
         hsrc.mono ext1⟩
        (k := fun (r4, r5, r6, r7, ()) => k (r0, r1, r2, r3, r4, r5, r6, r7, ()))
        fun Γ2 (r4, r5, r6, r7, ()) ext2 hrhi =>
        hk Γ2 (r0, r1, r2, r3, r4, r5, r6, r7, ()) (ext1.trans ext2)
          ⟨hrlo.1.mono ext2, hrlo.2.1.mono ext2, hrlo.2.2.1.mono ext2, hrlo.2.2.2.1.mono ext2,
           hrhi⟩
  · intro V₁ V₂ L₁ L₂ rs G D e₁ e₂ henv k₁ k₂ hk
    let ih₁ := e₁.2.2.2.2; let ih₂ := e₂.2.2.2.2
    let c0 := trel_cons_elim henv; let c1 := trel_cons_elim c0.2
    let c2 := trel_cons_elim c1.2; let c3 := trel_cons_elim c2.2
    let c4 := trel_cons_elim c3.2; let c5 := trel_cons_elim c4.2
    let c6 := trel_cons_elim c5.2; let c7 := trel_cons_elim c6.2
    exact h4.wf (env₁ := (e₁.1, e₁.2.1, e₁.2.2.1, e₁.2.2.2.1, ih₁.2.2.2.2))
      (env₂ := (e₂.1, e₂.2.1, e₂.2.2.1, e₂.2.2.2.1, ih₂.2.2.2.2))
      (.cons c0.1 (.cons c1.1 (.cons c2.1 (.cons c3.1 c7.2))))
      (k₁ := fun (r0, r1, r2, r3, ()) =>
        let sl := ih₁.2.2.2.2; let sh := sl.2.2.2.2
        let run1 := scalarPermdOne w sl.1 sl.2.1 sl.2.2.1 sl.2.2.2.1
          sh.1 sh.2.1 sh.2.2.1 sh.2.2.2.1
        run1 ih₁.1 fun r4 => run1 ih₁.2.1 fun r5 =>
        run1 ih₁.2.2.1 fun r6 => run1 ih₁.2.2.2.1 fun r7 =>
        k₁ (r0, r1, r2, r3, r4, r5, r6, r7, ()))
      (k₂ := fun (r0, r1, r2, r3, ()) =>
        let sl := ih₂.2.2.2.2; let sh := sl.2.2.2.2
        let run1 := scalarPermdOne w sl.1 sl.2.1 sl.2.2.1 sl.2.2.2.1
          sh.1 sh.2.1 sh.2.2.1 sh.2.2.2.1
        run1 ih₂.1 fun r4 => run1 ih₂.2.1 fun r5 =>
        run1 ih₂.2.2.1 fun r6 => run1 ih₂.2.2.2.1 fun r7 =>
        k₂ (r0, r1, r2, r3, r4, r5, r6, r7, ()))
      fun sub1 (r0₁, r1₁, r2₁, r3₁, ()) (r0₂, r1₂, r2₂, r3₂, ()) hrlo =>
      let r0 := trel_cons_elim hrlo; let r1 := trel_cons_elim r0.2
      let r2 := trel_cons_elim r1.2; let r3 := trel_cons_elim r2.2
      h4.wf (env₁ := (ih₁.1, ih₁.2.1, ih₁.2.2.1, ih₁.2.2.2.1, ih₁.2.2.2.2))
        (env₂ := (ih₂.1, ih₂.2.1, ih₂.2.2.1, ih₂.2.2.2.1, ih₂.2.2.2.2))
        (.cons (c4.1.weaken sub1) (.cons (c5.1.weaken sub1)
          (.cons (c6.1.weaken sub1) (.cons (c7.1.weaken sub1)
            (TRel_argRel_weaken' sub1 c7.2)))))
        (k₁ := fun (r4, r5, r6, r7, ()) => k₁ (r0₁, r1₁, r2₁, r3₁, r4, r5, r6, r7, ()))
        (k₂ := fun (r4, r5, r6, r7, ()) => k₂ (r0₂, r1₂, r2₂, r3₂, r4, r5, r6, r7, ()))
        fun sub2 (r4₁, r5₁, r6₁, r7₁, ()) (r4₂, r5₂, r6₂, r7₂, ()) hrhi =>
          hk (sub_trans sub1 sub2) _ _
            (.cons (r0.1.weaken sub2) (.cons (r1.1.weaken sub2)
              (.cons (r2.1.weaken sub2) (.cons (r3.1.weaken sub2) hrhi))))
  · intro Γ rs Q X m e k hp
    let ih := e.2.2.2.2
    exact h4.wp (e.1, e.2.1, e.2.2.1, e.2.2.2.1, ih.2.2.2.2)
      (k := fun (r0, r1, r2, r3, ()) =>
        let sl := ih.2.2.2.2; let sh := sl.2.2.2.2
        let run1 := scalarPermdOne w sl.1 sl.2.1 sl.2.2.1 sl.2.2.2.1
          sh.1 sh.2.1 sh.2.2.1 sh.2.2.2.1
        run1 ih.1 fun r4 => run1 ih.2.1 fun r5 =>
        run1 ih.2.2.1 fun r6 => run1 ih.2.2.2.1 fun r7 =>
        k (r0, r1, r2, r3, r4, r5, r6, r7, ()))
      fun (r0, r1, r2, r3, ()) hrlo =>
      h4.wp (ih.1, ih.2.1, ih.2.2.1, ih.2.2.2.1, ih.2.2.2.2)
        (k := fun (r4, r5, r6, r7, ()) => k (r0, r1, r2, r3, r4, r5, r6, r7, ()))
        fun (r4, r5, r6, r7, ()) hrhi =>
          hp (r0, r1, r2, r3, r4, r5, r6, r7, ()) (by
            dsimp only [valsTup, Tup.map] at hrlo hrhi ⊢
            rcases Prod.mk.inj hrlo with ⟨h0, hrlo⟩
            rcases Prod.mk.inj hrlo with ⟨h1, hrlo⟩
            rcases Prod.mk.inj hrlo with ⟨h2, hrlo⟩
            rcases Prod.mk.inj hrlo with ⟨h3, _⟩
            rw [h0, h1, h2, h3, hrhi])
  · intro allowed exits rs e k hk
    let ih := e.2.2.2.2
    exact h4.callsOk (e.1, e.2.1, e.2.2.1, e.2.2.2.1, ih.2.2.2.2)
      (k := fun (r0, r1, r2, r3, ()) =>
        let sl := ih.2.2.2.2; let sh := sl.2.2.2.2
        let run1 := scalarPermdOne w sl.1 sl.2.1 sl.2.2.1 sl.2.2.2.1
          sh.1 sh.2.1 sh.2.2.1 sh.2.2.2.1
        run1 ih.1 fun r4 => run1 ih.2.1 fun r5 =>
        run1 ih.2.2.1 fun r6 => run1 ih.2.2.2.1 fun r7 =>
        k (r0, r1, r2, r3, r4, r5, r6, r7, ()))
      fun (r0, r1, r2, r3, ()) =>
      h4.callsOk (ih.1, ih.2.1, ih.2.2.1, ih.2.2.2.1, ih.2.2.2.2)
        (k := fun (r4, r5, r6, r7, ()) => k (r0, r1, r2, r3, r4, r5, r6, r7, ()))
        fun (r4, r5, r6, r7, ()) => hk (r0, r1, r2, r3, r4, r5, r6, r7, ())

end LeanQbe.T
