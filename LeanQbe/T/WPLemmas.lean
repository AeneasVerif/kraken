module

public import LeanQbe.T.WP
public import LeanQbe.T.Wf
public import LeanQbe.T.OpsLemmas
import LeanQbe.T.Logic.MemLemmas

/-!
# Lemmas about `LeanQbe.T.WP`

* `Expr.induct` / `Blocks.induct_get`: one-motive induction principle for `Expr`, quantifying over
  group blocks by position (`Blocks.get`).
* `closed_iff`: positional characterization of `Closed`.
* `wp_mono` (proved via `induction e using Expr.induct`), `Spec.Mono`, `Func.spec_mono`,
  `wp_env_mono`, `Func.spec_env_mono`.
* Separation-logic frame rules (`Func.wp_frame`, `Func.wp_frame_pure`, `Func.wp_frame_sep`).
* Loop and join rules (`wp_loop`, `wp_loop1`, `wp_join`), call discharge (`wp_call_of_spec`,
  `wp_call_ret1`), and user operation-spec helpers (`wp_let_op1`/`2`/`3`, `wp_addc`, `wp_subb`,
  `wp_umulw`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T

/-! ## One-motive induction principle on `Expr` -/

section
set_option linter.unusedSectionVars false
variable {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} {motive : Expr V L rs → Prop}
  (let_ : ∀ {ts} (op : Op V ts) (k : Tup V ts → Expr V L rs), (∀ xs, motive (k xs)) →
    motive (.let_ op k))
  (roAddr : ∀ (sym : Sym) (k : V i64 → Expr V L rs), (∀ p, motive (k p)) →
    motive (.roAddr sym k))
  (fnAddr : ∀ (sym : Sym) (k : V i64 → Expr V L rs), (∀ p, motive (k p)) →
    motive (.fnAddr sym k))
  (load : ∀ t (a : Arg V i64) (k : V t → Expr V L rs), (∀ v, motive (k v)) →
    motive (.load t a k))
  (store : ∀ {t} (v : Arg V t) (a : Arg V i64) (k : Expr V L rs), motive k →
    motive (.store v a k))
  (call : ∀ (f : Sym) {as bs} {hint : InlineHint} (args : Tup (Arg V) as)
    (k : Tup V bs → Expr V L rs),
    (∀ xs, motive (k xs)) → motive (.call f (hint := hint) args k))
  (callTable : ∀ (tbl : CallTable) {as bs} (idx : Arg V i32) (args : Tup (Arg V) as)
    (k : Tup V bs → Expr V L rs), (∀ xs, motive (k xs)) → motive (.callTable tbl idx args k))
  (callInd : ∀ {as bs} (fn : Arg V i64) (args : Tup (Arg V) as)
    (k : Tup V bs → Expr V L rs), (∀ xs, motive (k xs)) → motive (.callInd fn args k))
  (stackalloc : ∀ (size align : Nat) {ts} (body : V i64 → L ts → Expr V L rs)
    (k : Tup V ts → Expr V L rs), (∀ p d, motive (body p d)) → (∀ xs, motive (k xs)) →
    motive (.stackalloc size align body k))
  (jnz : ∀ c t e, motive t → motive e → motive (.jnz c t e))
  (jump : ∀ {ts} (j : L ts) (args : Tup (Arg V) ts), motive (.jump j args))
  (ret : ∀ vs, motive (.ret vs))
  (exit : ∀ (f : Sym) {as} (args : Tup (Arg V) as), motive (.exit f args))
  (hlt : motive .hlt)
  (group : ∀ {sig} (bodies : Tup L sig → Blocks V L rs sig) (k : Tup L sig → Expr V L rs),
    (∀ Js {ts} (i : Member ts sig) xs, motive ((bodies Js).get i xs)) → (∀ Js, motive (k Js)) →
    motive (.group bodies k))

include let_ roAddr fnAddr load store call callTable callInd stackalloc jnz jump ret exit hlt group

mutual
/-- One-motive structural induction on `Expr`, usable with `induction e using Expr.induct`. -/
theorem Expr.induct : (e : Expr V L rs) → motive e
  | .let_ op k => let_ op k fun xs => Expr.induct (k xs)
  | .roAddr sym k => roAddr sym k fun p => Expr.induct (k p)
  | .fnAddr sym k => fnAddr sym k fun p => Expr.induct (k p)
  | .load t a k => load t a k fun v => Expr.induct (k v)
  | .store v a k => store v a k (Expr.induct k)
  | .call f (hint := h) args k => call f (hint := h) args k fun xs => Expr.induct (k xs)
  | .callTable tbl idx args k => callTable tbl idx args k fun xs => Expr.induct (k xs)
  | .callInd fn args k => callInd fn args k fun xs => Expr.induct (k xs)
  | .stackalloc size align body k =>
      stackalloc size align body k
        (fun p d => Expr.induct (body p d)) (fun xs => Expr.induct (k xs))
  | .jnz c t e => jnz c t e (Expr.induct t) (Expr.induct e)
  | .jump j args => jump j args
  | .ret vs => ret vs
  | .exit f args => exit f args
  | .hlt => hlt
  | .group bodies k => group bodies k (fun Js _ i xs => Blocks.induct_get (bodies Js) i xs)
      (fun Js => Expr.induct (k Js))

/-- Mutual helper for `Expr.induct`: induction on a block accessed by position `i`. -/
theorem Blocks.induct_get : {sig : List (List Ty)} → {ts : List Ty} → (bs : Blocks V L rs sig) →
    (i : Member ts sig) → (xs : Tup V ts) → motive (bs.get i xs)
  | _, _, .cons b _, .here, xs => Expr.induct (b xs)
  | _, _, .cons _ bs, .there i, xs => Blocks.induct_get bs i xs
end
end

/-! ## Positional characterization of `Closed` -/

/-- `Closed` holds iff every block in the group implies its corresponding join point by position. -/
theorem closed_iff (Γ : Env) {rs : List Ty} (Q : Post rs) (X : XPost) :
    {sig : List (List Ty)} → (bs : Blocks Val Cont rs sig) → (Js : Tup Cont sig) →
    (Closed Γ Q X bs Js ↔
      ∀ {ts} (i : Member ts sig) xs m, wp Γ Q X (bs.get i xs) m → Js.get i xs m)
  | [], .nil, () => by dsimp only [Closed]; simp only [true_iff]; intro _ i; exact nomatch i
  | _ :: _, .cons b bs, (J, Js) => by
    change ((∀ xs m, wp Γ Q X (b xs) m → J xs m) ∧ Closed Γ Q X bs Js) ↔ _
    rw [closed_iff Γ Q X bs Js]
    constructor
    · rintro ⟨hb, hbs⟩ _ i xs m h
      cases i with
      | here => exact hb xs m h
      | there i => exact hbs i xs m h
    · intro h
      exact ⟨fun xs m => h .here xs m, fun i xs m => h (.there i) xs m⟩

/-- Positional characterization of `ClosedRo`. -/
theorem closedRo_iff (ro : RoState) (Γ : Env) {rs : List Ty} (Q : Post rs) (X : XPost) :
    {sig : List (List Ty)} → (bs : Blocks Val Cont rs sig) → (Js : Tup Cont sig) →
    (ClosedRo ro Γ Q X bs Js ↔
      ∀ {ts} (i : Member ts sig) xs m, wpRo ro Γ Q X (bs.get i xs) m → Js.get i xs m)
  | [], .nil, () => by dsimp only [ClosedRo]; simp only [true_iff]; intro _ i; exact nomatch i
  | _ :: _, .cons b bs, (J, Js) => by
    change ((∀ xs m, wpRo ro Γ Q X (b xs) m → J xs m) ∧ ClosedRo ro Γ Q X bs Js) ↔ _
    rw [closedRo_iff ro Γ Q X bs Js]
    constructor
    · rintro ⟨hb, hbs⟩ _ i xs m h
      cases i with
      | here => exact hb xs m h
      | there i => exact hbs i xs m h
    · intro h
      exact ⟨fun xs m => h .here xs m, fun i xs m => h (.there i) xs m⟩

/-- Positional characterization of `ClosedRoInd`. -/
theorem closedRoInd_iff (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) {rs : List Ty}
    (Q : Post rs) (X : XPost) :
    {sig : List (List Ty)} → (bs : Blocks Val Cont rs sig) → (Js : Tup Cont sig) →
    (ClosedRoInd ro Γ Ψ Q X bs Js ↔
      ∀ {ts} (i : Member ts sig) xs m, wpRoInd ro Γ Ψ Q X (bs.get i xs) m → Js.get i xs m)
  | [], .nil, () => by dsimp only [ClosedRoInd]; simp only [true_iff]; intro _ i; exact nomatch i
  | _ :: _, .cons b bs, (J, Js) => by
    change ((∀ xs m, wpRoInd ro Γ Ψ Q X (b xs) m → J xs m) ∧ ClosedRoInd ro Γ Ψ Q X bs Js) ↔ _
    rw [closedRoInd_iff ro Γ Ψ Q X bs Js]
    constructor
    · rintro ⟨hb, hbs⟩ _ i xs m h
      cases i with
      | here => exact hb xs m h
      | there i => exact hbs i xs m h
    · intro h
      exact ⟨fun xs m => h .here xs m, fun i xs m => h (.there i) xs m⟩

/-! ## Monotonicity of `wp` and `Func.spec` -/

private theorem wp_conseq_aux {Γ Γ' : Env}
    (hΓ : ∀ g as bs xs m P E, Γ g as bs xs m P E → Γ' g as bs xs m P E)
    {rs : List Ty} (e : Expr Val Cont rs) :
    ∀ {Q Q' : Post rs} {X X' : XPost},
      (∀ vs m, Q vs m → Q' vs m) → (∀ f cs xs m, X f cs xs m → X' f cs xs m) →
      ∀ m, wp Γ Q X e m → wp Γ' Q' X' e m := by
  induction e using Expr.induct with
  | let_ op k ih =>
    intro Q Q' X X' hQ hX m h
    dsimp only [wp] at h ⊢
    exact Op.wp_mono (fun r => ih r hQ hX m) h
  | roAddr _ _ _ =>
    intro _ _ _ _ _ _ _ h
    exact False.elim h
  | fnAddr _ _ _ =>
    intro _ _ _ _ _ _ _ h
    exact False.elim h
  | load t a k ih =>
    intro Q Q' X X' hQ hX m ⟨v, hv, h⟩
    exact ⟨v, hv, ih v hQ hX m h⟩
  | store v a k ih =>
    intro Q Q' X X' hQ hX m ⟨hok, h⟩
    exact ⟨hok, ih hQ hX _ h⟩
  | call f args k ih =>
    intro Q Q' X X' hQ hX m ⟨P, E, hG, hP, hE⟩
    exact ⟨P, E, hΓ f _ _ _ m P E hG, fun r m' hr => ih r hQ hX m' (hP r m' hr),
      fun g cs xs m' he => hX g cs xs m' (hE g cs xs m' he)⟩
  | callTable tbl idx args k ih =>
    intro Q Q' X X' hQ hX m ⟨f, hf, P, E, hG, hP, hE⟩
    exact ⟨f, hf, P, E, hΓ f _ _ _ m P E hG, fun r m' hr => ih r hQ hX m' (hP r m' hr),
      fun g cs xs m' he => hX g cs xs m' (hE g cs xs m' he)⟩
  | callInd _ _ _ _ =>
    intro _ _ _ _ _ _ _ h
    exact False.elim h
  | stackalloc size align body k ihb ihk =>
    intro Q Q' X X' hQ hX m ⟨hok, h⟩
    refine ⟨hok, fun p bs hal hlen m_all hm done hdone => ?_⟩
    have hdone0 : ∀ res m_out,
        (∃ m', (Std.ExtHashMap.sep (Eq m') (region p size)) m_out ∧ wp Γ Q X (k res) m') →
        done res m_out :=
      fun res m_out ⟨m', hm', hk⟩ => hdone res m_out ⟨m', hm', ihk res hQ hX m' hk⟩
    exact ihb p done
      (fun r _ ⟨m', hm', hqr⟩ => ⟨m', hm', hQ r m' hqr⟩)
      (fun g cs xs _ hxm =>
        Std.ExtHashMap.sep_mono (fun _ hx => hX g cs xs _ hx) (fun _ hr => hr) hxm)
      m_all (h p bs hal hlen m_all hm done hdone0)
  | jnz c t e iht ihe =>
    intro Q Q' X X' hQ hX m h
    exact ⟨fun hc => iht hQ hX m (h.1 hc), fun hc => ihe hQ hX m (h.2 hc)⟩
  | jump j args => intro _ _ _ _ _ _ _ h; exact h
  | ret vs => intro _ _ _ _ hQ _ m h; exact hQ _ m h
  | exit f args => intro _ _ _ _ _ hX m h; exact hX f _ _ m h
  | hlt => intro _ _ _ _ _ _ _ h; exact h
  | group bodies k ihb ihk =>
    intro Q Q' X X' hQ hX m h Js hc
    refine ihk Js hQ hX m (h Js ?_)
    rw [closed_iff] at hc ⊢
    exact fun i xs m' hb => hc i xs m' (ihb Js i xs hQ hX m' hb)

theorem wp_conseq {Γ Γ' : Env} {rs : List Ty} {Q Q' : Post rs} {X X' : XPost}
    (hΓ : ∀ g as bs xs m P E, Γ g as bs xs m P E → Γ' g as bs xs m P E)
    (hQ : ∀ vs m, Q vs m → Q' vs m) (hX : ∀ f cs xs m, X f cs xs m → X' f cs xs m)
    (e : Expr Val Cont rs) : ∀ m, wp Γ Q X e m → wp Γ' Q' X' e m :=
  wp_conseq_aux hΓ e hQ hX

/-- Consequence rule for `wp`, proved via `wp_conseq`. -/
theorem wp_mono {Γ : Env} {rs : List Ty} {Q Q' : Post rs} {X X' : XPost}
    (hQ : ∀ vs m, Q vs m → Q' vs m) (hX : ∀ f cs xs m, X f cs xs m → X' f cs xs m)
    (e : Expr Val Cont rs) : ∀ m, wp Γ Q X e m → wp Γ Q' X' e m :=
  wp_conseq (fun _ _ _ _ _ _ _ h => h) hQ hX e

/-- A typed function contract is monotone in both postconditions. -/
@[expose] def Spec.Mono {as bs : List Ty} (spec : Spec as bs) : Prop :=
  ∀ xs m (Q Q' : Post bs) (X X' : XPost),
    (∀ vs m, Q vs m → Q' vs m) →
    (∀ f cs ys m, X f cs ys m → X' f cs ys m) →
    spec xs m Q X → spec xs m Q' X'

theorem Func.spec_mono {as rs : List Ty} (Γ : Env) (f : Func as rs) : (Func.spec Γ f).Mono :=
  fun xs m _ _ _ _ hQ hX h => wp_mono hQ hX (f Val Cont xs) m h

theorem wp_env_mono {Γ Γ' : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hΓ : ∀ g as bs xs m P E, Γ g as bs xs m P E → Γ' g as bs xs m P E)
    (e : Expr Val Cont rs) : ∀ m, wp Γ Q X e m → wp Γ' Q X e m :=
  wp_conseq hΓ (fun _ _ h => h) (fun _ _ _ _ h => h) e

theorem Func.spec_env_mono {Γ Γ' : Env} {as rs : List Ty}
    (hΓ : ∀ g cs ds xs m P E, Γ g cs ds xs m P E → Γ' g cs ds xs m P E)
    {f : Func as rs} {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.spec Γ f xs m Q X) : Func.spec Γ' f xs m Q X :=
  wp_env_mono hΓ (f Val Cont xs) m h

/-! ## Structured loop and join rules -/

/-- A one-block loop proved by strong induction on a `Nat`-indexed invariant. -/
theorem wp_loop {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (body : Cont ts → Tup Val ts → Expr Val Cont rs)
    (entry : Cont ts → Expr Val Cont rs)
    (Inv : Nat → Tup Val ts → Mem 64 → Prop)
    (hbody : ∀ (J : Cont ts) n xs m,
      (∀ n' ys m', n' < n → Inv n' ys m' → J ys m') →
      Inv n xs m → wp Γ Q X (body J xs) m)
    (hentry : ∀ J : Cont ts, (∀ n xs m, Inv n xs m → J xs m) → wp Γ Q X (entry J) m) :
    wp Γ Q X (.group (sig := [ts]) (fun Js => .cons (body Js.1) .nil)
      (fun Js => entry Js.1)) m := by
  dsimp only [wp]
  intro ⟨J, ⟨⟩⟩ hc
  have hc : ∀ xs m, wp Γ Q X (body J xs) m → J xs m := hc.1
  apply hentry
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    exact fun xs m hinv => hc xs m (hbody J n xs m (fun n' ys m' h => ih n' h ys m') hinv)

/-- `wp_loop` specialized to `loop1`. -/
theorem wp_loop1 {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (body : Cont ts → Tup Val ts → Expr Val Cont rs)
    (entry : Cont ts → Expr Val Cont rs)
    (Inv : Nat → Tup Val ts → Mem 64 → Prop)
    (hbody : ∀ (J : Cont ts) n xs m,
      (∀ n' ys m', n' < n → Inv n' ys m' → J ys m') →
      Inv n xs m → wp Γ Q X (body J xs) m)
    (hentry : ∀ J : Cont ts, (∀ n xs m, Inv n xs m → J xs m) → wp Γ Q X (entry J) m) :
    wp Γ Q X (loop1 body entry) m :=
  wp_loop body entry Inv hbody hentry

/-- A forward (non-recursive) join point in a one-block group. -/
theorem wp_join {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (body : Tup Val ts → Expr Val Cont rs) (entry : Cont ts → Expr Val Cont rs)
    (P : Tup Val ts → Mem 64 → Prop)
    (hbody : ∀ xs m, P xs m → wp Γ Q X (body xs) m)
    (hentry : ∀ J : Cont ts, (∀ xs m, P xs m → J xs m) → wp Γ Q X (entry J) m) :
    wp Γ Q X (.group (sig := [ts]) (fun _ => .cons body .nil) (fun Js => entry Js.1)) m :=
  wp_loop (fun _ => body) entry (fun _ => P) (fun _ _ xs m _ h => hbody xs m h)
    fun J hJ => hentry J (hJ 0)

/-! ## Call and operation simplification rules -/

section
variable {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}

theorem wp_let {ts : List Ty} (op : Op Val ts) (k : Tup Val ts → Expr Val Cont rs) :
    wp Γ Q X (.let_ op k) m = op.wp (fun r => wp Γ Q X (k r) m) := rfl

@[simp] theorem wp_let_op1 {t ts} (c : OpCode [t] ts) (a : Arg Val t)
    (k : Tup Val ts → Expr Val Cont rs) :
    wp Γ Q X (.let_ (op1 c a) k) m = c.wp (a.val, ()) (fun r => wp Γ Q X (k r) m) := rfl

@[simp] theorem wp_let_op2 {t u ts} (c : OpCode [t, u] ts) (a : Arg Val t) (b : Arg Val u)
    (k : Tup Val ts → Expr Val Cont rs) :
    wp Γ Q X (.let_ (op2 c a b) k) m =
      c.wp (a.val, b.val, ()) (fun r => wp Γ Q X (k r) m) := rfl

@[simp] theorem wp_let_op3 {t u w ts} (c : OpCode [t, u, w] ts) (a : Arg Val t) (b : Arg Val u)
    (d : Arg Val w) (k : Tup Val ts → Expr Val Cont rs) :
    wp Γ Q X (.let_ (op3 c a b d) k) m =
      c.wp (a.val, b.val, d.val, ()) (fun r => wp Γ Q X (k r) m) := rfl

@[simp] theorem wp_jnz (c : Arg Val .bool) (t e : Expr Val Cont rs) :
    wp Γ Q X (.jnz c t e) m =
      ((c.val = true → wp Γ Q X t m) ∧ (c.val = false → wp Γ Q X e m)) := rfl

@[simp] theorem wp_jump {ts} (j : Cont ts) (args : Tup (Arg Val) ts) :
    wp Γ Q X (.jump j args) m = j (vals args) m := rfl

@[simp] theorem wp_ret (vs : Tup (Arg Val) rs) :
    wp Γ Q X (.ret vs) m = Q (vals vs) m := rfl

@[simp] theorem wp_exit (f : Sym) {as : List Ty} (args : Tup (Arg Val) as) :
    wp Γ Q X (.exit f args) m = X f as (vals args) m := rfl

theorem wp_load (t : Ty) (a : Arg Val i64) (k : Val t → Expr Val Cont rs) :
    wp Γ Q X (.load t a k) m = (∃ v, loadVal m t a.val = some v ∧ wp Γ Q X (k v) m) := rfl

theorem wp_store {t : Ty} (v : Arg Val t) (a : Arg Val i64) (k : Expr Val Cont rs) :
    wp Γ Q X (.store v a k) m = (storeOk m t a.val ∧ wp Γ Q X k (storeMem m t a.val v.val)) := rfl

theorem wp_call_of_spec {f : Sym} {as bs : List Ty} (args : Tup (Arg Val) as)
    (k : Tup Val bs → Expr Val Cont rs)
    (h : Γ f as bs (vals args) m (fun r m' => wp Γ Q X (k r) m') X) :
    wp Γ Q X (.call f args k) m :=
  ⟨_, _, h, fun _ _ hr => hr, fun _ _ _ _ hx => hx⟩

theorem wp_call_ret1 {f : Sym} {as : List Ty} {b : Ty}
    (args : Tup (Arg Val) as)
    (k : Tup Val [b] → Expr Val Cont rs) (Pred : Val b → Mem 64 → Prop)
    (hcall : Γ f as [b] (vals args) m (fun (r, ()) m' => Pred r m') (fun _ _ _ _ => False))
    (hk : ∀ r m', Pred r m' → wp Γ Q X (k (r, ())) m') :
    wp Γ Q X (.call f args k) m :=
  ⟨_, _, hcall, fun (r, ()) m' hr => hk r m' hr, fun _ _ _ _ hx => hx.elim⟩

theorem wp_callTable_of_spec {tbl : CallTable} {as bs : List Ty} (idx : Arg Val i32)
    (args : Tup (Arg Val) as) (k : Tup Val bs → Expr Val Cont rs) {f : Sym}
    (hf : tbl.targets[idx.val.toNat]? = some f)
    (h : Γ f as bs (vals args) m (fun r m' => wp Γ Q X (k r) m') X) :
    wp Γ Q X (.callTable tbl idx args k) m :=
  ⟨f, hf, _, _, h, fun _ _ hr => hr, fun _ _ _ _ hx => hx⟩

theorem wp_callTable_ret1 {tbl : CallTable} {as : List Ty} {b : Ty} (idx : Arg Val i32)
    (args : Tup (Arg Val) as) (k : Tup Val [b] → Expr Val Cont rs) {f : Sym}
    (hf : tbl.targets[idx.val.toNat]? = some f) (Pred : Val b → Mem 64 → Prop)
    (hcall : Γ f as [b] (vals args) m (fun (r, ()) m' => Pred r m') (fun _ _ _ _ => False))
    (hk : ∀ r m', Pred r m' → wp Γ Q X (k (r, ())) m') :
    wp Γ Q X (.callTable tbl idx args k) m :=
  ⟨f, hf, _, _, hcall, fun (r, ()) m' hr => hk r m' hr, fun _ _ _ _ hx => hx.elim⟩

theorem checkStackAllocOk_iff {size align : Nat} :
    checkStackAllocOk size align = true ↔ StackAllocOk size align := by
  simp only [checkStackAllocOk, StackAllocOk, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq,
    Nat.dvd_iff_mod_eq_zero]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩

theorem wp_stackalloc {size align : Nat} {ts : List Ty}
    (body : Val i64 → Cont ts → Expr Val Cont rs) (k : Tup Val ts → Expr Val Cont rs)
    (hok : StackAllocOk size align)
    (hbody : ∀ (p : BitVec 64) (bs : List UInt8),
      aligned p align →
      bs.length = size →
      ∀ m_all, (Std.ExtHashMap.sep (Eq m) (bytes p bs)) m_all →
        ∀ (done : Cont ts),
          (∀ res m_out,
            (∃ m', (Std.ExtHashMap.sep (Eq m') (region p size)) m_out ∧ wp Γ Q X (k res) m') →
            done res m_out) →
          wp Γ
            (fun r m_out => ∃ m', (Std.ExtHashMap.sep (Eq m') (region p size)) m_out ∧ Q r m')
            (fun g cs xs m_out => (Std.ExtHashMap.sep (X g cs xs) (region p size)) m_out)
            (body p done) m_all) :
    wp Γ Q X (.stackalloc size align body k) m :=
  ⟨hok, hbody⟩

/-- Direct instantiation helper: specialize `done` to the canonical postcondition when
consuming a `wp` hypothesis. -/
theorem wp_stackalloc_body {size align : Nat} {ts : List Ty}
    {body : Val i64 → Cont ts → Expr Val Cont rs} {k : Tup Val ts → Expr Val Cont rs}
    (h : wp Γ Q X (.stackalloc size align body k) m)
    {p : BitVec 64} {bs : List UInt8} (hal : aligned p align) (hlen : bs.length = size)
    {m_all : Mem 64} (hm : (Std.ExtHashMap.sep (Eq m) (bytes p bs)) m_all) :
    wp Γ
      (fun r m_out => ∃ m', (Std.ExtHashMap.sep (Eq m') (region p size)) m_out ∧ Q r m')
      (fun g cs xs m_out => (Std.ExtHashMap.sep (X g cs xs) (region p size)) m_out)
      (body p fun res m_out =>
        ∃ m', (Std.ExtHashMap.sep (Eq m') (region p size)) m_out ∧ wp Γ Q X (k res) m')
      m_all :=
  h.2 p bs hal hlen m_all hm _ (fun _ _ hx => hx)

/-! ## Named-result operation rules for `addc`, `subb`, `umulw` -/

theorem wp_addc {n : Nat} (a b : Arg Val (.bits n)) (c : Arg Val .bool)
    (k : Tup Val [.bits n, .bool] → Expr Val Cont rs)
    (h : ∀ (s : BitVec n) (co : Bool),
      co.toNat * 2 ^ n + s.toNat = a.val.toNat + b.val.toNat + c.val.toNat →
      wp Γ Q X (k (s, co, ())) m) :
    wp Γ Q X (.let_ (op3 (.addc n) a b c) k) m := by
  rw [wp_let_op3]
  exact h _ _ (addc_toNat _ _ _)

theorem wp_subb {n : Nat} (a b : Arg Val (.bits n)) (c : Arg Val .bool)
    (k : Tup Val [.bits n, .bool] → Expr Val Cont rs)
    (h : ∀ (d : BitVec n) (bo : Bool),
      d.toNat + b.val.toNat + c.val.toNat = a.val.toNat + bo.toNat * 2 ^ n →
      wp Γ Q X (k (d, bo, ())) m) :
    wp Γ Q X (.let_ (op3 (.subb n) a b c) k) m := by
  rw [wp_let_op3]
  exact h _ _ (subb_toNat _ _ _)

theorem wp_umulw {n : Nat} (a b : Arg Val (.bits n))
    (k : Tup Val [.bits n, .bits n] → Expr Val Cont rs)
    (h : ∀ lo hi : BitVec n, hi.toNat * 2 ^ n + lo.toNat = a.val.toNat * b.val.toNat →
      wp Γ Q X (k (lo, hi, ())) m) :
    wp Γ Q X (.let_ (op2 (.umulw n) a b) k) m := by
  rw [wp_let_op2]
  refine h _ _ ?_
  have := (umulw_toNat a.val b.val).1
  rw [Nat.mul_comm] at this
  omega

end

/-! ## Separation-logic frame rules for `Func.wp` (`<= std3`) -/

section WpFrame

open Std Std.ExtHashMap

private def WpDiagV (G : Ctx Val Val) : Prop :=
  ∀ p ∈ G, p.2.1 = p.2.2

private theorem wpDiagV_cons {G : Ctx Val Val} {t : Ty} {v : Val t} (hG : WpDiagV G) :
    WpDiagV (⟨t, v, v⟩ :: G) := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp'
  · rfl
  · exact hG p hp'

private theorem wpDiagV_zip_self : {ts : List Ty} → (xs : Tup Val ts) →
    WpDiagV (Tup.zip xs xs)
  | [], () => fun _ h => nomatch h
  | _ :: _, (_, xs) => fun p hp => by
    cases hp with
    | head => rfl
    | tail _ hp => exact wpDiagV_zip_self xs p hp

private theorem wpDiagV_zip_append {G : Ctx Val Val} {ts : List Ty} {xs : Tup Val ts}
    (hG : WpDiagV G) : WpDiagV (Tup.zip xs xs ++ G) := by
  intro p hp
  rcases List.mem_append.mp hp with h1 | h2
  · exact wpDiagV_zip_self xs p h1
  · exact hG p h2

private theorem wpArgRel_eq_val {G : Ctx Val Val} (hG : WpDiagV G) {t : Ty}
    {a₁ a₂ : Arg Val t} (h : ArgRel G t a₁ a₂) : a₁.val = a₂.val := by
  cases h with
  | var hm => exact hG _ hm
  | imm _ => rfl

private theorem wpTRel_argRel_eq_vals {G : Ctx Val Val} (hG : WpDiagV G) :
    {ts : List Ty} → {as₁ as₂ : Tup (Arg Val) ts} →
    TRel (ArgRel G) as₁ as₂ → vals as₁ = vals as₂
  | [], (), (), .nil => rfl
  | _ :: _, (_, _), (_, _), .cons h hs =>
    Prod.ext (wpArgRel_eq_val hG h) (wpTRel_argRel_eq_vals hG hs)

private def wpFrameCont {ts : List Ty} (r : Mem 64) (J : Cont ts) : Cont ts :=
  fun xs m => m.inter r = ∅ → J xs (m.union r)

private def wpFrameConts (r : Mem 64) : {sig : List (List Ty)} → Tup Cont sig → Tup Cont sig
  | [], () => ()
  | _ :: _, (J, Js) => (wpFrameCont r J, wpFrameConts r Js)

private def WpFrameD (r : Mem 64) (D : Ctx Cont Cont) : Prop :=
  ∀ p ∈ D, ∀ xs m, m.inter r = ∅ → p.2.1 xs m → p.2.2 xs (m.union r)

private theorem wpFrameD_zip (r : Mem 64) :
    {sig : List (List Ty)} → (Js : Tup Cont sig) →
    WpFrameD r (Tup.zip (wpFrameConts r Js) Js)
  | [], () => fun _ h => nomatch h
  | _ :: _, (_, Js) => fun p hp => by
    cases hp with
    | head => intro xs m hdisj h; exact h hdisj
    | tail _ hp => exact wpFrameD_zip r Js p hp

private theorem wp_mem_union_assoc (a b c : Mem 64) :
    (a.union b).union c = a.union (b.union c) := by
  apply ExtHashMap.ext_getElem?
  intro k
  simpa only [ExtHashMap.union_eq, ExtHashMap.getElem?_union] using (Option.or_assoc).symm

mutual
private theorem wp_frame_aux {r : Mem 64} {Γ₁ Γ₂ : Env} {rs : List Ty}
    (hΓ : ∀ f as bs args m₁ P E, m₁.inter r = ∅ →
      Γ₁ f as bs args m₁ P E →
      Γ₂ f as bs args (m₁.union r)
        (fun vs m' => (P vs ⋆ Eq r) m')
        (fun g cs xs m' => (E g cs xs ⋆ Eq r) m'))
    {G : Ctx Val Val} {D : Ctx Cont Cont}
    {e₁ e₂ : Expr Val Cont rs} (hwf : Wf G D e₁ e₂) :
    ∀ {Q : Post rs} {X : XPost},
    WpDiagV G → WpFrameD r D → ∀ {m : Mem 64}, m.inter r = ∅ →
    wp Γ₁ Q X e₁ m →
    wp Γ₂ (fun vs m' => (Q vs ⋆ Eq r) m') (fun g cs xs m' => (X g cs xs ⋆ Eq r) m')
      e₂ (m.union r) := by
  cases hwf with
  | let_ hop hk =>
    intro Q X hG hD m hdisj h
    cases hop with
    | mk code hargs =>
      dsimp only [wp, Op.wp] at h ⊢
      rw [← wpTRel_argRel_eq_vals hG hargs]
      exact OpCode.wp_mono code _
        (fun res => wp_frame_aux hΓ (hk res res) (wpDiagV_zip_append hG) hD hdisj) h
  | roAddr _ _ =>
    intro _ _ _ _ _ _ h
    exact False.elim h
  | fnAddr _ _ =>
    intro _ _ _ _ _ _ h
    exact False.elim h
  | load t ha hk =>
    intro Q X hG hD m hdisj ⟨v, hv, hcont⟩
    rw [wpArgRel_eq_val hG ha] at hv
    have hM : (Eq m ⋆ Eq r) (m.union r) := sep_iff.mpr ⟨m, r, rfl, hdisj, rfl, rfl⟩
    exact ⟨v, loadVal_frame hM hv, wp_frame_aux hΓ (hk v v) (wpDiagV_cons hG) hD hdisj hcont⟩
  | @store _ _ _ v₁ v₂ _ _ _ _ hv ha hk =>
    intro Q X hG hD m hdisj ⟨hok, hcont⟩
    rw [wpArgRel_eq_val hG ha] at hok
    rw [wpArgRel_eq_val hG hv, wpArgRel_eq_val hG ha] at hcont
    have hM : (Eq m ⋆ Eq r) (m.union r) := sep_iff.mpr ⟨m, r, rfl, hdisj, rfl, rfl⟩
    have hst := storeMem_frame hM hok v₂.val
    rw [sep_iff] at hst
    rcases hst with ⟨_, _, hu, hdisj', rfl, rfl⟩
    refine ⟨storeOk_frame hM hok, ?_⟩
    rw [← hu]
    exact wp_frame_aux hΓ hk hG hD hdisj' hcont
  | call f hargs hk =>
    intro Q X hG hD m hdisj ⟨P, E, hcall, hP, hE⟩
    rw [wpTRel_argRel_eq_vals hG hargs] at hcall
    refine ⟨fun vs m' => (P vs ⋆ Eq r) m', fun g cs xs m' => (E g cs xs ⋆ Eq r) m',
      hΓ f _ _ _ m P E hdisj hcall, ?_, ?_⟩
    · intro res m' hsep
      rw [sep_iff] at hsep
      rcases hsep with ⟨m₁, _, hu, hd, hp, rfl⟩
      rw [← hu]
      exact wp_frame_aux hΓ (hk res res) (wpDiagV_zip_append hG) hD hd (hP res m₁ hp)
    · intro g cs xs m' hsep
      rw [sep_iff] at hsep ⊢
      rcases hsep with ⟨m₁, r', hu, hd, he, hre⟩
      exact ⟨m₁, r', hu, hd, hE g cs xs m₁ he, hre⟩
  | callTable tbl hidx hargs hk =>
    intro Q X hG hD m hdisj ⟨f, hf, P, E, hcall, hP, hE⟩
    rw [wpArgRel_eq_val hG hidx] at hf
    rw [wpTRel_argRel_eq_vals hG hargs] at hcall
    refine ⟨f, hf, fun vs m' => (P vs ⋆ Eq r) m', fun g cs xs m' => (E g cs xs ⋆ Eq r) m',
      hΓ f _ _ _ m P E hdisj hcall, ?_, ?_⟩
    · intro res m' hsep
      rw [sep_iff] at hsep
      rcases hsep with ⟨m₁, _, hu, hd, hp, rfl⟩
      rw [← hu]
      exact wp_frame_aux hΓ (hk res res) (wpDiagV_zip_append hG) hD hd (hP res m₁ hp)
    · intro g cs xs m' hsep
      rw [sep_iff] at hsep ⊢
      rcases hsep with ⟨m₁, r', hu, hd, he, hre⟩
      exact ⟨m₁, r', hu, hd, hE g cs xs m₁ he, hre⟩
  | callInd _ _ _ =>
    intro _ _ _ _ _ _ h
    exact False.elim h
  | @stackalloc _ _ size align _ _ _ k₁ _ hbody hk =>
    intro Q X hG hD m hdisj ⟨hok, h⟩
    refine ⟨hok, fun p bs hal hlen m_all hm done₂ hdone₂ => ?_⟩
    rw [sep_iff] at hm
    rcases hm with ⟨mr, seg, hu, hd_mr_seg, rfl, rfl⟩
    have hd_m_seg : m.inter (bs.At p) = ∅ := by
      rw [ExtHashMap.eq_empty_iff_forall_not_mem]
      intro k hk'
      rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at hk'
      have h0 := eq_empty_iff_forall_not_mem.mp hd_mr_seg k
      rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff, ExtHashMap.union_eq,
        ExtHashMap.mem_union_iff] at h0
      exact h0 ⟨Or.inl hk'.1, hk'.2⟩
    have hd_r_seg : r.inter (bs.At p) = ∅ := by
      rw [ExtHashMap.eq_empty_iff_forall_not_mem]
      intro k hk'
      rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at hk'
      have h0 := eq_empty_iff_forall_not_mem.mp hd_mr_seg k
      rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff, ExtHashMap.union_eq,
        ExtHashMap.mem_union_iff] at h0
      exact h0 ⟨Or.inr hk'.1, hk'.2⟩
    have hd_mseg_r : (m.union (bs.At p)).inter r = ∅ := by
      rw [ExtHashMap.eq_empty_iff_forall_not_mem]
      intro k hk'
      rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff, ExtHashMap.union_eq,
        ExtHashMap.mem_union_iff] at hk'
      rcases hk'.1 with hm_k | hs_k
      · have h0 := eq_empty_iff_forall_not_mem.mp hdisj k
        rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at h0
        exact h0 ⟨hm_k, hk'.2⟩
      · have h0 := eq_empty_iff_forall_not_mem.mp hd_r_seg k
        rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at h0
        exact h0 ⟨hk'.2, hs_k⟩
    have hm_all_eq : (m.union (bs.At p)).union r = m_all := by
      rw [← hu, wp_mem_union_assoc, union_comm_of_disjoint (bs.At p) r (disjoint_symm hd_r_seg),
        ← wp_mem_union_assoc]
    have hm₁ : (Eq m ⋆ bytes p bs) (m.union (bs.At p)) :=
      sep_iff.mpr ⟨m, bs.At p, rfl, hd_m_seg, rfl, rfl⟩
    let done₁ : Cont _ := wpFrameCont r done₂
    have hD1 : WpFrameD r [⟨_, done₁, done₂⟩] := by
      intro q hq
      cases hq with
      | head => intro xs m₁ hd₁ h1; exact h1 hd₁
      | tail _ hq => exact nomatch hq
    have hdone₁ : ∀ res m_out₁,
        (∃ m₁', (Eq m₁' ⋆ region p size) m_out₁ ∧ wp Γ₁ Q X (k₁ res) m₁') →
        done₁ res m_out₁ := by
      rintro res m_out₁ ⟨m₁', hsep', hk₁⟩ hd_out_r
      rw [sep_iff] at hsep'
      rcases hsep' with ⟨_, seg', hu', hd', rfl, hreg'⟩
      have hd_m1_r : m₁'.inter r = ∅ := by
        rw [ExtHashMap.eq_empty_iff_forall_not_mem]
        intro k hk'
        rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at hk'
        have h0 := eq_empty_iff_forall_not_mem.mp hd_out_r k
        rw [← hu', ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff, ExtHashMap.union_eq,
          ExtHashMap.mem_union_iff] at h0
        exact h0 ⟨Or.inl hk'.1, hk'.2⟩
      have hd_seg_r : seg'.inter r = ∅ := by
        rw [ExtHashMap.eq_empty_iff_forall_not_mem]
        intro k hk'
        rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at hk'
        have h0 := eq_empty_iff_forall_not_mem.mp hd_out_r k
        rw [← hu', ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff, ExtHashMap.union_eq,
          ExtHashMap.mem_union_iff] at h0
        exact h0 ⟨Or.inr hk'.1, hk'.2⟩
      have hd_m1r_seg : (m₁'.union r).inter seg' = ∅ := by
        rw [ExtHashMap.eq_empty_iff_forall_not_mem]
        intro k hk'
        rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff, ExtHashMap.union_eq,
          ExtHashMap.mem_union_iff] at hk'
        rcases hk'.1 with h1 | h2
        · have h0 := eq_empty_iff_forall_not_mem.mp hd' k
          rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at h0
          exact h0 ⟨h1, hk'.2⟩
        · have h0 := eq_empty_iff_forall_not_mem.mp hd_seg_r k
          rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at h0
          exact h0 ⟨hk'.2, h2⟩
      have hu_out : (m₁'.union r).union seg' = m_out₁.union r := by
        rw [← hu', wp_mem_union_assoc, union_comm_of_disjoint r seg' (disjoint_symm hd_seg_r),
          ← wp_mem_union_assoc]
      exact hdone₂ res (m_out₁.union r)
        ⟨m₁'.union r, sep_iff.mpr ⟨m₁'.union r, seg', hu_out, hd_m1r_seg, rfl, hreg'⟩,
          wp_frame_aux hΓ (hk res res) (wpDiagV_zip_append hG) hD hd_m1_r hk₁⟩
    have hbody' := wp_frame_aux hΓ (hbody p p done₁ done₂) (wpDiagV_cons hG) hD1 hd_mseg_r
      (h p bs hal hlen (m.union (bs.At p)) hm₁ done₁ hdone₁)
    rw [hm_all_eq] at hbody'
    refine wp_mono ?_ ?_ _ m_all hbody'
    · intro vs m_out hsep
      rw [sep_iff] at hsep
      rcases hsep with ⟨m_a, _, hu_a, hd_a, ⟨m₁', hsep₁, hq₁⟩, rfl⟩
      rw [sep_iff] at hsep₁
      rcases hsep₁ with ⟨_, seg', hu₁, hd₁, rfl, hreg'⟩
      have hd_m1_r : m₁'.inter r = ∅ := by
        rw [ExtHashMap.eq_empty_iff_forall_not_mem]
        intro k hk'
        rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at hk'
        have h0 := eq_empty_iff_forall_not_mem.mp hd_a k
        rw [← hu₁, ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff, ExtHashMap.union_eq,
          ExtHashMap.mem_union_iff] at h0
        exact h0 ⟨Or.inl hk'.1, hk'.2⟩
      have hd_seg_r : seg'.inter r = ∅ := by
        rw [ExtHashMap.eq_empty_iff_forall_not_mem]
        intro k hk'
        rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at hk'
        have h0 := eq_empty_iff_forall_not_mem.mp hd_a k
        rw [← hu₁, ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff, ExtHashMap.union_eq,
          ExtHashMap.mem_union_iff] at h0
        exact h0 ⟨Or.inr hk'.1, hk'.2⟩
      have hd_m1r_seg : (m₁'.union r).inter seg' = ∅ := by
        rw [ExtHashMap.eq_empty_iff_forall_not_mem]
        intro k hk'
        rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff, ExtHashMap.union_eq,
          ExtHashMap.mem_union_iff] at hk'
        rcases hk'.1 with h1 | h2
        · have h0 := eq_empty_iff_forall_not_mem.mp hd₁ k
          rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at h0
          exact h0 ⟨h1, hk'.2⟩
        · have h0 := eq_empty_iff_forall_not_mem.mp hd_seg_r k
          rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at h0
          exact h0 ⟨hk'.2, h2⟩
      refine ⟨m₁'.union r, sep_iff.mpr ⟨m₁'.union r, seg', ?_, hd_m1r_seg, rfl, hreg'⟩,
        sep_iff.mpr ⟨m₁', r, rfl, hd_m1_r, hq₁, rfl⟩⟩
      rw [← hu_a, ← hu₁, wp_mem_union_assoc,
        union_comm_of_disjoint r seg' (disjoint_symm hd_seg_r), ← wp_mem_union_assoc]
    · intro g cs xs m_out hsep
      rw [sep_assoc, sep_comm (region p size) (Eq r), ← sep_assoc] at hsep
      exact hsep
  | jnz hc ht he =>
    intro Q X hG hD m hdisj h
    dsimp only [wp] at h ⊢
    rw [wpArgRel_eq_val hG hc] at h
    exact ⟨fun h1 => wp_frame_aux hΓ ht hG hD hdisj (h.1 h1),
      fun h2 => wp_frame_aux hΓ he hG hD hdisj (h.2 h2)⟩
  | jump hj hargs =>
    intro Q X hG hD m hdisj h
    dsimp only [wp] at h ⊢
    rw [← wpTRel_argRel_eq_vals hG hargs]
    exact hD _ hj _ m hdisj h
  | ret hvs =>
    intro Q X hG _ m hdisj h
    dsimp only [wp] at h ⊢
    rw [← wpTRel_argRel_eq_vals hG hvs]
    exact sep_iff.mpr ⟨m, r, rfl, hdisj, h, rfl⟩
  | exit f hargs =>
    intro Q X hG _ m hdisj h
    dsimp only [wp] at h ⊢
    rw [← wpTRel_argRel_eq_vals hG hargs]
    exact sep_iff.mpr ⟨m, r, rfl, hdisj, h, rfl⟩
  | hlt => intro _ _ _ _ _ _ h; exact False.elim h
  | group hb hk =>
    intro Q X hG hD m hdisj h Js hc
    have hD' : WpFrameD r (Tup.zip (wpFrameConts r Js) Js ++ D) := by
      intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · exact wpFrameD_zip r Js p hp
      · exact hD p hp
    have hcl := closed_frame_aux hΓ (hb (wpFrameConts r Js) Js) hG hD' hc
    exact wp_frame_aux hΓ (hk (wpFrameConts r Js) Js) hG hD' hdisj (h (wpFrameConts r Js) hcl)

private theorem closed_frame_aux {r : Mem 64} {Γ₁ Γ₂ : Env} {rs : List Ty}
    (hΓ : ∀ f as bs args m₁ P E, m₁.inter r = ∅ →
      Γ₁ f as bs args m₁ P E →
      Γ₂ f as bs args (m₁.union r)
        (fun vs m' => (P vs ⋆ Eq r) m')
        (fun g cs xs m' => (E g cs xs ⋆ Eq r) m'))
    {G : Ctx Val Val} {D : Ctx Cont Cont} {sig : List (List Ty)}
    {bs₁ bs₂ : Blocks Val Cont rs sig} (hwfb : WfB G D bs₁ bs₂)
    {Q : Post rs} {X : XPost}
    (hG : WpDiagV G) (hD : WpFrameD r D)
    {Js : Tup Cont sig}
    (hc : Closed Γ₂ (fun vs m' => (Q vs ⋆ Eq r) m')
            (fun g cs xs m' => (X g cs xs ⋆ Eq r) m') bs₂ Js) :
    Closed Γ₁ Q X bs₁ (wpFrameConts r Js) := by
  cases hwfb with
  | nil => trivial
  | cons hbh hbs =>
    rcases Js with ⟨J, Js'⟩
    exact ⟨fun xs m hwp hdisj =>
        hc.1 xs (m.union r) (wp_frame_aux hΓ (hbh xs xs) (wpDiagV_zip_append hG) hD hdisj hwp),
      closed_frame_aux hΓ hbs hG hD hc.2⟩
end

/-- General separation-logic frame rule for `Func.wp` (mirroring `Func.wpRo_frame`):
any disjoint heap fragment `r` is preserved untouched (`⋆ Eq r`) across well-formed
execution provided every callee in `Γ₁` admits framing by `r` into `Γ₂`. -/
theorem Func.wp_frame {r : Mem 64} {Γ₁ Γ₂ : Env} {as rs : List Ty}
    (hΓ : ∀ f as' bs' args m₁ P E, m₁.inter r = ∅ →
      Γ₁ f as' bs' args m₁ P E →
      Γ₂ f as' bs' args (m₁.union r)
        (fun vs m' => (Std.ExtHashMap.sep (P vs) (Eq r)) m')
        (fun g cs xs m' => (Std.ExtHashMap.sep (E g cs xs) (Eq r)) m'))
    {fn : Func as rs} (hwf : fn.Wf) {xs : Tup Val as} {m : Mem 64}
    {Q : Post rs} {X : XPost} (hdisj : m.inter r = ∅)
    (hwp : Func.wp Γ₁ fn xs m Q X) :
    Func.wp Γ₂ fn xs (m.union r)
      (fun vs m' => (Std.ExtHashMap.sep (Q vs) (Eq r)) m')
      (fun g cs xs m' => (Std.ExtHashMap.sep (X g cs xs) (Eq r)) m') :=
  wp_frame_aux hΓ (hwf Val Val Cont Cont xs xs) (wpDiagV_zip_self xs)
    (fun _ h => nomatch h) hdisj hwp

/-- Leaf/no-call specialization of `Func.wp_frame`. -/
theorem Func.wp_frame_pure {r : Mem 64} {Γ : Env} {as rs : List Ty}
    {fn : Func as rs} (hwf : fn.Wf) {xs : Tup Val as} {m : Mem 64}
    {Q : Post rs} {X : XPost} (hdisj : m.inter r = ∅)
    (hwp : Func.wp (fun _ _ _ _ _ _ _ => False) fn xs m Q X) :
    Func.wp Γ fn xs (m.union r)
      (fun vs m' => (Std.ExtHashMap.sep (Q vs) (Eq r)) m')
      (fun g cs xs m' => (Std.ExtHashMap.sep (X g cs xs) (Eq r)) m') :=
  Func.wp_frame (fun _ _ _ _ _ _ _ _ h => False.elim h) hwf hdisj hwp

/-- Separation-logic frame rule for `Func.wp` with an arbitrary heap predicate `R`. -/
theorem Func.wp_frame_sep {R : Mem 64 → Prop} {Γ₁ Γ₂ : Env} {as rs : List Ty}
    (hΓ : ∀ f as' bs' args m₁ P E r, m₁.inter r = ∅ → R r →
      Γ₁ f as' bs' args m₁ P E →
      Γ₂ f as' bs' args (m₁.union r)
        (fun vs m' => (Std.ExtHashMap.sep (P vs) (Eq r)) m')
        (fun g cs xs m' => (Std.ExtHashMap.sep (E g cs xs) (Eq r)) m'))
    {fn : Func as rs} (hwf : fn.Wf) {xs : Tup Val as} {m M : Mem 64}
    {Q : Post rs} {X : XPost}
    (hM : (Std.ExtHashMap.sep (Eq m) R) M)
    (hwp : Func.wp Γ₁ fn xs m Q X) :
    Func.wp Γ₂ fn xs M
      (fun vs m' => (Std.ExtHashMap.sep (Q vs) R) m')
      (fun g cs xs m' => (Std.ExtHashMap.sep (X g cs xs) R) m') := by
  rw [sep_iff] at hM
  rcases hM with ⟨_, r, rfl, hdisj, rfl, hR⟩
  exact wp_mono
    (fun vs _ h => sep_mono_r (fun _ heq => heq ▸ hR) h)
    (fun g cs ys _ h => sep_mono_r (fun _ heq => heq ▸ hR) h)
    (fn Val Cont xs) (m.union r)
    (Func.wp_frame (fun f as' bs' args m₁ P E hd hc => hΓ f as' bs' args m₁ P E r hd hR hc)
      hwf hdisj hwp)

end WpFrame

end LeanQbe.T
