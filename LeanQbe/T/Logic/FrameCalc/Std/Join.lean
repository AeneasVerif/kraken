module

public import LeanQbe.T.Logic.Rules

/-!
# FrameCalc Standard Join Combinators (`FrameCalc.Std.Join`)

Pure `wp` join combinators (`FrameCalc.Std.Join`):
* **`wp_join_group`** (re-exported via `LeanQbe.T.Logic.Rules`)
* **State-indexed single joins**: `wp_join_state`, `wp_join_state0`, `wp_join_state1`,
  `wp_join_state_pure`
* **Multi-arm, sequential, and DAG joins**: `wp_join_dag`, `wp_join_multi`, `wp_join2`,
  `wp_join3`, `wp_join4`, `wp_join_ite`, `wp_join_seq`
* **Declarative join decision trees**: `C0JoinTree`, `C0JoinTree.wp`, `wp_join_tree`
-/

set_option autoImplicit false

namespace LeanQbe.T

public section

/-! ## Tuple-free state-indexed join combinators -/

/-- State-indexed join-point combinator eliminating existential `Tup Val ts` packing/unpacking.
Parameterizes the join invariant over a logical state `α` and projection `proj : α → Tup Val ts`.
-/
theorem wp_join_state {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {bodies : Tup Cont [ts] → Blocks Val Cont rs [ts]}
    {entry : Tup Cont [ts] → Expr Val Cont rs}
    {α : Type _} (proj : α → Tup Val ts) (Inv : α → Mem 64 → Prop)
    (hbody : ∀ (J : Cont ts) (st : α) (m' : Mem 64), Inv st m' →
      wp Γ Q X (Blocks.get (bodies (J, ())) .here (proj st)) m')
    (hentry : ∀ (J : Cont ts), (∀ st m', Inv st m' → J (proj st) m') →
      wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [ts]) bodies entry) m :=
  wp_join_group (fun xs m' => ∃ st : α, proj st = xs ∧ Inv st m')
    (fun J _ m' ⟨st, hEq, hInv⟩ => hEq ▸ hbody J st m' hInv)
    (fun J hJ => hentry J fun st m' hInv => hJ (proj st) m' ⟨st, rfl, hInv⟩)

/-- Specialization of `wp_join_state` to 0-ary join blocks (`ts = []`). -/
theorem wp_join_state0 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {bodies : Tup Cont [[]] → Blocks Val Cont rs [[]]}
    {entry : Tup Cont [[]] → Expr Val Cont rs}
    {α : Type _} (Inv : α → Mem 64 → Prop)
    (hbody : ∀ (J : Cont []) (st : α) (m' : Mem 64), Inv st m' →
      wp Γ Q X (Blocks.get (bodies (J, ())) .here ()) m')
    (hentry : ∀ (J : Cont []), (∀ st m', Inv st m' → J () m') →
      wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [[]]) bodies entry) m :=
  wp_join_state (fun _ : α => ()) Inv hbody hentry

/-- Specialization of `wp_join_state` to 1-argument join blocks (`ts = [t]`). -/
theorem wp_join_state1 {Γ : Env} {rs : List Ty} {t : Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {bodies : Tup Cont [[t]] → Blocks Val Cont rs [[t]]}
    {entry : Tup Cont [[t]] → Expr Val Cont rs}
    {α : Type _} (proj : α → Val t) (Inv : α → Mem 64 → Prop)
    (hbody : ∀ (J : Cont [t]) (st : α) (m' : Mem 64), Inv st m' →
      wp Γ Q X (Blocks.get (bodies (J, ())) .here (proj st, ())) m')
    (hentry : ∀ (J : Cont [t]), (∀ st m', Inv st m' → J (proj st, ()) m') →
      wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [[t]]) bodies entry) m :=
  wp_join_state (fun st => (proj st, ())) Inv hbody hentry

/-- Specialization of `wp_join_state` for read-only / pure joins where memory `m` is unchanged. -/
theorem wp_join_state_pure {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {bodies : Tup Cont [ts] → Blocks Val Cont rs [ts]}
    {entry : Tup Cont [ts] → Expr Val Cont rs}
    {α : Type _} (proj : α → Tup Val ts) (Inv : α → Prop)
    (hbody : ∀ (J : Cont ts) (st : α), Inv st →
      wp Γ Q X (Blocks.get (bodies (J, ())) .here (proj st)) m)
    (hentry : ∀ (J : Cont ts), (∀ st, Inv st → J (proj st) m) →
      wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [ts]) bodies entry) m :=
  wp_join_state proj (fun st m' => Inv st ∧ m' = m)
    (fun J st _ ⟨hInv, hmEq⟩ => hmEq ▸ hbody J st hInv)
    (fun J hJ => hentry J fun st hInv => hJ st m ⟨hInv, rfl⟩)

/-! ## Multi-arm & DAG join combinators -/

/-- General DAG join combinator over arbitrary block list `sig : List (List Ty)` with acyclic
block rank `rank`. Earlier/lower-ranked blocks become available as continuations in higher-ranked
blocks without manually nesting `wp_join_group`. -/
theorem wp_join_dag {Γ : Env} {rs : List Ty} {sig : List (List Ty)} {Q : Post rs} {X : XPost}
    {m : Mem 64} {bodies : Tup Cont sig → Blocks Val Cont rs sig}
    {entry : Tup Cont sig → Expr Val Cont rs}
    (Specs : Tup Cont sig) (rank : ∀ {ts}, Member ts sig → Nat)
    (hblocks : ∀ (Js : Tup Cont sig) {ts} (i : Member ts sig),
      (∀ {ts'} (j : Member ts' sig), rank j < rank i →
        ∀ xs' ml', Specs.get j xs' ml' → Js.get j xs' ml') →
      ∀ xs ml, Specs.get i xs ml →
        wp Γ Q X (Blocks.get (bodies Js) i xs) ml)
    (hentry : ∀ (Js : Tup Cont sig),
      (∀ {ts} (i : Member ts sig) xs ml, Specs.get i xs ml → Js.get i xs ml) →
      wp Γ Q X (entry Js) m) :
    wp Γ Q X (.group (sig := sig) bodies entry) m := by
  simp only [wp]
  intro Js hc
  rw [closed_iff] at hc
  refine hentry Js ?_
  suffices hrec : ∀ r {ts} (i : Member ts sig), rank i = r →
      ∀ xs ml, Specs.get i xs ml → Js.get i xs ml from
    fun {ts} i xs ml hs => hrec (rank i) i rfl xs ml hs
  intro r
  induction r using Nat.strongRecOn with
  | _ r ih =>
    intro ts i hri xs ml hs
    refine hc i xs ml (hblocks Js i ?_ xs ml hs)
    intro ts' j hlt xs' ml' hs'
    exact ih (rank j) (hri ▸ hlt) j rfl xs' ml' hs'

/-- Independent multi-block join rule (all blocks in `sig` mutually independent, e.g. join arms
returning or exiting independently). -/
theorem wp_join_multi {Γ : Env} {rs : List Ty} {sig : List (List Ty)} {Q : Post rs} {X : XPost}
    {m : Mem 64} {bodies : Tup Cont sig → Blocks Val Cont rs sig}
    {entry : Tup Cont sig → Expr Val Cont rs}
    (Specs : Tup Cont sig)
    (hblocks : ∀ (Js : Tup Cont sig) {ts} (i : Member ts sig) xs ml,
      Specs.get i xs ml → wp Γ Q X (Blocks.get (bodies Js) i xs) ml)
    (hentry : ∀ (Js : Tup Cont sig),
      (∀ {ts} (i : Member ts sig) xs ml, Specs.get i xs ml → Js.get i xs ml) →
      wp Γ Q X (entry Js) m) :
    wp Γ Q X (.group (sig := sig) bodies entry) m :=
  wp_join_dag Specs (fun _ => 0)
    (fun Js {_} i _ xs ml hs => hblocks Js i xs ml hs) hentry

/-- Specialized 2-block join rule (`sig := [ts₁, ts₂]`), eliminating `Member` unpacking. -/
theorem wp_join2 {Γ : Env} {rs ts₁ ts₂ : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {bodies : Tup Cont [ts₁, ts₂] → Blocks Val Cont rs [ts₁, ts₂]}
    {entry : Tup Cont [ts₁, ts₂] → Expr Val Cont rs}
    (P₁ : Cont ts₁) (P₂ : Cont ts₂)
    (hb₁ : ∀ (J₁ : Cont ts₁) (J₂ : Cont ts₂) xs ml, P₁ xs ml →
      wp Γ Q X (Blocks.get (bodies (J₁, J₂, ())) .here xs) ml)
    (hb₂ : ∀ (J₁ : Cont ts₁) (J₂ : Cont ts₂) xs ml, P₂ xs ml →
      wp Γ Q X (Blocks.get (bodies (J₁, J₂, ())) (.there .here) xs) ml)
    (hentry : ∀ (J₁ : Cont ts₁) (J₂ : Cont ts₂),
      (∀ xs ml, P₁ xs ml → J₁ xs ml) → (∀ xs ml, P₂ xs ml → J₂ xs ml) →
      wp Γ Q X (entry (J₁, J₂, ())) m) :
    wp Γ Q X (.group (sig := [ts₁, ts₂]) bodies entry) m := by
  refine wp_join_multi (P₁, P₂, ()) ?_ ?_
  · rintro ⟨J₁, J₂, ⟨⟩⟩ ts i xs ml hs
    cases i with
    | here => exact hb₁ J₁ J₂ xs ml hs
    | there i =>
      cases i with
      | here => exact hb₂ J₁ J₂ xs ml hs
      | there i => cases i
  · rintro ⟨J₁, J₂, ⟨⟩⟩ hJs
    exact hentry J₁ J₂ (hJs .here) (hJs (.there .here))

/-- Specialized 3-block join rule (`sig := [ts₁, ts₂, ts₃]`), eliminating `Member` unpacking. -/
theorem wp_join3 {Γ : Env} {rs ts₁ ts₂ ts₃ : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {bodies : Tup Cont [ts₁, ts₂, ts₃] → Blocks Val Cont rs [ts₁, ts₂, ts₃]}
    {entry : Tup Cont [ts₁, ts₂, ts₃] → Expr Val Cont rs}
    (P₁ : Cont ts₁) (P₂ : Cont ts₂) (P₃ : Cont ts₃)
    (hb₁ : ∀ (J₁ : Cont ts₁) (J₂ : Cont ts₂) (J₃ : Cont ts₃) xs ml, P₁ xs ml →
      wp Γ Q X (Blocks.get (bodies (J₁, J₂, J₃, ())) .here xs) ml)
    (hb₂ : ∀ (J₁ : Cont ts₁) (J₂ : Cont ts₂) (J₃ : Cont ts₃) xs ml, P₂ xs ml →
      wp Γ Q X (Blocks.get (bodies (J₁, J₂, J₃, ())) (.there .here) xs) ml)
    (hb₃ : ∀ (J₁ : Cont ts₁) (J₂ : Cont ts₂) (J₃ : Cont ts₃) xs ml, P₃ xs ml →
      wp Γ Q X (Blocks.get (bodies (J₁, J₂, J₃, ())) (.there (.there .here)) xs) ml)
    (hentry : ∀ (J₁ : Cont ts₁) (J₂ : Cont ts₂) (J₃ : Cont ts₃),
      (∀ xs ml, P₁ xs ml → J₁ xs ml) → (∀ xs ml, P₂ xs ml → J₂ xs ml) →
      (∀ xs ml, P₃ xs ml → J₃ xs ml) →
      wp Γ Q X (entry (J₁, J₂, J₃, ())) m) :
    wp Γ Q X (.group (sig := [ts₁, ts₂, ts₃]) bodies entry) m := by
  refine wp_join_multi (P₁, P₂, P₃, ()) ?_ ?_
  · rintro ⟨J₁, J₂, J₃, ⟨⟩⟩ ts i xs ml hs
    cases i with
    | here => exact hb₁ J₁ J₂ J₃ xs ml hs
    | there i =>
      cases i with
      | here => exact hb₂ J₁ J₂ J₃ xs ml hs
      | there i =>
        cases i with
        | here => exact hb₃ J₁ J₂ J₃ xs ml hs
        | there i => cases i
  · rintro ⟨J₁, J₂, J₃, ⟨⟩⟩ hJs
    exact hentry J₁ J₂ J₃ (hJs .here) (hJs (.there .here)) (hJs (.there (.there .here)))

/-- Specialized 4-block join rule (`sig := [ts₁, ts₂, ts₃, ts₄]`). -/
theorem wp_join4 {Γ : Env} {rs ts₁ ts₂ ts₃ ts₄ : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {bodies : Tup Cont [ts₁, ts₂, ts₃, ts₄] → Blocks Val Cont rs [ts₁, ts₂, ts₃, ts₄]}
    {entry : Tup Cont [ts₁, ts₂, ts₃, ts₄] → Expr Val Cont rs}
    (P₁ : Cont ts₁) (P₂ : Cont ts₂) (P₃ : Cont ts₃) (P₄ : Cont ts₄)
    (hb₁ : ∀ J₁ J₂ J₃ J₄ xs ml, P₁ xs ml →
      wp Γ Q X (Blocks.get (bodies (J₁, J₂, J₃, J₄, ())) .here xs) ml)
    (hb₂ : ∀ J₁ J₂ J₃ J₄ xs ml, P₂ xs ml →
      wp Γ Q X (Blocks.get (bodies (J₁, J₂, J₃, J₄, ())) (.there .here) xs) ml)
    (hb₃ : ∀ J₁ J₂ J₃ J₄ xs ml, P₃ xs ml →
      wp Γ Q X (Blocks.get (bodies (J₁, J₂, J₃, J₄, ())) (.there (.there .here)) xs) ml)
    (hb₄ : ∀ J₁ J₂ J₃ J₄ xs ml, P₄ xs ml →
      wp Γ Q X (Blocks.get (bodies (J₁, J₂, J₃, J₄, ()))
        (.there (.there (.there .here))) xs) ml)
    (hentry : ∀ J₁ J₂ J₃ J₄,
      (∀ xs ml, P₁ xs ml → J₁ xs ml) → (∀ xs ml, P₂ xs ml → J₂ xs ml) →
      (∀ xs ml, P₃ xs ml → J₃ xs ml) → (∀ xs ml, P₄ xs ml → J₄ xs ml) →
      wp Γ Q X (entry (J₁, J₂, J₃, J₄, ())) m) :
    wp Γ Q X (.group (sig := [ts₁, ts₂, ts₃, ts₄]) bodies entry) m := by
  refine wp_join_multi (P₁, P₂, P₃, P₄, ()) ?_ ?_
  · rintro ⟨J₁, J₂, J₃, J₄, ⟨⟩⟩ ts i xs ml hs
    cases i with
    | here => exact hb₁ J₁ J₂ J₃ J₄ xs ml hs
    | there i =>
      cases i with
      | here => exact hb₂ J₁ J₂ J₃ J₄ xs ml hs
      | there i =>
        cases i with
        | here => exact hb₃ J₁ J₂ J₃ J₄ xs ml hs
        | there i =>
          cases i with
          | here => exact hb₄ J₁ J₂ J₃ J₄ xs ml hs
          | there i => cases i
  · rintro ⟨J₁, J₂, J₃, J₄, ⟨⟩⟩ hJs
    exact hentry J₁ J₂ J₃ J₄ (hJs .here) (hJs (.there .here))
      (hJs (.there (.there .here))) (hJs (.there (.there (.there .here))))

/-- Direct if-then-else join combinator matching `Expr.group (fun Js => .jnz c ...)` without
manual `wp_join_group` + branch unfolding boilerplate. -/
theorem wp_join_ite {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {bodies : Tup Cont [ts] → Blocks Val Cont rs [ts]}
    {e₁ e₂ : Tup Cont [ts] → Expr Val Cont rs} {c : Arg Val .bool}
    (P : Tup Val ts → Mem 64 → Prop)
    (hbody : ∀ (J : Cont ts) xs ml, P xs ml →
      wp Γ Q X (Blocks.get (bodies (J, ())) .here xs) ml)
    (ht : ∀ (J : Cont ts), (∀ xs ml, P xs ml → J xs ml) →
      c.val = true → wp Γ Q X (e₁ (J, ())) m)
    (hf : ∀ (J : Cont ts), (∀ xs ml, P xs ml → J xs ml) →
      c.val = false → wp Γ Q X (e₂ (J, ())) m) :
    wp Γ Q X (.group (sig := [ts]) bodies (fun Js => .jnz c (e₁ Js) (e₂ Js))) m :=
  wp_join_group P hbody fun J hJ => ⟨fun hc => ht J hJ hc, fun hc => hf J hJ hc⟩

/-- Sequential 2-join flattening combinator: when the join body of the first `Expr.group` begins
immediately with a second `Expr.group` (two consecutive C0 `if` blocks), discharges both joins
declaratively with postconditions `P₁` and `P₂`. -/
theorem wp_join_seq {Γ : Env} {rs ts₁ ts₂ : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {b₁ : Tup Cont [ts₁] → Tup Val ts₁ → Tup Cont [ts₂] → Blocks Val Cont rs [ts₂]}
    {k₁ : Tup Cont [ts₁] → Tup Val ts₁ → Tup Cont [ts₂] → Expr Val Cont rs}
    {entry₁ : Tup Cont [ts₁] → Expr Val Cont rs}
    (P₁ : Tup Val ts₁ → Mem 64 → Prop)
    (P₂ : Tup Val ts₁ → Tup Val ts₂ → Mem 64 → Prop)
    (htail : ∀ (J₁ : Cont ts₁) (xs₁ : Tup Val ts₁) (J₂ : Cont ts₂) xs₂ m₂, P₂ xs₁ xs₂ m₂ →
      wp Γ Q X (Blocks.get (b₁ (J₁, ()) xs₁ (J₂, ())) .here xs₂) m₂)
    (hmid : ∀ (J₁ : Cont ts₁) (J₂ : Cont ts₂) xs₁ m₁,
      (∀ xs₂ m₂, P₂ xs₁ xs₂ m₂ → J₂ xs₂ m₂) → P₁ xs₁ m₁ →
      wp Γ Q X (k₁ (J₁, ()) xs₁ (J₂, ())) m₁)
    (hentry₁ : ∀ (J₁ : Cont ts₁), (∀ xs₁ m₁, P₁ xs₁ m₁ → J₁ xs₁ m₁) →
      wp Γ Q X (entry₁ (J₁, ())) m) :
    wp Γ Q X (.group (sig := [ts₁])
      (fun oJs => Blocks.cons (fun xs₁ => .group (sig := [ts₂]) (b₁ oJs xs₁) (k₁ oJs xs₁)) .nil)
      entry₁) m :=
  wp_join_group P₁
    (fun J₁ xs₁ m₁ hp₁ => by
      simp only [Blocks.get_here]
      exact wp_join_group (P₂ xs₁) (fun J₂ => htail J₁ xs₁ J₂)
        fun J₂ hJ₂ => hmid J₁ J₂ xs₁ m₁ hJ₂ hp₁)
    hentry₁

end

/-! ## Declarative `C0JoinTree` Decision-Tree Combinator -/

@[expose] public section

/-- Declarative multi-arm join tree for `Expr.group (sig := [ts])` capturing arbitrary-depth
`jnz` branches, inner `Expr.group` joins, `.jump`, `.ret`, `.exit`, and custom `leaf` steps
sharing join invariant `P : Tup Val ts → Mem 64 → Prop`. -/
inductive C0JoinTree (Γ : Env) {rs ts : List Ty} (Q : Post rs) (X : XPost)
    (P : Tup Val ts → Mem 64 → Prop) (J : Cont ts) :
    Expr Val Cont rs → Mem 64 → Prop where
  | leaf {e : Expr Val Cont rs} {ml : Mem 64}
      (h : (∀ xs m', P xs m' → J xs m') → wp Γ Q X e ml) :
      C0JoinTree Γ Q X P J e ml
  | jump {args : Tup (Arg Val) ts} {ml : Mem 64}
      (hp : P (vals args) ml) :
      C0JoinTree Γ Q X P J (.jump J args) ml
  | ret {args : Tup (Arg Val) rs} {ml : Mem 64}
      (hq : Q (vals args) ml) :
      C0JoinTree Γ Q X P J (.ret args) ml
  | exit {as : List Ty} {f : Sym} {args : Tup (Arg Val) as} {ml : Mem 64}
      (hx : X f as (vals args) ml) :
      C0JoinTree Γ Q X P J (.exit f args) ml
  | branch {c : Arg Val .bool} {e₁ e₂ : Expr Val Cont rs} {ml : Mem 64}
      (ht : c.val = true → C0JoinTree Γ Q X P J e₁ ml)
      (hf : c.val = false → C0JoinTree Γ Q X P J e₂ ml) :
      C0JoinTree Γ Q X P J (.jnz c e₁ e₂) ml
  | group {ts' : List Ty} {bodies' : Tup Cont [ts'] → Blocks Val Cont rs [ts']}
      {entry' : Tup Cont [ts'] → Expr Val Cont rs} {ml : Mem 64}
      (P' : Tup Val ts' → Mem 64 → Prop)
      (hbody' : ∀ (J' : Cont ts') xs m', P' xs m' →
        C0JoinTree Γ Q X P J (Blocks.get (bodies' (J', ())) .here xs) m')
      (hentry' : ∀ (J' : Cont ts'), (∀ xs m', P' xs m' → J' xs m') →
        C0JoinTree Γ Q X P J (entry' (J', ())) ml) :
      C0JoinTree Γ Q X P J (.group (sig := [ts']) bodies' entry') ml

end

public section

theorem C0JoinTree.wp {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost}
    {P : Tup Val ts → Mem 64 → Prop} {J : Cont ts} {e : Expr Val Cont rs} {m : Mem 64}
    (hJ : ∀ xs m', P xs m' → J xs m') (htree : C0JoinTree Γ Q X P J e m) :
    LeanQbe.T.wp Γ Q X e m := by
  induction htree with
  | leaf h => exact h hJ
  | jump hp => exact hJ _ _ hp
  | ret hq => exact hq
  | exit hx => exact hx
  | branch _ _ iht ihf => exact ⟨fun hc => iht hc, fun hc => ihf hc⟩
  | group P' _ _ ihbody ihentry =>
    exact wp_join_group P' ihbody ihentry

/-- Flatten arbitrary multi-arm / nested `Expr.group` joins into a declarative `C0JoinTree`. -/
theorem wp_join_tree {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {bodies : Tup Cont [ts] → Blocks Val Cont rs [ts]}
    {entry : Tup Cont [ts] → Expr Val Cont rs}
    (P : Tup Val ts → Mem 64 → Prop)
    (hbody : ∀ (J : Cont ts) xs ml, P xs ml →
      wp Γ Q X (Blocks.get (bodies (J, ())) .here xs) ml)
    (hentry : ∀ (J : Cont ts), C0JoinTree Γ Q X P J (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [ts]) bodies entry) m :=
  wp_join_group P hbody fun J hJ => C0JoinTree.wp hJ (hentry J)

end

end LeanQbe.T
