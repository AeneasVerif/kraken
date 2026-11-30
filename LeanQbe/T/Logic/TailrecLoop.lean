module

public import LeanQbe.T.Logic.Rules
public import LeanQbe.T.WPLemmas
public import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import Lean.Elab.Tactic
meta import Lean.Elab.Tactic.Grind.Basic

/-!
# Tail-Recursive Loop Proof Rules (`TailrecLoop`) & FrameCalc `floop_tailrec` / `floop`

Relational tail-recursive loop proof rules for `LeanQbe.T.wp` (and `Func.wp`), inspired by
Aeneas/Kraken's `tailrec_loop` (commit `77a5a3d3`) and Bedrock2's `Loops.v`, together with
in-session FrameCalc `sym =>` tactics (`floop_tailrec` and `floop`).

## Core Idea

Instead of threading initial ghost variables through a global invariant to connect loop entry to
loop exit, each iteration `g` carries a **relational exit postcondition** `onExit g xs` (and,
for `break`-loops, a relational join-block continuation `onBreak g xs`):

* On loop exit (normal exit, `break`, or early `return`), the body proves `onExit g xs` (or
  `onBreak g xs`) locally for the *current* iteration.
* On a recursive back-edge to `(ys, m'')`, the body supplies a smaller ghost/measure `g'` together
  with a purely local 1-step postcondition update
  `upd : ∀ res mf, onExit g' ys res mf → onExit g xs res mf`.
* At loop entry, a single entailment `∀ res mf, onExit g₀ xs₀ res mf → Q res mf` bridges the
  initial iteration's exit postcondition to the caller's postcondition `Q`.

For heap-mutating loops (like `memcpy`), each iteration splits one element off the remaining
slice, absorbs the already-processed cell into the next iteration's frame `F'`, and `upd` simply
re-conses the processed cell back onto the copied tail—eliminating `List.take`/`drop`/`set`
prefix/suffix invariants.

## Rule Family (All Generic Over Arbitrary `ts : List Ty` — Zero Arity Explosion)

### Single-Group Loops (`.group (sig := [ts]) bodies entry`)
* `wp_loop_tailrec_cont` — Master rule supporting an external join continuation `K : Cont jts`,
  relational `onBreak`, `onRet`, `onExitX`, arbitrary `Ghost : Sort u`, and arbitrary well-founded
  measure `(α, lt, Hwf)`.
* `wp_loop_tailrec_wf` — Master single-group tailrec rule with `onLoop`, `onExit`, `onExitX`,
  and arbitrary well-founded `(measure, lt, Hwf)`.
* `wp_loop_tailrec` — Direct Kraken `77a5a3d3` analogue: well-founded `(lt : Ghost → Ghost → Prop)`
  with `onLoop : Ghost → Tup Val ts → Mem 64 → Prop` and `onExit : Ghost → Tup Val ts → Post rs`.
* `wp_loop_tailrec_ghost` — Pure-ghost exit variant (`onExit : Ghost → Post rs`, not depending on
  loop variables `xs`).
* `wp_loop_tailrec_x` — Variant of `wp_loop_tailrec` with relational abnormal exit `onExitX`.
* `wp_loop_tailrec_nat` / `wp_loop_tailrec_lex` — Built-in `Nat` and `Prod.Lex` (`Nat × Nat`)
  measure specializations.
* `wp_while_tailrec_wf` / `wp_while_tailrec_nat` / `wp_while_tailrec_lex` — Ghost-free
  specializations (`onLoop : Tup Val ts → Mem 64 → Prop`, `onExit : Tup Val ts → Post rs`).
* `wp_loop_ghost_wf` / `wp_loop_ghost` — Ghost-indexed invariant rule (fixed `Q`/`X`, subsuming
  the arity-specialized state-indexed loop rules).

### Break Loops (`.group (sig := [brkTs]) outerBodies (fun oJs => .group (sig := [lpTs]) …)`)
* `wp_loop_break_tailrec_wf` — General nested break-loop rule with relational `onBreak` (for
  jumping to the post-loop join block `@brk`), relational early-return `onRet`, and relational
  abnormal exit `onExitX`.
* `wp_loop_break_tailrec_nat` — `Nat`-measure break-loop with relational `onBreak`, fixed `Q`/`X`.
* `wp_loop_break_tailrec_ret_nat` — `Nat`-measure break-loop with both relational `onBreak` AND
  relational early-return `onRet` (fixed `X`).
* `wp_while_break_tailrec_nat` / `wp_while_break_tailrec_ret_nat` — Ghost-free break-loop rules.

## FrameCalc Integration (`floop_tailrec` / `floop`)

Both tactics work in `sym =>` (`grind`) mode—preserving the ambient E-graph, naming all loop
parameters, ghost variables, and invariant hypotheses, reducing `Blocks.get_here` + tuple
projections definitionally, and internalizing new hypotheses—as well as in ordinary `by` mode.

```lean
floop_tailrec (x₁ : T₁) … (xₙ : Tₙ)
  [at mL]
  [ghost (g₁ : U₁) …]
  [inv (h₁ : P₁) …]
  [mem H]
  [exit Q_exit]
  [break B_exit after BrkPost]
  decreasing μ [wf lt Hwf]
```
-/

set_option autoImplicit false

namespace LeanQbe.T

public section

/-! ## 1. Master Tail-Recursive Loop Rules -/

/-- Master single-group tail-recursive loop rule over an arbitrary loop-carried signature
`ts : List Ty`, arbitrary ghost state `Ghost : Sort u`, arbitrary well-founded measure
`(measure, lt, Hwf)`, relational return postcondition `onRet`, relational abnormal-exit
postcondition `onExitX`, and relational break/join postcondition `onBreak` into an external
continuation `K : Cont jts`.

Continuation hypotheses in `hentry` and `hbody` conclude `J xs m'` with free tuple variable `xs`
and existential witness packing, so FrameCalc's `applyJoinHyp?` fires automatically at `.jump J`.
-/
theorem wp_loop_tailrec_cont
    {Γ : Env} {rs ts jts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {bodies : Tup Cont [ts] → Blocks Val Cont rs [ts]}
    {entry : Tup Cont [ts] → Expr Val Cont rs}
    (K : Cont jts)
    {Ghost : Sort _} {α : Sort _}
    (onLoop : Ghost → Tup Val ts → Mem 64 → Prop)
    (onBreak : Ghost → Tup Val ts → Cont jts)
    (onRet : Ghost → Tup Val ts → Post rs)
    (onExitX : Ghost → Tup Val ts → XPost)
    (measure : Ghost → Tup Val ts → Mem 64 → α)
    (lt : α → α → Prop)
    (Hwf : WellFounded lt)
    (hentry : ∀ (J : Cont ts),
      (∀ (xs : Tup Val ts) (m' : Mem 64),
        (∃ g : Ghost, onLoop g xs m' ∧
          (∀ r mb, onBreak g xs r mb → K r mb) ∧
          (∀ res mf, onRet g xs res mf → Q res mf) ∧
          (∀ f cs vs mf, onExitX g xs f cs vs mf → X f cs vs mf)) →
        J xs m') →
      wp Γ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont ts) (g : Ghost) (xs : Tup Val ts) (m' : Mem 64),
      onLoop g xs m' →
      (∀ r mb, onBreak g xs r mb → K r mb) →
      (∀ (ys : Tup Val ts) (m'' : Mem 64),
        (∃ g' : Ghost,
          onLoop g' ys m'' ∧
          lt (measure g' ys m'') (measure g xs m') ∧
          (∀ r mb, onBreak g' ys r mb → onBreak g xs r mb) ∧
          (∀ res mf, onRet g' ys res mf → onRet g xs res mf) ∧
          (∀ f cs vs mf, onExitX g' ys f cs vs mf → onExitX g xs f cs vs mf)) →
        J ys m'') →
      wp Γ (onRet g xs) (onExitX g xs) (Blocks.get (bodies (J, ())) .here xs) m') :
    wp Γ Q X (.group (sig := [ts]) bodies entry) m := by
  simp only [wp]
  intro Js hc
  rcases Js with ⟨J, ⟨⟩⟩
  cases hcons : bodies (J, ()) with
  | cons b bs =>
    have hc' : ∀ xs ml, wp Γ Q X (b xs) ml → J xs ml := by
      rw [hcons] at hc
      exact hc.1
    refine hentry J ?_
    suffices hrec : ∀ (a : α) (g : Ghost) (xs : Tup Val ts) (m' : Mem 64),
        measure g xs m' = a →
        onLoop g xs m' →
        (∀ r mb, onBreak g xs r mb → K r mb) →
        (∀ res mf, onRet g xs res mf → Q res mf) →
        (∀ f cs vs mf, onExitX g xs f cs vs mf → X f cs vs mf) →
        J xs m' by
      rintro xs m' ⟨g, hon, hK, hRet, hX⟩
      exact hrec (measure g xs m') g xs m' rfl hon hK hRet hX
    intro a
    induction a using Hwf.induction with
    | h a ih =>
      intro g xs m' hmeas hon hK hRet hX
      refine hc' xs m' ?_
      refine wp_mono hRet hX (b xs) m' ?_
      have hb := hbody J g xs m' hon hK ?_
      · simpa [hcons] using hb
      · rintro ys m'' ⟨g', hon', hlt, hupdK, hupdRet, hupdX⟩
        exact ih (measure g' ys m'') (hmeas ▸ hlt) g' ys m'' rfl hon'
          (fun r mb h => hK r mb (hupdK r mb h))
          (fun res mf h => hRet res mf (hupdRet res mf h))
          (fun f cs vs mf h => hX f cs vs mf (hupdX f cs vs mf h))

/-- General single-group tail-recursive loop rule with relational `onExit` (`Post rs`),
relational `onExitX` (`XPost`), arbitrary ghost `Ghost : Sort _`, and arbitrary well-founded
measure `(measure, lt, Hwf)`. -/
theorem wp_loop_tailrec_wf
    {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {bodies : Tup Cont [ts] → Blocks Val Cont rs [ts]}
    {entry : Tup Cont [ts] → Expr Val Cont rs}
    {Ghost : Sort _} {α : Sort _}
    (onLoop : Ghost → Tup Val ts → Mem 64 → Prop)
    (onExit : Ghost → Tup Val ts → Post rs)
    (onExitX : Ghost → Tup Val ts → XPost)
    (measure : Ghost → Tup Val ts → Mem 64 → α)
    (lt : α → α → Prop)
    (Hwf : WellFounded lt)
    (hentry : ∀ (J : Cont ts),
      (∀ (xs : Tup Val ts) (m' : Mem 64),
        (∃ g : Ghost, onLoop g xs m' ∧
          (∀ res mf, onExit g xs res mf → Q res mf) ∧
          (∀ f cs vs mf, onExitX g xs f cs vs mf → X f cs vs mf)) →
        J xs m') →
      wp Γ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont ts) (g : Ghost) (xs : Tup Val ts) (m' : Mem 64),
      onLoop g xs m' →
      (∀ (ys : Tup Val ts) (m'' : Mem 64),
        (∃ g' : Ghost,
          onLoop g' ys m'' ∧
          lt (measure g' ys m'') (measure g xs m') ∧
          (∀ res mf, onExit g' ys res mf → onExit g xs res mf) ∧
          (∀ f cs vs mf, onExitX g' ys f cs vs mf → onExitX g xs f cs vs mf)) →
        J ys m'') →
      wp Γ (onExit g xs) (onExitX g xs) (Blocks.get (bodies (J, ())) .here xs) m') :
    wp Γ Q X (.group (sig := [ts]) bodies entry) m :=
  wp_loop_tailrec_cont (jts := []) (fun _ _ => True)
    onLoop (fun _ _ _ _ => True) onExit onExitX measure lt Hwf
    (fun J hJ => hentry J fun xs m' ⟨g, hon, hRet, hX⟩ =>
      hJ xs m' ⟨g, hon, fun _ _ _ => trivial, hRet, hX⟩)
    (fun J g xs m' hon _ hL => hbody J g xs m' hon fun ys m'' ⟨g', hon', hlt, hupdRet, hupdX⟩ =>
      hL ys m'' ⟨g', hon', hlt, fun _ _ _ => trivial, hupdRet, hupdX⟩)

/-- Direct Kraken `77a5a3d3` / Bedrock2 `Loops.v` tail-recursive loop rule for `LeanQbe.T.wp`:
well-founded `(lt : Ghost → Ghost → Prop)` with relational exit postcondition
`onExit : Ghost → Tup Val ts → Post rs` and fixed abnormal-exit postcondition `X`. -/
theorem wp_loop_tailrec
    {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {bodies : Tup Cont [ts] → Blocks Val Cont rs [ts]}
    {entry : Tup Cont [ts] → Expr Val Cont rs}
    {Ghost : Sort _}
    (onLoop : Ghost → Tup Val ts → Mem 64 → Prop)
    (onExit : Ghost → Tup Val ts → Post rs)
    (lt : Ghost → Ghost → Prop)
    (Hwf : WellFounded lt)
    (hentry : ∀ (J : Cont ts),
      (∀ (xs : Tup Val ts) (m' : Mem 64),
        (∃ g : Ghost, onLoop g xs m' ∧ (∀ res mf, onExit g xs res mf → Q res mf)) →
        J xs m') →
      wp Γ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont ts) (g : Ghost) (xs : Tup Val ts) (m' : Mem 64),
      onLoop g xs m' →
      (∀ (ys : Tup Val ts) (m'' : Mem 64),
        (∃ g' : Ghost,
          onLoop g' ys m'' ∧
          lt g' g ∧
          (∀ res mf, onExit g' ys res mf → onExit g xs res mf)) →
        J ys m'') →
      wp Γ (onExit g xs) X (Blocks.get (bodies (J, ())) .here xs) m') :
    wp Γ Q X (.group (sig := [ts]) bodies entry) m :=
  wp_loop_tailrec_wf onLoop onExit (fun _ _ => X) (fun g _ _ => g) lt Hwf
    (fun J hJ => hentry J fun xs m' ⟨g, hon, hRet⟩ =>
      hJ xs m' ⟨g, hon, hRet, fun _ _ _ _ h => h⟩)
    (fun J g xs m' hon hL => hbody J g xs m' hon fun ys m'' ⟨g', hon', hlt, hupd⟩ =>
      hL ys m'' ⟨g', hon', hlt, hupd, fun _ _ _ _ h => h⟩)

/-- Pure-ghost exit specialization of `wp_loop_tailrec` where `onExit : Ghost → Post rs` depends
only on the ghost state (matching Kraken's exact `onExit : Ghost → Post` signature). -/
theorem wp_loop_tailrec_ghost
    {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {bodies : Tup Cont [ts] → Blocks Val Cont rs [ts]}
    {entry : Tup Cont [ts] → Expr Val Cont rs}
    {Ghost : Sort _}
    (onLoop : Ghost → Tup Val ts → Mem 64 → Prop)
    (onExit : Ghost → Post rs)
    (lt : Ghost → Ghost → Prop)
    (Hwf : WellFounded lt)
    (hentry : ∀ (J : Cont ts),
      (∀ (xs : Tup Val ts) (m' : Mem 64),
        (∃ g : Ghost, onLoop g xs m' ∧ (∀ res mf, onExit g res mf → Q res mf)) →
        J xs m') →
      wp Γ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont ts) (g : Ghost) (xs : Tup Val ts) (m' : Mem 64),
      onLoop g xs m' →
      (∀ (ys : Tup Val ts) (m'' : Mem 64),
        (∃ g' : Ghost,
          onLoop g' ys m'' ∧
          lt g' g ∧
          (∀ res mf, onExit g' res mf → onExit g res mf)) →
        J ys m'') →
      wp Γ (onExit g) X (Blocks.get (bodies (J, ())) .here xs) m') :
    wp Γ Q X (.group (sig := [ts]) bodies entry) m :=
  wp_loop_tailrec onLoop (fun g _ => onExit g) lt Hwf hentry hbody

/-- Variant of `wp_loop_tailrec` with both relational return postcondition `onExit` and relational
abnormal-exit postcondition `onExitX`. -/
theorem wp_loop_tailrec_x
    {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {bodies : Tup Cont [ts] → Blocks Val Cont rs [ts]}
    {entry : Tup Cont [ts] → Expr Val Cont rs}
    {Ghost : Sort _}
    (onLoop : Ghost → Tup Val ts → Mem 64 → Prop)
    (onExit : Ghost → Tup Val ts → Post rs)
    (onExitX : Ghost → Tup Val ts → XPost)
    (lt : Ghost → Ghost → Prop)
    (Hwf : WellFounded lt)
    (hentry : ∀ (J : Cont ts),
      (∀ (xs : Tup Val ts) (m' : Mem 64),
        (∃ g : Ghost, onLoop g xs m' ∧
          (∀ res mf, onExit g xs res mf → Q res mf) ∧
          (∀ f cs vs mf, onExitX g xs f cs vs mf → X f cs vs mf)) →
        J xs m') →
      wp Γ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont ts) (g : Ghost) (xs : Tup Val ts) (m' : Mem 64),
      onLoop g xs m' →
      (∀ (ys : Tup Val ts) (m'' : Mem 64),
        (∃ g' : Ghost,
          onLoop g' ys m'' ∧
          lt g' g ∧
          (∀ res mf, onExit g' ys res mf → onExit g xs res mf) ∧
          (∀ f cs vs mf, onExitX g' ys f cs vs mf → onExitX g xs f cs vs mf)) →
        J ys m'') →
      wp Γ (onExit g xs) (onExitX g xs) (Blocks.get (bodies (J, ())) .here xs) m') :
    wp Γ Q X (.group (sig := [ts]) bodies entry) m :=
  wp_loop_tailrec_wf onLoop onExit onExitX (fun g _ _ => g) lt Hwf hentry hbody

/-! ## 2. Measure Specializations (`Nat`, `Prod.Lex`, Ghost-Free `while`, Fixed-Post `ghost`) -/

/-- `Nat`-measure tail-recursive loop rule with ghost state `Ghost : Sort _`. -/
theorem wp_loop_tailrec_nat
    {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {bodies : Tup Cont [ts] → Blocks Val Cont rs [ts]}
    {entry : Tup Cont [ts] → Expr Val Cont rs}
    {Ghost : Sort _}
    (onLoop : Ghost → Tup Val ts → Mem 64 → Prop)
    (onExit : Ghost → Tup Val ts → Post rs)
    (μ : Ghost → Tup Val ts → Mem 64 → Nat)
    (hentry : ∀ (J : Cont ts),
      (∀ (xs : Tup Val ts) (m' : Mem 64),
        (∃ g : Ghost, onLoop g xs m' ∧ (∀ res mf, onExit g xs res mf → Q res mf)) →
        J xs m') →
      wp Γ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont ts) (g : Ghost) (xs : Tup Val ts) (m' : Mem 64),
      onLoop g xs m' →
      (∀ (ys : Tup Val ts) (m'' : Mem 64),
        (∃ g' : Ghost,
          onLoop g' ys m'' ∧
          μ g' ys m'' < μ g xs m' ∧
          (∀ res mf, onExit g' ys res mf → onExit g xs res mf)) →
        J ys m'') →
      wp Γ (onExit g xs) X (Blocks.get (bodies (J, ())) .here xs) m') :
    wp Γ Q X (.group (sig := [ts]) bodies entry) m :=
  wp_loop_tailrec_wf onLoop onExit (fun _ _ => X) μ (· < ·) Nat.lt_wfRel.wf
    (fun J hJ => hentry J fun xs m' ⟨g, hon, hRet⟩ =>
      hJ xs m' ⟨g, hon, hRet, fun _ _ _ _ h => h⟩)
    (fun J g xs m' hon hL => hbody J g xs m' hon fun ys m'' ⟨g', hon', hlt, hupd⟩ =>
      hL ys m'' ⟨g', hon', hlt, hupd, fun _ _ _ _ h => h⟩)

/-- Lexicographic `Nat × Nat` tail-recursive loop rule using `Prod.Lex (· < ·) (· < ·)`. -/
theorem wp_loop_tailrec_lex
    {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {bodies : Tup Cont [ts] → Blocks Val Cont rs [ts]}
    {entry : Tup Cont [ts] → Expr Val Cont rs}
    {Ghost : Sort _}
    (onLoop : Ghost → Tup Val ts → Mem 64 → Prop)
    (onExit : Ghost → Tup Val ts → Post rs)
    (μ : Ghost → Tup Val ts → Mem 64 → Nat × Nat)
    (hentry : ∀ (J : Cont ts),
      (∀ (xs : Tup Val ts) (m' : Mem 64),
        (∃ g : Ghost, onLoop g xs m' ∧ (∀ res mf, onExit g xs res mf → Q res mf)) →
        J xs m') →
      wp Γ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont ts) (g : Ghost) (xs : Tup Val ts) (m' : Mem 64),
      onLoop g xs m' →
      (∀ (ys : Tup Val ts) (m'' : Mem 64),
        (∃ g' : Ghost,
          onLoop g' ys m'' ∧
          Prod.Lex (· < ·) (· < ·) (μ g' ys m'') (μ g xs m') ∧
          (∀ res mf, onExit g' ys res mf → onExit g xs res mf)) →
        J ys m'') →
      wp Γ (onExit g xs) X (Blocks.get (bodies (J, ())) .here xs) m') :
    wp Γ Q X (.group (sig := [ts]) bodies entry) m :=
  wp_loop_tailrec_wf onLoop onExit (fun _ _ => X) μ
    (Prod.Lex (· < ·) (· < ·)) (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf
    (fun J hJ => hentry J fun xs m' ⟨g, hon, hRet⟩ =>
      hJ xs m' ⟨g, hon, hRet, fun _ _ _ _ h => h⟩)
    (fun J g xs m' hon hL => hbody J g xs m' hon fun ys m'' ⟨g', hon', hlt, hupd⟩ =>
      hL ys m'' ⟨g', hon', hlt, hupd, fun _ _ _ _ h => h⟩)

/-- Ghost-free general well-founded tail-recursive loop rule (`onExit : Tup Val ts → Post rs`).
Because there is no ghost existential, FrameCalc's `applyJoinHyp?` splits a back-edge `.jump J`
directly into `lt`, `onLoop`, and `upd` subgoals. -/
theorem wp_while_tailrec_wf
    {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {bodies : Tup Cont [ts] → Blocks Val Cont rs [ts]}
    {entry : Tup Cont [ts] → Expr Val Cont rs}
    {α : Sort _}
    (onLoop : Tup Val ts → Mem 64 → Prop)
    (onExit : Tup Val ts → Post rs)
    (measure : Tup Val ts → Mem 64 → α)
    (lt : α → α → Prop)
    (Hwf : WellFounded lt)
    (hentry : ∀ (J : Cont ts),
      (∀ (xs : Tup Val ts) (m' : Mem 64),
        onLoop xs m' →
        (∀ res mf, onExit xs res mf → Q res mf) →
        J xs m') →
      wp Γ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont ts) (xs : Tup Val ts) (m' : Mem 64),
      onLoop xs m' →
      (∀ (ys : Tup Val ts) (m'' : Mem 64),
        lt (measure ys m'') (measure xs m') →
        onLoop ys m'' →
        (∀ res mf, onExit ys res mf → onExit xs res mf) →
        J ys m'') →
      wp Γ (onExit xs) X (Blocks.get (bodies (J, ())) .here xs) m') :
    wp Γ Q X (.group (sig := [ts]) bodies entry) m :=
  wp_loop_tailrec_wf (Ghost := Unit)
    (fun _ => onLoop) (fun _ => onExit) (fun _ _ => X) (fun _ => measure) lt Hwf
    (fun J hJ => hentry J fun xs m' hon hRet =>
      hJ xs m' ⟨(), hon, hRet, fun _ _ _ _ h => h⟩)
    (fun J _ xs m' hon hL => hbody J xs m' hon fun ys m'' hlt hon' hupd =>
      hL ys m'' ⟨(), hon', hlt, hupd, fun _ _ _ _ h => h⟩)

/-- Ghost-free `Nat`-measure tail-recursive loop rule (`onLoop`, `onExit`, `μ : … → Nat`). -/
theorem wp_while_tailrec_nat
    {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {bodies : Tup Cont [ts] → Blocks Val Cont rs [ts]}
    {entry : Tup Cont [ts] → Expr Val Cont rs}
    (onLoop : Tup Val ts → Mem 64 → Prop)
    (onExit : Tup Val ts → Post rs)
    (μ : Tup Val ts → Mem 64 → Nat)
    (hentry : ∀ (J : Cont ts),
      (∀ (xs : Tup Val ts) (m' : Mem 64),
        onLoop xs m' →
        (∀ res mf, onExit xs res mf → Q res mf) →
        J xs m') →
      wp Γ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont ts) (xs : Tup Val ts) (m' : Mem 64),
      onLoop xs m' →
      (∀ (ys : Tup Val ts) (m'' : Mem 64),
        μ ys m'' < μ xs m' →
        onLoop ys m'' →
        (∀ res mf, onExit ys res mf → onExit xs res mf) →
        J ys m'') →
      wp Γ (onExit xs) X (Blocks.get (bodies (J, ())) .here xs) m') :
    wp Γ Q X (.group (sig := [ts]) bodies entry) m :=
  wp_while_tailrec_wf onLoop onExit μ (· < ·) Nat.lt_wfRel.wf hentry hbody

/-- Ghost-free `Prod.Lex` (`Nat × Nat`) tail-recursive loop rule. -/
theorem wp_while_tailrec_lex
    {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {bodies : Tup Cont [ts] → Blocks Val Cont rs [ts]}
    {entry : Tup Cont [ts] → Expr Val Cont rs}
    (onLoop : Tup Val ts → Mem 64 → Prop)
    (onExit : Tup Val ts → Post rs)
    (μ : Tup Val ts → Mem 64 → Nat × Nat)
    (hentry : ∀ (J : Cont ts),
      (∀ (xs : Tup Val ts) (m' : Mem 64),
        onLoop xs m' →
        (∀ res mf, onExit xs res mf → Q res mf) →
        J xs m') →
      wp Γ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont ts) (xs : Tup Val ts) (m' : Mem 64),
      onLoop xs m' →
      (∀ (ys : Tup Val ts) (m'' : Mem 64),
        Prod.Lex (· < ·) (· < ·) (μ ys m'') (μ xs m') →
        onLoop ys m'' →
        (∀ res mf, onExit ys res mf → onExit xs res mf) →
        J ys m'') →
      wp Γ (onExit xs) X (Blocks.get (bodies (J, ())) .here xs) m') :
    wp Γ Q X (.group (sig := [ts]) bodies entry) m :=
  wp_while_tailrec_wf onLoop onExit μ
    (Prod.Lex (· < ·) (· < ·)) (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf hentry hbody

/-- Ghost-indexed loop rule with fixed postconditions `Q` and `X` and general well-founded
measure `(measure, lt, Hwf)` (FrameCalc §4.4 T4). Subsumes arity-specialized state-indexed loop
rules with a single rule over `Tup Val ts` whose jump hypothesis concludes `J ys m''` with free
variable `ys`. -/
theorem wp_loop_ghost_wf
    {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {bodies : Tup Cont [ts] → Blocks Val Cont rs [ts]}
    {entry : Tup Cont [ts] → Expr Val Cont rs}
    {Ghost : Sort _} {α : Sort _}
    (Inv : Ghost → Tup Val ts → Mem 64 → Prop)
    (measure : Ghost → Tup Val ts → Mem 64 → α)
    (lt : α → α → Prop)
    (Hwf : WellFounded lt)
    (hentry : ∀ (J : Cont ts),
      (∀ (xs : Tup Val ts) (m' : Mem 64), (∃ g : Ghost, Inv g xs m') → J xs m') →
      wp Γ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont ts) (g : Ghost) (xs : Tup Val ts) (m' : Mem 64),
      Inv g xs m' →
      (∀ (ys : Tup Val ts) (m'' : Mem 64),
        (∃ g' : Ghost, Inv g' ys m'' ∧ lt (measure g' ys m'') (measure g xs m')) →
        J ys m'') →
      wp Γ Q X (Blocks.get (bodies (J, ())) .here xs) m') :
    wp Γ Q X (.group (sig := [ts]) bodies entry) m :=
  wp_loop_tailrec_wf Inv (fun _ _ => Q) (fun _ _ => X) measure lt Hwf
    (fun J hJ => hentry J fun xs m' ⟨g, hinv⟩ =>
      hJ xs m' ⟨g, hinv, fun _ _ h => h, fun _ _ _ _ h => h⟩)
    (fun J g xs m' hinv hL => hbody J g xs m' hinv fun ys m'' ⟨g', hinv', hlt⟩ =>
      hL ys m'' ⟨g', hinv', hlt, fun _ _ h => h, fun _ _ _ _ h => h⟩)

/-- `Nat`-measure ghost-indexed loop rule with fixed postconditions `Q` and `X`. -/
theorem wp_loop_ghost
    {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {bodies : Tup Cont [ts] → Blocks Val Cont rs [ts]}
    {entry : Tup Cont [ts] → Expr Val Cont rs}
    {Ghost : Sort _}
    (Inv : Ghost → Tup Val ts → Mem 64 → Prop)
    (μ : Ghost → Tup Val ts → Mem 64 → Nat)
    (hentry : ∀ (J : Cont ts),
      (∀ (xs : Tup Val ts) (m' : Mem 64), (∃ g : Ghost, Inv g xs m') → J xs m') →
      wp Γ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont ts) (g : Ghost) (xs : Tup Val ts) (m' : Mem 64),
      Inv g xs m' →
      (∀ (ys : Tup Val ts) (m'' : Mem 64),
        (∃ g' : Ghost, Inv g' ys m'' ∧ μ g' ys m'' < μ g xs m') →
        J ys m'') →
      wp Γ Q X (Blocks.get (bodies (J, ())) .here xs) m') :
    wp Γ Q X (.group (sig := [ts]) bodies entry) m :=
  wp_loop_ghost_wf Inv μ (· < ·) Nat.lt_wfRel.wf hentry hbody

/-! ## 3. Nested Break-Loop Tail-Recursive Rules (`@brk` Join Block + Early `ret` / `exit`) -/

/-- Master tail-recursive loop-with-break rule matching C0's nested `.group` lowering for loops
containing `break`:
* `BrkPost : Cont brkTs` is the contract for the post-loop join block `outerBodies`.
* `onBreak : Ghost → Tup Val lpTs → Cont brkTs` is the relational postcondition for jumping to
  `@brk` (`break` or normal loop exit).
* `onRet : Ghost → Tup Val lpTs → Post rs` is the relational postcondition for early `return`.
* `onExitX : Ghost → Tup Val lpTs → XPost` is the relational postcondition for abnormal `.exit`.

Subgoal order: `hentry`, `hbody`, `hafter` (matching execution flow). -/
theorem wp_loop_break_tailrec_wf
    {Γ : Env} {rs brkTs lpTs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {outerBodies : Tup Cont [brkTs] → Blocks Val Cont rs [brkTs]}
    {innerBodies : Tup Cont [brkTs] → Tup Cont [lpTs] → Blocks Val Cont rs [lpTs]}
    {innerEntry : Tup Cont [brkTs] → Tup Cont [lpTs] → Expr Val Cont rs}
    {Ghost : Sort _} {α : Sort _}
    (BrkPost : Cont brkTs)
    (onLoop : Ghost → Tup Val lpTs → Mem 64 → Prop)
    (onBreak : Ghost → Tup Val lpTs → Cont brkTs)
    (onRet : Ghost → Tup Val lpTs → Post rs)
    (onExitX : Ghost → Tup Val lpTs → XPost)
    (measure : Ghost → Tup Val lpTs → Mem 64 → α)
    (lt : α → α → Prop)
    (Hwf : WellFounded lt)
    (hentry : ∀ (B : Cont brkTs) (L : Cont lpTs),
      (∀ r mb, BrkPost r mb → B r mb) →
      (∀ (xs : Tup Val lpTs) (m' : Mem 64),
        (∃ g : Ghost, onLoop g xs m' ∧
          (∀ r mb, onBreak g xs r mb → BrkPost r mb) ∧
          (∀ res mf, onRet g xs res mf → Q res mf) ∧
          (∀ f cs vs mf, onExitX g xs f cs vs mf → X f cs vs mf)) →
        L xs m') →
      wp Γ Q X (innerEntry (B, ()) (L, ())) m)
    (hbody : ∀ (B : Cont brkTs) (L : Cont lpTs) (g : Ghost) (xs : Tup Val lpTs) (m' : Mem 64),
      onLoop g xs m' →
      (∀ r mb, onBreak g xs r mb → B r mb) →
      (∀ (ys : Tup Val lpTs) (m'' : Mem 64),
        (∃ g' : Ghost,
          onLoop g' ys m'' ∧
          lt (measure g' ys m'') (measure g xs m') ∧
          (∀ r mb, onBreak g' ys r mb → onBreak g xs r mb) ∧
          (∀ res mf, onRet g' ys res mf → onRet g xs res mf) ∧
          (∀ f cs vs mf, onExitX g' ys f cs vs mf → onExitX g xs f cs vs mf)) →
        L ys m'') →
      wp Γ (onRet g xs) (onExitX g xs)
        (Blocks.get (innerBodies (B, ()) (L, ())) .here xs) m')
    (hafter : ∀ (B : Cont brkTs) (r : Tup Val brkTs) (mb : Mem 64),
      BrkPost r mb →
      wp Γ Q X (Blocks.get (outerBodies (B, ())) .here r) mb) :
    wp Γ Q X (.group (sig := [brkTs]) outerBodies
      (fun oJs => .group (sig := [lpTs]) (innerBodies oJs) (innerEntry oJs))) m :=
  wp_join_group BrkPost hafter fun B hB =>
    wp_loop_tailrec_cont B onLoop onBreak onRet onExitX measure lt Hwf
      (fun L hL => hentry B L hB fun xs m' ⟨g, hon, hBrk, hRet, hX⟩ =>
        hL xs m' ⟨g, hon, fun r mb hb => hB r mb (hBrk r mb hb), hRet, hX⟩)
      (fun L g xs m' hon hBg hL => hbody B L g xs m' hon hBg hL)

/-- `Nat`-measure tail-recursive break-loop rule with relational `onBreak` and fixed `Q`/`X`
(early `return`s satisfy `Q` directly). -/
theorem wp_loop_break_tailrec_nat
    {Γ : Env} {rs brkTs lpTs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {outerBodies : Tup Cont [brkTs] → Blocks Val Cont rs [brkTs]}
    {innerBodies : Tup Cont [brkTs] → Tup Cont [lpTs] → Blocks Val Cont rs [lpTs]}
    {innerEntry : Tup Cont [brkTs] → Tup Cont [lpTs] → Expr Val Cont rs}
    {Ghost : Sort _}
    (BrkPost : Cont brkTs)
    (onLoop : Ghost → Tup Val lpTs → Mem 64 → Prop)
    (onBreak : Ghost → Tup Val lpTs → Cont brkTs)
    (μ : Ghost → Tup Val lpTs → Mem 64 → Nat)
    (hentry : ∀ (B : Cont brkTs) (L : Cont lpTs),
      (∀ r mb, BrkPost r mb → B r mb) →
      (∀ (xs : Tup Val lpTs) (m' : Mem 64),
        (∃ g : Ghost, onLoop g xs m' ∧ (∀ r mb, onBreak g xs r mb → BrkPost r mb)) →
        L xs m') →
      wp Γ Q X (innerEntry (B, ()) (L, ())) m)
    (hbody : ∀ (B : Cont brkTs) (L : Cont lpTs) (g : Ghost) (xs : Tup Val lpTs) (m' : Mem 64),
      onLoop g xs m' →
      (∀ r mb, onBreak g xs r mb → B r mb) →
      (∀ (ys : Tup Val lpTs) (m'' : Mem 64),
        (∃ g' : Ghost,
          onLoop g' ys m'' ∧
          μ g' ys m'' < μ g xs m' ∧
          (∀ r mb, onBreak g' ys r mb → onBreak g xs r mb)) →
        L ys m'') →
      wp Γ Q X (Blocks.get (innerBodies (B, ()) (L, ())) .here xs) m')
    (hafter : ∀ (B : Cont brkTs) (r : Tup Val brkTs) (mb : Mem 64),
      BrkPost r mb →
      wp Γ Q X (Blocks.get (outerBodies (B, ())) .here r) mb) :
    wp Γ Q X (.group (sig := [brkTs]) outerBodies
      (fun oJs => .group (sig := [lpTs]) (innerBodies oJs) (innerEntry oJs))) m :=
  wp_loop_break_tailrec_wf BrkPost onLoop onBreak (fun _ _ => Q) (fun _ _ => X)
    μ (· < ·) Nat.lt_wfRel.wf
    (fun B L hB hL => hentry B L hB fun xs m' ⟨g, hon, hBrk⟩ =>
      hL xs m' ⟨g, hon, hBrk, fun _ _ h => h, fun _ _ _ _ h => h⟩)
    (fun B L g xs m' hon hBg hL => hbody B L g xs m' hon hBg fun ys m'' ⟨g', hon', hlt, hupdB⟩ =>
      hL ys m'' ⟨g', hon', hlt, hupdB, fun _ _ h => h, fun _ _ _ _ h => h⟩)
    hafter

/-- `Nat`-measure tail-recursive break-loop rule with BOTH relational `onBreak` (for `break` /
loop exit into `@brk`) AND relational early-return `onRet` (for `return` inside the loop). -/
theorem wp_loop_break_tailrec_ret_nat
    {Γ : Env} {rs brkTs lpTs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {outerBodies : Tup Cont [brkTs] → Blocks Val Cont rs [brkTs]}
    {innerBodies : Tup Cont [brkTs] → Tup Cont [lpTs] → Blocks Val Cont rs [lpTs]}
    {innerEntry : Tup Cont [brkTs] → Tup Cont [lpTs] → Expr Val Cont rs}
    {Ghost : Sort _}
    (BrkPost : Cont brkTs)
    (onLoop : Ghost → Tup Val lpTs → Mem 64 → Prop)
    (onBreak : Ghost → Tup Val lpTs → Cont brkTs)
    (onRet : Ghost → Tup Val lpTs → Post rs)
    (μ : Ghost → Tup Val lpTs → Mem 64 → Nat)
    (hentry : ∀ (B : Cont brkTs) (L : Cont lpTs),
      (∀ r mb, BrkPost r mb → B r mb) →
      (∀ (xs : Tup Val lpTs) (m' : Mem 64),
        (∃ g : Ghost, onLoop g xs m' ∧
          (∀ r mb, onBreak g xs r mb → BrkPost r mb) ∧
          (∀ res mf, onRet g xs res mf → Q res mf)) →
        L xs m') →
      wp Γ Q X (innerEntry (B, ()) (L, ())) m)
    (hbody : ∀ (B : Cont brkTs) (L : Cont lpTs) (g : Ghost) (xs : Tup Val lpTs) (m' : Mem 64),
      onLoop g xs m' →
      (∀ r mb, onBreak g xs r mb → B r mb) →
      (∀ (ys : Tup Val lpTs) (m'' : Mem 64),
        (∃ g' : Ghost,
          onLoop g' ys m'' ∧
          μ g' ys m'' < μ g xs m' ∧
          (∀ r mb, onBreak g' ys r mb → onBreak g xs r mb) ∧
          (∀ res mf, onRet g' ys res mf → onRet g xs res mf)) →
        L ys m'') →
      wp Γ (onRet g xs) X (Blocks.get (innerBodies (B, ()) (L, ())) .here xs) m')
    (hafter : ∀ (B : Cont brkTs) (r : Tup Val brkTs) (mb : Mem 64),
      BrkPost r mb →
      wp Γ Q X (Blocks.get (outerBodies (B, ())) .here r) mb) :
    wp Γ Q X (.group (sig := [brkTs]) outerBodies
      (fun oJs => .group (sig := [lpTs]) (innerBodies oJs) (innerEntry oJs))) m :=
  wp_loop_break_tailrec_wf BrkPost onLoop onBreak onRet (fun _ _ => X)
    μ (· < ·) Nat.lt_wfRel.wf
    (fun B L hB hL => hentry B L hB fun xs m' ⟨g, hon, hBrk, hRet⟩ =>
      hL xs m' ⟨g, hon, hBrk, hRet, fun _ _ _ _ h => h⟩)
    (fun B L g xs m' hon hBg hL =>
      hbody B L g xs m' hon hBg fun ys m'' ⟨g', hon', hlt, hupdB, hupdR⟩ =>
        hL ys m'' ⟨g', hon', hlt, hupdB, hupdR, fun _ _ _ _ h => h⟩)
    hafter

/-- Ghost-free `Nat`-measure break-loop tail-recursive rule with relational `onBreak` and fixed
`Q`/`X`. -/
theorem wp_while_break_tailrec_nat
    {Γ : Env} {rs brkTs lpTs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {outerBodies : Tup Cont [brkTs] → Blocks Val Cont rs [brkTs]}
    {innerBodies : Tup Cont [brkTs] → Tup Cont [lpTs] → Blocks Val Cont rs [lpTs]}
    {innerEntry : Tup Cont [brkTs] → Tup Cont [lpTs] → Expr Val Cont rs}
    (BrkPost : Cont brkTs)
    (onLoop : Tup Val lpTs → Mem 64 → Prop)
    (onBreak : Tup Val lpTs → Cont brkTs)
    (μ : Tup Val lpTs → Mem 64 → Nat)
    (hentry : ∀ (B : Cont brkTs) (L : Cont lpTs),
      (∀ r mb, BrkPost r mb → B r mb) →
      (∀ (xs : Tup Val lpTs) (m' : Mem 64),
        onLoop xs m' →
        (∀ r mb, onBreak xs r mb → BrkPost r mb) →
        L xs m') →
      wp Γ Q X (innerEntry (B, ()) (L, ())) m)
    (hbody : ∀ (B : Cont brkTs) (L : Cont lpTs) (xs : Tup Val lpTs) (m' : Mem 64),
      onLoop xs m' →
      (∀ r mb, onBreak xs r mb → B r mb) →
      (∀ (ys : Tup Val lpTs) (m'' : Mem 64),
        μ ys m'' < μ xs m' →
        onLoop ys m'' →
        (∀ r mb, onBreak ys r mb → onBreak xs r mb) →
        L ys m'') →
      wp Γ Q X (Blocks.get (innerBodies (B, ()) (L, ())) .here xs) m')
    (hafter : ∀ (B : Cont brkTs) (r : Tup Val brkTs) (mb : Mem 64),
      BrkPost r mb →
      wp Γ Q X (Blocks.get (outerBodies (B, ())) .here r) mb) :
    wp Γ Q X (.group (sig := [brkTs]) outerBodies
      (fun oJs => .group (sig := [lpTs]) (innerBodies oJs) (innerEntry oJs))) m :=
  wp_loop_break_tailrec_nat (Ghost := Unit) BrkPost (fun _ => onLoop) (fun _ => onBreak)
    (fun _ => μ)
    (fun B L hB hL => hentry B L hB fun xs m' hon hBrk =>
      hL xs m' ⟨(), hon, hBrk⟩)
    (fun B L _ xs m' hon hBg hL => hbody B L xs m' hon hBg fun ys m'' hlt hon' hupdB =>
      hL ys m'' ⟨(), hon', hlt, hupdB⟩)
    hafter

/-- Ghost-free `Nat`-measure break-loop tail-recursive rule with BOTH relational `onBreak` AND
relational early-return `onRet`. -/
theorem wp_while_break_tailrec_ret_nat
    {Γ : Env} {rs brkTs lpTs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {outerBodies : Tup Cont [brkTs] → Blocks Val Cont rs [brkTs]}
    {innerBodies : Tup Cont [brkTs] → Tup Cont [lpTs] → Blocks Val Cont rs [lpTs]}
    {innerEntry : Tup Cont [brkTs] → Tup Cont [lpTs] → Expr Val Cont rs}
    (BrkPost : Cont brkTs)
    (onLoop : Tup Val lpTs → Mem 64 → Prop)
    (onBreak : Tup Val lpTs → Cont brkTs)
    (onRet : Tup Val lpTs → Post rs)
    (μ : Tup Val lpTs → Mem 64 → Nat)
    (hentry : ∀ (B : Cont brkTs) (L : Cont lpTs),
      (∀ r mb, BrkPost r mb → B r mb) →
      (∀ (xs : Tup Val lpTs) (m' : Mem 64),
        onLoop xs m' →
        (∀ r mb, onBreak xs r mb → BrkPost r mb) →
        (∀ res mf, onRet xs res mf → Q res mf) →
        L xs m') →
      wp Γ Q X (innerEntry (B, ()) (L, ())) m)
    (hbody : ∀ (B : Cont brkTs) (L : Cont lpTs) (xs : Tup Val lpTs) (m' : Mem 64),
      onLoop xs m' →
      (∀ r mb, onBreak xs r mb → B r mb) →
      (∀ (ys : Tup Val lpTs) (m'' : Mem 64),
        μ ys m'' < μ xs m' →
        onLoop ys m'' →
        (∀ r mb, onBreak ys r mb → onBreak xs r mb) →
        (∀ res mf, onRet ys res mf → onRet xs res mf) →
        L ys m'') →
      wp Γ (onRet xs) X (Blocks.get (innerBodies (B, ()) (L, ())) .here xs) m')
    (hafter : ∀ (B : Cont brkTs) (r : Tup Val brkTs) (mb : Mem 64),
      BrkPost r mb →
      wp Γ Q X (Blocks.get (outerBodies (B, ())) .here r) mb) :
    wp Γ Q X (.group (sig := [brkTs]) outerBodies
      (fun oJs => .group (sig := [lpTs]) (innerBodies oJs) (innerEntry oJs))) m :=
  wp_loop_break_tailrec_ret_nat (Ghost := Unit) BrkPost (fun _ => onLoop) (fun _ => onBreak)
    (fun _ => onRet) (fun _ => μ)
    (fun B L hB hL => hentry B L hB fun xs m' hon hBrk hRet =>
      hL xs m' ⟨(), hon, hBrk, hRet⟩)
    (fun B L _ xs m' hon hBg hL => hbody B L xs m' hon hBg fun ys m'' hlt hon' hupdB hupdR =>
      hL ys m'' ⟨(), hon', hlt, hupdB, hupdR⟩)
    hafter

/-! ## 4. FrameCalc `sym =>` & `by` Tactic Syntax (`floop_tailrec` / `floop`) -/

declare_syntax_cat fcLoopBinder
syntax "(" ident " : " term ")" : fcLoopBinder

declare_syntax_cat fcLoopInv
syntax "(" ident " : " term ")" : fcLoopInv

/-- Apply a relational tail-recursive loop rule directly inside a `sym =>` session (preserving the
ambient E-graph, naming loop parameters, ghosts, and invariant hypotheses, and reducing
`Blocks.get_here` definitionally). Requires `exit` and/or `break … after …`. -/
syntax (name := grindFloopTailrecTac)
  "floop_tailrec" fcLoopBinder*
    (&"at" ident)?
    (&"ghost" fcLoopBinder*)?
    (&"inv" fcLoopInv*)?
    (&"mem" term:max)?
    (&"exit" term:max)?
    (&"break" term:max &"after" term:max)?
    &"decreasing" term:max (&"wf" term:max term:max)? : grind

/-- `by`-mode counterpart of `floop_tailrec`. -/
syntax (name := tacFloopTailrec)
  "floop_tailrec" fcLoopBinder*
    (&"at" ident)?
    (&"ghost" fcLoopBinder*)?
    (&"inv" fcLoopInv*)?
    (&"mem" term:max)?
    (&"exit" term:max)?
    (&"break" term:max &"after" term:max)?
    &"decreasing" term:max (&"wf" term:max term:max)? : tactic

/-- Apply a ghost-indexed or tail-recursive loop rule directly inside a `sym =>` session.
* With `exit` and/or `break … after …`: applies the tail-recursive rule (`wp_loop_tailrec_*` /
  `wp_loop_break_tailrec_*`).
* Without `exit` or `break`: applies the ghost-indexed invariant rule (`wp_loop_ghost_wf` /
  `wp_loop_inv`). -/
syntax (name := grindFloopTac)
  "floop" fcLoopBinder*
    (&"at" ident)?
    (&"ghost" fcLoopBinder*)?
    (&"inv" fcLoopInv*)?
    (&"mem" term:max)?
    (&"exit" term:max)?
    (&"break" term:max &"after" term:max)?
    &"decreasing" term:max (&"wf" term:max term:max)? : grind

/-- `by`-mode counterpart of `floop`. -/
syntax (name := tacFloop)
  "floop" fcLoopBinder*
    (&"at" ident)?
    (&"ghost" fcLoopBinder*)?
    (&"inv" fcLoopInv*)?
    (&"mem" term:max)?
    (&"exit" term:max)?
    (&"break" term:max &"after" term:max)?
    &"decreasing" term:max (&"wf" term:max term:max)? : tactic

end

end LeanQbe.T

/-! ## 5. Tactic Implementation (Private Meta Section) -/

namespace FC.TailrecLoop

meta section

open Lean Meta Elab Tactic
open Lean.Elab.Tactic.Grind (GrindTacticM GrindTactic)
open LeanQbe.T (grindFloopTailrecTac tacFloopTailrec grindFloopTac tacFloop)

private structure LoopSpec where
  tacName   : String
  requireTr : Bool
  params    : Array (Ident × Term)
  memVar?   : Option Ident
  ghosts    : Array (Ident × Term)
  invs      : Array (Ident × Term)
  memPred?  : Option Term
  exitPred? : Option Term
  brkPred?  : Option (Term × Term) -- (onBreak, BrkPost)
  measure   : Term
  wf?       : Option (Term × Term) -- (lt, Hwf)

private def parseBinders (bs : Array (TSyntax `fcLoopBinder)) :
    MacroM (Array (Ident × Term)) :=
  bs.mapM fun b =>
    match b with
    | `(fcLoopBinder| ($id:ident : $ty:term)) => pure (id, ty)
    | _ => Macro.throwUnsupported

private def parseInvs (is : Array (TSyntax `fcLoopInv)) :
    MacroM (Array (Ident × Term)) :=
  is.mapM fun i =>
    match i with
    | `(fcLoopInv| ($id:ident : $ty:term)) => pure (id, ty)
    | _ => Macro.throwUnsupported

/-- Extract a closed `List α` expression into its element expressions. -/
private partial def extractListElems? (e : Expr) : MetaM (Option (Array Expr)) := do
  let e ← whnfR e
  if e.isAppOf ``List.nil then
    return some #[]
  if e.isAppOfArity ``List.cons 3 then
    let hd := e.getArg! 1
    let tl := e.getArg! 2
    let some rest ← extractListElems? tl | return none
    return some (#[hd] ++ rest)
  return none

/-- Unwrap a singleton `sig = [ts]` list from `Expr.group`. -/
private def unwrapSingletonSig (tacName : String) (sig : Expr) : MetaM Expr := do
  let some elems ← extractListElems? sig
    | throwError
        "{tacName}: loop group signature is not a concrete list of block parameter lists\n  \
        sig: {sig}"
  if elems.size != 1 then
    throwError
      "{tacName}: expected a 1-block `Expr.group (sig := [ts])`, found {elems.size} block(s)\n  \
      sig: {sig}\n  hint: multi-block groups are not supported by `{tacName}`; use a raw rule."
  return elems[0]!

/-- Pack ghost types into a single `Ghost` type (`Prod` when all live in `Type 0`, else `PProd`),
returning `(ghostTy, projFn)` where `projFn gFVar` produces the `k` projected expressions for
`g₁, …, gₖ`. -/
private def packGhostTypes (tys : Array Expr) : MetaM (Expr × (Expr → MetaM (Array Expr))) := do
  if tys.isEmpty then
    return (mkConst ``PUnit [Level.succ Level.zero], fun _ => pure #[])
  if tys.size == 1 then
    return (tys[0]!, fun g => pure #[g])
  let allType0 ← tys.allM fun t => do
    let l ← getLevel t
    return (← isLevelDefEq l (Level.succ Level.zero))
  if allType0 then
    let mut packed := tys[tys.size - 1]!
    for idx in List.range (tys.size - 1) |>.reverse do
      packed ← mkAppM ``Prod #[tys[idx]!, packed]
    let proj := fun (g : Expr) => do
      let mut out : Array Expr := #[]
      let mut cur := g
      for idx in [:tys.size - 1] do
        let _ := idx
        out := out.push (← mkAppM ``Prod.fst #[cur])
        cur ← mkAppM ``Prod.snd #[cur]
      out := out.push cur
      return out
    return (packed, proj)
  else
    let mut packed := tys[tys.size - 1]!
    for idx in List.range (tys.size - 1) |>.reverse do
      packed ← mkAppM ``PProd #[tys[idx]!, packed]
    let proj := fun (g : Expr) => do
      let mut out : Array Expr := #[]
      let mut cur := g
      for idx in [:tys.size - 1] do
        let _ := idx
        out := out.push (← mkAppM ``PProd.fst #[cur])
        cur ← mkAppM ``PProd.snd #[cur]
      out := out.push cur
      return out
    return (packed, proj)

/-- Project the `k` elements out of `xs : Tup Val [t₁, …, tₖ]` via `Prod.fst` / `Prod.snd`. -/
private def projTupVals (xs : Expr) (k : Nat) : MetaM (Array Expr) := do
  let mut out : Array Expr := #[]
  let mut cur := xs
  for _ in [:k] do
    out := out.push (← mkAppM ``Prod.fst #[cur])
    cur ← mkAppM ``Prod.snd #[cur]
  return out

/-- Build right-nested conjunction of propositions (empty → `True`). -/
private def mkAndChain (props : Array Expr) : Expr :=
  if props.isEmpty then
    mkConst ``True
  else
    let last := props[props.size - 1]!
    (List.range (props.size - 1)).reverse.foldl
      (fun acc i => mkApp2 (mkConst ``And) props[i]! acc)
      last

/-- Reduce `Blocks.get (bodies …) .here xs` and tuple projections in the target of `m` via
definitional equality (`replaceTargetDefEq`). -/
private def reduceLoopBodyTarget (m : MVarId) : MetaM MVarId := m.withContext do
  let ty ← instantiateMVars (← m.getType)
  unless ty.isAppOfArity ``LeanQbe.T.wp 6 do return m
  let args := ty.getAppArgs
  let e0 := args[4]!
  let e1 := LeanQbe.T.C0HeadStep.peelBlocksGet e0
  let e2 ← if e1 == e0 then
      pure (LeanQbe.T.C0HeadStep.peelBlocksGet (← whnfR e0))
    else pure e1
  if e2 == e0 then return m
  let ty' := mkApp6 (mkConst ``LeanQbe.T.wp) args[0]! args[1]! args[2]! args[3]! e2 args[5]!
  if ← isDefEq ty ty' then
    m.replaceTargetDefEq ty'
  else
    return m

/-- Update an `FVarId` through a `cases` substitution `FVarSubst`. -/
private def applySubstFVar (subst : FVarSubst) (fv : FVarId) : FVarId :=
  match subst.get fv with
  | .fvar fv' => fv'
  | _ => fv

/-- Reduce beta redexes and `Prod`/`PProd` projections of constructors (`(a, b).1`, `(a, b).2`,
`⟨a, b⟩.1`, `⟨a, b⟩.2`) across an expression without unfolding definitions. -/
private partial def normProjExpr (e : Expr) : MetaM Expr :=
  Meta.transform e (post := fun e => do
    let e := e.headBeta
    if e.isAppOfArity ``Prod.fst 3 then
      let st := e.appArg!.consumeMData
      if st.isAppOfArity ``Prod.mk 4 then
        return .visit (st.getArg! 2)
    if e.isAppOfArity ``Prod.snd 3 then
      let st := e.appArg!.consumeMData
      if st.isAppOfArity ``Prod.mk 4 then
        return .visit (st.getArg! 3)
    if e.isAppOfArity ``PProd.fst 3 then
      let st := e.appArg!.consumeMData
      if st.isAppOfArity ``PProd.mk 4 then
        return .visit (st.getArg! 2)
    if e.isAppOfArity ``PProd.snd 3 then
      let st := e.appArg!.consumeMData
      if st.isAppOfArity ``PProd.mk 4 then
        return .visit (st.getArg! 3)
    match e with
    | .proj ``Prod 0 st =>
      let st := st.consumeMData
      if st.isAppOfArity ``Prod.mk 4 then return .visit (st.getArg! 2)
    | .proj ``Prod 1 st =>
      let st := st.consumeMData
      if st.isAppOfArity ``Prod.mk 4 then return .visit (st.getArg! 3)
    | .proj ``PProd 0 st =>
      let st := st.consumeMData
      if st.isAppOfArity ``PProd.mk 4 then return .visit (st.getArg! 2)
    | .proj ``PProd 1 st =>
      let st := st.consumeMData
      if st.isAppOfArity ``PProd.mk 4 then return .visit (st.getArg! 3)
    | _ => pure ()
    return .done e)

/-- Destructure a tuple `xs : Tup Val ts` in `m` into named binders `names`, clearing the
trailing `Unit` binder and threading `tracked` `FVarId`s through every `cases` substitution. -/
private partial def destructTupFVar (m : MVarId) (fvar : FVarId) (names : List Name)
    (tracked : Array FVarId) : MetaM (MVarId × Array FVarId) := do
  match names with
  | [] =>
    let #[sg] ← m.cases fvar | return (m, tracked)
    return (sg.mvarId, tracked.map (applySubstFVar sg.subst))
  | nm :: rest =>
    let #[sg] ← m.cases fvar #[{ varNames := [nm, `_xsRest] }] | return (m, tracked)
    let tracked' := tracked.map (applySubstFVar sg.subst)
    if sg.fields.size < 2 then return (sg.mvarId, tracked')
    let restFVar := sg.fields[1]!.fvarId!
    destructTupFVar sg.mvarId restFVar rest tracked'

/-- Destructure a right-nested `Prod`/`PProd` ghost variable into `names` (when `names.length ≥ 2`),
threading `tracked` `FVarId`s through `cases` substitutions. -/
private partial def destructGhostFVar (m : MVarId) (fvar : FVarId) (names : List Name)
    (tracked : Array FVarId) : MetaM (MVarId × Array FVarId) := do
  match names with
  | [] => return (m, tracked)
  | [nm] => return (← m.rename fvar nm, tracked)
  | [nm1, nm2] =>
    let #[sg] ← m.cases fvar #[{ varNames := [nm1, nm2] }] | return (m, tracked)
    return (sg.mvarId, tracked.map (applySubstFVar sg.subst))
  | nm :: rest =>
    let #[sg] ← m.cases fvar #[{ varNames := [nm, `_gRest] }] | return (m, tracked)
    let tracked' := tracked.map (applySubstFVar sg.subst)
    if sg.fields.size < 2 then return (sg.mvarId, tracked')
    let restFVar := sg.fields[1]!.fvarId!
    destructGhostFVar sg.mvarId restFVar rest tracked'

/-- Destructure a right-nested `And` hypothesis into the exact given names. If the final conjunct
is a read-only equality `mL = m` (`substLastEq := true`), substitute it so `mL` disappears. -/
private partial def destructAndFVar (m : MVarId) (fvar : FVarId) (names : List Name)
    (substLastEq : Bool) : MetaM MVarId := do
  match names with
  | [] =>
    m.tryClear fvar
  | [nm] =>
    let m ← m.rename fvar nm
    if substLastEq then
      match ← observing? (Lean.Meta.subst m fvar) with
      | some m' => return m'
      | none => return m
    else
      return m
  | nm :: rest =>
    let #[sg] ← m.cases fvar #[{ varNames := [nm, `_andRest] }] | return m
    if sg.fields.size < 2 then return sg.mvarId
    let restFVar := sg.fields[1]!.fvarId!
    destructAndFVar sg.mvarId restFVar rest substLastEq

/-- Normalize `Val (.bits n)` to `BitVec n` and reduce beta/`Prod` projections in newly introduced
local declarations and the goal target so `omega` / `bv_omega` / `grind` see clean terms in both
`by` and `sym =>` modes. -/
private def normValDecls (m : MVarId) (parent : LocalContext) : MetaM MVarId := m.withContext do
  let mut m := m
  for d in (← m.getDecl).lctx do
    if d.isImplementationDetail || parent.contains d.fvarId || d.isLet then continue
    let ty ← instantiateMVars d.type
    let ty1 ← normProjExpr ty
    let ty2 ←
      if ty1.isAppOfArity ``LeanQbe.T.Val 1 then
        let t ← withReducible (whnf ty1.appArg!)
        if t.isAppOfArity ``LeanQbe.T.Ty.bits 1 then
          pure (mkApp (mkConst ``BitVec) t.appArg!)
        else pure ty1
      else pure ty1
    if ty2 != ty && (← isDefEq ty ty2) then
      m ← m.replaceLocalDeclDefEq d.fvarId ty2
  let tgt ← m.withContext do instantiateMVars (← m.getType)
  let tgt' ← m.withContext do normProjExpr tgt
  if tgt' != tgt && (← m.withContext do isDefEq tgt tgt') then
    m ← m.replaceTargetDefEq tgt'
  return m

/-- Core elaborator for `floop_tailrec` and `floop`: validates goal shape, binders, ghost/measure
types, applies the appropriate rule, destructures binders & invariants with user-chosen names,
and reduces `Blocks.get_here` definitionally. Returns the ordered list of residual `MVarId`s. -/
private def runFloopCore (g : MVarId) (spec : LoopSpec) : TermElabM (List MVarId) :=
  g.withContext do
  let tac := spec.tacName
  if spec.requireTr && spec.exitPred?.isNone && spec.brkPred?.isNone then
    throwError
      "{tac}: requires an `exit (<Post>)` and/or `break (<Cont>) after (<BrkPost>)` \
      relational postcondition\n  \
      hint: use `floop` for a standard fixed-postcondition invariant loop."

  -- 1. Validate `wp Γ Q X e m` head
  let some (wpArgs, headExpr) ← FC.C0Stepper.wpHead? g | do
    let ty ← instantiateMVars (← g.getType)
    throwError "{tac}: goal is not a `wp Γ Q X e m` goal\n  goal: {ty}"
  unless headExpr.isAppOfArity ``LeanQbe.T.Expr.group 6 do
    throwError
      "{tac}: head of `wp` goal is not an `Expr.group` loop\n  head: {headExpr.getAppFn}\n  \
      hint: run `fsteps_nogrp` first to step straight-line code up to the loop group."

  let Γ := wpArgs[0]!
  let rs := wpArgs[1]!
  let Q := wpArgs[2]!
  let X := wpArgs[3]!
  let m0 := wpArgs[5]!
  let memTy ← inferType m0
  let parentLCtx ← getLCtx

  -- 2. Inspect outer/inner group signatures
  let outerSig := headExpr.getArg! 3
  let outerBodies := headExpr.getArg! 4
  let outerEntry := headExpr.getArg! 5

  let isBreak := spec.brkPred?.isSome
  let (brkTs?, lpTs, innerBodies?, innerEntry?) ←
    if isBreak then
      let brkTs ← unwrapSingletonSig tac outerSig
      let entryWhnf ← whnfR outerEntry
      let .lam oName oDom oBody oBi := entryWhnf
        | throwError
            "{tac}: `break` clause requires a nested break-loop \
            `Expr.group … (fun oJs => .group …)`\n  outer entry: {outerEntry}"
      let innerHead := LeanQbe.T.C0HeadStep.peelBlocksGet oBody
      unless innerHead.isAppOfArity ``LeanQbe.T.Expr.group 6 do
        throwError
          "{tac}: `break` clause requires the outer group's entry to be an inner \
          `Expr.group` loop\n  found inner head: {innerHead.getAppFn}"
      let innerSig := innerHead.getArg! 3
      let lpTs ← unwrapSingletonSig tac innerSig
      let ib := Expr.lam oName oDom (innerHead.getArg! 4) oBi
      let ie := Expr.lam oName oDom (innerHead.getArg! 5) oBi
      pure (some brkTs, lpTs, some ib, some ie)
    else
      let lpTs ← unwrapSingletonSig tac outerSig
      pure (none, lpTs, none, none)

  -- 3. Validate loop parameter binders against `lpTs`
  let some irTys ← extractListElems? lpTs
    | throwError "{tac}: loop parameter signature `ts` is not a concrete list of `Ty`\n  ts: {lpTs}"
  if spec.params.size != irTys.size then
    let irStr := MessageData.joinSep (irTys.toList.map (m!"{·}")) ", "
    let givenStr :=
      if spec.params.isEmpty then m!"(none)"
      else MessageData.joinSep (spec.params.toList.map fun (id, ty) => m!"({id.getId} : {ty})") " "
    throwError
      "{tac}: binder mismatch at the loop head\n  \
      the loop block takes {irTys.size} parameter(s): ({irStr})\n  \
      {spec.params.size} binder(s) given:           {givenStr}\n  \
      hint: provide one `(x : T)` binder per loop-carried variable in order."

  let mut paramNames : Array Name := #[]
  let mut paramTys : Array Expr := #[]
  for i in [:spec.params.size] do
    let (id, tyStx) := spec.params[i]!
    let expectedTy := mkApp (mkConst ``LeanQbe.T.Val) irTys[i]!
    let givenTy ← Term.withSynthesize (Term.elabType tyStx)
    let givenTy ← instantiateMVars givenTy
    unless ← isDefEq givenTy expectedTy do
      throwError
        "{tac}: binder type mismatch for loop parameter #{i + 1} (`{id.getId}`)\n  \
        expected: {expectedTy} (from IR type {irTys[i]!})\n  given:    {givenTy}"
    paramNames := paramNames.push id.getId
    paramTys := paramTys.push givenTy

  -- 4. Elaborate ghost binder types & pack `Ghost`
  let mut ghostNames : Array Name := #[]
  let mut ghostTys : Array Expr := #[]
  for (id, tyStx) in spec.ghosts do
    let gTy ← Term.withSynthesize (Term.elabType tyStx)
    ghostNames := ghostNames.push id.getId
    ghostTys := ghostTys.push (← instantiateMVars gTy)
  let hasGhosts := !ghostTys.isEmpty
  let (ghostTy, projGhost) ← packGhostTypes ghostTys

  -- 5. Elaborate `BrkPost` (if break-loop) in outer context
  let brkPostExpr? ← match brkTs?, spec.brkPred? with
    | some brkTs, some (_, brkPostStx) =>
      let contTy := mkApp (mkConst ``LeanQbe.T.Cont) brkTs
      let e ← Term.withSynthesize (Term.elabTermEnsuringType brkPostStx (some contTy))
      pure (some (← instantiateMVars e))
    | _, _ => pure none

  -- 6. Elaborate invariant, memory predicate, exit/break postconditions, and measure under
  --    `(g₁ : U₁) … (x₁ : T₁) … (mL : Mem 64)`
  let tupValTy := mkApp3 (mkConst ``LeanQbe.T.Tup)
    (mkConst ``LeanQbe.T.Ty) (mkConst ``LeanQbe.T.Val) lpTs
  let mLName := spec.memVar?.map (·.getId) |>.getD `mL
  let addReadOnlyEq := spec.memPred?.isNone && spec.memVar?.isNone

  let mut invNames : Array Name := spec.invs.map (·.1.getId)
  if spec.memPred?.isSome then
    invNames := invNames.push `hm
  else if addReadOnlyEq then
    invNames := invNames.push `_hmEq

  -- Elaborate inside local declarations for ghosts, params, and mL
  let gDecls := (ghostNames.zip ghostTys).map fun (n, t) => (n, fun _ => pure t)
  let xDecls := (paramNames.zip paramTys).map fun (n, t) => (n, fun _ => pure t)
  let (onLoopLam, onExitLam?, onBreakLam?, measLam, alphaTy, ltExpr, hwfExpr) ←
    withLocalDeclsD gDecls fun gFVars =>
    withLocalDeclsD xDecls fun xFVars =>
    withLocalDeclD mLName memTy fun mLFVar => do
      -- Invariant conjuncts
      let mut conjProps : Array Expr := #[]
      for (id, propStx) in spec.invs do
        let p ← Term.withSynthesize (Term.elabTermEnsuringType propStx (some (mkSort Level.zero)))
        let p ← instantiateMVars p
        unless ← isProp p do
          throwError "{tac}: invariant `{id.getId}` must be a `Prop`, got type {← inferType p}"
        conjProps := conjProps.push p

      -- Memory clause
      if let some memStx := spec.memPred? then
        let hRaw ← Term.withSynthesize (Term.elabTerm memStx none)
        let hRaw ← instantiateMVars hRaw
        let hTy ← inferType hRaw
        let memPredTy ← mkArrow memTy (mkSort Level.zero)
        if ← isDefEq hTy memPredTy then
          conjProps := conjProps.push (mkApp hRaw mLFVar)
        else if ← isProp hRaw then
          conjProps := conjProps.push hRaw
        else
          throwError "{tac}: `mem` clause must have type `Mem 64 → Prop` or `Prop`, got {hTy}"
      else if addReadOnlyEq then
        conjProps := conjProps.push (← mkEq mLFVar m0)

      let bodyInv := mkAndChain conjProps

      -- Measure & well-founded order
      let (measBody, alphaTy, ltExpr, hwfExpr) ←
        match spec.wf? with
        | none =>
          let natTy := mkConst ``Nat
          let mRaw ← Term.withSynthesize (Term.elabTerm spec.measure (some natTy))
          let mRaw ← instantiateMVars mRaw
          let mTy ← inferType mRaw
          unless ← isDefEq mTy natTy do
            throwError
              "{tac}: measure has type {mTy}, expected `Nat`\n  \
              hint: for a custom well-founded relation (e.g. `Prod.Lex`), pass `wf <lt> <Hwf>`."
          let ltNat ← mkAppOptM ``LT.lt #[some natTy, some (mkConst ``instLTNat)]
          let wfNat ← mkAppOptM ``WellFoundedRelation.wf
            #[some natTy, some (mkConst ``Nat.lt_wfRel)]
          pure (mRaw, natTy, ltNat, wfNat)
        | some (ltStx, wfStx) =>
          let mRaw ← Term.withSynthesize (Term.elabTerm spec.measure none)
          let mRaw ← instantiateMVars mRaw
          let α ← instantiateMVars (← inferType mRaw)
          let relTy ← mkArrow α (← mkArrow α (mkSort Level.zero))
          let ltE ← Term.withSynthesize (Term.elabTermEnsuringType ltStx (some relTy))
          let ltE ← instantiateMVars ltE
          let wfTy ← mkAppM ``WellFounded #[ltE]
          let wfE ← Term.withSynthesize (Term.elabTermEnsuringType wfStx (some wfTy))
          let wfE ← instantiateMVars wfE
          pure (mRaw, α, ltE, wfE)

      -- Optional `exit` (relational Post rs)
      let exitBody? ← match spec.exitPred? with
        | none => pure none
        | some exitStx =>
          let postTy := mkApp (mkConst ``LeanQbe.T.Post) rs
          let e ← Term.withSynthesize (Term.elabTermEnsuringType exitStx (some postTy))
          pure (some (← instantiateMVars e))

      -- Optional `break` (relational Cont brkTs)
      let brkBody? ← match brkTs?, spec.brkPred? with
        | some brkTs, some (brkStx, _) =>
          let contTy := mkApp (mkConst ``LeanQbe.T.Cont) brkTs
          let e ← Term.withSynthesize (Term.elabTermEnsuringType brkStx (some contTy))
          pure (some (← instantiateMVars e))
        | _, _ => pure none

      -- Abstract into packed lambdas over `(g : Ghost) (xs : Tup Val lpTs) (mL : Mem 64)`
      -- (or without `g` when `¬hasGhosts`)
      let replaceFVars (body : Expr) (gProjs xProjs : Array Expr) (mVar : Expr) : Expr :=
        let fvs := gFVars ++ xFVars ++ #[mLFVar]
        let reps := gProjs ++ xProjs ++ #[mVar]
        body.replaceFVars fvs reps

      let replaceFVarsNoMem (body : Expr) (gProjs xProjs : Array Expr) : Expr :=
        let fvs := gFVars ++ xFVars
        let reps := gProjs ++ xProjs
        body.replaceFVars fvs reps

      if hasGhosts then
        withLocalDeclD `g ghostTy fun gVar =>
        withLocalDeclD `xs tupValTy fun xsVar =>
        withLocalDeclD mLName memTy fun mVar => do
          let gProjs ← projGhost gVar
          let xProjs ← projTupVals xsVar irTys.size
          let onLoop ← mkLambdaFVars #[gVar, xsVar, mVar] (replaceFVars bodyInv gProjs xProjs mVar)
          let meas ← mkLambdaFVars #[gVar, xsVar, mVar] (replaceFVars measBody gProjs xProjs mVar)
          let onExit? ← exitBody?.mapM fun eb =>
            mkLambdaFVars #[gVar, xsVar] (replaceFVarsNoMem eb gProjs xProjs)
          let onBreak? ← brkBody?.mapM fun bb =>
            mkLambdaFVars #[gVar, xsVar] (replaceFVarsNoMem bb gProjs xProjs)
          pure (onLoop, onExit?, onBreak?, meas, alphaTy, ltExpr, hwfExpr)
      else
        withLocalDeclD `xs tupValTy fun xsVar =>
        withLocalDeclD mLName memTy fun mVar => do
          let xProjs ← projTupVals xsVar irTys.size
          let onLoop ← mkLambdaFVars #[xsVar, mVar] (replaceFVars bodyInv #[] xProjs mVar)
          let meas ← mkLambdaFVars #[xsVar, mVar] (replaceFVars measBody #[] xProjs mVar)
          let onExit? ← exitBody?.mapM fun eb =>
            mkLambdaFVars #[xsVar] (replaceFVarsNoMem eb #[] xProjs)
          let onBreak? ← brkBody?.mapM fun bb =>
            mkLambdaFVars #[xsVar] (replaceFVarsNoMem bb #[] xProjs)
          pure (onLoop, onExit?, onBreak?, meas, alphaTy, ltExpr, hwfExpr)

  -- 7. Construct and apply the matching loop theorem
  let (gEntry, gBody, gAfter?) ←
    if isBreak then
      let brkTs := brkTs?.get!
      let brkPost := brkPostExpr?.get!
      let onBreak := onBreakLam?.get!
      let ib := innerBodies?.get!
      let ie := innerEntry?.get!
      let useNat := spec.wf?.isNone
      if hasGhosts then
        let onRet ← match onExitLam? with
          | some oe => pure oe
          | none =>
            withLocalDeclD `_g ghostTy fun gv =>
            withLocalDeclD `_xs tupValTy fun xv =>
              mkLambdaFVars #[gv, xv] Q
        let onExitX ←
          withLocalDeclD `_g ghostTy fun gv =>
          withLocalDeclD `_xs tupValTy fun xv =>
            mkLambdaFVars #[gv, xv] X
        let pf ←
          if useNat && onExitLam?.isNone then
            mkAppOptM ``LeanQbe.T.wp_loop_break_tailrec_nat
              #[some Γ, some rs, some brkTs, some lpTs, some Q, some X, some m0,
                some outerBodies, some ib, some ie, some ghostTy,
                some brkPost, some onLoopLam, some onBreak, some measLam]
          else if useNat && onExitLam?.isSome then
            mkAppOptM ``LeanQbe.T.wp_loop_break_tailrec_ret_nat
              #[some Γ, some rs, some brkTs, some lpTs, some Q, some X, some m0,
                some outerBodies, some ib, some ie, some ghostTy,
                some brkPost, some onLoopLam, some onBreak, some onRet, some measLam]
          else
            mkAppOptM ``LeanQbe.T.wp_loop_break_tailrec_wf
              #[some Γ, some rs, some brkTs, some lpTs, some Q, some X, some m0,
                some outerBodies, some ib, some ie, some ghostTy, some alphaTy,
                some brkPost, some onLoopLam, some onBreak, some onRet, some onExitX,
                some measLam, some ltExpr, some hwfExpr]
        let gs ← g.apply pf
        let gs ← gs.filterM fun m => return !(← m.isAssigned)
        let [ge, gb, ga] := gs
          | throwError "{tac}: unexpected subgoal count ({gs.length}) applying break-loop rule"
        pure (ge, gb, some ga)
      else
        let pf ←
          if useNat && onExitLam?.isNone then
            mkAppOptM ``LeanQbe.T.wp_while_break_tailrec_nat
              #[some Γ, some rs, some brkTs, some lpTs, some Q, some X, some m0,
                some outerBodies, some ib, some ie,
                some brkPost, some onLoopLam, some onBreak, some measLam]
          else if useNat && onExitLam?.isSome then
            mkAppOptM ``LeanQbe.T.wp_while_break_tailrec_ret_nat
              #[some Γ, some rs, some brkTs, some lpTs, some Q, some X, some m0,
                some outerBodies, some ib, some ie,
                some brkPost, some onLoopLam, some onBreak, some onExitLam?.get!, some measLam]
          else
            -- General well-founded without ghosts: lift over `Unit`
            let punitTy := mkConst ``Unit
            let onLoopG ← withLocalDeclD `_u punitTy fun u => mkLambdaFVars #[u] onLoopLam
            let onBreakG ← withLocalDeclD `_u punitTy fun u => mkLambdaFVars #[u] onBreak
            let measG ← withLocalDeclD `_u punitTy fun u => mkLambdaFVars #[u] measLam
            let onRetG ← match onExitLam? with
              | some oe => withLocalDeclD `_u punitTy fun u => mkLambdaFVars #[u] oe
              | none =>
                withLocalDeclD `_u punitTy fun u =>
                withLocalDeclD `_xs tupValTy fun xv =>
                  mkLambdaFVars #[u, xv] Q
            let onExitXG ←
              withLocalDeclD `_u punitTy fun u =>
              withLocalDeclD `_xs tupValTy fun xv =>
                mkLambdaFVars #[u, xv] X
            mkAppOptM ``LeanQbe.T.wp_loop_break_tailrec_wf
              #[some Γ, some rs, some brkTs, some lpTs, some Q, some X, some m0,
                some outerBodies, some ib, some ie, some punitTy, some alphaTy,
                some brkPost, some onLoopG, some onBreakG, some onRetG, some onExitXG,
                some measG, some ltExpr, some hwfExpr]
        let gs ← g.apply pf
        let gs ← gs.filterM fun m => return !(← m.isAssigned)
        let [ge, gb, ga] := gs
          | throwError "{tac}: unexpected subgoal count ({gs.length}) applying break-loop rule"
        pure (ge, gb, some ga)
    else
      let useNat := spec.wf?.isNone
      match onExitLam? with
      | some onExit =>
        if hasGhosts then
          let pf ←
            if useNat then
              mkAppOptM ``LeanQbe.T.wp_loop_tailrec_nat
                #[some Γ, some rs, some lpTs, some Q, some X, some m0,
                  some outerBodies, some outerEntry, some ghostTy,
                  some onLoopLam, some onExit, some measLam]
            else
              let onExitX ←
                withLocalDeclD `_g ghostTy fun gv =>
                withLocalDeclD `_xs tupValTy fun xv =>
                  mkLambdaFVars #[gv, xv] X
              mkAppOptM ``LeanQbe.T.wp_loop_tailrec_wf
                #[some Γ, some rs, some lpTs, some Q, some X, some m0,
                  some outerBodies, some outerEntry, some ghostTy, some alphaTy,
                  some onLoopLam, some onExit, some onExitX,
                  some measLam, some ltExpr, some hwfExpr]
          let gs ← g.apply pf
          let gs ← gs.filterM fun m => return !(← m.isAssigned)
          let [ge, gb] := gs
            | throwError "{tac}: unexpected subgoal count ({gs.length}) applying tailrec loop rule"
          pure (ge, gb, none)
        else
          let pf ←
            if useNat then
              mkAppOptM ``LeanQbe.T.wp_while_tailrec_nat
                #[some Γ, some rs, some lpTs, some Q, some X, some m0,
                  some outerBodies, some outerEntry,
                  some onLoopLam, some onExit, some measLam]
            else
              mkAppOptM ``LeanQbe.T.wp_while_tailrec_wf
                #[some Γ, some rs, some lpTs, some Q, some X, some m0,
                  some outerBodies, some outerEntry, some alphaTy,
                  some onLoopLam, some onExit, some measLam, some ltExpr, some hwfExpr]
          let gs ← g.apply pf
          let gs ← gs.filterM fun m => return !(← m.isAssigned)
          let [ge, gb] := gs
            | throwError "{tac}: unexpected subgoal count ({gs.length}) applying tailrec while rule"
          pure (ge, gb, none)
      | none =>
        -- Fixed-postcondition ghost-indexed loop (`floop` without `exit`/`break`)
        if hasGhosts then
          let pf ←
            if useNat then
              mkAppOptM ``LeanQbe.T.wp_loop_ghost
                #[some Γ, some rs, some lpTs, some Q, some X, some m0,
                  some outerBodies, some outerEntry, some ghostTy,
                  some onLoopLam, some measLam]
            else
              mkAppOptM ``LeanQbe.T.wp_loop_ghost_wf
                #[some Γ, some rs, some lpTs, some Q, some X, some m0,
                  some outerBodies, some outerEntry, some ghostTy, some alphaTy,
                  some onLoopLam, some measLam, some ltExpr, some hwfExpr]
          let gs ← g.apply pf
          let gs ← gs.filterM fun m => return !(← m.isAssigned)
          let [ge, gb] := gs
            | throwError "{tac}: unexpected subgoal count ({gs.length}) applying ghost loop rule"
          pure (ge, gb, none)
        else
          let punitTy := mkConst ``Unit
          let onLoopG ← withLocalDeclD `_u punitTy fun u => mkLambdaFVars #[u] onLoopLam
          let measG ← withLocalDeclD `_u punitTy fun u => mkLambdaFVars #[u] measLam
          let pf ←
            if useNat then
              mkAppOptM ``LeanQbe.T.wp_loop_ghost
                #[some Γ, some rs, some lpTs, some Q, some X, some m0,
                  some outerBodies, some outerEntry, some punitTy,
                  some onLoopG, some measG]
            else
              mkAppOptM ``LeanQbe.T.wp_loop_ghost_wf
                #[some Γ, some rs, some lpTs, some Q, some X, some m0,
                  some outerBodies, some outerEntry, some punitTy, some alphaTy,
                  some onLoopG, some measG, some ltExpr, some hwfExpr]
          let gs ← g.apply pf
          let gs ← gs.filterM fun m => return !(← m.isAssigned)
          let [ge, gb] := gs
            | throwError "{tac}: unexpected subgoal count ({gs.length}) applying loop rule"
          pure (ge, gb, none)

  -- 8. Clean up entry, body, and (optional) after-break subgoals with named binders + `Blocks.get`
  let usedGhostBinder :=
    hasGhosts || (!isBreak && onExitLam?.isNone) || (isBreak && !spec.wf?.isNone)
  let gEntry' ←
    if isBreak then
      let (_, m1) ← gEntry.introN 4 [`B, `L, `hB, `hL]
      normValDecls m1 parentLCtx
    else
      let (_, m1) ← gEntry.introN 2 [`J, `hJ]
      normValDecls m1 parentLCtx

  let gBody' ← do
    let (m1, gFVar?, xsFVar, invFVar) ←
      if isBreak then
        if usedGhostBinder then
          let (fvs, m1) ← gBody.introN 8 [`B, `L, `_g, `_xs, mLName, `_hon, `hB, `hL]
          pure (m1, some fvs[2]!, fvs[3]!, fvs[5]!)
        else
          let (fvs, m1) ← gBody.introN 7 [`B, `L, `_xs, mLName, `_hon, `hB, `hL]
          pure (m1, none, fvs[2]!, fvs[4]!)
      else
        if usedGhostBinder then
          let (fvs, m1) ← gBody.introN 6 [`J, `_g, `_xs, mLName, `_hon, `hL]
          pure (m1, some fvs[1]!, fvs[2]!, fvs[4]!)
        else
          let (fvs, m1) ← gBody.introN 5 [`J, `_xs, mLName, `_hon, `hL]
          pure (m1, none, fvs[1]!, fvs[3]!)
    let (m2, tracked1) ←
      match gFVar? with
      | some gfv => destructTupFVar m1 xsFVar paramNames.toList #[gfv, invFVar]
      | none => destructTupFVar m1 xsFVar paramNames.toList #[invFVar]
    let (m3, invFVar') ←
      if gFVar?.isSome then
        let gfv' := tracked1[0]!
        let inv1 := tracked1[1]!
        if hasGhosts then
          let (m3, tracked2) ← destructGhostFVar m2 gfv' ghostNames.toList #[inv1]
          pure (m3, tracked2[0]!)
        else
          pure (← m2.tryClear gfv', inv1)
      else
        pure (m2, tracked1[0]!)
    let m4 ← reduceLoopBodyTarget m3
    let m4 ← normValDecls m4 parentLCtx
    let m5 ← destructAndFVar m4 invFVar' invNames.toList addReadOnlyEq
    normValDecls m5 parentLCtx

  let gAfter'? ← gAfter?.mapM fun ga => do
    let (_, m1) ← ga.introN 4 [`B, `r, `mb, `hBrk]
    let m2 ← reduceLoopBodyTarget m1
    normValDecls m2 parentLCtx

  return match gAfter'? with
    | some ga => [gEntry', gBody', ga]
    | none => [gEntry', gBody']

private def elabLoopSpec (tacName : String) (requireTr : Bool)
    (paramsStx : Array (TSyntax `fcLoopBinder))
    (memVar? : Option Ident)
    (ghostsStx? : Option (Array (TSyntax `fcLoopBinder)))
    (invsStx? : Option (Array (TSyntax `fcLoopInv)))
    (memPred? : Option Term)
    (exitPred? : Option Term)
    (brkPred? : Option (Term × Term))
    (measStx : Term)
    (wf? : Option (Term × Term)) : MetaM LoopSpec := do
  let params ← liftMacroM (parseBinders paramsStx)
  let ghosts ← match ghostsStx? with
    | some gs => liftMacroM (parseBinders gs)
    | none => pure #[]
  let invs ← match invsStx? with
    | some is => liftMacroM (parseInvs is)
    | none => pure #[]
  return { tacName, requireTr, params, memVar?, ghosts, invs, memPred?, exitPred?, brkPred?,
           measure := measStx, wf? }

private def evalGrindFloopCommon (spec : LoopSpec) : GrindTacticM Unit := do
  let g ← Elab.Tactic.Grind.getMainGoal
  let parent := (← g.mvarId.getDecl).lctx
  let subgoals ← runFloopCore g.mvarId spec
  let grindGoals ← subgoals.mapM (FC.C0Stepper.childGoal g parent)
  Elab.Tactic.Grind.replaceMainGoal grindGoals

private def evalTacFloopCommon (spec : LoopSpec) : TacticM Unit := do
  let g ← getMainGoal
  let subgoals ← runFloopCore g spec
  replaceMainGoal subgoals

@[grind_tactic LeanQbe.T.grindFloopTailrecTac]
public def evalGrindFloopTailrec : GrindTactic := fun stx => do
  let `(grind| floop_tailrec $ps:fcLoopBinder* $[at $mv:ident]? $[ghost $[$gs:fcLoopBinder]*]?
      $[inv $[$is:fcLoopInv]*]? $[mem $mp:term]? $[exit $ep:term]?
      $[break $bp:term after $ap:term]? decreasing $meas:term $[wf $lt:term $wf:term]?) := stx
    | throwUnsupportedSyntax
  let brk? := match bp, ap with | some b, some a => some (b, a) | _, _ => none
  let wf? := match lt, wf with | some l, some w => some (l, w) | _, _ => none
  let spec ← elabLoopSpec "floop_tailrec" true ps mv gs is mp ep brk? meas wf?
  evalGrindFloopCommon spec

@[tactic LeanQbe.T.tacFloopTailrec]
public def evalTacFloopTailrec : Tactic := fun stx => do
  let `(tactic| floop_tailrec $ps:fcLoopBinder* $[at $mv:ident]? $[ghost $[$gs:fcLoopBinder]*]?
      $[inv $[$is:fcLoopInv]*]? $[mem $mp:term]? $[exit $ep:term]?
      $[break $bp:term after $ap:term]? decreasing $meas:term $[wf $lt:term $wf:term]?) := stx
    | throwUnsupportedSyntax
  let brk? := match bp, ap with | some b, some a => some (b, a) | _, _ => none
  let wf? := match lt, wf with | some l, some w => some (l, w) | _, _ => none
  let spec ← elabLoopSpec "floop_tailrec" true ps mv gs is mp ep brk? meas wf?
  evalTacFloopCommon spec

@[grind_tactic LeanQbe.T.grindFloopTac]
public def evalGrindFloop : GrindTactic := fun stx => do
  let `(grind| floop $ps:fcLoopBinder* $[at $mv:ident]? $[ghost $[$gs:fcLoopBinder]*]?
      $[inv $[$is:fcLoopInv]*]? $[mem $mp:term]? $[exit $ep:term]?
      $[break $bp:term after $ap:term]? decreasing $meas:term $[wf $lt:term $wf:term]?) := stx
    | throwUnsupportedSyntax
  let brk? := match bp, ap with | some b, some a => some (b, a) | _, _ => none
  let wf? := match lt, wf with | some l, some w => some (l, w) | _, _ => none
  let spec ← elabLoopSpec "floop" false ps mv gs is mp ep brk? meas wf?
  evalGrindFloopCommon spec

@[tactic LeanQbe.T.tacFloop]
public def evalTacFloop : Tactic := fun stx => do
  let `(tactic| floop $ps:fcLoopBinder* $[at $mv:ident]? $[ghost $[$gs:fcLoopBinder]*]?
      $[inv $[$is:fcLoopInv]*]? $[mem $mp:term]? $[exit $ep:term]?
      $[break $bp:term after $ap:term]? decreasing $meas:term $[wf $lt:term $wf:term]?) := stx
    | throwUnsupportedSyntax
  let brk? := match bp, ap with | some b, some a => some (b, a) | _, _ => none
  let wf? := match lt, wf with | some l, some w => some (l, w) | _, _ => none
  let spec ← elabLoopSpec "floop" false ps mv gs is mp ep brk? meas wf?
  evalTacFloopCommon spec

end

end FC.TailrecLoop
