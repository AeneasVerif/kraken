module

public import LeanQbe.T.Logic.Rules
public import LeanQbe.T.WPLemmas

/-!
# Tail-Recursive Loop Proof Rules (`Logic.TailrecLoopLemmas`)

Pure `<= std3` relational tail-recursive loop proof rules (`wp_loop_tailrec*`, `wp_while_tailrec*`,
`wp_loop_ghost*`, `wp_loop_break_tailrec*`, `wp_while_break_tailrec*`) and `fcLoopBinder` /
`fcLoopInv` syntax categories split out of `LeanQbe.T.Logic.TailrecLoop` so proof modules share
a zero-`meta` lemma surface.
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

end

end LeanQbe.T
