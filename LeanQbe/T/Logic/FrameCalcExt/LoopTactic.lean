/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.FrameCalc.C0Stepper
public import LeanQbe.T.Logic.FrameCalc.Std.Join
public import LeanQbe.T.Logic.FrameCalc.Std.Loop
meta import Lean.Elab.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.Join
meta import LeanQbe.T.Logic.FrameCalc.Std.Loop

/-!
# In-Session Loop & Join Tactics (`FrameCalcExt.LoopTactic`)

In-session `sym =>` and `by` tactics applying `Std.Loop` / `Std.Join` combinators on the ambient
E-graph with automatic `Blocks.get` peeling, tuple binder unpacking, read-only memory `subst`,
and leaf `Expr.jump` discharge (`floop_inv`, `fwhile`, `fwhile_break`, `fwhile_brk_state`,
`fjoin`, `fjoin!`, `fjoin_same`, `fjoin0`, `fjoin0!`, `fjoin0_same`, `fjoin_ite`, `fjoin2`,
`fjoin_seq`, `fjoin_state`, `fjoin_state!`, `fjump`, `fjumps`, `peel_blocks`).
-/

set_option autoImplicit false

namespace LeanQbe.T.FC.Ext

public section

/-- Join-point rule for a 0-argument join block `sig := [[]]` with heap predicate
`P : Mem 64 → Prop`. -/
theorem wp_join0 {Γ : LeanQbe.T.Env} {rs : List LeanQbe.T.Ty}
    {Q : LeanQbe.T.Post rs} {X : LeanQbe.T.XPost} {m : Mem 64}
    {bodies : LeanQbe.T.Tup LeanQbe.T.Cont [[]] →
      LeanQbe.T.Blocks LeanQbe.T.Val LeanQbe.T.Cont rs [[]]}
    {entry : LeanQbe.T.Tup LeanQbe.T.Cont [[]] →
      LeanQbe.T.Expr LeanQbe.T.Val LeanQbe.T.Cont rs}
    (P : Mem 64 → Prop)
    (hbody : ∀ (J : LeanQbe.T.Cont []) (m' : Mem 64),
      P m' → LeanQbe.T.wp Γ Q X ((bodies (J, ())).get LeanQbe.T.Member.here ()) m')
    (hentry : ∀ (J : LeanQbe.T.Cont []),
      (∀ (m' : Mem 64), P m' → J () m') → LeanQbe.T.wp Γ Q X (entry (J, ())) m) :
    LeanQbe.T.wp Γ Q X (LeanQbe.T.Expr.group bodies entry) m :=
  LeanQbe.T.wp_join_group (fun _ => P)
    (fun J _ m' hm' => hbody J m' hm')
    (fun J hJ => hentry J (fun m' hm' => hJ () m' hm'))

/-- Unconditional read-only 0-argument join rule (`sig := [[]]`, memory unchanged `m`). -/
theorem wp_join0_same_unit {Γ : LeanQbe.T.Env} {rs : List LeanQbe.T.Ty}
    {Q : LeanQbe.T.Post rs} {X : LeanQbe.T.XPost} {m : Mem 64}
    {bodies : LeanQbe.T.Tup LeanQbe.T.Cont [[]] →
      LeanQbe.T.Blocks LeanQbe.T.Val LeanQbe.T.Cont rs [[]]}
    {entry : LeanQbe.T.Tup LeanQbe.T.Cont [[]] →
      LeanQbe.T.Expr LeanQbe.T.Val LeanQbe.T.Cont rs}
    (hbody : ∀ (J : LeanQbe.T.Cont []),
      LeanQbe.T.wp Γ Q X ((bodies (J, ())).get LeanQbe.T.Member.here ()) m)
    (hentry : ∀ (J : LeanQbe.T.Cont []),
      J () m → LeanQbe.T.wp Γ Q X (entry (J, ())) m) :
    LeanQbe.T.wp Γ Q X (LeanQbe.T.Expr.group bodies entry) m :=
  LeanQbe.T.wp_join_group (fun _ m' => m' = m)
    (fun J _ _ hm => hm ▸ hbody J)
    (fun J hJ => hentry J (hJ () m rfl))

/-- Read-only 0-argument join rule (`sig := [[]]`) with pure postcondition `P : Prop`. -/
theorem wp_join0_same {Γ : LeanQbe.T.Env} {rs : List LeanQbe.T.Ty}
    {Q : LeanQbe.T.Post rs} {X : LeanQbe.T.XPost} {m : Mem 64}
    {bodies : LeanQbe.T.Tup LeanQbe.T.Cont [[]] →
      LeanQbe.T.Blocks LeanQbe.T.Val LeanQbe.T.Cont rs [[]]}
    {entry : LeanQbe.T.Tup LeanQbe.T.Cont [[]] →
      LeanQbe.T.Expr LeanQbe.T.Val LeanQbe.T.Cont rs}
    (P : Prop)
    (hbody : ∀ (J : LeanQbe.T.Cont []),
      P → LeanQbe.T.wp Γ Q X ((bodies (J, ())).get LeanQbe.T.Member.here ()) m)
    (hentry : ∀ (J : LeanQbe.T.Cont []),
      (P → J () m) → LeanQbe.T.wp Γ Q X (entry (J, ())) m) :
    LeanQbe.T.wp Γ Q X (LeanQbe.T.Expr.group bodies entry) m :=
  LeanQbe.T.wp_join_group (fun _ m' => m' = m ∧ P)
    (fun J _ _ ⟨hm, hp⟩ => hm ▸ hbody J hp)
    (fun J hJ => hentry J fun hp => hJ () m ⟨rfl, hp⟩)

/-- Unconditional read-only `ts`-argument join rule (memory unchanged `m`). -/
theorem wp_join_same_uncond {Γ : LeanQbe.T.Env} {rs ts : List LeanQbe.T.Ty}
    {Q : LeanQbe.T.Post rs} {X : LeanQbe.T.XPost} {m : Mem 64}
    {bodies : LeanQbe.T.Tup LeanQbe.T.Cont [ts] →
      LeanQbe.T.Blocks LeanQbe.T.Val LeanQbe.T.Cont rs [ts]}
    {entry : LeanQbe.T.Tup LeanQbe.T.Cont [ts] →
      LeanQbe.T.Expr LeanQbe.T.Val LeanQbe.T.Cont rs}
    (hbody : ∀ (J : LeanQbe.T.Cont ts) xs,
      LeanQbe.T.wp Γ Q X ((bodies (J, ())).get LeanQbe.T.Member.here xs) m)
    (hentry : ∀ (J : LeanQbe.T.Cont ts),
      (∀ xs, J xs m) → LeanQbe.T.wp Γ Q X (entry (J, ())) m) :
    LeanQbe.T.wp Γ Q X (LeanQbe.T.Expr.group bodies entry) m :=
  LeanQbe.T.wp_join_group (fun _ m' => m' = m)
    (fun J xs _ hm => hm ▸ hbody J xs)
    (fun J hJ => hentry J fun xs => hJ xs m rfl)

/-- Read-only `ts`-argument join rule with pure predicate `P : Tup Val ts → Prop`. -/
theorem wp_join_same {Γ : LeanQbe.T.Env} {rs ts : List LeanQbe.T.Ty}
    {Q : LeanQbe.T.Post rs} {X : LeanQbe.T.XPost} {m : Mem 64}
    {bodies : LeanQbe.T.Tup LeanQbe.T.Cont [ts] →
      LeanQbe.T.Blocks LeanQbe.T.Val LeanQbe.T.Cont rs [ts]}
    {entry : LeanQbe.T.Tup LeanQbe.T.Cont [ts] →
      LeanQbe.T.Expr LeanQbe.T.Val LeanQbe.T.Cont rs}
    (P : LeanQbe.T.Tup LeanQbe.T.Val ts → Prop)
    (hbody : ∀ (J : LeanQbe.T.Cont ts) xs,
      P xs → LeanQbe.T.wp Γ Q X ((bodies (J, ())).get LeanQbe.T.Member.here xs) m)
    (hentry : ∀ (J : LeanQbe.T.Cont ts),
      (∀ xs, P xs → J xs m) → LeanQbe.T.wp Γ Q X (entry (J, ())) m) :
    LeanQbe.T.wp Γ Q X (LeanQbe.T.Expr.group bodies entry) m :=
  LeanQbe.T.wp_join_group (fun xs m' => m' = m ∧ P xs)
    (fun J xs _ ⟨hm, hp⟩ => hm ▸ hbody J xs hp)
    (fun J hJ => hentry J fun xs hp => hJ xs m ⟨rfl, hp⟩)

/-- Measure-based loop rule for a 1-block `Expr.group` (`Inv : Tup Val ts → Mem 64 → Prop`,
`μ : Tup Val ts → Mem 64 → Nat`). -/
theorem wp_loop_inv {Γ : LeanQbe.T.Env} {rs ts : List LeanQbe.T.Ty}
    {Q : LeanQbe.T.Post rs} {X : LeanQbe.T.XPost} {m : Mem 64}
    {bodies : LeanQbe.T.Tup LeanQbe.T.Cont [ts] →
      LeanQbe.T.Blocks LeanQbe.T.Val LeanQbe.T.Cont rs [ts]}
    {entry : LeanQbe.T.Tup LeanQbe.T.Cont [ts] →
      LeanQbe.T.Expr LeanQbe.T.Val LeanQbe.T.Cont rs}
    (Inv : LeanQbe.T.Tup LeanQbe.T.Val ts → Mem 64 → Prop)
    (μ : LeanQbe.T.Tup LeanQbe.T.Val ts → Mem 64 → Nat)
    (hentry : ∀ J : LeanQbe.T.Cont ts,
      (∀ xs ml, Inv xs ml → J xs ml) → LeanQbe.T.wp Γ Q X (entry (J, ())) m)
    (hbody : ∀ (J : LeanQbe.T.Cont ts) xs ml, Inv xs ml →
      (∀ ys ml', μ ys ml' < μ xs ml → Inv ys ml' → J ys ml') →
      LeanQbe.T.wp Γ Q X ((bodies (J, ())).get LeanQbe.T.Member.here xs) ml) :
    LeanQbe.T.wp Γ Q X (LeanQbe.T.Expr.group bodies entry) m :=
  LeanQbe.T.wp_loop_group (fun n xs ml => Inv xs ml ∧ μ xs ml = n)
    (fun J _ xs ml hJ ⟨hi, hμ⟩ => hbody J xs ml hi fun ys ml' hlt hi' =>
      hJ _ ys ml' (hμ ▸ hlt) ⟨hi', rfl⟩)
    (fun J hJ => hentry J fun xs ml hi => hJ _ xs ml ⟨hi, rfl⟩)

/-- Variant of `wp_loop_inv` with pure measure `μ : Tup Val ts → Nat`. -/
theorem wp_loop_inv_mu {Γ : LeanQbe.T.Env} {rs ts : List LeanQbe.T.Ty}
    {Q : LeanQbe.T.Post rs} {X : LeanQbe.T.XPost} {m : Mem 64}
    {bodies : LeanQbe.T.Tup LeanQbe.T.Cont [ts] →
      LeanQbe.T.Blocks LeanQbe.T.Val LeanQbe.T.Cont rs [ts]}
    {entry : LeanQbe.T.Tup LeanQbe.T.Cont [ts] →
      LeanQbe.T.Expr LeanQbe.T.Val LeanQbe.T.Cont rs}
    (Inv : LeanQbe.T.Tup LeanQbe.T.Val ts → Mem 64 → Prop)
    (μ : LeanQbe.T.Tup LeanQbe.T.Val ts → Nat)
    (hentry : ∀ J : LeanQbe.T.Cont ts,
      (∀ xs ml, Inv xs ml → J xs ml) → LeanQbe.T.wp Γ Q X (entry (J, ())) m)
    (hbody : ∀ (J : LeanQbe.T.Cont ts) xs ml, Inv xs ml →
      (∀ ys ml', μ ys < μ xs → Inv ys ml' → J ys ml') →
      LeanQbe.T.wp Γ Q X ((bodies (J, ())).get LeanQbe.T.Member.here xs) ml) :
    LeanQbe.T.wp Γ Q X (LeanQbe.T.Expr.group bodies entry) m :=
  wp_loop_inv Inv (fun xs _ => μ xs) hentry hbody

/-- Read-only variant of `wp_loop_inv` (`Inv : Tup Val ts → Prop`,
`μ : Tup Val ts → Mem 64 → Nat`, memory unchanged `m`). -/
theorem wp_loop_inv_same2 {Γ : LeanQbe.T.Env} {rs ts : List LeanQbe.T.Ty}
    {Q : LeanQbe.T.Post rs} {X : LeanQbe.T.XPost} {m : Mem 64}
    {bodies : LeanQbe.T.Tup LeanQbe.T.Cont [ts] →
      LeanQbe.T.Blocks LeanQbe.T.Val LeanQbe.T.Cont rs [ts]}
    {entry : LeanQbe.T.Tup LeanQbe.T.Cont [ts] →
      LeanQbe.T.Expr LeanQbe.T.Val LeanQbe.T.Cont rs}
    (Inv : LeanQbe.T.Tup LeanQbe.T.Val ts → Prop)
    (μ : LeanQbe.T.Tup LeanQbe.T.Val ts → Mem 64 → Nat)
    (hentry : ∀ J : LeanQbe.T.Cont ts,
      (∀ xs, Inv xs → J xs m) → LeanQbe.T.wp Γ Q X (entry (J, ())) m)
    (hbody : ∀ (J : LeanQbe.T.Cont ts) xs, Inv xs →
      (∀ ys, μ ys m < μ xs m → Inv ys → J ys m) →
      LeanQbe.T.wp Γ Q X ((bodies (J, ())).get LeanQbe.T.Member.here xs) m) :
    LeanQbe.T.wp Γ Q X (LeanQbe.T.Expr.group bodies entry) m :=
  wp_loop_inv (fun xs ml => ml = m ∧ Inv xs) μ
    (fun J hJ => hentry J fun xs hi => hJ xs m ⟨rfl, hi⟩)
    (fun J xs _ ⟨hm, hi⟩ ih =>
      hm ▸ hbody J xs hi fun ys hlt hi' => ih ys m (hm ▸ hlt) ⟨rfl, hi'⟩)

/-- Read-only variant of `wp_loop_inv` (`Inv : Tup Val ts → Prop`, `μ : Tup Val ts → Nat`,
memory unchanged `m`). -/
theorem wp_loop_inv_same {Γ : LeanQbe.T.Env} {rs ts : List LeanQbe.T.Ty}
    {Q : LeanQbe.T.Post rs} {X : LeanQbe.T.XPost} {m : Mem 64}
    {bodies : LeanQbe.T.Tup LeanQbe.T.Cont [ts] →
      LeanQbe.T.Blocks LeanQbe.T.Val LeanQbe.T.Cont rs [ts]}
    {entry : LeanQbe.T.Tup LeanQbe.T.Cont [ts] →
      LeanQbe.T.Expr LeanQbe.T.Val LeanQbe.T.Cont rs}
    (Inv : LeanQbe.T.Tup LeanQbe.T.Val ts → Prop)
    (μ : LeanQbe.T.Tup LeanQbe.T.Val ts → Nat)
    (hentry : ∀ J : LeanQbe.T.Cont ts,
      (∀ xs, Inv xs → J xs m) → LeanQbe.T.wp Γ Q X (entry (J, ())) m)
    (hbody : ∀ (J : LeanQbe.T.Cont ts) xs, Inv xs →
      (∀ ys, μ ys < μ xs → Inv ys → J ys m) →
      LeanQbe.T.wp Γ Q X ((bodies (J, ())).get LeanQbe.T.Member.here xs) m) :
    LeanQbe.T.wp Γ Q X (LeanQbe.T.Expr.group bodies entry) m :=
  wp_loop_inv_same2 Inv (fun xs _ => μ xs) hentry hbody

/-- State-indexed loop-with-break rule matching nested break/loop `Expr.group`s without splitting
spatial invariants from an explicit frame `R`. -/
theorem wp_while_break_state {Γ : LeanQbe.T.Env} {rs brkTs lpTs : List LeanQbe.T.Ty}
    {Q : LeanQbe.T.Post rs} {X : LeanQbe.T.XPost} {m : Mem 64}
    {outerBodies : LeanQbe.T.Tup LeanQbe.T.Cont [brkTs] →
      LeanQbe.T.Blocks LeanQbe.T.Val LeanQbe.T.Cont rs [brkTs]}
    {innerBodies : LeanQbe.T.Tup LeanQbe.T.Cont [brkTs] →
      LeanQbe.T.Tup LeanQbe.T.Cont [lpTs] →
      LeanQbe.T.Blocks LeanQbe.T.Val LeanQbe.T.Cont rs [lpTs]}
    {innerEntry : LeanQbe.T.Tup LeanQbe.T.Cont [brkTs] →
      LeanQbe.T.Tup LeanQbe.T.Cont [lpTs] →
      LeanQbe.T.Expr LeanQbe.T.Val LeanQbe.T.Cont rs}
    {β α : Type _} (projBrk : β → LeanQbe.T.Tup LeanQbe.T.Val brkTs)
    (BrkPost : β → Mem 64 → Prop)
    (projLp : α → LeanQbe.T.Tup LeanQbe.T.Val lpTs)
    (μ : α → Nat) (Inv : α → Mem 64 → Prop)
    (hafter : ∀ (B : LeanQbe.T.Cont brkTs) (bst : β) (m' : Mem 64), BrkPost bst m' →
      LeanQbe.T.wp Γ Q X ((outerBodies (B, ())).get LeanQbe.T.Member.here (projBrk bst)) m')
    (hbody : ∀ (B : LeanQbe.T.Cont brkTs) (L : LeanQbe.T.Cont lpTs) (st : α) (m' : Mem 64),
      (∀ bst m'', BrkPost bst m'' → B (projBrk bst) m'') →
      (∀ st' m'', μ st' < μ st → Inv st' m'' → L (projLp st') m'') →
      Inv st m' →
      LeanQbe.T.wp Γ Q X ((innerBodies (B, ()) (L, ())).get LeanQbe.T.Member.here (projLp st)) m')
    (hentry : ∀ (B : LeanQbe.T.Cont brkTs) (L : LeanQbe.T.Cont lpTs),
      (∀ bst m', BrkPost bst m' → B (projBrk bst) m') →
      (∀ st m', Inv st m' → L (projLp st) m') →
      LeanQbe.T.wp Γ Q X (innerEntry (B, ()) (L, ())) m) :
    LeanQbe.T.wp Γ Q X (LeanQbe.T.Expr.group (sig := [brkTs]) outerBodies
      (fun oJs => LeanQbe.T.Expr.group (sig := [lpTs]) (innerBodies oJs) (innerEntry oJs))) m :=
  LeanQbe.T.wp_loop_break_group
    (fun xs m' => ∃ bst : β, projBrk bst = xs ∧ BrkPost bst m')
    (fun n xs m' => ∃ st : α, projLp st = xs ∧ μ st = n ∧ Inv st m')
    (fun B _ m' ⟨bst, hEq, hBrk⟩ => hEq ▸ hafter B bst m' hBrk)
    (fun B L _ _ m' hB hL ⟨st, hEq, hμ, hInv⟩ =>
      hEq ▸ hbody B L st m'
        (fun bst m'' hBrk => hB (projBrk bst) m'' ⟨bst, rfl, hBrk⟩)
        (fun st' m'' hlt hInv' => hL (μ st') (projLp st') m'' (hμ ▸ hlt) ⟨st', rfl, rfl, hInv'⟩)
        hInv)
    (fun B L hB hL =>
      hentry B L
        (fun bst m' hBrk => hB (projBrk bst) m' ⟨bst, rfl, hBrk⟩)
        (fun st m' hInv => hL (μ st) (projLp st) m' ⟨st, rfl, rfl, hInv⟩))

/-- Transport a continuation predicate along tuple equality `xs = ys`. -/
theorem cont_of_tup_eq {ts : List LeanQbe.T.Ty} {J : LeanQbe.T.Cont ts}
    {xs ys : LeanQbe.T.Tup LeanQbe.T.Val ts} {m : Mem 64}
    (h : xs = ys) (hJ : J ys m) : J xs m :=
  h ▸ hJ

syntax (name := grindFloopInv) "floop_inv"
  ppSpace "(" &"inv" " := " term ")" ppSpace "(" &"μ" " := " term ")" : grind
syntax (name := grindFloopInvMuFirst) "floop_inv"
  ppSpace "(" &"μ" " := " term ")" ppSpace "(" &"inv" " := " term ")" : grind
syntax (name := grindFloopInvPos) "floop_inv" ppSpace colGt term:max ppSpace colGt term : grind

syntax (name := tacFloopInv) "floop_inv"
  ppSpace "(" &"inv" " := " term ")" ppSpace "(" &"μ" " := " term ")" : tactic
syntax (name := tacFloopInvMuFirst) "floop_inv"
  ppSpace "(" &"μ" " := " term ")" ppSpace "(" &"inv" " := " term ")" : tactic
syntax (name := tacFloopInvPos) "floop_inv" ppSpace colGt term:max ppSpace colGt term : tactic

syntax (name := grindFwhile) "fwhile"
  (ppSpace "(" &"proj" " := " term ")")? ppSpace "(" &"μ" " := " term ")"
  ppSpace "(" &"inv" " := " term ")"
  (ppSpace "(" &"mem" " := " term ")")? (ppSpace "(" &"R" " := " term ")")? : grind

syntax (name := tacFwhile) "fwhile"
  (ppSpace "(" &"proj" " := " term ")")? ppSpace "(" &"μ" " := " term ")"
  ppSpace "(" &"inv" " := " term ")"
  (ppSpace "(" &"mem" " := " term ")")? (ppSpace "(" &"R" " := " term ")")? : tactic

syntax (name := grindFwhileBreak) "fwhile_break"
  ppSpace "(" &"projBrk" " := " term ")" ppSpace "(" &"brkInv" " := " term ")"
  ppSpace "(" &"brkMem" " := " term ")" ppSpace "(" &"projLp" " := " term ")"
  ppSpace "(" &"μ" " := " term ")" ppSpace "(" &"inv" " := " term ")"
  (ppSpace "(" &"mem" " := " term ")")? (ppSpace "(" &"R" " := " term ")")? : grind

syntax (name := tacFwhileBreak) "fwhile_break"
  ppSpace "(" &"projBrk" " := " term ")" ppSpace "(" &"brkInv" " := " term ")"
  ppSpace "(" &"brkMem" " := " term ")" ppSpace "(" &"projLp" " := " term ")"
  ppSpace "(" &"μ" " := " term ")" ppSpace "(" &"inv" " := " term ")"
  (ppSpace "(" &"mem" " := " term ")")? (ppSpace "(" &"R" " := " term ")")? : tactic

syntax (name := grindFwhileBrkState) "fwhile_brk_state"
  (ppSpace "(" &"projB" " := " term ")")? ppSpace "(" &"invB" " := " term ")"
  (ppSpace "(" &"projL" " := " term ")")? ppSpace "(" &"μ" " := " term ")"
  ppSpace "(" &"invL" " := " term ")" : grind

syntax (name := tacFwhileBrkState) "fwhile_brk_state"
  (ppSpace "(" &"projB" " := " term ")")? ppSpace "(" &"invB" " := " term ")"
  (ppSpace "(" &"projL" " := " term ")")? ppSpace "(" &"μ" " := " term ")"
  ppSpace "(" &"invL" " := " term ")" : tactic

syntax (name := grindFjoin) "fjoin" ppSpace colGt term : grind
syntax (name := grindFjoinNamed) "fjoin" ppSpace "(" &"P" " := " term ")" : grind
syntax (name := tacFjoin) "fjoin" ppSpace colGt term : tactic
syntax (name := tacFjoinNamed) "fjoin" ppSpace "(" &"P" " := " term ")" : tactic

syntax (name := grindFjoinBang) "fjoin!" ppSpace colGt term : grind
syntax (name := grindFjoinBangNamed) "fjoin!" ppSpace "(" &"P" " := " term ")" : grind
syntax (name := tacFjoinBang) "fjoin!" ppSpace colGt term : tactic
syntax (name := tacFjoinBangNamed) "fjoin!" ppSpace "(" &"P" " := " term ")" : tactic

syntax (name := grindFjoinSame) "fjoin_same" (ppSpace colGt term)? : grind
syntax (name := grindFjoinSameNamed) "fjoin_same" ppSpace "(" &"P" " := " term ")" : grind
syntax (name := tacFjoinSame) "fjoin_same" (ppSpace colGt term)? : tactic
syntax (name := tacFjoinSameNamed) "fjoin_same" ppSpace "(" &"P" " := " term ")" : tactic

syntax (name := grindFjoinIte) "fjoin_ite" ppSpace colGt term : grind
syntax (name := grindFjoinIteNamed) "fjoin_ite" ppSpace "(" &"P" " := " term ")" : grind
syntax (name := tacFjoinIte) "fjoin_ite" ppSpace colGt term : tactic
syntax (name := tacFjoinIteNamed) "fjoin_ite" ppSpace "(" &"P" " := " term ")" : tactic

syntax (name := grindFjoin0) "fjoin0" ppSpace colGt term : grind
syntax (name := tacFjoin0) "fjoin0" ppSpace colGt term : tactic

syntax (name := grindFjoin0Bang) "fjoin0!" ppSpace colGt term : grind
syntax (name := tacFjoin0Bang) "fjoin0!" ppSpace colGt term : tactic

syntax (name := grindFjoin0Same) "fjoin0_same" (ppSpace colGt term)? : grind
syntax (name := grindFjoin0SameNamed) "fjoin0_same" ppSpace "(" &"P" " := " term ")" : grind
syntax (name := tacFjoin0Same) "fjoin0_same" (ppSpace colGt term)? : tactic
syntax (name := tacFjoin0SameNamed) "fjoin0_same" ppSpace "(" &"P" " := " term ")" : tactic

syntax (name := grindFjoin2) "fjoin2" ppSpace colGt term:max ppSpace colGt term : grind
syntax (name := tacFjoin2) "fjoin2" ppSpace colGt term:max ppSpace colGt term : tactic

syntax (name := grindFjoinSeq) "fjoin_seq" ppSpace colGt term:max ppSpace colGt term : grind
syntax (name := tacFjoinSeq) "fjoin_seq" ppSpace colGt term:max ppSpace colGt term : tactic

syntax (name := grindFjoinState) "fjoin_state"
  ppSpace "(" &"proj" " := " term ")" ppSpace "(" &"inv" " := " term ")" : grind
syntax (name := tacFjoinState) "fjoin_state"
  ppSpace "(" &"proj" " := " term ")" ppSpace "(" &"inv" " := " term ")" : tactic

syntax (name := grindFjoinStateBang) "fjoin_state!"
  ppSpace "(" &"proj" " := " term ")" ppSpace "(" &"inv" " := " term ")" : grind
syntax (name := tacFjoinStateBang) "fjoin_state!"
  ppSpace "(" &"proj" " := " term ")" ppSpace "(" &"inv" " := " term ")" : tactic

syntax (name := grindFjump) "fjump" (ppSpace "(" &"st" " := " term ")")? : grind
syntax (name := tacFjump) "fjump" (ppSpace "(" &"st" " := " term ")")? : tactic

syntax (name := grindFjumps) "fjumps" : grind
syntax (name := tacFjumps) "fjumps" : tactic

syntax (name := grindPeelBlocks) "peel_blocks" : grind
syntax (name := tacPeelBlocks) "peel_blocks" : tactic

end

meta section

open Lean Elab Meta Tactic
open Lean.Elab.Tactic.Grind (GrindTactic GrindTacticM)
open LeanQbe.T

private def isWpAstHead (e : Lean.Expr) : Bool :=
  let fn := e.getAppFn
  fn.isConstOf ``LeanQbe.T.Expr.let_ || fn.isConstOf ``LeanQbe.T.Expr.load ||
  fn.isConstOf ``LeanQbe.T.Expr.store || fn.isConstOf ``LeanQbe.T.Expr.jnz ||
  fn.isConstOf ``LeanQbe.T.Expr.jump || fn.isConstOf ``LeanQbe.T.Expr.call ||
  fn.isConstOf ``LeanQbe.T.Expr.group || fn.isConstOf ``LeanQbe.T.Expr.ret ||
  fn.isConstOf ``LeanQbe.T.Expr.hlt || fn.isConstOf ``LeanQbe.T.Expr.exit

/-- Reduce ONLY outer `Blocks.get`/beta/zeta/proj spine until an `Expr.*` head is reached.
    Never walks inside `Expr.*` continuations! -/
private partial def peelWpHead (e : Lean.Expr) (fuel : Nat := 64) : MetaM Lean.Expr := do
  if fuel == 0 then return e
  let e1 := (FC.HeadCore.peelBlocksGet e).headBeta
  if isWpAstHead e1 then return e1
  let e2 ← withReducible (whnf e1)
  if e2 != e1 then peelWpHead e2 (fuel - 1) else return e1

private def dsimpSmallTerm (e : Lean.Expr) : Sym.SymM Lean.Expr := do
  Sym.dsimp (← Sym.shareCommonWithoutChecks (← Sym.foldProjs e))
    (methods := { pre := Sym.DSimp.beta
                  post := Sym.DSimp.beta >> Sym.DSimp.dsimpProj >> Sym.DSimp.dsimpMatch })
    (config := { maxSteps := 10000 })

private def dsimpGoalWpExpr (m : MVarId) : Sym.SymM MVarId := m.withContext do
  let ty0 ← instantiateMVars (← m.getType)
  let ty := ty0.cleanupAnnotations
  unless ty.isAppOfArity ``LeanQbe.T.wp 6 do return m
  let e0 := ty.getArg! 4
  let e1 ← peelWpHead e0
  -- Only normalize the tiny label + args tuple of a head `.jump`, never continuation bodies!
  let e2 ← if e1.isAppOfArity ``LeanQbe.T.Expr.jump 6 then
    let args := e1.getAppArgs
    let lbl' ← dsimpSmallTerm args[4]!
    let tup' ← dsimpSmallTerm args[5]!
    pure (mkAppN e1.getAppFn ((args.set! 4 lbl').set! 5 tup'))
  else pure e1
  if e2 != e0 || ty != ty0 then
    m.replaceTargetDefEq (mkAppN ty.getAppFn (ty.getAppArgs.set! 4 e2))
  else return m

private def valBitsStep : Sym.DSimp.DSimproc := fun e => do
  if e.isAppOfArity ``LeanQbe.T.Val 1 && !e.appArg!.hasLooseBVars then
    let t ← withReducible (whnf e.appArg!)
    if t.isAppOfArity ``LeanQbe.T.Ty.bits 1 then
      let bv ← Sym.shareCommonWithoutChecks (mkApp (mkConst ``BitVec) t.appArg!)
      return .step bv (done := true)
  return .rfl

private def dsimpNewDecls (m : MVarId) (parent : LocalContext) : Sym.SymM MVarId :=
  m.withContext do
    let methods : Sym.DSimp.Methods := {
      pre := Sym.DSimp.zeta >> Sym.DSimp.beta
      post := Sym.DSimp.beta >> Sym.DSimp.zeta >> Sym.DSimp.dsimpProj >>
        Sym.DSimp.dsimpMatch >> valBitsStep
    }
    let mut cur := m
    for d in (← cur.getDecl).lctx do
      if d.isImplementationDetail || parent.contains d.fvarId || d.isLet then continue
      let ty0 ← instantiateMVars d.type
      if ty0.isAppOfArity ``LeanQbe.T.wp 6 then continue
      let shared ← Sym.shareCommonWithoutChecks (← Sym.foldProjs ty0)
      let ty1 ← Sym.dsimp shared (methods := methods) (config := { maxSteps := 20000 })
      if ty1 != ty0 then
        cur ← cur.replaceLocalDeclDefEq d.fvarId ty1
    return cur

private def exposeGroupGoal (m : MVarId) : MetaM (MVarId × Array Lean.Expr × Lean.Expr) :=
  m.withContext do
    let some (wpArgs, e) ← FC.C0Stepper.wpHead? m | throwError "expected a `wp` goal"
    let mut e' ← if e.isAppOfArity ``LeanQbe.T.loop1 6 then
        match ← withDefault (unfoldDefinition? e) with | some u => pure u | none => pure e
      else pure e
    unless e'.isAppOfArity ``LeanQbe.T.Expr.group 6 do
      let eUnf := FC.HeadCore.peelBlocksGet (← withDefault (whnf e'))
      if eUnf.isAppOfArity ``LeanQbe.T.Expr.group 6 then
        e' := eUnf
    unless e'.isAppOfArity ``LeanQbe.T.Expr.group 6 do
      throwError "expected `Expr.group` at `wp` head, got{indentExpr e'}"
    return (← m.replaceTargetDefEq (mkAppN (mkConst ``LeanQbe.T.wp) (wpArgs.set! 4 e')), wpArgs, e')

private def extractGroupSingleSigTs? (grpExpr : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let sig ← whnfR (grpExpr.getArg! 3)
  unless sig.isAppOfArity ``List.cons 3 do return none
  let tl ← whnfR (sig.getArg! 2)
  unless tl.isAppOfArity ``List.nil 1 do return none
  return some (sig.getArg! 1)

private def extractNestedBreakSigTs? (grpExpr : Lean.Expr) :
    MetaM (Option (Lean.Expr × Lean.Expr)) := do
  let some brkTs ← extractGroupSingleSigTs? grpExpr | return none
  let entry := grpExpr.getArg! 5
  let lpTs? ← lambdaTelescope entry fun xs body => do
    if xs.isEmpty then return none
    let b ← whnfR body
    unless b.isAppOfArity ``LeanQbe.T.Expr.group 6 do return none
    let ts ← extractGroupSingleSigTs? b
    match ts with
    | some t => return if t.containsFVar xs[0]!.fvarId! then none else some t
    | none => return none
  let some lpTs := lpTs? | return none
  return some (brkTs, lpTs)

private def mkTupValTy (ts : Lean.Expr) : Lean.Expr :=
  mkApp3 (mkConst ``LeanQbe.T.Tup) (mkConst ``LeanQbe.T.Ty) (mkConst ``LeanQbe.T.Val) ts

private def mkMem64Ty : Lean.Expr :=
  mkApp (mkConst ``Mem) (mkNatLit 64)

private partial def collectTuplePatternNames (stx : Syntax) (acc : Array Name := #[]) :
    Array Name :=
  match stx with
  | .ident _ _ val _ =>
    if val.isAnonymous || val == `Unit.unit || val == `PUnit.unit then acc else acc.push val
  | .node _ k args =>
    if k == ``Lean.Parser.Term.hole then acc.push `_
    else if k == ``Lean.Parser.Term.typeAscription then
      if args.size ≥ 2 then collectTuplePatternNames args[1]! acc else acc
    else
      args.foldl (fun a s => collectTuplePatternNames s a) acc
  | _ => acc

private partial def unwrapParenStx (s : Syntax) : Syntax :=
  if s.getKind == ``Lean.Parser.Term.paren && s.getNumArgs ≥ 2 then
    unwrapParenStx s[1]
  else s

private def extractFirstBinderTupleNames (termStx : TSyntax `term) : Array Name :=
  let raw := unwrapParenStx termStx.raw
  if raw.getKind == ``Lean.Parser.Term.fun then
    let funBody := raw[1]
    if funBody.getNumArgs ≥ 1 then
      let binders := funBody[0]
      if binders.getNumArgs ≥ 1 then
        let b0 := binders[0]
        let k0 := b0.getKind
        if k0 == ``Lean.Parser.Term.ident || k0 == ``Lean.Parser.Term.hole ||
            k0 == ``Lean.Parser.Term.binderIdent || k0 == ``Lean.Parser.Term.explicitBinder then
          #[]
        else
          collectTuplePatternNames b0
      else #[]
    else #[]
  else #[]

private partial def destructTupFVar (m : MVarId) (xsFv : FVarId) (ts : Lean.Expr)
    (names : Array Name) (idx : Nat := 0) : MetaM MVarId := m.withContext do
  let ts ← whnfR ts
  if ts.isAppOfArity ``List.nil 1 then
    let #[sg] ← m.cases xsFv | return m
    return sg.mvarId
  if ts.isAppOfArity ``List.cons 3 then
    let hdName := names.getD idx `_
    let #[sg] ← m.cases xsFv #[{ varNames := [hdName, `xs_tl] }] | return m
    if sg.fields.size ≥ 2 then
      if let .fvar tlFv := sg.fields[1]! then
        return ← destructTupFVar sg.mvarId tlFv (ts.getArg! 2) names (idx + 1)
    return sg.mvarId
  return m

private def trySubstMemEqFVar (m : MVarId) (parent : LocalContext) (mlId eqId : FVarId) :
    MetaM (Option MVarId) := m.withContext do
  if parent.contains mlId then return none
  let some eqDecl := (← getLCtx).find? eqId | return none
  let ty ← instantiateMVars eqDecl.type
  let some (_, lhs, rhs) := ty.eq? | return none
  let lhs := lhs.consumeMData
  let rhs := rhs.consumeMData
  let symm? :=
    if lhs == .fvar mlId && !rhs.containsFVar mlId then some false
    else if rhs == .fvar mlId && !lhs.containsFVar mlId then some true
    else none
  let some symm := symm? | return none
  let saved ← saveState
  try
    let (_, m') ← substCore m eqId (symm := symm)
    let d' ← m'.getDecl
    let ok := parent.foldl (fun acc x => acc && d'.lctx.contains x.fvarId) true
    if ok then return some m'
    restoreState saved
    return none
  catch _ =>
    restoreState saved
    return none

/-- If `hInvId` in `m` is `ml = e`, `e = ml`, `(ml = e) ∧ Rest`, or `Rest ∧ (ml = e)` for a fresh
memory binder `mlId` (not in `parent`), split & `subst` `mlId` away while preserving `parent`. -/
private def autoSubstNewMem (m : MVarId) (parent : LocalContext) (mlId hInvId : FVarId) :
    MetaM MVarId := m.withContext do
  if parent.contains mlId then return m
  let some decl := (← getLCtx).find? hInvId | return m
  let ty ← whnfR (← instantiateMVars decl.type)
  if ty.eq?.isSome then
    if let some m' ← trySubstMemEqFVar m parent mlId hInvId then
      return m'
    return m
  if ty.isAppOfArity ``And 2 then
    let cL ← whnfR (ty.getArg! 0)
    let cR ← whnfR (ty.getArg! 1)
    let matchesMl (c : Lean.Expr) : Bool :=
      match c.eq? with
      | some (_, l, r) =>
        let l := l.consumeMData; let r := r.consumeMData
        (l == .fvar mlId && !r.containsFVar mlId) || (r == .fvar mlId && !l.containsFVar mlId)
      | none => false
    if matchesMl cL then
      let saved ← Meta.saveState
      let #[sg] ← m.cases hInvId | do saved.restore; return m
      if sg.fields.size ≥ 1 then
        if let .fvar eqId := sg.fields[0]! then
          if let some m' ← trySubstMemEqFVar sg.mvarId parent mlId eqId then
            return m'
      saved.restore
    else if matchesMl cR then
      let saved ← Meta.saveState
      let #[sg] ← m.cases hInvId | do saved.restore; return m
      if sg.fields.size ≥ 2 then
        if let .fvar eqId := sg.fields[1]! then
          if let some m' ← trySubstMemEqFVar sg.mvarId parent mlId eqId then
            return m'
      saved.restore
  return m

private partial def splitSepAtomsList (e : Lean.Expr) (acc : Array Lean.Expr := #[]) :
    Array Lean.Expr :=
  let e := e.consumeMData
  if e.getAppFn.isConstOf ``Std.ExtHashMap.sep && e.getAppNumArgs ≥ 2 then
    splitSepAtomsList e.appArg! (splitSepAtomsList e.appFn!.appArg! acc)
  else if e.getAppFn.isConstOf ``Std.ExtHashMap.emp then acc
  else acc.push e

private def mkSepTree (atoms : Array Lean.Expr) : Lean.Expr :=
  if atoms.isEmpty then mkConst ``Std.ExtHashMap.emp
  else
    let rec go (i : Nat) : Lean.Expr :=
      if _ : i + 1 < atoms.size then
        mkApp2 (mkConst ``Std.ExtHashMap.sep) atoms[i]! (go (i + 1))
      else atoms[i]!
    termination_by atoms.size - i
    go 0

private def unfoldMemPredOnce (e0 : Lean.Expr) : MetaM Lean.Expr := do
  let e := e0.consumeMData.headBeta
  let some fn := e.getAppFn.constName? | return e
  let env ← getEnv
  if fn == ``Std.ExtHashMap.sep || fn == ``Std.ExtHashMap.emp || fn == ``Eq ||
      fn == `LeanQbe.T.bytes || fn == `LeanQbe.T.region ||
      fn == `LeanQbe.T.cell || fn == `LeanQbe.T.cell64 ||
      fn == `LeanQbe.T.array || fn == `LeanQbe.T.array64 ||
      !(FC.frameProcExt.getEntries env fn).isEmpty ||
      !(FC.targetProcExt.getEntries env fn).isEmpty then
    return e
  let some unf ← withDefault (unfoldDefinition? e) | return e
  let unf := unf.cleanupAnnotations.headBeta
  match unf with
  | .lam _ _ (.app f (.bvar 0)) _ => return if !f.hasLooseBVar 0 then f else unf
  | _ => return unf

private def sepAtomMatches (stFVar : Lean.Expr) (ma a : Lean.Expr) : MetaM Bool := do
  let ma := ma.consumeMData
  let a := a.consumeMData
  if ← withNewMCtxDepth (withReducible (isDefEq a ma)) then
    return true
  let some mHead := ma.getAppFn.constName? | return false
  let some aHead := a.getAppFn.constName? | return false
  if mHead != aHead then return false
  let mArgs := ma.getAppArgs
  let aArgs := a.getAppArgs
  if mArgs.size != aArgs.size then return false
  if mHead == `LeanQbe.T.bytes || mHead == `LeanQbe.T.region ||
      mHead == `LeanQbe.T.array64 || mHead == `LeanQbe.T.cell64 then
    if mArgs.size ≥ 1 && !mArgs[0]!.containsFVar stFVar.fvarId! then
      return ← withNewMCtxDepth (isDefEq aArgs[0]! mArgs[0]!)
  else if mHead == `LeanQbe.T.array || mHead == `LeanQbe.T.cell then
    if mArgs.size ≥ 3 && !mArgs[2]!.containsFVar stFVar.fvarId! then
      return ← withNewMCtxDepth (isDefEq aArgs[2]! mArgs[2]!)
  else if !(FC.frameProcExt.getEntries (← getEnv) mHead).isEmpty then
    return true
  return !ma.containsFVar stFVar.fvarId!

private def inferLoopFrame (g : Meta.Grind.Goal) (root : MVarId) (mExpr : Lean.Expr)
    (projStx memStx : TSyntax `term) : GrindTacticM Lean.Expr := do
  let saved ← saveState
  let (memPred, memPredWithSt) ← root.withContext do
    let proj ← instantiateMVars (← Term.elabTerm projStx none)
    let .forallE _ αTy _ _ ← whnf (← inferType proj) | throwError "fwhile: bad `proj`"
    let memTy := Lean.Expr.forallE `m mkMem64Ty (.sort .zero) .default
    let m ← Term.elabTerm memStx (some (Lean.Expr.forallE `st αTy memTy .default))
    Term.synthesizeSyntheticMVarsNoPostponing
    let m ← instantiateMVars m
    pure (m, αTy)
  try
    let rPredTy := Lean.Expr.forallE `m mkMem64Ty (.sort .zero) .default
    let rMv ← root.withContext (mkFreshExprMVar (some rPredTy))
    let stMv ← root.withContext (mkFreshExprMVar (some memPredWithSt))
    let goalTy := mkApp (mkApp2 (mkConst ``Std.ExtHashMap.sep)
      (mkApp memPred stMv).headBeta rMv) mExpr
    let probeMv ← root.withContext (mkFreshExprSyntheticOpaqueMVar goalTy)
    let res ← FC.runFrame [probeMv.mvarId!] g {}
    if res.isEmpty then
      let rVal ← root.withContext (instantiateMVars rMv)
      if !rVal.hasExprMVar then restoreState saved; return rVal
    restoreState saved
  catch _ => restoreState saved
  root.withContext do
    let memAtoms ← lambdaTelescope memPred fun xs b => do
      let bUnf ← unfoldMemPredOnce b
      let stFv := xs.back?.getD (mkConst ``Unit.unit)
      pure (splitSepAtomsList bUnf, stFv)
    let (mAtoms, stFv) := memAtoms
    for d in (← getLCtx) do
      if d.isImplementationDetail then continue
      let some (pred, hm) ← FC.spatialView? (← instantiateMVars d.type) | continue
      unless hm == mExpr || (← withNewMCtxDepth (isDefEq hm mExpr)) do continue
      let predUnf ← unfoldMemPredOnce pred
      let atoms := splitSepAtomsList predUnf
      let mut used : Array Bool := Array.replicate atoms.size false
      let mut matched := 0
      for ma in mAtoms do
        for i in [:atoms.size] do
          if used[i]! then continue
          if ← sepAtomMatches stFv ma atoms[i]! then
            used := used.set! i true
            matched := matched + 1
            break
      if matched > 0 then
        let mut rem : Array Lean.Expr := #[]
        for i in [:atoms.size] do
          unless used[i]! do rem := rem.push atoms[i]!
        return mkSepTree rem
    throwError "fwhile: could not infer frame `R` from context; pass `(R := ...)`"

private def introAndPeel (m : MVarId) (n : Nat) : Sym.SymM MVarId := do
  let (_, m') ← m.introN n
  dsimpGoalWpExpr m'

private def introEntry (m : MVarId) (n : Nat) : Sym.SymM MVarId :=
  introAndPeel m n

private def resolveRStx (g : Meta.Grind.Goal) (mGrp : MVarId) (mExpr : Lean.Expr)
    (projStx memStx : TSyntax `term) (rStx? : Option (TSyntax `term)) :
    GrindTacticM (TSyntax `term) := do
  match rStx? with
  | some rs => return rs
  | none =>
    let rExpr ← inferLoopFrame g mGrp mExpr projStx memStx
    mGrp.withContext (Term.exprToSyntax rExpr)

private partial def firstIdentInSyntax? (stx : Syntax) : Option Name :=
  match stx with
  | .ident _ _ val _ =>
    if val.isAnonymous || val == `Unit.unit || val == `PUnit.unit then none else some val
  | .node _ k args =>
    if k == ``Lean.Parser.Term.typeAscription then
      if args.size ≥ 1 then firstIdentInSyntax? args[0]! else none
    else if k == ``Lean.Parser.Term.explicitBinder || k == ``Lean.Parser.Term.implicitBinder then
      if args.size ≥ 2 then firstIdentInSyntax? args[1]! else none
    else
      args.foldl (fun acc s => acc.orElse (fun _ => firstIdentInSyntax? s)) none
  | _ => none

private def extractFirstLambdaBinderIdent? (termStx : TSyntax `term) : Option Name :=
  let raw := unwrapParenStx termStx.raw
  if raw.getKind == ``Lean.Parser.Term.fun then
    let funBody := raw[1]
    if funBody.getNumArgs ≥ 1 then
      let binders := funBody[0]
      if binders.getNumArgs ≥ 1 then
        let b0 := binders[0]
        let k0 := b0.getKind
        if k0 == ``Lean.Parser.Term.tuple || k0 == ``Lean.Parser.Term.anonymousCtor then
          none
        else
          firstIdentInSyntax? b0
      else none
    else none
  else none

private def elabTermTry? (stx : TSyntax `term) (expectedTy? : Option Lean.Expr) :
    TermElabM (Option Lean.Expr) := do
  let s ← saveState
  let initMsgs ← Core.getMessageLog
  Core.resetMessageLog
  try
    let e ← Term.withoutErrToSorry do
      let e0 ← Term.elabTermEnsuringType stx expectedTy?
      Term.synthesizeSyntheticMVarsNoPostponing
      instantiateMVars e0
    let hasErr := (← Core.getMessageLog).hasErrors
    Core.setMessageLog initMsgs
    if e.hasSyntheticSorry || hasErr then
      restoreState s
      return none
    return some e
  catch _ =>
    Core.setMessageLog initMsgs
    restoreState s
    return none

/-- Resolve an optional projection syntax `(proj : α → Tup Val ts)` purely syntactically (zero
`exprToSyntax` round-tripping). Returns `(projSyntax, isIdentityTuple)`. -/
private def resolveStateProjStx (αTy ts : Lean.Expr) (projStx? : Option (TSyntax `term)) :
    TermElabM (TSyntax `term × Bool) := do
  let tupTy := mkTupValTy ts
  let tsW ← whnfR ts
  match projStx? with
  | none =>
    if tsW.isAppOfArity ``List.nil 1 then
      return (← `(term| fun _ => ()), false)
    if ← withNewMCtxDepth (isDefEq αTy tupTy) then
      return (← `(term| fun xs => xs), true)
    throwError "expected `(proj := ...)` for non-tuple state type `{αTy}`"
  | some pStx =>
    if (← elabTermTry? pStx (some (Lean.Expr.forallE `st αTy tupTy .default))).isSome then
      return (pStx, false)
    if tsW.isAppOfArity ``List.cons 3 && (← whnfR (tsW.getArg! 2)).isAppOfArity ``List.nil 1 then
      let valT := mkApp (mkConst ``LeanQbe.T.Val) (tsW.getArg! 1)
      if (← elabTermTry? pStx (some (Lean.Expr.forallE `st αTy valT .default))).isSome then
        return (← `(term| fun st => ($pStx st, ())), false)
    return (pStx, false)

private partial def etaExpandStructOrProdMVar (mv : MVarId) (fuel : Nat := 3) : MetaM Unit := do
  if fuel == 0 || (← mv.isAssigned) then return
  let ty ← whnf (← instantiateMVars (← mv.getType))
  let .const sName lvls := ty.getAppFn | return
  if sName == ``BitVec || sName == ``Fin || sName == ``UInt8 || sName == ``UInt16 ||
      sName == ``UInt32 || sName == ``UInt64 || sName == ``USize ||
      sName == ``Std.ExtHashMap || sName == ``Array || sName == ``ByteArray then
    return
  let env ← getEnv
  unless isStructure env sName && !isClass env sName do return
  let ctor := getStructureCtor env sName
  let ctorVal ← getConstInfoCtor ctor.name
  if ctorVal.numFields == 0 || ctorVal.numFields > 16 then return
  let params := ty.getAppArgs.take ctorVal.numParams
  let ctorFn := mkAppN (mkConst ctor.name lvls) params
  let mut curTy ← inferType ctorFn
  let mut fArgs : Array Lean.Expr := #[]
  let mut subMVs : Array MVarId := #[]
  for _ in [:ctorVal.numFields] do
    curTy ← whnf curTy
    let .forallE n d b _ := curTy | return
    let fv ← mkFreshExprMVar d .natural n
    fArgs := fArgs.push fv
    subMVs := subMVs.push fv.mvarId!
    curTy := b.instantiate1 fv
  if ← isDefEq (mkMVar mv) (mkAppN ctorFn fArgs) then
    for sm in subMVs do
      etaExpandStructOrProdMVar sm (fuel - 1)

private partial def collectAndConjuncts (e : Lean.Expr) (acc : Array Lean.Expr := #[]) :
    Array Lean.Expr :=
  let e := e.consumeMData
  if e.isAppOfArity ``And 2 then
    collectAndConjuncts e.appArg! (collectAndConjuncts e.appFn!.appArg! acc)
  else acc.push e

private def matchSpatialAtomArgs (ta sa : Lean.Expr) : MetaM Bool := do
  let ta := ta.consumeMData
  let sa := sa.consumeMData
  let some tHead := ta.getAppFn.constName? | return false
  let some sHead := sa.getAppFn.constName? | return false
  if tHead != sHead then return false
  let tArgs := ta.getAppArgs
  let sArgs := sa.getAppArgs
  if tArgs.size != sArgs.size then return false
  for k in [:tArgs.size] do
    unless ← withDefault (isDefEq tArgs[k]! sArgs[k]!) do
      return false
  return true

private def probeSpatialAtomArgs (ta sa : Lean.Expr) : MetaM Bool := do
  let s ← saveState
  let ok ← matchSpatialAtomArgs ta sa
  restoreState s
  return ok

private def unifySpatialAtomsOnMem (mTarget : Lean.Expr) (propMVars : Array MVarId) :
    MetaM Unit := do
  let mut srcAtoms : Array Lean.Expr := #[]
  for d in (← getLCtx) do
    if d.isImplementationDetail || d.isAuxDecl then continue
    let dTy ← instantiateMVars d.type
    let some (pred, hm) ← FC.spatialView? dTy | continue
    unless hm == mTarget || (← do
        let s ← saveState; let ok ← withDefault (isDefEq hm mTarget); restoreState s; pure ok) do
      continue
    let predU ← unfoldMemPredOnce pred
    srcAtoms := srcAtoms ++ splitSepAtomsList predU
  if srcAtoms.isEmpty then return
  for pmv in propMVars do
    if ← pmv.isAssigned then continue
    let pTy := (← instantiateMVars (← pmv.getType)).headBeta
    for c0 in collectAndConjuncts pTy do
      let c ← instantiateMVars c0
      let some (tPred, tm) ← FC.spatialView? c | continue
      unless tm == mTarget || (← do
          let s ← saveState; let ok ← withDefault (isDefEq tm mTarget); restoreState s; pure ok) do
        continue
      let tPredU ← unfoldMemPredOnce tPred
      for ta0 in splitSepAtomsList tPredU do
        let ta ← instantiateMVars ta0
        unless ta.hasExprMVar do continue
        let mut hit? : Option Lean.Expr := none
        let mut ambig := false
        for sa in srcAtoms do
          if ← probeSpatialAtomArgs ta sa then
            if hit?.isSome then ambig := true; break
            hit? := some sa
        if !ambig then
          if let some sa := hit? then
            let s ← saveState
            unless ← matchSpatialAtomArgs ta sa do
              restoreState s

private def fjumpCoreWithOpts (root : MVarId) (stStx? : Option (TSyntax `term)) :
    Sym.SymM (Option (List MVarId)) := root.withContext do
  let mut cur := root
  if let some (wpArgs, e) ← FC.C0Stepper.wpHead? cur then
    if e.isAppOfArity ``LeanQbe.T.Expr.jump 6 then
      let lblE := FC.Head.reduceSmall (e.getArg! 4)
      let vsRaw := mkApp2 (mkConst ``LeanQbe.T.vals) (e.getArg! 3) (e.getArg! 5)
      let vsE := FC.Head.reduceSmall vsRaw
      cur ← cur.replaceTargetDefEq (mkApp2 lblE vsE wpArgs[5]!)
  let curTy0 ← instantiateMVars (← cur.getType)
  let candDecl? : Option LocalDecl ← do
    let .fvar jId := curTy0.getAppFn | pure none
    let mut cands : Array LocalDecl := #[]
    for d in (← getLCtx) do
      if d.isImplementationDetail then continue
      if (← forallTelescopeReducing d.type fun _ c => pure c).getAppFn == .fvar jId then
        cands := cands.push d
    match cands with
    | #[d] => pure (some d)
    | _ => pure none
  let pfInfo? ← match stStx? with
    | none => pure (some (none : Option Lean.Expr))
    | some stTerm =>
      let some d := candDecl? | return none
      let .forallE _ αTy _ _ ← whnf d.type | return none
      let stVal? ← Term.TermElabM.run' do
        let tryElab (noPostpone : Bool) : TermElabM (Option Lean.Expr) := do
          let s ← saveState
          let initMsgs ← Core.getMessageLog
          Core.resetMessageLog
          try
            let e ← Term.withoutErrToSorry do
              let e0 ← Term.elabTermEnsuringType stTerm (some αTy)
              if noPostpone then Term.synthesizeSyntheticMVarsNoPostponing
              else Term.synthesizeSyntheticMVars (postpone := .partial)
              instantiateMVars e0
            let hasErr := (← Core.getMessageLog).hasErrors
            Core.setMessageLog initMsgs
            if e.hasSyntheticSorry || hasErr then
              restoreState s; return none
            for mv in (← getMVarsNoDelayed e) do
              unless ← mv.isAssigned do
                match (← mv.getDecl).kind with
                | .syntheticOpaque => restoreState s; return none
                | .synthetic => mv.setKind .natural
                | .natural => pure ()
            return some e
          catch _ =>
            Core.setMessageLog initMsgs
            restoreState s
            return none
        match ← tryElab true with
        | some e => return some e
        | none => tryElab false
      let some stVal := stVal? | return none
      pure (some (some (mkApp d.toExpr stVal)))
  let some pf? := pfInfo? | return none
  if let some gs ← FC.C0Stepper.applyJoinHypWith? cur pf? true then
    return some gs
  -- Atom-aware ghost unification + non-defeq tuple equality fallback
  let dsimpNoZeta : Sym.DSimp.Methods := {
    pre := Sym.DSimp.beta
    post := Sym.DSimp.beta >> Sym.DSimp.dsimpProj >> Sym.DSimp.dsimpMatch
  }
  let cleanGoals (gs : List MVarId) : Sym.SymM (List MVarId) :=
    gs.mapM fun g => g.withContext do
      let t ← instantiateMVars (← g.getType)
      let t' ← Sym.dsimp (← Sym.shareCommonWithoutChecks t) (methods := dsimpNoZeta)
      if t' != t then g.replaceTargetDefEq t' else pure g
  let some basePf := pf?.orElse (fun _ => candDecl?.map (·.toExpr)) | return none
  let saved ← Meta.saveState
  try
    let curTy ← instantiateMVars (← cur.getType)
    if curTy.getAppNumArgs == 2 then
      let pfTy ← instantiateMVars (← inferType basePf)
      let (mvars, _, concl) ← forallMetaTelescopeReducing pfTy
      let mut allMVs : Array MVarId := mvars.map (·.mvarId!)
      for mv in (← getMVarsNoDelayed basePf) do
        unless allMVs.contains mv do allMVs := allMVs.push mv
      for mv in allMVs do
        unless ← mv.isAssigned do
          let mTy ← instantiateMVars (← mv.getType)
          unless ← isProp mTy do
            etaExpandStructOrProdMVar mv
      if concl.getAppNumArgs == 2 && concl.getAppFn == curTy.getAppFn then
        let mArg := curTy.getArg! 1
        if ← withDefault (isDefEq (concl.getArg! 1) mArg) then
          let lhs := curTy.getArg! 0
          let defEqArgs ← do
            let sA ← Meta.saveState
            if ← withDefault (isDefEq (concl.getArg! 0) lhs) then pure true
            else sA.restore; pure false
          let mut propMVs : Array MVarId := #[]
          for mv in allMVs do
            unless ← mv.isAssigned do
              if ← isProp (← instantiateMVars (← mv.getType)) then
                propMVs := propMVs.push mv
          unifySpatialAtomsOnMem mArg propMVs
          let rhs ← instantiateMVars (concl.getArg! 0)
          if defEqArgs then
            cur.assign (mkAppN basePf mvars)
            let mut out : List MVarId := []
            for mv in mvars do
              unless ← mv.mvarId!.isAssigned do
                out := out ++ [mv.mvarId!]
            let allResolved ← out.allM fun g => g.withContext do
              let gTy ← instantiateMVars (← g.getType)
              if !(← isProp gTy) then return false
              let rem ← getMVarsNoDelayed gTy
              rem.allM fun rmv => return (← rmv.isAssigned) || (← isProp (← rmv.getType))
            if allResolved then
              return some (← cleanGoals out)
          else if !rhs.hasExprMVar then
            let eqTy ← mkEq lhs rhs
            let eqMv ← mkFreshExprSyntheticOpaqueMVar eqTy
            let jFn := curTy.getAppFn
            let motive ← withLocalDeclD `x (← inferType lhs) fun x =>
              mkLambdaFVars #[x] (mkApp2 jFn x mArg)
            let propEq ← mkCongrArg motive (← mkEqSymm eqMv)
            let contPf ← mkEqMP propEq (mkAppN basePf mvars)
            cur.assign contPf
            let mut eqClosed := false
            let sEq ← Meta.saveState
            try
              let gsEq ← Term.TermElabM.run' <| Tactic.run eqMv.mvarId! do
                evalTactic (← `(tactic|
                  first
                  | rfl
                  | decide
                  | (dsimp only; simp only [Prod.mk.injEq, and_true];
                     repeat' apply And.intro
                     all_goals ((try apply BitVec.eq_of_toNat_eq); bv_omega))
                  | grind))
              if gsEq.isEmpty then eqClosed := true else sEq.restore
            catch _ => sEq.restore
            let mut out : List MVarId := if eqClosed then [] else [eqMv.mvarId!]
            for mv in mvars do
              unless ← mv.mvarId!.isAssigned do
                out := out ++ [mv.mvarId!]
            let allResolved ← out.allM fun g => g.withContext do
              let gTy ← instantiateMVars (← g.getType)
              if !(← isProp gTy) then return false
              let rem ← getMVarsNoDelayed gTy
              rem.allM fun rmv => return (← rmv.isAssigned) || (← isProp (← rmv.getType))
            if allResolved then
              return some (← cleanGoals out)
    saved.restore
  catch _ =>
    saved.restore
  return none

private def fjumpCore (root : MVarId) (stStx? : Option (TSyntax `term)) :
    GrindTacticM (List MVarId) := do
  let some gs ← Elab.Tactic.Grind.liftGrindM (fjumpCoreWithOpts root stStx?)
    | throwError "fjump: unresolved state parameter or missing join hypothesis; pass `(st := ...)`"
  return gs

/-- If `m` is a leaf `wp Γ Q X (Expr.jump J args) ml` goal and `fjump` resolves all ghost state
uniquely, step `m` to its resulting pure VCs (possibly `[]`); otherwise keep `[m]`. -/
private def tryAutoFjumpLeaf (m : MVarId) : Sym.SymM (List MVarId) := m.withContext do
  let some (_, e) ← FC.C0Stepper.wpHead? m | return [m]
  unless e.isAppOfArity ``LeanQbe.T.Expr.jump 6 do return [m]
  let saved ← Meta.saveState
  if let some gs ← fjumpCoreWithOpts m none then
    return gs
  saved.restore
  return [m]

private def floopInvCore (parent : LocalContext) (root : MVarId)
    (invStx muStx : TSyntax `term) : GrindTacticM (List MVarId) := do
  let (mGrp, _, grpE) ← root.withContext (exposeGroupGoal root)
  let some ts ← mGrp.withContext (extractGroupSingleSigTs? grpE)
    | throwError "floop_inv: expected 1-block `Expr.group (sig := [ts])`"
  let names := extractFirstBinderTupleNames invStx
  mGrp.withContext do
    let tupTy := mkTupValTy ts
    let memTy := mkMem64Ty
    let propTy := Lean.Expr.sort .zero
    let natTy := mkConst ``Nat
    let inv2Ty := Lean.Expr.forallE `xs tupTy (Lean.Expr.forallE `m memTy propTy .default) .default
    let inv1Ty := Lean.Expr.forallE `xs tupTy propTy .default
    let mu1Ty := Lean.Expr.forallE `xs tupTy natTy .default
    let hasInv2 := (← elabTermTry? invStx (some inv2Ty)).isSome
    let hasInv1 ← if hasInv2 then pure false else pure (← elabTermTry? invStx (some inv1Ty)).isSome
    let hasMu1 := (← elabTermTry? muStx (some mu1Ty)).isSome
    if !hasInv2 && hasInv1 then
      let tac ← if hasMu1 then
          `(tactic| refine _root_.LeanQbe.T.FC.Ext.wp_loop_inv_same $invStx $muStx ?_ ?_)
        else
          `(tactic| refine _root_.LeanQbe.T.FC.Ext.wp_loop_inv_same2 $invStx $muStx ?_ ?_)
      let [gE, gB] ← Tactic.run mGrp (evalTactic tac)
        | throwError "floop_inv: unexpected subgoals"
      Elab.Tactic.Grind.liftGrindM do
        let gE' ← introAndPeel gE 2
        let (bFvs, gB1) ← gB.introN 2
        let gB2 ← destructTupFVar gB1 bFvs[1]! ts names
        let (_, gB3) ← gB2.introN 2
        let gB4 ← dsimpNewDecls gB3 parent
        let gB5 ← dsimpGoalWpExpr gB4
        return [gE', gB5]
    else
      let tac ← if hasMu1 then
          `(tactic| refine _root_.LeanQbe.T.FC.Ext.wp_loop_inv_mu $invStx $muStx ?_ ?_)
        else
          `(tactic| refine _root_.LeanQbe.T.FC.Ext.wp_loop_inv $invStx $muStx ?_ ?_)
      let [gE, gB] ← Tactic.run mGrp (evalTactic tac)
        | throwError "floop_inv: unexpected subgoals"
      Elab.Tactic.Grind.liftGrindM do
        let gE' ← introAndPeel gE 2
        let (bFvs, gB1) ← gB.introN 2
        let gB2 ← destructTupFVar gB1 bFvs[1]! ts names
        let (mFvs, gB3) ← gB2.introN 3
        let gB4 ← dsimpNewDecls gB3 parent
        let gB5 ← autoSubstNewMem gB4 parent mFvs[0]! mFvs[1]!
        let gB6 ← dsimpGoalWpExpr gB5
        return [gE', gB6]

private def fwhileCore (g : Meta.Grind.Goal) (parent : LocalContext) (root : MVarId)
    (projStx? : Option (TSyntax `term)) (muStx invStx : TSyntax `term)
    (memStx? rStx? : Option (TSyntax `term)) : GrindTacticM (List MVarId) := do
  let (mGrp, wpArgs, grpE) ← root.withContext (exposeGroupGoal root)
  let ts? ← mGrp.withContext (extractGroupSingleSigTs? grpE)
  match memStx? with
  | some ms =>
    let some projStx := projStx?
      | throwError "fwhile: `(proj := ...)` is required with `(mem := ...)`"
    let rs ← resolveRStx g mGrp wpArgs[5]! projStx ms rStx?
    mGrp.withContext do
      let [gE, gB] ← Tactic.run mGrp (evalTactic (← `(tactic|
          refine _root_.LeanQbe.T.wp_while_record $projStx $muStx $invStx $ms $rs ?_ ?_)))
        | throwError "fwhile: unexpected subgoals from `wp_while_record`"
      Elab.Tactic.Grind.liftGrindM do pure [(← gE.introN 2).2, ← introAndPeel gB 6]
  | none =>
    mGrp.withContext do
      let (projStx, αTy) ← match projStx?, ts? with
        | some pStx, some ts =>
          let s ← saveState
          try
            let proj ← instantiateMVars (← Term.elabTerm pStx none)
            let .forallE _ αTy _ _ ← whnf (← inferType proj) | throwError "bad proj"
            let (pResolved, _) ← resolveStateProjStx αTy ts (some pStx)
            pure (pResolved, αTy)
          catch _ =>
            restoreState s
            let proj ← instantiateMVars (← Term.elabTerm pStx none)
            let .forallE _ αTy _ _ ← whnf (← inferType proj) | throwError "fwhile: bad `proj`"
            pure (pStx, αTy)
        | some pStx, none =>
          let proj ← instantiateMVars (← Term.elabTerm pStx none)
          let .forallE _ αTy _ _ ← whnf (← inferType proj) | throwError "fwhile: bad `proj`"
          pure (pStx, αTy)
        | none, some ts =>
          let mu ← instantiateMVars (← Term.elabTerm muStx none)
          let .forallE _ αTy _ _ ← whnf (← inferType mu) | throwError "fwhile: cannot infer state"
          let (pResolved, _) ← resolveStateProjStx αTy ts none
          pure (pResolved, αTy)
        | none, none => throwError "fwhile: expected `(proj := ...)`"
      let invTy := Lean.Expr.forallE `st αTy (← mkFreshTypeMVar) .default
      let inv ← Term.elabTerm invStx (some invTy)
      let invRet ← forallBoundedTelescope (← inferType inv) (some 1) fun _ b => whnf b
      let isMem := !invRet.isProp
      let tac ← if isMem then
          `(tactic| refine _root_.LeanQbe.T.wp_while_record_mem $projStx $muStx $invStx ?_ ?_)
        else
          `(tactic| refine _root_.LeanQbe.T.wp_while_record_pure $projStx $muStx $invStx ?_ ?_)
      let [gE, gB] ← Tactic.run mGrp (evalTactic tac)
        | throwError "fwhile: unexpected subgoals"
      Elab.Tactic.Grind.liftGrindM do
        let gE' ← introAndPeel gE 2
        if isMem then
          let (fvs, gB1) ← gB.introN 5
          let gB2 ← dsimpNewDecls gB1 parent
          let gB3 ← autoSubstNewMem gB2 parent fvs[2]! fvs[3]!
          let gB4 ← dsimpGoalWpExpr gB3
          return [gE', gB4]
        else
          return [gE', ← introAndPeel gB 4]

private def fwhileBreakCore (g : Meta.Grind.Goal) (root : MVarId)
    (pbStx biStx bmStx plStx muStx invStx : TSyntax `term)
    (lpMemStx? rStx? : Option (TSyntax `term)) : GrindTacticM (List MVarId) := do
  let (mGrp, wpArgs, _) ← root.withContext (exposeGroupGoal root)
  let rs ← resolveRStx g mGrp wpArgs[5]! pbStx bmStx rStx?
  let lpMs := lpMemStx?.getD bmStx
  mGrp.withContext do
    let [gA, gB, gE] ← Tactic.run mGrp (evalTactic (← `(tactic|
        refine _root_.LeanQbe.T.wp_while_record_break
          $pbStx $biStx $bmStx $plStx $muStx $invStx $lpMs $rs ?_ ?_ ?_)))
      | throwError "fwhile_break: unexpected subgoals"
    Elab.Tactic.Grind.liftGrindM do
      pure [← introAndPeel gA 5, ← introAndPeel gB 8, (← gE.introN 4).2]

/-- Elaborate a state-indexed memory predicate `Inv : γ → Mem 64 → Prop` (or lift pure
`Inv₀ : γ → Prop` syntactically to `fun s ml => ml = m ∧ Inv₀ s`). -/
private def resolveStateMemPredStx (stx : TSyntax `term) (expectedStateTy? : Option Lean.Expr)
    (mStx : TSyntax `term) : TermElabM (Lean.Expr × TSyntax `term) := do
  let memTy := mkMem64Ty
  let propTy := Lean.Expr.sort .zero
  if let some γTy := expectedStateTy? then
    let memPredTy := Lean.Expr.forallE `st γTy (Lean.Expr.forallE `m memTy propTy .default) .default
    if (← elabTermTry? stx (some memPredTy)).isSome then
      return (γTy, stx)
    if (← elabTermTry? stx (some (Lean.Expr.forallE `st γTy propTy .default))).isSome then
      return (γTy, ← `(term| fun st ml => ml = $mStx ∧ $stx st))
  let e ← Term.withoutErrToSorry do
    let e0 ← Term.elabTerm stx none
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars e0
  forallBoundedTelescope (← inferType e) (some 1) fun xs body => do
    unless xs.size == 1 do
      throwError
        "expected state predicate `α → Mem 64 → Prop` (or `α → Prop`), got `{← inferType e}`"
    let γTy ← inferType xs[0]!
    if (← whnf body).isProp then
      return (γTy, ← `(term| fun st ml => ml = $mStx ∧ $stx st))
    return (γTy, stx)

private def fwhileBrkStateCore (parent : LocalContext) (root : MVarId)
    (pbStx? : Option (TSyntax `term)) (ibStx : TSyntax `term)
    (plStx? : Option (TSyntax `term)) (muStx ilStx : TSyntax `term) :
    GrindTacticM (List MVarId) := do
  let (mGrp, wpArgs, grpE) ← root.withContext (exposeGroupGoal root)
  let some (brkTs, lpTs) ← mGrp.withContext (extractNestedBreakSigTs? grpE)
    | throwError "fwhile_brk_state: expected nested break/loop `Expr.group`s"
  let mExpr := wpArgs[5]!
  let bNames := extractFirstBinderTupleNames ibStx
  let lNames := extractFirstBinderTupleNames ilStx
  let bstIdent := (extractFirstLambdaBinderIdent? ibStx).orElse
    (fun _ => pbStx?.bind extractFirstLambdaBinderIdent?) |>.getD `bst
  let stIdent := (extractFirstLambdaBinderIdent? ilStx).orElse
    (fun _ => plStx?.bind extractFirstLambdaBinderIdent?) |>.getD `st
  mGrp.withContext do
    let mStx ← Term.exprToSyntax mExpr
    let inferDom? (tStx : TSyntax `term) : TermElabM (Option Lean.Expr) := do
      let s ← saveState
      try
        let p ← Term.withoutErrToSorry do
          let e0 ← Term.elabTerm tStx none
          Term.synthesizeSyntheticMVarsNoPostponing
          instantiateMVars e0
        let .forallE _ dom _ _ ← whnf (← inferType p) | do restoreState s; return none
        if dom.hasExprMVar then restoreState s; return none
        return some dom
      catch _ =>
        restoreState s
        return none
    let βHint? ← match pbStx? with
      | some pb => inferDom? pb
      | none =>
        if (← whnfR brkTs).isAppOfArity ``List.nil 1 then pure none
        else pure (some (mkTupValTy brkTs))
    let (βTy, ibResolved) ← resolveStateMemPredStx ibStx βHint? mStx
    let (pbResolved, bIsIdTup) ← resolveStateProjStx βTy brkTs pbStx?
    let αHint? ← match plStx? with
      | some pl => inferDom? pl
      | none => inferDom? muStx
    let (αTy, ilResolved) ← resolveStateMemPredStx ilStx αHint? mStx
    let (plResolved, lIsIdTup) ← resolveStateProjStx αTy lpTs plStx?
    let [gA, gB, gE] ← Tactic.run mGrp (evalTactic (← `(tactic|
        refine _root_.LeanQbe.T.FC.Ext.wp_while_break_state
          $pbResolved $ibResolved $plResolved $muStx $ilResolved ?_ ?_ ?_)))
      | throwError "fwhile_brk_state: unexpected subgoals"
    Elab.Tactic.Grind.liftGrindM do
      -- 1. Break continuation `hafter`: B, bst, m', hBrk
      let (_, gA0) ← gA.intro `B
      let (bstFv, gA1) ← gA0.intro bstIdent
      let gA2 ← if bIsIdTup then destructTupFVar gA1 bstFv brkTs bNames else pure gA1
      let (amFvs, gA3) ← gA2.introN 2
      let gA4 ← dsimpNewDecls gA3 parent
      let gA5 ← autoSubstNewMem gA4 parent amFvs[0]! amFvs[1]!
      let gA6 ← dsimpGoalWpExpr gA5
      -- 2. Loop body `hbody`: B, L, st, m', hB, hL, hInv
      let (_, gB0a) ← gB.intro `B
      let (_, gB0b) ← gB0a.intro `L
      let (stFv, gB1) ← gB0b.intro stIdent
      let gB2 ← if lIsIdTup then destructTupFVar gB1 stFv lpTs lNames else pure gB1
      let (bmFvs, gB3) ← gB2.introN 4
      let gB4 ← dsimpNewDecls gB3 parent
      let gB5 ← autoSubstNewMem gB4 parent bmFvs[0]! bmFvs[3]!
      let gB6 ← dsimpGoalWpExpr gB5
      -- 3. Loop entry `hentry`: B, L, hB, hL
      let gE' ← introEntry gE 4
      return [gA6, gB6, gE']

private def fjoinCore (parent : LocalContext) (root : MVarId) (pStx : TSyntax `term)
    (isIte autoJump : Bool) : GrindTacticM (List MVarId) := do
  let (mGrp, _, grpE) ← root.withContext (exposeGroupGoal root)
  let names := extractFirstBinderTupleNames pStx
  let ts? ← if autoJump || !names.isEmpty then mGrp.withContext (extractGroupSingleSigTs? grpE)
    else pure none
  mGrp.withContext do
    let tac ← if isIte then
        `(tactic| refine _root_.LeanQbe.T.wp_join_ite $pStx ?_ ?_ ?_)
      else
        `(tactic| refine _root_.LeanQbe.T.wp_join_group $pStx ?_ ?_)
    let gs ← Tactic.run mGrp (evalTactic tac)
    Elab.Tactic.Grind.liftGrindM do
      match gs, isIte with
      | [gB, gE], false =>
        if !autoJump && names.isEmpty then
          return [← introAndPeel gB 4, (← gE.introN 2).2]
        let (fvs1, gB1) ← gB.introN 2
        let gB2 ← match ts? with
          | some ts => destructTupFVar gB1 fvs1[1]! ts names
          | none => pure gB1
        let (fvs2, gB3) ← gB2.introN 2
        let gB4 ← dsimpNewDecls gB3 parent
        let gB5 ← if autoJump then autoSubstNewMem gB4 parent fvs2[0]! fvs2[1]! else pure gB4
        let gB6 ← dsimpGoalWpExpr gB5
        if !autoJump then
          return [gB6, (← gE.introN 2).2]
        let gsB ← tryAutoFjumpLeaf gB6
        let gE1 ← introEntry gE 2
        let gsE ← tryAutoFjumpLeaf gE1
        return gsB ++ gsE
      | [gB, gT, gF], true =>
        return [← introAndPeel gB 4, (← gT.introN 3).2, (← gF.introN 3).2]
      | _, _ => throwError "fjoin: unexpected subgoal count ({gs.length})"

private def fjoinSameCore (parent : LocalContext) (root : MVarId)
    (pStx? : Option (TSyntax `term)) : GrindTacticM (List MVarId) := do
  let (mGrp, _, grpE) ← root.withContext (exposeGroupGoal root)
  let some ts ← mGrp.withContext (extractGroupSingleSigTs? grpE)
    | throwError "fjoin_same: expected 1-block `Expr.group (sig := [ts])`"
  let tsW ← mGrp.withContext (whnfR ts)
  let isZeroAry := tsW.isAppOfArity ``List.nil 1
  mGrp.withContext do
    match pStx? with
    | none =>
      if isZeroAry then
        let [gB, gE] ← Tactic.run mGrp (evalTactic (← `(tactic|
            refine _root_.LeanQbe.T.FC.Ext.wp_join0_same_unit ?_ ?_)))
          | throwError "fjoin_same: unexpected subgoals"
        Elab.Tactic.Grind.liftGrindM do
          let gB' ← introAndPeel gB 1
          let gE' ← introEntry gE 2
          return (← tryAutoFjumpLeaf gB') ++ (← tryAutoFjumpLeaf gE')
      else
        let [gB, gE] ← Tactic.run mGrp (evalTactic (← `(tactic|
            refine _root_.LeanQbe.T.FC.Ext.wp_join_same_uncond ?_ ?_)))
          | throwError "fjoin_same: unexpected subgoals"
        Elab.Tactic.Grind.liftGrindM do
          let (bFvs, gB1) ← gB.introN 2
          let gB2 ← destructTupFVar gB1 bFvs[1]! ts #[]
          let gB3 ← dsimpGoalWpExpr gB2
          let gE' ← introEntry gE 2
          return (← tryAutoFjumpLeaf gB3) ++ (← tryAutoFjumpLeaf gE')
    | some pStx =>
      let names := extractFirstBinderTupleNames pStx
      let singleName? := extractFirstLambdaBinderIdent? pStx
      let names := if names.isEmpty then
          match singleName? with | some n => #[n] | none => #[]
        else names
      let tupTy := mkTupValTy ts
      let propTy := Lean.Expr.sort .zero
      let memTy := mkMem64Ty
      let pMemInner := Lean.Expr.forallE `m memTy propTy .default
      let pMemTy := Lean.Expr.forallE `xs tupTy pMemInner .default
      if (← elabTermTry? pStx (some pMemTy)).isSome then
        return ← fjoinCore parent root pStx false true
      if isZeroAry then
        if (← elabTermTry? pStx (some propTy)).isSome then
          let [gB, gE] ← Tactic.run mGrp (evalTactic (← `(tactic|
              refine _root_.LeanQbe.T.FC.Ext.wp_join0_same $pStx ?_ ?_)))
            | throwError "fjoin_same: unexpected subgoals"
          return ← Elab.Tactic.Grind.liftGrindM do
            let gB1 ← introAndPeel gB 2
            let gB2 ← dsimpNewDecls gB1 parent
            let gE' ← introEntry gE 2
            return (← tryAutoFjumpLeaf gB2) ++ (← tryAutoFjumpLeaf gE')
      let pPureTy := Lean.Expr.forallE `xs tupTy propTy .default
      let hasPureTup := (← elabTermTry? pStx (some pPureTy)).isSome
      let pPureStx? ← if hasPureTup then pure (some pStx) else do
        if tsW.isAppOfArity ``List.cons 3 &&
            (← whnfR (tsW.getArg! 2)).isAppOfArity ``List.nil 1 then
          let valT := mkApp (mkConst ``LeanQbe.T.Val) (tsW.getArg! 1)
          if (← elabTermTry? pStx (some (Lean.Expr.forallE `x valT propTy .default))).isSome then
            pure (some (← `(term| fun xs => $pStx xs.1)))
          else pure none
        else pure none
      if let some pS := pPureStx? then
        let [gB, gE] ← Tactic.run mGrp (evalTactic (← `(tactic|
            refine _root_.LeanQbe.T.FC.Ext.wp_join_same $pS ?_ ?_)))
          | throwError "fjoin_same: unexpected subgoals"
        return ← Elab.Tactic.Grind.liftGrindM do
          let (bFvs, gB1) ← gB.introN 2
          let gB2 ← destructTupFVar gB1 bFvs[1]! ts names
          let (_, gB3) ← gB2.introN 1
          let gB4 ← dsimpNewDecls gB3 parent
          let gB5 ← dsimpGoalWpExpr gB4
          let gE' ← introEntry gE 2
          return (← tryAutoFjumpLeaf gB5) ++ (← tryAutoFjumpLeaf gE')
      fjoinCore parent root pStx false true

private def fjoin0Core (parent : LocalContext) (root : MVarId) (pStx : TSyntax `term)
    (autoJump : Bool) : GrindTacticM (List MVarId) := do
  let (mGrp, _, _) ← root.withContext (exposeGroupGoal root)
  mGrp.withContext do
    let memTy := mkMem64Ty
    let mPredTy := Lean.Expr.forallE `m memTy (.sort .zero) .default
    if (← elabTermTry? pStx (some mPredTy)).isSome then
      let [gB, gE] ← Tactic.run mGrp (evalTactic (← `(tactic|
          refine _root_.LeanQbe.T.FC.Ext.wp_join0 $pStx ?_ ?_)))
        | throwError "fjoin0: unexpected subgoal count"
      return ← Elab.Tactic.Grind.liftGrindM do
        if !autoJump then
          return [← introAndPeel gB 3, (← gE.introN 2).2]
        let (fvs, gB1) ← gB.introN 3
        let gB2 ← dsimpNewDecls gB1 parent
        let gB3 ← autoSubstNewMem gB2 parent fvs[1]! fvs[2]!
        let gB4 ← dsimpGoalWpExpr gB3
        let gE' ← introEntry gE 2
        return (← tryAutoFjumpLeaf gB4) ++ (← tryAutoFjumpLeaf gE')
    let pExpr ← instantiateMVars (← Term.elabTerm pStx none)
    let pTy ← whnf (← inferType pExpr)
    let (isState, isPureState) ← match pTy with
      | .forallE _ _ _ _ =>
        let ret ← forallBoundedTelescope pTy (some 1) fun _ b => whnf b
        pure (true, ret.isProp)
      | _ => pure (false, false)
    if isPureState then
      let .forallE _ αTy _ _ := pTy | unreachable!
      let unitProj ← withLocalDeclD `st αTy fun st => mkLambdaFVars #[st] (mkConst ``Unit.unit)
      let projS ← Term.exprToSyntax unitProj
      let [gB, gE] ← Tactic.run mGrp (evalTactic (← `(tactic|
          refine _root_.LeanQbe.T.wp_join_state_pure $projS $pStx ?_ ?_)))
        | throwError "fjoin0: unexpected subgoal count"
      Elab.Tactic.Grind.liftGrindM do
        let gB' ← introAndPeel gB 3
        let gE' ← introEntry gE 2
        if autoJump then return (← tryAutoFjumpLeaf gB') ++ (← tryAutoFjumpLeaf gE')
        else return [gB', gE']
    else if isState then
      let [gB, gE] ← Tactic.run mGrp (evalTactic (← `(tactic|
          refine _root_.LeanQbe.T.wp_join_state0 $pStx ?_ ?_)))
        | throwError "fjoin0: unexpected subgoal count"
      Elab.Tactic.Grind.liftGrindM do
        if !autoJump then
          return [← introAndPeel gB 4, (← gE.introN 2).2]
        let (fvs, gB1) ← gB.introN 4
        let gB2 ← dsimpNewDecls gB1 parent
        let gB3 ← autoSubstNewMem gB2 parent fvs[2]! fvs[3]!
        let gB4 ← dsimpGoalWpExpr gB3
        let gE' ← introEntry gE 2
        return (← tryAutoFjumpLeaf gB4) ++ (← tryAutoFjumpLeaf gE')
    else
      throwError "fjoin0: invalid predicate type{indentExpr pTy}"

private def fjoin0SameCore (parent : LocalContext) (root : MVarId)
    (pStx? : Option (TSyntax `term)) : GrindTacticM (List MVarId) := do
  let (mGrp, _, _) ← root.withContext (exposeGroupGoal root)
  mGrp.withContext do
    match pStx? with
    | none =>
      let [gB, gE] ← Tactic.run mGrp (evalTactic (← `(tactic|
          refine _root_.LeanQbe.T.FC.Ext.wp_join0_same_unit ?_ ?_)))
        | throwError "fjoin0_same: unexpected subgoals"
      Elab.Tactic.Grind.liftGrindM do
        let gB' ← introAndPeel gB 1
        let gE' ← introEntry gE 2
        return (← tryAutoFjumpLeaf gB') ++ (← tryAutoFjumpLeaf gE')
    | some pStx =>
      let mPredTy := Lean.Expr.forallE `m mkMem64Ty (.sort .zero) .default
      if (← elabTermTry? pStx (some mPredTy)).isSome then
        return ← fjoin0Core parent root pStx true
      if (← elabTermTry? pStx (some (Lean.Expr.sort .zero))).isSome then
        let [gB, gE] ← Tactic.run mGrp (evalTactic (← `(tactic|
            refine _root_.LeanQbe.T.FC.Ext.wp_join0_same $pStx ?_ ?_)))
          | throwError "fjoin0_same: unexpected subgoals"
        return ← Elab.Tactic.Grind.liftGrindM do
          let gB1 ← introAndPeel gB 2
          let gB2 ← dsimpNewDecls gB1 parent
          let gE' ← introEntry gE 2
          return (← tryAutoFjumpLeaf gB2) ++ (← tryAutoFjumpLeaf gE')
      fjoin0Core parent root pStx true

private def fjoin2Core (root : MVarId) (p1 p2 : TSyntax `term) :
    GrindTacticM (List MVarId) := do
  let (mGrp, _, _) ← root.withContext (exposeGroupGoal root)
  mGrp.withContext do
    let [gB1, gB2, gE] ← Tactic.run mGrp (evalTactic (← `(tactic|
        refine _root_.LeanQbe.T.wp_join2 $p1 $p2 ?_ ?_ ?_)))
      | throwError "fjoin2: unexpected subgoal count"
    Elab.Tactic.Grind.liftGrindM do
      pure [← introAndPeel gB1 5, ← introAndPeel gB2 5, (← gE.introN 4).2]

private def fjoinSeqCore (root : MVarId) (p1 p2 : TSyntax `term) :
    GrindTacticM (List MVarId) := do
  let (mGrp, _, _) ← root.withContext (exposeGroupGoal root)
  mGrp.withContext do
    let [gTail, gMid, gEntry] ← Tactic.run mGrp (evalTactic (← `(tactic|
        refine _root_.LeanQbe.T.wp_join_seq $p1 $p2 ?_ ?_ ?_)))
      | throwError "fjoin_seq: unexpected subgoal count"
    Elab.Tactic.Grind.liftGrindM do
      pure [← introAndPeel gTail 6, ← introAndPeel gMid 6, (← gEntry.introN 2).2]

private def fjoinStateCore (parent : LocalContext) (root : MVarId)
    (projStx invStx : TSyntax `term) (autoJump : Bool) : GrindTacticM (List MVarId) := do
  let (mGrp, _, grpE) ← root.withContext (exposeGroupGoal root)
  let ts? ← mGrp.withContext (extractGroupSingleSigTs? grpE)
  mGrp.withContext do
    let proj0 ← instantiateMVars (← Term.elabTerm projStx none)
    let .forallE _ αTy _ _ ← whnf (← inferType proj0) | throwError "fjoin_state: bad `proj`"
    let projResolved ← match ts? with
      | some ts => pure (← resolveStateProjStx αTy ts (some projStx)).1
      | none => pure projStx
    let memTy := mkMem64Ty
    let propTy := Lean.Expr.sort .zero
    let memInvTy := Lean.Expr.forallE `st αTy (Lean.Expr.forallE `m memTy propTy .default) .default
    let pureInvTy := Lean.Expr.forallE `st αTy propTy .default
    let isPureOnly ← do
      if (← elabTermTry? invStx (some memInvTy)).isSome then pure false
      else pure (← elabTermTry? invStx (some pureInvTy)).isSome
    if isPureOnly then
      let [gB, gE] ← Tactic.run mGrp (evalTactic (← `(tactic|
          refine _root_.LeanQbe.T.wp_join_state_pure $projResolved $invStx ?_ ?_)))
        | throwError "fjoin_state: unexpected subgoal count"
      return ← Elab.Tactic.Grind.liftGrindM do
        let gB1 ← introAndPeel gB 3
        let gB2 ← dsimpNewDecls gB1 parent
        let gE' ← introEntry gE 2
        if autoJump then return (← tryAutoFjumpLeaf gB2) ++ (← tryAutoFjumpLeaf gE')
        else return [gB2, gE']
    let [gB, gE] ← Tactic.run mGrp (evalTactic (← `(tactic|
        refine _root_.LeanQbe.T.wp_join_state $projResolved $invStx ?_ ?_)))
      | throwError "fjoin_state: unexpected subgoal count"
    Elab.Tactic.Grind.liftGrindM do
      if !autoJump then
        return [← introAndPeel gB 4, (← gE.introN 2).2]
      let (fvs, gB1) ← gB.introN 4
      let gB2 ← dsimpNewDecls gB1 parent
      let gB3 ← autoSubstNewMem gB2 parent fvs[2]! fvs[3]!
      let gB4 ← dsimpGoalWpExpr gB3
      let gE' ← introEntry gE 2
      return (← tryAutoFjumpLeaf gB4) ++ (← tryAutoFjumpLeaf gE')

private def runGrindLoop
    (k : Meta.Grind.Goal → LocalContext → MVarId → GrindTacticM (List MVarId)) :
    GrindTacticM Unit := do
  let g ← Elab.Tactic.Grind.getMainGoal
  let parent := (← g.mvarId.getDecl).lctx
  let gs ← k g parent g.mvarId
  Elab.Tactic.Grind.replaceMainGoal (← FC.C0Stepper.childGoals g parent gs)

private def runTacLoop (k : Meta.Grind.Goal → LocalContext → MVarId → GrindTacticM (List MVarId)) :
    TacticM Unit := do
  let root ← getMainGoal
  let parent := (← root.getDecl).lctx
  let gs ← FC.runIsolated root fun g => k g parent root
  let gs' ← gs.mapM fun m => FC.C0Stepper.splitNew m parent
  replaceMainGoal gs'

@[grind_tactic grindFloopInv] public def evalFloopInv : GrindTactic := fun stx => do
  let `(grind| floop_inv (inv := $invStx) (μ := $muStx)) := stx | throwUnsupportedSyntax
  runGrindLoop fun _ parent root => floopInvCore parent root invStx muStx

@[grind_tactic grindFloopInvMuFirst] public def evalFloopInvMuFirst : GrindTactic := fun stx => do
  let `(grind| floop_inv (μ := $muStx) (inv := $invStx)) := stx | throwUnsupportedSyntax
  runGrindLoop fun _ parent root => floopInvCore parent root invStx muStx

@[grind_tactic grindFloopInvPos] public def evalFloopInvPos : GrindTactic := fun stx => do
  let `(grind| floop_inv $invStx:term $muStx:term) := stx | throwUnsupportedSyntax
  runGrindLoop fun _ parent root => floopInvCore parent root invStx muStx

@[tactic tacFloopInv] public def evalTacFloopInv : Tactic := fun stx => do
  let `(tactic| floop_inv (inv := $invStx) (μ := $muStx)) := stx | throwUnsupportedSyntax
  runTacLoop fun _ parent root => floopInvCore parent root invStx muStx

@[tactic tacFloopInvMuFirst] public def evalTacFloopInvMuFirst : Tactic := fun stx => do
  let `(tactic| floop_inv (μ := $muStx) (inv := $invStx)) := stx | throwUnsupportedSyntax
  runTacLoop fun _ parent root => floopInvCore parent root invStx muStx

@[tactic tacFloopInvPos] public def evalTacFloopInvPos : Tactic := fun stx => do
  let `(tactic| floop_inv $invStx:term $muStx:term) := stx | throwUnsupportedSyntax
  runTacLoop fun _ parent root => floopInvCore parent root invStx muStx

@[grind_tactic grindFwhile] public def evalFwhile : GrindTactic := fun stx => do
  let `(grind| fwhile $[(proj := $projStx)]? (μ := $muStx) (inv := $invStx)
      $[(mem := $memStx)]? $[(R := $rStx)]?) := stx | throwUnsupportedSyntax
  runGrindLoop fun g parent root => fwhileCore g parent root projStx muStx invStx memStx rStx

@[tactic tacFwhile] public def evalTacFwhile : Tactic := fun stx => do
  let `(tactic| fwhile $[(proj := $projStx)]? (μ := $muStx) (inv := $invStx)
      $[(mem := $memStx)]? $[(R := $rStx)]?) := stx | throwUnsupportedSyntax
  runTacLoop fun g parent root => fwhileCore g parent root projStx muStx invStx memStx rStx

@[grind_tactic grindFwhileBreak] public def evalFwhileBreak : GrindTactic := fun stx => do
  let `(grind| fwhile_break (projBrk := $pbStx) (brkInv := $biStx) (brkMem := $bmStx)
      (projLp := $plStx) (μ := $muStx) (inv := $invStx)
      $[(mem := $lpMemStx?)]? $[(R := $rStx)]?) := stx | throwUnsupportedSyntax
  runGrindLoop fun g _ root =>
    fwhileBreakCore g root pbStx biStx bmStx plStx muStx invStx lpMemStx? rStx

@[tactic tacFwhileBreak] public def evalTacFwhileBreak : Tactic := fun stx => do
  let `(tactic| fwhile_break (projBrk := $pbStx) (brkInv := $biStx) (brkMem := $bmStx)
      (projLp := $plStx) (μ := $muStx) (inv := $invStx)
      $[(mem := $lpMemStx?)]? $[(R := $rStx)]?) := stx | throwUnsupportedSyntax
  runTacLoop fun g _ root =>
    fwhileBreakCore g root pbStx biStx bmStx plStx muStx invStx lpMemStx? rStx

@[grind_tactic grindFwhileBrkState] public def evalFwhileBrkState : GrindTactic := fun stx => do
  let `(grind| fwhile_brk_state $[(projB := $pbStx)]? (invB := $ibStx)
      $[(projL := $plStx)]? (μ := $muStx) (invL := $ilStx)) := stx | throwUnsupportedSyntax
  runGrindLoop fun _ parent root => fwhileBrkStateCore parent root pbStx ibStx plStx muStx ilStx

@[tactic tacFwhileBrkState] public def evalTacFwhileBrkState : Tactic := fun stx => do
  let `(tactic| fwhile_brk_state $[(projB := $pbStx)]? (invB := $ibStx)
      $[(projL := $plStx)]? (μ := $muStx) (invL := $ilStx)) := stx | throwUnsupportedSyntax
  runTacLoop fun _ parent root => fwhileBrkStateCore parent root pbStx ibStx plStx muStx ilStx

@[grind_tactic grindFjoin] public def evalFjoin : GrindTactic := fun stx => do
  let `(grind| fjoin $p:term) := stx | throwUnsupportedSyntax
  runGrindLoop fun _ parent root => fjoinCore parent root p false false

@[grind_tactic grindFjoinNamed] public def evalFjoinNamed : GrindTactic := fun stx => do
  let `(grind| fjoin (P := $p:term)) := stx | throwUnsupportedSyntax
  runGrindLoop fun _ parent root => fjoinCore parent root p false false

@[tactic tacFjoin] public def evalTacFjoin : Tactic := fun stx => do
  let `(tactic| fjoin $p:term) := stx | throwUnsupportedSyntax
  runTacLoop fun _ parent root => fjoinCore parent root p false false

@[tactic tacFjoinNamed] public def evalTacFjoinNamed : Tactic := fun stx => do
  let `(tactic| fjoin (P := $p:term)) := stx | throwUnsupportedSyntax
  runTacLoop fun _ parent root => fjoinCore parent root p false false

@[grind_tactic grindFjoinBang] public def evalFjoinBang : GrindTactic := fun stx => do
  let `(grind| fjoin! $p:term) := stx | throwUnsupportedSyntax
  runGrindLoop fun _ parent root => fjoinCore parent root p false true

@[grind_tactic grindFjoinBangNamed] public def evalFjoinBangNamed : GrindTactic := fun stx => do
  let `(grind| fjoin! (P := $p:term)) := stx | throwUnsupportedSyntax
  runGrindLoop fun _ parent root => fjoinCore parent root p false true

@[tactic tacFjoinBang] public def evalTacFjoinBang : Tactic := fun stx => do
  let `(tactic| fjoin! $p:term) := stx | throwUnsupportedSyntax
  runTacLoop fun _ parent root => fjoinCore parent root p false true

@[tactic tacFjoinBangNamed] public def evalTacFjoinBangNamed : Tactic := fun stx => do
  let `(tactic| fjoin! (P := $p:term)) := stx | throwUnsupportedSyntax
  runTacLoop fun _ parent root => fjoinCore parent root p false true

@[grind_tactic grindFjoinSame] public def evalFjoinSame : GrindTactic := fun stx => do
  let `(grind| fjoin_same $[$p:term]?) := stx | throwUnsupportedSyntax
  runGrindLoop fun _ parent root => fjoinSameCore parent root p

@[grind_tactic grindFjoinSameNamed] public def evalFjoinSameNamed : GrindTactic := fun stx => do
  let `(grind| fjoin_same (P := $p:term)) := stx | throwUnsupportedSyntax
  runGrindLoop fun _ parent root => fjoinSameCore parent root (some p)

@[tactic tacFjoinSame] public def evalTacFjoinSame : Tactic := fun stx => do
  let `(tactic| fjoin_same $[$p:term]?) := stx | throwUnsupportedSyntax
  runTacLoop fun _ parent root => fjoinSameCore parent root p

@[tactic tacFjoinSameNamed] public def evalTacFjoinSameNamed : Tactic := fun stx => do
  let `(tactic| fjoin_same (P := $p:term)) := stx | throwUnsupportedSyntax
  runTacLoop fun _ parent root => fjoinSameCore parent root (some p)

@[grind_tactic grindFjoinIte] public def evalFjoinIte : GrindTactic := fun stx => do
  let `(grind| fjoin_ite $p:term) := stx | throwUnsupportedSyntax
  runGrindLoop fun _ parent root => fjoinCore parent root p true false

@[grind_tactic grindFjoinIteNamed] public def evalFjoinIteNamed : GrindTactic := fun stx => do
  let `(grind| fjoin_ite (P := $p:term)) := stx | throwUnsupportedSyntax
  runGrindLoop fun _ parent root => fjoinCore parent root p true false

@[tactic tacFjoinIte] public def evalTacFjoinIte : Tactic := fun stx => do
  let `(tactic| fjoin_ite $p:term) := stx | throwUnsupportedSyntax
  runTacLoop fun _ parent root => fjoinCore parent root p true false

@[tactic tacFjoinIteNamed] public def evalTacFjoinIteNamed : Tactic := fun stx => do
  let `(tactic| fjoin_ite (P := $p:term)) := stx | throwUnsupportedSyntax
  runTacLoop fun _ parent root => fjoinCore parent root p true false

@[grind_tactic grindFjoin0] public def evalFjoin0 : GrindTactic := fun stx => do
  let `(grind| fjoin0 $p:term) := stx | throwUnsupportedSyntax
  runGrindLoop fun _ parent root => fjoin0Core parent root p false

@[tactic tacFjoin0] public def evalTacFjoin0 : Tactic := fun stx => do
  let `(tactic| fjoin0 $p:term) := stx | throwUnsupportedSyntax
  runTacLoop fun _ parent root => fjoin0Core parent root p false

@[grind_tactic grindFjoin0Bang] public def evalFjoin0Bang : GrindTactic := fun stx => do
  let `(grind| fjoin0! $p:term) := stx | throwUnsupportedSyntax
  runGrindLoop fun _ parent root => fjoin0Core parent root p true

@[tactic tacFjoin0Bang] public def evalTacFjoin0Bang : Tactic := fun stx => do
  let `(tactic| fjoin0! $p:term) := stx | throwUnsupportedSyntax
  runTacLoop fun _ parent root => fjoin0Core parent root p true

@[grind_tactic grindFjoin0Same] public def evalFjoin0Same : GrindTactic := fun stx => do
  let `(grind| fjoin0_same $[$p:term]?) := stx | throwUnsupportedSyntax
  runGrindLoop fun _ parent root => fjoin0SameCore parent root p

@[grind_tactic grindFjoin0SameNamed] public def evalFjoin0SameNamed : GrindTactic := fun stx => do
  let `(grind| fjoin0_same (P := $p:term)) := stx | throwUnsupportedSyntax
  runGrindLoop fun _ parent root => fjoin0SameCore parent root (some p)

@[tactic tacFjoin0Same] public def evalTacFjoin0Same : Tactic := fun stx => do
  let `(tactic| fjoin0_same $[$p:term]?) := stx | throwUnsupportedSyntax
  runTacLoop fun _ parent root => fjoin0SameCore parent root p

@[tactic tacFjoin0SameNamed] public def evalTacFjoin0SameNamed : Tactic := fun stx => do
  let `(tactic| fjoin0_same (P := $p:term)) := stx | throwUnsupportedSyntax
  runTacLoop fun _ parent root => fjoin0SameCore parent root (some p)

@[grind_tactic grindFjoin2] public def evalFjoin2 : GrindTactic := fun stx => do
  let `(grind| fjoin2 $p1:term $p2:term) := stx | throwUnsupportedSyntax
  runGrindLoop fun _ _ root => fjoin2Core root p1 p2

@[tactic tacFjoin2] public def evalTacFjoin2 : Tactic := fun stx => do
  let `(tactic| fjoin2 $p1:term $p2:term) := stx | throwUnsupportedSyntax
  runTacLoop fun _ _ root => fjoin2Core root p1 p2

@[grind_tactic grindFjoinSeq] public def evalFjoinSeq : GrindTactic := fun stx => do
  let `(grind| fjoin_seq $p1:term $p2:term) := stx | throwUnsupportedSyntax
  runGrindLoop fun _ _ root => fjoinSeqCore root p1 p2

@[tactic tacFjoinSeq] public def evalTacFjoinSeq : Tactic := fun stx => do
  let `(tactic| fjoin_seq $p1:term $p2:term) := stx | throwUnsupportedSyntax
  runTacLoop fun _ _ root => fjoinSeqCore root p1 p2

@[grind_tactic grindFjoinState] public def evalFjoinState : GrindTactic := fun stx => do
  let `(grind| fjoin_state (proj := $projStx) (inv := $invStx)) := stx | throwUnsupportedSyntax
  runGrindLoop fun _ parent root => fjoinStateCore parent root projStx invStx false

@[tactic tacFjoinState] public def evalTacFjoinState : Tactic := fun stx => do
  let `(tactic| fjoin_state (proj := $projStx) (inv := $invStx)) := stx | throwUnsupportedSyntax
  runTacLoop fun _ parent root => fjoinStateCore parent root projStx invStx false

@[grind_tactic grindFjoinStateBang] public def evalFjoinStateBang : GrindTactic := fun stx => do
  let `(grind| fjoin_state! (proj := $projStx) (inv := $invStx)) := stx | throwUnsupportedSyntax
  runGrindLoop fun _ parent root => fjoinStateCore parent root projStx invStx true

@[tactic tacFjoinStateBang] public def evalTacFjoinStateBang : Tactic := fun stx => do
  let `(tactic| fjoin_state! (proj := $projStx) (inv := $invStx)) := stx | throwUnsupportedSyntax
  runTacLoop fun _ parent root => fjoinStateCore parent root projStx invStx true

@[grind_tactic grindFjump] public def evalFjump : GrindTactic := fun stx => do
  let `(grind| fjump $[(st := $stStx)]?) := stx | throwUnsupportedSyntax
  runGrindLoop fun _ _ root => fjumpCore root stStx

@[tactic tacFjump] public def evalTacFjump : Tactic := fun stx => do
  let `(tactic| fjump $[(st := $stStx)]?) := stx | throwUnsupportedSyntax
  runTacLoop fun _ _ root => fjumpCore root stStx

@[grind_tactic grindFjumps] public def evalFjumps : GrindTactic := fun _ => do
  let goals ← Elab.Tactic.Grind.getGoals
  let mut out : List Meta.Grind.Goal := []
  for g in goals do
    if ← g.mvarId.isAssigned then continue
    let isJmp ← g.mvarId.withContext do
      if let some (_, e) ← FC.C0Stepper.wpHead? g.mvarId then
        pure (e.isAppOfArity ``LeanQbe.T.Expr.jump 6)
      else
        let ty ← instantiateMVars (← g.mvarId.getType)
        pure ty.getAppFn.isFVar
    if !isJmp then
      out := out ++ [g]
    else
      let parent := (← g.mvarId.getDecl).lctx
      let saved ← saveState
      let gs? ← Elab.Tactic.Grind.liftGrindM (fjumpCoreWithOpts g.mvarId none)
      match gs? with
      | some gs => out := out ++ (← FC.C0Stepper.childGoals g parent gs)
      | none =>
        restoreState saved
        out := out ++ [g]
  Elab.Tactic.Grind.setGoals out

@[tactic tacFjumps] public def evalTacFjumps : Tactic := fun _ => do
  let goals ← getGoals
  let mut out : List MVarId := []
  for root in goals do
    if ← root.isAssigned then continue
    let saved ← saveState
    try
      let gs ← FC.runIsolated root fun _ => do
        let some gs ← Elab.Tactic.Grind.liftGrindM (fjumpCoreWithOpts root none)
          | throwError "not jump"
        return gs
      out := out ++ gs
    catch _ =>
      restoreState saved
      out := out ++ [root]
  setGoals out

@[grind_tactic grindPeelBlocks] public def evalPeelBlocks : GrindTactic := fun _ => do
  let g ← Elab.Tactic.Grind.getMainGoal
  Elab.Tactic.Grind.replaceMainGoal
    [{ g with mvarId := ← Elab.Tactic.Grind.liftGrindM (dsimpGoalWpExpr g.mvarId) }]

@[tactic tacPeelBlocks] public def evalTacPeelBlocks : Tactic := fun _ => do
  let root ← getMainGoal
  let m' ← FC.runIsolated root fun _ =>
    Elab.Tactic.Grind.liftGrindM (dsimpGoalWpExpr root)
  replaceMainGoal [m']

end

end LeanQbe.T.FC.Ext
