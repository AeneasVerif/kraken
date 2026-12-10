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

section
open LeanQbe.T (Env Ty Post XPost Tup Cont Blocks Val Expr wp Member
  wp_join_group wp_loop_group wp_loop_break_group)

/-- Join-point rule for a 0-argument join block `sig := [[]]` with heap predicate
`P : Mem 64 → Prop`. -/
theorem wp_join0 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {bodies : Tup Cont [[]] → Blocks Val Cont rs [[]]}
    {entry : Tup Cont [[]] → Expr Val Cont rs} (P : Mem 64 → Prop)
    (hbody : ∀ (J : Cont []) (m' : Mem 64),
      P m' → wp Γ Q X ((bodies (J, ())).get Member.here ()) m')
    (hentry : ∀ (J : Cont []), (∀ (m' : Mem 64), P m' → J () m') → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (Expr.group bodies entry) m :=
  wp_join_group (fun _ => P)
    (fun J _ m' hm' => hbody J m' hm')
    (fun J hJ => hentry J (fun m' hm' => hJ () m' hm'))

/-- Unconditional read-only 0-argument join rule (`sig := [[]]`, memory unchanged `m`). -/
theorem wp_join0_same_unit {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {bodies : Tup Cont [[]] → Blocks Val Cont rs [[]]}
    {entry : Tup Cont [[]] → Expr Val Cont rs}
    (hbody : ∀ (J : Cont []), wp Γ Q X ((bodies (J, ())).get Member.here ()) m)
    (hentry : ∀ (J : Cont []), J () m → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (Expr.group bodies entry) m :=
  wp_join_group (fun _ m' => m' = m)
    (fun J _ _ hm => hm ▸ hbody J)
    (fun J hJ => hentry J (hJ () m rfl))

/-- Read-only 0-argument join rule (`sig := [[]]`) with pure postcondition `P : Prop`. -/
theorem wp_join0_same {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {bodies : Tup Cont [[]] → Blocks Val Cont rs [[]]}
    {entry : Tup Cont [[]] → Expr Val Cont rs} (P : Prop)
    (hbody : ∀ (J : Cont []), P → wp Γ Q X ((bodies (J, ())).get Member.here ()) m)
    (hentry : ∀ (J : Cont []), (P → J () m) → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (Expr.group bodies entry) m :=
  wp_join_group (fun _ m' => m' = m ∧ P)
    (fun J _ _ ⟨hm, hp⟩ => hm ▸ hbody J hp)
    (fun J hJ => hentry J fun hp => hJ () m ⟨rfl, hp⟩)

/-- Unconditional read-only `ts`-argument join rule (memory unchanged `m`). -/
theorem wp_join_same_uncond {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {bodies : Tup Cont [ts] → Blocks Val Cont rs [ts]}
    {entry : Tup Cont [ts] → Expr Val Cont rs}
    (hbody : ∀ (J : Cont ts) xs, wp Γ Q X ((bodies (J, ())).get Member.here xs) m)
    (hentry : ∀ (J : Cont ts), (∀ xs, J xs m) → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (Expr.group bodies entry) m :=
  wp_join_group (fun _ m' => m' = m)
    (fun J xs _ hm => hm ▸ hbody J xs)
    (fun J hJ => hentry J fun xs => hJ xs m rfl)

/-- Read-only `ts`-argument join rule with pure predicate `P : Tup Val ts → Prop`. -/
theorem wp_join_same {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {bodies : Tup Cont [ts] → Blocks Val Cont rs [ts]}
    {entry : Tup Cont [ts] → Expr Val Cont rs} (P : Tup Val ts → Prop)
    (hbody : ∀ (J : Cont ts) xs, P xs → wp Γ Q X ((bodies (J, ())).get Member.here xs) m)
    (hentry : ∀ (J : Cont ts), (∀ xs, P xs → J xs m) → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (Expr.group bodies entry) m :=
  wp_join_group (fun xs m' => m' = m ∧ P xs)
    (fun J xs _ ⟨hm, hp⟩ => hm ▸ hbody J xs hp)
    (fun J hJ => hentry J fun xs hp => hJ xs m ⟨rfl, hp⟩)

/-- Measure-based loop rule for a 1-block `Expr.group` (`Inv : Tup Val ts → Mem 64 → Prop`,
`μ : Tup Val ts → Mem 64 → Nat`). -/
theorem wp_loop_inv {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {bodies : Tup Cont [ts] → Blocks Val Cont rs [ts]}
    {entry : Tup Cont [ts] → Expr Val Cont rs}
    (Inv : Tup Val ts → Mem 64 → Prop) (μ : Tup Val ts → Mem 64 → Nat)
    (hentry : ∀ J : Cont ts, (∀ xs ml, Inv xs ml → J xs ml) → wp Γ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont ts) xs ml, Inv xs ml →
      (∀ ys ml', μ ys ml' < μ xs ml → Inv ys ml' → J ys ml') →
      wp Γ Q X ((bodies (J, ())).get Member.here xs) ml) :
    wp Γ Q X (Expr.group bodies entry) m :=
  wp_loop_group (fun n xs ml => Inv xs ml ∧ μ xs ml = n)
    (fun J _ xs ml hJ ⟨hi, hμ⟩ => hbody J xs ml hi fun ys ml' hlt hi' =>
      hJ _ ys ml' (hμ ▸ hlt) ⟨hi', rfl⟩)
    (fun J hJ => hentry J fun xs ml hi => hJ _ xs ml ⟨hi, rfl⟩)

/-- Variant of `wp_loop_inv` with pure measure `μ : Tup Val ts → Nat`. -/
theorem wp_loop_inv_mu {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {bodies : Tup Cont [ts] → Blocks Val Cont rs [ts]}
    {entry : Tup Cont [ts] → Expr Val Cont rs}
    (Inv : Tup Val ts → Mem 64 → Prop) (μ : Tup Val ts → Nat)
    (hentry : ∀ J : Cont ts, (∀ xs ml, Inv xs ml → J xs ml) → wp Γ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont ts) xs ml, Inv xs ml →
      (∀ ys ml', μ ys < μ xs → Inv ys ml' → J ys ml') →
      wp Γ Q X ((bodies (J, ())).get Member.here xs) ml) :
    wp Γ Q X (Expr.group bodies entry) m :=
  wp_loop_inv Inv (fun xs _ => μ xs) hentry hbody

/-- Read-only variant of `wp_loop_inv` (`Inv : Tup Val ts → Prop`,
`μ : Tup Val ts → Mem 64 → Nat`, memory unchanged `m`). -/
theorem wp_loop_inv_same2 {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {bodies : Tup Cont [ts] → Blocks Val Cont rs [ts]}
    {entry : Tup Cont [ts] → Expr Val Cont rs}
    (Inv : Tup Val ts → Prop) (μ : Tup Val ts → Mem 64 → Nat)
    (hentry : ∀ J : Cont ts, (∀ xs, Inv xs → J xs m) → wp Γ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont ts) xs, Inv xs →
      (∀ ys, μ ys m < μ xs m → Inv ys → J ys m) →
      wp Γ Q X ((bodies (J, ())).get Member.here xs) m) :
    wp Γ Q X (Expr.group bodies entry) m :=
  wp_loop_inv (fun xs ml => ml = m ∧ Inv xs) μ
    (fun J hJ => hentry J fun xs hi => hJ xs m ⟨rfl, hi⟩)
    (fun J xs _ ⟨hm, hi⟩ ih =>
      hm ▸ hbody J xs hi fun ys hlt hi' => ih ys m (hm ▸ hlt) ⟨rfl, hi'⟩)

/-- Read-only variant of `wp_loop_inv` (`Inv : Tup Val ts → Prop`, `μ : Tup Val ts → Nat`,
memory unchanged `m`). -/
theorem wp_loop_inv_same {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {bodies : Tup Cont [ts] → Blocks Val Cont rs [ts]}
    {entry : Tup Cont [ts] → Expr Val Cont rs}
    (Inv : Tup Val ts → Prop) (μ : Tup Val ts → Nat)
    (hentry : ∀ J : Cont ts, (∀ xs, Inv xs → J xs m) → wp Γ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont ts) xs, Inv xs →
      (∀ ys, μ ys < μ xs → Inv ys → J ys m) →
      wp Γ Q X ((bodies (J, ())).get Member.here xs) m) :
    wp Γ Q X (Expr.group bodies entry) m :=
  wp_loop_inv_same2 Inv (fun xs _ => μ xs) hentry hbody

/-- State-indexed loop-with-break rule matching nested break/loop `Expr.group`s without splitting
spatial invariants from an explicit frame `R`. -/
theorem wp_while_break_state {Γ : Env} {rs brkTs lpTs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {outerBodies : Tup Cont [brkTs] → Blocks Val Cont rs [brkTs]}
    {innerBodies : Tup Cont [brkTs] → Tup Cont [lpTs] → Blocks Val Cont rs [lpTs]}
    {innerEntry : Tup Cont [brkTs] → Tup Cont [lpTs] → Expr Val Cont rs}
    {β α : Type _} (projBrk : β → Tup Val brkTs) (BrkPost : β → Mem 64 → Prop)
    (projLp : α → Tup Val lpTs) (μ : α → Nat) (Inv : α → Mem 64 → Prop)
    (hafter : ∀ (B : Cont brkTs) (bst : β) (m' : Mem 64), BrkPost bst m' →
      wp Γ Q X ((outerBodies (B, ())).get Member.here (projBrk bst)) m')
    (hbody : ∀ (B : Cont brkTs) (L : Cont lpTs) (st : α) (m' : Mem 64),
      (∀ bst m'', BrkPost bst m'' → B (projBrk bst) m'') →
      (∀ st' m'', μ st' < μ st → Inv st' m'' → L (projLp st') m'') →
      Inv st m' →
      wp Γ Q X ((innerBodies (B, ()) (L, ())).get Member.here (projLp st)) m')
    (hentry : ∀ (B : Cont brkTs) (L : Cont lpTs),
      (∀ bst m', BrkPost bst m' → B (projBrk bst) m') →
      (∀ st m', Inv st m' → L (projLp st) m') →
      wp Γ Q X (innerEntry (B, ()) (L, ())) m) :
    wp Γ Q X (Expr.group (sig := [brkTs]) outerBodies
      (fun oJs => Expr.group (sig := [lpTs]) (innerBodies oJs) (innerEntry oJs))) m :=
  wp_loop_break_group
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
theorem cont_of_tup_eq {ts : List Ty} {J : Cont ts} {xs ys : Tup Val ts} {m : Mem 64}
    (h : xs = ys) (hJ : J ys m) : J xs m :=
  h ▸ hJ

/-- Read-only boolean flag join rule (`rc = (cond) ? 1 : 0;`) for `sig := [[i64]]`. -/
theorem wp_join_bool {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {bodies : Tup Cont [[i64]] → Blocks Val Cont rs [[i64]]}
    {entry : Tup Cont [[i64]] → Expr Val Cont rs}
    (P : Prop)
    (hbody : ∀ (J : Cont [i64]) (rc : Val i64),
      rc = 0#64 ∨ rc = 1#64 → (rc = 1#64 → P) →
      wp Γ Q X ((bodies (J, ())).get Member.here (rc, ())) m)
    (hentry : ∀ (J : Cont [i64]),
      (P → J (1#64, ()) m) → J (0#64, ()) m →
      wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (Expr.group (sig := [[i64]]) bodies entry) m :=
  wp_join_group (fun xs m' => m' = m ∧ (xs.1 = 0#64 ∨ xs.1 = 1#64) ∧ (xs.1 = 1#64 → P))
    (fun J ⟨rc, ⟨⟩⟩ _ ⟨hm, h01, h1⟩ => hm ▸ hbody J rc h01 h1)
    (fun J hJ => hentry J (fun hp => hJ (1#64, ()) m ⟨rfl, Or.inr rfl, fun _ => hp⟩)
      (hJ (0#64, ()) m ⟨rfl, Or.inl rfl, fun h => absurd h (by decide)⟩))

/-- Curried 1-variable loop rule eliminating raw tuple projections. -/
theorem wp_loop_vars1 {Γ : Env} {rs : List Ty} {t1 : Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {bodies : Tup Cont [[t1]] → Blocks Val Cont rs [[t1]]}
    {entry : Tup Cont [[t1]] → Expr Val Cont rs}
    (μ : Val t1 → Nat) (Inv : Val t1 → Mem 64 → Prop)
    (hbody : ∀ (J : Cont [t1]) (x1 : Val t1) (ml : Mem 64),
      (∀ y1 ml', μ y1 < μ x1 → Inv y1 ml' → J (y1, ()) ml') →
      Inv x1 ml → wp Γ Q X ((bodies (J, ())).get Member.here (x1, ())) ml)
    (hentry : ∀ (J : Cont [t1]),
      (∀ x1 ml, Inv x1 ml → J (x1, ()) ml) → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (Expr.group (sig := [[t1]]) bodies entry) m :=
  wp_loop_group (fun n xs ml => μ xs.1 = n ∧ Inv xs.1 ml)
    (fun J _ ⟨x1, ⟨⟩⟩ ml ih ⟨hμ, hi⟩ => hbody J x1 ml
      (fun y1 ml' hlt hi' => ih (μ y1) (y1, ()) ml' (hμ ▸ hlt) ⟨rfl, hi'⟩) hi)
    (fun J hJ => hentry J fun x1 ml hi => hJ (μ x1) (x1, ()) ml ⟨rfl, hi⟩)

/-- Curried 2-variable loop rule eliminating raw tuple projections. -/
theorem wp_loop_vars2 {Γ : Env} {rs : List Ty} {t1 t2 : Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {bodies : Tup Cont [[t1, t2]] → Blocks Val Cont rs [[t1, t2]]}
    {entry : Tup Cont [[t1, t2]] → Expr Val Cont rs}
    (μ : Val t1 → Val t2 → Nat) (Inv : Val t1 → Val t2 → Mem 64 → Prop)
    (hbody : ∀ (J : Cont [t1, t2]) (x1 : Val t1) (x2 : Val t2) (ml : Mem 64),
      (∀ y1 y2 ml', μ y1 y2 < μ x1 x2 → Inv y1 y2 ml' → J (y1, y2, ()) ml') →
      Inv x1 x2 ml → wp Γ Q X ((bodies (J, ())).get Member.here (x1, x2, ())) ml)
    (hentry : ∀ (J : Cont [t1, t2]),
      (∀ x1 x2 ml, Inv x1 x2 ml → J (x1, x2, ()) ml) → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (Expr.group (sig := [[t1, t2]]) bodies entry) m :=
  wp_loop_group (fun n xs ml => μ xs.1 xs.2.1 = n ∧ Inv xs.1 xs.2.1 ml)
    (fun J _ ⟨x1, x2, ⟨⟩⟩ ml ih ⟨hμ, hi⟩ => hbody J x1 x2 ml
      (fun y1 y2 ml' hlt hi' => ih (μ y1 y2) (y1, y2, ()) ml' (hμ ▸ hlt) ⟨rfl, hi'⟩) hi)
    (fun J hJ => hentry J fun x1 x2 ml hi => hJ (μ x1 x2) (x1, x2, ()) ml ⟨rfl, hi⟩)

/-- Curried 3-variable loop rule eliminating raw tuple projections. -/
theorem wp_loop_vars3 {Γ : Env} {rs : List Ty} {t1 t2 t3 : Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64}
    {bodies : Tup Cont [[t1, t2, t3]] → Blocks Val Cont rs [[t1, t2, t3]]}
    {entry : Tup Cont [[t1, t2, t3]] → Expr Val Cont rs}
    (μ : Val t1 → Val t2 → Val t3 → Nat) (Inv : Val t1 → Val t2 → Val t3 → Mem 64 → Prop)
    (hbody : ∀ (J : Cont [t1, t2, t3]) (x1 : Val t1) (x2 : Val t2) (x3 : Val t3) (ml : Mem 64),
      (∀ y1 y2 y3 ml', μ y1 y2 y3 < μ x1 x2 x3 → Inv y1 y2 y3 ml' → J (y1, y2, y3, ()) ml') →
      Inv x1 x2 x3 ml → wp Γ Q X ((bodies (J, ())).get Member.here (x1, x2, x3, ())) ml)
    (hentry : ∀ (J : Cont [t1, t2, t3]),
      (∀ x1 x2 x3 ml, Inv x1 x2 x3 ml → J (x1, x2, x3, ()) ml) → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (Expr.group (sig := [[t1, t2, t3]]) bodies entry) m :=
  wp_loop_group (fun n xs ml => μ xs.1 xs.2.1 xs.2.2.1 = n ∧ Inv xs.1 xs.2.1 xs.2.2.1 ml)
    (fun J _ ⟨x1, x2, x3, ⟨⟩⟩ ml ih ⟨hμ, hi⟩ => hbody J x1 x2 x3 ml
      (fun y1 y2 y3 ml' hlt hi' =>
        ih (μ y1 y2 y3) (y1, y2, y3, ()) ml' (hμ ▸ hlt) ⟨rfl, hi'⟩) hi)
    (fun J hJ => hentry J fun x1 x2 x3 ml hi => hJ (μ x1 x2 x3) (x1, x2, x3, ()) ml ⟨rfl, hi⟩)

/-- Curried 4-variable loop rule eliminating raw tuple projections. -/
theorem wp_loop_vars4 {Γ : Env} {rs : List Ty} {t1 t2 t3 t4 : Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64}
    {bodies : Tup Cont [[t1, t2, t3, t4]] → Blocks Val Cont rs [[t1, t2, t3, t4]]}
    {entry : Tup Cont [[t1, t2, t3, t4]] → Expr Val Cont rs}
    (μ : Val t1 → Val t2 → Val t3 → Val t4 → Nat)
    (Inv : Val t1 → Val t2 → Val t3 → Val t4 → Mem 64 → Prop)
    (hbody : ∀ (J : Cont [t1, t2, t3, t4]) (x1 : Val t1) (x2 : Val t2) (x3 : Val t3) (x4 : Val t4)
      (ml : Mem 64),
      (∀ y1 y2 y3 y4 ml', μ y1 y2 y3 y4 < μ x1 x2 x3 x4 → Inv y1 y2 y3 y4 ml' →
        J (y1, y2, y3, y4, ()) ml') →
      Inv x1 x2 x3 x4 ml →
      wp Γ Q X ((bodies (J, ())).get Member.here (x1, x2, x3, x4, ())) ml)
    (hentry : ∀ (J : Cont [t1, t2, t3, t4]),
      (∀ x1 x2 x3 x4 ml, Inv x1 x2 x3 x4 ml → J (x1, x2, x3, x4, ()) ml) →
      wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (Expr.group (sig := [[t1, t2, t3, t4]]) bodies entry) m :=
  wp_loop_group (fun n xs ml =>
      μ xs.1 xs.2.1 xs.2.2.1 xs.2.2.2.1 = n ∧ Inv xs.1 xs.2.1 xs.2.2.1 xs.2.2.2.1 ml)
    (fun J _ ⟨x1, x2, x3, x4, ⟨⟩⟩ ml ih ⟨hμ, hi⟩ => hbody J x1 x2 x3 x4 ml
      (fun y1 y2 y3 y4 ml' hlt hi' =>
        ih (μ y1 y2 y3 y4) (y1, y2, y3, y4, ()) ml' (hμ ▸ hlt) ⟨rfl, hi'⟩) hi)
    (fun J hJ => hentry J fun x1 x2 x3 x4 ml hi =>
      hJ (μ x1 x2 x3 x4) (x1, x2, x3, x4, ()) ml ⟨rfl, hi⟩)

/-- Curried 5-variable loop rule eliminating raw tuple projections. -/
theorem wp_loop_vars5 {Γ : Env} {rs : List Ty} {t1 t2 t3 t4 t5 : Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64}
    {bodies : Tup Cont [[t1, t2, t3, t4, t5]] → Blocks Val Cont rs [[t1, t2, t3, t4, t5]]}
    {entry : Tup Cont [[t1, t2, t3, t4, t5]] → Expr Val Cont rs}
    (μ : Val t1 → Val t2 → Val t3 → Val t4 → Val t5 → Nat)
    (Inv : Val t1 → Val t2 → Val t3 → Val t4 → Val t5 → Mem 64 → Prop)
    (hbody : ∀ (J : Cont [t1, t2, t3, t4, t5]) (x1 : Val t1) (x2 : Val t2) (x3 : Val t3)
      (x4 : Val t4) (x5 : Val t5) (ml : Mem 64),
      (∀ y1 y2 y3 y4 y5 ml', μ y1 y2 y3 y4 y5 < μ x1 x2 x3 x4 x5 → Inv y1 y2 y3 y4 y5 ml' →
        J (y1, y2, y3, y4, y5, ()) ml') →
      Inv x1 x2 x3 x4 x5 ml →
      wp Γ Q X ((bodies (J, ())).get Member.here (x1, x2, x3, x4, x5, ())) ml)
    (hentry : ∀ (J : Cont [t1, t2, t3, t4, t5]),
      (∀ x1 x2 x3 x4 x5 ml, Inv x1 x2 x3 x4 x5 ml → J (x1, x2, x3, x4, x5, ()) ml) →
      wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (Expr.group (sig := [[t1, t2, t3, t4, t5]]) bodies entry) m :=
  wp_loop_group (fun n xs ml =>
      μ xs.1 xs.2.1 xs.2.2.1 xs.2.2.2.1 xs.2.2.2.2.1 = n ∧
      Inv xs.1 xs.2.1 xs.2.2.1 xs.2.2.2.1 xs.2.2.2.2.1 ml)
    (fun J _ ⟨x1, x2, x3, x4, x5, ⟨⟩⟩ ml ih ⟨hμ, hi⟩ => hbody J x1 x2 x3 x4 x5 ml
      (fun y1 y2 y3 y4 y5 ml' hlt hi' =>
        ih (μ y1 y2 y3 y4 y5) (y1, y2, y3, y4, y5, ()) ml' (hμ ▸ hlt) ⟨rfl, hi'⟩) hi)
    (fun J hJ => hentry J fun x1 x2 x3 x4 x5 ml hi =>
      hJ (μ x1 x2 x3 x4 x5) (x1, x2, x3, x4, x5, ()) ml ⟨rfl, hi⟩)

/-- Curried 6-variable loop rule eliminating raw tuple projections. -/
theorem wp_loop_vars6 {Γ : Env} {rs : List Ty} {t1 t2 t3 t4 t5 t6 : Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64}
    {bodies : Tup Cont [[t1, t2, t3, t4, t5, t6]] → Blocks Val Cont rs [[t1, t2, t3, t4, t5, t6]]}
    {entry : Tup Cont [[t1, t2, t3, t4, t5, t6]] → Expr Val Cont rs}
    (μ : Val t1 → Val t2 → Val t3 → Val t4 → Val t5 → Val t6 → Nat)
    (Inv : Val t1 → Val t2 → Val t3 → Val t4 → Val t5 → Val t6 → Mem 64 → Prop)
    (hbody : ∀ (J : Cont [t1, t2, t3, t4, t5, t6]) (x1 : Val t1) (x2 : Val t2) (x3 : Val t3)
      (x4 : Val t4) (x5 : Val t5) (x6 : Val t6) (ml : Mem 64),
      (∀ y1 y2 y3 y4 y5 y6 ml', μ y1 y2 y3 y4 y5 y6 < μ x1 x2 x3 x4 x5 x6 →
        Inv y1 y2 y3 y4 y5 y6 ml' → J (y1, y2, y3, y4, y5, y6, ()) ml') →
      Inv x1 x2 x3 x4 x5 x6 ml →
      wp Γ Q X ((bodies (J, ())).get Member.here (x1, x2, x3, x4, x5, x6, ())) ml)
    (hentry : ∀ (J : Cont [t1, t2, t3, t4, t5, t6]),
      (∀ x1 x2 x3 x4 x5 x6 ml, Inv x1 x2 x3 x4 x5 x6 ml → J (x1, x2, x3, x4, x5, x6, ()) ml) →
      wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (Expr.group (sig := [[t1, t2, t3, t4, t5, t6]]) bodies entry) m :=
  wp_loop_group (fun n xs ml =>
      μ xs.1 xs.2.1 xs.2.2.1 xs.2.2.2.1 xs.2.2.2.2.1 xs.2.2.2.2.2.1 = n ∧
      Inv xs.1 xs.2.1 xs.2.2.1 xs.2.2.2.1 xs.2.2.2.2.1 xs.2.2.2.2.2.1 ml)
    (fun J _ ⟨x1, x2, x3, x4, x5, x6, ⟨⟩⟩ ml ih ⟨hμ, hi⟩ => hbody J x1 x2 x3 x4 x5 x6 ml
      (fun y1 y2 y3 y4 y5 y6 ml' hlt hi' =>
        ih (μ y1 y2 y3 y4 y5 y6) (y1, y2, y3, y4, y5, y6, ()) ml' (hμ ▸ hlt) ⟨rfl, hi'⟩) hi)
    (fun J hJ => hentry J fun x1 x2 x3 x4 x5 x6 ml hi =>
      hJ (μ x1 x2 x3 x4 x5 x6) (x1, x2, x3, x4, x5, x6, ()) ml ⟨rfl, hi⟩)

/-- Curried 1-variable join rule eliminating raw tuple projections. -/
theorem wp_join_vars1 {Γ : Env} {rs : List Ty} {t1 : Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {bodies : Tup Cont [[t1]] → Blocks Val Cont rs [[t1]]}
    {entry : Tup Cont [[t1]] → Expr Val Cont rs}
    (Inv : Val t1 → Mem 64 → Prop)
    (hbody : ∀ (J : Cont [t1]) (x1 : Val t1) (ml : Mem 64),
      Inv x1 ml → wp Γ Q X ((bodies (J, ())).get Member.here (x1, ())) ml)
    (hentry : ∀ (J : Cont [t1]),
      (∀ x1 ml, Inv x1 ml → J (x1, ()) ml) → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (Expr.group (sig := [[t1]]) bodies entry) m :=
  wp_join_group (fun xs ml => Inv xs.1 ml)
    (fun J ⟨x1, ⟨⟩⟩ ml hi => hbody J x1 ml hi)
    (fun J hJ => hentry J fun x1 ml hi => hJ (x1, ()) ml hi)

/-- Curried 2-variable join rule eliminating raw tuple projections. -/
theorem wp_join_vars2 {Γ : Env} {rs : List Ty} {t1 t2 : Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {bodies : Tup Cont [[t1, t2]] → Blocks Val Cont rs [[t1, t2]]}
    {entry : Tup Cont [[t1, t2]] → Expr Val Cont rs}
    (Inv : Val t1 → Val t2 → Mem 64 → Prop)
    (hbody : ∀ (J : Cont [t1, t2]) (x1 : Val t1) (x2 : Val t2) (ml : Mem 64),
      Inv x1 x2 ml → wp Γ Q X ((bodies (J, ())).get Member.here (x1, x2, ())) ml)
    (hentry : ∀ (J : Cont [t1, t2]),
      (∀ x1 x2 ml, Inv x1 x2 ml → J (x1, x2, ()) ml) → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (Expr.group (sig := [[t1, t2]]) bodies entry) m :=
  wp_join_group (fun xs ml => Inv xs.1 xs.2.1 ml)
    (fun J ⟨x1, x2, ⟨⟩⟩ ml hi => hbody J x1 x2 ml hi)
    (fun J hJ => hentry J fun x1 x2 ml hi => hJ (x1, x2, ()) ml hi)

/-- Curried 3-variable join rule eliminating raw tuple projections. -/
theorem wp_join_vars3 {Γ : Env} {rs : List Ty} {t1 t2 t3 : Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64}
    {bodies : Tup Cont [[t1, t2, t3]] → Blocks Val Cont rs [[t1, t2, t3]]}
    {entry : Tup Cont [[t1, t2, t3]] → Expr Val Cont rs}
    (Inv : Val t1 → Val t2 → Val t3 → Mem 64 → Prop)
    (hbody : ∀ (J : Cont [t1, t2, t3]) (x1 : Val t1) (x2 : Val t2) (x3 : Val t3) (ml : Mem 64),
      Inv x1 x2 x3 ml → wp Γ Q X ((bodies (J, ())).get Member.here (x1, x2, x3, ())) ml)
    (hentry : ∀ (J : Cont [t1, t2, t3]),
      (∀ x1 x2 x3 ml, Inv x1 x2 x3 ml → J (x1, x2, x3, ()) ml) → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (Expr.group (sig := [[t1, t2, t3]]) bodies entry) m :=
  wp_join_group (fun xs ml => Inv xs.1 xs.2.1 xs.2.2.1 ml)
    (fun J ⟨x1, x2, x3, ⟨⟩⟩ ml hi => hbody J x1 x2 x3 ml hi)
    (fun J hJ => hentry J fun x1 x2 x3 ml hi => hJ (x1, x2, x3, ()) ml hi)

/-- Curried 4-variable join rule eliminating raw tuple projections. -/
theorem wp_join_vars4 {Γ : Env} {rs : List Ty} {t1 t2 t3 t4 : Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64}
    {bodies : Tup Cont [[t1, t2, t3, t4]] → Blocks Val Cont rs [[t1, t2, t3, t4]]}
    {entry : Tup Cont [[t1, t2, t3, t4]] → Expr Val Cont rs}
    (Inv : Val t1 → Val t2 → Val t3 → Val t4 → Mem 64 → Prop)
    (hbody : ∀ (J : Cont [t1, t2, t3, t4]) (x1 : Val t1) (x2 : Val t2) (x3 : Val t3) (x4 : Val t4)
      (ml : Mem 64), Inv x1 x2 x3 x4 ml →
      wp Γ Q X ((bodies (J, ())).get Member.here (x1, x2, x3, x4, ())) ml)
    (hentry : ∀ (J : Cont [t1, t2, t3, t4]),
      (∀ x1 x2 x3 x4 ml, Inv x1 x2 x3 x4 ml → J (x1, x2, x3, x4, ()) ml) →
      wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (Expr.group (sig := [[t1, t2, t3, t4]]) bodies entry) m :=
  wp_join_group (fun xs ml => Inv xs.1 xs.2.1 xs.2.2.1 xs.2.2.2.1 ml)
    (fun J ⟨x1, x2, x3, x4, ⟨⟩⟩ ml hi => hbody J x1 x2 x3 x4 ml hi)
    (fun J hJ => hentry J fun x1 x2 x3 x4 ml hi => hJ (x1, x2, x3, x4, ()) ml hi)

end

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

syntax (name := grindFjoinBool) "fjoin_bool" ppSpace colGt term : grind
syntax (name := tacFjoinBool) "fjoin_bool" ppSpace colGt term : tactic

syntax (name := grindFjoinFwd) "fjoin_fwd" : grind
syntax (name := tacFjoinFwd) "fjoin_fwd" : tactic

syntax (name := tacFjoinElif) "fjoin_elif" : tactic

syntax (name := tacFwhileVars) "fwhile_vars"
  ppSpace "(" &"μ" " := " term ")" ppSpace "(" &"inv" " := " term ")" : tactic
syntax (name := tacFjoinVars) "fjoin_vars" ppSpace "(" &"inv" " := " term ")" : tactic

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

private def betaProjMatchMethods : Sym.DSimp.Methods := {
  pre := Sym.DSimp.beta
  post := Sym.DSimp.beta >> Sym.DSimp.dsimpProj >> Sym.DSimp.dsimpMatch
}

private def dsimpSmallTerm (e : Lean.Expr) : Sym.SymM Lean.Expr := do
  Sym.dsimp (← Sym.shareCommonWithoutChecks (← Sym.foldProjs e))
    (methods := betaProjMatchMethods) (config := { maxSteps := 10000 })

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

private def localDeclsOf (lctx : LocalContext) : Array LocalDecl :=
  lctx.foldl (init := #[]) fun acc d => if d.isImplementationDetail then acc else acc.push d

private def dsimpNewDecls (m : MVarId) (parent : LocalContext) : Sym.SymM MVarId :=
  m.withContext do
    let methods : Sym.DSimp.Methods := {
      pre := Sym.DSimp.zeta >> Sym.DSimp.beta
      post := Sym.DSimp.beta >> Sym.DSimp.zeta >> Sym.DSimp.dsimpProj >>
        Sym.DSimp.dsimpMatch >> valBitsStep
    }
    let decls := localDeclsOf (← m.getDecl).lctx
    let rec go : Nat → Nat → MVarId → Sym.SymM MVarId
      | 0, _, cur => pure cur
      | k + 1, i, cur => do
        let some d := decls[i]? | pure cur
        if parent.contains d.fvarId || d.isLet then return ← go k (i + 1) cur
        let ty0 ← instantiateMVars d.type
        if ty0.isAppOfArity ``LeanQbe.T.wp 6 then return ← go k (i + 1) cur
        let ty1 ← Sym.dsimp (← Sym.shareCommonWithoutChecks (← Sym.foldProjs ty0))
          (methods := methods) (config := { maxSteps := 20000 })
        let cur' ← if ty1 != ty0 then cur.replaceLocalDeclDefEq d.fvarId ty1 else pure cur
        go k (i + 1) cur'
    go decls.size 0 m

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

private def firstLambdaBinder? (termStx : TSyntax `term) : Option Syntax :=
  let raw := unwrapParenStx termStx.raw
  if raw.getKind == ``Lean.Parser.Term.fun && raw[1].getNumArgs ≥ 1 &&
      raw[1][0].getNumArgs ≥ 1 then
    some raw[1][0][0]
  else none

private def extractFirstBinderTupleNames (termStx : TSyntax `term) : Array Name :=
  match firstLambdaBinder? termStx with
  | some b0 =>
    let k0 := b0.getKind
    if k0 == ``Lean.Parser.Term.ident || k0 == ``Lean.Parser.Term.hole ||
        k0 == ``Lean.Parser.Term.binderIdent || k0 == ``Lean.Parser.Term.explicitBinder then
      #[]
    else
      collectTuplePatternNames b0
  | none => #[]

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

private def memEqSymm? (mlId : FVarId) (e : Lean.Expr) : Option Bool :=
  match e.eq? with
  | some (_, l, r) =>
    let l := l.consumeMData; let r := r.consumeMData
    if l == .fvar mlId && !r.containsFVar mlId then some false
    else if r == .fvar mlId && !l.containsFVar mlId then some true
    else none
  | none => none

private def trySubstMemEqFVar (m : MVarId) (parent : LocalContext) (mlId eqId : FVarId) :
    MetaM (Option MVarId) := m.withContext do
  if parent.contains mlId then return none
  let some eqDecl := (← getLCtx).find? eqId | return none
  let some symm := memEqSymm? mlId (← instantiateMVars eqDecl.type) | return none
  let saved ← saveState
  try
    let (_, m') ← substCore m eqId (symm := symm)
    let d' ← m'.getDecl
    if (localDeclsOf parent).all (fun x => d'.lctx.contains x.fvarId) then return some m'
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
    return (← trySubstMemEqFVar m parent mlId hInvId).getD m
  if ty.isAppOfArity ``And 2 then
    let idx? ← if (memEqSymm? mlId (← whnfR (ty.getArg! 0))).isSome then pure (some 0)
      else if (memEqSymm? mlId (← whnfR (ty.getArg! 1))).isSome then pure (some 1)
      else pure none
    if let some idx := idx? then
      let saved ← Meta.saveState
      let #[sg] ← m.cases hInvId | do saved.restore; return m
      if h : idx < sg.fields.size then
        if let .fvar eqId := sg.fields[idx] then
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
    let last := atoms[atoms.size - 1]!
    (atoms.extract 0 (atoms.size - 1)).foldr (mkApp2 (mkConst ``Std.ExtHashMap.sep)) last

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

private def mkArrow (dom cod : Lean.Expr) : Lean.Expr :=
  .forallE `_ dom cod .default

private def propTy : Lean.Expr := .sort .zero

private def memPredTy : Lean.Expr := mkArrow mkMem64Ty propTy

private def mkFun1Stx (x : Ident) (body : TSyntax `term) : TermElabM (TSyntax `term) :=
  `(term| fun $x => $body)

private def singletonValTy? (tsW : Lean.Expr) : MetaM (Option Lean.Expr) := do
  if tsW.isAppOfArity ``List.cons 3 && (← whnfR (tsW.getArg! 2)).isAppOfArity ``List.nil 1 then
    return some (mkApp (mkConst ``LeanQbe.T.Val) (tsW.getArg! 1))
  return none

@[noinline] private def foldArrMeta {α β : Type} (a : Array α) (init : β)
    (f : β → α → MetaM β) : MetaM β :=
  let rec go : Nat → Nat → β → MetaM β
    | 0, _, acc => pure acc
    | k + 1, i, acc => do
      if h : i < a.size then go k (i + 1) (← f acc a[i]) else pure acc
  go a.size 0 init

private def eachArrMeta {α : Type} (a : Array α) (f : α → MetaM Unit) : MetaM Unit :=
  foldArrMeta a () fun () x => f x

@[noinline] private def findIdxMeta (n : Nat) (f : Nat → MetaM Bool) : MetaM (Option Nat) :=
  let rec go : Nat → Nat → MetaM (Option Nat)
    | 0, _ => pure none
    | k + 1, i => do if ← f i then pure (some i) else go k (i + 1)
  go n 0

private def isSameMemDefEq (a b : Lean.Expr) (useNewDepth : Bool := false) : MetaM Bool := do
  if a == b then return true
  if useNewDepth then return ← withNewMCtxDepth (isDefEq a b)
  let s ← saveState
  let ok ← withDefault (isDefEq a b)
  restoreState s
  return ok

private def collectMemSpatialHyps (mTarget : Lean.Expr) (skipAux useNewDepth : Bool) :
    MetaM (Array (Array Lean.Expr)) := do
  foldArrMeta (localDeclsOf (← getLCtx)) #[] fun acc d => do
    if skipAux && d.isAuxDecl then return acc
    let some (pred, hm) ← FC.spatialView? (← instantiateMVars d.type) | return acc
    unless ← isSameMemDefEq hm mTarget useNewDepth do return acc
    return acc.push (splitSepAtomsList (← unfoldMemPredOnce pred))

private def inferLoopFrameFallback (root : MVarId) (mExpr memPred : Lean.Expr) :
    MetaM (Option Lean.Expr) := root.withContext do
  let (mAtoms, stFv) ← lambdaTelescope memPred fun xs b =>
    return (splitSepAtomsList (← unfoldMemPredOnce b), xs.back?.getD (mkConst ``Unit.unit))
  let hyps ← collectMemSpatialHyps mExpr false true
  foldArrMeta hyps none fun acc atoms => do
    if acc.isSome then return acc
    let (used, matched) ← foldArrMeta mAtoms (Array.replicate atoms.size false, 0)
      fun (used, matched) ma => do
        match ← findIdxMeta atoms.size fun i => do
            if used[i]! then return false
            sepAtomMatches stFv ma atoms[i]! with
        | some i => return (used.set! i true, matched + 1)
        | none => return (used, matched)
    if matched > 0 then
      let mut rem : Array Lean.Expr := #[]
      for h : i in [:atoms.size] do
        unless used[i]! do rem := rem.push atoms[i]
      return some (mkSepTree rem)
    return none

@[noinline] private def failMsg {α : Type} (msg : MessageData) : MetaM α := throwError msg

private def inferLoopFrame (g : Meta.Grind.Goal) (root : MVarId) (mExpr : Lean.Expr)
    (projStx memStx : TSyntax `term) : GrindTacticM Lean.Expr := root.withContext do
  let saved ← saveState
  let proj ← instantiateMVars (← Term.elabTerm projStx none)
  let .forallE _ αTy _ _ ← whnf (← inferType proj) | failMsg "fwhile: bad `proj`"
  let m ← Term.elabTerm memStx (some (mkArrow αTy memPredTy))
  Term.synthesizeSyntheticMVarsNoPostponing
  let memPred ← instantiateMVars m
  try
    let rMv ← mkFreshExprMVar (some memPredTy)
    let stMv ← mkFreshExprMVar (some αTy)
    let goalTy := mkApp (mkApp2 (mkConst ``Std.ExtHashMap.sep)
      (mkApp memPred stMv).headBeta rMv) mExpr
    let probeMv ← mkFreshExprSyntheticOpaqueMVar goalTy
    if (← FC.runFrame [probeMv.mvarId!] g {}).isEmpty then
      let rVal ← instantiateMVars rMv
      if !rVal.hasExprMVar then restoreState saved; return rVal
    restoreState saved
  catch _ => restoreState saved
  let some rExpr ← inferLoopFrameFallback root mExpr memPred
    | failMsg "fwhile: could not infer frame `R` from context; pass `(R := ...)`"
  return rExpr

private def introAndPeel (m : MVarId) (n : Nat) : Sym.SymM MVarId := do
  let (_, m') ← m.introN n
  dsimpGoalWpExpr m'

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
  match firstLambdaBinder? termStx with
  | some b0 =>
    let k0 := b0.getKind
    if k0 == ``Lean.Parser.Term.tuple || k0 == ``Lean.Parser.Term.anonymousCtor then none
    else firstIdentInSyntax? b0
  | none => none

private def elabTermTry? (stx : TSyntax `term) (expectedTy? : Option Lean.Expr)
    (noPostpone : Bool := true) (promoteMVars : Bool := false) :
    TermElabM (Option Lean.Expr) := do
  let s ← saveState
  let initMsgs ← Core.getMessageLog
  Core.resetMessageLog
  try
    let e ← Term.withoutErrToSorry do
      let e0 ← Term.elabTermEnsuringType stx expectedTy?
      if noPostpone then Term.synthesizeSyntheticMVarsNoPostponing
      else Term.synthesizeSyntheticMVars (postpone := .partial)
      instantiateMVars e0
    let hasErr := (← Core.getMessageLog).hasErrors
    Core.setMessageLog initMsgs
    if e.hasSyntheticSorry || hasErr then
      restoreState s
      return none
    if promoteMVars then
      let ok ← foldArrMeta (← getMVarsNoDelayed e) true fun ok mv => do
        if !ok || (← mv.isAssigned) then return ok
        match (← mv.getDecl).kind with
        | .syntheticOpaque => return false
        | .synthetic => mv.setKind .natural; return true
        | .natural => return true
      if !ok then restoreState s; return none
    return some e
  catch _ =>
    Core.setMessageLog initMsgs
    restoreState s
    return none

private def hasTermType (stx : TSyntax `term) (ty : Lean.Expr) : TermElabM Bool :=
  return (← elabTermTry? stx (some ty)).isSome

private def inferFunDom? (tStx : TSyntax `term) (synth : Bool := false) :
    TermElabM (Option Lean.Expr) := do
  let s ← saveState
  try
    let p ← Term.withoutErrToSorry do
      let e0 ← Term.elabTerm tStx none
      if synth then Term.synthesizeSyntheticMVarsNoPostponing
      instantiateMVars e0
    let .forallE _ dom _ _ ← whnf (← inferType p) | do restoreState s; return none
    if synth && dom.hasExprMVar then restoreState s; return none
    return some dom
  catch _ =>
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
      return (← mkFun1Stx (mkIdent `_) (mkCIdent ``Unit.unit), false)
    if ← withNewMCtxDepth (isDefEq αTy tupTy) then
      let xs := mkIdent `xs
      return (← mkFun1Stx xs xs, true)
    failMsg m!"expected `(proj := ...)` for non-tuple state type `{αTy}`"
  | some pStx =>
    if ← hasTermType pStx (mkArrow αTy tupTy) then return (pStx, false)
    if let some valT ← singletonValTy? tsW then
      if ← hasTermType pStx (mkArrow αTy valT) then
        let st := mkIdent `st
        let body := Syntax.mkApp (mkCIdent ``Prod.mk)
          #[Syntax.mkApp pStx #[st], mkCIdent ``Unit.unit]
        return (← mkFun1Stx st body, false)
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
  let ctorFn := mkAppN (mkConst ctor.name lvls) (ty.getAppArgs.take ctorVal.numParams)
  let rec collectFields : Nat → Lean.Expr → Array Lean.Expr → Array MVarId →
      MetaM (Option (Array Lean.Expr × Array MVarId))
    | 0, _, fArgs, subMVs => pure (some (fArgs, subMVs))
    | k + 1, curTy, fArgs, subMVs => do
      let .forallE n d b _ ← whnf curTy | return none
      let fv ← mkFreshExprMVar d .natural n
      collectFields k (b.instantiate1 fv) (fArgs.push fv) (subMVs.push fv.mvarId!)
  let some (fArgs, subMVs) ← collectFields ctorVal.numFields (← inferType ctorFn) #[] #[] | return
  if ← isDefEq (mkMVar mv) (mkAppN ctorFn fArgs) then
    eachArrMeta subMVs fun sm => etaExpandStructOrProdMVar sm (fuel - 1)

private partial def collectAndConjuncts (e : Lean.Expr) (acc : Array Lean.Expr := #[]) :
    Array Lean.Expr :=
  let e := e.consumeMData
  if e.isAppOfArity ``And 2 then
    collectAndConjuncts e.appArg! (collectAndConjuncts e.appFn!.appArg! acc)
  else acc.push e

private def matchSpatialAtomArgs (ta sa : Lean.Expr) : MetaM Bool := do
  let ta := ta.consumeMData; let sa := sa.consumeMData
  let some tHead := ta.getAppFn.constName? | return false
  let some sHead := sa.getAppFn.constName? | return false
  if tHead != sHead then return false
  let tArgs := ta.getAppArgs; let sArgs := sa.getAppArgs
  if tArgs.size != sArgs.size then return false
  return (← findIdxMeta tArgs.size fun k => do
    return !(← withDefault (isDefEq tArgs[k]! sArgs[k]!))).isNone

private def probeSpatialAtomArgs (ta sa : Lean.Expr) : MetaM Bool := do
  let s ← saveState
  let ok ← matchSpatialAtomArgs ta sa
  restoreState s
  return ok

private def unifySpatialAtomsOnMem (mTarget : Lean.Expr) (propMVars : Array MVarId) :
    MetaM Unit := do
  let srcAtoms := (← collectMemSpatialHyps mTarget true false).foldl (· ++ ·) #[]
  if srcAtoms.isEmpty then return
  eachArrMeta propMVars fun pmv => do
    if ← pmv.isAssigned then return
    let pTy := (← instantiateMVars (← pmv.getType)).headBeta
    eachArrMeta (collectAndConjuncts pTy) fun c0 => do
      let some (tPred, tm) ← FC.spatialView? (← instantiateMVars c0) | return
      unless ← isSameMemDefEq tm mTarget do return
      eachArrMeta (splitSepAtomsList (← unfoldMemPredOnce tPred)) fun ta0 => do
        let ta ← instantiateMVars ta0
        unless ta.hasExprMVar do return
        let (hit?, ambig) ← foldArrMeta srcAtoms (none, false) fun (hit?, ambig) sa => do
          if ambig then return (hit?, true)
          if ← probeSpatialAtomArgs ta sa then
            return if hit?.isSome then (hit?, true) else (some sa, false)
          return (hit?, false)
        if !ambig then
          if let some sa := hit? then
            let s ← saveState
            unless ← matchSpatialAtomArgs ta sa do restoreState s

private def fjumpPrepMeta (root : MVarId) (stStx? : Option (TSyntax `term)) :
    MetaM (Option (MVarId × Option Lean.Expr × Option LocalDecl)) := root.withContext do
  let mut cur := root
  if let some (wpArgs, e) ← FC.C0Stepper.wpHead? cur then
    if e.isAppOfArity ``LeanQbe.T.Expr.jump 6 then
      let lblE := FC.Head.reduceSmall (e.getArg! 4)
      let vsE := FC.Head.reduceSmall (mkApp2 (mkConst ``LeanQbe.T.vals) (e.getArg! 3) (e.getArg! 5))
      cur ← cur.replaceTargetDefEq (mkApp2 lblE vsE wpArgs[5]!)
  let curTy0 ← instantiateMVars (← cur.getType)
  let candDecl? : Option LocalDecl ← do
    let .fvar jId := curTy0.getAppFn | pure none
    let cands ← foldArrMeta (localDeclsOf (← getLCtx)) #[] fun acc d => do
      if (← forallTelescopeReducing d.type fun _ c => pure c).getAppFn == .fvar jId then
        return acc.push d
      return acc
    match cands with | #[d] => pure (some d) | _ => pure none
  match stStx? with
  | none => return some (cur, none, candDecl?)
  | some stTerm =>
    let some d := candDecl? | return none
    let .forallE _ αTy _ _ ← whnf d.type | return none
    let stVal? ← Term.TermElabM.run' do
      match ← elabTermTry? stTerm (some αTy) true true with
      | some e => return some e
      | none => elabTermTry? stTerm (some αTy) false true
    let some stVal := stVal? | return none
    return some (cur, some (mkApp d.toExpr stVal), candDecl?)

private def fjumpFallbackMeta (cur : MVarId) (basePf : Lean.Expr) :
    MetaM (Option (List MVarId)) := cur.withContext do
  let saved ← Meta.saveState
  try
    let curTy ← instantiateMVars (← cur.getType)
    if curTy.getAppNumArgs == 2 then
      let (mvars, _, concl) ← forallMetaTelescopeReducing (← instantiateMVars (← inferType basePf))
      let allMVs ← foldArrMeta (← getMVarsNoDelayed basePf) (mvars.map (·.mvarId!)) fun acc mv =>
        pure (if acc.contains mv then acc else acc.push mv)
      eachArrMeta allMVs fun mv => do
        unless ← mv.isAssigned do
          unless ← isProp (← instantiateMVars (← mv.getType)) do
            etaExpandStructOrProdMVar mv
      if concl.getAppNumArgs == 2 && concl.getAppFn == curTy.getAppFn then
        let mArg := curTy.getArg! 1
        if ← withDefault (isDefEq (concl.getArg! 1) mArg) then
          let lhs := curTy.getArg! 0
          let defEqArgs ← do
            let sA ← Meta.saveState
            if ← withDefault (isDefEq (concl.getArg! 0) lhs) then pure true
            else sA.restore; pure false
          let propMVs ← foldArrMeta allMVs #[] fun acc mv => do
            if !(← mv.isAssigned) && (← isProp (← instantiateMVars (← mv.getType))) then
              return acc.push mv
            return acc
          unifySpatialAtomsOnMem mArg propMVs
          let rhs ← instantiateMVars (concl.getArg! 0)
          let finishResolved (init : Array MVarId) : MetaM (Option (List MVarId)) := do
            let out ← foldArrMeta mvars init fun acc mv => do
              return if ← mv.mvarId!.isAssigned then acc else acc.push mv.mvarId!
            let ok ← foldArrMeta out true fun ok g => do
              if !ok then return false
              g.withContext do
                let gTy ← instantiateMVars (← g.getType)
                if !(← isProp gTy) then return false
                foldArrMeta (← getMVarsNoDelayed gTy) true fun ok2 rmv => do
                  if !ok2 then return false
                  return (← rmv.isAssigned) || (← isProp (← rmv.getType))
            return if ok then some out.toList else none
          if defEqArgs then
            cur.assign (mkAppN basePf mvars)
            if let some gs ← finishResolved #[] then return some gs
          else if !rhs.hasExprMVar then
            let eqMv ← mkFreshExprSyntheticOpaqueMVar (← mkEq lhs rhs)
            let motive ← withLocalDeclD `x (← inferType lhs) fun x =>
              mkLambdaFVars #[x] (mkApp2 curTy.getAppFn x mArg)
            cur.assign (← mkEqMP (← mkCongrArg motive (← mkEqSymm eqMv)) (mkAppN basePf mvars))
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
            if let some gs ← finishResolved (if eqClosed then #[] else #[eqMv.mvarId!]) then
              return some gs
    saved.restore
  catch _ => saved.restore
  return none

private def fjumpCoreWithOpts (root : MVarId) (stStx? : Option (TSyntax `term)) :
    Sym.SymM (Option (List MVarId)) := do
  let some (cur, pf?, candDecl?) ← fjumpPrepMeta root stStx? | return none
  if let some gs ← FC.C0Stepper.applyJoinHypWith? cur pf? true then
    return some gs
  let some basePf := pf?.orElse (fun _ => candDecl?.map (·.toExpr)) | return none
  let some out ← fjumpFallbackMeta cur basePf | return none
  some <$> out.mapM fun g => g.withContext do
    let t ← instantiateMVars (← g.getType)
    let t' ← Sym.dsimp (← Sym.shareCommonWithoutChecks t) (methods := betaProjMatchMethods)
    if t' != t then g.replaceTargetDefEq t' else pure g

/-- If `m` is a leaf `wp Γ Q X (Expr.jump J args) ml` goal and `fjump` resolves all ghost state
uniquely, step `m` to its resulting pure VCs (possibly `[]`); otherwise keep `[m]`. -/
private def tryAutoFjumpLeaf (m : MVarId) : Sym.SymM (List MVarId) := m.withContext do
  let some (_, e) ← FC.C0Stepper.wpHead? m | return [m]
  unless e.isAppOfArity ``LeanQbe.T.Expr.jump 6 do return [m]
  let saved ← Meta.saveState
  if let some gs ← fjumpCoreWithOpts m none then return gs
  saved.restore
  return [m]

private def refineRule (mGrp : MVarId) (ruleName : Name) (args : Array (TSyntax `term))
    (nHoles : Nat) : TermElabM (List MVarId) := do
  let hole : TSyntax `term ← `(term| ?_)
  let appStx : TSyntax `term :=
    Syntax.mkApp (mkCIdent ruleName) (args ++ Array.replicate nHoles hole)
  Tactic.run mGrp (evalTactic (← `(tactic| refine $appStx)))

private def refineRule2 (mGrp : MVarId) (ruleName : Name) (args : Array (TSyntax `term))
    (tag : String) : TermElabM (MVarId × MVarId) := do
  match ← refineRule mGrp ruleName args 2 with
  | [g1, g2] => return (g1, g2)
  | gs => failMsg m!"{tag}: unexpected subgoal count ({gs.length})"

private def refineRule3 (mGrp : MVarId) (ruleName : Name) (args : Array (TSyntax `term))
    (tag : String) : TermElabM (MVarId × MVarId × MVarId) := do
  match ← refineRule mGrp ruleName args 3 with
  | [g1, g2, g3] => return (g1, g2, g3)
  | gs => failMsg m!"{tag}: unexpected subgoal count ({gs.length})"

private inductive JoinPost where
  | introRaw (n : Nat)
  | body (n : Nat) (dsimp : Bool := false) (subst? : Option (Nat × Nat) := none)
      (destruct? : Option (Lean.Expr × Array Name × Nat) := none)
  | stateBranch (pre : List Name) (stName : Name) (isId : Bool)
      (ts : Lean.Expr) (names : Array Name) (postN invIdx : Nat)
  | joinPair (gE : MVarId) (bodyN : Nat) (autoJump : Bool)
      (dsimp : Bool := autoJump) (peelEntry : Bool := autoJump)
      (subst? : Option (Nat × Nat) := none)
      (destruct? : Option (Lean.Expr × Array Name × Nat) := none)

private def finishBodyGoal (parent : LocalContext) (gB : MVarId) (bodyN : Nat)
    (dsimp : Bool) (subst? : Option (Nat × Nat))
    (destruct? : Option (Lean.Expr × Array Name × Nat)) : Sym.SymM MVarId := do
  let (fvs, g1) ← match destruct? with
    | some (ts, names, postN) =>
      let (fvs1, g0) ← gB.introN 2
      (← destructTupFVar g0 fvs1[1]! ts names).introN postN
    | none => gB.introN bodyN
  let g2 ← if dsimp then dsimpNewDecls g1 parent else pure g1
  let g3 ← match subst? with
    | some (i, j) => autoSubstNewMem g2 parent fvs[i]! fvs[j]!
    | none => pure g2
  dsimpGoalWpExpr g3

private def applyJoinPost (parent : LocalContext) :
    List (MVarId × JoinPost) → Sym.SymM (List MVarId)
  | [] => pure []
  | (g, step) :: rest => do
    let hd ← match step with
      | .introRaw n => pure [(← g.introN n).2]
      | .body n dsimp subst? destruct? =>
        pure [← finishBodyGoal parent g n dsimp subst? destruct?]
      | .stateBranch pre stName isId ts names postN invIdx =>
        let cur ← pre.foldlM (fun c nm => return (← c.intro nm).2) g
        let (stFv, cur1) ← cur.intro stName
        let cur2 ← if isId then destructTupFVar cur1 stFv ts names else pure cur1
        let (fvs, cur3) ← cur2.introN postN
        let cur4 ← autoSubstNewMem (← dsimpNewDecls cur3 parent) parent fvs[0]! fvs[invIdx]!
        pure [← dsimpGoalWpExpr cur4]
      | .joinPair gE bodyN autoJump dsimp peelEntry subst? destruct? =>
        let gB' ← finishBodyGoal parent g bodyN dsimp subst? destruct?
        let gE' ← if peelEntry then introAndPeel gE 2 else pure (← gE.introN 2).2
        if autoJump then pure ((← tryAutoFjumpLeaf gB') ++ (← tryAutoFjumpLeaf gE'))
        else pure [gB', gE']
    return hd ++ (← applyJoinPost parent rest)

private def floopInvPlan (mGrp : MVarId) (grpE : Lean.Expr) (invStx muStx : TSyntax `term) :
    TermElabM (List (MVarId × JoinPost)) := mGrp.withContext do
  let some ts ← extractGroupSingleSigTs? grpE
    | failMsg "floop_inv: expected 1-block `Expr.group (sig := [ts])`"
  let tupTy := mkTupValTy ts
  let hasInv2 ← hasTermType invStx (mkArrow tupTy memPredTy)
  let isSame ← if hasInv2 then pure false else hasTermType invStx (mkArrow tupTy propTy)
  let hasMu1 ← hasTermType muStx (mkArrow tupTy (mkConst ``Nat))
  let rule :=
    if isSame then if hasMu1 then ``wp_loop_inv_same else ``wp_loop_inv_same2
    else if hasMu1 then ``wp_loop_inv_mu else ``wp_loop_inv
  let (gE, gB) ← refineRule2 mGrp rule #[invStx, muStx] "floop_inv"
  return [(gE, .body 2), (gB, .body 0 true (if isSame then none else some (0, 1))
    (some (ts, extractFirstBinderTupleNames invStx, if isSame then 2 else 3)))]

private def fwhilePurePlan (mGrp : MVarId) (grpE : Lean.Expr)
    (projStx? : Option (TSyntax `term)) (muStx invStx : TSyntax `term) :
    TermElabM (List (MVarId × JoinPost)) := mGrp.withContext do
  let ts? ← extractGroupSingleSigTs? grpE
  let (projStx, αTy) ← match projStx? with
    | some pStx =>
      let some αTy ← inferFunDom? pStx | failMsg "fwhile: bad `proj`"
      match ts? with
      | some ts =>
        let s ← saveState
        try pure ((← resolveStateProjStx αTy ts (some pStx)).1, αTy)
        catch _ => restoreState s; pure (pStx, αTy)
      | none => pure (pStx, αTy)
    | none =>
      let some ts := ts? | failMsg "fwhile: expected `(proj := ...)`"
      let some αTy ← inferFunDom? muStx | failMsg "fwhile: cannot infer state"
      pure ((← resolveStateProjStx αTy ts none).1, αTy)
  let inv ← Term.elabTerm invStx (some (mkArrow αTy (← mkFreshTypeMVar)))
  let invRet ← forallBoundedTelescope (← inferType inv) (some 1) fun _ b => whnf b
  let isMem := !invRet.isProp
  let rule := if isMem then ``LeanQbe.T.wp_while_record_mem else ``LeanQbe.T.wp_while_record_pure
  let (gE, gB) ← refineRule2 mGrp rule #[projStx, muStx, invStx] "fwhile"
  return [(gE, .body 2),
    if isMem then (gB, .body 5 true (some (2, 3)) none) else (gB, .body 4)]

private def fwhilePlan (g : Meta.Grind.Goal) (mGrp : MVarId) (wpArgs : Array Lean.Expr)
    (grpE : Lean.Expr) (projStx? : Option (TSyntax `term)) (muStx invStx : TSyntax `term)
    (memStx? rStx? : Option (TSyntax `term)) : GrindTacticM (List (MVarId × JoinPost)) := do
  match memStx? with
  | some ms =>
    let some projStx := projStx?
      | failMsg "fwhile: `(proj := ...)` is required with `(mem := ...)`"
    let rs ← resolveRStx g mGrp wpArgs[5]! projStx ms rStx?
    let (gE, gB) ← mGrp.withContext <|
      refineRule2 mGrp ``LeanQbe.T.wp_while_record #[projStx, muStx, invStx, ms, rs] "fwhile"
    return [(gE, .introRaw 2), (gB, .body 6)]
  | none => fwhilePurePlan mGrp grpE projStx? muStx invStx

private def fwhileBreakPlan (g : Meta.Grind.Goal) (mGrp : MVarId) (wpArgs : Array Lean.Expr)
    (pbStx biStx bmStx plStx muStx invStx : TSyntax `term)
    (lpMemStx? rStx? : Option (TSyntax `term)) : GrindTacticM (List (MVarId × JoinPost)) := do
  let rs ← resolveRStx g mGrp wpArgs[5]! pbStx bmStx rStx?
  let (gA, gB, gE) ← mGrp.withContext <| refineRule3 mGrp ``LeanQbe.T.wp_while_record_break
    #[pbStx, biStx, bmStx, plStx, muStx, invStx, lpMemStx?.getD bmStx, rs] "fwhile_break"
  return [(gA, .body 5), (gB, .body 8), (gE, .introRaw 4)]

/-- Elaborate a state-indexed memory predicate `Inv : γ → Mem 64 → Prop` (or lift pure
`Inv₀ : γ → Prop` syntactically to `fun s ml => ml = m ∧ Inv₀ s`). -/
private def resolveStateMemPredStx (stx : TSyntax `term) (expectedStateTy? : Option Lean.Expr)
    (mStx : TSyntax `term) : TermElabM (Lean.Expr × TSyntax `term) := do
  let liftPure : TermElabM (TSyntax `term) := `(term| fun st ml => ml = $mStx ∧ $stx st)
  if let some γTy := expectedStateTy? then
    if ← hasTermType stx (mkArrow γTy memPredTy) then return (γTy, stx)
    if ← hasTermType stx (mkArrow γTy propTy) then return (γTy, ← liftPure)
  let e ← Term.withoutErrToSorry do
    let e0 ← Term.elabTerm stx none
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars e0
  forallBoundedTelescope (← inferType e) (some 1) fun xs body => do
    unless xs.size == 1 do
      failMsg
        m!"expected state predicate `α → Mem 64 → Prop` (or `α → Prop`), got `{← inferType e}`"
    let γTy ← inferType xs[0]!
    if (← whnf body).isProp then return (γTy, ← liftPure)
    return (γTy, stx)

private def fwhileBrkStatePlan (mGrp : MVarId) (wpArgs : Array Lean.Expr) (grpE : Lean.Expr)
    (pbStx? : Option (TSyntax `term)) (ibStx : TSyntax `term)
    (plStx? : Option (TSyntax `term)) (muStx ilStx : TSyntax `term) :
    TermElabM (List (MVarId × JoinPost)) := mGrp.withContext do
  let some (brkTs, lpTs) ← extractNestedBreakSigTs? grpE
    | failMsg "fwhile_brk_state: expected nested break/loop `Expr.group`s"
  let bstIdent := (extractFirstLambdaBinderIdent? ibStx).orElse
    (fun _ => pbStx?.bind extractFirstLambdaBinderIdent?) |>.getD `bst
  let stIdent := (extractFirstLambdaBinderIdent? ilStx).orElse
    (fun _ => plStx?.bind extractFirstLambdaBinderIdent?) |>.getD `st
  let mStx ← Term.exprToSyntax wpArgs[5]!
  let βHint? ← match pbStx? with
    | some pb => inferFunDom? pb true
    | none => pure (if (← whnfR brkTs).isAppOfArity ``List.nil 1 then none
        else some (mkTupValTy brkTs))
  let (βTy, ibRes) ← resolveStateMemPredStx ibStx βHint? mStx
  let (pbRes, bIsId) ← resolveStateProjStx βTy brkTs pbStx?
  let (αTy, ilRes) ← resolveStateMemPredStx ilStx (← inferFunDom? (plStx?.getD muStx) true) mStx
  let (plRes, lIsId) ← resolveStateProjStx αTy lpTs plStx?
  let (gA, gB, gE) ← refineRule3 mGrp ``wp_while_break_state
    #[pbRes, ibRes, plRes, muStx, ilRes] "fwhile_brk_state"
  return [(gA, .stateBranch [`B] bstIdent bIsId brkTs (extractFirstBinderTupleNames ibStx) 2 1),
    (gB, .stateBranch [`B, `L] stIdent lIsId lpTs (extractFirstBinderTupleNames ilStx) 4 3),
    (gE, .body 4)]

private inductive FjoinKind where
  | group | ite | same | zero | zeroSame | pair | seq | state

private structure FjoinOpts where
  kind : FjoinKind := .group
  autoJump : Bool := false
  named : Bool := false

private def fjoinGroupPlan (mGrp : MVarId) (grpE : Lean.Expr) (pStx : TSyntax `term)
    (autoJump : Bool) : TermElabM (List (MVarId × JoinPost)) := mGrp.withContext do
  let names := extractFirstBinderTupleNames pStx
  let ts? ← if autoJump || !names.isEmpty then extractGroupSingleSigTs? grpE else pure none
  let (gB, gE) ← refineRule2 mGrp ``LeanQbe.T.wp_join_group #[pStx] "fjoin"
  if !autoJump && names.isEmpty then return [(gB, .joinPair gE 4 false)]
  let subst? := if autoJump then some (if ts?.isSome then (0, 1) else (2, 3)) else none
  return [(gB, .joinPair gE 4 autoJump true autoJump subst? (ts?.map (·, names, 2)))]

private def fjoinZeroPlan (mGrp : MVarId) (pStx : TSyntax `term) (autoJump : Bool) :
    TermElabM (List (MVarId × JoinPost)) := mGrp.withContext do
  if ← hasTermType pStx memPredTy then
    let (gB, gE) ← refineRule2 mGrp ``wp_join0 #[pStx] "fjoin0"
    return [(gB, .joinPair gE 3 autoJump autoJump autoJump
      (if autoJump then some (1, 2) else none))]
  let pTy ← whnf (← inferType (← instantiateMVars (← Term.elabTerm pStx none)))
  let .forallE _ αTy _ _ := pTy | failMsg m!"fjoin0: invalid predicate type{indentExpr pTy}"
  let ret ← forallBoundedTelescope pTy (some 1) fun _ b => whnf b
  if ret.isProp then
    let unitProj ← withLocalDeclD `st αTy fun st => mkLambdaFVars #[st] (mkConst ``Unit.unit)
    let (gB, gE) ← refineRule2 mGrp ``LeanQbe.T.wp_join_state_pure
      #[← Term.exprToSyntax unitProj, pStx] "fjoin0"
    return [(gB, .joinPair gE 3 autoJump false true)]
  let (gB, gE) ← refineRule2 mGrp ``LeanQbe.T.wp_join_state0 #[pStx] "fjoin0"
  return [(gB, .joinPair gE 4 autoJump autoJump autoJump
    (if autoJump then some (2, 3) else none))]

private def fjoinSamePlan (mGrp : MVarId) (grpE : Lean.Expr) (pStx? : Option (TSyntax `term))
    (forceZero : Bool) : TermElabM (List (MVarId × JoinPost)) := mGrp.withContext do
  let tag := if forceZero then "fjoin0_same" else "fjoin_same"
  let (ts?, isZero) ← if forceZero then pure (none, true) else do
    let some ts ← extractGroupSingleSigTs? grpE
      | failMsg "fjoin_same: expected 1-block `Expr.group (sig := [ts])`"
    let tsW ← whnfR ts
    pure (some (ts, tsW), tsW.isAppOfArity ``List.nil 1)
  match pStx? with
  | none =>
    if isZero then
      let (gB, gE) ← refineRule2 mGrp ``wp_join0_same_unit #[] tag
      return [(gB, .joinPair gE 1 true false)]
    let some (ts, _) := ts? | failMsg m!"{tag}: missing signature"
    let (gB, gE) ← refineRule2 mGrp ``wp_join_same_uncond #[] tag
    return [(gB, .joinPair gE 0 true false true none (some (ts, #[], 0)))]
  | some pStx =>
    let memTy := match ts? with
      | some (ts, _) => mkArrow (mkTupValTy ts) memPredTy
      | none => memPredTy
    let fallback := fun () => if forceZero then fjoinZeroPlan mGrp pStx true
      else fjoinGroupPlan mGrp grpE pStx true
    if ← hasTermType pStx memTy then return ← fallback ()
    if isZero && (← hasTermType pStx propTy) then
      let (gB, gE) ← refineRule2 mGrp ``wp_join0_same #[pStx] tag
      return [(gB, .joinPair gE 2 true)]
    if let some (ts, tsW) := ts? then
      let pPureStx? ← if ← hasTermType pStx (mkArrow (mkTupValTy ts) propTy) then pure (some pStx)
        else match ← singletonValTy? tsW with
          | some valT =>
            if ← hasTermType pStx (mkArrow valT propTy) then
              let xs := mkIdent `xs
              let body := Syntax.mkApp pStx #[Syntax.mkApp (mkCIdent ``Prod.fst) #[xs]]
              pure (some (← mkFun1Stx xs body))
            else pure none
          | none => pure none
      if let some pS := pPureStx? then
        let names0 := extractFirstBinderTupleNames pStx
        let names := if names0.isEmpty then
            (extractFirstLambdaBinderIdent? pStx).elim #[] (#[·])
          else names0
        let (gB, gE) ← refineRule2 mGrp ``wp_join_same #[pS] tag
        return [(gB, .joinPair gE 0 true true true none (some (ts, names, 1)))]
    fallback ()

private def fjoinStatePlan (mGrp : MVarId) (grpE : Lean.Expr) (projStx invStx : TSyntax `term)
    (autoJump : Bool) : TermElabM (List (MVarId × JoinPost)) := mGrp.withContext do
  let ts? ← extractGroupSingleSigTs? grpE
  let some αTy ← inferFunDom? projStx | failMsg "fjoin_state: bad `proj`"
  let projRes ← match ts? with
    | some ts => pure (← resolveStateProjStx αTy ts (some projStx)).1
    | none => pure projStx
  let isPure ← if ← hasTermType invStx (mkArrow αTy memPredTy) then pure false
    else hasTermType invStx (mkArrow αTy propTy)
  if isPure then
    let (gB, gE) ← refineRule2 mGrp ``LeanQbe.T.wp_join_state_pure #[projRes, invStx] "fjoin_state"
    return [(gB, .joinPair gE 3 autoJump true true)]
  let (gB, gE) ← refineRule2 mGrp ``LeanQbe.T.wp_join_state #[projRes, invStx] "fjoin_state"
  return [(gB, .joinPair gE 4 autoJump autoJump autoJump (if autoJump then some (2, 3) else none))]

private def fjoinOptsPlan (mGrp : MVarId) (grpE : Lean.Expr) (opts : FjoinOpts)
    (p1? p2? : Option (TSyntax `term)) : TermElabM (List (MVarId × JoinPost)) :=
  let triple (rule : Name) (args : Array (TSyntax `term)) (tag : String) (p1 p2 p3 : JoinPost) :=
    mGrp.withContext do
      let (g1, g2, g3) ← refineRule3 mGrp rule args tag
      return [(g1, p1), (g2, p2), (g3, p3)]
  match opts.kind with
  | .group => fjoinGroupPlan mGrp grpE p1?.get! opts.autoJump
  | .ite => triple ``LeanQbe.T.wp_join_ite #[p1?.get!] "fjoin" (.body 4) (.introRaw 3) (.introRaw 3)
  | .same => fjoinSamePlan mGrp grpE p1? false
  | .zero => fjoinZeroPlan mGrp p1?.get! opts.autoJump
  | .zeroSame => fjoinSamePlan mGrp grpE p1? true
  | .pair => triple ``LeanQbe.T.wp_join2 #[p1?.get!, p2?.get!] "fjoin2"
      (.body 5) (.body 5) (.introRaw 4)
  | .seq => triple ``LeanQbe.T.wp_join_seq #[p1?.get!, p2?.get!] "fjoin_seq"
      (.body 6) (.body 6) (.introRaw 2)
  | .state => fjoinStatePlan mGrp grpE p1?.get! p2?.get! opts.autoJump

private def optNamedTerm? (opt : Syntax) : Option (TSyntax `term) :=
  if opt.isNone || opt.getNumArgs < 4 then none else some ⟨opt[3]⟩

private inductive LoopTacSpec where
  | floop (invIdx muIdx nArgs : Nat)
  | fwhile
  | fwhileBreak
  | fwhileBrkState
  | fjump
  | fjoin (opts : FjoinOpts)

private def LoopTacSpec.arity : LoopTacSpec → Nat
  | .floop _ _ n => n
  | .fwhile => 14
  | .fwhileBreak => 33
  | .fwhileBrkState => 18
  | .fjump => 2
  | .fjoin opts =>
    if opts.named then 6
    else match opts.kind with | .pair | .seq => 3 | .state => 11 | _ => 2

private def dispatchLoopTac (spec : LoopTacSpec) (stx : Syntax) (g : Meta.Grind.Goal)
    (parent : LocalContext) (root : MVarId) : GrindTacticM (List MVarId) := do
  match spec with
  | .fjump =>
    let some gs ← Elab.Tactic.Grind.liftGrindM (fjumpCoreWithOpts root (optNamedTerm? stx[1]))
      | failMsg "fjump: unresolved state parameter or missing join hypothesis; pass `(st := ...)`"
    return gs
  | _ =>
    let (mGrp, wpArgs, grpE) ← root.withContext (exposeGroupGoal root)
    let plan : List (MVarId × JoinPost) ← match spec with
      | .floop invIdx muIdx _ => floopInvPlan mGrp grpE ⟨stx[invIdx]⟩ ⟨stx[muIdx]⟩
      | .fwhile =>
        fwhilePlan g mGrp wpArgs grpE (optNamedTerm? stx[1]) ⟨stx[5]⟩ ⟨stx[10]⟩
          (optNamedTerm? stx[12]) (optNamedTerm? stx[13])
      | .fwhileBreak =>
        fwhileBreakPlan g mGrp wpArgs ⟨stx[4]⟩ ⟨stx[9]⟩ ⟨stx[14]⟩ ⟨stx[19]⟩
          ⟨stx[24]⟩ ⟨stx[29]⟩ (optNamedTerm? stx[31]) (optNamedTerm? stx[32])
      | .fwhileBrkState =>
        fwhileBrkStatePlan mGrp wpArgs grpE (optNamedTerm? stx[1]) ⟨stx[5]⟩
          (optNamedTerm? stx[7]) ⟨stx[11]⟩ ⟨stx[16]⟩
      | .fjoin opts =>
        let (p1?, p2?) :=
          if opts.named then (some ⟨stx[4]⟩, none)
          else match opts.kind with
            | .same | .zeroSame => (stx[1].getOptional?.map (⟨·⟩), none)
            | .pair | .seq => (some ⟨stx[1]⟩, some ⟨stx[2]⟩)
            | .state => (some ⟨stx[4]⟩, some ⟨stx[9]⟩)
            | _ => (some ⟨stx[1]⟩, none)
        fjoinOptsPlan mGrp grpE opts p1? p2?
      | .fjump => pure []
    Elab.Tactic.Grind.liftGrindM (applyJoinPost parent plan)

private def mkGrind (spec : LoopTacSpec) : GrindTactic := fun stx => do
  unless stx.getNumArgs == spec.arity do throwUnsupportedSyntax
  let g ← Elab.Tactic.Grind.getMainGoal
  let parent := (← g.mvarId.getDecl).lctx
  let gs ← dispatchLoopTac spec stx g parent g.mvarId
  Elab.Tactic.Grind.replaceMainGoal (← FC.C0Stepper.childGoals g parent gs)

private def mkTac (spec : LoopTacSpec) : Tactic := fun stx => do
  unless stx.getNumArgs == spec.arity do throwUnsupportedSyntax
  let root ← getMainGoal
  let parent := (← root.getDecl).lctx
  let gs ← FC.runIsolated root fun g => dispatchLoopTac spec stx g parent root
  replaceMainGoal (← gs.mapM fun m => FC.C0Stepper.splitNew m parent)

private def mkGJ (opts : FjoinOpts := {}) : GrindTactic := mkGrind (.fjoin opts)
private def mkTJ (opts : FjoinOpts := {}) : Tactic := mkTac (.fjoin opts)

private def isJumpGoal (m : MVarId) : MetaM Bool := m.withContext do
  if let some (_, e) ← FC.C0Stepper.wpHead? m then
    return e.isAppOfArity ``LeanQbe.T.Expr.jump 6
  return (← instantiateMVars (← m.getType)).getAppFn.isFVar

@[grind_tactic grindFloopInv] public def evalFloopInv : GrindTactic := mkGrind (.floop 4 9 11)
@[grind_tactic grindFloopInvMuFirst] public def evalFloopInvMuFirst : GrindTactic :=
  mkGrind (.floop 9 4 11)
@[grind_tactic grindFloopInvPos] public def evalFloopInvPos : GrindTactic := mkGrind (.floop 1 2 3)
@[tactic tacFloopInv] public def evalTacFloopInv : Tactic := mkTac (.floop 4 9 11)
@[tactic tacFloopInvMuFirst] public def evalTacFloopInvMuFirst : Tactic := mkTac (.floop 9 4 11)
@[tactic tacFloopInvPos] public def evalTacFloopInvPos : Tactic := mkTac (.floop 1 2 3)

@[grind_tactic grindFwhile] public def evalFwhile : GrindTactic := mkGrind .fwhile
@[tactic tacFwhile] public def evalTacFwhile : Tactic := mkTac .fwhile
@[grind_tactic grindFwhileBreak] public def evalFwhileBreak : GrindTactic := mkGrind .fwhileBreak
@[tactic tacFwhileBreak] public def evalTacFwhileBreak : Tactic := mkTac .fwhileBreak
@[grind_tactic grindFwhileBrkState] public def evalFwhileBrkState : GrindTactic :=
  mkGrind .fwhileBrkState
@[tactic tacFwhileBrkState] public def evalTacFwhileBrkState : Tactic := mkTac .fwhileBrkState

@[grind_tactic grindFjoin] public def evalFjoin : GrindTactic := mkGJ
@[grind_tactic grindFjoinNamed] public def evalFjoinNamed : GrindTactic := mkGJ { named := true }
@[tactic tacFjoin] public def evalTacFjoin : Tactic := mkTJ
@[tactic tacFjoinNamed] public def evalTacFjoinNamed : Tactic := mkTJ { named := true }

@[grind_tactic grindFjoinBang] public def evalFjoinBang : GrindTactic := mkGJ { autoJump := true }
@[grind_tactic grindFjoinBangNamed] public def evalFjoinBangNamed : GrindTactic :=
  mkGJ { autoJump := true, named := true }
@[tactic tacFjoinBang] public def evalTacFjoinBang : Tactic := mkTJ { autoJump := true }
@[tactic tacFjoinBangNamed] public def evalTacFjoinBangNamed : Tactic :=
  mkTJ { autoJump := true, named := true }

@[grind_tactic grindFjoinSame] public def evalFjoinSame : GrindTactic := mkGJ { kind := .same }
@[grind_tactic grindFjoinSameNamed] public def evalFjoinSameNamed : GrindTactic :=
  mkGJ { kind := .same, named := true }
@[tactic tacFjoinSame] public def evalTacFjoinSame : Tactic := mkTJ { kind := .same }
@[tactic tacFjoinSameNamed] public def evalTacFjoinSameNamed : Tactic :=
  mkTJ { kind := .same, named := true }

@[grind_tactic grindFjoinIte] public def evalFjoinIte : GrindTactic := mkGJ { kind := .ite }
@[grind_tactic grindFjoinIteNamed] public def evalFjoinIteNamed : GrindTactic :=
  mkGJ { kind := .ite, named := true }
@[tactic tacFjoinIte] public def evalTacFjoinIte : Tactic := mkTJ { kind := .ite }
@[tactic tacFjoinIteNamed] public def evalTacFjoinIteNamed : Tactic :=
  mkTJ { kind := .ite, named := true }

@[grind_tactic grindFjoin0] public def evalFjoin0 : GrindTactic := mkGJ { kind := .zero }
@[tactic tacFjoin0] public def evalTacFjoin0 : Tactic := mkTJ { kind := .zero }
@[grind_tactic grindFjoin0Bang] public def evalFjoin0Bang : GrindTactic :=
  mkGJ { kind := .zero, autoJump := true }
@[tactic tacFjoin0Bang] public def evalTacFjoin0Bang : Tactic :=
  mkTJ { kind := .zero, autoJump := true }

@[grind_tactic grindFjoin0Same] public def evalFjoin0Same : GrindTactic :=
  mkGJ { kind := .zeroSame }
@[grind_tactic grindFjoin0SameNamed] public def evalFjoin0SameNamed : GrindTactic :=
  mkGJ { kind := .zeroSame, named := true }
@[tactic tacFjoin0Same] public def evalTacFjoin0Same : Tactic := mkTJ { kind := .zeroSame }
@[tactic tacFjoin0SameNamed] public def evalTacFjoin0SameNamed : Tactic :=
  mkTJ { kind := .zeroSame, named := true }

@[grind_tactic grindFjoin2] public def evalFjoin2 : GrindTactic := mkGJ { kind := .pair }
@[tactic tacFjoin2] public def evalTacFjoin2 : Tactic := mkTJ { kind := .pair }
@[grind_tactic grindFjoinSeq] public def evalFjoinSeq : GrindTactic := mkGJ { kind := .seq }
@[tactic tacFjoinSeq] public def evalTacFjoinSeq : Tactic := mkTJ { kind := .seq }

@[grind_tactic grindFjoinState] public def evalFjoinState : GrindTactic := mkGJ { kind := .state }
@[tactic tacFjoinState] public def evalTacFjoinState : Tactic := mkTJ { kind := .state }
@[grind_tactic grindFjoinStateBang] public def evalFjoinStateBang : GrindTactic :=
  mkGJ { kind := .state, autoJump := true }
@[tactic tacFjoinStateBang] public def evalTacFjoinStateBang : Tactic :=
  mkTJ { kind := .state, autoJump := true }

@[grind_tactic grindFjump] public def evalFjump : GrindTactic := mkGrind .fjump
@[tactic tacFjump] public def evalTacFjump : Tactic := mkTac .fjump

@[grind_tactic grindFjumps] public def evalFjumps : GrindTactic := fun _ => do
  let rec go : List Meta.Grind.Goal → GrindTacticM (List Meta.Grind.Goal)
    | [] => pure []
    | g :: gs => do
      if ← g.mvarId.isAssigned then return ← go gs
      let hd ← if !(← isJumpGoal g.mvarId) then pure [g] else do
        let parent := (← g.mvarId.getDecl).lctx
        let saved ← saveState
        match ← Elab.Tactic.Grind.liftGrindM (fjumpCoreWithOpts g.mvarId none) with
        | some sub => FC.C0Stepper.childGoals g parent sub
        | none => restoreState saved; pure [g]
      return hd ++ (← go gs)
  Elab.Tactic.Grind.setGoals (← go (← Elab.Tactic.Grind.getGoals))

@[tactic tacFjumps] public def evalTacFjumps : Tactic := fun _ => do
  let rec go : List MVarId → TacticM (List MVarId)
    | [] => pure []
    | root :: rs => do
      if ← root.isAssigned then return ← go rs
      let saved ← saveState
      let hd ← try
        FC.runIsolated root fun _ => do
          let some gs ← Elab.Tactic.Grind.liftGrindM (fjumpCoreWithOpts root none)
            | throwError "not jump"
          return gs
      catch _ => restoreState saved; pure [root]
      return hd ++ (← go rs)
  setGoals (← go (← getGoals))

@[grind_tactic grindPeelBlocks] public def evalPeelBlocks : GrindTactic := fun _ => do
  let g ← Elab.Tactic.Grind.getMainGoal
  Elab.Tactic.Grind.replaceMainGoal
    [{ g with mvarId := ← Elab.Tactic.Grind.liftGrindM (dsimpGoalWpExpr g.mvarId) }]

@[tactic tacPeelBlocks] public def evalTacPeelBlocks : Tactic := fun _ => do
  let root ← getMainGoal
  let m' ← FC.runIsolated root fun _ => Elab.Tactic.Grind.liftGrindM (dsimpGoalWpExpr root)
  replaceMainGoal [m']

private def listExprLen? (e : Lean.Expr) : MetaM (Option Nat) := do
  let mut cur ← whnfR e
  let mut n := 0
  for _ in [:16] do
    if cur.isAppOfArity ``List.nil 1 then return some n
    if cur.isAppOfArity ``List.cons 3 then
      n := n + 1
      cur ← whnfR (cur.getArg! 2)
    else return none
  return none

/-- Peel a forwarding `Expr.group (sig := [ts])` whose single block immediately jumps to an outer
continuation `outerJ` with a matching `hOuterJ : ∀ xs ml, P xs ml → outerJ xs ml` in `lctx`. -/
private def fjoinFwdCore (root : MVarId) : TermElabM MVarId := do
  let (mGrp, _, grpE) ← root.withContext (exposeGroupGoal root)
  mGrp.withContext do
    let some ts ← extractGroupSingleSigTs? grpE
      | failMsg "fjoin_fwd: expected 1-block `Expr.group (sig := [ts])`"
    let bodies := grpE.getArg! 4
    let outerContTy := mkApp (mkConst ``LeanQbe.T.Cont) ts
    let tupTy := mkTupValTy ts
    -- Inspect block body to find `outerJ`
    let outerJFv? : Option FVarId ←
      withLocalDeclD `_J outerContTy fun jFv =>
        withLocalDeclD `_xs tupTy fun xsFv => do
          let jsE := mkAppN (mkConst ``Prod.mk [.zero, .zero])
            #[outerContTy, mkConst ``Unit, jFv, mkConst ``Unit.unit]
          let b0 := mkApp3 (mkConst ``LeanQbe.T.Blocks.get)
            (mkConst ``LeanQbe.T.Val) (mkConst ``LeanQbe.T.Cont) (grpE.getArg! 2)
          let _ := b0
          let bodyApp ← whnf (mkApp bodies jsE)
          let blk ← if bodyApp.isAppOfArity ``LeanQbe.T.Blocks.cons 7 then
              pure (mkApp (bodyApp.getArg! 5) xsFv).headBeta
            else pure bodyApp
          let blkP ← peelWpHead blk
          if blkP.isAppOfArity ``LeanQbe.T.Expr.jump 6 then
            let targetJ := blkP.getArg! 4
            if targetJ.isFVar then return some targetJ.fvarId!
          return none
    let some outerJ := outerJFv?
      | failMsg "fjoin_fwd: group block body is not a direct forwarding `Expr.jump outerJ ...`"
    -- Find `hOuter : ∀ xs ml, P xs ml → outerJ xs ml` in `lctx`
    let lctx ← getLCtx
    let mut found? : Option (Lean.Expr × Lean.Expr) := none
    for d in lctx.decls.toArray.reverse do
      let some d := d | continue
      if d.isImplementationDetail then continue
      let ty ← instantiateMVars d.type
      let .forallE _ _ (.forallE _ _ (.forallE _ pBody concl _) _) _ := ty | continue
      let conclFn := concl.cleanupAnnotations.getAppFn
      if conclFn == .fvar outerJ then
        let pred ← withLocalDeclD `xs tupTy fun xs =>
          withLocalDeclD `ml (mkApp (mkConst ``Mem) (mkNatLit 64)) fun ml =>
            mkLambdaFVars #[xs, ml] (pBody.instantiateRev #[xs, ml])
        found? := some (pred, d.toExpr)
        break
    let some (predE, hOuterE) := found?
      | failMsg "fjoin_fwd: missing outer continuation `hJ : ∀ xs m, P xs m → J xs m`"
    let predStx ← Term.exprToSyntax predE
    let (gBody, gEntry) ← refineRule2 mGrp ``LeanQbe.T.wp_join_group #[predStx] "fjoin_fwd"
    -- Discharge forwarding block body automatically
    let hOuterStx ← gBody.withContext (Term.exprToSyntax hOuterE)
    let rem ← Tactic.run gBody do
      evalTactic (← `(tactic| intro _J _xs _ml _hp))
      evalTactic (← `(tactic| dsimp only [LeanQbe.T.Blocks.get_here]))
      evalTactic (← `(tactic| try wp_unfold))
      evalTactic (← `(tactic| exact $hOuterStx _xs _ml _hp))
    unless rem.isEmpty do
      failMsg "fjoin_fwd: forwarding block did not close via outer continuation"
    let (_, gEntryIntro) ← gEntry.introN 2 [`J, `hJ]
    return gEntryIntro

private partial def extractFunBinderNamesGo (count : Nat) (s : Syntax) (acc : Array Name) :
    Array Name :=
  if acc.size ≥ count then acc
  else match s with
    | .ident _ _ val _ =>
      if val.isAnonymous then acc else acc.push val
    | .node _ k args =>
      if k == ``Lean.Parser.Term.fun then
        if args.size ≥ 2 then extractFunBinderNamesGo count args[1]! acc else acc
      else if k == ``Lean.Parser.Term.basicFun then
        if args.size ≥ 1 then extractFunBinderNamesGo count args[0]! acc else acc
      else if k == ``Lean.Parser.Term.typeAscription then
        if args.size ≥ 1 then extractFunBinderNamesGo count args[0]! acc else acc
      else if k == ``Lean.Parser.Term.explicitBinder then
        if args.size ≥ 2 then extractFunBinderNamesGo count args[1]! acc else acc
      else
        args.foldl (fun a c => extractFunBinderNamesGo count c a) acc
    | _ => acc

private def extractFunBinderNames (stx : TSyntax `term) (count : Nat) : List Name :=
  (extractFunBinderNamesGo count stx.raw #[]).toList

@[tactic tacFjoinBool] public def evalTacFjoinBool : Tactic := fun stx => do
  let `(tactic| fjoin_bool $pStx) := stx | throwUnsupportedSyntax
  let root ← getMainGoal
  let (mGrp, _, _) ← root.withContext (exposeGroupGoal root)
  let (gB, gE) ← mGrp.withContext (refineRule2 mGrp ``wp_join_bool #[pStx] "fjoin_bool")
  let (_, gB1) ← gB.introN 4 [`J, `rc, `hrc01, `hrc1]
  let gB2 ← FC.runIsolated gB1 fun _ => Elab.Tactic.Grind.liftGrindM (dsimpGoalWpExpr gB1)
  let (_, gE1) ← gE.introN 3 [`J, `hTrue, `hFalse]
  replaceMainGoal [gB2, gE1]

@[grind_tactic grindFjoinBool] public def evalGrindFjoinBool : GrindTactic := fun stx => do
  let `(grind| fjoin_bool $pStx) := stx | throwUnsupportedSyntax
  let g ← Elab.Tactic.Grind.getMainGoal
  let parent := (← g.mvarId.getDecl).lctx
  let (mGrp, _, _) ← g.mvarId.withContext (exposeGroupGoal g.mvarId)
  let (gB, gE) ← mGrp.withContext (refineRule2 mGrp ``wp_join_bool #[pStx] "fjoin_bool")
  let (_, gB1) ← gB.introN 4 [`J, `rc, `hrc01, `hrc1]
  let gB2 ← Elab.Tactic.Grind.liftGrindM (dsimpGoalWpExpr gB1)
  let (_, gE1) ← gE.introN 3 [`J, `hTrue, `hFalse]
  Elab.Tactic.Grind.replaceMainGoal (← FC.C0Stepper.childGoals g parent [gB2, gE1])

@[tactic tacFjoinFwd] public def evalTacFjoinFwd : Tactic := fun _ => do
  let root ← getMainGoal
  let gEntry ← fjoinFwdCore root
  replaceMainGoal [gEntry]

@[grind_tactic grindFjoinFwd] public def evalGrindFjoinFwd : GrindTactic := fun _ => do
  let g ← Elab.Tactic.Grind.getMainGoal
  let parent := (← g.mvarId.getDecl).lctx
  let gEntry ← fjoinFwdCore g.mvarId
  Elab.Tactic.Grind.replaceMainGoal (← FC.C0Stepper.childGoals g parent [gEntry])

@[tactic tacFjoinElif] public def evalTacFjoinElif : Tactic := fun _ => do
  let root ← getMainGoal
  let gEntry ← fjoinFwdCore root
  setGoals [gEntry]
  evalTactic (← `(tactic| wp_unfold; refine ⟨fun _ => ?_, fun _ => ?_⟩))

@[tactic tacFwhileVars] public def evalTacFwhileVars : Tactic := fun stx => do
  let `(tactic| fwhile_vars (μ := $muStx) (inv := $invStx)) := stx | throwUnsupportedSyntax
  let root ← getMainGoal
  let (mGrp, _, grpE) ← root.withContext (exposeGroupGoal root)
  let some ts ← mGrp.withContext (extractGroupSingleSigTs? grpE)
    | throwError "fwhile_vars: expected 1-block `Expr.group (sig := [ts])`"
  let some n ← mGrp.withContext (listExprLen? ts)
    | throwError "fwhile_vars: could not determine loop variable arity"
  let ruleName : Name ← match n with
    | 1 => pure ``wp_loop_vars1
    | 2 => pure ``wp_loop_vars2
    | 3 => pure ``wp_loop_vars3
    | 4 => pure ``wp_loop_vars4
    | 5 => pure ``wp_loop_vars5
    | 6 => pure ``wp_loop_vars6
    | _ => throwError "fwhile_vars: unsupported arity {n} (supports 1..6)"
  let (gB, gE) ← mGrp.withContext (refineRule2 mGrp ruleName #[muStx, invStx] "fwhile_vars")
  let userNames := extractFunBinderNames invStx (n + 1)
  let names : List Name :=
    if userNames.length == n + 1 then `J :: userNames ++ [`hBack, `hInv] else []
  let (fvs, gB1) ← gB.introN (n + 4) names
  let gB2 ← FC.runIsolated gB1 fun _ => Elab.Tactic.Grind.liftGrindM (dsimpGoalWpExpr gB1)
  let (_, gB3) ← gB2.revert #[fvs[n + 3]!]
  let (_, gE1) ← gE.introN 2 [`J, `hJ]
  replaceMainGoal [gB3, gE1]

@[tactic tacFjoinVars] public def evalTacFjoinVars : Tactic := fun stx => do
  let `(tactic| fjoin_vars (inv := $invStx)) := stx | throwUnsupportedSyntax
  let root ← getMainGoal
  let (mGrp, _, grpE) ← root.withContext (exposeGroupGoal root)
  let some ts ← mGrp.withContext (extractGroupSingleSigTs? grpE)
    | throwError "fjoin_vars: expected 1-block `Expr.group (sig := [ts])`"
  let some n ← mGrp.withContext (listExprLen? ts)
    | throwError "fjoin_vars: could not determine join variable arity"
  let ruleName : Name ← match n with
    | 1 => pure ``wp_join_vars1
    | 2 => pure ``wp_join_vars2
    | 3 => pure ``wp_join_vars3
    | 4 => pure ``wp_join_vars4
    | _ => throwError "fjoin_vars: unsupported arity {n} (supports 1..4)"
  let (gB, gE) ← mGrp.withContext (refineRule2 mGrp ruleName #[invStx] "fjoin_vars")
  let userNames := extractFunBinderNames invStx (n + 1)
  let names : List Name :=
    if userNames.length == n + 1 then `J :: userNames ++ [`hInv] else []
  let (fvs, gB1) ← gB.introN (n + 3) names
  let gB2 ← FC.runIsolated gB1 fun _ => Elab.Tactic.Grind.liftGrindM (dsimpGoalWpExpr gB1)
  let (_, gB3) ← gB2.revert #[fvs[n + 2]!]
  let (_, gE1) ← gE.introN 2 [`J, `hJ]
  replaceMainGoal [gB3, gE1]

end

end LeanQbe.T.FC.Ext
