/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.FrameCalc.Std.Join
public import LeanQbe.T.Logic.FrameCalc.Std.Loop

/-!
# Pure Loop & Join WP Combinator Lemmas (`FrameCalcExt.LoopTacticLemmas`)

Pure `<= std3` join/loop weakest-precondition combinators (`wp_join0`, `wp_join0_same*`,
`wp_join_same*`, `wp_loop_inv*`, `wp_while_break_state`, `cont_of_tup_eq`) split out of
`LoopTactic.lean` so proof modules and tactic engines share a zero-`meta` kernel lemma surface.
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

end

end LeanQbe.T.FC.Ext
