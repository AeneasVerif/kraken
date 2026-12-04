module

public import LeanQbe.T.Logic.C0StepRules
public import LeanQbe.T.Logic.FrameCalc.Std.Loop
public import LeanQbe.T.Logic.FrameCalc.HeadOpRules

/-!
# `C0HeadStepRules`: Compatibility Shim + Early-Return Guard Head Lemmas

Re-exports `FC.Head.head_wp_*` (under `LeanQbe.T.C0HeadStep`), `ControlComb` (`wp_while_record*`),
and `FrameCalc.Std.Join` (`wp_join_*`), and defines `LeanQbe.T.C0HeadStep.head_wp_guard_*`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.C0HeadStep

open LeanQbe.T

theorem head_wp_guard_true {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : Arg Val .bool} {vc : Bool} {eExit eLive : Expr Val Cont rs}
    (hc : c.val = vc) (hexit : vc = true → wp Γ Q X eExit m)
    (hlive : vc = false → wp Γ Q X eLive m) :
    wp Γ Q X (.jnz c eExit eLive) m :=
  ⟨fun h => hexit (hc ▸ h), fun h => hlive (hc ▸ h)⟩

theorem head_wp_guard_false {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : Arg Val .bool} {vc : Bool} {eLive eExit : Expr Val Cont rs}
    (hc : c.val = vc) (hlive : vc = true → wp Γ Q X eLive m)
    (hexit : vc = false → wp Γ Q X eExit m) :
    wp Γ Q X (.jnz c eLive eExit) m :=
  ⟨fun h => hlive (hc ▸ h), fun h => hexit (hc ▸ h)⟩

theorem head_wp_guard_ret_true {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : Arg Val .bool} {vc : Bool} {args : Tup (Arg Val) rs} {vs : Tup Val rs}
    {eLive : Expr Val Cont rs}
    (hc : c.val = vc) (hvs : vals args = vs) (hret : vc = true → Q vs m)
    (hlive : vc = false → wp Γ Q X eLive m) :
    wp Γ Q X (.jnz c (.ret args) eLive) m := by
  subst hc; subst hvs; exact ⟨hret, hlive⟩

theorem head_wp_guard_ret_false {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : Arg Val .bool} {vc : Bool} {eLive : Expr Val Cont rs} {args : Tup (Arg Val) rs}
    {vs : Tup Val rs}
    (hc : c.val = vc) (hvs : vals args = vs) (hlive : vc = true → wp Γ Q X eLive m)
    (hret : vc = false → Q vs m) :
    wp Γ Q X (.jnz c eLive (.ret args)) m := by
  subst hc; subst hvs; exact ⟨hlive, hret⟩

theorem head_wp_guard_exit_true {Γ : Env} {rs as : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {c : Arg Val .bool} {vc : Bool} {f : Sym} {args : Tup (Arg Val) as}
    {vs : Tup Val as} {eLive : Expr Val Cont rs}
    (hc : c.val = vc) (hvs : vals args = vs) (hexit : vc = true → X f as vs m)
    (hlive : vc = false → wp Γ Q X eLive m) :
    wp Γ Q X (.jnz c (.exit f args) eLive) m := by
  subst hc; subst hvs; exact ⟨hexit, hlive⟩

theorem head_wp_guard_exit_false {Γ : Env} {rs as : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {c : Arg Val .bool} {vc : Bool} {eLive : Expr Val Cont rs} {f : Sym}
    {args : Tup (Arg Val) as} {vs : Tup Val as}
    (hc : c.val = vc) (hvs : vals args = vs) (hlive : vc = true → wp Γ Q X eLive m)
    (hexit : vc = false → X f as vs m) :
    wp Γ Q X (.jnz c eLive (.exit f args)) m := by
  subst hc; subst hvs; exact ⟨hlive, hexit⟩

theorem head_wp_guard_jump_true {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {c : Arg Val .bool} {vc : Bool} {J : Cont ts} {args : Tup (Arg Val) ts}
    {vs : Tup Val ts} {eLive : Expr Val Cont rs}
    (hc : c.val = vc) (hvs : vals args = vs) (hjump : vc = true → J vs m)
    (hlive : vc = false → wp Γ Q X eLive m) :
    wp Γ Q X (.jnz c (.jump J args) eLive) m := by
  subst hc; subst hvs; exact ⟨hjump, hlive⟩

theorem head_wp_guard_jump_false {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {c : Arg Val .bool} {vc : Bool} {eLive : Expr Val Cont rs} {J : Cont ts}
    {args : Tup (Arg Val) ts} {vs : Tup Val ts}
    (hc : c.val = vc) (hvs : vals args = vs) (hlive : vc = true → wp Γ Q X eLive m)
    (hjump : vc = false → J vs m) :
    wp Γ Q X (.jnz c eLive (.jump J args)) m := by
  subst hc; subst hvs; exact ⟨hlive, hjump⟩

theorem head_wp_guard_skip_false {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : Arg Val .bool} {e₁ e₂ : Expr Val Cont rs}
    (hc : c.val = false) (hlive : wp Γ Q X e₂ m) :
    wp Γ Q X (.jnz c e₁ e₂) m :=
  ⟨fun h => Bool.noConfusion (hc.symm.trans h), fun _ => hlive⟩

theorem head_wp_guard_skip_true {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : Arg Val .bool} {e₁ e₂ : Expr Val Cont rs}
    (hc : c.val = true) (hlive : wp Γ Q X e₁ m) :
    wp Γ Q X (.jnz c e₁ e₂) m :=
  ⟨fun _ => hlive, fun h => Bool.noConfusion (hc.symm.trans h)⟩

end LeanQbe.T.C0HeadStep

end
