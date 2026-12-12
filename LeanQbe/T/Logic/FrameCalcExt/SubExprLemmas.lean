/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.Mem

/-!
# Pure `maxRecDepth`-Free Projection Lemmas (`FrameCalcExt.SubExprLemmas`)

Pure `<= std3` projection helpers (`exprJnzT`..`exprGroupBody`), equational/WP lemmas
(`exprJnzT_jnz`..`func_wp_eq`), and `c0SubexprStep`/`c0SubexprCut` syntax categories split
out of `SubExpr.lean` so proof modules share a zero-`meta` kernel lemma surface.
-/

set_option autoImplicit false

namespace LeanQbe.T.FC.Ext

public section

open LeanQbe.T

@[expose, reducible] def exprJnzT {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} :
    Expr V L rs → Expr V L rs | .jnz _ t _ => t | e => e
@[expose, reducible] def exprJnzF {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} :
    Expr V L rs → Expr V L rs | .jnz _ _ e => e | e => e
@[expose, reducible] def exprStoreK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} :
    Expr V L rs → Expr V L rs | .store _ _ k => k | e => e
@[expose, reducible] def exprLetK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (ts : List Ty) (x : Tup V ts) : Expr V L rs → Expr V L rs
  | @Expr.let_ _ _ _ ts' _ k =>
    if h : ts' = ts then k (cast (congrArg (Tup V) h.symm) x) else Expr.hlt
  | _ => Expr.hlt
@[expose, reducible] def exprRoAddrK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (x : V i64) : Expr V L rs → Expr V L rs
  | .roAddr _ k => k x
  | _ => Expr.hlt
@[expose, reducible] def exprLoadK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (t : Ty) (x : V t) : Expr V L rs → Expr V L rs
  | Expr.load t' _ k =>
    if h : t' = t then k (cast (congrArg V h.symm) x) else Expr.hlt
  | _ => Expr.hlt
@[expose, reducible] def exprCallK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (bs : List Ty) (x : Tup V bs) : Expr V L rs → Expr V L rs
  | @Expr.call _ _ _ _ _ bs' _ k _ =>
    if h : bs' = bs then k (cast (congrArg (Tup V) h.symm) x) else Expr.hlt
  | _ => Expr.hlt
@[expose, reducible] def exprCallTableK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (bs : List Ty) (x : Tup V bs) : Expr V L rs → Expr V L rs
  | @Expr.callTable _ _ _ _ _ bs' _ _ k =>
    if h : bs' = bs then k (cast (congrArg (Tup V) h.symm) x) else Expr.hlt
  | _ => Expr.hlt
@[expose, reducible] def exprStackallocBody {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (ts : List Ty) (p : V i64) (done : L ts) : Expr V L rs → Expr V L rs
  | @Expr.stackalloc _ _ _ _ _ ts' body _ =>
    if h : ts' = ts then body p (cast (congrArg L h.symm) done) else Expr.hlt
  | _ => Expr.hlt
@[expose, reducible] def exprStackallocK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (ts : List Ty) (x : Tup V ts) : Expr V L rs → Expr V L rs
  | @Expr.stackalloc _ _ _ _ _ ts' _ k =>
    if h : ts' = ts then k (cast (congrArg (Tup V) h.symm) x) else Expr.hlt
  | _ => Expr.hlt
@[expose, reducible] def exprGroupEntry {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (sig : List (List Ty)) (js : Tup L sig) : Expr V L rs → Expr V L rs
  | @Expr.group _ _ _ sig' _ k =>
    if h : sig' = sig then k (cast (congrArg (Tup L) h.symm) js) else Expr.hlt
  | _ => Expr.hlt
@[expose, reducible] def exprGroupBody {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (sig : List (List Ty)) (js : Tup L sig) (ts : List Ty)
    (i : Member ts sig) (xs : Tup V ts) : Expr V L rs → Expr V L rs
  | @Expr.group _ _ _ sig' bodies _ =>
    if h : sig' = sig then
      (cast (congrArg (Blocks V L rs) h)
        (bodies (cast (congrArg (Tup L) h.symm) js))).get i xs
    else Expr.hlt
  | _ => Expr.hlt
theorem exprJnzT_jnz {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (c : Arg V .bool) (t e : Expr V L rs) : exprJnzT (.jnz c t e) = t := rfl
theorem exprJnzF_jnz {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (c : Arg V .bool) (t e : Expr V L rs) : exprJnzF (.jnz c t e) = e := rfl
theorem exprStoreK_store {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} {t : Ty}
    (v : Arg V t) (a : Arg V i64) (k : Expr V L rs) : exprStoreK (.store v a k) = k := rfl
theorem exprLetK_let {V : Ty → Type} {L : List Ty → Type} {rs ts : List Ty}
    (op : Op V ts) (k : Tup V ts → Expr V L rs) (x : Tup V ts) :
    exprLetK ts x (.let_ op k) = k x := by
  simp [exprLetK]
theorem exprRoAddrK_roAddr {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (sym : Sym) (k : V i64 → Expr V L rs) (x : V i64) :
    exprRoAddrK x (.roAddr sym k) = k x := rfl
theorem exprLoadK_load {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} {t : Ty}
    (a : Arg V i64) (k : V t → Expr V L rs) (x : V t) :
    exprLoadK t x (.load t a k) = k x := by
  simp [exprLoadK]
theorem exprCallK_call {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (f : Sym) {as bs : List Ty} {hint : InlineHint} (args : Tup (Arg V) as)
    (k : Tup V bs → Expr V L rs) (x : Tup V bs) :
    exprCallK bs x (.call f (hint := hint) args k) = k x := by
  simp [exprCallK]
theorem exprCallTableK_callTable {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (tbl : CallTable) {as bs : List Ty} (idx : Arg V i32) (args : Tup (Arg V) as)
    (k : Tup V bs → Expr V L rs) (x : Tup V bs) :
    exprCallTableK bs x (.callTable tbl idx args k) = k x := by
  simp [exprCallTableK]
theorem exprStackallocBody_stackalloc {V : Ty → Type} {L : List Ty → Type} {rs ts : List Ty}
    (size align : Nat) (body : V i64 → L ts → Expr V L rs)
    (k : Tup V ts → Expr V L rs) (p : V i64) (done : L ts) :
    exprStackallocBody ts p done (.stackalloc size align body k) = body p done := by
  simp [exprStackallocBody]
theorem exprStackallocK_stackalloc {V : Ty → Type} {L : List Ty → Type} {rs ts : List Ty}
    (size align : Nat) (body : V i64 → L ts → Expr V L rs)
    (k : Tup V ts → Expr V L rs) (x : Tup V ts) :
    exprStackallocK ts x (.stackalloc size align body k) = k x := by
  simp [exprStackallocK]
theorem exprGroupEntry_group {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    {sig : List (List Ty)} (bodies : Tup L sig → Blocks V L rs sig)
    (k : Tup L sig → Expr V L rs) (js : Tup L sig) :
    exprGroupEntry sig js (.group bodies k) = k js := by
  simp [exprGroupEntry]
theorem exprGroupBody_group {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    {sig : List (List Ty)} (bodies : Tup L sig → Blocks V L rs sig)
    (k : Tup L sig → Expr V L rs) (js : Tup L sig)
    {ts : List Ty} (i : Member ts sig) (xs : Tup V ts) :
    exprGroupBody sig js ts i xs (.group bodies k) = (bodies js).get i xs := by
  simp [exprGroupBody]
theorem blocks_get_here {V : Ty → Type} {L : List Ty → Type} {rs ts : List Ty}
    {sig : List (List Ty)} (b : Tup V ts → Expr V L rs) (bs : Blocks V L rs sig)
    (xs : Tup V ts) : Blocks.get (.cons b bs) .here xs = b xs := rfl
theorem blocks_get_there {V : Ty → Type} {L : List Ty → Type} {rs ts ts' : List Ty}
    {sig : List (List Ty)} (b : Tup V ts' → Expr V L rs) (bs : Blocks V L rs sig)
    (i : Member ts sig) (xs : Tup V ts) :
    Blocks.get (.cons b bs) (.there i) xs = Blocks.get bs i xs := rfl
theorem wp_blocks_get_here {Γ : Env} {rs ts : List Ty} {sig : List (List Ty)}
    {Q : Post rs} {X : XPost} {m : Mem 64}
    (b : Tup Val ts → Expr Val Cont rs) (bs : Blocks Val Cont rs sig) (xs : Tup Val ts)
    (h : wp Γ Q X (b xs) m) : wp Γ Q X (Blocks.get (.cons b bs) .here xs) m := h
theorem wp_blocks_get_there {Γ : Env} {rs ts ts' : List Ty} {sig : List (List Ty)}
    {Q : Post rs} {X : XPost} {m : Mem 64}
    (b : Tup Val ts' → Expr Val Cont rs) (bs : Blocks Val Cont rs sig)
    (i : Member ts sig) (xs : Tup Val ts) (h : wp Γ Q X (Blocks.get bs i xs) m) :
    wp Γ Q X (Blocks.get (.cons b bs) (.there i) xs) m := h
theorem wp_congr_expr {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {e₁ e₂ : Expr Val Cont rs} (heq : e₁ = e₂) (h : wp Γ Q X e₂ m) :
    wp Γ Q X e₁ m := heq ▸ h
theorem func_wp_eq {as rs : List Ty} {Γ : Env} {fn : Func as rs} {args : Tup Val as}
    {m : Mem 64} {Q : Post rs} {X : XPost} {e : Expr Val Cont rs}
    (heq : @fn Val Cont args = e) (h : wp Γ Q X e m) : Func.wp Γ fn args m Q X := by
  unfold Func.wp; rw [heq]; exact h
theorem wpRo_blocks_get_here {ro : RoState} {Γ : Env} {rs ts : List Ty} {sig : List (List Ty)}
    {Q : Post rs} {X : XPost} {m : Mem 64}
    (b : Tup Val ts → Expr Val Cont rs) (bs : Blocks Val Cont rs sig) (xs : Tup Val ts)
    (h : wpRo ro Γ Q X (b xs) m) : wpRo ro Γ Q X (Blocks.get (.cons b bs) .here xs) m := h
theorem wpRo_blocks_get_there {ro : RoState} {Γ : Env} {rs ts ts' : List Ty}
    {sig : List (List Ty)} {Q : Post rs} {X : XPost} {m : Mem 64}
    (b : Tup Val ts' → Expr Val Cont rs) (bs : Blocks Val Cont rs sig)
    (i : Member ts sig) (xs : Tup Val ts) (h : wpRo ro Γ Q X (Blocks.get bs i xs) m) :
    wpRo ro Γ Q X (Blocks.get (.cons b bs) (.there i) xs) m := h
theorem wpRo_congr_expr {ro : RoState} {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {e₁ e₂ : Expr Val Cont rs} (heq : e₁ = e₂) (h : wpRo ro Γ Q X e₂ m) :
    wpRo ro Γ Q X e₁ m := heq ▸ h
theorem func_wpRo_eq {as rs : List Ty} {ro : RoState} {Γ : Env} {fn : Func as rs}
    {args : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost} {e : Expr Val Cont rs}
    (heq : @fn Val Cont args = e) (h : wpRo ro Γ Q X e m) :
    Func.wpRo ro Γ fn args m Q X := by
  unfold Func.wpRo; rw [heq]; exact h

declare_syntax_cat c0SubexprStep
syntax ident (ppSpace str)? (ppSpace num)? : c0SubexprStep
declare_syntax_cat c0SubexprCut
syntax (&"raw" ppSpace)? ident " at " "[" c0SubexprStep,* "]" : c0SubexprCut

end

end LeanQbe.T.FC.Ext
