/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.Rules

/-!
# Generic Call-Rename Transport (`Vibesat.Proofs.Lib.Rename`)

Relates two C0 expressions differing only by renaming a single callee symbol (`oldSym` → `newSym`)
and proves `wp_renameCall`: `wp (renameEnv Γ oldSym newSym) Q X e₁ m ↔ wp Γ Q X e₂ m`
(`0` `Proof.*` imports, `0` `public section`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Vibesat.Proofs.Lib

open LeanQbe.T

/-- Environment wrapper redirecting calls to `oldSym` onto `newSym`. -/
@[expose] public def renameEnv (Γ : Env) (oldSym newSym : Sym) : Env :=
  fun f as rs xs m Q X => Γ (if f == oldSym then newSym else f) as rs xs m Q X

mutual
/-- Structural relation between expressions differing only by `oldSym` → `newSym` call rename. -/
public inductive RenameCallRel (oldSym newSym : Sym) :
    ∀ {rs : List Ty}, Expr Val Cont rs → Expr Val Cont rs → Prop
  | ret {rs : List Ty} (a : Tup (Arg Val) rs) : RenameCallRel oldSym newSym (.ret a) (.ret a)
  | hlt {rs : List Ty} : RenameCallRel oldSym newSym (.hlt (rs := rs)) .hlt
  | let_ {bs rs : List Ty} (op : Op Val bs)
      {k₁ k₂ : Tup Val bs → Expr Val Cont rs}
      (hk : ∀ v, RenameCallRel oldSym newSym (k₁ v) (k₂ v)) :
      RenameCallRel oldSym newSym (.let_ op k₁) (.let_ op k₂)
  | load {t : Ty} {rs : List Ty} (a : Arg Val i64)
      {k₁ k₂ : Val t → Expr Val Cont rs}
      (hk : ∀ v, RenameCallRel oldSym newSym (k₁ v) (k₂ v)) :
      RenameCallRel oldSym newSym (.load t a k₁) (.load t a k₂)
  | store {t : Ty} {rs : List Ty} (v : Arg Val t) (a : Arg Val i64)
      {k₁ k₂ : Expr Val Cont rs} (hk : RenameCallRel oldSym newSym k₁ k₂) :
      RenameCallRel oldSym newSym (.store v a k₁) (.store v a k₂)
  | jnz {rs : List Ty} (c : Arg Val .bool) {t₁ t₂ e₁ e₂ : Expr Val Cont rs}
      (ht : RenameCallRel oldSym newSym t₁ t₂)
      (he : RenameCallRel oldSym newSym e₁ e₂) :
      RenameCallRel oldSym newSym (.jnz c t₁ e₁) (.jnz c t₂ e₂)
  | jump {ts rs : List Ty} (j : Cont ts) (as : Tup (Arg Val) ts) :
      RenameCallRel oldSym newSym (.jump (rs := rs) j as) (.jump j as)
  | group {rs : List Ty} {bss : List (List Ty)}
      {bs₁ bs₂ : Tup Cont bss → Blocks Val Cont rs bss}
      {e₁ e₂ : Tup Cont bss → Expr Val Cont rs}
      (hbs : ∀ js, RenameBlocksRel oldSym newSym (bs₁ js) (bs₂ js))
      (he : ∀ js, RenameCallRel oldSym newSym (e₁ js) (e₂ js)) :
      RenameCallRel oldSym newSym (.group bs₁ e₁) (.group bs₂ e₂)
  | call {as bs rs : List Ty} (f g : Sym) (args : Tup (Arg Val) as)
      {k₁ k₂ : Tup Val bs → Expr Val Cont rs}
      (hfg : g = if f == oldSym then newSym else f)
      (hk : ∀ v, RenameCallRel oldSym newSym (k₁ v) (k₂ v)) :
      RenameCallRel oldSym newSym (.call f args k₁) (.call g args k₂)
  | exit {cs rs : List Ty} (g : Sym) (as : Tup (Arg Val) cs) :
      RenameCallRel oldSym newSym (.exit (rs := rs) g as) (.exit g as)

/-- Structural relation between `Blocks` differing only by `oldSym` → `newSym` call rename. -/
public inductive RenameBlocksRel (oldSym newSym : Sym) :
    ∀ {rs : List Ty} {bss : List (List Ty)}, Blocks Val Cont rs bss → Blocks Val Cont rs bss → Prop
  | nil {rs : List Ty} : RenameBlocksRel oldSym newSym (rs := rs) .nil .nil
  | cons {rs ts : List Ty} {bss : List (List Ty)}
      {b₁ b₂ : Tup Val ts → Expr Val Cont rs}
      {bs₁ bs₂ : Blocks Val Cont rs bss}
      (hb : ∀ xs, RenameCallRel oldSym newSym (b₁ xs) (b₂ xs))
      (hbs : RenameBlocksRel oldSym newSym bs₁ bs₂) :
      RenameBlocksRel oldSym newSym (.cons b₁ bs₁) (.cons b₂ bs₂)
end

mutual
/-- `Closed` invariance across `RenameBlocksRel`. -/
public theorem closed_renameBlocks {Γ : Env} {oldSym newSym : Sym} {X : XPost} :
    ∀ {rs : List Ty} {bss : List (List Ty)}
      {bs₁ bs₂ : Blocks Val Cont rs bss} {Q : Post rs} {Js : Tup Cont bss},
      RenameBlocksRel oldSym newSym bs₁ bs₂ →
      (Closed (renameEnv Γ oldSym newSym) Q X bs₁ Js ↔ Closed Γ Q X bs₂ Js)
  | _, [], .nil, .nil, _, (), .nil => Iff.rfl
  | _, _ :: _, .cons _ _, .cons _ _, Q, (_, Js'), .cons hb hbs => by
    have ih := @closed_renameBlocks Γ oldSym newSym X _ _ _ _ Q Js' hbs
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun xs m hm => h1 xs m ((wp_renameCall (hb xs)).2 hm), ih.1 h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun xs m hm => h1 xs m ((wp_renameCall (hb xs)).1 hm), ih.2 h2⟩

/-- `wp` transport across `RenameCallRel`. -/
public theorem wp_renameCall {Γ : Env} {oldSym newSym : Sym} {X : XPost} :
    ∀ {rs : List Ty} {e₁ e₂ : Expr Val Cont rs},
      RenameCallRel oldSym newSym e₁ e₂ →
      ∀ {Q : Post rs} {m : Mem 64},
        wp (renameEnv Γ oldSym newSym) Q X e₁ m ↔ wp Γ Q X e₂ m
  | _, _, _, .ret _, _, _ => Iff.rfl
  | _, _, _, .hlt, _, _ => Iff.rfl
  | _, _, _, .let_ _ hk, _, _ =>
    ⟨fun h => Op.wp_mono (fun r hr => (wp_renameCall (hk r)).1 hr) h,
     fun h => Op.wp_mono (fun r hr => (wp_renameCall (hk r)).2 hr) h⟩
  | _, _, _, .load _ hk, _, _ =>
    ⟨fun ⟨v, hv, cont⟩ => ⟨v, hv, (wp_renameCall (hk v)).1 cont⟩,
     fun ⟨v, hv, cont⟩ => ⟨v, hv, (wp_renameCall (hk v)).2 cont⟩⟩
  | _, _, _, .store _ _ hk, _, _ =>
    ⟨fun ⟨hs, cont⟩ => ⟨hs, (wp_renameCall hk).1 cont⟩,
     fun ⟨hs, cont⟩ => ⟨hs, (wp_renameCall hk).2 cont⟩⟩
  | _, _, _, .jnz _ ht he, _, _ =>
    ⟨fun ⟨h1, h2⟩ => ⟨fun hc => (wp_renameCall ht).1 (h1 hc),
        fun hc => (wp_renameCall he).1 (h2 hc)⟩,
     fun ⟨h1, h2⟩ => ⟨fun hc => (wp_renameCall ht).2 (h1 hc),
        fun hc => (wp_renameCall he).2 (h2 hc)⟩⟩
  | _, _, _, .jump _ _, _, _ => Iff.rfl
  | _, _, _, .group hbs he, _, _ => by
    constructor
    · intro h Js hCl
      have hc := (closed_renameBlocks (hbs Js)).2 hCl
      exact (wp_renameCall (he Js)).1 (h Js hc)
    · intro h Js hCl
      have hc := (closed_renameBlocks (hbs Js)).1 hCl
      exact (wp_renameCall (he Js)).2 (h Js hc)
  | _, _, _, .call f g args hfg hk, _, _ => by
    subst hfg
    constructor
    · rintro ⟨P, E, hcall, hP, hE⟩
      exact ⟨P, E, hcall, fun r m' hp => (wp_renameCall (hk r)).1 (hP r m' hp), hE⟩
    · rintro ⟨P, E, hcall, hP, hE⟩
      exact ⟨P, E, hcall, fun r m' hp => (wp_renameCall (hk r)).2 (hP r m' hp), hE⟩
  | _, _, _, .exit _ _, _, _ => Iff.rfl
end

end LeanQbe.T.Examples.Vibesat.Proofs.Lib
