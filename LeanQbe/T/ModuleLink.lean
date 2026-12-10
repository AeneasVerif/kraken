/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Module

/-!
# Generic Acyclic Module Linking, Prefix Restriction, and Environment Extension (`ModuleLink`)

Arch-free core combinators for composing verified acyclic `ModuleOk` modules without
re-proving function WPs:
- `Module.link M₁ M₂`: concatenates `M₁.fns ++ M₂.fns`, keeping `M₁.externs` and `exits := []`.
- `Env.linkUnion M₁ Γ₁ M₂ Γ₂`: signature-disjoint union of `Γ₁` (on `M₁.sigs`) and `Γ₂`
  (on `M₂.fns.map Fn.sig`).
- `ModuleOk.link`: composes `ModuleOk Γ₁ M₁` and `ModuleOk Γ₂ M₂` whenever names are disjoint,
  `M₂.externs ⊆ M₁.sigs`, and every `M₂` extern row refines `Γ₁`.
- `ModuleOk.prefix`: restricts `ModuleOk Γ M` to any acyclic sub-module `M₀` with `M₀.fns ⊆ M.fns`
  (e.g. a prefix with fewer externs).
- `ModuleOk.extend_env`: lifts `ModuleOk Γ M` to a pointwise larger environment `Γ'` given extra
  WP proofs for newly enabled rows.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T

/-! ## 1. `callsOk` Monotonicity & List/Membership Helpers -/

mutual
private theorem expr_callsOk_mono {s₁ s₂ : List SigEntry} {ex : List Sym}
    (hsub : ∀ x ∈ s₁, x ∈ s₂) {rs : List Ty} :
    (e : Expr (fun _ => Unit) (fun _ => Unit) rs) →
    e.callsOk s₁ ex → e.callsOk s₂ ex
  | .let_ _ k, hc => expr_callsOk_mono hsub (k (Tup.units _)) hc
  | .load _ _ k, hc => expr_callsOk_mono hsub (k ()) hc
  | .store _ _ k, hc => expr_callsOk_mono hsub k hc
  | .call _ _ k, hc => ⟨hsub _ hc.1, expr_callsOk_mono hsub (k (Tup.units _)) hc.2⟩
  | .callTable _ _ _ k, hc =>
      ⟨fun f hf => hsub _ (hc.1 f hf), expr_callsOk_mono hsub (k (Tup.units _)) hc.2⟩
  | .jnz _ t e, hc => ⟨expr_callsOk_mono hsub t hc.1, expr_callsOk_mono hsub e hc.2⟩
  | .jump _ _, _ | .ret _, _ | .hlt, _ => trivial
  | .exit _ _, hc => hc
  | .group bodies k, hc =>
    ⟨blocks_callsOk_mono hsub (bodies (Tup.units _)) hc.1,
     expr_callsOk_mono hsub (k (Tup.units _)) hc.2⟩

private theorem blocks_callsOk_mono {s₁ s₂ : List SigEntry} {ex : List Sym}
    (hsub : ∀ x ∈ s₁, x ∈ s₂) {rs : List Ty} :
    {sig : List (List Ty)} → (bs : Blocks (fun _ => Unit) (fun _ => Unit) rs sig) →
    bs.callsOk s₁ ex → bs.callsOk s₂ ex
  | _, .nil, _ => trivial
  | _, .cons b bs, hc =>
    ⟨expr_callsOk_mono hsub (b (Tup.units _)) hc.1, blocks_callsOk_mono hsub bs hc.2⟩
end

private theorem fn_callsOk_mono {f : Fn} {s₁ s₂ : List SigEntry} {ex : List Sym}
    (hsub : ∀ x ∈ s₁, x ∈ s₂) (hc : f.callsOk s₁ ex) : f.callsOk s₂ ex :=
  expr_callsOk_mono hsub _ hc

/-- Unique function lookup by name inside a `Nodup`-named function list. -/
theorem fn_eq_of_mem_nodup :
    ∀ {fs : List Fn} {f₁ f₂ : Fn},
      (fs.map Fn.name).Nodup → f₁ ∈ fs → f₂ ∈ fs → f₁.name = f₂.name → f₁ = f₂
  | [], _, _, _, h1, _, _ => nomatch h1
  | _ :: _, f₁, f₂, hnd, h1, h2, hnm => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp h1 with rfl | h1' <;> rcases List.mem_cons.mp h2 with rfl | h2'
    · rfl
    · exact absurd (hnm ▸ List.mem_map_of_mem h2') hnd.1
    · exact absurd (hnm.symm ▸ List.mem_map_of_mem h1') hnd.1
    · exact fn_eq_of_mem_nodup hnd.2 h1' h2' hnm

private theorem split_append_elem {α : Type _} :
    ∀ {xs ys pre post : List α} {a : α},
      xs ++ ys = pre ++ a :: post →
      (∃ post₁, xs = pre ++ a :: post₁ ∧ post = post₁ ++ ys) ∨
      (∃ pre₂, ys = pre₂ ++ a :: post ∧ pre = xs ++ pre₂)
  | [], _, pre, post, a, h => Or.inr ⟨pre, h, rfl⟩
  | _ :: xs, ys, [], post, a, h => by
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
    exact Or.inl ⟨xs, by rw [h.1]; rfl, h.2.symm⟩
  | _ :: xs, ys, _ :: pre, post, a, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    rcases split_append_elem h.2 with ⟨post₁, hxs, hpost⟩ | ⟨pre₂, hys, hpre⟩
    · exact Or.inl ⟨post₁, by rw [h.1, hxs]; rfl, hpost⟩
    · exact Or.inr ⟨pre₂, hys, by rw [h.1, hpre]; rfl⟩

private theorem name_mem_of_sig_mem_fns {fs : List Fn} {f : Sym} {as bs : List Ty}
    (h : (f, as, bs) ∈ fs.map Fn.sig) : f ∈ fs.map Fn.name := by
  obtain ⟨fn, hfn, hsig⟩ := List.mem_map.mp h
  exact List.mem_map.mpr ⟨fn, hfn, congrArg Prod.fst hsig⟩

private theorem name_mem_of_sig_mem_module {M : Module} {f : Sym} {as bs : List Ty}
    (h : (f, as, bs) ∈ M.sigs) : f ∈ M.names := by
  rw [← sigs_map_fst M]
  exact List.mem_map.mpr ⟨(f, as, bs), h, rfl⟩

/-! ## 2. Module Linking (`Module.link`, `Env.linkUnion`, `ModuleOk.link`) -/

/-- Linked module concatenating `M₁.fns ++ M₂.fns`, keeping `M₁.externs` and `exits := []`. -/
@[expose] def Module.link (M₁ M₂ : Module) : Module :=
  { fns := M₁.fns ++ M₂.fns, externs := M₁.externs, exits := [] }

/-- Signature-disjoint environment union for `M₁.link M₂`: uses `Γ₁` on `M₁.sigs` and `Γ₂` on
`M₂.fns.map Fn.sig`. -/
@[expose] def Env.linkUnion (M₁ : Module) (Γ₁ : Env) (M₂ : Module) (Γ₂ : Env) : Env :=
  fun f as bs xs m Q X =>
    ((f, as, bs) ∈ M₁.sigs ∧ Γ₁ f as bs xs m Q X) ∨
    ((f, as, bs) ∈ M₂.fns.map Fn.sig ∧ Γ₂ f as bs xs m Q X)

theorem Env.linkUnion_inl {M₁ M₂ : Module} {Γ₁ Γ₂ : Env}
    {f : Sym} {as bs : List Ty} {xs : Tup Val as} {m : Mem 64} {Q : Post bs} {X : XPost}
    (hsig : (f, as, bs) ∈ M₁.sigs) (h : Γ₁ f as bs xs m Q X) :
    Env.linkUnion M₁ Γ₁ M₂ Γ₂ f as bs xs m Q X :=
  Or.inl ⟨hsig, h⟩

theorem Env.linkUnion_inr {M₁ M₂ : Module} {Γ₁ Γ₂ : Env}
    {f : Sym} {as bs : List Ty} {xs : Tup Val as} {m : Mem 64} {Q : Post bs} {X : XPost}
    (hsig : (f, as, bs) ∈ M₂.fns.map Fn.sig) (h : Γ₂ f as bs xs m Q X) :
    Env.linkUnion M₁ Γ₁ M₂ Γ₂ f as bs xs m Q X :=
  Or.inr ⟨hsig, h⟩

theorem Env.linkUnion_noExit {M₁ M₂ : Module} {Γ₁ Γ₂ : Env}
    (h1 : ∀ f as bs xs m Q X X',
      (f, as, bs) ∈ M₁.sigs → Γ₁ f as bs xs m Q X → Γ₁ f as bs xs m Q X')
    (h2 : ∀ f as bs xs m Q X X',
      (f, as, bs) ∈ M₂.fns.map Fn.sig → Γ₂ f as bs xs m Q X → Γ₂ f as bs xs m Q X') :
    ∀ f as bs xs m Q X X',
      Env.linkUnion M₁ Γ₁ M₂ Γ₂ f as bs xs m Q X →
      Env.linkUnion M₁ Γ₁ M₂ Γ₂ f as bs xs m Q X' := by
  intro f as bs xs m Q X X' h
  rcases h with ⟨hsig, hG⟩ | ⟨hsig, hG⟩
  · exact Or.inl ⟨hsig, h1 f as bs xs m Q X X' hsig hG⟩
  · exact Or.inr ⟨hsig, h2 f as bs xs m Q X X' hsig hG⟩

theorem Env.linkUnion_congr_left {M₁ M₁' M₂ : Module} {Γ₁ Γ₂ : Env}
    (hSigs : M₁.sigs = M₁'.sigs) :
    Env.linkUnion M₁ Γ₁ M₂ Γ₂ = Env.linkUnion M₁' Γ₁ M₂ Γ₂ := by
  funext f as bs xs m Q X
  simp only [Env.linkUnion, hSigs]

/-- Generic acyclic module linking: composes `ModuleOk Γ₁ M₁` and `ModuleOk Γ₂ M₂` into
`ModuleOk (Env.linkUnion M₁ Γ₁ M₂ Γ₂) (M₁.link M₂)` whenever `M₂`'s function names are disjoint
from `M₁.names`, every extern of `M₂` is provided by `M₁.sigs`, and every `M₂` extern contract
refines `Γ₁`. -/
theorem ModuleOk.link {Γ₁ Γ₂ : Env} {M₁ M₂ : Module}
    (hOk₁ : ModuleOk Γ₁ M₁) (hOk₂ : ModuleOk Γ₂ M₂)
    (hEx₁ : M₁.exits = []) (hEx₂ : M₂.exits = [])
    (hDisj : ∀ s ∈ M₂.fns.map Fn.name, s ∉ M₁.names)
    (hExtSub : ∀ s ∈ M₂.externs.map Extern.sig, s ∈ M₁.sigs)
    (hExtRef : ∀ e ∈ M₂.externs, ∀ xs m Q X,
      Γ₂ e.name e.as e.rs xs m Q X → Γ₁ e.name e.as e.rs xs m Q X) :
    ModuleOk (Env.linkUnion M₁ Γ₁ M₂ Γ₂) (M₁.link M₂) := by
  obtain ⟨hndF₁, hndE₁, hdisjFE₁⟩ := List.nodup_append.mp hOk₁.nodup
  have hndF₂ : (M₂.fns.map Fn.name).Nodup := (List.nodup_append.mp hOk₂.nodup).1
  refine ⟨?_, fun pre fn post hsplit => ?_⟩
  · change ((M₁.fns ++ M₂.fns).map Fn.name ++ M₁.externs.map Extern.name).Nodup
    rw [List.map_append, List.nodup_append]
    refine ⟨?_, hndE₁, fun a ha b hb hab => ?_⟩
    · rw [List.nodup_append]
      exact ⟨hndF₁, hndF₂, fun a ha b hb hab =>
        hDisj b hb (hab ▸ List.mem_append_left _ ha)⟩
    · rcases List.mem_append.mp ha with ha₁ | ha₂
      · exact hdisjFE₁ a ha₁ b hb hab
      · exact hDisj a ha₂ (hab ▸ List.mem_append_right _ hb)
  · change M₁.fns ++ M₂.fns = pre ++ fn :: post at hsplit
    rcases split_append_elem hsplit with ⟨post₁, hM₁, _⟩ | ⟨pre₂, hM₂, rfl⟩
    · have hfnOk := hOk₁.fnsOk pre fn post₁ hM₁
      have hcalls : fn.callsOk (pre.map Fn.sig ++ M₁.externs.map Extern.sig) [] :=
        hEx₁ ▸ hfnOk.2.1
      have hfnName₁ : fn.name ∈ M₁.names :=
        List.mem_append_left _
          (by rw [hM₁, List.map_append]; exact List.mem_append_right _ List.mem_cons_self)
      refine ⟨hfnOk.1, hcalls, fun xs m Q X hs => ?_⟩
      have hsp₁ : Γ₁ fn.name fn.as fn.rs xs m Q X :=
        hs.elim And.right fun ⟨h2, _⟩ =>
          absurd hfnName₁ (hDisj fn.name (name_mem_of_sig_mem_fns h2))
      have hwp := hOk₁.wp_restrict hM₁ hsp₁
      refine wp_env_agree_of_callsOk
        (hfnOk.1 Val (fun _ => Unit) Cont (fun _ => Unit) xs (Tup.units fn.as))
        hfnOk.2.1 (fun g as bs hg ys m' P' E hG => ?_) m hwp
      rcases List.mem_append.mp hg with hpre | hext
      · have hgsig : (g, as, bs) ∈ M₁.sigs :=
          List.mem_append_left _ (by rw [hM₁, List.map_append]; exact List.mem_append_left _ hpre)
        exact Or.inl ⟨hgsig, hG.2⟩
      · exact Or.inl ⟨List.mem_append_right _ hext, hG.2⟩
    · have hfnOk := hOk₂.fnsOk pre₂ fn post hM₂
      have hfnName₂ : fn.name ∈ M₂.fns.map Fn.name := by
        rw [hM₂, List.map_append]
        exact List.mem_append_right _ List.mem_cons_self
      have hcalls : fn.callsOk ((M₁.fns ++ pre₂).map Fn.sig ++ M₁.externs.map Extern.sig) [] := by
        refine fn_callsOk_mono (fun s hs => ?_) (hEx₂ ▸ hfnOk.2.1)
        rw [List.map_append]
        rcases List.mem_append.mp hs with hpre | hext
        · exact List.mem_append_left _ (List.mem_append_right _ hpre)
        · rcases List.mem_append.mp (hExtSub s hext) with hM₁f | hM₁e
          · exact List.mem_append_left _ (List.mem_append_left _ hM₁f)
          · exact List.mem_append_right _ hM₁e
      refine ⟨hfnOk.1, hcalls, fun xs m Q X hs => ?_⟩
      have hsp₂ : Γ₂ fn.name fn.as fn.rs xs m Q X :=
        hs.elim (fun ⟨h1, _⟩ => absurd (name_mem_of_sig_mem_module h1) (hDisj fn.name hfnName₂))
          And.right
      have hwp := hOk₂.wp_restrict hM₂ hsp₂
      refine wp_env_agree_of_callsOk
        (hfnOk.1 Val (fun _ => Unit) Cont (fun _ => Unit) xs (Tup.units fn.as))
        hfnOk.2.1 (fun g as bs hg ys m' P' E hG => ?_) m hwp
      rcases List.mem_append.mp hg with hpre | hext
      · have hgsig : (g, as, bs) ∈ M₂.fns.map Fn.sig := by
          rw [hM₂, List.map_append]
          exact List.mem_append_left _ hpre
        exact Or.inr ⟨hgsig, hG.2⟩
      · obtain ⟨e, he, hsig⟩ := List.mem_map.mp hext
        rcases Prod.mk.inj hsig with ⟨rfl, hrest⟩
        rcases Prod.mk.inj hrest with ⟨rfl, rfl⟩
        exact Or.inl ⟨hExtSub e.sig hext, hExtRef e he ys m' P' E hG.2⟩

/-! ## 3. Prefix / Sub-Module Restriction & Environment Extension -/

/-- Restrict `ModuleOk Γ M` to any acyclic sub-module `M₀` whose functions belong to `M.fns`
(in particular any prefix of `M.fns` with fewer externs). -/
theorem ModuleOk.prefix {Γ : Env} {M M₀ : Module}
    (hM : ModuleOk Γ M) (hchk : M₀.checkAcyclic = true)
    (hsub : ∀ fn ∈ M₀.fns, fn ∈ M.fns) :
    ModuleOk Γ M₀ :=
  Module.moduleOk_of_checkAcyclic hchk
    (fun fn hfn => by
      obtain ⟨pre, post, hsp⟩ := List.append_of_mem (hsub fn hfn)
      exact (hM.fnsOk pre fn post hsp).1)
    (fun fn hfn => by
      obtain ⟨pre, post, hsp⟩ := List.append_of_mem (hsub fn hfn)
      exact (hM.fnsOk pre fn post hsp).2.2)

/-- Lift `ModuleOk Γ M` to a pointwise larger environment `Γ'` given extra WP proofs for any
newly enabled rows. -/
theorem ModuleOk.extend_env {Γ Γ' : Env} {M : Module}
    (hM : ModuleOk Γ M)
    (hle : ∀ f as bs xs m Q X, Γ f as bs xs m Q X → Γ' f as bs xs m Q X)
    (hextra : ∀ pre fn post, M.fns = pre ++ fn :: post →
      ∀ xs m Q X, Γ' fn.name fn.as fn.rs xs m Q X →
        Γ fn.name fn.as fn.rs xs m Q X ∨ Func.wp Γ' fn.body xs m Q X) :
    ModuleOk Γ' M := by
  refine ⟨hM.nodup, fun pre fn post hsplit => ?_⟩
  have ⟨hwf, hcalls, hwp⟩ := hM.fnsOk pre fn post hsplit
  refine ⟨hwf, hcalls, fun xs m Q X h' => ?_⟩
  rcases hextra pre fn post hsplit xs m Q X h' with h | hwp'
  · exact wp_env_agree_of_callsOk
      (hwf Val (fun _ => Unit) Cont (fun _ => Unit) xs (Tup.units fn.as))
      hcalls (fun g as bs _ ys m' P' E hG => hle g as bs ys m' P' E hG) m (hwp xs m Q X h)
  · exact hwp'

/-- Structural `Fn.Wf` projection from `ModuleOk`. -/
theorem ModuleOk.wf_mem {Γ : Env} {M : Module} (hM : ModuleOk Γ M) {fn : Fn} (hfn : fn ∈ M.fns) :
    fn.Wf := by
  obtain ⟨pre, post, hsp⟩ := List.append_of_mem hfn
  exact (hM.fnsOk pre fn post hsp).1

/-- Per-function `Func.wp` projection from `ModuleOk`. -/
theorem ModuleOk.wp_mem {Γ : Env} {M : Module} (hM : ModuleOk Γ M) {fn : Fn} (hfn : fn ∈ M.fns)
    {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs} {X : XPost}
    (hs : Γ fn.name fn.as fn.rs xs m Q X) :
    Func.wp Γ fn.body xs m Q X := by
  obtain ⟨pre, post, hsp⟩ := List.append_of_mem hfn
  exact (hM.fnsOk pre fn post hsp).2.2 xs m Q X hs

end LeanQbe.T
