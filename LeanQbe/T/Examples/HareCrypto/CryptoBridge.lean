/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Module
public import LeanQbe.T.ModuleLink
public import LeanQbe.T.Frontend.Hare.CompileSound
public import LeanQbe.T.Frontend.Hare.Notation
public import LeanQbe.T.Examples.Crypto.Sha256.Program
public import LeanQbe.T.Examples.Crypto.Sha256.Spec
public import LeanQbe.T.Examples.Crypto.ChaChaPoly.CoreProofs
public import LeanQbe.T.Examples.Crypto.Ed25519.Program
public import LeanQbe.T.Examples.Crypto.Ed25519.Spec
public import LeanQbe.T.Examples.Crypto.X25519.Proofs2
public import LeanQbe.T.Native.Portable
import LeanQbe.T.Frontend.Hare.Lemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Rules
import LeanQbe.T.WfLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.WPGenLemmas
import LeanQbe.T.WPGenConjLemmas
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.LimbGrind

/-!
# Verified Hare Crypto Composition Layer (`CryptoBridge`)
Arch-free (`0` X64/Arm64 imports, `<= std3`, file-disjoint from `Hare/*` and `Crypto/*`):
1. `Module.linkExits` / `ModuleOk.linkExits`: link verified C modules under `Hare` (`hare_abort`).
2. `HareExtModule`: extern-aware Hare Core PHOAS compiler targeting `LeanQbe.T.Module`.
3. Verified CT-free `Sha256` & `Ed25519` core `ModuleOk` bridges.
4. Verified Hare crypto wrappers (`<= 6` GPR args, `<= 2` ret regs, bounds checks, `defer` zero). -/
set_option autoImplicit false

/-! ## 1. Exit-Preserving Module Linking (`Module.linkExits` & `ModuleOk.linkExits`) -/
namespace LeanQbe.T
section LinkExitsHelpers
private abbrev LEUV : Ty → Type := fun _ => Unit
private abbrev LEUL : List Ty → Type := fun _ => Unit
mutual
  private theorem expr_callsOk_mono_exits {a₁ a₂ : List SigEntry} {ex₁ ex₂ : List Sym}
      (ha : ∀ s ∈ a₁, s ∈ a₂) (hx : ∀ x ∈ ex₁, x ∈ ex₂) {rs : List Ty} :
      ∀ (e : Expr LEUV LEUL rs), e.callsOk a₁ ex₁ → e.callsOk a₂ ex₂
    | .let_ _ k, h => expr_callsOk_mono_exits ha hx (k _) h
    | .load _ _ k, h => expr_callsOk_mono_exits ha hx (k ()) h
    | .store _ _ k, h => expr_callsOk_mono_exits ha hx k h
    | .call _ _ k, ⟨hm, hk⟩ => ⟨ha _ hm, expr_callsOk_mono_exits ha hx (k _) hk⟩
    | .jnz _ t e, ⟨ht, he⟩ =>
        ⟨expr_callsOk_mono_exits ha hx t ht, expr_callsOk_mono_exits ha hx e he⟩
    | .jump _ _, _ | .ret _, _ | .hlt, _ => trivial | .exit f _, hf => hx f hf
    | .group bodies k, ⟨hb, hk⟩ =>
        ⟨blocks_callsOk_mono_exits ha hx (bodies _) hb, expr_callsOk_mono_exits ha hx (k _) hk⟩
  private theorem blocks_callsOk_mono_exits {a₁ a₂ : List SigEntry} {ex₁ ex₂ : List Sym}
      (ha : ∀ s ∈ a₁, s ∈ a₂) (hx : ∀ x ∈ ex₁, x ∈ ex₂) {rs : List Ty} : ∀ {sig : List (List Ty)}
      (bs : Blocks LEUV LEUL rs sig), bs.callsOk a₁ ex₁ → bs.callsOk a₂ ex₂
    | [], .nil, _ => trivial
    | _ :: _, .cons b bs, h =>
        ⟨expr_callsOk_mono_exits ha hx (b _) h.1, blocks_callsOk_mono_exits ha hx bs h.2⟩
end
private theorem fn_callsOk_mono_exits {fn : Fn} {a₁ a₂ : List SigEntry} {ex₁ ex₂ : List Sym}
    (ha : ∀ s ∈ a₁, s ∈ a₂) (hx : ∀ x ∈ ex₁, x ∈ ex₂) (hc : fn.callsOk a₁ ex₁) :
    fn.callsOk a₂ ex₂ := expr_callsOk_mono_exits ha hx _ hc
private theorem split_append_elem_ex {α : Type _} : ∀ {xs ys pre post : List α} {a : α},
      xs ++ ys = pre ++ a :: post → (∃ post₁, xs = pre ++ a :: post₁ ∧ post = post₁ ++ ys) ∨
      (∃ pre₂, ys = pre₂ ++ a :: post ∧ pre = xs ++ pre₂)
  | [], _, pre, _, _, h => Or.inr ⟨pre, h, rfl⟩
  | _ :: xs, _, [], _, _, h => by
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
      exact Or.inl ⟨xs, by rw [h.1]; rfl, h.2.symm⟩
  | _ :: _, _, _ :: _, _, _, h => by
      simp only [List.cons_append, List.cons.injEq] at h
      rcases split_append_elem_ex h.2 with ⟨post₁, hxs, hpost⟩ | ⟨pre₂, hys, hpre⟩
      · exact Or.inl ⟨post₁, by rw [h.1, hxs]; rfl, hpost⟩
      · exact Or.inr ⟨pre₂, hys, by rw [h.1, hpre]; rfl⟩
private theorem name_mem_of_sig_mem_fns_ex {fs : List Fn} {f : Sym} {as bs : List Ty}
    (h : (f, as, bs) ∈ fs.map Fn.sig) : f ∈ fs.map Fn.name := by
  obtain ⟨fn, hfn, hsig⟩ := List.mem_map.mp h
  exact List.mem_map.mpr ⟨fn, hfn, congrArg Prod.fst hsig⟩
private theorem name_mem_of_sig_mem_mod_ex {M : Module} {f : Sym} {as bs : List Ty}
    (h : (f, as, bs) ∈ M.sigs) : f ∈ M.names := by
  rw [← sigs_map_fst M]; exact List.mem_map.mpr ⟨_, h, rfl⟩
end LinkExitsHelpers
/-- Link lower provider module `M₁` with upper caller module `M₂`, resolving `M₂.externs` against
`M₁.sigs` while preserving both modules' exit symbols (`M₁.exits ++ M₂.exits`). -/
@[expose] public def Module.linkExits (M₁ M₂ : Module) : Module :=
  { fns := M₁.fns ++ M₂.fns, externs := M₁.externs, exits := M₁.exits ++ M₂.exits }
/-- Left-module inclusion into `Env.linkUnion`. -/
public theorem Env.linkUnion_left {M₁ M₂ : Module} {Γ₁ Γ₂ : Env} {fn : Fn} (hfn : fn ∈ M₁.fns)
    {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs} {X : XPost}
    (h : Γ₁ fn.name fn.as fn.rs xs m Q X) :
    Env.linkUnion M₁ Γ₁ M₂ Γ₂ fn.name fn.as fn.rs xs m Q X :=
  Or.inl ⟨List.mem_append_left _ (List.mem_map_of_mem hfn), h⟩
/-- Right-module inclusion into `Env.linkUnion`. -/
public theorem Env.linkUnion_right {M₁ M₂ : Module} {Γ₁ Γ₂ : Env} {fn : Fn} (hfn : fn ∈ M₂.fns)
    {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs} {X : XPost}
    (h : Γ₂ fn.name fn.as fn.rs xs m Q X) :
    Env.linkUnion M₁ Γ₁ M₂ Γ₂ fn.name fn.as fn.rs xs m Q X :=
  Or.inr ⟨List.mem_map_of_mem hfn, h⟩
/-- General exit-preserving compositional module-linking theorem: extends `ModuleOk.link` from
exit-free modules to arbitrary `M₁.exits` and `M₂.exits` (in particular linking verified `0`-exit
crypto modules below `Hare` modules with `exits = ["hare_abort"]`). -/
public theorem ModuleOk.linkExits {Γ₁ Γ₂ : Env} {M₁ M₂ : Module} (hOk₁ : ModuleOk Γ₁ M₁)
    (hOk₂ : ModuleOk Γ₂ M₂) (hDisj : ∀ s ∈ M₂.fns.map Fn.name, s ∉ M₁.names)
    (hExtSub : ∀ s ∈ M₂.externs.map Extern.sig, s ∈ M₁.sigs)
    (hExtRef : ∀ e ∈ M₂.externs, ∀ xs m P E,
      Γ₂ e.name e.as e.rs xs m P E → Γ₁ e.name e.as e.rs xs m P E) :
    ModuleOk (Env.linkUnion M₁ Γ₁ M₂ Γ₂) (M₁.linkExits M₂) := by
  have hNodup₁ := hOk₁.nodup; have hNodup₂ := hOk₂.nodup
  rw [Module.namesNodup, Module.names, List.nodup_append] at hNodup₁ hNodup₂
  have hNodupLinked : (M₁.linkExits M₂).namesNodup := by
    rw [Module.namesNodup, Module.names]
    show (List.map Fn.name (M₁.fns ++ M₂.fns) ++ List.map Extern.name M₁.externs).Nodup
    rw [List.map_append, List.nodup_append]
    refine ⟨List.nodup_append.mpr ⟨hNodup₁.1, hNodup₂.1, fun a ha b hb hab => by
      subst hab; exact hDisj a hb (List.mem_append_left _ ha)⟩, hNodup₁.2.1,
      fun a ha b hb hab => by
        subst hab; rcases List.mem_append.mp ha with h1 | h2
        { exact hNodup₁.2.2 a h1 a hb rfl }; exact hDisj a h2 (List.mem_append_right _ hb)⟩
  refine ⟨hNodupLinked, fun pre fn post hsplit => ?_⟩
  change M₁.fns ++ M₂.fns = pre ++ fn :: post at hsplit
  rcases split_append_elem_ex hsplit with ⟨post₁, hM₁, rfl⟩ | ⟨pre₂, hM₂, rfl⟩
  · have hfnOk := hOk₁.fnsOk pre fn post₁ hM₁
    have hfnName₁ : fn.name ∈ M₁.fns.map Fn.name := by
      rw [hM₁, List.map_append]; exact List.mem_append_right _ List.mem_cons_self
    refine ⟨hfnOk.1, fn_callsOk_mono_exits (fun _ h => h) (fun _ h => List.mem_append_left _ h)
        hfnOk.2.1, fun xs m Q X hs => ?_⟩
    have hsp₁ : Γ₁ fn.name fn.as fn.rs xs m Q X := hs.elim And.right fun ⟨h2, _⟩ =>
      absurd (List.mem_append_left _ hfnName₁) (hDisj fn.name (name_mem_of_sig_mem_fns_ex h2))
    refine wp_env_agree_of_callsOk (hfnOk.1 Val (fun _ => Unit) Cont (fun _ => Unit) xs
        (Tup.units fn.as)) hfnOk.2.1
      (fun g as bs hg ys m' P' E hG => ?_) m (hOk₁.wp_restrict hM₁ hsp₁)
    rcases List.mem_append.mp hg with hpre | hext
    · have hgsig : (g, as, bs) ∈ M₁.sigs := List.mem_append_left _
        (by rw [hM₁, List.map_append]; exact List.mem_append_left _ hpre)
      exact Or.inl ⟨hgsig, hG.2⟩
    · exact Or.inl ⟨List.mem_append_right _ hext, hG.2⟩
  · have hfnOk := hOk₂.fnsOk pre₂ fn post hM₂
    have hfnName₂ : fn.name ∈ M₂.fns.map Fn.name := by
      rw [hM₂, List.map_append]; exact List.mem_append_right _ List.mem_cons_self
    have hcalls : fn.callsOk ((M₁.fns ++ pre₂).map Fn.sig ++ M₁.externs.map Extern.sig)
        (M₁.exits ++ M₂.exits) := by
      refine fn_callsOk_mono_exits (fun s hs => ?_) (fun _ h => List.mem_append_right _ h) hfnOk.2.1
      rw [List.map_append]; rcases List.mem_append.mp hs with hpre | hext
      · exact List.mem_append_left _ (List.mem_append_right _ hpre)
      · rcases List.mem_append.mp (hExtSub s hext) with hM₁f | hM₁e
        · exact List.mem_append_left _ (List.mem_append_left _ hM₁f)
        · exact List.mem_append_right _ hM₁e
    refine ⟨hfnOk.1, hcalls, fun xs m Q X hs => ?_⟩
    have hsp₂ : Γ₂ fn.name fn.as fn.rs xs m Q X := hs.elim
      (fun ⟨h1, _⟩ => absurd (name_mem_of_sig_mem_mod_ex h1) (hDisj fn.name hfnName₂)) And.right
    refine wp_env_agree_of_callsOk (hfnOk.1 Val (fun _ => Unit) Cont (fun _ => Unit) xs
        (Tup.units fn.as)) hfnOk.2.1
      (fun g as bs hg ys m' P' E hG => ?_) m (hOk₂.wp_restrict hM₂ hsp₂)
    rcases List.mem_append.mp hg with hpre | hext
    · have hgsig : (g, as, bs) ∈ M₂.fns.map Fn.sig := by
        rw [hM₂, List.map_append]; exact List.mem_append_left _ hpre
      exact Or.inr ⟨hgsig, hG.2⟩
    · obtain ⟨e, he, hsig⟩ := List.mem_map.mp hext; rcases Prod.mk.inj hsig with ⟨rfl, hrest⟩
      rcases Prod.mk.inj hrest with ⟨rfl, rfl⟩
      exact Or.inl ⟨hExtSub e.sig hext, hExtRef e he ys m' P' E hG.2⟩
end LeanQbe.T

/-! ## 2. Extern-Enabled Hare Core Module Compiler (`HareExtModule`) -/
namespace LeanQbe.T.Examples.HareCrypto
open Std.ExtHashMap
open LeanQbe.T (Sym Ty Env Post XPost Cont Tup TRel Member SigEntry Fn Extern Module ModuleOk wp)
open LeanQbe.T.Frontend.Hare
open LeanQbe.T.ProofUtil
public section
/-- Hare runtime value carrier (disambiguated from `LeanQbe.T.Val`). -/
abbrev HVal := Frontend.Hare.Val
/-- Hare semantic join label carrier. -/
abbrev HSemLabel := Frontend.Hare.Label
/-- Compiled QBE scalar value carrier (`LeanQbe.T.Val`). -/
abbrev HQVal := Frontend.Hare.QVal
/-- External C/QBE function declaration callable from a `HareExtModule`. -/
structure ExtDecl where
  name : Sym
  as : List HareTy
  r : HareTy
  deriving DecidableEq
/-- Compile an `ExtDecl` to its flattened `LeanQbe.T.Extern` signature. -/
@[expose] public def ExtDecl.toExtern (d : ExtDecl) : Extern :=
  { name := d.name, as := HareTy.toQbeTysList d.as, rs := d.r.toQbeTys }
/-- A closed Hare Core module parameterized by external declarations `exts` (`Tup` of handles)
and exporting `exports`. Reuses `Hare.Module` unchanged for strict file-disjointness. -/
structure HareExtModule (exts : List ExtDecl) (exports : List FnSig) : Type 1 where
  build : ∀ (V : HareTy → Type) (L : HareTy → Type) (F : List HareTy → HareTy → Type),
    Tup (fun d : ExtDecl => F d.as d.r) exts → Frontend.Hare.Module V L F exports
/-- Tuple of external `HFn` symbol names matching `exts`. -/
@[expose] public def extSymTup : (exts : List ExtDecl) → Tup (fun d : ExtDecl => HFn d.as d.r) exts
  | [] => () | d :: ds => (d.name, extSymTup ds)
/-- Canonical `seen` seed preserving `"hare_abort"` and every external symbol name. -/
@[expose] public def extSeenSeed (exts : List ExtDecl) : List Sym :=
  hareAbortSym :: exts.map ExtDecl.name
/-- External `FnCtx` pairing corresponding handles across two instantiations of `exts`. -/
@[expose] public def extFnCtx {F₁ F₂ : List HareTy → HareTy → Type} : (es : List ExtDecl) →
    Tup (fun d : ExtDecl => F₁ d.as d.r) es → Tup (fun d : ExtDecl => F₂ d.as d.r) es → FnCtx F₁ F₂
  | [], (), () => [] | d :: ds, (x₁, xs₁), (x₂, xs₂) => ⟨(d.as, d.r), x₁, x₂⟩ :: extFnCtx ds xs₁ xs₂
/-- Parametric well-formedness predicate for `HareExtModule exts exports`: any two instantiations
with external handles paired by `extFnCtx` satisfy `Hare.Module.Wf`. -/
@[expose] public def HareExtModule.Wf {exts : List ExtDecl} {exports : List FnSig}
    (M : HareExtModule exts exports) : Prop :=
  ∀ (V₁ V₂ L₁ L₂ : HareTy → Type) (F₁ F₂ : List HareTy → HareTy → Type)
    (f₁ : Tup (fun d : ExtDecl => F₁ d.as d.r) exts)
    (f₂ : Tup (fun d : ExtDecl => F₂ d.as d.r) exts),
    Frontend.Hare.Module.Wf (extFnCtx exts f₁ f₂) (M.build V₁ L₁ F₁ f₁) (M.build V₂ L₂ F₂ f₂)
/-- Compile a `HareExtModule` to `LeanQbe.T.Module` with `externs` and `exits = ["hare_abort"]`. -/
@[expose] public def HareExtModule.toT {exts : List ExtDecl} {exports : List FnSig}
    (M : HareExtModule exts exports) : Module := let seen0 := extSeenSeed exts
  let m0 := M.build (fun _ => Unit) (fun _ => Unit) HFn (extSymTup exts)
  { fns := (Frontend.Hare.Module.fnSigs seen0 m0).zipIdx.map fun ((sym, as, r), i) =>
      { name := sym, as := HareTy.toQbeTysList as, rs := r.toQbeTys
        body := fun {V L} xs => Frontend.Hare.Module.fnBody as r xs i 0 seen0
          (M.build (HVar V) (HLabel L) HFn (extSymTup exts)) }
    externs := exts.map ExtDecl.toExtern, exits := [hareAbortSym] }
/-- Exported target IR symbol names of a compiled `HareExtModule`. -/
@[expose] public def HareExtModule.exportSyms {exts : List ExtDecl} {exports : List FnSig}
    (M : HareExtModule exts exports) : Tup (fun sig : FnSig => HFn sig.1 sig.2) exports :=
  Frontend.Hare.Module.exportSyms (extSeenSeed exts)
    (M.build (fun _ => Unit) (fun _ => Unit) HFn (extSymTup exts))
/-- Acyclic module WP of `M : HareExtModule` under external specifications `extSpecs`. -/
@[expose] public def HareExtModule.Wp {exts : List ExtDecl} {exports : List FnSig}
    (M : HareExtModule exts exports) (extSpecs : Tup (fun d : ExtDecl => FnSpec d.as d.r) exts)
    (specs : Tup (fun sig : FnSig => FnSpec sig.1 sig.2) exports) : Prop :=
  Frontend.Hare.Module.Wp (M.build HVal HSemLabel FnSpec extSpecs) specs
/-- Inductive ext-call refinement predicate matching every declaration in `exts`. -/
@[expose] public def ExtSpecsOk (Γext : Env) : (exts : List ExtDecl)
    → Tup (fun d : ExtDecl => FnSpec d.as d.r) exts → Prop
  | [], () => True | d :: _, (sp, sps) => FnOk Γext d.as d.r sp d.name ∧ ExtSpecsOk Γext _ sps
/-- Unified environment for a compiled `HareExtModule`: internal `envOfSpecs Fs` plus guarded
external contracts `(f ∈ exts) ∧ Γext`. -/
@[expose] public def hareExtEnv (exts : List ExtDecl) (Γext : Env) (Fs : List AnyHareSpec) : Env :=
  fun f as bs xs m Q X =>
    envOfSpecs Fs f as bs xs m Q X ∨ (f ∈ exts.map ExtDecl.name ∧ Γext f as bs xs m Q X)
end
section HareExtCompileProofs
private theorem hareExtEnv_fnCtx_rel {exts : List ExtDecl} {Γext : Env} {Fs : List AnyHareSpec} :
    ∀ {es : List ExtDecl} {sps : Tup (fun d => FnSpec d.as d.r) es}, (∀ d ∈ es, d ∈ exts) →
      ExtSpecsOk Γext es sps → ∀ p ∈ extFnCtx es sps (extSymTup es),
        FnOk (hareExtEnv exts Γext Fs) p.1.1 p.1.2 p.2.1 p.2.2
  | [], (), _, _, _, hp => nomatch hp
  | d :: _, (_, _), hsub, ⟨hd, hrest⟩, _, hp => by
      cases hp with
      | head => exact fun args xs m P E hrel hS =>
          Or.inr ⟨List.mem_map_of_mem (hsub d List.mem_cons_self), hd args xs m P E hrel hS⟩
      | tail _ hp' =>
          exact hareExtEnv_fnCtx_rel (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) hrest _ hp'
private theorem ext_fnCtx_eq : ∀ (es : List ExtDecl) p,
      p ∈ extFnCtx es (extSymTup es) (extSymTup es) → p.2.1 = p.2.2
  | [], _, hp => nomatch hp
  | _ :: ds, _, hp => by cases hp with | head => rfl | tail _ hp' => exact ext_fnCtx_eq ds _ hp'
private theorem hareExtEnv_fnOk {exts : List ExtDecl} {Γext : Env} {Fs : List AnyHareSpec}
    {S : AnyHareSpec} (hmem : S ∈ Fs) : FnOk (hareExtEnv exts Γext Fs) S.as S.r S.spec S.sym :=
  fun args _ _ P E hrel hS =>
    Or.inl ⟨S, hmem, rfl, rfl, rfl, args, P, E, hrel, hS, fun v _ _ hr hp => ⟨v, hr, hp⟩,
      fun a _ he => ⟨a, rfl, rfl, he⟩⟩
private theorem ext_trel_fnOk_mono {Γ : Env} : ∀ {exports : List FnSig}
      {specs fs₁ : Tup (fun sig : FnSig => FnSpec sig.1 sig.2) exports}
      {fs₂ : Tup (fun sig : FnSig => HFn sig.1 sig.2) exports},
      TRel (fun _ spec f => ∀ args m Q A, spec args m Q A → f args m Q A) specs fs₁ →
      TRel (fun sig f₁ f₂ => FnOk Γ sig.1 sig.2 f₁ f₂) fs₁ fs₂ →
      TRel (fun sig spec sym => FnOk Γ sig.1 sig.2 spec sym) specs fs₂
  | [], (), (), (), .nil, .nil => .nil
  | _ :: _, _, _, _, .cons hab hrest, .cons hf hfs =>
      .cons (fun args xs m P E hrel hS => hf args xs m P E hrel (hab args m P E hS))
        (ext_trel_fnOk_mono hrest hfs)
private theorem ext_module_wp_exists {exports : List FnSig} :
    ∀ {m₁ : Frontend.Hare.Module HVal HSemLabel FnSpec exports}
      {m₂ : Frontend.Hare.Module (fun _ => Unit) (fun _ => Unit) HFn exports},
      Frontend.Hare.Module.Sim (L₁ := HSemLabel) (L₂ := fun _ => Unit) (fun _ _ _ => True)
        (fun _ _ _ _ => True) m₁ m₂ →
      ∀ (seen : List Sym) {specs : Tup (fun sig : FnSig => FnSpec sig.1 sig.2) exports},
        Frontend.Hare.Module.Wp m₁ specs → ∃ Fs, Frontend.Hare.Module.WpWith Fs seen m₁ specs
  | _, _, .letFn name _ hk, seen, _, ⟨F, hF, hrest⟩ =>
      let sym := freshSym seen name
      let ⟨Fs, hFs⟩ := ext_module_wp_exists (hk F sym trivial) (sym :: seen) hrest
      ⟨⟨sym, _, _, F⟩ :: Fs, F, rfl, hF, hFs⟩
  | _, _, .export_ _, _, _, hw => ⟨[], hw⟩
private theorem ext_module_toT_walk {exports : List FnSig} {exts : List ExtDecl} {Γext : Env}
    {FsAll : List AnyHareSpec} : ∀ {m₁ : Frontend.Hare.Module HVal HSemLabel FnSpec exports}
      {m₂ : Frontend.Hare.Module (HVar HQVal) (HLabel Cont) HFn exports}
      {m₀ : Frontend.Hare.Module (fun _ => Unit) (fun _ => Unit) HFn exports},
      Frontend.Hare.Module.Sim VarRel (FnOk (hareExtEnv exts Γext FsAll)) m₁ m₂ →
      Frontend.Hare.Module.Sim (L₁ := fun _ => Unit) (L₂ := HLabel Cont) (fun _ _ _ => True)
        (fun _ _ f₁ f₂ => f₁ = f₂) m₀ m₂ →
      ∀ (j : Nat) (seen : List Sym) (Fs : List AnyHareSpec)
        {specs : Tup (fun sig : FnSig => FnSpec sig.1 sig.2) exports}, (∀ S ∈ Fs, S ∈ FsAll) →
        Frontend.Hare.Module.WpWith Fs seen m₁ specs →
        Frontend.Hare.Module.fnSigs seen m₀ = Fs.map (fun S => (S.sym, S.as, S.r)) ∧
        (∀ (k : Nat) (S : AnyHareSpec), Fs[k]? = some S →
          ∀ (xs : Tup HQVal (HareTy.toQbeTysList S.as)) (m : Mem 64) (Q : QPost S.r.toQbeTys)
            (X : XPost), fnSpecToT S.spec xs m Q X → LeanQbe.T.wp (hareExtEnv exts Γext FsAll) Q X
            (Frontend.Hare.Module.fnBody S.as S.r xs (j + k) j seen m₂) m) ∧
        TRel (fun sig spec sym => FnOk (hareExtEnv exts Γext FsAll) sig.1 sig.2 spec sym)
          specs (Frontend.Hare.Module.exportSyms seen m₀)
  | _, _, _, .letFn name hb hk, .letFn _ _ hk0, j, seen, Fs, _, hsub, hw => by
      cases Fs with
      | nil => exact hw.elim
      | cons S Fs' =>
          obtain ⟨F, rfl, hF, hw'⟩ := hw; let sym := freshSym seen name
          obtain ⟨hsigs, hbodies, hexps⟩ := ext_module_toT_walk (hk F sym
            (hareExtEnv_fnOk (hsub _ List.mem_cons_self))) (hk0 sym sym rfl) (j + 1) (sym :: seen)
            Fs' (fun S' hS' => hsub S' (List.mem_cons_of_mem _ hS')) hw'
          refine ⟨congrArg ((sym, _, _) :: ·) hsigs, ?_, hexps⟩; intro k S' hget xs m Q X hspec
          cases k with
          | zero =>
              cases hget; obtain ⟨args, P, E, hrel, hS, hP, hE⟩ := hspec
              simp only [Nat.add_zero, Frontend.Hare.Module.fnBody, ↓reduceIte]
              have hxs := trel_splitArgTup_of_valRelList (by rwa [vals_tupVarsToArgs])
              exact (hb LabelSim args _ hxs).toT_wp .nil
                (fun v xv m' hr hp => hP v (vals xv) m' hr hp)
                (fun v xv m' hr hp => hP v (vals xv) m' hr hp) hE (hF args m P E hS)
          | succ k =>
              have hne : j ≠ j + 1 + k := by omega
              have hadd : j + (k + 1) = j + 1 + k := by omega
              dsimp only [Frontend.Hare.Module.fnBody]; simp only [hadd, hne, ↓reduceIte]
              exact hbodies k S' hget xs m Q X hspec
  | _, _, _, .export_ hfs, .export_ hfs0, _, _, Fs, _, _, hw => by
      cases Fs with
      | cons => exact hw.elim
      | nil =>
          have hEq : ∀ {es : List FnSig} {a b : Tup (fun sig : FnSig => HFn sig.1 sig.2) es},
              TRel (fun _ f₁ f₂ => f₁ = f₂) a b → a = b := by
            intro es a b h; induction h with | nil => rfl | cons h1 _ ih => subst h1; subst ih; rfl
          rw [hEq hfs0]; exact ⟨rfl, fun _ _ h => by simp at h, ext_trel_fnOk_mono hw hfs⟩
private theorem ext_mem_unique_anySpec : ∀ {Fs : List AnyHareSpec}, (Fs.map AnyHareSpec.sym).Nodup →
      ∀ {S₁ S₂ : AnyHareSpec}, S₁ ∈ Fs → S₂ ∈ Fs → S₁.sym = S₂.sym → S₁ = S₂
  | [], _, _, _, h, _, _ => nomatch h
  | a :: rest, hnd, S₁, S₂, h1, h2, heq => by
      rw [List.map_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.mp h1 with rfl | h1' <;> rcases List.mem_cons.mp h2 with rfl | h2'
      · rfl
      · exact absurd (heq ▸ List.mem_map.mpr ⟨S₂, h2', rfl⟩) hnd.1
      · exact absurd (heq.symm ▸ List.mem_map.mpr ⟨S₁, h1', rfl⟩) hnd.1
      · exact ext_mem_unique_anySpec hnd.2 h1' h2' heq
private theorem ext_argRel_weaken {V₁ V₂ : Ty → Type} {G G' : LeanQbe.T.Ctx V₁ V₂}
    (hsub : ∀ p ∈ G, p ∈ G') :
    ∀ {ts : List Ty} {xs : Tup (LeanQbe.T.Arg V₁) ts} {ys : Tup (LeanQbe.T.Arg V₂) ts},
      TRel (LeanQbe.T.ArgRel G) xs ys → TRel (LeanQbe.T.ArgRel G') xs ys
  | [], (), (), .nil => .nil
  | _ :: _, _, _, .cons h1 h2 => by
      refine .cons ?_ (ext_argRel_weaken hsub h2)
      cases h1 with | var hm => exact .var (hsub _ hm) | imm v => exact .imm v
private theorem ext_trel_tupVarsToArgs {V₁ V₂ : Ty → Type} {G : LeanQbe.T.Ctx V₁ V₂} :
    ∀ {ts : List Ty} (xs₁ : Tup V₁ ts) (xs₂ : Tup V₂ ts),
      TRel (LeanQbe.T.ArgRel (Tup.zip xs₁ xs₂ ++ G)) (tupVarsToArgs xs₁) (tupVarsToArgs xs₂)
  | [], (), () => .nil
  | _ :: _, (_, xs₁), (_, xs₂) =>
      .cons (.var List.mem_cons_self)
        (ext_argRel_weaken (fun _ hp => List.mem_cons_of_mem _ hp) (ext_trel_tupVarsToArgs xs₁ xs₂))
private theorem ext_trel_tupSplit {V₁ V₂ : Ty → Type} {G : LeanQbe.T.Ctx V₁ V₂} :
    ∀ {as bs : List Ty} {xs₁ : Tup (LeanQbe.T.Arg V₁) (as ++ bs)}
      {xs₂ : Tup (LeanQbe.T.Arg V₂) (as ++ bs)}, TRel (LeanQbe.T.ArgRel G) xs₁ xs₂ →
      TRel (LeanQbe.T.ArgRel G) (Frontend.Hare.tupSplit xs₁).1 (Frontend.Hare.tupSplit xs₂).1 ∧
      TRel (LeanQbe.T.ArgRel G) (Frontend.Hare.tupSplit xs₁).2 (Frontend.Hare.tupSplit xs₂).2
  | [], _, _, _, h => ⟨.nil, h⟩
  | _ :: _, _, (_, _), (_, _), .cons h1 h2 =>
      let ⟨h21, h22⟩ := ext_trel_tupSplit h2; ⟨.cons h1 h21, h22⟩
private theorem ext_trel_splitArgTup {V₁ V₂ : Ty → Type} {G : LeanQbe.T.Ctx V₁ V₂} :
    ∀ (as : List HareTy) {xs : Tup (LeanQbe.T.Arg V₁) (HareTy.toQbeTysList as)}
      {ys : Tup (LeanQbe.T.Arg V₂) (HareTy.toQbeTysList as)}, TRel (LeanQbe.T.ArgRel G) xs ys →
      TRel (fun _ => TRel (LeanQbe.T.ArgRel G)) (splitArgTup as xs) (splitArgTup as ys)
  | [], (), (), .nil => .nil
  | _ :: rest, _, _, h =>
      let ⟨h1, h2⟩ := ext_trel_tupSplit h; .cons h1 (ext_trel_splitArgTup rest h2)
private theorem ext_module_fnBody_wf {exports : List FnSig} {V₁ V₂ : Ty → Type}
    {L₁ L₂ : List Ty → Type} : ∀ {Gf : FnCtx HFn HFn}
      {m₁ : Frontend.Hare.Module (HVar V₁) (HLabel L₁) HFn exports}
      {m₂ : Frontend.Hare.Module (HVar V₂) (HLabel L₂) HFn exports},
      Frontend.Hare.Module.Wf Gf m₁ m₂ → (∀ p ∈ Gf, p.2.1 = p.2.2) →
      ∀ (as : List HareTy) (r : HareTy) (xs₁ : Tup V₁ (HareTy.toQbeTysList as))
        (xs₂ : Tup V₂ (HareTy.toQbeTysList as)) (i j : Nat) (seen : List Sym),
        LeanQbe.T.Wf (Tup.zip xs₁ xs₂) ([] : LeanQbe.T.Ctx L₁ L₂)
          (Frontend.Hare.Module.fnBody as r xs₁ i j seen m₁)
          (Frontend.Hare.Module.fnBody as r xs₂ i j seen m₂)
  | _, _, _, .export_ _, _, _, _, _, _, _, _, _ => .hlt
  | _, _, _, .letFn _ hb hk, hGf, as, r, xs₁, xs₂, i, j, seen => by
      dsimp only [Frontend.Hare.Module.fnBody]; split
      · split
        · next h =>
            rcases h with ⟨rfl, rfl⟩
            have hargs := ext_trel_splitArgTup _ (ext_trel_tupVarsToArgs (G := []) xs₁ xs₂)
            exact compileFuncBody_wf (hb _ _) (trel_zip_all (List.append_nil _ ▸ hargs)) hGf
        · exact .hlt
      · exact ext_module_fnBody_wf (hk _ _)
          (fun p hp => by cases hp with | head => rfl | tail _ hp' => exact hGf p hp')
          as r xs₁ xs₂ i (j + 1) _
/-- Every compiled function in `M.toT` is structurally well-formed (`LeanQbe.T.Fn.Wf`). -/
public theorem HareExtModule.toT_fns_wf {exts : List ExtDecl} {exports : List FnSig}
    (M : HareExtModule exts exports) (hwf : M.Wf) : ∀ fn ∈ M.toT.fns, fn.Wf := by
  intro fn hfn; simp only [HareExtModule.toT, List.mem_map] at hfn
  obtain ⟨⟨⟨sym, as, r⟩, i⟩, _, rfl⟩ := hfn; intro V₁ V₂ L₁ L₂ xs₁ xs₂
  have hModWf := hwf (HVar V₁) (HVar V₂) (HLabel L₁) (HLabel L₂) HFn HFn
    (extSymTup exts) (extSymTup exts)
  exact ext_module_fnBody_wf hModWf (ext_fnCtx_eq exts) as r xs₁ xs₂ i 0 (extSeenSeed exts)
/-- Explicit-`Fs` variant of `HareExtModule.toT_ok_with` avoiding existential packaging of `Fs`. -/
public theorem HareExtModule.toT_ok_fs {exts : List ExtDecl} {exports : List FnSig}
    (M : HareExtModule exts exports) (Γext : Env)
    {extSpecs : Tup (fun d : ExtDecl => FnSpec d.as d.r) exts}
    {specs : Tup (fun sig : FnSig => FnSpec sig.1 sig.2) exports} (Fs : List AnyHareSpec)
    (hwf : M.Wf) (hExtOk : ExtSpecsOk Γext exts extSpecs) (hchk : M.toT.checkAcyclic = true)
    (hFs : (M.build HVal HSemLabel FnSpec extSpecs).WpWith Fs (extSeenSeed exts) specs) :
    ModuleOk (hareExtEnv exts Γext Fs) M.toT ∧ Fs.map AnyHareSpec.sym = M.toT.fns.map Fn.name ∧
    TRel (fun sig spec sym => FnOk (hareExtEnv exts Γext Fs) sig.1 sig.2 spec sym)
      specs M.exportSyms := by
  have hSimWp : Frontend.Hare.Module.Sim VarRel (FnOk (hareExtEnv exts Γext Fs))
      (M.build HVal HSemLabel FnSpec extSpecs)
      (M.build (HVar HQVal) (HLabel Cont) HFn (extSymTup exts)) :=
    (hwf HVal (HVar HQVal) HSemLabel (HLabel Cont) FnSpec HFn extSpecs (extSymTup exts)).toSim
      (hareExtEnv_fnCtx_rel (fun _ h => h) hExtOk)
  have hSimBody : Frontend.Hare.Module.Sim (L₁ := fun _ => Unit) (L₂ := HLabel Cont)
      (fun _ _ _ => True) (fun _ _ f₁ f₂ => f₁ = f₂)
      (M.build (fun _ => Unit) (fun _ => Unit) HFn (extSymTup exts))
      (M.build (HVar HQVal) (HLabel Cont) HFn (extSymTup exts)) :=
    (hwf (fun _ => Unit) (HVar HQVal) (fun _ => Unit) (HLabel Cont) HFn HFn (extSymTup exts)
      (extSymTup exts)).toSim (ext_fnCtx_eq exts)
  obtain ⟨hsigs, hbodies, hexps⟩ :=
    ext_module_toT_walk (FsAll := Fs) hSimWp hSimBody 0 (extSeenSeed exts) Fs (fun _ h => h) hFs
  have hModNd : M.toT.namesNodup := Module.namesNodup_of_checkNamesNodup (by
    revert hchk; unfold Module.checkAcyclic; exact fun h => ((Bool.and_eq_true _ _).mp h).1)
  have hmap : M.toT.fns.map Fn.name = Fs.map AnyHareSpec.sym := by
    unfold HareExtModule.toT; simp only [List.map_map, Function.comp_def, hsigs]
    exact let rec go (k : Nat) : (xs : List AnyHareSpec) → ((xs.map (fun S : AnyHareSpec =>
        (S.sym, S.as, S.r))).zipIdx k).map (·.1.1) = xs.map AnyHareSpec.sym
      | [] => rfl | hd :: tl => congrArg (hd.sym :: ·) (go (k + 1) tl)
      go 0 Fs
  have hndSyms : (Fs.map AnyHareSpec.sym).Nodup := by
    rw [Module.namesNodup, Module.names, List.nodup_append] at hModNd; exact hmap ▸ hModNd.1
  refine ⟨?_, hmap.symm, hexps⟩
  refine Module.moduleOk_of_checkAcyclic hchk (M.toT_fns_wf hwf) (fun fn hmemFn xs m Q X hΓ => ?_)
  rcases hΓ with hEnv | ⟨hInExt, _⟩
  · simp only [HareExtModule.toT, List.mem_map] at hmemFn
    obtain ⟨⟨⟨sym, as, r⟩, i⟩, hmemZip, rfl⟩ := hmemFn
    have hi := List.mem_zipIdx_iff_getElem?.mp hmemZip; rw [hsigs, List.getElem?_map] at hi
    obtain ⟨⟨sym', as', r', spec'⟩, hS, hSeq⟩ := Option.map_eq_some_iff.mp hi
    simp only [Prod.mk.injEq] at hSeq; rcases hSeq with ⟨rfl, rfl, rfl⟩
    obtain ⟨S', hS'mem, hsymEq, has, hbs, hspec⟩ := hEnv
    have hEqS := ext_mem_unique_anySpec hndSyms hS'mem (List.mem_of_getElem? hS) hsymEq.symm
    subst hEqS; cases has; cases hbs; simpa only [Nat.zero_add, LeanQbe.T.Func.wp] using
      hbodies i ⟨sym', as', r', spec'⟩ hS xs m Q X hspec
  · rw [Module.namesNodup, Module.names, List.nodup_append] at hModNd
    exact absurd rfl (hModNd.2.2 fn.name (List.mem_map_of_mem hmemFn) fn.name
      (by simp only [HareExtModule.toT, List.map_map]; exact hInExt))
/-- Compile-and-verify soundness theorem for `HareExtModule`. -/
public theorem HareExtModule.toT_ok_with {exts : List ExtDecl} {exports : List FnSig}
    (M : HareExtModule exts exports) (Γext : Env)
    {extSpecs : Tup (fun d : ExtDecl => FnSpec d.as d.r) exts}
    {specs : Tup (fun sig : FnSig => FnSpec sig.1 sig.2) exports} (hwf : M.Wf)
    (hExtOk : ExtSpecsOk Γext exts extSpecs) (hchk : M.toT.checkAcyclic = true)
    (hwp : M.Wp extSpecs specs) : ∃ Fs : List AnyHareSpec,
      ModuleOk (hareExtEnv exts Γext Fs) M.toT ∧
      TRel (fun sig spec sym => FnOk (hareExtEnv exts Γext Fs) sig.1 sig.2 spec sym)
        specs M.exportSyms := by
  have hSimUnit : Frontend.Hare.Module.Sim (L₁ := HSemLabel) (L₂ := fun _ => Unit)
      (fun _ _ _ => True) (fun _ _ _ _ => True)
      (M.build HVal HSemLabel FnSpec extSpecs)
      (M.build (fun _ => Unit) (fun _ => Unit) HFn (extSymTup exts)) :=
    (hwf HVal (fun _ => Unit) HSemLabel (fun _ => Unit) FnSpec HFn extSpecs
      (extSymTup exts)).toSim (fun _ _ => trivial)
  obtain ⟨Fs, hFs⟩ := ext_module_wp_exists hSimUnit (extSeenSeed exts) hwp
  obtain ⟨hm, _, hex⟩ := M.toT_ok_fs Γext Fs hwf hExtOk hchk hFs; exact ⟨Fs, hm, hex⟩
/-- Links a verified `HareExtModule` directly onto a closed C crypto provider `Mc` via
`ModuleOk.linkExits`, resolving all C extern calls and producing concrete linked `ModuleOk`. -/
public theorem HareExtModule.linkCrypto_ok {exts : List ExtDecl} {exports : List FnSig}
    (Mc : Module) (Γc : Env) (hC : ModuleOk Γc Mc) (M : HareExtModule exts exports)
    {extSpecs : Tup (fun d : ExtDecl => FnSpec d.as d.r) exts}
    {specs : Tup (fun sig : FnSig => FnSpec sig.1 sig.2) exports} (Fs : List AnyHareSpec)
    (hwf : M.Wf) (hExtOk : ExtSpecsOk Γc exts extSpecs) (hchk : M.toT.checkAcyclic = true)
    (hFs : (M.build HVal HSemLabel FnSpec extSpecs).WpWith Fs (extSeenSeed exts) specs)
    (hdisj : ∀ s ∈ M.toT.fns.map Fn.name, ¬ s ∈ Mc.names)
    (hsigs : ∀ s ∈ M.toT.externs.map Extern.sig, s ∈ Mc.sigs) :
    ModuleOk (Env.linkUnion Mc Γc M.toT (hareExtEnv exts Γc Fs)) (Mc.linkExits M.toT) ∧
    TRel (fun sig spec sym => FnOk (hareExtEnv exts Γc Fs) sig.1 sig.2 spec sym)
      specs M.exportSyms := by
  obtain ⟨hMok, hmap, hexps⟩ := M.toT_ok_fs Γc Fs hwf hExtOk hchk hFs
  refine ⟨ModuleOk.linkExits hC hMok hdisj hsigs ?_, hexps⟩; intro e he xs m P E hΓ
  rcases hΓ with ⟨S, hS, hsym, _⟩ | ⟨_, hCok⟩
  · have hnd := hMok.nodup; rw [Module.namesNodup, Module.names, List.nodup_append] at hnd
    exact absurd rfl (hnd.2.2 e.name (hmap ▸ hsym ▸ List.mem_map_of_mem hS) e.name
      (List.mem_map_of_mem he))
  · exact hCok
end HareExtCompileProofs
end LeanQbe.T.Examples.HareCrypto

/-! ## 3. Verified CT-Free `Sha256` `ModuleOk` Bridge (`sha256Mod_ok`) -/
namespace LeanQbe.T.Examples.HareCrypto.Sha256Bridge
open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.ProofUtil LeanQbe.T.Examples.Crypto.Sha256
open LeanQbe.T.C0Grind LeanQbe.T.LimbGrind
open scoped LeanQbe.T.C0Grind LeanQbe.T.LimbGrind
private theorem nat_shiftLeft8_lor (x y : Nat) (hy : y < 256) : (x <<< 8 ||| y) = x * 256 + y := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or, Nat.testBit_shiftLeft, show x * 256 + y = 2 ^ 8 * x + y by omega,
    Nat.testBit_two_pow_mul_add]
  · by_cases hi : i < 8
    · have hge : ¬(8 ≤ i) := (by omega); simp [hi, hge]
    · have hge : 8 ≤ i := (by omega)
      have hyb : y.testBit i = false := Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (n := 2) (by decide) hge))
      simp [hi, hge, hyb]
  · exact hy
private theorem ui8_ofNat_toBitVec_toNat (n : Nat) : (UInt8.ofNat n).toBitVec.toNat = n % 256 := rfl
private theorem ui8_toUInt8_toBitVec_toNat (n : Nat) :
    (Nat.toUInt8 n).toBitVec.toNat = n % 256 := rfl
private theorem ui8_ofNat_mod (n : Nat) : (UInt8.ofNat n).toNat = n % 256 := rfl
private theorem bswap_arith (b0 b1 b2 b3 : Nat) : (((0 * 256 + b0) * 256 + b1) * 256 + b2)
    * 256 + b3 = b0 * 16777216 + b1 * 65536 + b2 * 256 + b3 := by omega
private theorem bswapBits_eq_bswap32 (w : Word) : bswapBits w = bswap32 w := by
  apply BitVec.eq_of_toNat_eq; unfold bswapBits bswap32 beBytesToWord
  simp only [Nat.reduceDiv, Nat.mul_zero, bswapBits.go, BitVec.toNat_setWidth, BitVec.toNat_cast,
    BitVec.toNat_append, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
    Nat.reduceMul, Nat.reducePow, ui8_ofNat_mod, Nat.zero_mod, Nat.div_one, Nat.mod_mod]
  rw [nat_shiftLeft8_lor _ _ (Nat.mod_lt _ (by decide)),
    nat_shiftLeft8_lor _ _ (Nat.mod_lt _ (by decide)),
    nat_shiftLeft8_lor _ _ (Nat.mod_lt _ (by decide)),
    nat_shiftLeft8_lor _ _ (Nat.mod_lt _ (by decide)), bswap_arith]
private theorem ui8_ofNat_eq {n : Nat} {b : UInt8} (h : n % 256 = b.toBitVec.toNat) :
    UInt8.ofNat n = b := by
  apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  simpa [ui8_ofNat_toBitVec_toNat] using h
private theorem wordToLEBytes_leBytesToWord (b0 b1 b2 b3 : UInt8) :
    wordToLEBytes (leBytesToWord b0 b1 b2 b3) = [b0, b1, b2, b3] := by
  have hb : ∀ x : UInt8, x.toBitVec.toNat < 256 := fun x => x.toBitVec.isLt
  have hlt : b0.toBitVec.toNat + b1.toBitVec.toNat * 256 +
      b2.toBitVec.toNat * 65536 + b3.toBitVec.toNat * 16777216 < 2 ^ 32 := by
    have := hb b0; have := hb b1; have := hb b2; have := hb b3; omega
  simp only [wordToLEBytes, leBytesToWord, UInt8.toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
    List.cons.injEq]
  refine ⟨ui8_ofNat_eq ?_, ui8_ofNat_eq ?_, ui8_ofNat_eq ?_, ui8_ofNat_eq ?_, trivial⟩ <;>
    (have := hb b0; have := hb b1; have := hb b2; have := hb b3; omega)
private theorem flatMap_wordToLEBytes_leBytesToWords :
    ∀ {bs : List UInt8} {k : Nat}, bs.length = 4 * k →
      (leBytesToWords bs).flatMap wordToLEBytes = bs
  | [], 0, _ => rfl
  | b0 :: b1 :: b2 :: b3 :: rest, k + 1, h => by
      simp only [leBytesToWords, List.flatMap_cons, wordToLEBytes_leBytesToWord, List.cons_append,
        List.nil_append]
      exact congrArg (fun tl => b0 :: b1 :: b2 :: b3 :: tl)
        (flatMap_wordToLEBytes_leBytesToWords (k := k)
          (by simp only [List.length_cons] at h; omega))
  | _ :: _, 0, h | [], _ + 1, h | [_], _ + 1, h | [_, _], _ + 1, h | [_, _, _], _ + 1, h => by
      simp at h; try omega
private theorem leBytesToWords_wordToLEBytes_cons (w : Word) (rest : List UInt8) :
    leBytesToWords (wordToLEBytes w ++ rest) = w :: leBytesToWords rest := by
  have hw : w.toNat < 2 ^ 32 := w.isLt; simp only [wordToLEBytes, List.cons_append, List.nil_append,
    leBytesToWords]; refine congrArg (· :: leBytesToWords rest) (BitVec.eq_of_toNat_eq ?_)
  simp only [leBytesToWord, ui8_ofNat_mod, BitVec.toNat_ofNat]; omega
private theorem leBytesToWords_flatMap_wordToLEBytes :
    ∀ (ws : List Word), leBytesToWords (ws.flatMap wordToLEBytes) = ws
  | [] => rfl
  | w :: ws => by
      simp only [List.flatMap_cons, leBytesToWords_wordToLEBytes_cons,
        leBytesToWords_flatMap_wordToLEBytes]
private theorem int_toBytes4_eq_wordToLEBytes (w : Word) :
    Int.toBytes 4 (BitVec.setWidth 32 (toBits i32 w)).toInt = wordToLEBytes w := by
  have hw : w.toNat < 2 ^ 32 := w.isLt
  have hbits : toBits i32 w = w := rfl; rw [hbits, BitVec.setWidth_eq]
  change Int.toBytes 4 w.toInt = wordToLEBytes w
  have hint : w.toInt = if 2 * w.toNat < 2 ^ 32 then ↑w.toNat else (w.toNat : Int) - 2 ^ 32 :=
    (by rw [BitVec.toInt_eq_toNat_cond]; simp)
  rw [hint, Int.toBytes.eq_2, Int.toBytes.eq_2, Int.toBytes.eq_2, Int.toBytes.eq_2,
    Int.toBytes.eq_1]
  simp only [Int.take, wordToLEBytes, List.cons.injEq]; refine ⟨?_, ?_, ?_, ?_, trivial⟩ <;>
    exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by
      rw [ui8_toUInt8_toBitVec_toNat, ui8_ofNat_toBitVec_toNat]; split <;> omega))
@[expose] public def sha256KBatchWords (b : Nat) : List Word :=
  [0, 1, 2, 3, 4, 5, 6, 7].map fun i => Crypto.Sha256.K (8 * b + i)
@[expose] public def sha256LoadK8Spec : Spec [LeanQbe.T.i64, LeanQbe.T.i32] [] :=
  fun (out, batch, ()) m Q _ =>
    ∃ (out0 : List Word) (R : Mem 64 → Prop), batch.toNat < 8 ∧ out0.length = 8 ∧
      (array (t := LeanQbe.T.i32) out out0 ⋆ R) m ∧
      ∀ m', (array (t := LeanQbe.T.i32) out (sha256KBatchWords batch.toNat) ⋆ R) m' → Q () m'
@[expose] public def sha256CompressSpec :
    Spec [LeanQbe.T.i64, LeanQbe.T.i64, LeanQbe.T.i64, LeanQbe.T.i64] [LeanQbe.T.i64] :=
  fun (out, state, block, work, ()) m Q _ =>
    ∃ (init : State) (out0 blk work0 : List UInt8) (R : Mem 64 → Prop),
      out0.length = 32 ∧ blk.length = 64 ∧ work0.length = 64 ∧
      (Eq (out0.At out) ⋆ Eq (init.toLEBytes.At state) ⋆ Eq (blk.At block)
        ⋆ Eq (work0.At work) ⋆ R) m ∧
      ∀ (work' : List UInt8) (m' : Mem 64), work'.length = 64 →
        (Eq ((compressBytes init blk).toLEBytes.At out) ⋆ Eq (init.toLEBytes.At state)
          ⋆ Eq (blk.At block)
          ⋆ Eq (work'.At work) ⋆ R) m' →
        Q (0#64, ()) m'
@[expose] public def sha256Env : Env
  | "sha256_load_k8", [.bits 64, .bits 32], [] => sha256LoadK8Spec
  | "sha256_compress", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => sha256CompressSpec
  | _, _, _ => fun _ _ _ _ => False
private theorem bytesOf_i32_eq :
    ∀ (ws : List Word), bytesOf (t := i32) ws = ws.flatMap wordToLEBytes := by
  intro ws; unfold bytesOf
  simp only [Ty.bytes]; exact congrArg (List.flatMap · ws) (funext int_toBytes4_eq_wordToLEBytes)
private theorem length_flatMap_wordToLEBytes :
    ∀ (ws : List Word), (ws.flatMap wordToLEBytes).length = 4 * ws.length
  | [] => rfl
  | _ :: ws => by
      simp only [List.flatMap_cons, List.length_append, List.length_cons, wordToLEBytes,
        List.length_nil, length_flatMap_wordToLEBytes ws]; omega
private theorem array_i32_eq_At (a : BitVec 64) (ws : List Word) (h4 : 4 * ws.length ≤ 2 ^ 64) :
    array (t := i32) a ws = Eq ((ws.flatMap wordToLEBytes).At a) := by
  funext m; have hf : i32.bytes * ws.length ≤ 2 ^ 64 := h4; rw [← bytesOf_i32_eq ws]; exact propext
    ⟨fun h => (array_eq_bytesOf (t := i32) a ws hf h).symm,
     fun h => h ▸ array_bytes (t := i32) a ws hf⟩
private theorem bytes_eq_array_i32 {k : Nat} (a : BitVec 64) (bs : List UInt8)
    (hlen : bs.length = 4 * k) (h4 : 4 * k ≤ 2 ^ 64) :
    Eq (bs.At a) = array (t := i32) a (leBytesToWords bs) := by
  have hl := leBytesToWords_length hlen
  rw [array_i32_eq_At a (leBytesToWords bs) (by omega), flatMap_wordToLEBytes_leBytesToWords hlen]
private def sha256BufMem (out state block work : BitVec 64) (outW stW blkW workW : List Word)
    (R : Mem 64 → Prop) : Mem 64 → Prop := array (t := i32) out outW ⋆ array (t := i32) state stW ⋆
    array (t := i32) block blkW ⋆ array (t := i32) work workW ⋆ R
private theorem sha256_bytes_to_bufMem {out state block work : BitVec 64} {init : State}
    {out0 blk work0 : List UInt8} {R : Mem 64 → Prop} {m : Mem 64} (hout : out0.length = 32)
    (hblk : blk.length = 64) (hwork : work0.length = 64)
    (hm : (Eq (out0.At out) ⋆ Eq (init.toLEBytes.At state) ⋆ Eq (blk.At block)
      ⋆ Eq (work0.At work) ⋆ R) m) : sha256BufMem out state block work
      (leBytesToWords out0) init.toWords (leBytesToWords blk) (leBytesToWords work0) R m := by
  have h1 := bytes_eq_array_i32 out out0 (k := 8) hout (by decide)
  have h2 := array_i32_eq_At state init.toWords (by simp [State.toWords])
  have h3 := bytes_eq_array_i32 block blk (k := 16) hblk (by decide)
  have h4 := bytes_eq_array_i32 work work0 (k := 16) hwork (by decide); unfold State.toLEBytes at hm
  unfold sha256BufMem; rwa [← h1, h2, ← h3, ← h4]
private theorem sha256_bufMem_to_bytes {out state block work : BitVec 64} {init res : State}
    {blk : List UInt8} {workW : List Word} {R : Mem 64 → Prop} {m : Mem 64} (hblk : blk.length = 64)
    (hwork : workW.length = 16)
    (hm : sha256BufMem out state block work res.toWords init.toWords (leBytesToWords blk) workW R
      m) :
    ∃ work' : List UInt8, work'.length = 64 ∧
      (Eq (res.toLEBytes.At out) ⋆ Eq (init.toLEBytes.At state) ⋆ Eq (blk.At block)
        ⋆ Eq (work'.At work) ⋆ R) m := by
  refine ⟨workW.flatMap wordToLEBytes, by rw [length_flatMap_wordToLEBytes, hwork], ?_⟩
  have h1 := array_i32_eq_At out res.toWords (by simp [State.toWords])
  have h2 := array_i32_eq_At state init.toWords (by simp [State.toWords])
  have h3 := (bytes_eq_array_i32 block blk (k := 16) hblk (by decide)).symm
  have h4 := array_i32_eq_At work workW (by omega); unfold sha256BufMem at hm
  unfold State.toLEBytes; rw [h1, h2, h3, h4] at hm; exact hm
private theorem batch_lt8_cases {b : Word} (hb : b.toNat < 8) :
    b = 0#32 ∨ b = 1#32 ∨ b = 2#32 ∨ b = 3#32 ∨ b = 4#32 ∨ b = 5#32 ∨ b = 6#32 ∨ b = 7#32 := by
  rcases (by omega : b.toNat = 0 ∨ b.toNat = 1 ∨ b.toNat = 2 ∨ b.toNat = 3 ∨ b.toNat = 4 ∨ b.toNat
      = 5 ∨ b.toNat = 6 ∨ b.toNat = 7) with h | h | h | h | h | h | h | h <;>
    simp [← BitVec.toNat_inj, h]
private theorem zext32_shl2_nat (j : Nat) (hj : j < 2 ^ 30) :
    (BitVec.setWidth 64 (BitVec.ofNat 32 j) <<< (2 : Nat)) = BitVec.ofNat 64 (4 * j) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega : j < 2 ^ 32), Nat.mod_eq_of_lt (by omega : j * 4 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 4 * j < 2 ^ 64)]; omega
private theorem shl3_add_u32_nat (b j : Nat) (_hb : b < 8) (_hj : j < 8) :
    ((BitVec.ofNat 32 b <<< (3 : Nat)) + BitVec.ofNat 32 j) = BitVec.ofNat 32 (8 * b + j) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
private theorem add_u32_c (c t : Nat) (_hc : c < 2 ^ 32) (_ht : t + c < 2 ^ 32) :
    (BitVec.ofNat 32 t + BitVec.ofNat 32 c) = BitVec.ofNat 32 (t + c) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
private theorem add_u32_1 (t : Nat) (ht : t + 1 < 2 ^ 32) : (BitVec.ofNat 32 t + (1 : Word))
    = BitVec.ofNat 32 (t + 1) := add_u32_c 1 t (by decide) ht
private theorem add_u32_9 (t : Nat) (ht : t + 9 < 2 ^ 32) : (BitVec.ofNat 32 t + (9 : Word))
    = BitVec.ofNat 32 (t + 9) := add_u32_c 9 t (by decide) ht
private theorem add_u32_14 (t : Nat) (ht : t + 14 < 2 ^ 32) : (BitVec.ofNat 32 t + (14 : Word))
    = BitVec.ofNat 32 (t + 14) := add_u32_c 14 t (by decide) ht
private theorem and15_u32 (x : Nat) (hx : x < 2 ^ 32) : (BitVec.ofNat 32 x &&& (15 : Word))
    = BitVec.ofNat 32 (x % 16) := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx,
    show (15 : Word).toNat = 2 ^ 4 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod, show 2 ^ 4 = 16
      by decide, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : x % 16 < 2 ^ 32)]
private theorem bv32_ult_2 (a : Nat) (ha : a < 2 ^ 32) :
    (BitVec.ofNat 32 a).ult (2 : Word) = decide (a < 2) := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha]; rfl
private theorem bv32_ult_8 (a : Nat) (ha : a < 2 ^ 32) :
    (BitVec.ofNat 32 a).ult (8 : Word) = decide (a < 8) := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha]; rfl
private theorem list_set8_eq {α : Type} (xs : List α) (hx : xs.length = 8)
    (v0 v1 v2 v3 v4 v5 v6 v7 : α) :
    ((((((((xs.set 0 v0).set 1 v1).set 2 v2).set 3 v3).set 4 v4).set 5 v5).set 6 v6).set 7 v7) =
      [v0, v1, v2, v3, v4, v5, v6, v7] := by match xs, hx with | [_, _, _, _, _, _, _, _], _ => rfl
private theorem loadWordK_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} {xs : List Word} {R : Mem 64 → Prop} (idx : Nat) (hi : idx < xs.length)
    (hm : (array (t := i32) base xs ⋆ R) m) {k : Word → Expr Val Cont rs}
    (hk : wp Γ Q X (k xs[idx]) m) : wp Γ Q X (loadWordK base idx k) m := by
  dsimp only [loadWordK, wp, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2]
  exact wp_load_array (t := i32) (a := .var (base + BitVec.ofNat 64 (4 * idx)))
    (by decide) (by simp only [Arg.val, Ty.bytes, Ty.size]) hi hm hk
private theorem storeWordK_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} {xs : List Word} {R : Mem 64 → Prop} (idx : Nat) (v : Word)
    (hi : idx < xs.length) (hm : (array (t := i32) base xs ⋆ R) m) {k : Expr Val Cont rs}
    (hk : ∀ m', (array (t := i32) base (xs.set idx v) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (storeWordK base idx v k) m := by
  dsimp only [storeWordK, wp]; exact wp_store_array (t := i32)
    (a := .var (base + BitVec.ofNat 64 (4 * idx))) (by decide)
    (by simp only [Arg.val, Ty.bytes, Ty.size]) hi hm hk
private theorem storeImmWordK_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} {xs : List Word} {R : Mem 64 → Prop} (idx : Nat) (c : Word)
    (hi : idx < xs.length) (hm : (array (t := i32) base xs ⋆ R) m) {k : Expr Val Cont rs}
    (hk : ∀ m', (array (t := i32) base (xs.set idx c) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (storeImmWordK base idx c k) m := by
  dsimp only [storeImmWordK, wp, op1, Op.wp, OpCode.wp, vals, Arg.val, lift1]
  exact storeWordK_wp idx c hi hm hk
private theorem storeK8BatchK_wp {Γ : Env} {Q : Post []} {X : XPost} {m : Mem 64} {out : BitVec 64}
    {outWords : List Word} {R : Mem 64 → Prop} (b : Nat) (hout : outWords.length = 8)
    (hm : (array (t := i32) out outWords ⋆ R) m)
    (hQ : ∀ m', (array (t := i32) out (sha256KBatchWords b) ⋆ R) m' → Q () m') :
    wp Γ Q X (storeK8BatchK out b) m := by
  dsimp only [storeK8BatchK]; refine storeImmWordK_wp 0 _ (by omega) hm fun m1 hm1 => ?_
  refine storeImmWordK_wp 1 _ (by simp [hout]) hm1 fun m2 hm2 => ?_
  refine storeImmWordK_wp 2 _ (by simp [hout]) hm2 fun m3 hm3 => ?_
  refine storeImmWordK_wp 3 _ (by simp [hout]) hm3 fun m4 hm4 => ?_
  refine storeImmWordK_wp 4 _ (by simp [hout]) hm4 fun m5 hm5 => ?_
  refine storeImmWordK_wp 5 _ (by simp [hout]) hm5 fun m6 hm6 => ?_
  refine storeImmWordK_wp 6 _ (by simp [hout]) hm6 fun m7 hm7 => ?_
  refine storeImmWordK_wp 7 _ (by simp [hout]) hm7 fun m8 hm8 => ?_
  rw [list_set8_eq outWords hout] at hm8; dsimp only [wp, vals]; exact hQ m8 hm8
private theorem sha256LoadK8_correct :
    ∀ args m Q X, sha256LoadK8Spec args m Q X → sha256LoadK8.wp sha256Env args m Q X := by
  rintro ⟨out, batch, ⟨⟩⟩ m Q X ⟨out0, R, hlt8, hout, hm, hQ⟩; dsimp only [Func.wp,
    sha256LoadK8]; have hjnz : ∀ {c n : Word} {t e : Expr Val Cont []},
      (if c.ult n then wp sha256Env Q X t m else wp sha256Env Q X e m) →
      wp sha256Env Q X
        (.let_ (Op.mk (.cmp .ult i32 .bool (by decide)) (.var c, .imm n, ()))
          fun (b, ()) => .jnz (.var b) t e) m := by
    intro c n t e h; dsimp only [wp, Op.wp, OpCode.wp, vals, Arg.val, liftCmp,
      CmpOp.evalBits]; cases hc : c.ult n <;> simp [hc] at h ⊢ <;> exact h
  rcases batch_lt8_cases hlt8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (repeat (apply hjnz; first | rw [ite_eq_left (by decide)] | rw [ite_eq_right (by decide)]);
     exact storeK8BatchK_wp _ hout hm (by simpa using hQ))
private theorem roundDynK_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (st : State) (kt wt : Word)
    (k : Word → Word → Word → Word → Word → Word → Word → Word → Expr Val Cont rs)
    (hk : let st' := round st kt wt
      wp Γ Q X (k st'.h0 st'.h1 st'.h2 st'.h3 st'.h4 st'.h5 st'.h6 st'.h7) m) :
    wp Γ Q X (roundDynK st.h0 st.h1 st.h2 st.h3 st.h4 st.h5 st.h6 st.h7 kt wt k) m := by
  dsimp only [roundDynK, wp, op2, op1, Op.wp, OpCode.wp, vals, Arg.val, lift2, lift1, Ty.hasFloat,
    Ty.isFloatTree]; simp only [Bool.false_eq_true, ↓reduceIte]
  have hs1 : (BitVec.rotateRight st.h4 ((6 : Word).toNat % 32) ^^^ BitVec.rotateRight st.h4
      ((11 : Word).toNat % 32) ^^^ BitVec.rotateRight st.h4
      ((25 : Word).toNat % 32)) = Sigma1 st.h4 := rfl
  have hs0 : (BitVec.rotateRight st.h0 ((2 : Word).toNat % 32) ^^^ BitVec.rotateRight st.h0
      ((13 : Word).toNat % 32) ^^^ BitVec.rotateRight st.h0
      ((22 : Word).toNat % 32)) = Sigma0 st.h0 := rfl
  rw [hs1, hs0, Ch_eq_opt, Maj_eq_opt]
  have hh0 : (st.h7 + kt + wt + Sigma1 st.h4 + Ch st.h4 st.h5 st.h6 + Sigma0 st.h0
      + Maj st.h0 st.h1 st.h2) = (round st kt wt).h0 := by
    dsimp only [round]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add]; omega
  have hh4 : st.h3 + (st.h7 + kt + wt + Sigma1 st.h4 + Ch st.h4 st.h5 st.h6) =
      (round st kt wt).h4 := by
    dsimp only [round]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add]; omega
  dsimp only at hk; rw [hh0, hh4]; exact hk
private theorem loadStateK_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {state : BitVec 64} {st : State} {R : Mem 64 → Prop}
    (hm : (array (t := i32) state st.toWords ⋆ R) m)
    {k : Word → Word → Word → Word → Word → Word → Word → Word → Expr Val Cont rs}
    (hk : wp Γ Q X (k st.h0 st.h1 st.h2 st.h3 st.h4 st.h5 st.h6 st.h7) m) :
    wp Γ Q X (loadStateK state k) m := by
  dsimp only [loadStateK]
  repeat refine loadWordK_wp _ (by simp [State.toWords]) hm ?_
  simpa [State.toWords] using hk
private theorem addStoreWordK_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {out state : BitVec 64} {outW stW : List Word} {R : Mem 64 → Prop} (idx : Nat) (hi8 : idx < 8)
    (hout : outW.length = 8) (hst : stW.length = 8) (v : Word)
    (hm : (array (t := i32) out outW ⋆ array (t := i32) state stW ⋆ R) m) {k : Expr Val Cont rs}
    (hk : ∀ m', (array (t := i32) out (outW.set idx (v + stW[idx]'(by omega))) ⋆ array
        (t := i32) state stW ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (addStoreWordK out state idx v k) m := by
  dsimp only [addStoreWordK]
  have hmSt : (array (t := i32) state stW ⋆ (array (t := i32) out outW ⋆ R)) m := sep_ac hm
  refine loadWordK_wp idx (by omega) hmSt ?_
  dsimp only [wp, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2]
  have hmOut : (array (t := i32) out outW ⋆ (array (t := i32) state stW ⋆ R)) m := sep_ac hm
  refine storeWordK_wp idx (v + stW[idx]'(by omega)) (by omega) hmOut fun m' hm' => ?_
  exact hk m' (sep_ac hm')
private theorem finishStateK_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {out state : BitVec 64} {outW : List Word} {init res : State} {R : Mem 64 → Prop}
    (hout : outW.length = 8)
    (hm : (array (t := i32) out outW ⋆ array (t := i32) state init.toWords ⋆ R) m)
    {k : Expr Val Cont rs}
    (hk : ∀ m', (array (t := i32) out (res.add init).toWords ⋆ array
        (t := i32) state init.toWords ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (finishStateK out state res.h0 res.h1 res.h2 res.h3 res.h4 res.h5 res.h6 res.h7
      k) m := by
  dsimp only [finishStateK]; have hst : init.toWords.length = 8 := by simp [State.toWords]
  refine addStoreWordK_wp 0 (by decide) hout hst res.h0 hm fun m1 hm1 => ?_
  refine addStoreWordK_wp 1 (by decide) (by simp [hout]) hst res.h1 hm1 fun m2 hm2 => ?_
  refine addStoreWordK_wp 2 (by decide) (by simp [hout]) hst res.h2 hm2 fun m3 hm3 => ?_
  refine addStoreWordK_wp 3 (by decide) (by simp [hout]) hst res.h3 hm3 fun m4 hm4 => ?_
  refine addStoreWordK_wp 4 (by decide) (by simp [hout]) hst res.h4 hm4 fun m5 hm5 => ?_
  refine addStoreWordK_wp 5 (by decide) (by simp [hout]) hst res.h5 hm5 fun m6 hm6 => ?_
  refine addStoreWordK_wp 6 (by decide) (by simp [hout]) hst res.h6 hm6 fun m7 hm7 => ?_
  refine addStoreWordK_wp 7 (by decide) (by simp [hout]) hst res.h7 hm7 fun m8 hm8 => ?_
  rw [list_set8_eq outW hout] at hm8; exact hk m8 hm8
private theorem stepShl3_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (x : Word) {k : Tup Val [i32] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (x <<< ((3 : Word).toNat % 32), ())) m) :
    wp Γ Q X (.let_ (Op.mk (.shl i32) (.var x, .imm 3#32, ())) k) m := by
  dsimp only [wp, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, Ty.hasFloat, Ty.isFloatTree]
  simp only [Bool.false_eq_true, ↓reduceIte]; exact hk
private theorem stepLoadK8_wp {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {out state block work : BitVec 64} {outB stW blkW workB : List Word} {R : Mem 64 → Prop}
    (b : Nat) (hb8 : b < 8) (houtB : outB.length = 8)
    (hmB : sha256BufMem out state block work outB stW blkW workB R m)
    {k : Tup Val [] → Expr Val Cont rs}
    (hk : ∀ mK, sha256BufMem out state block work (sha256KBatchWords b) stW blkW workB R mK → wp
      sha256Env Q X (k ()) mK) : wp sha256Env Q X
      (.call "sha256_load_k8" (as := [i64, i32]) (bs := [])
        (.var out, .var (BitVec.ofNat 32 b), ()) k) m := by
  have hbn : (BitVec.ofNat 32 b).toNat = b := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  refine ⟨fun () mK => sha256BufMem out state block work (sha256KBatchWords b) stW blkW workB R mK,
    fun _ _ _ _ => False, ?_, fun () mK hmK => hk mK hmK, fun _ _ _ _ hf => False.elim hf⟩
  dsimp only [sha256Env, sha256LoadK8Spec, vals, Arg.val]
  refine ⟨outB, array (t := i32) state stW ⋆ array (t := i32) block blkW ⋆ array
      (t := i32) work workB ⋆ R,
    by rw [hbn]; exact hb8, houtB, by unfold sha256BufMem at hmB; exact sep_ac hmB,
    fun m' hm' => by rw [hbn] at hm'; unfold sha256BufMem; exact sep_ac hm'⟩
private def WorkPrefixInv (M : List Word) (t : Nat) (workW : List Word) : Prop :=
  workW.length = 16 ∧ ∀ i < t, workW.getD i 0#32 = msgWord M i
private def WorkRingInv (M : List Word) (t : Nat) (workW : List Word) : Prop :=
  workW.length = 16 ∧ ∀ i < 16, workW.getD ((t - 16 + i) % 16) 0#32 = msgWord M (t - 16 + i)
private theorem getD_eq_getElem {α : Type} (xs : List α) (d : α) (i : Nat) (hi : i < xs.length) :
    xs.getD i d = xs[i] := by simp [List.getD, List.getElem?_eq_getElem hi]
private theorem msgWord_lt16_eq (raw : List Word) (t : Nat) (ht : t < 16) (hraw : raw.length = 16) :
    bswapBits (raw[t]'(by omega)) = msgWord (raw.map bswap32) t := by
  rw [bswapBits_eq_bswap32, msgWord.eq_1]
  simp only [ht, ↓reduceIte, List.getD,
    List.getElem?_eq_getElem (by simp [hraw]; omega : t < (raw.map bswap32).length),
    List.getElem_map]; rfl
private theorem sha256KBatchWords_getElem (b j : Nat) (hj : j < 8) :
    (sha256KBatchWords b)[j]'(by simp [sha256KBatchWords]; omega) =
      Crypto.Sha256.K (8 * b + j) := by
  match j with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl | n + 8 => omega
private theorem workPrefixInv_set {M : List Word} {t : Nat} {workW : List Word} (ht : t < 16)
    (inv : WorkPrefixInv M t workW) : WorkPrefixInv M (t + 1) (workW.set t (msgWord M t)) := by
  refine ⟨by rw [List.length_set, inv.1], fun i hi => ?_⟩
  have hlt : i < (workW.set t (msgWord M t)).length := by rw [List.length_set, inv.1]; omega
  rw [getD_eq_getElem _ _ _ hlt]; by_cases hit : i = t
  · subst hit; simp
  · rw [List.getElem_set_ne (Ne.symm hit), ← getD_eq_getElem workW 0#32 i (by rw [inv.1]; omega)]
    exact inv.2 i (by omega)
private theorem workPrefix_to_ring {M : List Word} {workW : List Word}
    (inv : WorkPrefixInv M 16 workW) : WorkRingInv M 16 workW := by
  refine ⟨inv.1, fun i hi => ?_⟩; simp only [Nat.sub_self, Nat.zero_add, Nat.mod_eq_of_lt hi]
  exact inv.2 i hi
private theorem workRing_get {M : List Word} {t : Nat} {workW : List Word} (ht : 16 ≤ t)
    (inv : WorkRingInv M t workW) (i : Nat) (hi : i < 16) :
    workW[(t + i) % 16]'(by rw [inv.1]; exact Nat.mod_lt _ (by decide)) =
      msgWord M (t - 16 + i) := by
  have heq : (t + i) % 16 = (t - 16 + i) % 16 := by omega
  have hlt : (t - 16 + i) % 16 < workW.length := by rw [inv.1]; exact Nat.mod_lt _ (by decide)
  have h := inv.2 i hi; rw [getD_eq_getElem workW 0#32 ((t - 16 + i) % 16) hlt] at h
  simpa only [heq] using h
private theorem workRingInv_step {M : List Word} {t : Nat} {workW : List Word} (ht : 16 ≤ t)
    (inv : WorkRingInv M t workW) : WorkRingInv M (t + 1) (workW.set (t % 16) (msgWord M t)) := by
  refine ⟨by rw [List.length_set, inv.1], fun i hi => ?_⟩
  have hlt : (t + 1 - 16 + i) % 16 < (workW.set (t % 16) (msgWord M t)).length := by
    rw [List.length_set, inv.1]; exact Nat.mod_lt _ (by decide)
  rw [getD_eq_getElem _ _ _ hlt]; by_cases hi15 : i < 15
  · have hidx : (t + 1 - 16 + i) % 16 = (t - 16 + (i + 1)) % 16 := by omega
    have hne : t % 16 ≠ (t + 1 - 16 + i) % 16 := by omega
    rw [List.getElem_set_ne hne, ← getD_eq_getElem workW 0#32 _
      (by rw [inv.1]; exact Nat.mod_lt _ (by decide))]
    have h := inv.2 (i + 1) (by omega)
    simpa [hidx, show t - 16 + (i + 1) = t + 1 - 16 + i by omega] using h
  · have hiEq : i = 15 := (by omega); subst hiEq
    have hidx : (t + 1 - 16 + 15) % 16 = t % 16 := (by omega); simp only [hidx]
    rw [List.getElem_set_self (by rw [List.length_set, inv.1]; exact Nat.mod_lt _ (by decide))]
    congr 1; omega
private theorem state_mk_eq {a b c d e f g h : Word} {st : State}
    (heq : State.mk a b c d e f g h = st) : a = st.h0 ∧ b = st.h1 ∧ c = st.h2 ∧ d = st.h3 ∧
    e = st.h4 ∧ f = st.h5 ∧ g = st.h6 ∧ h = st.h7 := by
  subst heq; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private theorem roundsRange_step (sched : List Word) (init : State) (t : Nat) :
    round (roundsRange sched 0 t init) (Crypto.Sha256.K t) (msgWord sched t) =
      roundsRange sched 0 (t + 1) init := by
  rw [roundsRange_add, roundsRange.eq_2]; simp [Nat.zero_add, roundsRange]
local macro "sha_wp" : tactic => `(tactic| (
  dsimp only [Blocks.get_here, wp, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, liftCmp,
    CmpOp.evalBits, Ty.hasFloat, Ty.isFloatTree]
  simp only [Bool.false_eq_true, ↓reduceIte]))
private theorem sbm_out {out state blk work outW stW blkW wrkW R m}
    (h : sha256BufMem out state blk work outW stW blkW wrkW R m) :
    (array (t := i32) out outW ⋆ (array (t := i32) state stW ⋆ array (t := i32) blk blkW ⋆ array
      (t := i32) work wrkW ⋆ R)) m := by unfold sha256BufMem at h; exact sep_ac h
private theorem sbm_blk {out state blk work outW stW blkW wrkW R m}
    (h : sha256BufMem out state blk work outW stW blkW wrkW R m) :
    (array (t := i32) blk blkW ⋆ (array (t := i32) out outW ⋆ array (t := i32) state stW ⋆ array
      (t := i32) work wrkW ⋆ R)) m := by unfold sha256BufMem at h; exact sep_ac h
private theorem sbm_wrk {out state blk work outW stW blkW wrkW R m}
    (h : sha256BufMem out state blk work outW stW blkW wrkW R m) :
    (array (t := i32) work wrkW ⋆ (array (t := i32) out outW ⋆ array (t := i32) state stW ⋆ array
      (t := i32) blk blkW ⋆ R)) m := by unfold sha256BufMem at h; exact sep_ac h
private theorem sha256_in2_msgWord {sched workJ : List Word} {t : Nat} (ht16 : 16 ≤ t)
    (hworkJ : WorkRingInv sched t workJ) (hm0 : t % 16 < workJ.length)
    (hm9 : (t + 9) % 16 < workJ.length) (hm1 : (t + 1) % 16 < workJ.length)
    (hm14 : (t + 14) % 16 < workJ.length) : workJ[t % 16]'hm0 + workJ[(t + 9) % 16]'hm9 +
      (BitVec.rotateRight (workJ[(t + 1) % 16]'hm1) ((7 : Word).toNat % 32) ^^^ BitVec.rotateRight
        (workJ[(t + 1) % 16]'hm1) ((18 : Word).toNat % 32) ^^^ workJ[(t + 1) % 16]'hm1 >>> 3) +
      (BitVec.rotateRight (workJ[(t + 14) % 16]'hm14) ((17 : Word).toNat % 32) ^^^
        BitVec.rotateRight (workJ[(t + 14) % 16]'hm14) ((19 : Word).toNat % 32) ^^^
        workJ[(t + 14) % 16]'hm14 >>> ((10 : Word).toNat % 32)) =
      msgWord sched t := by
  have hw16 : workJ[t % 16]'hm0 = msgWord sched (t - 16) := by
    simpa using workRing_get ht16 hworkJ 0 (by decide)
  have hw7 : workJ[(t + 9) % 16]'hm9 = msgWord sched (t - 7) := by
    simpa [show t - 16 + 9 = t - 7 by omega] using workRing_get ht16 hworkJ 9 (by decide)
  have hw15 : workJ[(t + 1) % 16]'hm1 = msgWord sched (t - 15) := by
    simpa [show t - 16 + 1 = t - 15 by omega] using workRing_get ht16 hworkJ 1 (by decide)
  have hw2 : workJ[(t + 14) % 16]'hm14 = msgWord sched (t - 2) := by
    simpa [show t - 16 + 14 = t - 2 by omega] using workRing_get ht16 hworkJ 14 (by decide)
  rw [hw16, hw7, hw15, hw2, show msgWord sched (t - 16) + msgWord sched (t - 7) +
      (BitVec.rotateRight (msgWord sched (t - 15)) ((7 : Word).toNat % 32) ^^^ BitVec.rotateRight
        (msgWord sched (t - 15)) ((18 : Word).toNat % 32) ^^^ msgWord sched (t - 15)
        >>> 3) +
      (BitVec.rotateRight (msgWord sched (t - 2)) ((17 : Word).toNat % 32) ^^^ BitVec.rotateRight
        (msgWord sched (t - 2)) ((19 : Word).toNat % 32) ^^^ msgWord sched (t - 2)
        >>> ((10 : Word).toNat % 32)) =
      msgWord sched (t - 16) + msgWord sched (t - 7) +
        (sigma0 (msgWord sched (t - 15)) + sigma1 (msgWord sched (t - 2))) by
      rw [BitVec.add_assoc]; rfl, schedStep_eq_pair, msgWord.eq_1 sched t]
  simp only [show ¬(t < 16) by omega, ↓reduceIte]
private abbrev i32x8 : List Ty := [i32, i32, i32, i32, i32, i32, i32, i32]
private abbrev i32x9 : List Ty := i32 :: i32x8
private theorem sha256Compress_correct :
    ∀ args m Q X, sha256CompressSpec args m Q X → sha256Compress.wp sha256Env args m Q X := by
  rintro ⟨out, state, block, work, ⟨⟩⟩ m Q X
    ⟨init, out0, blk, work0, R, hout0, hblk, hwork0, hm, hQ⟩
  have hmBuf := sha256_bytes_to_bufMem hout0 hblk hwork0 hm; let raw := leBytesToWords blk
  have hraw : raw.length = 16 := leBytesToWords_length hblk
  let sched : List Word := beBytesToWords blk
  have hschedEq : sched = raw.map bswap32 := beBytesToWords_eq_map_bswap32 blk
  have hschedLen : sched.length = 16 := by simp [hschedEq, hraw]
  have hb32 : i32.bytes ≤ 2 ^ 64 := (by decide); have hz32 : (32 : Nat) ≤ 64 := (by decide)
  dsimp only [Func.wp, sha256Compress]
  have hmSt : (array (t := i32) state init.toWords ⋆ (array (t := i32) out (leBytesToWords out0) ⋆
      array (t := i32) block raw ⋆ array (t := i32) work (leBytesToWords work0) ⋆ R)) m := by
    unfold sha256BufMem at hmBuf; exact sep_ac hmBuf
  refine loadStateK_wp (st := init) hmSt ?_
  refine wp_loop_break_group (brkTs := i32x8) (lpTs := i32x9)
    (fun (a, b, c, d, e, f, g, h, ()) m1 => State.mk a b c d e f g h = roundsRange sched 0 16 init ∧
      ∃ out1 work1 : List Word, out1.length = 8 ∧ WorkPrefixInv sched 16 work1 ∧ sha256BufMem out
        state block work out1 init.toWords raw work1 R m1)
    (fun rem1 (a, b, c, d, e, f, g, h, batch1, ()) mB => ∃ bn : Nat, bn < 2 ∧ rem1 = 2 - bn ∧ batch1
      = BitVec.ofNat 32 bn ∧ State.mk a b c d e f g h = roundsRange sched 0 (8 * bn) init ∧
      ∃ outB workB : List Word, outB.length = 8 ∧ WorkPrefixInv sched (8 * bn) workB ∧
        sha256BufMem out state block work outB init.toWords raw workB R mB) ?_ ?_ ?_
  · rintro _ ⟨a1, b1, c1, d1, e1, f1, g1, h1, ⟨⟩⟩ m1 ⟨hst1, out1, work1, hout1, hwork1, hm1⟩
    dsimp only [Blocks.get_here]; refine wp_loop_break_group (brkTs := i32x8) (lpTs := i32x9)
      (fun (a, b, c, d, e, f, g, h, ()) m2 => State.mk a b c d e f g h = roundsRange sched 0 64 init
        ∧ ∃ out2 work2 : List Word, out2.length = 8 ∧ work2.length = 16 ∧ sha256BufMem out state
          block work out2 init.toWords raw work2 R m2)
      (fun rem2 (a, b, c, d, e, f, g, h, batch2, ()) mB => ∃ bn : Nat, 2 ≤ bn ∧ bn < 8 ∧ rem2
        = 8 - bn ∧ batch2 = BitVec.ofNat 32 bn ∧ State.mk a b c d e f g h = roundsRange sched 0
          (8 * bn) init ∧ ∃ outB workB : List Word, outB.length = 8 ∧ WorkRingInv sched (8 * bn)
          workB ∧ sha256BufMem out state block work outB init.toWords raw workB R mB) ?_ ?_ ?_
    · rintro _ ⟨a2, b2, c2, d2, e2, f2, g2, h2, ⟨⟩⟩ m2 ⟨hst2, out2, work2, hout2, hwork2, hm2⟩
      dsimp only [Blocks.get_here]; let st2 := roundsRange sched 0 64 init
      rcases state_mk_eq (st := st2) hst2 with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      have hmFin : (array (t := i32) out out2 ⋆ array (t := i32) state init.toWords ⋆
          (array (t := i32) block raw ⋆ array (t := i32) work work2 ⋆ R)) m2 := by
        unfold sha256BufMem at hm2; exact sep_ac hm2
      refine finishStateK_wp (init := init) (res := st2) hout2 hmFin fun m3 hm3 => ?_
      dsimp only [wp, vals, Arg.val]
      have hcmp : st2.add init = compressBytes init blk := by
        simpa [st2, compressBytes] using (compress_eq_roundsRange init hschedLen).symm
      have hmBuf3 : sha256BufMem out state block work (compressBytes init blk).toWords
          init.toWords raw work2 R m3 := by rw [← hcmp]; unfold sha256BufMem; exact sep_ac hm3
      obtain ⟨work', hwlen', hmBytes3⟩ := sha256_bufMem_to_bytes hblk hwork2 hmBuf3
      exact hQ work' m3 hwlen' hmBytes3
    · rintro B2 L2 rem2 ⟨a2, b2, c2, d2, e2, f2, g2, h2, batch2, ⟨⟩⟩ mB hB2 hL2
        ⟨bn, hbn2, hbn8, hrem2, rfl, hstB, outB, workB, houtB, hworkB, hmB⟩
      dsimp only [Blocks.get_here]; refine stepLoadK8_wp bn hbn8 houtB hmB fun mK hmK => ?_
      let outK := sha256KBatchWords bn; refine stepShl3_wp (BitVec.ofNat 32 bn) ?_
      refine wp_loop_break_group (brkTs := i32x8) (lpTs := i32x9)
        (fun (a, b, c, d, e, f, g, h, ()) mIn => State.mk a b c d e f g h = roundsRange sched 0
          (8 * bn + 8) init ∧ ∃ workIn : List Word, WorkRingInv sched (8 * bn + 8) workIn ∧
          sha256BufMem out state block work outK init.toWords raw workIn R mIn)
        (fun remJ (a, b, c, d, e, f, g, h, jv, ()) mJ => ∃ jn : Nat, jn < 8 ∧ remJ = 8 - jn ∧ jv
          = BitVec.ofNat 32 jn ∧ State.mk a b c d e f g h = roundsRange sched 0 (8 * bn + jn) init
          ∧ ∃ workJ : List Word, WorkRingInv sched (8 * bn + jn) workJ ∧
            sha256BufMem out state block work outK init.toWords raw workJ R mJ) ?_ ?_ ?_
      · -- After `@in2`
        rintro _ ⟨na, nb, nc, nd, ne, nf, ng, nh, ⟨⟩⟩ mIn ⟨hstIn, workIn, hworkIn, hmIn⟩
        sha_wp; rw [add_u32_1 bn (by omega), bv32_ult_8 (bn + 1) (by omega)]
        refine ⟨fun hlt => ?_, fun hge => ?_⟩
        · have hb1 : bn + 1 < 8 := of_decide_eq_true hlt
          exact hL2 (8 - (bn + 1)) (na, nb, nc, nd, ne, nf, ng, nh, BitVec.ofNat 32 (bn + 1), ())
            mIn (by omega) ⟨bn + 1, by omega, hb1, rfl, rfl,
              by simpa [show 8 * (bn + 1) = 8 * bn + 8 by omega] using hstIn, outK, workIn,
              by simp [outK, sha256KBatchWords],
              by simpa [show 8 * (bn + 1) = 8 * bn + 8 by omega] using hworkIn, hmIn⟩
        · have hbn7 : bn = 7 := by have := of_decide_eq_false hge; omega
          exact hB2 (na, nb, nc, nd, ne, nf, ng, nh, ()) mIn
            ⟨by simpa [hbn7] using hstIn, outK, workIn,
              by simp [outK, sha256KBatchWords], hworkIn.1, hmIn⟩
      · -- Body of `@in2` (`jn < 8`)
        rintro BI2 LI2 remJ ⟨ca, cb, cc, cd, ce, cf, cg, ch, jv, ⟨⟩⟩ mJ hBI2 hLI2
          ⟨jn, hjn8, hremJ, rfl, hstJ, workJ, hworkJ, hmJ⟩
        dsimp only [Blocks.get_here]; let t := 8 * bn + jn; have ht16 : 16 ≤ t := (by omega); sha_wp
        simp only [show (2 : BitVec 64).toNat % 64 = 2 from rfl,
          show (3 : BitVec 32).toNat % 32 = 3 from rfl]
        rw [zext32_shl2_nat jn (by omega), shl3_add_u32_nat bn jn hbn8 hjn8,
          and15_u32 (8 * bn + jn) (by omega), zext32_shl2_nat ((8 * bn + jn) % 16) (by omega),
          add_u32_9 (8 * bn + jn) (by omega), and15_u32 ((8 * bn + jn) + 9) (by omega),
          zext32_shl2_nat (((8 * bn + jn) + 9) % 16) (by omega), add_u32_1 (8 * bn + jn) (by omega),
          and15_u32 ((8 * bn + jn) + 1) (by omega),
          zext32_shl2_nat (((8 * bn + jn) + 1) % 16) (by omega),
          add_u32_14 (8 * bn + jn) (by omega), and15_u32 ((8 * bn + jn) + 14) (by omega),
          zext32_shl2_nat (((8 * bn + jn) + 14) % 16) (by omega)]
        have hkLt : jn < outK.length := by simp [outK, sha256KBatchWords]; omega
        have hwkMod : ∀ x, x % 16 < workJ.length :=
          fun x => by rw [hworkJ.1]; exact Nat.mod_lt x (by decide)
        refine ⟨hz32, outK[jn]'hkLt,
          loadVal_array (t := i32) (i := jn) hb32 hkLt (sbm_out hmJ), hz32,
          workJ[t % 16]'(hwkMod t),
          loadVal_array (t := i32) (i := t % 16) hb32 (hwkMod t) (sbm_wrk hmJ), hz32,
          workJ[(t + 9) % 16]'(hwkMod (t + 9)),
          loadVal_array (t := i32) (i := (t + 9) % 16) hb32 (hwkMod (t + 9)) (sbm_wrk hmJ), hz32,
          workJ[(t + 1) % 16]'(hwkMod (t + 1)),
          loadVal_array (t := i32) (i := (t + 1) % 16) hb32 (hwkMod (t + 1)) (sbm_wrk hmJ), hz32,
          workJ[(t + 14) % 16]'(hwkMod (t + 14)),
          loadVal_array (t := i32) (i := (t + 14) % 16) hb32 (hwkMod (t + 14)) (sbm_wrk hmJ), ?_⟩
        have hkEq : outK[jn]'hkLt = Crypto.Sha256.K t := by
          dsimp only [outK]; exact sha256KBatchWords_getElem bn jn hjn8
        rw [hkEq, sha256_in2_msgWord ht16 hworkJ (hwkMod t) (hwkMod (t + 9)) (hwkMod (t + 1))
          (hwkMod (t + 14))]
        obtain ⟨hokW, hmJ'⟩ := store_array (t := i32) (i := t % 16) (msgWord sched t) hb32
          (hwkMod t) (sbm_wrk hmJ)
        refine ⟨hokW, ?_⟩; let stJ := roundsRange sched 0 t init
        rcases state_mk_eq (st := stJ) hstJ with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        refine roundDynK_wp stJ (Crypto.Sha256.K t) (msgWord sched t) _ ?_
        sha_wp; rw [add_u32_1 jn (by omega), bv32_ult_8 (jn + 1) (by omega)]
        have hstNext := roundsRange_step sched init t
        have hmBuf' : sha256BufMem out state block work outK init.toWords raw
            (workJ.set (t % 16) (msgWord sched t)) R
            (storeMem mJ i32 (work + BitVec.ofNat 64 (4 * (t % 16))) (msgWord sched t)) := by
          unfold sha256BufMem; exact sep_ac hmJ'
        refine ⟨fun hjlt => ?_, fun hjge => ?_⟩
        · have hj1 : jn + 1 < 8 := of_decide_eq_true hjlt; exact hLI2 (8 - (jn + 1)) _
            (storeMem mJ i32 (work + BitVec.ofNat 64 (4 * (t % 16))) (msgWord sched t)) (by omega)
            ⟨jn + 1, hj1, rfl, rfl, by simpa [t, Nat.add_assoc] using hstNext,
              workJ.set (t % 16) (msgWord sched t),
              by simpa [t, Nat.add_assoc] using workRingInv_step ht16 hworkJ, hmBuf'⟩
        · have hjEq : jn + 1 = 8 := by have := of_decide_eq_false hjge; omega
          have ht8 : t + 1 = 8 * bn + 8 := by dsimp only [t]; omega
          exact hBI2 _ (storeMem mJ i32 (work + BitVec.ofNat 64 (4 * (t % 16))) (msgWord sched t))
            ⟨by simpa [t, ht8] using hstNext, workJ.set (t % 16) (msgWord sched t),
              by simpa [t, ht8] using workRingInv_step ht16 hworkJ, hmBuf'⟩
      · intro _ LI2 _ hLI2; exact hLI2 8 _ mK ⟨0, by decide, rfl, rfl, by simpa using hstB,
          workB, by simpa using hworkB, hmK⟩
    · intro _ L2 _ hL2; exact hL2 6 _ m1 ⟨2, by decide, by decide, rfl, rfl, by simpa using hst1,
        out1, work1, hout1, workPrefix_to_ring hwork1, hm1⟩
  · -- Body of `@b1` (`bn < 2`)
    rintro B1 L1 rem1 ⟨a1, b1, c1, d1, e1, f1, g1, h1, batch1, ⟨⟩⟩ mB hB1 hL1
      ⟨bn, hbn2, hrem1, rfl, hstB, outB, workB, houtB, hworkB, hmB⟩
    dsimp only [Blocks.get_here]; refine stepLoadK8_wp bn (by omega) houtB hmB fun mK hmK => ?_
    let outK := sha256KBatchWords bn; refine stepShl3_wp (BitVec.ofNat 32 bn) ?_
    refine wp_loop_break_group (brkTs := i32x8) (lpTs := i32x9)
      (fun (a, b, c, d, e, f, g, h, ()) mIn =>
        State.mk a b c d e f g h = roundsRange sched 0 (8 * bn + 8) init ∧
        ∃ workIn : List Word, WorkPrefixInv sched (8 * bn + 8) workIn ∧ sha256BufMem out state block
          work outK init.toWords raw workIn R mIn)
      (fun remJ (a, b, c, d, e, f, g, h, jv, ()) mJ =>
        ∃ jn : Nat, jn < 8 ∧ remJ = 8 - jn ∧ jv = BitVec.ofNat 32 jn ∧ State.mk a b c d e f g h
          = roundsRange sched 0 (8 * bn + jn) init ∧
          ∃ workJ : List Word, WorkPrefixInv sched (8 * bn + jn) workJ ∧ sha256BufMem out state
            block work outK init.toWords raw workJ R mJ) ?_ ?_ ?_
    · -- After `@in1`
      rintro _ ⟨na, nb, nc, nd, ne, nf, ng, nh, ⟨⟩⟩ mIn ⟨hstIn, workIn, hworkIn, hmIn⟩
      sha_wp; rw [add_u32_1 bn (by omega), bv32_ult_2 (bn + 1) (by omega)]
      refine ⟨fun hlt => ?_, fun hge => ?_⟩
      · have hbn1 : bn + 1 < 2 := of_decide_eq_true hlt
        exact hL1 (2 - (bn + 1)) (na, nb, nc, nd, ne, nf, ng, nh, BitVec.ofNat 32 (bn + 1), ())
          mIn (by omega) ⟨bn + 1, hbn1, rfl, rfl,
            by simpa [show 8 * (bn + 1) = 8 * bn + 8 by omega] using hstIn, outK, workIn,
            by simp [outK, sha256KBatchWords],
            by simpa [show 8 * (bn + 1) = 8 * bn + 8 by omega] using hworkIn, hmIn⟩
      · have hbn1 : bn = 1 := by have := of_decide_eq_false hge; omega
        exact hB1 (na, nb, nc, nd, ne, nf, ng, nh, ()) mIn
          ⟨by simpa [hbn1] using hstIn, outK, workIn,
            by simp [outK, sha256KBatchWords], by simpa [hbn1] using hworkIn, hmIn⟩
    · -- Body of `@in1` (`jn < 8`)
      rintro BI1 LI1 remJ ⟨ca, cb, cc, cd, ce, cf, cg, ch, jv, ⟨⟩⟩ mJ hBI1 hLI1
        ⟨jn, hjn8, hremJ, rfl, hstJ, workJ, hworkJ, hmJ⟩
      dsimp only [Blocks.get_here]; let t := 8 * bn + jn; have ht16 : t < 16 := (by omega); sha_wp
      simp only [show (2 : BitVec 64).toNat % 64 = 2 from rfl,
        show (3 : BitVec 32).toNat % 32 = 3 from rfl]
      rw [zext32_shl2_nat jn (by omega), shl3_add_u32_nat bn jn (by omega) hjn8,
        zext32_shl2_nat (8 * bn + jn) (by omega)]
      have hkLt : jn < outK.length := by simp [outK, sha256KBatchWords]; omega
      refine ⟨hz32, outK[jn]'hkLt, loadVal_array (t := i32) (i := jn) hb32 hkLt (sbm_out hmJ), hz32,
        raw[t]'(by rw [hraw]; exact ht16),
        loadVal_array (t := i32) (i := t) hb32 (by rw [hraw]; exact ht16) (sbm_blk hmJ), ?_⟩
      have hkEq : outK[jn]'hkLt = Crypto.Sha256.K t := by
        dsimp only [outK]; exact sha256KBatchWords_getElem bn jn hjn8
      have hwMsg : bswapBits (raw[t]'(by rw [hraw]; exact ht16)) = msgWord sched t := by
        rw [hschedEq]; exact msgWord_lt16_eq raw t ht16 hraw
      rw [hkEq, hwMsg]
      obtain ⟨hokW, hmJ'⟩ := store_array (t := i32) (i := t) (msgWord sched t) hb32
        (by rw [hworkJ.1]; exact ht16) (sbm_wrk hmJ)
      refine ⟨hokW, ?_⟩; let stJ := roundsRange sched 0 t init
      rcases state_mk_eq (st := stJ) hstJ with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      refine roundDynK_wp stJ (Crypto.Sha256.K t) (msgWord sched t) _ ?_
      sha_wp; rw [add_u32_1 jn (by omega), bv32_ult_8 (jn + 1) (by omega)]
      have hstNext := roundsRange_step sched init t
      have hmBuf' : sha256BufMem out state block work outK init.toWords raw
          (workJ.set t (msgWord sched t)) R
          (storeMem mJ i32 (work + BitVec.ofNat 64 (4 * t)) (msgWord sched t)) := by
        unfold sha256BufMem; exact sep_ac hmJ'
      refine ⟨fun hjlt => ?_, fun hjge => ?_⟩
      · have hj1 : jn + 1 < 8 := of_decide_eq_true hjlt; exact hLI1 (8 - (jn + 1)) _
          (storeMem mJ i32 (work + BitVec.ofNat 64 (4 * t)) (msgWord sched t)) (by omega)
          ⟨jn + 1, hj1, rfl, rfl, by simpa [t, Nat.add_assoc] using hstNext,
            workJ.set t (msgWord sched t),
            by simpa [t, Nat.add_assoc] using workPrefixInv_set ht16 hworkJ, hmBuf'⟩
      · have hjEq : jn + 1 = 8 := by have := of_decide_eq_false hjge; omega
        have ht8 : t + 1 = 8 * bn + 8 := by dsimp only [t]; omega
        exact hBI1 _ (storeMem mJ i32 (work + BitVec.ofNat 64 (4 * t)) (msgWord sched t))
          ⟨by simpa [t, ht8] using hstNext, workJ.set t (msgWord sched t),
            by simpa [t, ht8] using workPrefixInv_set ht16 hworkJ, hmBuf'⟩
    · intro _ LI1 _ hLI1; exact hLI1 8 _ mK ⟨0, by decide, rfl, rfl, by simpa using hstB, workB,
        by simpa using hworkB, hmK⟩
  · intro _ L1 _ hL1; refine hL1 2 _ m ⟨0, by decide, rfl, rfl, by simp [roundsRange],
      leBytesToWords out0, leBytesToWords work0, leBytesToWords_length hout0,
      ⟨leBytesToWords_length hwork0, fun i hi => absurd hi (by omega)⟩, hmBuf⟩
/-- CT-free functional `ModuleOk` over unmodified `Crypto.Sha256.Program.sha256Mod`. -/
public theorem sha256Mod_ok : ModuleOk sha256Env sha256Mod := by
  refine Module.moduleOk_of_checkAcyclic (by decide) ?_ ?_
  · intro fn hfn; simp only [sha256Mod, List.mem_cons, List.not_mem_nil, or_false] at hfn
    rcases hfn with rfl | rfl
    { unfold Fn.Wf sha256LoadK8Fn; t_wf_reify }; unfold Fn.Wf sha256CompressFn; t_wf_reify
  · intro fn hfn xs m Q X hcall
    simp only [sha256Mod, List.mem_cons, List.not_mem_nil, or_false] at hfn
    rcases hfn with rfl | rfl
    { exact sha256LoadK8_correct xs m Q X hcall }; exact sha256Compress_correct xs m Q X hcall
end LeanQbe.T.Examples.HareCrypto.Sha256Bridge

/-! ## 4. Verified CT-Free `ChaChaPoly` `ModuleOk` Bridge (`chaChaPolyMod_ok`) -/
namespace LeanQbe.T.Examples.HareCrypto.ChaChaPolyBridge
open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Frontend.Hare LeanQbe.T.Native LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.Crypto.ChaChaPoly
open scoped LeanQbe.T.Frontend.Hare LeanQbe.T.C0Grind
local notation "b64" => BitVec.ofNat 64
local notation "B64" => BitVec 64
local notation "Bytes" => List UInt8
local notation "MPred" => Mem 64 → Prop
local macro "EA(" bs:term ", " p:term ")" : term => `(Eq (($bs).At ($p)))
local macro "step_call" : tactic =>
  `(tactic| (apply wp_call_direct; simp only [vals_cons, vals_nil, Arg.val_var, Arg.val_imm]))
private theorem sep_lc (A B C : MPred) : A ⋆ (B ⋆ C) = (B ⋆ (A ⋆ C)) := by
  rw [← sep_assoc, sep_comm A B, sep_assoc]
private theorem sep_ac_mp {A B : MPred} (h : A = B) {m : Mem 64} : A m → B m := (h ▸ ·)
private theorem bv64_add64 (x : B64) (k : Nat) :
    x + b64 (64 * k) + (64 : B64) = x + b64 (64 * (k + 1)) := by
  rw [BitVec.add_assoc, show (64 : B64) = b64 64 from rfl, ← BitVec.ofNat_add, Nat.mul_add,
    Nat.mul_one]
private theorem bv64_sub64 {n k : Nat} (hle : 64 ≤ n - 64 * k) (hn : n - 64 * k < 2 ^ 64) :
    b64 (n - 64 * k) - (64 : B64) = b64 (n - 64 * (k + 1)) := by
  apply BitVec.eq_of_toNat_eq; have : b64 64 ≤ b64 (n - 64 * k) := by
    simp [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]; omega
  simp [BitVec.toNat_sub_of_le this, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
    Nat.mod_eq_of_lt (by omega : n - 64 * (k + 1) < 2 ^ 64)]; omega
private theorem bv32_add1 (x : BitVec 32) (k : Nat) :
    x + BitVec.ofNat 32 k + (1 : BitVec 32) = x + BitVec.ofNat 32 (k + 1) := by
  rw [BitVec.add_assoc, show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl, ← BitVec.ofNat_add]
private theorem bv64_ule_iff (a : Nat) {b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ule (b64 a) (b64 b) = true ↔ a ≤ b := by
  simp [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
private theorem bv64_step_ult {s j : Nat} {b : B64} (hlt : s * (j + 1) < 2 ^ 64) :
    b64 (s * j) + b64 s = b64 (s * (j + 1)) ∧ BitVec.ult (b64 (s * j) + b64 s) b =
      decide (s * (j + 1) < b.toNat) := by
  have heq : b64 (s * j) + b64 s = b64 (s * (j + 1)) := by
    rw [← BitVec.ofNat_add, Nat.mul_add, Nat.mul_one]
  exact ⟨heq, by rw [heq]; simp [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]⟩
private abbrev xorLoopBody (t : Ty) (step : B64) (bound : Arg Val i64) (cinp pks cout k : B64)
    (Jback : Cont [i64]) (Jexit : Cont []) : Expr Val Cont [] :=
  .let_ { sig := [i64, i64], code := .add i64, args := (.var cinp, .var k, ()) } fun p3 =>
  .let_ { sig := [i64, i64], code := .add i64, args := (.var pks, .var k, ()) } fun p4 =>
  .let_ { sig := [i64, i64], code := .add i64, args := (.var cout, .var k, ()) } fun p5 =>
  .load t (.var p3.fst) fun bi => .load t (.var p4.fst) fun ki =>
  .let_ { sig := [t, t], code := .xor t, args := (.var bi, .var ki, ()) } fun p6 =>
  .store (.var p6.fst) (.var p5.fst)
  (.let_ { sig := [i64, i64], code := .add i64, args := (.var k, .imm step, ()) } fun p =>
  .let_ { sig := [i64, i64], code := .cmp .ult i64 .bool, args := (.var p.fst, bound, ()) }
    fun p7 => .jnz (.var p7.fst) (.jump Jback (.var p.fst, ())) (.jump Jexit ()))
private theorem eq_app_At {p : B64} (off : B64) {a b : Bytes} (hle : a.length + b.length ≤ 2 ^ 64)
    (hoff : p + b64 a.length = off) : EA(a ++ b, p) = (EA(a, p) ⋆ EA(b, off)) := by
  rw [eq_append_At p a b hle, hoff]
private theorem eq_app3_At {p : B64} (p1 p2 : B64) {a b c : Bytes}
    (hle : a.length + b.length + c.length ≤ 2 ^ 64) (h1 : p + b64 a.length = p1)
    (h2 : p1 + b64 b.length = p2) : EA(a ++ b ++ c, p) = (EA(a, p) ⋆ EA(b, p1) ⋆ EA(c, p2)) := by
  rw [eq_app_At p2 (a := a ++ b) (by rw [List.length_append]; omega) (by rw [List.length_append,
    BitVec.ofNat_add, ← BitVec.add_assoc, h1, h2]), eq_app_At p1 (by omega) h1, sep_assoc]
private theorem eq_At_split2 {p : B64} {bs : Bytes} (k : Nat) (hk : k ≤ bs.length)
    (hle : bs.length ≤ 2 ^ 64) : EA(bs, p) = (EA(bs.take k, p) ⋆ EA(bs.drop k, p + b64 k)) := by
  conv => lhs; rw [← List.take_append_drop k bs]
  rw [eq_append_At p (bs.take k) (bs.drop k)
    (by rw [← List.length_append, List.take_append_drop]; exact hle), List.length_take_of_le hk]
public theorem eq_At_split3 {p : B64} {bs : Bytes} (a b : Nat) (hab : a + b ≤ bs.length)
    (hle : bs.length ≤ 2 ^ 64) : EA(bs, p) = (EA(bs.take a, p) ⋆ EA((bs.drop a).take b, p + b64 a)
      ⋆ EA((bs.drop a).drop b, p + b64 (a + b))) := by
  rw [eq_At_split2 a (by omega) hle, eq_At_split2 (p := p + b64 a) (bs := bs.drop a) b
    (by rw [List.length_drop]; omega) (by rw [List.length_drop]; omega), BitVec.add_assoc,
    ← BitVec.ofNat_add, ← sep_assoc]
private theorem eq_At_to_array32_1 {p : B64} {bs : Bytes} (h4 : bs.length = 4) :
    EA(bs, p) = array (t := i32) p [u32FromLE bs] := by
  obtain ⟨hl, hf⟩ := bytesToWords32_spec 1 bs (by omega)
  rcases hw : bytesToWords32 1 bs with _ | ⟨w, _ | _⟩ <;> simp [hw] at hl
  have hwe := bytesToWords32_getElem 1 bs 0 (by simp [hw]); simp [hw] at hwe
  rw [← hwe, array32_eq_At _ [w] (by simp), ← hf, hw]
private theorem eq_At_to_array64_2 {p : B64} {bs : Bytes} (h16 : bs.length = 16) :
    ∃ a b : B64, EA(bs, p) = array64 p [a, b] := by
  obtain ⟨hl, hf⟩ := bytesToWords64_spec 2 bs (by omega)
  rcases hw : bytesToWords64 2 bs with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp [hw] at hl
  exact ⟨a, b, by rw [array64_eq_At _ [a, b] (by simp), ← hf, hw]⟩
private theorem array64_2_eq_At_16 {p a b : B64} : ∃ bs : Bytes, bs.length = 16 ∧
    EA(bs, p) = array64 p [a, b] := ⟨[a, b].flatMap u64ToLE,
  by simp [u64ToLE, natToLEBytes_length], (array64_eq_At p _ (by simp)).symm⟩
private theorem array64_3_eq_At_24 {p a b c : B64} : ∃ bs : Bytes, bs.length = 24 ∧
    EA(bs, p) = array64 p [a, b, c] := ⟨[a, b, c].flatMap u64ToLE,
  by simp [u64ToLE, natToLEBytes_length], (array64_eq_At p _ (by simp)).symm⟩
private theorem eq_replicate24_array64_0 (p : B64) : EA(List.replicate 24 0, p) =
    array64 p [0#64, 0#64, 0#64] := by rw [array64_eq_At p _ (by decide),
  show ([0#64, 0#64, 0#64] : List (B64)).flatMap u64ToLE = List.replicate 24 0 by decide]
private theorem chacha20XorAux_congr : ∀ f1 f2 (msg keyBs : Bytes) (ctr : BitVec 32)
    (nonceBs : Bytes), msg.length ≤ f1 → msg.length ≤ f2 →
      chacha20XorAux f1 keyBs ctr nonceBs msg = chacha20XorAux f2 keyBs ctr nonceBs msg
  | 0, f2, msg, _, _, _, h1, _ => by
      rw [List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero h1)]; cases f2 <;> rfl
  | _ + 1, 0, _, _, _, _, _, h2 => by
      rw [List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero h2)]; rfl
  | _ + 1, _ + 1, [], _, _, _, _, _ => rfl
  | f1 + 1, f2 + 1, b :: rest, keyBs, ctr, nonceBs, h1, h2 => by
      simp only [chacha20XorAux]; congr 1
      exact chacha20XorAux_congr f1 f2 ((b :: rest).drop 64) keyBs (ctr + 1#32) nonceBs
        (by simp at h1 ⊢; omega) (by simp at h2 ⊢; omega)
private theorem chacha20_xor_step (msg keyBs : Bytes) (ctr : BitVec 32) (nonceBs : Bytes)
    (hle : 64 ≤ msg.length) : chacha20_xor keyBs ctr nonceBs msg = xorBytes (msg.take 64)
      (chacha20BlockBytes keyBs ctr nonceBs) ++ chacha20_xor keyBs (ctr + 1#32) nonceBs
      (msg.drop 64) := by cases msg with | nil => simp at hle | cons b rest =>
  unfold chacha20_xor; rw [List.length_cons]; simp only [chacha20XorAux]; congr 1
  exact chacha20XorAux_congr rest.length ((b :: rest).drop 64).length _ _ _ _
    (by simp only [List.length_drop, List.length_cons]; omega) (Nat.le_refl _)
private theorem xorBytes_len (xs ys : Bytes) :
    (xorBytes xs ys).length = min xs.length ys.length := by
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons x xs ih => cases ys with | nil => rfl | cons y ys => simp [xorBytes, ih ys]
private theorem chacha20_xor_le64 (msg keyBs : Bytes) (ctr : BitVec 32) (nonceBs : Bytes)
    (hpos : 1 ≤ msg.length) (hle : msg.length ≤ 64) :
    chacha20_xor keyBs ctr nonceBs msg = xorBytes msg (chacha20BlockBytes keyBs ctr nonceBs) := by
  cases msg with | nil => simp at hpos | cons b rest =>
    unfold chacha20_xor; rw [List.length_cons]; simp only [chacha20XorAux,
      List.take_of_length_le hle, List.drop_eq_nil_of_le hle]
    rw [show chacha20XorAux rest.length keyBs (ctr + 1#32) nonceBs [] = [] by cases rest <;> rfl,
      List.append_nil]
private theorem chacha20XorCore_byteXor_wp {cout pks cinp clen : B64} {remOut ks remIn : Bytes}
    {R : MPred} {Q : Post []} {X : XPost} {m : Mem 64} (houtL : remOut.length = clen.toNat)
    (hksL : ks.length = 64) (hinL : remIn.length = clen.toNat) (hpos : 1 ≤ clen.toNat)
    (hlt : clen.toNat < 64) (hm : (EA(remOut, cout) ⋆ EA(ks, pks) ⋆ EA(remIn, cinp) ⋆ R) m)
    (hQ : ∀ m', (EA(xorBytes remIn ks, cout) ⋆ EA(ks, pks) ⋆ EA(remIn, cinp) ⋆ R) m' → Q () m') :
    wp chaChaPolyEnv Q X (.group (fun _ => .cons (fun _ => .ret ()) .nil) fun Js =>
      .group (fun (Js₁ : Tup Cont [[i64]]) => .cons (fun p =>
        xorLoopBody i8 1 (.var clen) cinp pks cout p.fst Js₁.fst Js.fst) .nil)
      fun Js₁ => .jump Js₁.fst (.imm 0, ())) m := by
  have hxorL : (xorBytes remIn ks).length = remIn.length := by rw [xorBytes_len]; omega
  refine wp_loop_break_group
    (fun _ m' => (EA(xorBytes remIn ks, cout) ⋆ EA(ks, pks) ⋆ EA(remIn, cinp) ⋆ R) m')
    (fun n (idx, ()) m1 => ∃ j < clen.toNat, n = clen.toNat - 1 - j ∧ idx = b64 j ∧
      (EA(List.take j (xorBytes remIn ks) ++ List.drop j remOut, cout) ⋆
        (EA(ks, pks) ⋆ EA(remIn, cinp) ⋆ R)) m1) (fun _ ⟨⟩ m' hm' => by
      t_wp_unfold; exact hQ m' (sep_ac hm')) (fun B L n ⟨idx, ⟨⟩⟩ m1 hB hL ⟨j, hjLt, hn, hidx,
      hm1⟩ => ?_) (fun B L _ hL => by
      t_wp_unfold; exact hL (clen.toNat - 1) (0#64, ()) m ⟨0, hpos, rfl, rfl,
        by simpa using sep_ac hm⟩); subst hidx
  have hcurL : (List.take j (xorBytes remIn ks) ++ List.drop j remOut).length = clen.toNat := by
    rw [List.length_append, List.length_take_of_le (by omega), List.length_drop]; omega
  t_wp_unfold; rw [loadu8_At (base := cinp) (bs := remIn) (i := j) (by omega) (by omega)
    (R := EA(ks, pks) ⋆ EA(List.take j (xorBytes remIn ks) ++ List.drop j remOut, cout) ⋆ R)
    (sep_ac hm1), loadu8_At (base := pks) (bs := ks) (i := j) (by omega) (by omega) (R :=
    EA(List.take j (xorBytes remIn ks) ++ List.drop j remOut, cout) ⋆ EA(remIn, cinp) ⋆ R)
    (sep_ac hm1)]; t_wp_unfold
  have ⟨hok, hm2⟩ := storeu8_At (base := cout) (bs := List.take j (xorBytes remIn ks) ++ List.drop
      j remOut) (i := j) (BitVec.ofNat 8 remIn[j].toNat ^^^ BitVec.ofNat 8 ks[j].toNat)
    (by omega) (by omega) (sep_ac hm1 : (EA(List.take j (xorBytes remIn ks) ++ List.drop j remOut,
      cout) ⋆ (EA(ks, pks) ⋆ EA(remIn, cinp) ⋆ R)) m1)
  refine ⟨hok, ?_⟩; rw [show (List.take j (xorBytes remIn ks) ++ List.drop j remOut).set j
      (UInt8.ofNat (BitVec.ofNat 8 remIn[j].toNat ^^^ BitVec.ofNat 8 ks[j].toNat).toNat) = List.take
      (j + 1) (xorBytes remIn ks) ++ List.drop (j + 1) remOut by rw [uint8_bv8_xor,
      ← xorBytes_getElem remIn ks j (by omega) (by omega), take_append_drop_set (xorBytes remIn ks)
      remOut j (by omega) (by omega)]] at hm2
  obtain ⟨hjAdd, hultEq⟩ := bv64_step_ult (s := 1) (j := j) (b := clen) (by omega)
  simp only [Nat.one_mul, show (1#64 : B64) = 1 from rfl] at hjAdd hultEq
  refine ⟨fun hmore => ?_, fun hdone => ?_⟩
  · rw [hultEq, decide_eq_true_eq] at hmore; rw [hjAdd]
    exact hL (clen.toNat - 1 - (j + 1)) (b64 (j + 1), ()) _ (by omega) ⟨j + 1, hmore, rfl, rfl, hm2⟩
  · rw [hultEq, decide_eq_false_iff_not] at hdone; rw [show j + 1 = clen.toNat by omega,
      List.take_of_length_le (by omega), List.drop_of_length_le (by omega), List.append_nil] at hm2
    exact hB () _ (sep_ac hm2)
private theorem chacha20XorCore_wordXor_wp {cout pks cinp : B64} {out64 ks64 in64 : Bytes}
    {R : MPred} {Q : Post []} {X : XPost} {m : Mem 64} {J : Cont []} (houtL : out64.length = 64)
    (hksL : ks64.length = 64) (hinL : in64.length = 64) (hm : (EA(out64, cout) ⋆ EA(ks64, pks) ⋆
        EA(in64, cinp) ⋆ R) m) (hJ : ∀ m', (EA(xorBytes in64 ks64, cout) ⋆ EA(ks64, pks) ⋆
        EA(in64, cinp) ⋆ R) m' → J () m') : wp chaChaPolyEnv Q X (.group (fun (Js₂ : Tup
    Cont [[i64]]) => .cons (fun p => xorLoopBody i64 8 (.imm 64) cinp pks cout p.fst Js₂.fst J)
    .nil) fun Js₂ => .jump Js₂.fst (.imm 0, ())) m := by
  obtain ⟨hlO, hfO⟩ := bytesToWords64_spec 8 out64 (by omega)
  obtain ⟨hlK, hfK⟩ := bytesToWords64_spec 8 ks64 (by omega)
  obtain ⟨hlI, hfI⟩ := bytesToWords64_spec 8 in64 (by omega)
  let outW := bytesToWords64 8 out64; let ksW := bytesToWords64 8 ks64
  let inW := bytesToWords64 8 in64; let xorW := List.zipWith (· ^^^ ·) inW ksW
  have hxorWL : xorW.length = 8 := by simp [xorW, inW, ksW, hlI, hlK]
  have hmArr : (array64 cout outW ⋆ array64 pks ksW ⋆ array64 cinp inW ⋆ R) m := by
    rw [array64_eq_At cout outW (by rw [hlO]; decide), array64_eq_At pks ksW (by rw [hlK]; decide),
      array64_eq_At cinp inW (by rw [hlI]; decide), hfO, hfK, hfI]; exact hm
  refine wp_loop_group (fun n (k, ()) m1 => ∃ j < 8, n = 7 - j ∧ k = b64 (8 * j) ∧ (array64 cout
      (List.take j xorW ++ List.drop j outW) ⋆ (array64 pks ksW ⋆ array64 cinp inW ⋆ R)) m1)
    (fun L n ⟨k, ⟨⟩⟩ m1 hL ⟨j, hjLt, hn, hk, hm1⟩ => ?_)
    (fun L hL => by t_wp_unfold; exact hL 7 (0#64, ()) m ⟨0, by decide, rfl, rfl, sep_ac hmArr⟩)
  subst hk; have hcurWL : (List.take j xorW ++ List.drop j outW).length = 8 := by
    rw [List.length_append, List.length_take_of_le (by omega), List.length_drop, hlO]; omega
  t_wp_unfold; rw [loadVal_array64 (i := j) (by rw [hlI]; exact hjLt) (sep_ac hm1 : (array64 cinp
    inW ⋆ (array64 pks ksW ⋆ array64 cout (List.take j xorW ++ List.drop j outW) ⋆ R)) m1),
    loadVal_array64 (i := j) (by rw [hlK]; exact hjLt) (sep_ac hm1 : (array64 pks ksW ⋆ (array64
    cinp inW ⋆ array64 cout (List.take j xorW ++ List.drop j outW) ⋆ R)) m1)]; t_wp_unfold
  have ⟨hok, hm2⟩ := store_array64 (a := cout) (xs := List.take j xorW ++ List.drop j outW) (i := j)
    (inW[j] ^^^ ksW[j]) (by rw [hcurWL]; exact hjLt) hm1
  refine ⟨hok, ?_⟩; have hzw : xorW[j]'(by omega) = inW[j] ^^^ ksW[j] := by
    dsimp only [xorW]; rw [List.getElem_zipWith]; rfl
  have hsetEq : (List.take j xorW ++ List.drop j outW).set j (inW[j] ^^^ ksW[j]) =
      List.take (j + 1) xorW ++ List.drop (j + 1) outW := by
    rw [← hzw, take_append_drop_set xorW outW j (by omega) (by rw [hxorWL, hlO])]
  rw [hsetEq] at hm2
  obtain ⟨hjAdd, hultEq⟩ := bv64_step_ult (s := 8) (j := j) (b := (64 : B64)) (by omega)
  rw [show (b64 8 : B64) = 8 from rfl] at hjAdd hultEq
  rw [show (64 : B64).toNat = 64 from rfl] at hultEq; refine ⟨fun hmore => ?_, fun hdone => ?_⟩
  · rw [hultEq, decide_eq_true_eq] at hmore; rw [hjAdd]
    exact hL (7 - (j + 1)) _ _ (by omega) ⟨j + 1, by omega, rfl, rfl, hm2⟩
  · rw [hultEq, decide_eq_false_iff_not] at hdone; rw [show j + 1 = 8 by omega,
      List.take_of_length_le (by omega), List.drop_of_length_le (by rw [hlO]; omega),
      List.append_nil, array64_eq_At cout xorW (by rw [hxorWL]; decide), array64_eq_At pks ksW
      (by rw [hlK]; decide), array64_eq_At cinp inW (by rw [hlI]; decide),
      flatMap_u64ToLE_zipWith_xor inW ksW (by rw [hlI, hlK]), hfI, hfK] at hm2
    exact hJ _ (sep_ac hm2)
private theorem chacha20_xor_split_blocks : ∀ k (msg keyBs : Bytes) (ctr : BitVec 32)
    (nonceBs : Bytes), 64 * k ≤ msg.length → chacha20_xor keyBs ctr nonceBs msg =
      chacha20_xor keyBs ctr nonceBs (msg.take (64 * k)) ++
        chacha20_xor keyBs (ctr + BitVec.ofNat 32 k) nonceBs (msg.drop (64 * k))
  | 0, msg, _, _, _, _ => by cases msg <;> simp [chacha20_xor, chacha20XorAux]
  | k + 1, msg, keyBs, ctr, nonceBs, hle => by
    have hs1 := chacha20_xor_step msg keyBs ctr nonceBs (by omega)
    have htL : (msg.take (64 * (k + 1))).length = 64 * (k + 1) := List.length_take_of_le hle
    rw [hs1, chacha20_xor_split_blocks k (msg.drop 64) keyBs (ctr + 1#32) nonceBs (by
        rw [List.length_drop]; omega), chacha20_xor_step (msg.take (64 * (k + 1))) keyBs ctr nonceBs
        (by omega), List.take_take, Nat.min_eq_left (by omega), List.drop_take,
      show 64 * (k + 1) - 64 = 64 * k by omega, List.drop_drop, show 64 + 64 * k = 64 * (k + 1)
        by omega, BitVec.add_assoc, show (1#32 : BitVec 32) = BitVec.ofNat 32 1 from rfl,
      ← BitVec.ofNat_add, Nat.add_comm 1 k, List.append_assoc]
private theorem chacha20XorCore_tail_wp {cout pks cinp clen pkn pnon : B64} {cctr : BitVec 32}
    {remOut ks0 remIn keyBs nonceBs : Bytes} {R : MPred} {Q : Post []} {X : XPost} {m : Mem 64}
    (houtL : remOut.length = clen.toNat) (hksL : ks0.length = 64) (hinL : remIn.length = clen.toNat)
    (hkeyL : keyBs.length = 32) (hnonceL : nonceBs.length = 12) (hlt : clen.toNat < 64) (hm :
    (EA(remOut, cout) ⋆ EA(ks0, pks) ⋆ EA(remIn, cinp) ⋆ EA(keyBs, pkn) ⋆ EA(nonceBs, pnon) ⋆ R) m)
    (hQ : ∀ ks1 : Bytes, ∀ m', ks1.length = 64 → (EA(chacha20_xor keyBs cctr nonceBs remIn, cout) ⋆
    EA(ks1, pks) ⋆ EA(remIn, cinp) ⋆ EA(keyBs, pkn) ⋆ EA(nonceBs, pnon) ⋆ R) m' → Q () m') : wp
    chaChaPolyEnv Q X (.let_ { sig := [i64, i64], code := .cmp .ne i64 .bool, args := (.var clen,
    .imm 0, ()) } fun p2 => .jnz (.var p2.fst) (.call "chacha20_block" (as := [i64, i64, i32, i64])
    (bs := []) (.var pks, .var pkn, .var cctr, .var pnon, ()) fun _ => .group (fun _ => .cons
    (fun _ => .ret ()) .nil) fun Js => .group (fun (Js₁ : Tup Cont [[i64]]) => .cons (fun p =>
    xorLoopBody i8 1 (.var clen) cinp pks cout p.fst Js₁.fst Js.fst) .nil) fun Js₁ => .jump
    Js₁.fst (.imm 0, ())) (.ret (PUnit.unit : Tup (Arg Val) []))) m := by
  t_wp_unfold; refine ⟨fun hne => ?_, fun heq => ?_⟩
  · have hpos : 1 ≤ clen.toNat := Nat.pos_of_ne_zero fun h0 => hne (BitVec.eq_of_toNat_eq h0)
    step_call; refine ⟨ks0, keyBs, nonceBs, EA(remOut, cout) ⋆ EA(remIn, cinp) ⋆ R, hksL, hkeyL,
      hnonceL, sep_ac hm, fun m1 hm1 => ?_⟩
    let ks1 := chacha20BlockBytes keyBs cctr nonceBs
    refine chacha20XorCore_byteXor_wp houtL (chacha20BlockBytes_length keyBs cctr nonceBs) hinL
      hpos hlt (R := EA(keyBs, pkn) ⋆ EA(nonceBs, pnon) ⋆ R) (sep_ac hm1) fun m2 hm2 => by
      rw [← chacha20_xor_le64 remIn keyBs cctr nonceBs (by omega) (by omega)] at hm2
      exact hQ ks1 m2 (chacha20BlockBytes_length keyBs cctr nonceBs) (sep_ac hm2)
  · have h0 : clen.toNat = 0 := by rw [heq]; rfl
    have hnilO := List.eq_nil_of_length_eq_zero (by omega : remOut.length = 0)
    have hnilI := List.eq_nil_of_length_eq_zero (by omega : remIn.length = 0); subst hnilO hnilI
    exact hQ ks0 m hksL (by rw [show chacha20_xor keyBs cctr nonceBs [] = [] from rfl]; exact hm)
private theorem aead_otk_split (keyBs nonceBs tail8 : Bytes) (base : B64) (htail8L : tail8.length
    = 8) :
    let blk0 := chacha20BlockBytes keyBs 0#32 nonceBs; let otk := aeadPoly1305Key keyBs nonceBs
    let scr40 := blk0.drop 32 ++ tail8
    otk.length = 32 ∧ scr40.length = 40 ∧ (EA(blk0, base) ⋆ EA(tail8, base + 64)) =
      (EA(otk, base) ⋆ EA(scr40, base + 32)) := by
  intro blk0 otk scr40; have hblk0L : blk0.length = 64 := chacha20BlockBytes_length _ _ _
  refine ⟨by dsimp only [otk, aeadPoly1305Key]; rw [List.length_take_of_le (by rw [hblk0L]; omega)],
    by simp [scr40, hblk0L, htail8L], ?_⟩
  rw [eq_At_split2 32 (by rw [hblk0L]; decide) (by rw [hblk0L]; decide),
    show scr40 = blk0.drop 32 ++ tail8 from rfl, show b64 32 = 32 from rfl, eq_app_At (base + 64)
      (by rw [List.length_drop, hblk0L, htail8L]; decide)
      (by rw [List.length_drop, hblk0L]; rw [BitVec.add_assoc]; rfl)]
  dsimp only [otk, aeadPoly1305Key]; ac_rfl
private theorem aead_otk_mac_wp {rs : List Ty} {tagPtr wsPtr keyPtr noncePtr aadPtr alen ctPtr clen
    : B64} {tag0 blk0 tail8 aadBs ctBs keyBs nonceBs : Bytes} {R : MPred} {Q : Post rs} {X : XPost}
    {m : Mem 64} {k : PUnit → Expr Val Cont rs} (htag0L : tag0.length = 16) (hblk0L : blk0.length =
    64) (htail8L : tail8.length = 8) (hkeyL : keyBs.length = 32) (hnonceL : nonceBs.length = 12)
    (haadLt : aadBs.length < 2 ^ 64) (hctLt : ctBs.length < 2 ^ 64) (hal : alen = b64 aadBs.length)
    (hcl : clen = b64 ctBs.length) (hm : (EA(blk0, wsPtr) ⋆ EA(tail8, wsPtr + 64) ⋆ EA(tag0,
    tagPtr) ⋆ EA(keyBs, keyPtr) ⋆ EA(nonceBs, noncePtr) ⋆ EA(aadBs, aadPtr) ⋆ EA(ctBs, ctPtr) ⋆ R)
    m) (hk : ∀ scr40' : Bytes, ∀ m', scr40'.length = 40 → let otk := aeadPoly1305Key keyBs nonceBs
    (EA(poly1305_mac otk (aeadMacData aadBs ctBs), tagPtr) ⋆ EA(otk, wsPtr) ⋆ EA(scr40', wsPtr +
      32) ⋆ EA(aadBs, aadPtr) ⋆ EA(ctBs, ctPtr) ⋆ EA(keyBs, keyPtr) ⋆ EA(nonceBs, noncePtr) ⋆ R) m'
    → wp chaChaPolyEnv Q X (k ()) m') : wp chaChaPolyEnv Q X (.call "chacha20_block" (as := [i64,
    i64, i32, i64]) (bs := []) (.var wsPtr, .var keyPtr, .imm 0, .var noncePtr, ()) fun _ => .call
    "poly1305_aead_mac" (as := [i64, i64, i64, i64, i64, i64]) (bs := []) (.var tagPtr, .var wsPtr,
    .var aadPtr, .var alen, .var ctPtr, .var clen, ()) k) m := by
  step_call; refine ⟨blk0, keyBs, nonceBs, EA(tail8, wsPtr + 64) ⋆ EA(tag0, tagPtr) ⋆
    EA(aadBs, aadPtr) ⋆ EA(ctBs, ctPtr) ⋆ R, hblk0L, hkeyL, hnonceL, sep_ac hm, fun m1 hm1 => ?_⟩
  obtain ⟨hotkL, hscr40L, hAtS⟩ := aead_otk_split keyBs nonceBs tail8 wsPtr htail8L
  let otk := aeadPoly1305Key keyBs nonceBs
  let scr40 := (chacha20BlockBytes keyBs 0#32 nonceBs).drop 32 ++ tail8
  have h1 : ((EA(chacha20BlockBytes keyBs 0#32 nonceBs, wsPtr) ⋆ EA(tail8, wsPtr + 64)) ⋆
      EA(tag0, tagPtr) ⋆ EA(aadBs, aadPtr) ⋆ EA(ctBs, ctPtr) ⋆ EA(keyBs, keyPtr) ⋆
      EA(nonceBs, noncePtr) ⋆ R) m1 := sep_ac hm1
  rw [hAtS] at h1
  step_call; refine ⟨tag0, otk, scr40, aadBs, ctBs, EA(keyBs, keyPtr) ⋆ EA(nonceBs, noncePtr) ⋆ R,
    htag0L, hotkL, hscr40L, haadLt, hctLt, hal, hcl, sep_ac h1, fun scr40' m2 hscr40'L hm2 =>
    hk scr40' m2 hscr40'L (by dsimp only [otk] at hm2; exact sep_ac hm2)⟩
private theorem poly1305_finish_post {pout pkey pmsg : B64} {Q : Post [i64]} {X : XPost}
    {m : Mem 64}
    {tag0 blk keyBs msgBs : Bytes} {h0 h1 h2 : B64} {R : MPred} (htag0L : tag0.length = 16)
    (hblkL : blk.length = 16) (hkey32 : keyBs.length = 32) (hh2 : h2.toNat ≤ 4) (hm : (array64 (pout
    + 16) [h0, h1, h2] ⋆ EA(tag0, pout) ⋆ EA(blk, pout + 40) ⋆ EA(keyBs, pkey) ⋆ EA(msgBs, pmsg)
    ⋆ R) m) (hblks : poly1305AccVal h0 h1 h2 = poly1305Blocks (poly1305Clamp (leBytesToNat
    (keyBs.take 16))) 0 msgBs) (hQ : ∀ (rc : B64) (tagOut wsTail : Bytes) (m' : Mem 64),
    tagOut.length = 16 → wsTail.length = 40 → rc = 0#64 ∨ rc = 1#64 → (rc = 1#64 ↔ keyBs.length =
    32) → (rc = 1#64 → tagOut = poly1305_mac keyBs msgBs ∧ wsTail = List.replicate 40 0) →
    (EA(tagOut ++ wsTail, pout) ⋆ EA(keyBs, pkey) ⋆ EA(msgBs, pmsg) ⋆ R) m' → Q (rc, ()) m') : wp
    chaChaPolyEnv Q X (.call "poly1305_finish" (as := [i64, i64, i64]) (bs := []) (.var pout, .var
    (pout + 16), .var pkey, ()) fun _ => .call "memzero_bytes" (as := [i64, i64]) (bs := []) (.var
    (pout + 16), .imm 40, ()) fun _ => .ret (.imm 1, ())) m := by
  step_call; refine ⟨h0, h1, h2, tag0, keyBs, EA(blk, pout + 40) ⋆ EA(msgBs, pmsg) ⋆ R, hh2, htag0L,
    hkey32, sep_ac hm, fun m3 hm3 => ?_⟩
  obtain ⟨st24, hst24L, hst24Eq⟩ :=
    array64_3_eq_At_24 (p := pout + 16) (a := h0) (b := h1) (c := h2)
  let tagOut := natToLEBytes 16 ((poly1305AccVal h0 h1 h2 + leBytesToNat
    ((keyBs.drop 16).take 16)) % 2 ^ 128)
  have hws40At : EA(st24 ++ blk, pout + 16) =
      (array64 (pout + 16) [h0, h1, h2] ⋆ EA(blk, pout + 40)) := by
    rw [eq_app_At (pout + 40) (by rw [hst24L, hblkL]; decide)
      (by rw [hst24L, BitVec.add_assoc]; rfl), hst24Eq]
  step_call; refine ⟨st24 ++ blk, EA(tagOut, pout) ⋆ EA(keyBs, pkey) ⋆ EA(msgBs, pmsg) ⋆ R,
    by simp [hst24L, hblkL], by simp [hst24L, hblkL],
    by rw [hws40At]; dsimp only [tagOut]; exact sep_ac hm3, fun m4 hm4 => ?_⟩
  rw [show (st24 ++ blk).length = 40 by simp [hst24L, hblkL]] at hm4; t_wp_unfold
  exact hQ 1#64 tagOut (List.replicate 40 0) m4 (natToLEBytes_length _ _) (by simp) (Or.inr rfl)
    ⟨fun _ => hkey32, fun _ => rfl⟩
    (fun _ => ⟨by unfold poly1305_mac; dsimp only; rw [← hblks], rfl⟩)
    (by rw [eq_app_At (pout + 16) (by rw [natToLEBytes_length, List.length_replicate]; decide)
      (by rw [natToLEBytes_length]; rfl)]; exact sep_ac hm4)
private theorem poly1305_merge_msg {pmsg pt pout pkey h0 h1 h2 : B64} {msgBs msgPre msgTail tag0 blk
    keyBs : Bytes} {R : MPred} {m : Mem 64} (hm : (array64 (pout + 16) [h0, h1, h2] ⋆ EA(msgPre,
    pmsg) ⋆ EA(keyBs, pkey) ⋆ (EA(msgTail, pt) ⋆ EA(tag0, pout) ⋆ EA(blk, pout + 40) ⋆ R)) m)
    (hmsgSplit : EA(msgBs, pmsg) = (EA(msgPre, pmsg) ⋆ EA(msgTail, pt))) : (array64 (pout + 16) [h0,
    h1, h2] ⋆ EA(tag0, pout) ⋆ EA(blk, pout + 40) ⋆ EA(keyBs, pkey) ⋆ EA(msgBs, pmsg) ⋆ R) m := by
  have h1 : ((EA(msgPre, pmsg) ⋆ EA(msgTail, pt)) ⋆ array64 (pout + 16) [h0, h1, h2] ⋆
      EA(tag0, pout) ⋆ EA(blk, pout + 40) ⋆ EA(keyBs, pkey) ⋆ R) m := sep_ac hm
  rw [← hmsgSplit] at h1; exact sep_ac h1
public theorem chacha20XorCore_wp : ∀ args m Q X, chacha20XorCoreSpec args m Q X →
      Func.spec chaChaPolyEnv chacha20XorCoreBody args m Q X := by
  rintro ⟨pout, pks, pinp, ilen, pkn, ctr, ⟨⟩⟩ m Q X
    ⟨oldOut, oldKs, inBs, keyBs, nonceBs, R, houtL, hksL, hkeyL, hnonceL, hinLt, hilenEq, hm, hQ⟩
  let totBlks := inBs.length / 64; let Rkn := EA(keyBs, pkn) ⋆ EA(nonceBs, pkn + 32); let
    xorSt (db : Nat) (remOut ksCur : Bytes) (cout cinp clen : B64) (cctr : BitVec 32) (m' : Mem 64)
    : Prop := db * 64 ≤ inBs.length ∧ cout = pout + b64 (64 * db) ∧ cinp = pinp + b64 (64 * db) ∧
    clen = b64 (inBs.length - 64 * db) ∧ cctr = ctr + BitVec.ofNat 32 db ∧ remOut.length =
    inBs.length - 64 * db ∧ ksCur.length = 64 ∧ (EA(chacha20_xor keyBs ctr nonceBs (inBs.take (64 *
        db)) ++ remOut, pout) ⋆ EA(ksCur, pks) ⋆ EA(inBs, pinp) ⋆ Rkn ⋆ R) m'
  let tailPost : Tup Val [i64, i64, i64, i32] → MPred := fun (co, ci, cl, cc, ()) m' =>
    cl.toNat < 64 ∧ ∃ remOut ksCur, xorSt totBlks remOut ksCur co ci cl cc m'
  dsimp only [Func.spec, Func.wp, chacha20XorCoreBody]; t_wp_unfold; refine wp_loop_group (fun n xs
    m1 => n = 0 ∧ tailPost xs m1) (fun _ n ⟨cout, cinp, clen, cctr, ⟨⟩⟩ m1 _ ⟨_, hlt, remOut, ksCur,
    hle, hcout, hcinp, hclen, hcctr, hroL, hksCurL, hm1⟩ => ?_) (fun J hJ => ?_)
  · subst hcout hcinp hcctr; have hclN : clen.toNat = inBs.length - 64 * totBlks := by
      rw [hclen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have htotLe := Nat.mul_div_le inBs.length 64
    let outPre := chacha20_xor keyBs ctr nonceBs (inBs.take (64 * totBlks))
    have houtPreL : outPre.length = 64 * totBlks := by
      dsimp only [outPre]; rw [chacha20_xor_length, List.length_take_of_le htotLe]
    have hinSp := eq_At_split2 (p := pinp) (bs := inBs) (64 * totBlks) htotLe (Nat.le_of_lt hinLt)
    rw [eq_app_At (pout + b64 (64 * totBlks)) (a := outPre) (b := remOut)
      (by rw [houtPreL, hroL]; omega) (by rw [houtPreL]), hinSp] at hm1; dsimp only [Rkn] at hm1
    refine chacha20XorCore_tail_wp (hroL.trans hclN.symm) hksCurL (by rw [List.length_drop, hclN])
      hkeyL hnonceL hlt (R := EA(outPre, pout) ⋆ EA(inBs.take (64 * totBlks), pinp) ⋆ R)
      (sep_ac hm1) fun ks1 m2 hks1L hm2 => hQ ks1 m2 hks1L ?_
    rw [chacha20_xor_split_blocks totBlks inBs keyBs ctr nonceBs htotLe,
      eq_app_At (pout + b64 (64 * totBlks)) (a := outPre)
        (by rw [houtPreL, chacha20_xor_length, List.length_drop]; omega) (by rw [houtPreL]), hinSp]
    exact sep_ac hm2
  · t_wp_unfold; refine ⟨fun hge64 => ?_, fun hlt64 => ?_⟩
    · have hlenGe := (bv64_ule_iff 64 (by decide) hinLt).mp (by simpa [hilenEq] using hge64)
      refine wp_loop_break_group tailPost (fun n (co, ci, cl, cc, ()) m1 => ∃ d < totBlks,
          n = totBlks - 1 - d ∧ ∃ remOut ksCur, xorSt d remOut ksCur co ci cl cc m1)
        (fun _ xs m' htp => by t_wp_unfold; exact hJ 0 xs m' ⟨rfl, htp⟩) (fun B L n ⟨cout, cinp,
          clen, cctr, ⟨⟩⟩ m1 hB hL ⟨d, hdLt, hn, remOut, ksCur, hle, hcout, hcinp, hclen, hcctr,
          hroL, hksCurL, hm1⟩ => ?_) (fun B L _ hL => by
          t_wp_unfold; refine hL (totBlks - 1) (pout, pinp, ilen, ctr, ()) m ⟨0, Nat.div_pos hlenGe
            (by decide), rfl, oldOut, oldKs, by simp, by simp, by simp, by simp [hilenEq], by simp,
            by simp [houtL], hksL, ?_⟩
          rw [Nat.mul_zero, List.take_zero, show chacha20_xor keyBs ctr nonceBs [] = [] from rfl,
            List.nil_append]; dsimp only [Rkn]; exact sep_ac hm); subst hcout hcinp hcctr
      have hoff64 : 64 * d + 64 ≤ inBs.length := (by have : d + 1 ≤ inBs.length / 64 := hdLt; omega)
      let outDone := chacha20_xor keyBs ctr nonceBs (inBs.take (64 * d))
      let outBlk := remOut.take 64; let remOut' := remOut.drop 64; let inPre := inBs.take (64 * d)
      let inBlk := (inBs.drop (64 * d)).take 64; let inPost := inBs.drop (64 * d + 64)
      let po1 := pout + b64 (64 * d); let po2 := pout + b64 (64 * d + 64)
      let pi1 := pinp + b64 (64 * d); let pi2 := pinp + b64 (64 * d + 64)
      have houtDoneL : outDone.length = 64 * d := by
        dsimp only [outDone]; rw [chacha20_xor_length, List.length_take_of_le (by omega)]
      have houtBlkL : outBlk.length = 64 := List.length_take_of_le (by omega)
      have hinBlkL : inBlk.length = 64 := List.length_take_of_le (by rw [List.length_drop]; omega)
      have hremOut'L : remOut'.length = inBs.length - (64 * d + 64) := (by simp [remOut']; omega)
      have houtSplit : EA(outDone ++ remOut, pout) =
          (EA(outDone, pout) ⋆ EA(outBlk, po1) ⋆ EA(remOut', po2)) := by
        rw [eq_app_At po1 (by rw [houtDoneL, hroL]; omega) (by rw [houtDoneL]),
          eq_At_split2 (p := po1) (bs := remOut) 64 (by rw [hroL]; omega) (by rw [hroL]; omega),
          BitVec.add_assoc, ← BitVec.ofNat_add, ← sep_assoc]
      have hinSplit : EA(inBs, pinp) = (EA(inPre, pinp) ⋆ EA(inBlk, pi1) ⋆ EA(inPost, pi2)) := by
        rw [eq_At_split3 (64 * d) 64 hoff64 (Nat.le_of_lt hinLt), List.drop_drop]
      rw [houtSplit, hinSplit] at hm1; dsimp only [Rkn] at hm1; step_call
      let Rf := EA(outDone, pout) ⋆ EA(remOut', po2) ⋆ EA(inPre, pinp) ⋆ EA(inPost, pi2) ⋆ R
      refine ⟨ksCur, keyBs, nonceBs, EA(outBlk, po1) ⋆ EA(inBlk, pi1) ⋆ Rf, hksCurL, hkeyL, hnonceL,
        by dsimp only [Rf]; exact sep_ac hm1, fun m2 hm2 => ?_⟩
      let ks1 := chacha20BlockBytes keyBs (ctr + BitVec.ofNat 32 d) nonceBs
      have hks1L : ks1.length = 64 := chacha20BlockBytes_length _ _ _
      refine wp_loop_group (fun n (_ : Tup Val []) m3 => n = 0 ∧ (EA(xorBytes inBlk ks1, po1) ⋆
          EA(inBlk, pi1) ⋆ EA(ks1, pks) ⋆ Rkn ⋆ Rf) m3) (fun _ _ _ m3 _ ⟨_, hm3⟩ => ?_)
        (fun J2 hJ2 => chacha20XorCore_wordXor_wp houtBlkL hks1L hinBlkL (R := Rkn ⋆ Rf)
          (by dsimp only [ks1, po1, pi1, Rkn] at hm2 ⊢; exact sep_ac hm2) fun m3 hm3 =>
          hJ2 0 () m3 ⟨rfl, by dsimp only [ks1, po1, pi1, Rkn] at hm3 ⊢; exact sep_ac hm3⟩)
      have hlenSub := bv64_sub64 (n := inBs.length) (k := d) (by omega) (by omega)
      have hstepDone : outDone ++ xorBytes inBlk ks1 =
          chacha20_xor keyBs ctr nonceBs (inBs.take (64 * (d + 1))) := by
        rw [chacha20_xor_split_blocks d (inBs.take (64 * (d + 1))) keyBs ctr nonceBs
            (by rw [List.length_take_of_le (by omega)]; omega), List.take_take, Nat.min_eq_left
          (by omega), List.drop_take, show 64 * (d + 1) - 64 * d = 64 by omega]
        exact congrArg (outDone ++ ·)
          (chacha20_xor_le64 inBlk keyBs _ nonceBs (by omega) (by omega)).symm
      have hxorL : (xorBytes inBlk ks1).length = 64 := by rw [xorBytes_len, hinBlkL, hks1L]; decide
      have hm3' : (EA(chacha20_xor keyBs ctr nonceBs (inBs.take (64 * (d + 1))) ++ remOut', pout) ⋆
          EA(ks1, pks) ⋆ EA(inBs, pinp) ⋆ Rkn ⋆ R) m3 := by
        dsimp only [Rf] at hm3; rw [← hstepDone, eq_app3_At po1 po2 (a := outDone)
          (b := xorBytes inBlk ks1) (c := remOut') (by rw [houtDoneL, hxorL, hremOut'L]; omega)
          (by rw [houtDoneL]) (by rw [hxorL, BitVec.add_assoc, ← BitVec.ofNat_add]), hinSplit]
        exact sep_ac hm3
      t_wp_unfold; rw [hclen]; refine ⟨fun hmore => ?_, fun hdone => ?_⟩
      · have hltTot : d + 1 < totBlks := by
          have hu : BitVec.ule 64 (b64 (inBs.length - 64 * d) - 64) = true := by simpa using hmore
          rw [hlenSub] at hu; have hge := (bv64_ule_iff 64 (by decide) (by omega)).mp hu
          have hdiv := Nat.div_le_div_right (c := 64) (by omega : 64 * (d + 2) ≤ inBs.length)
          rw [Nat.mul_div_cancel_left _ (by decide)] at hdiv; omega
        rw [bv64_add64 pout, bv64_add64 pinp, hlenSub, bv32_add1]; exact hL (totBlks - 1 - (d + 1))
          _ _ (by omega) ⟨d + 1, hltTot, rfl, remOut', ks1, by omega, rfl, rfl, rfl, rfl,
            by rw [hremOut'L]; omega, hks1L, hm3'⟩
      · have hltRem : inBs.length - 64 * (d + 1) < 64 := Nat.not_le.mp fun hc => by
          have hu := (bv64_ule_iff 64 (by decide) (by omega)).mpr hc
          rw [← hlenSub, show b64 64 = 64 from rfl, hdone] at hu; cases hu
        have heqTot : d + 1 = totBlks := by
          rw [show totBlks = (64 * (d + 1) + (inBs.length - 64 * (d + 1))) / 64 from
            congrArg (· / 64) (by omega), Nat.mul_add_div (by decide), Nat.div_eq_of_lt hltRem]
        rw [bv64_add64 pout, bv64_add64 pinp, hlenSub, bv32_add1]; rw [heqTot] at hm3' ⊢
        refine hB _ _ ⟨?_, remOut', ks1, (by rw [Nat.mul_comm]; exact Nat.mul_div_le _ 64), rfl,
          rfl, rfl, rfl, by rw [hremOut'L]; omega, hks1L, hm3'⟩
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : inBs.length - 64 * totBlks < 2 ^ 64),
          ← heqTot]; exact hltRem
    · have hlenLt : inBs.length < 64 := Nat.not_le.mp fun hc => by
        have hu : BitVec.ule 64 ilen = true := by
          rw [hilenEq]; exact (bv64_ule_iff 64 (by decide) hinLt).mpr hc
        rw [hlt64] at hu; cases hu
      have htot0 : totBlks = 0 := Nat.div_eq_of_lt hlenLt; have hclLt : ilen.toNat < 64 := by
        rw [hilenEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hinLt]; exact hlenLt
      refine hJ 0 (pout, pinp, ilen, ctr, ()) m ⟨rfl, hclLt, oldOut, oldKs, by simp [htot0],
        by simp [htot0], by simp [htot0], by simp [htot0, hilenEq], by simp [htot0],
        by simp [htot0, houtL], hksL, ?_⟩
      rw [htot0, Nat.mul_zero, List.take_zero, show chacha20_xor keyBs ctr nonceBs [] = [] from rfl,
        List.nil_append]; dsimp only [Rkn]; exact sep_ac hm
public theorem poly1305Mac_wp : ∀ args m Q X, poly1305MacEnvSpec args m Q X →
      Func.spec chaChaPolyEnv poly1305MacBody args m Q X := by
  rintro ⟨pout, pkey, klen, pmsg, mlen, ⟨⟩⟩ m Q X
    ⟨ws0, keyBs, msgBs, R, hws0L, hkeyLt, hmsgLt, hklenEq, hmlenEq, hm, hQ⟩
  dsimp only [Func.spec, Func.wp, poly1305MacBody]; t_wp_unfold
  refine ⟨fun hk32 => ?_, fun hkNot32 => ?_⟩
  · have hkey32 : keyBs.length = 32 := by
      have hk := congrArg BitVec.toNat hk32
      rw [hklenEq, show (32 : B64).toNat = 32 from rfl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hkeyLt]
        at hk; exact hk
    let tag0 := ws0.take 16; let st0 := (ws0.drop 16).take 24; let blk0 := (ws0.drop 16).drop 24
    have htag0L : tag0.length = 16 := List.length_take_of_le (by omega)
    have hblk0L : blk0.length = 16 := (by simp [blk0, hws0L])
    have hwsSplit : EA(ws0, pout) = (EA(tag0, pout) ⋆ EA(st0, pout + 16) ⋆
        EA(blk0, pout + 40)) := by
      rw [eq_At_split3 16 24 (by omega) (by rw [hws0L]; decide), show b64 16 = 16 from rfl,
        show b64 (16 + 24) = 40 from rfl]
    step_call; refine ⟨st0, EA(tag0, pout) ⋆ EA(blk0, pout + 40) ⋆ EA(keyBs, pkey) ⋆
        EA(msgBs, pmsg) ⋆ R, by simp [st0, hws0L], by simp [st0, hws0L],
      by rw [hwsSplit] at hm; exact sep_ac hm, fun m1 hm1 => ?_⟩
    rw [show List.replicate st0.length (0 : UInt8) = List.replicate 24 0 by simp [st0, hws0L],
      eq_replicate24_array64_0] at hm1
    obtain ⟨hnblkShift, hremShift, hshlShift, hremEqBv⟩ := feedPadded_shifts hmsgLt
    let nblk := msgBs.length / 16; let msgPre := msgBs.take (16 * nblk)
    let msgTail := msgBs.drop (16 * nblk); let pt := pmsg + b64 (16 * nblk)
    have hnblkToNat : (mlen >>> (4 : Nat)).toNat = nblk := hmlenEq ▸ hnblkShift
    have hpreL : msgPre.length = 16 * (mlen >>> (4 : Nat)).toNat :=
      hnblkToNat ▸ List.length_take_of_le (Nat.mul_div_le msgBs.length 16)
    have htailL : msgTail.length = msgBs.length % 16 := by simp [msgTail]; omega
    have hmsgSplit : EA(msgBs, pmsg) = (EA(msgPre, pmsg) ⋆ EA(msgTail, pt)) :=
        eq_At_split2 (16 * nblk) (Nat.mul_div_le msgBs.length 16) (Nat.le_of_lt hmsgLt)
    step_call; refine ⟨0#64, 0#64, 0#64, msgPre, keyBs, EA(msgTail, pt) ⋆
        EA(tag0, pout) ⋆ EA(blk0, pout + 40) ⋆ R, by decide, by rw [hkey32]; decide,
      by omega, hpreL, by rw [hpreL, hnblkToNat]; omega, by rw [hmsgSplit] at hm1; exact sep_ac hm1,
      fun h0 h1 h2 m2 hh2 hacc hm2 => ?_⟩
    rw [show poly1305AccVal 0#64 0#64 0#64 = 0 by simp [poly1305AccVal]] at hacc
    have hremNat : (mlen &&& (15 : B64)).toNat = msgBs.length % 16 := hmlenEq ▸ hremShift
    have hshlEq := hmlenEq ▸ hshlShift; have hremEq := hmlenEq ▸ hremEqBv
    t_wp_unfold; refine ⟨fun hremNe => ?_, fun hremEq' => ?_⟩
    · have htailPos : 1 ≤ msgTail.length := by
        have hnz : (mlen &&& (15 : B64)).toNat ≠ 0 :=
          fun h0 => hremNe (BitVec.eq_of_toNat_eq (by simpa using h0))
        omega
      have htailLt : msgTail.length < 16 := htailL ▸ Nat.mod_lt _ (by decide)
      obtain ⟨b0, b1, hblkEq⟩ := eq_At_to_array64_2 hblk0L; rw [hblkEq] at hm2; step_call
      refine ⟨msgTail, b0, b1, array64 (pout + 16) [h0, h1, h2] ⋆ EA(msgPre, pmsg) ⋆
          EA(tag0, pout) ⋆ EA(keyBs, pkey) ⋆ R, htailPos, htailLt, by simp only [hremEq, htailL],
        by decide,
        (by rw [hshlEq]; refine sep_ac_mp ?_ hm2; simp only [sep_assoc]
            rw [sep_lc (array64 (pout + 40) [b0, b1]) (array64 (pout + 16) [h0, h1, h2])]
            ac_rfl),
        fun lm0 lm1 m3 hlm hm3 => ?_⟩
      rw [hshlEq] at hm3
      have hm3a : (array64 (pout + 40) [lm0, lm1] ⋆ (EA(msgTail, pt) ⋆ array64 (pout + 16)
          [h0, h1, h2] ⋆ EA(msgPre, pmsg) ⋆ EA(tag0, pout) ⋆ EA(keyBs, pkey) ⋆ R)) m3 := by
        refine sep_ac_mp ?_ hm3; simp only [sep_assoc]
        rw [sep_lc (array64 (pout + 40) [lm0, lm1]) (array64 (pout + 16) [h0, h1, h2])]; ac_rfl
      t_wp_unfold
      rw [show loadVal m3 i64 (pout + 40) = some lm0 by
            simpa using loadVal_array64 (i := 0) (by simp) hm3a,
          show loadVal m3 i64 (pout + 40 + 8) = some lm1 by
            simpa [Nat.mul_one] using loadVal_array64 (i := 1) (by simp) hm3a]
      t_wp_unfold; step_call; refine ⟨h0, h1, h2, keyBs, EA(msgTail, pt) ⋆ array64 (pout + 40)
          [lm0, lm1] ⋆ EA(msgPre, pmsg) ⋆ EA(tag0, pout) ⋆ R, hh2,
        by decide, by rw [hkey32]; decide, by rw [hkey32]; decide, sep_ac hm3a,
        fun fh0 fh1 fh2 m4 hfh2 hfacc hm4 => ?_⟩
      obtain ⟨blk1, hblk1L, hblk1Eq⟩ := array64_2_eq_At_16 (p := pout + 40) (a := lm0) (b := lm1)
      have hblks : poly1305AccVal fh0 fh1 fh2 =
          poly1305Blocks (poly1305Clamp (leBytesToNat (keyBs.take 16))) 0 msgBs := by
        rw [← List.take_append_drop (16 * nblk) msgBs, poly1305Blocks_append _ msgPre msgTail 0
            (by simp [hpreL, hnblkToNat]), ← hacc, poly1305Blocks_chunk _ _ msgTail
            (by intro h; simp [h] at htailPos), List.take_of_length_le (Nat.le_of_lt htailLt),
          List.drop_eq_nil_of_le (Nat.le_of_lt htailLt), poly1305Blocks_nil, poly1305BlockVal,
          hfacc, hlm]; simp [Nat.add_comm, Nat.mul_comm]
      rw [← hblk1Eq] at hm4; exact poly1305_finish_post htag0L hblk1L hkey32 hfh2
        (poly1305_merge_msg (sep_ac hm4) hmsgSplit) hblks hQ
    · have hmtNil : msgTail = [] := List.eq_nil_of_length_eq_zero (by
        have h0 : (mlen &&& (15 : B64)).toNat = 0 := by
          rw [show mlen &&& 15 = 0 by simpa using hremEq']; rfl
        rw [hremNat] at h0; omega)
      have hmsgFull : msgPre = msgBs := by
        have h := List.take_append_drop (16 * nblk) msgBs; change msgPre ++ msgTail = msgBs at h
        rwa [hmtNil, List.append_nil] at h
      exact poly1305_finish_post htag0L hblk0L hkey32 hh2 (poly1305_merge_msg hm2 hmsgSplit)
        (hmsgFull ▸ hacc) hQ
  · have hkeyNe : keyBs.length ≠ 32 := fun h32 => hkNot32 (by rw [hklenEq, h32]; rfl)
    exact hQ 0#64 (ws0.take 16) (ws0.drop 16) m (List.length_take_of_le (by omega))
      (by simp [hws0L]) (Or.inl rfl) ⟨fun h => by simp at h, fun h => absurd h hkeyNe⟩
      (fun h => by simp at h) (by simpa [List.take_append_drop] using hm)
public theorem chacha20Xor_wp : ∀ args m Q X, chacha20XorEnvSpec args m Q X →
      Func.spec chaChaPolyEnv chacha20XorBody args m Q X := by
  rintro ⟨pout, pks, pknc, klen, pinp, ilen, ⟨⟩⟩ m Q X
    ⟨out0, ks0, kncBs, inBs, R, hout0L, hks0L, hkncLt, hinLt, hklenEq, hilenEq, hm, hQ⟩
  dsimp only [Func.spec, Func.wp, chacha20XorBody]; t_wp_unfold
  refine ⟨fun hk48 => ?_, fun hkNot48 => ?_⟩
  · have hknc48 : kncBs.length = 48 := by
      have hk := congrArg BitVec.toNat hk48; rw [hklenEq, BitVec.toNat_ofNat, show (48 : B64).toNat
        = 48 from rfl, Nat.mod_eq_of_lt hkncLt] at hk; exact hk
    let keyBs := kncBs.take 32; let nonceBs := (kncBs.drop 32).take 12
    let ctrBs := (kncBs.drop 32).drop 12
    have hkeyL : keyBs.length = 32 := List.length_take_of_le (by omega)
    have hnonceL : nonceBs.length = 12 := (by simp [nonceBs, hknc48])
    have hkncSplit : EA(kncBs, pknc) =
        (EA(keyBs, pknc) ⋆ EA(nonceBs, pknc + 32) ⋆ EA(ctrBs, pknc + 44)) := by
      rw [eq_At_split3 32 12 (by omega) (by rw [hknc48]; decide), show b64 32 = 32 from rfl,
        show b64 (32 + 12) = 44 from rfl]
    have hctrL : ctrBs.length = 4 := by simp [ctrBs, hknc48]
    have hm0 : (array (t := i32) (pknc + 44) [u32FromLE ctrBs] ⋆ (EA(out0, pout) ⋆ EA(ks0, pks) ⋆
        EA(inBs, pinp) ⋆ EA(keyBs, pknc) ⋆ EA(nonceBs, pknc + 32) ⋆ R)) m := by
      rw [hkncSplit, eq_At_to_array32_1 hctrL] at hm; exact sep_ac hm
    have hldCtr : loadVal m i32 (pknc + 44) = some (u32FromLE ctrBs) := by
      simpa using loadVal_array (t := i32) (i := 0) (by decide) (by simp) hm0
    dsimp only [wp]; rw [hldCtr]
    refine ⟨u32FromLE ctrBs, rfl, _, X, ?_, fun _ _ h => h, fun _ _ _ _ h => h⟩
    simp only [vals_cons, vals_nil, Arg.val_var, Arg.val_imm]
    refine ⟨out0, ks0, inBs, keyBs, nonceBs, EA(ctrBs, pknc + 44) ⋆ R, hout0L, hks0L, hkeyL,
      hnonceL, hinLt, hilenEq, by rw [hkncSplit] at hm; exact sep_ac hm, fun ks1 m1 hks1L hm1 => ?_⟩
    dsimp only; refine ⟨_, X, ?_, fun _ _ h => h, fun _ _ _ _ h => h⟩
    refine ⟨ks1, EA(chacha20_xor keyBs (u32FromLE ctrBs) nonceBs inBs, pout) ⋆ EA(inBs, pinp) ⋆
        EA(keyBs, pknc) ⋆ EA(nonceBs, pknc + 32) ⋆ EA(ctrBs, pknc + 44) ⋆ R,
      by rw [hks1L]; decide, by rw [hks1L]; rfl, sep_ac hm1, fun m2 hm2 => ?_⟩; rw [hks1L] at hm2
    refine hQ 1#64 (chacha20_xor keyBs (u32FromLE ctrBs) nonceBs inBs) (List.replicate 64 0) m2
      (chacha20_xor_length _ _ _ _) (by simp) (Or.inr rfl) ⟨fun _ => hknc48, fun _ => rfl⟩
      (fun _ => ⟨by dsimp only [keyBs, nonceBs, ctrBs]; rw [List.drop_drop], rfl⟩)
      (by rw [hkncSplit]; exact sep_ac hm2)
  · have hne48 : kncBs.length ≠ 48 := fun h48 => hkNot48 (by rw [hklenEq, h48]; rfl)
    exact hQ 0#64 out0 ks0 m hout0L hks0L (Or.inl rfl)
      ⟨fun h => by simp at h, fun h => absurd h hne48⟩ (fun h => by simp at h) hm
public theorem aeadSeal_wp : ∀ args m Q X, aeadSealEnvSpec args m Q X →
      Func.spec chaChaPolyEnv aeadSealBody args m Q X := by
  rintro ⟨pout, pkn, paad, alen, ppt, plen, ⟨⟩⟩ m Q X hspec
  dsimp only [Func.spec, Func.wp, aeadSealBody]; t_wp_unfold
  refine ⟨fun htooLong => ?_, fun hfit => ?_⟩
  · rcases hspec with ⟨_, hq⟩ | ⟨ws0, knBs, aadBs, ptBs, R, _, _, _, hptLe, _, _, hplen, _⟩
    · exact hq
    · have hlt : 274877906880 < plen.toNat := BitVec.ult_iff_toNat_lt.mp htooLong
      rw [hplen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt
        (by unfold aeadMaxPtLen at hptLe; omega)] at hlt; unfold aeadMaxPtLen at hptLe; omega
  · rcases hspec with ⟨htoo, _⟩ |
        ⟨ws0, knBs, aadBs, ptBs, R, hws0L, hknL, haadLt, hptLe, hwsLe, halEq, hplEq, hm, hQ⟩
    · have hult : BitVec.ult (274877906880 : B64) plen = true := BitVec.ult_iff_toNat_lt.mpr htoo
      rw [hult] at hfit; cases hfit
    let ct0 := ws0.take ptBs.length; let tag0 := (ws0.drop ptBs.length).take 16
    let ws64 := ((ws0.drop ptBs.length).drop 16).take 64
    let tail8 := ((ws0.drop ptBs.length).drop 16).drop 64
    let keyBs := knBs.take 32; let nonceBs := knBs.drop 32
    have hct0L : ct0.length = ptBs.length := List.length_take_of_le (by omega)
    have htag0L : tag0.length = 16 := (by simp [tag0, hws0L])
    have hws64L : ws64.length = 64 := (by simp [ws64, hws0L])
    have htail8L : tail8.length = 8 := (by simp [tail8, hws0L])
    have hkeyL : keyBs.length = 32 := List.length_take_of_le (by omega)
    have hnonceL : nonceBs.length = 12 := (by simp [nonceBs, hknL])
    have hknSplit : EA(knBs, pkn) = (EA(keyBs, pkn) ⋆ EA(nonceBs, pkn + 32)) := by
      rw [eq_At_split2 32 (by omega) (by rw [hknL]; decide)]; rfl
    have hwsSplit : EA(ws0, pout) = (EA(ct0, pout) ⋆ EA(tag0, pout + plen) ⋆
        EA(ws64, pout + plen + 16) ⋆ EA(tail8, pout + plen + 80)) := by
      rw [eq_At_split2 ptBs.length (by omega) (by rw [hws0L]; exact hwsLe), ← hplEq, eq_At_split3
          (p := pout + plen) (bs := ws0.drop ptBs.length) 16 64 (by rw [List.length_drop]; omega)
          (by rw [List.length_drop, hws0L]; omega), show b64 16 = 16 from rfl,
        show b64 (16 + 64) = 80 from rfl]
      dsimp only [ct0, tag0, ws64, tail8]; simp only [sep_assoc]
    have hptLt64 : ptBs.length < 2 ^ 64 := by unfold aeadMaxPtLen at hptLe; omega
    step_call; refine ⟨ct0, ws64, ptBs, keyBs, nonceBs, EA(tag0, pout + plen) ⋆
        EA(tail8, pout + plen + 80) ⋆ EA(aadBs, paad) ⋆ R, hct0L, hws64L, hkeyL, hnonceL, hptLt64,
      hplEq, by rw [hwsSplit, hknSplit] at hm; exact sep_ac hm, fun ws1 m1 hws1L hm1 => ?_⟩
    let ct := chacha20_xor keyBs 1#32 nonceBs ptBs
    have hctL : ct.length = ptBs.length := chacha20_xor_length _ _ _ _
    refine aead_otk_mac_wp (tagPtr := pout + plen) (wsPtr := pout + plen + 16) (keyPtr := pkn)
      (noncePtr := pkn + 32) (aadPtr := paad) (alen := alen) (ctPtr := pout) (clen := plen)
      (R := EA(ptBs, ppt) ⋆ R) htag0L hws1L htail8L hkeyL hnonceL haadLt
      (by rw [hctL]; exact hptLt64) halEq (by rw [hplEq, hctL])
      (by rw [← show (pout + plen + 80 : B64) = pout + plen + 16 + 64 by
            simp only [BitVec.add_assoc]; rfl]
          dsimp only [ct] at hm1 ⊢; exact sep_ac hm1) fun scr40' m3 hscr40'L hm3 => ?_
    let otk := aeadPoly1305Key keyBs nonceBs; let tag := poly1305_mac otk (aeadMacData aadBs ct)
    let ws72 := otk ++ scr40'
    have hotkL : otk.length = 32 := by simp [otk, aeadPoly1305Key, chacha20BlockBytes_length]
    have htagL : tag.length = 16 := poly1305_mac_length _ _
    have hws72L : ws72.length = 72 := by simp [ws72, otk, hotkL, hscr40'L]
    step_call; refine ⟨ws72, EA(ct, pout) ⋆ EA(tag, pout + plen) ⋆ EA(aadBs, paad) ⋆
        EA(keyBs, pkn) ⋆ EA(nonceBs, pkn + 32) ⋆ EA(ptBs, ppt) ⋆ R, by rw [hws72L]; omega,
      by rw [hws72L]; rfl, ?_, fun m4 hm4 => ?_⟩
    · rw [eq_app_At (pout + plen + 16 + 32) (a := otk) (b := scr40')
        (by rw [hotkL, hscr40'L]; decide) (by rw [hotkL]; rfl)]
      dsimp only [otk, tag] at hm3 ⊢; exact sep_ac hm3
    · rw [hws72L] at hm4; t_wp_unfold; refine hQ m4 ?_
      rw [show aeadSealCombined keyBs nonceBs aadBs ptBs = ct ++ tag by
            unfold aeadSealCombined; simp [ct, tag, otk],
        eq_app3_At (pout + plen) (pout + plen + 16) (a := ct) (b := tag) (c := List.replicate 72 0)
          (by rw [hctL, htagL, List.length_replicate]; exact hwsLe) (by rw [hctL, hplEq])
          (by rw [htagL]; rfl), hknSplit]; simp only [sep_assoc] at hm4 ⊢; exact sep_ac hm4
public theorem aeadOpen_wp : ∀ args m Q X, aeadOpenEnvSpec args m Q X →
      Func.spec chaChaPolyEnv aeadOpenBody args m Q X := by
  rintro ⟨pout, pkn, paad, alen, pct, ctlen, ⟨⟩⟩ m Q X hspec; dsimp only [Func.spec, Func.wp,
    aeadOpenBody]; t_wp_unfold; refine ⟨fun hlt16 => ?_, fun hge16 => ?_⟩
  · rcases hspec with ⟨_, hq⟩ | ⟨_, _, _, ctTagBs, ctLen, _, hctL, _, _, _, _, _, _, hctlEq, _⟩
    · exact hq
    · have h16 := BitVec.ult_iff_toNat_lt.mp hlt16; rw [hctlEq, hctL, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : ctLen + 16 < 2 ^ 64), show BitVec.toNat (16 : B64) = 16
        from rfl] at h16; omega
  · have hgeNat : 16 ≤ ctlen.toNat :=
      Nat.not_lt.mp fun hlt => by rw [BitVec.ult_iff_toNat_lt.mpr hlt] at hge16; cases hge16
    rcases hspec with ⟨h1 | h2, hq⟩ | ⟨ws0, knBs, aadBs, ctTagBs, ctLen, R, hctTagL, hws0L, hknL,
        haadLt, hctLe, hwsLe, halEq, hctlEq, hm, hQ⟩
    · exact absurd h1 (by omega)
    · refine ⟨fun _ => hq, fun hnot => ?_⟩
      have hsub : (ctlen - 16).toNat = ctlen.toNat - 16 := by
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simpa using hgeNat))]; rfl
      rw [show BitVec.ult 274877906880 (ctlen - 16) = true from by rw [BitVec.ult_iff_toNat_lt,
        hsub, show (274877906880 : B64).toNat = aeadMaxPtLen from rfl]; omega] at hnot; cases hnot
    have hsub16 : ctlen - 16 = b64 ctLen := BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simpa using hgeNat)), hctlEq, hctTagL,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : ctLen + 16 < 2 ^ 64), BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : ctLen < 2 ^ 64)]; simp)
    have hctLt64 : ctLen < 2 ^ 64 := (by omega); refine ⟨fun htooLong => ?_, fun _ => ?_⟩
    · rw [hsub16, BitVec.ult_iff_toNat_lt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hctLt64,
        show (274877906880 : B64).toNat = aeadMaxPtLen from rfl] at htooLong; omega
    let ws72 := pout + (ctlen - 16); let calc_tag := ws72 + 72; let tag_in := pct + (ctlen - 16)
    let keyBs := knBs.take 32; let nonceBs := knBs.drop 32; let ctBs := ctTagBs.take ctLen
    let tagIn := ctTagBs.drop ctLen; let out0 := ws0.take ctLen; let ks0 := (ws0.drop ctLen).take 64
    let tail8 := ((ws0.drop ctLen).drop 64).take 8
    let calcTag0 := ((ws0.drop ctLen).drop 64).drop 8
    have hkeyL : keyBs.length = 32 := List.length_take_of_le (by omega)
    have hnonceL : nonceBs.length = 12 := (by simp [nonceBs, hknL])
    have hctBsL : ctBs.length = ctLen := List.length_take_of_le (by omega)
    have htagInL : tagIn.length = 16 := (by simp [tagIn, hctTagL])
    have hout0L : out0.length = ctLen := List.length_take_of_le (by omega)
    have hks0L : ks0.length = 64 := (by simp [ks0, hws0L])
    have htail8L : tail8.length = 8 := (by simp [tail8, hws0L])
    have hcalc0L : calcTag0.length = 16 := (by simp [calcTag0, hws0L])
    have hknSplit : EA(knBs, pkn) = (EA(keyBs, pkn) ⋆ EA(nonceBs, pkn + 32)) := by
      rw [eq_At_split2 32 (by omega) (by rw [hknL]; decide)]; rfl
    have hctSplit : EA(ctTagBs, pct) = (EA(ctBs, pct) ⋆ EA(tagIn, tag_in)) := by
      rw [eq_At_split2 ctLen (by omega) (by rw [hctTagL]; omega)]
      simp only [BitVec.ofNat_eq_ofNat, ← hsub16]; rfl
    have hwsSplit : EA(ws0, pout) = (EA(out0, pout) ⋆ EA(ks0, ws72) ⋆
        EA(tail8, ws72 + 64) ⋆ EA(calcTag0, calc_tag)) := by
      rw [eq_At_split2 ctLen (by omega) (by rw [hws0L]; exact hwsLe),
        show pout + b64 ctLen = ws72 from by dsimp only [ws72]; rw [hsub16],
        eq_At_split3 (p := ws72) (bs := ws0.drop ctLen) 64 8 (by rw [List.length_drop]; omega)
          (by rw [List.length_drop, hws0L]; omega), show b64 64 = 64 from rfl,
        show b64 (64 + 8) = 72 from rfl]
      dsimp only [calc_tag, out0, ks0, tail8, calcTag0]; simp only [sep_assoc]
    refine aead_otk_mac_wp (tagPtr := calc_tag) (wsPtr := ws72) (keyPtr := pkn)
      (noncePtr := pkn + 32) (aadPtr := paad) (alen := alen) (ctPtr := pct) (clen := ctlen - 16)
      (R := EA(out0, pout) ⋆ EA(tagIn, tag_in) ⋆ R) hcalc0L hks0L htail8L hkeyL hnonceL haadLt
      (by rw [hctBsL]; exact hctLt64) halEq (by rw [hsub16, hctBsL])
      (by rw [hwsSplit, hknSplit, hctSplit] at hm; exact sep_ac hm) fun scr40' m2 hscr40'L hm2 => ?_
    let otk := aeadPoly1305Key keyBs nonceBs
    let expTag := poly1305_mac otk (aeadMacData aadBs ctBs)
    have hotkL : otk.length = 32 := by simp [otk, aeadPoly1305Key, chacha20BlockBytes_length]
    have hexpTagL : expTag.length = 16 := poly1305_mac_length _ _
    let Rf : MPred := EA(tagIn, tag_in) ⋆ EA(aadBs, paad) ⋆ EA(ctBs, pct) ⋆ EA(keyBs, pkn) ⋆
      EA(nonceBs, pkn + 32) ⋆ R
    step_call; refine ⟨tagIn, expTag, EA(out0, pout) ⋆ EA(otk, ws72) ⋆ EA(scr40', ws72 + 32) ⋆
        EA(aadBs, paad) ⋆ EA(ctBs, pct) ⋆ EA(keyBs, pkn) ⋆ EA(nonceBs, pkn + 32) ⋆ R, htagInL,
      hexpTagL, by dsimp only [otk, expTag, ws72, calc_tag, tag_in] at hm2 ⊢; exact sep_ac hm2,
      fun m3 hm3 => ?_⟩
    let ks64_1 := otk ++ scr40'.take 32; let tail8_1 := scr40'.drop 32
    have hks64_1L : ks64_1.length = 64 := by simp [ks64_1, otk, hotkL, hscr40'L]
    have htail8_1L : tail8_1.length = 8 := by simp [tail8_1, hscr40'L]
    have hAtKs64_1 : (EA(otk, ws72) ⋆ EA(scr40', ws72 + 32)) =
        (EA(ks64_1, ws72) ⋆ EA(tail8_1, ws72 + 64)) := by
      rw [eq_app_At (ws72 + 32) (a := otk)
        (by rw [hotkL, List.length_take_of_le (by omega)]; decide)
          (by rw [hotkL]; rfl), eq_At_split2 (p := ws72 + 32) (bs := scr40') 32 (by omega)
          (by rw [hscr40'L]; decide), show b64 32 = 32 from rfl,
        show (ws72 + 32 + 32 : B64) = ws72 + 64 from by rw [BitVec.add_assoc]; rfl]
      simp only [sep_assoc]; rfl
    step_call; refine ⟨out0, ks64_1, ctBs, keyBs, nonceBs, EA(tail8_1, ws72 + 64) ⋆
        EA(expTag, calc_tag) ⋆ EA(tagIn, tag_in) ⋆ EA(aadBs, paad) ⋆ R, hout0L.trans hctBsL.symm,
      hks64_1L, hkeyL, hnonceL, by rw [hctBsL]; exact hctLt64, by rw [hsub16, hctBsL], ?_,
      fun ks64_2 m4 hks64_2L hm4 => ?_⟩
    · have hm3s : ((EA(otk, ws72) ⋆ EA(scr40', ws72 + 32)) ⋆ EA(out0, pout) ⋆
          EA(expTag, calc_tag) ⋆ Rf) m3 := by
        dsimp only [Rf, ws72, calc_tag, tag_in] at hm3 ⊢
        generalize pout + (ctlen - 16) = pws at hm3 ⊢; exact sep_ac hm3
      rw [hAtKs64_1] at hm3s; dsimp only [Rf, ws72, calc_tag, tag_in] at hm3s ⊢
      generalize pout + (ctlen - 16) = pws at hm3s ⊢; exact sep_ac hm3s
    · let decPt := chacha20_xor keyBs 1#32 nonceBs ctBs
      have hdecPtL : decPt.length = ctLen := (chacha20_xor_length _ _ _ _).trans hctBsL
      t_wp_unfold; step_call; refine ⟨decPt, EA(ks64_2, ws72) ⋆ EA(tail8_1, ws72 + 64) ⋆
          EA(expTag, calc_tag) ⋆ Rf, by omega, by rw [hsub16, hdecPtL], ?_, fun m5 hm5 => ?_⟩
      · dsimp only [Rf, ws72, calc_tag, tag_in] at hm4 ⊢
        generalize pout + (ctlen - 16) = pws at hm4 ⊢; exact sep_ac hm4
      · rw [show ((if ctEq16 tagIn expTag = true then 1#64 else 0#64) == 1) = ctEq16 tagIn expTag
          by cases ctEq16 tagIn expTag <;> rfl] at hm5
        let ws88 := ks64_2 ++ tail8_1 ++ expTag
        let ptOut := if ctEq16 tagIn expTag then decPt else List.replicate decPt.length 0
        have hws88L : ws88.length = 88 := by simp [ws88, hks64_2L, htail8_1L, hexpTagL]
        step_call; refine ⟨ws88, EA(ptOut, pout) ⋆ Rf, by rw [hws88L]; omega, by rw [hws88L]; rfl,
          ?_, fun m6 hm6 => ?_⟩
        · rw [eq_app3_At (ws72 + 64) calc_tag (a := ks64_2) (b := tail8_1) (c := expTag)
            (by rw [hks64_2L, htail8_1L, hexpTagL]; decide) (by rw [hks64_2L]; rfl)
            (by rw [htail8_1L]; dsimp only [calc_tag]; rw [BitVec.add_assoc]; rfl)]
          dsimp only [Rf, ws72, calc_tag, tag_in] at hm5 ⊢
          generalize pout + (ctlen - 16) = pws at hm5 ⊢; exact sep_ac hm5
        · rw [hws88L] at hm6; t_wp_unfold
          have hptOutL : ptOut.length = ctLen := by dsimp only [ptOut]; split <;> simp [hdecPtL]
          have hopenEq : aeadOpenCT keyBs nonceBs aadBs ctBs tagIn =
              (ctEq16 tagIn expTag, ptOut) := by
            unfold aeadOpenCT; rw [hctBsL, decide_eq_true hctLe]
            dsimp only [ptOut, decPt, expTag, otk]
            rw [hdecPtL]
            cases ctEq16 tagIn (poly1305_mac (aeadPoly1305Key keyBs nonceBs)
              (aeadMacData aadBs ctBs)) <;> rfl
          rw [hopenEq] at hQ; dsimp only at hQ; refine hQ m6 ?_; rw [eq_app_At ws72 (b :=
            List.replicate 88 0) (by rw [hptOutL, List.length_replicate]; exact hwsLe)
            (by rw [hptOutL]; dsimp only [ws72]; rw [hsub16]), hknSplit, hctSplit]
          dsimp only [Rf] at hm6; exact sep_ac hm6
local macro "cwp" f:term "," fn:ident : tactic => `(tactic| exact fun xs m Q X h => $f _ xs m Q X
  (by unfold $fn at h; simpa [chaChaPolyEnv, envEntry] using h))
local macro "cwp0" f:term "," fn:ident : tactic => `(tactic| exact fun xs m Q X h => $f xs m Q X
  (by unfold $fn at h; simpa [chaChaPolyEnv, envEntry] using h))
public theorem chaChaPolyMod_ok : ModuleOk chaChaPolyEnv chaChaPolyMod := by
  refine Module.moduleOk_of_checkAcyclic chaChaPolyMod_checkAcyclic (fun fn hfn => ?_)
    (fun fn hfn => ?_) <;> simp only [chaChaPolyMod, chaChaPolyFns, List.mem_cons, List.not_mem_nil,
    or_false] at hfn <;> rcases hfn with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
  | exact ctEq16Body_wf | exact memzeroBytesBody_wf | exact ctMaskBytesBody_wf
  | exact poly1305BlocksBody_wf | exact poly1305StepBlockBody_wf | exact poly1305HornerTailBody_wf
  | exact poly1305FinishBody_wf | exact poly1305FeedPaddedBody_wf | exact poly1305AeadMacBody_wf
  | exact chachaQrMemBody_wf | exact chacha20BlockBody_wf | exact chacha20XorCoreBody_wf
  | exact poly1305MacBody_wf | exact chacha20XorBody_wf | exact aeadSealBody_wf
  | exact aeadOpenBody_wf | cwp ctEq16_wp, ctEq16Fn | cwp memzeroBytes_wp, memzeroBytesFn
  | cwp ctMaskBytes_wp, ctMaskBytesFn | cwp poly1305Blocks_wp, poly1305BlocksFn
  | cwp poly1305StepBlock_wp, poly1305StepBlockFn | cwp poly1305HornerTail_wp, poly1305HornerTailFn
  | cwp poly1305Finish_wp, poly1305FinishFn
  | cwp0 poly1305FeedPadded_wp, poly1305FeedPaddedFn | cwp0 poly1305AeadMac_wp, poly1305AeadMacFn
  | cwp chachaQrMem_wp, chachaQrMemFn | cwp0 chacha20Block_wp, chacha20BlockFn
  | cwp0 chacha20XorCore_wp, chacha20XorCoreFn | cwp0 poly1305Mac_wp, poly1305MacFn
  | cwp0 chacha20Xor_wp, chacha20XorFn | cwp0 aeadSeal_wp, aeadSealFn | cwp0 aeadOpen_wp, aeadOpenFn
end LeanQbe.T.Examples.HareCrypto.ChaChaPolyBridge

/-! ## 5. Verified Hare Crypto Primitives & Multi-Primitive Composition Layer -/
namespace LeanQbe.T.Examples.HareCrypto
open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.ProofUtil
open LeanQbe.T.Frontend.Hare (HareTy IntTy BinOp UnOp CastOp HareCmp SliceVal NonNullPtr AbortReason
  DeferWp VarCtx LblCtx FnCtx loadHare storeOkHare storeMemHare loadStruct alignUp nullablePtrOfAddr
  nullablePtrAddr evalIntCast evalShrExact shrWp unwind neverPost abortToXPost FnSpec FnOk HFn)
open LeanQbe.T.Examples.Crypto.Sha256 (H0 State Word compressBytes chunkBlocks padMessage sha256
  sha256Digest u64ToBEBytes wordToBEBytes wordToLEBytes)
open LeanQbe.T.Examples.Crypto.ChaChaPoly (aeadMaxPtLen aeadSealCombined aeadOpenCT poly1305_mac)
open LeanQbe.T.Examples.Crypto.Ed25519 (edDerivePubkeySpec edScalarReduce natToLEBytes leBytesToNat)

/-! ### 5A. Shared Separation Helpers, Slice Structs, Loop Builders & External Specs -/
public abbrev HExpr := Frontend.Hare.Expr
public abbrev HPost := Frontend.Hare.Post
public abbrev HAbortPost := Frontend.Hare.AbortPost
public abbrev hareErrTy : HareTy := .err .u8
public abbrev hareCryptoRes : HareTy := .tagged [.void, hareErrTy]
@[expose] public def errInvalidLen : BitVec 8 := 1#8
@[expose] public def errSmallBuf : BitVec 8 := 2#8
@[expose] public def errAuthFailed : BitVec 8 := 3#8
@[expose] public def errMsgTooLong : BitVec 8 := 4#8
public abbrev np : HareTy := .nullablePtr .u8
/-- External C declarations matching `Sha256`, `ChaChaPoly`, and `Ed25519`. -/
@[expose] public def sha256CompressDecl : ExtDecl := ⟨"sha256_compress", [np, np, np, np], .size⟩
@[expose] public def aeadSealDecl : ExtDecl :=
  ⟨"aead_chacha20_poly1305_seal", [np, np, np, .size, np, .size], .size⟩
@[expose] public def aeadOpenDecl : ExtDecl :=
  ⟨"aead_chacha20_poly1305_open", [np, np, np, .size, np, .size], .size⟩
@[expose] public def poly1305Decl : ExtDecl := ⟨"poly1305_mac", [np, np, .size, np, .size], .size⟩
@[expose] public def edDerivePubkeyDecl : ExtDecl :=
  ⟨"ed25519_derive_pubkey_bytes", [np, .size, .size, .size, np, .size], .size⟩
@[expose] public def edScalarReduceDecl : ExtDecl :=
  ⟨"ed25519_scalar_reduce_bytes", [np, .size, .size, .size, np, .size], .size⟩
@[expose] public def retOk {V L F} : HExpr V L F hareCryptoRes hareCryptoRes :=
  .ret (.cast (.taggedWiden .here) (.const (t := .void) ()))
@[expose] public def retErr {V L F} (c : BitVec 8) : HExpr V L F hareCryptoRes hareCryptoRes :=
  .ret (.cast (.taggedWiden (.there .here)) (.cast (.errWrap .u8) (.const (t := .u8) c)))
public theorem unwind_nil (ds : List DeferWp) (K : Mem 64 → Prop) (m : Mem 64) :
    unwind 0 ds K m = K m := rfl
public theorem unwind_one (d : DeferWp) (K : Mem 64 → Prop) (m : Mem 64) :
    unwind 1 [d] K m = d K m := rfl
@[expose] public def SliceValid (s : SliceVal) (n : Nat) : Prop :=
  n = s.len.toNat ∧ s.len.toNat ≤ s.cap.toNat ∧ n < 2 ^ 64 ∧ (n ≠ 0 → s.data.isSome)
@[expose] public def SliceNoWrap (s : SliceVal) (n : Nat) : Prop :=
  ∀ p, s.data = some p → p.addr.toNat + n < 2 ^ 64
private theorem bv64_ofNat_toNat {k : Nat} (h : k < 2 ^ 64) : (BitVec.ofNat 64 k).toNat = k := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
private theorem bv64_add_ofNat_toNat (a : BitVec 64) {k : Nat} (h : a.toNat + k < 2 ^ 64) :
    (a + BitVec.ofNat 64 k).toNat = a.toNat + k := by
  rw [BitVec.toNat_add, bv64_ofNat_toNat (by omega), Nat.mod_eq_of_lt h]
private theorem bytesOf_i8_singleton (v : BitVec 8) :
    Int.toBytes i8.bytes ((toBits i8 v).setWidth (8 * i8.bytes)).toInt = [⟨v⟩] := by
  change [(v.toInt.take 8).toNat.toUInt8] = [⟨v⟩]
  congr 1; apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq
  have htake : (v.toInt.take 8).toNat = v.toNat := by
    have hlt := v.isLt; rw [Int.take, BitVec.toInt_eq_msb_cond]; cases hm : v.msb
    · change (↑v.toNat % (256 : Int)).toNat = v.toNat; omega
    · change ((↑v.toNat - (256 : Int)) % 256).toNat = v.toNat; omega
  rw [UInt8.toNat_toBitVec, htake]; simp
private theorem bytesOf_i8_map (bs : List UInt8) :
    bytesOf (t := i8) (bs.map UInt8.toBitVec) = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
      show Int.toBytes i8.bytes ((toBits i8 b.toBitVec).setWidth (8 * i8.bytes)).toInt ++
          bytesOf (t := i8) (bs.map UInt8.toBitVec) = b :: bs
      rw [bytesOf_i8_singleton, ih, List.cons_append, List.nil_append]
public theorem array_i8_eq_At (a : BitVec 64) (bs : List UInt8) (h : bs.length ≤ 2 ^ 64) :
    array (t := i8) a (bs.map UInt8.toBitVec) = Eq (bs.At a) := by
  have hfit : i8.bytes * (bs.map UInt8.toBitVec).length ≤ 2 ^ 64 := by
    have : i8.bytes = 1 := rfl; simpa [this] using h
  funext m; apply propext; constructor
  · intro hm; have heq := array_eq_bytesOf (t := i8) a (bs.map UInt8.toBitVec) hfit hm
    rw [bytesOf_i8_map] at heq; exact heq.symm
  · intro hm; have hm' : m = bs.At a := hm.symm; subst hm'
    have har := array_bytes (t := i8) a (bs.map UInt8.toBitVec) hfit; rwa [bytesOf_i8_map] at har
public theorem loadHare_At_u8 {a : BitVec 64} {bs : List UInt8} {i : Nat} {R : Mem 64 → Prop}
    {m : Mem 64} (hfit : bs.length ≤ 2 ^ 64) (hi : i < bs.length) (hm : (Eq (bs.At a) ⋆ R) m) :
    loadHare m .u8 (a + BitVec.ofNat 64 i) = some bs[i].toBitVec := by
  rw [← array_i8_eq_At a bs hfit] at hm
  have hi8 : i8.bytes = 1 := rfl; have hty : IntTy.u8.toQbeTy = i8 := rfl
  have h := loadVal_array (t := i8) (i := i) (by decide) (by simpa using hi) hm
  simpa [loadHare, hty, hi8] using h
public theorem storeHare_At_u8 {a : BitVec 64} {bs : List UInt8} {i : Nat} (b : UInt8)
    {R : Mem 64 → Prop} {m : Mem 64} (hfit : bs.length ≤ 2 ^ 64) (hi : i < bs.length)
    (hm : (Eq (bs.At a) ⋆ R) m) : storeOkHare m .u8 (a + BitVec.ofNat 64 i) b.toBitVec ∧
      (Eq ((bs.set i b).At a) ⋆ R) (storeMemHare m .u8 (a + BitVec.ofNat 64 i) b.toBitVec) := by
  rw [← array_i8_eq_At a bs hfit] at hm
  have hi8 : i8.bytes = 1 := rfl; have hty : IntTy.u8.toQbeTy = i8 := rfl
  obtain ⟨hok, hm'⟩ := store_array (t := i8) b.toBitVec (by decide) (by simpa using hi) hm
  refine ⟨by simpa [storeOkHare, hty, hi8] using hok, ?_⟩
  rw [← List.map_set, array_i8_eq_At a (bs.set i b) (by simpa using hfit)] at hm'
  simpa [storeMemHare, hty, hi8] using hm'
public theorem nullablePtrOfAddr_addr (p : Option NonNullPtr) :
    nullablePtrOfAddr (nullablePtrAddr p) = p := by
  cases p with
  | none => rfl | some q => simp only [nullablePtrAddr, nullablePtrOfAddr, q.ne_zero, ↓reduceDIte]
public theorem slice_dataAddr_of_pos {s : SliceVal} {n : Nat} (hv : SliceValid s n) (hp : 0 < n) :
    ∃ p, s.data = some p ∧ s.dataAddr = p.addr := by
  have hs := hv.2.2.2 (by omega); cases hd : s.data with
  | none => simp [hd] at hs
  | some p => exact ⟨p, rfl, by simp [SliceVal.dataAddr, hd, nullablePtrAddr]⟩
public theorem eq_At_append_take_drop (a : BitVec 64) (bs : List UInt8) (k : Nat)
    (hk : k ≤ bs.length) (hfit : bs.length ≤ 2 ^ 64) : Eq (bs.At a) =
      (Eq ((bs.take k).At a) ⋆ Eq ((bs.drop k).At (a + BitVec.ofNat 64 k))) := by
  conv => lhs; rw [← List.take_append_drop k bs]
  rw [eq_append_At a (bs.take k) (bs.drop k)
    (by rw [← List.length_append, List.take_append_drop]; exact hfit), List.length_take_of_le hk]
public theorem subslice_valid {s : SliceVal} {n lo hi : Nat} (hv : SliceValid s n)
    (hnw : SliceNoWrap s n) (hlo : lo ≤ hi) (hhi : hi ≤ n) : let sub : SliceVal :=
      match s.data with
      | none => { data := none, len := 0#64, cap := s.cap }
      | some p =>
          { data := nullablePtrOfAddr (p.addr + BitVec.ofNat 64 lo)
            len := BitVec.ofNat 64 hi - BitVec.ofNat 64 lo
            cap := s.cap - BitVec.ofNat 64 lo }
    SliceValid sub (hi - lo) ∧ SliceNoWrap sub (hi - lo) ∧
      ((0 < hi - lo) → sub.dataAddr = s.dataAddr + BitVec.ofNat 64 lo) := by
  rcases hv with ⟨hln, hcap, hn64, hnn⟩
  have hlo64 : lo < 2 ^ 64 := (by omega); have hhi64 : hi < 2 ^ 64 := (by omega)
  have hlenEq : (BitVec.ofNat 64 hi - BitVec.ofNat 64 lo).toNat = hi - lo := by
    have hle : BitVec.ofNat 64 lo ≤ BitVec.ofNat 64 hi := by
      rw [BitVec.le_def, bv64_ofNat_toNat hlo64, bv64_ofNat_toNat hhi64]; exact hlo
    rw [BitVec.toNat_sub_of_le hle, bv64_ofNat_toNat hhi64, bv64_ofNat_toNat hlo64]
  have hcapLe : hi - lo ≤ (s.cap - BitVec.ofNat 64 lo).toNat := by
    have hleC : BitVec.ofNat 64 lo ≤ s.cap := (by rw [BitVec.le_def, bv64_ofNat_toNat hlo64]; omega)
    rw [BitVec.toNat_sub_of_le hleC, bv64_ofNat_toNat hlo64]; omega
  cases hd : s.data with
  | none =>
      have hn0 : n = 0 := Classical.byContradiction fun h => by have := hnn h; simp [hd] at this
      have hhi0 : hi = 0 := (by omega); have hlo0 : lo = 0 := (by omega); subst hhi0 hlo0
      exact ⟨⟨by simp, by simp, by omega, fun h => absurd rfl h⟩, fun _ h => by simp at h, by omega⟩
  | some p =>
      have hnwP := hnw p hd; have hsum : p.addr.toNat + lo < 2 ^ 64 := by omega
      have hne : p.addr + BitVec.ofNat 64 lo ≠ 0#64 := fun hz => by
        have := congrArg BitVec.toNat hz
        have hp1 : 0 < p.addr.toNat :=
          Nat.pos_of_ne_zero fun h0 => p.ne_zero (BitVec.eq_of_toNat_eq h0)
        rw [bv64_add_ofNat_toNat p.addr hsum, show (0#64 : BitVec 64).toNat = 0 from rfl] at this
        omega
      refine ⟨⟨hlenEq.symm, by rwa [hlenEq], by omega, fun _ => by simp [nullablePtrOfAddr, hne]⟩,
        fun q hq => ?_, fun _ => by simp [hd, nullablePtrOfAddr, hne, SliceVal.dataAddr,
          nullablePtrAddr]⟩
      simp only [nullablePtrOfAddr, hne, ↓reduceDIte, Option.some.injEq] at hq
      subst hq; rw [bv64_add_ofNat_toNat p.addr hsum]; omega
@[expose] public def sliceCell (a : BitVec 64) (s : SliceVal) : Mem 64 → Prop :=
  cell64 a s.dataAddr ⋆ cell64 (a + 8#64) s.len ⋆ cell64 (a + 16#64) s.cap
public theorem loadHare_sliceCell {a : BitVec 64} {s : SliceVal} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (sliceCell a s ⋆ R) m) : loadHare m (.slice .u8) a = some s := by
  have hd : loadVal m i64 a = some s.dataAddr :=
    loadVal_cell64 (R := cell64 (a + 8#64) s.len ⋆ cell64 (a + 16#64) s.cap ⋆ R)
      (by dsimp [sliceCell] at hm; sep_ac hm)
  have hl : loadVal m i64 (a + 8#64) = some s.len :=
    loadVal_cell64 (R := cell64 a s.dataAddr ⋆ cell64 (a + 16#64) s.cap ⋆ R)
      (by dsimp [sliceCell] at hm; sep_ac hm)
  have hc : loadVal m i64 (a + 16#64) = some s.cap :=
    loadVal_cell64 (R := cell64 a s.dataAddr ⋆ cell64 (a + 8#64) s.len ⋆ R)
      (by dsimp [sliceCell] at hm; sep_ac hm)
  simp only [loadHare, hd, hl, hc, Option.bind_some, Option.map_some]
  rw [SliceVal.dataAddr, nullablePtrOfAddr_addr]
@[expose] public def sliceFieldsNames : List String → Frontend.Hare.StructFields
  | [] => [] | nm :: rest => (nm, .slice .u8) :: sliceFieldsNames rest
public abbrev slicesReqTy (name : String) (names : List String) : HareTy :=
  .struct name false (sliceFieldsNames names)
@[expose] public def sliceStructAt (a : BitVec 64) : (names : List String)
    → Frontend.Hare.ValStruct (sliceFieldsNames names) → Mem 64 → Prop
  | [], _, m => emp m
  | _ :: rest, (s, vs), m => (sliceCell a s ⋆ sliceStructAt (a + 24#64) rest vs) m
private theorem loadStruct_slices_aux (m : Mem 64) (names : List String) (base : BitVec 64)
    (k : Nat) (vs : Frontend.Hare.ValStruct (sliceFieldsNames names)) {R : Mem 64 → Prop}
    (hm : (sliceStructAt (base + BitVec.ofNat 64 (24 * k)) names vs ⋆ R) m) :
    loadStruct m false base (24 * k) (sliceFieldsNames names) = some vs := by
  induction names generalizing k R with
  | nil => cases vs; rfl
  | cons nm rest ih =>
      rcases vs with ⟨s, vs'⟩
      have halign : alignUp (24 * k) (HareTy.slice .u8).align = 24 * k := by
        change alignUp (24 * k) 8 = 24 * k; simp [alignUp]; omega
      have hmC : (sliceCell (base + BitVec.ofNat 64 (24 * k)) s ⋆
          (sliceStructAt (base + BitVec.ofNat 64 (24 * k) + 24#64) rest vs' ⋆ R)) m := by
        dsimp [sliceStructAt] at hm; sep_ac hm
      have hadd : base + BitVec.ofNat 64 (24 * k) + 24#64 =
          base + BitVec.ofNat 64 (24 * (k + 1)) := by
        rw [BitVec.add_assoc]; congr 1
        change BitVec.ofNat 64 (24 * k) + BitVec.ofNat 64 24 = BitVec.ofNat 64 (24 * (k + 1))
        rw [← BitVec.ofNat_add, show 24 * k + 24 = 24 * (k + 1) by omega]
      have hrec := ih (k + 1) vs' (R := sliceCell (base + BitVec.ofNat 64 (24 * k)) s ⋆ R)
        (by rw [← hadd]; sep_ac hmC)
      have hsz : (HareTy.slice .u8).byteSize = 24 := rfl
      simp only [loadStruct, sliceFieldsNames, halign, Bool.false_eq_true, ↓reduceIte,
        loadHare_sliceCell hmC, Option.bind_some, hsz, show 24 * k + 24 = 24 * (k + 1) by omega,
        hrec, Option.map_some]
public theorem loadHare_slicesReq {m : Mem 64} {name : String} {names : List String}
    {base : BitVec 64} {vs : HVal (slicesReqTy name names)} {R : Mem 64 → Prop}
    (hm : (sliceStructAt base names vs ⋆ R) m) :
    loadHare m (slicesReqTy name names) base = some vs :=
  loadStruct_slices_aux m names base 0 vs (by simpa using hm)
/-- Generic counted loop `for iv := 0 .. bound` with CPS WP induction rule. -/
@[expose] public def hareForLoop {V L F ret} (bound : V .size)
    (step : V .size → HExpr V L F ret .void) : HExpr V L F ret .void :=
  Frontend.Hare.Expr.loop (Frontend.Hare.Expr.const (t := .size) 0#64) fun c k iv =>
    Frontend.Hare.Expr.if_ (.binop (.intCmp .lt .size) (.var iv) (.var bound))
      (.let_ (step iv) fun _ =>
        .jump c (.binop (.add .size) (.var iv) (.const (t := .size) 1#64)))
      (.jump k (.const (t := .void) ()))
public theorem hareForLoop_noRet {V L F ret} (bound : V .size)
    (step : V .size → HExpr V L F ret .void) (hStep : ∀ iv, (step iv).NoRet) :
    (hareForLoop bound step).NoRet :=
  .loop (.const _) fun _ _ iv =>
    .if_ (.binop _ (.var _) (.var _)) (.let_ (hStep iv) fun _ => .jump _ (.binop _ (.var _)
      (.const _))) (.jump _ (.const (t := .void) ()))
public theorem hareForLoop_wf {V₁ V₂ L₁ L₂ F₁ F₂} {ret : HareTy} {Gv : VarCtx V₁ V₂}
    {Gl : LblCtx L₁ L₂} {Gf : FnCtx F₁ F₂} {b₁ : V₁ .size} {b₂ : V₂ .size}
    (hb : ⟨.size, (b₁, b₂)⟩ ∈ Gv) (s₁ : V₁ .size → HExpr V₁ L₁ F₁ ret .void)
    (s₂ : V₂ .size → HExpr V₂ L₂ F₂ ret .void)
    (hs : ∀ (c₁ : L₁ .size) (c₂ : L₂ .size) (k₁ : L₁ .void) (k₂ : L₂ .void) (i₁ : V₁ .size)
      (i₂ : V₂ .size), Frontend.Hare.Expr.Wf (⟨.size, (i₁, i₂)⟩ :: Gv)
        (⟨.size, (c₁, c₂)⟩ :: ⟨.void, (k₁, k₂)⟩ :: Gl) Gf (s₁ i₁) (s₂ i₂)) :
    Frontend.Hare.Expr.Wf Gv Gl Gf (hareForLoop b₁ s₁) (hareForLoop b₂ s₂) :=
  .loop (.const _) fun c₁ c₂ k₁ k₂ i₁ i₂ =>
    .if_ (.binop _ (.var List.mem_cons_self) (.var (List.mem_cons_of_mem _ hb)))
      (.let_ (hs c₁ c₂ k₁ k₂ i₁ i₂) fun _ _ => .jump List.mem_cons_self
        (.binop _ (.var (List.mem_cons_of_mem _ List.mem_cons_self)) (.const _)))
      (.jump (List.mem_cons_of_mem _ List.mem_cons_self) (.const (t := .void) ()))
private theorem hareTy_u8_stride : HareTy.u8.stride = 1 := by decide
public theorem hareForLoop_wp {ret} {bound : BitVec 64}
    {step : HVal .size → HExpr HVal Frontend.Hare.Label FnSpec ret .void}
    {Inv : Nat → Mem 64 → Prop} {ds : List DeferWp} {Q : HPost .void} {PR : HPost ret}
    {A : HAbortPost} {m : Mem 64} (hInit : Inv 0 m)
    (hBody : ∀ (k : Nat), k < bound.toNat → ∀ (m' : Mem 64) (P : HPost .void),
      Inv k m' → (∀ m'', Inv (k + 1) m'' → P () m'') → (step (BitVec.ofNat 64 k)).Wp ds P PR A m')
    (hQ : ∀ m', Inv bound.toNat m' → Q () m') :
    (hareForLoop bound step).Wp ds Q PR A m := by
  unfold hareForLoop; simp only [Frontend.Hare.Expr.Wp]
  intro LInv hStep; have hInd : ∀ rem k (m' : Mem 64), k + rem = bound.toNat → Inv k m' →
      LInv (BitVec.ofNat 64 k) m' := by
    intro rem; induction rem with
    | zero =>
        intro k m' hk hm'; apply hStep (BitVec.ofNat 64 k) m'
        have hkEq : k = bound.toNat := (by omega); have hkLt : k < 2 ^ 64 := hkEq ▸ bound.isLt
        have hlt : (BitVec.ofNat 64 k).ult bound = false := by
          rw [Bool.eq_false_iff, ne_eq, BitVec.ult_iff_toNat_lt, bv64_ofNat_toNat hkLt]; omega
        simp only [BinOp.wp, HareCmp.evalBits, Bool.false_eq_true, hlt]
        refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
        rw [Nat.sub_self, unwind_nil]; exact hQ m' (hkEq ▸ hm')
    | succ rem ih =>
        intro k m' hk hm'; apply hStep (BitVec.ofNat 64 k) m'
        have hkLtNat : k < bound.toNat := by omega
        have hkLt : k < 2 ^ 64 := Nat.lt_trans hkLtNat bound.isLt
        have hlt : (BitVec.ofNat 64 k).ult bound = true := by
          rw [BitVec.ult_iff_toNat_lt, bv64_ofNat_toNat hkLt]; exact hkLtNat
        simp only [BinOp.wp, HareCmp.evalBits, hlt]
        refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
        refine hBody k hkLtNat m' _ hm' fun m'' hm'' => ?_; rw [Nat.sub_self, unwind_nil]
        rw [show BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) from by
          apply BitVec.eq_of_toNat_eq; have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
          rw [BitVec.toNat_add, bv64_ofNat_toNat hkLt, h1, bv64_ofNat_toNat (by omega),
            Nat.mod_eq_of_lt (by omega : k + 1 < 2 ^ 64)]]; exact ih (k + 1) m'' (by omega) hm''
  exact hInd bound.toNat 0 m (by simp) hInit
private theorem rep_snoc {α : Type} (a : α) :
    ∀ n, List.replicate n a ++ [a] = List.replicate (n + 1) a
  | 0 => rfl | n + 1 => congrArg (a :: ·) (rep_snoc a n)
private theorem list_set_take_prefix {α : Type} (hdr tail : List α) (n : Nat) (x : α)
    (hh : hdr.length = n) (ht : n < tail.length) :
    (hdr ++ tail.drop n).set n x = (hdr ++ [x]) ++ tail.drop (n + 1) := by
  rw [List.set_append_right _ _ (by omega), hh, Nat.sub_self,
    List.drop_eq_getElem_cons (i := n) (l := tail) ht, List.set]
  simp only [List.append_assoc, List.singleton_append]
private theorem list_set_take_mid (pre mid post : List UInt8) (off k : Nat) (hp : pre.length = off)
    (hm : k < mid.length) (ho : off + k < post.length) :
    (pre ++ mid.take k ++ post.drop (off + k)).set (off + k) mid[k] =
      pre ++ mid.take (k + 1) ++ post.drop (off + (k + 1)) := by
  rw [list_set_take_prefix _ post (off + k) mid[k]
    (by simp [hp, List.length_take_of_le (by omega : k ≤ mid.length)]) ho,
    List.append_assoc pre (mid.take k) [mid[k]], ← List.take_succ_eq_append_getElem hm,
    show off + k + 1 = off + (k + 1) by omega]
private theorem slice_u8_load_step {src : SliceVal} {bs : List UInt8} {iv : BitVec 64} {idx : Nat}
    (v : UInt8) {R : Mem 64 → Prop} {m : Mem 64} {P : BitVec 8 → Prop}
    (hsv : SliceValid src bs.length) (hiv : iv.toNat = idx) (hlt : idx < bs.length)
    (hget : bs[idx] = v) (hm : (Eq (bs.At src.dataAddr) ⋆ R) m) (hP : P v.toBitVec) :
    ∃ p rv, src.data = some p ∧
      loadHare m .u8 (p.addr + iv * HareTy.u8.stride) = some rv ∧ P rv := by
  have h64 := hsv.2.2.1; obtain ⟨p, hsp, hpAddr⟩ := slice_dataAddr_of_pos hsv (by omega)
  rw [hpAddr] at hm; have hload := loadHare_At_u8 (a := p.addr) (i := idx) (Nat.le_of_lt h64) hlt hm
  rw [hget] at hload
  have hix : iv = BitVec.ofNat 64 idx :=
    BitVec.eq_of_toNat_eq (by rw [hiv, bv64_ofNat_toNat (by omega)])
  exact ⟨p, v.toBitVec, hsp, by simpa [hix, hareTy_u8_stride] using hload, hP⟩
private theorem slice_u8_store_step {dst : SliceVal} {curBs nextBs : List UInt8} {n : Nat}
    {iv : BitVec 64} {idx : Nat} (b : UInt8) {R P : Mem 64 → Prop} {m : Mem 64}
    (hdv : SliceValid dst n) (hcurL : curBs.length = n) (hiv : iv.toNat = idx) (hlt : idx < n)
    (hm : (Eq (curBs.At dst.dataAddr) ⋆ R) m) (hset : curBs.set idx b = nextBs)
    (hP : ∀ m', (Eq (nextBs.At dst.dataAddr) ⋆ R) m' → P m') :
    ∃ p, dst.data = some p ∧ storeOkHare m .u8 (p.addr + iv * HareTy.u8.stride) b.toBitVec ∧
      P (storeMemHare m .u8 (p.addr + iv * HareTy.u8.stride) b.toBitVec) := by
  rw [← hcurL] at hdv; obtain ⟨p, hdp, hpAddr⟩ := slice_dataAddr_of_pos hdv (by omega)
  rw [hpAddr] at hm
  obtain ⟨hok, hm1⟩ := storeHare_At_u8 (a := p.addr) (i := idx) b (Nat.le_of_lt hdv.2.2.1)
    (hcurL ▸ hlt) hm
  have hix : iv = BitVec.ofNat 64 idx :=
    BitVec.eq_of_toNat_eq (by rw [hiv, bv64_ofNat_toNat (by omega)])
  subst hset
  exact ⟨p, hdp, by simpa [hix, hareTy_u8_stride] using hok, by
    simpa [hix, hareTy_u8_stride] using hP _ (hpAddr ▸ hm1)⟩
@[expose] public def hareZeroExpr {V L F ret} (s : V (.slice .u8)) (n : V .size) :
    HExpr V L F ret .void :=
  hareForLoop n fun iv => .sliceStore (.var s) (.var iv) (.const (t := .u8) 0#8)
public theorem hareZeroExpr_noRet {V L F ret} (s : V (.slice .u8)) (n : V .size) :
    (hareZeroExpr (V := V) (L := L) (F := F) (ret := ret) s n).NoRet :=
  hareForLoop_noRet n _ fun _ => .sliceStore (.var _) (.var _) (.const _)
public theorem hareZeroExpr_wf {V₁ V₂ L₁ L₂ F₁ F₂} {ret : HareTy} {Gv : VarCtx V₁ V₂}
    {Gl : LblCtx L₁ L₂} {Gf : FnCtx F₁ F₂} {s₁ : V₁ (.slice .u8)} {s₂ : V₂ (.slice .u8)}
    {n₁ : V₁ .size} {n₂ : V₂ .size} (hs : ⟨.slice .u8, (s₁, s₂)⟩ ∈ Gv)
    (hn : ⟨.size, (n₁, n₂)⟩ ∈ Gv) : Frontend.Hare.Expr.Wf Gv Gl Gf (hareZeroExpr (ret := ret) s₁ n₁)
      (hareZeroExpr (ret := ret) s₂ n₂) :=
  hareForLoop_wf hn _ _ fun _ _ _ _ _ _ =>
    .sliceStore (.var (List.mem_cons_of_mem _ hs)) (.var List.mem_cons_self) (.const _)
public theorem hareZeroExpr_wp {ret} {s : SliceVal} {n : BitVec 64} {bs : List UInt8}
    {R : Mem 64 → Prop} {ds : List DeferWp} {Q : HPost .void} {PR : HPost ret} {A : HAbortPost}
    {m : Mem 64} (hv : SliceValid s bs.length) (hn : n.toNat ≤ bs.length)
    (hm : (Eq (bs.At s.dataAddr) ⋆ R) m) (hQ : ∀ m',
      (Eq ((List.replicate n.toNat 0 ++ bs.drop n.toNat).At s.dataAddr) ⋆ R) m' → Q () m') :
    (hareZeroExpr s n).Wp ds Q PR A m := by
  refine hareForLoop_wp (Inv := fun k m' =>
    (Eq ((List.replicate k 0 ++ bs.drop k).At s.dataAddr) ⋆ R) m') (by simpa using hm) ?_ hQ
  intro k hk m' P hm' hP; have hnl := n.isLt; have hsl := hv.1
  have hidxNat : (BitVec.ofNat 64 k).toNat = k := bv64_ofNat_toNat (by omega)
  have hsLt : (BitVec.ofNat 64 k).toNat < s.len.toNat := by omega
  simp only [Frontend.Hare.Expr.Wp, hsLt, ↓reduceIte]
  exact slice_u8_store_step 0 hv (by simp [List.length_drop]; omega) hidxNat (by omega) hm'
    (by rw [list_set_take_prefix (List.replicate k (0 : UInt8)) bs k 0 List.length_replicate
      (by omega), rep_snoc 0 k]) hP
@[expose] public def hareCopyExpr {V L F ret} (dst src : V (.slice .u8))
    (dOff sOff len : V .size) : HExpr V L F ret .void :=
  hareForLoop len fun iv =>
    .let_ (.sliceIndex (.var src) (.binop (.add .size) (.var sOff) (.var iv))) fun b =>
      .sliceStore (.var dst) (.binop (.add .size) (.var dOff) (.var iv)) (.var b)
local macro "hare_wf" : tactic => `(tactic| (repeat (first
  | exact .const (t := .void) () | exact .const _ | exact .var (by simp [List.mem_cons, *])
  | refine hareForLoop_wf (by simp [List.mem_cons, *]) _ _ (fun _ _ _ _ _ _ => ?_)
  | refine .let_ ?_ (fun _ _ => ?_) | refine .sliceIndex ?_ ?_ | refine .sliceStore ?_ ?_ ?_
  | refine .binop _ ?_ ?_ | refine .cast _ ?_)))
public theorem hareCopyExpr_wf {V₁ V₂ L₁ L₂ F₁ F₂} {ret : HareTy} {Gv : VarCtx V₁ V₂}
    {Gl : LblCtx L₁ L₂} {Gf : FnCtx F₁ F₂} {dst₁ src₁ : V₁ (.slice .u8)}
    {dst₂ src₂ : V₂ (.slice .u8)} {dOff₁ sOff₁ len₁ : V₁ .size} {dOff₂ sOff₂ len₂ : V₂ .size}
    (hd : ⟨.slice .u8, (dst₁, dst₂)⟩ ∈ Gv) (hs : ⟨.slice .u8, (src₁, src₂)⟩ ∈ Gv)
    (hdO : ⟨.size, (dOff₁, dOff₂)⟩ ∈ Gv) (hsO : ⟨.size, (sOff₁, sOff₂)⟩ ∈ Gv)
    (hl : ⟨.size, (len₁, len₂)⟩ ∈ Gv) :
    Frontend.Hare.Expr.Wf Gv Gl Gf (hareCopyExpr (ret := ret) dst₁ src₁ dOff₁ sOff₁ len₁)
      (hareCopyExpr (ret := ret) dst₂ src₂ dOff₂ sOff₂ len₂) := by
  dsimp only [hareCopyExpr]; hare_wf
public theorem hareCopyExpr_wp {ret} {dst src : SliceVal} {dOff sOff len : BitVec 64}
    {dstBs srcBs : List UInt8} {R : Mem 64 → Prop} {ds : List DeferWp} {Q : HPost .void}
    {PR : HPost ret} {A : HAbortPost} {m : Mem 64} (hdv : SliceValid dst dstBs.length)
    (hsv : SliceValid src srcBs.length) (hdB : dOff.toNat + len.toNat ≤ dstBs.length)
    (hsB : sOff.toNat + len.toNat ≤ srcBs.length)
    (hm : (Eq (dstBs.At dst.dataAddr) ⋆ Eq (srcBs.At src.dataAddr) ⋆ R) m)
    (hQ : ∀ m', (Eq ((dstBs.take dOff.toNat ++ (srcBs.drop sOff.toNat).take len.toNat ++ dstBs.drop
        (dOff.toNat + len.toNat)).At dst.dataAddr) ⋆ Eq (srcBs.At src.dataAddr) ⋆ R) m' → Q () m') :
    (hareCopyExpr dst src dOff sOff len).Wp ds Q PR A m := by
  refine hareForLoop_wp (Inv := fun k m' =>
    (Eq ((dstBs.take dOff.toNat ++ (srcBs.drop sOff.toNat).take k ++ dstBs.drop
      (dOff.toNat + k)).At dst.dataAddr) ⋆ Eq (srcBs.At src.dataAddr)
      ⋆ R) m') (by simpa using hm) ?_ hQ
  intro k hk m' P hm' hP; have hdl := hdv.1; have hsl := hsv.1
  have hsIdxNat : (sOff + BitVec.ofNat 64 k).toNat = sOff.toNat + k :=
    bv64_add_ofNat_toNat _ (by omega)
  have hdIdxNat : (dOff + BitVec.ofNat 64 k).toNat = dOff.toNat + k :=
    bv64_add_ofNat_toNat _ (by omega)
  have hsLt : (sOff + BitVec.ofNat 64 k).toNat < src.len.toNat := by omega
  have hdLt : (dOff + BitVec.ofNat 64 k).toNat < dst.len.toNat := by omega
  simp only [Frontend.Hare.Expr.Wp, BinOp.wp, hsLt, hdLt, ↓reduceIte]
  have htkS : ((srcBs.drop sOff.toNat).take k).length = k :=
    List.length_take_of_le (by rw [List.length_drop]; omega)
  have htkD : (dstBs.take dOff.toNat).length = dOff.toNat := List.length_take_of_le (by omega)
  refine slice_u8_load_step srcBs[sOff.toNat + k] hsv hsIdxNat (by omega) rfl (R := Eq
      ((dstBs.take dOff.toNat ++ (srcBs.drop sOff.toNat).take k ++ dstBs.drop
        (dOff.toNat + k)).At dst.dataAddr) ⋆ R) (sep_ac hm') ?_
  have hcurL : (dstBs.take dOff.toNat ++ (srcBs.drop sOff.toNat).take k ++ dstBs.drop
      (dOff.toNat + k)).length = dstBs.length := by
    simp only [List.length_append, htkS, htkD, List.length_drop]; omega
  have hset : (dstBs.take dOff.toNat ++ (srcBs.drop sOff.toNat).take k ++
      dstBs.drop (dOff.toNat + k)).set (dOff.toNat + k) (srcBs[sOff.toNat + k]'(by omega)) =
      dstBs.take dOff.toNat ++ (srcBs.drop sOff.toNat).take (k + 1) ++
      dstBs.drop (dOff.toNat + (k + 1)) := by
    rw [← List.getElem_drop (i := sOff.toNat) (j := k) (xs := srcBs)]
    exact list_set_take_mid _ (srcBs.drop sOff.toNat) dstBs dOff.toNat k htkD
      (by rw [List.length_drop]; omega) (by omega)
  exact slice_u8_store_step (srcBs[sOff.toNat + k]'(by omega))
    (R := Eq (srcBs.At src.dataAddr) ⋆ R) hdv hcurL hdIdxNat (by omega)
    (sep_ac hm') hset (fun _ hm'' => hP _ (sep_ac hm''))
/-- Write compile-time constant bytes into `dst[off..]`. -/
@[expose] public def hareStoreConstExpr {V L F ret} (dst : V (.slice .u8)) :
    Nat → List UInt8 → HExpr V L F ret .void
  | _, [] => .const () | i, b :: rest =>
      .let_ (.sliceStore (.var dst) (.const (t := .size) (BitVec.ofNat 64 i))
          (.const (t := .u8) b.toBitVec)) fun _ =>
        hareStoreConstExpr dst (i + 1) rest
public theorem hareStoreConstExpr_wf {V₁ V₂ L₁ L₂ F₁ F₂} {ret : HareTy} {Gv : VarCtx V₁ V₂}
    {Gl : LblCtx L₁ L₂} {Gf : FnCtx F₁ F₂} {dst₁ : V₁ (.slice .u8)} {dst₂ : V₂ (.slice .u8)}
    (hd : ⟨.slice .u8, (dst₁, dst₂)⟩ ∈ Gv) (off : Nat) (bs : List UInt8) :
    Frontend.Hare.Expr.Wf Gv Gl Gf (hareStoreConstExpr (ret := ret) dst₁ off bs)
      (hareStoreConstExpr (ret := ret) dst₂ off bs) := by
  induction bs generalizing Gv off with
  | nil => exact .const (t := .void) ()
  | cons _ _ ih =>
      exact .let_ (.sliceStore (.var hd) (.const _) (.const _)) fun _ _ =>
        ih (List.mem_cons_of_mem _ hd) (off + 1)
public theorem hareStoreConstExpr_wp {ret} {dst : SliceVal} {off : Nat} {ys dstBs : List UInt8}
    {R : Mem 64 → Prop} {ds : List DeferWp} {Q : HPost .void} {PR : HPost ret} {A : HAbortPost}
    {m : Mem 64} (hdv : SliceValid dst dstBs.length) (hfit : off + ys.length ≤ dstBs.length)
    (hm : (Eq (dstBs.At dst.dataAddr) ⋆ R) m) (hQ : ∀ m',
      (Eq ((dstBs.take off ++ ys ++ dstBs.drop (off + ys.length)).At dst.dataAddr) ⋆ R) m' → Q ()
        m') : (hareStoreConstExpr dst off ys).Wp ds Q PR A m := by
  induction ys generalizing off dstBs m with
  | nil => exact hQ m (by simpa using hm)
  | cons y rest ih =>
      have hdl := hdv.1; simp only [List.length_cons] at hfit
      have hof : (BitVec.ofNat 64 off).toNat = off := bv64_ofNat_toNat (by omega)
      have hlt : (BitVec.ofNat 64 off).toNat < dst.len.toNat := by rw [hof]; omega
      simp only [hareStoreConstExpr, Frontend.Hare.Expr.Wp, hlt, ↓reduceIte]
      exact slice_u8_store_step y hdv rfl hof (by omega) hm rfl fun _ hm1 =>
        ih (dstBs := dstBs.set off y) (by simpa [SliceValid, List.length_set] using hdv)
          (by rw [List.length_set]; omega) hm1 fun m' hm' => by
        apply hQ m'; have hofLt : off < dstBs.length := by omega
        rw [show (dstBs.set off y).take (off + 1) ++ rest ++
              (dstBs.set off y).drop (off + 1 + rest.length) =
            dstBs.take off ++ (y :: rest) ++ dstBs.drop (off + (y :: rest).length) by
          rw [List.take_succ_eq_append_getElem (by rw [List.length_set]; omega),
            List.take_set_of_le (by omega), List.getElem_set_self (by simp [hofLt]),
            List.drop_set_of_lt (by omega),
            show off + 1 + rest.length = off + (y :: rest).length by simp; omega]
          simp [List.append_assoc]] at hm'; exact hm'
/-- Write `v : size` as 8 big-endian bytes into `dst[off..off+8]`. -/
@[expose] public def hareWriteU64BEExpr {V L F ret} (dst : V (.slice .u8)) (off v : V .size) :
    HExpr V L F ret .void := .let_ (.const (t := .size) 8#64) fun n8 =>
  hareForLoop n8 fun iv => .sliceStore (.var dst) (.binop (.add .size) (.var off) (.var iv))
      (.cast (.intCast .size .u8) (.binop (.shr .size .size) (.var v)
          (.binop (.mul .size) (.const 8#64) (.binop (.sub .size) (.const 7#64) (.var iv)))))
public theorem hareWriteU64BEExpr_wf {V₁ V₂ L₁ L₂ F₁ F₂} {ret : HareTy} {Gv : VarCtx V₁ V₂}
    {Gl : LblCtx L₁ L₂} {Gf : FnCtx F₁ F₂} {dst₁ : V₁ (.slice .u8)} {dst₂ : V₂ (.slice .u8)}
    {off₁ v₁ : V₁ .size} {off₂ v₂ : V₂ .size} (hd : ⟨.slice .u8, (dst₁, dst₂)⟩ ∈ Gv)
    (hoff : ⟨.size, (off₁, off₂)⟩ ∈ Gv) (hv : ⟨.size, (v₁, v₂)⟩ ∈ Gv) :
    Frontend.Hare.Expr.Wf Gv Gl Gf (hareWriteU64BEExpr (ret := ret) dst₁ off₁ v₁)
      (hareWriteU64BEExpr (ret := ret) dst₂ off₂ v₂) := by dsimp only [hareWriteU64BEExpr]; hare_wf
private theorem u64BEByte_shr_eq (v : BitVec 64) (k : Nat) (hk : k < 8) :
    evalIntCast .size .u8 (evalShrExact .size v (8 * (7 - k))) =
      (u64ToBEBytes v.toNat)[k]!.toBitVec := by
  apply BitVec.eq_of_toNat_eq
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [evalIntCast, evalShrExact, IntTy.width, u64ToBEBytes, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow] <;> omega
public theorem hareWriteU64BEExpr_wp {ret} {dst : SliceVal} {off v : BitVec 64} {dstBs : List UInt8}
    {R : Mem 64 → Prop} {ds : List DeferWp} {Q : HPost .void} {PR : HPost ret} {A : HAbortPost}
    {m : Mem 64} (hdv : SliceValid dst dstBs.length) (hfit : off.toNat + 8 ≤ dstBs.length)
    (hm : (Eq (dstBs.At dst.dataAddr) ⋆ R) m) (hQ : ∀ m',
      (Eq ((dstBs.take off.toNat ++ u64ToBEBytes v.toNat ++ dstBs.drop
        (off.toNat + 8)).At dst.dataAddr) ⋆ R) m' → Q () m') :
    (hareWriteU64BEExpr dst off v).Wp ds Q PR A m := by
  unfold hareWriteU64BEExpr; simp only [Frontend.Hare.Expr.Wp]
  refine hareForLoop_wp (bound := 8#64) (Inv := fun k m' =>
    (Eq ((dstBs.take off.toNat ++ (u64ToBEBytes v.toNat).take k ++ dstBs.drop
      (off.toNat + k)).At dst.dataAddr) ⋆ R) m') (by simpa using hm) ?_
    (fun m' hm' => hQ m' (by simpa [show (u64ToBEBytes v.toNat).take 8 = u64ToBEBytes v.toNat
      from List.take_of_length_le (by simp [u64ToBEBytes])] using hm'))
  intro k hk m' P hm' hP; have h8lt : k < 8 := hk; have hdl := hdv.1
  have hshNat : (8#64 * (7#64 - BitVec.ofNat 64 k)).toNat = 8 * (7 - k) := by
    have h7 : BitVec.ofNat 64 k ≤ 7#64 := by
      rw [BitVec.le_def, bv64_ofNat_toNat (by omega)]; exact Nat.le_of_lt_succ h8lt
    have h8n : (8#64 : BitVec 64).toNat = 8 := rfl; have h7n : (7#64 : BitVec 64).toNat = 7 := rfl
    rw [BitVec.toNat_mul, h8n, BitVec.toNat_sub_of_le h7, h7n, bv64_ofNat_toNat (by omega),
      Nat.mod_eq_of_lt (by omega)]
  have hofNat : (off + BitVec.ofNat 64 k).toNat = off.toNat + k :=
    bv64_add_ofNat_toNat off (by omega)
  have hdvLt : (off + BitVec.ofNat 64 k).toNat < dst.len.toNat := by omega
  simp only [Frontend.Hare.Expr.Wp, BinOp.wp, hdvLt, ↓reduceIte, CastOp.wp, shrWp, IntTy.isSigned,
    Bool.false_eq_true, IntTy.width]; intro r hr
  rw [show r = evalShrExact .size v (8 * (7 - k)) from by
    rw [← hshNat]; exact hr (by rw [hshNat]; omega), u64BEByte_shr_eq v k h8lt]
  have htkB : ((u64ToBEBytes v.toNat).take k).length = k :=
    List.length_take_of_le (by simp [u64ToBEBytes]; omega)
  have htkD : (dstBs.take off.toNat).length = off.toNat := List.length_take_of_le (by omega)
  have hkLt : k < (u64ToBEBytes v.toNat).length := by simp [u64ToBEBytes, h8lt]
  have hcurL : (dstBs.take off.toNat ++ (u64ToBEBytes v.toNat).take k ++ dstBs.drop
      (off.toNat + k)).length = dstBs.length := by
    simp only [List.length_append, htkD, htkB, List.length_drop]; omega
  have hset : (dstBs.take off.toNat ++ (u64ToBEBytes v.toNat).take k ++ dstBs.drop
      (off.toNat + k)).set (off.toNat + k) (u64ToBEBytes v.toNat)[k]! =
      dstBs.take off.toNat ++ (u64ToBEBytes v.toNat).take (k + 1) ++
        dstBs.drop (off.toNat + (k + 1)) := by
    simpa [hkLt] using list_set_take_mid _ (u64ToBEBytes v.toNat) dstBs off.toNat k htkD hkLt
      (by omega)
  exact slice_u8_store_step _ hdv hcurL hofNat (by omega) hm' hset hP
/-- Swap 8 LE `u32` words (`32` bytes) from `src[0..32]` to BE bytes in `dst[0..32]`. -/
@[expose] public def hareLe32ToBe4Expr {V L F ret} (dst src : V (.slice .u8)) :
    HExpr V L F ret .void := .let_ (.const (t := .size) 8#64) fun n8 =>
  hareForLoop n8 fun k => .let_ (.const (t := .size) 4#64) fun n4 =>
    hareForLoop n4 fun j =>
      .let_ (.sliceIndex (.var src)
          (.binop (.add .size) (.binop (.mul .size) (.var k) (.const 4#64))
            (.binop (.sub .size) (.const 3#64) (.var j)))) fun b =>
        .sliceStore (.var dst)
          (.binop (.add .size) (.binop (.mul .size) (.var k) (.const 4#64)) (.var j)) (.var b)
public theorem hareLe32ToBe4Expr_wf {V₁ V₂ L₁ L₂ F₁ F₂} {ret : HareTy} {Gv : VarCtx V₁ V₂}
    {Gl : LblCtx L₁ L₂} {Gf : FnCtx F₁ F₂} {dst₁ src₁ : V₁ (.slice .u8)}
    {dst₂ src₂ : V₂ (.slice .u8)} (hd : ⟨.slice .u8, (dst₁, dst₂)⟩ ∈ Gv)
    (hs : ⟨.slice .u8, (src₁, src₂)⟩ ∈ Gv) :
    Frontend.Hare.Expr.Wf Gv Gl Gf (hareLe32ToBe4Expr (ret := ret) dst₁ src₁)
      (hareLe32ToBe4Expr (ret := ret) dst₂ src₂) := by dsimp only [hareLe32ToBe4Expr]; hare_wf
private theorem state_word_be_get (st : State) (k j : Nat) (hk : k < 8) (hj : j < 4) :
    st.toLEBytes[4 * k + (3 - j)]! = st.toBEBytes[4 * k + j]! := by
  rcases st with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;> rfl
public theorem hareLe32ToBe4Expr_wp {ret} {dst src : SliceVal} {dstBs srcTail : List UInt8}
    {st : State} {R : Mem 64 → Prop} {ds : List DeferWp} {Q : HPost .void} {PR : HPost ret}
    {A : HAbortPost} {m : Mem 64} (hdv : SliceValid dst dstBs.length)
    (hsv : SliceValid src (32 + srcTail.length)) (hdB : 32 ≤ dstBs.length)
    (hm : (Eq (dstBs.At dst.dataAddr) ⋆ Eq ((st.toLEBytes ++ srcTail).At src.dataAddr) ⋆ R) m)
    (hQ : ∀ m', (Eq ((st.toBEBytes ++ dstBs.drop 32).At dst.dataAddr) ⋆ Eq
        ((st.toLEBytes ++ srcTail).At src.dataAddr) ⋆ R) m' → Q () m') :
    (hareLe32ToBe4Expr dst src).Wp ds Q PR A m := by
  have hstLeL : st.toLEBytes.length = 32 := by simp [State.toLEBytes, State.toWords, wordToLEBytes]
  have hstBeL : st.toBEBytes.length = 32 := by simp [State.toBEBytes, State.toWords, wordToBEBytes]
  unfold hareLe32ToBe4Expr; simp only [Frontend.Hare.Expr.Wp]
  have h48 : 4 * (8#64 : BitVec 64).toNat = 32 := rfl
  have hstTake32 : st.toBEBytes.take 32 = st.toBEBytes := List.take_of_length_le (by omega)
  refine hareForLoop_wp (bound := 8#64) (Inv := fun k m' =>
    (Eq ((st.toBEBytes.take (4 * k) ++ dstBs.drop (4 * k)).At dst.dataAddr) ⋆ Eq
      ((st.toLEBytes ++ srcTail).At src.dataAddr) ⋆ R) m') (by simpa using hm) ?_
    (fun m' hm' => hQ m' (by rw [h48, hstTake32] at hm'; exact hm'))
  intro k hk m' P hm' hP; have hk8 : k < 8 := hk
  simp only [Frontend.Hare.Expr.Wp]; have h4n : (4#64 : BitVec 64).toNat = 4 := rfl
  have h4k4 : 4 * k + 4 = 4 * (k + 1) := by omega
  refine hareForLoop_wp (bound := 4#64) (Inv := fun j mj =>
    (Eq ((st.toBEBytes.take (4 * k + j) ++ dstBs.drop (4 * k + j)).At dst.dataAddr) ⋆ Eq
      ((st.toLEBytes ++ srcTail).At src.dataAddr) ⋆ R) mj)
    (by simpa using hm') ?_ (fun m'' hm'' => hP _ (by rw [h4n, h4k4] at hm''; exact hm''))
  intro j hj mj Pj hmj hPj; have hj4 : j < 4 := hj
  have hdl := hdv.1; have hsl := hsv.1; have h4n : (4#64 : BitVec 64).toNat = 4 := rfl
  have h3n : (3#64 : BitVec 64).toNat = 3 := rfl
  have h4k : (BitVec.ofNat 64 k * 4#64).toNat = 4 * k := by
    rw [BitVec.toNat_mul, bv64_ofNat_toNat (by omega), h4n, Nat.mod_eq_of_lt (by omega)]; omega
  have hsNat : (BitVec.ofNat 64 k * 4#64 + (3#64 - BitVec.ofNat 64 j)).toNat =
      4 * k + (3 - j) := by
    have hj3 : BitVec.ofNat 64 j ≤ 3#64 := by
      rw [BitVec.le_def, bv64_ofNat_toNat (by omega), h3n]; omega
    rw [BitVec.toNat_add, h4k, BitVec.toNat_sub_of_le hj3, h3n, bv64_ofNat_toNat (by omega),
      Nat.mod_eq_of_lt (by omega)]
  have hdNat : (BitVec.ofNat 64 k * 4#64 + BitVec.ofNat 64 j).toNat = 4 * k + j := by
    rw [BitVec.toNat_add, h4k, bv64_ofNat_toNat (by omega), Nat.mod_eq_of_lt (by omega)]
  have hsLt : (BitVec.ofNat 64 k * 4#64 + (3#64 - BitVec.ofNat 64 j)).toNat < src.len.toNat := by
    omega
  simp only [Frontend.Hare.Expr.Wp, BinOp.wp, hsLt, ↓reduceIte]; have hgetSrc :
      (st.toLEBytes ++ srcTail)[4 * k + (3 - j)]'(by rw [List.length_append, hstLeL]; omega) =
      st.toBEBytes[4 * k + j]! := by
    rw [List.getElem_append_left (by omega), ← state_word_be_get st k j hk8 hj4]
    simp [show 4 * k + (3 - j) < st.toLEBytes.length by omega]
  refine slice_u8_load_step st.toBEBytes[4 * k + j]! (by simpa [hstLeL] using hsv) hsNat
    (by rw [List.length_append, hstLeL]; omega) hgetSrc (R := Eq
      ((st.toBEBytes.take (4 * k + j) ++ dstBs.drop (4 * k + j)).At dst.dataAddr) ⋆ R)
    (sep_ac hmj) ?_
  have hdLt : (BitVec.ofNat 64 k * 4#64 + BitVec.ofNat 64 j).toNat < dst.len.toNat := by omega
  simp only [hdLt, ↓reduceIte]
  have htkB : (st.toBEBytes.take (4 * k + j)).length = 4 * k + j :=
    List.length_take_of_le (by omega)
  have hcurL : (st.toBEBytes.take (4 * k + j) ++ dstBs.drop (4 * k + j)).length = dstBs.length := by
    simp only [List.length_append, htkB, List.length_drop]; omega
  have hkjLt : 4 * k + j < st.toBEBytes.length := by omega
  have hset : (st.toBEBytes.take (4 * k + j) ++ dstBs.drop (4 * k + j)).set (4 * k + j)
      st.toBEBytes[4 * k + j]! =
      st.toBEBytes.take (4 * k + (j + 1)) ++ dstBs.drop (4 * k + (j + 1)) := by
    rw [list_set_take_prefix _ dstBs (4 * k + j) st.toBEBytes[4 * k + j]!
        (List.length_take_of_le (by omega)) (by omega),
      show [st.toBEBytes[4 * k + j]!] = [st.toBEBytes[4 * k + j]] by simp [hkjLt],
      ← List.take_succ_eq_append_getElem hkjLt, show 4 * k + j + 1 = 4 * k + (j + 1) by omega]
  exact slice_u8_store_step _ (R := Eq ((st.toLEBytes ++ srcTail).At src.dataAddr) ⋆ R)
    hdv hcurL hdNat (by omega) (sep_ac hmj) hset (fun _ hm'' => hPj _ (sep_ac hm''))
end LeanQbe.T.Examples.HareCrypto
