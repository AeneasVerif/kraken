/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Module
public import LeanQbe.T.ModuleLink
public import LeanQbe.T.Frontend.Hare.CompileSound
public import LeanQbe.T.Frontend.Hare.Notation
public import LeanQbe.T.Examples.Crypto.Sha256.Proofs
public import LeanQbe.T.Examples.Crypto.ChaChaPoly.CoreProofs
import LeanQbe.T.Examples.Crypto.ChaChaPoly.Proofs
import LeanQbe.T.Frontend.Hare.Lemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Rules
import LeanQbe.T.WfLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.WPGenLemmas
import LeanQbe.T.WPGenConjLemmas
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.BytesWord
import LeanQbe.T.Logic.BvBits
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.BvBitsTactics

/-!
# Verified Hare Crypto Composition Layer (`CryptoBridge`)
Arch-free (`0` X64/Arm64 imports, `<= std3`, file-disjoint from `Hare/*` and `Crypto/*`):
1. `Module.linkExits` / `ModuleOk.linkExits`: link verified C modules under `Hare` (`hare_abort`).
2. `HareExtModule`: extern-aware Hare Core PHOAS compiler targeting `LeanQbe.T.Module`.
3. Verified CT-free `Sha256` & `Ed25519` core `ModuleOk` bridges.
4. Verified Hare crypto wrappers (`<= 6` GPR args, `<= 2` ret regs, bounds checks, `defer` zero). -/
set_option autoImplicit false
set_option framecalc.check true


/-! ## 0. Verified CT-Free `Sha256` & `ChaChaPoly` `ModuleOk` Bridges -/

namespace LeanQbe.T.Examples.HareCrypto.Sha256Bridge

open LeanQbe.T LeanQbe.T.Examples.Crypto.Sha256

public abbrev sha256KBatchWords := Crypto.Sha256.kBatchWords

public abbrev sha256LoadK8Spec := Crypto.Sha256.sha256LoadK8Spec

public abbrev sha256CompressSpec := Crypto.Sha256.sha256CompressSpec

public abbrev sha256Env := Crypto.Sha256.sha256Env

/-- Functional `ModuleOk` over unmodified `Crypto.Sha256.Program.sha256Mod`. -/
public theorem sha256Mod_ok : ModuleOk sha256Env sha256Mod :=
  Crypto.Sha256.sha256_moduleOk

end LeanQbe.T.Examples.HareCrypto.Sha256Bridge

namespace LeanQbe.T.Examples.HareCrypto.ChaChaPolyBridge

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Examples.Crypto.ChaChaPoly

private theorem eq_At_split2 {p : BitVec 64} {bs : List UInt8} (k : Nat) (hk : k ≤ bs.length)
    (hle : bs.length ≤ 2 ^ 64) :
    Eq (bs.At p) = (Eq ((bs.take k).At p) ⋆ Eq ((bs.drop k).At (p + BitVec.ofNat 64 k))) := by
  conv => lhs; rw [← List.take_append_drop k bs]
  rw [eq_append_At p _ _ (by rw [← List.length_append, List.take_append_drop]; exact hle),
    List.length_take_of_le hk]

public theorem eq_At_split3 {p : BitVec 64} {bs : List UInt8} (a b : Nat)
    (hab : a + b ≤ bs.length) (hle : bs.length ≤ 2 ^ 64) :
    Eq (bs.At p) = (Eq ((bs.take a).At p) ⋆
      Eq (((bs.drop a).take b).At (p + BitVec.ofNat 64 a)) ⋆
      Eq (((bs.drop a).drop b).At (p + BitVec.ofNat 64 (a + b)))) := by
  rw [eq_At_split2 a (by omega) hle,
    eq_At_split2 (p := p + BitVec.ofNat 64 a) b (by rw [List.length_drop]; omega)
      (by rw [List.length_drop]; omega),
    BitVec.add_assoc, ← BitVec.ofNat_add, ← sep_assoc]

public theorem chacha20XorCore_wp : ∀ args m Q X, chacha20XorCoreSpec args m Q X →
      Func.spec chaChaPolyEnv chacha20XorCoreBody args m Q X :=
  Crypto.ChaChaPoly.chacha20XorCore_wp

public theorem poly1305Mac_wp : ∀ args m Q X, poly1305MacEnvSpec args m Q X →
      Func.spec chaChaPolyEnv poly1305MacBody args m Q X :=
  Crypto.ChaChaPoly.poly1305Mac_wp

public theorem chacha20Xor_wp : ∀ args m Q X, chacha20XorEnvSpec args m Q X →
      Func.spec chaChaPolyEnv chacha20XorBody args m Q X :=
  Crypto.ChaChaPoly.chacha20Xor_wp

public theorem aeadSeal_wp : ∀ args m Q X, aeadSealEnvSpec args m Q X →
      Func.spec chaChaPolyEnv aeadSealBody args m Q X :=
  Crypto.ChaChaPoly.aeadSeal_wp

public theorem aeadOpen_wp : ∀ args m Q X, aeadOpenEnvSpec args m Q X →
      Func.spec chaChaPolyEnv aeadOpenBody args m Q X :=
  Crypto.ChaChaPoly.aeadOpen_wp

public theorem chaChaPolyMod_ok : ModuleOk chaChaPolyEnv chaChaPolyMod :=
  Crypto.ChaChaPoly.chaChaPolyMod_ok

end LeanQbe.T.Examples.HareCrypto.ChaChaPolyBridge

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
    | .roAddr _ k, h | .fnAddr _ k, h => expr_callsOk_mono_exits ha hx (k ()) h
    | .load _ _ k, h => expr_callsOk_mono_exits ha hx (k ()) h
    | .store _ _ k, h => expr_callsOk_mono_exits ha hx k h
    | .call _ _ k _, ⟨hm, hk⟩ => ⟨ha _ hm, expr_callsOk_mono_exits ha hx (k _) hk⟩
    | .callTable _ _ _ k, ⟨ht, hk⟩ =>
        ⟨fun f hf => ha _ (ht f hf), expr_callsOk_mono_exits ha hx (k _) hk⟩
    | .callInd _ _ k, h => expr_callsOk_mono_exits ha hx (k _) h
    | .stackalloc _ _ body k, ⟨hb, hk⟩ =>
        ⟨expr_callsOk_mono_exits ha hx (body () ()) hb,
         expr_callsOk_mono_exits ha hx (k _) hk⟩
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
    have hsp₁ : Γ₁ fn.name fn.as fn.rs xs m Q X := hs.elim And.right fun ⟨h2, _⟩ => by
      obtain ⟨f', hf', hsig⟩ := List.mem_map.mp h2
      exact absurd (List.mem_append_left _ hfnName₁)
        (hDisj fn.name (List.mem_map.mpr ⟨f', hf', congrArg Prod.fst hsig⟩))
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
    have hsp₂ : Γ₂ fn.name fn.as fn.rs xs m Q X := hs.elim (fun ⟨h1, _⟩ => absurd
      ((sigs_map_fst M₁) ▸ List.mem_map.mpr ⟨_, h1, rfl⟩) (hDisj fn.name hfnName₂)) And.right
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
/-- Hare runtime value carrier (disambiguated from `LeanQbe.T.Val`). -/
public abbrev HVal := Frontend.Hare.Val
/-- Hare semantic join label carrier. -/
public abbrev HSemLabel := Frontend.Hare.Label
/-- Compiled QBE scalar value carrier (`LeanQbe.T.Val`). -/
public abbrev HQVal := Frontend.Hare.QVal
/-- External C/QBE function declaration callable from a `HareExtModule`. -/
public structure ExtDecl where
  name : Sym
  as : List HareTy
  r : HareTy
  deriving DecidableEq
/-- Compile an `ExtDecl` to its flattened `LeanQbe.T.Extern` signature. -/
@[expose] public def ExtDecl.toExtern (d : ExtDecl) : Extern :=
  { name := d.name, as := HareTy.toQbeTysList d.as, rs := d.r.toQbeTys }
/-- A closed Hare Core module parameterized by external declarations `exts` (`Tup` of handles)
and exporting `exports`. Reuses `Hare.Module` unchanged for strict file-disjointness. -/
public structure HareExtModule (exts : List ExtDecl) (exports : List FnSig) : Type 1 where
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
  | _, _, .letMutRec _ _ _, _, _, hw => False.elim hw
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
              rw [Nat.add_zero]; dsimp only [Frontend.Hare.Module.fnBody]
              rw [ite_eq_left rfl, dite_eq_left ⟨rfl, rfl⟩]
              have hxs := trel_splitArgTup_of_valRelList (by rwa [vals_tupVarsToArgs])
              exact (hb LabelSim args _ hxs).toT_wp .nil
                (fun v xv m' hr hp => hP v (vals xv) m' hr hp)
                (fun v xv m' hr hp => hP v (vals xv) m' hr hp) hE (hF args m P E hS)
          | succ k =>
              have hne : j ≠ j + 1 + k := by omega
              have hadd : j + (k + 1) = j + 1 + k := by omega
              dsimp only [Frontend.Hare.Module.fnBody]; rw [hadd, ite_eq_right hne]
              exact hbodies k S' hget xs m Q X hspec
  | _, _, _, .letMutRec _ _ _, .letMutRec _ _ _, _, _, Fs, _, _, hw => by
      cases Fs <;> exact hw.elim
  | _, _, _, .export_ hfs, .export_ hfs0, _, _, Fs, _, _, hw => by
      cases Fs with
      | cons => exact hw.elim
      | nil =>
          have hEq : ∀ {es : List FnSig} {a b : Tup (fun sig : FnSig => HFn sig.1 sig.2) es},
              TRel (fun _ f₁ f₂ => f₁ = f₂) a b → a = b := by
            intro es a b h; induction h with | nil => rfl | cons h1 _ ih => subst h1; subst ih; rfl
          rw [hEq hfs0]; refine ⟨rfl, fun _ _ h => ?_, ext_trel_fnOk_mono hw hfs⟩
          rw [List.getElem?_nil] at h; cases h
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
private theorem ext_trel_tupVarsToArgs {V₁ V₂ : Ty → Type} {G : LeanQbe.T.Ctx V₁ V₂} :
    ∀ {ts : List Ty} (xs₁ : Tup V₁ ts) (xs₂ : Tup V₂ ts),
      TRel (LeanQbe.T.ArgRel (Tup.zip xs₁ xs₂ ++ G)) (tupVarsToArgs xs₁) (tupVarsToArgs xs₂)
  | [], (), () => .nil
  | _ :: _, (_, xs₁), (_, xs₂) =>
      .cons (.var List.mem_cons_self)
        (TRel.argRel_weaken (fun _ hp => List.mem_cons_of_mem _ hp)
          (ext_trel_tupVarsToArgs xs₁ xs₂))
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
private theorem ext_zip_self_eq {α : Type} {f : α → Type} :
    ∀ {xs : List α} (v : Tup f xs), ∀ p ∈ Tup.zip v v, p.2.1 = p.2.2
  | [], (), _, hp => nomatch hp
  | _ :: _, (_, vs), p, hp => by
      cases hp with | head => rfl | tail _ hp' => exact ext_zip_self_eq vs p hp'
private theorem ext_fnBodies_fnBody_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} :
    ∀ {sigs : List FnSig} {Gf : FnCtx HFn HFn}
      {bs₁ : FnBodies (HVar V₁) (HLabel L₁) HFn sigs}
      {bs₂ : FnBodies (HVar V₂) (HLabel L₂) HFn sigs},
      FnBodies.Wf Gf bs₁ bs₂ → (∀ p ∈ Gf, p.2.1 = p.2.2) →
      ∀ (as : List HareTy) (r : HareTy) (xs₁ : Tup V₁ (HareTy.toQbeTysList as))
        (xs₂ : Tup V₂ (HareTy.toQbeTysList as)) (idx : Nat),
        LeanQbe.T.Wf (Tup.zip xs₁ xs₂) ([] : LeanQbe.T.Ctx L₁ L₂)
          (FnBodies.fnBody as r xs₁ idx bs₁) (FnBodies.fnBody as r xs₂ idx bs₂)
  | [], _, _, _, .nil, _, _, _, _, _, _ => .hlt
  | (_, _) :: _, _, _, _, .cons hb _, hGf, as, r, xs₁, xs₂, 0 => by
      dsimp only [FnBodies.fnBody]; split
      · next h =>
          rcases h with ⟨rfl, rfl⟩
          have hargs := ext_trel_splitArgTup _ (ext_trel_tupVarsToArgs (G := []) xs₁ xs₂)
          exact compileFuncBody_wf (hb _ _) (trel_zip_all (List.append_nil _ ▸ hargs)) hGf
      · exact .hlt
  | (_, _) :: _, _, _, _, .cons _ hrest, hGf, as, r, xs₁, xs₂, idx + 1 =>
      ext_fnBodies_fnBody_wf hrest hGf as r xs₁ xs₂ idx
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
  | _, _, _, .letMutRec names hbs hk, hGf, as, r, xs₁, xs₂, i, j, seen => by
      dsimp only [Frontend.Hare.Module.fnBody]; let syms := (allocGroupSyms seen names).1
      have hGf' : ∀ p ∈ (Tup.zip syms syms ++ _), p.2.1 = p.2.2 := fun p hp => by
        rcases List.mem_append.mp hp with h1 | h2
        · exact ext_zip_self_eq syms p h1
        · exact hGf p h2
      split
      · exact ext_fnBodies_fnBody_wf (hbs syms syms) hGf' as r xs₁ xs₂ _
      · exact ext_module_fnBody_wf (hk syms syms) hGf' as r xs₁ xs₂ i _ _
/-- Every compiled function in `M.toT` is structurally well-formed (`LeanQbe.T.Fn.Wf`). -/
public theorem HareExtModule.toT_fns_wf {exts : List ExtDecl} {exports : List FnSig}
    (M : HareExtModule exts exports) (hwf : M.Wf) : ∀ fn ∈ M.toT.fns, fn.Wf := by
  intro fn hfn; dsimp only [HareExtModule.toT] at hfn; rw [List.mem_map] at hfn
  obtain ⟨⟨⟨sym, as, r⟩, i⟩, _, rfl⟩ := hfn; intro V₁ V₂ L₁ L₂ xs₁ xs₂
  exact ext_module_fnBody_wf
    (hwf (HVar V₁) (HVar V₂) (HLabel L₁) (HLabel L₂) HFn HFn (extSymTup exts) (extSymTup exts))
    (ext_fnCtx_eq exts) as r xs₁ xs₂ i 0 (extSeenSeed exts)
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
    dsimp only [HareExtModule.toT]; rw [List.map_map, Function.comp_def, hsigs]
    exact let rec go (k : Nat) : (xs : List AnyHareSpec) → ((xs.map (fun S : AnyHareSpec =>
        (S.sym, S.as, S.r))).zipIdx k).map (·.1.1) = xs.map AnyHareSpec.sym
      | [] => rfl | hd :: tl => congrArg (hd.sym :: ·) (go (k + 1) tl)
      go 0 Fs
  have hndSyms : (Fs.map AnyHareSpec.sym).Nodup := by
    rw [Module.namesNodup, Module.names, List.nodup_append] at hModNd; exact hmap ▸ hModNd.1
  refine ⟨?_, hmap.symm, hexps⟩
  refine Module.moduleOk_of_checkAcyclic hchk (M.toT_fns_wf hwf) (fun fn hmemFn xs m Q X hΓ => ?_)
  rcases hΓ with hEnv | ⟨hInExt, _⟩
  · dsimp only [HareExtModule.toT] at hmemFn; rw [List.mem_map] at hmemFn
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
      (by dsimp only [HareExtModule.toT]; rw [List.map_map]; exact hInExt))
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

/-! ## 5. Verified Hare Crypto Primitives & Multi-Primitive Composition Layer -/
namespace LeanQbe.T.Examples.HareCrypto
open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.ProofUtil
open LeanQbe.T.Frontend.Hare (HareTy IntTy BinOp UnOp CastOp HareCmp SliceVal NonNullPtr AbortReason
  DeferWp VarCtx LblCtx FnCtx loadHare storeOkHare storeMemHare loadStruct alignUp nullablePtrOfAddr
  nullablePtrAddr evalIntCast evalShrExact shrWp unwind neverPost abortToXPost FnSpec FnOk HFn)
open LeanQbe.T.Examples.Crypto.Sha256 (H0 State Word compressBytes chunkBlocks padMessage sha256
  sha256Digest u64ToBEBytes wordToBEBytes wordToLEBytes)
scoped fc_recipe! hcCoR := "clearexcept; omega"
scoped macro "co" : tactic => `(tactic| frecipe hcCoR)
scoped macro "EA(" bs:term ", " p:term ")" : term => `(Eq (($bs).At ($p)))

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
public theorem bv64_ofNat_toNat {k : Nat} (h : k < 2 ^ 64) : (BitVec.ofNat 64 k).toNat = k :=
  BvBits.bv_toNat_ofNat_lt h
public theorem bv64_add_ofNat_toNat (a : BitVec 64) {k : Nat} (h : a.toNat + k < 2 ^ 64) :
    (a + BitVec.ofNat 64 k).toNat = a.toNat + k := by
  rw [BitVec.toNat_add, bv64_ofNat_toNat (by co), Nat.mod_eq_of_lt h]
public theorem nat_lt64_of {k : Nat} (hk : k < 65536) : k < 2 ^ 64 :=
  Nat.lt_of_lt_of_le hk (by decide)
public theorem nat_le64_of {k : Nat} (hk : k ≤ 65536) : k ≤ 2 ^ 64 :=
  Nat.le_trans hk (by decide)
public theorem rep_add {α : Type} : ∀ a b : Nat, (x : α) →
    List.replicate (a + b) x = List.replicate a x ++ List.replicate b x
  | 0, _, _ => by rw [Nat.zero_add, List.replicate_zero, List.nil_append]
  | a + 1, b, x => by
      rw [show a + 1 + b = a + b + 1 by co]; exact congrArg (x :: ·) (rep_add a b x)
public theorem eq_nil_At (p : BitVec 64) : Eq (([] : List UInt8).At p) = emp := by
  funext f; simp only [list_At_nil_eq_empty, emp_iff, eq_comm]
public theorem eq_app_At {p : BitVec 64} (off : BitVec 64) {a b : List UInt8}
    (hle : a.length + b.length ≤ 2 ^ 64) (hoff : p + BitVec.ofNat 64 a.length = off) :
    Eq ((a ++ b).At p) = (Eq (a.At p) ⋆ Eq (b.At off)) := by
  rw [eq_append_At p a b hle, hoff]
public theorem eq_At_split2 {p : BitVec 64} {bs : List UInt8} (k : Nat) (hk : k ≤ bs.length)
    (hle : bs.length ≤ 2 ^ 64) : Eq (bs.At p) =
      (Eq ((bs.take k).At p) ⋆ Eq ((bs.drop k).At (p + BitVec.ofNat 64 k))) := by
  conv => lhs; rw [← List.take_append_drop k bs]
  rw [eq_append_At p (bs.take k) (bs.drop k)
    (by rw [← List.length_append, List.take_append_drop]; exact hle), List.length_take_of_le hk]
public theorem eq_At_split3 {p : BitVec 64} {bs : List UInt8} (a b : Nat) (hab : a + b ≤ bs.length)
    (hle : bs.length ≤ 2 ^ 64) : Eq (bs.At p) = (Eq ((bs.take a).At p) ⋆
      Eq (((bs.drop a).take b).At (p + BitVec.ofNat 64 a)) ⋆
      Eq (((bs.drop a).drop b).At (p + BitVec.ofNat 64 (a + b)))) :=
  ChaChaPolyBridge.eq_At_split3 a b hab hle
public theorem sliceValid_congr {s : SliceVal} {m n : Nat} (h : SliceValid s m) (heq : m = n) :
    SliceValid s n := heq ▸ h
public theorem sliceNoWrap_congr {s : SliceVal} {m n : Nat} (h : SliceNoWrap s m) (hle : n ≤ m) :
    SliceNoWrap s n := fun p hp => Nat.lt_of_le_of_lt (Nat.add_le_add_left hle _) (h p hp)
private theorem bytesOf_i8_singleton (v : BitVec 8) :
    Int.toBytes i8.bytes ((toBits i8 v).setWidth (8 * i8.bytes)).toInt = [⟨v⟩] := by
  have htb : Int.toBytes 1 v.toInt = Int.toBytes 1 (v.toNat : Int) := by
    rw [← Int.toBytes_emod 1 v.toInt, ← Int.toBytes_emod 1 (v.toNat : Int)]
    congr 1; simp only [Int.take, BitVec.toInt_eq_msb_cond]
    cases v.msb <;> simp [Int.sub_emod_right]
  exact htb.trans (toBytes_u8 ⟨v⟩)
private theorem i8_bytes_le64 : i8.bytes ≤ 2 ^ 64 := by decide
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
    have : i8.bytes = 1 := rfl; rw [this, Nat.one_mul, List.length_map]; exact h
  funext m; apply propext; constructor
  · intro hm; have heq := array_eq_bytesOf (t := i8) a (bs.map UInt8.toBitVec) hfit hm
    rw [bytesOf_i8_map] at heq; exact heq.symm
  · intro hm; have hm' : m = bs.At a := hm.symm; subst hm'
    have har := array_bytes (t := i8) a (bs.map UInt8.toBitVec) hfit; rwa [bytesOf_i8_map] at har
public theorem loadHare_At_u8 {a : BitVec 64} {bs : List UInt8} {i : Nat} {R : Mem 64 → Prop}
    {m : Mem 64} (hfit : bs.length ≤ 2 ^ 64) (hi : i < bs.length) (hm : (Eq (bs.At a) ⋆ R) m) :
    loadHare m .u8 (a + BitVec.ofNat 64 i) = some bs[i].toBitVec := by
  rw [← array_i8_eq_At a bs hfit] at hm
  have hi8 : i8.bytes = 1 := rfl
  have h := loadVal_array (t := i8) (i := i) i8_bytes_le64 (by rwa [List.length_map]) hm
  rw [hi8, Nat.one_mul, List.getElem_map] at h; exact h
public theorem storeHare_At_u8 {a : BitVec 64} {bs : List UInt8} {i : Nat} (b : UInt8)
    {R : Mem 64 → Prop} {m : Mem 64} (hfit : bs.length ≤ 2 ^ 64) (hi : i < bs.length)
    (hm : (Eq (bs.At a) ⋆ R) m) : storeOkHare m .u8 (a + BitVec.ofNat 64 i) b.toBitVec ∧
      (Eq ((bs.set i b).At a) ⋆ R) (storeMemHare m .u8 (a + BitVec.ofNat 64 i) b.toBitVec) := by
  rw [← array_i8_eq_At a bs hfit] at hm
  have hi8 : i8.bytes = 1 := rfl
  obtain ⟨hok, hm'⟩ := store_array (t := i8) b.toBitVec i8_bytes_le64 (by rwa [List.length_map]) hm
  rw [hi8, Nat.one_mul] at hok hm'
  refine ⟨hok, ?_⟩
  rw [← List.map_set, array_i8_eq_At a (bs.set i b) (by rwa [List.length_set])] at hm'
  exact hm'
public theorem nullablePtrOfAddr_addr (p : Option NonNullPtr) :
    nullablePtrOfAddr (nullablePtrAddr p) = p := by
  cases p with
  | none => rfl | some q => simp only [nullablePtrAddr, nullablePtrOfAddr, q.ne_zero, ↓reduceDIte]
public theorem slice_dataAddr_of_pos {s : SliceVal} {n : Nat} (hv : SliceValid s n) (hp : 0 < n) :
    ∃ p, s.data = some p ∧ s.dataAddr = p.addr := by
  have hs := hv.2.2.2 (by omega); cases hd : s.data with
  | none => rw [hd] at hs; exact Bool.noConfusion hs
  | some p => exact ⟨p, rfl, by simp only [SliceVal.dataAddr, hd, nullablePtrAddr]⟩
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
      have hn0 : n = 0 := Classical.byContradiction fun h => by
        have := hnn h; rw [hd] at this; exact Bool.noConfusion this
      have hhi0 : hi = 0 := (by omega); have hlo0 : lo = 0 := (by omega); subst hhi0 hlo0
      refine ⟨⟨rfl, Nat.zero_le _, nat_lt64_of (by omega), fun h => absurd rfl h⟩,
        fun _ h => ?_, by omega⟩
      dsimp only at h; cases h
  | some p =>
      have hnwP := hnw p hd; have hsum : p.addr.toNat + lo < 2 ^ 64 := by omega
      have hne : p.addr + BitVec.ofNat 64 lo ≠ 0#64 := fun hz => by
        have := congrArg BitVec.toNat hz
        have hp1 : 0 < p.addr.toNat :=
          Nat.pos_of_ne_zero fun h0 => p.ne_zero (BitVec.eq_of_toNat_eq h0)
        rw [bv64_add_ofNat_toNat p.addr hsum, show (0#64 : BitVec 64).toNat = 0 from rfl] at this
        omega
      refine ⟨⟨hlenEq.symm, by rwa [hlenEq], by omega,
        fun _ => by simp only [nullablePtrOfAddr, hne, ↓reduceDIte, Option.isSome_some]⟩,
        fun q hq => ?_, fun _ => by
          simp only [hd, nullablePtrOfAddr, hne, ↓reduceDIte, SliceVal.dataAddr, nullablePtrAddr]⟩
      simp only [nullablePtrOfAddr, hne, ↓reduceDIte, Option.some.injEq] at hq
      subst hq; rw [bv64_add_ofNat_toNat p.addr hsum]; omega
@[expose] public def sliceCell (a : BitVec 64) (s : SliceVal) : Mem 64 → Prop :=
  cell64 a s.dataAddr ⋆ cell64 (a + 8#64) s.len ⋆ cell64 (a + 16#64) s.cap
public theorem loadHare_sliceCell {a : BitVec 64} {s : SliceVal} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (sliceCell a s ⋆ R) m) : loadHare m (.slice .u8) a = some s := by
  dsimp only [sliceCell] at hm
  have hd : loadVal m i64 a = some s.dataAddr :=
    loadVal_cell64 (R := cell64 (a + 8#64) s.len ⋆ cell64 (a + 16#64) s.cap ⋆ R) (by fperm hm)
  have hl : loadVal m i64 (a + 8#64) = some s.len :=
    loadVal_cell64 (R := cell64 a s.dataAddr ⋆ cell64 (a + 16#64) s.cap ⋆ R) (by fperm hm)
  have hc : loadVal m i64 (a + 16#64) = some s.cap :=
    loadVal_cell64 (R := cell64 a s.dataAddr ⋆ cell64 (a + 8#64) s.len ⋆ R) (by fperm hm)
  dsimp only [loadHare]; rw [hd, hl, hc]; dsimp only [Option.bind, Option.map]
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
  | cons _ rest ih =>
      rcases vs with ⟨s, vs'⟩
      have halign : (if false = true then 24 * k else
          Frontend.Hare.alignUp (24 * k) (HareTy.slice .u8).align) = 24 * k := by
        rw [ite_eq_right Bool.false_ne_true, show (HareTy.slice .u8).align = 8 from rfl]
        dsimp only [Frontend.Hare.alignUp]; rw [ite_eq_right (show ¬ 8 ≤ 1 by decide)]; co
      have hmC : (sliceCell (base + BitVec.ofNat 64 (24 * k)) s ⋆
          (sliceStructAt (base + BitVec.ofNat 64 (24 * k) + 24#64) rest vs' ⋆ R)) m := by
        change ((sliceCell _ s ⋆ sliceStructAt _ rest vs') ⋆ R) m at hm
        rwa [sep_assoc] at hm
      have hadd : base + BitVec.ofNat 64 (24 * k) + 24#64 =
          base + BitVec.ofNat 64 (24 * (k + 1)) := by
        rw [BitVec.add_assoc]; congr 1
        change BitVec.ofNat 64 (24 * k) + BitVec.ofNat 64 24 = BitVec.ofNat 64 (24 * (k + 1))
        rw [← BitVec.ofNat_add, show 24 * k + 24 = 24 * (k + 1) by co]
      have hrec := ih (k + 1) vs' (R := sliceCell (base + BitVec.ofNat 64 (24 * k)) s ⋆ R)
        (by rw [← hadd]; fperm hmC)
      dsimp only [loadStruct, sliceFieldsNames]
      rw [halign, loadHare_sliceCell hmC, Option.bind_some,
        show 24 * k + (HareTy.slice .u8).byteSize = 24 * (k + 1) by
          change 24 * k + 24 = 24 * (k + 1); co,
        hrec, Option.map_some]
public theorem loadHare_slicesReq {m : Mem 64} {name : String} {names : List String}
    {base : BitVec 64} {vs : HVal (slicesReqTy name names)} {R : Mem 64 → Prop}
    (hm : (sliceStructAt base names vs ⋆ R) m) :
    loadHare m (slicesReqTy name names) base = some vs :=
  loadStruct_slices_aux m names base 0 vs (by rwa [Nat.mul_zero, BitVec.add_zero])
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
private theorem hareTy_u8_stride : (HareTy.u8.stride : BitVec 64) = 1#64 := rfl
public theorem hareForLoop_wp {ret} {bound : BitVec 64}
    {step : HVal .size → HExpr HVal Frontend.Hare.Label FnSpec ret .void}
    {Inv : Nat → Mem 64 → Prop} {ds : List DeferWp} {Q : HPost .void} {PR : HPost ret}
    {A : HAbortPost} {m : Mem 64} (hInit : Inv 0 m)
    (hBody : ∀ (k : Nat), k < bound.toNat → ∀ (m' : Mem 64) (P : HPost .void),
      Inv k m' → (∀ m'', Inv (k + 1) m'' → P () m'') → (step (BitVec.ofNat 64 k)).Wp ds P PR A m')
    (hQ : ∀ m', Inv bound.toNat m' → Q () m') :
    (hareForLoop bound step).Wp ds Q PR A m := by
  unfold hareForLoop; dsimp only [Frontend.Hare.Expr.Wp]
  intro LInv hStep; have hInd : ∀ rem k (m' : Mem 64), k + rem = bound.toNat → Inv k m' →
      LInv (BitVec.ofNat 64 k) m' := by
    intro rem; induction rem with
    | zero =>
        intro k m' hk hm'; apply hStep (BitVec.ofNat 64 k) m'
        have hkEq : k = bound.toNat := (by omega); have hkLt : k < 2 ^ 64 := hkEq ▸ bound.isLt
        have hlt : (BitVec.ofNat 64 k).ult bound = false := by
          rw [Bool.eq_false_iff, ne_eq, BitVec.ult_iff_toNat_lt, bv64_ofNat_toNat hkLt]; omega
        dsimp only [BinOp.wp, HareCmp.evalBits, IntTy.isSigned]; rw [hlt]
        refine ⟨fun h => Bool.noConfusion h, fun _ => ?_⟩
        rw [Nat.sub_self, unwind_nil]; exact hQ m' (hkEq ▸ hm')
    | succ rem ih =>
        intro k m' hk hm'; apply hStep (BitVec.ofNat 64 k) m'
        have hkLtNat : k < bound.toNat := by omega
        have hkLt : k < 2 ^ 64 := Nat.lt_trans hkLtNat bound.isLt
        have hlt : (BitVec.ofNat 64 k).ult bound = true := by
          rw [BitVec.ult_iff_toNat_lt, bv64_ofNat_toNat hkLt]; exact hkLtNat
        dsimp only [BinOp.wp, HareCmp.evalBits, IntTy.isSigned]; rw [hlt]
        refine ⟨fun _ => ?_, fun h => Bool.noConfusion h⟩
        refine hBody k hkLtNat m' _ hm' fun m'' hm'' => ?_; rw [Nat.sub_self, unwind_nil]
        rw [show BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) from by
          apply BitVec.eq_of_toNat_eq; have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
          rw [BitVec.toNat_add, bv64_ofNat_toNat hkLt, h1, bv64_ofNat_toNat (by omega),
            Nat.mod_eq_of_lt (by omega : k + 1 < 2 ^ 64)]]; exact ih (k + 1) m'' (by omega) hm''
  exact hInd bound.toNat 0 m (Nat.zero_add _) hInit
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
    (by rw [List.length_append, hp, List.length_take_of_le (by omega : k ≤ mid.length)]) ho,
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
  exact ⟨p, v.toBitVec, hsp, by
    rw [hix, hareTy_u8_stride, BitVec.mul_one]; exact hload, hP⟩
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
  exact ⟨p, hdp, by rw [hix, hareTy_u8_stride, BitVec.mul_one]; exact hok, by
    rw [hix, hareTy_u8_stride, BitVec.mul_one]; exact hP _ (hpAddr ▸ hm1)⟩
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
    (Eq ((List.replicate k 0 ++ bs.drop k).At s.dataAddr) ⋆ R) m')
    (by rw [List.replicate_zero, List.drop_zero, List.nil_append]; exact hm) ?_ hQ
  intro k hk m' P hm' hP; have hnl := n.isLt; have hsl := hv.1
  have hidxNat : (BitVec.ofNat 64 k).toNat = k := bv64_ofNat_toNat (by omega)
  have hsLt : (BitVec.ofNat 64 k).toNat < s.len.toNat := by omega
  dsimp only [Frontend.Hare.Expr.Wp]; simp only [hsLt, ↓reduceIte]
  exact slice_u8_store_step 0 hv
    (by rw [List.length_append, List.length_replicate, List.length_drop]; omega) hidxNat
    (by omega) hm'
    (by rw [list_set_take_prefix (List.replicate k (0 : UInt8)) bs k 0 List.length_replicate
      (by omega), rep_snoc 0 k]) hP
@[expose] public def hareCopyExpr {V L F ret} (dst src : V (.slice .u8))
    (dOff sOff len : V .size) : HExpr V L F ret .void :=
  hareForLoop len fun iv =>
    .let_ (.sliceIndex (.var src) (.binop (.add .size) (.var sOff) (.var iv))) fun b =>
      .sliceStore (.var dst) (.binop (.add .size) (.var dOff) (.var iv)) (.var b)
local fc_recipe! hvmem :=
  "repeat (first | assumption | exact List.mem_cons_self | refine List.mem_cons_of_mem _ ?_)"
local fc_recipe! hare_wf := "
  repeat (first
    | exact .const (t := .void) () | exact .const _ | exact .var (by frecipe hvmem)
    | refine hareForLoop_wf (by frecipe hvmem) _ _ (fun _ _ _ _ _ _ => ?_)
    | refine .let_ ?_ (fun _ _ => ?_) | refine .sliceIndex ?_ ?_ | refine .sliceStore ?_ ?_ ?_
    | refine .binop _ ?_ ?_ | refine .cast _ ?_)"
public theorem hareCopyExpr_wf {V₁ V₂ L₁ L₂ F₁ F₂} {ret : HareTy} {Gv : VarCtx V₁ V₂}
    {Gl : LblCtx L₁ L₂} {Gf : FnCtx F₁ F₂} {dst₁ src₁ : V₁ (.slice .u8)}
    {dst₂ src₂ : V₂ (.slice .u8)} {dOff₁ sOff₁ len₁ : V₁ .size} {dOff₂ sOff₂ len₂ : V₂ .size}
    (hd : ⟨.slice .u8, (dst₁, dst₂)⟩ ∈ Gv) (hs : ⟨.slice .u8, (src₁, src₂)⟩ ∈ Gv)
    (hdO : ⟨.size, (dOff₁, dOff₂)⟩ ∈ Gv) (hsO : ⟨.size, (sOff₁, sOff₂)⟩ ∈ Gv)
    (hl : ⟨.size, (len₁, len₂)⟩ ∈ Gv) :
    Frontend.Hare.Expr.Wf Gv Gl Gf (hareCopyExpr (ret := ret) dst₁ src₁ dOff₁ sOff₁ len₁)
      (hareCopyExpr (ret := ret) dst₂ src₂ dOff₂ sOff₂ len₂) := by
  dsimp only [hareCopyExpr]; frecipe hare_wf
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
      ⋆ R) m')
    (by rw [List.take_zero, List.append_nil, Nat.add_zero, List.take_append_drop]; exact hm) ?_ hQ
  intro k hk m' P hm' hP; have hdl := hdv.1; have hsl := hsv.1
  have hsIdxNat : (sOff + BitVec.ofNat 64 k).toNat = sOff.toNat + k :=
    bv64_add_ofNat_toNat _ (by co)
  have hdIdxNat : (dOff + BitVec.ofNat 64 k).toNat = dOff.toNat + k :=
    bv64_add_ofNat_toNat _ (by co)
  have hsLt : (sOff + BitVec.ofNat 64 k).toNat < src.len.toNat := by rw [hsIdxNat, ← hsl]; co
  have hdLt : (dOff + BitVec.ofNat 64 k).toNat < dst.len.toNat := by rw [hdIdxNat, ← hdl]; co
  dsimp only [Frontend.Hare.Expr.Wp, BinOp.wp]; simp only [hsLt, hdLt, ↓reduceIte]
  have htkS : ((srcBs.drop sOff.toNat).take k).length = k :=
    List.length_take_of_le (by rw [List.length_drop]; co)
  have htkD : (dstBs.take dOff.toNat).length = dOff.toNat := List.length_take_of_le (by co)
  refine slice_u8_load_step srcBs[sOff.toNat + k] hsv hsIdxNat (by co) rfl (R := Eq
      ((dstBs.take dOff.toNat ++ (srcBs.drop sOff.toNat).take k ++ dstBs.drop
        (dOff.toNat + k)).At dst.dataAddr) ⋆ R) (by fperm hm') ?_
  have hcurL : (dstBs.take dOff.toNat ++ (srcBs.drop sOff.toNat).take k ++ dstBs.drop
      (dOff.toNat + k)).length = dstBs.length := by
    rw [List.length_append, List.length_append, htkS, htkD, List.length_drop]; co
  have hset : (dstBs.take dOff.toNat ++ (srcBs.drop sOff.toNat).take k ++
      dstBs.drop (dOff.toNat + k)).set (dOff.toNat + k) (srcBs[sOff.toNat + k]'(by co)) =
      dstBs.take dOff.toNat ++ (srcBs.drop sOff.toNat).take (k + 1) ++
      dstBs.drop (dOff.toNat + (k + 1)) := by
    rw [← List.getElem_drop (i := sOff.toNat) (j := k) (xs := srcBs)]
    exact list_set_take_mid _ (srcBs.drop sOff.toNat) dstBs dOff.toNat k htkD
      (by rw [List.length_drop]; co) (by co)
  exact slice_u8_store_step (srcBs[sOff.toNat + k]'(by co))
    (R := Eq (srcBs.At src.dataAddr) ⋆ R) hdv hcurL hdIdxNat (by co)
    (by fperm hm') hset fun _ hm'' => hP _ (by fperm hm'')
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
  | nil =>
      exact hQ m (by
        rw [List.length_nil, Nat.add_zero, List.append_nil, List.take_append_drop]; exact hm)
  | cons y rest ih =>
      have hdl := hdv.1; rw [List.length_cons] at hfit
      have hof : (BitVec.ofNat 64 off).toNat = off := bv64_ofNat_toNat (by omega)
      have hlt : (BitVec.ofNat 64 off).toNat < dst.len.toNat := by rw [hof]; omega
      dsimp only [hareStoreConstExpr, Frontend.Hare.Expr.Wp]; simp only [hlt, ↓reduceIte]
      exact slice_u8_store_step y hdv rfl hof (by omega) hm rfl fun _ hm1 =>
        ih (dstBs := dstBs.set off y) (sliceValid_congr hdv (List.length_set ..).symm)
          (by rw [List.length_set]; omega) hm1 fun m' hm' => by
        apply hQ m'; have hofLt : off < dstBs.length := by omega
        rw [show (dstBs.set off y).take (off + 1) ++ rest ++
              (dstBs.set off y).drop (off + 1 + rest.length) =
            dstBs.take off ++ (y :: rest) ++ dstBs.drop (off + (y :: rest).length) by
          rw [List.take_succ_eq_append_getElem (by rw [List.length_set]; omega),
            List.take_set_of_le (by omega), List.getElem_set_self (by rw [List.length_set]; omega),
            List.drop_set_of_lt (by omega),
            show off + 1 + rest.length = off + (y :: rest).length by rw [List.length_cons]; omega]
          simp only [List.append_assoc, List.cons_append, List.nil_append]] at hm'
        exact hm'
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
      (hareWriteU64BEExpr (ret := ret) dst₂ off₂ v₂) := by
  dsimp only [hareWriteU64BEExpr]; frecipe hare_wf
private theorem u64ToBEBytes_len (n : Nat) : (u64ToBEBytes n).length = 8 := rfl
private theorem st_toLEBytes_len (st : State) : st.toLEBytes.length = 32 := rfl
private theorem st_toBEBytes_len (st : State) : st.toBEBytes.length = 32 := rfl
private theorem u64BEByte_shr_eq (v : BitVec 64) (k : Nat) (hk : k < 8) :
    evalIntCast .size .u8 (evalShrExact .size v (8 * (7 - k))) =
      (u64ToBEBytes v.toNat)[k]!.toBitVec := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (evalIntCast .size .u8 (evalShrExact .size v (8 * (7 - k)))).toNat =
      (v.toNat / 2 ^ (8 * (7 - k))) % 256 := by
    change (BitVec.setWidth 8 (v >>> (8 * (7 - k)))).toNat = _
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rw [h1]; generalize v.toNat = n; clearexcept [hk]
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (try rw [Nat.sub_self, Nat.mul_zero, Nat.pow_zero, Nat.div_one]) <;>
    exact (Nat.mod_eq_of_lt (Nat.mod_lt _ (show 0 < 256 by decide))).symm
public theorem hareWriteU64BEExpr_wp {ret} {dst : SliceVal} {off v : BitVec 64} {dstBs : List UInt8}
    {R : Mem 64 → Prop} {ds : List DeferWp} {Q : HPost .void} {PR : HPost ret} {A : HAbortPost}
    {m : Mem 64} (hdv : SliceValid dst dstBs.length) (hfit : off.toNat + 8 ≤ dstBs.length)
    (hm : (Eq (dstBs.At dst.dataAddr) ⋆ R) m) (hQ : ∀ m',
      (Eq ((dstBs.take off.toNat ++ u64ToBEBytes v.toNat ++ dstBs.drop
        (off.toNat + 8)).At dst.dataAddr) ⋆ R) m' → Q () m') :
    (hareWriteU64BEExpr dst off v).Wp ds Q PR A m := by
  unfold hareWriteU64BEExpr; dsimp only [Frontend.Hare.Expr.Wp]
  refine hareForLoop_wp (bound := 8#64) (Inv := fun k m' =>
    (Eq ((dstBs.take off.toNat ++ (u64ToBEBytes v.toNat).take k ++ dstBs.drop
      (off.toNat + k)).At dst.dataAddr) ⋆ R) m')
    (by rw [List.take_zero, List.append_nil, Nat.add_zero, List.take_append_drop]; exact hm) ?_
    (fun m' hm' => hQ m' (by
      rw [show (8#64 : BitVec 64).toNat = 8 from rfl,
        List.take_of_length_le (Nat.le_of_eq (u64ToBEBytes_len _))] at hm'; exact hm'))
  intro k hk m' P hm' hP; have h8lt : k < 8 := hk; have hdl := hdv.1
  have hshNat : (8#64 * (7#64 - BitVec.ofNat 64 k)).toNat = 8 * (7 - k) := by
    have h7 : BitVec.ofNat 64 k ≤ 7#64 := by
      rw [BitVec.le_def, bv64_ofNat_toNat (by co)]; exact Nat.le_of_lt_succ h8lt
    rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl, BitVec.toNat_sub_of_le h7,
      show (7#64 : BitVec 64).toNat = 7 from rfl, bv64_ofNat_toNat (by co),
      Nat.mod_eq_of_lt (by co)]
  have hofNat : (off + BitVec.ofNat 64 k).toNat = off.toNat + k := bv64_add_ofNat_toNat off (by co)
  have hdvLt : (off + BitVec.ofNat 64 k).toNat < dst.len.toNat := by rw [hofNat, ← hdl]; co
  dsimp only [Frontend.Hare.Expr.Wp, BinOp.wp, CastOp.wp, shrWp, IntTy.isSigned, IntTy.width]
  simp only [hdvLt, ↓reduceIte, Bool.false_eq_true]; intro r hr
  rw [show r = evalShrExact .size v (8 * (7 - k)) from by
    rw [← hshNat]; exact hr (by rw [hshNat]; co), u64BEByte_shr_eq v k h8lt]
  have htkB : ((u64ToBEBytes v.toNat).take k).length = k :=
    List.length_take_of_le (by rw [u64ToBEBytes_len]; co)
  have htkD : (dstBs.take off.toNat).length = off.toNat := List.length_take_of_le (by co)
  have hkLt : k < (u64ToBEBytes v.toNat).length := by rw [u64ToBEBytes_len]; exact h8lt
  have hcurL : (dstBs.take off.toNat ++ (u64ToBEBytes v.toNat).take k ++ dstBs.drop
      (off.toNat + k)).length = dstBs.length := by
    rw [List.length_append, List.length_append, htkD, htkB, List.length_drop]; co
  have hset : (dstBs.take off.toNat ++ (u64ToBEBytes v.toNat).take k ++ dstBs.drop
      (off.toNat + k)).set (off.toNat + k) (u64ToBEBytes v.toNat)[k]! =
      dstBs.take off.toNat ++ (u64ToBEBytes v.toNat).take (k + 1) ++
        dstBs.drop (off.toNat + (k + 1)) := by
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hkLt, Option.getD_some]
    exact list_set_take_mid _ (u64ToBEBytes v.toNat) dstBs off.toNat k htkD hkLt (by co)
  exact slice_u8_store_step _ hdv hcurL hofNat (by co) hm' hset hP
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
      (hareLe32ToBe4Expr (ret := ret) dst₂ src₂) := by
  dsimp only [hareLe32ToBe4Expr]; frecipe hare_wf
private theorem state_word_be_get (st : State) (k j : Nat) (hk : k < 8) (hj : j < 4) :
    st.toLEBytes[4 * k + (3 - j)]! = st.toBEBytes[4 * k + j]! := by
  have hk8 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by co
  have hj4 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by co
  rcases st with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  rcases hk8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hj4 with rfl | rfl | rfl | rfl <;> rfl
public theorem hareLe32ToBe4Expr_wp {ret} {dst src : SliceVal} {dstBs srcTail : List UInt8}
    {st : State} {R : Mem 64 → Prop} {ds : List DeferWp} {Q : HPost .void} {PR : HPost ret}
    {A : HAbortPost} {m : Mem 64} (hdv : SliceValid dst dstBs.length)
    (hsv : SliceValid src (32 + srcTail.length)) (hdB : 32 ≤ dstBs.length)
    (hm : (Eq (dstBs.At dst.dataAddr) ⋆ Eq ((st.toLEBytes ++ srcTail).At src.dataAddr) ⋆ R) m)
    (hQ : ∀ m', (Eq ((st.toBEBytes ++ dstBs.drop 32).At dst.dataAddr) ⋆ Eq
        ((st.toLEBytes ++ srcTail).At src.dataAddr) ⋆ R) m' → Q () m') :
    (hareLe32ToBe4Expr dst src).Wp ds Q PR A m := by
  have hstLeL : st.toLEBytes.length = 32 := st_toLEBytes_len st
  have hstBeL : st.toBEBytes.length = 32 := st_toBEBytes_len st
  unfold hareLe32ToBe4Expr; dsimp only [Frontend.Hare.Expr.Wp]
  have hstTake32 : st.toBEBytes.take 32 = st.toBEBytes := List.take_of_length_le (by co)
  refine hareForLoop_wp (bound := 8#64) (Inv := fun k m' =>
    (Eq ((st.toBEBytes.take (4 * k) ++ dstBs.drop (4 * k)).At dst.dataAddr) ⋆ Eq
      ((st.toLEBytes ++ srcTail).At src.dataAddr) ⋆ R) m')
    (by rw [Nat.mul_zero, List.take_zero, List.nil_append, List.drop_zero]; exact hm) ?_
    (fun m' hm' => hQ m' (by
      rw [show 4 * (8#64 : BitVec 64).toNat = 32 from rfl, hstTake32] at hm'; exact hm'))
  intro k hk m' P hm' hP; have hk8 : k < 8 := hk
  dsimp only [Frontend.Hare.Expr.Wp]
  refine hareForLoop_wp (bound := 4#64) (Inv := fun j mj =>
    (Eq ((st.toBEBytes.take (4 * k + j) ++ dstBs.drop (4 * k + j)).At dst.dataAddr) ⋆ Eq
      ((st.toLEBytes ++ srcTail).At src.dataAddr) ⋆ R) mj)
    (by rw [Nat.add_zero]; exact hm') ?_
    (fun m'' hm'' => hP _ (by
      rw [show (4#64 : BitVec 64).toNat = 4 from rfl, show 4 * k + 4 = 4 * (k + 1) by co] at hm''
      exact hm''))
  intro j hj mj Pj hmj hPj; have hj4 : j < 4 := hj
  have hdl := hdv.1; have hsl := hsv.1
  have h4n : (4#64 : BitVec 64).toNat = 4 := rfl; have h3n : (3#64 : BitVec 64).toNat = 3 := rfl
  have h4k : (BitVec.ofNat 64 k * 4#64).toNat = 4 * k := by
    rw [BitVec.toNat_mul, bv64_ofNat_toNat (by co), h4n, Nat.mod_eq_of_lt (by co)]; co
  have hsNat : (BitVec.ofNat 64 k * 4#64 + (3#64 - BitVec.ofNat 64 j)).toNat = 4 * k + (3 - j) := by
    have hj3 : BitVec.ofNat 64 j ≤ 3#64 := by rw [BitVec.le_def, bv64_ofNat_toNat (by co), h3n]; co
    rw [BitVec.toNat_add, h4k, BitVec.toNat_sub_of_le hj3, h3n, bv64_ofNat_toNat (by co),
      Nat.mod_eq_of_lt (by co)]
  have hdNat : (BitVec.ofNat 64 k * 4#64 + BitVec.ofNat 64 j).toNat = 4 * k + j := by
    rw [BitVec.toNat_add, h4k, bv64_ofNat_toNat (by co), Nat.mod_eq_of_lt (by co)]
  have hsLt : (BitVec.ofNat 64 k * 4#64 + (3#64 - BitVec.ofNat 64 j)).toNat < src.len.toNat := by
    rw [hsNat, ← hsl]; co
  dsimp only [Frontend.Hare.Expr.Wp, BinOp.wp]; simp only [hsLt, ↓reduceIte]; have hgetSrc :
      (st.toLEBytes ++ srcTail)[4 * k + (3 - j)]'(by rw [List.length_append, hstLeL]; co) =
      st.toBEBytes[4 * k + j]! := by
    rw [List.getElem_append_left (by co), ← state_word_be_get st k j hk8 hj4,
      List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by co), Option.getD_some]
  refine slice_u8_load_step st.toBEBytes[4 * k + j]!
    (sliceValid_congr hsv (by rw [List.length_append, hstLeL])) hsNat
    (by rw [List.length_append, hstLeL]; co) hgetSrc (R := Eq
      ((st.toBEBytes.take (4 * k + j) ++ dstBs.drop (4 * k + j)).At dst.dataAddr) ⋆ R)
    (by fperm hmj) ?_
  have hdLt : (BitVec.ofNat 64 k * 4#64 + BitVec.ofNat 64 j).toNat < dst.len.toNat := by
    rw [hdNat, ← hdl]; co
  simp only [hdLt, ↓reduceIte]
  have htkB : (st.toBEBytes.take (4 * k + j)).length = 4 * k + j := List.length_take_of_le (by co)
  have hcurL : (st.toBEBytes.take (4 * k + j) ++ dstBs.drop (4 * k + j)).length = dstBs.length := by
    rw [List.length_append, htkB, List.length_drop]; co
  have hkjLt : 4 * k + j < st.toBEBytes.length := by co
  have hset : (st.toBEBytes.take (4 * k + j) ++ dstBs.drop (4 * k + j)).set (4 * k + j)
      st.toBEBytes[4 * k + j]! =
      st.toBEBytes.take (4 * k + (j + 1)) ++ dstBs.drop (4 * k + (j + 1)) := by
    rw [list_set_take_prefix _ dstBs (4 * k + j) st.toBEBytes[4 * k + j]!
        (List.length_take_of_le (by co)) (by co),
      List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hkjLt, Option.getD_some,
      ← List.take_succ_eq_append_getElem hkjLt, show 4 * k + j + 1 = 4 * k + (j + 1) by co]
  exact slice_u8_store_step st.toBEBytes[4 * k + j]!
    (R := Eq ((st.toLEBytes ++ srcTail).At src.dataAddr) ⋆ R) hdv hcurL hdNat (by co)
    (by fperm hmj) hset fun _ hm'' => hPj _ (by fperm hm'')
end LeanQbe.T.Examples.HareCrypto
