/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpCanon
public import LeanQbe.T.Std.Alloc.Growable.Proofs.Cert
public import LeanQbe.T.Examples.LeanKernel.Runtime.Cert
public import LeanQbe.T.Examples.LeanKernel.Env.CertSegs
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.DispatchWpCert
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Fast `List.Sublist`-Based `ModuleOk` -> `sfCanonΓL1` Embedding Bridge (`SingleFile/FullWpEmbed`)

Architecture-free (`0` ISA imports, `0` `Core.Cert` imports, `<= std3`, `0` `sorry`, `0`
`maxHeartbeats`) embedding bridge lifting closed acyclic whole-module certificates directly into
`foldFnEnv` / `sfCanonΓL1 lkSfRtLiveMod ro` (and automatically into `sfCanonΓL1 lkSfRtLiveSwarMod`
via `foldFnEnv_rtLive_le_swar`!) **WITHOUT** reifying all 554 functions of `lkSfRtLiveMod`:

1. **`wp_callsOk_noExit_conseq`**: callee-scoped exit-erasing consequence rule for `Func.wp` when
   `exits = []` (no `EnvXFree ΓM` required!).
2. **`sublist_prefix_of_nodup`**: pure list theorem showing `pre₁ <+ pre₂` whenever
   `pre₁ ++ x :: post₁ <+ pre₂ ++ x :: post₂` and `(pre₂ ++ x :: post₂).map nm` is `Nodup`.
3. **`foldFnEnv_embeds_moduleOk_sublist`**: embeds ANY closed `ModuleOk ΓM M` (`M.externs = []`,
   `M.exits = []`, `M.fns <+ fns`) directly into `foldFnEnv ro Ψ Γ₀ fns` in `O(0)` kernel work!
4. **`moduleOk_filter_of_closed`**: restricts any closed `ModuleOk ΓM M` to any call-closed
   filtered sublist `M.fns.filter keep` (so `List.Sublist.filter` lifts directly into
   `lkSfRtLive_fns = lkSfRtCoreEnv_fns.filter (fun f => lkSfRtLiveNames.contains f.name)`!).
5. **`foldFnEnv_has_of_single_callsOk`**: single-function incremental step rule for adding
   individual Layer-1/1b/3a/3b WPs (`SingleFile/Decode`, `SingleFile/Kernel`, `Env/AddDecl`)
   into `foldFnEnv` using per-function `callsOk` (`~5 ms` per function!).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpEmbed

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Proofs.Cert
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.Cert
open LeanQbe.T.Examples.LeanKernel.Core.Name
open LeanQbe.T.Examples.LeanKernel.Core.Level
open LeanQbe.T.Examples.LeanKernel.Core.Expr
open LeanQbe.T.Examples.LeanKernel.Core.ExprEq
open LeanQbe.T.Examples.LeanKernel.Core.Abstract
open LeanQbe.T.Examples.LeanKernel.Env.CertSegs
open LeanQbe.T.Examples.LeanKernel.Accel.Hook
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.DispatchWp
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.DispatchWpCert
open LeanQbe.T.Examples.LeanKernel.SingleFile.Decode
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpCanon

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.FullWpEmbed leaked arch imports: {arch.toList}"

/-! ## 1. Exit-Erasing Callee-Scoped Consequence & `Sublist` Prefix Theorem -/

mutual
private theorem wp_callsOk_noExit_aux {Γ₁ Γ₂ : Env} {allowed : List SigEntry} {rs : List Ty}
    (hΓ : ∀ g a b, (g, a, b) ∈ allowed →
      ∀ xs m P E, Γ₁ g a b xs m P E → Γ₂ g a b xs m P (fun _ _ _ _ => False)) :
    ∀ {G : Ctx Val (fun _ => Unit)} {D : Ctx Cont (fun _ => Unit)}
      {e₁ : Expr Val Cont rs} {e₂ : Expr (fun _ => Unit) (fun _ => Unit) rs},
      Wf G D e₁ e₂ → e₂.callsOk allowed [] →
      ∀ {Q : Post rs} {E : XPost} (m : Mem 64),
        wp Γ₁ Q E e₁ m → wp Γ₂ Q (fun _ _ _ _ => False) e₁ m := by
  intro G D e₁ e₂ hwf hc
  cases hwf with
  | let_ _ hk =>
    intro Q E m h
    exact Op.wp_mono (fun r => wp_callsOk_noExit_aux hΓ (hk r (Tup.units _)) hc m) h
  | roAddr _ _ | fnAddr _ _ | callInd _ _ _ => intro _ _ _ h; exact False.elim h
  | load _ _ hk =>
    intro Q E m ⟨v, hv, h⟩
    exact ⟨v, hv, wp_callsOk_noExit_aux hΓ (hk v ()) hc m h⟩
  | store _ _ hk =>
    intro Q E m ⟨hok, h⟩
    exact ⟨hok, wp_callsOk_noExit_aux hΓ hk hc _ h⟩
  | call f _ hk =>
    intro Q E m ⟨P, Ex, hG, hP, _⟩
    exact ⟨P, fun _ _ _ _ => False, hΓ f _ _ hc.1 _ m P Ex hG,
      fun r m' hr => wp_callsOk_noExit_aux hΓ (hk r (Tup.units _)) hc.2 m' (hP r m' hr),
      fun _ _ _ _ hf => False.elim hf⟩
  | callTable tbl _ _ hk =>
    intro Q E m ⟨f, hget, P, Ex, hG, hP, _⟩
    exact ⟨f, hget, P, fun _ _ _ _ => False,
      hΓ f _ _ (hc.1 f (List.mem_of_getElem? hget)) _ m P Ex hG,
      fun r m' hr => wp_callsOk_noExit_aux hΓ (hk r (Tup.units _)) hc.2 m' (hP r m' hr),
      fun _ _ _ _ hf => False.elim hf⟩
  | @stackalloc _ _ _ _ _ _ _ k₁ _ hbody hk =>
    intro Q E m ⟨hok, h⟩
    refine ⟨hok, fun p bs hal hlen m_all hm done hdone => ?_⟩
    have hdone0 : ∀ res m_out,
        (∃ m', (Eq m' ⋆ region p _) m_out ∧ wp Γ₁ Q E (k₁ res) m') → done res m_out :=
      fun res m_out ⟨m', hm', hkr⟩ =>
        hdone res m_out ⟨m', hm', wp_callsOk_noExit_aux hΓ (hk res (Tup.units _)) hc.2 m' hkr⟩
    have hsub := wp_callsOk_noExit_aux hΓ (hbody p () done ()) hc.1 m_all
      (h p bs hal hlen m_all hm done hdone0)
    exact wp_mono (fun _ _ hr => hr) (fun _ _ _ _ hf => False.elim hf) _ m_all hsub
  | jnz _ ht he =>
    intro Q E m ⟨h1, h2⟩
    exact ⟨fun c => wp_callsOk_noExit_aux hΓ ht hc.1 m (h1 c),
      fun c => wp_callsOk_noExit_aux hΓ he hc.2 m (h2 c)⟩
  | jump _ _ | ret _ | hlt => intro _ _ _ h; exact h
  | exit _ _ => cases hc
  | group hbs hk =>
    intro Q E m h Js hcl
    exact wp_callsOk_noExit_aux hΓ (hk Js (Tup.units _)) hc.2 m
      (h Js (closed_callsOk_noExit_aux hΓ (hbs Js (Tup.units _)) hc.1 hcl))

private theorem closed_callsOk_noExit_aux {Γ₁ Γ₂ : Env} {allowed : List SigEntry} {rs : List Ty}
    (hΓ : ∀ g a b, (g, a, b) ∈ allowed →
      ∀ xs m P E, Γ₁ g a b xs m P E → Γ₂ g a b xs m P (fun _ _ _ _ => False)) :
    ∀ {G : Ctx Val (fun _ => Unit)} {D : Ctx Cont (fun _ => Unit)}
      {sig : List (List Ty)}
      {bs₁ : Blocks Val Cont rs sig} {bs₂ : Blocks (fun _ => Unit) (fun _ => Unit) rs sig},
      WfB G D bs₁ bs₂ → bs₂.callsOk allowed [] →
      ∀ {Q : Post rs} {E : XPost} {Js : Tup Cont sig},
        Closed Γ₂ Q (fun _ _ _ _ => False) bs₁ Js → Closed Γ₁ Q E bs₁ Js := by
  intro G D sig bs₁ bs₂ hwfb hcb Q E Js hcl
  cases hwfb with
  | nil => trivial
  | cons hb hbs =>
    exact ⟨fun xs m hwp =>
        hcl.1 xs m (wp_callsOk_noExit_aux hΓ (hb xs (Tup.units _)) hcb.1 m hwp),
      closed_callsOk_noExit_aux hΓ hbs hcb.2 hcl.2⟩
end

private theorem sublist_prefix_of_nodup {α : Type _} {nm : α → Sym}
    {pre₁ post₁ pre₂ post₂ : List α} {x : α}
    (hnd : ((pre₂ ++ x :: post₂).map nm).Nodup)
    (hsub : List.Sublist (pre₁ ++ x :: post₁) (pre₂ ++ x :: post₂)) :
    List.Sublist pre₁ pre₂ := by
  obtain ⟨l₁, l₂, heq, hsub₁, hsub₂⟩ := List.sublist_append_iff.mp hsub
  have hndApp : (pre₂.map nm ++ nm x :: post₂.map nm).Nodup := by
    simpa [List.map_append] using hnd
  have hxNotPre : nm x ∉ pre₂.map nm := fun hm =>
    (List.nodup_append.mp hndApp).2.2 (nm x) hm (nm x) List.mem_cons_self rfl
  have hxNotL₁ : x ∉ l₁ := fun hm =>
    hxNotPre (List.mem_map_of_mem (hsub₁.subset hm))
  have hle : pre₁.length ≤ l₁.length := by
    refine Classical.byContradiction fun hlt => ?_
    have hgt : l₁.length < pre₁.length := Nat.lt_of_not_ge hlt
    have hhd : l₂[0]? = some (pre₁[l₁.length]'hgt) := by
      have hget := congrArg (fun l => l[l₁.length]?) heq
      rw [List.getElem?_append_left hgt, List.getElem?_eq_getElem hgt,
        List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hget
      exact hget.symm
    have hx_in_b : x ∈ l₂ := by
      rcases List.mem_append.mp (heq ▸ List.mem_append_right _ List.mem_cons_self) with ha | hb
      · exact absurd ha hxNotL₁
      · exact hb
    have hnd1 : ((pre₁ ++ x :: post₁).map nm).Nodup :=
      List.Nodup.sublist (hsub.map nm) hnd
    have hne : nm (pre₁[l₁.length]'hgt) ≠ nm x := fun heqNm => by
      have hnd1A : (pre₁.map nm ++ nm x :: post₁.map nm).Nodup := by
        simpa [List.map_append] using hnd1
      exact (List.nodup_append.mp hnd1A).2.2 _
        (List.mem_map_of_mem (List.getElem_mem hgt)) (nm x) List.mem_cons_self heqNm
    cases hsub₂ with
    | cons _ htl =>
      have hxPost : nm x ∈ post₂.map nm := List.mem_map_of_mem (htl.subset hx_in_b)
      exact (List.nodup_cons.mp (List.nodup_append.mp hndApp).2.1).1 hxPost
    | cons_cons _ htl =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hhd
      exact hne (congrArg nm hhd.symm)
  have hpreSubL1 : List.Sublist pre₁ l₁ := by
    have ht := congrArg (List.take pre₁.length) heq
    rw [List.take_left, List.take_append_of_le_length hle] at ht
    rw [ht]; exact List.take_sublist _ _
  exact hpreSubL1.trans hsub₁

private theorem list_sublist_filter {α : Type _} (p : α → Bool) :
    ∀ {l₁ l₂ : List α}, List.Sublist l₁ l₂ → List.Sublist (l₁.filter p) (l₂.filter p)
  | _, _, .slnil => .slnil
  | _, _, .cons a h => by
    simp only [List.filter_cons]
    split
    · exact .cons a (list_sublist_filter p h)
    · exact list_sublist_filter p h
  | _, _, .cons_cons a h => by
    simp only [List.filter_cons]
    split
    · exact .cons_cons a (list_sublist_filter p h)
    · exact list_sublist_filter p h

public section

/-- Callee-scoped exit-erasing consequence rule for `Func.wp` when `exits = []`. -/
theorem func_wp_callsOk_noExit_conseq {Γ₁ Γ₂ : Env} {allowed : List SigEntry} {fn : Fn}
    (hwf : fn.Wf) (hc : fn.callsOk allowed [])
    (hΓ : ∀ g a b, (g, a, b) ∈ allowed →
      ∀ xs m P E, Γ₁ g a b xs m P E → Γ₂ g a b xs m P (fun _ _ _ _ => False))
    {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs} {E : XPost}
    (hwp : Func.wp Γ₁ fn.body xs m Q E) :
    Func.wp Γ₂ fn.body xs m Q (fun _ _ _ _ => False) :=
  wp_callsOk_noExit_aux hΓ
    (hwf Val (fun _ => Unit) Cont (fun _ => Unit) xs (Tup.units fn.as)) hc m hwp

/-- **Zero-Overhead `List.Sublist` `ModuleOk` -> `foldFnEnv` Embedding (`<= std3`):**
embeds ANY closed acyclic `ModuleOk ΓM M` (`M.externs = []`, `M.exits = []`, `M.fns <+ fns`)
directly into `foldFnEnv ro Ψ Γ₀ fns` WITHOUT reifying or checking `callsOk` on `fns`! -/
theorem foldFnEnv_embeds_moduleOk_sublist {ro : RoState} {Ψ : CodeSpecEnv} {Γ₀ ΓM : Env}
    (hx0 : EnvXFree Γ₀) {fns : List Fn} {M : Module}
    (hnd : (fns.map Fn.name).Nodup)
    (hSub : List.Sublist M.fns fns)
    (hM : ModuleOk ΓM M) (hMExt : M.externs = []) (hMEx : M.exits = []) :
    ∀ f ∈ M.fns, ∀ xs m Q E E', ΓM f.name f.as f.rs xs m Q E →
      foldFnEnv ro Ψ Γ₀ fns f.name f.as f.rs xs m Q E' := by
  have hStrong : ∀ (k : Nat) (hk : k < M.fns.length),
      let f := M.fns[k]'hk
      ∀ xs m Q E E', ΓM f.name f.as f.rs xs m Q E →
        foldFnEnv ro Ψ Γ₀ fns f.name f.as f.rs xs m Q E' := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk f xs m Q E E' hΓM
      let preM := M.fns.take k
      let postM := M.fns.drop (k + 1)
      have hspM : M.fns = preM ++ f :: postM := by
        dsimp only [preM, postM, f]
        rw [← List.drop_eq_getElem_cons hk, List.take_append_drop]
      have hfFns : f ∈ fns := hSub.subset (hspM ▸ List.mem_append_right _ List.mem_cons_self)
      obtain ⟨pre, post, hsp⟩ := List.append_of_mem hfFns
      have hndSp : ((pre ++ f :: post).map Fn.name).Nodup := hsp ▸ hnd
      have hPreSub : List.Sublist preM pre :=
        sublist_prefix_of_nodup hndSp (by rw [← hspM, ← hsp]; exact hSub)
      have hndApp : (pre.map Fn.name ++ f.name :: post.map Fn.name).Nodup := by
        simpa [List.map_append] using hndSp
      have hnotPost : f.name ∉ post.map Fn.name :=
        (List.nodup_cons.mp (List.nodup_append.mp hndApp).2.1).1
      have hPreNotFPost : ∀ g ∈ pre.map Fn.name, g ∉ f.name :: post.map Fn.name := fun g hg hm =>
        (List.nodup_append.mp hndApp).2.2 g hg g hm rfl
      have hMf := hM.fnsOk preM f postM hspM
      have hcM : f.callsOk (preM.map Fn.sig) [] := by
        simpa [hMExt, hMEx] using hMf.2.1
      have hwpM : Func.wp ΓM f.body xs m Q E := hMf.2.2 xs m Q E hΓM
      have hwpPre : Func.wp (foldFnEnv ro Ψ Γ₀ pre) f.body xs m Q (fun _ _ _ _ => False) := by
        refine func_wp_callsOk_noExit_conseq hMf.1 hcM (fun g a b hmem x m' P' Ex hG => ?_) hwpM
        obtain ⟨fM, hfM, hsigM⟩ := List.mem_map.mp hmem
        rcases Prod.mk.inj hsigM with ⟨hnmM, habM⟩
        rcases Prod.mk.inj habM with ⟨haM, hbM⟩
        obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hfM
        have hjLt : j < k := by
          have hlenPre : preM.length = k := List.length_take_of_le (Nat.le_of_lt hk)
          omega
        have hjM : j < M.fns.length := Nat.lt_trans hjLt hk
        have hgetM : M.fns[j]'hjM = fM := by
          rw [← hget]; exact List.getElem_take.symm
        subst hnmM; subst haM; subst hbM
        have hRes := ih j hjLt hjM
        rw [hgetM] at hRes
        have hFull := hRes x m' P' Ex (fun _ _ _ _ => False) hG
        have hfM_pre : fM ∈ pre := hPreSub.subset hfM
        have hnin : fM.name ∉ (f :: post).map Fn.name :=
          hPreNotFPost fM.name (List.mem_map_of_mem hfM_pre)
        rw [hsp, foldFnEnv_append ro Ψ hx0, foldFnEnv_eq_of_not_mem hnin] at hFull
        exact hFull
      rw [hsp]
      exact foldFnEnv_intro_split hx0 hnotPost (func_wp_to_wpRoInd hwpPre)
  intro f hfM xs m Q E E' hΓM
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hfM
  exact hStrong k hk xs m Q E E' hΓM

/-- Restrict any closed `ModuleOk ΓM M` to a call-closed filtered sublist `M.fns.filter keep`. -/
theorem moduleOk_filter_of_closed {ΓM : Env} {M : Module} (keep : Fn → Bool)
    (hM : ModuleOk ΓM M) (hExt : M.externs = []) (_hEx : M.exits = [])
    (hClosed : ∀ pre f post, M.fns.filter keep = pre ++ f :: post →
      f.callsOk (pre.map Fn.sig) []) :
    ModuleOk ΓM { fns := M.fns.filter keep, externs := [], exits := [] } := by
  have hndF : ((M.fns.filter keep).map Fn.name).Nodup := by
    have hndM : (M.fns.map Fn.name).Nodup := by
      have h1 := hM.nodup
      simpa [Module.namesNodup, Module.names, hExt] using h1
    exact hndM.sublist (List.filter_sublist.map Fn.name)
  refine ⟨by simpa [Module.namesNodup, Module.names] using hndF, fun pre f post hsp => ?_⟩
  have hfMem : f ∈ M.fns :=
    (List.mem_filter.mp (hsp ▸ List.mem_append_right _ List.mem_cons_self)).1
  obtain ⟨preM, postM, hspM⟩ := List.append_of_mem hfMem
  have hMf := hM.fnsOk preM f postM hspM
  exact ⟨hMf.1, by simpa using hClosed pre f post hsp, hMf.2.2⟩

private theorem tableImpl_bot (Γ : Env) :
    ∀ fs : List Fn,
      TableImpl Γ fs (fs.map fun f => ⟨f.name, f.as, f.rs, fun _ _ _ _ => False, false⟩)
  | [] => trivial
  | _ :: fs => ⟨⟨⟨rfl, rfl, rfl⟩, fun _ _ _ _ hf => False.elim hf⟩, tableImpl_bot Γ fs⟩

mutual
private theorem expr_callsOk_mono {a₁ a₂ : List SigEntry} {ex₁ ex₂ : List Sym}
    (ha : ∀ s ∈ a₁, s ∈ a₂) (he : ∀ x ∈ ex₁, x ∈ ex₂) {rs : List Ty} :
    ∀ {e : Expr (fun _ => Unit) (fun _ => Unit) rs},
      e.callsOk a₁ ex₁ → e.callsOk a₂ ex₂
  | .let_ _ k, h => expr_callsOk_mono ha he (e := k (Tup.units _)) h
  | .roAddr _ k, h => expr_callsOk_mono ha he (e := k ()) h
  | .fnAddr _ k, h => expr_callsOk_mono ha he (e := k ()) h
  | .load _ _ k, h => expr_callsOk_mono ha he (e := k ()) h
  | .store _ _ k, h => expr_callsOk_mono ha he (e := k) h
  | .call _ _ k _, h => ⟨ha _ h.1, expr_callsOk_mono ha he (e := k (Tup.units _)) h.2⟩
  | .callTable _ _ _ k, h =>
    ⟨fun f hf => ha _ (h.1 f hf), expr_callsOk_mono ha he (e := k (Tup.units _)) h.2⟩
  | .callInd _ _ k, h => expr_callsOk_mono ha he (e := k (Tup.units _)) h
  | .stackalloc _ _ body k, h =>
    ⟨expr_callsOk_mono ha he (e := body () ()) h.1,
      expr_callsOk_mono ha he (e := k (Tup.units _)) h.2⟩
  | .jnz _ t e, h =>
    ⟨expr_callsOk_mono ha he (e := t) h.1, expr_callsOk_mono ha he (e := e) h.2⟩
  | .jump _ _, _ | .ret _, _ | .hlt, _ => trivial
  | .exit _ _, h => he _ h
  | .group bs k, h =>
    ⟨blocks_callsOk_mono ha he (bs := bs (Tup.units _)) h.1,
      expr_callsOk_mono ha he (e := k (Tup.units _)) h.2⟩

private theorem blocks_callsOk_mono {a₁ a₂ : List SigEntry} {ex₁ ex₂ : List Sym}
    (ha : ∀ s ∈ a₁, s ∈ a₂) (he : ∀ x ∈ ex₁, x ∈ ex₂) {rs : List Ty} :
    ∀ {sig : List (List Ty)} {bs : Blocks (fun _ => Unit) (fun _ => Unit) rs sig},
      bs.callsOk a₁ ex₁ → bs.callsOk a₂ ex₂
  | [], .nil, _ => trivial
  | _ :: _, .cons b bs, h =>
    ⟨expr_callsOk_mono ha he (e := b (Tup.units _)) h.1,
      blocks_callsOk_mono ha he (bs := bs) h.2⟩
end

/-- Extract `callsOk` for a filtered module from `checkAcyclicTrie = true` on the small filtered
module (via `ModuleOk.ofCanonicalTrie` on a trivial bottom table). -/
theorem module_callsOk_of_checkAcyclicTrie {M : Module}
    (hchk : M.checkAcyclicTrie = true) (hwf : AllFns Fn.Wf M.fns) :
    ∀ pre f post, M.fns = pre ++ f :: post →
      f.Wf ∧ f.callsOk (pre.map Fn.sig ++ M.externs.map Extern.sig) M.exits := by
  let botTbl : List SpecEntry :=
    M.fns.map fun f => ⟨f.name, f.as, f.rs, fun _ _ _ _ => False, false⟩
  have hnames : M.fns.map Fn.name = botTbl.map SpecEntry.name := by
    dsimp only [botTbl]; rw [List.map_map]; rfl
  have hModOk : ModuleOk (Env.ofTable botTbl) M :=
    ModuleOk.ofCanonicalTrie hchk hwf hnames.symm (fun Γ _ => tableImpl_bot Γ M.fns)
  intro pre f post hsp
  have h := hModOk.fnsOk pre f post hsp
  exact ⟨h.1, h.2.1⟩

/-- Single-function incremental step rule for lifting any `Func.wp` proof on `f ∈ fns` into
`foldFnEnv ro Ψ Γ₀ fns` whenever `f`'s callees lie in a known prefix `pre` of `fns`! -/
theorem foldFnEnv_has_of_sublist_prefix {ro : RoState} {Ψ : CodeSpecEnv} {Γ₀ : Env}
    (hx0 : EnvXFree Γ₀) {fns : List Fn} {f : Fn} {callees : List Fn} {extSigs : List SigEntry}
    (hnd : (fns.map Fn.name).Nodup)
    (hSub : List.Sublist (callees ++ [f]) fns)
    (hExtDisj : ∀ sig ∈ extSigs, sig.1 ∉ fns.map Fn.name)
    (hwf : f.Wf)
    (hcalls : f.callsOk (callees.map Fn.sig ++ extSigs) [])
    (hnoInd : fnNoCallInd f = true)
    {S : Spec f.as f.rs} (hxf : S.XFree)
    (hwp : ∀ xs m Q, S xs m Q (fun _ _ _ _ => False) →
      Func.wp (foldFnEnv ro Ψ Γ₀ fns) f.body xs m Q (fun _ _ _ _ => False)) :
    (foldFnEnv ro Ψ Γ₀ fns).Has f.name S := by
  have hfMem : f ∈ fns := hSub.subset (List.mem_append_right _ List.mem_cons_self)
  obtain ⟨pre, post, hsp⟩ := List.append_of_mem hfMem
  have hndSp : ((pre ++ f :: post).map Fn.name).Nodup := hsp ▸ hnd
  have hCalSub : List.Sublist callees pre :=
    sublist_prefix_of_nodup hndSp (hsp ▸ hSub)
  have hndApp : (pre.map Fn.name ++ f.name :: post.map Fn.name).Nodup := by
    simpa [List.map_append] using hndSp
  have hnotPost : f.name ∉ post.map Fn.name :=
    (List.nodup_cons.mp (List.nodup_append.mp hndApp).2.1).1
  have hPreDisj : ∀ nm ∈ pre.map Fn.name, nm ∉ (f :: post).map Fn.name := fun nm hnm hm =>
    (List.nodup_append.mp hndApp).2.2 nm hnm nm hm rfl
  have hCallsPre : f.callsOk (pre.map Fn.sig ++ extSigs) [] := by
    have hmono : ∀ s ∈ callees.map Fn.sig ++ extSigs, s ∈ pre.map Fn.sig ++ extSigs := by
      intro s hs
      rcases List.mem_append.mp hs with h1 | h2
      · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp h1
        exact List.mem_append_left _ (List.mem_map_of_mem (hCalSub.subset hg))
      · exact List.mem_append_right _ h2
    exact expr_callsOk_mono hmono (fun _ h => h) hcalls
  have hExtD : ∀ sig ∈ extSigs, sig.1 ∉ (f :: post).map Fn.name := fun sig hsig hm =>
    hExtDisj sig hsig (by rw [hsp, List.map_append]; exact List.mem_append_right _ hm)
  rw [hsp] at hwp ⊢
  exact foldFnEnv_has_of_full_funcWp hx0 hnotPost hPreDisj hExtD hwf hCallsPre hnoInd hxf hwp

/-! ## 3. Structural `List.Sublist` Lemmas into `lkSfRtCoreEnv_fns` & `lkSfRtLive_fns` (`0` Kernel
  Reduction!) -/

theorem c0MultiHeapMod_sublist_rtCoreEnv :
    List.Sublist c0MultiHeapMod.fns lkSfRtCoreEnv_fns := by
  have h1 : List.Sublist c0MultiHeapMod.fns lkMpzBridgeMod.fns := by
    dsimp only [lkMpzBridgeMod]
    exact List.sublist_append_left _ _ |>.trans (List.sublist_append_left _ _) |>.trans
      (List.sublist_append_left _ _)
  have h2 : List.Sublist lkMpzBridgeMod.fns lkCoreFullMod.fns := by
    dsimp only [lkCoreFullMod, lkExprEqMod, lkExprMod, lkLevelMod, lkNameMod]
    exact List.sublist_append_left _ _ |>.trans (List.sublist_append_left _ _) |>.trans
      (List.sublist_append_left _ _) |>.trans (List.sublist_append_left _ _) |>.trans
      (List.sublist_append_left _ _) |>.trans (List.sublist_append_left _ _) |>.trans
      (List.sublist_append_left _ _) |>.trans (List.sublist_append_left _ _)
  have h3 : List.Sublist lkCoreFullMod.fns lkSfRtCoreEnv_fns := by
    dsimp only [lkSfRtCoreEnv_fns]
    refine List.sublist_append_left _ _ |>.trans (List.sublist_append_left _ _) |>.trans
      (List.sublist_append_left _ _) |>.trans (List.sublist_append_left _ _) |>.trans
      (List.sublist_append_left _ _) |>.trans (List.sublist_append_left _ _) |>.trans
      (List.sublist_append_left _ _) |>.trans (List.sublist_append_left _ _) |>.trans
      (List.sublist_append_left _ _) |>.trans (List.sublist_append_left _ _) |>.trans
      (List.sublist_append_left _ _) |>.trans (List.sublist_append_left _ _) |>.trans
      (List.sublist_append_left _ _)
  exact h1.trans (h2.trans h3)

theorem lkWpHookMod_sublist_rtCoreEnv :
    List.Sublist lkWpHookMod.fns lkSfRtCoreEnv_fns := by
  dsimp only [lkSfRtCoreEnv_fns]
  exact (List.sublist_append_right _ _).trans (List.sublist_append_left _ _)

theorem lkSfDecodeLayer1_sublist_rtCoreEnv :
    List.Sublist lkSfDecodeLayer1_fns lkSfRtCoreEnv_fns := by
  dsimp only [lkSfRtCoreEnv_fns]
  exact List.sublist_append_right _ _

/-- Zero-cost filtered sublist into `lkSfRtLive_fns` for ANY sublist of `lkSfRtCoreEnv_fns`! -/
theorem sublist_rtLive_filter {fs : List Fn} (hsub : List.Sublist fs lkSfRtCoreEnv_fns) :
    List.Sublist (fs.filter fun f => lkSfRtLiveNames.contains f.name) lkSfRtLiveMod.fns :=
  list_sublist_filter (fun f => lkSfRtLiveNames.contains f.name) hsub

/-- Zero-cost sublist into `lkSfRtLive_fns` whenever every element of `fs` is in `lkSfRtLiveNames`!
-/
theorem sublist_rtLive_of_all {fs : List Fn} (hsub : List.Sublist fs lkSfRtCoreEnv_fns)
    (hall : fs.all (fun f => lkSfRtLiveNames.contains f.name) = true) :
    List.Sublist fs lkSfRtLiveMod.fns := by
  have heq : fs.filter (fun f => lkSfRtLiveNames.contains f.name) = fs :=
    List.filter_eq_self.mpr (List.all_eq_true.mp hall)
  rw [← heq]
  exact sublist_rtLive_filter hsub

private theorem allFns_filter_wf {keep : Fn → Bool} :
    ∀ {fs : List Fn}, AllFns Fn.Wf fs → AllFns Fn.Wf (fs.filter keep)
  | [], _ => trivial
  | f :: fs, ⟨hf, hfs⟩ => by
    rw [List.filter_cons]
    split
    · exact ⟨hf, allFns_filter_wf hfs⟩
    · exact allFns_filter_wf hfs

/-- Depth-bounded (`≤ 280 < 512`) membership test equivalent to `lkSfRtLiveNames.contains s` so
kernel `t_kernel_rfl` checks NEVER hit default `maxRecDepth`! -/
@[expose] def sfIsLiveName (s : Sym) : Bool :=
  (lkSfRtLiveNames.take 280).contains s || (lkSfRtLiveNames.drop 280).contains s

theorem sfIsLiveName_eq (s : Sym) : sfIsLiveName s = lkSfRtLiveNames.contains s := by
  dsimp only [sfIsLiveName]
  cases h : lkSfRtLiveNames.contains s
  · rw [Bool.or_eq_false_iff]
    simp only [Bool.eq_false_iff, ne_eq, List.contains_iff_mem]
    have hnin : s ∉ lkSfRtLiveNames := fun hm => by
      rw [List.contains_iff_mem.mpr hm] at h; cases h
    rw [← List.take_append_drop 280 lkSfRtLiveNames] at hnin
    exact ⟨fun h1 => hnin (List.mem_append_left _ h1),
      fun h2 => hnin (List.mem_append_right _ h2)⟩
  · have hmem : s ∈ lkSfRtLiveNames := List.contains_iff_mem.mp h
    rw [← List.take_append_drop 280 lkSfRtLiveNames] at hmem
    rcases List.mem_append.mp hmem with h1 | h2
    · rw [List.contains_iff_mem.mpr h1]; rfl
    · rw [List.contains_iff_mem.mpr h2, Bool.or_true]

theorem sublist_rtLive_filter_split {fs : List Fn} (hsub : List.Sublist fs lkSfRtCoreEnv_fns) :
    List.Sublist (fs.filter fun f => sfIsLiveName f.name) lkSfRtLiveMod.fns := by
  have heq : (fs.filter fun f => sfIsLiveName f.name) =
      (fs.filter fun f => lkSfRtLiveNames.contains f.name) := by
    congr 1; funext f; exact sfIsLiveName_eq f.name
  rw [heq]
  exact sublist_rtLive_filter hsub

/-- Closed `c0MultiHeapMod` (`35` allocator fns) embeds into `sfCanonΓL1 lkSfRtLiveMod ro`! -/
theorem sfCanonΓL1_embeds_multiHeap (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    ∀ f ∈ c0MultiHeapMod.fns, sfIsLiveName f.name = true →
      ∀ xs m Q E E', c0MultiHeapEnv f.name f.as f.rs xs m Q E →
        sfCanonΓL1 lkSfRtLiveMod ro f.name f.as f.rs xs m Q E' := by
  let keep := fun f : Fn => sfIsLiveName f.name
  let Mlive : Module := { fns := c0MultiHeapMod.fns.filter keep, externs := [], exits := [] }
  have hchk : Mlive.checkAcyclicTrie = true := by t_kernel_rfl
  have hwf : AllFns Fn.Wf Mlive.fns := allFns_filter_wf c0MultiHeapMod_allFns_wf
  have hOk : ModuleOk c0MultiHeapEnv Mlive :=
    moduleOk_filter_of_closed keep c0MultiHeapMod_moduleOk rfl rfl fun pre f post hsp => by
      simpa [Mlive] using (module_callsOk_of_checkAcyclicTrie hchk hwf pre f post hsp).2
  have hSub : List.Sublist Mlive.fns lkSfRtLiveMod.fns :=
    sublist_rtLive_filter_split c0MultiHeapMod_sublist_rtCoreEnv
  intro f hf hkeep xs m Q E E' hΓ
  dsimp only [sfCanonΓL1]
  generalize lkSfRtLiveMod.fns = fnsL at hnd hSub ⊢
  exact foldFnEnv_embeds_moduleOk_sublist (Ψ := sfBotCodeSpec)
    (fun _ _ _ _ _ _ _ _ h => False.elim h)
    hnd hSub hOk rfl rfl f (List.mem_filter.mpr ⟨hf, hkeep⟩) xs m Q E E' hΓ

/-- Closed `lkWpHookMod` (`71` CoreVM + ProofGate + DispatchWp fns!) embeds into
`sfCanonΓL1 lkSfRtLiveMod ro`! -/
theorem sfCanonΓL1_embeds_wpHook (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    ∀ f ∈ lkWpHookMod.fns, sfIsLiveName f.name = true →
      ∀ xs m Q E E', lkWpHookFullEnv f.name f.as f.rs xs m Q E →
        sfCanonΓL1 lkSfRtLiveMod ro f.name f.as f.rs xs m Q E' := by
  let keep := fun f : Fn => sfIsLiveName f.name
  let Mlive : Module := { fns := lkWpHookMod.fns.filter keep, externs := [], exits := [] }
  have hchk : Mlive.checkAcyclicTrie = true := by t_kernel_rfl
  have hwf : AllFns Fn.Wf Mlive.fns := allFns_filter_wf lkWpHookMod_allFns_wf
  have hOk : ModuleOk lkWpHookFullEnv Mlive :=
    moduleOk_filter_of_closed keep lkWpHookMod_moduleOk rfl rfl fun pre f post hsp => by
      simpa [Mlive] using (module_callsOk_of_checkAcyclicTrie hchk hwf pre f post hsp).2
  have hSub : List.Sublist Mlive.fns lkSfRtLiveMod.fns :=
    sublist_rtLive_filter_split lkWpHookMod_sublist_rtCoreEnv
  intro f hf hkeep xs m Q E E' hΓ
  dsimp only [sfCanonΓL1]
  generalize lkSfRtLiveMod.fns = fnsL at hnd hSub ⊢
  exact foldFnEnv_embeds_moduleOk_sublist (Ψ := sfBotCodeSpec)
    (fun _ _ _ _ _ _ _ _ h => False.elim h)
    hnd hSub hOk rfl rfl f (List.mem_filter.mpr ⟨hf, hkeep⟩) xs m Q E E' hΓ

end

private theorem lkSfFullWpEmbed_std3_bundle : True := by
  let _ := @func_wp_callsOk_noExit_conseq
  let _ := @foldFnEnv_embeds_moduleOk_sublist
  let _ := @moduleOk_filter_of_closed
  let _ := @foldFnEnv_has_of_sublist_prefix
  let _ := @c0MultiHeapMod_sublist_rtCoreEnv
  let _ := @lkWpHookMod_sublist_rtCoreEnv
  let _ := @lkSfDecodeLayer1_sublist_rtCoreEnv
  let _ := @sfCanonΓL1_embeds_multiHeap
  let _ := @sfCanonΓL1_embeds_wpHook
  let _ := @foldFnEnv_rtLive_le_swar
  trivial

#assert_std3 lkSfFullWpEmbed_std3_bundle

end LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpEmbed
