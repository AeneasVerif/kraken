/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreEntry7Nested
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclLeafTotalSafeStruct
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalcExt.OomFrame
import LeanQbe.T.Logic.FrameCalcExt.GrindPacks
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Nested Inner-7 Base: Prefix Unwrap/Enter, MR 76 Bridge, & `SfPsetStkInv` Engine
(`SingleFile/UnivIndNestedInner7Base`)

Architecture-free (`0` ISA imports `#eval` guard, `0` `@[extern]`, `0` `unsafe`, `0`
`maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`)
foundational shard for discharging `SfNestedInner7`:

1. **Exact Prefix Unwrap/Enter Lemmas (`lkIndPreK 8/7/6`, `lkIndNestedPreK`)**:
   - Generic prefix unwrap/enter primitives (`lkIndPreK_unwrap_w4_i7`, `lkIndPreK_enter_w4_i7`,
     `lkIndPreK_unwrap_coreFull_only_i7`, `lkIndPreK_enter_coreFull_i7`, `envFold_extract_n_i7`,
     `envFold_enter_n_i7`) plus concrete unwrap/enter lemmas for `"lk_expr_check_structural"`,
     `"lk_ind_check_no_nested_aux"`, `"lean__check_uniform_ind_occs"`, `"lk_ind_mk_nested_name"`,
     `"lk_pset_init"`, `"lk_pset_insert"`, and `"lk_pset_destroy"`.
2. **Direct Compiled `lk_expr_check_structural` Preservation (MR 76 Bridge)**:
   - `lkExprCheckStructuralSafeSpec_pres` and `lkIndPre8_struct_pres`: unwrap
     `"lk_expr_check_structural"` directly to `Γext` and bridge `MR 76`'s
     `lkExprCheckStructuralSafeSpec` into `SfPrecheckLeafPres.struct_pres` for ALL `rc : BitVec 32`.
3. **Shared `MultiHeapInv` Pset+Stack Scratch Engine (`SfPsetStkInv`)**:
   - `sfPsetStk_psetInsert_pres` (all `3` outcomes including rehash), `sfPsetStk_realloc_pres`
     (OOM + stack growth), and `sfPsetStk_exit_pres` (`free(stk)` → `pset_destroy(ps)` →
     `free(ps)` restoring exact `MultiHeapInv rt regs' liveBase ⋆ Eq mFixed`), plus shared region
     and `AllocMap` helpers reused by `UnivIndNestedInner7State` and `UnivIndNestedInner7Run`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndNestedInner7Base

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsContainers
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsContainers2
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsHashMap
open LeanQbe.T.Examples.LeanKernel.Core.Spec LeanQbe.T.Examples.LeanKernel.Core.Cert
open LeanQbe.T.Examples.LeanKernel.Core.FullCert
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgPset
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
open LeanQbe.T.Examples.LeanKernel.Env LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.QuotProofs LeanQbe.T.Examples.LeanKernel.Env.Cert
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclFullCert
open LeanQbe.T.Examples.LeanKernel.Env.Std3CleanCacheWp
open LeanQbe.T.Examples.LeanKernel.Env.Inductive LeanQbe.T.Examples.LeanKernel.Env.InductiveWp
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp2 LeanQbe.T.Examples.LeanKernel.Env.InductiveWp3
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp4 LeanQbe.T.Examples.LeanKernel.Env.InductiveWp5
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp7
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNested
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp5
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeBridgeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclLeafTotalSafeStructBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreSoundBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreEntry7Base
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivIndNestedInner7Base leaked arch imports: {arch.toList}"

public section
/-! ## 0. Public Type Aliases & Core Unwrap/Enter Machinery -/
abbrev ty1 : List Ty := [i64]
abbrev ty2 : List Ty := [i64, i64]
abbrev ty3 : List Ty := [i64, i64, i64]
abbrev ty4 : List Ty := [i64, i64, i64, i64]
abbrev ty5 : List Ty := [i64, i64, i64, i64, i64]
abbrev tyExpV : List Ty := [.bool, i32]
end

private theorem list_not_mem_of_any_false_i7 {fs : List Fn} {nm : Sym}
    (h : (fs.any fun f => f.name == nm) = false) : nm ∉ fs.map Fn.name := by
  intro hm; obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hm
  have ht : (fs.any fun g => g.name == f.name) = true :=
    List.any_eq_true.mpr ⟨f, hf, by simp⟩
  rw [ht] at h; cases h

private theorem list_mem_of_any_true_i7 {fs : List Fn} {nm : Sym}
    (h : (fs.any fun f => f.name == nm) = true) : nm ∈ fs.map Fn.name := by
  obtain ⟨f, hf, hfeq⟩ := List.any_eq_true.mp h
  exact List.mem_map.mpr ⟨f, hf, by simpa using hfeq⟩

private theorem sym_not_mem_of_any_false_i7 {ns : List Sym} {nm : Sym}
    (h : (ns.any fun n => n == nm) = false) : nm ∉ ns := by
  intro hm
  have ht : (ns.any fun n => n == nm) = true := List.any_eq_true.mpr ⟨nm, hm, by simp⟩
  rw [ht] at h; cases h

private theorem nodup_of_sigs_i7 {m : LeanQbe.T.Module} {tbl : List SpecEntry}
    (hA : m.checkAcyclicTrie = true)
    (hS : tbl.map SpecEntry.sig = m.fns.map Fn.sig) :
    (tbl.map (·.name)).Nodup :=
  nodup_of_checkAcyclicTrie hA
    (by have h := congrArg (List.map Prod.fst) hS
        simpa only [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using h)

private theorem ofTable_extract_i7 :
    ∀ {tbl : List SpecEntry} {e : SpecEntry},
      (tbl.map (·.name)).Nodup → e ∈ tbl →
      ∀ {xs m Q X}, Env.ofTable tbl e.name e.as e.rs xs m Q X → e.eff xs m Q X
  | [], _, _, h, _, _, _, _, _ => nomatch h
  | a :: rest, e, hnd, hm, xs, m, Q, X, h => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hm with rfl | hrest
    · rcases h with ⟨⟨_, h1, h2⟩, heff⟩ | ⟨hne, _⟩
      · cases h1; cases h2; exact heff
      · exact False.elim (hne ⟨rfl, rfl, rfl⟩)
    · rcases h with ⟨⟨hnm, _, _⟩, _⟩ | ⟨_, hr⟩
      · exact False.elim (hnd.1 (hnm ▸ List.mem_map_of_mem hrest))
      · exact ofTable_extract_i7 hnd.2 hrest hr

private theorem ofTable_enter_i7 :
    ∀ {tbl : List SpecEntry} {e : SpecEntry},
      (tbl.map (·.name)).Nodup → e ∈ tbl →
      ∀ {xs m Q X}, e.eff xs m Q X → Env.ofTable tbl e.name e.as e.rs xs m Q X
  | [], _, _, h, _, _, _, _, _ => nomatch h
  | a :: rest, e, hnd, hm, xs, m, Q, X, h => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hm with rfl | hrest
    · exact Or.inl ⟨⟨rfl, rfl, rfl⟩, h⟩
    · refine Or.inr ⟨?_, ofTable_enter_i7 hnd.2 hrest h⟩
      intro ⟨heq, _, _⟩; exact hnd.1 (heq ▸ List.mem_map_of_mem hrest)

private theorem ofTable_notin_i7 :
    ∀ {tbl : List SpecEntry} {nm : Sym} {as bs : List Ty} {xs : Tup Val as}
      {m : Mem 64} {Q : Post bs} {X : XPost},
      nm ∉ tbl.map (·.name) → Env.ofTable tbl nm as bs xs m Q X → False
  | [], _, _, _, _, _, _, _, _, h => h
  | _ :: rest, nm, as, bs, xs, m, Q, X, hni, h => by
    rw [List.map_cons, List.mem_cons, not_or] at hni
    rcases h with ⟨⟨heq, _, _⟩, _⟩ | ⟨_, hr⟩
    · exact hni.1 heq.symm
    · exact ofTable_notin_i7 hni.2 hr

private theorem not_mem_of_sigs_i7 {m : LeanQbe.T.Module} {tbl : List SpecEntry} {nm : Sym}
    (hS : tbl.map SpecEntry.sig = m.fns.map Fn.sig)
    (hni : (m.fns.any fun f => f.name == nm) = false) :
    nm ∉ tbl.map (·.name) := by
  have heq : tbl.map (·.name) = m.fns.map Fn.name := by
    have h := congrArg (List.map fun s : Sym × List Ty × List Ty => s.1) hS
    simpa only [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using h
  rw [heq]; exact list_not_mem_of_any_false_i7 hni

private theorem envFoldI_append_cons_i7 (Γ₀ : Env) (pre : List Env.InductiveWp5.EnvStep)
    (s : Env.InductiveWp5.EnvStep) (post : List Env.InductiveWp5.EnvStep) :
    Env.InductiveWp5.envFold Γ₀ (pre ++ s :: post) =
      Env.InductiveWp5.envFold
        (Env.InductiveWp5.envBind (Env.InductiveWp5.envFold Γ₀ pre)
          s.fn.name s.fn.as s.fn.rs (s.mkSpec (Env.InductiveWp5.envFold Γ₀ pre)))
        post := by
  induction pre generalizing Γ₀ with
  | nil => rfl
  | cons _ _ ih => exact ih _

public theorem envFold_extract_i_i7 {Γ₀ : Env} {pre post : List Env.InductiveWp5.EnvStep}
    {s : Env.InductiveWp5.EnvStep}
    (hni : s.fn.name ∉ post.map (·.fn.name))
    {xs : Tup Val s.fn.as} {m : Mem 64} {Q : Post s.fn.rs} {X : XPost}
    (h : Env.InductiveWp5.envFold Γ₀ (pre ++ s :: post) s.fn.name s.fn.as s.fn.rs xs m Q X) :
    ∃ Q' : Post s.fn.rs,
      s.mkSpec (Env.InductiveWp5.envFold Γ₀ pre) xs m Q' (fun _ _ _ _ => False) ∧
      ∀ r m', Q' r m' → Q r m' := by
  rw [envFoldI_append_cons_i7,
    Env.InductiveWp5.envFold_notin _ post s.fn.name s.fn.as s.fn.rs hni] at h
  dsimp only [Env.InductiveWp5.envBind] at h; simp only [and_self, ↓reduceDIte] at h; exact h

public theorem envFold_enter_i_i7 {Γ₀ : Env} {pre post : List Env.InductiveWp5.EnvStep}
    {s : Env.InductiveWp5.EnvStep}
    (hni : s.fn.name ∉ post.map (·.fn.name))
    {xs : Tup Val s.fn.as} {m : Mem 64} {Q : Post s.fn.rs} {X : XPost}
    (h : s.mkSpec (Env.InductiveWp5.envFold Γ₀ pre) xs m Q (fun _ _ _ _ => False)) :
    Env.InductiveWp5.envFold Γ₀ (pre ++ s :: post) s.fn.name s.fn.as s.fn.rs xs m Q X := by
  rw [envFoldI_append_cons_i7,
    Env.InductiveWp5.envFold_notin _ post s.fn.name s.fn.as s.fn.rs hni]
  dsimp only [Env.InductiveWp5.envBind]; simp only [and_self, ↓reduceDIte]
  exact ⟨Q, h, fun _ _ hx => hx⟩

private theorem envFoldN_append_cons_i7 (Γ₀ : Env) (pre : List Env.InductiveNestedWp2.EnvStep)
    (s : Env.InductiveNestedWp2.EnvStep) (post : List Env.InductiveNestedWp2.EnvStep) :
    Env.InductiveNestedWp2.envFold Γ₀ (pre ++ s :: post) =
      Env.InductiveNestedWp2.envFold
        (Env.InductiveNestedWp2.envBind (Env.InductiveNestedWp2.envFold Γ₀ pre)
          s.fn.name s.fn.as s.fn.rs (s.mkSpec (Env.InductiveNestedWp2.envFold Γ₀ pre)))
        post := by
  induction pre generalizing Γ₀ with
  | nil => rfl
  | cons _ _ ih => exact ih _

public theorem envFold_extract_n_i7 {Γ₀ : Env} {pre post : List Env.InductiveNestedWp2.EnvStep}
    {s : Env.InductiveNestedWp2.EnvStep}
    (hni : s.fn.name ∉ post.map (·.fn.name))
    {xs : Tup Val s.fn.as} {m : Mem 64} {Q : Post s.fn.rs} {X : XPost}
    (h : Env.InductiveNestedWp2.envFold Γ₀ (pre ++ s :: post) s.fn.name s.fn.as s.fn.rs xs m Q X) :
    ∃ Q' : Post s.fn.rs,
      s.mkSpec (Env.InductiveNestedWp2.envFold Γ₀ pre) xs m Q' (fun _ _ _ _ => False) ∧
      ∀ r m', Q' r m' → Q r m' := by
  rw [envFoldN_append_cons_i7,
    Env.InductiveNestedWp2.envFold_notin _ post s.fn.name s.fn.as s.fn.rs hni] at h
  dsimp only [Env.InductiveNestedWp2.envBind] at h; simp only [and_self, ↓reduceDIte] at h; exact h

public theorem envFold_enter_n_i7 {Γ₀ : Env} {pre post : List Env.InductiveNestedWp2.EnvStep}
    {s : Env.InductiveNestedWp2.EnvStep}
    (hni : s.fn.name ∉ post.map (·.fn.name))
    {xs : Tup Val s.fn.as} {m : Mem 64} {Q : Post s.fn.rs} {X : XPost}
    (h : s.mkSpec (Env.InductiveNestedWp2.envFold Γ₀ pre) xs m Q (fun _ _ _ _ => False)) :
    Env.InductiveNestedWp2.envFold Γ₀ (pre ++ s :: post) s.fn.name s.fn.as s.fn.rs xs m Q X := by
  rw [envFoldN_append_cons_i7,
    Env.InductiveNestedWp2.envFold_notin _ post s.fn.name s.fn.as s.fn.rs hni]
  dsimp only [Env.InductiveNestedWp2.envBind]; simp only [and_self, ↓reduceDIte]
  exact ⟨Q, h, fun _ _ hx => hx⟩

private theorem lkIndSteps_all_names_i7 (Ψ : CodeSpecEnv) :
    (lkIndSteps Ψ).map (·.fn.name) = (lkIndDecl6_fns ++ lkIndRem37_fns).map Fn.name := by
  change (lkIndSteps Ψ).map (Fn.name ∘ Env.InductiveWp5.EnvStep.fn) = _
  rw [← List.map_map]; rfl

public theorem lkIndSteps_drop_take_names_i7 (Ψ : CodeSpecEnv) (d t : Nat) :
    (((lkIndSteps Ψ).take t).drop d).map (·.fn.name) =
      (((lkIndDecl6_fns ++ lkIndRem37_fns).take t).drop d).map Fn.name := by
  rw [List.map_drop, List.map_take, lkIndSteps_all_names_i7, ← List.map_take, ← List.map_drop]

public theorem lkIndSteps_take_names_i7 (Ψ : CodeSpecEnv) (t : Nat) :
    ((lkIndSteps Ψ).take t).map (·.fn.name) =
      ((lkIndDecl6_fns ++ lkIndRem37_fns).take t).map Fn.name := by
  simpa using lkIndSteps_drop_take_names_i7 Ψ 0 t

private theorem lkIndNestedAllSteps_all_names_i7 (Ψ : CodeSpecEnv) :
    (lkIndNestedAllSteps Ψ).map (·.fn.name) = lkIndNested_fns.map Fn.name := by
  change (lkIndNestedAllSteps Ψ).map (Fn.name ∘ Env.InductiveNestedWp2.EnvStep.fn) = _
  rw [← List.map_map]; rfl

public theorem lkIndNestedAllSteps_drop_take_names_i7 (Ψ : CodeSpecEnv) (d t : Nat) :
    (((lkIndNestedAllSteps Ψ).take t).drop d).map (·.fn.name) =
      ((lkIndNested_fns.take t).drop d).map Fn.name := by
  rw [List.map_drop, List.map_take, lkIndNestedAllSteps_all_names_i7, ← List.map_take,
    ← List.map_drop]

public theorem lkIndNestedAllSteps_take_names_i7 (Ψ : CodeSpecEnv) (t : Nat) :
    ((lkIndNestedAllSteps Ψ).take t).map (·.fn.name) = (lkIndNested_fns.take t).map Fn.name := by
  simpa using lkIndNestedAllSteps_drop_take_names_i7 Ψ 0 t

public theorem lkIndPreK_unwrap_w4_i7 {k : Nat} {Γext : Env}
    {Ψ : RoState → CodeSpecEnv} {ro : RoState} {e : SpecEntry}
    (hniK : (((lkIndDecl6_fns ++ lkIndRem37_fns).take k).any fun g => g.name == e.name) = false)
    (hniOwn : (lkIndOwnNames.any fun n => n == e.name) = false)
    (hInW4 : (lkIndWp4CertMod.fns.any fun g => g.name == e.name) = true)
    (hW4 : e ∈ lkIndWp4CertSpecs)
    {xs : Tup Val e.as} {m : Mem 64} {Q : Post e.rs}
    (h : lkIndPreK k Γext Ψ ro e.name e.as e.rs xs m Q (fun _ _ _ _ => False)) :
    ∃ Q' : Post e.rs, e.eff xs m Q' (fun _ _ _ _ => False) ∧ ∀ r m', Q' r m' → Q r m' := by
  have hniK' : e.name ∉ ((lkIndSteps (Ψ ro)).take k).map (·.fn.name) := by
    rw [lkIndSteps_take_names_i7]; exact list_not_mem_of_any_false_i7 hniK
  dsimp only [lkIndPreK] at h
  rw [Env.InductiveWp5.envFold_notin _ _ e.name e.as e.rs hniK'] at h
  dsimp only [lkIndBaseEnv] at h
  rw [ite_eq_right (sym_not_mem_of_any_false_i7 hniOwn),
    ite_eq_left (list_mem_of_any_true_i7 hInW4)] at h
  rcases h with ⟨Q1, X1, hw4, hQ1, hX1⟩
  have hX1f : X1 = fun _ _ _ _ => False := by
    funext s a r m'; exact propext ⟨hX1 s a r m', False.elim⟩
  subst hX1f
  exact ⟨Q1, ofTable_extract_i7
    (nodup_of_sigs_i7 lkIndWp4CertMod_checkAcyclicTrie lkIndWp4CertSpecs_sigs) hW4 hw4, hQ1⟩

public theorem lkIndPreK_enter_w4_i7 {k : Nat} {Γext : Env}
    {Ψ : RoState → CodeSpecEnv} {ro : RoState} {e : SpecEntry}
    (hniK : (((lkIndDecl6_fns ++ lkIndRem37_fns).take k).any fun g => g.name == e.name) = false)
    (hniOwn : (lkIndOwnNames.any fun n => n == e.name) = false)
    (hInW4 : (lkIndWp4CertMod.fns.any fun g => g.name == e.name) = true)
    (hW4 : e ∈ lkIndWp4CertSpecs)
    {xs : Tup Val e.as} {m : Mem 64} {Q : Post e.rs} {X : XPost}
    (h : e.eff xs m Q (fun _ _ _ _ => False)) :
    lkIndPreK k Γext Ψ ro e.name e.as e.rs xs m Q X := by
  have hniK' : e.name ∉ ((lkIndSteps (Ψ ro)).take k).map (·.fn.name) := by
    rw [lkIndSteps_take_names_i7]; exact list_not_mem_of_any_false_i7 hniK
  dsimp only [lkIndPreK]
  rw [Env.InductiveWp5.envFold_notin _ _ e.name e.as e.rs hniK']
  dsimp only [lkIndBaseEnv]
  rw [ite_eq_right (sym_not_mem_of_any_false_i7 hniOwn),
    ite_eq_left (list_mem_of_any_true_i7 hInW4)]
  exact ⟨Q, fun _ _ _ _ => False,
    ofTable_enter_i7 (nodup_of_sigs_i7 lkIndWp4CertMod_checkAcyclicTrie lkIndWp4CertSpecs_sigs)
      hW4 h,
    fun _ _ hx => hx, fun _ _ _ _ hx => False.elim hx⟩

public theorem lkIndPreK_unwrap_coreFull_only_i7 {k : Nat} {Γext : Env}
    {Ψ : RoState → CodeSpecEnv} {ro : RoState} {e : SpecEntry}
    (hniK : (((lkIndDecl6_fns ++ lkIndRem37_fns).take k).any fun g => g.name == e.name) = false)
    (hniOwn : (lkIndOwnNames.any fun n => n == e.name) = false)
    (hniW4 : (lkIndWp4CertMod.fns.any fun g => g.name == e.name) = false)
    (hniF : (lkStd3CleanFlagsCertMod.fns.any fun g => g.name == e.name) = false)
    (hniL : (lkLocalCtxValidateCertMod.fns.any fun g => g.name == e.name) = false)
    (hniQ : (lkQuotBuildCertMod.fns.any fun g => g.name == e.name) = false)
    (hniA : (lkAddDeclChecksCertMod.fns.any fun g => g.name == e.name) = false)
    (hInFull : (lkAddDeclIndFullFns.any fun g => g.name == e.name) = true)
    (hCF : e ∈ lkCoreFullCertSpecs)
    {xs : Tup Val e.as} {m : Mem 64} {Q : Post e.rs}
    (h : lkIndPreK k Γext Ψ ro e.name e.as e.rs xs m Q (fun _ _ _ _ => False)) :
    ∃ Q' : Post e.rs, e.eff xs m Q' (fun _ _ _ _ => False) ∧ ∀ r m', Q' r m' → Q r m' := by
  have hniK' : e.name ∉ ((lkIndSteps (Ψ ro)).take k).map (·.fn.name) := by
    rw [lkIndSteps_take_names_i7]; exact list_not_mem_of_any_false_i7 hniK
  dsimp only [lkIndPreK] at h
  rw [Env.InductiveWp5.envFold_notin _ _ e.name e.as e.rs hniK'] at h
  dsimp only [lkIndBaseEnv] at h
  rw [ite_eq_right (sym_not_mem_of_any_false_i7 hniOwn),
    ite_eq_right (list_not_mem_of_any_false_i7 hniW4)] at h
  rcases h with ⟨Q1, hb, hQ1⟩
  rcases hb with hC | hF | hL | hQ | hA | hW | ⟨hni, _⟩
  · exact ⟨Q1, ofTable_extract_i7
      (nodup_of_sigs_i7 lkCoreFullCertMod_checkAcyclicTrie lkCoreFullCertSpecs_sigs) hCF hC, hQ1⟩
  · exact False.elim (ofTable_notin_i7
      (not_mem_of_sigs_i7 lkStd3CleanFlagsCertSpecs_sigs hniF) hF)
  · exact False.elim (ofTable_notin_i7
      (not_mem_of_sigs_i7 lkLocalCtxValidateCertSpecs_sigs hniL) hL)
  · exact False.elim (ofTable_notin_i7 (not_mem_of_sigs_i7 lkQuotBuildCertSpecs_sigs hniQ) hQ)
  · exact False.elim (ofTable_notin_i7 (not_mem_of_sigs_i7 lkAddDeclChecksCertSpecs_sigs hniA) hA)
  · exact False.elim (ofTable_notin_i7 (not_mem_of_sigs_i7 lkIndWp4CertSpecs_sigs hniW4) hW)
  · exact False.elim (hni (list_mem_of_any_true_i7 hInFull))

public theorem lkIndPreK_enter_coreFull_i7 {k : Nat} {Γext : Env}
    {Ψ : RoState → CodeSpecEnv} {ro : RoState} {e : SpecEntry}
    (hniK : (((lkIndDecl6_fns ++ lkIndRem37_fns).take k).any fun g => g.name == e.name) = false)
    (hniOwn : (lkIndOwnNames.any fun n => n == e.name) = false)
    (hniW4 : (lkIndWp4CertMod.fns.any fun g => g.name == e.name) = false)
    (hCF : e ∈ lkCoreFullCertSpecs)
    {xs : Tup Val e.as} {m : Mem 64} {Q : Post e.rs} {X : XPost}
    (h : e.eff xs m Q (fun _ _ _ _ => False)) :
    lkIndPreK k Γext Ψ ro e.name e.as e.rs xs m Q X := by
  have hniK' : e.name ∉ ((lkIndSteps (Ψ ro)).take k).map (·.fn.name) := by
    rw [lkIndSteps_take_names_i7]; exact list_not_mem_of_any_false_i7 hniK
  dsimp only [lkIndPreK]
  rw [Env.InductiveWp5.envFold_notin _ _ e.name e.as e.rs hniK']
  dsimp only [lkIndBaseEnv]
  rw [ite_eq_right (sym_not_mem_of_any_false_i7 hniOwn),
    ite_eq_right (list_not_mem_of_any_false_i7 hniW4)]
  exact ⟨Q, Or.inl (ofTable_enter_i7
    (nodup_of_sigs_i7 lkCoreFullCertMod_checkAcyclicTrie lkCoreFullCertSpecs_sigs) hCF h),
    fun _ _ hx => hx⟩

private theorem lkIndPreK_unwrap_ext_i7 {k : Nat} {Γext : Env}
    {Ψ : RoState → CodeSpecEnv} {ro : RoState} {nm : Sym} {as bs : List Ty}
    (hniK : (((lkIndDecl6_fns ++ lkIndRem37_fns).take k).any fun g => g.name == nm) = false)
    (hniOwn : (lkIndOwnNames.any fun n => n == nm) = false)
    (hniW4 : (lkIndWp4CertMod.fns.any fun g => g.name == nm) = false)
    (hniC : (lkCoreFullCertMod.fns.any fun g => g.name == nm) = false)
    (hniF : (lkStd3CleanFlagsCertMod.fns.any fun g => g.name == nm) = false)
    (hniL : (lkLocalCtxValidateCertMod.fns.any fun g => g.name == nm) = false)
    (hniQ : (lkQuotBuildCertMod.fns.any fun g => g.name == nm) = false)
    (hniA : (lkAddDeclChecksCertMod.fns.any fun g => g.name == nm) = false)
    {xs : Tup Val as} {m : Mem 64} {Q : Post bs}
    (h : lkIndPreK k Γext Ψ ro nm as bs xs m Q (fun _ _ _ _ => False)) :
    ∃ Q' : Post bs, Γext nm as bs xs m Q' (fun _ _ _ _ => False) ∧ ∀ r m', Q' r m' → Q r m' := by
  have hniK' : nm ∉ ((lkIndSteps (Ψ ro)).take k).map (·.fn.name) := by
    rw [lkIndSteps_take_names_i7]; exact list_not_mem_of_any_false_i7 hniK
  dsimp only [lkIndPreK] at h
  rw [Env.InductiveWp5.envFold_notin _ _ nm as bs hniK'] at h
  dsimp only [lkIndBaseEnv] at h
  rw [ite_eq_right (sym_not_mem_of_any_false_i7 hniOwn),
    ite_eq_right (list_not_mem_of_any_false_i7 hniW4)] at h
  rcases h with ⟨Q1, hb, hQ1⟩
  rcases hb with hC | hF | hL | hQ | hA | hW | ⟨_, hE⟩
  · exact False.elim (ofTable_notin_i7 (not_mem_of_sigs_i7 lkCoreFullCertSpecs_sigs hniC) hC)
  · exact False.elim (ofTable_notin_i7
      (not_mem_of_sigs_i7 lkStd3CleanFlagsCertSpecs_sigs hniF) hF)
  · exact False.elim (ofTable_notin_i7
      (not_mem_of_sigs_i7 lkLocalCtxValidateCertSpecs_sigs hniL) hL)
  · exact False.elim (ofTable_notin_i7 (not_mem_of_sigs_i7 lkQuotBuildCertSpecs_sigs hniQ) hQ)
  · exact False.elim (ofTable_notin_i7 (not_mem_of_sigs_i7 lkAddDeclChecksCertSpecs_sigs hniA) hA)
  · exact False.elim (ofTable_notin_i7 (not_mem_of_sigs_i7 lkIndWp4CertSpecs_sigs hniW4) hW)
  · exact ⟨Q1, hE, hQ1⟩

private theorem lkIndPreK_enter_ext_i7 {k : Nat} {Γext : Env}
    {Ψ : RoState → CodeSpecEnv} {ro : RoState} {nm : Sym} {as bs : List Ty}
    (hniK : (((lkIndDecl6_fns ++ lkIndRem37_fns).take k).any fun g => g.name == nm) = false)
    (hniOwn : (lkIndOwnNames.any fun n => n == nm) = false)
    (hniW4 : (lkIndWp4CertMod.fns.any fun g => g.name == nm) = false)
    (hniFull : (lkAddDeclIndFullFns.any fun g => g.name == nm) = false)
    {xs : Tup Val as} {m : Mem 64} {Q : Post bs} {X : XPost}
    (h : Γext nm as bs xs m Q (fun _ _ _ _ => False)) :
    lkIndPreK k Γext Ψ ro nm as bs xs m Q X := by
  have hniK' : nm ∉ ((lkIndSteps (Ψ ro)).take k).map (·.fn.name) := by
    rw [lkIndSteps_take_names_i7]; exact list_not_mem_of_any_false_i7 hniK
  dsimp only [lkIndPreK]
  rw [Env.InductiveWp5.envFold_notin _ _ nm as bs hniK']
  dsimp only [lkIndBaseEnv]
  rw [ite_eq_right (sym_not_mem_of_any_false_i7 hniOwn),
    ite_eq_right (list_not_mem_of_any_false_i7 hniW4)]
  exact ⟨Q, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    ⟨list_not_mem_of_any_false_i7 hniFull, h⟩))))), fun _ _ hx => hx⟩

public section

/-! ## 1. Exact Unwrap/Enter Lemmas on `lkIndPreK 8` & `lkIndPreK 6` -/

/-- Unwrap `"lk_expr_check_structural"` in `lkIndPreK 8 Γext Ψ ro` directly to `Γext`. -/
theorem lkIndPre8_unwrap_struct {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt e : BitVec 64} {m : Mem 64} {Q : Post [i32]}
    (h : lkIndPreK 8 Γext Ψ ro "lk_expr_check_structural" ty2 [i32] (rt, e, ()) m Q
      (fun _ _ _ _ => False)) :
    ∃ Q' : Post [i32],
      Γext "lk_expr_check_structural" ty2 [i32] (rt, e, ()) m Q' (fun _ _ _ _ => False) ∧
      ∀ r m', Q' r m' → Q r m' :=
  lkIndPreK_unwrap_ext_i7 (k := 8) (nm := "lk_expr_check_structural") (as := ty2) (bs := [i32])
    (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl)
    (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl) h

/-- Enter `"lk_expr_check_structural"` in `lkIndPreK 8 Γext Ψ ro` from `Γext`. -/
theorem lkIndPre8_enter_struct {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt e : BitVec 64} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (h : Γext "lk_expr_check_structural" ty2 [i32] (rt, e, ()) m Q (fun _ _ _ _ => False)) :
    lkIndPreK 8 Γext Ψ ro "lk_expr_check_structural" ty2 [i32] (rt, e, ()) m Q X :=
  lkIndPreK_enter_ext_i7 (k := 8) (nm := "lk_expr_check_structural") (as := ty2) (bs := [i32])
    (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl) h

/-- Unwrap `"lk_ind_check_no_nested_aux"` in `lkIndPreK 8 Γext Ψ ro` to
`lkIndCheckNoNestedAuxSpec` on `lkIndPreK 6 Γext Ψ ro`. -/
theorem lkIndPre8_unwrap_noNested {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt pool e : BitVec 64} {m : Mem 64} {Q : Post [i32]}
    (h : lkIndPreK 8 Γext Ψ ro "lk_ind_check_no_nested_aux" ty3 [i32] (rt, pool, e, ()) m Q
      (fun _ _ _ _ => False)) :
    ∃ Q' : Post [i32],
      lkIndCheckNoNestedAuxSpec
        (Env.InductiveWp5.cSpec (lkIndPreK 6 Γext Ψ ro) "lk_ind_mk_nested_name" ty1 ty1)
        (Env.InductiveWp5.cSpec (lkIndPreK 6 Γext Ψ ro) "lk_pset_init" ty1 [])
        (Env.InductiveWp5.cSpec (lkIndPreK 6 Γext Ψ ro) "lk_pset_insert" ty4 [i32])
        (Env.InductiveWp5.cSpec (lkIndPreK 6 Γext Ψ ro) "lk_pset_destroy" ty2 [])
        (rt, pool, e, ()) m Q' (fun _ _ _ _ => False) ∧
      ∀ r m', Q' r m' → Q r m' := by
  have hsp : (lkIndSteps (Ψ ro)).take 8 =
      (lkIndSteps (Ψ ro)).take 6 ++
      ⟨lk_ind_check_no_nested_aux, fun Γ =>
        lkIndCheckNoNestedAuxSpec (Env.InductiveWp5.cSpec Γ "lk_ind_mk_nested_name" ty1 ty1)
          (Env.InductiveWp5.cSpec Γ "lk_pset_init" ty1 [])
          (Env.InductiveWp5.cSpec Γ "lk_pset_insert" ty4 [i32])
          (Env.InductiveWp5.cSpec Γ "lk_pset_destroy" ty2 [])⟩ ::
      ((lkIndSteps (Ψ ro)).take 8).drop 7 := rfl
  dsimp only [lkIndPreK] at h
  rw [hsp] at h
  exact envFold_extract_i_i7
    (by rw [lkIndSteps_drop_take_names_i7]; exact list_not_mem_of_any_false_i7 (by t_kernel_rfl)) h

/-- Enter `"lk_ind_check_no_nested_aux"` in `lkIndPreK 8 Γext Ψ ro` from
`lkIndCheckNoNestedAuxSpec` on `lkIndPreK 6 Γext Ψ ro`. -/
theorem lkIndPre8_enter_noNested {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt pool e : BitVec 64} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (h : lkIndCheckNoNestedAuxSpec
      (Env.InductiveWp5.cSpec (lkIndPreK 6 Γext Ψ ro) "lk_ind_mk_nested_name" ty1 ty1)
      (Env.InductiveWp5.cSpec (lkIndPreK 6 Γext Ψ ro) "lk_pset_init" ty1 [])
      (Env.InductiveWp5.cSpec (lkIndPreK 6 Γext Ψ ro) "lk_pset_insert" ty4 [i32])
      (Env.InductiveWp5.cSpec (lkIndPreK 6 Γext Ψ ro) "lk_pset_destroy" ty2 [])
      (rt, pool, e, ()) m Q (fun _ _ _ _ => False)) :
    lkIndPreK 8 Γext Ψ ro "lk_ind_check_no_nested_aux" ty3 [i32] (rt, pool, e, ()) m Q X := by
  have hsp : (lkIndSteps (Ψ ro)).take 8 =
      (lkIndSteps (Ψ ro)).take 6 ++
      ⟨lk_ind_check_no_nested_aux, fun Γ =>
        lkIndCheckNoNestedAuxSpec (Env.InductiveWp5.cSpec Γ "lk_ind_mk_nested_name" ty1 ty1)
          (Env.InductiveWp5.cSpec Γ "lk_pset_init" ty1 [])
          (Env.InductiveWp5.cSpec Γ "lk_pset_insert" ty4 [i32])
          (Env.InductiveWp5.cSpec Γ "lk_pset_destroy" ty2 [])⟩ ::
      ((lkIndSteps (Ψ ro)).take 8).drop 7 := rfl
  dsimp only [lkIndPreK]; rw [hsp]
  exact envFold_enter_i_i7
    (by rw [lkIndSteps_drop_take_names_i7]; exact list_not_mem_of_any_false_i7 (by t_kernel_rfl)) h

/-- Unwrap `"lean__check_uniform_ind_occs"` in `lkIndPreK 8 Γext Ψ ro` to
`lkCheckUniformIndOccsSpec (lkIndPreK 7 Γext Ψ ro)`. -/
theorem lkIndPre8_unwrap_checkUnif {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt pool decl : BitVec 64} {m : Mem 64} {Q : Post tyExpV}
    (h : lkIndPreK 8 Γext Ψ ro "lean__check_uniform_ind_occs" ty3 tyExpV (rt, pool, decl, ()) m Q
      (fun _ _ _ _ => False)) :
    ∃ Q' : Post tyExpV,
      lkCheckUniformIndOccsSpec (lkIndPreK 7 Γext Ψ ro) (rt, pool, decl, ()) m Q'
        (fun _ _ _ _ => False) ∧
      ∀ r m', Q' r m' → Q r m' := by
  have hsp : (lkIndSteps (Ψ ro)).take 8 =
      (lkIndSteps (Ψ ro)).take 7 ++
      ⟨lean__check_uniform_ind_occs, lkCheckUniformIndOccsSpec⟩ ::
      ((lkIndSteps (Ψ ro)).take 8).drop 8 := rfl
  dsimp only [lkIndPreK] at h
  rw [hsp] at h
  exact envFold_extract_i_i7
    (by rw [lkIndSteps_drop_take_names_i7]; exact list_not_mem_of_any_false_i7 (by t_kernel_rfl)) h

/-- Enter `"lean__check_uniform_ind_occs"` in `lkIndPreK 8 Γext Ψ ro` from
`lkCheckUniformIndOccsSpec (lkIndPreK 7 Γext Ψ ro)`. -/
theorem lkIndPre8_enter_checkUnif {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt pool decl : BitVec 64} {m : Mem 64} {Q : Post tyExpV} {X : XPost}
    (h : lkCheckUniformIndOccsSpec (lkIndPreK 7 Γext Ψ ro) (rt, pool, decl, ()) m Q
      (fun _ _ _ _ => False)) :
    lkIndPreK 8 Γext Ψ ro "lean__check_uniform_ind_occs" ty3 tyExpV (rt, pool, decl, ()) m Q X := by
  have hsp : (lkIndSteps (Ψ ro)).take 8 =
      (lkIndSteps (Ψ ro)).take 7 ++
      ⟨lean__check_uniform_ind_occs, lkCheckUniformIndOccsSpec⟩ ::
      ((lkIndSteps (Ψ ro)).take 8).drop 8 := rfl
  dsimp only [lkIndPreK]; rw [hsp]
  exact envFold_enter_i_i7
    (by rw [lkIndSteps_drop_take_names_i7]; exact list_not_mem_of_any_false_i7 (by t_kernel_rfl)) h

/-- Unwrap `"lk_ind_mk_nested_name"` in `lkIndPreK 6 Γext Ψ ro` to
`lkIndMkAsciiNameSpec lkNestedBytes`. -/
theorem lkIndPre6_unwrap_mkNested {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt : BitVec 64} {m : Mem 64} {Q : Post ty1}
    (h : lkIndPreK 6 Γext Ψ ro "lk_ind_mk_nested_name" ty1 ty1 (rt, ()) m Q
      (fun _ _ _ _ => False)) :
    ∃ Q' : Post ty1, lkIndMkAsciiNameSpec lkNestedBytes (rt, ()) m Q' (fun _ _ _ _ => False) ∧
      ∀ r m', Q' r m' → Q r m' :=
  lkIndPreK_unwrap_w4_i7 (k := 6)
    (e := ⟨"lk_ind_mk_nested_name", ty1, ty1, lkIndMkAsciiNameSpec lkNestedBytes, false⟩)
    (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl)
    (by dsimp only [lkIndWp4CertSpecs, lkIndWpCertSpecs]
        exact List.mem_append_left _ (List.mem_append_right _
          (List.mem_of_getElem? (i := 4) rfl))) h

/-- Enter `"lk_ind_mk_nested_name"` in `lkIndPreK 6 Γext Ψ ro` from
`lkIndMkAsciiNameSpec lkNestedBytes`. -/
theorem lkIndPre6_enter_mkNested {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt : BitVec 64} {m : Mem 64} {Q : Post ty1} {X : XPost}
    (h : lkIndMkAsciiNameSpec lkNestedBytes (rt, ()) m Q (fun _ _ _ _ => False)) :
    lkIndPreK 6 Γext Ψ ro "lk_ind_mk_nested_name" ty1 ty1 (rt, ()) m Q X :=
  lkIndPreK_enter_w4_i7 (k := 6)
    (e := ⟨"lk_ind_mk_nested_name", ty1, ty1, lkIndMkAsciiNameSpec lkNestedBytes, false⟩)
    (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl)
    (by dsimp only [lkIndWp4CertSpecs, lkIndWpCertSpecs]
        exact List.mem_append_left _ (List.mem_append_right _
          (List.mem_of_getElem? (i := 4) rfl))) h

public theorem reg_merge_i7 {a : BitVec 64} {n1 n2 n : Nat} (hsum : n1 + n2 = n)
    (hfit : n ≤ 2 ^ 64) {m : Mem 64}
    (hm : (region a n1 ⋆ region (a + BitVec.ofNat 64 n1) n2) m) : region a n m := by
  have h := region_merge_eq (a := a) (n1 := n1) (n2 := n2) (n := n) hsum hfit
  rw [← h]; exact hm

public theorem lkPsetHdrMem_to_reg24_i7 {p e c l : BitVec 64} {m : Mem 64}
    (h : lkPsetHdrMem p e c l m) : region p 24 m := by
  dsimp only [lkPsetHdrMem] at h
  have h1 : ((cell64 p e ⋆ cell64 (p + 8#64) c) ⋆ cell64 (p + 16#64) l) m := by fperm h
  have h16 : (region p 16 ⋆ cell64 (p + 16#64) l) m :=
    sep_mono (fun _ h12 => reg_merge_i7 (n1 := 8) (n2 := 8) (n := 16) rfl (by decide)
      (sep_mono (fun _ ha => cell_to_region (b := 8) ha)
        (sep_mono_r (fun _ hb => cell_to_region (b := 8) hb) h12))) h1
  exact reg_merge_i7 (n1 := 16) (n2 := 8) (n := 24) rfl (by decide)
    (sep_mono_r (fun _ hc => cell_to_region (b := 8) hc) h16)

/-- Unwrap `"lk_pset_init"` in `lkIndPreK k Γext Ψ ro` (`k = 6 ∨ k = 7`) to
`Env.Spec.lkPsetInitSpec` (handling both `Core/FullCert` and `Env/Cert` entries). -/
public theorem lkIndPreK_unwrap_psetInit {k : Nat} {Γext : Env} {Ψ : RoState → CodeSpecEnv}
    {ro : RoState} (hk : k = 6 ∨ k = 7) {p : BitVec 64} {m : Mem 64} {Q : Post []}
    (h : lkIndPreK k Γext Ψ ro "lk_pset_init" ty1 [] (p, ()) m Q (fun _ _ _ _ => False)) :
    ∃ Q' : Post [], Env.Spec.lkPsetInitSpec (p, ()) m Q' (fun _ _ _ _ => False) ∧
      ∀ r m', Q' r m' → Q r m' := by
  have hmemC : ⟨"lk_pset_init", ty1, [], Runtime.ProofsContainers.lkPsetInitSpec, false⟩ ∈
      lkCoreFullCertSpecs := by
    dsimp only [lkCoreFullCertSpecs]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ (List.mem_of_getElem? (i := 2) rfl))))
  have hmemE : ⟨"lk_pset_init", ty1, [], Env.Spec.lkPsetInitSpec, false⟩ ∈ lkEnvCertSpecs := by
    dsimp only [lkEnvCertSpecs, lkEnvWhnfCertSpecs]
    exact List.mem_append_right _ (List.mem_of_getElem? (i := 1) rfl)
  have hCtoE : ∀ {Q1 : Post []},
      Runtime.ProofsContainers.lkPsetInitSpec (p, ()) m Q1 (fun _ _ _ _ => False) →
      Env.Spec.lkPsetInitSpec (p, ()) m Q1 (fun _ _ _ _ => False) := by
    intro Q1 ⟨e0, c0, l0, R, hm, hQ1⟩
    exact ⟨R, sep_mono (fun _ h0 => lkPsetHdrMem_to_reg24_i7 h0) hm, fun m' hm' => hQ1 m' hm'⟩
  have hCore : ∀ (hniK : (((lkIndDecl6_fns ++ lkIndRem37_fns).take k).any
        fun g => g.name == "lk_pset_init") = false),
      ∃ Q' : Post [], Env.Spec.lkPsetInitSpec (p, ()) m Q' (fun _ _ _ _ => False) ∧
        ∀ r m', Q' r m' → Q r m' := by
    intro hniK
    have hniK' : "lk_pset_init" ∉ ((lkIndSteps (Ψ ro)).take k).map (·.fn.name) := by
      rw [lkIndSteps_take_names_i7]; exact list_not_mem_of_any_false_i7 hniK
    dsimp only [lkIndPreK] at h
    rw [Env.InductiveWp5.envFold_notin _ _ "lk_pset_init" ty1 [] hniK'] at h
    dsimp only [lkIndBaseEnv] at h
    rw [ite_eq_right (sym_not_mem_of_any_false_i7 (by t_kernel_rfl)),
      ite_eq_right (list_not_mem_of_any_false_i7 (by t_kernel_rfl))] at h
    rcases h with ⟨Q1, hb, hQ1⟩
    rcases hb with hC | hF | hL | hQ | hA | hW | ⟨hni, _⟩
    · exact ⟨Q1, hCtoE (ofTable_extract_i7
        (nodup_of_sigs_i7 lkCoreFullCertMod_checkAcyclicTrie lkCoreFullCertSpecs_sigs)
        hmemC hC), hQ1⟩
    · exact ⟨Q1, ofTable_extract_i7
        (e := ⟨"lk_pset_init", ty1, [], Env.Spec.lkPsetInitSpec, false⟩)
        (nodup_of_sigs_i7 lkStd3CleanFlagsCertMod_checkAcyclicTrie lkStd3CleanFlagsCertSpecs_sigs)
        (by dsimp only [lkStd3CleanFlagsCertSpecs]; exact List.mem_append_left _ hmemE) hF, hQ1⟩
    · exact False.elim (ofTable_notin_i7
        (not_mem_of_sigs_i7 lkLocalCtxValidateCertSpecs_sigs (by t_kernel_rfl)) hL)
    · exact False.elim (ofTable_notin_i7
        (not_mem_of_sigs_i7 lkQuotBuildCertSpecs_sigs (by t_kernel_rfl)) hQ)
    · exact ⟨Q1, ofTable_extract_i7
        (e := ⟨"lk_pset_init", ty1, [], Env.Spec.lkPsetInitSpec, false⟩)
        (nodup_of_sigs_i7 lkAddDeclChecksCertMod_checkAcyclicTrie lkAddDeclChecksCertSpecs_sigs)
        (by dsimp only [lkAddDeclChecksCertSpecs]
            exact List.mem_append_left _ (List.mem_append_left _ hmemE)) hA, hQ1⟩
    · exact False.elim (ofTable_notin_i7
        (not_mem_of_sigs_i7 lkIndWp4CertSpecs_sigs (by t_kernel_rfl)) hW)
    · exact False.elim (hni (list_mem_of_any_true_i7 (by t_kernel_rfl)))
  rcases hk with rfl | rfl
  · exact hCore (by t_kernel_rfl)
  · exact hCore (by t_kernel_rfl)

/-- Enter `"lk_pset_init"` in `lkIndPreK k Γext Ψ ro` (`k = 6 ∨ k = 7`) from
`Env.Spec.lkPsetInitSpec`. -/
theorem lkIndPreK_enter_psetInit {k : Nat} {Γext : Env} {Ψ : RoState → CodeSpecEnv}
    {ro : RoState} (hk : k = 6 ∨ k = 7) {p : BitVec 64} {m : Mem 64} {Q : Post []} {X : XPost}
    (h : Env.Spec.lkPsetInitSpec (p, ()) m Q (fun _ _ _ _ => False)) :
    lkIndPreK k Γext Ψ ro "lk_pset_init" ty1 [] (p, ()) m Q X := by
  have hmemE : ⟨"lk_pset_init", ty1, [], Env.Spec.lkPsetInitSpec, false⟩ ∈
      lkStd3CleanFlagsCertSpecs := by
    dsimp only [lkStd3CleanFlagsCertSpecs, lkEnvCertSpecs, lkEnvWhnfCertSpecs]
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_of_getElem? (i := 1) rfl))
  have hCore : ∀ (hniK : (((lkIndDecl6_fns ++ lkIndRem37_fns).take k).any
        fun g => g.name == "lk_pset_init") = false),
      lkIndPreK k Γext Ψ ro "lk_pset_init" ty1 [] (p, ()) m Q X := by
    intro hniK
    have hniK' : "lk_pset_init" ∉ ((lkIndSteps (Ψ ro)).take k).map (·.fn.name) := by
      rw [lkIndSteps_take_names_i7]; exact list_not_mem_of_any_false_i7 hniK
    dsimp only [lkIndPreK]
    rw [Env.InductiveWp5.envFold_notin _ _ "lk_pset_init" ty1 [] hniK']
    dsimp only [lkIndBaseEnv]
    rw [ite_eq_right (sym_not_mem_of_any_false_i7 (by t_kernel_rfl)),
      ite_eq_right (list_not_mem_of_any_false_i7 (by t_kernel_rfl))]
    exact ⟨Q, Or.inr (Or.inl (ofTable_enter_i7
      (nodup_of_sigs_i7 lkStd3CleanFlagsCertMod_checkAcyclicTrie lkStd3CleanFlagsCertSpecs_sigs)
      hmemE h)), fun _ _ hx => hx⟩
  rcases hk with rfl | rfl
  · exact hCore (by t_kernel_rfl)
  · exact hCore (by t_kernel_rfl)

/-- Unwrap `"lk_pset_insert"` in `lkIndPreK k Γext Ψ ro` (`k = 6 ∨ k = 7`) to
`lkPsetInsertStrongSpec`. -/
theorem lkIndPreK_unwrap_psetInsert {k : Nat} {Γext : Env} {Ψ : RoState → CodeSpecEnv}
    {ro : RoState} (hk : k = 6 ∨ k = 7) {rt ps a b : BitVec 64} {m : Mem 64} {Q : Post [i32]}
    (h : lkIndPreK k Γext Ψ ro "lk_pset_insert" ty4 [i32] (rt, ps, a, b, ()) m Q
      (fun _ _ _ _ => False)) :
    ∃ Q' : Post [i32], lkPsetInsertStrongSpec (rt, ps, a, b, ()) m Q' (fun _ _ _ _ => False) ∧
      ∀ r m', Q' r m' → Q r m' := by
  have hmem : ⟨"lk_pset_insert", ty4, [i32], lkPsetInsertStrongSpec, false⟩ ∈
      lkCoreFullCertSpecs := by
    dsimp only [lkCoreFullCertSpecs]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ (List.mem_of_getElem? (i := 6) rfl))))
  have hniK : (((lkIndDecl6_fns ++ lkIndRem37_fns).take k).any
      fun g => g.name == "lk_pset_insert") = false := by
    rcases hk with rfl | rfl <;> t_kernel_rfl
  exact lkIndPreK_unwrap_coreFull_only_i7 (k := k)
    (e := ⟨"lk_pset_insert", ty4, [i32], lkPsetInsertStrongSpec, false⟩)
    hniK (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl)
    (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl) hmem h

/-- Enter `"lk_pset_insert"` in `lkIndPreK k Γext Ψ ro` (`k = 6 ∨ k = 7`) from
`lkPsetInsertStrongSpec`. -/
theorem lkIndPreK_enter_psetInsert {k : Nat} {Γext : Env} {Ψ : RoState → CodeSpecEnv}
    {ro : RoState} (hk : k = 6 ∨ k = 7) {rt ps a b : BitVec 64} {m : Mem 64} {Q : Post [i32]}
    {X : XPost} (h : lkPsetInsertStrongSpec (rt, ps, a, b, ()) m Q (fun _ _ _ _ => False)) :
    lkIndPreK k Γext Ψ ro "lk_pset_insert" ty4 [i32] (rt, ps, a, b, ()) m Q X := by
  have hmem : ⟨"lk_pset_insert", ty4, [i32], lkPsetInsertStrongSpec, false⟩ ∈
      lkCoreFullCertSpecs := by
    dsimp only [lkCoreFullCertSpecs]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ (List.mem_of_getElem? (i := 6) rfl))))
  have hniK : (((lkIndDecl6_fns ++ lkIndRem37_fns).take k).any
      fun g => g.name == "lk_pset_insert") = false := by
    rcases hk with rfl | rfl <;> t_kernel_rfl
  exact lkIndPreK_enter_coreFull_i7 (k := k)
    (e := ⟨"lk_pset_insert", ty4, [i32], lkPsetInsertStrongSpec, false⟩)
    hniK (by t_kernel_rfl) (by t_kernel_rfl) hmem h

/-- Unwrap `"lk_pset_destroy"` in `lkIndPreK k Γext Ψ ro` (`k = 6 ∨ k = 7`) to
`lkPsetDestroySpec`. -/
theorem lkIndPreK_unwrap_psetDestroy {k : Nat} {Γext : Env} {Ψ : RoState → CodeSpecEnv}
    {ro : RoState} (hk : k = 6 ∨ k = 7) {rt ps : BitVec 64} {m : Mem 64} {Q : Post []}
    (h : lkIndPreK k Γext Ψ ro "lk_pset_destroy" ty2 [] (rt, ps, ()) m Q
      (fun _ _ _ _ => False)) :
    ∃ Q' : Post [], lkPsetDestroySpec (rt, ps, ()) m Q' (fun _ _ _ _ => False) ∧
      ∀ r m', Q' r m' → Q r m' := by
  have hmem : ⟨"lk_pset_destroy", ty2, [], lkPsetDestroySpec, false⟩ ∈ lkCoreFullCertSpecs := by
    dsimp only [lkCoreFullCertSpecs]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ (List.mem_of_getElem? (i := 3) rfl))))
  have hniK : (((lkIndDecl6_fns ++ lkIndRem37_fns).take k).any
      fun g => g.name == "lk_pset_destroy") = false := by
    rcases hk with rfl | rfl <;> t_kernel_rfl
  exact lkIndPreK_unwrap_coreFull_only_i7 (k := k)
    (e := ⟨"lk_pset_destroy", ty2, [], lkPsetDestroySpec, false⟩)
    hniK (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl)
    (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl) hmem h

/-- Enter `"lk_pset_destroy"` in `lkIndPreK k Γext Ψ ro` (`k = 6 ∨ k = 7`) from
`lkPsetDestroySpec`. -/
theorem lkIndPreK_enter_psetDestroy {k : Nat} {Γext : Env} {Ψ : RoState → CodeSpecEnv}
    {ro : RoState} (hk : k = 6 ∨ k = 7) {rt ps : BitVec 64} {m : Mem 64} {Q : Post []} {X : XPost}
    (h : lkPsetDestroySpec (rt, ps, ()) m Q (fun _ _ _ _ => False)) :
    lkIndPreK k Γext Ψ ro "lk_pset_destroy" ty2 [] (rt, ps, ()) m Q X := by
  have hmem : ⟨"lk_pset_destroy", ty2, [], lkPsetDestroySpec, false⟩ ∈ lkCoreFullCertSpecs := by
    dsimp only [lkCoreFullCertSpecs]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ (List.mem_of_getElem? (i := 3) rfl))))
  have hniK : (((lkIndDecl6_fns ++ lkIndRem37_fns).take k).any
      fun g => g.name == "lk_pset_destroy") = false := by
    rcases hk with rfl | rfl <;> t_kernel_rfl
  exact lkIndPreK_enter_coreFull_i7 (k := k)
    (e := ⟨"lk_pset_destroy", ty2, [], lkPsetDestroySpec, false⟩)
    hniK (by t_kernel_rfl) (by t_kernel_rfl) hmem h

/-! ## 2. Direct Compiled `lk_expr_check_structural` Preservation (MR 76 Bridge) -/

/-- Direct `MR 76` `lkExprCheckStructuralSafeSpec` preservation: any invariant `Inv` preserved
across `(lkDecodeModel.inv rt st rest ⋆ Eq mF)` is unconditionally preserved across
`lkExprCheckStructuralSafeSpec` for ALL return codes `rc : BitVec 32`! -/
theorem lkExprCheckStructuralSafeSpec_pres {rt e : BitVec 64} {Inv : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i32]}
    (hInv : ∀ (st : DecodeSt) (rest : BitVec 64 → Nat) (mF : Mem 64),
      (lkDecodeModel.inv rt st rest ⋆ Eq mF) m →
      ∀ m', (lkDecodeModel.inv rt st rest ⋆ Eq mF) m' → Inv m')
    (h : lkExprCheckStructuralSafeSpec (rt, e, ()) m Q (fun _ _ _ _ => False)) :
    lkExprCheckStructuralSafeSpec (rt, e, ()) m (fun r m' => Q r m' ∧ Inv m')
      (fun _ _ _ _ => False) := by
  rcases h with ⟨st, rest, eV, F, hLive, hm, hQ⟩
  obtain ⟨mF, hmEq, hF⟩ := sep_tighten_r hm
  exact ⟨st, rest, eV, Eq mF, hLive, hmEq, fun rc m' hm' =>
    ⟨hQ rc m' (sep_mono_r (fun _ heq => heq ▸ hF) hm'), hInv st rest mF hmEq m' hm'⟩⟩

/-- Lifts ANY `Γext "lk_expr_check_structural"` preservation directly into `lkIndPreK 8 Γext Ψ ro`
for `SfPrecheckLeafPres.struct_pres`! -/
theorem lkIndPre8_struct_pres {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt e : BitVec 64} {Inv : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    (hExt : ∀ {Q0 : Post [i32]},
      Γext "lk_expr_check_structural" ty2 [i32] (rt, e, ()) m Q0 (fun _ _ _ _ => False) →
      Γext "lk_expr_check_structural" ty2 [i32] (rt, e, ()) m
        (fun r m' => Q0 r m' ∧ Inv m') (fun _ _ _ _ => False))
    (hCall : Env.InductiveWp5.cSpec (lkIndPreK 8 Γext Ψ ro) "lk_expr_check_structural" ty2 [i32]
      (rt, e, ()) m Q (fun _ _ _ _ => False)) :
    Env.InductiveWp5.cSpec (lkIndPreK 8 Γext Ψ ro) "lk_expr_check_structural" ty2 [i32]
      (rt, e, ()) m (fun r m' => Q r m' ∧ Inv m') (fun _ _ _ _ => False) := by
  rcases hCall with ⟨Q0, hc, hQ0⟩
  obtain ⟨Q1, hE, hQ1⟩ := lkIndPre8_unwrap_struct hc
  exact ⟨fun r m' => Q1 r m' ∧ Inv m', lkIndPre8_enter_struct (hExt hE),
    fun r m' ⟨hq1, hi⟩ => ⟨hQ0 r m' (hQ1 r m' hq1), hi⟩⟩

/-! ## 3. Shared `MultiHeapInv` Pset+Stack Scratch Engine & `lk_ind_check_no_nested_aux` Walker -/

/-- Exact scratch-memory invariant for `find_tpl` / `for_each_offset_tpl` worklist DFS:
`ps` (`24`-B `LkPtrPairSet` header + optional `entries` buffer + allocator tail) and `stk`
(`stkCap`-byte stack buffer) sit cleanly inside `MultiHeapInv rt regs live` alongside an arbitrary
frozen `Eq mFixed` frame (`liveBase` outside `{ps, stk, entries}`). -/
@[expose] def SfPsetStkInv (rt : BitVec 64) (regs0 : List RegionEntry) (liveBase : AllocMap)
    (mFixed : Mem 64) (ps stk : BitVec 64) (m : Mem 64) : Prop :=
  ∃ (regs : List RegionEntry) (entries pCap pLen : BitVec 64)
    (pAlloc psCap stkCap : Nat),
    SameRegionsGeom regs0 regs ∧
    ps ≠ 0#64 ∧ stk ≠ 0#64 ∧ ps ≠ stk ∧
    liveBase ps = none ∧ liveBase stk = none ∧
    24 ≤ psCap ∧ psCap ≤ 2 ^ 64 ∧
    (entries = 0#64 → pAlloc = 0) ∧
    (entries ≠ 0#64 → entries ≠ ps ∧ entries ≠ stk ∧ liveBase entries = none) ∧
    let live1 := (liveBase.insert ps psCap).insert stk stkCap
    let live := if entries = 0#64 then live1 else live1.insert entries pAlloc
    (MultiHeapInv rt regs live ⋆
     lkPsetHdrMem ps entries pCap pLen ⋆ region (ps + 24#64) (psCap - 24) ⋆
     (if entries = 0#64 then emp else region entries pAlloc) ⋆
     region stk stkCap ⋆ Eq mFixed) m

end

public theorem sameRegionsGeom_trans_i7 {r1 r2 r3 : List RegionEntry}
    (h12 : SameRegionsGeom r1 r2) (h23 : SameRegionsGeom r2 r3) : SameRegionsGeom r1 r3 :=
  ⟨h23.1.trans h12.1, fun i hi1 hi3 => by
    have hi2 : i < r2.length := h12.1 ▸ hi1
    obtain ⟨a1, b1, c1⟩ := h12.2 i hi1 hi2
    obtain ⟨a2, b2, c2⟩ := h23.2 i hi2 hi3
    exact ⟨a2.trans a1, b2.trans b1, c2.trans c1⟩⟩

public theorem sameRegionsGeom_refl_i7 (r : List RegionEntry) : SameRegionsGeom r r :=
  ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩

public theorem allocMap_insert_comm_i7 (am : AllocMap) {a b : BitVec 64} {ca cb : Nat}
    (hne : a ≠ b) :
    (am.insert a ca).insert b cb = (am.insert b cb).insert a ca := by
  funext x; simp only [AllocMap.insert]
  by_cases hxb : x = b
  · subst hxb; simp [hne.symm]
  · by_cases hxa : x = a
    · subst hxa; simp [hne]
    · simp [hxb, hxa]

public theorem allocMap_erase_insert_self_i7 (am : AllocMap) {a : BitVec 64} {ca : Nat}
    (hnone : am a = none) :
    (am.insert a ca).erase a = am := by
  funext x; simp only [AllocMap.erase, AllocMap.insert]
  by_cases hxa : x = a
  · subst hxa; simp [hnone]
  · simp [hxa]

public theorem allocMap_erase_insert_ne_i7 (am : AllocMap) {a b : BitVec 64} {cb : Nat}
    (hne : a ≠ b) :
    (am.insert b cb).erase a = (am.erase a).insert b cb := by
  funext x; simp only [AllocMap.erase, AllocMap.insert]
  by_cases hxa : x = a
  · subst hxa; simp [hne]
  · by_cases hxb : x = b
    · subst hxb; simp [hne.symm]
    · simp [hxa, hxb]

private theorem lkSlot24Array_to_region_i7 :
    ∀ {p : BitVec 64} {es : List (BitVec 64 × BitVec 64 × BitVec 64)} {m : Mem 64},
      es.length * 24 ≤ 2 ^ 64 →
      lkSlot24Array p es m → region p (es.length * 24) m
  | _, [], _, _, h => by dsimp only [lkSlot24Array] at h; simpa [region_zero] using h
  | p, (a, b, c) :: rest, m, hfit, h => by
    dsimp only [lkSlot24Array] at h
    have h1 : ((cell64 p a ⋆ cell64 (p + 8#64) b ⋆ cell64 (p + 16#64) c) ⋆
        lkSlot24Array (p + 24#64) rest) m := by fperm [lkSlot24Cell] h
    have hfitR : rest.length * 24 ≤ 2 ^ 64 := by simp only [List.length_cons] at hfit; omega
    have h2 : (region p 24 ⋆ region (p + 24#64) (rest.length * 24)) m :=
      sep_mono (fun _ h24 => lkPsetHdrMem_to_reg24_i7 h24)
        (sep_mono_r (fun _ hr => lkSlot24Array_to_region_i7 hfitR hr) h1)
    have hsum : 24 + rest.length * 24 = ((a, b, c) :: rest).length * 24 := by
      simp only [List.length_cons]; omega
    exact reg_merge_i7 hsum hfit h2

private theorem lkSlot24BufFoot_to_region_i7 {entries cap : BitVec 64}
    {es : List (BitVec 64 × BitVec 64 × BitVec 64)} {allocCap : Nat} {m : Mem 64}
    (hne : entries ≠ 0#64) (hlen : es.length = cap.toNat)
    (hle : cap.toNat * 24 ≤ allocCap) (hfit : allocCap ≤ 2 ^ 64)
    (h : Runtime.ProofsHashMap.lkSlot24BufFoot entries cap es allocCap m) :
    region entries allocCap m := by
  dsimp only [Runtime.ProofsHashMap.lkSlot24BufFoot] at h
  rw [ite_eq_right hne] at h
  have h1 : (region entries (cap.toNat * 24) ⋆
      region (entries + BitVec.ofNat 64 (cap.toNat * 24)) (allocCap - cap.toNat * 24)) m :=
    sep_mono (fun _ he => by rw [← hlen]; exact lkSlot24Array_to_region_i7 (by omega) he) h
  exact reg_merge_i7 (by omega) hfit h1

public theorem lkPair64Arr_to_region_i7 :
    ∀ {p : BitVec 64} {slots : List (BitVec 64 × BitVec 64)} {m : Mem 64},
      slots.length * 16 ≤ 2 ^ 64 →
      lkPair64Arr p slots m → region p (slots.length * 16) m
  | _, [], _, _, h => by dsimp only [lkPair64Arr] at h; simpa [region_zero] using h
  | p, (a, b) :: rest, m, hfit, h => by
    dsimp only [lkPair64Arr] at h
    have h1 : ((cell64 p a ⋆ cell64 (p + 8#64) b) ⋆ lkPair64Arr (p + 16#64) rest) m := by fperm h
    have h16 : ∀ mx, (cell64 p a ⋆ cell64 (p + 8#64) b) mx → region p 16 mx := fun mx hmx =>
      reg_merge_i7 (n1 := 8) (n2 := 8) (n := 16) rfl (by decide)
        (sep_mono (fun _ ha => cell_to_region (b := 8) ha)
          (sep_mono_r (fun _ hb => cell_to_region (b := 8) hb) hmx))
    have hfitR : rest.length * 16 ≤ 2 ^ 64 := by simp only [List.length_cons] at hfit; omega
    have h2 : (region p 16 ⋆ region (p + 16#64) (rest.length * 16)) m :=
      sep_mono h16 (sep_mono_r (fun _ hr => lkPair64Arr_to_region_i7 hfitR hr) h1)
    have hsum : 16 + rest.length * 16 = ((a, b) :: rest).length * 16 := by
      simp only [List.length_cons]; omega
    exact reg_merge_i7 hsum hfit h2

public theorem sep_same_dom_compl_eq_i7 {dom : BitVec 64 → Prop}
    {mA mB mR1 mR2 m : Mem 64}
    (hA : ∀ k, k ∈ mA ↔ dom k) (hB : ∀ k, k ∈ mB ↔ dom k)
    (hu1 : mA.union mR1 = m) (hd1 : mA.inter mR1 = ∅)
    (hu2 : mB.union mR2 = m) (hd2 : mB.inter mR2 = ∅) : mR1 = mR2 := by
  apply Std.ExtHashMap.ext_getElem?; intro k
  by_cases hk : dom k
  · have h1 : k ∉ mR1 := fun hr =>
      (Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hd1 k)
        (by rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨(hA k).mpr hk, hr⟩)
    have h2 : k ∉ mR2 := fun hr =>
      (Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hd2 k)
        (by rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨(hB k).mpr hk, hr⟩)
    rw [Std.ExtHashMap.getElem?_eq_none h1, Std.ExtHashMap.getElem?_eq_none h2]
  · have hnA : k ∉ mA := fun h => hk ((hA k).mp h)
    have hnB : k ∉ mB := fun h => hk ((hB k).mp h)
    have e1 : m[k]? = mR1[k]? := by
      rw [← hu1, Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union,
        Std.ExtHashMap.getElem?_eq_none hnA, Option.or_none]
    have e2 : m[k]? = mR2[k]? := by
      rw [← hu2, Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union,
        Std.ExtHashMap.getElem?_eq_none hnB, Option.or_none]
    exact e1.symm.trans e2

public theorem sep_same_region_sub_i7 {a : BitVec 64} {n1 n2 : Nat} {P R1 R2 : Mem 64 → Prop}
    {m : Mem 64} (hle : n1 ≤ n2) (hfit : n2 ≤ 2 ^ 64)
    (hP : ∀ mx, P mx → region a n1 mx)
    (hm1 : (P ⋆ R1) m) (hm2 : (region a n2 ⋆ R2) m) :
    ∃ (mTail mR2 : Mem 64),
      (P ⋆ (Eq mTail ⋆ Eq mR2)) m ∧ region (a + BitVec.ofNat 64 n1) (n2 - n1) mTail ∧ R2 mR2 ∧
      ∀ P' m', (∀ mx, P' mx → region a n1 mx) → (P' ⋆ (Eq mTail ⋆ Eq mR2)) m' →
        (region a n2 ⋆ R2) m' ∧ (P' ⋆ R1) m' := by
  have hsum : n1 + (n2 - n1) = n2 := by omega
  have hSplitEq : region a n2 = (region a n1 ⋆ region (a + BitVec.ofNat 64 n1) (n2 - n1)) :=
    (region_merge_eq (a := a) (n1 := n1) (n2 := n2 - n1) (n := n2) hsum hfit).symm
  have hSplitA : (region a n1 ⋆ (region (a + BitVec.ofNat 64 n1) (n2 - n1) ⋆ R2)) m := by
    rw [hSplitEq] at hm2; fperm hm2
  obtain ⟨mLo, mTR, hu2, hd2, hLo, hTR⟩ := sep_iff.mp hSplitA
  obtain ⟨mTail, mR2, huTR, hdTR, hTail, hR2⟩ := sep_iff.mp hTR
  obtain ⟨mP, mR1, hu1, hd1, hPm, hR1m⟩ := sep_iff.mp hm1
  have hEqRest : mR1 = mTR := sep_same_dom_compl_eq_i7
    (region_mem_iff (hP mP hPm)) (region_mem_iff hLo) hu1 hd1 hu2 hd2
  refine ⟨mTail, mR2, ?_, hTail, hR2, fun P' m' hP' hm' => ?_⟩
  · exact sep_iff.mpr ⟨mP, mTR, hEqRest ▸ hu1, hEqRest ▸ hd1, hPm,
      sep_iff.mpr ⟨mTail, mR2, huTR, hdTR, rfl, rfl⟩⟩
  · obtain ⟨mP', mTR', hu', hd', hP'm, hTR'⟩ := sep_iff.mp hm'
    obtain ⟨mT', mR2', huT', _, rfl, rfl⟩ := sep_iff.mp hTR'
    have hTR_eq : mTR' = mTR := by rw [← huT', huTR]
    have hPR1 : (P' ⋆ R1) m' :=
      sep_iff.mpr ⟨mP', mR1, by rw [hEqRest, ← hTR_eq]; exact hu',
        by rw [hEqRest, ← hTR_eq]; exact hd', hP'm, hR1m⟩
    have h2a : ((region a n1 ⋆ region (a + BitVec.ofNat 64 n1) (n2 - n1)) ⋆ R2) m' := by
      have t : (region a n1 ⋆ (region (a + BitVec.ofNat 64 n1) (n2 - n1) ⋆ R2)) m' :=
        sep_iff.mpr ⟨mP', mTR', hu', hd', hP' mP' hP'm, hTR_eq ▸ hTR⟩
      fperm t
    have hReg2 : (region a n2 ⋆ R2) m' := by rw [hSplitEq]; exact h2a
    exact ⟨hReg2, hPR1⟩

public section

/-! ## 3b. Direct `SfPsetStkInv` Transition Lemmas & Full `lkIndCheckNoNestedAuxSpec` Walker -/

private theorem mem_union_iff_i7 {m1 m2 : Mem 64} {k : BitVec 64} :
    k ∈ m1.union m2 ↔ k ∈ m1 ∨ k ∈ m2 := by
  simp only [Std.ExtHashMap.mem_iff_isSome_getElem?, Std.ExtHashMap.union_eq,
    Std.ExtHashMap.getElem?_union]
  cases m1[k]? <;> cases m2[k]? <;> simp

private theorem sep_two_region_dom_i7 {a b : BitVec 64} {na nb : Nat} {P1 P2 Q1 Q2 : Mem 64 → Prop}
    {m1 m2 : Mem 64} (hP1 : ∀ mx, P1 mx → region a na mx) (hP2 : ∀ mx, P2 mx → region a na mx)
    (hQ1 : ∀ mx, Q1 mx → region b nb mx) (hQ2 : ∀ mx, Q2 mx → region b nb mx)
    (hm1 : (P1 ⋆ Q1) m1) (hm2 : (P2 ⋆ Q2) m2) : ∀ k, k ∈ m1 ↔ k ∈ m2 := by
  obtain ⟨m1a, m1b, hu1, _, hp1, hq1⟩ := sep_iff.mp hm1
  obtain ⟨m2a, m2b, hu2, _, hp2, hq2⟩ := sep_iff.mp hm2
  intro k
  rw [← hu1, ← hu2, mem_union_iff_i7, mem_union_iff_i7,
    region_mem_iff (hP1 m1a hp1), region_mem_iff (hP2 m2a hp2),
    region_mem_iff (hQ1 m1b hq1), region_mem_iff (hQ2 m2b hq2)]

/-- `lkPsetInsertStrongSpec` preserves `SfPsetStkInv` across ALL 3 outcomes (`0`, `1`, `2`),
including table creation and rehash! -/
theorem sfPsetStk_psetInsert_pres {rt ps stk a b : BitVec 64}
    {regs0 : List RegionEntry} {liveBase : AllocMap} {mFixed m : Mem 64} {Q : Post [i32]}
    (hInv : SfPsetStkInv rt regs0 liveBase mFixed ps stk m)
    (hIns : lkPsetInsertStrongSpec (rt, ps, a, b, ()) m Q (fun _ _ _ _ => False)) :
    lkPsetInsertStrongSpec (rt, ps, a, b, ()) m
      (fun r m' => Q r m' ∧ SfPsetStkInv rt regs0 liveBase mFixed ps stk m')
      (fun _ _ _ _ => False) := by
  rcases hInv with ⟨regsI, entriesI, pCapI, pLenI, pAllocI, psCap, stkCap,
    hGeomI, hpsNe, hstkNe, hpsStk, hlp, hls, h24, hpsFit, he0I, heNeI, hmInv⟩
  dsimp only at hmInv
  rcases hIns with ⟨regs, live, entries, cap, len, es, allocCap, R, hEcIff, hEnWf, hmIns, hBody⟩
  obtain ⟨mR, hmInsEq, hRm⟩ := sep_tighten_r hmIns
  let live1 : AllocMap := (liveBase.insert ps psCap).insert stk stkCap
  let liveI : AllocMap := if entriesI = 0#64 then live1 else live1.insert entriesI pAllocI
  have hmInv' : (MultiHeapInv rt regsI liveI ⋆
      ((lkPsetHdrMem ps entriesI pCapI pLenI ⋆
        (if entriesI = 0#64 then emp else region entriesI pAllocI)) ⋆
       (region (ps + 24#64) (psCap - 24) ⋆ region stk stkCap ⋆ Eq mFixed))) m := by fperm hmInv
  obtain ⟨mMh1, hmInvMhEq, hmRestInv⟩ := sep_tighten_r hmInv'
  have hmIns' : (MultiHeapInv rt regs live ⋆
      ((lkPsetHdrMem ps entries cap len ⋆
        Runtime.ProofsHashMap.lkSlot24BufFoot entries cap es allocCap) ⋆ Eq mR)) m := by
    fperm hmInsEq
  obtain ⟨mMh2, hmInsMhEq, hmRestIns⟩ := sep_tighten_r hmIns'
  obtain ⟨hRegsEq, hLiveEq, hMhRestEq⟩ := multiHeapInv_det_split hmInvMhEq hmInsMhEq
  subst hRegsEq; subst hLiveEq; subst hMhRestEq
  have hEntEq : entries = entriesI := sfCell64_agree
    (by dsimp only [lkPsetHdrMem] at hmRestIns; fperm hmRestIns)
    (by dsimp only [lkPsetHdrMem] at hmRestInv; fperm hmRestInv)
  subst hEntEq
  have hAllocEq : entries ≠ 0#64 → allocCap = pAllocI := fun hne => by
    have h1 : liveI entries = some allocCap := (hEnWf hne).2.2.2.2.2
    have h2 : liveI entries = some pAllocI := by
      dsimp only [liveI]; rw [ite_eq_right hne]; simp [AllocMap.insert]
    exact Option.some.inj (h1.symm.trans h2)
  obtain ⟨mA1, mB1, hu1, hd1, hA1, hB1⟩ := sep_iff.mp hmRestIns
  obtain ⟨mA2, mB2, hu2, hd2, hA2, hB2⟩ := sep_iff.mp hmRestInv
  subst hB1
  have hRFrame : (region (ps + 24#64) (psCap - 24) ⋆ region stk stkCap ⋆ Eq mFixed) mR := by
    have hDom : ∀ k, k ∈ mA1 ↔ k ∈ mA2 := by
      by_cases he0 : entries = 0#64
      · have h1 : ∀ mx, (lkPsetHdrMem ps entries cap len ⋆
            Runtime.ProofsHashMap.lkSlot24BufFoot entries cap es allocCap) mx → region ps 24 mx :=
          fun mx hx => by
            dsimp only [Runtime.ProofsHashMap.lkSlot24BufFoot] at hx
            rw [ite_eq_left he0, sep_emp] at hx; exact lkPsetHdrMem_to_reg24_i7 hx
        have h2 : ∀ mx, (lkPsetHdrMem ps entries pCapI pLenI ⋆
            (if entries = 0#64 then emp else region entries pAllocI)) mx → region ps 24 mx :=
          fun mx hx => by rw [ite_eq_left he0, sep_emp] at hx; exact lkPsetHdrMem_to_reg24_i7 hx
        intro k; rw [region_mem_iff (h1 mA1 hA1), region_mem_iff (h2 mA2 hA2)]
      · have hac := hAllocEq he0
        have hw := hEnWf he0
        exact sep_two_region_dom_i7
          (fun _ hx => lkPsetHdrMem_to_reg24_i7 hx) (fun _ hx => lkPsetHdrMem_to_reg24_i7 hx)
          (fun _ hx => hac ▸ lkSlot24BufFoot_to_region_i7 he0 hw.1 hw.2.2.2.1 hw.2.2.2.2.1 hx)
          (fun _ hx => by rw [ite_eq_right he0] at hx; exact hx) hA1 hA2
    have hEq := sep_same_dom_compl_eq_i7 hDom (fun _ => Iff.rfl) hu1 hd1 hu2 hd2
    exact hEq ▸ hB2
  refine ⟨regsI, liveI, entries, cap, len, es, allocCap, Eq mR, hEcIff, hEnWf, hmInsEq, ?_⟩
  by_cases hHit : entries ≠ 0#64 ∧
      lkPsetProbeAux es (cap - 1#64) a b (lkHashPair a b &&& (cap - 1#64)) cap.toNat = true
  · rw [ite_eq_left hHit] at hBody ⊢
    exact ⟨hBody, regsI, entries, pCapI, pLenI, pAllocI, psCap, stkCap,
      hGeomI, hpsNe, hstkNe, hpsStk, hlp, hls, h24, hpsFit, he0I, heNeI, hmInv⟩
  · rw [ite_eq_right hHit] at hBody ⊢
    intro r m' hPost
    refine ⟨hBody r m' ?_, ?_⟩
    · rcases hPost with ⟨hr, hc, hm'⟩ | ⟨r1, l1, e1, c1, es1, ac1, hg1, h1, h2, h3, h4, h5, h6,
        h7, h8, h9, h10, h11, hM⟩
      · exact Or.inl ⟨hr, hc, sep_mono_r (fun _ h => h ▸ hRm) hm'⟩
      · refine Or.inr ⟨r1, l1, e1, c1, es1, ac1, hg1, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
          h11, ?_⟩
        cases hp : lkPsetInsProbe es1 c1 a b with
        | none => rw [hp] at hM; exact ⟨hM.1, sep_mono_r (fun _ h => h ▸ hRm) hM.2⟩
        | some o => cases o with
          | none => rw [hp] at hM; exact ⟨hM.1, sep_mono_r (fun _ h => h ▸ hRm) hM.2⟩
          | some dst =>
            rw [hp] at hM
            exact ⟨hM.1, hM.2.1, hM.2.2.1, sep_mono_r (fun _ h => h ▸ hRm) hM.2.2.2⟩
    · rcases hPost with ⟨_, _, hm'⟩ | ⟨r1, l1, e1, c1, es1, ac1, hg1, he1Ne, hc1Ne, hes1, hc1Lt,
        hle1, hfit1, hl1e1, _, _, hNoReh, hReh, hM⟩
      · have hm'f : (MultiHeapInv rt regsI liveI ⋆ lkPsetHdrMem ps entries cap len ⋆
            (if entries = 0#64 then emp else region entries pAllocI) ⋆
            region (ps + 24#64) (psCap - 24) ⋆ region stk stkCap ⋆ Eq mFixed) m' := by
          have hm1 := sep_mono_r (fun _ h => h ▸ hRFrame) hm'
          by_cases he0 : entries = 0#64
          · dsimp only [Runtime.ProofsHashMap.lkSlot24BufFoot] at hm1
            rw [ite_eq_left he0] at hm1 ⊢; fperm hm1
          · rw [ite_eq_right he0]
            have hw := hEnWf he0; have hac := hAllocEq he0
            have hm2 : (Runtime.ProofsHashMap.lkSlot24BufFoot entries cap es allocCap ⋆
                (MultiHeapInv rt regsI liveI ⋆ lkPsetHdrMem ps entries cap len ⋆
                  region (ps + 24#64) (psCap - 24) ⋆ region stk stkCap ⋆ Eq mFixed)) m' := by
              fperm hm1
            have hm3 := sep_mono (fun _ hf =>
              hac ▸ lkSlot24BufFoot_to_region_i7 he0 hw.1 hw.2.2.2.1 hw.2.2.2.2.1 hf) hm2
            fperm hm3
        exact ⟨regsI, entries, cap, len, pAllocI, psCap, stkCap, hGeomI, hpsNe, hstkNe, hpsStk,
          hlp, hls, h24, hpsFit, he0I, heNeI, by dsimp only; fperm hm'f⟩
      · have hLiveAndNe : l1 = live1.insert e1 ac1 ∧ e1 ≠ ps ∧ e1 ≠ stk ∧ liveBase e1 = none := by
          by_cases hGrow : cap = 0#64 ∨ cap.ult ((len + 1#64) * 2#64) = true
          · obtain ⟨hNone, _, _, hl1Eq⟩ := hReh hGrow
            have hnePs : e1 ≠ ps := by
              intro hEq
              have hS : liveI e1 = some psCap := by
                rw [hEq]; dsimp only [liveI]
                by_cases he0 : entries = 0#64
                · rw [ite_eq_left he0]; dsimp only [live1]
                  rw [allocMap_insert_comm_i7 _ hpsStk]; simp [AllocMap.insert]
                · rw [ite_eq_right he0]
                  have hne := (heNeI he0).1
                  simp [AllocMap.insert, hne.symm, live1, hpsStk]
              rw [hS] at hNone; cases hNone
            have hneStk : e1 ≠ stk := by
              intro hEq
              have hS : liveI e1 = some stkCap := by
                rw [hEq]; dsimp only [liveI]
                by_cases he0 : entries = 0#64
                · rw [ite_eq_left he0]; simp [live1]
                · rw [ite_eq_right he0]
                  have hne := (heNeI he0).2.1
                  simp [AllocMap.insert, hne.symm, live1]
              rw [hS] at hNone; cases hNone
            have hlb : liveBase e1 = none := by
              by_cases hne0 : entries = 0#64
              · dsimp only [liveI] at hNone; rw [ite_eq_left hne0] at hNone
                simp [live1, AllocMap.insert, hnePs, hneStk] at hNone; exact hNone
              · dsimp only [liveI] at hNone; rw [ite_eq_right hne0] at hNone
                by_cases hee : e1 = entries
                · rw [hee]; exact (heNeI hne0).2.2
                · simp [live1, AllocMap.insert, hee, hnePs, hneStk] at hNone; exact hNone
            have hl1Clean : l1 = live1.insert e1 ac1 := by
              rw [hl1Eq]; dsimp only [liveI]
              by_cases he0 : entries = 0#64
              · rw [ite_eq_left he0, ite_eq_left he0]
              · rw [ite_eq_right he0, ite_eq_right he0]
                have hene : e1 ≠ entries := by
                  intro hEq
                  have hS : (live1.insert entries pAllocI) e1 = some pAllocI := by
                    rw [hEq]; simp [AllocMap.insert]
                  dsimp only [liveI] at hNone; rw [ite_eq_right he0, hS] at hNone; cases hNone
                have hNone1 : live1 entries = none := by
                  have ⟨h1, h2, h3⟩ := heNeI he0
                  simp [live1, AllocMap.insert, h1, h2, h3]
                rw [allocMap_erase_insert_ne_i7 _ hene.symm,
                  allocMap_erase_insert_self_i7 _ hNone1]
            exact ⟨hl1Clean, hnePs, hneStk, hlb⟩
          · have ⟨hcNe, hUltF⟩ := not_or.mp hGrow
            obtain ⟨_, hl1Eq, he1Eq, _, _, hac1Eq⟩ := hNoReh hcNe (Bool.eq_false_iff.mpr hUltF)
            have heNe : entries ≠ 0#64 := fun h0 => hcNe (hEcIff.mp h0)
            subst he1Eq
            have hac := hAllocEq heNe
            subst hac1Eq; subst hac
            exact ⟨by rw [hl1Eq]; dsimp only [liveI]; rw [ite_eq_right heNe], heNeI heNe⟩
        obtain ⟨hl1Eq, hnePs, hneStk, hlb⟩ := hLiveAndNe
        have hBuild : ∀ {len' es'}, es'.length = c1.toNat →
            (MultiHeapInv rt r1 l1 ⋆ lkPsetHdrMem ps e1 c1 len' ⋆
              Runtime.ProofsHashMap.lkSlot24BufFoot e1 c1 es' ac1 ⋆ Eq mR) m' →
            SfPsetStkInv rt regs0 liveBase mFixed ps stk m' := fun {len' es'} hlen' hmOut => by
          have hm1 := sep_mono_r (fun _ h => h ▸ hRFrame) hmOut
          have hm2 : (Runtime.ProofsHashMap.lkSlot24BufFoot e1 c1 es' ac1 ⋆
              (MultiHeapInv rt r1 l1 ⋆ lkPsetHdrMem ps e1 c1 len' ⋆
                region (ps + 24#64) (psCap - 24) ⋆ region stk stkCap ⋆ Eq mFixed)) m' := by
            fperm hm1
          have hm3 := sep_mono (fun _ hf =>
            lkSlot24BufFoot_to_region_i7 he1Ne hlen' hle1 hfit1 hf) hm2
          refine ⟨r1, e1, c1, len', ac1, psCap, stkCap, sameRegionsGeom_trans_i7 hGeomI hg1,
            hpsNe, hstkNe, hpsStk, hlp, hls, h24, hpsFit, fun h => absurd h he1Ne,
            fun _ => ⟨hnePs, hneStk, hlb⟩, ?_⟩
          dsimp only; rw [ite_eq_right he1Ne, ite_eq_right he1Ne, ← hl1Eq]; fperm hm3
        cases hp : lkPsetInsProbe es1 c1 a b with
        | none => rw [hp] at hM; exact hBuild hes1 hM.2
        | some o => cases o with
          | none => rw [hp] at hM; exact hBuild hes1 hM.2
          | some dst =>
            rw [hp] at hM; exact hBuild (by simp [hes1]) hM.2.2.2

/-- `c0MheapReallocSpec (rt, stk, newSz)` preserves `SfPsetStkInv` across BOTH OOM (`np = 0`)
and stack reallocation (`np ≠ 0`), leaving `ps`, `ps.entries`, and `Eq mFixed` untouched! -/
theorem sfPsetStk_realloc_pres {rt ps stk newSz : BitVec 64}
    {regs0 : List RegionEntry} {liveBase : AllocMap} {mFixed m : Mem 64} {Q : Post ty1}
    (hNz : newSz ≠ 0#64)
    (hInv : SfPsetStkInv rt regs0 liveBase mFixed ps stk m)
    (hRe : c0MheapReallocSpec (rt, stk, newSz, ()) m Q (fun _ _ _ _ => False)) :
    c0MheapReallocSpec (rt, stk, newSz, ()) m
      (fun (np, ()) m' => Q (np, ()) m' ∧
        (np = 0#64 → SfPsetStkInv rt regs0 liveBase mFixed ps stk m') ∧
        (np ≠ 0#64 → SfPsetStkInv rt regs0 liveBase mFixed ps np m'))
      (fun _ _ _ _ => False) := by
  rcases hInv with ⟨regsI, entriesI, pCapI, pLenI, pAllocI, psCap, stkCap,
    hGeomI, hpsNe, hstkNe, hpsStk, hlp, hls, h24, hpsFit, he0I, heNeI, hmInv⟩
  dsimp only at hmInv
  dsimp only [c0MheapReallocSpec] at hRe ⊢
  rw [ite_eq_right hstkNe] at hRe ⊢
  rcases hRe with ⟨regs, live, R, oldCap, bs, hLiveStk, hBsLen, hmRe, hBody⟩
  rw [ite_eq_right hNz] at hBody
  obtain ⟨mR, hmReEq, hRm⟩ := sep_tighten_r hmRe
  let live1 : AllocMap := (liveBase.insert ps psCap).insert stk stkCap
  let liveI : AllocMap := if entriesI = 0#64 then live1 else live1.insert entriesI pAllocI
  have hmInv' : (MultiHeapInv rt regsI liveI ⋆
      (region stk stkCap ⋆
        (lkPsetHdrMem ps entriesI pCapI pLenI ⋆ region (ps + 24#64) (psCap - 24) ⋆
          (if entriesI = 0#64 then emp else region entriesI pAllocI) ⋆ Eq mFixed))) m := by
    fperm hmInv
  obtain ⟨mMh1, hmInvMhEq, hmRestInv⟩ := sep_tighten_r hmInv'
  have hmRe' : (MultiHeapInv rt regs live ⋆ (bytes stk bs ⋆ Eq mR)) m := by fperm hmReEq
  obtain ⟨mMh2, hmReMhEq, hmRestRe⟩ := sep_tighten_r hmRe'
  obtain ⟨hRegsEq, hLiveEq, hMhRestEq⟩ := multiHeapInv_det_split hmInvMhEq hmReMhEq
  subst hRegsEq; subst hLiveEq; subst hMhRestEq
  have hCapEq : oldCap = stkCap := by
    have hS : liveI stk = some stkCap := by
      dsimp only [liveI]
      by_cases he0 : entriesI = 0#64
      · rw [ite_eq_left he0]; simp [live1]
      · rw [ite_eq_right he0]
        have hne := (heNeI he0).2.1
        simp [AllocMap.insert, hne.symm, live1]
    exact Option.some.inj (hLiveStk.symm.trans hS)
  subst hCapEq
  obtain ⟨mA1, mB1, hu1, hd1, hA1, hB1⟩ := sep_iff.mp hmRestRe
  obtain ⟨mA2, mB2, hu2, hd2, hA2, hB2⟩ := sep_iff.mp hmRestInv
  subst hB1
  have hRFrame : (lkPsetHdrMem ps entriesI pCapI pLenI ⋆ region (ps + 24#64) (psCap - 24) ⋆
      (if entriesI = 0#64 then emp else region entriesI pAllocI) ⋆ Eq mFixed) mR := by
    have hReg1 : region stk oldCap mA1 := ⟨bs, hBsLen, hA1.symm⟩
    have hEq := sep_same_dom_compl_eq_i7
      (region_mem_iff hReg1) (region_mem_iff hA2) hu1 hd1 hu2 hd2
    exact hEq ▸ hB2
  refine ⟨regsI, liveI, Eq mR, oldCap, bs, hLiveStk, hBsLen, hmReEq, ?_⟩
  rw [ite_eq_right hNz]
  intro p' m' hPost
  refine ⟨hBody p' m' ?_, fun hp0 => ?_, fun hpNe => ?_⟩
  · rcases hPost with ⟨rfl, hoom, hm'⟩ | ⟨r', nc, bs', hg, h1, h2, h3, h4, h5, h6, h7, h8, h9,
      h10, hm'⟩
    · exact Or.inl ⟨rfl, hoom, sep_mono_r (fun _ h => h ▸ hRm) hm'⟩
    · exact Or.inr ⟨r', nc, bs', hg, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
        sep_mono_r (fun _ h => h ▸ hRm) hm'⟩
  · subst hp0
    rcases hPost with ⟨_, _, hm'⟩ | ⟨_, _, _, _, hne, _⟩
    · have hm1 := sep_mono_r (fun _ h => h ▸ hRFrame) hm'
      have hm2 : (bytes stk bs ⋆
          (MultiHeapInv rt regsI liveI ⋆ lkPsetHdrMem ps entriesI pCapI pLenI ⋆
            region (ps + 24#64) (psCap - 24) ⋆
            (if entriesI = 0#64 then emp else region entriesI pAllocI) ⋆ Eq mFixed)) m' := by
        fperm hm1
      have hm3 := sep_mono (P' := region stk oldCap) (fun _ hb => ⟨bs, hBsLen, hb.symm⟩) hm2
      exact ⟨regsI, entriesI, pCapI, pLenI, pAllocI, psCap, oldCap, hGeomI, hpsNe, hstkNe,
        hpsStk, hlp, hls, h24, hpsFit, he0I, heNeI, by dsimp only; fperm hm3⟩
    · exact absurd rfl hne
  · rcases hPost with ⟨rfl, _, _⟩ | ⟨r', nc, bs', hg, _, _, _, _, _, _, _, hNone, hBs'Len, _, hm'⟩
    · exact absurd rfl hpNe
    · have hEr : liveI.erase stk =
          if entriesI = 0#64 then liveBase.insert ps psCap
          else (liveBase.insert ps psCap).insert entriesI pAllocI := by
        dsimp only [liveI, live1]
        have hNoneStk : (liveBase.insert ps psCap) stk = none := by
          simp [AllocMap.insert, hpsStk.symm, hls]
        by_cases he0 : entriesI = 0#64
        · rw [ite_eq_left he0, ite_eq_left he0, allocMap_erase_insert_self_i7 _ hNoneStk]
        · rw [ite_eq_right he0, ite_eq_right he0,
            allocMap_erase_insert_ne_i7 _ (heNeI he0).2.1.symm,
            allocMap_erase_insert_self_i7 _ hNoneStk]
      have hpsNp : ps ≠ p' := by
        intro hEq; subst hEq
        have hS : (liveI.erase stk) ps = some psCap := by
          rw [hEr]
          by_cases he0 : entriesI = 0#64
          · rw [ite_eq_left he0]; simp [AllocMap.insert]
          · rw [ite_eq_right he0]; simp [AllocMap.insert, (heNeI he0).1.symm]
        rw [hS] at hNone; cases hNone
      have hlbNp : liveBase p' = none := by
        rw [hEr] at hNone
        by_cases he0 : entriesI = 0#64
        · rw [ite_eq_left he0] at hNone
          simp [AllocMap.insert, hpsNp.symm] at hNone; exact hNone
        · rw [ite_eq_right he0] at hNone
          by_cases hep : p' = entriesI
          · subst hep; exact (heNeI he0).2.2
          · simp [AllocMap.insert, hep, hpsNp.symm] at hNone; exact hNone
      have heNp : entriesI ≠ 0#64 → entriesI ≠ p' := fun he0 hEq => by
        subst hEq; rw [hEr, ite_eq_right he0] at hNone
        simp [AllocMap.insert] at hNone
      have hLiveNew : (liveI.erase stk).insert p' nc =
          if entriesI = 0#64 then (liveBase.insert ps psCap).insert p' nc
          else ((liveBase.insert ps psCap).insert p' nc).insert entriesI pAllocI := by
        rw [hEr]
        by_cases he0 : entriesI = 0#64
        · rw [ite_eq_left he0, ite_eq_left he0]
        · rw [ite_eq_right he0, ite_eq_right he0, allocMap_insert_comm_i7 _ (heNp he0)]
      have hm1 := sep_mono_r (fun _ h => h ▸ hRFrame) hm'
      have hm2 : (bytes p' bs' ⋆
          (MultiHeapInv rt r' ((liveI.erase stk).insert p' nc) ⋆
            lkPsetHdrMem ps entriesI pCapI pLenI ⋆ region (ps + 24#64) (psCap - 24) ⋆
            (if entriesI = 0#64 then emp else region entriesI pAllocI) ⋆ Eq mFixed)) m' := by
        fperm hm1
      have hm3 := sep_mono (P' := region p' nc) (fun _ hb => ⟨bs', hBs'Len, hb.symm⟩) hm2
      refine ⟨r', entriesI, pCapI, pLenI, pAllocI, psCap, nc, sameRegionsGeom_trans_i7 hGeomI hg,
        hpsNe, hpNe, hpsNp, hlp, hlbNp, h24, hpsFit, he0I,
        fun he0 => ⟨(heNeI he0).1, heNp he0, (heNeI he0).2.2⟩, ?_⟩
      dsimp only; rw [← hLiveNew]; fperm hm3

/-- Teardown of `SfPsetStkInv` (`c0MheapFreeSpec(stk)` → `lkPsetDestroySpec(ps)` →
`c0MheapFreeSpec(ps)`): restores exact `(MultiHeapInv rt regs' liveBase ⋆ Eq mFixed)` with
`SameRegionsGeom regs0 regs'`! -/
theorem sfPsetStk_exit_pres {rt ps stk : BitVec 64}
    {regs0 : List RegionEntry} {liveBase : AllocMap} {mFixed m : Mem 64} {Q : Post []}
    (hInv : SfPsetStkInv rt regs0 liveBase mFixed ps stk m)
    (hExit : lkCps c0MheapFreeSpec (rt, stk, ()) (fun () =>
      lkCps lkPsetDestroySpec (rt, ps, ()) (fun () =>
      lkCps c0MheapFreeSpec (rt, ps, ()) Q)) m) :
    lkCps c0MheapFreeSpec (rt, stk, ()) (fun () =>
      lkCps lkPsetDestroySpec (rt, ps, ()) (fun () =>
      lkCps c0MheapFreeSpec (rt, ps, ()) (fun () m' =>
        Q () m' ∧ ∃ regs', SameRegionsGeom regs0 regs' ∧
          (MultiHeapInv rt regs' liveBase ⋆ Eq mFixed) m'))) m := by
  rcases hInv with ⟨regsI, entriesI, pCapI, pLenI, pAllocI, psCap, stkCap,
    hGeomI, hpsNe, hstkNe, hpsStk, hlp, hls, h24, hpsFit, he0I, heNeI, hmInv⟩
  dsimp only at hmInv
  let live1 : AllocMap := (liveBase.insert ps psCap).insert stk stkCap
  let liveI : AllocMap := if entriesI = 0#64 then live1 else live1.insert entriesI pAllocI
  -- Step 1: `c0MheapFreeSpec (rt, stk, ())`
  dsimp only [lkCps, c0MheapFreeSpec] at hExit ⊢
  rcases hExit with ⟨regsF1, liveF1, RF1, hF1br⟩
  rw [ite_eq_right hstkNe] at hF1br
  rcases hF1br with ⟨capF1, hLiveF1, hmF1, hkF1⟩
  obtain ⟨mRF1, hmF1Eq, hRF1m⟩ := sep_tighten_r hmF1
  have hmInv1 : (MultiHeapInv rt regsI liveI ⋆
      (region stk stkCap ⋆
        (lkPsetHdrMem ps entriesI pCapI pLenI ⋆ region (ps + 24#64) (psCap - 24) ⋆
          (if entriesI = 0#64 then emp else region entriesI pAllocI) ⋆ Eq mFixed))) m := by
    fperm hmInv
  obtain ⟨_, hmInv1Eq, hmInv1R⟩ := sep_tighten_r hmInv1
  obtain ⟨_, hmF1MhEq, hmF1R⟩ := sep_tighten_r (by fperm hmF1Eq : (MultiHeapInv rt regsF1 liveF1 ⋆
    (region stk capF1 ⋆ Eq mRF1)) m)
  obtain ⟨hR1Eq, hL1Eq, hM1Eq⟩ := multiHeapInv_det_split hmInv1Eq hmF1MhEq
  subst hR1Eq; subst hL1Eq; subst hM1Eq
  have hCapF1 : capF1 = stkCap := by
    have hS : liveI stk = some stkCap := by
      dsimp only [liveI]
      by_cases he0 : entriesI = 0#64
      · rw [ite_eq_left he0]; simp [live1]
      · rw [ite_eq_right he0]; simp [AllocMap.insert, (heNeI he0).2.1.symm, live1]
    exact Option.some.inj (hLiveF1.symm.trans hS)
  subst hCapF1
  obtain ⟨mA1, mB1, hu1, hd1, hA1, hB1⟩ := sep_iff.mp hmF1R
  obtain ⟨mA2, mB2, hu2, hd2, hA2, hB2⟩ := sep_iff.mp hmInv1R
  subst hB1
  have hRF1Frame : (lkPsetHdrMem ps entriesI pCapI pLenI ⋆ region (ps + 24#64) (psCap - 24) ⋆
      (if entriesI = 0#64 then emp else region entriesI pAllocI) ⋆ Eq mFixed) mRF1 :=
    (sep_same_dom_compl_eq_i7 (region_mem_iff hA1) (region_mem_iff hA2) hu1 hd1 hu2 hd2) ▸ hB2
  have hLiveAfterStk : liveI.erase stk =
      if entriesI = 0#64 then liveBase.insert ps psCap
      else (liveBase.insert ps psCap).insert entriesI pAllocI := by
    dsimp only [liveI, live1]
    have hNoneStk : (liveBase.insert ps psCap) stk = none := by
      simp [AllocMap.insert, hpsStk.symm, hls]
    by_cases he0 : entriesI = 0#64
    · rw [ite_eq_left he0, ite_eq_left he0, allocMap_erase_insert_self_i7 _ hNoneStk]
    · rw [ite_eq_right he0, ite_eq_right he0,
        allocMap_erase_insert_ne_i7 _ (heNeI he0).2.1.symm,
        allocMap_erase_insert_self_i7 _ hNoneStk]
  refine ⟨regsI, liveI, Eq mRF1, ?_⟩
  rw [ite_eq_right hstkNe]
  refine ⟨capF1, hLiveF1, hmF1Eq, fun regs1 m1 hGeom1 hm1 => ?_⟩
  have hDest := hkF1 regs1 m1 hGeom1 (sep_mono_r (fun _ h => h ▸ hRF1m) hm1)
  have hm1Inv : (MultiHeapInv rt regs1 (liveI.erase stk) ⋆
      lkPsetHdrMem ps entriesI pCapI pLenI ⋆ region (ps + 24#64) (psCap - 24) ⋆
      (if entriesI = 0#64 then emp else region entriesI pAllocI) ⋆ Eq mFixed) m1 := by
    have t := sep_mono_r (fun _ h => h ▸ hRF1Frame) hm1; fperm t
  -- Step 2: `lkPsetDestroySpec (rt, ps, ())`
  dsimp only [lkPsetDestroySpec] at hDest ⊢
  rcases hDest with ⟨regsD, liveD, entD, capD, lenD, RD, hDbr⟩
  have hStep3 : ∀ {regs2 : List RegionEntry} {m2 : Mem 64},
      SameRegionsGeom regs0 regs2 →
      (MultiHeapInv rt regs2 (liveBase.insert ps psCap) ⋆
        lkPsetHdrMem ps 0#64 0#64 0#64 ⋆ region (ps + 24#64) (psCap - 24) ⋆ Eq mFixed) m2 →
      c0MheapFreeSpec (rt, ps, ()) m2 Q (fun _ _ _ _ => False) →
      c0MheapFreeSpec (rt, ps, ()) m2
        (fun () m' => Q () m' ∧ ∃ regs', SameRegionsGeom regs0 regs' ∧
          (MultiHeapInv rt regs' liveBase ⋆ Eq mFixed) m')
        (fun _ _ _ _ => False) := by
    intro regs2 m2 hGeom2 hm2 hF2
    dsimp only [c0MheapFreeSpec] at hF2 ⊢
    rcases hF2 with ⟨regsF2, liveF2, RF2, hF2br⟩
    rw [ite_eq_right hpsNe] at hF2br
    rcases hF2br with ⟨capF2, hLiveF2, hmF2, hkF2⟩
    obtain ⟨mRF2, hmF2Eq, hRF2m⟩ := sep_tighten_r hmF2
    have hm2Reg : (MultiHeapInv rt regs2 (liveBase.insert ps psCap) ⋆
        (region ps psCap ⋆ Eq mFixed)) m2 := by
      have hm2a : ((lkPsetHdrMem ps 0#64 0#64 0#64 ⋆ region (ps + 24#64) (psCap - 24)) ⋆
          (MultiHeapInv rt regs2 (liveBase.insert ps psCap) ⋆ Eq mFixed)) m2 := by fperm hm2
      have hm2b := sep_mono (fun _ hp =>
        reg_merge_i7 (n1 := 24) (n2 := psCap - 24) (n := psCap) (by omega) hpsFit
          (sep_mono (fun _ hh => lkPsetHdrMem_to_reg24_i7 hh) hp)) hm2a
      fperm hm2b
    obtain ⟨_, hm2Eq, hm2R⟩ := sep_tighten_r hm2Reg
    obtain ⟨_, hmF2MhEq, hmF2R⟩ := sep_tighten_r (by fperm hmF2Eq :
      (MultiHeapInv rt regsF2 liveF2 ⋆ (region ps capF2 ⋆ Eq mRF2)) m2)
    obtain ⟨hR2Eq, hL2Eq, hM2Eq⟩ := multiHeapInv_det_split hm2Eq hmF2MhEq
    subst hR2Eq; subst hL2Eq; subst hM2Eq
    have hCapF2 : capF2 = psCap :=
      Option.some.inj (hLiveF2.symm.trans (by simp [AllocMap.insert]))
    subst hCapF2
    obtain ⟨mP1, mQ1, huP1, hdP1, hP1, hQ1⟩ := sep_iff.mp hmF2R
    obtain ⟨mP2, mQ2, huP2, hdP2, hP2, hQ2⟩ := sep_iff.mp hm2R
    subst hQ1
    have hEqFix : mRF2 = mFixed :=
      (sep_same_dom_compl_eq_i7 (region_mem_iff hP1) (region_mem_iff hP2) huP1 hdP1 huP2 hdP2).trans
        hQ2.symm
    refine ⟨regs2, liveBase.insert ps capF2, Eq mRF2, ?_⟩
    rw [ite_eq_right hpsNe]
    refine ⟨capF2, hLiveF2, hmF2Eq, fun regs3 m3 hGeom3 hm3 => ?_⟩
    refine ⟨hkF2 regs3 m3 hGeom3 (sep_mono_r (fun _ h => h ▸ hRF2m) hm3), regs3,
      sameRegionsGeom_trans_i7 hGeom2 hGeom3, ?_⟩
    rwa [allocMap_erase_insert_self_i7 _ hlp, hEqFix] at hm3
  by_cases hEd0 : entD = 0#64
  · rw [ite_eq_left hEd0] at hDbr
    rcases hDbr with ⟨hmD, hkD⟩
    obtain ⟨mRD, hmDEq, hRDm⟩ := sep_tighten_r hmD
    have hEntEq : entriesI = 0#64 := sfCell64_agree
      (by dsimp only [lkPsetHdrMem] at hm1Inv; fperm hm1Inv)
      (by dsimp only [lkPsetHdrMem] at hmDEq; fperm hmDEq)
    subst hEntEq; subst hEd0
    rw [hLiveAfterStk, ite_eq_left rfl, ite_eq_left rfl, sep_emp] at hm1Inv
    obtain ⟨_, hm1MhEq, hm1R⟩ := sep_tighten_r (by fperm hm1Inv :
      (MultiHeapInv rt regs1 (liveBase.insert ps psCap) ⋆
        (lkPsetHdrMem ps 0#64 pCapI pLenI ⋆ (region (ps + 24#64) (psCap - 24) ⋆ Eq mFixed))) m1)
    obtain ⟨_, hmDMhEq, hmDR⟩ := sep_tighten_r (by fperm hmDEq :
      (MultiHeapInv rt regsD liveD ⋆ (lkPsetHdrMem ps 0#64 capD lenD ⋆ Eq mRD)) m1)
    obtain ⟨hRDEq, hLDEq, hMDEq⟩ := multiHeapInv_det_split hm1MhEq hmDMhEq
    subst hRDEq; subst hLDEq; subst hMDEq
    obtain ⟨mD1, mD2, huD1, hdD1, hD1, hD2⟩ := sep_iff.mp hmDR
    obtain ⟨mI1, mI2, huI1, hdI1, hI1, hI2⟩ := sep_iff.mp hm1R
    subst hD2
    have hRDFrame : (region (ps + 24#64) (psCap - 24) ⋆ Eq mFixed) mRD :=
      (sep_same_dom_compl_eq_i7
        (region_mem_iff (lkPsetHdrMem_to_reg24_i7 hD1))
        (region_mem_iff (lkPsetHdrMem_to_reg24_i7 hI1)) huD1 hdD1 huI1 hdI1) ▸ hI2
    refine ⟨regs1, liveBase.insert ps psCap, 0#64, capD, lenD, Eq mRD, ?_⟩
    rw [ite_eq_left rfl]
    refine ⟨hmDEq, fun m2 hm2 => hStep3 (sameRegionsGeom_trans_i7 hGeomI hGeom1)
      (by have t := sep_mono_r (fun _ h => h ▸ hRDFrame) hm2; fperm t)
      (hkD m2 (sep_mono_r (fun _ h => h ▸ hRDm) hm2))⟩
  · rw [ite_eq_right hEd0] at hDbr
    rcases hDbr with ⟨eCap, hLiveE, hmD, hkD⟩
    obtain ⟨mRD, hmDEq, hRDm⟩ := sep_tighten_r hmD
    have hEntEq : entriesI = entD := sfCell64_agree
      (by dsimp only [lkPsetHdrMem] at hm1Inv; fperm hm1Inv)
      (by dsimp only [lkPsetHdrMem] at hmDEq; fperm hmDEq)
    subst hEntEq
    rw [hLiveAfterStk, ite_eq_right hEd0, ite_eq_right hEd0] at hm1Inv
    obtain ⟨_, hm1MhEq, hm1R⟩ := sep_tighten_r (by fperm hm1Inv :
      (MultiHeapInv rt regs1 ((liveBase.insert ps psCap).insert entriesI pAllocI) ⋆
        ((region entriesI pAllocI ⋆ lkPsetHdrMem ps entriesI pCapI pLenI) ⋆
          (region (ps + 24#64) (psCap - 24) ⋆ Eq mFixed))) m1)
    obtain ⟨_, hmDMhEq, hmDR⟩ := sep_tighten_r (by fperm hmDEq :
      (MultiHeapInv rt regsD liveD ⋆
        ((region entriesI eCap ⋆ lkPsetHdrMem ps entriesI capD lenD) ⋆ Eq mRD)) m1)
    obtain ⟨hRDEq, hLDEq, hMDEq⟩ := multiHeapInv_det_split hm1MhEq hmDMhEq
    subst hRDEq; subst hLDEq; subst hMDEq
    have hECapEq : eCap = pAllocI :=
      Option.some.inj (hLiveE.symm.trans (by simp [AllocMap.insert]))
    subst hECapEq
    obtain ⟨mD1, mD2, huD1, hdD1, hD1, hD2⟩ := sep_iff.mp hmDR
    obtain ⟨mI1, mI2, huI1, hdI1, hI1, hI2⟩ := sep_iff.mp hm1R
    subst hD2
    have hDomD : ∀ k, k ∈ mD1 ↔ k ∈ mI1 :=
      sep_two_region_dom_i7 (fun _ hx => hx) (fun _ hx => hx)
        (fun _ hx => lkPsetHdrMem_to_reg24_i7 hx) (fun _ hx => lkPsetHdrMem_to_reg24_i7 hx) hD1 hI1
    have hRDFrame : (region (ps + 24#64) (psCap - 24) ⋆ Eq mFixed) mRD :=
      (sep_same_dom_compl_eq_i7 hDomD (fun _ => Iff.rfl) huD1 hdD1 huI1 hdI1) ▸ hI2
    have hErEnt : ((liveBase.insert ps psCap).insert entriesI eCap).erase entriesI =
        liveBase.insert ps psCap :=
      allocMap_erase_insert_self_i7 _ (by
        have ⟨h1, _, h3⟩ := heNeI hEd0; simp [AllocMap.insert, h1, h3])
    refine ⟨regs1, (liveBase.insert ps psCap).insert entriesI eCap, entriesI, capD, lenD,
      Eq mRD, ?_⟩
    rw [ite_eq_right hEd0]
    refine ⟨eCap, hLiveE, hmDEq, fun regs2 m2 hGeom2 hm2 => ?_⟩
    have hm2' : (MultiHeapInv rt regs2 (liveBase.insert ps psCap) ⋆
        lkPsetHdrMem ps 0#64 0#64 0#64 ⋆ Eq mRD) m2 := by rwa [← hErEnt]
    exact hStep3 (sameRegionsGeom_trans_i7 (sameRegionsGeom_trans_i7 hGeomI hGeom1) hGeom2)
      (by have t := sep_mono_r (fun _ h => h ▸ hRDFrame) hm2'; fperm t)
      (hkD regs2 m2 hGeom2 (sep_mono_r (fun _ h => h ▸ hRDm) hm2))
end
#assert_std3 ty1
#assert_std3 ty2
#assert_std3 ty3
#assert_std3 ty4
#assert_std3 ty5
#assert_std3 tyExpV
#assert_std3 envFold_extract_i_i7
#assert_std3 envFold_enter_i_i7
#assert_std3 envFold_extract_n_i7
#assert_std3 envFold_enter_n_i7
#assert_std3 lkIndSteps_drop_take_names_i7
#assert_std3 lkIndSteps_take_names_i7
#assert_std3 lkIndNestedAllSteps_drop_take_names_i7
#assert_std3 lkIndNestedAllSteps_take_names_i7
#assert_std3 lkIndPreK_unwrap_w4_i7
#assert_std3 lkIndPreK_enter_w4_i7
#assert_std3 lkIndPreK_unwrap_coreFull_only_i7
#assert_std3 lkIndPreK_enter_coreFull_i7
#assert_std3 reg_merge_i7
#assert_std3 lkPsetHdrMem_to_reg24_i7
#assert_std3 sameRegionsGeom_trans_i7
#assert_std3 sameRegionsGeom_refl_i7
#assert_std3 allocMap_insert_comm_i7
#assert_std3 allocMap_erase_insert_self_i7
#assert_std3 allocMap_erase_insert_ne_i7
#assert_std3 lkPair64Arr_to_region_i7
#assert_std3 sep_same_dom_compl_eq_i7
#assert_std3 sep_same_region_sub_i7
#assert_std3 lkIndPre8_unwrap_struct
#assert_std3 lkIndPre8_enter_struct
#assert_std3 lkIndPre8_unwrap_noNested
#assert_std3 lkIndPre8_enter_noNested
#assert_std3 lkIndPre8_unwrap_checkUnif
#assert_std3 lkIndPre8_enter_checkUnif
#assert_std3 lkIndPre6_unwrap_mkNested
#assert_std3 lkIndPre6_enter_mkNested
#assert_std3 lkIndPreK_unwrap_psetInit
#assert_std3 lkIndPreK_enter_psetInit
#assert_std3 lkIndPreK_unwrap_psetInsert
#assert_std3 lkIndPreK_enter_psetInsert
#assert_std3 lkIndPreK_unwrap_psetDestroy
#assert_std3 lkIndPreK_enter_psetDestroy
#assert_std3 lkExprCheckStructuralSafeSpec_pres
#assert_std3 lkIndPre8_struct_pres
#assert_std3 SfPsetStkInv
#assert_std3 sfPsetStk_psetInsert_pres
#assert_std3 sfPsetStk_realloc_pres
#assert_std3 sfPsetStk_exit_pres
end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndNestedInner7Base
