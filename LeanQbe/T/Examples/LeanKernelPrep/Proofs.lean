/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.WP
public import LeanQbe.T.LinkRec
public import LeanQbe.T.LinkBudgetLfp
public import LeanQbe.T.MainCertScc
public import LeanQbe.T.Examples.LeanKernelPrep.Runtime
public import LeanQbe.T.Examples.LeanKernelPrep.Ast
public import LeanQbe.T.Examples.LeanKernelPrep.Spec
public import LeanQbe.T.Examples.LeanKernelPrep.TypeChecker
public import LeanQbe.T.Examples.LeanKernelPrep.ProofsBase
public import LeanQbe.T.Examples.LeanKernelPrep.ProofsWhnfDefEq
public import LeanQbe.T.Examples.LeanKernelPrep.ProofsInfer
import LeanQbe.T.LinkRecLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.HypFrameSyntax
import LeanQbe.T.Logic.MemLemmas

/-!
# End-to-End Mutually-Recursive SCC & `LinkedCertScc` Soundness (`Examples/LeanKernelPrep/Proofs`)

Target-generic (`0` arch imports, `<= std3`, `0` `sorry`, default `200k` heartbeats) soundness
proofs tying together the 3-chunk C0++ miniature Lean 4 kernel (`tc_mod` / `tcBudgetMod`):
1. **3-way mutually recursive SCC `{whnf, is_def_eq, infer_type}`:**
   * `tcSccMod_moduleRecOk` (`LinkRec.ModuleRecOk`) + `tcSccMod_sound_rec` (`LinkRec.Env.sound_rec`)
     + `tcSccMod_sound_rec_unfold` (`LinkRec.Env.sound_rec_unfold`).
   * `tcScc_budgetSemScc` (`BudgetEnv.semScc` via `BudgetEnv.lfp_wf_mkSccOp` over fuel `k` at stack
     budget `512 + 256 * k`).
2. **Chunk-2 top-level wrappers (`check_decl`, `check_decl_entry`, `is_def_eq_entry`,
   `check_native`):**
   * Exact functional equivalence to `Spec.{checkDecl,checkDeclEntry,isDefEqEntry,checkNative}`,
     read-only `EnvAt` / `LocalCtxAt` preservation, and exact RAII `ScopedDiagnostics` restoration
     across ALL normal, recursive, and `TRY`-error return paths.
3. **Target-generic `LinkedCertScc` semantic bridges (`tcCert_checkNative_sem`,
   `tcCert_checkDeclEntry_sem`, `tcCert_isDefEqEntry_sem`):**
   * Composes Chunk 0 (`.acyc [find_type, find]`) -> Chunk 1 (`.recBudgetSCC [whnf, is_def_eq,
     infer_type]`) -> Chunk 2 (`.acyc [check_decl, check_decl_entry, is_def_eq_entry,
     check_native]`) for ANY compiled x86-64 or AArch64 `LinkedCertScc` certificate up to fuel
     `tcMaxFuel = 30` (`512 + 30 * 256 = 8192 = tcMaxBound`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernelPrep.Proofs

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.LinkRec
open LeanQbe.T.Examples.LeanKernelPrep.Runtime
open LeanQbe.T.Examples.LeanKernelPrep.Ast
open LeanQbe.T.Examples.LeanKernelPrep.Spec
open LeanQbe.T.Examples.LeanKernelPrep.TypeChecker
open scoped LeanQbe.T.FC

public section

/-! ## 1. Chunk Partitions & Maximum Certified Fuel -/

/-- Chunk 0 acyclic leaf functions: `[lean__LocalCtx__find_type, lean__Environment__find]`. -/
@[expose] def tcLeafFns : List Fn := tc_mod_fns.take 2

/-- Chunk 1 mutually recursive SCC functions: `[lean__whnf, lean__is_def_eq, lean__infer_type]`. -/
@[expose] def tcSccFns : List Fn := (tc_mod_fns.drop 2).take 3

/-- Chunk 1 stack-budgeted SCC functions for `compile_linked_budget_scc!`. -/
@[expose] def tcSccBfs : List BudgetFn := (tcBudgetMod.fns.drop 2).take 3

/-- Chunk 2 acyclic wrapper & entry functions:
`[lean__check_decl, lean_kernel_check_decl_entry, lean_kernel_is_def_eq_entry,
  lean_kernel_check_native]`. -/
@[expose] def tcWrapFns : List Fn := tc_mod_fns.drop 5

/-- Standalone cyclic module for the 3-way mutually recursive SCC over Chunk-0 leaf externs. -/
@[expose] def tcSccMod : Module :=
  { fns := tcSccFns, externs := externsOfSigs (tcLeafFns.map Fn.sig), exits := [] }

/-- Maximum certified recursion fuel for `tcMaxBound = 8192` (`512 + 30 * 256 = 8192`). -/
@[expose] def tcMaxFuel : Nat := 30

/-- Per-function SCC stack bounds (`8192` B for each mutually recursive kernel function) passed to
`compile_linked_budget_scc!`, leaving `512` B headroom for Chunk-2 wrappers (`check_decl`,
`check_decl_entry`, `is_def_eq_entry`, `check_native`) under `tcLinkedMaxBound = 8704`. -/
@[expose] def tcExportBounds : List (Sym × Nat) :=
  [("lean__whnf", tcMaxBound), ("lean__is_def_eq", tcMaxBound), ("lean__infer_type", tcMaxBound)]

/-- Whole-module stack bound (`8704 ≤ maxNativeStack = 32768`) for `compile_linked_budget_scc!`
covering Chunk-2 wrappers calling the `8192`-byte mutually recursive Chunk-1 SCC. -/
@[expose] def tcLinkedMaxBound : Nat := 8704

end

/-- Confirms `tcSccMod` passes `LinkRec.checkCyclic`. -/
public theorem tcSccMod_checkCyclic : LinkRec.checkCyclic tcSccMod = true := by
  t_kernel_rfl

private theorem tcSccMod_fns_wf : ∀ fn ∈ tcSccMod.fns, fn.Wf := by
  intro fn hfn
  have hmem : fn ∈ tc_mod_fns := List.mem_of_mem_drop (List.mem_of_mem_take hfn)
  exact tc_mod_fns_wf fn hmem

private theorem tcSccFns_eq :
    tcSccFns =
      [TypeChecker.lean__whnf, TypeChecker.lean__is_def_eq, TypeChecker.lean__infer_type] := rfl

private theorem tcLeafFns_eq :
    tcLeafFns =
      [TypeChecker.lean__LocalCtx__find_type, TypeChecker.lean__Environment__find] := rfl

private theorem tcWrapFns_eq :
    tcWrapFns =
      [TypeChecker.lean__check_decl,
       TypeChecker.lean_kernel_check_decl_entry,
       TypeChecker.lean_kernel_is_def_eq_entry,
       TypeChecker.lean_kernel_check_native] := rfl

private theorem tcSccBfs_eq :
    tcSccBfs =
      [{ toFn := TypeChecker.lean__whnf, maxFrame := tcSccMaxFrame, minEntry := tcSccMinEntry },
       { toFn := TypeChecker.lean__is_def_eq, maxFrame := tcSccMaxFrame,
         minEntry := tcSccMinEntry },
       { toFn := TypeChecker.lean__infer_type, maxFrame := tcSccMaxFrame,
         minEntry := tcSccMinEntry }] :=
  rfl

/-! ## 2. `LinkRec` & `BudgetEnv.semScc` Soundness for the 3-Way Mutual SCC -/

/-- `LinkRec.ModuleRecOk` soundness certificate for the 3-way mutually recursive kernel SCC
`{lean__whnf, lean__is_def_eq, lean__infer_type}` over `tcLeafEnv`. -/
public theorem tcSccMod_moduleRecOk :
    LinkRec.ModuleRecOk tcSccEnv tcLeafEnv tcSccMod := by
  refine LinkRec.moduleRecOk_of_step tcSccMod_checkCyclic tcSccMod_fns_wf ?_
  intro k fn hfn Γ hrec hext xs m Q X hspec
  have hFind : ∀ ys m₁ Q₁ X₁, EnvFindSpec ys m₁ Q₁ X₁ →
      Γ "lean__Environment__find" [i64, i64] [Ty.bool, i64] ys m₁ Q₁ X₁ := by
    intro ys m₁ Q₁ X₁ h
    have hex : ({ name := "lean__Environment__find", as := [i64, i64], rs := [Ty.bool, i64] } :
        Extern) ∈ tcSccMod.externs := by
      simp [tcSccMod, tcLeafFns_eq, externsOfSigs, Fn.sig,
        TypeChecker.lean__Environment__find]
    exact hext _ hex ys m₁ Q₁ X₁ h
  have hLctx : ∀ ys m₁ Q₁ X₁, LctxFindSpec ys m₁ Q₁ X₁ →
      Γ "lean__LocalCtx__find_type" [i64, i64] [Ty.bool, i64] ys m₁ Q₁ X₁ := by
    intro ys m₁ Q₁ X₁ h
    have hex : ({ name := "lean__LocalCtx__find_type", as := [i64, i64], rs := [Ty.bool, i64] } :
        Extern) ∈ tcSccMod.externs := by
      simp [tcSccMod, tcLeafFns_eq, externsOfSigs, Fn.sig,
        TypeChecker.lean__LocalCtx__find_type]
    exact hext _ hex ys m₁ Q₁ X₁ h
  have hWhnf : ∀ k' < k, ∀ ys m₁ Q₁ X₁, WhnfSpec k' ys m₁ Q₁ X₁ →
      Γ "lean__whnf" [i64, i64, i64, i64, i64] [Ty.bool, i64, i32] ys m₁ Q₁ X₁ := by
    intro k' hlt ys m₁ Q₁ X₁ h
    have hg : TypeChecker.lean__whnf ∈ tcSccMod.fns := by
      change TypeChecker.lean__whnf ∈ tcSccFns; rw [tcSccFns_eq]; simp
    exact hrec TypeChecker.lean__whnf hg k' hlt ys m₁ Q₁ X₁ h
  have hDefEq : ∀ k' < k, ∀ ys m₁ Q₁ X₁, IsDefEqSpec k' ys m₁ Q₁ X₁ →
      Γ "lean__is_def_eq" [i64, i64, i64, i64, i64, i64] [Ty.bool, i64, i32] ys m₁ Q₁ X₁ := by
    intro k' hlt ys m₁ Q₁ X₁ h
    have hg : TypeChecker.lean__is_def_eq ∈ tcSccMod.fns := by
      change TypeChecker.lean__is_def_eq ∈ tcSccFns; rw [tcSccFns_eq]; simp
    exact hrec TypeChecker.lean__is_def_eq hg k' hlt ys m₁ Q₁ X₁ h
  have hInfer : ∀ k' < k, ∀ ys m₁ Q₁ X₁, InferTypeSpec k' ys m₁ Q₁ X₁ →
      Γ "lean__infer_type" [i64, i64, i64, i64, i64] [Ty.bool, i64, i32] ys m₁ Q₁ X₁ := by
    intro k' hlt ys m₁ Q₁ X₁ h
    have hg : TypeChecker.lean__infer_type ∈ tcSccMod.fns := by
      change TypeChecker.lean__infer_type ∈ tcSccFns; rw [tcSccFns_eq]; simp
    exact hrec TypeChecker.lean__infer_type hg k' hlt ys m₁ Q₁ X₁ h
  change fn ∈ tcSccFns at hfn
  rw [tcSccFns_eq] at hfn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hfn
  rcases hfn with rfl | rfl | rfl
  · exact whnf_step_wp Γ k hFind hWhnf hDefEq hInfer xs m Q X hspec
  · exact is_def_eq_step_wp Γ k hWhnf hDefEq hInfer xs m Q X hspec
  · exact infer_type_step_wp Γ k hFind hLctx hWhnf hDefEq hInfer xs m Q X hspec

/-- Closed `LinkRec.Env.ofModuleRec` soundness for the 3-way mutually recursive kernel SCC. -/
public theorem tcSccMod_sound_rec :
    ∀ fn ∈ tcSccMod.fns, ∀ xs m Q X,
      LinkRec.Env.ofModuleRec tcSccMod tcSccEnv tcLeafEnv fn.name fn.as fn.rs xs m Q X →
      Func.wp (LinkRec.Env.ofModuleRec tcSccMod tcSccEnv tcLeafEnv) fn.body xs m Q X :=
  LinkRec.Env.sound_rec tcSccMod_moduleRecOk

/-- Strong-induction unfolding soundness (`LinkRec.Env.unfoldRecAt`) for `{whnf, is_def_eq,
infer_type}`. -/
public theorem tcSccMod_sound_rec_unfold :
    ∀ (k : Nat) (fn : Fn), fn ∈ tcSccMod.fns → ∀ xs m Q X,
      tcSccEnv k fn.name fn.as fn.rs xs m Q X →
      LinkRec.Env.unfoldRecAt tcSccMod tcLeafEnv k fn.name fn.as fn.rs xs m Q X :=
  LinkRec.Env.sound_rec_unfold tcSccMod_moduleRecOk

private theorem tcReqBudget_step {j idx sb' : Nat} (hlt : j < idx)
    (hsb' : tcReqBudget idx ≤ sb') : tcReqBudget j ≤ sb' - tcSccMaxFrame := by
  dsimp only [tcReqBudget, tcSccMaxFrame, tcSccMinEntry] at hsb' ⊢
  have hle : (j + 1) * 256 ≤ idx * 256 := Nat.mul_le_mul_right 256 (Nat.succ_le_of_lt hlt)
  rw [Nat.add_mul, Nat.one_mul] at hle
  exact Nat.le_sub_of_add_le
    (Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hle 512) hsb')

private theorem tc_budget_wp_mono_local :
    BudgetFn.EvalMono (fun Γcall _ bfn => Func.wp Γcall bfn.toFn.body) :=
  fun _ _ _ _ _ hC _ _ m _ _ hwp => wp_env_mono hC _ m hwp

/-- Joint budget-indexed `BudgetEnv.semScc` soundness for the 3-way mutually recursive SCC
`tcSccBfs = [lean__whnf, lean__is_def_eq, lean__infer_type]` via `BudgetEnv.lfp_wf_mkSccOp`
at stack budget `sb ≥ 512 + 256 * k`. -/
public theorem tcScc_budgetSemScc (extSigs : List SigEntry) (Γext : Env)
    (hFindSig : ("lean__Environment__find", [i64, i64], [Ty.bool, i64]) ∈ extSigs)
    (hLctxSig : ("lean__LocalCtx__find_type", [i64, i64], [Ty.bool, i64]) ∈ extSigs)
    (hFindExt : ∀ xs m Q X, EnvFindSpec xs m Q X →
      Γext "lean__Environment__find" [i64, i64] [Ty.bool, i64] xs m Q X)
    (hLctxExt : ∀ xs m Q X, LctxFindSpec xs m Q X →
      Γext "lean__LocalCtx__find_type" [i64, i64] [Ty.bool, i64] xs m Q X)
    (k sb : Nat) (hsb : tcReqBudget k ≤ sb) :
    let BM : BudgetModule := { fns := tcSccBfs, externs := externsOfSigs extSigs, exits := [] }
    (∀ xs m Q X, WhnfSpec k xs m Q X →
      BudgetEnv.semScc BM Γext sb "lean__whnf"
        [i64, i64, i64, i64, i64] [Ty.bool, i64, i32] xs m Q X) ∧
    (∀ xs m Q X, IsDefEqSpec k xs m Q X →
      BudgetEnv.semScc BM Γext sb "lean__is_def_eq"
        [i64, i64, i64, i64, i64, i64] [Ty.bool, i64, i32] xs m Q X) ∧
    (∀ xs m Q X, InferTypeSpec k xs m Q X →
      BudgetEnv.semScc BM Γext sb "lean__infer_type"
        [i64, i64, i64, i64, i64] [Ty.bool, i64, i32] xs m Q X) := by
  intro BM
  have hsigW : ("lean__whnf", [i64, i64, i64, i64, i64], [Ty.bool, i64, i32]) ∈ BM.fnSigs := by
    simp [BM, BudgetModule.fnSigs, tcSccBfs_eq, Fn.sig, TypeChecker.lean__whnf]
  have hsigD : ("lean__is_def_eq", [i64, i64, i64, i64, i64, i64], [Ty.bool, i64, i32]) ∈
      BM.fnSigs := by
    simp [BM, BudgetModule.fnSigs, tcSccBfs_eq, Fn.sig, TypeChecker.lean__is_def_eq]
  have hsigI : ("lean__infer_type", [i64, i64, i64, i64, i64], [Ty.bool, i64, i32]) ∈
      BM.fnSigs := by
    simp [BM, BudgetModule.fnSigs, tcSccBfs_eq, Fn.sig, TypeChecker.lean__infer_type]
  have hExtFind : ("lean__Environment__find", [i64, i64], [Ty.bool, i64]) ∈ BM.extSigs := by
    dsimp only [BM, BudgetModule.extSigs]; rw [externsOfSigs_map_sig]; exact hFindSig
  have hExtLctx : ("lean__LocalCtx__find_type", [i64, i64], [Ty.bool, i64]) ∈ BM.extSigs := by
    dsimp only [BM, BudgetModule.extSigs]; rw [externsOfSigs_map_sig]; exact hLctxSig
  let S : Nat → Env := fun j f as bs xs m Q X =>
    (f, as, bs) ∈ BM.fnSigs ∧ tcSccEnv j f as bs xs m Q X
  have hLfp := BudgetEnv.lfp_wf_mkSccOp (lt := Nat.lt) Nat.lt_wfRel.wf tcReqBudget BM
    (BudgetEnv.const Γext) tc_budget_wp_mono_local S
    (fun idx sb' hsb' bfn hbfn Γcall _ hcall hext _ _ xs' m' Q' X' hS => by
      have hFindC : ∀ ys m₁ Q₁ X₁, EnvFindSpec ys m₁ Q₁ X₁ →
          Γcall "lean__Environment__find" [i64, i64] [Ty.bool, i64] ys m₁ Q₁ X₁ :=
        fun ys m₁ Q₁ X₁ h =>
          hext "lean__Environment__find" [i64, i64] [Ty.bool, i64] ys m₁ Q₁ X₁
            ⟨hExtFind, hFindExt ys m₁ Q₁ X₁ h⟩
      have hLctxC : ∀ ys m₁ Q₁ X₁, LctxFindSpec ys m₁ Q₁ X₁ →
          Γcall "lean__LocalCtx__find_type" [i64, i64] [Ty.bool, i64] ys m₁ Q₁ X₁ :=
        fun ys m₁ Q₁ X₁ h =>
          hext "lean__LocalCtx__find_type" [i64, i64] [Ty.bool, i64] ys m₁ Q₁ X₁
            ⟨hExtLctx, hLctxExt ys m₁ Q₁ X₁ h⟩
      have hbfnFrame : bfn.maxFrame = tcSccMaxFrame := by
        dsimp only [BM] at hbfn; rw [tcSccBfs_eq] at hbfn
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hbfn
        rcases hbfn with rfl | rfl | rfl <;> rfl
      have hmax : tcSccMaxFrame ≤ sb' := by
        dsimp only [tcReqBudget, tcSccMaxFrame, tcSccMinEntry] at hsb' ⊢; omega
      have hmin : tcSccMinEntry ≤ sb' := by
        dsimp only [tcReqBudget, tcSccMaxFrame, tcSccMinEntry] at hsb' ⊢; omega
      have hWhnfC : ∀ j < idx, ∀ ys m₁ Q₁ X₁, WhnfSpec j ys m₁ Q₁ X₁ →
          Γcall "lean__whnf" [i64, i64, i64, i64, i64] [Ty.bool, i64, i32] ys m₁ Q₁ X₁ :=
        fun j hlt ys m₁ Q₁ X₁ hsp =>
          hcall j hlt (hbfnFrame ▸ tcReqBudget_step hlt hsb') "lean__whnf"
            [i64, i64, i64, i64, i64] [Ty.bool, i64, i32] ys m₁ Q₁ X₁ ⟨hsigW, hsigW, hsp⟩
      have hDefEqC : ∀ j < idx, ∀ ys m₁ Q₁ X₁, IsDefEqSpec j ys m₁ Q₁ X₁ →
          Γcall "lean__is_def_eq" [i64, i64, i64, i64, i64, i64] [Ty.bool, i64, i32]
            ys m₁ Q₁ X₁ :=
        fun j hlt ys m₁ Q₁ X₁ hsp =>
          hcall j hlt (hbfnFrame ▸ tcReqBudget_step hlt hsb') "lean__is_def_eq"
            [i64, i64, i64, i64, i64, i64] [Ty.bool, i64, i32] ys m₁ Q₁ X₁ ⟨hsigD, hsigD, hsp⟩
      have hInferC : ∀ j < idx, ∀ ys m₁ Q₁ X₁, InferTypeSpec j ys m₁ Q₁ X₁ →
          Γcall "lean__infer_type" [i64, i64, i64, i64, i64] [Ty.bool, i64, i32] ys m₁ Q₁ X₁ :=
        fun j hlt ys m₁ Q₁ X₁ hsp =>
          hcall j hlt (hbfnFrame ▸ tcReqBudget_step hlt hsb') "lean__infer_type"
            [i64, i64, i64, i64, i64] [Ty.bool, i64, i32] ys m₁ Q₁ X₁ ⟨hsigI, hsigI, hsp⟩
      dsimp only [BM] at hbfn; rw [tcSccBfs_eq] at hbfn
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hbfn
      rcases hbfn with rfl | rfl | rfl
      · exact ⟨hmax, hmin, whnf_step_wp Γcall idx hFindC hWhnfC hDefEqC hInferC xs' m' Q' X' hS.2⟩
      · exact ⟨hmax, hmin, is_def_eq_step_wp Γcall idx hWhnfC hDefEqC hInferC xs' m' Q' X' hS.2⟩
      · exact ⟨hmax, hmin,
          infer_type_step_wp Γcall idx hFindC hLctxC hWhnfC hDefEqC hInferC xs' m' Q' X' hS.2⟩)
    k sb hsb
  exact ⟨fun xs m Q X hsp => hLfp "lean__whnf" [i64, i64, i64, i64, i64] [Ty.bool, i64, i32]
           xs m Q X ⟨hsigW, hsigW, hsp⟩,
         fun xs m Q X hsp => hLfp "lean__is_def_eq" [i64, i64, i64, i64, i64, i64]
           [Ty.bool, i64, i32] xs m Q X ⟨hsigD, hsigD, hsp⟩,
         fun xs m Q X hsp => hLfp "lean__infer_type" [i64, i64, i64, i64, i64]
           [Ty.bool, i64, i32] xs m Q X ⟨hsigI, hsigI, hsp⟩⟩

/-! ## 3. Chunk-2 Wrapper & Entrypoint WP Proofs -/

private def RaiiPostP (pEnv : BitVec 64) (env : lean__Environment)
    (cs : List lean__ConstEntry) (nodes : List lean__ExprNode)
    (pLctx : BitVec 64) (lctx : lean__LocalCtx) (ls : List lean__LocalEntry)
    (pDiag : BitVec 64) (origEn : BitVec 32) (R : Mem 64 → Prop) (res1 : KRes) :
    Post [Ty.bool, i64, i32] :=
  fun r m' =>
    r.1 = res1.1.1 ∧ r.2.1 = res1.1.2.1 ∧ r.2.2.1 = res1.1.2.2 ∧
    KernelMem pEnv env cs nodes pLctx lctx ls pDiag { res1.2 with enabled := origEn } R m'

private theorem load_field0_of_bytesP {n k : Nat} {a : BitVec 64} {bs : List UInt8}
    {x : BitVec n} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (bytes a bs ⋆ R) m) (hn : (Ty.bits n).bytes = k) (hw : k ≤ 2 ^ 64)
    (hlen : k ≤ bs.length) (hfit : bs.length ≤ 2 ^ 64)
    (hslice : bs.take k = Int.toBytes k x.toInt) :
    loadVal m (.bits n) a = some x := by
  rw [bytes_prefix a bs k hlen hfit, hslice, sep_assoc] at hm
  exact FC.C0Stepper.loadVal_toBytes_bv_of_bytes (hn ▸ hm) (hn ▸ hw)

private theorem wp_store_field0_of_bytesP {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {n k : Nat} {a : BitVec 64} {bs bs' : List UInt8} {v : Arg Val (.bits n)}
    {cont : Expr Val Cont rs} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (bytes a bs ⋆ R) m) (hn : n = 8 * k) (hw : k ≤ 2 ^ 64)
    (hlen : k ≤ bs.length) (hfit : bs.length ≤ 2 ^ 64)
    (hrep : Int.toBytes k v.val.toInt ++ bs.drop k = bs')
    (hk : ∀ m', (bytes a bs' ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X (.store v (Arg.var a) cont) m := by
  rw [bytes_prefix a bs k hlen hfit, sep_assoc] at hm
  refine FC.C0Stepper.wp_store_bits_sep_of Γ Q X n k v (Arg.var a) cont m
    _ _ hn hw hm (List.length_take_of_le hlen) fun hm' => ?_
  change (bytes a (Int.toBytes k v.val.toInt) ⋆
    (bytes (a + BitVec.ofNat 64 k) (bs.drop k) ⋆ R)) _ at hm'
  rw [← sep_assoc, ← bytes_prefix_replace a bs _ k hlen (Int.toBytes_length k _) hfit, hrep] at hm'
  exact hk _ hm'

private theorem wp_store_field_of_bytesP {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {n k off : Nat} {a : BitVec 64} {bs bs' : List UInt8} {v : Arg Val (.bits n)}
    {cont : Expr Val Cont rs} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (bytes a bs ⋆ R) m) (hn : n = 8 * k) (hw : k ≤ 2 ^ 64)
    (hlen : off + k ≤ bs.length) (hfit : bs.length ≤ 2 ^ 64)
    (hrep : bs.take off ++ Int.toBytes k v.val.toInt ++ bs.drop (off + k) = bs')
    (hk : ∀ m', (bytes a bs' ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X (.store v (Arg.var (a + BitVec.ofNat 64 off)) cont) m := by
  rw [bytes_slice a bs off k hlen hfit, sep_assoc] at hm
  refine FC.C0Stepper.wp_store_bits_sep_of Γ Q X n k v (Arg.var (a + BitVec.ofNat 64 off)) cont m
    _ _ hn hw hm (List.length_take_of_le (by simp only [List.length_drop]; omega)) fun hm' => ?_
  change (bytes (a + BitVec.ofNat 64 off) (Int.toBytes k v.val.toInt) ⋆
    ((bytes a (bs.take off) ⋆
      bytes (a + BitVec.ofNat 64 (off + k)) (bs.drop (off + k))) ⋆ R)) _ at hm'
  rw [← sep_assoc, ← bytes_slice_replace a bs _ off k hlen (Int.toBytes_length k _) hfit, hrep]
    at hm'
  exact hk _ hm'

private theorem kernelMem_to_diagP {pEnv pLctx pDiag : BitVec 64}
    {env : lean__Environment} {cs : List lean__ConstEntry} {nodes : List lean__ExprNode}
    {lctx : lean__LocalCtx} {ls : List lean__LocalEntry}
    {d : lean__Diagnostics} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : KernelMem pEnv env cs nodes pLctx lctx ls pDiag d R m) :
    (bytes pDiag d.toBytes ⋆ (EnvAt pEnv env cs nodes ⋆ LocalCtxAt pLctx lctx ls ⋆ R)) m := by
  unfold KernelMem DiagAt lean__Diagnostics.At at hm; exact fperm% hm

private theorem kernelMem_of_diagP {pEnv pLctx pDiag : BitVec 64}
    {env : lean__Environment} {cs : List lean__ConstEntry} {nodes : List lean__ExprNode}
    {lctx : lean__LocalCtx} {ls : List lean__LocalEntry}
    {d : lean__Diagnostics} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (bytes pDiag d.toBytes ⋆ (EnvAt pEnv env cs nodes ⋆ LocalCtxAt pLctx lctx ls ⋆ R)) m) :
    KernelMem pEnv env cs nodes pLctx lctx ls pDiag d R m := by
  unfold KernelMem DiagAt lean__Diagnostics.At; exact fperm% hm

private theorem wp_raii_enterP {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {pEnv pLctx pDiag : BitVec 64} {env : lean__Environment}
    {cs : List lean__ConstEntry} {nodes : List lean__ExprNode}
    {lctx : lean__LocalCtx} {ls : List lean__LocalEntry}
    {d : lean__Diagnostics} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Val i32 → Expr Val Cont rs}
    (hm : KernelMem pEnv env cs nodes pLctx lctx ls pDiag d R m)
    (hk : ∀ m1, KernelMem pEnv env cs nodes pLctx lctx ls pDiag { d with enabled := 1#32 } R m1 →
      wp Γ Q X (k d.enabled) m1) :
    wp Γ Q X (.load i32 (Arg.var pDiag) fun ld =>
      .store (t := i32) (Arg.imm 1#32) (Arg.var pDiag) (k ld)) m := by
  have hd := kernelMem_to_diagP hm
  have hl := load_field0_of_bytesP hd (k := 4) rfl (by decide)
    (by rw [lean__Diagnostics.toBytes_length]; decide)
    (by rw [lean__Diagnostics.toBytes_length]; decide) d.slice_enabled
  refine ⟨d.enabled, hl, ?_⟩
  exact wp_store_field0_of_bytesP hd (k := 4) rfl (by decide)
    (by rw [lean__Diagnostics.toBytes_length]; decide)
    (by rw [lean__Diagnostics.toBytes_length]; decide)
    (d.set_enabled_toBytes 1#32) (fun m1 hm1 => hk m1 (kernelMem_of_diagP hm1))

private theorem wp_raii_store_retP {Γ : Env} {X : XPost}
    {pEnv pLctx pDiag : BitVec 64} {origEn : BitVec 32}
    {env : lean__Environment} {cs : List lean__ConstEntry} {nodes : List lean__ExprNode}
    {lctx : lean__LocalCtx} {ls : List lean__LocalEntry}
    {d : lean__Diagnostics} {R : Mem 64 → Prop} {resSpec : KRes} {m : Mem 64}
    {a1 : Arg Val Ty.bool} {a2 : Arg Val i64} {a3 : Arg Val i32}
    (hm : KernelMem pEnv env cs nodes pLctx lctx ls pDiag d R m)
    (h1 : a1.val = resSpec.1.1) (h2 : a2.val = resSpec.1.2.1) (h3 : a3.val = resSpec.1.2.2)
    (hdEq : d = resSpec.2) :
    wp Γ (RaiiPostP pEnv env cs nodes pLctx lctx ls pDiag origEn R resSpec) X
      (.store (t := i32) (Arg.var origEn) (Arg.var pDiag)
        (.ret (a1, a2, a3, PUnit.unit))) m := by
  refine wp_store_field0_of_bytesP (kernelMem_to_diagP hm) (k := 4) rfl (by decide)
    (by rw [lean__Diagnostics.toBytes_length]; decide)
    (by rw [lean__Diagnostics.toBytes_length]; decide)
    (d.set_enabled_toBytes origEn) fun m1 hm1 => ?_
  rw [wp]; dsimp only [vals]
  exact ⟨h1, h2, h3, hdEq ▸ kernelMem_of_diagP hm1⟩

private theorem wp_raii_errP {Γ : Env} {X : XPost}
    {pEnv pLctx pDiag : BitVec 64} {origEn errCode : BitVec 32}
    {env : lean__Environment} {cs : List lean__ConstEntry} {nodes : List lean__ExprNode}
    {lctx : lean__LocalCtx} {ls : List lean__LocalEntry}
    {d : lean__Diagnostics} {R : Mem 64 → Prop} {resSpec : KRes} {m : Mem 64}
    (hm : KernelMem pEnv env cs nodes pLctx lctx ls pDiag d R m)
    (hEq : errRes errCode d = resSpec) :
    wp Γ (RaiiPostP pEnv env cs nodes pLctx lctx ls pDiag origEn R resSpec) X
      (.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm errCode, ()) } fun p1 =>
       .let_ (op2 (OpCode.add i64) (Arg.var pDiag) (Arg.imm 8#64)) fun p2 =>
       .store (t := i64) (Arg.var p1.1) (Arg.var p2.1)
         (.store (t := i32) (Arg.var origEn) (Arg.var pDiag)
           (.ret (Arg.imm false, Arg.imm 0#64, Arg.imm errCode, PUnit.unit)))) m := by
  fsteps_straight
  refine wp_store_field_of_bytesP (kernelMem_to_diagP hm) (k := 8) (off := 8) rfl (by decide)
    (by rw [lean__Diagnostics.toBytes_length]; decide)
    (by rw [lean__Diagnostics.toBytes_length]; decide)
    (d.set_last_err_toBytes (BitVec.setWidth 64 errCode)) fun m1 hm1 => ?_
  exact wp_raii_store_retP (kernelMem_of_diagP hm1)
    (by rw [← hEq]; rfl) (by rw [← hEq]; rfl) (by rw [← hEq]; rfl) (by rw [← hEq]; rfl)

private theorem tryKRes_falseP {r : KRes} {k : BitVec 64 → lean__Diagnostics → KRes}
    (hf : r.1.1 = false) : tryKRes r k = propErr r.1.2.2 r.2 := by
  unfold tryKRes; rw [hf]; rfl

private theorem tryKRes_trueP {r : KRes} {k : BitVec 64 → lean__Diagnostics → KRes}
    (ht : r.1.1 = true) : tryKRes r k = k r.1.2.1 r.2 := by
  unfold tryKRes; rw [ht]; rfl

private theorem wp_env_find_callP {Γ : Env} {X : XPost} {bs : List Ty} {Q : Post bs}
    {k : Tup Val [Ty.bool, i64] → Expr Val Cont bs}
    {pEnv key pLctx pDiag : BitVec 64} {env : lean__Environment}
    {cs : List lean__ConstEntry} {nodes : List lean__ExprNode}
    {lctx : lean__LocalCtx} {ls : List lean__LocalEntry}
    {diag : lean__Diagnostics} {R : Mem 64 → Prop} {m : Mem 64}
    (hFind : ∀ xs m₁ Q₁ X₁, EnvFindSpec xs m₁ Q₁ X₁ →
      Γ "lean__Environment__find" [i64, i64] [Ty.bool, i64] xs m₁ Q₁ X₁)
    (hEnvWf : EnvWf env cs nodes)
    (hm : KernelMem pEnv env cs nodes pLctx lctx ls pDiag diag R m)
    (hCont : ∀ r : Tup Val [Ty.bool, i64],
      (match findConst cs key with
       | some idx => r.1 = true ∧ r.2.1 = BitVec.ofNat 64 (idx + 1)
       | none => r.1 = false ∧ r.2.1 = 0#64) →
      wp Γ Q X (k r) m) :
    wp Γ Q X
      (Expr.call (as := [i64, i64]) "lean__Environment__find"
        (Arg.var (t := i64) pEnv, Arg.var (t := i64) key, PUnit.unit) k) m := by
  rw [wp]; dsimp only [vals, Arg.val, Prod.fst]
  refine ⟨fun r m' =>
      (match findConst cs key with
       | some idx => r.1 = true ∧ r.2.1 = BitVec.ofNat 64 (idx + 1)
       | none => r.1 = false ∧ r.2.1 = 0#64) ∧ m' = m,
    X, hFind (pEnv, key, ()) m _ X
      ⟨env, cs, nodes, LocalCtxAt pLctx lctx ls ⋆ DiagAt pDiag diag ⋆ R,
       hEnvWf, by unfold KernelMem at hm; exact fperm% hm, fun r hr => ⟨hr, rfl⟩⟩,
    fun r m' ⟨hr, hmEq⟩ => hmEq ▸ hCont r hr, fun _ _ _ _ h => h⟩

/-- FrameCalc WP proof for `lean__check_decl`, preserving `EnvAt` / `LocalCtxAt` and restoring
`Diagnostics.enabled` via RAII `ScopedDiagnostics` across ALL normal, recursive, and `TRY`-error
exit paths. -/
public theorem check_decl_wp (Γ : Env) (k : Nat)
    (hFind : ∀ xs m Q X, EnvFindSpec xs m Q X →
      Γ "lean__Environment__find" [i64, i64] [Ty.bool, i64] xs m Q X)
    (hInfer : ∀ xs m Q X, InferTypeSpec k xs m Q X →
      Γ "lean__infer_type" [i64, i64, i64, i64, i64] [Ty.bool, i64, i32] xs m Q X)
    (hWhnf : ∀ xs m Q X, WhnfSpec k xs m Q X →
      Γ "lean__whnf" [i64, i64, i64, i64, i64] [Ty.bool, i64, i32] xs m Q X) :
    ∀ xs m Q X, CheckDeclSpec k xs m Q X →
      Func.wp Γ TypeChecker.lean__check_decl_body xs m Q X := by
  rintro ⟨pEnv, pLctx, declName, e, fuel, pDiag, ⟨⟩⟩ m Q X
    ⟨hfuel, env, cs, nodes, lctx, ls, diag, R, hEnvWf, hLctxWf, hm, hQ⟩
  let dOn : lean__Diagnostics := { diag with enabled := 1#32 }
  have hShift := checkDecl_enabled_shift cs nodes ls declName e diag 1#32 fuel.toNat
  have hQ' : ∀ r m',
      RaiiPostP pEnv env cs nodes pLctx lctx ls pDiag diag.enabled R
        (checkDecl cs nodes ls declName e dOn fuel.toNat) r m' → Q r m' :=
    fun r m' ⟨hr1, hr2, hr3, hm'⟩ => hQ r m' (kResPost_of_shift hShift hr1 hr2 hr3 hm')
  generalize hRes : checkDecl cs nodes ls declName e dOn fuel.toNat = resSpec at hQ'
  refine wp_mono hQ' (fun _ _ _ _ h => h) _ m ?_
  dsimp only [Func.wp, TypeChecker.lean__check_decl_body]
  refine wp_raii_enterP hm fun m0 hm0 => ?_
  refine wp_env_find_callP hFind hEnvWf hm0 fun rF hrF => ?_
  cases hfc : findConst cs declName with
  | some idx =>
    rw [hfc] at hrF; unfold checkDecl at hRes; simp only [hfc] at hRes
    rw [wp]; dsimp only [Arg.val]
    refine ⟨fun _ => wp_raii_errP hm0 hRes, fun h => by rw [hrF.1] at h; exact absurd h (by decide)⟩
  | none =>
    rw [hfc] at hrF; unfold checkDecl at hRes; simp only [hfc] at hRes
    rw [wp]; dsimp only [Arg.val]
    refine ⟨fun h => by rw [hrF.1] at h; exact absurd h (by decide), fun _ => ?_⟩
    rw [wp]; dsimp only [vals, Arg.val, Prod.fst]
    refine ⟨KResPost pEnv env cs nodes pLctx lctx ls pDiag R
        (inferType cs nodes ls e dOn fuel.toNat),
      X, hInfer (pEnv, pLctx, e, fuel, pDiag, ()) m0 _ X
        ⟨hfuel, env, cs, nodes, lctx, ls, dOn, R, hEnvWf, hLctxWf, hm0, fun _ _ h => h⟩,
      ?_, fun _ _ _ _ h => h⟩
    intro rTy m1 hrTy
    cases hok1 : rTy.1 with
    | false =>
      have hrf : (inferType cs nodes ls e dOn fuel.toNat).1.1 = false := by rw [← hrTy.1, hok1]
      rw [tryKRes_falseP hrf] at hRes
      rw [wp]; dsimp only [Arg.val]; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
      exact wp_raii_store_retP hrTy.2.2.2 (by rw [← hRes]; rfl) (by rw [← hRes]; rfl)
        (by rw [← hRes]; exact hrTy.2.2.1) (by rw [← hRes]; rfl)
    | true =>
      have hrt : (inferType cs nodes ls e dOn fuel.toNat).1.1 = true := by rw [← hrTy.1, hok1]
      rw [tryKRes_trueP hrt, ← hrTy.2.1] at hRes
      let d1 := (inferType cs nodes ls e dOn fuel.toNat).2
      rw [wp]; dsimp only [Arg.val]; refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
      rw [wp]; dsimp only [vals, Arg.val, Prod.fst]
      refine ⟨KResPost pEnv env cs nodes pLctx lctx ls pDiag R
          (inferType cs nodes ls rTy.2.1 d1 fuel.toNat),
        X, hInfer (pEnv, pLctx, rTy.2.1, fuel, pDiag, ()) m1 _ X
          ⟨hfuel, env, cs, nodes, lctx, ls, d1, R, hEnvWf, hLctxWf, hrTy.2.2.2,
           fun _ _ h => h⟩,
        ?_, fun _ _ _ _ h => h⟩
      intro rTyS m2 hrTyS
      cases hok2 : rTyS.1 with
      | false =>
        have hrf : (inferType cs nodes ls rTy.2.1 d1 fuel.toNat).1.1 = false := by
          rw [← hrTyS.1, hok2]
        rw [tryKRes_falseP hrf] at hRes
        rw [wp]; dsimp only [Arg.val]; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
        exact wp_raii_store_retP hrTyS.2.2.2 (by rw [← hRes]; rfl) (by rw [← hRes]; rfl)
          (by rw [← hRes]; exact hrTyS.2.2.1) (by rw [← hRes]; rfl)
      | true =>
        have hrt : (inferType cs nodes ls rTy.2.1 d1 fuel.toNat).1.1 = true := by
          rw [← hrTyS.1, hok2]
        rw [tryKRes_trueP hrt, ← hrTyS.2.1] at hRes
        let d2 := (inferType cs nodes ls rTy.2.1 d1 fuel.toNat).2
        rw [wp]; dsimp only [Arg.val]; refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
        rw [wp]; dsimp only [vals, Arg.val, Prod.fst]
        refine ⟨KResPost pEnv env cs nodes pLctx lctx ls pDiag R
            (whnf cs nodes ls rTyS.2.1 d2 fuel.toNat),
          X, hWhnf (pEnv, pLctx, rTyS.2.1, fuel, pDiag, ()) m2 _ X
            ⟨hfuel, env, cs, nodes, lctx, ls, d2, R, hEnvWf, hLctxWf, hrTyS.2.2.2,
             fun _ _ h => h⟩,
          ?_, fun _ _ _ _ h => h⟩
        intro rSw m3 hrSw
        cases hok3 : rSw.1 with
        | false =>
          have hrf : (whnf cs nodes ls rTyS.2.1 d2 fuel.toNat).1.1 = false := by
            rw [← hrSw.1, hok3]
          rw [tryKRes_falseP hrf] at hRes
          rw [wp]; dsimp only [Arg.val]; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
          exact wp_raii_store_retP hrSw.2.2.2 (by rw [← hRes]; rfl) (by rw [← hRes]; rfl)
            (by rw [← hRes]; exact hrSw.2.2.1) (by rw [← hRes]; rfl)
        | true =>
          have hrt : (whnf cs nodes ls rTyS.2.1 d2 fuel.toNat).1.1 = true := by
            rw [← hrSw.1, hok3]
          rw [tryKRes_trueP hrt, ← hrSw.2.1] at hRes
          rw [wp]; dsimp only [Arg.val]; refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
          rw [wp]; intro ⟨JErr, ⟨⟩⟩ ⟨hJErr, _⟩
          have hSortErr : isSort rSw.2.1 = false → JErr () m3 := fun hns => by
            simp only [hns, Bool.not_false, ↓reduceIte] at hRes
            exact hJErr () m3 (wp_raii_errP hrSw.2.2.2 hRes)
          fguard_split hsc hns
          · fguard_split hne heq
            · fsteps_straight
              exact hSortErr (by
                rw [Bool.eq_false_iff]; intro hs; exact hne ((isSort_true_iff _).mp hs).2)
            · have hs := (isSort_true_iff rSw.2.1).mpr ⟨hsc, heq⟩
              simp only [hs, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hRes
              exact wp_raii_store_retP hrSw.2.2.2 (by rw [← hRes]; rfl) (by rw [← hRes]; rfl)
                (by rw [← hRes]; rfl) (by rw [← hRes]; rfl)
          · fsteps_straight
            exact hSortErr (by
              rw [Bool.eq_false_iff]; intro hs; exact ((isSort_true_iff _).mp hs).1 hns)

/-- FrameCalc WP proof for `extern "C" lean_kernel_check_decl_entry`, guaranteeing both exact
functional equivalence to `Spec.checkDeclEntry` and exact `diag'.enabled = diag.enabled` RAII
restoration. -/
public theorem check_decl_entry_wp (Γ : Env) (k : Nat)
    (hCheck : ∀ xs m Q X, CheckDeclSpec k xs m Q X →
      Γ "lean__check_decl" [i64, i64, i64, i64, i64, i64] [Ty.bool, i64, i32] xs m Q X) :
    ∀ xs m Q X, CheckDeclEntrySpec k xs m Q X →
      Func.wp Γ TypeChecker.lean_kernel_check_decl_entry_body xs m Q X := by
  rintro ⟨pEnv, pLctx, declName, e, fuel, pDiag, ⟨⟩⟩ m Q X
    ⟨hfuel, env, cs, nodes, lctx, ls, diag, R, hEnvWf, hLctxWf, hm, hQ⟩
  have hEnEq : (checkDecl cs nodes ls declName e diag fuel.toNat).2.enabled = diag.enabled :=
    checkDecl_enabled_eq cs nodes ls declName e diag fuel.toNat
  dsimp only [Func.wp, TypeChecker.lean_kernel_check_decl_entry_body]
  rw [wp]; dsimp only [vals, Arg.val, Prod.fst]
  refine ⟨KResPost pEnv env cs nodes pLctx lctx ls pDiag R
      (checkDecl cs nodes ls declName e diag fuel.toNat),
    X, hCheck (pEnv, pLctx, declName, e, fuel, pDiag, ()) m _ X
      ⟨hfuel, env, cs, nodes, lctx, ls, diag, R, hEnvWf, hLctxWf, hm, fun _ _ h => h⟩,
    ?_, fun _ _ _ _ h => h⟩
  intro r m' ⟨hr1, hr2, hr3, hm'⟩
  cases hok : r.1 with
  | true =>
    have hSpec : (checkDecl cs nodes ls declName e diag fuel.toNat).1.1 = true := by
      rw [← hr1, hok]
    rw [wp]; dsimp only [Arg.val]; refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
    fsteps_straight
    have hret : r.2.1 = (checkDeclEntry cs nodes ls declName e diag fuel.toNat).1 := by
      unfold checkDeclEntry packEntryRet; simp only [hSpec, ↓reduceIte, hr2]
    rw [hret]; exact hQ m' ⟨hEnEq, hm'⟩
  | false =>
    have hSpec : (checkDecl cs nodes ls declName e diag fuel.toNat).1.1 = false := by
      rw [← hr1, hok]
    rw [wp]; dsimp only [Arg.val]; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
    fsteps_straight
    have hret : (0xFFFF000000000000#64 ||| BitVec.setWidth 64 r.2.2.1) =
        (checkDeclEntry cs nodes ls declName e diag fuel.toNat).1 := by
      unfold checkDeclEntry packEntryRet
      simp only [hSpec, Bool.false_eq_true, ↓reduceIte, hr3]
    change Q ((0xFFFF000000000000#64 ||| BitVec.setWidth 64 r.2.2.1), ()) m'
    rw [hret]; exact hQ m' ⟨hEnEq, hm'⟩

/-- FrameCalc WP proof for `extern "C" lean_kernel_is_def_eq_entry`. -/
public theorem is_def_eq_entry_wp (Γ : Env) (k : Nat)
    (hDefEq : ∀ xs m Q X, IsDefEqSpec k xs m Q X →
      Γ "lean__is_def_eq" [i64, i64, i64, i64, i64, i64] [Ty.bool, i64, i32] xs m Q X) :
    ∀ xs m Q X, IsDefEqEntrySpec k xs m Q X →
      Func.wp Γ TypeChecker.lean_kernel_is_def_eq_entry_body xs m Q X := by
  rintro ⟨pEnv, pLctx, a, b, fuel, pDiag, ⟨⟩⟩ m Q X
    ⟨hfuel, env, cs, nodes, lctx, ls, diag, R, hEnvWf, hLctxWf, hm, hQ⟩
  have hEnEq : (isDefEq cs nodes ls a b diag fuel.toNat).2.enabled = diag.enabled :=
    isDefEq_enabled_eq cs nodes ls a b diag fuel.toNat
  dsimp only [Func.wp, TypeChecker.lean_kernel_is_def_eq_entry_body]
  rw [wp]; dsimp only [vals, Arg.val, Prod.fst]
  refine ⟨KResPost pEnv env cs nodes pLctx lctx ls pDiag R
      (isDefEq cs nodes ls a b diag fuel.toNat),
    X, hDefEq (pEnv, pLctx, a, b, fuel, pDiag, ()) m _ X
      ⟨hfuel, env, cs, nodes, lctx, ls, diag, R, hEnvWf, hLctxWf, hm, fun _ _ h => h⟩,
    ?_, fun _ _ _ _ h => h⟩
  intro r m' ⟨hr1, hr2, hr3, hm'⟩
  cases hok : r.1 with
  | true =>
    have hSpec : (isDefEq cs nodes ls a b diag fuel.toNat).1.1 = true := by rw [← hr1, hok]
    rw [wp]; dsimp only [Arg.val]; refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
    fsteps_straight
    have hret : r.2.1 = (isDefEqEntry cs nodes ls a b diag fuel.toNat).1 := by
      unfold isDefEqEntry packEntryRet; simp only [hSpec, ↓reduceIte, hr2]
    rw [hret]; exact hQ m' ⟨hEnEq, hm'⟩
  | false =>
    have hSpec : (isDefEq cs nodes ls a b diag fuel.toNat).1.1 = false := by rw [← hr1, hok]
    rw [wp]; dsimp only [Arg.val]; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
    fsteps_straight
    have hret : (0xFFFF000000000000#64 ||| BitVec.setWidth 64 r.2.2.1) =
        (isDefEqEntry cs nodes ls a b diag fuel.toNat).1 := by
      unfold isDefEqEntry packEntryRet
      simp only [hSpec, Bool.false_eq_true, ↓reduceIte, hr3]
    change Q ((0xFFFF000000000000#64 ||| BitVec.setWidth 64 r.2.2.1), ()) m'
    rw [hret]; exact hQ m' ⟨hEnEq, hm'⟩

private theorem work64_materialize (pWork : BitVec 64) (F : Mem 64 → Prop) (m : Mem 64)
    (hm : (region pWork 64 ⋆ F) m) :
    ∃ (env0 : lean__Environment) (lctx0 : lean__LocalCtx) (diag0 : lean__Diagnostics),
      (bytes pWork env0.toBytes ⋆ bytes (pWork + 32#64) lctx0.toBytes ⋆
        bytes (pWork + 48#64) diag0.toBytes ⋆ F) m := by
  have hs64 : region pWork (32 + 32) = (region pWork 32 ⋆ region (pWork + 32#64) 32) :=
    region_split (by decide)
  change (region pWork (32 + 32) ⋆ F) m at hm
  rw [hs64] at hm
  obtain ⟨bsE, hlenE, hmE⟩ := region_sep_elim (fperm% hm :
    (region pWork 32 ⋆ (region (pWork + 32#64) 32 ⋆ F)) m)
  have hAtE : (lean__Environment.fromBytes bsE).toBytes = bsE :=
    lean__Environment.toBytes_fromBytes bsE hlenE
  have hs32 : region (pWork + 32#64) (16 + 16) =
      (region (pWork + 32#64) 16 ⋆ region (pWork + 48#64) 16) := by
    have h48 : (pWork + 32#64) + 16#64 = pWork + 48#64 := by rw [BitVec.add_assoc]; rfl
    rw [← h48]; exact region_split (by decide)
  change (bytes pWork bsE ⋆ (region (pWork + 32#64) (16 + 16) ⋆ F)) m at hmE
  rw [hs32] at hmE
  obtain ⟨bsL, hlenL, hmL⟩ := region_sep_elim (fperm% hmE :
    (region (pWork + 32#64) 16 ⋆ (region (pWork + 48#64) 16 ⋆ bytes pWork bsE ⋆ F)) m)
  have hAtL : (lean__LocalCtx.fromBytes bsL).toBytes = bsL :=
    lean__LocalCtx.toBytes_fromBytes bsL hlenL
  obtain ⟨bsD, hlenD, hmD⟩ := region_sep_elim (fperm% hmL :
    (region (pWork + 48#64) 16 ⋆ (bytes pWork bsE ⋆ bytes (pWork + 32#64) bsL ⋆ F)) m)
  have hAtD : (lean__Diagnostics.fromBytes bsD).toBytes = bsD :=
    lean__Diagnostics.toBytes_fromBytes bsD hlenD
  refine ⟨lean__Environment.fromBytes bsE, lean__LocalCtx.fromBytes bsL,
    lean__Diagnostics.fromBytes bsD, ?_⟩
  rw [hAtE, hAtL, hAtD]; exact fperm% hmD

private theorem localEntriesAt_nil (p : BitVec 64) : LocalEntriesAt p [] = emp := by
  unfold LocalEntriesAt; simp [List.flatMap_nil, bytes_nil]

private theorem bv64_ushr5_of_mul32 {b : BitVec 64} {n : Nat} (hb : b.toNat = 32 * n) :
    (b >>> 5).toNat = n := by
  rw [BitVec.toNat_ushiftRight, hb, Nat.shiftRight_eq_div_pow]; omega

/-- FrameCalc WP proof for position-independent `extern "C" lean_kernel_check_native`:
initializes `Environment`, empty `LocalCtx`, and `Diagnostics` in the 64 B scratch region
`work`, runs `lean_kernel_check_decl_entry`, and exposes both the return word `rc` and
restored `Diagnostics` in `work + 48` for closed x86-64 / AArch64 `byteSem` observation! -/
public theorem check_native_wp (Γ : Env) (k : Nat)
    (hEntry : ∀ xs m Q X, CheckDeclEntrySpec k xs m Q X →
      Γ "lean_kernel_check_decl_entry" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, CheckNativeSpec k xs m Q X →
      Func.wp Γ TypeChecker.lean_kernel_check_native_body xs m Q X := by
  rintro ⟨pConsts, cBytes, pNodes, nBytes, pWork, packedReq, ⟨⟩⟩ m Q X
    ⟨hfuel, cs, nodes, R, hcB, hnB, hfitC, hfitN, hm, hQ⟩
  obtain ⟨env0, lctx0, diag0, hmW⟩ := work64_materialize pWork _ m (fperm% hm :
    (region pWork 64 ⋆ (ConstTableAt pConsts cs ⋆ ExprDagAt pNodes nodes ⋆ R)) m)
  dsimp only [Func.wp, TypeChecker.lean_kernel_check_native_body]
  fsteps_straight
  -- 4 stores into `Environment` at `pWork`
  refine wp_store_field0_of_bytesP (fperm% hmW : (bytes pWork env0.toBytes ⋆ _) m) (k := 8) rfl
    (by decide) (by rw [lean__Environment.toBytes_length]; decide)
    (by rw [lean__Environment.toBytes_length]; decide)
    (env0.set_m_consts_toBytes pConsts) fun m1 hm1 => ?_
  fsteps_straight
  refine wp_store_field_of_bytesP hm1 (k := 8) (off := 8) rfl (by decide)
    (by rw [lean__Environment.toBytes_length]; decide)
    (by rw [lean__Environment.toBytes_length]; decide)
    (lean__Environment.set_m_num_consts_toBytes _ (cBytes >>> 5)) fun m2 hm2 => ?_
  fsteps_straight
  refine wp_store_field_of_bytesP hm2 (k := 8) (off := 16) rfl (by decide)
    (by rw [lean__Environment.toBytes_length]; decide)
    (by rw [lean__Environment.toBytes_length]; decide)
    (lean__Environment.set_m_nodes_toBytes _ pNodes) fun m3 hm3 => ?_
  fsteps_straight
  refine wp_store_field_of_bytesP hm3 (k := 8) (off := 24) rfl (by decide)
    (by rw [lean__Environment.toBytes_length]; decide)
    (by rw [lean__Environment.toBytes_length]; decide)
    (lean__Environment.set_m_num_nodes_toBytes _ (nBytes >>> 5)) fun m4 hm4 => ?_
  -- 2 stores into `LocalCtx` at `pWork + 32`
  fsteps_straight
  refine wp_store_field0_of_bytesP (fperm% hm4 :
      (bytes (pWork + 32#64) lctx0.toBytes ⋆ _) m4) (k := 8) rfl (by decide)
    (by rw [lean__LocalCtx.toBytes_length]; decide)
    (by rw [lean__LocalCtx.toBytes_length]; decide)
    (lctx0.set_m_entries_toBytes 0#64) fun m5 hm5 => ?_
  fsteps_straight
  refine wp_store_field_of_bytesP hm5 (k := 8) (off := 8) rfl (by decide)
    (by rw [lean__LocalCtx.toBytes_length]; decide)
    (by rw [lean__LocalCtx.toBytes_length]; decide)
    (lean__LocalCtx.set_m_len_toBytes _ 0#64) fun m6 hm6 => ?_
  -- 3 stores into `Diagnostics` at `pWork + 48`
  fsteps_straight
  refine wp_store_field0_of_bytesP (fperm% hm6 :
      (bytes (pWork + 48#64) diag0.toBytes ⋆ _) m6) (k := 4) rfl (by decide)
    (by rw [lean__Diagnostics.toBytes_length]; decide)
    (by rw [lean__Diagnostics.toBytes_length]; decide)
    (diag0.set_enabled_toBytes (BitVec.setWidth 32 ((packedReq >>> 24) &&& 0xFF#64)))
    fun m7 hm7 => ?_
  fsteps_straight
  refine wp_store_field_of_bytesP hm7 (k := 4) (off := 4) rfl (by decide)
    (by rw [lean__Diagnostics.toBytes_length]; decide)
    (by rw [lean__Diagnostics.toBytes_length]; decide)
    (lean__Diagnostics.set_checks_toBytes _ 0#32) fun m8 hm8 => ?_
  fsteps_straight
  refine wp_store_field_of_bytesP hm8 (k := 8) (off := 8) rfl (by decide)
    (by rw [lean__Diagnostics.toBytes_length]; decide)
    (by rw [lean__Diagnostics.toBytes_length]; decide)
    (lean__Diagnostics.set_last_err_toBytes _ 0#64) fun m9 hm9 => ?_
  let env1 : lean__Environment :=
    { m_consts := pConsts, m_num_consts := cBytes >>> 5,
      m_nodes := pNodes, m_num_nodes := nBytes >>> 5 }
  let lctx1 : lean__LocalCtx := { m_entries := 0#64, m_len := 0#64 }
  let diag1 : lean__Diagnostics :=
    { enabled := BitVec.setWidth 32 ((packedReq >>> 24) &&& 0xFF#64),
      checks := 0#32, last_err := 0#64 }
  have hEnvWf : EnvWf env1 cs nodes :=
    ⟨bv64_ushr5_of_mul32 hcB, bv64_ushr5_of_mul32 hnB, hfitC, hfitN⟩
  have hLctxWf : LocalCtxWf lctx1 [] := ⟨rfl, by decide⟩
  rw [wp]; dsimp only [vals, Arg.val, Prod.fst]
  refine ⟨Q, X, hEntry
      (pWork, pWork + 32#64, packedReq &&& 0xFFFF#64,
       packedReq >>> 32, (packedReq >>> 16) &&& 0xFF#64, pWork + 48#64, ()) m9 Q X
      ⟨hfuel, env1, cs, nodes, lctx1, [], diag1, R, hEnvWf, hLctxWf, ?_, ?_⟩,
    fun r m' h => by rw [wp]; exact h, fun _ _ _ _ h => h⟩
  · unfold KernelMem EnvAt LocalCtxAt DiagAt
    rw [localEntriesAt_nil]
    exact fperm% hm9
  · intro m' ⟨hEnEq, hm'⟩
    refine hQ env1 lctx1 m' ⟨hEnEq, ?_⟩
    unfold KernelMem EnvAt LocalCtxAt at hm'
    rw [localEntriesAt_nil] at hm'
    exact fperm% hm'

/-! ## 4. Target-Generic `LinkedCertScc` 3-Chunk Semantic Bridge -/

/-- Structural 3-chunk witness for a `tcBudgetMod` `LinkedCertScc` certificate produced by
`compile_linked_budget_scc! ... tcBudgetMod 4 (maxBound := tcLinkedMaxBound)
  (exportBounds := tcExportBounds)`:
* Chunk 0: `.acyc` `[lean__LocalCtx__find_type, lean__Environment__find]`
* Chunk 1: `.recBudgetSCC` `[lean__whnf, lean__is_def_eq, lean__infer_type]`
* Chunk 2: `.acyc` `[lean__check_decl, lean_kernel_check_decl_entry,
  lean_kernel_is_def_eq_entry, lean_kernel_check_native]`. -/
@[expose] public def TcChunksShape {T : Target} {L : TargetLayout T} {lt : LegalTarget}
    {hcl : Rega.LabelClean T.toIsa} {nX : Nat}
    (cert : LinkedCertScc T L lt hcl tcBudgetMod.toModule [] [] nX tcLinkedMaxBound []) : Prop :=
  ∃ (cc0 : CompiledChunk T lt [] nX)
    (ext1 : List (SigEntry × Nat)) (hints1 : List T.toIsa.Hints)
    (cbr1 : CompiledBudgetRec T lt ext1 [] nX tcSccBfs hints1 tcLinkedMaxBound tcExportBounds)
    (cc2 : CompiledChunk T lt [] nX),
    cc0.fs = tcLeafFns ∧
    cc2.fs = tcWrapFns ∧
    cert.chunks =
      [Chunk.acyc cc0,
       Chunk.recBudgetSCC ext1 tcSccBfs hints1 tcLinkedMaxBound tcExportBounds cbr1,
       Chunk.acyc cc2]

private theorem tcChunk0_sem {T : Target} {lt : LegalTarget} {nX : Nat}
    (cc0 : CompiledChunk T lt [] nX) (h0 : cc0.fs = tcLeafFns) (Γ₀ : Env) :
    (∀ xs m Q X, EnvFindSpec xs m Q X →
      (Chunk.acyc cc0).sem [] Γ₀ "lean__Environment__find"
        [i64, i64] [Ty.bool, i64] xs m Q X) ∧
    (∀ xs m Q X, LctxFindSpec xs m Q X →
      (Chunk.acyc cc0).sem [] Γ₀ "lean__LocalCtx__find_type"
        [i64, i64] [Ty.bool, i64] xs m Q X) := by
  let M0 : Module := { fns := cc0.fs, externs := externsOfSigs [], exits := [] }
  have hmemFind : TypeChecker.lean__Environment__find ∈ cc0.fs := by rw [h0, tcLeafFns_eq]; simp
  have hmemLctx : TypeChecker.lean__LocalCtx__find_type ∈ cc0.fs := by rw [h0, tcLeafFns_eq]; simp
  constructor
  · intro xs m Q X hsp
    refine LinkedCertScc.acycChunk_sem_of_semScc cc0 hmemFind ?_
    refine Env.lfp_pre (sccOp_mono M0 Γ₀) _ _ _ xs m Q X
      ⟨List.mem_map_of_mem hmemFind, TypeChecker.lean__Environment__find, hmemFind,
       rfl, rfl, rfl, tc_env_find_wp _ xs m Q X hsp⟩
  · intro xs m Q X hsp
    refine LinkedCertScc.acycChunk_sem_of_semScc cc0 hmemLctx ?_
    refine Env.lfp_pre (sccOp_mono M0 Γ₀) _ _ _ xs m Q X
      ⟨List.mem_map_of_mem hmemLctx, TypeChecker.lean__LocalCtx__find_type, hmemLctx,
       rfl, rfl, rfl, tc_lctx_find_type_wp _ xs m Q X hsp⟩

private theorem tcChunk1_sem {T : Target} {lt : LegalTarget} {nX : Nat}
    (cc0 : CompiledChunk T lt [] nX) (h0 : cc0.fs = tcLeafFns)
    {ext1 : List (SigEntry × Nat)} {hints1 : List T.toIsa.Hints}
    (cbr1 : CompiledBudgetRec T lt ext1 [] nX tcSccBfs hints1 tcLinkedMaxBound tcExportBounds)
    (Γ₀ : Env) (k : Nat) (hk : k ≤ tcMaxFuel) :
    let extSigs1 := (Chunk.acyc cc0).fns.map Fn.sig ++ []
    let Γ1 := (Chunk.acyc cc0).sem [] Γ₀
    let Γ2 :=
      (Chunk.recBudgetSCC ext1 tcSccBfs hints1 tcLinkedMaxBound tcExportBounds cbr1).sem
        extSigs1 Γ1
    (∀ xs m Q X, EnvFindSpec xs m Q X →
      Γ2 "lean__Environment__find" [i64, i64] [Ty.bool, i64] xs m Q X) ∧
    (∀ xs m Q X, WhnfSpec k xs m Q X →
      Γ2 "lean__whnf" [i64, i64, i64, i64, i64] [Ty.bool, i64, i32] xs m Q X) ∧
    (∀ xs m Q X, IsDefEqSpec k xs m Q X →
      Γ2 "lean__is_def_eq" [i64, i64, i64, i64, i64, i64] [Ty.bool, i64, i32] xs m Q X) ∧
    (∀ xs m Q X, InferTypeSpec k xs m Q X →
      Γ2 "lean__infer_type" [i64, i64, i64, i64, i64] [Ty.bool, i64, i32] xs m Q X) := by
  intro extSigs1 Γ1 Γ2
  obtain ⟨hFind1, hLctx1⟩ := tcChunk0_sem cc0 h0 Γ₀
  have hFindSig : ("lean__Environment__find", [i64, i64], [Ty.bool, i64]) ∈ extSigs1 := by
    simp [extSigs1, Chunk.fns, h0, tcLeafFns_eq, Fn.sig, TypeChecker.lean__Environment__find]
  have hLctxSig : ("lean__LocalCtx__find_type", [i64, i64], [Ty.bool, i64]) ∈ extSigs1 := by
    simp [extSigs1, Chunk.fns, h0, tcLeafFns_eq, Fn.sig, TypeChecker.lean__LocalCtx__find_type]
  obtain ⟨hW, hD, hI⟩ :=
    tcScc_budgetSemScc extSigs1 Γ1 hFindSig hLctxSig hFind1 hLctx1 k (tcReqBudget k) (Nat.le_refl _)
  have hsb : tcReqBudget k ≤ tcMaxBound := by
    dsimp only [tcReqBudget, tcSccMinEntry, tcSccMaxFrame, tcMaxBound, tcMaxFuel] at hk ⊢; omega
  have hmemW :
      ({ toFn := TypeChecker.lean__whnf, maxFrame := tcSccMaxFrame, minEntry := tcSccMinEntry } :
        BudgetFn) ∈ tcSccBfs := by rw [tcSccBfs_eq]; simp
  have hmemD :
      ({ toFn := TypeChecker.lean__is_def_eq, maxFrame := tcSccMaxFrame,
         minEntry := tcSccMinEntry } : BudgetFn) ∈ tcSccBfs := by rw [tcSccBfs_eq]; simp
  have hmemI :
      ({ toFn := TypeChecker.lean__infer_type, maxFrame := tcSccMaxFrame,
         minEntry := tcSccMinEntry } : BudgetFn) ∈ tcSccBfs := by rw [tcSccBfs_eq]; simp
  have hbw : budgetBound tcExportBounds tcLinkedMaxBound TypeChecker.lean__whnf.name =
      tcMaxBound := by decide
  have hbd : budgetBound tcExportBounds tcLinkedMaxBound TypeChecker.lean__is_def_eq.name =
      tcMaxBound := by decide
  have hbi : budgetBound tcExportBounds tcLinkedMaxBound TypeChecker.lean__infer_type.name =
      tcMaxBound := by decide
  refine ⟨fun xs m Q X hsp => Chunk.sem_intro_ext _ hFindSig (hFind1 xs m Q X hsp),
    fun xs m Q X hsp =>
      LinkedCertScc.recBudgetChunk_sem_of_budgetSemScc cbr1 hmemW
        (by dsimp only; rw [hbw]; exact hsb) (hW xs m Q X hsp),
    fun xs m Q X hsp =>
      LinkedCertScc.recBudgetChunk_sem_of_budgetSemScc cbr1 hmemD
        (by dsimp only; rw [hbd]; exact hsb) (hD xs m Q X hsp),
    fun xs m Q X hsp =>
      LinkedCertScc.recBudgetChunk_sem_of_budgetSemScc cbr1 hmemI
        (by dsimp only; rw [hbi]; exact hsb) (hI xs m Q X hsp)⟩

private theorem tcCert_chunk2_sem {T : Target} {L : TargetLayout T} {lt : LegalTarget}
    {hcl : Rega.LabelClean T.toIsa} {nX : Nat}
    (cert : LinkedCertScc T L lt hcl tcBudgetMod.toModule [] [] nX tcLinkedMaxBound [])
    (hchunks : TcChunksShape cert) (k : Nat) (hk : k ≤ tcMaxFuel) :
    let Γ := cert.sem (fun _ _ _ _ _ _ _ => False)
    (∀ xs m Q X, CheckDeclSpec k xs m Q X →
      Γ "lean__check_decl" [i64, i64, i64, i64, i64, i64] [Ty.bool, i64, i32] xs m Q X) ∧
    (∀ xs m Q X, CheckDeclEntrySpec k xs m Q X →
      Γ "lean_kernel_check_decl_entry" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X) ∧
    (∀ xs m Q X, IsDefEqEntrySpec k xs m Q X →
      Γ "lean_kernel_is_def_eq_entry" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X) ∧
    (∀ xs m Q X, CheckNativeSpec k xs m Q X →
      Γ "lean_kernel_check_native" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X) := by
  rcases hchunks with ⟨cc0, ext1, hints1, cbr1, cc2, h0, h2, hceq⟩
  intro Γ
  let Γ₀ : Env := fun _ _ _ _ _ _ _ => False
  let c0 := Chunk.acyc cc0
  let c1 := Chunk.recBudgetSCC ext1 tcSccBfs hints1 tcLinkedMaxBound tcExportBounds cbr1
  let c2 := Chunk.acyc cc2
  let extSigs1 := c0.fns.map Fn.sig ++ []
  let Γ1 := c0.sem [] Γ₀
  let extSigs2 := c1.fns.map Fn.sig ++ extSigs1
  let Γ2 := c1.sem extSigs1 Γ1
  let M2 : Module := { fns := cc2.fs, externs := externsOfSigs extSigs2, exits := [] }
  have hΓEq : Γ = c2.sem extSigs2 Γ2 := by dsimp only [Γ, LinkedCertScc.sem]; rw [hceq]; rfl
  obtain ⟨hFind2, hW2, hD2, hI2⟩ := tcChunk1_sem cc0 h0 cbr1 Γ₀ k hk
  have hExtFind2 : ("lean__Environment__find", [i64, i64], [Ty.bool, i64]) ∈
      M2.externs.map Extern.sig := by
    dsimp only [M2]; rw [externsOfSigs_map_sig]
    simp [extSigs2, extSigs1, c0, Chunk.fns, h0, tcLeafFns_eq, Fn.sig,
      TypeChecker.lean__Environment__find]
  have hExtW2 : ("lean__whnf", [i64, i64, i64, i64, i64], [Ty.bool, i64, i32]) ∈
      M2.externs.map Extern.sig := by
    dsimp only [M2]; rw [externsOfSigs_map_sig]
    simp [extSigs2, c1, Chunk.fns, tcSccBfs_eq, Fn.sig, TypeChecker.lean__whnf]
  have hExtD2 : ("lean__is_def_eq", [i64, i64, i64, i64, i64, i64], [Ty.bool, i64, i32]) ∈
      M2.externs.map Extern.sig := by
    dsimp only [M2]; rw [externsOfSigs_map_sig]
    simp [extSigs2, c1, Chunk.fns, tcSccBfs_eq, Fn.sig, TypeChecker.lean__is_def_eq]
  have hExtI2 : ("lean__infer_type", [i64, i64, i64, i64, i64], [Ty.bool, i64, i32]) ∈
      M2.externs.map Extern.sig := by
    dsimp only [M2]; rw [externsOfSigs_map_sig]
    simp [extSigs2, c1, Chunk.fns, tcSccBfs_eq, Fn.sig, TypeChecker.lean__infer_type]
  have hmemCD : TypeChecker.lean__check_decl ∈ cc2.fs := by rw [h2, tcWrapFns_eq]; simp
  have hmemCDE : TypeChecker.lean_kernel_check_decl_entry ∈ cc2.fs := by
    rw [h2, tcWrapFns_eq]; simp
  have hmemIDE : TypeChecker.lean_kernel_is_def_eq_entry ∈ cc2.fs := by
    rw [h2, tcWrapFns_eq]; simp
  have hmemCN : TypeChecker.lean_kernel_check_native ∈ cc2.fs := by rw [h2, tcWrapFns_eq]; simp
  have hCD : ∀ xs m Q X, CheckDeclSpec k xs m Q X →
      Env.semScc M2 Γ2 "lean__check_decl"
        [i64, i64, i64, i64, i64, i64] [Ty.bool, i64, i32] xs m Q X := by
    intro xs m Q X hsp
    refine Env.lfp_pre (sccOp_mono M2 Γ2) _ _ _ xs m Q X
      ⟨List.mem_map_of_mem hmemCD, TypeChecker.lean__check_decl, hmemCD, rfl, rfl, rfl, ?_⟩
    exact check_decl_wp _ k
      (fun ys m₁ Q₁ X₁ h => Or.inr ⟨hExtFind2, hFind2 ys m₁ Q₁ X₁ h⟩)
      (fun ys m₁ Q₁ X₁ h => Or.inr ⟨hExtI2, hI2 ys m₁ Q₁ X₁ h⟩)
      (fun ys m₁ Q₁ X₁ h => Or.inr ⟨hExtW2, hW2 ys m₁ Q₁ X₁ h⟩)
      xs m Q X hsp
  have hCDE : ∀ xs m Q X, CheckDeclEntrySpec k xs m Q X →
      Env.semScc M2 Γ2 "lean_kernel_check_decl_entry"
        [i64, i64, i64, i64, i64, i64] [i64] xs m Q X := by
    intro xs m Q X hsp
    refine Env.lfp_pre (sccOp_mono M2 Γ2) _ _ _ xs m Q X
      ⟨List.mem_map_of_mem hmemCDE, TypeChecker.lean_kernel_check_decl_entry, hmemCDE,
       rfl, rfl, rfl, ?_⟩
    exact check_decl_entry_wp _ k
      (fun ys m₁ Q₁ X₁ h => Or.inl ⟨List.mem_map_of_mem hmemCD, hCD ys m₁ Q₁ X₁ h⟩)
      xs m Q X hsp
  have hIDE : ∀ xs m Q X, IsDefEqEntrySpec k xs m Q X →
      Env.semScc M2 Γ2 "lean_kernel_is_def_eq_entry"
        [i64, i64, i64, i64, i64, i64] [i64] xs m Q X := by
    intro xs m Q X hsp
    refine Env.lfp_pre (sccOp_mono M2 Γ2) _ _ _ xs m Q X
      ⟨List.mem_map_of_mem hmemIDE, TypeChecker.lean_kernel_is_def_eq_entry, hmemIDE,
       rfl, rfl, rfl, ?_⟩
    exact is_def_eq_entry_wp _ k
      (fun ys m₁ Q₁ X₁ h => Or.inr ⟨hExtD2, hD2 ys m₁ Q₁ X₁ h⟩)
      xs m Q X hsp
  have hCN : ∀ xs m Q X, CheckNativeSpec k xs m Q X →
      Env.semScc M2 Γ2 "lean_kernel_check_native"
        [i64, i64, i64, i64, i64, i64] [i64] xs m Q X := by
    intro xs m Q X hsp
    refine Env.lfp_pre (sccOp_mono M2 Γ2) _ _ _ xs m Q X
      ⟨List.mem_map_of_mem hmemCN, TypeChecker.lean_kernel_check_native, hmemCN,
       rfl, rfl, rfl, ?_⟩
    exact check_native_wp _ k
      (fun ys m₁ Q₁ X₁ h => Or.inl ⟨List.mem_map_of_mem hmemCDE, hCDE ys m₁ Q₁ X₁ h⟩)
      xs m Q X hsp
  rw [hΓEq]
  exact ⟨fun xs m Q X h => LinkedCertScc.acycChunk_sem_of_semScc cc2 hmemCD (hCD xs m Q X h),
         fun xs m Q X h => LinkedCertScc.acycChunk_sem_of_semScc cc2 hmemCDE (hCDE xs m Q X h),
         fun xs m Q X h => LinkedCertScc.acycChunk_sem_of_semScc cc2 hmemIDE (hIDE xs m Q X h),
         fun xs m Q X h => LinkedCertScc.acycChunk_sem_of_semScc cc2 hmemCN (hCN xs m Q X h)⟩

/-- Target-generic `LinkedCertScc` semantic bridge for `lean_kernel_check_native`
(instantiated identically on both SysV x86-64 and AAPCS64 AArch64 native images!). -/
public theorem tcCert_checkNative_sem {T : Target} {L : TargetLayout T} {lt : LegalTarget}
    {hcl : Rega.LabelClean T.toIsa} {nX : Nat}
    (cert : LinkedCertScc T L lt hcl tcBudgetMod.toModule [] [] nX tcLinkedMaxBound [])
    (hchunks : TcChunksShape cert) (k : Nat) (hk : k ≤ tcMaxFuel) :
    ∀ xs m Q X, CheckNativeSpec k xs m Q X →
      cert.sem (fun _ _ _ _ _ _ _ => False) "lean_kernel_check_native"
        [i64, i64, i64, i64, i64, i64] [i64] xs m Q X :=
  (tcCert_chunk2_sem cert hchunks k hk).2.2.2

/-- Target-generic `LinkedCertScc` semantic bridge for `lean_kernel_check_decl_entry`. -/
public theorem tcCert_checkDeclEntry_sem {T : Target} {L : TargetLayout T} {lt : LegalTarget}
    {hcl : Rega.LabelClean T.toIsa} {nX : Nat}
    (cert : LinkedCertScc T L lt hcl tcBudgetMod.toModule [] [] nX tcLinkedMaxBound [])
    (hchunks : TcChunksShape cert) (k : Nat) (hk : k ≤ tcMaxFuel) :
    ∀ xs m Q X, CheckDeclEntrySpec k xs m Q X →
      cert.sem (fun _ _ _ _ _ _ _ => False) "lean_kernel_check_decl_entry"
        [i64, i64, i64, i64, i64, i64] [i64] xs m Q X :=
  (tcCert_chunk2_sem cert hchunks k hk).2.1

/-- Target-generic `LinkedCertScc` semantic bridge for `lean_kernel_is_def_eq_entry`. -/
public theorem tcCert_isDefEqEntry_sem {T : Target} {L : TargetLayout T} {lt : LegalTarget}
    {hcl : Rega.LabelClean T.toIsa} {nX : Nat}
    (cert : LinkedCertScc T L lt hcl tcBudgetMod.toModule [] [] nX tcLinkedMaxBound [])
    (hchunks : TcChunksShape cert) (k : Nat) (hk : k ≤ tcMaxFuel) :
    ∀ xs m Q X, IsDefEqEntrySpec k xs m Q X →
      cert.sem (fun _ _ _ _ _ _ _ => False) "lean_kernel_is_def_eq_entry"
        [i64, i64, i64, i64, i64, i64] [i64] xs m Q X :=
  (tcCert_chunk2_sem cert hchunks k hk).2.2.1

end LeanQbe.T.Examples.LeanKernelPrep.Proofs
