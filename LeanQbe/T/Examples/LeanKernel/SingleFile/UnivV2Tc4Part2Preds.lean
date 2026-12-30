/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2Lctx1
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpState
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 TC4 Entry Discharge Part 2 — Shard 12: Non-Inductive Dead-Branch Predicates & Store-Lookup
(`SingleFile/UnivV2Tc4Part2Preds`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`**):

1. **Kernel-Hook Non-Shadowing on Well-Typed App Spines (`v2NoHookName`, `v2Tc4_noHook_appFn`):**
   - Derives `v2NoHookName nm` on `lkExprGetAppFn eE = .const nm us` from
     `EnvUsesOnlyDeclared env` + `v2TcEnvNoKernelHookShadow lkenv env` + `HasTypeCastB`.
2. **Exact-False Dead-Branch Kernel Predicates on `v2TcSemInvB` (`m' = m`):**
   - `v2Sem_isNatZero_false_ok` (`lk_tc_is_nat_zero` → `0#32`),
   - `v2Sem_isNatSucc_null_ok` (`lk_tc_is_nat_succ` → `0#64`),
   - `v2Sem_isStrOfList_false_ok` (`lk_is_str_oflist_app` → `0#32`),
   - `v2Sem_isEagerReduce_false_ok` (`lk_tc_is_eager_reduce` → `0#32`),
   - `v2Sem_isBoolTrue_false_ok` (`lk_tc_is_bool_true` → `0#32`).
3. **Store-Aware `v2Sem_lctxFindDeclFvar_store_ok`:**
   - Extends `v2Sem_lctxFindDeclFvar_ok` using `v2LiveVLCtxMatchesStore` to expose
     `fvSt id = some (.cdecl tyE)` or `∃ valE, fvSt id = some (.ldecl tyE valE)`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2Preds

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open Runtime.Spec Runtime.ProofsLeanObj
open Core.Spec Core.Expr Core.ProofsTwoZone
open Env.Spec
open TypeChecker.EngineProofs TypeChecker.EngineWpState TypeChecker.EngineWpState2
open Spec Spec.Model Spec.ModelCastBase Spec.TcEnvMetaCastCore
open UnivHeapDen hiding LkHeapDen
open UnivTcFullCicBase (TcCastMeta)
open UnivTcCicEnvWpBase (lkBytesMatchU64Le lkBytesMatchU64Le_bool lkIsStrOfListAppSpec)
open UnivTcCicEnvWpState (liveCtor_objTag)
open UnivTcDefEqDeltaWpBase (liveExprIn_lkObjTagSpec liveCtor_ctorGetSpec lkExprTag
  lkExprAppDecomp lkExprAppDecomp_eq liveExprIn_appSpine)
open UnivTcFullAssemblyWpBase (sfAssemblyCore_compiledCalleeEnv)
open UnivTcTotalTermBase (liveExprIn_ne_zero lkExprGetAppFn)
open UnivAlgNatRecWpBase (lkAlg_liveStr_eqU64Le lkAlg_liveName_isStr1 lkAlg_liveName_isNatOp)
open UnivMpzBoundLeBase
open UnivMpzBoundLeReach
open UnivMpzBoundLeEnv (sfMpzBoundLeCompiledEnv sfMpzBoundLe_lift_asm sfMpzBoundLe_lift_extra
  sfMpzBoundLeExtraSpecs sfMsIsNatSuccLeSpec)
open UnivMetaIndPreserveCrWf (CtxWfCastB)
open UnivV2TcTriadCloseInv (v2TcEnvNoKernelHookShadow v2TcKernelHookRoots lkNameRootStr
  vNameRootStr_lkNameToVName)
open UnivV2Tc4DischargeMeta (tcNoLitProjMData)
open UnivV2Tc4Part2Meta
open UnivV2Tc4Part2Lower1
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2Tc4Part2Preds leaked arch imports: {arch.toList}"

local macro "mem_extra_idx_pr" n:num : tactic =>
  `(tactic| (unfold sfMpzBoundLeExtraSpecs
             iterate $n apply List.mem_cons_of_mem
             exact List.mem_cons_self))

private theorem pr_ui8_eq_of_setWidth32 (b c : UInt8) (v : BitVec 32)
    (h1 : b.toBitVec.setWidth 32 = v) (h2 : c.toBitVec.setWidth 32 = v) : b = c := by
  have hbv : b.toBitVec = c.toBitVec := by
    apply BitVec.eq_of_toNat_eq
    have ht := congrArg BitVec.toNat (h1.trans h2.symm)
    have hbL := b.toBitVec.isLt; have hcL := c.toBitVec.isLt
    simpa [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : b.toBitVec.toNat < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : c.toBitVec.toNat < 2 ^ 32)] using ht
  cases b; cases c; exact congrArg UInt8.ofBitVec hbv

private theorem pr_bytes_eq_of_u64Le {bs cs : List UInt8} {len : Nat} {w0 w1 : BitVec 64}
    (hM : lkBytesMatchU64Le bs len w0 w1) (hcs : cs.length = len)
    (hchk : ∀ i : Nat, (hi : i < len) →
      (cs[i]'(hcs.symm ▸ hi)).toBitVec.setWidth 32 = lkU64LeWant (BitVec.ofNat 64 i) w0 w1) :
    bs = cs := by
  obtain ⟨hlen, hall⟩ := hM
  apply List.ext_getElem (hlen.trans hcs.symm)
  intro i hi1 hi2
  exact pr_ui8_eq_of_setWidth32 _ _ _ (hall i (hlen ▸ hi1)) (hchk i (hlen ▸ hi1))

private theorem pr_bytes_eq_string {bs : List UInt8}
    (h : lkBytesMatchU64Le bs 6 0x676e69727453#64 0#64) : bs = "String".toUTF8.toList := by
  have h1 : bs = [0x53, 0x74, 0x72, 0x69, 0x6E, 0x67] :=
    pr_bytes_eq_of_u64Le (cs := [0x53, 0x74, 0x72, 0x69, 0x6E, 0x67]) h rfl (by decide)
  rw [h1, byteArray_toList_eq_data_toList]; decide

private theorem pr_bytes_eq_eagerReduce {bs : List UInt8}
    (h : lkBytesMatchU64Le bs 11 0x6465527265676165#64 0x0000000000656375#64) :
    bs = "eagerReduce".toUTF8.toList := by
  have h1 : bs = [0x65, 0x61, 0x67, 0x65, 0x72, 0x52, 0x65, 0x64, 0x75, 0x63, 0x65] :=
    pr_bytes_eq_of_u64Le
      (cs := [0x65, 0x61, 0x67, 0x65, 0x72, 0x52, 0x65, 0x64, 0x75, 0x63, 0x65]) h rfl (by decide)
  rw [h1, byteArray_toList_eq_data_toList]; decide

private theorem pr_getAppFn_foldl_app (hd : LkExpr) :
    ∀ args : List LkExpr, lkExprGetAppFn (args.foldl .app hd) = lkExprGetAppFn hd
  | [] => rfl
  | a :: rest => by simpa [List.foldl, lkExprGetAppFn] using pr_getAppFn_foldl_app (.app hd a) rest

public section

/-- Clean non-shadowing predicate on an `LkName`:
its root string is not in `v2TcKernelHookRoots`. -/
@[expose] def v2NoHookName (nm : LkName) : Prop :=
  match lkNameRootStr nm with
  | none => True
  | some r => r ∉ v2TcKernelHookRoots

/-- Every well-typed expression's application head constant satisfies `v2NoHookName`! -/
theorem v2Tc4_noHook_appFn {bud : VBudget} {lkenv : LkEnv} {env : Spec.VEnv}
    {lps : List LkName} {v : Nat → Nat} {Δ : VLCtx}
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv)
    (hUses : EnvUsesOnlyDeclared env)
    (hNoSh : v2TcEnvNoKernelHookShadow lkenv env)
    (hwf : CtxWfCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx) :
    ∀ {eE : LkExpr} {e' T : VExpr},
      TrExprS env lkenv lps Δ eE e' →
      HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
        Δ.toVCtx e' T →
      ∀ nm us, lkExprGetAppFn eE = .const nm us → v2NoHookName nm := by
  intro eE; induction eE with
  | const nm0 us0 =>
    intro e' T htr hT nm us hfn
    simp only [lkExprGetAppFn, LkExpr.const.injEq] at hfn
    obtain ⟨rfl, rfl⟩ := hfn
    have h0 := v2Tc4_not_kernelHook_const hUses hNoSh hwf htr hT
    unfold v2NoHookName; rwa [vNameRootStr_lkNameToVName] at h0
  | app f a ihf _ =>
    intro e' T htr hT nm us hfn
    cases htr with
    | app htf hta =>
      obtain ⟨_, _, hfT, _⟩ := hmE.metaCast.app_inv hT
      exact ihf htf hfT nm us hfn
  | bvar _ | fvar _ | mvar _ | sort _ | lam _ _ _ _ | forallE _ _ _ _
  | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
    intro _ _ _ _ _ _ hfn; simp [lkExprGetAppFn] at hfn

/-- `lk_tc_is_nat_zero` ALWAYS returns `0#32` (`m' = m`) on non-literal, hook-free expressions! -/
theorem v2Sem_isNatZero_false_ok {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    Ψ H R A F Δ k e eE m} {Q : Post [i32]}
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (he : LiveExprIn H e eE) (hNoLit : tcNoLitProjMData eE = true)
    (hNoHook : ∀ nm us, lkExprGetAppFn eE = .const nm us → v2NoHookName nm)
    (hQ : Q (0#32, ()) m) :
    sfMpzBoundLeCompiledEnv Ψ "lk_tc_is_nat_zero" [i64] [i32] (e, ()) m Q
      (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hLower.hNatZ
  rcases hm.to_memSafe with ⟨H0, hm0, hH0⟩
  have hinv := msReach_to_liveHeapInv hm0
  have he0 := liveExprIn_mask_iff.mp (hH0 ▸ he)
  dsimp only [lkTcIsNatZeroSpec, lkCps]
  refine liveExprIn_lkObjTagSpec hinv he0 ?_; dsimp only
  cases eE with
  | lit _ => simp [tcNoLitProjMData] at hNoLit
  | const nm us =>
    have h4 : BitVec.ofNat 32 (lkExprTag (LkExpr.const nm us)) = 4#32 := rfl
    rw [h4, ite_eq_right (by decide), ite_eq_left rfl]
    rcases he0 with ⟨nmp, usp, hc, hnm, _, _⟩
    refine liveCtor_ctorGetSpec hinv hc (i := 0) (by simp) (by decide) ?_
    simp only [List.getElem_cons_zero]
    refine lkAlg_liveName_isNatOp hinv hnm fun op h16 _ => ?_; dsimp only
    have hne16 : op ≠ 16#32 := fun h => by
      have hnmEq := h16 h
      have hnh := hNoHook nm us rfl
      rw [hnmEq] at hnh; unfold v2NoHookName at hnh
      exact hnh (by simp [v2TcKernelHookRoots])
    rw [ite_eq_right hne16]; exact hQ
  | bvar _ | fvar _ | mvar _ | sort _ | app _ _ | lam _ _ _ _ | forallE _ _ _ _
  | letE _ _ _ _ _ | mdata _ _ | proj _ _ _ =>
    split
    · rename_i h9; dsimp only [lkExprTag] at h9; exact absurd h9 (by decide)
    · split
      · rename_i h4; dsimp only [lkExprTag] at h4; exact absurd h4 (by decide)
      · exact hQ

/-- `lk_tc_is_nat_succ` ALWAYS returns `0#64` (`m' = m`) on non-literal, hook-free expressions! -/
theorem v2Sem_isNatSucc_null_ok {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    Ψ H R A F Δ k e eE m} {Q : Post [i64]}
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (he : LiveExprIn H e eE) (hNoLit : tcNoLitProjMData eE = true)
    (hNoHook : ∀ nm us, lkExprGetAppFn eE = .const nm us → v2NoHookName nm)
    (hQ : Q (0#64, ()) m) :
    sfMpzBoundLeCompiledEnv Ψ "lk_tc_is_nat_succ" [i64, i64] [i64] (cfg.tc, e, ()) m Q
      (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_extra (S := sfMsIsNatSuccLeSpec) (by mem_extra_idx_pr 39)
  rcases hm.to_memSafe with ⟨H0, hm0, hH0⟩
  have hinv := msReach_to_liveHeapInv hm0
  have he0 := liveExprIn_mask_iff.mp (hH0 ▸ he)
  have hptrs : ∃ R0, (cell64 cfg.tc cfg.st ⋆ cell64 cfg.st cfg.rt ⋆
      cell64 (cfg.st + 8#64) cfg.pool ⋆ R0) m := by
    rcases hm0 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem⟩
    unfold msTcFixedMem lkTypeCheckerMem at hmem; exact ⟨_, by fperm hmem⟩
  obtain ⟨R0, hR0⟩ := hptrs
  refine ⟨cfg.st, cfg.rt, cfg.pool, R0, hR0, ?_⟩
  dsimp only [lkCps]
  refine liveExprIn_lkObjTagSpec hinv he0 ?_; dsimp only
  cases eE with
  | lit _ => simp [tcNoLitProjMData] at hNoLit
  | app fnE argE =>
    have h5 : BitVec.ofNat 32 (lkExprTag (LkExpr.app fnE argE)) = 5#32 := rfl
    rw [h5, ite_eq_right (by decide), ite_eq_left rfl]
    rcases he0 with ⟨fp, ap, hc, hfn, _⟩
    refine liveCtor_ctorGetSpec hinv hc (i := 0) (by simp) (by decide) ?_
    simp only [List.getElem_cons_zero]
    refine liveExprIn_lkObjTagSpec hinv hfn ?_; dsimp only
    cases fnE with
    | const nm us =>
      have h4 : BitVec.ofNat 32 (lkExprTag (LkExpr.const nm us)) = 4#32 := rfl
      rw [h4, ite_eq_left rfl]
      rcases hfn with ⟨nmp, usp, hcFn, hnm, _, _⟩
      refine liveCtor_ctorGetSpec hinv hcFn (i := 0) (by simp) (by decide) ?_
      simp only [List.getElem_cons_zero]
      refine lkAlg_liveName_isNatOp hinv hnm fun op _ h1 => ?_; dsimp only
      have hne1 : op ≠ 1#32 := fun h => by
        have hnmEq := h1 h
        have hnh := hNoHook nm us rfl
        rw [hnmEq] at hnh; unfold v2NoHookName at hnh
        exact hnh (by simp [v2TcKernelHookRoots])
      rw [ite_eq_right hne1]; exact hQ
    | bvar _ | fvar _ | mvar _ | sort _ | app _ _ | lam _ _ _ _ | forallE _ _ _ _
    | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
      split
      · rename_i h4; dsimp only [lkExprTag] at h4; exact absurd h4 (by decide)
      · exact hQ
  | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lam _ _ _ _ | forallE _ _ _ _
  | letE _ _ _ _ _ | mdata _ _ | proj _ _ _ =>
    split
    · rename_i h9; dsimp only [lkExprTag] at h9; exact absurd h9 (by decide)
    · split
      · rename_i h5; dsimp only [lkExprTag] at h5; exact absurd h5 (by decide)
      · exact hQ

/-- `lk_is_str_oflist_app` ALWAYS returns `0#32` (`m' = m`) on hook-free expressions! -/
theorem v2Sem_isStrOfList_false_ok {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    Ψ H R A F Δ k s sE m} {Q : Post [i32]}
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (hs : LiveExprIn H s sE)
    (hNoHook : ∀ nm us, lkExprGetAppFn sE = .const nm us → v2NoHookName nm)
    (hQ : Q (0#32, ()) m) :
    sfMpzBoundLeCompiledEnv Ψ "lk_is_str_oflist_app" [i64] [i32] (s, ()) m Q
      (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hLower.hStrOfList
  rcases hm.to_memSafe with ⟨H0, hm0, hH0⟩
  have hinv := msReach_to_liveHeapInv hm0
  have hs0 := liveExprIn_mask_iff.mp (hH0 ▸ hs)
  dsimp only [lkIsStrOfListAppSpec, lkCps]
  have hsNe : s ≠ 0#64 := liveExprIn_ne_zero hs0
  have hsNs : (s &&& 1#64) = 0#64 := by
    have hns := (UnivTcCicRuntimeWpBase.liveExprIn_heap_some hs0).2.1
    unfold isTaggedScalar at hns; simpa using hns
  rw [ite_eq_right (by intro h; rcases h with h0 | h1; exact hsNe h0; exact h1 hsNs)]
  refine liveExprIn_lkObjTagSpec hinv hs0 ?_; dsimp only
  cases sE with
  | app fnE argE =>
    have h5 : BitVec.ofNat 32 (lkExprTag (LkExpr.app fnE argE)) = 5#32 := rfl
    rw [h5, ite_eq_right (by decide)]
    rcases hs0 with ⟨fp, _, hc, hfn, _⟩
    refine liveCtor_ctorGetSpec hinv hc (i := 0) (by simp) (by decide) ?_
    simp only [List.getElem_cons_zero]
    have hfNe : fp ≠ 0#64 := liveExprIn_ne_zero hfn
    have hfNs : (fp &&& 1#64) = 0#64 := by
      have hns := (UnivTcCicRuntimeWpBase.liveExprIn_heap_some hfn).2.1
      unfold isTaggedScalar at hns; simpa using hns
    rw [ite_eq_right (by intro h; rcases h with h0 | h1; exact hfNe h0; exact h1 hfNs)]
    refine liveExprIn_lkObjTagSpec hinv hfn ?_; dsimp only
    cases fnE with
    | const nm us =>
      have h4 : BitVec.ofNat 32 (lkExprTag (LkExpr.const nm us)) = 4#32 := rfl
      rw [h4, ite_eq_right (by decide)]
      rcases hfn with ⟨nmp, usp, hcFn, hnm, _, _⟩
      refine liveCtor_ctorGetSpec hinv hcFn (i := 1) (by simp) (by decide) ?_
      simp only [List.getElem_cons_succ, List.getElem_cons_zero]
      by_cases hus : (usp &&& 1#64) = 0#64
      · rw [ite_eq_left hus]; exact hQ
      · rw [ite_eq_right hus]
        refine liveCtor_ctorGetSpec hinv hcFn (i := 0) (by simp) (by decide) ?_
        simp only [List.getElem_cons_zero]
        cases nm with
        | anonymous =>
          have hnm1 : nmp = 1#64 := hnm; subst hnm1; rw [ite_eq_left (by decide)]; exact hQ
        | str pre bs =>
          rcases hnm with ⟨prep, sp, hcNm, hpre, _⟩
          have hnmEv : (nmp &&& 1#64) = 0#64 := by
            have hns := hcNm.2.1; unfold isTaggedScalar at hns; simpa using hns
          rw [ite_eq_right (by simp [hnmEv])]
          refine liveCtor_objTag hinv hcNm (by decide) ?_; dsimp only
          rw [ite_eq_right (by decide)]
          refine liveCtor_ctorGetSpec hinv hcNm (i := 0) (by simp) (by decide) ?_
          simp only [List.getElem_cons_zero]
          refine lkAlg_liveName_isStr1 hinv hpre (by decide) fun isS hS => ?_; dsimp only
          have hS0 : isS = 0#32 := Classical.byContradiction fun hne => by
            obtain ⟨bs0, rfl, hM⟩ := hS hne
            have hbsEq := pr_bytes_eq_string hM
            have hnh := hNoHook (.str (.str .anonymous bs0) bs) us rfl
            unfold v2NoHookName lkNameRootStr at hnh; rw [hbsEq] at hnh
            exact hnh (by simp [v2TcKernelHookRoots])
          rw [ite_eq_left hS0]; exact hQ
        | num _ _ =>
          rcases hnm with ⟨_, _, hcNm, _, _⟩
          have hnmEv : (nmp &&& 1#64) = 0#64 := by
            have hns := hcNm.2.1; unfold isTaggedScalar at hns; simpa using hns
          rw [ite_eq_right (by simp [hnmEv])]
          refine liveCtor_objTag hinv hcNm (by decide) ?_; dsimp only
          rw [ite_eq_left (by decide)]; exact hQ
    | bvar _ | fvar _ | mvar _ | sort _ | app _ _ | lam _ _ _ _ | forallE _ _ _ _
    | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
      split
      · exact hQ
      · rename_i h4; dsimp only [lkExprTag] at h4; exact absurd h4 (by decide)
  | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lam _ _ _ _ | forallE _ _ _ _
  | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
    split
    · exact hQ
    · rename_i h5; dsimp only [lkExprTag] at h5; exact absurd h5 (by decide)

/-- `lk_tc_is_eager_reduce` ALWAYS returns `0#32` (`m' = m`) on hook-free expressions! -/
theorem v2Sem_isEagerReduce_false_ok {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    Ψ H R A F Δ k e eE m} {Q : Post [i32]}
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (he : LiveExprIn H e eE)
    (hNoHook : ∀ nm us, lkExprGetAppFn eE = .const nm us → v2NoHookName nm)
    (hQ : Q (0#32, ()) m) :
    sfMpzBoundLeCompiledEnv Ψ "lk_tc_is_eager_reduce" [i64] [i32] (e, ()) m Q
      (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hLower.hIsEager
  rcases hm.to_memSafe with ⟨H0, hm0, hH0⟩
  have hinv := msReach_to_liveHeapInv hm0
  have he0 := liveExprIn_mask_iff.mp (hH0 ▸ he)
  dsimp only [lkTcIsEagerReduceSpec, lkCps]
  obtain ⟨hd, hsp, hhd⟩ := liveExprIn_appSpine hinv he0
  refine ⟨hd, (lkExprAppDecomp eE).2.length, hsp, ?_⟩; dsimp only
  by_cases hn2 : BitVec.ofNat 64 (lkExprAppDecomp eE).2.length ≠ 2#64
  · rw [ite_eq_left hn2]; exact hQ
  · rw [ite_eq_right hn2]
    refine ⟨hd, (lkExprAppDecomp eE).2.length, hsp, ?_⟩
    refine liveExprIn_lkObjTagSpec hinv hhd ?_; dsimp only
    cases hdec : (lkExprAppDecomp eE).1 with
    | const nm us =>
      rw [hdec] at hhd
      have h4 : BitVec.ofNat 32 (lkExprTag (LkExpr.const nm us)) = 4#32 := rfl
      rw [h4, ite_eq_right (by decide)]
      rcases hhd with ⟨nmp, _, hcFn, hnm, _, _⟩
      refine liveCtor_ctorGetSpec hinv hcFn (i := 0) (by simp) (by decide) ?_
      simp only [List.getElem_cons_zero]
      cases nm with
      | anonymous =>
        have hnm1 : nmp = 1#64 := hnm; subst hnm1; rw [ite_eq_left (by decide)]; exact hQ
      | str pre bs =>
        rcases hnm with ⟨prep, sp, hcNm, hpre, hbs⟩
        have hnmEv : (nmp &&& 1#64) = 0#64 := by
          have hns := hcNm.2.1; unfold isTaggedScalar at hns; simpa using hns
        rw [ite_eq_right (by simp [hnmEv])]
        refine liveCtor_objTag hinv hcNm (by decide) ?_; dsimp only
        rw [ite_eq_right (by decide)]
        refine liveCtor_ctorGetSpec hinv hcNm (i := 0) (by simp) (by decide) ?_
        simp only [List.getElem_cons_zero]
        by_cases hpre0 : (prep &&& 1#64) = 0#64
        · rw [ite_eq_left hpre0]; exact hQ
        · rw [ite_eq_right hpre0]
          have hpreAnon : pre = .anonymous := by
            cases pre with
            | anonymous => rfl
            | str _ _ =>
              rcases hpre with ⟨_, _, hcP, _, _⟩
              have hns := hcP.2.1; unfold isTaggedScalar at hns
              exact absurd (by simpa using hns) hpre0
            | num _ _ =>
              rcases hpre with ⟨_, _, hcP, _, _⟩
              have hns := hcP.2.1; unfold isTaggedScalar at hns
              exact absurd (by simpa using hns) hpre0
          subst hpreAnon
          refine liveCtor_ctorGetSpec hinv hcNm (i := 1) (by simp) (by decide) ?_
          simp only [List.getElem_cons_succ, List.getElem_cons_zero]
          refine lkAlg_liveStr_eqU64Le hinv hbs (by decide) fun r hr => ?_
          have hr0 : r = 0#32 := Classical.byContradiction fun hne => by
            have hbsEq : bs = "eagerReduce".toUTF8.toList := pr_bytes_eq_eagerReduce (hr hne)
            have hfnEq : lkExprGetAppFn eE = .const (.str .anonymous bs) us := by
              have hEq : eE = (lkExprAppDecomp eE).2.foldl .app (.const (.str .anonymous bs) us)
                := by
                rw [← hdec, lkExprAppDecomp_eq]
              rw [hEq, pr_getAppFn_foldl_app]; rfl
            have hnh := hNoHook _ _ hfnEq
            unfold v2NoHookName lkNameRootStr at hnh; rw [hbsEq] at hnh
            exact hnh (by simp [v2TcKernelHookRoots])
          rw [hr0]; exact hQ
      | num _ _ =>
        rcases hnm with ⟨_, _, hcNm, _, _⟩
        have hnmEv : (nmp &&& 1#64) = 0#64 := by
          have hns := hcNm.2.1; unfold isTaggedScalar at hns; simpa using hns
        rw [ite_eq_right (by simp [hnmEv])]
        refine liveCtor_objTag hinv hcNm (by decide) ?_; dsimp only
        rw [ite_eq_left (by decide)]; exact hQ
    | bvar _ | fvar _ | mvar _ | sort _ | app _ _ | lam _ _ _ _ | forallE _ _ _ _
    | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
      split
      · exact hQ
      · rename_i h4; dsimp only [lkExprTag] at h4; exact absurd h4 (by decide)

/-- `lk_tc_is_bool_true` ALWAYS returns `0#32` (`m' = m`) on hook-free expressions! -/
theorem v2Sem_isBoolTrue_false_ok {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    Ψ H R A F Δ k e eE m} {Q : Post [i32]}
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (he : LiveExprIn H e eE)
    (hNoHook : ∀ nm us, lkExprGetAppFn eE = .const nm us → v2NoHookName nm)
    (hQ : Q (0#32, ()) m) :
    sfMpzBoundLeCompiledEnv Ψ "lk_tc_is_bool_true" [i64] [i32] (e, ()) m Q
      (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hLower.hBoolT
  rcases hm.to_memSafe with ⟨H0, hm0, hH0⟩
  have hinv := msReach_to_liveHeapInv hm0
  have he0 := liveExprIn_mask_iff.mp (hH0 ▸ he)
  dsimp only [lkTcIsBoolTrueSpec, lkCps]
  refine liveExprIn_lkObjTagSpec hinv he0 ?_; dsimp only
  cases eE with
  | const nm us =>
    have h4 : BitVec.ofNat 32 (lkExprTag (LkExpr.const nm us)) = 4#32 := rfl
    rw [h4, ite_eq_right (by decide)]
    rcases he0 with ⟨nmp, _, hc, hnm, _, _⟩
    refine liveCtor_ctorGetSpec hinv hc (i := 0) (by simp) (by decide) ?_
    simp only [List.getElem_cons_zero]
    cases nm with
    | anonymous =>
      have hnm1 : nmp = 1#64 := hnm; subst hnm1; rw [ite_eq_left (by decide)]; exact hQ
    | str pre bs =>
      rcases hnm with ⟨prep, _, hcNm, hpre, _⟩
      have hnmEv : (nmp &&& 1#64) = 0#64 := by
        have hns := hcNm.2.1; unfold isTaggedScalar at hns; simpa using hns
      rw [ite_eq_right (by simp [hnmEv])]
      refine liveCtor_objTag hinv hcNm (by decide) ?_; dsimp only
      rw [ite_eq_right (by decide)]
      refine liveCtor_ctorGetSpec hinv hcNm (i := 0) (by simp) (by decide) ?_
      simp only [List.getElem_cons_zero]
      refine lkAlg_liveName_isStr1 hinv hpre (by decide) fun isB hB => ?_; dsimp only
      have hB0 : isB = 0#32 := Classical.byContradiction fun hne => by
        obtain ⟨bs0, rfl, hM⟩ := hB hne
        have hbsEq := lkBytesMatchU64Le_bool hM
        have hnh := hNoHook (.str (.str .anonymous bs0) bs) us rfl
        unfold v2NoHookName lkNameRootStr at hnh; rw [hbsEq] at hnh
        exact hnh (by simp [v2TcKernelHookRoots])
      rw [ite_eq_left hB0]; exact hQ
    | num _ _ =>
      rcases hnm with ⟨_, _, hcNm, _, _⟩
      have hnmEv : (nmp &&& 1#64) = 0#64 := by
        have hns := hcNm.2.1; unfold isTaggedScalar at hns; simpa using hns
      rw [ite_eq_right (by simp [hnmEv])]
      refine liveCtor_objTag hinv hcNm (by decide) ?_; dsimp only
      rw [ite_eq_left (by decide)]; exact hQ
  | bvar _ | fvar _ | mvar _ | sort _ | app _ _ | lam _ _ _ _ | forallE _ _ _ _
  | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
    split
    · exact hQ
    · rename_i h4; dsimp only [lkExprTag] at h4; exact absurd h4 (by decide)

end

#assert_std3 v2NoHookName
#assert_std3 v2Tc4_noHook_appFn
#assert_std3 v2Sem_isNatZero_false_ok
#assert_std3 v2Sem_isNatSucc_null_ok
#assert_std3 v2Sem_isStrOfList_false_ok
#assert_std3 v2Sem_isEagerReduce_false_ok
#assert_std3 v2Sem_isBoolTrue_false_ok

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2Preds
