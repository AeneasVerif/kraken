/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec
public import LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
public import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpEmbed
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeWitness
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel

/-!
# Wave-E6 Reachable Layer-1 Sublist & Acyclicity Certificate (`SingleFile/UnivTcBudgetStepSoundL1`)

Lightweight (`0` `UnivTcZeroAlgBase` / `UnivTcEnvBridge` imports, `0` ISA imports `#eval` guard,
`0` `maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` open structures)
certificate packaging the exact backward-reachable Layer-1 TC callee closure `sfTcReachL1Fns`
(`<+ lkSfRtLiveMod.fns`), its byte-trie acyclicity (`sfTcReachL1Mod_checkAcyclic`), and its
`0`-`callInd` proof (`sfTcReachL1Mod_noCallInd_b`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcBudgetStepSoundL1

open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpCanon
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpEmbed
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeWitness

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcBudgetStepSoundL1 leaked arch imports: {arch.toList}"

private theorem sfSub_nil (l : List Fn) : List.Sublist [] l := List.nil_sublist l
private theorem sfSub_cons (x : Fn) (a b : List Fn) (h : List.Sublist a b) :
    List.Sublist a (x :: b) := List.Sublist.cons x h
private theorem sfSub_cons2 (x : Fn) (a b : List Fn) (h : List.Sublist a b) :
    List.Sublist (x :: a) (x :: b) := List.Sublist.cons_cons x h
private theorem sfSub_app (a₁ b₁ a₂ b₂ : List Fn)
    (h1 : List.Sublist a₁ b₁) (h2 : List.Sublist a₂ b₂) :
    List.Sublist (a₁ ++ a₂) (b₁ ++ b₂) := List.Sublist.append h1 h2
private theorem sfSub_appL (a b c : List Fn) (h : List.Sublist a b) :
    List.Sublist a (b ++ c) := h.trans (List.sublist_append_left b c)
private theorem sfSub_appR (a b c : List Fn) (h : List.Sublist a c) :
    List.Sublist a (b ++ c) := h.trans (List.sublist_append_right b c)

private theorem sfSub_envLocalCore :
    List.Sublist [lk_sf_env_find_local] lkSfEnvLocalCore_fns :=
  List.Sublist.cons_cons _ (List.nil_sublist _)

private theorem sfSub_envLocalRt :
    List.Sublist [{ lk_sf_env_find_rt_local with name := "lk_env_find_rt" },
      Env.Environment.lk_level_check_with_vis, Env.Environment.lk_level_check_structural]
      lkSfEnvLocalRt_fns := by
  have hEq : lkSfEnvLocalRt_fns =
      [ { lk_sf_env_find_rt_local with name := "lk_env_find_rt" }
      , { lk_sf_env_contains_rt_local with name := "lk_env_contains_rt" }
      , Env.Environment.lk_level_check_with_vis
      , Env.Environment.lk_level_check_structural
      , Env.Environment.lk_expr_check_structural ] := rfl
  rw [hEq]
  exact .cons_cons _ (.cons _ (.cons_cons _ (.cons_cons _ (.cons _ .slnil))))

public meta def unwrapModFnsL1? (e : Lean.Expr) : Lean.MetaM (Option Lean.Expr) := do
  let m? := match e with
    | .proj ``LeanQbe.T.Module 0 m => some m
    | _ => match e.getAppFnArgs with
      | (``LeanQbe.T.Module.fns, #[m]) => some m
      | _ => none
  match m? with
  | none => return none
  | some m =>
    match ← Lean.Meta.unfoldDefinition? m with
    | some m' => return some (← Lean.Meta.whnfCore (Lean.Expr.proj ``LeanQbe.T.Module 0 m'))
    | none => return none

public meta def splitAppendL1? (e : Lean.Expr) : Option (Lean.Expr × Lean.Expr) :=
  match e.getAppFnArgs with
  | (``HAppend.hAppend, #[_, _, _, _, l, r]) | (``List.append, #[_, l, r]) => some (l, r)
  | _ => none

public meta partial def buildReachSublistL1 (keep : String → Bool) (e : Lean.Expr) :
    Lean.MetaM (Option (Lean.Expr × Lean.Expr)) := do
  let u1 := Lean.Level.succ .zero
  let fnTy := Lean.mkConst ``LeanQbe.T.Fn
  let nilE := Lean.mkApp (Lean.mkConst ``List.nil [u1]) fnTy
  if let .letE _ _ v b _ := e then return ← buildReachSublistL1 keep (b.instantiate1 v)
  let isWpHook (m : Lean.Expr) := m.isConst && m.constName!.toString.endsWith ".lkWpHookMod"
  match e with
  | .proj ``LeanQbe.T.Module 0 m => if isWpHook m then return none
  | _ => match e.getAppFnArgs with
    | (``LeanQbe.T.Module.fns, #[m]) => if isWpHook m then return none
    | _ => pure ()
  if let some e' ← unwrapModFnsL1? e then return ← buildReachSublistL1 keep e'
  if let some (l, r) := splitAppendL1? e then
    match ← buildReachSublistL1 keep l, ← buildReachSublistL1 keep r with
    | none, none => return none
    | some (ls, lp), none => return some (ls, Lean.mkApp4 (Lean.mkConst ``sfSub_appL) ls l r lp)
    | none, some (rs, rp) => return some (rs, Lean.mkApp4 (Lean.mkConst ``sfSub_appR) rs l r rp)
    | some (ls, lp), some (rs, rp) =>
      return some (Lean.mkApp3 (Lean.mkConst ``List.append [u1]) fnTy ls rs,
        Lean.mkApp6 (Lean.mkConst ``sfSub_app) ls l rs r lp rp)
  match e.getAppFnArgs with
  | (``List.nil, _) => return none
  | (``List.cons, #[_, hd, tl]) =>
    let nmE ← Lean.Meta.whnf (Lean.mkApp (Lean.mkConst ``Fn.name) hd)
    let nm := match nmE with | .lit (.strVal s) => s | _ => ""
    let tlRes ← buildReachSublistL1 keep tl
    if keep nm then
      let (tlSub, tlPrf) := tlRes.getD (nilE, Lean.mkApp (Lean.mkConst ``sfSub_nil) tl)
      return some (Lean.mkApp3 (Lean.mkConst ``List.cons [u1]) fnTy hd tlSub,
        Lean.mkApp4 (Lean.mkConst ``sfSub_cons2) hd tlSub tl tlPrf)
    else return tlRes.map fun (s, p) => (s, Lean.mkApp4 (Lean.mkConst ``sfSub_cons) hd s tl p)
  | (c, _) =>
    let cs := c.toString
    if cs.endsWith ".lkSfDecodeLayer1_fns" || cs.endsWith ".lkStd3CleanCache_fns" ||
        cs.endsWith ".lkSfBufferCore_fns" || cs.endsWith ".lkQuot_fns" then return none
    else if c == ``lkSfEnvLocalCore_fns then
      let subE := Lean.mkApp3 (Lean.mkConst ``List.cons [u1]) fnTy
        (Lean.mkConst ``lk_sf_env_find_local) nilE
      return some (subE, Lean.mkConst ``sfSub_envLocalCore)
    else if c == ``lkSfEnvLocalRt_fns then
      let findRtE := Lean.mkApp4 (Lean.mkConst ``LeanQbe.T.Fn.mk)
        (Lean.toExpr "lk_env_find_rt")
        (Lean.mkApp (Lean.mkConst ``LeanQbe.T.Fn.as) (Lean.mkConst ``lk_sf_env_find_rt_local))
        (Lean.mkApp (Lean.mkConst ``LeanQbe.T.Fn.rs) (Lean.mkConst ``lk_sf_env_find_rt_local))
        (Lean.mkApp (Lean.mkConst ``LeanQbe.T.Fn.body) (Lean.mkConst ``lk_sf_env_find_rt_local))
      let subE := Lean.mkApp3 (Lean.mkConst ``List.cons [u1]) fnTy findRtE
        (Lean.mkApp3 (Lean.mkConst ``List.cons [u1]) fnTy
          (Lean.mkConst ``Env.Environment.lk_level_check_with_vis)
          (Lean.mkApp3 (Lean.mkConst ``List.cons [u1]) fnTy
            (Lean.mkConst ``Env.Environment.lk_level_check_structural) nilE))
      return some (subE, Lean.mkConst ``sfSub_envLocalRt)
    else match ← Lean.Meta.unfoldDefinition? e with
      | some e' => buildReachSublistL1 keep e'
      | none => return none

public section

/-- The `8` upstream-only / plain-unfold names excluded from clean SingleFile Layer-1/2 lifting. -/
@[expose] def sfTcBadUpstreamNames : List String :=
  [ "lk_env_is_quot_init", "lk_env_trust_level", "lk_env_find_raw"
  , "lk_env_contains", "lk_env_insert_core", "lk_env_add_const"
  , "lk_env_set_const", "lk_tc_unfold_definition" ]

/-- Exact backward-reachable Layer-1 callee names covering all clean `lkTcFullRecMod.externs`,
clean Layer-1b accel fns, non-cyclic Layer-2 fns, `lk_sf_tc_unfold_definition`, and
`c0_mheap_{malloc,free}`. -/
@[expose] def sfTcReachL1Names : List String :=
  by_elab
    let bad :=
      [ "lk_env_is_quot_init", "lk_env_trust_level", "lk_env_find_raw"
      , "lk_env_contains", "lk_env_insert_core", "lk_env_add_const"
      , "lk_env_set_const", "lk_tc_unfold_definition" ]
    let l1bFns := lkSfAccHookMod.fns.filter fun f =>
      [ "lk_tc_set_err", "lk_cpp0_try_reduce_accel", "lk_cpp0_try_reduce_accel_gated"
      , "lk_tc_accel_dispatch" ].contains f.name
    let recNms := lkTcFullRecMod.fns.map Fn.name
    let l2Fns := lkSfTcEngineSccMod.fns.filter fun f =>
      !recNms.contains f.name && f.name != "lk_tc_unfold_definition" &&
      f.name != "lk_tc_has_eta" && f.name != "lk_tc_get_first_cnstr"
    let seeds := (["c0_mheap_malloc", "c0_mheap_free"] ++
      (lkTcFullRecMod.externs.map Extern.name).filter (fun n => !bad.contains n) ++
      (l1bFns ++ l2Fns ++ [lk_sf_tc_unfold_definition]).flatMap
        (fun f => f.callees.map Prod.fst)).eraseDups.filter fun n => !bad.contains n
    return Lean.toExpr ((filterSfReachableFns seeds lkSfRtLiveMod.fns).map Fn.name)

/-- Membership predicate for `sfTcReachL1Names`. -/
@[expose] def sfTcReachL1Name (nm : Sym) : Bool := sfTcReachL1Names.contains nm

/-- Exact reachable Layer-1 `List Fn` (`<+ lkSfRtCoreEnv_fns`), materialized as a flat list of
`Fn` constants (`0` `whnf` on `lkSfEnvLocal*`, `0` `Std._proof_*` terms). -/
@[expose] def sfTcReachL1Fns : List Fn :=
  by_elab do
    let some (subE, _) ← buildReachSublistL1 (sfTcReachL1Names.contains ·)
        (Lean.mkConst ``lkSfRtCoreEnv_fns)
      | throwError "sfTcReachL1Fns: empty"
    return subE

/-- Reachable Layer-1 closed acyclic `Module`. -/
@[expose] def sfTcReachL1Mod : LeanQbe.T.Module :=
  { fns := sfTcReachL1Fns, externs := [], exits := [] }

/-- Clean Layer-1b accel hook names (`4` fns). -/
@[expose] def sfTcCleanL1bNames : List String :=
  [ "lk_tc_set_err", "lk_cpp0_try_reduce_accel", "lk_cpp0_try_reduce_accel_gated"
  , "lk_tc_accel_dispatch" ]

/-- Membership predicate for `sfTcCleanL1bNames`. -/
@[expose] def sfTcCleanL1bName (nm : Sym) : Bool := sfTcCleanL1bNames.contains nm

/-- Clean non-cyclic Layer-2 depth-1 helper names (`27` fns). -/
@[expose] def sfTcCleanL2D1Names : List String :=
  by_elab
    let recNms := lkTcFullRecMod.fns.map Fn.name
    let excl := [ "lk_tc_destroy", "lk_tc_sync_env", "lk_tc_unfold_definition_core"
                , "lk_sf_tc_unfold_app_spine", "lk_tc_unfold_definition"
                , "lk_tc_has_eta", "lk_tc_get_first_cnstr" ]
    return Lean.toExpr ((lkSfTcEngineSccMod.fns.map Fn.name).filter fun n =>
      !recNms.contains n && !excl.contains n)

/-- Exact non-cyclic Layer-2 DAG depth (`1..4`, with `lk_tc_unfold_definition` at depth `5`). -/
@[expose] def sfTcL2Depth (nm : Sym) : Nat :=
  if nm == "lk_sf_tc_unfold_app_spine" then 4
  else if nm == "lk_tc_unfold_definition_core" then 3
  else if nm == "lk_tc_destroy" || nm == "lk_tc_sync_env" then 2
  else if sfTcCleanL2D1Names.contains nm then 1
  else 0

/-- Membership predicate for clean depth-`1..4` Layer-2 helpers (`31` fns). -/
@[expose] def sfTcCleanL2Name (nm : Sym) : Bool :=
  1 ≤ sfTcL2Depth nm && sfTcL2Depth nm ≤ 4

/-- Clean Layer-1b filtered acyclic module (`4` fns). -/
@[expose] def sfCleanL1bMod : LeanQbe.T.Module :=
  { fns := lkSfAccHookMod.fns.filter fun f => sfTcCleanL1bName f.name
    externs := lkSfAccHookMod.externs.filter fun e => sfTcReachL1Name e.name
    exits := [] }

/-- Signatures of all `31` clean depth-`1..4` Layer-2 helpers. -/
@[expose] def sfTcCleanL2Sigs : List SigEntry :=
  (lkSfTcEngineSccMod.fns.filter fun g => sfTcCleanL2Name g.name).map Fn.sig

/-- Signatures of clean Layer-1/1b externs of `lkSfTcEngineSccMod`. -/
@[expose] def sfTcCleanL2ExtSigs : List SigEntry :=
  (lkSfTcEngineSccMod.externs.filter fun e =>
    sfTcReachL1Name e.name || sfTcCleanL1bName e.name).map Extern.sig

/-- Sublist witness `sfTcReachL1Fns <+ lkSfRtCoreEnv_fns`. -/
theorem sfTcReachL1Fns_sublist_rtCore : List.Sublist sfTcReachL1Fns lkSfRtCoreEnv_fns := by
  exact by_elab do
    let some (_, prf) ← buildReachSublistL1 (sfTcReachL1Names.contains ·)
        (Lean.mkConst ``lkSfRtCoreEnv_fns)
      | throwError "sfTcReachL1Fns_sublist_rtCore: empty"
    return prf

/-- Consolidated syntactic & byte-trie acyclicity certificate covering Layer 1 (`sfTcReachL1Mod`),
Layer 1b (`sfCleanL1bMod`), Layer 2 depth `1..4`, depth-`5` `lk_sf_tc_unfold_definition`, and all
`113/115` clean `lkTcFullRecMod.externs`. -/
theorem sfL1L2_checks_all :
    sfTcReachL1Mod.checkAcyclicTrie = true ∧
    (sfTcReachL1Fns.all fun f => sfIsLiveName f.name) = true ∧
    (sfTcReachL1Fns.all fun f => !sfTcBadUpstreamNames.contains f.name) = true ∧
    (sfTcReachL1Fns.all fnNoCallInd) = true ∧
    List.Sublist sfTcReachL1Fns lkSfRtLiveMod.fns ∧
    sfCleanL1bMod.checkAcyclicTrie = true ∧
    (let l1Sigs := sfTcReachL1Fns.map Fn.sig
     let l1bNms := lkSfAccHookMod.fns.map Fn.name
     sfCleanL1bMod.externs.all fun e => l1Sigs.contains e.sig && !l1bNms.contains e.name) = true ∧
    (let l2Nms := lkSfTcEngineSccMod.fns.map Fn.name
     lkSfTcEngineSccMod.externs.all fun e => !l2Nms.contains e.name) = true ∧
    (let l2Fns := lkSfTcEngineSccMod.fns
     let extSigs := lkSfTcEngineSccMod.externs.map Extern.sig
     let allSigs := sfTcCleanL2Sigs ++ sfTcCleanL2ExtSigs
     l2Fns.all fun f =>
       if sfTcCleanL2Name f.name then
         fnNoCallInd f &&
         f.checkCallsOk ((l2Fns.filter fun g =>
           1 ≤ sfTcL2Depth g.name && sfTcL2Depth g.name < sfTcL2Depth f.name).map Fn.sig ++
           extSigs) [] && f.checkCallsOk allSigs []
       else true) = true ∧
    (let l1S := sfTcReachL1Fns.map Fn.sig
     let l1bS := sfCleanL1bMod.fns.map Fn.sig
     (lkSfTcEngineSccMod.externs.map Extern.sig).all fun s =>
       (if sfTcReachL1Name s.1 then l1S.contains s else true) &&
       (if sfTcCleanL1bName s.1 then l1bS.contains s else true) &&
       !sfTcCleanL2Name s.1) = true ∧
    (let l2Sigs := sfTcCleanL2Sigs
     let extSigs := lkSfTcEngineSccMod.externs.map Extern.sig
     fnNoCallInd lk_sf_tc_unfold_definition &&
     lk_sf_tc_unfold_definition.checkCallsOk (l2Sigs ++ extSigs) [] &&
     lk_sf_tc_unfold_definition.checkCallsOk (l2Sigs ++ sfTcCleanL2ExtSigs) []) = true ∧
    ((lkSfTcEngineSccMod.externs.map Extern.sig).contains ("lk_env_is_quot_init", [i64], [i32]) &&
     !(lkSfTcEngineSccMod.fns.map Fn.name).contains "lk_env_is_quot_init") = true ∧
    (let l1S := sfTcReachL1Fns.map Fn.sig
     let l1bS := sfCleanL1bMod.fns.map Fn.sig
     let l2S := sfTcCleanL2Sigs
     let l2Ext := lkSfTcEngineSccMod.externs.map Extern.sig
     let l2Nms := lkSfTcEngineSccMod.fns.map Fn.name
     lkTcFullRecMod.externs.all fun ex =>
       ex.name == "lk_env_is_quot_init" || ex.name == "lk_tc_unfold_definition" ||
       ((l1S.contains ex.sig && l2Ext.contains ex.sig && !l2Nms.contains ex.name) ||
        (l1bS.contains ex.sig && l2Ext.contains ex.sig && !l2Nms.contains ex.name) ||
        l2S.contains ex.sig)) = true ∧
    (let l1S := sfTcReachL1Fns.map Fn.sig
     let l2S := sfTcCleanL2Sigs
     l1S.contains ("c0_mheap_malloc", [i64, i64], [i64]) &&
     l1S.contains ("c0_mheap_free", [i64, i64], []) &&
     l1S.contains ("lk_inc", [i64], []) &&
     l2S.contains ("lk_tc_state_clear_caches", [i64], []) &&
     l2S.contains ("lk_tc_init", [i64, i64, i32, i64, i64, i64], []) &&
     l2S.contains ("lk_tc_destroy", [i64], [])) = true := by
  have hLive : (sfTcReachL1Fns.all fun f => sfIsLiveName f.name) = true := by t_kernel_rfl
  exact ⟨by t_kernel_rfl, hLive, by t_kernel_rfl, by t_kernel_rfl,
    sublist_rtLive_of_all sfTcReachL1Fns_sublist_rtCore (List.all_eq_true.mpr fun f hf => by
      rw [← sfIsLiveName_eq]; exact List.all_eq_true.mp hLive f hf),
    by t_kernel_rfl, by t_kernel_rfl, by t_kernel_rfl, by t_kernel_rfl, by t_kernel_rfl,
    by t_kernel_rfl, by t_kernel_rfl, by t_kernel_rfl, by t_kernel_rfl⟩

end

-- Direct `#assert_std3` on 100% of public declarations!
#assert_std3 sfTcBadUpstreamNames
#assert_std3 sfTcReachL1Names
#assert_std3 sfTcReachL1Name
#assert_std3 sfTcReachL1Fns
#assert_std3 sfTcReachL1Mod
#assert_std3 sfTcCleanL1bNames
#assert_std3 sfTcCleanL1bName
#assert_std3 sfTcCleanL2D1Names
#assert_std3 sfTcL2Depth
#assert_std3 sfTcCleanL2Name
#assert_std3 sfCleanL1bMod
#assert_std3 sfTcCleanL2Sigs
#assert_std3 sfTcCleanL2ExtSigs
#assert_std3 sfTcReachL1Fns_sublist_rtCore
#assert_std3 sfL1L2_checks_all

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcBudgetStepSoundL1
