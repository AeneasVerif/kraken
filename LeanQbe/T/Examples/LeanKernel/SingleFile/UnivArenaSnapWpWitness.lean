/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpWitnessBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpBadHdr
import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Check
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDecOom
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# `0`-Hypothesis Positive Non-Vacuity Witnesses (`SingleFile/UnivArenaSnapWpWitness`)

Strictly architecture-free (`0` X64 / Amd64 / Arm64 / AArch64 imports `#eval` guard, `<= std3`,
`100%` direct `#assert_std3`, `0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` `maxHeartbeats`)
concrete finite-`Mem 64` positive inhabitation witnesses closing `[P0-2]`, `[P0-4]`, and `[P1-1]`:

1. **`nv_sfCheckDeclHooksInSpec_stream3_nonempty` (`0` hyps, `type.isForall == false`):**
   Exercises `lkSfDeclLoopSpec (sfCheckDeclHooksInSpec witRo witPsi)` with `check = 1#32` on a
   **non-empty 3-declaration stream** `[witDeclAx, witDeclDef, witDeclThm]`:
   - `witDeclAx`: `.axDecl` (`axiom A : Sort 0`),
   - `witDeclDef`: **non-`Sort 0/1` `.defnDecl`** (`def D : (∀ x : A, A) := fun x : A => x`,
     exercising `forallE`, `lam`, `bvar`, and `const`!),
   - `witDeclThm`: `.thmDecl` (`theorem T : A := D A`, exercising `app` and `const`!),
   traversing `sfExprCheckStructuralGenSpec`, `lkEnvRehashSpec` (`cap : 0 → 16`),
   `lkEnvInsertCoreSpec`, AND `sfEnvUpdateCleanSingleGenSpec` across all 3 declarations on an
   explicit finite `Mem 64` 1-page slab heap (`rc = 1#32`, `upEnv = 0#64`)!
2. **`nv_inductDecl_freeing_inhabited` (`0` hyps, `type.isForall == false`):**
   Exercises BOTH Round-3 real `LkIndHeapZoneFaithful` (instantiated on REAL compiled
   `c0MheapMallocSpec`, `c0MheapFreeSpec`, `lkTcStateInitExtSpec`, and `sfTcStateDestroyRealSpec`)
   AND Round-3 `sfCheckDeclHooksInSpec witRo witPsi` on a live `.inductDecl` (`inductive I : Prop`)
   with `check = 1#32`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpWitness

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj
open Core.Name Core.Level Core.Expr Core.Spec Core.ProofsTwoZone
open Env.Decl Env.Spec Env.ProofsUpstreamBase Env.ProofsEnv Env.ProofsEnvMut Env.QuotProofs
open Env.Std3CleanCacheWp Env.AddDeclProofs Env.AddDeclFullCert Env.InductiveCicBridge
open SingleFile.Wp SingleFile.Wp2 SingleFile.FullWpBadHdr SingleFile.FullWpEmbed
open SingleFile.Kernel SingleFile.UnivHeapDen
open SingleFile.UnivAddDeclOwned SingleFile.UnivAddDeclIndWpBase SingleFile.UnivAddDeclIndWp
open SingleFile.UnivSingleFileDeclLoop
open SingleFile.UnivAddDeclCoreWpBase SingleFile.UnivAddDeclCoreWpTable
open SingleFile.UnivArenaDriverWpBase SingleFile.UnivArenaSnapWpExprBase
open SingleFile.UnivArenaSnapWpCleanCore SingleFile.UnivArenaSnapWpInd
open SingleFile.UnivArenaSnapWpBase SingleFile.UnivArenaSnapWpZone
open SingleFile.UnivArenaSnapWpZoneOps SingleFile.UnivArenaSnapWpZoneStep
open SingleFile.UnivArenaSnapWpAll SingleFile.UnivTcCicRuntimeWpBase SingleFile.UnivTcCicEnvWpBase
open SingleFile.UnivArenaSnapWpWitnessBase
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivArenaSnapWpWitness leaked arch imports: {arch.toList}"

/-! ## 1. Constant-Val, Val-Has-Type, & Store-Const Checked-Mode Step Helpers -/

private theorem wit_det3_eq {p1 p2 p3 : BitVec 64} {v1 v2 : BitVec 64} {v3 : BitVec 32}
    {mR a b : Mem 64}
    (ha : ((cell64 p1 v1 ⋆ cell64 p2 v2 ⋆ cell (t := i32) p3 v3) ⋆ Eq mR) a)
    (hb : ((cell64 p1 v1 ⋆ cell64 p2 v2 ⋆ cell (t := i32) p3 v3) ⋆ Eq mR) b) : a = b := by
  obtain ⟨a1, a2, rfl, _, ha1, ha2⟩ := sep_iff.mp ha
  obtain ⟨b1, b2, rfl, _, hb1, hb2⟩ := sep_iff.mp hb
  change mR = a2 at ha2; change mR = b2 at hb2; subst ha2; subst hb2
  obtain ⟨x1, x2, rfl, _, hx1, hx2⟩ := sep_iff.mp ha1
  obtain ⟨y1, y2, rfl, _, hy1, hy2⟩ := sep_iff.mp hb1
  obtain ⟨x11, x12, rfl, _, hx11, hx12⟩ := sep_iff.mp hx1
  obtain ⟨y11, y12, rfl, _, hy11, hy12⟩ := sep_iff.mp hy1
  rw [hx11.symm.trans hy11, hx12.symm.trans hy12, hx2.symm.trans hy2]

private theorem wit_foldWpEnv_of_all_eq {fs : List Fn} {f : Fn} {nm : Sym} {as rs : List Ty}
    (hnm : f.name = nm) (has : f.as = as) (hrs : f.rs = rs) {xs : Tup Val as}
    {m : Mem 64} {Q : Post rs} (hmem : f ∈ fs)
    (hAll : ∀ g ∈ fs, g.name = nm → g = f)
    (hwp : ∀ Γ, f.body.wp Γ (has ▸ xs) m (hrs ▸ Q) (fun _ _ _ _ => False)) :
    sfFoldWpEnvX fs nm as rs xs m Q (fun _ _ _ _ => False) := by
  subst hnm; subst has; subst hrs
  induction fs with
  | nil => cases hmem
  | cons a tl ih =>
    dsimp only [sfFoldWpEnvX]
    by_cases he : f.name = a.name
    · rw [ite_eq_left he]
      have ha : a = f := hAll a List.mem_cons_self he.symm
      subst ha; exact ⟨rfl, rfl, hwp _⟩
    · rw [ite_eq_right he]
      rcases List.mem_cons.mp hmem with rfl | htl
      · exact absurd rfl he
      · exact ih htl fun g hg => hAll g (List.mem_cons_of_mem _ hg)

private theorem wit_dec_mem_live : lk_dec ∈ sfL1CoreLiveFns := by
  refine List.mem_filter.mpr ⟨?_, by t_kernel_rfl⟩
  have hCore : lk_dec ∈ lkObjCore_fns := by simp [lkObjCore_fns]
  have hObj : lk_dec ∈ lkObj_fns :=
    List.mem_append_left _ (List.mem_append_left _ hCore)
  have hMpz : lk_dec ∈ Runtime.MpzBridge.lkMpzBridgeMod.fns :=
    List.mem_append_left _ (List.mem_append_right _ hObj)
  have hName : lk_dec ∈ lkNameMod.fns := List.mem_append_left _ hMpz
  have hLevel : lk_dec ∈ lkLevelMod.fns := List.mem_append_left _ hName
  have hExpr : lk_dec ∈ lkExprMod.fns := List.mem_append_left _ hLevel
  have hExprEq : lk_dec ∈ Core.ExprEq.lkExprEqMod.fns :=
    List.mem_append_left _ (List.mem_append_left _ hExpr)
  have hCF : lk_dec ∈ Core.Abstract.lkCoreFullMod.fns :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hExprEq))
  dsimp only [lkSfRtCoreEnv_fns]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ hCF))))))))))))

private theorem wit_mem_sfL1CoreLiveFns_rt {g : Fn} (hg : g ∈ sfL1CoreLiveFns) :
    g ∈ lkSfRtCoreEnv_fns :=
  (List.mem_filter.mp hg).1

private theorem wit_ne_of_all {L : List Fn} {g : Fn} (hg : g ∈ L)
    (hall : L.all (fun f => f.name != "lk_dec") = true) (he : g.name = "lk_dec") : g = lk_dec := by
  have h := List.all_eq_true.mp hall g hg; rw [he] at h; cases h

private theorem wit_nd_canonAx :
    SingleFile.Decode.lkSfCanonAxiomSrc_fns.all (fun f => f.name != "lk_dec") = true := by
  t_kernel_rfl
private theorem wit_nd_gate :
    SingleFile.Decode.lkSfGateSrc_fns.all (fun f => f.name != "lk_dec") = true := by t_kernel_rfl
private theorem wit_nd_decPrim :
    SingleFile.Decode.lkSfDecPrimSrc_fns.all (fun f => f.name != "lk_dec") = true := by
  t_kernel_rfl
private theorem wit_nd_decDecl :
    SingleFile.Decode.lkSfDecDeclSrc_fns.all (fun f => f.name != "lk_dec") = true := by
  t_kernel_rfl
private theorem wit_nd_decModeV :
    SingleFile.Decode.lkSfDecModeVSrc_fns.all (fun f => f.name != "lk_dec") = true := by
  t_kernel_rfl
private theorem wit_nd_coreVm :
    Accel.CoreVM.coreVm_module.fns.all (fun f => f.name != "lk_dec") = true := by t_kernel_rfl
private theorem wit_nd_hookCodec :
    Accel.Hook.Codec.lkHookCodec_fns.all (fun f => f.name != "lk_dec") = true := by t_kernel_rfl
private theorem wit_nd_hookEnv :
    Accel.Hook.EnvPinned.lkHookEnv_fns.all (fun f => f.name != "lk_dec") = true := by t_kernel_rfl
private theorem wit_nd_hookDisp :
    Accel.Hook.Dispatch.lkHookDispatch_fns.all (fun f => f.name != "lk_dec") = true := by
  t_kernel_rfl
private theorem wit_nd_hookGate :
    Accel.Hook.ProofGate.lkHookProofGate_fns.all (fun f => f.name != "lk_dec") = true := by
  t_kernel_rfl
private theorem wit_nd_hookWp :
    Accel.Hook.DispatchWp.lkHookDispatchWp_fns.all (fun f => f.name != "lk_dec") = true := by
  t_kernel_rfl
private theorem wit_nd_quotBuild :
    Env.Quot.lkQuotBuild_fns.all (fun f => f.name != "lk_dec") = true := by t_kernel_rfl
private theorem wit_nd_quotCore :
    Env.Quot.lkQuotCore_fns.all (fun f => f.name != "lk_dec") = true := by t_kernel_rfl
private theorem wit_nd_localCtx :
    TypeChecker.LocalCtx.lkLocalCtx_fns.all (fun f => f.name != "lk_dec") = true := by t_kernel_rfl
private theorem wit_nd_exprMap :
    Core.ExprMap.lkExprMap_fns.all (fun f => f.name != "lk_dec") = true := by t_kernel_rfl
private theorem wit_nd_bufCore :
    lkSfBufferCore_fns.all (fun f => f.name != "lk_dec") = true := by t_kernel_rfl
private theorem wit_nd_rbMap :
    Runtime.RbMap.lkRbMap_fns.all (fun f => f.name != "lk_dec") = true := by t_kernel_rfl
private theorem wit_nd_c0pp1 :
    Env.C0pp1Prelude.lkC0pp1Util_fns.all (fun f => f.name != "lk_dec") = true := by t_kernel_rfl
private theorem wit_nd_whnf :
    Env.WhnfCore.lkWhnfCore_fns.all (fun f => f.name != "lk_dec") = true := by t_kernel_rfl
private theorem wit_nd_cleanCache :
    Env.Std3CleanCacheC0.lkStd3CleanCache_fns.all (fun f => f.name != "lk_dec") = true := by
  t_kernel_rfl
private theorem wit_nd_envRt :
    Env.Environment.lkEnvRt_fns.all (fun f => f.name != "lk_dec") = true := by t_kernel_rfl
private theorem wit_nd_envCore :
    Env.Environment.lkEnv_fns.all (fun f => f.name != "lk_dec") = true := by t_kernel_rfl
private theorem wit_nd_decl :
    lkDecl_fns.all (fun f => f.name != "lk_dec") = true := by t_kernel_rfl
private theorem wit_nd_abstract :
    Core.Abstract.lkAbstract_fns.all (fun f => f.name != "lk_dec") = true := by t_kernel_rfl
private theorem wit_nd_inst :
    Core.Instantiate.lkInstantiate_fns.all (fun f => f.name != "lk_dec") = true := by t_kernel_rfl
private theorem wit_nd_replace :
    Core.Replace.lkReplace_fns.all (fun f => f.name != "lk_dec") = true := by t_kernel_rfl
private theorem wit_nd_exprEq :
    Core.ExprEq.lkExprEq_fns.all (fun f => f.name != "lk_dec") = true := by t_kernel_rfl
private theorem wit_nd_hashMap :
    Runtime.HashMap.lkHashMap_fns.all (fun f => f.name != "lk_dec") = true := by t_kernel_rfl
private theorem wit_nd_expr :
    lkExpr_fns.all (fun f => f.name != "lk_dec") = true := by t_kernel_rfl
private theorem wit_nd_level :
    lkLevel_fns.all (fun f => f.name != "lk_dec") = true := by t_kernel_rfl
private theorem wit_nd_name :
    lkName_fns.all (fun f => f.name != "lk_dec") = true := by t_kernel_rfl
private theorem wit_nd_mpz :
    Runtime.MpzBridge.lkMpz_fns.all (fun f => f.name != "lk_dec") = true := by t_kernel_rfl
private theorem wit_nd_mheap :
    c0MultiHeapMod.fns.all (fun f => f.name != "lk_dec") = true := by t_kernel_rfl
private theorem wit_nd_mpzPrims :
    Runtime.MpzBridge.lkMpzLimbPrims.all (fun f => f.name != "lk_dec") = true := by t_kernel_rfl
private theorem wit_nd_objNonCtor :
    lkObjNonCtor_fns.all (fun f => f.name != "lk_dec") = true := by t_kernel_rfl
private theorem wit_nd_objCtor :
    lkObjCtor_fns.all (fun f => f.name != "lk_dec") = true := by t_kernel_rfl

private theorem wit_nd_envLocalCore {g : Fn} (hg : g ∈ lkSfEnvLocalCore_fns)
    (he : g.name = "lk_dec") : g = lk_dec := by
  dsimp only [lkSfEnvLocalCore_fns] at hg
  rcases List.mem_append.mp hg with h1 | h2
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
    rcases h1 with rfl | rfl <;> cases he
  · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp h2
    have hname : (if f.name == "lk_env_is_quot_init" then
          { lk_sf_env_is_quot_init with name := f.name }
        else if f.name == "lk_env_trust_level" then
          { lk_sf_env_trust_level with name := f.name }
        else if f.name == "lk_env_find_raw" then
          { lk_sf_env_find_local with name := f.name }
        else if f.name == "lk_env_insert_core" then
          { lk_sf_env_insert_core_local with name := f.name }
        else f).name = f.name := by
      split; · rfl
      split; · rfl
      split; · rfl
      split <;> rfl
    rw [hname] at he
    have h := List.all_eq_true.mp wit_nd_envCore f (List.mem_filter.mp hf).1
    rw [he] at h; cases h

private theorem wit_nd_envLocalRt {g : Fn} (hg : g ∈ lkSfEnvLocalRt_fns)
    (he : g.name = "lk_dec") : g = lk_dec := by
  dsimp only [lkSfEnvLocalRt_fns] at hg
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hg
  have hname : (if f.name == "lk_env_find_rt" then
        { lk_sf_env_find_rt_local with name := f.name }
      else if f.name == "lk_env_contains_rt" then
        { lk_sf_env_contains_rt_local with name := f.name }
      else f).name = f.name := by
    split; · rfl
    split <;> rfl
  rw [hname] at he
  have h := List.all_eq_true.mp wit_nd_envRt f hf
  rw [he] at h; cases h

private theorem wit_dec_all_eq : ∀ g ∈ lkSfRtCoreEnv_fns, g.name = "lk_dec" → g = lk_dec := by
  intro g hg he
  simp only [lkSfRtCoreEnv_fns, Core.Abstract.lkCoreFullMod, Core.ExprEq.lkExprEqMod,
    lkExprMod, lkLevelMod, lkNameMod, Runtime.MpzBridge.lkMpzBridgeMod, lkObj_fns,
    Env.Quot.lkQuot_fns, Accel.Hook.DispatchWp.lkWpHookMod,
    Accel.Hook.Dispatch.lkHookDispatchMod, Accel.Hook.EnvPinned.lkHookEnvMod,
    Accel.Hook.Codec.lkHookCodecMod, SingleFile.Decode.lkSfDecodeLayer1_fns,
    List.mem_append, or_assoc] at hg
  rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact wit_ne_of_all h wit_nd_mheap he
  · exact wit_ne_of_all h wit_nd_mpzPrims he
  · simp only [lkObjCore_fns, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | rfl | cases he
  · exact wit_ne_of_all h wit_nd_objCtor he
  · exact wit_ne_of_all h wit_nd_objNonCtor he
  · exact wit_ne_of_all h wit_nd_mpz he
  · exact wit_ne_of_all h wit_nd_name he
  · exact wit_ne_of_all h wit_nd_level he
  · exact wit_ne_of_all h wit_nd_expr he
  · exact wit_ne_of_all h wit_nd_hashMap he
  · exact wit_ne_of_all h wit_nd_exprEq he
  · exact wit_ne_of_all h wit_nd_replace he
  · exact wit_ne_of_all h wit_nd_inst he
  · exact wit_ne_of_all h wit_nd_abstract he
  · exact wit_ne_of_all h wit_nd_decl he
  · exact wit_nd_envLocalCore h he
  · exact wit_nd_envLocalRt h he
  · exact wit_ne_of_all h wit_nd_cleanCache he
  · exact wit_ne_of_all h wit_nd_whnf he
  · exact wit_ne_of_all h wit_nd_c0pp1 he
  · exact wit_ne_of_all h wit_nd_rbMap he
  · exact wit_ne_of_all h wit_nd_bufCore he
  · exact wit_ne_of_all h wit_nd_exprMap he
  · exact wit_ne_of_all h wit_nd_localCtx he
  · exact wit_ne_of_all h wit_nd_quotBuild he
  · exact wit_ne_of_all h wit_nd_quotCore he
  · exact wit_ne_of_all h wit_nd_coreVm he
  · exact wit_ne_of_all h wit_nd_hookCodec he
  · exact wit_ne_of_all h wit_nd_hookEnv he
  · exact wit_ne_of_all h wit_nd_hookDisp he
  · exact wit_ne_of_all h wit_nd_hookGate he
  · exact wit_ne_of_all h wit_nd_hookWp he
  · exact wit_ne_of_all h wit_nd_canonAx he
  · exact wit_ne_of_all h wit_nd_gate he
  · exact wit_ne_of_all h wit_nd_decPrim he
  · exact wit_ne_of_all h wit_nd_decDecl he
  · exact wit_ne_of_all h wit_nd_decModeV he

attribute [local irreducible] sfL1CoreLiveFns

private theorem wit_lkCps_eq {as rs : List Ty} (S : Spec as rs) (xs : Tup Val as)
    (Q : Post rs) (m : Mem 64) :
    lkCps S xs Q m = S xs m Q (fun _ _ _ _ => False) := rfl

private theorem wit_lkExpVoidCps_eq {as : List Ty} (S : Spec as [.bool, i32]) (xs : Tup Val as)
    (onErr : BitVec 32 → Mem 64 → Prop) (onOk : Mem 64 → Prop) (m : Mem 64) :
    lkExpVoidCps S xs onErr onOk m =
      S xs m (fun (ok, e, ()) m' => if ok = false then onErr e m' else onOk m')
        (fun _ _ _ _ => False) := rfl

private theorem wit_lkExpValCps_eq {as : List Ty} (S : Spec as [.bool, i64, i32])
    (xs : Tup Val as) (onErr : BitVec 32 → Mem 64 → Prop)
    (onOk : BitVec 64 → Mem 64 → Prop) (m : Mem 64) :
    lkExpValCps S xs onErr onOk m =
      S xs m (fun (ok, v, e, ()) m' => if ok = false then onErr e m' else onOk v m')
        (fun _ _ _ _ => False) := rfl

private theorem wit_lkExpBoolCps_eq {as : List Ty} (S : Spec as [.bool, .bool, i32])
    (xs : Tup Val as) (onErr : BitVec 32 → Mem 64 → Prop)
    (onOk : Bool → Mem 64 → Prop) (m : Mem 64) :
    lkExpBoolCps S xs onErr onOk m =
      S xs m (fun (ok, b, e, ()) m' => if ok = false then onErr e m' else onOk b m')
        (fun _ _ _ _ => False) := rfl

private theorem wit_dec_scalar1 {m : Mem 64} {Q : Post [i32]} (hQ : Q (0#32, ()) m) :
    lkCps sfDecRealSpec (witRt, 1#64, ()) Q m :=
  (wit_lkCps_eq sfDecRealSpec (witRt, 1#64, ()) Q m).mpr (by
    dsimp only [sfDecRealSpec, sfL1WpEnv]
    exact wit_foldWpEnv_of_all_eq (f := lk_dec) rfl rfl rfl
      (List.mem_reverse.mpr wit_dec_mem_live)
      (fun g hg he => wit_dec_all_eq g (wit_mem_sfL1CoreLiveFns_rt (List.mem_reverse.mp hg)) he)
      (fun Γ => Runtime.ProofsLeanObjDecOom.lk_dec_nonfree_wp Γ (witRt, 1#64, ()) m Q
        (fun _ _ _ _ => False) (by
          dsimp only [lkDecNonFreeSpec]
          rw [ite_eq_left (Or.inr (by decide))]
          exact hQ)))

attribute [local irreducible] sfDecRealSpec

private theorem wit_checkConstantVal_step {H : LkHeapMap} {regs : List RegionEntry}
    {live : AllocMap} {es cap len ver ctxRaw opsRaw cvalP nmP tyP : BitVec 64}
    {slots : List LkEnvSlot} {seen : List LkName} {nm : LkName} {ty : LkExpr}
    {R : Mem 64 → Prop} {m : Mem 64} {errQ : BitVec 32 → Mem 64 → Prop} {K : Mem 64 → Prop}
    (hinv : LkLiveHeapInv witRt H m)
    (hMpzB : LkHeapMpzBounded H)
    (hCval : LkTwoZoneCtor H LkPersistMap.empty cvalP 0 [nmP, 1#64, tyP] [])
    (hNm : LiveNameIn H nmP nm) (hTy : LiveExprIn H tyP ty)
    (hFresh : nm ∉ seen)
    (hCap : (cap = 0#64 ∧ es = 0#64) ∨ (cap = 16#64 ∧ es ≠ 0#64 ∧ slots.length = 16))
    (hUsed : ∀ ent ∈ slots, (ent.state &&& 3#64) = 1#64 →
      ∃ nm', LiveNameIn H ent.name nm' ∧ ent.hash = nm'.hash ∧ nm' ∈ seen)
    (hnoMVar : lkDataHasExprMVar ty.data = false ∧ lkDataHasLevelMVar ty.data = false ∧
      lkDataHasFVar ty.data = false ∧ lkDataLooseBVarRange ty.data = 0)
    (hTagOk : witExprTag ty ≠ 0 ∧ witExprTag ty ≠ 1 ∧ witExprTag ty ≠ 2 ∧ witExprTag ty ≤ 11)
    (hop0 : opsRaw ≠ 0#64)
    (hm : (MultiHeapInv witRt regs live ⋆ lkRtMetaMem witRt witRm0 ⋆ lkHeapObjsMem H witAddrsH ⋆
      lkEnvFullMem (witSlot 0) es cap len 0#64 0#32 0#32 ver 0#64 0#64 ⋆
      (if cap = 0#64 then emp else lkEnvSlots es slots) ⋆
      lkAddDeclTcOpsMem opsRaw witChkFn witEsFn witIpFn witDeFn witAiFn ctxRaw 0#32 0#32 ⋆ R) m)
    (hErr : ∀ e rg1 m1, e ≠ 0#32 → SameRegionsGeom regs rg1 →
      (MultiHeapInv witRt rg1 live ⋆ lkRtMetaMem witRt witRm0 ⋆ lkHeapObjsMem H witAddrsH ⋆
       lkEnvFullMem (witSlot 0) es cap len 0#64 0#32 0#32 ver 0#64 0#64 ⋆
       (if cap = 0#64 then emp else lkEnvSlots es slots) ⋆
       lkAddDeclTcOpsMem opsRaw witChkFn witEsFn witIpFn witDeFn witAiFn ctxRaw 0#32 0#32 ⋆ R) m1 →
      errQ e m1)
    (hK : ∀ rg1 m1, SameRegionsGeom regs rg1 →
      (MultiHeapInv witRt rg1 live ⋆ lkRtMetaMem witRt witRm0 ⋆ lkHeapObjsMem H witAddrsH ⋆
       lkEnvFullMem (witSlot 0) es cap len 0#64 0#32 0#32 ver 0#64 0#64 ⋆
       (if cap = 0#64 then emp else lkEnvSlots es slots) ⋆
       lkAddDeclTcOpsMem opsRaw witChkFn witEsFn witIpFn witDeFn witAiFn ctxRaw 0#32 0#32 ⋆ R) m1 →
      LkLiveHeapInv witRt H m1 → K m1) :
    lkExpVoidCps (sfLeanCheckConstantValRealSpec witPsi lkCheckNameSpec)
      (witRt, 0#64, witSlot 0, cvalP, 1#32, opsRaw, ()) errQ K m := by
  have hEnv0 : witSlot 0 ≠ 0#64 := fun h => by
    have := congrArg BitVec.toNat h
    rw [witSlot_toNat 0 (by decide), show (0#64 : BitVec 64).toNat = 0 from rfl] at this; omega
  have hNm0 : nmP ≠ 0#64 := by
    cases nm with
    | anonymous => rw [hNm]; decide
    | str _ _ => rcases hNm with ⟨_, _, hc, _, _⟩; exact hc.1
    | num _ _ => rcases hNm with ⟨_, _, hc, _, _⟩; exact hc.1
  rw [wit_lkExpVoidCps_eq]; dsimp only [sfLeanCheckConstantValRealSpec]
  have hBadCv : ¬ (witRt = 0#64 ∨ witSlot 0 = 0#64 ∨ cvalP = 0#64 ∨
      isTaggedScalar cvalP = true) := by
    rintro (h | h | h | h)
    · cases h
    · exact hEnv0 h
    · exact hCval.1 h
    · rw [hCval.2.1] at h; cases h
  rw [ite_eq_right hBadCv, ite_eq_right hop0]
  refine ⟨witChkFn, witEsFn, _, by unfold lkAddDeclTcOpsMem at hm; fperm hm, ?_⟩
  rw [ite_eq_right (by rintro (h | h) <;> cases h)]
  obtain ⟨R0, hR0⟩ := liveCtor_field_cell64 hinv hCval (i := 0) (by simp)
  obtain ⟨R1, hR1⟩ := liveCtor_field_cell64 hinv hCval (i := 1) (by simp)
  obtain ⟨R2, hR2⟩ := liveCtor_field_cell64 hinv hCval (i := 2) (by simp)
  rw [wit_lkCps_eq (lkFieldGetSpec 0)]; dsimp only [lkFieldGetSpec]
  refine ⟨nmP, R0, by simpa using hR0, ?_⟩
  rw [wit_lkCps_eq (lkFieldGetSpec 1)]; dsimp only [lkFieldGetSpec]
  refine ⟨1#64, R1, by simpa [show 8 + 1 * 8 = 16 by decide] using hR1, ?_⟩
  rw [wit_lkCps_eq (lkFieldGetSpec 2)]; dsimp only [lkFieldGetSpec]
  refine ⟨tyP, R2, by simpa [show 8 + 2 * 8 = 24 by decide] using hR2, ?_⟩
  rw [wit_lkCps_eq lkCheckNameSpec]; dsimp only [lkCheckNameSpec]
  rw [wit_lkCps_eq lkEnvContainsSpec]; dsimp only [lkEnvContainsSpec]
  rw [ite_eq_right (by rintro (h | h); exact hEnv0 h; exact hNm0 h)]
  dsimp only [lkEnvFindRawSpec]
  rw [ite_eq_right (by rintro (h | h); exact hEnv0 h; exact hNm0 h)]
  refine ⟨es, cap, 0#64, _, by unfold lkEnvFullMem lkEnvStructMem at hm; fperm hm, ?_⟩
  let Q0 : Post [.bool, i32] := fun (ok, e, ()) m' => if ok = false then errQ e m' else K m'
  have hAfterName :
      lkExpVoidCps lkExpectOkRcSpec (witRt, 0#32, ()) (fun e m' => Q0 (false, e, ()) m')
        (lkCps lkCheckDupUnivParamsSpec (0#64, 1#64, ()) (fun (e2, ()) =>
        lkExpVoidCps lkExpectOkRcSpec (witRt, e2, ()) (fun e m' => Q0 (false, e, ()) m')
        (lkCps sfExprCheckStructuralGenSpec (witRt, tyP, ()) (fun (e3s, ()) =>
        lkExpVoidCps lkExpectOkRcSpec (witRt, e3s, ()) (fun e m' => Q0 (false, e, ()) m')
        (lkCps lkCheckNoMVarNoFVarSpec (tyP, ()) (fun (e3, ()) =>
        lkExpVoidCps lkExpectOkRcSpec (witRt, e3, ()) (fun e m' => Q0 (false, e, ()) m')
        (lkCps lkCheckNoLooseBVarsSpec (tyP, ()) (fun (e4, ()) =>
        lkExpVoidCps lkExpectOkRcSpec (witRt, e4, ()) (fun e m' => Q0 (false, e, ()) m')
        (lkExpValCps (sfTcExprCallRealSpec witPsi 0#64 13#32)
          (witRt, opsRaw, witSlot 0, 1#32, tyP, 1#64, ()) (fun e m' => Q0 (false, e, ()) m')
          fun sortE =>
        lkExpValCps (sfTcExprCallRealSpec witPsi 8#64 7#32)
          (witRt, opsRaw, witSlot 0, 1#32, sortE, tyP, ())
          (fun e m' => lkCps sfDecRealSpec (witRt, sortE, ())
            (fun _ m'' => Q0 (false, e, ()) m'') m')
          fun ens => lkCps sfDecRealSpec (witRt, ens, ()) (fun _ =>
            lkCps sfDecRealSpec (witRt, sortE, ())
              (fun _ m'' => Q0 (true, 0#32, ()) m'')))))))))))
        m := by
    rw [wit_lkExpVoidCps_eq]; dsimp only [lkExpectOkRcSpec]
    rw [ite_eq_right (by decide : ¬ (0#32 : BitVec 32) ≠ 0#32),
      ite_eq_right (by decide : (true : Bool) ≠ false)]
    rw [wit_lkCps_eq]; dsimp only [lkCheckDupUnivParamsSpec]
    refine ⟨[], (by dsimp only [lkUpNameListAt]; decide), ?_⟩
    rw [wit_lkExpVoidCps_eq]; dsimp only [lkExpectOkRcSpec]
    rw [ite_eq_right (by simp), ite_eq_right (by decide : (true : Bool) ≠ false)]
    refine wit_checkExpr_step hinv hTy (by fperm hm) hnoMVar hTagOk
      (fun e rg1 m1 he hg1 hm1 => by
        dsimp only [Q0]; rw [ite_eq_left rfl]; exact hErr e rg1 m1 he hg1 (by fperm hm1))
      fun rg1 m1 hg1 hm1 hinv1 => ?_
    rw [wit_lkExpValCps_eq]; dsimp only [sfTcExprCallRealSpec]
    obtain ⟨mR1, hm1T, _⟩ := sep_tighten_r (by
      unfold lkAddDeclTcOpsMem at hm1
      have hm1' : ((cell64 (opsRaw + 0#64) witChkFn ⋆ cell64 (opsRaw + 40#64) ctxRaw ⋆
          cell (t := i32) (opsRaw + 48#64) 0#32) ⋆
          (cell64 (opsRaw + 8#64) witEsFn ⋆ cell64 (opsRaw + 16#64) witIpFn ⋆
           cell64 (opsRaw + 24#64) witDeFn ⋆ cell64 (opsRaw + 32#64) witAiFn ⋆
           cell (t := i32) (opsRaw + 52#64) 0#32 ⋆ MultiHeapInv witRt rg1 live ⋆
           lkRtMetaMem witRt witRm0 ⋆ lkHeapObjsMem H witAddrsH ⋆
           lkEnvFullMem (witSlot 0) es cap len 0#64 0#32 0#32 ver 0#64 0#64 ⋆
           (if cap = 0#64 then emp else lkEnvSlots es slots) ⋆ R)) m1 := by
        rw [BitVec.add_zero]; fperm hm1
      exact hm1')
    refine ⟨witChkFn, ctxRaw, 0#32, Eq mR1, by fperm hm1T, fun mw1 hmw1 => ?_⟩
    have hmw1Eq : mw1 = m1 := wit_det3_eq (by fperm hmw1) hm1T
    subst mw1
    dsimp only [witPsi]; rw [ite_eq_left (Or.inl rfl)]; refine ⟨rfl, 0#32, _, by fperm hm1T, ?_⟩
    rw [ite_eq_right (by decide : ¬ ((0#32 : BitVec 32) ≠ 0#32 ∨ (1#64 : BitVec 64) = 0#64))]
    rw [ite_eq_right (by decide : (true : Bool) ≠ false)]
    rw [wit_lkExpValCps_eq]; dsimp only [sfTcExprCallRealSpec]
    obtain ⟨mR2, hm2T, _⟩ := sep_tighten_r (by
      unfold lkAddDeclTcOpsMem at hm1
      exact (by fperm hm1 : ((cell64 (opsRaw + 8#64) witEsFn ⋆ cell64 (opsRaw + 40#64) ctxRaw ⋆
        cell (t := i32) (opsRaw + 48#64) 0#32) ⋆ _) m1))
    refine ⟨witEsFn, ctxRaw, 0#32, Eq mR2, by fperm hm2T, fun mw2 hmw2 => ?_⟩
    have hmw2Eq : mw2 = m1 := wit_det3_eq (by fperm hmw2) hm2T
    subst mw2
    dsimp only [witPsi]; rw [ite_eq_left (Or.inr rfl)]
    refine ⟨rfl, 0#32, _, by fperm hm2T, ?_⟩
    rw [ite_eq_right (by decide : ¬ ((0#32 : BitVec 32) ≠ 0#32 ∨ (1#64 : BitVec 64) = 0#64))]
    rw [ite_eq_right (by decide : (true : Bool) ≠ false)]
    exact wit_dec_scalar1 (wit_dec_scalar1 (by
      dsimp only [Q0]; rw [ite_eq_right (by decide : (true : Bool) ≠ false)]
      exact hK rg1 m1 hg1 (by fperm hm1) hinv1))
  rcases hCap with ⟨rfl, rfl⟩ | ⟨rfl, hes0, hsl16⟩
  · rw [ite_eq_right (fun h => h.1 rfl), ite_eq_left rfl,
      ite_eq_right (by decide : ¬ (0#64 : BitVec 64) ≠ 0#64),
      ite_eq_right (by decide : ¬ (0#32 : BitVec 32) ≠ 0#32)]
    exact hAfterName
  · rw [ite_eq_left ⟨by decide, hes0⟩]
    obtain ⟨kns, hMeta, hSeenK⟩ := wit_slots_meta_of_env hinv hMpzB hUsed
    rw [ite_eq_right (by decide : (16#64 : BitVec 64) ≠ 0#64)] at hm
    refine ⟨slots, kns, nm,
      MultiHeapInv witRt regs live ⋆ lkRtMetaMem witRt witRm0 ⋆ lkHeapObjsMem H witAddrsH ⋆
      lkEnvFullMem (witSlot 0) es 16#64 len 0#64 0#32 0#32 ver 0#64 0#64 ⋆
      lkAddDeclTcOpsMem opsRaw witChkFn witEsFn witIpFn witDeFn witAiFn ctxRaw 0#32 0#32 ⋆ R,
      by decide, by decide, hsl16, by fperm hm,
      liveNameIn_to_upNameAt hinv hMpzB hNm, hMeta, ?_⟩
    rw [wit_findSlot_none hSeenK hFresh]; dsimp only
    rw [ite_eq_right (by decide : ¬ (0#64 : BitVec 64) ≠ 0#64),
      ite_eq_right (by decide : ¬ (0#32 : BitVec 32) ≠ 0#32)]
    exact hAfterName

private theorem wit_checkValHasType_step {H : LkHeapMap} {regs : List RegionEntry}
    {live : AllocMap} {ctxRaw opsRaw cvalP nmP valP tyP : BitVec 64} {val : LkExpr}
    {R : Mem 64 → Prop} {m : Mem 64} {errQ : BitVec 32 → Mem 64 → Prop} {K : Mem 64 → Prop}
    (hinv : LkLiveHeapInv witRt H m)
    (hCval : LkTwoZoneCtor H LkPersistMap.empty cvalP 0 [nmP, 1#64, tyP] [])
    (hVal : LiveExprIn H valP val)
    (hnoMVar : lkDataHasExprMVar val.data = false ∧ lkDataHasLevelMVar val.data = false ∧
      lkDataHasFVar val.data = false ∧ lkDataLooseBVarRange val.data = 0)
    (hTagOk : witExprTag val ≠ 0 ∧ witExprTag val ≠ 1 ∧ witExprTag val ≠ 2 ∧ witExprTag val ≤ 11)
    (hop0 : opsRaw ≠ 0#64)
    (hm : (MultiHeapInv witRt regs live ⋆
      lkAddDeclTcOpsMem opsRaw witChkFn witEsFn witIpFn witDeFn witAiFn ctxRaw 0#32 0#32 ⋆ R) m)
    (hErr : ∀ e rg1 m1, e ≠ 0#32 → SameRegionsGeom regs rg1 →
      (MultiHeapInv witRt rg1 live ⋆
       lkAddDeclTcOpsMem opsRaw witChkFn witEsFn witIpFn witDeFn witAiFn ctxRaw 0#32 0#32 ⋆ R) m1 →
      errQ e m1)
    (hK : ∀ rg1 m1, SameRegionsGeom regs rg1 →
      (MultiHeapInv witRt rg1 live ⋆
       lkAddDeclTcOpsMem opsRaw witChkFn witEsFn witIpFn witDeFn witAiFn ctxRaw 0#32 0#32 ⋆ R) m1 →
      LkLiveHeapInv witRt H m1 → K m1) :
    lkExpVoidCps (sfLeanCheckValHasTypeRealSpec witPsi)
      (witRt, witSlot 0, cvalP, valP, 1#32, opsRaw, ()) errQ K m := by
  have hEnv0 : witSlot 0 ≠ 0#64 := fun h => by
    have := congrArg BitVec.toNat h
    rw [witSlot_toNat 0 (by decide), show (0#64 : BitVec 64).toNat = 0 from rfl] at this; omega
  rw [wit_lkExpVoidCps_eq]; dsimp only [sfLeanCheckValHasTypeRealSpec]
  have hBadCv : ¬ (witRt = 0#64 ∨ witSlot 0 = 0#64 ∨ cvalP = 0#64 ∨
      isTaggedScalar cvalP = true) := by
    rintro (h | h | h | h)
    · cases h
    · exact hEnv0 h
    · exact hCval.1 h
    · rw [hCval.2.1] at h; cases h
  rw [ite_eq_right hBadCv, ite_eq_right hop0]
  refine ⟨witChkFn, witDeFn, _, by unfold lkAddDeclTcOpsMem at hm; fperm hm, ?_⟩
  rw [ite_eq_right (by rintro (h | h) <;> cases h)]
  refine wit_checkExpr_step hinv hVal (by fperm hm) hnoMVar hTagOk
    (fun e rg1 m1 he hg1 hm1 => by rw [ite_eq_left rfl]; exact hErr e rg1 m1 he hg1 (by fperm hm1))
    fun rg1 m1 hg1 hm1 hinv1 => ?_
  obtain ⟨R1, hR1⟩ := liveCtor_field_cell64 hinv1 hCval (i := 1) (by simp)
  obtain ⟨R2, hR2⟩ := liveCtor_field_cell64 hinv1 hCval (i := 2) (by simp)
  rw [wit_lkCps_eq (lkFieldGetSpec 1)]; dsimp only [lkFieldGetSpec]
  refine ⟨1#64, R1, by simpa [show 8 + 1 * 8 = 16 by decide] using hR1, ?_⟩
  rw [wit_lkCps_eq (lkFieldGetSpec 2)]; dsimp only [lkFieldGetSpec]
  refine ⟨tyP, R2, by simpa [show 8 + 2 * 8 = 24 by decide] using hR2, ?_⟩
  rw [wit_lkExpValCps_eq]; dsimp only [sfTcExprCallRealSpec]
  obtain ⟨mR1, hm1T, _⟩ := sep_tighten_r (by
    unfold lkAddDeclTcOpsMem at hm1
    have hm1' : ((cell64 (opsRaw + 0#64) witChkFn ⋆ cell64 (opsRaw + 40#64) ctxRaw ⋆
        cell (t := i32) (opsRaw + 48#64) 0#32) ⋆
        (cell64 (opsRaw + 8#64) witEsFn ⋆ cell64 (opsRaw + 16#64) witIpFn ⋆
         cell64 (opsRaw + 24#64) witDeFn ⋆ cell64 (opsRaw + 32#64) witAiFn ⋆
         cell (t := i32) (opsRaw + 52#64) 0#32 ⋆ MultiHeapInv witRt rg1 live ⋆ R)) m1 := by
      rw [BitVec.add_zero]; fperm hm1
    exact hm1')
  refine ⟨witChkFn, ctxRaw, 0#32, Eq mR1, by fperm hm1T, fun mw1 hmw1 => ?_⟩
  have hmw1Eq : mw1 = m1 := wit_det3_eq (by fperm hmw1) hm1T
  subst mw1
  dsimp only [witPsi]; rw [ite_eq_left (Or.inl rfl)]
  refine ⟨rfl, 0#32, _, by fperm hm1T, ?_⟩
  rw [ite_eq_right (by decide : ¬ ((0#32 : BitVec 32) ≠ 0#32 ∨ (1#64 : BitVec 64) = 0#64))]
  rw [ite_eq_right (by decide : (true : Bool) ≠ false)]
  rw [wit_lkExpBoolCps_eq]; dsimp only [lkTcIsDefEqSpec]
  obtain ⟨mR2, hm2T, _⟩ := sep_tighten_r (by
    unfold lkAddDeclTcOpsMem at hm1
    exact (by fperm hm1 : ((cell64 (opsRaw + 24#64) witDeFn ⋆ cell64 (opsRaw + 40#64) ctxRaw ⋆
      cell (t := i32) (opsRaw + 48#64) 0#32) ⋆ _) m1))
  refine ⟨witDeFn, ctxRaw, 0#32, Eq mR2, by fperm hm2T, fun mw2 hmw2 => ?_⟩
  have hmw2Eq : mw2 = m1 := wit_det3_eq (by fperm hmw2) hm2T
  subst mw2
  dsimp only [witPsi]
  rw [ite_eq_right (by rintro (h | h) <;> cases h), ite_eq_left (Or.inr rfl)]
  refine ⟨rfl, 0#32, _, by fperm hm2T, ?_⟩
  rw [ite_eq_right (by decide : ¬ (0#32 : BitVec 32) ≠ 0#32)]
  rw [ite_eq_right (by decide : (true : Bool) ≠ false)]
  exact wit_dec_scalar1 (by
    rw [ite_eq_right (by decide), ite_eq_right (by decide : (true : Bool) ≠ false)]
    exact hK rg1 m1 hg1 (by fperm hm1) hinv1)

private theorem wit_storeConst_step {H : LkHeapMap} {regs : List RegionEntry} {live : AllocMap}
    {es cap len ver declPtr vp cvp nmP : BitVec 64} {slots : List LkEnvSlot}
    {seen : List LkName} {nm : LkName} {ciVal : LkConstInfo} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [.bool, i32]}
    (hdom : ∀ q, (∃ ox, H q = some ox) ↔ q ∈ witAddrsH)
    (hwf : ∀ q oq, H q = some oq →
      q ≠ 0#64 ∧ isTaggedScalar q = false ∧ q.toNat % 16 = 0 ∧
      oq.hdr.rc ≠ 0#32 ∧ oq.hdr.rc.toNat ≤ 1 + 2 * len.toNat ∧ live q = some oq.cap ∧
      oq.pay.Wf oq.hdr oq.cap ∧ LkObjCsSzWf oq ∧ oq.pay.mpzBuf? = none)
    (hCap : (cap = 0#64 ∧ es = 0#64 ∧ len = 0#64 ∧ slots = []) ∨
      (cap = 16#64 ∧ es ≠ 0#64 ∧ slots.length = 16 ∧ len.toNat ≤ 2 ∧ live es = some 512 ∧
       lkEnvCountUsed slots = len.toNat ∧ LkEnvProbeWf slots ∧
       (∀ ent ∈ slots, (ent.state &&& 3#64) ≠ 1#64 → ent.name = 0#64)))
    (hNoT : ∀ ent ∈ slots, (ent.state &&& 3#64) ≠ 2#64)
    (hUsed : ∀ ent ∈ slots, (ent.state &&& 3#64) = 1#64 →
      ∃ nm', LiveNameIn H ent.name nm' ∧ ent.hash = nm'.hash ∧ nm' ∈ seen)
    (hFresh : nm ∉ seen) (hCiTag : ciVal.kind ≤ 7)
    (hDeclC : LkTwoZoneCtor H LkPersistMap.empty declPtr ciVal.kind [vp] [])
    (hValC : ∃ objs sc, LkTwoZoneCtor H LkPersistMap.empty vp 0 (cvp :: objs) sc)
    (hCvC : ∃ objs sc, LkTwoZoneCtor H LkPersistMap.empty cvp 0 (nmP :: objs) sc)
    (hNmL : LiveNameIn H nmP nm) (hCiL : LiveCInfoIn H declPtr ciVal)
    (hNmH : ∃ oN, H nmP = some oN) (hDeclH : ∃ oC, H declPtr = some oC)
    (hinv : LkLiveHeapInv witRt H m)
    (hm : (MultiHeapInv witRt regs live ⋆ lkRtMetaMem witRt witRm0 ⋆ lkHeapObjsMem H witAddrsH ⋆
      lkEnvFullMem (witSlot 0) es cap len 0#64 0#32 0#32 ver 0#64 0#64 ⋆
      (if cap = 0#64 then emp else lkEnvSlots es slots) ⋆ R) m)
    (hErr : ∀ e rg' m' (Ru : Mem 64 → Prop), e ≠ 0#32 → SameRegionsGeom regs rg' →
      (MultiHeapInv witRt rg' live ⋆ R ⋆ Ru) m' → Q (false, e, ()) m')
    (hErr2 : ∀ (e : BitVec 32) (rg' : List RegionEntry) (lv' : AllocMap)
        (_es' _ver' : BitVec 64) (_sl' : List LkEnvSlot) (m' : Mem 64) (Ru : Mem 64 → Prop),
      e ≠ 0#32 → SameRegionsGeom regs rg' →
      (∀ q c, live q = some c → c ≤ 64 → lv' q = some c) →
      (MultiHeapInv witRt rg' lv' ⋆ R ⋆ Ru) m' → Q (false, e, ()) m')
    (hOk : ∀ H' rg' lv' es' ver' slots' m',
      LkHeapLe H H' →
      (∀ q, (∃ ox, H' q = some ox) ↔ q ∈ witAddrsH) →
      (∀ q oq, H' q = some oq →
        q ≠ 0#64 ∧ isTaggedScalar q = false ∧ q.toNat % 16 = 0 ∧
        oq.hdr.rc ≠ 0#32 ∧ oq.hdr.rc.toNat ≤ 1 + 2 * (len + 1#64).toNat ∧ lv' q = some oq.cap ∧
        oq.pay.Wf oq.hdr oq.cap ∧ LkObjCsSzWf oq ∧ oq.pay.mpzBuf? = none) →
      es' ≠ 0#64 → (∀ q c, live q = some c → c ≤ 64 → lv' q = some c ∧ q ≠ es') →
      slots'.length = 16 → (len + 1#64).toNat ≤ 3 → lv' es' = some 512 →
      lkEnvCountUsed slots' = (len + 1#64).toNat → LkEnvProbeWf slots' →
      (∀ ent ∈ slots', (ent.state &&& 3#64) ≠ 1#64 → ent.name = 0#64) →
      (∀ ent ∈ slots', (ent.state &&& 3#64) ≠ 2#64) →
      (∀ ent ∈ slots', (ent.state &&& 3#64) = 1#64 →
        ∃ nm', LiveNameIn H' ent.name nm' ∧ ent.hash = nm'.hash ∧ nm' ∈ nm :: seen) →
      (MultiHeapInv witRt rg' lv' ⋆ lkRtMetaMem witRt witRm0 ⋆ lkHeapObjsMem H' witAddrsH ⋆
       lkEnvFullMem (witSlot 0) es' 16#64 (len + 1#64) 0#64 0#32 0#32 ver' 0#64 0#64 ⋆
       lkEnvSlots es' slots' ⋆ R) m' → Q (true, 0#32, ()) m') :
    sfEnvStoreConst0Spec (witRt, 0#64, witSlot 0, declPtr, 1#32, ()) m Q
      (fun _ _ _ _ => False) := by
  have hEnv0 : witSlot 0 ≠ 0#64 := fun h => by
    have := congrArg BitVec.toNat h
    rw [witSlot_toNat 0 (by decide), show (0#64 : BitVec 64).toNat = 0 from rfl] at this; omega
  have hMpzB : LkHeapMpzBounded H := wit_mpzBounded_of_wf fun q oq hq =>
    ⟨(hwf q oq hq).2.2.2.2.2.2.1, (hwf q oq hq).2.2.2.2.2.2.2.2⟩
  obtain ⟨oN, hoN⟩ := hNmH; obtain ⟨oC, hoC⟩ := hDeclH
  have hNm0 : nmP ≠ 0#64 := (hwf nmP oN hoN).1
  dsimp only [sfEnvStoreConst0Spec, lkEnvStoreConstSpec, lkCps]
  rw [ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32)]
  refine ⟨by decide, hEnv0, ⟨_, by unfold lkEnvFullMem lkEnvStructMem at hm; fperm hm⟩, ?_⟩
  dsimp only [lkEnvInsertCoreSpec]
  rw [ite_eq_right (by rintro (h | h); exact hDeclC.1 h; rw [hDeclC.2.1] at h; cases h)]
  dsimp only [TypeChecker.EngineWpState.lkCps, lkCinfoKindSpec, lkObjTagSpec]
  rw [ite_eq_right (by simp [hDeclC.2.1])]
  obtain ⟨hdrC, _, htC, _, _, hmHC⟩ := liveCtor_sep hinv hDeclC
  refine ⟨hdrC, _, by fperm hmHC, ?_⟩
  have hkLe : ¬ (7 < (hdrC.tag.setWidth 32).toNat) := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := hdrC.tag.isLt; omega), htC]; omega
  rw [ite_eq_right hkLe]
  dsimp only [TypeChecker.EngineWpState.lkCps, lkCinfoCValFieldSpec]
  obtain ⟨R1, hR1⟩ := liveCtor_field_cell64 hinv hDeclC (i := 0) (by simp)
  rcases hValC with ⟨_, _, hVC⟩
  obtain ⟨R2, hR2⟩ := liveCtor_field_cell64 hinv hVC (i := 0) (by simp)
  rcases hCvC with ⟨_, _, hCv⟩
  obtain ⟨R3, hR3⟩ := liveCtor_field_cell64 hinv hCv (i := 0) (by simp)
  refine ⟨vp, cvp, nmP, R1, R2, R3, by simpa using hR1, by simpa using hR2, by simpa using hR3, ?_⟩
  rw [ite_eq_right hNm0]
  have hIncWf : ∀ {Ha : LkHeapMap} {p : BitVec 64} {oa : LkHeapObj} {lva : AllocMap} {bnd : Nat},
      bnd < 2 ^ 30 → Ha p = some oa →
      (∀ q oq, Ha q = some oq →
        q ≠ 0#64 ∧ isTaggedScalar q = false ∧ q.toNat % 16 = 0 ∧
        oq.hdr.rc ≠ 0#32 ∧ oq.hdr.rc.toNat ≤ bnd ∧ lva q = some oq.cap ∧
        oq.pay.Wf oq.hdr oq.cap ∧ LkObjCsSzWf oq ∧ oq.pay.mpzBuf? = none) →
      ∀ q oq, (Ha.insert p { oa with hdr := lkIncRcN oa.hdr 1 }) q = some oq →
        q ≠ 0#64 ∧ isTaggedScalar q = false ∧ q.toNat % 16 = 0 ∧
        oq.hdr.rc ≠ 0#32 ∧ oq.hdr.rc.toNat ≤ bnd + 1 ∧ lva q = some oq.cap ∧
        oq.pay.Wf oq.hdr oq.cap ∧ LkObjCsSzWf oq ∧ oq.pay.mpzBuf? = none := by
    intro Ha p oa lva bnd hbnd hp hwa q oq hq
    by_cases hqp : q = p
    · subst hqp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq; subst hq
      have hw := hwa q oa hp
      have hlt30 : oa.hdr.rc.toNat ≤ bnd := hw.2.2.2.2.1
      have hrc1 : (lkIncRcN oa.hdr 1).rc = BitVec.ofNat 32 (oa.hdr.rc.toNat + 1) ∧
          (lkIncRcN oa.hdr 1).tag = oa.hdr.tag ∧ (lkIncRcN oa.hdr 1).other = oa.hdr.other ∧
          (lkIncRcN oa.hdr 1).csSz = oa.hdr.csSz := by
        unfold lkIncRcN; rw [ite_eq_right (by rintro (h | h); cases h; exact hw.2.2.2.1 h),
          ite_eq_left (by omega), ite_eq_left (by omega)]; exact ⟨rfl, rfl, rfl, rfl⟩
      have hrcN : (lkIncRcN oa.hdr 1).rc.toNat = oa.hdr.rc.toNat + 1 := by
        rw [hrc1.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      refine ⟨hw.1, hw.2.1, hw.2.2.1,
        (fun h => by
          have := congrArg BitVec.toNat h
          rw [hrcN, show (0#32 : BitVec 32).toNat = 0 from rfl] at this; omega),
        (by dsimp only; rw [hrcN]; omega), hw.2.2.2.2.2.1, ?_,
        (fun a b hpy => by rw [hrc1.2.2.2]; exact hw.2.2.2.2.2.2.2.1 a b hpy),
        hw.2.2.2.2.2.2.2.2⟩
      have hwP := hw.2.2.2.2.2.2.1
      cases hpy : oa.pay with
      | ctor os sc =>
        rw [hpy] at hwP
        exact ⟨by rw [hrc1.2.1]; exact hwP.1, by rw [hrc1.2.2.1]; exact hwP.2.1, hwP.2.2⟩
      | closure _ _ _ _ _ => rw [hpy] at hwP; exact ⟨by rw [hrc1.2.1]; exact hwP.1, hwP.2⟩
      | array _ _ => rw [hpy] at hwP; exact ⟨by rw [hrc1.2.1]; exact hwP.1, hwP.2⟩
      | sarray _ _ _ =>
        rw [hpy] at hwP; dsimp only [LkObjPayload.Wf] at hwP ⊢
        rw [hrc1.2.1, hrc1.2.2.1]; exact hwP
      | string _ _ _ _ => rw [hpy] at hwP; exact ⟨by rw [hrc1.2.1]; exact hwP.1, hwP.2⟩
      | mpz _ _ _ _ _ => rw [hpy] at hwP; exact ⟨by rw [hrc1.2.1]; exact hwP.1, hwP.2⟩
      | thunk _ _ => rw [hpy] at hwP; exact ⟨by rw [hrc1.2.1]; exact hwP.1, hwP.2⟩
      | task _ _ => rw [hpy] at hwP; exact ⟨by rw [hrc1.2.1]; exact hwP.1, hwP.2⟩
      | ref _ => rw [hpy] at hwP; exact ⟨by rw [hrc1.2.1]; exact hwP.1, hwP.2⟩
      | external _ _ => rw [hpy] at hwP; exact ⟨by rw [hrc1.2.1]; exact hwP.1, hwP.2⟩
      | promise _ => rw [hpy] at hwP; exact ⟨by rw [hrc1.2.1]; exact hwP.1, hwP.2⟩
    · simp only [LkHeapMap.insert, ite_eq_right hqp] at hq
      have w := hwa q oq hq
      exact ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1, by have := w.2.2.2.2.1; omega,
        w.2.2.2.2.2.1, w.2.2.2.2.2.2.1, w.2.2.2.2.2.2.2.1, w.2.2.2.2.2.2.2.2⟩
  have hPhase2 : ∀ (rg1 : List RegionEntry) (lv1 : AllocMap) (es1 ver1 : BitVec 64)
      (sl1 : List LkEnvSlot) (m1 : Mem 64),
      SameRegionsGeom regs rg1 → es1 ≠ 0#64 → sl1.length = 16 → len.toNat ≤ 2 →
      lv1 es1 = some 512 → lkEnvCountUsed sl1 = len.toNat → LkEnvProbeWf sl1 →
      (∀ q c, live q = some c → c ≤ 64 → lv1 q = some c ∧ q ≠ es1) →
      (∀ q oq, H q = some oq →
        q ≠ 0#64 ∧ isTaggedScalar q = false ∧ q.toNat % 16 = 0 ∧
        oq.hdr.rc ≠ 0#32 ∧ oq.hdr.rc.toNat ≤ 1 + 2 * len.toNat ∧ lv1 q = some oq.cap ∧
        oq.pay.Wf oq.hdr oq.cap ∧ LkObjCsSzWf oq ∧ oq.pay.mpzBuf? = none) →
      (∀ ent ∈ sl1, (ent.state &&& 3#64) ≠ 1#64 → ent.name = 0#64) →
      (∀ ent ∈ sl1, (ent.state &&& 3#64) ≠ 2#64) →
      (∀ ent ∈ sl1, (ent.state &&& 3#64) = 1#64 →
        ∃ nm', LiveNameIn H ent.name nm' ∧ ent.hash = nm'.hash ∧ nm' ∈ seen) →
      (MultiHeapInv witRt rg1 lv1 ⋆ lkRtMetaMem witRt witRm0 ⋆ lkHeapObjsMem H witAddrsH ⋆
       lkEnvFullMem (witSlot 0) es1 16#64 len 0#64 0#32 0#32 ver1 0#64 0#64 ⋆
       lkEnvSlots es1 sl1 ⋆ R) m1 →
      lkEnvInsertPhase2Spec (witSlot 0) declPtr nmP nm.hash es1 16#64 len 0#64 0#32 0#32 ver1
        0#64 0#64 sl1 (MultiHeapInv witRt rg1 lv1 ⋆ lkRtMetaMem witRt witRm0 ⋆
          lkHeapObjsMem H witAddrsH ⋆ R) m1
        (fun (rc, ()) m2 =>
          if rc ≠ 0#32 then Q (false, lkQuotErrOfEnvRc rc, ()) m2
          else if (1#32 : BitVec 32) ≠ 0#32 then
            lkCps sfEnvUpdateCleanSingleGenSpec (witRt, 0#64, witSlot 0, declPtr, ())
              (fun _ m3 => Q (true, 0#32, ()) m3) m2
          else lkCps lkEnvInvalidateCleanSpec (witSlot 0, ())
            (fun () m3 => Q (true, 0#32, ()) m3) m2) := by
    intro rg1 lv1 es1 ver1 sl1 m1 hg1 hes1 hsl1 hlen2 hlvEs1 hcnt1 hpwf1 hLvPres hWf1 hUnu1 hNoT1
      hUsed1 hm1
    refine ⟨by decide, by decide, by decide, hsl1, by fperm hm1, ?_⟩
    cases hfi : lkEnvFindInsertSlot sl1 (16#64 - 1#64) (nm.hash &&& (16#64 - 1#64))
        16#64 16#64 (16#64 : BitVec 64).toNat with
    | none =>
      dsimp only; rw [ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32)]
      exact hErr2 _ rg1 lv1 es1 ver1 sl1 m1
        (lkRtMetaMem witRt witRm0 ⋆ lkHeapObjsMem H witAddrsH ⋆
         lkEnvFullMem (witSlot 0) es1 16#64 len 0#64 0#32 0#32 ver1 0#64 0#64 ⋆
         lkEnvSlots es1 sl1)
        (by decide) hg1 (fun q c hq hc => (hLvPres q c hq hc).1) (by fperm hm1)
    | some p =>
      rcases p with ⟨dst, rt⟩
      have hrtF : rt = false := wit_findInsertSlot_noTomb hNoT1 _ _ dst rt hfi
      subst hrtF; simp only [Bool.false_eq_true, ↓reduceIte]; intro m2 hm2
      have hwN := hWf1 nmP oN hoN
      refine wit_inc_step hoN hwN.2.2.2.1 (by have := hwN.2.2.2.2.1; omega) hdom hwN.2.1 hwN.1
        (by fperm hm2) fun m3 hLe1 hdom1 hm3 => ?_
      let H1 := H.insert nmP { oN with hdr := lkIncRcN oN.hdr 1 }
      have hWfH1 := hIncWf (by omega) hoN hWf1
      obtain ⟨oC1, hoC1, _, _, _, _⟩ := hLe1 declPtr oC trivial hoC
      have hwC1 := hWfH1 declPtr oC1 hoC1
      refine wit_inc_step hoC1 hwC1.2.2.2.1 (by have := hwC1.2.2.2.2.1; omega) hdom1 hwC1.2.1 hwC1.1
        (by fperm hm3) fun m4 hLe2 hdom2 hm4 => ?_
      let H2 := H1.insert declPtr { oC1 with hdr := lkIncRcN oC1.hdr 1 }
      have hLe02 : LkHeapLe H H2 := fun q oq _ hq =>
        let ⟨o1, h1, a, b, c, d⟩ := hLe1 q oq trivial hq
        let ⟨o2, h2, a', b', c', d'⟩ := hLe2 q o1 trivial h1
        ⟨o2, h2, a'.trans a, b'.trans b, c'.trans c, d'.trans d⟩
      have hWfH2 := hIncWf (by omega) hoC1 hWfH1
      refine ⟨MultiHeapInv witRt rg1 lv1 ⋆ lkRtMetaMem witRt witRm0 ⋆
          lkHeapObjsMem H2 witAddrsH ⋆ R,
        by fperm hm4, fun m5 hm5 => ?_⟩
      rw [ite_eq_right (by decide : ¬ (0#32 : BitVec 32) ≠ 0#32),
        ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32)]
      obtain ⟨hdst, _, hsl2, hcnt2, hpwf2, hmem2⟩ := lkEnvFindInsertSlot_set_props
        (by decide) (by decide) hsl1 hpwf1 hfi
      let sl2 := sl1.set dst.toNat ⟨nmP, nm.hash, declPtr, 1#64⟩
      have hUsed2 : ∀ ent ∈ sl2, (ent.state &&& 3#64) = 1#64 →
          ∃ nm', LiveNameIn H2 ent.name nm' ∧ ent.hash = nm'.hash ∧ nm' ∈ nm :: seen := by
        intro ent hmem hu
        rcases (hmem2 ent).mp ⟨hmem, hu⟩ with rfl | ⟨hmOld, huOld⟩
        · exact ⟨nm, liveNameIn_mono_on (S := fun _ => True) hLe02 (fun _ _ _ _ => trivial)
            trivial hNmL, rfl, List.mem_cons_self⟩
        · obtain ⟨nm', hnm', hh', hms⟩ := hUsed1 ent hmOld huOld
          exact ⟨nm', liveNameIn_mono_on (S := fun _ => True) hLe02 (fun _ _ _ _ => trivial)
            trivial hnm', hh', List.mem_cons_of_mem _ hms⟩
      have hNoT2 : ∀ ent ∈ sl2, (ent.state &&& 3#64) ≠ 2#64 := by
        intro ent hmem; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
        by_cases hid : i = dst.toNat
        · subst hid; simp only [sl2, List.getElem_set_self]; decide
        · have hi1 : i < sl1.length := by rw [← hsl2]; exact hi
          simp only [sl2, List.getElem_set_ne (Ne.symm hid)]; exact hNoT1 _ (List.getElem_mem hi1)
      have hUnu2 : ∀ ent ∈ sl2, (ent.state &&& 3#64) ≠ 1#64 → ent.name = 0#64 := by
        intro ent hmem hnu; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
        by_cases hid : i = dst.toNat
        · subst hid; simp only [sl2, List.getElem_set_self] at hnu; exact absurd rfl hnu
        · have hi1 : i < sl1.length := by rw [← hsl2]; exact hi
          simp only [sl2, List.getElem_set_ne (Ne.symm hid)] at hnu ⊢
          exact hUnu1 _ (List.getElem_mem hi1) hnu
      have hinv5 : LkLiveHeapInv witRt H2 m5 := by
        refine ⟨lkEnvFullMem (witSlot 0) es1 16#64 (len + 1#64) 0#64 0#32 0#32 (ver1 + 1#64)
          0#64 0#64 ⋆ lkEnvSlots es1 sl2 ⋆ R, ?_⟩
        have t : ((MultiHeapInv witRt rg1 lv1 ⋆ lkRtMetaMem witRt witRm0 ⋆
            lkHeapObjsMem H2 witAddrsH) ⋆
            (lkEnvFullMem (witSlot 0) es1 16#64 (len + 1#64) 0#64 0#32 0#32 (ver1 + 1#64)
              0#64 0#64 ⋆ lkEnvSlots es1 sl2 ⋆ R)) m5 := by fperm hm5
        exact sep_mono (P' := LkLiveHeapInvCore witRt H2)
          (fun _ hc => ⟨rg1, lv1, witRm0, witAddrsH, witAddrsH_nodup, hdom2,
            fun q oq hq => let w := hWfH2 q oq hq
              ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1, w.2.2.2.2.2.1, w.2.2.2.2.2.2.1, w.2.2.2.2.2.2.2.1,
               fun _ _ hmp => by rw [w.2.2.2.2.2.2.2.2] at hmp; cases hmp⟩, hc⟩) t
      obtain ⟨mR5, hm5T, hmR5⟩ := sep_tighten_r (by fperm hm5 :
        ((MultiHeapInv witRt rg1 lv1 ⋆
          (lkEnvFullMem (witSlot 0) es1 16#64 (len + 1#64) 0#64 0#32 0#32 (ver1 + 1#64) 0#64 0#64 ⋆
           lkEnvSlots es1 sl2)) ⋆
          (lkRtMetaMem witRt witRm0 ⋆ lkHeapObjsMem H2 witAddrsH ⋆ R)) m5)
      dsimp only [lkCps, sfEnvUpdateCleanSingleGenSpec]
      refine ⟨by decide, hEnv0, H2, ciVal, es1, 16#64, len + 1#64, 0#64, ver1 + 1#64, 0#64,
        0#32, 0#32, sl2, rg1, lv1, mR5, hinv5,
        liveCInfoIn_mono_on (S := fun _ => True) hLe02 (fun _ _ _ _ => trivial) trivial hCiL,
        hsl2.trans hsl1, fun _ => ⟨hes1, by decide, by decide⟩,
        fun ent hmE huE => let ⟨nm', hnm', _, _⟩ := hUsed2 ent hmE huE; ⟨nm', hnm'⟩,
        by rw [ite_eq_right (by decide : (16#64 : BitVec 64) ≠ 0#64)]; fperm hm5T,
        fun _ rg6 sl3 m6 hg6 hΔ hm6 => ?_⟩
      obtain ⟨hsl3, hcnt3, hpwf3, hElem3⟩ := lkEnvCleanBitDelta_preserves_slots_wf hpwf2 hΔ
      have hm6Full : (MultiHeapInv witRt rg6 lv1 ⋆ lkRtMetaMem witRt witRm0 ⋆
          lkHeapObjsMem H2 witAddrsH ⋆
          lkEnvFullMem (witSlot 0) es1 16#64 (len + 1#64) 0#64 0#32 0#32 (ver1 + 1#64) 0#64 0#64 ⋆
          lkEnvSlots es1 sl3 ⋆ R) m6 := by
        have h1 := sep_mono_r (fun _ h => h ▸ hmR5) hm6
        rw [ite_eq_right (by decide : (16#64 : BitVec 64) ≠ 0#64)] at h1; fperm h1
      have hlen1 : (len + 1#64).toNat = len.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      have hNoT3 : ∀ ent ∈ sl3, (ent.state &&& 3#64) ≠ 2#64 := by
        intro ent hmem; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
        have hi2 : i < sl2.length := hsl3 ▸ hi
        rw [(hElem3 i hi2).2.2.2]; exact hNoT2 _ (List.getElem_mem hi2)
      have hUnu3 : ∀ ent ∈ sl3, (ent.state &&& 3#64) ≠ 1#64 → ent.name = 0#64 := by
        intro ent hmem hnu; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
        have hi2 : i < sl2.length := hsl3 ▸ hi; have he := hElem3 i hi2
        rw [he.1]; rw [he.2.2.2] at hnu; exact hUnu2 _ (List.getElem_mem hi2) hnu
      have hUsed3 : ∀ ent ∈ sl3, (ent.state &&& 3#64) = 1#64 →
          ∃ nm', LiveNameIn H2 ent.name nm' ∧ ent.hash = nm'.hash ∧ nm' ∈ nm :: seen := by
        intro ent hmem hu; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
        have hi2 : i < sl2.length := hsl3 ▸ hi; have he := hElem3 i hi2
        rw [he.1, he.2.1]; rw [he.2.2.2] at hu; exact hUsed2 _ (List.getElem_mem hi2) hu
      exact hOk H2 rg6 lv1 es1 (ver1 + 1#64) sl3 m6 hLe02 hdom2
        (fun q oq hq => let w := hWfH2 q oq hq
          ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1, by have := w.2.2.2.2.1; omega,
           w.2.2.2.2.2.1, w.2.2.2.2.2.2.1, w.2.2.2.2.2.2.2.1, w.2.2.2.2.2.2.2.2⟩)
        hes1 hLvPres (hsl3.trans (hsl2.trans hsl1)) (by omega) hlvEs1
        (by rw [hcnt3, hcnt2, hcnt1, hlen1]) hpwf3 hUnu3 hNoT3 hUsed3 hm6Full
  refine ⟨nm, es, cap, len, 0#64, 0#32, 0#32, ver, 0#64, 0#64, slots,
    MultiHeapInv witRt regs live ⋆ lkRtMetaMem witRt witRm0 ⋆ lkHeapObjsMem H witAddrsH ⋆ R,
    liveNameIn_to_upNameAt hinv hMpzB hNmL, ?_, ?_⟩
  · rcases hCap with ⟨rfl, rfl, _, _⟩ | ⟨rfl, hes0, _, _, _, _, _, _⟩
    · simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte] at hm ⊢; fperm hm
    · rw [ite_eq_left ⟨by decide, hes0⟩]; rw [ite_eq_right (by decide)] at hm; fperm hm
  rcases hCap with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, hes0, hsl16, hlen2, hlvEs, hcnt, hpwf, hUnu⟩
  · rw [ite_eq_right (fun h => h.1 rfl)]
    dsimp only [lkEnvInsertAfterLocalSpec, lkEnvInsertAfterUpSpec]
    rw [ite_eq_right (fun h => h.2 rfl), ite_eq_left rfl]
    refine ⟨0#64, 0#64, 0#64, 0#64, 0#32, 0#32, ver, 0#64, 0#64,
      lkRtMetaMem witRt witRm0 ⋆ lkHeapObjsMem H witAddrsH ⋆ R, ?_⟩
    rw [ite_eq_right (by decide)]
    refine ⟨regs, live, [], 0, Or.inl rfl, by simp only [↓reduceIte] at hm ⊢; fperm hm,
      fun m1 _ hm1 => ?_, fun ne rg1 nAlloc m1 hg1 hne0 _ _ hAllocEq _ hneNone hm1 => ?_⟩
    · dsimp only; rw [ite_eq_left rfl]
      rw [ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32)]
      exact hErr _ regs m1
        (lkEnvFullMem (witSlot 0) 0#64 0#64 0#64 0#64 0#32 0#32 ver 0#64 0#64 ⋆
         lkRtMetaMem witRt witRm0 ⋆ lkHeapObjsMem H witAddrsH)
        (by decide) ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩
        (by simp only [↓reduceIte] at hm1; fperm hm1)
    · dsimp only; rw [ite_eq_right (by decide : (1#64 : BitVec 64) ≠ 0#64)]
      have hA512 : nAlloc = 512 := hAllocEq.trans (by decide); subst hA512
      simp only [↓reduceIte, show (16#64 : BitVec 64).toNat = 16 from rfl,
        show 512 - 16 * 32 = 0 from rfl, wit_region_zero_eq_emp, sep_emp] at hm1
      let lv1 := AllocMap.insert live ne 512
      have hLvP : ∀ q c, live q = some c → c ≤ 64 → lv1 q = some c ∧ q ≠ ne := fun q c hq _ => by
        have hneQ : q ≠ ne := fun h => by subst h; rw [hneNone] at hq; cases hq
        exact ⟨by dsimp only [lv1]; rw [AllocMap.insert_ne _ hneQ]; exact hq, hneQ⟩
      have hWf1 : ∀ q oq, H q = some oq →
          q ≠ 0#64 ∧ isTaggedScalar q = false ∧ q.toNat % 16 = 0 ∧
          oq.hdr.rc ≠ 0#32 ∧ oq.hdr.rc.toNat ≤ 1 + 2 * (0#64 : BitVec 64).toNat ∧
          lv1 q = some oq.cap ∧
          oq.pay.Wf oq.hdr oq.cap ∧ LkObjCsSzWf oq ∧ oq.pay.mpzBuf? = none := by
        intro q oq hq; have w := hwf q oq hq
        have hneQ : q ≠ ne := fun h => by subst h; rw [hneNone] at w; cases w.2.2.2.2.2.1
        exact ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1, w.2.2.2.2.1,
          by dsimp only [lv1]; rw [AllocMap.insert_ne _ hneQ]; exact w.2.2.2.2.2.1,
          w.2.2.2.2.2.2.1, w.2.2.2.2.2.2.2.1, w.2.2.2.2.2.2.2.2⟩
      have hCnt0 :
          lkEnvCountUsed (List.replicate 16 LkEnvSlot.empty) = (0#64 : BitVec 64).toNat := by
        decide
      refine ⟨ne, 16#64, 0#64, 0#64, 0#32, 0#32, ver + 1#64, 0#64, 0#64,
        List.replicate 16 LkEnvSlot.empty,
        MultiHeapInv witRt rg1 lv1 ⋆ lkRtMetaMem witRt witRm0 ⋆ lkHeapObjsMem H witAddrsH ⋆ R, ?_⟩
      dsimp only [lkEnvInsertSlotWrap]; rw [ite_eq_left rfl]
      exact hPhase2 rg1 lv1 ne (ver + 1#64) (List.replicate 16 LkEnvSlot.empty) m1 hg1 hne0
        (List.length_replicate ..) (by decide) (AllocMap.insert_self live ne 512) hCnt0
        (lkEnvProbeWf_replicate_empty 16) hLvP hWf1
        (fun ent hmE _ => by rw [List.mem_replicate] at hmE; rw [hmE.2]; rfl)
        (fun ent hmE => by rw [List.mem_replicate] at hmE; rw [hmE.2]; decide)
        (fun ent hmE hu => by rw [List.mem_replicate] at hmE; rw [hmE.2] at hu; cases hu)
        (by fperm hm1)
  · rw [ite_eq_left ⟨by decide, hes0⟩]
    obtain ⟨kns, hMeta, hSeenK⟩ := wit_slots_meta_of_env hinv hMpzB hUsed
    refine ⟨kns, by decide, by decide, hsl16, hMeta, ?_⟩
    rw [wit_findSlot_none hSeenK hFresh]
    dsimp only [lkEnvInsertAfterLocalSpec, lkEnvInsertAfterUpSpec]
    have hNoGrow : ((16#64 : BitVec 64) * 3#64).ult ((len + 0#64 + 1#64) * 4#64) = false := by
      rw [BitVec.ult]; simp only [decide_eq_false_iff_not]
      rw [BitVec.add_zero, show ((16#64 : BitVec 64) * 3#64).toNat = 48 by decide]
      rw [BitVec.toNat_mul, BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
        show (4#64 : BitVec 64).toNat = 4 from rfl,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [ite_eq_right (fun h => h.2 rfl), ite_eq_right (by decide),
      ite_eq_right (by rw [hNoGrow]; decide)]
    dsimp only [lkEnvInsertSlotWrap]; rw [ite_eq_left rfl]
    have hLvP : ∀ q c, live q = some c → c ≤ 64 → live q = some c ∧ q ≠ es := fun q c hq hc =>
      ⟨hq, fun h => by subst h; rw [hlvEs] at hq; injection hq with hEq; omega⟩
    rw [ite_eq_right (by decide : (16#64 : BitVec 64) ≠ 0#64)] at hm
    exact hPhase2 regs live es ver slots m ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩ hes0 hsl16 hlen2
      hlvEs hcnt hpwf hLvP hwf hUnu hNoT hUsed (by fperm hm)

private def witFrExt (ctxRaw opsRaw : BitVec 64) : Mem 64 → Prop :=
  cell64 (witSt + 16#64) (witSlot 0) ⋆
  array64 witDeclsPtr [witSlot 1, witSlot 2, witSlot 3] ⋆
  lkSfCtxMem ctxRaw witSt 0#64 0#64 0#64 0#32 0#32 ⋆ region (ctxRaw + 40#64) 8 ⋆
  lkAddDeclTcOpsMem opsRaw witChkFn witEsFn witIpFn witDeFn witAiFn ctxRaw 0#32 0#32 ⋆
  region (opsRaw + 56#64) 8

private theorem wit_free_ctx_ops_err {ctxRaw opsRaw : BitVec 64} {e : BitVec 32}
    {rgF : List RegionEntry} {lvF : AllocMap} {m4 : Mem 64} {Ru : Mem 64 → Prop}
    {Q : Post [i32]} (hcx0 : ctxRaw ≠ 0#64) (hop0 : opsRaw ≠ 0#64) (hneOC : ctxRaw ≠ opsRaw)
    (he : e ≠ 0#32) (hO : lvF opsRaw = some 64) (hC : lvF ctxRaw = some 48)
    (hm4 : (MultiHeapInv witRt rgF lvF ⋆ witFrExt ctxRaw opsRaw ⋆ Ru) m4)
    (hErr : ∀ e m', e ≠ 0#32 → Q (e, ()) m') :
    lkCps c0MheapFreeSpec (witRt, opsRaw, ()) (fun () m5 =>
      lkCps c0MheapFreeSpec (witRt, ctxRaw, ()) (fun () m6 => Q (e, ()) m6) m5) m4 := by
  have hOpR : (region opsRaw 64 ⋆ (MultiHeapInv witRt rgF lvF ⋆
      lkSfCtxMem ctxRaw witSt 0#64 0#64 0#64 0#32 0#32 ⋆ region (ctxRaw + 40#64) 8 ⋆
      cell64 (witSt + 16#64) (witSlot 0) ⋆
      array64 witDeclsPtr [witSlot 1, witSlot 2, witSlot 3] ⋆ Ru)) m4 := by
    have h1 := sep_mono (P' := region opsRaw 56) (fun _ hx => lkAddDeclTcOpsMem_to_region hx)
      (by unfold witFrExt at hm4; fperm hm4)
    exact sf_region_merge (a := opsRaw) (n₁ := 56) (n₂ := 8) (by decide) (by fperm h1)
  refine ⟨rgF, lvF,
      lkSfCtxMem ctxRaw witSt 0#64 0#64 0#64 0#32 0#32 ⋆ region (ctxRaw + 40#64) 8 ⋆
      cell64 (witSt + 16#64) (witSlot 0) ⋆
      array64 witDeclsPtr [witSlot 1, witSlot 2, witSlot 3] ⋆ Ru, ?_⟩
  rw [ite_eq_right hop0]; refine ⟨64, hO, by fperm hOpR, fun rg5 m5 _ hm5 => ?_⟩
  have hCxR : (region ctxRaw 48 ⋆ (MultiHeapInv witRt rg5 (lvF.erase opsRaw) ⋆
      cell64 (witSt + 16#64) (witSlot 0) ⋆
      array64 witDeclsPtr [witSlot 1, witSlot 2, witSlot 3] ⋆ Ru)) m5 := by
    have h1 := sep_mono (P' := region ctxRaw 40) (fun _ hx => lkSfCtxMem_to_region hx)
      (by fperm hm5)
    exact sf_region_merge (a := ctxRaw) (n₁ := 40) (n₂ := 8) (by decide) (by fperm h1)
  refine ⟨rg5, lvF.erase opsRaw,
    cell64 (witSt + 16#64) (witSlot 0) ⋆
    array64 witDeclsPtr [witSlot 1, witSlot 2, witSlot 3] ⋆ Ru, ?_⟩; rw [ite_eq_right hcx0]
  exact ⟨48, by rw [AllocMap.erase_ne _ hneOC]; exact hC, by fperm hCxR,
    fun _ m6 _ _ => hErr e m6 he⟩

private theorem wit_free_ctx_ops_ok {H H' : LkHeapMap} {rgF : List RegionEntry}
    {live2 lvF : AllocMap} {ctxRaw opsRaw len es' ver' : BitVec 64}
    {slots' : List LkEnvSlot} {seen : List LkName} {nm : LkName} {m4 : Mem 64} {Q : Post [i32]}
    (hcx0 : ctxRaw ≠ 0#64) (hop0 : opsRaw ≠ 0#64) (hneOC : ctxRaw ≠ opsRaw)
    (hLvO2 : live2 opsRaw = some 64) (hLvC2 : live2 ctxRaw = some 48)
    (hH0Le : LkHeapLe witH0 H) (hNeAddrs : ∀ q ∈ witAddrsH, q ≠ opsRaw ∧ q ≠ ctxRaw)
    (hLe' : LkHeapLe H H') (hdom' : ∀ q, (∃ ox, H' q = some ox) ↔ q ∈ witAddrsH)
    (hwf' : ∀ q oq, H' q = some oq →
      q ≠ 0#64 ∧ isTaggedScalar q = false ∧ q.toNat % 16 = 0 ∧
      oq.hdr.rc ≠ 0#32 ∧ oq.hdr.rc.toNat ≤ 1 + 2 * (len + 1#64).toNat ∧ lvF q = some oq.cap ∧
      oq.pay.Wf oq.hdr oq.cap ∧ LkObjCsSzWf oq ∧ oq.pay.mpzBuf? = none)
    (hes' : es' ≠ 0#64) (hLvP : ∀ q c, live2 q = some c → c ≤ 64 → lvF q = some c ∧ q ≠ es')
    (hsl' : slots'.length = 16) (hlen3 : (len + 1#64).toNat ≤ 3) (hlvEs' : lvF es' = some 512)
    (hcnt' : lkEnvCountUsed slots' = (len + 1#64).toNat) (hpwf' : LkEnvProbeWf slots')
    (hUnu' : ∀ ent ∈ slots', (ent.state &&& 3#64) ≠ 1#64 → ent.name = 0#64)
    (hNoT' : ∀ ent ∈ slots', (ent.state &&& 3#64) ≠ 2#64)
    (hUsed' : ∀ ent ∈ slots', (ent.state &&& 3#64) = 1#64 →
      ∃ nm', LiveNameIn H' ent.name nm' ∧ ent.hash = nm'.hash ∧ nm' ∈ nm :: seen)
    (hm4 : (MultiHeapInv witRt rgF lvF ⋆ lkRtMetaMem witRt witRm0 ⋆ lkHeapObjsMem H' witAddrsH ⋆
      lkEnvFullMem (witSlot 0) es' 16#64 (len + 1#64) 0#64 0#32 0#32 ver' 0#64 0#64 ⋆
      lkEnvSlots es' slots' ⋆ witFrExt ctxRaw opsRaw) m4)
    (hOk : ∀ H' regs' live' es' ver' slots' m', LkHeapLe H H' →
      WitEnvState H' regs' live' es' 16#64 (len + 1#64) ver' slots' (nm :: seen) m' →
      Q (0#32, ()) m') :
    lkCps c0MheapFreeSpec (witRt, opsRaw, ()) (fun () m5 =>
      lkCps c0MheapFreeSpec (witRt, ctxRaw, ()) (fun () m6 => Q (0#32, ()) m6) m5) m4 := by
  have hO := (hLvP opsRaw 64 hLvO2 (by decide)).1
  have hC := (hLvP ctxRaw 48 hLvC2 (by decide)).1
  have hOpR : (region opsRaw 64 ⋆ (MultiHeapInv witRt rgF lvF ⋆ lkRtMetaMem witRt witRm0 ⋆
      lkHeapObjsMem H' witAddrsH ⋆
      lkEnvFullMem (witSlot 0) es' 16#64 (len + 1#64) 0#64 0#32 0#32 ver' 0#64 0#64 ⋆
      lkEnvSlots es' slots' ⋆ cell64 (witSt + 16#64) (witSlot 0) ⋆
      array64 witDeclsPtr [witSlot 1, witSlot 2, witSlot 3] ⋆
      lkSfCtxMem ctxRaw witSt 0#64 0#64 0#64 0#32 0#32 ⋆ region (ctxRaw + 40#64) 8)) m4 := by
    have h1 := sep_mono (P' := region opsRaw 56) (fun _ hx => lkAddDeclTcOpsMem_to_region hx)
      (by unfold witFrExt at hm4; fperm hm4)
    exact sf_region_merge (a := opsRaw) (n₁ := 56) (n₂ := 8) (by decide) (by fperm h1)
  refine ⟨rgF, lvF,
      lkRtMetaMem witRt witRm0 ⋆ lkHeapObjsMem H' witAddrsH ⋆
      lkEnvFullMem (witSlot 0) es' 16#64 (len + 1#64) 0#64 0#32 0#32 ver' 0#64 0#64 ⋆
      lkEnvSlots es' slots' ⋆ cell64 (witSt + 16#64) (witSlot 0) ⋆
      array64 witDeclsPtr [witSlot 1, witSlot 2, witSlot 3] ⋆
      lkSfCtxMem ctxRaw witSt 0#64 0#64 0#64 0#32 0#32 ⋆ region (ctxRaw + 40#64) 8, ?_⟩
  rw [ite_eq_right hop0]; refine ⟨64, hO, by fperm hOpR, fun rg5 m5 _ hm5 => ?_⟩
  have hCxR : (region ctxRaw 48 ⋆ (MultiHeapInv witRt rg5 (lvF.erase opsRaw) ⋆
      lkRtMetaMem witRt witRm0 ⋆ lkHeapObjsMem H' witAddrsH ⋆
      lkEnvFullMem (witSlot 0) es' 16#64 (len + 1#64) 0#64 0#32 0#32 ver' 0#64 0#64 ⋆
      lkEnvSlots es' slots' ⋆ cell64 (witSt + 16#64) (witSlot 0) ⋆
      array64 witDeclsPtr [witSlot 1, witSlot 2, witSlot 3])) m5 := by
    have h1 := sep_mono (P' := region ctxRaw 40) (fun _ hx => lkSfCtxMem_to_region hx)
      (by fperm hm5)
    exact sf_region_merge (a := ctxRaw) (n₁ := 40) (n₂ := 8) (by decide) (by fperm h1)
  refine ⟨rg5, lvF.erase opsRaw,
    lkRtMetaMem witRt witRm0 ⋆ lkHeapObjsMem H' witAddrsH ⋆
    lkEnvFullMem (witSlot 0) es' 16#64 (len + 1#64) 0#64 0#32 0#32 ver' 0#64 0#64 ⋆
    lkEnvSlots es' slots' ⋆ cell64 (witSt + 16#64) (witSlot 0) ⋆
    array64 witDeclsPtr [witSlot 1, witSlot 2, witSlot 3], ?_⟩; rw [ite_eq_right hcx0]
  refine ⟨48, by rw [AllocMap.erase_ne _ hneOC]; exact hC, by fperm hCxR, fun rg6 m6 _ hm6 => ?_⟩
  let lv6 := (lvF.erase opsRaw).erase ctxRaw
  exact hOk H' rg6 lv6 es' ver' slots' m6 hLe'
    ⟨fun q o _ hq => let ⟨o1, h1, a, b, c, d⟩ := hH0Le q o trivial hq
        let ⟨o2, h2, a', b', c', d'⟩ := hLe' q o1 trivial h1
        ⟨o2, h2, a'.trans a, b'.trans b, c'.trans c, d'.trans d⟩,
     hdom', fun q oq hq => let w := hwf' q oq hq; let hne := hNeAddrs q ((hdom' q).mp ⟨oq, hq⟩)
       ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1, w.2.2.2.2.1,
        by dsimp only [lv6]; rw [AllocMap.erase_ne _ hne.2, AllocMap.erase_ne _ hne.1]
           exact w.2.2.2.2.2.1,
        w.2.2.2.2.2.2.1, w.2.2.2.2.2.2.2.1, w.2.2.2.2.2.2.2.2⟩,
     Or.inr ⟨rfl, hes', hsl', hlen3,
       by dsimp only [lv6]
          rw [AllocMap.erase_ne _ (hLvP ctxRaw 48 hLvC2 (by decide)).2.symm,
              AllocMap.erase_ne _ (hLvP opsRaw 64 hLvO2 (by decide)).2.symm]; exact hlvEs',
       hcnt', hpwf', hUnu'⟩,
     hNoT', hUsed', by rw [ite_eq_right (by decide : (16#64 : BitVec 64) ≠ 0#64)]; fperm hm6⟩

private theorem wit_step_nonind {H : LkHeapMap} {regs : List RegionEntry} {live : AllocMap}
    {es cap len ver : BitVec 64} {slots : List LkEnvSlot} {seen : List LkName} {m0 : Mem 64}
    (hSt : WitEnvState H regs live es cap len ver slots seen m0)
    (hlen2 : len.toNat ≤ 2) (kind : Fin 3)
    (hFresh : (match kind.val with | 0 => witNmA | 1 => witNmD | _ => witNmT) ∉ seen)
    (Q : Post [i32])
    (hErr : ∀ e m', e ≠ 0#32 → Q (e, ()) m')
    (hOk : ∀ H' regs' live' es' ver' slots' m',
      let nm := match kind.val with | 0 => witNmA | 1 => witNmD | _ => witNmT
      LkHeapLe H H' →
      WitEnvState H' regs' live' es' 16#64 (len + 1#64) ver' slots' (nm :: seen) m' →
      Q (0#32, ()) m') :
    let declPtr := match kind.val with | 0 => witSlot 1 | 1 => witSlot 2 | _ => witSlot 3
    sfCheckDeclHooksInSpec witRo witPsi (witRt, 0#64, witSt, declPtr, 1#32, 0#64, ()) m0 Q
      (fun _ _ _ _ => False) := by
  intro declPtr
  have hReal := witH0_realizes_all hSt.1
  have hEnv0 : witSlot 0 ≠ 0#64 := fun h => by
    have := congrArg BitVec.toNat h
    rw [witSlot_toNat 0 (by decide), show (0#64 : BitVec 64).toNat = 0 from rfl] at this; omega
  have hSlotMem : ∀ k, 1 ≤ k → k ≤ 29 → witSlot k ∈ witAddrsH := fun k h1 h29 => by
    unfold witAddrsH; rw [List.mem_map]
    exact ⟨k - 1, List.mem_range.mpr (by omega), by congr 1; omega⟩
  have hKindCases : kind.val = 0 ∨ kind.val = 1 ∨ kind.val = 2 := by have := kind.isLt; omega
  have hDecl0 : declPtr ≠ 0#64 := by
    rcases hKindCases with hk | hk | hk <;> (
      dsimp only [declPtr]; rw [hk]
      exact (hSt.2.2.1 _ _ ((hSt.2.1 _).mpr (hSlotMem _ (by decide) (by decide))).choose_spec).1)
  have hDeclNe9 : declPtr ≠ 9#64 := by
    rcases hKindCases with hk | hk | hk <;> (
      dsimp only [declPtr]; rw [hk]; intro h; have := congrArg BitVec.toNat h
      rw [show (9#64 : BitVec 64).toNat = 9 from rfl] at this
      first | (change (witSlot 1).toNat = 9 at this; rw [witSlot_toNat 1 (by decide)] at this)
            | (change (witSlot 2).toNat = 9 at this; rw [witSlot_toNat 2 (by decide)] at this)
            | (change (witSlot 3).toNat = 9 at this; rw [witSlot_toNat 3 (by decide)] at this)
      omega)
  dsimp only [sfCheckDeclHooksInSpec, lkSfCheckDeclHooksSpec, lkCps]
  rw [ite_eq_right (by rintro (h | h) <;> cases h)]
  refine ⟨witSlot 0, 0#64,
    MultiHeapInv witRt regs live ⋆ lkRtMetaMem witRt witRm0 ⋆ lkHeapObjsMem H witAddrsH ⋆
    lkEnvStructMem (witSlot 0) es cap len 0#64 0#32 0#32 ⋆
    cell64 (witSlot 0 + 40#64) ver ⋆ cell64 (witSlot 0 + 56#64) 0#64 ⋆
    (if cap = 0#64 then emp else lkEnvSlots es slots) ⋆
    array64 witDeclsPtr [witSlot 1, witSlot 2, witSlot 3], ?_, ?_⟩
  · rw [ite_eq_right hEnv0]; have hm := hSt.2.2.2.2.2.2
    unfold lkEnvFullMem at hm; fperm hm
  rw [ite_eq_right (by rintro (h | h | h); exact hEnv0 h; exact hDecl0 h; exact h rfl)]
  refine ⟨regs, live, _, by fperm hSt.2.2.2.2.2.2, fun ctxRaw m1 hbr1 => ?_⟩
  rcases hbr1 with ⟨rfl, _, _⟩ | ⟨rg1, cap1, _, hcx0, _, _, hcap1Eq, _, _, _, hcxNone, hm1⟩
  · rw [ite_eq_left rfl]; exact hErr 15#32 m1 (by decide)
  rw [ite_eq_right hcx0]; have hcap1 : cap1 = 48 := hcap1Eq.trans (by decide); subst hcap1
  refine ⟨rg1, live.insert ctxRaw 48, _, by fperm hm1, fun opsRaw m2 hbr2 => ?_⟩
  rcases hbr2 with ⟨rfl, _, hm2Oom⟩ | ⟨rg2, cap2, _, hop0, _, _, hcap2Eq, _, _, _, hopNone, hm2⟩
  · rw [ite_eq_left rfl]
    refine ⟨rg1, live.insert ctxRaw 48,
      lkRtMetaMem witRt witRm0 ⋆ lkHeapObjsMem H witAddrsH ⋆
      lkEnvFullMem (witSlot 0) es cap len 0#64 0#32 0#32 ver 0#64 0#64 ⋆
      (if cap = 0#64 then emp else lkEnvSlots es slots) ⋆
      cell64 (witSt + 16#64) (witSlot 0) ⋆
      array64 witDeclsPtr [witSlot 1, witSlot 2, witSlot 3], ?_⟩
    rw [ite_eq_right hcx0]
    exact ⟨48, AllocMap.insert_self live ctxRaw 48, by fperm hm2Oom,
      fun _ m3 _ _ => hErr 15#32 m3 (by decide)⟩
  rw [ite_eq_right hop0]; have hcap2 : cap2 = 64 := hcap2Eq.trans (by decide); subst hcap2
  have hSp1 := sf_region_split (a := ctxRaw) (n₁ := 40) (n₂ := 8) (by decide) (by fperm hm2)
  have hSp2 := sf_region_split (a := opsRaw) (n₁ := 56) (n₂ := 8) (by decide) (by fperm hSp1)
  obtain ⟨c0, c1, c2, c3, c4, c5, hm2a⟩ := wit_region40_to_ctx (by fperm hSp2)
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, hm2b⟩ := wit_region56_to_ops (by fperm hm2a)
  refine ⟨witChkFn, witEsFn, witIpFn, witDeFn, witAiFn, c0, c1, c2, c3, c4, c5,
    o0, o1, o2, o3, o4, o5, o6, o7, _, rfl, rfl, rfl, rfl, rfl, by fperm hm2b, fun m3 hm3 => ?_⟩
  let live2 := (live.insert ctxRaw 48).insert opsRaw 64
  have hneOC : ctxRaw ≠ opsRaw := fun h => by
    subst h; rw [AllocMap.insert_self] at hopNone; cases hopNone
  have hLvO2 : live2 opsRaw = some 64 := AllocMap.insert_self _ _ _
  have hLvC2 : live2 ctxRaw = some 48 := by
    dsimp only [live2]; rw [AllocMap.insert_ne _ hneOC, AllocMap.insert_self]
  have hNeAddrs : ∀ q ∈ witAddrsH, q ≠ opsRaw ∧ q ≠ ctxRaw := fun q hq => by
    obtain ⟨oq, hoq⟩ := (hSt.2.1 q).mpr hq
    have hlv := (hSt.2.2.1 q oq hoq).2.2.2.2.2.1
    have hneC : q ≠ ctxRaw := fun h => by subst h; rw [hcxNone] at hlv; cases hlv
    have hneO : q ≠ opsRaw := fun h => by
      subst h; rw [AllocMap.insert_ne _ hneC] at hopNone; rw [hopNone] at hlv; cases hlv
    exact ⟨hneO, hneC⟩
  have hWfL2 : ∀ q oq, H q = some oq →
      q ≠ 0#64 ∧ isTaggedScalar q = false ∧ q.toNat % 16 = 0 ∧
      oq.hdr.rc ≠ 0#32 ∧ oq.hdr.rc.toNat ≤ 1 + 2 * len.toNat ∧ live2 q = some oq.cap ∧
      oq.pay.Wf oq.hdr oq.cap ∧ LkObjCsSzWf oq ∧ oq.pay.mpzBuf? = none := fun q oq hq => by
    have w := hSt.2.2.1 q oq hq; have hne := hNeAddrs q ((hSt.2.1 q).mp ⟨oq, hq⟩)
    exact ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1, w.2.2.2.2.1,
      by dsimp only [live2]; rw [AllocMap.insert_ne _ hne.1, AllocMap.insert_ne _ hne.2]
         exact w.2.2.2.2.2.1,
      w.2.2.2.2.2.2.1, w.2.2.2.2.2.2.2.1, w.2.2.2.2.2.2.2.2⟩
  have hCap2 : (cap = 0#64 ∧ es = 0#64 ∧ len = 0#64 ∧ slots = []) ∨
      (cap = 16#64 ∧ es ≠ 0#64 ∧ slots.length = 16 ∧ len.toNat ≤ 2 ∧ live2 es = some 512 ∧
       lkEnvCountUsed slots = len.toNat ∧ LkEnvProbeWf slots ∧
       (∀ ent ∈ slots, (ent.state &&& 3#64) ≠ 1#64 → ent.name = 0#64)) := by
    rcases hSt.2.2.2.1 with ⟨h1, h2, h3, h4, _⟩ | ⟨h1, h2, h3, _, h5, h6, h7, h8⟩
    · exact Or.inl ⟨h1, h2, h3, h4⟩
    · have hneC : es ≠ ctxRaw := fun h => by subst h; rw [hcxNone] at h5; cases h5
      have hneO : es ≠ opsRaw := fun h => by
        subst h; rw [AllocMap.insert_ne _ hneC] at hopNone; rw [hopNone] at h5; cases h5
      exact Or.inr ⟨h1, h2, h3, hlen2,
        by dsimp only [live2]; rw [AllocMap.insert_ne _ hneO, AllocMap.insert_ne _ hneC]; exact h5,
        h6, h7, h8⟩
  refine ⟨fun _ => ⟨lkSfCtxMem ctxRaw witSt 0#64 0#64 0#64 0#32 0#32 ⋆
      lkAddDeclTcOpsMem opsRaw witChkFn witEsFn witIpFn witDeFn witAiFn ctxRaw 0#32 0#32 ⋆
      region (opsRaw + 56#64) 8 ⋆ region (ctxRaw + 40#64) 8 ⋆
      MultiHeapInv witRt rg2 live2 ⋆ lkRtMetaMem witRt witRm0 ⋆ lkHeapObjsMem H witAddrsH ⋆
      lkEnvStructMem (witSlot 0) es cap len 0#64 0#32 0#32 ⋆
      cell64 (witSlot 0 + 40#64) ver ⋆ cell64 (witSlot 0 + 56#64) 0#64 ⋆
      (if cap = 0#64 then emp else lkEnvSlots es slots) ⋆
      cell64 (witSt + 16#64) (witSlot 0) ⋆
      array64 witDeclsPtr [witSlot 1, witSlot 2, witSlot 3],
      by unfold lkEnvFullMem at hm3; fperm hm3⟩, ?_⟩
  let FrExt : Mem 64 → Prop := witFrExt ctxRaw opsRaw
  have hFreeErr : ∀ {e rgF lvF m4} {Ru : Mem 64 → Prop}, e ≠ 0#32 → lvF opsRaw = some 64 →
      lvF ctxRaw = some 48 → (MultiHeapInv witRt rgF lvF ⋆ FrExt ⋆ Ru) m4 →
      lkCps c0MheapFreeSpec (witRt, opsRaw, ()) (fun () m5 =>
        lkCps c0MheapFreeSpec (witRt, ctxRaw, ()) (fun () m6 => Q (e, ()) m6) m5) m4 :=
    fun he hO hC hm4 => wit_free_ctx_ops_err hcx0 hop0 hneOC he hO hC hm4 hErr
  have hFreeOk : ∀ {H' rgF lvF es' ver' slots' m4},
      let nm := match kind.val with | 0 => witNmA | 1 => witNmD | _ => witNmT
      LkHeapLe H H' → (∀ q, (∃ ox, H' q = some ox) ↔ q ∈ witAddrsH) →
      (∀ q oq, H' q = some oq →
        q ≠ 0#64 ∧ isTaggedScalar q = false ∧ q.toNat % 16 = 0 ∧
        oq.hdr.rc ≠ 0#32 ∧ oq.hdr.rc.toNat ≤ 1 + 2 * (len + 1#64).toNat ∧ lvF q = some oq.cap ∧
        oq.pay.Wf oq.hdr oq.cap ∧ LkObjCsSzWf oq ∧ oq.pay.mpzBuf? = none) →
      es' ≠ 0#64 → (∀ q c, live2 q = some c → c ≤ 64 → lvF q = some c ∧ q ≠ es') →
      slots'.length = 16 → (len + 1#64).toNat ≤ 3 → lvF es' = some 512 →
      lkEnvCountUsed slots' = (len + 1#64).toNat → LkEnvProbeWf slots' →
      (∀ ent ∈ slots', (ent.state &&& 3#64) ≠ 1#64 → ent.name = 0#64) →
      (∀ ent ∈ slots', (ent.state &&& 3#64) ≠ 2#64) →
      (∀ ent ∈ slots', (ent.state &&& 3#64) = 1#64 →
        ∃ nm', LiveNameIn H' ent.name nm' ∧ ent.hash = nm'.hash ∧ nm' ∈ nm :: seen) →
      (MultiHeapInv witRt rgF lvF ⋆ lkRtMetaMem witRt witRm0 ⋆ lkHeapObjsMem H' witAddrsH ⋆
       lkEnvFullMem (witSlot 0) es' 16#64 (len + 1#64) 0#64 0#32 0#32 ver' 0#64 0#64 ⋆
       lkEnvSlots es' slots' ⋆ FrExt) m4 →
      lkCps c0MheapFreeSpec (witRt, opsRaw, ()) (fun () m5 =>
        lkCps c0MheapFreeSpec (witRt, ctxRaw, ()) (fun () m6 => Q (0#32, ()) m6) m5) m4 :=
    fun hLe' hdom' hwf' hes' hLvP hsl' hlen3 hlvEs' hcnt' hpwf' hUnu' hNoT' hUsed' hm4 =>
      wit_free_ctx_ops_ok hcx0 hop0 hneOC hLvO2 hLvC2 hSt.1 hNeAddrs hLe' hdom' hwf' hes' hLvP
        hsl' hlen3 hlvEs' hcnt' hpwf' hUnu' hNoT' hUsed' hm4 hOk
  have hInv3 : LkLiveHeapInv witRt H m3 := by
    refine ⟨lkEnvFullMem (witSlot 0) es cap len 0#64 0#32 0#32 ver 0#64 0#64 ⋆
      (if cap = 0#64 then emp else lkEnvSlots es slots) ⋆ FrExt, ?_⟩
    have t : ((MultiHeapInv witRt rg2 live2 ⋆ lkRtMetaMem witRt witRm0 ⋆
        lkHeapObjsMem H witAddrsH) ⋆
        (lkEnvFullMem (witSlot 0) es cap len 0#64 0#32 0#32 ver 0#64 0#64 ⋆
         (if cap = 0#64 then emp else lkEnvSlots es slots) ⋆ FrExt)) m3 := by
      dsimp only [FrExt, witFrExt]; fperm hm3
    exact sep_mono (P' := LkLiveHeapInvCore witRt H)
      (fun _ hc => ⟨rg2, live2, witRm0, witAddrsH, witAddrsH_nodup, hSt.2.1,
        fun q oq hq => let w := hWfL2 q oq hq
          ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1, w.2.2.2.2.2.1, w.2.2.2.2.2.2.1, w.2.2.2.2.2.2.2.1,
           fun _ _ hmp => by rw [w.2.2.2.2.2.2.2.2] at hmp; cases hmp⟩, hc⟩) t
  have hMpzB : LkHeapMpzBounded H := wit_mpzBounded_of_wf fun q oq hq =>
    ⟨(hWfL2 q oq hq).2.2.2.2.2.2.1, (hWfL2 q oq hq).2.2.2.2.2.2.2.2⟩
  have hCapShort : (cap = 0#64 ∧ es = 0#64) ∨ (cap = 16#64 ∧ es ≠ 0#64 ∧ slots.length = 16) := by
    rcases hCap2 with ⟨h1, h2, _, _⟩ | ⟨h1, h2, h3, _, _, _, _, _⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2, h3⟩
  have mkC : ∀ (k : Nat) (hk : 1 ≤ k ∧ k ≤ 29) {tag other csSz : Nat}
      {objs : List (BitVec 64)} {sc : List UInt8},
      witObjOfIdx k = some (witMkCtor tag other csSz objs sc) → tag < 256 → other = objs.length →
      other < 256 → LkTwoZoneCtor H LkPersistMap.empty (witSlot k) tag objs sc := by
    intro k hk tag other csSz objs sc hok hlt ho hlo
    have ho0 : witH0 (witSlot k) = some (witMkCtor tag other csSz objs sc) := by
      rw [witH0_slot k (by omega)]; exact hok
    have hw := witH0_wf_and_objs.2.1 _ _ ho0
    obtain ⟨o', ho', hpay, htag, hoth, _⟩ := hSt.1 _ _ trivial ho0
    refine ⟨hw.1, hw.2.1, Or.inl ⟨o', ho', ?_, ?_, hpay⟩⟩
    · rw [htag]; dsimp only [witMkCtor]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    · rw [hoth]; dsimp only [witMkCtor]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlo, ho]
  dsimp only [lkCWrapVoidSpec, lkLeanAddDeclSpec, lkLeanAddDeclDispatchSpec, lkCps]
  rw [ite_eq_right (by rintro (h | h | h); cases h; exact hEnv0 h; exact hDecl0 h)]
  have hKindEq : kind = ⟨0, by decide⟩ ∨ kind = ⟨1, by decide⟩ ∨ kind = ⟨2, by decide⟩ := by
    rcases kind with ⟨k, hk⟩
    have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases this with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  rcases hKindEq with rfl | rfl | rfl
  · dsimp only [declPtr]; dsimp only at hFresh
    have hc1 := mkC 1 ⟨by decide, by decide⟩ rfl (by decide) rfl (by decide)
    have hc5 := mkC 5 ⟨by decide, by decide⟩ rfl (by decide) rfl (by decide)
    have hc8 := mkC 8 ⟨by decide, by decide⟩ rfl (by decide) rfl (by decide)
    obtain ⟨hdr1, _, ht1, _, _, hmH1⟩ := liveCtor_sep hInv3 hc1
    have htag0 : hdr1.tag.setWidth 32 = 0#32 := BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := hdr1.tag.isLt; omega), ht1]; rfl)
    dsimp only [lkObjTagSpec]; rw [ite_eq_right (by simp [hc1.2.1])]
    refine ⟨hdr1, _, by fperm hmH1, ?_⟩; rw [htag0]
    simp only [show (0#32 : BitVec 32) ≠ 4#32 by decide, hc1.2.1, ↓reduceIte, Bool.false_eq_true]
    dsimp only [sfLeanAddAxiomGenRealSpec, lkCps, lkObjTagSpec, lkFieldGetSpec, lkCtorGetSpec,
      lkScalarU8GetSpec]
    have hBadA : ¬ (witRt = 0#64 ∨ witSlot 0 = 0#64 ∨ witSlot 1 = 0#64 ∨
        isTaggedScalar (witSlot 1) = true) := by
      rintro (h | h | h | h)
      · cases h
      · exact hEnv0 h
      · exact hc1.1 h
      · rw [hc1.2.1] at h; cases h
    rw [ite_eq_right hBadA, ite_eq_right (by simp [hc1.2.1])]
    refine ⟨hdr1, _, by fperm hmH1, ?_⟩; rw [htag0, ite_eq_right (fun h => h rfl)]
    obtain ⟨R1, hR1⟩ := liveCtor_field_cell64 hInv3 hc1 (i := 0) (by simp)
    obtain ⟨R5, hR5⟩ := liveCtor_field_cell64 hInv3 hc5 (i := 0) (by simp)
    obtain ⟨hdr5, F5, _, _, _, hm5⟩ := liveCtor_sep hInv3 hc5
    have hsc5 : (cell (t := i8) (witSlot 5 + 8#64 + 8#64) 0#8 ⋆
        (LeanObjHdr.bytesRep.atPtr (witSlot 5) hdr5 ⋆ array64 (witSlot 5 + 8#64) [witSlot 8] ⋆ F5))
        m3 := by
      simp only [List.length_singleton] at hm5
      have hB : bytes (witSlot 5 + 16#64) [0] = cell (t := i8) (witSlot 5 + 8#64 + 8#64) 0#8 := by
        rw [BitVec.add_assoc]; rfl
      rw [show BitVec.ofNat 64 (8 + 8) = 16#64 from rfl, hB] at hm5; fperm hm5
    refine ⟨witSlot 5, R1, by simpa using hR1, ?_⟩
    rw [ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32)]
    refine ⟨witSlot 8, R5, by simpa using hR5, 0#8, _, hsc5, ?_⟩
    rw [ite_eq_right (by decide : ¬ ((0#8 : BitVec 8).setWidth 32) ≠ 0#32)]
    let Rcv : Mem 64 → Prop := cell64 (witSt + 16#64) (witSlot 0) ⋆
      array64 witDeclsPtr [witSlot 1, witSlot 2, witSlot 3] ⋆
      lkSfCtxMem ctxRaw witSt 0#64 0#64 0#64 0#32 0#32 ⋆ region (ctxRaw + 40#64) 8 ⋆
      region (opsRaw + 56#64) 8
    let Ru0 : Mem 64 → Prop := lkRtMetaMem witRt witRm0 ⋆ lkHeapObjsMem H witAddrsH ⋆
      lkEnvFullMem (witSlot 0) es cap len 0#64 0#32 0#32 ver 0#64 0#64 ⋆
      (if cap = 0#64 then emp else lkEnvSlots es slots)
    refine wit_checkConstantVal_step (R := Rcv) hInv3 hMpzB hc8 hReal.1 hReal.2.2.2.2.2.1 hFresh
      hCapShort hSt.2.2.2.2.2.1 (by decide) (by decide) hop0 (by dsimp only [Rcv]; fperm hm3)
      (fun e rg1 m4 he _ hm4 => hFreeErr (Ru := Ru0) he hLvO2 hLvC2
        (by dsimp only [FrExt, witFrExt, Ru0]; dsimp only [Rcv] at hm4; fperm hm4))
      fun rg1 m4 _ hm4 hinv4 => ?_
    exact wit_storeConst_step (ciVal := .axInfo witAxVal) (R := FrExt) hSt.2.1 hWfL2 hCap2
      hSt.2.2.2.2.1 hSt.2.2.2.2.2.1 hFresh (by decide) hc1 ⟨[], [0], hc5⟩
      ⟨[1#64, witSlot 21], [], hc8⟩
      hReal.1 hReal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      ((hSt.2.1 _).mpr (hSlotMem 11 (by decide) (by decide)))
      ((hSt.2.1 _).mpr (hSlotMem 1 (by decide) (by decide))) hinv4
      (by dsimp only [FrExt, witFrExt]; dsimp only [Rcv] at hm4; fperm hm4)
      (fun e rg' m' _ he _ hm' => hFreeErr he hLvO2 hLvC2 (by fperm hm'))
      (fun e rg' lv' _ _ _ m' _ he _ hLvP hm' => hFreeErr he (hLvP _ 64 hLvO2 (by decide))
        (hLvP _ 48 hLvC2 (by decide)) (by fperm hm'))
      fun H' rg' lv' es' ver' sl' m' hLe' hdom' hwf' hes' hLvP hsl' hlen3 hlvEs' hcnt' hpwf'
        hUnu' hNoT' hUsed' hm' => hFreeOk hLe' hdom' hwf' hes' hLvP hsl' hlen3 hlvEs' hcnt' hpwf'
        hUnu' hNoT' hUsed' (by fperm hm')
  · dsimp only [declPtr]; dsimp only at hFresh
    have hc2 := mkC 2 ⟨by decide, by decide⟩ rfl (by decide) rfl (by decide)
    have hc6 := mkC 6 ⟨by decide, by decide⟩ rfl (by decide) rfl (by decide)
    have hc9 := mkC 9 ⟨by decide, by decide⟩ rfl (by decide) rfl (by decide)
    obtain ⟨hdr2, _, ht2, _, _, hmH2⟩ := liveCtor_sep hInv3 hc2
    have htag1 : hdr2.tag.setWidth 32 = 1#32 := BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := hdr2.tag.isLt; omega), ht2]; rfl)
    dsimp only [lkObjTagSpec]; rw [ite_eq_right (by simp [hc2.2.1])]
    refine ⟨hdr2, _, by fperm hmH2, ?_⟩; rw [htag1]
    simp only [show (1#32 : BitVec 32) ≠ 4#32 by decide, show (1#32 : BitVec 32) ≠ 0#32 by decide,
      hc2.2.1, ↓reduceIte, Bool.false_eq_true]
    dsimp only [sfLeanAddDefnGenRealSpec, lkCps, lkObjTagSpec, lkFieldGetSpec, lkCtorGetSpec,
      lkScalarU8GetSpec]
    have hBadD : ¬ (witRt = 0#64 ∨ witSlot 0 = 0#64 ∨ witSlot 2 = 0#64 ∨
        isTaggedScalar (witSlot 2) = true) := by
      rintro (h | h | h | h)
      · cases h
      · exact hEnv0 h
      · exact hc2.1 h
      · rw [hc2.2.1] at h; cases h
    rw [ite_eq_right hBadD, ite_eq_right (by simp [hc2.2.1])]
    refine ⟨hdr2, _, by fperm hmH2, ?_⟩; rw [htag1, ite_eq_right (fun h => h rfl)]
    obtain ⟨R2, hR2⟩ := liveCtor_field_cell64 hInv3 hc2 (i := 0) (by simp)
    obtain ⟨R6a, hR6a⟩ := liveCtor_field_cell64 hInv3 hc6 (i := 0) (by simp)
    obtain ⟨R6b, hR6b⟩ := liveCtor_field_cell64 hInv3 hc6 (i := 1) (by simp)
    obtain ⟨hdr6, F6, _, _, _, hm6⟩ := liveCtor_sep hInv3 hc6
    have hsc6 : (cell (t := i8) (witSlot 6 + 8#64 + 32#64) 1#8 ⋆
        (LeanObjHdr.bytesRep.atPtr (witSlot 6) hdr6 ⋆
         array64 (witSlot 6 + 8#64) [witSlot 9, witSlot 25, 1#64, 1#64] ⋆ F6)) m3 := by
      have hB : bytes (witSlot 6 + 40#64) [1] = cell (t := i8) (witSlot 6 + 8#64 + 32#64) 1#8 := by
        rw [BitVec.add_assoc]; rfl
      simp only [List.length_cons, List.length_nil] at hm6
      rw [show BitVec.ofNat 64 (8 + (0 + 1 + 1 + 1 + 1) * 8) = 40#64 from rfl, hB] at hm6
      fperm hm6
    refine ⟨witSlot 6, R2, by simpa using hR2, witSlot 9, R6a, by simpa using hR6a,
      witSlot 25, R6b, by simpa [show 8 + 1 * 8 = 16 by decide] using hR6b, 1#8, _, hsc6, ?_⟩
    rw [ite_eq_right (by decide : ¬ ((1#8 : BitVec 8).setWidth 32) = 0#32),
      ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32)]
    let Rcv : Mem 64 → Prop := cell64 (witSt + 16#64) (witSlot 0) ⋆
      array64 witDeclsPtr [witSlot 1, witSlot 2, witSlot 3] ⋆
      lkSfCtxMem ctxRaw witSt 0#64 0#64 0#64 0#32 0#32 ⋆ region (ctxRaw + 40#64) 8 ⋆
      region (opsRaw + 56#64) 8
    let Ru0 : Mem 64 → Prop := lkRtMetaMem witRt witRm0 ⋆ lkHeapObjsMem H witAddrsH ⋆
      lkEnvFullMem (witSlot 0) es cap len 0#64 0#32 0#32 ver 0#64 0#64 ⋆
      (if cap = 0#64 then emp else lkEnvSlots es slots)
    refine wit_checkConstantVal_step (R := Rcv) hInv3 hMpzB hc9 hReal.2.1 hReal.2.2.2.2.2.2.2.2.1
      hFresh hCapShort hSt.2.2.2.2.2.1 (by decide) (by decide) hop0
      (by dsimp only [Rcv]; fperm hm3)
      (fun e rg1 m4 he _ hm4 => hFreeErr (Ru := Ru0) he hLvO2 hLvC2
        (by dsimp only [FrExt, witFrExt, Ru0]; dsimp only [Rcv] at hm4; fperm hm4))
      fun rg1 m4 _ hm4 hinv4 => ?_
    refine wit_checkValHasType_step (R := Ru0 ⋆ Rcv) hinv4 hc9 hReal.2.2.2.2.2.2.2.2.2.1
      (by decide) (by decide) hop0 (by dsimp only [Ru0]; fperm hm4)
      (fun e rg2 m5 he _ hm5 => hFreeErr (Ru := Ru0) he hLvO2 hLvC2
        (by dsimp only [FrExt, witFrExt]; dsimp only [Rcv] at hm5; fperm hm5))
      fun rg2 m5 _ hm5 hinv5 => ?_
    exact wit_storeConst_step (ciVal := .defnInfo witDefVal) (R := FrExt) hSt.2.1 hWfL2 hCap2
      hSt.2.2.2.2.1 hSt.2.2.2.2.2.1 hFresh (by decide) hc2 ⟨[witSlot 25, 1#64, 1#64], [1], hc6⟩
      ⟨[1#64, witSlot 24], [], hc9⟩ hReal.2.1 hReal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      ((hSt.2.1 _).mpr (hSlotMem 12 (by decide) (by decide)))
      ((hSt.2.1 _).mpr (hSlotMem 2 (by decide) (by decide))) hinv5
      (by dsimp only [FrExt, witFrExt]; dsimp only [Ru0, Rcv] at hm5; fperm hm5)
      (fun e rg' m' _ he _ hm' => hFreeErr he hLvO2 hLvC2 (by fperm hm'))
      (fun e rg' lv' _ _ _ m' _ he _ hLvP hm' => hFreeErr he (hLvP _ 64 hLvO2 (by decide))
        (hLvP _ 48 hLvC2 (by decide)) (by fperm hm'))
      fun H' rg' lv' es' ver' sl' m' hLe' hdom' hwf' hes' hLvP hsl' hlen3 hlvEs' hcnt' hpwf'
        hUnu' hNoT' hUsed' hm' => hFreeOk hLe' hdom' hwf' hes' hLvP hsl' hlen3 hlvEs' hcnt' hpwf'
        hUnu' hNoT' hUsed' (by fperm hm')
  · dsimp only [declPtr]; dsimp only at hFresh
    have hc3 := mkC 3 ⟨by decide, by decide⟩ rfl (by decide) rfl (by decide)
    have hc7 := mkC 7 ⟨by decide, by decide⟩ rfl (by decide) rfl (by decide)
    have hc10 := mkC 10 ⟨by decide, by decide⟩ rfl (by decide) rfl (by decide)
    obtain ⟨hdr3, _, ht3, _, _, hmH3⟩ := liveCtor_sep hInv3 hc3
    have htag2 : hdr3.tag.setWidth 32 = 2#32 := BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := hdr3.tag.isLt; omega), ht3]; rfl)
    dsimp only [lkObjTagSpec]; rw [ite_eq_right (by simp [hc3.2.1])]
    refine ⟨hdr3, _, by fperm hmH3, ?_⟩; rw [htag2]
    simp only [show (2#32 : BitVec 32) ≠ 4#32 by decide, show (2#32 : BitVec 32) ≠ 0#32 by decide,
      show (2#32 : BitVec 32) ≠ 1#32 by decide, hc3.2.1, ↓reduceIte, Bool.false_eq_true]
    dsimp only [sfLeanAddThmGenRealSpec, lkCps, lkObjTagSpec, lkFieldGetSpec, lkCtorGetSpec]
    have hBadT : ¬ (witRt = 0#64 ∨ witSlot 0 = 0#64 ∨ witSlot 3 = 0#64 ∨
        isTaggedScalar (witSlot 3) = true) := by
      rintro (h | h | h | h)
      · cases h
      · exact hEnv0 h
      · exact hc3.1 h
      · rw [hc3.2.1] at h; cases h
    rw [ite_eq_right hBadT, ite_eq_right (by simp [hc3.2.1])]
    refine ⟨hdr3, _, by fperm hmH3, ?_⟩; rw [htag2, ite_eq_right (fun h => h rfl)]
    obtain ⟨R3, hR3⟩ := liveCtor_field_cell64 hInv3 hc3 (i := 0) (by simp)
    obtain ⟨R7a, hR7a⟩ := liveCtor_field_cell64 hInv3 hc7 (i := 0) (by simp)
    obtain ⟨R7b, hR7b⟩ := liveCtor_field_cell64 hInv3 hc7 (i := 1) (by simp)
    obtain ⟨R10t, hR10t⟩ := liveCtor_field_cell64 hInv3 hc10 (i := 2) (by simp)
    refine ⟨witSlot 7, R3, by simpa using hR3, ?_⟩
    rw [ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32), ite_eq_right hop0]
    refine ⟨witIpFn, _, by unfold lkAddDeclTcOpsMem at hm3; fperm hm3, ?_⟩
    rw [ite_eq_right (by decide : ¬ witIpFn = 0#64)]
    refine ⟨witSlot 10, R7a, by simpa using hR7a, witSlot 22, R10t,
      by simpa [show 8 + 2 * 8 = 24 by decide] using hR10t, witSlot 26, R7b,
      by simpa [show 8 + 1 * 8 = 16 by decide] using hR7b, ?_⟩
    let Rcv : Mem 64 → Prop := cell64 (witSt + 16#64) (witSlot 0) ⋆
      array64 witDeclsPtr [witSlot 1, witSlot 2, witSlot 3] ⋆
      lkSfCtxMem ctxRaw witSt 0#64 0#64 0#64 0#32 0#32 ⋆ region (ctxRaw + 40#64) 8 ⋆
      region (opsRaw + 56#64) 8
    let Ru0 : Mem 64 → Prop := lkRtMetaMem witRt witRm0 ⋆ lkHeapObjsMem H witAddrsH ⋆
      lkEnvFullMem (witSlot 0) es cap len 0#64 0#32 0#32 ver 0#64 0#64 ⋆
      (if cap = 0#64 then emp else lkEnvSlots es slots)
    refine wit_checkConstantVal_step (R := Rcv) hInv3 hMpzB hc10 hReal.2.2.1 hReal.2.2.2.2.2.2.1
      hFresh hCapShort hSt.2.2.2.2.2.1 (by decide) (by decide) hop0
      (by dsimp only [Rcv]; fperm hm3)
      (fun e rg1 m4 he _ hm4 => hFreeErr (Ru := Ru0) he hLvO2 hLvC2
        (by dsimp only [FrExt, witFrExt, Ru0]; dsimp only [Rcv] at hm4; fperm hm4))
      fun rg1 m4 _ hm4 hinv4 => ?_
    dsimp only [lkExpBoolCps, lkTcIsPropSpec, lkCps]
    obtain ⟨mRip, hm4T, _⟩ := sep_tighten_r (by
      unfold lkAddDeclTcOpsMem at hm4
      exact (by fperm hm4 : ((cell64 (opsRaw + 16#64) witIpFn ⋆ cell64 (opsRaw + 40#64) ctxRaw ⋆
        cell (t := i32) (opsRaw + 48#64) 0#32) ⋆ _) m4))
    refine ⟨witIpFn, ctxRaw, 0#32, Eq mRip, by fperm hm4T, fun mw4 hmw4 => ?_⟩
    have hmw4Eq : mw4 = m4 := wit_det3_eq (by fperm hmw4) hm4T
    subst mw4
    dsimp only [witPsi]
    rw [ite_eq_right (by rintro (h | h) <;> cases h), ite_eq_left (Or.inl rfl)]
    refine ⟨rfl, 0#32, _, by fperm hm4T, ?_⟩
    rw [ite_eq_right (by decide : ¬ (0#32 : BitVec 32) ≠ 0#32)]
    simp only [Bool.true_eq_false, ↓reduceIte,
      show decide ((1#32 : BitVec 32) ≠ 0#32) = true by decide]
    refine wit_checkValHasType_step (R := Ru0 ⋆ Rcv) hinv4 hc10 hReal.2.2.2.2.2.2.2.2.2.2.1
      (by decide) (by decide) hop0 (by dsimp only [Ru0]; fperm hm4)
      (fun e rg2 m5 he _ hm5 => hFreeErr (Ru := Ru0) he hLvO2 hLvC2
        (by dsimp only [FrExt, witFrExt]; dsimp only [Rcv] at hm5; fperm hm5))
      fun rg2 m5 _ hm5 hinv5 => ?_
    exact wit_storeConst_step (ciVal := .thmInfo witThmVal) (R := FrExt) hSt.2.1 hWfL2 hCap2
      hSt.2.2.2.2.1 hSt.2.2.2.2.2.1 hFresh (by decide) hc3 ⟨[witSlot 26, 1#64], [], hc7⟩
      ⟨[1#64, witSlot 22], [], hc10⟩ hReal.2.2.1 hReal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      ((hSt.2.1 _).mpr (hSlotMem 13 (by decide) (by decide)))
      ((hSt.2.1 _).mpr (hSlotMem 3 (by decide) (by decide))) hinv5
      (by dsimp only [FrExt, witFrExt]; dsimp only [Ru0, Rcv] at hm5; fperm hm5)
      (fun e rg' m' _ he _ hm' => hFreeErr he hLvO2 hLvC2 (by fperm hm'))
      (fun e rg' lv' _ _ _ m' _ he _ hLvP hm' => hFreeErr he (hLvP _ 64 hLvO2 (by decide))
        (hLvP _ 48 hLvC2 (by decide)) (by fperm hm'))
      fun H' rg' lv' es' ver' sl' m' hLe' hdom' hwf' hes' hLvP hsl' hlen3 hlvEs' hcnt' hpwf'
        hUnu' hNoT' hUsed' hm' => hFreeOk hLe' hdom' hwf' hes' hLvP hsl' hlen3 hlvEs' hcnt' hpwf'
        hUnu' hNoT' hUsed' (by fperm hm')

private theorem wit_step_ind {m0 : Mem 64}
    (hSt : WitEnvState witH0 [witReg0] witLive 0#64 0#64 0#64 0#64 [] [] m0) :
    sfCheckDeclHooksInSpec witRo witPsi (witRt, 0#64, witSt, witSlot 4, 1#32, 0#64, ()) m0
      (fun (rc, ()) m' => rc = 0#32 → ∃ Rf : Mem 64 → Prop,
        (LkLiveHeapInvCore witRt witH0 ⋆ lkEnvLiveMem witH0 (witSlot 0) {} ⋆ Rf) m')
      (fun _ _ _ _ => False) := by
  have hEnv0 : witSlot 0 ≠ 0#64 := fun h => by
    have := congrArg BitVec.toNat h
    rw [witSlot_toNat 0 (by decide), show (0#64 : BitVec 64).toNat = 0 from rfl] at this; omega
  have hSlot4Mem : witSlot 4 ∈ witAddrsH := by
    unfold witAddrsH; rw [List.mem_map]; exact ⟨3, by decide, rfl⟩
  have hDecl0 : witSlot 4 ≠ 0#64 := (hSt.2.2.1 _ _ ((hSt.2.1 _).mpr hSlot4Mem).choose_spec).1
  have hDeclNe9 : witSlot 4 ≠ 9#64 := fun h => by
    have := congrArg BitVec.toNat h
    rw [witSlot_toNat 4 (by decide), show (9#64 : BitVec 64).toNat = 9 from rfl] at this; omega
  dsimp only [sfCheckDeclHooksInSpec, lkSfCheckDeclHooksSpec, lkCps]
  rw [ite_eq_right (by rintro (h | h) <;> cases h)]
  refine ⟨witSlot 0, 0#64,
    MultiHeapInv witRt [witReg0] witLive ⋆ lkRtMetaMem witRt witRm0 ⋆
    lkHeapObjsMem witH0 witAddrsH ⋆
    lkEnvStructMem (witSlot 0) 0#64 0#64 0#64 0#64 0#32 0#32 ⋆
    cell64 (witSlot 0 + 40#64) 0#64 ⋆ cell64 (witSlot 0 + 56#64) 0#64 ⋆
    array64 witDeclsPtr [witSlot 1, witSlot 2, witSlot 3], ?_, ?_⟩
  · rw [ite_eq_right hEnv0]; have hm := hSt.2.2.2.2.2.2
    simp only [↓reduceIte, sep_emp] at hm; unfold lkEnvFullMem at hm; fperm hm
  rw [ite_eq_right (by rintro (h | h | h); exact hEnv0 h; exact hDecl0 h; exact h rfl)]
  refine ⟨[witReg0], witLive, _, by fperm hSt.2.2.2.2.2.2, fun ctxRaw m1 hbr1 => ?_⟩
  rcases hbr1 with ⟨rfl, _, _⟩ | ⟨rg1, cap1, _, hcx0, _, _, hcap1Eq, _, _, _, hcxNone, hm1⟩
  · rw [ite_eq_left rfl]; exact fun h => absurd h (by decide)
  rw [ite_eq_right hcx0]; have hcap1 : cap1 = 48 := hcap1Eq.trans (by decide); subst hcap1
  refine ⟨rg1, witLive.insert ctxRaw 48, _, by fperm hm1, fun opsRaw m2 hbr2 => ?_⟩
  rcases hbr2 with ⟨rfl, _, hm2Oom⟩ | ⟨rg2, cap2, _, hop0, _, _, hcap2Eq, _, _, _, hopNone, hm2⟩
  · rw [ite_eq_left rfl]
    refine ⟨rg1, witLive.insert ctxRaw 48,
      lkRtMetaMem witRt witRm0 ⋆ lkHeapObjsMem witH0 witAddrsH ⋆
      lkEnvFullMem (witSlot 0) 0#64 0#64 0#64 0#64 0#32 0#32 0#64 0#64 0#64 ⋆
      (if (0#64 : BitVec 64) = 0#64 then emp else lkEnvSlots 0#64 []) ⋆
      cell64 (witSt + 16#64) (witSlot 0) ⋆
      array64 witDeclsPtr [witSlot 1, witSlot 2, witSlot 3], ?_⟩
    rw [ite_eq_right hcx0]
    exact ⟨48, AllocMap.insert_self witLive ctxRaw 48, by fperm hm2Oom,
      fun _ _ _ _ h => absurd h (by decide)⟩
  rw [ite_eq_right hop0]; have hcap2 : cap2 = 64 := hcap2Eq.trans (by decide); subst hcap2
  have hSp1 := sf_region_split (a := ctxRaw) (n₁ := 40) (n₂ := 8) (by decide) (by fperm hm2)
  have hSp2 := sf_region_split (a := opsRaw) (n₁ := 56) (n₂ := 8) (by decide) (by fperm hSp1)
  obtain ⟨c0, c1, c2, c3, c4, c5, hm2a⟩ := wit_region40_to_ctx (by fperm hSp2)
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, hm2b⟩ := wit_region56_to_ops (by fperm hm2a)
  refine ⟨witChkFn, witEsFn, witIpFn, witDeFn, witAiFn, c0, c1, c2, c3, c4, c5,
    o0, o1, o2, o3, o4, o5, o6, o7, _, rfl, rfl, rfl, rfl, rfl, by fperm hm2b, fun m3 hm3 => ?_⟩
  let live2 := (witLive.insert ctxRaw 48).insert opsRaw 64
  have hneOC : ctxRaw ≠ opsRaw := fun h => by
    subst h; rw [AllocMap.insert_self] at hopNone; cases hopNone
  have hLvO2 : live2 opsRaw = some 64 := AllocMap.insert_self _ _ _
  have hLvC2 : live2 ctxRaw = some 48 := by
    dsimp only [live2]; rw [AllocMap.insert_ne _ hneOC, AllocMap.insert_self]
  have hNeAddrs : ∀ q ∈ witAddrsH, q ≠ opsRaw ∧ q ≠ ctxRaw := fun q hq => by
    obtain ⟨oq, hoq⟩ := (hSt.2.1 q).mpr hq
    have hlv := (hSt.2.2.1 q oq hoq).2.2.2.2.2.1
    have hneC : q ≠ ctxRaw := fun h => by subst h; rw [hcxNone] at hlv; cases hlv
    have hneO : q ≠ opsRaw := fun h => by
      subst h; rw [AllocMap.insert_ne _ hneC] at hopNone; rw [hopNone] at hlv; cases hlv
    exact ⟨hneO, hneC⟩
  have hInv3 : LkLiveHeapInv witRt witH0 m3 := by
    let F3 : Mem 64 → Prop :=
      lkEnvFullMem (witSlot 0) 0#64 0#64 0#64 0#64 0#32 0#32 0#64 0#64 0#64 ⋆
      cell64 (witSt + 16#64) (witSlot 0) ⋆ array64 witDeclsPtr [witSlot 1, witSlot 2, witSlot 3] ⋆
      lkSfCtxMem ctxRaw witSt 0#64 0#64 0#64 0#32 0#32 ⋆ region (ctxRaw + 40#64) 8 ⋆
      lkAddDeclTcOpsMem opsRaw witChkFn witEsFn witIpFn witDeFn witAiFn ctxRaw 0#32 0#32 ⋆
      region (opsRaw + 56#64) 8
    have hm3' : ((MultiHeapInv witRt rg2 live2 ⋆ lkRtMetaMem witRt witRm0 ⋆
        lkHeapObjsMem witH0 witAddrsH) ⋆ F3) m3 := by
      simp only [↓reduceIte] at hm3; dsimp only [F3]; fperm hm3
    exact ⟨F3, sep_mono (P' := LkLiveHeapInvCore witRt witH0)
      (fun _ hc => ⟨rg2, live2, witRm0, witAddrsH, witAddrsH_nodup, hSt.2.1,
        fun q oq hq => let w := hSt.2.2.1 q oq hq; let hne := hNeAddrs q ((hSt.2.1 q).mp ⟨oq, hq⟩)
          ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1,
           by dsimp only [live2]; rw [AllocMap.insert_ne _ hne.1, AllocMap.insert_ne _ hne.2]
              exact w.2.2.2.2.2.1,
           w.2.2.2.2.2.2.1, w.2.2.2.2.2.2.2.1,
           fun _ _ hmp => by rw [w.2.2.2.2.2.2.2.2] at hmp; cases hmp⟩, hc⟩) hm3'⟩
  refine ⟨fun _ => ⟨lkSfCtxMem ctxRaw witSt 0#64 0#64 0#64 0#32 0#32 ⋆
      lkAddDeclTcOpsMem opsRaw witChkFn witEsFn witIpFn witDeFn witAiFn ctxRaw 0#32 0#32 ⋆
      region (opsRaw + 56#64) 8 ⋆ region (ctxRaw + 40#64) 8 ⋆
      MultiHeapInv witRt rg2 live2 ⋆ lkRtMetaMem witRt witRm0 ⋆ lkHeapObjsMem witH0 witAddrsH ⋆
      lkEnvStructMem (witSlot 0) 0#64 0#64 0#64 0#64 0#32 0#32 ⋆
      cell64 (witSlot 0 + 40#64) 0#64 ⋆ cell64 (witSlot 0 + 56#64) 0#64 ⋆
      (if (0#64 : BitVec 64) = 0#64 then emp else lkEnvSlots 0#64 []) ⋆
      cell64 (witSt + 16#64) (witSlot 0) ⋆
      array64 witDeclsPtr [witSlot 1, witSlot 2, witSlot 3],
      by unfold lkEnvFullMem at hm3; fperm hm3⟩, ?_⟩
  have hc4 : LkTwoZoneCtor witH0 LkPersistMap.empty (witSlot 4) 6 [1#64, 1#64, witSlot 28] [0] := by
    have ho : witH0 (witSlot 4) = some (witMkCtor 6 3 40 [1#64, 1#64, witSlot 28] [0]) := by
      rw [witH0_slot 4 (by decide)]; rfl
    have hw := witH0_wf_and_objs.2.1 _ _ ho
    exact ⟨hw.1, hw.2.1, Or.inl ⟨_, ho, rfl, rfl, rfl⟩⟩
  obtain ⟨hdr4, _, ht4, _, _, hmH4⟩ := liveCtor_sep hInv3 hc4
  have htag6 : hdr4.tag.setWidth 32 = 6#32 := BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := hdr4.tag.isLt; omega), ht4]; rfl)
  dsimp only [lkCWrapVoidSpec, lkLeanAddDeclSpec, lkLeanAddDeclDispatchSpec, lkCps, lkObjTagSpec]
  rw [ite_eq_right (by rintro (h | h | h); cases h; exact hEnv0 h; exact hDecl0 h),
    ite_eq_right (by simp [hc4.2.1])]
  refine ⟨hdr4, _, by fperm hmH4, ?_⟩; rw [htag6]
  simp only [show (6#32 : BitVec 32) ≠ 4#32 by decide, show (6#32 : BitVec 32) ≠ 0#32 by decide,
    show (6#32 : BitVec 32) ≠ 1#32 by decide, show (6#32 : BitVec 32) ≠ 2#32 by decide,
    show (6#32 : BitVec 32) ≠ 3#32 by decide, show (6#32 : BitVec 32) ≠ 5#32 by decide,
    hc4.2.1, ↓reduceIte, Bool.false_eq_true]
  dsimp only [lkTcAddInductiveSpec]; rw [ite_eq_right hop0]
  refine ⟨witAiFn, _, by unfold lkAddDeclTcOpsMem at hm3; fperm hm3, ?_⟩
  rw [ite_eq_right (by decide : ¬ witAiFn = 0#64)]
  obtain ⟨mRai, hm3T, _⟩ := sep_tighten_r (by
    unfold lkAddDeclTcOpsMem at hm3
    exact (by fperm hm3 : ((cell64 (opsRaw + 40#64) ctxRaw ⋆
      cell (t := i32) (opsRaw + 48#64) 0#32) ⋆ _) m3))
  refine ⟨ctxRaw, 0#32, Eq mRai, by fperm hm3T, fun mw3 hmw3 => ?_⟩
  have hmw3Eq : mw3 = m3 := by
    obtain ⟨a1, a2, rfl, _, ha1, ha2⟩ := sep_iff.mp (by fperm hmw3 :
      ((cell64 (opsRaw + 40#64) ctxRaw ⋆ cell (t := i32) (opsRaw + 48#64) 0#32) ⋆ Eq mRai) mw3)
    obtain ⟨b1, b2, hu, _, hb1, hb2⟩ := sep_iff.mp hm3T
    change mRai = a2 at ha2; change mRai = b2 at hb2; subst ha2; subst hb2
    obtain ⟨x1, x2, rfl, _, hx1, hx2⟩ := sep_iff.mp ha1
    obtain ⟨y1, y2, rfl, _, hy1, hy2⟩ := sep_iff.mp hb1
    rw [← hu, hx1.symm.trans hy1, hx2.symm.trans hy2]
  subst mw3
  dsimp only [witPsi]
  rw [ite_eq_right (by rintro (h | h) <;> cases h), ite_eq_right (by rintro (h | h) <;> cases h),
    ite_eq_left rfl]
  refine ⟨rfl, ?_⟩; rw [ite_eq_right (by decide : ¬ (0#32 : BitVec 32) ≠ 0#32)]
  refine ⟨0#32, _, by fperm hm3T, ?_⟩
  rw [ite_eq_right (by decide : ¬ (0#32 : BitVec 32) ≠ 0#32)]; simp only [↓reduceIte]
  have hOpR : (region opsRaw 64 ⋆ (MultiHeapInv witRt rg2 live2 ⋆ lkRtMetaMem witRt witRm0 ⋆
      lkHeapObjsMem witH0 witAddrsH ⋆
      lkEnvFullMem (witSlot 0) 0#64 0#64 0#64 0#64 0#32 0#32 0#64 0#64 0#64 ⋆
      cell64 (witSt + 16#64) (witSlot 0) ⋆ array64 witDeclsPtr [witSlot 1, witSlot 2, witSlot 3] ⋆
      lkSfCtxMem ctxRaw witSt 0#64 0#64 0#64 0#32 0#32 ⋆ region (ctxRaw + 40#64) 8)) m3 := by
    have h1 := sep_mono (P' := region opsRaw 56) (fun _ hx => lkAddDeclTcOpsMem_to_region hx)
      (by simp only [↓reduceIte] at hm3; fperm hm3)
    exact sf_region_merge (a := opsRaw) (n₁ := 56) (n₂ := 8) (by decide) (by fperm h1)
  refine ⟨rg2, live2,
      lkRtMetaMem witRt witRm0 ⋆ lkHeapObjsMem witH0 witAddrsH ⋆
      lkEnvFullMem (witSlot 0) 0#64 0#64 0#64 0#64 0#32 0#32 0#64 0#64 0#64 ⋆
      cell64 (witSt + 16#64) (witSlot 0) ⋆ array64 witDeclsPtr [witSlot 1, witSlot 2, witSlot 3] ⋆
      lkSfCtxMem ctxRaw witSt 0#64 0#64 0#64 0#32 0#32 ⋆ region (ctxRaw + 40#64) 8, ?_⟩
  rw [ite_eq_right hop0]; refine ⟨64, hLvO2, by fperm hOpR, fun rg5 m5 _ hm5 => ?_⟩
  have hCxR : (region ctxRaw 48 ⋆ (MultiHeapInv witRt rg5 (live2.erase opsRaw) ⋆
      lkRtMetaMem witRt witRm0 ⋆ lkHeapObjsMem witH0 witAddrsH ⋆
      lkEnvFullMem (witSlot 0) 0#64 0#64 0#64 0#64 0#32 0#32 0#64 0#64 0#64 ⋆
      cell64 (witSt + 16#64) (witSlot 0) ⋆
      array64 witDeclsPtr [witSlot 1, witSlot 2, witSlot 3])) m5 := by
    have h1 := sep_mono (P' := region ctxRaw 40) (fun _ hx => lkSfCtxMem_to_region hx)
      (by fperm hm5)
    exact sf_region_merge (a := ctxRaw) (n₁ := 40) (n₂ := 8) (by decide) (by fperm h1)
  refine ⟨rg5, live2.erase opsRaw,
    lkRtMetaMem witRt witRm0 ⋆ lkHeapObjsMem witH0 witAddrsH ⋆
    lkEnvFullMem (witSlot 0) 0#64 0#64 0#64 0#64 0#32 0#32 0#64 0#64 0#64 ⋆
    cell64 (witSt + 16#64) (witSlot 0) ⋆
    array64 witDeclsPtr [witSlot 1, witSlot 2, witSlot 3], ?_⟩; rw [ite_eq_right hcx0]
  refine ⟨48, by rw [AllocMap.erase_ne _ hneOC]; exact hLvC2, by fperm hCxR,
    fun rg6 m6 _ hm6 _ => ?_⟩
  let lv6 := (live2.erase opsRaw).erase ctxRaw
  refine ⟨cell64 (witSt + 16#64) (witSlot 0) ⋆
      array64 witDeclsPtr [witSlot 1, witSlot 2, witSlot 3], ?_⟩
  have hCore6 : (LkLiveHeapInvCore witRt witH0 ⋆
      (lkEnvFullMem (witSlot 0) 0#64 0#64 0#64 0#64 0#32 0#32 0#64 0#64 0#64 ⋆
       cell64 (witSt + 16#64) (witSlot 0) ⋆
       array64 witDeclsPtr [witSlot 1, witSlot 2, witSlot 3])) m6 :=
    sep_mono (P' := LkLiveHeapInvCore witRt witH0)
      (fun _ hc => ⟨rg6, lv6, witRm0, witAddrsH, witAddrsH_nodup, hSt.2.1,
        fun q oq hq => let w := hSt.2.2.1 q oq hq; let hne := hNeAddrs q ((hSt.2.1 q).mp ⟨oq, hq⟩)
          ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1,
           by dsimp only [lv6, live2]
              rw [AllocMap.erase_ne _ hne.2, AllocMap.erase_ne _ hne.1,
                  AllocMap.insert_ne _ hne.1, AllocMap.insert_ne _ hne.2]; exact w.2.2.2.2.2.1,
           w.2.2.2.2.2.2.1, w.2.2.2.2.2.2.2.1,
           fun _ _ hmp => by rw [w.2.2.2.2.2.2.2.2] at hmp; cases hmp⟩, hc⟩) (by fperm hm6)
  have hCore6' : (lkEnvFullMem (witSlot 0) 0#64 0#64 0#64 0#64 0#32 0#32 0#64 0#64 0#64 ⋆
      (LkLiveHeapInvCore witRt witH0 ⋆ cell64 (witSt + 16#64) (witSlot 0) ⋆
       array64 witDeclsPtr [witSlot 1, witSlot 2, witSlot 3])) m6 := by fperm hCore6
  have hEnv6 : (lkEnvLiveMem witH0 (witSlot 0) {} ⋆
      (LkLiveHeapInvCore witRt witH0 ⋆ cell64 (witSt + 16#64) (witSlot 0) ⋆
       array64 witDeclsPtr [witSlot 1, witSlot 2, witSlot 3])) m6 :=
    sep_mono (P' := lkEnvLiveMem witH0 (witSlot 0) {})
      (fun _ he => ⟨hEnv0, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#32, 0#32, [], rfl, rfl, rfl,
        (fun h => absurd rfl h), (fun _ hm => by cases hm),
        (fun _ _ hf => by simp [LkEnv.find?] at hf),
        (by simp only [↓reduceIte]; unfold lkEnvFullMem at he; fperm he)⟩) hCore6'
  fperm hEnv6

/-! ## 2. Standalone `0`-Hypothesis (`type.isForall == false`) Positive Witness Theorems -/

public section

/-- **`0`-Hypothesis Positive Non-Empty Multi-Declaration Stream Witness (`[P0-4]`, `[P1-1]`):**
exercises `lkSfDeclLoopSpec (sfCheckDeclHooksInSpec witRo witPsi)` with `check = 1#32` on the
**non-empty 3-declaration stream** `[witDeclAx, witDeclDef, witDeclThm]` containing:
- an `.axDecl` (`axiom A : Sort 0`),
- a **non-`Sort 0/1` `.defnDecl`** (`def D : (∀ x : A, A) := fun x : A => x`, exercising
  `forallE`, `lam`, `bvar`, and `const`), and
- a `.thmDecl` (`theorem T : A := D A`, exercising `app` and `const`),
traversing `sfExprCheckStructuralGenSpec`, `lkEnvRehashSpec` (`cap : 0 → 16`),
`lkEnvInsertCoreSpec`, and `sfEnvUpdateCleanSingleGenSpec` end-to-end on a concrete finite
`Mem 64` 1-page slab heap (`0` hypotheses — `type.isForall == false`)! -/
theorem nv_sfCheckDeclHooksInSpec_stream3_nonempty :
    ∃ (m0 : Mem 64) (H0 : LkHeapMap),
      witStream3.length = 3 ∧
      witStream3 = [witDeclAx, witDeclDef, witDeclThm] ∧
      witExForall ≠ .sort .zero ∧ witExForall ≠ .sort (.succ .zero) ∧
      witExLam ≠ .sort .zero ∧ witExLam ≠ .sort (.succ .zero) ∧
      SfDeclsLiveIn [witSlot 1, witSlot 2, witSlot 3] witStream3 H0 ∧
      (LkLiveHeapInvCore witRt H0 ⋆ lkEnvLiveMem H0 (witSlot 0) {} ⋆
        cell64 (witSt + 16#64) (witSlot 0) ⋆
        array64 witDeclsPtr [witSlot 1, witSlot 2, witSlot 3]) m0 ∧
      lkSfDeclLoopSpec (sfCheckDeclHooksInSpec witRo witPsi) witRt 0#64 witSt witDeclsPtr 0#64
        0 [witSlot 1, witSlot 2, witSlot 3] m0
        (fun (rc, ()) m' =>
          rc = 0#32 →
            ∃ (H' : LkHeapMap) (es ver : BitVec 64) (slots : List LkEnvSlot) (Rf : Mem 64 → Prop),
              LkHeapLe H0 H' ∧ slots.length = 16 ∧ lkEnvCountUsed slots = 3 ∧
              (LkLiveHeapInvCore witRt H' ⋆
               lkEnvFullMem (witSlot 0) es 16#64 3#64 0#64 0#32 0#32 ver 0#64 0#64 ⋆
               lkEnvSlots es slots ⋆ Rf) m') := by
  obtain ⟨m0, hSt0⟩ := wit_m0_exists
  have hReal0 := witH0_realizes_all (LkHeapLe.refl witH0)
  have hEnv0 : witSlot 0 ≠ 0#64 := fun h => by
    have := congrArg BitVec.toNat h
    rw [witSlot_toNat 0 (by decide), show (0#64 : BitVec 64).toNat = 0 from rfl] at this; omega
  have hArr0 : (LkLiveHeapInvCore witRt witH0 ⋆ lkEnvLiveMem witH0 (witSlot 0) {} ⋆
      cell64 (witSt + 16#64) (witSlot 0) ⋆
      array64 witDeclsPtr [witSlot 1, witSlot 2, witSlot 3]) m0 := by
    have hCore := witEnvState_liveHeapCore hSt0
    simp only [↓reduceIte, sep_emp] at hCore
    have hCore2 : (lkEnvFullMem (witSlot 0) 0#64 0#64 0#64 0#64 0#32 0#32 0#64 0#64 0#64 ⋆
        (LkLiveHeapInvCore witRt witH0 ⋆ cell64 (witSt + 16#64) (witSlot 0) ⋆
         array64 witDeclsPtr [witSlot 1, witSlot 2, witSlot 3])) m0 := by fperm hCore
    have hE := sep_mono (P' := lkEnvLiveMem witH0 (witSlot 0) {})
      (fun _ he => ⟨hEnv0, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#32, 0#32, [], rfl, rfl, rfl,
        (fun h => absurd rfl h), (fun _ hm => by cases hm),
        (fun _ _ hf => by simp [LkEnv.find?] at hf),
        (by simp only [↓reduceIte]; unfold lkEnvFullMem at he; fperm he)⟩) hCore2
    fperm hE
  refine ⟨m0, witH0, rfl, rfl, (fun h => by cases h), (fun h => by cases h),
    (fun h => by cases h), (fun h => by cases h), ?_, hArr0, ?_⟩
  · refine ⟨rfl, fun j p d hp hd => ?_⟩
    match j with
    | 0 => simp only [witStream3, List.getElem?_cons_zero, Option.some.injEq] at hp hd
           subst hp; subst hd; exact hReal0.2.2.2.2.2.2.2.2.2.2.2.2.1
    | 1 => simp only [witStream3, List.getElem?_cons_succ, List.getElem?_cons_zero,
             Option.some.injEq] at hp hd
           subst hp; subst hd; exact hReal0.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    | 2 => simp only [witStream3, List.getElem?_cons_succ, List.getElem?_cons_zero,
             Option.some.injEq] at hp hd
           subst hp; subst hd; exact hReal0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    | _ + 3 => simp at hp
  let QFin : Post [i32] := fun (rc, ()) m' => rc = 0#32 →
    ∃ (H' : LkHeapMap) (es ver : BitVec 64) (slots : List LkEnvSlot) (Rf : Mem 64 → Prop),
      LkHeapLe witH0 H' ∧ slots.length = 16 ∧ lkEnvCountUsed slots = 3 ∧
      (LkLiveHeapInvCore witRt H' ⋆
       lkEnvFullMem (witSlot 0) es 16#64 3#64 0#64 0#32 0#32 ver 0#64 0#64 ⋆
       lkEnvSlots es slots ⋆ Rf) m'
  dsimp only [lkSfDeclLoopSpec, TypeChecker.EngineWpState.lkCps]
  refine ⟨⟨_, by have hm := hSt0.2.2.2.2.2.2; simp only [array64] at hm ⊢; fperm hm⟩, ?_⟩
  let Q1 : Post [i32] := fun (rc, ()) m' =>
    if rc ≠ 0#32 then QFin (rc, ()) m' else
      lkSfDeclLoopSpec (sfCheckDeclHooksInSpec witRo witPsi) witRt 0#64 witSt witDeclsPtr 0#64
        1 [witSlot 2, witSlot 3] m' QFin
  change sfCheckDeclHooksInSpec witRo witPsi (witRt, 0#64, witSt, witSlot 1, 1#32, 0#64, ()) m0 Q1
    (fun _ _ _ _ => False)
  refine wit_step_nonind hSt0 (by decide) ⟨0, by decide⟩ (by simp) Q1
    (fun e m' he => by dsimp only [Q1]; rw [ite_eq_left he]; exact fun h => absurd h he)
    fun H1 rg1 lv1 es1 ver1 sl1 m1 _ hSt1 => ?_
  dsimp only [Q1]; rw [ite_eq_right (by decide : ¬ (0#32 : BitVec 32) ≠ 0#32)]
  dsimp only [lkSfDeclLoopSpec, TypeChecker.EngineWpState.lkCps]
  refine ⟨⟨_, by
      have hm := hSt1.2.2.2.2.2.2
      simp only [array64, show BitVec.ofNat 64 (1 * 8) = 8#64 from rfl] at hm ⊢; fperm hm⟩, ?_⟩
  let Q2 : Post [i32] := fun (rc, ()) m' =>
    if rc ≠ 0#32 then QFin (rc, ()) m' else
      lkSfDeclLoopSpec (sfCheckDeclHooksInSpec witRo witPsi) witRt 0#64 witSt witDeclsPtr 0#64
        2 [witSlot 3] m' QFin
  change sfCheckDeclHooksInSpec witRo witPsi (witRt, 0#64, witSt, witSlot 2, 1#32, 0#64, ()) m1 Q2
    (fun _ _ _ _ => False)
  refine wit_step_nonind hSt1 (by decide) ⟨1, by decide⟩
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]; intro h
        unfold witNmD witNmA at h; cases h) Q2
    (fun e m' he => by dsimp only [Q2]; rw [ite_eq_left he]; exact fun h => absurd h he)
    fun H2 rg2 lv2 es2 ver2 sl2 m2 _ hSt2 => ?_
  dsimp only [Q2]; rw [ite_eq_right (by decide : ¬ (0#32 : BitVec 32) ≠ 0#32)]
  dsimp only [lkSfDeclLoopSpec, TypeChecker.EngineWpState.lkCps]
  refine ⟨⟨_, by
      have hm := hSt2.2.2.2.2.2.2
      simp only [array64, BitVec.add_assoc, show BitVec.ofNat 64 (2 * 8) = 16#64 from rfl] at hm ⊢
      fperm hm⟩, ?_⟩
  let Q3 : Post [i32] := fun (rc, ()) m' =>
    if rc ≠ 0#32 then QFin (rc, ()) m' else
      lkSfDeclLoopSpec (sfCheckDeclHooksInSpec witRo witPsi) witRt 0#64 witSt witDeclsPtr 0#64
        3 [] m' QFin
  change sfCheckDeclHooksInSpec witRo witPsi (witRt, 0#64, witSt, witSlot 3, 1#32, 0#64, ()) m2 Q3
    (fun _ _ _ _ => False)
  refine wit_step_nonind hSt2 (by decide) ⟨2, by decide⟩
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h | h)
        · unfold witNmT witNmD at h; cases h
        · unfold witNmT witNmA at h; cases h) Q3
    (fun e m' he => by dsimp only [Q3]; rw [ite_eq_left he]; exact fun h => absurd h he)
    fun H3 rg3 lv3 es3 ver3 sl3 m3 _ hSt3 => ?_
  dsimp only [Q3]; rw [ite_eq_right (by decide : ¬ (0#32 : BitVec 32) ≠ 0#32)]
  intro _
  rcases hSt3.2.2.2.1 with ⟨h0, _, _, _, _⟩ | ⟨_, _, hsl16, _, _, hcnt3, _, _⟩
  · cases h0
  have hCore3 := witEnvState_liveHeapCore hSt3
  rw [ite_eq_right (by decide : (16#64 : BitVec 64) ≠ 0#64)] at hCore3
  exact ⟨H3, es3, ver3, sl3, cell64 (witSt + 16#64) (witSlot 0) ⋆
    array64 witDeclsPtr [witSlot 1, witSlot 2, witSlot 3], hSt3.1, hsl16, hcnt3, by fperm hCore3⟩

/-- **`0`-Hypothesis Positive Real `LkIndHeapZoneFaithful` & `.inductDecl` Witness (`[P0-2]`):**
unites:
1. Concrete real `LkIndHeapZoneFaithful` inhabitation over REAL `c0MheapMallocSpec`,
   `c0MheapFreeSpec`, `lkTcStateInitExtSpec`, and compiled `sfTcStateDestroyRealSpec`
   (ZERO toy mocks, ZERO `SfTcStateFrameOk`, ZERO `ExtraLivePinSafe`!), AND
2. Concrete finite-`Mem 64` positive inhabitation of Round-3 `sfCheckDeclHooksInSpec witRo witPsi`
   on live `.inductDecl` (`witDeclInd`, tag `6`, `check = 1#32`),
with **ZERO** hypotheses (`type.isForall == false`)! -/
theorem nv_inductDecl_freeing_inhabited :
    let addrs : LkTcCallbackAddrs :=
      { checkFn := witChkFn, ensureSortFn := witEsFn, isPropFn := witIpFn,
        isDefEqFn := witDeFn, addIndFn := witAiFn, tcCtx := witSt,
        indWhnfFn := 0#64, indInferFn := 0#64, indCheckFn := 0#64,
        indEnsSortFn := 0#64, indEnsTypeFn := 0#64, indIsDefEqFn := 0#64, indTcCtx := 0#64 }
    let S_addInd : Spec [i64, i64, i64, i64, i64] [i32] := fun _ m Q _ => Q (1#32, ()) m
    let ΨInd : RoState → CodeSpecEnv := fun r a as bs xs m Q X =>
      if h : a = addrs.addIndFn ∧ as = [i64, i64, i64, i64, i64, i64] ∧ bs = [i32] then
        lkSfAdAddInductiveSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec
          (lkSfAdAddInductiveRunSpec r sfTcStateDestroyRealSpec c0MheapFreeSpec S_addInd)
          (h.2.1 ▸ xs) m (h.2.2 ▸ Q) X
      else False
    LkIndHeapZoneFaithful witRt ΨInd witRo addrs S_addInd 0#64 (witSlot 0) (witSlot 4)
      (witSlot 31) ∧
    ∃ (m0 : Mem 64) (H0 : LkHeapMap),
      LiveDeclIn H0 (witSlot 4) witDeclInd ∧
      sfCheckDeclHooksInSpec witRo witPsi (witRt, 0#64, witSt, witSlot 4, 1#32, 0#64, ()) m0
        (fun (rc, ()) m' => rc = 0#32 → ∃ Rf : Mem 64 → Prop,
          (LkLiveHeapInvCore witRt H0 ⋆ lkEnvLiveMem H0 (witSlot 0) {} ⋆ Rf) m')
        (fun _ _ _ _ => False) := by
  intro addrs S_addInd ΨInd
  obtain ⟨m0, hSt0⟩ := wit_m0_exists
  have hReal0 := witH0_realizes_all (LkHeapLe.refl witH0)
  exact ⟨nv_lkIndHeapZoneFaithful_real_inhabited witRt 0#64 (witSlot 0) (witSlot 4) (witSlot 31)
      witRo addrs,
    m0, witH0, hReal0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, wit_step_ind hSt0⟩

end

/-! ## 3. Compile-Time `0`-Hyp (`isForall == false`) & `100%` `#assert_std3` Guards -/

#eval show Lean.CoreM Unit from do
  let env ← Lean.getEnv
  for nm in [``nv_sfCheckDeclHooksInSpec_stream3_nonempty, ``nv_inductDecl_freeing_inhabited] do
    let some info := env.find? nm
      | throwError "missing witness declaration {nm}"
    if info.type.isForall then
      throwError "witness {nm} MUST have 0 hypotheses (isForall = false), got: {info.type}"

#assert_std3 nv_sfCheckDeclHooksInSpec_stream3_nonempty
#assert_std3 nv_inductDecl_freeing_inhabited

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpWitness
