/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignPostLeavesQuotBuild1
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignPostLeavesQuotBuild2
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignPostLeavesQuotCheck
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireIndBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireInd
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireInd2EnvMut
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireIndLast2
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireInd2Builders
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeL1
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpClean
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclLeafTotalSafeBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeBuild
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivProofGateCoreSafeBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeAddDeclBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireInd2Ctors
import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Check
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Loop Invariant Alignment — Leaf 4 (`lk_env_add_quot` on `v2HeapInv`)
(`SingleFile/UnivV2LoopAlignPostLeavesQuot`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`**):

- **Leaf 4 (`lk_env_add_quot` on `LkTwoZoneExtInv + v2HeapInv + v2AlignEnvInv`):**
  `v2EnvAddQuotSpec`, `v2EnvAddQuotSpec_mono`, and `sfCanonΓL1_has_v2_env_add_quot` —
  discharges real compiled `lk_env_add_quot` directly in `sfCanonΓL1 lkSfRtLiveMod ro` with
  **ZERO `LkMpzAllocClosedOn` needed on `env`**, preserving `LkHeapLeOn (HeapReach H (rcSupp
  rest)) H H'`, `v2AlignEnvInv`, `v2HeapInv`, `v2EnvExtSplit`, `LkMpzAllocClosedOn`, and
  `v2AlignTcInv` across all success, early-exit, OOM, and rollback paths!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignPostLeavesQuot

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Name Core.Level Core.Expr Core.Abstract Core.Spec Core.ProofsTwoZone
open Env.Decl Env.Quot Env.Std3CleanCacheC0 Env.Std3CleanCacheWp Env.Spec
open Env.Environment Env.ProofsEnv Env.ProofsDecl Env.ProofsEnvMut
open Kernel Wp FullWpCanon FullWpL1Env
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeBridgeWpBase
open UnivArenaDriverWpBase UnivArenaTotalSafetyWpBase
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeEnvBase
open UnivDeclStepTotalSafeAddDeclBase (sfCanonΓL1_has_quot_err_of_env_rc)
open UnivAddDeclCoreWpBase (LkEnvCleanBitDelta)
open UnivTcCicEnvWpBase (liveCtor_sep lkEnvFindSlot_some_props)
open UnivTcDefEqDeltaWpBase (LkLiveObjAtH)
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv lkDecExtCoreSpec)
open UnivTcWhnfDeepWpBase (rcAdd1 rcSupp heapReach_mono_root)
open UnivArenaSnapWpClean (sfEnvIsEntryCleanLiveRoSpec
  sfEnvSetEntryCleanLiveSpec sfCanonΓL1_has_env_is_entry_clean_liveRo
  sfCanonΓL1_has_env_set_entry_clean_live)
open UnivProofGateCoreSafeBase (sfCanonΓL1_has_expr_eqv_heap_safe)
open UnivAddDeclLeafTotalSafeBase (list_sublist_of_filter_eq_lt lkQuotAll_sub_rtCoreEnv_lt)
open FullWpL1Check (lkCore_sub_of_parts)
open UnivLeafQuotSafeBase (sfCanonΓL1_has_env_is_quot_init sfCanonΓL1_has_env_mark_quot_init
  sfCanonΓL1_has_cinfo_is_induct sfCanonΓL1_has_cinfo_val sfCanonΓL1_has_induct_val_ctors
  sfCanonΓL1_has_list_length)
open UnivV2SimpleIndSafeState (v2HeapInv v2HeapInv_weaken v2HeapInv_add_scalar
  v2HeapInv_inc v2HeapInv_dec)
open UnivV2SimpleIndSafeSpecs (v2EnvExtSplit v2EnvExtSplit_of_add v2EnvExtSplit_to_extFramed
  v2EnvAddConstSpec v2EnvEraseSpec v2EnvContainsSpec v2EnvFindRtSpec v2ExprEqvSpec
  v2LevelMkParamSpec v2ListConsSpec)
open UnivV2CapstoneWireIndBase (v2_exprEqv_of_heap)
open UnivV2CapstoneWireInd (v2_envContains_of_local v2_envFindRt_of_local)
open UnivV2CapstoneWireInd2Builders (sfCanonΓL1_has_v2_level_mk_param)
open UnivV2CapstoneWireInd2EnvMut (sfCanonΓL1_has_v2_env_erase)
open UnivV2CapstoneWireIndLast2 (v2_envAddConst_of_compiled)
open UnivV2LoopInvAlignState (v2AlignEnvInv v2AlignEnvInv_mono)
open UnivV2LoopAlignPostLeavesBase (sfCanonΓL1_has_dec_extCore)
open UnivV2LoopAlignPostLeavesQuotBuild1 UnivV2LoopAlignPostLeavesQuotBuild2
open UnivV2LoopAlignPostLeavesQuotCheck
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext

attribute [local irreducible] sfCanonΓL1

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2LoopAlignPostLeavesQuot leaked arch imports: {arch.toList}"

/-! ## 0. Leaf 4 Public Spec (`v2EnvAddQuotSpec`) & Clean/Env Helpers -/

public section

/-- **Leaf 4 (`lk_env_add_quot`) on Post-Decode `LkTwoZoneExtInv + v2HeapInv + v2AlignEnvInv`:**
ZERO `LkMpzAllocClosedOn` needed on `env`! Preserves `LkHeapLeOn (HeapReach H (rcSupp rest)) H H'`,
`v2AlignEnvInv`, `v2HeapInv`, `v2EnvExtSplit`, `LkMpzAllocClosedOn`, and `v2AlignTcInv` across
all idempotent, error, OOM, rollback, and 4-constant-install paths! -/
@[expose] def v2EnvAddQuotSpec : Spec [i64, i64, i64] [i32] :=
  fun (rt, _pool, envRaw, ()) m Q _ =>
    if rt = 0#64 ∨ envRaw = 0#64 then Q (13#32, ()) m
    else
      ∃ (H : LkHeapMap) (ext : AllocMap) (rest : Bag) (envD : LkDecodeEnvData) (F : Mem 64 → Prop),
        v2AlignEnvInv (H, ext) envRaw envD ∧
        v2HeapInv H (bagAdd envD.bag rest) ∧
        v2EnvExtSplit ext envRaw envD F ∧
        (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ envD.mem (H, ext) envRaw ⋆ F) m ∧
        ∀ (rc : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap) (envD' : LkDecodeEnvData)
          (m' : Mem 64),
          LkHeapLeOn (HeapReach H (rcSupp rest)) H H' →
          (∀ q c, (q = envRaw ∨ ∀ mF, F mF → q ∈ mF) → ext q = some c → ext' q = some c) →
          (∀ q c, ext' q = some c →
            (envD'.es ≠ 0#64 ∧ q = envD'.es) ∨
            ((envD.es ≠ 0#64 → q ≠ envD.es) ∧ ext q = some c)) →
          v2EnvExtSplit ext' envRaw envD' F →
          v2AlignEnvInv (H', ext') envRaw envD' →
          v2HeapInv H' (bagAdd envD'.bag rest) →
          (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆ envD'.mem (H', ext') envRaw ⋆ F) m' →
          Q (rc, ()) m'

theorem v2EnvAddQuotSpec_mono : Env.QuotProofs.SpecMono v2EnvAddQuotSpec := by
  rintro ⟨rt, pool, envRaw, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  dsimp only [v2EnvAddQuotSpec] at h ⊢
  by_cases h0 : rt = 0#64 ∨ envRaw = 0#64
  · rw [ite_eq_left h0] at h ⊢; exact hi _ _ h
  · rw [ite_eq_right h0] at h ⊢
    rcases h with ⟨H, ext, rest, envD, F, h1, h2, h3, h4, h5⟩
    exact ⟨H, ext, rest, envD, F, h1, h2, h3, h4,
      fun rc H' ext' envD' m' a b c d e f g => hi _ _ (h5 rc H' ext' envD' m' a b c d e f g)⟩

end

private def q4_envEraseOptSpec : Spec [i64, i64, i64, i64] [i32] :=
  fun (rt, pool, env, nm, ()) m Q X =>
    if nm = 0#64 then Q (0#32, ()) m else v2EnvEraseSpec (rt, pool, env, nm, ()) m Q X

private theorem q4_has_env_erase_opt (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_env_erase" q4_envEraseOptSpec := by
  rintro ⟨rt, pool, env, nm, ⟨⟩⟩ m Q X h
  dsimp only [q4_envEraseOptSpec] at h
  by_cases h0 : nm = 0#64
  · rw [ite_eq_left h0] at h; subst h0
    refine sfCanonΓL1_has_env_erase_ext ro hnd (rt, pool, env, 0#64, ()) m Q X ?_
    dsimp only [lkEnvEraseExtSpec]; rw [ite_eq_left (Or.inr rfl)]; exact h
  · rw [ite_eq_right h0] at h
    exact sfCanonΓL1_has_v2_env_erase ro hnd (rt, pool, env, nm, ()) m Q X h

private def q4_leanEnvAddQuotSpec : Spec [i64, i64, i64] [.bool, i32] :=
  fun (rt, _pool, envRaw, ()) m Q _ =>
    if rt = 0#64 ∨ envRaw = 0#64 then Q (false, 13#32, ()) m
    else
      ∃ (H : LkHeapMap) (ext : AllocMap) (rest : Bag) (envD : LkDecodeEnvData) (F : Mem 64 → Prop),
        v2AlignEnvInv (H, ext) envRaw envD ∧ v2HeapInv H (bagAdd envD.bag rest) ∧
        v2EnvExtSplit ext envRaw envD F ∧
        (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ envD.mem (H, ext) envRaw ⋆ F) m ∧
        ∀ (ok : Bool) (err : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap)
          (envD' : LkDecodeEnvData) (m' : Mem 64),
          LkHeapLeOn (HeapReach H (rcSupp rest)) H H' →
          (∀ q c, (q = envRaw ∨ ∀ mF, F mF → q ∈ mF) → ext q = some c → ext' q = some c) →
          (∀ q c, ext' q = some c →
            (envD'.es ≠ 0#64 ∧ q = envD'.es) ∨
            ((envD.es ≠ 0#64 → q ≠ envD.es) ∧ ext q = some c)) →
          v2EnvExtSplit ext' envRaw envD' F → v2AlignEnvInv (H', ext') envRaw envD' →
          v2HeapInv H' (bagAdd envD'.bag rest) →
          (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆ envD'.mem (H', ext') envRaw ⋆ F) m' →
          Q (ok, err, ()) m'

private theorem q4_dec_list_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    {rt envRaw : BitVec 64} {ext : AllocMap} {rest : Bag} {envD : LkDecodeEnvData}
    {F : Mem 64 → Prop} :
    ∀ (os : List (BitVec 64)) {H : LkHeapMap} {m : Mem 64} {k : Expr Val Cont rs},
      v2AlignEnvInv (H, ext) envRaw envD →
      v2HeapInv H (UnivAlgExprWpBase.rcAddList (bagAdd envD.bag rest) os) →
      v2EnvExtSplit ext envRaw envD F →
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ envD.mem (H, ext) envRaw ⋆ F) m →
      (∀ H' m', LkHeapLeOn (HeapReach H (rcSupp (bagAdd envD.bag rest))) H H' →
        v2AlignEnvInv (H', ext) envRaw envD → v2HeapInv H' (bagAdd envD.bag rest) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ envD.mem (H', ext) envRaw ⋆ F) m' →
        wp Γ Q X k m') →
      wp Γ Q X (os.foldr (fun o acc => .call (as := [i64, i64]) (bs := [i32]) "lk_dec"
        (.var rt, .var o, ()) fun _ => acc) k) m
  | [], H, m, _, hEnv, hInv, _, hm, hk =>
    hk H m (LkHeapLeOn.refl _ H) hEnv (by simpa [UnivAlgExprWpBase.rcAddList] using hInv) hm
  | o :: os, H, m, k, hEnv, hInv, hSp, hm, hk => by
    simp only [List.foldr_cons]
    rw [UnivAlgExprWpBase.rcAddList_cons] at hInv
    apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
    have hFr := v2EnvExtSplit_to_extFramed (H := H) hSp
    refine v2HeapInv_dec hFr hInv (by fperm hm) fun _ H1 m1 hle1 _ hInv1 hm1 => ?_
    have hle1B : LkHeapLeOn (HeapReach H (rcSupp (bagAdd envD.bag rest))) H H1 :=
      hle1.anti fun _ hr => q4_reach_mono_rcAddList hr
    have hEnv1 := v2AlignEnvInv_mono (ext' := ext) hEnv hInv1.1.1 (hle1B.anti fun _ hr =>
      q4_reach_mono_addL hr)
    have hm1' : (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆ envD.mem (H1, ext) envRaw ⋆ F)
        m1 := by
      exact q4_tz_envMem_swap hm1
    exact q4_dec_list_wp hDec os hEnv1 hInv1 hSp hm1' fun H2 m2 hle2 hEnv2 hInv2 hm2 =>
      hk H2 m2 (lkHeapLeOn_reach_trans hle1B hle2) hEnv2 hInv2 hm2

private theorem q4_erase_opt_step {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hEr : Γ.Has "lk_env_erase" q4_envEraseOptSpec)
    {rt pool envRaw nm : BitVec 64} {H : LkHeapMap} {ext : AllocMap} {R : Bag}
    {envD : LkDecodeEnvData} {F : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [i32] → Expr Val Cont rs}
    (hEnv : v2AlignEnvInv (H, ext) envRaw envD) (hInv : v2HeapInv H (bagAdd envD.bag R))
    (hSp : v2EnvExtSplit ext envRaw envD F)
    (hnm : nm = 0#64 ∨ ∃ nmV : LkName, LiveNameIn H nm nmV ∧ HeapReach H (rcSupp R) nm)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ envD.mem (H, ext) envRaw ⋆ F) m)
    (hk : ∀ rc H' envD' m', LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      v2EnvExtSplit ext envRaw envD' F → v2AlignEnvInv (H', ext) envRaw envD' →
      v2HeapInv H' (bagAdd envD'.bag R) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ envD'.mem (H', ext) envRaw ⋆ F) m' →
      wp Γ Q X (k (rc, ())) m') :
    wp Γ Q X (.call (as := [i64, i64, i64, i64]) (bs := [i32]) "lk_env_erase"
      (.var rt, .var pool, .var envRaw, .var nm, ()) k) m := by
  apply wp_call_of_spec; apply hEr; dsimp only [vals, Arg.val, q4_envEraseOptSpec]
  rcases hnm with rfl | ⟨nmV, hnmV, hRnm⟩
  · rw [ite_eq_left rfl]; exact hk 0#32 H envD m (LkHeapLeOn.refl _ H) hSp hEnv hInv hm
  · have hnmNe : nm ≠ 0#64 := by
      cases nmV with
      | anonymous => rw [hnmV]; decide
      | str _ _ | num _ _ => rcases hnmV with ⟨_, _, hc, _⟩; exact hc.1
    rw [ite_eq_right hnmNe]
    exact ⟨H, ext, R, nmV, envD, F, hEnv.1, hEnv.2, hnmV, hRnm, hInv,
      v2EnvExtSplit_to_extFramed hSp, hm, fun rc H' envD' m' hle _ hesEq hE1 hE2 hInv' _ hm' =>
        hk rc H' envD' m' hle (by
          intro q c hq; rcases hSp q c hq with h1 | h2 | h3
          · exact Or.inl h1
          · exact Or.inr (Or.inl (hesEq ▸ h2))
          · exact Or.inr (Or.inr h3)) ⟨hE1, hE2⟩ hInv' hm'⟩

private def q4_decListCps (rt : BitVec 64) : List (BitVec 64) → Post [] → Mem 64 → Prop
  | [], Q, m => Q () m
  | o :: os, Q, m => Env.QuotProofs.lkCps lkDecExtCoreSpec (rt, o, ())
      (fun _ m1 => q4_decListCps rt os Q m1) m

private def q4_rbUnwindCps (rt pool env n2 n1 n0 : BitVec 64) (os : List (BitVec 64))
    (Q : Post []) (m : Mem 64) : Prop :=
  Env.QuotProofs.lkCps q4_envEraseOptSpec (rt, pool, env, n2, ()) (fun _ =>
  Env.QuotProofs.lkCps q4_envEraseOptSpec (rt, pool, env, n1, ()) (fun _ =>
  Env.QuotProofs.lkCps q4_envEraseOptSpec (rt, pool, env, n0, ()) (fun _ =>
    q4_decListCps rt os Q))) m

private def q4_leanEnvAddQuotCpsSpec : Spec [i64, i64, i64] [.bool, i32] :=
  fun (rt, pool, env, ()) m Q _ =>
    let errQ (e : BitVec 32) (m' : Mem 64) : Prop := Q (false, e, ()) m'
    let decErr (os : List (BitVec 64)) (e : BitVec 32) (m' : Mem 64) : Prop :=
      q4_decListCps rt os (fun () m'' => Q (false, e, ()) m'') m'
    let rbErr (n2 n1 n0 : BitVec 64) (os : List (BitVec 64)) (e : BitVec 32) (m' : Mem 64) :
        Prop := q4_rbUnwindCps rt pool env n2 n1 n0 os (fun () m'' => Q (false, e, ()) m'') m'
    if rt = 0#64 ∨ env = 0#64 then Q (false, 13#32, ()) m
    else Env.QuotProofs.lkCps lkSfEnvIsQuotInitSpec (env, ()) (fun (qi, ()) m1 =>
    if qi ≠ 0#32 then Q (true, 0#32, ()) m1
    else Env.QuotProofs.lkExpVoidCps q4_checkEqTypeSpec (rt, pool, env, ()) errQ
    (Env.QuotProofs.lkExpValCps q4_quotMkNameExpSpec (rt, 1#64, 0x00040004746F7551#64, ())
      errQ fun nmQ =>
    Env.QuotProofs.lkExpValCps q4_quotMkNameExpSpec (rt, nmQ, 0x0002000200006B6D#64, ())
      (decErr [nmQ]) fun nmMk =>
    Env.QuotProofs.lkExpValCps q4_quotMkNameExpSpec (rt, nmQ, 0x000400047466696C#64, ())
      (decErr [nmMk, nmQ]) fun nmL =>
    Env.QuotProofs.lkExpValCps q4_quotMkNameExpSpec (rt, nmQ, 0x0003000300646E69#64, ())
      (decErr [nmL, nmMk, nmQ]) fun nmI =>
    let nms4 := [nmI, nmL, nmMk, nmQ]
    Env.QuotProofs.lkExpVoidCps q4_quotCheckFreshSpec (rt, pool, env, nmQ, ()) (decErr nms4)
    (Env.QuotProofs.lkExpVoidCps q4_quotCheckFreshSpec (rt, pool, env, nmMk, ()) (decErr nms4)
    (Env.QuotProofs.lkExpVoidCps q4_quotCheckFreshSpec (rt, pool, env, nmL, ()) (decErr nms4)
    (Env.QuotProofs.lkExpVoidCps q4_quotCheckFreshSpec (rt, pool, env, nmI, ()) (decErr nms4)
    (Env.QuotProofs.lkExpValCps q4_quotMkNameExpSpec (rt, 1#64, 0x0002000200007145#64, ())
      (decErr nms4) fun nmEq =>
    Env.QuotProofs.lkExpValCps q4_quotMkNameExpSpec (rt, 1#64, 0x0001000100000075#64, ())
      (decErr (nmEq :: nms4)) fun nmU =>
    Env.QuotProofs.lkExpValCps q4_quotMkNameExpSpec (rt, 1#64, 0x0001000100000076#64, ())
      (decErr (nmU :: nmEq :: nms4)) fun nmV =>
    let nms7 := nmV :: nmU :: nmEq :: nms4
    Env.QuotProofs.lkCps lkIncSpec (nmU, ()) (fun () =>
    Env.QuotProofs.lkCps v2LevelMkParamSpec (rt, nmU, ()) (fun (lvlU, ()) m14 =>
    if lvlU = 0#64 then decErr nms7 15#32 m14
    else Env.QuotProofs.lkCps lkIncSpec (nmV, ()) (fun () =>
    Env.QuotProofs.lkCps v2LevelMkParamSpec (rt, nmV, ()) (fun (lvlV, ()) m15 =>
    if lvlV = 0#64 then decErr (lvlU :: nms7) 15#32 m15
    else Env.QuotProofs.lkCps lkIncSpec (nmU, ()) (fun () =>
    Env.QuotProofs.lkCps (v2ListConsSpec LiveNameIn) (rt, nmU, 1#64, ()) (fun (lpsU, ()) m16 =>
    if lpsU = 0#64 then decErr (lvlV :: lvlU :: nms7) 15#32 m16
    else Env.QuotProofs.lkCps v2QuotMkLpsUvSpec (rt, nmU, nmV, ()) (fun (lpsUV, ()) m17 =>
    let pre11 := lpsUV :: lpsU :: lvlV :: lvlU :: nms7
    if lpsUV = 0#64 then decErr (lpsU :: lvlV :: lvlU :: nms7) 15#32 m17
    else Env.QuotProofs.lkCps v2QuotMkTypeSpec (rt, lvlU, ()) (fun (tQ, ()) =>
    Env.QuotProofs.lkExpValCps q4_quotMkCinfoExpSpec (rt, nmQ, lpsU, tQ, 0#32, ())
      (decErr pre11) fun ciQ =>
    Env.QuotProofs.lkCps v2QuotMkConst1Spec (rt, nmQ, lvlU, ()) (fun (tMk, ()) =>
    Env.QuotProofs.lkExpValCps q4_quotMkCinfoExpSpec (rt, nmMk, lpsU, tMk, 1#32, ())
      (decErr (ciQ :: pre11)) fun ciMk =>
    Env.QuotProofs.lkCps v2QuotMkLiftTypeSpec (rt, nmEq, nmQ, lvlU, lvlV, ()) (fun (tL, ()) =>
    Env.QuotProofs.lkExpValCps q4_quotMkCinfoExpSpec (rt, nmL, lpsUV, tL, 2#32, ())
      (decErr (ciMk :: ciQ :: pre11)) fun ciL =>
    Env.QuotProofs.lkCps v2QuotMkIndTypeSpec (rt, nmQ, nmMk, lvlU, ()) (fun (tI, ()) =>
    Env.QuotProofs.lkExpValCps q4_quotMkCinfoExpSpec (rt, nmI, lpsU, tI, 3#32, ())
      (decErr (ciL :: ciMk :: ciQ :: pre11)) fun ciI =>
    let all15 := ciI :: ciL :: ciMk :: ciQ :: pre11
    Env.QuotProofs.lkExpVoidCps q4_quotAddConstSpec (rt, pool, env, ciQ, ())
      (rbErr 0#64 0#64 0#64 all15)
    (Env.QuotProofs.lkExpVoidCps q4_quotAddConstSpec (rt, pool, env, ciMk, ())
      (rbErr 0#64 0#64 nmQ all15)
    (Env.QuotProofs.lkExpVoidCps q4_quotAddConstSpec (rt, pool, env, ciL, ())
      (rbErr 0#64 nmMk nmQ all15)
    (Env.QuotProofs.lkExpVoidCps q4_quotAddConstSpec (rt, pool, env, ciI, ())
      (rbErr nmL nmMk nmQ all15)
    (Env.QuotProofs.lkCps lkEnvMarkQuotInitSpec (env, ()) (fun () =>
      Env.QuotProofs.lkCps sfEnvIsEntryCleanLiveRoSpec (pool, env, nmEq, ()) (fun (ec, ()) mC =>
        let kEnd := q4_rbUnwindCps rt pool env 0#64 0#64 0#64 all15
          (fun () m' => Q (true, 0#32, ()) m')
        if ec ≠ 0#32 then
          Env.QuotProofs.lkCps q4_envMarkQuotClean4Spec (pool, env, nmQ, nmMk, nmL, nmI, ())
            (fun () => kEnd) mC
        else kEnd mC)))))))))) m17) m16)) m15)) m14))))))) m1) m

-- Monotonicity lemmas for CPS stepping.
private theorem q4_decM : Env.QuotProofs.SpecMono lkDecExtCoreSpec :=
  fun ⟨_, _, ⟨⟩⟩ _ _ _ _ _ h hi => UnivTcCicEnvWpZoneEx.lkDecExtCoreSpec_mono h hi
private theorem q4_erM : Env.QuotProofs.SpecMono q4_envEraseOptSpec := by
  rintro ⟨rt, pool, env, nm, ⟨⟩⟩ m Q1 Q2 _ _ h hi; dsimp only [q4_envEraseOptSpec] at h ⊢
  by_cases h0 : nm = 0#64
  · rw [ite_eq_left h0] at h ⊢; exact hi _ _ h
  · rw [ite_eq_right h0] at h ⊢
    rcases h with ⟨H, ext, R, nmV, d, F, h1, h2, h3, h4, h5, h6, h7, h8⟩
    exact ⟨H, ext, R, nmV, d, F, h1, h2, h3, h4, h5, h6, h7,
      fun rc H' d' m' a b c d1 e f g h' => hi _ _ (h8 rc H' d' m' a b c d1 e f g h')⟩
private theorem q4_isQM : Env.QuotProofs.SpecMono lkSfEnvIsQuotInitSpec := by
  rintro ⟨env, ⟨⟩⟩ m Q1 Q2 _ _ h hi; dsimp only [lkSfEnvIsQuotInitSpec] at h ⊢
  by_cases h0 : env = 0#64
  · rw [ite_eq_left h0] at h ⊢; exact hi _ _ h
  · rw [ite_eq_right h0] at h ⊢; rcases h with ⟨q, R, hm, hq⟩; exact ⟨q, R, hm, hi _ _ hq⟩
private theorem q4_chkM : Env.QuotProofs.SpecMono q4_checkEqTypeSpec := by
  rintro ⟨rt, pool, env, ⟨⟩⟩ m Q1 Q2 _ _ h hi; dsimp only [q4_checkEqTypeSpec] at h ⊢
  by_cases h0 : rt = 0#64 ∨ env = 0#64
  · rw [ite_eq_left h0] at h ⊢; exact hi _ _ h
  · rw [ite_eq_right h0] at h ⊢
    rcases h with ⟨H, ext, rest, d, F, h1, h2, h3, h4, h5⟩
    exact ⟨H, ext, rest, d, F, h1, h2, h3, h4, fun a b c d1 e f g hm' => hi _ _
      (h5 a b c d1 e f g hm')⟩
private theorem q4_mkNmM : Env.QuotProofs.SpecMono q4_quotMkNameExpSpec := by
  rintro ⟨rt, pre, sp, ⟨⟩⟩ m Q1 Q2 _ _ ⟨H, ext, R, vp, F, h1, h2, h3, h4, h5, h6, h7⟩ hi
  exact ⟨H, ext, R, vp, F, h1, h2, h3, h4, h5, h6, fun a b c d e f g h' hm' => hi _ _
    (h7 a b c d e f g h' hm')⟩
private theorem q4_freshM : Env.QuotProofs.SpecMono q4_quotCheckFreshSpec := by
  rintro ⟨rt, pool, env, nm, ⟨⟩⟩ m Q1 Q2 _ _ ⟨H, ext, R, nv, d, F, h1, h2, h3, h4, h5, h6⟩ hi
  exact ⟨H, ext, R, nv, d, F, h1, h2, h3, h4, h5, fun a b => hi _ _ (h6 a b)⟩
private theorem q4_paramM : Env.QuotProofs.SpecMono v2LevelMkParamSpec := by
  rintro ⟨rt, nm, ⟨⟩⟩ m Q1 Q2 _ _ ⟨H, ext, R, nv, F, h1, h2, h3, h4, h5⟩ hi
  exact ⟨H, ext, R, nv, F, h1, h2, h3, h4, fun a b c d e f g => hi _ _ (h5 a b c d e f g)⟩
private theorem q4_consM : Env.QuotProofs.SpecMono (v2ListConsSpec LiveNameIn) := by
  rintro ⟨rt, hd, tl, ⟨⟩⟩ m Q1 Q2 _ _ ⟨H, ext, R, a, as, F, h1, h2, h3, h4, h5, h6⟩ hi
  exact ⟨H, ext, R, a, as, F, h1, h2, h3, h4, h5, fun r H' m' a' b' c' d' => hi _ _
    (h6 r H' m' a' b' c' d')⟩
private theorem q4_lpsUvM : Env.QuotProofs.SpecMono v2QuotMkLpsUvSpec := by
  rintro ⟨rt, u, v, ⟨⟩⟩ m Q1 Q2 _ _ ⟨H, ext, R, vu, vv, F, h1, h2, h3, h4, h5, h6, h7, h8⟩ hi
  exact ⟨H, ext, R, vu, vv, F, h1, h2, h3, h4, h5, h6, h7, fun r H' m' a b c d => hi _ _
    (h8 r H' m' a b c d)⟩
private theorem q4_mkTyM : Env.QuotProofs.SpecMono v2QuotMkTypeSpec := by
  rintro ⟨rt, u, ⟨⟩⟩ m Q1 Q2 _ _ ⟨H, ext, R, lu, F, h1, h2, h3, h4, h5, h6, h7⟩ hi
  exact ⟨H, ext, R, lu, F, h1, h2, h3, h4, h5, h6, fun r H' m' a b c d => hi _ _
    (h7 r H' m' a b c d)⟩
private theorem q4_mkMkM : Env.QuotProofs.SpecMono v2QuotMkConst1Spec := by
  rintro ⟨rt, nm, u, ⟨⟩⟩ m Q1 Q2 _ _ ⟨H, ext, R, nv, lu, F, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ hi
  exact ⟨H, ext, R, nv, lu, F, h1, h2, h3, h4, h5, h6, h7, h8, fun r H' m' a b c d => hi _ _
    (h9 r H' m' a b c d)⟩
private theorem q4_mkLfM : Env.QuotProofs.SpecMono v2QuotMkLiftTypeSpec := by
  rintro ⟨rt, ne, nq, u, v, ⟨⟩⟩ m Q1 Q2 _ _
    ⟨H, ext, R, ve, vq, lu, lv, F, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ hi
  exact ⟨H, ext, R, ve, vq, lu, lv, F, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
    fun r H' m' a b c d => hi _ _ (h14 r H' m' a b c d)⟩
private theorem q4_mkInM : Env.QuotProofs.SpecMono v2QuotMkIndTypeSpec := by
  rintro ⟨rt, nq, nm, u, ⟨⟩⟩ m Q1 Q2 _ _
    ⟨H, ext, R, vq, vm, lu, F, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ hi
  exact ⟨H, ext, R, vq, vm, lu, F, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
    fun r H' m' a b c d => hi _ _ (h11 r H' m' a b c d)⟩
private theorem q4_mkCiM : Env.QuotProofs.SpecMono q4_quotMkCinfoExpSpec := by
  rintro ⟨rt, nm, lps, ty, k, ⟨⟩⟩ m Q1 Q2 _ _ ⟨H, ext, R, nv, lv, F, h1, h2, h3, h4, h5, h6, h7,
    h8, h9⟩ hi
  exact ⟨H, ext, R, nv, lv, F, h1, h2, h3, h4, h5, h6, h7, h8,
    fun a b c d e f g h' hm' => hi _ _ (h9 a b c d e f g h' hm')⟩
private theorem q4_addCM : Env.QuotProofs.SpecMono q4_quotAddConstSpec := by
  rintro ⟨rt, pool, env, ci, ⟨⟩⟩ m Q1 Q2 _ _ ⟨H, ext, R, qv, d, F, h1, h2, h3, h4, h5, h6, h7,
    h8⟩ hi
  exact ⟨H, ext, R, qv, d, F, h1, h2, h3, h4, h5, h6, h7,
    fun a b c d1 e f g h' i j k l m' => hi _ _ (h8 a b c d1 e f g h' i j k l m')⟩
private theorem q4_isClM : Env.QuotProofs.SpecMono sfEnvIsEntryCleanLiveRoSpec := by
  rintro ⟨pool, env, nm, ⟨⟩⟩ m Q1 Q2 _ _ ⟨rt, H, qn, es, cap, len, tomb, ver, up, qi, tl, sl, h1,
    h2, h3, h4⟩ hi
  exact ⟨rt, H, qn, es, cap, len, tomb, ver, up, qi, tl, sl, h1, h2, h3, fun r => hi _ _ (h4 r)⟩
private theorem q4_mkC4M : Env.QuotProofs.SpecMono q4_envMarkQuotClean4Spec := by
  rintro ⟨pool, env, q, mk, l, i, ⟨⟩⟩ m Q1 Q2 _ _ ⟨rt, H, ext, R, d, n1, n2, n3, n4, F, h1, h2, h3,
    h4, h5, h6, h7, h8⟩ hi
  exact ⟨rt, H, ext, R, d, n1, n2, n3, n4, F, h1, h2, h3, h4, h5, h6, h7, fun d' m' a b c hm' =>
    hi _ _ (h8 d' m' a b c hm')⟩

local macro "q4_step" hFn:ident hM:term:max h:ident : tactic =>
  `(tactic| (refine Env.QuotProofs.wp_call_m $hFn $hM $h ?_; clear $h; rintro _ _ $h))
local macro "q4_bind" hFn:ident hM:term:max h:ident v:ident : tactic =>
  `(tactic| (refine Env.QuotProofs.wp_call_m $hFn $hM $h ?_; clear $h; rintro ⟨$v, ⟨⟩⟩ _ $h))
local macro "q4_unwind" hDec:ident h:ident : tactic =>
  `(tactic| (try dsimp only [q4_decListCps] at $h:ident
             repeat (q4_step $hDec q4_decM $h)
             sym => fsteps))
local macro "q4_rb_unwind" hEr:ident hDec:ident h:ident : tactic =>
  `(tactic| (try dsimp only [q4_rbUnwindCps] at $h:ident
             q4_step $hEr q4_erM $h
             q4_step $hEr q4_erM $h
             q4_step $hEr q4_erM $h
             q4_unwind $hDec $h))
local macro "q4_try_val" hFn:ident hM:term:max hDec:ident h:ident v:ident : tactic =>
  `(tactic| (refine Env.QuotProofs.wp_call_m $hFn $hM $h ?_; clear $h; rintro ⟨ok_, $v, _, ⟨⟩⟩ _ $h;
             cases ok_
             · simp only [↓reduceIte] at $h:ident; sym => fsteps; ftactic => q4_unwind $hDec $h
             simp only [Bool.true_eq_false, ↓reduceIte] at $h:ident))
local macro "q4_try_void" hFn:ident hM:term:max hDec:ident h:ident : tactic =>
  `(tactic| (refine Env.QuotProofs.wp_call_m $hFn $hM $h ?_; clear $h; rintro ⟨ok_, _, ⟨⟩⟩ _ $h;
             cases ok_
             · simp only [↓reduceIte] at $h:ident; sym => fsteps; ftactic => q4_unwind $hDec $h
             simp only [Bool.true_eq_false, ↓reduceIte] at $h:ident))
local macro "q4_try_rb" hFn:ident hM:term:max hEr:ident hDec:ident h:ident : tactic =>
  `(tactic| (refine Env.QuotProofs.wp_call_m $hFn $hM $h ?_; clear $h; rintro ⟨ok_, _, ⟨⟩⟩ _ $h;
             cases ok_
             · simp only [↓reduceIte] at $h:ident
               sym => fsteps; ftactic => q4_rb_unwind $hEr $hDec $h
             simp only [Bool.true_eq_false, ↓reduceIte] at $h:ident))
local macro "q4_chk_eq" v:ident c:term:max hDec:ident h:ident : tactic =>
  `(tactic| (by_cases hc_ : $v = $c
             · rw [ite_eq_left hc_] at $h:ident; subst hc_
               sym => fsteps; ftactic => q4_unwind $hDec $h
             rw [ite_eq_right hc_] at $h:ident))

private theorem q4_lean_env_add_quot_cps_wp (Γ : Env)
    (hInc : Γ.Has "lk_inc" lkIncSpec) (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hCons : Γ.Has "lk_list_cons" (v2ListConsSpec LiveNameIn))
    (hParam : Γ.Has "lk_level_mk_param" v2LevelMkParamSpec)
    (hIsQ : Γ.Has "lk_env_is_quot_init" lkSfEnvIsQuotInitSpec)
    (hMarkQ : Γ.Has "lk_env_mark_quot_init" lkEnvMarkQuotInitSpec)
    (hIsClean : Γ.Has "lk_env_is_entry_clean" sfEnvIsEntryCleanLiveRoSpec)
    (hMkQ4 : Γ.Has "lk_env_mark_quot_clean4" q4_envMarkQuotClean4Spec)
    (hErase : Γ.Has "lk_env_erase" q4_envEraseOptSpec)
    (hLpsUV : Γ.Has "lk_quot_mk_lps_uv" v2QuotMkLpsUvSpec)
    (hMkTy : Γ.Has "lk_quot_mk_type" v2QuotMkTypeSpec)
    (hMkMk : Γ.Has "lk_quot_mk_mk_type" v2QuotMkConst1Spec)
    (hMkLift : Γ.Has "lk_quot_mk_lift_type" v2QuotMkLiftTypeSpec)
    (hMkInd : Γ.Has "lk_quot_mk_ind_type" v2QuotMkIndTypeSpec)
    (hFresh : Γ.Has "lean__quot_check_fresh" q4_quotCheckFreshSpec)
    (hAddE : Γ.Has "lean__quot_add_const" q4_quotAddConstSpec)
    (hMkNmE : Γ.Has "lean__quot_mk_name_exp" q4_quotMkNameExpSpec)
    (hMkCiE : Γ.Has "lean__quot_mk_cinfo_exp" q4_quotMkCinfoExpSpec)
    (hChk : Γ.Has "lean__check_eq_type" q4_checkEqTypeSpec) :
    ∀ xs m Q X, q4_leanEnvAddQuotCpsSpec xs m Q X →
      Func.wp Γ lean__env_add_quot.body xs m Q X := by
  dsimp [lean__env_add_quot]; rintro ⟨rt, pool, env, ⟨⟩⟩ m Q X h
  unfold Func.wp lean__env_add_quot_body; dsimp only [q4_leanEnvAddQuotCpsSpec] at h
  by_cases hb : rt = 0#64 ∨ env = 0#64
  · rw [ite_eq_left hb] at h; rcases hb with rfl | rfl
    · sym => fsteps
    · by_cases hr0 : rt = 0#64; · subst hr0; sym => fsteps
      sym => fsteps
  rw [ite_eq_right hb] at h
  have hr0 : rt ≠ 0#64 := fun hx => hb (Or.inl hx)
  have he0 : env ≠ 0#64 := fun hx => hb (Or.inr hx)
  sym => fsteps; ftactic =>
  q4_bind hIsQ q4_isQM h qi
  by_cases hqi : qi ≠ 0#32; · rw [ite_eq_left hqi] at h; sym => fsteps
  rw [ite_eq_right hqi] at h; have hqi0 : qi = 0#32 := Classical.not_not.mp hqi
  subst hqi0; sym => fsteps; ftactic =>
  refine Env.QuotProofs.wp_call_m hChk q4_chkM h ?_; clear h
  rintro ⟨ok, chk, ⟨⟩⟩ _ h
  cases ok; · simp only [↓reduceIte] at h; sym => fsteps
  simp only [Bool.true_eq_false, ↓reduceIte] at h; clear hIsQ hChk; sym => fsteps; ftactic =>
  refine Env.QuotProofs.wp_call_m hMkNmE q4_mkNmM h ?_; clear h
  rintro ⟨ok1, nmQ, e1, ⟨⟩⟩ _ h
  cases ok1; · simp only [↓reduceIte] at h; sym => fsteps
  simp only [Bool.true_eq_false, ↓reduceIte] at h; sym => fsteps; ftactic =>
  q4_try_val hMkNmE q4_mkNmM hDec h nmMk; sym => fsteps; ftactic =>
  q4_try_val hMkNmE q4_mkNmM hDec h nmL; sym => fsteps; ftactic =>
  q4_try_val hMkNmE q4_mkNmM hDec h nmI; sym => fsteps; ftactic =>
  q4_try_void hFresh q4_freshM hDec h; sym => fsteps; ftactic =>
  q4_try_void hFresh q4_freshM hDec h; sym => fsteps; ftactic =>
  q4_try_void hFresh q4_freshM hDec h; sym => fsteps; ftactic =>
  q4_try_void hFresh q4_freshM hDec h; clear hFresh; sym => fsteps; ftactic =>
  q4_try_val hMkNmE q4_mkNmM hDec h nmEq; sym => fsteps; ftactic =>
  q4_try_val hMkNmE q4_mkNmM hDec h nmU; sym => fsteps; ftactic =>
  q4_try_val hMkNmE q4_mkNmM hDec h nmV; clear hMkNmE
  sym => fsteps; ftactic =>
  q4_step hInc Env.QuotProofs.lkIncSpec_mono h; q4_bind hParam q4_paramM h lvlU
  q4_chk_eq lvlU 0#64 hDec h; sym => fsteps; ftactic =>
  q4_step hInc Env.QuotProofs.lkIncSpec_mono h; q4_bind hParam q4_paramM h lvlV
  q4_chk_eq lvlV 0#64 hDec h; sym => fsteps; ftactic =>
  q4_step hInc Env.QuotProofs.lkIncSpec_mono h; q4_bind hCons q4_consM h lpsU
  q4_chk_eq lpsU 0#64 hDec h; sym => fsteps; ftactic =>
  q4_bind hLpsUV q4_lpsUvM h lpsUV
  q4_chk_eq lpsUV 0#64 hDec h; clear hInc hParam hCons hLpsUV; sym => fsteps; ftactic =>
  q4_step hMkTy q4_mkTyM h
  q4_try_val hMkCiE q4_mkCiM hDec h ciQ; sym => fsteps; ftactic =>
  q4_step hMkMk q4_mkMkM h
  q4_try_val hMkCiE q4_mkCiM hDec h ciMk; sym => fsteps; ftactic =>
  q4_step hMkLift q4_mkLfM h
  q4_try_val hMkCiE q4_mkCiM hDec h ciL; sym => fsteps; ftactic =>
  q4_step hMkInd q4_mkInM h
  q4_try_val hMkCiE q4_mkCiM hDec h ciI
  clear hMkTy hMkMk hMkLift hMkInd hMkCiE; sym => fsteps; ftactic =>
  q4_try_rb hAddE q4_addCM hErase hDec h; sym => fsteps; ftactic =>
  q4_try_rb hAddE q4_addCM hErase hDec h; sym => fsteps; ftactic =>
  q4_try_rb hAddE q4_addCM hErase hDec h; sym => fsteps; ftactic =>
  q4_try_rb hAddE q4_addCM hErase hDec h; sym => fsteps; ftactic =>
  q4_step hMarkQ Env.QuotProofs.lkEnvMarkQuotInitSpec_mono h
  sym => fsteps_nogrp; ftactic =>
    rintro ⟨_Jc, ⟨⟩⟩ ⟨hJc, _⟩; dsimp only [Blocks.get] at hJc
    q4_bind hIsClean q4_isClM h ec
    by_cases hec : ec ≠ 0#32
    · rw [ite_eq_left hec] at h; sym => fsteps; ftactic =>
        q4_step hMkQ4 q4_mkC4M h
        apply hJc; q4_rb_unwind hErase hDec h
    · rw [ite_eq_right hec] at h; have hec0 : ec = 0#32 := Classical.not_not.mp hec; subst hec0
      sym => fsteps; ftactic => q4_rb_unwind hErase hDec h

-- Clean state bundle for `q4_leanEnvAddQuot_to_cps`.
private def q4_St (rt envRaw : BitVec 64) (H0 : LkHeapMap) (ext0 : AllocMap) (es0 : BitVec 64)
    (rest : Bag) (F : Mem 64 → Prop) (ls : List (BitVec 64)) (H : LkHeapMap) (ext : AllocMap)
    (d : LkDecodeEnvData) (m : Mem 64) : Prop :=
  LkHeapLeOn (HeapReach H0 (rcSupp rest)) H0 H ∧
  (∀ q c, (q = envRaw ∨ ∀ mF, F mF → q ∈ mF) → ext0 q = some c → ext q = some c) ∧
  (∀ q c, ext q = some c →
    (d.es ≠ 0#64 ∧ q = d.es) ∨ ((es0 ≠ 0#64 → q ≠ es0) ∧ ext0 q = some c)) ∧
  v2EnvExtSplit ext envRaw d F ∧
  v2AlignEnvInv (H, ext) envRaw d ∧
  v2HeapInv H (UnivAlgExprWpBase.rcAddList (bagAdd d.bag rest) ls) ∧
  (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ d.mem (H, ext) envRaw ⋆ F) m

private theorem q4_extNew_refl (ext : AllocMap) (es : BitVec 64) :
    ∀ q c, ext q = some c → (es ≠ 0#64 ∧ q = es) ∨ ((es ≠ 0#64 → q ≠ es) ∧ ext q = some c) :=
  fun q _ hq => by
    by_cases h : es ≠ 0#64 ∧ q = es
    · exact Or.inl h
    · exact Or.inr ⟨fun hne heq => h ⟨hne, heq⟩, hq⟩

private theorem q4_extNew_trans {ext0 ext1 ext2 : AllocMap} {es0 es1 es2 : BitVec 64}
    (h01 : ∀ q c, ext1 q = some c →
      (es1 ≠ 0#64 ∧ q = es1) ∨ ((es0 ≠ 0#64 → q ≠ es0) ∧ ext0 q = some c))
    (h12 : ∀ q c, ext2 q = some c →
      (es2 ≠ 0#64 ∧ q = es2) ∨ ((es1 ≠ 0#64 → q ≠ es1) ∧ ext1 q = some c)) :
    ∀ q c, ext2 q = some c →
      (es2 ≠ 0#64 ∧ q = es2) ∨ ((es0 ≠ 0#64 → q ≠ es0) ∧ ext0 q = some c) :=
  fun q c hq => by
    rcases h12 q c hq with h2 | ⟨hne1, h1⟩
    · exact Or.inl h2
    · rcases h01 q c h1 with ⟨h1ne, rfl⟩ | h0
      · exact absurd rfl (hne1 h1ne)
      · exact Or.inr h0

private theorem q4_decList_cps {rt envRaw : BitVec 64} {H0 : LkHeapMap} {ext0 : AllocMap}
    {es0 : BitVec 64} {rest : Bag} {F : Mem 64 → Prop} {Q : Post []}
    (hDone : ∀ H ext d m, q4_St rt envRaw H0 ext0 es0 rest F [] H ext d m → Q () m) :
    ∀ (ls : List (BitVec 64)) {H ext d m},
      q4_St rt envRaw H0 ext0 es0 rest F ls H ext d m → q4_decListCps rt ls Q m
  | [], _, _, _, _, h => hDone _ _ _ _ h
  | o :: os, H, ext, d, m, ⟨hle0, hF0, hN0, hSp, hEnv, hInv, hm⟩ => by
    dsimp only [q4_decListCps, Env.QuotProofs.lkCps]
    rw [UnivAlgExprWpBase.rcAddList_cons] at hInv
    refine v2HeapInv_dec (v2EnvExtSplit_to_extFramed hSp) hInv (by fperm hm)
      fun _ H1 m1 hle1 _ hInv1 hm1 => ?_
    have hle1B : LkHeapLeOn (HeapReach H (rcSupp (bagAdd d.bag rest))) H H1 :=
      hle1.anti fun _ hr => q4_reach_mono_rcAddList hr
    have hEnv1 := v2AlignEnvInv_mono (ext' := ext) hEnv hInv1.1.1 (hle1B.anti fun _ hr =>
      q4_reach_mono_addL hr)
    have hm1' : (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆ d.mem (H1, ext) envRaw ⋆ F) m1 := by
      exact q4_tz_envMem_swap hm1
    exact q4_decList_cps hDone os
      ⟨lkHeapLeOn_reach_trans hle0 (hle1B.anti fun _ hr => q4_reach_mono_add hr),
       hF0, hN0, hSp, hEnv1, hInv1, hm1'⟩

private theorem q4_mem_reach_rcAddList {H : LkHeapMap} {R : Bag} {ls : List (BitVec 64)}
    {x : BitVec 64} (hx : x ∈ ls) :
    HeapReach H (rcSupp (UnivAlgExprWpBase.rcAddList R ls)) x := by
  induction ls with
  | nil => cases hx
  | cons y ys ih =>
    rw [UnivAlgExprWpBase.rcAddList_cons]
    rcases List.mem_cons.mp hx with rfl | htl
    · exact TwoZoneReach.root (by unfold rcSupp rcAdd1; simp)
    · exact q4_reach_mono_rcAdd1 (ih htl)

private theorem q4_erase_cps {rt pool envRaw nm : BitVec 64} {H0 H : LkHeapMap}
    {ext0 ext : AllocMap} {es0 : BitVec 64} {rest : Bag} {d : LkDecodeEnvData} {F : Mem 64 → Prop}
    {ls : List (BitVec 64)} {m : Mem 64} {Q : Post [i32]}
    (hSt : q4_St rt envRaw H0 ext0 es0 rest F ls H ext d m)
    (hnm : nm = 0#64 ∨ ∃ nmV : LkName, LiveNameIn H nm nmV ∧ nm ∈ ls)
    (hK : ∀ rc H' d' m', LkHeapLeOn (HeapReach H (rcSupp
      (UnivAlgExprWpBase.rcAddList rest ls))) H H' →
      q4_St rt envRaw H0 ext0 es0 rest F ls H' ext d' m' → Q (rc, ()) m') :
    Env.QuotProofs.lkCps q4_envEraseOptSpec (rt, pool, envRaw, nm, ()) Q m := by
  rcases hSt with ⟨hle0, hF0, hN0, hSp, hEnv, hInv, hm⟩
  dsimp only [Env.QuotProofs.lkCps, q4_envEraseOptSpec]
  rcases hnm with rfl | ⟨nmV, hnmV, hmem⟩
  · rw [ite_eq_left rfl]
    exact hK 0#32 H d m (LkHeapLeOn.refl _ H) ⟨hle0, hF0, hN0, hSp, hEnv, hInv, hm⟩
  · have hnmNe : nm ≠ 0#64 := by
      cases nmV with
      | anonymous => rw [hnmV]; decide
      | str _ _ | num _ _ => rcases hnmV with ⟨_, _, hc, _⟩; exact hc.1
    rw [ite_eq_right hnmNe]
    have hInvB : v2HeapInv H (bagAdd d.bag (UnivAlgExprWpBase.rcAddList rest ls)) :=
      v2HeapInv_weaken (fun q => by rw [q4_rcAddList_bagAdd_comm]; exact Nat.le_refl _) hInv
    refine ⟨H, ext, UnivAlgExprWpBase.rcAddList rest ls, nmV, d, F, hEnv.1, hEnv.2, hnmV,
      q4_mem_reach_rcAddList hmem, hInvB, v2EnvExtSplit_to_extFramed hSp, hm,
      fun rc H' d' m' hle _ hesEq hE1 hE2 hInv' _ hm' => ?_⟩
    have hInv'' : v2HeapInv H' (UnivAlgExprWpBase.rcAddList (bagAdd d'.bag rest) ls) :=
      v2HeapInv_weaken (fun q => by rw [q4_rcAddList_bagAdd_comm]; exact Nat.le_refl _) hInv'
    have hSp' : v2EnvExtSplit ext envRaw d' F := fun q c hq => by
      rcases hSp q c hq with h1 | h2 | h3
      · exact Or.inl h1
      · exact Or.inr (Or.inl (hesEq ▸ h2))
      · exact Or.inr (Or.inr h3)
    exact hK rc H' d' m' hle ⟨lkHeapLeOn_reach_trans hle0
      (hle.anti fun _ hr => q4_reach_mono_rcAddList hr),
      hF0, hesEq ▸ hN0, hSp', ⟨hE1, hE2⟩, hInv'', hm'⟩

private theorem q4_rbUnwind_cps {rt pool envRaw n2 n1 n0 : BitVec 64} {H0 H : LkHeapMap}
    {ext0 ext : AllocMap} {es0 : BitVec 64} {rest : Bag} {d : LkDecodeEnvData} {F : Mem 64 → Prop}
    {ls : List (BitVec 64)} {m : Mem 64} {Q : Post []}
    (hSt : q4_St rt envRaw H0 ext0 es0 rest F ls H ext d m)
    (h2 : n2 = 0#64 ∨ ∃ v, LiveNameIn H n2 v ∧ n2 ∈ ls)
    (h1 : n1 = 0#64 ∨ ∃ v, LiveNameIn H n1 v ∧ n1 ∈ ls)
    (h0 : n0 = 0#64 ∨ ∃ v, LiveNameIn H n0 v ∧ n0 ∈ ls)
    (hDone : ∀ H' ext' d' m', q4_St rt envRaw H0 ext0 es0 rest F [] H' ext' d' m' → Q () m') :
    q4_rbUnwindCps rt pool envRaw n2 n1 n0 ls Q m := by
  dsimp only [q4_rbUnwindCps]
  refine q4_erase_cps hSt h2 fun _ H1 d1 m1 hle1 hSt1 => ?_
  have h1' : n1 = 0#64 ∨ ∃ v, LiveNameIn H1 n1 v ∧ n1 ∈ ls :=
    h1.imp id fun ⟨v, hv, hm⟩ => ⟨v, liveNameIn_mono_on hle1 (heapClosed_reach _ _)
      (q4_mem_reach_rcAddList hm) hv, hm⟩
  have h0' : n0 = 0#64 ∨ ∃ v, LiveNameIn H1 n0 v ∧ n0 ∈ ls :=
    h0.imp id fun ⟨v, hv, hm⟩ => ⟨v, liveNameIn_mono_on hle1 (heapClosed_reach _ _)
      (q4_mem_reach_rcAddList hm) hv, hm⟩
  refine q4_erase_cps hSt1 h1' fun _ H2 d2 m2 hle2 hSt2 => ?_
  have h0'' : n0 = 0#64 ∨ ∃ v, LiveNameIn H2 n0 v ∧ n0 ∈ ls :=
    h0'.imp id fun ⟨v, hv, hm⟩ => ⟨v, liveNameIn_mono_on hle2 (heapClosed_reach _ _)
      (q4_mem_reach_rcAddList hm) hv, hm⟩
  exact q4_erase_cps hSt2 h0'' fun _ H3 d3 m3 _ hSt3 => q4_decList_cps hDone ls hSt3

private theorem q4_step_mkCinfo {rt envRaw nm lps ty : BitVec 64} {kind : BitVec 32}
    {vNm : LkName} {vLps : List LkName} {H0 H2 : LkHeapMap} {ext0 ext : AllocMap}
    {es0 : BitVec 64} {rest : Bag} {d : LkDecodeEnvData} {F : Mem 64 → Prop}
    {ls : List (BitVec 64)} {m2 : Mem 64}
    {onErr : BitVec 32 → Mem 64 → Prop} {onOk : BitVec 64 → Mem 64 → Prop}
    (hle1 : LkHeapLeOn (HeapReach H0 (rcSupp rest)) H0 H2)
    (hF0 : ∀ q c, (q = envRaw ∨ ∀ mF, F mF → q ∈ mF) → ext0 q = some c → ext q = some c)
    (hN0 : ∀ q c, ext q = some c →
      (d.es ≠ 0#64 ∧ q = d.es) ∨ ((es0 ≠ 0#64 → q ≠ es0) ∧ ext0 q = some c))
    (hSp : v2EnvExtSplit ext envRaw d F) (hEnv2 : v2AlignEnvInv (H2, ext) envRaw d)
    (hInv2 : v2HeapInv H2 (v2OptAdd (UnivAlgExprWpBase.rcAddList (bagAdd d.bag rest) ls) ty))
    (hm2 : (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext ⋆ d.mem (H2, ext) envRaw ⋆ F) m2)
    (hNm : LiveNameIn H2 nm vNm) (hNmMem : nm ∈ ls)
    (hLps : LiveLpsIn H2 lps vLps) (hLpsMem : lps ∈ ls) (hty : v2OptExpr H2 ty)
    (herr : ∀ err H3 m3, q4_St rt envRaw H0 ext0 es0 rest F ls H3 ext d m3 → onErr err m3)
    (hok : ∀ ci qv H3 m3,
      LkHeapLeOn (HeapReach H2 (rcSupp (UnivAlgExprWpBase.rcAddList
        (bagAdd d.bag rest) ls))) H2 H3 →
      LiveCInfoIn H3 ci (.quotInfo qv) →
      q4_St rt envRaw H0 ext0 es0 rest F (ci :: ls) H3 ext d m3 → onOk ci m3) :
    Env.QuotProofs.lkExpValCps q4_quotMkCinfoExpSpec (rt, nm, lps, ty, kind, ()) onErr onOk m2 := by
  dsimp only [Env.QuotProofs.lkExpValCps, Env.QuotProofs.lkCps, q4_quotMkCinfoExpSpec]
  refine ⟨H2, ext, UnivAlgExprWpBase.rcAddList (bagAdd d.bag rest) ls, vNm, vLps,
    d.mem (H2, ext) envRaw ⋆ F, hInv2, v2EnvExtSplit_to_extFramed hSp, hNm, hLps, hty,
    q4_mem_reach_rcAddList hNmMem, q4_mem_reach_rcAddList hLpsMem, by fperm hm2,
    fun ok ci err H3 m3 hle3 hInv3 hok3 hm3 => ?_⟩
  have hle03 : LkHeapLeOn (HeapReach H0 (rcSupp rest)) H0 H3 :=
    lkHeapLeOn_reach_trans hle1 (hle3.anti fun _ hr =>
      q4_reach_mono_rcAddList (q4_reach_mono_add hr))
  have hEnv3 := v2AlignEnvInv_mono (ext' := ext) hEnv2 hInv3.1.1 (hle3.anti fun _ hr =>
    q4_reach_mono_rcAddList (q4_reach_mono_addL hr))
  have hm3' : (LkTwoZoneExtInv rt H3 LkPersistMap.empty ext ⋆ d.mem (H3, ext) envRaw ⋆ F) m3 := by
    exact q4_tz_envMem_swap hm3
  cases ok with
  | false =>
    simp only [↓reduceIte]; exact herr err H3 m3 ⟨hle03, hF0, hN0, hSp, hEnv3, hInv3, hm3'⟩
  | true =>
    simp only [Bool.true_eq_false, ↓reduceIte]
    obtain ⟨_, qv, hqv⟩ := hok3 rfl
    rw [← UnivAlgExprWpBase.rcAddList_cons] at hInv3
    exact hok ci qv H3 m3 hle3 hqv ⟨hle03, hF0, hN0, hSp, hEnv3, hInv3, hm3'⟩

-- Helper: Phase 2 of `q4_leanEnvAddQuot_to_cps` (build 4 `ConstantInfo.quotInfo`, install +
-- rollback, mark `quotInit` + clean bits, unwind all 15 handles).
private theorem q4_cps_cinfos {rt pool envRaw lpsUV lpsU lvlV lvlU nmV nmU nmEq nmI nmL nmMk nmQ :
    BitVec 64} {vQ vMk vL vI vEq : LkName} {vLvlU vLvlV : LkLevel} {vLpsU vLpsUV : List LkName}
    {H0 H12 : LkHeapMap} {ext0 ext : AllocMap} {es0 : BitVec 64} {rest : Bag} {d : LkDecodeEnvData}
    {F : Mem 64 → Prop} {m12 : Mem 64} {Q : Post [.bool, i32]} (hrt0 : rt ≠ 0#64)
    (hdbU : vLvlU.DepthBounded) (hdbV : vLvlV.DepthBounded)
    (hQ12 : LiveNameIn H12 nmQ vQ) (hMk12 : LiveNameIn H12 nmMk vMk)
    (hL12 : LiveNameIn H12 nmL vL) (hI12 : LiveNameIn H12 nmI vI)
    (hEq12 : LiveNameIn H12 nmEq vEq) (hLu12 : LiveLevelIn H12 lvlU vLvlU)
    (hLv12 : LiveLevelIn H12 lvlV vLvlV) (hLpU12 : LiveLpsIn H12 lpsU vLpsU)
    (hLpUV12 : LiveLpsIn H12 lpsUV vLpsUV)
    (hSt12 : q4_St rt envRaw H0 ext0 es0 rest F
      [lpsUV, lpsU, lvlV, lvlU, nmV, nmU, nmEq, nmI, nmL, nmMk, nmQ] H12 ext d m12)
    (hDone : ∀ (ok : Bool) (err : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap)
        (d' : LkDecodeEnvData) (m' : Mem 64),
      q4_St rt envRaw H0 ext0 es0 rest F [] H' ext' d' m' → Q (ok, err, ()) m') :
    let pre11 := [lpsUV, lpsU, lvlV, lvlU, nmV, nmU, nmEq, nmI, nmL, nmMk, nmQ]
    let decErr (os : List (BitVec 64)) (e : BitVec 32) (m' : Mem 64) : Prop :=
      q4_decListCps rt os (fun () m'' => Q (false, e, ()) m'') m'
    let rbErr (n2 n1 n0 : BitVec 64) (os : List (BitVec 64)) (e : BitVec 32) (m' : Mem 64) :
        Prop := q4_rbUnwindCps rt pool envRaw n2 n1 n0 os (fun () m'' => Q (false, e, ()) m'') m'
    Env.QuotProofs.lkCps v2QuotMkTypeSpec (rt, lvlU, ()) (fun (tQ, ()) =>
    Env.QuotProofs.lkExpValCps q4_quotMkCinfoExpSpec (rt, nmQ, lpsU, tQ, 0#32, ())
      (decErr pre11) fun ciQ =>
    Env.QuotProofs.lkCps v2QuotMkConst1Spec (rt, nmQ, lvlU, ()) (fun (tMk, ()) =>
    Env.QuotProofs.lkExpValCps q4_quotMkCinfoExpSpec (rt, nmMk, lpsU, tMk, 1#32, ())
      (decErr (ciQ :: pre11)) fun ciMk =>
    Env.QuotProofs.lkCps v2QuotMkLiftTypeSpec (rt, nmEq, nmQ, lvlU, lvlV, ()) (fun (tL, ()) =>
    Env.QuotProofs.lkExpValCps q4_quotMkCinfoExpSpec (rt, nmL, lpsUV, tL, 2#32, ())
      (decErr (ciMk :: ciQ :: pre11)) fun ciL =>
    Env.QuotProofs.lkCps v2QuotMkIndTypeSpec (rt, nmQ, nmMk, lvlU, ()) (fun (tI, ()) =>
    Env.QuotProofs.lkExpValCps q4_quotMkCinfoExpSpec (rt, nmI, lpsU, tI, 3#32, ())
      (decErr (ciL :: ciMk :: ciQ :: pre11)) fun ciI =>
    let all15 := ciI :: ciL :: ciMk :: ciQ :: pre11
    Env.QuotProofs.lkExpVoidCps q4_quotAddConstSpec (rt, pool, envRaw, ciQ, ())
      (rbErr 0#64 0#64 0#64 all15)
    (Env.QuotProofs.lkExpVoidCps q4_quotAddConstSpec (rt, pool, envRaw, ciMk, ())
      (rbErr 0#64 0#64 nmQ all15)
    (Env.QuotProofs.lkExpVoidCps q4_quotAddConstSpec (rt, pool, envRaw, ciL, ())
      (rbErr 0#64 nmMk nmQ all15)
    (Env.QuotProofs.lkExpVoidCps q4_quotAddConstSpec (rt, pool, envRaw, ciI, ())
      (rbErr nmL nmMk nmQ all15)
    (Env.QuotProofs.lkCps lkEnvMarkQuotInitSpec (envRaw, ()) (fun () =>
      Env.QuotProofs.lkCps sfEnvIsEntryCleanLiveRoSpec (pool, envRaw, nmEq, ()) (fun (ec, ()) mC =>
        let kEnd := q4_rbUnwindCps rt pool envRaw 0#64 0#64 0#64 all15
          (fun () m' => Q (true, 0#32, ()) m')
        if ec ≠ 0#32 then
          Env.QuotProofs.lkCps q4_envMarkQuotClean4Spec (pool, envRaw, nmQ, nmMk, nmL, nmI, ())
            (fun () => kEnd) mC
        else kEnd mC)))))))))) m12 := by
  let pre11 := [lpsUV, lpsU, lvlV, lvlU, nmV, nmU, nmEq, nmI, nmL, nmMk, nmQ]
  have hDec : ∀ ls e Hx mx, q4_St rt envRaw H0 ext0 es0 rest F ls Hx ext d mx →
      q4_decListCps rt ls (fun () m'' => Q (false, e, ()) m'') mx :=
    fun ls e _ _ h => q4_decList_cps (fun _ _ _ _ h0 => hDone false e _ _ _ _ h0) ls h
  -- Step 1: `tQ` + `ciQ`
  rcases hSt12 with ⟨hle12, hF12, hN12, hSp12, hEnv12, hInv12, hm12⟩
  dsimp only [Env.QuotProofs.lkCps, v2QuotMkTypeSpec]
  refine ⟨H12, ext, UnivAlgExprWpBase.rcAddList (bagAdd d.bag rest) pre11, vLvlU,
    d.mem (H12, ext) envRaw ⋆ F, hInv12, v2EnvExtSplit_to_extFramed hSp12, hLu12, hdbU,
    q4_mem_reach_rcAddList (by simp [pre11]), by fperm hm12,
    fun tQ H12a m12a hle12a hInv12a htQ hm12a => ?_⟩
  have hle0_12a := lkHeapLeOn_reach_trans hle12 (hle12a.anti fun _ hr =>
    q4_reach_mono_rcAddList (q4_reach_mono_add hr))
  have hEnv12a := v2AlignEnvInv_mono (ext' := ext) hEnv12 hInv12a.1.1 (hle12a.anti fun _ hr =>
    q4_reach_mono_rcAddList (q4_reach_mono_addL hr))
  have hm12a' : (LkTwoZoneExtInv rt H12a LkPersistMap.empty ext ⋆ d.mem (H12a, ext) envRaw ⋆ F)
      m12a := by
    exact q4_tz_envMem_swap hm12a
  refine q4_step_mkCinfo hle0_12a hF12 hN12 hSp12 hEnv12a hInv12a hm12a'
    (liveNameIn_mono_on hle12a (heapClosed_reach _ _) (q4_mem_reach_rcAddList
      (by simp [pre11])) hQ12)
    (by simp [pre11])
    (liveLpsIn_mono_on hle12a (heapClosed_reach _ _) (q4_mem_reach_rcAddList
      (by simp [pre11])) hLpU12)
    (by simp [pre11]) htQ (fun e _ _ h => hDec pre11 e _ _ h)
    fun ciQ qvQ H13 m13 hle13 hCiQ hSt13 => ?_
  have hle12_13 := lkHeapLeOn_reach_trans hle12a hle13
  -- Step 2: `tMk` + `ciMk`
  rcases hSt13 with ⟨hle0_13, hF13, hN13, hSp13, hEnv13, hInv13, hm13⟩
  dsimp only [Env.QuotProofs.lkCps, v2QuotMkConst1Spec]
  have hQ13 := liveNameIn_mono_on hle12_13 (heapClosed_reach _ _) (q4_mem_reach_rcAddList
    (by simp [pre11])) hQ12
  have hLu13 := liveLevelIn_mono_on hle12_13 (heapClosed_reach _ _) (q4_mem_reach_rcAddList
    (by simp [pre11])) hLu12
  refine ⟨H13, ext, UnivAlgExprWpBase.rcAddList (bagAdd d.bag rest) (ciQ :: pre11), vQ, vLvlU,
    d.mem (H13, ext) envRaw ⋆ F, hInv13, v2EnvExtSplit_to_extFramed hSp13, hQ13, hLu13, hdbU,
    q4_mem_reach_rcAddList (by simp [pre11]), q4_mem_reach_rcAddList
      (by simp [pre11]), by fperm hm13,
    fun tMk H13a m13a hle13a hInv13a htMk hm13a => ?_⟩
  have hle0_13a := lkHeapLeOn_reach_trans hle0_13 (hle13a.anti fun _ hr =>
    q4_reach_mono_rcAddList (q4_reach_mono_add hr))
  have hEnv13a := v2AlignEnvInv_mono (ext' := ext) hEnv13 hInv13a.1.1 (hle13a.anti fun _ hr =>
    q4_reach_mono_rcAddList (q4_reach_mono_addL hr))
  have hm13a' : (LkTwoZoneExtInv rt H13a LkPersistMap.empty ext ⋆ d.mem (H13a, ext) envRaw ⋆ F)
      m13a := by
    exact q4_tz_envMem_swap hm13a
  have hle12_13a := lkHeapLeOn_reach_trans hle12_13 (hle13a.anti fun _ hr =>
    q4_reach_mono_rcAdd1 hr)
  refine q4_step_mkCinfo hle0_13a hF13 hN13 hSp13 hEnv13a hInv13a hm13a'
    (liveNameIn_mono_on hle12_13a (heapClosed_reach _ _) (q4_mem_reach_rcAddList
      (by simp [pre11])) hMk12)
    (by simp [pre11])
    (liveLpsIn_mono_on hle12_13a (heapClosed_reach _ _) (q4_mem_reach_rcAddList
      (by simp [pre11])) hLpU12)
    (by simp [pre11]) htMk (fun e _ _ h => hDec (ciQ :: pre11) e _ _ h)
    fun ciMk qvMk H14 m14 hle14 hCiMk hSt14 => ?_
  have hle13_14 := lkHeapLeOn_reach_trans hle13a hle14
  have hle12_14 := lkHeapLeOn_reach_trans hle12_13 (hle13_14.anti fun _ hr =>
    q4_reach_mono_rcAdd1 hr)
  -- Step 3: `tL` + `ciL`
  rcases hSt14 with ⟨hle0_14, hF14, hN14, hSp14, hEnv14, hInv14, hm14⟩
  dsimp only [Env.QuotProofs.lkCps, v2QuotMkLiftTypeSpec]
  refine ⟨H14, ext, UnivAlgExprWpBase.rcAddList (bagAdd d.bag rest) (ciMk :: ciQ :: pre11),
    vEq, vQ, vLvlU, vLvlV, d.mem (H14, ext) envRaw ⋆ F, hInv14, v2EnvExtSplit_to_extFramed hSp14,
    liveNameIn_mono_on hle12_14 (heapClosed_reach _ _) (q4_mem_reach_rcAddList
      (by simp [pre11])) hEq12,
    liveNameIn_mono_on hle12_14 (heapClosed_reach _ _) (q4_mem_reach_rcAddList
      (by simp [pre11])) hQ12,
    liveLevelIn_mono_on hle12_14 (heapClosed_reach _ _) (q4_mem_reach_rcAddList
      (by simp [pre11])) hLu12,
    liveLevelIn_mono_on hle12_14 (heapClosed_reach _ _) (q4_mem_reach_rcAddList
      (by simp [pre11])) hLv12,
    hdbU, hdbV,
    q4_mem_reach_rcAddList (by simp [pre11]), q4_mem_reach_rcAddList (by simp [pre11]),
    q4_mem_reach_rcAddList (by simp [pre11]), q4_mem_reach_rcAddList (by simp [pre11]),
    by fperm hm14, fun tL H14a m14a hle14a hInv14a htL hm14a => ?_⟩
  have hle0_14a := lkHeapLeOn_reach_trans hle0_14 (hle14a.anti fun _ hr =>
    q4_reach_mono_rcAddList (q4_reach_mono_add hr))
  have hEnv14a := v2AlignEnvInv_mono (ext' := ext) hEnv14 hInv14a.1.1 (hle14a.anti fun _ hr =>
    q4_reach_mono_rcAddList (q4_reach_mono_addL hr))
  have hm14a' : (LkTwoZoneExtInv rt H14a LkPersistMap.empty ext ⋆ d.mem (H14a, ext) envRaw ⋆ F)
      m14a := by
    exact q4_tz_envMem_swap hm14a
  have hle12_14a := lkHeapLeOn_reach_trans hle12_14
    (hle14a.anti fun _ hr => q4_reach_mono_rcAdd1 (q4_reach_mono_rcAdd1 hr))
  refine q4_step_mkCinfo hle0_14a hF14 hN14 hSp14 hEnv14a hInv14a hm14a'
    (liveNameIn_mono_on hle12_14a (heapClosed_reach _ _) (q4_mem_reach_rcAddList
      (by simp [pre11])) hL12)
    (by simp [pre11])
    (liveLpsIn_mono_on hle12_14a (heapClosed_reach _ _) (q4_mem_reach_rcAddList
      (by simp [pre11])) hLpUV12)
    (by simp [pre11]) htL (fun e _ _ h => hDec (ciMk :: ciQ :: pre11) e _ _ h)
    fun ciL qvL H15 m15 hle15 hCiL hSt15 => ?_
  have hle14_15 := lkHeapLeOn_reach_trans hle14a hle15
  have hle12_15 := lkHeapLeOn_reach_trans hle12_14
    (hle14_15.anti fun _ hr => q4_reach_mono_rcAdd1 (q4_reach_mono_rcAdd1 hr))
  -- Step 4: `tI` + `ciI`
  rcases hSt15 with ⟨hle0_15, hF15, hN15, hSp15, hEnv15, hInv15, hm15⟩
  dsimp only [Env.QuotProofs.lkCps, v2QuotMkIndTypeSpec]
  refine ⟨H15, ext, UnivAlgExprWpBase.rcAddList (bagAdd d.bag rest) (ciL :: ciMk :: ciQ :: pre11),
    vQ, vMk, vLvlU, d.mem (H15, ext) envRaw ⋆ F, hInv15, v2EnvExtSplit_to_extFramed hSp15,
    liveNameIn_mono_on hle12_15 (heapClosed_reach _ _) (q4_mem_reach_rcAddList
      (by simp [pre11])) hQ12,
    liveNameIn_mono_on hle12_15 (heapClosed_reach _ _) (q4_mem_reach_rcAddList
      (by simp [pre11])) hMk12,
    liveLevelIn_mono_on hle12_15 (heapClosed_reach _ _) (q4_mem_reach_rcAddList
      (by simp [pre11])) hLu12,
    hdbU, q4_mem_reach_rcAddList (by simp [pre11]), q4_mem_reach_rcAddList (by simp [pre11]),
    q4_mem_reach_rcAddList (by simp [pre11]), by fperm hm15,
    fun tI H15a m15a hle15a hInv15a htI hm15a => ?_⟩
  have hle0_15a := lkHeapLeOn_reach_trans hle0_15 (hle15a.anti fun _ hr =>
    q4_reach_mono_rcAddList (q4_reach_mono_add hr))
  have hEnv15a := v2AlignEnvInv_mono (ext' := ext) hEnv15 hInv15a.1.1 (hle15a.anti fun _ hr =>
    q4_reach_mono_rcAddList (q4_reach_mono_addL hr))
  have hm15a' : (LkTwoZoneExtInv rt H15a LkPersistMap.empty ext ⋆ d.mem (H15a, ext) envRaw ⋆ F)
      m15a := by
    exact q4_tz_envMem_swap hm15a
  have hle12_15a := lkHeapLeOn_reach_trans hle12_15
    (hle15a.anti fun _ hr => q4_reach_mono_rcAdd1 (q4_reach_mono_rcAdd1 (q4_reach_mono_rcAdd1 hr)))
  refine q4_step_mkCinfo hle0_15a hF15 hN15 hSp15 hEnv15a hInv15a hm15a'
    (liveNameIn_mono_on hle12_15a (heapClosed_reach _ _) (q4_mem_reach_rcAddList
      (by simp [pre11])) hI12)
    (by simp [pre11])
    (liveLpsIn_mono_on hle12_15a (heapClosed_reach _ _) (q4_mem_reach_rcAddList
      (by simp [pre11])) hLpU12)
    (by simp [pre11]) htI (fun e _ _ h => hDec (ciL :: ciMk :: ciQ :: pre11) e _ _ h)
    fun ciI qvI H16 m16 hle16 hCiI hSt16 => ?_
  have hle15_16 := lkHeapLeOn_reach_trans hle15a hle16
  have hle12_16 := lkHeapLeOn_reach_trans hle12_15
    (hle15_16.anti fun _ hr => q4_reach_mono_rcAdd1 (q4_reach_mono_rcAdd1
      (q4_reach_mono_rcAdd1 hr)))
  let all15 := ciI :: ciL :: ciMk :: ciQ :: pre11
  have hCiQ16 : LiveCInfoIn H16 ciQ (.quotInfo qvQ) :=
    liveCInfoIn_mono_on (lkHeapLeOn_reach_trans hle13_14 (lkHeapLeOn_reach_trans
      (hle14_15.anti fun _ hr => q4_reach_mono_rcAdd1 hr)
      (hle15_16.anti fun _ hr => q4_reach_mono_rcAdd1 (q4_reach_mono_rcAdd1 hr))))
      (heapClosed_reach _ _) (q4_mem_reach_rcAddList (by simp [pre11])) hCiQ
  have hCiMk16 : LiveCInfoIn H16 ciMk (.quotInfo qvMk) :=
    liveCInfoIn_mono_on (lkHeapLeOn_reach_trans hle14_15
      (hle15_16.anti fun _ hr => q4_reach_mono_rcAdd1 hr))
      (heapClosed_reach _ _) (q4_mem_reach_rcAddList (by simp [pre11])) hCiMk
  have hCiL16 : LiveCInfoIn H16 ciL (.quotInfo qvL) :=
    liveCInfoIn_mono_on hle15_16 (heapClosed_reach _ _) (q4_mem_reach_rcAddList
      (by simp [pre11])) hCiL
  have hQ16 := liveNameIn_mono_on hle12_16 (heapClosed_reach _ _) (q4_mem_reach_rcAddList
    (by simp [pre11])) hQ12
  have hMk16 := liveNameIn_mono_on hle12_16 (heapClosed_reach _ _) (q4_mem_reach_rcAddList
    (by simp [pre11])) hMk12
  have hL16 := liveNameIn_mono_on hle12_16 (heapClosed_reach _ _) (q4_mem_reach_rcAddList
    (by simp [pre11])) hL12
  have hI16 := liveNameIn_mono_on hle12_16 (heapClosed_reach _ _) (q4_mem_reach_rcAddList
    (by simp [pre11])) hI12
  have hEq16 := liveNameIn_mono_on hle12_16 (heapClosed_reach _ _) (q4_mem_reach_rcAddList
    (by simp [pre11])) hEq12
  -- Helper for each of the 4 `quot_add_const` steps!
  have hAddStep : ∀ {Hx extx dx mx ci qv} {onE : BitVec 32 → Mem 64 → Prop} {onO : Mem 64 → Prop},
      q4_St rt envRaw H0 ext0 es0 rest F all15 Hx extx dx mx →
      LiveCInfoIn Hx ci (.quotInfo qv) → ci ∈ all15 →
      (∀ e Hy exty dy my, Hx ⊆_heap Hy →
        q4_St rt envRaw H0 ext0 es0 rest F all15 Hy exty dy my → onE e my) →
      (∀ Hy exty dy my, Hx ⊆_heap Hy →
        q4_St rt envRaw H0 ext0 es0 rest F all15 Hy exty dy my → onO my) →
      Env.QuotProofs.lkExpVoidCps q4_quotAddConstSpec (rt, pool, envRaw, ci, ()) onE onO mx := by
    intro Hx extx dx mx ci qv onE onO ⟨hleX, hFX, hNX, hSpX, hEnvX, hInvX, hmX⟩ hCiX hMemX hE hO
    dsimp only [Env.QuotProofs.lkExpVoidCps, Env.QuotProofs.lkCps, q4_quotAddConstSpec]
    have hInvB : v2HeapInv Hx (bagAdd dx.bag (UnivAlgExprWpBase.rcAddList rest all15)) :=
      v2HeapInv_weaken (fun q => by rw [q4_rcAddList_bagAdd_comm]; exact Nat.le_refl _) hInvX
    refine ⟨Hx, extx, UnivAlgExprWpBase.rcAddList rest all15, qv, dx, F, hrt0, hEnvX, hCiX,
      q4_mem_reach_rcAddList hMemX, hInvB, hSpX, hmX,
      fun ok err Hy exty dy my hsub hFxy hNxy hSpY hEnvY hInvY hmY => ?_⟩
    have hInvY' : v2HeapInv Hy (UnivAlgExprWpBase.rcAddList (bagAdd dy.bag rest) all15) :=
      v2HeapInv_weaken (fun q => by rw [q4_rcAddList_bagAdd_comm]; exact Nat.le_refl _) hInvY
    have hStY : q4_St rt envRaw H0 ext0 es0 rest F all15 Hy exty dy my :=
      ⟨lkHeapLeOn_reach_trans hleX hsub.to_on, fun q c hq h0 => hFxy q c hq (hFX q c hq h0),
       q4_extNew_trans hNX hNxy, hSpY, hEnvY, hInvY', hmY⟩
    cases ok with
    | false => simp only [↓reduceIte]; exact hE err Hy exty dy my hsub hStY
    | true => simp only [Bool.true_eq_false, ↓reduceIte]; exact hO Hy exty dy my hsub hStY
  -- Install all 4 constants!
  refine hAddStep hSt16 hCiQ16 (by simp [all15])
    (fun e _ _ _ _ _ hS => q4_rbUnwind_cps hS (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
      fun _ _ _ _ h0 => hDone false e _ _ _ _ h0)
    fun H17 ext17 d17 m17 hsub17 hSt17 => ?_
  refine hAddStep hSt17 (liveCInfoIn_mono hsub17 hCiMk16) (by simp [all15])
    (fun e _ _ _ _ hsubE hS => q4_rbUnwind_cps hS (Or.inl rfl) (Or.inl rfl)
      (Or.inr ⟨vQ, liveNameIn_mono (hsub17.trans hsubE) hQ16,
        by simp only [List.mem_cons, or_true, true_or]⟩)
      fun _ _ _ _ h0 => hDone false e _ _ _ _ h0)
    fun H18 ext18 d18 m18 hsub18 hSt18 => ?_
  have hsub16_18 := hsub17.trans hsub18
  refine hAddStep hSt18 (liveCInfoIn_mono hsub16_18 hCiL16) (by simp [all15])
    (fun e _ _ _ _ hsubE hS => q4_rbUnwind_cps hS (Or.inl rfl)
      (Or.inr ⟨vMk, liveNameIn_mono (hsub16_18.trans hsubE) hMk16,
        by simp only [List.mem_cons, or_true, true_or]⟩)
      (Or.inr ⟨vQ, liveNameIn_mono (hsub16_18.trans hsubE) hQ16,
        by simp only [List.mem_cons, or_true, true_or]⟩)
      fun _ _ _ _ h0 => hDone false e _ _ _ _ h0)
    fun H19 ext19 d19 m19 hsub19 hSt19 => ?_
  have hsub16_19 := hsub16_18.trans hsub19
  refine hAddStep hSt19 (liveCInfoIn_mono hsub16_19 hCiI) (by simp [all15])
    (fun e _ _ _ _ hsubE hS => q4_rbUnwind_cps hS
      (Or.inr ⟨vL, liveNameIn_mono (hsub16_19.trans hsubE) hL16,
        by simp only [List.mem_cons, or_true, true_or]⟩)
      (Or.inr ⟨vMk, liveNameIn_mono (hsub16_19.trans hsubE) hMk16,
        by simp only [List.mem_cons, or_true, true_or]⟩)
      (Or.inr ⟨vQ, liveNameIn_mono (hsub16_19.trans hsubE) hQ16,
        by simp only [List.mem_cons, or_true, true_or]⟩)
      fun _ _ _ _ h0 => hDone false e _ _ _ _ h0)
    fun H20 ext20 d20 m20 hsub20 hSt20 => ?_
  have hsub16_20 := hsub16_19.trans hsub20
  -- Mark `quotInit`!
  rcases hSt20 with ⟨hle20, hF20, hN20, hSp20, hEnv20, hInv20, hm20⟩
  dsimp only [Env.QuotProofs.lkCps, lkEnvMarkQuotInitSpec]
  let d21 : LkDecodeEnvData := { d20 with qi := d20.qi ||| 1#32, ver := d20.ver + 1#64 }
  have hEnv21 : v2AlignEnvInv (H20, ext20) envRaw d21 := hEnv20
  have hSp21 : v2EnvExtSplit ext20 envRaw d21 F := hSp20
  have hMarkBody : ∀ m21,
      (LkTwoZoneExtInv rt H20 LkPersistMap.empty ext20 ⋆ d21.mem (H20, ext20) envRaw ⋆ F) m21 →
      Env.QuotProofs.lkCps sfEnvIsEntryCleanLiveRoSpec (pool, envRaw, nmEq, ()) (fun (ec, ()) mC =>
        let kEnd := q4_rbUnwindCps rt pool envRaw 0#64 0#64 0#64 all15
          (fun () m' => Q (true, 0#32, ()) m')
        if ec ≠ 0#32 then
          Env.QuotProofs.lkCps q4_envMarkQuotClean4Spec (pool, envRaw, nmQ, nmMk, nmL, nmI, ())
            (fun () => kEnd) mC
        else kEnd mC) m21 := by
    intro m21 hm21'
    have hinvL21 := lkTwoZoneExt_to_liveHeapInv (by fperm hm21') hInv20.1.2.2.2.2.2.1
    obtain ⟨Slack21, _, hmSp21⟩ := q4_env_split_clean hEnv21.1 (by fperm hm21' :
      (d21.mem (H20, ext20) envRaw ⋆ (LkTwoZoneExtInv rt H20 LkPersistMap.empty ext20 ⋆ F)) m21)
    obtain ⟨hsl21, hcapP21, hKeys21⟩ := q4_env_table_props hEnv21.1
    dsimp only [Env.QuotProofs.lkCps, sfEnvIsEntryCleanLiveRoSpec]
    refine ⟨rt, H20, vEq, d21.es, d21.cap, d21.len, d21.tombs, d21.ver, d21.upGen, d21.qi, d21.tl,
      d21.slots, hinvL21, liveNameIn_mono hsub16_20 hEq16,
      ⟨hEnv21.1.1, hsl21, hcapP21, hKeys21, _, by fperm hmSp21⟩, fun ec => ?_⟩
    by_cases hec : ec ≠ 0#32
    · rw [ite_eq_left hec]
      dsimp only [q4_envMarkQuotClean4Spec]
      have hInv21B : v2HeapInv H20 (bagAdd d21.bag (UnivAlgExprWpBase.rcAddList rest all15)) :=
        v2HeapInv_weaken (fun q => by rw [q4_rcAddList_bagAdd_comm]; exact Nat.le_refl _) hInv20
      refine ⟨rt, H20, ext20, UnivAlgExprWpBase.rcAddList rest all15, d21, vQ, vMk, vL, vI, F,
        hEnv21, hInv21B, liveNameIn_mono hsub16_20 hQ16, liveNameIn_mono hsub16_20 hMk16,
        liveNameIn_mono hsub16_20 hL16, liveNameIn_mono hsub16_20 hI16, hm21',
        fun d22 m22 hbag22 hes22 hEnv22 hm22 => ?_⟩
      have hSp22 : v2EnvExtSplit ext20 envRaw d22 F := fun q c hq => by
        rcases hSp21 q c hq with h1 | h2 | h3
        · exact Or.inl h1
        · exact Or.inr (Or.inl (hes22 ▸ h2))
        · exact Or.inr (Or.inr h3)
      exact q4_rbUnwind_cps ⟨hle20, hF20, hes22 ▸ hN20, hSp22, hEnv22, hbag22 ▸ hInv20, hm22⟩
        (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) fun _ _ _ _ h0 => hDone true 0#32 _ _ _ _ h0
    · rw [ite_eq_right hec]
      exact q4_rbUnwind_cps (d := d21) ⟨hle20, hF20, hN20, hSp21, hEnv21, hInv20, hm21'⟩
        (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) fun _ _ _ _ h0 => hDone true 0#32 _ _ _ _ h0
  obtain ⟨mE0, mR0, hu0, hd0, hmE0, hmR0⟩ := sep_iff.mp (by fperm hm20 :
    (d20.mem (H20, ext20) envRaw ⋆ (LkTwoZoneExtInv rt H20 LkPersistMap.empty ext20 ⋆ F)) m20)
  unfold LkDecodeEnvData.mem at hmE0
  by_cases hes : d20.es = 0#64
  · rw [ite_eq_left hes] at hmE0
    have h0 := sep_iff.mpr ⟨mE0, mR0, hu0, hd0, hmE0.2.2, hmR0⟩
    unfold lkEnvFullMem lkEnvStructMem at h0
    refine ⟨d20.qi, d20.ver, _, by fperm h0, fun m21 hm21 => hMarkBody m21 ?_⟩
    obtain ⟨m1, m2, hu1, hd1, h1, h2⟩ := sep_iff.mp (by
      unfold lkEnvFullMem lkEnvStructMem; fperm hm21 :
      (lkEnvFullMem envRaw 0#64 d20.cap d20.len d20.tombs (d20.qi ||| 1#32) d20.tl
        (d20.ver + 1#64) 0#64 d20.upGen ⋆
       (LkTwoZoneExtInv rt H20 LkPersistMap.empty ext20 ⋆ F)) m21)
    have hE1 : d21.mem (H20, ext20) envRaw m1 := by
      unfold LkDecodeEnvData.mem d21; dsimp only; rw [ite_eq_left hes]; exact ⟨hmE0.1, hmE0.2.1, h1⟩
    have hAll := sep_iff.mpr ⟨m1, m2, hu1, hd1, hE1, h2⟩; fperm hAll
  · rw [ite_eq_right hes] at hmE0
    cases htok : d20.tokEs with
    | none => rw [htok] at hmE0; exact False.elim hmE0
    | some c =>
      rw [htok] at hmE0
      have h0 := sep_iff.mpr ⟨mE0, mR0, hu0, hd0, hmE0.2.2, hmR0⟩
      unfold lkEnvFullMem lkEnvStructMem at h0
      refine ⟨d20.qi, d20.ver, _, by fperm h0, fun m21 hm21 => hMarkBody m21 ?_⟩
      obtain ⟨m1, m2, hu1, hd1, h1, h2⟩ := sep_iff.mp (by
        unfold lkEnvFullMem lkEnvStructMem; fperm hm21 :
        ((lkEnvFullMem envRaw d20.es d20.cap d20.len d20.tombs (d20.qi ||| 1#32) d20.tl
            (d20.ver + 1#64) 0#64 d20.upGen ⋆
          lkEnvSlots d20.es d20.slots ⋆ lkDecodeModel.rawSlack d20.es (d20.cap.toNat * 32) c) ⋆
         (LkTwoZoneExtInv rt H20 LkPersistMap.empty ext20 ⋆ F)) m21)
      have hE1 : d21.mem (H20, ext20) envRaw m1 := by
        unfold LkDecodeEnvData.mem d21; dsimp only; rw [ite_eq_right hes, htok]
        exact ⟨hmE0.1, hmE0.2.1, h1⟩
      have hAll := sep_iff.mpr ⟨m1, m2, hu1, hd1, hE1, h2⟩; fperm hAll

-- Phase 1 of `q4_leanEnvAddQuot_to_cps`: check `is_quot_init`, `check_eq_type`, allocate 7 names +
-- 2 level params + 2 lparams lists, then hand off to `q4_cps_cinfos`.
private theorem q4_leanEnvAddQuot_to_cps :
    ∀ xs m Q X, q4_leanEnvAddQuotSpec xs m Q X → q4_leanEnvAddQuotCpsSpec xs m Q X := by
  rintro ⟨rt, pool, envRaw, ⟨⟩⟩ m Q _ h
  dsimp only [q4_leanEnvAddQuotSpec, q4_leanEnvAddQuotCpsSpec] at h ⊢
  by_cases h0 : rt = 0#64 ∨ envRaw = 0#64
  · rw [ite_eq_left h0] at h ⊢; exact h
  rw [ite_eq_right h0] at h ⊢
  have ⟨hrt0, henv0⟩ := not_or.mp h0
  rcases h with ⟨H0, ext0, rest, d0, F, hEnv0, hInv0, hSp0, hm0, hQ⟩
  have hDone : ∀ (ok : Bool) (err : BitVec 32) H' ext' d' m',
      q4_St rt envRaw H0 ext0 d0.es rest F [] H' ext' d' m' → Q (ok, err, ()) m' :=
    fun ok err H' ext' d' m' ⟨hle, hF, hN, hSp, hE, hI, hm'⟩ =>
      hQ ok err H' ext' d' m' hle hF hN hSp hE (by simpa [UnivAlgExprWpBase.rcAddList] using hI) hm'
  -- Step 1: `lk_env_is_quot_init`
  obtain ⟨Slack0, _, hmSp0⟩ := q4_env_split_clean hEnv0.1 (by fperm hm0 :
    (d0.mem (H0, ext0) envRaw ⋆ (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext0 ⋆ F)) m)
  dsimp only [Env.QuotProofs.lkCps, lkSfEnvIsQuotInitSpec]; rw [ite_eq_right henv0]
  refine ⟨d0.qi, _, by unfold lkEnvFullMem lkEnvStructMem at hmSp0; fperm hmSp0, ?_⟩
  by_cases hqi : (d0.qi &&& 1#32) ≠ 0#32
  · rw [ite_eq_left (by simp [hqi])]
    exact hQ true 0#32 H0 ext0 d0 m (LkHeapLeOn.refl _ H0) (fun _ _ _ h => h)
      (q4_extNew_refl ext0 d0.es) hSp0 hEnv0 hInv0 hm0
  · rw [ite_eq_right (by simp [hqi])]
    -- Step 2: `lean__check_eq_type`
    dsimp only [Env.QuotProofs.lkExpVoidCps, Env.QuotProofs.lkCps, q4_checkEqTypeSpec]
    rw [ite_eq_right h0]
    refine ⟨H0, ext0, rest, d0, F, hEnv0, hInv0, v2EnvExtSplit_to_extFramed hSp0, hm0,
      fun ok1 err1 H1 m1 hle1 hEnv1 hInv1 hm1 => ?_⟩
    cases ok1 with
    | false =>
      simp only [↓reduceIte]
      exact hQ false err1 H1 ext0 d0 m1 (hle1.anti fun _ hr => q4_reach_mono_add hr)
        (fun _ _ _ h => h) (q4_extNew_refl ext0 d0.es) hSp0 hEnv1 hInv1 hm1
    | true =>
      simp only [Bool.true_eq_false, ↓reduceIte]
      have hSt1 : q4_St rt envRaw H0 ext0 d0.es rest F [] H1 ext0 d0 m1 :=
        ⟨hle1.anti fun _ hr => q4_reach_mono_add hr, fun _ _ _ h => h, q4_extNew_refl ext0 d0.es,
         hSp0, hEnv1, by simpa [UnivAlgExprWpBase.rcAddList] using hInv1, hm1⟩
      have hDec : ∀ ls e Hx mx, q4_St rt envRaw H0 ext0 d0.es rest F ls Hx ext0 d0 mx →
          q4_decListCps rt ls (fun () m'' => Q (false, e, ()) m'') mx :=
        fun ls e _ _ h => q4_decList_cps (fun _ _ _ _ h0 => hDone false e _ _ _ _ h0) ls h
      -- Helper for `quot_mk_name_exp`
      have hMkNm : ∀ {ls Hx mx pre vPre spec} {onE : BitVec 32 → Mem 64 → Prop}
          {onO : BitVec 64 → Mem 64 → Prop},
          UnivLeafQuotSafeBuild.LkQuotNameSpecOk spec →
          LiveNameIn Hx pre vPre → (pre = 1#64 ∨ pre ∈ ls) →
          q4_St rt envRaw H0 ext0 d0.es rest F ls Hx ext0 d0 mx →
          (∀ e Hy my, q4_St rt envRaw H0 ext0 d0.es rest F ls Hy ext0 d0 my → onE e my) →
          (∀ nm nmV Hy my,
            LkHeapLeOn (HeapReach Hx (rcSupp (UnivAlgExprWpBase.rcAddList (bagAdd d0.bag rest) ls)))
              Hx Hy → LiveNameIn Hy nm nmV →
            q4_St rt envRaw H0 ext0 d0.es rest F (nm :: ls) Hy ext0 d0 my → onO nm my) →
          Env.QuotProofs.lkExpValCps q4_quotMkNameExpSpec (rt, pre, spec, ()) onE onO mx := by
        intro ls Hx mx pre vPre spec onE onO hSpOk hPre hPreM
          ⟨hleX, hFX, hNX, hSpX, hEnvX, hInvX, hmX⟩ hE hO
        dsimp only [Env.QuotProofs.lkExpValCps, Env.QuotProofs.lkCps, q4_quotMkNameExpSpec]
        refine ⟨Hx, ext0, UnivAlgExprWpBase.rcAddList (bagAdd d0.bag rest) ls, vPre,
          d0.mem (Hx, ext0) envRaw ⋆ F, hSpOk, hInvX, v2EnvExtSplit_to_extFramed hSpX, hPre,
          fun hne => q4_mem_reach_rcAddList (hPreM.resolve_left hne), by fperm hmX,
          fun ok r e Hy my hleY hInvY hokY hmY => ?_⟩
        have hle0Y := lkHeapLeOn_reach_trans hleX (hleY.anti fun _ hr =>
          q4_reach_mono_rcAddList (q4_reach_mono_add hr))
        have hEnvY := v2AlignEnvInv_mono (ext' := ext0) hEnvX hInvY.1.1 (hleY.anti fun _ hr =>
          q4_reach_mono_rcAddList (q4_reach_mono_addL hr))
        have hmY' : (LkTwoZoneExtInv rt Hy LkPersistMap.empty ext0 ⋆ d0.mem (Hy, ext0) envRaw ⋆ F)
            my := by
          exact q4_tz_envMem_swap hmY
        cases ok with
        | false =>
          simp only [↓reduceIte]; exact hE e Hy my ⟨hle0Y, hFX, hNX, hSpX, hEnvY, hInvY, hmY'⟩
        | true =>
          simp only [Bool.true_eq_false, ↓reduceIte]
          obtain ⟨_, nmV, hnmV⟩ := hokY rfl
          rw [← UnivAlgExprWpBase.rcAddList_cons] at hInvY
          exact hO r nmV Hy my hleY hnmV ⟨hle0Y, hFX, hNX, hSpX, hEnvY, hInvY, hmY'⟩
      -- Helper for `quot_check_fresh`
      have hFreshStep : ∀ {ls Hx mx nm nmV} {onE : BitVec 32 → Mem 64 → Prop} {onO : Mem 64 → Prop},
          LiveNameIn Hx nm nmV → nm ∈ ls → q4_St rt envRaw H0 ext0 d0.es rest F ls Hx ext0 d0 mx →
          (∀ e, onE e mx) → onO mx →
          Env.QuotProofs.lkExpVoidCps q4_quotCheckFreshSpec (rt, pool, envRaw, nm,
            ()) onE onO mx := by
        intro ls Hx mx nm nmV onE onO hnm hmem ⟨_, _, _, _, hEnvX, hInvX, hmX⟩ hE hO
        dsimp only [Env.QuotProofs.lkExpVoidCps, Env.QuotProofs.lkCps, q4_quotCheckFreshSpec]
        have hInvB : v2HeapInv Hx (bagAdd d0.bag (UnivAlgExprWpBase.rcAddList rest ls)) :=
          v2HeapInv_weaken (fun q => by rw [q4_rcAddList_bagAdd_comm]; exact Nat.le_refl _) hInvX
        refine ⟨Hx, ext0, UnivAlgExprWpBase.rcAddList rest ls, nmV, d0, F, hEnvX.1, hnm,
          q4_mem_reach_rcAddList hmem, hInvB, hmX, fun ok e => ?_⟩
        cases ok with
        | false => simp only [↓reduceIte]; exact hE e
        | true => simp only [Bool.true_eq_false, ↓reduceIte]; exact hO
      -- Allocate 4 Quot names (`nmQ`, `nmMk`, `nmL`, `nmI`)
      refine hMkNm (vPre := .anonymous) (by unfold UnivLeafQuotSafeBuild.LkQuotNameSpecOk; decide)
        rfl (Or.inl rfl) hSt1 (fun e _ _ h => hDone false e _ _ _ _ h)
        fun nmQ vQ H2 m2 _ hQ2 hSt2 => ?_
      refine hMkNm (by unfold UnivLeafQuotSafeBuild.LkQuotNameSpecOk; decide) hQ2 (Or.inr (by simp))
        hSt2 (fun e _ _ h => hDec _ e _ _ h) fun nmMk vMk H3 m3 hle3 hMk3 hSt3 => ?_
      have hQ3 := liveNameIn_mono_on hle3 (heapClosed_reach _ _) (q4_mem_reach_rcAddList
        (by simp)) hQ2
      refine hMkNm (by unfold UnivLeafQuotSafeBuild.LkQuotNameSpecOk; decide) hQ3 (Or.inr (by simp))
        hSt3 (fun e _ _ h => hDec _ e _ _ h) fun nmL vL H4 m4 hle4 hL4 hSt4 => ?_
      have hQ4 := liveNameIn_mono_on hle4 (heapClosed_reach _ _) (q4_mem_reach_rcAddList
        (by simp)) hQ3
      have hMk4 := liveNameIn_mono_on hle4 (heapClosed_reach _ _) (q4_mem_reach_rcAddList
        (by simp)) hMk3
      refine hMkNm (by unfold UnivLeafQuotSafeBuild.LkQuotNameSpecOk; decide) hQ4 (Or.inr (by simp))
        hSt4 (fun e _ _ h => hDec _ e _ _ h) fun nmI vI H5 m5 hle5 hI5 hSt5 => ?_
      have hQ5 := liveNameIn_mono_on hle5 (heapClosed_reach _ _) (q4_mem_reach_rcAddList
        (by simp)) hQ4
      have hMk5 := liveNameIn_mono_on hle5 (heapClosed_reach _ _) (q4_mem_reach_rcAddList
        (by simp)) hMk4
      have hL5 := liveNameIn_mono_on hle5 (heapClosed_reach _ _) (q4_mem_reach_rcAddList
        (by simp)) hL4
      -- 4 freshness checks
      refine hFreshStep hQ5 (by simp) hSt5 (fun e => hDec _ e _ _ hSt5) ?_
      refine hFreshStep hMk5 (by simp) hSt5 (fun e => hDec _ e _ _ hSt5) ?_
      refine hFreshStep hL5 (by simp) hSt5 (fun e => hDec _ e _ _ hSt5) ?_
      refine hFreshStep hI5 (by simp) hSt5 (fun e => hDec _ e _ _ hSt5) ?_
      -- Allocate `nmEq`, `nmU`, `nmV`
      refine hMkNm (vPre := .anonymous) (by unfold UnivLeafQuotSafeBuild.LkQuotNameSpecOk; decide)
        rfl (Or.inl rfl) hSt5 (fun e _ _ h => hDec _ e _ _ h)
        fun nmEq vEq H6 m6 hle6 hEq6 hSt6 => ?_
      have hQ6 := liveNameIn_mono_on hle6 (heapClosed_reach _ _) (q4_mem_reach_rcAddList
        (by simp)) hQ5
      have hMk6 := liveNameIn_mono_on hle6 (heapClosed_reach _ _) (q4_mem_reach_rcAddList
        (by simp)) hMk5
      have hL6 := liveNameIn_mono_on hle6 (heapClosed_reach _ _) (q4_mem_reach_rcAddList
        (by simp)) hL5
      have hI6 := liveNameIn_mono_on hle6 (heapClosed_reach _ _) (q4_mem_reach_rcAddList
        (by simp)) hI5
      refine hMkNm (vPre := .anonymous) (by unfold UnivLeafQuotSafeBuild.LkQuotNameSpecOk; decide)
        rfl (Or.inl rfl) hSt6 (fun e _ _ h => hDec _ e _ _ h)
        fun nmU vU H7 m7 hle7 hU7 hSt7 => ?_
      have hQ7 := liveNameIn_mono_on hle7 (heapClosed_reach _ _) (q4_mem_reach_rcAddList
        (by simp)) hQ6
      have hMk7 := liveNameIn_mono_on hle7 (heapClosed_reach _ _) (q4_mem_reach_rcAddList
        (by simp)) hMk6
      have hL7 := liveNameIn_mono_on hle7 (heapClosed_reach _ _) (q4_mem_reach_rcAddList
        (by simp)) hL6
      have hI7 := liveNameIn_mono_on hle7 (heapClosed_reach _ _) (q4_mem_reach_rcAddList
        (by simp)) hI6
      have hEq7 := liveNameIn_mono_on hle7 (heapClosed_reach _ _) (q4_mem_reach_rcAddList
        (by simp)) hEq6
      refine hMkNm (vPre := .anonymous) (by unfold UnivLeafQuotSafeBuild.LkQuotNameSpecOk; decide)
        rfl (Or.inl rfl) hSt7 (fun e _ _ h => hDec _ e _ _ h)
        fun nmV vV H8 m8 hle8 hV8 hSt8 => ?_
      have hQ8 := liveNameIn_mono_on hle8 (heapClosed_reach _ _) (q4_mem_reach_rcAddList
        (by simp)) hQ7
      have hMk8 := liveNameIn_mono_on hle8 (heapClosed_reach _ _) (q4_mem_reach_rcAddList
        (by simp)) hMk7
      have hL8 := liveNameIn_mono_on hle8 (heapClosed_reach _ _) (q4_mem_reach_rcAddList
        (by simp)) hL7
      have hI8 := liveNameIn_mono_on hle8 (heapClosed_reach _ _) (q4_mem_reach_rcAddList
        (by simp)) hI7
      have hEq8 := liveNameIn_mono_on hle8 (heapClosed_reach _ _) (q4_mem_reach_rcAddList
        (by simp)) hEq7
      have hU8 := liveNameIn_mono_on hle8 (heapClosed_reach _ _) (q4_mem_reach_rcAddList
        (by simp)) hU7
      -- Helper for `lk_inc + lk_level_mk_param`
      have hIncParam : ∀ {ls Hx mx nm nmV} {K : BitVec 64 → Mem 64 → Prop},
          LiveNameIn Hx nm nmV → nm ∈ ls → q4_St rt envRaw H0 ext0 d0.es rest F ls Hx ext0 d0 mx →
          (∀ Hy my, q4_St rt envRaw H0 ext0 d0.es rest F ls Hy ext0 d0 my → K 0#64 my) →
          (∀ lv Hy my,
            LkHeapLeOn (HeapReach Hx (rcSupp (UnivAlgExprWpBase.rcAddList (bagAdd d0.bag rest) ls)))
              Hx Hy → LiveLevelIn Hy lv (.param nmV) →
            q4_St rt envRaw H0 ext0 d0.es rest F (lv :: ls) Hy ext0 d0 my → K lv my) →
          Env.QuotProofs.lkCps lkIncSpec (nm, ()) (fun () =>
            Env.QuotProofs.lkCps v2LevelMkParamSpec (rt, nm, ()) (fun (lv, ()) => K lv)) mx := by
        intro ls Hx mx nm nmV K hnm hmem ⟨hleX, hFX, hNX, hSpX, hEnvX, hInvX, hmX⟩ hOom hOk
        dsimp only [Env.QuotProofs.lkCps]
        refine v2HeapInv_inc hInvX (q4_live_of_reach hInvX (q4_mem_reach_rcAddList hmem))
          (Or.inr (Or.inr (q4_mem_reach_rcAddList hmem))) (by fperm hmX)
          fun mY hleY hInvY hmY => ?_
        let Hy := Hx.incAtN nm 1
        dsimp only [Env.QuotProofs.lkCps, v2LevelMkParamSpec]
        refine ⟨Hy, ext0, UnivAlgExprWpBase.rcAddList (bagAdd d0.bag rest) ls, nmV,
          d0.mem (Hx, ext0) envRaw ⋆ F, hInvY, v2EnvExtSplit_to_extFramed hSpX,
          liveNameIn_mono hleY hnm, hmY, fun lv Hz mz hleZ hInvZ hlv hmZ => ?_⟩
        have hleXZ := lkHeapLeOn_reach_trans hleY.to_on hleZ
        have hle0Z := lkHeapLeOn_reach_trans hleX (hleXZ.anti fun _ hr =>
          q4_reach_mono_rcAddList (q4_reach_mono_add hr))
        have hEnvZ := v2AlignEnvInv_mono (ext' := ext0) hEnvX hInvZ.1.1 (hleXZ.anti fun _ hr =>
          q4_reach_mono_rcAddList (q4_reach_mono_addL hr))
        have hmZ' : (LkTwoZoneExtInv rt Hz LkPersistMap.empty ext0 ⋆ d0.mem (Hz, ext0) envRaw ⋆ F)
            mz := by
          exact q4_tz_envMem_swap hmZ
        by_cases hlv0 : lv = 0#64
        · subst hlv0; rw [ite_eq_left rfl] at hInvZ
          exact hOom Hz mz ⟨hle0Z, hFX, hNX, hSpX, hEnvZ, hInvZ, hmZ'⟩
        · rw [ite_eq_right hlv0, ← UnivAlgExprWpBase.rcAddList_cons] at hInvZ
          exact hOk lv Hz mz hleXZ (hlv hlv0) ⟨hle0Z, hFX, hNX, hSpX, hEnvZ, hInvZ, hmZ'⟩
      -- `lvlU` & `lvlV`
      refine hIncParam hU8 (by simp) hSt8
        (fun _ _ h => by rw [ite_eq_left rfl]; exact hDec _ 15#32 _ _ h)
        fun lvlU H9 m9 hle9 hLu9 hSt9 => ?_
      by_cases hlu0 : lvlU = 0#64; · rw [ite_eq_left hlu0]; exact hDec _ 15#32 _ _ (by
        rcases hSt9 with ⟨a, b, n0, c, d1, hI9, hm9⟩
        rw [UnivAlgExprWpBase.rcAddList_cons, hlu0] at hI9
        exact ⟨a, b, n0, c, d1, v2HeapInv_weaken (fun q => by unfold rcAdd1; split <;> omega) hI9,
          hm9⟩)
      rw [ite_eq_right hlu0]
      have hQ9 := liveNameIn_mono_on hle9 (heapClosed_reach _ _) (q4_mem_reach_rcAddList
        (by simp)) hQ8
      have hMk9 := liveNameIn_mono_on hle9 (heapClosed_reach _ _) (q4_mem_reach_rcAddList
        (by simp)) hMk8
      have hL9 := liveNameIn_mono_on hle9 (heapClosed_reach _ _) (q4_mem_reach_rcAddList
        (by simp)) hL8
      have hI9 := liveNameIn_mono_on hle9 (heapClosed_reach _ _) (q4_mem_reach_rcAddList
        (by simp)) hI8
      have hEq9 := liveNameIn_mono_on hle9 (heapClosed_reach _ _) (q4_mem_reach_rcAddList
        (by simp)) hEq8
      have hU9 := liveNameIn_mono_on hle9 (heapClosed_reach _ _) (q4_mem_reach_rcAddList
        (by simp)) hU8
      have hV9 := liveNameIn_mono_on hle9 (heapClosed_reach _ _) (q4_mem_reach_rcAddList
        (by simp)) hV8
      refine hIncParam hV9 (by simp) hSt9
        (fun _ _ h => by rw [ite_eq_left rfl]; exact hDec _ 15#32 _ _ h)
        fun lvlV H10 m10 hle10 hLv10 hSt10 => ?_
      by_cases hlv0 : lvlV = 0#64; · rw [ite_eq_left hlv0]; exact hDec _ 15#32 _ _ (by
        rcases hSt10 with ⟨a, b, n0, c, d1, hI10, hm10⟩
        rw [UnivAlgExprWpBase.rcAddList_cons, hlv0] at hI10
        exact ⟨a, b, n0, c, d1, v2HeapInv_weaken
          (fun q => by dsimp only; unfold rcAdd1; split <;> omega) hI10, hm10⟩)
      rw [ite_eq_right hlv0]
      have hQ10 := liveNameIn_mono_on hle10 (heapClosed_reach _ _) (q4_mem_reach_rcAddList
        (by simp)) hQ9
      have hMk10 := liveNameIn_mono_on hle10 (heapClosed_reach _ _) (q4_mem_reach_rcAddList
        (by simp)) hMk9
      have hL10 := liveNameIn_mono_on hle10 (heapClosed_reach _ _) (q4_mem_reach_rcAddList
        (by simp)) hL9
      have hI10 := liveNameIn_mono_on hle10 (heapClosed_reach _ _) (q4_mem_reach_rcAddList
        (by simp)) hI9
      have hEq10 := liveNameIn_mono_on hle10 (heapClosed_reach _ _) (q4_mem_reach_rcAddList
        (by simp)) hEq9
      have hU10 := liveNameIn_mono_on hle10 (heapClosed_reach _ _) (q4_mem_reach_rcAddList
        (by simp)) hU9
      have hV10 := liveNameIn_mono_on hle10 (heapClosed_reach _ _) (q4_mem_reach_rcAddList
        (by simp)) hV9
      have hLu10 := liveLevelIn_mono_on hle10 (heapClosed_reach _ _) (q4_mem_reach_rcAddList
        (by simp)) hLu9
      -- `lpsU = lk_list_cons(rt, nmU, 1)`
      rcases hSt10 with ⟨hle0_10, hF10, hN10, hSp10, hEnv10, hInv10, hm10⟩
      dsimp only [Env.QuotProofs.lkCps]
      refine v2HeapInv_inc hInv10 (q4_live_of_reach hInv10 (q4_mem_reach_rcAddList (by simp)))
        (Or.inr (Or.inr (q4_mem_reach_rcAddList (by simp)))) (by fperm hm10)
        fun m10a hle10a hInv10a hm10a => ?_
      let H10a := H10.incAtN nmU 1
      dsimp only [Env.QuotProofs.lkCps, v2ListConsSpec]
      refine ⟨H10a, ext0, UnivAlgExprWpBase.rcAddList (bagAdd d0.bag rest)
          [lvlV, lvlU, nmV, nmU, nmEq, nmI, nmL, nmMk, nmQ], vU, [], d0.mem (H10, ext0) envRaw ⋆ F,
        v2HeapInv_add_scalar hInv10a (Or.inr (by decide)), v2EnvExtSplit_to_extFramed hSp10,
        liveNameIn_mono hle10a hU10, rfl, hm10a, fun lpsU H11 m11 hle11 hInv11 hlpsU hm11 => ?_⟩
      have hle10_11 := lkHeapLeOn_reach_trans hle10a.to_on hle11
      have hle0_11 := lkHeapLeOn_reach_trans hle0_10 (hle10_11.anti fun _ hr =>
        q4_reach_mono_rcAddList (q4_reach_mono_add hr))
      have hEnv11 := v2AlignEnvInv_mono (ext' := ext0) hEnv10 hInv11.1.1 (hle10_11.anti fun _ hr =>
        q4_reach_mono_rcAddList (q4_reach_mono_addL hr))
      have hm11' : (LkTwoZoneExtInv rt H11 LkPersistMap.empty ext0 ⋆ d0.mem (H11, ext0) envRaw ⋆ F)
          m11 := by
        exact q4_tz_envMem_swap hm11
      by_cases hlpu0 : lpsU = 0#64
      · rw [ite_eq_left hlpu0]; rw [ite_eq_left hlpu0] at hInv11
        exact hDec _ 15#32 H11 m11 ⟨hle0_11, hF10, hN10, hSp10, hEnv11, hInv11, hm11'⟩
      rw [ite_eq_right hlpu0]; rw [ite_eq_right hlpu0, ← UnivAlgExprWpBase.rcAddList_cons] at hInv11
      have hQ11 := liveNameIn_mono_on hle10_11 (heapClosed_reach _ _) (q4_mem_reach_rcAddList
        (by simp)) hQ10
      have hMk11 := liveNameIn_mono_on hle10_11 (heapClosed_reach _ _) (q4_mem_reach_rcAddList
        (by simp)) hMk10
      have hL11 := liveNameIn_mono_on hle10_11 (heapClosed_reach _ _) (q4_mem_reach_rcAddList
        (by simp)) hL10
      have hI11 := liveNameIn_mono_on hle10_11 (heapClosed_reach _ _) (q4_mem_reach_rcAddList
        (by simp)) hI10
      have hEq11 := liveNameIn_mono_on hle10_11 (heapClosed_reach _ _) (q4_mem_reach_rcAddList
        (by simp)) hEq10
      have hU11 := liveNameIn_mono_on hle10_11 (heapClosed_reach _ _) (q4_mem_reach_rcAddList
        (by simp)) hU10
      have hV11 := liveNameIn_mono_on hle10_11 (heapClosed_reach _ _) (q4_mem_reach_rcAddList
        (by simp)) hV10
      have hLu11 := liveLevelIn_mono_on hle10_11 (heapClosed_reach _ _) (q4_mem_reach_rcAddList
        (by simp)) hLu10
      have hLv11 := liveLevelIn_mono_on hle10_11 (heapClosed_reach _ _) (q4_mem_reach_rcAddList
        (by simp)) hLv10
      -- `lpsUV = lk_quot_mk_lps_uv(rt, nmU, nmV)`
      dsimp only [v2QuotMkLpsUvSpec]
      refine ⟨H11, ext0, UnivAlgExprWpBase.rcAddList (bagAdd d0.bag rest)
          [lpsU, lvlV, lvlU, nmV, nmU, nmEq, nmI, nmL, nmMk, nmQ], vU, vV,
        d0.mem (H11, ext0) envRaw ⋆ F, hInv11, v2EnvExtSplit_to_extFramed hSp10, hU11, hV11,
        q4_mem_reach_rcAddList (by simp), q4_mem_reach_rcAddList (by simp), by fperm hm11',
        fun lpsUV H12 m12 hle12 hInv12 hlpsUV hm12 => ?_⟩
      have hle0_12 := lkHeapLeOn_reach_trans hle0_11 (hle12.anti fun _ hr =>
        q4_reach_mono_rcAddList (q4_reach_mono_add hr))
      have hEnv12 := v2AlignEnvInv_mono (ext' := ext0) hEnv11 hInv12.1.1 (hle12.anti fun _ hr =>
        q4_reach_mono_rcAddList (q4_reach_mono_addL hr))
      have hm12' : (LkTwoZoneExtInv rt H12 LkPersistMap.empty ext0 ⋆ d0.mem (H12, ext0) envRaw ⋆ F)
          m12 := by
        exact q4_tz_envMem_swap hm12
      by_cases hlpuv0 : lpsUV = 0#64
      · rw [ite_eq_left hlpuv0]
        rw [hlpuv0, show v2OptAdd _ 0#64 = _ by unfold v2OptAdd; rfl] at hInv12
        exact hDec _ 15#32 H12 m12 ⟨hle0_12, hF10, hN10, hSp10, hEnv12, hInv12, hm12'⟩
      rw [ite_eq_right hlpuv0]
      rw [show v2OptAdd _ lpsUV = rcAdd1 _ lpsUV by unfold v2OptAdd; rw [ite_eq_right hlpuv0],
        ← UnivAlgExprWpBase.rcAddList_cons] at hInv12
      exact q4_cps_cinfos hrt0
        (by unfold LkLevel.DepthBounded LkLevel.structDepth lkLevelMaxDepth; decide)
        (by unfold LkLevel.DepthBounded LkLevel.structDepth lkLevelMaxDepth; decide)
        (liveNameIn_mono_on hle12 (heapClosed_reach _ _) (q4_mem_reach_rcAddList (by simp)) hQ11)
        (liveNameIn_mono_on hle12 (heapClosed_reach _ _) (q4_mem_reach_rcAddList (by simp)) hMk11)
        (liveNameIn_mono_on hle12 (heapClosed_reach _ _) (q4_mem_reach_rcAddList (by simp)) hL11)
        (liveNameIn_mono_on hle12 (heapClosed_reach _ _) (q4_mem_reach_rcAddList (by simp)) hI11)
        (liveNameIn_mono_on hle12 (heapClosed_reach _ _) (q4_mem_reach_rcAddList (by simp)) hEq11)
        (liveLevelIn_mono_on hle12 (heapClosed_reach _ _) (q4_mem_reach_rcAddList (by simp)) hLu11)
        (liveLevelIn_mono_on hle12 (heapClosed_reach _ _) (q4_mem_reach_rcAddList (by simp)) hLv11)
        (liveLpsIn_mono_on hle12 (heapClosed_reach _ _) (q4_mem_reach_rcAddList (by simp))
          (hlpsU hlpu0))
        (hlpsUV hlpuv0) ⟨hle0_12, hF10, hN10, hSp10, hEnv12, hInv12, hm12'⟩ hDone

private theorem q4_has_lean_env_add_quot (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lean__env_add_quot" q4_leanEnvAddQuotSpec := by
  have hO : List.Sublist [lk_inc, lk_dec] lkObj_fns :=
    list_sublist_of_filter_eq_lt (fun f => f.name == "lk_inc" || f.name == "lk_dec") rfl
  have hL : List.Sublist [lk_list_cons, lk_level_mk_param] lkLevel_fns :=
    list_sublist_of_filter_eq_lt (fun f =>
      f.name == "lk_list_cons" || f.name == "lk_level_mk_param") rfl
  have hCore : List.Sublist [lk_inc, lk_dec, lk_list_cons,
    lk_level_mk_param] lkCoreFullMod.fns := by
    have h := lkCore_sub_of_parts (List.nil_sublist _) hO (List.nil_sublist _) hL
      (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
    simpa only [List.nil_append, List.append_nil, List.cons_append] using h
  have hEnv : List.Sublist [lk_env_mark_quot_init,
      { lk_sf_env_is_quot_init with name := "lk_env_is_quot_init" }, lk_env_erase]
      lkSfEnvLocalCore_fns :=
    list_sublist_of_filter_eq_lt (fun f => f.name == "lk_env_mark_quot_init" ||
      f.name == "lk_env_is_quot_init" || f.name == "lk_env_erase") rfl
  have hSc : List.Sublist [lk_env_is_entry_clean, lk_env_mark_quot_clean4] lkStd3CleanCache_fns :=
    list_sublist_of_filter_eq_lt (fun f =>
      f.name == "lk_env_is_entry_clean" || f.name == "lk_env_mark_quot_clean4") rfl
  have hQ : List.Sublist [lk_quot_mk_lps_uv, lk_quot_mk_type, lk_quot_mk_mk_type,
      lk_quot_mk_lift_type, lk_quot_mk_ind_type, lean__quot_check_fresh, lean__quot_add_const,
      lean__quot_mk_name_exp, lean__quot_mk_cinfo_exp, lean__check_eq_type,
      lean__env_add_quot] lkQuot_fns :=
    list_sublist_of_filter_eq_lt (fun f => f.name == "lk_quot_mk_lps_uv" ||
      f.name == "lk_quot_mk_type" || f.name == "lk_quot_mk_mk_type" ||
      f.name == "lk_quot_mk_lift_type" || f.name == "lk_quot_mk_ind_type" ||
      f.name == "lean__quot_check_fresh" || f.name == "lean__quot_add_const" ||
      f.name == "lean__quot_mk_name_exp" || f.name == "lean__quot_mk_cinfo_exp" ||
      f.name == "lean__check_eq_type" || f.name == "lean__env_add_quot") rfl
  have hSub : List.Sublist ([lk_inc, lk_dec, lk_list_cons, lk_level_mk_param, lk_env_mark_quot_init,
      { lk_sf_env_is_quot_init with name := "lk_env_is_quot_init" }, lk_env_erase,
      lk_env_is_entry_clean, lk_env_mark_quot_clean4, lk_quot_mk_lps_uv, lk_quot_mk_type,
      lk_quot_mk_mk_type, lk_quot_mk_lift_type, lk_quot_mk_ind_type, lean__quot_check_fresh,
      lean__quot_add_const, lean__quot_mk_name_exp, lean__quot_mk_cinfo_exp, lean__check_eq_type] ++
      [lean__env_add_quot]) lkSfRtCoreEnv_fns := by
    have h := lkQuotAll_sub_rtCoreEnv_lt hCore (List.nil_sublist _) hEnv (List.nil_sublist _) hSc hQ
    simpa only [List.nil_append, List.append_nil, List.cons_append] using h
  exact sfL1_has_of_sub_d2 ro hnd
    (callees := [lk_inc, lk_dec, lk_list_cons, lk_level_mk_param, lk_env_mark_quot_init,
      { lk_sf_env_is_quot_init with name := "lk_env_is_quot_init" }, lk_env_erase,
      lk_env_is_entry_clean, lk_env_mark_quot_clean4, lk_quot_mk_lps_uv, lk_quot_mk_type,
      lk_quot_mk_mk_type, lk_quot_mk_lift_type, lk_quot_mk_ind_type, lean__quot_check_fresh,
      lean__quot_add_const, lean__quot_mk_name_exp, lean__quot_mk_cinfo_exp, lean__check_eq_type])
    (f := lean__env_add_quot) hSub (by t_kernel_rfl)
    (lkQuot_fns_wf lean__env_add_quot (by simp [lkQuot_fns, lkQuotCore_fns]))
    (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h) (fun xs m Q hs =>
      q4_lean_env_add_quot_cps_wp _ (sfCanonΓL1_has_inc ro hnd) (sfCanonΓL1_has_dec_extCore ro)
        (sfCanonΓL1_has_v2_list_cons (ElemReal := LiveNameIn) (fun hle h =>
          liveNameIn_mono hle h) ro)
        (sfCanonΓL1_has_v2_level_mk_param ro hnd) (sfCanonΓL1_has_env_is_quot_init ro hnd)
        (sfCanonΓL1_has_env_mark_quot_init ro hnd) (sfCanonΓL1_has_env_is_entry_clean_liveRo ro hnd)
        (q4_has_env_mark_quot_clean4 ro hnd) (q4_has_env_erase_opt ro hnd)
        (sfCanonΓL1_has_v2_quot_mk_lps_uv ro hnd) (sfCanonΓL1_has_v2_quot_mk_type ro hnd)
        (sfCanonΓL1_has_v2_quot_mk_mk_type ro hnd) (sfCanonΓL1_has_v2_quot_mk_lift_type ro hnd)
        (sfCanonΓL1_has_v2_quot_mk_ind_type ro hnd) (q4_has_quot_check_fresh ro hnd)
        (q4_has_quot_add_const ro hnd) (q4_has_quot_mk_name_exp ro hnd)
        (q4_has_quot_mk_cinfo_exp ro hnd) (q4_has_check_eq_type ro hnd)
        xs m Q _ (q4_leanEnvAddQuot_to_cps xs m Q _ hs))

public section

/-- **Leaf 4 (`lk_env_add_quot` on Post-Decode `LkTwoZoneExtInv + v2HeapInv + v2AlignEnvInv`):**
discharges `v2EnvAddQuotSpec` directly in `sfCanonΓL1 lkSfRtLiveMod ro` (`0` mocks, `0`
`LkMpzAllocClosedOn` required on `env`), preserving `LkHeapLeOn (HeapReach H (rcSupp rest)) H H'`,
`v2AlignEnvInv`, `v2HeapInv`, `v2EnvExtSplit`, `LkMpzAllocClosedOn`, and `v2AlignTcInv`! -/
theorem sfCanonΓL1_has_v2_env_add_quot (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_env_add_quot" v2EnvAddQuotSpec := by
  have hQ : List.Sublist [lean__env_add_quot, lk_env_add_quot] lkQuot_fns :=
    list_sublist_of_filter_eq_lt (fun f =>
      f.name == "lean__env_add_quot" || f.name == "lk_env_add_quot") rfl
  have hSub : List.Sublist ([lean__env_add_quot] ++ [lk_env_add_quot]) lkSfRtCoreEnv_fns := by
    have h := lkQuotAll_sub_rtCoreEnv_lt (List.nil_sublist _) (List.nil_sublist _)
      (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _) hQ
    simpa only [List.nil_append, List.append_nil, List.cons_append] using h
  refine sfL1_has_of_sub_d2 ro hnd (callees := [lean__env_add_quot]) (f := lk_env_add_quot)
    hSub (by t_kernel_rfl) (lkQuot_fns_wf lk_env_add_quot (by simp [lkQuot_fns, lkQuotCore_fns]))
    (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h) ?_
  dsimp [lk_env_add_quot]; rintro ⟨rt, pool, envRaw, ⟨⟩⟩ m Q hs
  unfold Func.wp lk_env_add_quot_body
  sym => fsteps; ftactic =>
    apply wp_call_of_spec; apply q4_has_lean_env_add_quot ro hnd
    dsimp only [vals, Arg.val, q4_leanEnvAddQuotSpec]
    dsimp only [v2EnvAddQuotSpec] at hs
    by_cases h0 : rt = 0#64 ∨ envRaw = 0#64
    · rw [ite_eq_left h0] at hs ⊢; sym => fsteps
    · rw [ite_eq_right h0] at hs ⊢
      rcases hs with ⟨H, ext, rest, envD, F, hEnv, hInv, hSp, hm, hK⟩
      refine ⟨H, ext, rest, envD, F, hEnv, hInv, hSp, hm,
        fun ok err H' ext' envD' m' hle hFext hNew hSp' hEnv' hInv' hm' => ?_⟩
      cases ok
      · have h1 := hK err H' ext' envD' m' hle hFext hNew hSp' hEnv' hInv' hm'
        clear hK; sym => fsteps
      · have h1 := hK 0#32 H' ext' envD' m' hle hFext hNew hSp' hEnv' hInv' hm'
        clear hK; sym => fsteps

end

#assert_std3 v2EnvAddQuotSpec
#assert_std3 v2EnvAddQuotSpec_mono
#assert_std3 sfCanonΓL1_has_v2_env_add_quot

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignPostLeavesQuot
