/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpUnfold
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCompiled
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.C0StepRules
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-D Unified Zero-Mock Exact-`LkRcAcc` + 19-Rule `IsDefEqCastB` Master Discharge
(`SingleFile/UnivTcCicUnifiedWp`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) top-level Wave-D unification module
combining:
- **`SF-2a1`** (`248`-fn real compiled `lkUnivRtCoreEnv` + `LkRuntimeCoreSpecs`),
- **`SF-2a2`** (`801`-fn real compiled `sfLowerCompiledEnv Ψ` over `LkTwoZoneExtInv`),
- **`SF-2b2`** (exact ST refcount accounting `LkRcAcc` + unconditional `lk_dec_ext_uncond_wp`),
- **`SF-4a`** (bounded-8 Live Mode-V `NativeBinCb` soundness `lk_sf_native_bin_cb_sound_bounded8`),
- **`SF-C2`** (19-rule `IsDefEqCastB` + polymorphic
  `SfUnifiedFrame := (BitVec 64 → Nat) × AllocMap × (Mem 64 → Prop)`),

completely eliminating **`SfC3CoreRcAllocBridge`**, **`SfMapEvictSafe`**, and **`LkDecDropSafe`**!

Exports:
1. **`sfUnifiedCompiledEnv Ψ` & `sfUnifiedCompiledEnv_sound`**: extends `sfLowerCompiledEnv Ψ`
   with `14` exact-RC / zero-`hNoSyn` spec rows (`lk_expr_eq_core`, `lk_expr_eqv`, `lk_nat_sub`,
   `lk_tc_is_nat_succ`, `lk_expr_map_rehash`, `lk_expr_map_insert`, `lk_expr_map_find`,
   `lk_expr_pset_contains_ordered`, `lk_expr_pset_contains`, `lk_expr_pset_insert`,
   `lk_tc_unfold_definition_core`, `lk_tc_unfold_definition`, `lk_sf_tc_unfold_app_spine`,
   `lk_sf_tc_unfold_definition`) backed 100% by the **EXACT SAME `801`-fn `sfLowerCompiledMod`**
   (`0` mocks, `0` externs, `0` exits!).
2. **`SfUnifiedTcLowerCicBundle` + `sfUnifiedTcLowerCicBundle_of_env` +
   `sfUnifiedTcLowerCicBundle_compiled`**: discharges ALL `66` leaf fields (`32` Core: `13`
   structural `inv_*` + `19` Runtime/Core externs; `34` State: `24` State/Env/Lit/LocalCtx/Cache/
   AccelHook/Unfold externs + `10` companion `SF-2a1` externs) directly on `sfUnifiedCompiledEnv Ψ`
   with **ZERO `hNoSyn`**!
3. **`sfUnifiedTcLowerCicBundle_nativeBinCb8`**: direct `SF-4a` Live Mode-V binary-hook wiring.
4. **`sfUnifiedTcInvAt_to_univTcZoneInv`**: explicit `SF-2a1` unification bridge.
5. **`sfUnifiedCicMeta_empty`**: zero-assumption 19-rule `SfUnifiedCicMeta` on `LkEnv.empty` /
   `VEnv.empty`.
6. **`tcLowerCicInvH_dec_drop_unscoped_obstruction`**: candid obstruction theorem proving why raw
   unscoped `TcLowerCicInvH.dec_drop_ok` (with arbitrary `S := fun _ => False` and fixed `Fr`) is
   unsatisfiable for real freeing `lk_dec`, justifying exact `LkRcAcc`
   `(rcAdd1 R o, A, F) → (R, A, F)`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWp

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.Cert
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge2
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsContainers
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ExprEq
open LeanQbe.T.Examples.LeanKernel.Core.ExprMap
open LeanQbe.T.Examples.LeanKernel.Core.Cert
open LeanQbe.T.Examples.LeanKernel.Core.FullCert
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsExpr
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgReplace
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel2
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel5
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel6Base
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel6
open LeanQbe.T.Examples.LeanKernel.Core.ProofsLevelCanonicalBase
open LeanQbe.T.Examples.LeanKernel.Core.ProofsLevelCanonicalMain
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgCommon
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgPset
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprEq
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprMap
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprHelpers
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.CertSegs
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
open LeanQbe.T.Examples.LeanKernel.Env.ProofsEnv
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaSound
open LeanQbe.T.Examples.LeanKernel.Spec.CallSafeAdequacy
open LeanQbe.T.Examples.LeanKernel.Accel.Qbe3WpKernelSound
open LeanQbe.T.Examples.LeanKernel.TypeChecker.State
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LiveAccelWp
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinCb
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCtors
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBridges
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpMaps
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpState
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCompiled
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpExprEq
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpState
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpNatSub
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpMapRc
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpCache
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpUnfold
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcCicUnifiedWp leaked arch imports: {arch.toList}"

public section

/-! ## 1. Closed Zero-Mock Unified Compiled Environment (`sfUnifiedCompiledEnv Ψ`) -/

/-- Unified zero-mock callee specification bundle joining `SF-2a1` (`LkRuntimeCoreSpecs`),
`SF-2a2` (`SfLowerCalleeEnv`), `LkTwoZoneExtInv` Runtime/Core specs, zero-`hNoSyn` `lk_expr_eqv`
+ map/pset specs, and exact-`LkRcAcc` `nat_sub` / `is_nat_succ` / `map_rehash` / `map_insert` /
`unfold` specs. -/
structure SfUnifiedCompiledCalleeEnv (Γ : Env) (Ψ : CodeSpecEnv) : Prop where
  hRtCore : LkRuntimeCoreSpecs Γ
  hLower : SfLowerCalleeEnv Γ Ψ
  hDecExt : Γ.Has "lk_dec" lkDecExtCoreSpec
  hLvlMkSuccExt : Γ.Has "lk_level_mk_succ" lkLevelMkSuccExtSpec
  hMkSortExt : Γ.Has "lk_expr_mk_sort" lkExprMkSortExtSpec
  hExprEqvHeap : Γ.Has "lk_expr_eqv" lkExprEqvHeapSpec
  hNatSubRc : Γ.Has "lk_nat_sub" lkNatSubRcTwoZoneExtSpec
  hNatSuccRc : Γ.Has "lk_tc_is_nat_succ"
    (lkTcIsNatSuccLiveSpec lkNatSubRcTwoZoneExtSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec)
  hMapRehRc : Γ.Has "lk_expr_map_rehash" lkExprMapRehashRcSpec
  hMapInsRc : Γ.Has "lk_expr_map_insert" (lkExprMapInsertRcLiveSpec lkDecExtCoreSpec)
  hMapFindRc : Γ.Has "lk_expr_map_find" lkExprMapFindRcLiveSpec
  hPsetContRc : Γ.Has "lk_expr_pset_contains" lkExprPsetContainsRcLiveSpec
  hPsetInsRc : Γ.Has "lk_expr_pset_insert" lkExprPsetInsertRcLiveSpec
  hUnfoldPlainRc : Γ.Has "lk_tc_unfold_definition" SfUnifiedUnfoldDefPlainSpec
  hSfUnfoldRc : Γ.Has "lk_sf_tc_unfold_definition" (SfUnifiedUnfoldDefSpec Ψ)

/-- The `14` real compiled C0/C++0 functions (ALL ALREADY inside the exact same `801`-fn
`sfLowerCompiledMod`!) given zero-`hNoSyn` / exact-`LkRcAcc` / exact-`sfMapSlotRc` WP specs. -/
@[expose] def sfUnifiedExtraFns : List Fn :=
  [ lk_expr_eq_core, lk_expr_eqv, lk_nat_sub, lk_tc_is_nat_succ, lk_expr_map_rehash
  , lk_expr_map_insert, lk_expr_map_find, lk_expr_pset_contains_ordered, lk_expr_pset_contains
  , lk_expr_pset_insert, lk_tc_unfold_definition_core, lk_tc_unfold_definition
  , lk_sf_tc_unfold_app_spine, lk_sf_tc_unfold_definition ]

/-- Exact-RC / zero-`hNoSyn` specification table for the `14` functions in `sfUnifiedExtraFns`. -/
@[expose] def sfUnifiedExtraSpecs (Ψ : CodeSpecEnv) : List SpecEntry :=
  [ ⟨"lk_expr_eq_core", [i64, i64, i64, i64, i32], [i32], lkExprEqCoreHeapSpec, false⟩
  , ⟨"lk_expr_eqv", [i64, i64, i64, i64], [i32], lkExprEqvHeapSpec, false⟩
  , ⟨"lk_nat_sub", [i64, i64, i64, i64], [i64], lkNatSubRcTwoZoneExtSpec, false⟩
  , ⟨"lk_tc_is_nat_succ", [i64, i64], [i64],
      lkTcIsNatSuccLiveSpec lkNatSubRcTwoZoneExtSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec, false⟩
  , ⟨"lk_expr_map_rehash", [i64, i64, i64], [i64], lkExprMapRehashRcSpec, false⟩
  , ⟨"lk_expr_map_insert", [i64, i64, i64, i64, i64], [i32],
      lkExprMapInsertRcLiveSpec lkDecExtCoreSpec, false⟩
  , ⟨"lk_expr_map_find", [i64, i64, i64, i64], [i64], lkExprMapFindRcLiveSpec, false⟩
  , ⟨"lk_expr_pset_contains_ordered", [i64, i64, i64, i64, i64], [i32],
      lkExprPsetContainsOrderedRcLiveSpec, false⟩
  , ⟨"lk_expr_pset_contains", [i64, i64, i64, i64, i64], [i32],
      lkExprPsetContainsRcLiveSpec, false⟩
  , ⟨"lk_expr_pset_insert", [i64, i64, i64, i64, i64], [i32],
      lkExprPsetInsertRcLiveSpec, false⟩
  , ⟨"lk_tc_unfold_definition_core", [i64, i64], [i64], SfUnifiedUnfoldCoreSpec, false⟩
  , ⟨"lk_tc_unfold_definition", [i64, i64], [i64], SfUnifiedUnfoldDefPlainSpec, false⟩
  , ⟨"lk_sf_tc_unfold_app_spine", [i64, i64], [i64],
      lkSfTcUnfoldAppSpineSpec SfUnifiedUnfoldCoreSpec lkDecExtCoreSpec
        (lkApplyRevArgsLiveSpec lkExprMkAppExtSpec), false⟩
  , ⟨"lk_sf_tc_unfold_definition", [i64, i64], [i64], SfUnifiedUnfoldDefSpec Ψ, false⟩ ]

/-- **Closed Zero-Mock Unified Compiled Environment (`sfUnifiedCompiledEnv Ψ`)**:
extends `sfLowerCompiledEnv Ψ` with `sfUnifiedExtraSpecs Ψ`, backed 100% by the exact same
`801`-fn `sfLowerCompiledMod` (`0` mocks, `0` externs, `0` exits!). -/
abbrev sfUnifiedCompiledEnv (Ψ : CodeSpecEnv) : Env :=
  envOr (sfLowerCompiledEnv Ψ) (Env.ofTable (sfUnifiedExtraSpecs Ψ))

end

/-! ## 2. Private `SpecMono` & Soundness Helpers for `sfUnifiedCompiledEnv` -/

private theorem func_wp_to_wpRoInd_u {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {as rs : List Ty} {f : Func as rs} {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.wp Γ f xs m Q X) : Func.wpRoInd ro Γ Ψ f xs m Q X :=
  wpRoInd_conseq
    ⟨⟨fun _ _ h0 => by simp [RoState.empty] at h0,
      fun _ _ h0 => by simp [RoState.empty] at h0⟩,
     fun _ _ h0 => by simp [RoState.empty] at h0⟩
    (fun _ _ _ _ _ _ _ hg => hg) (fun _ _ _ _ _ _ _ hp => False.elim hp)
    (fun _ _ hq => hq) (fun _ _ _ _ hx => hx) _ m ((wp_iff_wpRoInd_empty _ m).mp h)

private theorem envOfTable_impl_sound_u {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {fs : List Fn} {tbl : List SpecEntry} (hok : TableImplRoInd ro Γ Ψ fs tbl) :
    ∀ nm as bs xs m Q X, Env.ofTable tbl nm as bs xs m Q X →
      ∃ f ∈ fs, f.name = nm ∧ ∃ (has : f.as = as) (hrs : f.rs = bs),
        Func.wpRoInd ro Γ Ψ f.body (has ▸ xs) m (fun r m' => Q (hrs ▸ r) m') X := by
  induction tbl generalizing fs with
  | nil => intro _ _ _ _ _ _ _ h; exact False.elim h
  | cons e es ih =>
    cases fs with
    | nil => exact False.elim hok
    | cons f fs' =>
      obtain ⟨⟨hnm, has0, hrs0, hwp⟩, hrest⟩ := hok
      intro nm as bs xs m Q X h
      rcases h with ⟨⟨rfl, rfl, rfl⟩, heff⟩ | ⟨_, htail⟩
      · exact ⟨f, List.mem_cons_self, hnm, has0, hrs0, hwp xs m Q X heff⟩
      · obtain ⟨f', hf', hfn, has', hrs', hwp'⟩ := ih hrest nm as bs xs m Q X htail
        exact ⟨f', List.mem_cons_of_mem _ hf', hfn, has', hrs', hwp'⟩

private theorem sfUnifiedExtraSpecs_nodup (Ψ : CodeSpecEnv) :
    ((sfUnifiedExtraSpecs Ψ).map SpecEntry.name).Nodup := by
  have hEq : (sfUnifiedExtraSpecs Ψ).map SpecEntry.name =
      [ "lk_expr_eq_core", "lk_expr_eqv", "lk_nat_sub", "lk_tc_is_nat_succ", "lk_expr_map_rehash"
      , "lk_expr_map_insert", "lk_expr_map_find", "lk_expr_pset_contains_ordered"
      , "lk_expr_pset_contains", "lk_expr_pset_insert", "lk_tc_unfold_definition_core"
      , "lk_tc_unfold_definition", "lk_sf_tc_unfold_app_spine", "lk_sf_tc_unfold_definition" ] :=
    rfl
  rw [hEq]; decide

private theorem sat_append_split_u {Γ : Env} {s1 s2 : List SpecEntry}
    (h : Γ.Sat (s1 ++ s2)) : Γ.Sat s1 ∧ Γ.Sat s2 :=
  ⟨fun e he => h e (List.mem_append_left s2 he),
   fun e he => h e (List.mem_append_right s1 he)⟩

private theorem has_of_sat_mem_u {Γ : Env} {tbl : List SpecEntry} (hSat : Γ.Sat tbl)
    {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (hmem : ⟨nm, as, bs, S, false⟩ ∈ tbl) : Γ.Has nm S :=
  Env.Sat.has_of_noExit_false hSat hmem rfl

local macro "mem_spec_u" tbl:ident : tactic =>
  `(tactic| (dsimp only [$tbl:ident]
             repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))

private theorem lkExprMapInsertAfterRcLiveSpec_mono_u {SDec : Spec [i64, i64] [i32]}
    (hDecM : SpecMono SDec) {rt pool p key val m Q1 Q2}
    (h : lkExprMapInsertAfterRcLiveSpec SDec rt pool p key val m Q1)
    (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkExprMapInsertAfterRcLiveSpec SDec rt pool p key val m Q2 := by
  rcases h with ⟨M, H, keyOf, kExpr, regs, live, rm, addrs, entries, cap, len, es, ac, R,
    mR, hwf, hcap, hent, hes, hlt, hm1, hmR, hk, hSlots, hOom, hEmp, hUpd⟩
  exact ⟨M, H, keyOf, kExpr, regs, live, rm, addrs, entries, cap, len, es, ac, R, mR,
    hwf, hcap, hent, hes, hlt, hm1, hmR, hk, hSlots,
    fun regs' m' hg hm' => himp _ _ (hOom regs' m' hg hm'),
    fun dst hdst regs' m2 hs hg hm2 =>
      lkCps_mono lkIncSpec_mono (hEmp dst hdst regs' m2 hs hg hm2) fun () m3 ⟨R3, hm3, hI2⟩ =>
        ⟨R3, hm3, lkCps_mono lkIncSpec_mono hI2 fun () m4 ⟨R4, hm4, hFin⟩ =>
          ⟨R4, hm4, fun m5 hm5 => himp _ _ (hFin m5 hm5)⟩⟩,
    fun dst hdst regs' m2 hs hkh heq hg hm2 =>
      lkCps_mono lkIncSpec_mono (hUpd dst hdst regs' m2 hs hkh heq hg hm2)
        fun () m3 ⟨R3, hm3, hD⟩ =>
          ⟨R3, hm3, fun m4 hm4 => lkCps_mono hDecM (hD m4 hm4) fun _ m5 hq => himp _ _ hq⟩⟩

private theorem lkExprMapInsertRcLiveSpec_mono {SDec : Spec [i64, i64] [i32]}
    (hDecM : SpecMono SDec) : SpecMono (lkExprMapInsertRcLiveSpec SDec) := by
  rintro ⟨rt, pool, p, key, val, ⟨⟩⟩ m Q1 Q2 _ _ ⟨entries, cap, len, R0, hm0, hbr⟩ himp
  refine ⟨entries, cap, len, R0, hm0, ?_⟩
  by_cases hc0 : cap = 0#64
  · rw [ite_eq_left hc0] at hbr ⊢
    refine lkCps_mono lkExprMapRehashRcSpec_mono hbr fun (ok, ()) m1 h1 => ?_; dsimp only at h1 ⊢
    by_cases hok : ok = 0#64
    · rw [ite_eq_left hok] at h1 ⊢; exact himp _ _ h1
    · rw [ite_eq_right hok] at h1 ⊢; exact lkExprMapInsertAfterRcLiveSpec_mono_u hDecM h1 himp
  · rw [ite_eq_right hc0] at hbr ⊢
    by_cases hgr : cap.ult ((len + 1#64) * 2#64) = true
    · rw [ite_eq_left hgr] at hbr ⊢
      refine lkCps_mono lkExprMapRehashRcSpec_mono hbr fun (ok, ()) m1 h1 => ?_; dsimp only at h1 ⊢
      by_cases hok : ok = 0#64
      · rw [ite_eq_left hok] at h1 ⊢; exact himp _ _ h1
      · rw [ite_eq_right hok] at h1 ⊢; exact lkExprMapInsertAfterRcLiveSpec_mono_u hDecM h1 himp
    · rw [ite_eq_right hgr] at hbr ⊢; exact lkExprMapInsertAfterRcLiveSpec_mono_u hDecM hbr himp

private theorem lkSfEnvFindRtLocalSpec_mono_u : SpecMono lkSfEnvFindRtLocalSpec := by
  rintro ⟨rt, pool, envP, nm, ⟨⟩⟩ m Q1 Q2 _ _ h himp
  dsimp only [lkSfEnvFindRtLocalSpec, lkSfEnvFindLocalSpec] at h ⊢
  by_cases h0 : envP = 0#64 ∨ nm = 0#64
  · rw [ite_eq_left h0] at h ⊢; exact himp _ _ h
  · rw [ite_eq_right h0] at h ⊢
    rcases h with ⟨es, cap, R1, hm1, hbr⟩; refine ⟨es, cap, R1, hm1, ?_⟩
    by_cases hne : cap ≠ 0#64 ∧ es ≠ 0#64
    · rw [ite_eq_left hne] at hbr ⊢
      rcases hbr with ⟨slots, kns, qnm, Rs, h1, h2, h3, h4, h5, h6, hQ⟩
      refine ⟨slots, kns, qnm, Rs, h1, h2, h3, h4, h5, h6, ?_⟩
      cases hfl : lkEnvFindSlot slots kns qnm.hash qnm (cap - 1#64)
          (qnm.hash &&& (cap - 1#64)) cap.toNat <;> (rw [hfl] at hQ; exact himp _ _ hQ)
    · rw [ite_eq_right hne] at hbr ⊢; exact himp _ _ hbr

private theorem lkTcIsDeltaSpec_mono_u {SF : Spec [i64, i64, i64, i64] [i64]} (hSF : SpecMono SF) :
    SpecMono (lkTcIsDeltaSpec SF) := by
  rintro ⟨tc, e, ⟨⟩⟩ m Q1 Q2 _ _ h himp
  dsimp only [lkTcIsDeltaSpec] at h ⊢
  refine lkCps_mono lkExprGetAppFnSpec_mono h fun (f, ()) _ h1 => ?_
  refine lkCps_mono lkObjTagSpec_mono h1 fun (t, ()) _ h2 => ?_; dsimp only at h2 ⊢
  by_cases ht : t ≠ 4#32
  · rw [ite_eq_left ht] at h2 ⊢; exact himp _ _ h2
  · rw [ite_eq_right ht] at h2 ⊢
    rcases h2 with ⟨st, envP, R1, hm1, h3⟩; refine ⟨st, envP, R1, hm1, ?_⟩
    by_cases he : envP = 0#64
    · rw [ite_eq_left he] at h3 ⊢; exact himp _ _ h3
    · rw [ite_eq_right he] at h3 ⊢
      rcases h3 with ⟨rt, pool, R2, hm2, h4⟩; refine ⟨rt, pool, R2, hm2, ?_⟩
      refine lkCps_mono lkCtorGetSpec_mono h4 fun (nm, ()) _ h5 => ?_
      refine lkCps_mono hSF h5 fun (ci, ()) _ h6 => ?_; dsimp only at h6 ⊢
      by_cases hci : ci = 0#64
      · rw [ite_eq_left hci] at h6 ⊢; exact himp _ _ h6
      · rw [ite_eq_right hci] at h6 ⊢
        refine lkCps_mono lkCinfoHasValueSpec_mono h6 fun (hv, ()) _ h7 => ?_
        dsimp only at h7 ⊢
        by_cases hhv : hv = 0#32
        · rw [ite_eq_left hhv] at h7 ⊢; exact himp _ _ h7
        · rw [ite_eq_right hhv] at h7 ⊢
          refine lkCps_mono lkCtorGetSpec_mono h7 fun (us, ()) _ h8 => ?_
          refine lkCps_mono lkListLengthSpec_mono h8 fun (ul, ()) _ h9 => ?_
          refine lkCps_mono lkCinfoNumLParamsSpec_mono h9 fun (nl, ()) _ h10 => ?_
          dsimp only at h10 ⊢
          by_cases hne : ul ≠ nl
          · rw [ite_eq_left hne] at h10 ⊢; exact himp _ _ h10
          · rw [ite_eq_right hne] at h10 ⊢; exact himp _ _ h10

private theorem lkExprMapFindRcLiveSpec_mono_u : SpecMono lkExprMapFindRcLiveSpec := by
  rintro ⟨rt, pool, p, key, ⟨⟩⟩ m Q1 Q2 _ _
    ⟨M, H, keyOf, kExpr, regs, live, rm, addrs, entries, cap, len, es, ac, R, mR,
      hwf, hm0, hmR, hk, hSlots, hQ⟩ himp
  exact ⟨M, H, keyOf, kExpr, regs, live, rm, addrs, entries, cap, len, es, ac, R, mR,
    hwf, hm0, hmR, hk, hSlots, fun r regs' m' hg hm' hr => himp _ _ (hQ r regs' m' hg hm' hr)⟩

private theorem lkExprInstantiateLParamsExtSpec_mono_u :
    SpecMono lkExprInstantiateLParamsExtSpec := by
  rintro ⟨rt, pool, eP, lpP, lvP, ⟨⟩⟩ m Q1 Q2 _ _ h himp
  rcases h with ⟨σ, W, L, E, s0, ext, e, lps, lvs, F, h1, h2, h3, h4, h5, h6, h7, h8, hm, hQ⟩ |
      ⟨H, ext, e, lps, lvs, F, h1, h2, h3, h4, h5, h6, hm, hQ⟩
  · left
    exact ⟨σ, W, L, E, s0, ext, e, lps, lvs, F, h1, h2, h3, h4, h5, h6, h7, h8, hm,
      fun r s' m' hs hP hm' => himp _ _ (hQ r s' m' hs hP hm')⟩
  · right
    exact ⟨H, ext, e, lps, lvs, F, h1, h2, h3, h4, h5, h6, hm, fun m' hm' => himp _ _ (hQ m' hm')⟩

private theorem lkTcUnfoldCoreLiveSpec_mono_u {SDelta : Spec [i64, i64] [i64]}
    {SMapFind : Spec [i64, i64, i64, i64] [i64]}
    {SInstLp : Spec [i64, i64, i64, i64, i64] [i64]}
    {SMapIns : Spec [i64, i64, i64, i64, i64] [i32]} {SDec : Spec [i64, i64] [i32]}
    (hDeltaM : SpecMono SDelta) (hMapFindM : SpecMono SMapFind) (hInstLpM : SpecMono SInstLp)
    (hMapInsM : SpecMono SMapIns) (hDecM : SpecMono SDec) :
    SpecMono (lkTcUnfoldCoreLiveSpec SDelta SMapFind SInstLp SMapIns SDec) := by
  rintro ⟨tc, e, ⟨⟩⟩ m Q1 Q2 _ _ h himp
  dsimp only [lkTcUnfoldCoreLiveSpec] at h ⊢
  refine lkCps_mono lkObjTagSpec_mono h fun (t, ()) _ h1 => ?_; dsimp only at h1 ⊢
  by_cases ht : t ≠ 4#32
  · rw [ite_eq_left ht] at h1 ⊢; exact himp _ _ h1
  · rw [ite_eq_right ht] at h1 ⊢
    refine lkCps_mono hDeltaM h1 fun (ci, ()) _ h2 => ?_; dsimp only at h2 ⊢
    by_cases hci : ci = 0#64
    · rw [ite_eq_left hci] at h2 ⊢; exact himp _ _ h2
    · rw [ite_eq_right hci] at h2 ⊢
      rcases h2 with ⟨st, rt, pool, R, hm, h3⟩; refine ⟨st, rt, pool, R, hm, ?_⟩
      refine lkCps_mono lkCtorGetSpec_mono h3 fun (us, ()) _ h4 => ?_; dsimp only at h4 ⊢
      by_cases hsc : (us &&& 1#64) = 0#64
      · rw [ite_eq_left hsc] at h4 ⊢
        refine lkCps_mono lkTcSyncEnvSpec_mono h4 fun () _ h5 => ?_
        refine lkCps_mono hMapFindM h5 fun (hit, ()) _ h6 => ?_; dsimp only at h6 ⊢
        by_cases h2h : hit = 2#64
        · rw [ite_eq_left h2h] at h6 ⊢
          exact lkCps_mono lkTcSetErrSpec_mono h6 fun () _ hq => himp _ _ hq
        · rw [ite_eq_right h2h] at h6 ⊢
          by_cases hne0 : hit ≠ 0#64
          · rw [ite_eq_left hne0] at h6 ⊢
            exact lkCps_mono lkIncSpec_mono h6 fun () _ hq => himp _ _ hq
          · rw [ite_eq_right hne0] at h6 ⊢
            refine lkCps_mono lkCinfoValueOrNullSpec_mono h6 fun (val, ()) _ h7 => ?_
            refine lkCps_mono (lkCinfoCValFieldSpec_mono 1) h7 fun (lps, ()) _ h8 => ?_
            refine lkCps_mono hInstLpM h8 fun (res, ()) _ h9 => ?_; dsimp only at h9 ⊢
            by_cases hr0 : res = 0#64
            · rw [ite_eq_left hr0] at h9 ⊢
              exact lkCps_mono lkTcSetErrSpec_mono h9 fun () _ hq => himp _ _ hq
            · rw [ite_eq_right hr0] at h9 ⊢
              refine lkCps_mono hMapInsM h9 fun (ins, ()) _ h10 => ?_; dsimp only at h10 ⊢
              by_cases hi2 : ins = 2#32
              · rw [ite_eq_left hi2] at h10 ⊢
                exact lkCps_mono hDecM h10 fun _ _ h11 =>
                  lkCps_mono lkTcSetErrSpec_mono h11 fun () _ hq => himp _ _ hq
              · rw [ite_eq_right hi2] at h10 ⊢; exact himp _ _ h10
      · rw [ite_eq_right hsc] at h4 ⊢
        exact lkCps_mono lkCinfoValueOrNullSpec_mono h4 fun (val, ()) _ h5 =>
          lkCps_mono lkIncSpec_mono h5 fun () _ hq => himp _ _ hq

private theorem lkApplyRevArgsLiveSpec_mono_u {SMkApp : Spec [i64, i64, i64] [i64]}
    (hMkAppM : SpecMono SMkApp) : SpecMono (lkApplyRevArgsLiveSpec SMkApp) := by
  have hLoop : ∀ rem rt raw cur m Q1 Q2,
      lkApplyRevArgsLiveLoop SMkApp rt raw rem cur Q1 m → (∀ r m', Q1 r m' → Q2 r m') →
      lkApplyRevArgsLiveLoop SMkApp rt raw rem cur Q2 m := by
    intro rem; induction rem with
    | zero => intro _ _ _ _ _ _ h himp; exact himp _ _ h
    | succ r ih =>
      intro rt raw cur m Q1 Q2 ⟨arg, R0, hm0, hInc⟩ himp
      exact ⟨arg, R0, hm0, lkCps_mono lkIncSpec_mono hInc fun () _ hApp =>
        lkCps_mono hMkAppM hApp fun (nxt, ()) _ hbr => by
          dsimp only at hbr ⊢; by_cases h0 : nxt = 0#64
          · rw [ite_eq_left h0] at hbr ⊢; exact himp _ _ hbr
          · rw [ite_eq_right h0] at hbr ⊢; exact ih _ _ _ _ _ _ hbr himp⟩
  rintro ⟨rt, f, data, sz, ⟨⟩⟩ m Q1 Q2 _ _ ⟨hlt, hL⟩ himp
  exact ⟨hlt, hLoop sz.toNat rt data f m Q1 Q2 hL himp⟩

private theorem lkSfTcUnfoldAppSpineSpec_mono_u {SUnfoldCore : Spec [i64, i64] [i64]}
    {SDec : Spec [i64, i64] [i32]} {SRevApp : Spec [i64, i64, i64, i64] [i64]}
    (hUCoreM : SpecMono SUnfoldCore) (hDecM : SpecMono SDec) (hRevAppM : SpecMono SRevApp) :
    SpecMono (lkSfTcUnfoldAppSpineSpec SUnfoldCore SDec SRevApp) := by
  rintro ⟨tc, e, ⟨⟩⟩ m Q1 Q2 _ _ ⟨st, rt, R0, hm0, h1⟩ himp
  refine ⟨st, rt, R0, hm0, lkCps_mono lkExprGetAppFnSpec_mono h1 fun (f0, ()) _ h2 =>
    lkCps_mono hUCoreM h2 fun (f, ()) _ h3 => ?_⟩
  dsimp only at h3 ⊢; by_cases hf0 : f = 0#64
  · rw [ite_eq_left hf0] at h3 ⊢; exact himp _ _ h3
  · rw [ite_eq_right hf0] at h3 ⊢
    refine lkCps_mono lkExprGetAppNumArgsSpec_mono h3 fun (n, ()) _ h4 => ?_; dsimp only at h4 ⊢
    have hContM : ∀ data sz ret m4,
        (if ret = 0#64 then
          lkCps lkTcSetErrSpec (tc, 15#32, 0#64, 0#64, 0#64, ()) (fun () =>
          lkCps lkTcU64VecFreeSpec (rt, data, ()) (fun () =>
          lkCps SDec (rt, f, ()) (fun _ m7 => Q1 (0#64, ()) m7))) m4
        else
          lkCps SRevApp (rt, f, data, sz, ()) (fun (out, ()) m5 =>
            if out = 0#64 then
              lkCps lkTcSetErrSpec (tc, 15#32, 0#64, 0#64, 0#64, ()) (fun () =>
              lkCps lkTcU64VecFreeSpec (rt, data, ()) (fun () =>
              lkCps SDec (rt, 1#64, ()) (fun _ m8 => Q1 (0#64, ()) m8))) m5
            else
              lkCps lkTcU64VecFreeSpec (rt, data, ()) (fun () =>
              lkCps SDec (rt, 1#64, ()) (fun _ m7 => Q1 (out, ()) m7)) m5) m4) →
        (if ret = 0#64 then
          lkCps lkTcSetErrSpec (tc, 15#32, 0#64, 0#64, 0#64, ()) (fun () =>
          lkCps lkTcU64VecFreeSpec (rt, data, ()) (fun () =>
          lkCps SDec (rt, f, ()) (fun _ m7 => Q2 (0#64, ()) m7))) m4
        else
          lkCps SRevApp (rt, f, data, sz, ()) (fun (out, ()) m5 =>
            if out = 0#64 then
              lkCps lkTcSetErrSpec (tc, 15#32, 0#64, 0#64, 0#64, ()) (fun () =>
              lkCps lkTcU64VecFreeSpec (rt, data, ()) (fun () =>
              lkCps SDec (rt, 1#64, ()) (fun _ m8 => Q2 (0#64, ()) m8))) m5
            else
              lkCps lkTcU64VecFreeSpec (rt, data, ()) (fun () =>
              lkCps SDec (rt, 1#64, ()) (fun _ m7 => Q2 (out, ()) m7)) m5) m4) := by
      intro data sz ret m4 hC; by_cases hr0 : ret = 0#64
      · rw [ite_eq_left hr0] at hC ⊢
        exact lkCps_mono lkTcSetErrSpec_mono hC fun () _ h' =>
          lkCps_mono lkTcU64VecFreeSpec_mono h' fun () _ h'' =>
            lkCps_mono hDecM h'' fun _ _ hq => himp _ _ hq
      · rw [ite_eq_right hr0] at hC ⊢
        refine lkCps_mono hRevAppM hC fun (out, ()) _ h' => ?_; dsimp only at h' ⊢
        by_cases ho0 : out = 0#64
        · rw [ite_eq_left ho0] at h' ⊢
          exact lkCps_mono lkTcSetErrSpec_mono h' fun () _ h'' =>
            lkCps_mono lkTcU64VecFreeSpec_mono h'' fun () _ h''' =>
              lkCps_mono hDecM h''' fun _ _ hq => himp _ _ hq
        · rw [ite_eq_right ho0] at h' ⊢
          exact lkCps_mono lkTcU64VecFreeSpec_mono h' fun () _ h'' =>
            lkCps_mono hDecM h'' fun _ _ hq => himp _ _ hq
    by_cases hn0 : n = 0#64
    · rw [ite_eq_left hn0] at h4 ⊢; exact hContM 0#64 0#64 e _ h4
    · rw [ite_eq_right hn0] at h4 ⊢
      refine lkCps_mono lkTcU64VecAllocSpec_mono h4 fun (raw, ()) _ h5 => ?_; dsimp only at h5 ⊢
      by_cases hraw0 : raw = 0#64
      · rw [ite_eq_left hraw0] at h5 ⊢; exact hContM 0#64 0#64 0#64 _ h5
      · rw [ite_eq_right hraw0] at h5 ⊢
        exact lkCps_mono lkTcU64VecFillRevSpec_mono h5 fun (hd, ()) _ h6 => hContM raw n hd _ h6

private theorem lkDecCoreSpec_mono_u : SpecMono lkDecCoreSpec := by
  rintro ⟨rt, o, ⟨⟩⟩ m Q1 Q2 _ _ h himp
  rcases h with (h1 | h2) | h3
  · left; left; rcases h1 with ⟨Hh, Hp, F, hm, hbr⟩; refine ⟨Hh, Hp, F, hm, ?_⟩
    rcases hbr with ⟨po, hpo, hq⟩ | ⟨hc, hk⟩ | ⟨eo, H', minCap, hH, hl, hwd, hcap, hk⟩
    · exact Or.inl ⟨po, hpo, himp _ _ hq⟩
    · exact Or.inr (Or.inl ⟨hc, fun m' hcap' hm' => himp _ _ (hk m' hcap' hm')⟩)
    · exact Or.inr (Or.inr ⟨eo, H', minCap, hH, hl, hwd, hcap,
        fun m' hcap' hm' => himp _ _ (hk m' hcap' hm')⟩)
  · left; right; rcases h2 with ⟨Hh, Hp, F, hm, hbr⟩; refine ⟨Hh, Hp, F, hm, ?_⟩
    rcases hbr with ⟨po, hpo, hq⟩ | ⟨hc, hk⟩ | ⟨eo, st, postH, hH, hl, hwd, hk⟩
    · exact Or.inl ⟨po, hpo, himp _ _ hq⟩
    · exact Or.inr (Or.inl ⟨hc, fun m' hm' => himp _ _ (hk m' hm')⟩)
    · exact Or.inr (Or.inr ⟨eo, st, postH, hH, hl, hwd, fun H' m' hp hm' =>
        himp _ _ (hk H' m' hp hm')⟩)
  · right; dsimp only [lkDecNonFreeSpec] at h3 ⊢
    by_cases hs : o = 0#64 ∨ isTaggedScalar o = true
    · rw [ite_eq_left hs] at h3 ⊢; exact himp _ _ h3
    · rw [ite_eq_right hs] at h3 ⊢; rcases h3 with ⟨hdr, R, hnl, hm, hk⟩
      exact ⟨hdr, R, hnl, hm, fun m' hm' => himp _ _ (hk m' hm')⟩

private theorem lkCpp0TryReduceAccelSpec_mono_u {Ψ : CodeSpecEnv}
    (hΨM : ∀ p as bs, SpecMono (Ψ p as bs)) : SpecMono (lkCpp0TryReduceAccelSpec Ψ) := by
  rintro ⟨rt, ctx, hooks, e, ⟨⟩⟩ m Q1 Q2 _ _ h himp
  dsimp only [lkCpp0TryReduceAccelSpec, lkCpp0TryReduceAccelSpecGen] at h ⊢
  by_cases hh : hooks = 0#64
  · rw [ite_eq_left hh] at h ⊢; exact himp _ _ h
  · rw [ite_eq_right hh] at h ⊢
    rcases h with ⟨cb, cbCtx, inH, wpM, hits, misses, rej, R, hm, h1⟩
    refine ⟨cb, cbCtx, inH, wpM, hits, misses, rej, R, hm, ?_⟩
    by_cases hg1 : cb = 0#64 ∨ wpM = 0#32 ∨ inH ≠ 0#32
    · rw [ite_eq_left hg1] at h1 ⊢; exact himp _ _ h1
    · rw [ite_eq_right hg1] at h1 ⊢
      by_cases hg2 : e = 0#64 ∨ isTaggedScalar e = true
      · rw [ite_eq_left hg2] at h1 ⊢; exact fun m' hm' => himp _ _ (h1 m' hm')
      · rw [ite_eq_right hg2] at h1 ⊢; rcases h1 with ⟨eHdr, Re, hmE, h2⟩
        refine ⟨eHdr, Re, hmE, ?_⟩
        by_cases ht5 : eHdr.tag ≠ 5#8
        · rw [ite_eq_left ht5] at h2 ⊢; exact fun m' hm' => himp _ _ (h2 m' hm')
        · rw [ite_eq_right ht5] at h2 ⊢; rcases h2 with ⟨eData, hED, h3⟩
          refine ⟨eData, hED, ?_⟩
          by_cases hgnd : lkDataIsGround eData = false
          · rw [ite_eq_left hgnd] at h3 ⊢; exact fun m' hm' => himp _ _ (h3 m' hm')
          · rw [ite_eq_right hgnd] at h3 ⊢; rcases h3 with ⟨argPtr, Ra, hmA, h4⟩
            refine ⟨argPtr, Ra, hmA, ?_⟩
            by_cases ha0 : argPtr = 0#64 ∨ isTaggedScalar argPtr = true
            · rw [ite_eq_left ha0] at h4 ⊢; exact fun m' hm' => himp _ _ (h4 m' hm')
            · rw [ite_eq_right ha0] at h4 ⊢; rcases h4 with ⟨aHdr, aData, hAD, h5⟩
              refine ⟨aHdr, aData, hAD, ?_⟩
              by_cases hag : lkDataIsGround aData = false
              · rw [ite_eq_left hag] at h5 ⊢; exact fun m' hm' => himp _ _ (h5 m' hm')
              · rw [ite_eq_right hag] at h5 ⊢
                intro m1 hm1
                refine hΨM cb [i64, i64, i64, i64] [i64] _ _ _ _ _ _ (h5 m1 hm1)
                  fun (rawR, ()) m2 ⟨cb', cbCtx', inH', wpM', hits', misses', rej', R2, hm2, h6⟩ =>
                  ⟨cb', cbCtx', inH', wpM', hits', misses', rej', R2, hm2, ?_⟩
                by_cases hr0 : rawR = 0#64
                · rw [ite_eq_left hr0] at h6 ⊢
                  by_cases hc0 : ctx = 0#64
                  · rw [ite_eq_left hc0] at h6 ⊢; exact fun m3 hm3 => himp _ _ (h6 m3 hm3)
                  · rw [ite_eq_right hc0] at h6 ⊢; rcases h6 with ⟨err2, Re2, hmE2, h7⟩
                    refine ⟨err2, Re2, hmE2, ?_⟩
                    by_cases he2 : err2 = 0#32
                    · rw [ite_eq_left he2] at h7 ⊢; exact fun m3 hm3 => himp _ _ (h7 m3 hm3)
                    · rw [ite_eq_right he2] at h7 ⊢; exact fun m3 hm3 => himp _ _ (h7 m3 hm3)
                · rw [ite_eq_right hr0] at h6 ⊢
                  by_cases hsc : isTaggedScalar rawR = true
                  · rw [ite_eq_left hsc] at h6 ⊢; exact fun m3 hm3 => himp _ _ (h6 m3 hm3)
                  · rw [ite_eq_right hsc] at h6 ⊢; rcases h6 with ⟨rHdr, rData, hRD, h7⟩
                    refine ⟨rHdr, rData, hRD, ?_⟩
                    by_cases hrg : lkDataIsGround rData = false
                    · rw [ite_eq_left hrg] at h7 ⊢; intro m3 hm3
                      exact lkDecCoreSpec_mono_u _ _ _ _ _ _ (h7 m3 hm3)
                        fun _ m4 ⟨inH4, R4, hm4, hk5⟩ =>
                          ⟨inH4, R4, hm4, fun m5 hm5 => himp _ _ (hk5 m5 hm5)⟩
                    · rw [ite_eq_right hrg] at h7 ⊢; exact fun m3 hm3 => himp _ _ (h7 m3 hm3)

private theorem lkTcAccelDispatchSpec_mono_u {Ψ : CodeSpecEnv}
    (hΨM : ∀ p as bs, SpecMono (Ψ p as bs)) : SpecMono (lkTcAccelDispatchSpec Ψ) := by
  rintro ⟨tc, e, ⟨⟩⟩ m Q1 Q2 _ _ ⟨hooks, Rh0, hm0, h⟩ himp
  refine ⟨hooks, Rh0, hm0, ?_⟩
  by_cases hh0 : hooks = 0#64
  · rw [ite_eq_left hh0] at h ⊢; exact himp _ _ h
  · rw [ite_eq_right hh0] at h ⊢
    rcases h with ⟨cb, cbCtx, inH, wpM, hits, misses, rej, Rh, hmH, h1⟩
    refine ⟨cb, cbCtx, inH, wpM, hits, misses, rej, Rh, hmH, ?_⟩
    by_cases hg1 : cb = 0#64 ∨ wpM = 0#32 ∨ inH ≠ 0#32
    · rw [ite_eq_left hg1] at h1 ⊢; exact himp _ _ h1
    · rw [ite_eq_right hg1] at h1 ⊢
      by_cases hg2 : e = 0#64 ∨ isTaggedScalar e = true
      · rw [ite_eq_left hg2] at h1 ⊢; exact fun m' hm' => himp _ _ (h1 m' hm')
      · rw [ite_eq_right hg2] at h1 ⊢; rcases h1 with ⟨eHdr, Re, hmE, h2⟩
        refine ⟨eHdr, Re, hmE, ?_⟩
        by_cases ht5 : eHdr.tag ≠ 5#8
        · rw [ite_eq_left ht5] at h2 ⊢; exact fun m' hm' => himp _ _ (h2 m' hm')
        · rw [ite_eq_right ht5] at h2 ⊢; rcases h2 with ⟨eData, hED, h3⟩
          refine ⟨eData, hED, ?_⟩
          by_cases hgnd : lkDataIsGround eData = false
          · rw [ite_eq_left hgnd] at h3 ⊢; exact fun m' hm' => himp _ _ (h3 m' hm')
          · rw [ite_eq_right hgnd] at h3 ⊢; rcases h3 with ⟨st, rt, Rst, hmSt, hMal⟩
            refine ⟨st, rt, Rst, hmSt,
              c0MheapMallocSpec_mono _ _ _ _ _ _ hMal fun (raw, ()) m1 h4 => ?_⟩
            dsimp only at h4 ⊢; by_cases hraw0 : raw = 0#64
            · rw [ite_eq_left hraw0] at h4 ⊢
              exact lkTcSetErrSpec_mono _ _ _ _ _ _ h4 fun () m2 hq => himp _ _ hq
            · rw [ite_eq_right hraw0] at h4 ⊢
              have hAfterM : ∀ m2,
                  lkCpp0TryReduceAccelGatedSpec Ψ (rt, raw, hooks, e, 1#32, ()) m2
                    (fun (r, ()) m3 =>
                      ∃ (fuelOld fuelNew : BitVec 64) (werr : BitVec 32)
                        (e' wcE wcC wcL dcE dcC dcL cenv' cver' : BitVec 64)
                        (uc' pi' cpi' : BitVec 32) (R3 : Mem 64 → Prop),
                        (cell64 (tc + 64#64) fuelOld ⋆
                          TypeChecker.LiveAccelWp.lkWhnfCtxMem raw e' wcE wcC wcL dcE dcC dcL
                            fuelNew werr uc' pi' cpi' cenv' cver' ⋆ R3) m3 ∧
                        ∀ m4, (cell64 (tc + 64#64) fuelNew ⋆ region raw 96 ⋆ R3) m4 →
                          c0MheapFreeSpec (rt, raw, ()) m4
                            (fun () m5 =>
                              if werr ≠ 0#32 then
                                let ec := lkWhnfErrToTcErr werr
                                if r ≠ 0#64 then
                                  lkDecCoreSpec (rt, r, ()) m5 (fun _ m6 =>
                                    lkTcSetErrSpec (tc, ec, 0#64, 0#64, 0#64, ()) m6
                                      (fun () m7 => Q1 (0#64, ()) m7) (fun _ _ _ _ => False))
                                    (fun _ _ _ _ => False)
                                else
                                  lkTcSetErrSpec (tc, ec, 0#64, 0#64, 0#64, ()) m5
                                    (fun () m6 => Q1 (0#64, ()) m6) (fun _ _ _ _ => False)
                              else Q1 (r, ()) m5) (fun _ _ _ _ => False))
                    (fun _ _ _ _ => False) →
                  lkCpp0TryReduceAccelGatedSpec Ψ (rt, raw, hooks, e, 1#32, ()) m2
                    (fun (r, ()) m3 =>
                      ∃ (fuelOld fuelNew : BitVec 64) (werr : BitVec 32)
                        (e' wcE wcC wcL dcE dcC dcL cenv' cver' : BitVec 64)
                        (uc' pi' cpi' : BitVec 32) (R3 : Mem 64 → Prop),
                        (cell64 (tc + 64#64) fuelOld ⋆
                          TypeChecker.LiveAccelWp.lkWhnfCtxMem raw e' wcE wcC wcL dcE dcC dcL
                            fuelNew werr uc' pi' cpi' cenv' cver' ⋆ R3) m3 ∧
                        ∀ m4, (cell64 (tc + 64#64) fuelNew ⋆ region raw 96 ⋆ R3) m4 →
                          c0MheapFreeSpec (rt, raw, ()) m4
                            (fun () m5 =>
                              if werr ≠ 0#32 then
                                let ec := lkWhnfErrToTcErr werr
                                if r ≠ 0#64 then
                                  lkDecCoreSpec (rt, r, ()) m5 (fun _ m6 =>
                                    lkTcSetErrSpec (tc, ec, 0#64, 0#64, 0#64, ()) m6
                                      (fun () m7 => Q2 (0#64, ()) m7) (fun _ _ _ _ => False))
                                    (fun _ _ _ _ => False)
                                else
                                  lkTcSetErrSpec (tc, ec, 0#64, 0#64, 0#64, ()) m5
                                    (fun () m6 => Q2 (0#64, ()) m6) (fun _ _ _ _ => False)
                              else Q2 (r, ()) m5) (fun _ _ _ _ => False))
                    (fun _ _ _ _ => False) := by
                intro m2 hG
                dsimp only [lkCpp0TryReduceAccelGatedSpec, lkCpp0TryReduceAccelGatedSpecGen] at hG ⊢
                rw [ite_eq_right (by decide)] at hG ⊢
                refine lkCpp0TryReduceAccelSpec_mono_u hΨM _ _ _ _ _ _ hG
                  fun (r, ()) m3 ⟨fo, fn, we, e', wE, wC, wL, dE, dC, dL, ce, cv, u, p, cp, R3,
                    hm3, h4'⟩ =>
                  ⟨fo, fn, we, e', wE, wC, wL, dE, dC, dL, ce, cv, u, p, cp, R3, hm3,
                    fun m4 hm4 => c0MheapFreeSpec_mono _ _ _ _ _ _ (h4' m4 hm4) fun () m5 h5 => by
                      dsimp only at h5 ⊢; by_cases hwe : we ≠ 0#32
                      · rw [ite_eq_left hwe] at h5 ⊢; by_cases hr0 : r ≠ 0#64
                        · rw [ite_eq_left hr0] at h5 ⊢
                          exact lkDecCoreSpec_mono_u _ _ _ _ _ _ h5 fun _ m6 h6 =>
                            lkTcSetErrSpec_mono _ _ _ _ _ _ h6 fun () m7 hq => himp _ _ hq
                        · rw [ite_eq_right hr0] at h5 ⊢
                          exact lkTcSetErrSpec_mono _ _ _ _ _ _ h5 fun () m6 hq => himp _ _ hq
                      · rw [ite_eq_right hwe] at h5 ⊢; exact himp _ _ h5⟩
              rcases h4 with ⟨envP, fuel0, R1, h5⟩; refine ⟨envP, fuel0, R1, ?_⟩
              by_cases hep0 : envP = 0#64
              · rw [ite_eq_left hep0] at h5 ⊢; exact ⟨h5.1, fun m2 hm2 => hAfterM m2 (h5.2 m2 hm2)⟩
              · rw [ite_eq_right hep0] at h5 ⊢
                rcases h5 with ⟨envVer, hm1, hk2⟩
                exact ⟨envVer, hm1, fun m2 hm2 => hAfterM m2 (hk2 m2 hm2)⟩

private theorem sfLowerExtraSpecs_nodup_u (Ψ : CodeSpecEnv) :
    ((sfLowerExtraSpecs Ψ).map SpecEntry.name).Nodup := by
  have hEq : (sfLowerExtraSpecs Ψ).map SpecEntry.name =
      [ "lk_drop_children", "lk_dec"
      , "lk_lit_mk_nat", "lk_expr_mk_lit", "lk_name_mk_str", "lk_expr_mk_const", "lk_expr_mk_app"
      , "lk_list_cons", "lk_mk_const_str1", "lk_mk_const_str2", "lk_level_mk_succ"
      , "lk_expr_mk_sort", "lk_nat_sub", "lk_expr_instantiate_lparams", "lk_expr_eq_core"
      , "lk_expr_eqv", "lk_hmap_insert", "lk_level_check_with_vis", "lk_level_check_structural"
      , "lk_str_lit_to_ctor", "lk_expr_map_find", "lk_expr_map_insert"
      , "lk_expr_pset_contains_ordered", "lk_expr_pset_contains", "lk_expr_pset_insert"
      , "lk_lit_type", "lk_is_str_oflist_app"
      , "lk_lctx_find_decl", "lk_lctx_find_decl_fvar"
      , "lk_lctx_is_let_fvar", "lk_lctx_get_let_value", "lk_lctx_whnf_fvar"
      , "lk_sf_env_is_quot_init", "lk_sf_env_find_local", "lk_env_find_rt"
      , "lk_tc_check_level", "lk_tc_is_nat_succ", "lk_tc_is_delta", "lk_apply_rev_args"
      , "lk_tc_unfold_definition_core", "lk_tc_unfold_definition"
      , "lk_sf_tc_unfold_app_spine"
      , "lk_cpp0_try_reduce_accel", "lk_cpp0_try_reduce_accel_gated", "lk_tc_accel_dispatch"
      , "lk_sf_tc_unfold_definition" ] := rfl
  rw [hEq]; decide

private theorem lkTcStateFullCertSpecs_nodup_u :
    (lkTcStateFullCertSpecs.map SpecEntry.name).Nodup :=
  nodup_of_checkAcyclicTrie lkTcStateFullCertMod_checkAcyclicTrie
    (by have h := congrArg (List.map Prod.fst) lkTcStateFullCertSpecs_sigs
        simpa only [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using h)

private theorem lkUnivRtCoreSpecs_nodup_u : (lkUnivRtCoreSpecsTable.map SpecEntry.name).Nodup := by
  have h2 : (lkUnivRtCoreExtraSpecs.map SpecEntry.name).Nodup := by decide
  have hdisj : ∀ nm ∈ lkUnivRtCoreExtraSpecs.map SpecEntry.name,
      nm ∉ lkCoreFullCertSpecs.map SpecEntry.name := by
    have hEq : lkCoreFullCertSpecs.map SpecEntry.name = lkCoreFullCertMod.fns.map Fn.name := by
      have h := congrArg (List.map Prod.fst) lkCoreFullCertSpecs_sigs
      simpa only [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using h
    rw [hEq]; intro nm hnm hmem
    have hchk : (lkCoreFullCertMod.fns.any fun f =>
        f.name == "lk_nat_size_in_bytes" || f.name == "lk_nat_to_u64_sat") = false := by
      t_kernel_rfl
    have hnot := List.any_eq_false.mp hchk
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hmem
    simp only [lkUnivRtCoreExtraSpecs, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hnm
    have hf0 := hnot f hf
    rcases hnm with hEq | hEq <;> simp [hEq] at hf0
  rw [lkUnivRtCoreSpecsTable, List.map_append]
  exact List.nodup_append.mpr
    ⟨lkCoreFullCertSpecs_nodup, h2, fun a ha b hb hab => hdisj b hb (hab ▸ ha)⟩

private theorem sfUnifiedExtraSpecs_tableImplRoInd (ro : RoState) (Ψ : CodeSpecEnv)
    (hΨM : ∀ p as bs, SpecMono (Ψ p as bs)) :
    TableImplRoInd ro (sfUnifiedCompiledEnv Ψ) Ψ sfUnifiedExtraFns (sfUnifiedExtraSpecs Ψ) := by
  let Γ := sfUnifiedCompiledEnv Ψ
  have hLLow : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      (sfLowerCompiledEnv Ψ).Has nm S → Γ.Has nm S :=
    fun h xs m Q X hs => Or.inl (h xs m Q X hs)
  have hLCore : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      lkUnivRtCoreEnv.Has nm S → Γ.Has nm S :=
    fun h => hLLow (fun xs m Q X hs => Or.inl (Or.inl (Or.inl (h xs m Q X hs))))
  have hLRt : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      lkRuntimeCertEnv.Has nm S → Γ.Has nm S :=
    fun h => hLLow (fun xs m Q X hs => Or.inl (Or.inl (Or.inr (h xs m Q X hs))))
  have hLTc : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      lkTcStateFullCertEnv.Has nm S → Γ.Has nm S :=
    fun h => hLLow (fun xs m Q X hs => Or.inl (Or.inr (h xs m Q X hs)))
  have hLExLow : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      (Env.ofTable (sfLowerExtraSpecs Ψ)).Has nm S → Γ.Has nm S :=
    fun h => hLLow (fun xs m Q X hs => Or.inr (h xs m Q X hs))
  have hLExU : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      (Env.ofTable (sfUnifiedExtraSpecs Ψ)).Has nm S → Γ.Has nm S :=
    fun h xs m Q X hs => Or.inr (h xs m Q X hs)
  have hSatCoreAll : lkUnivRtCoreEnv.Sat lkUnivRtCoreSpecsTable :=
    Env.Sat.ofTable_self lkUnivRtCoreSpecs_nodup_u
  obtain ⟨hsatFull, _⟩ := sat_append_split_u hSatCoreAll
  obtain ⟨hF0, hsatEm⟩ := sat_append_split_u hsatFull
  obtain ⟨hF1, _⟩ := sat_append_split_u hF0
  obtain ⟨hF2, hsatAlgB⟩ := sat_append_split_u hF1
  obtain ⟨hsatCore, hsatHm⟩ := sat_append_split_u hF2
  obtain ⟨hC0, hsatStrUp⟩ := sat_append_split_u hsatCore
  obtain ⟨hC1, hsatExpr⟩ := sat_append_split_u hC0
  obtain ⟨hC2, _⟩ := sat_append_split_u hC1
  obtain ⟨hsatMh, hsatObj⟩ := sat_append_split_u hC2
  have hSatRtAll : lkRuntimeCertEnv.Sat lkRuntimeCertSpecs :=
    Env.Sat.ofTable_self lkRuntimeCertSpecs_nodup
  obtain ⟨hR0, _⟩ := sat_append_split_u hSatRtAll
  obtain ⟨hR1, hsatMpz⟩ := sat_append_split_u hR0
  obtain ⟨hR2, _⟩ := sat_append_split_u hR1
  obtain ⟨_, hsatBn⟩ := sat_append_split_u hR2
  have hSatTcAll : lkTcStateFullCertEnv.Sat lkTcStateFullCertSpecs :=
    Env.Sat.ofTable_self lkTcStateFullCertSpecs_nodup_u
  obtain ⟨hT0, hsatSt⟩ := sat_append_split_u hSatTcAll
  obtain ⟨hT1, hsatHlp⟩ := sat_append_split_u hT0
  obtain ⟨hT2, _⟩ := sat_append_split_u hT1
  obtain ⟨hsatEnv, _⟩ := sat_append_split_u hT2
  obtain ⟨hE0, _⟩ := sat_append_split_u hsatEnv
  obtain ⟨hE1, _⟩ := sat_append_split_u hE0
  obtain ⟨hE2, _⟩ := sat_append_split_u hE1
  obtain ⟨_, hsatDecl⟩ := sat_append_split_u hE2
  have hSatExLow : (Env.ofTable (sfLowerExtraSpecs Ψ)).Sat (sfLowerExtraSpecs Ψ) :=
    Env.Sat.ofTable_self (sfLowerExtraSpecs_nodup_u Ψ)
  have hSatExU : (Env.ofTable (sfUnifiedExtraSpecs Ψ)).Sat (sfUnifiedExtraSpecs Ψ) :=
    Env.Sat.ofTable_self (sfUnifiedExtraSpecs_nodup Ψ)
  -- Required callees for the 14 exact-RC / zero-hNoSyn WPs
  have hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec := hLCore (has_of_sat_mem_u hsatMh (by
    dsimp only [multiHeapSpecs]; apply List.mem_append_right; mem_spec_u mheapSpecs))
  have hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec := hLCore (has_of_sat_mem_u hsatMh (by
    dsimp only [multiHeapSpecs]; apply List.mem_append_right; mem_spec_u mheapSpecs))
  have hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec := hLCore (has_of_sat_mem_u hsatMh (by
    dsimp only [multiHeapSpecs]; apply List.mem_append_right; mem_spec_u mheapSpecs))
  have hHashU64 : Γ.Has "lk_hash_u64" Runtime.ProofsContainers.lkHashU64Spec :=
    hLCore (has_of_sat_mem_u hsatHm (by mem_spec_u lkCoreHashMapSpecs))
  have hTag : Γ.Has "lk_obj_tag" lkObjTagSpec := hLCore lkUnivRtCoreEnv_specs.tag_has
  have hExcl : Γ.Has "lk_is_exclusive" lkIsExclusiveSpec :=
    hLCore (has_of_sat_mem_u hsatObj (by mem_spec_u lkCoreLeanObjSpecs))
  have hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec := hLCore lkUnivRtCoreEnv_specs.ctorGet_has
  have hInc : Γ.Has "lk_inc" lkIncSpec := hLCore lkUnivRtCoreEnv_specs.inc_has
  have hNatBeq : Γ.Has "lk_nat_beq" lkNatBeqSpec := hLCore lkUnivRtCoreEnv_specs.natBeq_has
  have hNEq : Γ.Has "lk_name_eq" Core.ProofsCoreAlgName.lkNameEqSpec :=
    hLCore lkUnivRtCoreEnv_specs.nameEq_has
  have hLevEq : Γ.Has "lk_level_eq" lkLevelEqSpec := hLCore lkUnivRtCoreEnv_specs.levelEq_has
  have hLLEq : Γ.Has "lk_level_list_eq" lkLevelListEqSpec :=
    hLCore (has_of_sat_mem_u hsatStrUp (by mem_spec_u lkCoreStrUpdatersSpecs))
  have hBI : Γ.Has "lk_expr_binder_info" lkExprBinderInfoSpec :=
    hLCore lkUnivRtCoreEnv_specs.exprBinderInfo_has
  have hND : Γ.Has "lk_expr_let_nondep" lkExprLetNondepSpec :=
    hLCore (has_of_sat_mem_u hsatExpr (by mem_spec_u lkCoreExprReplaceSpecs))
  have hLitEq : Γ.Has "lk_lit_eq" lkLitEqSpec := hLCore lkUnivRtCoreEnv_specs.litEq_has
  have hMdEq : Γ.Has "lk_mdata_eq" lkMDataEqSpec :=
    hLCore (has_of_sat_mem_u hsatAlgB (by mem_spec_u lkCoreAlgBaseSpecs))
  have hPair : Γ.Has "lk_hash_pair" lkHashPairSpec :=
    hLCore (has_of_sat_mem_u hsatHm (by mem_spec_u lkCoreHashMapSpecs))
  have hPsetInit : Γ.Has "lk_pset_init" Runtime.ProofsContainers.lkPsetInitSpec :=
    hLCore (has_of_sat_mem_u hsatHm (by mem_spec_u lkCoreHashMapSpecs))
  have hPsetDest : Γ.Has "lk_pset_destroy" lkPsetDestroySpec :=
    hLCore (has_of_sat_mem_u hsatHm (by mem_spec_u lkCoreHashMapSpecs))
  have hPsetContRaw : Γ.Has "lk_pset_contains" lkPsetContainsSpec :=
    hLCore (has_of_sat_mem_u hsatHm (by mem_spec_u lkCoreHashMapSpecs))
  have hPsetInsStrong : Γ.Has "lk_pset_insert" lkPsetInsertStrongSpec :=
    hLCore (has_of_sat_mem_u hsatHm (by mem_spec_u lkCoreHashMapSpecs))
  have hPsetRehash : Γ.Has "lk_expr_pset_rehash" lkExprPsetRehashSpec :=
    hLCore (has_of_sat_mem_u hsatEm (by mem_spec_u lkCoreAlgExprMapSpecs))
  have hEH : Γ.Has "lk_expr_hash" lkExprHashSpec :=
    hLCore (has_of_sat_mem_u hsatExpr (by mem_spec_u lkCoreExprReplaceSpecs))
  have hGetAppFn : Γ.Has "lk_expr_get_app_fn" lkExprGetAppFnSpec :=
    hLCore lkUnivRtCoreEnv_specs.getAppFn_has
  have hGetAppN : Γ.Has "lk_expr_get_app_num_args" lkExprGetAppNumArgsSpec :=
    hLCore lkUnivRtCoreEnv_specs.exprGetAppNumArgs_has
  have hNatBle : Γ.Has "lk_nat_ble" lkNatBleSpec :=
    hLRt (has_of_sat_mem_u hsatMpz (by mem_spec_u lkMpzCertSpecs))
  have hFinish : Γ.Has "lk_finish_mpz_limbs" lkFinishMpzLimbsSpec :=
    hLRt (has_of_sat_mem_u hsatMpz (by mem_spec_u lkMpzCertSpecs))
  have hBnSub : Γ.Has "bn_sub" bnSubSpec :=
    hLRt (has_of_sat_mem_u hsatBn (by mem_spec_u lkBnCertSpecs))
  have hSetErr : Γ.Has "lk_tc_set_err" lkTcSetErrSpec :=
    hLTc (has_of_sat_mem_u hsatSt (by mem_spec_u lkTcStateClosedSpecs))
  have hSyncEnv : Γ.Has "lk_tc_sync_env" lkTcSyncEnvSpec :=
    hLTc (has_of_sat_mem_u hsatSt (by mem_spec_u lkTcStateClosedSpecs))
  have hNameNatOp : Γ.Has "lk_name_is_nat_op" lkNameIsNatOpSpec :=
    hLTc (has_of_sat_mem_u hsatHlp (by mem_spec_u lkTcExtraHelpersSpecs))
  have hVAlloc : Γ.Has "lk_tc_u64_vec_alloc" lkTcU64VecAllocSpec :=
    hLTc (has_of_sat_mem_u hsatSt (by mem_spec_u lkTcStateClosedSpecs))
  have hVFree : Γ.Has "lk_tc_u64_vec_free" lkTcU64VecFreeSpec :=
    hLTc (has_of_sat_mem_u hsatSt (by mem_spec_u lkTcStateClosedSpecs))
  have hVFill : Γ.Has "lk_tc_u64_vec_fill_rev" lkTcU64VecFillRevSpec :=
    hLTc (has_of_sat_mem_u hsatSt (by mem_spec_u lkTcStateClosedSpecs))
  have hCinfoVal : Γ.Has "lk_cinfo_value_or_null" lkCinfoValueOrNullSpec :=
    hLTc (has_of_sat_mem_u hsatDecl (by mem_spec_u lkEnvDeclFullSpecs))
  have hCinfoLps : Γ.Has "lk_cinfo_lparams" (lkCinfoCValFieldSpec 1) :=
    hLTc (has_of_sat_mem_u hsatDecl (by mem_spec_u lkEnvDeclFullSpecs))
  have hDecExt : Γ.Has "lk_dec" lkDecExtCoreSpec :=
    hLExLow (has_of_sat_mem_u hSatExLow (by mem_spec_u sfLowerExtraSpecs))
  have hLitNatExt : Γ.Has "lk_lit_mk_nat" (lkLitMkExtSpec 0) :=
    hLExLow (has_of_sat_mem_u hSatExLow (by mem_spec_u sfLowerExtraSpecs))
  have hMkLitExt : Γ.Has "lk_expr_mk_lit" lkExprMkLitExtSpec :=
    hLExLow (has_of_sat_mem_u hSatExLow (by mem_spec_u sfLowerExtraSpecs))
  have hInstLpExt : Γ.Has "lk_expr_instantiate_lparams" lkExprInstantiateLParamsExtSpec :=
    hLExLow (has_of_sat_mem_u hSatExLow (by mem_spec_u sfLowerExtraSpecs))
  have hIsDelta : Γ.Has "lk_tc_is_delta" (lkTcIsDeltaSpec lkSfEnvFindRtLocalSpec) :=
    hLExLow (has_of_sat_mem_u hSatExLow (by mem_spec_u sfLowerExtraSpecs))
  have hRevApp : Γ.Has "lk_apply_rev_args" (lkApplyRevArgsLiveSpec lkExprMkAppExtSpec) :=
    hLExLow (has_of_sat_mem_u hSatExLow (by mem_spec_u sfLowerExtraSpecs))
  have hAccel : Γ.Has "lk_tc_accel_dispatch" (lkTcAccelDispatchSpec Ψ) :=
    hLExLow (has_of_sat_mem_u hSatExLow (by mem_spec_u sfLowerExtraSpecs))
  have hEqCoreHeap : Γ.Has "lk_expr_eq_core" lkExprEqCoreHeapSpec :=
    hLExU (has_of_sat_mem_u hSatExU (by mem_spec_u sfUnifiedExtraSpecs))
  have hEqvHeap : Γ.Has "lk_expr_eqv" lkExprEqvHeapSpec :=
    hLExU (has_of_sat_mem_u hSatExU (by mem_spec_u sfUnifiedExtraSpecs))
  have hNatSubRc : Γ.Has "lk_nat_sub" lkNatSubRcTwoZoneExtSpec :=
    hLExU (has_of_sat_mem_u hSatExU (by mem_spec_u sfUnifiedExtraSpecs))
  have hMapRehRc : Γ.Has "lk_expr_map_rehash" lkExprMapRehashRcSpec :=
    hLExU (has_of_sat_mem_u hSatExU (by mem_spec_u sfUnifiedExtraSpecs))
  have hMapInsRc : Γ.Has "lk_expr_map_insert" (lkExprMapInsertRcLiveSpec lkDecExtCoreSpec) :=
    hLExU (has_of_sat_mem_u hSatExU (by mem_spec_u sfUnifiedExtraSpecs))
  have hMapFindRc : Γ.Has "lk_expr_map_find" lkExprMapFindRcLiveSpec :=
    hLExU (has_of_sat_mem_u hSatExU (by mem_spec_u sfUnifiedExtraSpecs))
  have hPsetOrdRc : Γ.Has "lk_expr_pset_contains_ordered" lkExprPsetContainsOrderedRcLiveSpec :=
    hLExU (has_of_sat_mem_u hSatExU (by mem_spec_u sfUnifiedExtraSpecs))
  have hPsetContRc : Γ.Has "lk_expr_pset_contains" lkExprPsetContainsRcLiveSpec :=
    hLExU (has_of_sat_mem_u hSatExU (by mem_spec_u sfUnifiedExtraSpecs))
  have hUCoreRc : Γ.Has "lk_tc_unfold_definition_core" SfUnifiedUnfoldCoreSpec :=
    hLExU (has_of_sat_mem_u hSatExU (by mem_spec_u sfUnifiedExtraSpecs))
  have hAppSpineRc : Γ.Has "lk_sf_tc_unfold_app_spine"
      (lkSfTcUnfoldAppSpineSpec SfUnifiedUnfoldCoreSpec lkDecExtCoreSpec
        (lkApplyRevArgsLiveSpec lkExprMkAppExtSpec)) :=
    hLExU (has_of_sat_mem_u hSatExU (by mem_spec_u sfUnifiedExtraSpecs))
  have wpRow : ∀ {f : Fn} {S : Spec f.as f.rs},
      (∀ xs m Q X, S xs m Q X → Func.wp Γ f.body xs m Q X) →
      (f.name = f.name ∧ ∃ (has : f.as = f.as) (hrs : f.rs = f.rs),
        ∀ xs m Q X, S xs m Q X → Func.wpRoInd ro Γ Ψ f.body (has ▸ xs) m
          (fun r m' => Q (hrs ▸ r) m') X) :=
    fun h => ⟨rfl, rfl, rfl, fun xs m Q X hs => func_wp_to_wpRoInd_u (h xs m Q X hs)⟩
  have hDecM : SpecMono lkDecExtCoreSpec := fun _ _ _ _ _ _ h himp => lkDecExtCoreSpec_mono h himp
  have hUCoreM : SpecMono SfUnifiedUnfoldCoreSpec :=
    lkTcUnfoldCoreLiveSpec_mono_u (lkTcIsDeltaSpec_mono_u lkSfEnvFindRtLocalSpec_mono_u)
      lkExprMapFindRcLiveSpec_mono_u lkExprInstantiateLParamsExtSpec_mono_u
      (lkExprMapInsertRcLiveSpec_mono hDecM) hDecM
  have hRevAppM : SpecMono (lkApplyRevArgsLiveSpec lkExprMkAppExtSpec) :=
    lkApplyRevArgsLiveSpec_mono_u (fun _ _ _ _ _ _ h himp => lkExprMkAppExtSpec_mono h himp)
  dsimp only [TableImplRoInd, sfUnifiedExtraFns, sfUnifiedExtraSpecs, SpecEntry.eff]
  refine ⟨wpRow (lk_expr_eq_core_heap_wp Γ hMalloc hRealloc hFree hTag hExcl hGet hNatBeq hNEq
      hLevEq hLLEq hEH hBI hND hLitEq hMdEq hPsetInit hPsetDest hPsetContRaw hPsetInsStrong),
    wpRow (lk_expr_eqv_heap_wp Γ hEqCoreHeap),
    wpRow (lk_nat_sub_rc_wp Γ hNatBle hMalloc hBnSub hFinish),
    wpRow (lk_tc_is_nat_succ_live_wp Γ lkNatSubRcTwoZoneExtSpec lkNatSubRcTwoZoneExtSpec_mono
      (lkLitMkExtSpec 0) (fun _ _ _ _ _ _ h himp => lkLitMkExtSpec_mono h himp)
      lkExprMkLitExtSpec (fun _ _ _ _ _ _ h himp => lkExprMkLitExtSpec_mono h himp)
      hTag hGet hNatSubRc hSetErr hLitNatExt hMkLitExt hNameNatOp hInc),
    wpRow (lk_expr_map_rehash_rc_wp Γ hMalloc hHashU64 hFree),
    wpRow (lk_expr_map_insert_rc_live_wp Γ lkDecExtCoreSpec hDecM hMapRehRc hEH hHashU64 hEqvHeap
      hInc hDecExt),
    wpRow (lk_expr_map_find_rc_live_wp Γ hEH hHashU64 hEqvHeap),
    wpRow (lk_expr_pset_contains_ordered_rc_live_wp Γ hEH hPair hEqvHeap),
    wpRow (lk_expr_pset_contains_rc_live_wp Γ hEH hPsetOrdRc),
    wpRow (lk_expr_pset_insert_rc_live_wp Γ hPsetContRc hPsetRehash hEH hPair hInc),
    wpRow (lk_tc_unfold_definition_core_live_wp Γ
      (lkTcIsDeltaSpec lkSfEnvFindRtLocalSpec)
      (lkTcIsDeltaSpec_mono_u lkSfEnvFindRtLocalSpec_mono_u)
      lkExprMapFindRcLiveSpec lkExprMapFindRcLiveSpec_mono_u
      lkExprInstantiateLParamsExtSpec lkExprInstantiateLParamsExtSpec_mono_u
      (lkExprMapInsertRcLiveSpec lkDecExtCoreSpec) (lkExprMapInsertRcLiveSpec_mono hDecM)
      lkDecExtCoreSpec hDecM
      hTag hIsDelta hGet hSyncEnv hMapFindRc hSetErr hInc hCinfoVal hCinfoLps hInstLpExt
        hMapInsRc hDecExt),
    wpRow (lk_tc_unfold_definition_live_wp Γ SfUnifiedUnfoldCoreSpec hUCoreM lkDecExtCoreSpec hDecM
      (lkApplyRevArgsLiveSpec lkExprMkAppExtSpec) hRevAppM
      hTag hGetAppFn hUCoreRc hGetAppN hVAlloc hVFill hSetErr hVFree hDecExt hRevApp),
    wpRow (lk_sf_tc_unfold_app_spine_wp Γ SfUnifiedUnfoldCoreSpec hUCoreM lkDecExtCoreSpec hDecM
      (lkApplyRevArgsLiveSpec lkExprMkAppExtSpec) hRevAppM
      hGetAppFn hUCoreRc hGetAppN hVAlloc hVFill hSetErr hVFree hDecExt hRevApp),
    wpRow (lk_sf_tc_unfold_definition_wp Γ (lkTcAccelDispatchSpec Ψ)
      (lkSfTcUnfoldAppSpineSpec SfUnifiedUnfoldCoreSpec lkDecExtCoreSpec
        (lkApplyRevArgsLiveSpec lkExprMkAppExtSpec))
      SfUnifiedUnfoldCoreSpec lkDecExtCoreSpec
      (lkTcAccelDispatchSpec_mono_u hΨM)
      (lkSfTcUnfoldAppSpineSpec_mono_u hUCoreM hDecM hRevAppM) hUCoreM hDecM
      hAccel hDecExt hTag hAppSpineRc hUCoreRc),
    trivial⟩

private theorem sfUnifiedExtraFns_sub_mod :
    ∀ f ∈ sfUnifiedExtraFns, f ∈ sfLowerCompiledMod.fns := by
  intro f hf
  have hrehash : lk_expr_map_rehash ∈ lkUnivRtCoreMod.fns := by
    dsimp only [lkUnivRtCoreMod, lkCoreFullCertMod, lkCoreAlgExprMap_fns]
    simp
  simp only [sfUnifiedExtraFns, List.mem_cons, List.not_mem_nil, or_false] at hf
  dsimp only [sfLowerCompiledMod, sfLowerExtraFns]
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp
  · simp
  · simp
  · simp
  · simp [hrehash]
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp

public section

/-! ## 3. Zero-Mock Soundness & Callee Discharge for `sfUnifiedCompiledEnv Ψ` -/

/-- **Closed Zero-Mock Unified Compiled Soundness (`sfUnifiedCompiledEnv_sound`)**:
EVERY call accepted by `sfUnifiedCompiledEnv Ψ` is implemented by a real compiled function
`f ∈ sfLowerCompiledMod.fns` (the EXACT SAME `801`-fn module!) whose `.body` satisfies
`Func.wpRoInd ro (sfUnifiedCompiledEnv Ψ) Ψ` (`0` mocks, `0` externs, `0` exits!). -/
theorem sfUnifiedCompiledEnv_sound (ro : RoState) (Ψ : CodeSpecEnv)
    (hΨM : ∀ p as bs, SpecMono (Ψ p as bs)) :
    ∀ nm as bs xs m Q X,
      sfUnifiedCompiledEnv Ψ nm as bs xs m Q X →
      ∃ f ∈ sfLowerCompiledMod.fns,
        f.name = nm ∧ ∃ (has : f.as = as) (hrs : f.rs = bs),
          Func.wpRoInd ro (sfUnifiedCompiledEnv Ψ) Ψ f.body
            (has ▸ xs) m (fun r m' => Q (hrs ▸ r) m') X := by
  intro nm as bs xs m Q X h
  rcases h with hLow | hEx
  · obtain ⟨f, hf, hfn, has, hrs, hwp⟩ := sfLowerCompiledEnv_sound ro Ψ hΨM nm as bs xs m Q X hLow
    exact ⟨f, hf, hfn, has, hrs,
      wpRoInd_conseq ⟨⟨fun _ _ h => h, fun _ _ h => h⟩, fun _ _ h => h⟩
        (fun _ _ _ _ _ _ _ hg => Or.inl hg) (fun _ _ _ _ _ _ _ hp => hp)
        (fun _ _ hq => hq) (fun _ _ _ _ hx => hx) _ m hwp⟩
  · obtain ⟨f, hf, hfn, has, hrs, hwp⟩ :=
      envOfTable_impl_sound_u (sfUnifiedExtraSpecs_tableImplRoInd ro Ψ hΨM) nm as bs xs m Q X hEx
    exact ⟨f, sfUnifiedExtraFns_sub_mod f hf, hfn, has, hrs, hwp⟩

/-- **Zero-Mock Compiled `SfUnifiedCompiledCalleeEnv` Discharge**:
discharges ALL `SF-2a1` + `SF-2a2` + `LkTwoZoneExtInv` + exact-`LkRcAcc` specs on the closed
`801`-fn compiled environment `sfUnifiedCompiledEnv Ψ`! -/
theorem sfUnifiedCompiledCalleeEnv_compiled (Ψ : CodeSpecEnv) :
    SfUnifiedCompiledCalleeEnv (sfUnifiedCompiledEnv Ψ) Ψ := by
  have hLLow : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      (sfLowerCompiledEnv Ψ).Has nm S → (sfUnifiedCompiledEnv Ψ).Has nm S :=
    fun h xs m Q X hs => Or.inl (h xs m Q X hs)
  have hLExLow : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      (Env.ofTable (sfLowerExtraSpecs Ψ)).Has nm S → (sfUnifiedCompiledEnv Ψ).Has nm S :=
    fun h => hLLow (fun xs m Q X hs => Or.inr (h xs m Q X hs))
  have hLExU : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      (Env.ofTable (sfUnifiedExtraSpecs Ψ)).Has nm S → (sfUnifiedCompiledEnv Ψ).Has nm S :=
    fun h xs m Q X hs => Or.inr (h xs m Q X hs)
  have hSatExLow : (Env.ofTable (sfLowerExtraSpecs Ψ)).Sat (sfLowerExtraSpecs Ψ) :=
    Env.Sat.ofTable_self (sfLowerExtraSpecs_nodup_u Ψ)
  have hSatExU : (Env.ofTable (sfUnifiedExtraSpecs Ψ)).Sat (sfUnifiedExtraSpecs Ψ) :=
    Env.Sat.ofTable_self (sfUnifiedExtraSpecs_nodup Ψ)
  have hRt0 := sfLowerCompiledEnv_runtimeSpecs Ψ
  have hLow0 := sfLowerCalleeEnv_compiled Ψ
  exact
    { hRtCore :=
        { inc_has := hLLow hRt0.inc_has, dec_has := hLLow hRt0.dec_has
          tag_has := hLLow hRt0.tag_has, ctorGet_has := hLLow hRt0.ctorGet_has
          natSizeInBytes_has := hLLow hRt0.natSizeInBytes_has
          hasLooseBvars_has := hLLow hRt0.hasLooseBvars_has, hasFvar_has := hLLow hRt0.hasFvar_has
          getAppFn_has := hLLow hRt0.getAppFn_has, normZero_has := hLLow hRt0.normZero_has
          levelEquiv_has := hLLow hRt0.levelEquiv_has, levelEq_has := hLLow hRt0.levelEq_has
          levelMkSucc_has := hLLow hRt0.levelMkSucc_has, exprMkSort_has := hLLow hRt0.exprMkSort_has
          exprEqv_has := hLLow hRt0.exprEqv_has, litEq_has := hLLow hRt0.litEq_has
          litType_has := hLLow hRt0.litType_has, nameEq_has := hLLow hRt0.nameEq_has
          stringEq_has := hLLow hRt0.stringEq_has, natBeq_has := hLLow hRt0.natBeq_has
          natToU64Sat_has := hLLow hRt0.natToU64Sat_has, exprData_has := hLLow hRt0.exprData_has
          exprBinderInfo_has := hLLow hRt0.exprBinderInfo_has
          exprGetAppNumArgs_has := hLLow hRt0.exprGetAppNumArgs_has
          listHead_has := hLLow hRt0.listHead_has, listTail_has := hLLow hRt0.listTail_has
          box_has := hLLow hRt0.box_has }
      hLower :=
        { hSetErr := hLLow hLow0.hSetErr, hSyncEnv := hLLow hLow0.hSyncEnv
          hIsEager := hLLow hLow0.hIsEager, hToProj := hLLow hLow0.hToProj
          hChkNat := hLLow hLow0.hChkNat, hChkLvl := hLLow hLow0.hChkLvl
          hBoolT := hLLow hLow0.hBoolT, hNatZ := hLLow hLow0.hNatZ
          hNatS := hLLow hLow0.hNatS, hUnfold := hLLow hLow0.hUnfold
          hSfUnfold := hLLow hLow0.hSfUnfold, hQuot := hLLow hLow0.hQuot
          hSfQuot := hLLow hLow0.hSfQuot, hStrOfList := hLLow hLow0.hStrOfList
          hStrToCtor := hLLow hLow0.hStrToCtor, hLitTy := hLLow hLow0.hLitTy
          hMapIns := hLLow hLow0.hMapIns, hMapFind := hLLow hLow0.hMapFind
          hPsetIns := hLLow hLow0.hPsetIns, hPsetCont := hLLow hLow0.hPsetCont
          hIsLet := hLLow hLow0.hIsLet, hFindFvar := hLLow hLow0.hFindFvar
          hCtorGet := hLLow hLow0.hCtorGet, hWhnfFvar := hLLow hLow0.hWhnfFvar
          hAccel := hLLow hLow0.hAccel }
      hDecExt := hLExLow (has_of_sat_mem_u hSatExLow (by mem_spec_u sfLowerExtraSpecs))
      hLvlMkSuccExt := hLExLow (has_of_sat_mem_u hSatExLow (by mem_spec_u sfLowerExtraSpecs))
      hMkSortExt := hLExLow (has_of_sat_mem_u hSatExLow (by mem_spec_u sfLowerExtraSpecs))
      hExprEqvHeap := hLExU (has_of_sat_mem_u hSatExU (by mem_spec_u sfUnifiedExtraSpecs))
      hNatSubRc := hLExU (has_of_sat_mem_u hSatExU (by mem_spec_u sfUnifiedExtraSpecs))
      hNatSuccRc := hLExU (has_of_sat_mem_u hSatExU (by mem_spec_u sfUnifiedExtraSpecs))
      hMapRehRc := hLExU (has_of_sat_mem_u hSatExU (by mem_spec_u sfUnifiedExtraSpecs))
      hMapInsRc := hLExU (has_of_sat_mem_u hSatExU (by mem_spec_u sfUnifiedExtraSpecs))
      hMapFindRc := hLExU (has_of_sat_mem_u hSatExU (by mem_spec_u sfUnifiedExtraSpecs))
      hPsetContRc := hLExU (has_of_sat_mem_u hSatExU (by mem_spec_u sfUnifiedExtraSpecs))
      hPsetInsRc := hLExU (has_of_sat_mem_u hSatExU (by mem_spec_u sfUnifiedExtraSpecs))
      hUnfoldPlainRc := hLExU (has_of_sat_mem_u hSatExU (by mem_spec_u sfUnifiedExtraSpecs))
      hSfUnfoldRc := hLExU (has_of_sat_mem_u hSatExU (by mem_spec_u sfUnifiedExtraSpecs)) }

/-! ## 4. Master `66`-Field Unified Bundle (`SfUnifiedTcLowerCicBundle`) -/

/-- Core sub-bundle (`32` leaf fields): ALL `13` structural `inv_*` + ALL `19` Runtime/Core externs
of `TcLowerCicInvH` over `SfUnifiedTcInvAt` (exact `LkRcAcc`, ZERO `hNoSyn`, ZERO
`SfC3CoreRcAllocBridge`, ZERO `LkDecDropSafe`). -/
structure SfUnifiedTcLowerCicCoreBundle {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv) (Γ : Env) : Prop where
  -- 13 structural `inv_*` invariants
  inv_mono : ∀ {fvSt H Fr Δ lps k1 k2 m}, k1 ≤ k2 →
    SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k1 m → SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k2 m
  inv_wf : ∀ {fvSt H Fr Δ lps k m}, SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m → LkHeapWf H
  inv_noDangling : ∀ {fvSt H Fr Δ lps k m},
    SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m → LkHeapNoDanglingH H
  inv_mdata_le : ∀ {fvSt H Fr Δ lps k m p eE},
    SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m → LiveExprIn H p eE → lkMDataDepth eE ≤ cfg.base.M
  inv_ptrs : ∀ {fvSt H Fr Δ lps k m}, SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m →
    (∃ R1, (cell64 cfg.base.tc cfg.base.st ⋆ R1) m) ∧
    (∃ R2, (cell64 cfg.base.st cfg.base.rt ⋆ R2) m) ∧
    (∃ R3, (cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆ R3) m) ∧
    (∃ envP R4, (cell64 (cfg.base.st + 16#64) envP ⋆ R4) m ∧ envP ≠ 0#64)
  inv_err : ∀ {fvSt H Fr Δ lps k m}, SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m →
    ∃ err R0, (cell (t := i32) (cfg.base.tc + 72#64) err ⋆ R0) m
  inv_hooks : ∀ {fvSt H Fr Δ lps k m}, SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m →
    ∃ hooks R0, (cell64 (cfg.base.tc + 104#64) hooks ⋆ R0) m
  inv_eager : ∀ {fvSt H Fr Δ lps k m}, SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m →
    ∃ er R0, (cell (t := i32) (cfg.base.tc + 36#64) er ⋆ R0) m ∧
      ∀ er' m', (cell (t := i32) (cfg.base.tc + 36#64) er' ⋆ R0) m' →
        SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m'
  inv_lparams : ∀ {fvSt H Fr Δ lpsOld lpsNew lp k m},
    SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lpsOld k m →
    LiveLpsIn H lp lpsNew →
    (lp = 1#64 ∨ HeapReach H (rcSupp cfg.R_env) lp) →
    (lpsNew = lpsOld ∨ (Δ = .empty ∧ SfUnifiedCachesEmptyAt cfg.base.st m)) →
    ∃ prevLp R0, (cell64 (cfg.base.tc + 40#64) prevLp ⋆ R0) m ∧ LkLiveObjAtH H prevLp ∧
      (∀ m1, (cell64 (cfg.base.tc + 40#64) lp ⋆ R0) m1 →
        SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lpsNew k m1) ∧
      (∀ H2 fvSt2 Fr2 k' m2,
        LkHeapLeOn (HeapReach H (rcSupp cfg.R_env)) H H2 →
        (prevLp = 1#64 ∨ HeapReach H (rcSupp cfg.R_env) prevLp) →
        (lpsNew = lpsOld ∨ SfUnifiedCachesEmptyAt cfg.base.st m2) →
        SfUnifiedTcInvAt cfg Ψ fvSt2 H2 Fr2 Δ lpsNew k' m2 →
        ∃ curLp R2, (cell64 (cfg.base.tc + 40#64) curLp ⋆ R2) m2 ∧
          ∀ m3, (cell64 (cfg.base.tc + 40#64) prevLp ⋆ R2) m3 →
            SfUnifiedTcInvAt cfg Ψ fvSt2 H2 Fr2 Δ lpsOld k' m3)
  inv_fuel : ∀ {fvSt H Fr Δ lps k m}, SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m →
    ∃ fl R0, (cell64 (cfg.base.tc + 64#64) fl ⋆ R0) m ∧ fl.toNat ≤ k ∧
      (fl ≠ 0#64 → ∀ m', (cell64 (cfg.base.tc + 64#64) (fl - 1#64) ⋆ R0) m' →
        SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps (fl.toNat - 1) m')
  inv_rec : ∀ {fvSt H Fr Δ lps k m}, SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m →
    ∃ rd maxRd fl R0,
      (cell64 (cfg.base.tc + 48#64) rd ⋆ cell64 (cfg.base.tc + 56#64) maxRd ⋆
       cell64 (cfg.base.tc + 64#64) fl ⋆ R0) m ∧ fl.toNat ≤ k ∧
      (rd.ult maxRd = true → fl ≠ 0#64 →
        ∀ m1, (cell64 (cfg.base.tc + 48#64) (rd + 1#64) ⋆ cell64 (cfg.base.tc + 56#64) maxRd ⋆
               cell64 (cfg.base.tc + 64#64) (fl - 1#64) ⋆ R0) m1 →
          SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps (fl.toNat - 1) m1)
  inv_rec_exit : ∀ {fvSt H Fr Δ lps k m}, SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m →
    ∃ rd R0, (cell64 (cfg.base.tc + 48#64) rd ⋆ R0) m ∧
      ∀ m', (cell64 (cfg.base.tc + 48#64) (rd - 1#64) ⋆ R0) m' →
        SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m'
  inv_lctx_save : ∀ {fvSt H R A F Δ lps k m},
    SfUnifiedTcInvAt cfg Ψ fvSt H (R, A, F) Δ lps k m →
    ∃ sh sn Rl, (cell64 (cfg.base.tc + 8#64) sh ⋆ cell64 (cfg.base.tc + 16#64) sn ⋆ Rl) m ∧
      LkLiveObjAtH H sh ∧
      ∀ H' fvSt' R' A' F' Δ' k' m',
        SfCtxCompatCastB InBound bud env oc lkenv lps v fvSt' Δ →
        LkHeapLeOn (HeapReach H (rcSupp (rcUnit sh))) H H' →
        SfUnifiedTcInvAt cfg Ψ fvSt' H' (rcAdd1 R' sh, A', F') Δ' lps k' m' →
        ∃ cur oldN Rl',
          (cell64 (cfg.base.tc + 8#64) cur ⋆ cell64 (cfg.base.tc + 16#64) oldN ⋆ Rl') m' ∧
          LkLiveObjAtH H' cur ∧
          ∀ m'', (cell64 (cfg.base.tc + 8#64) sh ⋆ cell64 (cfg.base.tc + 16#64) sn ⋆ Rl') m'' →
            SfUnifiedTcInvAt cfg Ψ fvSt' H' (rcAdd1 R' cur, A', F') Δ lps k' m''
  -- 19 Runtime/Core externs of `TcLowerCicInvH`
  inc_ok : ∀ {fvSt H R A F Δ lps k o m} {Q : Post []},
    SfUnifiedTcInvAt cfg Ψ fvSt H (R, A, F) Δ lps k m → LkLiveObjAtH H o →
    (∀ H' m', H ⊆_heap H' →
      SfUnifiedTcInvAt cfg Ψ fvSt H' (rcAdd1 R o, A, F) Δ lps k m' → Q () m') →
    Γ "lk_inc" [i64] [] (o, ()) m Q (fun _ _ _ _ => False)
  dec_scalar_ok : ∀ {fvSt H Fr Δ lps k m} {Q : Post [i32]},
    SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m →
    (∀ r m', SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m' → Q r m') →
    Γ "lk_dec" [i64, i64] [i32] (cfg.base.rt, 1#64, ()) m Q (fun _ _ _ _ => False)
  dec_drop_ok : ∀ {fvSt H R A F Δ lps k o m} {Q : Post [i32]},
    SfUnifiedTcInvAt cfg Ψ fvSt H (rcAdd1 R o, A, F) Δ lps k m →
    (∀ r H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      SfUnifiedTcInvAt cfg Ψ fvSt H' (R, A, F) Δ lps k m' → Q (r, ()) m') →
    Γ "lk_dec" [i64, i64] [i32] (cfg.base.rt, o, ()) m Q (fun _ _ _ _ => False)
  hasLooseBvars_ok : ∀ {fvSt H Fr Δ lps k e eE m} {Q : Post [i32]},
    SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m → LiveExprIn H e eE →
    (∀ r m', SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m' →
      (r = 0#32 → lkDataLooseBVarRange eE.data = 0) → Q (r, ()) m') →
    Γ "lk_expr_has_loose_bvars" [i64] [i32] (e, ()) m Q (fun _ _ _ _ => False)
  hasFvar_ok : ∀ {fvSt H Fr Δ lps k e eE m} {Q : Post [i32]},
    SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m → LiveExprIn H e eE →
    (∀ r m', SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m' →
      r = (if lkDataHasFVar eE.data then 1#32 else 0#32) → Q (r, ()) m') →
    Γ "lk_expr_has_fvar" [i64] [i32] (e, ()) m Q (fun _ _ _ _ => False)
  natSizeInBytes_ok : ∀ {fvSt H Fr Δ lps k n nV m} {Q : Post [i64]},
    SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m → LiveNatIn H n nV →
    (∀ r m', SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m' →
      r = lkNatSizeInBytes nV → Q (r, ()) m') →
    Γ "lk_nat_size_in_bytes" [i64] [i64] (n, ()) m Q (fun _ _ _ _ => False)
  getAppFn_ok : ∀ {fvSt H Fr Δ lps k e eE m} {Q : Post [i64]},
    SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m → LiveExprIn H e eE →
    (∀ fn m', SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m' →
      LiveExprIn H fn (lkExprAppHead eE) → Q (fn, ()) m') →
    Γ "lk_expr_get_app_fn" [i64] [i64] (e, ()) m Q (fun _ _ _ _ => False)
  tag_ok : ∀ {fvSt H Fr Δ lps k e eE m} {Q : Post [i32]},
    SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m → LiveExprIn H e eE →
    (∀ t m', SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m' →
      (t = 3#32 → ∃ uE, eE = .sort uE) →
      (t = 10#32 → ∃ md ch, eE = .mdata md ch) →
      (t = 6#32 → ∃ nm dom b bi, eE = .lam nm dom b bi) →
      (t = 7#32 → ∃ nm dom b bi, eE = .forallE nm dom b bi) →
      (t = 8#32 → ∃ nm ty val b nd, eE = .letE nm ty val b nd) →
      (t = 5#32 → ∃ f a, eE = .app f a) →
      (t = 11#32 → ∃ sn idx pe, eE = .proj sn idx pe) →
      (t = 4#32 → ∃ nm us, eE = .const nm us) →
      (t = 1#32 → ∃ id, eE = .fvar id) →
      (t = 9#32 → ∃ l, eE = .lit l) →
      ((t = 0#32 ∨ t = 3#32 ∨ t = 2#32 ∨ t = 7#32 ∨ t = 4#32 ∨ t = 6#32 ∨
        t = 9#32 ∨ t = 10#32 ∨ t = 1#32 ∨ t = 11#32 ∨ t = 5#32) ∨
        ∃ nm ty val b nd, eE = .letE nm ty val b nd) →
      Q (t, ()) m') →
    Γ "lk_obj_tag" [i64] [i32] (e, ()) m Q (fun _ _ _ _ => False)
  tag_lit_ok : ∀ {fvSt H Fr Δ lps k l lE m} {Q : Post [i32]},
    SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m → LiveLitIn H l lE →
    (∀ t m', SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m' →
      (t = 0#32 → ∃ n, lE = .natVal n) → (t = 1#32 → ∃ s, lE = .strVal s) → Q (t, ()) m') →
    Γ "lk_obj_tag" [i64] [i32] (l, ()) m Q (fun _ _ _ _ => False)
  ctorGet_ok : ∀ {fvSt H Fr Δ lps k o eE idx m} {Q : Post [i64]},
    SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m → LiveExprIn H o eE →
    idx.toNat < lkExprNumObjFields eE →
    (∀ val m', SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m' →
      (∀ {S}, HeapClosed H S → S o → S val) →
      (idx = 0#32 → ∀ uE, eE = .sort uE → LiveLevelIn H val uE) →
      (idx = 0#32 → ∀ l, eE = .lit l → LiveLitIn H val l) →
      (idx = 1#32 → ∀ md ch, eE = .mdata md ch → LiveExprIn H val ch) →
      (idx = 0#32 → ∀ f a, eE = .app f a → LiveExprIn H val f) →
      (idx = 1#32 → ∀ f a, eE = .app f a → LiveExprIn H val a) →
      (idx = 1#32 → ∀ nm d b bi, eE = .forallE nm d b bi → LiveExprIn H val d) →
      (idx = 2#32 → ∀ nm d b bi, eE = .forallE nm d b bi → LiveExprIn H val b) →
      (idx = 2#32 → ∀ nm ty ve b nd, eE = .letE nm ty ve b nd → LiveExprIn H val ve) →
      (idx = 3#32 → ∀ nm ty ve b nd, eE = .letE nm ty ve b nd → LiveExprIn H val b) →
      (idx = 0#32 → ∀ sn i pe, eE = .proj sn i pe → LiveNameIn H val sn) →
      (idx = 1#32 → ∀ sn i pe, eE = .proj sn i pe → LiveNatIn H val i) →
      (idx = 2#32 → ∀ sn i pe, eE = .proj sn i pe → LiveExprIn H val pe) →
      Q (val, ()) m') →
    Γ "lk_ctor_get" [i64, i32] [i64] (o, idx, ()) m Q (fun _ _ _ _ => False)
  ctorGet_litNat_ok : ∀ {fvSt H Fr Δ lps k l n m} {Q : Post [i64]},
    SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m → LiveLitIn H l (.natVal n) →
    (∀ nv m', SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m' → LiveNatIn H nv n → Q (nv, ()) m') →
    Γ "lk_ctor_get" [i64, i32] [i64] (l, 0#32, ()) m Q (fun _ _ _ _ => False)
  normZero_ok : ∀ {fvSt H Fr Δ lps k u uE m} {Q : Post [i32]},
    SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m → LiveLevelIn H u uE →
    (∀ z m', SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m' →
      (z ≠ 2#32 → z ≠ 0#32 → ∀ u', lkLevelToVLevel lps uE = some u' → u'.IsZero) → Q (z, ()) m') →
    Γ "lk_level_normalizes_to_zero" [i64, i64] [i32] (cfg.base.rt, u, ()) m Q
      (fun _ _ _ _ => False)
  levelEq_ok : ∀ {fvSt H Fr Δ lps k u1 u2 lu1 lu2 m} {Q : Post [i32]},
    SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m →
    LiveLevelIn H u1 lu1 → LiveLevelIn H u2 lu2 →
    (∀ r m', SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m' →
      (r ≠ 2#32 → r ≠ 0#32 → ∀ l1 l2,
        lkLevelToVLevel lps lu1 = some l1 → lkLevelToVLevel lps lu2 = some l2 → l1.Equiv l2) →
      Q (r, ()) m') →
    Γ "lk_level_eq" [i64, i64, i64, i64] [i32] (cfg.base.rt, cfg.base.pool, u1, u2, ()) m Q
      (fun _ _ _ _ => False)
  levelEquiv_world_ok : ∀ {fvSt H Fr Δ lps k u1 u2 lu1 lu2 m} {Q : Post [i32]},
    SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m →
    ∀ {WSt : Type} (W : LkBaseWorld cfg.base.rt cfg.base.pool WSt)
      (_ops : LkLevelWorldOps W) (_hLt : LkLevelNormLtOk W) (_hCan : LkLevelCanonOps W)
      (s0 : WSt) (ext : AllocMap) (Fw : Mem 64 → Prop),
      (∀ s p l1 l2, W.RealL s l1 p → W.RealL s l2 p → l1 = l2) →
      lkLevelSize lu1 < 2 ^ 60 → lkLevelSize lu2 < 2 ^ 60 →
      (W.Inv s0 ext ⋆ Fw) m → W.RealL s0 lu1 u1 → W.RealL s0 lu2 u2 →
      (∀ s' m', W.Step s0 s' → (W.Inv s' ext ⋆ Fw) m' →
        SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m') →
      (∀ r m', SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m' →
        (r ≠ 2#32 → r ≠ 0#32 → ∀ l1 l2,
          lkLevelToVLevel lps lu1 = some l1 → lkLevelToVLevel lps lu2 = some l2 →
          l1.Equiv l2) → Q (r, ()) m') →
      Γ "lk_level_is_equivalent" [i64, i64, i64, i64] [i32]
        (cfg.base.rt, cfg.base.pool, u1, u2, ()) m Q (fun _ _ _ _ => False)
  levelEquiv_zone_ok : ∀ {fvSt H Fr Δ lps k u1 u2 lu1 lu2 m} {Q : Post [i32]},
    SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m →
    (∃ mZ mB, mZ.union mB = m ∧ mZ.inter mB = ∅ ∧ LkZoneImmortalFull cfg.base.rt H mZ ∧
      (∀ mZ' m', mZ'.union mB = m' → mZ'.inter mB = ∅ → LkZoneImmortalFull cfg.base.rt H mZ' →
        SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m')) →
    LiveLevelIn H u1 lu1 → LiveLevelIn H u2 lu2 →
    lkLevelIsExplicit lu1 → lkLevelIsExplicit lu2 →
    lu1.DepthBounded → lu2.DepthBounded →
    lkLevelSize lu1 < 2 ^ 60 → lkLevelSize lu2 < 2 ^ 60 →
    (∀ r m', SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m' →
      (r ≠ 2#32 → r ≠ 0#32 → ∀ l1 l2,
        lkLevelToVLevel lps lu1 = some l1 → lkLevelToVLevel lps lu2 = some l2 →
        l1.Equiv l2) → Q (r, ()) m') →
    Γ "lk_level_is_equivalent" [i64, i64, i64, i64] [i32]
      (cfg.base.rt, cfg.base.pool, u1, u2, ()) m Q (fun _ _ _ _ => False)
  levelMkSucc_ok : ∀ {fvSt H R A F Δ lps k u uE m} {Q : Post [i64]},
    SfUnifiedTcInvAt cfg Ψ fvSt H (rcAdd1 R u, A, F) Δ lps k m →
    LiveLevelIn H u uE → uE.DepthBounded →
    (∀ r H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      SfUnifiedTcInvAt cfg Ψ fvSt H' (if r = 0#64 then R else rcAdd1 R r, A, F) Δ lps k m' →
      (r ≠ 0#64 → H ⊆_heap H' ∧ LiveLevelIn H' r (.succ uE) ∧ (LkLevel.succ uE).DepthBounded) →
      Q (r, ()) m') →
    Γ "lk_level_mk_succ" [i64, i64] [i64] (cfg.base.rt, u, ()) m Q (fun _ _ _ _ => False)
  exprMkSort_ok : ∀ {fvSt H R A F Δ lps k u uE m} {Q : Post [i64]},
    SfUnifiedTcInvAt cfg Ψ fvSt H (rcAdd1 R u, A, F) Δ lps k m →
    LiveLevelIn H u uE → uE.DepthBounded →
    (∀ r H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      SfUnifiedTcInvAt cfg Ψ fvSt H' (if r = 0#64 then R else rcAdd1 R r, A, F) Δ lps k m' →
      (r ≠ 0#64 → H ⊆_heap H' ∧ LiveExprIn H' r (.sort uE)) → Q (r, ()) m') →
    Γ "lk_expr_mk_sort" [i64, i64] [i64] (cfg.base.rt, u, ()) m Q (fun _ _ _ _ => False)
  exprEqv_ok : ∀ {fvSt H Fr Δ lps k a b aE bE m} {Q : Post [i32]},
    SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m →
    LiveExprIn H a aE → LiveExprIn H b bE →
    (∀ r m', SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m' →
      (r ≠ 2#32 → r ≠ 0#32 → aE.eqv bE = true ∧
        ∀ a' b' A,
          denVOfHC InBound bud env oc lkenv lps v H Δ a a' →
          denVOfHC InBound bud env oc lkenv lps v H Δ b b' →
          (HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx a' A ∨
            HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx b' A) →
          IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx a' b' A) → Q (r, ()) m') →
    Γ "lk_expr_eqv" [i64, i64, i64, i64] [i32]
      (cfg.base.rt, cfg.base.pool, a, b, ()) m Q (fun _ _ _ _ => False)
  litEq_ok : ∀ {fvSt H Fr Δ lps k l1 l2 v1 v2 m} {Q : Post [i32]},
    SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m →
    LiveLitIn H l1 v1 → LiveLitIn H l2 v2 →
    (∀ r m', SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m' →
      (r ≠ 0#32 → v1 = v2) → Q (r, ()) m') →
    Γ "lk_lit_eq" [i64, i64, i64] [i32] (cfg.base.pool, l1, l2, ()) m Q (fun _ _ _ _ => False)

/-- State/Env/Cache/Unfold/Companion sub-bundle (`34` leaf fields): ALL `24` State, Env, Lit,
LocalCtx, HashMap, PSet, AccelHook, and Unfold externs (ZERO `SfMapEvictSafe`!, ZERO `hNoSyn`!) +
ALL `10` companion `SF-2a1` Runtime/Core externs over `SfUnifiedTcInvAt`. -/
structure SfUnifiedTcLowerCicStateBundle {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv) (Γ : Env) : Prop where
  -- 24 State / Env / Lit / LocalCtx / HashMap / PSet / AccelHook / Unfold externs
  setErr_ok : ∀ {fvSt H R A F Δ lps k c e1 e2 nm m} {Q : Post []},
    SfUnifiedTcInvAt cfg Ψ fvSt H (R, A, F) Δ lps k m →
    LkLiveObjAtH H e1 → LkLiveObjAtH H e2 → LkLiveObjAtH H nm →
    (∀ H' m', H ⊆_heap H' → SfUnifiedTcInvAt cfg Ψ fvSt H' (R, A, F) Δ lps k m' → Q () m') →
    Γ "lk_tc_set_err" [i64, i32, i64, i64, i64] [] (cfg.base.tc, c, e1, e2, nm, ()) m Q
      (fun _ _ _ _ => False)
  syncEnv_ok : ∀ {fvSt H Fr Δ lps k m} {Q : Post []},
    SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m →
    (∀ m', SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m' → Q () m') →
    Γ "lk_tc_sync_env" [i64] [] (cfg.base.tc, ()) m Q (fun _ _ _ _ => False)
  isEagerReduce_ok : ∀ {fvSt H Fr Δ lps k e eE m} {Q : Post [i32]},
    SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m → LiveExprIn H e eE →
    (∀ r m', SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m' → Q r m') →
    Γ "lk_tc_is_eager_reduce" [i64] [i32] (e, ()) m Q (fun _ _ _ _ => False)
  toProjIdx_ok : ∀ {fvSt H Fr Δ lps k idxNat n m} {Q : Post [i64]},
    SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m → LiveNatIn H idxNat n →
    (∀ idx m', SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m' →
      (idx ≠ 0xFFFFFFFFFFFFFFFF#64 → idx.toNat = n) → Q (idx, ()) m') →
    Γ "lk_tc_to_proj_idx" [i64] [i64] (idxNat, ()) m Q (fun _ _ _ _ => False)
  checkNatSize_ok : ∀ {fvSt H R A F Δ lps k nb m} {Q : Post [i32]},
    SfUnifiedTcInvAt cfg Ψ fvSt H (R, A, F) Δ lps k m →
    (∀ r H' m', H ⊆_heap H' → SfUnifiedTcInvAt cfg Ψ fvSt H' (R, A, F) Δ lps k m' → Q r m') →
    Γ "lk_tc_check_nat_size" [i64, i64] [i32] (cfg.base.tc, nb, ()) m Q (fun _ _ _ _ => False)
  isQuotInit_ok : ∀ {fvSt H Fr Δ lps k envP m} {Q : Post [i32]},
    SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m →
    (∃ R4, (cell64 (cfg.base.st + 16#64) envP ⋆ R4) m) →
    (∀ qi m', SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m' →
      (qi ≠ 0#32 → lkenv.quotInit = true) → Q (qi, ()) m') →
    Γ "lk_env_is_quot_init" [i64] [i32] (envP, ()) m Q (fun _ _ _ _ => False) ∧
    Γ "lk_sf_env_is_quot_init" [i64] [i32] (envP, ()) m Q (fun _ _ _ _ => False)
  isStrOfList_ok : ∀ {fvSt H Fr Δ lps k s sE m} {Q : Post [i32]},
    SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m → LiveExprIn H s sE →
    (∀ r m', SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m' → Q r m') →
    Γ "lk_is_str_oflist_app" [i64] [i32] (s, ()) m Q (fun _ _ _ _ => False)
  checkLevel_ok : ∀ {fvSt H R A F Δ lps k u uE m} {Q : Post [i32]},
    SfUnifiedTcInvAt cfg Ψ fvSt H (R, A, F) Δ lps k m → LiveLevelIn H u uE →
    (∀ r H' m', H ⊆_heap H' → SfUnifiedTcInvAt cfg Ψ fvSt H' (R, A, F) Δ lps k m' →
      (r ≠ 0#32 → ∃ u', lkLevelToVLevel lps uE = some u') → Q (r, ()) m') →
    Γ "lk_tc_check_level" [i64, i64] [i32] (cfg.base.tc, u, ()) m Q (fun _ _ _ _ => False)
  isBoolTrue_sound : ∀ {fvSt H Fr Δ lps k e e' m} {Q : Post [i32]},
    SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m →
    denVOfHC InBound bud env oc lkenv lps v H Δ e e' →
    (∀ r m', SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m' →
      (r ≠ 0#32 → (∃ A, HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A) →
        e' = vBoolCtor true) → Q (r, ()) m') →
    Γ "lk_tc_is_bool_true" [i64] [i32] (e, ()) m Q (fun _ _ _ _ => False)
  isNatZero_sound : ∀ {fvSt H Fr Δ lps k e e' m} {Q : Post [i32]},
    SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m →
    denVOfHC InBound bud env oc lkenv lps v H Δ e e' →
    (∀ r m', SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m' →
      (r ≠ 0#32 → e' = trNatLit 0) → Q (r, ()) m') →
    Γ "lk_tc_is_nat_zero" [i64] [i32] (e, ()) m Q (fun _ _ _ _ => False)
  strLitToCtor_sound : ∀ {fvSt H R A F Δ lps k e e' Aty m} {Q : Post [i64]},
    SfUnifiedTcInvAt cfg Ψ fvSt H (R, A, F) Δ lps k m →
    denVOfHC InBound bud env oc lkenv lps v H Δ e e' →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' Aty →
    (∀ r H' m', H ⊆_heap H' →
      SfUnifiedTcInvAt cfg Ψ fvSt H' (if r = 0#64 then R else rcAdd1 R r, A, F) Δ lps k m' →
      (r ≠ 0#64 → ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ r r' ∧
        IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' Aty) → Q (r, ()) m') →
    Γ "lk_str_lit_to_ctor" [i64, i64] [i64] (cfg.base.rt, e, ()) m Q (fun _ _ _ _ => False)
  litType_ok : ∀ {fvSt H R A F Δ lps k l lV m} {Q : Post [i64]},
    SfUnifiedTcInvAt cfg Ψ fvSt H (R, A, F) Δ lps k m → LiveLitIn H l lV →
    ((∃ n, lV = .natVal n) → env.constants vNameNat ≠ none) →
    ((∃ s, lV = .strVal s) → env.constants vNameString ≠ none) →
    (∀ ty H' m', H ⊆_heap H' →
      SfUnifiedTcInvAt cfg Ψ fvSt H' (if ty = 0#64 then R else rcAdd1 R ty, A, F) Δ lps k m' →
      (ty ≠ 0#64 → TcInferPostCastB InBound bud env oc lkenv lps v H' Δ (.lit lV) ty) →
      Q (ty, ()) m') →
    Γ "lk_lit_type" [i64, i64] [i64] (cfg.base.rt, l, ()) m Q (fun _ _ _ _ => False)
  isNatSucc_sound : ∀ {fvSt H R A F Δ lps k e eE m} {Q : Post [i64]},
    SfUnifiedTcInvAt cfg Ψ fvSt H (R, A, F) Δ lps k m → LiveExprIn H e eE →
    (∀ r H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      SfUnifiedTcInvAt cfg Ψ fvSt H' (if r = 0#64 then R else rcAdd1 R r, A, F) Δ lps k m' →
      (r ≠ 0#64 → (∀ uE, eE ≠ .sort uE) ∧
        ∀ e' Aty, denVOfHC InBound bud env oc lkenv lps v H Δ e e' →
          HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' Aty →
          ∃ p', denVOfHC InBound bud env oc lkenv lps v H' Δ r p' ∧
            HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx p' (.const vNameNat []) ∧
            IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' (.app vNatSucc p')
              (.const vNameNat []) ∧
            HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx vNatSucc
              (.forallE (.const vNameNat []) (.const vNameNat []))) → Q (r, ()) m') →
    Γ "lk_tc_is_nat_succ" [i64, i64] [i64] (cfg.base.tc, e, ()) m Q (fun _ _ _ _ => False)
  isLetFvar_ok : ∀ {fvSt H Fr Δ lps k e eE m} {Q : Post [i32]},
    SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m → LiveExprIn H e eE →
    (∀ r m', SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m' → Q r m') →
    Γ "lk_lctx_is_let_fvar" [i64, i64] [i32] (cfg.base.tc + 8#64, e, ()) m Q (fun _ _ _ _ => False)
  lctxFindDeclFvar_ok : ∀ {fvSt H Fr Δ lps k e id m} {Q : Post [i64]},
    SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m → LiveExprIn H e (.fvar id) →
    (∀ d m', SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m' →
      (d ≠ 0#64 → ∀ k1 m1 (Q1 : Post [i64]), SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k1 m1 →
        (∀ ty m2, SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k1 m2 →
          TcInferPostCastB InBound bud env oc lkenv lps v H Δ (.fvar id) ty → Q1 (ty, ()) m2) →
        Γ "lk_ctor_get" [i64, i32] [i64] (d, 3#32, ()) m1 Q1 (fun _ _ _ _ => False)) →
      Q (d, ()) m') →
    Γ "lk_lctx_find_decl_fvar" [i64, i64] [i64]
      (cfg.base.tc + 8#64, e, ()) m Q (fun _ _ _ _ => False)
  lctxWhnfFvar_ok : ∀ {fvSt H R A F Δ lps k e e' m} {Q : Post [i64]},
    SfUnifiedTcInvAt cfg Ψ fvSt H (R, A, F) Δ lps k m →
    denVOfHC InBound bud env oc lkenv lps v H Δ e e' →
    (∀ r H' m', H ⊆_heap H' →
      SfUnifiedTcInvAt cfg Ψ fvSt H' (if r = 0#64 then R else rcAdd1 R r, A, F) Δ lps k m' →
      (r ≠ 0#64 → denVOfHC InBound bud env oc lkenv lps v H' Δ r e') → Q (r, ()) m') →
    Γ "lk_lctx_whnf_fvar" [i64, i64] [i64] (cfg.base.tc + 8#64, e, ()) m Q (fun _ _ _ _ => False)
  mapInsert_ok : ∀ {fvSt H R A F Δ lps k} {slot : SfCacheSlot} {kE vVal m} {Q : Post [i32]},
    SfUnifiedTcInvAt cfg Ψ fvSt H (R, A, F) Δ lps k m →
    SfCacheSlot.unifiedEntryOk InBound bud env oc lkenv lps v fvSt H slot kE vVal →
    (∀ r H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      SfUnifiedTcInvAt cfg Ψ fvSt H' (R, A, F) Δ lps k m' → Q (r, ()) m') →
    Γ "lk_expr_map_insert" [i64, i64, i64, i64, i64] [i32]
      (cfg.base.rt, cfg.base.pool, slot.addr cfg.base.st, kE, vVal, ()) m Q (fun _ _ _ _ => False)
  mapFind_whnf_sound : ∀ {fvSt H R A F Δ lps k mp e e' Aty m} {Q : Post [i64]},
    SfUnifiedTcInvAt cfg Ψ fvSt H (R, A, F) Δ lps k m →
    (mp = cfg.base.st + 88#64 ∨ mp = cfg.base.st + 112#64) →
    denVOfHC InBound bud env oc lkenv lps v H Δ e e' →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' Aty →
    (∀ hit m', SfUnifiedTcInvAt cfg Ψ fvSt H (R, A, F) Δ lps k m' →
      (hit ≠ 2#64 → hit ≠ 0#64 →
        ∃ r', denVOfHC InBound bud env oc lkenv lps v H Δ hit r' ∧
          IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' Aty) → Q (hit, ()) m') →
    Γ "lk_expr_map_find" [i64, i64, i64, i64] [i64]
      (cfg.base.rt, cfg.base.pool, mp, e, ()) m Q (fun _ _ _ _ => False)
  mapFind_infer_sound : ∀ {fvSt H R A F Δ lps k} {io : Bool} {e eE m} {Q : Post [i64]},
    SfUnifiedTcInvAt cfg Ψ fvSt H (R, A, F) Δ lps k m →
    LiveExprIn H e eE → LkExprFVarsIn Δ eE → lkExprLC eE →
    TcInferPreCastB InBound bud env oc lkenv lps v Δ io eE →
    (∀ hit m', SfUnifiedTcInvAt cfg Ψ fvSt H (R, A, F) Δ lps k m' →
      (hit ≠ 2#64 → hit ≠ 0#64 → SfTcInferPostCastB InBound bud env oc lkenv lps v H Δ eE hit) →
      Q (hit, ()) m') →
    Γ "lk_expr_map_find" [i64, i64, i64, i64] [i64]
      (cfg.base.rt, cfg.base.pool,
        if io = true then cfg.base.st + 64#64 else cfg.base.st + 40#64, e, ()) m Q
      (fun _ _ _ _ => False)
  mapFind_infer_sort_sound : ∀ {fvSt H R A F Δ lps k e eE uE m} {Q : Post [i64]},
    SfUnifiedTcInvAt cfg Ψ fvSt H (R, A, F) Δ lps k m →
    LiveExprIn H e eE → lkStripMData eE = .sort uE →
    (∀ hit m', SfUnifiedTcInvAt cfg Ψ fvSt H (R, A, F) Δ lps k m' →
      (hit ≠ 2#64 → hit ≠ 0#64 → LiveExprIn H hit (.sort (.succ uE))) → Q (hit, ()) m') →
    Γ "lk_expr_map_find" [i64, i64, i64, i64] [i64]
      (cfg.base.rt, cfg.base.pool, cfg.base.st + 64#64, e, ()) m Q (fun _ _ _ _ => False)
  psetInsert_ok : ∀ {fvSt H R A F Δ lps k} {slot : SfPsetSlot} {a b m} {Q : Post [i32]},
    SfUnifiedTcInvAt cfg Ψ fvSt H (R, A, F) Δ lps k m →
    SfPsetSlot.unifiedEntryOk InBound bud env oc lkenv lps v fvSt H slot a b →
    (∀ r H' m', H ⊆_heap H' → SfUnifiedTcInvAt cfg Ψ fvSt H' (R, A, F) Δ lps k m' → Q (r, ()) m') →
    Γ "lk_expr_pset_insert" [i64, i64, i64, i64, i64] [i32]
      (cfg.base.rt, cfg.base.pool, slot.addr cfg.base.st, a, b, ()) m Q (fun _ _ _ _ => False)
  psetContains_defEq_sound : ∀ {fvSt H R A F Δ lps k a b a' b' Aty m} {Q : Post [i32]},
    SfUnifiedTcInvAt cfg Ψ fvSt H (R, A, F) Δ lps k m →
    denVOfHC InBound bud env oc lkenv lps v H Δ a a' →
    denVOfHC InBound bud env oc lkenv lps v H Δ b b' →
    (HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx a' Aty ∨
     HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx b' Aty) →
    (∀ r m', SfUnifiedTcInvAt cfg Ψ fvSt H (R, A, F) Δ lps k m' →
      (r ≠ 2#32 → r ≠ 0#32 →
        IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx a' b' Aty) → Q (r, ()) m') →
    Γ "lk_expr_pset_contains" [i64, i64, i64, i64, i64] [i32]
      (cfg.base.rt, cfg.base.pool, cfg.base.st + 160#64, a, b, ()) m Q (fun _ _ _ _ => False)
  accel_sound : ∀ {fvSt H R A F Δ lps k e e' Aty m} {Q : Post [i64]}, okV lps →
    SfUnifiedTcInvAt cfg Ψ fvSt H (R, A, F) Δ lps k m →
    denVOfHC InBound bud env oc lkenv lps v H Δ e e' →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' Aty →
    (∀ ar H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      SfUnifiedTcInvAt cfg Ψ fvSt H' (if ar = 0#64 then R else rcAdd1 R ar, A, F) Δ lps k m' →
      (ar ≠ 0#64 → ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ ar r' ∧
        IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' Aty) → Q (ar, ()) m') →
    Γ "lk_tc_accel_dispatch" [i64, i64] [i64] (cfg.base.tc, e, ()) m Q (fun _ _ _ _ => False)
  unfoldDef_sound : ∀ {fvSt H R A F Δ lps k e e' Aty m} {Q : Post [i64]}, okV lps →
    SfUnifiedTcInvAt cfg Ψ fvSt H (R, A, F) Δ lps k m →
    sfRcReach cfg H R e →
    (hd : denVOfHC InBound bud env oc lkenv lps v H Δ e e') →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' Aty →
    (∀ nm dv, lkenv.find? nm = some (.defnInfo dv) →
      dv.toConstantVal.levelParams.length < 2 ^ 64) →
    (∀ fn revA, hd.choose = lkMkAppSpine fn revA →
      revA.length < 2 ^ 64 ∧ (∀ nm us, fn = .const nm us → us.length < 2 ^ 64)) →
    (∀ nm dv, lkenv.find? nm = some (.defnInfo dv) → dv.value.BVarRangeBounded) →
    SfUnifiedPolyInstBridge cfg Ψ →
    (∀ nxt H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      SfUnifiedTcInvAt cfg Ψ fvSt H' (if nxt = 0#64 then R else rcAdd1 R nxt, A, F) Δ lps k m' →
      (nxt ≠ 0#64 → ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ nxt r' ∧
        IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' Aty) → Q (nxt, ()) m') →
    Γ "lk_tc_unfold_definition" [i64, i64] [i64] (cfg.base.tc, e, ()) m Q (fun _ _ _ _ => False) ∧
    Γ "lk_sf_tc_unfold_definition" [i64, i64] [i64] (cfg.base.tc, e, ()) m Q (fun _ _ _ _ => False)
  -- 10 companion `SF-2a1` externs
  nameEq_ok : ∀ {fvSt H Fr Δ lps k a b n1 n2 m} {Q : Post [i32]},
    SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m → LiveNameIn H a n1 → LiveNameIn H b n2 →
    (∀ r m', SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m' →
      r = (if n1 == n2 then 1#32 else 0#32) → Q (r, ()) m') →
    Γ "lk_name_eq" [i64, i64, i64] [i32] (cfg.base.pool, a, b, ()) m Q (fun _ _ _ _ => False)
  stringEq_ok : ∀ {fvSt H Fr Δ lps k a b s1 s2 m} {Q : Post [i32]},
    SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m → LiveStrIn H a s1 → LiveStrIn H b s2 →
    (∀ r m', SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m' →
      r = (if s1 == s2 then 1#32 else 0#32) → Q (r, ()) m') →
    Γ "lk_string_eq" [i64, i64] [i32] (a, b, ()) m Q (fun _ _ _ _ => False)
  natBeq_ok : ∀ {fvSt H Fr Δ lps k a b n1 n2 m} {Q : Post [i64]},
    SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m → LiveNatIn H a n1 → LiveNatIn H b n2 →
    (∀ r m', SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m' →
      r = (if n1 = n2 then 1#64 else 0#64) → Q (r, ()) m') →
    Γ "lk_nat_beq" [i64, i64, i64] [i64] (cfg.base.pool, a, b, ()) m Q (fun _ _ _ _ => False)
  natToU64Sat_ok : ∀ {fvSt H Fr Δ lps k a n m} {Q : Post [i64]},
    SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m → LiveNatIn H a n →
    (∀ r m', SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m' →
      r = lkNatToU64Sat n → Q (r, ()) m') →
    Γ "lk_nat_to_u64_sat" [i64] [i64] (a, ()) m Q (fun _ _ _ _ => False)
  exprData_ok : ∀ {fvSt H Fr Δ lps k e eE m} {Q : Post [i64]},
    SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m → LiveExprIn H e eE →
    (∀ d m', SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m' → d = eE.data → Q (d, ()) m') →
    Γ "lk_expr_data" [i64] [i64] (e, ()) m Q (fun _ _ _ _ => False)
  exprBinderInfo_ok : ∀ {fvSt H Fr Δ lps k e eE m} {Q : Post [i32]},
    SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m → LiveExprIn H e eE →
    (∀ r m', SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m' →
      (∀ nm ty b bi, eE = .lam nm ty b bi → r = bi.toU8.setWidth 32) →
      (∀ nm ty b bi, eE = .forallE nm ty b bi → r = bi.toU8.setWidth 32) → Q (r, ()) m') →
    Γ "lk_expr_binder_info" [i64] [i32] (e, ()) m Q (fun _ _ _ _ => False)
  exprGetAppNumArgs_ok : ∀ {fvSt H Fr Δ lps k e eE m} {Q : Post [i64]},
    SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m → LiveExprIn H e eE →
    (∀ r m', SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m' →
      r = BitVec.ofNat 64 (lkExprAppNumArgs eE) → Q (r, ()) m') →
    Γ "lk_expr_get_app_num_args" [i64] [i64] (e, ()) m Q (fun _ _ _ _ => False)
  listHead_ok : ∀ {fvSt H Fr Δ lps k l} {α : Type} {x : α} {xs : List α}
    {Rel : α → BitVec 64 → Prop} {m : Mem 64} {Q : Post [i64]},
    SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m →
    LkListRealizes H LkPersistMap.empty Rel (x :: xs) l →
    (∀ h m', SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m' → Rel x h → Q (h, ()) m') →
    Γ "lk_list_head" [i64] [i64] (l, ()) m Q (fun _ _ _ _ => False)
  listTail_ok : ∀ {fvSt H Fr Δ lps k l} {α : Type} {x : α} {xs : List α}
    {Rel : α → BitVec 64 → Prop} {m : Mem 64} {Q : Post [i64]},
    SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m →
    LkListRealizes H LkPersistMap.empty Rel (x :: xs) l →
    (∀ t m', SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m' →
      LkListRealizes H LkPersistMap.empty Rel xs t → Q (t, ()) m') →
    Γ "lk_list_tail" [i64] [i64] (l, ()) m Q (fun _ _ _ _ => False)
  box_ok : ∀ {fvSt H Fr Δ lps k n m} {Q : Post [i64]},
    SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m →
    (∀ r m', SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m' → r = lkBox n → Q (r, ()) m') →
    Γ "lk_box" [i64] [i64] (n, ()) m Q (fun _ _ _ _ => False)

/-- **Wave-D Master Unified `TcLowerCicInvH` Discharge Bundle (`66` leaf fields)**:
unifies ALL `32` Core fields (`13` structural `inv_*` + `19` Runtime/Core externs) + ALL `34` State
fields (`24` State/Env/Lit/LocalCtx/HashMap/PSet/AccelHook/Unfold externs + `10` companion `SF-2a1`
externs) with exact `LkRcAcc` + 19-rule `IsDefEqCastB` (ZERO `hNoSyn`!, ZERO `SfMapEvictSafe`!,
ZERO `SfC3CoreRcAllocBridge`!, ZERO `LkDecDropSafe`!) over `SfUnifiedTcInvAt` and the closed
`801`-fn compiled environment `Γ`! -/
structure SfUnifiedTcLowerCicBundle {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv) (Γ : Env) : Prop
    extends SfUnifiedTcLowerCicCoreBundle cfg Ψ Γ, SfUnifiedTcLowerCicStateBundle cfg Ψ Γ

/-- Assemble all `66` leaf fields of `SfUnifiedTcLowerCicBundle` from `SfUnifiedCicMeta` and any
`SfUnifiedCompiledCalleeEnv Γ Ψ`. -/
theorem sfUnifiedTcLowerCicBundle_of_env {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ : CodeSpecEnv} {Γ : Env}
    (hMeta : SfUnifiedCicMeta InBound bud env oc lkenv)
    (hEnv : SfUnifiedCompiledCalleeEnv Γ Ψ) :
    SfUnifiedTcLowerCicBundle cfg Ψ Γ where
  inv_mono := sfu_inv_mono
  inv_wf := sfu_inv_wf
  inv_noDangling := sfu_inv_noDangling
  inv_mdata_le := sfu_inv_mdata_le
  inv_ptrs := sfu_inv_ptrs
  inv_err := sfu_inv_err
  inv_hooks := sfu_inv_hooks
  inv_eager := sfu_inv_eager
  inv_lparams := sfu_inv_lparams
  inv_fuel := sfu_inv_fuel
  inv_rec := sfu_inv_rec
  inv_rec_exit := sfu_inv_rec_exit
  inv_lctx_save := sfu_inv_lctx_save
  inc_ok := sfu_inc_ok hEnv.hRtCore.inc_has
  dec_scalar_ok := sfu_dec_scalar_ok hEnv.hDecExt
  dec_drop_ok := sfu_dec_drop_ok hEnv.hDecExt
  hasLooseBvars_ok := sfu_hasLooseBvars_ok hEnv.hRtCore.hasLooseBvars_has
  hasFvar_ok := sfu_hasFvar_ok hEnv.hRtCore.hasFvar_has
  natSizeInBytes_ok := sfu_natSizeInBytes_ok hEnv.hRtCore.natSizeInBytes_has
  getAppFn_ok := sfu_getAppFn_ok hEnv.hRtCore.getAppFn_has
  tag_ok := sfu_tag_ok hEnv.hRtCore.tag_has
  tag_lit_ok := sfu_tag_lit_ok hEnv.hRtCore.tag_has
  ctorGet_ok := sfu_ctorGet_ok hEnv.hRtCore.ctorGet_has
  ctorGet_litNat_ok := sfu_ctorGet_litNat_ok hEnv.hRtCore.ctorGet_has
  normZero_ok := sfu_normZero_ok hEnv.hRtCore.normZero_has
  levelEq_ok := sfu_levelEq_ok hEnv.hRtCore.levelEq_has
  levelEquiv_world_ok := sfu_levelEquiv_world_ok hEnv.hRtCore.levelEquiv_has
  levelEquiv_zone_ok := sfu_levelEquiv_zone_ok hEnv.hRtCore.levelEquiv_has
  levelMkSucc_ok := sfu_levelMkSucc_ok hEnv.hLvlMkSuccExt
  exprMkSort_ok := sfu_exprMkSort_ok hEnv.hMkSortExt
  exprEqv_ok := sfu_exprEqv_ok hMeta hEnv.hExprEqvHeap
  litEq_ok := sfu_litEq_ok hEnv.hRtCore.litEq_has
  setErr_ok := sfu_setErr_ok hEnv.hLower
  syncEnv_ok := sfu_syncEnv_ok hEnv.hLower
  isEagerReduce_ok := sfu_isEagerReduce_ok hEnv.hLower
  toProjIdx_ok := sfu_toProjIdx_ok hEnv.hLower
  checkNatSize_ok := sfu_checkNatSize_ok hEnv.hLower
  isQuotInit_ok := sfu_isQuotInit_ok hEnv.hLower
  isStrOfList_ok := sfu_isStrOfList_ok hEnv.hLower
  checkLevel_ok := sfu_checkLevel_ok hEnv.hLower
  isBoolTrue_sound := sfu_isBoolTrue_sound hMeta hEnv.hLower
  isNatZero_sound := sfu_isNatZero_sound hEnv.hLower
  strLitToCtor_sound := sfu_strLitToCtor_sound hEnv.hLower
  litType_ok := sfu_litType_ok hMeta hEnv.hLower
  isNatSucc_sound := sfu_isNatSucc_sound hMeta hEnv.hNatSuccRc
  isLetFvar_ok := sfu_isLetFvar_ok hMeta hEnv.hLower
  lctxFindDeclFvar_ok := sfu_lctxFindDeclFvar_ok hMeta hEnv.hLower
  lctxWhnfFvar_ok := sfu_lctxWhnfFvar_ok hMeta hEnv.hLower
  mapInsert_ok := sfu_mapInsert_ok hEnv.hMapInsRc
  mapFind_whnf_sound := sfu_mapFind_whnf_sound hEnv.hMapFindRc
  mapFind_infer_sound := sfu_mapFind_infer_sound hMeta.castMeta.inBound_wf hEnv.hMapFindRc
  mapFind_infer_sort_sound := sfu_mapFind_infer_sort_sound hEnv.hMapFindRc
  psetInsert_ok := sfu_psetInsert_ok hEnv.hPsetInsRc
  psetContains_defEq_sound := sfu_psetContains_defEq_sound hEnv.hPsetContRc
  accel_sound := fun hv hm hd heT hQ => sfu_accel_sound hv hEnv.hLower hm hd heT hQ
  unfoldDef_sound := fun hv hm heR hd heT hSm hSp hBv hP hQ =>
    sfu_unfoldDef_sound hv hMeta hEnv.hUnfoldPlainRc hEnv.hSfUnfoldRc hm heR hd heT hSm hSp
      hBv hP hQ
  nameEq_ok := sfu_nameEq_ok hEnv.hRtCore.nameEq_has
  stringEq_ok := sfu_stringEq_ok hEnv.hRtCore.stringEq_has
  natBeq_ok := sfu_natBeq_ok hEnv.hRtCore.natBeq_has
  natToU64Sat_ok := sfu_natToU64Sat_ok hEnv.hRtCore.natToU64Sat_has
  exprData_ok := sfu_exprData_ok hEnv.hRtCore.exprData_has
  exprBinderInfo_ok := sfu_exprBinderInfo_ok hEnv.hRtCore.exprBinderInfo_has
  exprGetAppNumArgs_ok := sfu_exprGetAppNumArgs_ok hEnv.hRtCore.exprGetAppNumArgs_has
  listHead_ok := sfu_listHead_ok hEnv.hRtCore.listHead_has
  listTail_ok := sfu_listTail_ok hEnv.hRtCore.listTail_has
  box_ok := sfu_box_ok hEnv.hRtCore.box_has

/-- **End-to-End Zero-Mock Compiled Master Bundle (`sfUnifiedTcLowerCicBundle_compiled`)**:
discharges ALL `66` leaf fields (`32` Core + `34` State) directly on the real `801`-fn compiled
environment `sfUnifiedCompiledEnv Ψ` (ZERO mocks, ZERO externs, ZERO `hNoSyn`, ZERO
`SfMapEvictSafe`, ZERO `SfC3CoreRcAllocBridge`)! -/
theorem sfUnifiedTcLowerCicBundle_compiled {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ : CodeSpecEnv}
    (hMeta : SfUnifiedCicMeta InBound bud env oc lkenv) :
    SfUnifiedTcLowerCicBundle cfg Ψ (sfUnifiedCompiledEnv Ψ) :=
  sfUnifiedTcLowerCicBundle_of_env hMeta (sfUnifiedCompiledCalleeEnv_compiled Ψ)

/-- Direct `SF-4a` Live Mode-V compiled-binary hook wiring: combines `sfUnifiedCompiledEnv Ψ`
with `sfUnifiedModeVAccelSound_of_nativeBinCb8` (backed by `lk_sf_native_bin_cb_sound_bounded8`)!
-/
theorem sfUnifiedTcLowerCicBundle_nativeBinCb8
    {ns : Qbe3KernelNames} {C : NativeBinSyntaxCodec} {bins : List VerifiedNativeBin}
    {bud : VBudget} {env : SpecVEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {v : Nat → Nat} {okV : List LkName → Prop}
    (cfg : SfUnifiedTcCfg (fun k => k ≤ 8) bud env oc lkenv v okV) {Ψ : CodeSpecEnv}
    (hMeta : SfUnifiedCicMeta (fun k => k ≤ 8) bud env oc lkenv)
    (hwf : WFStd3B (fun k => k ≤ 8) bud env)
    (hpin : LkEnvPinnedForNativeBins ns C bins (lkTrSpecGateB8 bud env lkenv) lkenv)
    (hfaith : VEnvFaithfulNativeBins.{10} (fun k => k ≤ 8) ns C bins bud env)
    (hCb : ∀ (fvSt : SfFVarStore) (H : LkHeapMap) (R : BitVec 64 → Nat) (A : AllocMap)
      (Δ : VLCtx) (lps : List LkName) (k : Nat)
      (raw e : BitVec 64) (eE : LkExpr) (cb cbCtx : BitVec 64)
      (inHook wpMode : BitVec 32) (hits misses rej fuel0 : BitVec 64) (capRaw : Nat)
      (Fcall : Mem 64 → Prop) (m2 : Mem 64) (Q : Post [i64]),
      okV lps → LkExtFramed A Fcall → LiveExprIn H e eE →
      cb ≠ 0#64 → wpMode ≠ 0#32 → inHook = 0#32 →
      raw ≠ 0#64 → 96 ≤ capRaw → fuel0.toNat ≤ k →
      SfUnifiedCoreInv cfg fvSt H R A Δ lps k raw capRaw
        (lkAccelHooksMem cfg.base.hooks cb cbCtx inHook wpMode hits misses rej ⋆
         TypeChecker.LiveAccelWp.lkWhnfCtxMem raw cfg.base.envP 0#64 0#64 0#64 0#64 0#64 0#64
           fuel0 0#32 0#32 1#32 1#32 cfg.base.envP cfg.base.envVer ⋆
         region (raw + 96#64) (capRaw - 96) ⋆ Fcall) m2 →
      (∀ (r : BitVec 64) (H' : LkHeapMap) (cb' cbCtx' : BitVec 64) (ih' wm' : BitVec 32)
        (hi' mi' rj' : BitVec 64) (werr uc' pi' cpi' : BitVec 32)
        (ew' wcE wcC wcL dcE dcC dcL fuelN cenv' cver' : BitVec 64) (m3 : Mem 64),
        LkHeapLeOn (sfRcReach cfg H R) H H' → fuelN.toNat ≤ k →
        (werr ≠ 0#32 → r = 0#64) →
        (werr = 0#32 → r ≠ 0#64 →
          ∃ (bin : VerifiedNativeBin) (_ : bin ∈ bins) (b0 b1 : ByteArray) (workCap : Nat)
            (h : LkExpr) (rc : UInt64),
            eE = lkMkEvalNativeBinRcApp C bin b0 b1 workCap h ∧
            lkQbe3ProofGateB8 bud env lkenv true h
              (lkMkNbExpectedSingletonType ns C bin b0 b1 workCap) ∧
            (∀ hwpSem : Qbe3WpSingleton bin.unit.mod bin.fn b0 b1 (zeroByteArray workCap),
              rc = evalNativeBinRc bin.unit.mod bin.fn b0 b1 workCap hwpSem) ∧
            (∀ h', TrExprS env lkenv [] .empty h h' → h'.WF 0 0) ∧
            LiveExprIn H' r (C.lkUInt64 rc) ∧
            lkExprLC (C.lkUInt64 rc) ∧
            TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps v Δ (C.lkUInt64 rc) ∧
            TrExprS env lkenv lps Δ (C.lkUInt64 rc) (C.vUInt64 rc) ∧
            (∀ h', TrExprS env lkenv [] .empty h h' →
              TrExprS env lkenv lps Δ (lkMkEvalNativeBinRcApp C bin b0 b1 workCap h)
                (vMkEvalNativeBinRcApp C bin b0 b1 workCap h'))) →
        SfUnifiedCoreInv cfg fvSt H' (if werr = 0#32 ∧ r ≠ 0#64 then rcAdd1 R r else R) A Δ lps k
          raw capRaw
          (lkAccelHooksMem cfg.base.hooks cb' cbCtx' ih' wm' hi' mi' rj' ⋆
           TypeChecker.LiveAccelWp.lkWhnfCtxMem raw ew' wcE wcC wcL dcE dcC dcL fuelN werr uc' pi'
             cpi' cenv' cver' ⋆ region (raw + 96#64) (capRaw - 96) ⋆ Fcall) m3 →
        Q (r, ()) m3) →
      lkCpp0TryReduceAccelGatedSpec Ψ (cfg.base.rt, raw, cfg.base.hooks, e, 1#32, ()) m2 Q
        (fun _ _ _ _ => False)) :
    SfUnifiedTcLowerCicBundle cfg Ψ (sfUnifiedCompiledEnv Ψ) ∧
    SfUnifiedModeVAccelSound cfg Ψ :=
  ⟨sfUnifiedTcLowerCicBundle_compiled hMeta,
   sfUnifiedModeVAccelSound_of_nativeBinCb8 cfg hMeta.castMeta hwf hpin hfaith hCb⟩

/-! ## 5. `SF-2a1` Unification Bridge, Empty-Env `SfUnifiedCicMeta`, & Candid Obstruction -/

/-- Explicit `SF-2a1` unification bridge (`sfUnifiedTcInvAt_to_univTcZoneInv`):
whenever cache buffers and scratch `AllocMap` are empty (`cs.noBufs ∧ A = AllocMap.empty`),
`SfUnifiedTcInvAt` directly implies `SF-2a1`'s `lkUnivTcZoneInv`! -/
theorem sfUnifiedTcInvAt_to_univTcZoneInv {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ : CodeSpecEnv}
    {fvSt : SfFVarStore} {H : LkHeapMap} {F : Mem 64 → Prop}
    {Δ : VLCtx} {lps : List LkName} {k : Nat} {m : Mem 64}
    (hwfC : env.CtxWF lps.length Δ.toVCtx)
    (hm : ∃ (dyn : SfTcDyn) (cs : SfTcCaches) (R_pin : BitVec 64 → Nat),
      cs.noBufs ∧ LkHeapTcWf cfg.base.M H ∧ (∀ p o, H p = some o → LkObjCsSzWf o) ∧
      SfUnifiedCachesWf InBound bud env oc lkenv lps v fvSt H R_pin cs ∧
      dyn.fl.toNat ≤ k ∧ LiveVLCtxChainWfCastB InBound bud env oc lkenv lps v H dyn.head Δ.entries ∧
      LiveLpsIn H dyn.lpP lps ∧
      (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty (allocMapUnion cs.bufLive AllocMap.empty) ⋆
       lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool
         cfg.base.defSafety dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1
         dyn.d2 dyn.dn cfg.base.hooks cfg.base.natMax ⋆
       cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
       cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆ region (cfg.base.st + 24#64) 16 ⋆
       cs.mem cfg.base.st ⋆
       cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
       lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
       SfUnifiedHooksMem cfg Ψ ⋆ F) m) :
    ∃ uCfg : LkUnivTcCfg,
      uCfg.rt = cfg.base.rt ∧ uCfg.pool = cfg.base.pool ∧ uCfg.st = cfg.base.st ∧
      uCfg.tc = cfg.base.tc ∧ uCfg.envP = cfg.base.envP ∧ uCfg.env = env ∧
      uCfg.lkenv = lkenv ∧ uCfg.M = cfg.base.M ∧ lkUnivTcZoneInv uCfg H Δ lps k m := by
  rcases hm with ⟨dyn, cs, _, hnb, htc, hcs0, _, hfl, hch, hlp, hmem⟩
  have hunion : allocMapUnion cs.bufLive AllocMap.empty = AllocMap.empty := by
    rw [sfTcCaches_bufLive_of_noBufs hnb]; funext q; simp [allocMapUnion, AllocMap.empty]
  rw [hunion, lkTypeCheckerMem_eq_lkTcFieldsMem] at hmem
  have htz := lkTwoZoneExt_empty_to_inv (by fperm hmem :
    (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty AllocMap.empty ⋆ _) m)
  have henv := sep_mono (P' := lkEnvLiveMem H cfg.base.envP lkenv)
    (fun _ h => (lkEnvLiveMemVerCov_to_ver h).1)
    (by fperm htz : (lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆ _) m)
  let tailP : Mem 64 → Prop :=
    region (cfg.base.st + 24#64) 16 ⋆ cs.mem cfg.base.st ⋆
    cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
    SfUnifiedHooksMem cfg Ψ
  let uCfg : LkUnivTcCfg :=
    { env := env, lkenv := lkenv, tc := cfg.base.tc, st := cfg.base.st, rt := cfg.base.rt
      pool := cfg.base.pool, envP := cfg.base.envP, M := cfg.base.M
      stTail := fun _ => tailP
      stTailCov := fun _ _ _ => True
      stTailCov_univ := fun _ _ => trivial
      stTailCov_fresh := fun _ _ _ _ _ _ => trivial
      F := F
      stTail_mono_on := fun _ _ _ _ _ h => h }
  refine ⟨uCfg, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    hwfC, cfg.base.tc8Ne, htc, hcs0, dyn.head, dyn.numIdx, cfg.base.pool, dyn.lpP,
    dyn.recD, dyn.maxRecD, dyn.fl, dyn.d1, dyn.d2, dyn.dn, cfg.base.hooks, cfg.base.natMax,
    cfg.base.defSafety, dyn.er, dyn.err, dyn.pad, hfl,
    liveVLCtxChainWf_to_chainIn (liveVLCtxChainWfCastB_to_chainWf hch), hlp, ?_⟩
  have hFinal : (LkTwoZoneInv cfg.base.rt H LkPersistMap.empty ⋆
      lkEnvLiveMem H cfg.base.envP lkenv ⋆
      lkTcFieldsMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool
        cfg.base.defSafety dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad
        dyn.d1 dyn.d2 dyn.dn cfg.base.hooks cfg.base.natMax ⋆
      lkTcStateHdrMem cfg.base.st cfg.base.rt cfg.base.pool cfg.base.envP ⋆
      tailP ⋆ F) m := by
    unfold lkTcStateHdrMem; dsimp only [tailP]; fperm henv
  exact hFinal

/-- Empty runtime kernel environment (`constants = []`, `quotInit = false`, `trustLevel = 0`). -/
@[expose] def lkEnvEmpty : LkEnv := { constants := [], quotInit := false, trustLevel := 0 }

/-- Zero-assumption 19-rule `SfUnifiedCicMeta` witness on the empty kernel environment
(`lkEnvEmpty` / `VEnv.empty`) with bounded universe hierarchy `InBound := fun k => k ≤ 8`! -/
theorem sfUnifiedCicMeta_empty :
    ∃ (budC : VBudget) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop),
      SfUnifiedCicMeta (fun k => k ≤ 8) budC VEnv.empty oc lkEnvEmpty := by
  have hwfEmpty : WFStd3B (fun k => k ≤ 8) VBudget.empty VEnv.empty := .empty
  obtain ⟨budSubC, budC, oc, _, _, hwfC, hcast⟩ :=
    tcCastMeta_of_wfStd3B (lkenv := lkEnvEmpty) inBoundWf_le8 hwfEmpty
  have hconstInv : DefEqsConstInvB budC VEnv.empty := fun _ _ h => by cases h
  have htrEmpty : TrEnv' lkEnvEmpty VEnv.empty :=
    { env_wf := VEnv.WFStd3.toWF .empty
      consts_tr := fun _ _ h => by simp [LkEnv.find?, lkEnvEmpty] at h
      quot_tr := fun h => by simp [lkEnvEmpty] at h
      defns_tr := fun _ _ h _ => by simp [LkEnv.findDefn?, LkEnv.find?, lkEnvEmpty] at h }
  have hNoConst : ∀ {U v Γ c ls T},
      HasTypeCastB (fun k => k ≤ 8) budC VEnv.empty oc U v Γ (.const c ls) T → False := by
    intro U v Γ c ls T h
    obtain ⟨_, hvc, _⟩ := isDefEqCastB_const_inv hconstInv h
    simp [VEnv.empty] at hvc
  have happInv : DefEqsAppInvCastB (fun k => k ≤ 8) budC VEnv.empty oc := fun _ _ h => by cases h
  have hNoAppNatSucc : ∀ {U v Γ a A},
      HasTypeCastB (fun k => k ≤ 8) budC VEnv.empty oc U v Γ (.app vNatSucc a) A → False := by
    intro U v Γ a A h
    obtain ⟨_, _, hfT, _⟩ := isDefEqCastB_app_inv hwfC.closed happInv hwfC.curIdx_lt h
    exact hNoConst hfT
  have hNoLitNat : ∀ {U v Γ n A},
      HasTypeCastB (fun k => k ≤ 8) budC VEnv.empty oc U v Γ (trNatLit n) A → False := by
    intro U v Γ n A h
    cases n with
    | zero => exact hNoConst h
    | succ k => exact hNoAppNatSucc h
  refine ⟨budC, oc,
    { castMeta := hcast
      trEnv := htrEmpty
      defEqs_const_inv := hconstInv
      safe_defns := fun _ _ h => by simp [LkEnv.findDefn?, LkEnv.find?, lkEnvEmpty] at h
      nat_const_of_lit := fun h => False.elim (hNoLitNat h)
      nat_const_of_succ := fun h => False.elim (hNoAppNatSucc h)
      nat_lit_ty := fun h => absurd rfl h
      str_lit_ty := fun h => absurd rfl h
      nat_type := fun h => absurd rfl h
      str_type := fun h => absurd rfl h
      nat_succ_ty := fun h => absurd rfl h
      nat_succ_arg_ty := fun h => False.elim (hNoAppNatSucc h)
      bool_true_no_us := fun h => False.elim (hNoConst h)
      delta_defn_castB := fun h => by simp [LkEnv.find?, lkEnvEmpty] at h }⟩

/-- **Candid Obstruction Theorem (`tcLowerCicInvH_dec_drop_unscoped_obstruction`)**:
Raw `TcLowerCicInvH.dec_drop_ok` quantifies `∀ S, LiveFootprint H S → LkDecDropSafe H S o → ...`
while keeping the invariant frame `Fr` fixed. Choosing `S := fun _ => False` makes BOTH
`LiveFootprint H S` AND `LkDecDropSafe H S o` hold for ANY leaf `rc = 1#32` object `o` (even an
internal TypeChecker object like `lctx.head` or a cache entry required to stay live by `invH`!).
When real freeing `lk_dec` erases `o` (`H' = H.erase o`), `o` is no longer in `H'`, refuting any
invariant `invH` that requires `o` to remain live!

This mathematically proves why exact `LkRcAcc` (`SfUnifiedTcInvAt` with `(rcAdd1 R o, A, F) →
(R, A, F)` where `R` is SEPARATE from internal `R_loc + cfg.R_env`) is strictly necessary for
sound zero-mock `lk_dec`! -/
theorem tcLowerCicInvH_dec_drop_unscoped_obstruction
    {Frame : Type} {invH : LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop}
    {H : LkHeapMap} {Fr : Frame} {Δ : VLCtx} {lps : List LkName} {k : Nat}
    {o : BitVec 64} {eo : LkHeapObj}
    (ho : H o = some eo) (hrc1 : eo.hdr.rc = 1#32) (hleaf : eo.pay.children = [])
    (hInvNeedsO : ∀ H' m', invH H' Fr Δ lps k m' → ∃ obj, H' o = some obj) :
    LiveFootprint H (fun _ => False) ∧
    UnivTcDefEqDeltaWpBase.LkDecDropSafe H (fun _ => False) o ∧
    UnivTcDefEqDeltaWpBase.LkDecStep (fun _ => False) o H (H.erase o) ∧
    (∀ m', ¬ invH (H.erase o) Fr Δ lps k m') := by
  have hStep : UnivTcDefEqDeltaWpBase.LkDecStep (fun _ => False) o H (H.erase o) := by
    refine ⟨fun _ _ h => False.elim h, fun p o0 o' h0 h' => ?_, fun p obj h0 hnr => ?_,
      fun objA h0 hgt => ?_⟩
    · by_cases hp : p = o
      · subst hp; rw [lkHeapMap_erase_self] at h'; cases h'
      · rw [lkHeapMap_erase_ne _ hp] at h'; rw [h0] at h'; injection h' with heq; subst heq; rfl
    · have hp : p ≠ o := fun heq => hnr (heq ▸ TwoZoneReach.root rfl)
      rw [lkHeapMap_erase_ne _ hp]; exact h0
    · rw [ho] at h0; injection h0 with heq; subst heq; rw [hrc1] at hgt
      unfold UnivTcDefEqDeltaWpBase.lkRcGt at hgt
      rcases hgt with ⟨h1, _⟩ | h2
      · simp at h1
      · exact absurd h2 (by decide)
  refine ⟨⟨fun _ h => False.elim h, fun _ _ h _ => False.elim h⟩, ?_, hStep, fun m' hm' => ?_⟩
  · refine Or.inr (Or.inr (Or.inr ⟨eo, 0, ho, by rw [hrc1]; decide, ?_⟩))
    unfold LkWorklistDropOomSafe; rw [hleaf]; exact ⟨rfl, rfl, hStep⟩
  · obtain ⟨obj, hobj⟩ := hInvNeedsO (H.erase o) m' hm'
    rw [lkHeapMap_erase_self] at hobj; cases hobj

end

/-! ## 6. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 SfUnifiedCompiledCalleeEnv
#assert_std3 sfUnifiedExtraFns
#assert_std3 sfUnifiedExtraSpecs
#assert_std3 sfUnifiedCompiledEnv
#assert_std3 sfUnifiedCompiledEnv_sound
#assert_std3 sfUnifiedCompiledCalleeEnv_compiled
#assert_std3 SfUnifiedTcLowerCicCoreBundle
#assert_std3 SfUnifiedTcLowerCicStateBundle
#assert_std3 SfUnifiedTcLowerCicBundle
#assert_std3 sfUnifiedTcLowerCicBundle_of_env
#assert_std3 sfUnifiedTcLowerCicBundle_compiled
#assert_std3 sfUnifiedTcLowerCicBundle_nativeBinCb8
#assert_std3 sfUnifiedTcInvAt_to_univTcZoneInv
#assert_std3 lkEnvEmpty
#assert_std3 sfUnifiedCicMeta_empty
#assert_std3 tcLowerCicInvH_dec_drop_unscoped_obstruction

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWp
