/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWp
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWp
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfCastBWpAll
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructCastBWpAll
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaCastBWpAll
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicSound
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E Unified 438-Fn TypeChecker Soundness Assembly: Foundation (`UnivTcFullAssemblyWpBase`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) shared foundation for Wave-E Worker
`SF-E1`, unifying ALL FIVE merged Wave-D TypeChecker tracks (`SF-D3`, `SF-D4a`, `SF-D4b`, `SF-D5a`,
`SF-D5b`) directly on ONE common `SfUnifiedTcInvAt`-backed invariant and ONE closed `804`-fn
zero-mock compiled environment for `SF-C2`'s `438`-fn (`102` cyclic `lkTcFullRecMod` + `336`
`LiveAccelWp`) engine:

1. **Unified Frame (`SfAssemblyFrame`) & Unified `SfUnifiedTcInvAt`-Backed Invariant
   (`SfAssemblyInvH`)**:
   - `SfAssemblyFrame := { tcFr : TcFrame, headPin : Option (BitVec 64) }`, providing:
     - `sfAssemblyFrameOps : TcFrameOps SfAssemblyFrame` (`SF-D5a` scratch vectors),
     - `sfEmbed4a : TcFrame × BitVec 64 → SfAssemblyFrame` (`SF-D4a` `headOf`/`frUpd`),
     - `SfAssemblyInvH`: wraps `SF-D3`'s `SfUnifiedTcInvAt` + read-only `SfAssemblyHeapWf` +
       optional `headPin`, with `sfAssemblyInvH_to_liveHeapInv`,
       `sfAssemblyInvH_to_liveHeapBackedCastH`, `sfAssemblyInvH_frame_sep`, and
       `sfAssemblyInvH_expr_det` (`0`-assumption concrete memory determinism for
       `LkTcCallbackBridgeH`).
2. **Closed `804`-Fn + `336`-Fn Zero-Shadowing Compiled Environment (`sfAssemblyCompiledEnv Ψ`)**:
   - Extends `SF-D3`'s `801`-fn `sfUnifiedCompiledEnv Ψ` (`sfLowerCompiledMod`, `0` mocks, `0`
     externs, `0` exits) with `3` additional real compiled C0 functions (`lk_tc_level_list_equiv`,
     `lk_tc_is_constructor_app`, `lk_lctx_validate_fvars`) plus `lkDecExtUncondSpec`
     (`lk_dec_ext_uncond_wp` on `lk_dec`), and joins with `lkTcStateLiveCertEnv Ψ` (`336` live fns)
     via `envOr` (**ZERO `Env.override` shadowing!**), discharging:
     - ALL `66` `SF-D3` fields (`SfUnifiedCompiledCalleeEnv`),
     - ALL **`40/40`** `SF-D4b` `LkWhnfRecCompiledSpecs`,
     - ALL **`15/15`** `SF-D5b` compiled C0 delta specs,
     - ALL **`8/8`** + `Env`/`Core` `SF-D5a` compiled C0 specs
     directly on ONE closed zero-mock compiled environment (`sfAssemblyCoreCompiledEnv_sound` &
     `sfAssemblyCompiledEnv_sound`)!
3. **Refined Same-Heap / `LkHeapExt` Lemmas on `SfUnifiedTcBodyAt` (with Live `lkNameGenMem`)**:
   - `sfu_lk_inc_pres_head` (`LkHeapExt H (H.incAtN o 1)`),
   - `sfu_setErr_ext_spec` (`LkHeapExt H H'` → `BorrowStepH S H H'`).
   (Candid `TrExprCastB` vs `TrExprS` obstructions live in `UnivTcFullAssemblyWpDeepWhnf`.)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.Cert
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgReplace
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel6
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgInstantiate3
open LeanQbe.T.Examples.LeanKernel.Core.ProofsLevelCanonicalMain
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Cert
open LeanQbe.T.Examples.LeanKernel.Env.CertSegs
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDeclExtra
open LeanQbe.T.Examples.LeanKernel.Env.ProofsEnv
open LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstreamBase
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaSound
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtx
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.State
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LiveAccelWp
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpCore
  (LkHeapTcWf lkHeapTcWf_incAtN lkObjCsSzWf_incAtN)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase
  hiding LkNoNonMissingSyntaxMData lkExprMemDet_of_no_nonmissing_syntax
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
  (lkTwoZoneExt_inc_step lkTwoZoneExt_to_liveHeapInv)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv (SfTcDyn SfTcCaches)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpState
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCompiled
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpState
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpMeta
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
  (rcAdd1 rcFull rcSupp rc_le_add1 LkRcInv heapReach_mono_root)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpDecOom
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
  (allocMapUnion LkHeapMpzBoundWf lkRcInv_inc)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInst
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpRc
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructWpBase
  hiding lkExprLC
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructCastBWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaCastBWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicSound
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcFullAssemblyWpBase leaked arch imports: {arch.toList}"

private theorem func_wp_to_wpRoInd_a {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {as rs : List Ty} {f : Func as rs} {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.wp Γ f xs m Q X) : Func.wpRoInd ro Γ Ψ f xs m Q X :=
  wpRoInd_conseq
    ⟨⟨fun _ _ h0 => by simp [RoState.empty] at h0,
      fun _ _ h0 => by simp [RoState.empty] at h0⟩,
     fun _ _ h0 => by simp [RoState.empty] at h0⟩
    (fun _ _ _ _ _ _ _ hg => hg) (fun _ _ _ _ _ _ _ hp => False.elim hp)
    (fun _ _ hq => hq) (fun _ _ _ _ hx => hx) _ m ((wp_iff_wpRoInd_empty _ m).mp h)

private theorem envOfTable_impl_sound_a {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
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

private theorem sat_append_split_a {Γ : Env} {s1 s2 : List SpecEntry}
    (h : Γ.Sat (s1 ++ s2)) : Γ.Sat s1 ∧ Γ.Sat s2 :=
  ⟨fun e he => h e (List.mem_append_left s2 he),
   fun e he => h e (List.mem_append_right s1 he)⟩

private theorem has_of_sat_mem_a {Γ : Env} {tbl : List SpecEntry} (hSat : Γ.Sat tbl)
    {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (hmem : ⟨nm, as, bs, S, false⟩ ∈ tbl) : Γ.Has nm S :=
  Env.Sat.has_of_noExit_false hSat hmem rfl

local macro "mem_spec_a" tbl:ident : tactic =>
  `(tactic| (dsimp only [$tbl:ident]
             repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))

private theorem lkLevelIsEquivalentSpec_mono_a : SpecMono lkLevelIsEquivalentSpec := by
  rintro ⟨rt, pool, a, b, ⟨⟩⟩ m Q1 Q2 _ _
    ⟨WSt, W, ops, hLt, hCan, s0, ext, F, u1, u2, h1, h2, h3, h4, h5, h6, hQ⟩ himp
  exact ⟨WSt, W, ops, hLt, hCan, s0, ext, F, u1, u2, h1, h2, h3, h4, h5, h6,
    fun r s' m' hst hm' hr => himp _ _ (hQ r s' m' hst hm' hr)⟩

private theorem lkSfEnvFindRtLocalSpec_mono_a : SpecMono lkSfEnvFindRtLocalSpec := by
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

private theorem lkTcStateFullCertSpecs_nodup_a :
    (lkTcStateFullCertSpecs.map SpecEntry.name).Nodup :=
  nodup_of_checkAcyclicTrie lkTcStateFullCertMod_checkAcyclicTrie
    (by have h := congrArg (List.map Prod.fst) lkTcStateFullCertSpecs_sigs
        simpa only [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using h)

private theorem sfLowerExtraSpecs_nodup_a (Ψ : CodeSpecEnv) :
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

public section

/-! ## 1. Unified Frame (`SfAssemblyFrame`) & Unified `SfUnifiedTcInvAt`-Backed Invariant -/

/-- Unified polymorphic frame parameter shared natively by ALL 5 Wave-D tracks (`SF-D3`, `SF-D4a`,
`SF-D4b`, `SF-D5a`, `SF-D5b`) and `SF-C2`'s `438`-fn engine:
- `tcFr : TcFrame` tracks scratch vector `AllocMap` and spatial memory frame `Mem 64 → Prop`,
- `headPin : Option (BitVec 64)` optionally pins `tc + 8#64` (`lctx.head`) inside `SF-D4a` binder
  scopes while staying `none` across `SF-D5a` binder pushes! -/
structure SfAssemblyFrame where
  tcFr : TcFrame
  headPin : Option (BitVec 64) := none

/-- Lawful `TcFrameOps` lens for `SfAssemblyFrame` (`SF-D5a` scratch-vector compatibility). -/
@[expose] def sfAssemblyFrameOps : TcFrameOps SfAssemblyFrame where
  getTc := SfAssemblyFrame.tcFr
  setTc := fun fr tc => { fr with tcFr := tc }
  get_set := fun _ _ => rfl
  set_get := fun ⟨_, _⟩ => rfl
  set_set := fun _ _ _ => rfl

/-- Embed `SF-D4a`'s `(TcFrame × BitVec 64)` frame into `SfAssemblyFrame` with pinned `lctx.head`.
-/
@[expose] def sfEmbed4a (p : TcFrame × BitVec 64) : SfAssemblyFrame :=
  ⟨p.1, some p.2⟩

/-- Read-only structural AST / universe-size bounds on tracked heap `H` required across
`SF-D4a` (`appNumArgs < 2^61`, `cinfo_levels_wf`, `lvls_offset_lt`) and `SF-D5b`
(`LkHeapLevelSizeWf H`). Preserved unconditionally across `H.incAtN`, `H.decSharedAt`, and
subheap drops! -/
@[expose] def SfAssemblyHeapWf (H : LkHeapMap) : Prop :=
  LkHeapLevelSizeWf H ∧
  (∀ p e, LiveExprIn H p e → lkExprAppNumArgs e < 2 ^ 61) ∧
  (∀ ci cinfo, LiveCInfoIn H ci cinfo →
    lkExprLevelsReduced cinfo.toConstantVal.type ∧
    lkExprLevelsDepthLt cinfo.toConstantVal.type (2 ^ 63)) ∧
  (∀ lsP lvls, LiveLevelsIn H lsP lvls → ∀ u ∈ lvls, u.getOffset < 2 ^ 63)

theorem sfAssemblyHeapWf_empty : SfAssemblyHeapWf LkHeapMap.empty := by
  have hNoCtor : ∀ {p tag objs sc}, ¬ LkTwoZoneCtor LkHeapMap.empty LkPersistMap.empty p tag objs sc
    := by
    intro p tag objs sc ⟨_, _, h⟩
    rcases h with ⟨_, ho, _⟩ | ⟨_, hp, _⟩
    · cases ho
    · cases hp
  have hNoLvl : ∀ {p u}, LiveLevelIn LkHeapMap.empty p u → u = .zero := by
    intro p u hu; cases u with
    | zero => rfl
    | succ _ | param _ | mvar _ => rcases hu with ⟨_, hc, _⟩; exact False.elim (hNoCtor hc)
    | max _ _ | imax _ _ => rcases hu with ⟨_, _, hc, _⟩; exact False.elim (hNoCtor hc)
  refine ⟨fun p u hu => by rw [hNoLvl hu]; decide, fun p e he => ?_, fun ci cinfo hci => ?_,
    fun lsP lvls hls u hu => ?_⟩
  · cases e with
    | bvar _ | fvar _ | mvar _ | sort _ | lit _ =>
      rcases he with ⟨_, hc, _⟩; exact (hNoCtor hc).elim
    | const _ _ | app _ _ | mdata _ _ => rcases he with ⟨_, _, hc, _⟩; exact (hNoCtor hc).elim
    | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ =>
      rcases he with ⟨_, _, _, hc, _⟩; exact (hNoCtor hc).elim
    | letE _ _ _ _ _ => rcases he with ⟨_, _, _, _, hc, _⟩; exact (hNoCtor hc).elim
  · cases cinfo <;> (rcases hci with ⟨_, hc, _⟩; exact (hNoCtor hc).elim)
  · cases lvls with
    | nil => cases hu
    | cons _ _ => rcases hls with ⟨_, _, hc, _⟩; exact (hNoCtor hc).elim

theorem sfAssemblyHeapWf_of_sub {H H' : LkHeapMap}
    (hsub : ∀ p o', H' p = some o' → ∃ o0, H p = some o0 ∧ o'.pay = o0.pay ∧
      o'.hdr.tag = o0.hdr.tag ∧ o'.hdr.other = o0.hdr.other ∧
      o'.hdr.csSz = o0.hdr.csSz)
    (hwf : SfAssemblyHeapWf H) : SfAssemblyHeapWf H' := by
  have hle : H' ⊆_heap H := fun p o' _ hp =>
    let ⟨o0, ho0, hp1, ht1, ho1, hcs1⟩ := hsub p o' hp
    ⟨o0, ho0, hp1.symm, ht1.symm, ho1.symm, hcs1.symm⟩
  exact ⟨fun p u hu => hwf.1 p u (liveLevelIn_mono hle hu),
    fun p e he => hwf.2.1 p e (liveExprIn_mono hle he),
    fun ci cinfo hci => hwf.2.2.1 ci cinfo (liveCInfoIn_mono hle hci),
    fun lsP lvls hls => hwf.2.2.2 lsP lvls (liveLevelsIn_mono hle hls)⟩

theorem sfAssemblyHeapWf_incAtN {H : LkHeapMap} (hwf : SfAssemblyHeapWf H) (x : BitVec 64) :
    SfAssemblyHeapWf (H.incAtN x 1) := by
  refine sfAssemblyHeapWf_of_sub (fun p o' hp => ?_) hwf
  unfold LkHeapMap.incAtN at hp
  cases hx : H x with
  | none => rw [hx] at hp; exact ⟨o', hp, rfl, rfl, rfl, rfl⟩
  | some ox =>
    rw [hx] at hp; by_cases hpx : p = x
    · subst hpx; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hp; subst hp
      have hf : (lkIncRcN ox.hdr 1).tag = ox.hdr.tag ∧ (lkIncRcN ox.hdr 1).other = ox.hdr.other ∧
          (lkIncRcN ox.hdr 1).csSz = ox.hdr.csSz := by
        unfold lkIncRcN; split
        · exact ⟨rfl, rfl, rfl⟩
        · split
          · split <;> exact ⟨rfl, rfl, rfl⟩
          · split
            · exact ⟨rfl, rfl, rfl⟩
            · split <;> exact ⟨rfl, rfl, rfl⟩
      exact ⟨ox, hx, rfl, hf.1, hf.2.1, hf.2.2⟩
    · simp only [LkHeapMap.insert, hpx, ↓reduceIte] at hp; exact ⟨o', hp, rfl, rfl, rfl, rfl⟩

/-- Unified body of `SfAssemblyInvH` (`LkRcAcc` + `LkTwoZoneExtInv` + 19-rule caches + live
`lkNameGenMem (st + 24)` covered in `R_loc` + unique `LocalDecl` chains + `lkEnvLiveMemVerCov` +
`SF-4a` Mode-V hooks) decoupled from the pure side-condition `LkExtFramed A F`, so `SfAssemblyInvH`
simultaneously satisfies:
- live `lkNameGenMem (st + 24)` (`P0-2`, ZERO unmapped `st + 24` gap!),
- direct `inv_lparams` & `inv_lctx_save` (ALL `13/13` structural `inv_*` of `TcLowerCicInvH`!),
- exact `SF-D4a` `invH_frUpd_sep` and `SF-D5a` unconditional `inv_frame_sep`! -/
@[expose] def SfUnifiedTcBodyAt {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv)
    (fvSt : SfFVarStore) (H : LkHeapMap) (R : BitVec 64 → Nat) (A : AllocMap)
    (F : Mem 64 → Prop) (Δ : VLCtx) (lps : List LkName) (k : Nat) (m : Mem 64) : Prop :=
  ∃ (dyn : SfTcDyn) (cs : SfTcCaches) (R_pin : BitVec 64 → Nat)
    (ngPfx ngIdx : BitVec 64) (pfxNm : LkName),
    let R_loc : BitVec 64 → Nat := fun p => sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p
    (∀ p, cs.bufLive p = none ∨ A p = none) ∧
    LkHeapWf H ∧ LkHeapNoDanglingH H ∧ LkHeapTcWf cfg.base.M H ∧
    UnivTcWhnfDeepWpBase.LkHeapMpzWf H ∧ LkHeapMpzBoundWf H ∧
    (∀ p o, H p = some o → LkObjCsSzWf o) ∧
    LkRcInv H (fun p => R_loc p + rcFull cfg.R_env R p) ∧
    (∀ p, rcSupp (fun q => R_loc q + rcFull cfg.R_env R q) p → LkLiveObjAtH H p) ∧
    SfUnifiedCachesWf InBound bud env oc lkenv lps v fvSt H R_pin cs ∧
    dyn.fl.toNat ≤ k ∧
    SfCtxCompatCastB InBound bud env oc lkenv lps v fvSt Δ ∧
    VLCtx.FVarsNodup Δ.entries ∧
    LiveVLCtxChainWfCastB InBound bud env oc lkenv lps v H dyn.head Δ.entries ∧
    (∀ (Δ0 : VLCtx) p, LiveVLCtxChainWfCastB InBound bud env oc lkenv lps v H p Δ0.entries →
      SfCtxCompatCastB InBound bud env oc lkenv lps v fvSt Δ0) ∧
    (∀ (Δ0 : VLCtx) p1 p2, LiveVLCtxChainWfCastB InBound bud env oc lkenv lps v H p1 Δ0.entries →
      LiveVLCtxChainWfCastB InBound bud env oc lkenv lps v H p2 Δ0.entries → p1 = p2) ∧
    LiveLpsIn H dyn.lpP lps ∧
    LiveNameIn H ngPfx pfxNm ∧
    (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆
     lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool
       cfg.base.defSafety dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad
       dyn.d1 dyn.d2 dyn.dn cfg.base.hooks cfg.base.natMax ⋆
     cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
     cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
     lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆
     cs.mem cfg.base.st ⋆
     cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
     lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
     SfUnifiedHooksMem cfg Ψ ⋆ F) m

theorem lkNameGenMem_to_region_a {p a b : BitVec 64} {m : Mem 64}
    (h : lkNameGenMem p a b m) : region p 16 m := by
  unfold lkNameGenMem at h
  rw [show (16 : Nat) = 8 + 8 from rfl, region_split (by decide)]
  have h1 : (region p 8 ⋆ cell64 (p + 8#64) b) m := sep_mono (fun _ => cell64_to_region) h
  have h2 : (region (p + 8#64) 8 ⋆ region p 8) m :=
    sep_mono (fun _ => cell64_to_region) (by fperm h1 : (cell64 (p + 8#64) b ⋆ region p 8) m)
  fperm h2

theorem sfUnifiedTcBodyAt_to_sfUnifiedInvAt_empty {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ fvSt H R A F lps k m}
    (hFr : LkExtFramed A F) (hlpCov : ∀ lp, LiveLpsIn H lp lps →
      lp = 1#64 ∨ HeapReach H (rcSupp cfg.R_env) lp)
    (hb : SfUnifiedTcBodyAt cfg Ψ fvSt H R A F .empty lps k m) :
    SfUnifiedTcInvAt cfg Ψ fvSt H (R, A, F) .empty lps k m := by
  rcases hb with ⟨dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, hdisj, hwf, hnd, htc, hmpz, hmpzB, hcs0,
    hrc, hRlive, hcs, hfl, hcompat, hndV, hch, _, _, hlp, _, hmem⟩
  have hhd1 : dyn.head = 1#64 := hch
  let R_pin' : BitVec 64 → Nat := fun p => R_pin p + rcUnit ngPfx p
  have hrc' : LkRcInv H (fun p => (rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin' p) +
      rcFull cfg.R_env R p) := by
    obtain ⟨addrs, hndA, hdomA, hacc⟩ := hrc
    refine ⟨addrs, hndA, hdomA, fun p o hp => ?_⟩
    have hp1 : p ≠ 1#64 := fun h => by
      subst h; exact absurd (hwf 1#64 o hp).2 (by decide)
    have hEq : (rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin' p) + rcFull cfg.R_env R p =
        (sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p) + rcFull cfg.R_env R p := by
      dsimp only [R_pin']; rw [hhd1, rcUnit, ite_eq_right hp1]; omega
    dsimp only; rw [hEq]; exact hacc p o hp
  have hRlive' : ∀ p, rcSupp (fun q => (rcUnit dyn.head q + sfTcCachesMapRc cs q + R_pin' q) +
      rcFull cfg.R_env R q) p → LkLiveObjAtH H p := fun p hp => by
    by_cases hp1 : p = 1#64
    · subst hp1; exact Or.inr (Or.inl (by decide))
    · apply hRlive p; unfold rcSupp at hp ⊢; dsimp only [R_pin'] at hp ⊢
      rw [hhd1, rcUnit, ite_eq_right hp1] at hp; omega
  have hrlp' :
      dyn.lpP = 1#64 ∨ HeapReach H (rcSupp (fun q => R_pin' q + cfg.R_env q)) dyn.lpP :=
    (hlpCov dyn.lpP hlp).imp id (heapReach_mono_root (fun q hq => by
      unfold rcSupp R_pin' at *; dsimp only at *; omega) dyn.lpP)
  have hmem' : (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆
      lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool
        cfg.base.defSafety dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad
        dyn.d1 dyn.d2 dyn.dn cfg.base.hooks cfg.base.natMax ⋆
      cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
      cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆ region (cfg.base.st + 24#64) 16 ⋆
      cs.mem cfg.base.st ⋆
      cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
      lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
      SfUnifiedHooksMem cfg Ψ ⋆ F) m := by
    have h1 := sep_mono (fun _ => lkNameGenMem_to_region_a)
      (by fperm hmem : (lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆ _) m)
    fperm h1
  exact ⟨hFr, dyn, cs, R_pin', hdisj, hwf, hnd, htc, hmpz, hmpzB, hcs0, hrc', hRlive',
    sfUnifiedCachesWf_mono_Rpin (fun _ => Nat.le_add_right _ _) hcs, hfl, hcompat, hndV,
    hch, hlp, hrlp', hmem'⟩

theorem SfUnifiedTcBodyAt.to_liveHeapInv
    {InBound bud env oc lkenv v okV cfg Ψ fvSt H R A F Δ lps k m}
    (h : SfUnifiedTcBodyAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H R A F Δ lps k m) :
    LkLiveHeapInv cfg.base.rt H m := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hcs0, _, _, _, _, _, _, _, _, _, _, _, hm⟩
  exact lkTwoZoneExt_to_liveHeapInv (by fperm hm) hcs0

theorem SfUnifiedTcBodyAt.to_heapWf {InBound bud env oc lkenv v okV cfg Ψ fvSt H R A F Δ lps k m}
    (h : SfUnifiedTcBodyAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H R A F Δ lps k m) : LkHeapWf H :=
  let ⟨_, _, _, _, _, _, _, hwf, _⟩ := h; hwf

theorem SfUnifiedTcBodyAt.to_noDangling
    {InBound bud env oc lkenv v okV cfg Ψ fvSt H R A F Δ lps k m}
    (h : SfUnifiedTcBodyAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H R A F Δ lps k m) :
    LkHeapNoDanglingH H :=
  let ⟨_, _, _, _, _, _, _, _, hnd, _⟩ := h; hnd

/-- **Unified Wave-E TypeChecker Invariant (`SfAssemblyInvH`)**:
wraps `SfUnifiedTcBodyAt` (exact `LkRcAcc` + `LkTwoZoneExtInv` + live `lkNameGenMem (st + 24)` +
19-rule caches + unique `LocalDecl` chains + `lkEnvLiveMemVerCov` + `SF-4a` Mode-V hooks) together
with `SfAssemblyHeapWf` and optional `Fr.headPin`, matching `SF-C2`, `SF-D4a`, `SF-D4b`, `SF-D5a`,
and `SF-D5b` on ONE common invariant! -/
@[expose] def SfAssemblyInvH {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv)
    (H : LkHeapMap) (Fr : SfAssemblyFrame) (Δ : VLCtx) (lps : List LkName)
    (k : Nat) (m : Mem 64) : Prop :=
  ∃ fvSt R,
    SfUnifiedTcBodyAt cfg Ψ fvSt H R Fr.tcFr.allocs Fr.tcFr.mem Δ lps k m ∧
    SfAssemblyHeapWf H ∧
    (∀ h, Fr.headPin = some h → ∃ R0, (cell64 (cfg.base.tc + 8#64) h ⋆ R0) m)

theorem sfAssemblyInvH_of_body {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ fvSt H R Fr Δ lps k m}
    (hb : SfUnifiedTcBodyAt cfg Ψ fvSt H R Fr.tcFr.allocs Fr.tcFr.mem Δ lps k m)
    (hw : SfAssemblyHeapWf H)
    (hp : ∀ h, Fr.headPin = some h → ∃ R0, (cell64 (cfg.base.tc + 8#64) h ⋆ R0) m) :
    SfAssemblyInvH cfg Ψ H Fr Δ lps k m :=
  ⟨fvSt, R, hb, hw, hp⟩

theorem sfAssemblyInvH_to_body {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ H Fr Δ lps k m}
    (hm : SfAssemblyInvH cfg Ψ H Fr Δ lps k m) :
    ∃ fvSt R,
      SfUnifiedTcBodyAt cfg Ψ fvSt H R Fr.tcFr.allocs Fr.tcFr.mem Δ lps k m ∧
      SfAssemblyHeapWf H :=
  let ⟨fvSt, R, hb, hw, _⟩ := hm; ⟨fvSt, R, hb, hw⟩

theorem sfAssemblyInvH_emptyFrame_iff_body {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ H Δ lps k m} :
    SfAssemblyInvH cfg Ψ H ⟨⟨AllocMap.empty, emp⟩, none⟩ Δ lps k m ↔
      ∃ fvSt R,
        SfUnifiedTcBodyAt cfg Ψ fvSt H R AllocMap.empty emp Δ lps k m ∧
        SfAssemblyHeapWf H :=
  ⟨sfAssemblyInvH_to_body,
   fun ⟨fvSt, R, hb, hw⟩ => sfAssemblyInvH_of_body hb hw (fun _ h => by cases h)⟩

theorem sfAssemblyInvH_to_liveHeapInv {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ H Fr Δ lps k m}
    (hm : SfAssemblyInvH cfg Ψ H Fr Δ lps k m) : LkLiveHeapInv cfg.base.rt H m :=
  let ⟨_, _, hu, _, _⟩ := hm; hu.to_liveHeapInv

theorem sfAssemblyInvH_to_heapWf {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ H Fr Δ lps k m}
    (hm : SfAssemblyInvH cfg Ψ H Fr Δ lps k m) : LkHeapWf H :=
  let ⟨_, _, hu, _, _⟩ := hm; hu.to_heapWf

theorem sfAssemblyInvH_to_noDangling {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ H Fr Δ lps k m}
    (hm : SfAssemblyInvH cfg Ψ H Fr Δ lps k m) : LkHeapNoDanglingH H :=
  let ⟨_, _, hu, _, _⟩ := hm; hu.to_noDangling

theorem sfAssemblyInvH_to_heapAssmWf {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ H Fr Δ lps k m}
    (hm : SfAssemblyInvH cfg Ψ H Fr Δ lps k m) : SfAssemblyHeapWf H :=
  let ⟨_, _, _, hw, _⟩ := hm; hw

theorem sfAssemblyInvH_dropHeadPin {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ H Fr Δ lps k m}
    (hm : SfAssemblyInvH cfg Ψ H Fr Δ lps k m) :
    SfAssemblyInvH cfg Ψ H ⟨Fr.tcFr, none⟩ Δ lps k m :=
  let ⟨fvSt, R, hu, hw, _⟩ := hm; ⟨fvSt, R, hu, hw, fun _ h => by cases h⟩

theorem sfAssemblyInvH_headPin_live {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ H tcFr h Δ lps k m}
    (hm : SfAssemblyInvH cfg Ψ H ⟨tcFr, some h⟩ Δ lps k m) : LkLiveObjAtH H h := by
  obtain ⟨fvSt, R, ⟨dyn, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hch, _, _, _, _,
    hmem⟩, _, hpin⟩ := hm
  obtain ⟨R0, hcell⟩ := hpin h rfl
  have heq : h = dyn.head :=
    Option.some.inj ((loadVal_cell64 hcell).symm.trans
      (loadVal_cell64 (by unfold lkTypeCheckerMem lkLocalCtxMem at hmem; fperm hmem)))
  rw [heq]
  exact UnivTcCicRuntimeWpCore.liveVLCtxChainIn_liveObjAt
    (liveVLCtxChainWf_to_chainIn (liveVLCtxChainWfCastB_to_chainWf hch))

/-- Direct discharge of `SF-D5b`'s `TcLiveHeapBackedCastH` from `SfAssemblyInvH` (`0` extra
assumptions!). -/
theorem sfAssemblyInvH_to_liveHeapBackedCastH {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv) :
    TcLiveHeapBackedCastH SfAssemblyFrame cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc
      (SfAssemblyInvH cfg Ψ) where
  inv_live := fun {H Fr Δ lps k m} hm => by
    obtain ⟨fvSt, R, hu, hw, _⟩ := hm
    have hlive := hu.to_liveHeapInv
    rcases hu with ⟨dyn, cs, R_pin, _, _, _, _, _, hnd, _, _, hmpzB, _, _, _, _, _, _, _, _, _, _,
      _, _, hmem⟩
    unfold lkTypeCheckerMem at hmem
    exact ⟨hlive, fun p o a s d ls c hp hpay =>
      Nat.lt_trans (hmpzB p o a s d ls c hp hpay) (by decide),
      hw.1, hnd, cfg.base.envP, _, by fperm hmem⟩

/-- Direct UNCONDITIONAL discharge of `SF-D5a`'s `inv_frame_sep` on `SfAssemblyInvH`! -/
theorem sfAssemblyInvH_frame_sep {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ H Fr Δ lps k m}
    (hm : SfAssemblyInvH cfg Ψ H Fr Δ lps k m) :
    ∃ Core : Mem 64 → Prop, (Core ⋆ Fr.tcFr.mem) m ∧
      ∀ (F' : Mem 64 → Prop) m', (Core ⋆ F') m' →
        SfAssemblyInvH cfg Ψ H { Fr with tcFr := ⟨Fr.tcFr.allocs, F'⟩ } Δ lps k m' := by
  obtain ⟨fvSt, R, hu, hw, hpin⟩ := hm
  rcases hu with ⟨dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
    hfl, h11, h12, h13, h14, h15, h16, h17, hmem⟩
  let Core : Mem 64 → Prop :=
    LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty (allocMapUnion cs.bufLive Fr.tcFr.allocs) ⋆
    lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool
      cfg.base.defSafety dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad
      dyn.d1 dyn.d2 dyn.dn cfg.base.hooks cfg.base.natMax ⋆
    cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
    cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
    lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆
    cs.mem cfg.base.st ⋆
    cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
    lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
    SfUnifiedHooksMem cfg Ψ
  have hCore : (Core ⋆ Fr.tcFr.mem) m := by dsimp only [Core]; fperm hmem
  have hHeadEq : ∀ h, Fr.headPin = some h → h = dyn.head := fun h hh => by
    obtain ⟨R0, hR0⟩ := hpin h hh
    have hc := hmem; unfold lkTypeCheckerMem lkLocalCtxMem at hc
    exact Option.some.inj ((loadVal_cell64 hR0).symm.trans (loadVal_cell64 (by fperm hc)))
  refine ⟨Core, hCore, fun F' m' hm' => ⟨fvSt, R, ⟨dyn, cs, R_pin, ngPfx, ngIdx, pfxNm,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hfl, h11, h12, h13, h14, h15, h16, h17,
    by dsimp only [Core] at hm'; fperm hm'⟩, hw, fun h hh => ?_⟩⟩
  rw [hHeadEq h hh]
  dsimp only [Core] at hm'; unfold lkTypeCheckerMem lkLocalCtxMem at hm'
  exact ⟨_, by fperm hm'⟩

/-- Exact `SF-D4a` `invH_frUpd_sep` equivalence on `SfAssemblyInvH`: splitting arbitrary `P` off
`P ⋆ F0` commutes with `SfAssemblyInvH` as an unconditional `↔`! -/
theorem sfAssemblyInvH_sep_P {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV}
    {Ψ H ext head? F0 P Δ lps k m} :
    SfAssemblyInvH cfg Ψ H ⟨⟨ext, P ⋆ F0⟩, head?⟩ Δ lps k m ↔
      (SfAssemblyInvH cfg Ψ H ⟨⟨ext, emp ⋆ F0⟩, head?⟩ Δ lps k ⋆ P) m := by
  constructor
  · rintro ⟨fvSt, R, ⟨dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, h1, h2, h3, h4, h5, h6, h7, h8, h9,
      h10, hfl, h11, h12, h13, h14, h15, h16, h17, hmem⟩, hw, hp⟩
    have hHeadEq : ∀ h, head? = some h → h = dyn.head := fun h hh => by
      obtain ⟨R0, hR0⟩ := hp h hh
      exact Option.some.inj ((loadVal_cell64 hR0).symm.trans
        (loadVal_cell64 (by unfold lkTypeCheckerMem lkLocalCtxMem at hmem; fperm hmem)))
    have hsp : ((LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty (allocMapUnion cs.bufLive ext) ⋆
        lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool
          cfg.base.defSafety dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad
          dyn.d1 dyn.d2 dyn.dn cfg.base.hooks cfg.base.natMax ⋆
        cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
        cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
        lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆
        cs.mem cfg.base.st ⋆
        cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
        lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
        SfUnifiedHooksMem cfg Ψ ⋆ (emp ⋆ F0)) ⋆ P) m := by fperm hmem
    refine sep_mono (fun m1 hm1 => ⟨fvSt, R, ⟨dyn, cs, R_pin, ngPfx, ngIdx, pfxNm,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hfl, h11, h12, h13, h14, h15, h16, h17, hm1⟩,
      hw, fun h hh => ?_⟩) hsp
    rw [hHeadEq h hh]; unfold lkTypeCheckerMem lkLocalCtxMem at hm1; exact ⟨_, by fperm hm1⟩
  · intro hsp
    obtain ⟨m1, m2, hu, hd, ⟨fvSt, R, ⟨dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, h1, h2, h3, h4, h5,
      h6, h7, h8, h9, h10, hfl, h11, h12, h13, h14, h15, h16, h17, hm1⟩, hw, hp1⟩, hP⟩ :=
      sep_iff.mp hsp
    have hHeadEq : ∀ h, head? = some h → h = dyn.head := fun h hh => by
      obtain ⟨R0, hR0⟩ := hp1 h hh
      exact Option.some.inj ((loadVal_cell64 hR0).symm.trans
        (loadVal_cell64 (by unfold lkTypeCheckerMem lkLocalCtxMem at hm1; fperm hm1)))
    have hjoin : ((LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty (allocMapUnion cs.bufLive ext) ⋆
        lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool
          cfg.base.defSafety dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad
          dyn.d1 dyn.d2 dyn.dn cfg.base.hooks cfg.base.natMax ⋆
        cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
        cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
        lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆
        cs.mem cfg.base.st ⋆
        cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
        lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
        SfUnifiedHooksMem cfg Ψ ⋆ (emp ⋆ F0)) ⋆ P) m :=
      sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hP⟩
    have hm' : (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty (allocMapUnion cs.bufLive ext) ⋆
        lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool
          cfg.base.defSafety dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad
          dyn.d1 dyn.d2 dyn.dn cfg.base.hooks cfg.base.natMax ⋆
        cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
        cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
        lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆
        cs.mem cfg.base.st ⋆
        cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
        lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
        SfUnifiedHooksMem cfg Ψ ⋆ (P ⋆ F0)) m := by fperm hjoin
    refine ⟨fvSt, R, ⟨dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, h1, h2, h3, h4, h5, h6, h7, h8, h9,
      h10, hfl, h11, h12, h13, h14, h15, h16, h17, hm'⟩, hw, fun h hh => ?_⟩
    rw [hHeadEq h hh]; unfold lkTypeCheckerMem lkLocalCtxMem at hm'; exact ⟨_, by fperm hm'⟩

end

/-! ### Private Cross-Heap Concrete Memory Determinism Helpers -/

private theorem bv64_add_off_a (p : BitVec 64) (a b : Nat) (h : a + b < 2 ^ 64) :
    p + BitVec.ofNat 64 a + BitVec.ofNat 64 b = p + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : a < 2 ^ 64), Nat.mod_eq_of_lt (by omega : b < 2 ^ 64),
    Nat.mod_eq_of_lt h]

private theorem liveCtor_sc_byte_a {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    {q : BitVec 64} {tag : Nat} {objs : List (BitVec 64)} {sc : List UInt8}
    (hinv : LkLiveHeapInv rt H m) (hc : LkTwoZoneCtor H LkPersistMap.empty q tag objs sc)
    {k : Nat} (hk : k < sc.length) :
    ∃ R, (cell (t := i8) (q + BitVec.ofNat 64 (8 + objs.length * 8 + k)) sc[k].toBitVec ⋆ R) m := by
  rcases hc with ⟨_, _, ⟨o, ho, _, _, hpay⟩ | ⟨_, hp, _⟩⟩
  · obtain ⟨R0, hobj⟩ := lkLiveHeapInv_obj_sep hinv ho
    have hwO : o.pay.Wf o.hdr o.cap := by
      rcases hinv with ⟨_, hsep⟩
      obtain ⟨_, _, _, _, ⟨_, _, _, _, _, _, hwf, _⟩, _⟩ := sep_iff.mp hsep
      exact (hwf q o ho).2.2.2.2.2.1
    dsimp only [LkHeapObj.atPtr] at hobj; rw [hpay] at hobj hwO
    dsimp only [LkObjPayload.atPtr, LkObjPayload.Wf] at hobj hwO
    have hfit : 8 + objs.length * 8 + sc.length ≤ 2 ^ 64 := by omega
    have hbs : (bytes (q + BitVec.ofNat 64 (8 + objs.length * 8)) sc ⋆
        (array64 (q + 8#64) objs ⋆
         region (q + BitVec.ofNat 64 (8 + objs.length * 8 + sc.length))
           (o.cap - (8 + objs.length * 8 + sc.length)) ⋆
         LeanObjHdr.bytesRep.atPtr q o.hdr ⋆ R0)) m := by fperm hobj
    obtain ⟨R, hcell⟩ := bytes_get_cell hk (by omega) hbs
    rw [bv64_add_off_a q (8 + objs.length * 8) k (by omega)] at hcell
    exact ⟨R, hcell⟩
  · cases hp

private theorem liveCtor_mem_agree_a {rt1 rt2 : BitVec 64} {H1 H2 : LkHeapMap} {m : Mem 64}
    {q : BitVec 64} {ta tb : Nat} {oa ob : List (BitVec 64)} {sa sb : List UInt8}
    (hi1 : LkLiveHeapInv rt1 H1 m) (hi2 : LkLiveHeapInv rt2 H2 m)
    (hca : LkTwoZoneCtor H1 LkPersistMap.empty q ta oa sa)
    (hcb : LkTwoZoneCtor H2 LkPersistMap.empty q tb ob sb) :
    ta = tb ∧ oa = ob ∧
    (∀ k (h1 : k < sa.length) (h2 : k < sb.length), sa[k]'h1 = sb[k]'h2) := by
  obtain ⟨ha, Ra, hta, hoa, _, hma⟩ := liveCtor_sep hi1 hca
  obtain ⟨hb, Rb, htb, hob, _, hmb⟩ := liveCtor_sep hi2 hcb
  rw [LeanObjHdr.bytesRep_atPtr_eq_cell64] at hma hmb
  have hwEq : ha.toWord = hb.toWord :=
    Option.some.inj ((loadVal_cell64 (by fperm hma)).symm.trans (loadVal_cell64 (by fperm hmb)))
  have hhEq : ha = hb := by
    rw [← LeanObjHdr.fromWord_toWord ha, hwEq, LeanObjHdr.fromWord_toWord hb]
  have htag : ta = tb := hta.symm.trans ((congrArg (fun x => x.tag.toNat) hhEq).trans htb)
  have hlen : oa.length = ob.length :=
    hoa.symm.trans ((congrArg (fun x => x.other.toNat) hhEq).trans hob)
  have hoaEq : oa = ob := List.ext_getElem hlen fun i h1 h2 => by
    obtain ⟨_, hmfa⟩ := liveCtor_field_cell64 hi1 hca h1
    obtain ⟨_, hmfb⟩ := liveCtor_field_cell64 hi2 hcb h2
    exact Option.some.inj ((loadVal_cell64 hmfa).symm.trans (loadVal_cell64 hmfb))
  refine ⟨htag, hoaEq, fun k h1 h2 => ?_⟩
  obtain ⟨_, h1b⟩ := liveCtor_sc_byte_a hi1 hca h1
  obtain ⟨_, h2b⟩ := liveCtor_sc_byte_a hi2 hcb h2
  rw [← hlen] at h2b
  have h8 := (loadVal_cell (t := i8) (by decide) h1b).symm.trans
    (loadVal_cell (t := i8) (by decide) h2b)
  exact UInt8.eq_of_toBitVec_eq (Option.some.inj h8)

private theorem liveStr_mem_det_a {rt1 rt2 : BitVec 64} {H1 H2 : LkHeapMap} {m : Mem 64}
    {q : BitVec 64} {s1 s2 : List UInt8}
    (hi1 : LkLiveHeapInv rt1 H1 m) (hi2 : LkLiveHeapInv rt2 H2 m)
    (hs1 : LiveStrIn H1 q s1) (hs2 : LiveStrIn H2 q s2) : s1 = s2 := by
  obtain ⟨hl1, R1, hm1s⟩ := liveStrIn_to_lkStringMemAt hi1 hs1
  obtain ⟨hl2, R2, hm2s⟩ := liveStrIn_to_lkStringMemAt hi2 hs2
  have hlenEq : s1.length = s2.length := by
    have hv1 := loadVal_cell64 (by fperm hm1s :
      (cell64 (q + 8#64) (BitVec.ofNat 64 (s1.length + 1)) ⋆ _) m)
    have hv2 := loadVal_cell64 (by fperm hm2s :
      (cell64 (q + 8#64) (BitVec.ofNat 64 (s2.length + 1)) ⋆ _) m)
    have hbv := congrArg BitVec.toNat (Option.some.inj (hv1.symm.trans hv2))
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hl1, Nat.mod_eq_of_lt hl2] at hbv; omega
  apply List.ext_getElem hlenEq; intro i hi1s hi2s
  obtain ⟨_, ha⟩ := bytes_get_cell hi1s (by omega) (by fperm hm1s : (bytes (q + 32#64) s1 ⋆ _) m)
  obtain ⟨_, hb⟩ := bytes_get_cell hi2s (by omega) (by fperm hm2s : (bytes (q + 32#64) s2 ⋆ _) m)
  have h8 := (loadVal_cell (t := i8) (by decide) ha).symm.trans
    (loadVal_cell (t := i8) (by decide) hb)
  exact UInt8.eq_of_toBitVec_eq (Option.some.inj h8)

private theorem lkUnbox_lkBox_small_a {n : Nat} (hn : n ≤ lkMaxSmallNat) :
    (lkUnbox (lkBox (BitVec.ofNat 64 n))).toNat = n := by
  unfold lkMaxSmallNat at hn
  unfold lkUnbox lkBox
  have h1 : ((BitVec.ofNat 64 n <<< 1) ||| 1#64) = BitVec.ofNat 64 (2 * n + 1) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    cases i with
    | zero =>
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat,
        show (0 : Nat) < 64 by omega, decide_true, Bool.true_and, Nat.testBit_zero]
      simp [show (2 * n + 1) % 2 = 1 by omega]
    | succ j =>
      have hj : (1#64 : BitVec 64).getLsbD (j + 1) = false :=
        (by decide : ∀ k : Fin 63, (1#64 : BitVec 64).getLsbD (k.val + 1) = false) ⟨j, by omega⟩
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat,
        hj, Bool.or_false, hi, show j < 64 by omega, show ¬ (j + 1 < 1) by omega,
        show j + 1 - 1 = j by omega, decide_true, decide_false, Bool.not_false, Bool.true_and]
      rw [Nat.testBit_succ, show (2 * n + 1) / 2 = n by omega]
  rw [h1, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.shiftRight_eq_div_pow, Nat.pow_one]; omega

private theorem liveNat_mem_det_a {rt1 rt2 : BitVec 64} {H1 H2 : LkHeapMap} {m : Mem 64}
    {q : BitVec 64} {n1 n2 : Nat}
    (hi1 : LkLiveHeapInv rt1 H1 m) (hi2 : LkLiveHeapInv rt2 H2 m)
    (hn1 : LiveNatIn H1 q n1) (hn2 : LiveNatIn H2 q n2) : n1 = n2 := by
  have hwf1 := lkLiveHeapInv_wf hi1
  have hwf2 := lkLiveHeapInv_wf hi2
  rcases hn1 with (⟨hsm1, hq1⟩ | ⟨_, o1, a1, s1, d1, ls1, c1, ho1, _, hp1, hd1Ne, hs1, _, _, hv1⟩) |
      ⟨_, _, _, _, hp1, _⟩
  · rcases hn2 with (⟨hsm2, hq2⟩ | ⟨_, o2, _, _, _, _, _, ho2, _⟩) | ⟨_, _, _, _, hp2, _⟩
    · have hu := congrArg (fun x => (lkUnbox x).toNat) (hq1.symm.trans hq2)
      rwa [lkUnbox_lkBox_small_a hsm1, lkUnbox_lkBox_small_a hsm2] at hu
    · have hns2 := (hwf2 q o2 ho2).2; rw [hq1, isTaggedScalar_lkBox] at hns2; cases hns2
    · cases hp2
  · rcases hn2 with (⟨_, hq2⟩ | ⟨_, o2, a2, s2, d2, ls2, c2, ho2, _, hp2, hd2Ne, hs2, _, _, hv2⟩) |
        ⟨_, _, _, _, hp2, _⟩
    · have hns1 := (hwf1 q o1 ho1).2; rw [hq2, isTaggedScalar_lkBox] at hns1; cases hns1
    · obtain ⟨_, hm1m⟩ := lkLiveHeapInv_obj_sep hi1 ho1
      obtain ⟨_, hm2m⟩ := lkLiveHeapInv_obj_sep hi2 ho2
      dsimp only [LkHeapObj.atPtr] at hm1m hm2m; rw [hp1] at hm1m; rw [hp2] at hm2m
      dsimp only [LkObjPayload.atPtr] at hm1m hm2m
      rw [ite_eq_right hd1Ne] at hm1m; rw [ite_eq_right hd2Ne] at hm2m
      have hsEq : s1 = s2 :=
        Option.some.inj ((loadVal_cell (t := i32) (by decide) (by fperm hm1m :
          (cell (t := i32) (q + 12#64) s1 ⋆ _) m)).symm.trans
          (loadVal_cell (t := i32) (by decide) (by fperm hm2m :
            (cell (t := i32) (q + 12#64) s2 ⋆ _) m)))
      have hdEq : d1 = d2 :=
        Option.some.inj ((loadVal_cell64 (by fperm hm1m : (cell64 (q + 16#64) d1 ⋆ _) m)).symm.trans
          (loadVal_cell64 (by fperm hm2m : (cell64 (q + 16#64) d2 ⋆ _) m)))
      have hlenEq : ls1.length = ls2.length :=
        hs1.symm.trans ((congrArg BitVec.toNat hsEq).trans hs2)
      have hlsEq : ls1 = ls2 := by
        subst hdEq
        apply List.ext_getElem hlenEq; intro i h1i h2i
        exact upCell64_det
          (array64_getElem_upCell64 (by fperm hm1m : (array64 d1 ls1 ⋆ _) m) i h1i)
          (array64_getElem_upCell64 (by fperm hm2m : (array64 d1 ls2 ⋆ _) m) i h2i)
      exact hv1.symm.trans (hlsEq ▸ hv2)
    · cases hp2
  · cases hp1

private theorem liveInt_mem_det_a {rt1 rt2 : BitVec 64} {H1 H2 : LkHeapMap} {m : Mem 64}
    {q : BitVec 64} {z1 z2 : Int}
    (hi1 : LkLiveHeapInv rt1 H1 m) (hi2 : LkLiveHeapInv rt2 H2 m)
    (hz1 : LkIntTwoZone H1 LkPersistMap.empty q z1)
    (hz2 : LkIntTwoZone H2 LkPersistMap.empty q z2) : z1 = z2 := by
  have hbv32 : ∀ {z : Int}, lkMinSmallInt ≤ z → z ≤ lkMaxSmallInt →
      (BitVec.ofInt 32 z).toInt = z := fun {z} hlo hhi => by
    rw [BitVec.toInt_ofInt]
    exact Int.bmod_eq_of_le (by unfold lkMinSmallInt at hlo; omega)
      (by unfold lkMaxSmallInt at hhi; omega)
  have hboxInj : ∀ a b : Int, lkMinSmallInt ≤ a → a ≤ lkMaxSmallInt →
      lkMinSmallInt ≤ b → b ≤ lkMaxSmallInt →
      lkBox ((BitVec.ofInt 32 a).setWidth 64) = lkBox ((BitVec.ofInt 32 b).setWidth 64) → a = b :=
    by
    intro a b ha1 ha2 hb1 hb2 hEq
    have hlt1 : ((BitVec.ofInt 32 a).setWidth 64).toNat ≤ lkMaxSmallNat := by
      rw [BitVec.toNat_setWidth]; unfold lkMaxSmallNat; have := (BitVec.ofInt 32 a).isLt; omega
    have hlt2 : ((BitVec.ofInt 32 b).setWidth 64).toNat ≤ lkMaxSmallNat := by
      rw [BitVec.toNat_setWidth]; unfold lkMaxSmallNat; have := (BitVec.ofInt 32 b).isLt; omega
    have h1 : (BitVec.ofInt 32 a).setWidth 64 =
        BitVec.ofNat 64 ((BitVec.ofInt 32 a).setWidth 64).toNat :=
      BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)])
    have h2 : (BitVec.ofInt 32 b).setWidth 64 =
        BitVec.ofNat 64 ((BitVec.ofInt 32 b).setWidth 64).toNat :=
      BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)])
    have hunbox := congrArg (fun x => (lkUnbox x).toNat) hEq
    rw [h1, h2, lkUnbox_lkBox_small_a hlt1, lkUnbox_lkBox_small_a hlt2] at hunbox
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (by have := (BitVec.ofInt 32 a).isLt; omega),
      Nat.mod_eq_of_lt (by have := (BitVec.ofInt 32 b).isLt; omega)] at hunbox
    have hti := congrArg BitVec.toInt (BitVec.eq_of_toNat_eq hunbox)
    rwa [hbv32 ha1 ha2, hbv32 hb1 hb2] at hti
  have hmpzToInt : ∀ (z : Int) {len : Nat}, 0 < len → len < 2 ^ 31 →
      (lkMpzIntSize z len).toInt = if z < 0 then -(len : Int) else (len : Int) := by
    intro z len hpos hlt; unfold lkMpzIntSize
    by_cases hneg : z < 0
    · simp only [hneg, ↓reduceIte]
      exact hbv32 (by unfold lkMinSmallInt; omega) (by unfold lkMaxSmallInt; omega)
    · simp only [hneg, ↓reduceIte]
      have hof : BitVec.ofNat 32 len = BitVec.ofInt 32 (len : Int) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofInt, Int.toNat_emod (by omega) (by decide)]; simp
      rw [hof]; exact hbv32 (by unfold lkMinSmallInt; omega) (by unfold lkMaxSmallInt; omega)
  rcases hz1 with ⟨ha1, ha2, hq1⟩ | ⟨_, _, hns1, h1⟩
  · rcases hz2 with ⟨hb1, hb2, hq2⟩ | ⟨_, _, hns2, _⟩
    · exact hboxInj z1 z2 ha1 ha2 hb1 hb2 (hq1.symm.trans hq2)
    · rw [hq1, isTaggedScalar_lkBox] at hns2; cases hns2
  · rcases hz2 with ⟨_, _, hq2⟩ | ⟨_, _, _, h2⟩
    · rw [hq2, isTaggedScalar_lkBox] at hns1; cases hns1
    · rcases h1 with ⟨o1, a1, s1, d1, ls1, c1, ho1, _, hp1, hd1Ne, hpos1, hlt1, hs1, _, habs1⟩ |
          ⟨_, _, _, _, _, _, hp1, _⟩
      · rcases h2 with ⟨o2, a2, s2, d2, ls2, c2, ho2, _, hp2, hd2Ne, hpos2, hlt2, hs2, _, habs2⟩ |
            ⟨_, _, _, _, _, _, hp2, _⟩
        · obtain ⟨R1, hm1⟩ := lkLiveHeapInv_obj_sep hi1 ho1
          obtain ⟨R2, hm2⟩ := lkLiveHeapInv_obj_sep hi2 ho2
          dsimp only [LkHeapObj.atPtr] at hm1 hm2
          rw [hp1] at hm1; rw [hp2] at hm2
          dsimp only [LkObjPayload.atPtr] at hm1 hm2
          rw [ite_eq_right hd1Ne] at hm1; rw [ite_eq_right hd2Ne] at hm2
          have hsEq : s1 = s2 :=
            Option.some.inj ((loadVal_cell (t := i32) (by decide) (by fperm hm1 :
              (cell (t := i32) (q + 12#64) s1 ⋆ _) m)).symm.trans
              (loadVal_cell (t := i32) (by decide) (by fperm hm2 :
                (cell (t := i32) (q + 12#64) s2 ⋆ _) m)))
          have hdEq : d1 = d2 :=
            Option.some.inj
              ((loadVal_cell64 (by fperm hm1 : (cell64 (q + 16#64) d1 ⋆ _) m)).symm.trans
              (loadVal_cell64 (by fperm hm2 : (cell64 (q + 16#64) d2 ⋆ _) m)))
          have hti := congrArg BitVec.toInt (hs1.symm.trans (hsEq.trans hs2))
          rw [hmpzToInt z1 hpos1 hlt1, hmpzToInt z2 hpos2 hlt2] at hti
          have hsignLen : (z1 < 0 ↔ z2 < 0) ∧ ls1.length = ls2.length := by
            by_cases hn1 : z1 < 0 <;> by_cases hn2 : z2 < 0 <;> simp [hn1, hn2] at hti <;> omega
          have hlsEq : ls1 = ls2 := by
            subst hdEq
            apply List.ext_getElem hsignLen.2; intro i h1i h2i
            have hc1 := array64_getElem_upCell64 (by fperm hm1 : (array64 d1 ls1 ⋆ _) m) i h1i
            have hc2 := array64_getElem_upCell64 (by fperm hm2 : (array64 d1 ls2 ⋆ _) m) i h2i
            exact upCell64_det hc1 hc2
          have habsEq : z1.natAbs = z2.natAbs := habs1.symm.trans (hlsEq ▸ habs2)
          by_cases hn1 : z1 < 0
          · have hn2 : z2 < 0 := hsignLen.1.mp hn1; omega
          · have hn2 : ¬ z2 < 0 := fun h => hn1 (hsignLen.1.mpr h); omega
        · cases hp2
      · cases hp1

private theorem liveName_mem_det_a {rt1 rt2 : BitVec 64} {H1 H2 : LkHeapMap} {m : Mem 64}
    (hi1 : LkLiveHeapInv rt1 H1 m) (hi2 : LkLiveHeapInv rt2 H2 m) :
    ∀ {nm1 nm2 : LkName} {q : BitVec 64}, LiveNameIn H1 q nm1 → LiveNameIn H2 q nm2 → nm1 = nm2
  | .anonymous, nm2, q, h1, h2 => by
    have hq : q = 1#64 := h1; subst hq
    cases nm2 with
    | anonymous => rfl
    | str _ _ => rcases h2 with ⟨_, _, hc, _⟩; exact absurd hc.2.1 (by decide)
    | num _ _ => rcases h2 with ⟨_, _, hc, _⟩; exact absurd hc.2.1 (by decide)
  | .str p1 s1, nm2, q, h1, h2 => by
    rcases h1 with ⟨pp1, sp1, hc1, hp1, hs1⟩
    cases nm2 with
    | anonymous => rw [h2] at hc1; exact absurd hc1.2.1 (by decide)
    | num _ _ =>
      rcases h2 with ⟨_, _, hc2, _⟩
      have ⟨ht, _⟩ := liveCtor_mem_agree_a hi1 hi2 hc1 hc2; omega
    | str p2 s2 =>
      rcases h2 with ⟨pp2, sp2, hc2, hp2, hs2⟩
      obtain ⟨_, ho, _⟩ := liveCtor_mem_agree_a hi1 hi2 hc1 hc2
      simp only [List.cons.injEq, and_true] at ho
      rw [liveName_mem_det_a hi1 hi2 hp1 (ho.1 ▸ hp2),
          liveStr_mem_det_a hi1 hi2 hs1 (ho.2 ▸ hs2)]
  | .num p1 n1, nm2, q, h1, h2 => by
    rcases h1 with ⟨pp1, np1, hc1, hp1, hn1⟩
    cases nm2 with
    | anonymous => rw [h2] at hc1; exact absurd hc1.2.1 (by decide)
    | str _ _ =>
      rcases h2 with ⟨_, _, hc2, _⟩
      have ⟨ht, _⟩ := liveCtor_mem_agree_a hi1 hi2 hc1 hc2; omega
    | num p2 n2 =>
      rcases h2 with ⟨pp2, np2, hc2, hp2, hn2⟩
      obtain ⟨_, ho, _⟩ := liveCtor_mem_agree_a hi1 hi2 hc1 hc2
      simp only [List.cons.injEq, and_true] at ho
      rw [liveName_mem_det_a hi1 hi2 hp1 (ho.1 ▸ hp2),
          liveNat_mem_det_a hi1 hi2 hn1 (ho.2 ▸ hn2)]

private theorem liveLevel_mem_det_a {rt1 rt2 : BitVec 64} {H1 H2 : LkHeapMap} {m : Mem 64}
    (hi1 : LkLiveHeapInv rt1 H1 m) (hi2 : LkLiveHeapInv rt2 H2 m) :
    ∀ {l1 l2 : LkLevel} {q : BitVec 64}, LiveLevelIn H1 q l1 → LiveLevelIn H2 q l2 → l1 = l2
  | .zero, l2, q, h1, h2 => by
    have hq : q = 1#64 := h1; subst hq
    cases l2 with
    | zero => rfl
    | succ _ | param _ | mvar _ => rcases h2 with ⟨_, hc, _⟩; exact absurd hc.2.1 (by decide)
    | max _ _ | imax _ _ => rcases h2 with ⟨_, _, hc, _⟩; exact absurd hc.2.1 (by decide)
  | .succ u1, l2, q, h1, h2 => by
    rcases h1 with ⟨up1, hc1, hu1⟩
    cases l2 with
    | zero => rw [h2] at hc1; exact absurd hc1.2.1 (by decide)
    | succ u2 =>
      rcases h2 with ⟨up2, hc2, hu2⟩
      obtain ⟨_, ho, _⟩ := liveCtor_mem_agree_a hi1 hi2 hc1 hc2
      simp only [List.cons.injEq, and_true] at ho
      rw [liveLevel_mem_det_a hi1 hi2 hu1 (ho ▸ hu2)]
    | max _ _ | imax _ _ =>
      rcases h2 with ⟨_, _, hc2, _⟩; have ⟨ht, _⟩ := liveCtor_mem_agree_a hi1 hi2 hc1 hc2; omega
    | param _ | mvar _ =>
      rcases h2 with ⟨_, hc2, _⟩; have ⟨ht, _⟩ := liveCtor_mem_agree_a hi1 hi2 hc1 hc2; omega
  | .max a1 b1, l2, q, h1, h2 => by
    rcases h1 with ⟨ap1, bp1, hc1, ha1, hb1⟩
    cases l2 with
    | zero => rw [h2] at hc1; exact absurd hc1.2.1 (by decide)
    | max a2 b2 =>
      rcases h2 with ⟨ap2, bp2, hc2, ha2, hb2⟩
      obtain ⟨_, ho, _⟩ := liveCtor_mem_agree_a hi1 hi2 hc1 hc2
      simp only [List.cons.injEq, and_true] at ho
      rw [liveLevel_mem_det_a hi1 hi2 ha1 (ho.1 ▸ ha2),
          liveLevel_mem_det_a hi1 hi2 hb1 (ho.2 ▸ hb2)]
    | imax _ _ =>
      rcases h2 with ⟨_, _, hc2, _⟩; have ⟨ht, _⟩ := liveCtor_mem_agree_a hi1 hi2 hc1 hc2; omega
    | succ _ | param _ | mvar _ =>
      rcases h2 with ⟨_, hc2, _⟩; have ⟨ht, _⟩ := liveCtor_mem_agree_a hi1 hi2 hc1 hc2; omega
  | .imax a1 b1, l2, q, h1, h2 => by
    rcases h1 with ⟨ap1, bp1, hc1, ha1, hb1⟩
    cases l2 with
    | zero => rw [h2] at hc1; exact absurd hc1.2.1 (by decide)
    | imax a2 b2 =>
      rcases h2 with ⟨ap2, bp2, hc2, ha2, hb2⟩
      obtain ⟨_, ho, _⟩ := liveCtor_mem_agree_a hi1 hi2 hc1 hc2
      simp only [List.cons.injEq, and_true] at ho
      rw [liveLevel_mem_det_a hi1 hi2 ha1 (ho.1 ▸ ha2),
          liveLevel_mem_det_a hi1 hi2 hb1 (ho.2 ▸ hb2)]
    | max _ _ =>
      rcases h2 with ⟨_, _, hc2, _⟩; have ⟨ht, _⟩ := liveCtor_mem_agree_a hi1 hi2 hc1 hc2; omega
    | succ _ | param _ | mvar _ =>
      rcases h2 with ⟨_, hc2, _⟩; have ⟨ht, _⟩ := liveCtor_mem_agree_a hi1 hi2 hc1 hc2; omega
  | .param n1, l2, q, h1, h2 => by
    rcases h1 with ⟨np1, hc1, hn1⟩
    cases l2 with
    | zero => rw [h2] at hc1; exact absurd hc1.2.1 (by decide)
    | param n2 =>
      rcases h2 with ⟨np2, hc2, hn2⟩
      obtain ⟨_, ho, _⟩ := liveCtor_mem_agree_a hi1 hi2 hc1 hc2
      simp only [List.cons.injEq, and_true] at ho
      rw [liveName_mem_det_a hi1 hi2 hn1 (ho ▸ hn2)]
    | max _ _ | imax _ _ =>
      rcases h2 with ⟨_, _, hc2, _⟩; have ⟨ht, _⟩ := liveCtor_mem_agree_a hi1 hi2 hc1 hc2; omega
    | succ _ | mvar _ =>
      rcases h2 with ⟨_, hc2, _⟩; have ⟨ht, _⟩ := liveCtor_mem_agree_a hi1 hi2 hc1 hc2; omega
  | .mvar n1, l2, q, h1, h2 => by
    rcases h1 with ⟨np1, hc1, hn1⟩
    cases l2 with
    | zero => rw [h2] at hc1; exact absurd hc1.2.1 (by decide)
    | mvar n2 =>
      rcases h2 with ⟨np2, hc2, hn2⟩
      obtain ⟨_, ho, _⟩ := liveCtor_mem_agree_a hi1 hi2 hc1 hc2
      simp only [List.cons.injEq, and_true] at ho
      rw [liveName_mem_det_a hi1 hi2 hn1 (ho ▸ hn2)]
    | max _ _ | imax _ _ =>
      rcases h2 with ⟨_, _, hc2, _⟩; have ⟨ht, _⟩ := liveCtor_mem_agree_a hi1 hi2 hc1 hc2; omega
    | succ _ | param _ =>
      rcases h2 with ⟨_, hc2, _⟩; have ⟨ht, _⟩ := liveCtor_mem_agree_a hi1 hi2 hc1 hc2; omega

private theorem liveList_mem_det_a {α : Type} {rt1 rt2 : BitVec 64} {H1 H2 : LkHeapMap} {m : Mem 64}
    {R1 R2 : α → BitVec 64 → Prop}
    (hi1 : LkLiveHeapInv rt1 H1 m) (hi2 : LkLiveHeapInv rt2 H2 m)
    (hElem : ∀ a b q, R1 a q → R2 b q → a = b) :
    ∀ {xs ys : List α} {q : BitVec 64},
      LkListRealizes H1 LkPersistMap.empty R1 xs q →
      LkListRealizes H2 LkPersistMap.empty R2 ys q → xs = ys
  | [], ys, q, h1, h2 => by
    have hq : q = 1#64 := h1; subst hq
    cases ys with
    | nil => rfl
    | cons _ _ => rcases h2 with ⟨_, _, hc, _⟩; exact absurd hc.2.1 (by decide)
  | a :: as, ys, q, h1, h2 => by
    rcases h1 with ⟨hp1, tp1, hc1, ha1, ht1⟩
    cases ys with
    | nil => rw [h2] at hc1; exact absurd hc1.2.1 (by decide)
    | cons b bs =>
      rcases h2 with ⟨hp2, tp2, hc2, ha2, ht2⟩
      obtain ⟨_, ho, _⟩ := liveCtor_mem_agree_a hi1 hi2 hc1 hc2
      simp only [List.cons.injEq, and_true] at ho
      rw [hElem a b hp1 ha1 (ho.1 ▸ ha2), liveList_mem_det_a hi1 hi2 hElem ht1 (ho.2 ▸ ht2)]

private theorem liveSourceInfo_mem_det_a {rt1 rt2 : BitVec 64} {H1 H2 : LkHeapMap} {m : Mem 64}
    (hi1 : LkLiveHeapInv rt1 H1 m) (hi2 : LkLiveHeapInv rt2 H2 m)
    {a b : LkSourceInfo} {q : BitVec 64}
    (ha : a.Realizes H1 LkPersistMap.empty q)
    (hb : b.Realizes H2 LkPersistMap.empty q) : a = b := by
  have hSub : ∀ {r1 r2 : LkSubstringRaw} {p : BitVec 64},
      r1.Realizes H1 LkPersistMap.empty p → r2.Realizes H2 LkPersistMap.empty p → r1 = r2 := by
    rintro ⟨a1, b1, c1⟩ ⟨a2, b2, c2⟩ p ⟨pa1, pb1, pc1, hc1, h1a, h1b, h1c⟩
      ⟨pa2, pb2, pc2, hc2, h2a, h2b, h2c⟩
    obtain ⟨_, ho, _⟩ := liveCtor_mem_agree_a hi1 hi2 hc1 hc2
    simp only [List.cons.injEq, and_true] at ho
    rw [liveStr_mem_det_a hi1 hi2 h1a (ho.1 ▸ h2a),
        liveNat_mem_det_a hi1 hi2 h1b (ho.2.1 ▸ h2b),
        liveNat_mem_det_a hi1 hi2 h1c (ho.2.2 ▸ h2c)]
  cases a with
  | original l1 p1 t1 e1 =>
    rcases ha with ⟨lp1, pp1, tp1, ep1, hc1, hl1, hp1, ht1, he1⟩
    cases b with
    | original l2 p2 t2 e2 =>
      rcases hb with ⟨lp2, pp2, tp2, ep2, hc2, hl2, hp2, ht2, he2⟩
      obtain ⟨_, ho, _⟩ := liveCtor_mem_agree_a hi1 hi2 hc1 hc2
      simp only [List.cons.injEq, and_true] at ho
      rw [hSub hl1 (ho.1 ▸ hl2),
          liveNat_mem_det_a hi1 hi2 hp1 (ho.2.1 ▸ hp2),
          hSub ht1 (ho.2.2.1 ▸ ht2),
          liveNat_mem_det_a hi1 hi2 he1 (ho.2.2.2 ▸ he2)]
    | synthetic _ _ _ =>
      rcases hb with ⟨_, _, hc2, _⟩; have ⟨ht, _⟩ := liveCtor_mem_agree_a hi1 hi2 hc1 hc2; omega
    | none => rw [hb] at hc1; exact absurd hc1.2.1 (by decide)
  | synthetic p1 e1 c1 =>
    rcases ha with ⟨pp1, ep1, hc1, hp1, he1⟩
    cases b with
    | original _ _ _ _ =>
      rcases hb with ⟨_, _, _, _, hc2, _⟩
      have ⟨ht, _⟩ := liveCtor_mem_agree_a hi1 hi2 hc1 hc2; omega
    | synthetic p2 e2 c2 =>
      rcases hb with ⟨pp2, ep2, hc2, hp2, he2⟩
      obtain ⟨_, ho, hs⟩ := liveCtor_mem_agree_a hi1 hi2 hc1 hc2
      simp only [List.cons.injEq, and_true] at ho
      have hsc : (if c1 then (1 : UInt8) else 0) = (if c2 then 1 else 0) :=
        hs 0 (by simp) (by simp)
      have hcEq : c1 = c2 := by cases c1 <;> cases c2 <;> simp_all
      rw [liveNat_mem_det_a hi1 hi2 hp1 (ho.1 ▸ hp2),
          liveNat_mem_det_a hi1 hi2 he1 (ho.2 ▸ he2), hcEq]
    | none => rw [hb] at hc1; exact absurd hc1.2.1 (by decide)
  | none =>
    cases b with
    | none => rfl
    | original _ _ _ _ =>
      rcases hb with ⟨_, _, _, _, hc2, _⟩; rw [ha] at hc2; exact absurd hc2.2.1 (by decide)
    | synthetic _ _ _ =>
      rcases hb with ⟨_, _, hc2, _⟩; rw [ha] at hc2; exact absurd hc2.2.1 (by decide)

private theorem liveSyntax_mem_det_a {rt1 rt2 : BitVec 64} {H1 H2 : LkHeapMap} {m : Mem 64}
    (hi1 : LkLiveHeapInv rt1 H1 m) (hi2 : LkLiveHeapInv rt2 H2 m) :
    ∀ (n : Nat) {s1 s2 : LkSyntax} {q : BitVec 64}, sizeOf s1 ≤ n →
      s1.Realizes H1 LkPersistMap.empty q → s2.Realizes H2 LkPersistMap.empty q → s1 = s2
  | 0, s1, _, _, hsz, _, _ => by cases s1 <;> simp at hsz
  | k + 1, s1, s2, q, hsz, h1, h2 => by
    have hPr : ∀ {a b : LkSyntaxPreresolved} {p : BitVec 64},
        a.Realizes H1 LkPersistMap.empty p → b.Realizes H2 LkPersistMap.empty p → a = b := by
      intro a b p ha hb
      cases a <;> cases b
      · rcases ha with ⟨p1, hc1, h1a⟩; rcases hb with ⟨p2, hc2, h2a⟩
        obtain ⟨_, ho, _⟩ := liveCtor_mem_agree_a hi1 hi2 hc1 hc2
        simp only [List.cons.injEq, and_true] at ho
        rw [liveName_mem_det_a hi1 hi2 h1a (ho ▸ h2a)]
      · rcases ha with ⟨_, hc1, _⟩; rcases hb with ⟨_, _, hc2, _⟩
        have ⟨ht, _⟩ := liveCtor_mem_agree_a hi1 hi2 hc1 hc2; omega
      · rcases ha with ⟨_, _, hc1, _⟩; rcases hb with ⟨_, hc2, _⟩
        have ⟨ht, _⟩ := liveCtor_mem_agree_a hi1 hi2 hc1 hc2; omega
      · rcases ha with ⟨n1, f1, hc1, hn1, hf1⟩; rcases hb with ⟨n2, f2, hc2, hn2, hf2⟩
        obtain ⟨_, ho, _⟩ := liveCtor_mem_agree_a hi1 hi2 hc1 hc2
        simp only [List.cons.injEq, and_true] at ho
        rw [liveName_mem_det_a hi1 hi2 hn1 (ho.1 ▸ hn2),
            liveList_mem_det_a
              (R1 := fun bs q => LkStringRealizes H1 LkPersistMap.empty q bs)
              (R2 := fun bs q => LkStringRealizes H2 LkPersistMap.empty q bs)
              hi1 hi2 (fun _ _ _ h1s h2s => liveStr_mem_det_a hi1 hi2 h1s h2s)
              hf1 (ho.2 ▸ hf2)]
    have hSub : ∀ {r1 r2 : LkSubstringRaw} {p : BitVec 64},
        r1.Realizes H1 LkPersistMap.empty p → r2.Realizes H2 LkPersistMap.empty p → r1 = r2 := by
      rintro ⟨a1, b1, c1⟩ ⟨a2, b2, c2⟩ p ⟨pa1, pb1, pc1, hc1, h1a, h1b, h1c⟩
        ⟨pa2, pb2, pc2, hc2, h2a, h2b, h2c⟩
      obtain ⟨_, ho, _⟩ := liveCtor_mem_agree_a hi1 hi2 hc1 hc2
      simp only [List.cons.injEq, and_true] at ho
      rw [liveStr_mem_det_a hi1 hi2 h1a (ho.1 ▸ h2a),
          liveNat_mem_det_a hi1 hi2 h1b (ho.2.1 ▸ h2b),
          liveNat_mem_det_a hi1 hi2 h1c (ho.2.2 ▸ h2c)]
    cases s1 with
    | missing =>
      have hq : q = 1#64 := h1; subst hq
      cases s2 with
      | missing => rfl
      | node _ _ _ => rcases h2 with ⟨_, _, _, _, hc, _⟩; exact absurd hc.2.1 (by decide)
      | atom _ _ => rcases h2 with ⟨_, _, hc, _⟩; exact absurd hc.2.1 (by decide)
      | ident _ _ _ _ => rcases h2 with ⟨_, _, _, _, hc, _⟩; exact absurd hc.2.1 (by decide)
    | node info1 k1 args1 =>
      rcases h1 with ⟨ip1, kp1, ap1, el1, hc1, hinf1, hk1, ha1, hrl1⟩
      cases s2 with
      | missing => rw [h2] at hc1; exact absurd hc1.2.1 (by decide)
      | atom _ _ =>
        rcases h2 with ⟨_, _, hc2, _⟩; have ⟨ht, _⟩ := liveCtor_mem_agree_a hi1 hi2 hc1 hc2; omega
      | ident _ _ _ _ =>
        rcases h2 with ⟨_, _, _, _, hc2, _⟩
        have ⟨ht, _⟩ := liveCtor_mem_agree_a hi1 hi2 hc1 hc2; omega
      | node info2 k2 args2 =>
        rcases h2 with ⟨ip2, kp2, ap2, el2, hc2, hinf2, hk2, ha2, hrl2⟩
        obtain ⟨_, ho, _⟩ := liveCtor_mem_agree_a hi1 hi2 hc1 hc2
        simp only [List.cons.injEq, and_true] at ho
        have hinfEq := liveSourceInfo_mem_det_a hi1 hi2 hinf1 (ho.1 ▸ hinf2)
        have hkEq := liveName_mem_det_a hi1 hi2 hk1 (ho.2.1 ▸ hk2)
        have hapEq : ap1 = ap2 := ho.2.2
        subst hapEq
        have helEq : el1 = el2 := by
          rcases ha1 with ⟨_, _, ⟨o1, c1, ho1, _, hp1⟩ | ⟨_, _, _, hp1, _⟩⟩
          · rcases ha2 with ⟨_, _, ⟨o2, c2, ho2, _, hp2⟩ | ⟨_, _, _, hp2, _⟩⟩
            · obtain ⟨_, hma1⟩ := lkLiveHeapInv_obj_sep hi1 ho1
              obtain ⟨_, hma2⟩ := lkLiveHeapInv_obj_sep hi2 ho2
              dsimp only [LkHeapObj.atPtr] at hma1 hma2; rw [hp1] at hma1; rw [hp2] at hma2
              dsimp only [LkObjPayload.atPtr] at hma1 hma2
              have hlen1 : el1.length < 2 ^ 64 := by
                rcases hi1 with ⟨_, hsep⟩
                obtain ⟨_, _, _, _, ⟨_, _, _, _, _, _, hwf, _⟩, _⟩ := sep_iff.mp hsep
                have hw := (hwf ap1 o1 ho1).2.2.2.2.2.1; rw [hp1] at hw
                dsimp only [LkObjPayload.Wf] at hw; omega
              have hlen2 : el2.length < 2 ^ 64 := by
                rcases hi2 with ⟨_, hsep⟩
                obtain ⟨_, _, _, _, ⟨_, _, _, _, _, _, hwf, _⟩, _⟩ := sep_iff.mp hsep
                have hw := (hwf ap1 o2 ho2).2.2.2.2.2.1; rw [hp2] at hw
                dsimp only [LkObjPayload.Wf] at hw; omega
              have hlen : el1.length = el2.length := by
                have v1 := loadVal_cell64 (by fperm hma1 :
                  (cell64 (ap1 + 8#64) (BitVec.ofNat 64 el1.length) ⋆ _) m)
                have v2 := loadVal_cell64 (by fperm hma2 :
                  (cell64 (ap1 + 8#64) (BitVec.ofNat 64 el2.length) ⋆ _) m)
                have hv := congrArg BitVec.toNat (Option.some.inj (v1.symm.trans v2))
                rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt hlen1, Nat.mod_eq_of_lt hlen2] at hv; exact hv
              apply List.ext_getElem hlen; intro i h1i h2i
              exact upCell64_det
                (array64_getElem_upCell64 (by fperm hma1 : (array64 (ap1 + 24#64) el1 ⋆ _) m) i h1i)
                (array64_getElem_upCell64 (by fperm hma2 : (array64 (ap1 + 24#64) el2 ⋆ _) m) i h2i)
            · cases hp2
          · cases hp1
        subst helEq
        have hgo : ∀ {as1 as2 : List LkSyntax} {ps : List (BitVec 64)},
            (∀ x ∈ as1, sizeOf x ≤ k) →
            LkSyntax.RealizesList H1 LkPersistMap.empty as1 ps →
            LkSyntax.RealizesList H2 LkPersistMap.empty as2 ps → as1 = as2 := by
          intro as1; induction as1 with
          | nil =>
            intro as2 ps _ r1 r2
            cases ps with
            | nil => cases as2 with | nil => rfl | cons _ _ => exact False.elim r2
            | cons _ _ => exact False.elim r1
          | cons x1 xs1 iha =>
            intro as2 ps hszA r1 r2
            cases ps with
            | nil => cases r1
            | cons p1 ps1 =>
              cases as2 with
              | nil => cases r2
              | cons x2 xs2 =>
                rw [liveSyntax_mem_det_a hi1 hi2 k (hszA x1 List.mem_cons_self) r1.1 r2.1,
                    iha (fun x hx => hszA x (List.mem_cons_of_mem _ hx)) r1.2 r2.2]
        have hszArgs : ∀ x ∈ args1, sizeOf x ≤ k := fun x hx => by
          have hlt := List.sizeOf_lt_of_mem hx; simp at hsz; omega
        rw [hinfEq, hkEq, hgo hszArgs hrl1 hrl2]
    | atom info1 v1 =>
      rcases h1 with ⟨ip1, vp1, hc1, hinf1, hv1⟩
      cases s2 with
      | missing => rw [h2] at hc1; exact absurd hc1.2.1 (by decide)
      | node _ _ _ =>
        rcases h2 with ⟨_, _, _, _, hc2, _⟩
        have ⟨ht, _⟩ := liveCtor_mem_agree_a hi1 hi2 hc1 hc2; omega
      | ident _ _ _ _ =>
        rcases h2 with ⟨_, _, _, _, hc2, _⟩
        have ⟨ht, _⟩ := liveCtor_mem_agree_a hi1 hi2 hc1 hc2; omega
      | atom info2 v2 =>
        rcases h2 with ⟨ip2, vp2, hc2, hinf2, hv2⟩
        obtain ⟨_, ho, _⟩ := liveCtor_mem_agree_a hi1 hi2 hc1 hc2
        simp only [List.cons.injEq, and_true] at ho
        rw [liveSourceInfo_mem_det_a hi1 hi2 hinf1 (ho.1 ▸ hinf2),
            liveStr_mem_det_a hi1 hi2 hv1 (ho.2 ▸ hv2)]
    | ident info1 r1 v1 pr1 =>
      rcases h1 with ⟨ip1, rp1, vp1, pp1, hc1, hinf1, hr1, hv1, hp1⟩
      cases s2 with
      | missing => rw [h2] at hc1; exact absurd hc1.2.1 (by decide)
      | node _ _ _ =>
        rcases h2 with ⟨_, _, _, _, hc2, _⟩
        have ⟨ht, _⟩ := liveCtor_mem_agree_a hi1 hi2 hc1 hc2; omega
      | atom _ _ =>
        rcases h2 with ⟨_, _, hc2, _⟩
        have ⟨ht, _⟩ := liveCtor_mem_agree_a hi1 hi2 hc1 hc2; omega
      | ident info2 r2 v2 pr2 =>
        rcases h2 with ⟨ip2, rp2, vp2, pp2, hc2, hinf2, hr2, hv2, hp2⟩
        obtain ⟨_, ho, _⟩ := liveCtor_mem_agree_a hi1 hi2 hc1 hc2
        simp only [List.cons.injEq, and_true] at ho
        rw [liveSourceInfo_mem_det_a hi1 hi2 hinf1 (ho.1 ▸ hinf2),
            hSub hr1 (ho.2.1 ▸ hr2),
            liveName_mem_det_a hi1 hi2 hv1 (ho.2.2.1 ▸ hv2),
            liveList_mem_det_a
              (R1 := LkSyntaxPreresolved.Realizes H1 LkPersistMap.empty)
              (R2 := LkSyntaxPreresolved.Realizes H2 LkPersistMap.empty)
              hi1 hi2 (fun _ _ _ h1p h2p => hPr h1p h2p) hp1 (ho.2.2.2 ▸ hp2)]

private theorem liveDataValue_mem_det_a {rt1 rt2 : BitVec 64} {H1 H2 : LkHeapMap} {m : Mem 64}
    (hi1 : LkLiveHeapInv rt1 H1 m) (hi2 : LkLiveHeapInv rt2 H2 m)
    {a b : LkDataValue} {q : BitVec 64}
    (ha : a.Realizes H1 LkPersistMap.empty q)
    (hb : b.Realizes H2 LkPersistMap.empty q) : a = b := by
  let dvTag : LkDataValue → Nat
    | .ofString _ => 0 | .ofBool _ => 1 | .ofName _ => 2
    | .ofNat _ => 3 | .ofInt _ => 4 | .ofSyntax _ => 5
  have htag : ∀ (x : LkDataValue) (H : LkHeapMap), x.Realizes H LkPersistMap.empty q →
      ∃ os sc, LkTwoZoneCtor H LkPersistMap.empty q (dvTag x) os sc := by
    intro x H hx; cases x with
    | ofBool _ => exact ⟨[], _, hx⟩
    | ofString _ | ofName _ | ofNat _ | ofInt _ | ofSyntax _ =>
      rcases hx with ⟨_, hc, _⟩; exact ⟨_, _, hc⟩
  have hNe : ∀ {x y : LkDataValue},
      x.Realizes H1 LkPersistMap.empty q → y.Realizes H2 LkPersistMap.empty q →
      dvTag x ≠ dvTag y → x = y := fun hx hy hne => by
    obtain ⟨_, _, hc1⟩ := htag _ _ hx; obtain ⟨_, _, hc2⟩ := htag _ _ hy
    have ⟨ht, _⟩ := liveCtor_mem_agree_a hi1 hi2 hc1 hc2; exact False.elim (hne ht)
  cases a with
  | ofString _ =>
    cases b with
    | ofString _ =>
      rcases ha with ⟨p1, hc1, h1⟩; rcases hb with ⟨p2, hc2, h2⟩
      obtain ⟨_, ho, _⟩ := liveCtor_mem_agree_a hi1 hi2 hc1 hc2
      simp only [List.cons.injEq, and_true] at ho
      rw [liveStr_mem_det_a hi1 hi2 h1 (ho ▸ h2)]
    | _ => exact hNe ha hb (by simp [dvTag])
  | ofBool b1 =>
    cases b with
    | ofBool b2 =>
      have ⟨_, _, hs⟩ := liveCtor_mem_agree_a hi1 hi2 ha hb
      have hsc : (if b1 then (1 : UInt8) else 0) = (if b2 then 1 else 0) := hs 0 (by simp) (by simp)
      cases b1 <;> cases b2 <;> simp_all
    | _ => exact hNe ha hb (by simp [dvTag])
  | ofName _ =>
    cases b with
    | ofName _ =>
      rcases ha with ⟨p1, hc1, h1⟩; rcases hb with ⟨p2, hc2, h2⟩
      obtain ⟨_, ho, _⟩ := liveCtor_mem_agree_a hi1 hi2 hc1 hc2
      simp only [List.cons.injEq, and_true] at ho
      rw [liveName_mem_det_a hi1 hi2 h1 (ho ▸ h2)]
    | _ => exact hNe ha hb (by simp [dvTag])
  | ofNat _ =>
    cases b with
    | ofNat _ =>
      rcases ha with ⟨p1, hc1, h1⟩; rcases hb with ⟨p2, hc2, h2⟩
      obtain ⟨_, ho, _⟩ := liveCtor_mem_agree_a hi1 hi2 hc1 hc2
      simp only [List.cons.injEq, and_true] at ho
      rw [liveNat_mem_det_a hi1 hi2 h1 (ho ▸ h2)]
    | _ => exact hNe ha hb (by simp [dvTag])
  | ofInt _ =>
    cases b with
    | ofInt _ =>
      rcases ha with ⟨p1, hc1, h1⟩; rcases hb with ⟨p2, hc2, h2⟩
      obtain ⟨_, ho, _⟩ := liveCtor_mem_agree_a hi1 hi2 hc1 hc2
      simp only [List.cons.injEq, and_true] at ho
      rw [liveInt_mem_det_a hi1 hi2 h1 (ho ▸ h2)]
    | _ => exact hNe ha hb (by simp [dvTag])
  | ofSyntax _ =>
    cases b with
    | ofSyntax _ =>
      rcases ha with ⟨p1, hc1, h1⟩; rcases hb with ⟨p2, hc2, h2⟩
      obtain ⟨_, ho, _⟩ := liveCtor_mem_agree_a hi1 hi2 hc1 hc2
      simp only [List.cons.injEq, and_true] at ho
      rw [liveSyntax_mem_det_a hi1 hi2 _ (Nat.le_refl _) h1 (ho ▸ h2)]
    | _ => exact hNe ha hb (by simp [dvTag])

private theorem liveExpr_mem_det_a {rt1 rt2 : BitVec 64} {H1 H2 : LkHeapMap} {m : Mem 64}
    (hi1 : LkLiveHeapInv rt1 H1 m) (hi2 : LkLiveHeapInv rt2 H2 m) :
    ∀ {e1 e2 : LkExpr} {q : BitVec 64}, LiveExprIn H1 q e1 → LiveExprIn H2 q e2 → e1 = e2 := by
  have hCtorOf : ∀ {H : LkHeapMap} {q : BitVec 64} {e : LkExpr}, LiveExprIn H q e →
      ∃ os sc, LkTwoZoneCtor H LkPersistMap.empty q (lkExprTag e) os sc := by
    intro H q e he; cases e <;>
      first
      | (rcases he with ⟨_, hc, _⟩; exact ⟨_, _, hc⟩)
      | (rcases he with ⟨_, _, hc, _⟩; exact ⟨_, _, hc⟩)
      | (rcases he with ⟨_, _, _, hc, _⟩; exact ⟨_, _, hc⟩)
      | (rcases he with ⟨_, _, _, _, hc, _⟩; exact ⟨_, _, hc⟩)
  have hbiInj : ∀ a b : LkBinderInfo, a.toU8.toNat.toUInt8 = b.toU8.toNat.toUInt8 → a = b := by
    intro a b h; cases a <;> cases b <;> first | rfl | exact absurd h (by decide)
  have hMData : ∀ {md1 md2 : LkMData} {q : BitVec 64},
      LkListRealizes H1 LkPersistMap.empty (LkMDataEntryRealizes H1 LkPersistMap.empty) md1 q →
      LkListRealizes H2 LkPersistMap.empty (LkMDataEntryRealizes H2 LkPersistMap.empty) md2 q →
      md1 = md2 :=
    liveList_mem_det_a hi1 hi2 fun a b p ha hb => by
      rcases a with ⟨k1, v1⟩; rcases b with ⟨k2, v2⟩
      rcases ha with ⟨kp1, vp1, hc1, hk1, hv1⟩; rcases hb with ⟨kp2, vp2, hc2, hk2, hv2⟩
      obtain ⟨_, ho, _⟩ := liveCtor_mem_agree_a hi1 hi2 hc1 hc2
      simp only [List.cons.injEq, and_true] at ho
      rw [liveName_mem_det_a hi1 hi2 hk1 (ho.1 ▸ hk2),
          liveDataValue_mem_det_a hi1 hi2 hv1 (ho.2 ▸ hv2)]
  intro e1; induction e1 with
  | bvar i1 =>
    intro e2 q h1 h2; rcases h1 with ⟨p1, hc1, hn1, _⟩
    cases e2 with
    | bvar i2 =>
      rcases h2 with ⟨p2, hc2, hn2, _⟩
      obtain ⟨_, ho, _⟩ := liveCtor_mem_agree_a hi1 hi2 hc1 hc2
      simp only [List.cons.injEq, and_true] at ho
      rw [liveNat_mem_det_a hi1 hi2 hn1 (ho ▸ hn2)]
    | _ =>
      obtain ⟨_, _, hc2⟩ := hCtorOf h2
      have ⟨ht, _⟩ := liveCtor_mem_agree_a hi1 hi2 hc1 hc2; simp [lkExprTag] at ht
  | fvar id1 =>
    intro e2 q h1 h2; rcases h1 with ⟨p1, hc1, hn1⟩
    cases e2 with
    | fvar id2 =>
      rcases h2 with ⟨p2, hc2, hn2⟩
      obtain ⟨_, ho, _⟩ := liveCtor_mem_agree_a hi1 hi2 hc1 hc2
      simp only [List.cons.injEq, and_true] at ho
      rw [liveName_mem_det_a hi1 hi2 hn1 (ho ▸ hn2)]
    | _ =>
      obtain ⟨_, _, hc2⟩ := hCtorOf h2
      have ⟨ht, _⟩ := liveCtor_mem_agree_a hi1 hi2 hc1 hc2; simp [lkExprTag] at ht
  | mvar id1 =>
    intro e2 q h1 h2; rcases h1 with ⟨p1, hc1, hn1⟩
    cases e2 with
    | mvar id2 =>
      rcases h2 with ⟨p2, hc2, hn2⟩
      obtain ⟨_, ho, _⟩ := liveCtor_mem_agree_a hi1 hi2 hc1 hc2
      simp only [List.cons.injEq, and_true] at ho
      rw [liveName_mem_det_a hi1 hi2 hn1 (ho ▸ hn2)]
    | _ =>
      obtain ⟨_, _, hc2⟩ := hCtorOf h2
      have ⟨ht, _⟩ := liveCtor_mem_agree_a hi1 hi2 hc1 hc2; simp [lkExprTag] at ht
  | sort u1 =>
    intro e2 q h1 h2; rcases h1 with ⟨p1, hc1, hu1, _⟩
    cases e2 with
    | sort u2 =>
      rcases h2 with ⟨p2, hc2, hu2, _⟩
      obtain ⟨_, ho, _⟩ := liveCtor_mem_agree_a hi1 hi2 hc1 hc2
      simp only [List.cons.injEq, and_true] at ho
      rw [liveLevel_mem_det_a hi1 hi2 hu1 (ho ▸ hu2)]
    | _ =>
      obtain ⟨_, _, hc2⟩ := hCtorOf h2
      have ⟨ht, _⟩ := liveCtor_mem_agree_a hi1 hi2 hc1 hc2; simp [lkExprTag] at ht
  | const nm1 ls1 =>
    intro e2 q h1 h2; rcases h1 with ⟨np1, lp1, hc1, hnm1, hls1, _⟩
    cases e2 with
    | const nm2 ls2 =>
      rcases h2 with ⟨np2, lp2, hc2, hnm2, hls2, _⟩
      obtain ⟨_, ho, _⟩ := liveCtor_mem_agree_a hi1 hi2 hc1 hc2
      simp only [List.cons.injEq, and_true] at ho
      rw [liveName_mem_det_a hi1 hi2 hnm1 (ho.1 ▸ hnm2),
          liveList_mem_det_a
            (R1 := LkLevel.Realizes H1 LkPersistMap.empty)
            (R2 := LkLevel.Realizes H2 LkPersistMap.empty)
            hi1 hi2 (fun _ _ _ => liveLevel_mem_det_a hi1 hi2) hls1 (ho.2 ▸ hls2)]
    | _ =>
      obtain ⟨_, _, hc2⟩ := hCtorOf h2
      have ⟨ht, _⟩ := liveCtor_mem_agree_a hi1 hi2 hc1 hc2; simp [lkExprTag] at ht
  | app f1 a1 ihf iha =>
    intro e2 q h1 h2; rcases h1 with ⟨fp1, ap1, hc1, hf1, ha1⟩
    cases e2 with
    | app f2 a2 =>
      rcases h2 with ⟨fp2, ap2, hc2, hf2, ha2⟩
      obtain ⟨_, ho, _⟩ := liveCtor_mem_agree_a hi1 hi2 hc1 hc2
      simp only [List.cons.injEq, and_true] at ho
      rw [ihf hf1 (ho.1 ▸ hf2), iha ha1 (ho.2 ▸ ha2)]
    | _ =>
      obtain ⟨_, _, hc2⟩ := hCtorOf h2
      have ⟨ht, _⟩ := liveCtor_mem_agree_a hi1 hi2 hc1 hc2; simp [lkExprTag] at ht
  | lam nm1 d1 b1 bi1 ihd ihb =>
    intro e2 q h1 h2; rcases h1 with ⟨np1, dp1, bp1, hc1, hnm1, hd1, hb1⟩
    cases e2 with
    | lam nm2 d2 b2 bi2 =>
      rcases h2 with ⟨np2, dp2, bp2, hc2, hnm2, hd2, hb2⟩
      obtain ⟨_, ho, hs⟩ := liveCtor_mem_agree_a hi1 hi2 hc1 hc2
      simp only [List.cons.injEq, and_true] at ho
      have hbi := hs 8 (by simp [List.length_append, scalarToBytes_length, Ty.bytes, Ty.size])
        (by simp [List.length_append, scalarToBytes_length, Ty.bytes, Ty.size])
      have hbi' : bi1.toU8.toNat.toUInt8 = bi2.toU8.toNat.toUInt8 := by
        simpa [scalarToBytes_length, Ty.bytes, Ty.size] using hbi
      rw [liveName_mem_det_a hi1 hi2 hnm1 (ho.1 ▸ hnm2),
          ihd hd1 (ho.2.1 ▸ hd2), ihb hb1 (ho.2.2 ▸ hb2), hbiInj bi1 bi2 hbi']
    | _ =>
      obtain ⟨_, _, hc2⟩ := hCtorOf h2
      have ⟨ht, _⟩ := liveCtor_mem_agree_a hi1 hi2 hc1 hc2; simp [lkExprTag] at ht
  | forallE nm1 d1 b1 bi1 ihd ihb =>
    intro e2 q h1 h2; rcases h1 with ⟨np1, dp1, bp1, hc1, hnm1, hd1, hb1⟩
    cases e2 with
    | forallE nm2 d2 b2 bi2 =>
      rcases h2 with ⟨np2, dp2, bp2, hc2, hnm2, hd2, hb2⟩
      obtain ⟨_, ho, hs⟩ := liveCtor_mem_agree_a hi1 hi2 hc1 hc2
      simp only [List.cons.injEq, and_true] at ho
      have hbi := hs 8 (by simp [List.length_append, scalarToBytes_length, Ty.bytes, Ty.size])
        (by simp [List.length_append, scalarToBytes_length, Ty.bytes, Ty.size])
      have hbi' : bi1.toU8.toNat.toUInt8 = bi2.toU8.toNat.toUInt8 := by
        simpa [scalarToBytes_length, Ty.bytes, Ty.size] using hbi
      rw [liveName_mem_det_a hi1 hi2 hnm1 (ho.1 ▸ hnm2),
          ihd hd1 (ho.2.1 ▸ hd2), ihb hb1 (ho.2.2 ▸ hb2), hbiInj bi1 bi2 hbi']
    | _ =>
      obtain ⟨_, _, hc2⟩ := hCtorOf h2
      have ⟨ht, _⟩ := liveCtor_mem_agree_a hi1 hi2 hc1 hc2; simp [lkExprTag] at ht
  | letE nm1 t1 v1 b1 nd1 iht ihv ihb =>
    intro e2 q h1 h2; rcases h1 with ⟨np1, tp1, vp1, bp1, hc1, hnm1, ht1, hv1, hb1⟩
    cases e2 with
    | letE nm2 t2 v2 b2 nd2 =>
      rcases h2 with ⟨np2, tp2, vp2, bp2, hc2, hnm2, ht2, hv2, hb2⟩
      obtain ⟨_, ho, hs⟩ := liveCtor_mem_agree_a hi1 hi2 hc1 hc2
      simp only [List.cons.injEq, and_true] at ho
      have hnd := hs 8 (by simp [List.length_append, scalarToBytes_length, Ty.bytes, Ty.size])
        (by simp [List.length_append, scalarToBytes_length, Ty.bytes, Ty.size])
      have hnd' : (if nd1 then (1 : UInt8) else 0) = (if nd2 then 1 else 0) := by
        simpa [scalarToBytes_length, Ty.bytes, Ty.size] using hnd
      have hndEq : nd1 = nd2 := by cases nd1 <;> cases nd2 <;> simp_all
      rw [liveName_mem_det_a hi1 hi2 hnm1 (ho.1 ▸ hnm2),
          iht ht1 (ho.2.1 ▸ ht2), ihv hv1 (ho.2.2.1 ▸ hv2), ihb hb1 (ho.2.2.2 ▸ hb2), hndEq]
    | _ =>
      obtain ⟨_, _, hc2⟩ := hCtorOf h2
      have ⟨ht, _⟩ := liveCtor_mem_agree_a hi1 hi2 hc1 hc2; simp [lkExprTag] at ht
  | lit l1 =>
    intro e2 q h1 h2; rcases h1 with ⟨p1, hc1, hl1⟩
    cases e2 with
    | lit l2 =>
      rcases h2 with ⟨p2, hc2, hl2⟩
      obtain ⟨_, ho, _⟩ := liveCtor_mem_agree_a hi1 hi2 hc1 hc2
      simp only [List.cons.injEq, and_true] at ho
      have hLit : ∀ {a b : LkLiteral} {lp : BitVec 64},
          LiveLitIn H1 lp a → LiveLitIn H2 lp b → a = b := by
        intro a b lp ha hb; cases a <;> cases b
        · rcases ha with ⟨x1, c1, n1⟩; rcases hb with ⟨x2, c2, n2⟩
          obtain ⟨_, hol, _⟩ := liveCtor_mem_agree_a hi1 hi2 c1 c2
          simp only [List.cons.injEq, and_true] at hol
          rw [liveNat_mem_det_a hi1 hi2 n1 (hol ▸ n2)]
        · rcases ha with ⟨_, c1, _⟩; rcases hb with ⟨_, c2, _⟩
          have ⟨ht, _⟩ := liveCtor_mem_agree_a hi1 hi2 c1 c2; omega
        · rcases ha with ⟨_, c1, _⟩; rcases hb with ⟨_, c2, _⟩
          have ⟨ht, _⟩ := liveCtor_mem_agree_a hi1 hi2 c1 c2; omega
        · rcases ha with ⟨x1, c1, s1⟩; rcases hb with ⟨x2, c2, s2⟩
          obtain ⟨_, hol, _⟩ := liveCtor_mem_agree_a hi1 hi2 c1 c2
          simp only [List.cons.injEq, and_true] at hol
          rw [liveStr_mem_det_a hi1 hi2 s1 (hol ▸ s2)]
      rw [hLit hl1 (ho ▸ hl2)]
    | _ =>
      obtain ⟨_, _, hc2⟩ := hCtorOf h2
      have ⟨ht, _⟩ := liveCtor_mem_agree_a hi1 hi2 hc1 hc2; simp [lkExprTag] at ht
  | mdata md1 ch1 ih =>
    intro e2 q h1 h2; rcases h1 with ⟨mp1, cp1, hc1, hmd1, hch1⟩
    cases e2 with
    | mdata md2 ch2 =>
      rcases h2 with ⟨mp2, cp2, hc2, hmd2, hch2⟩
      obtain ⟨_, ho, _⟩ := liveCtor_mem_agree_a hi1 hi2 hc1 hc2
      simp only [List.cons.injEq, and_true] at ho
      rw [hMData hmd1 (ho.1 ▸ hmd2), ih hch1 (ho.2 ▸ hch2)]
    | _ =>
      obtain ⟨_, _, hc2⟩ := hCtorOf h2
      have ⟨ht, _⟩ := liveCtor_mem_agree_a hi1 hi2 hc1 hc2; simp [lkExprTag] at ht
  | proj sn1 idx1 ch1 ih =>
    intro e2 q h1 h2; rcases h1 with ⟨sp1, ip1, cp1, hc1, hsn1, hidx1, hch1⟩
    cases e2 with
    | proj sn2 idx2 ch2 =>
      rcases h2 with ⟨sp2, ip2, cp2, hc2, hsn2, hidx2, hch2⟩
      obtain ⟨_, ho, _⟩ := liveCtor_mem_agree_a hi1 hi2 hc1 hc2
      simp only [List.cons.injEq, and_true] at ho
      rw [liveName_mem_det_a hi1 hi2 hsn1 (ho.1 ▸ hsn2),
          liveNat_mem_det_a hi1 hi2 hidx1 (ho.2.1 ▸ hidx2),
          ih hch1 (ho.2.2 ▸ hch2)]
    | _ =>
      obtain ⟨_, _, hc2⟩ := hCtorOf h2
      have ⟨ht, _⟩ := liveCtor_mem_agree_a hi1 hi2 hc1 hc2; simp [lkExprTag] at ht

public section

/-- **Zero-Assumption Concrete Memory Determinism (`sfAssemblyInvH_expr_det`)**:
discharges `SF-C2`'s `LkTcCallbackBridgeH.invH_expr_det` across ANY two valuations `(v1, v2)` on
the same concrete `Mem 64`! -/
theorem sfAssemblyInvH_expr_det {InBound bud env oc lkenv v1 v2 okV1 okV2}
    {cfg1 : SfUnifiedTcCfg InBound bud env oc lkenv v1 okV1}
    {cfg2 : SfUnifiedTcCfg InBound bud env oc lkenv v2 okV2}
    {Ψ1 Ψ2 H1 H2 Fr1 Fr2 Δ1 Δ2 lps1 lps2 k1 k2 m p e1 e2}
    (hm1 : SfAssemblyInvH cfg1 Ψ1 H1 Fr1 Δ1 lps1 k1 m)
    (hm2 : SfAssemblyInvH cfg2 Ψ2 H2 Fr2 Δ2 lps2 k2 m)
    (h1 : LiveExprIn H1 p e1) (h2 : LiveExprIn H2 p e2) : e1 = e2 :=
  liveExpr_mem_det_a (sfAssemblyInvH_to_liveHeapInv hm1) (sfAssemblyInvH_to_liveHeapInv hm2) h1 h2

/-! ## 2. Closed `804`-Fn Zero-Mock Core Compiled Environment (`sfAssemblyCoreCompiledEnv Ψ`) -/

/-- The `5` compiled C0 specs added on top of `sfUnifiedCompiledEnv Ψ` (`2` already-present
`lk_drop_children`/`lk_dec` upgraded with `lkDecExtUncondSpec` for `SF-D4b`'s `40/40`
`LkWhnfRecCompiledSpecs`, plus `3` new real compiled C0 functions `lk_tc_level_list_equiv`,
`lk_tc_is_constructor_app`, and `lk_lctx_validate_fvars`)! -/
@[expose] def sfAssemblyExtraFns : List Fn :=
  [ lk_drop_children, lk_dec, lk_tc_level_list_equiv, lk_tc_is_constructor_app
  , lk_lctx_validate_fvars ]

@[expose] def sfAssemblyExtraSpecs : List SpecEntry :=
  [ ⟨"lk_drop_children", [i64, i64], [i64], lkDropChildrenExtUncondSpec, false⟩
  , ⟨"lk_dec", [i64, i64], [i32], lkDecExtUncondSpec, false⟩
  , ⟨"lk_tc_level_list_equiv", [i64, i64, i64], [i32],
      lkTcLevelListEquivSpec lkLevelIsEquivalentSpec, false⟩
  , ⟨"lk_tc_is_constructor_app", [i64, i64], [i32],
      lkTcIsConstructorAppSpec lkSfEnvFindRtLocalSpec, false⟩
  , ⟨"lk_lctx_validate_fvars", [i64, i64, i64], [i32], lkLctxValidateFvarsSpec, false⟩ ]

/-- Closed `804`-fn zero-mock compiled module (`0` externs, `0` exits) backing
`sfAssemblyCoreCompiledEnv Ψ`! -/
@[expose] def sfAssemblyCoreMod : LeanQbe.T.Module :=
  { fns := sfLowerCompiledMod.fns ++
      [lk_tc_level_list_equiv, lk_tc_is_constructor_app, lk_lctx_validate_fvars]
    externs := []
    exits := [] }

/-- Closed `804`-fn zero-mock compiled environment joining `SF-D3`'s `sfUnifiedCompiledEnv Ψ`
with `sfAssemblyExtraSpecs`! -/
abbrev sfAssemblyCoreCompiledEnv (Ψ : CodeSpecEnv) : Env :=
  envOr (sfUnifiedCompiledEnv Ψ) (Env.ofTable sfAssemblyExtraSpecs)

/-- Zero-shadowing union of `804`-fn `sfAssemblyCoreCompiledEnv Ψ` and `336`-fn LIVE
`lkTcStateLiveCertEnv Ψ` (`0` mocks, `0` `Env.override` shadowing, `0` conflicting bodies across
all `710` unique fns)! -/
abbrev sfAssemblyCompiledEnv (Ψ : CodeSpecEnv) : Env :=
  envOr (sfAssemblyCoreCompiledEnv Ψ) (lkTcStateLiveCertEnv Ψ)

/-- Unified `SF-C2` external callee environment combining zero-shadowing `sfAssemblyCompiledEnv Ψ`
(`804` core + `336` LIVE `LiveAccelWp`) with optional residual algebraic externs `Γalg`! -/
abbrev sfAssemblyExtEnv (Ψ : CodeSpecEnv) (Γalg : Env) : Env :=
  envOr (sfAssemblyCompiledEnv Ψ) Γalg

end

private theorem sfAssemblyExtraSpecs_nodup :
    (sfAssemblyExtraSpecs.map SpecEntry.name).Nodup := by
  have hEq : sfAssemblyExtraSpecs.map SpecEntry.name =
      [ "lk_drop_children", "lk_dec", "lk_tc_level_list_equiv", "lk_tc_is_constructor_app"
      , "lk_lctx_validate_fvars" ] := rfl
  rw [hEq]; decide

private theorem sfAssemblyExtraSpecs_tableImplRoInd (ro : RoState) (Ψ : CodeSpecEnv) :
    TableImplRoInd ro (sfAssemblyCoreCompiledEnv Ψ) Ψ sfAssemblyExtraFns sfAssemblyExtraSpecs := by
  let Γ := sfAssemblyCoreCompiledEnv Ψ
  have hLU : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      (sfUnifiedCompiledEnv Ψ).Has nm S → Γ.Has nm S :=
    fun h xs m Q X hs => Or.inl (h xs m Q X hs)
  have hLLow : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      (sfLowerCompiledEnv Ψ).Has nm S → Γ.Has nm S :=
    fun h => hLU (fun xs m Q X hs => Or.inl (h xs m Q X hs))
  have hLRt : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      lkRuntimeCertEnv.Has nm S → Γ.Has nm S :=
    fun h => hLLow (fun xs m Q X hs => Or.inl (Or.inl (Or.inr (h xs m Q X hs))))
  have hLTc : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      lkTcStateFullCertEnv.Has nm S → Γ.Has nm S :=
    fun h => hLLow (fun xs m Q X hs => Or.inl (Or.inr (h xs m Q X hs)))
  have hLExLow : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      (Env.ofTable (sfLowerExtraSpecs Ψ)).Has nm S → Γ.Has nm S :=
    fun h => hLLow (fun xs m Q X hs => Or.inr (h xs m Q X hs))
  have hLExA : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      (Env.ofTable sfAssemblyExtraSpecs).Has nm S → Γ.Has nm S :=
    fun h xs m Q X hs => Or.inr (h xs m Q X hs)
  have hSatRtAll : lkRuntimeCertEnv.Sat lkRuntimeCertSpecs :=
    Env.Sat.ofTable_self lkRuntimeCertSpecs_nodup
  obtain ⟨hR0, _⟩ := sat_append_split_a hSatRtAll
  obtain ⟨hR1, _⟩ := sat_append_split_a hR0
  obtain ⟨hR2, hSatObj⟩ := sat_append_split_a hR1
  obtain ⟨hSatMh, _⟩ := sat_append_split_a hR2
  have hSatTcAll : lkTcStateFullCertEnv.Sat lkTcStateFullCertSpecs :=
    Env.Sat.ofTable_self lkTcStateFullCertSpecs_nodup_a
  obtain ⟨hT0, _⟩ := sat_append_split_a hSatTcAll
  obtain ⟨hT1, _⟩ := sat_append_split_a hT0
  obtain ⟨hT2, _⟩ := sat_append_split_a hT1
  obtain ⟨hSatEnv, _⟩ := sat_append_split_a hT2
  obtain ⟨hE0, _⟩ := sat_append_split_a hSatEnv
  obtain ⟨hE1, _⟩ := sat_append_split_a hE0
  obtain ⟨hE2, _⟩ := sat_append_split_a hE1
  obtain ⟨_, hSatDecl⟩ := sat_append_split_a hE2
  have hSatExLow : (Env.ofTable (sfLowerExtraSpecs Ψ)).Sat (sfLowerExtraSpecs Ψ) :=
    Env.Sat.ofTable_self (sfLowerExtraSpecs_nodup_a Ψ)
  have hSatExA : (Env.ofTable sfAssemblyExtraSpecs).Sat sfAssemblyExtraSpecs :=
    Env.Sat.ofTable_self sfAssemblyExtraSpecs_nodup
  have hRtCore := sfLowerCompiledEnv_runtimeSpecs Ψ
  have hLow0 := sfLowerCalleeEnv_compiled Ψ
  have hDecChildFull : Γ.Has "lk_dec_child" lkDecChildFullSpec :=
    hLRt (has_of_sat_mem_a hSatObj (by mem_spec_a lkLeanObjCertSpecs))
  have hDecChildU : Γ.Has "lk_dec_child" lkDecChildUncondSpec :=
    fun xs m Q X hs => hDecChildFull xs m Q X (Or.inr hs)
  have hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec :=
    hLRt (has_of_sat_mem_a hSatMh (by mem_spec_a multiHeapSpecs))
  have hDropU : Γ.Has "lk_drop_children" lkDropChildrenExtUncondSpec :=
    hLExA (has_of_sat_mem_a hSatExA (by mem_spec_a sfAssemblyExtraSpecs))
  have hHead : Γ.Has "lk_list_head" lkListHeadSpec := hLLow hRtCore.listHead_has
  have hTail : Γ.Has "lk_list_tail" lkListTailSpec := hLLow hRtCore.listTail_has
  have hLevEqv : Γ.Has "lk_level_is_equivalent" lkLevelIsEquivalentSpec :=
    hLLow hRtCore.levelEquiv_has
  have hSetErr : Γ.Has "lk_tc_set_err" lkTcSetErrSpec := hLLow hLow0.hSetErr
  have hFn : Γ.Has "lk_expr_get_app_fn" lkExprGetAppFnSpec := hLLow hRtCore.getAppFn_has
  have hTag : Γ.Has "lk_obj_tag" lkObjTagSpec := hLLow hRtCore.tag_has
  have hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec := hLLow hRtCore.ctorGet_has
  have hFind : Γ.Has "lk_env_find_rt" lkSfEnvFindRtLocalSpec :=
    hLExLow (has_of_sat_mem_a hSatExLow (by mem_spec_a sfLowerExtraSpecs))
  have hIsC : Γ.Has "lk_cinfo_is_ctor" (lkCinfoIsKindSpec 6#32) :=
    hLTc (has_of_sat_mem_a hSatDecl (by mem_spec_a lkEnvDeclFullSpecs))
  have hFindFv : Γ.Has "lk_lctx_find_decl_fvar" lkLctxFindDeclFvarSpec := hLLow hLow0.hFindFvar
  have wpRow : ∀ {f : Fn} {S : Spec f.as f.rs},
      (∀ xs m Q X, S xs m Q X → Func.wp Γ f.body xs m Q X) →
      (f.name = f.name ∧ ∃ (has : f.as = f.as) (hrs : f.rs = f.rs),
        ∀ xs m Q X, S xs m Q X → Func.wpRoInd ro Γ Ψ f.body (has ▸ xs) m
          (fun r m' => Q (hrs ▸ r) m') X) :=
    fun h => ⟨rfl, rfl, rfl, fun xs m Q X hs => func_wp_to_wpRoInd_a (h xs m Q X hs)⟩
  dsimp only [TableImplRoInd, sfAssemblyExtraFns, sfAssemblyExtraSpecs, SpecEntry.eff]
  refine ⟨wpRow (lk_drop_children_ext_uncond_wp Γ hDecChildU hFree),
    wpRow (lk_dec_ext_uncond_wp Γ hDropU hFree),
    wpRow (lk_tc_level_list_equiv_wp Γ lkLevelIsEquivalentSpec lkLevelIsEquivalentSpec_mono_a
      hHead hLevEqv hSetErr hTail),
    wpRow (lk_tc_is_constructor_app_wp Γ lkSfEnvFindRtLocalSpec lkSfEnvFindRtLocalSpec_mono_a
      hFn hTag hGet hFind hIsC),
    wpRow (lk_lctx_validate_fvars_wp Γ hFindFv),
    trivial⟩

private theorem sfAssemblyExtraFns_sub_mod :
    ∀ f ∈ sfAssemblyExtraFns, f ∈ sfAssemblyCoreMod.fns := by
  intro f hf
  simp only [sfAssemblyExtraFns, List.mem_cons, List.not_mem_nil, or_false] at hf
  dsimp only [sfAssemblyCoreMod, sfLowerCompiledMod, sfLowerExtraFns]
  rcases hf with rfl | rfl | rfl | rfl | rfl <;> simp

public section

/-- **Closed `804`-Fn Zero-Mock Core Compiled Soundness (`sfAssemblyCoreCompiledEnv_sound`)**:
EVERY call accepted by `sfAssemblyCoreCompiledEnv Ψ` is implemented by a real compiled function
`f ∈ sfAssemblyCoreMod.fns` (`0` mocks, `0` externs, `0` exits!). -/
theorem sfAssemblyCoreCompiledEnv_sound (ro : RoState) (Ψ : CodeSpecEnv)
    (hΨM : ∀ p as bs, SpecMono (Ψ p as bs)) :
    ∀ nm as bs xs m Q X,
      sfAssemblyCoreCompiledEnv Ψ nm as bs xs m Q X →
      ∃ f ∈ sfAssemblyCoreMod.fns,
        f.name = nm ∧ ∃ (has : f.as = as) (hrs : f.rs = bs),
          Func.wpRoInd ro (sfAssemblyCoreCompiledEnv Ψ) Ψ f.body
            (has ▸ xs) m (fun r m' => Q (hrs ▸ r) m') X := by
  intro nm as bs xs m Q X h
  rcases h with hU | hEx
  · obtain ⟨f, hf, hfn, has, hrs, hwp⟩ := sfUnifiedCompiledEnv_sound ro Ψ hΨM nm as bs xs m Q X hU
    exact ⟨f, by dsimp only [sfAssemblyCoreMod]; simp [hf], hfn, has, hrs,
      wpRoInd_conseq ⟨⟨fun _ _ h => h, fun _ _ h => h⟩, fun _ _ h => h⟩
        (fun _ _ _ _ _ _ _ hg => Or.inl hg) (fun _ _ _ _ _ _ _ hp => hp)
        (fun _ _ hq => hq) (fun _ _ _ _ hx => hx) _ m hwp⟩
  · obtain ⟨f, hf, hfn, has, hrs, hwp⟩ :=
      envOfTable_impl_sound_a (sfAssemblyExtraSpecs_tableImplRoInd ro Ψ) nm as bs xs m Q X hEx
    exact ⟨f, sfAssemblyExtraFns_sub_mod f hf, hfn, has, hrs, hwp⟩

/-- **Closed `804`+`336`-Fn Zero-Shadowing Compiled Soundness (`sfAssemblyCompiledEnv_sound`)**:
EVERY call accepted by `sfAssemblyCompiledEnv Ψ` (`sfAssemblyCoreCompiledEnv Ψ ∨
lkTcStateLiveCertEnv Ψ`) is implemented by a real compiled `Fn` in `sfAssemblyCoreMod.fns ++
lkTcStateLiveCertMod.fns` (`0` mocks, `0` externs, `0` exits, `0` `Env.override` shadowing)! -/
theorem sfAssemblyCompiledEnv_sound (ro : RoState) (Ψ : CodeSpecEnv)
    (hΨM : ∀ p as bs, SpecMono (Ψ p as bs)) :
    ∀ nm as bs xs m Q X,
      sfAssemblyCompiledEnv Ψ nm as bs xs m Q X →
      ∃ f ∈ sfAssemblyCoreMod.fns ++ lkTcStateLiveCertMod.fns,
        f.name = nm ∧ ∃ (has : f.as = as) (hrs : f.rs = bs),
          Func.wpRoInd ro (sfAssemblyCompiledEnv Ψ) Ψ f.body
            (has ▸ xs) m (fun r m' => Q (hrs ▸ r) m') X := by
  intro nm as bs xs m Q X h
  rcases h with hC | hL
  · obtain ⟨f, hf, hfn, has, hrs, hwp⟩ :=
      sfAssemblyCoreCompiledEnv_sound ro Ψ hΨM nm as bs xs m Q X hC
    exact ⟨f, List.mem_append_left _ hf, hfn, has, hrs,
      wpRoInd_conseq ⟨⟨fun _ _ h => h, fun _ _ h => h⟩, fun _ _ h => h⟩
        (fun _ _ _ _ _ _ _ hg => Or.inl hg) (fun _ _ _ _ _ _ _ hp => hp)
        (fun _ _ hq => hq) (fun _ _ _ _ hx => hx) _ m hwp⟩
  · have hok := lkTcStateLiveCertMod_wpRoInd_ok ro Ψ
    have hsigs := lkTcStateLiveCertSpecs_sigs Ψ
    unfold lkTcStateLiveCertEnv Env.ofTable at hL
    have hgo : ∀ (fns : List Fn) (specs : List SpecEntry),
        specs.map SpecEntry.sig = fns.map Fn.sig →
        (∀ f ∈ fns, ∀ xs m Q X, lkTcStateLiveCertEnv Ψ f.name f.as f.rs xs m Q X →
          Func.wpRoInd ro (lkTcStateLiveCertEnv Ψ) Ψ f.body xs m Q X) →
        (Env.ofTable specs nm as bs xs m Q X) →
        ∃ f ∈ fns, f.name = nm ∧ ∃ (has : f.as = as) (hrs : f.rs = bs),
          Func.wpRoInd ro (lkTcStateLiveCertEnv Ψ) Ψ f.body
            (has ▸ xs) m (fun r m' => Q (hrs ▸ r) m') X := by
      intro fns; induction fns with
      | nil => intro specs hs _ ht; cases specs with
        | nil => cases ht
        | cons _ _ => simp at hs
      | cons f rest ih =>
        intro specs hs hwp ht; cases specs with
        | nil => simp at hs
        | cons s srest =>
          simp only [List.map_cons, List.cons.injEq] at hs
          rcases hs with ⟨hsig, htailS⟩
          rcases ht with ⟨⟨rfl, rfl, rfl⟩, _⟩ | ⟨_, htailE⟩
          · dsimp only [SpecEntry.sig, Fn.sig] at hsig
            obtain ⟨hfn, hsig2⟩ := Prod.mk.inj hsig
            obtain ⟨has, hrs⟩ := Prod.mk.inj hsig2
            have hCast : ∀ {n1 n2 : Sym} {a1 a2 r1 r2 : List Ty}
                (e1 : n1 = n2) (e2 : a1 = a2) (e3 : r1 = r2) (xs0 : Tup Val a2) (Q0 : Post r2),
                lkTcStateLiveCertEnv Ψ n2 a2 r2 xs0 m Q0 X →
                lkTcStateLiveCertEnv Ψ n1 a1 r1 (e2 ▸ xs0) m (fun r m' => Q0 (e3 ▸ r) m') X := by
              rintro _ _ _ _ _ _ rfl rfl rfl _ _ h; exact h
            exact ⟨f, List.mem_cons_self, hfn.symm, has.symm, hrs.symm,
              hwp f List.mem_cons_self _ m _ X (hCast hfn.symm has.symm hrs.symm xs Q hL)⟩
          · obtain ⟨f', hf', hfn', has', hrs', hwp'⟩ :=
              ih srest htailS (fun g hg => hwp g (List.mem_cons_of_mem f hg)) htailE
            exact ⟨f', List.mem_cons_of_mem f hf', hfn', has', hrs', hwp'⟩
    obtain ⟨f, hf, hfn, has, hrs, hwp⟩ :=
      hgo lkTcStateLiveCertMod.fns (lkTcStateLiveCertSpecs Ψ) hsigs (fun g hg => (hok g hg).2) hL
    exact ⟨f, List.mem_append_right _ hf, hfn, has, hrs,
      wpRoInd_conseq ⟨⟨fun _ _ h => h, fun _ _ h => h⟩, fun _ _ h => h⟩
        (fun _ _ _ _ _ _ _ hg => Or.inr hg) (fun _ _ _ _ _ _ _ hp => hp)
        (fun _ _ hq => hq) (fun _ _ _ _ hx => hx) _ m hwp⟩

/-- Lift ANY `Has` from `sfAssemblyCoreCompiledEnv Ψ` unconditionally into `sfAssemblyExtEnv Ψ Γalg`
(ZERO `Env.override` shadowing!). -/
theorem sfAssemblyCore_lift_ext {Ψ : CodeSpecEnv} {Γalg : Env} {nm : Sym} {as bs : List Ty}
    {S : Spec as bs} (h : (sfAssemblyCoreCompiledEnv Ψ).Has nm S) :
    (sfAssemblyExtEnv Ψ Γalg).Has nm S :=
  fun xs m Q X hs => Or.inl (Or.inl (h xs m Q X hs))

/-- Lift ANY `Has` from `lkTcStateLiveCertEnv Ψ` unconditionally into `sfAssemblyExtEnv Ψ Γalg`! -/
theorem lkTcStateLiveCert_lift_ext {Ψ : CodeSpecEnv} {Γalg : Env} {nm : Sym} {as bs : List Ty}
    {S : Spec as bs} (h : (lkTcStateLiveCertEnv Ψ).Has nm S) :
    (sfAssemblyExtEnv Ψ Γalg).Has nm S :=
  fun xs m Q X hs => Or.inl (Or.inr (h xs m Q X hs))

/-- Lift ANY `Has` from `lkTcStateFullCertEnv` unconditionally into `sfAssemblyExtEnv Ψ Γalg`! -/
theorem lkTcStateFullCert_lift_ext {Ψ : CodeSpecEnv} {Γalg : Env} {nm : Sym} {as bs : List Ty}
    {S : Spec as bs} (hmem : ⟨nm, as, bs, S, false⟩ ∈ lkTcStateFullCertSpecs) :
    (sfAssemblyExtEnv Ψ Γalg).Has nm S := by
  have hSat : (lkTcStateLiveCertEnv Ψ).Sat (lkTcStateLiveCertSpecs Ψ) :=
    Env.Sat.ofTable_self (nodup_of_checkAcyclicTrie lkTcStateLiveCertMod_checkAcyclicTrie
      (by have h := congrArg (List.map Prod.fst) (lkTcStateLiveCertSpecs_sigs Ψ)
          simpa only [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using h))
  exact lkTcStateLiveCert_lift_ext (has_of_sat_mem_a hSat (List.mem_append_left _ hmem))

/-- Lift ANY `Has` from residual `Γalg` unconditionally into `sfAssemblyExtEnv Ψ Γalg`! -/
theorem sfAssemblyAlg_lift_ext {Ψ : CodeSpecEnv} {Γalg : Env} {nm : Sym} {as bs : List Ty}
    {S : Spec as bs} (h : Γalg.Has nm S) :
    (sfAssemblyExtEnv Ψ Γalg).Has nm S :=
  fun xs m Q X hs => Or.inr (h xs m Q X hs)

/-- Lift any `Has` from `sfUnifiedCompiledEnv Ψ` into `sfAssemblyCoreCompiledEnv Ψ`. -/
theorem sfUnified_lift_core {Ψ : CodeSpecEnv} {nm : Sym} {as bs : List Ty}
    {S : Spec as bs} (h : (sfUnifiedCompiledEnv Ψ).Has nm S) :
    (sfAssemblyCoreCompiledEnv Ψ).Has nm S :=
  fun xs m Q X hs => Or.inl (h xs m Q X hs)

/-- Lift any `Has` from `lkTcStateFullCertEnv` into `sfAssemblyCoreCompiledEnv Ψ`. -/
theorem lkTcStateFullCert_lift_core {Ψ : CodeSpecEnv} {nm : Sym} {as bs : List Ty}
    {S : Spec as bs} (h : lkTcStateFullCertEnv.Has nm S) :
    (sfAssemblyCoreCompiledEnv Ψ).Has nm S :=
  sfUnified_lift_core (fun xs m Q X hs => Or.inl (Or.inl (Or.inr (h xs m Q X hs))))

/-- Direct discharge of `SF-D3`'s `SfUnifiedCompiledCalleeEnv` on `sfAssemblyCoreCompiledEnv Ψ`. -/
theorem sfAssemblyCore_compiledCalleeEnv (Ψ : CodeSpecEnv) :
    SfUnifiedCompiledCalleeEnv (sfAssemblyCoreCompiledEnv Ψ) Ψ := by
  have h0 := sfUnifiedCompiledCalleeEnv_compiled Ψ
  exact
    { hRtCore :=
        { inc_has := sfUnified_lift_core h0.hRtCore.inc_has
          dec_has := sfUnified_lift_core h0.hRtCore.dec_has
          tag_has := sfUnified_lift_core h0.hRtCore.tag_has
          ctorGet_has := sfUnified_lift_core h0.hRtCore.ctorGet_has
          natSizeInBytes_has := sfUnified_lift_core h0.hRtCore.natSizeInBytes_has
          hasLooseBvars_has := sfUnified_lift_core h0.hRtCore.hasLooseBvars_has
          hasFvar_has := sfUnified_lift_core h0.hRtCore.hasFvar_has
          getAppFn_has := sfUnified_lift_core h0.hRtCore.getAppFn_has
          normZero_has := sfUnified_lift_core h0.hRtCore.normZero_has
          levelEquiv_has := sfUnified_lift_core h0.hRtCore.levelEquiv_has
          levelEq_has := sfUnified_lift_core h0.hRtCore.levelEq_has
          levelMkSucc_has := sfUnified_lift_core h0.hRtCore.levelMkSucc_has
          exprMkSort_has := sfUnified_lift_core h0.hRtCore.exprMkSort_has
          exprEqv_has := sfUnified_lift_core h0.hRtCore.exprEqv_has
          litEq_has := sfUnified_lift_core h0.hRtCore.litEq_has
          litType_has := sfUnified_lift_core h0.hRtCore.litType_has
          nameEq_has := sfUnified_lift_core h0.hRtCore.nameEq_has
          stringEq_has := sfUnified_lift_core h0.hRtCore.stringEq_has
          natBeq_has := sfUnified_lift_core h0.hRtCore.natBeq_has
          natToU64Sat_has := sfUnified_lift_core h0.hRtCore.natToU64Sat_has
          exprData_has := sfUnified_lift_core h0.hRtCore.exprData_has
          exprBinderInfo_has := sfUnified_lift_core h0.hRtCore.exprBinderInfo_has
          exprGetAppNumArgs_has := sfUnified_lift_core h0.hRtCore.exprGetAppNumArgs_has
          listHead_has := sfUnified_lift_core h0.hRtCore.listHead_has
          listTail_has := sfUnified_lift_core h0.hRtCore.listTail_has
          box_has := sfUnified_lift_core h0.hRtCore.box_has }
      hLower :=
        { hSetErr := sfUnified_lift_core h0.hLower.hSetErr
          hSyncEnv := sfUnified_lift_core h0.hLower.hSyncEnv
          hIsEager := sfUnified_lift_core h0.hLower.hIsEager
          hToProj := sfUnified_lift_core h0.hLower.hToProj
          hChkNat := sfUnified_lift_core h0.hLower.hChkNat
          hChkLvl := sfUnified_lift_core h0.hLower.hChkLvl
          hBoolT := sfUnified_lift_core h0.hLower.hBoolT
          hNatZ := sfUnified_lift_core h0.hLower.hNatZ
          hNatS := sfUnified_lift_core h0.hLower.hNatS
          hUnfold := sfUnified_lift_core h0.hLower.hUnfold
          hSfUnfold := sfUnified_lift_core h0.hLower.hSfUnfold
          hQuot := sfUnified_lift_core h0.hLower.hQuot
          hSfQuot := sfUnified_lift_core h0.hLower.hSfQuot
          hStrOfList := sfUnified_lift_core h0.hLower.hStrOfList
          hStrToCtor := sfUnified_lift_core h0.hLower.hStrToCtor
          hLitTy := sfUnified_lift_core h0.hLower.hLitTy
          hMapIns := sfUnified_lift_core h0.hLower.hMapIns
          hMapFind := sfUnified_lift_core h0.hLower.hMapFind
          hPsetIns := sfUnified_lift_core h0.hLower.hPsetIns
          hPsetCont := sfUnified_lift_core h0.hLower.hPsetCont
          hIsLet := sfUnified_lift_core h0.hLower.hIsLet
          hFindFvar := sfUnified_lift_core h0.hLower.hFindFvar
          hCtorGet := sfUnified_lift_core h0.hLower.hCtorGet
          hWhnfFvar := sfUnified_lift_core h0.hLower.hWhnfFvar
          hAccel := sfUnified_lift_core h0.hLower.hAccel }
      hDecExt := sfUnified_lift_core h0.hDecExt
      hLvlMkSuccExt := sfUnified_lift_core h0.hLvlMkSuccExt
      hMkSortExt := sfUnified_lift_core h0.hMkSortExt
      hExprEqvHeap := sfUnified_lift_core h0.hExprEqvHeap
      hNatSubRc := sfUnified_lift_core h0.hNatSubRc
      hNatSuccRc := sfUnified_lift_core h0.hNatSuccRc
      hMapRehRc := sfUnified_lift_core h0.hMapRehRc
      hMapInsRc := sfUnified_lift_core h0.hMapInsRc
      hMapFindRc := sfUnified_lift_core h0.hMapFindRc
      hPsetContRc := sfUnified_lift_core h0.hPsetContRc
      hPsetInsRc := sfUnified_lift_core h0.hPsetInsRc
      hUnfoldPlainRc := sfUnified_lift_core h0.hUnfoldPlainRc
      hSfUnfoldRc := sfUnified_lift_core h0.hSfUnfoldRc }

/-- Direct **40/40 (100%!)** zero-mock compiled discharge of `LkWhnfRecCompiledSpecs` on
`sfAssemblyCoreCompiledEnv Ψ`! -/
theorem sfAssemblyCore_whnfRecCompiledSpecs (Ψ : CodeSpecEnv) :
    LkWhnfRecCompiledSpecs (sfAssemblyCoreCompiledEnv Ψ) := by
  have hC := sfAssemblyCore_compiledCalleeEnv Ψ
  have hSatTcAll : lkTcStateFullCertEnv.Sat lkTcStateFullCertSpecs :=
    Env.Sat.ofTable_self lkTcStateFullCertSpecs_nodup_a
  obtain ⟨hT0, hSatSt⟩ := sat_append_split_a hSatTcAll
  obtain ⟨hT1, _⟩ := sat_append_split_a hT0
  obtain ⟨hT2, _⟩ := sat_append_split_a hT1
  obtain ⟨hSatEnv, _⟩ := sat_append_split_a hT2
  obtain ⟨hE0, _⟩ := sat_append_split_a hSatEnv
  obtain ⟨hE1, _⟩ := sat_append_split_a hE0
  obtain ⟨hE2, _⟩ := sat_append_split_a hE1
  obtain ⟨hE3, hSatDecl⟩ := sat_append_split_a hE2
  obtain ⟨_, hSatEnvRt⟩ := sat_append_split_a hE3
  have hSatExA : (Env.ofTable sfAssemblyExtraSpecs).Sat sfAssemblyExtraSpecs :=
    Env.Sat.ofTable_self sfAssemblyExtraSpecs_nodup
  have hDecU : (sfAssemblyCoreCompiledEnv Ψ).Has "lk_dec" lkDecExtUncondSpec :=
    fun xs m Q X hs =>
      Or.inr (has_of_sat_mem_a hSatExA (by mem_spec_a sfAssemblyExtraSpecs) xs m Q X hs)
  exact
    { has_inc := hC.hRtCore.inc_has
      has_dec := fun xs m Q X h => h.elim (hC.hRtCore.dec_has xs m Q X) (hDecU xs m Q X)
      has_setErr := hC.hLower.hSetErr
      has_natSizeInBytes := hC.hRtCore.natSizeInBytes_has
      has_checkNatSize := hC.hLower.hChkNat
      has_getCountArg := lkTcStateFullCert_lift_core (has_of_sat_mem_a hSatSt
        (by mem_spec_a lkTcStateClosedSpecs))
      has_tag := hC.hRtCore.tag_has
      has_ctorGet := hC.hRtCore.ctorGet_has
      has_getAppFn := hC.hRtCore.getAppFn_has
      has_getAppNumArgs := hC.hRtCore.exprGetAppNumArgs_has
      has_u64VecAlloc := lkTcStateFullCert_lift_core (has_of_sat_mem_a hSatSt
        (by mem_spec_a lkTcStateClosedSpecs))
      has_u64VecFillFwd := lkTcStateFullCert_lift_core (has_of_sat_mem_a hSatSt
        (by mem_spec_a lkTcStateClosedSpecs))
      has_u64VecFillRev := lkTcStateFullCert_lift_core (has_of_sat_mem_a hSatSt
        (by mem_spec_a lkTcStateClosedSpecs))
      has_u64VecFree := lkTcStateFullCert_lift_core (has_of_sat_mem_a hSatSt
        (by mem_spec_a lkTcStateClosedSpecs))
      has_nameEq := lkTcStateFullCert_lift_core (has_of_sat_mem_a hSatEnvRt
        (by mem_spec_a lkEnvRuntimeSpecs))
      has_cinfoIsCtor := lkTcStateFullCert_lift_core (has_of_sat_mem_a hSatDecl
        (by mem_spec_a lkEnvDeclFullSpecs))
      has_cinfoIsInduct := lkTcStateFullCert_lift_core (has_of_sat_mem_a hSatDecl
        (by mem_spec_a lkEnvDeclFullSpecs))
      has_cinfoIsRec := lkTcStateFullCert_lift_core (has_of_sat_mem_a hSatDecl
        (by mem_spec_a lkEnvDeclFullSpecs))
      has_cinfoVal := lkTcStateFullCert_lift_core (has_of_sat_mem_a hSatDecl
        (by mem_spec_a lkEnvDeclFullSpecs))
      has_cinfoLparams := lkTcStateFullCert_lift_core (has_of_sat_mem_a hSatDecl
        (by mem_spec_a lkEnvDeclFullSpecs))
      has_cvalName := lkTcStateFullCert_lift_core (has_of_sat_mem_a hSatDecl
        (by mem_spec_a lkEnvDeclFullSpecs))
      has_ctorValInduct := lkTcStateFullCert_lift_core (has_of_sat_mem_a hSatDecl
        (by mem_spec_a lkEnvDeclFullSpecs))
      has_ctorValNparams := lkTcStateFullCert_lift_core (has_of_sat_mem_a hSatDecl
        (by mem_spec_a lkEnvDeclFullSpecs))
      has_ctorValNfields := lkTcStateFullCert_lift_core (has_of_sat_mem_a hSatDecl
        (by mem_spec_a lkEnvDeclFullSpecs))
      has_inductValCtors := lkTcStateFullCert_lift_core (has_of_sat_mem_a hSatDecl
        (by mem_spec_a lkEnvDeclFullSpecs))
      has_inductValHasEta := lkTcStateFullCert_lift_core (has_of_sat_mem_a hSatDecl
        (by mem_spec_a lkEnvDeclFullSpecs))
      has_inductValHasLargeElim := lkTcStateFullCert_lift_core (has_of_sat_mem_a hSatDecl
        (by mem_spec_a lkEnvDeclFullSpecs))
      has_recValRules := lkTcStateFullCert_lift_core (has_of_sat_mem_a hSatDecl
        (by mem_spec_a lkEnvDeclFullSpecs))
      has_recValMajorInduct := lkTcStateFullCert_lift_core (has_of_sat_mem_a hSatDecl
        (by mem_spec_a lkEnvDeclFullSpecs))
      has_recValMajorIdx := lkTcStateFullCert_lift_core (has_of_sat_mem_a hSatDecl
        (by mem_spec_a lkEnvDeclFullSpecs))
      has_recValK := lkTcStateFullCert_lift_core (has_of_sat_mem_a hSatDecl
        (by mem_spec_a lkEnvDeclFullSpecs))
      has_recValNparams := lkTcStateFullCert_lift_core (has_of_sat_mem_a hSatDecl
        (by mem_spec_a lkEnvDeclFullSpecs))
      has_recValNmotives := lkTcStateFullCert_lift_core (has_of_sat_mem_a hSatDecl
        (by mem_spec_a lkEnvDeclFullSpecs))
      has_recValNminors := lkTcStateFullCert_lift_core (has_of_sat_mem_a hSatDecl
        (by mem_spec_a lkEnvDeclFullSpecs))
      has_recRuleNfields := lkTcStateFullCert_lift_core (has_of_sat_mem_a hSatDecl
        (by mem_spec_a lkEnvDeclFullSpecs))
      has_recRuleRhs := lkTcStateFullCert_lift_core (has_of_sat_mem_a hSatDecl
        (by mem_spec_a lkEnvDeclFullSpecs))
      has_listHead := hC.hRtCore.listHead_has
      has_listLength := lkTcStateFullCert_lift_core (has_of_sat_mem_a hSatDecl
        (by mem_spec_a lkEnvDeclFullSpecs))
      has_natToU64Sat := hC.hRtCore.natToU64Sat_has
      has_box := hC.hRtCore.box_has }

/-- Direct compiled specs for `SF-D5a` / `SF-D5b` / `SF-D4a` on `sfAssemblyCoreCompiledEnv Ψ`
(`lk_tc_vec_next_cap`, `lk_tc_obj_vec_free`, `lk_tc_mk_app_slice`, `lk_tc_level_list_equiv`,
`lk_tc_is_delta`, `lk_tc_is_constructor_app`, `lk_tc_is_quot_name`, `lk_tc_get_rec_rule_for`,
`lk_name_is_nat_op`, `lk_cinfo_{name,type,hints,is_unsafe,is_defn}`, `lk_defn_val_safety`,
`lk_induct_val_{has_projections,nparams}`, `lk_rh_{compare,is_regular}`, `lk_nat_beq`,
`lk_env_find_rt`, `lk_lctx_validate_fvars`). -/
structure SfAssemblyExtraCompiledSpecs (Γ : Env) : Prop where
  has_vecNextCap : Γ.Has "lk_tc_vec_next_cap" lkTcVecNextCapSpec
  has_objVecFree : Γ.Has "lk_tc_obj_vec_free" lkTcObjVecFreeSpec
  has_mkAppSlice : Γ.Has "lk_tc_mk_app_slice" lkTcMkAppSliceSpec
  has_levelListEquiv : Γ.Has "lk_tc_level_list_equiv"
    (lkTcLevelListEquivSpec lkLevelIsEquivalentSpec)
  has_isDelta : Γ.Has "lk_tc_is_delta" (lkTcIsDeltaSpec lkSfEnvFindRtLocalSpec)
  has_isCtorApp : Γ.Has "lk_tc_is_constructor_app"
    (lkTcIsConstructorAppSpec lkSfEnvFindRtLocalSpec)
  has_isQuotName : Γ.Has "lk_tc_is_quot_name" lkTcIsQuotNameSpec
  has_getRecRuleFor : Γ.Has "lk_tc_get_rec_rule_for" lkTcGetRecRuleForSpec
  has_nameIsNatOp : Γ.Has "lk_name_is_nat_op" lkNameIsNatOpSpec
  has_cinfoName : Γ.Has "lk_cinfo_name" (lkCinfoCValFieldSpec 0)
  has_cinfoType : Γ.Has "lk_cinfo_type" (lkCinfoCValFieldSpec 2)
  has_cinfoHints : Γ.Has "lk_cinfo_hints" lkCinfoHintsSpec
  has_cinfoIsUnsafe : Γ.Has "lk_cinfo_is_unsafe" lkCinfoIsUnsafeSpec
  has_cinfoIsDefn : Γ.Has "lk_cinfo_is_defn" (lkCinfoIsKindSpec 1#32)
  has_defnValSafety : Γ.Has "lk_defn_val_safety" (lkScalarU8GetSpec 32)
  has_indHasProjs : Γ.Has "lk_induct_val_has_projections" (lkScalarU8GetSpec 52)
  has_indNparams : Γ.Has "lk_induct_val_nparams" (lkFieldGetSpec 1)
  has_rhCompare : Γ.Has "lk_rh_compare" lkRhCompareSpec
  has_rhIsRegular : Γ.Has "lk_rh_is_regular" (lkRhIsTagSpec 2#32)
  has_natBeqRo : Γ.Has "lk_nat_beq" Env.ProofsUpstreamBase.lkNatBeqRoSpec
  has_envFindRt : Γ.Has "lk_env_find_rt" lkSfEnvFindRtLocalSpec
  has_validateFvars : Γ.Has "lk_lctx_validate_fvars" lkLctxValidateFvarsSpec

theorem sfAssemblyCore_extraCompiledSpecs (Ψ : CodeSpecEnv) :
    SfAssemblyExtraCompiledSpecs (sfAssemblyCoreCompiledEnv Ψ) := by
  have hSatTcAll : lkTcStateFullCertEnv.Sat lkTcStateFullCertSpecs :=
    Env.Sat.ofTable_self lkTcStateFullCertSpecs_nodup_a
  obtain ⟨hT0, hSatSt⟩ := sat_append_split_a hSatTcAll
  obtain ⟨hT1, hSatHelp⟩ := sat_append_split_a hT0
  obtain ⟨hT2, _⟩ := sat_append_split_a hT1
  obtain ⟨hSatEnv, _⟩ := sat_append_split_a hT2
  obtain ⟨hE0, _⟩ := sat_append_split_a hSatEnv
  obtain ⟨hE1, _⟩ := sat_append_split_a hE0
  obtain ⟨hE2, _⟩ := sat_append_split_a hE1
  obtain ⟨hE3, hSatDecl⟩ := sat_append_split_a hE2
  obtain ⟨_, hSatEnvRt⟩ := sat_append_split_a hE3
  have hSatExLow : (Env.ofTable (sfLowerExtraSpecs Ψ)).Sat (sfLowerExtraSpecs Ψ) :=
    Env.Sat.ofTable_self (sfLowerExtraSpecs_nodup_a Ψ)
  have hSatExA : (Env.ofTable sfAssemblyExtraSpecs).Sat sfAssemblyExtraSpecs :=
    Env.Sat.ofTable_self sfAssemblyExtraSpecs_nodup
  have hLExLow : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      (Env.ofTable (sfLowerExtraSpecs Ψ)).Has nm S → (sfAssemblyCoreCompiledEnv Ψ).Has nm S :=
    fun h => sfUnified_lift_core (fun xs m Q X hs => Or.inl (Or.inr (h xs m Q X hs)))
  have hLExA : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      (Env.ofTable sfAssemblyExtraSpecs).Has nm S → (sfAssemblyCoreCompiledEnv Ψ).Has nm S :=
    fun h xs m Q X hs => Or.inr (h xs m Q X hs)
  exact
    { has_vecNextCap := lkTcStateFullCert_lift_core (has_of_sat_mem_a hSatSt
        (by mem_spec_a lkTcStateClosedSpecs))
      has_objVecFree := lkTcStateFullCert_lift_core (has_of_sat_mem_a hSatSt
        (by mem_spec_a lkTcStateClosedSpecs))
      has_mkAppSlice := lkTcStateFullCert_lift_core (has_of_sat_mem_a hSatSt
        (by mem_spec_a lkTcStateClosedSpecs))
      has_levelListEquiv := hLExA (has_of_sat_mem_a hSatExA (by mem_spec_a sfAssemblyExtraSpecs))
      has_isDelta := hLExLow (has_of_sat_mem_a hSatExLow (by mem_spec_a sfLowerExtraSpecs))
      has_isCtorApp := hLExA (has_of_sat_mem_a hSatExA (by mem_spec_a sfAssemblyExtraSpecs))
      has_isQuotName := lkTcStateFullCert_lift_core (has_of_sat_mem_a hSatSt
        (by mem_spec_a lkTcStateClosedSpecs))
      has_getRecRuleFor := lkTcStateFullCert_lift_core (has_of_sat_mem_a hSatSt
        (by mem_spec_a lkTcStateClosedSpecs))
      has_nameIsNatOp := lkTcStateFullCert_lift_core (has_of_sat_mem_a hSatHelp
        (by mem_spec_a lkTcExtraHelpersSpecs))
      has_cinfoName := lkTcStateFullCert_lift_core (has_of_sat_mem_a hSatDecl
        (by mem_spec_a lkEnvDeclFullSpecs))
      has_cinfoType := lkTcStateFullCert_lift_core (has_of_sat_mem_a hSatDecl
        (by mem_spec_a lkEnvDeclFullSpecs))
      has_cinfoHints := lkTcStateFullCert_lift_core (has_of_sat_mem_a hSatDecl
        (by mem_spec_a lkEnvDeclFullSpecs))
      has_cinfoIsUnsafe := lkTcStateFullCert_lift_core (has_of_sat_mem_a hSatDecl
        (by mem_spec_a lkEnvDeclFullSpecs))
      has_cinfoIsDefn := lkTcStateFullCert_lift_core (has_of_sat_mem_a hSatDecl
        (by mem_spec_a lkEnvDeclFullSpecs))
      has_defnValSafety := lkTcStateFullCert_lift_core (has_of_sat_mem_a hSatDecl
        (by mem_spec_a lkEnvDeclFullSpecs))
      has_indHasProjs := lkTcStateFullCert_lift_core (has_of_sat_mem_a hSatDecl
        (by mem_spec_a lkEnvDeclFullSpecs))
      has_indNparams := lkTcStateFullCert_lift_core (has_of_sat_mem_a hSatDecl
        (by mem_spec_a lkEnvDeclFullSpecs))
      has_rhCompare := lkTcStateFullCert_lift_core (has_of_sat_mem_a hSatDecl
        (by mem_spec_a lkEnvDeclFullSpecs))
      has_rhIsRegular := lkTcStateFullCert_lift_core (has_of_sat_mem_a hSatDecl
        (by mem_spec_a lkEnvDeclFullSpecs))
      has_natBeqRo := lkTcStateFullCert_lift_core (has_of_sat_mem_a hSatEnvRt
        (by mem_spec_a lkEnvRuntimeSpecs))
      has_envFindRt := hLExLow (has_of_sat_mem_a hSatExLow (by mem_spec_a sfLowerExtraSpecs))
      has_validateFvars := hLExA (has_of_sat_mem_a hSatExA (by mem_spec_a sfAssemblyExtraSpecs)) }

/-! ## 3. Refined `LkHeapExt` / Same-Heap Compiled Lemmas on `SfUnifiedTcInvAt` -/

private theorem sfb_weaken_R_a {InBound bud env oc lkenv v okV cfg Ψ fvSt H R1 R2 A F Δ lps k m}
    (hle : ∀ p, R2 p ≤ R1 p)
    (hm : SfUnifiedTcBodyAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H R1 A F Δ lps k m) :
    SfUnifiedTcBodyAt cfg Ψ fvSt H R2 A F Δ lps k m := by
  rcases hm with ⟨dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, hdisjA, hwfH, hndH, htc, hmpz, hmpzB, hcs0,
    hrc, hRlive, hcs, hfl, hcompat, hndV, hch, hLc, hLu, hlp, hng, hmem⟩
  let R_pin' : BitVec 64 → Nat := fun p => R_pin p + (R1 p - R2 p)
  have hsum :
      (fun p => (sfTcCachesMapRc cs p + R_pin' p + rcUnit ngPfx p) + rcFull cfg.R_env R2 p) =
      (fun p => (sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p) + rcFull cfg.R_env R1 p) := by
    funext p; dsimp only [R_pin', rcFull]; have := hle p; omega
  exact ⟨dyn, cs, R_pin', ngPfx, ngIdx, pfxNm, hdisjA, hwfH, hndH, htc, hmpz, hmpzB, hcs0,
    hsum ▸ hrc, hsum ▸ hRlive, sfUnifiedCachesWf_mono_Rpin (fun p => Nat.le_add_right _ _) hcs,
    hfl, hcompat, hndV, hch, hLc, hLu, hlp, hng, hmem⟩

private theorem sfb_repack_mono_a {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ fvSt H H' R' A F Δ lps k}
    {dyn : SfTcDyn} {cs : SfTcCaches} {R_pin : BitVec 64 → Nat}
    {ngPfx ngIdx : BitVec 64} {pfxNm : LkName} {m' : Mem 64}
    (hdisjA : ∀ p, cs.bufLive p = none ∨ A p = none)
    (hle : H ⊆_heap H') (hleRev : H' ⊆_heap H)
    (hwfH' : LkHeapWf H') (hndH' : LkHeapNoDanglingH H')
    (htc' : LkHeapTcWf cfg.base.M H') (hmpz' : UnivTcWhnfDeepWpBase.LkHeapMpzWf H')
    (hmpzB' : LkHeapMpzBoundWf H') (hcs0' : ∀ p o, H' p = some o → LkObjCsSzWf o)
    (hndH : LkHeapNoDanglingH H)
    (hRlive : ∀ p, rcSupp (fun q => (sfTcCachesMapRc cs q + R_pin q + rcUnit ngPfx q) +
      rcFull cfg.R_env R' q) p → LkLiveObjAtH H' p)
    (hR0live : ∀ p, rcSupp (fun q => (sfTcCachesMapRc cs q + R_pin q + rcUnit ngPfx q) +
      cfg.R_env q) p → LkLiveObjAtH H p)
    (hrc' : LkRcInv H' (fun p => (sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p) +
      rcFull cfg.R_env R' p))
    (hcs : SfUnifiedCachesWf InBound bud env oc lkenv lps v fvSt H R_pin cs)
    (hfl : dyn.fl.toNat ≤ k)
    (hcompat : SfCtxCompatCastB InBound bud env oc lkenv lps v fvSt Δ)
    (hndV : VLCtx.FVarsNodup Δ.entries)
    (hch : LiveVLCtxChainWfCastB InBound bud env oc lkenv lps v H dyn.head Δ.entries)
    (hLc : ∀ (Δ0 : VLCtx) p, LiveVLCtxChainWfCastB InBound bud env oc lkenv lps v H p Δ0.entries →
      SfCtxCompatCastB InBound bud env oc lkenv lps v fvSt Δ0)
    (hLu : ∀ (Δ0 : VLCtx) p1 p2,
      LiveVLCtxChainWfCastB InBound bud env oc lkenv lps v H p1 Δ0.entries →
      LiveVLCtxChainWfCastB InBound bud env oc lkenv lps v H p2 Δ0.entries → p1 = p2)
    (hlp : LiveLpsIn H dyn.lpP lps)
    (hng : LiveNameIn H ngPfx pfxNm)
    (hm' : (LkTwoZoneExtInv cfg.base.rt H' LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆
      lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool cfg.base.defSafety
        dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
        cfg.base.hooks cfg.base.natMax ⋆
      cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
      cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
      lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆
      cs.mem cfg.base.st ⋆
      cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
      lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
      SfUnifiedHooksMem cfg Ψ ⋆ F) m') :
    SfUnifiedTcBodyAt cfg Ψ fvSt H' R' A F Δ lps k m' := by
  have hcs' : SfUnifiedCachesWf InBound bud env oc lkenv lps v fvSt H' R_pin cs :=
    sfUnifiedCachesWf_mono_on hndH
      (fun p hp => hR0live p (by unfold rcSupp at hp ⊢; dsimp only at hp ⊢; omega))
      hle.to_on hcs
  have hch' : LiveVLCtxChainWfCastB InBound bud env oc lkenv lps v H' dyn.head Δ.entries :=
    liveVLCtxChainWfCastB_mono_on hle (heapClosed_true H) trivial hch
  have hLc' : ∀ (Δ0 : VLCtx) p,
      LiveVLCtxChainWfCastB InBound bud env oc lkenv lps v H' p Δ0.entries →
      SfCtxCompatCastB InBound bud env oc lkenv lps v fvSt Δ0 := fun Δ0 p h =>
    hLc Δ0 p (liveVLCtxChainWfCastB_mono_on hleRev (heapClosed_true H') trivial h)
  have hLu' : ∀ (Δ0 : VLCtx) p1 p2,
      LiveVLCtxChainWfCastB InBound bud env oc lkenv lps v H' p1 Δ0.entries →
      LiveVLCtxChainWfCastB InBound bud env oc lkenv lps v H' p2 Δ0.entries → p1 = p2 :=
    fun Δ0 p1 p2 h1 h2 =>
      hLu Δ0 p1 p2 (liveVLCtxChainWfCastB_mono_on hleRev (heapClosed_true H') trivial h1)
        (liveVLCtxChainWfCastB_mono_on hleRev (heapClosed_true H') trivial h2)
  have hlp' : LiveLpsIn H' dyn.lpP lps := liveLpsIn_mono hle hlp
  have hng' : LiveNameIn H' ngPfx pfxNm := liveNameIn_mono hle hng
  have hmEnv : (lkEnvLiveMemVerCov H' cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
      (LkTwoZoneExtInv cfg.base.rt H' LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆
       lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool
         cfg.base.defSafety dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1
         dyn.d2 dyn.dn cfg.base.hooks cfg.base.natMax ⋆
       cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
       cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
       lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆
       cs.mem cfg.base.st ⋆
       cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
       SfUnifiedHooksMem cfg Ψ ⋆ F)) m' :=
    sep_mono (fun _ hx => lkEnvLiveMemVerCov_mono_on hndH
      (fun p hp => hR0live p (by unfold rcSupp at hp ⊢; dsimp only at hp ⊢; omega)) hle.to_on hx)
      (by fperm hm')
  exact ⟨dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, hdisjA, hwfH', hndH', htc', hmpz', hmpzB', hcs0',
    hrc', hRlive, hcs', hfl, hcompat, hndV, hch', hLc', hLu', hlp', hng', by fperm hmEnv⟩

/-- Exact `lk_inc` on `SfUnifiedTcBodyAt` preserving BOTH `LkHeapExt` AND `cell64 (tc + 8#64) h`! -/
theorem sfu_lk_inc_pres_head {InBound bud env oc lkenv v okV cfg Ψ fvSt H R A F Δ lps k o m}
    {Q : Post []} {X : XPost}
    (hm : SfUnifiedTcBodyAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H R A F Δ lps k m)
    (ho : LkLiveObjAtH H o)
    (hQ : ∀ m', LkHeapExt H (H.incAtN o 1) →
      SfUnifiedTcBodyAt cfg Ψ fvSt (H.incAtN o 1) (rcAdd1 R o) A F Δ lps k m' →
      (∀ h, (∃ R0, (cell64 (cfg.base.tc + 8#64) h ⋆ R0) m) →
        ∃ R0', (cell64 (cfg.base.tc + 8#64) h ⋆ R0') m') → Q () m') :
    lkIncSpec (o, ()) m Q X := by
  have hsh0 : ∃ sh Rl, (cell64 (cfg.base.tc + 8#64) sh ⋆ Rl) m := by
    rcases hm with ⟨dyn, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem⟩
    unfold lkTypeCheckerMem lkLocalCtxMem at hmem; exact ⟨dyn.head, _, by fperm hmem⟩
  obtain ⟨sh0, Rl0, hmsh0⟩ := hsh0
  have hext := lkHeapExt_of_incAtN H o
  rcases hm with ⟨dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, hdisjA, hwfH, hndH, htc, hmpz, hmpzB, hcs0,
    hrc, hRlive, hcs, hfl, hcompat, hndV, hch, hLc, hLu, hlp, hng, hmem⟩
  have hshEq : sh0 = dyn.head :=
    Option.some.inj ((loadVal_cell64 hmsh0).symm.trans
      (loadVal_cell64 (by unfold lkTypeCheckerMem lkLocalCtxMem at hmem; fperm hmem)))
  have hle := lkHeapLe_of_incAtN H o 1
  have hleRev : H.incAtN o 1 ⊆_heap H := fun p op _ hp => by
    unfold LkHeapMap.incAtN at hp; cases ho' : H o with
    | none => rw [ho'] at hp; exact ⟨op, hp, rfl, rfl, rfl, rfl⟩
    | some oo =>
      rw [ho'] at hp; by_cases hpo : p = o
      · subst hpo; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hp; subst hp
        obtain ⟨_, hEq, _, ht, hoth, hcs⟩ := hle p oo trivial ho'
        simp only [LkHeapMap.incAtN, ho', LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hEq
        subst hEq; exact ⟨oo, ho', rfl, ht.symm, hoth.symm, hcs.symm⟩
      · simp only [LkHeapMap.insert, hpo, ↓reduceIte] at hp; exact ⟨op, hp, rfl, rfl, rfl, rfl⟩
  have hsum :
      (fun p => (sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p) +
        rcFull cfg.R_env (rcAdd1 R o) p) =
      rcAdd1 (fun p => (sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p) +
        rcFull cfg.R_env R p) o := by
    funext p; simp only [rcFull, rcAdd1]; omega
  have hup : ∀ q, LkLiveObjAtH H q → LkLiveObjAtH (H.incAtN o 1) q := fun q hq =>
    hq.elim Or.inl fun h1 => h1.elim (Or.inr ∘ Or.inl) fun ⟨oq, hoq⟩ =>
      let ⟨oq', hoq', _⟩ := hle q oq trivial hoq; Or.inr (Or.inr ⟨oq', hoq'⟩)
  have hRlive' : ∀ p, rcSupp (fun q => (sfTcCachesMapRc cs q + R_pin q + rcUnit ngPfx q) +
      rcFull cfg.R_env (rcAdd1 R o) q) p → LkLiveObjAtH (H.incAtN o 1) p := fun p hp => by
    rw [hsum] at hp; unfold rcSupp rcAdd1 at hp
    by_cases hpo : p = o
    · subst hpo; exact hup p ho
    · rw [ite_eq_right hpo, Nat.add_zero] at hp; exact hup p (hRlive p hp)
  have hwf' : LkHeapWf (H.incAtN o 1) := fun p x hx => by
    unfold LkHeapMap.incAtN at hx; cases ho' : H o with
    | none => rw [ho'] at hx; exact hwfH p x hx
    | some oo =>
      rw [ho'] at hx; by_cases hpo : p = o
      · subst hpo; exact hwfH p oo ho'
      · simp only [LkHeapMap.insert, hpo, ↓reduceIte] at hx; exact hwfH p x hx
  have hnd' : LkHeapNoDanglingH (H.incAtN o 1) := fun p x hx c hc => by
    unfold LkHeapMap.incAtN at hx; cases ho' : H o with
    | none => rw [ho'] at hx; exact hup c (hndH p x hx c hc)
    | some oo =>
      rw [ho'] at hx; by_cases hpo : p = o
      · subst hpo; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hx; subst hx
        exact hup c (hndH p oo ho' c hc)
      · simp only [LkHeapMap.insert, hpo, ↓reduceIte] at hx; exact hup c (hndH p x hx c hc)
  have hmpz' : UnivTcWhnfDeepWpBase.LkHeapMpzWf (H.incAtN o 1) := fun p x a s d ls c hx hp => by
    unfold LkHeapMap.incAtN at hx; cases ho' : H o with
    | none => rw [ho'] at hx; exact hmpz p x a s d ls c hx hp
    | some oo =>
      rw [ho'] at hx; by_cases hpo : p = o
      · subst hpo; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hx; subst hx
        exact hmpz p oo a s d ls c ho' hp
      · simp only [LkHeapMap.insert, hpo, ↓reduceIte] at hx; exact hmpz p x a s d ls c hx hp
  have hmpzB' : LkHeapMpzBoundWf (H.incAtN o 1) := fun p x a s d ls c hx hp => by
    unfold LkHeapMap.incAtN at hx; cases ho' : H o with
    | none => rw [ho'] at hx; exact hmpzB p x a s d ls c hx hp
    | some oo =>
      rw [ho'] at hx; by_cases hpo : p = o
      · subst hpo; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hx; subst hx
        exact hmpzB p oo a s d ls c ho' hp
      · simp only [LkHeapMap.insert, hpo, ↓reduceIte] at hx; exact hmpzB p x a s d ls c hx hp
  refine lkTwoZoneExt_inc_step (by fperm hmem) ho fun m' hm' => ?_
  have hInv' := sfb_repack_mono_a hdisjA hle hleRev hwf' hnd' (lkHeapTcWf_incAtN htc o 1)
    hmpz' hmpzB' (lkObjCsSzWf_incAtN hcs0 o 1) hndH hRlive'
    (fun q hq => hRlive q (by unfold rcSupp rcFull at *; dsimp only at *; omega))
    (hsum ▸ lkRcInv_inc hrc o) hcs hfl hcompat hndV hch hLc hLu hlp hng (by fperm hm')
  refine hQ m' hext hInv' fun h ⟨R0, hh⟩ => ?_
  have hEq : h = dyn.head :=
    Option.some.inj ((loadVal_cell64 hh).symm.trans (loadVal_cell64 hmsh0)) |>.trans hshEq
  rw [hEq]; unfold lkTypeCheckerMem lkLocalCtxMem at hm'; exact ⟨_, by fperm hm'⟩

/-- Refined `lk_tc_set_err` on `SfUnifiedTcBodyAt` returning exact `LkHeapExt H H'` (hence
`BorrowStepH S H H'`!) AND preserving `SfAssemblyHeapWf H` + `cell64 (tc + 8#64) h`! -/
theorem sfu_setErr_ext_spec {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ fvSt H R A F Δ lps k c e1 e2 nm m}
    {Q : Post []}
    (hm : SfUnifiedTcBodyAt cfg Ψ fvSt H R A F Δ lps k m) (hw : SfAssemblyHeapWf H)
    (he1 : LkLiveObjAtH H e1) (he2 : LkLiveObjAtH H e2) (hnm : LkLiveObjAtH H nm)
    (hQ : ∀ H' m', LkHeapExt H H' → SfAssemblyHeapWf H' →
      SfUnifiedTcBodyAt cfg Ψ fvSt H' R A F Δ lps k m' →
      (∀ h, (∃ R0, (cell64 (cfg.base.tc + 8#64) h ⋆ R0) m) →
        ∃ R0', (cell64 (cfg.base.tc + 8#64) h ⋆ R0') m') → Q () m') :
    lkTcSetErrSpec (cfg.base.tc, c, e1, e2, nm, ()) m Q (fun _ _ _ _ => False) := by
  have hdiagP : ∀ {Ha Ra ma},
      SfUnifiedTcBodyAt cfg Ψ fvSt Ha Ra A F Δ lps k ma →
      ∃ err pad d1 d2 dn Rd,
        (lkKernelDiagMem (cfg.base.tc + 72#64) err pad d1 d2 dn ⋆ Rd) ma ∧
        ∀ err' d1' d2' dn' mb,
          (lkKernelDiagMem (cfg.base.tc + 72#64) err' pad d1' d2' dn' ⋆ Rd) mb →
          SfUnifiedTcBodyAt cfg Ψ fvSt Ha Ra A F Δ lps k mb ∧
          (∀ h, (∃ R0, (cell64 (cfg.base.tc + 8#64) h ⋆ R0) ma) →
            ∃ R0', (cell64 (cfg.base.tc + 8#64) h ⋆ R0') mb) := by
    intro Ha Ra ma hma
    rcases hma with ⟨dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
      hfl, h11, h12, h13, h14, h15, h16, h17, hmem⟩
    refine ⟨dyn.err, dyn.pad, dyn.d1, dyn.d2, dyn.dn, _,
      by unfold lkTypeCheckerMem at hmem; fperm hmem,
      fun e' d1' d2' dn' mb hmb =>
        ⟨⟨{ dyn with err := e', d1 := d1', d2 := d2', dn := dn' },
          cs, R_pin, ngPfx, ngIdx, pfxNm, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hfl, h11,
          h12, h13, h14, h15, h16, h17, by unfold lkTypeCheckerMem; fperm hmb⟩,
         fun h ⟨R0, hh⟩ => ?_⟩⟩
    have hEq : h = dyn.head :=
      Option.some.inj ((loadVal_cell64 hh).symm.trans
        (loadVal_cell64 (by unfold lkTypeCheckerMem lkLocalCtxMem at hmem; fperm hmem)))
    rw [hEq]; unfold lkLocalCtxMem at hmb; exact ⟨_, by fperm hmb⟩
  have hslotP : ∀ {Ha Ra ma},
      SfUnifiedTcBodyAt cfg Ψ fvSt Ha Ra A F Δ lps k ma →
      (∃ old1 R1, (cell64 (cfg.base.tc + 80#64) old1 ⋆ R1) ma ∧
        ∀ v' mb, (cell64 (cfg.base.tc + 80#64) v' ⋆ R1) mb →
          SfUnifiedTcBodyAt cfg Ψ fvSt Ha Ra A F Δ lps k mb ∧
          (∀ h, (∃ R0, (cell64 (cfg.base.tc + 8#64) h ⋆ R0) ma) →
            ∃ R0', (cell64 (cfg.base.tc + 8#64) h ⋆ R0') mb)) ∧
      (∃ old2 R2, (cell64 (cfg.base.tc + 88#64) old2 ⋆ R2) ma ∧
        ∀ v' mb, (cell64 (cfg.base.tc + 88#64) v' ⋆ R2) mb →
          SfUnifiedTcBodyAt cfg Ψ fvSt Ha Ra A F Δ lps k mb ∧
          (∀ h, (∃ R0, (cell64 (cfg.base.tc + 8#64) h ⋆ R0) ma) →
            ∃ R0', (cell64 (cfg.base.tc + 8#64) h ⋆ R0') mb)) ∧
      (∃ old3 R3, (cell64 (cfg.base.tc + 96#64) old3 ⋆ R3) ma ∧
        ∀ v' mb, (cell64 (cfg.base.tc + 96#64) v' ⋆ R3) mb →
          SfUnifiedTcBodyAt cfg Ψ fvSt Ha Ra A F Δ lps k mb ∧
          (∀ h, (∃ R0, (cell64 (cfg.base.tc + 8#64) h ⋆ R0) ma) →
            ∃ R0', (cell64 (cfg.base.tc + 8#64) h ⋆ R0') mb)) := by
    intro Ha Ra ma hma
    obtain ⟨err, pad, d1, d2, dn, Rd, hdiag, hre⟩ := hdiagP hma
    have ha80 : cfg.base.tc + 72#64 + 8#64 = cfg.base.tc + 80#64 := by rw [BitVec.add_assoc]; rfl
    have ha88 : cfg.base.tc + 72#64 + 16#64 = cfg.base.tc + 88#64 := by rw [BitVec.add_assoc]; rfl
    have ha96 : cfg.base.tc + 72#64 + 24#64 = cfg.base.tc + 96#64 := by rw [BitVec.add_assoc]; rfl
    unfold lkKernelDiagMem at hdiag; rw [ha80, ha88, ha96] at hdiag
    refine ⟨⟨d1, _, by fperm hdiag, fun v' mb hmb => hre err v' d2 dn mb (by
        unfold lkKernelDiagMem; rw [ha80, ha88, ha96]; fperm hmb)⟩,
      ⟨d2, _, by fperm hdiag, fun v' mb hmb => hre err d1 v' dn mb (by
        unfold lkKernelDiagMem; rw [ha80, ha88, ha96]; fperm hmb)⟩,
      ⟨dn, _, by fperm hdiag, fun v' mb hmb => hre err d1 d2 v' mb (by
        unfold lkKernelDiagMem; rw [ha80, ha88, ha96]; fperm hmb)⟩⟩
  obtain ⟨curErr, curPad, curE1, curE2, curNm, Rd, hdiag, hre⟩ := hdiagP hm
  refine ⟨curErr, curPad, curE1, curE2, curNm, Rd, hdiag, ?_⟩
  by_cases herr : curErr ≠ 0#32
  · rw [ite_eq_left herr]; exact hQ H m (LkHeapExt.refl H) hw hm (fun _ h => h)
  · rw [ite_eq_right herr]; intro m1 hm1
    obtain ⟨hm1Inv, hhd1⟩ := hre c curE1 curE2 curNm m1 hm1
    have hliveUp : ∀ {Ha Hb : LkHeapMap} {x : BitVec 64},
        LkHeapExt Ha Hb → LkLiveObjAtH Ha x → LkLiveObjAtH Hb x := fun {Ha Hb x} he hx =>
      hx.elim Or.inl fun h1 => h1.elim (Or.inr ∘ Or.inl) fun ⟨ox, hox⟩ =>
        let ⟨ox', hox', _⟩ := he.1 x ox trivial hox; Or.inr (Or.inr ⟨ox', hox'⟩)
    have doNm : ∀ {Hb : LkHeapMap} {mb : Mem 64}, LkHeapExt H Hb → SfAssemblyHeapWf Hb →
        SfUnifiedTcBodyAt cfg Ψ fvSt Hb R A F Δ lps k mb →
        (∀ h, (∃ R0, (cell64 (cfg.base.tc + 8#64) h ⋆ R0) m) →
          ∃ R0', (cell64 (cfg.base.tc + 8#64) h ⋆ R0') mb) →
        (if nm ≠ 0#64 then
          lkIncSpec (nm, ()) mb
            (fun () m6 => ∃ oldN R6, (cell64 (cfg.base.tc + 96#64) oldN ⋆ R6) m6 ∧
              ∀ m7, (cell64 (cfg.base.tc + 96#64) nm ⋆ R6) m7 → Q () m7)
            (fun _ _ _ _ => False)
         else Q () mb) := fun {Hb mb} heB hwB hmB hhdB => by
      by_cases hnm0 : nm ≠ 0#64
      · rw [ite_eq_left hnm0]
        refine sfu_lk_inc_pres_head hmB (hliveUp heB hnm) fun m6 he6 hm6 hhd6 => ?_
        have hm6W := sfb_weaken_R_a (rc_le_add1 R nm) hm6
        obtain ⟨_, _, oldN, R6, h6, hupd6⟩ := hslotP hm6W
        exact ⟨oldN, R6, h6, fun m7 hm7 =>
          let ⟨hm7Inv, hhd7⟩ := hupd6 nm m7 hm7
          hQ _ m7 (heB.trans he6) (sfAssemblyHeapWf_incAtN hwB nm) hm7Inv
            fun h hh => hhd7 h (hhd6 h (hhdB h hh))⟩
      · rw [ite_eq_right hnm0]; exact hQ Hb mb heB hwB hmB hhdB
    have doE2 : ∀ {Ha : LkHeapMap} {ma : Mem 64}, LkHeapExt H Ha → SfAssemblyHeapWf Ha →
        SfUnifiedTcBodyAt cfg Ψ fvSt Ha R A F Δ lps k ma →
        (∀ h, (∃ R0, (cell64 (cfg.base.tc + 8#64) h ⋆ R0) m) →
          ∃ R0', (cell64 (cfg.base.tc + 8#64) h ⋆ R0') ma) →
        (if e2 ≠ 0#64 then
          lkIncSpec (e2, ()) ma
            (fun () m4 => ∃ old2 R4, (cell64 (cfg.base.tc + 88#64) old2 ⋆ R4) m4 ∧
              ∀ m5, (cell64 (cfg.base.tc + 88#64) e2 ⋆ R4) m5 →
                if nm ≠ 0#64 then
                  lkIncSpec (nm, ()) m5
                    (fun () m6 => ∃ oldN R6, (cell64 (cfg.base.tc + 96#64) oldN ⋆ R6) m6 ∧
                      ∀ m7, (cell64 (cfg.base.tc + 96#64) nm ⋆ R6) m7 → Q () m7)
                    (fun _ _ _ _ => False)
                else Q () m5)
            (fun _ _ _ _ => False)
         else if nm ≠ 0#64 then
          lkIncSpec (nm, ()) ma
            (fun () m4 => ∃ oldN R4, (cell64 (cfg.base.tc + 96#64) oldN ⋆ R4) m4 ∧
              ∀ m5, (cell64 (cfg.base.tc + 96#64) nm ⋆ R4) m5 → Q () m5)
            (fun _ _ _ _ => False)
         else Q () ma) := fun {Ha ma} heA hwA hmA hhdA => by
      by_cases he20 : e2 ≠ 0#64
      · rw [ite_eq_left he20]
        refine sfu_lk_inc_pres_head hmA (hliveUp heA he2) fun m4 he4 hm4 hhd4 => ?_
        have hm4W := sfb_weaken_R_a (rc_le_add1 R e2) hm4
        obtain ⟨_, ⟨old2, R4, h4, hupd4⟩, _⟩ := hslotP hm4W
        exact ⟨old2, R4, h4, fun m5 hm5 =>
          let ⟨hm5Inv, hhd5⟩ := hupd4 e2 m5 hm5
          doNm (heA.trans he4) (sfAssemblyHeapWf_incAtN hwA e2) hm5Inv
            fun h hh => hhd5 h (hhd4 h (hhdA h hh))⟩
      · rw [ite_eq_right he20]; exact doNm heA hwA hmA hhdA
    by_cases he10 : e1 ≠ 0#64
    · rw [ite_eq_left he10]
      refine sfu_lk_inc_pres_head hm1Inv he1 fun m2 he2' hm2 hhd2 => ?_
      have hm2W := sfb_weaken_R_a (rc_le_add1 R e1) hm2
      obtain ⟨⟨old1, R2, h2, hupd2⟩, _, _⟩ := hslotP hm2W
      exact ⟨old1, R2, h2, fun m3 hm3 =>
        let ⟨hm3Inv, hhd3⟩ := hupd2 e1 m3 hm3
        doE2 he2' (sfAssemblyHeapWf_incAtN hw e1) hm3Inv
          fun h hh => hhd3 h (hhd2 h (hhd1 h hh))⟩
    · rw [ite_eq_right he10]; exact doE2 (LkHeapExt.refl H) hw hm1Inv hhd1

end

/-! ## 4. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 SfAssemblyFrame
#assert_std3 sfAssemblyFrameOps
#assert_std3 sfEmbed4a
#assert_std3 SfAssemblyHeapWf
#assert_std3 sfAssemblyHeapWf_empty
#assert_std3 sfAssemblyHeapWf_of_sub
#assert_std3 sfAssemblyHeapWf_incAtN
#assert_std3 SfUnifiedTcBodyAt
#assert_std3 lkNameGenMem_to_region_a
#assert_std3 sfUnifiedTcBodyAt_to_sfUnifiedInvAt_empty
#assert_std3 SfUnifiedTcBodyAt.to_liveHeapInv
#assert_std3 SfUnifiedTcBodyAt.to_heapWf
#assert_std3 SfUnifiedTcBodyAt.to_noDangling
#assert_std3 SfAssemblyInvH
#assert_std3 sfAssemblyInvH_of_body
#assert_std3 sfAssemblyInvH_to_body
#assert_std3 sfAssemblyInvH_emptyFrame_iff_body
#assert_std3 sfAssemblyInvH_to_liveHeapInv
#assert_std3 sfAssemblyInvH_to_heapWf
#assert_std3 sfAssemblyInvH_to_noDangling
#assert_std3 sfAssemblyInvH_to_heapAssmWf
#assert_std3 sfAssemblyInvH_dropHeadPin
#assert_std3 sfAssemblyInvH_headPin_live
#assert_std3 sfAssemblyInvH_to_liveHeapBackedCastH
#assert_std3 sfAssemblyInvH_frame_sep
#assert_std3 sfAssemblyInvH_sep_P
#assert_std3 sfAssemblyInvH_expr_det
#assert_std3 sfAssemblyExtraFns
#assert_std3 sfAssemblyExtraSpecs
#assert_std3 sfAssemblyCoreMod
#assert_std3 sfAssemblyCoreCompiledEnv
#assert_std3 sfAssemblyCompiledEnv
#assert_std3 sfAssemblyExtEnv
#assert_std3 sfAssemblyCoreCompiledEnv_sound
#assert_std3 sfAssemblyCompiledEnv_sound
#assert_std3 sfAssemblyCore_lift_ext
#assert_std3 lkTcStateLiveCert_lift_ext
#assert_std3 lkTcStateFullCert_lift_ext
#assert_std3 sfAssemblyAlg_lift_ext
#assert_std3 sfUnified_lift_core
#assert_std3 lkTcStateFullCert_lift_core
#assert_std3 sfAssemblyCore_compiledCalleeEnv
#assert_std3 sfAssemblyCore_whnfRecCompiledSpecs
#assert_std3 SfAssemblyExtraCompiledSpecs
#assert_std3 sfAssemblyCore_extraCompiledSpecs
#assert_std3 sfu_lk_inc_pres_head
#assert_std3 sfu_setErr_ext_spec

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
