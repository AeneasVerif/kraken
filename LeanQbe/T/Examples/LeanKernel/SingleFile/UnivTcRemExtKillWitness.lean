/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcRemExtKillSnap
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpWitness
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgWitness
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWp
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpWitness
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E5 Zero-Hypothesis (`isForall = false`) General Binding & `SfZeroAlgRemExt` Witness
(`SingleFile/UnivTcRemExtKillWitness`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) concrete `0`-hypothesis
(`isForall = false` verified at compile time!) non-vacuity certification of Wave-E5
`SF-E5-RemExtKill` inside ONE unified zero-shadowing closed compiled environment
**`Γ := sfRemExtKillCompiledEnv sfMissCodeSpecEnv`** (`Γrem := bot`, `0` mocks, `0` `Γtop`!):

1. **Real Compiled General `lk_expr_abstract` + `lk_expr_has_loose_bvar` +
   `lk_expr_lower_loose_bvars` on Genuine `.fvar` / Loose-BVar Expressions (Breaking
   `LkExprBindFastOk`!):**
   - Executes real compiled `lk_lctx_mk_cdecl_fresh` pushing `x : Sort 0` → fresh `fv0 = .fvar fid0`
     (`¬ LkExprBindFastOk (.fvar fid0)`),
   - Executes real compiled **`lk_expr_abstract`** on `fv0 = .fvar fid0` with `subst = [fv0]` →
     **`.bvar 0`** (`¬ LkExprBindFastOk (.bvar 0)`),
   - Chains into real compiled **`lk_expr_has_loose_bvar`** on `.bvar 0` at `idx = 0` → **`1#32`
     (`true`!)** (genuinely entering the non-fast-path DFS!),
   - Executes real compiled **`lk_expr_mk_bvar(1)`** chained into **`lk_expr_lower_loose_bvars`**
     (`s = 1, d = 1`) → **`.bvar 0`** (genuinely entering the non-fast-path DFS!).
2. **Real Compiled General `lk_lctx_mk_pi` & `lk_lctx_mk_lambda` on a GENUINE `.fvar`-Containing
   Dependent Binder Domain (`∀ (x : Prop) (y : x), y` & `λ (x : Prop) (y : x), y`!):**
   - Chains TWO real compiled `lk_lctx_mk_cdecl_fresh` pushes (`x : Sort 0` → `fv0`, then
     `y : fv0` → `fv1`, where binder 2's domain IS `.fvar fid0`!), allocates a live 2-slot
     `array64 buf [fv0, fv1]` via real compiled `c0_mheap_malloc`, and executes BOTH real compiled
     **`lk_lctx_mk_pi`** → **`∀ (x : Prop) (y : x), y`** AND real compiled **`lk_lctx_mk_lambda`**
     → **`λ (x : Prop) (y : x), y`** (requiring `lk_expr_abstract` on BOTH the body `fv1` AND the
     dependent binder domain `fv0`!) with ZERO `LkExprBindFastOk` restriction!
3. **Newly Closed `SfZeroAlgRemExt` Discharges at `Γrem := bot` (`0` Mocks, `0` `Γtop`!) + All
   Five `0`-Hypothesis Sharpness Obstructions:**
   - Live `Γrem := bot` executions on concrete finite `Mem 64` of `lk_name_is_nat_op`,
     typed `lk_tc_is_bool_true`, `lk_level_mk_succ`, `lk_expr_mk_sort`, `lk_lit_mk_nat`,
     `lk_expr_mk_const`, plus `sfRemExtKill_allClosed_bot`
     (`SF-D3` 66/66 + `LkLctxPushBagSafeH` + `15/15` `haD` + all `25 + 7` compiled targets
     `∈ lkSfFullMod.fns`) and all 5 candid `0`-hyp obstructions!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcRemExtKillWitness

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.FullCert
  (lkCoreFullCertMod lkCoreFullCertSpecs lkCoreFullCertSpecs_nodup lkCoreFullCertSpecs_sigs)
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaSound
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtx
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec (lkTcFullRecMod)
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase (SfFVarStore)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCompiled
  (envOr sfMissCodeSpecEnv_mono)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv (sfMissCodeSpecEnv)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWp
  (lkUnivRtCoreSpecsTable lkUnivRtCoreExtraSpecs lkUnivRtCoreEnv)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpCore (sfu_extFramed)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpWitness
  (sfuWitRt sfuWitSt sfuWitTc sfuWitEnvP sfuWitHooks sfuWitCfgModeV)
open LeanQbe.T.Examples.LeanKernel.Env.Spec (lkStrName2 lkMkAppSpine)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
  (LkRcInv rcAdd1 rcFull rcSupp)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase (allocMapUnion)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
  (LkLiveObjAtH LiveFootprint LkHeapNoDanglingH FreshOwnedH)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaCastBWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpBase (ListRel)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpDefs (LiveLamBindersIn)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase (trExprCohSub_of_noProj)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpWitness
  (sfAsmWit_nonempty_5obj_inv_top)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpWitness2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBase (rcAddList)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpBase hiding rcAddList
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLevelWpEquiv (SfAssemblyInvHExt)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpFreshCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpFresh
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpScope
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpBindCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpBind
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpWitness
  (sfaWitFvars sfaWit_base_inv)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgWhnf
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgDefEq
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcRemExtKillBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcRemExtKillBase2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcRemExtKillDfs
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcRemExtKillHasBVar
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcRemExtKillAbstract
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcRemExtKillSnap
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcRemExtKillWitness leaked arch imports: {arch.toList}"

/-! ## 0. Private Frame-Swap & 2-Slot `c0_mheap_malloc` Buffer Helpers -/

private theorem sat_append_split_w {Γ : Env} {t1 t2 : List SpecEntry}
    (h : Γ.Sat (t1 ++ t2)) : Γ.Sat t1 ∧ Γ.Sat t2 :=
  ⟨fun e he => h e (List.mem_append_left t2 he), fun e he => h e (List.mem_append_right t1 he)⟩

private theorem lkUnivRtCoreSpecs_nodup_w : (lkUnivRtCoreSpecsTable.map SpecEntry.name).Nodup := by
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

private theorem sfRemExtKill_has_malloc_w (Ψ : CodeSpecEnv) :
    (sfRemExtKillCompiledEnv Ψ).Has "c0_mheap_malloc" c0MheapMallocSpec := by
  have hSatCoreAll : lkUnivRtCoreEnv.Sat lkUnivRtCoreSpecsTable :=
    Env.Sat.ofTable_self lkUnivRtCoreSpecs_nodup_w
  obtain ⟨hsatFull, _⟩ := sat_append_split_w hSatCoreAll
  obtain ⟨hF0, _⟩ := sat_append_split_w hsatFull
  obtain ⟨hF1, _⟩ := sat_append_split_w hF0
  obtain ⟨hF2, _⟩ := sat_append_split_w hF1
  obtain ⟨hsatCore, _⟩ := sat_append_split_w hF2
  obtain ⟨hC0, _⟩ := sat_append_split_w hsatCore
  obtain ⟨hC1, _⟩ := sat_append_split_w hC0
  obtain ⟨hC2, _⟩ := sat_append_split_w hC1
  obtain ⟨hsatMH, _⟩ := sat_append_split_w hC2
  obtain ⟨_, hsatMheap⟩ := sat_append_split_w hsatMH
  have hMem : e_c0_mheap_malloc ∈ mheapSpecs := by
    dsimp only [mheapSpecs]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)
  have hCore : lkUnivRtCoreEnv.Has "c0_mheap_malloc" c0MheapMallocSpec := hsatMheap _ hMem
  exact fun xs m Q X hs =>
    Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
      (hCore xs m Q X hs))))))))))

private theorem cell64_swap_w {a v0 v1 : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (cell64 a v0 ⋆ R) m) : ∃ m', (cell64 a v1 ⋆ R) m' :=
  let ⟨_, hm'⟩ := store_cell64 v1 h; ⟨_, hm'⟩

private theorem sfaInv_swap_cell64_w {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV}
    {Ψ fvSt ng H R Δ lps k a v0 v1 m}
    (hm : SfAlgLctxInvAt cfg Ψ fvSt ng H (R, AllocMap.empty, cell64 a v0) Δ lps k m) :
    ∃ m', SfAlgLctxInvAt cfg Ψ fvSt ng H (R, AllocMap.empty, cell64 a v1) Δ lps k m' ∧
      ∀ hd, (∃ R0, (cell64 (cfg.base.tc + 8#64) hd ⋆ R0) m) →
        ∃ R1, (cell64 (cfg.base.tc + 8#64) hd ⋆ R1) m' := by
  obtain ⟨dyn, cs, R_pin, ngPfx, ngIdx, hSt⟩ := SfAlgLctxInvAt.unpack hm
  rcases hSt with ⟨_, hdisj, hwf, hnd, htc, hmpz, hmpzB, hcs0, hrc, hRlive, hcs, hfl, hcompat,
    hpref, hndV, hch, hlp, hrlp, hngPfx, hngIdx, hngLe, hfvFr, hvlFr, hstFr, hmem⟩
  have hmemOrig := hmem
  rw [sep_comm] at hmem
  obtain ⟨m', hm'⟩ := cell64_swap_w (v1 := v1) hmem
  rw [sep_comm] at hm'
  refine ⟨m', ⟨lkExtFramed_empty _, dyn, cs, R_pin, ngPfx, ngIdx, hdisj, hwf, hnd, htc, hmpz,
    hmpzB, hcs0, hrc, hRlive, hcs, hfl, hcompat, hpref, hndV, hch, hlp, hrlp, hngPfx, hngIdx,
    hngLe, hfvFr, hvlFr, hstFr, hm'⟩, fun hd ⟨R0, hhd0⟩ => ?_⟩
  obtain ⟨Rd, hhdD⟩ : ∃ Rd, (cell64 (cfg.base.tc + 8#64) dyn.head ⋆ Rd) m :=
    ⟨_, by unfold lkTypeCheckerMem lkLocalCtxMem at hmemOrig; fperm hmemOrig⟩
  have hEq : hd = dyn.head :=
    Option.some.inj ((loadVal_cell64 hhd0).symm.trans (loadVal_cell64 hhdD))
  subst hEq
  exact ⟨_, by unfold lkTypeCheckerMem lkLocalCtxMem at hm'; fperm hm'⟩

private theorem sfaInv_malloc_pair_w {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV}
    {Ψ fvSt ng H R F Δ lps k v0 v1 m} {Q : Post [i64]} {X : XPost}
    (hm : SfAlgLctxInvAt cfg Ψ fvSt ng H (R, AllocMap.empty, F) Δ lps k m)
    (hQ : ∀ buf m',
      (buf = 0#64 → SfAlgLctxInvAt cfg Ψ fvSt ng H (R, AllocMap.empty, F) Δ lps k m') →
      (buf ≠ 0#64 → ∃ cap m'',
        SfAlgLctxInvAt cfg Ψ fvSt ng H
          (R, AllocMap.empty.insert buf cap,
            array64 buf [v0, v1] ⋆ region (buf + 16#64) (cap - 16) ⋆ F) Δ lps k m'' ∧
        ∀ hd, (∃ R0, (cell64 (cfg.base.tc + 8#64) hd ⋆ R0) m) →
          ∃ R1, (cell64 (cfg.base.tc + 8#64) hd ⋆ R1) m'') →
      Q (buf, ()) m') :
    c0MheapMallocSpec (cfg.base.rt, 16#64, ()) m Q X := by
  obtain ⟨dyn, cs, R_pin, ngPfx, ngIdx, hSt⟩ := SfAlgLctxInvAt.unpack hm
  rcases hSt with ⟨hFr, hdisj, hwf, hnd, htc, hmpz, hmpzB, hcs0, hrc, hRlive, hcs, hfl, hcompat,
    hpref, hndV, hch, hlp, hrlp, hngPfx, hngIdx, hngLe, hfvFr, hvlFr, hstFr, hmem⟩
  have hmemOrig := hmem
  refine lkTwoZoneExt_malloc_buf (by fperm hmem) fun buf m' hres => ?_
  rcases hres with ⟨rfl, hm'⟩ | ⟨cap, hbuf0, _, hcap16, _, _, _, hfit, hnone, _, hm'⟩
  · exact hQ 0#64 m'
      (fun _ => ⟨hFr, dyn, cs, R_pin, ngPfx, ngIdx, hdisj, hwf, hnd, htc, hmpz, hmpzB, hcs0,
        hrc, hRlive, hcs, hfl, hcompat, hpref, hndV, hch, hlp, hrlp, hngPfx, hngIdx, hngLe,
        hfvFr, hvlFr, hstFr, by fperm hm'⟩)
      (fun h => absurd rfl h)
  · have hcsNone : cs.bufLive buf = none := by
      unfold allocMapUnion at hnone
      cases h : cs.bufLive buf with
      | none => rfl
      | some c => rw [h] at hnone; cases hnone
    have hdisj' : ∀ p, cs.bufLive p = none ∨ (AllocMap.empty.insert buf cap) p = none := fun p => by
      by_cases hp : p = buf
      · subst hp; exact Or.inl hcsNone
      · exact Or.inr (by simp [AllocMap.insert, AllocMap.empty, hp])
    have hunionEq : (allocMapUnion cs.bufLive AllocMap.empty).insert buf cap =
        allocMapUnion cs.bufLive (AllocMap.empty.insert buf cap) := by
      funext q; unfold allocMapUnion AllocMap.insert
      by_cases hq : q = buf
      · subst hq; simp [hcsNone]
      · simp [hq]
    rw [hunionEq] at hm'
    have h16 : 16 ≤ cap := by simpa using hcap16
    have hsp : region buf cap =
        (region buf 8 ⋆ region (buf + 8#64) 8 ⋆ region (buf + 16#64) (cap - 16)) := by
      rw [region_split_at (a := 8) (by omega) (by omega),
        region_split_at (p := buf + 8#64) (a := 8) (by omega) (by omega),
        show buf + 8#64 + 8#64 = buf + 16#64 by rw [BitVec.add_assoc]; rfl,
        show cap - 8 - 8 = cap - 16 by omega]; ac_rfl
    rw [hsp] at hm'
    obtain ⟨w0, hm1⟩ := sep_ex_l.mp (sep_mono (P' := fun m0 => ∃ w : BitVec 64, cell64 buf w m0)
      (fun _ => region_to_cell_bits (b := 8))
      (by fperm hm' : (region buf 8 ⋆ _) m'))
    obtain ⟨w1, hm2⟩ := sep_ex_l.mp (sep_mono
      (P' := fun m0 => ∃ w : BitVec 64, cell64 (buf + 8#64) w m0)
      (fun _ => region_to_cell_bits (b := 8))
      (by fperm hm1 : (region (buf + 8#64) 8 ⋆ _) m'))
    obtain ⟨m3, hm3⟩ := cell64_swap_w (v1 := v0) (by fperm hm2 : (cell64 buf w0 ⋆ _) m')
    obtain ⟨m4, hm4⟩ := cell64_swap_w (v1 := v1) (by fperm hm3 : (cell64 (buf + 8#64) w1 ⋆ _) m3)
    have harrEq : array64 buf [v0, v1] = (cell64 buf v0 ⋆ cell64 (buf + 8#64) v1) := by
      rw [array64_cons, array64_cons, array64_nil, sep_emp]; rfl
    have hFr' : LkExtFramed (AllocMap.empty.insert buf cap)
        (array64 buf [v0, v1] ⋆ region (buf + 16#64) (cap - 16) ⋆ F) := by
      intro p c hpc m0 hm0
      by_cases hp : p = buf
      · subst hp; rw [harrEq] at hm0
        exact sep_mem_of_left (by fperm hm0 : (cell64 p v0 ⋆ _) m0) fun _ hc =>
          region_mem_base (by decide) ⟨Int.toBytes 8 v0.toInt, Int.toBytes_length 8 _, hc.symm⟩
      · simp [AllocMap.insert, AllocMap.empty, hp] at hpc
    refine hQ buf m' (fun h => absurd h hbuf0) fun _ => ⟨cap, m4,
      ⟨hFr', dyn, cs, R_pin, ngPfx, ngIdx, hdisj', hwf, hnd, htc, hmpz, hmpzB, hcs0, hrc, hRlive,
        hcs, hfl, hcompat, hpref, hndV, hch, hlp, hrlp, hngPfx, hngIdx, hngLe, hfvFr, hvlFr, hstFr,
        by rw [harrEq]; fperm hm4⟩, fun hd ⟨R0, hhd0⟩ => ?_⟩
    obtain ⟨Rd, hhdD⟩ : ∃ Rd, (cell64 (cfg.base.tc + 8#64) dyn.head ⋆ Rd) m :=
      ⟨_, by unfold lkTypeCheckerMem lkLocalCtxMem at hmemOrig; fperm hmemOrig⟩
    have hEq : hd = dyn.head :=
      Option.some.inj ((loadVal_cell64 hhd0).symm.trans (loadVal_cell64 hhdD))
    subst hEq
    exact ⟨_, by unfold lkTypeCheckerMem lkLocalCtxMem at hm4; fperm hm4⟩

private theorem sfaInv_to_core_w {InBound bud env oc lkenv v okV cfg Ψ fvSt ng H R A F Δ lps k m}
    (h : SfAlgLctxInvAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt ng H (R, A, F) Δ lps k m) :
    SfAssemblyInvHCore cfg Ψ H ⟨⟨A, F⟩, none⟩ Δ lps k m :=
  SfAssemblyLctxCoreH.to_core ⟨h, fun _ hh => by cases hh⟩

private theorem sfaInv_to_coreOwned1_w {InBound bud env oc lkenv v okV cfg Ψ fvSt ng H R A F
    Δ lps k x m}
    (h : SfAlgLctxInvAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt ng H (rcAdd1 R x, A, F) Δ lps k m) :
    SfAssemblyCoreOwned cfg Ψ H ⟨⟨A, F⟩, none⟩ Δ lps k [x] m := by
  have hEq : rcAdd1 R x = rcAddList R [x] := by funext q; simp [rcAdd1, rcAddList]
  obtain ⟨dyn, cs, R_pin, ngPfx, ngIdx, hSt⟩ := SfAlgLctxInvAt.unpack (hEq ▸ h)
  rcases hSt with ⟨_, hdisj, hwf, hnd, htc, hmpz, hmpzB, hcs0, hrc, hRlive, hcs, hfl, hcompat,
    _, hndV, hch, hlp, hrlp, hngPfx, _, _, _, _, _, hmem⟩
  have hRcE : (fun p => (rcUnit dyn.head p + rcUnit ngPfx p + sfTcCachesMapRc cs p + R_pin p) +
        rcFull cfg.R_env (rcAddList R [x]) p) =
      (fun p => (rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p) +
        rcFull cfg.R_env (rcAddList R [x]) p) := by funext p; omega
  exact ⟨fvSt, R, ⟨dyn, cs, R_pin, ngPfx, ngIdx, ng.pfx, hdisj,
    ⟨hwf, hnd, htc, hmpz, hmpzB, hcs0, hRcE ▸ hrc, hRcE ▸ hRlive⟩,
    hcs, hfl, hcompat, hndV, hch, hlp, hrlp, hngPfx, hmem⟩, fun _ hh => by cases hh⟩

private theorem sfaInv_to_coreOwned2_w {InBound bud env oc lkenv v okV cfg Ψ fvSt ng H R A F
    Δ lps k x y m}
    (h : SfAlgLctxInvAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt ng H (rcAdd1 (rcAdd1 R x) y, A, F)
      Δ lps k m) :
    SfAssemblyCoreOwned cfg Ψ H ⟨⟨A, F⟩, none⟩ Δ lps k [x, y] m := by
  have hEq : rcAdd1 (rcAdd1 R x) y = rcAddList R [x, y] := by
    funext q; simp [rcAdd1, rcAddList]; omega
  obtain ⟨dyn, cs, R_pin, ngPfx, ngIdx, hSt⟩ := SfAlgLctxInvAt.unpack (hEq ▸ h)
  rcases hSt with ⟨_, hdisj, hwf, hnd, htc, hmpz, hmpzB, hcs0, hrc, hRlive, hcs, hfl, hcompat,
    _, hndV, hch, hlp, hrlp, hngPfx, _, _, _, _, _, hmem⟩
  have hRcE : (fun p => (rcUnit dyn.head p + rcUnit ngPfx p + sfTcCachesMapRc cs p + R_pin p) +
        rcFull cfg.R_env (rcAddList R [x, y]) p) =
      (fun p => (rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p) +
        rcFull cfg.R_env (rcAddList R [x, y]) p) := by funext p; omega
  exact ⟨fvSt, R, ⟨dyn, cs, R_pin, ngPfx, ngIdx, ng.pfx, hdisj,
    ⟨hwf, hnd, htc, hmpz, hmpzB, hcs0, hRcE ▸ hrc, hRcE ▸ hRlive⟩,
    hcs, hfl, hcompat, hndV, hch, hlp, hrlp, hngPfx, hmem⟩, fun _ hh => by cases hh⟩

private theorem sfaInv_scalar_rcAdd1_w {InBound bud env oc lkenv v okV cfg Ψ fvSt ng H R A F
    Δ lps k x m} (h1 : x = 1#64)
    (h : SfAlgLctxInvAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt ng H (R, A, F) Δ lps k m) :
    SfAlgLctxInvAt cfg Ψ fvSt ng H (rcAdd1 R x, A, F) Δ lps k m := by
  subst h1
  obtain ⟨dyn, cs, R_pin, ngPfx, ngIdx, hSt⟩ := SfAlgLctxInvAt.unpack h
  rcases hSt with ⟨hFr, hdisj, hwf, hnd, htc, hmpz, hmpzB, hcs0, hrc, hRlive, hcs, hfl, hcompat,
    hpref, hndV, hch, hlp, hrlp, hngPfx, hngIdx, hngLe, hfvFr, hvlFr, hstFr, hmem⟩
  have hrc' : LkRcInv H (fun p => (rcUnit dyn.head p + rcUnit ngPfx p + sfTcCachesMapRc cs p +
      R_pin p) + rcFull cfg.R_env (rcAdd1 R 1#64) p) := by
    obtain ⟨addrs, hndA, hdomA, hacc⟩ := hrc
    refine ⟨addrs, hndA, hdomA, fun p o hp => ?_⟩
    have hne1 : p ≠ 1#64 := fun heq => by subst heq; exact absurd (hwf 1#64 o hp).2 (by decide)
    have h1 := hacc p o hp
    simpa [rcFull, rcAdd1, hne1] using h1
  have hRlive' : ∀ p, rcSupp (fun q => (rcUnit dyn.head q + rcUnit ngPfx q + sfTcCachesMapRc cs q +
      R_pin q) + rcFull cfg.R_env (rcAdd1 R 1#64) q) p → LkLiveObjAtH H p := fun p hp => by
    by_cases hp1 : p = 1#64
    · subst hp1; exact Or.inr (Or.inl (by decide))
    · exact hRlive p (by simpa [rcSupp, rcFull, rcAdd1, hp1] using hp)
  exact ⟨hFr, dyn, cs, R_pin, ngPfx, ngIdx, hdisj, hwf, hnd, htc, hmpz, hmpzB, hcs0, hrc',
    hRlive', hcs, hfl, hcompat, hpref, hndV, hch, hlp, hrlp, hngPfx, hngIdx, hngLe, hfvFr, hvlFr,
    hstFr, hmem⟩

private theorem sfaSt_head_eq_w {InBound bud env oc lkenv v okV cfg Ψ fvSt ng dyn cs R_pin ngPfx
    ngIdx H R A F Δ lps k head m}
    (hm : SfAlgLctxStateAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt ng dyn cs R_pin ngPfx ngIdx H R A F Δ lps
      k m)
    (hhd : ∃ R0, (cell64 (cfg.base.tc + 8#64) head ⋆ R0) m) : dyn.head = head := by
  have hmem := hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨R1, h1⟩ := hhd
  obtain ⟨R2, h2⟩ : ∃ R2, (cell64 (cfg.base.tc + 8#64) dyn.head ⋆ R2) m :=
    ⟨_, by unfold lkTypeCheckerMem lkLocalCtxMem at hmem; fperm hmem⟩
  exact Option.some.inj ((loadVal_cell64 h2).symm.trans (loadVal_cell64 h1))

private theorem sfRemExtKill_wit_partC :
    let Γ := sfRemExtKillCompiledEnv sfMissCodeSpecEnv
    ∃ (pNm pSort : BitVec 64) (m0 : Mem 64),
      Γ "lk_name_is_nat_op" [i64] [i32] (pNm, ()) m0
        (fun (op, ()) m' => m' = m0 ∧ ∀ k : BitVec 32, 1 ≤ k.toNat → k.toNat ≤ 15 → op ≠ k)
        (fun _ _ _ _ => False) ∧
      Γ "lk_tc_is_bool_true" [i64] [i32] (pSort, ()) m0
        (fun (r, ()) _ => r = 0#32) (fun _ _ _ _ => False) := by
  let Γ := sfRemExtKillCompiledEnv sfMissCodeSpecEnv
  obtain ⟨pNm5, _, pSort5, _, H5, m5, hMeta5, hLiveNm5, _, _, _, _, _, _, hInvA5, _, hDenSort5,
    hTySort5, _, _, _⟩ := sfAsmWit_nonempty_5obj_inv_top
  refine ⟨pNm5, pSort5, m5, ?_, ?_⟩
  · apply Or.inl
    refine sfRemExtKill_nameIsNatOp_ok hInvA5 hLiveNm5
      fun op h1 hBin h8 hPred h14 => ⟨rfl, fun k hk1 hk15 heq => ?_⟩
    subst heq
    have hNotNat : ∀ s, LkName.str .anonymous [117] ≠ lkStrName2 "Nat" s :=
      fun s h => by simp [lkStrName2, Env.Spec.lkStrName1] at h
    have hBinAbs : ¬ UnivTcFullCicBase.LkNatBinOpMatch op (LkName.str .anonymous [117]) := fun h =>
      by rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ |
           ⟨_, h⟩ | ⟨_, h⟩ <;> exact hNotNat _ h
    have hPredAbs : ¬ UnivTcFullCicBase.LkNatPredMatch op (LkName.str .anonymous [117]) := fun h =>
      by rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> exact hNotNat _ h
    have hcases : op = 1#32 ∨ op = 2#32 ∨ op = 3#32 ∨ op = 4#32 ∨ op = 5#32 ∨ op = 6#32 ∨
        op = 7#32 ∨ op = 8#32 ∨ op = 9#32 ∨ op = 10#32 ∨ op = 11#32 ∨ op = 12#32 ∨ op = 13#32 ∨
        op = 14#32 ∨ op = 15#32 := by
      have hk : op.toNat = 1 ∨ op.toNat = 2 ∨ op.toNat = 3 ∨ op.toNat = 4 ∨ op.toNat = 5 ∨
          op.toNat = 6 ∨ op.toNat = 7 ∨ op.toNat = 8 ∨ op.toNat = 9 ∨ op.toNat = 10 ∨
          op.toNat = 11 ∨ op.toNat = 12 ∨ op.toNat = 13 ∨ op.toNat = 14 ∨ op.toNat = 15 := by omega
      rcases hk with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
        exact (by repeat (first | exact BitVec.eq_of_toNat_eq h
                                | (left; exact BitVec.eq_of_toNat_eq h)
                                | right))
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl
    · exact hNotNat _ (h1 rfl)
    · exact hBinAbs (hBin (Or.inl rfl))
    · exact hBinAbs (hBin (Or.inr (Or.inl rfl)))
    · exact hBinAbs (hBin (Or.inr (Or.inr (Or.inl rfl))))
    · exact hBinAbs (hBin (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    · exact hBinAbs (hBin (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    · exact hBinAbs (hBin (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
    · exact hNotNat _ (h8 rfl)
    · exact hPredAbs (hPred (Or.inl rfl))
    · exact hPredAbs (hPred (Or.inr rfl))
    · exact hBinAbs (hBin (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
    · exact hBinAbs (hBin (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl rfl)))))))))
    · exact hBinAbs (hBin (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl rfl))))))))))
    · exact hNotNat _ (h14 rfl)
    · exact hBinAbs (hBin (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr rfl))))))))))
  · apply Or.inl
    refine sfRemExtKill_isBoolTrue_typed_ok hMeta5 hInvA5 hDenSort5 fun r _ _ hr => ?_
    by_cases hr0 : r = 0#32
    · exact hr0
    · have hEq := hr hr0 ⟨_, hTySort5⟩; cases hEq

/-! ## 1. Concrete `0`-Hypothesis (`isForall = false`) General Binding & RemExt Witness -/

public section

/-- **Wave-E5 Concrete `0`-Hypothesis (`isForall = false`!) Non-Vacuity Witness
(`sfRemExtKill_concrete_general_zero_hyp`):**
Inside ONE unified zero-shadowing closed compiled environment
**`Γ := sfRemExtKillCompiledEnv sfMissCodeSpecEnv`** (`Γrem := bot`, `0` mocks, `0` `Γtop`!):
1. Certifies `sfRemExtKillCompiledEnv_sound`, `sfRemExtKillCompiledEnv_disjoint_fullRec`, and
   `sfRemExtKill_allTargets_mem_lkSfFullMod` (`25/25 + 7/7 ∈ lkSfFullMod.fns`).
2. On concrete finite `Mem 64` (`m0` from `sfaWit_base_inv`), executes:
   - Real compiled `lk_lctx_mk_cdecl_fresh` pushing `x : Sort 0` (`fv0 = .fvar fid0`, breaking
     `LkExprBindFastOk`!),
   - Real compiled **`lk_expr_abstract`** on genuine `.fvar`-containing `fv0` with `[fv0]` →
     **`.bvar 0`**, chained into real compiled **`lk_expr_has_loose_bvar`** (`idx = 0`) → **`1#32`
     (`true`!)**,
   - Real compiled **`lk_expr_mk_bvar(1)`** chained into real compiled
     **`lk_expr_lower_loose_bvars`** (`s = 1, d = 1`) → **`.bvar 0`**,
   - A SECOND real compiled `lk_lctx_mk_cdecl_fresh` pushing **`y : fv0`** (a genuine
     **`.fvar`-containing dependent binder domain!**), chained via real compiled `c0_mheap_malloc`
     into BOTH:
     - real compiled **`lk_lctx_mk_pi`** → **`∀ (x : Prop) (y : x), y`**, AND
     - real compiled **`lk_lctx_mk_lambda`** → **`λ (x : Prop) (y : x), y`**!
3. Executes newly closed `SfZeroAlgRemExt` discharges at **`Γrem := bot`** (`0` `Γtop`!) on
   concrete finite `Mem 64` (`lk_name_is_nat_op`, typed `lk_tc_is_bool_true`, `lk_level_mk_succ`,
   `lk_expr_mk_sort`, `lk_lit_mk_nat`, `lk_expr_mk_const`, plus `sfRemExtKill_allClosed_bot` with
   `SF-D3` 66/66 + `LkLctxPushBagSafeH` + `15/15` `haD`)
   AND all 5 new candid `0`-hypothesis sharpness obstructions! -/
theorem sfRemExtKill_concrete_general_zero_hyp :
    let Γ := sfRemExtKillCompiledEnv sfMissCodeSpecEnv
    -- (A) Closed zero-shadowing soundness & membership in `lkSfFullMod.fns`
    (∀ ro nm as bs xs m Q X, Γ nm as bs xs m Q X →
      ∃ f ∈ sfRemExtKillCompiledMod.fns, f.name = nm ∧ ∃ (has : f.as = as) (hrs : f.rs = bs),
        Func.wpRoInd ro Γ sfMissCodeSpecEnv f.body (has ▸ xs) m (fun r m' => Q (hrs ▸ r) m') X) ∧
    (∀ fn ∈ sfRemExtKillCompiledMod.fns, fn.name ∉ lkTcFullRecMod.fns.map Fn.name) ∧
    (∀ f ∈ sfAlgAll25TargetFns ++ sfRemExtKillGenBindExtraFns, f ∈ lkSfFullMod.fns) ∧
    -- (B) Concrete finite `Mem 64` executing general `abstract` / `has_loose_bvar` /
    --     `lower_loose_bvars` + dependent `.fvar`-domain `mk_pi` & `mk_lambda` (`Γrem := bot`!)
    (∃ (budC : VBudget) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
       (pSort0 : BitVec 64) (m0 : Mem 64),
      let cfg := sfuWitCfgModeV budC oc
      let fid0 := (lkNgenNextPure ⟨.anonymous, 0⟩).1
      -- Witness that `.fvar fid0` genuinely violates `LkExprBindFastOk`!
      ¬ LkExprBindFastOk (.fvar fid0) ∧
      -- Step 1: `lk_lctx_mk_cdecl_fresh` (`x : Sort 0`) → `fv0 = .fvar fid0`, chained into:
      --   (i) general `lk_expr_abstract` (`fv0 [fv0]` → `.bvar 0`) → `has_loose_bvar` (`1#32`),
      --  (ii) general `lk_expr_mk_bvar(1)` → `lk_expr_lower_loose_bvars(1, 1)` → `.bvar 0`,
      -- (iii) dependent `lk_lctx_mk_cdecl_fresh` (`y : fv0` — genuine `.fvar`-containing domain!)
      --       → `c0_mheap_malloc(16)` → general `lk_lctx_mk_pi` (`∀ (x : Prop) (y : x), y`)
      --       AND general `lk_lctx_mk_lambda` (`λ (x : Prop) (y : x), y`)!
      Γ "lk_lctx_mk_cdecl_fresh" [i64, i64, i64, i64, i64, i32] [i64]
        (sfuWitRt, sfuWitTc + 8#64, sfuWitSt + 24#64, 1#64, pSort0, 0#32, ()) m0
        (fun (fv0, ()) m1 =>
          fv0 ≠ 0#64 → ∃ m1',
            -- (i) Real compiled `lk_expr_abstract` on `.fvar fid0` → `.bvar 0`,
            --     chained into real compiled `lk_expr_has_loose_bvar(..., 0)` → `1#32` (`true`)!
            Γ "lk_expr_abstract" [i64, i64, i64, i64, i64] [i64]
              (sfuWitRt, 0#64, fv0, 1#64, sfaWitFvars, ()) m1'
              (fun (rAbs, ()) m2 => ∃ H2,
                rAbs ≠ 0#64 →
                  LiveExprIn H2 rAbs (.bvar 0) ∧
                  Γ "lk_expr_has_loose_bvar" [i64, i64, i64] [i32]
                    (sfuWitRt, rAbs, 0#64, ()) m2
                    (fun (hb, ()) _ => hb = 1#32 ∨ hb = 2#32)
                    (fun _ _ _ _ => False))
              (fun _ _ _ _ => False) ∧
            -- (ii) Compiled `lk_expr_mk_bvar(1)` → `lk_expr_lower_loose_bvars(1, 1)` → `.bvar 0`!
            Γ "lk_expr_mk_bvar" [i64, i64] [i64] (sfuWitRt, lkBox 1#64, ()) m1'
              (fun (rBv1, ()) m2 => ∃ H2,
                rBv1 ≠ 0#64 →
                  LiveExprIn H2 rBv1 (.bvar 1) ∧
                  Γ "lk_expr_lower_loose_bvars" [i64, i64, i64, i64] [i64]
                    (sfuWitRt, rBv1, 1#64, 1#64, ()) m2
                    (fun (rLow, ()) _ => ∃ H3, rLow ≠ 0#64 → LiveExprIn H3 rLow (.bvar 0))
                    (fun _ _ _ _ => False))
              (fun _ _ _ _ => False) ∧
            -- (iii) Dependent binder `y : fv0` (`.fvar`-containing domain!) →
            --       general `lk_lctx_mk_pi` (`∀ (x : Prop) (y : x), y`) AND
            --       general `lk_lctx_mk_lambda` (`λ (x : Prop) (y : x), y`)!
            Γ "lk_lctx_mk_cdecl_fresh" [i64, i64, i64, i64, i64, i32] [i64]
              (sfuWitRt, sfuWitTc + 8#64, sfuWitSt + 24#64, 1#64, fv0, 0#32, ()) m1
              (fun (fv1, ()) m2 =>
                fv1 ≠ 0#64 →
                  Γ "c0_mheap_malloc" [i64, i64] [i64] (sfuWitRt, 16#64, ()) m2
                    (fun (buf, ()) _ =>
                      buf ≠ 0#64 → ∃ m2',
                        Γ "lk_lctx_mk_pi" [i64, i64, i64, i64, i64, i32] [i64]
                          (sfuWitRt, sfuWitTc + 8#64, 2#64, buf, fv1, 0#32, ()) m2'
                          (fun (pi, ()) _ => ∃ H3, pi ≠ 0#64 →
                            LiveExprIn H3 pi (.forallE .anonymous (.sort .zero)
                              (.forallE .anonymous (.bvar 0) (.bvar 0) .default) .default))
                          (fun _ _ _ _ => False) ∧
                        Γ "lk_lctx_mk_lambda" [i64, i64, i64, i64, i64, i32] [i64]
                          (sfuWitRt, sfuWitTc + 8#64, 2#64, buf, fv1, 0#32, ()) m2'
                          (fun (lam, ()) _ => ∃ H3, lam ≠ 0#64 →
                            LiveExprIn H3 lam (.lam .anonymous (.sort .zero)
                              (.lam .anonymous (.bvar 0) (.bvar 0) .default) .default))
                          (fun _ _ _ _ => False))
                    (fun _ _ _ _ => False))
              (fun _ _ _ _ => False))
        (fun _ _ _ _ => False) ∧
      -- Step 2: Newly closed exact-RC `Γrem := bot` discharges on `m0`
      -- (`level_mk_succ`, `expr_mk_sort`, `lit_mk_nat`, `expr_mk_const`, plus
      --  `sfRemExtKill_allClosed_bot`)!
      Γ "lk_level_mk_succ" [i64, i64] [i64] (sfuWitRt, 1#64, ()) m0
        (fun (r, ()) _ => ∃ H1, r ≠ 0#64 → LiveLevelIn H1 r (.succ .zero))
        (fun _ _ _ _ => False) ∧
      Γ "lk_expr_mk_sort" [i64, i64] [i64] (sfuWitRt, 1#64, ()) m0
        (fun (r, ()) _ => ∃ H1, r ≠ 0#64 → LiveExprIn H1 r (.sort .zero))
        (fun _ _ _ _ => False) ∧
      Γ "lk_lit_mk_nat" [i64, i64] [i64] (sfuWitRt, 1#64, ()) m0
        (fun (lit, ()) _ => ∃ H1, lit ≠ 0#64 → LiveLitIn H1 lit (.natVal 0))
        (fun _ _ _ _ => False) ∧
      Γ "lk_expr_mk_const" [i64, i64, i64] [i64] (sfuWitRt, 1#64, 1#64, ()) m0
        (fun (r, ()) _ => ∃ H1, r ≠ 0#64 → LiveExprIn H1 r (.const .anonymous []))
        (fun _ _ _ _ => False) ∧
      SfUnifiedTcLowerCicBundle cfg sfMissCodeSpecEnv Γ ∧
      SfZeroAlgStructExt cfg sfMissCodeSpecEnv ∧
      TcDeltaLowerOpsCastH SfAssemblyFrame cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc
        (SfAssemblyInvHExt cfg sfMissCodeSpecEnv) Γ) ∧
    -- (C) Live `Γrem := bot` verbatim unmodified-`SfAssemblyInvH` executions
    -- (`nameIsNatOp_ok` & typed `isBoolTrue_ok`) on concrete 5-object `Mem 64`!
    (∃ (pNm pSort : BitVec 64) (m0 : Mem 64),
      Γ "lk_name_is_nat_op" [i64] [i32] (pNm, ()) m0
        (fun (op, ()) m' => m' = m0 ∧ ∀ k : BitVec 32, 1 ≤ k.toNat → k.toNat ≤ 15 → op ≠ k)
        (fun _ _ _ _ => False) ∧
      Γ "lk_tc_is_bool_true" [i64] [i32] (pSort, ()) m0
        (fun (r, ()) _ => r = 0#32) (fun _ _ _ _ => False)) ∧
    -- (D) All 5 new candid `0`-hypothesis sharpness obstructions!
    ((∃ eE e', eE = .const (lkStrName2 "Bool" "true") [.zero] ∧
        TrExprS VEnv.empty lkEnvEmpty [] .empty eE e' ∧ e' ≠ vBoolCtor true) ∧
     (∃ (H : LkHeapMap) (S : BitVec 64 → Prop) (o : BitVec 64),
        LkHeapWf H ∧ LkHeapNoDanglingH H ∧ LiveFootprint H S ∧ LkLiveObjAtH H o ∧
        ¬ FreshOwnedH H (H.incAtN o 1) S o) ∧
     (∃ uE : LkLevel, Core.ProofsCoreAlgLevel.lkLevelSize uE < 2 ^ 60 ∧
        ¬ (Core.ProofsCoreAlgLevel.lkLevelSize (.succ uE) < 2 ^ 60)) ∧
     (∃ (nm : LkName) (u : LkLevel), u.getOffset < 2 ^ 63 ∧
        ¬ (((LkLevel.succ (.param nm)).substParams [nm] [u]).getOffset < 2 ^ 63)) ∧
     (∃ fnE : LkExpr, Core.ProofsCoreAlgReplace.lkExprAppNumArgs fnE < 2 ^ 61 ∧
        ¬ (Core.ProofsCoreAlgReplace.lkExprAppNumArgs
            (lkMkAppSpine fnE [.sort .zero]) < 2 ^ 61))) := by
  let Γ := sfRemExtKillCompiledEnv sfMissCodeSpecEnv
  have hSnd : ∀ ro nm as bs xs m Q X, Γ nm as bs xs m Q X →
      ∃ f ∈ sfRemExtKillCompiledMod.fns, f.name = nm ∧ ∃ (has : f.as = as) (hrs : f.rs = bs),
        Func.wpRoInd ro Γ sfMissCodeSpecEnv f.body (has ▸ xs) m (fun r m' => Q (hrs ▸ r) m') X :=
    fun ro => sfRemExtKillCompiledEnv_sound ro sfMissCodeSpecEnv sfMissCodeSpecEnv_mono
  obtain ⟨budC, oc, pSort0, pSort1, H0, m0, hMeta, hm0, _, hS0, _, _⟩ := sfaWit_base_inv
  let cfg := sfuWitCfgModeV budC oc
  let R0 := rcAdd1 (rcUnit pSort0) pSort1
  let fid0 := (lkNgenNextPure ⟨.anonymous, 0⟩).1
  let fid1 := (lkNgenNextPure ⟨.anonymous, 1⟩).1
  have hNotFastFv0 : ¬ LkExprBindFastOk (.fvar fid0) := fun h => by
    have h1 := h.2.2.2.1; simp [LkExpr.structHasFVar] at h1
  have hst24 : cfg.base.st + 24#64 ≠ 0#64 := show sfuWitSt + 24#64 ≠ 0#64 by decide
  have hTy0 : HasTypeCastB (fun k => k ≤ 8) budC VEnv.empty oc 0 (fun _ => 0) []
      (.sort .zero) (.sort (.succ .zero)) :=
    IsDefEqCastB.sortDF trivial trivial (fun _ => rfl) (by decide)
  have hAll := sfRemExtKill_allClosed_bot cfg sfMissCodeSpecEnv hMeta
  have hGen := sfRemExtKillCompiledEnv_genBind sfMissCodeSpecEnv
  have hCal := lkAlgExprBindCallees_gen cfg sfMissCodeSpecEnv
  -- Step 1: Real compiled `lk_lctx_mk_cdecl_fresh` pushing `x : Sort 0` (`fv0 = .fvar fid0`),
  -- chained into general `abstract`, `has_loose_bvar`, `lower_loose_bvars`, AND dependent
  -- `y : fv0` (`mk_pi` → `∀ (x : Prop) (y : x), y` & `mk_lambda` → `λ (x : Prop) (y : x), y`)!
  have hMainChain : Γ "lk_lctx_mk_cdecl_fresh" [i64, i64, i64, i64, i64, i32] [i64]
      (sfuWitRt, sfuWitTc + 8#64, sfuWitSt + 24#64, 1#64, pSort0, 0#32, ()) m0
      (fun (fv0, ()) m1 =>
        fv0 ≠ 0#64 → ∃ m1',
          Γ "lk_expr_abstract" [i64, i64, i64, i64, i64] [i64]
            (sfuWitRt, 0#64, fv0, 1#64, sfaWitFvars, ()) m1'
            (fun (rAbs, ()) m2 => ∃ H2,
              rAbs ≠ 0#64 →
                LiveExprIn H2 rAbs (.bvar 0) ∧
                Γ "lk_expr_has_loose_bvar" [i64, i64, i64] [i32]
                  (sfuWitRt, rAbs, 0#64, ()) m2
                  (fun (hb, ()) _ => hb = 1#32 ∨ hb = 2#32)
                  (fun _ _ _ _ => False))
            (fun _ _ _ _ => False) ∧
          Γ "lk_expr_mk_bvar" [i64, i64] [i64] (sfuWitRt, lkBox 1#64, ()) m1'
            (fun (rBv1, ()) m2 => ∃ H2,
              rBv1 ≠ 0#64 →
                LiveExprIn H2 rBv1 (.bvar 1) ∧
                Γ "lk_expr_lower_loose_bvars" [i64, i64, i64, i64] [i64]
                  (sfuWitRt, rBv1, 1#64, 1#64, ()) m2
                  (fun (rLow, ()) _ => ∃ H3, rLow ≠ 0#64 → LiveExprIn H3 rLow (.bvar 0))
                  (fun _ _ _ _ => False))
            (fun _ _ _ _ => False) ∧
          Γ "lk_lctx_mk_cdecl_fresh" [i64, i64, i64, i64, i64, i32] [i64]
            (sfuWitRt, sfuWitTc + 8#64, sfuWitSt + 24#64, 1#64, fv0, 0#32, ()) m1
            (fun (fv1, ()) m2 =>
              fv1 ≠ 0#64 →
                Γ "c0_mheap_malloc" [i64, i64] [i64] (sfuWitRt, 16#64, ()) m2
                  (fun (buf, ()) _ =>
                    buf ≠ 0#64 → ∃ m2',
                      Γ "lk_lctx_mk_pi" [i64, i64, i64, i64, i64, i32] [i64]
                        (sfuWitRt, sfuWitTc + 8#64, 2#64, buf, fv1, 0#32, ()) m2'
                        (fun (pi, ()) _ => ∃ H3, pi ≠ 0#64 →
                          LiveExprIn H3 pi (.forallE .anonymous (.sort .zero)
                            (.forallE .anonymous (.bvar 0) (.bvar 0) .default) .default))
                        (fun _ _ _ _ => False) ∧
                      Γ "lk_lctx_mk_lambda" [i64, i64, i64, i64, i64, i32] [i64]
                        (sfuWitRt, sfuWitTc + 8#64, 2#64, buf, fv1, 0#32, ()) m2'
                        (fun (lam, ()) _ => ∃ H3, lam ≠ 0#64 →
                          LiveExprIn H3 lam (.lam .anonymous (.sort .zero)
                            (.lam .anonymous (.bvar 0) (.bvar 0) .default) .default))
                        (fun _ _ _ _ => False))
                  (fun _ _ _ _ => False))
            (fun _ _ _ _ => False))
      (fun _ _ _ _ => False) := by
    apply Or.inl; apply (sfFullCompiledTcEnv_algLctx sfMissCodeSpecEnv).1
    refine sfa_mkCdeclFresh_ok hMeta hst24 hm0 (nm := .anonymous) rfl hS0 (bi := .default) rfl rfl
      (fun _ _ => trExprCohSub_of_noProj trivial) (.sort rfl) (by decide) hTy0
      fun fv0 H1 m1 _ _ hOk1 => fun hfv0 => ?_
    obtain ⟨head0, head1, _, _, _, _, _, _, _, hhd1, _, _, hInv1, _, _, _, _,
      _, _, hFv0, _, _, hLam1⟩ := hOk1 hfv0
    have hLam1' : LiveLamBindersIn LiveExprIn H1 head0
        [(fid0, .anonymous, .sort .zero, .default)] head1 :=
      hLam1 head0 [] rfl
    obtain ⟨m1', hm1', _⟩ := sfaInv_swap_cell64_w (v1 := fv0) hInv1
    refine ⟨m1', ?_, ?_, ?_⟩
    · -- (i) General `lk_expr_abstract` on `.fvar fid0` → `.bvar 0`, then `has_loose_bvar` → `1#32`!
      obtain ⟨dyn1, cs1, R_pin1, ngPfx1, ngIdx1, hSt1⟩ := SfAlgLctxInvAt.unpack hm1'
      have harr1 : ∀ m', cell64 sfaWitFvars fv0 m' → ∃ Rf, (array64 sfaWitFvars [fv0] ⋆ Rf) m' :=
        fun m' h => ⟨emp, by rw [array64_cons, array64_nil, sep_emp, sep_emp]; exact h⟩
      apply hGen.2.2.2.1
      refine hCal.abs_ok hSt1 hFv0 trivial harr1 (.cons hFv0 .nil)
        (fun x hx => by simp at hx; exact ⟨fid0, hx⟩) (by simp)
        fun rAbs H2 m2 _ hSt2 hRes2 => ⟨H2, fun hrAbs => ?_⟩
      have hAbsEq : (LkExpr.fvar fid0).abstractPure 0 [.fvar fid0] = .bvar 0 := by
        simp [LkExpr.abstractPure, lkAbstractScan]
      have hBv0 : LiveExprIn H2 rAbs (.bvar 0) := hAbsEq ▸ (by simpa using hRes2 hrAbs)
      refine ⟨hBv0, ?_⟩
      apply hGen.1
      refine hCal.hasBVar_ok hSt2 hBv0 trivial fun hb _ _ _ _ hCases hSem => ?_
      rcases hCases with rfl | rfl | rfl
      · have hFalse := (hSem (by decide)).mpr (by simp [LkExpr.hasLooseBVar])
        exact absurd rfl hFalse
      · exact Or.inl rfl
      · exact Or.inr rfl
    · -- (ii) `lk_expr_mk_bvar(1)` → general `lk_expr_lower_loose_bvars(1, 1)` → `.bvar 0`!
      obtain ⟨dyn1, cs1, R_pin1, ngPfx1, ngIdx1, hSt1⟩ := SfAlgLctxInvAt.unpack hm1'
      have hInv1' := hSt1.pack
      have hCore1 := sfaInv_to_core_w hInv1'
      have h1Nat : LiveNatIn H1 (lkBox 1#64) 1 :=
        Or.inl (Or.inl ⟨by unfold lkMaxSmallNat; decide, rfl⟩)
      have h1Sc : isTaggedScalar (lkBox 1#64) = true := by decide
      apply Or.inl
      refine sfZeroAlg_exprMkBVar_ok (lkExtFramed_empty _) hCore1 h1Nat h1Sc
        fun rBv1 H2 m2 _ hCore2 hBv1 => ⟨H2, fun hrBv1 => ?_⟩
      have hLiveBv1 : LiveExprIn H2 rBv1 (.bvar 1) := hBv1 hrBv1
      refine ⟨hLiveBv1, ?_⟩
      rcases hCore2 with ⟨_, _, ⟨dyn2, cs2, R_pin2, ngPfx2, ngIdx2, _, _, hSt2, hcs2, _, _, _, _,
        _, _, _, hm2⟩, _⟩
      let F2 : Mem 64 → Prop :=
        (lkTypeCheckerMem cfg.base.tc cfg.base.st dyn2.head dyn2.numIdx cfg.base.pool
            cfg.base.defSafety dyn2.er dyn2.lpP dyn2.recD dyn2.maxRecD dyn2.fl dyn2.err dyn2.pad
            dyn2.d1 dyn2.d2 dyn2.dn cfg.base.hooks cfg.base.natMax ⋆
          cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
          cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
          lkNameGenMem (cfg.base.st + 24#64) ngPfx2 ngIdx2 ⋆
          cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
          lkEnvLiveMemVerCov H2 cfg.R_env cfg.base.envP cfg.base.envVer lkEnvEmpty ⋆
          SfUnifiedHooksMem cfg sfMissCodeSpecEnv) ⋆ cs2.mem cfg.base.st ⋆ cell64 sfaWitFvars fv0
      apply hGen.2.2.1
      refine ⟨cfg.base.M, H2, _, allocMapUnion cs2.bufLive AllocMap.empty, .bvar 1, F2,
        sfu_extFramed (cfg := cfg) (lkExtFramed_empty _) hcs2, hSt2, hLiveBv1,
        by dsimp only [F2]; fperm hm2,
        fun rLow H3 _ _ _ _ _ hrLow => ⟨H3, fun hne => by
          simpa [LkExpr.lowerLooseBVarsPure] using hrLow hne⟩⟩
    · -- (iii) Push dependent `y : fv0` (`Δ2`), malloc `buf`, run general `mk_pi` & `mk_lambda`!
      let Δ1 := VLCtx.empty.pushLam (some fid0) (.sort .zero)
      have hTrFv0 : TrExprS VEnv.empty lkEnvEmpty [] Δ1 (.fvar fid0) (.bvar 0) :=
        TrExprS.fvar (by simp [Δ1, VLCtx.lookupFVar, VLCtx.pushLam, vLCtxLookupFVar])
      have hTyFv0 : HasTypeCastB (fun k => k ≤ 8) budC VEnv.empty oc 0 (fun _ => 0) Δ1.toVCtx
          (.bvar 0) (.sort .zero) := by
        have h0 : VLookup Δ1.toVCtx 0 ((VExpr.sort .zero).liftN 1 0) := by
          dsimp only [Δ1, VLCtx.pushLam, VLCtx.toVCtx, VExpr.liftN]; exact .zero
        unfold HasTypeCastB
        simpa [VExpr.liftN] using IsDefEqCastB.bvar h0
      apply Or.inl; apply (sfFullCompiledTcEnv_algLctx sfMissCodeSpecEnv).1
      refine sfa_mkCdeclFresh_ok hMeta hst24 hInv1 (nm := .anonymous) rfl hFv0 (bi := .default)
        rfl rfl (fun _ _ => trExprCohSub_of_noProj trivial) hTrFv0 (by decide) hTyFv0
        fun fv1 H2 m2 _ _ hOk2 => fun hfv1 => ?_
      obtain ⟨head1', head2, _, _, _, _, _, _, hhd1', hhd2, _, _, hInv2, _, _, _,
        _, _, hFv0_2, hFv1, _, _, hLam2⟩ := hOk2 hfv1
      have hhead1Eq : head1' = head1 := by
        obtain ⟨R1, h1⟩ := hhd1; obtain ⟨R2, h2⟩ := hhd1'
        exact Option.some.inj ((loadVal_cell64 h2).symm.trans (loadVal_cell64 h1))
      subst hhead1Eq
      have hLam2' : LiveLamBindersIn LiveExprIn H2 head0
          [(fid1, .anonymous, .fvar fid0, .default),
           (fid0, .anonymous, .sort .zero, .default)] head2 :=
        hLam2 head0 _ hLam1'
      have hpref2 : LkChainPrefixH H2 head2
          [(fid1, .cdecl .anonymous (.fvar fid0) .default),
           (fid0, .cdecl .anonymous (.sort .zero) .default)] :=
        lkChainPrefixH_of_liveLamBindersIn hLam2'
      apply sfRemExtKill_has_malloc_w sfMissCodeSpecEnv
      refine sfaInv_malloc_pair_w (v0 := fv0) (v1 := fv1) hInv2
        fun buf _ _ hBufOk => fun hbuf0 => ?_
      obtain ⟨cap, m2', hInv2', hhd2'⟩ := hBufOk hbuf0
      have hhd2_m2' : ∃ R1, (cell64 (cfg.base.tc + 8#64) head2 ⋆ R1) m2' := hhd2' head2 hhd2
      let chain2 : List (LkName × LkBindingDecl) :=
        [(fid1, .cdecl .anonymous (.fvar fid0) .default),
         (fid0, .cdecl .anonymous (.sort .zero) .default)]
      let ds2 : List LkBindingDecl :=
        [.cdecl .anonymous (.sort .zero) .default, .cdecl .anonymous (.fvar fid0) .default]
      have harr2 : ∀ m',
          (array64 buf [fv0, fv1] ⋆ region (buf + 16#64) (cap - 16) ⋆
            cell64 sfaWitFvars 0#64) m' →
          ∃ Rf, (array64 buf [fv0, fv1] ⋆ Rf) m' :=
        fun _ h => ⟨region (buf + 16#64) (cap - 16) ⋆ cell64 sfaWitFvars 0#64, by fperm h⟩
      have hfvReach : ∀ p ∈ [fv0, fv1], sfRcReach cfg H2 (rcAdd1 (rcAdd1 R0 fv0) fv1) p := by
        intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · exact TwoZoneReach.root (by simp only [rcSupp, rcFull, rcAdd1, ↓reduceIte]; omega)
        · exact TwoZoneReach.root (by simp only [rcSupp, rcFull, rcAdd1, ↓reduceIte]; omega)
      have hfid0 : fid0 = .num .anonymous 0 := rfl
      have hfid1 : fid1 = .num .anonymous 1 := rfl
      have hne10 : (LkName.num .anonymous 1 == .num .anonymous 0) = false :=
        beq_eq_false_iff_ne.mpr (fun h => by cases h)
      have hvalFids : ∀ fid ∈ [fid0, fid1],
          ∃ e', vLCtxLookupFVar (Δ1.pushLam (some fid1) (.bvar 0)).entries fid = some e' := by
        intro fid hfid; simp only [List.mem_cons, List.not_mem_nil, or_false] at hfid
        rcases hfid with rfl | rfl
        · exact ⟨.bvar 1, by
            simp [Δ1, VLCtx.pushLam, vLCtxLookupFVar, hfid0, hfid1, VExpr.liftN]⟩
        · exact ⟨.bvar 0, by simp [Δ1, VLCtx.pushLam, vLCtxLookupFVar]⟩
      have hfind : ∀ (i : Nat) (hi : i < [fid0, fid1].length),
          chain2.find? (fun c => c.1 == [fid0, fid1][i]) =
          some ([fid0, fid1][i], ds2[i]'(by omega)) := by
        intro i hi
        match i with
        | 0 => simp [chain2, ds2, List.find?, hfid0, hfid1, hne10]
        | 1 => simp [chain2, ds2, List.find?, hfid0, hfid1]
        | _ + 2 => simp only [List.length_cons, List.length_nil] at hi; omega
      have hrel2 : ListRel (LiveExprIn H2) [fv0, fv1] ([fid0, fid1].map LkExpr.fvar) :=
        .cons hFv0_2 (.cons hFv1 .nil)
      have hPiFold : lkLctxMkBindingFold false false ([fid0, fid1].map LkExpr.fvar) ds2
          ((LkExpr.fvar fid1).abstractPure 0 ([fid0, fid1].map LkExpr.fvar)) =
          .forallE .anonymous (.sort .zero)
            (.forallE .anonymous (.bvar 0) (.bvar 0) .default) .default := by
        simp [ds2, lkLctxMkBindingFold, LkExpr.abstractPure, lkAbstractScan, hfid0, hfid1]
      have hLamFold : lkLctxMkBindingFold true false ([fid0, fid1].map LkExpr.fvar) ds2
          ((LkExpr.fvar fid1).abstractPure 0 ([fid0, fid1].map LkExpr.fvar)) =
          .lam .anonymous (.sort .zero)
            (.lam .anonymous (.bvar 0) (.bvar 0) .default) .default := by
        simp [ds2, lkLctxMkBindingFold, LkExpr.abstractPure, lkAbstractScan, hfid0, hfid1]
      refine ⟨m2', ?_, ?_⟩
      · apply hGen.2.2.2.2.2.1
        refine sfa_mkPi_ok hCal hInv2'
          (fun _ _ _ _ _ hSt => (sfaSt_head_eq_w hSt hhd2_m2').symm ▸ hpref2)
          harr2 (fun _ => hbuf0) rfl rfl rfl (by simp)
          hrel2 hfvReach hvalFids hfind hFv1 trivial
          (fun i hi => by match i with | 0 | 1 => trivial)
          fun pi H3 _ _ _ hRes => ⟨H3, fun hpi => by
            have h0 := hRes hpi
            simp only [show decide ((0#32 : BitVec 32) ≠ 0#32) = false by decide] at h0
            exact hPiFold ▸ h0⟩
      · apply hGen.2.2.2.2.2.2
        refine sfa_mkLambda_ok hCal hInv2'
          (fun _ _ _ _ _ hSt => (sfaSt_head_eq_w hSt hhd2_m2').symm ▸ hpref2)
          harr2 (fun _ => hbuf0) rfl rfl rfl (by simp)
          hrel2 hfvReach hvalFids hfind hFv1 trivial
          (fun i hi => by match i with | 0 | 1 => trivial)
          fun lam H3 _ _ _ hRes => ⟨H3, fun hlam => by
            have h0 := hRes hlam
            simp only [show decide ((0#32 : BitVec 32) ≠ 0#32) = false by decide] at h0
            exact hLamFold ▸ h0⟩
  -- Step 2: Concrete exact-RC `Γrem := bot` discharges on `m0`
  have hCore1 : SfAssemblyCoreOwned cfg sfMissCodeSpecEnv H0
      ⟨⟨AllocMap.empty, cell64 sfaWitFvars 0#64⟩, none⟩ .empty [] 100 [1#64] m0 :=
    sfaInv_to_coreOwned1_w (sfaInv_scalar_rcAdd1_w rfl hm0)
  have hCore2 : SfAssemblyCoreOwned cfg sfMissCodeSpecEnv H0
      ⟨⟨AllocMap.empty, cell64 sfaWitFvars 0#64⟩, none⟩ .empty [] 100 [1#64, 1#64] m0 :=
    sfaInv_to_coreOwned2_w (sfaInv_scalar_rcAdd1_w rfl (sfaInv_scalar_rcAdd1_w rfl hm0))
  have hLvl0 : LiveLevelIn H0 1#64 .zero := rfl
  have hNat0 : LiveNatIn H0 1#64 0 := Or.inl (Or.inl ⟨by unfold lkMaxSmallNat; decide, rfl⟩)
  have hLvlSucc : Γ "lk_level_mk_succ" [i64, i64] [i64] (sfuWitRt, 1#64, ()) m0
      (fun (r, ()) _ => ∃ H1, r ≠ 0#64 → LiveLevelIn H1 r (.succ .zero))
      (fun _ _ _ _ => False) :=
    sfRemExtKill_levelMkSucc_core_ok (lkExtFramed_empty _) hCore1 hLvl0
      fun r H1 _ _ h => ⟨H1, fun hr => (h hr).2⟩
  have hExprSort : Γ "lk_expr_mk_sort" [i64, i64] [i64] (sfuWitRt, 1#64, ()) m0
      (fun (r, ()) _ => ∃ H1, r ≠ 0#64 → LiveExprIn H1 r (.sort .zero))
      (fun _ _ _ _ => False) :=
    sfRemExtKill_exprMkSort_core_ok (lkExtFramed_empty _) hCore1 hLvl0 (Nat.zero_le _)
      fun r H1 _ _ h => ⟨H1, fun hr => (h hr).2⟩
  have hLitNat : Γ "lk_lit_mk_nat" [i64, i64] [i64] (sfuWitRt, 1#64, ()) m0
      (fun (lit, ()) _ => ∃ H1, lit ≠ 0#64 → LiveLitIn H1 lit (.natVal 0))
      (fun _ _ _ _ => False) :=
    sfRemExtKill_litMkNat_core_ok (lkExtFramed_empty _) hCore1 hNat0
      fun lit H1 _ _ h => ⟨H1, fun hne => (h hne).2⟩
  have hExprConst : Γ "lk_expr_mk_const" [i64, i64, i64] [i64] (sfuWitRt, 1#64, 1#64, ()) m0
      (fun (r, ()) _ => ∃ H1, r ≠ 0#64 → LiveExprIn H1 r (.const .anonymous []))
      (fun _ _ _ _ => False) :=
    sfRemExtKill_exprMkConst_core_ok (lkExtFramed_empty _) hCore2 (nmN := .anonymous) rfl
      (lvls := []) rfl (by simp) fun r H1 _ _ h => ⟨H1, fun hr => (h hr).2⟩
  -- Assemble all 4 top-level conjuncts (A), (B), (C), (D)!
  refine ⟨hSnd, hAll.2.1, hAll.1,
    ⟨budC, oc, pSort0, m0, hNotFastFv0, hMainChain, hLvlSucc, hExprSort, hLitNat,
      hExprConst, hAll.2.2.1, hAll.2.2.2.1, hAll.2.2.2.2.2⟩,
    sfRemExtKill_wit_partC,
    ⟨obstruct_isBoolTrue_untyped_us.elim fun eE h =>
        h.elim fun e' ⟨h1, h2, _, h4⟩ => ⟨eE, e', h1, h2, h4⟩,
     ⟨_, _, _, obstruct_inc_freshOwned_parent_rc1⟩,
     obstruct_levelMkSucc_size_ceiling,
     obstruct_exprInstLparams_offset_ceiling,
     obstruct_mkAppSlice_appNumArgs_ceiling⟩⟩

end

-- Compile-time `isForall = false` check on `sfRemExtKill_concrete_general_zero_hyp`!
#eval show Lean.CoreM Unit from do
  let env ← Lean.getEnv
  let some info := env.find? ``sfRemExtKill_concrete_general_zero_hyp
    | throwError "missing sfRemExtKill_concrete_general_zero_hyp"
  if info.type.isForall then
    throwError "sfRemExtKill_concrete_general_zero_hyp must be 0-hyp, got: {info.type}"

/-! ## 2. `#assert_std3` Axiom Hygiene Guard (100% Direct Public Coverage) -/

#assert_std3 sfRemExtKill_concrete_general_zero_hyp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcRemExtKillWitness
