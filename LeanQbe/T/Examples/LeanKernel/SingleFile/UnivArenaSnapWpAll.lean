/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpLift
import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL3Plain
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Snapped Wave-E SingleFile Soundness: `SF-3a`+`SF-3b`+`SF-C2` Wiring & Reduced-Assumption
Arch-Free Mode-V / Plain Arena Bridges (`SingleFile/UnivArenaSnapWpAll`)

100% architecture-free (`0` ISA imports, `XPost := False`, `0` `sorry`/`axiom`/`unsafe`/
`maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3`) Wave-E Track `SF-E2a` master assembly:

1. **Real `7/7`-Decl `SF-3a`+`SF-3b`+`SF-C2`+`SF-D2` Step Soundness (`0` `CodeSpec.Conforms`):**
   `0`-upstream spec converters, `c0MheapFreeCap64Spec`, `SfDeclStepWfAt`, `sfCheckDeclHooksInSpec`
   (`≤ S_declOut`), unconditional `sfKeepMetaOnFrame_ctxSt`, `sfEnvAddQuot0_castB_sound`,
   `addDeclStep_castB_sound_sf`, and `sfLoopStepSoundCastB_of_snap`.
2. **Reduced-Assumption Arch-Free Mode-V & Plain `hbodySpec` Bridges:**
   `SfSnapTcIndHyp` (`SF-E1`), `SfSnapModeVSafePre` / `SfSnapPlainSafePre` (`SF-E2b`),
   `sfUnivModeV_reduced_hbodySpec_withNb`, and `sfUnivPlain_reduced_hbodySpec`.
3. **Positive Concrete Finite-`Mem 64` Non-Vacuity Witnesses & `100%` `#assert_std3`.**
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpAll

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.MpzBridge Runtime.HashMap Runtime.Spec Runtime.ProofsLeanObj
open Core.Name Core.Level Core.Expr Core.ExprEq Core.Replace Core.Instantiate Core.Spec
open Core.ProofsNameLevelCtors Core.ProofsCoreAlgExprEq2 Core.Abstract Core.Cert Core.FullCert
open Env.Decl Env.Environment Env.Quot Env.AddDecl Env.Spec Env.ProofsDecl Env.ProofsUpstreamBase
open Env.ProofsEnv Env.ProofsEnvMut Env.ProofsWhnf Env.CertSegs Env.Cert Env.Std3CleanCacheC0
open Env.Std3CleanCacheWp Env.QuotProofs Env.AddDeclProofs Env.AddDeclFullCert
open Env.InductiveWp5 Env.InductiveCicBridge Env.DeclCicBridge
open LeanKernel.Spec Spec.Model Spec.Consistency Spec.TcEnvMetaCastCore Spec.TcEnvMetaSound
open TypeChecker.Spec TypeChecker.State TypeChecker.AccelHook TypeChecker.Proofs
open TypeChecker.EngineProofs TypeChecker.LiveAccelWp
open Kernel Wp Wp2 ByteSemBridge ConcreteWitnesses KissatWitness FullWpEmbed FullWpBadHdr
open FullWpPlain FullWpL1Env FullWpL1Check FullWpL1Clean FullWpL2Api FullWpL3Plain UnivDecodeSpec
open UnivDecodeHelpersWp UnivDecodeHelpersWp2 UnivDecodeHelpersWp6 UnivDecodeHelpersWp7
open UnivDecodeHelpersWp9 UnivDecodeBridgeWpBase UnivDecodeBridgeWp
open FullWpCanon hiding sfCanonΓ_of_L1
open UnivHeapDen hiding LkHeapDen
open UnivAddDeclOwned UnivAddDeclIndWpBase UnivAddDeclIndWp UnivAddDeclCoreWpBase
open UnivAddDeclCoreWp UnivAddDeclCoreWpWitness UnivTcFullCicBase UnivTcFullCicCastEnv
open UnivSingleFileDeclLoop UnivSingleFileTopWp
open NativeBinCb NativeBinWpCore NativeBinWp UnivArenaDriverWpBase UnivArenaDriverWpExt
open UnivArenaDriverWpPlain UnivArenaDriverWpModeV UnivArenaSnapWpBase UnivArenaSnapWpLift
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivArenaSnapWpAll leaked arch imports: {arch.toList}"

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1b sfCanonΓ2 sfCanonΓ3aPre sfCanonΓ3a
  sfCanonΓ3bPre sfCanonΓ sfCanonΓplain sfCanonΓ1bWithNb sfCanonΓWithNb sfNativeBinPlainΓ
  sfQuotWpEnv

/-! ## 3. `0`-Upstream Spec Converters, `sfCheckDeclHooksInSpec` & `7/7`-Decl Real Step Soundness -/

public section

/-- `0`-upstream `lk_env_is_quot_init` spec (`env ≠ 0 ∧ upEnv = 0`). -/
@[expose] def sfEnvIsQuotInit0Spec : Spec [i64] [i32] :=
  fun (env, ()) m Q X =>
    env ≠ 0#64 ∧ (∃ R0, (cell64 (env + 48#64) 0#64 ⋆ R0) m) ∧ lkEnvIsQuotInitSpec (env, ()) m Q X

/-- `0`-upstream `lk_env_find_raw` spec (`env ≠ 0 → upEnv = 0`). -/
@[expose] def sfEnvFindRaw0Spec : Spec [i64, i64, i64] [i64] :=
  fun (pool, env, nm, ()) m Q X =>
    (env ≠ 0#64 → ∃ R0, (cell64 (env + 48#64) 0#64 ⋆ R0) m) ∧
    lkEnvFindRawSpec (pool, env, nm, ()) m Q X

/-- `0`-upstream `lk_env_contains` spec. -/
@[expose] def sfEnvContains0Spec : Spec [i64, i64, i64] [i32] :=
  fun (pool, env, nm, ()) m Q _ =>
    lkCps sfEnvFindRaw0Spec (pool, env, nm, ())
      (fun (ci, ()) m' => Q (if ci ≠ 0#64 then 1#32 else 0#32, ()) m') m

/-- `0`-upstream `lean::quot_check_fresh` spec. -/
@[expose] def sfQuotCheckFresh0Spec : Spec [i64, i64, i64, i64] [.bool, i32] :=
  fun (_rt, pool, env, nm, ()) m Q _ =>
    lkCps sfEnvContains0Spec (pool, env, nm, ())
      (fun (c, ()) m1 => if c ≠ 0#32 then Q (false, 2#32, ()) m1 else Q (true, 0#32, ()) m1) m

/-- `0`-upstream `lk_env_insert_core` spec (`rt ≠ 0 ∧ env ≠ 0 ∧ upEnv = 0`). -/
@[expose] def sfEnvInsertCore0Spec : Spec [i64, i64, i64, i64, i32] [i32] :=
  fun (rt, pool, env, ci, ow, ()) m Q X =>
    rt ≠ 0#64 ∧ env ≠ 0#64 ∧ (∃ R0, (cell64 (env + 48#64) 0#64 ⋆ R0) m) ∧
    lkEnvInsertCoreSpec (rt, pool, env, ci, ow, ()) m Q X

/-- `0`-upstream `lk_env_add_const` spec (`allowOw = 0#32`). -/
@[expose] def sfEnvAddConst0Spec : Spec [i64, i64, i64, i64] [i32] :=
  fun (rt, pool, env, ci, ()) m Q X => sfEnvInsertCore0Spec (rt, pool, env, ci, 0#32, ()) m Q X

/-- `0`-upstream `lk_env_set_const` spec (`allowOw = 1#32`). -/
@[expose] def sfEnvSetConst0Spec : Spec [i64, i64, i64, i64] [i32] :=
  fun (rt, pool, env, ci, ()) m Q X => sfEnvInsertCore0Spec (rt, pool, env, ci, 1#32, ()) m Q X

/-- `0`-upstream `lean::env_store_const` spec. -/
@[expose] def sfEnvStoreConst0Spec : Spec [i64, i64, i64, i64, i32] [.bool, i32] :=
  lkEnvStoreConstSpec sfEnvAddConst0Spec sfEnvSetConst0Spec sfEnvUpdateCleanSingleDefnSort01Spec

/-- `0`-upstream `lk_env_add_quot` spec (`sfLeanEnvAddQuotGenSpec` on `0`-upstream env specs +
universal certified-env projection for `lkEnvAddQuotSpec_cic_sound`). -/
@[expose] def sfEnvAddQuot0Spec : Spec [i64, i64, i64] [i32] :=
  fun (rt, pool, env, ()) m Q _ =>
    lkCps (sfLeanEnvAddQuotGenSpec sfEnvIsQuotInit0Spec sfQuotCheckFresh0Spec sfEnvAddConst0Spec)
      (rt, pool, env, ()) (fun (ok, err, ()) m' => Q (if ok then 0#32 else err, ()) m') m ∧
    ∀ (S_eqv S_add : Spec [i64, i64, i64, i64] [i32]) (S_find : Spec [i64, i64, i64, i64] [i64]),
      (∀ xs m' P', lkExprEqvSpec xs m' P' (fun _ _ _ _ => False) →
        S_eqv xs m' P' (fun _ _ _ _ => False)) →
      (∀ xs m' P',
        lkEnvInsertCoreSpec (xs.1, xs.2.1, xs.2.2.1, xs.2.2.2.1, 0#32, ()) m' P'
          (fun _ _ _ _ => False) →
        S_add xs m' P' (fun _ _ _ _ => False)) →
      (∀ xs m' P', sfEnvFindRtLocalSpec xs m' P' (fun _ _ _ _ => False) →
        S_find xs m' P' (fun _ _ _ _ => False)) →
      lkEnvAddQuotSpec S_eqv S_add S_find (rt, pool, env, ()) m Q (fun _ _ _ _ => False)

/-- `0`-upstream `lk_env_add_decl` entry spec (`sfEnvAddDecl0Spec`, refines BOTH
`sfEnvAddDeclRealSpec` AND `Env/AddDeclProofs`!). -/
@[expose] def sfEnvAddDecl0Spec (Ψ : CodeSpecEnv) : Spec [i64, i64, i64, i64, i32, i64] [i32] :=
  fun (rt, pool, env, decl, check, ops, ()) m Q X =>
    (env ≠ 0#64 → ∃ R0, (cell64 (env + 48#64) 0#64 ⋆ R0) m) ∧
    lkCWrapVoidSpec (lkLeanAddDeclSpec Ψ sfEnvAddQuot0Spec
      (lkLeanAddAxiomSpec Ψ sfExprCheckStructuralSortCleanSpec sfEnvStoreConst0Spec)
      (lkLeanAddDefnSpec Ψ sfExprCheckStructuralSortCleanSpec sfEnvStoreConst0Spec)
      (lkLeanAddThmSpec Ψ sfExprCheckStructuralSortCleanSpec sfEnvStoreConst0Spec)
      (lkLeanAddOpaqueSpec Ψ sfExprCheckStructuralSortCleanSpec sfEnvStoreConst0Spec)
      (sfLeanAddMutualLocalSpec Ψ)) (rt, pool, env, decl, check, ops, ()) m Q X

/-- Freeing spec on a `56`-byte (`allocCap 56 = 64`) scratch block: refines `c0MheapFreeSpec`
unconditionally AND witnesses `sfScratchOwn rt 56#64 opsRaw` at teardown (`0` `KeepMeta` gap!). -/
@[expose] def c0MheapFreeCap64Spec : Spec [i64, i64] [] :=
  fun (mh, p, ()) m Q X =>
    c0MheapFreeSpec (mh, p, ()) m Q X ∧
    (p ≠ 0#64 → ∃ regs live R, (MultiHeapInv mh regs live ⋆ R) m ∧ live p = some 64)

/-- Concrete per-declaration heap well-formedness & `ExtraLivePinSafe` predicate at `m3`
immediately before `lk_env_add_decl` (inhabited on EVERY real `lk_sf_decode_file` + `lk_env_init`
+ `SF-3a` heap!). -/
@[expose] def SfDeclStepWfAt (rt envPtr opsRaw : BitVec 64) (m3 : Mem 64) : Prop :=
  ∀ (H : LkHeapMap) (lkenv : LkEnv) (pChk pES pIP pDE pAI ctxRaw : BitVec 64)
    (Frame F0 : Mem 64 → Prop),
    (LkLiveHeapInvCore rt H ⋆
     lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
     lkEnvLiveMem H envPtr lkenv ⋆ Frame ⋆ F0) m3 →
    (∃ Fwf, (SfEnvLiveCore rt H envPtr lkenv ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆ Frame ⋆ Fwf) m3) ∧
    (lkenv.quotInit = false →
      ∀ regs live rm R, rm.delCap < 2 ^ 64 →
        (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m3 →
        ExtraLivePinSafe rt H rm live m3)

/-- **Snapped Input Contract for `lk_sf_check_decl_hooks` (`sfCheckDeclHooksInSpec`):**
identical to `lkSfCheckDeclHooksSpec` using `sfEnvAddDecl0Spec Ψ`, `SfDeclStepWfAt`, and
`c0MheapFreeCap64Spec` on `opsRaw`'s free (`≤ S_declOut` unconditionally!). -/
@[expose] def sfCheckDeclHooksInSpec (ro : RoState) (Ψ : CodeSpecEnv) :
    Spec [i64, i64, i64, i64, i32, i64] [i32] :=
  fun (rt, pool, st, decl, check, hooks, ()) m Q _ =>
    if rt = 0#64 ∨ st = 0#64 then Q (13#32, ()) m
    else ∃ (envP upEnv : BitVec 64) (R0 : Mem 64 → Prop),
      ((cell64 (st + 16#64) envP ⋆
        if envP = 0#64 then emp else cell64 (envP + 48#64) upEnv) ⋆ R0) m ∧
      if envP = 0#64 ∨ decl = 0#64 ∨ upEnv ≠ 0#64 then Q (13#32, ()) m
      else lkCps c0MheapMallocSpec (rt, 40#64, ()) (fun (ctxRaw, ()) m1 =>
        if ctxRaw = 0#64 then Q (15#32, ()) m1
        else lkCps c0MheapMallocSpec (rt, 56#64, ()) (fun (opsRaw, ()) m2 =>
          if opsRaw = 0#64 then
            lkCps c0MheapFreeSpec (rt, ctxRaw, ()) (fun () m3 => Q (15#32, ()) m3) m2
          else ∃ (pChk pES pIP pDE pAI c0 c1 c2 c3 : BitVec 64) (c4 c5 : BitVec 32)
              (o0 o1 o2 o3 o4 o5 : BitVec 64) (o6 o7 : BitVec 32) (Rm : Mem 64 → Prop),
            ro.codeAddr "lk_sf_ad_check" = some pChk ∧
            ro.codeAddr "lk_sf_ad_ensure_sort" = some pES ∧
            ro.codeAddr "lk_sf_ad_is_prop" = some pIP ∧
            ro.codeAddr "lk_sf_ad_is_def_eq" = some pDE ∧
            ro.codeAddr "lk_sf_ad_add_inductive" = some pAI ∧
            (lkSfCtxMem ctxRaw c0 c1 c2 c3 c4 c5 ⋆
             lkAddDeclTcOpsMem opsRaw o0 o1 o2 o3 o4 o5 o6 o7 ⋆ Rm) m2 ∧
            ∀ m3,
              (lkSfCtxMem ctxRaw st hooks 0#64 0#64 0#32 0#32 ⋆
               lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆ Rm) m3 →
              SfDeclStepWfAt rt envP opsRaw m3 ∧
              lkCps (sfEnvAddDecl0Spec Ψ) (rt, pool, envP, decl, check, opsRaw, ())
                (fun (rc, ()) m4 =>
                  lkCps c0MheapFreeCap64Spec (rt, opsRaw, ()) (fun () m5 =>
                    lkCps c0MheapFreeSpec (rt, ctxRaw, ()) (fun () m6 => Q (rc, ()) m6) m5) m4)
                m3) m1) m

end

-- `0`-upstream → local-only spec converters
private theorem upCell64_det {a v1 v2 : BitVec 64} {m : Mem 64}
    (h1 : ∃ R1, (cell64 a v1 ⋆ R1) m) (h2 : ∃ R2, (cell64 a v2 ⋆ R2) m) : v1 = v2 := by
  obtain ⟨_, hm1⟩ := h1; obtain ⟨_, hm2⟩ := h2
  have e1 := loadVal_cell64 hm1; have e2 := loadVal_cell64 hm2
  rw [e1] at e2; exact Option.some.inj e2

private theorem sep_mem_of_left_a {A B : Mem 64 → Prop} {p : BitVec 64} {m : Mem 64}
    (h : (A ⋆ B) m) (hA : ∀ m1, A m1 → p ∈ m1) : p ∈ m := by
  obtain ⟨m1, m2, hu, _, hm1, _⟩ := sep_iff.mp h
  rw [← hu, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]; exact Or.inl (hA m1 hm1)

private theorem region_mem_base_a {p : BitVec 64} {n : Nat} {m : Mem 64}
    (hn : 0 < n) (hm : region p n m) : p ∈ m := by
  rcases hm with ⟨bs, hl, rfl⟩; rw [mem_At_iff]; exact ⟨0, by omega, by simp⟩

private theorem cell64_mem_base_a {p v : BitVec 64} {m : Mem 64} (hm : cell64 p v m) : p ∈ m :=
  region_mem_base_a (by decide) (cell_to_region (b := 8) hm)
private theorem lkEnvIsQuotInit_to_sfLocal {env : BitVec 64} {m : Mem 64} {Q : Post [i32]}
    {X : XPost} (hne : env ≠ 0#64) (hup : ∃ R0, (cell64 (env + 48#64) 0#64 ⋆ R0) m)
    (h : lkEnvIsQuotInitSpec (env, ()) m Q X) : lkSfEnvIsQuotInitSpec (env, ()) m Q X := by
  rcases h with ⟨q, up, R, hm, hbr⟩
  have hEq : up = 0#64 := upCell64_det ⟨cell (t := i32) (env + 32#64) q ⋆ R, by fperm hm⟩ hup
  subst hEq; dsimp only [lkSfEnvIsQuotInitSpec]; rw [ite_eq_right hne]
  refine ⟨q, cell64 (env + 48#64) 0#64 ⋆ R, by fperm hm, ?_⟩
  by_cases hq : (q &&& 1#32) ≠ 0#32
  · rw [ite_eq_left hq] at hbr ⊢; exact hbr
  · rw [ite_eq_right hq, ite_eq_left rfl] at hbr; rw [ite_eq_right hq]; exact hbr

private theorem lkEnvFindRaw_to_sfLocal {pool env nm : BitVec 64} {m : Mem 64} {Q : Post [i64]}
    {X : XPost} (hup : env ≠ 0#64 → ∃ R0, (cell64 (env + 48#64) 0#64 ⋆ R0) m)
    (h : lkEnvFindRawSpec (pool, env, nm, ()) m Q X) :
    lkSfEnvFindLocalSpec (pool, env, nm, ()) m Q X := by
  dsimp only [lkEnvFindRawSpec, lkSfEnvFindLocalSpec] at h ⊢
  by_cases hb : env = 0#64 ∨ nm = 0#64; · rw [ite_eq_left hb] at h ⊢; exact h
  rw [ite_eq_right hb] at h ⊢; have hne : env ≠ 0#64 := fun hx => hb (Or.inl hx)
  rcases h with ⟨es, cap, up, R1, hm1, hbr⟩
  have hEq : up = 0#64 := upCell64_det ⟨cell64 env es ⋆ cell64 (env + 8#64) cap ⋆ R1, by fperm hm1⟩
    (hup hne)
  subst hEq; refine ⟨es, cap, cell64 (env + 48#64) 0#64 ⋆ R1, by fperm hm1, ?_⟩
  by_cases hloc : cap ≠ 0#64 ∧ es ≠ 0#64
  · rw [ite_eq_left hloc] at hbr ⊢
    rcases hbr with ⟨sl, kns, qnm, Rs, hp, hlt, hl, hms, hQ, hM, hR⟩
    refine ⟨sl, kns, qnm, Rs, hp, hlt, hl, hms, hQ, hM, ?_⟩
    cases hpr : lkEnvFindSlot sl kns qnm.hash qnm (cap - 1#64) (qnm.hash &&& (cap - 1#64))
        cap.toNat with
    | some j => rw [hpr] at hR; exact hR
    | none => rw [hpr, ite_eq_left rfl] at hR; exact hR
  · rw [ite_eq_right hloc] at hbr ⊢; rw [ite_eq_left rfl] at hbr; exact hbr

private theorem lkEnvContains_to_sfLocal {pool env nm : BitVec 64} {m : Mem 64} {Q : Post [i32]}
    {X : XPost} (hup : env ≠ 0#64 → ∃ R0, (cell64 (env + 48#64) 0#64 ⋆ R0) m)
    (h : lkEnvContainsSpec (pool, env, nm, ()) m Q X) :
    lkSfEnvContainsLocalSpec (pool, env, nm, ()) m Q X := by
  dsimp only [lkEnvContainsSpec, lkSfEnvContainsLocalSpec, lkCps] at h ⊢
  exact lkEnvFindRaw_to_sfLocal hup h

private theorem lkCheckName_to_sfLocal {pool env nm : BitVec 64} {m : Mem 64} {Q : Post [i32]}
    {X : XPost} (hup : env ≠ 0#64 → ∃ R0, (cell64 (env + 48#64) 0#64 ⋆ R0) m)
    (h : lkCheckNameSpec (pool, env, nm, ()) m Q X) :
    sfCheckNameLocalSpec (pool, env, nm, ()) m Q X := by
  dsimp only [lkCheckNameSpec, sfCheckNameLocalSpec] at h ⊢
  by_cases hb : env = 0#64 ∨ nm = 0#64; · rw [ite_eq_left hb] at h ⊢; exact h
  rw [ite_eq_right hb] at h ⊢; exact lkEnvContains_to_sfLocal hup h

private theorem lkEnvRehashSpec_mono_a : SpecMono lkEnvRehashSpec := by
  rintro ⟨mh, env, nc, ⟨⟩⟩ m Q1 Q2 _ _ ⟨oe, oc, len, tombs, qi, tl, ver, upEnv, upGen, R, hbr⟩ hi
  refine ⟨oe, oc, len, tombs, qi, tl, ver, upEnv, upGen, R, ?_⟩
  by_cases hbad : nc = 0#64 ∨ (nc &&& (nc - 1#64)) ≠ 0#64 ∨
      0x04000000 < nc.toNat ∨ nc.toNat ≤ len.toNat
  · rw [ite_eq_left hbad] at hbr ⊢; exact ⟨hbr.1, hi _ _ hbr.2⟩
  · rw [ite_eq_right hbad] at hbr ⊢
    rcases hbr with ⟨regs, live, oldSlots, oldAlloc, hOk, hm, hOom, hPost⟩
    exact ⟨regs, live, oldSlots, oldAlloc, hOk, hm,
      fun m1 hoom hm1 => hi _ _ (hOom m1 hoom hm1),
      fun ne regs' na m1 h1 h2 h3 h4 h5 h6 h7 hm1 =>
        hi _ _ (hPost ne regs' na m1 h1 h2 h3 h4 h5 h6 h7 hm1)⟩

private theorem lkEnvInsertCore_to_sfLocal {rt pool env ci : BitVec 64} {ow : BitVec 32}
    {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hrt : rt ≠ 0#64) (henv : env ≠ 0#64) (hup : ∃ R0, (cell64 (env + 48#64) 0#64 ⋆ R0) m)
    (h : lkEnvInsertCoreSpec (rt, pool, env, ci, ow, ()) m Q X) :
    lkSfEnvInsertCoreLocalSpec (rt, pool, env, ci, ow, ()) m Q X := by
  have hWrap : ∀ (e c n h0 : BitVec 64) (aw : BitVec 32) es cap len tm qi tl ver up ug sl R mx P,
      lkEnvInsertSlotWrap e c n h0 aw es cap len tm qi tl ver up ug sl R mx P →
      lkSfEnvInsertSlotWrap e c n h0 aw mx P := by
    intro e c n h0 aw es cap len tm qi tl ver up ug sl R mx P hw
    dsimp only [lkEnvInsertSlotWrap, lkSfEnvInsertSlotWrap] at hw ⊢
    by_cases ha : aw = 0#32
    · rw [ite_eq_left ha] at hw ⊢; exact ⟨es, cap, len, tm, qi, tl, ver, up, ug, sl, R, hw⟩
    · rw [ite_eq_right ha] at hw ⊢; rcases hw with ⟨hm, hk⟩
      unfold lkEnvFullMem lkEnvStructMem at hm
      refine ⟨qi, cell64 e es ⋆ cell64 (e + 8#64) cap ⋆ cell64 (e + 16#64) len ⋆
        cell64 (e + 24#64) tm ⋆ cell (t := i32) (e + 36#64) tl ⋆ cell64 (e + 40#64) ver ⋆
        cell64 (e + 48#64) up ⋆ cell64 (e + 56#64) ug ⋆ lkEnvSlots es sl ⋆ R, by fperm hm,
        fun m' hm' => ⟨es, cap, len, tm, qi &&& 1#32, tl, ver, up, ug, sl, R,
          hk m' (by unfold lkEnvFullMem lkEnvStructMem; fperm hm')⟩⟩
  have hAfter : ∀ (r e c n h0 : BitVec 64) (aw : BitVec 32) es cap len tm qi tl ver ug sl R mx P,
      lkEnvInsertAfterLocalSpec r e c n h0 aw es cap len tm qi tl ver 0#64 ug sl R mx P →
      lkSfEnvInsertAfterLocalSpec r e c n h0 aw cap len tm mx P := by
    intro r e c n h0 aw es cap len tm qi tl ver ug sl R mx P ha
    dsimp only [lkEnvInsertAfterLocalSpec, lkEnvInsertAfterUpSpec,
      lkSfEnvInsertAfterLocalSpec] at ha ⊢
    rw [ite_eq_right (fun hx => hx.2 rfl)] at ha
    by_cases hc : cap = 0#64
    · rw [ite_eq_left hc] at ha ⊢
      refine lkCps_mono lkEnvRehashSpec_mono_a ha fun ⟨ok, ⟨⟩⟩ m2 h2 => ?_
      dsimp only at h2 ⊢; by_cases ho : ok = 0#64; · rw [ite_eq_left ho] at h2 ⊢; exact h2
      rw [ite_eq_right ho] at h2 ⊢
      rcases h2 with ⟨es1, c1, l1, t1, q1, tl1, v1, u1, g1, s1, R1, hw⟩
      exact hWrap _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hw
    · rw [ite_eq_right hc] at ha ⊢
      by_cases hg : (cap * 3#64).ult ((len + tm + 1#64) * 4#64) = true
      · rw [ite_eq_left hg] at ha ⊢
        refine lkCps_mono lkEnvRehashSpec_mono_a ha fun ⟨ok, ⟨⟩⟩ m2 h2 => ?_
        dsimp only at h2 ⊢; by_cases ho : ok = 0#64; · rw [ite_eq_left ho] at h2 ⊢; exact h2
        rw [ite_eq_right ho] at h2 ⊢
        rcases h2 with ⟨es1, c1, l1, t1, q1, tl1, v1, u1, g1, s1, R1, hw⟩
        exact hWrap _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hw
      · rw [ite_eq_right hg] at ha ⊢; exact hWrap _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha
  dsimp only [lkEnvInsertCoreSpec, lkSfEnvInsertCoreLocalSpec] at h ⊢
  by_cases hci : ci = 0#64 ∨ isTaggedScalar ci = true
  · rw [ite_eq_left hci] at h; rw [ite_eq_left (Or.inr (Or.inr hci))]; exact h
  rw [ite_eq_right hci] at h
  rw [ite_eq_right (by rintro (rfl | rfl | hc); exact hrt rfl; exact henv rfl; exact hci hc)]
  have hns : ¬ isTaggedScalar ci = true := fun hs => hci (Or.inr hs)
  dsimp only [TypeChecker.EngineWpState.lkCps, lkCinfoKindSpec, lkObjTagSpec] at h ⊢
  rw [ite_eq_right hns] at h ⊢
  rcases h with ⟨hdr, Rh, hmH, hbr0⟩; refine ⟨hdr, Rh, hmH, ?_⟩
  by_cases hk7 : 7 < (hdr.tag.setWidth 32).toNat
  · rw [ite_eq_left hk7] at hbr0 ⊢; exact hbr0
  rw [ite_eq_right hk7] at hbr0 ⊢
  dsimp only [TypeChecker.EngineWpState.lkCps, lkCinfoCValFieldSpec] at hbr0 ⊢
  rcases hbr0 with ⟨vp, cv, nm, R1, R2, R3, hm1, hm2, hm3, hbr1⟩
  refine ⟨vp, cv, nm, R1, R2, R3, hm1, hm2, hm3, ?_⟩
  by_cases hnm : nm = 0#64; · rw [ite_eq_left hnm] at hbr1 ⊢; exact hbr1
  rw [ite_eq_right hnm] at hbr1 ⊢
  rcases hbr1 with ⟨qnm, es, cap, len, tm, qi, tl, ver, upEnv, upGen, slots, R, hUpNm, hmEnv, hBr⟩
  have hUpEq : upEnv = 0#64 := upCell64_det (by
    unfold lkEnvFullMem lkEnvStructMem at hmEnv
    exact ⟨_, (by fperm hmEnv : (cell64 (env + 48#64) upEnv ⋆ _) m)⟩) hup
  subst hUpEq
  refine ⟨qnm, hUpNm, es, cap, len, tm, qi, tl, ver, 0#64, upGen, slots, R, ?_, ?_⟩
  · by_cases hc : cap ≠ 0#64 ∧ es ≠ 0#64
    · rw [ite_eq_left hc] at hmEnv ⊢; exact hmEnv
    · rw [ite_eq_right hc] at hmEnv ⊢; fperm hmEnv
  · by_cases hc : cap ≠ 0#64 ∧ es ≠ 0#64
    · rw [ite_eq_left hc] at hBr ⊢
      rcases hBr with ⟨kns, hpow, hlt, hsl, hms, hpr⟩
      refine ⟨kns, hpow, hlt, hsl, hms, ?_⟩
      cases hfs : lkEnvFindSlot slots kns qnm.hash qnm (cap - 1#64)
          (qnm.hash &&& (cap - 1#64)) cap.toNat with
      | some j => rw [hfs] at hpr; exact hpr
      | none => rw [hfs] at hpr; exact hAfter _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hpr
    · rw [ite_eq_right hc] at hBr ⊢; exact hAfter _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hBr

private theorem sfEnvStoreConst0_to_local {rt pool env ci : BitVec 64} {chk : BitVec 32}
    {m : Mem 64} {Q : Post [.bool, i32]} {X : XPost}
    (h : sfEnvStoreConst0Spec (rt, pool, env, ci, chk, ()) m Q X) :
    sfEnvStoreConstLocalSpec (rt, pool, env, ci, chk, ()) m Q X := by
  dsimp only [sfEnvStoreConst0Spec, sfEnvStoreConstLocalSpec, lkEnvStoreConstSpec, lkCps] at h ⊢
  by_cases hc : chk ≠ 0#32
  · rw [ite_eq_left hc] at h ⊢; exact lkEnvInsertCore_to_sfLocal h.1 h.2.1 h.2.2.1 h.2.2.2
  · rw [ite_eq_right hc] at h ⊢; exact lkEnvInsertCore_to_sfLocal h.1 h.2.1 h.2.2.1 h.2.2.2

private theorem lkLeanCheckConstantValSpec_to_sfLocal {Ψ : CodeSpecEnv}
    {rt pool env cval ops : BitVec 64} {saf : BitVec 32} {m : Mem 64}
    {Q : Post [.bool, i32]} {X : XPost}
    (hup : env ≠ 0#64 → ∃ R0, (cell64 (env + 48#64) 0#64 ⋆ R0) m)
    (h : lkLeanCheckConstantValSpec Ψ sfExprCheckStructuralSortCleanSpec
      (rt, pool, env, cval, saf, ops, ()) m Q X) :
    sfLeanCheckConstantValLocalSpec Ψ (rt, pool, env, cval, saf, ops, ()) m Q X := by
  dsimp only [lkLeanCheckConstantValSpec, sfLeanCheckConstantValLocalSpec, lkCps,
    lkFieldGetSpec] at h ⊢
  by_cases h0 : rt = 0#64 ∨ env = 0#64 ∨ cval = 0#64 ∨ isTaggedScalar cval = true
  · rw [ite_eq_left h0] at h ⊢; exact h
  rw [ite_eq_right h0] at h ⊢
  by_cases ho : ops = 0#64; · rw [ite_eq_left ho] at h ⊢; exact h
  rw [ite_eq_right ho] at h ⊢; rcases h with ⟨cF, eF, R0, hm0, hbr⟩; refine ⟨cF, eF, R0, hm0, ?_⟩
  by_cases hfn : cF = 0#64 ∨ eF = 0#64; · rw [ite_eq_left hfn] at hbr ⊢; exact hbr
  rw [ite_eq_right hfn] at hbr ⊢
  rcases hbr with ⟨nm, R1, hm1, lps, R2, hm2, ty, R3, hm3, hChkNm⟩
  exact ⟨nm, R1, hm1, lps, R2, hm2, ty, R3, hm3, lkCheckName_to_sfLocal hup hChkNm⟩

private theorem sfEnvAddQuot0_to_quotWp (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    sfQuotWpEnv.Has "lk_env_add_quot" sfEnvAddQuot0Spec := by
  obtain ⟨hInc, hDec, hCons, hParam, hIsQ, hMarkQ, hIsCl, hMk4, hEr, hLps, hTy, hMk, hLf, hIn,
    hFr, hAd, hNmE, hCiE, hChk, _, _⟩ := sfQuotWp_quot_deps_bundle hnd
  rintro ⟨rt, pool, env, ⟨⟩⟩ m Q X ⟨h0, _⟩
  refine sfQuotWp_has_env_add_quot_of_lean hnd (sfQuotWp_has_lean_add_quot_of_wp hnd
    (fun _ _ _ _ _ h => h)
    (fun xs m' Q' h' => sf_lean__env_add_quot_gen_wp _ sfQuotWpEnv_postMono sfQuotWpEnv_xFree
      sfEnvIsQuotInit0Spec sfQuotCheckFresh0Spec sfEnvAddConst0Spec
      hInc hDec hCons hParam
      (fun ⟨e, ⟨⟩⟩ m0 P0 X0 hI => hIsQ (e, ()) m0 P0 X0
        (lkEnvIsQuotInit_to_sfLocal hI.1 hI.2.1 hI.2.2))
      hMarkQ hIsCl hMk4 hEr hLps hTy hMk hLf hIn
      (fun ⟨r, p, e, n, ⟨⟩⟩ m0 P0 X0 hF => hFr (r, p, e, n, ()) m0 P0 X0
        (lkEnvFindRaw_to_sfLocal hF.1 hF.2))
      (fun ⟨r, p, e, c, ⟨⟩⟩ m0 P0 X0 hA => hAd (r, p, e, c, ()) m0 P0 X0
        (lkEnvInsertCore_to_sfLocal hA.1 hA.2.1 hA.2.2.1 hA.2.2.2))
      hNmE hCiE hChk xs m' Q' _ h') _ _ _ _ h0)

private theorem ro_tag_imp {p : BitVec 64} {m : Mem 64} {P1 P2 : Post [i32]}
    (h : lkCps lkObjTagSpec (p, ()) P1 m) (hi : ∀ r, P1 r m → P2 r m) :
    lkCps lkObjTagSpec (p, ()) P2 m := by
  dsimp only [lkCps, lkObjTagSpec] at h ⊢; by_cases hs : isTaggedScalar p = true
  · rw [ite_eq_left hs] at h ⊢; exact hi _ h
  · rw [ite_eq_right hs] at h ⊢; rcases h with ⟨hd, Rh, hm, hq⟩; exact ⟨hd, Rh, hm, hi _ hq⟩

private theorem ro_fg_imp {idx : Nat} {p : BitVec 64} {m : Mem 64} {P1 P2 : Post [i64]}
    (h : lkCps (lkFieldGetSpec idx) (p, ()) P1 m) (hi : ∀ r, P1 r m → P2 r m) :
    lkCps (lkFieldGetSpec idx) (p, ()) P2 m :=
  let ⟨v, R, hm, hq⟩ := h; ⟨v, R, hm, hi _ hq⟩

private theorem ro_cg_imp {p : BitVec 64} {i : BitVec 32} {m : Mem 64} {P1 P2 : Post [i64]}
    (h : lkCps lkCtorGetSpec (p, i, ()) P1 m) (hi : ∀ r, P1 r m → P2 r m) :
    lkCps lkCtorGetSpec (p, i, ()) P2 m :=
  let ⟨v, R, hm, hq⟩ := h; ⟨v, R, hm, hi _ hq⟩

private theorem ro_u8_imp {off : Nat} {p : BitVec 64} {m : Mem 64} {P1 P2 : Post [i32]}
    (h : lkCps (lkScalarU8GetSpec off) (p, ()) P1 m) (hi : ∀ r, P1 r m → P2 r m) :
    lkCps (lkScalarU8GetSpec off) (p, ()) P2 m :=
  let ⟨v, R, hm, hq⟩ := h; ⟨v, R, hm, hi _ hq⟩

private theorem expVoid_imp_mono {as : List Ty} {S1 S2 : Spec as [.bool, i32]}
    (hM : SpecMono S2) {args : Tup Val as} {m : Mem 64} {err : BitVec 32 → Mem 64 → Prop}
    {k1 k2 : Mem 64 → Prop}
    (hImp : ∀ P, S1 args m P (fun _ _ _ _ => False) → S2 args m P (fun _ _ _ _ => False))
    (h : lkExpVoidCps S1 args err k1 m) (hk : ∀ m', k1 m' → k2 m') :
    lkExpVoidCps S2 args err k2 m :=
  hM args m _ _ (fun _ _ _ _ => False) (fun _ _ _ _ => False) (hImp _ h) fun ⟨ok, e, ⟨⟩⟩ m' hq => by
    dsimp only at hq ⊢; cases ok
    · simp only [↓reduceIte] at hq ⊢; exact hq
    · simp only [Bool.true_eq_false, ↓reduceIte] at hq ⊢; exact hk m' hq

private theorem sfAddAx0_to_local {Ψ : CodeSpecEnv} (hΨm : CodeSpecMono Ψ)
    {rt pool env decl ops : BitVec 64} {chk : BitVec 32} {m : Mem 64}
    {Q : Post [.bool, i32]} {X : XPost}
    (hup : env ≠ 0#64 → ∃ R0, (cell64 (env + 48#64) 0#64 ⋆ R0) m)
    (h : lkLeanAddAxiomSpec Ψ sfExprCheckStructuralSortCleanSpec sfEnvStoreConst0Spec
      (rt, pool, env, decl, chk, ops, ()) m Q X) :
    sfLeanAddAxiomLocalSpec Ψ (rt, pool, env, decl, chk, ops, ()) m Q X := by
  dsimp only [lkLeanAddAxiomSpec, sfLeanAddAxiomLocalSpec] at h ⊢
  by_cases h0 : rt = 0#64 ∨ env = 0#64 ∨ decl = 0#64 ∨ isTaggedScalar decl = true
  · rw [ite_eq_left h0] at h ⊢; exact h
  rw [ite_eq_right h0] at h ⊢
  refine ro_tag_imp h fun ⟨k, ⟨⟩⟩ h1 => ?_; dsimp only at h1 ⊢
  by_cases hk : k ≠ 0#32; · rw [ite_eq_left hk] at h1 ⊢; exact h1
  rw [ite_eq_right hk] at h1 ⊢; refine ro_fg_imp h1 fun ⟨v, ⟨⟩⟩ h2 => ?_; dsimp only at h2 ⊢
  by_cases hc : chk ≠ 0#32
  · rw [ite_eq_left hc] at h2 ⊢
    refine ro_cg_imp h2 fun ⟨cv, ⟨⟩⟩ h3 => ro_u8_imp h3 fun ⟨iu, ⟨⟩⟩ hCv => ?_
    exact expVoid_imp_mono (sfLeanCheckConstantValLocalSpec_mono hΨm)
      (fun _ => lkLeanCheckConstantValSpec_to_sfLocal hup) hCv
      (fun _ hs => sfEnvStoreConst0_to_local hs)
  · rw [ite_eq_right hc] at h2 ⊢; exact sfEnvStoreConst0_to_local h2

private theorem sfAddDef0_to_local {Ψ : CodeSpecEnv} (hΨm : CodeSpecMono Ψ)
    {rt pool env decl ops : BitVec 64} {chk : BitVec 32} {m : Mem 64}
    {Q : Post [.bool, i32]} {X : XPost}
    (hup : env ≠ 0#64 → ∃ R0, (cell64 (env + 48#64) 0#64 ⋆ R0) m)
    (h : lkLeanAddDefnSpec Ψ sfExprCheckStructuralSortCleanSpec sfEnvStoreConst0Spec
      (rt, pool, env, decl, chk, ops, ()) m Q X) :
    sfLeanAddDefnLocalSpec Ψ (rt, pool, env, decl, chk, ops, ()) m Q X := by
  dsimp only [lkLeanAddDefnSpec, sfLeanAddDefnLocalSpec] at h ⊢
  by_cases h0 : rt = 0#64 ∨ env = 0#64 ∨ decl = 0#64 ∨ isTaggedScalar decl = true
  · rw [ite_eq_left h0] at h ⊢; exact h
  rw [ite_eq_right h0] at h ⊢
  refine ro_tag_imp h fun ⟨k, ⟨⟩⟩ h1 => ?_; dsimp only at h1 ⊢
  by_cases hk : k ≠ 1#32; · rw [ite_eq_left hk] at h1 ⊢; exact h1
  rw [ite_eq_right hk] at h1 ⊢
  refine ro_fg_imp h1 fun ⟨v, ⟨⟩⟩ h2 => ro_cg_imp h2 fun ⟨cv, ⟨⟩⟩ h3 =>
    ro_fg_imp h3 fun ⟨val, ⟨⟩⟩ h4 => ro_u8_imp h4 fun ⟨saf, ⟨⟩⟩ h5 => ?_
  dsimp only at h5 ⊢
  by_cases hs0 : saf = 0#32
  · rw [ite_eq_left hs0] at h5 ⊢
    by_cases hc : chk ≠ 0#32
    · rw [ite_eq_left hc] at h5 ⊢
      exact expVoid_imp_mono (sfLeanCheckConstantValLocalSpec_mono hΨm)
        (fun _ => lkLeanCheckConstantValSpec_to_sfLocal hup) h5
        (fun _ hs => expVoid_imp_mono sfEnvStoreConstLocalSpec_mono
          (fun _ => sfEnvStoreConst0_to_local) hs (fun _ hx => hx))
    · rw [ite_eq_right hc] at h5 ⊢
      exact expVoid_imp_mono sfEnvStoreConstLocalSpec_mono
        (fun _ => sfEnvStoreConst0_to_local) h5 (fun _ hx => hx)
  · rw [ite_eq_right hs0] at h5 ⊢
    by_cases hc : chk ≠ 0#32
    · rw [ite_eq_left hc] at h5 ⊢
      exact expVoid_imp_mono (sfLeanCheckConstantValLocalSpec_mono hΨm)
        (fun _ => lkLeanCheckConstantValSpec_to_sfLocal hup) h5
        (fun _ hv => expVoid_imp_mono (lkLeanCheckValHasTypeSpec_mono_s hΨm) (fun _ hx => hx) hv
          (fun _ hs => sfEnvStoreConst0_to_local hs))
    · rw [ite_eq_right hc] at h5 ⊢; exact sfEnvStoreConst0_to_local h5

private theorem lkCps_to_spec {a b : List Ty} {S : Spec a b} {xs : Tup Val a}
    {m : Mem 64} {K : Post b} (h : lkCps S xs K m) : S xs m K (fun _ _ _ _ => False) := h

private theorem spec_to_lkCps {a b : List Ty} {S : Spec a b} {xs : Tup Val a}
    {m : Mem 64} {K : Post b} (h : S xs m K (fun _ _ _ _ => False)) : lkCps S xs K m := h

private theorem tcCps_to_spec {a b : List Ty} {S : Spec a b} {xs : Tup Val a}
    {m : Mem 64} {K : Post b} (h : TypeChecker.EngineWpState.lkCps S xs K m) :
    S xs m K (fun _ _ _ _ => False) := h

private theorem spec_to_tcCps {a b : List Ty} {S : Spec a b} {xs : Tup Val a}
    {m : Mem 64} {K : Post b} (h : S xs m K (fun _ _ _ _ => False)) :
    TypeChecker.EngineWpState.lkCps S xs K m := h

private theorem expVoid_to_spec {a : List Ty} {S : Spec a [.bool, i32]} {xs : Tup Val a}
    {E : BitVec 32 → Mem 64 → Prop} {K : Mem 64 → Prop} {m : Mem 64}
    (h : lkExpVoidCps S xs E K m) :
    S xs m (fun (ok, e, ()) m' => if ok = false then E e m' else K m')
      (fun _ _ _ _ => False) := h

private theorem spec_to_expVoid {a : List Ty} {S : Spec a [.bool, i32]} {xs : Tup Val a}
    {E : BitVec 32 → Mem 64 → Prop} {K : Mem 64 → Prop} {m : Mem 64}
    (h : S xs m (fun (ok, e, ()) m' => if ok = false then E e m' else K m')
      (fun _ _ _ _ => False)) :
    lkExpVoidCps S xs E K m := h

private theorem lkTcIsPropSpec_mono_a {Ψ : CodeSpecEnv} (hΨm : CodeSpecMono Ψ) :
    SpecMono (Env.AddDeclProofs.lkTcIsPropSpec Ψ) := by
  rintro ⟨rt, ops, env, saf, ty, ⟨⟩⟩ m Q1 Q2 _ _ ⟨f, tc, oe, R1, hm1, hk1⟩ hi
  refine ⟨f, tc, oe, R1, hm1, fun mw hmw => hΨm _ _ _ _ _ _ _ (hk1 mw hmw) ?_⟩
  rintro ⟨r, ⟨⟩⟩ m1 ⟨e, R2, hm2, hbr⟩; refine ⟨e, R2, hm2, ?_⟩
  by_cases he : e ≠ 0#32
  · rw [ite_eq_left he] at hbr ⊢; exact hi _ _ hbr
  · rw [ite_eq_right he] at hbr ⊢; exact hi _ _ hbr

private theorem expBool_imp_mono {a : List Ty} {S : Spec a [.bool, .bool, i32]} (hM : SpecMono S)
    {xs : Tup Val a} {m : Mem 64} {E : BitVec 32 → Mem 64 → Prop}
    {K1 K2 : Bool → Mem 64 → Prop} (h : lkExpBoolCps S xs E K1 m)
    (hk : ∀ b m', K1 b m' → K2 b m') : lkExpBoolCps S xs E K2 m :=
  hM _ _ _ _ (fun _ _ _ _ => False) (fun _ _ _ _ => False) h fun ⟨ok, b, e, ⟨⟩⟩ m' hb => by
    dsimp only at hb ⊢; cases ok
    · simp only [↓reduceIte] at hb ⊢; exact hb
    · simp only [Bool.true_eq_false, ↓reduceIte] at hb ⊢; exact hk b m' hb

private theorem sfAddThm0_to_local {Ψ : CodeSpecEnv} (hΨm : CodeSpecMono Ψ)
    {rt pool env decl ops : BitVec 64} {chk : BitVec 32} {m : Mem 64}
    {Q : Post [.bool, i32]} {X : XPost}
    (hup : env ≠ 0#64 → ∃ R0, (cell64 (env + 48#64) 0#64 ⋆ R0) m)
    (h : lkLeanAddThmSpec Ψ sfExprCheckStructuralSortCleanSpec sfEnvStoreConst0Spec
      (rt, pool, env, decl, chk, ops, ()) m Q X) :
    sfLeanAddThmLocalSpec Ψ (rt, pool, env, decl, chk, ops, ()) m Q X := by
  dsimp only [lkLeanAddThmSpec, sfLeanAddThmLocalSpec] at h ⊢
  by_cases h0 : rt = 0#64 ∨ env = 0#64 ∨ decl = 0#64 ∨ isTaggedScalar decl = true
  · rw [ite_eq_left h0] at h ⊢; exact h
  rw [ite_eq_right h0] at h ⊢
  refine ro_tag_imp h fun ⟨k, ⟨⟩⟩ h1 => ?_; dsimp only at h1 ⊢
  by_cases hk : k ≠ 2#32; · rw [ite_eq_left hk] at h1 ⊢; exact h1
  rw [ite_eq_right hk] at h1 ⊢; refine ro_fg_imp h1 fun ⟨v, ⟨⟩⟩ h2 => ?_; dsimp only at h2 ⊢
  by_cases hc : chk ≠ 0#32
  · rw [ite_eq_left hc] at h2 ⊢
    by_cases ho : ops = 0#64; · rw [ite_eq_left ho] at h2 ⊢; exact h2
    rw [ite_eq_right ho] at h2 ⊢; rcases h2 with ⟨pF, Rp, hmp, hbr2⟩; refine ⟨pF, Rp, hmp, ?_⟩
    by_cases hp : pF = 0#64; · rw [ite_eq_left hp] at hbr2 ⊢; exact hbr2
    rw [ite_eq_right hp] at hbr2 ⊢
    refine ro_cg_imp hbr2 fun ⟨cv, ⟨⟩⟩ h3 => ro_fg_imp h3 fun ⟨ty, ⟨⟩⟩ h4 =>
      ro_fg_imp h4 fun ⟨val, ⟨⟩⟩ hCv => ?_
    refine expVoid_imp_mono (sfLeanCheckConstantValLocalSpec_mono hΨm)
      (fun _ => lkLeanCheckConstantValSpec_to_sfLocal hup) hCv fun m2 hIp =>
      expBool_imp_mono (lkTcIsPropSpec_mono_a hΨm) hIp fun isP m3 hbrI => ?_
    by_cases hri : isP = false
    · rw [ite_eq_left hri] at hbrI ⊢; exact hbrI
    · rw [ite_eq_right hri] at hbrI ⊢
      exact expVoid_imp_mono (lkLeanCheckValHasTypeSpec_mono_s hΨm) (fun _ hx => hx) hbrI
        (fun _ hs => sfEnvStoreConst0_to_local hs)
  · rw [ite_eq_right hc] at h2 ⊢; exact sfEnvStoreConst0_to_local h2

private theorem sfAddOpq0_to_local {Ψ : CodeSpecEnv} (hΨm : CodeSpecMono Ψ)
    {rt pool env decl ops : BitVec 64} {chk : BitVec 32} {m : Mem 64}
    {Q : Post [.bool, i32]} {X : XPost}
    (hup : env ≠ 0#64 → ∃ R0, (cell64 (env + 48#64) 0#64 ⋆ R0) m)
    (h : lkLeanAddOpaqueSpec Ψ sfExprCheckStructuralSortCleanSpec sfEnvStoreConst0Spec
      (rt, pool, env, decl, chk, ops, ()) m Q X) :
    sfLeanAddOpaqueLocalSpec Ψ (rt, pool, env, decl, chk, ops, ()) m Q X := by
  dsimp only [lkLeanAddOpaqueSpec, sfLeanAddOpaqueLocalSpec] at h ⊢
  by_cases h0 : rt = 0#64 ∨ env = 0#64 ∨ decl = 0#64 ∨ isTaggedScalar decl = true
  · rw [ite_eq_left h0] at h ⊢; exact h
  rw [ite_eq_right h0] at h ⊢
  refine ro_tag_imp h fun ⟨k, ⟨⟩⟩ h1 => ?_; dsimp only at h1 ⊢
  by_cases hk : k ≠ 3#32; · rw [ite_eq_left hk] at h1 ⊢; exact h1
  rw [ite_eq_right hk] at h1 ⊢; refine ro_fg_imp h1 fun ⟨v, ⟨⟩⟩ h2 => ?_; dsimp only at h2 ⊢
  by_cases hc : chk ≠ 0#32
  · rw [ite_eq_left hc] at h2 ⊢
    refine ro_cg_imp h2 fun ⟨cv, ⟨⟩⟩ h3 => ro_fg_imp h3 fun ⟨val, ⟨⟩⟩ hCv => ?_
    exact expVoid_imp_mono (sfLeanCheckConstantValLocalSpec_mono hΨm)
      (fun _ => lkLeanCheckConstantValSpec_to_sfLocal hup) hCv
      (fun _ hv => expVoid_imp_mono (lkLeanCheckValHasTypeSpec_mono_s hΨm) (fun _ hx => hx) hv
        (fun _ hs => sfEnvStoreConst0_to_local hs))
  · rw [ite_eq_right hc] at h2 ⊢; exact sfEnvStoreConst0_to_local h2

private theorem sf3bEnvAt_has_env_add_decl0 {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (hSP : ∀ Γ₀, EnvPostMono Γ₀ → EnvPostMono (semL2Plain Γ₀))
    (hS : ∀ Γ₀, EnvPostMono Γ₀ → EnvPostMono (semL2 Γ₀)) (modeV : Bool) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sf3bEnvAt L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro sf3bPreDeclHooks).Has
      "lk_env_add_decl"
      (sfEnvAddDecl0Spec (sf3bAdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)) := by
  have hD := sf3bEnvAt_has_add_decl_real_dispatch deps hSP hS modeV ro hL1Le hndRt
  obtain ⟨hAx, hDef, hThm, hOpq, hMut, hQuot⟩ :=
    sf3bEnvAt_add20_local_bundle deps hSP hS modeV ro hL1Le hndRt
  have hΨm := sf3bAdCode_codeSpecMono (L1Mod := L1Mod) (L2PlainMod := L2PlainMod) (L2Mod := L2Mod)
    hSP hS modeV ro
  rintro ⟨rt, pool, env, decl, chk, ops, ⟨⟩⟩ m Q X ⟨hup, hs⟩; refine hD _ m Q X ?_
  dsimp only [lkCWrapVoidSpec, lkLeanAddDeclSpec, lkLeanAddDeclDispatchSpec, lkCps] at hs ⊢
  by_cases h0 : rt = 0#64 ∨ env = 0#64 ∨ decl = 0#64; · rw [ite_eq_left h0] at hs ⊢; exact hs
  rw [ite_eq_right h0] at hs ⊢
  have hTag : ∀ {P1 P2 : Post [i32]},
      (∀ r, P1 r m → P2 r m) → lkObjTagSpec (decl, ()) m P1 (fun _ _ _ _ => False) →
      lkObjTagSpec (decl, ()) m P2 (fun _ _ _ _ => False) := fun hi ho => by
    dsimp only [lkObjTagSpec] at ho ⊢; by_cases hsc : isTaggedScalar decl = true
    · rw [ite_eq_left hsc] at ho ⊢; exact hi _ ho
    · rw [ite_eq_right hsc] at ho ⊢; rcases ho with ⟨hd, Rh, hm, hq⟩; exact ⟨hd, Rh, hm, hi _ hq⟩
  refine hTag (fun ⟨k, ⟨⟩⟩ h1 => ?_) hs; dsimp only at h1 ⊢
  by_cases hk4 : k = 4#32
  · rw [ite_eq_left hk4] at h1 ⊢
    by_cases hd9 : decl ≠ 9#64; · rw [ite_eq_left hd9] at h1 ⊢; exact h1
    rw [ite_eq_right hd9] at h1 ⊢; exact hQuot (sfEnvAddQuot0_to_quotWp hndRt) _ _ _ _ h1
  rw [ite_eq_right hk4] at h1 ⊢; by_cases hsc : isTaggedScalar decl = true
  · rw [ite_eq_left hsc] at h1 ⊢; exact h1
  rw [ite_eq_right hsc] at h1 ⊢
  by_cases hk0 : k = 0#32
  · rw [ite_eq_left hk0] at h1 ⊢; exact hAx _ _ _ _ (sfAddAx0_to_local hΨm hup h1)
  rw [ite_eq_right hk0] at h1 ⊢; by_cases hk1 : k = 1#32
  · rw [ite_eq_left hk1] at h1 ⊢; exact hDef _ _ _ _ (sfAddDef0_to_local hΨm hup h1)
  rw [ite_eq_right hk1] at h1 ⊢; by_cases hk2 : k = 2#32
  · rw [ite_eq_left hk2] at h1 ⊢; exact hThm _ _ _ _ (sfAddThm0_to_local hΨm hup h1)
  rw [ite_eq_right hk2] at h1 ⊢; by_cases hk3 : k = 3#32
  · rw [ite_eq_left hk3] at h1 ⊢; exact hOpq _ _ _ _ (sfAddOpq0_to_local hΨm hup h1)
  rw [ite_eq_right hk3] at h1 ⊢; by_cases hk5 : k = 5#32
  · rw [ite_eq_left hk5] at h1 ⊢; exact hMut _ _ _ _ h1
  rw [ite_eq_right hk5] at h1 ⊢; exact h1

public section

/-- Unconditional spec refinement `sfCheckDeclHooksInSpec ≤ S_declOut` (`lkSfCheckDeclHooksSpec`
on real `sfEnvAddDeclRealSpec`), enabling ONE single `hPre` to discharge BOTH `hPrePol` and
`hPreNoPol` in `lk_sf_check_arena_native_{modeV,plain}_hbody_castB_bridge`! -/
theorem sfCheckDeclHooksInSpec_le_realOut {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (hSP : ∀ Γ₀, EnvPostMono Γ₀ → EnvPostMono (semL2Plain Γ₀))
    (hS : ∀ Γ₀, EnvPostMono Γ₀ → EnvPostMono (semL2 Γ₀)) (modeV : Bool) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    ∀ xs m Q X,
      sfCheckDeclHooksInSpec ro (sf3bAdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
        xs m Q X →
      lkSfCheckDeclHooksSpec ro c0MheapMallocSpec c0MheapFreeSpec
        (sfEnvAddDeclRealSpec L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) xs m Q X := by
  have hAd0 := sf3bEnvAt_has_env_add_decl0 deps hSP hS modeV ro hL1Le hndRt
  have hAdM := sfEnvAddDeclRealSpec_mono (L1Mod := L1Mod) (L2PlainMod := L2PlainMod)
    (L2Mod := L2Mod) (semL2Plain := semL2Plain) hS modeV ro
  rintro ⟨rt, pool, st, decl, chk, hooks, ⟨⟩⟩ m Q X h
  dsimp only [sfCheckDeclHooksInSpec, lkSfCheckDeclHooksSpec, lkCps] at h ⊢
  by_cases h0 : rt = 0#64 ∨ st = 0#64; · rw [ite_eq_left h0] at h ⊢; exact h
  rw [ite_eq_right h0] at h ⊢; rcases h with ⟨envP, upEnv, R0, hm0, hbr⟩
  refine ⟨envP, upEnv, R0, hm0, ?_⟩
  by_cases hb : envP = 0#64 ∨ decl = 0#64 ∨ upEnv ≠ 0#64
  · rw [ite_eq_left hb] at hbr ⊢; exact hbr
  rw [ite_eq_right hb] at hbr ⊢
  refine c0MheapMallocSpec_mono_d2 _ _ _ _ _ _ hbr fun ⟨ctxRaw, ⟨⟩⟩ m1 h1 => ?_
  dsimp only at h1 ⊢; by_cases hcx : ctxRaw = 0#64; · rw [ite_eq_left hcx] at h1 ⊢; exact h1
  rw [ite_eq_right hcx] at h1 ⊢
  refine c0MheapMallocSpec_mono_d2 _ _ _ _ _ _ h1 fun ⟨opsRaw, ⟨⟩⟩ m2 h2 => ?_
  dsimp only at h2 ⊢; by_cases hop : opsRaw = 0#64; · rw [ite_eq_left hop] at h2 ⊢; exact h2
  rw [ite_eq_right hop] at h2 ⊢
  rcases h2 with ⟨p1, p2, p3, p4, p5, c0, c1, c2, c3, c4, c5, o0, o1, o2, o3, o4, o5, o6, o7, Rm,
    h1a, h2a, h3a, h4a, h5a, hm2, hk3⟩
  refine ⟨p1, p2, p3, p4, p5, c0, c1, c2, c3, c4, c5, o0, o1, o2, o3, o4, o5, o6, o7, Rm,
    h1a, h2a, h3a, h4a, h5a, hm2, fun m3 hm3 => ?_⟩
  exact hAdM _ _ _ _ (fun _ _ _ _ => False) _ (hAd0 _ _ _ _ (hk3 m3 hm3).2)
    fun ⟨rc, ⟨⟩⟩ m4 h4 => h4.1

/-- Unconditional `KeepMetaOnFrame` for `SfDeclStepExtFrame` keeping `[(40, ctxRaw), (216, st)]`:
both `ctxRaw` (via `lkSfCtxMem`) and `st` (via `sfTcStateInitMem_header`) reside directly inside
`SfDeclStepExtFrame` (`0` extra hypotheses!). -/
theorem sfKeepMetaOnFrame_ctxSt {rt pool envPtr st hooks ctxRaw opsRaw : BitVec 64}
    {RoFrame : Mem 64 → Prop} :
    KeepMetaOnFrame rt
      (SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt pool envPtr st hooks ctxRaw opsRaw
        RoFrame)
      (SfScratchOwned (sfScratchOwn rt) [(40#64, ctxRaw), (216#64, st)]) := by
  refine sfScratchOwn_keepMetaOnFrame fun bp hbp mF hmF => ?_
  rcases List.mem_cons.mp hbp with rfl | hbp1
  · have h1 : ((fun m => ∃ (mR fu : BitVec 64) (lE pC : BitVec 32),
        lkSfCtxMem ctxRaw st hooks mR fu lE pC m) ⋆
        (sfTcStateInitMem st rt pool envPtr ⋆ sfScratchPad 40#64 ctxRaw ⋆
          sfScratchPad 56#64 opsRaw ⋆ RoFrame)) mF := by
      dsimp only [SfDeclStepExtFrame] at hmF; fperm hmF
    exact sep_mem_of_left_a h1 fun _ ⟨_, _, _, _, hc⟩ =>
      region_mem_base_a (by decide) (lkSfCtxMem_to_region hc)
  · rcases List.mem_singleton.mp hbp1 with rfl
    have h1 : (sfTcStateInitMem st rt pool envPtr ⋆
        ((fun m => ∃ (mR fu : BitVec 64) (lE pC : BitVec 32),
          lkSfCtxMem ctxRaw st hooks mR fu lE pC m) ⋆
         sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 56#64 opsRaw ⋆ RoFrame)) mF := by
      dsimp only [SfDeclStepExtFrame] at hmF; fperm hmF
    exact sep_mem_of_left_a h1 fun _ hs =>
      let ⟨Rs, hRs⟩ := sfTcStateInitMem_header hs
      sep_mem_of_left_a (by fperm hRs : (cell64 st rt ⋆
        (cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envPtr ⋆ Rs)) _) fun _ hc =>
        cell64_mem_base_a hc

end

-- Direct `SF-3a` extern unwrappers for `sfRealC0AddDeclCoreExtEnv`
private theorem not_mem_fullFns_a {f : Sym}
    (h : (lkAddDeclIndFullFns.map Fn.name).contains f = false) :
    f ∉ lkAddDeclIndFullFns.map Fn.name := fun hm => by
  rw [List.contains_iff_mem.mpr hm] at h; cases h

private theorem sfExt_unwrap_struct {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt e : BitVec 64} {m : Mem 64} {Q : Post [i32]}
    (h : cSpec (lkFullLayer3Base sfRealC0AddDeclCoreExtEnv Ψ ro) "lk_expr_check_structural" t2 [i32]
      (rt, e, ()) m Q (fun _ _ _ _ => False)) :
    sfExprCheckStructuralSortCleanSpec (rt, e, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨Q', hE, hQ'⟩ := lkFullLayer3Base_unwrap_extern (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h
  rcases hE with ⟨_, hs⟩ | ⟨hne, _⟩
  · exact sfExprCheckStructuralSortCleanSpec_mono_s _ _ _ _ (fun _ _ _ _ => False) _ hs hQ'
  · exact absurd ⟨rfl, rfl, rfl⟩ hne

private theorem sfExt_enter_struct {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt e : BitVec 64} {m : Mem 64} {Q : Post [i32]}
    (h : sfExprCheckStructuralSortCleanSpec (rt, e, ()) m Q (fun _ _ _ _ => False)) :
    cSpec (lkFullLayer3Base sfRealC0AddDeclCoreExtEnv Ψ ro) "lk_expr_check_structural" t2 [i32]
      (rt, e, ()) m Q (fun _ _ _ _ => False) :=
  lkFullLayer3Base_enter_extern (not_mem_fullFns_a (by t_kernel_rfl)) (Or.inl ⟨⟨rfl, rfl, rfl⟩, h⟩)

private theorem sfExt_unwrap_upd {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt pool env ci : BitVec 64} {m : Mem 64} {Q : Post [i32]}
    (h : cSpec (lkFullLayer3Base sfRealC0AddDeclCoreExtEnv Ψ ro) "lk_env_update_clean_single"
      t4 [i32]
      (rt, pool, env, ci, ()) m Q (fun _ _ _ _ => False)) :
    sfEnvUpdateCleanSingleDefnSort01Spec (rt, pool, env, ci, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨Q', hE, hQ'⟩ := lkFullLayer3Base_unwrap_extern (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h
  rcases hE with ⟨⟨he, _, _⟩, _⟩ | ⟨_, h2⟩; · exact absurd he (by decide)
  rcases h2 with ⟨_, hs⟩ | ⟨hne, _⟩
  · exact sfEnvUpdateCleanSingleDefnSort01Spec_mono_s _ _ _ _ (fun _ _ _ _ => False) _ hs hQ'
  · exact absurd ⟨rfl, rfl, rfl⟩ hne

private theorem sfExt_enter_upd {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt pool env ci : BitVec 64} {m : Mem 64} {Q : Post [i32]}
    (h : sfEnvUpdateCleanSingleDefnSort01Spec (rt, pool, env, ci, ()) m Q (fun _ _ _ _ => False)) :
    cSpec (lkFullLayer3Base sfRealC0AddDeclCoreExtEnv Ψ ro) "lk_env_update_clean_single" t4 [i32]
      (rt, pool, env, ci, ()) m Q (fun _ _ _ _ => False) :=
  lkFullLayer3Base_enter_extern (not_mem_fullFns_a (by t_kernel_rfl))
    (Or.inr ⟨fun hx => absurd hx.1 (by decide), Or.inl ⟨⟨rfl, rfl, rfl⟩, h⟩⟩)

private theorem sfExt_unwrap_findRt {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt pool env nm : BitVec 64} {m : Mem 64} {Q : Post [i64]}
    (h : cSpec (lkFullLayer3Base sfRealC0AddDeclCoreExtEnv Ψ ro) "lk_env_find_rt" t4 t1
      (rt, pool, env, nm, ()) m Q (fun _ _ _ _ => False)) :
    sfEnvFindRtLocalSpec (rt, pool, env, nm, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨Q', hE, hQ'⟩ := lkFullLayer3Base_unwrap_extern (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h
  rcases hE with ⟨⟨he, _, _⟩, _⟩ | ⟨_, h2⟩; · exact absurd he (by decide)
  rcases h2 with ⟨⟨he, _, _⟩, _⟩ | ⟨_, h3⟩; · exact absurd he (by decide)
  rcases h3 with ⟨_, hs⟩ | ⟨hne, _⟩
  · exact sfEnvFindRtLocalSpec_mono _ _ _ _ (fun _ _ _ _ => False) _ hs hQ'
  · exact absurd ⟨rfl, rfl, rfl⟩ hne

private theorem sfExt_enter_findRt {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt pool env nm : BitVec 64} {m : Mem 64} {Q : Post [i64]}
    (h : sfEnvFindRtLocalSpec (rt, pool, env, nm, ()) m Q (fun _ _ _ _ => False)) :
    cSpec (lkFullLayer3Base sfRealC0AddDeclCoreExtEnv Ψ ro) "lk_env_find_rt" t4 t1
      (rt, pool, env, nm, ()) m Q (fun _ _ _ _ => False) :=
  lkFullLayer3Base_enter_extern (not_mem_fullFns_a (by t_kernel_rfl))
    (Or.inr ⟨fun hx => absurd hx.1 (by decide),
      Or.inr ⟨fun hx => absurd hx.1 (by decide), Or.inl ⟨⟨rfl, rfl, rfl⟩, h⟩⟩⟩)

private theorem sfCVal_convert_struct {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {den : Env.InductiveCicBridge.LkHeapDen} {addrs : LkTcCallbackAddrs}
    {rt pool envPtr cvalPtr opsPtr : BitVec 64} {env : Spec.VEnv} {lkenv : LkEnv}
    {cv : LkConstantVal}
    (hfh : CValHeapFaithful den addrs
      (cSpec (lkFullLayer3Base sfRealC0AddDeclCoreExtEnv Ψ ro) "lk_expr_check_structural" t2 [i32])
      rt pool envPtr cvalPtr opsPtr env lkenv cv) :
    CValHeapFaithful den addrs sfExprCheckStructuralSortCleanSpec
      rt pool envPtr cvalPtr opsPtr env lkenv cv where
  ops_slot := hfh.ops_slot
  own_nil := hfh.own_nil
  err_zero_stable := hfh.err_zero_stable
  cval_fields := hfh.cval_fields
  cval_lps_ty := hfh.cval_lps_ty
  check_name_faithful := hfh.check_name_faithful
  check_dup_faithful := hfh.check_dup_faithful
  struct_faithful := fun hEnv hE hS =>
    sfExt_unwrap_struct (hfh.struct_faithful hEnv hE (sfExt_enter_struct hS))
  expr_data_faithful := hfh.expr_data_faithful
  dec_preserves_env := hfh.dec_preserves_env
  ty_denV := hfh.ty_denV

private theorem sfStore0_walk_local {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {den : Env.InductiveCicBridge.LkHeapDen} {rt pool envPtr declPtr : BitVec 64}
    {lkenv : LkEnv} {ci : LkConstInfo} {m1 : Mem 64} {Q2 Q2' : Post [.bool, i32]}
    (hAddF : AddConstFaithful den rt pool envPtr declPtr lkenv ci)
    (hUpdF : CleanUpdFaithful den
      (cSpec (lkFullLayer3Base sfRealC0AddDeclCoreExtEnv Ψ ro) "lk_env_update_clean_single"
        t4 [i32])
      rt pool envPtr declPtr)
    (hEnv1 : den.denEnv m1 envPtr lkenv) (hFresh : lkenv.find? ci.name = none)
    (hErr : ∀ e m', e ≠ 0#32 → Q2 (false, e, ()) m' → Q2' (false, e, ()) m')
    (hOk : ∀ lkenv' m', den.denEnv m' envPtr lkenv' → lkenv.addConst ci = some lkenv' →
      Q2 (true, 0#32, ()) m' → Q2' (true, 0#32, ()) m')
    (hSpec : sfEnvStoreConst0Spec (rt, pool, envPtr, declPtr, 1#32, ()) m1 Q2
      (fun _ _ _ _ => False)) :
    sfEnvStoreConstLocalSpec (rt, pool, envPtr, declPtr, 1#32, ()) m1 Q2'
      (fun _ _ _ _ => False) := by
  dsimp only [sfEnvStoreConst0Spec, sfEnvStoreConstLocalSpec, lkEnvStoreConstSpec, lkCps] at hSpec ⊢
  rw [ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32)] at hSpec ⊢
  rcases hSpec with ⟨hrt, henv, hup, hIns⟩
  refine sfEnvAddConstLocalSpec_mono _ _ _ _ (fun _ _ _ _ => False) _
    (lkEnvInsertCore_to_sfLocal hrt henv hup (hAddF hEnv1 hFresh hIns)) ?_
  rintro ⟨rc, ⟨⟩⟩ m2 ⟨hq, hres⟩; dsimp only at hq ⊢
  by_cases hrc : rc ≠ 0#32
  · rw [ite_eq_left hrc] at hq ⊢
    exact hErr (lkQuotErrOfEnvRc rc) m2 (lkQuotErrOfEnvRc_ne_zero hrc) hq
  · have hrc0 : rc = 0#32 := Classical.not_not.mp hrc; subst hrc0
    rw [ite_eq_right (by decide), ite_eq_left (by decide)] at hq ⊢
    obtain ⟨lkenv', hDen', hAddLk⟩ := hres rfl
    exact sfEnvUpdateCleanSingleDefnSort01Spec_mono_s _ _ _ _ (fun _ _ _ _ => False) _
      (sfExt_unwrap_upd (hUpdF hDen' (sfExt_enter_upd hq))) fun _ m3 ⟨hq2, hDen3⟩ =>
        hOk lkenv' m3 hDen3 hAddLk hq2

private theorem sfAddDeclCastB_defn8_a {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {nm : VName} {uv : Nat}
    {ty' val' : VExpr} {okVal : List Nat → Prop}
    (hSubLE : budSub.okConst = bud.okConst ∧ ∀ df us, budSub.okDefEq df us → bud.okDefEq df us)
    (hFreshV : env.constants nm = none) (hHooks : RespectsStdHooks (.defn nm uv ty' val'))
    (hTyWf : ty'.WF uv 0) (hValWf : val'.WF uv 0)
    (hTyUses : ty'.hasConst (fun n => (env.constants n).isNone) = false)
    (hValUses : val'.hasConst (fun n => (env.constants n).isNone) = false)
    (hValB : ∀ us, us.length = uv → okVal us →
      HasTypeCastB (fun k => k ≤ 8) bud env oc uv (fun i => us.getD i 0) [] val' ty') :
    AddDeclCastB (fun k => k ≤ 8) budSub bud env oc (.defn nm uv ty' val')
      (budDefn8Sub budSub nm uv ty' val' okVal) (budDefn8 bud nm uv ty' val' okVal)
      ((env.addConstRaw nm ⟨uv, ty'⟩).addDefEq ⟨uv, .const nm (VLevel.params uv), val', ty'⟩) :=
  .defn hFreshV hHooks hTyWf hValWf hTyUses hValUses
    (by funext c us; simp only [budDefn8Sub, budDefn8, hSubLE.1])
    (fun d us ⟨hne, hok⟩ => by simp only [budDefn8, ite_eq_right hne]; exact hSubLE.2 d us hok)
    (fun c us hne hok => by dsimp only [budDefn8] at hok; rwa [ite_eq_right hne] at hok)
    (fun d us hne hok => by dsimp only [budDefn8] at hok; rwa [ite_eq_right hne] at hok)
    (fun _ _ _ ⟨_, hok⟩ => hok)
    (fun us hlen hok => hValB us hlen (hok.elim
      (fun hc => by dsimp only [budDefn8] at hc; rwa [ite_eq_left rfl] at hc)
      (fun hd => by dsimp only [budDefn8] at hd; rwa [ite_eq_left rfl] at hd)))
    (fun _ _ ⟨hne, _⟩ => False.elim (hne rfl))

private theorem sfEnvAddQuot0_castB_of_env (Γ : Env)
    (hPM : EnvPostMono Γ) (hXF : EnvXFree Γ)
    (hConjG : ∀ f a b xs m Q₁ Q₂ X₁ X₂, Γ f a b xs m Q₁ X₁ → Γ f a b xs m Q₂ X₂ →
      Γ f a b xs m (fun r m' => Q₁ r m' ∧ Q₂ r m')
        (fun g cs ys m' => X₁ g cs ys m' ∧ X₂ g cs ys m'))
    (hInc : Γ.Has "lk_inc" lkIncSpec) (hDec : Γ.Has "lk_dec" lkDecCoreSpec)
    (hCons : Γ.Has "lk_list_cons" lkListConsSpec)
    (hParam : Γ.Has "lk_level_mk_param" lkLevelMkParamSpec)
    (hIsQ : Γ.Has "lk_env_is_quot_init" lkSfEnvIsQuotInitSpec)
    (hMarkQ : Γ.Has "lk_env_mark_quot_init" lkEnvMarkQuotInitSpec)
    (hIsCl : Γ.Has "lk_env_is_entry_clean" lkEnvIsEntryCleanSpec)
    (hMk4 : Γ.Has "lk_env_mark_quot_clean4" lkEnvMarkQuotClean4Spec)
    (hEr : Γ.Has "lk_env_erase" lkEnvEraseSpec)
    (hLps : Γ.Has "lk_quot_mk_lps_uv" lkQuotMkLpsUVSpec)
    (hTy : Γ.Has "lk_quot_mk_type" lkQuotMkTypeSpec)
    (hMk : Γ.Has "lk_quot_mk_mk_type" lkQuotMkMkTypeSpec)
    (hLf : Γ.Has "lk_quot_mk_lift_type" lkQuotMkLiftTypeSpec)
    (hIn : Γ.Has "lk_quot_mk_ind_type" lkQuotMkIndTypeSpec)
    (hFr : Γ.Has "lean__quot_check_fresh" sfQuotCheckFreshLocalSpec)
    (hAd : Γ.Has "lean__quot_add_const" (lkQuotAddConstExpSpec sfEnvAddConstLocalSpec))
    (hNmE : Γ.Has "lean__quot_mk_name_exp" lkQuotMkNameExpSpec)
    (hCiE : Γ.Has "lean__quot_mk_cinfo_exp" lkQuotMkCinfoExpSpec)
    (hChk : Γ.Has "lean__check_eq_type" (lkLeanCheckEqTypeSpec lkExprEqvSpec sfEnvFindRtLocalSpec))
    {S_eqv S_add : Spec t4 [i32]} {S_findRt : Spec t4 t1}
    (hEqvM : SpecMono S_eqv) (hAddM : SpecMono S_add) (hFindM : SpecMono S_findRt)
    (hChkCert : Γ.Has "lean__check_eq_type" (lkLeanCheckEqTypeSpec S_eqv S_findRt))
    (hAddUnw : ∀ xs m P, S_add xs m P (fun _ _ _ _ => False) →
      ∃ Q3, lkEnvInsertCoreSpec (xs.1, xs.2.1, xs.2.2.1, xs.2.2.2.1, 0#32, ()) m Q3
        (fun _ _ _ _ => False) ∧ ∀ r m', Q3 r m' → P r m')
    {den : Env.InductiveCicBridge.LkHeapDen} {rt pool envPtr : BitVec 64} {lkenv : LkEnv}
    {m : Mem 64} {Q : Post [i32]}
    (hqf : QuotHeapFaithful den S_eqv S_add S_findRt rt pool envPtr lkenv)
    (hDen : den.denEnv m envPtr lkenv)
    (hPre1 : lkCps (sfLeanEnvAddQuotGenSpec sfEnvIsQuotInit0Spec sfQuotCheckFresh0Spec
      sfEnvAddConst0Spec) (rt, pool, envPtr, ())
      (fun (ok, err, ()) m' => Q (if ok then 0#32 else err, ()) m') m)
    (hPreC : lkEnvAddQuotSpec S_eqv S_add S_findRt
      (rt, pool, envPtr, ()) m Q (fun _ _ _ _ => False)) :
    Func.wp Γ lean__env_add_quot.body (rt, pool, envPtr, ()) m
      (fun (ok, err, ()) m' =>
        Q (if ok then 0#32 else err, ()) m' ∧
        ((if ok then 0#32 else err) = 0#32 →
          ∃ lkenv', den.denEnv m' envPtr lkenv' ∧ lkEnvAddQuotPure lkenv = .ok lkenv'))
      (fun _ _ _ _ => False) := by
  have hCert := lkEnvAddQuotSpec_cic_sound hqf hDen hPreC
  let sfFreshCE0 : Spec [i64, i64, i64, i64] [.bool, i32] := fun (r, p, e, n, ()) m0 P0 _ =>
    (e ≠ 0#64 → ∃ R0, (cell64 (e + 48#64) 0#64 ⋆ R0) m0) ∧
    sfQuotCheckFreshLocalSpec (r, p, e, n, ()) m0 P0 (fun _ _ _ _ => False)
  let sfAddCE0 : Spec [i64, i64, i64, i64] [.bool, i32] := fun (r, p, e, c, ()) m0 P0 _ =>
    r ≠ 0#64 ∧ e ≠ 0#64 ∧ (∃ R0, (cell64 (e + 48#64) 0#64 ⋆ R0) m0) ∧
    lkQuotAddConstExpSpec sfEnvAddConstLocalSpec (r, p, e, c, ()) m0 P0 (fun _ _ _ _ => False)
  let Γ₁ : Env := fun f a b xs m0 P0 X0 =>
    if f = "lk_env_is_quot_init" then ∃ (ha : a = [i64]) (hb : b = [i32]),
      sfEnvIsQuotInit0Spec (ha ▸ xs) m0 (hb ▸ P0) X0
    else if f = "lean__quot_check_fresh" then
      ∃ (ha : a = [i64, i64, i64, i64]) (hb : b = [.bool, i32]),
        sfFreshCE0 (ha ▸ xs) m0 (hb ▸ P0) X0
    else if f = "lean__quot_add_const" then
      ∃ (ha : a = [i64, i64, i64, i64]) (hb : b = [.bool, i32]),
        sfAddCE0 (ha ▸ xs) m0 (hb ▸ P0) X0
    else Γ f a b xs m0 P0 X0
  let Γ₂ : Env := fun f a b xs m0 P0 X0 =>
    if f = "lk_env_is_quot_init" then ∃ (ha : a = [i64]) (hb : b = [i32]),
      lkEnvIsQuotInitSpec (ha ▸ xs) m0 (hb ▸ P0) X0
    else if f = "lean__quot_check_fresh" then
      ∃ (ha : a = [i64, i64, i64, i64]) (hb : b = [.bool, i32]),
        lkQuotCheckFreshSpec (ha ▸ xs) m0 (hb ▸ P0) X0
    else if f = "lean__quot_add_const" then
      ∃ (ha : a = [i64, i64, i64, i64]) (hb : b = [.bool, i32]),
        lkQuotAddConstExpSpec S_add (ha ▸ xs) m0 (hb ▸ P0) X0
    else if f = "lean__check_eq_type" then ∃ (ha : a = [i64, i64, i64]) (hb : b = [.bool, i32]),
      lkLeanCheckEqTypeSpec S_eqv S_findRt (ha ▸ xs) m0 (hb ▸ P0) X0
    else Γ f a b xs m0 P0 X0
  have h1PM : EnvPostMono Γ₁ := by
    intro f a b xs m0 P1 P2 X0 hP h; dsimp only [Γ₁] at h ⊢
    by_cases c1 : f = "lk_env_is_quot_init"
    · rw [ite_eq_left c1] at h ⊢; rcases h with ⟨rfl, rfl, h1, h2, h3⟩
      exact ⟨rfl, rfl, h1, h2, lkEnvIsQuotInitSpec_mono _ _ _ _ X0 X0 h3 hP⟩
    rw [ite_eq_right c1] at h ⊢
    by_cases c2 : f = "lean__quot_check_fresh"
    · rw [ite_eq_left c2] at h ⊢; rcases h with ⟨rfl, rfl, h1, h2⟩
      exact ⟨rfl, rfl, h1,
        sfQuotCheckFreshLocalSpec_mono _ _ _ _ (fun _ _ _ _ => False) (fun _ _ _ _ => False) h2 hP⟩
    rw [ite_eq_right c2] at h ⊢
    by_cases c3 : f = "lean__quot_add_const"
    · rw [ite_eq_left c3] at h ⊢; rcases h with ⟨rfl, rfl, h1, h2, h3, h4⟩
      exact ⟨rfl, rfl, h1, h2, h3, sfEnvAddConstLocalSpec_mono _ _ _ _ (fun _ _ _ _ => False)
        (fun _ _ _ _ => False) h4 fun ⟨rc, ⟨⟩⟩ m' hr => by
          dsimp only at hr ⊢
          by_cases hrc : rc ≠ 0#32
          · rw [ite_eq_left hrc] at hr ⊢; exact hP _ _ hr
          · rw [ite_eq_right hrc] at hr ⊢; exact hP _ _ hr⟩
    rw [ite_eq_right c3] at h ⊢; exact hPM f a b xs m0 P1 P2 X0 hP h
  have h1XF : EnvXFree Γ₁ := by
    intro f a b xs m0 P0 X1 X2 h; dsimp only [Γ₁] at h ⊢
    by_cases c1 : f = "lk_env_is_quot_init"
    · rw [ite_eq_left c1] at h ⊢; rcases h with ⟨rfl, rfl, h1, h2, h3⟩; exact ⟨rfl, rfl, h1, h2, h3⟩
    rw [ite_eq_right c1] at h ⊢
    by_cases c2 : f = "lean__quot_check_fresh"
    · rw [ite_eq_left c2] at h ⊢; rcases h with ⟨rfl, rfl, h1⟩; exact ⟨rfl, rfl, h1⟩
    rw [ite_eq_right c2] at h ⊢
    by_cases c3 : f = "lean__quot_add_const"
    · rw [ite_eq_left c3] at h ⊢; rcases h with ⟨rfl, rfl, h1⟩; exact ⟨rfl, rfl, h1⟩
    rw [ite_eq_right c3] at h ⊢; exact hXF f a b xs m0 P0 X1 X2 h
  have hWp1 : Func.wp Γ₁ lean__env_add_quot.body (rt, pool, envPtr, ()) m
      (fun (ok, err, ()) m' => Q (if ok then 0#32 else err, ()) m') (fun _ _ _ _ => False) :=
    sf_lean__env_add_quot_gen_wp Γ₁ h1PM h1XF sfEnvIsQuotInit0Spec sfQuotCheckFresh0Spec
      sfEnvAddConst0Spec
      (fun _ _ _ _ h => hInc _ _ _ _ h) (fun _ _ _ _ h => hDec _ _ _ _ h)
      (fun _ _ _ _ h => hCons _ _ _ _ h) (fun _ _ _ _ h => hParam _ _ _ _ h)
      (fun _ _ _ _ h => ⟨rfl, rfl, h⟩) (fun _ _ _ _ h => hMarkQ _ _ _ _ h)
      (fun _ _ _ _ h => hIsCl _ _ _ _ h) (fun _ _ _ _ h => hMk4 _ _ _ _ h)
      (fun _ _ _ _ h => hEr _ _ _ _ h) (fun _ _ _ _ h => hLps _ _ _ _ h)
      (fun _ _ _ _ h => hTy _ _ _ _ h) (fun _ _ _ _ h => hMk _ _ _ _ h)
      (fun _ _ _ _ h => hLf _ _ _ _ h) (fun _ _ _ _ h => hIn _ _ _ _ h)
      (fun ⟨_, _, _, _, ⟨⟩⟩ _ _ _ h => ⟨rfl, rfl, h.1, lkEnvFindRaw_to_sfLocal h.1 h.2⟩)
      (fun ⟨_, _, _, _, ⟨⟩⟩ _ _ _ h => ⟨rfl, rfl, h.1, h.2.1, h.2.2.1,
        lkEnvInsertCore_to_sfLocal h.1 h.2.1 h.2.2.1 h.2.2.2⟩)
      (fun _ _ _ _ h => hNmE _ _ _ _ h) (fun _ _ _ _ h => hCiE _ _ _ _ h)
      (fun _ _ _ _ h => hChk _ _ _ _ h) _ _ _ _ hPre1
  have hWp2 : Func.wp Γ₂ lean__env_add_quot.body (rt, pool, envPtr, ()) m
      (fun (ok, err, ()) m' =>
        Q (if ok then 0#32 else err, ()) m' ∧
        ((if ok then 0#32 else err) = 0#32 →
          ∃ lkenv', den.denEnv m' envPtr lkenv' ∧ lkEnvAddQuotPure lkenv = .ok lkenv'))
      (fun _ _ _ _ => False) :=
    lean__env_add_quot_wp Γ₂ S_eqv S_add S_findRt hEqvM hAddM hFindM
      (fun _ _ _ _ h => hInc _ _ _ _ h) (fun _ _ _ _ h => hDec _ _ _ _ h)
      (fun _ _ _ _ h => hCons _ _ _ _ h) (fun _ _ _ _ h => hParam _ _ _ _ h)
      (fun _ _ _ _ h => ⟨rfl, rfl, h⟩) (fun _ _ _ _ h => hMarkQ _ _ _ _ h)
      (fun _ _ _ _ h => hIsCl _ _ _ _ h) (fun _ _ _ _ h => hMk4 _ _ _ _ h)
      (fun _ _ _ _ h => hEr _ _ _ _ h) (fun _ _ _ _ h => hLps _ _ _ _ h)
      (fun _ _ _ _ h => hTy _ _ _ _ h) (fun _ _ _ _ h => hMk _ _ _ _ h)
      (fun _ _ _ _ h => hLf _ _ _ _ h) (fun _ _ _ _ h => hIn _ _ _ _ h)
      (fun _ _ _ _ h => ⟨rfl, rfl, h⟩) (fun _ _ _ _ h => ⟨rfl, rfl, h⟩)
      (fun _ _ _ _ h => hNmE _ _ _ _ h) (fun _ _ _ _ h => hCiE _ _ _ _ h)
      (fun _ _ _ _ h => ⟨rfl, rfl, h⟩) _ _ _ _ hCert
  have hConj : ∀ f a b xs m0 Q₁ Q₂ X₁ X₂,
      Γ₁ f a b xs m0 Q₁ X₁ → Γ₂ f a b xs m0 Q₂ X₂ →
      Γ f a b xs m0 (fun r m' => Q₁ r m' ∧ Q₂ r m')
        (fun g cs ys m' => X₁ g cs ys m' ∧ X₂ g cs ys m') := by
    intro f a b xs m0 Q₁ Q₂ X₁ X₂ h1 h2; dsimp only [Γ₁, Γ₂] at h1 h2
    by_cases c1 : f = "lk_env_is_quot_init"
    · rw [ite_eq_left c1] at h1 h2; subst c1
      rcases h1 with ⟨rfl, rfl, hne, hup, hI1⟩; rcases h2 with ⟨_, _, hI2⟩
      exact hConjG _ _ _ _ _ _ _ _ _
        (hIsQ _ _ _ _ (lkEnvIsQuotInit_to_sfLocal hne hup hI1))
        (hIsQ _ _ _ _ (lkEnvIsQuotInit_to_sfLocal hne hup hI2))
    rw [ite_eq_right c1] at h1 h2
    by_cases c2 : f = "lean__quot_check_fresh"
    · rw [ite_eq_left c2] at h1 h2; subst c2
      rcases h1 with ⟨rfl, rfl, h1⟩; rcases h2 with ⟨_, _, hF2⟩
      rcases xs with ⟨r, p, e, n, ⟨⟩⟩; rcases h1 with ⟨hup, hF1⟩
      exact hConjG _ _ _ _ _ _ _ _ _
        (hFr _ _ _ _ hF1)
        (hFr _ _ _ _ (lkEnvFindRaw_to_sfLocal (pool := p) (X := fun _ _ _ _ => False) hup hF2))
    rw [ite_eq_right c2] at h1 h2
    by_cases c3 : f = "lean__quot_add_const"
    · rw [ite_eq_left c3] at h1 h2; subst c3
      rcases h1 with ⟨rfl, rfl, h1⟩; rcases h2 with ⟨_, _, hAdd⟩
      rcases xs with ⟨r, p, e, c, ⟨⟩⟩; rcases h1 with ⟨hrt, henv, hup, hA1⟩
      obtain ⟨Q3, hIns2, hQ3⟩ := hAddUnw (r, p, e, c, ()) m0 _ hAdd
      have hA2 : lkQuotAddConstExpSpec sfEnvAddConstLocalSpec (r, p, e, c, ()) m0 Q₂
          (fun _ _ _ _ => False) :=
        sfEnvAddConstLocalSpec_mono _ _ _ _ (fun _ _ _ _ => False) (fun _ _ _ _ => False)
          (lkEnvInsertCore_to_sfLocal hrt henv hup hIns2) hQ3
      exact hConjG _ _ _ _ _ _ _ _ _ (hAd _ _ _ _ hA1) (hAd _ _ _ _ hA2)
    rw [ite_eq_right c3] at h1 h2
    by_cases c4 : f = "lean__check_eq_type"
    · rw [ite_eq_left c4] at h2; subst c4; rcases h2 with ⟨rfl, rfl, hC2⟩
      exact hConjG _ _ _ _ _ _ _ _ _ h1 (hChkCert _ _ _ _ hC2)
    rw [ite_eq_right c4] at h2; exact hConjG _ _ _ _ _ _ _ _ _ h1 h2
  exact wp_mono (fun _ _ h => h.2) (fun _ _ _ _ hx => hx.1) _ m
    (func_wp_conj_of_env hConj lean__env_add_quot_wf hWp1 hWp2)

private theorem sfEnvAddQuot0_castB_sound (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {Ψ : RoState → CodeSpecEnv} {ro : RoState} {den : Env.InductiveCicBridge.LkHeapDen}
    {rt pool envPtr : BitVec 64} {lkenv : LkEnv} {m : Mem 64} {Q : Post [i32]}
    (hqf : QuotHeapFaithful den
      (cSpec (lkFullLayer3Base sfRealC0AddDeclCoreExtEnv Ψ ro) "lk_expr_eqv" t4 [i32])
      (cSpec (lkFullLayer3Base sfRealC0AddDeclCoreExtEnv Ψ ro) "lk_env_add_const" t4 [i32])
      (cSpec (lkFullLayer3Base sfRealC0AddDeclCoreExtEnv Ψ ro) "lk_env_find_rt" t4 t1)
      rt pool envPtr lkenv)
    (hDen : den.denEnv m envPtr lkenv)
    (hPre0 : sfEnvAddQuot0Spec (rt, pool, envPtr, ()) m Q (fun _ _ _ _ => False)) :
    sfQuotWpEnv "lk_env_add_quot" [i64, i64, i64] [i32] (rt, pool, envPtr, ()) m
      (fun (rc, ()) m' =>
        Q (rc, ()) m' ∧
        (rc = 0#32 → ∃ lkenv', den.denEnv m' envPtr lkenv' ∧ lkEnvAddQuotPure lkenv = .ok lkenv'))
      (fun _ _ _ _ => False) := by
  let Γb := lkFullLayer3Base sfRealC0AddDeclCoreExtEnv Ψ ro
  have hCSm : ∀ {f : Sym} {a b : List Ty}, SpecMono (cSpec Γb f a b) :=
    fun _ _ _ _ _ _ ⟨Q', h', hq'⟩ hi => ⟨Q', h', fun r m' hx => hi r m' (hq' r m' hx)⟩
  obtain ⟨hInc, hDec, hCons, hParam, hIsQ, hMarkQ, hIsCl, hMk4, hEr, hLps, hTy, hMk, hLf, hIn,
    hFr, hAd, hNmE, hCiE, hChk, hEqv, hFindRt⟩ := sfQuotWp_quot_deps_bundle hnd
  have hChkCert : sfQuotWpEnv.Has "lean__check_eq_type"
      (lkLeanCheckEqTypeSpec (cSpec Γb "lk_expr_eqv" t4 [i32])
        (cSpec Γb "lk_env_find_rt" t4 t1)) :=
    sfQuotWp_has_chk_eq_gen hnd hCSm hCSm
      (fun ⟨_, _, _, _, ⟨⟩⟩ _ _ _ hE =>
        let ⟨_, heq, hQ'⟩ := lkFullLayer3Base_unwrap_expr_eqv hE
        hEqv _ _ _ _ (lkExprEqvSpec_mono_s _ _ _ _ _ _ heq hQ'))
      (fun ⟨_, _, _, _, ⟨⟩⟩ _ _ _ hF => hFindRt _ _ _ _ (sfExt_unwrap_findRt hF))
  have hPreC := hPre0.2 (cSpec Γb "lk_expr_eqv" t4 [i32]) (cSpec Γb "lk_env_add_const" t4 [i32])
    (cSpec Γb "lk_env_find_rt" t4 t1)
    (fun _ _ _ h => lkFullLayer3Base_enter_expr_eqv h)
    (fun _ _ _ h => ⟨_, lkFullLayer3Base_enter_add_const h, fun _ _ hx => hx⟩)
    (fun _ _ _ h => sfExt_enter_findRt h)
  have hWp := sfEnvAddQuot0_castB_of_env sfQuotWpEnv sfQuotWpEnv_postMono sfQuotWpEnv_xFree
    sfQuotWpEnv_conj hInc hDec hCons hParam hIsQ hMarkQ hIsCl hMk4 hEr hLps hTy hMk hLf hIn
    hFr hAd hNmE hCiE hChk hCSm hCSm hCSm hChkCert
    (fun ⟨_, _, _, _, ⟨⟩⟩ _ _ ⟨Qb, hAdd, hQb⟩ =>
      let ⟨Q3, hIns2, hQ3⟩ := lkFullLayer3Base_unwrap_add_const hAdd
      ⟨Q3, hIns2, fun r m' hq => hQb r m' (hQ3 r m' hq)⟩)
    hqf hDen hPre0.1 hPreC
  refine sfQuotWp_has_env_add_quot_of_lean hnd (sfQuotWp_has_lean_add_quot_of_wp hnd
    (S := fun xs m' Q' _ => Func.wp sfQuotWpEnv lean__env_add_quot.body xs m' Q'
      (fun _ _ _ _ => False))
    (fun _ _ _ _ _ h => h) (fun _ _ _ h' => h') (rt, pool, envPtr, ()) m _ (fun _ _ _ _ => False)
    hWp)

private theorem addDeclStep_castB_sound_sf {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (hSP : ∀ Γ₀, EnvPostMono Γ₀ → EnvPostMono (semL2Plain Γ₀))
    (hS : ∀ Γ₀, EnvPostMono Γ₀ → EnvPostMono (semL2 Γ₀)) (modeV : Bool) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {budSub bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {den : Env.InductiveCicBridge.LkHeapDen} {addrs : LkTcCallbackAddrs}
    {env : Spec.VEnv} {lkenv : LkEnv} {rt pool envPtr declPtr opsPtr : BitVec 64}
    {decl : LkDecl} {m : Mem 64} {Q : Post [i32]}
    (hSup : SfSupportedDecl decl)
    (htr : TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenv)
    (hal : EnvFreshAligned lkenv env) (hpol : Std3DeclPolicy env lkenv decl)
    (hstep : AddDeclStepFaithfulCastB budSub bud oc sfRealC0AddDeclCoreExtEnv
      (fun r => sf3bAdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV r) ro
      den addrs env lkenv rt pool envPtr declPtr opsPtr decl m)
    (hDen : den.denEnv m envPtr lkenv)
    (hPre : sfEnvAddDecl0Spec (sf3bAdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
      (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m Q (fun _ _ _ _ => False)) :
    sfEnvAddDeclRealSpec L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro
      (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m
      (fun (rc, ()) m' =>
        Q (rc, ()) m' ∧
        (rc = 0#32 →
          ∃ (budSub' bud' : VBudget) (lkenv' : LkEnv) (env' : Spec.VEnv)
            (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop),
            den.denEnv m' envPtr lkenv' ∧
            DeclAddOutcomeCastB budSub bud lkenv env oc decl budSub' bud' lkenv' env' oc'))
      (fun _ _ _ _ => False) := by
  let Ψ := fun r => sf3bAdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV r
  have hΨm : CodeSpecMono (Ψ ro) := sf3bAdCode_codeSpecMono hSP hS modeV ro
  obtain ⟨hAx20, hDef20, hThm20, _, _, hQuot20⟩ :=
    sf3bEnvAt_add20_local_bundle deps hSP hS modeV ro hL1Le hndRt
  have hSubLE := htr.wf_cast.sub_le
  obtain ⟨okVal, hLvlB, htc⟩ := hstep.tc_sound_cast
  rcases hPre with ⟨hup, hDecl⟩
  refine sf3bEnvAt_has_add_decl_real_dispatch deps hSP hS modeV ro hL1Le hndRt
    _ m _ (fun _ _ _ _ => False) ?_
  let Q2' : Post [.bool, i32] := fun (ok, err, ()) m' =>
    Q (if ok then 0#32 else err, ()) m' ∧
    ((if ok then 0#32 else err) = 0#32 →
      ∃ budSub' bud' lkenv' env' oc',
        den.denEnv m' envPtr lkenv' ∧
        DeclAddOutcomeCastB budSub bud lkenv env oc decl budSub' bud' lkenv' env' oc')
  have hErr : ∀ e m', e ≠ 0#32 → Q (e, ()) m' → Q2' (false, e, ()) m' :=
    fun e m' he hq => ⟨hq, fun h => absurd h he⟩
  have hOk : ∀ budSub' bud' lkenv' env' oc' m', den.denEnv m' envPtr lkenv' →
      DeclAddOutcomeCastB budSub bud lkenv env oc decl budSub' bud' lkenv' env' oc' →
      Q (0#32, ()) m' → Q2' (true, 0#32, ()) m' :=
    fun a b c d e m' hD' ho hq => ⟨hq, fun _ => ⟨a, b, c, d, e, hD', ho⟩⟩
  dsimp only [lkCWrapVoidSpec] at hDecl ⊢
  replace hDecl := lkCps_to_spec hDecl; refine spec_to_lkCps ?_
  dsimp only [lkLeanAddDeclSpec, lkLeanAddDeclDispatchSpec] at hDecl ⊢
  by_cases h0 : rt = 0#64 ∨ envPtr = 0#64 ∨ declPtr = 0#64
  · rw [ite_eq_left h0] at hDecl ⊢; exact hErr 13#32 m (by decide) hDecl
  rw [ite_eq_right h0] at hDecl ⊢
  replace hDecl := lkCps_to_spec hDecl; refine spec_to_lkCps ?_
  dsimp only [lkObjTagSpec] at hDecl ⊢
  cases decl with
  | opaqueDecl _ => exact False.elim hSup
  | mutualDefnDecl _ => exact False.elim hSup
  | quotDecl =>
    obtain ⟨rfl, hqf⟩ := hstep.payload_cast
    simp only [show isTaggedScalar 9#64 = true by decide, ↓reduceIte,
      show (lkUnbox 9#64).setWidth 32 = 4#32 by decide, ne_eq, not_true_eq_false] at hDecl ⊢
    replace hDecl := lkCps_to_spec hDecl; refine spec_to_lkCps ?_
    let Qq : Post [i32] := fun (rc, ()) m' =>
      lkCps lkExpectOkRcSpec (rt, rc, ())
        (fun x m3 => Q (if x.fst = true then 0#32 else x.2.fst, ()) m3) m'
    have hQWp : sfQuotWpEnv "lk_env_add_quot" [i64, i64, i64] [i32] (rt, pool, envPtr, ()) m
        (fun (rc, ()) m' => Qq (rc, ()) m' ∧
          (rc = 0#32 → ∃ lkenv', den.denEnv m' envPtr lkenv' ∧
            lkEnvAddQuotPure lkenv = .ok lkenv'))
        (fun _ _ _ _ => False) :=
      sfEnvAddQuot0_castB_sound hndRt hqf hDen hDecl
    refine hQuot20 (S := fun xs m' P' _ => xs = (rt, pool, envPtr, ()) ∧ m' = m ∧
        ∀ (rc : BitVec 32) m'', Qq (rc, ()) m'' ∧
          (rc = 0#32 → ∃ lkenv', den.denEnv m'' envPtr lkenv' ∧
            lkEnvAddQuotPure lkenv = .ok lkenv') →
          P' (rc, ()) m'')
      (fun xs' m' P' X' ⟨hxs, hm', hi⟩ => hxs ▸ hm' ▸
        sfQuotWpEnv_xFree "lk_env_add_quot" [i64, i64, i64] [i32]
          (rt, pool, envPtr, ()) m P' (fun _ _ _ _ => False) X'
          (sfQuotWpEnv_postMono "lk_env_add_quot" [i64, i64, i64] [i32]
            (rt, pool, envPtr, ()) m _ P' (fun _ _ _ _ => False)
            (fun ⟨rc, ⟨⟩⟩ m'' hr => hi rc m'' hr) hQWp)) _ m _ (fun _ _ _ _ => False)
      ⟨rfl, rfl, fun rc m'' ⟨hq, hres⟩ => ?_⟩
    dsimp only [Qq] at hq
    replace hq := lkCps_to_spec hq; refine spec_to_lkCps ?_
    dsimp only [lkExpectOkRcSpec] at hq ⊢
    by_cases hrc : rc ≠ 0#32
    · rw [ite_eq_left hrc] at hq ⊢; exact hErr rc m'' hrc hq
    rw [ite_eq_right hrc] at hq ⊢; have hrc0 : rc = 0#32 := Classical.not_not.mp hrc; subst hrc0
    obtain ⟨lkenv', hDen', hqOk⟩ := hres rfl
    cases hqi : lkenv.quotInit with
    | true =>
      have hEq : lkenv' = lkenv := by
        unfold lkEnvAddQuotPure at hqOk; simp only [hqi, ↓reduceIte, Except.ok.injEq] at hqOk
        exact hqOk.symm
      rw [hEq] at hDen'
      exact hOk budSub bud lkenv env oc m'' hDen'
        ⟨htr.wf_cast, htr, hal, Spec.VEnv.le_refl _, Or.inl ⟨hqi, rfl, rfl⟩⟩ hq
    | false =>
      have hFr : env.constants vNameQuot = none ∧ env.constants vNameQuotMk = none ∧
          env.constants vNameQuotLift = none ∧ env.constants vNameQuotInd = none := by
        unfold lkEnvAddQuotPure at hqOk; simp only [hqi, Bool.false_eq_true, ↓reduceIte] at hqOk
        cases hchk : lkQuotCheckEqTypePure lkenv; · simp [hchk] at hqOk
        simp only [hchk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hqOk
        by_cases hdup : lkenv.contains (lkStrName1 "Quot") ||
            lkenv.contains (lkStrName2 "Quot" "mk") ||
            lkenv.contains (lkStrName2 "Quot" "lift") || lkenv.contains (lkStrName2 "Quot" "ind")
        · simp [hdup] at hqOk
        have hdupF := Bool.eq_false_iff.mpr hdup
        simp only [Bool.or_eq_false_iff, LkEnv.contains, Option.isSome_eq_false_iff,
          Option.isNone_iff_eq_none] at hdupF
        exact ⟨by simpa [vNameQuot, lkNameToVName_lkStrName1] using hal _ hdupF.1.1.1,
               by simpa [vNameQuotMk, lkNameToVName_lkStrName2] using hal _ hdupF.1.1.2,
               by simpa [vNameQuotLift, lkNameToVName_lkStrName2] using hal _ hdupF.1.2,
               by simpa [vNameQuotInd, lkNameToVName_lkStrName2] using hal _ hdupF.2⟩
      obtain ⟨_, hAddQ, hstepCast, htr', hle⟩ :=
        lkEnvAddQuotPure_sound_trEnvCastB htr hqi hpol hFr hqOk
      exact hOk _ _ lkenv' env.addQuot _ m'' hDen'
        ⟨htr'.wf_cast, htr', envFreshAligned_addQuot hal hAddQ, hle,
          Or.inr ⟨hqi, hAddQ, hstepCast⟩⟩ hq
  | inductDecl lps np tys isU =>
    obtain ⟨hns, htag, hSlot, hCtx, hErrZ, hIndStage⟩ := hstep.payload_cast
    rw [hns] at hDecl ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at hDecl ⊢
    rcases hDecl with ⟨hdr, Rh, hmH, hbr⟩; refine ⟨hdr, Rh, hmH, ?_⟩
    rw [htag hdr Rh hmH] at hbr ⊢
    simp only [show (6#8 : BitVec 8).setWidth 32 = 6#32 by decide, ↓reduceIte,
      show (6#32 : BitVec 32) ≠ 4#32 by decide, show (6#32 : BitVec 32) ≠ 0#32 by decide,
      show (6#32 : BitVec 32) ≠ 1#32 by decide, show (6#32 : BitVec 32) ≠ 2#32 by decide,
      show (6#32 : BitVec 32) ≠ 3#32 by decide, show (6#32 : BitVec 32) ≠ 5#32 by decide] at hbr ⊢
    replace hbr := lkCps_to_spec hbr; refine spec_to_lkCps ?_
    dsimp only [lkTcAddInductiveSpec] at hbr ⊢
    by_cases hops : opsPtr = 0#64
    · rw [ite_eq_left hops] at hbr ⊢; exact hErr 13#32 m (by decide) hbr
    rw [ite_eq_right hops] at hbr ⊢
    rcases hbr with ⟨indFn, Ri, hmi, hbr1⟩; refine ⟨indFn, Ri, hmi, ?_⟩
    by_cases hi0 : indFn = 0#64
    · rw [ite_eq_left hi0] at hbr1 ⊢; exact hErr 13#32 m (by decide) hbr1
    rw [ite_eq_right hi0] at hbr1 ⊢
    have rflInd : indFn = addrs.addIndFn := hSlot indFn Ri hmi; subst rflInd
    rcases hbr1 with ⟨tcCtx, oldE, R1, hm1, hk1⟩
    have rflTc : tcCtx = addrs.tcCtx := hCtx tcCtx oldE R1 hm1; subst rflTc
    obtain ⟨mR1, mO1, hm1T, hmO1, hFrame1⟩ := sep_err_zero_frame
      (fun _ _ h1 h2 => h1.symm.trans h2) hm1
    refine ⟨addrs.tcCtx, oldE, Eq mR1, hm1T, fun mw hmw => ?_⟩
    obtain ⟨hmwR, hmwO⟩ := hFrame1 mw hmw
    refine hΨm _ _ _ _ _ _ _ (hIndStage (hErrZ mO1 mw oldE hmO1 hmwO) hpol (hk1 mw hmwR)) ?_
    rintro ⟨rc, ⟨⟩⟩ m1 ⟨h1, hres⟩
    by_cases hrc : rc ≠ 0#32; · rw [ite_eq_left hrc] at h1 ⊢; exact hErr rc m1 hrc h1
    rw [ite_eq_right hrc] at h1 ⊢; have hrc0 : rc = 0#32 := Classical.not_not.mp hrc; subst hrc0
    rcases h1 with ⟨eb, R2, hm2, hbr2⟩; refine ⟨eb, R2, hm2, ?_⟩
    by_cases heb : eb ≠ 0#32; · rw [ite_eq_left heb] at hbr2 ⊢; exact hErr eb m1 heb hbr2
    rw [ite_eq_right heb] at hbr2 ⊢; have heb0 : eb = 0#32 := Classical.not_not.mp heb; subst heb0
    obtain ⟨lkenv', vd, okInd, hDen', hadd, hdom, hwfb, hsh⟩ := hres rfl ⟨R2, hm2⟩
    obtain ⟨hstepCast, htr', hle⟩ := trEnvCastB_addInduct_pres htr hadd hdom rfl hwfb hsh
    exact hOk _ _ lkenv' (vd.addInduct env) _ m1 hDen'
      ⟨htr'.wf_cast, htr', envFreshAligned_addInduct hal hadd, hle, vd, hadd, hstepCast⟩ hbr2
  | axDecl av =>
    obtain ⟨hsafeFlag, hStd3Ax⟩ := hpol
    obtain ⟨hns, htag, hfields, hAddF, hUpdF⟩ := hstep.payload_cast
    rw [hns] at hDecl ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at hDecl ⊢
    rcases hDecl with ⟨hdr, Rh, hmH, hbr⟩; refine ⟨hdr, Rh, hmH, ?_⟩
    rw [htag hdr Rh hmH, ite_eq_right (by decide), ite_eq_left (by decide)] at hbr ⊢
    replace hbr := lkCps_to_spec hbr; refine spec_to_lkCps ?_
    refine hAx20 _ _ _ _ ?_
    dsimp only [lkLeanAddAxiomSpec, sfLeanAddAxiomLocalSpec] at hbr ⊢
    have h0' : ¬ (rt = 0#64 ∨ envPtr = 0#64 ∨ declPtr = 0#64 ∨ isTaggedScalar declPtr = true) :=
      by rintro (rfl | rfl | rfl | hs); exact h0 (.inl rfl); exact h0 (.inr (.inl rfl))
         exact h0 (.inr (.inr rfl)); rw [hns] at hs; cases hs
    rw [ite_eq_right h0'] at hbr ⊢
    replace hbr := lkCps_to_spec hbr; refine spec_to_lkCps ?_
    dsimp only [lkObjTagSpec] at hbr ⊢; rw [hns] at hbr ⊢
    simp only [Bool.false_eq_true, ↓reduceIte] at hbr ⊢
    rcases hbr with ⟨hdr2, Rh2, hmH2, hbr2⟩; refine ⟨hdr2, Rh2, hmH2, ?_⟩
    rw [htag hdr2 Rh2 hmH2, ite_eq_right (by decide)] at hbr2 ⊢
    replace hbr2 := lkCps_to_spec hbr2; refine spec_to_lkCps ?_
    dsimp only [lkFieldGetSpec] at hbr2 ⊢
    rcases hbr2 with ⟨v, Rv, hmv, hbr3⟩; refine ⟨v, Rv, hmv, ?_⟩
    rw [ite_eq_left (by decide)] at hbr3 ⊢
    replace hbr3 := lkCps_to_spec hbr3; refine spec_to_lkCps ?_
    dsimp only [lkCtorGetSpec] at hbr3 ⊢
    rcases hbr3 with ⟨cv, Rcv, hmcv, hbr4⟩; refine ⟨cv, Rcv, hmcv, ?_⟩
    replace hbr4 := lkCps_to_spec hbr4; refine spec_to_lkCps ?_
    dsimp only [lkScalarU8GetSpec] at hbr4 ⊢
    rcases hbr4 with ⟨iu, Riu, hmiu, hCv⟩
    obtain ⟨hiu0, hfh0⟩ := hfields v Rv cv Rcv iu Riu hmv hmcv hmiu
    refine ⟨iu, Riu, hmiu, ?_⟩
    rw [hiu0 hsafeFlag, ite_eq_right (by decide)] at hCv ⊢
    replace hCv := expVoid_to_spec hCv; refine spec_to_expVoid ?_
    have hCv' := lkLeanCheckConstantValSpec_castB_sound sfExprCheckStructuralSortCleanSpec_mono_s
      okVal htc (sfCVal_convert_struct hfh0) hLvlB hDen hCv
    refine lkLeanCheckConstantValSpec_to_sfLocal hup
      (lkLeanCheckConstantValSpec_err_ne_zero hΨm sfExprCheckStructuralSortCleanSpec_mono_s
        (fun e m' he ⟨hq, _, _⟩ => by simp only [↓reduceIte] at hq ⊢; exact hErr e m' he hq)
        (fun m1 ⟨h1, _, hres1⟩ => ?_) hCv')
    simp only [Bool.true_eq_false, ↓reduceIte] at h1 ⊢
    obtain ⟨hFresh, hnd, _, hEnv1, ty', _, htrTy, _, hTyUses, _⟩ := hres1 rfl
    replace h1 := lkCps_to_spec h1; refine spec_to_lkCps ?_
    refine sfStore0_walk_local hAddF hUpdF hEnv1 hFresh hErr (fun lkenv' m2 hDen' hadd hq2 => ?_) h1
    have hFreshV : env.constants (lkNameToVName av.toConstantVal.name) = none := hal _ hFresh
    have hSafe3 := hStd3Ax ty' htrTy
    have hstepCast : AddDeclCastB (fun k => k ≤ 8) budSub bud env oc
        (.ax (lkNameToVName av.toConstantVal.name) av.toConstantVal.levelParams.length ty')
        (budAx8 budSub (lkNameToVName av.toConstantVal.name))
        (budAx8 bud (lkNameToVName av.toConstantVal.name))
        (env.addConstRaw (lkNameToVName av.toConstantVal.name)
          ⟨av.toConstantVal.levelParams.length, ty'⟩) := by
      simp only [VDecl.IsStd3Safe] at hSafe3
      rcases hSafe3 with ⟨hnm, huv, hty⟩ | ⟨hnm, huv, hty⟩ | ⟨hnm, huv, hty⟩
      · rw [hnm] at hFreshV ⊢; rw [hty] at hTyUses ⊢; rw [huv]
        exact .axPropext hFreshV
          (fun h0 => by simp [vPropextType, VExpr.apps, VExpr.hasConst, h0] at hTyUses)
          (fun h0 => by simp [vPropextType, VExpr.apps, VExpr.hasConst, h0] at hTyUses)
          (by funext c us; simp only [budAx8, hSubLE.1]) hSubLE.2
          (fun c us hne hok => by dsimp only [budAx8] at hok; rwa [ite_eq_right hne] at hok)
          (fun _ _ h => h) (fun _ _ h => h)
      · rw [hnm] at hFreshV ⊢; rw [hty] at hTyUses ⊢; rw [huv]
        exact .axQuotSound hFreshV
          (fun h0 => by
            simp [vQuotSoundType, vQuotRelTy, VExpr.apps, VExpr.hasConst, h0] at hTyUses)
          (fun h0 => by
            simp [vQuotSoundType, vQuotRelTy, VExpr.apps, VExpr.hasConst, h0] at hTyUses)
          (fun h0 => by
            simp [vQuotSoundType, vQuotRelTy, VExpr.apps, VExpr.hasConst, h0] at hTyUses)
          (by funext c us; simp only [budAx8, hSubLE.1]) hSubLE.2
          (fun c us hne hok => by dsimp only [budAx8] at hok; rwa [ite_eq_right hne] at hok)
          (fun _ _ h => h) (fun _ _ h => h)
          (fun u hok => by
            dsimp only [budAx8] at hok; rw [ite_eq_left rfl] at hok; exact hok u List.mem_cons_self)
      · rw [hnm] at hFreshV ⊢; rw [hty] at hTyUses ⊢; rw [huv]
        exact .axClassicalChoice hFreshV
          (fun h0 => by simp [vClassicalChoiceType, VExpr.hasConst, h0] at hTyUses)
          (by funext c us; simp only [budAx8, hSubLE.1]) hSubLE.2
          (fun c us hne hok => by dsimp only [budAx8] at hok; rwa [ite_eq_right hne] at hok)
          (fun _ _ h => h) (fun _ _ h => h)
          (fun u hok => by
            dsimp only [budAx8] at hok; rw [ite_eq_left rfl] at hok; exact hok u List.mem_cons_self)
    have hwf' := WFStd3CastB.decl htr.wf_cast hstepCast
    have hle := hstepCast.le
    have htr' := trEnvCastB_addConst_cic htr hwf' hle hadd hnd htrTy
      (by simp [Spec.VEnv.addConstRaw, LkConstInfo.name, LkConstInfo.toConstantVal])
      (fun _ hc => by cases hc)
    exact hOk _ _ lkenv' _ _ m2 hDen' ⟨hwf', htr', envFreshAligned_addConstRaw hal hadd, hle,
      hsafeFlag, hnd, hadd, ty', htrTy, hstepCast⟩ hq2
  | defnDecl dv =>
    obtain ⟨hsafeFlag, hHooksDf⟩ := hpol
    obtain ⟨hns, htag, hfields, hAddF, hUpdF⟩ := hstep.payload_cast
    rw [hns] at hDecl ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at hDecl ⊢
    rcases hDecl with ⟨hdr, Rh, hmH, hbr⟩; refine ⟨hdr, Rh, hmH, ?_⟩
    rw [htag hdr Rh hmH, ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_left (by decide)] at hbr ⊢
    replace hbr := lkCps_to_spec hbr; refine spec_to_lkCps ?_
    refine hDef20 _ _ _ _ ?_
    dsimp only [lkLeanAddDefnSpec, sfLeanAddDefnLocalSpec] at hbr ⊢
    have h0' : ¬ (rt = 0#64 ∨ envPtr = 0#64 ∨ declPtr = 0#64 ∨ isTaggedScalar declPtr = true) :=
      by rintro (rfl | rfl | rfl | hs); exact h0 (.inl rfl); exact h0 (.inr (.inl rfl))
         exact h0 (.inr (.inr rfl)); rw [hns] at hs; cases hs
    rw [ite_eq_right h0'] at hbr ⊢
    replace hbr := lkCps_to_spec hbr; refine spec_to_lkCps ?_
    dsimp only [lkObjTagSpec] at hbr ⊢; rw [hns] at hbr ⊢
    simp only [Bool.false_eq_true, ↓reduceIte] at hbr ⊢
    rcases hbr with ⟨hdr2, Rh2, hmH2, hbr2⟩; refine ⟨hdr2, Rh2, hmH2, ?_⟩
    rw [htag hdr2 Rh2 hmH2, ite_eq_right (by decide)] at hbr2 ⊢
    replace hbr2 := lkCps_to_spec hbr2; refine spec_to_lkCps ?_
    dsimp only [lkFieldGetSpec] at hbr2 ⊢
    rcases hbr2 with ⟨v, Rv, hmv, hbr3⟩; refine ⟨v, Rv, hmv, ?_⟩
    replace hbr3 := lkCps_to_spec hbr3; refine spec_to_lkCps ?_
    dsimp only [lkCtorGetSpec] at hbr3 ⊢
    rcases hbr3 with ⟨cv, Rcv, hmcv, hbr4⟩; refine ⟨cv, Rcv, hmcv, ?_⟩
    replace hbr4 := lkCps_to_spec hbr4; refine spec_to_lkCps ?_
    dsimp only [lkFieldGetSpec] at hbr4 ⊢
    rcases hbr4 with ⟨val, Rval, hmval, hbr5⟩; refine ⟨val, Rval, hmval, ?_⟩
    replace hbr5 := lkCps_to_spec hbr5; refine spec_to_lkCps ?_
    dsimp only [lkScalarU8GetSpec] at hbr5 ⊢
    rcases hbr5 with ⟨saf, Rsaf, hmsaf, hCv⟩
    obtain ⟨hsaf1, hVal0, hfh0⟩ := hfields v Rv cv Rcv val Rval saf Rsaf hmv hmcv hmval hmsaf
    refine ⟨saf, Rsaf, hmsaf, ?_⟩
    rw [hsaf1 hsafeFlag, ite_eq_right (by decide), ite_eq_left (by decide)] at hCv ⊢
    replace hCv := expVoid_to_spec hCv; refine spec_to_expVoid ?_
    have hfh := sfCVal_convert_struct hfh0
    have hCv' := lkLeanCheckConstantValSpec_castB_sound sfExprCheckStructuralSortCleanSpec_mono_s
      okVal htc hfh (fun us hl hok => (hLvlB us hl hok).1) hDen hCv
    refine lkLeanCheckConstantValSpec_to_sfLocal hup
      (lkLeanCheckConstantValSpec_err_ne_zero hΨm sfExprCheckStructuralSortCleanSpec_mono_s
        (fun e m' he ⟨hq, _, _⟩ => by simp only [↓reduceIte] at hq ⊢; exact hErr e m' he hq)
        (fun m1 ⟨h1, _, hres1⟩ => ?_) hCv')
    simp only [Bool.true_eq_false, ↓reduceIte] at h1 ⊢
    obtain ⟨hFresh, hnd, _, hEnv1, ty', u, htrTy, hTyWf, hTyUses, hHasTy⟩ := hres1 rfl
    replace h1 := expVoid_to_spec h1; refine spec_to_expVoid ?_
    have hVal' := lkLeanCheckValHasTypeSpec_castB_sound sfExprCheckStructuralSortCleanSpec_mono_s
      okVal htc hfh hnd htrTy hHasTy (fun us hl hok => (hLvlB us hl hok).2)
      hEnv1 (hVal0 m1 hEnv1) h1
    refine lkLeanCheckValHasTypeSpec_mono_cic hΨm sfExprCheckStructuralSortCleanSpec_mono_s
      _ _ _ _ _ _ hVal' ?_
    rintro ⟨ok2, e2, ⟨⟩⟩ m2 ⟨hq2, he2, hres2⟩
    cases ok2; · simp only [↓reduceIte] at hq2 ⊢; exact hErr e2 m2 (he2 rfl) hq2
    simp only [Bool.true_eq_false, ↓reduceIte] at hq2 ⊢
    obtain ⟨hEnv2, val', htrVal, hValWf, hValUses, hValB⟩ := hres2 rfl
    replace hq2 := lkCps_to_spec hq2; refine spec_to_lkCps ?_
    refine sfStore0_walk_local hAddF hUpdF hEnv2 hFresh hErr
      (fun lkenv' m3 hDen' hadd hq3 => ?_) hq2
    have hstepCast := sfAddDeclCastB_defn8_a hSubLE (hal _ hFresh) (hHooksDf ty' val')
      hTyWf hValWf hTyUses hValUses hValB
    have hwf' := WFStd3CastB.decl htr.wf_cast hstepCast
    have hle := hstepCast.le
    have htr' := trEnvCastB_addConst_cic htr hwf' hle hadd hnd htrTy
      (by simp [Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, LkConstInfo.name,
        LkConstInfo.toConstantVal])
      (fun dv0 hci _ => by injection hci with hEq; subst hEq; exact ⟨val', htrVal, Or.inr rfl⟩)
    exact hOk _ _ lkenv' _ _ m3 hDen' ⟨hwf', htr', envFreshAligned_addDefn hal hadd, hle,
      hsafeFlag, hnd, hadd, ty', val', htrTy, htrVal, hstepCast⟩ hq3
  | thmDecl tv =>
    obtain ⟨hns, htag, hfields, hAddF, hUpdF⟩ := hstep.payload_cast
    rw [hns] at hDecl ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at hDecl ⊢
    rcases hDecl with ⟨hdr, Rh, hmH, hbr⟩; refine ⟨hdr, Rh, hmH, ?_⟩
    rw [htag hdr Rh hmH, ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_right (by decide), ite_eq_left (by decide)] at hbr ⊢
    replace hbr := lkCps_to_spec hbr; refine spec_to_lkCps ?_
    refine hThm20 _ _ _ _ ?_
    dsimp only [lkLeanAddThmSpec, sfLeanAddThmLocalSpec] at hbr ⊢
    have h0' : ¬ (rt = 0#64 ∨ envPtr = 0#64 ∨ declPtr = 0#64 ∨ isTaggedScalar declPtr = true) :=
      by rintro (rfl | rfl | rfl | hs); exact h0 (.inl rfl); exact h0 (.inr (.inl rfl))
         exact h0 (.inr (.inr rfl)); rw [hns] at hs; cases hs
    rw [ite_eq_right h0'] at hbr ⊢
    replace hbr := lkCps_to_spec hbr; refine spec_to_lkCps ?_
    dsimp only [lkObjTagSpec] at hbr ⊢; rw [hns] at hbr ⊢
    simp only [Bool.false_eq_true, ↓reduceIte] at hbr ⊢
    rcases hbr with ⟨hdr2, Rh2, hmH2, hbr2⟩; refine ⟨hdr2, Rh2, hmH2, ?_⟩
    rw [htag hdr2 Rh2 hmH2, ite_eq_right (by decide)] at hbr2 ⊢
    replace hbr2 := lkCps_to_spec hbr2; refine spec_to_lkCps ?_
    dsimp only [lkFieldGetSpec] at hbr2 ⊢
    rcases hbr2 with ⟨v, Rv, hmv, hbr3⟩; refine ⟨v, Rv, hmv, ?_⟩
    rw [ite_eq_left (by decide)] at hbr3 ⊢
    by_cases hops : opsPtr = 0#64
    · rw [ite_eq_left hops] at hbr3 ⊢; exact hErr 13#32 m (by decide) hbr3
    rw [ite_eq_right hops] at hbr3 ⊢; rcases hbr3 with ⟨ipFn, Rip, hmip, hbr4⟩
    refine ⟨ipFn, Rip, hmip, ?_⟩
    by_cases hip : ipFn = 0#64
    · rw [ite_eq_left hip] at hbr4 ⊢; exact hErr 13#32 m (by decide) hbr4
    rw [ite_eq_right hip] at hbr4 ⊢
    replace hbr4 := lkCps_to_spec hbr4; refine spec_to_lkCps ?_
    dsimp only [lkCtorGetSpec] at hbr4 ⊢
    rcases hbr4 with ⟨cv, Rcv, hmcv, hbr5⟩; refine ⟨cv, Rcv, hmcv, ?_⟩
    replace hbr5 := lkCps_to_spec hbr5; refine spec_to_lkCps ?_
    dsimp only [lkFieldGetSpec] at hbr5 ⊢
    rcases hbr5 with ⟨ty, Rty, hmty, hbr6⟩; refine ⟨ty, Rty, hmty, ?_⟩
    replace hbr6 := lkCps_to_spec hbr6; refine spec_to_lkCps ?_
    dsimp only [lkFieldGetSpec] at hbr6 ⊢
    rcases hbr6 with ⟨val, Rval, hmval, hCv⟩
    obtain ⟨hTy0, hVal0, hfh0⟩ := hfields v Rv cv Rcv ty Rty val Rval hmv hmcv hmty hmval
    refine ⟨val, Rval, hmval, ?_⟩
    replace hCv := expVoid_to_spec hCv; refine spec_to_expVoid ?_
    have hfh := sfCVal_convert_struct hfh0
    have hCv' := lkLeanCheckConstantValSpec_castB_sound sfExprCheckStructuralSortCleanSpec_mono_s
      okVal htc hfh (fun us hl hok => (hLvlB us hl hok).1) hDen hCv
    refine lkLeanCheckConstantValSpec_to_sfLocal hup
      (lkLeanCheckConstantValSpec_err_ne_zero hΨm sfExprCheckStructuralSortCleanSpec_mono_s
        (fun e m' he ⟨hq, _, _⟩ => by simp only [↓reduceIte] at hq ⊢; exact hErr e m' he hq)
        (fun m1 ⟨h1, _, hres1⟩ => ?_) hCv')
    simp only [Bool.true_eq_false, ↓reduceIte] at h1 ⊢
    obtain ⟨hFresh, hnd, hLcTy, hEnv1, ty', u, htrTy, hTyWf, hTyUses, hHasTy⟩ := hres1 rfl
    have hTy1 := hTy0 m1 hEnv1; have hVal1 := hVal0 m1 hEnv1
    dsimp only [lkExpBoolCps] at h1 ⊢
    replace h1 := lkCps_to_spec h1; refine spec_to_lkCps ?_
    dsimp only [lkTcIsPropSpec] at h1 ⊢
    rcases h1 with ⟨pFn, tcP, oeP, RP, hmP, hkP⟩
    have rflPFn : pFn = addrs.isPropFn :=
      (hfh.ops_slot hEnv1 (by fperm hmP : (cell64 (opsPtr + 16#64) pFn ⋆ _) m1)).2.2.1 rfl
    have rflTcP : tcP = addrs.tcCtx :=
      (hfh.ops_slot hEnv1 (by fperm hmP : (cell64 (opsPtr + 40#64) tcP ⋆ _) m1)).2.2.2.2.2 rfl
    subst rflPFn; subst rflTcP
    obtain ⟨mRP, mOP, hmPT, hmOP, hFrameP⟩ := sep_err_zero_frame
      (P := cell64 (opsPtr + 16#64) addrs.isPropFn ⋆ cell64 (opsPtr + 40#64) addrs.tcCtx)
      (fun a b ha hb => by
        obtain ⟨a1, a2, hua, _, ha1, ha2⟩ := sep_iff.mp ha
        obtain ⟨b1, b2, hub, _, hb1, hb2⟩ := sep_iff.mp hb
        rw [← hua, ← hub, ha1.symm.trans hb1, ha2.symm.trans hb2])
      (by simpa only [sep_assoc] using hmP)
    refine ⟨addrs.isPropFn, addrs.tcCtx, oeP, Eq mRP, by simpa only [sep_assoc] using hmPT,
      fun mwP hmwP => ?_⟩
    obtain ⟨hmwPR, hmwPO⟩ := hFrameP mwP (by simpa only [sep_assoc] using hmwP)
    obtain ⟨hEnvW, _, hExprW, _, _⟩ := hfh.err_zero_stable hEnv1 hmOP hmwPO
    have hCallP := htc.is_prop_cast hEnvW (hExprW ty tv.toConstantVal.type hTy1) hLcTy htrTy hHasTy
      (hkP mwP (by simpa only [sep_assoc] using hmwPR))
    refine hΨm _ _ _ _ _ _ _ hCallP fun ⟨rP, ⟨⟩⟩ m2 ⟨⟨eP, ReP, hmeP, hbrP⟩, hSP'⟩ => ?_
    refine ⟨eP, ReP, hmeP, ?_⟩
    by_cases heP : eP ≠ 0#32; · rw [ite_eq_left heP] at hbrP ⊢; exact hErr eP m2 heP hbrP
    rw [ite_eq_right heP] at hbrP ⊢; have heP0 : eP = 0#32 := Classical.not_not.mp heP; subst heP0
    by_cases hrP : rP = 0#32
    · subst hrP
      simp only [ne_eq, not_true_eq_false, decide_false, Bool.true_eq_false, ↓reduceIte] at hbrP ⊢
      exact hErr 12#32 m2 (by decide) hbrP
    simp only [ne_eq, hrP, not_false_eq_true, decide_true, Bool.true_eq_false, ↓reduceIte] at hbrP ⊢
    obtain ⟨hPropTy, hEnv2, hExpr2Fn⟩ := hSP' ⟨ReP, hmeP⟩ hrP
    replace hbrP := expVoid_to_spec hbrP; refine spec_to_expVoid ?_
    have hVal' := lkLeanCheckValHasTypeSpec_castB_sound (u := .zero)
      sfExprCheckStructuralSortCleanSpec_mono_s okVal htc hfh hnd htrTy
      (fun us hl hok => ⟨Nat.zero_le 8, hPropTy us hl hok⟩)
      (fun us hl hok => (hLvlB us hl hok).2) hEnv2
      (hExpr2Fn val tv.value (hExprW val tv.value hVal1)) hbrP
    refine lkLeanCheckValHasTypeSpec_mono_cic hΨm sfExprCheckStructuralSortCleanSpec_mono_s
      _ _ _ _ _ _ hVal' ?_
    rintro ⟨ok2, e2, ⟨⟩⟩ m3 ⟨hq2, he2, hres2⟩
    cases ok2; · simp only [↓reduceIte] at hq2 ⊢; exact hErr e2 m3 (he2 rfl) hq2
    simp only [Bool.true_eq_false, ↓reduceIte] at hq2 ⊢
    obtain ⟨hEnv3, val', htrVal, hValWf, hValUses, hValB⟩ := hres2 rfl
    replace hq2 := lkCps_to_spec hq2; refine spec_to_lkCps ?_
    refine sfStore0_walk_local hAddF hUpdF hEnv3 hFresh hErr
      (fun lkenv' m4 hDen' hadd hq4 => ?_) hq2
    have hFreshV : env.constants (lkNameToVName tv.toConstantVal.name) = none := hal _ hFresh
    let nm := lkNameToVName tv.toConstantVal.name
    let uv := tv.toConstantVal.levelParams.length
    have hstepCast : AddDeclCastB (fun k => k ≤ 8) budSub bud env oc (.thm nm uv ty' val')
        (budThm8 budSub nm okVal) (budThm8 bud nm okVal) (env.addConstRaw nm ⟨uv, ty'⟩) :=
      .thm hFreshV (hpol ty' val') hTyWf hValWf hTyUses hValUses
        (by funext c us; simp only [budThm8, hSubLE.1]) hSubLE.2
        (fun c us hne hok => by dsimp only [budThm8] at hok; rwa [ite_eq_right hne] at hok)
        (fun _ _ h => h) (fun _ _ h => h)
        (fun us hlen hok => by
          dsimp only [budThm8] at hok; rw [ite_eq_left rfl] at hok; exact hValB us hlen hok)
    have hwf' := WFStd3CastB.decl htr.wf_cast hstepCast
    have hle := hstepCast.le
    have htr' := trEnvCastB_addConst_cic htr hwf' hle hadd hnd htrTy
      (by simp [nm, uv, Spec.VEnv.addConstRaw, LkConstInfo.name, LkConstInfo.toConstantVal])
      (fun _ hc => by cases hc)
    exact hOk _ _ lkenv' _ _ m4 hDen' ⟨hwf', htr', envFreshAligned_addConstRaw hal hadd, hle,
      hnd, hadd, ty', val', htrTy, htrVal, hstepCast⟩ hq4

public section

/-! ## 4. Clean `SF-E1` / `SF-E2b` Contracts & Reduced Arch-Free Mode-V / Plain Bridges -/

/-- **Remaining `SF-E1` TypeChecker + Inductive Soundness Contract (`SfSnapTcIndHyp`):**
purely the compiled TypeChecker (`TcSoundOpsBCast`) & Inductive (`LkIndHeapFaithful` +
`AddIndFaithfulB`) callback soundness directly on `sf3bAdCode ... ro` (ZERO `Γext`, ZERO
`CodeSpec.Conforms`, ZERO `KeepMetaOnFrame`, ZERO `hEnvWf3a`, ZERO `hwp`/`hwpNb`/`hStD`!). -/
@[expose] def SfSnapTcIndHyp (L1Mod L2PlainMod L2Mod : Module) (semL2Plain semL2 : Env → Env)
    (modeV : Bool) (ro : RoState) : Prop :=
  let Ψ := fun r => sf3bAdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV r
  ∀ (rt pool envPtr st hooks ctxRaw opsRaw declPtr : BitVec 64)
    (pChk pES pIP pDE pAI : BitVec 64) (decl : LkDecl),
    SfAdOpsRoMatch ro pChk pES pIP pDE pAI →
    ∃ addrs : LkTcCallbackAddrs,
      addrs.checkFn = pChk ∧ addrs.ensureSortFn = pES ∧ addrs.isPropFn = pIP ∧
      addrs.isDefEqFn = pDE ∧ addrs.addIndFn = pAI ∧ addrs.tcCtx = ctxRaw ∧
      ∀ (budSub bud : VBudget) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
        (lkenv : LkEnv) (env : Spec.VEnv) (H0 : LkHeapMap) (Roots : BitVec 64 → Prop)
        (RoFrame : Mem 64 → Prop),
        WFStd3CastB (fun k => k ≤ 8) budSub bud env oc →
        TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenv →
        EnvFreshAligned lkenv env →
        let ExtFrame := SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt pool envPtr st hooks
          ctxRaw opsRaw RoFrame
        let Keep := SfScratchOwned (sfScratchOwn rt) [(40#64, ctxRaw), (216#64, st)]
        ((∀ lps np tys isU, decl ≠ .inductDecl lps np tys isU) →
          ∃ okVal, LkDeclLevelsBound (fun k => k ≤ 8) bud env okVal decl ∧
            TcSoundOpsBCast (fun k => k ≤ 8) bud env oc okVal
              (sfOpsLkHeapDenFramedWf rt addrs opsRaw H0 Roots ExtFrame Keep env lkenv
                (lkDeclLevelParams decl) (lkDeclPinOn decl))
              addrs (Ψ ro) lkenv envPtr) ∧
        (∀ lpsI np tys isU, decl = .inductDecl lpsI np tys isU →
          let denInd := sfOpsLkHeapDenFramed (lkConcreteHeapDen rt) addrs opsRaw H0 Roots
            ExtFrame Keep env lkenv lpsI
          (∃ okVal, LkDeclLevelsBound (fun k => k ≤ 8) bud env okVal decl ∧
            TcSoundOpsBCast (fun k => k ≤ 8) bud env oc okVal denInd addrs (Ψ ro) lkenv envPtr) ∧
          ∃ (S_addInd : Spec [i64, i64, i64, i64, i64] [i32]),
            LkIndHeapFaithful rt Ψ ro addrs c0MheapMallocSpec c0MheapFreeSpec
              lkTcStateInitExtSpec lkTcStateDestroyExtSpec S_addInd
              sfScratchPad (sfScratchOwn rt) sfTcStateInitMem pool envPtr declPtr opsRaw ∧
            ∀ (stRaw' ctxRaw' opsRaw' pW pI pC pS pT pD : BitVec 64),
              SfIndOpsRoMatch ro pW pI pC pS pT pD →
              AddIndFaithfulB budSub S_addInd
                (sfOpsLkHeapDenFramed (lkConcreteHeapDen rt) addrs opsRaw H0 Roots
                  (SfIndScratchFrame sfTcStateInitMem sfScratchPad rt pool envPtr stRaw' ctxRaw'
                    opsRaw' pW pI pC pS pT pD ⋆ ExtFrame)
                  (SfScratchOwned (sfScratchOwn rt)
                    [(56#64, opsRaw'), (40#64, ctxRaw'), (216#64, stRaw'),
                     (40#64, ctxRaw), (216#64, st)])
                  env lkenv lpsI)
                (SfIndDeclAt rt lpsI np tys)
                env lkenv rt pool envPtr declPtr opsRaw' lpsI np tys)

/-- **Snapped Real `SF-3a` + `SF-3b` + `SF-C2` Single-Step `SfLoopStepSoundCastB`:**
wires `sfRealC0AddDeclCoreExtEnv_compat` + `sfOpsDen_addDeclPayloadU` +
`addDeclPayloadB_induct_phase1` + `sfKeepMetaOnFrame_ctxSt` + `c0MheapFreeCap64Spec` +
`SfDeclStepWfAt` directly into real compiled `sfEnvAddDeclRealSpec` (`0` `CodeSpec.Conforms`,
`0` `hEnvWf3a`, `0` `hKmF`!). -/
theorem sfLoopStepSoundCastB_of_snap {CanonAxOk : LkAxiomVal → Prop}
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (hSP : ∀ Γ₀, EnvPostMono Γ₀ → EnvPostMono (semL2Plain Γ₀))
    (hS : ∀ Γ₀, EnvPostMono Γ₀ → EnvPostMono (semL2 Γ₀)) (modeV : Bool) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hTc : SfSnapTcIndHyp L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
    (rt st envPtr declsPtr hooks : BitVec 64) :
    SfLoopStepSoundCastB CanonAxOk sfTcStateInitMem (sfScratchPad 216#64 st)
      (SfScratchOwned (sfScratchOwn rt) [(216#64, st)])
      (sfCheckDeclHooksInSpec ro (sf3bAdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro))
      (lkSfCheckDeclHooksSpec ro c0MheapMallocSpec c0MheapFreeSpec
        (sfEnvAddDeclRealSpec L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro))
      rt 0#64 st envPtr declsPtr hooks := by
  let Ψ := fun r => sf3bAdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV r
  have hΨm : ∀ r, CodeSpecMono (Ψ r) := fun r => sf3bAdCode_codeSpecMono hSP hS modeV r
  have hMh := sfMHeapFrameOk_real rt
  have hAdM := sfEnvAddDeclRealSpec_mono (L1Mod := L1Mod) (L2PlainMod := L2PlainMod)
    (L2Mod := L2Mod) (semL2Plain := semL2Plain) hS modeV ro
  intro idx p ps d ds budSub bud oc lkenv env H0 F_used m Q
    hInv hSup hPolOn hLiveArr hOwn0 hMem hPre
  let Q' : Post [i32] := fun (rc, ()) m' =>
    Q (rc, ()) m' ∧
    (rc = 0#32 →
      ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
        (lkenv' : LkEnv) (env' : Spec.VEnv) (H' : LkHeapMap) (F_used' : Mem 64 → Prop),
        SfDeclLoopInvCastB rt envPtr budSub' bud' oc' lkenv' env' H' m' ∧
        SfScratchOwned (sfScratchOwn rt) [(216#64, st)] m' ∧ env.LE env' ∧
        SfDeclsLiveIn ps ds H' ∧
        (SfLiveEnvCore (lkConcreteHeapDen rt) H' envPtr lkenv' ⋆
         sfTcStateInitMem st rt 0#64 envPtr ⋆ SfDeclsArrayMem declsPtr (idx + 1) ps ⋆
         sfScratchPad 216#64 st ⋆ F_used') m')
  have hErr : ∀ e m', e ≠ 0#32 → Q (e, ()) m' → Q' (e, ()) m' :=
    fun _ _ hne hq => ⟨hq, fun h => absurd h hne⟩
  have hArrSplit : (SfLiveEnvCore (lkConcreteHeapDen rt) H0 envPtr lkenv ⋆
      sfTcStateInitMem st rt 0#64 envPtr ⋆
      (SfDeclsArrayMem declsPtr (idx + 1) ps ⋆ sfScratchPad 216#64 st) ⋆
      (cell64 (declsPtr + BitVec.ofNat 64 (idx * 8)) p ⋆ F_used)) m := by
    have t1 : (SfDeclsArrayMem declsPtr idx (p :: ps) ⋆
        (SfLiveEnvCore (lkConcreteHeapDen rt) H0 envPtr lkenv ⋆
         sfTcStateInitMem st rt 0#64 envPtr ⋆ sfScratchPad 216#64 st ⋆ F_used)) m := by fperm hMem
    have t2 := sep_mono (P' := cell64 (declsPtr + BitVec.ofNat 64 (idx * 8)) p ⋆
        SfDeclsArrayMem declsPtr (idx + 1) ps) (fun _ ha => sfDeclsArrayMem_cons_split ha) t1
    fperm t2
  let RoFrame := SfDeclsArrayMem declsPtr (idx + 1) ps ⋆ sfScratchPad 216#64 st
  let F0 := cell64 (declsPtr + BitVec.ofNat 64 (idx * 8)) p ⋆ F_used
  dsimp only [sfCheckDeclHooksInSpec, lkSfCheckDeclHooksSpec, lkCps] at hPre ⊢
  by_cases h0 : rt = 0#64 ∨ st = 0#64
  · rw [ite_eq_left h0] at hPre ⊢; exact hErr 13#32 m (by decide) hPre
  rw [ite_eq_right h0] at hPre ⊢; rcases hPre with ⟨envP, upEnv, R0, hm0, hbr⟩
  refine ⟨envP, upEnv, R0, hm0, ?_⟩
  have hEqEnv : envP = envPtr := by
    obtain ⟨mS, mR, hu, hd, hS0, _⟩ := sep_iff.mp (by fperm hArrSplit :
      (sfTcStateInitMem st rt 0#64 envPtr ⋆ _) m)
    obtain ⟨Rs, hRs⟩ := sfTcStateInitMem_header hS0
    have h1 := loadVal_cell64 (by fperm hm0 : (cell64 (st + 16#64) envP ⋆ _) m)
    have h2 := loadVal_cell64 (by
      have t : ((cell64 st rt ⋆ cell64 (st + 8#64) 0#64 ⋆ cell64 (st + 16#64) envPtr ⋆ Rs) ⋆
        Eq mR) m := sep_iff.mpr ⟨mS, mR, hu, hd, hRs, rfl⟩
      exact (by fperm t : (cell64 (st + 16#64) envPtr ⋆ _) m))
    rw [h1] at h2; exact Option.some.inj h2
  subst envP
  by_cases hbad : envPtr = 0#64 ∨ p = 0#64 ∨ upEnv ≠ 0#64
  · rw [ite_eq_left hbad] at hbr ⊢; exact hErr 13#32 m (by decide) hbr
  rw [ite_eq_right hbad] at hbr ⊢
  have hmCore0 : (LkLiveHeapInvCore rt H0 ⋆
      (lkEnvLiveMem H0 envPtr lkenv ⋆ sfTcStateInitMem st rt 0#64 envPtr ⋆ RoFrame ⋆ F0)) m := by
    dsimp only [SfLiveEnvCore, lkConcreteHeapDen] at hArrSplit; fperm hArrSplit
  refine hMh.mal_mono _ _ _ _ _ _ (hMh.mal_pres (by decide) hmCore0 hOwn0 hbr)
    fun ⟨ctxRaw, ⟨⟩⟩ m1 ⟨h1, hCx1⟩ => ?_
  dsimp only at h1 ⊢
  by_cases hcx : ctxRaw = 0#64; · rw [ite_eq_left hcx] at h1 ⊢; exact hErr 15#32 m1 (by decide) h1
  rw [ite_eq_right hcx] at h1 ⊢
  obtain ⟨hm1a, hOwnCx1, hOwnK1, hNeCx⟩ := hCx1 hcx
  have hOwn1 : SfScratchOwned (sfScratchOwn rt) [(40#64, ctxRaw), (216#64, st)] m1 :=
    fun bp hbp => by
    rcases List.mem_cons.mp hbp with rfl | hmem; · exact hOwnCx1
    · exact hOwnK1 bp hmem
  have hm1 : (LkLiveHeapInvCore rt H0 ⋆
      (region ctxRaw 40 ⋆ sfScratchPad 40#64 ctxRaw ⋆
       lkEnvLiveMem H0 envPtr lkenv ⋆ sfTcStateInitMem st rt 0#64 envPtr ⋆ RoFrame ⋆ F0)) m1 := by
    fperm hm1a
  have hOpsAlPre : c0MheapMallocSpec (rt, 56#64, ()) m1
      (fun (opsRaw, ()) m2 =>
        (opsRaw ≠ 0#64 → opsRaw.toNat % 8 = 0) ∧
        (if opsRaw = 0#64 then
           lkCps c0MheapFreeSpec (rt, ctxRaw, ()) (fun () m3 => Q (15#32, ()) m3) m2
         else ∃ (pChk pES pIP pDE pAI c0 c1 c2 c3 : BitVec 64) (c4 c5 : BitVec 32)
             (o0 o1 o2 o3 o4 o5 : BitVec 64) (o6 o7 : BitVec 32) (Rm : Mem 64 → Prop),
           ro.codeAddr "lk_sf_ad_check" = some pChk ∧
           ro.codeAddr "lk_sf_ad_ensure_sort" = some pES ∧
           ro.codeAddr "lk_sf_ad_is_prop" = some pIP ∧
           ro.codeAddr "lk_sf_ad_is_def_eq" = some pDE ∧
           ro.codeAddr "lk_sf_ad_add_inductive" = some pAI ∧
           (lkSfCtxMem ctxRaw c0 c1 c2 c3 c4 c5 ⋆
            lkAddDeclTcOpsMem opsRaw o0 o1 o2 o3 o4 o5 o6 o7 ⋆ Rm) m2 ∧
           ∀ m3,
             (lkSfCtxMem ctxRaw st hooks 0#64 0#64 0#32 0#32 ⋆
              lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆ Rm) m3 →
             SfDeclStepWfAt rt envPtr opsRaw m3 ∧
             lkCps (sfEnvAddDecl0Spec (Ψ ro)) (rt, 0#64, envPtr, p, 1#32, opsRaw, ())
               (fun (rc, ()) m4 =>
                 lkCps c0MheapFreeCap64Spec (rt, opsRaw, ()) (fun () m5 =>
                   lkCps c0MheapFreeSpec (rt, ctxRaw, ()) (fun () m6 => Q (rc, ()) m6) m5) m4)
               m3))
      (fun _ _ _ _ => False) := by
    rcases h1 with ⟨regs, live, R, hm, hk⟩
    refine ⟨regs, live, R, hm, fun opsRaw m2 hres => ⟨fun hne => ?_, hk opsRaw m2 hres⟩⟩
    rcases hres with ⟨rfl, _, _⟩ | ⟨_, _, _, _, h16, _, _, _, _, _, _, _⟩
    · exact absurd rfl hne
    · omega
  refine hMh.mal_mono _ _ _ _ _ _ (hMh.mal_pres (by decide) hm1 hOwn1 hOpsAlPre)
    fun ⟨opsRaw, ⟨⟩⟩ m2 ⟨⟨hOpsAlF, h2⟩, hOp2⟩ => ?_
  dsimp only at h2 ⊢
  by_cases hop : opsRaw = 0#64
  · rw [ite_eq_left hop] at h2 ⊢
    exact hMh.free_mono _ _ _ _ _ _ h2 fun () m3 h3 => hErr 15#32 m3 (by decide) h3
  rw [ite_eq_right hop] at h2 ⊢
  have hOpsAl : opsRaw.toNat % 8 = 0 := hOpsAlF hop
  obtain ⟨hm2All, _, hOwnK2, hNeOp⟩ := hOp2 hop
  let kept1 : List (BitVec 64 × BitVec 64) := [(40#64, ctxRaw), (216#64, st)]
  rcases h2 with ⟨pChk, pES, pIP, pDE, pAI, c0, c1, c2, c3, c4, c5,
    o0, o1, o2, o3, o4, o5, o6, o7, Rm, hA, hB, hC, hD, hE, hm2, hk3⟩
  obtain ⟨mBlk2, mRm2, hu2, hd2, hBlk2, hRm2⟩ := sep_iff.mp hm2
  have hm2Eq : (lkSfCtxMem ctxRaw c0 c1 c2 c3 c4 c5 ⋆
      lkAddDeclTcOpsMem opsRaw o0 o1 o2 o3 o4 o5 o6 o7 ⋆ Eq mRm2) m2 :=
    sep_iff.mpr ⟨mBlk2, mRm2, hu2, hd2, hBlk2, rfl⟩
  refine ⟨pChk, pES, pIP, pDE, pAI, c0, c1, c2, c3, c4, c5,
    o0, o1, o2, o3, o4, o5, o6, o7, Eq mRm2, hA, hB, hC, hD, hE, hm2Eq, fun m3 hm3 => ?_⟩
  have hm3Rm : (lkSfCtxMem ctxRaw st hooks 0#64 0#64 0#32 0#32 ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆ Rm) m3 :=
    sep_mono_r (fun _ h => h ▸ hRm2) hm3
  obtain ⟨hP3, hOwn3⟩ := sep_sameDom_replace_coreLocal (sfScratchOwned_local hMh.own_local kept1)
    (dom := fun k => (∃ i < 40, k = ctxRaw + BitVec.ofNat 64 i) ∨
      (∃ i < 56, k = opsRaw + BitVec.ofNat 64 i))
    (fun _ h => sep_dom_iff (fun _ => region_mem_iff) (fun _ => region_mem_iff) h)
    (fun _ h => sep_dom_iff (fun _ hc => region_mem_iff (lkSfCtxMem_to_region hc))
      (fun _ ho => region_mem_iff (lkAddDeclTcOpsMem_to_region ho)) h)
    (by fperm hm2All : ((LkLiveHeapInvCore rt H0 ⋆ (lkEnvLiveMem H0 envPtr lkenv ⋆
      sfTcStateInitMem st rt 0#64 envPtr ⋆ sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 56#64 opsRaw ⋆
      RoFrame ⋆ F0)) ⋆ (region ctxRaw 40 ⋆ region opsRaw 56)) m2)
    hm2Eq hm3 hOwnK2
  let ExtFrame := SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr st hooks ctxRaw
    opsRaw RoFrame
  have hExt3 : (LkLiveHeapInvCore rt H0 ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
      lkEnvLiveMem H0 envPtr lkenv ⋆ ExtFrame ⋆ F0) m3 := by
    have t1 : (lkSfCtxMem ctxRaw st hooks 0#64 0#64 0#32 0#32 ⋆
        (LkLiveHeapInvCore rt H0 ⋆ lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
         lkEnvLiveMem H0 envPtr lkenv ⋆ sfTcStateInitMem st rt 0#64 envPtr ⋆
         sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 56#64 opsRaw ⋆ RoFrame ⋆ F0)) m3 := by fperm hP3
    have t2 := sep_mono (P' := fun m => ∃ (mR fu : BitVec 64) (lE pC : BitVec 32),
        lkSfCtxMem ctxRaw st hooks mR fu lE pC m)
      (fun _ hc => ⟨0#64, 0#64, 0#32, 0#32, hc⟩) t1
    dsimp only [ExtFrame, SfDeclStepExtFrame]; fperm t2
  have hLive3 : SfLiveEnvMem (lkConcreteHeapDen rt) H0 envPtr lkenv m3 :=
    ⟨lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆ ExtFrame ⋆ F0, by
      dsimp only [lkConcreteHeapDen]; fperm hExt3⟩
  have hInv3 : SfDeclLoopInvCastB rt envPtr budSub bud oc lkenv env H0 m3 :=
    ⟨hInv.1, hInv.2.1, hInv.2.2.1, hInv.2.2.2.1, sfLiveEnvMem_to_heapInv hLive3, hLive3⟩
  have hRoM : SfAdOpsRoMatch ro pChk pES pIP pDE pAI := ⟨hA, hB, hC, hD, hE⟩
  have hPol1 := sfDeclPolicyOn_to_phase1 hPolOn
  have hDeclP := sfDeclsLiveIn_head hLiveArr
  obtain ⟨hWf3, hAdPre3⟩ := hk3 m3 hm3Rm
  obtain ⟨addrs, ha0, ha1, ha2, ha3, ha4, ha5, hTcRest⟩ :=
    hTc rt 0#64 envPtr st hooks ctxRaw opsRaw p pChk pES pIP pDE pAI d hRoM
  obtain ⟨hTcCore, hIndAll⟩ := hTcRest budSub bud oc lkenv env H0 (fun q => q ∈ p :: ps) RoFrame
    hInv3.1 hInv3.2.1 hInv3.2.2.1
  have hDenStep : ∃ (den : Env.InductiveCicBridge.LkHeapDen),
      den.denEnv m3 envPtr lkenv ∧
      (∀ lkenv' m', den.denEnv m' envPtr lkenv' →
        ∃ (H' : LkHeapMap) (F' : Mem 64 → Prop),
          LkHeapLeOn (HeapReach H0 (fun q => q ∈ p :: ps)) H0 H' ∧
          SfScratchOwned (sfScratchOwn rt) kept1 m' ∧
          (SfLiveEnvCore (lkConcreteHeapDen rt) H' envPtr lkenv' ⋆
            region opsRaw 56 ⋆ ExtFrame ⋆ F') m') ∧
      AddDeclStepFaithfulCastB budSub bud oc sfRealC0AddDeclCoreExtEnv Ψ ro den addrs env lkenv
        rt 0#64 envPtr p opsRaw d m3 := by
    by_cases hInd : ∃ lpsI np tys isU, d = .inductDecl lpsI np tys isU
    · obtain ⟨lpsI, np, tys, isU, rfl⟩ := hInd
      obtain ⟨hTcInd, S_addInd, hHeap, hIndF⟩ := hIndAll lpsI np tys isU rfl
      have hOps3 : sfOpsDenEnvFramed (lkConcreteHeapDen rt) addrs opsRaw H0
          (fun q => q ∈ p :: ps) ExtFrame
          (SfScratchOwned (sfScratchOwn rt) kept1) m3 envPtr lkenv := by
        have t : ((LkLiveHeapInvCore rt H0 ⋆
            lkAddDeclTcOpsMem opsRaw addrs.checkFn addrs.ensureSortFn addrs.isPropFn
              addrs.isDefEqFn addrs.addIndFn addrs.tcCtx 0#32 0#32 ⋆
            lkEnvLiveMem H0 envPtr lkenv) ⋆ (ExtFrame ⋆ F0)) m3 := by
          rw [ha0, ha1, ha2, ha3, ha4, ha5]; fperm hExt3
        exact ⟨H0, F0, LkHeapLeOn.refl _ H0, hOwn3,
          by fperm (sep_mono
            (P' := sfOpsEnvCore (lkConcreteHeapDen rt) addrs opsRaw H0 envPtr lkenv)
            (fun _ hc => ⟨0#32, 0#32, hc⟩) t)⟩
      have hisU : isU = false := hPol1.1
      have hPayB := addDeclPayloadB_induct_phase1 (Γext := sfRealC0AddDeclCoreExtEnv)
        hInv3.2.2.2.2.1 hOps3 hDeclP (fun _ => hisU ▸ hDeclP) List.mem_cons_self
        hPol1.2.1 hPol1.2.2 hHeap hIndF
      refine ⟨sfOpsLkHeapDenFramed (lkConcreteHeapDen rt) addrs opsRaw H0 (fun q => q ∈ p :: ps)
        ExtFrame (SfScratchOwned (sfScratchOwn rt) kept1) env lkenv lpsI, hOps3, ?_, hTcInd,
        addDeclPayloadCastB_of_induct_phase1 hΨm hPayB⟩
      intro lkenv' m' hDen'
      obtain ⟨H', F', hLe', hOwn', _, _, hCore'⟩ := sfOpsDenEnvFramed_to_liveEnvCore hDen'
      exact ⟨H', F', hLe', hOwn', hCore'⟩
    · have hNotInd : ∀ lps np tys isU, d ≠ .inductDecl lps np tys isU :=
        fun lps np tys isU heq => hInd ⟨lps, np, tys, isU, heq⟩
      obtain ⟨⟨Fwf, hSepWf⟩, hPin3⟩ := hWf3 H0 lkenv pChk pES pIP pDE pAI ctxRaw ExtFrame F0 hExt3
      have hEnv3 : sfOpsDenEnvFramedWf rt addrs opsRaw H0 (fun q => q ∈ p :: ps) ExtFrame
          (SfScratchOwned (sfScratchOwn rt) kept1) (lkDeclPinOn d) m3 envPtr lkenv := by
        have hsep1 : (SfEnvLiveCore rt H0 envPtr lkenv ⋆
            (lkAddDeclTcOpsMem opsRaw addrs.checkFn addrs.ensureSortFn addrs.isPropFn
              addrs.isDefEqFn addrs.addIndFn addrs.tcCtx 0#32 0#32 ⋆ ExtFrame ⋆ Fwf)) m3 := by
          rw [ha0, ha1, ha2, ha3, ha4, ha5]; fperm hSepWf
        obtain ⟨mS, mR, huS, hdS, ⟨es, cap, len, tomb, ver, upGen, qi, tl, slots, hS0⟩, hR0⟩ :=
          sep_iff.mp hsep1
        exact ⟨H0, 0#32, 0#32, Fwf, es, cap, len, tomb, ver, upGen, qi, tl, slots,
          LkHeapLeOn.refl _ H0, hOwn3,
          by fperm (sep_iff.mpr ⟨mS, mR, huS, hdS, hS0, hR0⟩ :
            (SfEnvLiveCoreAt rt H0 envPtr lkenv es cap len tomb ver upGen qi tl slots ⋆
              (lkAddDeclTcOpsMem opsRaw addrs.checkFn addrs.ensureSortFn addrs.isPropFn
                addrs.isDefEqFn addrs.addIndFn addrs.tcCtx 0#32 0#32 ⋆ ExtFrame ⋆ Fwf)) m3),
          fun _ => hPin3⟩
      have hPayU := sfOpsDen_addDeclPayloadU (allowNested := false)
        (Γext := sfRealC0AddDeclCoreExtEnv) (Ψ := Ψ) (ro := ro) (pool := 0#64) (env := env)
        sfRealC0AddDeclCoreExtEnv_compat sfKeepMetaOnFrame_ctxSt hOpsAl hDeclP
        List.mem_cons_self hNotInd hEnv3
      have hPayC : AddDeclPayloadCastB budSub sfRealC0AddDeclCoreExtEnv Ψ ro
          (sfOpsLkHeapDenFramedWf rt addrs opsRaw H0 (fun q => q ∈ p :: ps) ExtFrame
            (SfScratchOwned (sfScratchOwn rt) kept1) env lkenv
            (lkDeclLevelParams d) (lkDeclPinOn d))
          addrs env lkenv rt 0#64 envPtr p opsRaw d m3 := by
        cases d with
        | inductDecl lps np tys isU => exact absurd rfl (hNotInd lps np tys isU)
        | axDecl _ | defnDecl _ | thmDecl _ | opaqueDecl _ | quotDecl | mutualDefnDecl _ =>
          exact hPayU
      refine ⟨sfOpsLkHeapDenFramedWf rt addrs opsRaw H0 (fun q => q ∈ p :: ps) ExtFrame
        (SfScratchOwned (sfScratchOwn rt) kept1) env lkenv (lkDeclLevelParams d) (lkDeclPinOn d),
        hEnv3, ?_, hTcCore hNotInd, hPayC⟩
      intro lkenv' m' hDen'
      obtain ⟨H', _, F2', hLe', hOwn', _, _, _, hCore'⟩ := sfOpsDenEnvFramedWf_to_liveEnvCore hDen'
      exact ⟨H', F2', hLe', hOwn', hCore'⟩
  obtain ⟨den, hDen3, hDenOut, hStepF⟩ := hDenStep
  have hAdOut := addDeclStep_castB_sound_sf deps hSP hS modeV ro hL1Le hndRt hSup
    hInv3.2.1 hInv3.2.2.1 hPol1.1 hStepF hDen3 hAdPre3
  refine hAdM _ _ _ _ _ _ hAdOut fun ⟨rc, ⟨⟩⟩ m4 ⟨⟨h4, hCap64⟩, hOut4⟩ => ?_
  by_cases hrc : rc = 0#32
  · subst hrc
    obtain ⟨budSub', bud', lkenv', env', oc', hDen4, hOutC⟩ := hOut4 rfl
    obtain ⟨H4, F4, hLe4, hOwn4, hAll4⟩ := hDenOut lkenv' m4 hDen4
    have hOwnOp4 : sfScratchOwn rt 56#64 opsRaw m4 := by
      obtain ⟨regs, live, R, hm, hlv⟩ := hCap64 hop
      exact ⟨regs, live, R, hm,
        by rw [show allocCap (56#64 : BitVec 64).toNat = 64 by decide]; exact hlv⟩
    have hFlat4 : (LkLiveHeapInvCore rt H4 ⋆ region opsRaw 56 ⋆ sfScratchPad 56#64 opsRaw ⋆
        (region ctxRaw 40 ⋆ sfScratchPad 40#64 ctxRaw ⋆
         lkEnvLiveMem H4 envPtr lkenv' ⋆ sfTcStateInitMem st rt 0#64 envPtr ⋆
         RoFrame ⋆ F4)) m4 := by
      have t1 : ((fun m => ∃ (mR fu : BitVec 64) (lE pC : BitVec 32),
            lkSfCtxMem ctxRaw st hooks mR fu lE pC m) ⋆
          (LkLiveHeapInvCore rt H4 ⋆ region opsRaw 56 ⋆ sfScratchPad 56#64 opsRaw ⋆
           sfScratchPad 40#64 ctxRaw ⋆ lkEnvLiveMem H4 envPtr lkenv' ⋆
           sfTcStateInitMem st rt 0#64 envPtr ⋆ RoFrame ⋆ F4)) m4 := by
        dsimp only [SfLiveEnvCore, lkConcreteHeapDen, ExtFrame, SfDeclStepExtFrame] at hAll4
        fperm hAll4
      fperm (sep_mono (P' := region ctxRaw 40)
        (fun _ ⟨_, _, _, _, hc⟩ => lkSfCtxMem_to_region hc) t1)
    refine hMh.free_mono _ _ _ _ _ _
      (hMh.free_pres (sz := 56#64) (by decide) hop hFlat4 hOwnOp4 hOwn4
        (fun bp hbp => (hNeOp bp hbp).symm) h4)
      fun () m5 ⟨h5, hm5, hOwn5⟩ => ?_
    have hOwnCx5 : sfScratchOwn rt 40#64 ctxRaw m5 := hOwn5 (40#64, ctxRaw) List.mem_cons_self
    have hOwnK5 : SfScratchOwned (sfScratchOwn rt) [(216#64, st)] m5 :=
      fun bp hbp => hOwn5 bp (List.mem_cons_of_mem _ hbp)
    have hFlat5 : (LkLiveHeapInvCore rt H4 ⋆ region ctxRaw 40 ⋆ sfScratchPad 40#64 ctxRaw ⋆
        (lkEnvLiveMem H4 envPtr lkenv' ⋆ sfTcStateInitMem st rt 0#64 envPtr ⋆
         RoFrame ⋆ F4)) m5 := by fperm hm5
    refine hMh.free_mono _ _ _ _ _ _
      (hMh.free_pres (sz := 40#64) (by decide) hcx hFlat5 hOwnCx5 hOwnK5
        (fun bp hbp => (hNeCx bp hbp).symm) h5)
      fun () m6 ⟨hq6, hm6, hOwn6⟩ => ?_
    have hCore6 : (SfLiveEnvCore (lkConcreteHeapDen rt) H4 envPtr lkenv' ⋆
        sfTcStateInitMem st rt 0#64 envPtr ⋆ SfDeclsArrayMem declsPtr (idx + 1) ps ⋆
        sfScratchPad 216#64 st ⋆ F4) m6 := by
      dsimp only [SfLiveEnvCore, lkConcreteHeapDen, RoFrame] at hm6 ⊢; fperm hm6
    have hLive6 : SfLiveEnvMem (lkConcreteHeapDen rt) H4 envPtr lkenv' m6 :=
      sfLiveEnvMem_iff_core.mpr ⟨_, by fperm hCore6⟩
    have hInv6 : SfDeclLoopInvCastB rt envPtr budSub' bud' oc' lkenv' env' H4 m6 :=
      ⟨hOutC.1, hOutC.2.1, hOutC.2.2.1, Spec.VEnv.le_trans hInv.2.2.2.1 hOutC.2.2.2.1,
        sfLiveEnvMem_to_heapInv hLive6, hLive6⟩
    exact ⟨hq6, fun _ => ⟨budSub', bud', oc', lkenv', env', H4, F4, hInv6, hOwn6,
      hOutC.2.2.2.1, sfDeclsLiveIn_tail_mono_on hLiveArr hLe4, hCore6⟩⟩
  · refine hMh.free_mono _ _ _ _ _ _ h4 fun () _ h5 =>
      hMh.free_mono _ _ _ _ _ _ h5 fun () m6 hq6 => hErr rc m6 hrc hq6

/-- **Remaining `SF-E2b` Mode-V Universal Safety Contract (`SfSnapModeVSafePre`):**
single `lkSfModeVArenaSpec` precondition on `sfUnivModeVWellSizedDom` using `sfCheckDeclHooksInSpec`
(automatically discharges BOTH `hPrePol` AND `hPreNoPol` via
`sfCheckDeclHooksInSpec_le_realOut`!). -/
@[expose] def SfSnapModeVSafePre (L1Mod L2PlainMod L2Mod : Module)
    (semL2Plain semL2 : Env → Env) (ro : RoState) : Prop :=
  ∀ (ins : NativeInputs) (inBufs scrBufs : List (BitVec 64 × List UInt8)) (m0 : Mem 64),
    sfUnivModeVWellSizedDom ins = true →
    ArenaMatchesInputs inBufs ins →
    ArenaMatchesScratch scrBufs (lkSfArenaAbiModeV sfSlabLen).scratch →
    ArenaNoWrap inBufs →
    ArenaNoWrap scrBufs →
    (arenaMem inBufs ⋆ arenaMem scrBufs) m0 →
    lkSfModeVArenaSpec ro lkTcStateDestroyExtSpec
      (sfCheckDeclHooksInSpec ro (sf3bAdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 true ro))
      (nativeArgs inBufs scrBufs (lkSfArenaAbiModeV sfSlabLen).args.toList) m0
      (fun _ m' => ∃ (hits : BitVec 64) (Rh : Mem 64 → Prop),
        (cell64 (scrBufs[1]!).1 hits ⋆ Rh) m')
      (fun _ _ _ _ => False)

/-- **Remaining `SF-E2b` Plain Universal Safety Contract (`SfSnapPlainSafePre`):**
single `lkSfPlainArenaSpec` precondition on `sfUnivPlainArenaDom` using `sfCheckDeclHooksInSpec`. -/
@[expose] def SfSnapPlainSafePre (L1Mod L2PlainMod L2Mod : Module)
    (semL2Plain semL2 : Env → Env) (modeV : Bool) (ro : RoState) : Prop :=
  ∀ (ins : NativeInputs) (inBufs scrBufs : List (BitVec 64 × List UInt8)) (m0 : Mem 64),
    sfUnivPlainArenaDom ins = true →
    ArenaMatchesInputs inBufs ins →
    ArenaMatchesScratch scrBufs (lkSfArenaAbi sfSlabLen).scratch →
    ArenaNoWrap inBufs →
    ArenaNoWrap scrBufs →
    (arenaMem inBufs ⋆ arenaMem scrBufs) m0 →
    lkSfPlainArenaSpec lkTcStateDestroyExtSpec
      (sfCheckDeclHooksInSpec ro (sf3bAdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro))
      (nativeArgs inBufs scrBufs (lkSfArenaAbi sfSlabLen).args.toList) m0
      (fun _ _ => True) (fun _ _ _ _ => False)

end

private theorem lkSfDeclLoopSpec_sub_of_imp {S_d1 S_d2 : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    (hD2M : SpecMono S_d2) (hImp : ∀ xs m Q X, S_d1 xs m Q X → S_d2 xs m Q X) :
    ∀ {rt pool st dp hk idx dsP m K},
      lkSfDeclLoopSpec S_d1 rt pool st dp hk idx dsP m K →
      lkSfDeclLoopSpec S_d2 rt pool st dp hk idx dsP m K
  | _, _, _, _, _, _, [], _, _, h => h
  | _, _, _, _, _, _, _ :: _, _, _, ⟨hC, hS⟩ =>
    ⟨hC, hD2M _ _ _ _ _ _ (hImp _ _ _ _ hS) fun ⟨rc, ⟨⟩⟩ m1 h1 => by
      dsimp only at h1 ⊢; by_cases hr : rc ≠ 0#32
      · rw [ite_eq_left hr] at h1 ⊢; exact h1
      · rw [ite_eq_right hr] at h1 ⊢; exact lkSfDeclLoopSpec_sub_of_imp hD2M hImp h1⟩

private theorem lkSfDeclLoopSpec_of_bot {S_d2 : Spec [i64, i64, i64, i64, i32, i64] [i32]} :
    ∀ {rt pool st dp hk idx dsP m K},
      lkSfDeclLoopSpec (fun _ _ _ _ => False) rt pool st dp hk idx dsP m K →
      lkSfDeclLoopSpec S_d2 rt pool st dp hk idx dsP m K
  | _, _, _, _, _, _, [], _, _, h => h
  | _, _, _, _, _, _, _ :: _, _, _, ⟨_, hS⟩ => False.elim hS

private theorem lkSfCheckArenaNativeSpec_sub_decl
    {S_stDest : Spec [i64] []} {S_mv1 S_mv2 : Spec [i64, i64, i64, i64, i64] [i32]}
    {S_d1 S_d2 : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    (hLoop : ∀ {rt pool st dp hk idx dsP m K},
      lkSfDeclLoopSpec S_d1 rt pool st dp hk idx dsP m K →
      lkSfDeclLoopSpec S_d2 rt pool st dp hk idx dsP m K)
    (hMv : ∀ xs m Q X, S_mv1 xs m Q X → S_mv2 xs m Q X) :
    ∀ xs m Q X,
      lkSfCheckArenaNativeSpec lkRtInitSpec lkRtAddRegionSpec
        (lkSfRunArenaDecodedSpec c0MheapMallocSpec c0MheapFreeSpec
          (univDecodeFileSpec lkDecodeModel) (univDecodeModeVBlobSpec lkDecodeModel) S_mv1
          (lkSfCheckFileFromEmptySpec c0MheapMallocSpec c0MheapFreeSpec sfEnvInitSpec
            lkEnvDestroyExtSpec (lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec
              lkTcStateInitExtSpec S_stDest S_d1))
          (univFreeModeVSpecSpec lkDecodeModel) (univFreeObjArraySpec lkDecodeModel))
        lkRtDestroySpec xs m Q X →
      lkSfCheckArenaNativeSpec lkRtInitSpec lkRtAddRegionSpec
        (lkSfRunArenaDecodedSpec c0MheapMallocSpec c0MheapFreeSpec
          (univDecodeFileSpec lkDecodeModel) (univDecodeModeVBlobSpec lkDecodeModel) S_mv2
          (lkSfCheckFileFromEmptySpec c0MheapMallocSpec c0MheapFreeSpec sfEnvInitSpec
            lkEnvDestroyExtSpec (lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec
              lkTcStateInitExtSpec S_stDest S_d2))
          (univFreeModeVSpecSpec lkDecodeModel) (univFreeObjArraySpec lkDecodeModel))
        lkRtDestroySpec xs m Q X := by
  have hDecls : ∀ xs m Q X,
      lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec S_stDest S_d1
        xs m Q X →
      lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec S_stDest S_d2
        xs m Q X := by
    rintro ⟨rt, pool, env, dp, nd, hk, ⟨⟩⟩ m Q X h
    dsimp only [lkSfCheckDeclsHooksSpec, lkCps] at h ⊢
    by_cases h0 : rt = 0#64 ∨ env = 0#64; · rw [ite_eq_left h0] at h ⊢; exact h
    rw [ite_eq_right h0] at h ⊢; rcases h with ⟨u, R0, hm0, hbr⟩; refine ⟨u, R0, hm0, ?_⟩
    by_cases hu : u ≠ 0#64; · rw [ite_eq_left hu] at hbr ⊢; exact hbr
    rw [ite_eq_right hu] at hbr ⊢
    by_cases hnd : nd ≠ 0#64 ∧ dp = 0#64; · rw [ite_eq_left hnd] at hbr ⊢; exact hbr
    rw [ite_eq_right hnd] at hbr ⊢
    refine lkCps_mono c0MheapMallocSpec_mono_d2 hbr fun ⟨st, ⟨⟩⟩ m1 h1 => ?_
    dsimp only at h1 ⊢; by_cases hs : st = 0#64; · rw [ite_eq_left hs] at h1 ⊢; exact h1
    rw [ite_eq_right hs] at h1 ⊢
    refine lkCps_mono lkTcStateInitExtSpec_mono h1 fun ⟨ok, ⟨⟩⟩ m2 h2 => ?_
    dsimp only at h2 ⊢; by_cases ho : ok = 0#32; · rw [ite_eq_left ho] at h2 ⊢; exact h2
    rw [ite_eq_right ho] at h2 ⊢; rcases h2 with ⟨ds, hl, hf, hlp⟩; exact ⟨ds, hl, hf, hLoop hlp⟩
  have hFile : ∀ xs m Q X,
      lkSfCheckFileFromEmptySpec c0MheapMallocSpec c0MheapFreeSpec sfEnvInitSpec lkEnvDestroyExtSpec
        (lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec S_stDest
          S_d1) xs m Q X →
      lkSfCheckFileFromEmptySpec c0MheapMallocSpec c0MheapFreeSpec sfEnvInitSpec lkEnvDestroyExtSpec
        (lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec S_stDest
          S_d2) xs m Q X := by
    rintro ⟨rt, pool, dp, nd, hk, ⟨⟩⟩ m Q X h; dsimp only [lkSfCheckFileFromEmptySpec] at h ⊢
    by_cases hr : rt = 0#64; · rw [ite_eq_left hr] at h ⊢; exact h
    rw [ite_eq_right hr] at h ⊢
    refine lkCps_mono c0MheapMallocSpec_mono_d2 h fun ⟨er, ⟨⟩⟩ m1 h1 => ?_
    dsimp only at h1 ⊢; by_cases he : er = 0#64; · rw [ite_eq_left he] at h1 ⊢; exact h1
    rw [ite_eq_right he] at h1 ⊢
    exact lkCps_mono sfEnvInitSpec_mono_d2 h1 fun () m2 h2 => hDecls _ m2 _ _ h2
  rintro ⟨sp, sl, fp, fl, mv, oh, ⟨⟩⟩ m Q X h
  dsimp only [lkSfCheckArenaNativeSpec, sfWriteOptU64] at h ⊢
  have hTail : ∀ m0, (if sp = 0#64 ∨ sl.ult 4096#64 = true then Q (15#64, ()) m0 else
      lkCps lkRtInitSpec (sp, ()) (fun () m1 => lkCps lkRtAddRegionSpec
        (sp, sp + 1600#64, sl - 1600#64, ()) (fun (ok, ()) m2 => if ok = 0#64 then
          lkCps lkRtDestroySpec (sp, ()) (fun () m3 => Q (15#64, ()) m3) m2
        else lkCps (lkSfRunArenaDecodedSpec c0MheapMallocSpec c0MheapFreeSpec
          (univDecodeFileSpec lkDecodeModel) (univDecodeModeVBlobSpec lkDecodeModel) S_mv1
          (lkSfCheckFileFromEmptySpec c0MheapMallocSpec c0MheapFreeSpec sfEnvInitSpec
            lkEnvDestroyExtSpec (lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec
              lkTcStateInitExtSpec S_stDest S_d1))
          (univFreeModeVSpecSpec lkDecodeModel) (univFreeObjArraySpec lkDecodeModel))
          (sp, fp, fl, mv, oh, ()) (fun (rc, ()) m3 => ∃ l Rl, (cell64 (sp + 1576#64) l ⋆ Rl) m3 ∧
            lkCps lkRtDestroySpec (sp, ()) (fun () m4 =>
              Q (if rc = 0#64 ∧ l ≠ 0#64 then 13#64 else rc, ()) m4) m3) m2) m1) m0) →
      (if sp = 0#64 ∨ sl.ult 4096#64 = true then Q (15#64, ()) m0 else
      lkCps lkRtInitSpec (sp, ()) (fun () m1 => lkCps lkRtAddRegionSpec
        (sp, sp + 1600#64, sl - 1600#64, ()) (fun (ok, ()) m2 => if ok = 0#64 then
          lkCps lkRtDestroySpec (sp, ()) (fun () m3 => Q (15#64, ()) m3) m2
        else lkCps (lkSfRunArenaDecodedSpec c0MheapMallocSpec c0MheapFreeSpec
          (univDecodeFileSpec lkDecodeModel) (univDecodeModeVBlobSpec lkDecodeModel) S_mv2
          (lkSfCheckFileFromEmptySpec c0MheapMallocSpec c0MheapFreeSpec sfEnvInitSpec
            lkEnvDestroyExtSpec (lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec
              lkTcStateInitExtSpec S_stDest S_d2))
          (univFreeModeVSpecSpec lkDecodeModel) (univFreeObjArraySpec lkDecodeModel))
          (sp, fp, fl, mv, oh, ()) (fun (rc, ()) m3 => ∃ l Rl, (cell64 (sp + 1576#64) l ⋆ Rl) m3 ∧
            lkCps lkRtDestroySpec (sp, ()) (fun () m4 =>
              Q (if rc = 0#64 ∧ l ≠ 0#64 then 13#64 else rc, ()) m4) m3) m2) m1) m0) := by
    intro m0 ht
    by_cases hb : sp = 0#64 ∨ sl.ult 4096#64 = true; · rw [ite_eq_left hb] at ht ⊢; exact ht
    rw [ite_eq_right hb] at ht ⊢
    refine lkCps_mono lkRtInitSpec_mono_d2 ht fun () m1 h1 =>
      lkCps_mono lkRtAddRegionSpec_mono_d2 h1 fun ⟨ok, ⟨⟩⟩ m2 h2 => ?_
    dsimp only at h2 ⊢; by_cases ho : ok = 0#64; · rw [ite_eq_left ho] at h2 ⊢; exact h2
    rw [ite_eq_right ho] at h2 ⊢
    replace h2 := lkCps_to_spec h2; refine spec_to_lkCps ?_
    dsimp only [lkSfRunArenaDecodedSpec] at h2 ⊢
    refine lkCps_mono c0MheapMallocSpec_mono_d2 h2 fun ⟨ab, ⟨⟩⟩ m3 h3 => ?_
    dsimp only at h3 ⊢; by_cases hab : ab = 0#64; · rw [ite_eq_left hab] at h3 ⊢; exact h3
    rw [ite_eq_right hab] at h3 ⊢
    rcases h3 with ⟨d0, d1, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, Rab, hmab, hkab⟩
    refine ⟨d0, d1, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, Rab, hmab, fun m4 hm4 => ?_⟩
    refine lkCps_mono (univDecodeFileSpec_mono lkDecodeModel) (hkab m4 hm4)
      fun ⟨drc, ⟨⟩⟩ m5 h5 => ?_
    dsimp only at h5 ⊢; by_cases hd : drc ≠ 0#32; · rw [ite_eq_left hd] at h5 ⊢; exact h5
    rw [ite_eq_right hd] at h5 ⊢
    by_cases hmv0 : mv ≠ 0#64
    · rw [ite_eq_left hmv0] at h5 ⊢
      refine lkCps_mono (univDecodeModeVBlobSpec_mono lkDecodeModel) h5 fun ⟨mrc, ⟨⟩⟩ m6 h6 => ?_
      dsimp only at h6 ⊢; rcases h6 with ⟨dp, nd, Rd, hmd, hbr⟩; refine ⟨dp, nd, Rd, hmd, ?_⟩
      by_cases hmrc : mrc ≠ 0#32; · rw [ite_eq_left hmrc] at hbr ⊢; exact hbr
      rw [ite_eq_right hmrc] at hbr ⊢; exact hMv _ _ _ _ hbr
    · rw [ite_eq_right hmv0] at h5 ⊢
      rcases h5 with ⟨dp, nd, Rd, hmd, hpl⟩; exact ⟨dp, nd, Rd, hmd, hFile _ _ _ _ hpl⟩
  by_cases hoh : oh = 0#64; · rw [ite_eq_left hoh] at h ⊢; exact hTail m h
  rw [ite_eq_right hoh] at h ⊢
  rcases h with ⟨o, R, hm, hk⟩; exact ⟨o, R, hm, fun m0 hm0 => hTail m0 (hk m0 hm0)⟩

private theorem lkSfModeVArenaSpec_sub_decl {ro : RoState} {S_stDest : Spec [i64] []}
    {S_d1 S_d2 : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    (hL : ∀ {rt pool st dp hk idx dsP m K},
      lkSfDeclLoopSpec S_d1 rt pool st dp hk idx dsP m K →
      lkSfDeclLoopSpec S_d2 rt pool st dp hk idx dsP m K) :
    ∀ xs m Q X, lkSfModeVArenaSpec ro S_stDest S_d1 xs m Q X →
      lkSfModeVArenaSpec ro S_stDest S_d2 xs m Q X := by
  have hFile : ∀ xs m Q X,
      lkSfCheckFileFromEmptySpec c0MheapMallocSpec c0MheapFreeSpec sfEnvInitSpec lkEnvDestroyExtSpec
        (lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec S_stDest
          S_d1) xs m Q X →
      lkSfCheckFileFromEmptySpec c0MheapMallocSpec c0MheapFreeSpec sfEnvInitSpec lkEnvDestroyExtSpec
        (lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec S_stDest
          S_d2) xs m Q X := by
    rintro ⟨rt, pool, dp, nd, hk, ⟨⟩⟩ m Q X h; dsimp only [lkSfCheckFileFromEmptySpec] at h ⊢
    by_cases hr : rt = 0#64; · rw [ite_eq_left hr] at h ⊢; exact h
    rw [ite_eq_right hr] at h ⊢
    refine lkCps_mono c0MheapMallocSpec_mono_d2 h fun ⟨er, ⟨⟩⟩ m1 h1 => ?_
    dsimp only at h1 ⊢; by_cases he : er = 0#64; · rw [ite_eq_left he] at h1 ⊢; exact h1
    rw [ite_eq_right he] at h1 ⊢
    refine lkCps_mono sfEnvInitSpec_mono_d2 h1 fun () m2 h2 => ?_
    replace h2 := tcCps_to_spec h2; refine spec_to_tcCps ?_
    dsimp only [lkSfCheckDeclsHooksSpec] at h2 ⊢
    rw [ite_eq_right (by rintro (rfl | rfl); exact hr rfl; exact he rfl)] at h2 ⊢
    rcases h2 with ⟨u, R0, hm0, hbr⟩; refine ⟨u, R0, hm0, ?_⟩
    by_cases hu : u ≠ 0#64; · rw [ite_eq_left hu] at hbr ⊢; exact hbr
    rw [ite_eq_right hu] at hbr ⊢
    by_cases hnd : nd ≠ 0#64 ∧ dp = 0#64; · rw [ite_eq_left hnd] at hbr ⊢; exact hbr
    rw [ite_eq_right hnd] at hbr ⊢
    refine lkCps_mono c0MheapMallocSpec_mono_d2 hbr fun ⟨st, ⟨⟩⟩ m3 h3 => ?_
    dsimp only at h3 ⊢; by_cases hs : st = 0#64; · rw [ite_eq_left hs] at h3 ⊢; exact h3
    rw [ite_eq_right hs] at h3 ⊢
    refine lkCps_mono lkTcStateInitExtSpec_mono h3 fun ⟨ok, ⟨⟩⟩ m4 h4 => ?_
    dsimp only at h4 ⊢; by_cases ho : ok = 0#32; · rw [ite_eq_left ho] at h4 ⊢; exact h4
    rw [ite_eq_right ho] at h4 ⊢; rcases h4 with ⟨ds, hl, hf, hlp⟩; exact ⟨ds, hl, hf, hL hlp⟩
  refine lkSfCheckArenaNativeSpec_sub_decl hL fun ⟨rt, dp, nd, mv, oh, ⟨⟩⟩ m Q X h => ?_
  dsimp only [lkSfCheckFileModeVSpec] at h ⊢
  by_cases h0 : rt = 0#64 ∨ mv = 0#64; · rw [ite_eq_left h0] at h ⊢; exact h
  rw [ite_eq_right h0] at h ⊢; rcases h with ⟨en, Re, hme, hbr⟩; refine ⟨en, Re, hme, ?_⟩
  by_cases hen : en = 0#32; · rw [ite_eq_left hen] at hbr ⊢; exact hbr
  rw [ite_eq_right hen] at hbr ⊢
  refine lkCps_mono c0MheapMallocSpec_mono_d2 hbr fun ⟨blk, ⟨⟩⟩ m1 h1 => ?_
  dsimp only at h1 ⊢; by_cases hb : blk = 0#64; · rw [ite_eq_left hb] at h1 ⊢; exact h1
  rw [ite_eq_right hb] at h1 ⊢
  refine lkCps_mono lkTcStateInitExtSpec_mono h1 fun ⟨ok, ⟨⟩⟩ m2 h2 => ?_
  dsimp only at h2 ⊢; by_cases ho : ok = 0#32; · rw [ite_eq_left ho] at h2 ⊢; exact h2
  rw [ite_eq_right ho] at h2 ⊢
  rcases h2 with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, p1, p2, c0, c1, c2, c3, t0, t1, t2, t3,
    t4, t5, t6, u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, Rm, hA, hB, hm2, hk3⟩
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, p1, p2, c0, c1, c2, c3, t0, t1, t2, t3, t4, t5,
    t6, u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, Rm, hA, hB, hm2, fun m3 hm3 =>
      lkCps_mono lkCpp0AccelHooksInitSpec_mono_m (hk3 m3 hm3) fun () m4 h4 => hFile _ m4 _ _ h4⟩

public section

/-- **Master Reduced-Assumption Arch-Free Mode-V `hbodySpec` Bridge in `sfCanonΓWithNb`:**
eliminates `Γplain`, `Γnb`, `Γ`, `hwp`, `hwpNb`, `hnbExtAgree`, `hStD`, `hDeclOut`, `hStep`,
`hDriver`, `CodeSpec.Conforms`, `hKmF`, and `hEnvWf3a` — taking ONLY `(hTc, hPre)`! -/
theorem sfUnivModeV_reduced_hbodySpec_withNb {CanonAxOk : LkAxiomVal → Prop}
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (hSP : ∀ Γ₀, EnvPostMono Γ₀ → EnvPostMono (semL2Plain Γ₀))
    (hS : ∀ Γ₀, EnvPostMono Γ₀ → EnvPostMono (semL2 Γ₀))
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    (bins : List VerifiedNativeBin) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hfl : minFloor ≤ maxB) (hsc : stepCost ≤ maxB)
    (hTc : SfSnapTcIndHyp L1Mod L2PlainMod L2Mod semL2Plain semL2 true ro)
    (hPre : SfSnapModeVSafePre L1Mod L2PlainMod L2Mod semL2Plain semL2 ro) :
    ∀ (ins : NativeInputs), sfUnivModeVWellSizedDom ins = true →
      ∀ (inBufs scrBufs : List (BitVec 64 × List UInt8)),
        ArenaMatchesInputs inBufs ins →
        ArenaMatchesScratch scrBufs (lkSfArenaAbiModeV sfSlabLen).scratch →
        ArenaNoWrap inBufs → ArenaNoWrap scrBufs →
        ∀ m0 : Mem 64, (arenaMem inBufs ⋆ arenaMem scrBufs) m0 →
          Func.wpRoInd ro (sfCanonΓWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 bins ro)
            (sfAdCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
              (sfCanonΓWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 bins) ro)
            lk_sf_check_arena_native.body
            (nativeArgs inBufs scrBufs (lkSfArenaAbiModeV sfSlabLen).args.toList) m0
            (fun rets m' =>
              ∃ outs : NativeOutputs,
                ArenaReadsOuts m' scrBufs (lkSfArenaAbiModeV sfSlabLen).outs outs ∧
                sfUnivNativePostCastB CanonAxOk ins ⟨rets.1, outs⟩)
            (fun _ _ _ _ => False) := by
  intro ins hdom inBufs scrBufs hin hscr hnwi hnws m0 hm0
  obtain ⟨hsz, hMv8, hMvTl⟩ := sfUnivModeVWellSizedDom_to_props hdom
  have hOutM := lkSfCheckDeclHooksSpec_mono (ro := ro)
    c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2
    (sfEnvAddDeclRealSpec_mono (L1Mod := L1Mod) (L2PlainMod := L2PlainMod) (L2Mod := L2Mod)
      (semL2Plain := semL2Plain) hS true ro)
  have hPreIn := hPre ins inBufs scrBufs m0 hdom hin hscr hnwi hnws hm0
  have hPreOut := lkSfModeVArenaSpec_sub_decl
    (lkSfDeclLoopSpec_sub_of_imp hOutM
      (sfCheckDeclHooksInSpec_le_realOut deps hSP hS true ro hL1Le hndRt)) _ _ _ _ hPreIn
  exact wpRoInd_sfCanonΓ_to_withNb deps ro bins
    (lk_sf_check_arena_native_modeV_hbody_castB_bridge deps api hL2Sub true ro hL1Le hndRt hfl hsc
      (by decide) lkTcStateDestroyExtSpec_mono (fun _ _ _ _ _ h => h)
      (sfL2_has_tc_state_destroy_ext api (sfCanonΓ1b_of_L1 deps true ro hL1Le) hndRt hfl hsc
        (Nat.le_refl _))
      hOutM (sf3bEnvAt_has_check_decl_hooks_real deps hS true ro hL1Le hndRt)
      hsz hin hscr hnwi (fun _ => hMv8) (fun _ => hMvTl) hm0
      (fun sp hk envRaw st dp => sfLoopStepSoundCastB_of_snap deps hSP hS true ro hL1Le hndRt hTc
        sp st envRaw dp hk)
      (fun _ => hPreIn) (fun _ => hPreOut))

/-- **Master Reduced-Assumption Arch-Free Plain `hbodySpec` Bridge in `sfCanonΓ`:**
eliminates `hStD`, `hDeclOut`, `hStep`, `hBridge`, `CodeSpec.Conforms`, `hKmF`, and `hEnvWf3a` —
taking ONLY `(hTc, hPre)`! -/
theorem sfUnivPlain_reduced_hbodySpec {CanonAxOk : LkAxiomVal → Prop}
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (hSP : ∀ Γ₀, EnvPostMono Γ₀ → EnvPostMono (semL2Plain Γ₀))
    (hS : ∀ Γ₀, EnvPostMono Γ₀ → EnvPostMono (semL2 Γ₀))
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    (modeV : Bool) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hfl : minFloor ≤ maxB) (hsc : stepCost ≤ maxB)
    (hTc : SfSnapTcIndHyp L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
    (hPre : SfSnapPlainSafePre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) :
    ∀ (ins : NativeInputs), sfUnivPlainArenaDom ins = true →
      ∀ (inBufs scrBufs : List (BitVec 64 × List UInt8)),
        ArenaMatchesInputs inBufs ins →
        ArenaMatchesScratch scrBufs (lkSfArenaAbi sfSlabLen).scratch →
        ArenaNoWrap inBufs → ArenaNoWrap scrBufs →
        ∀ m0 : Mem 64, (arenaMem inBufs ⋆ arenaMem scrBufs) m0 →
          Func.wpRoInd ro (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
            (sfAdCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
              (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV) ro)
            lk_sf_check_arena_native.body
            (nativeArgs inBufs scrBufs (lkSfArenaAbi sfSlabLen).args.toList) m0
            (fun rets m' =>
              ∃ outs : NativeOutputs,
                ArenaReadsOuts m' scrBufs (lkSfArenaAbi sfSlabLen).outs outs ∧
                sfUnivNativePostCastB CanonAxOk ins ⟨rets.1, outs⟩)
            (fun _ _ _ _ => False) := by
  intro ins hdom inBufs scrBufs hin hscr hnwi hnws m0 hm0
  have hsz : ins.size = 1 := by
    unfold sfUnivPlainArenaDom lkSfArenaDom at hdom
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hdom; exact hdom.2
  have hOutM := lkSfCheckDeclHooksSpec_mono (ro := ro)
    c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2
    (sfEnvAddDeclRealSpec_mono (L1Mod := L1Mod) (L2PlainMod := L2PlainMod) (L2Mod := L2Mod)
      (semL2Plain := semL2Plain) hS modeV ro)
  have hPreIn := hPre ins inBufs scrBufs m0 hdom hin hscr hnwi hnws hm0
  have hPreOut := lkSfCheckArenaNativeSpec_sub_decl
    (lkSfDeclLoopSpec_sub_of_imp hOutM
      (sfCheckDeclHooksInSpec_le_realOut deps hSP hS modeV ro hL1Le hndRt))
    (fun _ _ _ _ h => h) _ _ _ _ hPreIn
  exact lk_sf_check_arena_native_plain_hbody_castB_bridge deps api hL2Sub modeV ro hL1Le hndRt
    hfl hsc (by decide) lkTcStateDestroyExtSpec_mono (fun _ _ _ _ _ h => h)
    (sfL2_has_tc_state_destroy_ext api (sfCanonΓ1b_of_L1 deps modeV ro hL1Le) hndRt hfl hsc
      (Nat.le_refl _))
    hOutM (sf3bEnvAt_has_check_decl_hooks_real deps hS modeV ro hL1Le hndRt)
    hsz hin hscr hnwi hm0
    (fun sp envRaw st dp => sfLoopStepSoundCastB_of_snap deps hSP hS modeV ro hL1Le hndRt hTc
      sp st envRaw dp 0#64)
    (fun _ => hPreIn) (fun _ => hPreOut)

/-! ## 5. Concrete Positive Finite-`Mem 64` Non-Vacuity Witnesses & `100%` `#assert_std3` -/

/-- Positive concrete `sfCheckDeclHooksInSpec` Mode-V arena precondition witness on
`nvModeVArenaMem nvEmptyLksfBytes nvValidLkmvBlob` (`0` unproved hypotheses!). -/
theorem nv_sfCheckDeclHooksInSpec_modeV_empty_pre (ro : RoState) (Ψ : CodeSpecEnv)
    {pCb pExec : BitVec 64} (hCb : ro.codeAddr "lk_sf_mode_v_cb" = some pCb)
    (hEx : ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec) :
    lkSfModeVArenaSpec ro lkTcStateDestroyExtSpec (sfCheckDeclHooksInSpec ro Ψ)
      (0x100000#64, BitVec.ofNat 64 sfSlabLen, 0x140008#64,
        BitVec.ofNat 64 nvEmptyLksfBytes.length, 0x14001C#64, 0x140000#64, ())
      (nvModeVArenaMem nvEmptyLksfBytes nvValidLkmvBlob)
      (fun _ m' => ∃ Rh, (cell64 0x140000#64 0#64 ⋆ Rh) m') (fun _ _ _ _ => False) :=
  lkSfModeVArenaSpec_sub_decl lkSfDeclLoopSpec_of_bot _ _ _ _ (nv_modeV_arena_ext_pre ro hCb hEx)

/-- Positive concrete witness uniting real compiled-C0 `SF-3a` (`sfRealC0AddDeclCoreExtEnv_compat`),
unconditional `sfKeepMetaOnFrame_ctxSt`, and `SF-3a`'s non-empty ST-refcount + live-`opsPtr`/
`envPtr`/`ctxPtr` + live-`.mpz` `sfOpsDenEnvFramedWf` (`pinOn = false` & `true`)! -/
theorem nv_sfSnap_realC0_and_stRefcount_witness (ro : RoState) (Ψ : RoState → CodeSpecEnv)
    (rt pool envPtr st hooks ctxRaw opsRaw : BitVec 64) (RoFrame : Mem 64 → Prop) :
    AddDeclCoreExtCompat sfRealC0AddDeclCoreExtEnv ∧
    KeepMetaOnFrame rt
      (SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt pool envPtr st hooks ctxRaw opsRaw
        RoFrame)
      (SfScratchOwned (sfScratchOwn rt) [(40#64, ctxRaw), (216#64, st)]) ∧
    ∃ (rtW opsW envW : BitVec 64) (addrs : LkTcCallbackAddrs) (H : LkHeapMap)
      (ExtF : Mem 64 → Prop) (m3 : Mem 64),
      sfOpsDenEnvFramedWf rtW addrs opsW H (fun p => p = 9#64) ExtF (fun _ => True) true m3
        envW {} := by
  obtain ⟨rtW, opsW, envW, _, _, _, _, addrs, H, _, ExtF, m3,
    _, _, _, _, _, _, _, _, _, _, _, hEnvTrue, _, _, _⟩ :=
    nv_sfOpsDen_stRefcount_liveOpsEnv_mpz_witness Ψ ro 0#64
  exact ⟨sfRealC0AddDeclCoreExtEnv_compat, sfKeepMetaOnFrame_ctxSt,
    rtW, opsW, envW, addrs, H, ExtF, m3, hEnvTrue⟩

/-- Positive concrete `Func.wpRoInd` Mode-V witness directly in **`sfCanonΓWithNb`** on finite
`nvModeVArenaMem nvEmptyLksfBytes nvValidLkmvBlob` (discharging `0` extra hyps!). -/
theorem nv_sfCanonΓWithNb_modeV_concrete_mem {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    (bins : List VerifiedNativeBin) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hfl : minFloor ≤ maxB) (hsc : stepCost ≤ maxB) {pCb pExec : BitVec 64}
    (hCb : ro.codeAddr "lk_sf_mode_v_cb" = some pCb)
    (hEx : ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec) :
    let m0 := nvModeVArenaMem nvEmptyLksfBytes nvValidLkmvBlob
    (region 0x100000#64 sfSlabLen ⋆ cell64 0x140000#64 0#64 ⋆
      bytes 0x140008#64 nvEmptyLksfBytes ⋆ bytes 0x14001C#64 nvValidLkmvBlob) m0 ∧
    Func.wpRoInd ro (sfCanonΓWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 bins ro)
      (sfAdCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
        (sfCanonΓWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 bins) ro)
      lk_sf_check_arena_native.body
      (0x100000#64, BitVec.ofNat 64 sfSlabLen, 0x140008#64,
        BitVec.ofNat 64 nvEmptyLksfBytes.length, 0x14001C#64, 0x140000#64, ()) m0
      (fun (rc64, ()) m' =>
        (∃ Rh, (cell64 0x140000#64 0#64 ⋆ Rh) m') ∧
        (rc64 = 0#64 → SfBytesSoundCastB8 nvEmptyLksfBytes ∧
          ∃ mvM, univDecodeModeVBlobPure nvValidLkmvBlob = some mvM))
      (fun _ _ _ _ => False) :=
  let ⟨h1, h2⟩ := nv_modeV_driver_ext_castB_direct_concrete_mem deps api hL2Sub true ro hL1Le hndRt
    hfl hsc hCb hEx
  ⟨h1, wpRoInd_sfCanonΓ_to_withNb deps ro bins h2⟩

end

/-! ## Direct `#assert_std3` Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 sfEnvIsQuotInit0Spec
#assert_std3 sfEnvFindRaw0Spec
#assert_std3 sfEnvContains0Spec
#assert_std3 sfQuotCheckFresh0Spec
#assert_std3 sfEnvInsertCore0Spec
#assert_std3 sfEnvAddConst0Spec
#assert_std3 sfEnvSetConst0Spec
#assert_std3 sfEnvStoreConst0Spec
#assert_std3 sfEnvAddQuot0Spec
#assert_std3 sfEnvAddDecl0Spec
#assert_std3 c0MheapFreeCap64Spec
#assert_std3 SfDeclStepWfAt
#assert_std3 sfCheckDeclHooksInSpec
#assert_std3 sfCheckDeclHooksInSpec_le_realOut
#assert_std3 sfKeepMetaOnFrame_ctxSt
#assert_std3 SfSnapTcIndHyp
#assert_std3 sfLoopStepSoundCastB_of_snap
#assert_std3 SfSnapModeVSafePre
#assert_std3 SfSnapPlainSafePre
#assert_std3 sfUnivModeV_reduced_hbodySpec_withNb
#assert_std3 sfUnivPlain_reduced_hbodySpec
#assert_std3 nv_sfCheckDeclHooksInSpec_modeV_empty_pre
#assert_std3 nv_sfSnap_realC0_and_stRefcount_witness
#assert_std3 nv_sfCanonΓWithNb_modeV_concrete_mem

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpAll
