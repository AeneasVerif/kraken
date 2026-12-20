/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreEntry7Base
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreEntry7Nested
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreEntry7Stages
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreSoundTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndLoop7Top
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalcExt.OomFrame
import LeanQbe.T.Logic.FrameCalcExt.GrindPacks
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Inductive-Core Entry7 Capstone (`SingleFile/UnivAddIndCoreEntry7Top`)

Architecture-free (`0` ISA imports `#eval` guard, `0` `@[extern]`, `0` `unsafe`, `0`
`maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`)
top-level assembly plugging `UnivAddIndCoreEntry7Nested` + `UnivAddIndCoreEntry7Stages` directly
into `#71` (`UnivAddIndCoreSoundTop`) and `#86` (`UnivAddIndLoop7Top`), discharging
`AddIndFaithfulB7`, `SfIndPhase1CompiledBridge7`, `lk_env_add_inductive_core_phase1_sound_castB7`,
and `sfAddIndLoop7_induct_half_of_compiled7` on real compiled `lk_env_add_inductive` from
`SfIndCoreEntry7Bundle` (with zero separate `hWrap`/`hEntry` wrapper assumptions):

1. **`SfIndCoreEntry7Bundle`**:
   - Pairs `SfNestedInner7` (the minimal compiled inner-body obligation of `lkIndNestedPre23`)
     and `SfIndCoreStagesInner7` (minimal compiled inner-stage obligation of `lkIndPreK 41`/`40`).
2. **`addIndFaithfulB7_of_entry7Bundle`**:
   - Plugs `lkIndPhase1NestedWrapFaithful_compiled` + `sfIndCoreEntryFaithful_compiled` directly
     into `#86`'s `addIndFaithfulB7_of_addIndCore`, discharging **`AddIndFaithfulB7`** directly on
     real compiled `lkAddDeclIndFull_addIndSpec Γext Ψ ro` from `hB : SfIndCoreEntry7Bundle`!
3. **`sfIndPhase1CompiledBridge7_of_entry7Bundle`** &
   **`sfIndPhase1CompiledBridge_of_entry7Bundle`**:
   - Discharges **`SfIndPhase1CompiledBridge7`** (headroom-7 `InductWFB InBound7`) and `#63`'s
     `SfIndPhase1CompiledBridge` from `hNpSmall`, `hCbs : SfInd6CbSoundOps`, and
     `hB : SfIndCoreEntry7Bundle`!
4. **`lk_env_add_inductive_core_phase1_sound_castB7_entry7`**:
   - Discharges `#71`'s full compiled `Func.wpRoInd` headroom-7 soundness theorem on
     `lk_env_add_inductive.body` (`WFStd3CastB7`, `AddDeclCastB7`, `DeclAddOutcomeCastB`,
     `RespectsStdHooks`) from `hB : SfIndCoreEntry7Bundle` (plus `hΨm`, `hcs`, `hwf7`, `htr`,
     `hal`, `hNonNest`, `hHook`, `hDen`, `hDecl`, `hPre`)!
5. **`sfAddIndLoop7_induct_half_of_compiled7_entry7`**:
   - Plugs `sfIndPhase1CompiledBridge7_of_entry7Bundle` straight into `#86`'s
     `sfAddIndLoop7_induct_half_of_compiled7` over `sfOpsLkHeapDenFramedH` (from `hNpSmall`,
     `hPsiAddInd`, `hEntry7`, `hOracle7`, and the standard loop-step hypotheses)!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreEntry7Top

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Decl
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
open LeanQbe.T.Examples.LeanKernel.Env.AddDecl
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclFullCert
open LeanQbe.T.Examples.LeanKernel.Env.Inductive
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNested
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp (lkEnvAddInductiveSpec)
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp4 (lkLeanEnvAddInductiveSpec)
open LeanQbe.T.Examples.LeanKernel.Env.InductiveCicBridge
open LeanQbe.T.Examples.LeanKernel.Env.DeclCicBridge
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCast
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open LeanQbe.T.Examples.LeanKernel.SingleFile.Wp
open LeanQbe.T.Examples.LeanKernel.SingleFile.Wp2
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Dec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen hiding LkHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSingleFileDeclLoop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpInit
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpDestBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpDest
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreSoundBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreSoundRun
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreSoundTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndLoop7Base
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndLoop7Top
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreEntry7Base
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreEntry7Nested
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreEntry7Stages
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivAddIndCoreEntry7Top leaked arch imports: {arch.toList}"

private theorem sfIndDeclAt_hdr_npp_top {rt declPtr : BitVec 64} {lps : List LkName} {np : Nat}
    {tys : List LkInductiveType} {m : Mem 64}
    (hNpSmall : np ≤ lkMaxSmallNat)
    (hDeclAt : SfIndDeclAt rt lps np tys m declPtr) :
    ∃ (hdr : LeanObjHdr) (Rh : Mem 64 → Prop) (npp : BitVec 64) (Rnp : Mem 64 → Prop),
      hdr.tag = 6#8 ∧
      (LeanObjHdr.bytesRep.atPtr declPtr hdr ⋆ Rh) m ∧
      (cell64 (declPtr + BitVec.ofNat 64 (8 + 8 * 1)) npp ⋆ Rnp) m ∧
      isTaggedScalar npp = true := by
  rcases hDeclAt with ⟨H, hinv, hLiveD⟩
  obtain ⟨_, _, _, ⟨_, npp, _, _, ⟨Rnp, hNpAt⟩, _, _, hLiveNp, _⟩, _⟩ :=
    liveDeclIn_induct_layout hinv hLiveD
  have hNpSc : isTaggedScalar npp = true := by
    rcases hLiveNp with (⟨_, hEq⟩ | ⟨hgt, _⟩) | ⟨hgt, _⟩
    · subst hEq
      unfold isTaggedScalar lkBox
      apply bne_iff_ne.mpr; intro h
      have h0 := congrArg (fun x : BitVec 64 => x.getLsbD 0) h
      have h1 : (1#64 : BitVec 64).getLsbD 0 = true := by decide
      have hz : (0#64 : BitVec 64).getLsbD 0 = false := by decide
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, h1, hz, Bool.or_true, Bool.and_true] at h0
      exact Bool.noConfusion h0
    · omega
    · omega
  rcases hLiveD with ⟨_, _, _, ⟨_, _, hzone⟩, _, _, _⟩
  rcases hzone with ⟨o, ho, htag, _, hpay⟩ | ⟨_, hpers, _⟩
  · obtain ⟨_, hobj⟩ := lkLiveHeapInv_obj_sep hinv ho
    dsimp only [LkHeapObj.atPtr] at hobj
    rw [hpay] at hobj
    dsimp only [LkObjPayload.atPtr] at hobj
    have hTagEq : o.hdr.tag = 6#8 := BitVec.eq_of_toNat_eq (by simpa using htag)
    rw [sep_assoc] at hobj
    exact ⟨o.hdr, _, npp, Rnp, hTagEq, hobj, hNpAt, hNpSc⟩
  · cases hpers

private theorem lkAddDeclIndFullEnv_enter_from_postGuards_top {Γext : Env}
    {Ψ : RoState → CodeSpecEnv} {ro : RoState} {rt pool envPtr declPtr opsPtr : BitVec 64}
    {lps : List LkName} {np : Nat} {tys : List LkInductiveType}
    {m : Mem 64} {Q2 : Post Env.InductiveNestedWp2.tExpV}
    (hNpSmall : np ≤ lkMaxSmallNat)
    (hrt : rt ≠ 0#64) (henv : envPtr ≠ 0#64) (hops : opsPtr ≠ 0#64) (hdecl : declPtr ≠ 0#64)
    (hns : isTaggedScalar declPtr = false)
    (hDeclAt : SfIndDeclAt rt lps np tys m declPtr)
    (hPost : UnivAddIndSnapWpTop.lkPhase1PostGuardsSpec (lkIndNestedPre23 Γext Ψ ro)
      rt pool envPtr declPtr opsPtr m Q2) :
    lkAddDeclIndFullEnv Γext Ψ ro "lk_env_add_inductive" [i64, i64, i64, i64, i64] [i32]
      (rt, pool, envPtr, declPtr, opsPtr, ()) m
      (fun (rc, ()) m' => ∃ ok err, rc = (if ok then 0#32 else err) ∧ Q2 (ok, err, ()) m')
      (fun _ _ _ _ => False) := by
  obtain ⟨hdr, Rh, npp, Rnp, hTag6, hmHdr, hmNp, hNpSc⟩ := sfIndDeclAt_hdr_npp_top hNpSmall hDeclAt
  refine lkAddDeclIndFullEnv_enter_env_add_inductive ?_
  dsimp only [lkEnvAddInductiveSpec, Env.QuotProofs.lkCps]
  rw [ite_eq_right hrt]
  refine ⟨Q2, lkIndNestedPre24_enter_lean_env_add_inductive ?_,
    fun ⟨ok, err, ⟨⟩⟩ m' hq2 => ⟨ok, err, rfl, hq2⟩⟩
  dsimp only [lkLeanEnvAddInductiveSpec]
  rw [ite_eq_right (fun h => by rcases h with rfl | rfl | rfl <;> contradiction)]
  refine ⟨fun (r, ()) m1 => r = 0#32 ∧ m1 = m,
    lkIndNestedPre23_enter_isScalar (by simp [hns]),
    fun ⟨r, ⟨⟩⟩ m1 ⟨hr, hm1⟩ => by
      subst r; subst m1; simp only [ne_eq, not_true_eq_false, ↓reduceIte]
      refine ⟨fun (dk, ()) m2 => dk = 6#32 ∧ m2 = m,
        lkIndNestedPre23_enter_declKind (by
          dsimp only [lkObjTagSpec]; rw [hns]; simp only [Bool.false_eq_true, ↓reduceIte]
          exact ⟨hdr, Rh, hmHdr, by simp [hTag6]⟩),
        fun ⟨dk, ⟨⟩⟩ m2 ⟨hdk, hm2⟩ => by
          subst dk; subst m2; simp only [not_true_eq_false, ↓reduceIte]
          refine ⟨fun (n0, ()) m3 => n0 = npp ∧ m3 = m,
            lkIndNestedPre23_enter_nparams ⟨npp, Rnp, hmNp, rfl, rfl⟩,
            fun ⟨n0, ⟨⟩⟩ m3 ⟨hn0, hm3⟩ => by
              subst n0; subst m3
              refine ⟨fun (sc, ()) m4 => sc = 1#32 ∧ m4 = m,
                lkIndNestedPre23_enter_isScalar (by simp [hNpSc]),
                fun ⟨sc, ⟨⟩⟩ m4 ⟨hsc, hm4⟩ => by
                  subst sc; subst m4
                  rw [ite_eq_right (by decide)]; exact hPost⟩⟩⟩⟩

public section

/-! ## 1. Unified Compiled Inner-Body Bundle (`SfIndCoreEntry7Bundle`) -/

/-- Minimal non-vacuous compiled inner-body bundle pairing `SfNestedInner7` (on `lkIndNestedPre23`)
and `SfIndCoreStagesInner7` (on `lkIndPreK 41`/`40`) over `SfOwnedIndDecl` — ZERO `hWrap` or
`hEntry` assumptions! -/
structure SfIndCoreEntry7Bundle (budSub : VBudget)
    (Γext : Env) (Ψ : RoState → CodeSpecEnv) (ro : RoState)
    (den : Env.InductiveCicBridge.LkHeapDen) (DenIndDecl : Mem 64 → BitVec 64 → Prop)
    (env : Spec.VEnv) (lkenv : LkEnv) (rt pool envPtr declPtr opsPtr : BitVec 64)
    (lps : List LkName) (np : Nat) (tys : List LkInductiveType) : Prop where
  nested : SfNestedInner7 Γext Ψ ro den DenIndDecl rt pool envPtr declPtr opsPtr lkenv tys
  stages : SfIndCoreStagesInner7 budSub Γext Ψ ro den DenIndDecl
    (SfOwnedIndDecl den rt envPtr) env lkenv rt pool envPtr opsPtr lps np tys

/-! ## 2. Headline Entry7 Bundle Capstones (Zero Separate `hWrap` / `hEntry`!) -/

/-- **Headline Capstone 1 (`addIndFaithfulB7_of_entry7Bundle`)**:
given `hB : SfIndCoreEntry7Bundle`, plugs `lkIndPhase1NestedWrapFaithful_compiled`
(`UnivAddIndCoreEntry7Nested`) + `sfIndCoreEntryFaithful_compiled` (`UnivAddIndCoreEntry7Stages`)
directly into `#86`'s `addIndFaithfulB7_of_addIndCore`, discharging **`AddIndFaithfulB7`** directly
on real compiled `lkAddDeclIndFull_addIndSpec Γext Ψ ro` (`lk_env_add_inductive`)! -/
theorem addIndFaithfulB7_of_entry7Bundle {budSub : VBudget} {Γext : Env}
    {Ψ : RoState → CodeSpecEnv} {ro : RoState} {den : Env.InductiveCicBridge.LkHeapDen}
    {DenIndDecl : Mem 64 → BitVec 64 → Prop} {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool envPtr declPtr opsPtr : BitVec 64}
    {lps : List LkName} {np : Nat} {tys : List LkInductiveType}
    (hB : SfIndCoreEntry7Bundle budSub Γext Ψ ro den DenIndDecl env lkenv
      rt pool envPtr declPtr opsPtr lps np tys) :
    AddIndFaithfulB7 budSub (lkAddDeclIndFull_addIndSpec Γext Ψ ro) den DenIndDecl
      env lkenv rt pool envPtr declPtr opsPtr lps np tys :=
  addIndFaithfulB7_of_addIndCore
    (lkIndPhase1NestedWrapFaithful_compiled hB.nested)
    (sfIndCoreEntryFaithful_compiled hB.stages)

/-- **Headline Capstone 2 (`sfIndPhase1CompiledBridge7_of_entry7Bundle`)**:
given `hNpSmall : np ≤ lkMaxSmallNat`, `hCbs : SfInd6CbSoundOps`, and
`hB : SfIndCoreEntry7Bundle`, discharges `#86`'s direct headroom-7 **`SfIndPhase1CompiledBridge7`**
(`InductWFB InBound7`) directly on real compiled
`lkAddDeclIndFullEnv Γext Ψ ro "lk_env_add_inductive"`! -/
theorem sfIndPhase1CompiledBridge7_of_entry7Bundle {budSub : VBudget} {Γext Γalg : Env}
    {Ψ : RoState → CodeSpecEnv} {ro : RoState} {den : Env.InductiveCicBridge.LkHeapDen}
    {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool envPtr declPtr opsPtr pW pI pC pS pT pD : BitVec 64}
    {lps : List LkName} {np : Nat} {tys : List LkInductiveType}
    (hNpSmall : np ≤ lkMaxSmallNat)
    (hCbs : SfInd6CbSoundOps Ψ ro Γalg pW pI pC pS pT pD)
    (hB : SfIndCoreEntry7Bundle budSub Γext Ψ ro den (SfIndDeclAt rt lps np tys) env lkenv
      rt pool envPtr declPtr opsPtr lps np tys) :
    SfIndPhase1CompiledBridge7 budSub Γext Ψ ro Γalg den env lkenv
      rt pool envPtr declPtr opsPtr pW pI pC pS pT pD lps np tys where
  cbs := hCbs
  core_phase1_sound7 := fun _ {_ _} hrt henv hops hdecl hns hDen hDeclAt hNonNest hHook hPost =>
    lkAddDeclIndFullEnv_env_add_inductive_phase1_sound_gen
      (lkIndPhase1NestedWrapFaithful_compiled hB.nested)
      (sfIndCoreEntryFaithful_compiled hB.stages)
      hDen hDeclAt hNonNest hHook
      (lkAddDeclIndFullEnv_enter_from_postGuards_top hNpSmall hrt henv hops hdecl hns hDeclAt hPost)

/-- Direct `InBound8` projection discharging `#63`'s `SfIndPhase1CompiledBridge` from
`hNpSmall : np ≤ lkMaxSmallNat`, `hCbs : SfInd6CbSoundOps`, and `hB : SfIndCoreEntry7Bundle`! -/
theorem sfIndPhase1CompiledBridge_of_entry7Bundle {budSub : VBudget} {Γext Γalg : Env}
    {Ψ : RoState → CodeSpecEnv} {ro : RoState} {den : Env.InductiveCicBridge.LkHeapDen}
    {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool envPtr declPtr opsPtr pW pI pC pS pT pD : BitVec 64}
    {lps : List LkName} {np : Nat} {tys : List LkInductiveType}
    (hNpSmall : np ≤ lkMaxSmallNat)
    (hCbs : SfInd6CbSoundOps Ψ ro Γalg pW pI pC pS pT pD)
    (hB : SfIndCoreEntry7Bundle budSub Γext Ψ ro den (SfIndDeclAt rt lps np tys) env lkenv
      rt pool envPtr declPtr opsPtr lps np tys) :
    SfIndPhase1CompiledBridge budSub Γext Ψ ro Γalg den env lkenv
      rt pool envPtr declPtr opsPtr pW pI pC pS pT pD lps np tys :=
  sfIndPhase1CompiledBridge7_to_bridge
    (sfIndPhase1CompiledBridge7_of_entry7Bundle hNpSmall hCbs hB)

/-- **Headline Capstone 3 (`lk_env_add_inductive_core_phase1_sound_castB7_entry7`)**:
given `hB : SfIndCoreEntry7Bundle` (plus `hΨm`, `hcs`, `hwf7`, `htr`, `hal`, `hNonNest`, `hHook`,
`hDen`, `hDecl`, `hPre`), discharges `#71`'s full compiled `Func.wpRoInd` headroom-7 soundness
theorem on `lk_env_add_inductive.body` (`WFStd3CastB7`, `AddDeclCastB7`, `DeclAddOutcomeCastB`,
`RespectsStdHooks`)! -/
theorem lk_env_add_inductive_core_phase1_sound_castB7_entry7
    {budSub bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} (hΨm : ∀ ro, CodeSpecMono (Ψ ro))
    {ro : RoState} (hcs : CodeSpec.Conforms ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro))
    {den : Env.InductiveCicBridge.LkHeapDen} {DenIndDecl : Mem 64 → BitVec 64 → Prop}
    {env : Spec.VEnv} {lkenv : LkEnv} {rt pool envPtr declPtr opsPtr : BitVec 64}
    {lps : List LkName} {np : Nat} {tys : List LkInductiveType}
    (hwf7 : WFStd3CastB7 budSub bud env oc)
    (htr : TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenv)
    (hal : EnvFreshAligned lkenv env)
    (hNonNest : lkInductPhase1NonNested tys = true)
    (hHook : LkInductHookSafe lkenv env lps np tys)
    (hB : SfIndCoreEntry7Bundle budSub Γext Ψ ro den DenIndDecl env lkenv
      rt pool envPtr declPtr opsPtr lps np tys)
    {m : Mem 64} {Q : Post [i32]}
    (hDen : den.denEnv m envPtr lkenv) (hDecl : DenIndDecl m declPtr)
    (hPre : lkAddDeclIndFullEnv Γext Ψ ro "lk_env_add_inductive"
      [i64, i64, i64, i64, i64] [i32]
      (rt, pool, envPtr, declPtr, opsPtr, ()) m Q (fun _ _ _ _ => False)) :
    Func.wpRoInd ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro) lk_env_add_inductive.body
      (rt, pool, envPtr, declPtr, opsPtr, ()) m
      (fun (rc, ()) m' =>
        Q (rc, ()) m' ∧
        (rc = 0#32 →
          ∃ (lkenv' : LkEnv) (vd : VInductDecl) (okInd : List Nat → Prop),
            let budSub7' := addInductBudget (InBound := InBound7) budSub vd okInd
            let bud7' := addInductBudget (InBound := InBound7) bud vd okInd
            let budSub8' := addInductBudget (InBound := fun k => k ≤ 8) budSub vd okInd
            let bud8' := addInductBudget (InBound := fun k => k ≤ 8) bud vd okInd
            let oc' := fun I np0 ni nf nrecs curIdx =>
              oc I np0 ni nf nrecs curIdx ∨ DeclOneCtorField (.induct vd) I np0 ni nf nrecs curIdx
            den.denEnv m' envPtr lkenv' ∧
            AddInduct lkenv env lps np tys false lkenv' (vd.addInduct env) ∧
            AddInductDomainClosed lkenv lkenv' tys ∧
            InductWFB InBound7 budSub env vd okInd ∧
            RespectsStdHooks (.induct vd) ∧
            AddDeclCastB7 budSub bud env oc (.induct vd) budSub7' bud7' (vd.addInduct env) ∧
            WFStd3CastB7 budSub7' bud7' (vd.addInduct env) oc' ∧
            DeclAddOutcomeCastB budSub bud lkenv env oc (.inductDecl lps np tys false)
              budSub8' bud8' lkenv' (vd.addInduct env) oc'))
      (fun _ _ _ _ => False) :=
  lk_env_add_inductive_core_phase1_sound_castB7 hΨm hcs hwf7 htr hal hNonNest hHook
    (lkIndPhase1NestedWrapFaithful_compiled hB.nested)
    (sfIndCoreEntryFaithful_compiled hB.stages)
    hDen hDecl hPre

/-- **Headline Capstone 4 (`sfAddIndLoop7_induct_half_of_compiled7_entry7`)**:
given `hNpSmall`, `hPsiAddInd`, `hEntry7` (supplying `SfInd6CbSoundOps` +
`SfIndCoreEntry7Bundle`), `hOracle7`, and the standard loop-step hypotheses (`hΨm`, `hcs`,
`hKeptIn`, `hState`, `hpol`, `hinv`, `hEnv`, `hdecl`, `hdecl0`, `hRootDecl`, `hNonNest`, `hHook`,
`hPre`), snaps `sfIndPhase1CompiledBridge7_of_entry7Bundle` directly into `#86`'s
`sfAddIndLoop7_induct_half_of_compiled7` over `sfOpsLkHeapDenFramedH (lkConcreteHeapDenExt rt)`! -/
theorem sfAddIndLoop7_induct_half_of_compiled7_entry7
    {GEnvInv : VBudget → VBudget → Spec.VEnv →
      (VName → Nat → Nat → Nat → Nat → Nat → Prop) → LkEnv → Prop}
    {rt : BitVec 64} {budSub bud : VBudget}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {Γext Γalg : Env} {Ψ : RoState → CodeSpecEnv} (hΨm : ∀ ro, CodeSpecMono (Ψ ro)) {ro : RoState}
    (hcs : CodeSpec.Conforms ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro))
    {addrs : LkTcCallbackAddrs}
    {env : Spec.VEnv} {lkenv : LkEnv} {Msem : VName → List Nat → boundedHierarchy8.Val}
    {H H0 : LkHeapMap} {Roots : BitVec 64 → Prop} {ExtFrame : Mem 64 → Prop}
    {kept : List (BitVec 64 × BitVec 64)}
    {pool envPtr declPtr opsPtr : BitVec 64}
    {lps : List LkName} {np : Nat} {tys : List LkInductiveType} {isU : Bool}
    {m : Mem 64} {Q : Post [i32]}
    (hNpSmall : np ≤ lkMaxSmallNat)
    (hKeptIn : ∀ bp ∈ kept, bp.2 = opsPtr ∨ ∀ mE, ExtFrame mE → bp.2 ∈ mE)
    (hState : SfLoop7State GEnvInv budSub bud oc lkenv env Msem)
    (hpol : Std3DeclPolicy env lkenv (.inductDecl lps np tys isU))
    (hinv : LkLiveHeapInv rt H m)
    (hEnv : sfOpsDenEnvFramed (lkConcreteHeapDenExt rt) addrs opsPtr H0 Roots ExtFrame
      (SfScratchOwned (sfScratchOwn rt) kept) m envPtr lkenv)
    (hdecl : LiveDeclIn H declPtr (.inductDecl lps np tys isU))
    (hdecl0 : isU = false → LiveDeclIn H0 declPtr (.inductDecl lps np tys false))
    (hRootDecl : Roots declPtr)
    (hNonNest : lkInductPhase1NonNested tys = true)
    (hHook : LkInductHookSafe lkenv env lps np tys)
    (hPsiAddInd : ∀ {m0 : Mem 64} {Q0 : Post [i32]},
      Ψ ro addrs.addIndFn [i64, i64, i64, i64, i64, i64] [i32]
        (addrs.tcCtx, rt, pool, envPtr, declPtr, opsPtr + 48#64, ()) m0 Q0 (fun _ _ _ _ => False) ↔
      lkSfAdAddInductiveSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec
        (lkSfAdAddInductiveRunSpec ro sfTcStateDestroyGenSpec c0MheapFreeSpec
          (lkAddDeclIndFull_addIndSpec Γext Ψ ro))
        (addrs.tcCtx, rt, pool, envPtr, declPtr, opsPtr + 48#64, ()) m0 Q0 (fun _ _ _ _ => False))
    (hEntry7 : ∀ (stRaw ctxRaw opsRaw pW pI pC pS pT pD : BitVec 64),
      SfIndOpsRoMatch ro pW pI pC pS pT pD →
      let denIndH := sfOpsLkHeapDenFramedH (lkConcreteHeapDenExt rt) addrs opsPtr H0 Roots
        (fun H => SfIndScratchFrameH sfTcStateLiveMemH sfScratchPad rt pool envPtr stRaw ctxRaw
          opsRaw pW pI pC pS pT pD H ⋆ ExtFrame)
        (fun H mx => sfTcStateLivePrivOwn rt H stRaw mx ∧
          SfScratchOwned (sfScratchOwn rt)
            ((56#64, opsRaw) :: (40#64, ctxRaw) :: (216#64, stRaw) :: kept) mx)
        env lkenv lps
      SfInd6CbSoundOps Ψ ro Γalg pW pI pC pS pT pD ∧
      SfIndCoreEntry7Bundle budSub Γext Ψ ro denIndH (SfIndDeclAt rt lps np tys) env lkenv
        rt pool envPtr declPtr opsRaw lps np tys)
    (hOracle7 : SfIndLoop7StepOracle7 GEnvInv budSub bud env oc lkenv lps np tys)
    (hPre : lkAddDeclIndFullEnv Γext Ψ ro "lk_env_add_decl"
      [i64, i64, i64, i64, i32, i64] [i32]
      (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m Q (fun _ _ _ _ => False)) :
    LkIndHeapExtFaithful rt Ψ ro addrs
      c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec sfTcStateDestroyGenSpec
      (lkAddDeclIndFull_addIndSpec Γext Ψ ro)
      sfScratchPad (sfScratchOwn rt) sfTcStateLiveMemH (sfTcStateLivePrivOwn rt)
      pool envPtr declPtr opsPtr ∧
    (∀ (stRaw ctxRaw opsRaw pW pI pC pS pT pD : BitVec 64),
      SfIndOpsRoMatch ro pW pI pC pS pT pD →
      AddIndFaithfulB7 budSub (lkAddDeclIndFull_addIndSpec Γext Ψ ro)
        (sfOpsLkHeapDenFramedH (lkConcreteHeapDenExt rt) addrs opsPtr H0 Roots
          (fun H => SfIndScratchFrameH sfTcStateLiveMemH sfScratchPad rt pool envPtr stRaw ctxRaw
            opsRaw pW pI pC pS pT pD H ⋆ ExtFrame)
          (fun H mx => sfTcStateLivePrivOwn rt H stRaw mx ∧
            SfScratchOwned (sfScratchOwn rt)
              ((56#64, opsRaw) :: (40#64, ctxRaw) :: (216#64, stRaw) :: kept) mx)
          env lkenv lps)
        (SfIndDeclAt rt lps np tys)
        env lkenv rt pool envPtr declPtr opsRaw lps np tys) ∧
    Func.wpRoInd ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro) lk_env_add_decl.body
      (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m
      (fun (rc, ()) m' =>
        Q (rc, ()) m' ∧
        (rc = 0#32 →
          ∃ (budSub' bud' : VBudget) (lkenv' : LkEnv) (env' : Spec.VEnv)
            (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop),
            sfOpsDenEnvFramed (lkConcreteHeapDenExt rt) addrs opsPtr H0 Roots ExtFrame
              (SfScratchOwned (sfScratchOwn rt) kept) m' envPtr lkenv' ∧
            DeclAddOutcomeCastB7 GEnvInv budSub bud lkenv env oc (.inductDecl lps np tys isU)
              budSub' bud' lkenv' env' oc'))
      (fun _ _ _ _ => False) :=
  sfAddIndLoop7_induct_half_of_compiled7 hΨm hcs hKeptIn hState hpol hinv hEnv hdecl hdecl0
    hRootDecl hNonNest hHook hPsiAddInd
    (fun stRaw ctxRaw opsRaw pW pI pC pS pT pD hRo =>
      let ⟨hCbs, hB⟩ := hEntry7 stRaw ctxRaw opsRaw pW pI pC pS pT pD hRo
      sfIndPhase1CompiledBridge7_of_entry7Bundle hNpSmall hCbs hB)
    hOracle7 hPre

end

/-! ## 3. Direct `#assert_std3` on 100% of Public Declarations -/

#assert_std3 SfIndCoreEntry7Bundle
#assert_std3 addIndFaithfulB7_of_entry7Bundle
#assert_std3 sfIndPhase1CompiledBridge7_of_entry7Bundle
#assert_std3 sfIndPhase1CompiledBridge_of_entry7Bundle
#assert_std3 lk_env_add_inductive_core_phase1_sound_castB7_entry7
#assert_std3 sfAddIndLoop7_induct_half_of_compiled7_entry7
