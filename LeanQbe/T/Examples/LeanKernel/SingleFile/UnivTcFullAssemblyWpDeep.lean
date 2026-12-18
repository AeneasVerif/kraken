/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpDeepWhnf
import LeanQbe.T.Examples.LeanKernel.Core.ProofsData
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E Unified `21/21` `TcLowerDeepInvH` Assembly (`SF-D4a` + `SF-D4b` → `SF-C2`)
(`SingleFile/UnivTcFullAssemblyWpDeep`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) Wave-E assembly snapping BOTH:
- **`SF-D4a`** (`8/8` `Infer` + `instantiate1` directly on 19-rule `IsDefEqCastB` via
  `tcLowerDeepInferCastB_of_lower` on `SfFrame4a := TcFrame × BitVec 64` embedded into
  `SfAssemblyFrame` via `sfEmbed4a`, with `invH_frUpd_sep` discharged literally by
  `sfAssemblyInvH_sep_P`!), AND
- **`SF-D4b`** (`13/13` Whnf/Nat/Proj/Recursor/Quot from `UnivTcFullAssemblyWpDeepWhnf`)

directly into `SF-C2`'s `21/21` `UnivTcFullCicCic2.TcLowerDeepInvH` on ONE common `SfAssemblyInvH`
+ `sfAssemblyExtEnv Ψ Γalg` — eliminating `SfCastB13Bridge`, `Sf2b1ToSfC2Bridge`,
`Sf2b2ToSfC2Bridge`, `SfDeepWaveBEdgeGaps`, `toLevelEquivHeapDen`, `hSortBound`, and `hRet012`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpDeep

open Std.ExtHashMap LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T hiding VEnv
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt (LkTwoZoneExtInv)
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgReplace
  (lkExprAppNumArgs lkAppSpineMem lkExprGetAppNumArgsSpec)
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgInstantiate3
  (lkExprLevelsReduced lkExprLevelsDepthLt)
open LeanQbe.T.Examples.LeanKernel.Core.ProofsData (lkExpr_data_invariant)
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Cert
open LeanQbe.T.Examples.LeanKernel.Env.CertSegs
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDeclExtra
open LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstreamBase
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaSound
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs (lkLocalCtxMem lkNameGenMem)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpInfer
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructWpBase (TcFrame)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCic
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCic2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpBase2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpDefs
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpMeta
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpDefs
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
  (allocMapUnion lkLiveHeapInv_ctor_hdr_field LkHeapMpzBoundWf nodup_bv64_nonzero_len_lt)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInst (tcConcreteInvH_box)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfCastBWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfCastBWpAll
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpCic
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpDeepWhnf
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcFullAssemblyWpDeep leaked arch imports: {arch.toList}"

local notation "t1" => ([i64] : List Ty)
local notation "t2" => ([i64, i64] : List Ty)
local notation "t3" => ([i64, i64, i64] : List Ty)
local notation "t4" => ([i64, i64, i64, i64] : List Ty)
local notation "t5" => ([i64, i64, i64, i64, i64] : List Ty)

local macro "mem_spec_i" tbl:ident : tactic =>
  `(tactic| (dsimp only [$tbl:ident]
             repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))

private theorem i_mem_l {e : SpecEntry} {s1 s2 : List SpecEntry} (h : e ∈ s1) : e ∈ s1 ++ s2 :=
  List.mem_append_left s2 h

private theorem i_mem_r {e : SpecEntry} {s1 s2 : List SpecEntry} (h : e ∈ s2) : e ∈ s1 ++ s2 :=
  List.mem_append_right s1 h

private theorem has_st_i {Ψ : CodeSpecEnv} {Γalg : Env} {nm : Sym} {as bs : List Ty}
    {S : Spec as bs} (h : ⟨nm, as, bs, S, false⟩ ∈ lkTcStateClosedSpecs) :
    (sfAssemblyExtEnv Ψ Γalg).Has nm S :=
  lkTcStateFullCert_lift_ext (i_mem_r h)

private theorem has_coreBr_i {Ψ : CodeSpecEnv} {Γalg : Env} {nm : Sym} {as bs : List Ty}
    {S : Spec as bs} (h : ⟨nm, as, bs, S, false⟩ ∈ lkTcCoreBridgeSpecs) :
    (sfAssemblyExtEnv Ψ Γalg).Has nm S :=
  lkTcStateFullCert_lift_ext (i_mem_l (i_mem_l (i_mem_l (i_mem_r h))))

private theorem has_envRt_i {Ψ : CodeSpecEnv} {Γalg : Env} {nm : Sym} {as bs : List Ty}
    {S : Spec as bs} (h : ⟨nm, as, bs, S, false⟩ ∈ lkEnvRuntimeSpecs) :
    (sfAssemblyExtEnv Ψ Γalg).Has nm S :=
  lkTcStateFullCert_lift_ext
    (i_mem_l (i_mem_l (i_mem_l (i_mem_l (i_mem_l (i_mem_l (i_mem_l (i_mem_l (i_mem_r h)))))))))

private theorem has_decl_i {Ψ : CodeSpecEnv} {Γalg : Env} {nm : Sym} {as bs : List Ty}
    {S : Spec as bs} (h : ⟨nm, as, bs, S, false⟩ ∈ lkEnvDeclFullSpecs) :
    (sfAssemblyExtEnv Ψ Γalg).Has nm S :=
  lkTcStateFullCert_lift_ext
    (i_mem_l (i_mem_l (i_mem_l (i_mem_l (i_mem_l (i_mem_l (i_mem_l (i_mem_r h))))))))

private theorem lkTcVecNextCap_bounds (cap want : BitVec 64)
    (hne : lkTcVecNextCap cap want ≠ 0#64) :
    want.toNat ≤ (lkTcVecNextCap cap want).toNat ∧
    (lkTcVecNextCap cap want).toNat * 8 < 2 ^ 64 := by
  unfold lkTcVecNextCap at hne ⊢
  by_cases hgt : (0x01000000#64 : BitVec 64).ult want = true
  · rw [ite_eq_left hgt] at hne; exact absurd rfl hne
  · rw [ite_eq_right hgt]; dsimp only
    have hwle : want.toNat ≤ 0x01000000 := by
      simp only [BitVec.ult, decide_eq_true_eq] at hgt
      have h1 : (0x01000000#64 : BitVec 64).toNat = 0x01000000 := by decide
      omega
    have h8 : 0x01000000 * 8 < 2 ^ 64 := by decide
    let ncap0 := if cap = 0#64 then 8#64 else cap <<< (1 : Nat)
    let ncap1 := if ncap0.ult want then want else ncap0
    change want.toNat ≤ (if (0x01000000#64 : BitVec 64).ult ncap1 then want else ncap1).toNat ∧
      (if (0x01000000#64 : BitVec 64).ult ncap1 then want else ncap1).toNat * 8 < 2 ^ 64
    by_cases hbig : (0x01000000#64 : BitVec 64).ult ncap1 = true
    · rw [ite_eq_left hbig]; exact ⟨Nat.le_refl _, by omega⟩
    · rw [ite_eq_right hbig]
      have hnle : ncap1.toNat ≤ 0x01000000 := by
        simp only [BitVec.ult, decide_eq_true_eq] at hbig
        have h1 : (0x01000000#64 : BitVec 64).toNat = 0x01000000 := by decide
        omega
      refine ⟨?_, by omega⟩
      dsimp only [ncap1]
      by_cases hlt : ncap0.ult want = true
      · rw [ite_eq_left hlt]; exact Nat.le_refl _
      · rw [ite_eq_right hlt]; simp only [BitVec.ult, decide_eq_true_eq] at hlt; omega

private theorem u64VecMem_to_region_i {data sz cap : BitVec 64} {capB : Nat}
    {ptrs : List (BitVec 64)} {m : Mem 64} (hc : cap ≠ 0#64)
    (hv : u64VecMem data sz cap capB ptrs m) : region data capB m := by
  simp only [u64VecMem, hc, ↓reduceIte] at hv
  rcases hv with ⟨_, _, hlen, hszLe, _, _, _, _, hfit, hsep⟩
  have hmul : data + sz * 8#64 = data + BitVec.ofNat 64 (8 * ptrs.length) := by
    rw [hlen]; congr 1; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
  rw [hmul] at hsep
  have hreg : (region data (8 * ptrs.length) ⋆
      region (data + BitVec.ofNat 64 (8 * ptrs.length)) (capB - 8 * ptrs.length)) m := by
    have hsep' : (array64 data ptrs ⋆
        region (data + BitVec.ofNat 64 (8 * ptrs.length)) (capB - 8 * ptrs.length)) m := by
      rwa [show sz.toNat * 8 = 8 * ptrs.length by omega] at hsep
    obtain ⟨m1, m2, hu, hd, hA, hB⟩ := sep_iff.mp hsep'
    exact sep_iff.mpr ⟨m1, m2, hu, hd, array64_to_region (by omega) hA, hB⟩
  have hsp := region_split (a := data) (n1 := 8 * ptrs.length) (n2 := capB - 8 * ptrs.length)
    (by omega)
  rw [show 8 * ptrs.length + (capB - 8 * ptrs.length) = capB by omega] at hsp
  rwa [hsp]

public section

/-! ## 1. Direct `SF-D4a` (`8/8` Infer + `instantiate1`) on `SfAssemblyInvH` -/

/-- Embedded `SF-D4a` frame (`TcFrame × BitVec 64`) realizing `SfAssemblyInvH` via `sfEmbed4a`. -/
abbrev SfFrame4a : Type := TcFrame × BitVec 64

/-- Embedded `SF-D4a` invariant on `SfAssemblyInvH`: satisfies `invH_frUpd_sep` literally via
`sfAssemblyInvH_sep_P` AND lifts `SF-C2` `TcCallee*` directly to `SF-D4a` `TcCallee*19`! -/
@[expose] def SfAssemblyInvH4a {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv)
    (H : LkHeapMap) (Fr : SfFrame4a) (Δ : VLCtx) (lps : List LkName)
    (k : Nat) (m : Mem 64) : Prop :=
  SfAssemblyInvH cfg Ψ H (sfEmbed4a Fr) Δ lps k m

/-- Frame updater for `SfFrame4a` (`frUpd (tcFr, _) ext head P := (⟨ext, P ⋆ tcFr.mem⟩, head)`). -/
@[expose] def sfFrUpd4a (Fr : SfFrame4a) (ext : AllocMap) (head : BitVec 64)
    (P : Mem 64 → Prop) : SfFrame4a :=
  (⟨ext, P ⋆ Fr.1.mem⟩, head)

/-- Minimal residual algebraic / `LctxPushOwnedC` / `u64VecGrow` externs for `SF-D4a` (`14` fields;
ALL **`30/44`** read-only, `inv_lctx_save4a`, `envFind_ok`, `CInfo`, `InductVal`,
`u64VecAlloc_fresh`, `u64VecFree`, `fillFwd`, `vecNextCap`, `getAppNumArgs`, `setErr`, `inc`,
`dec` fields are discharged directly from compiled C0 + `SfUnifiedTcBodyAt` + `TcLowerCicInvH`!). -/
structure SfAssemblyInferAlgExt {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv) (Γalg : Env) : Prop
    where
  checkLevel_ext_ok : ∀ H Fr Δ lps k u uE m (Q : Post [i32]),
    SfAssemblyInvH4a cfg Ψ H Fr Δ lps k m → LiveLevelIn H u uE →
    (∀ r H' m', LkHeapExt H H' → SfAssemblyInvH4a cfg Ψ H' Fr Δ lps k m' →
      (r ≠ 0#32 → ∃ u', lkLevelToVLevel lps uE = some u') → Q (r, ()) m') →
    sfAssemblyExtEnv Ψ Γalg "lk_tc_check_level" t2 [i32] (cfg.base.tc, u, ()) m Q
      (fun _ _ _ _ => False)
  mkProj_ok : ∀ H S Fr Δ lps k snP bi peP sn idx peE m (Q : Post t1),
    SfAssemblyInvH4a cfg Ψ H Fr Δ lps k m → LiveNameIn H snP sn → LiveNatIn H bi idx →
    LiveExprIn H peP peE → LkHandlesSafe H S [snP, bi, peP] →
    (∀ r H' m', SfAssemblyInvH4a cfg Ψ H' Fr Δ lps k m' →
      (r = 0#64 → LkHandlesStepC S [snP, bi, peP] H H') →
      (r ≠ 0#64 → ConsumeToOwnedC H H' (HeapReach H S) [snP, bi, peP] r ∧
        LiveExprIn H' r (.proj sn idx peE)) → Q (r, ()) m') →
    sfAssemblyExtEnv Ψ Γalg "lk_expr_mk_proj" t4 t1 (cfg.base.rt, snP, bi, peP, ()) m Q
      (fun _ _ _ _ => False)
  mkSort_ok : ∀ H S Fr Δ lps k u uE m (Q : Post t1),
    SfAssemblyInvH4a cfg Ψ H Fr Δ lps k m → LiveLevelIn H u uE → uE.DepthBounded →
    LkDecDropSafe H S u →
    (∀ r H' m', SfAssemblyInvH4a cfg Ψ H' Fr Δ lps k m' →
      (r = 0#64 → LkDecStep S u H H') →
      (r ≠ 0#64 → ConsumeToOwnedC H H' S [u] r ∧ LiveExprIn H' r (.sort uE)) → Q (r, ()) m') →
    sfAssemblyExtEnv Ψ Γalg "lk_expr_mk_sort" t2 t1 (cfg.base.rt, u, ()) m Q (fun _ _ _ _ => False)
  levelMkIMax_ok : ∀ H S Fr Δ lps k uP vP uE vE u' v' m (Q : Post t1),
    LiveFootprint H S → SfAssemblyInvH4a cfg Ψ H Fr Δ lps k m →
    LiveLevelIn H uP uE → LiveLevelIn H vP vE → uE.DepthBounded → vE.DepthBounded →
    lkLevelToVLevel lps uE = some u' → lkLevelToVLevel lps vE = some v' →
    (∀ r H' m', BorrowStepH S H H' → SfAssemblyInvH4a cfg Ψ H' Fr Δ lps k m' →
      (r ≠ 0#64 → FreshOwnedH H H' S r ∧
        ∃ wE w', LiveLevelIn H' r wE ∧ wE.DepthBounded ∧ lkLevelToVLevel lps wE = some w' ∧
          ∀ ρ, wE.eval ρ = (LkLevel.imax uE vE).eval ρ) → Q (r, ()) m') →
    sfAssemblyExtEnv Ψ Γalg "lk_level_mk_imax" t4 t1 (cfg.base.rt, cfg.base.pool, uP, vP, ()) m Q
      (fun _ _ _ _ => False)
  instLParams_ok : ∀ H S Fr Δ lps k cty ps ls eE psN lvls us' m (Q : Post t1),
    LiveFootprint H S → SfAssemblyInvH4a cfg Ψ H Fr Δ lps k m →
    LiveExprIn H cty eE → LiveLpsIn H ps psN → LiveLevelsIn H ls lvls →
    lkLevelsToVLevels lps lvls = some us' → lkExprLevelsReduced eE →
    lkExprLevelsDepthLt eE (2 ^ 63) → (∀ u ∈ lvls, u.getOffset < 2 ^ 63) →
    (∀ r H' m', BorrowStepH S H H' → SfAssemblyInvH4a cfg Ψ H' Fr Δ lps k m' →
      (r ≠ 0#64 → FreshOwnedH H H' S r ∧
        LiveExprIn H' r (eE.instantiateLParamsPure psN lvls)) → Q (r, ()) m') →
    sfAssemblyExtEnv Ψ Γalg "lk_expr_instantiate_lparams" t5 t1
      (cfg.base.rt, cfg.base.pool, cty, ps, ls, ()) m Q (fun _ _ _ _ => False)
  inst1_ok : ∀ H S Fr Δ lps k bP aP bE aE m (Q : Post t1),
    LiveFootprint H S → SfAssemblyInvH4a cfg Ψ H Fr Δ lps k m →
    LiveExprIn H bP bE → LiveExprIn H aP aE →
    (∀ r H' m', BorrowStepH S H H' → SfAssemblyInvH4a cfg Ψ H' Fr Δ lps k m' →
      (r ≠ 0#64 → FreshOwnedH H H' S r ∧ LiveExprIn H' r (bE.instantiatePure 0 [aE] false)) →
      Q (r, ()) m') →
    sfAssemblyExtEnv Ψ Γalg "lk_expr_instantiate1" t3 t1 (cfg.base.rt, bP, aP, ()) m Q
      (fun _ _ _ _ => False)
  instRev_ok : ∀ H S Fr ext head P Δ lps k eP eE data sz cap capB ptrs es (j len : BitVec 64) m
      (Q : Post t1), LiveFootprint H S →
    SfAssemblyInvH4a cfg Ψ H (sfFrUpd4a Fr ext head (u64VecMem data sz cap capB ptrs ⋆ P))
      Δ lps k m →
    LiveExprIn H eP eE → ListRel (LiveExprIn H) ptrs es → j.toNat + len.toNat ≤ ptrs.length →
    (∀ r H' m', BorrowStepH S H H' →
      SfAssemblyInvH4a cfg Ψ H' (sfFrUpd4a Fr ext head (u64VecMem data sz cap capB ptrs ⋆ P))
        Δ lps k m' →
      (r ≠ 0#64 → FreshOwnedH H H' S r ∧
        LiveExprIn H' r (eE.instantiatePure 0 ((es.drop j.toNat).take len.toNat) true)) →
      Q (r, ()) m') →
    sfAssemblyExtEnv Ψ Γalg "lk_expr_instantiate_rev" t4 t1
      (cfg.base.rt, eP, len, data + j * 8#64, ()) m Q (fun _ _ _ _ => False)
  cheapBeta_ok : ∀ H S Fr Δ lps k r0 r0E r0' uR m (Q : Post t1),
    LiveFootprint H S → SfAssemblyInvH4a cfg Ψ H Fr Δ lps k m →
    LiveExprIn H r0 r0E → lkExprLC r0E → lkExprAppNumArgs r0E < 2 ^ 61 →
    TrExprCastB InBound bud env oc lkenv lps v Δ r0E r0' →
    InBound (uR.eval v) → HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx r0' (.sort uR) →
    (∀ r1 H' m', BorrowStepH S H H' → SfAssemblyInvH4a cfg Ψ H' Fr Δ lps k m' →
      (r1 ≠ 0#64 → FreshOwnedH H H' S r1 ∧
        ∃ r1E r1', LiveExprIn H' r1 r1E ∧ lkExprLC r1E ∧
          TrExprCastB InBound bud env oc lkenv lps v Δ r1E r1' ∧
          IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx r0' r1' (.sort uR)) →
      Q (r1, ()) m') →
    sfAssemblyExtEnv Ψ Γalg "lk_expr_cheap_beta_reduce" t2 t1 (cfg.base.rt, r0, ()) m Q
      (fun _ _ _ _ => False)
  mkCdeclFresh_ok : ∀ H S Fr ext head P Δ lps k bnP dP biW nm dE (bi : LkBinderInfo) A' uA
      avoidP avoid m (Q : Post t1), LiveFootprint H S →
    SfAssemblyInvH4a cfg Ψ H (sfFrUpd4a Fr ext head P) Δ lps k m →
    LiveNameIn H bnP nm → LiveExprIn H dP dE → biW = bi.toU8.setWidth 32 →
    TrExprCastB InBound bud env oc lkenv lps v Δ dE A' → InBound (uA.eval v) →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx A' (.sort uA) →
    LiveExprIn H avoidP avoid →
    (∀ fv H' m',
      (fv = 0#64 → BorrowStepH S H H' ∧
        SfAssemblyInvH4a cfg Ψ H' (sfFrUpd4a Fr ext head P) Δ lps k m') →
      (fv ≠ 0#64 → ∃ fid head' dp idxp fidp unp typ idx,
        LctxPushOwnedC H H' S head fv head' ∧
        SfAssemblyInvH4a cfg Ψ H' (sfFrUpd4a Fr ext head' P) (Δ.pushLam (some fid) A') lps k m' ∧
        LkTwoZoneCtor H' LkPersistMap.empty head' 0 [dp, head] (scalarToBytes i64 fid.hash) ∧
        LkTwoZoneCtor H' LkPersistMap.empty dp 0 [idxp, fidp, unp, typ] [bi.toU8.toNat.toUInt8] ∧
        LiveNatIn H' idxp idx ∧ LiveNameIn H' fidp fid ∧ LiveNameIn H' unp nm ∧
        LiveExprIn H' typ dE ∧ LiveExprIn H' fv (.fvar fid) ∧ lkExprNoFVar fid avoid ∧
        (∀ entry ∈ Δ.entries, entry.1 ≠ some fid)) → Q (fv, ()) m') →
    sfAssemblyExtEnv Ψ Γalg "lk_lctx_mk_cdecl_fresh" inferT5i t1
      (cfg.base.rt, cfg.base.tc + 8#64, cfg.base.st + 24#64, bnP, dP, biW, ()) m Q
      (fun _ _ _ _ => False)
  mkLdeclFresh_ok : ∀ H S Fr ext head P Δ lps k lnP tyP valP nm tyE valE ty' val' uTy
      avoidP avoid m (Q : Post t1), LiveFootprint H S →
    SfAssemblyInvH4a cfg Ψ H (sfFrUpd4a Fr ext head P) Δ lps k m →
    LiveNameIn H lnP nm → LiveExprIn H tyP tyE → LiveExprIn H valP valE →
    TrExprCastB InBound bud env oc lkenv lps v Δ tyE ty' →
    TrExprCastB InBound bud env oc lkenv lps v Δ valE val' →
    InBound (uTy.eval v) → HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx ty' (.sort uTy) →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx val' ty' → LiveExprIn H avoidP avoid →
    (∀ fv H' m',
      (fv = 0#64 → BorrowStepH S H H' ∧
        SfAssemblyInvH4a cfg Ψ H' (sfFrUpd4a Fr ext head P) Δ lps k m') →
      (fv ≠ 0#64 → ∃ fid head' dp idxp fidp unp typ valp idx,
        LctxPushOwnedC H H' S head fv head' ∧
        SfAssemblyInvH4a cfg Ψ H' (sfFrUpd4a Fr ext head' P)
          (Δ.pushLet (some fid) ty' val') lps k m' ∧
        LkTwoZoneCtor H' LkPersistMap.empty head' 0 [dp, head] (scalarToBytes i64 fid.hash) ∧
        LkTwoZoneCtor H' LkPersistMap.empty dp 1 [idxp, fidp, unp, typ, valp] [] ∧
        LiveNatIn H' idxp idx ∧ LiveNameIn H' fidp fid ∧ LiveNameIn H' unp nm ∧
        LiveExprIn H' typ tyE ∧ LiveExprIn H' valp valE ∧ LiveExprIn H' fv (.fvar fid) ∧
        lkExprNoFVar fid avoid ∧ (∀ entry ∈ Δ.entries, entry.1 ≠ some fid)) → Q (fv, ()) m') →
    sfAssemblyExtEnv Ψ Γalg "lk_lctx_mk_ldecl_fresh" inferT6 t1
      (cfg.base.rt, cfg.base.tc + 8#64, cfg.base.st + 24#64, lnP, tyP, valP, ()) m Q
      (fun _ _ _ _ => False)
  mkPiLam_ok : ∀ H S Fr ext head sh P (Δ0 : VLCtx) lps k fd fs fc fCapB fvPtrs r1 r1E
      (bs : List (LkName × LkName × LkExpr × LkBinderInfo × VExpr)) m (Q : Post t1),
    let bsV := bs.map fun x => (x.1, VLocalDecl.vlam x.2.2.2.2)
    let fvs := bs.map fun x => LkExpr.fvar x.1
    let decls := bs.map fun x => (x.2.1, x.2.2.1, x.2.2.2.1)
    let bsRec := bs.reverse.map fun x => (x.1, x.2.1, x.2.2.1, x.2.2.2.1)
    LiveFootprint H S →
    SfAssemblyInvH4a cfg Ψ H (sfFrUpd4a Fr ext head (u64VecMem fd fs fc fCapB fvPtrs ⋆ P))
      ⟨vLCtxOfBinders bsV ++ Δ0.entries⟩ lps k m →
    LiveLamBindersIn LiveExprIn H sh bsRec head →
    (bs.map Prod.fst).Nodup → (∀ p ∈ bs, ∀ entry ∈ Δ0.entries, entry.1 ≠ some p.1) →
    LiveExprIn H r1 r1E → ListRel (LiveExprIn H) fvPtrs fvs →
    (∀ res H' m', BorrowStepH S H H' →
      SfAssemblyInvH4a cfg Ψ H' (sfFrUpd4a Fr ext head (u64VecMem fd fs fc fCapB fvPtrs ⋆ P))
        ⟨vLCtxOfBinders bsV ++ Δ0.entries⟩ lps k m' →
      (res ≠ 0#64 → FreshOwnedH H H' S res ∧
        LiveExprIn H' res (lkMkPiLamPure r1E fvs decls (r1E.abstractPure 0 fvs))) →
      Q (res, ()) m') →
    sfAssemblyExtEnv Ψ Γalg "lk_lctx_mk_pi" inferT5i t1
      (cfg.base.rt, cfg.base.tc + 8#64, fs, fd, r1, 0#32, ()) m Q (fun _ _ _ _ => False)
  mkPiLet_ok : ∀ H S Fr ext head sh P (Δ0 : VLCtx) lps k fd fs fc fCapB fvPtrs r1 r1E
      (bs : List (LkName × LkName × LkExpr × LkExpr × VExpr × VExpr)) m (Q : Post t1),
    let bsV := bs.map fun x => (x.1, VLocalDecl.vlet x.2.2.2.2.1 x.2.2.2.2.2)
    let fvs := bs.map fun x => LkExpr.fvar x.1
    let decls := bs.map fun x => (x.2.1, x.2.2.1, x.2.2.2.1)
    let bsRec := bs.reverse.map fun x => (x.1, x.2.1, x.2.2.1, x.2.2.2.1)
    LiveFootprint H S →
    SfAssemblyInvH4a cfg Ψ H (sfFrUpd4a Fr ext head (u64VecMem fd fs fc fCapB fvPtrs ⋆ P))
      ⟨vLCtxOfBinders bsV ++ Δ0.entries⟩ lps k m →
    LiveLetBindersIn LiveExprIn H sh bsRec head →
    (bs.map Prod.fst).Nodup → (∀ p ∈ bs, ∀ entry ∈ Δ0.entries, entry.1 ≠ some p.1) →
    LiveExprIn H r1 r1E → ListRel (LiveExprIn H) fvPtrs fvs →
    (∀ res H' m', BorrowStepH S H H' →
      SfAssemblyInvH4a cfg Ψ H' (sfFrUpd4a Fr ext head (u64VecMem fd fs fc fCapB fvPtrs ⋆ P))
        ⟨vLCtxOfBinders bsV ++ Δ0.entries⟩ lps k m' →
      (res ≠ 0#64 → FreshOwnedH H H' S res ∧
        LiveExprIn H' res (lkMkPiLetPure r1E fvs decls (r1E.abstractPure 0 fvs))) →
      Q (res, ()) m') →
    sfAssemblyExtEnv Ψ Γalg "lk_lctx_mk_pi" inferT5i t1
      (cfg.base.rt, cfg.base.tc + 8#64, fs, fd, r1, 1#32, ()) m Q (fun _ _ _ _ => False)
  validateFvars_ok : ∀ H Fr ext head P Δ lps k fd fs fc fCapB fvPtrs fvs m (Q : Post [i32]),
    SfAssemblyInvH4a cfg Ψ H (sfFrUpd4a Fr ext head (u64VecMem fd fs fc fCapB fvPtrs ⋆ P))
      Δ lps k m → ListRel (LiveExprIn H) fvPtrs fvs →
    (∀ r m', SfAssemblyInvH4a cfg Ψ H (sfFrUpd4a Fr ext head (u64VecMem fd fs fc fCapB fvPtrs ⋆ P))
      Δ lps k m' → Q (r, ()) m') →
    sfAssemblyExtEnv Ψ Γalg "lk_lctx_validate_fvars" t3 [i32] (cfg.base.tc + 8#64, fs, fd, ()) m Q
      (fun _ _ _ _ => False)
  u64VecAlloc_grow_ok : ∀ H Fr extBase head P Δ lps k data sz cap capB ptrs ncap m (Q : Post t1),
    (cap ≠ 0#64 → extBase data = none) →
    SfAssemblyInvH4a cfg Ψ H (sfFrUpd4a Fr (allocMapAdd extBase data cap capB) head
      (u64VecMem data sz cap capB ptrs ⋆ P)) Δ lps k m →
    cap.toNat < ncap.toNat → ncap.toNat * 8 < 2 ^ 64 →
    (∀ raw m',
      (raw = 0#64 → SfAssemblyInvH4a cfg Ψ H (sfFrUpd4a Fr (allocMapAdd extBase data cap capB) head
        (u64VecMem data sz cap capB ptrs ⋆ P)) Δ lps k m') →
      (raw ≠ 0#64 → ∃ newCapB, ncap.toNat * 8 ≤ newCapB ∧
        newCapB ≤ max capB (allocCap (ncap.toNat * 8)) ∧ 16 ≤ newCapB ∧ newCapB % 16 = 0 ∧
        extBase raw = none ∧
        SfAssemblyInvH4a cfg Ψ H (sfFrUpd4a Fr (allocMapAdd extBase raw ncap newCapB) head
          (u64VecMem raw sz ncap newCapB ptrs ⋆ P)) Δ lps k m') → Q (raw, ()) m') →
    sfAssemblyExtEnv Ψ Γalg "lk_tc_u64_vec_alloc" t3 t1 (cfg.base.rt, data, ncap, ()) m Q
      (fun _ _ _ _ => False)
  objVecFree_ok : ∀ H S Fr extBase head P Δ lps k data sz cap capB ptrs m (Q : Post []),
    (cap ≠ 0#64 → extBase data = none) → LkHandlesSafe H S ptrs →
    SfAssemblyInvH4a cfg Ψ H (sfFrUpd4a Fr (allocMapAdd extBase data cap capB) head
      (u64VecMem data sz cap capB ptrs ⋆ P)) Δ lps k m →
    (∀ H' m', LkHandlesStepC S ptrs H H' →
      SfAssemblyInvH4a cfg Ψ H' (sfFrUpd4a Fr extBase head P) Δ lps k m' → Q () m') →
    sfAssemblyExtEnv Ψ Γalg "lk_tc_obj_vec_free" t3 [] (cfg.base.rt, data, sz, ()) m Q
      (fun _ _ _ _ => False)

end

private theorem liveList_len_lt_2p64_i {α : Type} {H : LkHeapMap} {Rel : α → BitVec 64 → Prop}
    (hRelDet : ∀ p a b, Rel a p → Rel b p → a = b) :
    ∀ {xs : List α} {p : BitVec 64}, LkListRealizes H LkPersistMap.empty Rel xs p →
      xs.length < 2 ^ 64 := by
  have hDet : ∀ {xs ys : List α} {q : BitVec 64},
      LkListRealizes H LkPersistMap.empty Rel xs q →
      LkListRealizes H LkPersistMap.empty Rel ys q → xs = ys := by
    intro xs; induction xs with
    | nil =>
      intro ys q h1 h2; cases ys with
      | nil => rfl
      | cons _ _ => rcases h2 with ⟨_, _, hc, _⟩; rw [h1] at hc; exact absurd hc.2.1 (by decide)
    | cons a rest ih =>
      intro ys q ⟨hd1, tl1, hc1, ha1, ht1⟩ h2
      cases ys with
      | nil => rw [h2] at hc1; exact absurd hc1.2.1 (by decide)
      | cons b rest2 =>
        rcases h2 with ⟨hd2, tl2, hc2, ha2, ht2⟩
        have hEq : [hd1, tl1] = [hd2, tl2] := by
          rcases hc1 with ⟨_, _, ⟨o1, ho1, _, _, hp1⟩ | ⟨_, hp, _⟩⟩
          · rcases hc2 with ⟨_, _, ⟨o2, ho2, _, _, hp2⟩ | ⟨_, hp, _⟩⟩
            · rw [ho1] at ho2; injection ho2 with hO; subst hO
              rw [hp1] at hp2; exact (LkObjPayload.ctor.inj hp2).1
            · cases hp
          · cases hp
        simp only [List.cons.injEq, and_true] at hEq
        rw [hRelDet hd1 a b ha1 (hEq.1 ▸ ha2), ih ht1 (hEq.2 ▸ ht2)]
  have hNodes : ∀ {xs : List α} {q : BitVec 64},
      LkListRealizes H LkPersistMap.empty Rel xs q →
      ∃ ps : List (BitVec 64), ps.length = xs.length ∧ ps.Nodup ∧ (∀ x ∈ ps, x ≠ 0#64) ∧
        ∀ x ∈ ps, ∃ sub : List α, LkListRealizes H LkPersistMap.empty Rel sub x ∧
          sub.length ≤ xs.length := by
    intro xs; induction xs with
    | nil => intro _ _; exact ⟨[], rfl, .nil, (fun _ h => by cases h), fun _ h => by cases h⟩
    | cons a rest ih =>
      intro q ⟨hd, tl, hc, ha, ht⟩
      obtain ⟨ps, hlen, hnd, hne, hsub⟩ := ih ht
      have hqNot : q ∉ ps := by
        intro hmem; obtain ⟨sub, hsubR, hsubL⟩ := hsub q hmem
        have hEq := hDet (xs := a :: rest) ⟨hd, tl, hc, ha, ht⟩ hsubR
        rw [← hEq] at hsubL; simp at hsubL; omega
      refine ⟨q :: ps, by simp [hlen], List.nodup_cons.mpr ⟨hqNot, hnd⟩,
        fun x hx => (List.mem_cons.mp hx).elim (fun h => h ▸ hc.1) (hne x),
        fun x hx => (List.mem_cons.mp hx).elim
          (fun h => h ▸ ⟨a :: rest, ⟨hd, tl, hc, ha, ht⟩, Nat.le_refl _⟩)
          (fun hm => let ⟨sub, hr, hl⟩ := hsub x hm; ⟨sub, hr, by simp; omega⟩)⟩
  intro xs p hr
  obtain ⟨ps, hlen, hnd, hne, _⟩ := hNodes hr
  exact hlen ▸ nodup_bv64_nonzero_len_lt hnd hne

private theorem sfAssembly_tag4a_i {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ Γalg H Fr Δ lps k e eE m}
    {Q : Post [i32]} (hm : SfAssemblyInvH4a cfg Ψ H Fr Δ lps k m) (he : LiveExprIn H e eE)
    (hQ : ∀ t m', SfAssemblyInvH4a cfg Ψ H Fr Δ lps k m' →
      (t = 6#32 → ∃ nm d b bi, eE = .lam nm d b bi) →
      (t = 7#32 → ∃ nm d b bi, eE = .forallE nm d b bi) →
      (t = 8#32 → ∃ nm ty val b nd, eE = .letE nm ty val b nd) →
      (t = 4#32 → ∃ nm us, eE = .const nm us) →
      (∀ nm d b bi, eE = .lam nm d b bi → t = 6#32) →
      (∀ nm d b bi, eE = .forallE nm d b bi → t = 7#32) →
      (∀ nm ty val b nd, eE = .letE nm ty val b nd → t = 8#32) → Q (t, ()) m') :
    sfAssemblyExtEnv Ψ Γalg "lk_obj_tag" t1 [i32] (e, ()) m Q (fun _ _ _ _ => False) := by
  have go : ∀ {tag objs sc}, LkTwoZoneCtor H LkPersistMap.empty e tag objs sc →
      tag = (Core.ProofsCoreAlgCommon.lkExprTag eE).toNat →
      sfAssemblyExtEnv Ψ Γalg "lk_obj_tag" t1 [i32] (e, ()) m Q (fun _ _ _ _ => False) := by
    intro tag objs sc hc hteq
    apply has_envRt_i (by mem_spec_i lkEnvRuntimeSpecs); dsimp only [lkObjTagSpec]
    obtain ⟨_, hns, ⟨hdr, R0, hhdr, htag⟩, _⟩ :=
      lkLiveHeapInv_ctor_hdr_field (sfAssemblyInvH_to_liveHeapInv hm) hc
    rw [ite_eq_right (by rw [hns]; decide)]
    have hsw : ∀ {n : Nat}, n < 256 →
        (hdr.tag.setWidth 32 = BitVec.ofNat 32 n ↔
          (Core.ProofsCoreAlgCommon.lkExprTag eE).toNat = n) := fun hn => by
      constructor
      · intro h; have ht := congrArg BitVec.toNat h
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega), BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), htag, hteq] at ht; exact ht
      · intro h; apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega), BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), htag, hteq, h]
    refine ⟨hdr, R0, hhdr, hQ (hdr.tag.setWidth 32) m hm
      (fun h => by
        have h' := (hsw (by decide)).mp h
        cases eE <;> simp [Core.ProofsCoreAlgCommon.lkExprTag] at h'; exact ⟨_, _, _, _, rfl⟩)
      (fun h => by
        have h' := (hsw (by decide)).mp h
        cases eE <;> simp [Core.ProofsCoreAlgCommon.lkExprTag] at h'; exact ⟨_, _, _, _, rfl⟩)
      (fun h => by
        have h' := (hsw (by decide)).mp h
        cases eE <;> simp [Core.ProofsCoreAlgCommon.lkExprTag] at h'; exact ⟨_, _, _, _, _, rfl⟩)
      (fun h => by
        have h' := (hsw (by decide)).mp h
        cases eE <;> simp [Core.ProofsCoreAlgCommon.lkExprTag] at h'; exact ⟨_, _, rfl⟩)
      (fun _ _ _ _ h => by subst h; exact (hsw (by decide)).mpr rfl)
      (fun _ _ _ _ h => by subst h; exact (hsw (by decide)).mpr rfl)
      (fun _ _ _ _ _ h => by subst h; exact (hsw (by decide)).mpr rfl)⟩
  cases eE with
  | bvar _ => rcases he with ⟨_, hc, _, _⟩; exact go hc rfl
  | fvar _ | mvar _ | lit _ => rcases he with ⟨_, hc, _⟩; exact go hc rfl
  | sort _ => rcases he with ⟨_, hc, _, _⟩; exact go hc rfl
  | const _ _ => rcases he with ⟨_, _, hc, _, _, _⟩; exact go hc rfl
  | app _ _ | mdata _ _ => rcases he with ⟨_, _, hc, _, _⟩; exact go hc rfl
  | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ => rcases he with ⟨_, _, _, hc, _⟩; exact go hc rfl
  | letE _ _ _ _ _ => rcases he with ⟨_, _, _, _, hc, _⟩; exact go hc rfl

private theorem sfAssembly_ctorGet4a_i {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ Γalg H Fr Δ lps k o eE idx m}
    {Q : Post t1} (hm : SfAssemblyInvH4a cfg Ψ H Fr Δ lps k m) (he : LiveExprIn H o eE)
    (hidx : UnivTcInferCoreWpRc.CtorGetValid eE idx)
    (hQ : ∀ val m', SfAssemblyInvH4a cfg Ψ H Fr Δ lps k m' →
      (∀ S, HeapClosed H S → S o → S val) →
      (idx = 0#32 → ∀ uE, eE = .sort uE → LiveLevelIn H val uE) →
      (idx = 0#32 → ∀ nm ls, eE = .const nm ls → LiveNameIn H val nm) →
      (idx = 1#32 → ∀ nm ls, eE = .const nm ls → LiveLevelsIn H val ls) →
      (idx = 0#32 → ∀ nm d b bi, eE = .lam nm d b bi → LiveNameIn H val nm) →
      (idx = 1#32 → ∀ nm d b bi, eE = .lam nm d b bi → LiveExprIn H val d) →
      (idx = 2#32 → ∀ nm d b bi, eE = .lam nm d b bi → LiveExprIn H val b) →
      (idx = 0#32 → ∀ nm d b bi, eE = .forallE nm d b bi → LiveNameIn H val nm) →
      (idx = 1#32 → ∀ nm d b bi, eE = .forallE nm d b bi → LiveExprIn H val d) →
      (idx = 2#32 → ∀ nm d b bi, eE = .forallE nm d b bi → LiveExprIn H val b) →
      (idx = 0#32 → ∀ nm ty ve b nd, eE = .letE nm ty ve b nd → LiveNameIn H val nm) →
      (idx = 1#32 → ∀ nm ty ve b nd, eE = .letE nm ty ve b nd → LiveExprIn H val ty) →
      (idx = 2#32 → ∀ nm ty ve b nd, eE = .letE nm ty ve b nd → LiveExprIn H val ve) →
      (idx = 3#32 → ∀ nm ty ve b nd, eE = .letE nm ty ve b nd → LiveExprIn H val b) →
      (idx = 0#32 → ∀ sn i pe, eE = .proj sn i pe → LiveNameIn H val sn) →
      (idx = 1#32 → ∀ sn i pe, eE = .proj sn i pe → LiveNatIn H val i) →
      (idx = 2#32 → ∀ sn i pe, eE = .proj sn i pe → LiveExprIn H val pe) → Q (val, ()) m') :
    sfAssemblyExtEnv Ψ Γalg "lk_ctor_get" [i64, i32] t1 (o, idx, ()) m Q
      (fun _ _ _ _ => False) := by
  have hctor : ∃ tag objs sc, LkTwoZoneCtor H LkPersistMap.empty o tag objs sc ∧
      idx.toNat < objs.length := by
    cases eE with
    | sort _ => rcases he with ⟨_, hc, _⟩; subst hidx; exact ⟨_, _, _, hc, by simp⟩
    | const _ _ =>
      rcases he with ⟨_, _, hc, _⟩; rcases hidx with rfl | rfl <;> exact ⟨_, _, _, hc, by simp⟩
    | app _ _ =>
      rcases he with ⟨_, _, hc, _⟩; rcases hidx with rfl | rfl <;> exact ⟨_, _, _, hc, by simp⟩
    | lam _ _ _ _ =>
      rcases he with ⟨_, _, _, hc, _⟩
      rcases hidx with rfl | rfl | rfl <;> exact ⟨_, _, _, hc, by simp⟩
    | forallE _ _ _ _ =>
      rcases he with ⟨_, _, _, hc, _⟩
      rcases hidx with rfl | rfl | rfl <;> exact ⟨_, _, _, hc, by simp⟩
    | letE _ _ _ _ _ =>
      rcases he with ⟨_, _, _, _, hc, _⟩
      rcases hidx with rfl | rfl | rfl | rfl <;> exact ⟨_, _, _, hc, by simp⟩
    | proj _ _ _ =>
      rcases he with ⟨_, _, _, hc, _⟩
      rcases hidx with rfl | rfl | rfl <;> exact ⟨_, _, _, hc, by simp⟩
    | bvar _ | fvar _ | mvar _ | lit _ | mdata _ _ => exact hidx.elim
  obtain ⟨tag, objs, sc, hc, hi⟩ := hctor
  rcases hc with ⟨h0, hns, ⟨obj, hobj, htag, hoth, hpay⟩ | ⟨_, hp, _⟩⟩
  · obtain ⟨R0, hR0⟩ := UnivTcCicRuntimeWpBase.lkLiveHeapInv_extract_ctor_field
      (sfAssemblyInvH_to_liveHeapInv hm) hobj hpay hi
    have hclVal : ∀ S, HeapClosed H S → S o → S (objs[idx.toNat]'hi) := fun S hcl hSo =>
      hcl o _ hSo (Or.inl ⟨tag, objs, sc, ⟨h0, hns, Or.inl ⟨obj, hobj, htag, hoth, hpay⟩⟩,
        List.getElem_mem hi⟩)
    have hgetDet : ∀ {t' objs' sc'}, LkTwoZoneCtor H LkPersistMap.empty o t' objs' sc' →
        objs' = objs := fun hc' => by
      rcases hc' with ⟨_, _, ⟨obj', hobj', _, _, hpay'⟩ | ⟨_, hp', _⟩⟩
      · rw [hobj] at hobj'; injection hobj' with hEq; subst hEq
        rw [hpay] at hpay'; injection hpay' with hO _; exact hO.symm
      · cases hp'
    apply has_envRt_i (by mem_spec_i lkEnvRuntimeSpecs); dsimp only [lkCtorGetSpec]
    refine ⟨objs[idx.toNat]'hi, R0, hR0, hQ _ m hm hclVal
      (fun hi0 _ hE => by
        subst hE; rcases he with ⟨_, hc', h1, _⟩; have hEq := hgetDet hc'; subst hEq; subst hi0
        exact h1)
      (fun hi0 _ _ hE => by
        subst hE; rcases he with ⟨_, _, hc', h1, _⟩; have hEq := hgetDet hc'; subst hEq; subst hi0
        exact h1)
      (fun hi1 _ _ hE => by
        subst hE; rcases he with ⟨_, _, hc', _, h1, _⟩; have hEq := hgetDet hc'; subst hEq
        subst hi1; exact h1)
      (fun hi0 _ _ _ _ hE => by
        subst hE; rcases he with ⟨_, _, _, hc', h1, _⟩; have hEq := hgetDet hc'; subst hEq
        subst hi0; exact h1)
      (fun hi1 _ _ _ _ hE => by
        subst hE; rcases he with ⟨_, _, _, hc', _, h1, _⟩; have hEq := hgetDet hc'; subst hEq
        subst hi1; exact h1)
      (fun hi2 _ _ _ _ hE => by
        subst hE; rcases he with ⟨_, _, _, hc', _, _, h1⟩; have hEq := hgetDet hc'; subst hEq
        subst hi2; exact h1)
      (fun hi0 _ _ _ _ hE => by
        subst hE; rcases he with ⟨_, _, _, hc', h1, _⟩; have hEq := hgetDet hc'; subst hEq
        subst hi0; exact h1)
      (fun hi1 _ _ _ _ hE => by
        subst hE; rcases he with ⟨_, _, _, hc', _, h1, _⟩; have hEq := hgetDet hc'; subst hEq
        subst hi1; exact h1)
      (fun hi2 _ _ _ _ hE => by
        subst hE; rcases he with ⟨_, _, _, hc', _, _, h1⟩; have hEq := hgetDet hc'; subst hEq
        subst hi2; exact h1)
      (fun hi0 _ _ _ _ _ hE => by
        subst hE; rcases he with ⟨_, _, _, _, hc', h1, _⟩; have hEq := hgetDet hc'; subst hEq
        subst hi0; exact h1)
      (fun hi1 _ _ _ _ _ hE => by
        subst hE; rcases he with ⟨_, _, _, _, hc', _, h1, _⟩; have hEq := hgetDet hc'; subst hEq
        subst hi1; exact h1)
      (fun hi2 _ _ _ _ _ hE => by
        subst hE; rcases he with ⟨_, _, _, _, hc', _, _, h1, _⟩; have hEq := hgetDet hc'
        subst hEq; subst hi2; exact h1)
      (fun hi3 _ _ _ _ _ hE => by
        subst hE; rcases he with ⟨_, _, _, _, hc', _, _, _, h1⟩; have hEq := hgetDet hc'
        subst hEq; subst hi3; exact h1)
      (fun hi0 _ _ _ hE => by
        subst hE; rcases he with ⟨_, _, _, hc', h1, _⟩; have hEq := hgetDet hc'; subst hEq
        subst hi0; exact h1)
      (fun hi1 _ _ _ hE => by
        subst hE; rcases he with ⟨_, _, _, hc', _, h1, _⟩; have hEq := hgetDet hc'; subst hEq
        subst hi1; exact h1)
      (fun hi2 _ _ _ hE => by
        subst hE; rcases he with ⟨_, _, _, hc', _, _, h1⟩; have hEq := hgetDet hc'; subst hEq
        subst hi2; exact h1)⟩
  · cases hp

private theorem sfAssembly_fillFwd4a_i {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ Γalg}
    {H Fr extBase head P Δ lps k e eE hdE args raw n capB m} {Q : Post t1}
    (hm : SfAssemblyInvH4a cfg Ψ H (sfFrUpd4a Fr (allocMapAdd extBase raw n capB) head
      (region raw capB ⋆ P)) Δ lps k m)
    (he : LiveExprIn H e eE) (heq : eE = lkApps hdE args) (hlen : n.toNat = args.length)
    (hn0 : n ≠ 0#64) (hnle : n.toNat ≤ 0x01000000) (hraw0 : raw ≠ 0#64)
    (hrawAl : raw.toNat % 16 = 0) (h16 : 16 ≤ capB) (hcapAl : capB % 16 = 0)
    (h8le : n.toNat * 8 ≤ capB) (hfit : raw.toNat + capB < 2 ^ 64)
    (hQ : ∀ hd m', (∃ ptrs,
      SfAssemblyInvH4a cfg Ψ H (sfFrUpd4a Fr (allocMapAdd extBase raw n capB) head
        (u64VecMem raw n n capB ptrs ⋆ P)) Δ lps k m' ∧
      (∀ S, HeapClosed H S → S e → S hd ∧ ∀ p ∈ ptrs, S p) ∧
      LiveExprIn H hd hdE ∧ ListRel (LiveExprIn H) ptrs args) → Q (hd, ()) m') :
    sfAssemblyExtEnv Ψ Γalg "lk_tc_u64_vec_fill_fwd" t3 t1 (e, raw, n, ()) m Q
      (fun _ _ _ _ => False) := by
  apply has_st_i (by mem_spec_i lkTcStateClosedSpecs); dsimp only [lkTcU64VecFillFwdSpec]
  obtain ⟨fvSt, R, ⟨dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, h1, h2, h3, h4, h5, h6, hcs0, h7, h8, h9,
    hfl, h11, h12, h13, h14, h15, h16p, h17, hmem⟩, hw, hp⟩ := hm
  have hHeadEq : head = dyn.head := by
    obtain ⟨R0, hR0⟩ := hp head rfl
    exact Option.some.inj ((loadVal_cell64 hR0).symm.trans
      (loadVal_cell64 (by unfold lkTypeCheckerMem lkLocalCtxMem at hmem; fperm hmem)))
  have hspR := region_split (a := raw) (n1 := n.toNat * 8) (n2 := capB - n.toNat * 8) (by omega)
  rw [show n.toNat * 8 + (capB - n.toNat * 8) = capB by omega] at hspR
  let Rest : Mem 64 → Prop :=
    LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty
      (allocMapUnion cs.bufLive (allocMapAdd extBase raw n capB)) ⋆
    lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool cfg.base.defSafety
      dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
      cfg.base.hooks cfg.base.natMax ⋆
    cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
    cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
    lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆
    cs.mem cfg.base.st ⋆
    cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
    lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
    SfUnifiedHooksMem cfg Ψ ⋆
    region (raw + BitVec.ofNat 64 (n.toNat * 8)) (capB - n.toNat * 8) ⋆ P ⋆ Fr.1.mem
  have hmemS : (region raw (n.toNat * 8) ⋆ Rest) m := by
    dsimp only [sfEmbed4a, sfFrUpd4a] at hmem; rw [hspR] at hmem; dsimp only [Rest]; fperm hmem
  obtain ⟨mArr, mSp, huS, hdS, hArrReg, hmSp⟩ := sep_iff.mp hmemS
  obtain ⟨old, holdLen, hArr⟩ := region_to_array64 n.toNat (by omega)
    (by rw [Nat.mul_comm]; exact hArrReg)
  have hinvSp : LkLiveHeapInv cfg.base.rt H mSp :=
    lkTwoZoneExt_to_liveHeapInv (by dsimp only [Rest] at hmSp; fperm hmSp) hcs0
  have hpeel : ∀ (k0 : Nat) (p : BitVec 64) (x : LkExpr) (hd0 : LkExpr) (as0 : List LkExpr),
      LiveExprIn H p x → x = lkApps hd0 as0 → as0.length = k0 →
      ∃ (hd : BitVec 64) (revP : List (BitVec 64)),
        LiveExprIn H hd hd0 ∧ HeapReach H (fun q => q = p) hd ∧
        lkAppRevArgsMem mSp p hd revP ∧ revP.length = k0 ∧
        (∀ S, HeapClosed H S → S p → S hd ∧ ∀ q ∈ revP, S q) ∧
        ListRel (LiveExprIn H) revP.reverse as0 := by
    intro k0; induction k0 with
    | zero =>
      intro p x hd0 as0 hx hEq hL
      have hnil : as0 = [] := List.eq_nil_of_length_eq_zero hL; subst hnil; cases hEq
      exact ⟨p, [], hx, TwoZoneReach.root rfl, rfl, rfl, fun _ _ hp => ⟨hp, fun _ h => by cases h⟩,
        .nil⟩
    | succ k' ih =>
      intro p x hd0 as0 hx hEq hL
      have hspA : ∃ init last, as0 = init ++ [last] := by
        cases hrev : as0.reverse with
        | nil => have := List.reverse_eq_nil_iff.mp hrev; rw [this] at hL; cases hL
        | cons last initR =>
          refine ⟨initR.reverse, last, ?_⟩
          have := congrArg List.reverse hrev
          simpa [List.reverse_cons] using this
      obtain ⟨init, last, rfl⟩ := hspA
      have hinitL : init.length = k' := by simp at hL; omega
      simp only [lkApps, List.foldl_append, List.foldl_cons, List.foldl_nil] at hEq
      subst hEq
      rcases hx with ⟨fp, ap, hc, hf, ha⟩
      obtain ⟨_, _, _, hfld⟩ := lkLiveHeapInv_ctor_hdr_field hinvSp hc
      obtain ⟨Rf, hcf⟩ := hfld 0 (by simp); obtain ⟨Ra, hca⟩ := hfld 1 (by simp)
      have h16 : p + 8#64 + 8#64 = p + 16#64 := by rw [BitVec.add_assoc]; rfl
      obtain ⟨hd, revP, hhd, hrHd, hrev, hrevL, hclR, hrelR⟩ :=
        ih fp _ hd0 init hf rfl hinitL
      have hEf : TwoZoneEdge H LkPersistMap.empty p fp :=
        Or.inl ⟨5, [fp, ap], _, hc, List.mem_cons_self⟩
      have hEa : TwoZoneEdge H LkPersistMap.empty p ap :=
        Or.inl ⟨5, [fp, ap], _, hc, List.mem_cons_of_mem _ List.mem_cons_self⟩
      have hLiftR : HeapReach H (fun q => q = p) hd := by
        have h1 : HeapReach H (fun q => q = p) fp := TwoZoneReach.step (TwoZoneReach.root rfl) hEf
        clear hhd hcf hca hrev hrevL hclR hrelR
        induction hrHd with
        | root h => subst h; exact h1
        | step _ hed ih2 => exact TwoZoneReach.step ih2 hed
      refine ⟨hd, ap :: revP, hhd, hLiftR,
        ⟨fp, Rf, Ra, by simpa using hcf, by simpa [h16] using hca, hrev⟩, by simp [hrevL],
        fun S hcl hSp => ?_, ?_⟩
      · have hSfp := hcl p fp hSp hEf; have hSap := hcl p ap hSp hEa
        obtain ⟨hShd, hSrev⟩ := hclR S hcl hSfp
        exact ⟨hShd, fun q hq => (List.mem_cons.mp hq).elim (fun h => h ▸ hSap) (hSrev q)⟩
      · rw [List.reverse_cons]
        exact listRel_append hrelR (.cons ha .nil)
  obtain ⟨hd, revP, hhd, _, hrev, hrevL, hclR, hrelR⟩ :=
    hpeel n.toNat e eE hdE args he heq hlen.symm
  have hnlt : n.toNat < 2 ^ 61 := by have : 0x01000000 < 2 ^ 61 := (by decide); omega
  refine ⟨hd, revP, old, mSp, Rest, hrevL, holdLen, hnlt, hrev, hmSp,
    sep_iff.mpr ⟨mArr, mSp, huS, hdS, hArr, rfl⟩, fun m' hm' => ?_⟩
  have hm1' := sep_mono_r (fun _ hx => by subst hx; exact hmSp) hm'
  have hmul : raw + n * 8#64 = raw + BitVec.ofNat 64 (n.toNat * 8) :=
    congrArg (raw + ·) (BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]))
  let Rest2 : Mem 64 → Prop :=
    LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty
       (allocMapUnion cs.bufLive (allocMapAdd extBase raw n capB)) ⋆
     lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool cfg.base.defSafety
       dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
       cfg.base.hooks cfg.base.natMax ⋆
     cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
     cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
     lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆
     cs.mem cfg.base.st ⋆
     cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
     lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
     SfUnifiedHooksMem cfg Ψ ⋆ P ⋆ Fr.1.mem
  have hvec : (u64VecMem raw n n capB revP.reverse ⋆ Rest2) m' := by
    have hspV : ((array64 raw revP.reverse ⋆
        region (raw + n * 8#64) (capB - n.toNat * 8)) ⋆ Rest2) m' := by
      rw [hmul]; dsimp only [Rest, Rest2] at hm1' ⊢; fperm hm1'
    obtain ⟨m1, m2, hu1, hd1, hv, hr2⟩ := sep_iff.mp hspV
    refine sep_iff.mpr ⟨m1, m2, hu1, hd1, ?_, hr2⟩
    simp only [u64VecMem, hn0, ↓reduceIte]
    exact ⟨hraw0, hrawAl, by simp [hrevL], Nat.le_refl _, hnle, h16, hcapAl, h8le, hfit, hv⟩
  refine hQ hd m' ⟨revP.reverse, ⟨fvSt, R, ⟨dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, h1, h2, h3, h4,
    h5, h6, hcs0, h7, h8, h9, hfl, h11, h12, h13, h14, h15, h16p, h17,
    by dsimp only [sfEmbed4a, sfFrUpd4a, Rest2] at hvec ⊢; fperm hvec⟩, hw,
    fun h hh => ?_⟩, fun S hcl hSe => ?_, hhd, hrelR⟩
  · injection hh with hhEq; subst hhEq; rw [hHeadEq]
    dsimp only [Rest2] at hvec; unfold lkTypeCheckerMem lkLocalCtxMem at hvec
    exact ⟨_, by fperm hvec⟩
  · obtain ⟨h1s, h2s⟩ := hclR S hcl hSe
    exact ⟨h1s, fun p hp => h2s p (List.mem_reverse.mp hp)⟩

private theorem sfb_infer_inv_lctx_save4a_i {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ H Fr Δ lps k m}
    (hm : SfAssemblyInvH4a cfg Ψ H Fr Δ lps k m) :
    let sh := Fr.2
    LkLiveObjAtH H sh ∧
    ∃ sn R, (cell64 (cfg.base.tc + 8#64) sh ⋆ cell64 (cfg.base.tc + 16#64) sn ⋆ R) m ∧
      ∀ H' ext' head' P' Δ' k' m' (S : BitVec 64 → Prop),
        HeapClosed H S → S sh → LkHeapLeOn S H H' →
        SfAssemblyInvH4a cfg Ψ H' (sfFrUpd4a Fr ext' head' P') Δ' lps k' m' →
        LkLiveObjAtH H' head' ∧
        ∃ oldN R', (cell64 (cfg.base.tc + 8#64) head' ⋆ cell64 (cfg.base.tc + 16#64) oldN ⋆ R') m' ∧
          ∀ m'', (cell64 (cfg.base.tc + 8#64) sh ⋆ cell64 (cfg.base.tc + 16#64) sn ⋆ R') m'' →
            SfAssemblyInvH4a cfg Ψ H' (sfFrUpd4a Fr ext' sh P') Δ lps k' m'' := by
  have hshLive : LkLiveObjAtH H Fr.2 := sfAssemblyInvH_headPin_live hm
  rcases hm with ⟨fvSt, R, hu, hw, hp⟩
  rcases hu with ⟨dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, _, _, _, _, _, _, _, _, _, _, _, _, hndV,
    hch, _, _, _, _, hmem⟩
  have hshEq : Fr.2 = dyn.head := by
    obtain ⟨R0, hR0⟩ := hp Fr.2 rfl
    exact Option.some.inj ((loadVal_cell64 hR0).symm.trans
      (loadVal_cell64 (by unfold lkTypeCheckerMem lkLocalCtxMem at hmem; fperm hmem)))
  have h16 : cfg.base.tc + 8#64 + 8#64 = cfg.base.tc + 16#64 := by rw [BitVec.add_assoc]; rfl
  let Rsave : Mem 64 → Prop :=
    LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty (allocMapUnion cs.bufLive Fr.1.allocs) ⋆
    cell64 cfg.base.tc cfg.base.st ⋆ cell64 (cfg.base.tc + 8#64 + 16#64) cfg.base.pool ⋆
    cell (t := i32) (cfg.base.tc + 32#64) cfg.base.defSafety ⋆
    cell (t := i32) (cfg.base.tc + 36#64) dyn.er ⋆ cell64 (cfg.base.tc + 40#64) dyn.lpP ⋆
    cell64 (cfg.base.tc + 48#64) dyn.recD ⋆ cell64 (cfg.base.tc + 56#64) dyn.maxRecD ⋆
    cell64 (cfg.base.tc + 64#64) dyn.fl ⋆
    lkKernelDiagMem (cfg.base.tc + 72#64) dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn ⋆
    cell64 (cfg.base.tc + 104#64) cfg.base.hooks ⋆ cell64 (cfg.base.tc + 112#64) cfg.base.natMax ⋆
    cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
    cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
    lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆ cs.mem cfg.base.st ⋆
    cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
    lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
    SfUnifiedHooksMem cfg Ψ ⋆ Fr.1.mem
  refine ⟨hshLive, dyn.numIdx, Rsave,
    by rw [hshEq]; unfold lkTypeCheckerMem lkLocalCtxMem at hmem; rw [h16] at hmem
       dsimp only [sfEmbed4a, Rsave] at hmem ⊢; fperm hmem,
    fun H' ext' head' P' Δ' k' m' S hcl hSsh hle hm' => ?_⟩
  have hhdLive' : LkLiveObjAtH H' head' := sfAssemblyInvH_headPin_live hm'
  have hchSh := liveVLCtxChainWfCastB_mono_on hle hcl (hshEq ▸ hSsh) hch
  rcases hm' with ⟨fvSt', R', hu', hw', hp'⟩
  rcases hu' with ⟨dyn', cs', R_pin', ngPfx', ngIdx', pfxNm', a1, a2, a3, a4, a5, a6, a7, a8, a9,
    a10, afl, _, _, _, hLc', hLu', hlp', hng', hmem'⟩
  have hhdEq' : head' = dyn'.head := by
    obtain ⟨R0, hR0⟩ := hp' head' rfl
    exact Option.some.inj ((loadVal_cell64 hR0).symm.trans
      (loadVal_cell64 (by unfold lkTypeCheckerMem lkLocalCtxMem at hmem'; fperm hmem')))
  let Rsave' : Mem 64 → Prop :=
    LkTwoZoneExtInv cfg.base.rt H' LkPersistMap.empty (allocMapUnion cs'.bufLive ext') ⋆
    cell64 cfg.base.tc cfg.base.st ⋆ cell64 (cfg.base.tc + 8#64 + 16#64) cfg.base.pool ⋆
    cell (t := i32) (cfg.base.tc + 32#64) cfg.base.defSafety ⋆
    cell (t := i32) (cfg.base.tc + 36#64) dyn'.er ⋆ cell64 (cfg.base.tc + 40#64) dyn'.lpP ⋆
    cell64 (cfg.base.tc + 48#64) dyn'.recD ⋆ cell64 (cfg.base.tc + 56#64) dyn'.maxRecD ⋆
    cell64 (cfg.base.tc + 64#64) dyn'.fl ⋆
    lkKernelDiagMem (cfg.base.tc + 72#64) dyn'.err dyn'.pad dyn'.d1 dyn'.d2 dyn'.dn ⋆
    cell64 (cfg.base.tc + 104#64) cfg.base.hooks ⋆ cell64 (cfg.base.tc + 112#64) cfg.base.natMax ⋆
    cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
    cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
    lkNameGenMem (cfg.base.st + 24#64) ngPfx' ngIdx' ⋆ cs'.mem cfg.base.st ⋆
    cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
    lkEnvLiveMemVerCov H' cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
    SfUnifiedHooksMem cfg Ψ ⋆ (P' ⋆ Fr.1.mem)
  refine ⟨hhdLive', dyn'.numIdx, Rsave',
    by rw [hhdEq']; unfold lkTypeCheckerMem lkLocalCtxMem at hmem'; rw [h16] at hmem'
       dsimp only [sfEmbed4a, sfFrUpd4a, Rsave'] at hmem' ⊢; fperm hmem',
    fun m'' hm'' =>
      ⟨fvSt', R', ⟨{ dyn' with head := dyn.head, numIdx := dyn.numIdx }, cs', R_pin', ngPfx',
        ngIdx', pfxNm', a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, afl, hLc' Δ dyn.head hchSh, hndV,
        hchSh, hLc', hLu', hlp', hng',
        by rw [hshEq] at hm''; unfold lkTypeCheckerMem lkLocalCtxMem; rw [h16]
           dsimp only [sfEmbed4a, sfFrUpd4a, Rsave'] at hm'' ⊢; fperm hm''⟩, hw',
       fun h hh => by injection hh with e; subst e; exact ⟨_, by fperm hm''⟩⟩⟩

public section

/-- Direct construction of `SF-D4a`'s `TcInferCastBLowerExt` on `SfFrame4a` + `SfAssemblyInvH4a`
+ `sfAssemblyExtEnv Ψ Γalg` (**`30/44`** fields discharged directly from compiled C0 +
`SfUnifiedTcBodyAt` + `TcLowerCicInvH`, including `inv_lctx_save` and `envFind_ok`, with
`invH_frUpd_sep` literally `sfAssemblyInvH_sep_P`!). -/
def sfAssembly_inferLowerExt_of_compiled {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv) (Γalg : Env)
    (hcic : TcLowerCicInvH SfAssemblyFrame InBound bud env oc lkenv v okV
      cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc (SfAssemblyInvH cfg Ψ) cfg.base.M
      (sfAssemblyExtEnv Ψ Γalg))
    (ha : SfAssemblyInferAlgExt cfg Ψ Γalg) :
    TcInferCastBLowerExt SfFrame4a InBound bud env oc lkenv v
      cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc (SfAssemblyInvH4a cfg Ψ)
      (sfAssemblyExtEnv Ψ Γalg) where
  envP := cfg.base.envP
  extOf := fun Fr => Fr.1.allocs
  headOf := fun Fr => Fr.2
  frUpd := sfFrUpd4a
  invH_frUpd_id := fun {H Fr Δ lps k m} => by
    have hEq : (⟨Fr.1.allocs, emp ⋆ Fr.1.mem⟩ : TcFrame) = Fr.1 := by
      cases Fr.1 with | mk a f => simp [emp_sep]
    unfold SfAssemblyInvH4a sfEmbed4a sfFrUpd4a; rw [hEq]
  invH_frUpd_sep := fun {H Fr ext head P Δ lps k m} => sfAssemblyInvH_sep_P
  invH_frUpd_congr := fun hPQ hm =>
    sfAssemblyInvH_sep_P.mpr (sep_mono_r hPQ (sfAssemblyInvH_sep_P.mp hm))
  invH_wf := fun hm =>
    ⟨sfAssemblyInvH_to_heapWf hm, sfAssemblyInvH_to_noDangling hm, sfAssemblyInvH_headPin_live hm⟩
  invH_frUpd_head_live := fun hm => sfAssemblyInvH_headPin_live hm
  invH_appNumArgs_lt := fun hm he => (sfAssemblyInvH_to_heapAssmWf hm).2.1 _ _ he
  invH_cinfo_levels_wf := fun hm hci => (sfAssemblyInvH_to_heapAssmWf hm).2.2.1 _ _ hci
  invH_lvls_offset_lt := fun hm hls => (sfAssemblyInvH_to_heapAssmWf hm).2.2.2 _ _ hls
  inv_ptrs := fun {H Fr Δ lps k m} ⟨_, _, ⟨dyn, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, hmem⟩, _, _⟩ => by
    unfold lkTypeCheckerMem lkKernelDiagMem at hmem
    exact ⟨⟨_, by fperm hmem⟩, ⟨_, by fperm hmem⟩, ⟨_, by fperm hmem⟩, ⟨_, by fperm hmem⟩,
      ⟨cfg.base.defSafety, _, by fperm hmem⟩, ⟨dyn.err, _, by fperm hmem⟩⟩
  inv_lctx_save := fun hm => sfb_infer_inv_lctx_save4a_i hm
  inc_ok := fun H S Fr Δ lps k o m Q hm hfp ho hQ =>
    hcic.inc_ok H S (sfEmbed4a Fr) Δ lps k o m Q hm hfp ho hQ
  dec_ok := fun H S Fr Δ lps k o m Q hm hfp hds hQ =>
    hcic.dec_drop_ok H S (sfEmbed4a Fr) Δ lps k o m Q hm hfp hds hQ
  setErr_ok := fun H Fr Δ lps k c e1 e2 nm m Q ⟨fvSt, R, hu, hw, hp⟩ h1 h2 h3 hQ =>
    has_st_i (by mem_spec_i lkTcStateClosedSpecs) _ _ _ _
      (sfu_setErr_ext_spec hu hw h1 h2 h3 fun H' m' he' hw' hu' hhd =>
        hQ H' m' he' ⟨fvSt, R, hu', hw', fun h hh => hhd h (hp h hh)⟩)
  tag_ok := fun _ _ _ _ _ _ _ _ _ hm he hQ => sfAssembly_tag4a_i hm he hQ
  ctorGet_ok := fun _ _ _ _ _ _ _ _ _ _ hm he hidx hQ => sfAssembly_ctorGet4a_i hm he hidx hQ
  binderInfo_ok := fun H Fr Δ lps k e eE m Q hm he hbi hQ => by
    apply has_coreBr_i (by mem_spec_i lkTcCoreBridgeSpecs); dsimp only [lkExprBinderInfoSpec]
    have hLH := sfAssemblyInvH_to_liveHeapInv hm
    rcases hbi with ⟨nm, d, b, bi, rfl⟩ | ⟨nm, d, b, bi, rfl⟩
    · rcases he with ⟨np, dp, bp, hc, _, _, _⟩
      rcases hc with ⟨_, hns, ⟨o, ho, htag', _, hpay⟩ | ⟨_, hp, _⟩⟩
      · obtain ⟨R0, hobj⟩ := lkLiveHeapInv_obj_sep hLH ho
        have ht6 : o.hdr.tag = 6#8 := BitVec.eq_of_toNat_eq htag'
        dsimp only [LkHeapObj.atPtr] at hobj; rw [hpay] at hobj
        dsimp only [LkObjPayload.atPtr] at hobj
        have hbiC : ∃ R1, (LeanObjHdr.bytesRep.atPtr e o.hdr ⋆
            cell (t := i8) (e + 40#64) bi.toU8 ⋆ R1) m := by
          have hsp := bytes_append_split (e + 32#64) (scalarToBytes i64 (LkExpr.lam nm d b bi).data)
            [bi.toU8.toNat.toUInt8] 8 (by simp [scalarToBytes_length]; rfl)
            (by simp [scalarToBytes_length]; decide)
          have h32 : e + BitVec.ofNat 64 (8 + [np, dp, bp].length * 8) = e + 32#64 := by rfl
          have h40 : e + 32#64 + BitVec.ofNat 64 8 = e + 40#64 := by rw [BitVec.add_assoc]; rfl
          rw [h32, hsp, h40] at hobj
          have hc1 : bytes (e + 40#64) [bi.toU8.toNat.toUInt8] =
              cell (t := i8) (e + 40#64) bi.toU8 := by
            funext m'; cases bi <;> rfl
          rw [hc1] at hobj; exact ⟨_, by fperm hobj⟩
        obtain ⟨R1, hbiC⟩ := hbiC
        refine ⟨hns, o.hdr, R1, ?_⟩
        rw [ite_eq_left (Or.inl ht6)]
        exact ⟨bi.toU8, hbiC,
          hQ _ m hm (fun _ _ _ _ h => by cases h; rfl) (fun _ _ _ _ h => by cases h)⟩
      · cases hp
    · rcases he with ⟨np, dp, bp, hc, _, _, _⟩
      rcases hc with ⟨_, hns, ⟨o, ho, htag', _, hpay⟩ | ⟨_, hp, _⟩⟩
      · obtain ⟨R0, hobj⟩ := lkLiveHeapInv_obj_sep hLH ho
        have ht7 : o.hdr.tag = 7#8 := BitVec.eq_of_toNat_eq htag'
        dsimp only [LkHeapObj.atPtr] at hobj; rw [hpay] at hobj
        dsimp only [LkObjPayload.atPtr] at hobj
        have hbiC : ∃ R1, (LeanObjHdr.bytesRep.atPtr e o.hdr ⋆
            cell (t := i8) (e + 40#64) bi.toU8 ⋆ R1) m := by
          have hsp := bytes_append_split (e + 32#64)
            (scalarToBytes i64 (LkExpr.forallE nm d b bi).data) [bi.toU8.toNat.toUInt8] 8
            (by simp [scalarToBytes_length]; rfl) (by simp [scalarToBytes_length]; decide)
          have h32 : e + BitVec.ofNat 64 (8 + [np, dp, bp].length * 8) = e + 32#64 := by rfl
          have h40 : e + 32#64 + BitVec.ofNat 64 8 = e + 40#64 := by rw [BitVec.add_assoc]; rfl
          rw [h32, hsp, h40] at hobj
          have hc1 : bytes (e + 40#64) [bi.toU8.toNat.toUInt8] =
              cell (t := i8) (e + 40#64) bi.toU8 := by
            funext m'; cases bi <;> rfl
          rw [hc1] at hobj; exact ⟨_, by fperm hobj⟩
        obtain ⟨R1, hbiC⟩ := hbiC
        refine ⟨hns, o.hdr, R1, ?_⟩
        rw [ite_eq_left (Or.inr ht7)]
        exact ⟨bi.toU8, hbiC,
          hQ _ m hm (fun _ _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h; rfl)⟩
      · cases hp
  hasLooseBvars_ok := fun H Fr Δ lps k e eE m Q hm he hQ =>
    hcic.hasLooseBvars_ok H (sfEmbed4a Fr) Δ lps k e eE m Q hm he fun r m' hm' h0 =>
      hQ r m' hm' fun hr0 =>
        (lkExpr_data_invariant eE (liveExprIn_bvarBounded he)).1.symm.trans (h0 hr0)
  listLen_ok := fun H Fr Δ lps k p m Q hm hxs hQ => by
    apply has_decl_i (by mem_spec_i lkEnvDeclFullSpecs)
    have hLH := sfAssemblyInvH_to_liveHeapInv hm
    have hwf := sfAssemblyInvH_to_heapWf hm
    obtain ⟨n, hch, hlt⟩ : ∃ n, lkListChainAt n p m ∧ n < 2 ^ 64 := by
      rcases hxs with ⟨xs, h1⟩ | ⟨us, h2⟩
      · exact ⟨xs.length, lkListChainAt_of_realizes_d hLH h1,
          liveList_len_lt_2p64_i (Rel := LkName.Realizes H LkPersistMap.empty)
            (fun _ _ _ hA hB => liveNameIn_func hwf hA hB) h1⟩
      · exact ⟨us.length, lkListChainAt_of_realizes_d hLH h2,
          liveList_len_lt_2p64_i (Rel := LkLevel.Realizes H LkPersistMap.empty)
            (fun _ _ _ hA hB => liveLevelIn_func hwf hA hB) h2⟩
    refine ⟨n, hch, hQ (BitVec.ofNat 64 n) m hm
      (fun xs h1 => by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
          lkListChainAt_det_d hch (lkListChainAt_of_realizes_d hLH h1)])
      (fun us h2 => by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
          lkListChainAt_det_d hch (lkListChainAt_of_realizes_d hLH h2)])⟩
  listHead_ok := fun H Fr Δ lps k p m Q hm hxs hQ => by
    apply has_coreBr_i (by mem_spec_i lkTcCoreBridgeSpecs)
    have hLH := sfAssemblyInvH_to_liveHeapInv hm
    have hwf := sfAssemblyInvH_to_heapWf hm
    rcases hxs with ⟨u, us, ⟨hd, tl, hc, hu, _⟩⟩ | ⟨nm, nms, ⟨hd, tl, hc, hnm, _⟩⟩
    · obtain ⟨_, _, _, hfld⟩ := lkLiveHeapInv_ctor_hdr_field hLH hc
      obtain ⟨R0, h0⟩ := hfld 0 (by simp)
      refine ⟨hd, R0, by simpa using h0, hQ hd m hm ?_ ?_⟩
      · intro u' us' ⟨hd', tl', hc', hu', _⟩
        have heq : hd' = hd := by
          obtain ⟨_, _, _, hf'⟩ := lkLiveHeapInv_ctor_hdr_field hLH hc'
          obtain ⟨R', h'⟩ := hf' 0 (by simp)
          exact Option.some.inj ((loadVal_cell64 h').symm.trans (loadVal_cell64 h0))
        exact heq ▸ hu'
      · intro nm' nms' ⟨hd', tl', hc', hnm', _⟩
        have heq : hd' = hd := by
          obtain ⟨_, _, _, hf'⟩ := lkLiveHeapInv_ctor_hdr_field hLH hc'
          obtain ⟨R', h'⟩ := hf' 0 (by simp)
          exact Option.some.inj ((loadVal_cell64 h').symm.trans (loadVal_cell64 h0))
        exact heq ▸ hnm'
    · obtain ⟨_, _, _, hfld⟩ := lkLiveHeapInv_ctor_hdr_field hLH hc
      obtain ⟨R0, h0⟩ := hfld 0 (by simp)
      refine ⟨hd, R0, by simpa using h0, hQ hd m hm ?_ ?_⟩
      · intro u' us' ⟨hd', tl', hc', hu', _⟩
        have heq : hd' = hd := by
          obtain ⟨_, _, _, hf'⟩ := lkLiveHeapInv_ctor_hdr_field hLH hc'
          obtain ⟨R', h'⟩ := hf' 0 (by simp)
          exact Option.some.inj ((loadVal_cell64 h').symm.trans (loadVal_cell64 h0))
        exact heq ▸ hu'
      · intro nm' nms' ⟨hd', tl', hc', hnm', _⟩
        have heq : hd' = hd := by
          obtain ⟨_, _, _, hf'⟩ := lkLiveHeapInv_ctor_hdr_field hLH hc'
          obtain ⟨R', h'⟩ := hf' 0 (by simp)
          exact Option.some.inj ((loadVal_cell64 h').symm.trans (loadVal_cell64 h0))
        exact heq ▸ hnm'
  listTail_ok := fun H Fr Δ lps k p u us m Q hm ⟨hd, tl, hc, _, htl⟩ hQ => by
    apply has_coreBr_i (by mem_spec_i lkTcCoreBridgeSpecs)
    obtain ⟨_, _, _, hfld⟩ := lkLiveHeapInv_ctor_hdr_field (sfAssemblyInvH_to_liveHeapInv hm) hc
    obtain ⟨R1, h1⟩ := hfld 1 (by simp)
    have h16 : p + 8#64 + 8#64 = p + 16#64 := by rw [BitVec.add_assoc]; rfl
    exact ⟨tl, R1, by simpa [h16] using h1, hQ tl m hm htl⟩
  checkLevel_ok := ha.checkLevel_ext_ok
  nameEq_ok := fun H Fr Δ lps k a b na nb m Q hm haN hbN hQ => by
    apply has_envRt_i (by mem_spec_i lkEnvRuntimeSpecs)
    have hLH := sfAssemblyInvH_to_liveHeapInv hm
    have hmpzB : LkHeapMpzBoundWf H := by
      rcases hm with ⟨_, _, ⟨_, _, _, _, _, _, _, _, _, _, _, hmpzB, _⟩, _, _⟩; exact hmpzB
    refine ⟨na, nb, liveNameIn_upNameAt_d hLH hmpzB haN,
      liveNameIn_upNameAt_d hLH hmpzB hbN, hQ (if na = nb then 1#32 else 0#32) m hm fun hne => ?_⟩
    by_cases h : na = nb
    · exact h
    · rw [ite_eq_right h] at hne; exact absurd rfl hne
  envFind_ok := fun H Fr Δ lps k nmP nm m Q hm _ hnm hQ =>
    sfAssemblyCore_lift_ext (sfAssemblyCore_extraCompiledSpecs Ψ).has_envFindRt _ _ _ _
      (sfAssembly_envFindRt_local_ok hm
        (by rcases hm with ⟨_, _, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
              _, _, _, hmem⟩, _, _⟩; exact ⟨_, by fperm hmem⟩) hnm
        fun ci hci => hQ ci H m (LkHeapExt.refl H) hm fun hne =>
          let ⟨cinfo, hlive, _, hfind⟩ := hci hne; ⟨cinfo, hlive, hfind⟩)
  cinfoLparams_ok := fun H Fr Δ lps k ci cinfo m Q hm hci hQ => by
    apply has_decl_i (by mem_spec_i lkEnvDeclFullSpecs)
    have hLH := sfAssemblyInvH_to_liveHeapInv hm
    obtain ⟨_, vp, cv, _, _, hcCi, hcVp, ⟨_, lp, _, hcCv, _, hlp, _⟩⟩ := liveCInfoIn_cval_d hci
    obtain ⟨_, _, _, hfCi⟩ := lkLiveHeapInv_ctor_hdr_field hLH hcCi
    obtain ⟨_, _, _, hfVp⟩ := lkLiveHeapInv_ctor_hdr_field hLH hcVp
    obtain ⟨_, _, _, hfCv⟩ := lkLiveHeapInv_ctor_hdr_field hLH hcCv
    obtain ⟨R1, h1⟩ := hfCi 0 (by simp); obtain ⟨R2, h2⟩ := hfVp 0 (by simp)
    obtain ⟨R3, h3⟩ := hfCv 1 (by simp)
    have h16 : cv + 8#64 + 8#64 = cv + 16#64 := by rw [BitVec.add_assoc]; rfl
    exact ⟨vp, cv, lp, R1, R2, R3, by simpa using h1, by simpa using h2, by simpa [h16] using h3,
      hQ lp m hm hlp⟩
  cinfoType_ok := fun H Fr Δ lps k ci cinfo m Q hm hci hQ => by
    apply has_decl_i (by mem_spec_i lkEnvDeclFullSpecs)
    have hLH := sfAssemblyInvH_to_liveHeapInv hm
    obtain ⟨_, vp, cv, _, _, hcCi, hcVp, ⟨_, _, tp, hcCv, _, _, htp⟩⟩ := liveCInfoIn_cval_d hci
    obtain ⟨_, _, _, hfCi⟩ := lkLiveHeapInv_ctor_hdr_field hLH hcCi
    obtain ⟨_, _, _, hfVp⟩ := lkLiveHeapInv_ctor_hdr_field hLH hcVp
    obtain ⟨_, _, _, hfCv⟩ := lkLiveHeapInv_ctor_hdr_field hLH hcCv
    obtain ⟨R1, h1⟩ := hfCi 0 (by simp); obtain ⟨R2, h2⟩ := hfVp 0 (by simp)
    obtain ⟨R3, h3⟩ := hfCv 2 (by simp)
    have h24 : cv + 8#64 + BitVec.ofNat 64 (8 * 2) = cv + 24#64 := by rw [BitVec.add_assoc]; rfl
    exact ⟨vp, cv, tp, R1, R2, R3, by simpa using h1, by simpa using h2, by simpa [h24] using h3,
      hQ tp m hm htp⟩
  cinfoIsUnsafe_ok := fun H Fr Δ lps k ci cinfo m Q hm hci hQ =>
    has_decl_i (by mem_spec_i lkEnvDeclFullSpecs) _ _ _ _
      (liveHeap_cinfoIsUnsafe_d (sfAssemblyInvH_to_liveHeapInv hm) hci fun r => hQ r m hm)
  cinfoIsDefn_ok := fun H Fr Δ lps k ci cinfo m Q hm hci hQ =>
    has_decl_i (by mem_spec_i lkEnvDeclFullSpecs) _ _ _ _
      (liveHeap_cinfoIsKind_d (sfAssemblyInvH_to_liveHeapInv hm) hci fun r hr =>
        hQ r m hm fun hne => (hr hne).1 rfl)
  cinfoIsInduct_ok := fun H Fr Δ lps k ci cinfo m Q hm hci hQ =>
    has_decl_i (by mem_spec_i lkEnvDeclFullSpecs) _ _ _ _
      (liveHeap_cinfoIsKind_d (sfAssemblyInvH_to_liveHeapInv hm) hci fun r hr =>
        hQ r m hm fun hne => (hr hne).2.1 rfl)
  cinfoVal_ok := fun H Fr Δ lps k ci cinfo m Q hm hci hQ => by
    apply has_decl_i (by mem_spec_i lkEnvDeclFullSpecs)
    obtain ⟨_, vp, hc, hmatch⟩ := liveCInfoIn_tag_d hci
    obtain ⟨_, _, _, hfld⟩ := lkLiveHeapInv_ctor_hdr_field (sfAssemblyInvH_to_liveHeapInv hm) hc
    obtain ⟨R0, h0⟩ := hfld 0 (by simp)
    exact ⟨vp, R0, by simpa using h0, hQ vp m hm
      (fun _ h => by subst h; exact hmatch.2) (fun _ h => by subst h; exact hmatch.2)⟩
  defnValSafety_ok := fun H Fr Δ lps k dv dval m Q hm ⟨_, _, _, _, hc, _⟩ hQ => by
    apply has_decl_i (by mem_spec_i lkEnvDeclFullSpecs)
    obtain ⟨Rs, hs⟩ := liveHeap_ctor_sc_u8_d (sfAssemblyInvH_to_liveHeapInv hm) hc (k := 0)
      (by simp) (by simp)
    exact ⟨_, Rs, by simpa using hs, hQ _ m hm⟩
  indHasProjs_ok := fun H Fr Δ lps k ivP iv m Q hm ⟨_, _, _, _, _, _, _, hc, _⟩ hQ => by
    apply has_decl_i (by mem_spec_i lkEnvDeclFullSpecs)
    obtain ⟨Rs, hs⟩ := liveHeap_ctor_sc_u8_d (sfAssemblyInvH_to_liveHeapInv hm) hc (k := 4)
      (by simp) (by simp)
    refine ⟨_, Rs, by simpa using hs, hQ _ m hm fun hne => ?_⟩
    cases h : iv.hasProjections
    · simp [h] at hne
    · rfl
  indNparams_ok := fun H Fr Δ lps k ivP iv m Q hm ⟨_, _, npp, _, _, _, _, hc, _, hnpp, _⟩ hQ => by
    apply has_decl_i (by mem_spec_i lkEnvDeclFullSpecs)
    refine liveHeap_field_d (idx := 1) (sfAssemblyInvH_to_liveHeapInv hm) hc (by simp) (by decide)
      (hQ npp m hm fun hne => ?_)
    have h1 := UnivTcCicEnvWpBase.liveNatIn_toProjIdx (sfAssemblyInvH_to_heapWf hm) hnpp
    have hsc : isTaggedScalar npp = true := by unfold isTaggedScalar; simp [hne]
    rcases hnpp with (⟨hle, rfl⟩ | ⟨_, o, _, _, _, _, _, ho, _⟩) | ⟨_, _, _, _, hp, _⟩
    · have hlt63 : iv.numParams < 2 ^ 63 := by unfold lkMaxSmallNat at hle; omega
      have hsh : ((BitVec.ofNat 64 iv.numParams <<< 1) ||| 1#64).toNat = iv.numParams * 2 + 1 := by
        have h1' : BitVec.ofNat 64 iv.numParams <<< 1 = BitVec.ofNat 64 (iv.numParams * 2) := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
            Nat.pow_one, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega)]
        rw [h1', BitVec.toNat_or, BitVec.toNat_ofNat, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
        apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_or]
        cases i with
        | zero => simp [Nat.testBit_zero]
        | succ j =>
          rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ,
            show (iv.numParams * 2) / 2 = iv.numParams by omega, show (1 : Nat) / 2 = 0 from rfl,
            show (iv.numParams * 2 + 1) / 2 = iv.numParams by omega,
            Nat.zero_testBit, Bool.or_false]
      change ((BitVec.ofNat 64 iv.numParams <<< 1 ||| 1#64) >>> 1).toNat = iv.numParams
      rw [BitVec.toNat_ushiftRight, hsh, Nat.shiftRight_eq_div_pow, Nat.pow_one]; omega
    · have hns := (sfAssemblyInvH_to_heapWf hm npp o ho).2; rw [hns] at hsc; cases hsc
    · cases hp
  indCtors_ok := fun H Fr Δ lps k ivP iv m Q hm ⟨_, _, _, _, _, cp, _, hc, _, _, _, _, hcp, _⟩ hQ =>
    has_decl_i (by mem_spec_i lkEnvDeclFullSpecs) _ _ _ _
      (liveHeap_field_d (idx := 4) (sfAssemblyInvH_to_liveHeapInv hm) hc (by simp) (by decide)
        (hQ cp m hm hcp))
  toProjIdx_ok := fun H Fr Δ lps k idxNat n m Q hm hn hQ => by
    apply has_st_i (by mem_spec_i lkTcStateClosedSpecs); dsimp only [lkTcToProjIdxSpec]
    refine hQ _ m hm fun hne => ?_
    have hEq := UnivTcCicEnvWpBase.liveNatIn_toProjIdx (sfAssemblyInvH_to_heapWf hm) hn hne
    have hsc : idxNat &&& 1#64 ≠ 0#64 :=
      fun h => by rw [ite_eq_left h] at hne; exact hne rfl
    rw [ite_eq_right hsc] at hEq ⊢
    refine ⟨hEq, ?_⟩
    change (idxNat >>> (1 : Nat)).toNat < 2 ^ 63
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]
    have := idxNat.isLt; omega
  box_ok := fun H Fr Δ lps k i m Q hm hlt hQ =>
    has_envRt_i (by mem_spec_i lkEnvRuntimeSpecs) _ _ _ _
      (tcConcreteInvH_box hlt fun b hb hsc => hQ b m hm hb hsc)
  mkProj_ok := ha.mkProj_ok
  mkSort_ok := ha.mkSort_ok
  levelMkIMax_ok := ha.levelMkIMax_ok
  instLParams_ok := ha.instLParams_ok
  inst1_ok := ha.inst1_ok
  instRev_ok := ha.instRev_ok
  cheapBeta_ok := ha.cheapBeta_ok
  mkCdeclFresh_ok := ha.mkCdeclFresh_ok
  mkLdeclFresh_ok := ha.mkLdeclFresh_ok
  mkPiLam_ok := ha.mkPiLam_ok
  mkPiLet_ok := ha.mkPiLet_ok
  validateFvars_ok := ha.validateFvars_ok
  vecNextCap_ok := fun H Fr Δ lps k cap want m Q hm hQ =>
    has_st_i (by mem_spec_i lkTcStateClosedSpecs) _ _ _ _
      (hQ (lkTcVecNextCap cap want) m hm (lkTcVecNextCap_bounds cap want))
  u64VecAlloc_grow_ok := ha.u64VecAlloc_grow_ok
  u64VecAlloc_fresh_ok := fun H Fr ext head P Δ lps k n m Q hm hn0 hQ => by
    apply has_st_i (by mem_spec_i lkTcStateClosedSpecs)
    refine sfAssembly_u64VecAlloc_raw_d hm fun raw m' h0 h1 => hQ raw m' h0 fun hne => ?_
    obtain ⟨hnle, hANone, capB, hal, h16, hcapAl, h8le, hcapEq, hfit, hm'⟩ := h1 hne
    have hmul : n.toNat * 8 = 8 * n.toNat := Nat.mul_comm _ _
    refine ⟨capB, hnle, hal, h16, hcapAl, hmul ▸ h8le,
      Nat.le_of_eq (hmul ▸ hcapEq), hfit, hANone, ?_⟩
    have hFrEq : sfEmbed4a (sfFrUpd4a Fr (allocMapAdd ext raw n capB) head (region raw capB ⋆ P)) =
        { sfEmbed4a (sfFrUpd4a Fr ext head P) with
          tcFr := ⟨ext.insert raw capB, region raw capB ⋆ (P ⋆ Fr.1.mem)⟩ } := by
      dsimp only [sfEmbed4a, sfFrUpd4a, allocMapAdd]; rw [ite_eq_right hn0]; congr 1; congr 1
      funext m0; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
    unfold SfAssemblyInvH4a; rwa [hFrEq]
  u64VecFree_ok := fun H Fr extBase head P Δ lps k data sz cap capB ptrs m Q hnone hm hQ => by
    apply has_st_i (by mem_spec_i lkTcStateClosedSpecs)
    by_cases hc0 : cap = 0#64
    · subst hc0
      have hd0 : data = 0#64 := by
        obtain ⟨_, _, _, _, _, hvp⟩ := sep_iff.mp (sfAssemblyInvH_sep_P.mp hm)
        obtain ⟨_, _, _, _, hv, _⟩ := sep_iff.mp hvp
        simp only [u64VecMem, ↓reduceIte] at hv; exact hv.1
      dsimp only [lkTcU64VecFreeSpec]; rw [ite_eq_left hd0]
      have hm' : SfAssemblyInvH4a cfg Ψ H (sfFrUpd4a Fr extBase head P) Δ lps k m := by
        have hsp := sfAssemblyInvH_sep_P.mp hm
        obtain ⟨m1, m2, hu, hd, h1, hvp⟩ := sep_iff.mp hsp
        obtain ⟨mV, mP, huV, hdV, hv, hP⟩ := sep_iff.mp hvp
        simp only [u64VecMem, ↓reduceIte] at hv
        have hP2 : P m2 :=
          (congrFun (emp_sep P) m2).mp (sep_iff.mpr ⟨mV, mP, huV, hdV, hv.2.2.2, hP⟩)
        have h1' : SfAssemblyInvH4a cfg Ψ H (sfFrUpd4a Fr extBase head emp) Δ lps k m1 := by
          unfold SfAssemblyInvH4a sfEmbed4a sfFrUpd4a
          dsimp only [sfFrUpd4a, allocMapAdd] at h1 ⊢; exact h1
        exact sfAssemblyInvH_sep_P.mpr (sep_iff.mpr ⟨m1, m2, hu, hd, h1', hP2⟩)
      exact hQ m hm'
    · have ⟨hd0, hcap16⟩ : data ≠ 0#64 ∧ 16 ≤ capB := by
        obtain ⟨_, _, _, _, _, hvp⟩ := sep_iff.mp (sfAssemblyInvH_sep_P.mp hm)
        obtain ⟨_, _, _, _, hv, _⟩ := sep_iff.mp hvp
        simp only [u64VecMem, hc0, ↓reduceIte] at hv; exact ⟨hv.1, hv.2.2.2.2.2.1⟩
      have hmReg : SfAssemblyInvH cfg Ψ H
          { sfEmbed4a (sfFrUpd4a Fr extBase head P) with
            tcFr := ⟨extBase.insert data capB, region data capB ⋆ (P ⋆ Fr.1.mem)⟩ } Δ lps k m := by
        have h1 := sfAssemblyInvH_sep_P.mp hm
        have h2 := sep_mono_r (fun _ hvp =>
          let ⟨m1, m2, hu, hd, hV, hP⟩ := sep_iff.mp hvp
          sep_iff.mpr ⟨m1, m2, hu, hd, u64VecMem_to_region_i hc0 hV, hP⟩) h1
        have h3 := sfAssemblyInvH_sep_P.mpr h2
        have hFrEq : sfEmbed4a (sfFrUpd4a Fr (allocMapAdd extBase data cap capB) head
              (region data capB ⋆ P)) =
            { sfEmbed4a (sfFrUpd4a Fr extBase head P) with
              tcFr := ⟨extBase.insert data capB, region data capB ⋆ (P ⋆ Fr.1.mem)⟩ } := by
          dsimp only [sfEmbed4a, sfFrUpd4a, allocMapAdd]; rw [ite_eq_right hc0]; congr 1; congr 1
          funext m0; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
        rwa [← hFrEq]
      exact sfAssembly_u64VecFree_raw_d hd0 (by omega) (hnone hc0) hmReg hQ
  objVecFree_ok := ha.objVecFree_ok
  getAppNumArgs_ok := fun H Fr Δ lps k e eE m Q hm he hQ => by
    apply has_coreBr_i (by mem_spec_i lkTcCoreBridgeSpecs); dsimp only [lkExprGetAppNumArgsSpec]
    obtain ⟨hd, hdE, args, _, _, heq, hna, _, _, hsp, _, hnaE, _⟩ :=
      lkAppSpineMem_of_liveExpr_d (sfAssemblyInvH_to_liveHeapInv hm) e eE he
    have hlt61 : args.length < 2 ^ 61 := hnaE ▸ (sfAssemblyInvH_to_heapAssmWf hm).2.1 e eE he
    refine ⟨hd, args.length, hsp, hQ (BitVec.ofNat 64 args.length) m hm
      ⟨hdE, args, heq.trans (lkMkAppSpine_eq_lkApps_d hdE args), ?_, hna⟩⟩
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  fillFwd_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hm he heq hlen hn0 hnle hraw0 hrawAl h16
      hcapAl h8le hfit hQ =>
    sfAssembly_fillFwd4a_i hm he heq hlen hn0 hnle hraw0 hrawAl h16 hcapAl h8le hfit hQ

/-- Direct **`8/8`** `SF-D4a` `TcLowerDeepInferCastB` on `SfFrame4a` + `SfAssemblyInvH4a`! -/
theorem sfAssembly_tcLowerDeepInferCastB_of_compiled {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv) (Γalg : Env)
    (hcic : TcLowerCicInvH SfAssemblyFrame InBound bud env oc lkenv v okV
      cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc (SfAssemblyInvH cfg Ψ) cfg.base.M
      (sfAssemblyExtEnv Ψ Γalg))
    (ha : SfAssemblyInferAlgExt cfg Ψ Γalg)
    (hmI : TcInferCastBMeta InBound bud env oc lkenv
      (sfAssembly_inferLowerExt_of_compiled cfg Ψ Γalg hcic ha).domExpr)
    (heP : TcEnvProjCastBMeta InBound bud env oc lkenv) :
    TcLowerDeepInferCastB SfFrame4a InBound bud env oc lkenv v okV
      cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc (SfAssemblyInvH4a cfg Ψ)
      (sfAssemblyExtEnv Ψ Γalg) :=
  tcLowerDeepInferCastB_of_lower (sfAssembly_inferLowerExt_of_compiled cfg Ψ Γalg hcic ha) hmI heP

/-! ## 2. Master **`21/21`** `TcLowerDeepInvH` Assembly (`SF-D4b` + `TcLowerDeepInferCastBPartH`) -/

/-- Master **`21/21`** `UnivTcFullCicCic2.TcLowerDeepInvH` assembly on ONE common
`SfAssemblyInvH` + `sfAssemblyExtEnv Ψ Γalg`, snapping ALL **`13/13`** compiled `SF-D4b`
Whnf/Nat/Proj/Recursor/Quot proofs directly into `SF-C2` alongside any `TcLowerDeepInferCastBPartH`
(ZERO `TrExprCastBSBridge` / `checkRule_to_sfC2` `→ False` assumptions, ZERO `SfCastB13Bridge`,
ZERO `Sf2b1ToSfC2Bridge`, ZERO `Sf2b2ToSfC2Bridge`, ZERO `SfDeepWaveBEdgeGaps`, ZERO `hSortBound`,
ZERO `hRet012` — see `obstruct_sfD4a_checkRule19_to_sfC2` & `obstruct_hSB_sort7_bounded8` for the
exact formal proof of why `SF-D4a`'s `TcLowerDeepInferCastB` above stays pure 19-rule!). -/
theorem sfAssembly_tcLowerDeepInvH_of_compiled {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv) (Γalg : Env)
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hr : WhnfRecCicRulesCastB InBound bud env oc lkenv v)
    (hbeta : BetaOneSoundCastB InBound bud env oc v)
    (hcic : TcLowerCicInvH SfAssemblyFrame InBound bud env oc lkenv v okV
      cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc (SfAssemblyInvH cfg Ψ) cfg.base.M
      (sfAssemblyExtEnv Ψ Γalg))
    (haW : SfAssemblyWhnfAlgExt cfg Ψ Γalg)
    (hInfPart : TcLowerDeepInferCastBPartH SfAssemblyFrame InBound bud env oc lkenv v okV
      cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc (SfAssemblyInvH cfg Ψ)
      (sfAssemblyExtEnv Ψ Γalg)) :
    TcLowerDeepInvH SfAssemblyFrame InBound bud env oc lkenv v okV
      cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc (SfAssemblyInvH cfg Ψ)
      (sfAssemblyExtEnv Ψ Γalg) :=
  tcLowerDeepInvH_of_infer_and_whnfCastB hInfPart hmE hr hbeta
    (sfAssembly_whnfLowerExtH_of_compiled cfg Ψ Γalg hcic haW)

/-- Derived **`21/21`** `TcLowerDeepInvH` where `BetaOneSoundCastB` is discharged automatically
from `WFStd3CastB` + `DefEqsLamInvCastB` + `PiDomEqCastB` via
`betaOneSoundCastB_of_wfStd3CastB_piDom` (`0` `type_uniq`, `0` strong `lam_inv`!). -/
theorem sfAssembly_tcLowerDeepInvH_of_wfStd3_piDom {InBound budSub bud env oc lkenv v okV}
    (hwf : WFStd3CastB InBound budSub bud env oc) :
    ∃ budSubC budC : VBudget,
      (∀ c us, bud.okConst c us → budC.okConst c us) ∧
      (∀ df us, bud.okDefEq df us → budC.okDefEq df us) ∧
      (∀ df us, budSub.okDefEq df us → budSubC.okDefEq df us) ∧
      WFStd3CastB InBound budSubC budC env oc ∧
      ∀ (cfg : SfUnifiedTcCfg InBound budC env oc lkenv v okV) (Ψ : CodeSpecEnv) (Γalg : Env)
        (_hmE : TcCastMeta InBound budC env oc lkenv)
        (_hr : WhnfRecCicRulesCastB InBound budC env oc lkenv v)
        (_hLam : DefEqsLamInvCastB InBound budC env oc)
        (_hPiDom : PiDomEqCastB InBound budC env oc v)
        (_hcic : TcLowerCicInvH SfAssemblyFrame InBound budC env oc lkenv v okV
          cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc (SfAssemblyInvH cfg Ψ) cfg.base.M
          (sfAssemblyExtEnv Ψ Γalg))
        (_haW : SfAssemblyWhnfAlgExt cfg Ψ Γalg)
        (_hInfPart : TcLowerDeepInferCastBPartH SfAssemblyFrame InBound budC env oc lkenv v okV
          cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc (SfAssemblyInvH cfg Ψ)
          (sfAssemblyExtEnv Ψ Γalg)),
        TcLowerDeepInvH SfAssemblyFrame InBound budC env oc lkenv v okV
          cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc (SfAssemblyInvH cfg Ψ)
          (sfAssemblyExtEnv Ψ Γalg) := by
  obtain ⟨budSubC, budC, hC, hD, hDs, hwfC, hbeta⟩ :=
    betaOneSoundCastB_of_wfStd3CastB_piDom (v := v) hwf
  exact ⟨budSubC, budC, hC, hD, hDs, hwfC,
    fun cfg Ψ Γalg hmE hr hLam hPiDom hcic haW hInfPart =>
      sfAssembly_tcLowerDeepInvH_of_compiled cfg Ψ Γalg hmE hr (hbeta hLam hPiDom)
        hcic haW hInfPart⟩

end

/-! ## 3. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 SfFrame4a
#assert_std3 SfAssemblyInvH4a
#assert_std3 sfFrUpd4a
#assert_std3 SfAssemblyInferAlgExt
#assert_std3 sfAssembly_inferLowerExt_of_compiled
#assert_std3 sfAssembly_tcLowerDeepInferCastB_of_compiled
#assert_std3 sfAssembly_tcLowerDeepInvH_of_compiled
#assert_std3 sfAssembly_tcLowerDeepInvH_of_wfStd3_piDom

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpDeep
