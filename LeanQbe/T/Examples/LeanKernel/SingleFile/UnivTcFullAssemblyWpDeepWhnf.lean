/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpCic
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWp
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfCastBWpAll
import LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E Unified `TcLowerDeepInvH` Assembly (`SF-D4a` + `SF-D4b` → `SF-C2`)
(`SingleFile/UnivTcFullAssemblyWpDeep`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) discharge of ALL **`21/21`** fields of
`SF-C2`'s `UnivTcFullCicCic2.TcLowerDeepInvH` directly on ONE common `SfAssemblyInvH` +
`sfAssemblyExtEnv Ψ Γalg` — completely eliminating `SfCastB13Bridge`, `Sf2b1ToSfC2Bridge`,
`Sf2b2ToSfC2Bridge`, `SfDeepWaveBEdgeGaps`, `toLevelEquivHeapDen`, `hSortBound`, and `hRet012`!

1. **19-Rule `TrExprCastB ↔ TrExprS` Bridge & Candid Obstructions**:
   - `tcCheckRuleCastB_forallE_simplified_sort_obstruction`,
     `tcCheckRuleCastB_lam_alpha_obstruction`, `TrExprCastBSBridge`,
     `trExprCastBS_noLetProj_equiv` (`0` assumptions on `.letE`/`.proj`-free terms!),
     `denVCastB_of_denVOfHC`, `denVOfHC_of_denVCastB`, `tcInferPostCastB19_to_sfC2`,
     `tcInferPostCastB_to_19`, `tcInferPreCastB_to_19`, `tcInferPreCastB19_to_sfC2`.
2. **Direct `SF-D4b` (`13/13` Whnf/Nat/Proj/Recursor/Quot) on `SfAssemblyInvH`**:
   - `SfAssemblyWhnfAlgExt`: isolates ONLY the `17` genuinely uncompiled / algebraic / `envFindRt`
     externs while discharging **`41/58` fields (`4` VecBuf + `7` structural `inv_*` + `30` real
     compiled C0 specs + `TcLowerCicInvH` reuse!)** directly from `sfAssemblyExtEnv Ψ Γalg`!
   - `sfAssembly_whnfLowerExtH_of_compiled` & `sfAssembly_tcLowerDeepWhnfPart_of_compiled`
     (`13/13` `TcLowerDeepWhnfCastBPartH`).
3. **Direct `SF-D4a` (`8/8` Infer + `instantiate1`) on `SfAssemblyInvH`**:
   - Embeds `SfFrame4a := TcFrame × BitVec 64` into `SfAssemblyFrame` via `sfEmbed4a` so
     `invH_frUpd_sep` holds literally via `sfAssemblyInvH_sep_P` AND `SF-C2`'s `TcCallee*` lift
     directly to `SF-D4a`'s `TcCallee*19` on the **exact same `SfAssemblyInvH`**!
   - `SfAssemblyInferAlgExt`: isolates ONLY the `15` genuinely uncompiled / `LctxPushOwnedC` /
     `u64VecGrow` / `objVecFree` / algebraic externs while discharging **ALL `29` read-only,
     `u64VecAlloc_fresh`, `u64VecFree`, `fillFwd`, `vecNextCap`, `TcLowerCicInvH`, and `CInfo`
     fields** directly from compiled C0 on `sfAssemblyExtEnv Ψ Γalg`!
   - `sfAssembly_inferLowerExt_of_compiled`, `sfAssembly_tcLowerDeepInferCastB_of_compiled` (`8/8`
     pure `SF-D4a` `TcLowerDeepInferCastB`!), and `sfAssembly_tcLowerDeepInferPart_of_compiled`
     (`8/8` `TcLowerDeepInferCastBPartH`).
4. **Master `21/21` `TcLowerDeepInvH` Assembly**:
   - `sfAssembly_tcLowerDeepInvH_of_compiled` (combining `SF-D4a` + `SF-D4b` via
     `tcLowerDeepInvH_of_infer_and_whnfCastB`, plus `sfAssembly_tcLowerDeepInvH_of_wfStd3_piDom`
     deriving `BetaOneSoundCastB` from `WFStd3CastB + DefEqsLamInvCastB + PiDomEqCastB`!).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpDeepWhnf

open Std.ExtHashMap LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T hiding VEnv
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge (isTaggedScalar_lkBox)
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors (lkStringMemAt bytes_get_cell)
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgReplace
  (lkExprAppNumArgs lkAppSpineMem lkExprGetAppFnSpec lkExprGetAppNumArgsSpec)
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgInstantiate3
  (lkExprLevelsReduced lkExprLevelsDepthLt)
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
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs (lkLocalCtxMem)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpInfer
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpWhnf
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpRecursor
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LiveAccelWp (lkTcStateLiveCertMod)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv (SfTcDyn SfTcCaches)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
  (lkTwoZoneExt_malloc_buf lkTwoZoneExt_to_liveHeapInv)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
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
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
  (lkMkAppSpine_append lkPeelBindersPure lkAppHeadConstNamePure)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
  (allocMapUnion allocMapUnion_insert_right allocMapUnion_erase_right
   lkLiveHeapInv_ctor_hdr_field LkHeapMpzBoundWf nodup_bv64_nonzero_len_lt)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInst (tcConcreteInvH_box)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfCastBWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfCastBWpAll
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpCic
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcFullAssemblyWpDeepWhnf leaked arch imports: {arch.toList}"

local notation "t1" => ([i64] : List Ty)
local notation "t2" => ([i64, i64] : List Ty)
local notation "t3" => ([i64, i64, i64] : List Ty)
local notation "t4" => ([i64, i64, i64, i64] : List Ty)
local notation "t5" => ([i64, i64, i64, i64, i64] : List Ty)

public section

/-! ## 1. Pure 19-Rule `TrExprCastB ↔ TrExprS` Bridge & Candid Obstructions -/

/-- **Candid Formal Obstruction (`tcCheckRuleCastB_forallE_simplified_sort_obstruction`)**:
In unmodified `SF-C2`, `TcCheckRuleCastB.forallE` hardcodes `.sort (.imax u w)`. Because compiled
`lk_level_mk_imax` simplifies `imax 0 0 = 0`, `infer_pi` on `Prop → Prop` returns `.sort .zero`,
which is disjoint from `.sort (.imax u w)` — justifying `SF-D4a`'s `TcCheckRuleCastB19.forallE`. -/
theorem tcCheckRuleCastB_forallE_simplified_sort_obstruction
    {InBound bud env oc lkenv lps v Δ nm A B bi} :
    ¬ TcCheckRuleCastB InBound bud env oc lkenv lps v Δ (.forallE nm A B bi) (.sort .zero) := by
  intro h; cases h

/-- **Candid Formal Obstruction (`tcCheckRuleCastB_lam_alpha_obstruction`)**:
Unmodified `SF-C2`'s `TcCheckRuleCastB.lam` hardcodes the exact binder name `nm` in `.forallE nm`,
so an alpha-equivalent cache hit (`x1 ≠ x2`) refutes `TcCheckRuleCastB`. -/
theorem tcCheckRuleCastB_lam_alpha_obstruction
    {InBound bud env oc lkenv lps v Δ x1 x2 A b B bi} (hne : x1 ≠ x2) :
    ¬ TcCheckRuleCastB InBound bud env oc lkenv lps v Δ (.lam x2 A b bi) (.forallE x1 A B bi) := by
  intro h; cases h; exact hne rfl

/-- **Candid Formal Obstruction (`obstruct_sfD4a_checkRule19_to_sfC2`)**:
Any bridge `∀ lps Δ eE rE, TcCheckRuleCastB19 ... eE rE → TcCheckRuleCastB ... eE rE` is
**LITERALLY UNINHABITABLE (`→ False`)** for ANY `InBound 1` (including both `Sort 0..8` and
`InBound := fun _ => True`!): `∀ P : Prop, P : Prop` inhabits `TcCheckRuleCastB19.forallE` with
simplified `wOut = .zero`, while `tcCheckRuleCastB_forallE_simplified_sort_obstruction` refutes
`TcCheckRuleCastB`! -/
theorem obstruct_sfD4a_checkRule19_to_sfC2 {InBound bud env oc lkenv v}
    (hIB0 : InBound 0) (hIB1 : InBound 1) :
    ¬ (∀ (lps : List LkName) (Δ : VLCtx) (eE rE : LkExpr),
        TcCheckRuleCastB19 InBound bud env oc lkenv lps v Δ eE rE →
        TcCheckRuleCastB InBound bud env oc lkenv lps v Δ eE rE) := by
  intro hBridge
  have h19 : TcCheckRuleCastB19 InBound bud env oc lkenv [] v .empty
      (.forallE .anonymous (.sort .zero) (.bvar 0) .default) (.sort .zero) := by
    have hA : HasTypeCastB InBound bud env oc 0 v [] (.sort .zero) (.sort (.succ .zero)) :=
      IsDefEqCastB.sortDF trivial trivial (fun _ => rfl) (by simpa [VLevel.eval] using hIB1)
    have hB : HasTypeCastB InBound bud env oc 0 v [.sort .zero] (.bvar 0) (.sort .zero) :=
      IsDefEqCastB.bvar
        (by change VLookup [.sort .zero] 0 (VExpr.liftN 1 (.sort .zero)); exact .zero)
    exact TcCheckRuleCastB19.forallE (u := .succ .zero) (w := .zero) (wOut := .zero)
      (u' := .succ .zero) (w' := .zero) (wOut' := .zero)
      (.sort rfl) (.bvar rfl) rfl rfl rfl (fun _ => rfl)
      (by simpa [VLevel.eval] using hIB1) (by simpa [VLevel.eval] using hIB0)
      (by simpa [VLevel.eval] using hIB1) hA hB
  exact tcCheckRuleCastB_forallE_simplified_sort_obstruction (hBridge [] .empty _ _ h19)

/-- **Candid Formal Obstruction (`obstruct_hSB_sort7_bounded8`)**:
On `Sort 0..8` (`InBound := fun k => k ≤ 8`), `∀ lps Δ eE, TcInferPreCastB ... true eE →
LkExprSortBound ... eE` is **LITERALLY UNINHABITABLE (`→ False`)**: `fun x : Sort 7 => x` is
well-typed in `Sort 0..8` (`7 + 1 = 8 ≤ 8`) and non-`.sort`, so it satisfies `TcInferPreCastB`,
yet its `.sort 7` subterm violates `LkExprSortBound` (`7 + 2 = 9 > 8`)! -/
theorem obstruct_hSB_sort7_bounded8 {bud env oc lkenv v} :
    ¬ (∀ (lps : List LkName) (Δ : VLCtx) (eE : LkExpr),
        TcInferPreCastB (fun k => k ≤ 8) bud env oc lkenv lps v Δ true eE →
        LkExprSortBound (fun k => k ≤ 8) lps v eE) := by
  intro hSB
  let l7 : LkLevel := .succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))
  let v7 : VLevel := .succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))
  let eE : LkExpr := .lam .anonymous (.sort l7) (.bvar 0) .default
  have htr : TrExprS env lkenv [] .empty eE (.lam (.sort v7) (.bvar 0)) :=
    .lam (.sort rfl) (.bvar rfl)
  have hT : HasTypeCastB (fun k => k ≤ 8) bud env oc 0 v []
      (.lam (.sort v7) (.bvar 0)) (.forallE (.sort v7) (.sort v7)) :=
    IsDefEqCastB.lamDF (by simp [v7, VLevel.eval])
      (IsDefEqCastB.sortDF trivial trivial (fun _ => rfl) (by simp [v7, VLevel.eval]))
      (IsDefEqCastB.bvar (by change VLookup [.sort v7] 0 (VExpr.liftN 1 (.sort v7)); exact .zero))
  have hPre : TcInferPreCastB (fun k => k ≤ 8) bud env oc lkenv [] v .empty true eE :=
    ⟨(fun h => by cases h), fun _ => ⟨⟨_, _, htr, hT⟩, fun _ _ hst _ => by cases hst⟩⟩
  have hBad := (hSB [] .empty eE hPre).1 v7 rfl
  simp [v7, VLevel.eval] at hBad

/-- Unconditional (`0`-assumption!) `TrExprS ↔ TrExprCastB` + `TrExprCohSub` on all
`.letE`/`.proj`-free expressions (`Sort 0`, `Prop → Prop`, constants, lambdas, apps, lits!). -/
theorem trExprCastBS_noLetProj_equiv {InBound bud env oc lkenv lps v Δ eE e'}
    (hnp : lkExprNoLetProj eE) :
    (TrExprCastB InBound bud env oc lkenv lps v Δ eE e' ↔ TrExprS env lkenv lps Δ eE e') ∧
    TrExprCohSub InBound bud env oc lkenv lps v Δ eE :=
  ⟨trExprCastB_iff_trExprS_of_noLetProj hnp,
   trExprCohSub_of_noProj (lkExprNoLetProj_to_noProj hnp)⟩

end

/-! ### Private Compiled-C0 Lifting & Live-Heap Accessor Helpers -/

local macro "mem_spec_d" tbl:ident : tactic =>
  `(tactic| (dsimp only [$tbl:ident]
             repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))

private theorem lk_mem_l {e : SpecEntry} {s1 s2 : List SpecEntry} (h : e ∈ s1) : e ∈ s1 ++ s2 :=
  List.mem_append_left s2 h

private theorem lk_mem_r {e : SpecEntry} {s1 s2 : List SpecEntry} (h : e ∈ s2) : e ∈ s1 ++ s2 :=
  List.mem_append_right s1 h

private theorem has_st_d {Ψ : CodeSpecEnv} {Γalg : Env} {nm : Sym} {as bs : List Ty}
    {S : Spec as bs} (h : ⟨nm, as, bs, S, false⟩ ∈ lkTcStateClosedSpecs) :
    (sfAssemblyExtEnv Ψ Γalg).Has nm S :=
  lkTcStateFullCert_lift_ext (lk_mem_r h)

private theorem has_coreBr_d {Ψ : CodeSpecEnv} {Γalg : Env} {nm : Sym} {as bs : List Ty}
    {S : Spec as bs} (h : ⟨nm, as, bs, S, false⟩ ∈ lkTcCoreBridgeSpecs) :
    (sfAssemblyExtEnv Ψ Γalg).Has nm S :=
  lkTcStateFullCert_lift_ext (lk_mem_l (lk_mem_l (lk_mem_l (lk_mem_r h))))

private theorem has_envRt_d {Ψ : CodeSpecEnv} {Γalg : Env} {nm : Sym} {as bs : List Ty}
    {S : Spec as bs} (h : ⟨nm, as, bs, S, false⟩ ∈ lkEnvRuntimeSpecs) :
    (sfAssemblyExtEnv Ψ Γalg).Has nm S :=
  lkTcStateFullCert_lift_ext
    (lk_mem_l (lk_mem_l (lk_mem_l (lk_mem_l (lk_mem_l (lk_mem_l (lk_mem_l (lk_mem_l
      (lk_mem_r h)))))))))

private theorem has_decl_d {Ψ : CodeSpecEnv} {Γalg : Env} {nm : Sym} {as bs : List Ty}
    {S : Spec as bs} (h : ⟨nm, as, bs, S, false⟩ ∈ lkEnvDeclFullSpecs) :
    (sfAssemblyExtEnv Ψ Γalg).Has nm S :=
  lkTcStateFullCert_lift_ext
    (lk_mem_l (lk_mem_l (lk_mem_l (lk_mem_l (lk_mem_l (lk_mem_l (lk_mem_l (lk_mem_r h))))))))

private theorem bv64_add_off_d (p : BitVec 64) (a b : Nat) (h : a + b < 2 ^ 64) :
    p + BitVec.ofNat 64 a + BitVec.ofNat 64 b = p + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : a < 2 ^ 64), Nat.mod_eq_of_lt (by omega : b < 2 ^ 64),
    Nat.mod_eq_of_lt h]

private theorem heapReach_trans_root_d {H : LkHeapMap} {r0 e r : BitVec 64}
    (h1 : HeapReach H (fun p => p = r0) e) (h2 : HeapReach H (fun p => p = e) r) :
    HeapReach H (fun p => p = r0) r := by
  induction h2 with
  | root h => subst h; exact h1
  | step _ hed ih => exact TwoZoneReach.step ih hed

public section

theorem liveHeap_ctor_sc_u8_d {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    {p : BitVec 64} {tag : Nat} {objs : List (BitVec 64)} {sc : List UInt8}
    (hinv : LkLiveHeapInv rt H m) (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc)
    {k : Nat} (hk : k < sc.length) (hfit : 8 + objs.length * 8 + sc.length < 2 ^ 64) :
    ∃ R, (cell (t := i8) (p + BitVec.ofNat 64 (8 + objs.length * 8 + k)) sc[k].toBitVec ⋆ R) m := by
  rcases hc with ⟨_, _, ⟨o, ho, _, _, hpay⟩ | ⟨_, hp, _⟩⟩
  · obtain ⟨R0, hobj⟩ := lkLiveHeapInv_obj_sep hinv ho
    dsimp only [LkHeapObj.atPtr] at hobj; rw [hpay] at hobj; dsimp only [LkObjPayload.atPtr] at hobj
    have hbs : (bytes (p + BitVec.ofNat 64 (8 + objs.length * 8)) sc ⋆
        (array64 (p + 8#64) objs ⋆
         region (p + BitVec.ofNat 64 (8 + objs.length * 8 + sc.length))
           (o.cap - (8 + objs.length * 8 + sc.length)) ⋆
         LeanObjHdr.bytesRep.atPtr p o.hdr ⋆ R0)) m := by fperm hobj
    obtain ⟨R, hcell⟩ := bytes_get_cell hk (by omega) hbs
    rw [bv64_add_off_d p (8 + objs.length * 8) k (by omega)] at hcell; exact ⟨R, hcell⟩
  · cases hp

theorem liveHeap_field_d {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    {p : BitVec 64} {tag : Nat} {objs : List (BitVec 64)} {sc : List UInt8} {idx : Nat}
    {Q : Post t1} {X : XPost}
    (hinv : LkLiveHeapInv rt H m) (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc)
    (hi : idx < objs.length) (hfit : 8 + idx * 8 < 2 ^ 64) (hQ : Q (objs[idx]'hi, ()) m) :
    lkFieldGetSpec idx (p, ()) m Q X := by
  obtain ⟨_, _, _, hfld⟩ := lkLiveHeapInv_ctor_hdr_field hinv hc
  obtain ⟨Rf, hf⟩ := hfld idx hi
  have hoff : p + 8#64 + BitVec.ofNat 64 (8 * idx) = p + BitVec.ofNat 64 (8 + idx * 8) := by
    rw [Nat.mul_comm 8 idx]; exact bv64_add_off_d p 8 (idx * 8) hfit
  exact ⟨objs[idx]'hi, Rf, by rwa [← hoff], hQ⟩

private theorem liveNatIn_upNatAt_d {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    {p : BitVec 64} {n : Nat} (hinv : LkLiveHeapInv rt H m) (hmpzB : LkHeapMpzBoundWf H)
    (hn : LiveNatIn H p n) : UpNatAt m p n := by
  unfold UpNatAt
  rcases hn with hden | ⟨_, _, _, _, hpers, _⟩
  · rcases hden with ⟨hle, rfl⟩ |
        ⟨hgt, e, mpAlloc, mpSize, mpD, limbs, limbCap, hHp, _, hpay, hmpD0, hms, hlen0,
          htop, hval⟩
    · rw [ite_eq_left hle]
    · rw [ite_eq_right (by omega)]
      obtain ⟨R, hobj⟩ := lkLiveHeapInv_obj_sep hinv hHp
      have hwfO : p ≠ 0#64 ∧ isTaggedScalar p = false := by
        rcases hinv with ⟨_, hsep⟩
        obtain ⟨_, _, _, _, ⟨_, _, _, _, _, _, hwf, _⟩, _⟩ := sep_iff.mp hsep
        have w := hwf p e hHp; exact ⟨w.1, w.2.1⟩
      have hlimB := hmpzB p e mpAlloc mpSize mpD limbs limbCap hHp hpay
      have hlenLt : limbs.length < 2 ^ 31 := Nat.lt_trans hlimB (by decide)
      have hmsEq : mpSize = BitVec.ofNat 32 limbs.length := BitVec.eq_of_toNat_eq (by
        rw [hms, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
      dsimp only [LkHeapObj.atPtr] at hobj; rw [hpay] at hobj
      dsimp only [LkObjPayload.atPtr] at hobj; rw [ite_eq_right hmpD0] at hobj
      refine ⟨hwfO.1, hwfO.2, limbs, mpD, hlen0, hlenLt, htop, hval,
        ⟨_, by rw [← hmsEq]; fperm hobj⟩, ⟨_, by fperm hobj⟩, fun i hi => ?_⟩
      have ha : (array64 mpD limbs ⋆
          (LeanObjHdr.bytesRep.atPtr p e.hdr ⋆ cell (t := i32) (p + 8#64) mpAlloc ⋆
           cell (t := i32) (p + 12#64) mpSize ⋆ cell64 (p + 16#64) mpD ⋆
           region (p + 24#64) (e.cap - 24) ⋆
           region (mpD + BitVec.ofNat 64 (limbs.length * 8)) (limbCap - limbs.length * 8) ⋆
           R)) m := by fperm hobj
      rw [array64_focus mpD limbs hi, sep_assoc, Nat.mul_comm 8 i] at ha; exact ⟨_, ha⟩
  · cases hpers

private theorem liveStrIn_lkStringMemAt_d {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    {p : BitVec 64} {bs : List UInt8} (hinv : LkLiveHeapInv rt H m)
    (hs : LkStringRealizes H LkPersistMap.empty p bs) : lkStringMemAt p bs m := by
  rcases hs with ⟨_, _, hfit, ⟨e, sz, arrCap, ulen, hHp, _, hpay, rfl⟩ | ⟨_, _, _, _, hp, _⟩⟩
  · obtain ⟨R, hobj⟩ := lkLiveHeapInv_obj_sep hinv hHp
    dsimp only [LkHeapObj.atPtr] at hobj; rw [hpay] at hobj; dsimp only [LkObjPayload.atPtr] at hobj
    have hsp : bytes (p + 32#64) (bs ++ [0]) =
        (bytes (p + 32#64) bs ⋆ bytes (p + 32#64 + BitVec.ofNat 64 bs.length) [0]) := by
      funext m'; apply propext
      have hlen : bs.length + ([0] : List UInt8).length ≤ 2 ^ 64 := by simp; omega
      rw [bytes, List.At_append bs [0] (p + 32#64) hlen]
      constructor
      · intro heq; exact sep_iff.mpr ⟨bs.At (p + 32#64),
          ([0] : List UInt8).At (p + 32#64 + BitVec.ofNat 64 bs.length), heq,
          List.disjoint_At_append bs [0] (p + 32#64) hlen, rfl, rfl⟩
      · intro hsep; obtain ⟨m1, m2, rfl, _, h1, h2⟩ := sep_iff.mp hsep
        have h1' : m1 = bs.At (p + 32#64) := h1.symm
        have h2' : m2 = ([0] : List UInt8).At (p + 32#64 + BitVec.ofNat 64 bs.length) := h2.symm
        subst h1'; subst h2'; rfl
    rw [hsp] at hobj; exact ⟨hfit, _, by fperm hobj⟩
  · cases hp

private theorem liveHeap_ctor_sc_u64_d {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    {p : BitVec 64} {tag : Nat} {objs : List (BitVec 64)} {v : BitVec 64}
    (hinv : LkLiveHeapInv rt H m)
    (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs (scalarToBytes i64 v)) :
    ∃ R, (cell64 (p + BitVec.ofNat 64 (8 + objs.length * 8)) v ⋆ R) m := by
  rcases hc with ⟨_, _, ⟨o, ho, _, _, hpay⟩ | ⟨_, hp, _⟩⟩
  · obtain ⟨R0, hobj⟩ := lkLiveHeapInv_obj_sep hinv ho
    dsimp only [LkHeapObj.atPtr] at hobj; rw [hpay] at hobj; dsimp only [LkObjPayload.atPtr] at hobj
    have hcell : bytes (p + BitVec.ofNat 64 (8 + objs.length * 8)) (scalarToBytes i64 v) =
        cell64 (p + BitVec.ofNat 64 (8 + objs.length * 8)) v := by funext _; rfl
    rw [hcell] at hobj; exact ⟨_, by fperm hobj⟩
  · cases hp

theorem liveNameIn_upNameAt_d {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m) (hmpzB : LkHeapMpzBoundWf H) :
    ∀ {nm : LkName} {p : BitVec 64}, LiveNameIn H p nm → UpNameAt m p nm
  | .anonymous, p, h => h
  | .str pre s, p, ⟨pp, sp, hc, hpre, hs⟩ => by
    obtain ⟨h0, hns, ⟨hdr, R0, hhdr, htag⟩, hfld⟩ := lkLiveHeapInv_ctor_hdr_field hinv hc
    obtain ⟨R1, h1⟩ := hfld 0 (by simp); obtain ⟨R2, h2⟩ := hfld 1 (by simp)
    obtain ⟨Rh, hRh⟩ := liveHeap_ctor_sc_u64_d hinv hc
    have htag1 : hdr.tag = 1#8 := BitVec.eq_of_toNat_eq htag
    have h16 : p + 8#64 + 8#64 = p + 16#64 := by rw [BitVec.add_assoc]; rfl
    exact ⟨h0, hns, ⟨hdr, htag1, R0, hhdr⟩, pp, sp, ⟨R1, by simpa using h1⟩,
      ⟨R2, by simpa [h16] using h2⟩, ⟨Rh, by simpa using hRh⟩,
      liveNameIn_upNameAt_d hinv hmpzB hpre, liveStrIn_lkStringMemAt_d hinv hs⟩
  | .num pre k, p, ⟨pp, kp, hc, hpre, hk⟩ => by
    obtain ⟨h0, hns, ⟨hdr, R0, hhdr, htag⟩, hfld⟩ := lkLiveHeapInv_ctor_hdr_field hinv hc
    obtain ⟨R1, h1⟩ := hfld 0 (by simp); obtain ⟨R2, h2⟩ := hfld 1 (by simp)
    obtain ⟨Rh, hRh⟩ := liveHeap_ctor_sc_u64_d hinv hc
    have htag2 : hdr.tag = 2#8 := BitVec.eq_of_toNat_eq htag
    have h16 : p + 8#64 + 8#64 = p + 16#64 := by rw [BitVec.add_assoc]; rfl
    exact ⟨h0, hns, ⟨hdr, htag2, R0, hhdr⟩, pp, kp, ⟨R1, by simpa using h1⟩,
      ⟨R2, by simpa [h16] using h2⟩, ⟨Rh, by simpa using hRh⟩,
      liveNameIn_upNameAt_d hinv hmpzB hpre, liveNatIn_upNatAt_d hinv hmpzB hk⟩

private theorem lkNatSatValAt_of_liveNat_d {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    {p : BitVec 64} {n : Nat} (hinv : LkLiveHeapInv rt H m) (hn : LiveNatIn H p n)
    (hlt : n < 2 ^ 64 - 1) : lkNatSatValAt p (BitVec.ofNat 64 n) m := by
  intro Q X hQ; dsimp only [lkNatToU64SatSpec]
  rcases hn with (⟨hle, rfl⟩ |
      ⟨hgt, e, mpAlloc, mpSize, mpD, limbs, limbCap, hHp, _, hpay, hmpD0, hms, hlen0,
        htop, hval⟩) | ⟨_, _, _, _, hp, _⟩
  · rw [ite_eq_left (isTaggedScalar_lkBox _)]
    have hEq : lkUnbox (lkBox (BitVec.ofNat 64 n)) = BitVec.ofNat 64 n := by
      unfold lkMaxSmallNat at hle; unfold lkUnbox lkBox; apply BitVec.eq_of_toNat_eq
      have hsh : ((BitVec.ofNat 64 n <<< 1) ||| 1#64).toNat = n * 2 + 1 := by
        have h1 : BitVec.ofNat 64 n <<< 1 = BitVec.ofNat 64 (n * 2) := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.shiftLeft_eq, Nat.pow_one, Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [h1, BitVec.toNat_or, BitVec.toNat_ofNat, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
        apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_or]
        cases i with
        | zero => simp [Nat.testBit_zero]
        | succ j =>
          rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ,
            show (n * 2) / 2 = n by omega, show (1 : Nat) / 2 = 0 from rfl,
            show (n * 2 + 1) / 2 = n by omega, Nat.zero_testBit, Bool.or_false]
      rw [BitVec.toNat_ushiftRight, hsh, Nat.shiftRight_eq_div_pow, Nat.pow_one,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    rw [hEq]; exact hQ
  · obtain ⟨R, hobj⟩ := lkLiveHeapInv_obj_sep hinv hHp
    have hwfO : isTaggedScalar p = false ∧ e.pay.Wf e.hdr e.cap := by
      rcases hinv with ⟨_, hsep⟩
      obtain ⟨_, _, _, _, ⟨_, _, _, _, _, _, hwf, _⟩, _⟩ := sep_iff.mp hsep
      have w := hwf p e hHp; exact ⟨w.2.1, w.2.2.2.2.2.1⟩
    rw [ite_eq_right (by rw [hwfO.1]; decide)]
    refine ⟨e, mpAlloc, mpSize, mpD, limbs, limbCap, R, hpay, hwfO.2, hmpD0, hms, hlen0, htop,
      hobj, ?_⟩
    rw [hval]; unfold lkNatToU64Sat; rw [ite_eq_left (by omega)]; exact hQ
  · cases hp

theorem lkListChainAt_of_realizes_d {α : Type} {rt : BitVec 64} {H : LkHeapMap}
    {m : Mem 64} {R : α → BitVec 64 → Prop} (hinv : LkLiveHeapInv rt H m) :
    ∀ {xs : List α} {p : BitVec 64}, LkListRealizes H LkPersistMap.empty R xs p →
      lkListChainAt xs.length p m
  | [], p, h => by
    dsimp only [LkListRealizes, List.length_nil, lkListChainAt] at h ⊢; subst h; decide
  | _ :: rest, p, ⟨hd, tl, hc, _, htl⟩ => by
    obtain ⟨_, hns, _, hfld⟩ := lkLiveHeapInv_ctor_hdr_field hinv hc
    obtain ⟨R1, h1⟩ := hfld 1 (by simp)
    have h16 : p + 8#64 + 8#64 = p + 16#64 := by rw [BitVec.add_assoc]; rfl
    exact ⟨hns, tl, R1, by simpa [h16] using h1, lkListChainAt_of_realizes_d hinv htl⟩

theorem lkListChainAt_det_d {m : Mem 64} :
    ∀ {n1 n2 : Nat} {p : BitVec 64}, lkListChainAt n1 p m → lkListChainAt n2 p m → n1 = n2
  | 0, 0, _, _, _ => rfl
  | 0, _ + 1, _, h1, h2 => by
    dsimp only [lkListChainAt] at h1 h2; rw [h1] at h2; exact absurd h2.1 (by decide)
  | _ + 1, 0, _, h1, h2 => by
    dsimp only [lkListChainAt] at h1 h2; rw [h2] at h1; exact absurd h1.1 (by decide)
  | _ + 1, _ + 1, _, ⟨_, tl1, R1, h1, hr1⟩, ⟨_, tl2, R2, h2, hr2⟩ => by
    have htl := upCell64_det ⟨R1, h1⟩ ⟨R2, h2⟩; subst htl
    exact congrArg Nat.succ (lkListChainAt_det_d hr1 hr2)

theorem lkAppSpineMem_of_liveExpr_d {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m) :
    ∀ (e : BitVec 64) (eE : LkExpr), LiveExprIn H e eE →
      ∃ (hd : BitVec 64) (hdE : LkExpr) (args : List LkExpr) (revPtrs : List (BitVec 64))
        (hrevL : revPtrs.length = args.length),
        eE = lkMkAppSpine hdE args ∧ (∀ f a, hdE ≠ .app f a) ∧
        LiveExprIn H hd hdE ∧ HeapReach H (fun p => p = e) hd ∧
        lkAppSpineMem m e hd args.length ∧ lkAppRevArgsMem m e hd revPtrs ∧
        lkExprAppNumArgs eE = args.length ∧
        (∀ (i : Nat) (hi : i < args.length),
          LiveExprIn H (revPtrs[args.length - 1 - i]'(by omega)) args[i] ∧
          HeapReach H (fun p => p = e) (revPtrs[args.length - 1 - i]'(by omega))) := by
  intro e eE; induction eE generalizing e with
  | app fE aE ihf _ =>
    rintro ⟨fp, ap, hc, hf, ha⟩
    obtain ⟨h0, hns, ⟨hdr, Rh, hhdr, htag⟩, hfld⟩ := lkLiveHeapInv_ctor_hdr_field hinv hc
    obtain ⟨Rf, hcf⟩ := hfld 0 (by simp); obtain ⟨Ra, hca⟩ := hfld 1 (by simp)
    have h16 : e + 8#64 + 8#64 = e + 16#64 := by rw [BitVec.add_assoc]; rfl
    have hhdrFn : ∃ hdr' R, hdr'.tag = 5#8 ∧
        (LeanObjHdr.bytesRep.atPtr e hdr' ⋆ cell64 (e + 8#64) fp ⋆ R) m := by
      rcases hc with ⟨_, _, ⟨o, ho, htag', _, hpay⟩ | ⟨_, hp, _⟩⟩
      · obtain ⟨R0, hobj⟩ := lkLiveHeapInv_obj_sep hinv ho
        dsimp only [LkHeapObj.atPtr] at hobj; rw [hpay] at hobj
        dsimp only [LkObjPayload.atPtr] at hobj; rw [array64_cons] at hobj
        exact ⟨o.hdr, _, BitVec.eq_of_toNat_eq htag', by fperm hobj⟩
      · cases hp
    obtain ⟨hd, hdE, args, revP, hrevL, heq, hna, hhd, hrHd, hsp, hrev, hnaE, hrevE⟩ := ihf fp hf
    have hEf : TwoZoneEdge H LkPersistMap.empty e fp :=
      Or.inl ⟨5, [fp, ap], _, hc, List.mem_cons_self⟩
    have hEa : TwoZoneEdge H LkPersistMap.empty e ap :=
      Or.inl ⟨5, [fp, ap], _, hc, List.mem_cons_of_mem _ List.mem_cons_self⟩
    have hLiftR : ∀ q, HeapReach H (fun p => p = fp) q → HeapReach H (fun p => p = e) q :=
      fun _ hq => heapReach_trans_root_d (TwoZoneReach.step (TwoZoneReach.root rfl) hEf) hq
    refine ⟨hd, hdE, args ++ [aE], ap :: revP, by simp [hrevL], ?_, hna, hhd, hLiftR hd hrHd, ?_,
      ⟨fp, Rf, Ra, by simpa using hcf, by simpa [h16] using hca, hrev⟩,
      by simp [lkExprAppNumArgs, hnaE], fun i hi => ?_⟩
    · rw [heq, lkMkAppSpine_append]; rfl
    · rw [List.length_append, List.length_singleton]
      obtain ⟨hdr', Rfn, htag', hRfn⟩ := hhdrFn
      exact ⟨hns, hdr', fp, Rfn, htag', hRfn, hsp⟩
    · simp only [List.length_append, List.length_singleton] at hi ⊢
      by_cases hil : i = args.length
      · subst hil
        have hidx : args.length + 1 - 1 - args.length = 0 := by omega
        simp only [hidx, List.getElem_cons_zero, List.getElem_append_right (Nat.le_refl _),
          Nat.sub_self]
        exact ⟨ha, TwoZoneReach.step (TwoZoneReach.root rfl) hEa⟩
      · have hilt : i < args.length := by omega
        have hidx : args.length + 1 - 1 - i = (args.length - 1 - i) + 1 := by omega
        simp only [hidx, List.getElem_cons_succ, List.getElem_append_left hilt]
        exact ⟨(hrevE i hilt).1, hLiftR _ (hrevE i hilt).2⟩
  | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lam _ _ _ _ | forallE _ _ _ _
  | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
    intro he
    have hct : ∃ tag objs sc, tag ≠ 5 ∧ LkTwoZoneCtor H LkPersistMap.empty e tag objs sc := by
      first
      | (rcases he with ⟨_, hc, _⟩; exact ⟨_, _, _, by decide, hc⟩)
      | (rcases he with ⟨_, _, hc, _⟩; exact ⟨_, _, _, by decide, hc⟩)
      | (rcases he with ⟨_, _, _, hc, _⟩; exact ⟨_, _, _, by decide, hc⟩)
      | (rcases he with ⟨_, _, _, _, hc, _⟩; exact ⟨_, _, _, by decide, hc⟩)
    obtain ⟨tag, objs, sc, ht5, hc⟩ := hct
    obtain ⟨h0, hns, ⟨hdr, Rh, hhdr, htag⟩, _⟩ := lkLiveHeapInv_ctor_hdr_field hinv hc
    refine ⟨e, _, [], [], rfl, rfl, (fun _ _ h => by cases h), he, TwoZoneReach.root rfl,
      ⟨rfl, hns, hdr, Rh, fun h5 => ht5 (by rw [← htag, h5]; rfl), hhdr⟩, rfl, rfl,
      fun _ hi => absurd hi (Nat.not_lt_zero _)⟩

theorem lkMkAppSpine_eq_lkApps_d :
    ∀ (hd : LkExpr) (args : List LkExpr), lkMkAppSpine hd args = lkApps hd args
  | _, [] => rfl
  | hd, a :: rest => lkMkAppSpine_eq_lkApps_d (.app hd a) rest

theorem liveCInfoIn_tag_d {H : LkHeapMap} {ci : BitVec 64} {ciV : LkConstInfo}
    (hci : LiveCInfoIn H ci ciV) :
    ∃ (tag : Nat) (vp : BitVec 64),
      LkTwoZoneCtor H LkPersistMap.empty ci tag [vp] [] ∧
      match ciV with
      | .axInfo _ => tag = 0
      | .defnInfo v => tag = 1 ∧ v.Realizes H LkPersistMap.empty vp
      | .thmInfo _ => tag = 2
      | .opaqueInfo _ => tag = 3
      | .quotInfo _ => tag = 4
      | .inductInfo v => tag = 5 ∧ UnivTcWhnfDeepWpBase.LiveInductValIn H vp v
      | .ctorInfo v => tag = 6 ∧ UnivTcWhnfDeepWpBase.LiveCtorValIn H vp v
      | .recInfo v => tag = 7 ∧ UnivTcWhnfDeepWpBase.LiveRecValIn H vp v := by
  cases ciV with
  | axInfo _ => rcases hci with ⟨vp, hc, _⟩; exact ⟨0, vp, hc, rfl⟩
  | defnInfo v => rcases hci with ⟨vp, hc, hv⟩; exact ⟨1, vp, hc, rfl, hv⟩
  | thmInfo _ => rcases hci with ⟨vp, hc, _⟩; exact ⟨2, vp, hc, rfl⟩
  | opaqueInfo _ => rcases hci with ⟨vp, hc, _⟩; exact ⟨3, vp, hc, rfl⟩
  | quotInfo _ => rcases hci with ⟨vp, hc, _⟩; exact ⟨4, vp, hc, rfl⟩
  | inductInfo v => rcases hci with ⟨vp, hc, hv⟩; exact ⟨5, vp, hc, rfl, hv⟩
  | ctorInfo v => rcases hci with ⟨vp, hc, hv⟩; exact ⟨6, vp, hc, rfl, hv⟩
  | recInfo v => rcases hci with ⟨vp, hc, hv⟩; exact ⟨7, vp, hc, rfl, hv⟩

theorem liveCInfoIn_cval_d {H : LkHeapMap} {ci : BitVec 64} {ciV : LkConstInfo}
    (hci : LiveCInfoIn H ci ciV) :
    ∃ (tag : Nat) (vp cv : BitVec 64) (vobjs : List (BitVec 64)) (vsc : List UInt8),
      LkTwoZoneCtor H LkPersistMap.empty ci tag [vp] [] ∧
      LkTwoZoneCtor H LkPersistMap.empty vp 0 (cv :: vobjs) vsc ∧
      UnivTcWhnfDeepWpBase.LiveCValIn H cv ciV.toConstantVal := by
  cases ciV with
  | axInfo _ => rcases hci with ⟨vp, hc, cv, hv, hcv⟩; exact ⟨0, vp, cv, _, _, hc, hv, hcv⟩
  | defnInfo _ =>
    rcases hci with ⟨vp, hc, cv, _, _, _, hv, hcv, _⟩; exact ⟨1, vp, cv, _, _, hc, hv, hcv⟩
  | thmInfo _ =>
    rcases hci with ⟨vp, hc, cv, _, _, hv, hcv, _⟩; exact ⟨2, vp, cv, _, _, hc, hv, hcv⟩
  | opaqueInfo _ =>
    rcases hci with ⟨vp, hc, cv, _, _, hv, hcv, _⟩; exact ⟨3, vp, cv, _, _, hc, hv, hcv⟩
  | quotInfo _ => rcases hci with ⟨vp, hc, cv, hv, hcv⟩; exact ⟨4, vp, cv, _, _, hc, hv, hcv⟩
  | inductInfo _ =>
    rcases hci with ⟨vp, hc, _, cv, _, _, _, _, _, hv, hcv, _⟩; exact ⟨5, vp, cv, _, _, hc, hv, hcv⟩
  | ctorInfo _ =>
    rcases hci with ⟨vp, hc, cv, _, _, _, _, hv, hcv, _⟩; exact ⟨6, vp, cv, _, _, hc, hv, hcv⟩
  | recInfo _ =>
    rcases hci with ⟨vp, hc, cv, _, _, _, _, _, _, hv, hcv, _⟩; exact ⟨7, vp, cv, _, _, hc, hv, hcv⟩

theorem liveHeap_cinfoIsKind_d {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    {ci : BitVec 64} {ciV : LkConstInfo} {tgt : BitVec 32} {Q : Post [i32]} {X : XPost}
    (hLH : LkLiveHeapInv rt H m) (hci : LiveCInfoIn H ci ciV)
    (hQ : ∀ r, (r ≠ 0#32 →
      (tgt = 1#32 → ∃ dv, ciV = .defnInfo dv) ∧
      (tgt = 5#32 → ∃ iv, ciV = .inductInfo iv) ∧
      (tgt = 6#32 → ∃ cv, ciV = .ctorInfo cv) ∧
      (tgt = 7#32 → ∃ rv, ciV = .recInfo rv)) → Q (r, ()) m) :
    lkCinfoIsKindSpec tgt (ci, ()) m Q X := by
  obtain ⟨tag, vp, hc, hmatch⟩ := liveCInfoIn_tag_d hci
  obtain ⟨_, hns, ⟨hdr, R0, hhdr, htag⟩, _⟩ := lkLiveHeapInv_ctor_hdr_field hLH hc
  dsimp only [lkCinfoIsKindSpec, lkRhIsTagSpec, lkObjTagSpec]
  rw [ite_eq_right (by rw [hns]; decide)]
  refine ⟨hdr, R0, hhdr, hQ _ fun hne => ?_⟩
  have hteq : hdr.tag.setWidth 32 = tgt := by
    by_cases h : (hdr.tag.setWidth 32 == tgt) = true
    · exact beq_iff_eq.mp h
    · simp only [Bool.not_eq_true] at h; rw [h] at hne; exact absurd rfl hne
  have htn : tag = tgt.toNat := by
    rw [← htag, ← hteq, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := hdr.tag.isLt; omega)]
  refine ⟨fun h1 => ?_, fun h5 => ?_, fun h6 => ?_, fun h7 => ?_⟩
  · cases ciV <;> simp only [h1] at hmatch htn
    all_goals first | exact ⟨_, rfl⟩ | (rcases hmatch with rfl; exact absurd htn (by decide)) |
      (rcases hmatch with ⟨rfl, _⟩; exact absurd htn (by decide))
  · cases ciV <;> simp only [h5] at hmatch htn
    all_goals first | exact ⟨_, rfl⟩ | (rcases hmatch with rfl; exact absurd htn (by decide)) |
      (rcases hmatch with ⟨rfl, _⟩; exact absurd htn (by decide))
  · cases ciV <;> simp only [h6] at hmatch htn
    all_goals first | exact ⟨_, rfl⟩ | (rcases hmatch with rfl; exact absurd htn (by decide)) |
      (rcases hmatch with ⟨rfl, _⟩; exact absurd htn (by decide))
  · cases ciV <;> simp only [h7] at hmatch htn
    all_goals first | exact ⟨_, rfl⟩ | (rcases hmatch with rfl; exact absurd htn (by decide)) |
      (rcases hmatch with ⟨rfl, _⟩; exact absurd htn (by decide))

theorem liveHeap_cinfoIsUnsafe_d {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    {ci : BitVec 64} {ciV : LkConstInfo} {Q : Post [i32]} {X : XPost}
    (hLH : LkLiveHeapInv rt H m) (hci : LiveCInfoIn H ci ciV)
    (hQ : ∀ r, Q (r, ()) m) : lkCinfoIsUnsafeSpec (ci, ()) m Q X := by
  have go : ∀ {tag : Nat} {vp : BitVec 64} {vobjs : List (BitVec 64)} {vsc : List UInt8},
      LkTwoZoneCtor H LkPersistMap.empty ci tag [vp] [] →
      LkTwoZoneCtor H LkPersistMap.empty vp 0 vobjs vsc →
      vsc.length ≤ 16 →
      (tag = 0 → vobjs.length = 1 ∧ 0 < vsc.length) →
      (tag = 1 → vobjs.length = 4 ∧ 0 < vsc.length) →
      (tag = 3 → vobjs.length = 3 ∧ 0 < vsc.length) →
      (tag = 5 → vobjs.length = 6 ∧ 1 < vsc.length) →
      (tag = 6 → vobjs.length = 5 ∧ 0 < vsc.length) →
      (tag = 7 → vobjs.length = 7 ∧ 1 < vsc.length) →
      lkCinfoIsUnsafeSpec (ci, ()) m Q X := by
    intro tag vp vobjs vsc hcCi hcVp hscLe h0 h1 h3 h5 h6 h7
    obtain ⟨_, hns, ⟨hdr, R0, hhdr, htag⟩, hfCi⟩ := lkLiveHeapInv_ctor_hdr_field hLH hcCi
    obtain ⟨R1, h1c⟩ := hfCi 0 (by simp)
    refine ⟨hns, hdr, R0, hhdr, ?_⟩
    by_cases ht0 : hdr.tag = 0#8
    · rw [ite_eq_left ht0]
      have ⟨hl, hs⟩ := h0 (by rw [← htag, ht0]; rfl)
      obtain ⟨R2, h2⟩ := liveHeap_ctor_sc_u8_d hLH hcVp (k := 0) hs (by rw [hl]; omega)
      rw [hl] at h2; exact ⟨vp, _, R1, R2, by simpa using h1c, by simpa using h2, hQ _⟩
    · rw [ite_eq_right ht0]; by_cases ht1 : hdr.tag = 1#8
      · rw [ite_eq_left ht1]
        have ⟨hl, hs⟩ := h1 (by rw [← htag, ht1]; rfl)
        obtain ⟨R2, h2⟩ := liveHeap_ctor_sc_u8_d hLH hcVp (k := 0) hs (by rw [hl]; omega)
        rw [hl] at h2; exact ⟨vp, _, R1, R2, by simpa using h1c, by simpa using h2, hQ _⟩
      · rw [ite_eq_right ht1]; by_cases ht3 : hdr.tag = 3#8
        · rw [ite_eq_left ht3]
          have ⟨hl, hs⟩ := h3 (by rw [← htag, ht3]; rfl)
          obtain ⟨R2, h2⟩ := liveHeap_ctor_sc_u8_d hLH hcVp (k := 0) hs (by rw [hl]; omega)
          rw [hl] at h2; exact ⟨vp, _, R1, R2, by simpa using h1c, by simpa using h2, hQ _⟩
        · rw [ite_eq_right ht3]; by_cases ht5 : hdr.tag = 5#8
          · rw [ite_eq_left ht5]
            have ⟨hl, hs⟩ := h5 (by rw [← htag, ht5]; rfl)
            obtain ⟨R2, h2⟩ := liveHeap_ctor_sc_u8_d hLH hcVp (k := 1) hs (by rw [hl]; omega)
            rw [hl] at h2; exact ⟨vp, _, R1, R2, by simpa using h1c, by simpa using h2, hQ _⟩
          · rw [ite_eq_right ht5]; by_cases ht6 : hdr.tag = 6#8
            · rw [ite_eq_left ht6]
              have ⟨hl, hs⟩ := h6 (by rw [← htag, ht6]; rfl)
              obtain ⟨R2, h2⟩ := liveHeap_ctor_sc_u8_d hLH hcVp (k := 0) hs (by rw [hl]; omega)
              rw [hl] at h2; exact ⟨vp, _, R1, R2, by simpa using h1c, by simpa using h2, hQ _⟩
            · rw [ite_eq_right ht6]; by_cases ht7 : hdr.tag = 7#8
              · rw [ite_eq_left ht7]
                have ⟨hl, hs⟩ := h7 (by rw [← htag, ht7]; rfl)
                obtain ⟨R2, h2⟩ := liveHeap_ctor_sc_u8_d hLH hcVp (k := 1) hs (by rw [hl]; omega)
                rw [hl] at h2; exact ⟨vp, _, R1, R2, by simpa using h1c, by simpa using h2, hQ _⟩
              · rw [ite_eq_right ht7]; exact hQ 0#32
  cases ciV with
  | axInfo _ =>
    rcases hci with ⟨vp, hc, _, hv, _⟩
    exact go hc hv (by simp) (fun _ => by simp) (fun h => by cases h) (fun h => by cases h)
      (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
  | defnInfo _ =>
    rcases hci with ⟨vp, hc, _, _, _, _, hv, _⟩
    exact go hc hv (by simp) (fun h => by cases h) (fun _ => by simp) (fun h => by cases h)
      (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
  | thmInfo _ =>
    rcases hci with ⟨vp, hc, _, _, _, hv, _⟩
    exact go hc hv (by simp) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
      (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
  | opaqueInfo _ =>
    rcases hci with ⟨vp, hc, _, _, _, hv, _⟩
    exact go hc hv (by simp) (fun h => by cases h) (fun h => by cases h) (fun _ => by simp)
      (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
  | quotInfo _ =>
    rcases hci with ⟨vp, hc, _, hv, _⟩
    exact go hc hv (by simp) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
      (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
  | inductInfo _ =>
    rcases hci with ⟨vp, hc, _, _, _, _, _, _, _, hv, _⟩
    exact go hc hv (by simp) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
      (fun _ => by simp) (fun h => by cases h) (fun h => by cases h)
  | ctorInfo _ =>
    rcases hci with ⟨vp, hc, _, _, _, _, _, hv, _⟩
    exact go hc hv (by simp) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
      (fun h => by cases h) (fun _ => by simp) (fun h => by cases h)
  | recInfo _ =>
    rcases hci with ⟨vp, hc, _, _, _, _, _, _, _, hv, _⟩
    exact go hc hv (by simp) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
      (fun h => by cases h) (fun h => by cases h) (fun _ => by simp)

private theorem lkBinderPeelAt_of_liveExpr_d {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    (hLH : LkLiveHeapInv rt H m) :
    ∀ (k : Nat) (p : BitVec 64) (e : LkExpr), LiveExprIn H p e →
      ∃ out : Option (BitVec 64), lkBinderPeelAt k p out m ∧
        (out = none ↔ lkPeelBindersPure k e = none) ∧
        ∀ ep, out = some ep → ∃ e', lkPeelBindersPure k e = some e' ∧
          LiveExprIn H ep e' ∧ HeapReach H (fun q => q = p) ep
  | 0, p, e, he =>
    ⟨some p, rfl, by simp [lkPeelBindersPure], fun ep h => by
      injection h with hEq; subst hEq; exact ⟨e, rfl, he, TwoZoneReach.root rfl⟩⟩
  | k + 1, p, e, he => by
    have hnon : ∀ {tag objs sc}, LkTwoZoneCtor H LkPersistMap.empty p tag objs sc →
        tag ≠ 7 → tag ≠ 6 → lkPeelBindersPure (k + 1) e = none →
        ∃ out : Option (BitVec 64), lkBinderPeelAt (k + 1) p out m ∧
          (out = none ↔ lkPeelBindersPure (k + 1) e = none) ∧
          ∀ ep, out = some ep → ∃ e', lkPeelBindersPure (k + 1) e = some e' ∧
            LiveExprIn H ep e' ∧ HeapReach H (fun q => q = p) ep := by
      intro tag objs sc hc h7 h6 hnone
      obtain ⟨h0, hns, ⟨hdr, R0, hhdr, htag⟩, _⟩ := lkLiveHeapInv_ctor_hdr_field hLH hc
      refine ⟨none, ?_, by simp [hnone], fun _ h => by cases h⟩
      dsimp only [lkBinderPeelAt]
      rw [ite_eq_right (fun h => h.elim h0 (by rw [hns]; decide))]
      refine ⟨hdr, R0, hhdr, ?_⟩
      rw [ite_eq_right (fun h => h.elim (fun ha => h7 (by rw [← htag, ha]; rfl))
        (fun hb => h6 (by rw [← htag, hb]; rfl)))]
    cases e with
    | forallE _ _ body _ =>
      rcases he with ⟨np, dp, bp, hc, _, _, hb⟩
      obtain ⟨h0, hns, ⟨hdr, R0, hhdr, htag⟩, hf⟩ := lkLiveHeapInv_ctor_hdr_field hLH hc
      obtain ⟨R2, h2⟩ := hf 2 (by simp)
      obtain ⟨out, hpeel, hnone, hsome⟩ := lkBinderPeelAt_of_liveExpr_d hLH k bp body hb
      have h24 : p + 8#64 + BitVec.ofNat 64 (8 * 2) = p + 24#64 := by rw [BitVec.add_assoc]; rfl
      have hEdge : TwoZoneEdge H LkPersistMap.empty p bp :=
        Or.inl ⟨7, [np, dp, bp], _, hc,
          List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
      refine ⟨out, ?_, hnone, fun ep h =>
        let ⟨e', hpure, hep, hr⟩ := hsome ep h
        ⟨e', hpure, hep,
          heapReach_trans_root_d (TwoZoneReach.step (TwoZoneReach.root rfl) hEdge) hr⟩⟩
      dsimp only [lkBinderPeelAt]
      rw [ite_eq_right (fun h => h.elim h0 (by rw [hns]; decide))]
      refine ⟨hdr, R0, hhdr, ?_⟩; rw [ite_eq_left (Or.inl (BitVec.eq_of_toNat_eq htag))]
      exact ⟨bp, R2, by simpa [h24] using h2, hpeel⟩
    | lam _ _ body _ =>
      rcases he with ⟨np, dp, bp, hc, _, _, hb⟩
      obtain ⟨h0, hns, ⟨hdr, R0, hhdr, htag⟩, hf⟩ := lkLiveHeapInv_ctor_hdr_field hLH hc
      obtain ⟨R2, h2⟩ := hf 2 (by simp)
      obtain ⟨out, hpeel, hnone, hsome⟩ := lkBinderPeelAt_of_liveExpr_d hLH k bp body hb
      have h24 : p + 8#64 + BitVec.ofNat 64 (8 * 2) = p + 24#64 := by rw [BitVec.add_assoc]; rfl
      have hEdge : TwoZoneEdge H LkPersistMap.empty p bp :=
        Or.inl ⟨6, [np, dp, bp], _, hc,
          List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
      refine ⟨out, ?_, hnone, fun ep h =>
        let ⟨e', hpure, hep, hr⟩ := hsome ep h
        ⟨e', hpure, hep,
          heapReach_trans_root_d (TwoZoneReach.step (TwoZoneReach.root rfl) hEdge) hr⟩⟩
      dsimp only [lkBinderPeelAt]
      rw [ite_eq_right (fun h => h.elim h0 (by rw [hns]; decide))]
      refine ⟨hdr, R0, hhdr, ?_⟩; rw [ite_eq_left (Or.inr (BitVec.eq_of_toNat_eq htag))]
      exact ⟨bp, R2, by simpa [h24] using h2, hpeel⟩
    | bvar _ => rcases he with ⟨_, hc, _⟩; exact hnon hc (by decide) (by decide) rfl
    | fvar _ => rcases he with ⟨_, hc, _⟩; exact hnon hc (by decide) (by decide) rfl
    | mvar _ => rcases he with ⟨_, hc, _⟩; exact hnon hc (by decide) (by decide) rfl
    | sort _ => rcases he with ⟨_, hc, _⟩; exact hnon hc (by decide) (by decide) rfl
    | const _ _ => rcases he with ⟨_, _, hc, _⟩; exact hnon hc (by decide) (by decide) rfl
    | app _ _ => rcases he with ⟨_, _, hc, _⟩; exact hnon hc (by decide) (by decide) rfl
    | letE _ _ _ _ _ =>
      rcases he with ⟨_, _, _, _, hc, _⟩; exact hnon hc (by decide) (by decide) rfl
    | lit _ => rcases he with ⟨_, hc, _⟩; exact hnon hc (by decide) (by decide) rfl
    | mdata _ _ => rcases he with ⟨_, _, hc, _⟩; exact hnon hc (by decide) (by decide) rfl
    | proj _ _ _ => rcases he with ⟨_, _, _, hc, _⟩; exact hnon hc (by decide) (by decide) rfl

private theorem lkAppHeadConstAt_of_liveExpr_d {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    (hLH : LkLiveHeapInv rt H m) :
    ∀ (p : BitVec 64) (e : LkExpr), LiveExprIn H p e →
      ∃ (k : Nat) (out : BitVec 64), lkAppHeadConstAt k p out m ∧
        LiveNameIn H out (lkAppHeadConstNamePure e) ∧
        (isTaggedScalar out = true ∨ HeapReach H (fun q => q = p) out) := by
  have go : ∀ {dom : BitVec 64} {tag : Nat} {objs : List (BitVec 64)} {sc : List UInt8},
      LkTwoZoneCtor H LkPersistMap.empty dom tag objs sc → tag ≠ 5 → tag ≠ 4 →
      ∃ (k : Nat) (out : BitVec 64), lkAppHeadConstAt k dom out m ∧
        LiveNameIn H out .anonymous ∧
        (isTaggedScalar out = true ∨ HeapReach H (fun q => q = dom) out) := by
    intro dom tag objs sc hc h5 h4
    obtain ⟨h0, hns, ⟨hdr, R0, hhdr, htag⟩, _⟩ := lkLiveHeapInv_ctor_hdr_field hLH hc
    refine ⟨0, 1#64, ?_, rfl, Or.inl (by decide)⟩
    dsimp only [lkAppHeadConstAt]
    rw [ite_eq_right (fun h => h.elim h0 (by rw [hns]; decide))]
    refine ⟨hdr, R0, hhdr, fun ha => h5 (by rw [← htag, ha]; rfl), ?_⟩
    rw [ite_eq_right (fun ha => h4 (by rw [← htag, ha]; rfl))]
  intro p e; induction e generalizing p with
  | app f _ ihf _ =>
    rintro ⟨fp, ap, hc, hf, _⟩
    obtain ⟨h0, hns, ⟨hdr, R0, hhdr, htag⟩, hfld⟩ := lkLiveHeapInv_ctor_hdr_field hLH hc
    obtain ⟨R1, h1⟩ := hfld 0 (by simp)
    obtain ⟨k, out, hat, hnm, hsc⟩ := ihf fp hf
    have hEdge : TwoZoneEdge H LkPersistMap.empty p fp :=
      Or.inl ⟨5, [fp, ap], _, hc, List.mem_cons_self⟩
    exact ⟨k + 1, out, ⟨h0, hns, hdr, fp, R0, R1, BitVec.eq_of_toNat_eq htag, hhdr,
      by simpa using h1, hat⟩,
      hnm, hsc.imp id (heapReach_trans_root_d (TwoZoneReach.step (TwoZoneReach.root rfl) hEdge))⟩
  | const nm _ =>
    rintro ⟨nmp, usp, hc, hnm, _, _⟩
    obtain ⟨h0, hns, ⟨hdr, R0, hhdr, htag⟩, hfld⟩ := lkLiveHeapInv_ctor_hdr_field hLH hc
    obtain ⟨R1, h1⟩ := hfld 0 (by simp)
    have htag4 : hdr.tag = 4#8 := BitVec.eq_of_toNat_eq htag
    have hEdge : TwoZoneEdge H LkPersistMap.empty p nmp :=
      Or.inl ⟨4, [nmp, usp], _, hc, List.mem_cons_self⟩
    refine ⟨0, nmp, ?_, hnm, Or.inr (TwoZoneReach.step (TwoZoneReach.root rfl) hEdge)⟩
    dsimp only [lkAppHeadConstAt]
    rw [ite_eq_right (fun h => h.elim h0 (by rw [hns]; decide))]
    refine ⟨hdr, R0, hhdr, by rw [htag4]; decide, ?_⟩
    rw [ite_eq_left htag4]; exact ⟨nmp, R1, by simpa using h1, rfl⟩
  | bvar _ => rintro ⟨_, hc, _⟩; exact go hc (by decide) (by decide)
  | fvar _ => rintro ⟨_, hc, _⟩; exact go hc (by decide) (by decide)
  | mvar _ => rintro ⟨_, hc, _⟩; exact go hc (by decide) (by decide)
  | sort _ => rintro ⟨_, hc, _⟩; exact go hc (by decide) (by decide)
  | lam _ _ _ _ => rintro ⟨_, _, _, hc, _⟩; exact go hc (by decide) (by decide)
  | forallE _ _ _ _ => rintro ⟨_, _, _, hc, _⟩; exact go hc (by decide) (by decide)
  | letE _ _ _ _ _ => rintro ⟨_, _, _, _, hc, _⟩; exact go hc (by decide) (by decide)
  | lit _ => rintro ⟨_, hc, _⟩; exact go hc (by decide) (by decide)
  | mdata _ _ => rintro ⟨_, _, hc, _⟩; exact go hc (by decide) (by decide)
  | proj _ _ _ => rintro ⟨_, _, _, hc, _⟩; exact go hc (by decide) (by decide)

private theorem sfAssembly_setErr_zero_d {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ H Fr Δ lps k c m}
    {Q : Post []} {X : XPost}
    (hm : SfAssemblyInvH cfg Ψ H Fr Δ lps k m)
    (hQ : ∀ m', SfAssemblyInvH cfg Ψ H Fr Δ lps k m' → Q () m') :
    lkTcSetErrSpec (cfg.base.tc, c, 0#64, 0#64, 0#64, ()) m Q X := by
  obtain ⟨fvSt, R, ⟨dyn, cs, R_pin, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hfl, h11, h12,
    h13, h14, h15, hmem⟩, hw, hp⟩ := hm
  have hmOrig : SfAssemblyInvH cfg Ψ H Fr Δ lps k m :=
    ⟨fvSt, R, ⟨dyn, cs, R_pin, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hfl, h11, h12, h13,
      h14, h15, hmem⟩, hw, hp⟩
  refine ⟨dyn.err, dyn.pad, dyn.d1, dyn.d2, dyn.dn, _,
    by unfold lkTypeCheckerMem at hmem; fperm hmem, ?_⟩
  by_cases herr : dyn.err ≠ 0#32
  · rw [ite_eq_left herr]; exact hQ m hmOrig
  · rw [ite_eq_right herr]; intro m1 hm1
    simp only [ne_eq, not_true_eq_false, ↓reduceIte]
    refine hQ m1 ⟨fvSt, R, ⟨{ dyn with err := c }, cs, R_pin, h1, h2, h3, h4, h5, h6, h7, h8, h9,
      h10, hfl, h11, h12, h13, h14, h15, by unfold lkTypeCheckerMem; fperm hm1⟩, hw, fun h hh => ?_⟩
    obtain ⟨R0, hR0⟩ := hp h hh
    have hEq : h = dyn.head :=
      Option.some.inj ((loadVal_cell64 hR0).symm.trans
        (loadVal_cell64 (by unfold lkTypeCheckerMem lkLocalCtxMem at hmem; fperm hmem)))
    rw [hEq]; unfold lkLocalCtxMem at hm1; exact ⟨_, by fperm hm1⟩

@[expose] def sfVecBuf (Fr : SfAssemblyFrame) (data : BitVec 64) (ptrs : List (BitVec 64))
    (Fr1 : SfAssemblyFrame) : Prop :=
  ∃ capB : Nat,
    UnivTcWhnfDeepWpBase.BufTok Fr.tcFr.allocs data capB ptrs ∧
    Fr1.tcFr.allocs = UnivTcWhnfDeepWpBase.bufA Fr.tcFr.allocs data capB ∧
    Fr1.tcFr.mem = UnivTcWhnfDeepWpBase.bufF data capB ptrs Fr.tcFr.mem ∧
    Fr1.headPin = Fr.headPin

private theorem bufA_swap_d (A : AllocMap) (d1 : BitVec 64) (c1 : Nat) (d2 : BitVec 64)
    (c2 : Nat) (h1 : d1 ≠ 0#64)
    (hfresh2 : d2 ≠ 0#64 → (UnivTcWhnfDeepWpBase.bufA A d1 c1) d2 = none) :
    UnivTcWhnfDeepWpBase.bufA (UnivTcWhnfDeepWpBase.bufA A d1 c1) d2 c2 =
      UnivTcWhnfDeepWpBase.bufA (UnivTcWhnfDeepWpBase.bufA A d2 c2) d1 c1 := by
  by_cases h2 : d2 = 0#64
  · simp [UnivTcWhnfDeepWpBase.bufA, h2]
  · have hne : d1 ≠ d2 := fun heq => by
      subst heq; have := hfresh2 h2
      simp [UnivTcWhnfDeepWpBase.bufA, h1, AllocMap.insert] at this
    simp only [UnivTcWhnfDeepWpBase.bufA, h1, h2, ↓reduceIte]
    funext p; by_cases hp1 : p = d1
    · subst hp1; simp [AllocMap.insert, hne]
    · by_cases hp2 : p = d2
      · subst hp2; simp [AllocMap.insert, Ne.symm hne]
      · simp [AllocMap.insert, hp1, hp2]

theorem sfAssembly_u64VecAlloc_raw_d {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ H Fr Δ lps k n m}
    {Q : Post t1} {X : XPost}
    (hm : SfAssemblyInvH cfg Ψ H Fr Δ lps k m)
    (hQ : ∀ raw m',
      (raw = 0#64 → SfAssemblyInvH cfg Ψ H Fr Δ lps k m') →
      (raw ≠ 0#64 → n.toNat ≤ 0x01000000 ∧ Fr.tcFr.allocs raw = none ∧
        ∃ capB : Nat,
          raw.toNat % 16 = 0 ∧ 16 ≤ capB ∧ capB % 16 = 0 ∧ 8 * n.toNat ≤ capB ∧
          capB = allocCap (8 * n.toNat) ∧ raw.toNat + capB < 2 ^ 64 ∧
          SfAssemblyInvH cfg Ψ H
            { Fr with tcFr := ⟨Fr.tcFr.allocs.insert raw capB, region raw capB ⋆ Fr.tcFr.mem⟩ }
            Δ lps k m') → Q (raw, ()) m') :
    lkTcU64VecAllocSpec (cfg.base.rt, 0#64, n, ()) m Q X := by
  dsimp only [lkTcU64VecAllocSpec]
  by_cases hgt : (0x01000000#64 : BitVec 64).ult n = true
  · rw [ite_eq_left hgt]; exact hQ 0#64 m (fun _ => hm) fun h => absurd rfl h
  · rw [ite_eq_right hgt, ite_eq_left rfl]
    have hnle : n.toNat ≤ 0x01000000 := by
      simp only [BitVec.ult, decide_eq_true_eq] at hgt
      have h1 : (0x01000000#64 : BitVec 64).toNat = 0x01000000 := by decide
      omega
    have h8lt : 8 * n.toNat < 2 ^ 64 := by have : 8 * 0x01000000 < 2 ^ 64 := (by decide); omega
    have hshift : n <<< (3 : Nat) = BitVec.ofNat 64 (8 * n.toNat) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      simp only [show (2 : Nat) ^ 3 = 8 from rfl, Nat.mul_comm]
    rw [hshift]
    obtain ⟨fvSt, R, ⟨dyn, cs, R_pin, hdisjA, h1, h2, h3, h4, h5, h6, h7, h8, h9, hfl, h11, h12,
      h13, h14, h15, hmem⟩, hw, hp⟩ := hm
    have hHeadEq : ∀ h, Fr.headPin = some h → h = dyn.head := fun h hh => by
      obtain ⟨R0, hR0⟩ := hp h hh
      exact Option.some.inj ((loadVal_cell64 hR0).symm.trans
        (loadVal_cell64 (by unfold lkTypeCheckerMem lkLocalCtxMem at hmem; fperm hmem)))
    let Rest : Mem 64 → Prop :=
      lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool cfg.base.defSafety
        dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
        cfg.base.hooks cfg.base.natMax ⋆
      cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
      cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆ region (cfg.base.st + 24#64) 16 ⋆
      cs.mem cfg.base.st ⋆
      cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
      lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
      SfUnifiedHooksMem cfg Ψ ⋆ Fr.tcFr.mem
    refine lkTwoZoneExt_malloc_buf (by dsimp only [Rest]; fperm hmem :
        (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty
           (allocMapUnion cs.bufLive Fr.tcFr.allocs) ⋆
         Rest) m) fun raw m' hres => ?_
    rcases hres with ⟨rfl, hm'⟩ |
      ⟨capB, hraw0, hal, hszLe, hcapAc, h16, hcapAl, hfit, hextNone, _, hm'⟩
    · refine hQ 0#64 m' (fun _ => ⟨fvSt, R, ⟨dyn, cs, R_pin, hdisjA, h1, h2, h3, h4, h5, h6, h7, h8,
        h9, hfl, h11, h12, h13, h14, h15, by dsimp only [Rest] at hm'; fperm hm'⟩, hw,
        fun h hh => ?_⟩)
        (fun h => absurd rfl h)
      rw [hHeadEq h hh]; dsimp only [Rest] at hm'; unfold lkTypeCheckerMem lkLocalCtxMem at hm'
      exact ⟨_, by fperm hm'⟩
    · have h8le : 8 * n.toNat ≤ capB := by rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h8lt] at hszLe
      have hcapEq : capB = allocCap (8 * n.toNat) := by
        rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h8lt] at hcapAc
      have hcbNone : cs.bufLive raw = none := by
        unfold allocMapUnion at hextNone; cases h : cs.bufLive raw with
        | none => rfl | some _ => rw [h] at hextNone; cases hextNone
      have hANone : Fr.tcFr.allocs raw = none := by
        unfold allocMapUnion at hextNone; rw [hcbNone] at hextNone; exact hextNone
      have hdisj' : ∀ p, cs.bufLive p = none ∨ (Fr.tcFr.allocs.insert raw capB) p = none :=
        fun p => by
        by_cases hpr : p = raw
        · subst hpr; exact Or.inl hcbNone
        · rw [AllocMap.insert_ne _ hpr]; exact hdisjA p
      rw [← allocMapUnion_insert_right hcbNone] at hm'
      refine hQ raw m' (fun h => absurd h hraw0) fun _ =>
        ⟨hnle, hANone, capB, hal, h16, hcapAl, h8le, hcapEq, hfit,
          ⟨fvSt, R, ⟨dyn, cs, R_pin, hdisj', h1, h2, h3, h4, h5, h6, h7, h8, h9, hfl, h11, h12,
            h13, h14, h15, by dsimp only [Rest] at hm'; fperm hm'⟩, hw, fun h hh => ?_⟩⟩
      rw [hHeadEq h hh]; dsimp only [Rest] at hm'; unfold lkTypeCheckerMem lkLocalCtxMem at hm'
      exact ⟨_, by fperm hm'⟩

theorem sfAssembly_u64VecFree_raw_d {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ H FrBase Δ lps k data capB m}
    {Q : Post []} {X : XPost}
    (hd0 : data ≠ 0#64) (hcapPos : 0 < capB) (hANone : FrBase.tcFr.allocs data = none)
    (hm : SfAssemblyInvH cfg Ψ H
      { FrBase with
        tcFr := ⟨FrBase.tcFr.allocs.insert data capB, region data capB ⋆ FrBase.tcFr.mem⟩ }
      Δ lps k m)
    (hQ : ∀ m', SfAssemblyInvH cfg Ψ H FrBase Δ lps k m' → Q () m') :
    lkTcU64VecFreeSpec (cfg.base.rt, data, ()) m Q X := by
  dsimp only [lkTcU64VecFreeSpec]; rw [ite_eq_right hd0]
  obtain ⟨fvSt, R, ⟨dyn, cs, R_pin, hdisjA, h1, h2, h3, h4, h5, h6, h7, h8, h9, hfl, h11, h12,
    h13, h14, h15, hmem⟩, hw, hp⟩ := hm
  have hHeadEq : ∀ h, FrBase.headPin = some h → h = dyn.head := fun h hh => by
    obtain ⟨R0, hR0⟩ := hp h hh
    exact Option.some.inj ((loadVal_cell64 hR0).symm.trans
      (loadVal_cell64 (by unfold lkTypeCheckerMem lkLocalCtxMem at hmem; fperm hmem)))
  have hcbNone : cs.bufLive data = none := by
    rcases hdisjA data with h | h
    · exact h
    · dsimp only at h; rw [AllocMap.insert_self] at h; cases h
  have hExtD : allocMapUnion cs.bufLive (FrBase.tcFr.allocs.insert data capB) data = some capB := by
    unfold allocMapUnion; rw [hcbNone, AllocMap.insert_self]
  let Rest : Mem 64 → Prop :=
    lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool cfg.base.defSafety
      dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
      cfg.base.hooks cfg.base.natMax ⋆
    cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
    cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆ region (cfg.base.st + 24#64) 16 ⋆
    cs.mem cfg.base.st ⋆
    cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
    lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
    SfUnifiedHooksMem cfg Ψ ⋆ FrBase.tcFr.mem
  refine lkTwoZoneExt_free hd0 hcapPos hExtD (by dsimp only [Rest]; fperm hmem :
      (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty
         (allocMapUnion cs.bufLive (FrBase.tcFr.allocs.insert data capB)) ⋆
       region data capB ⋆ Rest) m) fun m' _ hm' => ?_
  have hErase : (allocMapUnion cs.bufLive (FrBase.tcFr.allocs.insert data capB)).erase data =
      allocMapUnion cs.bufLive FrBase.tcFr.allocs := by
    funext q; unfold AllocMap.erase allocMapUnion AllocMap.insert
    by_cases hq : q = data <;> simp [hq, hcbNone, hANone]
  rw [hErase] at hm'
  have hdisj0 : ∀ p, cs.bufLive p = none ∨ FrBase.tcFr.allocs p = none := fun p => by
    by_cases hpd : p = data
    · subst hpd; exact Or.inl hcbNone
    · simpa [AllocMap.insert_ne _ hpd] using hdisjA p
  refine hQ m' ⟨fvSt, R, ⟨dyn, cs, R_pin, hdisj0, h1, h2, h3, h4, h5, h6, h7, h8, h9, hfl, h11, h12,
    h13, h14, h15, by dsimp only [Rest] at hm'; fperm hm'⟩, hw, fun h hh => ?_⟩
  rw [hHeadEq h hh]; dsimp only [Rest] at hm'; unfold lkTypeCheckerMem lkLocalCtxMem at hm'
  exact ⟨_, by fperm hm'⟩


theorem sfAssembly_u64VecFillFwd_d {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV}
    {Ψ Γalg H Fr Fr1 Δ lps k e eE data n old m}
    {Q : Post t1} (hbuf : sfVecBuf Fr data old Fr1) (hm : SfAssemblyInvH cfg Ψ H Fr1 Δ lps k m)
    (he : LiveExprIn H e eE) (hd0 : data ≠ 0#64) (hold : old.length = n.toNat)
    (hnlt : n.toNat < 2 ^ 61)
    (hsp : ∃ hdE argEs, eE = lkMkAppSpine hdE argEs ∧ argEs.length = n.toNat ∧
      ∀ f a, hdE ≠ .app f a)
    (hQ : ∀ hd m',
      (∃ (hdE : LkExpr) (argEs : List LkExpr) (argPtrs : List (BitVec 64)) (Fr2 : SfAssemblyFrame)
        (hlenE : argEs.length = n.toNat) (hlenP : argPtrs.length = n.toNat),
        eE = lkMkAppSpine hdE argEs ∧ (∀ f a, hdE ≠ .app f a) ∧ LiveExprIn H hd hdE ∧
        HeapReach H (fun p => p = e) hd ∧
        (∀ (i : Nat) (hi : i < n.toNat),
          LiveExprIn H (argPtrs[i]'(hlenP.symm ▸ hi)) (argEs[i]'(hlenE.symm ▸ hi)) ∧
          HeapReach H (fun p => p = e) (argPtrs[i]'(hlenP.symm ▸ hi))) ∧
        sfVecBuf Fr data argPtrs Fr2 ∧ SfAssemblyInvH cfg Ψ H Fr2 Δ lps k m') → Q (hd, ()) m') :
    sfAssemblyExtEnv Ψ Γalg "lk_tc_u64_vec_fill_fwd" t3 t1 (e, data, n, ()) m Q
      (fun _ _ _ _ => False) := by
  apply has_st_d (by mem_spec_d lkTcStateClosedSpecs); dsimp only [lkTcU64VecFillFwdSpec]
  obtain ⟨capB, htok, hA1, hF1, hP1⟩ := hbuf
  have ⟨hANone, h16, h8le, hlt64⟩ := htok hd0
  obtain ⟨fvSt, R, ⟨dyn, cs, R_pin, h1, h2, h3, h4, h5, h6, hcs0, h7, h8, h9, hfl, h11, h12,
    h13, h14, h15, hmem⟩, hw, hp⟩ := hm
  have hHeadEq : ∀ h, Fr.headPin = some h → h = dyn.head := fun h hh => by
    obtain ⟨R0, hR0⟩ := hp h (hP1.symm ▸ hh)
    exact Option.some.inj ((loadVal_cell64 hR0).symm.trans
      (loadVal_cell64 (by unfold lkTypeCheckerMem lkLocalCtxMem at hmem; fperm hmem)))
  rw [hF1] at hmem; simp only [UnivTcWhnfDeepWpBase.bufF, hd0, ↓reduceIte] at hmem
  unfold UnivTcWhnfDeepWpBase.u64VecMem at hmem
  let Rest : Mem 64 → Prop :=
    LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty (allocMapUnion cs.bufLive Fr1.tcFr.allocs) ⋆
    lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool cfg.base.defSafety
      dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
      cfg.base.hooks cfg.base.natMax ⋆
    cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
    cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆ region (cfg.base.st + 24#64) 16 ⋆
    cs.mem cfg.base.st ⋆
    cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
    lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
    SfUnifiedHooksMem cfg Ψ ⋆
    region (data + BitVec.ofNat 64 (8 * old.length)) (capB - 8 * old.length) ⋆ Fr.tcFr.mem
  obtain ⟨mArr, mSp, huS, hdS, hArr, hmSp⟩ := sep_iff.mp (by dsimp only [Rest]; fperm hmem :
    (array64 data old ⋆ Rest) m)
  have hinvSp : LkLiveHeapInv cfg.base.rt H mSp :=
    lkTwoZoneExt_to_liveHeapInv (by dsimp only [Rest] at hmSp; fperm hmSp) hcs0
  obtain ⟨hd, hdE, argEs, revP, hrevL, heq, hna, hhd, hrHd, _, hrev, _, hrevE⟩ :=
    lkAppSpineMem_of_liveExpr_d hinvSp e eE he
  obtain ⟨hdE0, argEs0, heq0, hlen0, hna0⟩ := hsp
  have ⟨_, hargsEq⟩ := UnivTcWhnfDeepWpBase.lkMkAppSpine_inj hna hna0 (heq.symm.trans heq0)
  have hlenE : argEs.length = n.toNat := hargsEq ▸ hlen0
  have hlenP : revP.reverse.length = n.toNat := by simp [hrevL, hlenE]
  refine ⟨hd, revP, old, mSp, Rest, hrevL.trans hlenE, hold, hnlt, hrev, hmSp,
    sep_iff.mpr ⟨mArr, mSp, huS, hdS, hArr, rfl⟩, fun m' hm' => ?_⟩
  have hm1' := sep_mono_r (fun _ hx => by subst hx; exact hmSp) hm'
  have htok2 : UnivTcWhnfDeepWpBase.BufTok Fr.tcFr.allocs data capB revP.reverse :=
    fun _ => ⟨hANone, h16, by rw [hlenP, ← hold]; exact h8le, hlt64⟩
  let Fr2 : SfAssemblyFrame :=
    ⟨⟨UnivTcWhnfDeepWpBase.bufA Fr.tcFr.allocs data capB,
      UnivTcWhnfDeepWpBase.bufF data capB revP.reverse Fr.tcFr.mem⟩, Fr.headPin⟩
  have hLenEq : revP.reverse.length = old.length := hlenP.trans hold.symm
  have hmem2 : (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty
        (allocMapUnion cs.bufLive Fr2.tcFr.allocs) ⋆
      lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool cfg.base.defSafety
        dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
        cfg.base.hooks cfg.base.natMax ⋆
      cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
      cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆ region (cfg.base.st + 24#64) 16 ⋆
      cs.mem cfg.base.st ⋆
      cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
      lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
      SfUnifiedHooksMem cfg Ψ ⋆ Fr2.tcFr.mem) m' := by
    dsimp only [Fr2]; rw [← hA1]; simp only [UnivTcWhnfDeepWpBase.bufF, hd0, ↓reduceIte]
    unfold UnivTcWhnfDeepWpBase.u64VecMem; rw [hLenEq]
    dsimp only [Rest] at hm1'; fperm hm1'
  have h1' : ∀ p, cs.bufLive p = none ∨ Fr2.tcFr.allocs p = none := by
    intro p; dsimp only [Fr2]; rw [← hA1]; exact h1 p
  refine hQ hd m' ⟨hdE, argEs, revP.reverse, Fr2, hlenE, hlenP, heq, hna, hhd, hrHd,
    fun i hi => by
      have hidx : revP.reverse[i]'(hlenP.symm ▸ hi) = revP[argEs.length - 1 - i]'(by omega) := by
        simp only [List.getElem_reverse, hrevL]
      rw [hidx]; exact hrevE i (hlenE.symm ▸ hi),
    ⟨capB, htok2, rfl, rfl, rfl⟩,
    ⟨fvSt, R, ⟨dyn, cs, R_pin, h1', h2, h3, h4, h5, h6, hcs0, h7, h8, h9, hfl, h11, h12,
      h13, h14, h15, hmem2⟩, hw, fun h hh => ?_⟩⟩
  rw [hHeadEq h hh]; unfold lkTypeCheckerMem lkLocalCtxMem at hmem2; exact ⟨_, by fperm hmem2⟩

theorem sfAssembly_u64VecFillRev_d {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV}
    {Ψ Γalg H Fr Fr1 Δ lps k e eE data n old m}
    {Q : Post t1} (hbuf : sfVecBuf Fr data old Fr1) (hm : SfAssemblyInvH cfg Ψ H Fr1 Δ lps k m)
    (he : LiveExprIn H e eE) (hd0 : data ≠ 0#64) (hold : old.length = n.toNat)
    (hnlt : n.toNat < 2 ^ 61)
    (hsp : ∃ hdE argEs, eE = lkMkAppSpine hdE argEs ∧ argEs.length = n.toNat)
    (hQ : ∀ hd m',
      (∃ (hdE : LkExpr) (argEs : List LkExpr) (revPtrs : List (BitVec 64)) (Fr2 : SfAssemblyFrame)
        (hlenE : argEs.length = n.toNat) (hlenP : revPtrs.length = n.toNat),
        eE = lkMkAppSpine hdE argEs ∧ LiveExprIn H hd hdE ∧ HeapReach H (fun p => p = e) hd ∧
        (∀ (i : Nat) (hi : i < n.toNat),
          LiveExprIn H (revPtrs[n.toNat - 1 - i]'(by omega)) (argEs[i]'(hlenE.symm ▸ hi)) ∧
          HeapReach H (fun p => p = e) (revPtrs[n.toNat - 1 - i]'(by omega))) ∧
        sfVecBuf Fr data revPtrs Fr2 ∧ SfAssemblyInvH cfg Ψ H Fr2 Δ lps k m') → Q (hd, ()) m') :
    sfAssemblyExtEnv Ψ Γalg "lk_tc_u64_vec_fill_rev" t3 t1 (e, data, n, ()) m Q
      (fun _ _ _ _ => False) := by
  apply has_st_d (by mem_spec_d lkTcStateClosedSpecs); dsimp only [lkTcU64VecFillRevSpec]
  obtain ⟨capB, htok, hA1, hF1, hP1⟩ := hbuf
  have ⟨hANone, h16, h8le, hlt64⟩ := htok hd0
  obtain ⟨fvSt, R, ⟨dyn, cs, R_pin, h1, h2, h3, h4, h5, h6, hcs0, h7, h8, h9, hfl, h11, h12,
    h13, h14, h15, hmem⟩, hw, hp⟩ := hm
  have hHeadEq : ∀ h, Fr.headPin = some h → h = dyn.head := fun h hh => by
    obtain ⟨R0, hR0⟩ := hp h (hP1.symm ▸ hh)
    exact Option.some.inj ((loadVal_cell64 hR0).symm.trans
      (loadVal_cell64 (by unfold lkTypeCheckerMem lkLocalCtxMem at hmem; fperm hmem)))
  rw [hF1] at hmem; simp only [UnivTcWhnfDeepWpBase.bufF, hd0, ↓reduceIte] at hmem
  unfold UnivTcWhnfDeepWpBase.u64VecMem at hmem
  let Rest : Mem 64 → Prop :=
    LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty (allocMapUnion cs.bufLive Fr1.tcFr.allocs) ⋆
    lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool cfg.base.defSafety
      dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
      cfg.base.hooks cfg.base.natMax ⋆
    cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
    cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆ region (cfg.base.st + 24#64) 16 ⋆
    cs.mem cfg.base.st ⋆
    cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
    lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
    SfUnifiedHooksMem cfg Ψ ⋆
    region (data + BitVec.ofNat 64 (8 * old.length)) (capB - 8 * old.length) ⋆ Fr.tcFr.mem
  obtain ⟨mArr, mSp, huS, hdS, hArr, hmSp⟩ := sep_iff.mp (by dsimp only [Rest]; fperm hmem :
    (array64 data old ⋆ Rest) m)
  have hinvSp : LkLiveHeapInv cfg.base.rt H mSp :=
    lkTwoZoneExt_to_liveHeapInv (by dsimp only [Rest] at hmSp; fperm hmSp) hcs0
  have hpeel : ∀ (k0 : Nat) (p : BitVec 64) (x : LkExpr) (hdE0 : LkExpr) (args0 : List LkExpr)
      (_hlen : args0.length = k0), LiveExprIn H p x → x = lkMkAppSpine hdE0 args0 →
      ∃ (hd : BitVec 64) (revP : List (BitVec 64)) (hrevL : revP.length = k0),
        LiveExprIn H hd hdE0 ∧ HeapReach H (fun q => q = p) hd ∧
        lkAppRevArgsMem mSp p hd revP ∧
        ∀ (i : Nat) (hi : i < k0),
          LiveExprIn H (revP[k0 - 1 - i]'(by omega)) (args0[i]'(by omega)) ∧
          HeapReach H (fun q => q = p) (revP[k0 - 1 - i]'(by omega)) := by
    intro k0; induction k0 with
    | zero =>
      intro p x hdE0 args0 hlen hx heq
      have hnil : args0 = [] := List.eq_nil_of_length_eq_zero hlen; subst hnil; cases heq
      exact ⟨p, [], rfl, hx, TwoZoneReach.root rfl, rfl, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
    | succ k' ih =>
      intro p x hdE0 args0 hlen hx heq
      have hspA : ∃ init last, args0 = init ++ [last] := by
        cases hrev : args0.reverse with
        | nil => have := List.reverse_eq_nil_iff.mp hrev; rw [this] at hlen; cases hlen
        | cons last initR =>
          refine ⟨initR.reverse, last, ?_⟩
          have := congrArg List.reverse hrev
          simpa [List.reverse_cons] using this
      obtain ⟨init, last, rfl⟩ := hspA
      have hinitL : init.length = k' := by simp at hlen; omega
      rw [lkMkAppSpine_append] at heq; dsimp only [lkMkAppSpine] at heq
      subst heq; rcases hx with ⟨fp, ap, hc, hf, ha⟩
      obtain ⟨_, _, _, hfld⟩ := lkLiveHeapInv_ctor_hdr_field hinvSp hc
      obtain ⟨Rf, hcf⟩ := hfld 0 (by simp); obtain ⟨Ra, hca⟩ := hfld 1 (by simp)
      have h16 : p + 8#64 + 8#64 = p + 16#64 := by rw [BitVec.add_assoc]; rfl
      obtain ⟨hd, revP, hrevL, hhd, hrHd, hrev, hrevE⟩ :=
        ih fp (lkMkAppSpine hdE0 init) hdE0 init hinitL hf rfl
      have hEf : TwoZoneEdge H LkPersistMap.empty p fp :=
        Or.inl ⟨5, [fp, ap], _, hc, List.mem_cons_self⟩
      have hEa : TwoZoneEdge H LkPersistMap.empty p ap :=
        Or.inl ⟨5, [fp, ap], _, hc, List.mem_cons_of_mem _ List.mem_cons_self⟩
      have hLiftR : ∀ q, HeapReach H (fun r => r = fp) q → HeapReach H (fun r => r = p) q :=
        fun _ hq => heapReach_trans_root_d (TwoZoneReach.step (TwoZoneReach.root rfl) hEf) hq
      refine ⟨hd, ap :: revP, by simp [hrevL], hhd, hLiftR hd hrHd,
        ⟨fp, Rf, Ra, by simpa using hcf, by simpa [h16] using hca, hrev⟩, fun i hi => ?_⟩
      by_cases hik : i = k'
      · have hidx : k' + 1 - 1 - i = 0 := by omega
        have hge : init.length ≤ i := by omega
        simp only [hidx, List.getElem_cons_zero, List.getElem_append_right hge,
          show i - init.length = 0 by omega]
        exact ⟨ha, TwoZoneReach.step (TwoZoneReach.root rfl) hEa⟩
      · have hilt : i < k' := by omega
        have hidx : k' + 1 - 1 - i = (k' - 1 - i) + 1 := by omega
        simp only [hidx, List.getElem_cons_succ,
          List.getElem_append_left (by omega : i < init.length)]
        exact ⟨(hrevE i hilt).1, hLiftR _ (hrevE i hilt).2⟩
  obtain ⟨hdE, argEs, heq, hlenE⟩ := hsp
  obtain ⟨hd, revP, hrevL, hhd, hrHd, hrev, hrevE⟩ := hpeel n.toNat e eE hdE argEs hlenE he heq
  refine ⟨hd, revP, old, mSp, Rest, hrevL, hold, hnlt, hrev, hmSp,
    sep_iff.mpr ⟨mArr, mSp, huS, hdS, hArr, rfl⟩, fun m' hm' => ?_⟩
  have hm1' := sep_mono_r (fun _ hx => by subst hx; exact hmSp) hm'
  have htok2 : UnivTcWhnfDeepWpBase.BufTok Fr.tcFr.allocs data capB revP :=
    fun _ => ⟨hANone, h16, by rw [hrevL, ← hold]; exact h8le, hlt64⟩
  let Fr2 : SfAssemblyFrame :=
    ⟨⟨UnivTcWhnfDeepWpBase.bufA Fr.tcFr.allocs data capB,
      UnivTcWhnfDeepWpBase.bufF data capB revP Fr.tcFr.mem⟩, Fr.headPin⟩
  have hLenEq : revP.length = old.length := hrevL.trans hold.symm
  have hmem2 : (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty
        (allocMapUnion cs.bufLive Fr2.tcFr.allocs) ⋆
      lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool cfg.base.defSafety
        dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
        cfg.base.hooks cfg.base.natMax ⋆
      cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
      cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆ region (cfg.base.st + 24#64) 16 ⋆
      cs.mem cfg.base.st ⋆
      cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
      lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
      SfUnifiedHooksMem cfg Ψ ⋆ Fr2.tcFr.mem) m' := by
    dsimp only [Fr2]; rw [← hA1]; simp only [UnivTcWhnfDeepWpBase.bufF, hd0, ↓reduceIte]
    unfold UnivTcWhnfDeepWpBase.u64VecMem; rw [hLenEq]
    dsimp only [Rest] at hm1'; fperm hm1'
  have h1' : ∀ p, cs.bufLive p = none ∨ Fr2.tcFr.allocs p = none := by
    intro p; dsimp only [Fr2]; rw [← hA1]; exact h1 p
  refine hQ hd m' ⟨hdE, argEs, revP, Fr2, hlenE, hrevL, heq, hhd, hrHd, hrevE,
    ⟨capB, htok2, rfl, rfl, rfl⟩,
    ⟨fvSt, R, ⟨dyn, cs, R_pin, h1', h2, h3, h4, h5, h6, hcs0, h7, h8, h9, hfl, h11, h12,
      h13, h14, h15, hmem2⟩, hw, fun h hh => ?_⟩⟩
  rw [hHeadEq h hh]; unfold lkTypeCheckerMem lkLocalCtxMem at hmem2; exact ⟨_, by fperm hmem2⟩

theorem sfAssembly_recValMajorInduct_d {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ Γalg H Fr Δ lps k rvP rv m}
    {Q : Post t1} (hm : SfAssemblyInvH cfg Ψ H Fr Δ lps k m)
    (hrv : UnivTcWhnfDeepWpBase.LiveRecValIn H rvP rv)
    (hlt : rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64 - 1)
    (hQ : ∀ nmP, LiveNameIn H nmP (UnivTcWhnfDeepWpBase.lkRecMajorInductName rv) →
      (isTaggedScalar nmP = true ∨ HeapReach H (fun p => p = rvP) nmP) → Q (nmP, ()) m) :
    sfAssemblyExtEnv Ψ Γalg "lk_rec_val_get_major_induct" t1 t1 (rvP, ()) m Q
      (fun _ _ _ _ => False) := by
  apply has_decl_d (by mem_spec_d lkEnvDeclFullSpecs)
  have hLH := sfAssemblyInvH_to_liveHeapInv hm
  rcases hrv with ⟨cvp, ap, npp, nip, nmp, nminp, rp, hc, ⟨cvNm, cvLp, tyP, hcCv, _, _, hty⟩,
    _, hnpp, hnip, hnmp, hnminp, _⟩
  obtain ⟨_, _, _, hfld⟩ := lkLiveHeapInv_ctor_hdr_field hLH hc
  obtain ⟨_, _, _, hfldCv⟩ := lkLiveHeapInv_ctor_hdr_field hLH hcCv
  obtain ⟨Rc, hRc⟩ := hfld 0 (by simp); obtain ⟨R1, h1⟩ := hfld 2 (by simp)
  obtain ⟨R4, h4⟩ := hfld 3 (by simp); obtain ⟨R2, h2⟩ := hfld 4 (by simp)
  obtain ⟨R3, h3⟩ := hfld 5 (by simp); obtain ⟨Rt, hRt⟩ := hfldCv 2 (by simp)
  have o24 : rvP + 8#64 + BitVec.ofNat 64 (8 * 2) = rvP + 24#64 := by rw [BitVec.add_assoc]; rfl
  have o32 : rvP + 8#64 + BitVec.ofNat 64 (8 * 3) = rvP + 32#64 := by rw [BitVec.add_assoc]; rfl
  have o40 : rvP + 8#64 + BitVec.ofNat 64 (8 * 4) = rvP + 40#64 := by rw [BitVec.add_assoc]; rfl
  have o48 : rvP + 8#64 + BitVec.ofNat 64 (8 * 5) = rvP + 48#64 := by rw [BitVec.add_assoc]; rfl
  have oCv24 : cvp + 8#64 + BitVec.ofNat 64 (8 * 2) = cvp + 24#64 := by rw [BitVec.add_assoc]; rfl
  let u1 := BitVec.ofNat 64 rv.numParams; let u2 := BitVec.ofNat 64 rv.numMotives
  let u3 := BitVec.ofNat 64 rv.numMinors; let u4 := BitVec.ofNat 64 rv.numIndices
  have hsum : (u1 + u2 + u3 + u4).toNat =
      rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices := by
    have h12 : (u1 + u2).toNat = rv.numParams + rv.numMotives := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have h123 : (u1 + u2 + u3).toNat = rv.numParams + rv.numMotives + rv.numMinors := by
      rw [BitVec.toNat_add, h12, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_add, h123, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  obtain ⟨peeled, hpeel, hnone, hsome⟩ :=
    lkBinderPeelAt_of_liveExpr_d hLH (u1 + u2 + u3 + u4).toNat tyP rv.toConstantVal.type hty
  have hrTy : HeapReach H (fun p => p = rvP) tyP :=
    TwoZoneReach.step (TwoZoneReach.step (TwoZoneReach.root rfl)
        (Or.inl ⟨0, [cvp, ap, npp, nip, nmp, nminp, rp], _, hc, List.mem_cons_self⟩))
      (Or.inl ⟨0, [cvNm, cvLp, tyP], [], hcCv,
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩)
  refine ⟨npp, nmp, nminp, nip, u1, u2, u3, u4, cvp, tyP, R1, R2, R3, R4, Rc, Rt,
    by simpa [o24] using h1, by simpa [o40] using h2, by simpa [o48] using h3,
    by simpa [o32] using h4, lkNatSatValAt_of_liveNat_d hLH hnpp (by omega),
    lkNatSatValAt_of_liveNat_d hLH hnmp (by omega),
    lkNatSatValAt_of_liveNat_d hLH hnminp (by omega),
    lkNatSatValAt_of_liveNat_d hLH hnip (by omega),
    by simpa using hRc, by simpa [oCv24] using hRt, peeled, hpeel, ?_⟩
  unfold UnivTcWhnfDeepWpBase.lkRecMajorInductName at hQ; dsimp only at hQ; rw [← hsum] at hQ
  cases peeled with
  | none => rw [hnone.mp rfl] at hQ; exact hQ 1#64 rfl (Or.inl (by decide))
  | some ep =>
    dsimp only; obtain ⟨eE, hpure, hep, hrEp⟩ := hsome ep rfl; rw [hpure] at hQ
    have hrEpRv : HeapReach H (fun p => p = rvP) ep := heapReach_trans_root_d hrTy hrEp
    have hnonBind : ∀ {tag objs sc}, LkTwoZoneCtor H LkPersistMap.empty ep tag objs sc →
        tag ≠ 7 → tag ≠ 6 → Q (1#64, ()) m →
        if ep = 0#64 ∨ isTaggedScalar ep = true then Q (1#64, ()) m
        else ∃ (hdr : LeanObjHdr) (Re : Mem 64 → Prop), (LeanObjHdr.bytesRep.atPtr ep hdr ⋆ Re) m ∧
          if hdr.tag = 7#8 ∨ hdr.tag = 6#8 then
            ∃ (dom out : BitVec 64) (k : Nat) (Rd : Mem 64 → Prop),
              (cell64 (ep + 16#64) dom ⋆ Rd) m ∧ lkAppHeadConstAt k dom out m ∧ Q (out, ()) m
          else Q (1#64, ()) m := by
      intro tag objs sc hce h7 h6 hQ1
      obtain ⟨h0, hns, ⟨hdr, Re, hhdr, htag⟩, _⟩ := lkLiveHeapInv_ctor_hdr_field hLH hce
      rw [ite_eq_right (fun h => h.elim h0 (by rw [hns]; decide))]
      refine ⟨hdr, Re, hhdr, ?_⟩
      rw [ite_eq_right (fun h => h.elim (fun h' => h7 (by rw [← htag, h']; rfl))
        (fun h' => h6 (by rw [← htag, h']; rfl)))]; exact hQ1
    cases eE with
    | forallE _ dom _ _ =>
      dsimp only at hQ; rcases hep with ⟨np, dp, bp, hce, _, hdp, _⟩
      obtain ⟨h0, hns, ⟨hdr, Re, hhdr, htag⟩, hfE⟩ := lkLiveHeapInv_ctor_hdr_field hLH hce
      obtain ⟨Rd, hRd⟩ := hfE 1 (by simp)
      obtain ⟨kH, out, hat, hnmOut, hscOrR⟩ := lkAppHeadConstAt_of_liveExpr_d hLH dp dom hdp
      have h16 : ep + 8#64 + 8#64 = ep + 16#64 := by rw [BitVec.add_assoc]; rfl
      have hEdgeD : TwoZoneEdge H LkPersistMap.empty ep dp :=
        Or.inl ⟨7, [np, dp, bp], _, hce, List.mem_cons_of_mem _ List.mem_cons_self⟩
      rw [ite_eq_right (fun h => h.elim h0 (by rw [hns]; decide))]
      refine ⟨hdr, Re, hhdr, ?_⟩; rw [ite_eq_left (Or.inl (BitVec.eq_of_toNat_eq htag))]
      exact ⟨dp, out, kH, Rd, by simpa [h16] using hRd, hat, hQ out hnmOut
        (hscOrR.elim Or.inl fun hr =>
          Or.inr (heapReach_trans_root_d (TwoZoneReach.step hrEpRv hEdgeD) hr))⟩
    | lam _ dom _ _ =>
      dsimp only at hQ; rcases hep with ⟨np, dp, bp, hce, _, hdp, _⟩
      obtain ⟨h0, hns, ⟨hdr, Re, hhdr, htag⟩, hfE⟩ := lkLiveHeapInv_ctor_hdr_field hLH hce
      obtain ⟨Rd, hRd⟩ := hfE 1 (by simp)
      obtain ⟨kH, out, hat, hnmOut, hscOrR⟩ := lkAppHeadConstAt_of_liveExpr_d hLH dp dom hdp
      have h16 : ep + 8#64 + 8#64 = ep + 16#64 := by rw [BitVec.add_assoc]; rfl
      have hEdgeD : TwoZoneEdge H LkPersistMap.empty ep dp :=
        Or.inl ⟨6, [np, dp, bp], _, hce, List.mem_cons_of_mem _ List.mem_cons_self⟩
      rw [ite_eq_right (fun h => h.elim h0 (by rw [hns]; decide))]
      refine ⟨hdr, Re, hhdr, ?_⟩; rw [ite_eq_left (Or.inr (BitVec.eq_of_toNat_eq htag))]
      exact ⟨dp, out, kH, Rd, by simpa [h16] using hRd, hat, hQ out hnmOut
        (hscOrR.elim Or.inl fun hr =>
          Or.inr (heapReach_trans_root_d (TwoZoneReach.step hrEpRv hEdgeD) hr))⟩
    | bvar _ =>
      rcases hep with ⟨_, hce, _⟩
      exact hnonBind hce (by decide) (by decide) (hQ 1#64 rfl (Or.inl (by decide)))
    | fvar _ =>
      rcases hep with ⟨_, hce, _⟩
      exact hnonBind hce (by decide) (by decide) (hQ 1#64 rfl (Or.inl (by decide)))
    | mvar _ =>
      rcases hep with ⟨_, hce, _⟩
      exact hnonBind hce (by decide) (by decide) (hQ 1#64 rfl (Or.inl (by decide)))
    | sort _ =>
      rcases hep with ⟨_, hce, _⟩
      exact hnonBind hce (by decide) (by decide) (hQ 1#64 rfl (Or.inl (by decide)))
    | const _ _ =>
      rcases hep with ⟨_, _, hce, _⟩
      exact hnonBind hce (by decide) (by decide) (hQ 1#64 rfl (Or.inl (by decide)))
    | app _ _ =>
      rcases hep with ⟨_, _, hce, _⟩
      exact hnonBind hce (by decide) (by decide) (hQ 1#64 rfl (Or.inl (by decide)))
    | letE _ _ _ _ _ =>
      rcases hep with ⟨_, _, _, _, hce, _⟩
      exact hnonBind hce (by decide) (by decide) (hQ 1#64 rfl (Or.inl (by decide)))
    | lit _ =>
      rcases hep with ⟨_, hce, _⟩
      exact hnonBind hce (by decide) (by decide) (hQ 1#64 rfl (Or.inl (by decide)))
    | mdata _ _ =>
      rcases hep with ⟨_, _, hce, _⟩
      exact hnonBind hce (by decide) (by decide) (hQ 1#64 rfl (Or.inl (by decide)))
    | proj _ _ _ =>
      rcases hep with ⟨_, _, _, hce, _⟩
      exact hnonBind hce (by decide) (by decide) (hQ 1#64 rfl (Or.inl (by decide)))

/-! ## 2. Direct `SF-D4b` (`13/13` Whnf/Nat/Proj/Recursor/Quot) on `SfAssemblyInvH` -/

/-- Minimal residual algebraic / `envFindRt` externs for `SF-D4b` (`17` fields; ALL `41` other
fields of `WhnfCastBLowerExtH` — `4` `VecBuf`, `7` structural `inv_*`, `9` from `TcLowerCicInvH`,
and `21` direct compiled C0 specs — are discharged directly from `sfAssemblyExtEnv Ψ Γalg`!). -/
structure SfAssemblyWhnfAlgExt {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv) (Γalg : Env) : Prop
    where
  envFindRt_ok : ∀ H S Fr Δ lps k envP nm nmN m (Q : Post t1),
    SfAssemblyInvH cfg Ψ H Fr Δ lps k m → LiveFootprint H S →
    (∃ R4, (cell64 (cfg.base.st + 16#64) envP ⋆ R4) m) → envP ≠ 0#64 → LiveNameIn H nm nmN →
    (∀ ci H' m', BorrowStepH S H H' → SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' →
      (ci ≠ 0#64 → ∃ ciV, LiveCInfoIn H' ci ciV ∧ ciV.name = nmN ∧ lkenv.find? nmN = some ciV) →
      Q (ci, ()) m') →
    sfAssemblyExtEnv Ψ Γalg "lk_env_find_rt" t4 t1 (cfg.base.rt, cfg.base.pool, envP, nm, ()) m Q
      (fun _ _ _ _ => False)
  getRecRuleFor_ok : ∀ H S Fr Δ lps k rvP rv maj majE m (Q : Post t1),
    SfAssemblyInvH cfg Ψ H Fr Δ lps k m → LiveFootprint H S →
    UnivTcWhnfDeepWpBase.LiveRecValIn H rvP rv → LiveExprIn H maj majE →
    (∀ rP H' m', BorrowStepH S H H' → SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' →
      (rP ≠ 0#64 → ∃ rV us args, UnivTcWhnfDeepWpBase.LiveRecRuleIn H' rP rV ∧ rV ∈ rv.rules ∧
        HeapReach H' (fun p => p = rvP) rP ∧ majE = lkMkAppSpine (.const rV.ctor us) args) →
      Q (rP, ()) m') →
    sfAssemblyExtEnv Ψ Γalg "lk_tc_get_rec_rule_for" t3 t1 (cfg.base.tc, rvP, maj, ()) m Q
      (fun _ _ _ _ => False)
  isCtorApp_ok : ∀ H S Fr Δ lps k e eE m (Q : Post [i32]),
    SfAssemblyInvH cfg Ψ H Fr Δ lps k m → LiveFootprint H S → LiveExprIn H e eE →
    (∀ r H' m', BorrowStepH S H H' → SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' → Q (r, ()) m') →
    sfAssemblyExtEnv Ψ Γalg "lk_tc_is_constructor_app" t2 [i32] (cfg.base.tc, e, ()) m Q
      (fun _ _ _ _ => False)
  isQuotName_ok : ∀ H Fr Δ lps k nm nmN m (Q : Post [i32]),
    SfAssemblyInvH cfg Ψ H Fr Δ lps k m → LiveNameIn H nm nmN →
    (∀ r, (r = 1#32 → nmN = lkStrName2 "Quot" "mk") →
      (r = 2#32 → nmN = lkStrName2 "Quot" "lift") →
      (r = 3#32 → nmN = lkStrName2 "Quot" "ind") → Q (r, ()) m) →
    sfAssemblyExtEnv Ψ Γalg "lk_tc_is_quot_name" t1 [i32] (nm, ()) m Q (fun _ _ _ _ => False)
  exprToNatVal_ok : ∀ H Fr Δ lps k e eE m (Q : Post t1),
    SfAssemblyInvH cfg Ψ H Fr Δ lps k m → LiveExprIn H e eE →
    (∀ val, (val ≠ 0#64 → ∃ n : Nat, LiveNatIn H val n ∧
      (isTaggedScalar val = true ∨ HeapReach H (fun p => p = e) val) ∧
      ∀ e', TrExprS env lkenv lps Δ eE e' → e' = trNatLit n) → Q (val, ()) m) →
    sfAssemblyExtEnv Ψ Γalg "lk_expr_to_nat_val" t1 t1 (e, ()) m Q (fun _ _ _ _ => False)
  nameIsNatOp_ok : ∀ H Fr Δ lps k fnm nm m (Q : Post [i32]),
    SfAssemblyInvH cfg Ψ H Fr Δ lps k m → LiveNameIn H fnm nm →
    (∀ op, (op = 1#32 → nm = lkStrName2 "Nat" "succ") →
      (op = 2#32 ∨ op = 3#32 ∨ op = 4#32 ∨ op = 5#32 ∨ op = 6#32 ∨ op = 7#32 ∨
       op = 11#32 ∨ op = 12#32 ∨ op = 13#32 ∨ op = 15#32 → LkNatBinOpMatch op nm) →
      (op = 8#32 → nm = lkStrName2 "Nat" "pow") →
      (op = 9#32 ∨ op = 10#32 → LkNatPredMatch op nm) →
      (op = 14#32 → nm = lkStrName2 "Nat" "shiftLeft") → Q (op, ()) m) →
    sfAssemblyExtEnv Ψ Γalg "lk_name_is_nat_op" t1 [i32] (fnm, ()) m Q (fun _ _ _ _ => False)
  reduceNatBinop_ok : ∀ H S Fr Δ lps k op v1 v2 n1 n2 m (Q : Post t1),
    SfAssemblyInvH cfg Ψ H Fr Δ lps k m → LiveFootprint H S →
    LiveNatIn H v1 n1 → LiveNatIn H v2 n2 →
    (∀ r H' m', BorrowStepH S H H' → SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' →
      (r ≠ 0#64 → FreshOwnedH H H' S r ∧
        ((op = 2#32 ∨ op = 3#32 ∨ op = 4#32 ∨ op = 5#32 ∨ op = 6#32 ∨ op = 7#32 ∨
          op = 8#32 ∨ op = 11#32 ∨ op = 12#32 ∨ op = 13#32 ∨ op = 14#32 ∨ op = 15#32) →
          LiveExprIn H' r (.lit (.natVal (UnivTcWhnfDeepWpBase.lkNatBinOpEval op n1 n2)))) ∧
        ((op = 9#32 ∨ op = 10#32) →
          LiveExprIn H' r (.const
            (if UnivTcWhnfDeepWpBase.lkNatPredEval op n1 n2 then lkStrName2 "Bool" "true"
             else lkStrName2 "Bool" "false") []))) → Q (r, ()) m') →
    sfAssemblyExtEnv Ψ Γalg "lk_reduce_nat_binop" [i64, i64, i32, i64, i64] t1
      (cfg.base.rt, cfg.base.pool, op, v1, v2, ()) m Q (fun _ _ _ _ => False)
  natSucc_ok : ∀ H S Fr Δ lps k v0 n m (Q : Post t1),
    SfAssemblyInvH cfg Ψ H Fr Δ lps k m → LiveFootprint H S → LiveNatIn H v0 n →
    (∀ v1 H' m', BorrowStepH S H H' → SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' →
      (v1 ≠ 0#64 → FreshOwnedH H H' S v1 ∧ LiveNatIn H' v1 (n + 1)) → Q (v1, ()) m') →
    sfAssemblyExtEnv Ψ Γalg "lk_nat_succ" t3 t1 (cfg.base.rt, cfg.base.pool, v0, ()) m Q
      (fun _ _ _ _ => False)
  litMkNat_ok : ∀ H S Fr Δ lps k val n m (Q : Post t1),
    SfAssemblyInvH cfg Ψ H Fr Δ lps k m → LiveFootprint H S → LiveNatIn H val n →
    LkDecDropSafe H S val →
    (∀ lit H' m', ConsumingStep1H S H H' val lit → SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' →
      (lit ≠ 0#64 → LiveLitIn H' lit (.natVal n)) → Q (lit, ()) m') →
    sfAssemblyExtEnv Ψ Γalg "lk_lit_mk_nat" t2 t1 (cfg.base.rt, val, ()) m Q (fun _ _ _ _ => False)
  exprMkLit_ok : ∀ H S Fr Δ lps k lit l m (Q : Post t1),
    SfAssemblyInvH cfg Ψ H Fr Δ lps k m → LiveFootprint H S → LiveLitIn H lit l →
    LkDecDropSafe H S lit →
    (∀ e H' m', ConsumingStep1H S H H' lit e → SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' →
      (e ≠ 0#64 → LiveExprIn H' e (.lit l)) → Q (e, ()) m') →
    sfAssemblyExtEnv Ψ Γalg "lk_expr_mk_lit" t2 t1 (cfg.base.rt, lit, ()) m Q (fun _ _ _ _ => False)
  natLitToCtor_ok : ∀ H S Fr Δ lps k e eE m (Q : Post t1), okV lps →
    SfAssemblyInvH cfg Ψ H Fr Δ lps k m → LiveFootprint H S → LiveExprIn H e eE →
    (∀ r H' m', BorrowStepH S H H' → SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' →
      (r ≠ 0#64 → FreshOwnedH H H' S r ∧
        ∀ e' Aty, TrExprS env lkenv lps Δ eE e' →
          HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' Aty →
          ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ r r' ∧
            IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' Aty) →
      Q (r, ()) m') →
    sfAssemblyExtEnv Ψ Γalg "lk_nat_lit_to_ctor" t3 t1 (cfg.base.rt, cfg.base.pool, e, ()) m Q
      (fun _ _ _ _ => False)
  exprMkConst_ok : ∀ H S Fr Δ lps k nm nmN lvls us m (Q : Post t1),
    SfAssemblyInvH cfg Ψ H Fr Δ lps k m → LiveFootprint H S →
    LiveNameIn H nm nmN → LiveLevelsIn H lvls us →
    (∀ u ∈ us, u.DepthBounded) → LkHandlesSafe H S [nm, lvls] →
    (∀ r H' m', Consuming2To1H S H H' nm lvls r → SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' →
      (r ≠ 0#64 → LiveExprIn H' r (.const nmN us)) → Q (r, ()) m') →
    sfAssemblyExtEnv Ψ Γalg "lk_expr_mk_const" t3 t1 (cfg.base.rt, nm, lvls, ()) m Q
      (fun _ _ _ _ => False)
  exprMkApp_ok : ∀ H S Fr Δ lps k f a fE aE m (Q : Post t1),
    SfAssemblyInvH cfg Ψ H Fr Δ lps k m → LiveFootprint H S →
    LiveExprIn H f fE → LiveExprIn H a aE → LkHandlesSafe H S [f, a] →
    (∀ r H' m', Consuming2To1H S H H' f a r → SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' →
      (r ≠ 0#64 → LiveExprIn H' r (.app fE aE)) → Q (r, ()) m') →
    sfAssemblyExtEnv Ψ Γalg "lk_expr_mk_app" t3 t1 (cfg.base.rt, f, a, ()) m Q
      (fun _ _ _ _ => False)
  exprMkProj_ok : ∀ H S Fr Δ lps k nm nmN idxP idx e eE m (Q : Post t1),
    SfAssemblyInvH cfg Ψ H Fr Δ lps k m → LiveFootprint H S →
    LiveNameIn H nm nmN → LiveNatIn H idxP idx → isTaggedScalar idxP = true →
    LiveExprIn H e eE → LkHandlesSafe H S [nm, e] →
    (∀ r H' m', Consuming2To1H S H H' nm e r → SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' →
      (r ≠ 0#64 → LiveExprIn H' r (.proj nmN idx eE)) → Q (r, ()) m') →
    sfAssemblyExtEnv Ψ Γalg "lk_expr_mk_proj" t4 t1 (cfg.base.rt, nm, idxP, e, ()) m Q
      (fun _ _ _ _ => False)
  mkAppSlice_ok : ∀ H S FrBase Fr1 Δ lps k fn fnE data (ptrs : List (BitVec 64))
      (argEs : List LkExpr) start cnt m (Q : Post t1),
    sfVecBuf FrBase data ptrs Fr1 → SfAssemblyInvH cfg Ψ H Fr1 Δ lps k m → LiveFootprint H S →
    (data = 0#64 → argEs = []) → LiveExprIn H fn fnE → LkDecDropSafe H S fn →
    (hplen : ptrs.length = argEs.length) →
    (∀ (i : Nat) (hi : i < argEs.length), LiveExprIn H (ptrs[i]'(hplen.symm ▸ hi)) argEs[i]) →
    start.toNat + cnt.toNat ≤ argEs.length →
    (∀ r H' m', ConsumingStep1H S H H' fn r → SfAssemblyInvH cfg Ψ H' Fr1 Δ lps k m' →
      (r ≠ 0#64 → LiveExprIn H' r (lkMkAppSpine fnE ((argEs.drop start.toNat).take cnt.toNat))) →
      Q (r, ()) m') →
    sfAssemblyExtEnv Ψ Γalg "lk_tc_mk_app_slice" t5 t1 (cfg.base.rt, fn, data, start, cnt, ()) m Q
      (fun _ _ _ _ => False)
  applyRevArgs_ok : ∀ H S FrBase Fr1 Δ lps k fn fnE data (revPtrs : List (BitVec 64))
      (argEs : List LkExpr) (cnt : BitVec 64) m (Q : Post t1),
    sfVecBuf FrBase data revPtrs Fr1 → SfAssemblyInvH cfg Ψ H Fr1 Δ lps k m → LiveFootprint H S →
    data ≠ 0#64 → LiveExprIn H fn fnE → LkDecDropSafe H S fn →
    (hrlen : revPtrs.length = argEs.length) →
    (∀ (i : Nat) (hi : i < argEs.length),
      LiveExprIn H (revPtrs[argEs.length - 1 - i]'(by omega)) argEs[i]) →
    cnt.toNat ≤ argEs.length →
    (∀ r H' m', ConsumingStep1H S H H' fn r → SfAssemblyInvH cfg Ψ H' Fr1 Δ lps k m' →
      (r ≠ 0#64 → LiveExprIn H' r (lkMkAppSpine fnE (argEs.drop (argEs.length - cnt.toNat)))) →
      Q (r, ()) m') →
    sfAssemblyExtEnv Ψ Γalg "lk_apply_rev_args" t4 t1 (cfg.base.rt, fn, data, cnt, ()) m Q
      (fun _ _ _ _ => False)
  exprInstantiate_ok : ∀ H S FrBase Fr1 Δ lps k body bodyE (doms : List VExpr) (body' : VExpr)
      (mCnt data : BitVec 64) (revPtrs : List (BitVec 64)) (argEs : List LkExpr)
      (argVs : List VExpr) m (Q : Post t1),
    sfVecBuf FrBase data revPtrs Fr1 → SfAssemblyInvH cfg Ψ H Fr1 Δ lps k m → LiveFootprint H S →
    data ≠ 0#64 → LiveExprIn H body bodyE → bodyE.structLooseBVarRange ≤ mCnt.toNat →
    (hrlen : revPtrs.length = argEs.length) → (hvlen : argVs.length = argEs.length) →
    doms.length = mCnt.toNat → mCnt.toNat ≤ argEs.length →
    (∀ (i : Nat) (hi : i < argEs.length),
      LiveExprIn H (revPtrs[argEs.length - 1 - i]'(by omega)) argEs[i] ∧
      lkExprLC argEs[i] ∧ TrExprCohSub InBound bud env oc lkenv lps v Δ argEs[i] ∧
      TrExprS env lkenv lps Δ argEs[i] (argVs[i]'(hvlen.symm ▸ hi))) →
    (∀ b1 b2,
      TrExprS env lkenv lps (doms.foldl (fun acc d => acc.pushLam none d) Δ) bodyE b1 →
      TrExprS env lkenv lps (doms.foldl (fun acc d => acc.pushLam none d) Δ) bodyE b2 →
      TrExprSCohB InBound bud env oc lkenv lps v
        (doms.foldl (fun acc d => acc.pushLam none d) Δ)
        (doms.foldl (fun acc d => acc.pushLam none d) Δ) bodyE b1 b2) →
    TrExprS env lkenv lps (doms.foldl (fun acc d => acc.pushLam none d) Δ) bodyE body' →
    (∀ r H' m', BorrowStepH S H H' → SfAssemblyInvH cfg Ψ H' Fr1 Δ lps k m' →
      (r ≠ 0#64 → FreshOwnedH H H' S r ∧
        denVOfHC InBound bud env oc lkenv lps v H' Δ r
          (body'.instList (argVs.take mCnt.toNat))) → Q (r, ()) m') →
    sfAssemblyExtEnv Ψ Γalg "lk_expr_instantiate" t4 t1
      (cfg.base.rt, body, mCnt, data + BitVec.ofNat 64 ((argEs.length - mCnt.toNat) * 8), ()) m Q
      (fun _ _ _ _ => False)
  exprInstLparams_ok : ∀ H S Fr Δ lps k e eE lpsP lps0 usP us m (Q : Post t1),
    SfAssemblyInvH cfg Ψ H Fr Δ lps k m → LiveFootprint H S →
    LiveExprIn H e eE → LiveLpsIn H lpsP lps0 → LiveLevelsIn H usP us →
    lps0.length < 2 ^ 64 → us.length < 2 ^ 64 →
    lkExprLevelsReduced eE → lkExprLevelsDepthLt eE (2 ^ 63) → (∀ u ∈ us, u.DepthBounded) →
    (∀ r H' m', BorrowStepH S H H' → SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' →
      (r ≠ 0#64 → FreshOwnedH H H' S r ∧ LiveExprIn H' r (eE.instantiateLParamsPure lps0 us)) →
      Q (r, ()) m') →
    sfAssemblyExtEnv Ψ Γalg "lk_expr_instantiate_lparams" t5 t1
      (cfg.base.rt, cfg.base.pool, e, lpsP, usP, ()) m Q (fun _ _ _ _ => False)
  strLitToCtor_whnf_ok : ∀ H S Fr Δ lps k e eE m (Q : Post t1), okV lps →
    SfAssemblyInvH cfg Ψ H Fr Δ lps k m → LiveFootprint H S → LiveExprIn H e eE →
    (∀ r H' m', BorrowStepH S H H' → SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' →
      (r ≠ 0#64 → FreshOwnedH H H' S r ∧
        ∀ e' Aty, TrExprS env lkenv lps Δ eE e' →
          HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' Aty →
          ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ r r' ∧
            IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' Aty) →
      Q (r, ()) m') →
    sfAssemblyExtEnv Ψ Γalg "lk_str_lit_to_ctor" t2 t1 (cfg.base.rt, e, ()) m Q
      (fun _ _ _ _ => False)

private theorem sfAssembly_whnf_u64VecAlloc_d {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ Γalg H Fr Δ lps k n m} {Q : Post t1}
    (hm : SfAssemblyInvH cfg Ψ H Fr Δ lps k m)
    (hQ : ∀ raw m', (raw = 0#64 → SfAssemblyInvH cfg Ψ H Fr Δ lps k m') →
      (raw ≠ 0#64 → n.toNat ≤ 0x01000000 ∧
        ∃ old Fr1, old.length = n.toNat ∧ sfVecBuf Fr raw old Fr1 ∧
          SfAssemblyInvH cfg Ψ H Fr1 Δ lps k m') → Q (raw, ()) m') :
    sfAssemblyExtEnv Ψ Γalg "lk_tc_u64_vec_alloc" t3 t1 (cfg.base.rt, 0#64, n, ()) m Q
      (fun _ _ _ _ => False) := by
  apply has_st_d (by mem_spec_d lkTcStateClosedSpecs)
  refine sfAssembly_u64VecAlloc_raw_d hm fun raw m' h0 h1 => hQ raw m' h0 fun hne => ?_
  obtain ⟨hnle, hANone, capB, _, h16, _, h8le, _, hfit, hm'⟩ := h1 hne
  obtain ⟨Core, hCore, hRe⟩ := sfAssemblyInvH_frame_sep hm'
  have hsp := region_split (a := raw) (n1 := 8 * n.toNat) (n2 := capB - 8 * n.toNat) (by omega)
  rw [show 8 * n.toNat + (capB - 8 * n.toNat) = capB by omega] at hsp
  have hCore1 : (region raw (8 * n.toNat) ⋆
      (region (raw + BitVec.ofNat 64 (8 * n.toNat)) (capB - 8 * n.toNat) ⋆
       Core ⋆ Fr.tcFr.mem)) m' := by rw [hsp] at hCore; fperm hCore
  obtain ⟨mArr, mRest, huA, hdA, hArr, hRest⟩ := sep_iff.mp hCore1
  obtain ⟨old, holdLen, hArr64⟩ := region_to_array64 n.toNat (by omega) hArr
  have hCore2 : (Core ⋆ UnivTcWhnfDeepWpBase.u64VecMem raw capB old ⋆ Fr.tcFr.mem) m' := by
    have hJ : (array64 raw old ⋆ (region (raw + BitVec.ofNat 64 (8 * n.toNat))
        (capB - 8 * n.toNat) ⋆ Core ⋆ Fr.tcFr.mem)) m' :=
      sep_iff.mpr ⟨mArr, mRest, huA, hdA, hArr64, hRest⟩
    unfold UnivTcWhnfDeepWpBase.u64VecMem; rw [holdLen]; fperm hJ
  have htok : UnivTcWhnfDeepWpBase.BufTok Fr.tcFr.allocs raw capB old :=
    fun _ => ⟨hANone, h16, holdLen.symm ▸ h8le, by omega⟩
  let Fr1 : SfAssemblyFrame :=
    ⟨⟨UnivTcWhnfDeepWpBase.bufA Fr.tcFr.allocs raw capB,
      UnivTcWhnfDeepWpBase.bufF raw capB old Fr.tcFr.mem⟩, Fr.headPin⟩
  have hFr1Eq : Fr1 = { Fr with tcFr := ⟨Fr.tcFr.allocs.insert raw capB,
      UnivTcWhnfDeepWpBase.u64VecMem raw capB old ⋆ Fr.tcFr.mem⟩ } := by
    simp [Fr1, UnivTcWhnfDeepWpBase.bufA, UnivTcWhnfDeepWpBase.bufF, hne]
  refine ⟨hnle, old, Fr1, holdLen, ⟨capB, htok, rfl, rfl, rfl⟩, ?_⟩
  rw [hFr1Eq]; exact hRe _ m' (by fperm hCore2)

private theorem sfAssembly_whnf_u64VecFree_d {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ Γalg H Fr Fr1 Δ lps k data ptrs m}
    {Q : Post []} (hbuf : sfVecBuf Fr data ptrs Fr1) (hm : SfAssemblyInvH cfg Ψ H Fr1 Δ lps k m)
    (hQ : ∀ m', SfAssemblyInvH cfg Ψ H Fr Δ lps k m' → Q () m') :
    sfAssemblyExtEnv Ψ Γalg "lk_tc_u64_vec_free" t2 [] (cfg.base.rt, data, ()) m Q
      (fun _ _ _ _ => False) := by
  apply has_st_d (by mem_spec_d lkTcStateClosedSpecs)
  obtain ⟨capB, htok, hA1, hF1, hP1⟩ := hbuf
  by_cases hd0 : data = 0#64
  · dsimp only [lkTcU64VecFreeSpec]; rw [ite_eq_left hd0]
    have hFrEq : Fr1 = Fr := by
      cases Fr1 with | mk tcF hp =>
      cases tcF with | mk al me =>
      cases Fr with | mk tcF0 hp0 =>
      cases tcF0 with | mk al0 me0 =>
      simp only [UnivTcWhnfDeepWpBase.bufA, UnivTcWhnfDeepWpBase.bufF, hd0, ↓reduceIte] at hA1 hF1
      dsimp only at hA1 hF1 hP1; rw [hA1, hF1, hP1]
    exact hQ m (hFrEq ▸ hm)
  · have ⟨hANone, h16, h8le, hlt64⟩ := htok hd0
    have hmReg : SfAssemblyInvH cfg Ψ H
        { Fr with tcFr := ⟨Fr.tcFr.allocs.insert data capB, region data capB ⋆ Fr.tcFr.mem⟩ }
        Δ lps k m := by
      obtain ⟨Core, hCore, hRe⟩ := sfAssemblyInvH_frame_sep hm
      rw [hF1] at hCore; simp only [UnivTcWhnfDeepWpBase.bufF, hd0, ↓reduceIte] at hCore
      unfold UnivTcWhnfDeepWpBase.u64VecMem at hCore
      have hArrR : (region data capB ⋆ (Core ⋆ Fr.tcFr.mem)) m := by
        have h0 : (array64 data ptrs ⋆
            (region (data + BitVec.ofNat 64 (8 * ptrs.length)) (capB - 8 * ptrs.length) ⋆
             Core ⋆ Fr.tcFr.mem)) m := by fperm hCore
        have h1 : (region data (8 * ptrs.length) ⋆
            (region (data + BitVec.ofNat 64 (8 * ptrs.length)) (capB - 8 * ptrs.length) ⋆
             Core ⋆ Fr.tcFr.mem)) m := by
          obtain ⟨m1, m2, hu, hd, hA, hB⟩ := sep_iff.mp h0
          exact sep_iff.mpr ⟨m1, m2, hu, hd, array64_to_region (by omega) hA, hB⟩
        have hsp := region_split (a := data) (n1 := 8 * ptrs.length)
          (n2 := capB - 8 * ptrs.length) (by omega)
        rw [show 8 * ptrs.length + (capB - 8 * ptrs.length) = capB by omega] at hsp
        rw [hsp]; fperm h1
      have hF1' : { Fr1 with tcFr := ⟨Fr1.tcFr.allocs, region data capB ⋆ Fr.tcFr.mem⟩ } =
          { Fr with
            tcFr := ⟨Fr.tcFr.allocs.insert data capB, region data capB ⋆ Fr.tcFr.mem⟩ } := by
        cases Fr1 with | mk tcF hp =>
        cases tcF with | mk al me =>
        simp only [UnivTcWhnfDeepWpBase.bufA, hd0, ↓reduceIte] at hA1
        dsimp only at hA1 hP1; rw [hA1, hP1]
      rw [← hF1']; exact hRe _ m (by fperm hArrR)
    exact sfAssembly_u64VecFree_raw_d hd0 (by omega) hANone hmReg hQ

private theorem sfAssembly_whnf_natToU64Sat_d {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ Γalg H Fr Δ lps k np n m}
    {Q : Post t1} (hm : SfAssemblyInvH cfg Ψ H Fr Δ lps k m) (hn : LiveNatIn H np n)
    (hQ : ∀ r, (r ≠ 0xFFFFFFFFFFFFFFFF#64 → r.toNat = n) ∧ (n < 2 ^ 64 - 1 → r.toNat = n) →
      Q (r, ()) m) :
    sfAssemblyExtEnv Ψ Γalg "lk_nat_to_u64_sat" t1 t1 (np, ()) m Q (fun _ _ _ _ => False) := by
  apply has_envRt_d (by mem_spec_d lkEnvRuntimeSpecs); dsimp only [lkNatToU64SatSpec]
  have hLH := sfAssemblyInvH_to_liveHeapInv hm
  rcases hn with (⟨hle, rfl⟩ |
      ⟨hgt, e, mpAlloc, mpSize, mpD, limbs, limbCap, hHp, _, hpay, hmpD0, hms, hlen0,
        htop, hval⟩) | ⟨_, _, _, _, hp, _⟩
  · rw [ite_eq_left (isTaggedScalar_lkBox _)]
    have htn : (lkUnbox (lkBox (BitVec.ofNat 64 n))).toNat = n := by
      unfold lkMaxSmallNat at hle; unfold lkUnbox lkBox
      have hsh : ((BitVec.ofNat 64 n <<< 1) ||| 1#64).toNat = n * 2 + 1 := by
        have h1 : BitVec.ofNat 64 n <<< 1 = BitVec.ofNat 64 (n * 2) := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.shiftLeft_eq, Nat.pow_one, Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [h1, BitVec.toNat_or, BitVec.toNat_ofNat, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
        apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_or]
        cases i with
        | zero => simp [Nat.testBit_zero]
        | succ j =>
          rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ,
            show (n * 2) / 2 = n by omega, show (1 : Nat) / 2 = 0 from rfl,
            show (n * 2 + 1) / 2 = n by omega, Nat.zero_testBit, Bool.or_false]
      rw [BitVec.toNat_ushiftRight, hsh, Nat.shiftRight_eq_div_pow, Nat.pow_one]; omega
    exact hQ _ ⟨fun _ => htn, fun _ => htn⟩
  · obtain ⟨R0, hobj⟩ := lkLiveHeapInv_obj_sep hLH hHp
    have hwfO : isTaggedScalar np = false ∧ e.pay.Wf e.hdr e.cap := by
      rcases hLH with ⟨_, hsep⟩
      obtain ⟨_, _, _, _, ⟨_, _, _, _, _, _, hwf, _⟩, _⟩ := sep_iff.mp hsep
      have w := hwf np e hHp; exact ⟨w.2.1, w.2.2.2.2.2.1⟩
    rw [ite_eq_right (by rw [hwfO.1]; decide)]
    refine ⟨e, mpAlloc, mpSize, mpD, limbs, limbCap, R0, hpay, hwfO.2, hmpD0, hms, hlen0,
      htop, hobj, ?_⟩
    rw [hval]; refine hQ (lkNatToU64Sat n) ⟨fun hne => ?_, fun hlt => ?_⟩
    · unfold lkNatToU64Sat at hne ⊢
      by_cases h64 : n < 2 ^ 64
      · rw [ite_eq_left h64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h64]
      · rw [ite_eq_right h64] at hne; exact absurd rfl hne
    · unfold lkNatToU64Sat
      rw [ite_eq_left (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  · cases hp

private def sfAssembly_whnfLowerCoreH_of_compiled {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv) (Γalg : Env)
    (hcic : TcLowerCicInvH SfAssemblyFrame InBound bud env oc lkenv v okV
      cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc (SfAssemblyInvH cfg Ψ) cfg.base.M
      (sfAssemblyExtEnv Ψ Γalg)) :
    WhnfCastBLowerCoreH SfAssemblyFrame InBound bud env oc lkenv v okV
      cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc (SfAssemblyInvH cfg Ψ)
      (sfAssemblyExtEnv Ψ Γalg) where
  VecBuf := sfVecBuf
  vecBuf_nil := fun Fr => ⟨0, fun h => absurd rfl h,
    by simp [UnivTcWhnfDeepWpBase.bufA], by simp [UnivTcWhnfDeepWpBase.bufF], rfl⟩
  vecBuf_rd64 := fun {H Fr Fr1 Δ lps k data ptrs m} hbuf hm hd0 {i} hi => by
    obtain ⟨capB, _, _, hF, _⟩ := hbuf
    obtain ⟨Core, hCore, _⟩ := sfAssemblyInvH_frame_sep hm
    rw [hF] at hCore; exact UnivTcWhnfDeepWpBase.bufF_rd64 hCore hd0 hi
  vecBuf_swap := fun {Fr Fr1 Fr2 d1 p1 d2 p2} hb1 hb2 hd1 H Δ lps k m hm => by
    obtain ⟨c1, htok1, hA1, hF1, hP1⟩ := hb1; obtain ⟨c2, htok2, hA2, hF2, hP2⟩ := hb2
    have hAsw : UnivTcWhnfDeepWpBase.bufA (UnivTcWhnfDeepWpBase.bufA Fr.tcFr.allocs d1 c1) d2 c2 =
        UnivTcWhnfDeepWpBase.bufA (UnivTcWhnfDeepWpBase.bufA Fr.tcFr.allocs d2 c2) d1 c1 :=
      bufA_swap_d Fr.tcFr.allocs d1 c1 d2 c2 hd1 fun hd2 => (hA1 ▸ htok2 hd2).1
    have htok2' : UnivTcWhnfDeepWpBase.BufTok Fr.tcFr.allocs d2 c2 p2 := fun hd2 => by
      have ⟨hnone, h16, h8, hlt⟩ := hA1 ▸ htok2 hd2
      have hne : d2 ≠ d1 := fun h => by
        subst h; simp [UnivTcWhnfDeepWpBase.bufA, hd1, AllocMap.insert] at hnone
      simp only [UnivTcWhnfDeepWpBase.bufA, hd1, ↓reduceIte, AllocMap.insert, hne] at hnone
      exact ⟨hnone, h16, h8, hlt⟩
    have htok1' : UnivTcWhnfDeepWpBase.BufTok
        (UnivTcWhnfDeepWpBase.bufA Fr.tcFr.allocs d2 c2) d1 c1 p1 := fun _ => by
      have ⟨hnone, h16, h8, hlt⟩ := htok1 hd1
      by_cases hd2 : d2 = 0#64
      · simp only [UnivTcWhnfDeepWpBase.bufA, hd2, ↓reduceIte]; exact ⟨hnone, h16, h8, hlt⟩
      · have hne : d1 ≠ d2 := fun h => by
          have := (hA1 ▸ htok2 hd2).1; subst h
          simp [UnivTcWhnfDeepWpBase.bufA, hd1, AllocMap.insert] at this
        simp only [UnivTcWhnfDeepWpBase.bufA, hd2, ↓reduceIte, AllocMap.insert, hne]
        exact ⟨hnone, h16, h8, hlt⟩
    let Fr1' : SfAssemblyFrame :=
      ⟨⟨UnivTcWhnfDeepWpBase.bufA Fr.tcFr.allocs d2 c2,
        UnivTcWhnfDeepWpBase.bufF d2 c2 p2 Fr.tcFr.mem⟩, Fr.headPin⟩
    let Fr2' : SfAssemblyFrame :=
      ⟨⟨UnivTcWhnfDeepWpBase.bufA Fr1'.tcFr.allocs d1 c1,
        UnivTcWhnfDeepWpBase.bufF d1 c1 p1 Fr1'.tcFr.mem⟩, Fr.headPin⟩
    have hFr2Eq : Fr2 = ⟨⟨UnivTcWhnfDeepWpBase.bufA (UnivTcWhnfDeepWpBase.bufA Fr.tcFr.allocs d1 c1)
        d2 c2, UnivTcWhnfDeepWpBase.bufF d2 c2 p2
          (UnivTcWhnfDeepWpBase.bufF d1 c1 p1 Fr.tcFr.mem)⟩, Fr.headPin⟩ := by
      cases Fr2 with | mk tcF hp =>
      cases tcF with | mk al me =>
      dsimp only at hA2 hF2 hP2; rw [hA2, hA1, hF2, hF1, hP2, hP1]
    refine ⟨Fr1', Fr2', ⟨c2, htok2', rfl, rfl, rfl⟩, ⟨c1, htok1', rfl, rfl, rfl⟩, ?_, ?_⟩
    · rw [hFr2Eq] at hm
      obtain ⟨Core, hCore, hRe⟩ := sfAssemblyInvH_frame_sep hm
      have hCore' := sep_mono_r (fun _ h => UnivTcWhnfDeepWpBase.bufF_swap.mp h) hCore
      simpa [Fr2', Fr1', hAsw] using hRe _ m hCore'
    · intro H' m' hm'
      obtain ⟨Core, hCore, hRe⟩ := sfAssemblyInvH_frame_sep hm'
      have hCore' := sep_mono_r (fun _ h => UnivTcWhnfDeepWpBase.bufF_swap.mpr h) hCore
      rw [hFr2Eq]; simpa [Fr2', Fr1', hAsw] using hRe _ m' hCore'
  inv_wf := fun hm => sfAssemblyInvH_to_heapWf hm
  inv_noDangling := fun hm => sfAssemblyInvH_to_noDangling hm
  inv_ptrs := fun H Fr Δ lps k m hm =>
    let ⟨h1, h2, h3, envP, R4, h4, _⟩ := hcic.inv_ptrs H Fr Δ lps k m hm
    let ⟨R1, h1'⟩ := h1; let ⟨R2, h2'⟩ := h2; let ⟨R3, h3'⟩ := h3
    ⟨envP, R1, R2, R3, R4, h1', h2', h3', h4⟩
  inv_err := fun H Fr Δ lps k m hm => hcic.inv_err H Fr Δ lps k m hm
  inv_rec_exit := fun H Fr Δ lps k m hm => hcic.inv_rec_exit H Fr Δ lps k m hm
  inv_nat_depth := fun H Fr Δ lps k m ⟨fvSt, R, ⟨dyn, cs, R_pin, h1, h2, h3, h4, h5, h6, h7, h8,
      h9, h10, hfl, h11, h12, h13, h14, h15, hmem⟩, hw, hp⟩ => by
    have ha76 : cfg.base.tc + 72#64 + 4#64 = cfg.base.tc + 76#64 := by rw [BitVec.add_assoc]; rfl
    unfold lkTypeCheckerMem lkKernelDiagMem at hmem; rw [ha76] at hmem
    let Rpad : Mem 64 → Prop :=
      LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty (allocMapUnion cs.bufLive Fr.tcFr.allocs) ⋆
      cell64 cfg.base.tc cfg.base.st ⋆
      lkLocalCtxMem (cfg.base.tc + 8#64) dyn.head dyn.numIdx cfg.base.pool ⋆
      cell (t := i32) (cfg.base.tc + 32#64) cfg.base.defSafety ⋆
      cell (t := i32) (cfg.base.tc + 36#64) dyn.er ⋆ cell64 (cfg.base.tc + 40#64) dyn.lpP ⋆
      cell64 (cfg.base.tc + 48#64) dyn.recD ⋆ cell64 (cfg.base.tc + 56#64) dyn.maxRecD ⋆
      cell64 (cfg.base.tc + 64#64) dyn.fl ⋆ cell (t := i32) (cfg.base.tc + 72#64) dyn.err ⋆
      cell64 (cfg.base.tc + 72#64 + 8#64) dyn.d1 ⋆
      cell64 (cfg.base.tc + 72#64 + 16#64) dyn.d2 ⋆
      cell64 (cfg.base.tc + 72#64 + 24#64) dyn.dn ⋆ cell64 (cfg.base.tc + 104#64) cfg.base.hooks ⋆
      cell64 (cfg.base.tc + 112#64) cfg.base.natMax ⋆
      cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
      cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆ region (cfg.base.st + 24#64) 16 ⋆
      cs.mem cfg.base.st ⋆
      cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
      lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
      SfUnifiedHooksMem cfg Ψ ⋆ Fr.tcFr.mem
    refine ⟨dyn.pad, Rpad, by dsimp only [Rpad]; fperm hmem,
      fun w m' hm' => ⟨fvSt, R, ⟨{ dyn with pad := w }, cs, R_pin, h1, h2, h3, h4, h5, h6, h7, h8,
        h9, h10, hfl, h11, h12, h13, h14, h15,
        by unfold lkTypeCheckerMem lkKernelDiagMem; rw [ha76]; dsimp only [Rpad] at hm'; fperm hm'⟩,
        hw, fun h hh => ?_⟩⟩
    obtain ⟨R0, hR0⟩ := hp h hh
    have hEq : h = dyn.head :=
      Option.some.inj ((loadVal_cell64 hR0).symm.trans
        (loadVal_cell64 (by unfold lkLocalCtxMem at hmem; fperm hmem)))
    rw [hEq]; dsimp only [Rpad] at hm'; unfold lkLocalCtxMem at hm'; exact ⟨_, by fperm hm'⟩
  inv_nat_max := fun H Fr _ _ _ _
      ⟨_, _, ⟨dyn, cs, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hmem⟩, _, _⟩ => by
    unfold lkTypeCheckerMem at hmem
    let Rnm : Mem 64 → Prop :=
      LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty (allocMapUnion cs.bufLive Fr.tcFr.allocs) ⋆
      cell64 cfg.base.tc cfg.base.st ⋆
      lkLocalCtxMem (cfg.base.tc + 8#64) dyn.head dyn.numIdx cfg.base.pool ⋆
      cell (t := i32) (cfg.base.tc + 32#64) cfg.base.defSafety ⋆
      cell (t := i32) (cfg.base.tc + 36#64) dyn.er ⋆ cell64 (cfg.base.tc + 40#64) dyn.lpP ⋆
      cell64 (cfg.base.tc + 48#64) dyn.recD ⋆ cell64 (cfg.base.tc + 56#64) dyn.maxRecD ⋆
      cell64 (cfg.base.tc + 64#64) dyn.fl ⋆
      lkKernelDiagMem (cfg.base.tc + 72#64) dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn ⋆
      cell64 (cfg.base.tc + 104#64) cfg.base.hooks ⋆
      cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
      cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆ region (cfg.base.st + 24#64) 16 ⋆
      cs.mem cfg.base.st ⋆
      cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
      lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
      SfUnifiedHooksMem cfg Ψ ⋆ Fr.tcFr.mem
    exact ⟨cfg.base.natMax, Rnm, by dsimp only [Rnm]; fperm hmem⟩
  inc_ok := hcic.inc_ok
  dec_drop_ok := hcic.dec_drop_ok
  dec_one_ok := hcic.dec_scalar_ok
  setErr_ok := hcic.setErr_ok
  mapInsert_ok := fun H S Fr Δ lps k kE kEE val valE m Q hm hfp hk hv hsem hQ =>
    hcic.mapInsert_ok H S Fr Δ lps k (cfg.base.st + 88#64) kE kEE val valE m Q hm hfp hk hv
      (Or.inr (Or.inr ⟨Or.inl rfl, hsem⟩)) hQ
  exprEqv_ok := fun H S Fr Δ lps k a aE b bE m Q hm hfp ha hb hQ =>
    hcic.exprEqv_ok H S Fr Δ lps k a b aE bE m Q hm hfp ha hb fun r H' m' hbr hm' _ =>
      hQ (r, ()) H' m' hbr hm'
  natSizeInBytes_ok := fun H Fr Δ lps k n nVal m Q hm hn hQ => by
    have hHas := (sfAssemblyCore_whnfRecCompiledSpecs Ψ).has_natSizeInBytes
    have hN : "lk_nat_size_in_bytes" ∉ lkTcStateLiveCertMod.fns.map Fn.name := by
      intro hmN; obtain ⟨f, hf, hfeq⟩ := List.mem_map.mp hmN
      have h1 : (lkTcStateLiveCertMod.fns.any fun f => f.name == "lk_nat_size_in_bytes") = true :=
        List.any_eq_true.mpr ⟨f, hf, beq_iff_eq.mpr hfeq⟩
      have h2 :
          (lkTcStateLiveCertMod.fns.any fun f => f.name == "lk_nat_size_in_bytes") = false := by
        t_kernel_rfl
      rw [h2] at h1; cases h1
    apply sfAssemblyCore_lift_ext hN hHas
    obtain ⟨_, _, hu, _, _⟩ := hm
    have htc : UnivTcCicRuntimeWpCore.LkHeapTcWf cfg.base.M H := by
      rcases hu with ⟨_, _, _, _, _, _, htc, _⟩; exact htc
    obtain ⟨R0, hR0⟩ := UnivTcCicRuntimeWpBase.lkLiveHeapInv_to_natMem hu.to_liveHeapInv htc.1 hn
    exact ⟨nVal, R0, hR0, hQ _⟩
  checkNatSize_ok := hcic.checkNatSize_ok
  getCountArg_ok := fun H Fr Δ lps k exp _ m Q hm _ hQ => by
    apply has_st_d (by mem_spec_d lkTcStateClosedSpecs); dsimp only [lkTcGetCountArgSpec]
    by_cases hsc : (exp &&& 1#64) = 0#64
    · rw [ite_eq_left hsc]
      exact sfAssembly_setErr_zero_d hm fun m1 hm1 => hQ (0xFFFFFFFFFFFFFFFF#64, ()) m1 hm1
    · rw [ite_eq_right hsc]
      by_cases hbig : (0xFFFFFFFF#64 : BitVec 64).ult (exp >>> (1 : Nat)) = true
      · rw [ite_eq_left hbig]
        exact sfAssembly_setErr_zero_d hm fun m1 hm1 => hQ (0xFFFFFFFFFFFFFFFF#64, ()) m1 hm1
      · rw [ite_eq_right hbig]; exact hQ (exp >>> (1 : Nat), ()) m hm
  tag_ok := fun H Fr Δ lps k e obj m Q hm hHe hQ => by
    apply has_envRt_d (by mem_spec_d lkEnvRuntimeSpecs); dsimp only [lkObjTagSpec]
    have hns := (sfAssemblyInvH_to_heapWf hm e obj hHe).2
    rw [ite_eq_right (by rw [hns]; decide)]
    obtain ⟨R0, hobj⟩ := lkLiveHeapInv_obj_sep (sfAssemblyInvH_to_liveHeapInv hm) hHe
    dsimp only [LkHeapObj.atPtr] at hobj
    exact ⟨obj.hdr, _, by fperm hobj, hQ⟩
  ctorGet_ok := fun H Fr Δ lps k o obj objs sc idx m Q hm hHo hpay hi hQ => by
    apply has_envRt_d (by mem_spec_d lkEnvRuntimeSpecs); dsimp only [lkCtorGetSpec]
    obtain ⟨R0, hR0⟩ := UnivTcCicRuntimeWpBase.lkLiveHeapInv_extract_ctor_field
      (sfAssemblyInvH_to_liveHeapInv hm) hHo hpay hi
    exact ⟨objs[idx.toNat]'hi, R0, hR0, hQ⟩
  getAppFn_ok := fun H Fr Δ lps k e eE m Q hm he hQ => by
    apply has_coreBr_d (by mem_spec_d lkTcCoreBridgeSpecs); dsimp only [lkExprGetAppFnSpec]
    obtain ⟨hd, hdE, args, _, _, heq, hna, hhd, hrHd, hsp, _⟩ :=
      lkAppSpineMem_of_liveExpr_d (sfAssemblyInvH_to_liveHeapInv hm) e eE he
    exact ⟨hd, args.length, hsp, hQ hd ⟨hdE, args, heq, hhd, hrHd, hna⟩⟩
  getAppNumArgs_ok := fun H Fr Δ lps k e eE m Q hm he hQ => by
    apply has_coreBr_d (by mem_spec_d lkTcCoreBridgeSpecs); dsimp only [lkExprGetAppNumArgsSpec]
    obtain ⟨hd, hdE, args, _, _, heq, hna, _, _, hsp, _, hnaE, _⟩ :=
      lkAppSpineMem_of_liveExpr_d (sfAssemblyInvH_to_liveHeapInv hm) e eE he
    have hlt61 : args.length < 2 ^ 61 := hnaE ▸ (sfAssemblyInvH_to_heapAssmWf hm).2.1 e eE he
    refine ⟨hd, args.length, hsp, hQ (BitVec.ofNat 64 args.length) ⟨hdE, args, heq, ?_, hna⟩⟩
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  u64VecAlloc_ok := fun _ _ _ _ _ _ _ _ hm hQ => sfAssembly_whnf_u64VecAlloc_d hm hQ
  u64VecFillFwd_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ _ hbuf hm he hd0 hold hnlt hsp hQ =>
    sfAssembly_u64VecFillFwd_d hbuf hm he hd0 hold hnlt hsp hQ
  u64VecFillRev_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ _ hbuf hm he hd0 hold hnlt hsp hQ =>
    sfAssembly_u64VecFillRev_d hbuf hm he hd0 hold hnlt hsp hQ
  u64VecFree_ok := fun _ _ _ _ _ _ _ _ _ _ hbuf hm hQ => sfAssembly_whnf_u64VecFree_d hbuf hm hQ

/-- Direct construction of `SF-D4b`'s `WhnfCastBLowerExtH` on `SfAssemblyInvH` +
`sfAssemblyExtEnv Ψ Γalg`, discharging `41/58` fields from real compiled C0 + `TcLowerCicInvH`! -/
def sfAssembly_whnfLowerExtH_of_compiled {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv) (Γalg : Env)
    (hcic : TcLowerCicInvH SfAssemblyFrame InBound bud env oc lkenv v okV
      cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc (SfAssemblyInvH cfg Ψ) cfg.base.M
      (sfAssemblyExtEnv Ψ Γalg))
    (ha : SfAssemblyWhnfAlgExt cfg Ψ Γalg) :
    WhnfCastBLowerExtH SfAssemblyFrame InBound bud env oc lkenv v okV
      cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc (SfAssemblyInvH cfg Ψ)
      (sfAssemblyExtEnv Ψ Γalg) where
  toWhnfCastBLowerCoreH := sfAssembly_whnfLowerCoreH_of_compiled cfg Ψ Γalg hcic
  envFindRt_ok := ha.envFindRt_ok
  nameEq_ok := fun H Fr Δ lps k a b aN bN m Q hm haN hbN hQ => by
    apply has_envRt_d (by mem_spec_d lkEnvRuntimeSpecs)
    obtain ⟨_, _, hu, _, _⟩ := hm
    have hmpzB : LkHeapMpzBoundWf H := by
      rcases hu with ⟨_, _, _, _, _, _, _, _, hmpzB, _⟩; exact hmpzB
    refine ⟨aN, bN, liveNameIn_upNameAt_d hu.to_liveHeapInv hmpzB haN,
      liveNameIn_upNameAt_d hu.to_liveHeapInv hmpzB hbN,
      hQ (if aN = bN then 1#32 else 0#32) fun hne => ?_⟩
    by_cases h : aN = bN
    · exact h
    · rw [ite_eq_right h] at hne; exact absurd rfl hne
  cinfoIsCtor_ok := fun H Fr Δ lps k ci ciV m Q hm hci hQ =>
    has_decl_d (by mem_spec_d lkEnvDeclFullSpecs) _ _ _ _
      (liveHeap_cinfoIsKind_d (sfAssemblyInvH_to_liveHeapInv hm) hci fun r hr =>
        hQ r fun hne => (hr hne).2.2.1 rfl)
  cinfoIsInduct_ok := fun H Fr Δ lps k ci ciV m Q hm hci hQ =>
    has_decl_d (by mem_spec_d lkEnvDeclFullSpecs) _ _ _ _
      (liveHeap_cinfoIsKind_d (sfAssemblyInvH_to_liveHeapInv hm) hci fun r hr =>
        hQ r fun hne => (hr hne).2.1 rfl)
  cinfoIsRec_ok := fun H Fr Δ lps k ci ciV m Q hm hci hQ =>
    has_decl_d (by mem_spec_d lkEnvDeclFullSpecs) _ _ _ _
      (liveHeap_cinfoIsKind_d (sfAssemblyInvH_to_liveHeapInv hm) hci fun r hr =>
        hQ r fun hne => (hr hne).2.2.2 rfl)
  cinfoVal_ok := fun H Fr Δ lps k ci ciV m Q hm hci hQ => by
    apply has_decl_d (by mem_spec_d lkEnvDeclFullSpecs)
    obtain ⟨tag, vp, hc, hmatch⟩ := liveCInfoIn_tag_d hci
    obtain ⟨_, _, _, hfld⟩ := lkLiveHeapInv_ctor_hdr_field (sfAssemblyInvH_to_liveHeapInv hm) hc
    obtain ⟨R0, hR0⟩ := hfld 0 (by simp)
    exact ⟨vp, R0, by simpa using hR0, hQ vp
      (TwoZoneReach.step (TwoZoneReach.root rfl) (Or.inl ⟨tag, [vp], [], hc, List.mem_cons_self⟩))
      (fun _ h => by subst h; exact hmatch.2) (fun _ h => by subst h; exact hmatch.2)
      (fun _ h => by subst h; exact hmatch.2)⟩
  cinfoLparams_ok := fun H Fr Δ lps k ci ciV m Q hm hci hQ => by
    apply has_decl_d (by mem_spec_d lkEnvDeclFullSpecs)
    have hLH := sfAssemblyInvH_to_liveHeapInv hm
    obtain ⟨tag, vp, cv, vobjs, vsc, hcCi, hcVp, ⟨np, lp, tp, hcCv, _, hlp, _⟩⟩ :=
      liveCInfoIn_cval_d hci
    obtain ⟨_, _, _, hfCi⟩ := lkLiveHeapInv_ctor_hdr_field hLH hcCi
    obtain ⟨_, _, _, hfVp⟩ := lkLiveHeapInv_ctor_hdr_field hLH hcVp
    obtain ⟨_, _, _, hfCv⟩ := lkLiveHeapInv_ctor_hdr_field hLH hcCv
    obtain ⟨R1, h1⟩ := hfCi 0 (by simp); obtain ⟨R2, h2⟩ := hfVp 0 (by simp)
    obtain ⟨R3, h3⟩ := hfCv 1 (by simp)
    have h16 : cv + 8#64 + 8#64 = cv + 16#64 := by rw [BitVec.add_assoc]; rfl
    have hr1 : HeapReach H (fun p => p = ci) vp :=
      TwoZoneReach.step (TwoZoneReach.root rfl) (Or.inl ⟨tag, [vp], [], hcCi, List.mem_cons_self⟩)
    have hr2 : HeapReach H (fun p => p = ci) cv :=
      TwoZoneReach.step hr1 (Or.inl ⟨0, cv :: vobjs, vsc, hcVp, List.mem_cons_self⟩)
    have hr3 : HeapReach H (fun p => p = ci) lp :=
      TwoZoneReach.step hr2 (Or.inl ⟨0, [np, lp, tp], [], hcCv,
        List.mem_cons_of_mem _ List.mem_cons_self⟩)
    exact ⟨vp, cv, lp, R1, R2, R3, by simpa using h1, by simpa using h2, by simpa [h16] using h3,
      hQ lp hlp hr3⟩
  cvalName_ok := fun H Fr Δ lps k cvP cv m Q hm ⟨np, lp, tp, hc, hnp, _, _⟩ hQ =>
    has_decl_d (by mem_spec_d lkEnvDeclFullSpecs) _ _ _ _
      (liveHeap_field_d (idx := 0) (sfAssemblyInvH_to_liveHeapInv hm) hc (by simp) (by decide)
        (hQ np hnp (TwoZoneReach.step (TwoZoneReach.root rfl)
          (Or.inl ⟨0, [np, lp, tp], [], hc, List.mem_cons_self⟩))))
  ctorValInduct_ok := fun H Fr Δ lps k cvP cv m Q hm
      ⟨c, ip, cip, npp, nfp, hc, _, hip, _, _, _⟩ hQ =>
    has_decl_d (by mem_spec_d lkEnvDeclFullSpecs) _ _ _ _
      (liveHeap_field_d (idx := 1) (sfAssemblyInvH_to_liveHeapInv hm) hc (by simp) (by decide)
        (hQ ip hip (TwoZoneReach.step (TwoZoneReach.root rfl)
          (Or.inl ⟨0, [c, ip, cip, npp, nfp], _, hc, List.mem_cons_of_mem _ List.mem_cons_self⟩))))
  ctorValNparams_ok := fun H Fr Δ lps k cvP cv m Q hm ⟨_, _, _, npp, _, hc, _, _, _, hnpp, _⟩ hQ =>
    has_decl_d (by mem_spec_d lkEnvDeclFullSpecs) _ _ _ _
      (liveHeap_field_d (idx := 3) (sfAssemblyInvH_to_liveHeapInv hm) hc (by simp) (by decide)
        (hQ npp hnpp))
  ctorValNfields_ok := fun H Fr Δ lps k cvP cv m Q hm ⟨_, _, _, _, nfp, hc, _, _, _, _, hnfp⟩ hQ =>
    has_decl_d (by mem_spec_d lkEnvDeclFullSpecs) _ _ _ _
      (liveHeap_field_d (idx := 4) (sfAssemblyInvH_to_liveHeapInv hm) hc (by simp) (by decide)
        (hQ nfp hnfp))
  inductValCtors_ok := fun H Fr Δ lps k ivP iv m Q hm
      ⟨_, cvp, npp, nip, ap, cp, nnp, hc, _, _, _, _, hcp, _⟩ hQ => by
    apply has_decl_d (by mem_spec_d lkEnvDeclFullSpecs)
    refine liveHeap_field_d (idx := 4) (sfAssemblyInvH_to_liveHeapInv hm) hc (by simp) (by decide)
      (hQ cp hcp (TwoZoneReach.step (TwoZoneReach.root rfl)
        (Or.inl ⟨0, [cvp, npp, nip, ap, cp, nnp], _, hc, by simp⟩)) fun _ hlo => ?_)
    cases hcs : iv.ctors with
    | nil => rw [hcs] at hcp; dsimp only [LiveLpsIn, LkListRealizes] at hcp
             rw [hcp] at hlo; exact absurd hlo (by decide)
    | cons c0 rest => exact ⟨c0, rest, rfl⟩
  inductValHasEta_ok := fun H Fr Δ lps k ivP iv m Q hm ⟨_, _, _, _, _, _, _, hc, _⟩ hQ => by
    apply has_decl_d (by mem_spec_d lkEnvDeclFullSpecs)
    obtain ⟨Rs, hs⟩ := liveHeap_ctor_sc_u8_d (sfAssemblyInvH_to_liveHeapInv hm) hc (k := 5)
      (by simp) (by simp)
    refine ⟨_, Rs, by simpa using hs, hQ _ fun hne => ?_⟩
    cases h : iv.hasEta
    · simp [h] at hne
    · rfl
  inductValHasLargeElim_ok := fun H Fr Δ lps k ivP iv m Q hm ⟨_, _, _, _, _, _, _, hc, _⟩ hQ => by
    apply has_decl_d (by mem_spec_d lkEnvDeclFullSpecs)
    obtain ⟨Rs, hs⟩ := liveHeap_ctor_sc_u8_d (sfAssemblyInvH_to_liveHeapInv hm) hc (k := 6)
      (by simp) (by simp)
    exact ⟨_, Rs, by simpa using hs, hQ _⟩
  recValRules_ok := fun H Fr Δ lps k rvP rv m Q hm ⟨_, _, _, _, _, _, rp, hc, _⟩ hQ =>
    has_decl_d (by mem_spec_d lkEnvDeclFullSpecs) _ _ _ _
      (liveHeap_field_d (idx := 6) (sfAssemblyInvH_to_liveHeapInv hm) hc (by simp) (by decide)
        (hQ rp))
  recValGetMajorInduct_ok := fun _ _ _ _ _ _ _ _ _ hm hrv hlt hQ =>
    sfAssembly_recValMajorInduct_d hm hrv hlt hQ
  recValGetMajorIdx_ok := fun H Fr Δ lps k rvP rv m Q hm hrv hlt hQ => by
    apply has_decl_d (by mem_spec_d lkEnvDeclFullSpecs)
    have hLH := sfAssemblyInvH_to_liveHeapInv hm
    rcases hrv with ⟨_, _, npp, nip, nmp, nminp, _, hc, _, _, hnpp, hnip, hnmp, hnminp, _⟩
    obtain ⟨_, _, _, hfld⟩ := lkLiveHeapInv_ctor_hdr_field hLH hc
    obtain ⟨R1, h1⟩ := hfld 2 (by simp); obtain ⟨R2, h2⟩ := hfld 4 (by simp)
    obtain ⟨R3, h3⟩ := hfld 5 (by simp); obtain ⟨R4, h4⟩ := hfld 3 (by simp)
    have o24 : rvP + 8#64 + BitVec.ofNat 64 (8 * 2) = rvP + 24#64 := by rw [BitVec.add_assoc]; rfl
    have o32 : rvP + 8#64 + BitVec.ofNat 64 (8 * 3) = rvP + 32#64 := by rw [BitVec.add_assoc]; rfl
    have o40 : rvP + 8#64 + BitVec.ofNat 64 (8 * 4) = rvP + 40#64 := by rw [BitVec.add_assoc]; rfl
    have o48 : rvP + 8#64 + BitVec.ofNat 64 (8 * 5) = rvP + 48#64 := by rw [BitVec.add_assoc]; rfl
    let u1 := BitVec.ofNat 64 rv.numParams; let u2 := BitVec.ofNat 64 rv.numMotives
    let u3 := BitVec.ofNat 64 rv.numMinors; let u4 := BitVec.ofNat 64 rv.numIndices
    have hsum :
        (u1 + u2 + u3 + u4).toNat =
          rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices := by
      have h12 : (u1 + u2).toNat = rv.numParams + rv.numMotives := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      have h123 : (u1 + u2 + u3).toNat = rv.numParams + rv.numMotives + rv.numMinors := by
        rw [BitVec.toNat_add, h12, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)]
      rw [BitVec.toNat_add, h123, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
    exact ⟨npp, nmp, nminp, nip, u1, u2, u3, u4, R1, R2, R3, R4,
      by simpa [o24] using h1, by simpa [o40] using h2, by simpa [o48] using h3,
      by simpa [o32] using h4, lkNatSatValAt_of_liveNat_d hLH hnpp (by omega),
      lkNatSatValAt_of_liveNat_d hLH hnmp (by omega),
      lkNatSatValAt_of_liveNat_d hLH hnminp (by omega),
      lkNatSatValAt_of_liveNat_d hLH hnip (by omega), hQ _ hsum⟩
  recValK_ok := fun H Fr Δ lps k rvP rv m Q hm ⟨_, _, _, _, _, _, _, hc, _⟩ hQ => by
    apply has_decl_d (by mem_spec_d lkEnvDeclFullSpecs)
    obtain ⟨Rs, hs⟩ := liveHeap_ctor_sc_u8_d (sfAssemblyInvH_to_liveHeapInv hm) hc (k := 0)
      (by simp) (by simp)
    refine ⟨_, Rs, by simpa using hs, hQ _ fun hne => ?_⟩
    cases h : rv.k
    · simp [h] at hne
    · rfl
  recValNparams_ok := fun H Fr Δ lps k rvP rv m Q hm
      ⟨_, _, npp, _, _, _, _, hc, _, _, hnpp, _⟩ hQ =>
    has_decl_d (by mem_spec_d lkEnvDeclFullSpecs) _ _ _ _
      (liveHeap_field_d (idx := 2) (sfAssemblyInvH_to_liveHeapInv hm) hc (by simp) (by decide)
        (hQ npp hnpp))
  recValNmotives_ok := fun H Fr Δ lps k rvP rv m Q hm
      ⟨_, _, _, _, nmp, _, _, hc, _, _, _, _, hnmp, _⟩ hQ =>
    has_decl_d (by mem_spec_d lkEnvDeclFullSpecs) _ _ _ _
      (liveHeap_field_d (idx := 4) (sfAssemblyInvH_to_liveHeapInv hm) hc (by simp) (by decide)
        (hQ nmp hnmp))
  recValNminors_ok := fun H Fr Δ lps k rvP rv m Q hm
      ⟨_, _, _, _, _, nminp, _, hc, _, _, _, _, _, hnminp, _⟩ hQ =>
    has_decl_d (by mem_spec_d lkEnvDeclFullSpecs) _ _ _ _
      (liveHeap_field_d (idx := 5) (sfAssemblyInvH_to_liveHeapInv hm) hc (by simp) (by decide)
        (hQ nminp hnminp))
  recRuleNfields_ok := fun H Fr Δ lps k rP rV m Q hm ⟨_, nfp, _, hc, _, hnfp, _⟩ hQ =>
    has_decl_d (by mem_spec_d lkEnvDeclFullSpecs) _ _ _ _
      (liveHeap_field_d (idx := 1) (sfAssemblyInvH_to_liveHeapInv hm) hc (by simp) (by decide)
        (hQ nfp hnfp))
  recRuleRhs_ok := fun H Fr Δ lps k rP rV m Q hm ⟨cp, nfp, rp, hc, _, _, hrp⟩ hQ =>
    has_decl_d (by mem_spec_d lkEnvDeclFullSpecs) _ _ _ _
      (liveHeap_field_d (idx := 2) (sfAssemblyInvH_to_liveHeapInv hm) hc (by simp) (by decide)
        (hQ rp hrp (TwoZoneReach.step (TwoZoneReach.root rfl)
          (Or.inl ⟨0, [cp, nfp, rp], [], hc,
            List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩))))
  getRecRuleFor_ok := ha.getRecRuleFor_ok
  isCtorApp_ok := ha.isCtorApp_ok
  isQuotName_ok := ha.isQuotName_ok
  listHead_ok := fun H Fr Δ lps k xs c0 rest m Q hm ⟨hd, tl, hc, hhd, _⟩ hQ => by
    apply has_coreBr_d (by mem_spec_d lkTcCoreBridgeSpecs)
    obtain ⟨_, _, _, hfld⟩ := lkLiveHeapInv_ctor_hdr_field (sfAssemblyInvH_to_liveHeapInv hm) hc
    obtain ⟨R0, h0⟩ := hfld 0 (by simp)
    exact ⟨hd, R0, by simpa using h0, hQ hd hhd
      (TwoZoneReach.step (TwoZoneReach.root rfl)
        (Or.inl ⟨1, [hd, tl], [], hc, List.mem_cons_self⟩))⟩
  listLength_ok := fun H Fr Δ lps k xs m Q hm hxs hQ => by
    apply has_decl_d (by mem_spec_d lkEnvDeclFullSpecs)
    have hLH := sfAssemblyInvH_to_liveHeapInv hm
    obtain ⟨n, hch, hlt⟩ : ∃ n, lkListChainAt n xs m ∧ n < 2 ^ 64 := by
      rcases hxs with ⟨lps0, h1, hlt⟩ | ⟨us0, h2, hlt⟩
      · exact ⟨lps0.length, lkListChainAt_of_realizes_d hLH h1, hlt⟩
      · exact ⟨us0.length, lkListChainAt_of_realizes_d hLH h2, hlt⟩
    refine ⟨n, hch, hQ (BitVec.ofNat 64 n)
      (fun lps0 h1 _ => by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
          lkListChainAt_det_d hch (lkListChainAt_of_realizes_d hLH h1)])
      (fun us0 h2 _ => by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
          lkListChainAt_det_d hch (lkListChainAt_of_realizes_d hLH h2)])⟩
  natToU64Sat_ok := fun _ _ _ _ _ _ _ _ _ hm hn hQ => sfAssembly_whnf_natToU64Sat_d hm hn hQ
  box_ok := fun _ _ _ _ _ _ _ _ _ hlt hQ =>
    has_envRt_d (by mem_spec_d lkEnvRuntimeSpecs) _ _ _ _ (tcConcreteInvH_box hlt hQ)
  exprToNatVal_ok := ha.exprToNatVal_ok
  nameIsNatOp_ok := ha.nameIsNatOp_ok
  reduceNatBinop_ok := ha.reduceNatBinop_ok
  natSucc_ok := ha.natSucc_ok
  litMkNat_ok := ha.litMkNat_ok
  exprMkLit_ok := ha.exprMkLit_ok
  strLitToCtor_ok := ha.strLitToCtor_whnf_ok
  natLitToCtor_ok := ha.natLitToCtor_ok
  exprMkConst_ok := ha.exprMkConst_ok
  exprMkApp_ok := ha.exprMkApp_ok
  exprMkProj_ok := ha.exprMkProj_ok
  mkAppSlice_ok := ha.mkAppSlice_ok
  applyRevArgs_ok := ha.applyRevArgs_ok
  exprInstantiate_ok := ha.exprInstantiate_ok
  exprInstLparams_ok := ha.exprInstLparams_ok

/-- Direct **`13/13`** `SF-D4b` `TcLowerDeepWhnfCastBPartH` on `SfAssemblyInvH` +
`sfAssemblyExtEnv Ψ Γalg`! -/
theorem sfAssembly_tcLowerDeepWhnfPart_of_compiled {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv) (Γalg : Env)
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hr : WhnfRecCicRulesCastB InBound bud env oc lkenv v)
    (hcic : TcLowerCicInvH SfAssemblyFrame InBound bud env oc lkenv v okV
      cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc (SfAssemblyInvH cfg Ψ) cfg.base.M
      (sfAssemblyExtEnv Ψ Γalg))
    (ha : SfAssemblyWhnfAlgExt cfg Ψ Γalg) :
    TcLowerDeepWhnfCastBPartH SfAssemblyFrame InBound bud env oc lkenv v okV
      cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc (SfAssemblyInvH cfg Ψ)
      (sfAssemblyExtEnv Ψ Γalg) :=
  tcLowerDeepWhnfCastBPartH_of_lower hmE hr
    (sfAssembly_whnfLowerExtH_of_compiled cfg Ψ Γalg hcic ha)

end

/-! ## 3. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 tcCheckRuleCastB_forallE_simplified_sort_obstruction
#assert_std3 tcCheckRuleCastB_lam_alpha_obstruction
#assert_std3 obstruct_sfD4a_checkRule19_to_sfC2
#assert_std3 obstruct_hSB_sort7_bounded8
#assert_std3 trExprCastBS_noLetProj_equiv
#assert_std3 liveHeap_ctor_sc_u8_d
#assert_std3 liveHeap_field_d
#assert_std3 liveNameIn_upNameAt_d
#assert_std3 lkListChainAt_of_realizes_d
#assert_std3 lkListChainAt_det_d
#assert_std3 lkAppSpineMem_of_liveExpr_d
#assert_std3 lkMkAppSpine_eq_lkApps_d
#assert_std3 liveCInfoIn_tag_d
#assert_std3 liveCInfoIn_cval_d
#assert_std3 liveHeap_cinfoIsKind_d
#assert_std3 liveHeap_cinfoIsUnsafe_d
#assert_std3 sfVecBuf
#assert_std3 sfAssembly_u64VecAlloc_raw_d
#assert_std3 sfAssembly_u64VecFree_raw_d
#assert_std3 sfAssembly_u64VecFillFwd_d
#assert_std3 sfAssembly_u64VecFillRev_d
#assert_std3 sfAssembly_recValMajorInduct_d
#assert_std3 SfAssemblyWhnfAlgExt
#assert_std3 sfAssembly_whnfLowerExtH_of_compiled
#assert_std3 sfAssembly_tcLowerDeepWhnfPart_of_compiled

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpDeepWhnf
