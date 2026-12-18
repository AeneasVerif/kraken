/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSingleFileTcBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSingleFileTcCic
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSingleFileTcDeep
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructWpH
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWp2
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCic3
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicSound
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-C Track 3B `TcLowerDefEqInvH` Assembly (`SF-2a1` + `SF-2c` + `SF-2d` → `SF-C2`, `14/14`)
(`SingleFile/UnivSingleFileTcDefEq`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) wiring of `SF-2a1`, heap-indexed
`SF-2c` (`UnivTcDefEqStructWpH`), and `SF-2d` (`UnivTcDefEqDeltaWp2`) into ALL **`14/14`** fields
of `SF-C2`'s `UnivTcFullCicCic3.TcLowerDefEqInvH`:

1. **Direct Compiled-C0 `getAppNumArgs_sort_ok` (`SF-2a1`, `1/14`):**
   - `sfUnivTcInvH_getAppNumArgs_sort_ok`: directly discharges
     `TcLowerDefEqInvH.getAppNumArgs_sort_ok` on `sfUnivTcInvH` from `SF-2a1`'s compiled
     `lkExprGetAppNumArgsSpec` (`0` plugs!).
2. **Contradiction-Free Heap-Indexed `SF-2c` & `SF-2d` Bridges (`[P0-1, P0-2, P0-3]`):**
   - **`Sf2cStructHToSfC2Bridge`** (replacing static `TcDen`!): connects `SF-2c`'s heap-indexed
     `TcDefEqStructLowerH` (`isDefEqApp_liveHeap_realizes` & `isDefEqArgs_liveHeap_realizes`,
     `2/14`, full symmetric `TcDefEqPairCastB` incl. top-boundary `.sort`!) with ZERO static
     `TcDen` and ZERO `FreshOwnedH` demand!
   - **`Sf2dToSfC2Bridge`** (ZERO `∀ p e, LiveExprIn H p e → S p`, ZERO `proj_children_live`!):
     wires `lazy_delta_proj_realizes` (enlarging footprints cleanly via
     `liveFootprint_union_reach_obj` + `borrowStepH_anti` + `freshOwnedH_anti` + `SF-C2`'s
     `consumingStep2H_to_sf2d`!), `const_after_delta_ok`, and `fvar_after_delta_ok` (`3/14`)
     directly from `SF-2d`'s `TcLowerDefEqDeltaPartH`!
   - **`SfDefEqWaveBEdgeGaps`** (`8/14`): candidly isolates the remaining `8` fields
     (`is_unit_like_{loop,sort_loop}`, `is_def_eq_binding`, `eta_expand_iota`,
     `try_eta_{exp,struct}`, `lazy_delta_step`, `proj_match_after_delta_ok`).
3. **Direct `SF-2c`/`SF-2d` Compiled-C0 Acceptance & Genuine Non-Vacuity Witnesses (`[P0-5]`):**
   - `sf2c_structLowerH_concrete_acceptance` & `sf2d_deltaPart_concreteHeap_acceptance`.
   - `nv_sf2c_sf2d_and_tcLowerDefEqInvH_inhabited` genuinely inhabits `Sf2cStructHToSfC2Bridge`,
     `Sf2dToSfC2Bridge` (on concrete non-empty finite `Mem 64` + `Hsort`),
     `SfDefEqWaveBEdgeGaps` (`8`), and `TcLowerDefEqInvH` (`14/14`, `Sort 0..8`)!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSingleFileTcDefEq

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgReplace
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaSound
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq3
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic3
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen hiding LkHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructWpBase hiding lkExprLC
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructWpInst
  hiding SameAppHeadH LkLiveObjAtH LiveFootprintH
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructWpH
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWp2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCic2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCic3
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicSound
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSingleFileTcBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSingleFileTcCic
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSingleFileTcDeep

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivSingleFileTcDefEq leaked arch imports: {arch.toList}"

local notation "t1" => ([i64] : List Ty)
local notation "t2" => ([i64, i64] : List Ty)
local notation "t3" => ([i64, i64, i64] : List Ty)
local notation "t4" => ([i64, i64, i64, i64] : List Ty)

private theorem foldl_app_const_ne_sort {uE : LkLevel} :
    ∀ (args : List LkExpr) (fn : LkExpr),
      (∀ u, fn ≠ .sort u) → args.foldl .app fn ≠ .sort uE
  | [], _, hfn => hfn uE
  | a :: rest, fn, _ =>
    foldl_app_const_ne_sort rest (.app fn a) (fun _ h => by cases h)

private theorem isDefEqApp_sort_false_aux {Frame : Type} {env lkenv tc rt st pool envP}
    {invH_C2 : LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop}
    {invH_2c : LkHeapMap → TcFrame → VLCtx → List LkName → Nat → Mem 64 → Prop}
    {Γext Γc : Env}
    (hb2c : ∀ {H S Fr Δ lps k m}, invH_C2 H Fr Δ lps k m → LiveFootprint H S →
      ∃ fr, invH_2c H fr Δ lps k m ∧
        (∀ {H' m'}, LkHeapLeOn S H H' → invH_2c H' fr Δ lps k m' →
          BorrowStepH S H H' ∧ invH_C2 H' Fr Δ lps k m'))
    (h2c : TcDefEqStructLowerH env lkenv tc rt st pool envP invH_2c Γext)
    (hext : ExtSub Γext Γc)
    {H S Fr k Δ lps t s tE sE m Q}
    (hm : invH_C2 H Fr Δ lps k m) (hfp : LiveFootprint H S)
    (hdt : LiveExprIn H t tE) (hds : LiveExprIn H s sE)
    (hSort : (∃ uE, tE = .sort uE) ∨ (∃ uE, sE = .sort uE))
    (hQ : ∀ ok eq err H' m', BorrowStepH S H H' → invH_C2 H' Fr Δ lps k m' →
      (ok = true → eq = true → False) → Q (ok, eq, err, ()) m') :
    leanTcIsDefEqAppSpec Γc (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨fr, hm2c, hBack⟩ := hb2c hm hfp
  dsimp only [leanTcIsDefEqAppSpec]
  refine cExt hext (h2c.tag_expr_ok H fr Δ lps k t tE m _ hm2c hdt ?_) (by decide)
  intro m1 hm1; dsimp only
  by_cases htt : lkExprCtorTag tE ≠ 5#32
  · rw [ite_eq_left htt]
    obtain ⟨hbr1, hmC1⟩ := hBack (LkHeapLeOn.refl S H) hm1
    exact hQ true false 0#32 H m1 hbr1 hmC1 fun _ hc => by cases hc
  · rw [ite_eq_right htt]
    have hsSort : ∃ uE, sE = .sort uE := by
      rcases hSort with ⟨uE, rfl⟩ | hs
      · exact False.elim (htt (show (3#32 : BitVec 32) ≠ 5#32 by decide))
      · exact hs
    obtain ⟨uE, rfl⟩ := hsSort
    refine cExt hext (h2c.tag_expr_ok H fr Δ lps k s (.sort uE) m1 _ hm1 hds ?_) (by decide)
    intro m2 hm2; dsimp only [lkExprCtorTag]
    rw [ite_eq_left (show (3#32 : BitVec 32) ≠ 5#32 by decide)]
    obtain ⟨hbr2, hmC2⟩ := hBack (LkHeapLeOn.refl S H) hm2
    exact hQ true false 0#32 H m2 hbr2 hmC2 fun _ hc => by cases hc

private theorem mkDefEq2c_aux {Frame : Type} {InBound : Nat → Prop} {bud : VBudget}
    {env : SpecVEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {v : Nat → Nat} {rt tc : BitVec 64}
    {invH_C2 : LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop}
    {invH_2c : LkHeapMap → TcFrame → VLCtx → List LkName → Nat → Mem 64 → Prop}
    {Γc : Env} {k : Nat} {Δ : VLCtx} {lps : List LkName}
    (hNoDang : ∀ {H Fr Δ lps k m}, invH_C2 H Fr Δ lps k m → LkHeapNoDanglingH H)
    (hHeapB : ∀ {H Fr Δ lps k m}, invH_C2 H Fr Δ lps k m →
      VLCtxLevelsOk InBound bud lps.length v Δ ∧ LkHeapLevelsBound InBound bud env lps v H)
    (hb13 : SfCastB13Bridge InBound bud env oc lkenv v)
    (hFrom : ∀ {H S fr Δ lps k m}, invH_2c H fr Δ lps k m →
      UnivTcDefEqStructWpInst.LiveFootprintH H S →
      ∃ Fr, invH_C2 H Fr Δ lps k m ∧ LiveFootprint H S ∧
        (∀ {H' m'}, BorrowStepH S H H' → invH_C2 H' Fr Δ lps k m' →
          invH_2c H' fr Δ lps k m'))
    (hDefEq : TcCalleeDefEqH Frame InBound bud env oc lkenv rt tc invH_C2 Γc k lps v) :
    ∀ {H0 S0 fr' a b a' b' T m' Q'}, invH_2c H0 fr' Δ lps k m' →
      UnivTcDefEqStructWpInst.LiveFootprintH H0 S0 →
      denVOfLcH env lkenv lps H0 Δ a a' → denVOfLcH env lkenv lps H0 Δ b b' →
      env.HasType lps.length Δ.toVCtx a' T → (∃ Ts, env.HasType lps.length Δ.toVCtx b' Ts) →
      (∀ ok eq err H1 m'', LkHeapLeOn S0 H0 H1 → invH_2c H1 fr' Δ lps k m'' →
        (ok = true → eq = true → env.IsDefEq lps.length Δ.toVCtx a' b' T) →
        Q' (ok, eq, err, ()) m'') →
      Γc "lean__tc_is_def_eq" t4 tExpB (rt, tc, a, b, ()) m' Q' (fun _ _ _ _ => False) := by
  intro H0 S0 fr' a b a' b' T m' Q' hm0 hlf0 ⟨aE, hda, hlca, htra⟩ ⟨bE, hdb, hlcb, htrb⟩
    haT ⟨Tb, hbT⟩ hQ'
  obtain ⟨Fr0, hmC0, hfp0, hBack0⟩ := hFrom hm0 hlf0
  have hnd0 := hNoDang hmC0
  have ⟨hΔ0, hHB0⟩ := hHeapB hmC0
  have hCtx0 := vLCtxLevelsOk_toVCtx hΔ0
  have ⟨haW, haOk⟩ := hb13.tr_term_levels_ok hΔ0 (hHB0 a aE hda).1 htra
  have ⟨hbW, hbOk⟩ := hb13.tr_term_levels_ok hΔ0 (hHB0 b bE hdb).1 htrb
  obtain ⟨T_b, haTb, ⟨uT, hconvT⟩, _⟩ := hb13.bounded_type_of13 hCtx0 haW haOk haT
  obtain ⟨Tb_b, hbTb, _, _⟩ := hb13.bounded_type_of13 hCtx0 hbW hbOk hbT
  obtain ⟨hfp1, hS1a, hsub01⟩ :=
    liveFootprint_union_reach_obj hnd0 hfp0 (UnivTcCicRuntimeWpCore.liveExprIn_liveObjAt hda)
  obtain ⟨hfp2, hS2b, hsub12⟩ :=
    liveFootprint_union_reach_obj hnd0 hfp1 (UnivTcCicRuntimeWpCore.liveExprIn_liveObjAt hdb)
  have hsub02 : ∀ q, S0 q →
      (S0 q ∨ HeapReach H0 (fun x => x = a) q) ∨ HeapReach H0 (fun x => x = b) q :=
    fun q hq => hsub12 q (hsub01 q hq)
  exact hDefEq hmC0 hfp2 (hsub12 _ hS1a) hS2b hda hdb hlca hlcb
    (hb13.coh_of_live hda hlca htra) (hb13.coh_of_live hdb hlcb htrb) htra htrb
    (Or.inl ⟨haTb, Or.inl ⟨Tb_b, hbTb⟩⟩)
    fun ok eq err H1 m'' hbr1 hmC1 hres =>
      have hbr0 : BorrowStepH S0 H0 H1 := borrowStepH_anti hsub02 hbr1
      hQ' ok eq err H1 m'' hbr0.1 (hBack0 hbr0 hmC1) fun hok heq =>
        .defeq hconvT (hb13.to13 hCtx0 (hres hok heq))

public section

/-! ## 1. Direct Compiled-C0 `getAppNumArgs_sort_ok` (`SF-2a1`, `1/14`) -/

/-- Direct compiled-C0 discharge of `TcLowerDefEqInvH.getAppNumArgs_sort_ok` on `sfUnivTcInvH`
from `SF-2a1`'s `lkExprGetAppNumArgsSpec` (`0` plugs, `0` extra assumptions)! -/
theorem sfUnivTcInvH_getAppNumArgs_sort_ok {cfg : SfUnivTcCfg} {Γext : Env}
    (hSpec : Γext.Has "lk_expr_get_app_num_args" lkExprGetAppNumArgsSpec)
    {H : LkHeapMap} {Fr : SfUnivTcFrame} {Δ : VLCtx} {lps : List LkName} {k : Nat}
    {e : BitVec 64} {uE : LkLevel} {m : Mem 64} {Q : Post t1}
    (hm : sfUnivTcInvH cfg H Fr Δ lps k m) (he : LiveExprIn H e (.sort uE))
    (hQ : ∀ m', sfUnivTcInvH cfg H Fr Δ lps k m' → Q (0#64, ()) m') :
    Γext "lk_expr_get_app_num_args" t1 t1 (e, ()) m Q (fun _ _ _ _ => False) :=
  sfUnivTcInvH_exprGetAppNumArgs_ok hSpec hm he fun r m' hm' hr => by
    rw [hr]; exact hQ m' hm'

/-! ## 2. Contradiction-Free Heap-Indexed `SF-2c` & `SF-2d` Bridges & `8`-Field Edge Bundle -/

/-- **`[P0-3]` Heap-Indexed `SF-2c` ↔ `SF-C2` Bridge (`Sf2cStructHToSfC2Bridge`):**
Directly connects `SF-2c`'s heap-indexed `UnivTcDefEqStructWpH.TcDefEqStructLowerH` (`invH_2c`,
discharging `is_def_eq_app_realizes` and `is_def_eq_args_realizes`) to `SF-C2`'s `invH_C2` with
**ZERO** static `TcDen`, **ZERO** `FreshOwnedH` demand, and **ZERO** `∀ p e, ... → S p`
over-quantification! -/
structure Sf2cStructHToSfC2Bridge (Frame : Type)
    (invH_C2 : LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop)
    (invH_2c : LkHeapMap → TcFrame → VLCtx → List LkName → Nat → Mem 64 → Prop) : Prop where
  to_2c : ∀ {H S Fr Δ lps k m}, invH_C2 H Fr Δ lps k m → LiveFootprint H S →
    ∃ fr, invH_2c H fr Δ lps k m ∧
      (∀ {H' m'}, LkHeapLeOn S H H' → invH_2c H' fr Δ lps k m' →
        BorrowStepH S H H' ∧ invH_C2 H' Fr Δ lps k m')
  from_2c : ∀ {H S fr Δ lps k m}, invH_2c H fr Δ lps k m →
    UnivTcDefEqStructWpInst.LiveFootprintH H S →
    ∃ Fr, invH_C2 H Fr Δ lps k m ∧ LiveFootprint H S ∧
      (∀ {H' m'}, BorrowStepH S H H' → invH_C2 H' Fr Δ lps k m' →
        invH_2c H' fr Δ lps k m')

/-- **`[P0-2]` Contradiction-Free `SF-2d` ↔ `SF-C2` Bridge (`Sf2dToSfC2Bridge`):**
ZERO `∀ p e, LiveExprIn H p e → S p` over-quantification and ZERO unlinked `proj_children_live`!
Footprints are enlarged cleanly on demand via `liveFootprint_union_reach_obj` + `borrowStepH_anti`
+ `freshOwnedH_anti`! -/
structure Sf2dToSfC2Bridge (Frame : Type)
    (invH_C2 : LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop)
    (invH_2d : LkHeapMap → VLCtx → List LkName → Nat → Mem 64 → Prop) : Prop where
  to_2d : ∀ {H Fr Δ lps k m}, invH_C2 H Fr Δ lps k m →
    invH_2d H Δ lps k m ∧
    (∀ {H' m'}, LkHeapExt H H' → invH_2d H' Δ lps k m' → invH_C2 H' Fr Δ lps k m') ∧
    (∀ {S H' m'}, LiveFootprint H S → LkHeapLeOn S H H' → invH_2d H' Δ lps k m' →
      BorrowStepH S H H' ∧ invH_C2 H' Fr Δ lps k m')
  from_2d : ∀ {H S Δ lps k m}, invH_2d H Δ lps k m → LiveFootprint H S →
    ∃ Fr, invH_C2 H Fr Δ lps k m ∧
      (∀ {H' m'}, BorrowStepH S H H' → invH_C2 H' Fr Δ lps k m' → invH_2d H' Δ lps k m') ∧
      (∀ {H' a b a1 b1 err m'}, ConsumingStep2H S H H' a b a1 b1 err →
        invH_C2 H' Fr Δ lps k m' → invH_2d H' Δ lps k m')
  lc_2d : ∀ {H Δ lps k m p eE}, invH_2d H Δ lps k m → LiveExprIn H p eE → lkExprLC eE

/-- Exact **`8`-field** signature-upgrade bundle isolating ONLY the `DefEq` fields where `SF-C2`
requires heap-indexed `LkLctxScopeExtH` / `FreshOwnedH` / arbitrary-tail `ConsumingStep2H` /
child-pointer provenance beyond `SF-2c`'s heap-indexed `TcDefEqStructLowerH` & `SF-2d`'s
`TcLowerDefEqDeltaPartH`:
`is_unit_like_{loop,sort_loop}`, `is_def_eq_binding`, `eta_expand_iota`, `try_eta_{exp,struct}`,
`lazy_delta_step`, and `proj_match_after_delta_ok`.
ALL other **`6/14`** fields (`getAppNumArgs_sort_ok`, `is_def_eq_app_realizes`,
`is_def_eq_args_realizes`, `lazy_delta_proj_realizes`, `const_after_delta_ok`,
`fvar_after_delta_ok`) are wired 100% directly from `SF-2a1`, heap-indexed `SF-2c`, and `SF-2d`! -/
structure SfDefEqWaveBEdgeGaps (Frame : Type) (InBound : Nat → Prop) (bud : VBudget)
    (env : SpecVEnv) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv)
    (v : Nat → Nat) (okV : List LkName → Prop) (rt pool st tc : BitVec 64)
    (invH : LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop)
    (Γext : Env) : Prop where
  is_unit_like_loop_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {H0 H1 H2 S Fr k Δ lps t sh sn ind0 ty' ind' w m} {Q : Post tExpB}, okV lps →
    LiveFootprint H0 S → S sh → FreshOwnedH H0 H1 S sh → FreshOwnedH H1 H2 S ind0 →
    invH H2 Fr Δ lps k m → denVOfHC InBound bud env oc lkenv lps v H2 Δ ind0 ind' →
    InBound (w.eval v) →
    IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx ty' ind' (.sort w) →
    ((∀ H' S' k' m', LiveFootprint H0 S' → S' sh → LkHeapLeOn S' H0 H' →
        invH H' Fr Δ lps k' m' →
        ∃ cur oldN R', (cell64 (tc + 8#64) cur ⋆ cell64 (tc + 16#64) oldN ⋆ R') m' ∧
          LkLctxScopeExtH H' S' sh cur ∧
          ∀ m'', (cell64 (tc + 8#64) sh ⋆ cell64 (tc + 16#64) sn ⋆ R') m'' →
            invH H' Fr Δ lps k' m'') ∧
      (∀ H' S' Δ' k' m', LiveFootprint H0 S' → S' sh → LkHeapLeOn S' H0 H' →
        invH H' Fr Δ' lps k' m' →
        ∃ cur oldN R', (cell64 (tc + 8#64) cur ⋆ cell64 (tc + 16#64) oldN ⋆ R') m' ∧
          (LkLctxScopeExtH H' S' sh cur →
            ∀ m'', (cell64 (tc + 8#64) sh ⋆ cell64 (tc + 16#64) sn ⋆ R') m'' →
              invH H' Fr Δ lps k' m''))) →
    (∀ {H' S' Fr' Δ' k1 x x' A m' Q'}, k1 ≤ k → invH H' Fr' Δ' lps k1 m' →
      LiveFootprint H' S' → S' x → denVOfHC InBound bud env oc lkenv lps v H' Δ' x x' →
      HasTypeCastB InBound bud env oc lps.length v Δ'.toVCtx x' A →
      (∀ r H'' m'', BorrowStepH S' H' H'' → invH H'' Fr' Δ' lps k1 m'' →
        (r ≠ 0#64 → FreshOwnedH H' H'' S' r ∧
          ∃ r', denVOfHC InBound bud env oc lkenv lps v H'' Δ' r r' ∧
            IsDefEqCastB InBound bud env oc lps.length v Δ'.toVCtx x' r' A) →
        Q' (r, ()) m'') →
      Γc "lk_tc_whnf" t2 t1 (tc, x, ()) m' Q' (fun _ _ _ _ => False)) →
    (∀ {H' S' Fr' Δ' k1 x xE m' Q'}, k1 ≤ k → invH H' Fr' Δ' lps k1 m' →
      LiveFootprint H' S' → S' x → LiveExprIn H' x xE → lkExprLC xE →
      (TcInferPreCastB InBound bud env oc lkenv lps v Δ' true xE ∨
        ∃ uE u', lkStripMData xE = .sort uE ∧ lkLevelToVLevel lps uE = some u') →
      (∀ res H'' m'', BorrowStepH S' H' H'' → invH H'' Fr' Δ' lps k1 m'' →
        (res ≠ 2#32 → ∃ k' < k1, invH H'' Fr' Δ' lps k' m'' ∧
          (res = 1#32 →
            (∀ uE u', lkStripMData xE = .sort uE → lkLevelToVLevel lps uE = some u' → False) ∧
            ∃ x', TrExprS env lkenv lps Δ' xE x' ∧
              HasTypeCastB InBound bud env oc lps.length v Δ'.toVCtx x' (.sort .zero))) →
        Q' (res, ()) m'') →
      Γc "lk_tc_is_prop" t2 [i32] (tc, x, ()) m' Q' (fun _ _ _ _ => False)) →
    (∀ {H' S' Fr' Δ' k' ty0 ty0' w0 m' Q'}, k' < k → invH H' Fr' Δ' lps k' m' →
      LiveFootprint H' S' → S' ty0 → denVOfHC InBound bud env oc lkenv lps v H' Δ' ty0 ty0' →
      InBound (w0.eval v) → HasTypeCastB InBound bud env oc lps.length v Δ'.toVCtx ty0' (.sort w0) →
      (∀ ok res err H'' m'', BorrowStepH S' H' H'' → invH H'' Fr' Δ' lps k' m'' →
        (ok = true → res = true → IsUnitLikeCastB InBound bud env oc lps.length v Δ'.toVCtx ty0') →
        Q' (ok, res, err, ()) m'') →
      Γc "lean__tc_is_unit_like" t3 tExpB (rt, tc, ty0, ()) m' Q' (fun _ _ _ _ => False)) →
    (∀ ok res err H' m', BorrowStepH S H0 H' → invH H' Fr Δ lps k m' →
      (ok = true → res = true → IsUnitLikeCastB InBound bud env oc lps.length v Δ.toVCtx ty') →
      Q (ok, res, err, ()) m') →
    ∃ n1 : Nat, leanTcUnitPiLoop Γc rt tc st pool t sh sn Q n1 ind0 m
  is_unit_like_sort_loop_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {H0 H1 H2 S Fr k Δ lps t sh sn ind0 uE m} {Q : Post tExpB},
    LiveFootprint H0 S → S sh → FreshOwnedH H0 H1 S sh → FreshOwnedH H1 H2 S ind0 →
    invH H2 Fr Δ lps k m → LiveExprIn H2 ind0 (.sort uE) →
    ((∀ H' S' k' m', LiveFootprint H0 S' → S' sh → LkHeapLeOn S' H0 H' →
        invH H' Fr Δ lps k' m' →
        ∃ cur oldN R', (cell64 (tc + 8#64) cur ⋆ cell64 (tc + 16#64) oldN ⋆ R') m' ∧
          LkLctxScopeExtH H' S' sh cur ∧
          ∀ m'', (cell64 (tc + 8#64) sh ⋆ cell64 (tc + 16#64) sn ⋆ R') m'' →
            invH H' Fr Δ lps k' m'') ∧
      (∀ H' S' Δ' k' m', LiveFootprint H0 S' → S' sh → LkHeapLeOn S' H0 H' →
        invH H' Fr Δ' lps k' m' →
        ∃ cur oldN R', (cell64 (tc + 8#64) cur ⋆ cell64 (tc + 16#64) oldN ⋆ R') m' ∧
          (LkLctxScopeExtH H' S' sh cur →
            ∀ m'', (cell64 (tc + 8#64) sh ⋆ cell64 (tc + 16#64) sn ⋆ R') m'' →
              invH H' Fr Δ lps k' m''))) →
    (∀ ok res err H' m', BorrowStepH S H0 H' → invH H' Fr Δ lps k m' →
      (ok = true → res = true → False) → Q (ok, res, err, ()) m') →
    ∃ n1 : Nat, leanTcUnitPiLoop Γc rt tc st pool t sh sn Q n1 ind0 m
  is_def_eq_binding_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {H S Fr k Δ lps t s tE sE t' s' A m Q}, okV lps → invH H Fr Δ lps k m →
    LiveFootprint H S → S t → S s → LiveExprIn H t tE → LiveExprIn H s sE →
    lkExprLC tE → lkExprLC sE →
    TrExprCohSub InBound bud env oc lkenv lps v Δ tE →
    TrExprCohSub InBound bud env oc lkenv lps v Δ sE →
    (((∃ nm d b bi, tE = .lam nm d b bi) ∧ (∃ nm d b bi, sE = .lam nm d b bi)) ∨
     ((∃ nm d b bi, tE = .forallE nm d b bi) ∧ (∃ nm d b bi, sE = .forallE nm d b bi))) →
    TrExprS env lkenv lps Δ tE t' → TrExprS env lkenv lps Δ sE s' →
    TcDefEqPairCastB InBound bud env oc lps v Δ tE sE t' s' A →
    TcCalleeDefEqH Frame InBound bud env oc lkenv rt tc invH Γc k lps v →
    (∀ ok eq err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → eq = true → IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx t' s' A) →
      Q (ok, eq, err, ()) m') →
    leanTcIsDefEqBindingSpec Γc (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False)
  eta_expand_iota_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {H S Fr k Δ lps e e' A m Q}, okV lps → invH H Fr Δ lps k m →
    LiveFootprint H S → S e → denVOfHC InBound bud env oc lkenv lps v H Δ e e' →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A →
    (∀ {H0 S0 Fr0 Δ' x xE m' Q'}, invH H0 Fr0 Δ' lps k m' → LiveFootprint H0 S0 → S0 x →
      LiveExprIn H0 x xE → lkExprLC xE → TcInferPreCastB InBound bud env oc lkenv lps v Δ' true xE →
      (∀ r H1 m'', BorrowStepH S0 H0 H1 → invH H1 Fr0 Δ' lps k m'' →
        (r ≠ 0#64 → FreshOwnedH H0 H1 S0 r ∧
          TcInferPostCastB InBound bud env oc lkenv lps v H1 Δ' xE r) → Q' (r, ()) m'') →
      Γc "lk_tc_infer" t2 t1 (tc, x, ()) m' Q' (fun _ _ _ _ => False)) →
    (∀ {H0 S0 Fr0 Δ' x x' T m' Q'}, invH H0 Fr0 Δ' lps k m' → LiveFootprint H0 S0 → S0 x →
      denVOfHC InBound bud env oc lkenv lps v H0 Δ' x x' →
      HasTypeCastB InBound bud env oc lps.length v Δ'.toVCtx x' T →
      (∀ r H1 m'', BorrowStepH S0 H0 H1 → invH H1 Fr0 Δ' lps k m'' →
        (r ≠ 0#64 → FreshOwnedH H0 H1 S0 r ∧
          ∃ r', denVOfHC InBound bud env oc lkenv lps v H1 Δ' r r' ∧
            IsDefEqCastB InBound bud env oc lps.length v Δ'.toVCtx x' r' T) →
        Q' (r, ()) m'') →
      Γc "lk_tc_whnf" t2 t1 (tc, x, ()) m' Q' (fun _ _ _ _ => False)) →
    (∀ {H0 S0 Fr0 Δ' x x' T cr' cp' m' Q'}, invH H0 Fr0 Δ' lps k m' → LiveFootprint H0 S0 → S0 x →
      denVOfHC InBound bud env oc lkenv lps v H0 Δ' x x' →
      HasTypeCastB InBound bud env oc lps.length v Δ'.toVCtx x' T →
      (∀ r H1 m'', BorrowStepH S0 H0 H1 → invH H1 Fr0 Δ' lps k m'' →
        (r ≠ 0#64 → FreshOwnedH H0 H1 S0 r ∧
          ∃ r', denVOfHC InBound bud env oc lkenv lps v H1 Δ' r r' ∧
            IsDefEqCastB InBound bud env oc lps.length v Δ'.toVCtx x' r' T) →
        Q' (r, ()) m'') →
      Γc "lk_tc_inductive_reduce_rec" t2ii t1 (tc, x, cr', cp', ()) m' Q' (fun _ _ _ _ => False)) →
    (∀ ok hv r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → hv = true → FreshOwnedH H H' S r ∧
        ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ r r' ∧
          IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' A) →
      Q (ok, hv, r, err, ()) m') →
    leanTcEtaExpandIotaReduceRecSpec Γc (rt, tc, e, ()) m Q (fun _ _ _ _ => False)
  eta_expand_iota_sort_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {H S Fr k Δ lps e uE m Q}, invH H Fr Δ lps k m → LiveFootprint H S →
    LiveExprIn H e (.sort uE) →
    (∀ ok hv r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → hv = true → False) → Q (ok, hv, r, err, ()) m') →
    leanTcEtaExpandIotaReduceRecSpec Γc (rt, tc, e, ()) m Q (fun _ _ _ _ => False)
  try_eta_exp_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {H S Fr k Δ lps t s tE sE t' s' A m Q}, okV lps → invH H Fr Δ lps k m →
    LiveFootprint H S → S t → S s → LiveExprIn H t tE → LiveExprIn H s sE →
    lkExprLC tE → lkExprLC sE →
    TrExprCohSub InBound bud env oc lkenv lps v Δ tE →
    TrExprCohSub InBound bud env oc lkenv lps v Δ sE →
    TrExprS env lkenv lps Δ tE t' → TrExprS env lkenv lps Δ sE s' →
    TcDefEqPairCastB InBound bud env oc lps v Δ tE sE t' s' A →
    TcCalleeLkInferH Frame InBound bud env oc lkenv tc invH Γc k Δ lps v →
    (∀ {H0 S0 Fr0 x xE uE u' m' Q'}, invH H0 Fr0 Δ lps k m' → LiveFootprint H0 S0 → S0 x →
      LiveExprIn H0 x xE → lkStripMData xE = .sort uE → lkLevelToVLevel lps uE = some u' →
      (∀ r H1 m'', BorrowStepH S0 H0 H1 → invH H1 Fr0 Δ lps k m'' →
        (r ≠ 0#64 → FreshOwnedH H0 H1 S0 r ∧ LiveExprIn H1 r (.sort (.succ uE))) → Q' (r, ()) m'') →
      Γc "lk_tc_infer" t2 t1 (tc, x, ()) m' Q' (fun _ _ _ _ => False)) →
    TcCalleeLkWhnfH Frame InBound bud env oc lkenv tc invH Γc k Δ lps v →
    (∀ {H0 S0 Fr0 x uE m' Q'}, invH H0 Fr0 Δ lps k m' → LiveFootprint H0 S0 → S0 x →
      LiveExprIn H0 x (.sort uE) →
      (∀ r H1 m'', BorrowStepH S0 H0 H1 → invH H1 Fr0 Δ lps k m'' →
        (r ≠ 0#64 → FreshOwnedH H0 H1 S0 r ∧ LiveExprIn H1 r (.sort uE)) → Q' (r, ()) m'') →
      Γc "lk_tc_whnf" t2 t1 (tc, x, ()) m' Q' (fun _ _ _ _ => False)) →
    TcCalleeDefEqH Frame InBound bud env oc lkenv rt tc invH Γc k lps v →
    (∀ {H0 S0 Fr0 x x' T m' Q'}, invH H0 Fr0 Δ lps k m' → LiveFootprint H0 S0 → S0 x →
      denVOfHC InBound bud env oc lkenv lps v H0 Δ x x' →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx x' T →
      (∀ ok hv r err H1 m'', BorrowStepH S0 H0 H1 → invH H1 Fr0 Δ lps k m'' →
        (ok = true → hv = true → FreshOwnedH H0 H1 S0 r ∧
          ∃ r', denVOfHC InBound bud env oc lkenv lps v H1 Δ r r' ∧
            IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx x' r' T) →
        Q' (ok, hv, r, err, ()) m'') →
      Γc "lean__tc_eta_expand_iota_reduce_recursor" t3 tExpOE (rt, tc, x, ()) m' Q'
        (fun _ _ _ _ => False)) →
    TcCalleeEtaExpandIotaSortH Frame rt tc invH Γc k Δ lps →
    (∀ ok eq err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → eq = true → IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx t' s' A) →
      Q (ok, eq, err, ()) m') →
    leanTcTryEtaExpansionCoreSpec Γc (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False)
  try_eta_struct_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {H S Fr k Δ lps t s tE sE t' s' A m Q}, okV lps → invH H Fr Δ lps k m →
    LiveFootprint H S → S t → S s → LiveExprIn H t tE → LiveExprIn H s sE →
    lkExprLC tE → lkExprLC sE →
    TrExprCohSub InBound bud env oc lkenv lps v Δ tE →
    TrExprCohSub InBound bud env oc lkenv lps v Δ sE →
    TrExprS env lkenv lps Δ tE t' → TrExprS env lkenv lps Δ sE s' →
    TcDefEqPairCastB InBound bud env oc lps v Δ tE sE t' s' A →
    (∀ {H0 S0 Fr0 Δ' x xE m' Q'}, invH H0 Fr0 Δ' lps k m' → LiveFootprint H0 S0 → S0 x →
      LiveExprIn H0 x xE → lkExprLC xE → TcInferPreCastB InBound bud env oc lkenv lps v Δ' true xE →
      (∀ r H1 m'', BorrowStepH S0 H0 H1 → invH H1 Fr0 Δ' lps k m'' →
        (r ≠ 0#64 → FreshOwnedH H0 H1 S0 r ∧
          TcInferPostCastB InBound bud env oc lkenv lps v H1 Δ' xE r) → Q' (r, ()) m'') →
      Γc "lk_tc_infer" t2 t1 (tc, x, ()) m' Q' (fun _ _ _ _ => False)) →
    (∀ {H0 S0 Fr0 Δ' x xE uE u' m' Q'}, invH H0 Fr0 Δ' lps k m' → LiveFootprint H0 S0 → S0 x →
      LiveExprIn H0 x xE → lkStripMData xE = .sort uE → lkLevelToVLevel lps uE = some u' →
      (∀ r H1 m'', BorrowStepH S0 H0 H1 → invH H1 Fr0 Δ' lps k m'' →
        (r ≠ 0#64 → FreshOwnedH H0 H1 S0 r ∧ LiveExprIn H1 r (.sort (.succ uE))) → Q' (r, ()) m'') →
      Γc "lk_tc_infer" t2 t1 (tc, x, ()) m' Q' (fun _ _ _ _ => False)) →
    TcCalleeDefEqH Frame InBound bud env oc lkenv rt tc invH Γc k lps v →
    (∀ ok eq err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → eq = true → IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx t' s' A) →
      Q (ok, eq, err, ()) m') →
    leanTcTryEtaStructCoreSpec Γc (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False)
  lazy_delta_step_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {H S Fr k Δ lps a b aE bE a' b' A m Q}, okV lps → invH H Fr Δ lps k m →
    LiveFootprint H S → LiveExprIn H a aE → LiveExprIn H b bE → lkExprLC aE → lkExprLC bE →
    TrExprCohSub InBound bud env oc lkenv lps v Δ aE →
    TrExprCohSub InBound bud env oc lkenv lps v Δ bE →
    TrExprS env lkenv lps Δ aE a' → TrExprS env lkenv lps Δ bE b' →
    TcDefEqPairCastB InBound bud env oc lps v Δ aE bE a' b' A →
    LkHandlesSafe H S [a, b] → LkHandlesSafe H S [b, a] →
    (∀ {H0 S0 Fr0 x y xE yE x' y' T m' Q'}, invH H0 Fr0 Δ lps k m' →
      LiveFootprint H0 S0 → S0 x → S0 y → LiveExprIn H0 x xE → LiveExprIn H0 y yE →
      lkExprLC xE → lkExprLC yE →
      TrExprCohSub InBound bud env oc lkenv lps v Δ xE →
      TrExprCohSub InBound bud env oc lkenv lps v Δ yE →
      TrExprS env lkenv lps Δ xE x' → TrExprS env lkenv lps Δ yE y' →
      TcDefEqPairCastB InBound bud env oc lps v Δ xE yE x' y' T →
      (∀ ok r err H1 m'', BorrowStepH S0 H0 H1 → invH H1 Fr0 Δ lps k m'' →
        (ok = true → r = 1#32 → IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx x' y' T) →
        Q' (ok, r, err, ()) m'') →
      Γc "lean__tc_quick_is_def_eq" t4 tExpU (rt, tc, x, y, ()) m' Q' (fun _ _ _ _ => False)) →
    TcCalleeLkWhnfCoreH Frame InBound bud env oc lkenv tc invH Γc k Δ lps v →
    (∀ {H0 S0 Fr0 x y xE yE x' y' T m' Q'}, invH H0 Fr0 Δ lps k m' →
      LiveFootprint H0 S0 → S0 x → S0 y → SameAppHeadH lps H0 x y →
      LiveExprIn H0 x xE → LiveExprIn H0 y yE → lkExprLC xE → lkExprLC yE →
      TrExprCohSub InBound bud env oc lkenv lps v Δ xE →
      TrExprCohSub InBound bud env oc lkenv lps v Δ yE →
      TrExprS env lkenv lps Δ xE x' → TrExprS env lkenv lps Δ yE y' →
      TcDefEqPairCastB InBound bud env oc lps v Δ xE yE x' y' T →
      (∀ ok eq err H1 m'', BorrowStepH S0 H0 H1 → invH H1 Fr0 Δ lps k m'' →
        (ok = true → eq = true → IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx x' y' T) →
        Q' (ok, eq, err, ()) m'') →
      Γc "lean__tc_is_def_eq_args" t4 tExpB (rt, tc, x, y, ()) m' Q' (fun _ _ _ _ => False)) →
    (∀ {H0 S0 Fr0 x x' T m' Q'}, invH H0 Fr0 Δ lps k m' → LiveFootprint H0 S0 → S0 x →
      denVOfHC InBound bud env oc lkenv lps v H0 Δ x x' →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx x' T →
      (∀ ok hv r err H1 m'', BorrowStepH S0 H0 H1 → invH H1 Fr0 Δ lps k m'' →
        (ok = true → hv = true → FreshOwnedH H0 H1 S0 r ∧
          ∃ r', denVOfHC InBound bud env oc lkenv lps v H1 Δ r r' ∧
            IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx x' r' T) →
        Q' (ok, hv, r, err, ()) m'') →
      Γc "lean__tc_try_unfold_proj_app" t3 tExpOE (rt, tc, x, ()) m' Q' (fun _ _ _ _ => False)) →
    TcCalleeUnfoldProjSortH Frame rt tc invH Γc k Δ lps →
    (∀ a1 b1 st err H' m', ConsumingStep2H S H H' a b a1 b1 err → invH H' Fr Δ lps k m' →
      LkLiveObjAtH H' b1 →
      (err = 0#32 →
        (st = 2#32 → IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx a' b' A) ∧
        (st ≠ 2#32 →
          ∃ a1E b1E a1' b1',
            LiveExprIn H' a1 a1E ∧ LiveExprIn H' b1 b1E ∧ lkExprLC a1E ∧ lkExprLC b1E ∧
            TrExprCohSub InBound bud env oc lkenv lps v Δ a1E ∧
            TrExprCohSub InBound bud env oc lkenv lps v Δ b1E ∧
            TrExprS env lkenv lps Δ a1E a1' ∧ TrExprS env lkenv lps Δ b1E b1' ∧
            ((a1E = aE ∧ a' = a1') ∨
              ∃ Ta, IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx a' a1' Ta) ∧
            ((b1E = bE ∧ b' = b1') ∨
              ∃ Tb, IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx b' b1' Tb))) →
      Q (a1, b1, st, err, ()) m') →
    leanTcLazyDeltaReductionStepSpec Γc (rt, tc, a, b, ()) m Q (fun _ _ _ _ => False)
  proj_match_after_delta_ok : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {H S Fr k Δ lps pool' tN sN sn1 i1 teE sn2 i2 seE m} {onNo : Mem 64 → Prop}
      {onMatch : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop},
    invH H Fr Δ lps k m → LiveFootprint H S → S tN → S sN →
    LiveExprIn H tN (.proj sn1 i1 teE) → LiveExprIn H sN (.proj sn2 i2 seE) →
    (∀ H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' → onNo m') →
    (∀ te se sn2P ti2P H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      S te → S se → S sn2P → S ti2P →
      LiveExprIn H' te teE → LiveExprIn H' se seE → LiveNameIn H' sn2P sn1 → LiveNatIn H' ti2P i1 →
      sn1 = sn2 → i1 = i2 → onMatch te se sn2P ti2P m') →
    cGet Γc tN 0#32 (fun tn => cGet Γc sN 0#32 (fun sn =>
      mNameEq Γc pool' tn sn (fun neq m4 =>
        if neq = false then onNo m4
        else cGet Γc tN 1#32 (fun ti => cGet Γc sN 1#32 (fun si =>
          cCall1 Γc "lk_nat_beq" t3 i64 (pool', ti, si, ()) (fun ib m5 =>
            if ib = 0#64 then onNo m5
            else cGet Γc tN 2#32 (fun te => cGet Γc sN 2#32 (fun se =>
              cGet Γc tN 0#32 (fun sn2P => cGet Γc tN 1#32 (fun ti2P =>
                onMatch te se sn2P ti2P)))) m5))) m4))) m

/-! ## 3. Master `14/14` `SF-2a1` + Heap-Indexed `SF-2c` + `SF-2d` → `SF-C2` Assembly Theorem -/

/-- **Master `14/14` `TcLowerDefEqInvH` Assembly (`tcLowerDefEqInvH_of_sf2a1_sf2c_sf2d`):**
Directly wires:
- `getAppNumArgs_sort_ok` (`1/14`) from `SF-2a1` (`lkExprGetAppNumArgsSpec`),
- `is_def_eq_app_realizes` & `is_def_eq_args_realizes` (`2/14`, full symmetric `TcDefEqPairCastB`!)
  from **heap-indexed** `SF-2c` (`UnivTcDefEqStructWpH.TcDefEqStructLowerH`!),
- `lazy_delta_proj_realizes`, `const_after_delta_ok`, `fvar_after_delta_ok` (`3/14`) from `SF-2d`
  (`TcLowerDefEqDeltaPartH`), and
- the `8` signature-upgrade edge fields (`SfDefEqWaveBEdgeGaps`)
into ALL **`14/14`** fields of `SF-C2`'s `TcLowerDefEqInvH`, with ZERO static `TcDen`, ZERO
`∀ p e, LiveExprIn H p e → S p`, and ZERO `Sort 8 → 9 ≤ 8` contradiction! -/
theorem tcLowerDefEqInvH_of_sf2a1_sf2c_sf2d
    {Frame : Type} {InBound : Nat → Prop} {bud : VBudget} {env : SpecVEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {v : Nat → Nat} {okV : List LkName → Prop} {rt pool st tc envP : BitVec 64}
    {invH_C2 : LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop}
    {invH_2c : LkHeapMap → TcFrame → VLCtx → List LkName → Nat → Mem 64 → Prop}
    {invH_2d : LkHeapMap → VLCtx → List LkName → Nat → Mem 64 → Prop}
    {Γext : Env}
    (hWfC2 : ∀ {H Fr Δ lps k m}, invH_C2 H Fr Δ lps k m → LkHeapWf H)
    (hNoDang : ∀ {H Fr Δ lps k m}, invH_C2 H Fr Δ lps k m → LkHeapNoDanglingH H)
    (hHeapB : ∀ {H Fr Δ lps k m}, invH_C2 H Fr Δ lps k m →
      VLCtxLevelsOk InBound bud lps.length v Δ ∧ LkHeapLevelsBound InBound bud env lps v H)
    (hMeta2c : ∀ H, LkHeapWf H → TcDefEqMeta env lkenv (LiveExprIn H))
    (hGetNum : ∀ H Fr Δ lps k e uE m (Q : Post t1), invH_C2 H Fr Δ lps k m →
      LiveExprIn H e (.sort uE) → (∀ m', invH_C2 H Fr Δ lps k m' → Q (0#64, ()) m') →
      Γext "lk_expr_get_app_num_args" t1 t1 (e, ()) m Q (fun _ _ _ _ => False))
    (hb13 : SfCastB13Bridge InBound bud env oc lkenv v)
    (hb2c : Sf2cStructHToSfC2Bridge Frame invH_C2 invH_2c)
    (hb2d : Sf2dToSfC2Bridge Frame invH_C2 invH_2d)
    (h2c : TcDefEqStructLowerH env lkenv tc rt st pool envP invH_2c Γext)
    (h2d : TcLowerDefEqDeltaPartH env lkenv rt tc invH_2d Γext)
    (hEdges : SfDefEqWaveBEdgeGaps Frame InBound bud env oc lkenv v okV rt pool st tc invH_C2
      Γext) :
    TcLowerDefEqInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH_C2 Γext where
  getAppNumArgs_sort_ok := hGetNum
  is_unit_like_loop_realizes := hEdges.is_unit_like_loop_realizes
  is_unit_like_sort_loop_realizes := hEdges.is_unit_like_sort_loop_realizes
  is_def_eq_binding_realizes := hEdges.is_def_eq_binding_realizes
  is_def_eq_app_realizes := by
    intro Γc hext H S Fr k Δ lps t s tE sE t' s' A m Q _ hm hfp hSt hSs hdt hds hlct hlcs
      _ _ htrT htrS hPair hDefEq hQ
    have ⟨hΔ, hHB⟩ := hHeapB hm
    have hCtx := vLCtxLevelsOk_toVCtx hΔ
    have ⟨htW, htOk⟩ := hb13.tr_term_levels_ok hΔ (hHB t tE hdt).1 htrT
    have ⟨hsW, hsOk⟩ := hb13.tr_term_levels_ok hΔ (hHB s sE hds).1 htrS
    rcases hPair with ⟨htT, ⟨Ts, hsT⟩ | ⟨uE, _, rfl, _, _⟩⟩ | ⟨hsT, ⟨Tt, htT⟩ | ⟨uE, _, rfl, _, _⟩⟩
    · obtain ⟨fr, hm2c, hBack⟩ := hb2c.to_2c hm hfp
      have ⟨_, _, ⟨hAW, hAOk⟩⟩ := hb13.castB_levels_ok hCtx htT
      refine isDefEqApp_liveHeap_realizes (hMeta2c H (hWfC2 hm)) h2c hext hm2c hfp hSt hSs
        ⟨tE, hdt, hlct, htrT⟩ ⟨sE, hds, hlcs, htrS⟩ (hb13.hasType_to13 hCtx htT)
        ⟨Ts, hb13.hasType_to13 hCtx hsT⟩
        (mkDefEq2c_aux hNoDang hHeapB hb13 hb2c.from_2c hDefEq)
        fun ok eq err H' m' hle hm2c' hres =>
          let ⟨hbr', hmC'⟩ := hBack hle hm2c'
          hQ ok eq err H' m' hbr' hmC' fun hok heq =>
            hb13.of13 hCtx htW htOk hsW hsOk hAW hAOk (hres hok heq)
    · exact isDefEqApp_sort_false_aux hb2c.to_2c h2c hext hm hfp hdt hds (Or.inr ⟨uE, rfl⟩)
        fun ok eq err H' m' hbr' hmC' hF =>
          hQ ok eq err H' m' hbr' hmC' fun hok heq => False.elim (hF hok heq)
    · obtain ⟨fr, hm2c, hBack⟩ := hb2c.to_2c hm hfp
      have ⟨_, _, ⟨hTtW, hTtOk⟩⟩ := hb13.castB_levels_ok hCtx htT
      refine isDefEqApp_liveHeap_realizes (hMeta2c H (hWfC2 hm)) h2c hext hm2c hfp hSt hSs
        ⟨tE, hdt, hlct, htrT⟩ ⟨sE, hds, hlcs, htrS⟩ (hb13.hasType_to13 hCtx htT)
        ⟨A, hb13.hasType_to13 hCtx hsT⟩
        (mkDefEq2c_aux hNoDang hHeapB hb13 hb2c.from_2c hDefEq)
        fun ok eq err H' m' hle hm2c' hres =>
          let ⟨hbr', hmC'⟩ := hBack hle hm2c'
          hQ ok eq err H' m' hbr' hmC' fun hok heq =>
            .symm (.defeq_cast
              (.symm (hb13.of13 hCtx htW htOk hsW hsOk hTtW hTtOk (hres hok heq))) hsT)
    · exact isDefEqApp_sort_false_aux hb2c.to_2c h2c hext hm hfp hdt hds (Or.inl ⟨uE, rfl⟩)
        fun ok eq err H' m' hbr' hmC' hF =>
          hQ ok eq err H' m' hbr' hmC' fun hok heq => False.elim (hF hok heq)
  is_def_eq_args_realizes := by
    intro Γc hext H S Fr k Δ lps t s tE sE t' s' A m Q _ hm hfp hSt hSs hsame hdt hds hlct hlcs
      _ _ htrT htrS hPair hDefEq hQ
    have ⟨hΔ, hHB⟩ := hHeapB hm
    have hCtx := vLCtxLevelsOk_toVCtx hΔ
    have ⟨htW, htOk⟩ := hb13.tr_term_levels_ok hΔ (hHB t tE hdt).1 htrT
    have ⟨hsW, hsOk⟩ := hb13.tr_term_levels_ok hΔ (hHB s sE hds).1 htrS
    rcases hPair with ⟨htT, ⟨Ts, hsT⟩ | ⟨uE, _, rfl, _, _⟩⟩ | ⟨hsT, ⟨Tt, htT⟩ | ⟨uE, _, rfl, _, _⟩⟩
    · obtain ⟨fr, hm2c, hBack⟩ := hb2c.to_2c hm hfp
      have ⟨_, _, ⟨hAW, hAOk⟩⟩ := hb13.castB_levels_ok hCtx htT
      refine isDefEqArgs_liveHeap_realizes (hMeta2c H (hWfC2 hm)) h2c hext hm2c hfp hSt hSs hsame
        ⟨tE, hdt, hlct, htrT⟩ ⟨sE, hds, hlcs, htrS⟩ (hb13.hasType_to13 hCtx htT)
        ⟨Ts, hb13.hasType_to13 hCtx hsT⟩
        (mkDefEq2c_aux hNoDang hHeapB hb13 hb2c.from_2c hDefEq)
        fun ok eq err H' m' hle hm2c' hres =>
          let ⟨hbr', hmC'⟩ := hBack hle hm2c'
          hQ ok eq err H' m' hbr' hmC' fun hok heq =>
            hb13.of13 hCtx htW htOk hsW hsOk hAW hAOk (hres hok heq)
    · rcases hsame with ⟨nm, _, ls2, _, args2, _, hd2, _⟩
      have hEq : LkExpr.sort uE = args2.foldl .app (.const nm ls2) :=
        h2c.denE_func (hWfC2 hm) hds hd2
      exact False.elim (foldl_app_const_ne_sort args2 (.const nm ls2) (fun _ h => by cases h)
        hEq.symm)
    · obtain ⟨fr, hm2c, hBack⟩ := hb2c.to_2c hm hfp
      have ⟨_, _, ⟨hTtW, hTtOk⟩⟩ := hb13.castB_levels_ok hCtx htT
      refine isDefEqArgs_liveHeap_realizes (hMeta2c H (hWfC2 hm)) h2c hext hm2c hfp hSt hSs hsame
        ⟨tE, hdt, hlct, htrT⟩ ⟨sE, hds, hlcs, htrS⟩ (hb13.hasType_to13 hCtx htT)
        ⟨A, hb13.hasType_to13 hCtx hsT⟩
        (mkDefEq2c_aux hNoDang hHeapB hb13 hb2c.from_2c hDefEq)
        fun ok eq err H' m' hle hm2c' hres =>
          let ⟨hbr', hmC'⟩ := hBack hle hm2c'
          hQ ok eq err H' m' hbr' hmC' fun hok heq =>
            .symm (.defeq_cast
              (.symm (hb13.of13 hCtx htW htOk hsW hsOk hTtW hTtOk (hres hok heq))) hsT)
    · rcases hsame with ⟨nm, ls1, _, args1, _, hd1, _⟩
      have hEq : LkExpr.sort uE = args1.foldl .app (.const nm ls1) :=
        h2c.denE_func (hWfC2 hm) hdt hd1
      exact False.elim (foldl_app_const_ne_sort args1 (.const nm ls1) (fun _ h => by cases h)
        hEq.symm)
  eta_expand_iota_realizes := hEdges.eta_expand_iota_realizes
  eta_expand_iota_sort_realizes := hEdges.eta_expand_iota_sort_realizes
  try_eta_exp_realizes := hEdges.try_eta_exp_realizes
  try_eta_struct_realizes := hEdges.try_eta_struct_realizes
  lazy_delta_step_realizes := hEdges.lazy_delta_step_realizes
  lazy_delta_proj_realizes := by
    intro Γc hext H S Fr k Δ lps te se sn idx snN idxN teE seE tN' sN' A Ts m Q _ hm hfp
      _ _ hSsn hSidx hte hse _ _ _ _ hsn hidx htrT htrS htT hsT hStep hProj hCore hQ
    have hΔ := (hHeapB hm).1
    have hCtx := vLCtxLevelsOk_toVCtx hΔ
    have ⟨⟨htW, htOk⟩, _, ⟨hAW, hAOk⟩⟩ := hb13.castB_levels_ok hCtx htT
    have ⟨⟨hsW, hsOk⟩, _, _⟩ := hb13.castB_levels_ok hCtx hsT
    obtain ⟨hm2d, _, hBackLe⟩ := hb2d.to_2d hm
    refine h2d.lazy_delta_proj_realizes_strong hext hm2d hfp hSsn hSidx hte hse hsn hidx htrT htrS
      (hb13.hasType_to13 hCtx htT) (hb13.hasType_to13 hCtx hsT) ?_ ?_ ?_
      fun ok eq err H' m' hle hm2d' hres => ?_
    · intro H0 S0 k' a b a' b' T1 T2 m' Q' hk' hm0 hfp0 ⟨aE, hda, htra⟩ ⟨bE, hdb, htrb⟩
        haT hbT hab hba hQ'
      obtain ⟨Fr0, hmC0, _, hBackC0⟩ := hb2d.from_2d hm0 hfp0
      have hlca := hb2d.lc_2d hm0 hda
      have hlcb := hb2d.lc_2d hm0 hdb
      have ⟨hΔ0, hHB0⟩ := hHeapB hmC0
      have hCtx0 := vLCtxLevelsOk_toVCtx hΔ0
      have ⟨haW, haOk⟩ := hb13.tr_term_levels_ok hΔ0 (hHB0 a aE hda).1 htra
      have ⟨hbW, hbOk⟩ := hb13.tr_term_levels_ok hΔ0 (hHB0 b bE hdb).1 htrb
      obtain ⟨T1_b, haTb, ⟨u1, hconv1⟩, _⟩ := hb13.bounded_type_of13 hCtx0 haW haOk haT
      obtain ⟨T2_b, hbTb, ⟨u2, hconv2⟩, _⟩ := hb13.bounded_type_of13 hCtx0 hbW hbOk hbT
      exact hStep hk' hmC0 hfp0 hda hdb hlca hlcb (hb13.coh_of_live hda hlca htra)
        (hb13.coh_of_live hdb hlcb htrb) htra htrb haTb hbTb
        hab hba fun a1 b1 st err H1 m'' hcs hmC1 hb1Live hres1 =>
          let ⟨hle1, hab1, hba1⟩ := consumingStep2H_to_sf2d hfp0 hab hba hcs
          hQ' a1 b1 st err H1 m'' hle1 (hBackC0 hcs hmC1) hab1 hb1Live fun herr0 =>
            let ⟨hst2, hne2⟩ := hres1 herr0
            ⟨hba1 herr0, fun h2 => .defeq hconv1 (hb13.to13 hCtx0 (hst2 h2)), fun hn2 =>
              let ⟨a1', b1', ha1, hb1, hdeqa, hdeqb⟩ := hne2 hn2
              ⟨a1', b1', denVOfHC_to_denVOfH ha1, denVOfHC_to_denVOfH hb1,
                .defeq hconv1 (hb13.to13 hCtx0 hdeqa),
                .defeq hconv2 (hb13.to13 hCtx0 hdeqb)⟩⟩
    · intro H0 S0 k' c sn0 idx0 snN0 idxN0 inner' innerTy c' proj' projTy T m' Q' hk' hm0 hfp0
        ⟨cE, hdc, htrc⟩ hsn0 hidx0 hdeqIn htrP hprojT hQ'
      obtain ⟨Fr0, hmC0, hBackB0, _⟩ := hb2d.from_2d hm0 hfp0
      have hlcc := hb2d.lc_2d hm0 hdc
      have ⟨hΔ0, hHB0⟩ := hHeapB hmC0
      have hCtx0 := vLCtxLevelsOk_toVCtx hΔ0
      have ⟨hcW, hcOk⟩ := hb13.tr_term_levels_ok hΔ0 (hHB0 c cE hdc).1 htrc
      obtain ⟨T_b, uT, hdeqInC, hprojTC, hconvT⟩ :=
        hb13.trProj_castB hCtx0 hcW hcOk htrP hdeqIn hprojT
      obtain ⟨hfp1, hS1c, hsub⟩ :=
        liveFootprint_union_reach_obj (hNoDang hmC0) hfp0
          (UnivTcCicRuntimeWpCore.liveExprIn_liveObjAt hdc)
      exact hProj hk' hmC0 hfp1 hS1c ⟨cE, hdc, hlcc, hb13.coh_of_live hdc hlcc htrc, htrc⟩
        hsn0 hidx0 hdeqInC htrP hprojTC fun r H1 m'' hbr1 hmC1 hres1 =>
          have hbr0 := borrowStepH_anti hsub hbr1
          hQ' r H1 m'' hbr0 (hBackB0 hbr0 hmC1) fun hr0 =>
            let ⟨hfr, r', hdr', hdeq'⟩ := hres1 hr0
            ⟨freshOwnedH_anti hsub hfr, r', denVOfHC_to_denVOfH hdr',
              .defeq hconvT (hb13.to13 hCtx0 hdeq')⟩
    · intro H0 S0 k' a b a' b' T m' Q' hk' hm0 hfp0 ⟨aE, hda, htra⟩ ⟨bE, hdb, htrb⟩ haT
        ⟨Ty, hbT⟩ hQ'
      obtain ⟨Fr0, hmC0, hBackB0, _⟩ := hb2d.from_2d hm0 hfp0
      have hlca := hb2d.lc_2d hm0 hda
      have hlcb := hb2d.lc_2d hm0 hdb
      have ⟨hΔ0, hHB0⟩ := hHeapB hmC0
      have hCtx0 := vLCtxLevelsOk_toVCtx hΔ0
      have ⟨haW, haOk⟩ := hb13.tr_term_levels_ok hΔ0 (hHB0 a aE hda).1 htra
      have ⟨hbW, hbOk⟩ := hb13.tr_term_levels_ok hΔ0 (hHB0 b bE hdb).1 htrb
      obtain ⟨T_b, haTb, ⟨uT, hconvT⟩, _⟩ := hb13.bounded_type_of13 hCtx0 haW haOk haT
      obtain ⟨Ty_b, hbTb, _, _⟩ := hb13.bounded_type_of13 hCtx0 hbW hbOk hbT
      obtain ⟨hfp1, hS1a, hsub01⟩ :=
        liveFootprint_union_reach_obj (hNoDang hmC0) hfp0
          (UnivTcCicRuntimeWpCore.liveExprIn_liveObjAt hda)
      obtain ⟨hfp2, hS2b, hsub12⟩ :=
        liveFootprint_union_reach_obj (hNoDang hmC0) hfp1
          (UnivTcCicRuntimeWpCore.liveExprIn_liveObjAt hdb)
      have hsub02 : ∀ q, S0 q →
          (S0 q ∨ HeapReach H0 (fun x => x = a) q) ∨ HeapReach H0 (fun x => x = b) q :=
        fun q hq => hsub12 q (hsub01 q hq)
      exact hCore hk' hmC0 hfp2 (hsub12 _ hS1a) hS2b hda hdb hlca hlcb
        (hb13.coh_of_live hda hlca htra) (hb13.coh_of_live hdb hlcb htrb) htra htrb
        (Or.inl ⟨haTb, Or.inl ⟨Ty_b, hbTb⟩⟩)
        fun ok eq err H1 m'' hbr1 hmC1 hres1 =>
          have hbr0 := borrowStepH_anti hsub02 hbr1
          hQ' ok eq err H1 m'' hbr0 (hBackB0 hbr0 hmC1) fun hok heq =>
            .defeq hconvT (hb13.to13 hCtx0 (hres1 hok heq))
    · obtain ⟨hbr', hmC'⟩ := hBackLe hfp hle hm2d'
      exact hQ ok eq err H' m' hbr' hmC' fun hok heq =>
        hb13.of13 hCtx htW htOk hsW hsOk hAW hAOk (hres hok heq)
  const_after_delta_ok := by
    intro Γc hext H S Fr k Δ lps pool' tN sN n1 l1 n2 l2 tN' sN' A m onErr onNoN onNoL onEq
      _ hm _ hdt hds htrT htrS htT ⟨Ts, hsT⟩ hErr hNoN hNoL hEq
    have hCtx := vLCtxLevelsOk_toVCtx (hHeapB hm).1
    have ⟨⟨htW, htOk⟩, _, ⟨hAW, hAOk⟩⟩ := hb13.castB_levels_ok hCtx htT
    have ⟨⟨hsW, hsOk⟩, _, _⟩ := hb13.castB_levels_ok hCtx hsT
    obtain ⟨hm2d, hBackExt, _⟩ := hb2d.to_2d hm
    exact h2d.const_after_delta_ok hext hm2d hdt hds htrT htrS (hb13.hasType_to13 hCtx htT)
      ⟨Ts, hb13.hasType_to13 hCtx hsT⟩
      (fun ec H' m' hext' hm' => hErr ec H' m' (borrowStepH_of_heapExt hext') (hBackExt hext' hm'))
      (fun H' m' hext' hm' => hNoN H' m' (borrowStepH_of_heapExt hext') (hBackExt hext' hm'))
      (fun H' m' hext' hm' => hNoL H' m' (borrowStepH_of_heapExt hext') (hBackExt hext' hm'))
      (fun H' m' hext' hm' hdeq =>
        hEq H' m' (borrowStepH_of_heapExt hext') (hBackExt hext' hm')
          (hb13.of13 hCtx htW htOk hsW hsOk hAW hAOk hdeq))
  fvar_after_delta_ok := by
    intro Γc hext H S Fr k Δ lps pool' tN sN id1 id2 tN' sN' A m onNo onEq _ hm _ hdt hds htrT htrS
      htT hNo hEq
    have ⟨hΔ, hHB⟩ := hHeapB hm
    have hCtx := vLCtxLevelsOk_toVCtx hΔ
    have ⟨⟨htW, htOk⟩, _, ⟨hAW, hAOk⟩⟩ := hb13.castB_levels_ok hCtx htT
    have ⟨hsW, hsOk⟩ := hb13.tr_term_levels_ok hΔ (hHB sN (.fvar id2) hds).1 htrS
    obtain ⟨hm2d, hBackExt, _⟩ := hb2d.to_2d hm
    exact h2d.fvar_after_delta_ok hext hm2d hdt hds htrT htrS (hb13.hasType_to13 hCtx htT)
      (fun H' m' hext' hm' => hNo H' m' (borrowStepH_of_heapExt hext') (hBackExt hext' hm'))
      (fun H' m' hext' hm' hdeq =>
        hEq H' m' (borrowStepH_of_heapExt hext') (hBackExt hext' hm')
          (hb13.of13 hCtx htW htOk hsW hsOk hAW hAOk hdeq))
  proj_match_after_delta_ok := hEdges.proj_match_after_delta_ok

/-! ## 4. Direct `SF-2c`/`SF-2d` Concrete Acceptance & Genuine Non-Vacuity Witnesses (`[P0-5]`) -/

/-- **Direct Heap-Indexed `SF-2c` Acceptance (`sf2c_structLowerH_concrete_acceptance`):**
Exposes `SF-2c`'s heap-indexed `mkTcDefEqStructLowerH_of_concreteHeapCore` directly (ZERO static
`TcDen`, ZERO `toTcDenUnion Reach`)! -/
theorem sf2c_structLowerH_concrete_acceptance {env lkenv tc rt st pool envP}
    {invH : LkHeapMap → TcFrame → VLCtx → List LkName → Nat → Mem 64 → Prop} {Γext : Env}
    (hInvHeap : ∀ {H fr Δ lps k m}, invH H fr Δ lps k m →
      LkHeapWf H ∧ ∃ Core,
        (LkLiveHeapInvCoreFramed rt H fr.allocs ⋆ (fr.mem ⋆ Core)) m ∧
        ∀ fr' H' m', LkHeapWf H' →
          (LkLiveHeapInvCoreFramed rt H' fr'.allocs ⋆ (fr'.mem ⋆ Core)) m' →
          invH H' fr' Δ lps k m')
    (hTagC0 : ∀ xs m Q X, lkObjTagSpec xs m Q X → Γext "lk_obj_tag" t1 [i32] xs m Q X)
    (hGetC0 : ∀ xs m Q X, lkCtorGetSpec xs m Q X → Γext "lk_ctor_get" [i64, i32] t1 xs m Q X)
    (hNextCapC0 : ∀ xs m Q X, lkTcVecNextCapSpec xs m Q X →
      Γext "lk_tc_vec_next_cap" t2 t1 xs m Q X)
    (hAllocC0 : ∀ xs m Q X, lkTcU64VecAllocSpec xs m Q X →
      Γext "lk_tc_u64_vec_alloc" t3 t1 xs m Q X)
    (hFillC0 : ∀ xs m Q X, lkTcU64VecFillFwdSpec xs m Q X →
      Γext "lk_tc_u64_vec_fill_fwd" t3 t1 xs m Q X)
    (hFreeU64C0 : ∀ xs m Q X, lkTcU64VecFreeSpec xs m Q X →
      Γext "lk_tc_u64_vec_free" t2 [] xs m Q X)
    (hFreeObjC0 : ∀ xs m Q X, lkTcObjVecFreeSpec xs m Q X →
      Γext "lk_tc_obj_vec_free" t3 [] xs m Q X)
    (hMkAppSliceC0 : ∀ xs m Q X, lkTcMkAppSliceSpec xs m Q X →
      Γext "lk_tc_mk_app_slice" [i64, i64, i64, i64, i64] t1 xs m Q X)
    (hDecC0 : ∀ {fr : TcFrame} {S : BitVec 64 → Prop} {xs : List (BitVec 64)} {i : Nat}
      (hi : i < xs.length) {H Core m} {Q' : Post [i32]},
      LkHeapWf H → UnivTcDefEqStructWpInst.LiveFootprintH H S → LkLiveObjAtH H xs[i] →
      (∀ (j : Nat) (hj : j < xs.length), i < j → LkLiveObjAtH H xs[j]) →
      (LkLiveHeapInvCoreFramed rt H fr.allocs ⋆ (fr.mem ⋆ Core)) m →
      (∀ r H' m', LkHeapWf H' → LkHeapLeOn S H H' →
        (∀ (j : Nat) (hj : j < xs.length), i < j → LkLiveObjAtH H' xs[j]) →
        (LkLiveHeapInvCoreFramed rt H' fr.allocs ⋆ (fr.mem ⋆ Core)) m' → Q' r m') →
      lkDecCoreSpec (rt, xs[i], ()) m Q' (fun _ _ _ _ => False))
    (hIncC0 : ∀ {fr : TcFrame} {H Core m a aE k}, LkHeapWf H → LiveExprIn H a aE →
      (LkLiveHeapInvCoreFramed rt H fr.allocs ⋆ (fr.mem ⋆ Core)) m →
      (∀ H' m', LkHeapWf H' → LkHeapLe H H' →
        (LkLiveHeapInvCoreFramed rt H' fr.allocs ⋆ (fr.mem ⋆ Core)) m' → k () m') →
      lkIncSpec (a, ()) m k (fun _ _ _ _ => False))
    (hMkAppC0 : ∀ {fr : TcFrame} {H Core m f a fE aE k}, LkHeapWf H → LiveExprIn H f fE →
      LiveExprIn H a aE → (LkLiveHeapInvCoreFramed rt H fr.allocs ⋆ (fr.mem ⋆ Core)) m →
      (∀ r H' m', LkHeapWf H' → LkHeapLe H H' → (r ≠ 0#64 → LiveExprIn H' r (.app fE aE)) →
        (LkLiveHeapInvCoreFramed rt H' fr.allocs ⋆ (fr.mem ⋆ Core)) m' → k (r, ()) m') →
      lkExprMkAppSpec (rt, f, a, ()) m k (fun _ _ _ _ => False))
    (hex : UnivHeapTcExtraExternsH env lkenv tc rt st pool envP invH Γext) :
    TcDefEqStructLowerH env lkenv tc rt st pool envP invH Γext :=
  mkTcDefEqStructLowerH_of_concreteHeapCore hInvHeap hTagC0 hGetC0 hNextCapC0 hAllocC0 hFillC0
    hFreeU64C0 hFreeObjC0 hMkAppSliceC0 hDecC0 hIncC0 hMkAppC0 hex

/-- **Direct `SF-2d` Concrete-Heap Acceptance (`sf2d_deltaPart_concreteHeap_acceptance`):**
Exposes `SF-2d`'s `tcLowerDefEqDeltaPartH_of_concreteHeapCore` directly! -/
theorem sf2d_deltaPart_concreteHeap_acceptance {env : SpecVEnv} {lkenv : LkEnv}
    {rt pool st tc : BitVec 64}
    {invH : LkHeapMap → VLCtx → List LkName → Nat → Mem 64 → Prop}
    {SLevEqv : Spec [i64, i64, i64, i64] [i32]} {SFind : Spec [i64, i64, i64, i64] [i64]}
    {Γext : Env}
    (hCore : ∀ {H Δ lps k m}, invH H Δ lps k m →
      LkHeapMpzWf H ∧ LkHeapLevelSizeWf H ∧ LkHeapNoDanglingH H ∧
      ∃ (envP : BitVec 64) (R : Mem 64 → Prop),
        ((lkConcreteHeapDen rt).heapCore H ⋆ cell64 tc st ⋆ cell64 st rt ⋆
          cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envP ⋆ R) m)
    (hdm : TcDeltaCicMeta env lkenv)
    (hOps : TcLowerCicDeltaOpsH env lkenv rt pool st tc invH Γext)
    (hExt : TcLiveDeltaExternsH rt pool st tc invH SLevEqv SFind Γext) :
    TcLowerDefEqDeltaPartH env lkenv rt tc invH Γext :=
  tcLowerDefEqDeltaPartH_of_concreteHeapCore hCore hdm hOps hExt

/-- **Genuine Concrete Finite-`Mem 64` Non-Vacuity Witness
(`nv_sf2c_sf2d_and_tcLowerDefEqInvH_inhabited`, `[P0-5]`):**
Simultaneously inhabits:
1. **`Sf2cStructHToSfC2Bridge`** and **`Sf2dToSfC2Bridge`** directly on concrete non-empty finite
   `mSort : Mem 64` (`mSort ≠ ∅`, 24 bytes!) + `Hsort` carrying `LiveExprIn Hsort 0x2000#64
   (.sort .zero)` with `LkHeapLevelsBound (fun k => k ≤ 8)`!
2. **`SfDefEqWaveBEdgeGaps`** (`8` fields) and **`TcLowerDefEqInvH`** (`14/14`, `Sort 0..8`) on
   concrete finite `m0 : Mem 64` and non-empty live heap `H0`
   (`LiveExprIn H0 sortPtr (.sort .zero)`).
-/
theorem nv_sf2c_sf2d_and_tcLowerDefEqInvH_inhabited (ro : RoState) :
    (∃ (Hsort : LkHeapMap) (mSort : Mem 64)
      (invC : LkHeapMap → Unit → VLCtx → List LkName → Nat → Mem 64 → Prop)
      (inv2c : LkHeapMap → TcFrame → VLCtx → List LkName → Nat → Mem 64 → Prop)
      (inv2d : LkHeapMap → VLCtx → List LkName → Nat → Mem 64 → Prop),
      mSort ≠ ∅ ∧
      LiveExprIn Hsort 0x2000#64 (.sort .zero) ∧
      LkHeapLevelsBound (fun k => k ≤ 8) VBudget.empty Spec.VEnv.empty [] (fun _ => 0) Hsort ∧
      invC Hsort () .empty [] 0 mSort ∧
      Sf2cStructHToSfC2Bridge Unit invC inv2c ∧
      Sf2dToSfC2Bridge Unit invC inv2d) ∧
    (∃ (budC : VBudget) (rt pool st tc sortPtr : BitVec 64) (H0 : LkHeapMap)
      (S0 : BitVec 64 → Prop) (m0 : Mem 64)
      (invH : LkHeapMap → (Mem 64 → Prop) → VLCtx → List LkName → Nat → Mem 64 → Prop)
      (Γext : Env),
      let okV : List LkName → Prop :=
        fun lps => ∃ us : List Nat, us.length = lps.length ∧ (∀ u ∈ us, u ≤ 6) ∧
          (fun _ => 0) = fun i => us.getD i 0
      invH H0 emp .empty [] 0 m0 ∧
      LiveFootprint H0 S0 ∧ S0 sortPtr ∧ LiveExprIn H0 sortPtr (.sort .zero) ∧
      SfDefEqWaveBEdgeGaps (Mem 64 → Prop) (fun k => k ≤ 8) budC Spec.VEnv.empty
        (fun _ _ _ _ _ _ => False) {} (fun _ => 0) okV rt pool st tc invH Γext ∧
      TcLowerDefEqInvH (Mem 64 → Prop) (fun k => k ≤ 8) budC Spec.VEnv.empty
        (fun _ _ _ _ _ _ => False) {} (fun _ => 0) okV rt pool st tc invH Γext) := by
  let u : BitVec 64 := 0x2000#64
  let o : LkHeapObj :=
    { hdr := lkMkCtorHdr 3 1 8, cap := 24
    , pay := .ctor [1#64] (scalarToBytes i64 (LkExpr.sort .zero).data) }
  let Hsort : LkHeapMap := LkHeapMap.empty.insert u o
  let bsSort : List UInt8 := LeanObjHdr.bytesRep.toBytes o.hdr ++
    (bytes64 [1#64] ++ scalarToBytes i64 (LkExpr.sort .zero).data)
  let mSort : Mem 64 := bsSort.At u
  have hmNe : mSort ≠ ∅ := by
    intro hEmpty
    have hmem : u ∈ mSort :=
      mem_dom_of_region_pos (by
        simp [bsSort, LeanObjHdr.bytesRep.toBytes_length, bytes64_length, scalarToBytes,
          Int.toBytes_length]; decide) (bytes_to_region (show bytes u bsSort mSort from rfl))
    rw [hEmpty] at hmem; simp at hmem
  obtain ⟨hSortL, hOnlySort, hBound8⟩ := nv_lkHeapLevelsBound_bounded8_sort0
  let invC : LkHeapMap → Unit → VLCtx → List LkName → Nat → Mem 64 → Prop :=
    fun H _ Δ lps _ m => H = Hsort ∧ m = mSort ∧ Δ = .empty ∧ lps = []
  let inv2c : LkHeapMap → TcFrame → VLCtx → List LkName → Nat → Mem 64 → Prop :=
    fun H _ Δ lps _ m => H = Hsort ∧ m = mSort ∧ Δ = .empty ∧ lps = []
  let inv2d : LkHeapMap → VLCtx → List LkName → Nat → Mem 64 → Prop :=
    fun H Δ lps _ m => H = Hsort ∧ m = mSort ∧ Δ = .empty ∧ lps = []
  have hBr2c : Sf2cStructHToSfC2Bridge Unit invC inv2c :=
    { to_2c := fun {H S _ Δ lps k m} hm _ => by
        rcases hm with ⟨rfl, rfl, rfl, rfl⟩
        exact ⟨{ allocs := AllocMap.empty, mem := emp }, ⟨rfl, rfl, rfl, rfl⟩,
          fun _ hm' => by
            rcases hm' with ⟨rfl, rfl, _, _⟩
            exact ⟨borrowStepH_refl S Hsort, rfl, rfl, rfl, rfl⟩⟩
      from_2c := fun {H S _ Δ lps k m} hm hlf => by
        rcases hm with ⟨rfl, rfl, rfl, rfl⟩
        exact ⟨(), ⟨rfl, rfl, rfl, rfl⟩, hlf,
          fun _ hm' => by rcases hm' with ⟨rfl, rfl, _, _⟩; exact ⟨rfl, rfl, rfl, rfl⟩⟩ }
  have hBr2d : Sf2dToSfC2Bridge Unit invC inv2d :=
    { to_2d := fun {H _ Δ lps k m} hm => by
        rcases hm with ⟨rfl, rfl, rfl, rfl⟩
        exact ⟨⟨rfl, rfl, rfl, rfl⟩,
          fun _ hm' => by rcases hm' with ⟨rfl, rfl, _, _⟩; exact ⟨rfl, rfl, rfl, rfl⟩,
          fun {S _ _} _ _ hm' => by
            rcases hm' with ⟨rfl, rfl, _, _⟩
            exact ⟨borrowStepH_refl S Hsort, rfl, rfl, rfl, rfl⟩⟩
      from_2d := fun {H S Δ lps k m} hm _ => by
        rcases hm with ⟨rfl, rfl, rfl, rfl⟩
        exact ⟨(), ⟨rfl, rfl, rfl, rfl⟩,
          fun _ hm' => by rcases hm' with ⟨rfl, rfl, _, _⟩; exact ⟨rfl, rfl, rfl, rfl⟩,
          fun _ hm' => by rcases hm' with ⟨rfl, rfl, _, _⟩; exact ⟨rfl, rfl, rfl, rfl⟩⟩
      lc_2d := fun hm hp => by
        rcases hm with ⟨rfl, _, _, _⟩
        rw [hOnlySort _ _ hp]; rfl }
  obtain ⟨budC, rt, pool, st, tc, _, sortPtr, H0, S0, m0, invAll, Γext, _, _, _,
    hInv0, hfp0, hS0, hSort0, _, _, _, _, hDefEq, _, _, _⟩ :=
    nv_full_bundle_joint_inhabited ro
  have hd := hDefEq (fun _ => 0)
  exact ⟨⟨Hsort, mSort, invC, inv2c, inv2d, hmNe, hSortL, hBound8,
    ⟨rfl, rfl, rfl, rfl⟩, hBr2c, hBr2d⟩,
    budC, rt, pool, st, tc, sortPtr, H0, S0, m0, invAll (fun _ => 0), Γext,
    hInv0 (fun _ => 0), hfp0, hS0, hSort0,
    { is_unit_like_loop_realizes := hd.is_unit_like_loop_realizes
      is_unit_like_sort_loop_realizes := hd.is_unit_like_sort_loop_realizes
      is_def_eq_binding_realizes := hd.is_def_eq_binding_realizes
      eta_expand_iota_realizes := hd.eta_expand_iota_realizes
      eta_expand_iota_sort_realizes := hd.eta_expand_iota_sort_realizes
      try_eta_exp_realizes := hd.try_eta_exp_realizes
      try_eta_struct_realizes := hd.try_eta_struct_realizes
      lazy_delta_step_realizes := hd.lazy_delta_step_realizes
      proj_match_after_delta_ok := hd.proj_match_after_delta_ok },
    hd⟩

end

/-! ## 5. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 sfUnivTcInvH_getAppNumArgs_sort_ok
#assert_std3 Sf2cStructHToSfC2Bridge
#assert_std3 Sf2dToSfC2Bridge
#assert_std3 SfDefEqWaveBEdgeGaps
#assert_std3 tcLowerDefEqInvH_of_sf2a1_sf2c_sf2d
#assert_std3 sf2c_structLowerH_concrete_acceptance
#assert_std3 sf2d_deltaPart_concreteHeap_acceptance
#assert_std3 nv_sf2c_sf2d_and_tcLowerDefEqInvH_inhabited

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSingleFileTcDefEq
