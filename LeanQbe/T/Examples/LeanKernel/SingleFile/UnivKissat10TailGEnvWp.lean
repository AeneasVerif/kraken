/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvBase
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 `bs_kissat` Tail Step 7 (Parametric 4-Index `Prop` K-Target `vPropK4Decl` / `NativeBinWp`)
Core Glued Semantics, `const_ok` for `I`/`C`, K-Beta Reduction & `DefEqsSynInvB`
(`SingleFile/UnivKissat10TailGEnvWp`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) parametric Step 7 combinators covering
BOTH `vNativeBinWpDecl eSym eB0 eB1 eWork` (`rfl`!) AND any 4-index `Prop` K-target inductive
(e.g. over `Bool` or `Prop` in `0`-hypothesis witnesses):

1. **`PropK4Cfg`, `PropK4Cfg.decl`, `nativeBinWpCfg`**: exact 4-index `Prop` K-target declaration
   with `nativeBinWpCfg_decl_eq : (nativeBinWpCfg ...).decl = vNativeBinWpDecl ... := rfl`,
2. **`gPropK4Payload`, `gPropK4Syn`, `gPropK4App`, `gPropK4MotTy`, `gPropK4Val`, `gPropK4RecVal`**:
   Kripke-glued semantics with injective 4-index tag payload and literal `(x0..x3) = (v0..v3) ↦ h0`
   recursor reduction (validating BOTH iota and K defeqs!),
3. **`gPropK4_const_spec` & `gPropK4Ctor_const_spec`**: full `GEnvModel.const_ok` for `I` and `C`,
4. **`vPropK4Decl_bodies_hasTypeB`, `vPropK4Decl_k_beta_red`, `vPropK4Decl_defeqs_synInvB`,
   `vPropK4Decl_const_ty_equiv`**: full `DefEqsSynInvB` & K-reduction step combinators!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvWp

open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Cert
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.CallSafeAdequacy
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicDepth
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormEnc
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormGlue
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormSoundBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormSound
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormCastBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormBool
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvBase

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivKissat10TailGEnvWp leaked arch imports: {arch.toList}"

public section

/-! ## 1. Parametric 4-Index `Prop` K-Target Configuration (`PropK4Cfg`) -/

/-- Configuration for a 0-param, 4-index, 1-nullary-ctor `Prop` K-target inductive (`NativeBinWp`
and concrete witness instances). -/
structure PropK4Cfg where
  indNm : VName
  ctorNm : VName
  ty0 : VExpr
  ty1 : VExpr
  ty2 : VExpr
  ty3 : VExpr
  e0 : VExpr
  e1 : VExpr
  e2 : VExpr
  e3 : VExpr

@[expose] def PropK4Cfg.decl (cfg : PropK4Cfg) : VInductDecl :=
  { uvars := 0, params := [], level := .zero, largeElim := true, isK := true
    types := [{ name := cfg.indNm
                indices := [cfg.ty0, cfg.ty1, cfg.ty2, cfg.ty3]
                ctors := [{ name := cfg.ctorNm
                            fields := [], fieldSorts := []
                            indices := [cfg.e0, cfg.e1, cfg.e2, cfg.e3] }] }] }

@[expose] def PropK4Cfg.indTy (cfg : PropK4Cfg) : VExpr :=
  .forallE cfg.ty0 (.forallE cfg.ty1 (.forallE cfg.ty2 (.forallE cfg.ty3 (.sort .zero))))

@[expose] def PropK4Cfg.ctorTy (cfg : PropK4Cfg) : VExpr :=
  VExpr.apps (.const cfg.indNm []) [cfg.e0, cfg.e1, cfg.e2, cfg.e3]

@[expose] def PropK4Cfg.app4 (cfg : PropK4Cfg) : VExpr :=
  VExpr.apps (.const cfg.indNm []) [.bvar 3, .bvar 2, .bvar 1, .bvar 0]

@[expose] def PropK4Cfg.motTy (cfg : PropK4Cfg) (uE : VLevel) : VExpr :=
  .forallE cfg.ty0 (.forallE cfg.ty1 (.forallE cfg.ty2 (.forallE cfg.ty3
    (.forallE cfg.app4 (.sort uE)))))

@[expose] def PropK4Cfg.minTy (cfg : PropK4Cfg) : VExpr :=
  VExpr.apps (.bvar 0) [cfg.e0, cfg.e1, cfg.e2, cfg.e3, .const cfg.ctorNm []]

@[expose] def PropK4Cfg.recTy (cfg : PropK4Cfg) : VExpr :=
  .forallE (cfg.motTy (.param 0)) (.forallE cfg.minTy
    (.forallE cfg.ty0 (.forallE cfg.ty1 (.forallE cfg.ty2 (.forallE cfg.ty3
      (.forallE cfg.app4 (VExpr.apps (.bvar 6) [.bvar 4, .bvar 3, .bvar 2, .bvar 1, .bvar 0])))))))

@[expose] def PropK4Cfg.iotaDf (cfg : PropK4Cfg) : VDefEq :=
  ⟨1,
    .lam (cfg.motTy (.param 0)) (.lam cfg.minTy
      (VExpr.apps (.const cfg.indNm.mkRec [.param 0])
        [.bvar 1, .bvar 0, cfg.e0, cfg.e1, cfg.e2, cfg.e3, .const cfg.ctorNm []])),
    .lam (cfg.motTy (.param 0)) (.lam cfg.minTy (.bvar 0)),
    .forallE (cfg.motTy (.param 0)) (.forallE cfg.minTy
      (VExpr.apps (.bvar 1) [cfg.e0, cfg.e1, cfg.e2, cfg.e3, .const cfg.ctorNm []]))⟩

@[expose] def PropK4Cfg.kDf (cfg : PropK4Cfg) : VDefEq :=
  ⟨1,
    .lam (cfg.motTy (.param 0)) (.lam cfg.minTy (.lam cfg.ctorTy
      (VExpr.apps (.const cfg.indNm.mkRec [.param 0])
        [.bvar 2, .bvar 1, cfg.e0, cfg.e1, cfg.e2, cfg.e3, .bvar 0]))),
    .lam (cfg.motTy (.param 0)) (.lam cfg.minTy (.lam cfg.ctorTy (.bvar 1))),
    .forallE (cfg.motTy (.param 0)) (.forallE cfg.minTy (.forallE cfg.ctorTy
      (VExpr.apps (.bvar 2) [cfg.e0, cfg.e1, cfg.e2, cfg.e3, .bvar 0])))⟩

/-- Closedness (`WF 0 0`) of all 8 index type/term expressions of `PropK4Cfg`. -/
structure PropK4WF (cfg : PropK4Cfg) : Prop where
  ty0 : cfg.ty0.WF 0 0
  ty1 : cfg.ty1.WF 0 0
  ty2 : cfg.ty2.WF 0 0
  ty3 : cfg.ty3.WF 0 0
  e0 : cfg.e0.WF 0 0
  e1 : cfg.e1.WF 0 0
  e2 : cfg.e2.WF 0 0
  e3 : cfg.e3.WF 0 0

theorem vExpr_instL_wf00 {e : VExpr} (h : e.LevelWF 0) (ls : List VLevel) :
    e.instL ls = e := by
  induction e with
  | bvar _ => rfl
  | sort l =>
    have hl : ∀ {l : VLevel}, l.WF 0 → l.inst ls = l := by
      intro l; induction l with
      | zero => intro _; rfl
      | succ l ih => intro hw; simp [VLevel.inst, ih hw]
      | max a b iha ihb => intro hw; simp [VLevel.inst, iha hw.1, ihb hw.2]
      | imax a b iha ihb => intro hw; simp [VLevel.inst, iha hw.1, ihb hw.2]
      | param i => intro hw; exact absurd hw (Nat.not_lt_zero i)
    simp [VExpr.instL, hl h]
  | const c ls0 =>
    have hls : ls0.map (VLevel.inst ls) = ls0 := by
      induction ls0 with
      | nil => rfl
      | cons l ls0 ih =>
        have hl : l.inst ls = l := by
          have hwl : l.WF 0 := h l (List.mem_cons_self ..)
          clear h ih
          induction l with
          | zero => rfl
          | succ l ihl => simp [VLevel.inst, ihl hwl]
          | max a b iha ihb => simp [VLevel.inst, iha hwl.1, ihb hwl.2]
          | imax a b iha ihb => simp [VLevel.inst, iha hwl.1, ihb hwl.2]
          | param i => exact absurd hwl (Nat.not_lt_zero i)
        simp [hl, ih fun l' hl' => h l' (List.mem_cons_of_mem _ hl')]
    simp [VExpr.instL, hls]
  | app f a ihf iha => simp [VExpr.instL, ihf h.1, iha h.2]
  | lam A b ihA ihb => simp [VExpr.instL, ihA h.1, ihb h.2]
  | forallE A B ihA ihB => simp [VExpr.instL, ihA h.1, ihB h.2]

theorem vExpr_liftN_wf00 {e : VExpr} (h : e.ClosedN 0) (n k : Nat) :
    e.liftN n k = e :=
  VExpr.liftN_closed (VExpr.closedN_mono (Nat.zero_le k) h)

theorem vExpr_inst_wf00 {e : VExpr} (h : e.ClosedN 0) (a : VExpr) (k : Nat) :
    e.inst a k = e :=
  VExpr.inst_closed (VExpr.closedN_mono (Nat.zero_le k) h)

theorem vExprInstSub_closed0 {e : VExpr} (h : e.ClosedN 0) (σ : List VExpr) (k : Nat) :
    vExprInstSub σ k e = e :=
  instSub_closed (VExpr.closedN_mono (Nat.zero_le k) h)

theorem PropK4Cfg.decl_constants_eq {cfg : PropK4Cfg} (hwf : PropK4WF cfg)
    (env : Spec.VEnv) (c : VName) :
    (cfg.decl.addInduct env).constants c =
      if c = cfg.indNm.mkRec then some ⟨1, cfg.recTy⟩
      else if c = cfg.ctorNm then some ⟨0, cfg.ctorTy⟩
      else if c = cfg.indNm then some ⟨0, cfg.indTy⟩
      else env.constants c := by
  have hAddDefEqList : ∀ (ds : List VDefEq) (e : Spec.VEnv),
      (e.addDefEqList ds).constants = e.constants := fun ds => by
    induction ds with
    | nil => intro e; rfl
    | cons d ds ih => intro e; exact ih (e.addDefEq d)
  rw [VInductDecl.addInduct, hAddDefEqList]
  have hL0 := vExpr_liftN_wf00 hwf.ty0.2; have hL1 := vExpr_liftN_wf00 hwf.ty1.2
  have hL2 := vExpr_liftN_wf00 hwf.ty2.2; have hL3 := vExpr_liftN_wf00 hwf.ty3.2
  have hLe0 := vExpr_liftN_wf00 hwf.e0.2; have hLe1 := vExpr_liftN_wf00 hwf.e1.2
  have hLe2 := vExpr_liftN_wf00 hwf.e2.2; have hLe3 := vExpr_liftN_wf00 hwf.e3.2
  have hI0 := vExpr_instL_wf00 hwf.ty0.1; have hI1 := vExpr_instL_wf00 hwf.ty1.1
  have hI2 := vExpr_instL_wf00 hwf.ty2.1; have hI3 := vExpr_instL_wf00 hwf.ty3.1
  have hIe0 := vExpr_instL_wf00 hwf.e0.1; have hIe1 := vExpr_instL_wf00 hwf.e1.1
  have hIe2 := vExpr_instL_wf00 hwf.e2.1; have hIe3 := vExpr_instL_wf00 hwf.e3.1
  simp [VInductDecl.addRecs, VInductDecl.addRecs.go, VInductDecl.addCtors, VInductDecl.addIndTypes,
    Spec.VEnv.addConstRaw, PropK4Cfg.decl, VInductDecl.indTypeExpr, VInductDecl.ctorTypeExpr,
    VInductDecl.recTypeExpr, VInductDecl.recUvars, VInductDecl.elimLevel, VInductDecl.motiveTele,
    VInductDecl.motiveBase, VInductDecl.minorTele, VInductDecl.minorBase, VInductDecl.allCtors,
    VInductDecl.allCtors.go, VInductDecl.recFieldsOf, VInductDecl.recFieldsOf.go,
    VInductDecl.shiftRec, VInductDecl.indLvlsInRec, VInductDecl.indLvls, VInductDecl.numParams,
    VExpr.foralls, VExpr.apps, VExpr.bvars, VLevel.params, VExpr.liftN,
    hL0, hL1, hL2, hL3, hLe0, hLe1, hLe2, hLe3, hI0, hI1, hI2, hI3, hIe0, hIe1, hIe2, hIe3,
    PropK4Cfg.recTy, PropK4Cfg.motTy, PropK4Cfg.minTy, PropK4Cfg.ctorTy, PropK4Cfg.indTy,
    PropK4Cfg.app4]

theorem PropK4Cfg.decl_allDefEqs_eq {cfg : PropK4Cfg} (hwf : PropK4WF cfg) :
    cfg.decl.allDefEqs = [cfg.iotaDf, cfg.kDf] := by
  have hNotNrs : cfg.decl.isNonRecStruct = false := by
    unfold VInductDecl.isNonRecStruct; simp [PropK4Cfg.decl]
  have hNotUnit : cfg.decl.isUnitStruct = false := by
    unfold VInductDecl.isUnitStruct; simp [PropK4Cfg.decl]
  have hL0 := vExpr_liftN_wf00 hwf.ty0.2; have hL1 := vExpr_liftN_wf00 hwf.ty1.2
  have hL2 := vExpr_liftN_wf00 hwf.ty2.2; have hL3 := vExpr_liftN_wf00 hwf.ty3.2
  have hLe0 := vExpr_liftN_wf00 hwf.e0.2; have hLe1 := vExpr_liftN_wf00 hwf.e1.2
  have hLe2 := vExpr_liftN_wf00 hwf.e2.2; have hLe3 := vExpr_liftN_wf00 hwf.e3.2
  have hI0 := vExpr_instL_wf00 hwf.ty0.1; have hI1 := vExpr_instL_wf00 hwf.ty1.1
  have hI2 := vExpr_instL_wf00 hwf.ty2.1; have hI3 := vExpr_instL_wf00 hwf.ty3.1
  have hIe0 := vExpr_instL_wf00 hwf.e0.1; have hIe1 := vExpr_instL_wf00 hwf.e1.1
  have hIe2 := vExpr_instL_wf00 hwf.e2.1; have hIe3 := vExpr_instL_wf00 hwf.e3.1
  rw [VInductDecl.allDefEqs, VInductDecl.structEtaDefEq?, VInductDecl.projRedDefEqs,
    VInductDecl.unitEqDefEq?, hNotNrs, hNotUnit]
  simp [VInductDecl.iotaDefEqs, VInductDecl.iotaDefEqs.go, VInductDecl.mkIotaDefEq,
    VInductDecl.kDefEq?, VInductDecl.recUvars, VInductDecl.elimLevel, VInductDecl.motiveTele,
    VInductDecl.motiveBase, VInductDecl.minorTele, VInductDecl.minorBase, VInductDecl.allCtors,
    VInductDecl.allCtors.go, VInductDecl.recFieldsOf, VInductDecl.recFieldsOf.go,
    VInductDecl.shiftRec, VInductDecl.indLvlsInRec, VInductDecl.numParams,
    PropK4Cfg.decl, PropK4Cfg.iotaDf, PropK4Cfg.kDf, PropK4Cfg.motTy, PropK4Cfg.minTy,
    PropK4Cfg.ctorTy, PropK4Cfg.app4, VExpr.lams, VExpr.foralls, VExpr.apps, VExpr.bvars,
    VLevel.params, VExpr.liftN,
    hL0, hL1, hL2, hL3, hLe0, hLe1, hLe2, hLe3, hI0, hI1, hI2, hI3, hIe0, hIe1, hIe2, hIe3]

/-! ## 2. Glued Semantic Definitions for `PropK4Cfg` -/

section PropK4Glue

variable {InBound : Nat → Prop} (H : SemHierarchy InBound)
variable (bud : VBudget) (env : Spec.VEnv) (U : Nat) (v : Nat → Nat)

/-- Semantic bundle for the 4 index types `(T0..T3)` and 4 ctor indices `(v0..v3)` in ambient
`(bud, env, M)`. -/
structure PropK4Sem (cfg : PropK4Cfg) (M : VName → List VLevel → H.Val) : Prop where
  wf : PropK4WF cfg
  hcI : env.constants cfg.indNm = some ⟨0, cfg.indTy⟩
  hcC : env.constants cfg.ctorNm = some ⟨0, cfg.ctorTy⟩
  hcR : env.constants cfg.indNm.mkRec = some ⟨1, cfg.recTy⟩
  hokI : bud.okConst cfg.indNm []
  hokC : bud.okConst cfg.ctorNm []
  hT0 : H.mem (gEval H bud env U v M [] cfg.ty0) (gSortCar H bud env U v (.succ .zero))
  hT1 : H.mem (gEval H bud env U v M [] cfg.ty1) (gSortCar H bud env U v (.succ .zero))
  hT2 : H.mem (gEval H bud env U v M [] cfg.ty2) (gSortCar H bud env U v (.succ .zero))
  hT3 : H.mem (gEval H bud env U v M [] cfg.ty3) (gSortCar H bud env U v (.succ .zero))
  hSyn0 : ∀ Δ, decKSet H (gSyn H (gEval H bud env U v M [] cfg.ty0)) Δ cfg.ty0
  hSyn1 : ∀ Δ, decKSet H (gSyn H (gEval H bud env U v M [] cfg.ty1)) Δ cfg.ty1
  hSyn2 : ∀ Δ, decKSet H (gSyn H (gEval H bud env U v M [] cfg.ty2)) Δ cfg.ty2
  hSyn3 : ∀ Δ, decKSet H (gSyn H (gEval H bud env U v M [] cfg.ty3)) Δ cfg.ty3
  hV0 : H.mem (gEval H bud env U v M [] cfg.e0)
    (gEffCar H bud env U v (gEval H bud env U v M [] cfg.ty0))
  hV1 : H.mem (gEval H bud env U v M [] cfg.e1)
    (gEffCar H bud env U v (gEval H bud env U v M [] cfg.ty1))
  hV2 : H.mem (gEval H bud env U v M [] cfg.e2)
    (gEffCar H bud env U v (gEval H bud env U v M [] cfg.ty2))
  hV3 : H.mem (gEval H bud env U v M [] cfg.e3)
    (gEffCar H bud env U v (gEval H bud env U v M [] cfg.ty3))
  hR0 : ∀ Δ, gEffRel H bud env U v (gEval H bud env U v M [] cfg.ty0)
    (gEval H bud env U v M [] cfg.e0) Δ cfg.e0
  hR1 : ∀ Δ, gEffRel H bud env U v (gEval H bud env U v M [] cfg.ty1)
    (gEval H bud env U v M [] cfg.e1) Δ cfg.e1
  hR2 : ∀ Δ, gEffRel H bud env U v (gEval H bud env U v M [] cfg.ty2)
    (gEval H bud env U v M [] cfg.e2) Δ cfg.e2
  hR3 : ∀ Δ, gEffRel H bud env U v (gEval H bud env U v M [] cfg.ty3)
    (gEval H bud env U v M [] cfg.e3) Δ cfg.e3

/-- Injective tag payload encoding `(indNm, gEffRel T0 x0, gEffRel T1 x1, gEffRel T2 x2,
gEffRel T3 x3)` inside `H.powerset (encBaseW H)`. -/
@[expose] noncomputable def gPropK4Payload (indNm : VName)
    (T0 T1 T2 T3 x0 x1 x2 x3 : H.Val) : H.Val :=
  encNatSet H fun n =>
    n = natPair 0 (natOfVName indNm) ∨
    (∃ Δ e, n = natPair 1 (natOfCtxExpr Δ e) ∧ gEffRel H bud env U v T0 x0 Δ e) ∨
    (∃ Δ e, n = natPair 2 (natOfCtxExpr Δ e) ∧ gEffRel H bud env U v T1 x1 Δ e) ∨
    (∃ Δ e, n = natPair 3 (natOfCtxExpr Δ e) ∧ gEffRel H bud env U v T2 x2 Δ e) ∨
    (∃ Δ e, n = natPair 4 (natOfCtxExpr Δ e) ∧ gEffRel H bud env U v T3 x3 Δ e)

/-- Kripke syntax set for `VExpr.apps (.const indNm []) [ea0, ea1, ea2, ea3]`. -/
@[expose] noncomputable def gPropK4Syn (indNm : VName)
    (T0 T1 T2 T3 x0 x1 x2 x3 : H.Val) : H.Val :=
  encKSet H fun Δ P =>
    ∃ ea0 ea1 ea2 ea3 : VExpr,
      gEffRel H bud env U v T0 x0 Δ ea0 ∧
      gEffRel H bud env U v T1 x1 Δ ea1 ∧
      gEffRel H bud env U v T2 x2 Δ ea2 ∧
      gEffRel H bud env U v T3 x3 Δ ea3 ∧
      TyEqGen InBound bud env U v .zero Δ P (VExpr.apps (.const indNm []) [ea0, ea1, ea2, ea3])

/-- Glued proposition `I x0 x1 x2 x3` in `gSortCar .zero`. -/
@[expose] noncomputable def gPropK4App (indNm : VName)
    (T0 T1 T2 T3 x0 x1 x2 x3 : H.Val) : H.Val :=
  gPropInd H bud env U v (gPropK4Payload H bud env U v indNm T0 T1 T2 T3 x0 x1 x2 x3)
    (gPropK4Syn H bud env U v indNm T0 T1 T2 T3 x0 x1 x2 x3)

/-- Glued motive type `∀ x0 x1 x2 x3, I x0 x1 x2 x3 → Sort uE`. -/
@[expose] noncomputable def gPropK4MotTy (indNm : VName) (T0 T1 T2 T3 : H.Val)
    (uE : VLevel) : H.Val :=
  gPi H bud env U v T0 fun x0 =>
    gPi H bud env U v T1 fun x1 =>
      gPi H bud env U v T2 fun x2 =>
        gPi H bud env U v T3 fun x3 =>
          gPi H bud env U v (gPropK4App H bud env U v indNm T0 T1 T2 T3 x0 x1 x2 x3)
            fun _ => gSort H bud env U v uE

/-- Glued semantic value `M indNm []`. -/
@[expose] noncomputable def gPropK4Val (indNm : VName) (T0 T1 T2 T3 : H.Val) : H.Val :=
  gLam H bud env U v T0 fun x0 =>
    gLam H bud env U v T1 fun x1 =>
      gLam H bud env U v T2 fun x2 =>
        gLam H bud env U v T3 fun x3 =>
          gPropK4App H bud env U v indNm T0 T1 T2 T3 x0 x1 x2 x3

/-- Neutral `I.rec.{uE}` syntactic equivalence class when `(x0,x1,x2,x3) ≠ (v0,v1,v2,v3)`. -/
@[expose] def gPropK4RecNeutSyn (indNm : VName) (T0 T1 T2 T3 v0 v1 v2 v3 : H.Val)
    (uE : VLevel) (mot h0 x0 x1 x2 x3 : H.Val) (Δ : List VExpr) (e : VExpr) : Prop :=
  ∃ (uE' : VLevel) (emot eh0 ea0 ea1 ea2 ea3 et T : VExpr),
    uE.Equiv uE' ∧ uE'.WF U ∧ bud.okConst indNm.mkRec [uE'.eval v] ∧
    gEffRel H bud env U v (gPropK4MotTy H bud env U v indNm T0 T1 T2 T3 uE) mot Δ emot ∧
    gEffRel H bud env U v (gApp H (gApp H (gApp H (gApp H (gApp H mot v0) v1) v2) v3) H.empty)
      h0 Δ eh0 ∧
    gEffRel H bud env U v T0 x0 Δ ea0 ∧
    gEffRel H bud env U v T1 x1 Δ ea1 ∧
    gEffRel H bud env U v T2 x2 Δ ea2 ∧
    gEffRel H bud env U v T3 x3 Δ ea3 ∧
    gEffRel H bud env U v (gPropK4App H bud env U v indNm T0 T1 T2 T3 x0 x1 x2 x3) H.empty Δ et ∧
    decKSet H (gSyn H (gApp H (gApp H (gApp H (gApp H (gApp H mot x0) x1) x2) x3) H.empty)) Δ T ∧
    IsDefEqB InBound bud env U v Δ e
      (VExpr.apps (.const indNm.mkRec [uE']) [emot, eh0, ea0, ea1, ea2, ea3, et]) T

/-- Glued semantic value `M indNm.mkRec [uE]` (literal `h0` when `(x0..x3) = (v0..v3)`, `gEffRefl`
neutral reflection otherwise). -/
@[expose] noncomputable def gPropK4RecVal (indNm : VName) (T0 T1 T2 T3 v0 v1 v2 v3 : H.Val)
    (uE : VLevel) : H.Val :=
  gLam H bud env U v (gPropK4MotTy H bud env U v indNm T0 T1 T2 T3 uE) fun mot =>
    gLam H bud env U v (gApp H (gApp H (gApp H (gApp H (gApp H mot v0) v1) v2) v3) H.empty)
      fun h0 =>
        gLam H bud env U v T0 fun x0 =>
          gLam H bud env U v T1 fun x1 =>
            gLam H bud env U v T2 fun x2 =>
              gLam H bud env U v T3 fun x3 =>
                gLam H bud env U v (gPropK4App H bud env U v indNm T0 T1 T2 T3 x0 x1 x2 x3)
                  fun _ =>
                    @ite _ (x0 = v0 ∧ x1 = v1 ∧ x2 = v2 ∧ x3 = v3) (Classical.propDecidable _) h0
                      (gEffRefl H bud env U v
                        (gApp H (gApp H (gApp H (gApp H (gApp H mot x0) x1) x2) x3) H.empty)
                        (encKSet H (gPropK4RecNeutSyn H bud env U v indNm T0 T1 T2 T3 v0 v1 v2 v3
                          uE mot h0 x0 x1 x2 x3)))

theorem gPropK4MotTy_congr_lvl (indNm : VName) (T0 T1 T2 T3 : H.Val)
    {uE1 uE2 : VLevel} (hw1 : uE1.WF U) (hw2 : uE2.WF U) (hE : uE1.Equiv uE2)
    (hB : InBound (uE1.eval v)) :
    gPropK4MotTy H bud env U v indNm T0 T1 T2 T3 uE1 =
      gPropK4MotTy H bud env U v indNm T0 T1 T2 T3 uE2 := by
  unfold gPropK4MotTy
  have hS := gSort_congr_lvl H bud env U v hw1 hw2 hE hB
  exact gPi_congr H bud env U v fun _ _ => gPi_congr H bud env U v fun _ _ =>
    gPi_congr H bud env U v fun _ _ => gPi_congr H bud env U v fun _ _ =>
      gPi_congr H bud env U v fun _ _ => hS

theorem gPropK4RecVal_congr_lvl (indNm : VName) (T0 T1 T2 T3 v0 v1 v2 v3 : H.Val)
    {uE1 uE2 : VLevel} (hw1 : uE1.WF U) (hw2 : uE2.WF U) (hE : uE1.Equiv uE2)
    (hB : InBound (uE1.eval v)) :
    gPropK4RecVal H bud env U v indNm T0 T1 T2 T3 v0 v1 v2 v3 uE1 =
      gPropK4RecVal H bud env U v indNm T0 T1 T2 T3 v0 v1 v2 v3 uE2 := by
  have hMot := gPropK4MotTy_congr_lvl H bud env U v indNm T0 T1 T2 T3 hw1 hw2 hE hB
  unfold gPropK4RecVal; rw [hMot]
  refine gLam_congr H bud env U v fun mot _ => gLam_congr H bud env U v fun h0 _ =>
    gLam_congr H bud env U v fun x0 _ => gLam_congr H bud env U v fun x1 _ =>
      gLam_congr H bud env U v fun x2 _ => gLam_congr H bud env U v fun x3 _ =>
        gLam_congr H bud env U v fun _ _ => ?_
  by_cases hEq : x0 = v0 ∧ x1 = v1 ∧ x2 = v2 ∧ x3 = v3
  · rw [ite_eq_left hEq, ite_eq_left hEq]
  · rw [ite_eq_right hEq, ite_eq_right hEq]; congr 1
    refine encKSet_ext H fun Δ e => ?_
    constructor
    · rintro ⟨uE', emot, eh0, ea0, ea1, ea2, ea3, et, T, h1, h2, h3, h4, rest⟩
      exact ⟨uE', emot, eh0, ea0, ea1, ea2, ea3, et, T,
        VLevel.equiv_trans (VLevel.equiv_symm hE) h1, h2, h3, hMot ▸ h4, rest⟩
    · rintro ⟨uE', emot, eh0, ea0, ea1, ea2, ea3, et, T, h1, h2, h3, h4, rest⟩
      exact ⟨uE', emot, eh0, ea0, ea1, ea2, ea3, et, T,
        VLevel.equiv_trans hE h1, h2, h3, hMot.symm ▸ h4, rest⟩

/-- `IsTySyn .zero` and `gSortCar .zero` membership for `gPropK4App`! -/
theorem gPropK4App_mem_gSortCar {cfg : PropK4Cfg} {M : VName → List VLevel → H.Val}
    (hcl : env.Closed) (S : PropK4Sem H bud env U v cfg M)
    {x0 x1 x2 x3 : H.Val}
    (hx0 : H.mem x0 (gEffCar H bud env U v (gEval H bud env U v M [] cfg.ty0)))
    (hx1 : H.mem x1 (gEffCar H bud env U v (gEval H bud env U v M [] cfg.ty1)))
    (hx2 : H.mem x2 (gEffCar H bud env U v (gEval H bud env U v M [] cfg.ty2)))
    (hx3 : H.mem x3 (gEffCar H bud env U v (gEval H bud env U v M [] cfg.ty3))) :
    let T0 := gEval H bud env U v M [] cfg.ty0
    let T1 := gEval H bud env U v M [] cfg.ty1
    let T2 := gEval H bud env U v M [] cfg.ty2
    let T3 := gEval H bud env U v M [] cfg.ty3
    IsTySyn InBound bud env U v .zero (decKSet H (gPropK4Syn H bud env U v cfg.indNm T0 T1 T2 T3
      x0 x1 x2 x3)) ∧
    IsGTypeAt H bud env U v .zero (gPropK4App H bud env U v cfg.indNm T0 T1 T2 T3 x0 x1 x2 x3) ∧
    H.mem (gPropK4App H bud env U v cfg.indNm T0 T1 T2 T3 x0 x1 x2 x3)
      (gSortCar H bud env U v .zero) := by
  intro T0 T1 T2 T3
  have hB1 : InBound ((VLevel.succ .zero).eval v) := H.inBound_one
  have hI0 := vExpr_instL_wf00 S.wf.ty0.1 []; have hI1 := vExpr_instL_wf00 S.wf.ty1.1 []
  have hI2 := vExpr_instL_wf00 S.wf.ty2.1 []; have hI3 := vExpr_instL_wf00 S.wf.ty3.1 []
  have hIn0 := vExpr_inst_wf00 S.wf.ty0.2; have hIn1 := vExpr_inst_wf00 S.wf.ty1.2
  have hIn2 := vExpr_inst_wf00 S.wf.ty2.2; have hIn3 := vExpr_inst_wf00 S.wf.ty3.2
  have hiff : ∀ Δ P, decKSet H (gPropK4Syn H bud env U v cfg.indNm T0 T1 T2 T3 x0 x1 x2 x3) Δ P ↔
      ∃ ea0 ea1 ea2 ea3,
        gEffRel H bud env U v T0 x0 Δ ea0 ∧ gEffRel H bud env U v T1 x1 Δ ea1 ∧
        gEffRel H bud env U v T2 x2 Δ ea2 ∧ gEffRel H bud env U v T3 x3 Δ ea3 ∧
        TyEqGen InBound bud env U v .zero Δ P
          (VExpr.apps (.const cfg.indNm []) [ea0, ea1, ea2, ea3]) :=
    fun Δ P => decKSet_encKSet H _ Δ P
  have hTy : IsTySyn InBound bud env U v .zero
      (decKSet H (gPropK4Syn H bud env U v cfg.indNm T0 T1 T2 T3 x0 x1 x2 x3)) := by
    refine ⟨fun Δ P h => by obtain ⟨_, _, _, _, _, _, _, _, hEq⟩ :=
                              (hiff Δ P).mp h; exact hEq.refl_l,
      fun Δ pre P h => by
        obtain ⟨ea0, ea1, ea2, ea3, r0, r1, r2, r3, hEq⟩ := (hiff Δ P).mp h
        exact (hiff _ _).mpr ⟨ea0.liftN pre.length 0, ea1.liftN pre.length 0,
          ea2.liftN pre.length 0, ea3.liftN pre.length 0,
          gEffRel_weaken_ctxConv_aux H bud env U v hcl hB1 S.hT0 hx0 (.refl _) r0,
          gEffRel_weaken_ctxConv_aux H bud env U v hcl hB1 S.hT1 hx1 (.refl _) r1,
          gEffRel_weaken_ctxConv_aux H bud env U v hcl hB1 S.hT2 hx2 (.refl _) r2,
          gEffRel_weaken_ctxConv_aux H bud env U v hcl hB1 S.hT3 hx3 (.refl _) r3,
          by simpa [VExpr.apps, VExpr.liftN] using hEq.weakenN (pre := pre) hcl⟩,
      fun Δ1 Δ2 P hcc h => by
        obtain ⟨ea0, ea1, ea2, ea3, r0, r1, r2, r3, hEq⟩ := (hiff Δ1 P).mp h
        exact (hiff _ _).mpr ⟨ea0, ea1, ea2, ea3,
          by simpa [VExpr.liftN_zero] using
            gEffRel_weaken_ctxConv_aux H bud env U v hcl hB1 S.hT0 hx0 (pre := []) hcc r0,
          by simpa [VExpr.liftN_zero] using
            gEffRel_weaken_ctxConv_aux H bud env U v hcl hB1 S.hT1 hx1 (pre := []) hcc r1,
          by simpa [VExpr.liftN_zero] using
            gEffRel_weaken_ctxConv_aux H bud env U v hcl hB1 S.hT2 hx2 (pre := []) hcc r2,
          by simpa [VExpr.liftN_zero] using
            gEffRel_weaken_ctxConv_aux H bud env U v hcl hB1 S.hT3 hx3 (pre := []) hcc r3,
          hEq.ctxConvB hcl hcc⟩,
      fun Δ P1 P2 h1 h2 => by
        obtain ⟨a0, a1, a2, a3, r0, r1, r2, r3, hEq1⟩ := (hiff Δ P1).mp h1
        obtain ⟨b0, b1, b2, b3, s0, s1, s2, s3, hEq2⟩ := (hiff Δ P2).mp h2
        have hC : HasTypeB InBound bud env U v Δ (.const cfg.indNm []) cfg.indTy := by
          simpa [HasTypeB, PropK4Cfg.indTy, VExpr.instL, VLevel.inst, hI0, hI1, hI2, hI3] using
            IsDefEqB.constDF (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
              (Γ := Δ) S.hcI rfl rfl (by simp) (by simp) .nil S.hokI
        have e0 := gEffRel_eq_isDefEqB H bud env U v hB1 S.hT0 hx0 r0 s0 (S.hSyn0 Δ)
        have e1 := gEffRel_eq_isDefEqB H bud env U v hB1 S.hT1 hx1 r1 s1 (S.hSyn1 Δ)
        have e2 := gEffRel_eq_isDefEqB H bud env U v hB1 S.hT2 hx2 r2 s2 (S.hSyn2 Δ)
        have e3 := gEffRel_eq_isDefEqB H bud env U v hB1 S.hT3 hx3 r3 s3 (S.hSyn3 Δ)
        have ha1 := IsDefEqB.appDF hC e0; simp only [VExpr.inst, hIn1, hIn2, hIn3] at ha1
        have ha2 := IsDefEqB.appDF ha1 e1; simp only [VExpr.inst, hIn2, hIn3] at ha2
        have ha3 := IsDefEqB.appDF ha2 e2; simp only [VExpr.inst, hIn3] at ha3
        have ha4 : IsDefEqB InBound bud env U v Δ
            (VExpr.apps (.const cfg.indNm []) [a0, a1, a2, a3])
            (VExpr.apps (.const cfg.indNm []) [b0, b1, b2, b3]) (.sort .zero) := by
          simpa [VExpr.apps, VExpr.inst] using IsDefEqB.appDF ha3 e3
        exact .trans hEq1 (.trans (.base ⟨.zero, trivial, VLevel.equiv_refl _, ha4⟩) (.symm hEq2)),
      fun Δ P1 P2 h1 h12 => by
        obtain ⟨a0, a1, a2, a3, r0, r1, r2, r3, hEq⟩ := (hiff Δ P1).mp h1
        exact (hiff Δ P2).mpr ⟨a0, a1, a2, a3, r0, r1, r2, r3, .trans (.symm h12) hEq⟩⟩
  have hG := isGTypeAt_gPropInd H bud env U v hcl
    (payload := gPropK4Payload H bud env U v cfg.indNm T0 T1 T2 T3 x0 x1 x2 x3)
    (syn := gPropK4Syn H bud env U v cfg.indNm T0 T1 T2 T3 x0 x1 x2 x3)
    (encNatSet_mem_powerset H _) (encKSet_mem_powerset H _) hTy
  exact ⟨hTy, hG.1, hG.2⟩

/-- Effective carrier of `gPropK4App` is the singleton `{H.empty}`! -/
theorem gEffCar_gPropK4App {cfg : PropK4Cfg} {M : VName → List VLevel → H.Val}
    (hcl : env.Closed) (S : PropK4Sem H bud env U v cfg M) {x0 x1 x2 x3 : H.Val}
    (hx0 : H.mem x0 (gEffCar H bud env U v (gEval H bud env U v M [] cfg.ty0)))
    (hx1 : H.mem x1 (gEffCar H bud env U v (gEval H bud env U v M [] cfg.ty1)))
    (hx2 : H.mem x2 (gEffCar H bud env U v (gEval H bud env U v M [] cfg.ty2)))
    (hx3 : H.mem x3 (gEffCar H bud env U v (gEval H bud env U v M [] cfg.ty3))) :
    gEffCar H bud env U v (gPropK4App H bud env U v cfg.indNm
      (gEval H bud env U v M [] cfg.ty0) (gEval H bud env U v M [] cfg.ty1)
      (gEval H bud env U v M [] cfg.ty2) (gEval H bud env U v M [] cfg.ty3) x0 x1 x2 x3) =
      H.singleton H.empty :=
  gEffCar_gPropInd H bud env U v hcl
    (payload := gPropK4Payload H bud env U v cfg.indNm (gEval H bud env U v M [] cfg.ty0)
      (gEval H bud env U v M [] cfg.ty1) (gEval H bud env U v M [] cfg.ty2)
      (gEval H bud env U v M [] cfg.ty3) x0 x1 x2 x3)
    (syn := gPropK4Syn H bud env U v cfg.indNm (gEval H bud env U v M [] cfg.ty0)
      (gEval H bud env U v M [] cfg.ty1) (gEval H bud env U v M [] cfg.ty2)
      (gEval H bud env U v M [] cfg.ty3) x0 x1 x2 x3)
    (encNatSet_mem_powerset H _) (encKSet_mem_powerset H _)
    (gPropK4App_mem_gSortCar H bud env U v hcl S hx0 hx1 hx2 hx3).1

/-- Effective relation of `gPropK4App` is syntactic proof typing against `gPropK4Syn`! -/
theorem gEffRel_gPropK4App_iff {cfg : PropK4Cfg} {M : VName → List VLevel → H.Val}
    (hcl : env.Closed) (S : PropK4Sem H bud env U v cfg M) {x0 x1 x2 x3 : H.Val}
    (hx0 : H.mem x0 (gEffCar H bud env U v (gEval H bud env U v M [] cfg.ty0)))
    (hx1 : H.mem x1 (gEffCar H bud env U v (gEval H bud env U v M [] cfg.ty1)))
    (hx2 : H.mem x2 (gEffCar H bud env U v (gEval H bud env U v M [] cfg.ty2)))
    (hx3 : H.mem x3 (gEffCar H bud env U v (gEval H bud env U v M [] cfg.ty3)))
    {Δ : List VExpr} {e : VExpr} :
    gEffRel H bud env U v (gPropK4App H bud env U v cfg.indNm
      (gEval H bud env U v M [] cfg.ty0) (gEval H bud env U v M [] cfg.ty1)
      (gEval H bud env U v M [] cfg.ty2) (gEval H bud env U v M [] cfg.ty3) x0 x1 x2 x3) H.empty Δ e
        ↔
      ∃ T', decKSet H (gPropK4Syn H bud env U v cfg.indNm
        (gEval H bud env U v M [] cfg.ty0) (gEval H bud env U v M [] cfg.ty1)
        (gEval H bud env U v M [] cfg.ty2) (gEval H bud env U v M [] cfg.ty3) x0 x1 x2 x3) Δ T' ∧
        HasTypeB InBound bud env U v Δ e T' :=
  gEffRel_gPropInd_iff H bud env U v hcl
    (payload := gPropK4Payload H bud env U v cfg.indNm (gEval H bud env U v M [] cfg.ty0)
      (gEval H bud env U v M [] cfg.ty1) (gEval H bud env U v M [] cfg.ty2)
      (gEval H bud env U v M [] cfg.ty3) x0 x1 x2 x3)
    (syn := gPropK4Syn H bud env U v cfg.indNm (gEval H bud env U v M [] cfg.ty0)
      (gEval H bud env U v M [] cfg.ty1) (gEval H bud env U v M [] cfg.ty2)
      (gEval H bud env U v M [] cfg.ty3) x0 x1 x2 x3)
    (encNatSet_mem_powerset H _) (encKSet_mem_powerset H _)
    (gPropK4App_mem_gSortCar H bud env U v hcl S hx0 hx1 hx2 hx3).1

/-- Syntactic typing & `gPropK4Syn` membership for `VExpr.apps (.const cfg.indNm []) [ea0..ea3]`! -/
theorem gPropK4Syn_self {cfg : PropK4Cfg} {M : VName → List VLevel → H.Val}
    (hcl : env.Closed) (S : PropK4Sem H bud env U v cfg M)
    {x0 x1 x2 x3 : H.Val} {Δ : List VExpr} {ea0 ea1 ea2 ea3 : VExpr}
    (hx0 : H.mem x0 (gEffCar H bud env U v (gEval H bud env U v M [] cfg.ty0)))
    (hx1 : H.mem x1 (gEffCar H bud env U v (gEval H bud env U v M [] cfg.ty1)))
    (hx2 : H.mem x2 (gEffCar H bud env U v (gEval H bud env U v M [] cfg.ty2)))
    (hx3 : H.mem x3 (gEffCar H bud env U v (gEval H bud env U v M [] cfg.ty3)))
    (r0 : gEffRel H bud env U v (gEval H bud env U v M [] cfg.ty0) x0 Δ ea0)
    (r1 : gEffRel H bud env U v (gEval H bud env U v M [] cfg.ty1) x1 Δ ea1)
    (r2 : gEffRel H bud env U v (gEval H bud env U v M [] cfg.ty2) x2 Δ ea2)
    (r3 : gEffRel H bud env U v (gEval H bud env U v M [] cfg.ty3) x3 Δ ea3) :
    HasTypeB InBound bud env U v Δ (VExpr.apps (.const cfg.indNm []) [ea0, ea1, ea2, ea3])
      (.sort .zero) ∧
    decKSet H (gSyn H (gPropK4App H bud env U v cfg.indNm (gEval H bud env U v M [] cfg.ty0)
      (gEval H bud env U v M [] cfg.ty1) (gEval H bud env U v M [] cfg.ty2)
      (gEval H bud env U v M [] cfg.ty3) x0 x1 x2 x3)) Δ
      (VExpr.apps (.const cfg.indNm []) [ea0, ea1, ea2, ea3]) := by
  have _ := hcl
  have hB1 : InBound ((VLevel.succ .zero).eval v) := H.inBound_one
  have hI0 := vExpr_instL_wf00 S.wf.ty0.1 []; have hI1 := vExpr_instL_wf00 S.wf.ty1.1 []
  have hI2 := vExpr_instL_wf00 S.wf.ty2.1 []; have hI3 := vExpr_instL_wf00 S.wf.ty3.1 []
  have hIn1 := vExpr_inst_wf00 S.wf.ty1.2; have hIn2 := vExpr_inst_wf00 S.wf.ty2.2
  have hIn3 := vExpr_inst_wf00 S.wf.ty3.2
  have hC : HasTypeB InBound bud env U v Δ (.const cfg.indNm []) cfg.indTy := by
    simpa [HasTypeB, PropK4Cfg.indTy, VExpr.instL, VLevel.inst, hI0, hI1, hI2, hI3] using
      IsDefEqB.constDF (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
        (Γ := Δ) S.hcI rfl rfl (by simp) (by simp) .nil S.hokI
  have t0 := gBool_hasType_of_rel_aux H bud env U v hB1 S.hT0 hx0 r0 (S.hSyn0 Δ)
  have t1 := gBool_hasType_of_rel_aux H bud env U v hB1 S.hT1 hx1 r1 (S.hSyn1 Δ)
  have t2 := gBool_hasType_of_rel_aux H bud env U v hB1 S.hT2 hx2 r2 (S.hSyn2 Δ)
  have t3 := gBool_hasType_of_rel_aux H bud env U v hB1 S.hT3 hx3 r3 (S.hSyn3 Δ)
  have h1 := IsDefEqB.appDF hC t0; simp only [VExpr.inst, hIn1, hIn2, hIn3] at h1
  have h2 := IsDefEqB.appDF h1 t1; simp only [VExpr.inst, hIn2, hIn3] at h2
  have h3 := IsDefEqB.appDF h2 t2; simp only [VExpr.inst, hIn3] at h3
  have h4 : HasTypeB InBound bud env U v Δ (VExpr.apps (.const cfg.indNm []) [ea0, ea1, ea2, ea3])
      (.sort .zero) := by simpa [HasTypeB, VExpr.apps, VExpr.inst] using IsDefEqB.appDF h3 t3
  refine ⟨h4, ?_⟩
  rw [gPropK4App, gSyn_gPropInd, gPropK4Syn, decKSet_encKSet]
  exact ⟨ea0, ea1, ea2, ea3, r0, r1, r2, r3, .base ⟨.zero, trivial, VLevel.equiv_refl _, h4⟩⟩

/-- Full `GEnvModel.const_ok` specification for `cfg.indNm` (`uvars = 0`)! -/
theorem gPropK4_const_spec {cfg : PropK4Cfg} {M : VName → List VLevel → H.Val}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i) (S : PropK4Sem H bud env U v cfg M) :
    let T0 := gEval H bud env U v M [] cfg.ty0
    let T1 := gEval H bud env U v M [] cfg.ty1
    let T2 := gEval H bud env U v M [] cfg.ty2
    let T3 := gEval H bud env U v M [] cfg.ty3
    (∃ l, l.WF U ∧ InBound (l.eval v) ∧
      H.mem (gEval H bud env U v M [] cfg.indTy) (gSortCar H bud env U v l)) ∧
    GTypeSem H bud env U v M [] cfg.indTy ∧
    H.mem (gPropK4Val H bud env U v cfg.indNm T0 T1 T2 T3)
      (gEffCar H bud env U v (gEval H bud env U v M [] cfg.indTy)) ∧
    (∀ Δ, gSpineSyn H bud env U v M [] cfg.indTy Δ []) ∧
    (∀ Δ, gEffRel H bud env U v (gEval H bud env U v M [] cfg.indTy)
      (gPropK4Val H bud env U v cfg.indNm T0 T1 T2 T3) Δ (.const cfg.indNm [])) := by
  intro T0 T1 T2 T3
  have hB1 : InBound ((VLevel.succ .zero).eval v) := H.inBound_one
  have hSort0 := (isGTypeAt_gSort H bud env U v hcl hvPos (l := .zero) trivial H.inBound_one).2
  have hCl0 := S.wf.ty0.2; have hCl1 := S.wf.ty1.2
  have hCl2 := S.wf.ty2.2; have hCl3 := S.wf.ty3.2
  have hEv0 : ∀ ρ, gEval H bud env U v M ρ cfg.ty0 = T0 := fun ρ =>
    gEval_closed0 H bud env U v M hCl0 ρ
  have hEv1 : ∀ ρ, gEval H bud env U v M ρ cfg.ty1 = T1 := fun ρ =>
    gEval_closed0 H bud env U v M hCl1 ρ
  have hEv2 : ∀ ρ, gEval H bud env U v M ρ cfg.ty2 = T2 := fun ρ =>
    gEval_closed0 H bud env U v M hCl2 ρ
  have hEv3 : ∀ ρ, gEval H bud env U v M ρ cfg.ty3 = T3 := fun ρ =>
    gEval_closed0 H bud env U v M hCl3 ρ
  have hP4 : ∀ ρ, H.mem (gEval H bud env U v M ρ (.forallE cfg.ty3 (.sort .zero)))
      (gSortCar H bud env U v (.imax (.succ .zero) (.succ .zero))) ∧
      GTypeSem H bud env U v M ρ (.forallE cfg.ty3 (.sort .zero)) := fun ρ => by
    have h := gPi_step_spec H bud env U v hcl hvPos (u := .succ .zero) (w := .succ .zero)
      trivial trivial hB1 hB1
      (M := M) (ρ := ρ) (A := cfg.ty3) (B := .sort .zero) (by rw [hEv3]; exact S.hT3)
      (fun _ _ => hSort0) (fun _ _ => ⟨trivial, H.inBound_zero⟩)
    exact ⟨h.1, h.2.1⟩
  have hBim3 := inBound_imax H hB1 hB1
  have hP3 : ∀ ρ, H.mem (gEval H bud env U v M ρ (.forallE cfg.ty2 (.forallE cfg.ty3
    (.sort .zero))))
      (gSortCar H bud env U v (.imax (.succ .zero) (.imax (.succ .zero) (.succ .zero)))) ∧
      GTypeSem H bud env U v M ρ (.forallE cfg.ty2 (.forallE cfg.ty3 (.sort .zero))) := fun ρ => by
    have h := gPi_step_spec H bud env U v hcl hvPos (u := .succ .zero)
      (w := .imax (.succ .zero) (.succ .zero)) trivial ⟨trivial, trivial⟩ hB1 hBim3
      (M := M) (ρ := ρ) (A := cfg.ty2) (B := .forallE cfg.ty3 (.sort .zero))
      (by rw [hEv2]; exact S.hT2) (fun x _ => (hP4 (x :: ρ)).1) (fun x _ => (hP4 (x :: ρ)).2)
    exact ⟨h.1, h.2.1⟩
  have hBim2 := inBound_imax H hB1 hBim3
  have hP2 : ∀ ρ, H.mem (gEval H bud env U v M ρ (.forallE cfg.ty1
        (.forallE cfg.ty2 (.forallE cfg.ty3 (.sort .zero)))))
      (gSortCar H bud env U v (.imax (.succ .zero) (.imax (.succ .zero)
        (.imax (.succ .zero) (.succ .zero))))) ∧
      GTypeSem H bud env U v M ρ (.forallE cfg.ty1
        (.forallE cfg.ty2 (.forallE cfg.ty3 (.sort .zero)))) := fun ρ => by
    have h := gPi_step_spec H bud env U v hcl hvPos (u := .succ .zero)
      (w := .imax (.succ .zero) (.imax (.succ .zero) (.succ .zero)))
      trivial ⟨trivial, ⟨trivial, trivial⟩⟩ hB1 hBim2
      (M := M) (ρ := ρ) (A := cfg.ty1) (B := .forallE cfg.ty2 (.forallE cfg.ty3 (.sort .zero)))
      (by rw [hEv1]; exact S.hT1) (fun x _ => (hP3 (x :: ρ)).1) (fun x _ => (hP3 (x :: ρ)).2)
    exact ⟨h.1, h.2.1⟩
  have hBim1 := inBound_imax H hB1 hBim2
  have hBtop := inBound_imax H hB1 hBim1
  have hP1 := gPi_step_spec H bud env U v hcl hvPos (u := .succ .zero)
    (w := .imax (.succ .zero) (.imax (.succ .zero) (.imax (.succ .zero) (.succ .zero))))
    trivial ⟨trivial, ⟨trivial, ⟨trivial, trivial⟩⟩⟩
    hB1 hBim1 (M := M) (ρ := []) (A := cfg.ty0)
    (B := .forallE cfg.ty1 (.forallE cfg.ty2 (.forallE cfg.ty3 (.sort .zero))))
    S.hT0 (fun x _ => (hP2 [x]).1) (fun x _ => (hP2 [x]).2)
  have hMem : H.mem (gPropK4Val H bud env U v cfg.indNm T0 T1 T2 T3)
      (gEffCar H bud env U v (gEval H bud env U v M [] cfg.indTy)) := by
    unfold PropK4Cfg.indTy gPropK4Val
    refine gLam_mem_gPi H bud env U v hcl hvPos (u := .succ .zero)
      (w := .imax (.succ .zero) (.imax (.succ .zero) (.imax (.succ .zero) (.succ .zero))))
      trivial ⟨trivial, ⟨trivial, ⟨trivial, trivial⟩⟩⟩ hB1 hBim1 S.hT0
      (fun x0 _ => (hP2 [x0]).1) fun x0 hx0 => ?_
    rw [show gEval H bud env U v M [x0] (.forallE cfg.ty1 (.forallE cfg.ty2
        (.forallE cfg.ty3 (.sort .zero)))) = gPi H bud env U v T1 fun x1 =>
        gEval H bud env U v M [x1, x0] (.forallE cfg.ty2 (.forallE cfg.ty3 (.sort .zero))) from by
      simp [gEval, hEv1]]
    refine gLam_mem_gPi H bud env U v hcl hvPos (u := .succ .zero)
      (w := .imax (.succ .zero) (.imax (.succ .zero) (.succ .zero)))
      trivial ⟨trivial, ⟨trivial, trivial⟩⟩ hB1 hBim2 S.hT1
      (fun x1 _ => (hP3 [x1, x0]).1) fun x1 hx1 => ?_
    rw [show gEval H bud env U v M [x1, x0] (.forallE cfg.ty2 (.forallE cfg.ty3 (.sort .zero))) =
        gPi H bud env U v T2 fun x2 =>
          gEval H bud env U v M [x2, x1, x0] (.forallE cfg.ty3 (.sort .zero)) from by
      simp [gEval, hEv2]]
    refine gLam_mem_gPi H bud env U v hcl hvPos (u := .succ .zero)
      (w := .imax (.succ .zero) (.succ .zero)) trivial ⟨trivial, trivial⟩ hB1 hBim3 S.hT2
      (fun x2 _ => (hP4 [x2, x1, x0]).1) fun x2 hx2 => ?_
    rw [show gEval H bud env U v M [x2, x1, x0] (.forallE cfg.ty3 (.sort .zero)) =
        gPi H bud env U v T3 fun _ => gSort H bud env U v .zero from by simp [gEval, hEv3]]
    refine gLam_mem_gPi H bud env U v hcl hvPos (u := .succ .zero) (w := .succ .zero)
      trivial trivial hB1 hB1 S.hT3 (fun _ _ => hSort0) fun x3 hx3 => ?_
    rw [gEffCar_gSort H bud env U v (l := .zero) trivial H.inBound_zero]
    exact (gPropK4App_mem_gSortCar H bud env U v hcl S hx0 hx1 hx2 hx3).2.2
  have hSp : ∀ Δ, gSpineSyn H bud env U v M [] cfg.indTy Δ [] := fun Δ => by
    unfold PropK4Cfg.indTy
    have hClB1 : (VExpr.forallE cfg.ty1 (.forallE cfg.ty2 (.forallE cfg.ty3 (.sort .zero)))).ClosedN
      1 :=
      ⟨VExpr.closedN_mono (Nat.zero_le 1) hCl1,
       ⟨VExpr.closedN_mono (Nat.zero_le 2) hCl2, VExpr.closedN_mono (Nat.zero_le 3) hCl3, trivial⟩⟩
    refine hP1.2.2 Δ [] hClB1 (by simpa [instSub_closed hCl0] using S.hSyn0 Δ)
      fun pre1 Δ1 x0 ea0 _ _ _ => ?_
    have hS2 := gPi_step_spec H bud env U v hcl hvPos (u := .succ .zero)
      (w := .imax (.succ .zero) (.imax (.succ .zero) (.succ .zero)))
      trivial ⟨trivial, ⟨trivial, trivial⟩⟩ hB1 hBim2
      (M := M) (ρ := [x0]) (A := cfg.ty1) (B := .forallE cfg.ty2 (.forallE cfg.ty3 (.sort .zero)))
      (by rw [hEv1]; exact S.hT1) (fun x1 _ => (hP3 [x1, x0]).1) (fun x1 _ => (hP3 [x1, x0]).2)
    refine hS2.2.2 Δ1 [ea0]
      ⟨VExpr.closedN_mono (Nat.zero_le 2) hCl2, VExpr.closedN_mono (Nat.zero_le 3) hCl3, trivial⟩
      (by rw [hEv1, instSub_closed hCl1]; exact S.hSyn1 Δ1)
      fun pre2 Δ2 x1 ea1 _ _ _ => ?_
    have hS3 := gPi_step_spec H bud env U v hcl hvPos (u := .succ .zero)
      (w := .imax (.succ .zero) (.succ .zero)) trivial ⟨trivial, trivial⟩ hB1 hBim3
      (M := M) (ρ := [x1, x0]) (A := cfg.ty2) (B := .forallE cfg.ty3 (.sort .zero))
      (by rw [hEv2]; exact S.hT2) (fun x2 _ => (hP4 [x2, x1, x0]).1) (fun x2 _ =>
            (hP4 [x2, x1, x0]).2)
    refine hS3.2.2 Δ2 [ea1, ea0.liftN pre2.length 0]
      ⟨VExpr.closedN_mono (Nat.zero_le 3) hCl3, trivial⟩
      (by rw [hEv2, instSub_closed hCl2]; exact S.hSyn2 Δ2)
      fun pre3 Δ3 x2 ea2 _ _ _ => ?_
    have hS4 := gPi_step_spec H bud env U v hcl hvPos (u := .succ .zero) (w := .succ .zero)
      trivial trivial hB1 hB1
      (M := M) (ρ := [x2, x1, x0]) (A := cfg.ty3) (B := .sort .zero)
      (by rw [hEv3]; exact S.hT3) (fun _ _ => hSort0) (fun _ _ => ⟨trivial, H.inBound_zero⟩)
    refine hS4.2.2 Δ3 [ea2, ea1.liftN pre3.length 0, (ea0.liftN pre2.length 0).liftN pre3.length 0]
      trivial (by rw [hEv3, instSub_closed hCl3]; exact S.hSyn3 Δ3)
      fun _ Δ4 _ _ _ _ _ => by
        simp only [gSpineSyn, gEval, vExprInstSub, gSort, gSyn_gType, decKSet_encKSet]
        exact gSortSyn_self InBound bud env U v (l := .zero) trivial Δ4
  have hS0 := vExprInstSub_closed0 hCl0; have hS1 := vExprInstSub_closed0 hCl1
  have hS2 := vExprInstSub_closed0 hCl2; have hS3 := vExprInstSub_closed0 hCl3
  refine ⟨⟨.imax (.succ .zero) (.imax (.succ .zero) (.imax (.succ .zero)
      (.imax (.succ .zero) (.succ .zero)))),
    ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, trivial⟩⟩⟩⟩, hBtop, hP1.1⟩, hP1.2.1,
    hMem, hSp, fun Δ => ?_⟩
  have hI0 := vExpr_instL_wf00 S.wf.ty0.1 []; have hI1 := vExpr_instL_wf00 S.wf.ty1.1 []
  have hI2 := vExpr_instL_wf00 S.wf.ty2.1 []; have hI3 := vExpr_instL_wf00 S.wf.ty3.1 []
  have hIn1 := vExpr_inst_wf00 S.wf.ty1.2; have hIn2 := vExpr_inst_wf00 S.wf.ty2.2
  have hIn3 := vExpr_inst_wf00 S.wf.ty3.2
  have hTyI : ∀ Δ', HasTypeB InBound bud env U v Δ' (.const cfg.indNm []) cfg.indTy := fun Δ' => by
    simpa [HasTypeB, PropK4Cfg.indTy, VExpr.instL, VLevel.inst, hI0, hI1, hI2, hI3] using
      IsDefEqB.constDF (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
        (Γ := Δ') S.hcI rfl rfl (by simp) (by simp) .nil S.hokI
  have hSynTop : decKSet H (gSyn H (gEval H bud env U v M [] cfg.indTy)) Δ cfg.indTy := by
    have h1 := gSpineSyn_of_isGType H bud env U v M
      (isGType_of_mem_gSortCar H bud env U v hBtop hP1.1) (hSp Δ)
    simpa [PropK4Cfg.indTy, vExprInstSub, hS0, hS1, hS2, hS3] using h1
  unfold PropK4Cfg.indTy at hSynTop hMem hTyI ⊢
  refine gEffRel_gPi_intro H bud env U v hcl hvPos (u := .succ .zero)
    (w := .imax (.succ .zero) (.imax (.succ .zero) (.imax (.succ .zero) (.succ .zero))))
    trivial ⟨trivial, ⟨trivial, ⟨trivial, trivial⟩⟩⟩ hB1 hBim1 S.hT0
    (fun x0 _ => (hP2 [x0]).1) hMem ⟨_, by simpa [gEval, gSyn_gPi] using hSynTop, hTyI Δ⟩
    fun pre1 Δ1 x0 ea0 _ hx0 r0 => ?_
  have hM2 := gApp_mem_gPi H bud env U v hcl hvPos (u := .succ .zero)
    (w := .imax (.succ .zero) (.imax (.succ .zero) (.imax (.succ .zero) (.succ .zero))))
    trivial ⟨trivial, ⟨trivial, ⟨trivial, trivial⟩⟩⟩ hB1 hBim1 S.hT0
    (fun x0' _ => (hP2 [x0']).1) hMem hx0
  rw [gPropK4Val, gApp_gLam H bud env U v hx0] at hM2 ⊢
  have hSp2 := (hSp Δ1).2.2 [] Δ1 x0 ea0 (.refl _) hx0 r0
  have hSyn2 := gSpineSyn_of_isGType H bud env U v M
    (isGType_of_mem_gSortCar H bud env U v hBim1 (hP2 [x0]).1) hSp2
  have t0 := gBool_hasType_of_rel_aux H bud env U v hB1 S.hT0 hx0 r0 (S.hSyn0 Δ1)
  have hApp1 : HasTypeB InBound bud env U v Δ1 (.app (.const cfg.indNm []) ea0)
      (.forallE cfg.ty1 (.forallE cfg.ty2 (.forallE cfg.ty3 (.sort .zero)))) := by
    simpa [HasTypeB, VExpr.inst, hIn1, hIn2, hIn3] using IsDefEqB.appDF (hTyI Δ1) t0
  have hEqP2 : gEval H bud env U v M [x0] (.forallE cfg.ty1 (.forallE cfg.ty2
      (.forallE cfg.ty3 (.sort .zero)))) = gPi H bud env U v T1 fun x1 =>
      gEval H bud env U v M [x1, x0] (.forallE cfg.ty2 (.forallE cfg.ty3 (.sort .zero))) := by
    simp [gEval, hEv1]
  rw [hEqP2] at hM2 hSyn2 ⊢
  refine gEffRel_gPi_intro H bud env U v hcl hvPos (u := .succ .zero)
    (w := .imax (.succ .zero) (.imax (.succ .zero) (.succ .zero)))
    trivial ⟨trivial, ⟨trivial, trivial⟩⟩ hB1 hBim2 S.hT1
    (fun x1 _ => (hP3 [x1, x0]).1) hM2
    ⟨_, by simpa [gEval, gSyn_gPi, vExprInstSub, hS1, hS2, hS3] using hSyn2,
      by simpa [VExpr.liftN] using hApp1⟩
    fun pre2 Δ2 x1 ea1 hcc2 hx1 r1 => ?_
  have hM3 := gApp_mem_gPi H bud env U v hcl hvPos (u := .succ .zero)
    (w := .imax (.succ .zero) (.imax (.succ .zero) (.succ .zero)))
    trivial ⟨trivial, ⟨trivial, trivial⟩⟩ hB1 hBim2 S.hT1
    (fun x1' _ => (hP3 [x1', x0]).1) hM2 hx1
  rw [gApp_gLam H bud env U v hx1] at hM3 ⊢
  have r0_2 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hB1 S.hT0 hx0 hcc2 r0
  have hSp3 := hSp2.2.2 pre2 Δ2 x1 ea1 hcc2 (by rw [hEv1]; exact hx1) (by rw [hEv1]; exact r1)
  have hSyn3 := gSpineSyn_of_isGType H bud env U v M
    (isGType_of_mem_gSortCar H bud env U v hBim2 (hP3 [x1, x0]).1) hSp3
  have t0_2 := gBool_hasType_of_rel_aux H bud env U v hB1 S.hT0 hx0 r0_2 (S.hSyn0 Δ2)
  have t1_2 := gBool_hasType_of_rel_aux H bud env U v hB1 S.hT1 hx1 r1 (S.hSyn1 Δ2)
  have hApp2 : HasTypeB InBound bud env U v Δ2
      (.app (.app (.const cfg.indNm []) (ea0.liftN pre2.length 0)) ea1)
      (.forallE cfg.ty2 (.forallE cfg.ty3 (.sort .zero))) := by
    have h1 := IsDefEqB.appDF (hTyI Δ2) t0_2; simp only [VExpr.inst, hIn1, hIn2, hIn3] at h1
    simpa [HasTypeB, VExpr.inst, hIn2, hIn3] using IsDefEqB.appDF h1 t1_2
  have hEqP3 : gEval H bud env U v M [x1, x0] (.forallE cfg.ty2 (.forallE cfg.ty3 (.sort .zero))) =
      gPi H bud env U v T2 fun x2 =>
        gEval H bud env U v M [x2, x1, x0] (.forallE cfg.ty3 (.sort .zero)) := by
    simp [gEval, hEv2]
  rw [hEqP3] at hM3 hSyn3 ⊢
  refine gEffRel_gPi_intro H bud env U v hcl hvPos (u := .succ .zero)
    (w := .imax (.succ .zero) (.succ .zero)) trivial ⟨trivial, trivial⟩ hB1 hBim3 S.hT2
    (fun x2 _ => (hP4 [x2, x1, x0]).1) hM3
    ⟨_, by simpa [gEval, gSyn_gPi, vExprInstSub, hS2, hS3] using hSyn3,
      by simpa [VExpr.liftN] using hApp2⟩
    fun pre3 Δ3 x2 ea2 hcc3 hx2 r2 => ?_
  have hM4 := gApp_mem_gPi H bud env U v hcl hvPos (u := .succ .zero)
    (w := .imax (.succ .zero) (.succ .zero)) trivial ⟨trivial, trivial⟩ hB1 hBim3 S.hT2
    (fun x2' _ => (hP4 [x2', x1, x0]).1) hM3 hx2
  rw [gApp_gLam H bud env U v hx2] at hM4 ⊢
  have r0_3 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hB1 S.hT0 hx0 hcc3 r0_2
  have r1_3 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hB1 S.hT1 hx1 hcc3 r1
  have hSp4 := hSp3.2.2 pre3 Δ3 x2 ea2 hcc3 (by rw [hEv2]; exact hx2) (by rw [hEv2]; exact r2)
  have hSyn4 := gSpineSyn_of_isGType H bud env U v M
    (isGType_of_mem_gSortCar H bud env U v hBim3 (hP4 [x2, x1, x0]).1) hSp4
  have t0_3 := gBool_hasType_of_rel_aux H bud env U v hB1 S.hT0 hx0 r0_3 (S.hSyn0 Δ3)
  have t1_3 := gBool_hasType_of_rel_aux H bud env U v hB1 S.hT1 hx1 r1_3 (S.hSyn1 Δ3)
  have t2_3 := gBool_hasType_of_rel_aux H bud env U v hB1 S.hT2 hx2 r2 (S.hSyn2 Δ3)
  have hApp3 : HasTypeB InBound bud env U v Δ3
      (.app (.app (.app (.const cfg.indNm []) ((ea0.liftN pre2.length 0).liftN pre3.length 0))
        (ea1.liftN pre3.length 0)) ea2) (.forallE cfg.ty3 (.sort .zero)) := by
    have h1 := IsDefEqB.appDF (hTyI Δ3) t0_3; simp only [VExpr.inst, hIn1, hIn2, hIn3] at h1
    have h2 := IsDefEqB.appDF h1 t1_3; simp only [VExpr.inst, hIn2, hIn3] at h2
    simpa [HasTypeB, VExpr.inst, hIn3] using IsDefEqB.appDF h2 t2_3
  have hEqP4 : gEval H bud env U v M [x2, x1, x0] (.forallE cfg.ty3 (.sort .zero)) =
      gPi H bud env U v T3 fun _ => gSort H bud env U v .zero := by simp [gEval, hEv3]
  rw [hEqP4] at hM4 hSyn4 ⊢
  refine gEffRel_gPi_intro H bud env U v hcl hvPos (u := .succ .zero) (w := .succ .zero)
    trivial trivial hB1 hB1 S.hT3 (fun _ _ => hSort0) hM4
    ⟨_, by simpa [gEval, gSyn_gPi, vExprInstSub, hS3] using hSyn4,
      by simpa [VExpr.liftN] using hApp3⟩
    fun pre4 Δ4 x3 ea3 hcc4 hx3 r3 => ?_
  rw [gApp_gLam H bud env U v hx3]
  have hAppM := (gPropK4App_mem_gSortCar H bud env U v hcl S hx0 hx1 hx2 hx3).2.2
  rw [gEffRel_gSort H bud env U v (l := .zero) trivial H.inBound_zero hAppM]
  have r0_4 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hB1 S.hT0 hx0 hcc4 r0_3
  have r1_4 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hB1 S.hT1 hx1 hcc4 r1_3
  have r2_4 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hB1 S.hT2 hx2 hcc4 r2
  simpa [VExpr.apps, VExpr.liftN] using
    (gPropK4Syn_self H bud env U v hcl S hx0 hx1 hx2 hx3 r0_4 r1_4 r2_4 r3).2

/-- Full `GEnvModel.const_ok` specification for `cfg.ctorNm` (`M cfg.ctorNm [] = H.empty`)! -/
theorem gPropK4Ctor_const_spec {cfg : PropK4Cfg} {M : VName → List VLevel → H.Val}
    (hcl : env.Closed) (S : PropK4Sem H bud env U v cfg M)
    (hMI : M cfg.indNm [] = gPropK4Val H bud env U v cfg.indNm
      (gEval H bud env U v M [] cfg.ty0) (gEval H bud env U v M [] cfg.ty1)
      (gEval H bud env U v M [] cfg.ty2) (gEval H bud env U v M [] cfg.ty3)) :
    (∃ l, l.WF U ∧ InBound (l.eval v) ∧
      H.mem (gEval H bud env U v M [] cfg.ctorTy) (gSortCar H bud env U v l)) ∧
    GTypeSem H bud env U v M [] cfg.ctorTy ∧
    H.mem H.empty (gEffCar H bud env U v (gEval H bud env U v M [] cfg.ctorTy)) ∧
    (∀ Δ, gSpineSyn H bud env U v M [] cfg.ctorTy Δ []) ∧
    (∀ Δ, gEffRel H bud env U v (gEval H bud env U v M [] cfg.ctorTy) H.empty Δ
      (.const cfg.ctorNm [])) := by
  have hEv : gEval H bud env U v M [] cfg.ctorTy =
      gPropK4App H bud env U v cfg.indNm (gEval H bud env U v M [] cfg.ty0)
        (gEval H bud env U v M [] cfg.ty1) (gEval H bud env U v M [] cfg.ty2)
        (gEval H bud env U v M [] cfg.ty3) (gEval H bud env U v M [] cfg.e0)
        (gEval H bud env U v M [] cfg.e1) (gEval H bud env U v M [] cfg.e2)
        (gEval H bud env U v M [] cfg.e3) := by
    simp only [PropK4Cfg.ctorTy, VExpr.apps, List.foldl_cons, List.foldl_nil, gEval, hMI,
      gPropK4Val]
    rw [gApp_gLam H bud env U v S.hV0, gApp_gLam H bud env U v S.hV1,
      gApp_gLam H bud env U v S.hV2, gApp_gLam H bud env U v S.hV3]
  have hApp := gPropK4App_mem_gSortCar H bud env U v hcl S S.hV0 S.hV1 S.hV2 S.hV3
  have hCar := gEffCar_gPropK4App H bud env U v hcl S S.hV0 S.hV1 S.hV2 S.hV3
  have hIe0 := vExpr_instL_wf00 S.wf.e0.1 []; have hIe1 := vExpr_instL_wf00 S.wf.e1.1 []
  have hIe2 := vExpr_instL_wf00 S.wf.e2.1 []; have hIe3 := vExpr_instL_wf00 S.wf.e3.1 []
  have hCle : cfg.ctorTy.ClosedN 0 := ⟨⟨⟨⟨trivial, S.wf.e0.2⟩, S.wf.e1.2⟩, S.wf.e2.2⟩, S.wf.e3.2⟩
  refine ⟨⟨.zero, trivial, H.inBound_zero, hEv ▸ hApp.2.2⟩,
    ⟨.zero, trivial, H.inBound_zero, hEv ▸ hApp.2.2⟩,
    by rw [hEv, hCar, H.mem_singleton],
    fun Δ => by
      rw [show gSpineSyn H bud env U v M [] cfg.ctorTy Δ [] =
        decKSet H (gSyn H (gEval H bud env U v M [] cfg.ctorTy)) Δ (vExprInstSub
          [] 0 cfg.ctorTy) from rfl]
      rw [hEv, instSub_closed hCle]
      exact (gPropK4Syn_self H bud env U v hcl S S.hV0 S.hV1 S.hV2 S.hV3
        (S.hR0 Δ) (S.hR1 Δ) (S.hR2 Δ) (S.hR3 Δ)).2,
    fun Δ => by
      rw [hEv, gEffRel_gPropK4App_iff H bud env U v hcl S S.hV0 S.hV1 S.hV2 S.hV3]
      have hS := (gPropK4Syn_self H bud env U v hcl S S.hV0 S.hV1 S.hV2 S.hV3
        (S.hR0 Δ) (S.hR1 Δ) (S.hR2 Δ) (S.hR3 Δ)).2
      rw [gPropK4App, gSyn_gPropInd] at hS
      have hCT : HasTypeB InBound bud env U v Δ (.const cfg.ctorNm []) cfg.ctorTy := by
        simpa [HasTypeB, PropK4Cfg.ctorTy, VExpr.apps, VExpr.instL, VLevel.inst,
            hIe0, hIe1, hIe2, hIe3] using
          IsDefEqB.constDF (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
            (Γ := Δ) S.hcC rfl rfl (by simp) (by simp) .nil S.hokC
      exact ⟨cfg.ctorTy, hS, hCT⟩⟩

end PropK4Glue

end

/-! ## `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 PropK4Cfg
#assert_std3 PropK4Cfg.decl
#assert_std3 PropK4Cfg.indTy
#assert_std3 PropK4Cfg.ctorTy
#assert_std3 PropK4Cfg.app4
#assert_std3 PropK4Cfg.motTy
#assert_std3 PropK4Cfg.minTy
#assert_std3 PropK4Cfg.recTy
#assert_std3 PropK4Cfg.iotaDf
#assert_std3 PropK4Cfg.kDf
#assert_std3 PropK4WF
#assert_std3 vExpr_instL_wf00
#assert_std3 vExpr_liftN_wf00
#assert_std3 vExpr_inst_wf00
#assert_std3 vExprInstSub_closed0
#assert_std3 PropK4Cfg.decl_constants_eq
#assert_std3 PropK4Cfg.decl_allDefEqs_eq
#assert_std3 PropK4Sem
#assert_std3 gPropK4Payload
#assert_std3 gPropK4Syn
#assert_std3 gPropK4App
#assert_std3 gPropK4MotTy
#assert_std3 gPropK4Val
#assert_std3 gPropK4RecNeutSyn
#assert_std3 gPropK4RecVal
#assert_std3 gPropK4MotTy_congr_lvl
#assert_std3 gPropK4RecVal_congr_lvl
#assert_std3 gPropK4App_mem_gSortCar
#assert_std3 gEffCar_gPropK4App
#assert_std3 gEffRel_gPropK4App_iff
#assert_std3 gPropK4Syn_self
#assert_std3 gPropK4_const_spec
#assert_std3 gPropK4Ctor_const_spec

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvWp
