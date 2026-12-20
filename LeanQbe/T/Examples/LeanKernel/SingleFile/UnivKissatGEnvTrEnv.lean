/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvEnv
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormTop
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Concrete 10-Decl `LkEnv`, `TrEnvCastB`, & Exact `VDefEq` Characterization
(`SingleFile/UnivKissatGEnvTrEnv`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) companion to `UnivKissatGEnvEnv`:

1. **Closed-Form Recursor Types & All 15 `VDefEq` Rules (`envKissat1..10`):**
   - Explicit closed-form `VExpr` / `VDefEq` formulas for `False.rec`, `Nat` (2 iota),
     `String` & `ByteArray` (parametric 1-field struct: iota + struct-η + projRed), `Eq` (iota + K),
     and `NativeBinWp` (iota + K), proved equal to `VInductDecl.allDefEqs` symbolically!
   - Complete `Closed`, `constants`, and `defeqs` characterizations across ALL 10 prefixes
     `envKissat1..envKissat10` and `envKissat9ModeV`.
2. **Exact `LkEnv` Mirror (`lkenvKissat1..6`, `lkenvKissat10Mk`), `TrEnvCastB`, &
   `EnvFreshAligned`:**
   - `trEnvCastB_kissat6` (`6`-decl prefix) and `trEnvCastB_kissat10Mk` (`10`-decl full Kissat
     environment with `ocKissat10`), plus `envFreshAligned_kissat10Mk`!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvTrEnv

open scoped LeanQbe.T.BvHom
open LeanQbe.T hiding VEnv
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.DeclCicBridge
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Cert
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveStepCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveWitnessHelpers
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvEnv

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivKissatGEnvTrEnv leaked arch imports: {arch.toList}"

public section

/-! ## 1. Closed-Form Recursor Types & Exact `allDefEqs` Formulas -/

@[expose] def falseRecTyK : VExpr :=
  .forallE (.forallE (.const vNameFalse []) (.sort (.param 0)))
    (.forallE (.const vNameFalse []) (.app (.bvar 1) (.bvar 0)))

@[expose] def natRecTyK : VExpr :=
  .forallE (.forallE (.const vNameNat []) (.sort (.param 0)))
    (.forallE (.app (.bvar 0) (.const vNameNatZero []))
      (.forallE (.forallE (.const vNameNat [])
          (.forallE (.app (.bvar 2) (.bvar 0))
            (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 1)))))
        (.forallE (.const vNameNat []) (.app (.bvar 3) (.bvar 0)))))

@[expose] def natIotaZeroDfK : VDefEq :=
  ⟨1,
    .lam (.forallE (.const vNameNat []) (.sort (.param 0)))
      (.lam (.app (.bvar 0) (.const vNameNatZero []))
        (.lam (.forallE (.const vNameNat [])
            (.forallE (.app (.bvar 2) (.bvar 0))
              (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 1)))))
          (.app (.app (.app (.app (.const vNameNat.mkRec [.param 0]) (.bvar 2)) (.bvar 1))
            (.bvar 0)) (.const vNameNatZero [])))),
    .lam (.forallE (.const vNameNat []) (.sort (.param 0)))
      (.lam (.app (.bvar 0) (.const vNameNatZero []))
        (.lam (.forallE (.const vNameNat [])
            (.forallE (.app (.bvar 2) (.bvar 0))
              (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 1)))))
          (.bvar 1))),
    .forallE (.forallE (.const vNameNat []) (.sort (.param 0)))
      (.forallE (.app (.bvar 0) (.const vNameNatZero []))
        (.forallE (.forallE (.const vNameNat [])
            (.forallE (.app (.bvar 2) (.bvar 0))
              (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 1)))))
          (.app (.bvar 2) (.const vNameNatZero []))))⟩

@[expose] def natIotaSuccDfK : VDefEq :=
  ⟨1,
    .lam (.forallE (.const vNameNat []) (.sort (.param 0)))
      (.lam (.app (.bvar 0) (.const vNameNatZero []))
        (.lam (.forallE (.const vNameNat [])
            (.forallE (.app (.bvar 2) (.bvar 0))
              (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 1)))))
          (.lam (.const vNameNat [])
            (.app (.app (.app (.app (.const vNameNat.mkRec [.param 0]) (.bvar 3)) (.bvar 2))
              (.bvar 1)) (.app (.const vNameNatSucc []) (.bvar 0)))))),
    .lam (.forallE (.const vNameNat []) (.sort (.param 0)))
      (.lam (.app (.bvar 0) (.const vNameNatZero []))
        (.lam (.forallE (.const vNameNat [])
            (.forallE (.app (.bvar 2) (.bvar 0))
              (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 1)))))
          (.lam (.const vNameNat [])
            (.app (.app (.bvar 1) (.bvar 0))
              (.app (.app (.app (.app (.const vNameNat.mkRec [.param 0]) (.bvar 3)) (.bvar 2))
                (.bvar 1)) (.bvar 0)))))),
    .forallE (.forallE (.const vNameNat []) (.sort (.param 0)))
      (.forallE (.app (.bvar 0) (.const vNameNatZero []))
        (.forallE (.forallE (.const vNameNat [])
            (.forallE (.app (.bvar 2) (.bvar 0))
              (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 1)))))
          (.forallE (.const vNameNat [])
            (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 0))))))⟩

/-- Parametric 1-field non-recursive struct over `Nat` (covers BOTH `String` and `ByteArray`!). -/
@[expose] def struct1RecTyK (tyNm ctorNm : VName) : VExpr :=
  .forallE (.forallE (.const tyNm []) (.sort (.param 0)))
    (.forallE (.forallE (.const vNameNat []) (.app (.bvar 1) (.app (.const ctorNm []) (.bvar 0))))
      (.forallE (.const tyNm []) (.app (.bvar 2) (.bvar 0))))

@[expose] def struct1Proj0 (tyNm : VName) (s : VExpr) : VExpr :=
  .app (.app (.app (.const tyNm.mkRec [.succ .zero])
    (.lam (.const tyNm []) (.const vNameNat [])))
    (.lam (.const vNameNat []) (.bvar 0))) s

@[expose] def struct1IotaDfK (tyNm ctorNm : VName) : VDefEq :=
  ⟨1,
    .lam (.forallE (.const tyNm []) (.sort (.param 0)))
      (.lam (.forallE (.const vNameNat []) (.app (.bvar 1) (.app (.const ctorNm []) (.bvar 0))))
        (.lam (.const vNameNat [])
          (.app (.app (.app (.const tyNm.mkRec [.param 0]) (.bvar 2)) (.bvar 1))
            (.app (.const ctorNm []) (.bvar 0))))),
    .lam (.forallE (.const tyNm []) (.sort (.param 0)))
      (.lam (.forallE (.const vNameNat []) (.app (.bvar 1) (.app (.const ctorNm []) (.bvar 0))))
        (.lam (.const vNameNat []) (.app (.bvar 1) (.bvar 0)))),
    .forallE (.forallE (.const tyNm []) (.sort (.param 0)))
      (.forallE (.forallE (.const vNameNat []) (.app (.bvar 1) (.app (.const ctorNm []) (.bvar 0))))
        (.forallE (.const vNameNat []) (.app (.bvar 2) (.app (.const ctorNm []) (.bvar 0)))))⟩

@[expose] def struct1EtaDfK (tyNm ctorNm : VName) : VDefEq :=
  ⟨0,
    .lam (.const tyNm []) (.bvar 0),
    .lam (.const tyNm []) (.app (.const ctorNm []) (struct1Proj0 tyNm (.bvar 0))),
    .forallE (.const tyNm []) (.const tyNm [])⟩

@[expose] def struct1ProjRedDfK (tyNm ctorNm : VName) : VDefEq :=
  ⟨0,
    .lam (.const vNameNat []) (struct1Proj0 tyNm (.app (.const ctorNm []) (.bvar 0))),
    .lam (.const vNameNat []) (.bvar 0),
    .forallE (.const vNameNat []) (.const vNameNat [])⟩

@[expose] def eqIndTyK : VExpr :=
  .forallE (.sort (.param 0)) (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero)))

@[expose] def eqReflTyK : VExpr :=
  .forallE (.sort (.param 0))
    (.forallE (.bvar 0)
      (VExpr.apps (.const vNameEq [.param 0]) [.bvar 1, .bvar 0, .bvar 0]))

@[expose] def eqRecTyK : VExpr :=
  .forallE (.sort (.param 1))
    (.forallE (.bvar 0)
      (.forallE (.forallE (.bvar 1)
          (.forallE (VExpr.apps (.const vNameEq [.param 1]) [.bvar 2, .bvar 1, .bvar 0])
            (.sort (.param 0))))
        (.forallE (.app (.app (.bvar 0) (.bvar 1))
            (VExpr.apps (.const vNameEqRefl [.param 1]) [.bvar 2, .bvar 1]))
          (.forallE (.bvar 3)
            (.forallE (VExpr.apps (.const vNameEq [.param 1]) [.bvar 4, .bvar 3, .bvar 0])
              (.app (.app (.bvar 3) (.bvar 1)) (.bvar 0)))))))

@[expose] def eqIotaDfK : VDefEq :=
  ⟨2,
    .lam (.sort (.param 1))
      (.lam (.bvar 0)
        (.lam (.forallE (.bvar 1)
            (.forallE (VExpr.apps (.const vNameEq [.param 1]) [.bvar 2, .bvar 1, .bvar 0])
              (.sort (.param 0))))
          (.lam (.app (.app (.bvar 0) (.bvar 1))
              (VExpr.apps (.const vNameEqRefl [.param 1]) [.bvar 2, .bvar 1]))
            (VExpr.apps (.const vNameEq.mkRec [.param 0, .param 1])
              [.bvar 3, .bvar 2, .bvar 1, .bvar 0, .bvar 2,
               VExpr.apps (.const vNameEqRefl [.param 1]) [.bvar 3, .bvar 2]])))),
    .lam (.sort (.param 1))
      (.lam (.bvar 0)
        (.lam (.forallE (.bvar 1)
            (.forallE (VExpr.apps (.const vNameEq [.param 1]) [.bvar 2, .bvar 1, .bvar 0])
              (.sort (.param 0))))
          (.lam (.app (.app (.bvar 0) (.bvar 1))
              (VExpr.apps (.const vNameEqRefl [.param 1]) [.bvar 2, .bvar 1]))
            (.bvar 0)))),
    .forallE (.sort (.param 1))
      (.forallE (.bvar 0)
        (.forallE (.forallE (.bvar 1)
            (.forallE (VExpr.apps (.const vNameEq [.param 1]) [.bvar 2, .bvar 1, .bvar 0])
              (.sort (.param 0))))
          (.forallE (.app (.app (.bvar 0) (.bvar 1))
              (VExpr.apps (.const vNameEqRefl [.param 1]) [.bvar 2, .bvar 1]))
            (.app (.app (.bvar 1) (.bvar 2))
              (VExpr.apps (.const vNameEqRefl [.param 1]) [.bvar 3, .bvar 2])))))⟩

@[expose] def eqKDfK : VDefEq :=
  ⟨2,
    .lam (.sort (.param 1))
      (.lam (.bvar 0)
        (.lam (.forallE (.bvar 1)
            (.forallE (VExpr.apps (.const vNameEq [.param 1]) [.bvar 2, .bvar 1, .bvar 0])
              (.sort (.param 0))))
          (.lam (.app (.app (.bvar 0) (.bvar 1))
              (VExpr.apps (.const vNameEqRefl [.param 1]) [.bvar 2, .bvar 1]))
            (.lam (VExpr.apps (.const vNameEq [.param 1]) [.bvar 3, .bvar 2, .bvar 2])
              (VExpr.apps (.const vNameEq.mkRec [.param 0, .param 1])
                [.bvar 4, .bvar 3, .bvar 2, .bvar 1, .bvar 3, .bvar 0]))))),
    .lam (.sort (.param 1))
      (.lam (.bvar 0)
        (.lam (.forallE (.bvar 1)
            (.forallE (VExpr.apps (.const vNameEq [.param 1]) [.bvar 2, .bvar 1, .bvar 0])
              (.sort (.param 0))))
          (.lam (.app (.app (.bvar 0) (.bvar 1))
              (VExpr.apps (.const vNameEqRefl [.param 1]) [.bvar 2, .bvar 1]))
            (.lam (VExpr.apps (.const vNameEq [.param 1]) [.bvar 3, .bvar 2, .bvar 2])
              (.bvar 1))))),
    .forallE (.sort (.param 1))
      (.forallE (.bvar 0)
        (.forallE (.forallE (.bvar 1)
            (.forallE (VExpr.apps (.const vNameEq [.param 1]) [.bvar 2, .bvar 1, .bvar 0])
              (.sort (.param 0))))
          (.forallE (.app (.app (.bvar 0) (.bvar 1))
              (VExpr.apps (.const vNameEqRefl [.param 1]) [.bvar 2, .bvar 1]))
            (.forallE (VExpr.apps (.const vNameEq [.param 1]) [.bvar 3, .bvar 2, .bvar 2])
              (.app (.app (.bvar 2) (.bvar 3)) (.bvar 0))))))⟩

@[expose] def wpIndTyK : VExpr :=
  .forallE (.const vNameString [])
    (.forallE (.const vNameByteArray [])
      (.forallE (.const vNameByteArray [])
        (.forallE (.const vNameUInt64W []) (.sort .zero))))

@[expose] def wpCtorTyK (symNat b0Nat b1Nat workCap : Nat) : VExpr :=
  VExpr.apps (.const vNameNativeBinWp [])
    [vSymExpr symNat, vBAExpr b0Nat, vBAExpr b1Nat, trNatLit workCap]

@[expose] def wpMotTyK : VExpr :=
  .forallE (.const vNameString [])
    (.forallE (.const vNameByteArray [])
      (.forallE (.const vNameByteArray [])
        (.forallE (.const vNameUInt64W [])
          (.forallE (VExpr.apps (.const vNameNativeBinWp []) [.bvar 3, .bvar 2, .bvar 1, .bvar 0])
            (.sort (.param 0))))))

@[expose] def wpMinorTyK (symNat b0Nat b1Nat workCap : Nat) : VExpr :=
  VExpr.apps (.bvar 0)
    [vSymExpr symNat, vBAExpr b0Nat, vBAExpr b1Nat, trNatLit workCap,
     .const vNameNativeBinWpCtor []]

@[expose] def wpRecTyK (symNat b0Nat b1Nat workCap : Nat) : VExpr :=
  .forallE wpMotTyK
    (.forallE (wpMinorTyK symNat b0Nat b1Nat workCap)
      (.forallE (.const vNameString [])
        (.forallE (.const vNameByteArray [])
          (.forallE (.const vNameByteArray [])
            (.forallE (.const vNameUInt64W [])
              (.forallE (VExpr.apps (.const vNameNativeBinWp [])
                  [.bvar 3, .bvar 2, .bvar 1, .bvar 0])
                (VExpr.apps (.bvar 6) [.bvar 4, .bvar 3, .bvar 2, .bvar 1, .bvar 0])))))))

@[expose] def wpIotaDfK (symNat b0Nat b1Nat workCap : Nat) : VDefEq :=
  ⟨1,
    .lam wpMotTyK
      (.lam (wpMinorTyK symNat b0Nat b1Nat workCap)
        (VExpr.apps (.const vNameNativeBinWp.mkRec [.param 0])
          [.bvar 1, .bvar 0, vSymExpr symNat, vBAExpr b0Nat, vBAExpr b1Nat, trNatLit workCap,
           .const vNameNativeBinWpCtor []])),
    .lam wpMotTyK (.lam (wpMinorTyK symNat b0Nat b1Nat workCap) (.bvar 0)),
    .forallE wpMotTyK
      (.forallE (wpMinorTyK symNat b0Nat b1Nat workCap)
        (VExpr.apps (.bvar 1)
          [vSymExpr symNat, vBAExpr b0Nat, vBAExpr b1Nat, trNatLit workCap,
           .const vNameNativeBinWpCtor []]))⟩

@[expose] def wpKDfK (symNat b0Nat b1Nat workCap : Nat) : VDefEq :=
  ⟨1,
    .lam wpMotTyK
      (.lam (wpMinorTyK symNat b0Nat b1Nat workCap)
        (.lam (wpCtorTyK symNat b0Nat b1Nat workCap)
          (VExpr.apps (.const vNameNativeBinWp.mkRec [.param 0])
            [.bvar 2, .bvar 1, vSymExpr symNat, vBAExpr b0Nat, vBAExpr b1Nat, trNatLit workCap,
             .bvar 0]))),
    .lam wpMotTyK
      (.lam (wpMinorTyK symNat b0Nat b1Nat workCap)
        (.lam (wpCtorTyK symNat b0Nat b1Nat workCap) (.bvar 1))),
    .forallE wpMotTyK
      (.forallE (wpMinorTyK symNat b0Nat b1Nat workCap)
        (.forallE (wpCtorTyK symNat b0Nat b1Nat workCap)
          (VExpr.apps (.bvar 2)
            [vSymExpr symNat, vBAExpr b0Nat, vBAExpr b1Nat, trNatLit workCap, .bvar 0])))⟩

theorem vFalseDecl_allDefEqs_eq : vFalseDecl.allDefEqs = [] := rfl
theorem vFalseDecl_recTypeExpr_eq :
    vFalseDecl.recTypeExpr 0 (vFalseDecl.types[0]'(by decide)) = falseRecTyK := rfl

theorem vNatDecl_allDefEqs_eq : vNatDecl.allDefEqs = [natIotaZeroDfK, natIotaSuccDfK] := by
  simp [VInductDecl.allDefEqs, VInductDecl.iotaDefEqs, VInductDecl.iotaDefEqs.go,
    VInductDecl.mkIotaDefEq, VInductDecl.mkRecCall, VInductDecl.allCtors, VInductDecl.allCtors.go,
    VInductDecl.motiveTele, VInductDecl.motiveBase, VInductDecl.minorTele, VInductDecl.minorBase,
    VInductDecl.recFieldsOf, VInductDecl.recFieldsOf.go, VInductDecl.recUvars,
    VInductDecl.elimLevel, VInductDecl.isRec, VInductDecl.isNonRecStruct, VInductDecl.isUnitStruct,
    VInductDecl.kDefEq?, VInductDecl.structEtaDefEq?, VInductDecl.projRedDefEqs,
    VInductDecl.unitEqDefEq?, VInductDecl.hasIndOcc, VInductDecl.indNames, VInductDecl.shiftRec,
    VInductDecl.indLvlsInRec, VInductDecl.indLvls, VInductDecl.numParams, VInductDecl.ihBase,
    VInductDecl.findIndIdx, VInductDecl.findIndIdx.go, VInductDecl.parseRecField,
    VInductDecl.parseRecFieldAux, VInductDecl.parseValidIndApp, VExpr.getAppFn, VExpr.getAppArgs,
    VExpr.getAppArgsAcc, VExpr.foralls, VExpr.lams, VExpr.apps, VExpr.bvars, VExpr.liftN,
    VExpr.instL, VExpr.hasConst, VLevel.params, vNatDecl, natIotaZeroDfK,
    natIotaSuccDfK]

theorem vNatDecl_recTypeExpr_eq :
    vNatDecl.recTypeExpr 0 (vNatDecl.types[0]'(by decide)) = natRecTyK := by
  simp [VInductDecl.recTypeExpr, VInductDecl.motiveTele, VInductDecl.motiveBase,
    VInductDecl.minorTele, VInductDecl.minorBase, VInductDecl.allCtors, VInductDecl.allCtors.go,
    VInductDecl.recFieldsOf, VInductDecl.recFieldsOf.go,
    VInductDecl.elimLevel, VInductDecl.hasIndOcc, VInductDecl.indNames, VInductDecl.shiftRec,
    VInductDecl.indLvlsInRec, VInductDecl.indLvls, VInductDecl.numParams, VInductDecl.ihBase,
    VInductDecl.findIndIdx, VInductDecl.findIndIdx.go, VInductDecl.parseRecField,
    VInductDecl.parseRecFieldAux, VInductDecl.parseValidIndApp, VExpr.getAppFn, VExpr.getAppArgs,
    VExpr.getAppArgsAcc, VExpr.hasConst, VExpr.foralls, VExpr.apps, VExpr.bvars, VExpr.liftN,
    VExpr.instL, VLevel.params, vNatDecl, natRecTyK]

private theorem struct1Decl_allDefEqs_eq (nm cnm : VName) (hne : vNameNat ≠ nm) :
    (VInductDecl.mk 0 [] (.succ .zero) true false
      [{ name := nm, indices := []
       , ctors := [{ name := cnm, fields := [.const vNameNat []]
                   , fieldSorts := [.succ .zero], indices := [] }] }]).allDefEqs =
      [struct1IotaDfK nm cnm, struct1EtaDfK nm cnm, struct1ProjRedDfK nm cnm] := by
  simp [VInductDecl.allDefEqs, VInductDecl.iotaDefEqs, VInductDecl.iotaDefEqs.go,
    VInductDecl.mkIotaDefEq, VInductDecl.allCtors, VInductDecl.allCtors.go,
    VInductDecl.motiveTele, VInductDecl.motiveBase, VInductDecl.minorTele, VInductDecl.minorBase,
    VInductDecl.recFieldsOf, VInductDecl.recFieldsOf.go, VInductDecl.recUvars,
    VInductDecl.elimLevel, VInductDecl.isRec, VInductDecl.isNonRecStruct, VInductDecl.isUnitStruct,
    VInductDecl.kDefEq?, VInductDecl.structEtaDefEq?, VInductDecl.projRedDefEqs,
    VInductDecl.unitEqDefEq?, VInductDecl.hasIndOcc, VInductDecl.indNames, VInductDecl.shiftRec,
    VInductDecl.indLvlsInRec, VInductDecl.indLvls, VInductDecl.numParams,
    mkStructProjs, mkStructProj, VExpr.foralls, VExpr.lams, VExpr.apps,
    VExpr.bvars, VExpr.liftN, VExpr.instL, VExpr.instList, VExpr.hasConst, VLevel.params,
    VLevel.inst, struct1IotaDfK, struct1EtaDfK, struct1ProjRedDfK, struct1Proj0, hne]

private theorem struct1Decl_recTypeExpr_eq (nm cnm : VName) (hne : vNameNat ≠ nm) :
    let decl := VInductDecl.mk 0 [] (.succ .zero) true false
      [{ name := nm, indices := []
       , ctors := [{ name := cnm, fields := [.const vNameNat []]
                   , fieldSorts := [.succ .zero], indices := [] }] }]
    decl.recTypeExpr 0 (decl.types[0]'(Nat.zero_lt_one)) = struct1RecTyK nm cnm := by
  simp [VInductDecl.recTypeExpr, VInductDecl.motiveTele, VInductDecl.motiveBase,
    VInductDecl.minorTele, VInductDecl.minorBase, VInductDecl.allCtors, VInductDecl.allCtors.go,
    VInductDecl.recFieldsOf, VInductDecl.recFieldsOf.go,
    VInductDecl.elimLevel, VInductDecl.hasIndOcc, VInductDecl.indNames, VInductDecl.shiftRec,
    VInductDecl.indLvlsInRec, VInductDecl.numParams, VExpr.hasConst, VExpr.foralls, VExpr.apps,
    VExpr.bvars, VExpr.liftN, VExpr.instL, VLevel.params, struct1RecTyK, hne]

theorem vStringDeclKw_allDefEqs_eq :
    vStringDeclKw.allDefEqs =
      [struct1IotaDfK vNameString vNameStringMk,
       struct1EtaDfK vNameString vNameStringMk,
       struct1ProjRedDfK vNameString vNameStringMk] :=
  struct1Decl_allDefEqs_eq vNameString vNameStringMk (VName.mkStr1_ne_of_ne (by decide))

theorem vStringDeclKw_recTypeExpr_eq :
    vStringDeclKw.recTypeExpr 0 (vStringDeclKw.types[0]'(by decide)) =
      struct1RecTyK vNameString vNameStringMk :=
  struct1Decl_recTypeExpr_eq vNameString vNameStringMk (VName.mkStr1_ne_of_ne (by decide))

theorem vByteArrayDeclKw_allDefEqs_eq :
    vByteArrayDeclKw.allDefEqs =
      [struct1IotaDfK vNameByteArray vNameByteArrayMk,
       struct1EtaDfK vNameByteArray vNameByteArrayMk,
       struct1ProjRedDfK vNameByteArray vNameByteArrayMk] :=
  struct1Decl_allDefEqs_eq vNameByteArray vNameByteArrayMk (VName.mkStr1_ne_of_ne (by decide))

theorem vByteArrayDeclKw_recTypeExpr_eq :
    vByteArrayDeclKw.recTypeExpr 0 (vByteArrayDeclKw.types[0]'(by decide)) =
      struct1RecTyK vNameByteArray vNameByteArrayMk :=
  struct1Decl_recTypeExpr_eq vNameByteArray vNameByteArrayMk (VName.mkStr1_ne_of_ne (by decide))

theorem vEqDecl_allDefEqs_eq : vEqDecl.allDefEqs = [eqIotaDfK, eqKDfK] := rfl
theorem vEqDecl_indTypeExpr_eq :
    vEqDecl.indTypeExpr (vEqDecl.types[0]'(by decide)) = eqIndTyK := rfl
theorem vEqDecl_ctorTypeExpr_eq :
    vEqDecl.ctorTypeExpr (vEqDecl.types[0]'(by decide))
      ((vEqDecl.types[0]'(by decide)).ctors[0]'(by decide)) = eqReflTyK := rfl
theorem vEqDecl_recTypeExpr_eq :
    vEqDecl.recTypeExpr 0 (vEqDecl.types[0]'(by decide)) = eqRecTyK := rfl

theorem vWpDeclParam_allDefEqs_eq (symNat b0Nat b1Nat workCap : Nat) :
    (vWpDeclParam symNat b0Nat b1Nat workCap).allDefEqs =
      [wpIotaDfK symNat b0Nat b1Nat workCap, wpKDfK symNat b0Nat b1Nat workCap] := by
  simp [VInductDecl.allDefEqs, VInductDecl.iotaDefEqs, VInductDecl.iotaDefEqs.go,
    VInductDecl.mkIotaDefEq, VInductDecl.allCtors, VInductDecl.allCtors.go,
    VInductDecl.motiveTele, VInductDecl.motiveBase, VInductDecl.minorTele, VInductDecl.minorBase,
    VInductDecl.recFieldsOf, VInductDecl.recFieldsOf.go, VInductDecl.recUvars,
    VInductDecl.elimLevel, VInductDecl.isRec, VInductDecl.isNonRecStruct,
    VInductDecl.isUnitStruct, VInductDecl.kDefEq?, VInductDecl.structEtaDefEq?,
    VInductDecl.projRedDefEqs, VInductDecl.unitEqDefEq?, VInductDecl.shiftRec,
    VInductDecl.indLvlsInRec, VInductDecl.numParams, VExpr.foralls,
    VExpr.lams, VExpr.apps, VExpr.bvars, VExpr.liftN_zero, VExpr.instL,
    VLevel.params, vWpDeclParam, wpIotaDfK, wpKDfK, wpMotTyK, wpMinorTyK, wpCtorTyK,
    vSymExpr_liftN, vBAExpr_liftN, trNatLit_liftN, vSymExpr_instL, vBAExpr_instL, trNatLit_instL]

theorem vWpDeclParam_recTypeExpr_eq (symNat b0Nat b1Nat workCap : Nat) :
    (vWpDeclParam symNat b0Nat b1Nat workCap).recTypeExpr 0
      ((vWpDeclParam symNat b0Nat b1Nat workCap).types[0]'(by simp [vWpDeclParam])) =
      wpRecTyK symNat b0Nat b1Nat workCap := by
  simp [VInductDecl.recTypeExpr, VInductDecl.motiveTele, VInductDecl.motiveBase,
    VInductDecl.minorTele, VInductDecl.minorBase, VInductDecl.allCtors, VInductDecl.allCtors.go,
    VInductDecl.recFieldsOf, VInductDecl.recFieldsOf.go,
    VInductDecl.elimLevel, VInductDecl.shiftRec, VInductDecl.indLvlsInRec,
    VInductDecl.numParams, VExpr.foralls, VExpr.apps, VExpr.bvars, VExpr.liftN, VExpr.liftN_zero,
    VExpr.instL, VLevel.params, vWpDeclParam, wpRecTyK, wpMotTyK, wpMinorTyK,
    vSymExpr_liftN, vBAExpr_liftN, trNatLit_liftN, vSymExpr_instL, vBAExpr_instL, trNatLit_instL]

/-! ## 2. Exact `Closed`, `constants`, & `defeqs` Characterizations (`envKissat1..10`) -/

private theorem addDefEqList_defeqs_iff (env : Spec.VEnv) (dfs : List VDefEq) (df : VDefEq) :
    (env.addDefEqList dfs).defeqs df ↔ env.defeqs df ∨ df ∈ dfs := by
  simp [Spec.VEnv.addDefEqList]

private theorem addInduct_defeqs_iff (decl : VInductDecl) (env : Spec.VEnv) (df : VDefEq) :
    (decl.addInduct env).defeqs df ↔ env.defeqs df ∨ df ∈ decl.allDefEqs := by
  have hbase : (decl.addRecs (decl.addCtors (decl.addIndTypes env))).defeqs = env.defeqs := by
    have hR : ∀ (d : Nat) (acc : Spec.VEnv) (ts : List VInductType),
        (VInductDecl.addRecs.go decl d acc ts).defeqs = acc.defeqs := by
      intro d acc ts
      induction ts generalizing d acc with | nil => rfl | cons _ _ ih => exact ih _ _
    have hC : ∀ (acc : Spec.VEnv) (ts : List VInductType),
        (ts.foldl (fun acc' it => it.ctors.foldl (fun a c =>
          a.addConstRaw c.name ⟨decl.uvars, decl.ctorTypeExpr it c⟩) acc') acc).defeqs =
          acc.defeqs := by
      intro acc ts; induction ts generalizing acc with
      | nil => rfl
      | cons it _ ih =>
        rw [List.foldl_cons, ih]
        generalize it.ctors = cs
        induction cs generalizing acc with | nil => rfl | cons _ _ ihc => exact ihc _
    have hI : ∀ (acc : Spec.VEnv) (ts : List VInductType),
        (ts.foldl (fun acc' it =>
          acc'.addConstRaw it.name ⟨decl.uvars, decl.indTypeExpr it⟩) acc).defeqs =
          acc.defeqs := by
      intro acc ts; induction ts generalizing acc with | nil => rfl | cons _ _ ih => exact ih _
    rw [VInductDecl.addRecs, hR, VInductDecl.addCtors, hC, VInductDecl.addIndTypes, hI]
  rw [VInductDecl.addInduct, addDefEqList_defeqs_iff, hbase]

private theorem addDefEqList_consts (env : Spec.VEnv) (dfs : List VDefEq) :
    (env.addDefEqList dfs).constants = env.constants := by
  induction dfs generalizing env with
  | nil => rfl
  | cons _ _ ih => exact ih _

theorem envKissat1_const_eq (c : VName) :
    envKissat1.constants c =
      if c = vNameFalse.mkRec then some ⟨1, falseRecTyK⟩
      else if c = vNameFalse then some ⟨0, .sort .zero⟩
      else none := by
  rw [envKissat1, VInductDecl.addInduct, addDefEqList_consts]; rfl

theorem envKissat2_const_eq (c : VName) :
    envKissat2.constants c =
      if c = vNameNat.mkRec then some ⟨1, natRecTyK⟩
      else if c = vNameNatSucc then some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩
      else if c = vNameNatZero then some ⟨0, .const vNameNat []⟩
      else if c = vNameNat then some ⟨0, .sort (.succ .zero)⟩
      else envKissat1.constants c := by
  rw [envKissat2, VInductDecl.addInduct, addDefEqList_consts]
  have hRec := vNatDecl_recTypeExpr_eq
  change (if c = vNameNat.mkRec then
      some ⟨1, vNatDecl.recTypeExpr 0 (vNatDecl.types[0]'(by decide))⟩
    else if c = vNameNatSucc then some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩
    else if c = vNameNatZero then some ⟨0, .const vNameNat []⟩
    else if c = vNameNat then some ⟨0, .sort (.succ .zero)⟩
    else envKissat1.constants c) = _
  rw [hRec]

theorem envKissat3_const_eq (c : VName) :
    envKissat3.constants c =
      if c = vNameString.mkRec then some ⟨1, struct1RecTyK vNameString vNameStringMk⟩
      else if c = vNameStringMk then
        some ⟨0, .forallE (.const vNameNat []) (.const vNameString [])⟩
      else if c = vNameString then some ⟨0, .sort (.succ .zero)⟩
      else envKissat2.constants c := by
  rw [envKissat3, VInductDecl.addInduct, addDefEqList_consts]
  have hRec := vStringDeclKw_recTypeExpr_eq
  change (if c = vNameString.mkRec then
      some ⟨1, vStringDeclKw.recTypeExpr 0 (vStringDeclKw.types[0]'(by decide))⟩
    else if c = vNameStringMk then
      some ⟨0, .forallE (.const vNameNat []) (.const vNameString [])⟩
    else if c = vNameString then some ⟨0, .sort (.succ .zero)⟩
    else envKissat2.constants c) = _
  rw [hRec]

theorem envKissat4_const_eq (c : VName) :
    envKissat4.constants c =
      if c = vNameUInt64W then some ⟨0, .sort (.succ .zero)⟩
      else envKissat3.constants c := rfl

theorem envKissat5_const_eq (c : VName) :
    envKissat5.constants c =
      if c = vNameByteArray.mkRec then some ⟨1, struct1RecTyK vNameByteArray vNameByteArrayMk⟩
      else if c = vNameByteArrayMk then
        some ⟨0, .forallE (.const vNameNat []) (.const vNameByteArray [])⟩
      else if c = vNameByteArray then some ⟨0, .sort (.succ .zero)⟩
      else envKissat4.constants c := by
  rw [envKissat5, VInductDecl.addInduct, addDefEqList_consts]
  have hRec := vByteArrayDeclKw_recTypeExpr_eq
  change (if c = vNameByteArray.mkRec then
      some ⟨1, vByteArrayDeclKw.recTypeExpr 0 (vByteArrayDeclKw.types[0]'(by decide))⟩
    else if c = vNameByteArrayMk then
      some ⟨0, .forallE (.const vNameNat []) (.const vNameByteArray [])⟩
    else if c = vNameByteArray then some ⟨0, .sort (.succ .zero)⟩
    else envKissat4.constants c) = _
  rw [hRec]

theorem envKissat6_const_eq (c : VName) :
    envKissat6.constants c =
      if c = vNameEq.mkRec then some ⟨2, eqRecTyK⟩
      else if c = vNameEqRefl then some ⟨1, eqReflTyK⟩
      else if c = vNameEq then some ⟨1, eqIndTyK⟩
      else envKissat5.constants c := by
  rw [envKissat6, VInductDecl.addInduct, addDefEqList_consts]; rfl

theorem envKissat7Param_const_eq (symNat b0Nat b1Nat workCap : Nat) (c : VName) :
    (envKissat7Param symNat b0Nat b1Nat workCap).constants c =
      if c = vNameNativeBinWp.mkRec then some ⟨1, wpRecTyK symNat b0Nat b1Nat workCap⟩
      else if c = vNameNativeBinWpCtor then some ⟨0, wpCtorTyK symNat b0Nat b1Nat workCap⟩
      else if c = vNameNativeBinWp then some ⟨0, wpIndTyK⟩
      else envKissat6.constants c := by
  rw [envKissat7Param, VInductDecl.addInduct, addDefEqList_consts]
  have hRec := vWpDeclParam_recTypeExpr_eq symNat b0Nat b1Nat workCap
  simp only [VInductDecl.addRecs, VInductDecl.addRecs.go, VInductDecl.addCtors,
    VInductDecl.addIndTypes, Spec.VEnv.addConstRaw, vWpDeclParam, List.foldl_cons, List.foldl_nil,
    VInductDecl.recUvars]
  change (if c = vNameNativeBinWp.mkRec then
      some ⟨1, (vWpDeclParam symNat b0Nat b1Nat workCap).recTypeExpr 0
        ((vWpDeclParam symNat b0Nat b1Nat workCap).types[0]'(by simp [vWpDeclParam]))⟩
    else if c = vNameNativeBinWpCtor then some ⟨0, wpCtorTyK symNat b0Nat b1Nat workCap⟩
    else if c = vNameNativeBinWp then some ⟨0, wpIndTyK⟩
    else envKissat6.constants c) = _
  rw [hRec]

theorem envKissat8Param_const_eq (symNat b0Nat b1Nat workCap stubRet : Nat) (c : VName) :
    (envKissat8Param symNat b0Nat b1Nat workCap stubRet).constants c =
      if c = vNameEvalNativeBinRc then some ⟨0, vEvalBinTy⟩
      else (envKissat7Param symNat b0Nat b1Nat workCap).constants c := rfl

theorem envKissat9Param_const_eq (symNat b0Nat b1Nat workCap stubRet : Nat) (c : VName) :
    (envKissat9Param symNat b0Nat b1Nat workCap stubRet).constants c =
      if c = vNameBvSolveRc then some ⟨0, vBvSolveTy symNat⟩
      else (envKissat8Param symNat b0Nat b1Nat workCap stubRet).constants c := rfl

theorem envKissat10Param_const_eq (symNat b0Nat b1Nat workCap stubRet claimRet : Nat) (c : VName) :
    (envKissat10Param symNat b0Nat b1Nat workCap stubRet claimRet).constants c =
      if c = vNameKissatUnsatOk then some ⟨0, vThmTy symNat b0Nat b1Nat workCap claimRet⟩
      else (envKissat9Param symNat b0Nat b1Nat workCap stubRet).constants c := rfl

theorem envKissat1_defeqs_iff (df : VDefEq) : envKissat1.defeqs df ↔ False := by
  rw [envKissat1, addInduct_defeqs_iff, vFalseDecl_allDefEqs_eq]; simp [Spec.VEnv.empty]

theorem envKissat2_defeqs_iff (df : VDefEq) :
    envKissat2.defeqs df ↔ df = natIotaZeroDfK ∨ df = natIotaSuccDfK := by
  rw [envKissat2, addInduct_defeqs_iff, envKissat1_defeqs_iff, vNatDecl_allDefEqs_eq]; simp

theorem envKissat3_defeqs_iff (df : VDefEq) :
    envKissat3.defeqs df ↔
      envKissat2.defeqs df ∨
      df = struct1IotaDfK vNameString vNameStringMk ∨
      df = struct1EtaDfK vNameString vNameStringMk ∨
      df = struct1ProjRedDfK vNameString vNameStringMk := by
  rw [envKissat3, addInduct_defeqs_iff, vStringDeclKw_allDefEqs_eq]; simp

theorem envKissat4_defeqs_iff (df : VDefEq) :
    envKissat4.defeqs df ↔ envKissat3.defeqs df ∨ df = vUInt64DfW := Iff.rfl

theorem envKissat5_defeqs_iff (df : VDefEq) :
    envKissat5.defeqs df ↔
      envKissat4.defeqs df ∨
      df = struct1IotaDfK vNameByteArray vNameByteArrayMk ∨
      df = struct1EtaDfK vNameByteArray vNameByteArrayMk ∨
      df = struct1ProjRedDfK vNameByteArray vNameByteArrayMk := by
  rw [envKissat5, addInduct_defeqs_iff, vByteArrayDeclKw_allDefEqs_eq]; simp

theorem envKissat6_defeqs_iff (df : VDefEq) :
    envKissat6.defeqs df ↔ envKissat5.defeqs df ∨ df = eqIotaDfK ∨ df = eqKDfK := by
  rw [envKissat6, addInduct_defeqs_iff, vEqDecl_allDefEqs_eq]; simp

theorem envKissat7Param_defeqs_iff (symNat b0Nat b1Nat workCap : Nat) (df : VDefEq) :
    (envKissat7Param symNat b0Nat b1Nat workCap).defeqs df ↔
      envKissat6.defeqs df ∨
      df = wpIotaDfK symNat b0Nat b1Nat workCap ∨
      df = wpKDfK symNat b0Nat b1Nat workCap := by
  rw [envKissat7Param, addInduct_defeqs_iff, vWpDeclParam_allDefEqs_eq]; simp

theorem envKissat8Param_defeqs_iff (symNat b0Nat b1Nat workCap stubRet : Nat) (df : VDefEq) :
    (envKissat8Param symNat b0Nat b1Nat workCap stubRet).defeqs df ↔
      (envKissat7Param symNat b0Nat b1Nat workCap).defeqs df ∨ df = vEvalBinDf stubRet := Iff.rfl

theorem envKissat9Param_defeqs_iff (symNat b0Nat b1Nat workCap stubRet : Nat) (df : VDefEq) :
    (envKissat9Param symNat b0Nat b1Nat workCap stubRet).defeqs df ↔
      (envKissat8Param symNat b0Nat b1Nat workCap stubRet).defeqs df ∨
      df = vBvSolveDf symNat := Iff.rfl

theorem envKissat10Param_defeqs_iff (symNat b0Nat b1Nat workCap stubRet claimRet : Nat)
    (df : VDefEq) :
    (envKissat10Param symNat b0Nat b1Nat workCap stubRet claimRet).defeqs df ↔
      (envKissat9Param symNat b0Nat b1Nat workCap stubRet).defeqs df := Iff.rfl

private theorem closed_of_le_k {e1 e2 : Spec.VEnv} (hle : e1.LE e2) (hcl : e2.Closed) :
    e1.Closed :=
  ⟨fun c ci hc => hcl.1 c ci (hle.1 c ci hc), fun df hd => hcl.2 df (hle.2 df hd)⟩

private theorem vNameRoot_ne_k {a b : VName} {ra rb : String}
    (ha : vNameRoot a = some ra.toUTF8.toList) (hb : vNameRoot b = some rb.toUTF8.toList)
    (hne : ra ≠ rb) : a ≠ b := fun h => by
  subst h; rw [ha] at hb; injection hb with h1; exact hne (String.toUTF8_toList_inj h1)

private theorem ite_vNameRoot {α : Type} {a b : VName} {ra rb : String} {t e : α}
    (ha : vNameRoot a = some ra.toUTF8.toList) (hb : vNameRoot b = some rb.toUTF8.toList)
    (hne : ra ≠ rb) : (if a = b then t else e) = e :=
  ite_eq_right (vNameRoot_ne_k ha hb hne)

theorem envKissat1_le_2 : envKissat1.LE envKissat2 := by
  refine ⟨fun c ci hc => ?_, fun df hd => (envKissat1_defeqs_iff df).mp hd |>.elim⟩
  have hrt : vNameRoot c = some "False".toUTF8.toList := by
    rw [envKissat1_const_eq] at hc
    split at hc
    · subst_vars; rfl
    · split at hc
      · subst_vars; rfl
      · cases hc
  rw [envKissat2_const_eq, ite_vNameRoot hrt rfl (by decide), ite_vNameRoot hrt rfl (by decide),
    ite_vNameRoot hrt rfl (by decide), ite_vNameRoot hrt rfl (by decide)]
  exact hc

theorem envKissat2_le_3 : envKissat2.LE envKissat3 := by
  refine ⟨fun c ci hc => ?_, fun df hd => (envKissat3_defeqs_iff df).mpr (Or.inl hd)⟩
  have hrt : vNameRoot c = some "Nat".toUTF8.toList ∨ vNameRoot c = some "False".toUTF8.toList := by
    rw [envKissat2_const_eq] at hc
    split at hc
    · subst_vars; exact Or.inl rfl
    · split at hc
      · subst_vars; exact Or.inl rfl
      · split at hc
        · subst_vars; exact Or.inl rfl
        · split at hc
          · subst_vars; exact Or.inl rfl
          · rw [envKissat1_const_eq] at hc
            split at hc
            · subst_vars; exact Or.inr rfl
            · split at hc
              · subst_vars; exact Or.inr rfl
              · cases hc
  have hne : ∀ y : VName, vNameRoot y = some "String".toUTF8.toList → c ≠ y := fun y hy =>
    hrt.elim (fun h => vNameRoot_ne_k h hy (by decide)) (fun h => vNameRoot_ne_k h hy (by decide))
  rw [envKissat3_const_eq, ite_eq_right (hne vNameString.mkRec rfl),
    ite_eq_right (hne vNameStringMk rfl), ite_eq_right (hne vNameString rfl)]
  exact hc

theorem envKissat3_le_4 : envKissat3.LE envKissat4 := by
  refine ⟨fun c ci hc => ?_, fun df hd => Or.inl hd⟩
  have hne : c ≠ vNameUInt64W := fun h => by
    subst h
    rw [envKissat3_const_eq, ite_vNameRoot rfl rfl (by decide), ite_vNameRoot rfl rfl (by decide),
      ite_vNameRoot rfl rfl (by decide), envKissat2_const_eq, ite_vNameRoot rfl rfl (by decide),
      ite_vNameRoot rfl rfl (by decide), ite_vNameRoot rfl rfl (by decide),
      ite_vNameRoot rfl rfl (by decide), envKissat1_const_eq, ite_vNameRoot rfl rfl (by decide),
      ite_vNameRoot rfl rfl (by decide)] at hc
    cases hc
  rw [envKissat4_const_eq, ite_eq_right hne]; exact hc

theorem envKissat4_le_5 : envKissat4.LE envKissat5 := by
  refine ⟨fun c ci hc => ?_, fun df hd => (envKissat5_defeqs_iff df).mpr (Or.inl hd)⟩
  have hne : ∀ y : VName, vNameRoot y = some "ByteArray".toUTF8.toList → c ≠ y := fun y hy h => by
    subst h
    rw [envKissat4_const_eq, ite_vNameRoot hy rfl (by decide), envKissat3_const_eq,
      ite_vNameRoot hy rfl (by decide), ite_vNameRoot hy rfl (by decide),
      ite_vNameRoot hy rfl (by decide), envKissat2_const_eq, ite_vNameRoot hy rfl (by decide),
      ite_vNameRoot hy rfl (by decide), ite_vNameRoot hy rfl (by decide),
      ite_vNameRoot hy rfl (by decide), envKissat1_const_eq, ite_vNameRoot hy rfl (by decide),
      ite_vNameRoot hy rfl (by decide)] at hc
    cases hc
  rw [envKissat5_const_eq, ite_eq_right (hne vNameByteArray.mkRec rfl),
    ite_eq_right (hne vNameByteArrayMk rfl), ite_eq_right (hne vNameByteArray rfl)]
  exact hc

theorem envKissat5_le_6 : envKissat5.LE envKissat6 := by
  refine ⟨fun c ci hc => ?_, fun df hd => (envKissat6_defeqs_iff df).mpr (Or.inl hd)⟩
  have hne : ∀ y : VName, vNameRoot y = some "Eq".toUTF8.toList → c ≠ y := fun y hy h => by
    subst h
    rw [envKissat5_const_eq, ite_vNameRoot hy rfl (by decide), ite_vNameRoot hy rfl (by decide),
      ite_vNameRoot hy rfl (by decide), envKissat4_const_eq, ite_vNameRoot hy rfl (by decide),
      envKissat3_const_eq, ite_vNameRoot hy rfl (by decide), ite_vNameRoot hy rfl (by decide),
      ite_vNameRoot hy rfl (by decide), envKissat2_const_eq, ite_vNameRoot hy rfl (by decide),
      ite_vNameRoot hy rfl (by decide), ite_vNameRoot hy rfl (by decide),
      ite_vNameRoot hy rfl (by decide), envKissat1_const_eq, ite_vNameRoot hy rfl (by decide),
      ite_vNameRoot hy rfl (by decide)] at hc
    cases hc
  rw [envKissat6_const_eq, ite_eq_right (hne vNameEq.mkRec rfl),
    ite_eq_right (hne vNameEqRefl rfl), ite_eq_right (hne vNameEq rfl)]
  exact hc

theorem envKissat6_closed : envKissat6.Closed := wfStd3CastB7_kissat6.closed
theorem envKissat5_closed : envKissat5.Closed := closed_of_le_k envKissat5_le_6 envKissat6_closed
theorem envKissat4_closed : envKissat4.Closed := closed_of_le_k envKissat4_le_5 envKissat5_closed
theorem envKissat3_closed : envKissat3.Closed := closed_of_le_k envKissat3_le_4 envKissat4_closed
theorem envKissat2_closed : envKissat2.Closed := closed_of_le_k envKissat2_le_3 envKissat3_closed
theorem envKissat1_closed : envKissat1.Closed := closed_of_le_k envKissat1_le_2 envKissat2_closed
theorem envKissat7_closed : envKissat7.Closed := wfStd3CastB7_kissat7.closed
theorem envKissat8_closed : envKissat8.Closed := wfStd3CastB7_kissat8.closed
theorem envKissat9_closed : envKissat9.Closed := wfStd3CastB7_kissat9.closed

/-! ## 3. Exact 10-Decl `LkEnv` Mirror (`lkenvKissat1..6`, `lkenvKissat10Mk`) & `TrEnvCastB` -/

@[expose] def lkFalseIndValK : LkInductiveVal :=
  { toConstantVal := ⟨lkStrName1 "False", [], .sort .zero⟩
  , numParams := 0, numIndices := 0, all := [lkStrName1 "False"], ctors := []
  , numNested := 0, isRec := false, isUnsafe := false, isReflexive := false
  , isImpredicative := true, isK := false, hasLargeElim := true }

@[expose] def lkFalseRecValK : LkRecursorVal :=
  let uN := lkStrName1 "u"; let bx := lkStrName1 "x"; let fNm := lkStrName1 "False"
  { toConstantVal :=
      ⟨lkStrName2 "False" "rec", [uN],
       .forallE bx (.forallE bx (.const fNm []) (.sort (.param uN)) .default)
         (.forallE bx (.const fNm []) (.app (.bvar 1) (.bvar 0)) .default) .default⟩
  , all := [fNm], numParams := 0, numIndices := 0, numMotives := 1, numMinors := 0
  , rules := [], k := false, isUnsafe := false }

@[expose] def lkStruct1IndValK (s : String) : LkInductiveVal :=
  { toConstantVal := ⟨lkStrName1 s, [], .sort (.succ .zero)⟩
  , numParams := 0, numIndices := 0, all := [lkStrName1 s], ctors := [lkStrName2 s "mk"]
  , numNested := 0, isRec := false, isUnsafe := false, isReflexive := false
  , hasProjections := true, hasEta := true }

@[expose] def lkStruct1MkValK (s : String) : LkConstructorVal :=
  { toConstantVal :=
      ⟨lkStrName2 s "mk", [],
       .forallE (lkStrName1 "x") (.const (lkStrName1 "Nat") [])
         (.const (lkStrName1 s) []) .default⟩
  , induct := lkStrName1 s, cidx := 0, numParams := 0, numFields := 1, isUnsafe := false }

@[expose] def lkStruct1RecValK (s : String) : LkRecursorVal :=
  let uN := lkStrName1 "u"; let bx := lkStrName1 "x"
  let iNm := lkStrName1 s; let mkNm := lkStrName2 s "mk"; let natNm := lkStrName1 "Nat"
  let mT : LkExpr := .forallE bx (.const iNm []) (.sort (.param uN)) .default
  let cT : LkExpr := .forallE bx (.const natNm [])
    (.app (.bvar 1) (.app (.const mkNm []) (.bvar 0))) .default
  { toConstantVal :=
      ⟨lkStrName2 s "rec", [uN],
       .forallE bx mT (.forallE bx cT
         (.forallE bx (.const iNm []) (.app (.bvar 2) (.bvar 0)) .default) .default) .default⟩
  , all := [iNm], numParams := 0, numIndices := 0, numMotives := 1, numMinors := 1
  , rules :=
      [ { ctor := mkNm, nfields := 1
        , rhs := .lam bx mT (.lam bx cT (.lam bx (.const natNm [])
            (.app (.bvar 1) (.bvar 0)) .default) .default) .default } ]
  , k := false, isUnsafe := false }

@[expose] def lkUInt64DefnValK : LkDefinitionVal :=
  { toConstantVal := ⟨lkStrName1 "UInt64", [], .sort (.succ .zero)⟩
  , value := .const (lkStrName1 "Nat") []
  , hints := .abbrevHint, safety := .safeDef, all := [lkStrName1 "UInt64"] }

@[expose] def lkSymExprK (symNat : Nat) : LkExpr :=
  .app (.const (lkStrName2 "String" "mk") []) (.lit (.natVal symNat))

@[expose] def lkBAExprK (n : Nat) : LkExpr :=
  .app (.const (lkStrName2 "ByteArray" "mk") []) (.lit (.natVal n))

@[expose] def lkAppsK (f : LkExpr) (args : List LkExpr) : LkExpr :=
  args.foldl .app f

@[expose] def lkWpIndValK : LkInductiveVal :=
  let bx := lkStrName1 "x"
  { toConstantVal :=
      ⟨lkStrName1 "NativeBinWp", [],
       .forallE bx (.const (lkStrName1 "String") [])
         (.forallE bx (.const (lkStrName1 "ByteArray") [])
           (.forallE bx (.const (lkStrName1 "ByteArray") [])
             (.forallE bx (.const (lkStrName1 "UInt64") []) (.sort .zero) .default) .default)
           .default) .default⟩
  , numParams := 0, numIndices := 4, all := [lkStrName1 "NativeBinWp"]
  , ctors := [lkStrName2 "NativeBinWp" "mk_bv_unsat"]
  , numNested := 0, isRec := false, isUnsafe := false, isImpredicative := true
  , isK := true, hasLargeElim := true }

@[expose] def lkWpCtorValK (symNat b0Nat b1Nat workCap : Nat) : LkConstructorVal :=
  { toConstantVal :=
      ⟨lkStrName2 "NativeBinWp" "mk_bv_unsat", [],
       lkAppsK (.const (lkStrName1 "NativeBinWp") [])
         [lkSymExprK symNat, lkBAExprK b0Nat, lkBAExprK b1Nat, .lit (.natVal workCap)]⟩
  , induct := lkStrName1 "NativeBinWp", cidx := 0, numParams := 0, numFields := 0
  , isUnsafe := false }

@[expose] def lkWpRecValK (symNat b0Nat b1Nat workCap : Nat) : LkRecursorVal :=
  let uN := lkStrName1 "u"; let bx := lkStrName1 "x"
  let wpNm := lkStrName1 "NativeBinWp"; let cNm := lkStrName2 "NativeBinWp" "mk_bv_unsat"
  let motT : LkExpr :=
    .forallE bx (.const (lkStrName1 "String") [])
      (.forallE bx (.const (lkStrName1 "ByteArray") [])
        (.forallE bx (.const (lkStrName1 "ByteArray") [])
          (.forallE bx (.const (lkStrName1 "UInt64") [])
            (.forallE bx (lkAppsK (.const wpNm []) [.bvar 3, .bvar 2, .bvar 1, .bvar 0])
              (.sort (.param uN)) .default) .default) .default) .default) .default
  let minT : LkExpr :=
    lkAppsK (.bvar 0)
      [lkSymExprK symNat, lkBAExprK b0Nat, lkBAExprK b1Nat, .lit (.natVal workCap),
       .const cNm []]
  { toConstantVal :=
      ⟨lkStrName2 "NativeBinWp" "rec", [uN],
       .forallE bx motT (.forallE bx minT
         (.forallE bx (.const (lkStrName1 "String") [])
           (.forallE bx (.const (lkStrName1 "ByteArray") [])
             (.forallE bx (.const (lkStrName1 "ByteArray") [])
               (.forallE bx (.const (lkStrName1 "UInt64") [])
                 (.forallE bx (lkAppsK (.const wpNm []) [.bvar 3, .bvar 2, .bvar 1, .bvar 0])
                   (lkAppsK (.bvar 6) [.bvar 4, .bvar 3, .bvar 2, .bvar 1, .bvar 0]) .default)
                 .default) .default) .default) .default) .default) .default⟩
  , all := [wpNm], numParams := 0, numIndices := 4, numMotives := 1, numMinors := 1
  , rules :=
      [ { ctor := cNm, nfields := 0
        , rhs := .lam bx motT (.lam bx minT (.bvar 0) .default) .default } ]
  , k := true, isUnsafe := false }

@[expose] def lkEvalBinDefnValK (stubRet : Nat) : LkDefinitionVal :=
  let bx := lkStrName1 "x"; let wpNm := lkStrName1 "NativeBinWp"
  { toConstantVal :=
      ⟨lkStrName1 "evalNativeBinRc", [],
       .forallE bx (.const (lkStrName1 "String") [])
         (.forallE bx (.const (lkStrName1 "ByteArray") [])
           (.forallE bx (.const (lkStrName1 "ByteArray") [])
             (.forallE bx (.const (lkStrName1 "UInt64") [])
               (.forallE bx (lkAppsK (.const wpNm []) [.bvar 3, .bvar 2, .bvar 1, .bvar 0])
                 (.const (lkStrName1 "UInt64") []) .default) .default) .default) .default) .default⟩
  , value :=
      .lam bx (.const (lkStrName1 "String") [])
        (.lam bx (.const (lkStrName1 "ByteArray") [])
          (.lam bx (.const (lkStrName1 "ByteArray") [])
            (.lam bx (.const (lkStrName1 "UInt64") [])
              (.lam bx (lkAppsK (.const wpNm []) [.bvar 3, .bvar 2, .bvar 1, .bvar 0])
                (.lit (.natVal stubRet)) .default) .default) .default) .default) .default
  , hints := .abbrevHint, safety := .safeDef, all := [lkStrName1 "evalNativeBinRc"] }

@[expose] def lkBvSolveDefnValK (symNat : Nat) : LkDefinitionVal :=
  let bx := lkStrName1 "x"; let wpNm := lkStrName1 "NativeBinWp"
  { toConstantVal :=
      ⟨lkStrName1 "bvSolveRc", [],
       .forallE bx (.const (lkStrName1 "ByteArray") [])
         (.forallE bx (.const (lkStrName1 "ByteArray") [])
           (.forallE bx (.const (lkStrName1 "UInt64") [])
             (.forallE bx (lkAppsK (.const wpNm [])
                 [lkSymExprK symNat, .bvar 2, .bvar 1, .bvar 0])
               (.const (lkStrName1 "UInt64") []) .default) .default) .default) .default⟩
  , value :=
      .lam bx (.const (lkStrName1 "ByteArray") [])
        (.lam bx (.const (lkStrName1 "ByteArray") [])
          (.lam bx (.const (lkStrName1 "UInt64") [])
            (.lam bx (lkAppsK (.const wpNm [])
                [lkSymExprK symNat, .bvar 2, .bvar 1, .bvar 0])
              (lkAppsK (.const (lkStrName1 "evalNativeBinRc") [])
                [lkSymExprK symNat, .bvar 3, .bvar 2, .bvar 1, .bvar 0]) .default)
            .default) .default) .default
  , hints := .abbrevHint, safety := .safeDef, all := [lkStrName1 "bvSolveRc"] }

@[expose] def lkKissatThmValK (symNat b0Nat b1Nat workCap claimRet : Nat) : LkTheoremVal :=
  { toConstantVal :=
      ⟨lkStrName1 "kissat_unsat_ok", [],
       lkAppsK (.const (lkStrName1 "Eq") [.succ .zero])
         [.const (lkStrName1 "UInt64") [],
          lkAppsK (.const (lkStrName1 "evalNativeBinRc") [])
            [lkSymExprK symNat, lkBAExprK b0Nat, lkBAExprK b1Nat, .lit (.natVal workCap),
             .const (lkStrName2 "NativeBinWp" "mk_bv_unsat") []],
          .lit (.natVal claimRet)]⟩
  , value :=
      lkAppsK (.const (lkStrName2 "Eq" "refl") [.succ .zero])
        [.const (lkStrName1 "UInt64") [], .lit (.natVal claimRet)]
  , all := [lkStrName1 "kissat_unsat_ok"] }

@[expose] def lkenvKissat1 : LkEnv :=
  { constants :=
      [(lkStrName2 "False" "rec", .recInfo lkFalseRecValK),
       (lkStrName1 "False", .inductInfo lkFalseIndValK)] }

@[expose] def lkenvKissat2 : LkEnv :=
  { constants :=
      (lkStrName2 "Nat" "rec", .recInfo lkNatRecValW) ::
      (lkStrName2 "Nat" "succ", .ctorInfo lkNatSuccValW) ::
      (lkStrName2 "Nat" "zero", .ctorInfo lkNatZeroValW) ::
      (lkStrName1 "Nat", .inductInfo lkNatIndValW) :: lkenvKissat1.constants }

@[expose] def lkenvKissat3 : LkEnv :=
  { constants :=
      (lkStrName2 "String" "rec", .recInfo (lkStruct1RecValK "String")) ::
      (lkStrName2 "String" "mk", .ctorInfo (lkStruct1MkValK "String")) ::
      (lkStrName1 "String", .inductInfo (lkStruct1IndValK "String")) :: lkenvKissat2.constants }

@[expose] def lkenvKissat4 : LkEnv :=
  { constants := (lkStrName1 "UInt64", .defnInfo lkUInt64DefnValK) :: lkenvKissat3.constants }

@[expose] def lkenvKissat5 : LkEnv :=
  { constants :=
      (lkStrName2 "ByteArray" "rec", .recInfo (lkStruct1RecValK "ByteArray")) ::
      (lkStrName2 "ByteArray" "mk", .ctorInfo (lkStruct1MkValK "ByteArray")) ::
      (lkStrName1 "ByteArray", .inductInfo (lkStruct1IndValK "ByteArray")) ::
        lkenvKissat4.constants }

@[expose] def lkenvKissat6 : LkEnv :=
  { constants :=
      (lkStrName2 "Eq" "rec", .recInfo lkEqRecValW) ::
      (lkStrName2 "Eq" "refl", .ctorInfo lkEqReflValW) ::
      (lkStrName1 "Eq", .inductInfo lkEqIndValW) :: lkenvKissat5.constants }

@[expose] def lkenvKissat10Mk : LkEnv :=
  { constants :=
      (lkStrName1 "kissat_unsat_ok",
        .thmInfo (lkKissatThmValK kissatSymNat kissatUnsatProgNat
          kissatFuelNat kissatWorkCap 20)) ::
      (lkStrName1 "bvSolveRc", .defnInfo (lkBvSolveDefnValK kissatSymNat)) ::
      (lkStrName1 "evalNativeBinRc", .defnInfo (lkEvalBinDefnValK 20)) ::
      (lkStrName2 "NativeBinWp" "rec",
        .recInfo (lkWpRecValK kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap)) ::
      (lkStrName2 "NativeBinWp" "mk_bv_unsat",
        .ctorInfo (lkWpCtorValK kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap)) ::
      (lkStrName1 "NativeBinWp", .inductInfo lkWpIndValK) ::
      lkenvKissat6.constants }

private theorem lkLvl_p0 :
    lkLevelToVLevel [lkStrName1 "u"] (.param (lkStrName1 "u")) = some (.param 0) := by
  simp [lkLevelToVLevel, lkLookupParamIdx]

private theorem lkLvls_p0 :
    lkLevelsToVLevels [lkStrName1 "u"] [.param (lkStrName1 "u")] = some [.param 0] := by
  simp [lkLevelsToVLevels, lkLvl_p0]

private theorem lkLvl_u1_u_0 :
    lkLevelToVLevel [lkStrName1 "u1", lkStrName1 "u"] (.param (lkStrName1 "u1")) =
      some (.param 0) := by
  simp [lkLevelToVLevel, lkLookupParamIdx]

private theorem lkStrName1_ne {a b : String} (h : a ≠ b) : lkStrName1 a ≠ lkStrName1 b := fun he =>
  h (String.toUTF8_toList_inj (by injection he))

private theorem lkLvl_u1_u_1 :
    lkLevelToVLevel [lkStrName1 "u1", lkStrName1 "u"] (.param (lkStrName1 "u")) =
      some (.param 1) := by
  have hne : (lkStrName1 "u1" == lkStrName1 "u") = false :=
    beq_false_of_ne (lkStrName1_ne (by decide))
  simp [lkLevelToVLevel, lkLookupParamIdx, hne]

private theorem lkLvls_u1_u_1 :
    lkLevelsToVLevels [lkStrName1 "u1", lkStrName1 "u"] [.param (lkStrName1 "u")] =
      some [.param 1] := by
  simp [lkLevelsToVLevels, lkLvl_u1_u_1]

private theorem trExprS_symK {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName}
    {Δ : VLCtx} (n : Nat) : TrExprS env lkenv lps Δ (lkSymExprK n) (vSymExpr n) :=
  .app (.const rfl) .lit

private theorem trExprS_baK {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName}
    {Δ : VLCtx} (n : Nat) : TrExprS env lkenv lps Δ (lkBAExprK n) (vBAExpr n) :=
  .app (.const rfl) .lit

private theorem trExprS_eqInd (env : Spec.VEnv) (lkenv : LkEnv) :
    TrExprS env lkenv [lkStrName1 "u"] .empty lkEqIndValW.toConstantVal.type eqIndTyK :=
  .forallE (.sort lkLvl_p0) (.forallE (.bvar rfl) (.forallE (.bvar rfl) (.sort rfl)))

private theorem trExprS_eqRefl (env : Spec.VEnv) (lkenv : LkEnv) :
    TrExprS env lkenv [lkStrName1 "u"] .empty lkEqReflValW.toConstantVal.type eqReflTyK :=
  .forallE (.sort lkLvl_p0) (.forallE (.bvar rfl)
    (.app (.app (.app (.const lkLvls_p0) (.bvar rfl)) (.bvar rfl)) (.bvar rfl)))

private theorem trExprS_eqRec (env : Spec.VEnv) (lkenv : LkEnv) :
    TrExprS env lkenv [lkStrName1 "u1", lkStrName1 "u"] .empty
      lkEqRecValW.toConstantVal.type eqRecTyK :=
  .forallE (.sort lkLvl_u1_u_1) (.forallE (.bvar rfl)
    (.forallE
      (.forallE (.bvar rfl)
        (.forallE (.app (.app (.app (.const lkLvls_u1_u_1) (.bvar rfl)) (.bvar rfl)) (.bvar rfl))
          (.sort lkLvl_u1_u_0)))
      (.forallE
        (.app (.app (.bvar rfl) (.bvar rfl))
          (.app (.app (.const lkLvls_u1_u_1) (.bvar rfl)) (.bvar rfl)))
        (.forallE (.bvar rfl)
          (.forallE (.app (.app (.app (.const lkLvls_u1_u_1) (.bvar rfl)) (.bvar rfl)) (.bvar rfl))
            (.app (.app (.bvar rfl) (.bvar rfl)) (.bvar rfl)))))))

private theorem trExprS_natRec (env : Spec.VEnv) (lkenv : LkEnv) :
    TrExprS env lkenv [lkStrName1 "u"] .empty lkNatRecValW.toConstantVal.type natRecTyK :=
  .forallE (.forallE (.const rfl) (.sort lkLvl_p0))
    (.forallE (.app (.bvar rfl) (.const rfl))
      (.forallE (.forallE (.const rfl)
          (.forallE (.app (.bvar rfl) (.bvar rfl))
            (.app (.bvar rfl) (.app (.const rfl) (.bvar rfl)))))
        (.forallE (.const rfl) (.app (.bvar rfl) (.bvar rfl)))))

private theorem trExprS_struct1Rec (env : Spec.VEnv) (lkenv : LkEnv) (s : String) :
    TrExprS env lkenv [lkStrName1 "u"] .empty (lkStruct1RecValK s).toConstantVal.type
      (struct1RecTyK (VName.mkStr1 s) (VName.mkStr2 s "mk")) :=
  .forallE (.forallE (.const rfl) (.sort lkLvl_p0))
    (.forallE (.forallE (.const rfl) (.app (.bvar rfl) (.app (.const rfl) (.bvar rfl))))
      (.forallE (.const rfl) (.app (.bvar rfl) (.bvar rfl))))

private theorem trExprS_wpRec (env : Spec.VEnv) (lkenv : LkEnv)
    (symNat b0Nat b1Nat workCap : Nat) :
    TrExprS env lkenv [lkStrName1 "u"] .empty
      (lkWpRecValK symNat b0Nat b1Nat workCap).toConstantVal.type
      (wpRecTyK symNat b0Nat b1Nat workCap) :=
  .forallE
    (.forallE (.const rfl) (.forallE (.const rfl) (.forallE (.const rfl) (.forallE (.const rfl)
      (.forallE (.app (.app (.app (.app (.const rfl) (.bvar rfl)) (.bvar rfl)) (.bvar rfl))
        (.bvar rfl)) (.sort lkLvl_p0))))))
    (.forallE
      (.app (.app (.app (.app (.app (.bvar rfl) (trExprS_symK symNat)) (trExprS_baK b0Nat))
        (trExprS_baK b1Nat)) .lit) (.const rfl))
      (.forallE (.const rfl) (.forallE (.const rfl) (.forallE (.const rfl) (.forallE (.const rfl)
        (.forallE (.app (.app (.app (.app (.const rfl) (.bvar rfl)) (.bvar rfl)) (.bvar rfl))
          (.bvar rfl))
          (.app (.app (.app (.app (.app (.bvar rfl) (.bvar rfl)) (.bvar rfl)) (.bvar rfl))
            (.bvar rfl)) (.bvar rfl))))))))

private theorem trExprS_evalBinTy (env : Spec.VEnv) (lkenv : LkEnv) :
    TrExprS env lkenv [] .empty (lkEvalBinDefnValK 20).toConstantVal.type vEvalBinTy :=
  .forallE (.const rfl) (.forallE (.const rfl) (.forallE (.const rfl) (.forallE (.const rfl)
    (.forallE (.app (.app (.app (.app (.const rfl) (.bvar rfl)) (.bvar rfl)) (.bvar rfl))
      (.bvar rfl)) (.const rfl)))))

private theorem trExprS_evalBinVal (env : Spec.VEnv) (lkenv : LkEnv) (ret : Nat) :
    TrExprS env lkenv [] .empty (lkEvalBinDefnValK ret).value (vEvalBinVal ret) :=
  .lam (.const rfl) (.lam (.const rfl) (.lam (.const rfl) (.lam (.const rfl)
    (.lam (.app (.app (.app (.app (.const rfl) (.bvar rfl)) (.bvar rfl)) (.bvar rfl))
      (.bvar rfl)) .lit))))

private theorem trExprS_bvSolveTy (env : Spec.VEnv) (lkenv : LkEnv) (symNat : Nat) :
    TrExprS env lkenv [] .empty (lkBvSolveDefnValK symNat).toConstantVal.type (vBvSolveTy symNat) :=
  .forallE (.const rfl) (.forallE (.const rfl) (.forallE (.const rfl)
    (.forallE (.app (.app (.app (.app (.const rfl) (trExprS_symK symNat)) (.bvar rfl))
      (.bvar rfl)) (.bvar rfl)) (.const rfl))))

private theorem trExprS_bvSolveVal (env : Spec.VEnv) (lkenv : LkEnv) (symNat : Nat) :
    TrExprS env lkenv [] .empty (lkBvSolveDefnValK symNat).value (vBvSolveVal symNat) :=
  .lam (.const rfl) (.lam (.const rfl) (.lam (.const rfl)
    (.lam (.app (.app (.app (.app (.const rfl) (trExprS_symK symNat)) (.bvar rfl))
      (.bvar rfl)) (.bvar rfl))
      (.app (.app (.app (.app (.app (.const rfl) (trExprS_symK symNat)) (.bvar rfl))
        (.bvar rfl)) (.bvar rfl)) (.bvar rfl)))))

private theorem trExprS_thmTy (env : Spec.VEnv) (lkenv : LkEnv)
    (symNat b0Nat b1Nat workCap ret : Nat) :
    TrExprS env lkenv [] .empty
      (lkKissatThmValK symNat b0Nat b1Nat workCap ret).toConstantVal.type
      (vThmTy symNat b0Nat b1Nat workCap ret) :=
  .app (.app (.app (.const rfl) (.const rfl))
    (.app (.app (.app (.app (.app (.const rfl) (trExprS_symK symNat)) (trExprS_baK b0Nat))
      (trExprS_baK b1Nat)) .lit) (.const rfl))) .lit

private theorem consts_kissat6_in_env {env : Spec.VEnv} {lkenv : LkEnv}
    (hle : envKissat6.LE env) (nm : LkName) (ci : LkConstInfo)
    (hmem : (nm, ci) ∈ lkenvKissat6.constants) :
    ∃ vc : VConstant,
      env.constants (lkNameToVName nm) = some vc ∧
      ci.toConstantVal.levelParams.Nodup ∧
      vc.uvars = ci.toConstantVal.levelParams.length ∧
      TrExprS env lkenv ci.toConstantVal.levelParams .empty ci.toConstantVal.type vc.type := by
  have hK6 := envKissat6_const_lookups
  have hFalseRec6 : envKissat6.constants vNameFalse.mkRec = some ⟨1, falseRecTyK⟩ := by
    rw [envKissat6_const_eq, ite_vNameRoot rfl rfl (by decide), ite_vNameRoot rfl rfl (by decide),
      ite_vNameRoot rfl rfl (by decide), envKissat5_const_eq, ite_vNameRoot rfl rfl (by decide),
      ite_vNameRoot rfl rfl (by decide), ite_vNameRoot rfl rfl (by decide), envKissat4_const_eq,
      ite_vNameRoot rfl rfl (by decide), envKissat3_const_eq, ite_vNameRoot rfl rfl (by decide),
      ite_vNameRoot rfl rfl (by decide), ite_vNameRoot rfl rfl (by decide), envKissat2_const_eq,
      ite_vNameRoot rfl rfl (by decide), ite_vNameRoot rfl rfl (by decide),
      ite_vNameRoot rfl rfl (by decide), ite_vNameRoot rfl rfl (by decide), envKissat1_const_eq]
    simp
  have hNatRec6 : envKissat6.constants vNameNat.mkRec = some ⟨1, natRecTyK⟩ := by
    rw [envKissat6_const_eq, ite_vNameRoot rfl rfl (by decide), ite_vNameRoot rfl rfl (by decide),
      ite_vNameRoot rfl rfl (by decide), envKissat5_const_eq, ite_vNameRoot rfl rfl (by decide),
      ite_vNameRoot rfl rfl (by decide), ite_vNameRoot rfl rfl (by decide), envKissat4_const_eq,
      ite_vNameRoot rfl rfl (by decide), envKissat3_const_eq, ite_vNameRoot rfl rfl (by decide),
      ite_vNameRoot rfl rfl (by decide), ite_vNameRoot rfl rfl (by decide), envKissat2_const_eq]
    simp
  have hStrRec6 : envKissat6.constants vNameString.mkRec =
      some ⟨1, struct1RecTyK vNameString vNameStringMk⟩ := by
    rw [envKissat6_const_eq, ite_vNameRoot rfl rfl (by decide), ite_vNameRoot rfl rfl (by decide),
      ite_vNameRoot rfl rfl (by decide), envKissat5_const_eq, ite_vNameRoot rfl rfl (by decide),
      ite_vNameRoot rfl rfl (by decide), ite_vNameRoot rfl rfl (by decide), envKissat4_const_eq,
      ite_vNameRoot rfl rfl (by decide), envKissat3_const_eq]
    simp
  have hBARec6 : envKissat6.constants vNameByteArray.mkRec =
      some ⟨1, struct1RecTyK vNameByteArray vNameByteArrayMk⟩ := by
    rw [envKissat6_const_eq, ite_vNameRoot rfl rfl (by decide), ite_vNameRoot rfl rfl (by decide),
      ite_vNameRoot rfl rfl (by decide), envKissat5_const_eq]
    simp
  have hEqRec6 : envKissat6.constants vNameEq.mkRec = some ⟨2, eqRecTyK⟩ := by
    rw [envKissat6_const_eq]; simp
  have hNd1 : ([lkStrName1 "u"]).Nodup := by simp
  have hNd2 : ([lkStrName1 "u1", lkStrName1 "u"]).Nodup := by
    simp [lkStrName1_ne (by decide : "u1" ≠ "u")]
  simp only [lkenvKissat6, lkenvKissat5, lkenvKissat4, lkenvKissat3, lkenvKissat2, lkenvKissat1,
    List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨⟨2, eqRecTyK⟩, hle.1 _ _ hEqRec6, hNd2, rfl, trExprS_eqRec env lkenv⟩
  · exact ⟨⟨1, eqReflTyK⟩, hle.1 _ _ (vEqDecl_ctorTypeExpr_eq ▸ hK6.2.2.2.2.2.2.2.2.2.2.1),
      hNd1, rfl, trExprS_eqRefl env lkenv⟩
  · exact ⟨⟨1, eqIndTyK⟩, hle.1 _ _ (vEqDecl_indTypeExpr_eq ▸ hK6.2.2.2.2.2.2.2.2.2.1),
      hNd1, rfl, trExprS_eqInd env lkenv⟩
  · exact ⟨⟨1, struct1RecTyK vNameByteArray vNameByteArrayMk⟩, hle.1 _ _ hBARec6, hNd1, rfl,
      trExprS_struct1Rec env lkenv "ByteArray"⟩
  · exact ⟨⟨0, .forallE (.const vNameNat []) (.const vNameByteArray [])⟩,
      hle.1 _ _ hK6.2.2.2.2.2.2.2.2.1, .nil, rfl, .forallE (.const rfl) (.const rfl)⟩
  · exact ⟨⟨0, .sort (.succ .zero)⟩, hle.1 _ _ hK6.2.2.2.2.2.2.2.1, .nil, rfl, .sort rfl⟩
  · exact ⟨⟨0, .sort (.succ .zero)⟩, hle.1 _ _ hK6.2.2.2.2.2.2.1, .nil, rfl, .sort rfl⟩
  · exact ⟨⟨1, struct1RecTyK vNameString vNameStringMk⟩, hle.1 _ _ hStrRec6, hNd1, rfl,
      trExprS_struct1Rec env lkenv "String"⟩
  · exact ⟨⟨0, .forallE (.const vNameNat []) (.const vNameString [])⟩,
      hle.1 _ _ hK6.2.2.2.2.2.1, .nil, rfl, .forallE (.const rfl) (.const rfl)⟩
  · exact ⟨⟨0, .sort (.succ .zero)⟩, hle.1 _ _ hK6.2.2.2.2.1, .nil, rfl, .sort rfl⟩
  · exact ⟨⟨1, natRecTyK⟩, hle.1 _ _ hNatRec6, hNd1, rfl, trExprS_natRec env lkenv⟩
  · exact ⟨⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩,
      hle.1 _ _ hK6.2.2.2.1, .nil, rfl, .forallE (.const rfl) (.const rfl)⟩
  · exact ⟨⟨0, .const vNameNat []⟩, hle.1 _ _ hK6.2.2.1, .nil, rfl, .const rfl⟩
  · exact ⟨⟨0, .sort (.succ .zero)⟩, hle.1 _ _ hK6.2.1, .nil, rfl, .sort rfl⟩
  · exact ⟨⟨1, falseRecTyK⟩, hle.1 _ _ hFalseRec6, hNd1, rfl,
      .forallE (.forallE (.const rfl) (.sort lkLvl_p0))
        (.forallE (.const rfl) (.app (.bvar rfl) (.bvar rfl)))⟩
  · exact ⟨⟨0, .sort .zero⟩, hle.1 _ _ hK6.1, .nil, rfl, .sort rfl⟩

private theorem lkEnv_find?_mem {lkenv : LkEnv} {nm : LkName} {ci : LkConstInfo}
    (hf : lkenv.find? nm = some ci) : (nm, ci) ∈ lkenv.constants := by
  obtain ⟨⟨nm', ci'⟩, hlf, hci⟩ := Option.map_eq_some_iff.mp hf
  have hbeq := List.find?_some hlf
  dsimp only at hbeq
  have hnm : nm' = nm := beq_iff_eq.mp hbeq
  subst hnm; cases hci
  exact List.mem_of_find?_eq_some hlf

/-- Exact `TrEnvCastB` for the 6-declaration Kissat prefix (`False..Eq`, `oc = ocKissat6`). -/
theorem trEnvCastB_kissat6 :
    ∃ budSub8 bud8, budKissat6.LE budSub8 ∧ budKissat6.LE bud8 ∧
      TrEnvCastB InBound8 budSub8 bud8 envKissat6 ocKissat6 lkenvKissat6 := by
  obtain ⟨budSub8, bud8, hSubLE, hBudLE, hwf8⟩ := wfStd3CastB7_to_wfStd3CastB8 wfStd3CastB7_kissat6
  refine ⟨budSub8, bud8, hSubLE, hBudLE, ⟨hwf8, ?_, (fun h => by cases h), ?_⟩⟩
  · intro nm ci hf
    exact consts_kissat6_in_env (Spec.VEnv.le_refl _) nm ci (lkEnv_find?_mem hf)
  · intro nm dv hf _
    unfold LkEnv.findDefn? at hf
    cases hfind : lkenvKissat6.find? nm with
    | none => rw [hfind] at hf; cases hf
    | some ci =>
      rw [hfind] at hf
      cases ci with
      | defnInfo dv' =>
        simp only [Option.some.injEq] at hf; subst hf
        have hmem := lkEnv_find?_mem hfind
        simp only [lkenvKissat6, lkenvKissat5, lkenvKissat4, lkenvKissat3, lkenvKissat2,
          lkenvKissat1, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
        rcases hmem with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, h⟩ |
          ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;>
          cases h
        exact ⟨⟨0, .sort (.succ .zero)⟩, .const vNameNat [],
          envKissat6_const_lookups.2.2.2.2.2.2.1, .const rfl,
          envKissat6_const_lookups.2.2.2.2.2.2.2.2.2.2.2⟩
      | _ => cases hf

private theorem envKissat6_le_kissat10 : envKissat6.LE envKissat10 := by
  have h67 := VInductDecl.le_addInduct (vWpDeclParam_wf kissatSymNat kissatUnsatProgNat
    kissatFuelNat kissatWorkCap)
  have h78 : envKissat7.LE envKissat8 :=
    ⟨fun c ci hc => by
      have hne : c ≠ vNameEvalNativeBinRc := fun heq => by
        subst heq
        have hfr : envKissat7.constants vNameEvalNativeBinRc = none := by
          rw [envKissat7, envKissat7Param_const_eq]
          simp [vNameEvalNativeBinRc, vNameNativeBinWp, vNameNativeBinWpCtor, VName.mkRec,
            VName.mkStr1_ne_mkStr2,
            VName.mkStr1_ne_of_ne (by decide : "evalNativeBinRc" ≠ "NativeBinWp")]
          exact envKissat6_fresh_of_root (r := "evalNativeBinRc") rfl
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        rw [hfr] at hc; cases hc
      rw [envKissat8, envKissat8Param_const_eq, ite_eq_right hne]; exact hc,
     fun _ hd => Or.inl hd⟩
  have h89 : envKissat8.LE envKissat9 :=
    ⟨fun c ci hc => by
      have hne : c ≠ vNameBvSolveRc := fun heq => by
        subst heq
        have hfr : envKissat8.constants vNameBvSolveRc = none := by
          rw [envKissat8, envKissat8Param_const_eq, envKissat7Param_const_eq]
          simp [vNameBvSolveRc, vNameEvalNativeBinRc, vNameNativeBinWp, vNameNativeBinWpCtor,
            VName.mkRec, VName.mkStr1_ne_mkStr2,
            VName.mkStr1_ne_of_ne (by decide : "bvSolveRc" ≠ "evalNativeBinRc"),
            VName.mkStr1_ne_of_ne (by decide : "bvSolveRc" ≠ "NativeBinWp")]
          exact envKissat6_fresh_of_root (r := "bvSolveRc") rfl
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        rw [hfr] at hc; cases hc
      rw [envKissat9, envKissat9Param_const_eq, ite_eq_right hne]; exact hc,
     fun _ hd => Or.inl hd⟩
  have h910 : envKissat9.LE envKissat10 :=
    ⟨fun c ci hc => by
      have hne : c ≠ vNameKissatUnsatOk := fun heq => by
        subst heq
        have hfr : envKissat9.constants vNameKissatUnsatOk = none := by
          rw [envKissat9, envKissat9Param_const_eq, envKissat8Param_const_eq,
            envKissat7Param_const_eq]
          simp [vNameKissatUnsatOk, vNameBvSolveRc, vNameEvalNativeBinRc, vNameNativeBinWp,
            vNameNativeBinWpCtor, VName.mkRec, VName.mkStr1_ne_mkStr2,
            VName.mkStr1_ne_of_ne (by decide : "kissat_unsat_ok" ≠ "bvSolveRc"),
            VName.mkStr1_ne_of_ne (by decide : "kissat_unsat_ok" ≠ "evalNativeBinRc"),
            VName.mkStr1_ne_of_ne (by decide : "kissat_unsat_ok" ≠ "NativeBinWp")]
          exact envKissat6_fresh_of_root (r := "kissat_unsat_ok") rfl
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        rw [hfr] at hc; cases hc
      rw [envKissat10, envKissat10Param_const_eq, ite_eq_right hne]; exact hc,
     fun _ hd => hd⟩
  exact Spec.VEnv.le_trans (Spec.VEnv.le_trans (Spec.VEnv.le_trans h67 h78) h89) h910

/-- Exact `TrEnvCastB` for ALL 10 declarations of `envKissat10` (`oc = ocKissat10`,
`lkenvKissat10Mk` using `String.mk (natLit ...)`). -/
theorem trEnvCastB_kissat10Mk :
    ∃ budSub8 bud8, budKissat10.LE budSub8 ∧ budKissat10.LE bud8 ∧
      TrEnvCastB InBound8 budSub8 bud8 envKissat10 ocKissat10 lkenvKissat10Mk := by
  obtain ⟨budSub8, bud8, hSubLE, hBudLE, hwf8⟩ :=
    wfStd3CastB7_to_wfStd3CastB8 wfStd3CastB7_kissat10
  refine ⟨budSub8, bud8, hSubLE, hBudLE, ⟨hwf8, ?_, (fun h => by cases h), ?_⟩⟩
  · intro nm ci hf
    have hmem := lkEnv_find?_mem hf
    simp only [lkenvKissat10Mk, List.mem_cons, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | h6
    · refine ⟨⟨0, vThmTy kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap 20⟩, ?_,
        .nil, rfl, trExprS_thmTy _ _ _ _ _ _ _⟩
      change envKissat10.constants vNameKissatUnsatOk = _
      rw [envKissat10, envKissat10Param_const_eq]; simp
    · refine ⟨⟨0, vBvSolveTy kissatSymNat⟩, ?_, .nil, rfl, trExprS_bvSolveTy _ _ _⟩
      change envKissat10.constants vNameBvSolveRc = _
      rw [envKissat10, envKissat10Param_const_eq, ite_vNameRoot rfl rfl (by decide),
        envKissat9Param_const_eq]
      simp
    · refine ⟨⟨0, vEvalBinTy⟩, ?_, .nil, rfl, trExprS_evalBinTy _ _⟩
      change envKissat10.constants vNameEvalNativeBinRc = _
      rw [envKissat10, envKissat10Param_const_eq, ite_vNameRoot rfl rfl (by decide),
        envKissat9Param_const_eq, ite_vNameRoot rfl rfl (by decide), envKissat8Param_const_eq]
      simp
    · refine ⟨⟨1, wpRecTyK kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap⟩, ?_,
        by simp [LkConstInfo.toConstantVal, lkWpRecValK], rfl, trExprS_wpRec _ _ _ _ _ _⟩
      change envKissat10.constants vNameNativeBinWp.mkRec = _
      rw [envKissat10, envKissat10Param_const_eq, ite_vNameRoot rfl rfl (by decide),
        envKissat9Param_const_eq, ite_vNameRoot rfl rfl (by decide), envKissat8Param_const_eq,
        ite_vNameRoot rfl rfl (by decide), envKissat7Param_const_eq]
      simp
    · refine ⟨⟨0, wpCtorTyK kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap⟩, ?_,
        .nil, rfl,
        .app (.app (.app (.app (.const rfl) (trExprS_symK _)) (trExprS_baK _)) (trExprS_baK _))
          .lit⟩
      change envKissat10.constants vNameNativeBinWpCtor = _
      have hneR : vNameNativeBinWpCtor ≠ vNameNativeBinWp.mkRec :=
        VName.mkStr2_ne_of_snd_ne (by decide)
      rw [envKissat10, envKissat10Param_const_eq, ite_vNameRoot rfl rfl (by decide),
        envKissat9Param_const_eq, ite_vNameRoot rfl rfl (by decide), envKissat8Param_const_eq,
        ite_vNameRoot rfl rfl (by decide), envKissat7Param_const_eq, ite_eq_right hneR]
      simp
    · refine ⟨⟨0, wpIndTyK⟩, ?_, .nil, rfl,
        .forallE (.const rfl) (.forallE (.const rfl) (.forallE (.const rfl)
          (.forallE (.const rfl) (.sort rfl))))⟩
      change envKissat10.constants vNameNativeBinWp = _
      have hneR : vNameNativeBinWp ≠ vNameNativeBinWp.mkRec :=
        VName.mkStr1_ne_mkStr2 "NativeBinWp" "NativeBinWp" "rec"
      have hneC : vNameNativeBinWp ≠ vNameNativeBinWpCtor :=
        VName.mkStr1_ne_mkStr2 "NativeBinWp" "NativeBinWp" "mk_bv_unsat"
      rw [envKissat10, envKissat10Param_const_eq, ite_vNameRoot rfl rfl (by decide),
        envKissat9Param_const_eq, ite_vNameRoot rfl rfl (by decide), envKissat8Param_const_eq,
        ite_vNameRoot rfl rfl (by decide), envKissat7Param_const_eq, ite_eq_right hneR,
        ite_eq_right hneC]
      simp
    · exact consts_kissat6_in_env envKissat6_le_kissat10 nm ci h6
  · intro nm dv hf _
    unfold LkEnv.findDefn? at hf
    cases hfind : lkenvKissat10Mk.find? nm with
    | none => rw [hfind] at hf; cases hf
    | some ci =>
      rw [hfind] at hf
      cases ci with
      | defnInfo dv' =>
        simp only [Option.some.injEq] at hf; subst hf
        have hmem := lkEnv_find?_mem hfind
        simp only [lkenvKissat10Mk, lkenvKissat6, lkenvKissat5, lkenvKissat4, lkenvKissat3,
          lkenvKissat2, lkenvKissat1, List.mem_cons, List.not_mem_nil, or_false,
          Prod.mk.injEq] at hmem
        rcases hmem with ⟨_, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ |
          ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ |
          ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
        · refine ⟨⟨0, vBvSolveTy kissatSymNat⟩, vBvSolveVal kissatSymNat, ?_,
            trExprS_bvSolveVal _ _ _, Or.inr rfl⟩
          change envKissat10.constants vNameBvSolveRc = _
          rw [envKissat10, envKissat10Param_const_eq, ite_vNameRoot rfl rfl (by decide),
            envKissat9Param_const_eq]
          simp
        · refine ⟨⟨0, vEvalBinTy⟩, vEvalBinVal 20, ?_, trExprS_evalBinVal _ _ 20,
            Or.inl (Or.inr rfl)⟩
          change envKissat10.constants vNameEvalNativeBinRc = _
          rw [envKissat10, envKissat10Param_const_eq, ite_vNameRoot rfl rfl (by decide),
            envKissat9Param_const_eq, ite_vNameRoot rfl rfl (by decide), envKissat8Param_const_eq]
          simp
        · exact ⟨⟨0, .sort (.succ .zero)⟩, .const vNameNat [],
            envKissat6_le_kissat10.1 _ _ envKissat6_const_lookups.2.2.2.2.2.2.1, .const rfl,
            envKissat6_le_kissat10.2 _ envKissat6_const_lookups.2.2.2.2.2.2.2.2.2.2.2⟩
      | _ => cases hf

private theorem lkEnv_find?_ne_none_of_mem_keys {lkenv : LkEnv} {nm : LkName}
    (hmem : nm ∈ lkenv.constants.map Prod.fst) : lkenv.find? nm ≠ none := by
  obtain ⟨⟨nm', ci⟩, hci, rfl⟩ := List.mem_map.mp hmem
  intro hnone
  simp only [LkEnv.find?, Option.map_eq_none_iff] at hnone
  have hfalse := List.find?_eq_none.mp hnone (nm', ci) hci
  simp only [beq_self_eq_true] at hfalse
  exact hfalse trivial

theorem envFreshAligned_kissat10Mk : EnvFreshAligned lkenvKissat10Mk envKissat10 :=
  envFreshAligned_kissat10 fun nm hnm => by
    simp only [lkKissatDeclaredNames, List.mem_cons, List.not_mem_nil, or_false] at hnm
    rcases hnm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact lkEnv_find?_ne_none_of_mem_keys (by
        simp [lkenvKissat10Mk, lkenvKissat6, lkenvKissat5, lkenvKissat4, lkenvKissat3,
          lkenvKissat2, lkenvKissat1])

end

/-! ## Direct `#assert_std3` Axiom Hygiene Guards (100% Public Coverage) -/

#assert_std3 falseRecTyK
#assert_std3 natRecTyK
#assert_std3 natIotaZeroDfK
#assert_std3 natIotaSuccDfK
#assert_std3 struct1RecTyK
#assert_std3 struct1Proj0
#assert_std3 struct1IotaDfK
#assert_std3 struct1EtaDfK
#assert_std3 struct1ProjRedDfK
#assert_std3 eqIndTyK
#assert_std3 eqReflTyK
#assert_std3 eqRecTyK
#assert_std3 eqIotaDfK
#assert_std3 eqKDfK
#assert_std3 wpIndTyK
#assert_std3 wpCtorTyK
#assert_std3 wpMotTyK
#assert_std3 wpMinorTyK
#assert_std3 wpRecTyK
#assert_std3 wpIotaDfK
#assert_std3 wpKDfK
#assert_std3 vFalseDecl_allDefEqs_eq
#assert_std3 vFalseDecl_recTypeExpr_eq
#assert_std3 vNatDecl_allDefEqs_eq
#assert_std3 vNatDecl_recTypeExpr_eq
#assert_std3 vStringDeclKw_allDefEqs_eq
#assert_std3 vStringDeclKw_recTypeExpr_eq
#assert_std3 vByteArrayDeclKw_allDefEqs_eq
#assert_std3 vByteArrayDeclKw_recTypeExpr_eq
#assert_std3 vEqDecl_allDefEqs_eq
#assert_std3 vEqDecl_indTypeExpr_eq
#assert_std3 vEqDecl_ctorTypeExpr_eq
#assert_std3 vEqDecl_recTypeExpr_eq
#assert_std3 vWpDeclParam_allDefEqs_eq
#assert_std3 vWpDeclParam_recTypeExpr_eq
#assert_std3 envKissat1_const_eq
#assert_std3 envKissat2_const_eq
#assert_std3 envKissat3_const_eq
#assert_std3 envKissat4_const_eq
#assert_std3 envKissat5_const_eq
#assert_std3 envKissat6_const_eq
#assert_std3 envKissat7Param_const_eq
#assert_std3 envKissat8Param_const_eq
#assert_std3 envKissat9Param_const_eq
#assert_std3 envKissat10Param_const_eq
#assert_std3 envKissat1_defeqs_iff
#assert_std3 envKissat2_defeqs_iff
#assert_std3 envKissat3_defeqs_iff
#assert_std3 envKissat4_defeqs_iff
#assert_std3 envKissat5_defeqs_iff
#assert_std3 envKissat6_defeqs_iff
#assert_std3 envKissat7Param_defeqs_iff
#assert_std3 envKissat8Param_defeqs_iff
#assert_std3 envKissat9Param_defeqs_iff
#assert_std3 envKissat10Param_defeqs_iff
#assert_std3 envKissat1_le_2
#assert_std3 envKissat2_le_3
#assert_std3 envKissat3_le_4
#assert_std3 envKissat4_le_5
#assert_std3 envKissat5_le_6
#assert_std3 envKissat1_closed
#assert_std3 envKissat2_closed
#assert_std3 envKissat3_closed
#assert_std3 envKissat4_closed
#assert_std3 envKissat5_closed
#assert_std3 envKissat6_closed
#assert_std3 envKissat7_closed
#assert_std3 envKissat8_closed
#assert_std3 envKissat9_closed
#assert_std3 lkFalseIndValK
#assert_std3 lkFalseRecValK
#assert_std3 lkStruct1IndValK
#assert_std3 lkStruct1MkValK
#assert_std3 lkStruct1RecValK
#assert_std3 lkUInt64DefnValK
#assert_std3 lkSymExprK
#assert_std3 lkBAExprK
#assert_std3 lkAppsK
#assert_std3 lkWpIndValK
#assert_std3 lkWpCtorValK
#assert_std3 lkWpRecValK
#assert_std3 lkEvalBinDefnValK
#assert_std3 lkBvSolveDefnValK
#assert_std3 lkKissatThmValK
#assert_std3 lkenvKissat1
#assert_std3 lkenvKissat2
#assert_std3 lkenvKissat3
#assert_std3 lkenvKissat4
#assert_std3 lkenvKissat5
#assert_std3 lkenvKissat6
#assert_std3 lkenvKissat10Mk
#assert_std3 trEnvCastB_kissat6
#assert_std3 trEnvCastB_kissat10Mk
#assert_std3 envFreshAligned_kissat10Mk

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvTrEnv
