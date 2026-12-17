/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Arm64.Native.Realize
public import LeanQbe.T.Arm64.AsmV2.ImageCheck
public import LeanQbe.T.Examples.BRep.Proofs.QuadricCsgProdWp
public import LeanQbe.T.Native.ExecConfig
public import LeanQbe.T.MainCertSegApi
import LeanQbe.T.Arm64.Native.RealizeElab
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Arm64.Native.RealizeElab
meta import LeanQbe.T.MainCertInlineMeta
meta import LeanQbe.T.Examples.BRep.Proofs.QuadricCsgProdWp
meta import LeanQbe.T.Native.Std3Guard

/-!
# Closed Host-Free AAPCS64 Arm64 `byteSem` Realization (`NativeBRepQuadricCsgProd`)

Zero `hbuild` hypotheses, `0` x86-64 imports, `<= std3`, `0` `sorry`, `0` `unsafe`:
* Materializes per-function `TFlatFn` bridges for all `24` pure-GPR functions of
  `brepQuadricCsgProdUnit` (`13` exported public C API symbols + `11` internal helpers) to
  relocation-free AAPCS64 machine code (`brepQuadricCsgProdImg`) and proves
  `abiClean` + `noLitAddrProg`.
* Exports `brepQuadricCsgProdImg_ok : ImageOk brepQuadricCsgProdImg.image brepQuadricCsgProdExports`
  and `@[native_realization] brepQuadricCsgProdReal : Realization byteSem brepQuadricCsgProdUnit`
  (all public declarations guarded by `#assert_std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Arm64.NativeBRepQuadricCsgProd

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Arm64.Native
open LeanQbe.T.Native
open LeanQbe.T.Examples.BRep.Src.QuadricCsgProd
open LeanQbe.T.Examples.BRep.Proofs

private theorem flat_cons_eq {x y : Fn} {xs ys : List Fn} (hx : x = y) (hxs : xs = ys) :
    x :: xs = y :: ys := by
  rw [hx, hxs]

meta section

open Lean Elab Command

private def peelListElems (listE : Lean.Expr) : Lean.MetaM (Array Lean.Expr) := do
  let mut cur := listE
  let mut out : Array Lean.Expr := #[]
  while true do
    let w ← Lean.Meta.whnf cur
    if w.isAppOfArity ``List.nil 1 then return out
    else if w.isAppOfArity ``List.cons 3 then
      let args := w.getAppArgs
      out := out.push args[1]!
      cur := args[2]!
    else throwError "NativeBRepQuadricCsgProd: expected concrete List.cons/nil"
  return out

run_cmd do
  let ns ← getCurrNamespace
  let pfx := ns ++ `qcsgFlat
  let fnsNm := ns ++ `qcsgFlatFns
  let srcModFnsE :=
    mkApp (Lean.mkConst ``LeanQbe.T.Module.fns) (Lean.mkConst ``brepQuadricCsgProdMod)
  let srcArr ← liftTermElabM <| peelListElems srcModFnsE
  let tfs : List TFlatFn :=
    brepQuadricCsgProdMod.fns.map fun fn => ⟨fn.name, fn.as, fn.rs, reifyFunc fn.body⟩
  let fnTy := Lean.mkConst ``LeanQbe.T.Fn
  let listFnTy := mkApp (Lean.mkConst ``List [.one]) fnTy
  let (_, fnConsts) ← liftCoreM <| InlineMeta.emitMatFnDefs pfx tfs false
  let fnArr := fnConsts.toArray
  liftCoreM do
    let nilFnE := mkApp (Lean.mkConst ``List.nil [1]) fnTy
    let mut restProof := mkApp2 (Lean.mkConst ``Eq.refl [2]) listFnTy nilFnE
    let mut restFlat := nilFnE
    let mut restSrc := nilFnE
    for revK in [:fnArr.size] do
      let i := fnArr.size - 1 - revK
      let fFlatE := fnArr[i]!
      let fSrcE := srcArr[i]!
      let stNm := ns ++ `qcsgFlatStep ++ Name.mkSimple s!"f{i}"
      addKernelEqThm stNm fnTy fFlatE fSrcE .one
      restProof := mkAppN (Lean.mkConst ``flat_cons_eq)
        #[fFlatE, fSrcE, restFlat, restSrc, Lean.mkConst stNm, restProof]
      restFlat := mkApp3 (Lean.mkConst ``List.cons [1]) fnTy fFlatE restFlat
      restSrc := mkApp3 (Lean.mkConst ``List.cons [1]) fnTy fSrcE restSrc
    addCertDef fnsNm listFnTy restFlat false
    let spineEqNm := ns ++ `qcsgSpineEq
    addKernelEqThm spineEqNm listFnTy restSrc srcModFnsE .one
    let fullEq := mkAppN (Lean.mkConst ``Eq.trans [2])
      #[listFnTy, Lean.mkConst fnsNm, restSrc, srcModFnsE, restProof, Lean.mkConst spineEqNm]
    addCertThm (ns ++ `qcsgFlatFns_eq)
      (mkApp3 (Lean.mkConst ``Eq [2]) listFnTy (Lean.mkConst fnsNm) srcModFnsE) fullEq

end

open scoped LeanQbe.T in
seg_cert! brepQuadricCsgProdSeg armTarget armLayout armLegalTarget armLabelClean
  qcsgFlatFns (hints := live) (chunkSize := 1) (maxBound := 2048) (staged := true)

public theorem brepQuadricCsgProdArm64_fns_eq :
    brepQuadricCsgProdMod.fns = SegChunks.allFns [brepQuadricCsgProdSeg] := by
  rw [← qcsgFlatFns_eq]
  exact (List.append_nil _).symm

public theorem brepQuadricCsgProdArm64_link :
    checkLinkList armLayout [] (SegChunks.allChunks [brepQuadricCsgProdSeg]) = true := by
  t_kernel_rfl

/-- Closed `24`-fn AAPCS64 Arm64 `LinkedCert` for `brepQuadricCsgProdMod`. -/
@[expose] public noncomputable def brepQuadricCsgProdCert :
    LinkedCert armTarget armLayout armLegalTarget armLabelClean
      brepQuadricCsgProdMod [] [] 0 2048 :=
  LinkedCert.ofSegs [brepQuadricCsgProdSeg]
    brepQuadricCsgProdArm64_fns_eq brepQuadricCsgProdArm64_link

public abbrev brepQuadricCsgProdExports : List String :=
  [ "brep_qcsg_check_surf"
  , "brep_qcsg_eval_surf_sign"
  , "brep_qcsg_eval_surf_grad"
  , "brep_qcsg_point_in_analytic_solid"
  , "brep_qcsg_classify_plane_quadric"
  , "brep_qcsg_classify_ssi_pair"
  , "brep_qcsg_sector_jet_cmp"
  , "brep_qcsg_sort_branch_sectors"
  , "brep_qcsg_produce_bool_3cells"
  , "brep_qcsg_extract_bool_faces"
  , "brep_qcsg_decompose_cellular_shells"
  , "brep_qcsg_verify_branch_ring"
  , "brep_qcsg_verify_produced_graph"
  ]

qbe_realize brepQuadricCsgProdUnit exports
  [ "brep_qcsg_check_surf"
  , "brep_qcsg_eval_surf_sign"
  , "brep_qcsg_eval_surf_grad"
  , "brep_qcsg_point_in_analytic_solid"
  , "brep_qcsg_classify_plane_quadric"
  , "brep_qcsg_classify_ssi_pair"
  , "brep_qcsg_sector_jet_cmp"
  , "brep_qcsg_sort_branch_sectors"
  , "brep_qcsg_produce_bool_3cells"
  , "brep_qcsg_extract_bool_faces"
  , "brep_qcsg_decompose_cellular_shells"
  , "brep_qcsg_verify_branch_ring"
  , "brep_qcsg_verify_produced_graph"
  ] (name := brepQuadricCsgProd) (cert := brepQuadricCsgProdCert)

private theorem brepQuadricCsgProdImg_valid :
    CodeImage.checkValidNat brepQuadricCsgProdImg.textNat brepQuadricCsgProdImg.textLen
      brepQuadricCsgProdImg.entries brepQuadricCsgProdExports = true := by
  decide +kernel

/-- Closed AAPCS64 Arm64 `ImageOk` theorem exporting all `13` pure-GPR `QuadricCsgProd` symbols. -/
public theorem brepQuadricCsgProdImg_ok :
    ImageOk brepQuadricCsgProdImg.image brepQuadricCsgProdExports :=
  ImageOk.of_checkValidNat brepQuadricCsgProdImg_valid

#assert_std3 brepQuadricCsgProdArm64_fns_eq
#assert_std3 brepQuadricCsgProdArm64_link
#assert_std3 brepQuadricCsgProdCert
#assert_std3 brepQuadricCsgProdExports
#assert_std3 brepQuadricCsgProdImg_ok
#assert_std3 brepQuadricCsgProdReal

end LeanQbe.T.Examples.BRep.Arm64.NativeBRepQuadricCsgProd
