/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Arm64.Native.Realize
public import LeanQbe.T.Arm64.AsmV2.ImageCheck
public import LeanQbe.T.Examples.BRep.Proofs.PolyBoolTotalWp
public import LeanQbe.T.Native.ExecConfig
public import LeanQbe.T.MainCertSegApi
import LeanQbe.T.Arm64.Native.RealizeElab
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Arm64.Native.RealizeElab
meta import LeanQbe.T.MainCertInlineMeta
meta import LeanQbe.T.Examples.BRep.Proofs.PolyBoolTotalWp
meta import LeanQbe.T.Native.Std3Guard

/-!
# Closed Host-Free AAPCS64 Arm64 `byteSem` Realization (`NativeBRepPolyBoolTotal`)

Zero `hbuild` hypotheses, `0` x86-64 imports, `<= std3`, `0` `sorry`, `0` `unsafe`:
* Materializes per-function `TFlatFn` bridges for all `34` pure-GPR functions of
  `brepPolyBoolTotalUnit` (`20` exported public API symbols + `14` internal helpers)
  to relocation-free AAPCS64 machine code (`brepPolyBoolTotalImg`) and proves
  `abiClean` + `noLitAddrProg`.
* Registers `@[native_realization] brepPolyBoolTotalReal : Realization byteSem
  brepPolyBoolTotalUnit` (guarded by `#assert_std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Arm64.NativeBRepPolyBoolTotal

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Arm64.Native
open LeanQbe.T.Native
open LeanQbe.T.Examples.BRep.Src.PolyBoolTotal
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
    else throwError "NativeBRepPolyBoolTotal: expected concrete List.cons/nil"
  return out

run_cmd do
  let ns ← getCurrNamespace
  let pfx := ns ++ `pbtFlat
  let fnsNm := ns ++ `pbtFlatFns
  let srcModFnsE :=
    mkApp (Lean.mkConst ``LeanQbe.T.Module.fns) (Lean.mkConst ``brepPolyBoolTotalMod)
  let srcArr ← liftTermElabM <| peelListElems srcModFnsE
  let tfs : List TFlatFn :=
    brepPolyBoolTotalMod.fns.map fun fn => ⟨fn.name, fn.as, fn.rs, reifyFunc fn.body⟩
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
      let stNm := ns ++ `pbtFlatStep ++ Name.mkSimple s!"f{i}"
      addKernelEqThm stNm fnTy fFlatE fSrcE .one
      restProof := mkAppN (Lean.mkConst ``flat_cons_eq)
        #[fFlatE, fSrcE, restFlat, restSrc, Lean.mkConst stNm, restProof]
      restFlat := mkApp3 (Lean.mkConst ``List.cons [1]) fnTy fFlatE restFlat
      restSrc := mkApp3 (Lean.mkConst ``List.cons [1]) fnTy fSrcE restSrc
    addCertDef fnsNm listFnTy restFlat false
    let spineEqNm := ns ++ `pbtSpineEq
    addKernelEqThm spineEqNm listFnTy restSrc srcModFnsE .one
    let fullEq := mkAppN (Lean.mkConst ``Eq.trans [2])
      #[listFnTy, Lean.mkConst fnsNm, restSrc, srcModFnsE, restProof, Lean.mkConst spineEqNm]
    addCertThm (ns ++ `pbtFlatFns_eq)
      (mkApp3 (Lean.mkConst ``Eq [2]) listFnTy (Lean.mkConst fnsNm) srcModFnsE) fullEq

end

open scoped LeanQbe.T in
seg_cert! brepPolyBoolTotalSeg armTarget armLayout armLegalTarget armLabelClean
  pbtFlatFns (hints := live) (chunkSize := 1) (maxBound := 2048) (staged := true)

public theorem brepPolyBoolTotalArm64_fns_eq :
    brepPolyBoolTotalMod.fns = SegChunks.allFns [brepPolyBoolTotalSeg] := by
  rw [← pbtFlatFns_eq]
  exact (List.append_nil _).symm

public theorem brepPolyBoolTotalArm64_link :
    checkLinkList armLayout [] (SegChunks.allChunks [brepPolyBoolTotalSeg]) = true := by
  t_kernel_rfl

/-- Closed `34`-fn AAPCS64 Arm64 `LinkedCert` for `brepPolyBoolTotalMod`. -/
@[expose] public noncomputable def brepPolyBoolTotalCert :
    LinkedCert armTarget armLayout armLegalTarget armLabelClean
      brepPolyBoolTotalMod [] [] 0 2048 :=
  LinkedCert.ofSegs [brepPolyBoolTotalSeg] brepPolyBoolTotalArm64_fns_eq brepPolyBoolTotalArm64_link

public abbrev brepPolyBoolTotalExports : List String :=
  [ "brep_pbt_bi_cmp_mag"
  , "brep_pbt_bi_cmp"
  , "brep_pbt_bi_add_sub"
  , "brep_pbt_bi_mul"
  , "brep_pbt_eval_plane_hom"
  , "brep_pbt_plane_dot_sgn"
  , "brep_pbt_hom_pt_eq"
  , "brep_pbt_hom_edge_isect"
  , "brep_pbt_bi_divexact"
  , "brep_pbt_bi_gcd"
  , "brep_pbt_reduce_hom_pt"
  , "brep_pbt_sh_split_poly_hom"
  , "brep_pbt_check_bsp_wf"
  , "brep_pbt_filter_poly_in_bsp"
  , "brep_pbt_cancel_coplanar_seams"
  , "brep_pbt_dihedral_lt"
  , "brep_pbt_pair_pinch_edge"
  , "brep_pbt_extract_cellular_shells"
  , "brep_pbt_build_nesting_tree"
  , "brep_pbt_eval_nested_bool_mask"
  ]

qbe_realize brepPolyBoolTotalUnit exports
  [ "brep_pbt_bi_cmp_mag"
  , "brep_pbt_bi_cmp"
  , "brep_pbt_bi_add_sub"
  , "brep_pbt_bi_mul"
  , "brep_pbt_eval_plane_hom"
  , "brep_pbt_plane_dot_sgn"
  , "brep_pbt_hom_pt_eq"
  , "brep_pbt_hom_edge_isect"
  , "brep_pbt_bi_divexact"
  , "brep_pbt_bi_gcd"
  , "brep_pbt_reduce_hom_pt"
  , "brep_pbt_sh_split_poly_hom"
  , "brep_pbt_check_bsp_wf"
  , "brep_pbt_filter_poly_in_bsp"
  , "brep_pbt_cancel_coplanar_seams"
  , "brep_pbt_dihedral_lt"
  , "brep_pbt_pair_pinch_edge"
  , "brep_pbt_extract_cellular_shells"
  , "brep_pbt_build_nesting_tree"
  , "brep_pbt_eval_nested_bool_mask"
  ] (name := brepPolyBoolTotal) (cert := brepPolyBoolTotalCert)

private theorem brepPolyBoolTotalImg_valid :
    CodeImage.checkValidNat brepPolyBoolTotalImg.textNat brepPolyBoolTotalImg.textLen
      brepPolyBoolTotalImg.entries brepPolyBoolTotalExports = true := by
  decide +kernel

/-- Closed AAPCS64 Arm64 `ImageOk` theorem exporting all `20` pure-GPR `PolyBoolTotal` symbols. -/
public theorem brepPolyBoolTotalImg_ok :
    ImageOk brepPolyBoolTotalImg.image brepPolyBoolTotalExports :=
  ImageOk.of_checkValidNat brepPolyBoolTotalImg_valid

#assert_std3 brepPolyBoolTotalArm64_fns_eq
#assert_std3 brepPolyBoolTotalArm64_link
#assert_std3 brepPolyBoolTotalCert
#assert_std3 brepPolyBoolTotalExports
#assert_std3 brepPolyBoolTotalImg_ok
#assert_std3 brepPolyBoolTotalReal

end LeanQbe.T.Examples.BRep.Arm64.NativeBRepPolyBoolTotal
