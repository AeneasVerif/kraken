/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Meta
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Sort0
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Sort1
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Sort2
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Sort3
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Sort4
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Sort5
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Sort6
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Sort7
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Sort8
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Sort9
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Sort10
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Sort11
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc0
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc1
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc2
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc3
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc4
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc5
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc6
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc7
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc8
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc9
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc10
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc11
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc12
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc13
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc14
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc15
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc16
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc17
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc18
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc19
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc20
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc21
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc22
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc23
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc24
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc25
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc26
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc27
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc28
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc29
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc30
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc31
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc32
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc33
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc34
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc35
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc36
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc37
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc38
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc39
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Meta
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Sort0
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Sort1
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Sort2
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Sort3
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Sort4
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Sort5
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Sort6
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Sort7
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Sort8
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Sort9
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Sort10
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Sort11
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc0
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc1
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc2
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc3
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc4
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc5
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc6
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc7
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc8
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc9
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc10
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc11
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc12
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc13
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc14
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc15
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc16
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc17
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc18
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc19
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc20
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc21
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc22
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc23
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc24
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc25
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc26
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc27
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc28
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc29
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc30
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc31
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc32
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc33
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc34
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc35
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc36
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc37
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc38
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc39

/-! # Pass-2 Literal Assembly for X64 `NativeAriscaWasm` (`151` Shards) -/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm

open LeanQbe.T.Amd64.AsmV2.ImageCheck

private meta def emitX64ImgLitNoncomp (imgNm metaNm : Lean.Name)
    (encsE exportsE : Lean.Expr) : Lean.MetaM Unit :=
  open Lean Meta Elab Command LeanQbe.T.Native LeanQbe.T.AsmV2.ImageCheckElabCore in do
  let starts ← readStarts3 "x64_img_lit_noncomp" metaNm
  let totalLen ← natOf "x64_img_lit_noncomp" "meta len" (mkConst (metaNm ++ `len))
  let acc ← assembleShardedNat "x64_img_lit_noncomp" (starts.map (·.1)) encsE
    (1 <<< (8 * totalLen)) false
  let natTy := mkConst ``Nat
  let pairTy := mkPairTy (mkConst ``String) natTy
  let entriesTy := mkListTy pairTy
  let textNm := imgNm ++ `textNat
  let lenNm := imgNm ++ `len
  let entriesNm := imgNm ++ `entries
  let validNm := imgNm ++ `valid
  addDef textNm natTy (lit acc) false
  addDef lenNm natTy (lit totalLen) true
  addDef entriesNm entriesTy (mkConst (metaNm ++ `entries)) true
  addDef imgNm (mkConst ``CodeImage)
    (mkApp3 (mkConst ``CodeImage.ofNat) (mkConst ``NativeArch.x86_64)
      (mkConst textNm) (mkConst entriesNm)) false
  addEqTrue validNm
    (mkApp4 (mkConst ``CodeImage.checkValidNat) (mkConst textNm) (mkConst lenNm)
      (mkConst entriesNm) exportsE)
  let shiftLhs ← mkAppM ``HShiftRight.hShiftRight
    #[mkConst textNm, ← mkAppM ``HMul.hMul #[lit 8, mkConst lenNm]]
  addEqThm (imgNm ++ `shift_ok) natTy shiftLhs (lit 1)
  let specPf := mkAppN (mkConst ``CodeImage.checkValidNat_spec)
    #[mkConst ``NativeArch.x86_64, mkConst textNm, mkConst lenNm, mkConst entriesNm,
      exportsE, mkConst validNm]
  let hmaxPf ← mkAppM ``And.left #[← mkAppM ``And.right #[← mkAppM ``And.right #[specPf]]]
  let h40lt64 ← mkAppOptM ``Nat.lt_add_of_pos_right
    #[some (lit 24), some (lit 40), some (mkApp (mkConst ``Nat.zero_lt_succ) (lit 23))]
  let hpow ← mkAppM ``Nat.pow_lt_pow_right #[mkApp (mkConst ``Nat.lt_succ_self) (lit 1), h40lt64]
  addThm (imgNm ++ `len_lt) (← mkAppM ``Nat.lt_trans #[hmaxPf, hpow])

local syntax "x64_img_lit_noncomp " ident " := " ident " with " term " exports " term : command

local elab_rules : command
  | `(x64_img_lit_noncomp $name:ident := $metaId with $encs exports $gs) =>
    open Lean Elab Command LeanQbe.T.AsmV2.ImageCheckElabCore in do
      let imgNm := (← getCurrNamespace) ++ name.getId
      let metaBase ← resolveNsPrefix metaId `len
      liftTermElabM do
        let encsE ← elabChecked encs (mkListTy (mkConst ``Nat))
        let gsE ← elabChecked gs (mkListTy (mkConst ``String))
        emitX64ImgLitNoncomp imgNm metaBase encsE gsE

x64_chain_sorted shippedAriscaMetaSorted := shippedAriscaMeta with
  [ sort0, sort1, sort2, sort3, sort4, sort5, sort6, sort7, sort8, sort9, sort10, sort11 ]

x64_img_lit_noncomp shippedAriscaImg := shippedAriscaMeta
  with
    [ enc0.rawNat, enc1.rawNat, enc2.rawNat, enc3.rawNat, enc4.rawNat, enc5.rawNat, enc6.rawNat
    , enc7.rawNat, enc8.rawNat, enc9.rawNat, enc10.rawNat, enc11.rawNat, enc12.rawNat
    , enc13.rawNat, enc14.rawNat, enc15.rawNat, enc16.rawNat, enc17.rawNat, enc18.rawNat
    , enc19.rawNat, enc20.rawNat, enc21.rawNat, enc22.rawNat, enc23.rawNat, enc24.rawNat
    , enc25.rawNat, enc26.rawNat, enc27.rawNat, enc28.rawNat, enc29.rawNat, enc30.rawNat
    , enc31.rawNat, enc32.rawNat, enc33.rawNat, enc34.rawNat, enc35.rawNat, enc36.rawNat
    , enc37.rawNat, enc38.rawNat, enc39.rawNat, enc40.rawNat, enc41.rawNat, enc42.rawNat
    , enc43.rawNat, enc44.rawNat, enc45.rawNat, enc46.rawNat, enc47.rawNat, enc48.rawNat
    , enc49.rawNat, enc50.rawNat, enc51.rawNat, enc52.rawNat, enc53.rawNat, enc54.rawNat
    , enc55.rawNat, enc56.rawNat, enc57.rawNat, enc58.rawNat, enc59.rawNat, enc60.rawNat
    , enc61.rawNat, enc62.rawNat, enc63.rawNat, enc64.rawNat, enc65.rawNat, enc66.rawNat
    , enc67.rawNat, enc68.rawNat, enc69.rawNat, enc70.rawNat, enc71.rawNat, enc72.rawNat
    , enc73.rawNat, enc74.rawNat, enc75.rawNat, enc76.rawNat, enc77.rawNat, enc78.rawNat
    , enc79.rawNat, enc80.rawNat, enc81.rawNat, enc82.rawNat, enc83.rawNat, enc84.rawNat
    , enc85.rawNat, enc86.rawNat, enc87.rawNat, enc88.rawNat, enc89.rawNat, enc90.rawNat
    , enc91.rawNat, enc92.rawNat, enc93.rawNat, enc94.rawNat, enc95.rawNat, enc96.rawNat
    , enc97.rawNat, enc98.rawNat, enc99.rawNat, enc100.rawNat, enc101.rawNat, enc102.rawNat
    , enc103.rawNat, enc104.rawNat, enc105.rawNat, enc106.rawNat, enc107.rawNat, enc108.rawNat
    , enc109.rawNat, enc110.rawNat, enc111.rawNat, enc112.rawNat, enc113.rawNat, enc114.rawNat
    , enc115.rawNat, enc116.rawNat, enc117.rawNat, enc118.rawNat, enc119.rawNat, enc120.rawNat
    , enc121.rawNat, enc122.rawNat, enc123.rawNat, enc124.rawNat, enc125.rawNat, enc126.rawNat
    , enc127.rawNat, enc128.rawNat, enc129.rawNat, enc130.rawNat, enc131.rawNat, enc132.rawNat
    , enc133.rawNat, enc134.rawNat, enc135.rawNat, enc136.rawNat, enc137.rawNat, enc138.rawNat
    , enc139.rawNat, enc140.rawNat, enc141.rawNat, enc142.rawNat, enc143.rawNat, enc144.rawNat
    , enc145.rawNat, enc146.rawNat, enc147.rawNat, enc148.rawNat, enc149.rawNat, enc150.rawNat ]
  exports ["bv_solve_bytes_arisca_native"]

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm
