/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.FastInterp.Entry
import LeanQbe.T.FastInterp.IrPrepass
import LeanQbe.T.Examples.FastInterp.BigNumFiPrepass
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.FastInterp.Entry
meta import LeanQbe.T.FastInterp.IrPrepass
meta import LeanQbe.T.Examples.FastInterp.BigNumFiPrepass

/-!
# FastInterp IR Pre-Pass `BigNum` Tests (`IrPrepass.BigNum`)

Sharded from `FastInterpIrPrepassTest` (Sections 3 & 3a `BigNum`): opaque theorem instantiations
`bignumOpt_opaque_inst` / `bignumOptWith_opaque_inst`, `bignumFiPlan` checks, and `bignumFiOptMod`
differential execution (0 Kissat imports).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.FastInterp.IrPrepass.BigNum

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FastInterp
open LeanQbe.T.Examples.FastInterp

private def fnCodeSlice (P : Prog) (nm : String) : Array Instr :=
  match P.findFn nm with
  | none => #[]
  | some idx =>
    match P.fns[idx]? with
    | none => #[]
    | some info => P.code.extract info.entry.toNat (info.entry.toNat + info.codeLen.toNat)

private def hasCall (code : Array Instr) : Bool :=
  code.any fun | .call .. => true | _ => false

private def mkU64LEBA (xs : List UInt64) : ByteArray :=
  xs.foldl (fun acc v =>
    (List.range 8).foldl (fun a j =>
      a.push (UInt8.ofNat ((v >>> UInt64.ofNat (8 * j)).toNat % 256))) acc) ByteArray.empty

private theorem bignumOpt_opaque_inst {prog : Prog}
    (hc : FastInterp.compile bignumFiOptMod = .ok prog)
    (bs1 bs2 : ByteArray) (n : Nat) (hFit : bs1.size + bs2.size + n < USize.size) :
    ∃ m' : Mem 64,
      BignumFiPost bs1.data.toList bs2.data.toList n
        (runFastInterpRc (bignumFiOpt_verified6 hc) bs1 bs2 n trivial hFit).toBitVec m' :=
  bignumFiOpt_runFastInterpRc_sound hc bs1 bs2 n hFit

private theorem bignumOptWith_opaque_inst {prog : Prog}
    (hc : FastInterp.compile bignumFiOptMod = .ok prog)
    (bs1 bs2 : ByteArray) (n : Nat) (hFit : bs1.size + bs2.size + n < USize.size) :
    runFastInterpWith (bignumFiOpt_verified6 hc) bs1 bs2 n trivial hFit
      (fun rc mem' => ∃ m' : Mem 64,
        BignumFiPost bs1.data.toList bs2.data.toList n rc.toBitVec m' ∧
        mem'.size = bs1.size + bs2.size + n) :=
  bignumFiOpt_runFastInterpWith_sound hc bs1 bs2 n hFit

#guard
  (planFor bignumFiPlan "bn_divmod").contains "bn_cmp_fixed" &&
  (planFor bignumFiPlan "bn_divmod").contains "bn_zero" &&
  (bignumFiPlan.map Prod.fst).eraseDups == bignumFiPlan.map Prod.fst

#guard
  let mNoInl := fiPrepassNoInl bignumFiMod
  match hRaw : FastInterp.compile bignumFiMod,
        hNoInl : FastInterp.compile mNoInl,
        hOpt : FastInterp.compile bignumFiOptMod with
  | .ok pRaw, .ok pNoInl, .ok pOpt =>
    let vRaw := bignumFi_verified6 hRaw
    let vNoInl := bignumFiOptNoInl_verified6 rfl hNoInl
    let vOpt := bignumFiOpt_verified6 hOpt
    let irChecks :=
      pRaw.wf && pNoInl.wf && pOpt.wf &&
      hasCall (fnCodeSlice pRaw "bn_mul") &&
      hasCall (fnCodeSlice pRaw "bn_add") &&
      !hasCall (fnCodeSlice pOpt "bn_divmod") &&
      !hasCall (fnCodeSlice pOpt "bn_mul") &&
      !hasCall (fnCodeSlice pOpt "bn_add") &&
      !hasCall (fnCodeSlice pOpt "bn_cmp") &&
      pOpt.code.any (fun | .shlI _ _ 3 _ => true | _ => false)
    let bsMul1 := mkU64LEBA [0, 0, 7, 3]
    let bsDiv1 := mkU64LEBA [2, 0, 100, 5]
    let bs2 := mkU64LEBA [3]
    if h1 : bsMul1.size + bs2.size + 128 < USize.size then
      if h2 : bsDiv1.size + bs2.size + 128 < USize.size then
        let rMul := runFastInterpRc vOpt bsMul1 bs2 128 trivial h1
        let rDiv := runFastInterpRc vOpt bsDiv1 bs2 128 trivial h2
        irChecks &&
        rMul == runFastInterpRc vRaw bsMul1 bs2 128 trivial h1 &&
        rMul == runFastInterpRc vNoInl bsMul1 bs2 128 trivial h1 &&
        rDiv == runFastInterpRc vRaw bsDiv1 bs2 128 trivial h2 &&
        rDiv == runFastInterpRc vNoInl bsDiv1 bs2 128 trivial h2
      else false
    else false
  | _, _, _ => false


#assert_std3 bignumOpt_opaque_inst
#assert_std3 bignumOptWith_opaque_inst

end LeanQbeTest.T.FastInterp.IrPrepass.BigNum
