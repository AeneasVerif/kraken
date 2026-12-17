/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub.AcCrpLia
public import LeanQbe.T.Native.Qbe3WpElab
import LeanQbe.T.Det.OpDet
import LeanQbe.T.FlatLemmas
public meta import Lean
public meta import LeanQbe.T.Native.InterpCodec
public meta import LeanQbe.T.Native.Qbe3WpElab
public meta import LeanQbe.T.Examples.Cpc.CheckCore.Src.SubAcCrpLia

/-!
# Pre-encoded interpreter realization of the CheckCoreExt checker (`SundanceTactic/Checker.lean`)

`checkCoreExtInterpReal` (`CheckCore/Proofs/Sub/AcCrpLia.lean`) is `InterpRealization.ofUnit`,
whose `flatNat` is `encodeModuleToNat checkCoreExtUnit.mod`: `runExec` would otherwise reduce it
with the kernel on every call. `checkCoreExtInterpRealLit` stores that number as a literal,
checked once here by the kernel; being registered later, it is the realization `runExec` picks for
`checkCoreExtUnit`.
-/

set_option autoImplicit false

namespace SundanceTactic

open LeanQbe.T.Native LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub
open LeanQbe.T.Examples.Cpc.CheckCore.Src.SubAcCrpLia

/-- The literal `encodeModuleToNat checkCoreExtUnit.mod`, computed by compiled code. -/
elab "checkCoreExt_flat_nat%" : term =>
  return Lean.mkRawNatLit (encodeModuleToNat checkCoreExtMod)

/-- Pre-encoded `ByteChunk` literal for `checkCoreExtMod.fns` slice `[a, a+b)`
(or `[a, end)` when `b = 0`). -/
elab "checkCoreExt_chunk% " a:num b:num : term => do
  let sl := if b.getNat == 0 then checkCoreExtMod.fns.drop a.getNat
            else (checkCoreExtMod.fns.drop a.getNat).take b.getNat
  let bc := encodeFnSliceChunk sl
  return Lean.mkApp2 (Lean.mkConst ``ByteChunk.mk)
    (Lean.mkRawNatLit bc.len) (Lean.mkRawNatLit bc.val)

private noncomputable def cceChunk0 : ByteChunk := checkCoreExt_chunk% 0 40
private noncomputable def cceChunk1 : ByteChunk := checkCoreExt_chunk% 40 40
private noncomputable def cceChunk2 : ByteChunk := checkCoreExt_chunk% 80 40
private noncomputable def cceChunk3 : ByteChunk := checkCoreExt_chunk% 120 40
private noncomputable def cceChunk4 : ByteChunk := checkCoreExt_chunk% 160 40
private noncomputable def cceChunk5 : ByteChunk := checkCoreExt_chunk% 200 40
private noncomputable def cceChunk6 : ByteChunk := checkCoreExt_chunk% 240 40
private noncomputable def cceChunk7 : ByteChunk := checkCoreExt_chunk% 280 40
private noncomputable def cceChunk8 : ByteChunk := checkCoreExt_chunk% 320 40
private noncomputable def cceChunk9 : ByteChunk := checkCoreExt_chunk% 360 0

private theorem drop_take_append_cce {α : Type _} (xs : List α) (a b : Nat) :
    (xs.drop a).take b ++ xs.drop (a + b) = xs.drop a := by
  have h := List.take_append_drop b (xs.drop a)
  simpa [List.drop_drop, Nat.add_comm] using h

private theorem cce_fns_len : checkCoreExtUnit.mod.fns.length = 401 := by t_kernel_rfl

-- `addDecl` passes `maxRecDepth` to the kernel; sharding into 10 chunks keeps each kernel
-- reduction bounded and runs them in parallel across worker threads.
set_option maxRecDepth 200000 in
private theorem cceChunk0_eq :
    encodeFnSliceChunk ((checkCoreExtUnit.mod.fns.drop 0).take 40) = cceChunk0 := by t_kernel_rfl
set_option maxRecDepth 200000 in
private theorem cceChunk1_eq :
    encodeFnSliceChunk ((checkCoreExtUnit.mod.fns.drop 40).take 40) = cceChunk1 := by t_kernel_rfl
set_option maxRecDepth 200000 in
private theorem cceChunk2_eq :
    encodeFnSliceChunk ((checkCoreExtUnit.mod.fns.drop 80).take 40) = cceChunk2 := by t_kernel_rfl
set_option maxRecDepth 200000 in
private theorem cceChunk3_eq :
    encodeFnSliceChunk ((checkCoreExtUnit.mod.fns.drop 120).take 40) = cceChunk3 := by t_kernel_rfl
set_option maxRecDepth 200000 in
private theorem cceChunk4_eq :
    encodeFnSliceChunk ((checkCoreExtUnit.mod.fns.drop 160).take 40) = cceChunk4 := by t_kernel_rfl
set_option maxRecDepth 200000 in
private theorem cceChunk5_eq :
    encodeFnSliceChunk ((checkCoreExtUnit.mod.fns.drop 200).take 40) = cceChunk5 := by t_kernel_rfl
set_option maxRecDepth 200000 in
private theorem cceChunk6_eq :
    encodeFnSliceChunk ((checkCoreExtUnit.mod.fns.drop 240).take 40) = cceChunk6 := by t_kernel_rfl
set_option maxRecDepth 200000 in
private theorem cceChunk7_eq :
    encodeFnSliceChunk ((checkCoreExtUnit.mod.fns.drop 280).take 40) = cceChunk7 := by t_kernel_rfl
set_option maxRecDepth 200000 in
private theorem cceChunk8_eq :
    encodeFnSliceChunk ((checkCoreExtUnit.mod.fns.drop 320).take 40) = cceChunk8 := by t_kernel_rfl
set_option maxRecDepth 200000 in
private theorem cceChunk9_eq :
    encodeFnSliceChunk (checkCoreExtUnit.mod.fns.drop 360) = cceChunk9 := by t_kernel_rfl

private theorem cceChunks_combine :
    checkCoreExt_flat_nat% =
      combineFnSliceChunks 401 [cceChunk0, cceChunk1, cceChunk2, cceChunk3, cceChunk4,
        cceChunk5, cceChunk6, cceChunk7, cceChunk8, cceChunk9] := by
  t_kernel_rfl

/-- The literal is the encoding of the unified 401-fn checker module (checked by the kernel). -/
public theorem checkCoreExtFlatNat_eq :
    checkCoreExt_flat_nat% = encodeModuleToNat checkCoreExtUnit.mod := by
  let slices : List (List LeanQbe.T.Fn) :=
    [(checkCoreExtUnit.mod.fns.drop 0).take 40,
     (checkCoreExtUnit.mod.fns.drop 40).take 40,
     (checkCoreExtUnit.mod.fns.drop 80).take 40,
     (checkCoreExtUnit.mod.fns.drop 120).take 40,
     (checkCoreExtUnit.mod.fns.drop 160).take 40,
     (checkCoreExtUnit.mod.fns.drop 200).take 40,
     (checkCoreExtUnit.mod.fns.drop 240).take 40,
     (checkCoreExtUnit.mod.fns.drop 280).take 40,
     (checkCoreExtUnit.mod.fns.drop 320).take 40,
     checkCoreExtUnit.mod.fns.drop 360]
  have hpart : slices.flatten = checkCoreExtUnit.mod.fns := by
    simp only [slices, List.flatten_cons, List.flatten_nil, List.append_nil]
    rw [drop_take_append_cce _ 320 40, drop_take_append_cce _ 280 40,
      drop_take_append_cce _ 240 40, drop_take_append_cce _ 200 40,
      drop_take_append_cce _ 160 40, drop_take_append_cce _ 120 40,
      drop_take_append_cce _ 80 40, drop_take_append_cce _ 40 40,
      drop_take_append_cce _ 0 40, List.drop_zero]
  have hlen : slices.flatten.length = 401 := by rw [hpart]; exact cce_fns_len
  have hmap : slices.map encodeFnSliceChunk =
      [cceChunk0, cceChunk1, cceChunk2, cceChunk3, cceChunk4,
       cceChunk5, cceChunk6, cceChunk7, cceChunk8, cceChunk9] := by
    simp only [slices, List.map_cons, List.map_nil,
      cceChunk0_eq, cceChunk1_eq, cceChunk2_eq, cceChunk3_eq, cceChunk4_eq,
      cceChunk5_eq, cceChunk6_eq, cceChunk7_eq, cceChunk8_eq, cceChunk9_eq]
  have hcomb := combineFnSliceChunks_eq slices
  rw [hlen, hmap, hpart] at hcomb
  exact cceChunks_combine.trans hcomb

/-- `checkCoreExtInterpReal` with a pre-reduced `flatNat`. -/
@[expose, interp_realization] public noncomputable def checkCoreExtInterpRealLit :
    InterpRealization checkCoreExtUnit :=
  .ofEncodedNat checkCoreExtUnit checkCoreExt_flat_nat% checkCoreExtMod_externs
    checkCoreExtFlatNat_eq

private theorem list_all_split_cce {α : Type _} (p : α → Bool) (n : Nat) (xs : List α)
    (h1 : (xs.take n).all p = true) (h2 : (xs.drop n).all p = true) :
    xs.all p = true := by
  rw [← List.take_append_drop n xs, List.all_append, h1, h2]; rfl

private theorem cce_exprOpsDet0 :
    (checkCoreExtUnit.mod.fns.take 80).all LeanQbe.T.Fn.exprOpsDet = true := by t_kernel_rfl

private theorem cce_exprOpsDet1 :
    ((checkCoreExtUnit.mod.fns.drop 80).take 70).all LeanQbe.T.Fn.exprOpsDet = true := by
  t_kernel_rfl

private theorem cce_exprOpsDet2 :
    ((checkCoreExtUnit.mod.fns.drop 150).take 60).all LeanQbe.T.Fn.exprOpsDet = true := by
  t_kernel_rfl

private theorem cce_exprOpsDet3 :
    ((checkCoreExtUnit.mod.fns.drop 210).take 90).all LeanQbe.T.Fn.exprOpsDet = true := by
  t_kernel_rfl

private theorem cce_exprOpsDet4 :
    (checkCoreExtUnit.mod.fns.drop 300).all LeanQbe.T.Fn.exprOpsDet = true := by t_kernel_rfl

/-- `checkCoreExtUnit.mod` satisfies `Module.opsDet = true` (`O(1)` lookup for `Qbe3WpElab`). -/
@[qbe_ops_det] public theorem checkCoreExtUnit_opsDet : checkCoreExtUnit.mod.opsDet = true :=
  qbeUnit_opsDet_of_exprOpsDet checkCoreExtUnit
    (list_all_split_cce LeanQbe.T.Fn.exprOpsDet 80 checkCoreExtUnit.mod.fns cce_exprOpsDet0
      (list_all_split_cce LeanQbe.T.Fn.exprOpsDet 70 (checkCoreExtUnit.mod.fns.drop 80)
        cce_exprOpsDet1 (by
          rw [List.drop_drop]
          exact list_all_split_cce LeanQbe.T.Fn.exprOpsDet 60
            (checkCoreExtUnit.mod.fns.drop 150) cce_exprOpsDet2 (by
              rw [List.drop_drop]
              exact list_all_split_cce LeanQbe.T.Fn.exprOpsDet 90
                (checkCoreExtUnit.mod.fns.drop 210) cce_exprOpsDet3 (by
                  rw [List.drop_drop]; exact cce_exprOpsDet4)))))

end SundanceTactic
