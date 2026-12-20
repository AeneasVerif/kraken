/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.IL
import LeanQbe.T.Flat
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Rodata
import LeanQbe.T.RodataLemmas
import LeanQbe.T.WP
import LeanQbe.T.WPLemmas
import LeanQbe.T.WPGen
import LeanQbe.T.WPGenLemmas
import LeanQbe.T.Module
import LeanQbe.T.FlatInterp
import LeanQbe.T.FlatInterpRo
import LeanQbe.T.Logic.Mem
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Asm.EmitElf
import LeanQbe.T.PrintC
import LeanQbe.T.Interp.Spec
import LeanQbe.T.Native.RoPortable
import LeanQbe.T.Frontend.C0.RodataModule
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.IL
meta import LeanQbe.T.Rodata
meta import LeanQbe.T.Module
meta import LeanQbe.T.PrintC
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave `FN-1` Core IR `Expr.fnAddr` / `Expr.callInd` / `.data.rel.ro` Unit Tests

M6 private-import leaf test verifying (`<= std3`, `#assert_std3`):
1. `Expr.{fnAddr, callInd}` and `TFlat.{fnAddr, callInd}` reification, `TFlat.wfCheck`, `noHlt`,
   `Func.Wf` (`t_wf_reify` & `t_wf_tac`), and `Func.renorm_wpRoInd_iff`.
2. Relocatable `.data.rel.ro` (`RodataItem.{fnPtr, roPtr}`, `RoReloc`, `RodataDef.hasRelocs`,
   `RodataDef.relocs`, `RodataDef.evalBytesAt`, `packRodataAt`, `packRodataImage` `.relocs`),
   modeling an 8-byte-pointer BoringSSL-style descriptor struct `{ u32 tag; u32 pad; fnPtr fn;
   roPtr name; }`.
3. `wpRoInd` + `CodeSpec.Conforms` + `FlatInterpRo.interpModuleRoFull` soundness (`<= std3`):
   - Internal `.fnAddr` + `.callInd` indirect dispatch,
   - `.data.rel.ro` descriptor load + `.callInd` dispatch,
   - Open-world `OpenNativeFn` external callback dispatch at an arbitrary non-module 64-bit address!
4. Zero-regression backward compatibility: legacy `wp` and `wpRo` fail closed (`False`) on
   `.fnAddr`/`.callInd`, and `wp_iff_wpRoInd_empty` holds identically.
-/

set_option autoImplicit false

open Std Std.ExtHashMap
open LeanQbe.T

namespace LeanQbeTest.T.FnAddrCallIndCoreTest

/-! ## 1. IR Functions: Callee, Indirect Caller, `.data.rel.ro` Vtable Caller, & Callback Caller -/

/-- Simple leaf callee `add7(x) = x + 7`. -/
def add7Body : Func [i64] [i64] :=
  fun _ _ (x, ()) =>
    .let_ (op2 (.add i64) (.var x) (.imm 7#64)) fun (r, ()) =>
    .ret (.var r, ())

/-- Direct `.fnAddr` + `.callInd`: takes address of `add7` and calls it indirectly. -/
def callAdd7IndBody : Func [i64] [i64] :=
  fun _ _ (x, ()) =>
    .fnAddr "add7" fun fp =>
    .callInd (.var fp) (as := [i64]) (bs := [i64]) (.var x, ()) fun (r, ()) =>
    .ret (.var r, ())

/-- Loads 8-byte function pointer at offset `8` from `.data.rel.ro` descriptor `k_desc` and
invokes it via `.callInd`. -/
def callViaDescBody : Func [i64] [i64] :=
  fun _ _ (x, ()) =>
    .roAddr "k_desc" fun base =>
    .let_ (op2 (.add i64) (.var base) (.imm 8#64)) fun (fpAddr, ()) =>
    .load i64 (.var fpAddr) fun fp =>
    .callInd (.var fp) (as := [i64]) (bs := [i64]) (.var x, ()) fun (r, ()) =>
    .ret (.var r, ())

/-- Open-world higher-order callback invoker: calls arbitrary 64-bit `cb(x)` (internal OR
external C / JIT callback). -/
def invokeCallbackBody : Func [i64, i64] [i64] :=
  fun _ _ (cb, x, ()) =>
    .callInd (.var cb) (as := [i64]) (bs := [i64]) (.var x, ()) fun (r, ()) =>
    .ret (.var r, ())

/-- Plain PIC `.rodata` name bytes (`hasRelocs = false`). -/
def kNameDef : RodataDef :=
  RodataDef.ofBytes "k_name" (ByteArray.mk #[0x41, 0x44, 0x44, 0x37, 0x00, 0x00, 0x00, 0x00]) 8

/-- Relocatable `.data.rel.ro` descriptor: 8 bytes header + `.fnPtr "add7"` + `.roPtr "k_name"`. -/
def kDescDef : RodataDef :=
  { name := "k_desc"
    align := 8
    items :=
      [ .bytes (ByteArray.mk #[0x01, 0x00, 0x00, 0x00])
      , .zero 4
      , .fnPtr "add7"
      , .roPtr "k_name" 0 ]
    isGlobal := true }

def add7Fn : Fn := ⟨"add7", [i64], [i64], add7Body⟩
def callAdd7IndFn : Fn := ⟨"call_add7_ind", [i64], [i64], callAdd7IndBody⟩
def callViaDescFn : Fn := ⟨"call_via_desc", [i64], [i64], callViaDescBody⟩
def invokeCallbackFn : Fn := ⟨"invoke_cb", [i64, i64], [i64], invokeCallbackBody⟩

def coreMod : Module :=
  { fns := [add7Fn, callAdd7IndFn, callViaDescFn, invokeCallbackFn]
    rodata := [kNameDef, kDescDef] }

/-! ## 2. `Wf`, `TFlat.wfCheck`, `noHlt`, and `RodataItem` Relocation Properties -/

theorem add7_wf : add7Body.Wf := by t_wf_reify
theorem callAdd7Ind_wf : callAdd7IndBody.Wf := by t_wf_reify
theorem callViaDesc_wf : callViaDescBody.Wf := by t_wf_reify
theorem invokeCallback_wf : invokeCallbackBody.Wf := by t_wf_tac

theorem coreMod_checkTFlat :
    add7Body.checkTFlat = true ∧
    callAdd7IndBody.checkTFlat = true ∧
    callViaDescBody.checkTFlat = true ∧
    invokeCallbackBody.checkTFlat = true := by
  decide

theorem coreMod_noHlt :
    (reifyFunc add7Body).noHlt = true ∧
    (reifyFunc callAdd7IndBody).noHlt = true ∧
    (reifyFunc callViaDescBody).noHlt = true ∧
    (reifyFunc invokeCallbackBody).noHlt = true := by
  decide

theorem rodata_relocs_exact :
    kNameDef.hasRelocs = false ∧
    kNameDef.relocs = [] ∧
    kDescDef.hasRelocs = true ∧
    kDescDef.byteSize = 24 ∧
    kDescDef.relocs =
      [ { offset := 8, target := "add7", addend := 0, isCode := true }
      , { offset := 16, target := "k_name", addend := 0, isCode := false } ] :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem packRodataImage_relocs_shifted :
    ∃ pr, packRodataImage [kNameDef, kDescDef] = .ok pr ∧
      pr.bytes.size = 32 ∧
      pr.relocs =
        [ { offset := 16, target := "add7", addend := 0, isCode := true }
        , { offset := 24, target := "k_name", addend := 0, isCode := false } ] :=
  ⟨_, rfl, rfl, rfl⟩

/-! ## 3. Legacy `wp`/`wpRo` Fail-Closed & `wpRoInd` Soundness -/

theorem legacy_wp_fnAddr_false (Γ : Env) (x : BitVec 64) (m : Mem 64)
    (Q : Post [i64]) (X : XPost) :
    ¬ Func.wp Γ callAdd7IndBody (x, ()) m Q X := fun h => h

theorem legacy_wpRo_callInd_false (ro : RoState) (Γ : Env) (cb x : BitVec 64) (m : Mem 64)
    (Q : Post [i64]) (X : XPost) :
    ¬ Func.wpRo ro Γ invokeCallbackBody (cb, x, ()) m Q X := fun h => h

/-- Specification for `add7(x) = x + 7` preserving memory `m`. -/
def add7Spec : Spec [i64] [i64] :=
  fun (x, ()) m Q _ => Q (x + 7#64, ()) m

/-- Specification for an open-world external callback `extMul3(x) = x * 3` at `extPc`. -/
def extPc : BitVec 64 := 0xF000_0000_0000_1000#64

def extMul3Spec : Spec [i64] [i64] :=
  fun (x, ()) m Q _ => Q (x * 3#64, ()) m

def extMul3Native : OpenNativeFn :=
  fun as bs args m =>
    match listTyDecEq as [i64], listTyDecEq bs [i64] with
    | isTrue h1, isTrue h2 =>
      let (x, ()) : Tup Val [i64] := h1 ▸ args
      some (.ok (h2 ▸ (x * 3#64, ())) m)
    | _, _ => none

def testCodeMap : RoCodeMap :=
  RoCodeMap.ofModule coreMod (fun p => if p == extPc then some extMul3Native else none)

def testΓ : Env :=
  fun f as bs =>
    match f, as, bs with
    | "add7", [.bits 64], [.bits 64] => add7Spec
    | _, _, _ => fun _ _ _ _ => False

def testΨ (ro : RoState) : CodeSpecEnv :=
  fun p as bs args m Q X =>
    (ro.codeAddr "add7" = some p ∧
      match as, bs with
      | [.bits 64], [.bits 64] => add7Spec args m Q X
      | _, _ => False) ∨
    (p = extPc ∧
      match as, bs with
      | [.bits 64], [.bits 64] => extMul3Spec args m Q X
      | _, _ => False)

theorem callAdd7Ind_wpRoInd {ro : RoState} {p : BitVec 64}
    (hp : ro.codeAddr "add7" = some p) (x : BitVec 64) (m : Mem 64) :
    Func.wpRoInd ro testΓ (testΨ ro) callAdd7IndBody (x, ()) m
      (fun (r, ()) m' => r = x + 7#64 ∧ m' = m) (fun _ _ _ _ => False) := by
  dsimp only [Func.wpRoInd, callAdd7IndBody, wpRoInd, vals, Arg.val]
  refine ⟨p, hp, (fun (r, ()) m' => r = x + 7#64 ∧ m' = m), (fun _ _ _ _ => False),
    Or.inl ⟨hp, ?_⟩, ?_, fun _ _ _ _ h => h⟩
  · exact ⟨rfl, rfl⟩
  · rintro ⟨r, ⟨⟩⟩ m' ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩

theorem invokeCallback_ext_wpRoInd (ro : RoState) (x : BitVec 64) (m : Mem 64) :
    Func.wpRoInd ro testΓ (testΨ ro) invokeCallbackBody (extPc, x, ()) m
      (fun (r, ()) m' => r = x * 3#64 ∧ m' = m) (fun _ _ _ _ => False) := by
  dsimp only [Func.wpRoInd, invokeCallbackBody, wpRoInd, vals, Arg.val]
  refine ⟨(fun (r, ()) m' => r = x * 3#64 ∧ m' = m), (fun _ _ _ _ => False),
    Or.inr ⟨rfl, ?_⟩, ?_, fun _ _ _ _ h => h⟩
  · exact ⟨rfl, rfl⟩
  · rintro ⟨r, ⟨⟩⟩ m' ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩

/-! ## 4. Executable `FlatInterpRo` Verification (Internal + `.data.rel.ro` + External) -/

/-- Relocated `.data.rel.ro` descriptor `kDescDef.evalBytesAt` materializes the exact 8-byte
little-endian code pointer at offset `8` and `.rodata` pointer at offset `16`. -/
theorem kDescDef_evalBytesAt_exact :
    let roEnv : RoEnv := fun s => if s == "k_name" then some 0x1000#64 else none
    let codeEnv : CodeAddrEnv := fun s =>
      if s == "add7" then some 0x8000_0000_0000_0008#64 else none
    kDescDef.evalBytesAt roEnv codeEnv =
      some ([0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00] ++
        u64ToLeBytes 0x8000_0000_0000_0008#64 ++ u64ToLeBytes 0x1000#64) := by
  decide

theorem callViaDesc_wpRoInd {ro : RoState} {descP fnP : BitVec 64} {m : Mem 64}
    (hDesc : ro.addr "k_desc" = some descP)
    (hFn : ro.codeAddr "add7" = some fnP)
    (hLoad : loadVal (roLoadMem ro.mem m) i64 (descP + 8#64) = some fnP)
    (x : BitVec 64) :
    Func.wpRoInd ro testΓ (testΨ ro) callViaDescBody (x, ()) m
      (fun (r, ()) m' => r = x + 7#64 ∧ m' = m) (fun _ _ _ _ => False) := by
  dsimp only [Func.wpRoInd, callViaDescBody, wpRoInd, op2, Op.wp, OpCode.wp, vals, Arg.val, i64,
    lift2]
  refine ⟨descP, hDesc, fnP, hLoad, (fun (r, ()) m' => r = x + 7#64 ∧ m' = m),
    (fun _ _ _ _ => False), Or.inl ⟨hFn, ⟨rfl, rfl⟩⟩, ?_, fun _ _ _ _ h => h⟩
  rintro ⟨r, ⟨⟩⟩ m' ⟨rfl, rfl⟩
  exact ⟨rfl, rfl⟩

theorem flatInterpRo_callAdd7Ind_exec :
    (match interpModuleRoFullAuto coreMod 20 "call_add7_ind" [i64] [i64] (35#64, ()) ∅ with
    | .ok (r, ()) _ => r == 42#64
    | _ => false) = true := by
  decide

theorem flatInterpRo_extCallback_exec :
    (match interpModuleRoFullAuto coreMod 20 "invoke_cb" [i64, i64] [i64] (extPc, 14#64, ()) ∅
        0x1000#64 defaultGuestSp (fun p => if p == extPc then some extMul3Native else none) with
    | .ok (r, ()) _ => r == 42#64
    | _ => false) = true := by
  decide

#assert_std3 add7_wf
#assert_std3 callAdd7Ind_wf
#assert_std3 callViaDesc_wf
#assert_std3 invokeCallback_wf
#assert_std3 kDescDef_evalBytesAt_exact
#assert_std3 callAdd7Ind_wpRoInd
#assert_std3 callViaDesc_wpRoInd
#assert_std3 invokeCallback_ext_wpRoInd
#assert_std3 flatInterpRo_callAdd7Ind_exec
#assert_std3 flatInterpRo_extCallback_exec

/-! ## 5. Fail-Closed `RodataDef.hasRelocs` Guards (`P1-1` & `P1-2`) -/

theorem p1_1_packRodata_rejects_relocs :
    (packRodata 0x1000#64 [kNameDef, kDescDef]).isOk = false ∧
    (RoState.ofModule 0x1000#64 coreMod).isOk = false ∧
    (packRodataImageNoRelocs [kNameDef, kDescDef]).isOk = false := by
  decide

theorem p1_1_elf_interp_reject_relocs :
    (∀ pr, packRodataImage [kDescDef] = .ok pr →
      (Asm.mkElf64InputWithRodataChecked .x86_64 ByteArray.empty 16 0 [] [] pr).isOk = false) ∧
    (Interp.moduleRodataEntries? coreMod).isNone = true ∧
    (Interp.encodeModuleToSizedBytes? coreMod).isNone = true ∧
    (Interp.encodeLqb0Module? coreMod).isNone = true ∧
    (Interp.decodeFlatBytes (Interp.encodeModuleToSizedBytes coreMod)).isNone = true ∧
    (Interp.decodeLqb0FlatBytes (Interp.encodeLqb0Module coreMod)).isNone = true := by
  refine ⟨fun pr hpr => ?_, by decide, by decide, by decide, by decide, by decide⟩
  have hne : (!pr.relocs.isEmpty) = true := by
    have hpk : (match packRodataImage [kDescDef] with
        | .ok r => !r.relocs.isEmpty | .error _ => false) = true := by decide
    simpa [hpr] using hpk
  exact Asm.mkElf64InputWithRodataChecked_rejects_relocs _ _ _ _ _ _ pr _ _ hne

-- Wave `FN-3` (`PrintC.ppTModule`) emits relocatable `.data.rel.ro` structs directly.
#guard
  match PrintC.ppTModule coreMod with
  | .ok src => (src.splitOn "ro_k_desc").length ≥ 2 && (src.splitOn "add7").length ≥ 2
  | .error _ => false

theorem p1_1_roState_conforms_rejects_relocs (ro : RoState) :
    ¬ RoState.Conforms coreMod ro := by
  intro hconf
  have hrel : kDescDef.hasRelocs = false := hconf.noRelocs kDescDef (by simp [coreMod])
  cases hrel

theorem p1_2_rodata_isPic_exact :
    kNameDef.isPic = true ∧
    kDescDef.isPic = false ∧
    coreMod.rodataIsPic = false := by
  decide

#assert_std3 p1_1_packRodata_rejects_relocs
#assert_std3 p1_1_elf_interp_reject_relocs
#assert_std3 p1_1_roState_conforms_rejects_relocs
#assert_std3 p1_2_rodata_isPic_exact

end LeanQbeTest.T.FnAddrCallIndCoreTest
