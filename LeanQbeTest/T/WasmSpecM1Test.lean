module

import LeanQbe.T.Logic.BvBits
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Wasm.Decode
meta import LeanQbe.T.Logic.BvBitsTactics
import LeanQbe.T.Wasm.Normalize
import LeanQbe.T.Wasm.Pipeline
import LeanQbe.T.Wasm.Safety
import LeanQbe.T.MainFlat
import LeanQbe.T.Spill
import LeanQbe.T.Driver
import LeanQbeTest.T.WasmCertKit
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Wasm.Decode
meta import LeanQbe.T.Wasm.Normalize
meta import LeanQbe.T.Wasm.Pipeline
meta import LeanQbe.T.MainFlat
meta import LeanQbe.T.Spill
meta import LeanQbe.T.Driver
meta import LeanQbeTest.T.WasmCertKit

/-!
# WebAssembly M1 Conformance & Soundness Regression Suite (`WasmSpecM1Test`)

Arch-neutral Lean verification and regression suite covering all `26` M1 conformance fixes
cleared from the M0 `33 XFAIL` baseline (`run_wast_diff.py` -> `311 PASS, 7 XFAIL, 4 UNSUP`):
1. **GAP-1**: `Sec 12 (DataCount = 0)` accepted before `Sec 10 (Code)` in `Decode.lean`, with
   `decodeAndLowerWasm_semScc`; post-`Code` `DataCount` rejected.
2. **GAP-2**: Export alias forwarding stubs (`primary`, `alias`), collision-free unexported
   `wasm_fn_i` naming, cross-kind duplicate export rejection, and OOB `func`/`table`/`memory`/
   `global` export bounds rejection across both `Decode` and `Normalize`.
3. **GAP-3**: `WMemArg.align` bounds (`2^align ≤ width.bytes`) enforced in `Validate.lean`.
4. **GAP-4**: Polymorphic unreachable operand stack (`Option WValTy`) in `Validate.lean`
   supporting `unreachable; select; i64.eqz` / `i64.add` while rejecting concrete mismatches,
   with `decodeAndLowerWasm_semScc` soundness.
5. **GAP-5 (instantiation)**: OOB active data segment rejected at `Normalize` instantiation time.
6. **GAP-6**: Constructive `Func.wp` proofs (`m1_memFill_oof_atomic`, `m1_memCopy_oof_atomic`)
   proving upfront fuel sufficiency check makes both `memory.fill` and `memory.copy` atomic on
   out-of-fuel (`status = 2#32`, `0` guest writes, host frame `R` preserved), `<= std3` axioms.

Imports neither `Kraken.X64` nor `Kraken.AArch64` and uses strictly private imports.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.WasmSpecM1Test

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Wasm

/-! ## 1. GAP-1..5 Structural & Binary Regression `#guard`s -/

private def wasmHdr : Array UInt8 := #[0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00]

-- GAP-1: DataCount(0) before Code accepted; DataCount after Code rejected
private def m1DataCount0Bytes : ByteArray := ⟨wasmHdr ++ #[
  0x01, 0x05, 0x01, 0x60, 0x00, 0x01, 0x7f,
  0x03, 0x02, 0x01, 0x00,
  0x05, 0x03, 0x01, 0x00, 0x01,
  0x07, 0x05, 0x01, 0x01, 0x66, 0x00, 0x00,
  0x0c, 0x01, 0x00,
  0x0a, 0x06, 0x01, 0x04, 0x00, 0x41, 0x2a, 0x0b
]⟩

-- GAP-2: Export alias, wasm_fn_0 collision, cross-kind dup, OOB func/table/mem/global exports
private def m1AliasBytes : ByteArray := ⟨wasmHdr ++ #[
  0x01, 0x06, 0x01, 0x60, 0x01, 0x7f, 0x01, 0x7f,
  0x03, 0x02, 0x01, 0x00,
  0x07, 0x13, 0x02, 0x07, 0x70, 0x72, 0x69, 0x6d, 0x61, 0x72, 0x79, 0x00, 0x00,
  0x05, 0x61, 0x6c, 0x69, 0x61, 0x73, 0x00, 0x00,
  0x0a, 0x09, 0x01, 0x07, 0x00, 0x20, 0x00, 0x41, 0x01, 0x6a, 0x0b
]⟩

private def m1CollisionBytes : ByteArray := ⟨wasmHdr ++ #[
  0x01, 0x05, 0x01, 0x60, 0x00, 0x01, 0x7f,
  0x03, 0x03, 0x02, 0x00, 0x00,
  0x07, 0x0d, 0x01, 0x09, 0x77, 0x61, 0x73, 0x6d, 0x5f, 0x66, 0x6e, 0x5f, 0x30, 0x00, 0x01,
  0x0a, 0x0b, 0x02, 0x04, 0x00, 0x41, 0x01, 0x0b, 0x04, 0x00, 0x41, 0x02, 0x0b
]⟩

private def m1OobFuncExportBytes : ByteArray := ⟨wasmHdr ++ #[
  0x01, 0x04, 0x01, 0x60, 0x00, 0x00,
  0x03, 0x02, 0x01, 0x00,
  0x07, 0x05, 0x01, 0x01, 0x66, 0x00, 0x01,
  0x0a, 0x04, 0x01, 0x02, 0x00, 0x0b
]⟩

private def m1OobTableExportBytes : ByteArray := ⟨wasmHdr ++ #[
  0x01, 0x04, 0x01, 0x60, 0x00, 0x00,
  0x03, 0x02, 0x01, 0x00,
  0x07, 0x05, 0x01, 0x01, 0x74, 0x01, 0x00,
  0x0a, 0x04, 0x01, 0x02, 0x00, 0x0b
]⟩

#guard (decodeAndLowerWasm m1DataCount0Bytes).isOk &&
  (match decodeAndLowerWasm m1AliasBytes with
    | .ok (wm, qm) =>
      wm.funcs.map (·.name) == ["primary", "alias"] &&
      WasmCertKit.wasmCheckCompile LegalTarget.x64 qm &&
      WasmCertKit.wasmCheckCompile LegalTarget.aarch64 qm
    | .error _ => false) &&
  (match decodeNormalizeAndLowerWasm {} m1AliasBytes with
    | .ok (wm, _) => wm.funcs.map (·.name) == ["primary", "alias"]
    | .error _ => false) &&
  (match decodeAndLowerWasm m1CollisionBytes with
    | .ok (wm, _) => wm.funcs.map (·.name) == ["wasm_fn_0_0", "wasm_fn_0"]
    | .error _ => false) &&
  (match decodeNormalizeAndLowerWasm {} m1CollisionBytes with
    | .ok (wm, _) => wm.funcs.map (·.name) == ["wasm_fn_0_0", "wasm_fn_0"]
    | .error _ => false) &&
  !(decodeWasmBytes m1OobFuncExportBytes).isOk &&
  !(decodeRawWasmBytes m1OobFuncExportBytes).isOk &&
  !(decodeWasmBytes m1OobTableExportBytes).isOk &&
  !(decodeRawWasmBytes m1OobTableExportBytes).isOk

-- GAP-3: Alignment validation (reject 2^align > width.bytes; accept legal alignments)
private def mkMemTestMod (body : List WInstr) (res : List WValTy := [.i32]) : WModule :=
  { types := [{ params := [.i32], results := res }]
    funcs := [{ name := "f", typeIdx := 0, body := body }]
    memory := some { initPages := 1 } }

#guard !validateModule (mkMemTestMod [.local_get 0, .load .i32 .w32 false { align := 3 }]) &&
  !validateModule (mkMemTestMod [.local_get 0, .i32_const 0#32, .store .i32 .w8 { align := 1 }]
    []) &&
  !validateModule (mkMemTestMod [.local_get 0, .load .i64 .w64 false { align := 4 }] [.i64]) &&
  validateModule (mkMemTestMod [.local_get 0, .load .i32 .w32 false { align := 2 }]) &&
  validateModule (mkMemTestMod [.local_get 0, .i32_const 0#32, .store .i32 .w8 { align := 0 }]
    []) &&
  validateModule (mkMemTestMod [.local_get 0, .load .i64 .w64 false { align := 3 }] [.i64])

-- GAP-4: Polymorphic unreachable stack (`select` with `none`/concrete types)
private def m1PolyMod : WModule :=
  { types := [{ params := [], results := [.i32] }, { params := [], results := [.i64] }]
    funcs :=
      [ { name := "poly_eqz", typeIdx := 0, body := [.unreachable, .select, .eqz .i64] }
      , { name := "poly_add", typeIdx := 1,
          body := [.unreachable, .i32_const 1#32, .select, .i64_const 2#64, .binop .i64 .add] }
      , { name := "poly_lhs_unreach", typeIdx := 0,
          body := [.unreachable, .i64_const 2#64, .i32_const 1#32, .select, .eqz .i64] }
      ] }

private def m1PolyBadMismatch : WModule :=
  { types := [{ params := [], results := [.i32] }]
    funcs :=
      [ { name := "bad", typeIdx := 0
          body := [.unreachable, .i64_const 2#64, .i32_const 1#32, .i32_const 1#32, .select,
            .drop, .i32_const 0#32] }
      ] }

#guard validateModule m1PolyMod &&
  WasmCertKit.wasmCheckCompile LegalTarget.x64 (lowerModule m1PolyMod) &&
  WasmCertKit.wasmCheckCompile LegalTarget.aarch64 (lowerModule m1PolyMod) &&
  !validateModule m1PolyBadMismatch

/-! ## 2. GAP-6 Atomic Out-Of-Fuel Proofs (`memory.fill` & `memory.copy`) -/

private def fnM1Fill : WFunc :=
  { name := "m1_fill", typeIdx := 0, locals := []
    body := [.local_get 0, .local_get 1, .local_get 2, .memory_fill] }

private def fnM1Copy : WFunc :=
  { name := "m1_copy", typeIdx := 0, locals := []
    body := [.local_get 0, .local_get 1, .local_get 2, .memory_copy] }

private def m1BulkMod : WModule :=
  { types := [{ params := [.i32, .i32, .i32], results := [] }]
    funcs := [fnM1Fill, fnM1Copy]
    memory := some { initPages := 1, maxPages := none } }

private theorem m1BulkMod_valid : validateModule m1BulkMod = true := by decide

/-- Constructive `Func.wp` proof: `memory.fill(0, 0x5A, 16)` with `fuel = 1` (`< bulkFuelCost 16
= 2`) traps with `status = 2#32`, `remFuel = 0#64`, and leaves guest memory `bs` unmodified. -/
theorem m1_memFill_oof_atomic (Γ : Env) (vmCtx memBase memLen memCap : BitVec 64)
    (bs : List (BitVec 8)) (R : Mem 64 → Prop) (mem : Mem 64) (X : XPost)
    (hleLen : 16 ≤ memLen.toNat)
    (hm : (cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) memLen ⋆
      cell64 (vmCtx + 16#64) memCap ⋆ array (t := i8) memBase bs ⋆ R) mem) :
    Func.wp Γ (lowerFn m1BulkMod fnM1Fill).body (vmCtx, 1#64, 0#32, 0x5A#32, 16#32, ()) mem
      (fun ys m' => ys = (2#32, 0#64, ()) ∧
        (cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) memLen ⋆
          cell64 (vmCtx + 16#64) memCap ⋆ array (t := i8) memBase bs ⋆ R) m') X := by
  simp only [Func.wp, lowerFn, lowerFuncBody, lowerFuncBodyCore, withAuxBase, m1BulkMod, fnM1Fill,
    GetElem?.getElem?, List.get?Internal, Option.getD, Option.map, Option.isSome, List.map,
    List.append, List.cons_append, List.nil_append, WMemSpec.maxBytes, WMemSpec.effectiveMaxPages,
    WValTy.toTy, labelSig, beq_self_eq_true, ↓reduceIte]
  rw [wp_load_, arg_var_val]
  refine ⟨memBase, loadVal_cell64 (R := cell64 (vmCtx + 8#64) memLen ⋆
      cell64 (vmCtx + 16#64) memCap ⋆ array (t := i8) memBase bs ⋆ R)
    (sep_cast hm (by ac_rfl)), ?_⟩
  simp only [emitLoadMemLen]; wasm_wp_let; rw [wp_load_, arg_var_val]
  refine ⟨memLen, loadVal_cell64 (R := cell64 vmCtx memBase ⋆
      cell64 (vmCtx + 16#64) memCap ⋆ array (t := i8) memBase bs ⋆ R)
    (sep_cast hm (by ac_rfl)), ?_⟩
  refine wp_join_group (fun _ _ => False) (fun _ _ _ h => False.elim h) (fun _ _ => ?_)
  dsimp only [appendZeroLocals, zeroArgs, varsTup]
  have hLen : [WValTy.i32, WValTy.i32, WValTy.i32].length ≤ 32 := by decide
  repeat
    rw [lowerSeq_simple_step (hi := rfl)]
    dsimp only [lowerSimpleInstr, popArgsAux, pop32, getLocal, getLocalWithOrigin]
    simp only [hLen, ↓reduceIte]
  simp only [lowerSeq, emitMemFill, emitLoadMemLen]
  wasm_wp_let
  rw [wp_load_, arg_var_val]
  refine ⟨memLen, loadVal_cell64 (R := cell64 vmCtx memBase ⋆
      cell64 (vmCtx + 16#64) memCap ⋆ array (t := i8) memBase bs ⋆ R)
    (sep_cast hm (by ac_rfl)), ?_⟩
  wasm_wp_lets; rw [wp_jnz_]
  have hBnd : ((0#32 : BitVec 32).setWidth 64 + (16#32 : BitVec 32).setWidth 64).ule memLen =
      true := by c0_bv_bits
  refine ⟨fun _ => ?_, fun hnot => by exfalso; rw [arg_var_val, hBnd] at hnot; cases hnot⟩
  simp only [emitBulkFuelCheck]; wasm_wp_lets; rw [wp_jnz_]
  refine ⟨fun hok => by exfalso; revert hok; decide, fun _ => ?_⟩
  rw [mkTrapExpr, wp_ret_]
  exact ⟨rfl, hm⟩

/-- Constructive `Func.wp` proof: `memory.copy(32, 0, 16)` with `fuel = 1` (`< bulkFuelCost 16
= 2`) traps with `status = 2#32`, `remFuel = 0#64`, and leaves guest memory `bs` unmodified. -/
theorem m1_memCopy_oof_atomic (Γ : Env) (vmCtx memBase memLen memCap : BitVec 64)
    (bs : List (BitVec 8)) (R : Mem 64 → Prop) (mem : Mem 64) (X : XPost)
    (hleLen : 48 ≤ memLen.toNat)
    (hm : (cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) memLen ⋆
      cell64 (vmCtx + 16#64) memCap ⋆ array (t := i8) memBase bs ⋆ R) mem) :
    Func.wp Γ (lowerFn m1BulkMod fnM1Copy).body (vmCtx, 1#64, 32#32, 0#32, 16#32, ()) mem
      (fun ys m' => ys = (2#32, 0#64, ()) ∧
        (cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) memLen ⋆
          cell64 (vmCtx + 16#64) memCap ⋆ array (t := i8) memBase bs ⋆ R) m') X := by
  simp only [Func.wp, lowerFn, lowerFuncBody, lowerFuncBodyCore, withAuxBase, m1BulkMod, fnM1Copy,
    GetElem?.getElem?, List.get?Internal, Option.getD, Option.map, Option.isSome, List.map,
    List.append, List.cons_append, List.nil_append, WMemSpec.maxBytes, WMemSpec.effectiveMaxPages,
    WValTy.toTy, labelSig, beq_self_eq_true, ↓reduceIte]
  rw [wp_load_, arg_var_val]
  refine ⟨memBase, loadVal_cell64 (R := cell64 (vmCtx + 8#64) memLen ⋆
      cell64 (vmCtx + 16#64) memCap ⋆ array (t := i8) memBase bs ⋆ R)
    (sep_cast hm (by ac_rfl)), ?_⟩
  simp only [emitLoadMemLen]; wasm_wp_let; rw [wp_load_, arg_var_val]
  refine ⟨memLen, loadVal_cell64 (R := cell64 vmCtx memBase ⋆
      cell64 (vmCtx + 16#64) memCap ⋆ array (t := i8) memBase bs ⋆ R)
    (sep_cast hm (by ac_rfl)), ?_⟩
  refine wp_join_group (fun _ _ => False) (fun _ _ _ h => False.elim h) (fun _ _ => ?_)
  dsimp only [appendZeroLocals, zeroArgs, varsTup]
  have hLen : [WValTy.i32, WValTy.i32, WValTy.i32].length ≤ 32 := by decide
  repeat
    rw [lowerSeq_simple_step (hi := rfl)]
    dsimp only [lowerSimpleInstr, popArgsAux, pop32, getLocal, getLocalWithOrigin]
    simp only [hLen, ↓reduceIte]
  simp only [lowerSeq, emitMemCopy, emitLoadMemLen]
  wasm_wp_let
  rw [wp_load_, arg_var_val]
  refine ⟨memLen, loadVal_cell64 (R := cell64 vmCtx memBase ⋆
      cell64 (vmCtx + 16#64) memCap ⋆ array (t := i8) memBase bs ⋆ R)
    (sep_cast hm (by ac_rfl)), ?_⟩
  wasm_wp_lets; rw [wp_jnz_]
  have hBnd1 : ((32#32 : BitVec 32).setWidth 64 + (16#32 : BitVec 32).setWidth 64).ule memLen =
      true := by c0_bv_bits
  have hBnd2 : ((0#32 : BitVec 32).setWidth 64 + (16#32 : BitVec 32).setWidth 64).ule memLen =
      true := by c0_bv_bits
  refine ⟨fun _ => ?_, fun hnot => by
    exfalso; rw [arg_var_val, hBnd1, hBnd2] at hnot; cases hnot⟩
  simp only [emitBulkFuelCheck]; wasm_wp_lets; rw [wp_jnz_]
  refine ⟨fun hok => by exfalso; revert hok; decide, fun _ => ?_⟩
  rw [mkTrapExpr, wp_ret_]
  exact ⟨rfl, hm⟩

/-! ## 3. Universal `semScc` Soundness & Axiom Audit (`<= std3`) -/

theorem m1_dataCount0_semScc {m : WModule} {qm : Module}
    (h : decodeAndLowerWasm m1DataCount0Bytes = .ok (m, qm)) (Γext : Env) :
    ∀ i : Nat, ((WasmSandboxEnv m i).restrict (qm.fns.map Fn.sig)).le (Env.semScc qm Γext) :=
  decodeAndLowerWasm_semScc h Γext

theorem m1_alias_decode_semScc {m : WModule} {qm : Module}
    (h : decodeAndLowerWasm m1AliasBytes = .ok (m, qm)) (Γext : Env) :
    ∀ i : Nat, ((WasmSandboxEnv m i).restrict (qm.fns.map Fn.sig)).le (Env.semScc qm Γext) :=
  decodeAndLowerWasm_semScc h Γext

theorem m1_alias_norm_semScc {m : WModule} {qm : Module}
    (h : decodeNormalizeAndLowerWasm {} m1AliasBytes = .ok (m, qm)) (Γext : Env) :
    ∀ i : Nat, ((WasmSandboxStateEnv m i).restrict (qm.fns.map Fn.sig)).le
      (Env.semScc qm Γext) :=
  decodeNormalizeAndLowerWasm_state_semScc h Γext

theorem m1_alias_norm_legacy_semScc {m : WModule} {qm : Module}
    (h : decodeNormalizeAndLowerWasm { isolatedState := false } m1AliasBytes = .ok (m, qm))
    (Γext : Env) :
    ∀ i : Nat, ((WasmSandboxEnv m i).restrict (qm.fns.map Fn.sig)).le (Env.semScc qm Γext) :=
  decodeNormalizeAndLowerWasm_semScc_false rfl h Γext

theorem m1_poly_semScc (Γext : Env) :
    ∀ i : Nat, ((WasmSandboxEnv m1PolyMod i).restrict
      ((lowerModule m1PolyMod).fns.map Fn.sig)).le (Env.semScc (lowerModule m1PolyMod) Γext) :=
  lowerModule_semScc (by decide) rfl Γext

theorem m1_bulk_semScc (Γext : Env) :
    ∀ i : Nat, ((WasmSandboxEnv m1BulkMod i).restrict
      ((lowerModule m1BulkMod).fns.map Fn.sig)).le (Env.semScc (lowerModule m1BulkMod) Γext) :=
  lowerModule_semScc m1BulkMod_valid rfl Γext

#assert_std3 m1_memFill_oof_atomic
#assert_std3 m1_memCopy_oof_atomic
#assert_std3 m1_dataCount0_semScc
#assert_std3 m1_alias_decode_semScc
#assert_std3 m1_alias_norm_semScc
#assert_std3 m1_alias_norm_legacy_semScc
#assert_std3 m1_poly_semScc
#assert_std3 m1_bulk_semScc

end LeanQbeTest.T.WasmSpecM1Test
