module

import LeanQbe.T.Logic.BvBits
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Wasm.Safety
meta import LeanQbe.T.Logic.BvBitsTactics
import LeanQbe.T.MainCertProof
import LeanQbe.T.MainCertScc
import LeanQbe.T.MainFlat
import LeanQbe.T.Driver
import LeanQbeTest.T.WasmCertKit
import LeanQbeTest.T.WasmBulkMemTest
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Wasm.Safety
meta import LeanQbe.T.MainFlat
meta import LeanQbe.T.Driver
meta import LeanQbe.T.Module
meta import LeanQbeTest.T.WasmCertKit

/-!
# Strict Checked-Mode Bounds Optimization Tests (`WasmCheckedOptTest`)

Verifies V3 strict checked-mode bounds optimization in `LeanQbe.T.Wasm.{BulkLower,Lower,Safety}`:
1. **Structural bounds-check coalescing (`#guard`)**:
   - Ascending struct-field loads + stores (`4` loads + `2` stores from `local 0`) collapse to `1`
     bounds check (`2` `cmp .ule i64` ops = 1 entry-snapshot fast-path + 1 cold reload slow-path).
   - Descending struct-field stores (`4` stores `off = 24, 16, 8, 0`) collapse to `1` bounds check.
   - Constant-base shadow-stack accesses (`spSlot = 1020`) across structured control flow collapse
     to `1` bounds check.
   - `local.tee` tags origin and coalesces adjacent loads (`2` loads -> `1` check).
   - Loop-invariant local bounds survive `loop` entry (`0` bounds checks inside the loop body).
   - `local.set` properly invalidates `checkedMax` and clears stale stack origins (`2` checks).
   - **R1 local-copy bound inheritance**: `local.get p; load; local.get p; local.set q; local.get q;
     load` (and `local.tee`/chained copies) inherits `p`'s proven bound onto `q` (`1` check), while
     exceeding `p`'s bound or overwriting `q` re-checks (`2` checks).
2. **Strict Wasm `.checked` semantics (`Func.wp` proofs)**:
   - OOB struct accesses still trap with `status = 1#32` and `mem' = mem`.
   - `local.set` invalidation traps with `status = 1#32` when reassigned to an OOB pointer.
   - R1 copy-inherited bound re-checks and traps cleanly when offset exceeds `p`'s bound or `q`
     is overwritten with an OOB pointer.
   - Adversarial stack-origin reuse (`local.get 0; i32.const 0; local.set 0; local.get 0; load;
     drop; load`) traps with `status = 1#32`.
   - Post-`memory.grow` access at the newly grown page misses the `ml0` fast-path and succeeds via
     the cold `[vmCtx + 8]` reload slow path without false-trapping.
3. **Dual-arch compilation (`x64` & `aarch64`) & universal safety (`<= std3`)**:
   - `compileModuleFlat`, `wasmCheckCompile`, `wasmCheckBudgetRecCompile` pass on both targets.
   - `lowerModule_wf`, `lowerModule_semScc`, `wasm_preserves_host_mem` hold with `<= std3` axioms.

This module imports neither `Kraken.X64` nor `Kraken.AArch64`.
-/

set_option autoImplicit false

section

namespace LeanQbeTest.T.WasmCheckedOptTest

open LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.LinkScc LeanQbe.T.BvBits
open LeanQbeTest.T.WasmBulkMemTest

/-! ## 1. Test Functions & Module -/

/-- 4 ascending `i32.load`s (`0, 4, 8, 12`) + 2 `i32.store`s (`0, 8`) from `local 0`. -/
def fnStructAscending : WFunc :=
  { name := "struct_asc"
    typeIdx := 0
    locals := []
    body :=
      [ .local_get 0, .load .i32 .w32 false { offset := 0 }
      , .local_get 0, .load .i32 .w32 false { offset := 4 }
      , .binop .i32 .add
      , .local_get 0, .load .i32 .w32 false { offset := 8 }
      , .binop .i32 .add
      , .local_get 0, .load .i32 .w32 false { offset := 12 }
      , .binop .i32 .add
      , .local_get 0, .local_get 1, .store .i32 .w32 { offset := 0 }
      , .local_get 0, .local_get 1, .store .i32 .w32 { offset := 8 }
      ] }

/-- 4 descending `i64.store`s (`24, 16, 8, 0`) from `local 0`. -/
def fnStructDescending : WFunc :=
  { name := "struct_desc"
    typeIdx := 1
    locals := []
    body :=
      [ .local_get 0, .i64_const 1#64, .store .i64 .w64 { offset := 24 }
      , .local_get 0, .i64_const 2#64, .store .i64 .w64 { offset := 16 }
      , .local_get 0, .i64_const 3#64, .store .i64 .w64 { offset := 8 }
      , .local_get 0, .i64_const 4#64, .store .i64 .w64 { offset := 0 }
      ] }

/-- Constant-base shadow-stack (`spSlot = 1020`) accessed in prologue, `if_`, and epilogue. -/
def fnConstShadowStack : WFunc :=
  { name := "const_shadow_sp"
    typeIdx := 0
    locals := []
    body :=
      [ .i32_const 1020#32, .load .i32 .w32 false { offset := 0 }
      , .local_get 0
      , .if_ (.val .i32)
          [ .i32_const 1020#32, .load .i32 .w32 false { offset := 0 } ]
          [ .i32_const 0#32 ]
      , .binop .i32 .add
      , .i32_const 1020#32, .local_get 1, .store .i32 .w32 { offset := 0 }
      ] }

/-- `local.set 0` invalidates `checkedMax` for local `0` before the second load. -/
def fnLocalSetInvalidates : WFunc :=
  { name := "local_set_inv"
    typeIdx := 0
    locals := []
    body :=
      [ .local_get 0, .load .i32 .w32 false { offset := 8 }, .drop
      , .local_get 1, .local_set 0
      , .local_get 0, .load .i32 .w32 false { offset := 0 }
      ] }

/-- `local.tee 1` tags origin `1` and coalesces adjacent loads at offsets `0` and `4`. -/
def fnTeeCoalesce : WFunc :=
  { name := "tee_coalesce"
    typeIdx := 0
    locals := []
    body :=
      [ .local_get 0, .i32_const 4#32, .binop .i32 .add, .local_tee 1
      , .load .i32 .w32 false { offset := 0 }
      , .local_get 1, .load .i32 .w32 false { offset := 4 }
      , .binop .i32 .add
      ] }

/-- Pre-loop bound on unmodified `local 0` eliminates all bounds checks inside the `loop`. -/
def fnLoopInvLocal : WFunc :=
  { name := "loop_inv_local"
    typeIdx := 0
    locals := [.i32]
    body :=
      [ .local_get 0, .load .i32 .w32 false { offset := 12 }, .drop
      , .loop .empty
          [ .local_get 0, .load .i32 .w32 false { offset := 0 }
          , .local_get 0, .load .i32 .w32 false { offset := 8 }
          , .binop .i32 .add
          , .local_get 2, .binop .i32 .add, .local_set 2
          , .local_get 1, .i32_const 1#32, .binop .i32 .sub, .local_tee 1
          , .br_if 0
          ]
      , .local_get 2
      ] }

/-- Adversarial stack-origin test: pushes `local 0` (potentially OOB), overwrites `local 0 := 0`,
loads `[0..4)` (populating `(0, 4)`), then loads from the old stacked value. -/
def fnStackOriginInvalidate : WFunc :=
  { name := "stack_origin_inv"
    typeIdx := 0
    locals := []
    body :=
      [ .local_get 0
      , .i32_const 0#32, .local_set 0
      , .local_get 0, .load .i32 .w32 false { offset := 0 }, .drop
      , .load .i32 .w32 false { offset := 0 }
      ] }

/-- Grows memory by 1 page then loads `[65536..65540)` (misses entry `ml0 = 65536` fast path,
succeeds via cold `[vmCtx + 8]` reload slow path). -/
def fnGrowThenAccess : WFunc :=
  { name := "grow_then_access"
    typeIdx := 2
    locals := []
    body :=
      [ .i32_const 1#32, .memory_grow, .drop
      , .i32_const 65536#32, .load .i32 .w32 false { offset := 0 }
      ] }

/-- R1 copy inheritance: `local.get 0; load +0; local.get 0; local.set 1; local.get 1; load +0`
eliminates the second bounds check (`1` check total). -/
def fnLocalCopyCoalesce : WFunc :=
  { name := "local_copy_coalesce"
    typeIdx := 0
    locals := []
    body :=
      [ .local_get 0, .load .i32 .w32 false { offset := 0 }
      , .local_get 0, .local_set 1
      , .local_get 1, .load .i32 .w32 false { offset := 0 }
      , .binop .i32 .add
      ] }

/-- R1 `local.tee` + chained local copy inheritance (`0 -> 1 -> 2`): all 3 loads collapse to `1`
bounds check. -/
def fnLocalCopyTeeChain : WFunc :=
  { name := "local_copy_tee_chain"
    typeIdx := 0
    locals := [.i32]
    body :=
      [ .local_get 0, .load .i32 .w32 false { offset := 8 }
      , .local_get 0, .local_tee 1
      , .load .i32 .w32 false { offset := 4 }
      , .binop .i32 .add
      , .local_get 1, .local_set 2
      , .local_get 2, .load .i32 .w32 false { offset := 0 }
      , .binop .i32 .add
      ] }

/-- R1 bound check: `local.set 1` inherits `4` from `0` (skipping the `+0` check), while the
trailing `load +4` (`8 > 4`) exceeds `0`'s proven bound and re-checks (`2` checks total). -/
def fnLocalCopyExceedsBound : WFunc :=
  { name := "local_copy_exceeds"
    typeIdx := 0
    locals := []
    body :=
      [ .local_get 0, .load .i32 .w32 false { offset := 0 }
      , .local_get 0, .local_set 1
      , .local_get 1, .load .i32 .w32 false { offset := 0 }
      , .binop .i32 .add
      , .local_get 1, .load .i32 .w32 false { offset := 4 }
      , .binop .i32 .add
      ] }

/-- R1 overwrite invalidation: `local.set 1` inherits `0`'s bound (skipping the second load), then
`local.get 2; local.set 1` overwrites `1` with unvalidated `2`, forcing a re-check (`2` checks). -/
def fnLocalCopyThenOverwrite : WFunc :=
  { name := "local_copy_overwrite"
    typeIdx := 3
    locals := []
    body :=
      [ .local_get 0, .load .i32 .w32 false { offset := 0 }
      , .local_get 0, .local_set 1
      , .local_get 1, .load .i32 .w32 false { offset := 0 }
      , .binop .i32 .add
      , .local_get 2, .local_set 1
      , .local_get 1, .load .i32 .w32 false { offset := 0 }
      , .binop .i32 .add
      ] }

/-- Combined V3 checked-mode test module. -/
def checkedOptMod : WModule :=
  { types :=
      [ { params := [.i32, .i32], results := [.i32] }
      , { params := [.i32], results := [] }
      , { params := [], results := [.i32] }
      , { params := [.i32, .i32, .i32], results := [.i32] } ]
    funcs :=
      [ fnStructAscending, fnStructDescending, fnConstShadowStack, fnLocalSetInvalidates
      , fnTeeCoalesce, fnLoopInvLocal, fnStackOriginInvalidate, fnGrowThenAccess
      , fnLocalCopyCoalesce, fnLocalCopyTeeChain, fnLocalCopyExceedsBound
      , fnLocalCopyThenOverwrite ]
    memory := some { initPages := 1, maxPages := some 4 }
    globals := [] }

/-- Lowered `LeanQbe.T.Module` produced by `lowerModule checkedOptMod`. -/
def checkedOptQbe : Module := lowerModule checkedOptMod

/-! ## 2. Structural Bounds-Check Reduction `#guard`s -/

private def isUle64Code {ins outs : List Ty} : OpCode ins outs → Nat
  | .cmp .ule (.bits 64) => 1
  | _ => 0

mutual
/-- Count `cmp .ule i64` ops in a lowered `TFlat` term (each `emitMemBounds` emits exactly `2`:
1 entry-snapshot `ml0` fast-path compare + 1 cold `[vmCtx + 8]` reload slow-path compare). -/
def countUle64 {rs : List Ty} : TFlat rs → Nat
  | .let_ (.mk code _) k => isUle64Code code + countUle64 k
  | .load _ _ k => countUle64 k
  | .store _ _ k => countUle64 k
  | .call _ _ _ k _ => countUle64 k
  | .jnz _ t e => countUle64 t + countUle64 e
  | .jump _ _ => 0
  | .ret _ => 0
  | .exit _ _ => 0
  | .hlt => 0
  | .group bodies k => countBlocksUle64 bodies + countUle64 k
  | .roAddr _ k | .fnAddr _ k | .callTable _ _ _ _ k | .callInd _ _ _ k => countUle64 k
  | .stackalloc _ _ _ body k => countUle64 body + countUle64 k

/-- Count `cmp .ule i64` ops across `TBlocks`. -/
def countBlocksUle64 {rs : List Ty} : {sig : List (List Ty)} → TBlocks rs sig → Nat
  | _, .nil => 0
  | _, .cons b bs => countUle64 b + countBlocksUle64 bs
end

private def fnBoundsChecks (f : WFunc) : Nat :=
  countUle64 (Driver.toFlatFn (lowerFn checkedOptMod f)).body / 2

-- 6 ascending loads+stores from local 0 -> 1 bounds check (2 `cmp .ule i64` = fast + cold slow).
#guard countUle64 (Driver.toFlatFn (lowerFn checkedOptMod fnStructAscending)).body == 2
#guard fnBoundsChecks fnStructAscending == 1

-- 4 descending i64 stores from local 0 -> 1 bounds check.
#guard countUle64 (Driver.toFlatFn (lowerFn checkedOptMod fnStructDescending)).body == 2
#guard fnBoundsChecks fnStructDescending == 1

-- 3 constant-base accesses (spSlot = 1020) across `if_` -> 1 bounds check.
#guard countUle64 (Driver.toFlatFn (lowerFn checkedOptMod fnConstShadowStack)).body == 2
#guard fnBoundsChecks fnConstShadowStack == 1

-- `local.set 0` MUST invalidate `checkedMax` -> 2 bounds checks.
#guard countUle64 (Driver.toFlatFn (lowerFn checkedOptMod fnLocalSetInvalidates)).body == 4
#guard fnBoundsChecks fnLocalSetInvalidates == 2

-- `local.tee 1` + adjacent loads -> 1 bounds check.
#guard countUle64 (Driver.toFlatFn (lowerFn checkedOptMod fnTeeCoalesce)).body == 2
#guard fnBoundsChecks fnTeeCoalesce == 1

-- Loop-invariant local 0 checked before loop -> 1 bounds check total (0 inside the loop).
#guard countUle64 (Driver.toFlatFn (lowerFn checkedOptMod fnLoopInvLocal)).body == 2
#guard fnBoundsChecks fnLoopInvLocal == 1

-- Adversarial stale stack-origin after `local.set 0` MUST NOT skip check -> 2 bounds checks.
#guard countUle64 (Driver.toFlatFn (lowerFn checkedOptMod fnStackOriginInvalidate)).body == 4
#guard fnBoundsChecks fnStackOriginInvalidate == 2

-- R1: `local.get 0; load; local.get 0; local.set 1; local.get 1; load` -> 1 bounds check.
#guard countUle64 (Driver.toFlatFn (lowerFn checkedOptMod fnLocalCopyCoalesce)).body == 2
#guard fnBoundsChecks fnLocalCopyCoalesce == 1

-- R1: `local.tee 1` + chained `local.set 2` -> 1 bounds check across 3 loads.
#guard countUle64 (Driver.toFlatFn (lowerFn checkedOptMod fnLocalCopyTeeChain)).body == 2
#guard fnBoundsChecks fnLocalCopyTeeChain == 1

-- R1: offset exceeding inherited bound (`8 > 4`) MUST re-check -> 2 bounds checks.
#guard countUle64 (Driver.toFlatFn (lowerFn checkedOptMod fnLocalCopyExceedsBound)).body == 4
#guard fnBoundsChecks fnLocalCopyExceedsBound == 2

-- R1: overwriting `q` (`local.get 2; local.set 1`) MUST invalidate and re-check -> 2 bounds checks.
#guard countUle64 (Driver.toFlatFn (lowerFn checkedOptMod fnLocalCopyThenOverwrite)).body == 4
#guard fnBoundsChecks fnLocalCopyThenOverwrite == 2

/-! ## 3. Constructive `Func.wp` Strict-Semantics Proofs -/

private theorem ule64_false_of_lt {a b : BitVec 64} (h : b.toNat < a.toNat) :
    a.ule b = false := by c0_bv_bits

private theorem ule64_true_of_le {a b : BitVec 64} (h : a.toNat ≤ b.toNat) :
    a.ule b = true := by c0_bv_bits

/-- OOB struct access (`idx = 65528`, `memLen = 65536`: fields at `+0` and `+4` are in-bounds
while `+8` and `+12` are OOB) traps cleanly with `status = 1#32` and `mem' = mem`. -/
theorem checkedOpt_oob_still_traps (Γ : Env) (vmCtx memBase fuel : BitVec 64)
    (val : BitVec 32) (R : Mem 64 → Prop) (mem : Mem 64) (X : XPost)
    (hm : WasmMemInv true vmCtx memBase 65536#64 65536#64 R mem) :
    Func.wp Γ (lowerFn checkedOptMod fnStructAscending).body
      (vmCtx, fuel, 65528#32, val, ()) mem
      (fun ys m' => ys = (1#32, fuel, 0#32, ()) ∧ m' = mem ∧
        WasmMemInv true vmCtx memBase 65536#64 65536#64 R m') X := by
  simp only [Func.wp, lowerFn, lowerFuncBody, lowerFuncBodyCore, withAuxBase, checkedOptMod,
    fnStructAscending, GetElem?.getElem?, List.get?Internal, Option.getD, Option.map,
    Option.isSome, List.map, List.append, List.cons_append, List.nil_append, WMemSpec.maxBytes,
    WMemSpec.effectiveMaxPages, WValTy.toTy, beq_self_eq_true, ↓reduceIte]
  rw [wp_load_, arg_var_val]; refine ⟨memBase, loadVal_cell64 hm.focus_base, ?_⟩
  refine emitLoadMemLen_wp (.var vmCtx) rfl hm _ ?_
  refine wp_join_group (fun _ _ => False) (fun _ _ _ h => False.elim h) (fun _ _ => ?_)
  dsimp only [appendZeroLocals, zeroArgs, varsTup]
  have hLen : [WValTy.i32, WValTy.i32].length ≤ 32 := by decide
  rw [lowerSeq_simple_step (hi := rfl)]
  simp only [hLen, ↓reduceIte]; dsimp only [lowerSimpleInstr]
  simp only [getLocal, getLocalWithOrigin]
  rw [lowerSeq_simple_step (hi := rfl)]
  have hVal : (true && validateLoad WValTy.i32 WMemWidth.w32 false) = true := by decide
  simp only [hLen, ↓reduceIte]; dsimp only [lowerSimpleInstr]
  simp only [hVal, ↓reduceIte, pop32WithOrigin, emitMemAccess,
    CheckedBnd.lookupLocal, lookupLocalAux, WMemWidth.bytes, List.map]
  have hScan : scanFutureMaxEnd [WValTy.i32, WValTy.i32] (.local_ 0) 32 [none]
      [WInstr.local_get 0, WInstr.load WValTy.i32 WMemWidth.w32 false { offset := 4 },
        WInstr.binop WValTy.i32 WBinOp.add, WInstr.local_get 0,
        WInstr.load WValTy.i32 WMemWidth.w32 false { offset := 8 },
        WInstr.binop WValTy.i32 WBinOp.add, WInstr.local_get 0,
        WInstr.load WValTy.i32 WMemWidth.w32 false { offset := 12 },
        WInstr.binop WValTy.i32 WBinOp.add, WInstr.local_get 0, WInstr.local_get 1,
        WInstr.store WValTy.i32 WMemWidth.w32 { }, WInstr.local_get 0, WInstr.local_get 1,
        WInstr.store WValTy.i32 WMemWidth.w32 { offset := 8 }] 4 = 16 := by decide
  simp only [show UInt32.toNat 0 + 4 = 4 by decide, show ¬(4 ≤ 0) by decide, ↓reduceIte,
    hScan, emitMemBounds]
  wasm_wp_lets
  refine wp_join_group (fun _ _ => False) (fun _ _ _ h => False.elim h) (fun _ _ => ?_)
  wasm_wp_let; rw [wp_jnz_]
  refine ⟨fun h => by simp at h, fun _ => ?_⟩
  refine emitLoadMemLen_wp (.var vmCtx) rfl hm _ ?_; wasm_wp_let; rw [wp_jnz_]
  refine ⟨fun h => by simp at h, fun _ => ?_⟩
  simp only [mkTrapExpr]; rw [wp_ret_]; exact ⟨rfl, rfl, hm⟩

/-- `local.set 0` invalidation: after in-bounds `load [0 + 8]` populates `(0, 12)` in `checkedMax`,
`local.set 0 := 65536` invalidates `0`, so the subsequent `load [local 0 + 0]` traps `status = 1#32`
with `mem' = mem`. -/
theorem checkedOpt_localSet_oob_traps (Γ : Env) (vmCtx memBase fuel : BitVec 64)
    (R : Mem 64 → Prop) (mem : Mem 64) (X : XPost)
    (hm : WasmMemInv true vmCtx memBase 65536#64 65536#64 R mem) :
    Func.wp Γ (lowerFn checkedOptMod fnLocalSetInvalidates).body
      (vmCtx, fuel, 0#32, 65536#32, ()) mem
      (fun ys m' => ys = (1#32, fuel, 0#32, ()) ∧ m' = mem ∧
        WasmMemInv true vmCtx memBase 65536#64 65536#64 R m') X := by
  simp only [Func.wp, lowerFn, lowerFuncBody, lowerFuncBodyCore, withAuxBase, checkedOptMod,
    fnLocalSetInvalidates, GetElem?.getElem?, List.get?Internal, Option.getD, Option.map,
    Option.isSome, List.map, List.append, List.cons_append, List.nil_append, WMemSpec.maxBytes,
    WMemSpec.effectiveMaxPages, WValTy.toTy, labelSig, beq_self_eq_true, ↓reduceIte]
  rw [wp_load_, arg_var_val]; refine ⟨memBase, loadVal_cell64 hm.focus_base, ?_⟩
  refine emitLoadMemLen_wp (.var vmCtx) rfl hm _ ?_
  refine wp_join_group (fun _ _ => False) (fun _ _ _ h => False.elim h) (fun _ _ => ?_)
  dsimp only [appendZeroLocals, zeroArgs, varsTup]
  have hLen : [WValTy.i32, WValTy.i32].length ≤ 32 := by decide
  rw [lowerSeq_simple_step (hi := rfl)]
  simp only [hLen, ↓reduceIte]; dsimp only [lowerSimpleInstr]
  simp only [getLocal, getLocalWithOrigin]
  rw [lowerSeq_simple_step (hi := rfl)]
  have hVal : (true && validateLoad WValTy.i32 WMemWidth.w32 false) = true := by decide
  simp only [hLen, ↓reduceIte]; dsimp only [lowerSimpleInstr]
  simp only [hVal, ↓reduceIte, pop32WithOrigin, emitMemAccess,
    CheckedBnd.lookupLocal, lookupLocalAux, WMemWidth.bytes, List.map]
  have hScan1 : scanFutureMaxEnd [WValTy.i32, WValTy.i32] (.local_ 0) 32 [none]
      [WInstr.drop, WInstr.local_get 1, WInstr.local_set 0, WInstr.local_get 0,
        WInstr.load WValTy.i32 WMemWidth.w32 false { offset := 0 }] 12 = 12 := by decide
  simp only [show UInt32.toNat 8 + 4 = 12 by decide, show ¬(12 ≤ 0) by decide, ↓reduceIte,
    hScan1, emitMemBounds]
  wasm_wp_lets
  refine wp_join_group (fun _ m' => m' = mem) (fun _ _ m' hmEq => ?_) (fun jOk hjOk => ?_)
  · subst hmEq; dsimp only [Blocks.get_here]; wasm_wp_lets
    have hload := hm.load_w .w32 (ea := 8) (by decide)
    rcases hload with ⟨raw, hraw⟩
    rw [wp_load_, arg_var_val]
    refine ⟨raw, by simpa [(by decide : ((0#32 : BitVec 32).setWidth 64 + BitVec.ofNat 64 8) =
      BitVec.ofNat 64 8)] using hraw, ?_⟩
    simp only [emitLoadCast, SVal.ofArg]
    repeat (
      rw [lowerSeq_simple_step (hi := rfl)]
      simp only [hLen, ↓reduceIte]
      dsimp only [lowerSimpleInstr]
      try simp only [getLocal, getLocalWithOrigin, setLocal, clearStkOrigin, CheckedBnd.copyOnSet,
        CheckedBnd.lookupLocal, lookupLocalAux, CheckedBnd.invalidate, invalidateLocalAux,
        recordLocalAux, beq_self_eq_true, show (0 == 1) = false by decide,
        show (1 == 0) = false by decide, Bool.false_eq_true, show ¬(0 < 0) by decide, ↓reduceIte])
    simp only [hVal, ↓reduceIte, pop32WithOrigin, emitMemAccess, CheckedBnd.lookupLocal,
      lookupLocalAux, WMemWidth.bytes, List.map, show UInt32.toNat 0 + 4 = 4 by decide,
      show ¬(4 ≤ 0) by decide]
    dsimp only [scanFutureMaxEnd]
    simp only [emitMemBounds]
    wasm_wp_lets
    refine wp_join_group (fun _ _ => False) (fun _ _ _ h => False.elim h) (fun _ _ => ?_)
    wasm_wp_let; rw [wp_jnz_]
    refine ⟨fun h => by simp at h, fun _ => ?_⟩
    refine emitLoadMemLen_wp (.var vmCtx) rfl hm _ ?_; wasm_wp_let; rw [wp_jnz_]
    refine ⟨fun h => by simp at h, fun _ => ?_⟩
    simp only [mkTrapExpr]; rw [wp_ret_]; exact ⟨rfl, rfl, hm⟩
  · wasm_wp_let; rw [wp_jnz_]
    refine ⟨fun _ => by rw [wp_jump_]; exact hjOk () mem rfl,
      fun h => by simp at h⟩

/-- Adversarial stack-origin invalidation: pushing `local 0 = 65536` (OOB), overwriting
`local 0 := 0`, loading `[0..4)` in-bounds, and then loading from the old stacked value STILL traps
with `status = 1#32` and `mem' = mem`. -/
theorem checkedOpt_stackOrigin_oob_traps (Γ : Env) (vmCtx memBase fuel : BitVec 64)
    (val : BitVec 32) (R : Mem 64 → Prop) (mem : Mem 64) (X : XPost)
    (hm : WasmMemInv true vmCtx memBase 65536#64 65536#64 R mem) :
    Func.wp Γ (lowerFn checkedOptMod fnStackOriginInvalidate).body
      (vmCtx, fuel, 65536#32, val, ()) mem
      (fun ys m' => ys = (1#32, fuel, 0#32, ()) ∧ m' = mem ∧
        WasmMemInv true vmCtx memBase 65536#64 65536#64 R m') X := by
  simp only [Func.wp, lowerFn, lowerFuncBody, lowerFuncBodyCore, withAuxBase, checkedOptMod,
    fnStackOriginInvalidate, GetElem?.getElem?, List.get?Internal, Option.getD, Option.map,
    Option.isSome, List.map, List.append, List.cons_append, List.nil_append, WMemSpec.maxBytes,
    WMemSpec.effectiveMaxPages, WValTy.toTy, labelSig, beq_self_eq_true, ↓reduceIte]
  rw [wp_load_, arg_var_val]; refine ⟨memBase, loadVal_cell64 hm.focus_base, ?_⟩
  refine emitLoadMemLen_wp (.var vmCtx) rfl hm _ ?_
  refine wp_join_group (fun _ _ => False) (fun _ _ _ h => False.elim h) (fun _ _ => ?_)
  dsimp only [appendZeroLocals, zeroArgs, varsTup]
  have hLen : [WValTy.i32, WValTy.i32].length ≤ 32 := by decide
  repeat (
    rw [lowerSeq_simple_step (hi := rfl)]
    simp only [hLen, ↓reduceIte]
    dsimp only [lowerSimpleInstr]
    try simp only [getLocal, getLocalWithOrigin, setLocal, clearStkOrigin, CheckedBnd.copyOnSet,
      CheckedBnd.invalidate, invalidateLocalAux, beq_self_eq_true, show ¬(0 < 0) by decide,
      ↓reduceIte])
  have hVal : (true && validateLoad WValTy.i32 WMemWidth.w32 false) = true := by decide
  simp only [hVal, ↓reduceIte, pop32WithOrigin, emitMemAccess, WMemWidth.bytes, List.map,
    SVal.bndTarget]
  have hScan : scanFutureMaxEnd [WValTy.i32, WValTy.i32] (.const 0#32) 32 [none, none]
      [WInstr.drop, WInstr.load WValTy.i32 WMemWidth.w32 false { offset := 0 }] 4 = 4 := by decide
  simp only [show UInt32.toNat 0 + 4 = 4 by decide,
    show ¬((0#32 : BitVec 32).toNat + 4 ≤ 0) by decide, ↓reduceIte, hScan, emitMemBounds]
  wasm_wp_lets
  refine wp_join_group (fun _ m' => m' = mem) (fun _ _ m' hmEq => ?_) (fun jOk hjOk => ?_)
  · subst hmEq; dsimp only [Blocks.get_here]; wasm_wp_lets
    rcases hm.load_w .w32 (ea := 0) (by decide) with ⟨raw, hraw⟩
    rw [wp_load_, arg_var_val]
    refine ⟨raw, by simpa [(by decide : ((0#32 : BitVec 32).setWidth 64 + BitVec.ofNat 64 0) =
      BitVec.ofNat 64 0)] using hraw, ?_⟩
    simp only [emitLoadCast, SVal.ofArg]
    rw [lowerSeq_simple_step (hi := rfl)]
    simp only [hLen, ↓reduceIte]; dsimp only [lowerSimpleInstr]
    rw [lowerSeq_simple_step (hi := rfl)]
    simp only [hLen, ↓reduceIte]; dsimp only [lowerSimpleInstr]
    simp only [hVal, ↓reduceIte, pop32WithOrigin, emitMemAccess,
      WMemWidth.bytes, show UInt32.toNat 0 + 4 = 4 by decide, emitMemBounds]
    wasm_wp_lets
    refine wp_join_group (fun _ _ => False) (fun _ _ _ h => False.elim h) (fun _ _ => ?_)
    wasm_wp_let; rw [wp_jnz_]
    refine ⟨fun h => by simp at h, fun _ => ?_⟩
    refine emitLoadMemLen_wp (.var vmCtx) rfl hm _ ?_; wasm_wp_let; rw [wp_jnz_]
    refine ⟨fun h => by simp at h, fun _ => ?_⟩
    simp only [mkTrapExpr]; rw [wp_ret_]; exact ⟨rfl, rfl, hm⟩
  · wasm_wp_let; rw [wp_jnz_]
    refine ⟨fun _ => by rw [wp_jump_]; exact hjOk () mem rfl,
      fun h => by simp at h⟩

/-- Post-`memory.grow` slow-path check: entering with `memLen = 65536`, `memCap = 131072`,
`memory.grow 1` grows live length to `131072` (zero-initializing page 1), and the subsequent load
at `65536` misses entry snapshot `ml0 = 65536`, reloads `curLen = 131072` on the cold slow path,
and SUCCEEDS with `status = 0#32` and zero-initialized value `0#32` (never false-trapping!). -/
theorem checkedOpt_grow_slowpath_succeeds (Γ : Env) (vmCtx memBase fuel : BitVec 64)
    (oldWs : List (BitVec 64)) (hlen : oldWs.length = 8192) (R : Mem 64 → Prop) (mem : Mem 64)
    (X : XPost) (hf : 1 ≤ fuel.toNat)
    (hm : (cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) 65536#64 ⋆
      cell64 (vmCtx + 16#64) 131072#64 ⋆ region memBase 65536 ⋆
      array64 (memBase + 65536#64) oldWs ⋆ R) mem) :
    Func.wp Γ (lowerFn checkedOptMod fnGrowThenAccess).body (vmCtx, fuel, ()) mem
      (fun ys m' => ys = (0#32, fuel - 1#64, 0#32, ()) ∧
        (cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) 131072#64 ⋆
          cell64 (vmCtx + 16#64) 131072#64 ⋆ region memBase 65536 ⋆
          array64 (memBase + 65536#64) (List.replicate 8192 0#64) ⋆ R) m') X := by
  simp only [Func.wp, lowerFn, lowerFuncBody, lowerFuncBodyCore, withAuxBase, checkedOptMod,
    fnGrowThenAccess, GetElem?.getElem?, List.get?Internal, Option.getD, Option.map, Option.isSome,
    List.map, List.append, List.cons_append, List.nil_append, WMemSpec.maxBytes,
    WMemSpec.effectiveMaxPages, WValTy.toTy, beq_self_eq_true, ↓reduceIte]
  rw [wp_load_, arg_var_val]
  refine ⟨memBase, loadVal_cell64 (R := cell64 (vmCtx + 8#64) 65536#64 ⋆
      cell64 (vmCtx + 16#64) 131072#64 ⋆ region memBase 65536 ⋆
      array64 (memBase + 65536#64) oldWs ⋆ R) (sep_cast hm (by ac_rfl)), ?_⟩
  simp only [emitLoadMemLen]; wasm_wp_let; rw [wp_load_, arg_var_val]
  refine ⟨65536#64, loadVal_cell64 (R := cell64 vmCtx memBase ⋆
      cell64 (vmCtx + 16#64) 131072#64 ⋆ region memBase 65536 ⋆
      array64 (memBase + 65536#64) oldWs ⋆ R) (sep_cast hm (by ac_rfl)), ?_⟩
  refine wp_join_group (fun _ _ => False) (fun _ _ _ h => False.elim h) (fun _ _ => ?_)
  dsimp only [appendZeroLocals, zeroArgs, varsTup]
  have hLen : ([] : List WValTy).length ≤ 32 := by decide
  rw [lowerSeq_simple_step (hi := rfl)]
  simp only [hLen, ↓reduceIte]; dsimp only [lowerSimpleInstr]
  rw [lowerSeq_simple_step (hi := rfl)]
  simp only [hLen, ↓reduceIte]; dsimp only [lowerSimpleInstr]
  simp only [pop32, ↓reduceIte, emitMemGrow]
  let PostMem : Mem 64 → Prop := cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) 131072#64 ⋆
    cell64 (vmCtx + 16#64) 131072#64 ⋆ region memBase 65536 ⋆
    array64 (memBase + 65536#64) (List.replicate 8192 0#64) ⋆ R
  refine wp_join_group (fun xs m' => xs.1 = fuel - 1#64 ∧ PostMem m')
    (fun _ ⟨fD, rD, ⟨⟩⟩ m' ⟨hfEq, hmGrown⟩ => ?_) (fun jDone hjDone => ?_)
  · subst hfEq; dsimp only [Blocks.get_here]
    rw [lowerSeq_simple_step (hi := rfl)]
    simp only [hLen, ↓reduceIte]; dsimp only [lowerSimpleInstr]
    rw [lowerSeq_simple_step (hi := rfl)]
    simp only [hLen, ↓reduceIte]; dsimp only [lowerSimpleInstr]
    rw [lowerSeq_simple_step (hi := rfl)]
    have hVal : (true && validateLoad WValTy.i32 WMemWidth.w32 false) = true := by decide
    simp only [hLen, ↓reduceIte]; dsimp only [lowerSimpleInstr]
    simp only [hVal, ↓reduceIte, pop32WithOrigin, emitMemAccess,
      WMemWidth.bytes, show UInt32.toNat 0 + 4 = 4 by decide,
      show ¬((65536#32 : BitVec 32).toNat + 4 ≤ 0) by decide]
    dsimp only [scanFutureMaxEnd]
    simp only [emitMemBounds]
    wasm_wp_lets
    refine wp_join_group (fun _ m'' => m'' = m') (fun _ _ m'' hmEq => ?_) (fun jOk hjOk => ?_)
    · cases hmEq; dsimp only [Blocks.get_here]; wasm_wp_lets
      have hArr := sep_cast hmGrown (by ac_rfl :
        (cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) 131072#64 ⋆
          cell64 (vmCtx + 16#64) 131072#64 ⋆ region memBase 65536 ⋆
          array64 (memBase + 65536#64) (List.replicate 8192 0#64) ⋆ R) =
        (array64 (memBase + 65536#64) (List.replicate 8192 0#64) ⋆
          (cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) 131072#64 ⋆
            cell64 (vmCtx + 16#64) 131072#64 ⋆ region memBase 65536 ⋆ R)))
      rw [show List.replicate 8192 0#64 = 0#64 :: List.replicate 8191 0#64 from rfl,
        array64_cons] at hArr
      have hcell0 : (cell64 (memBase + 65536#64) 0#64 ⋆
          (array64 (memBase + 65536#64 + 8#64) (List.replicate 8191 0#64) ⋆
            (cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) 131072#64 ⋆
              cell64 (vmCtx + 16#64) 131072#64 ⋆ region memBase 65536 ⋆ R))) m' :=
        sep_cast hArr (by ac_rfl)
      have hbytes0 : (bytes (memBase + 65536#64) (Int.toBytes 8 (0#64 : BitVec 64).toInt) ⋆
          (array64 (memBase + 65536#64 + 8#64) (List.replicate 8191 0#64) ⋆
            (cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) 131072#64 ⋆
              cell64 (vmCtx + 16#64) 131072#64 ⋆ region memBase 65536 ⋆ R))) m' := hcell0
      have hsplit4 : Int.toBytes 8 (0#64 : BitVec 64).toInt =
          Int.toBytes 4 (0#32 : BitVec 32).toNat ++ [0, 0, 0, 0] := by decide
      rw [hsplit4, show bytes (memBase + 65536#64)
          (Int.toBytes 4 (0#32 : BitVec 32).toNat ++ [0, 0, 0, 0]) =
          (bytes (memBase + 65536#64) (Int.toBytes 4 (0#32 : BitVec 32).toNat) ⋆
            bytes (memBase + 65536#64 + BitVec.ofNat 64
              (Int.toBytes 4 (0#32 : BitVec 32).toNat).length) [0, 0, 0, 0]) from
        Mem.At_append_sep _ _ _ (by decide)] at hbytes0
      have hbytes0' : (bytes (memBase + 65536#64) (Int.toBytes 4 (0#32 : BitVec 32).toNat) ⋆
          (bytes (memBase + 65536#64 + BitVec.ofNat 64
              (Int.toBytes 4 (0#32 : BitVec 32).toNat).length) [0, 0, 0, 0] ⋆
            (array64 (memBase + 65536#64 + 8#64) (List.replicate 8191 0#64) ⋆
              (cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) 131072#64 ⋆
                cell64 (vmCtx + 16#64) 131072#64 ⋆ region memBase 65536 ⋆ R)))) m' :=
        sep_cast hbytes0 (by ac_rfl)
      have hld32 := loadVal_toBytes_bits (n := 32) (by decide) (x := (0#32 : BitVec 32).toNat)
        hbytes0'
      rw [wp_load_, arg_var_val]
      refine ⟨BitVec.ofNat 32 (0#32 : BitVec 32).toNat, ?_, ?_⟩
      · simpa [WMemWidth.memTy, (by decide : ((65536#32 : BitVec 32).setWidth 64 +
          BitVec.ofNat 64 0) = 65536#64)] using hld32
      · dsimp only [emitLoadCast, SVal.ofArg]
        rw [lowerSeq.eq_1]
        simp only [popArgsAux, popExpectS, Bind.bind, Option.bind]
        rw [wp_ret_]; exact ⟨rfl, hmGrown⟩
    · wasm_wp_let; rw [wp_jnz_]
      refine ⟨fun h => by simp at h, fun _ => ?_⟩
      simp only [emitLoadMemLen]; wasm_wp_let; rw [wp_load_, arg_var_val]
      refine ⟨131072#64, loadVal_cell64 (R := cell64 vmCtx memBase ⋆
          cell64 (vmCtx + 16#64) 131072#64 ⋆ region memBase 65536 ⋆
          array64 (memBase + 65536#64) (List.replicate 8192 0#64) ⋆ R)
        (sep_cast hmGrown (by dsimp only [PostMem]; ac_rfl)), ?_⟩
      wasm_wp_let; rw [wp_jnz_]
      refine ⟨fun _ => by rw [wp_jump_]; exact hjOk () m' rfl,
        fun h => by simp at h⟩
  · wasm_wp_let; rw [wp_load_, arg_var_val]
    refine ⟨65536#64, loadVal_cell64 (R := cell64 vmCtx memBase ⋆
        cell64 (vmCtx + 16#64) 131072#64 ⋆ region memBase 65536 ⋆
        array64 (memBase + 65536#64) oldWs ⋆ R) (sep_cast hm (by ac_rfl)), ?_⟩
    wasm_wp_let; rw [wp_load_, arg_var_val]
    refine ⟨131072#64, loadVal_cell64 (R := cell64 vmCtx memBase ⋆
        cell64 (vmCtx + 8#64) 65536#64 ⋆ region memBase 65536 ⋆
        array64 (memBase + 65536#64) oldWs ⋆ R) (sep_cast hm (by ac_rfl)), ?_⟩
    have hsh16 : ((16#64 : BitVec 64).toNat % 64) = 16 := rfl
    wasm_wp_let; simp only [hsh16]; wasm_wp_lets; rw [wp_jnz_]
    refine ⟨fun h => by exfalso; revert h; decide, fun _ => ?_⟩
    wasm_wp_let; wasm_wp_let; simp only [hsh16]; wasm_wp_lets; rw [wp_jnz_]
    refine ⟨fun _ => ?_, fun h => by exfalso; revert h; decide⟩
    have hHasFuel : ((1#32 : BitVec 32).setWidth 64).ule fuel = true := by
      simp only [BitVec.ule_eq_decide, decide_eq_true_eq]
      have : ((1#32 : BitVec 32).setWidth 64).toNat = 1 := by decide
      omega
    wasm_wp_let; simp only [emitMemGrowLoop]; wasm_wp_let; rw [wp_jnz_]
    refine ⟨fun _ => ?_, fun hnf => by
      exfalso; simp only [arg_var_val, hHasFuel] at hnf; cases hnf⟩
    refine wp_unroll_group fun lPage hlPage => ?_
    rw [wp_jump_]; apply hlPage (fuel, 1#64, memBase + 65536#64, ()) mem
    dsimp only [Blocks.get_here]; wasm_wp_let; rw [wp_jnz_]
    refine ⟨fun h => by exfalso; revert h; decide, fun _ => ?_⟩
    have hfne : fuel ≠ 0#64 := fun h0 => by simp [h0] at hf
    wasm_wp_let; rw [wp_jnz_]
    refine ⟨fun hfz => by dsimp only [arg_var_val] at hfz; simp [hfne] at hfz, fun _ => ?_⟩
    wasm_wp_let
    refine emitMemZeroPage_zero (base := memBase + 65536#64)
      (R' := cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) 65536#64 ⋆
        cell64 (vmCtx + 16#64) 131072#64 ⋆ region memBase 65536 ⋆ R)
      hlen (.var (memBase + 65536#64)) rfl (sep_cast hm (by ac_rfl)) _ fun m' hm' => ?_
    wasm_wp_lets; rw [wp_jump_]
    apply hlPage (fuel - 1#64, 0#64, memBase + 65536#64 + 65536#64, ()) m'
    dsimp only [Blocks.get_here]; wasm_wp_let; rw [wp_jnz_]
    refine ⟨fun _ => ?_, fun h => by exfalso; revert h; decide⟩; rw [wp_store_]
    have hm'c : (cell64 (vmCtx + 8#64) 65536#64 ⋆ (cell64 vmCtx memBase ⋆
        cell64 (vmCtx + 16#64) 131072#64 ⋆ region memBase 65536 ⋆
        array64 (memBase + 65536#64) (List.replicate 8192 0#64) ⋆ R)) m' := sep_cast hm' (by ac_rfl)
    obtain ⟨hsok, hm''⟩ := store_cell64 131072#64 hm'c
    refine ⟨by simpa [arg_var_val,
        show ((1#32 : BitVec 32).setWidth 64 <<< 16) = 65536#64 by decide,
        show (65536#64 + 65536#64 : BitVec 64) = 131072#64 by decide] using hsok, ?_⟩
    rw [wp_jump_]; exact hjDone _ _ ⟨rfl, sep_cast hm'' (by dsimp only [PostMem]; ac_rfl)⟩

/-- R1 copy-inheritance positive check: `local.get 0; load +0; local.get 0; local.set 1;
local.get 1; load +0; i32.add` skips the second bounds check and returns `2 * w` cleanly. -/
theorem checkedOpt_localCopy_coalesce_ok (Γ : Env) (vmCtx memBase fuel : BitVec 64)
    (val : BitVec 32) (R : Mem 64 → Prop) (mem : Mem 64) (X : XPost)
    (hm : WasmMemInv true vmCtx memBase 65536#64 65536#64 R mem) :
    ∃ w : BitVec 32, loadVal mem (Ty.bits 32) (memBase + 0#64) = some w ∧
    Func.wp Γ (lowerFn checkedOptMod fnLocalCopyCoalesce).body
      (vmCtx, fuel, 0#32, val, ()) mem
      (fun ys m' => ys = (0#32, fuel, w + w, ()) ∧ m' = mem ∧
        WasmMemInv true vmCtx memBase 65536#64 65536#64 R m') X := by
  rcases hm.load_w .w32 (ea := 0) (by decide) with ⟨raw, hraw⟩
  refine ⟨raw, by simpa using hraw, ?_⟩
  simp only [Func.wp, lowerFn, lowerFuncBody, lowerFuncBodyCore, withAuxBase, checkedOptMod,
    fnLocalCopyCoalesce, GetElem?.getElem?, List.get?Internal, Option.getD, Option.map,
    Option.isSome, List.map, List.append, List.cons_append, List.nil_append, WMemSpec.maxBytes,
    WMemSpec.effectiveMaxPages, WValTy.toTy, labelSig, beq_self_eq_true, ↓reduceIte]
  rw [wp_load_, arg_var_val]; refine ⟨memBase, loadVal_cell64 hm.focus_base, ?_⟩
  refine emitLoadMemLen_wp (.var vmCtx) rfl hm _ ?_
  refine wp_join_group (fun _ _ => False) (fun _ _ _ h => False.elim h) (fun _ _ => ?_)
  dsimp only [appendZeroLocals, zeroArgs, varsTup]
  have hLen : [WValTy.i32, WValTy.i32].length ≤ 32 := by decide
  rw [lowerSeq_simple_step (hi := rfl)]
  simp only [hLen, ↓reduceIte]; dsimp only [lowerSimpleInstr]
  simp only [getLocal, getLocalWithOrigin]
  rw [lowerSeq_simple_step (hi := rfl)]
  have hVal : (true && validateLoad WValTy.i32 WMemWidth.w32 false) = true := by decide
  simp only [hLen, ↓reduceIte]; dsimp only [lowerSimpleInstr]
  simp only [hVal, ↓reduceIte, pop32WithOrigin, emitMemAccess,
    CheckedBnd.lookupLocal, lookupLocalAux, WMemWidth.bytes, List.map]
  have hScan : scanFutureMaxEnd [WValTy.i32, WValTy.i32] (.local_ 0) 32 [none]
      [WInstr.local_get 0, WInstr.local_set 1, WInstr.local_get 1,
        WInstr.load WValTy.i32 WMemWidth.w32 false { offset := 0 },
        WInstr.binop WValTy.i32 WBinOp.add] 4 = 4 := by decide
  simp only [show UInt32.toNat 0 + 4 = 4 by decide, show ¬(4 ≤ 0) by decide, ↓reduceIte,
    hScan, emitMemBounds]
  wasm_wp_lets
  refine wp_join_group (fun _ m' => m' = mem) (fun _ _ m' hmEq => ?_) (fun jOk hjOk => ?_)
  · subst hmEq; dsimp only [Blocks.get_here]; wasm_wp_lets
    rw [wp_load_, arg_var_val]
    refine ⟨raw, by simpa [(by decide : ((0#32 : BitVec 32).setWidth 64 + BitVec.ofNat 64 0) =
      BitVec.ofNat 64 0)] using hraw, ?_⟩
    simp only [emitLoadCast, SVal.ofArg]
    repeat (
      rw [lowerSeq_simple_step (hi := rfl)]
      simp only [hLen, ↓reduceIte]
      dsimp only [lowerSimpleInstr]
      try simp only [getLocal, getLocalWithOrigin, setLocal, Bind.bind, Option.bind,
        clearStkOrigin, CheckedBnd.copyOnSet, CheckedBnd.lookupLocal, lookupLocalAux,
        invalidateLocalAux, CheckedBnd.recordLocal, recordLocalAux, beq_self_eq_true,
        show (0 == 1) = false by decide, Bool.false_eq_true, show 0 < 4 by decide, ↓reduceIte])
    simp only [hVal, ↓reduceIte, pop32WithOrigin, emitMemAccess, CheckedBnd.lookupLocal,
      lookupLocalAux, WMemWidth.bytes, show UInt32.toNat 0 + 4 = 4 by decide,
      show (0 == 1) = false by decide, beq_self_eq_true, Bool.false_eq_true,
      Nat.le_refl, ↓reduceIte, emitMemAddrUnchecked]
    wasm_wp_lets; rw [wp_load_, arg_var_val]
    refine ⟨raw, by simpa [(by decide : ((0#32 : BitVec 32).setWidth 64 + BitVec.ofNat 64 0) =
      BitVec.ofNat 64 0)] using hraw, ?_⟩
    simp only [emitLoadCast, SVal.ofArg]
    rw [lowerSeq_simple_step (hi := rfl)]
    simp only [hLen, ↓reduceIte]; dsimp only [lowerSimpleInstr]
    simp only [popExpectS, emitBinOp]
    wasm_wp_let
    rw [lowerSeq.eq_1]; simp only [popArgsAux, popExpectS, Bind.bind, Option.bind]
    rw [wp_ret_]; exact ⟨rfl, rfl, hm⟩
  · wasm_wp_let; rw [wp_jnz_]
    refine ⟨fun _ => by rw [wp_jump_]; exact hjOk () mem rfl, fun h => by simp at h⟩

/-- R1 offset exceeding bound traps cleanly: `local 0 = 65532` (`memLen = 65536`), first `load +0`
passes (`4`), `local.set 1` inherits `4`, second `load +0` skips check, third `load +4` (`8 > 4`)
re-checks and traps with `status = 1#32` and `mem' = mem`. -/
theorem checkedOpt_localCopy_exceeds_oob_traps (Γ : Env) (vmCtx memBase fuel : BitVec 64)
    (val : BitVec 32) (R : Mem 64 → Prop) (mem : Mem 64) (X : XPost)
    (hm : WasmMemInv true vmCtx memBase 65536#64 65536#64 R mem) :
    Func.wp Γ (lowerFn checkedOptMod fnLocalCopyExceedsBound).body
      (vmCtx, fuel, 65532#32, val, ()) mem
      (fun ys m' => ys = (1#32, fuel, 0#32, ()) ∧ m' = mem ∧
        WasmMemInv true vmCtx memBase 65536#64 65536#64 R m') X := by
  simp only [Func.wp, lowerFn, lowerFuncBody, lowerFuncBodyCore, withAuxBase, checkedOptMod,
    fnLocalCopyExceedsBound, GetElem?.getElem?, List.get?Internal, Option.getD, Option.map,
    Option.isSome, List.map, List.append, List.cons_append, List.nil_append, WMemSpec.maxBytes,
    WMemSpec.effectiveMaxPages, WValTy.toTy, labelSig, beq_self_eq_true, ↓reduceIte]
  rw [wp_load_, arg_var_val]; refine ⟨memBase, loadVal_cell64 hm.focus_base, ?_⟩
  refine emitLoadMemLen_wp (.var vmCtx) rfl hm _ ?_
  refine wp_join_group (fun _ _ => False) (fun _ _ _ h => False.elim h) (fun _ _ => ?_)
  dsimp only [appendZeroLocals, zeroArgs, varsTup]
  have hLen : [WValTy.i32, WValTy.i32].length ≤ 32 := by decide
  rw [lowerSeq_simple_step (hi := rfl)]
  simp only [hLen, ↓reduceIte]; dsimp only [lowerSimpleInstr]
  simp only [getLocal, getLocalWithOrigin]
  rw [lowerSeq_simple_step (hi := rfl)]
  have hVal : (true && validateLoad WValTy.i32 WMemWidth.w32 false) = true := by decide
  simp only [hLen, ↓reduceIte]; dsimp only [lowerSimpleInstr]
  simp only [hVal, ↓reduceIte, pop32WithOrigin, emitMemAccess,
    CheckedBnd.lookupLocal, lookupLocalAux, WMemWidth.bytes, List.map]
  have hScan : scanFutureMaxEnd [WValTy.i32, WValTy.i32] (.local_ 0) 32 [none]
      [WInstr.local_get 0, WInstr.local_set 1, WInstr.local_get 1,
        WInstr.load WValTy.i32 WMemWidth.w32 false { offset := 0 },
        WInstr.binop WValTy.i32 WBinOp.add, WInstr.local_get 1,
        WInstr.load WValTy.i32 WMemWidth.w32 false { offset := 4 },
        WInstr.binop WValTy.i32 WBinOp.add] 4 = 4 := by decide
  simp only [show UInt32.toNat 0 + 4 = 4 by decide, show ¬(4 ≤ 0) by decide, ↓reduceIte,
    hScan, emitMemBounds]
  wasm_wp_lets
  refine wp_join_group (fun _ m' => m' = mem) (fun _ _ m' hmEq => ?_) (fun jOk hjOk => ?_)
  · subst hmEq; dsimp only [Blocks.get_here]; wasm_wp_lets
    rcases hm.load_w .w32 (ea := 65532) (by decide) with ⟨raw, hraw⟩
    rw [wp_load_, arg_var_val]
    refine ⟨raw, by simpa [(by decide : ((65532#32 : BitVec 32).setWidth 64 + BitVec.ofNat 64 0) =
      BitVec.ofNat 64 65532)] using hraw, ?_⟩
    simp only [emitLoadCast, SVal.ofArg]
    repeat (
      rw [lowerSeq_simple_step (hi := rfl)]
      simp only [hLen, ↓reduceIte]
      dsimp only [lowerSimpleInstr]
      try simp only [getLocal, getLocalWithOrigin, setLocal, Bind.bind, Option.bind,
        clearStkOrigin, CheckedBnd.copyOnSet, CheckedBnd.lookupLocal, lookupLocalAux,
        invalidateLocalAux, CheckedBnd.recordLocal, recordLocalAux, beq_self_eq_true,
        show (0 == 1) = false by decide, Bool.false_eq_true, show 0 < 4 by decide, ↓reduceIte])
    simp only [hVal, ↓reduceIte, pop32WithOrigin, emitMemAccess, CheckedBnd.lookupLocal,
      lookupLocalAux, WMemWidth.bytes, show UInt32.toNat 0 + 4 = 4 by decide,
      show (0 == 1) = false by decide, beq_self_eq_true, Bool.false_eq_true,
      Nat.le_refl, ↓reduceIte, emitMemAddrUnchecked]
    wasm_wp_lets; rw [wp_load_, arg_var_val]
    refine ⟨raw, by simpa [(by decide : ((65532#32 : BitVec 32).setWidth 64 + BitVec.ofNat 64 0) =
      BitVec.ofNat 64 65532)] using hraw, ?_⟩
    simp only [emitLoadCast, SVal.ofArg]
    rw [lowerSeq_simple_step (hi := rfl)]
    simp only [hLen, ↓reduceIte]; dsimp only [lowerSimpleInstr]
    simp only [popExpectS, emitBinOp]
    wasm_wp_let
    rw [lowerSeq_simple_step (hi := rfl)]
    simp only [hLen, ↓reduceIte]; dsimp only [lowerSimpleInstr]
    simp only [getLocal, getLocalWithOrigin]
    rw [lowerSeq_simple_step (hi := rfl)]
    simp only [hLen, ↓reduceIte]; dsimp only [lowerSimpleInstr]
    simp only [hVal, ↓reduceIte, pop32WithOrigin, emitMemAccess,
      CheckedBnd.lookupLocal, lookupLocalAux, WMemWidth.bytes, List.map,
      show UInt32.toNat 4 + 4 = 8 by decide, show (0 == 1) = false by decide,
      beq_self_eq_true, Bool.false_eq_true, show ¬(8 ≤ 4) by decide,
      ↓reduceIte]
    dsimp only [scanFutureMaxEnd]
    simp only [emitMemBounds]
    wasm_wp_lets
    refine wp_join_group (fun _ _ => False) (fun _ _ _ h => False.elim h) (fun _ _ => ?_)
    wasm_wp_let; rw [wp_jnz_]
    refine ⟨fun h => by simp at h, fun _ => ?_⟩
    refine emitLoadMemLen_wp (.var vmCtx) rfl hm _ ?_; wasm_wp_let; rw [wp_jnz_]
    refine ⟨fun h => by simp at h, fun _ => ?_⟩
    simp only [mkTrapExpr]; rw [wp_ret_]; exact ⟨rfl, rfl, hm⟩
  · wasm_wp_let; rw [wp_jnz_]
    refine ⟨fun _ => by rw [wp_jump_]; exact hjOk () mem rfl, fun h => by simp at h⟩

/-- R1 overwrite invalidation traps cleanly: after `local.set 1` inherits `4` from `0` and skips
the second load, `local.get 2; local.set 1` overwrites `1 := 65536#32` (`lookupLocal 2 = 0`), so
the third load re-checks and traps with `status = 1#32` and `mem' = mem`. -/
theorem checkedOpt_localCopy_overwrite_oob_traps (Γ : Env) (vmCtx memBase fuel : BitVec 64)
    (R : Mem 64 → Prop) (mem : Mem 64) (X : XPost)
    (hm : WasmMemInv true vmCtx memBase 65536#64 65536#64 R mem) :
    Func.wp Γ (lowerFn checkedOptMod fnLocalCopyThenOverwrite).body
      (vmCtx, fuel, 0#32, 0#32, 65536#32, ()) mem
      (fun ys m' => ys = (1#32, fuel, 0#32, ()) ∧ m' = mem ∧
        WasmMemInv true vmCtx memBase 65536#64 65536#64 R m') X := by
  simp only [Func.wp, lowerFn, lowerFuncBody, lowerFuncBodyCore, withAuxBase, checkedOptMod,
    fnLocalCopyThenOverwrite, GetElem?.getElem?, List.get?Internal, Option.getD, Option.map,
    Option.isSome, List.map, List.append, List.cons_append, List.nil_append, WMemSpec.maxBytes,
    WMemSpec.effectiveMaxPages, WValTy.toTy, labelSig, beq_self_eq_true, ↓reduceIte]
  rw [wp_load_, arg_var_val]; refine ⟨memBase, loadVal_cell64 hm.focus_base, ?_⟩
  refine emitLoadMemLen_wp (.var vmCtx) rfl hm _ ?_
  refine wp_join_group (fun _ _ => False) (fun _ _ _ h => False.elim h) (fun _ _ => ?_)
  dsimp only [appendZeroLocals, zeroArgs, varsTup]
  have hLen : [WValTy.i32, WValTy.i32, WValTy.i32].length ≤ 32 := by decide
  rw [lowerSeq_simple_step (hi := rfl)]
  simp only [hLen, ↓reduceIte]; dsimp only [lowerSimpleInstr]
  simp only [getLocal, getLocalWithOrigin]
  rw [lowerSeq_simple_step (hi := rfl)]
  have hVal : (true && validateLoad WValTy.i32 WMemWidth.w32 false) = true := by decide
  simp only [hLen, ↓reduceIte]; dsimp only [lowerSimpleInstr]
  simp only [hVal, ↓reduceIte, pop32WithOrigin, emitMemAccess,
    CheckedBnd.lookupLocal, lookupLocalAux, WMemWidth.bytes, List.map]
  have hScan : scanFutureMaxEnd [WValTy.i32, WValTy.i32, WValTy.i32] (.local_ 0) 32 [none]
      [WInstr.local_get 0, WInstr.local_set 1, WInstr.local_get 1,
        WInstr.load WValTy.i32 WMemWidth.w32 false { offset := 0 },
        WInstr.binop WValTy.i32 WBinOp.add, WInstr.local_get 2, WInstr.local_set 1,
        WInstr.local_get 1, WInstr.load WValTy.i32 WMemWidth.w32 false { offset := 0 },
        WInstr.binop WValTy.i32 WBinOp.add] 4 = 4 := by decide
  simp only [show UInt32.toNat 0 + 4 = 4 by decide, show ¬(4 ≤ 0) by decide, ↓reduceIte,
    hScan, emitMemBounds]
  wasm_wp_lets
  refine wp_join_group (fun _ m' => m' = mem) (fun _ _ m' hmEq => ?_) (fun jOk hjOk => ?_)
  · subst hmEq; dsimp only [Blocks.get_here]; wasm_wp_lets
    rcases hm.load_w .w32 (ea := 0) (by decide) with ⟨raw, hraw⟩
    rw [wp_load_, arg_var_val]
    refine ⟨raw, by simpa [(by decide : ((0#32 : BitVec 32).setWidth 64 + BitVec.ofNat 64 0) =
      BitVec.ofNat 64 0)] using hraw, ?_⟩
    simp only [emitLoadCast, SVal.ofArg]
    repeat (
      rw [lowerSeq_simple_step (hi := rfl)]
      simp only [hLen, ↓reduceIte]
      dsimp only [lowerSimpleInstr]
      try simp only [getLocal, getLocalWithOrigin, setLocal, Bind.bind, Option.bind,
        clearStkOrigin, CheckedBnd.copyOnSet, CheckedBnd.lookupLocal, lookupLocalAux,
        invalidateLocalAux, CheckedBnd.recordLocal, recordLocalAux, beq_self_eq_true,
        show (0 == 1) = false by decide, Bool.false_eq_true, show 0 < 4 by decide, ↓reduceIte])
    simp only [hVal, ↓reduceIte, pop32WithOrigin, emitMemAccess, CheckedBnd.lookupLocal,
      lookupLocalAux, WMemWidth.bytes, show UInt32.toNat 0 + 4 = 4 by decide,
      show (0 == 1) = false by decide, beq_self_eq_true, Bool.false_eq_true,
      Nat.le_refl, ↓reduceIte, emitMemAddrUnchecked]
    wasm_wp_lets; rw [wp_load_, arg_var_val]
    refine ⟨raw, by simpa [(by decide : ((0#32 : BitVec 32).setWidth 64 + BitVec.ofNat 64 0) =
      BitVec.ofNat 64 0)] using hraw, ?_⟩
    simp only [emitLoadCast, SVal.ofArg]
    rw [lowerSeq_simple_step (hi := rfl)]
    simp only [hLen, ↓reduceIte]; dsimp only [lowerSimpleInstr]
    simp only [popExpectS, emitBinOp]
    wasm_wp_let
    repeat (
      rw [lowerSeq_simple_step (hi := rfl)]
      simp only [hLen, ↓reduceIte]
      dsimp only [lowerSimpleInstr]
      try simp only [getLocal, getLocalWithOrigin, setLocal, Bind.bind, Option.bind,
        clearStkOrigin, CheckedBnd.copyOnSet, CheckedBnd.lookupLocal, lookupLocalAux,
        CheckedBnd.invalidate, invalidateLocalAux, beq_self_eq_true,
        show (0 == 1) = false by decide, show (2 == 1) = false by decide,
        show (1 == 2) = false by decide, show (0 == 2) = false by decide,
        Bool.false_eq_true, show ¬(0 < 0) by decide, ↓reduceIte])
    simp only [hVal, ↓reduceIte, pop32WithOrigin, emitMemAccess, CheckedBnd.lookupLocal,
      lookupLocalAux, WMemWidth.bytes, List.map, show UInt32.toNat 0 + 4 = 4 by decide,
      show (0 == 1) = false by decide, Bool.false_eq_true, show ¬(4 ≤ 0) by decide,
      ↓reduceIte]
    dsimp only [scanFutureMaxEnd]
    simp only [emitMemBounds]
    wasm_wp_lets
    refine wp_join_group (fun _ _ => False) (fun _ _ _ h => False.elim h) (fun _ _ => ?_)
    wasm_wp_let; rw [wp_jnz_]
    refine ⟨fun h => by simp at h, fun _ => ?_⟩
    refine emitLoadMemLen_wp (.var vmCtx) rfl hm _ ?_; wasm_wp_let; rw [wp_jnz_]
    refine ⟨fun h => by simp at h, fun _ => ?_⟩
    simp only [mkTrapExpr]; rw [wp_ret_]; exact ⟨rfl, rfl, hm⟩
  · wasm_wp_let; rw [wp_jnz_]
    refine ⟨fun _ => by rw [wp_jump_]; exact hjOk () mem rfl, fun h => by simp at h⟩

/-! ## 4. Dual-Arch Compilation `#guard`s & Universal Safety (`<= std3`) -/

private meta def checkCompileModuleFlat (lt : LegalTarget) (qm : Module) : Bool :=
  let ffs := qm.fns.map Driver.toFlatFn
  let hints : List WasmCertKit.wasmTestIsa.Hints := ffs.map fun ff =>
    let mf := midStageFlat lt (earlyOptFlat ff)
    Spill.hints WasmCertKit.wasmTestIsa mf.toFn
  (compileModuleFlat WasmCertKit.wasmTestIsa lt WasmCertKit.wasmTestIsa.frame.raBytes
    [] [] 0 ffs hints).isOk

#guard checkCompileModuleFlat LegalTarget.x64 checkedOptQbe
#guard checkCompileModuleFlat LegalTarget.aarch64 checkedOptQbe
#guard WasmCertKit.wasmCheckCompile LegalTarget.x64 checkedOptQbe
#guard WasmCertKit.wasmCheckCompile LegalTarget.aarch64 checkedOptQbe
#guard WasmCertKit.wasmCheckBudgetRecCompile LegalTarget.x64 checkedOptQbe
#guard WasmCertKit.wasmCheckBudgetRecCompile LegalTarget.aarch64 checkedOptQbe

theorem checkedOptMod_valid : validateModule checkedOptMod = true := by decide

theorem checkedOptMod_acyclic : wasmAcyclic checkedOptMod = true := by decide

theorem checkedOptQbe_acyclic : checkedOptQbe.checkAcyclic = true :=
  lowerModule_checkAcyclic checkedOptMod_valid checkedOptMod_acyclic

theorem checkedOptQbe_wf : ∀ fn ∈ checkedOptQbe.fns, fn.Wf :=
  lowerModule_wf checkedOptMod

theorem checkedOptQbe_semScc (Γext : Env) :
    ∀ i, Env.le (Env.restrict (WasmSandboxEnv checkedOptMod i) (checkedOptQbe.fns.map Fn.sig))
      (Env.semScc checkedOptQbe Γext) :=
  lowerModule_semScc checkedOptMod_valid rfl Γext

theorem checkedOptQbe_preserves_host (Γext : Env) {f : WFunc} (hf : f ∈ checkedOptMod.funcs)
    (vmCtx memBase memLen memCap fuel : BitVec 64)
    (args : Tup Val (((checkedOptMod.types[f.typeIdx]?).getD {}).params.map WValTy.toTy))
    {R : Mem 64 → Prop} {mem : Mem 64}
    (hmem : WasmMemInv true vmCtx memBase memLen memCap R mem)
    (Q : Post (wasmAbiResults ((checkedOptMod.types[f.typeIdx]?).getD {}))) (X : XPost)
    (hpost : ∀ ys mem', WasmPost true vmCtx memBase memLen memCap fuel
      ((checkedOptMod.types[f.typeIdx]?).getD {}).results R ys mem' → Q ys mem') :
    Env.semScc checkedOptQbe Γext f.name
      (wasmAbiParams ((checkedOptMod.types[f.typeIdx]?).getD {}))
      (wasmAbiResults ((checkedOptMod.types[f.typeIdx]?).getD {}))
      (vmCtx, fuel, args) mem Q X :=
  wasm_preserves_host_mem checkedOptMod_valid rfl Γext hf vmCtx memBase memLen memCap fuel args
    hmem Q X hpost

#assert_std3 checkedOpt_oob_still_traps
#assert_std3 checkedOpt_localSet_oob_traps
#assert_std3 checkedOpt_stackOrigin_oob_traps
#assert_std3 checkedOpt_grow_slowpath_succeeds
#assert_std3 checkedOpt_localCopy_coalesce_ok
#assert_std3 checkedOpt_localCopy_exceeds_oob_traps
#assert_std3 checkedOpt_localCopy_overwrite_oob_traps
#assert_std3 checkedOptQbe_wf
#assert_std3 checkedOptQbe_semScc
#assert_std3 checkedOptQbe_preserves_host

end LeanQbeTest.T.WasmCheckedOptTest

end
