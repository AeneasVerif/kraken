/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Accel.CoreVM.Spec
public import LeanQbe.T.Examples.LeanKernel.Accel.JitCommon.Spec

/-!
# Shared C0 `sfiWrap` Specifications (`Accel/SfiWrapC0/Spec`)

Strictly `[P-Spec]`-clean (`0` ISA imports, `0` Program imports, `0` theorems):
1. Pure table invariants (`FnOffsOk`, `PcMapOk`) for `O(1)` function-header and jump-target lookup.
2. Per-function `Spec` contracts for all 11 `sfi_*` functions in `SfiWrapC0.Program` (reusing the
   4 `CoreVM` contracts for `lqb0_load_le`, `lqb0_store_le`, `lqb0_mem_width`, `lqb0_validate_mod`).
3. Canonical spec table `sfiWrapC0Specs` and environment `sfiWrapC0Env`, ready for direct inclusion
   in both `JitA64/EmitC0` and `JitX64/EmitC0` (`C-ACCEL-5a/5b`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Accel.SfiWrapC0

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.LeanKernel.Accel
open LeanQbe.T.Examples.LeanKernel.Accel.CoreVM
open LeanQbe.T.Examples.LeanKernel.Accel.JitCommon

@[expose] public section

/-! ## 1. Table Invariants (`FnOffsOk`, `PcMapOk`) -/

/-- `fnOffs` holds the precomputed `LQBA` word offsets `fnWordOff m0.fns i` for all
`i < m0.fns.length`. -/
def FnOffsOk (m0 : FlatMod0) (fnOffs : List (BitVec 64)) : Prop :=
  fnOffs.length = m0.fns.length ∧
  ∀ i, i < m0.fns.length → fnOffs[i]? = some (BitVec.ofNat 64 (fnWordOff m0.fns i))

/-- Prefix of `pm` holds the precomputed `pcMap m0.fns fn` entries for all `k ≤ fn.code.length`. -/
def PcMapOk (m0 : FlatMod0) (fn : FlatFn0) (pm : List (BitVec 64)) : Prop :=
  fn.code.length + 1 ≤ pm.length ∧
  ∀ k, k ≤ fn.code.length → pm[k]? = some (BitVec.ofNat 64 (nthNat (pcMap m0.fns fn) k))

/-! ## 2. Per-Function `Spec` Contracts -/

/-- `sfi_build_fn_offs` fills `fnOffs` (`length = m0.fns.length`) with `fnWordOff m0.fns fi`. -/
def sfiBuildFnOffsSpec : Spec [i64, i64, i64] [] :=
  fun (modPtr, numFns, fnOffsPtr, ()) m Q _ =>
    ∃ (progBs : List UInt8) (m0 : FlatMod0) (fnOffs : List (BitVec 64)) (R : Mem 64 → Prop),
      ValidModBytes progBs m0 ∧
      numFns.toNat = m0.fns.length ∧
      fnOffs.length = m0.fns.length ∧
      8 * fnOffs.length ≤ 2 ^ 64 ∧
      (Eq (progBs.At modPtr) ⋆ array64 fnOffsPtr fnOffs ⋆ R) m ∧
      ∀ (fnOffs' : List (BitVec 64)) (m' : Mem 64),
        FnOffsOk m0 fnOffs' →
        (Eq (progBs.At modPtr) ⋆ array64 fnOffsPtr fnOffs' ⋆ R) m' →
        Q () m'

/-- `sfi_instr_valid` checks `instrValidRaw` in `O(1)` using precomputed `fnOffs`. -/
def sfiInstrValidSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (modPtr, fnOffsPtr, numFns, nr, codeLen, w, ()) m Q _ =>
    ∃ (progBs : List UInt8) (m0 : FlatMod0) (fn : FlatFn0)
      (fnOffs : List (BitVec 64)) (R : Mem 64 → Prop),
      ValidModBytes progBs m0 ∧
      FnOffsOk m0 fnOffs ∧
      numFns.toNat = m0.fns.length ∧
      nr.toNat = fn.numRegs ∧
      fn.numRegs ≤ maxRegs ∧
      codeLen.toNat = fn.code.length ∧
      8 * fnOffs.length ≤ 2 ^ 64 ∧
      (Eq (progBs.At modPtr) ⋆ array64 fnOffsPtr fnOffs ⋆ R) m ∧
      Q (if instrValidRaw m0.fns fn (decodeInstr0 w.toNat) then 1#64 else 0#64, ()) m

/-- `sfi_guard_ok` checks `guardAtOk` for instruction word `w` at `pc`. -/
def sfiGuardOkSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (modPtr, codeWi, pc, w, ()) m Q _ =>
    ∃ (progBs : List UInt8) (m0 : FlatMod0) (fi : Nat) (fn : FlatFn0) (R : Mem 64 → Prop),
      ValidModBytes progBs m0 ∧
      getFn? m0.fns fi = some fn ∧
      codeWi.toNat = fnWordOff m0.fns fi + 1 ∧
      pc.toNat < fn.code.length ∧
      (Eq (progBs.At modPtr) ⋆ R) m ∧
      Q (if guardAtOk fn.code pc.toNat (decodeInstr0 w.toNat) then 1#64 else 0#64, ()) m

/-- `sfi_jump_ok` checks `jumpTargetOk` for instruction word `w`. -/
def sfiJumpOkSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (modPtr, codeWi, codeLen, w, ()) m Q _ =>
    ∃ (progBs : List UInt8) (m0 : FlatMod0) (fi : Nat) (fn : FlatFn0) (R : Mem 64 → Prop),
      ValidModBytes progBs m0 ∧
      getFn? m0.fns fi = some fn ∧
      codeWi.toNat = fnWordOff m0.fns fi + 1 ∧
      codeLen.toNat = fn.code.length ∧
      (Eq (progBs.At modPtr) ⋆ R) m ∧
      Q (if jumpTargetOk fn.code (decodeInstr0 w.toNat) then 1#64 else 0#64, ()) m

/-- `sfi_module_ok` checks `moduleOkBool m0` in linear `O(total_words)` time via `fnOffs`. -/
def sfiModuleOkSpec : Spec [i64, i64, i64] [i64] :=
  fun (modPtr, fnOffsPtr, numFns, ()) m Q _ =>
    ∃ (progBs : List UInt8) (m0 : FlatMod0) (fnOffs : List (BitVec 64)) (R : Mem 64 → Prop),
      ValidModBytes progBs m0 ∧
      FnOffsOk m0 fnOffs ∧
      numFns.toNat = m0.fns.length ∧
      8 * fnOffs.length ≤ 2 ^ 64 ∧
      (Eq (progBs.At modPtr) ⋆ array64 fnOffsPtr fnOffs ⋆ R) m ∧
      Q (if moduleOkBool m0 then 1#64 else 0#64, ()) m

/-- `sfi_emit_len` computes `emitLen` in `O(1)` via `fnOffs`. -/
def sfiEmitLenSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (modPtr, fnOffsPtr, numFns, nr, codeLen, w, ()) m Q _ =>
    ∃ (progBs : List UInt8) (m0 : FlatMod0) (fn : FlatFn0)
      (fnOffs : List (BitVec 64)) (R : Mem 64 → Prop),
      ValidModBytes progBs m0 ∧
      FnOffsOk m0 fnOffs ∧
      numFns.toNat = m0.fns.length ∧
      nr.toNat = fn.numRegs ∧
      fn.numRegs ≤ maxRegs ∧
      codeLen.toNat = fn.code.length ∧
      8 * fnOffs.length ≤ 2 ^ 64 ∧
      (Eq (progBs.At modPtr) ⋆ array64 fnOffsPtr fnOffs ⋆ R) m ∧
      Q (BitVec.ofNat 64 (emitLen m0.fns fn (decodeInstr0 w.toNat)), ()) m

/-- `sfi_build_pc_map` populates `pm[0..fn.code.length]` with `pcMap m0.fns fn` in `O(cl)`. -/
def sfiBuildPcMapSpec : Spec [i64, i64, i64, i64, i64] [] :=
  fun (modPtr, fnOffsPtr, numFns, wi, pmPtr, ()) m Q _ =>
    ∃ (progBs : List UInt8) (m0 : FlatMod0) (fi : Nat) (fn : FlatFn0)
      (fnOffs pm : List (BitVec 64)) (R : Mem 64 → Prop),
      ValidModBytes progBs m0 ∧
      FnOffsOk m0 fnOffs ∧
      getFn? m0.fns fi = some fn ∧
      numFns.toNat = m0.fns.length ∧
      wi.toNat = fnWordOff m0.fns fi ∧
      fn.code.length + 1 ≤ pm.length ∧
      8 * fnOffs.length ≤ 2 ^ 64 ∧
      8 * pm.length ≤ 2 ^ 64 ∧
      (Eq (progBs.At modPtr) ⋆ array64 fnOffsPtr fnOffs ⋆ array64 pmPtr pm ⋆ R) m ∧
      ∀ (pm' : List (BitVec 64)) (m' : Mem 64),
        pm'.length = pm.length →
        PcMapOk m0 fn pm' →
        (Eq (progBs.At modPtr) ⋆ array64 fnOffsPtr fnOffs ⋆ array64 pmPtr pm' ⋆ R) m' →
        Q () m'

/-- `sfi_copy_mod` copies all `total_words` `LQBA` words of a `ValidModBytes` module verbatim into
`ws` in `O(total_words)`. -/
def sfiCopyModSpec : Spec [i64, i64, i64] [] :=
  fun (modPtr, totalWords, wsPtr, ()) m Q _ =>
    ∃ (progBs : List UInt8) (m0 : FlatMod0) (ws : List (BitVec 64)) (R : Mem 64 → Prop),
      ValidModBytes progBs m0 ∧
      totalWords.toNat = progBs.length / 8 ∧
      totalWords.toNat ≤ ws.length ∧
      8 * ws.length ≤ 2 ^ 64 ∧
      (Eq (progBs.At modPtr) ⋆ array64 wsPtr ws ⋆ R) m ∧
      let words := encodeMod0Words m0
      ∀ m' : Mem 64,
        (Eq (progBs.At modPtr) ⋆
          array64 wsPtr (words.map (BitVec.ofNat 64) ++ ws.drop words.length) ⋆ R) m' →
        Q () m'

/-- `sfi_wrap_fn` writes the wrapped `LQBA` words of `wrapFn m0.fns fn` at `wo` in `O(cl)` using
precomputed `fnOffs` and `pm`. -/
def sfiWrapFnSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (modPtr, fnOffsPtr, pmPtr, wi, wsPtr, wo, ()) m Q _ =>
    ∃ (progBs : List UInt8) (m0 : FlatMod0) (fi : Nat) (fn : FlatFn0)
      (fnOffs pm ws : List (BitVec 64)) (R : Mem 64 → Prop),
      ValidModBytes progBs m0 ∧
      FnOffsOk m0 fnOffs ∧
      PcMapOk m0 fn pm ∧
      getFn? m0.fns fi = some fn ∧
      wi.toNat = fnWordOff m0.fns fi ∧
      wo.toNat + 2 * fn.code.length + 2 ≤ ws.length ∧
      8 * fnOffs.length ≤ 2 ^ 64 ∧
      8 * pm.length ≤ 2 ^ 64 ∧
      8 * ws.length ≤ 2 ^ 64 ∧
      (Eq (progBs.At modPtr) ⋆ array64 fnOffsPtr fnOffs ⋆ array64 pmPtr pm ⋆
        array64 wsPtr ws ⋆ R) m ∧
      let words := encodeFn0Words (wrapFn m0.fns fn)
      ∀ m' : Mem 64,
        (Eq (progBs.At modPtr) ⋆ array64 fnOffsPtr fnOffs ⋆ array64 pmPtr pm ⋆
          array64 wsPtr (ws.take wo.toNat ++ words.map (BitVec.ofNat 64) ++
            ws.drop (wo.toNat + words.length)) ⋆ R) m' →
        Q (BitVec.ofNat 64 (wo.toNat + words.length), ()) m'

/-- `sfi_wrap_mod` materializes `wrapMod0 m0` into `ws` in `O(total_words)` using precomputed
`fnOffs` and reusable scratch buffer `pm`. -/
def sfiWrapModSpec : Spec [i64, i64, i64, i64] [] :=
  fun (modPtr, fnOffsPtr, pmPtr, wsPtr, ()) m Q _ =>
    ∃ (progBs : List UInt8) (m0 : FlatMod0) (fnOffs pm ws : List (BitVec 64)) (R : Mem 64 → Prop),
      ValidModBytes progBs m0 ∧
      FnOffsOk m0 fnOffs ∧
      (∀ fn ∈ m0.fns, fn.code.length + 1 ≤ pm.length) ∧
      2 * (progBs.length / 8) ≤ ws.length ∧
      8 * fnOffs.length ≤ 2 ^ 64 ∧
      8 * pm.length ≤ 2 ^ 64 ∧
      8 * ws.length ≤ 2 ^ 64 ∧
      (Eq (progBs.At modPtr) ⋆ array64 fnOffsPtr fnOffs ⋆ array64 pmPtr pm ⋆
        array64 wsPtr ws ⋆ R) m ∧
      let words := encodeMod0Words (wrapMod0 m0)
      ∀ (pm' : List (BitVec 64)) (m' : Mem 64),
        pm'.length = pm.length →
        (Eq (progBs.At modPtr) ⋆ array64 fnOffsPtr fnOffs ⋆ array64 pmPtr pm' ⋆
          array64 wsPtr (words.map (BitVec.ofNat 64) ++ ws.drop words.length) ⋆ R) m' →
        Q () m'

/-- `sfi_materialize_mod` validates `mod_ptr[0..mod_len)` and checks `ws_cap_words`:
- returns `0` (`WORK_TOO_SMALL`) without modifying `ws` when `ws_cap_words` is insufficient,
- returns `1` and writes 4-word `trapMod0` (`WsHolds ws' (emitMod progBs)`) when invalid,
- returns `2` and writes `sfiWrap p` (`WsHolds ws' (emitMod progBs)`) when valid. -/
def sfiMaterializeModSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (modPtr, modLen, wsPtr, wsCap, ()) m Q _ =>
    ∃ (progBs : List UInt8) (ws : List (BitVec 64)) (R : Mem 64 → Prop),
      modLen.toNat = progBs.length ∧
      progBs.length < maxArenaLen ∧
      wsCap.toNat = ws.length ∧
      8 * ws.length ≤ 2 ^ 64 ∧
      (Eq (progBs.At modPtr) ⋆ array64 wsPtr ws ⋆ R) m ∧
      (∀ m' : Mem 64,
        (wireHeaderOk progBs = false ∧ ws.length < 4 ∨
         wireHeaderOk progBs = true ∧ ws.length < 3 * (progBs.length / 8)) →
        (Eq (progBs.At modPtr) ⋆ array64 wsPtr ws ⋆ R) m' →
        Q (0#64, ()) m') ∧
      (∀ (ws' : List (BitVec 64)) (m' : Mem 64),
        ws'.length = ws.length →
        WsHolds ws' (emitMod progBs) →
        (Eq (progBs.At modPtr) ⋆ array64 wsPtr ws' ⋆ R) m' →
        (wireHeaderOk progBs = false → 4 ≤ ws.length → Q (1#64, ()) m') ∧
        (wireHeaderOk progBs = true → 3 * (progBs.length / 8) ≤ ws.length → Q (2#64, ()) m'))

/-! ## 3. Canonical Spec Table & Environment -/

def sfiWrapC0Specs : List SpecEntry :=
  [ ⟨"lqb0_load_le", _, _, lqb0LoadLeSpec, true⟩,
    ⟨"lqb0_store_le", _, _, lqb0StoreLeSpec, true⟩,
    ⟨"lqb0_mem_width", _, _, lqb0MemWidthSpec, true⟩,
    ⟨"lqb0_validate_mod", _, _, lqb0ValidateModSpec, true⟩,
    ⟨"sfi_build_fn_offs", _, _, sfiBuildFnOffsSpec, true⟩,
    ⟨"sfi_instr_valid", _, _, sfiInstrValidSpec, true⟩,
    ⟨"sfi_guard_ok", _, _, sfiGuardOkSpec, true⟩,
    ⟨"sfi_jump_ok", _, _, sfiJumpOkSpec, true⟩,
    ⟨"sfi_module_ok", _, _, sfiModuleOkSpec, true⟩,
    ⟨"sfi_emit_len", _, _, sfiEmitLenSpec, true⟩,
    ⟨"sfi_build_pc_map", _, _, sfiBuildPcMapSpec, true⟩,
    ⟨"sfi_copy_mod", _, _, sfiCopyModSpec, true⟩,
    ⟨"sfi_wrap_fn", _, _, sfiWrapFnSpec, true⟩,
    ⟨"sfi_wrap_mod", _, _, sfiWrapModSpec, true⟩,
    ⟨"sfi_materialize_mod", _, _, sfiMaterializeModSpec, true⟩ ]

def sfiWrapC0Env : Env :=
  Env.ofTable sfiWrapC0Specs

end

end LeanQbe.T.Examples.LeanKernel.Accel.SfiWrapC0
