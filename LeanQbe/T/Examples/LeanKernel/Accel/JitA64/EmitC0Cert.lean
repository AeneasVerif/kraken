/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.Interp
public import LeanQbe.T.Examples.LeanKernel.Accel.JitCommon.MemLemmas
public import LeanQbe.T.Examples.LeanKernel.Accel.JitA64.EmitC0
public import LeanQbe.T.Examples.LeanKernel.Accel.JitA64.EmitC0Spec
public import LeanQbe.T.Examples.LeanKernel.Accel.SfiWrapC0.Proofs
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.C0StepRules
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Examples.LeanKernel.Accel.JitA64.EmitC0ProofsEmit
import LeanQbe.T.Examples.LeanKernel.Accel.JitA64.EmitC0ProofsFns
import LeanQbe.T.Examples.LeanKernel.Accel.JitA64.EmitC0Proofs
meta import LeanQbe.T.Native.Std3Guard

/-!
# Arch-Free C0 AArch64 Emitter Native Procedure & Stage T2 Certificate (`JitA64.EmitC0Cert`)

Zero ISA *semantics* imports (`<= std3` verified via single-pass `#assert_std3`):
1. `jitA64EmitMod_ok`: closed `ModuleOk jitA64EmitEnv jitA64Emit_module` (`30` functions =
   `15` shared strictly-linear `SfiWrapC0` + `15` AArch64 backend functions).
2. `jitA64EmitUnit : QbeUnit`: verified C0 `LQBA -> AArch64` byte emitter unit.
3. `jitA64EmitProc (outCap workWords : Nat) : NativeProc`: arch-free verified 6-arg Stage T2 C ABI
   `jita64_emit(mod_ptr, mod_len, out_ptr, out_cap, work_ptr, work_cap_bytes) -> status` reading
   back `#[(0, outCap), (1, 32)]` (code bytes + 4-word `JitEmitMeta` in `work_ptr[0..3]`).
4. Arch-parametric `Realization sem jitA64EmitUnit` lifting theorems (`jitA64Emit_realized_sound`,
   `jitA64Emit_realized_meta`, `jitA64Emit_realized_complete`,
   `jitA64Emit_realized_exists_returns`, `jitA64Emit_realized_consistent`) and `runJitA64EmitQbe` /
   `runJitA64EmitQbeBA` soundness.
5. Closed `JitA64EmitCert` bundle and single-pass `#assert_std3` audit.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Accel.JitA64

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.LeanKernel.Accel
open LeanQbe.T.Examples.LeanKernel.Accel.CoreVM
open LeanQbe.T.Examples.LeanKernel.Accel.JitCommon
open LeanQbe.T.Examples.LeanKernel.Accel.SfiWrapC0

/-! ## 1. Closed Composed Module Soundness (`jitA64EmitMod_ok`, 30 Functions) -/

theorem jitA64EmitSpecs_nodup : (jitA64EmitSpecs.map SpecEntry.name).Nodup := by decide

private theorem jitA64EmitEnv_has_of_mem {e : SpecEntry} (he : e ∈ jitA64EmitSpecs) :
    jitA64EmitEnv.Has e.name e.eff :=
  fun _ _ _ _ h => Env.ofTable_of_mem he jitA64EmitSpecs_nodup h

theorem jitA64EmitEnv_has_load_le : jitA64EmitEnv.Has "lqb0_load_le" lqb0LoadLeSpec :=
  jitA64EmitEnv_has_of_mem (e := ⟨"lqb0_load_le", _, _, lqb0LoadLeSpec, true⟩)
    (by simp [jitA64EmitSpecs, sfiWrapC0Specs])
theorem jitA64EmitEnv_has_store_le : jitA64EmitEnv.Has "lqb0_store_le" lqb0StoreLeSpec :=
  jitA64EmitEnv_has_of_mem (e := ⟨"lqb0_store_le", _, _, lqb0StoreLeSpec, true⟩)
    (by simp [jitA64EmitSpecs, sfiWrapC0Specs])
theorem jitA64EmitEnv_has_mem_width : jitA64EmitEnv.Has "lqb0_mem_width" lqb0MemWidthSpec :=
  jitA64EmitEnv_has_of_mem (e := ⟨"lqb0_mem_width", _, _, lqb0MemWidthSpec, true⟩)
    (by simp [jitA64EmitSpecs, sfiWrapC0Specs])
theorem jitA64EmitEnv_has_validate_mod :
    jitA64EmitEnv.Has "lqb0_validate_mod" lqb0ValidateModSpec :=
  jitA64EmitEnv_has_of_mem (e := ⟨"lqb0_validate_mod", _, _, lqb0ValidateModSpec, true⟩)
    (by simp [jitA64EmitSpecs, sfiWrapC0Specs])
theorem jitA64EmitEnv_has_build_fn_offs :
    jitA64EmitEnv.Has "sfi_build_fn_offs" sfiBuildFnOffsSpec :=
  jitA64EmitEnv_has_of_mem (e := ⟨"sfi_build_fn_offs", _, _, sfiBuildFnOffsSpec, true⟩)
    (by simp [jitA64EmitSpecs, sfiWrapC0Specs])
theorem jitA64EmitEnv_has_instr_valid :
    jitA64EmitEnv.Has "sfi_instr_valid" sfiInstrValidSpec :=
  jitA64EmitEnv_has_of_mem (e := ⟨"sfi_instr_valid", _, _, sfiInstrValidSpec, true⟩)
    (by simp [jitA64EmitSpecs, sfiWrapC0Specs])
theorem jitA64EmitEnv_has_guard_ok : jitA64EmitEnv.Has "sfi_guard_ok" sfiGuardOkSpec :=
  jitA64EmitEnv_has_of_mem (e := ⟨"sfi_guard_ok", _, _, sfiGuardOkSpec, true⟩)
    (by simp [jitA64EmitSpecs, sfiWrapC0Specs])
theorem jitA64EmitEnv_has_jump_ok : jitA64EmitEnv.Has "sfi_jump_ok" sfiJumpOkSpec :=
  jitA64EmitEnv_has_of_mem (e := ⟨"sfi_jump_ok", _, _, sfiJumpOkSpec, true⟩)
    (by simp [jitA64EmitSpecs, sfiWrapC0Specs])
theorem jitA64EmitEnv_has_module_ok : jitA64EmitEnv.Has "sfi_module_ok" sfiModuleOkSpec :=
  jitA64EmitEnv_has_of_mem (e := ⟨"sfi_module_ok", _, _, sfiModuleOkSpec, true⟩)
    (by simp [jitA64EmitSpecs, sfiWrapC0Specs])
theorem jitA64EmitEnv_has_emit_len : jitA64EmitEnv.Has "sfi_emit_len" sfiEmitLenSpec :=
  jitA64EmitEnv_has_of_mem (e := ⟨"sfi_emit_len", _, _, sfiEmitLenSpec, true⟩)
    (by simp [jitA64EmitSpecs, sfiWrapC0Specs])
theorem jitA64EmitEnv_has_build_pc_map :
    jitA64EmitEnv.Has "sfi_build_pc_map" sfiBuildPcMapSpec :=
  jitA64EmitEnv_has_of_mem (e := ⟨"sfi_build_pc_map", _, _, sfiBuildPcMapSpec, true⟩)
    (by simp [jitA64EmitSpecs, sfiWrapC0Specs])
theorem jitA64EmitEnv_has_copy_mod : jitA64EmitEnv.Has "sfi_copy_mod" sfiCopyModSpec :=
  jitA64EmitEnv_has_of_mem (e := ⟨"sfi_copy_mod", _, _, sfiCopyModSpec, true⟩)
    (by simp [jitA64EmitSpecs, sfiWrapC0Specs])
theorem jitA64EmitEnv_has_wrap_fn : jitA64EmitEnv.Has "sfi_wrap_fn" sfiWrapFnSpec :=
  jitA64EmitEnv_has_of_mem (e := ⟨"sfi_wrap_fn", _, _, sfiWrapFnSpec, true⟩)
    (by simp [jitA64EmitSpecs, sfiWrapC0Specs])
theorem jitA64EmitEnv_has_wrap_mod : jitA64EmitEnv.Has "sfi_wrap_mod" sfiWrapModSpec :=
  jitA64EmitEnv_has_of_mem (e := ⟨"sfi_wrap_mod", _, _, sfiWrapModSpec, true⟩)
    (by simp [jitA64EmitSpecs, sfiWrapC0Specs])
theorem jitA64EmitEnv_has_materialize_mod :
    jitA64EmitEnv.Has "sfi_materialize_mod" sfiMaterializeModSpec :=
  jitA64EmitEnv_has_of_mem (e := ⟨"sfi_materialize_mod", _, _, sfiMaterializeModSpec, true⟩)
    (by simp [jitA64EmitSpecs, sfiWrapC0Specs])
theorem jitA64EmitEnv_has_arm_len : jitA64EmitEnv.Has "jea_arm_len" jeaArmLenSpec :=
  jitA64EmitEnv_has_of_mem (e := ⟨"jea_arm_len", _, _, jeaArmLenSpec, true⟩)
    (by simp [jitA64EmitSpecs, jitA64BackendSpecs])
theorem jitA64EmitEnv_has_code_arm_len :
    jitA64EmitEnv.Has "jea_code_arm_len" jeaCodeArmLenSpec :=
  jitA64EmitEnv_has_of_mem (e := ⟨"jea_code_arm_len", _, _, jeaCodeArmLenSpec, true⟩)
    (by simp [jitA64EmitSpecs, jitA64BackendSpecs])
theorem jitA64EmitEnv_has_fn_start : jitA64EmitEnv.Has "jea_fn_start" jeaFnStartSpec :=
  jitA64EmitEnv_has_of_mem (e := ⟨"jea_fn_start", _, _, jeaFnStartSpec, true⟩)
    (by simp [jitA64EmitSpecs, jitA64BackendSpecs])
theorem jitA64EmitEnv_has_put : jitA64EmitEnv.Has "jea_put" jeaPutSpec :=
  jitA64EmitEnv_has_of_mem (e := ⟨"jea_put", _, _, jeaPutSpec, true⟩)
    (by simp [jitA64EmitSpecs, jitA64BackendSpecs])
theorem jitA64EmitEnv_has_bword : jitA64EmitEnv.Has "jea_bword" jeaBwordSpec :=
  jitA64EmitEnv_has_of_mem (e := ⟨"jea_bword", _, _, jeaBwordSpec, true⟩)
    (by simp [jitA64EmitSpecs, jitA64BackendSpecs])
theorem jitA64EmitEnv_has_emit_stub : jitA64EmitEnv.Has "jea_emit_stub" jeaEmitStubSpec :=
  jitA64EmitEnv_has_of_mem (e := ⟨"jea_emit_stub", _, _, jeaEmitStubSpec, true⟩)
    (by simp [jitA64EmitSpecs, jitA64BackendSpecs])
theorem jitA64EmitEnv_has_emit_prologue :
    jitA64EmitEnv.Has "jea_emit_prologue" jeaEmitPrologueSpec :=
  jitA64EmitEnv_has_of_mem (e := ⟨"jea_emit_prologue", _, _, jeaEmitPrologueSpec, true⟩)
    (by simp [jitA64EmitSpecs, jitA64BackendSpecs])
theorem jitA64EmitEnv_has_emit_binop : jitA64EmitEnv.Has "jea_emit_binop" jeaEmitBinopSpec :=
  jitA64EmitEnv_has_of_mem (e := ⟨"jea_emit_binop", _, _, jeaEmitBinopSpec, true⟩)
    (by simp [jitA64EmitSpecs, jitA64BackendSpecs])
theorem jitA64EmitEnv_has_emit_mem : jitA64EmitEnv.Has "jea_emit_mem" jeaEmitMemSpec :=
  jitA64EmitEnv_has_of_mem (e := ⟨"jea_emit_mem", _, _, jeaEmitMemSpec, true⟩)
    (by simp [jitA64EmitSpecs, jitA64BackendSpecs])
theorem jitA64EmitEnv_has_emit_call : jitA64EmitEnv.Has "jea_emit_call" jeaEmitCallSpec :=
  jitA64EmitEnv_has_of_mem (e := ⟨"jea_emit_call", _, _, jeaEmitCallSpec, true⟩)
    (by simp [jitA64EmitSpecs, jitA64BackendSpecs])
theorem jitA64EmitEnv_has_emit_check : jitA64EmitEnv.Has "jea_emit_check" jeaEmitCheckSpec :=
  jitA64EmitEnv_has_of_mem (e := ⟨"jea_emit_check", _, _, jeaEmitCheckSpec, true⟩)
    (by simp [jitA64EmitSpecs, jitA64BackendSpecs])
theorem jitA64EmitEnv_has_emit_instr : jitA64EmitEnv.Has "jea_emit_instr" jeaEmitInstrSpec :=
  jitA64EmitEnv_has_of_mem (e := ⟨"jea_emit_instr", _, _, jeaEmitInstrSpec, true⟩)
    (by simp [jitA64EmitSpecs, jitA64BackendSpecs])
theorem jitA64EmitEnv_has_emit_fns : jitA64EmitEnv.Has "jea_emit_fns" jeaEmitFnsSpec :=
  jitA64EmitEnv_has_of_mem (e := ⟨"jea_emit_fns", _, _, jeaEmitFnsSpec, true⟩)
    (by simp [jitA64EmitSpecs, jitA64BackendSpecs])
theorem jitA64EmitEnv_has_finish : jitA64EmitEnv.Has "jea_finish" jeaFinishSpec :=
  jitA64EmitEnv_has_of_mem (e := ⟨"jea_finish", _, _, jeaFinishSpec, true⟩)
    (by simp [jitA64EmitSpecs, jitA64BackendSpecs])

theorem jitA64EmitMod_acyclic : jitA64Emit_module.checkAcyclic = true := by t_kernel_rfl

public theorem jitA64EmitMod_ok : LeanQbe.T.ModuleOk jitA64EmitEnv jitA64Emit_module :=
  Env.ofTable_moduleOk jitA64EmitMod_acyclic
    ⟨ SfiWrapC0.lqb0_load_le_wf, SfiWrapC0.lqb0_store_le_wf, SfiWrapC0.lqb0_mem_width_wf,
      SfiWrapC0.lqb0_validate_mod_wf, sfi_build_fn_offs_wf, sfi_instr_valid_wf, sfi_guard_ok_wf,
      sfi_jump_ok_wf, sfi_module_ok_wf, sfi_emit_len_wf, sfi_build_pc_map_wf, sfi_copy_mod_wf,
      sfi_wrap_fn_wf, sfi_wrap_mod_wf, sfi_materialize_mod_wf,
      jea_arm_len_wf, jea_code_arm_len_wf, jea_fn_start_wf, jea_put_wf, jea_bword_wf,
      jea_emit_stub_wf, jea_emit_prologue_wf, jea_emit_binop_wf, jea_emit_mem_wf,
      jea_emit_call_wf, jea_emit_check_wf, jea_emit_instr_wf, jea_emit_fns_wf,
      jea_finish_wf, jita64_emit_wf, trivial ⟩
    ⟨ .of (CoreVM.lqb0_load_le_wp _),
      .of (CoreVM.lqb0_store_le_wp _),
      .of (CoreVM.lqb0_mem_width_wp _),
      .of (CoreVM.lqb0_validate_mod_wp _ jitA64EmitEnv_has_load_le),
      .of (sfi_build_fn_offs_wp _ jitA64EmitEnv_has_load_le),
      .of (sfi_instr_valid_wp _ jitA64EmitEnv_has_load_le),
      .of (sfi_guard_ok_wp _ jitA64EmitEnv_has_load_le jitA64EmitEnv_has_mem_width),
      .of (sfi_jump_ok_wp _ jitA64EmitEnv_has_load_le),
      .of (sfi_module_ok_wp _ jitA64EmitEnv_has_load_le jitA64EmitEnv_has_instr_valid
        jitA64EmitEnv_has_guard_ok jitA64EmitEnv_has_jump_ok),
      .of (sfi_emit_len_wp _ jitA64EmitEnv_has_instr_valid),
      .of (sfi_build_pc_map_wp _ jitA64EmitEnv_has_load_le jitA64EmitEnv_has_emit_len),
      .of (sfi_copy_mod_wp _ jitA64EmitEnv_has_load_le),
      .of (sfi_wrap_fn_wp _ jitA64EmitEnv_has_load_le jitA64EmitEnv_has_mem_width
        jitA64EmitEnv_has_instr_valid),
      .of (sfi_wrap_mod_wp _ jitA64EmitEnv_has_load_le jitA64EmitEnv_has_build_pc_map
        jitA64EmitEnv_has_wrap_fn),
      .of (sfi_materialize_mod_wp _ jitA64EmitEnv_has_load_le jitA64EmitEnv_has_validate_mod
        jitA64EmitEnv_has_build_fn_offs jitA64EmitEnv_has_module_ok jitA64EmitEnv_has_copy_mod
        jitA64EmitEnv_has_wrap_mod),
      .of (jea_arm_len_wp _),
      .of (jea_code_arm_len_wp _ jitA64EmitEnv_has_arm_len),
      .of (jea_fn_start_wp _ jitA64EmitEnv_has_code_arm_len),
      .of (jea_put_wp _ jitA64EmitEnv_has_store_le),
      .of (jea_bword_wp _),
      .of (jea_emit_stub_wp _ jitA64EmitEnv_has_put),
      .of (jea_emit_prologue_wp _ jitA64EmitEnv_has_put),
      .of (jea_emit_binop_wp _ jitA64EmitEnv_has_put),
      .of (jea_emit_mem_wp _ jitA64EmitEnv_has_put),
      .of (jea_emit_call_wp _ jitA64EmitEnv_has_put jitA64EmitEnv_has_bword),
      .of (jea_emit_check_wp _ jitA64EmitEnv_has_put jitA64EmitEnv_has_bword),
      .of (jea_emit_instr_wp _ jitA64EmitEnv_has_put jitA64EmitEnv_has_bword
        jitA64EmitEnv_has_emit_binop jitA64EmitEnv_has_emit_mem jitA64EmitEnv_has_emit_call
        jitA64EmitEnv_has_emit_check),
      .of (jea_emit_fns_wp _ jitA64EmitEnv_has_emit_prologue jitA64EmitEnv_has_emit_instr
        jitA64EmitEnv_has_arm_len jitA64EmitEnv_has_code_arm_len jitA64EmitEnv_has_fn_start),
      .of (jea_finish_wp _ jitA64EmitEnv_has_emit_stub jitA64EmitEnv_has_emit_fns),
      .of (jita64_emit_wp _ jitA64EmitEnv_has_materialize_mod jitA64EmitEnv_has_fn_start
        jitA64EmitEnv_has_finish),
      trivial ⟩

/-! ## 2. Verified `QbeUnit`, Exports, `FlatModule`, & `ModuleNoStackAlloc` -/

/-- Verified 30-function C0 `LQBA -> AArch64` byte emitter `QbeUnit`. -/
@[expose] public def jitA64EmitUnit : QbeUnit :=
  ⟨jitA64Emit_module, jitA64EmitEnv, jitA64EmitMod_ok⟩

/-- Exported C ABI entry symbols of `jitA64EmitUnit`. -/
@[expose] public def jitA64EmitExports : List Sym :=
  ["jita64_emit"]

public theorem jitA64EmitMod_externs : jitA64EmitUnit.mod.externs = [] := rfl

public instance jitA64EmitMod_noStackAlloc : ModuleNoStackAlloc jitA64EmitUnit.mod :=
  ⟨by t_kernel_rfl⟩

/-- Pre-reified `FlatModule` for machine-free verified execution of `jitA64EmitUnit`. -/
@[expose] public def jitA64EmitFlatMod : FlatModule :=
  FlatModule.ofModule jitA64EmitUnit.mod

/-! ## 3. Unified 6-Arg Stage T2 `NativeAbi`, `NativeDom`, `NativePost`, & `NativeProc` -/

/-- Minimal `u64` scratch word count required by `jita64_emit` for a `progLen`-byte module
(`max 4 (3 * (progLen / 8))`, strictly linear `O(total_words)` `SfiWrapC0`). -/
public abbrev jitA64EmitWsWords (progLen : Nat) : Nat :=
  requiredSfiWsWords progLen

/-- Unified 6-arg Stage T2 C ABI of
`jita64_emit(mod_ptr, mod_len, out_ptr, out_cap, work_ptr, work_cap_bytes) -> status`:
- input `0`: raw `LQBA` module bytes (`mod_ptr`, `mod_len`)
- scratch `0`: `outCap`-byte output machine-code buffer (read back as `outs[0]`)
- scratch `1`: `8 * workWords`-byte `u64` workspace (`work_cap_bytes = .scratchLen 1`), first
  `32` bytes read back as `outs[1]` holding 4-word `JitEmitMeta` `[totalBytes, effOutLen,
  effMaxDepth, validHeader]`. -/
@[expose] public def jitA64EmitAbi (outCap workWords : Nat) : NativeAbi :=
  NativeAbi.ofArgs
    #[.ptr 0, .len 0, .scratchPtr 0, .scratchLen 0, .scratchPtr 1, .scratchLen 1]
    #[outCap, 8 * workWords]
    #[(0, outCap), (1, 32)]

/-- Purely structural decidable input domain (Wave 3 P0-2): requires ONLY `4 ≤ workWords` (`≥ 32` B
for the 4-word `work_ptr[0..3]` metadata readback), NOT `requiredSfiWsWords ≤ workWords` —
undersized workspaces cleanly return `status = 3` (`WORK_TOO_SMALL`)! -/
@[expose] public def jitA64EmitDom (outCap workWords : Nat) : NativeDom :=
  fun ins =>
    nativeArenaDom (jitA64EmitAbi outCap workWords) maxNativeArenaBytes ins &&
      decide (ins[0]!.length < maxArenaLen) &&
      decide (4 ≤ workWords)

/-- Postcondition: reads back `outs[0]` (`outCap` bytes) and `outs[1]` (`32`-byte 4-word
`JitEmitMeta`), satisfying `JitEmitWorkRel`. -/
@[expose] public def jitA64EmitPost (outCap workWords : Nat) : NativePost :=
  fun ins obs =>
    obs.outs.size = 2 ∧
    obs.outs[0]!.length = outCap ∧
    obs.outs[1]!.length = 32 ∧
    JitEmitWorkRel ins[0]! outCap workWords obs.rc.toNat
      (decodeJitEmitMeta obs.outs[1]!) obs.outs[0]!

private theorem maxArena_lt_pow64 : maxNativeArenaBytes < 2 ^ 64 := by
  unfold maxNativeArenaBytes
  exact Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 40 < 64)

private theorem bytes64_replicate_zero (n : Nat) :
    bytes64 (List.replicate n (0#64)) = List.replicate (8 * n) (0 : UInt8) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, show 8 * (n + 1) = 8 + 8 * n by omega,
      ← List.replicate_append_replicate, ← ih]
    rfl

private theorem array64_of_zero_bytes {p : BitVec 64} {n : Nat} (h : 8 * n ≤ 2 ^ 64)
    (m : Mem 64) (hm : Eq ((List.replicate (8 * n) (0 : UInt8)).At p) m) :
    array64 p (List.replicate n (0#64)) m := by
  rw [← hm, ← bytes64_replicate_zero]
  exact array64_bytes p _ (by simpa using h)

private theorem list_head_le {xs : List (List UInt8)} (h : 1 ≤ xs.length) :
    (xs[0]'(by omega)).length ≤ (xs.map List.length).sum := by
  rcases xs with _ | ⟨x0, _⟩
  · simp at h
  · simp

private theorem array64_imp_bytes (a : BitVec 64) (xs : List (BitVec 64))
    (h : 8 * xs.length ≤ 2 ^ 64) {m : Mem 64} (hm : array64 a xs m) :
    m = (bytes64 xs).At a := by
  induction xs generalizing a m with
  | nil =>
    rw [array64_nil, emp_iff] at hm
    exact hm.trans (list_At_nil_eq_empty a).symm
  | cons x xs ih =>
    rw [array64_cons] at hm
    obtain ⟨m1, m2, rfl, _, rfl, hm2⟩ := sep_iff.mp hm
    have hm2' := ih (a + 8) (by simp at h; omega) hm2
    have hl : (Int.toBytes 8 x.toInt).length + (bytes64 xs).length ≤ 2 ^ 64 := by
      simp only [Int.toBytes_length, bytes64_length]; simp at h; omega
    rw [hm2']
    have hEq := List.At_append (Int.toBytes 8 x.toInt) (bytes64 xs) a hl
    rw [Int.toBytes_length] at hEq
    exact hEq.symm

private theorem loadBytes32_array64 {p : BitVec 64} {ws : List (BitVec 64)} {R : Mem 64 → Prop}
    {m : Mem 64} (h4 : 4 ≤ ws.length) (hm : (array64 p ws ⋆ R) m) :
    ∃ metaBs : List UInt8,
      metaBs.length = 32 ∧
      m.loadBytes p 32 = some metaBs ∧
      decodeJitEmitMeta metaBs = metaOfWords ws := by
  match ws, h4 with
  | w0 :: w1 :: w2 :: w3 :: rest, _ =>
    have hsplit : array64 p (w0 :: w1 :: w2 :: w3 :: rest) =
        (array64 p [w0, w1, w2, w3] ⋆ array64 (p + BitVec.ofNat 64 (8 * 4)) rest) :=
      array64_append (xs := [w0, w1, w2, w3]) (ys := rest) p
    rw [hsplit] at hm
    have hm0 : (array64 p [w0, w1, w2, w3] ⋆
        (array64 (p + BitVec.ofNat 64 (8 * 4)) rest ⋆ R)) m := sep_ac hm
    have hm1 : (Eq ((bytes64 [w0, w1, w2, w3]).At p) ⋆
        (array64 (p + BitVec.ofNat 64 (8 * 4)) rest ⋆ R)) m :=
      sep_mono (fun _ h => (array64_imp_bytes p [w0, w1, w2, w3] (by simp) h).symm) hm0
    have hlen32 : (bytes64 [w0, w1, w2, w3]).length = 32 := by
      simp [bytes64, Int.toBytes_length]
    have hload : m.loadBytes p 32 = some (bytes64 [w0, w1, w2, w3]) := by
      rw [← hlen32]
      exact loadBytes_sep_At (by omega) hm1
    refine ⟨bytes64 [w0, w1, w2, w3], hlen32, hload, ?_⟩
    have hl0 : (Int.toBytes 8 w0.toInt).length = 8 := Int.toBytes_length 8 _
    have hl1 : (Int.toBytes 8 w1.toInt).length = 8 := Int.toBytes_length 8 _
    have hl2 : (Int.toBytes 8 w2.toInt).length = 8 := Int.toBytes_length 8 _
    have hl3 : (Int.toBytes 8 w3.toInt).length = 8 := Int.toBytes_length 8 _
    have hb : bytes64 [w0, w1, w2, w3] =
        Int.toBytes 8 w0.toInt ++
          (Int.toBytes 8 w1.toInt ++
            (Int.toBytes 8 w2.toInt ++ Int.toBytes 8 w3.toInt)) := by
      simp [bytes64]
    have ht0 : (bytes64 [w0, w1, w2, w3]).take 8 = Int.toBytes 8 w0.toInt := by
      rw [hb, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    have ht1 : ((bytes64 [w0, w1, w2, w3]).drop 8).take 8 = Int.toBytes 8 w1.toInt := by
      rw [hb, List.drop_append_of_le_length (by omega),
        List.drop_eq_nil_of_le (by omega), List.nil_append,
        List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    have ht2 : ((bytes64 [w0, w1, w2, w3]).drop 16).take 8 = Int.toBytes 8 w2.toInt := by
      rw [hb, ← List.append_assoc,
        List.drop_append_of_le_length (by simp [hl0, hl1]),
        List.drop_eq_nil_of_le (by simp [hl0, hl1]), List.nil_append,
        List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    have ht3 : ((bytes64 [w0, w1, w2, w3]).drop 24).take 8 = Int.toBytes 8 w3.toInt := by
      rw [hb, ← List.append_assoc, ← List.append_assoc,
        List.drop_append_of_le_length (by simp [hl0, hl1, hl2]),
        List.drop_eq_nil_of_le (by simp [hl0, hl1, hl2]), List.nil_append,
        List.take_of_length_le (by omega)]
    unfold decodeJitEmitMeta metaOfWords
    rw [ht0, ht1, ht2, ht3,
      decodeU64LE_toBytes8, decodeU64LE_toBytes8, decodeU64LE_toBytes8, decodeU64LE_toBytes8]
    rfl

public theorem jitA64Emit_callSpec (outCap workWords : Nat) (hw4 : 4 ≤ workWords) :
    QbeCallSpec jitA64EmitUnit "jita64_emit" (jitA64EmitAbi outCap workWords)
      (jitA64EmitDom outCap workWords) (jitA64EmitPost outCap workWords) := by
  refine ⟨jita64_emit_body,
    by simp [jitA64EmitUnit, jitA64Emit_module, jitA64Emit_fns, sfiWrapC0_fns, jitA64Backend_fns,
      jita64_emit, nativeSig, jitA64EmitAbi, NativeAbi.ofArgs],
    by simp [NativeAbi.scratchWellFormed, NativeAbi.outsWellFormed,
      jitA64EmitAbi, NativeAbi.ofArgs]; omega,
    fun ins hdom => by
      simp only [jitA64EmitDom, Bool.and_eq_true] at hdom
      exact hdom.1.1, ?_⟩
  intro ins hdom inBufs scrBufs hin hscr _ _ m hm
  have hmaxLt := maxArena_lt_pow64
  simp only [jitA64EmitDom, Bool.and_eq_true, decide_eq_true_eq] at hdom
  obtain ⟨⟨harenaDom, hlenLt⟩, _⟩ := hdom
  have hsum : (ins.toList.map List.length).sum + (outCap + 8 * workWords) ≤
      maxNativeArenaBytes := by
    have hx := of_decide_eq_true (NativeAbi.extra_of_guardDom harenaDom)
    simpa [jitA64EmitAbi, NativeAbi.ofArgs] using hx
  have hwfAbi := NativeAbi.wellFormed_of_guardDom harenaDom
  have hins1 : 1 ≤ ins.size := by
    simp [NativeAbi.wellFormed, jitA64EmitAbi, NativeAbi.ofArgs] at hwfAbi; omega
  rcases hin with ⟨hinLen, hinEq⟩
  rcases hscr with ⟨hscrLen, hscrEq⟩
  have hscr2 : scrBufs.length = 2 := by
    simpa [jitA64EmitAbi, NativeAbi.ofArgs] using hscrLen
  rcases inBufs with _ | ⟨⟨p0, b0⟩, inRest⟩
  · simp at hinLen; omega
  rcases scrBufs with _ | ⟨⟨po, out0⟩, _ | ⟨⟨pw, ws0⟩, scrRest⟩⟩
  · simp at hscr2
  · simp at hscr2
  have hrest : scrRest = [] := by simpa using hscr2
  subst hrest
  have hb0 : b0 = ins[0] := hinEq 0 (by omega)
  have hi0 : ins[0]! = b0 := by rw [hb0, getElem!_pos ins 0 (by omega)]
  have hout0 : out0 = List.replicate outCap 0 :=
    hscrEq 0 (by simp [jitA64EmitAbi, NativeAbi.ofArgs])
  have hws0 : ws0 = List.replicate (8 * workWords) 0 :=
    hscrEq 1 (by simp [jitA64EmitAbi, NativeAbi.ofArgs])
  have hb0le : b0.length ≤ (ins.toList.map List.length).sum := by
    rw [hb0]
    change (ins.toList[0]'(by simp; omega)).length ≤ _
    exact list_head_le (xs := ins.toList) (by simp; omega)
  have hlen0 : b0.length = (BitVec.ofNat 64 b0.length).toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hcap : (BitVec.ofNat 64 out0.length).toNat = outCap := by
    rw [hout0, List.length_replicate, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hwcap : (BitVec.ofNat 64 ws0.length).toNat = 8 * workWords := by
    rw [hws0, List.length_replicate, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hm' : (Eq (b0.At p0) ⋆ Eq (out0.At po) ⋆
      array64 pw (List.replicate workWords (0#64)) ⋆ arenaMem inRest) m := by
    dsimp only [arenaMem] at hm
    rw [sep_emp] at hm
    have hm2 : (Eq (ws0.At pw) ⋆ (Eq (b0.At p0) ⋆ Eq (out0.At po) ⋆ arenaMem inRest)) m :=
      sep_ac hm
    rw [hws0] at hm2
    have hm3 := sep_mono (array64_of_zero_bytes (p := pw) (n := workWords) (by omega)) hm2
    exact sep_ac hm3
  simp only [jitA64EmitUnit, nativeArgs, evalNativeArg, jitA64EmitAbi, NativeAbi.ofArgs,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  refine jita64_emit_wp jitA64EmitEnv jitA64EmitEnv_has_materialize_mod
    jitA64EmitEnv_has_fn_start jitA64EmitEnv_has_finish _ m _ _
    ⟨b0, out0, List.replicate workWords (0#64), arenaMem inRest, hlen0, by rwa [← hi0],
      hcap.symm ▸ (by rw [hout0, List.length_replicate]), by simp [hw4],
      by simp [hwcap], by simp; omega, hm', ?_⟩
  intro rc outBs' ws' m' hrel hlenOut hlenWs hmOut
  have hol : outBs'.length = outCap := by rw [hlenOut, hout0, List.length_replicate]
  have hwl : ws'.length = workWords := by simpa using hlenWs
  have hmOutFirst : (Eq (outBs'.At po) ⋆
      (Eq (b0.At p0) ⋆ array64 pw ws' ⋆ arenaMem inRest)) m' := sep_ac hmOut
  have hload0 : m'.loadBytes po outCap = some outBs' := by
    rw [← hol]
    exact loadBytes_sep_At (by rw [hol]; omega) hmOutFirst
  have hmWsFirst : (array64 pw ws' ⋆
      (Eq (b0.At p0) ⋆ Eq (outBs'.At po) ⋆ arenaMem inRest)) m' := sep_ac hmOut
  obtain ⟨metaBs, hmetaLen, hload1, hmetaDec⟩ :=
    loadBytes32_array64 (by omega : 4 ≤ ws'.length) hmWsFirst
  have hro : ArenaReadsOuts m' [(po, out0), (pw, ws0)]
      #[(0, outCap), (1, 32)] #[outBs', metaBs] := by
    refine ⟨rfl, fun k hk => ?_⟩
    match k with
    | 0 => simpa [List.getD] using hload0
    | 1 => simpa [List.getD] using hload1
    | k + 2 => have : k + 2 < 2 := hk; omega
  refine ⟨#[outBs', metaBs], hro, ?_⟩
  dsimp only [jitA64EmitPost]
  rw [hi0]
  change #[outBs', metaBs].size = 2 ∧ outBs'.length = outCap ∧ metaBs.length = 32 ∧
    JitEmitWorkRel b0 outCap workWords rc.toNat (decodeJitEmitMeta metaBs) outBs'
  rw [hmetaDec]
  refine ⟨rfl, hol, hmetaLen, ?_⟩
  simpa [hcap] using hrel

/-- Arch-free verified `NativeProc` for 6-arg Stage T2 `jita64_emit` (`4 ≤ workWords`). -/
@[expose] public def jitA64EmitProc (outCap workWords : Nat) (hw4 : 4 ≤ workWords) :
    NativeProc where
  unit := jitA64EmitUnit
  fn := "jita64_emit"
  abi := jitA64EmitAbi outCap workWords
  dom := jitA64EmitDom outCap workWords
  post := jitA64EmitPost outCap workWords
  spec := jitA64Emit_callSpec outCap workWords hw4

public instance (outCap workWords : Nat) (hw4 : 4 ≤ workWords) :
    ModuleNoStackAlloc (jitA64EmitProc outCap workWords hw4).unit.mod :=
  jitA64EmitMod_noStackAlloc

public theorem jitA64EmitDom_of_fit {progBs : List UInt8} {outCap workWords : Nat}
    (hlen : progBs.length < maxArenaLen) (hw4 : 4 ≤ workWords)
    (hfit : progBs.length + outCap + 8 * workWords ≤ maxNativeArenaBytes) :
    jitA64EmitDom outCap workWords #[progBs] = true := by
  simp only [jitA64EmitDom, nativeArenaDom, NativeAbi.guardDom,
    Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨?_, ?_⟩, hlen⟩, hw4⟩
  · simp [NativeAbi.wellFormed, NativeAbi.outsWellFormed, jitA64EmitAbi, NativeAbi.ofArgs]; omega
  · simp only [jitA64EmitAbi, NativeAbi.ofArgs, List.toList_toArray,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega

/-! ## 4. Arch-Parametric `Realization sem jitA64EmitUnit` Lifting Theorems (`<= std3`) -/

/-- For ANY machine byte-semantics `sem` (x86-64 or AArch64) and ANY `workWords ≥ 4`,
`jita64_emit` refines `JitEmitWorkRel` (cleanly returning `status = 3` on undersized workspaces). -/
public theorem jitA64Emit_realized_sound {sem : NativeSem} (R : Realization sem jitA64EmitUnit)
    (hexp : "jita64_emit" ∈ R.exports) {progBs : List UInt8} {outCap workWords : Nat}
    {obs : NativeObs}
    (hlen : progBs.length < maxArenaLen) (hw4 : 4 ≤ workWords)
    (hfit : progBs.length + outCap + 8 * workWords ≤ maxNativeArenaBytes)
    (hret : R.image.Returns sem "jita64_emit" (jitA64EmitAbi outCap workWords) #[progBs] obs) :
    jitA64EmitPost outCap workWords #[progBs] obs :=
  CodeImage.post_of_returns (R.lift hexp (jitA64Emit_callSpec outCap workWords hw4))
    (jitA64EmitDom_of_fit hlen hw4 hfit) hret

/-- Stage T2 full metadata contract under ANY `Realization`: whenever
`requiredSfiWsWords progBs.length ≤ workWords`, `work_ptr[0..3]` and `out_ptr` satisfy
`JitEmitMetaRel` (`0 = OK`, `1 = CODE_TOO_LARGE`, `2 = OUT_TOO_SMALL`). -/
public theorem jitA64Emit_realized_meta {sem : NativeSem} (R : Realization sem jitA64EmitUnit)
    (hexp : "jita64_emit" ∈ R.exports) {progBs : List UInt8} {outCap workWords : Nat}
    {obs : NativeObs}
    (hlen : progBs.length < maxArenaLen) (hws : jitA64EmitWsWords progBs.length ≤ workWords)
    (hfit : progBs.length + outCap + 8 * workWords ≤ maxNativeArenaBytes)
    (hret : R.image.Returns sem "jita64_emit" (jitA64EmitAbi outCap workWords) #[progBs] obs) :
    JitEmitMetaRel progBs outCap obs.rc.toNat (decodeJitEmitMeta obs.outs[1]!) obs.outs[0]! := by
  have hw4 : 4 ≤ workWords := Nat.le_trans (Nat.le_max_left _ _) hws
  have hpost := jitA64Emit_realized_sound R hexp hlen hw4 hfit hret
  have hrel := hpost.2.2.2
  unfold JitEmitWorkRel at hrel
  simpa [hws] using hrel

/-- Completeness under ANY `Realization`: when `requiredSfiWsWords ≤ workWords` and
`jitCompileLqb0` succeeds with `img.text.size ≤ outCap`, every native run returns `rc = 0` (`OK`),
`meta.totalBytes = img.text.size`, and `outs[0]!.take img.text.size = img.text.toList`. -/
public theorem jitA64Emit_realized_complete {sem : NativeSem}
    (R : Realization sem jitA64EmitUnit) (hexp : "jita64_emit" ∈ R.exports)
    {progBs : List UInt8} {outCap workWords : Nat} {obs : NativeObs} {img : CodeImage}
    (hlen : progBs.length < maxArenaLen) (hws : jitA64EmitWsWords progBs.length ≤ workWords)
    (hfit : progBs.length + outCap + 8 * workWords ≤ maxNativeArenaBytes)
    (hret : R.image.Returns sem "jita64_emit" (jitA64EmitAbi outCap workWords) #[progBs] obs)
    (hc : jitCompileLqb0 (JitCommon.encodeBytesU8 progBs) = .ok img)
    (hcap : img.text.size ≤ outCap) :
    obs.rc.toNat = emitStatusOk ∧
    (decodeJitEmitMeta obs.outs[1]!).totalBytes = img.text.size ∧
    obs.outs[0]!.take img.text.size = img.text.toList := by
  have hm := jitA64Emit_realized_meta R hexp hlen hws hfit hret
  obtain ⟨_, _, _, hmatch⟩ := hm
  rw [hc] at hmatch
  obtain ⟨htot, hif⟩ := hmatch
  rw [ite_eq_left hcap] at hif
  exact ⟨hif.1, htot, hif.2⟩

/-- Totality on any admitted module (`4 ≤ workWords`) under any `Realization`. -/
public theorem jitA64Emit_realized_exists_returns {sem : NativeSem}
    (R : Realization sem jitA64EmitUnit) (hexp : "jita64_emit" ∈ R.exports)
    {progBs : List UInt8} {outCap workWords : Nat}
    (hlen : progBs.length < maxArenaLen) (hw4 : 4 ≤ workWords)
    (hfit : progBs.length + outCap + 8 * workWords ≤ maxNativeArenaBytes) :
    ∃ obs,
      R.image.Returns sem "jita64_emit" (jitA64EmitAbi outCap workWords) #[progBs] obs ∧
      (jitA64EmitProc outCap workWords hw4).Returns #[progBs] obs ∧
      jitA64EmitPost outCap workWords #[progBs] obs :=
  R.exists_returns (P := jitA64EmitProc outCap workWords hw4) hexp
    (jitA64EmitDom_of_fit hlen hw4 hfit)

/-- Non-vacuity / consistency on any admitted module under any `Realization`. -/
public theorem jitA64Emit_realized_consistent {sem : NativeSem}
    (R : Realization sem jitA64EmitUnit) (hexp : "jita64_emit" ∈ R.exports)
    {progBs : List UInt8} {outCap workWords : Nat}
    (hlen : progBs.length < maxArenaLen) (hw4 : 4 ≤ workWords)
    (hfit : progBs.length + outCap + 8 * workWords ≤ maxNativeArenaBytes) :
    ¬ QbeCallSpec jitA64EmitUnit "jita64_emit" (jitA64EmitAbi outCap workWords)
        (jitA64EmitDom outCap workWords) (fun _ _ => False) := by
  intro hfalse
  obtain ⟨obs, hret, _⟩ := jitA64Emit_realized_exists_returns R hexp hlen hw4 hfit
  exact CodeImage.post_of_returns (R.lift hexp hfalse) (jitA64EmitDom_of_fit hlen hw4 hfit) hret

/-! ## 5. Computable Machine-Free QBE Execution (`runJitA64EmitQbe`, `runJitA64EmitQbeBA`) -/

@[expose] public def runJitA64EmitQbe (progBs : List UInt8) (outCap workWords qbeFuel : Nat) :
    InterpCallResult :=
  interpFlatCall jitA64EmitFlatMod "jita64_emit" (jitA64EmitAbi outCap workWords) #[progBs] qbeFuel

@[expose] public def runJitA64EmitQbeBA (progBs : List UInt8) (outCap workWords qbeFuel : Nat) :
    InterpCallResult :=
  (interpFlatCallBA jitA64EmitFlatMod "jita64_emit" (jitA64EmitAbi outCap workWords)
    (inputsToByteArrays #[progBs]) qbeFuel).toCallResult

public theorem runJitA64EmitQbe_sound {progBs : List UInt8} {outCap workWords qbeFuel : Nat}
    {obs : NativeObs}
    (hlen : progBs.length < maxArenaLen) (hw4 : 4 ≤ workWords)
    (hfit : progBs.length + outCap + 8 * workWords ≤ maxNativeArenaBytes)
    (hrun : runJitA64EmitQbe progBs outCap workWords qbeFuel = .ok obs) :
    jitA64EmitPost outCap workWords #[progBs] obs := by
  have hret := interpFlatCall_returns (P := jitA64EmitProc outCap workWords hw4)
    jitA64EmitMod_externs (jitA64EmitDom_of_fit hlen hw4 hfit) hrun
    (FlatModule.ofModule_refines jitA64EmitUnit.mod)
  exact NativeProc.post_of_returns hret

public theorem runJitA64EmitQbeBA_sound {progBs : List UInt8} {outCap workWords qbeFuel : Nat}
    {obs : NativeObs}
    (hlen : progBs.length < maxArenaLen) (hw4 : 4 ≤ workWords)
    (hfit : progBs.length + outCap + 8 * workWords ≤ maxNativeArenaBytes)
    (hrun : runJitA64EmitQbeBA progBs outCap workWords qbeFuel = .ok obs) :
    jitA64EmitPost outCap workWords #[progBs] obs := by
  unfold runJitA64EmitQbeBA at hrun
  rw [interpFlatCallBA_eq_interpFlatCall] at hrun
  exact runJitA64EmitQbe_sound hlen hw4 hfit hrun

/-! ## 6. Closed `JitA64EmitCert` Bundle, Witness, & Single-Pass `<= std3` Audit -/

public structure JitA64EmitCert : Prop where
  mod_ok : LeanQbe.T.ModuleOk jitA64EmitEnv jitA64Emit_module
  no_stack_alloc : ModuleNoStackAlloc jitA64EmitUnit.mod
  call_spec : ∀ outCap workWords, 4 ≤ workWords →
    QbeCallSpec jitA64EmitUnit "jita64_emit" (jitA64EmitAbi outCap workWords)
      (jitA64EmitDom outCap workWords) (jitA64EmitPost outCap workWords)
  realized_sound : ∀ {sem : NativeSem} (R : Realization sem jitA64EmitUnit),
    "jita64_emit" ∈ R.exports →
    ∀ {progBs : List UInt8} {outCap workWords : Nat} {obs : NativeObs},
      progBs.length < maxArenaLen → 4 ≤ workWords →
      progBs.length + outCap + 8 * workWords ≤ maxNativeArenaBytes →
      R.image.Returns sem "jita64_emit" (jitA64EmitAbi outCap workWords) #[progBs] obs →
      jitA64EmitPost outCap workWords #[progBs] obs
  realized_meta : ∀ {sem : NativeSem} (R : Realization sem jitA64EmitUnit),
    "jita64_emit" ∈ R.exports →
    ∀ {progBs : List UInt8} {outCap workWords : Nat} {obs : NativeObs},
      progBs.length < maxArenaLen → jitA64EmitWsWords progBs.length ≤ workWords →
      progBs.length + outCap + 8 * workWords ≤ maxNativeArenaBytes →
      R.image.Returns sem "jita64_emit" (jitA64EmitAbi outCap workWords) #[progBs] obs →
      JitEmitMetaRel progBs outCap obs.rc.toNat (decodeJitEmitMeta obs.outs[1]!) obs.outs[0]!
  realized_complete : ∀ {sem : NativeSem} (R : Realization sem jitA64EmitUnit),
    "jita64_emit" ∈ R.exports →
    ∀ {progBs : List UInt8} {outCap workWords : Nat} {obs : NativeObs} {img : CodeImage},
      progBs.length < maxArenaLen → jitA64EmitWsWords progBs.length ≤ workWords →
      progBs.length + outCap + 8 * workWords ≤ maxNativeArenaBytes →
      R.image.Returns sem "jita64_emit" (jitA64EmitAbi outCap workWords) #[progBs] obs →
      jitCompileLqb0 (JitCommon.encodeBytesU8 progBs) = .ok img →
      img.text.size ≤ outCap →
      obs.rc.toNat = emitStatusOk ∧
      (decodeJitEmitMeta obs.outs[1]!).totalBytes = img.text.size ∧
      obs.outs[0]!.take img.text.size = img.text.toList

public theorem jitA64EmitCert : JitA64EmitCert where
  mod_ok := jitA64EmitMod_ok
  no_stack_alloc := jitA64EmitMod_noStackAlloc
  call_spec := jitA64Emit_callSpec
  realized_sound := fun R hexp => jitA64Emit_realized_sound R hexp
  realized_meta := fun R hexp => jitA64Emit_realized_meta R hexp
  realized_complete := fun R hexp => jitA64Emit_realized_complete R hexp

private theorem jitA64Emit_std3_bundle : True := by
  let _ := @jitA64EmitMod_ok
  let _ := @jitA64EmitUnit
  let _ := @jitA64EmitMod_noStackAlloc
  let _ := @jitA64Emit_callSpec
  let _ := @jitA64EmitProc
  let _ := @jitA64Emit_realized_sound
  let _ := @jitA64Emit_realized_meta
  let _ := @jitA64Emit_realized_complete
  let _ := @jitA64Emit_realized_exists_returns
  let _ := @jitA64Emit_realized_consistent
  let _ := @runJitA64EmitQbe_sound
  let _ := @runJitA64EmitQbeBA_sound
  let _ := @jitA64EmitCert
  trivial

#assert_std3 jitA64Emit_std3_bundle

end LeanQbe.T.Examples.LeanKernel.Accel.JitA64
