/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.Interp
public import LeanQbe.T.Examples.LeanKernel.Accel.JitA64.EmitC0
public import LeanQbe.T.Examples.LeanKernel.Accel.JitA64.EmitC0Spec
public import LeanQbe.T.Examples.LeanKernel.Accel.CoreVM.Proofs
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.C0StepRules
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Examples.LeanKernel.Accel.JitA64.EmitC0ProofsEmit
import LeanQbe.T.Examples.LeanKernel.Accel.JitA64.EmitC0ProofsFns
import LeanQbe.T.Examples.LeanKernel.Accel.JitA64.EmitC0ProofsWrap
import LeanQbe.T.Examples.LeanKernel.Accel.JitA64.EmitC0Proofs
meta import LeanQbe.T.Native.Std3Guard

/-!
# Arch-Free C0 AArch64 Emitter Native Procedure \& Certificate (`JitA64.EmitC0Cert`)

Zero ISA *semantics* imports (`<= std3` verified via `#assert_std3`):
1. `jitA64EmitMod_ok`: closed `ModuleOk jitA64EmitEnv jitA64Emit_module` (29 functions).
2. `jitA64EmitUnit : QbeUnit`: verified C0 `LQBA -> AArch64` byte emitter unit.
3. `jitA64EmitProc (outCap wsLen : Nat) : NativeProc`: arch-free verified C ABI procedure
   `jita64_emit(mod_ptr, mod_len, out_ptr, out_cap, ws_ptr) -> nbytes` whose output buffer
   satisfies `JitEmitRel` against `JitA64.Lower.jitCompileLqb0`.
4. Arch-parametric `Realization sem jitA64EmitUnit` lifting theorems
   (`jitA64Emit_realized_sound`, `jitA64Emit_realized_text`, ...) valid for both x86-64 and
   AArch64 hosts: any native run returning `nbytes ≠ 0` emitted exactly the `img.text` bytes of
   `jitCompileLqb0`, so the existing `Arm64.Native.byteSem` JIT certificate
   (`JitA64.Cert.jitCompileLqb0_spec_fuel`) applies to the emitted code.
5. Closed `JitA64EmitCert` bundle and `#assert_std3` kernel guards.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Accel.JitA64

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.LeanKernel.Accel
open LeanQbe.T.Examples.LeanKernel.Accel.CoreVM

/-! ## 1. Closed Module Soundness (`jitA64EmitMod_ok`) -/

theorem jitA64EmitSpecs_nodup : (jitA64EmitSpecs.map SpecEntry.name).Nodup := by decide

/-- Generic `Has` extraction from the canonical spec table. -/
private theorem jitA64EmitEnv_has_of_mem {e : SpecEntry} (he : e ∈ jitA64EmitSpecs) :
    jitA64EmitEnv.Has e.name e.eff :=
  fun _ _ _ _ h => Env.ofTable_of_mem he jitA64EmitSpecs_nodup h

theorem jitA64EmitEnv_has_load_le : jitA64EmitEnv.Has "lqb0_load_le" lqb0LoadLeSpec :=
  jitA64EmitEnv_has_of_mem (e := ⟨"lqb0_load_le", _, _, lqb0LoadLeSpec, true⟩)
    (by simp [jitA64EmitSpecs])
theorem jitA64EmitEnv_has_store_le : jitA64EmitEnv.Has "lqb0_store_le" lqb0StoreLeSpec :=
  jitA64EmitEnv_has_of_mem (e := ⟨"lqb0_store_le", _, _, lqb0StoreLeSpec, true⟩)
    (by simp [jitA64EmitSpecs])
theorem jitA64EmitEnv_has_mem_width : jitA64EmitEnv.Has "lqb0_mem_width" lqb0MemWidthSpec :=
  jitA64EmitEnv_has_of_mem (e := ⟨"lqb0_mem_width", _, _, lqb0MemWidthSpec, true⟩)
    (by simp [jitA64EmitSpecs])
theorem jitA64EmitEnv_has_validate_mod :
    jitA64EmitEnv.Has "lqb0_validate_mod" lqb0ValidateModSpec :=
  jitA64EmitEnv_has_of_mem (e := ⟨"lqb0_validate_mod", _, _, lqb0ValidateModSpec, true⟩)
    (by simp [jitA64EmitSpecs])
theorem jitA64EmitEnv_has_find_fn : jitA64EmitEnv.Has "lqb0_find_fn" lqb0FindFnSpec :=
  jitA64EmitEnv_has_of_mem (e := ⟨"lqb0_find_fn", _, _, lqb0FindFnSpec, true⟩)
    (by simp [jitA64EmitSpecs])
theorem jitA64EmitEnv_has_instr_valid : jitA64EmitEnv.Has "jea_instr_valid" jeaInstrValidSpec :=
  jitA64EmitEnv_has_of_mem (e := ⟨"jea_instr_valid", _, _, jeaInstrValidSpec, true⟩)
    (by simp [jitA64EmitSpecs])
theorem jitA64EmitEnv_has_guard_ok : jitA64EmitEnv.Has "jea_guard_ok" jeaGuardOkSpec :=
  jitA64EmitEnv_has_of_mem (e := ⟨"jea_guard_ok", _, _, jeaGuardOkSpec, true⟩)
    (by simp [jitA64EmitSpecs])
theorem jitA64EmitEnv_has_jump_ok : jitA64EmitEnv.Has "jea_jump_ok" jeaJumpOkSpec :=
  jitA64EmitEnv_has_of_mem (e := ⟨"jea_jump_ok", _, _, jeaJumpOkSpec, true⟩)
    (by simp [jitA64EmitSpecs])
theorem jitA64EmitEnv_has_module_ok : jitA64EmitEnv.Has "jea_module_ok" jeaModuleOkSpec :=
  jitA64EmitEnv_has_of_mem (e := ⟨"jea_module_ok", _, _, jeaModuleOkSpec, true⟩)
    (by simp [jitA64EmitSpecs])
theorem jitA64EmitEnv_has_emit_len : jitA64EmitEnv.Has "jea_emit_len" jeaEmitLenSpec :=
  jitA64EmitEnv_has_of_mem (e := ⟨"jea_emit_len", _, _, jeaEmitLenSpec, true⟩)
    (by simp [jitA64EmitSpecs])
theorem jitA64EmitEnv_has_pc_map : jitA64EmitEnv.Has "jea_pc_map" jeaPcMapSpec :=
  jitA64EmitEnv_has_of_mem (e := ⟨"jea_pc_map", _, _, jeaPcMapSpec, true⟩)
    (by simp [jitA64EmitSpecs])
theorem jitA64EmitEnv_has_wrap_fn : jitA64EmitEnv.Has "jea_wrap_fn" jeaWrapFnSpec :=
  jitA64EmitEnv_has_of_mem (e := ⟨"jea_wrap_fn", _, _, jeaWrapFnSpec, true⟩)
    (by simp [jitA64EmitSpecs])
theorem jitA64EmitEnv_has_wrap_mod : jitA64EmitEnv.Has "jea_wrap_mod" jeaWrapModSpec :=
  jitA64EmitEnv_has_of_mem (e := ⟨"jea_wrap_mod", _, _, jeaWrapModSpec, true⟩)
    (by simp [jitA64EmitSpecs])
theorem jitA64EmitEnv_has_arm_len : jitA64EmitEnv.Has "jea_arm_len" jeaArmLenSpec :=
  jitA64EmitEnv_has_of_mem (e := ⟨"jea_arm_len", _, _, jeaArmLenSpec, true⟩)
    (by simp [jitA64EmitSpecs])
theorem jitA64EmitEnv_has_code_arm_len :
    jitA64EmitEnv.Has "jea_code_arm_len" jeaCodeArmLenSpec :=
  jitA64EmitEnv_has_of_mem (e := ⟨"jea_code_arm_len", _, _, jeaCodeArmLenSpec, true⟩)
    (by simp [jitA64EmitSpecs])
theorem jitA64EmitEnv_has_fn_start : jitA64EmitEnv.Has "jea_fn_start" jeaFnStartSpec :=
  jitA64EmitEnv_has_of_mem (e := ⟨"jea_fn_start", _, _, jeaFnStartSpec, true⟩)
    (by simp [jitA64EmitSpecs])
theorem jitA64EmitEnv_has_put : jitA64EmitEnv.Has "jea_put" jeaPutSpec :=
  jitA64EmitEnv_has_of_mem (e := ⟨"jea_put", _, _, jeaPutSpec, true⟩)
    (by simp [jitA64EmitSpecs])
theorem jitA64EmitEnv_has_bword : jitA64EmitEnv.Has "jea_bword" jeaBwordSpec :=
  jitA64EmitEnv_has_of_mem (e := ⟨"jea_bword", _, _, jeaBwordSpec, true⟩)
    (by simp [jitA64EmitSpecs])
theorem jitA64EmitEnv_has_emit_stub : jitA64EmitEnv.Has "jea_emit_stub" jeaEmitStubSpec :=
  jitA64EmitEnv_has_of_mem (e := ⟨"jea_emit_stub", _, _, jeaEmitStubSpec, true⟩)
    (by simp [jitA64EmitSpecs])
theorem jitA64EmitEnv_has_emit_prologue :
    jitA64EmitEnv.Has "jea_emit_prologue" jeaEmitPrologueSpec :=
  jitA64EmitEnv_has_of_mem (e := ⟨"jea_emit_prologue", _, _, jeaEmitPrologueSpec, true⟩)
    (by simp [jitA64EmitSpecs])
theorem jitA64EmitEnv_has_emit_binop : jitA64EmitEnv.Has "jea_emit_binop" jeaEmitBinopSpec :=
  jitA64EmitEnv_has_of_mem (e := ⟨"jea_emit_binop", _, _, jeaEmitBinopSpec, true⟩)
    (by simp [jitA64EmitSpecs])
theorem jitA64EmitEnv_has_emit_mem : jitA64EmitEnv.Has "jea_emit_mem" jeaEmitMemSpec :=
  jitA64EmitEnv_has_of_mem (e := ⟨"jea_emit_mem", _, _, jeaEmitMemSpec, true⟩)
    (by simp [jitA64EmitSpecs])
theorem jitA64EmitEnv_has_emit_call : jitA64EmitEnv.Has "jea_emit_call" jeaEmitCallSpec :=
  jitA64EmitEnv_has_of_mem (e := ⟨"jea_emit_call", _, _, jeaEmitCallSpec, true⟩)
    (by simp [jitA64EmitSpecs])
theorem jitA64EmitEnv_has_emit_check : jitA64EmitEnv.Has "jea_emit_check" jeaEmitCheckSpec :=
  jitA64EmitEnv_has_of_mem (e := ⟨"jea_emit_check", _, _, jeaEmitCheckSpec, true⟩)
    (by simp [jitA64EmitSpecs])
theorem jitA64EmitEnv_has_emit_instr : jitA64EmitEnv.Has "jea_emit_instr" jeaEmitInstrSpec :=
  jitA64EmitEnv_has_of_mem (e := ⟨"jea_emit_instr", _, _, jeaEmitInstrSpec, true⟩)
    (by simp [jitA64EmitSpecs])
theorem jitA64EmitEnv_has_emit_fns : jitA64EmitEnv.Has "jea_emit_fns" jeaEmitFnsSpec :=
  jitA64EmitEnv_has_of_mem (e := ⟨"jea_emit_fns", _, _, jeaEmitFnsSpec, true⟩)
    (by simp [jitA64EmitSpecs])
theorem jitA64EmitEnv_has_materialize :
    jitA64EmitEnv.Has "jea_materialize" jeaMaterializeSpec :=
  jitA64EmitEnv_has_of_mem (e := ⟨"jea_materialize", _, _, jeaMaterializeSpec, true⟩)
    (by simp [jitA64EmitSpecs])
theorem jitA64EmitEnv_has_finish : jitA64EmitEnv.Has "jea_finish" jeaFinishSpec :=
  jitA64EmitEnv_has_of_mem (e := ⟨"jea_finish", _, _, jeaFinishSpec, true⟩)
    (by simp [jitA64EmitSpecs])
theorem jitA64EmitEnv_has_emit : jitA64EmitEnv.Has "jita64_emit" jita64EmitSpec :=
  jitA64EmitEnv_has_of_mem (e := ⟨"jita64_emit", _, _, jita64EmitSpec, true⟩)
    (by simp [jitA64EmitSpecs])

theorem jitA64EmitMod_acyclic : jitA64Emit_module.checkAcyclic = true := by t_kernel_rfl

public theorem jitA64EmitMod_ok : LeanQbe.T.ModuleOk jitA64EmitEnv jitA64Emit_module :=
  Env.ofTable_moduleOk jitA64EmitMod_acyclic
    ⟨ JitA64.lqb0_load_le_wf, JitA64.lqb0_store_le_wf, JitA64.lqb0_mem_width_wf,
      JitA64.lqb0_validate_mod_wf, JitA64.lqb0_find_fn_wf, jea_instr_valid_wf, jea_guard_ok_wf,
      jea_jump_ok_wf, jea_module_ok_wf, jea_emit_len_wf, jea_pc_map_wf, jea_wrap_fn_wf,
      jea_wrap_mod_wf, jea_arm_len_wf, jea_code_arm_len_wf, jea_fn_start_wf, jea_put_wf,
      jea_bword_wf, jea_emit_stub_wf, jea_emit_prologue_wf, jea_emit_binop_wf, jea_emit_mem_wf,
      jea_emit_call_wf, jea_emit_check_wf, jea_emit_instr_wf, jea_emit_fns_wf,
      jea_materialize_wf, jea_finish_wf, jita64_emit_wf, trivial ⟩
    ⟨ .of (CoreVM.lqb0_load_le_wp _),
      .of (CoreVM.lqb0_store_le_wp _),
      .of (CoreVM.lqb0_mem_width_wp _),
      .of (CoreVM.lqb0_validate_mod_wp _ jitA64EmitEnv_has_load_le),
      .of (CoreVM.lqb0_find_fn_wp _ jitA64EmitEnv_has_load_le),
      .of (jea_instr_valid_wp _ jitA64EmitEnv_has_find_fn jitA64EmitEnv_has_load_le),
      .of (jea_guard_ok_wp _ jitA64EmitEnv_has_load_le jitA64EmitEnv_has_mem_width),
      .of (jea_jump_ok_wp _ jitA64EmitEnv_has_load_le),
      .of (jea_module_ok_wp _ jitA64EmitEnv_has_load_le jitA64EmitEnv_has_instr_valid
        jitA64EmitEnv_has_guard_ok jitA64EmitEnv_has_jump_ok),
      .of (jea_emit_len_wp _ jitA64EmitEnv_has_instr_valid),
      .of (jea_pc_map_wp _ jitA64EmitEnv_has_load_le jitA64EmitEnv_has_emit_len),
      .of (jea_wrap_fn_wp _ jitA64EmitEnv_has_load_le jitA64EmitEnv_has_mem_width
        jitA64EmitEnv_has_instr_valid jitA64EmitEnv_has_pc_map),
      .of (jea_wrap_mod_wp _ jitA64EmitEnv_has_load_le jitA64EmitEnv_has_wrap_fn),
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
      .of (jea_materialize_wp _ jitA64EmitEnv_has_validate_mod jitA64EmitEnv_has_load_le
        jitA64EmitEnv_has_module_ok jitA64EmitEnv_has_wrap_mod),
      .of (jea_finish_wp _ jitA64EmitEnv_has_fn_start jitA64EmitEnv_has_emit_stub
        jitA64EmitEnv_has_emit_fns),
      .of (jita64_emit_wp _ jitA64EmitEnv_has_materialize jitA64EmitEnv_has_finish),
      trivial ⟩

/-! ## 2. Verified `QbeUnit`, Exports, `FlatModule`, \& `ModuleNoStackAlloc` -/

/-- Verified 29-function C0 `LQBA -> AArch64` byte emitter `QbeUnit`. -/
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

/-! ## 3. Pure Consequences of `JitEmitRel` -/

/-- Minimal `u64` scratch word count admitted by `jita64_emit` for an `progLen`-byte module. -/
@[expose] public def jitA64EmitWsWords (progLen : Nat) : Nat :=
  2 * (progLen / 8) + 4

/-- Soundness of a nonzero `jita64_emit` result: `jitCompileLqb0` succeeded, its code fits, and
the first `r` output bytes are exactly `img.text`. -/
public theorem jitEmitRel_sound {progBs : List UInt8} {cap r : Nat} {outBs' : List UInt8}
    (hrel : JitEmitRel progBs cap r outBs') (hr : r ≠ 0) :
    ∃ img, jitCompileLqb0 (CoreVM.encodeBytesU8 progBs) = .ok img ∧
      img.text.size ≤ cap ∧ r = img.text.size ∧ outBs'.take r = img.text.toList := by
  unfold JitEmitRel at hrel
  split at hrel
  · rename_i img hc
    split at hrel
    · exact ⟨img, hc, by assumption, hrel.1, hrel.2⟩
    · exact absurd hrel hr
  · exact absurd hrel hr

/-- Completeness: whenever `jitCompileLqb0` succeeds with code fitting in `cap` bytes,
`jita64_emit` returns `img.text.size` and emits exactly `img.text`. -/
public theorem jitEmitRel_ok_text {progBs : List UInt8} {cap r : Nat} {outBs' : List UInt8}
    {img : CodeImage} (hrel : JitEmitRel progBs cap r outBs')
    (hc : jitCompileLqb0 (CoreVM.encodeBytesU8 progBs) = .ok img) (hfit : img.text.size ≤ cap) :
    r = img.text.size ∧ outBs'.take r = img.text.toList := by
  unfold JitEmitRel at hrel
  rw [hc] at hrel
  simpa only [hfit, ite_true] using hrel

/-! ## 4. Parameterized `NativeAbi`, `NativeDom`, `NativePost`, `QbeCallSpec`, `NativeProc` -/

/-- C ABI of `jita64_emit(mod_ptr, mod_len, out_ptr, out_cap, ws_ptr)`: input `0` is the `LQBA`
module, scratch `0` is the `outCap`-byte output code buffer (read back), and scratch `1` is the
`wsLen`-word (`8 * wsLen` bytes) `u64` workspace. -/
@[expose] public def jitA64EmitAbi (outCap wsLen : Nat) : NativeAbi :=
  NativeAbi.ofArgs #[.ptr 0, .len 0, .scratchPtr 0, .scratchLen 0, .scratchPtr 1]
    #[outCap, 8 * wsLen] #[(0, outCap)]

/-- Decidable input domain: arena fits `2^40`, module shorter than `maxArenaLen`, and the
workspace has at least `jitA64EmitWsWords` words. -/
@[expose] public def jitA64EmitDom (outCap wsLen : Nat) : NativeDom :=
  fun ins =>
    nativeArenaDom (jitA64EmitAbi outCap wsLen) maxNativeArenaBytes ins &&
      decide (ins[0]!.length < maxArenaLen) &&
      decide (jitA64EmitWsWords ins[0]!.length ≤ wsLen)

/-- Postcondition: the read-back output buffer satisfies `JitEmitRel` against `jitCompileLqb0`. -/
@[expose] public def jitA64EmitPost (outCap : Nat) : NativePost :=
  fun ins obs =>
    obs.outs.size = 1 ∧ JitEmitRel ins[0]! outCap obs.rc.toNat obs.outs[0]!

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

public theorem jitA64Emit_callSpec (outCap wsLen : Nat) :
    QbeCallSpec jitA64EmitUnit "jita64_emit" (jitA64EmitAbi outCap wsLen)
      (jitA64EmitDom outCap wsLen) (jitA64EmitPost outCap) := by
  refine ⟨jita64_emit_body,
    by simp [jitA64EmitUnit, jitA64Emit_module, jitA64Emit_fns, jita64_emit, nativeSig,
      jitA64EmitAbi, NativeAbi.ofArgs],
    by simp [NativeAbi.scratchWellFormed, NativeAbi.outsWellFormed,
      jitA64EmitAbi, NativeAbi.ofArgs],
    fun ins hdom => by
      simp only [jitA64EmitDom, Bool.and_eq_true] at hdom
      exact hdom.1.1, ?_⟩
  intro ins hdom inBufs scrBufs hin hscr _ _ m hm
  have hmaxLt := maxArena_lt_pow64
  simp only [jitA64EmitDom, Bool.and_eq_true, decide_eq_true_eq] at hdom
  obtain ⟨⟨harenaDom, hlenLt⟩, hwsLe⟩ := hdom
  have hsum : (ins.toList.map List.length).sum + (outCap + 8 * wsLen) ≤ maxNativeArenaBytes := by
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
  have hws0 : ws0 = List.replicate (8 * wsLen) 0 :=
    hscrEq 1 (by simp [jitA64EmitAbi, NativeAbi.ofArgs])
  have hb0le : b0.length ≤ (ins.toList.map List.length).sum := by
    rw [hb0]
    change (ins.toList[0]'(by simp; omega)).length ≤ _
    exact list_head_le (xs := ins.toList) (by simp; omega)
  have hlen0 : b0.length = (BitVec.ofNat 64 b0.length).toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hcap : (BitVec.ofNat 64 out0.length).toNat = outCap := by
    rw [hout0, List.length_replicate, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hm' : (Eq (b0.At p0) ⋆ Eq (out0.At po) ⋆
      array64 pw (List.replicate wsLen (0#64)) ⋆ arenaMem inRest) m := by
    dsimp only [arenaMem] at hm
    rw [sep_emp] at hm
    have hm2 : (Eq (ws0.At pw) ⋆ (Eq (b0.At p0) ⋆ Eq (out0.At po) ⋆ arenaMem inRest)) m :=
      sep_ac hm
    rw [hws0] at hm2
    have hm3 := sep_mono (array64_of_zero_bytes (p := pw) (n := wsLen) (by omega)) hm2
    exact sep_ac hm3
  simp only [jitA64EmitUnit, nativeArgs, evalNativeArg, jitA64EmitAbi, NativeAbi.ofArgs,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  refine jita64_emit_wp jitA64EmitEnv jitA64EmitEnv_has_materialize jitA64EmitEnv_has_finish
    _ m _ _
    ⟨b0, out0, List.replicate wsLen (0#64), arenaMem inRest, hlen0, by rwa [← hi0],
      hcap.symm ▸ (by rw [hout0, List.length_replicate]), ?_, ?_, hm', ?_⟩
  · simp only [List.length_replicate, jitA64EmitWsWords] at hwsLe ⊢; rw [hi0] at hwsLe; omega
  · simp only [List.length_replicate]; omega
  intro r outBs' ws' m' hrel hlenOut _ hmOut
  have hol : outBs'.length = outCap := by rw [hlenOut, hout0, List.length_replicate]
  have hmOutFirst : (Eq (outBs'.At po) ⋆
      (Eq (b0.At p0) ⋆ array64 pw ws' ⋆ arenaMem inRest)) m' := sep_ac hmOut
  have hload : m'.loadBytes po outCap = some outBs' := by
    rw [← hol]
    exact loadBytes_sep_At (by rw [hol]; omega) hmOutFirst
  have hro : ArenaReadsOuts m' [(po, out0), (pw, ws0)] #[(0, outCap)] #[outBs'] :=
    ArenaReadsOuts.singleton (by simpa [List.getD] using hload)
  refine ⟨#[outBs'], hro, ?_⟩
  dsimp only [jitA64EmitPost]
  rw [hi0]
  refine ⟨rfl, ?_⟩
  rwa [hcap] at hrel

/-- Arch-free verified `NativeProc` for `jita64_emit` at output capacity `outCap` and workspace
size `wsLen` words. -/
@[expose] public def jitA64EmitProc (outCap wsLen : Nat) : NativeProc where
  unit := jitA64EmitUnit
  fn := "jita64_emit"
  abi := jitA64EmitAbi outCap wsLen
  dom := jitA64EmitDom outCap wsLen
  post := jitA64EmitPost outCap
  spec := jitA64Emit_callSpec outCap wsLen

public instance (outCap wsLen : Nat) :
    ModuleNoStackAlloc (jitA64EmitProc outCap wsLen).unit.mod :=
  jitA64EmitMod_noStackAlloc

public theorem jitA64EmitDom_of_fit {progBs : List UInt8} {outCap wsLen : Nat}
    (hlen : progBs.length < maxArenaLen) (hws : jitA64EmitWsWords progBs.length ≤ wsLen)
    (hfit : progBs.length + outCap + 8 * wsLen ≤ maxNativeArenaBytes) :
    jitA64EmitDom outCap wsLen #[progBs] = true := by
  simp only [jitA64EmitDom, nativeArenaDom, NativeAbi.guardDom,
    Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨?_, ?_⟩, hlen⟩, hws⟩
  · simp [NativeAbi.wellFormed, NativeAbi.outsWellFormed,
      jitA64EmitAbi, NativeAbi.ofArgs]
  · simp only [jitA64EmitAbi, NativeAbi.ofArgs, List.toList_toArray,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega

/-! ## 5. Arch-Parametric `Realization sem jitA64EmitUnit` Lifting Theorems (`<= std3`) -/

/-- For ANY machine byte-semantics `sem` (x86-64 or AArch64), `jita64_emit` refines `JitEmitRel`
on every admitted module. -/
public theorem jitA64Emit_realized_sound {sem : NativeSem} (R : Realization sem jitA64EmitUnit)
    (hexp : "jita64_emit" ∈ R.exports) {progBs : List UInt8} {outCap wsLen : Nat}
    {obs : NativeObs}
    (hlen : progBs.length < maxArenaLen) (hws : jitA64EmitWsWords progBs.length ≤ wsLen)
    (hfit : progBs.length + outCap + 8 * wsLen ≤ maxNativeArenaBytes)
    (hret : R.image.Returns sem "jita64_emit" (jitA64EmitAbi outCap wsLen) #[progBs] obs) :
    obs.outs.size = 1 ∧ JitEmitRel progBs outCap obs.rc.toNat obs.outs[0]! :=
  CodeImage.post_of_returns (R.lift hexp (jitA64Emit_callSpec outCap wsLen))
    (jitA64EmitDom_of_fit hlen hws hfit) hret

/-- Any native run of ANY `Realization sem jitA64EmitUnit` returning `nbytes ≠ 0` emitted exactly
the code bytes `img.text` of `jitCompileLqb0` (whose `Arm64.Native.byteSem` soundness is
`JitA64.Cert.jitCompileLqb0_spec_fuel`). -/
public theorem jitA64Emit_realized_text {sem : NativeSem} (R : Realization sem jitA64EmitUnit)
    (hexp : "jita64_emit" ∈ R.exports) {progBs : List UInt8} {outCap wsLen : Nat}
    {obs : NativeObs}
    (hlen : progBs.length < maxArenaLen) (hws : jitA64EmitWsWords progBs.length ≤ wsLen)
    (hfit : progBs.length + outCap + 8 * wsLen ≤ maxNativeArenaBytes)
    (hret : R.image.Returns sem "jita64_emit" (jitA64EmitAbi outCap wsLen) #[progBs] obs)
    (hnz : obs.rc.toNat ≠ 0) :
    ∃ img, jitCompileLqb0 (CoreVM.encodeBytesU8 progBs) = .ok img ∧
      img.text.size ≤ outCap ∧ obs.rc.toNat = img.text.size ∧
      obs.outs[0]!.take obs.rc.toNat = img.text.toList :=
  jitEmitRel_sound (jitA64Emit_realized_sound R hexp hlen hws hfit hret).2 hnz

/-- Completeness under ANY `Realization`: when `jitCompileLqb0` succeeds with code fitting in
`outCap`, every native run returns `img.text.size` and emits exactly `img.text`. -/
public theorem jitA64Emit_realized_complete {sem : NativeSem}
    (R : Realization sem jitA64EmitUnit) (hexp : "jita64_emit" ∈ R.exports)
    {progBs : List UInt8} {outCap wsLen : Nat} {obs : NativeObs} {img : CodeImage}
    (hlen : progBs.length < maxArenaLen) (hws : jitA64EmitWsWords progBs.length ≤ wsLen)
    (hfit : progBs.length + outCap + 8 * wsLen ≤ maxNativeArenaBytes)
    (hret : R.image.Returns sem "jita64_emit" (jitA64EmitAbi outCap wsLen) #[progBs] obs)
    (hc : jitCompileLqb0 (CoreVM.encodeBytesU8 progBs) = .ok img)
    (hcap : img.text.size ≤ outCap) :
    obs.rc.toNat = img.text.size ∧ obs.outs[0]!.take obs.rc.toNat = img.text.toList :=
  jitEmitRel_ok_text (jitA64Emit_realized_sound R hexp hlen hws hfit hret).2 hc hcap

/-- Totality on any admitted module under any `Realization sem jitA64EmitUnit`. -/
public theorem jitA64Emit_realized_exists_returns {sem : NativeSem}
    (R : Realization sem jitA64EmitUnit) (hexp : "jita64_emit" ∈ R.exports)
    {progBs : List UInt8} {outCap wsLen : Nat}
    (hlen : progBs.length < maxArenaLen) (hws : jitA64EmitWsWords progBs.length ≤ wsLen)
    (hfit : progBs.length + outCap + 8 * wsLen ≤ maxNativeArenaBytes) :
    ∃ obs,
      R.image.Returns sem "jita64_emit" (jitA64EmitAbi outCap wsLen) #[progBs] obs ∧
      (jitA64EmitProc outCap wsLen).Returns #[progBs] obs ∧
      jitA64EmitPost outCap #[progBs] obs :=
  R.exists_returns (P := jitA64EmitProc outCap wsLen) hexp (jitA64EmitDom_of_fit hlen hws hfit)

/-- Non-vacuity / consistency on any admitted module under any `Realization sem jitA64EmitUnit`. -/
public theorem jitA64Emit_realized_consistent {sem : NativeSem}
    (R : Realization sem jitA64EmitUnit) (hexp : "jita64_emit" ∈ R.exports)
    {progBs : List UInt8} {outCap wsLen : Nat}
    (hlen : progBs.length < maxArenaLen) (hws : jitA64EmitWsWords progBs.length ≤ wsLen)
    (hfit : progBs.length + outCap + 8 * wsLen ≤ maxNativeArenaBytes) :
    ¬ QbeCallSpec jitA64EmitUnit "jita64_emit" (jitA64EmitAbi outCap wsLen)
        (jitA64EmitDom outCap wsLen) (fun _ _ => False) := by
  intro hfalse
  obtain ⟨obs, hret, _⟩ := jitA64Emit_realized_exists_returns R hexp hlen hws hfit
  exact CodeImage.post_of_returns (R.lift hexp hfalse) (jitA64EmitDom_of_fit hlen hws hfit) hret

/-! ## 6. Computable Machine-Free QBE Execution (`runJitA64EmitQbe`, `runJitA64EmitQbeBA`) -/

/-- Spec-level machine-free execution of the verified C0/QBE `jita64_emit` module. -/
@[expose] public def runJitA64EmitQbe (progBs : List UInt8) (outCap wsLen qbeFuel : Nat) :
    InterpCallResult :=
  interpFlatCall jitA64EmitFlatMod "jita64_emit" (jitA64EmitAbi outCap wsLen) #[progBs] qbeFuel

/-- Fast `ByteArray`-backed machine-free execution of the verified C0/QBE `jita64_emit` module. -/
@[expose] public def runJitA64EmitQbeBA (progBs : List UInt8) (outCap wsLen qbeFuel : Nat) :
    InterpCallResult :=
  (interpFlatCallBA jitA64EmitFlatMod "jita64_emit" (jitA64EmitAbi outCap wsLen)
    (inputsToByteArrays #[progBs]) qbeFuel).toCallResult

public theorem runJitA64EmitQbe_sound {progBs : List UInt8} {outCap wsLen qbeFuel : Nat}
    {obs : NativeObs}
    (hlen : progBs.length < maxArenaLen) (hws : jitA64EmitWsWords progBs.length ≤ wsLen)
    (hfit : progBs.length + outCap + 8 * wsLen ≤ maxNativeArenaBytes)
    (hrun : runJitA64EmitQbe progBs outCap wsLen qbeFuel = .ok obs) :
    obs.outs.size = 1 ∧ JitEmitRel progBs outCap obs.rc.toNat obs.outs[0]! := by
  have hret := interpFlatCall_returns (P := jitA64EmitProc outCap wsLen) jitA64EmitMod_externs
    (jitA64EmitDom_of_fit hlen hws hfit) hrun (FlatModule.ofModule_refines jitA64EmitUnit.mod)
  exact NativeProc.post_of_returns hret

public theorem runJitA64EmitQbeBA_sound {progBs : List UInt8} {outCap wsLen qbeFuel : Nat}
    {obs : NativeObs}
    (hlen : progBs.length < maxArenaLen) (hws : jitA64EmitWsWords progBs.length ≤ wsLen)
    (hfit : progBs.length + outCap + 8 * wsLen ≤ maxNativeArenaBytes)
    (hrun : runJitA64EmitQbeBA progBs outCap wsLen qbeFuel = .ok obs) :
    obs.outs.size = 1 ∧ JitEmitRel progBs outCap obs.rc.toNat obs.outs[0]! := by
  unfold runJitA64EmitQbeBA at hrun
  rw [interpFlatCallBA_eq_interpFlatCall] at hrun
  exact runJitA64EmitQbe_sound hlen hws hfit hrun

/-! ## 7. Closed `JitA64EmitCert` Bundle, Witness, \& `<= std3` Axiom Audit -/

/-- Closed certificate bundle for LeanKernel JIT Milestone 2c (C0 AArch64 emitter). -/
public structure JitA64EmitCert : Prop where
  mod_ok : LeanQbe.T.ModuleOk jitA64EmitEnv jitA64Emit_module
  no_stack_alloc : ModuleNoStackAlloc jitA64EmitUnit.mod
  call_spec : ∀ outCap wsLen,
    QbeCallSpec jitA64EmitUnit "jita64_emit" (jitA64EmitAbi outCap wsLen)
      (jitA64EmitDom outCap wsLen) (jitA64EmitPost outCap)
  realized_sound : ∀ {sem : NativeSem} (R : Realization sem jitA64EmitUnit),
    "jita64_emit" ∈ R.exports →
    ∀ {progBs : List UInt8} {outCap wsLen : Nat} {obs : NativeObs},
      progBs.length < maxArenaLen → jitA64EmitWsWords progBs.length ≤ wsLen →
      progBs.length + outCap + 8 * wsLen ≤ maxNativeArenaBytes →
      R.image.Returns sem "jita64_emit" (jitA64EmitAbi outCap wsLen) #[progBs] obs →
      obs.outs.size = 1 ∧ JitEmitRel progBs outCap obs.rc.toNat obs.outs[0]!
  realized_text : ∀ {sem : NativeSem} (R : Realization sem jitA64EmitUnit),
    "jita64_emit" ∈ R.exports →
    ∀ {progBs : List UInt8} {outCap wsLen : Nat} {obs : NativeObs},
      progBs.length < maxArenaLen → jitA64EmitWsWords progBs.length ≤ wsLen →
      progBs.length + outCap + 8 * wsLen ≤ maxNativeArenaBytes →
      R.image.Returns sem "jita64_emit" (jitA64EmitAbi outCap wsLen) #[progBs] obs →
      obs.rc.toNat ≠ 0 →
      ∃ img, jitCompileLqb0 (CoreVM.encodeBytesU8 progBs) = .ok img ∧
        img.text.size ≤ outCap ∧ obs.rc.toNat = img.text.size ∧
        obs.outs[0]!.take obs.rc.toNat = img.text.toList
  realized_complete : ∀ {sem : NativeSem} (R : Realization sem jitA64EmitUnit),
    "jita64_emit" ∈ R.exports →
    ∀ {progBs : List UInt8} {outCap wsLen : Nat} {obs : NativeObs} {img : CodeImage},
      progBs.length < maxArenaLen → jitA64EmitWsWords progBs.length ≤ wsLen →
      progBs.length + outCap + 8 * wsLen ≤ maxNativeArenaBytes →
      R.image.Returns sem "jita64_emit" (jitA64EmitAbi outCap wsLen) #[progBs] obs →
      jitCompileLqb0 (CoreVM.encodeBytesU8 progBs) = .ok img →
      img.text.size ≤ outCap →
      obs.rc.toNat = img.text.size ∧ obs.outs[0]!.take obs.rc.toNat = img.text.toList

public theorem jitA64EmitCert : JitA64EmitCert where
  mod_ok := jitA64EmitMod_ok
  no_stack_alloc := jitA64EmitMod_noStackAlloc
  call_spec := jitA64Emit_callSpec
  realized_sound := fun R hexp => jitA64Emit_realized_sound R hexp
  realized_text := fun R hexp => jitA64Emit_realized_text R hexp
  realized_complete := fun R hexp => jitA64Emit_realized_complete R hexp

#assert_std3 jitA64EmitMod_ok
#assert_std3 jitA64EmitUnit
#assert_std3 jitA64EmitMod_noStackAlloc
#assert_std3 jitA64Emit_callSpec
#assert_std3 jitA64EmitProc
#assert_std3 jitEmitRel_sound
#assert_std3 jitEmitRel_ok_text
#assert_std3 jitA64Emit_realized_sound
#assert_std3 jitA64Emit_realized_text
#assert_std3 jitA64Emit_realized_complete
#assert_std3 jitA64Emit_realized_exists_returns
#assert_std3 jitA64Emit_realized_consistent
#assert_std3 runJitA64EmitQbe_sound
#assert_std3 runJitA64EmitQbeBA_sound
#assert_std3 jitA64EmitCert

end LeanQbe.T.Examples.LeanKernel.Accel.JitA64
