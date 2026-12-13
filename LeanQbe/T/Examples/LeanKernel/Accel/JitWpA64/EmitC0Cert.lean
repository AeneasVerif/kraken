/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.Interp
public import LeanQbe.T.Examples.LeanKernel.Accel.JitCommon.MemLemmas
public import LeanQbe.T.Examples.LeanKernel.Accel.JitWpA64.EmitC0
public import LeanQbe.T.Examples.LeanKernel.Accel.JitWpA64.EmitC0Spec
public import LeanQbe.T.Examples.LeanKernel.Accel.JitWpA64.Cert
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.C0StepRules
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Examples.LeanKernel.Accel.CoreVM.ProofsBase
import LeanQbe.T.Examples.LeanKernel.Accel.CoreVM.ProofsDecode
import LeanQbe.T.Examples.LeanKernel.Accel.JitWpA64.EmitC0ProofsEmit
import LeanQbe.T.Examples.LeanKernel.Accel.JitWpA64.EmitC0ProofsFns
import LeanQbe.T.Examples.LeanKernel.Accel.JitWpA64.EmitC0Proofs
meta import LeanQbe.T.Native.Std3Guard

/-!
# Closed Mode-V Zero-SFI C0 AArch64 Emitter Certificate (`JitWpA64.EmitC0Cert`)

Zero `Amd64`/`Kraken.X64` imports, zero `SfiWrapC0`, `<= std3` verified via single-pass
`#assert_std3`:
1. `jitWpA64EmitMod_ok`: closed `ModuleOk jitWpA64EmitEnv jitWpA64Emit_module` (`16` functions =
   `3` reused `CoreVM` wire helpers + `13` strictly-linear Mode-V AArch64 backend functions).
2. `jitWpA64EmitUnit : QbeUnit`, `jitWpA64EmitProc : NativeProc`, `jitWpA64EmitFlatMod`.
3. Arch-parametric `Realization sem jitWpA64EmitUnit` lifting theorems
   (`jitWpA64Emit_realized_sound`, `jitWpA64Emit_realized_meta`, `jitWpA64Emit_realized_complete`,
   `jitWpA64Emit_realized_exists_returns`, `jitWpA64Emit_realized_consistent`) and
   `runJitWpA64EmitQbe` / `runJitWpA64EmitQbeBA`.
4. End-to-end Mode-V two-stage composition with `jitWpA64Backend.emitC0_wp_returns_eq_evalFuelFree`
   (`emitC0A64_wp_compiled_returns_eq_evalFuelFree`), `JitWpA64EmitCert`, and `#assert_std3`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Accel.JitWpA64

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.LeanKernel.Accel
open LeanQbe.T.Examples.LeanKernel.Accel.CoreVM
open LeanQbe.T.Examples.LeanKernel.Accel.JitCommon
open LeanQbe.T.Examples.LeanKernel.Accel.JitWp
open LeanQbe.T.Examples.LeanKernel.Accel.JitA64

/-! ## 1. Closed Composed Module Soundness (`jitWpA64EmitMod_ok`, 16 Functions) -/

theorem jitWpA64EmitSpecs_nodup : (jitWpA64EmitSpecs.map SpecEntry.name).Nodup := by decide

private theorem jitWpA64EmitEnv_has_of_mem {e : SpecEntry} (he : e ∈ jitWpA64EmitSpecs) :
    jitWpA64EmitEnv.Has e.name e.eff :=
  fun _ _ _ _ h => Env.ofTable_of_mem he jitWpA64EmitSpecs_nodup h

theorem jitWpA64EmitEnv_has_load_le : jitWpA64EmitEnv.Has "lqb0_load_le" lqb0LoadLeSpec :=
  jitWpA64EmitEnv_has_of_mem (e := ⟨"lqb0_load_le", _, _, lqb0LoadLeSpec, true⟩)
    (by simp [jitWpA64EmitSpecs])
theorem jitWpA64EmitEnv_has_store_le : jitWpA64EmitEnv.Has "lqb0_store_le" lqb0StoreLeSpec :=
  jitWpA64EmitEnv_has_of_mem (e := ⟨"lqb0_store_le", _, _, lqb0StoreLeSpec, true⟩)
    (by simp [jitWpA64EmitSpecs])
theorem jitWpA64EmitEnv_has_validate_mod :
    jitWpA64EmitEnv.Has "lqb0_validate_mod" lqb0ValidateModSpec :=
  jitWpA64EmitEnv_has_of_mem (e := ⟨"lqb0_validate_mod", _, _, lqb0ValidateModSpec, true⟩)
    (by simp [jitWpA64EmitSpecs])
theorem jitWpA64EmitEnv_has_arm_len : jitWpA64EmitEnv.Has "jwa_arm_len" jwaArmLenSpec :=
  jitWpA64EmitEnv_has_of_mem (e := ⟨"jwa_arm_len", _, _, jwaArmLenSpec, true⟩)
    (by simp [jitWpA64EmitSpecs, jitWpA64BackendSpecs])
theorem jitWpA64EmitEnv_has_build_tables :
    jitWpA64EmitEnv.Has "jwa_build_tables" jwaBuildTablesSpec :=
  jitWpA64EmitEnv_has_of_mem (e := ⟨"jwa_build_tables", _, _, jwaBuildTablesSpec, true⟩)
    (by simp [jitWpA64EmitSpecs, jitWpA64BackendSpecs])
theorem jitWpA64EmitEnv_has_put : jitWpA64EmitEnv.Has "jwa_put" jwaPutSpec :=
  jitWpA64EmitEnv_has_of_mem (e := ⟨"jwa_put", _, _, jwaPutSpec, true⟩)
    (by simp [jitWpA64EmitSpecs, jitWpA64BackendSpecs])
theorem jitWpA64EmitEnv_has_bword : jitWpA64EmitEnv.Has "jwa_bword" jwaBwordSpec :=
  jitWpA64EmitEnv_has_of_mem (e := ⟨"jwa_bword", _, _, jwaBwordSpec, true⟩)
    (by simp [jitWpA64EmitSpecs, jitWpA64BackendSpecs])
theorem jitWpA64EmitEnv_has_emit_stub : jitWpA64EmitEnv.Has "jwa_emit_stub" jwaEmitStubSpec :=
  jitWpA64EmitEnv_has_of_mem (e := ⟨"jwa_emit_stub", _, _, jwaEmitStubSpec, true⟩)
    (by simp [jitWpA64EmitSpecs, jitWpA64BackendSpecs])
theorem jitWpA64EmitEnv_has_emit_prologue :
    jitWpA64EmitEnv.Has "jwa_emit_prologue" jwaEmitPrologueSpec :=
  jitWpA64EmitEnv_has_of_mem (e := ⟨"jwa_emit_prologue", _, _, jwaEmitPrologueSpec, true⟩)
    (by simp [jitWpA64EmitSpecs, jitWpA64BackendSpecs])
theorem jitWpA64EmitEnv_has_emit_binop :
    jitWpA64EmitEnv.Has "jwa_emit_binop" jwaEmitBinopSpec :=
  jitWpA64EmitEnv_has_of_mem (e := ⟨"jwa_emit_binop", _, _, jwaEmitBinopSpec, true⟩)
    (by simp [jitWpA64EmitSpecs, jitWpA64BackendSpecs])
theorem jitWpA64EmitEnv_has_emit_mem : jitWpA64EmitEnv.Has "jwa_emit_mem" jwaEmitMemSpec :=
  jitWpA64EmitEnv_has_of_mem (e := ⟨"jwa_emit_mem", _, _, jwaEmitMemSpec, true⟩)
    (by simp [jitWpA64EmitSpecs, jitWpA64BackendSpecs])
theorem jitWpA64EmitEnv_has_emit_call : jitWpA64EmitEnv.Has "jwa_emit_call" jwaEmitCallSpec :=
  jitWpA64EmitEnv_has_of_mem (e := ⟨"jwa_emit_call", _, _, jwaEmitCallSpec, true⟩)
    (by simp [jitWpA64EmitSpecs, jitWpA64BackendSpecs])
theorem jitWpA64EmitEnv_has_emit_instr :
    jitWpA64EmitEnv.Has "jwa_emit_instr" jwaEmitInstrSpec :=
  jitWpA64EmitEnv_has_of_mem (e := ⟨"jwa_emit_instr", _, _, jwaEmitInstrSpec, true⟩)
    (by simp [jitWpA64EmitSpecs, jitWpA64BackendSpecs])
theorem jitWpA64EmitEnv_has_emit_fns : jitWpA64EmitEnv.Has "jwa_emit_fns" jwaEmitFnsSpec :=
  jitWpA64EmitEnv_has_of_mem (e := ⟨"jwa_emit_fns", _, _, jwaEmitFnsSpec, true⟩)
    (by simp [jitWpA64EmitSpecs, jitWpA64BackendSpecs])
theorem jitWpA64EmitEnv_has_finish : jitWpA64EmitEnv.Has "jwa_finish" jwaFinishSpec :=
  jitWpA64EmitEnv_has_of_mem (e := ⟨"jwa_finish", _, _, jwaFinishSpec, true⟩)
    (by simp [jitWpA64EmitSpecs, jitWpA64BackendSpecs])
theorem jitWpA64EmitEnv_has_set_meta : jitWpA64EmitEnv.Has "jwa_set_meta" jwaSetMetaSpec :=
  jitWpA64EmitEnv_has_of_mem (e := ⟨"jwa_set_meta", _, _, jwaSetMetaSpec, true⟩)
    (by simp [jitWpA64EmitSpecs, jitWpA64BackendSpecs])

theorem jitWpA64EmitMod_acyclic : jitWpA64Emit_module.checkAcyclic = true := by t_kernel_rfl

public theorem jitWpA64EmitMod_ok : LeanQbe.T.ModuleOk jitWpA64EmitEnv jitWpA64Emit_module :=
  Env.ofTable_moduleOk jitWpA64EmitMod_acyclic
    ⟨ CoreVM.lqb0_load_le_wf, CoreVM.lqb0_store_le_wf, CoreVM.lqb0_validate_mod_wf,
      jwa_arm_len_wf, jwa_build_tables_wf, jwa_put_wf, jwa_bword_wf,
      jwa_emit_stub_wf, jwa_emit_prologue_wf, jwa_emit_binop_wf, jwa_emit_mem_wf,
      jwa_emit_call_wf, jwa_emit_instr_wf, jwa_emit_fns_wf, jwa_finish_wf, jwa_set_meta_wf,
      jitwpa64_emit_wf, trivial ⟩
    ⟨ .of (CoreVM.lqb0_load_le_wp _),
      .of (CoreVM.lqb0_store_le_wp _),
      .of (CoreVM.lqb0_validate_mod_wp _ jitWpA64EmitEnv_has_load_le),
      .of (jwa_arm_len_wp _),
      .of (jwa_build_tables_wp _ jitWpA64EmitEnv_has_load_le jitWpA64EmitEnv_has_arm_len),
      .of (jwa_put_wp _ jitWpA64EmitEnv_has_store_le),
      .of (jwa_bword_wp _),
      .of (jwa_emit_stub_wp _ jitWpA64EmitEnv_has_put),
      .of (jwa_emit_prologue_wp _ jitWpA64EmitEnv_has_put),
      .of (jwa_emit_binop_wp _ jitWpA64EmitEnv_has_put),
      .of (jwa_emit_mem_wp _ jitWpA64EmitEnv_has_put),
      .of (jwa_emit_call_wp _ jitWpA64EmitEnv_has_put jitWpA64EmitEnv_has_bword),
      .of (jwa_emit_instr_wp _ jitWpA64EmitEnv_has_put jitWpA64EmitEnv_has_bword
        jitWpA64EmitEnv_has_emit_binop jitWpA64EmitEnv_has_emit_mem
        jitWpA64EmitEnv_has_emit_call),
      .of (jwa_emit_fns_wp _ jitWpA64EmitEnv_has_load_le jitWpA64EmitEnv_has_emit_prologue
        jitWpA64EmitEnv_has_emit_instr jitWpA64EmitEnv_has_arm_len),
      .of (jwa_finish_wp _ jitWpA64EmitEnv_has_load_le jitWpA64EmitEnv_has_emit_stub
        jitWpA64EmitEnv_has_emit_fns),
      .of (jwa_set_meta_wp _),
      .of (jitwpa64_emit_wp _ jitWpA64EmitEnv_has_load_le jitWpA64EmitEnv_has_validate_mod
        jitWpA64EmitEnv_has_build_tables jitWpA64EmitEnv_has_finish jitWpA64EmitEnv_has_set_meta),
      trivial ⟩

/-! ## 2. Verified `QbeUnit`, Exports, `FlatModule`, & `ModuleNoStackAlloc` -/

/-- Verified 16-function Mode-V zero-SFI C0 `LQBA -> AArch64` emitter `QbeUnit`. -/
@[expose] public def jitWpA64EmitUnit : QbeUnit :=
  ⟨jitWpA64Emit_module, jitWpA64EmitEnv, jitWpA64EmitMod_ok⟩

/-- Exported C ABI entry symbols of `jitWpA64EmitUnit`. -/
@[expose] public def jitWpA64EmitExports : List Sym :=
  ["jitwpa64_emit"]

public theorem jitWpA64EmitMod_externs : jitWpA64EmitUnit.mod.externs = [] := rfl

public instance jitWpA64EmitMod_noStackAlloc : ModuleNoStackAlloc jitWpA64EmitUnit.mod :=
  ⟨by t_kernel_rfl⟩

/-- Pre-reified `FlatModule` for machine-free verified execution of `jitWpA64EmitUnit`. -/
@[expose] public def jitWpA64EmitFlatMod : FlatModule :=
  FlatModule.ofModule jitWpA64EmitUnit.mod

/-! ## 3. Unified 6-Arg Stage-T2 `NativeAbi`, `NativeDom`, `NativePost`, & `NativeProc` -/

/-- Minimal `u64` scratch word count required by `jitwpa64_emit` for a `progLen`-byte module
(`max 4 (progLen / 8)`, strictly linear `1x` `total_words`). -/
public abbrev jitWpA64EmitWsWords (progLen : Nat) : Nat :=
  requiredWpWsWords progLen

/-- Unified 6-arg Stage-T2 C ABI of
`jitwpa64_emit(mod_ptr, mod_len, out_ptr, out_cap, work_ptr, work_cap_bytes) -> status`. -/
@[expose] public def jitWpA64EmitAbi (outCap workWords : Nat) : NativeAbi :=
  NativeAbi.ofArgs
    #[.ptr 0, .len 0, .scratchPtr 0, .scratchLen 0, .scratchPtr 1, .scratchLen 1]
    #[outCap, 8 * workWords]
    #[(0, outCap), (1, 32)]

/-- Purely structural decidable input domain (`4 ≤ workWords`, undersized workspaces return `3`,
invalid wire modules return `4`). -/
@[expose] public def jitWpA64EmitDom (outCap workWords : Nat) : NativeDom :=
  fun ins =>
    nativeArenaDom (jitWpA64EmitAbi outCap workWords) maxNativeArenaBytes ins &&
      decide (ins[0]!.length < maxArenaLen) &&
      decide (4 ≤ workWords)

/-- Postcondition: reads back `outs[0]` (`outCap` bytes) and `outs[1]` (`32`-byte 4-word
`JitEmitMeta`), satisfying `JitWpEmitWorkRel`. -/
@[expose] public def jitWpA64EmitPost (outCap workWords : Nat) : NativePost :=
  fun ins obs =>
    obs.outs.size = 2 ∧
    obs.outs[0]!.length = outCap ∧
    obs.outs[1]!.length = 32 ∧
    JitWpEmitWorkRel ins[0]! outCap workWords obs.rc.toNat
      (wpDecodeJitEmitMeta obs.outs[1]!) obs.outs[0]!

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
      wpDecodeJitEmitMeta metaBs = wpMetaOfWords ws := by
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
    unfold wpDecodeJitEmitMeta wpMetaOfWords
    rw [ht0, ht1, ht2, ht3,
      decodeU64LE_toBytes8, decodeU64LE_toBytes8, decodeU64LE_toBytes8, decodeU64LE_toBytes8]
    rfl

public theorem jitWpA64Emit_callSpec (outCap workWords : Nat) (hw4 : 4 ≤ workWords) :
    QbeCallSpec jitWpA64EmitUnit "jitwpa64_emit" (jitWpA64EmitAbi outCap workWords)
      (jitWpA64EmitDom outCap workWords) (jitWpA64EmitPost outCap workWords) := by
  refine ⟨jitwpa64_emit_body,
    by simp [jitWpA64EmitUnit, jitWpA64Emit_module, jitWpA64Emit_fns, jitWpA64Backend_fns,
      jitwpa64_emit, nativeSig, jitWpA64EmitAbi, NativeAbi.ofArgs],
    by simp [NativeAbi.scratchWellFormed, NativeAbi.outsWellFormed,
      jitWpA64EmitAbi, NativeAbi.ofArgs]; omega,
    fun ins hdom => by
      simp only [jitWpA64EmitDom, Bool.and_eq_true] at hdom
      exact hdom.1.1, ?_⟩
  intro ins hdom inBufs scrBufs hin hscr _ _ m hm
  have hmaxLt := maxArena_lt_pow64
  simp only [jitWpA64EmitDom, Bool.and_eq_true, decide_eq_true_eq] at hdom
  obtain ⟨⟨harenaDom, hlenLt⟩, _⟩ := hdom
  have hsum : (ins.toList.map List.length).sum + (outCap + 8 * workWords) ≤
      maxNativeArenaBytes := by
    have hx := of_decide_eq_true (NativeAbi.extra_of_guardDom harenaDom)
    simpa [jitWpA64EmitAbi, NativeAbi.ofArgs] using hx
  have hwfAbi := NativeAbi.wellFormed_of_guardDom harenaDom
  have hins1 : 1 ≤ ins.size := by
    simp [NativeAbi.wellFormed, jitWpA64EmitAbi, NativeAbi.ofArgs] at hwfAbi; omega
  rcases hin with ⟨hinLen, hinEq⟩
  rcases hscr with ⟨hscrLen, hscrEq⟩
  have hscr2 : scrBufs.length = 2 := by
    simpa [jitWpA64EmitAbi, NativeAbi.ofArgs] using hscrLen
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
    hscrEq 0 (by simp [jitWpA64EmitAbi, NativeAbi.ofArgs])
  have hws0 : ws0 = List.replicate (8 * workWords) 0 :=
    hscrEq 1 (by simp [jitWpA64EmitAbi, NativeAbi.ofArgs])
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
  simp only [jitWpA64EmitUnit, nativeArgs, evalNativeArg, jitWpA64EmitAbi, NativeAbi.ofArgs,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  refine jitwpa64_emit_wp jitWpA64EmitEnv jitWpA64EmitEnv_has_load_le
    jitWpA64EmitEnv_has_validate_mod jitWpA64EmitEnv_has_build_tables
    jitWpA64EmitEnv_has_finish jitWpA64EmitEnv_has_set_meta _ m _ _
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
  dsimp only [jitWpA64EmitPost]
  rw [hi0]
  change #[outBs', metaBs].size = 2 ∧ outBs'.length = outCap ∧ metaBs.length = 32 ∧
    JitWpEmitWorkRel b0 outCap workWords rc.toNat (wpDecodeJitEmitMeta metaBs) outBs'
  rw [hmetaDec]
  refine ⟨rfl, hol, hmetaLen, ?_⟩
  simpa [hcap] using hrel

/-- Arch-free verified `NativeProc` for 6-arg Stage-T2 `jitwpa64_emit` (`4 ≤ workWords`). -/
@[expose] public def jitWpA64EmitProc (outCap workWords : Nat) (hw4 : 4 ≤ workWords) :
    NativeProc where
  unit := jitWpA64EmitUnit
  fn := "jitwpa64_emit"
  abi := jitWpA64EmitAbi outCap workWords
  dom := jitWpA64EmitDom outCap workWords
  post := jitWpA64EmitPost outCap workWords
  spec := jitWpA64Emit_callSpec outCap workWords hw4

public instance (outCap workWords : Nat) (hw4 : 4 ≤ workWords) :
    ModuleNoStackAlloc (jitWpA64EmitProc outCap workWords hw4).unit.mod :=
  jitWpA64EmitMod_noStackAlloc

public theorem jitWpA64EmitDom_of_fit {progBs : List UInt8} {outCap workWords : Nat}
    (hlen : progBs.length < maxArenaLen) (hw4 : 4 ≤ workWords)
    (hfit : progBs.length + outCap + 8 * workWords ≤ maxNativeArenaBytes) :
    jitWpA64EmitDom outCap workWords #[progBs] = true := by
  simp only [jitWpA64EmitDom, nativeArenaDom, NativeAbi.guardDom,
    Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨?_, ?_⟩, hlen⟩, hw4⟩
  · simp [NativeAbi.wellFormed, NativeAbi.outsWellFormed, jitWpA64EmitAbi, NativeAbi.ofArgs]
    omega
  · simp only [jitWpA64EmitAbi, NativeAbi.ofArgs, List.toList_toArray,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega

/-! ## 4. Arch-Parametric `Realization sem jitWpA64EmitUnit` Lifting Theorems (`<= std3`) -/

public theorem jitWpA64Emit_realized_sound {sem : NativeSem}
    (R : Realization sem jitWpA64EmitUnit) (hexp : "jitwpa64_emit" ∈ R.exports)
    {progBs : List UInt8} {outCap workWords : Nat} {obs : NativeObs}
    (hlen : progBs.length < maxArenaLen) (hw4 : 4 ≤ workWords)
    (hfit : progBs.length + outCap + 8 * workWords ≤ maxNativeArenaBytes)
    (hret : R.image.Returns sem "jitwpa64_emit" (jitWpA64EmitAbi outCap workWords) #[progBs] obs) :
    jitWpA64EmitPost outCap workWords #[progBs] obs :=
  CodeImage.post_of_returns (R.lift hexp (jitWpA64Emit_callSpec outCap workWords hw4))
    (jitWpA64EmitDom_of_fit hlen hw4 hfit) hret

public theorem jitWpA64Emit_realized_meta {sem : NativeSem}
    (R : Realization sem jitWpA64EmitUnit) (hexp : "jitwpa64_emit" ∈ R.exports)
    {progBs : List UInt8} {outCap workWords : Nat} {obs : NativeObs}
    (hlen : progBs.length < maxArenaLen) (hws : jitWpA64EmitWsWords progBs.length ≤ workWords)
    (hfit : progBs.length + outCap + 8 * workWords ≤ maxNativeArenaBytes)
    (hret : R.image.Returns sem "jitwpa64_emit" (jitWpA64EmitAbi outCap workWords) #[progBs] obs) :
    JitWpEmitMetaRel progBs outCap obs.rc.toNat
      (wpDecodeJitEmitMeta obs.outs[1]!) obs.outs[0]! := by
  have hw4 : 4 ≤ workWords := Nat.le_trans (Nat.le_max_left _ _) hws
  have hpost := jitWpA64Emit_realized_sound R hexp hlen hw4 hfit hret
  have hrel := hpost.2.2.2
  unfold JitWpEmitWorkRel at hrel
  simpa [hws] using hrel

public theorem jitWpA64Emit_realized_complete {sem : NativeSem}
    (R : Realization sem jitWpA64EmitUnit) (hexp : "jitwpa64_emit" ∈ R.exports)
    {progBs : List UInt8} {m : FlatMod0} {outCap workWords : Nat}
    {obs : NativeObs} {img : CodeImage}
    (hlen : progBs.length < maxArenaLen) (hws : jitWpA64EmitWsWords progBs.length ≤ workWords)
    (hfit : progBs.length + outCap + 8 * workWords ≤ maxNativeArenaBytes)
    (hret : R.image.Returns sem "jitwpa64_emit" (jitWpA64EmitAbi outCap workWords) #[progBs] obs)
    (hdec : decodeMod0 (JitCommon.encodeBytesU8 progBs) = some m)
    (hc : jitWpCompileMod m = .ok img)
    (hcap : img.text.size ≤ outCap) :
    obs.rc.toNat = emitStatusOk ∧
    (wpDecodeJitEmitMeta obs.outs[1]!).totalBytes = img.text.size ∧
    (wpDecodeJitEmitMeta obs.outs[1]!).effOutLen = m.outLen ∧
    (wpDecodeJitEmitMeta obs.outs[1]!).effMaxDepth = m.maxDepth ∧
    (wpDecodeJitEmitMeta obs.outs[1]!).validHeader = true ∧
    obs.outs[0]!.take img.text.size = img.text.toList := by
  have hm := jitWpA64Emit_realized_meta R hexp hlen hws hfit hret
  have hh := (jitWpCompileMod_codeOk hc).1
  unfold JitWpEmitMetaRel JitWpEmitMetaRelOf at hm
  rw [hdec] at hm
  simp only [hh, ↓reduceIte] at hm
  obtain ⟨hout, hdep, hval, hmatch⟩ := hm
  rw [hc] at hmatch
  obtain ⟨htot, hif⟩ := hmatch
  rw [ite_eq_left hcap] at hif
  exact ⟨hif.1, htot, hout, hdep, hval, hif.2⟩

public theorem jitWpA64Emit_realized_exists_returns {sem : NativeSem}
    (R : Realization sem jitWpA64EmitUnit) (hexp : "jitwpa64_emit" ∈ R.exports)
    {progBs : List UInt8} {outCap workWords : Nat}
    (hlen : progBs.length < maxArenaLen) (hw4 : 4 ≤ workWords)
    (hfit : progBs.length + outCap + 8 * workWords ≤ maxNativeArenaBytes) :
    ∃ obs,
      R.image.Returns sem "jitwpa64_emit" (jitWpA64EmitAbi outCap workWords) #[progBs] obs ∧
      (jitWpA64EmitProc outCap workWords hw4).Returns #[progBs] obs ∧
      jitWpA64EmitPost outCap workWords #[progBs] obs :=
  R.exists_returns (P := jitWpA64EmitProc outCap workWords hw4) hexp
    (jitWpA64EmitDom_of_fit hlen hw4 hfit)

public theorem jitWpA64Emit_realized_consistent {sem : NativeSem}
    (R : Realization sem jitWpA64EmitUnit) (hexp : "jitwpa64_emit" ∈ R.exports)
    {progBs : List UInt8} {outCap workWords : Nat}
    (hlen : progBs.length < maxArenaLen) (hw4 : 4 ≤ workWords)
    (hfit : progBs.length + outCap + 8 * workWords ≤ maxNativeArenaBytes) :
    ¬ QbeCallSpec jitWpA64EmitUnit "jitwpa64_emit" (jitWpA64EmitAbi outCap workWords)
        (jitWpA64EmitDom outCap workWords) (fun _ _ => False) := by
  intro hfalse
  obtain ⟨obs, hret, _⟩ := jitWpA64Emit_realized_exists_returns R hexp hlen hw4 hfit
  exact CodeImage.post_of_returns (R.lift hexp hfalse)
    (jitWpA64EmitDom_of_fit hlen hw4 hfit) hret

/-! ## 5. End-to-End Composition with `jitWpA64Backend.emitC0_wp_returns_eq_evalFuelFree` -/

/-- **End-to-End Mode-V Zero-SFI, Zero-Fuel Two-Stage Soundness (`<= std3`):**
For ANY `Realization sem jitWpA64EmitUnit`, when `jitwpa64_emit` returns `rc = 0` (`OK`) on
`progBs` and running the emitted bytes under AArch64 `Arm64.Native.byteSem` with
`(meta_.effOutLen, meta_.effMaxDepth)` returns `jitObs`, then whenever `CallSafe` holds,
the native AArch64 result agrees bit-for-bit with `evalFuelFree` (ZERO fuel cap, ZERO SFI!). -/
public theorem emitC0A64_wp_compiled_returns_eq_evalFuelFree {sem : NativeSem}
    (R : Realization sem jitWpA64EmitUnit) (hexp : "jitwpa64_emit" ∈ R.exports)
    {progBs inBs : List UInt8} {outCap workWords scrLen : Nat}
    {emitObs jitObs : NativeObs}
    (hlen : progBs.length < maxArenaLen) (hws : jitWpA64EmitWsWords progBs.length ≤ workWords)
    (hfit : progBs.length + outCap + 8 * workWords ≤ maxNativeArenaBytes)
    (hEmit : R.image.Returns sem "jitwpa64_emit"
      (jitWpA64EmitAbi outCap workWords) #[progBs] emitObs)
    (hrc : emitObs.rc.toNat = emitStatusOk)
    (hsafe : CallSafe (JitCommon.encodeBytesU8 progBs) (JitCommon.encodeBytesU8 inBs) scrLen)
    (hJit :
      let meta_ := wpDecodeJitEmitMeta emitObs.outs[1]!
      (jitWpA64Backend.mkCodeImage (emitObs.outs[0]!.take meta_.totalBytes)).Returns
        Arm64.Native.byteSem jitWpEntrySym
        (jitWpAbi inBs.length meta_.effOutLen scrLen meta_.effMaxDepth) #[inBs] jitObs) :
    decodeJitWpOk inBs.length (wpDecodeJitEmitMeta emitObs.outs[1]!).effOutLen jitObs =
      evalFuelFree (JitCommon.encodeBytesU8 progBs) (JitCommon.encodeBytesU8 inBs) scrLen
        ((callSafe_iff_exists_pow2_ok _ _ _).mp hsafe) :=
  jitWpA64Backend.emitC0_wp_returns_eq_evalFuelFree
    (jitWpA64Emit_realized_meta R hexp hlen hws hfit hEmit) hrc hsafe hJit

/-! ## 6. Computable Machine-Free QBE Execution (`runJitWpA64EmitQbe`, `runJitWpA64EmitQbeBA`) -/

@[expose] public def runJitWpA64EmitQbe (progBs : List UInt8) (outCap workWords qbeFuel : Nat) :
    InterpCallResult :=
  interpFlatCall jitWpA64EmitFlatMod "jitwpa64_emit"
    (jitWpA64EmitAbi outCap workWords) #[progBs] qbeFuel

@[expose] public def runJitWpA64EmitQbeBA (progBs : List UInt8) (outCap workWords qbeFuel : Nat) :
    InterpCallResult :=
  (interpFlatCallBA jitWpA64EmitFlatMod "jitwpa64_emit" (jitWpA64EmitAbi outCap workWords)
    (inputsToByteArrays #[progBs]) qbeFuel).toCallResult

public theorem runJitWpA64EmitQbe_sound {progBs : List UInt8} {outCap workWords qbeFuel : Nat}
    {obs : NativeObs}
    (hlen : progBs.length < maxArenaLen) (hw4 : 4 ≤ workWords)
    (hfit : progBs.length + outCap + 8 * workWords ≤ maxNativeArenaBytes)
    (hrun : runJitWpA64EmitQbe progBs outCap workWords qbeFuel = .ok obs) :
    jitWpA64EmitPost outCap workWords #[progBs] obs := by
  have hret := interpFlatCall_returns (P := jitWpA64EmitProc outCap workWords hw4)
    jitWpA64EmitMod_externs (jitWpA64EmitDom_of_fit hlen hw4 hfit) hrun
    (FlatModule.ofModule_refines jitWpA64EmitUnit.mod)
  exact NativeProc.post_of_returns hret

public theorem runJitWpA64EmitQbeBA_sound {progBs : List UInt8} {outCap workWords qbeFuel : Nat}
    {obs : NativeObs}
    (hlen : progBs.length < maxArenaLen) (hw4 : 4 ≤ workWords)
    (hfit : progBs.length + outCap + 8 * workWords ≤ maxNativeArenaBytes)
    (hrun : runJitWpA64EmitQbeBA progBs outCap workWords qbeFuel = .ok obs) :
    jitWpA64EmitPost outCap workWords #[progBs] obs := by
  unfold runJitWpA64EmitQbeBA at hrun
  rw [interpFlatCallBA_eq_interpFlatCall] at hrun
  exact runJitWpA64EmitQbe_sound hlen hw4 hfit hrun

/-! ## 7. Closed `JitWpA64EmitCert` Bundle & Single-Pass `<= std3` Audit -/

public structure JitWpA64EmitCert : Prop where
  mod_ok : LeanQbe.T.ModuleOk jitWpA64EmitEnv jitWpA64Emit_module
  no_stack_alloc : ModuleNoStackAlloc jitWpA64EmitUnit.mod
  call_spec : ∀ outCap workWords, 4 ≤ workWords →
    QbeCallSpec jitWpA64EmitUnit "jitwpa64_emit" (jitWpA64EmitAbi outCap workWords)
      (jitWpA64EmitDom outCap workWords) (jitWpA64EmitPost outCap workWords)
  realized_sound : ∀ {sem : NativeSem} (R : Realization sem jitWpA64EmitUnit),
    "jitwpa64_emit" ∈ R.exports →
    ∀ {progBs : List UInt8} {outCap workWords : Nat} {obs : NativeObs},
      progBs.length < maxArenaLen → 4 ≤ workWords →
      progBs.length + outCap + 8 * workWords ≤ maxNativeArenaBytes →
      R.image.Returns sem "jitwpa64_emit" (jitWpA64EmitAbi outCap workWords) #[progBs] obs →
      jitWpA64EmitPost outCap workWords #[progBs] obs
  realized_meta : ∀ {sem : NativeSem} (R : Realization sem jitWpA64EmitUnit),
    "jitwpa64_emit" ∈ R.exports →
    ∀ {progBs : List UInt8} {outCap workWords : Nat} {obs : NativeObs},
      progBs.length < maxArenaLen → jitWpA64EmitWsWords progBs.length ≤ workWords →
      progBs.length + outCap + 8 * workWords ≤ maxNativeArenaBytes →
      R.image.Returns sem "jitwpa64_emit" (jitWpA64EmitAbi outCap workWords) #[progBs] obs →
      JitWpEmitMetaRel progBs outCap obs.rc.toNat
        (wpDecodeJitEmitMeta obs.outs[1]!) obs.outs[0]!
  compiled_eq_evalFuelFree : ∀ {sem : NativeSem} (R : Realization sem jitWpA64EmitUnit),
    "jitwpa64_emit" ∈ R.exports →
    ∀ {progBs inBs : List UInt8} {outCap workWords scrLen : Nat} {emitObs jitObs : NativeObs},
      progBs.length < maxArenaLen → jitWpA64EmitWsWords progBs.length ≤ workWords →
      progBs.length + outCap + 8 * workWords ≤ maxNativeArenaBytes →
      R.image.Returns sem "jitwpa64_emit" (jitWpA64EmitAbi outCap workWords) #[progBs] emitObs →
      emitObs.rc.toNat = emitStatusOk →
      (hsafe : CallSafe (JitCommon.encodeBytesU8 progBs) (JitCommon.encodeBytesU8 inBs) scrLen) →
      (let meta_ := wpDecodeJitEmitMeta emitObs.outs[1]!
       (jitWpA64Backend.mkCodeImage (emitObs.outs[0]!.take meta_.totalBytes)).Returns
         Arm64.Native.byteSem jitWpEntrySym
         (jitWpAbi inBs.length meta_.effOutLen scrLen meta_.effMaxDepth) #[inBs] jitObs) →
      decodeJitWpOk inBs.length (wpDecodeJitEmitMeta emitObs.outs[1]!).effOutLen jitObs =
        evalFuelFree (JitCommon.encodeBytesU8 progBs) (JitCommon.encodeBytesU8 inBs) scrLen
          ((callSafe_iff_exists_pow2_ok _ _ _).mp hsafe)

public theorem jitWpA64EmitCert : JitWpA64EmitCert where
  mod_ok := jitWpA64EmitMod_ok
  no_stack_alloc := jitWpA64EmitMod_noStackAlloc
  call_spec := jitWpA64Emit_callSpec
  realized_sound := fun R hexp => jitWpA64Emit_realized_sound R hexp
  realized_meta := fun R hexp => jitWpA64Emit_realized_meta R hexp
  compiled_eq_evalFuelFree := fun R hexp => emitC0A64_wp_compiled_returns_eq_evalFuelFree R hexp

private theorem jitWpA64Emit_std3_bundle : True := by
  let _ := @jitWpA64EmitMod_ok
  let _ := @jitWpA64EmitUnit
  let _ := @jitWpA64EmitMod_noStackAlloc
  let _ := @jitWpA64Emit_callSpec
  let _ := @jitWpA64EmitProc
  let _ := @jitWpA64Emit_realized_sound
  let _ := @jitWpA64Emit_realized_meta
  let _ := @jitWpA64Emit_realized_complete
  let _ := @jitWpA64Emit_realized_exists_returns
  let _ := @jitWpA64Emit_realized_consistent
  let _ := @emitC0A64_wp_compiled_returns_eq_evalFuelFree
  let _ := @runJitWpA64EmitQbe_sound
  let _ := @runJitWpA64EmitQbeBA_sound
  let _ := @jitWpA64EmitCert
  trivial

#assert_std3 jitWpA64Emit_std3_bundle

end LeanQbe.T.Examples.LeanKernel.Accel.JitWpA64
