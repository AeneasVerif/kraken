/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.Bare.Vm.ProofsExec
public import LeanQbe.T.Flat
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.InterpCodec
public import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Rules
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.MainCertInline
meta import LeanQbe.T.Frontend.Bare.Vm.Program
meta import LeanQbe.T.Native.Std3Guard

/-!
# Arch-Free `BareVM` `ModuleOk`, `QbeUnit`, `InterpRealization`, & `NativeProc` Bundle (`Cert`)

Packages the 31-function verified universal `BareVM` C0 codec engine (`<= std3`, `0` sorry,
`0` x86-64/AArch64 imports) once at the QBE-IR level for dual-arch `byteSem` realizations and
certified `FastInterp` execution:
* `barevm_module_acyclic` & `barevm_module_ok : ModuleOk bareVmEnv barevm_module`
* Materialized `bareVmFlatMod`, `bareVmFlatMod_eq`, `bareVmUnit : QbeUnit`, and
  `@[interp_realization] bareVmInterpReal : InterpRealization bareVmUnit`
* Arch-free `NativeAbi`, `NativeDom`, `NativePost`, `QbeCallSpec`, and `NativeProc` for:
  - `bare_validate_exact` (`bareValidateExactProc`)
  - `bare_decode_tape` (`bareDecodeTapeProc`)
  - `bare_encode_tape` (`bareEncodeTapeProc`)
* Parametric `Realization sem bareVmUnit` lift theorems instantiated at both
  `Amd64.Native.byteSem` and `Arm64.Native.byteSem` in `BareVmTest`
* `#assert_std3` audits across all exported `Bare.Vm` theorems
-/

set_option autoImplicit false

namespace LeanQbe.T.Frontend.Bare.Vm

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.ProofUtil LeanQbe.T.Frontend.Bare
open scoped LeanQbe.T.FC

/-! ## 1. Closed `ModuleOk bareVmEnv barevm_module` Certificate (`<= std3`) -/

public section

/-- Static acyclicity of the 31-function `barevm_module` call graph. -/
theorem barevm_module_acyclic : barevm_module.checkAcyclic = true := by
  decide +kernel

private theorem barevm_module_fns_wf : ∀ fn ∈ barevm_module.fns, Func.Wf fn.body := by
  intro fn hmem
  simp only [barevm_module, barevm_fns, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bare_zigzag_enc_wf
  · exact bare_zigzag_dec_wf
  · exact bare_rd_u16_wf
  · exact bare_rd_u32_wf
  · exact bare_rd_u64_wf
  · exact bare_read_uint_wf
  · exact bare_write_uint_wf
  · exact bare_utf8_valid_wf
  · exact bare_enum_has_tag_wf
  · exact bare_union_find_tag_wf
  · exact bare_node_is_key_wf
  · exact bare_check_enum_tags_wf
  · exact bare_check_union_arms_wf
  · exact bare_check_struct_fields_wf
  · exact bare_rom_validate_node_wf
  · exact bare_rom_validate_wf
  · exact bare_slice_le_wf
  · exact bare_slice_eq_wf
  · exact bare_copy_pairs_wf
  · exact bare_merge_run_wf
  · exact bare_merge_pass_wf
  · exact bare_check_no_dup_keys_wf
  · exact bare_eval_leaf_wf
  · exact bare_emit_tape_wf
  · exact bare_vm_exec_wf
  · exact bare_validate_exact_wf
  · exact bare_validate_tid_wf
  · exact bare_decode_tape_wf
  · exact bare_copy_bytes_wf
  · exact bare_write_fixed_le_wf
  · exact bare_encode_tape_wf

private theorem bareVmEnv_has_self {f : Sym} {as rs : List Ty} {S : Spec as rs}
    (h : bareVmEnv f as rs = S) : bareVmEnv.Has f S := by
  intro xs m Q X hS; rw [h]; exact hS

private theorem barevm_module_fns_wp :
    ∀ fn ∈ barevm_module.fns, ∀ xs m Q X,
      bareVmEnv fn.name fn.as fn.rs xs m Q X → Func.wp bareVmEnv fn.body xs m Q X := by
  intro fn hmem
  simp only [barevm_module, barevm_fns, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bare_zigzag_enc_wp bareVmEnv
  · exact bare_zigzag_dec_wp bareVmEnv
  · exact bare_rd_u16_wp bareVmEnv
  · exact bare_rd_u32_wp bareVmEnv
  · exact bare_rd_u64_wp bareVmEnv (bareVmEnv_has_self rfl)
  · exact bare_read_uint_wp bareVmEnv
  · exact bare_write_uint_wp bareVmEnv
  · exact bare_utf8_valid_wp bareVmEnv
  · exact bare_enum_has_tag_wp bareVmEnv (bareVmEnv_has_self rfl)
  · exact bare_union_find_tag_wp bareVmEnv (bareVmEnv_has_self rfl)
  · exact bare_node_is_key_wp bareVmEnv (bareVmEnv_has_self rfl)
  · exact bare_check_enum_tags_wp bareVmEnv (bareVmEnv_has_self rfl)
  · exact bare_check_union_arms_wp bareVmEnv (bareVmEnv_has_self rfl)
  · exact bare_check_struct_fields_wp bareVmEnv (bareVmEnv_has_self rfl)
  · exact bare_rom_validate_node_wp bareVmEnv (bareVmEnv_has_self rfl)
      (bareVmEnv_has_self rfl) (bareVmEnv_has_self rfl) (bareVmEnv_has_self rfl)
      (bareVmEnv_has_self rfl) (bareVmEnv_has_self rfl) (bareVmEnv_has_self rfl)
  · exact bare_rom_validate_wp bareVmEnv (bareVmEnv_has_self rfl) (bareVmEnv_has_self rfl)
  · exact bare_slice_le_wp bareVmEnv
  · exact bare_slice_eq_wp bareVmEnv
  · exact bare_copy_pairs_wp bareVmEnv
  · exact bare_merge_run_wp bareVmEnv (bareVmEnv_has_self rfl) (bareVmEnv_has_self rfl)
  · exact bare_merge_pass_wp bareVmEnv (bareVmEnv_has_self rfl)
  · exact bare_check_no_dup_keys_wp bareVmEnv (bareVmEnv_has_self rfl)
      (bareVmEnv_has_self rfl) (bareVmEnv_has_self rfl)
  · exact bare_eval_leaf_wp bareVmEnv (bareVmEnv_has_self rfl) (bareVmEnv_has_self rfl)
      (bareVmEnv_has_self rfl) (bareVmEnv_has_self rfl) (bareVmEnv_has_self rfl)
      (bareVmEnv_has_self rfl) (bareVmEnv_has_self rfl)
  · exact bare_emit_tape_wp bareVmEnv
  · exact bare_vm_exec_wp bareVmEnv (bareVmEnv_has_self rfl) (bareVmEnv_has_self rfl)
      (bareVmEnv_has_self rfl) (bareVmEnv_has_self rfl) (bareVmEnv_has_self rfl)
      (bareVmEnv_has_self rfl) (bareVmEnv_has_self rfl) (bareVmEnv_has_self rfl)
  · exact bare_validate_exact_wp bareVmEnv (bareVmEnv_has_self rfl)
  · exact bare_validate_tid_wp bareVmEnv (bareVmEnv_has_self rfl)
  · exact bare_decode_tape_wp bareVmEnv (bareVmEnv_has_self rfl)
  · exact bare_copy_bytes_wp bareVmEnv
  · exact bare_write_fixed_le_wp bareVmEnv
  · exact bare_encode_tape_wp bareVmEnv (bareVmEnv_has_self rfl) (bareVmEnv_has_self rfl)
      (bareVmEnv_has_self rfl) (bareVmEnv_has_self rfl) (bareVmEnv_has_self rfl)

/-- Closed `ModuleOk` soundness certificate for all 31 C0 functions of `barevm_module`. -/
theorem barevm_module_ok : ModuleOk bareVmEnv barevm_module :=
  Module.moduleOk_of_checkAcyclic barevm_module_acyclic barevm_module_fns_wf barevm_module_fns_wp

/-! ## 2. Materialized `TFlatFn` Module, `QbeUnit`, & `InterpRealization` -/

meta section
open Lean Elab Command in
run_cmd do
  let ns ← getCurrNamespace
  let modNm := ns ++ `bareVmFlatMod
  let fnsNm := ns ++ `bareVmFlatFns
  let srcFnsE := mkApp (Lean.mkConst ``LeanQbe.T.Module.fns) (Lean.mkConst ``barevm_module)
  let tfs : List TFlatFn :=
    barevm_module.fns.map fun fn => ⟨fn.name, fn.as, fn.rs, reifyFunc fn.body⟩
  let flatTy := Lean.mkConst ``LeanQbe.T.TFlatFn
  let fnTy := Lean.mkConst ``LeanQbe.T.Fn
  let listFlatTy := mkApp (Lean.mkConst ``List [.zero]) flatTy
  let listFnTy := mkApp (Lean.mkConst ``List [.one]) fnTy
  let modTy := Lean.mkConst ``LeanQbe.T.Module
  liftCoreM do
    let (flatConsts, fnConsts) ← InlineMeta.emitMatFnDefs modNm tfs true
    addCertDef fnsNm listFlatTy (InlineMeta.mkListLit .zero flatTy flatConsts) true
    let symTy := Lean.mkConst ``LeanQbe.T.Sym
    let modVal := mkApp4 (Lean.mkConst ``LeanQbe.T.Module.mk)
      (InlineMeta.mkListLit .one fnTy fnConsts)
      (mkApp (Lean.mkConst ``List.nil [.zero]) (Lean.mkConst ``LeanQbe.T.Extern))
      (mkApp (Lean.mkConst ``List.nil [.zero]) symTy)
      (mkApp (Lean.mkConst ``List.nil [.zero]) (Lean.mkConst ``LeanQbe.T.RodataDef))
    addCertDef modNm modTy modVal true
    let flatModFnsE := mkApp (Lean.mkConst ``LeanQbe.T.Module.fns) (Lean.mkConst modNm)
    let mapFlatE := mkApp4 (Lean.mkConst ``List.map [.zero, .one])
      flatTy fnTy (Lean.mkConst ``LeanQbe.T.TFlatFn.toFn) (Lean.mkConst fnsNm)
    addKernelEqThm (ns ++ `bareVmFlatMod_fns_flat_eq) listFnTy flatModFnsE mapFlatE .one
    addKernelEqThm (ns ++ `bareVmFlatMod_fns_eq) listFnTy flatModFnsE srcFnsE .one
end

/-- Static acyclicity of materialized `bareVmFlatMod` (`0` externs, `0` exits). -/
theorem bareVmFlatMod_acyclic : bareVmFlatMod.checkAcyclic = true := by
  decide +kernel

/-- Exact function-list equality between materialized `bareVmFlatMod` and PHOAS `barevm_module`. -/
theorem bareVmFlatMod_eq : bareVmFlatMod.fns = barevm_module.fns :=
  bareVmFlatMod_fns_eq

/-- Closed `ModuleOk` for materialized `bareVmFlatMod` (`0` externs, `0` exits). -/
theorem bareVmFlatMod_ok : ModuleOk bareVmEnv bareVmFlatMod :=
  Module.moduleOk_of_checkAcyclic bareVmFlatMod_acyclic
    (by rw [bareVmFlatMod_fns_eq]; exact barevm_module_fns_wf)
    (by rw [bareVmFlatMod_fns_eq]; exact barevm_module_fns_wp)

end

/-- Verified `QbeUnit` for the universal 31-function `BareVM` codec engine. -/
@[expose] public def bareVmUnit : QbeUnit :=
  ⟨bareVmFlatMod, bareVmEnv, bareVmFlatMod_ok⟩

/-- Certified pure-Lean / `FastInterp` interpreter realization of `bareVmUnit` (`<= std3`). -/
@[expose, interp_realization] public def bareVmInterpReal : InterpRealization bareVmUnit :=
  InterpRealization.ofUnit bareVmUnit rfl

/-! ## 3. Arch-Free `NativeAbi`, `NativeDom`, `NativePost`, `QbeCallSpec`, & `NativeProc` -/

private theorem list_le_sum_of_mem {xs : List Nat} {x : Nat} (h : x ∈ xs) : x ≤ xs.sum := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    cases h with
    | head => exact Nat.le_add_right _ _
    | tail _ h' => exact Nat.le_trans (ih h') (Nat.le_add_left _ _)

private theorem bare_arena_2in_1scr {inBufs scrBufs : List (BitVec 64 × List UInt8)}
    {ins : NativeInputs} {workLen : Nat} {abi : NativeAbi} {m : Mem 64}
    (hargs : abi.args = #[.ptr 0, .len 0, .ptr 1, .len 1, .scratchPtr 0, .scratchLen 0])
    (hscrSpec : abi.scratch = #[workLen]) (hdom : nativeArenaDom abi maxNativeArenaBytes ins = true)
    (hin : ArenaMatchesInputs inBufs ins) (hscr : ArenaMatchesScratch scrBufs abi.scratch)
    (hm : (arenaMem inBufs ⋆ arenaMem scrBufs) m) :
    ∃ p0 b0 p1 b1 inRest p2 b2,
      inBufs = (p0, b0) :: (p1, b1) :: inRest ∧ scrBufs = [(p2, b2)] ∧ 2 ≤ ins.size ∧
      b0 = ins[0]! ∧ b1 = ins[1]! ∧ b2.length = workLen ∧
      b0.length < 2 ^ 60 ∧ b1.length < 2 ^ 60 ∧ b2.length < 2 ^ 60 ∧
      (bytes p0 b0 ⋆ bytes p1 b1 ⋆ bytes p2 b2 ⋆ arenaMem inRest) m := by
  have hwfAbi := NativeAbi.wellFormed_of_guardDom hdom
  have hsum : (ins.toList.map List.length).sum + abi.scratch.toList.sum ≤ maxNativeArenaBytes :=
    of_decide_eq_true (NativeAbi.extra_of_guardDom hdom)
  have hinsLen : 2 ≤ ins.size := by
    simp [NativeAbi.wellFormed, hargs] at hwfAbi; exact hwfAbi.1.2.1
  rcases hin with ⟨hinLen, hinEq⟩; rcases hscr with ⟨hscrLen, hscrEq⟩
  have hscrLen1 : scrBufs.length = 1 := by simpa [hscrSpec] using hscrLen
  rcases inBufs with _ | ⟨⟨p0, b0⟩, _ | ⟨⟨p1, b1⟩, inRest⟩⟩
  · rw [List.length_nil] at hinLen; exact absurd (hinLen.symm ▸ hinsLen) (by decide)
  · rw [List.length_singleton] at hinLen; exact absurd (hinLen.symm ▸ hinsLen) (by decide)
  · rcases scrBufs with _ | ⟨⟨p2, b2⟩, _ | _⟩
    · simp at hscrLen1
    · have h0Lt : 0 < ins.size := Nat.lt_of_lt_of_le (by decide) hinsLen
      have hb0 : b0 = ins[0]'h0Lt := hinEq 0 h0Lt
      have hb1 : b1 = ins[1]'hinsLen := hinEq 1 hinsLen
      have hb2Len : b2.length = workLen := by
        have hb2 : b2 = List.replicate workLen 0 := by
          simpa [hscrSpec] using hscrEq 0 (by simp [hscrSpec])
        rw [hb2, List.length_replicate]
      have hmem0 : b0.length ≤ (ins.toList.map List.length).sum := list_le_sum_of_mem
        (List.mem_map.mpr ⟨ins[0]'h0Lt, Array.mem_toList_iff.mpr (Array.getElem_mem h0Lt),
          by rw [hb0]⟩)
      have hmem1 : b1.length ≤ (ins.toList.map List.length).sum := list_le_sum_of_mem
        (List.mem_map.mpr ⟨ins[1]'hinsLen, Array.mem_toList_iff.mpr (Array.getElem_mem hinsLen),
          by rw [hb1]⟩)
      have hscrSum : abi.scratch.toList.sum = workLen := by simp [hscrSpec]
      have hmax : maxNativeArenaBytes < 2 ^ 60 := by decide
      have hm' : (bytes p0 b0 ⋆ bytes p1 b1 ⋆ bytes p2 b2 ⋆ arenaMem inRest) m := by
        dsimp only [arenaMem, bytes] at hm ⊢; rw [Std.ExtHashMap.sep_emp] at hm; fperm hm
      exact ⟨p0, b0, p1, b1, inRest, p2, b2, rfl, rfl, hinsLen,
        by rw [hb0, getElem!_pos ins 0 h0Lt], by rw [hb1, getElem!_pos ins 1 hinsLen], hb2Len,
        Nat.lt_of_le_of_lt (Nat.le_trans hmem0 (Nat.le_trans (Nat.le_add_right _ _) hsum)) hmax,
        Nat.lt_of_le_of_lt (Nat.le_trans hmem1 (Nat.le_trans (Nat.le_add_right _ _) hsum)) hmax,
        Nat.lt_of_le_of_lt (Nat.le_trans (hb2Len ▸ hscrSum ▸ Nat.le_add_left _ _) hsum) hmax, hm'⟩
    · simp at hscrLen1

private theorem bv64_toNat_len {bs : List UInt8} (h : bs.length < 2 ^ 60) :
    (BitVec.ofNat 64 bs.length).toNat = bs.length := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans h (by decide))]

private theorem bare_fn_mem_flat (fn : Fn) (h : fn ∈ barevm_fns) : fn ∈ bareVmFlatMod.fns := by
  rw [bareVmFlatMod_fns_eq]; exact h

private theorem bare_arena_load_out {p0 p1 p2 : BitVec 64} {b0 b1 b2 outBs : List UInt8}
    {inRest : List (BitVec 64 × List UInt8)} {cap : Nat} {m' : Mem 64}
    (hout : outBs.length = b2.length) (hb2 : b2.length = cap) (hfit : b2.length < 2 ^ 60)
    (hm1 : (bytes p0 b0 ⋆ bytes p1 b1 ⋆ bytes p2 outBs ⋆ arenaMem inRest) m') :
    Mem.loadBytes m' p2 cap = some outBs := by
  have hmOut : (Eq (outBs.At p2) ⋆ (Eq (b0.At p0) ⋆ Eq (b1.At p1) ⋆ arenaMem inRest)) m' := by
    dsimp only [bytes] at hm1; fperm hm1
  have hl := loadBytes_sep_At (Nat.le_of_lt (Nat.lt_trans (hout ▸ hfit) (by decide))) hmOut
  rwa [hout, hb2] at hl

/-- C ABI for `bare_validate_exact(rom, rom_len, wire, wire_len, work, work_len)`. -/
@[expose] public def bareValidateExactAbi (workLen : Nat := 16384) : NativeAbi :=
  NativeAbi.ofArgs #[.ptr 0, .len 0, .ptr 1, .len 1, .scratchPtr 0, .scratchLen 0] #[workLen]

/-- Decidable input domain for `bare_validate_exact` (`rom`, `wire`, total arena `≤ 2^40` B). -/
@[expose] public def bareValidateExactDom (workLen : Nat := 16384) : NativeDom :=
  nativeArenaDom (bareValidateExactAbi workLen) maxNativeArenaBytes

/-- Exact soundness & completeness postcondition for `bare_validate_exact`. -/
@[expose] public def bareValidateExactPost (workLen : Nat := 16384) : NativePost := fun ins obs =>
  (obs.rc = 0#64 ∨ obs.rc = 1#64) ∧
  (obs.rc = 1#64 →
    ∃ (r : BareRom) (ty : ResolvedTy) (v : BareVal),
      decodeRom (toBA ins[0]!) = some r ∧
      romToResolvedTy? r (r.nodes.size - 1) = some ty ∧
      decodeExact ty (toBA ins[1]!) = some v ∧
      encode ty v = toBA ins[1]!) ∧
  (∀ (r : BareRom) (ty : ResolvedTy),
    decodeRom (toBA ins[0]!) = some r →
    romToResolvedTy? r (r.nodes.size - 1) = some ty →
    ins[1]!.length ≤ 0x0FFFFFFF →
    let ww := min (workLen / 8) 0xFFFFFFFF
    r.nodes.size ≤ ww → vmScratchWords r ins[1]!.length ≤ ww →
    obs.rc = 0#64 → decodeExact ty (toBA ins[1]!) = none)

/-- Arch-free `QbeCallSpec` proof for `bare_validate_exact` at any scratch length `workLen`. -/
public theorem bareValidateExact_callSpec (workLen : Nat := 16384) :
    QbeCallSpec bareVmUnit "bare_validate_exact" (bareValidateExactAbi workLen)
      (bareValidateExactDom workLen) (bareValidateExactPost workLen) := by
  refine ⟨bare_validate_exact_body,
    bare_fn_mem_flat bare_validate_exact (by simp [barevm_fns]), rfl, fun _ h => h, ?_⟩
  intro ins hdom inBufs scrBufs hin hscr _ _ m hm
  obtain ⟨p0, b0, p1, b1, inRest, p2, b2, rfl, rfl, _, hb0, hb1, hb2Len,
    hfit0, hfit1, hfit2, hm'⟩ := bare_arena_2in_1scr (abi := bareValidateExactAbi workLen)
      rfl rfl hdom hin hscr hm
  dsimp only [bareVmUnit, bareValidateExactAbi, NativeAbi.ofArgs, nativeArgs, evalNativeArg,
    List.toList_toArray, List.getD]
  refine bare_validate_exact_wp bareVmEnv (bareVmEnv_has_self rfl) _ m _ _
    ⟨b0, b1, b2, arenaMem inRest, hm',
      bv64_toNat_len hfit0, bv64_toNat_len hfit1, bv64_toNat_len hfit2,
      hfit0, hfit1, hfit2, fun rc wb' m' _ _ h01 h1 h0 => ?_⟩
  refine ⟨#[], ArenaReadsOuts.empty, h01, ?_, ?_⟩
  · intro hrc1; rw [← hb0, ← hb1]; exact h1 hrc1
  · intro r ty hdec hty hw; dsimp only; intro hn hsc hrc0
    rw [← hb0] at hdec; rw [← hb1] at hw hsc ⊢; rw [← hb2Len] at hn hsc
    exact h0 r ty hdec hty hw hn hsc hrc0

/-- Arch-free verified `NativeProc` for `bare_validate_exact`. -/
@[expose] public def bareValidateExactProc (workLen : Nat := 16384) : NativeProc where
  unit := bareVmUnit
  fn := "bare_validate_exact"
  abi := bareValidateExactAbi workLen
  dom := bareValidateExactDom workLen
  post := bareValidateExactPost workLen
  spec := bareValidateExact_callSpec workLen

set_option compiler.extract_closed false in
/-- C ABI for `bare_decode_tape(rom, rom_len, wire, wire_len, work, work_len)` returning the
flat 24-byte/node tape prefix in `outs[0]`. -/
@[expose] public def bareDecodeTapeAbi (workLen : Nat := 16384) : NativeAbi :=
  NativeAbi.ofArgs #[.ptr 0, .len 0, .ptr 1, .len 1, .scratchPtr 0, .scratchLen 0]
    #[workLen] #[(0, workLen)]

/-- Decidable input domain for `bare_decode_tape`. -/
@[expose] public def bareDecodeTapeDom (workLen : Nat := 16384) : NativeDom :=
  nativeArenaDom (bareDecodeTapeAbi workLen) maxNativeArenaBytes

/-- Exact soundness, completeness, & tape-fidelity postcondition for `bare_decode_tape`. -/
@[expose] public def bareDecodeTapePost (workLen : Nat := 16384) : NativePost := fun ins obs =>
  obs.outs.size = 1 ∧ obs.outs[0]!.length = workLen ∧
  (obs.rc ≠ 0xFFFFFFFFFFFFFFFF#64 →
    ∃ (r : BareRom) (ty : ResolvedTy) (tape : List TapeNode) (v : BareVal),
      decodeRom (toBA ins[0]!) = some r ∧
      romToResolvedTy? r (r.nodes.size - 1) = some ty ∧
      vmRunExact r (toBA ins[1]!) (r.nodes.size - 1) = some tape ∧
      decodeExact ty (toBA ins[1]!) = some v ∧
      encode ty v = toBA ins[1]! ∧
      encodeTapeNodes (toBA ins[1]!) tape = some (toBA ins[1]!) ∧
      obs.rc.toNat = tape.length ∧ 24 * tape.length ≤ workLen ∧
      obs.outs[0]!.take (24 * tape.length) = (tapeNodesToBytes tape).data.toList) ∧
  (∀ (r : BareRom) (ty : ResolvedTy),
    decodeRom (toBA ins[0]!) = some r →
    romToResolvedTy? r (r.nodes.size - 1) = some ty →
    ins[1]!.length ≤ 0x0FFFFFFF →
    let ww := min (workLen / 8) 0xFFFFFFFF
    r.nodes.size ≤ ww → vmScratchWords r ins[1]!.length ≤ ww →
    (∀ tape, vmRunExact r (toBA ins[1]!) (r.nodes.size - 1) = some tape →
      vmScratchWords r ins[1]!.length + 3 * tape.length ≤ ww) →
    obs.rc = 0xFFFFFFFFFFFFFFFF#64 → decodeExact ty (toBA ins[1]!) = none)

/-- Arch-free `QbeCallSpec` proof for `bare_decode_tape` at any scratch length `workLen`. -/
public theorem bareDecodeTape_callSpec (workLen : Nat := 16384) :
    QbeCallSpec bareVmUnit "bare_decode_tape" (bareDecodeTapeAbi workLen)
      (bareDecodeTapeDom workLen) (bareDecodeTapePost workLen) := by
  refine ⟨bare_decode_tape_body, bare_fn_mem_flat bare_decode_tape (by simp [barevm_fns]),
    by simp [bareDecodeTapeAbi, NativeAbi.ofArgs, NativeAbi.scratchWellFormed,
      NativeAbi.outsWellFormed],
    fun _ h => h, ?_⟩
  intro ins hdom inBufs scrBufs hin hscr _ _ m hm
  obtain ⟨p0, b0, p1, b1, inRest, p2, b2, rfl, rfl, _, hb0, hb1, hb2Len,
    hfit0, hfit1, hfit2, hm'⟩ := bare_arena_2in_1scr (abi := bareDecodeTapeAbi workLen)
      rfl rfl hdom hin hscr hm
  dsimp only [bareVmUnit, bareDecodeTapeAbi, NativeAbi.ofArgs, nativeArgs, evalNativeArg,
    List.toList_toArray, List.getD]
  refine bare_decode_tape_wp bareVmEnv (bareVmEnv_has_self rfl) _ m _ _
    ⟨b0, b1, b2, arenaMem inRest, hm',
      bv64_toNat_len hfit0, bv64_toNat_len hfit1, bv64_toNat_len hfit2,
      hfit0, hfit1, hfit2, fun rc wb' m' hwb'Len hm1 h1 h0 => ?_⟩
  refine ⟨#[wb'], ArenaReadsOuts.singleton (bare_arena_load_out hwb'Len hb2Len hfit2 hm1), rfl,
    by simp [hwb'Len, hb2Len], ?_, ?_⟩
  · intro hne
    rw [← hb0, ← hb1]; simpa [hwb'Len, hb2Len] using h1 hne
  · intro r ty hdec hty hw; dsimp only; intro hn hsc hcap hrc
    rw [← hb0] at hdec; rw [← hb1] at hw hsc hcap ⊢; rw [← hb2Len] at hn hsc hcap
    exact h0 r ty hdec hty hw hn hsc hcap hrc

/-- Arch-free verified `NativeProc` for `bare_decode_tape`. -/
@[expose] public def bareDecodeTapeProc (workLen : Nat := 16384) : NativeProc where
  unit := bareVmUnit
  fn := "bare_decode_tape"
  abi := bareDecodeTapeAbi workLen
  dom := bareDecodeTapeDom workLen
  post := bareDecodeTapePost workLen
  spec := bareDecodeTape_callSpec workLen

set_option compiler.extract_closed false in
/-- C ABI for `bare_encode_tape(wire, wire_len, tape, tape_bytes, out, out_cap)` returning the
re-encoded wire bytes in `outs[0]`. -/
@[expose] public def bareEncodeTapeAbi (outCap : Nat := 16384) : NativeAbi :=
  NativeAbi.ofArgs #[.ptr 0, .len 0, .ptr 1, .len 1, .scratchPtr 0, .scratchLen 0]
    #[outCap] #[(0, outCap)]

/-- Decidable input domain for `bare_encode_tape`. -/
@[expose] public def bareEncodeTapeDom (outCap : Nat := 16384) : NativeDom :=
  nativeArenaDom (bareEncodeTapeAbi outCap) maxNativeArenaBytes

/-- Exact soundness & completeness postcondition for `bare_encode_tape`. -/
@[expose] public def bareEncodeTapePost (outCap : Nat := 16384) : NativePost := fun ins obs =>
  obs.outs.size = 1 ∧ obs.outs[0]!.length = outCap ∧
  (obs.rc ≠ 0xFFFFFFFFFFFFFFFF#64 →
    ∃ (nodes : List TapeNode) (enc : ByteArray),
      decodeTapeBytes (toBA ins[1]!) = some nodes ∧
      encodeTapeNodes (toBA ins[0]!) nodes = some enc ∧
      obs.rc.toNat = enc.size ∧ enc.size ≤ outCap ∧
      obs.outs[0]!.take enc.size = enc.data.toList) ∧
  (∀ (nodes : List TapeNode) (enc : ByteArray),
    decodeTapeBytes (toBA ins[1]!) = some nodes →
    encodeTapeNodes (toBA ins[0]!) nodes = some enc →
    enc.size ≤ outCap →
    obs.rc = BitVec.ofNat 64 enc.size ∧ obs.outs[0]!.take enc.size = enc.data.toList)

/-- Arch-free `QbeCallSpec` proof for `bare_encode_tape` at any output capacity `outCap`. -/
public theorem bareEncodeTape_callSpec (outCap : Nat := 16384) :
    QbeCallSpec bareVmUnit "bare_encode_tape" (bareEncodeTapeAbi outCap)
      (bareEncodeTapeDom outCap) (bareEncodeTapePost outCap) := by
  refine ⟨bare_encode_tape_body, bare_fn_mem_flat bare_encode_tape (by simp [barevm_fns]),
    by simp [bareEncodeTapeAbi, NativeAbi.ofArgs, NativeAbi.scratchWellFormed,
      NativeAbi.outsWellFormed],
    fun _ h => h, ?_⟩
  intro ins hdom inBufs scrBufs hin hscr _ _ m hm
  obtain ⟨p0, b0, p1, b1, inRest, p2, b2, rfl, rfl, _, hb0, hb1, hb2Len,
    hfit0, hfit1, hfit2, hm'⟩ := bare_arena_2in_1scr (abi := bareEncodeTapeAbi outCap)
      rfl rfl hdom hin hscr hm
  dsimp only [bareVmUnit, bareEncodeTapeAbi, NativeAbi.ofArgs, nativeArgs, evalNativeArg,
    List.toList_toArray, List.getD]
  refine bare_encode_tape_wp bareVmEnv (bareVmEnv_has_self rfl) (bareVmEnv_has_self rfl)
    (bareVmEnv_has_self rfl) (bareVmEnv_has_self rfl) (bareVmEnv_has_self rfl) _ m _ _
    ⟨b0, b1, b2, arenaMem inRest, hm',
      bv64_toNat_len hfit0, bv64_toNat_len hfit1, bv64_toNat_len hfit2,
      hfit0, hfit1, hfit2, fun rc obs' m' hobs'Len hm1 h1 h0 => ?_⟩
  refine ⟨#[obs'], ArenaReadsOuts.singleton (bare_arena_load_out hobs'Len hb2Len hfit2 hm1), rfl,
    by simp [hobs'Len, hb2Len], ?_, ?_⟩
  · intro hne
    rw [← hb0, ← hb1]; simpa [hobs'Len, hb2Len] using h1 hne
  · intro nodes enc hd he hle
    rw [← hb0] at he; rw [← hb1] at hd; rw [← hb2Len] at hle
    simpa using h0 nodes enc hd he hle

/-- Arch-free verified `NativeProc` for `bare_encode_tape`. -/
@[expose] public def bareEncodeTapeProc (outCap : Nat := 16384) : NativeProc where
  unit := bareVmUnit
  fn := "bare_encode_tape"
  abi := bareEncodeTapeAbi outCap
  dom := bareEncodeTapeDom outCap
  post := bareEncodeTapePost outCap
  spec := bareEncodeTape_callSpec outCap

/-! ## 4. Parametric Dual-Arch `Realization sem bareVmUnit` Lifts (`<= std3`) -/

/-- Closed `CodeImage.Spec` lift for `bare_validate_exact` on any `Realization sem bareVmUnit`. -/
public theorem bareVmReal_validateExact_spec {sem : NativeSem} (R : Realization sem bareVmUnit)
    (hfn : "bare_validate_exact" ∈ R.exports) (workLen : Nat := 16384) :
    R.image.Spec sem (bareValidateExactDom workLen) "bare_validate_exact"
      (bareValidateExactAbi workLen) (bareValidateExactPost workLen) :=
  R.lift hfn (bareValidateExact_callSpec workLen)

/-- Non-vacuity (`Realization.consistent`) for `bare_validate_exact`. -/
public theorem bareVmReal_validateExact_consistent {sem : NativeSem}
    (R : Realization sem bareVmUnit) (hfn : "bare_validate_exact" ∈ R.exports)
    (workLen : Nat := 16384) (hwork : workLen ≤ maxNativeArenaBytes) :
    ¬ QbeCallSpec bareVmUnit "bare_validate_exact" (bareValidateExactAbi workLen)
        (bareValidateExactDom workLen) (fun _ _ => False) :=
  R.consistent (P := bareValidateExactProc workLen) hfn (ins := #[[], []]) (by
    dsimp only [bareValidateExactProc]
    simp only [bareValidateExactDom, nativeArenaDom, NativeAbi.guardDom, Bool.and_eq_true,
      decide_eq_true_eq]
    exact ⟨by simp [NativeAbi.wellFormed, NativeAbi.outsWellFormed, bareValidateExactAbi,
      NativeAbi.ofArgs], by simp [bareValidateExactAbi, NativeAbi.ofArgs]; exact hwork⟩)

/-- Closed `CodeImage.Spec` lift for `bare_decode_tape` on any `Realization sem bareVmUnit`. -/
public theorem bareVmReal_decodeTape_spec {sem : NativeSem} (R : Realization sem bareVmUnit)
    (hfn : "bare_decode_tape" ∈ R.exports) (workLen : Nat := 16384) :
    R.image.Spec sem (bareDecodeTapeDom workLen) "bare_decode_tape"
      (bareDecodeTapeAbi workLen) (bareDecodeTapePost workLen) :=
  R.lift hfn (bareDecodeTape_callSpec workLen)

/-- Closed `CodeImage.Spec` lift for `bare_encode_tape` on any `Realization sem bareVmUnit`. -/
public theorem bareVmReal_encodeTape_spec {sem : NativeSem} (R : Realization sem bareVmUnit)
    (hfn : "bare_encode_tape" ∈ R.exports) (outCap : Nat := 16384) :
    R.image.Spec sem (bareEncodeTapeDom outCap) "bare_encode_tape"
      (bareEncodeTapeAbi outCap) (bareEncodeTapePost outCap) :=
  R.lift hfn (bareEncodeTape_callSpec outCap)

/-! ## 5. Strict `<= std3` Axiom Assertions (`#assert_std3`) -/

#assert_std3 barevm_module_acyclic
#assert_std3 barevm_module_ok
#assert_std3 bareVmFlatMod_eq
#assert_std3 bareVmFlatMod_ok
#assert_std3 bareVmUnit
#assert_std3 bareVmInterpReal
#assert_std3 bareValidateExact_callSpec
#assert_std3 bareValidateExactProc
#assert_std3 bareDecodeTape_callSpec
#assert_std3 bareDecodeTapeProc
#assert_std3 bareEncodeTape_callSpec
#assert_std3 bareEncodeTapeProc
#assert_std3 bareVmReal_validateExact_spec
#assert_std3 bareVmReal_validateExact_consistent
#assert_std3 bareVmReal_decodeTape_spec
#assert_std3 bareVmReal_encodeTape_spec

end LeanQbe.T.Frontend.Bare.Vm
