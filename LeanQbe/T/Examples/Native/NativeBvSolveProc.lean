/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.Interp
public import LeanQbe.T.Native.InterpCodec
public import LeanQbe.T.Native.ExecConfig
public import LeanQbe.T.Notation
public import LeanQbe.T.ModuleLink
public import LeanQbe.T.Det.OpDet
public import LeanQbe.T.Examples.Native.BvSolve
import LeanQbe.T.Det.InlineDet
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.Ops
import LeanQbe.T.FlatLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.WfLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Arch-Free Canonical 3-`ByteArray` Verified `bv_solve_bytes_buf` Procedure (`NativeBvSolveProc`)

Portable, ISA-free (`0` Amd64 / Arm64 / Build imports, `<= std3`) 6-argument Bucket-1A wrapper
around `BvSolve.bvSolveUnit` (`bv_solve_bytes`) matching the canonical 3-`ByteArray` zero-`.imm`
deterministic ABI `(prog_ptr, prog_len, cfg_ptr, cfg_len, work_ptr, work_cap) -> rc`:
- `bvSolveBufFn`: 6-line `tqbe` wrapper reading `fuel : u64` from an 8-byte little-endian `cfg`
  buffer (`ins[1]`, returning `0` if `cfg_len < 8`) and delegating directly to `bv_solve_bytes`.
- `bvSolveBufUnit`: verified `483`-function `QbeUnit` (`bvSolveUnit.mod.link bvSolveBufWrapMod`,
  `externs = []`, `exits = []`, `bvSolveBufUnit_opsDet : bvSolveBufUnit.mod.opsDet = true`,
  `ModuleNoStackAlloc`).
- `bvSolveBufAbi`, `bvSolveBufDom` (length-only `nativeArenaDom`), `bvSolveBufPost` (`bvSolvePost`),
  `bvSolveBuf_callSpec`, `bvSolveBufProc`: `0` `.imm` args, `2` input buffers + `1` scratch buffer,
  `outs = #[]`.
- `bvSolveBufInterpRealization` & `bvSolveBufInterpRealizationOfChunks`: `@[interp_realization]`
  for portable `.interpOnly` / fallback execution.
- `unsat_of_bv_solve_buf_sizedBytes`: `O(m log m)` UNSAT consumer bridge lifting `bvSolveBufPost`
  over `sizedInputs #[⟨4 * ws.length, n⟩, sbCfg]`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Native.NativeBvSolveProc

open Std Std.ExtHashMap Std.Tactic.BVDecide
open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Kissat.Proofs.Full
open LeanQbe.T.Examples.Kissat.Build.Inl.Full
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Src.Full
open LeanQbe.T.Examples.Bitblast.Spec.Driver
open LeanQbe.T.Examples.Bitblast.FidelityBridgeLemmas
open LeanQbe.T.Examples.Bitblast.FidelityPlanBridge
open LeanQbe.T.Examples.Native.BvSolve

/-! ## 1. Canonical 6-Arg 3-`ByteArray` QBE Wrapper (`bv_solve_bytes_buf`) -/

/-- Minimal 6-arg `tqbe` adapter reading `fuel : u64` from an 8-byte little-endian `cfg` buffer
(`cfg_ptr, cfg_len`) and invoking `bv_solve_bytes(prog_ptr, prog_len, work_ptr, work_cap, fuel)`
(`0` `.imm` args, `0` `.stackalloc`, `opsDet = true`). -/
@[expose] public def bvSolveBufFn : Fn :=
  tqbe $bv_solve_bytes_buf(%prog_ptr:l, %prog_len:l, %cfg_ptr:l, %cfg_len:l,
      %work_ptr:l, %work_cap:l) -> l {
    %csmall:b = cultl %cfg_len, 8
    jnz %csmall, { ret 0 }, {
      %fuel:l = load %cfg_ptr
      %res:l = call $bv_solve_bytes(%prog_ptr, %prog_len, %work_ptr, %work_cap, %fuel)
      ret %res
    }
  }

/-- Single-function wrapper module linking onto `bvSolveUnit.mod`. -/
@[expose] public def bvSolveBufWrapMod : Module where
  fns := [bvSolveBufFn]
  externs := [⟨"bv_solve_bytes", [i64, i64, i64, i64, i64], [i64]⟩]
  exits := []

/-- QBE-IR contract for `bv_solve_bytes_buf`. -/
@[expose] public def bvSolveBufSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (progPtr, progLen, cfgPtr, cfgLen, workPtr, workCap, ()) m Q _ =>
    ∃ (progBytes cfgBytes : List UInt8) (R : Mem 64 → Prop),
      progLen.toNat = progBytes.length ∧
      cfgLen.toNat = cfgBytes.length ∧
      cfgBytes.length ≤ 2 ^ 64 ∧
      (bytes progPtr progBytes ⋆ bytes cfgPtr cfgBytes ⋆ region workPtr workCap.toNat ⋆ R) m ∧
      ∀ (r : BitVec 64) (m' : Mem 64),
        (r = 20#64 → ∀ prog : BVLogicalExpr, BVProg.parse progBytes = some prog → prog.Unsat) →
        Q (r, ()) m'

/-- Contract environment for `bvSolveBufWrapMod`. -/
@[expose] public def bvSolveBufWrapEnv : Env
  | "bv_solve_bytes_buf", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64],
      [.bits 64] => bvSolveBufSpec
  | "bv_solve_bytes", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      bvSolveUnit.env "bv_solve_bytes" [i64, i64, i64, i64, i64] [i64]
  | _, _, _ => fun _ _ _ _ => False

private theorem bvSolveBufFn_wf : Fn.Wf bvSolveBufFn := by t_wf_reify
private theorem bvSolveBufWrapMod_acyclic : bvSolveBufWrapMod.checkAcyclic = true := by
  t_kernel_rfl

private theorem bvSolveBuf_wp (Γ : Env)
    (hCall : ∀ xs m Q X,
      bvSolveUnit.env "bv_solve_bytes" [i64, i64, i64, i64, i64] [i64] xs m Q X →
      Γ "bv_solve_bytes" [i64, i64, i64, i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, bvSolveBufSpec xs m Q X →
      Func.wp Γ bvSolveBufFn.body xs m Q X := by
  rintro ⟨progPtr, progLen, cfgPtr, cfgLen, workPtr, workCap, ⟨⟩⟩ m Q X
    ⟨progBytes, cfgBytes, R, hPLen, hCLen, hCBound, hm, hQ⟩
  simp only [Func.wp, bvSolveBufFn, wp_let_cmp_eq, wp_load, wp_jnz, wp_ret, vals_nil, vals_cons,
    Arg.val_var, Arg.val_imm, evalBits_ult_eq, liftCmp, cast_eq]
  refine ⟨fun _ => hQ 0#64 m (fun h => by cases h), fun hnotSmall => ?_⟩
  have h8le : 8 ≤ cfgBytes.length := by
    have : ¬ cfgLen.toNat < 8 := by simpa [BitVec.ult] using hnotSmall
    omega
  have hmCfg : (bytes cfgPtr cfgBytes ⋆ (bytes progPtr progBytes ⋆ region workPtr workCap.toNat ⋆
      R)) m := by
    have hassoc :
        (bytes progPtr progBytes ⋆ bytes cfgPtr cfgBytes ⋆ region workPtr workCap.toNat ⋆ R) =
        (bytes cfgPtr cfgBytes ⋆ (bytes progPtr progBytes ⋆ region workPtr workCap.toNat ⋆ R)) := by
      rw [sep_comm (bytes progPtr progBytes) (bytes cfgPtr cfgBytes),
        sep_assoc (bytes cfgPtr cfgBytes) (bytes progPtr progBytes),
        sep_assoc (bytes cfgPtr cfgBytes)]
    exact sep_cast hm hassoc
  have hload := loadVal_bytes_u64 (off := 0) (by omega : 0 + 8 ≤ cfgBytes.length) hCBound hmCfg
  rw [BitVec.add_zero] at hload
  generalize hfuelEq : (BitVec.ofNat 64 cfgBytes[0].toNat |||
    BitVec.ofNat 64 cfgBytes[0 + 1].toNat <<< 8 |||
    BitVec.ofNat 64 cfgBytes[0 + 2].toNat <<< 16 |||
    BitVec.ofNat 64 cfgBytes[0 + 3].toNat <<< 24 |||
    BitVec.ofNat 64 cfgBytes[0 + 4].toNat <<< 32 |||
    BitVec.ofNat 64 cfgBytes[0 + 5].toNat <<< 40 |||
    BitVec.ofNat 64 cfgBytes[0 + 6].toNat <<< 48 |||
    BitVec.ofNat 64 cfgBytes[0 + 7].toNat <<< 56) = fuel at hload
  refine ⟨fuel, hload, ?_⟩
  have hmCall :
      (bytes progPtr progBytes ⋆ region workPtr workCap.toNat ⋆ (bytes cfgPtr cfgBytes ⋆ R)) m := by
    have hassoc :
        (bytes progPtr progBytes ⋆ bytes cfgPtr cfgBytes ⋆ region workPtr workCap.toNat ⋆ R) =
        (bytes progPtr progBytes ⋆ region workPtr workCap.toNat ⋆ (bytes cfgPtr cfgBytes ⋆ R)) := by
      rw [sep_assoc (bytes progPtr progBytes) (bytes cfgPtr cfgBytes)
            (region workPtr workCap.toNat),
        sep_comm (bytes cfgPtr cfgBytes) (region workPtr workCap.toNat),
        ← sep_assoc (bytes progPtr progBytes) (region workPtr workCap.toNat)
            (bytes cfgPtr cfgBytes),
        sep_assoc (bytes progPtr progBytes ⋆ region workPtr workCap.toNat)
            (bytes cfgPtr cfgBytes) R]
    exact sep_cast hm hassoc
  have hInner := hCall (progPtr, progLen, workPtr, workCap, fuel, ()) m
    (fun (r, ()) m' => Q (r, ()) m') (fun _ _ _ _ => False)
    (bitblastLinked_bvSolveBytesSpec kissatUnsatPkg
      ⟨progBytes, bytes cfgPtr cfgBytes ⋆ R, hPLen, hmCall,
        fun r m' _ hunsat _ => hQ r m' hunsat⟩)
  dsimp only [wp, vals, Arg.val]
  exact ⟨_, fun _ _ _ _ => False, hInner, fun ⟨r, ⟨⟩⟩ m' hr => hr, fun _ _ _ _ hx => nomatch hx⟩

/-- Closed `ModuleOk` for the 1-function wrapper module `bvSolveBufWrapMod`. -/
public theorem bvSolveBufWrap_moduleOk : ModuleOk bvSolveBufWrapEnv bvSolveBufWrapMod :=
  Module.moduleOk_of_checkAcyclic bvSolveBufWrapMod_acyclic
    (fun _ h => by
      simp only [bvSolveBufWrapMod, List.mem_singleton] at h; subst h; exact bvSolveBufFn_wf)
    (fun _ h xs m Q X hc => by
      simp only [bvSolveBufWrapMod, List.mem_singleton] at h; subst h
      exact bvSolveBuf_wp bvSolveBufWrapEnv (fun _ _ _ _ h => h) xs m Q X hc)

private theorem bvSolveBufWrap_disjoint :
    ∀ s ∈ bvSolveBufWrapMod.fns.map Fn.name, s ∉ bvSolveUnit.mod.names := by
  have hbool : (bvSolveBufWrapMod.fns.map Fn.name).all
      (fun s => !bvSolveUnit.mod.names.elem s) = true := by t_kernel_rfl
  intro s hs hmem
  have hall := List.all_eq_true.mp hbool s hs
  rw [List.elem_eq_true_of_mem hmem] at hall
  cases hall

private theorem bvSolveBufWrap_extern_sub :
    ∀ s ∈ bvSolveBufWrapMod.externs.map Extern.sig, s ∈ bvSolveUnit.mod.sigs := by
  intro s hs
  rcases List.mem_singleton.mp hs with rfl
  exact List.mem_append_left _ (List.mem_map_of_mem
    (bvSolveBytesFn_mem_planLinked kissatUnsatPkg fullPlan))

/-! ## 2. Closed Linked `QbeUnit`, Determinism (`opsDet = true`), & `InterpRealization` -/

/-- Closed `483`-fn linked module (`bvSolveUnit.mod` + `bv_solve_bytes_buf`). -/
@[expose] public def bvSolveBufMod : Module := bvSolveUnit.mod.link bvSolveBufWrapMod

/-- Closed linked contract environment for `bvSolveBufMod`. -/
@[expose] public def bvSolveBufEnv : Env :=
  Env.linkUnion bvSolveUnit.mod bvSolveUnit.env bvSolveBufWrapMod bvSolveBufWrapEnv

/-- Closed `ModuleOk` certificate for `bvSolveBufMod` (`483` fns, `0` externs, `0` exits). -/
public theorem bvSolveBufMod_ok : ModuleOk bvSolveBufEnv bvSolveBufMod :=
  ModuleOk.link bvSolveUnit.modOk bvSolveBufWrap_moduleOk rfl rfl
    bvSolveBufWrap_disjoint bvSolveBufWrap_extern_sub
    (fun e he _ _ _ _ h => by rcases List.mem_singleton.mp he with rfl; exact h)

/-- Verified `QbeUnit` for closed 3-`ByteArray` `bv_solve_bytes_buf` (`483` fns, `0` externs,
`0` exits, `opsDet = true`). -/
@[expose] public def bvSolveBufUnit : QbeUnit := ⟨bvSolveBufMod, bvSolveBufEnv, bvSolveBufMod_ok⟩

/-- `bvSolveBufUnit` has zero externs. -/
public theorem bvSolveBufUnit_externs : bvSolveBufUnit.mod.externs = [] := rfl

/-- `bvSolveBufUnit` has zero abnormal exits. -/
public theorem bvSolveBufUnit_exits : bvSolveBufUnit.mod.exits = [] := rfl

/-- Exact function count (`483` = `418` plan-inlined Kissat + `64` Bitblast + `1` wrapper). -/
public theorem bvSolveBufUnit_fns_length : bvSolveBufUnit.mod.fns.length = 483 := by
  have hK : (kissatUnsatPkg.mod.inlinePlan fullPlan).fns.length = 418 := by
    change (kissatModule.inlinePlan fullPlan).fns.length = 418
    rw [inlFns_eq]
    t_kernel_rfl
  have hB : bitblastModule.fns.length = 64 := rfl
  simp only [bvSolveBufUnit, bvSolveBufMod, Module.link, bvSolveUnit, bitblastPlanLinkedModOfPkg,
    bvSolveBufWrapMod, List.length_append, List.length_singleton, hK, hB]

/-- Strict QBE determinism (`opsDet = true`: zero `.stackalloc`, zero nondeterministic ops,
`externs = []`, `exits = []`) for `Qbe3Wp` singleton-postcondition `Func.wp` derivation. -/
public theorem bvSolveBufUnit_opsDet : bvSolveBufUnit.mod.opsDet = true := by
  have hKwf : ∀ fn ∈ kissatUnsatPkg.mod.fns, fn.Wf := fun fn hfn =>
    kissatUnsatPkg.moduleOk.wf_mem hfn
  have hKDet : kissatUnsatPkg.mod.opsDet = true :=
    Module.opsDet_of_exprOpsDet hKwf (by t_kernel_rfl)
  have hKPlan : (kissatUnsatPkg.mod.inlinePlan fullPlan).opsDet = true :=
    Module.inlinePlan_opsDet fullPlan hKwf hKDet
  have hBb : bitblastModule.opsDet = true :=
    Module.opsDet_of_exprOpsDet
      (fun fn hfn => bvSolveUnit.modOk.wf_mem (List.mem_append_right _ hfn)) (by t_kernel_rfl)
  have hWrap : bvSolveBufWrapMod.opsDet = true :=
    Module.opsDet_of_exprOpsDet (fun fn hfn => bvSolveBufWrap_moduleOk.wf_mem hfn) (by t_kernel_rfl)
  simp only [bvSolveBufUnit, bvSolveBufMod, Module.link, bvSolveUnit, bitblastPlanLinkedModOfPkg,
    Module.opsDet, List.all_append, Bool.and_eq_true] at hKPlan hBb hWrap ⊢
  exact ⟨⟨hKPlan, hBb⟩, hWrap⟩

/-- `bvSolveBufMod` contains no `Expr.stackalloc` nodes (`<= std3`). -/
public instance : ModuleNoStackAlloc bvSolveBufMod :=
  ModuleNoStackAlloc.of_opsDet bvSolveBufUnit_opsDet

/-- `bvSolveBufUnit.mod` contains no `Expr.stackalloc` nodes (`<= std3`). -/
public instance : ModuleNoStackAlloc bvSolveBufUnit.mod :=
  ModuleNoStackAlloc.of_opsDet bvSolveBufUnit_opsDet

/-- Certified interpreter realization of `bvSolveBufUnit` (`0` externs, `<= std3`), registered for
automatic `runExec` discovery via `@[interp_realization]`. -/
@[expose, interp_realization] public def bvSolveBufInterpRealization :
    InterpRealization bvSolveBufUnit :=
  InterpRealization.ofUnit bvSolveBufUnit bvSolveBufUnit_externs

/-- Sharded `InterpRealization.ofFnChunks` constructor for pre-materialized `bvSolveBufUnit`
slices. -/
@[expose] public def bvSolveBufInterpRealizationOfChunks (flatNat : Nat)
    (chunks : List (List Fn × ByteChunk))
    (hpart : (chunks.map Prod.fst).flatten = bvSolveBufUnit.mod.fns)
    (hslices : ∀ p ∈ chunks, encodeFnSliceChunk p.1 = p.2)
    (hflat : flatNat = combineFnSliceChunks bvSolveBufUnit.mod.fns.length (chunks.map Prod.snd)) :
    InterpRealization bvSolveBufUnit :=
  InterpRealization.ofFnChunks bvSolveBufUnit flatNat bvSolveBufUnit_externs chunks hpart hslices
    hflat

/-! ## 3. Canonical Bucket-1A ABI, Domain, Postcondition, & `NativeProc` -/

/-- Canonical 6-arg 3-`ByteArray` C ABI (`0` `.imm` args, `outs = #[]`) for
`bv_solve_bytes_buf(prog_ptr, prog_len, cfg_ptr, cfg_len, work_ptr, work_cap)`. -/
@[expose] public def bvSolveBufAbi (workCap : Nat := 262144) : NativeAbi :=
  NativeAbi.ofArgs
    #[.ptr 0, .len 0, .ptr 1, .len 1, .scratchPtr 0, .scratchLen 0]
    #[workCap]

/-- Length-only decidable input domain (`nativeArenaDom`, kernel-fast in `runExec`). -/
@[expose] public def bvSolveBufDom (workCap : Nat := 262144) : NativeDom :=
  nativeArenaDom (bvSolveBufAbi workCap) maxNativeArenaBytes

/-- Soundness postcondition: `rc = 20` certifies `ins[0]` parses as a `BVP1` UNSAT formula. -/
public abbrev bvSolveBufPost : NativePost := bvSolvePost

/-- Arch-free `QbeCallSpec` proof for `bv_solve_bytes_buf` at any scratch capacity `workCap`. -/
public theorem bvSolveBuf_callSpec (workCap : Nat := 262144) :
    QbeCallSpec bvSolveBufUnit "bv_solve_bytes_buf" (bvSolveBufAbi workCap)
      (bvSolveBufDom workCap) bvSolveBufPost := by
  have hmemFn : bvSolveBufFn ∈ bvSolveBufUnit.mod.fns := by
    change bvSolveBufFn ∈ bvSolveUnit.mod.fns ++ [bvSolveBufFn]
    exact List.mem_append_right _ List.mem_cons_self
  refine ⟨bvSolveBufFn.body, hmemFn, rfl, fun _ h => h, ?_⟩
  intro ins hdom inBufs scrBufs hin hscr hnwi hnws m hm
  have hdom' : (bvSolveBufAbi workCap).guardDom (fun ins =>
      decide ((ins.toList.map List.length).sum + (bvSolveBufAbi workCap).scratch.toList.sum ≤
        maxNativeArenaBytes)) ins = true := hdom
  have hwfAbi : (bvSolveBufAbi workCap).wellFormed ins.size = true :=
    NativeAbi.wellFormed_of_guardDom hdom'
  have hinsLen : 2 ≤ ins.size := by
    simp only [NativeAbi.wellFormed, bvSolveBufAbi, NativeAbi.ofArgs, List.toList_toArray,
      List.size_toArray, List.all_cons, List.all_nil, Bool.and_eq_true, Bool.and_true,
      decide_eq_true_eq] at hwfAbi
    omega
  rcases hin with ⟨hinLen, hinEq⟩
  rcases hscr with ⟨hscrLen, _⟩
  have hinLen2 : 2 ≤ inBufs.length := by omega
  have hscrLen1 : scrBufs.length = 1 := by
    change scrBufs.length = #[workCap].size at hscrLen; exact hscrLen
  rcases inBufs with _ | ⟨⟨p0, b0⟩, _ | ⟨⟨p1, b1⟩, inRest⟩⟩
  · cases hinLen2
  · cases hinLen2; contradiction
  · rcases scrBufs with _ | ⟨⟨p2, b2⟩, scrRest⟩
    · cases hscrLen1
    · rcases scrRest with _ | ⟨_, _⟩
      · have hnw0 : p0.toNat + b0.length < 2 ^ 64 := hnwi (p0, b0) List.mem_cons_self
        have hnw1 : p1.toNat + b1.length < 2 ^ 64 :=
          hnwi (p1, b1) (List.mem_cons_of_mem _ List.mem_cons_self)
        have hnw2 : p2.toNat + b2.length < 2 ^ 64 := hnws (p2, b2) List.mem_cons_self
        have hplen : (BitVec.ofNat 64 b0.length).toNat = b0.length := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hclen : (BitVec.ofNat 64 b1.length).toNat = b1.length := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hwlen : (BitVec.ofNat 64 b2.length).toNat = b2.length := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hm' :
            (bytes p0 b0 ⋆ bytes p1 b1 ⋆ region p2 (BitVec.ofNat 64 b2.length).toNat ⋆
              arenaMem inRest) m := by
          dsimp only [arenaMem] at hm; rw [Std.ExtHashMap.sep_emp] at hm
          have hreg :
              ((Eq (b0.At p0) ⋆ (Eq (b1.At p1) ⋆ arenaMem inRest)) ⋆ region p2 b2.length) m :=
            sep_mono_r (fun _ hf => ⟨b2, rfl, hf.symm⟩) hm
          have hassoc :
              ((Eq (b0.At p0) ⋆ (Eq (b1.At p1) ⋆ arenaMem inRest)) ⋆ region p2 b2.length) =
              (bytes p0 b0 ⋆ bytes p1 b1 ⋆ region p2 b2.length ⋆ arenaMem inRest) := by
            rw [sep_assoc (Eq (b0.At p0)), sep_assoc (Eq (b1.At p1)),
              sep_comm (arenaMem inRest) (region p2 b2.length)]
            simp only [bytes, sep_assoc]
          rw [hwlen]; exact sep_cast hreg hassoc
        obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hmemFn
        have hSig : bvSolveBufFn.sig ∈ bvSolveBufWrapMod.fns.map Fn.sig := List.mem_cons_self
        exact (bvSolveBufUnit.modOk.fnsOk pre bvSolveBufFn post hsplit).2.2 _ m _ _
          (Env.linkUnion_inr hSig
            ⟨b0, b1, arenaMem inRest, hplen, hclen, by omega, hm', fun r m' hunsat =>
              ⟨#[], ArenaReadsOuts.empty, fun h20 hpos => by
                have hb0 : b0 = ins[0] := hinEq 0 hpos
                rw [← hb0]; exact hunsat h20⟩⟩)
      · simp only [List.length_cons] at hscrLen1; omega

/-- Arch-free Bucket-1A 3-`ByteArray` `NativeProc` for `bv_solve_bytes_buf` (`0` `.imm` args,
`opsDet = true`). -/
@[expose] public def bvSolveBufProc (workCap : Nat := 262144) : NativeProc where
  unit := bvSolveBufUnit
  fn := "bv_solve_bytes_buf"
  abi := bvSolveBufAbi workCap
  dom := bvSolveBufDom workCap
  post := bvSolveBufPost
  spec := bvSolveBuf_callSpec workCap

/-- `(bvSolveBufProc workCap).unit.mod` contains no `Expr.stackalloc` nodes (`<= std3`). -/
public instance (workCap : Nat) : ModuleNoStackAlloc (bvSolveBufProc workCap).unit.mod :=
  ModuleNoStackAlloc.of_opsDet bvSolveBufUnit_opsDet

/-- Domain validity helper for `(progBs, cfgBs)` pairs fitting inside `maxNativeArenaBytes`. -/
public theorem bvSolveBufDom_of_len_le {w : Nat} {progBs cfgBs : List UInt8}
    (hle : progBs.length + cfgBs.length + w ≤ maxNativeArenaBytes) :
    bvSolveBufDom w #[progBs, cfgBs] = true := by
  simp only [bvSolveBufDom, nativeArenaDom, NativeAbi.guardDom, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨?_, ?_⟩
  · simp only [NativeAbi.wellFormed, NativeAbi.outsWellFormed, bvSolveBufAbi, NativeAbi.ofArgs,
      List.toList_toArray, List.size_toArray, List.all_cons, List.all_nil,
      List.length_cons, List.length_nil, Bool.and_eq_true, decide_eq_true_eq]
    decide
  · simp only [bvSolveBufAbi, NativeAbi.ofArgs, List.toList_toArray, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    omega

/-- Top-level `O(m log m)` UNSAT consumer bridge lifting `bvSolveBufPost` on a 2-input
`sizedInputs #[⟨4 * ws.length, n⟩, sbCfg]` pair via `unsat_of_bv_solve_sizedBytes`. -/
public theorem unsat_of_bv_solve_buf_sizedBytes
    (ws : List Nat) (e : BVLogicalExpr) (n : Nat) (sbCfg : SizedBytes)
    (obsPost : bvSolveBufPost
      (sizedInputs #[⟨4 * ws.length, n⟩, sbCfg]) ⟨20#64, sizedOutputs #[]⟩)
    (hparse : BVProg.parseWords ws = some e)
    (hnat : bvWordsEncodeSplit ws = n) :
    e.Unsat := by
  have hsingle : bvSolvePost (sizedInputs #[⟨4 * ws.length, n⟩]) ⟨20#64, sizedOutputs #[]⟩ := by
    intro h20 hpos prog hp
    have hpos2 : 0 < (sizedInputs #[⟨4 * ws.length, n⟩, sbCfg]).size := by simp [sizedInputs]
    have h0 : (sizedInputs #[⟨4 * ws.length, n⟩, sbCfg])[0]'hpos2 =
        (sizedInputs #[⟨4 * ws.length, n⟩])[0]'hpos := by
      simp [sizedInputs]
    exact obsPost h20 hpos2 prog (by rw [h0]; exact hp)
  exact unsat_of_bv_solve_sizedBytes ws e n hsingle hparse hnat

private theorem bvSolveBuf_std3_bundle : True :=
  let _ := @bvSolveBufProc
  let _ := @bvSolveBufUnit_opsDet
  let _ := @bvSolveBufInterpRealization
  let _ := @unsat_of_bv_solve_buf_sizedBytes
  trivial

#assert_std3 bvSolveBuf_std3_bundle

end LeanQbe.T.Examples.Native.NativeBvSolveProc
