/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.SmtLib2.Sort
public import LeanQbe.T.Examples.Cpc.SmtLib2.Model
public import LeanQbe.T.Examples.Cpc.Wire.Format
public import LeanQbe.T.Examples.Cpc.Wire.Opcodes
public import LeanQbe.T.Examples.Cpc.Wire.Decode
public import LeanQbe.T.Examples.Cpc.Wire.Wf
public import LeanQbe.T.Examples.Cpc.Dag.View
public import LeanQbe.T.Examples.Cpc.Dag.Typing
public import LeanQbe.T.Examples.Cpc.Dag.Eval
public import LeanQbe.T.Examples.Cpc.Dag.Sound
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.Header
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.HeaderLemmas
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.Validate
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Core
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Inv
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.SpecMeta
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.Base
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.Framing
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.SortSym
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.NodeLit
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.NodeSym
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.NodeOpsCoreInt
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.NodeOpsBvTable
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.WorkCarve
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.OneStep
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.Steps
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.Top
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.Interp
public import LeanQbe.T.Native.InterpCodec
public import LeanQbe.T.Native.ExecConfig
public import LeanQbe.T.FastInterp.Entry
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# `Cpc.Proofs.Validate.Cert`: `ModuleOk`, `QbeUnit`, `NativeProc`s, `FastInterp`, & `#assert_std3`

Arch-free (`0` `Amd64`/`Arm64` imports, `<= std3`) verified certificate interface for the
42-function CPC Pass-1 DAG validator and arena carve-up module (`cpcValidateMod`):

1. **`cpcValidateEnv` & `cpcValidateModule_ok`**: canonical 42-row `ModuleOk` assembly via
   `ModuleOk.ofCanonicalSigs` + closed `cpcValidateUnit : QbeUnit` + `@[interp_realization]`
   `cpcValidateInterpReal`.
2. **Three verified `NativeProc` entrypoints (`outs = #[]`, zero output copy)**:
   - `cpcValidateProbProc`: `cpc_validate_prob(in0_ptr, in0_len)` (`0` scratch)
   - `cpcValidateCertProc`: `cpc_validate_cert(in0_ptr, in0_len, cert_ptr, cert_len)` (`0` scratch)
   - `cpcValidateDagProc (workLen)`: `cpc_validate_dag(..., work_ptr, work_len)` (`workLen` scratch)
3. **`InterpVM` (`FlatModule`) & `FastInterp` (`Verified6.slotAlloc.fuse.pack64`)**:
   `cpcValidateFlatMod`, `cpcValidateProbInterpBA`, `cpcValidateCertInterpBA`,
   `cpcValidateDagInterpBA`, `cpcValidateVerified6`, and end-to-end `Dag.Sound` semantic typing
   theorems (`cpcValidateDag_post_evalSound`, `cpcValidate_fastinterp_sound`).
4. **Compile-time `#assert_std3` kernel axiom audits** across all headline theorems.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes
open LeanQbe.T.Native LeanQbe.T.FastInterp
open LeanQbe.T.Examples.Cpc.SmtLib2 LeanQbe.T.Examples.Cpc.Wire LeanQbe.T.Examples.Cpc.Dag
open LeanQbe.T.Examples.Cpc.CheckCore.Src LeanQbe.T.Examples.Cpc.CheckCore.Src.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Spec LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs
open scoped LeanQbe.T.FC

/-! ## 1. Canonical 42-Function `ModuleOk`, `QbeUnit`, & `@[interp_realization]` -/

/-- Canonical 42-entry specification environment for `cpcValidateMod`. -/
@[expose] public def cpcValidateEnv : Env :=
  Env.ofTable specs

private theorem allFns_of_forall {P : Fn → Prop} :
    ∀ {fs : List Fn}, (∀ f ∈ fs, P f) → AllFns P fs
  | [], _ => trivial
  | f :: _fs, h =>
    ⟨h f List.mem_cons_self, allFns_of_forall fun g hg => h g (List.mem_cons_of_mem f hg)⟩

/-- All 42 functions of `cpcValidateMod` satisfy `specs` under any `Γ.Sat specs`. -/
public theorem cpcValidate_tableImpl (Γ : Env) (h : Γ.Sat specs) :
    TableImpl Γ cpcValidateMod.fns specs :=
  ⟨SpecEntry.Impl.of (cpc_rd_u8_wp Γ),
   SpecEntry.Impl.of (cpc_rd_u32_wp Γ),
   SpecEntry.Impl.of (cpc_rd_u64_wp Γ),
   SpecEntry.Impl.of (cpc_clear_facts_wp Γ),
   SpecEntry.Impl.of (cpc_zero_u32_wp Γ),
   SpecEntry.Impl.of (cpc_check_zero_bytes_wp Γ (has_cpc_rd_u8 h)),
   SpecEntry.Impl.of (cpc_prob_hdr_ok_wp Γ (has_cpc_rd_u32 h)),
   SpecEntry.Impl.of (cpc_check_step_framing_wp Γ),
   SpecEntry.Impl.of (cpc_cert_hdr_ok_wp Γ (has_cpc_rd_u32 h)
     (has_cpc_check_zero_bytes h) (has_cpc_check_step_framing h)),
   SpecEntry.Impl.of (cpc_check_one_sort_wp Γ),
   SpecEntry.Impl.of (cpc_check_sort_table_wp Γ (has_cpc_check_one_sort h)),
   SpecEntry.Impl.of (cpc_sort_pack_wp Γ),
   SpecEntry.Impl.of (cpc_check_pool_lt_wp Γ (has_cpc_rd_u32 h)),
   SpecEntry.Impl.of (cpc_check_one_sym_wp Γ (has_cpc_check_pool_lt h)),
   SpecEntry.Impl.of (cpc_check_sym_table_wp Γ (has_cpc_check_one_sym h)),
   SpecEntry.Impl.of (cpc_node_addr_wp Γ),
   SpecEntry.Impl.of (cpc_node_spack_wp Γ (has_cpc_node_addr h) (has_cpc_sort_pack h)),
   SpecEntry.Impl.of (cpc_node_nat_lit_wp Γ (has_cpc_node_addr h) (has_cpc_rd_u64 h)),
   SpecEntry.Impl.of (cpc_local_pool_base_wp Γ),
   SpecEntry.Impl.of (cpc_op_child_at_wp Γ (has_cpc_rd_u32 h)),
   SpecEntry.Impl.of (cpc_check_node_lit_wp Γ (has_cpc_rd_u64 h)),
   SpecEntry.Impl.of (cpc_check_sym_app_args_wp Γ (has_cpc_rd_u32 h)
     (has_cpc_node_spack h) (has_cpc_sort_pack h)),
   SpecEntry.Impl.of (cpc_check_node_sym_wp Γ (has_cpc_node_addr h)
     (has_cpc_sort_pack h) (has_cpc_local_pool_base h) (has_cpc_rd_u32 h)
     (has_cpc_check_pool_lt h) (has_cpc_check_sym_app_args h)),
   SpecEntry.Impl.of (cpc_all_children_spack_wp Γ (has_cpc_node_addr h)
     (has_cpc_local_pool_base h) (has_cpc_op_child_at h) (has_cpc_node_spack h)),
   SpecEntry.Impl.of (cpc_sum_bv_children_wp Γ (has_cpc_node_addr h)
     (has_cpc_local_pool_base h) (has_cpc_op_child_at h) (has_cpc_node_spack h)),
   SpecEntry.Impl.of (cpc_check_op_core_wp Γ (has_cpc_node_addr h)
     (has_cpc_local_pool_base h) (has_cpc_op_child_at h)
     (has_cpc_node_spack h) (has_cpc_all_children_spack h)),
   SpecEntry.Impl.of (cpc_check_op_int_wp Γ (has_cpc_node_addr h)
     (has_cpc_node_spack h) (has_cpc_all_children_spack h)),
   SpecEntry.Impl.of (cpc_check_op_bv_simple_wp Γ (has_cpc_node_addr h)
     (has_cpc_local_pool_base h) (has_cpc_op_child_at h) (has_cpc_node_spack h)
     (has_cpc_all_children_spack h) (has_cpc_sum_bv_children h)),
   SpecEntry.Impl.of (cpc_check_op_bv_idx_wp Γ (has_cpc_node_addr h)
     (has_cpc_local_pool_base h) (has_cpc_op_child_at h)
     (has_cpc_node_spack h) (has_cpc_node_nat_lit h)),
   SpecEntry.Impl.of (cpc_check_one_node_wp Γ (has_cpc_node_addr h)
     (has_cpc_check_node_sym h) (has_cpc_sort_pack h) (has_cpc_local_pool_base h)
     (has_cpc_check_node_lit h) (has_cpc_check_pool_lt h) (has_cpc_check_op_core h)
     (has_cpc_check_op_int h) (has_cpc_check_op_bv_idx h) (has_cpc_check_op_bv_simple h)),
   SpecEntry.Impl.of (cpc_check_node_table_wp Γ (has_cpc_check_one_node h)),
   SpecEntry.Impl.of (cpc_check_bool_ids_wp Γ (has_cpc_rd_u32 h) (has_cpc_node_spack h)),
   SpecEntry.Impl.of (cpc_validate_prob_wp Γ (has_cpc_prob_hdr_ok h)
     (has_cpc_check_sort_table h) (has_cpc_check_sym_table h)
     (has_cpc_check_node_table h) (has_cpc_check_bool_ids h)),
   SpecEntry.Impl.of (cpc_validate_cert_core_wp Γ (has_cpc_cert_hdr_ok h)
     (has_cpc_check_sort_table h) (has_cpc_check_sym_table h) (has_cpc_check_node_table h)),
   SpecEntry.Impl.of (cpc_validate_cert_wp Γ (has_cpc_validate_prob h)
     (has_cpc_validate_cert_core h)),
   SpecEntry.Impl.of (cpc_valid_step_opc_wp Γ),
   SpecEntry.Impl.of (cpc_is_implies_node_wp Γ (has_cpc_node_addr h)),
   SpecEntry.Impl.of (cpc_check_step_prems_wp Γ (has_cpc_rd_u32 h)),
   SpecEntry.Impl.of (cpc_validate_one_step_wp Γ (has_cpc_valid_step_opc h)
     (has_cpc_node_spack h) (has_cpc_check_step_prems h) (has_cpc_rd_u32 h)
     (has_cpc_is_implies_node h) (has_cpc_clear_facts h)),
   SpecEntry.Impl.of (cpc_carve_work_wp Γ (has_cpc_clear_facts h) (has_cpc_zero_u32 h)),
   SpecEntry.Impl.of (cpc_validate_steps_wp Γ (has_cpc_validate_one_step h)
     (has_cpc_clear_facts h)),
   SpecEntry.Impl.of (cpc_validate_dag_wp Γ (has_cpc_validate_prob h)
     (has_cpc_validate_cert_core h) (has_cpc_carve_work h) (has_cpc_validate_steps h)),
   trivial⟩

/-- Whole-module FrameCalc soundness of `cpcValidateMod` (`<= std3`). -/
public theorem cpcValidateModule_ok : ModuleOk cpcValidateEnv cpcValidateMod :=
  ModuleOk.ofCanonicalSigs cpcValidateMod_checkAcyclic
    (allFns_of_forall cpcValidateMod_wf) specs_sigs cpcValidate_tableImpl

/-- Closed verified `QbeUnit` for the CPC Pass-1 validator & arena carve-up. -/
@[expose] public def cpcValidateUnit : QbeUnit :=
  ⟨cpcValidateMod, cpcValidateEnv, cpcValidateModule_ok⟩

/-- Certified interpreter realization of `cpcValidateUnit` (`@[interp_realization]`). -/
@[expose, interp_realization] public def cpcValidateInterpReal :
    InterpRealization cpcValidateUnit :=
  InterpRealization.ofUnit cpcValidateUnit cpcValidateMod_externs

public theorem cpc_validate_prob_mem : cpc_validate_prob ∈ cpcValidateMod.fns :=
  cpc_list_mem_of_getElem? (i := 32) rfl

public theorem cpc_validate_cert_mem : cpc_validate_cert ∈ cpcValidateMod.fns :=
  cpc_list_mem_of_getElem? (i := 34) rfl

public theorem cpc_validate_dag_mem : cpc_validate_dag ∈ cpcValidateMod.fns :=
  cpc_list_mem_of_getElem? (i := 41) rfl

/-! ## 2. Verified `NativeProc`s for `cpc_validate_prob`, `cpc_validate_cert`, `cpc_validate_dag` -/

private theorem len0_le_sum {xs : List (List UInt8)} (h : 0 < xs.length) :
    xs[0].length ≤ (xs.map List.length).sum := by
  rcases xs with _ | ⟨_, _⟩
  · cases h
  · exact Nat.le_add_right _ _

private theorem len01_le_sum {xs : List (List UInt8)} (h : 1 < xs.length) :
    xs[0].length + xs[1].length ≤ (xs.map List.length).sum := by
  rcases xs with _ | ⟨x0, _ | ⟨x1, rest⟩⟩
  · cases h
  · cases Nat.lt_of_succ_lt_succ h
  · change x0.length + x1.length ≤ x0.length + (x1.length + (rest.map List.length).sum)
    rw [← Nat.add_assoc]; exact Nat.le_add_right _ _

private theorem lt64_of_le40 {n : Nat} (h : n ≤ 2 ^ 40) : n < 2 ^ 64 :=
  Nat.lt_of_le_of_lt h (by decide)

private theorem lt64_of_lt60 {n : Nat} (h : n < 2 ^ 60) : n < 2 ^ 64 :=
  Nat.lt_trans h (by decide)

private theorem guardDom_elim {abi : NativeAbi} {ins : NativeInputs}
    (h : nativeArenaDom abi maxNativeArenaBytes ins = true) :
    abi.wellFormed ins.size = true ∧
    (ins.toList.map List.length).sum + abi.scratch.toList.sum ≤ 2 ^ 40 :=
  ⟨NativeAbi.wellFormed_of_guardDom h, of_decide_eq_true (NativeAbi.extra_of_guardDom h)⟩

private theorem unpack_in2 {ins : NativeInputs} {inBufs : List (BitVec 64 × List UInt8)}
    (h1 : 1 < ins.size) (hsum : (ins.toList.map List.length).sum ≤ 2 ^ 40)
    (hin : ArenaMatchesInputs inBufs ins) :
    ∃ p0 b0 p1 b1 inRest,
      inBufs = (p0, b0) :: (p1, b1) :: inRest ∧ b0 = ins[0]'(Nat.lt_trans Nat.zero_lt_one h1) ∧
      b1 = ins[1] ∧ b0.length < 2 ^ 64 ∧ b1.length < 2 ^ 64 := by
  rcases hin with ⟨hinLen, hinEq⟩
  rcases inBufs with _ | ⟨⟨p0, b0⟩, _ | ⟨⟨p1, b1⟩, inRest⟩⟩
  · cases hinLen ▸ h1
  · cases Nat.lt_of_succ_lt_succ (hinLen ▸ h1)
  · have hb0 : b0 = ins[0]'(Nat.lt_trans Nat.zero_lt_one h1) :=
      hinEq 0 (Nat.lt_trans Nat.zero_lt_one h1)
    have hb1 : b1 = ins[1] := hinEq 1 h1
    have hpair := Nat.le_trans (len01_le_sum (xs := ins.toList) (Array.length_toList ▸ h1)) hsum
    have h0le : b0.length ≤ 2 ^ 40 := hb0 ▸ Nat.le_trans (Nat.le_add_right _ _) hpair
    have h1le : b1.length ≤ 2 ^ 40 := hb1 ▸ Nat.le_trans (Nat.le_add_left _ _) hpair
    exact ⟨p0, b0, p1, b1, inRest, rfl, hb0, hb1, lt64_of_le40 h0le, lt64_of_le40 h1le⟩

private theorem arena_2in_1scr_reg {p0 p1 p2 : BitVec 64} {b0 b1 b2 : List UInt8}
    {inRest : List (BitVec 64 × List UInt8)} {w : Nat} {m : Mem 64}
    (hb2 : b2.length = w)
    (hm : (arenaMem ((p0, b0) :: (p1, b1) :: inRest) ⋆ arenaMem [(p2, b2)]) m) :
    (bytes p0 b0 ⋆ bytes p1 b1 ⋆ region p2 w ⋆ arenaMem inRest) m := by
  dsimp only [arenaMem] at hm; dsimp only [bytes]
  rw [sep_emp, ← sep_assoc (Eq (b0.At p0)), sep_assoc, sep_comm (arenaMem inRest),
    ← sep_assoc] at hm
  exact sep_mono (fun _ => sep_mono_r fun _ h => hb2 ▸ bytes_to_region h) hm

/-- 2-arg C ABI `(in0_ptr, in0_len)` for `cpc_validate_prob` (`0` scratch, `outs = #[]`). -/
@[expose] public def cpcValidateProbAbi : NativeAbi :=
  NativeAbi.ofArgs #[.ptr 0, .len 0] #[]

@[expose] public def cpcValidateProbDom : NativeDom :=
  nativeArenaDom cpcValidateProbAbi maxNativeArenaBytes

@[expose] public def cpcValidateProbPost : NativePost := fun ins obs =>
  (obs.rc = 0#64 ∨ obs.rc = 1#64) ∧
  (obs.rc = 1#64 →
    ∃ (_ : 0 < ins.size) (p : Prob) (rom : List UInt8),
      splitIn0 ins[0] = some (p, rom) ∧
      p.Wf ∧
      (DagView.ofProb p).Wf ∧
      (DagView.ofProb p).FullWf ∧
      (DagView.ofProb p).QuantifierFree)

public theorem cpcValidateProb_callSpec :
    QbeCallSpec cpcValidateUnit "cpc_validate_prob"
      cpcValidateProbAbi cpcValidateProbDom cpcValidateProbPost := by
  refine ⟨cpc_validate_prob_body, cpc_validate_prob_mem, rfl, fun _ h => h, ?_⟩
  intro ins hdom inBufs scrBufs hin hscr _ _ m hm
  rcases guardDom_elim hdom with ⟨hwfAbi, hsum0⟩
  have hsum : (ins.toList.map List.length).sum ≤ 2 ^ 40 :=
    Nat.le_trans (Nat.le_add_right _ _) hsum0
  dsimp only [NativeAbi.wellFormed, cpcValidateProbAbi, NativeAbi.ofArgs] at hwfAbi
  have hins0 : 0 < ins.size := of_decide_eq_true
    ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp
      ((Bool.and_eq_true _ _).mp hwfAbi).2).1).1
  rcases hin with ⟨hinLen, hinEq⟩
  rcases hscr with ⟨hscrLen, _⟩
  rcases inBufs with _ | ⟨⟨p0, b0⟩, inRest⟩
  · cases hinLen ▸ hins0
  rcases scrBufs with _ | ⟨_, _⟩
  · have hb0 : b0 = ins[0] := hinEq 0 hins0
    have hl0 : b0.length ≤ 2 ^ 40 :=
      Nat.le_trans (hb0 ▸ len0_le_sum (xs := ins.toList) (Array.length_toList ▸ hins0)) hsum
    have hm' : (bytes p0 b0 ⋆ arenaMem inRest) m := by
      dsimp only [arenaMem] at hm; dsimp only [bytes]; rwa [sep_emp] at hm
    apply cpcValidateModule_ok.wp_mem cpc_validate_prob_mem
    refine Env.ofTable_of_mem
      (e := ⟨"cpc_validate_prob", [i64, i64], [i64], cpcValidateProbSpec, true⟩)
      (cpc_list_mem_of_getElem? (i := 32) rfl) specs_nodup ?_
    refine ⟨b0, arenaMem inRest, cpc_bv64_ofNat_lt (lt64_of_le40 hl0), hm',
      fun r _ hr01 _ hok => ⟨#[], ArenaReadsOuts.empty, hr01, fun h1 => ?_⟩⟩
    rcases (hok h1).2.2 with ⟨p, rom, hsp, hpwf, hdwf, hfwf, hqf⟩
    exact ⟨hins0, p, rom, hb0 ▸ hsp, hpwf, hdwf, hfwf, hqf⟩
  · cases hscrLen

@[expose] public def cpcValidateProbProc : NativeProc where
  unit := cpcValidateUnit
  fn := "cpc_validate_prob"
  abi := cpcValidateProbAbi
  dom := cpcValidateProbDom
  post := cpcValidateProbPost
  spec := cpcValidateProb_callSpec

/-- 4-arg C ABI `(in0_ptr, in0_len, cert_ptr, cert_len)` for `cpc_validate_cert` (`0` scratch). -/
@[expose] public def cpcValidateCertAbi : NativeAbi :=
  NativeAbi.ofArgs #[.ptr 0, .len 0, .ptr 1, .len 1] #[]

@[expose] public def cpcValidateCertDom : NativeDom :=
  nativeArenaDom cpcValidateCertAbi maxNativeArenaBytes

@[expose] public def cpcValidateCertPost : NativePost := fun ins obs =>
  (obs.rc = 0#64 ∨ obs.rc = 1#64) ∧
  (obs.rc = 1#64 →
    ∃ (_ : 1 < ins.size) (p : Prob) (rom : List UInt8) (c : Cert),
      splitIn0 ins[0] = some (p, rom) ∧
      decodeCert ins[1] = some c ∧
      p.Wf ∧
      ({ prob := p, cert := c } : DagView).validateTables?.isSome = true ∧
      ({ prob := p, cert := c } : DagView).StrictBinders ∧
      ({ prob := p, cert := c } : DagView).QuantifierFree)

public theorem cpcValidateCert_callSpec :
    QbeCallSpec cpcValidateUnit "cpc_validate_cert"
      cpcValidateCertAbi cpcValidateCertDom cpcValidateCertPost := by
  refine ⟨cpc_validate_cert_body, cpc_validate_cert_mem, rfl, fun _ h => h, ?_⟩
  intro ins hdom inBufs scrBufs hin hscr _ _ m hm
  rcases guardDom_elim hdom with ⟨hwfAbi, hsum0⟩
  have hsum : (ins.toList.map List.length).sum ≤ 2 ^ 40 :=
    Nat.le_trans (Nat.le_add_right _ _) hsum0
  dsimp only [NativeAbi.wellFormed, cpcValidateCertAbi, NativeAbi.ofArgs] at hwfAbi
  have hins1 : 1 < ins.size := of_decide_eq_true
    ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp
      ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp
        ((Bool.and_eq_true _ _).mp hwfAbi).2).1).2).2).1
  rcases unpack_in2 hins1 hsum hin with ⟨p0, b0, p1, b1, inRest, rfl, hb0, hb1, hl0, hl1⟩
  rcases hscr with ⟨hscrLen, _⟩
  rcases scrBufs with _ | ⟨_, _⟩
  · have hm' : (bytes p0 b0 ⋆ bytes p1 b1 ⋆ arenaMem inRest) m := by
      dsimp only [arenaMem] at hm; dsimp only [bytes]; rwa [sep_emp, ← sep_assoc] at hm
    apply cpcValidateModule_ok.wp_mem cpc_validate_cert_mem
    refine Env.ofTable_of_mem
      (e := ⟨"cpc_validate_cert", [i64, i64, i64, i64], [i64], cpcValidateCertSpec, true⟩)
      (cpc_list_mem_of_getElem? (i := 34) rfl) specs_nodup ?_
    refine ⟨b0, b1, arenaMem inRest, cpc_bv64_ofNat_lt hl0, cpc_bv64_ofNat_lt hl1, hm',
      fun r _ hr01 _ hok => ⟨#[], ArenaReadsOuts.empty, hr01, fun h1 => ?_⟩⟩
    rcases hok h1 with ⟨p, rom, c, hsp, hdc, hpwf, hvt, hsb, hqf⟩
    exact ⟨hins1, p, rom, c, hb0 ▸ hsp, hb1 ▸ hdc, hpwf, hvt, hsb, hqf⟩
  · cases hscrLen

@[expose] public def cpcValidateCertProc : NativeProc where
  unit := cpcValidateUnit
  fn := "cpc_validate_cert"
  abi := cpcValidateCertAbi
  dom := cpcValidateCertDom
  post := cpcValidateCertPost
  spec := cpcValidateCert_callSpec

/-- 6-arg C ABI `(in0, in0_len, cert, cert_len, work, work_len)` for `cpc_validate_dag`. -/
@[expose] public def cpcValidateDagAbi (workLen : Nat := 65536) : NativeAbi :=
  NativeAbi.ofArgs #[.ptr 0, .len 0, .ptr 1, .len 1, .scratchPtr 0, .scratchLen 0] #[workLen]

@[expose] public def cpcValidateDagDom (workLen : Nat := 65536) : NativeDom :=
  nativeArenaDom (cpcValidateDagAbi workLen) maxNativeArenaBytes

@[expose] public def cpcValidateDagPost : NativePost := fun ins obs =>
  (obs.rc = 0#64 ∨ obs.rc = 1#64) ∧
  (obs.rc = 1#64 →
    ∃ (_ : 1 < ins.size) (p : Prob) (rom : List UInt8) (c : Cert),
      splitIn0 ins[0] = some (p, rom) ∧
      decodeCert ins[1] = some c ∧
      p.Wf ∧
      ({ prob := p, cert := c } : DagView).Wf ∧
      ({ prob := p, cert := c } : DagView).FullWf ∧
      ({ prob := p, cert := c } : DagView).QuantifierFree)

public theorem cpcValidateDag_callSpec (workLen : Nat := 65536) :
    QbeCallSpec cpcValidateUnit "cpc_validate_dag"
      (cpcValidateDagAbi workLen) (cpcValidateDagDom workLen) cpcValidateDagPost := by
  refine ⟨cpc_validate_dag_body, cpc_validate_dag_mem, rfl, fun _ h => h, ?_⟩
  intro ins hdom inBufs scrBufs hin hscr _ _ m hm
  rcases guardDom_elim hdom with ⟨hwfAbi, hsum0⟩
  have hsum : (ins.toList.map List.length).sum + workLen ≤ 2 ^ 40 := by
    dsimp only [cpcValidateDagAbi, NativeAbi.ofArgs, List.toList_toArray,
      List.sum_cons, List.sum_nil] at hsum0
    rwa [Nat.add_zero] at hsum0
  dsimp only [NativeAbi.wellFormed, cpcValidateDagAbi, NativeAbi.ofArgs] at hwfAbi
  have hins1 : 1 < ins.size := of_decide_eq_true
    ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp
      ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp
        ((Bool.and_eq_true _ _).mp hwfAbi).2).1).2).2).1
  rcases unpack_in2 hins1 (Nat.le_trans (Nat.le_add_right _ _) hsum) hin with
    ⟨p0, b0, p1, b1, inRest, rfl, hb0, hb1, hl0, hl1⟩
  rcases hscr with ⟨hscrLen, hscrEq⟩
  rcases scrBufs with _ | ⟨⟨p2, b2⟩, _ | ⟨_, _⟩⟩
  · cases hscrLen
  · have hb2 : b2.length = workLen := by
      have h := hscrEq 0 Nat.zero_lt_one
      change b2 = List.replicate workLen 0 at h
      rw [h, List.length_replicate]
    have hwLenEq : (BitVec.ofNat 64 b2.length).toNat = workLen := by
      rw [hb2]
      exact cpc_bv64_ofNat_lt (lt64_of_le40 (Nat.le_trans (Nat.le_add_left workLen _) hsum))
    have hmReg : (bytes p0 b0 ⋆ bytes p1 b1 ⋆
        region p2 (BitVec.ofNat 64 b2.length).toNat ⋆ arenaMem inRest) m := by
      rw [hwLenEq]; exact arena_2in_1scr_reg hb2 hm
    apply cpcValidateModule_ok.wp_mem cpc_validate_dag_mem
    refine Env.ofTable_of_mem
      (e := ⟨"cpc_validate_dag", [i64, i64, i64, i64, i64, i64], [i64],
        cpcValidateDagSpec, true⟩)
      (cpc_list_mem_of_getElem? (i := 41) rfl) specs_nodup ?_
    refine ⟨b0, b1, arenaMem inRest, cpc_bv64_ofNat_lt hl0, cpc_bv64_ofNat_lt hl1, hmReg,
      fun r _ hr01 _ hok => ⟨#[], ArenaReadsOuts.empty, hr01, fun h1 => ?_⟩⟩
    rcases hok h1 with ⟨p, rom, c, hsp, hdc, hpwf, hdwf, hfwf, hqf, _, _⟩
    exact ⟨hins1, p, rom, c, hb0 ▸ hsp, hb1 ▸ hdc, hpwf, hdwf, hfwf, hqf⟩
  · cases hscrLen

@[expose] public def cpcValidateDagProc (workLen : Nat := 65536) : NativeProc where
  unit := cpcValidateUnit
  fn := "cpc_validate_dag"
  abi := cpcValidateDagAbi workLen
  dom := cpcValidateDagDom workLen
  post := cpcValidateDagPost
  spec := cpcValidateDag_callSpec workLen

public theorem cpcValidateDagDom_of_len_le {workLen : Nat} {a b : List UInt8}
    (h : a.length + b.length + workLen ≤ maxNativeArenaBytes) :
    cpcValidateDagDom workLen #[a, b] = true := by
  dsimp only [cpcValidateDagDom, nativeArenaDom, NativeAbi.guardDom, NativeAbi.wellFormed,
    NativeAbi.outsWellFormed, cpcValidateDagAbi, NativeAbi.ofArgs]
  rw [Bool.and_eq_true]
  refine ⟨rfl, decide_eq_true ?_⟩
  change (a.length + (b.length + 0)) + (workLen + 0) ≤ maxNativeArenaBytes
  rw [Nat.add_zero, Nat.add_zero]
  exact h

public theorem cpcValidateDagDom_empty {workLen : Nat} (hw : workLen ≤ maxNativeArenaBytes) :
    cpcValidateDagDom workLen #[ [], [] ] = true :=
  cpcValidateDagDom_of_len_le (by change 0 + 0 + workLen ≤ maxNativeArenaBytes; rwa [Nat.zero_add])

public instance cpcValidateMod_noStackAlloc : ModuleNoStackAlloc cpcValidateMod :=
  ⟨by t_kernel_rfl⟩

public theorem cpcValidateDagProc_consistent {workLen : Nat} (hw : workLen ≤ maxNativeArenaBytes) :
    ¬ QbeCallSpec cpcValidateUnit "cpc_validate_dag"
        (cpcValidateDagAbi workLen) (cpcValidateDagDom workLen) (fun _ _ => False) := by
  haveI : ModuleNoStackAlloc (cpcValidateDagProc workLen).unit.mod := cpcValidateMod_noStackAlloc
  exact (nativeProc_consistent_closed (P := cpcValidateDagProc workLen) (ins := #[ [], [] ])
    cpcValidateMod_externs (cpcValidateDagDom_empty hw)).1

/-! ## 3. `FlatModule` (`InterpVM`) & `FastInterp` (`Verified6.slotAlloc.fuse.pack64`) -/

/-- Pre-flattened `FlatModule` for `cpcValidateMod` (`InterpVM` / `FlatInterp`). -/
@[expose] public def cpcValidateFlatMod : FlatModule :=
  FlatModule.ofModule cpcValidateMod

/-- Execute `cpc_validate_prob` via `FlatInterp` (`interpFlatCallBA`). -/
@[expose] public def cpcValidateProbInterpBA (in0BA : ByteArray)
    (fuel : Nat := 20000000) : InterpBAResult :=
  interpFlatCallBA cpcValidateFlatMod "cpc_validate_prob" cpcValidateProbAbi #[in0BA] fuel

/-- Execute `cpc_validate_cert` via `FlatInterp` (`interpFlatCallBA`). -/
@[expose] public def cpcValidateCertInterpBA (in0BA certBA : ByteArray)
    (fuel : Nat := 20000000) : InterpBAResult :=
  interpFlatCallBA cpcValidateFlatMod "cpc_validate_cert" cpcValidateCertAbi #[in0BA, certBA] fuel

/-- Execute `cpc_validate_dag` via `FlatInterp` (`interpFlatCallBA`). -/
@[expose] public def cpcValidateDagInterpBA (workLen : Nat) (in0BA certBA : ByteArray)
    (fuel : Nat := 20000000) : InterpBAResult :=
  interpFlatCallBA cpcValidateFlatMod "cpc_validate_dag"
    (cpcValidateDagAbi workLen) #[in0BA, certBA] fuel

/-- Base-0 `FastInterp` precondition (`in0`, `cert`, `work` each `< 2^60` bytes). -/
@[expose] public def CpcValidateFiPre (in0 cert : List UInt8) (workLen : Nat) : Prop :=
  in0.length < 2 ^ 60 ∧ cert.length < 2 ^ 60 ∧ workLen < 2 ^ 60

/-- Base-0 `FastInterp` postcondition certifying `DagView.Wf`, `DagView.FullWf`, and
`DagView.QuantifierFree` whenever `rc = 1`. -/
@[expose] public def CpcValidateFiPost (in0 cert : List UInt8) (_workLen : Nat)
    (rc : BitVec 64) (_m' : Mem 64) : Prop :=
  (rc = 0#64 ∨ rc = 1#64) ∧
  (rc = 1#64 →
    ∃ (p : Prob) (rom : List UInt8) (c : Cert),
      splitIn0 in0 = some (p, rom) ∧
      decodeCert cert = some c ∧
      p.Wf ∧
      ({ prob := p, cert := c } : DagView).Wf ∧
      ({ prob := p, cert := c } : DagView).FullWf ∧
      ({ prob := p, cert := c } : DagView).QuantifierFree)

/-- `Spec6At` contract for `cpc_validate_dag`. -/
public theorem cpcValidate_spec6At :
    Spec6At cpcValidateEnv cpcValidateMod cpc_validate_dag CpcValidateFiPre CpcValidateFiPost := by
  refine Spec6At.ofAllAddrs (AddrOk := fun _ _ _ => True) ⟨rfl, rfl⟩
    (fun _ _ _ _ => trivial) ?_
  intro bs1 bs2 n p1' p2' po' m ⟨h1, h2, h3⟩ _ _ _ _ hm
  have hwLenEq : (BitVec.ofNat 64 n).toNat = n := cpc_bv64_ofNat_lt (lt64_of_lt60 h3)
  have hm' : (bytes p1' bs1 ⋆ bytes p2' bs2 ⋆ region po' (BitVec.ofNat 64 n).toNat ⋆ emp) m := by
    rw [hwLenEq, sep_emp]; exact hm
  apply cpcValidateModule_ok.ofModule.wp_mem cpc_validate_dag_mem
  refine ⟨List.mem_append_left _ (List.mem_map_of_mem cpc_validate_dag_mem), ?_⟩
  refine Env.ofTable_of_mem
    (e := ⟨"cpc_validate_dag", [i64, i64, i64, i64, i64, i64], [i64],
      cpcValidateDagSpec, true⟩)
    (cpc_list_mem_of_getElem? (i := 41) rfl) specs_nodup ?_
  refine ⟨bs1, bs2, emp, cpc_bv64_ofNat_lt (lt64_of_lt60 h1), cpc_bv64_ofNat_lt (lt64_of_lt60 h2),
    hm', fun r _ hr01 _ hok => ⟨hr01, fun h1 => ?_⟩⟩
  rcases hok h1 with ⟨p, rom, c, hsp, hdc, hpwf, hdwf, hfwf, hqf, _, _⟩
  exact ⟨p, rom, c, hsp, hdc, hpwf, hdwf, hfwf, hqf⟩

/-- Unoptimized runtime-compiled `Verified6` bundle for `cpcValidateMod`. -/
@[expose] public def cpcValidateVerified6Raw {P : Prog}
    (hc : FastInterp.compile cpcValidateMod = .ok P) : Verified6 :=
  Verified6.ofSpec cpcValidateModule_ok cpcValidateMod_externs
    cpc_validate_dag_mem cpcValidate_spec6At hc

/-- Slot-allocated and superinstruction-fused `Verified6` bundle (`<= std3`). -/
@[expose] public def cpcValidateVerified6 {P : Prog}
    (hc : FastInterp.compile cpcValidateMod = .ok P) : Verified6 :=
  cpcValidateVerified6Raw hc

/-- **End-to-end `FastInterp` (`Pack64`) DAG Typing & Zero-Fallback Evaluation Soundness**:
whenever `runFastInterpPackedRc (cpcValidateVerified6 hc) ... = 1`, `(in0BA, certBA)` decode to
a well-formed, quantifier-free `(p, rom, c)` whose combined `d := { prob := p, cert := c }`
evaluates every node `i < d.nNodes` at its exact declared sort with zero fallbacks (`<= std3`). -/
public theorem cpcValidate_fastinterp_sound {P : Prog}
    (hc : FastInterp.compile cpcValidateMod = .ok P)
    (pp : PackedProg := (cpcValidateVerified6 hc).pack64)
    (in0BA certBA : ByteArray) (workLen : Nat)
    (hPre : CpcValidateFiPre in0BA.data.toList certBA.data.toList workLen)
    (hFit : in0BA.size + certBA.size + workLen < USize.size)
    (h1 : runFastInterpPackedRc (cpcValidateVerified6 hc) pp in0BA certBA workLen hPre hFit = 1) :
    ∃ (p : Prob) (rom : List UInt8) (c : Cert),
      splitIn0 in0BA.data.toList = some (p, rom) ∧
      decodeCert certBA.data.toList = some c ∧
      p.Wf ∧
      let d : DagView := { prob := p, cert := c }
      d.Wf ∧ d.FullWf ∧ d.QuantifierFree ∧
      ∀ (M : Model d.sig) {i : Nat}, i < d.nNodes → ∀ (env : VarEnv M.R M.U M.D),
        ∃ v : M.Val (d.nodeSort i),
          d.evalDagNode? M i env = some ⟨d.nodeSort i, v⟩ ∧
          d.evalDagNode M i env = ⟨d.nodeSort i, v⟩ := by
  obtain ⟨_, _, _, _, _, hok⟩ :=
    runFastInterpPackedRc_post (cpcValidateVerified6 hc) pp in0BA certBA workLen hPre hFit
  rcases hok (congrArg UInt64.toBitVec h1) with ⟨p, rom, c, hsp, hdc, hpwf, hdwf, hfwf, hqf⟩
  exact ⟨p, rom, c, hsp, hdc, hpwf, hdwf, hfwf, hqf,
    fun M {_} hi env => DagView.fullWf_evalDagNode?_sound hfwf M hi env⟩

/-- **`NativeProc` Evaluation Soundness (`<= std3`)**:
`cpcValidateDagPost` with `obs.rc = 1#64` certifies zero-fallback typed DAG evaluation for every
node across `PROB.NODE ‖ CERT.NODEX`. -/
public theorem cpcValidateDag_post_evalSound {ins : Array (List UInt8)} {obs : NativeObs}
    (hpost : cpcValidateDagPost ins obs) (hrc : obs.rc = 1#64) :
    ∃ (hsz : 1 < ins.size) (p : Prob) (rom : List UInt8) (c : Cert),
      splitIn0 (ins[0]'(Nat.lt_trans Nat.zero_lt_one hsz)) = some (p, rom) ∧
      decodeCert (ins[1]'hsz) = some c ∧
      p.Wf ∧
      let d : DagView := { prob := p, cert := c }
      d.Wf ∧ d.FullWf ∧ d.QuantifierFree ∧
      ∀ (M : Model d.sig) {i : Nat}, i < d.nNodes → ∀ (env : VarEnv M.R M.U M.D),
        ∃ v : M.Val (d.nodeSort i),
          d.evalDagNode? M i env = some ⟨d.nodeSort i, v⟩ ∧
          d.evalDagNode M i env = ⟨d.nodeSort i, v⟩ := by
  rcases hpost.2 hrc with ⟨hsz, p, rom, c, hsp, hdc, hpwf, hdwf, hfwf, hqf⟩
  exact ⟨hsz, p, rom, c, hsp, hdc, hpwf, hdwf, hfwf, hqf,
    fun M {_} hi env => DagView.fullWf_evalDagNode?_sound hfwf M hi env⟩

/-! ## 4. `#assert_std3` Kernel Axiom Audits -/

#assert_std3 cpcValidate_tableImpl
#assert_std3 cpcValidateModule_ok
#assert_std3 cpcValidateUnit
#assert_std3 cpcValidateInterpReal
#assert_std3 cpcValidateProb_callSpec
#assert_std3 cpcValidateProbProc
#assert_std3 cpcValidateCert_callSpec
#assert_std3 cpcValidateCertProc
#assert_std3 cpcValidateDag_callSpec
#assert_std3 cpcValidateDagProc
#assert_std3 cpcValidateDagProc_consistent
#assert_std3 cpcValidate_spec6At
#assert_std3 cpcValidateDag_post_evalSound

run_meta do
  for thm in [``cpcValidateVerified6, ``cpcValidate_fastinterp_sound] do
    for ax in ← Lean.collectAxioms thm do
      unless LeanQbe.T.Native.Std3Guard.allowedStd3Axioms.contains ax do
        throwError "{thm}: unexpected axiom outside std3: {ax}"

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate
