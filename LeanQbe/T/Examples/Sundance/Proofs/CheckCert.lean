/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Sundance.Check.Full
public import LeanQbe.T.Examples.Sundance.Proofs.Lib.HelperSpecs
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.Interp
public import LeanQbe.T.Native.InterpCodec
public import LeanQbe.T.Native.ExecConfig
public import LeanQbe.T.FastInterp.Entry
public import LeanQbe.T.FastInterp.SlotAllocLemmas
import LeanQbe.T.Examples.Sundance.Proofs.Check.HelpersValidate5
import LeanQbe.T.Examples.Sundance.Proofs.Check.HelpersRules4c
import LeanQbe.T.Examples.Sundance.Proofs.Check.HelpersSubCc
import LeanQbe.T.Examples.Sundance.Proofs.Check.HelpersSubLfk1
import LeanQbe.T.Examples.Sundance.Proofs.Check.HelpersSubLfk1b
import LeanQbe.T.Examples.Sundance.Proofs.Check.HelpersSubLfk2a
import LeanQbe.T.Examples.Sundance.Proofs.Check.HelpersSubLfk2b
import LeanQbe.T.Examples.Sundance.Proofs.Check.HelpersSubLiaBb1
import LeanQbe.T.Examples.Sundance.Proofs.Check.HelpersSubLiaBb2
import LeanQbe.T.Examples.Sundance.Proofs.Check.HelpersSubBvp1
import LeanQbe.T.Examples.Sundance.Proofs.Check.HelpersSubBvp1b
import LeanQbe.T.Examples.Sundance.Proofs.Check.HelpersSubBvp2
import LeanQbe.T.Examples.Sundance.Proofs.Check.HelpersSubBvp3
import LeanQbe.T.Examples.Sundance.Proofs.Check.HelpersSubBvp4
import LeanQbe.T.Examples.Sundance.Proofs.Check.HelpersSubLrat1
import LeanQbe.T.Examples.Sundance.Proofs.Check.HelpersSubLrat2
import LeanQbe.T.Examples.Sundance.Proofs.Check.HelpersDriver
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Det.FlatInterpDet
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# `Sundance.Proofs.CheckCert`: Closed `ModuleOk`, `NativeProc`, `FastInterp` & Soundness

Closed, arch-free (`0` `Amd64`/`Arm64` imports, `<= std3`, `0` sorry, `0` unsafe) certificate
for the 127-function Sundance `eLRAT+`/`CPC1` proof checker (`59` reused verified sub-checker
functions lifted with zero re-proofs + `68` Sundance orchestrator functions):

1. **`sundanceCheckModule_ok`**: `ModuleOk sundanceCheckEnv sundanceCheckModule`.
2. **`sundanceUnit` & `sundanceInterpReal`**: closed `QbeUnit` and `@[interp_realization]`.
3. **`sundanceProc (workLen)`**: arch-free `NativeProc` (`outs = #[]`, `nativeArenaDom`).
4. **`sundanceVerified6`**: verified `FastInterp` (`Verified6.slotAlloc.fuse.pack64`) bridge.
5. **End-to-end soundness (`<= std3`)**: `sundance_check_bytes_unsat_sound`,
   `sundance_fastinterp_unsat_sound`, consistency, totality, and `#assert_std3` audits.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Sundance.Proofs

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Native LeanQbe.T.FastInterp
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Sundance.Ref
open LeanQbe.T.Examples.Sundance.Spec
open LeanQbe.T.Examples.Sundance.Spec.Check
open LeanQbe.T.Examples.Sundance.Check
open LeanQbe.T.Examples.Sundance.Proofs.Lib
open LeanQbe.T.Examples.Sundance.Proofs.Check

/-! ## 1. Segment Certificates & Closed `ModuleOk sundanceCheckEnv sundanceCheckModule` -/

public section

/-- Segment certificate for all `15` functions in `Sundance/Check/SubCcLfk.lean`. -/
theorem subCcLfk_tableImpl (Γ : Env) (hSub : AgreesSubCheckers Γ)
    (hVal : Γ.Sat validateSpecs) (hRul : Γ.Sat rulesSpecs) (hSat : Γ.Sat subCcLfkSpecs) :
    TableImpl Γ SubCcLfk.fns subCcLfkSpecs := by
  have hAlign8 := has_sc_align8 hVal
  have hRd32 := has_sc_rd32 hVal
  have hRd64 := has_sc_rd64 hVal
  have hProbSec := has_sc_prob_section_off hVal
  have hCertSec := has_sc_cert_section_off hVal
  have hFindStep := has_sc_find_step_off hVal
  have hTyped := has_sc_check_prob_typed hVal
  have hUnwrap := has_sc_unwrap_not hRul
  have hEqM := has_sc_eq_matches hSat
  have hLitEq := has_sc_lit_justifies_eq hSat
  have hJustEq := has_sc_justify_eq hSat
  have hLinMul := has_sc_lin_mul_i64 hSat
  have hReadC := has_sc_lin_read_const hSat
  have hLinAcc := has_sc_lin_accum_expr hSat
  have hMatchA := has_sc_match_lfk_atom hSat
  have hJustH := has_sc_justify_lfk_hyp hSat
  have hVmap := has_sc_validate_vmap hSat
  have hOrdE := has_sc_check_ord_edges hSat
  have hPathB := has_sc_match_bb_path_bound hSat
  have hLeaf := has_sc_check_bb_leaf hSat
  have hCcSolve := has_cc_solve_bytes hSub
  have hLfk := has_lfk_check_bytes hSub
  have hOrd := has_order_check_unsat_bytes hSub
  dsimp only [TableImpl, SubCcLfk.fns, subCcLfkSpecs]
  exact
    ⟨⟨⟨rfl, rfl, rfl⟩, sc_eq_matches_wp Γ hRd32⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_lit_justifies_eq_wp Γ hUnwrap hEqM⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_justify_eq_wp Γ hRd32 hProbSec hLitEq⟩,
     ⟨⟨rfl, rfl, rfl⟩,
       sc_check_sub_cc_wp Γ hRd32 hProbSec hCertSec hFindStep hTyped hJustEq hCcSolve⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_lin_mul_i64_wp Γ⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_lin_read_const_wp Γ hRd32 hRd64⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_lin_accum_expr_wp Γ hRd32 hProbSec hReadC hLinMul⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_match_lfk_atom_wp Γ hRd32 hRd64 hProbSec hUnwrap hLinAcc⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_justify_lfk_hyp_wp Γ hRd32 hRd64 hProbSec hMatchA⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_validate_vmap_wp Γ hRd32 hProbSec⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_check_ord_edges_wp Γ hRd64 hJustH⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_check_sub_lfk_wp Γ hAlign8 hRd32 hRd64 hCertSec hFindStep hTyped
       hVmap hJustH hOrdE hLfk hOrd⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_match_bb_path_bound_wp Γ hRd32 hRd64⟩,
     ⟨⟨rfl, rfl, rfl⟩,
       sc_check_bb_leaf_wp Γ hAlign8 hRd32 hRd64 hCertSec hVmap hJustH hPathB hLfk⟩,
     ⟨⟨rfl, rfl, rfl⟩,
       sc_check_sub_lia_bb_wp Γ hRd32 hRd64 hProbSec hCertSec hFindStep hTyped hLeaf⟩,
     trivial⟩

/-- Segment certificate for all `18` functions in `Sundance/Check/SubBvpLrat.lean`. -/
theorem subBvpLrat_tableImpl (Γ : Env) (hSub : AgreesSubCheckers Γ)
    (hVal : Γ.Sat validateSpecs) (hRul : Γ.Sat rulesSpecs) (hSat : Γ.Sat subBvpLratSpecs) :
    TableImpl Γ SubBvpLrat.fns subBvpLratSpecs := by
  have hAlign8 := has_sc_align8 hVal
  have hRd32 := has_sc_rd32 hVal
  have hRd64 := has_sc_rd64 hVal
  have hProbSec := has_sc_prob_section_off hVal
  have hCertSec := has_sc_cert_section_off hVal
  have hFindStep := has_sc_find_step_off hVal
  have hTyped := has_sc_check_prob_typed hVal
  have hUnwrap := has_sc_unwrap_not hRul
  have hMonom := has_sc_bv_read_monom hSat
  have hBvAcc := has_sc_bv_accum_expr hSat
  have hBvNeg := has_sc_bv_neg_poly_acc hSat
  have hBvMatch := has_sc_bv_check_poly_match hSat
  have hBvDiff := has_sc_bv_check_diff_eq hSat
  have hBvLitH := has_sc_bv_lit_matches_hyp hSat
  have hBvJH := has_sc_bv_justify_hyp hSat
  have hBvSop := has_sc_bv_check_sop hSat
  have hBvGoalL := has_sc_bv_match_goal_lit hSat
  have hBvJG := has_sc_bv_justify_goal hSat
  have hIsWs := has_sc_lrat_is_ws hSat
  have hSkip := has_sc_lrat_skip_ws_comments hSat
  have hNat := has_sc_lrat_parse_nat hSat
  have hParseCl := has_sc_lrat_parse_clause hSat
  have hLitCl := has_sc_lrat_lit_in_clause hSat
  have hEntails := has_sc_lrat_formula_entails_cl hSat
  have hMask := has_bvpoly_width_mask hSub
  have hPE := has_bvpoly_poly_end hSub
  have hMulAcc := has_bvpoly_mul_acc hSub
  have hSort := has_bvpoly_sort hSub
  have hZero := has_bvpoly_check_zero hSub
  have hCB := has_bvpoly_check_bytes hSub
  have hHdr := has_lb_parse_dimacs_header hSub
  have hLrat := has_lrat_check_bytes hSub
  dsimp only [TableImpl, SubBvpLrat.fns, subBvpLratSpecs]
  exact
    ⟨⟨⟨rfl, rfl, rfl⟩, sc_bv_read_monom_wp Γ hRd32 hRd64 hProbSec⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_bv_accum_expr_wp Γ hRd32 hProbSec hMonom⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_bv_neg_poly_acc_wp Γ hRd64⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_bv_check_poly_match_wp Γ hMask hBvAcc hBvNeg hSort hZero⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_bv_check_diff_eq_wp Γ hMask hBvAcc hBvNeg hSort hZero⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_bv_lit_matches_hyp_wp Γ hRd32 hProbSec hUnwrap hBvDiff⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_bv_justify_hyp_wp Γ hRd32 hProbSec hBvLitH⟩,
     ⟨⟨rfl, rfl, rfl⟩,
       sc_bv_check_sop_wp Γ hRd32 hRd64 hProbSec hMask hBvMatch hBvAcc hMulAcc hSort hZero⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_bv_match_goal_lit_wp Γ hRd32 hRd64 hProbSec hUnwrap hBvSop⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_bv_justify_goal_wp Γ hRd32 hProbSec hBvGoalL⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_check_sub_bvp_wp Γ hAlign8 hRd32 hRd64 hProbSec hCertSec hFindStep
       hTyped hMask hPE hBvJH hBvJG hCB⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_lrat_is_ws_wp Γ⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_lrat_skip_ws_comments_wp Γ hIsWs⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_lrat_parse_nat_wp Γ hIsWs⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_lrat_parse_clause_wp Γ hSkip hNat⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_lrat_lit_in_clause_wp Γ hRd32 hUnwrap⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_lrat_formula_entails_cl_wp Γ hRd32 hLitCl⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_check_sub_lrat_wp Γ hRd32 hProbSec hCertSec hFindStep hHdr hSkip
       hParseCl hEntails hLrat⟩,
     trivial⟩

/-- Segment certificate for `sundance_check_bytes` (`driver_fns`). -/
theorem driver_tableImpl (Γ : Env) (hNew : Γ.Sat sundanceCheckNewSpecs) :
    TableImpl Γ driver_fns driverSpecs := by
  have hVal := sat_validate hNew
  have hRul := sat_rules hNew
  have hCc := sat_subCcLfk hNew
  have hBvp := sat_subBvpLrat hNew
  dsimp only [TableImpl, driver_fns, driverSpecs]
  exact
    ⟨⟨⟨rfl, rfl, rfl⟩, sundance_check_bytes_wp Γ
       (has_sc_align8 hVal) (has_sc_rd32 hVal)
       (has_sc_prob_section_off hVal) (has_sc_cert_section_off hVal)
       (has_sc_validate_prob' hVal) (has_sc_validate_cert' hVal)
       (has_sc_check_tseitin' hRul) (has_sc_check_dt_quant' hRul)
       (has_sc_check_sub_cc' hCc) (has_sc_check_sub_lfk' hCc)
       (has_sc_check_sub_bvp' hBvp) (has_sc_check_sub_lia_bb' hCc)
       (has_sc_check_sub_lrat' hBvp)⟩,
     trivial⟩

/-- Combined `68`-function `TableImpl` for `sundanceCheckNewFns` under `sundanceCheckEnv`. -/
theorem sundanceCheckNew_tableImpl :
    TableImpl sundanceCheckEnv sundanceCheckNewFns sundanceCheckNewSpecs := by
  have hNew := sundanceCheckEnv_sat_new
  have hSub := sundanceCheckEnv_agreesSubCheckers
  have h1 := validate_tableImpl sundanceCheckEnv (sat_validate hNew)
  have h2 := rules_tableImpl sundanceCheckEnv (sat_validate hNew) (sat_rules hNew)
  have h3 := subCcLfk_tableImpl sundanceCheckEnv hSub
    (sat_validate hNew) (sat_rules hNew) (sat_subCcLfk hNew)
  have h4 := subBvpLrat_tableImpl sundanceCheckEnv hSub
    (sat_validate hNew) (sat_rules hNew) (sat_subBvpLrat hNew)
  have h5 := driver_tableImpl sundanceCheckEnv hNew
  have h12 := TableImpl.append_sigs h1 validateSpecs_sigs h2
  have h123 := TableImpl.append_sigs h12
    (by simp [List.map_append, validateSpecs_sigs, rulesSpecs_sigs]) h3
  have h1234 := TableImpl.append_sigs h123
    (by simp [List.map_append, validateSpecs_sigs, rulesSpecs_sigs, subCcLfkSpecs_sigs]) h4
  exact TableImpl.append_sigs h1234
    (by simp [List.map_append, validateSpecs_sigs, rulesSpecs_sigs, subCcLfkSpecs_sigs,
      subBvpLratSpecs_sigs]) h5

/-- **Closed `ModuleOk` for the full `127`-function Sundance proof checker (`<= std3`)**. -/
theorem sundanceCheckModule_ok : ModuleOk sundanceCheckEnv sundanceCheckModule := by
  have hSub := subCheckers_all_ok sundanceCheckEnv_agreesSubCheckers
  have hNewNd : (sundanceCheckNewFns.map Fn.name).Nodup := by
    rw [← sundanceCheckNewSpecs_names]; exact sundanceCheckNewSpecs_nodup
  have hNewSound := Env.ofTable_sound hNewNd sundanceCheckNew_tableImpl
  refine Module.moduleOk_of_checkAcyclic sundanceCheckModule_checkAcyclic ?_ ?_
  · intro fn hfn
    rcases List.mem_append.mp hfn with hS | hN
    · exact hSub.1 fn hS
    · exact sundanceCheckNewFns_wf fn hN
  · intro fn hfn xs m Q X hspec
    rcases List.mem_append.mp hfn with hS | hN
    · exact hSub.2 fn hS xs m Q X hspec
    · have hin : fn.name ∈ sundanceCheckNewFns.map Fn.name := List.mem_map.mpr ⟨fn, hN, rfl⟩
      exact hNewSound fn hN xs m Q X ((Env.override_pos hin).mp hspec)

end -- public section

/-! ## 2. Verified `QbeUnit` & `@[interp_realization]` -/

@[expose] public section

/-- Closed verified `QbeUnit` of the 127-function Sundance `eLRAT+`/`CPC1` proof checker. -/
def sundanceUnit : QbeUnit :=
  ⟨sundanceCheckModule, sundanceCheckEnv, sundanceCheckModule_ok⟩

/-- Certified interpreter realization of `sundanceUnit` for `LeanQbe.Attest.runExec`. -/
@[interp_realization] def sundanceInterpReal : InterpRealization sundanceUnit :=
  InterpRealization.ofUnit sundanceUnit rfl

/-! ## 3. Arch-Free `NativeProc` (`outs = #[]`, Kernel-Fast `nativeArenaDom`) -/

/-- Zero-copyback 6-arg C ABI for `sundance_check_bytes(prob, plen, cert, clen, work, wlen)`. -/
def sundanceAbi (workLen : Nat := 65536) : NativeAbi :=
  NativeAbi.ofArgs #[.ptr 0, .len 0, .ptr 1, .len 1, .scratchPtr 0, .scratchLen 0] #[workLen]

/-- Decidable length-only arena domain (`prob_len + cert_len + workLen ≤ maxNativeArenaBytes`). -/
def sundanceDom (workLen : Nat := 65536) : NativeDom :=
  nativeArenaDom (sundanceAbi workLen) maxNativeArenaBytes

/-- Soundness postcondition: returns `0` or `1`, and `1` certifies `SundanceUnsat` on `ins[0]`. -/
def sundancePost : NativePost := fun ins obs =>
  (obs.rc = 0#64 ∨ obs.rc = 1#64) ∧
  (obs.rc = 1#64 →
    ∃ (_ : 0 < ins.size) (prob : SundanceProb),
      decodeProbBytes? ins[0] = some prob ∧ SundanceUnsat prob)

end -- @[expose] public section

public section

theorem sundanceCheckModule_externs : sundanceCheckModule.externs = [] := rfl

theorem sundance_check_bytes_mem : sundance_check_bytes ∈ sundanceCheckModule.fns := by
  simp [sundanceCheckModule, sundanceCheckFns, sundanceCheckNewFns, driver_fns]

private theorem len01_le_sum {xs : List (List UInt8)} (h : 2 ≤ xs.length) :
    xs[0].length + xs[1].length ≤ (xs.map List.length).sum := by
  rcases xs with _ | ⟨x0, _ | ⟨x1, rest⟩⟩
  · simp at h
  · simp at h
  · simp

private theorem toNat_ofNat_len {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- Arch-free `QbeCallSpec` contract for `sundance_check_bytes` at any scratch size `workLen`. -/
theorem sundance_callSpec (workLen : Nat := 65536) :
    QbeCallSpec sundanceUnit "sundance_check_bytes" (sundanceAbi workLen) (sundanceDom workLen)
      sundancePost := by
  refine ⟨sundance_check_bytes_body, ?_, rfl, fun _ h => h, ?_⟩
  · simp [sundanceUnit, sundanceCheckModule, sundanceCheckFns, sundanceCheckNewFns, driver_fns,
      sundance_check_bytes, nativeSig, sundanceAbi, NativeAbi.ofArgs]
  intro ins hdom inBufs scrBufs hin hscr hnwi hnws m hm
  have hdom' : (sundanceAbi workLen).guardDom (fun ins =>
      decide ((ins.toList.map List.length).sum + (sundanceAbi workLen).scratch.toList.sum ≤
        maxNativeArenaBytes)) ins = true := hdom
  have hsum : (ins.toList.map List.length).sum + workLen ≤ 2 ^ 40 := by
    have hx := of_decide_eq_true (NativeAbi.extra_of_guardDom hdom')
    simpa [sundanceAbi, NativeAbi.ofArgs, maxNativeArenaBytes] using hx
  have hwfAbi := NativeAbi.wellFormed_of_guardDom hdom'
  have hinsLen : 2 ≤ ins.size := by
    simp [NativeAbi.wellFormed, sundanceAbi, NativeAbi.ofArgs] at hwfAbi; omega
  rcases hin with ⟨hinLen, hinEq⟩
  rcases hscr with ⟨hscrLen, hscrEq⟩
  have hinLen2 : 2 ≤ inBufs.length := by omega
  have hscrLen1 : scrBufs.length = 1 := by simpa [sundanceAbi, NativeAbi.ofArgs] using hscrLen
  rcases inBufs with _ | ⟨⟨p0, b0⟩, _ | ⟨⟨p1, b1⟩, inRest⟩⟩
  · simp at hinLen2
  · simp at hinLen2
  rcases scrBufs with _ | ⟨⟨p2, b2⟩, _ | ⟨_, _⟩⟩
  · simp at hscrLen1
  · have hb0 : b0 = ins[0] := hinEq 0 (by omega)
    have hb1 : b1 = ins[1] := hinEq 1 (by omega)
    have hb2 : b2.length = workLen := by
      have := hscrEq 0 (by simp [sundanceAbi, NativeAbi.ofArgs])
      simp [sundanceAbi, NativeAbi.ofArgs] at this
      rw [this, List.length_replicate]
    have hnw0 : p0.toNat + b0.length < 2 ^ 64 := hnwi (p0, b0) (by simp)
    have hnw1 : p1.toNat + b1.length < 2 ^ 64 := hnwi (p1, b1) (by simp)
    have hnw2 : p2.toNat + b2.length < 2 ^ 64 := hnws (p2, b2) (by simp)
    have hpair := len01_le_sum (xs := ins.toList) (by simpa using hinsLen)
    have hl0 : b0.length ≤ 2 ^ 40 := by
      rw [hb0]; change (ins.toList[0]'(by simp; omega)).length ≤ _; omega
    have hl1 : b1.length ≤ 2 ^ 40 := by
      rw [hb1]; change (ins.toList[1]'(by simp; omega)).length ≤ _; omega
    have hmReg : (bytes p0 b0 ⋆ bytes p1 b1 ⋆ region p2 b2.length ⋆ arenaMem inRest) m := by
      dsimp only [arenaMem] at hm
      rw [Std.ExtHashMap.sep_emp] at hm
      have h1 : (bytes p2 b2 ⋆ (bytes p0 b0 ⋆ bytes p1 b1 ⋆ arenaMem inRest)) m := by
        simp only [bytes]; framecalc using hm
      have h2 : (region p2 b2.length ⋆ (bytes p0 b0 ⋆ bytes p1 b1 ⋆ arenaMem inRest)) m :=
        sep_mono (fun _ hf => ⟨b2, rfl, hf.symm⟩) h1
      framecalc using h2
    have hhas := has_sundance_check_bytes' (sat_driver sundanceCheckEnv_sat_new)
    simp only [nativeArgs, sundanceAbi, NativeAbi.ofArgs, evalNativeArg,
      List.toList_toArray, List.getD_cons_zero, List.getD_cons_succ]
    apply sundanceCheckModule_ok.wp_mem sundance_check_bytes_mem
    exact hhas _ m _ _ ⟨b0, b1, arenaMem inRest,
      toNat_ofNat_len (by omega), toNat_ofNat_len (by omega),
      hnw0, hnw1, by rw [toNat_ofNat_len (by omega)]; exact hnw2,
      by rw [toNat_ofNat_len (by omega)]; exact hmReg,
      fun r m' hr01 _ hok =>
        ⟨#[], ArenaReadsOuts.empty, hr01, fun h1 => by
          obtain ⟨prob, hprob, hunsat⟩ := hok h1
          rw [hb0] at hprob
          exact ⟨by omega, prob, hprob, hunsat⟩⟩⟩
  · simp at hscrLen1

end -- public section

@[expose] public section

/-- Arch-free verified `NativeProc` for `sundance_check_bytes` with scratch size `workLen`. -/
def sundanceProc (workLen : Nat := 65536) : NativeProc where
  unit := sundanceUnit
  fn := "sundance_check_bytes"
  abi := sundanceAbi workLen
  dom := sundanceDom workLen
  post := sundancePost
  spec := sundance_callSpec workLen

/-- Preset `NativeProc` with `64 KiB` scratch workspace. -/
def sundanceProc64K : NativeProc := sundanceProc 65536

/-- Preset `NativeProc` with `512 KiB` scratch workspace. -/
def sundanceProc512K : NativeProc := sundanceProc 524288

/-! ## 4. `InterpVM` (`FlatModule`) & `FastInterp` (`Verified6`) -/

/-- Pre-flattened `FlatModule` for `sundanceCheckModule`. -/
def sundanceFlatMod : FlatModule :=
  FlatModule.ofModule sundanceCheckModule

/-- Execute `sundance_check_bytes` via the verified `InterpVM` backend. -/
def sundanceInterpCallBA (workLen : Nat) (probBA certBA : ByteArray)
    (fuel : Nat := 20000000) : InterpBAResult :=
  interpFlatCallBA sundanceFlatMod "sundance_check_bytes" (sundanceAbi workLen)
    #[probBA, certBA] fuel

/-- Base-0 `FastInterp` precondition (`prob`, `cert`, `work` each `< 2^60` bytes). -/
def SundanceFiPre (prob cert : List UInt8) (workLen : Nat) : Prop :=
  prob.length < 2 ^ 60 ∧ cert.length < 2 ^ 60 ∧ workLen < 2 ^ 60

/-- Base-0 `FastInterp` postcondition certifying `SundanceUnsat` whenever `rc = 1`. -/
def SundanceFiPost (prob _cert : List UInt8) (_workLen : Nat)
    (rc : BitVec 64) (_m' : Mem 64) : Prop :=
  (rc = 0#64 ∨ rc = 1#64) ∧
  (rc = 1#64 → ∃ p : SundanceProb, decodeProbBytes? prob = some p ∧ SundanceUnsat p)

end -- @[expose] public section

public section

/-- Sufficient arithmetic condition for `sundanceDom workLen #[a, b] = true`. -/
theorem sundanceDom_of_len_le {workLen : Nat} {a b : List UInt8}
    (h : a.length + b.length + workLen ≤ maxNativeArenaBytes) :
    sundanceDom workLen #[a, b] = true := by
  simp only [sundanceDom, nativeArenaDom, NativeAbi.guardDom, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨by simp [NativeAbi.wellFormed, NativeAbi.outsWellFormed, sundanceAbi, NativeAbi.ofArgs],
    ?_⟩
  simp only [sundanceAbi, NativeAbi.ofArgs, List.toList_toArray,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  omega

/-- Empty inputs are in `sundanceDom` for every `workLen ≤ maxNativeArenaBytes`. -/
theorem sundanceDom_empty {workLen : Nat} (hw : workLen ≤ maxNativeArenaBytes) :
    sundanceDom workLen #[ [], [] ] = true :=
  sundanceDom_of_len_le (by simpa using hw)

private theorem sundanceCheckModule_noStackAlloc : ModuleNoStackAlloc sundanceCheckModule :=
  .of_opsDet (Module.opsDet_of_exprOpsDet (fun _ hfn => sundanceCheckModule_ok.wf_mem hfn)
    (by t_kernel_rfl))

/-- Consistency: `sundance_callSpec` is non-vacuous at every valid `workLen`. -/
theorem sundanceProc_consistent {workLen : Nat} (hw : workLen ≤ maxNativeArenaBytes) :
    ¬ QbeCallSpec sundanceUnit "sundance_check_bytes" (sundanceAbi workLen) (sundanceDom workLen)
      (fun _ _ => False) := by
  haveI : ModuleNoStackAlloc (sundanceProc workLen).unit.mod := sundanceCheckModule_noStackAlloc
  exact (nativeProc_consistent_closed (P := sundanceProc workLen) (ins := #[ [], [] ])
    sundanceCheckModule_externs (sundanceDom_empty hw)).1

/-- Totality: every valid `workLen` has a verified `sundanceProc` run satisfying `sundancePost`. -/
theorem sundanceProc_exists_returns {workLen : Nat} (hw : workLen ≤ maxNativeArenaBytes) :
    ∃ obs, (sundanceProc workLen).Returns #[ [], [] ] obs ∧ sundancePost #[ [], [] ] obs := by
  haveI : ModuleNoStackAlloc (sundanceProc workLen).unit.mod := sundanceCheckModule_noStackAlloc
  obtain ⟨obs, hret, hpost⟩ :=
    interpModule_exists_returns (P := sundanceProc workLen) (ins := #[ [], [] ])
      sundanceCheckModule_externs (sundanceDom_empty hw)
  exact ⟨obs, hret, hpost⟩

/-- `Spec6At` contract for `sundance_check_bytes` at base-0 `(0, l1, l1, l2, l1+l2, n)`. -/
theorem sundance_spec6At :
    Spec6At sundanceCheckEnv sundanceCheckModule sundance_check_bytes
      SundanceFiPre SundanceFiPost := by
  refine Spec6At.ofAllAddrs (AddrOk := fun _ _ _ => True) ⟨rfl, rfl⟩
    (fun _ _ _ _ => trivial) ?_
  intro bs1 bs2 n p1' p2' po' m ⟨h1, h2, h3⟩ _ hp1 hp2 hpo hm
  have hm3 : (bytes p1' bs1 ⋆ bytes p2' bs2 ⋆ region po' n ⋆ emp) m := by
    framecalc using hm
  have hhas := has_sundance_check_bytes' (sat_driver sundanceCheckEnv_sat_new)
  exact sundanceCheckModule_ok.ofModule.wp_mem sundance_check_bytes_mem
    ⟨List.mem_append_left _ (List.mem_map_of_mem sundance_check_bytes_mem),
      hhas _ m _ _ ⟨bs1, bs2, emp,
        toNat_ofNat_len (by omega), toNat_ofNat_len (by omega),
        hp1, hp2, by rw [toNat_ofNat_len (by omega)]; exact hpo,
        by rw [toNat_ofNat_len (by omega)]; exact hm3,
        fun r _ hr01 _ hok => ⟨hr01, hok⟩⟩⟩

end -- public section

@[expose] public section

/-- Unoptimized runtime-compiled `Verified6` bundle for `sundanceCheckModule`. -/
def sundanceVerified6Raw {P : Prog}
    (hc : FastInterp.compile sundanceCheckModule = .ok P) : Verified6 :=
  Verified6.ofSpec sundanceCheckModule_ok sundanceCheckModule_externs
    sundance_check_bytes_mem sundance_spec6At hc

/-- Slot-allocated and superinstruction-fused `Verified6` bundle (`<= std3`). -/
def sundanceVerified6 {P : Prog}
    (hc : FastInterp.compile sundanceCheckModule = .ok P) : Verified6 :=
  (sundanceVerified6Raw hc).slotAlloc.fuse

end -- @[expose] public section

public section

/-! ## 5. End-to-End `SundanceUnsat` Soundness Theorems (`<= std3`) -/

/-- Postcondition-level `SundanceUnsat` soundness (`<= std3`). -/
theorem sundance_post_unsat_sound {ins : Array (List UInt8)} {prob : SundanceProb}
    (hpost : sundancePost ins ⟨1#64, #[]⟩) (h0 : 0 < ins.size)
    (hdec : decodeProbBytes? ins[0] = some prob) :
    SundanceUnsat prob := by
  obtain ⟨_, prob', hdec', hunsat⟩ := hpost.2 rfl
  rw [hdec, Option.some.injEq] at hdec'
  subst hdec'
  exact hunsat

/-- **End-to-End `sundance_check_bytes` Unsatisfiability Soundness (`<= std3`)**:
any verified `NativeProc` execution of `sundance_check_bytes` returning `rc = 1` on a decoded
`PROB` buffer `ins[0]` certifies `SundanceUnsat prob`. -/
theorem sundance_check_bytes_unsat_sound {workLen : Nat} {ins : Array (List UInt8)}
    {prob : SundanceProb} {obs : NativeObs}
    (hret : (sundanceProc workLen).Returns ins obs) (hrc : obs.rc = 1#64)
    (h0 : 0 < ins.size) (hdec : decodeProbBytes? ins[0] = some prob) :
    SundanceUnsat prob := by
  have hp := NativeProc.post_of_returns hret
  exact sundance_post_unsat_sound ⟨Or.inr rfl, fun _ => hp.2 hrc⟩ h0 hdec

/-- **`FastInterp` (`Pack64`) End-to-End `SundanceUnsat` Soundness (`<= std3`)**. -/
theorem sundance_fastinterp_unsat_sound {P : Prog}
    (hc : FastInterp.compile sundanceCheckModule = .ok P)
    (pp : PackedProg := (sundanceVerified6 hc).pack64)
    (probBA certBA : ByteArray) (workLen : Nat)
    (hPre : SundanceFiPre probBA.data.toList certBA.data.toList workLen)
    (hFit : probBA.size + certBA.size + workLen < USize.size)
    (h1 : runFastInterpPackedRc (sundanceVerified6 hc) pp probBA certBA workLen hPre hFit = 1)
    {prob : SundanceProb} (hdec : decodeProbBytes? probBA.data.toList = some prob) :
    SundanceUnsat prob := by
  obtain ⟨_, _, _, _, _, hok⟩ :=
    runFastInterpPackedRc_post (sundanceVerified6 hc) pp probBA certBA workLen hPre hFit
  obtain ⟨prob', hdec', hunsat⟩ := hok (congrArg UInt64.toBitVec h1)
  rw [hdec, Option.some.injEq] at hdec'
  subst hdec'
  exact hunsat

/-! ## 6. `#assert_std3` Kernel Axiom Audits -/

#assert_std3 sundanceCheckModule_ok
#assert_std3 sundanceInterpReal
#assert_std3 sundance_callSpec
#assert_std3 sundanceProc_consistent
#assert_std3 sundanceProc_exists_returns
#assert_std3 sundance_spec6At
#assert_std3 sundance_post_unsat_sound
#assert_std3 sundance_check_bytes_unsat_sound

run_meta do
  for thm in [``sundanceVerified6, ``sundance_fastinterp_unsat_sound] do
    for ax in ← Lean.collectAxioms thm do
      unless LeanQbe.T.Native.Std3Guard.allowedStd3Axioms.contains ax do
        throwError "{thm}: unexpected axiom outside std3: {ax}"

end -- public section

end LeanQbe.T.Examples.Sundance.Proofs
