/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.NvKit.Shard
public import LeanQbe.T.Examples.Vibesat.Src.Full
public import LeanQbe.T.Examples.Vibesat.Proofs.Full
public import LeanQbe.T.Examples.Vibesat.NvVxg1.Vxg1Trace

/-!
# Vibesat `3v8c` + `212 B` `VXG1` Accepting NV Witnesses (`Vxg1AcceptNv`)

Zero-hypothesis, kernel-checked `<= std3` non-vacuity witnesses via `NvKit.Shard`
(`USlabRun.wp_pin` and `uSlabRunEnv_wp_of_mem` / `ModuleOk.or_uSlabRunEnv`) against the closed
`438`-function `vibesatHostModule` (`vibesatHostModule_ok`), retiring the reject-vacuity caveat
of `vibesat_verify_vxg1_wp`:
1. `vibesat_verify_vxg1_accept_nv`: `vibesat_verify_vxg1` accepts the concrete `212 B` `VXG1`
   witness on the parsed `3v8c` workspace (`vxgVerifyInitMem`), returning `res = 2#32` (ACCEPT),
   `vxgStepOffAddr = 16620#64`, and `vxgNSteps = 1#32`.
2. `vibesat_commit_vxg1_accept_nv`: `vibesat_commit_vxg1` commits the verified UNSAT step on
   `vxgCommitInitMem`, returning `20#64` (UNSAT) and storing `h->inconsistent = 1#64`.
3. `vibesat_vxg1_unsat_pipeline_nv`: chains all four stages (`kissat_init_workspace`,
   `kissat_parse_dimacs_body`, `vibesat_verify_vxg1`, `vibesat_commit_vxg1`) from `vxgInitMem`.
4. `vibesat_verify_vxg1_uSlabRunEnv_wp` and `vibesat_commit_vxg1_uSlabRunEnv_wp`: executable
   `Func.wp` witnesses via `uSlabRunEnv_wp_of_mem` and `ModuleOk.or_uSlabRunEnv`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Vibesat.NvVxg1

open LeanQbe.T
open LeanQbe.T.NvKit
open LeanQbe.T.Examples.Kissat.Src.Internal
open LeanQbe.T.Examples.Kissat.Src.Parse
open LeanQbe.T.Examples.Vibesat.Src.XorGaussWasm.Part2
open LeanQbe.T.Examples.Vibesat.Src.Full
open LeanQbe.T.Examples.Vibesat.Proofs.Full

public section

private theorem init_ws_mem : kissat_init_workspace ∈ vibesatHostModule.fns := by
  have h : kissat_init_workspace ∈ Kissat.Src.Internal.fns :=
    List.mem_of_getElem? (rfl : Kissat.Src.Internal.fns[11]? = some kissat_init_workspace)
  simp only [vibesatHostModule, vibesatHostFns, List.mem_append, h, true_or, or_true]

private theorem parse_body_mem : kissat_parse_dimacs_body ∈ vibesatHostModule.fns := by
  have h : kissat_parse_dimacs_body ∈ Kissat.Src.Parse.fns :=
    List.mem_of_getElem? (rfl : Kissat.Src.Parse.fns[4]? = some kissat_parse_dimacs_body)
  simp only [vibesatHostModule, vibesatHostFns, List.mem_append, h, true_or, or_true]

private theorem verify_vxg1_mem : vibesat_verify_vxg1 ∈ vibesatHostModule.fns := by
  have h : vibesat_verify_vxg1 ∈ Src.XorGaussWasm.Part2.fns :=
    List.mem_of_getElem? (rfl : Src.XorGaussWasm.Part2.fns[1]? = some vibesat_verify_vxg1)
  simp only [vibesatHostModule, vibesatHostFns, Src.XorGaussWasm.fns, List.mem_append, h, true_or,
    or_true]

private theorem commit_vxg1_mem : vibesat_commit_vxg1 ∈ vibesatHostModule.fns := by
  have h : vibesat_commit_vxg1 ∈ Src.XorGaussWasm.Part2.fns :=
    List.mem_of_getElem? (rfl : Src.XorGaussWasm.Part2.fns[2]? = some vibesat_commit_vxg1)
  simp only [vibesatHostModule, vibesatHostFns, Src.XorGaussWasm.fns, List.mem_append, h, true_or,
    or_true]

private theorem host_namesNodup : (vibesatHostModule.fns.map Fn.name).Nodup :=
  (List.nodup_append.mp vibesatHostModule_namesNodup).1

private theorem vxgInitArgs_rep : TupValRep vxgInitArgs vxgInitArgsNat :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem vxgParseArgs_rep : TupValRep vxgParseArgs vxgParseArgsNat :=
  ⟨rfl, rfl, rfl⟩

private theorem vxgVerifyArgs_rep : TupValRep vxgVerifyArgs vxgVerifyArgsNat :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem vxgCommitArgs_rep : TupValRep vxgCommitArgs vxgCommitArgsNat :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem vxgInitRet_rep : TupValRep (ts := [i64]) (vxgHdrAddr, ()) [6528] :=
  ⟨rfl, rfl⟩

private theorem vxgParseRet_rep : TupValRep (ts := [i64]) (1#64, ()) [1] :=
  ⟨rfl, rfl⟩

private theorem vxgVerifyRet_rep :
    TupValRep (ts := [i32, i64, i32]) (2#32, vxgStepOffAddr, 1#32, ()) [2, 16620, 1] :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem vxgCommitRet_rep : TupValRep (ts := [i64]) (20#64, ()) [20] :=
  ⟨rfl, rfl⟩

/-- Concrete `VXG1` accepting non-vacuity witness (`res = 2#32` ACCEPT): any valid `Func.wp`
spec for `vibesat_verify_vxg1` in `Env.ofModule vibesatHostModule vibesatHostEnv` starting from
the parsed `3v8c` workspace + `212 B` `VXG1` buffer (`vxgVerifyInitMem`) must hold at
`(2#32, 16620#64, 1#32, ())`, preserving the `212 B` witness bytes. -/
theorem vibesat_verify_vxg1_accept_nv
    (Q : Post [i32, i64, i32]) (X : XPost)
    (hwp : Func.wp (Env.ofModule vibesatHostModule vibesatHostEnv)
      vibesat_verify_vxg1_body vxgVerifyArgs vxgVerifyInitMem Q X) :
    ∃ m' : Mem 64, vxgVerifyOutSlab.Rel m' ∧
      m'.loadBytes vxgWasmBase 212 = some vxg212Bytes ∧
      Q (2#32, vxgStepOffAddr, 1#32, ()) m' := by
  obtain ⟨vrets, m', hvr, hm', hq⟩ := USlabRun.wp_pin vibesatHostModule_ok host_namesNodup
    verify_vxg1_mem vxgVerify_run vxgVerifyArgs_rep vxgVerifyInit_rel hwp
  have heq : vrets = (2#32, vxgStepOffAddr, 1#32, ()) := TupValRep.inj hvr vxgVerifyRet_rep
  subst heq
  exact ⟨m', hm', vxgVerifyOutSlab_vxg m' hm', hq⟩

/-- Concrete `VXG1` commit witness (`ret = 20#64` UNSAT): any valid `Func.wp` spec for
`vibesat_commit_vxg1` on `vxgCommitInitMem` must hold at `(20#64, ())` with `h->inconsistent =
1#64`. -/
theorem vibesat_commit_vxg1_accept_nv
    (Q : Post [i64]) (X : XPost)
    (hwp : Func.wp (Env.ofModule vibesatHostModule vibesatHostEnv)
      vibesat_commit_vxg1_body vxgCommitArgs vxgCommitInitMem Q X) :
    ∃ m' : Mem 64, vxgCommitOutSlab.Rel m' ∧
      loadVal m' i64 (vxgHdrAddr + 1024#64) = some 1#64 ∧
      Q (20#64, ()) m' := by
  obtain ⟨vrets, m', hvr, hm', hq⟩ := USlabRun.wp_pin vibesatHostModule_ok host_namesNodup
    commit_vxg1_mem vxgCommit_run vxgCommitArgs_rep vxgCommitInit_rel hwp
  have heq : vrets = (20#64, ()) := TupValRep.inj hvr vxgCommitRet_rep
  subst heq
  exact ⟨m', hm', vxgCommitOutSlab_inconsistent m' hm', hq⟩

/-- Full 4-stage `3v8c` + `212 B` `VXG1` non-vacuity pipeline starting from `vxgInitMem` (where
`vxgInitMem_cnf` and `vxgInitMem_vxg` hold): pins `kissat_init_workspace` -> `6528#64`,
`kissat_parse_dimacs_body` -> `1#64`, `vibesat_verify_vxg1` -> `(2#32, 16620#64, 1#32)`, and
`vibesat_commit_vxg1` -> `20#64` with `h->inconsistent = 1#64`. -/
theorem vibesat_vxg1_unsat_pipeline_nv
    (Qi Qp : Post [i64]) (Qv : Post [i32, i64, i32]) (Qc : Post [i64]) (X : XPost)
    (hi : Func.wp (Env.ofModule vibesatHostModule vibesatHostEnv)
      kissat_init_workspace.body vxgInitArgs vxgInitMem Qi X)
    (hp : ∀ m1, vxgInitOutSlab.Rel m1 →
      Func.wp (Env.ofModule vibesatHostModule vibesatHostEnv)
        kissat_parse_dimacs_body.body vxgParseArgs m1 Qp X)
    (hv : ∀ m2, vxgParseOutSlab.Rel m2 →
      Func.wp (Env.ofModule vibesatHostModule vibesatHostEnv)
        vibesat_verify_vxg1_body vxgVerifyArgs m2 Qv X)
    (hc : ∀ m3, vxgVerifyOutSlab.Rel m3 →
      Func.wp (Env.ofModule vibesatHostModule vibesatHostEnv)
        vibesat_commit_vxg1_body vxgCommitArgs m3 Qc X) :
    ∃ m1 m2 m3 m4 : Mem 64,
      vxgInitOutSlab.Rel m1 ∧ Qi (vxgHdrAddr, ()) m1 ∧
      vxgParseOutSlab.Rel m2 ∧ Qp (1#64, ()) m2 ∧
      vxgVerifyOutSlab.Rel m3 ∧ Qv (2#32, vxgStepOffAddr, 1#32, ()) m3 ∧
      vxgCommitOutSlab.Rel m4 ∧
      loadVal m4 i64 (vxgHdrAddr + 1024#64) = some 1#64 ∧
      Qc (20#64, ()) m4 := by
  obtain ⟨ri, m1, hri, hm1, hqi⟩ := USlabRun.wp_pin vibesatHostModule_ok host_namesNodup init_ws_mem
    vxgInit_run vxgInitArgs_rep vxgSlab0_rel hi
  have hri_eq : ri = (vxgHdrAddr, ()) := TupValRep.inj hri vxgInitRet_rep
  subst hri_eq
  obtain ⟨rp, m2, hrp, hm2, hqp⟩ := USlabRun.wp_pin vibesatHostModule_ok host_namesNodup
    parse_body_mem vxgParse_run vxgParseArgs_rep hm1 (hp m1 hm1)
  have hrp_eq : rp = (1#64, ()) := TupValRep.inj hrp vxgParseRet_rep
  subst hrp_eq
  obtain ⟨rv, m3, hrv, hm3, hqv⟩ := USlabRun.wp_pin vibesatHostModule_ok host_namesNodup
    verify_vxg1_mem vxgVerify_run vxgVerifyArgs_rep hm2 (hv m2 hm2)
  have hrv_eq : rv = (2#32, vxgStepOffAddr, 1#32, ()) := TupValRep.inj hrv vxgVerifyRet_rep
  subst hrv_eq
  obtain ⟨rc, m4, hrc, hm4, hqc⟩ := USlabRun.wp_pin vibesatHostModule_ok host_namesNodup
    commit_vxg1_mem vxgCommit_run vxgCommitArgs_rep hm3 (hc m3 hm3)
  have hrc_eq : rc = (20#64, ()) := TupValRep.inj hrc vxgCommitRet_rep
  subst hrc_eq
  exact ⟨m1, m2, m3, m4, hm1, hqi, hm2, hqp, hm3, hqv, hm4,
    vxgCommitOutSlab_inconsistent m4 hm4, hqc⟩

/-- `vibesatHostEnv` augmented with NV concrete shard execution (`uSlabRunEnv`). -/
def vibesatHostEnvNv : Env :=
  fun f as bs xs m Q X =>
    vibesatHostEnv f as bs xs m Q X ∨ uSlabRunEnv vibesatHostModule f as bs xs m Q X

theorem vibesatHostModule_ok_nv : ModuleOk vibesatHostEnvNv vibesatHostModule :=
  ModuleOk.or_uSlabRunEnv vibesatHostModule_ok

/-- Direct forward `Func.wp` witness via `uSlabRunEnv_wp_of_mem` showing `vibesat_verify_vxg1`
executes on `vxgVerifyInitMem` to `(2#32, vxgStepOffAddr, 1#32)` with preserved `212 B` witness. -/
theorem vibesat_verify_vxg1_uSlabRunEnv_wp :
    Func.wp vibesatHostEnvNv vibesat_verify_vxg1_body vxgVerifyArgs vxgVerifyInitMem
      (fun r m' =>
        r = (2#32, vxgStepOffAddr, 1#32, ()) ∧ vxgVerifyOutSlab.Rel m' ∧
          m'.loadBytes vxgWasmBase 212 = some vxg212Bytes)
      (fun _ _ _ _ => False) := by
  refine uSlabRunEnv_wp_of_mem host_namesNodup
    (fun _ _ _ _ _ _ _ hs => Or.inr hs) vibesat_verify_vxg1 verify_vxg1_mem
    vxgVerifyArgs vxgVerifyInitMem _ _ ?_
  exact uSlabRunEnv_of_run_q vxgVerifyArgs_rep vxgVerifyRet_rep vxgVerifyInit_rel vxgVerify_run
    _ (fun m' hm' => ⟨rfl, hm', vxgVerifyOutSlab_vxg m' hm'⟩) _

/-- Direct forward `Func.wp` witness via `uSlabRunEnv_wp_of_mem` showing `vibesat_commit_vxg1`
executes on `vxgCommitInitMem` to `20#64` with `h->inconsistent = 1#64`. -/
theorem vibesat_commit_vxg1_uSlabRunEnv_wp :
    Func.wp vibesatHostEnvNv vibesat_commit_vxg1_body vxgCommitArgs vxgCommitInitMem
      (fun r m' =>
        r = (20#64, ()) ∧ vxgCommitOutSlab.Rel m' ∧
          loadVal m' i64 (vxgHdrAddr + 1024#64) = some 1#64)
      (fun _ _ _ _ => False) := by
  refine uSlabRunEnv_wp_of_mem host_namesNodup
    (fun _ _ _ _ _ _ _ hs => Or.inr hs) vibesat_commit_vxg1 commit_vxg1_mem
    vxgCommitArgs vxgCommitInitMem _ _ ?_
  exact uSlabRunEnv_of_run_q vxgCommitArgs_rep vxgCommitRet_rep vxgCommitInit_rel vxgCommit_run
    _ (fun m' hm' => ⟨rfl, hm', vxgCommitOutSlab_inconsistent m' hm'⟩) _

end

end LeanQbe.T.Examples.Vibesat.NvVxg1
