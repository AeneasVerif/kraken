/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.NvCdcl.Input
public import LeanQbe.T.Examples.Kissat.NvCdcl.Shard12
import LeanQbe.T.FlatLemmas

/-!
# Sharded Kernel-Verified `3v8c` Genuine-CDCL Non-Vacuity Witness (`NvCdcl.FullNvCdcl`)

Composes 12 checkpointed `NvKit.Shard` shards (`109,446` IR steps total, `<= 14,840` steps/shard,
`<= 4 GiB` RSS) with the zero-hypothesis 133-function `cdclUTbl_compiles` certificate to establish
a closed, arch-free, `<= std3` CDCL non-vacuity witness for `Src.Full.kissatModule` on `3v8c`
(`p cnf 3 8`, `86 B`, `6,144 B` workspace, `0` `Kissat.Proof.*` imports):

- **`fullNvCdcl_run`**: `USlabRun kissatModule "kissat_solve_bytes" ...` returning `20` (`UNSAT`).
- **Preprocess non-refutation**: `shard9_run` (`kissat_preprocess` returns `1`, with
  `inconsistent = 0` at `hdr + 1024`).
- **Genuine CDCL counters on `Mem 64` (`cdcl_counters_of_rel`)**:
  `conflicts = 5 ≥ 1` (`hdr + 336`), `decisions = 3 ≥ 1` (`workBase + 8`, low 56 bits of
  `M6W_DR_STATE`), `learned_lits = 2 ≥ 1` (`hdr + 344`), `search_ticks = 22` (`hdr + 600`),
  `probings = 1` (`hdr + 984`), and `inconsistent = 1` (`hdr + 1024`, set by `kissat_analyze` at
  level-0 conflict after 3 decisions and 2 learned lits), paired with `cdcl_not_unitUnsatTrace` /
  `cdcl_not_unitUnsatForced`.
- **`cdcl_solve_bytes_nv`**: `USlabRun.wp_pin` pinning every `Func.wp` postcondition under any
  `ModuleOk Γ kissatModule`.
- **`cdcl_uSlabRunEnv_witness` & `cdcl_uSlabRunEnv_wp`**: `uSlabRunEnv` + `uSlabRunEnv_wp_of_mem`
  witnesses ready for dual-arch x86-64 / AArch64 `fullCert.host` lifting.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.NvCdcl

open Std Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.NvKit
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Kissat.Spec

public section

/-- Typed `kissat_solve_bytes` entry arguments for `3v8c` (`6,144 B` workspace, `fuel = 1024`). -/
@[expose] def cdclArgs : Tup Val [i64, i64, i64, i64, i64] :=
  (nvM6CnfPtr, BitVec.ofNat 64 cdclBytes.length, cdclWorkPtr, BitVec.ofNat 64 m6NvWorkLen,
    1024#64, ())

/-- Untyped `Nat` arguments matching `cdclArgs` (`TupValRep`). -/
@[expose] def cdclUArgs : List Nat :=
  [nvM6CnfPtr.toNat, cdclBytes.length, cdclWorkPtr.toNat, m6NvWorkLen, 1024]

/-- Final post-state `WSlab` of `kissat_solve_bytes` on `3v8c` (identical to `shard12Out`). -/
@[expose] def cdclOutSlab : WSlab := shard12Out

private theorem shard13_eval :
    interpUMemo 3 cdclUTbl [shard12Memo] 1 [] (pushListRev cdclUArgs []) uf_453 cdclInitSlab =
      some ([20], cdclOutSlab) := by
  t_kernel_rfl

/-- Top-level checkpointed `USlabRun` certificate for `kissat_solve_bytes` on `3v8c` (`rc = 20`,
`109,446` IR steps across 12 checkpointed shards + 1-step entry wrapper). -/
theorem fullNvCdcl_run :
    USlabRun kissatModule "kissat_solve_bytes" [i64, i64, i64, i64, i64] [i64]
      cdclUArgs cdclInitSlab [20] cdclOutSlab := by
  refine USlabRun.of_interpUMemo cdclUTbl_compiles (cache := [shard12Memo]) (fnId := 453)
    ?_ rfl rfl shard13_eval
  intro e he f as bs hsig
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  subst he
  cases hsig
  exact shard12_run

private theorem cdcl_out_base : cdclOutSlab.base = nvM6CnfPtr.toNat := by t_kernel_rfl
private theorem cdcl_out_len : cdclOutSlab.len = 6230 := by t_kernel_rfl

private theorem cdcl_out_bytes :
    cdclOutSlab.loadBytes nvM6CnfPtr 86 = some cdclBytes := by
  t_kernel_rfl

private theorem cdcl_load_conflicts :
    cdclOutSlab.load 8 (cdclHdrPtr + 336#64).toNat = some 5 := by
  t_kernel_rfl

private theorem cdcl_load_dr_state :
    cdclOutSlab.load 8 (cdclWorkBase + 8#64).toNat = some 0x8000000000000003 := by
  t_kernel_rfl

private theorem cdcl_load_learned_lits :
    cdclOutSlab.load 8 (cdclHdrPtr + 344#64).toNat = some 2 := by
  t_kernel_rfl

private theorem cdcl_load_search_ticks :
    cdclOutSlab.load 8 (cdclHdrPtr + 600#64).toNat = some 22 := by
  t_kernel_rfl

private theorem cdcl_load_probings :
    cdclOutSlab.load 8 (cdclHdrPtr + 984#64).toNat = some 1 := by
  t_kernel_rfl

private theorem cdcl_load_inconsistent :
    cdclOutSlab.load 8 (cdclHdrPtr + 1024#64).toNat = some 1 := by
  t_kernel_rfl

private theorem cdcl_preproc_load_inconsistent :
    shard9Out.load 8 (cdclHdrPtr + 1024#64).toNat = some 0 := by
  t_kernel_rfl

/-- Preprocessing (`kissat_preprocess`, `shard9_run`) finishes with `rc = 1` and
`inconsistent = 0`, confirming `3v8c` is NOT refuted by preprocessing. -/
theorem cdcl_preprocess_not_inconsistent {m_pp : Mem 64} (hm : shard9Out.Rel m_pp) :
    loadVal m_pp i64 (cdclHdrPtr + 1024#64) = some 0#64 :=
  WSlab.loadVal_of_load hm rfl cdcl_preproc_load_inconsistent

/-- Extract all concrete Kissat CDCL header counters from any `Mem 64` matching `cdclOutSlab`:
`conflicts = 5`, `decisions = 3`, `learned_lits = 2`, `search_ticks = 22`, `probings = 1`,
`inconsistent = 1`. -/
theorem cdcl_counters_of_rel {m' : Mem 64} (hm' : cdclOutSlab.Rel m') :
    loadVal m' i64 (cdclHdrPtr + 336#64) = some 5#64 ∧
    (∃ dr, loadVal m' i64 (cdclWorkBase + 8#64) = some dr ∧
      (dr &&& 0x00FFFFFFFFFFFFFF#64) = 3#64) ∧
    loadVal m' i64 (cdclHdrPtr + 344#64) = some 2#64 ∧
    loadVal m' i64 (cdclHdrPtr + 600#64) = some 22#64 ∧
    loadVal m' i64 (cdclHdrPtr + 984#64) = some 1#64 ∧
    loadVal m' i64 (cdclHdrPtr + 1024#64) = some 1#64 :=
  ⟨WSlab.loadVal_of_load hm' rfl cdcl_load_conflicts,
   ⟨0x8000000000000003#64, WSlab.loadVal_of_load hm' rfl cdcl_load_dr_state, by decide⟩,
   WSlab.loadVal_of_load hm' rfl cdcl_load_learned_lits,
   WSlab.loadVal_of_load hm' rfl cdcl_load_search_ticks,
   WSlab.loadVal_of_load hm' rfl cdcl_load_probings,
   WSlab.loadVal_of_load hm' rfl cdcl_load_inconsistent⟩

private theorem cdclArgs_rep : TupValRep cdclArgs cdclUArgs :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem cdclRets_rep : TupValRep (ts := [i64]) (20#64, ()) [20] :=
  ⟨rfl, rfl⟩

/-- Canonical `Fn` entry for `"kissat_solve_bytes"` in `Src.Full.kissatModule`. -/
@[expose] def cdclSolveBytesFn : Fn :=
  ⟨"kissat_solve_bytes", [i64, i64, i64, i64, i64], [i64], Src.Search.kissat_solve_bytes_body⟩

theorem cdclSolveBytesFn_mem : cdclSolveBytesFn ∈ kissatModule.fns :=
  mem_of_Search cdclSolveBytesFn
    (List.mem_of_getElem? (rfl : Src.Search.fns[4]? = some cdclSolveBytesFn))

/-- Core IR `Func.wp` pin for `kissat_solve_bytes` on `3v8c`: any valid `Func.wp` postcondition
under `Env.ofModule kissatModule Γ` MUST hold at `(20#64, m')` with `cdclCnf.Unsat`, preserved
`(bytes ⋆ region)` memory, and genuine CDCL counters (`conflicts = 5 ≥ 1`, `decisions = 3 ≥ 1`,
`learned_lits = 2 ≥ 1`, `inconsistent = 1`). -/
theorem cdcl_solve_bytes_nv {Γ : Env} (hM : ModuleOk Γ kissatModule) :
    ∀ (Q : Post [i64]),
      Func.wp (Env.ofModule kissatModule Γ) Src.Search.kissat_solve_bytes_body
        cdclArgs cdclMem Q (fun _ _ _ _ => False) →
      ∃ m' : Mem 64,
        Q (20#64, ()) m' ∧
        cdclCnf.Unsat ∧
        (bytes nvM6CnfPtr cdclBytes ⋆ region cdclWorkPtr m6NvWorkLen ⋆ emp) m' ∧
        loadVal m' i64 (cdclHdrPtr + 336#64) = some 5#64 ∧
        (∃ dr, loadVal m' i64 (cdclWorkBase + 8#64) = some dr ∧
          (dr &&& 0x00FFFFFFFFFFFFFF#64) = 3#64) ∧
        loadVal m' i64 (cdclHdrPtr + 344#64) = some 2#64 ∧
        loadVal m' i64 (cdclHdrPtr + 1024#64) = some 1#64 := by
  intro Q hwp
  have hnd : (kissatModule.fns.map Fn.name).Nodup := (List.nodup_append.mp hM.nodup).1
  obtain ⟨vrets, m', hvr, hm', hQ⟩ :=
    USlabRun.wp_pin hM hnd cdclSolveBytesFn_mem fullNvCdcl_run cdclArgs_rep cdclInitSlab_rel hwp
  have hreq : vrets = (20#64, ()) := TupValRep.inj hvr cdclRets_rep
  subst hreq
  have ⟨hc, hd, hl, _, _, hi⟩ := cdcl_counters_of_rel hm'
  exact ⟨m', hQ, cdclCnf_unsat,
    cdcl_mem_sep_of_wslab hm' cdcl_out_base cdcl_out_len cdcl_out_bytes,
    hc, hd, hl, hi⟩

/-- `uSlabRunEnv` witness for `kissat_solve_bytes` on `3v8c` ready for dual-arch x64/Arm64
`fullCert.host` machine lifts via `ModuleOk.or_uSlabRunEnv`. -/
theorem cdcl_uSlabRunEnv_witness :
    uSlabRunEnv kissatModule "kissat_solve_bytes" [i64, i64, i64, i64, i64] [i64]
      cdclArgs cdclMem
      (fun rets m' =>
        rets = (20#64, ()) ∧
        cdclCnf.Unsat ∧
        (bytes nvM6CnfPtr cdclBytes ⋆ region cdclWorkPtr m6NvWorkLen ⋆ emp) m' ∧
        loadVal m' i64 (cdclHdrPtr + 336#64) = some 5#64 ∧
        (∃ dr, loadVal m' i64 (cdclWorkBase + 8#64) = some dr ∧
          (dr &&& 0x00FFFFFFFFFFFFFF#64) = 3#64) ∧
        loadVal m' i64 (cdclHdrPtr + 344#64) = some 2#64 ∧
        loadVal m' i64 (cdclHdrPtr + 1024#64) = some 1#64)
      (fun _ _ _ _ => False) :=
  uSlabRunEnv_of_run_q cdclArgs_rep cdclRets_rep cdclInitSlab_rel fullNvCdcl_run _
    (fun _ hm' =>
      let ⟨hc, hd, hl, _, _, hi⟩ := cdcl_counters_of_rel hm'
      ⟨rfl, cdclCnf_unsat,
       cdcl_mem_sep_of_wslab hm' cdcl_out_base cdcl_out_len cdcl_out_bytes,
       hc, hd, hl, hi⟩)
    (fun _ _ _ _ => False)

/-- Direct `uSlabRunEnv_wp_of_mem` completeness instantiation for `kissatModule`. -/
theorem cdcl_uSlabRunEnv_wp {Γ : Env} (hnd : (kissatModule.fns.map Fn.name).Nodup)
    (hΓ : ∀ f as bs xs m P E,
      uSlabRunEnv kissatModule f as bs xs m P E → Γ f as bs xs m P E) :
    ∀ fn ∈ kissatModule.fns, ∀ xs m Q X,
      uSlabRunEnv kissatModule fn.name fn.as fn.rs xs m Q X → Func.wp Γ fn.body xs m Q X :=
  uSlabRunEnv_wp_of_mem hnd hΓ

end

end LeanQbe.T.Examples.Kissat.NvCdcl
