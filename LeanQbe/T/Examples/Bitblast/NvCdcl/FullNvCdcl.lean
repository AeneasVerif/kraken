/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.NvCdcl.Input
public import LeanQbe.T.Examples.Bitblast.NvCdcl.Shard13
public import LeanQbe.T.InlinePlanLemmas
import LeanQbe.T.FlatLemmas

/-!
# Sharded Kernel-Verified `bv2XorTwice` CDCL NV Witness (`Bitblast.NvCdcl.FullNvCdcl`)

Composes the 22 checkpointed `NvKit.Shard` shards (`161,696` IR steps, `<= 14,144` steps/shard,
`<= 3.6 GiB` RSS) with the zero-hypothesis 184-function `bvCdclUTbl_compiles` certificate to
establish a closed, arch-free, `<= std3` CDCL non-vacuity witness for `bv_solve_bytes` on
`bv2XorTwice` (`¬(((x ^ (x <<< 1#2)) ^ (x <<< 1#2)) = x)`, `w = 2`, `184` B, `8,192` B workspace,
`0` `Kissat.Proof.*` / `Bitblast.Proofs.*` imports):

- **`fullBvCdcl_run`**: `USlabRun kbRawMod "bv_solve_bytes" ...` returning `20` (`UNSAT`).
- **Genuine CDCL + DIMACS observables on `Mem 64` (`bvCdcl_counters_of_rel`)**:
  Kissat `M6HdrExt` magic `0x4D36484452455831#64` (`workBase`), `conflicts = 4 ≥ 1` (`hdr + 336`),
  `decisions = 3 ≥ 1` (`workBase + 8`, low 56 bits of `M6W_DR_STATE`), `learned_lits = 4 ≥ 1`
  (`hdr + 344`), `search_ticks = 39` (`hdr + 600`), `probings = 1` (`hdr + 984`),
  `inconsistent = 1` (`hdr + 1024`, set by `kissat_analyze` at level-0 conflict after 3 decisions
  and 4 learned lits), and the exact `135`-byte emitted `p cnf 12 13` DIMACS CNF at
  `bvCdclDimacsPtr`.
- **`bvCdcl_solve_bytes_nv`**: `USlabRun.wp_pin` pinning every `Func.wp` postcondition under any
  `ModuleOk Γ kbRawMod`.
- **`bvCdcl_uSlabRunEnv_witness`, `bvCdcl_uSlabRunEnv_wp`, & `kbPlanMod_moduleOk_uSlabRunEnv`**:
  zero-recomp `ModuleOk` bridge lifting `uSlabRunEnv kbRawMod` onto any plan-inlined
  `(kissatModule.inlinePlan plan).fns ++ bitblastModule.fns` (`KLinked.kbMod`) for dual-arch
  x86-64 / AArch64 `kbCert.host` machine lifts!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.NvCdcl

open Std Std.ExtHashMap Std.Tactic.BVDecide
open LeanQbe.T
open LeanQbe.T.NvKit
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Kissat.NvCdcl
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Src.Full

public section

/-- Typed `bv_solve_bytes` entry arguments for `bv2XorTwice` (`8,192` B work, `fuel = 1024`). -/
@[expose] def bvCdclArgs : Tup Val [i64, i64, i64, i64, i64] :=
  (bvCdclProgPtr, bvCdclProgLen, bvCdclWorkPtr, bvCdclWorkCap, bvCdclFuel, ())

/-- Untyped `Nat` arguments matching `bvCdclArgs` (`TupValRep`). -/
@[expose] def bvCdclUArgs : List Nat :=
  [bvCdclProgPtr.toNat, bvCdclProgLen.toNat, bvCdclWorkPtr.toNat, bvCdclWorkCap.toNat,
    bvCdclFuel.toNat]

/-- Final post-state `WSlab` of `bv_solve_bytes` on `bv2XorTwice` (identical to `shard22Out`). -/
@[expose] def bvCdclOutSlab : WSlab := shard22Out

private theorem shard23_eval :
    interpUMemo 4 bvCdclUTbl [shard22Memo] 533 [] (pushListRev bvCdclUArgs []) uf_517
      bvCdclInitSlab = some ([20], bvCdclOutSlab) := by
  t_kernel_rfl

/-- Top-level checkpointed `USlabRun` certificate for `bv_solve_bytes` on `bv2XorTwice` (`rc = 20`,
`161,696` IR steps across 22 checkpointed shards). -/
theorem fullBvCdcl_run :
    USlabRun kbRawMod "bv_solve_bytes" [i64, i64, i64, i64, i64] [i64]
      bvCdclUArgs bvCdclInitSlab [20] bvCdclOutSlab := by
  refine USlabRun.of_interpUMemo bvCdclUTbl_compiles (cache := [shard22Memo]) (fnId := 517)
    ?_ (by t_kernel_rfl) rfl shard23_eval
  intro e he f as bs hsig
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  subst he
  cases hsig
  exact shard22_run

private theorem bvCdcl_out_base : bvCdclOutSlab.base = bvCdclProgPtr.toNat := by t_kernel_rfl
private theorem bvCdcl_out_len : bvCdclOutSlab.len = 8376 := by t_kernel_rfl

private theorem bvCdcl_out_prog_bytes :
    bvCdclOutSlab.loadBytes bvCdclProgPtr 184 = some bvCdclBytes := by
  t_kernel_rfl

/-- Kernel witness that `bv_dimacs_write` emitted the exact `135`-byte `p cnf 12 13` DIMACS CNF
at `bvCdclDimacsPtr` inside the final slab. -/
theorem bvCdcl_out_dimacs_bytes :
    bvCdclOutSlab.loadBytes bvCdclDimacsPtr 135 = some bvCdclDimacsBytes := by
  t_kernel_rfl

private theorem bvCdcl_load_magic :
    bvCdclOutSlab.load 8 bvCdclWorkBase.toNat = some 0x4D36484452455831 := by
  t_kernel_rfl

private theorem bvCdcl_load_conflicts :
    bvCdclOutSlab.load 8 (bvCdclHdrPtr + 336#64).toNat = some 4 := by
  t_kernel_rfl

private theorem bvCdcl_load_dr_state :
    bvCdclOutSlab.load 8 (bvCdclWorkBase + 8#64).toNat = some 0x8000000000000003 := by
  t_kernel_rfl

private theorem bvCdcl_load_learned_lits :
    bvCdclOutSlab.load 8 (bvCdclHdrPtr + 344#64).toNat = some 4 := by
  t_kernel_rfl

private theorem bvCdcl_load_search_ticks :
    bvCdclOutSlab.load 8 (bvCdclHdrPtr + 600#64).toNat = some 39 := by
  t_kernel_rfl

private theorem bvCdcl_load_probings :
    bvCdclOutSlab.load 8 (bvCdclHdrPtr + 984#64).toNat = some 1 := by
  t_kernel_rfl

private theorem bvCdcl_load_inconsistent :
    bvCdclOutSlab.load 8 (bvCdclHdrPtr + 1024#64).toNat = some 1 := by
  t_kernel_rfl

/-- Extract all concrete Kissat CDCL post-state counters from any `Mem 64` matching
`bvCdclOutSlab`: `M6HdrExt` magic `0x4D36484452455831#64`, `conflicts = 4`, `decisions = 3`,
`learned_lits = 4`, `search_ticks = 39`, `probings = 1`, `inconsistent = 1`. -/
theorem bvCdcl_counters_of_rel {m' : Mem 64} (hm' : bvCdclOutSlab.Rel m') :
    loadVal m' i64 bvCdclWorkBase = some 0x4D36484452455831#64 ∧
    loadVal m' i64 (bvCdclHdrPtr + 336#64) = some 4#64 ∧
    (∃ dr, loadVal m' i64 (bvCdclWorkBase + 8#64) = some dr ∧
      (dr &&& 0x00FFFFFFFFFFFFFF#64) = 3#64) ∧
    loadVal m' i64 (bvCdclHdrPtr + 344#64) = some 4#64 ∧
    loadVal m' i64 (bvCdclHdrPtr + 600#64) = some 39#64 ∧
    loadVal m' i64 (bvCdclHdrPtr + 984#64) = some 1#64 ∧
    loadVal m' i64 (bvCdclHdrPtr + 1024#64) = some 1#64 :=
  ⟨WSlab.loadVal_of_load hm' rfl bvCdcl_load_magic,
   WSlab.loadVal_of_load hm' rfl bvCdcl_load_conflicts,
   ⟨0x8000000000000003#64, WSlab.loadVal_of_load hm' rfl bvCdcl_load_dr_state, by decide⟩,
   WSlab.loadVal_of_load hm' rfl bvCdcl_load_learned_lits,
   WSlab.loadVal_of_load hm' rfl bvCdcl_load_search_ticks,
   WSlab.loadVal_of_load hm' rfl bvCdcl_load_probings,
   WSlab.loadVal_of_load hm' rfl bvCdcl_load_inconsistent⟩

/-- Concrete post-state predicate asserted on `Mem 64` after `bv_solve_bytes` on `bv2XorTwice`. -/
@[expose] def bvCdclPostMem (m' : Mem 64) : Prop :=
  (∀ prog : BVLogicalExpr, BVProg.parse bvCdclBytes = some prog → prog.Unsat) ∧
  (bytes bvCdclProgPtr bvCdclBytes ⋆ region bvCdclWorkPtr bvCdclWorkCap.toNat ⋆ emp) m' ∧
  loadVal m' i64 bvCdclWorkBase = some 0x4D36484452455831#64 ∧
  loadVal m' i64 (bvCdclHdrPtr + 336#64) = some 4#64 ∧
  (∃ dr, loadVal m' i64 (bvCdclWorkBase + 8#64) = some dr ∧
    (dr &&& 0x00FFFFFFFFFFFFFF#64) = 3#64) ∧
  loadVal m' i64 (bvCdclHdrPtr + 344#64) = some 4#64 ∧
  loadVal m' i64 (bvCdclHdrPtr + 600#64) = some 39#64 ∧
  loadVal m' i64 (bvCdclHdrPtr + 984#64) = some 1#64 ∧
  loadVal m' i64 (bvCdclHdrPtr + 1024#64) = some 1#64

theorem bvCdcl_postMem_of_rel {m' : Mem 64} (hm' : bvCdclOutSlab.Rel m') :
    bvCdclPostMem m' := by
  have ⟨hmag, hc, hd, hl, ht, hp, hi⟩ := bvCdcl_counters_of_rel hm'
  exact ⟨fun prog hp' => by rw [bvCdclBytes_parse] at hp'; cases hp'; exact bvCdclExpr_unsat,
    bvCdcl_mem_sep_of_wslab hm' bvCdcl_out_base bvCdcl_out_len bvCdcl_out_prog_bytes,
    hmag, hc, hd, hl, ht, hp, hi⟩

private theorem bvCdclArgs_rep : TupValRep bvCdclArgs bvCdclUArgs :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem bvCdclRets_rep : TupValRep (ts := [i64]) (20#64, ()) [20] :=
  ⟨rfl, rfl⟩

/-- Core IR `Func.wp` pin for `bv_solve_bytes` on `bv2XorTwice`: any valid `Func.wp` postcondition
under `Env.ofModule kbRawMod Γ` MUST hold at `(20#64, m')` with `bvCdclPostMem m'`. -/
theorem bvCdcl_solve_bytes_nv {Γ : Env} (hM : ModuleOk Γ kbRawMod) :
    ∀ (Q : Post [i64]),
      Func.wp (Env.ofModule kbRawMod Γ) Src.Driver.bv_solve_bytes_body
        bvCdclArgs bvCdclMem Q (fun _ _ _ _ => False) →
      ∃ m' : Mem 64, Q (20#64, ()) m' ∧ bvCdclPostMem m' := by
  intro Q hwp
  have hnd : (kbRawMod.fns.map Fn.name).Nodup := (List.nodup_append.mp hM.nodup).1
  obtain ⟨vrets, m', hvr, hm', hQ⟩ :=
    USlabRun.wp_pin hM hnd bvCdclSolveBytesFn_mem_kbRaw fullBvCdcl_run bvCdclArgs_rep
      bvCdclInitSlab_rel hwp
  have hreq : vrets = (20#64, ()) := TupValRep.inj hvr bvCdclRets_rep
  subst hreq
  exact ⟨m', hQ, bvCdcl_postMem_of_rel hm'⟩

/-- `uSlabRunEnv` witness for `bv_solve_bytes` on `bv2XorTwice` ready for dual-arch x64/Arm64
`kbCert.host` machine lifts. -/
theorem bvCdcl_uSlabRunEnv_witness :
    uSlabRunEnv kbRawMod "bv_solve_bytes" [i64, i64, i64, i64, i64] [i64]
      bvCdclArgs bvCdclMem
      (fun rets m' => rets = (20#64, ()) ∧ bvCdclPostMem m')
      (fun _ _ _ _ => False) :=
  uSlabRunEnv_of_run_q bvCdclArgs_rep bvCdclRets_rep bvCdclInitSlab_rel fullBvCdcl_run _
    (fun _ hm' => ⟨rfl, bvCdcl_postMem_of_rel hm'⟩)
    (fun _ _ _ _ => False)

/-- Direct `uSlabRunEnv_wp_of_mem` completeness instantiation for `kbRawMod`. -/
theorem bvCdcl_uSlabRunEnv_wp {Γ : Env} (hnd : (kbRawMod.fns.map Fn.name).Nodup)
    (hΓ : ∀ f as bs xs m P E,
      uSlabRunEnv kbRawMod f as bs xs m P E → Γ f as bs xs m P E) :
    ∀ fn ∈ kbRawMod.fns, ∀ xs m Q X,
      uSlabRunEnv kbRawMod fn.name fn.as fn.rs xs m Q X → Func.wp Γ fn.body xs m Q X :=
  uSlabRunEnv_wp_of_mem hnd hΓ

private theorem kbRawMod_fns_nodup {Γ₀ : Env} (hK : ModuleOk Γ₀ kissatModule) :
    (kbRawMod.fns.map Fn.name).Nodup := by
  have hndK : (kissatModule.fns.map Fn.name).Nodup := (List.nodup_append.mp hK.nodup).1
  have hndB : (bitblastModule.fns.map Fn.name).Nodup := by
    have hchk := bitblastModule_checkAcyclic
    simp only [Module.checkAcyclic, Bool.and_eq_true] at hchk
    exact (List.nodup_append.mp (Module.namesNodup_of_checkNamesNodup hchk.1)).1
  change ((kissatModule.fns ++ bitblastModule.fns).map Fn.name).Nodup
  rw [List.map_append, List.nodup_append]
  exact ⟨hndK, hndB, fun a ha b hb hab => bb_names_disj_kissat b hb (hab ▸ ha)⟩

/-- Zero-recompilation `ModuleOk` lift: for ANY `plan : InlPlan`, the plan-inlined linked module
`(kissatModule.inlinePlan plan).fns ++ bitblastModule.fns` (`KLinked.kbMod`) satisfies
`ModuleOk` under `Env.linkUnion (kissatModule.inlinePlan plan) (uSlabRunEnv kbRawMod)
bitblastModule (uSlabRunEnv kbRawMod)` (`<= std3`, `0` `Kissat.Proof.*` / `Bitblast.Proofs.*`). -/
theorem kbPlanMod_moduleOk_uSlabRunEnv {Γ₀ : Env} (hK : ModuleOk Γ₀ kissatModule)
    (plan : InlPlan) :
    ModuleOk
      (Env.linkUnion (kissatModule.inlinePlan plan) (uSlabRunEnv kbRawMod)
        bitblastModule (uSlabRunEnv kbRawMod))
      { fns := (kissatModule.inlinePlan plan).fns ++ bitblastModule.fns,
        externs := [], exits := [] } := by
  have hndRaw : (kbRawMod.fns.map Fn.name).Nodup := kbRawMod_fns_nodup hK
  have hwpRaw := uSlabRunEnv_wp_of_mem hndRaw (fun _ _ _ _ _ _ _ h => h)
  have hOkK : ModuleOk (uSlabRunEnv kbRawMod) kissatModule :=
    ⟨hK.nodup, fun pre fn post hsp =>
      have h0 := hK.fnsOk pre fn post hsp
      ⟨h0.1, h0.2.1, fun xs m Q X hu =>
        hwpRaw fn (List.mem_append_left _ (hsp ▸ List.mem_append_right _ List.mem_cons_self))
          xs m Q X hu⟩⟩
  have hOkKInl : ModuleOk (uSlabRunEnv kbRawMod) (kissatModule.inlinePlan plan) :=
    Module.inlinePlan_ok plan hOkK
  have hOkB : ModuleOk (uSlabRunEnv kbRawMod) bitblastModule :=
    Module.moduleOk_of_checkAcyclic bitblastModule_checkAcyclic bitblastModule_wf
      (fun fn hfn xs m Q X hu => hwpRaw fn (List.mem_append_right _ hfn) xs m Q X hu)
  have hDisj : ∀ s ∈ bitblastModule.fns.map Fn.name,
      s ∉ (kissatModule.inlinePlan plan).names := by
    intro s hs hmem
    rw [Module.inlinePlan_names] at hmem
    change s ∈ kissatModule.fns.map Fn.name ++ [].map Extern.name at hmem
    rw [List.map_nil, List.append_nil] at hmem
    exact bb_names_disj_kissat s hs hmem
  have hExtSub : ∀ s ∈ bitblastModule.externs.map Extern.sig,
      s ∈ (kissatModule.inlinePlan plan).sigs := by
    intro s hs
    simp only [bitblastModule, bitblastExterns, List.map_cons, List.map_nil, Extern.sig,
      List.mem_cons, List.not_mem_nil, or_false] at hs
    subst hs
    rw [Module.inlinePlan_sigs]
    let kFn : Fn :=
      ⟨"kissat_solve_bytes", [i64, i64, i64, i64, i64], [i64],
        LeanQbe.T.Examples.Kissat.Src.Search.kissat_solve_bytes_body⟩
    have hkMem : kFn ∈ kissatModule.fns :=
      mem_of_Search kFn
        (List.mem_of_getElem? (rfl : LeanQbe.T.Examples.Kissat.Src.Search.fns[4]? = some kFn))
    exact List.mem_append_left _ (List.mem_map.mpr ⟨kFn, hkMem, rfl⟩)
  exact ModuleOk.link hOkKInl hOkB rfl rfl hDisj hExtSub (fun _ _ _ _ _ _ h => h)

end

end LeanQbe.T.Examples.Bitblast.NvCdcl
