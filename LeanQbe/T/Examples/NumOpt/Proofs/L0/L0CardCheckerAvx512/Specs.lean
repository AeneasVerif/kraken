/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Src.L0.L0CardCheckerAvx512
public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.Specs
public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.DepthPsdSpecs
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Frontend.C0.ProjectElab
meta import LeanQbe.T.Frontend.C0.ProjectElab

/-!
# `NumOpt.Proofs.L0CardCheckerAvx512.Specs`: Hoisted Specs for `bwen_l0_card_checker_avx512.h`

Reuses all canonical `L0C1` specs, layouts, and byte witnesses directly from
`Proofs.L0CardChecker.Specs` while exposing the `26` functions of `bwen_l0_card_checker_avx512.h`
(`l0c1_dot4_tile_v8`, the `24` shared `l0c1_*` / `bwen_l0_card_check_bytes` fns, and the EVEX-512
`bwen_l0_card_check_v8_bytes` entrypoint) on top of `l0c1Iv64Specs` (`18` fns, `44` total).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0CardCheckerAvx512.Specs

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.L0CardCheckerAvx512
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.DepthPsdSpecs

@[expose] public section

def l0CardCheckerAvx512Fns : List Fn :=
  [l0c1_dot4_tile_v8,
   l0c1_prob_bytes_size, l0c1_parse_prob_bytes, l0c1_work_bytes, l0c1_validate_prob,
   l0c1_half_conj_hi, l0c1_coord_conj_hi, l0c1_sparse_primal_upper, l0c1_pool_insert,
   l0c1_dot4_tile, l0c1_tile_prep, l0c1_tile_col_step, l0c1_check_dual_tile,
   l0c1_eval_cj_top, l0c1_apply_screen_ops, l0c1_screen_top,
   l0c1_mc_prep_cuts, l0c1_mc_fill_cj, l0c1_step_multicut,
   l0c1_step_branch, l0c1_step_sos1, l0c1_step_infeas_collapse,
   l0c1_step_buffer_leaf, l0c1_obbt_check_nonneg, l0c1_obbt_dual_radius,
   l0c1_obbt_apply_kkt, l0c1_step_obbt_kkt,
   l0c1_step_obbt, l0c1_certify_unseen_x, l0c1_init_root_node, l0c1_step_frontier_defer,
   l0c1_psd_extra_bytes, l0c1_psd_init, l0c1_coord_conj_hi_rho, l0c1_psd_check_sdd,
   l0c1_step_node_psd, l0c1_psd_fill_cj, l0c1_psd_finish_prune,
   l0c1_replay_stream, bwen_l0_card_check_bytes,
   bwen_l0_card_check_v8_bytes]

def l0CardCheckerAvx512Specs : List SpecEntry :=
  [⟨"l0c1_dot4_tile_v8", [i64, i64, i64, i64, i64], [], l0c1Dot4TileSpec, true⟩] ++
  l0CardCheckerSpecs ++
  [⟨"bwen_l0_card_check_v8_bytes", [i64, i64, i64, i64, i64, i64], [i64],
      bwenL0CardCheckBytesSpec, true⟩]

def bwenL0CardCheckerAvx512Specs : List SpecEntry :=
  l0c1Iv64Specs ++ l0CardCheckerAvx512Specs

def bwenL0CardCheckerAvx512Env : Env :=
  Env.ofTable bwenL0CardCheckerAvx512Specs

end

public theorem l0CardCheckerAvx512Specs_sigs :
    l0CardCheckerAvx512Specs.map SpecEntry.sig = l0CardCheckerAvx512Fns.map Fn.sig := rfl

public theorem bwenL0CardCheckerAvx512Fns_eq :
    Src.L0CardCheckerAvx512.bwenL0CardCheckerAvx512Mod.fns =
      iv64Fns ++ l0CardCheckerAvx512Fns := by
  c0_kernel_rfl

public theorem bwenL0CardCheckerAvx512Specs_sigs :
    bwenL0CardCheckerAvx512Specs.map SpecEntry.sig =
      Src.L0CardCheckerAvx512.bwenL0CardCheckerAvx512Mod.fns.map Fn.sig := by
  rw [bwenL0CardCheckerAvx512Fns_eq]
  simp only [bwenL0CardCheckerAvx512Specs, List.map_append, l0c1Iv64Specs_sigs,
    l0CardCheckerAvx512Specs_sigs]

public theorem bwenL0CardCheckerAvx512Specs_names :
    bwenL0CardCheckerAvx512Specs.map SpecEntry.name =
      Src.L0CardCheckerAvx512.bwenL0CardCheckerAvx512Mod.fns.map Fn.name :=
  names_eq_of_sigs_eq bwenL0CardCheckerAvx512Specs_sigs

public theorem bwenL0CardCheckerAvx512Mod_checkAcyclicTrie :
    Src.L0CardCheckerAvx512.bwenL0CardCheckerAvx512Mod.checkAcyclicTrie = true := by
  t_kernel_rfl

public theorem bwenL0CardCheckerAvx512Mod_allWf :
    AllFns Fn.Wf Src.L0CardCheckerAvx512.bwenL0CardCheckerAvx512Mod.fns :=
  allFns_of_mem Src.L0CardCheckerAvx512.fns_wf

public theorem bwenL0CardCheckerAvx512Specs_nodup :
    (bwenL0CardCheckerAvx512Specs.map SpecEntry.name).Nodup :=
  nodup_of_checkAcyclicTrie bwenL0CardCheckerAvx512Mod_checkAcyclicTrie
    bwenL0CardCheckerAvx512Specs_names

public theorem bwenL0CardCheckerAvx512Env_sat :
    bwenL0CardCheckerAvx512Env.Sat bwenL0CardCheckerAvx512Specs :=
  Env.Sat.ofTable bwenL0CardCheckerAvx512Specs_nodup (fun _ h => h)

public theorem bwenL0CardCheckerAvx512Env_has_check_v8_bytes :
    bwenL0CardCheckerAvx512Env.Has "bwen_l0_card_check_v8_bytes"
      bwenL0CardCheckBytesSpec :=
  Env.Sat.has
    (e := ⟨"bwen_l0_card_check_v8_bytes", [i64, i64, i64, i64, i64, i64], [i64],
      bwenL0CardCheckBytesSpec, true⟩)
    bwenL0CardCheckerAvx512Env_sat
    (by simp [bwenL0CardCheckerAvx512Specs, l0CardCheckerAvx512Specs]) (by xfree)

end LeanQbe.T.Examples.NumOpt.Proofs.L0CardCheckerAvx512.Specs
