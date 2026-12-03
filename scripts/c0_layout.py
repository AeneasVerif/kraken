#!/usr/bin/env python3
"""Per-function C0 Spec/Proofs layout & legacy-debt guard across all 7 C0 scopes.

Implements:
  - 7-scope registry (`KISSAT`, `ARISCA`, `BITBLAST`, `LCNF_RUNTIME`,
    `LRATBYTES`, `CEC`, `VIBESAT`) with lazy per-subsystem C-fn extraction.
  - Rules R1-R9 for `<root>/Spec/` and `<root>/Proofs/` modules.
  - Rules R10-R11 for legacy-LOC ratchet (`scripts/c0_legacy_baseline.json`)
    and ported-function WP lock.
  - CLI subcommands: `audit` (`--all` / `--scope`), `baseline` (`--write`,
    `--prune`, `--allow-growth`), and `preflight` (`--base`).
"""

from __future__ import annotations

import argparse
import json
import re
import subprocess
import sys
from collections.abc import Iterable, Mapping
from dataclasses import dataclass, field
from pathlib import Path

_SCRIPTS_DIR = Path(__file__).resolve().parent
if str(_SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(_SCRIPTS_DIR))

from lean_imports import (  # noqa: E402
    END_SCOPE_RE,
    MUTUAL_OPEN_RE,
    NS_OPEN_RE,
    SEC_OPEN_RE,
    TOP_DECL_RE,
    is_kraken_path,
    parse_imports_text,
    strip_lean_code,
)

BASELINE_REL_PATH = "scripts/c0_legacy_baseline.json"
LEGACY_GROWTH_TRAILER_RE = re.compile(r"^C0-Legacy-Growth:\s*\S+", re.MULTILINE)

PUBLIC_SECTION_RE = re.compile(r"^(?:@\[[^\]]*\]\s+)*public\s+section(?:\s|$)")
GRAB_BAG_SPEC_NAME_RE = re.compile(r"^(?:Specs?|Contracts|All)[0-9]*\.lean$", re.IGNORECASE)
C_FN_STEM_RE = re.compile(r"^(?!wp_|spec_|contracts_)[a-z][a-z0-9_]*$")
PROOFS_LOWER_STEM_RE = re.compile(r"^(?!wp_|spec_|contracts_)[a-z][A-Za-z0-9_]*$")
THIN_WRAPPER_SUFFIXES: tuple[str, ...] = (
    "impl", "core", "aux", "helper", "wrapper", "inner", "raw", "fast", "level",
)
DEF_START_RE = re.compile(
    r"^(?:@\[[^\]]*\]\s+)*(?:(?:public|private|protected|noncomputable|unsafe|"
    r"partial|local|scoped|meta|nonrec)\s+)*(?:def|abbrev)\b(?:\s+([^\s:({\[<\"|]+))?"
)
SPEC_TYPE_AFTER_COLON_RE = re.compile(r"\s*(?:[A-Za-z_][A-Za-z0-9_.]*\.)?Spec(?:\s|\[|$)")

FC_TACTIC_RE = re.compile(
    r"\b(?:fsteps(?:_nogrp)?|fstep|fframe|ftactic)\b|^\s*(?:·\s*)?framecalc\b",
    re.MULTILINE,
)
FC_CHECK_TRUE_RE = re.compile(
    r"^\s*set_option\s+framecalc\.check\s+true\b(?!\s+in\b)",
    re.MULTILINE,
)
FC_CHECK_FALSE_RE = re.compile(r"\bset_option\s+framecalc\.check\s+false\b")

WP_THM_START_RE = re.compile(
    r"^(?:@\[[^\]]*\]\s+)*"
    r"(?P<mods>(?:(?:public|private|protected|noncomputable|unsafe|local|scoped|meta|nonrec)\s+)*)"
    r"(?:theorem|lemma)\s+(?P<name>[A-Za-z0-9_'.]+_wp)\b"
)
SCC_PRAGMA_RE = re.compile(r"^\s*--\s*c0-scc:\s*(.+)$", re.MULTILINE)

_C_TYPE_RE = (
    r"(?:static\s+)?(?:inline\s+)?(?:const\s+)?"
    r"(?:unsigned\s+|signed\s+|struct\s+)?[A-Za-z_][A-Za-z0-9_]*(?:\s*\*+\s*|\s+)"
)
C_FN_DEF_RE = re.compile(
    r"^\s*" + _C_TYPE_RE + r"\**\s*([A-Za-z_][A-Za-z0-9_]*)\s*\(([^;{}]*)\)\s*\{",
    re.MULTILINE,
)
LRAT_FN_RE = re.compile(r'⟨\s*"([A-Za-z_][A-Za-z0-9_]*)"\s*,')
C_KEYWORDS: frozenset[str] = frozenset({
    "if", "while", "for", "switch", "return", "sizeof", "do", "else",
})


@dataclass(frozen=True)
class C0Scope:
    """Layout, source-universe, legacy-debt, and grandfather config for one C0 scope."""

    name: str
    root: str
    mod_prefix: str
    src_map: Mapping[str, tuple[str, ...]]
    legacy_globs: tuple[str, ...]
    legacy_import_re: re.Pattern[str]
    legacy_label: str
    src_dir: str | None = None
    exempt_spec_top: frozenset[str] = frozenset({"HdrRecord", "HdrFrame", "Ref"})
    exempt_spec_grab_bag: frozenset[str] = frozenset()
    lib_subsys: frozenset[str] = frozenset({"Lib", "Ref"})
    gf_public_section: frozenset[str] = frozenset()
    gf_spec_base_defs: Mapping[str, frozenset[str]] = field(default_factory=dict)
    gf_fc_check_off: frozenset[str] = frozenset()
    gf_spec_fn_universe: frozenset[str] = frozenset()
    gf_proofs_fn_home: frozenset[str] = frozenset()
    gf_hub_imports: Mapping[str, frozenset[str]] = field(default_factory=dict)
    gf_ported_lock: Mapping[str, frozenset[str]] = field(default_factory=dict)


# TODO: remove grandfathered Proofs/ files once refactored from `public section` to `public theorem`.
KISSAT_GF_PUBLIC_SECTION: frozenset[str] = frozenset({
    "LeanQbe/T/Examples/Kissat/Proofs/Config.lean",
    "LeanQbe/T/Examples/Kissat/Proofs/Config/Basic.lean",
    "LeanQbe/T/Examples/Kissat/Proofs/Config/kissat_config_flag.lean",
    "LeanQbe/T/Examples/Kissat/Proofs/Config/kissat_config_get.lean",
    "LeanQbe/T/Examples/Kissat/Proofs/Config/kissat_config_has_id.lean",
    "LeanQbe/T/Examples/Kissat/Proofs/Config/kissat_config_masks.lean",
    "LeanQbe/T/Examples/Kissat/Proofs/Config/kissat_config_presets.lean",
    "LeanQbe/T/Examples/Kissat/Proofs/Config/kissat_config_restartint.lean",
    "LeanQbe/T/Examples/Kissat/Proofs/Config/kissat_config_stable.lean",
    "LeanQbe/T/Examples/Kissat/Proofs/Config/kissat_config_target.lean",
    "LeanQbe/T/Examples/Kissat/Proofs/Config/kissat_set_configuration.lean",
    "LeanQbe/T/Examples/Kissat/Proofs/Lib/ContractLemmas.lean",
    "LeanQbe/T/Examples/Kissat/Proofs/Lib/SubsystemCert.lean",
    "LeanQbe/T/Examples/Kissat/Proofs/Dimacs.lean",
    "LeanQbe/T/Examples/Kissat/Proofs/Dimacs/Basic.lean",
    "LeanQbe/T/Examples/Kissat/Proofs/Dimacs/kissat_check_model.lean",
    "LeanQbe/T/Examples/Kissat/Proofs/Dimacs/kissat_is_digit.lean",
    "LeanQbe/T/Examples/Kissat/Proofs/Dimacs/kissat_is_ws.lean",
    "LeanQbe/T/Examples/Kissat/Proofs/Dimacs/kissat_next_lit.lean",
    "LeanQbe/T/Examples/Kissat/Proofs/Dimacs/kissat_parse_header.lean",
    "LeanQbe/T/Examples/Kissat/Proofs/Dimacs/kissat_read_nat.lean",
    "LeanQbe/T/Examples/Kissat/Proofs/Dimacs/kissat_skip_clause.lean",
    "LeanQbe/T/Examples/Kissat/Proofs/Dimacs/kissat_skip_ws1.lean",
    "LeanQbe/T/Examples/Kissat/Proofs/Dimacs/kissat_skip_ws_comments.lean",
})

KISSAT_GF_SPEC_BASE_DEFS: dict[str, frozenset[str]] = {}

# Seeded at refs/heads/leanqbe/main @ 28b34ff3; shrink-only (touching requires flipping to `true`).
KISSAT_GF_FC_CHECK_OFF: frozenset[str] = frozenset({
    "LeanQbe/T/Examples/Kissat/Proofs/Arena/kissat_allocate_clause.lean",
    "LeanQbe/T/Examples/Kissat/Proofs/Config/kissat_config_flag.lean",
    "LeanQbe/T/Examples/Kissat/Proofs/Config/kissat_config_has_id.lean",
    "LeanQbe/T/Examples/Kissat/Proofs/Config/kissat_config_masks.lean",
    "LeanQbe/T/Examples/Kissat/Proofs/Config/kissat_config_restartint.lean",
    "LeanQbe/T/Examples/Kissat/Proofs/Config/kissat_config_stable.lean",
    "LeanQbe/T/Examples/Kissat/Proofs/Config/kissat_config_target.lean",
    "LeanQbe/T/Examples/Kissat/Proofs/Config/kissat_set_configuration.lean",
    "LeanQbe/T/Examples/Kissat/Proofs/Dimacs/kissat_is_digit.lean",
    "LeanQbe/T/Examples/Kissat/Proofs/Dimacs/kissat_is_ws.lean",
    "LeanQbe/T/Examples/Kissat/Proofs/Dimacs/kissat_read_nat.lean",
    "LeanQbe/T/Examples/Kissat/Proofs/Dimacs/kissat_skip_ws1.lean",
    "LeanQbe/T/Examples/Kissat/Proofs/Extend/kissat_extend.lean",
    "LeanQbe/T/Examples/Kissat/Proofs/Internal/kissat_zero_tables_part2.lean",
    "LeanQbe/T/Examples/Kissat/Proofs/Minimize/kissat_shrink_and_minimize_impl.lean",
    "LeanQbe/T/Examples/Kissat/Proofs/Minimize/kissat_shrink_lower_literal.lean",
    "LeanQbe/T/Examples/Kissat/Proofs/Reduce/kissat_reducible_less.lean",
    "LeanQbe/T/Examples/Kissat/Proofs/Reduce/kissat_reducible_sift.lean",
    "LeanQbe/T/Examples/Kissat/Proofs/Reduce/kissat_sort_reducibles.lean",
})

# Wave 0 Config grouped the 5 mask/preset accessors before per-fn enforcement.
KISSAT_GF_SPEC_FN_UNIVERSE: frozenset[str] = frozenset({
    "LeanQbe/T/Examples/Kissat/Spec/Config/kissat_config_masks.lean",
    "LeanQbe/T/Examples/Kissat/Spec/Config/kissat_config_presets.lean",
})
KISSAT_GF_PROOFS_FN_HOME: frozenset[str] = frozenset({
    "LeanQbe/T/Examples/Kissat/Proofs/Config/kissat_config_masks.lean",
    "LeanQbe/T/Examples/Kissat/Proofs/Config/kissat_config_presets.lean",
})

# Landed in fc-w5-lucky (28b34ff3) before R9 one-way hub check existed.
KISSAT_GF_HUB_IMPORTS: dict[str, frozenset[str]] = {
    "LeanQbe/T/Examples/Kissat/Proofs/Lucky/Basic.lean": frozenset({
        "LeanQbe.T.Examples.Kissat.Spec.Lucky",
        "LeanQbe.T.Examples.Kissat.Spec.Analyze",
    }),
}

# Pre-existing legacy Wp files not yet retired after Reduce / Forward Proofs landed.
KISSAT_GF_PORTED_LOCK: dict[str, frozenset[str]] = {
    "LeanQbe/T/Examples/Kissat/Proof/Reduce/WpLessSift.lean": frozenset({
        "kissat_reducible_less_wp",
        "kissat_reducible_sift_wp",
    }),
    "LeanQbe/T/Examples/Kissat/Proof/Reduce/WpPurge.lean": frozenset({
        "kissat_reduce_purge_wp",
    }),
    "LeanQbe/T/Examples/Kissat/Proof/Reduce/WpReduce.lean": frozenset({
        "kissat_reduce_wp",
    }),
    "LeanQbe/T/Examples/Kissat/Proof/Reduce/WpSort.lean": frozenset({
        "kissat_sort_reducibles_wp",
    }),
    "LeanQbe/T/Examples/Kissat/Proof/Forward/Wp0.lean": frozenset({
        "kissat_remove_duplicated_binaries_wp",
        "kissat_forward_flush_large_wp",
    }),
    "LeanQbe/T/Examples/Kissat/Proof/Forward/Wp1b.lean": frozenset({
        "kissat_forward_dense_roundtrip_wp",
    }),
    "LeanQbe/T/Examples/Kissat/Proof/Forward/Wp1c.lean": frozenset({
        "kissat_forward_reconnect_irredundant_wp",
    }),
    "LeanQbe/T/Examples/Kissat/Proof/Forward/Wp2a.lean": frozenset({
        "kissat_forward_scan_literal_wp",
        "kissat_forward_connect_subsumer_wp",
    }),
    "LeanQbe/T/Examples/Kissat/Proof/Forward/Wp2b.lean": frozenset({
        "kissat_forward_collect_and_sort_wp",
    }),
    "LeanQbe/T/Examples/Kissat/Proof/Forward/Wp3.lean": frozenset({
        "kissat_forward_check_clause_wp",
    }),
    "LeanQbe/T/Examples/Kissat/Proof/Forward/Wp4.lean": frozenset({
        "kissat_forward_subsume_during_elimination_wp",
    }),
    # Sweep legacy WP proofs kept untouched while waved-s2345-bcp finishes; retire on follow-up:
    "LeanQbe/T/Examples/Kissat/Proof/Sweep/WpCands.lean": frozenset({
        "kissat_sweep_candidate_sift_wp",
        "kissat_sweep_collect_candidates_wp",
    }),
    "LeanQbe/T/Examples/Kissat/Proof/Sweep/WpCone.lean": frozenset({
        "kissat_sweep_add_cone_wp",
    }),
    "LeanQbe/T/Examples/Kissat/Proof/Sweep/WpDriver.lean": frozenset({
        "kissat_sweep_variables_wp",
    }),
    "LeanQbe/T/Examples/Kissat/Proof/Sweep/WpDriver0.lean": frozenset({
        "kissat_sweep_backbone_units_wp",
        "kissat_sweep_variable_wp",
        "kissat_sweep_wp",
    }),
    "LeanQbe/T/Examples/Kissat/Proof/Sweep/WpDriver1.lean": frozenset({
        "kissat_sweep_equivalence_classes_wp",
    }),
    "LeanQbe/T/Examples/Kissat/Proof/Sweep/WpEls0.lean": frozenset({
        "kissat_sweep_substitute_arena_wp",
    }),
    "LeanQbe/T/Examples/Kissat/Proof/Sweep/WpEls1.lean": frozenset({
        "kissat_sweep_substitute_literal_wp",
        "kissat_sweep_dense_substitute_wp",
    }),
    "LeanQbe/T/Examples/Kissat/Proof/Sweep/WpPart0.lean": frozenset({
        "kissat_sweep_rearm_wp",
        "kissat_sweep_build_partition_table_wp",
        "kissat_sweep_extract_partition_table_wp",
    }),
    "LeanQbe/T/Examples/Kissat/Proof/Sweep/WpPart1.lean": frozenset({
        "kissat_sweep_refine_partition_wp",
    }),
    "LeanQbe/T/Examples/Kissat/Proof/Sweep/WpSim.lean": frozenset({
        "kissat_sweep_refine_signatures_wp",
        "kissat_sweep_randomize_phases_wp",
        "kissat_sweep_solve_wp",
        "kissat_sweep_flip_round_wp",
        "kissat_sweep_simulate_wp",
    }),
    "LeanQbe/T/Examples/Kissat/Proof/Eliminate/Wp0.lean": frozenset({
        "kissat_bve_collect_occurrences_wp",
        "kissat_bve_extend_need_wp",
        "kissat_bve_weaken_clauses_wp",
        "kissat_bve_weaken_unit_wp",
    }),
    "LeanQbe/T/Examples/Kissat/Proof/Eliminate/Wp0b.lean": frozenset({
        "kissat_generate_resolvent_pair_wp",
    }),
    "LeanQbe/T/Examples/Kissat/Proof/Eliminate/Wp1.lean": frozenset({
        "kissat_bve_commit_resolvents_wp",
    }),
    "LeanQbe/T/Examples/Kissat/Proof/Eliminate/Wp2.lean": frozenset({
        "kissat_eliminate_variable_wp",
    }),
    "LeanQbe/T/Examples/Kissat/Proof/Eliminate/Wp3.lean": frozenset({
        "kissat_eliminate_variable_score_wp",
        "kissat_elim_heap_up_wp",
        "kissat_elim_heap_down_wp",
        "kissat_elim_heap_push_wp",
        "kissat_elim_heap_pop_wp",
        "kissat_elim_collect_neighbors_wp",
    }),
    "LeanQbe/T/Examples/Kissat/Proof/Eliminate/Wp4.lean": frozenset({
        "kissat_eliminate_variables_wp",
        "kissat_has_elim_candidates_wp",
        "kissat_eliminate_wp",
    }),
    "LeanQbe/T/Examples/Kissat/Proof/Vivify/WpCollect.lean": frozenset({
        "kissat_vivify_tier_match_wp",
        "kissat_vivify_clear_tier_wp",
        "kissat_vivify_collect_wp",
    }),
    "LeanQbe/T/Examples/Kissat/Proof/Vivify/WpCore.lean": frozenset({
        "kissat_vivify_unreason_wp",
        "kissat_vivify_watch_rank_wp",
        "kissat_vivify_best_watch_wp",
        "kissat_vivify_mark_garbage_wp",
        "kissat_vivify_subsumes_binary_wp",
        "kissat_vivify_subsumes_clause_wp",
        "kissat_recompute_and_promote_wp",
    }),
    "LeanQbe/T/Examples/Kissat/Proof/Vivify/WpCounts.lean": frozenset({
        "kissat_vivify_best_implied_wp",
        "kissat_vivify_reestablish_wp",
        "kissat_vivify_instantiate_check_wp",
        "kissat_vivify_sift_counts_wp",
        "kissat_vivify_sort_by_counts_wp",
    }),
    "LeanQbe/T/Examples/Kissat/Proof/Vivify/WpSortFid.lean": frozenset({
        "kissat_vivify_sort_sift_wp",
        "kissat_vivify_sort_schedule_wp",
    }),
    "LeanQbe/T/Examples/Kissat/Proof/Vivify/WpClause.lean": frozenset({
        "kissat_vivify_has_root_lit_wp",
        "kissat_vivify_root_simplify_wp",
        "kissat_vivify_reuse_prefix_wp",
        "kissat_vivify_clause_wp",
    }),
    "LeanQbe/T/Examples/Kissat/Proof/Vivify/WpCommit.lean": frozenset({
        "kissat_vivify_commit_wp",
    }),
    "LeanQbe/T/Examples/Kissat/Proof/Vivify/WpDeduce.lean": frozenset({
        "kissat_vivify_deduce_wp",
    }),
    "LeanQbe/T/Examples/Kissat/Proof/Vivify/WpFinish.lean": frozenset({
        "kissat_vivify_finish_wp",
    }),
    "LeanQbe/T/Examples/Kissat/Proof/Vivify/WpInst.lean": frozenset({
        "kissat_vivify_instantiate_wp",
    }),
    "LeanQbe/T/Examples/Kissat/Proof/Vivify/WpSimplify.lean": frozenset({
        "kissat_vivify_simplify_wp",
    }),
    "LeanQbe/T/Examples/Kissat/Proof/Vivify/WpTop.lean": frozenset({
        "kissat_vivify_tier_wp",
        "kissat_vivify_wp",
    }),
    # Pre-existing legacy Wp files not yet retired after Deduce Proofs land.
    "LeanQbe/T/Examples/Kissat/Proof/Deduce/WpAnalyzeLitClear.lean": frozenset({
        "kissat_analyze_literal_wp",
        "kissat_reset_analyzed_wp",
        "kissat_on_the_fly_subsume_wp",
    }),
    "LeanQbe/T/Examples/Kissat/Proof/Deduce/WpAnalyzeRsn.lean": frozenset({
        "kissat_analyze_reason_wp",
    }),
    "LeanQbe/T/Examples/Kissat/Proof/Deduce/WpOtfsBin.lean": frozenset({
        "kissat_binary_on_the_fly_strengthen_wp",
    }),
    "LeanQbe/T/Examples/Kissat/Proof/Deduce/WpOtfsLarge2b.lean": frozenset({
        "kissat_large_on_the_fly_strengthen_wp",
    }),
    # Pre-existing legacy Wp files not yet retired after Watch Proofs land.
    "LeanQbe/T/Examples/Kissat/Proof/Watch/Wp0.lean": frozenset({
        "kissat_vector_sift_wp",
    }),
    "LeanQbe/T/Examples/Kissat/Proof/Watch/Wp1.lean": frozenset({
        "kissat_vector_radix_sort_wp",
    }),
    "LeanQbe/T/Examples/Kissat/Proof/Watch/Wp2.lean": frozenset({
        "kissat_defrag_vectors_impl_wp",
        "kissat_defrag_vectors_wp",
    }),
    "LeanQbe/T/Examples/Kissat/Proof/Watch/Wp3.lean": frozenset({
        "kissat_push_watch_slow_wp",
    }),
    "LeanQbe/T/Examples/Kissat/Proof/Watch/Wp4.lean": frozenset({
        "kissat_push_watch_impl_wp",
        "kissat_push_watch_wp",
    }),
    "LeanQbe/T/Examples/Kissat/Proof/Watch/Wp5.lean": frozenset({
        "kissat_pop_watch_wp",
        "kissat_unwatch_large_wp",
        "kissat_has_binary_wp",
    }),
    "LeanQbe/T/Examples/Kissat/Proof/Watch/Wp6.lean": frozenset({
        "kissat_remove_binary_watch_wp",
        "kissat_delete_binary_wp",
    }),
    "LeanQbe/T/Examples/Kissat/Proof/Watch/Wp7.lean": frozenset({
        "kissat_has_ternary_wp",
    }),
    "LeanQbe/T/Examples/Kissat/Proof/Watch/Wp7a.lean": frozenset({
        "kissat_sort_binary_watches_wp",
        "kissat_prioritize_binaries_wp",
    }),
    "LeanQbe/T/Examples/Kissat/Proof/Watch/Wp8.lean": frozenset({
        "kissat_factor_unwatch_large_wp",
        "kissat_factor_flush_large_wp",
    }),
    # Pre-existing legacy Wp files not yet retired after Congruence Proofs land.
    "LeanQbe/T/Examples/Kissat/Proof/Congruence/WpBin0.lean": frozenset({
        "kissat_congruence_match_binary_wp",
        "kissat_congruence_count_binaries_wp",
        "kissat_congruence_extract_binaries_wp",
    }),
    "LeanQbe/T/Examples/Kissat/Proof/Congruence/WpBin1.lean": frozenset({
        "kissat_congruence_find_units_equivs_wp",
    }),
    "LeanQbe/T/Examples/Kissat/Proof/Congruence/WpCore.lean": frozenset({
        "kissat_congruence_find_wp",
        "kissat_congruence_merge_wp",
        "kissat_congruence_mark_trail_wp",
        "kissat_congruence_unit_fold_wp",
        "kissat_congruence_equiv_fold_wp",
    }),
    "LeanQbe/T/Examples/Kissat/Proof/Congruence/WpDense.lean": frozenset({
        "kissat_congruence_wp",
    }),
    "LeanQbe/T/Examples/Kissat/Proof/Congruence/WpEnqVar.lean": frozenset({
        "kissat_congruence_enqueue_var_wp",
    }),
    "LeanQbe/T/Examples/Kissat/Proof/Congruence/WpEvalGate.lean": frozenset({
        "kissat_congruence_eval_gate_wp",
    }),
    "LeanQbe/T/Examples/Kissat/Proof/Congruence/WpExtractFid1.lean": frozenset({
        "kissat_congruence_extract_gates_wp",
    }),
    "LeanQbe/T/Examples/Kissat/Proof/Congruence/WpExtractFidA.lean": frozenset({
        "kissat_congruence_extract_and_clause_wp",
    }),
    "LeanQbe/T/Examples/Kissat/Proof/Congruence/WpFwdSubsume.lean": frozenset({
        "kissat_congruence_forward_subsume_wp",
    }),
    "LeanQbe/T/Examples/Kissat/Proof/Congruence/WpIte0a.lean": frozenset({
        "kissat_congruence_u64_sift_wp",
        "kissat_congruence_u64_sort_wp",
        "kissat_congruence_bsearch_u64_wp",
    }),
    "LeanQbe/T/Examples/Kissat/Proof/Congruence/WpIte0b.lean": frozenset({
        "kissat_congruence_copy_condbin_wp",
    }),
    "LeanQbe/T/Examples/Kissat/Proof/Congruence/WpIte1.lean": frozenset({
        "kissat_congruence_extract_condeq_wp",
        "kissat_congruence_merge_condeq_wp",
        "kissat_congruence_extract_ites_wp",
    }),
    "LeanQbe/T/Examples/Kissat/Proof/Congruence/WpMatch.lean": frozenset({
        "kissat_congruence_match_and_wp",
    }),
    "LeanQbe/T/Examples/Kissat/Proof/Congruence/WpMatch1.lean": frozenset({
        "kissat_congruence_match_xor_wp",
    }),
    "LeanQbe/T/Examples/Kissat/Proof/Congruence/WpSubsume0.lean": frozenset({
        "kissat_congruence_sift_pairs_wp",
        "kissat_congruence_sort_pairs_wp",
    }),
    "LeanQbe/T/Examples/Kissat/Proof/Congruence/WpWorklist1.lean": frozenset({
        "kissat_congruence_worklist_wp",
    }),
    "LeanQbe/T/Examples/Kissat/Proof/Congruence/WpXor0.lean": frozenset({
        "kissat_congruence_emit_xor_wp",
        "kissat_congruence_emit_xor4_wp",
        "kissat_congruence_has_clause_k_wp",
    }),
    "LeanQbe/T/Examples/Kissat/Proof/Congruence/WpXor1.lean": frozenset({
        "kissat_congruence_extract_xor_k_wp",
        "kissat_congruence_try_xor_ite_wp",
    }),
    # Pre-existing legacy Wp files not yet retired after Collect Proofs land.
    "LeanQbe/T/Examples/Kissat/Proof/Collect/WpLitRank.lean": frozenset({
        "kissat_collect_lit_rank_wp",
    }),
    "LeanQbe/T/Examples/Kissat/Proof/Collect/WpRewatch.lean": frozenset({
        "kissat_rewatch_clauses_range_wp",
        "kissat_rewatch_arena_impl_wp",
    }),
    "LeanQbe/T/Examples/Kissat/Proof/Collect/WpSweepBins.lean": frozenset({
        "kissat_flush_binary_watches_range_wp",
        "kissat_flush_binary_watches_impl_wp",
    }),
    "LeanQbe/T/Examples/Kissat/Proof/Collect/WpSweepCopy.lean": frozenset({
        "kissat_sparse_sweep_clause_wp",
    }),
    "LeanQbe/T/Examples/Kissat/Proof/Collect/WpSweep.lean": frozenset({
        "kissat_sparse_collect_impl_wp",
        "kissat_sparse_collect_wp",
    }),
    "LeanQbe/T/Examples/Kissat/Proof/Factor/Wp0.lean": frozenset({
        "kissat_factor_steps_cap_wp",
        "kissat_factor_clause_lines_wp",
        "kissat_factor_heap_up_wp",
        "kissat_factor_heap_down_wp",
        "kissat_factor_count_literal_degree_wp",
        "kissat_factor_match_large_wp",
        "kissat_has_factor_candidates_wp",
    }),
    "LeanQbe/T/Examples/Kissat/Proof/Factor/WpConnect.lean": frozenset({
        "kissat_factor_connect_clauses_wp",
    }),
    "LeanQbe/T/Examples/Kissat/Proof/Factor/WpScan1.lean": frozenset({
        "kissat_factor_scan_candidates_wp",
    }),
    "LeanQbe/T/Examples/Kissat/Proof/Factor/WpPickUpd.lean": frozenset({
        "kissat_factor_pick_candidate_wp",
        "kissat_factor_update_literal_wp",
    }),
    "LeanQbe/T/Examples/Kissat/Proof/Factor/WpFilter1.lean": frozenset({
        "kissat_factor_filter_row_wp",
    }),
    "LeanQbe/T/Examples/Kissat/Proof/Factor/WpCommit3.lean": frozenset({
        "kissat_factor_commit_wp",
    }),
    "LeanQbe/T/Examples/Kissat/Proof/Factor/WpTop.lean": frozenset({
        "kissat_factor_try_literal_wp",
    }),
    "LeanQbe/T/Examples/Kissat/Proof/Factor/WpFactor.lean": frozenset({
        "kissat_factor_wp",
    }),
}

KISSAT = C0Scope(
    name="Kissat",
    root="LeanQbe/T/Examples/Kissat/",
    mod_prefix="LeanQbe.T.Examples.Kissat",
    src_map={},
    src_dir="LeanQbe/T/Examples/Kissat/Src",
    legacy_globs=(
        "LeanQbe/T/Examples/Kissat/Proof/*.lean",
        "LeanQbe/T/Examples/Kissat/Proof/**/*.lean",
    ),
    legacy_import_re=re.compile(r"(?:^|\.)Kissat\.Proof(?:\.|$)"),
    legacy_label="Kissat.Proof.*",
    exempt_spec_top=frozenset({"HdrRecord", "HdrFrame", "Ref", "UnsatPkg", "ArrSet"}),
    exempt_spec_grab_bag=frozenset({
        "LeanQbe/T/Examples/Kissat/Spec/Lib/Contracts.lean",
    }),
    gf_public_section=KISSAT_GF_PUBLIC_SECTION,
    gf_spec_base_defs=KISSAT_GF_SPEC_BASE_DEFS,
    gf_fc_check_off=KISSAT_GF_FC_CHECK_OFF,
    gf_spec_fn_universe=KISSAT_GF_SPEC_FN_UNIVERSE,
    gf_proofs_fn_home=KISSAT_GF_PROOFS_FN_HOME,
    gf_hub_imports=KISSAT_GF_HUB_IMPORTS,
    gf_ported_lock=KISSAT_GF_PORTED_LOCK,
)

ARISCA = C0Scope(
    name="Arisca",
    root="LeanQbe/T/Examples/Arisca/",
    mod_prefix="LeanQbe.T.Examples.Arisca",
    src_map={
        "Header": ("LeanQbe/T/Examples/Arisca/Src/Header.lean",),
        "Parse": ("LeanQbe/T/Examples/Arisca/Src/Parse.lean",),
        "Poly": ("LeanQbe/T/Examples/Arisca/Src/Poly.lean",),
        "Driver": ("LeanQbe/T/Examples/Arisca/Src/Driver.lean",),
        "Module": ("LeanQbe/T/Examples/Arisca/WasmFull/Module.lean",),
    },
    legacy_globs=(
        "LeanQbe/T/Examples/Arisca/Proof/*.lean",
        "LeanQbe/T/Examples/Arisca/WasmFull/Proof*.lean",
    ),
    legacy_import_re=re.compile(r"(?:^|\.)Arisca\.(?:Proof|WasmFull\.Proof[A-Za-z]*)(?:\.|$)"),
    legacy_label="Arisca.Proof.*",
    exempt_spec_top=frozenset({"HdrRecord", "HdrFrame", "Ref", "Ctx", "Sem"}),
)

BITBLAST = C0Scope(
    name="Bitblast",
    root="LeanQbe/T/Examples/Bitblast/",
    mod_prefix="LeanQbe.T.Examples.Bitblast",
    src_map={
        "Aig": ("LeanQbe/T/Examples/Bitblast/Src/Aig.lean",),
        "ArtSolver": ("LeanQbe/T/Examples/Bitblast/Src/ArtSolver.lean",),
        "Driver": ("LeanQbe/T/Examples/Bitblast/Src/Driver.lean",),
        "OpsCore": ("LeanQbe/T/Examples/Bitblast/Src/OpsCore.lean",),
        "OpsDivCpop": ("LeanQbe/T/Examples/Bitblast/Src/OpsDivCpop.lean",),
        "OpsShiftMul": ("LeanQbe/T/Examples/Bitblast/Src/OpsShiftMul.lean",),
        "Tseitin": ("LeanQbe/T/Examples/Bitblast/Src/Tseitin.lean",),
        "Validate": ("LeanQbe/T/Examples/Bitblast/Src/Validate.lean",),
    },
    legacy_globs=(
        "LeanQbe/T/Examples/Bitblast/Proof/*.lean",
        "LeanQbe/T/Examples/Bitblast/Fidelity*.lean",
    ),
    legacy_import_re=re.compile(r"(?:^|\.)Bitblast\.Proof(?:\.|$)"),
    legacy_label="Bitblast.Proof.*",
    exempt_spec_top=frozenset({"HdrRecord", "HdrFrame", "Ref", "Hdr"}),
)

LCNF_RUNTIME = C0Scope(
    name="LeanLCNF/Runtime",
    root="LeanQbe/T/LeanLCNF/Runtime/",
    mod_prefix="LeanQbe.T.LeanLCNF.Runtime",
    src_map={
        "Rt": ("LeanQbe/T/LeanLCNF/LcnfC0Rt.lean",),
        "BigNum": ("LeanQbe/T/LeanLCNF/LcnfC0BigNum.lean",),
        "Containers": ("LeanQbe/T/LeanLCNF/c0/lcnf_c0_containers.c",),
        "Strings": ("LeanQbe/T/LeanLCNF/c0/lcnf_c0_strings.c",),
        "Ffi": ("LeanQbe/T/LeanLCNF/LcnfC0Ffi.lean",),
        "FfiPilot": ("LeanQbe/T/LeanLCNF/LcnfC0FfiPilot.lean",),
    },
    legacy_globs=(
        "LeanQbe/T/LeanLCNF/LcnfC0*Proof*.lean",
        "LeanQbe/T/LeanLCNF/LcnfC0*Spec.lean",
    ),
    legacy_import_re=re.compile(
        r"(?:^|\.)LeanLCNF\.LcnfC0[A-Za-z0-9]*(?:Proof|Spec)[A-Za-z0-9]*(?:\.|$)"
    ),
    legacy_label="LeanLCNF.LcnfC0*Proof/Spec",
    exempt_spec_top=frozenset({"HdrRecord", "HdrFrame", "Ref", "RtState"}),
)

LRATBYTES = C0Scope(
    name="LratBytes",
    root="LeanQbe/T/Examples/LratBytes/",
    mod_prefix="LeanQbe.T.Examples.LratBytes",
    src_map={
        "Prog": ("LeanQbe/T/Examples/LratBytesProg.lean",),
    },
    legacy_globs=(
        "LeanQbe/T/Examples/LratBytes.lean",
        "LeanQbe/T/Examples/LratBytesC0Rules.lean",
        "LeanQbe/T/Examples/LratBytes*Lemmas.lean",
        "LeanQbe/T/Examples/LratBytesSpec.lean",
    ),
    legacy_import_re=re.compile(r"(?:^|\.)Examples\.LratBytes(?:C0Rules|.*Lemmas|Spec)?$"),
    legacy_label="Examples.LratBytes*",
)

CEC = C0Scope(
    name="Cec",
    root="LeanQbe/T/Examples/Cec/",
    mod_prefix="LeanQbe.T.Examples.Cec",
    src_map={
        "Header": ("LeanQbe/T/Examples/Cec/Src/Header.lean",),
        "AigStrash": ("LeanQbe/T/Examples/Cec/Src/AigStrash.lean",),
        "ConeSat": ("LeanQbe/T/Examples/Cec/Src/ConeSat.lean",),
        "Driver": ("LeanQbe/T/Examples/Cec/Src/Driver.lean",),
        "ArtBridge": ("LeanQbe/T/Examples/Cec/Src/ArtBridge.lean",),
        "Module": ("LeanQbe/T/Examples/Cec/Src/Module.lean",),
        "HybModule": ("LeanQbe/T/Examples/Cec/Src/HybModule.lean",),
    },
    src_dir="LeanQbe/T/Examples/Cec/Src",
    legacy_globs=(
        "LeanQbe/T/Examples/Cec/Proof/*.lean",
        "LeanQbe/T/Examples/Cec/Proof/**/*.lean",
    ),
    legacy_import_re=re.compile(r"(?:^|\.)Cec\.Proof(?:\.|$)"),
    legacy_label="Cec.Proof.*",
    exempt_spec_top=frozenset({"HdrRecord", "HdrFrame", "Ref", "Core"}),
)

VIBESAT = C0Scope(
    name="Vibesat",
    root="LeanQbe/T/Examples/Vibesat/",
    mod_prefix="LeanQbe.T.Examples.Vibesat",
    src_map={
        "Search": ("LeanQbe/T/Examples/Vibesat/Src/Search.lean",),
        "XorGaussWasm": ("LeanQbe/T/Examples/Vibesat/Src/XorGaussWasm.lean",),
    },
    legacy_globs=(
        "LeanQbe/T/Examples/Vibesat/Proof/*.lean",
        "LeanQbe/T/Examples/Vibesat/Proof/**/*.lean",
    ),
    legacy_import_re=re.compile(r"(?:^|\.)Vibesat\.Proof(?:\.|$)"),
    legacy_label="Vibesat.Proof.*",
)

SCOPES: tuple[C0Scope, ...] = (
    KISSAT, ARISCA, BITBLAST, LCNF_RUNTIME, LRATBYTES, CEC, VIBESAT
)


@dataclass
class SpecDefInfo:
    """Extracted top-level `: Spec` definition signature and body span."""

    start_ln: int
    name: str
    sig_lines: set[int]
    body_end_ln: int


@dataclass(frozen=True)
class WpTheoremInfo:
    """Extracted `*_wp` theorem metadata for R8, R10(b), and R11."""

    line: int
    name: str
    is_public: bool
    body_lines: int


def scan_top_level_sig(text: str, depth: int = 0) -> tuple[str, bool, bool, int]:
    """Return `(prefix_before_assign, has_top_assign, returns_spec, end_depth)` at depth 0."""
    returns_spec = False
    n = len(text)
    i = 0
    while i < n:
        ch = text[i]
        if ch == ":" and text[i : i + 2] == ":=" and depth == 0:
            return text[:i], True, returns_spec, depth
        if ch in "({[":
            depth += 1
        elif ch in ")}]":
            depth = max(0, depth - 1)
        elif ch == ":" and depth == 0:
            if SPEC_TYPE_AFTER_COLON_RE.match(text[i + 1 :]):
                returns_spec = True
        i += 1
    return text, False, returns_spec, depth


def extract_spec_defs(raw_lines: list[str], cleaned_lines: list[str]) -> list[SpecDefInfo]:
    """Return all top-level `def`/`abbrev` declarations whose return type is `Spec`."""
    specs: list[SpecDefInfo] = []
    in_def: tuple[str, int, int, list[tuple[int, str]]] | None = None
    open_body: tuple[int, int] | None = None

    def flush_def_sig() -> None:
        nonlocal in_def, open_body
        if in_def is None:
            return
        d_name, d_indent, _, sig_parts = in_def
        sig_text = " ".join(part for _, part in sig_parts)
        _, _, returns_spec, _ = scan_top_level_sig(sig_text)
        if returns_spec:
            specs.append(
                SpecDefInfo(
                    start_ln=sig_parts[0][0],
                    name=d_name,
                    sig_lines={sln for sln, _ in sig_parts},
                    body_end_ln=len(cleaned_lines),
                )
            )
            open_body = (len(specs) - 1, d_indent)
        in_def = None

    for ln, raw_clean in enumerate(cleaned_lines, 1):
        code = raw_clean.strip()
        if not code:
            continue
        raw_ln = raw_lines[ln - 1]
        indent = len(raw_ln) - len(raw_ln.lstrip())
        if open_body is not None:
            idx, b_indent = open_body
            if (code.startswith("@[") and indent <= b_indent) or (
                indent <= b_indent and TOP_DECL_RE.match(code)
            ):
                specs[idx].body_end_ln = ln - 1
                open_body = None
        if in_def is not None:
            d_name, d_indent, sig_depth, sig_parts = in_def
            if code.startswith(("@[", "|")) or (indent <= d_indent and TOP_DECL_RE.match(code)):
                flush_def_sig()
                if code.startswith("|"):
                    continue
            else:
                if code == "where" or code.endswith(" where"):
                    sig_parts.append((ln, code[:-5].rstrip()))
                    flush_def_sig()
                    continue
                prefix, has_assign, _, next_depth = scan_top_level_sig(code, sig_depth)
                sig_parts.append((ln, prefix))
                if has_assign:
                    flush_def_sig()
                else:
                    in_def = (d_name, d_indent, next_depth, sig_parts)
                continue
        m_def = DEF_START_RE.match(code)
        if m_def:
            d_name = m_def.group(1) or "<anon>"
            if code == "where" or code.endswith(" where"):
                in_def = (d_name, indent, 0, [(ln, code[:-5].rstrip())])
                flush_def_sig()
            else:
                prefix, has_assign, _, next_depth = scan_top_level_sig(code, 0)
                in_def = (d_name, indent, next_depth, [(ln, prefix)])
                if has_assign:
                    flush_def_sig()
    flush_def_sig()
    return specs


def _strip_spec_suffix(name: str) -> str:
    short = name.rsplit(".", 1)[-1]
    return re.sub(r"_?[Ss]pec$", "", short).replace("_", "").lower()


def _is_thin_spec_pair(
    d1: SpecDefInfo, d2: SpecDefInfo, cleaned_lines: list[str]
) -> bool:
    """Allow 2 `: Spec` defs in `<fn>.lean` only if they form a thin wrapper/impl pair."""
    s1 = d1.name.rsplit(".", 1)[-1]
    s2 = d2.name.rsplit(".", 1)[-1]
    if s1 == s2:
        return False
    b1 = _strip_spec_suffix(d1.name)
    b2 = _strip_spec_suffix(d2.name)
    if b1 and b2:
        for suf in THIN_WRAPPER_SUFFIXES:
            if b1 == b2 + suf or b2 == b1 + suf:
                return True
    body1 = "\n".join(cleaned_lines[d1.start_ln - 1 : d1.body_end_ln])
    body2 = "\n".join(cleaned_lines[d2.start_ln - 1 : d2.body_end_ln])
    if s2 != "<anon>" and re.search(
        rf"(?<![A-Za-z0-9_'.]){re.escape(s2)}(?![A-Za-z0-9_'])", body1
    ):
        return True
    if s1 != "<anon>" and re.search(
        rf"(?<![A-Za-z0-9_'.]){re.escape(s1)}(?![A-Za-z0-9_'])", body2
    ):
        return True
    return False


def _pop_scope(scopes: list[tuple[str, str | None, bool]], end_name: str | None) -> None:
    if not scopes:
        return
    if end_name is not None:
        for pos in range(len(scopes) - 1, -1, -1):
            if scopes[pos][1] == end_name:
                del scopes[pos:]
                return
    scopes.pop()


def _count_body_lines(cleaned_slice: list[str]) -> int:
    """Count non-empty code lines starting at the top-level `:=` body."""
    depth = 0
    for idx, line in enumerate(cleaned_slice):
        s = line.strip()
        i = 0
        n = len(s)
        while i < n:
            ch = s[i]
            if ch == ":" and s[i : i + 2] == ":=" and depth == 0:
                rest = s[i + 2 :].strip()
                tail = sum(1 for ln in cleaned_slice[idx + 1 :] if ln.strip())
                return (1 if rest else 0) + tail
            if ch in "({[":
                depth += 1
            elif ch in ")}]":
                depth = max(0, depth - 1)
            i += 1
    nonempty = sum(1 for ln in cleaned_slice if ln.strip())
    return max(0, nonempty - 1)


def extract_wp_theorems(
    raw_lines: list[str],
    cleaned_lines: list[str],
    uses_module_system: bool,
) -> list[WpTheoremInfo]:
    """Extract top-level `*_wp` theorem/lemma declarations with visibility and body length."""
    results: list[WpTheoremInfo] = []
    scopes: list[tuple[str, str | None, bool]] = []
    pending_pub_sec = False
    n = len(cleaned_lines)
    i = 0
    while i < n:
        code = cleaned_lines[i].strip()
        if not code:
            i += 1
            continue
        m_ns = NS_OPEN_RE.match(code)
        m_sec = SEC_OPEN_RE.match(code)
        if m_ns:
            scopes.append(("ns", m_ns.group(1), False))
            pending_pub_sec = False
            i += 1
            continue
        if MUTUAL_OPEN_RE.match(code):
            scopes.append(("mutual", None, False))
            pending_pub_sec = False
            i += 1
            continue
        if m_sec:
            is_pub_s = bool(PUBLIC_SECTION_RE.match(code)) or pending_pub_sec
            scopes.append(("sec", m_sec.group(1), is_pub_s))
            pending_pub_sec = False
            i += 1
            continue
        m_end = END_SCOPE_RE.match(code)
        if m_end:
            _pop_scope(scopes, m_end.group(1))
            pending_pub_sec = False
            i += 1
            continue

        m_wp = WP_THM_START_RE.match(code)
        if m_wp:
            mods = set(m_wp.group("mods").split())
            thm_name = m_wp.group("name").rsplit(".", 1)[-1]
            in_pub_sec = any(kind == "sec" and pub for kind, _, pub in scopes)
            if uses_module_system:
                is_pub = "private" not in mods and ("public" in mods or in_pub_sec)
            else:
                is_pub = "private" not in mods

            indent = len(raw_lines[i]) - len(raw_lines[i].lstrip())
            j = i + 1
            while j < n:
                c2 = cleaned_lines[j].strip()
                ind2 = len(raw_lines[j]) - len(raw_lines[j].lstrip())
                if c2 and ind2 <= indent and (c2.startswith("@[") or TOP_DECL_RE.match(c2)):
                    break
                j += 1
            body_lines = _count_body_lines(cleaned_lines[i:j])
            results.append(
                WpTheoremInfo(
                    line=i + 1,
                    name=thm_name,
                    is_public=is_pub,
                    body_lines=body_lines,
                )
            )
            pending_pub_sec = False
            i = j
            continue

        pending_pub_sec = False
        i += 1
    return results


def parse_scc_pragma(raw_text: str) -> frozenset[str]:
    """Parse `-- c0-scc: fn1 fn2 ...` header pragma for D-track recursive SCC files."""
    fns: set[str] = set()
    for m in SCC_PRAGMA_RE.finditer(raw_text):
        for tok in re.split(r"[\s,]+", m.group(1).strip()):
            if tok:
                fns.add(tok)
    return frozenset(fns)


def resolve_scope_src_map(
    scope: C0Scope, root: Path
) -> dict[str, tuple[str, ...]] | None:
    """Resolve `<File> -> (src_paths...)` lazily; returns None if dynamic Src dir is absent."""
    if scope.src_dir is not None:
        sdir = root / scope.src_dir
        if sdir.is_dir():
            return {
                p.stem: (p.relative_to(root).as_posix(),)
                for p in sorted(sdir.glob("*.lean"))
            }
        return dict(scope.src_map) if scope.src_map else None
    return dict(scope.src_map)


def _extract_cfns_from_paths(paths: Iterable[Path]) -> frozenset[str]:
    fns: set[str] = set()
    for p in paths:
        if not p.is_file():
            continue
        txt = p.read_text(encoding="utf-8")
        if p.name == "LratBytesProg.lean":
            for m in LRAT_FN_RE.finditer(txt):
                fns.add(m.group(1))
        else:
            for m in C_FN_DEF_RE.finditer(txt):
                name = m.group(1)
                if name not in C_KEYWORDS:
                    fns.add(name)
    return frozenset(fns)


def extract_subsys_cfns(
    scope: C0Scope,
    subsys: str,
    root: Path,
    cache: dict[tuple[str, str], frozenset[str] | None],
) -> frozenset[str] | None:
    """Lazily extract C function names for `(scope, subsys)`; None if Src absent."""
    key = (scope.name, subsys)
    if key in cache:
        return cache[key]
    src_map = resolve_scope_src_map(scope, root)
    if src_map is None or subsys not in src_map:
        cache[key] = None
        return None
    paths = [root / rel for rel in src_map[subsys]]
    if not any(p.is_file() for p in paths):
        cache[key] = None
        return None
    fns = _extract_cfns_from_paths(paths)
    cache[key] = fns
    return fns


def extract_scope_all_cfns(
    scope: C0Scope,
    root: Path,
    cache: dict[tuple[str, str], frozenset[str] | None],
) -> frozenset[str] | None:
    """Return union of C function names across all subsystems of `scope` if Src exists."""
    src_map = resolve_scope_src_map(scope, root)
    if src_map is None:
        return None
    found_any = False
    out: set[str] = set()
    for subsys in src_map:
        sub_fns = extract_subsys_cfns(scope, subsys, root, cache)
        if sub_fns is not None:
            found_any = True
            out.update(sub_fns)
    return frozenset(out) if found_any else None


def find_scope_for_new_tree(rel: str) -> tuple[C0Scope, str, str] | None:
    """If `rel` is under `<scope.root>{Spec,Proofs}/...`, return `(scope, kind, sub_rel)`."""
    if not rel.endswith(".lean"):
        return None
    for scope in SCOPES:
        for kind in ("Spec", "Proofs"):
            pfx = f"{scope.root}{kind}/"
            if rel.startswith(pfx):
                return scope, kind, rel[len(pfx) :]
    return None


def _check_spec_file(
    scope: C0Scope,
    rel: str,
    sub_rel: str,
    raw_lines: list[str],
    cleaned_lines: list[str],
    changed_lines: set[int],
    root: Path,
    cfn_cache: dict[tuple[str, str], frozenset[str] | None],
) -> list[str]:
    """Enforce R4, R5, R6 on `<root>/Spec/`."""
    errs: list[str] = []
    if "/" not in sub_rel:
        top_stem = Path(sub_rel).stem
        if top_stem not in scope.exempt_spec_top:
            for sd in extract_spec_defs(raw_lines, cleaned_lines):
                errs.append(
                    f"{rel}:{sd.start_ln}: function `Spec` contract `{sd.name}` forbidden in "
                    "Spec/<Subsys>.lean hub (put in Spec/<Subsys>/<fn>.lean)"
                )
        return errs

    subsys, sub_rest = sub_rel.split("/", 1)
    if sub_rest == "Base.lean":
        allowed_defs = scope.gf_spec_base_defs.get(rel, frozenset())
        for sd in extract_spec_defs(raw_lines, cleaned_lines):
            if sd.name not in allowed_defs and (sd.sig_lines & changed_lines):
                errs.append(
                    f"{rel}:{sd.start_ln}: function `Spec` contract `{sd.name}` belongs in "
                    "Spec/<File>/<fn>.lean, not Base.lean"
                )
        return errs

    filename = Path(rel).name
    stem = Path(rel).stem
    if rel not in scope.exempt_spec_grab_bag and GRAB_BAG_SPEC_NAME_RE.fullmatch(filename):
        errs.append(
            f"{rel}:1: grab-bag Spec filename `{filename}` forbidden in "
            f"{scope.name}/Spec/{subsys}/ (use one Spec/<Subsys>/<fn>.lean per C function)"
        )
        return errs

    if subsys in scope.lib_subsys:
        return errs

    spec_defs = extract_spec_defs(raw_lines, cleaned_lines)
    if not spec_defs:
        return errs

    src_map = resolve_scope_src_map(scope, root)
    if src_map is not None and subsys not in src_map:
        errs.append(
            f"{rel}:{spec_defs[0].start_ln}: unknown subsystem `{subsys}` in {scope.name}/Spec/ "
            f"(expected one of {sorted(src_map)} or {sorted(scope.lib_subsys)})"
        )
        return errs

    cfns = extract_subsys_cfns(scope, subsys, root, cfn_cache)
    stem_ok = C_FN_STEM_RE.fullmatch(stem) is not None or (cfns is not None and stem in cfns)
    if "/" in sub_rest or stem.startswith(("wp_", "spec_", "contracts_")) or not stem_ok:
        errs.append(
            f"{rel}:{spec_defs[0].start_ln}: file defining `: Spec` contract `{spec_defs[0].name}` "
            "must be named `Spec/<Subsys>/<c_fn_name>.lean` (lowercase snake_case C fn name, "
            "not `Wp*`/`Spec*`/`Contracts*`)"
        )
    elif cfns is not None and stem not in cfns and rel not in scope.gf_spec_fn_universe:
        errs.append(
            f"{rel}:{spec_defs[0].start_ln}: Spec stem `{stem}` is not a C function in "
            f"{scope.name}/Src/{subsys} ({len(cfns)} extracted C fn(s))"
        )

    if len(spec_defs) > 2 or (
        len(spec_defs) == 2 and not _is_thin_spec_pair(spec_defs[0], spec_defs[1], cleaned_lines)
    ):
        names = ", ".join(sd.name for sd in spec_defs)
        errs.append(
            f"{rel}:{spec_defs[1].start_ln}: at most 1 `: Spec` contract per "
            f"Spec/<Subsys>/<fn>.lean (found {len(spec_defs)}: {names}; only a thin "
            "wrapper/impl pair of <= 2 may colocate)"
        )
    return errs


def _check_proofs_file(
    scope: C0Scope,
    rel: str,
    sub_rel: str,
    raw_text: str,
    raw_lines: list[str],
    cleaned_lines: list[str],
    changed_code: list[tuple[int, str]],
    uses_module_system: bool,
    root: Path,
    cfn_cache: dict[tuple[str, str], frozenset[str] | None],
    *,
    fail_on_gf_r7: bool,
) -> list[str]:
    """Enforce R1, R2, R7, R8 on `<root>/Proofs/`."""
    errs: list[str] = []
    if "/" in sub_rel and re.fullmatch(r".+/Wp[^/]*\.lean", sub_rel):
        errs.append(
            f"{rel}:1: legacy `Wp*.lean` grab-bag filename forbidden in {scope.name}/Proofs/ "
            "(use `Proofs/<Subsys>/<fn>.lean` or `Basic*.lean`)"
        )

    if rel not in scope.gf_public_section:
        for ln, code in changed_code:
            if PUBLIC_SECTION_RE.match(code):
                errs.append(
                    f"{rel}:{ln}: module-wide `public section` forbidden in {scope.name}/Proofs/ "
                    "(mark exported theorems `public theorem` directly)"
                )

    cleaned_text = "\n".join(cleaned_lines)
    if FC_TACTIC_RE.search(cleaned_text):
        has_true = bool(FC_CHECK_TRUE_RE.search(cleaned_text))
        has_false = bool(FC_CHECK_FALSE_RE.search(cleaned_text))
        if not (has_true and not has_false):
            if fail_on_gf_r7 or rel not in scope.gf_fc_check_off:
                gf_note = (
                    " (grandfathered file modified: must flip to `set_option framecalc.check true`)"
                    if rel in scope.gf_fc_check_off
                    else ""
                )
                if has_false:
                    errs.append(
                        f"{rel}:1: `set_option framecalc.check false` forbidden in "
                        f"{scope.name}/Proofs/ using FrameCalc tactics "
                        f"(must use `set_option framecalc.check true`){gf_note}"
                    )
                else:
                    errs.append(
                        f"{rel}:1: missing `set_option framecalc.check true` in "
                        f"{scope.name}/Proofs/ using FrameCalc tactics{gf_note}"
                    )

    # R8: naming + one-home public `<c_fn>_wp`
    scc_fns = parse_scc_pragma(raw_text)
    all_cfns = extract_scope_all_cfns(scope, root, cfn_cache)
    stem = Path(rel).stem
    is_leaf = "/" in sub_rel
    subsys = sub_rel.split("/", 1)[0] if is_leaf else ""
    sub_rest = sub_rel.split("/", 1)[1] if is_leaf else ""
    cfns = (
        extract_subsys_cfns(scope, subsys, root, cfn_cache)
        if (is_leaf and subsys not in scope.lib_subsys)
        else None
    )

    if is_leaf and subsys not in scope.lib_subsys and stem[0].islower():
        src_map = resolve_scope_src_map(scope, root)
        if src_map is not None and subsys not in src_map:
            errs.append(
                f"{rel}:1: unknown subsystem `{subsys}` in {scope.name}/Proofs/ "
                f"(expected one of {sorted(src_map)} or {sorted(scope.lib_subsys)})"
            )
        elif "/" in sub_rest:
            errs.append(
                f"{rel}:1: nested subdirectory `{sub_rest}` forbidden for lowercase proof file "
                f"in {scope.name}/Proofs/{subsys}/"
            )
        elif not PROOFS_LOWER_STEM_RE.fullmatch(stem):
            errs.append(
                f"{rel}:1: invalid lowercase proof filename `{Path(rel).name}` in "
                f"{scope.name}/Proofs/{subsys}/ (must be `<c_fn>.lean` or `<c_fn>_<suffix>.lean`)"
            )
        elif cfns is not None and rel not in scope.gf_proofs_fn_home:
            matches_fn = stem in cfns or any(stem.startswith(fn + "_") for fn in cfns)
            matches_scc = bool(scc_fns) and all(fn in cfns for fn in scc_fns) and (
                stem in scc_fns or any(stem.startswith(fn + "_") for fn in scc_fns)
            )
            if not (matches_fn or matches_scc):
                errs.append(
                    f"{rel}:1: lowercase proof stem `{stem}` does not match any C function "
                    f"`<c_fn>` or `<c_fn>_<suffix>` in {scope.name}/Src/{subsys}"
                )

    if all_cfns is not None and rel not in scope.gf_proofs_fn_home:
        for wt in extract_wp_theorems(raw_lines, cleaned_lines, uses_module_system):
            if not wt.is_public:
                continue
            fn_name = wt.name[:-3]
            if fn_name not in all_cfns:
                continue
            if is_leaf and subsys not in scope.lib_subsys and cfns is not None and fn_name in cfns:
                if fn_name in scc_fns:
                    continue
                if stem == fn_name and "/" not in sub_rest:
                    continue
            errs.append(
                f"{rel}:{wt.line}: public C-fn WP theorem `{wt.name}` may live only in "
                f"`{scope.name}/Proofs/<File>/{fn_name}.lean` (or use `-- c0-scc:`)"
            )
    return errs


def check_changed_file(
    rel: str,
    raw_text: str,
    cleaned_lines: list[str],
    changed_lines: set[int],
    root: Path,
    *,
    raw_lines: list[str] | None = None,
    cfn_cache: dict[tuple[str, str], frozenset[str] | None] | None = None,
    fail_on_gf_r7: bool = True,
) -> list[str]:
    """Run R1-R9 on a single `.lean` file if it resides in any scope's `Spec/` or `Proofs/`."""
    if rel.startswith(("bv_decide_qbe/", "native/", "archive/")) or is_kraken_path(rel):
        return []
    found = find_scope_for_new_tree(rel)
    if found is None:
        return []
    scope, kind_dir, sub_rel = found
    if raw_lines is None:
        raw_lines = raw_text.splitlines()
    if cfn_cache is None:
        cfn_cache = {}

    errs: list[str] = []
    uses_mod, imps = parse_imports_text(raw_text)

    # R3: No legacy proof imports (union across all 7 scopes)
    for imp in imps:
        for imp_scope in SCOPES:
            if imp_scope.legacy_import_re.search(imp.module):
                errs.append(
                    f"{rel}:{imp.line}: forbidden legacy `{imp_scope.legacy_label}` import "
                    f"`{imp.module}` in {scope.name}/{kind_dir}/ "
                    "(must not pull in FullMem or legacy Proof.*)"
                )
                break

    # R9: One-way hubs on leaves (`Spec/<F>/*`, `Proofs/<F>/*`)
    if "/" in sub_rel:
        spec_pfx = f"{scope.mod_prefix}.Spec."
        proofs_pfx = f"{scope.mod_prefix}.Proofs."
        allowed_hubs = scope.gf_hub_imports.get(rel, frozenset())
        for imp in imps:
            if imp.module in allowed_hubs:
                continue
            if imp.module.startswith(spec_pfx):
                rest = imp.module[len(spec_pfx) :]
                if "." not in rest and rest not in scope.exempt_spec_top:
                    errs.append(
                        f"{rel}:{imp.line}: one-way hub violation: leaf `{rel}` must not "
                        f"import `{imp.module}` hub (import per-fn `Spec.<File>.<fn>` instead)"
                    )
            elif imp.module.startswith(proofs_pfx):
                rest = imp.module[len(proofs_pfx) :]
                if "." not in rest:
                    errs.append(
                        f"{rel}:{imp.line}: one-way hub violation: leaf `{rel}` must not "
                        f"import `{imp.module}` hub"
                    )

    if kind_dir == "Spec":
        errs.extend(
            _check_spec_file(
                scope, rel, sub_rel, raw_lines, cleaned_lines, changed_lines, root, cfn_cache
            )
        )
    else:
        changed_code = [
            (ln, cleaned_lines[ln - 1].strip())
            for ln in sorted(changed_lines)
            if 1 <= ln <= len(cleaned_lines) and cleaned_lines[ln - 1].strip()
        ]
        errs.extend(
            _check_proofs_file(
                scope,
                rel,
                sub_rel,
                raw_text,
                raw_lines,
                cleaned_lines,
                changed_code,
                uses_mod,
                root,
                cfn_cache,
                fail_on_gf_r7=fail_on_gf_r7,
            )
        )
    return errs


def _git_output(root: Path, *args: str) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        ["git", "-C", str(root), *args],
        capture_output=True,
        text=True,
        check=False,
    )


def _tracked_set(root: Path) -> set[str] | None:
    res = _git_output(root, "ls-files", "-z")
    if res.returncode != 0:
        return None
    return {s for s in res.stdout.split("\0") if s}


def collect_scope_legacy_files(
    scope: C0Scope, root: Path, tracked: set[str] | None = None
) -> list[str]:
    """Return sorted repo-relative paths matching `scope.legacy_globs`."""
    out: set[str] = set()
    for pat in scope.legacy_globs:
        for p in root.glob(pat):
            if p.is_file():
                rel = p.relative_to(root).as_posix()
                if tracked is None or rel in tracked:
                    out.add(rel)
    return sorted(out)


def collect_all_legacy_loc(root: Path) -> dict[str, int]:
    """Compute `{repo_rel: loc}` for every tracked legacy file across all 7 scopes."""
    tracked = _tracked_set(root)
    out: dict[str, int] = {}
    for scope in SCOPES:
        for rel in collect_scope_legacy_files(scope, root, tracked):
            if rel not in out:
                out[rel] = len((root / rel).read_text(encoding="utf-8").splitlines())
    return dict(sorted(out.items()))


def load_legacy_baseline(path: Path) -> dict[str, int]:
    """Load `{path: loc}` from `scripts/c0_legacy_baseline.json`."""
    if not path.is_file():
        return {}
    data = json.loads(path.read_text(encoding="utf-8"))
    if isinstance(data, dict) and "files" in data and isinstance(data["files"], dict):
        data = data["files"]
    return {str(k): int(v) for k, v in data.items()}


def _find_legacy_scope(rel: str) -> C0Scope | None:
    from fnmatch import fnmatch

    for scope in SCOPES:
        for pat in scope.legacy_globs:
            # Handle `**/` recursively as fnmatch treats `*` across `/` too.
            if fnmatch(rel, pat) or fnmatch(rel, pat.replace("/**/", "/")):
                return scope
    return None


def _collect_ported_fns(scope: C0Scope, root: Path) -> dict[str, str]:
    """Return `{fn_name: proofs_rel}` for all `Proofs/<F>/<fn>.lean` leaves in `scope`."""
    proofs_dir = root / scope.root / "Proofs"
    if not proofs_dir.is_dir():
        return {}
    ported: dict[str, str] = {}
    for p in sorted(proofs_dir.rglob("*.lean")):
        sub = p.relative_to(proofs_dir)
        if len(sub.parts) != 2:
            continue
        subsys = sub.parts[0]
        if subsys in scope.lib_subsys:
            continue
        stem = p.stem
        if not stem or not stem[0].islower() or stem.startswith(("wp_", "spec_", "contracts_")):
            continue
        rel = p.relative_to(root).as_posix()
        if rel in scope.gf_proofs_fn_home:
            continue
        ported[stem] = rel
    return ported


def _check_r11_on_files(
    scope: C0Scope,
    legacy_rels: Iterable[str],
    ported: Mapping[str, str],
    root: Path,
    *,
    honor_gf: bool = True,
) -> list[str]:
    """Enforce R11 ported-function lock on `legacy_rels` in `scope`."""
    if not ported:
        return []
    ported_wp_re = re.compile(
        r"\b(?:" + "|".join(re.escape(fn + "_wp") for fn in sorted(ported)) + r")\b"
    )
    errs: list[str] = []
    for leg_rel in legacy_rels:
        p = root / leg_rel
        if not p.is_file():
            continue
        raw_text = p.read_text(encoding="utf-8")
        if not ported_wp_re.search(raw_text):
            continue
        raw_lines = raw_text.splitlines()
        cleaned_lines = strip_lean_code(raw_text).splitlines()
        while len(cleaned_lines) < len(raw_lines):
            cleaned_lines.append("")
        uses_mod, _ = parse_imports_text(raw_text)
        gf_thms = scope.gf_ported_lock.get(leg_rel, frozenset()) if honor_gf else frozenset()
        for wt in extract_wp_theorems(raw_lines, cleaned_lines, uses_mod):
            fn_name = wt.name[:-3]
            if fn_name in ported and wt.body_lines > 3 and wt.name not in gf_thms:
                errs.append(
                    f"{leg_rel}:{wt.line}: legacy `{wt.name}` has body of {wt.body_lines} lines "
                    f"(> 3), but `{ported[fn_name]}` already exists "
                    "(R11 ported-function lock: replace with <= 3-line export/specialization shell)"
                )
    return errs


def check_legacy_ratchet(
    changed_lines_map: Mapping[str, set[int]],
    base_ref: str | None,
    root: Path,
    *,
    baseline_path: Path | None = None,
    cfn_cache: dict[tuple[str, str], frozenset[str] | None] | None = None,
) -> list[str]:
    """Enforce R10 (shrink-only legacy LOC ratchet) and R11 (ported-function lock)."""
    if baseline_path is None:
        baseline_path = root / BASELINE_REL_PATH
    if cfn_cache is None:
        cfn_cache = {}
    baseline = load_legacy_baseline(baseline_path)
    errs: list[str] = []

    # R10 baseline-growth guard: updating scripts/c0_legacy_baseline.json to higher LOC
    # requires a `C0-Legacy-Growth: <reason>` trailer in base_ref..HEAD.
    if base_ref is not None and baseline_path.is_file():
        diff_res = _git_output(
            root, "diff", "--name-only", base_ref, "--", BASELINE_REL_PATH
        )
        if diff_res.returncode == 0 and diff_res.stdout.strip():
            old_res = _git_output(root, "show", f"{base_ref}:{BASELINE_REL_PATH}")
            if old_res.returncode == 0:
                old_raw = json.loads(old_res.stdout)
                if isinstance(old_raw, dict) and "files" in old_raw:
                    old_raw = old_raw["files"]
                old_base = {str(k): int(v) for k, v in old_raw.items()}
                grew = [
                    (k, old_base.get(k, 0), v)
                    for k, v in baseline.items()
                    if v > old_base.get(k, 0)
                ]
                if grew:
                    log_res = _git_output(root, "log", "--format=%B", f"{base_ref}..HEAD")
                    if not LEGACY_GROWTH_TRAILER_RE.search(log_res.stdout):
                        k0, o0, n0 = grew[0]
                        errs.append(
                            f"{BASELINE_REL_PATH}:1: legacy baseline grew for `{k0}` "
                            f"({o0} -> {n0} LOC) without `C0-Legacy-Growth: <reason>` "
                            "commit trailer"
                        )

    # R10(a)/(b) on changed legacy files + track scopes needing R11
    changed_legacy_by_scope: dict[str, list[str]] = {}
    changed_ported_scopes: set[str] = set()
    for rel in sorted(changed_lines_map):
        found = find_scope_for_new_tree(rel)
        if found is not None and found[1] == "Proofs" and "/" in found[2]:
            changed_ported_scopes.add(found[0].name)

        leg_scope = _find_legacy_scope(rel)
        if leg_scope is None:
            continue
        p = root / rel
        if not p.is_file():
            continue
        changed_legacy_by_scope.setdefault(leg_scope.name, []).append(rel)
        raw_text = p.read_text(encoding="utf-8")
        raw_lines = raw_text.splitlines()
        cur_loc = len(raw_lines)
        if rel in baseline:
            if cur_loc > baseline[rel]:
                errs.append(
                    f"{rel}:1: legacy file grew from {baseline[rel]} to {cur_loc} LOC "
                    "(R10 shrink-only ratchet; use `c0_layout.py baseline --write "
                    "--allow-growth` + `C0-Legacy-Growth:` trailer if unavoidable)"
                )
        else:
            cleaned_lines = strip_lean_code(raw_text).splitlines()
            while len(cleaned_lines) < len(raw_lines):
                cleaned_lines.append("")
            uses_mod, _ = parse_imports_text(raw_text)
            all_cfns = extract_scope_all_cfns(leg_scope, root, cfn_cache)
            for wt in extract_wp_theorems(raw_lines, cleaned_lines, uses_mod):
                if not wt.is_public:
                    continue
                fn_name = wt.name[:-3]
                is_cfn = (
                    (all_cfns is not None and fn_name in all_cfns)
                    or (
                        all_cfns is None
                        and leg_scope.name == "Cec"
                        and C_FN_STEM_RE.fullmatch(fn_name) is not None
                    )
                )
                if is_cfn:
                    errs.append(
                        f"{rel}:{wt.line}: new legacy file `{rel}` forbidden from defining "
                        f"public C-fn WP theorem `{wt.name}` "
                        f"(use `{leg_scope.name}/Proofs/<File>/{fn_name}.lean`)"
                    )

    # R11: If a Proofs/<F>/<fn>.lean changed, scan all legacy files in that scope;
    # otherwise scan only changed legacy files in that scope.
    for scope in SCOPES:
        if scope.name in changed_ported_scopes:
            leg_rels = collect_scope_legacy_files(scope, root)
        elif scope.name in changed_legacy_by_scope:
            leg_rels = changed_legacy_by_scope[scope.name]
        else:
            continue
        ported = _collect_ported_fns(scope, root)
        errs.extend(_check_r11_on_files(scope, leg_rels, ported, root, honor_gf=True))

    return errs


def audit_scopes(
    root: Path,
    scope_names: Iterable[str] | None = None,
) -> dict[str, object]:
    """Run full-tree R1-R11 audit across selected scopes (default: all 7)."""
    selected = (
        SCOPES
        if scope_names is None
        else tuple(s for s in SCOPES if s.name in set(scope_names))
    )
    cfn_cache: dict[tuple[str, str], frozenset[str] | None] = {}
    violations: list[str] = []
    gf_counts = {
        "public_section": 0,
        "spec_base_defs": 0,
        "fc_check_off": 0,
        "spec_fn_universe": 0,
        "proofs_fn_home": 0,
        "hub_imports": 0,
        "ported_lock": 0,
    }
    checked_new_files = 0
    checked_legacy_files = 0
    baseline = load_legacy_baseline(root / BASELINE_REL_PATH)

    for scope in selected:
        for kind in ("Spec", "Proofs"):
            base_dir = root / scope.root / kind
            if not base_dir.is_dir():
                continue
            for p in sorted(base_dir.rglob("*.lean")):
                rel = p.relative_to(root).as_posix()
                checked_new_files += 1
                raw_text = p.read_text(encoding="utf-8")
                raw_lines = raw_text.splitlines()
                cleaned_lines = strip_lean_code(raw_text).splitlines()
                while len(cleaned_lines) < len(raw_lines):
                    cleaned_lines.append("")
                all_lines = set(range(1, len(raw_lines) + 1))
                violations.extend(
                    check_changed_file(
                        rel,
                        raw_text,
                        cleaned_lines,
                        all_lines,
                        root,
                        raw_lines=raw_lines,
                        cfn_cache=cfn_cache,
                        fail_on_gf_r7=False,
                    )
                )
                if rel in scope.gf_public_section:
                    gf_counts["public_section"] += 1
                if rel in scope.gf_spec_base_defs:
                    gf_counts["spec_base_defs"] += 1
                if rel in scope.gf_fc_check_off:
                    gf_counts["fc_check_off"] += 1
                if rel in scope.gf_spec_fn_universe:
                    gf_counts["spec_fn_universe"] += 1
                if rel in scope.gf_proofs_fn_home:
                    gf_counts["proofs_fn_home"] += 1
                if rel in scope.gf_hub_imports:
                    gf_counts["hub_imports"] += 1

        leg_rels = collect_scope_legacy_files(scope, root)
        checked_legacy_files += len(leg_rels)
        for leg_rel in leg_rels:
            if leg_rel in baseline:
                cur_loc = len((root / leg_rel).read_text(encoding="utf-8").splitlines())
                if cur_loc > baseline[leg_rel]:
                    violations.append(
                        f"{leg_rel}:1: legacy file grew above baseline ({baseline[leg_rel]} -> {cur_loc} LOC)"
                    )
            if leg_rel in scope.gf_ported_lock:
                gf_counts["ported_lock"] += len(scope.gf_ported_lock[leg_rel])
        ported = _collect_ported_fns(scope, root)
        violations.extend(_check_r11_on_files(scope, leg_rels, ported, root, honor_gf=True))

    return {
        "ok": len(violations) == 0,
        "scopes": [s.name for s in selected],
        "checked_new_files": checked_new_files,
        "checked_legacy_files": checked_legacy_files,
        "grandfathered": gf_counts,
        "violations": violations,
    }


def cmd_baseline(
    root: Path, *, write: bool, prune: bool, allow_growth: str | None
) -> int:
    """Handle `baseline --write / --prune / --allow-growth`."""
    bpath = root / BASELINE_REL_PATH
    old_base = load_legacy_baseline(bpath)
    cur_map = collect_all_legacy_loc(root)

    if prune and not write:
        pruned = {k: v for k, v in old_base.items() if (root / k).is_file()}
        removed = sorted(set(old_base) - set(pruned))
        bpath.write_text(json.dumps(pruned, indent=2, sort_keys=True) + "\n", encoding="utf-8")
        print(f"baseline --prune: kept {len(pruned)} entries, removed {len(removed)}")
        return 0

    if not write:
        print("ERROR: pass --write or --prune", file=sys.stderr)
        return 2

    if old_base and allow_growth is None:
        growth: list[str] = []
        for k, new_loc in cur_map.items():
            if k not in old_base:
                growth.append(f"{k}: new legacy file ({new_loc} LOC)")
            elif new_loc > old_base[k]:
                growth.append(f"{k}: {old_base[k]} -> {new_loc} LOC")
        if growth:
            print(
                "FAIL: baseline --write refuses legacy LOC growth without "
                "`--allow-growth \"<reason>\"`:",
                file=sys.stderr,
            )
            for g in growth[:30]:
                print(f"  {g}", file=sys.stderr)
            return 1

    if allow_growth is not None and not allow_growth.strip():
        print("ERROR: --allow-growth requires a non-empty reason", file=sys.stderr)
        return 2

    merged = dict(cur_map)
    if not prune:
        for k, v in old_base.items():
            if k not in merged:
                merged[k] = v
    merged = dict(sorted(merged.items()))
    bpath.write_text(json.dumps(merged, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    total_loc = sum(merged.values())
    extra = f" (allow-growth: {allow_growth.strip()})" if allow_growth else ""
    print(f"baseline --write: wrote {len(merged)} legacy files ({total_loc} LOC) to {BASELINE_REL_PATH}{extra}")
    return 0


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="C0 per-function Spec/Proofs layout & debt guard")
    sub = parser.add_subparsers(dest="cmd", required=True)

    p_audit = sub.add_parser("audit", help="Audit full Spec/, Proofs/, and legacy trees")
    p_audit.add_argument("--root", type=Path, default=Path("."), help="Repository root")
    p_audit.add_argument("--all", action="store_true", help="Audit all 7 scopes (default)")
    p_audit.add_argument("--scope", action="append", default=None, help="Audit specific scope name(s)")
    p_audit.add_argument("--json", action="store_true", help="Emit JSON report")

    p_base = sub.add_parser("baseline", help="Manage scripts/c0_legacy_baseline.json")
    p_base.add_argument("--root", type=Path, default=Path("."), help="Repository root")
    p_base.add_argument("--write", action="store_true", help="Regenerate baseline JSON (shrink-only)")
    p_base.add_argument("--prune", action="store_true", help="Prune deleted files from baseline JSON")
    p_base.add_argument("--allow-growth", default=None, help="Allow growth with non-empty reason")

    args = parser.parse_args(argv)
    root = args.root.resolve()

    if args.cmd == "audit":
        if args.scope:
            known = {s.name for s in SCOPES}
            unknown = [s for s in args.scope if s not in known]
            if unknown:
                print(f"ERROR: unknown scope(s): {unknown} (valid: {sorted(known)})", file=sys.stderr)
                return 2
        res = audit_scopes(root, scope_names=args.scope)
        if args.json:
            print(json.dumps(res, indent=2))
        else:
            gf = res["grandfathered"]
            gf_str = ", ".join(f"{k}={v}" for k, v in gf.items() if v)
            status = "PASS" if res["ok"] else "FAIL"
            print(
                f"c0_layout audit ({status}): {res['checked_new_files']} Spec/Proofs file(s), "
                f"{res['checked_legacy_files']} legacy file(s), "
                f"{len(res['violations'])} unexpected violation(s)"
                + (f" [grandfathered: {gf_str}]" if gf_str else "")
            )
            for v in res["violations"][:40]:
                print(f"  FAIL: {v}", file=sys.stderr)
        return 0 if res["ok"] else 1

    if args.cmd == "baseline":
        return cmd_baseline(
            root, write=args.write, prune=args.prune, allow_growth=args.allow_growth
        )

    return 2


if __name__ == "__main__":
    raise SystemExit(main())
