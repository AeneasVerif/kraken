"""Allowlists, grandfather sets, scope regexes, and module matchers for firewall rules."""

from __future__ import annotations

import re
import sys
from collections.abc import Iterable, Mapping
from pathlib import Path

_SCRIPTS_DIR = str(Path(__file__).resolve().parent.parent)
if _SCRIPTS_DIR not in sys.path:
    sys.path.insert(0, _SCRIPTS_DIR)

from _lean_lexer import BANNED_TOKEN_CORE_WORDS_S, SORRY_AX_NEGATIVE_TEST_ALLOWLIST  # noqa: E402
from c0_layout import C0Scope, SCOPES  # noqa: E402
from lean_imports import (  # noqa: E402
    BannedTokenScanner,
    NATIVE_CFG_PRE_RE_S,
    NATIVE_CFG_RE_S,
    PROG_OVERRIDE_RE_S,
)

TARG_MOD_RE = re.compile(r"^LeanQbe\.T\.(?:Amd64|Arm64)\.Targ(?:Lemmas)?$")
COMPILER_SPEC_MOD_RE = re.compile(r"^LeanQbe\.T\.[A-Za-z0-9_]+Spec$")
SPURIOUS_META_MODS: frozenset[str] = frozenset(
    f"LeanQbe.T.{m}" for m in ("PrintC", "PrintCpp", "PrintQbe", "Legal")
)
DATA_PROOF_ALLOWED_LEMMAS: frozenset[str] = frozenset({"LeanQbe.T.MainLemmas"})
PROOF_TOKEN_RE = re.compile(r"(?:Proof|Lemmas|Audit|Spec)")
DATA_PROOF_SCOPED_PREFIXES: tuple[str, ...] = ("LeanQbe.T.Examples.Kissat.Src.",)
DATA_PROOF_EXCLUDED_TOKENS: tuple[str, ...] = (
    "Proof", "Lemmas", "Audit", "Spec", "Tactics", "Util",
)
TARG_SUFFIX_RE = re.compile(r"\.Targ(?:Lemmas)?$")
PARAM_FILE_RE = re.compile(r"^LeanQbe/T/(Amd64|Arm64)/[^/]+Param\.lean$")
GUARD_LEAF_RE = re.compile(r"^LeanQbeTest/T/[^/]*CompileGuard[^/]*\.lean$")
CERT_MOD_RE = re.compile(r"^LeanQbe\.T\.(?:Amd64|Arm64)\..*Cert.*$")
INL_MOD_RE = re.compile(
    r"^LeanQbe\.T\.Examples\.Kissat\.(?:Full.*Inl(?:Base|[0-9]+)?|Build\.Inl\..*)$"
)
GUARD_TARG_PROOF_RE = re.compile(
    r"^LeanQbe\.T\.(?:Amd64|Arm64)\.(?:Targ.*|ScalarTarg|.*Lemmas.*|Kissat.*)$"
)
CERT_ELAB_MODS = frozenset(
    f"LeanQbe.T.{m}"
    for m in ("MainCertInline", "MainCertScc", "MainCertSegElab", "MainCertSlices", "MainLinkSplice")
)


def _arch_prefixes(arch: str, jits: tuple[str, ...], krk: str) -> tuple[str, ...]:
    ex = tuple(
        f"LeanQbe.T.Examples.{s}.Build.{sub}{arch}."
        for s in ("Kissat", "Bitblast", "Arisca", "Cec")
        for sub in ("", "Oracle.")
    )
    lk = tuple(
        f"LeanQbe.T.Examples.LeanKernel.Accel.{j}"
        if "." in j
        else f"LeanQbe.T.Examples.LeanKernel.Accel.{j}."
        for j in jits
    )
    return (
        f"LeanQbe.T.{arch}.",
        *ex,
        f"LeanQbe.T.Examples.Vibesat.Link.{arch}",
        *lk,
        f"LeanQbe.T.Examples.NumOpt.{arch}.",
        f"LeanQbe.T.Examples.Flint.{arch}.",
        f"LeanQbe.T.Examples.BRep.{arch}.",
        f"Kraken.{krk}",
    )


AMD64_PREFIXES = _arch_prefixes("Amd64", ("JitX64", "JitWpX64", "Hook.DispatchWpX64"), "X64")
ARM64_PREFIXES = _arch_prefixes("Arm64", ("JitA64", "JitWpA64", "Hook.DispatchWpA64"), "AArch64")
ARCH_PREFIXES = (*AMD64_PREFIXES, *ARM64_PREFIXES)


def _build_purity_path_regexes(
    scopes: Iterable[C0Scope] = SCOPES,
) -> tuple[re.Pattern[str], re.Pattern[str]]:
    """Derive `P-Ref` and `P-Spec` path regexes cleanly from `c0_layout.SCOPES`."""
    roots_re = "|".join(re.escape(scope.root.rstrip("/")) for scope in scopes)
    ref_re = re.compile(rf"^(?:{roots_re})/Ref/.*\.lean$")
    spec_re = re.compile(
        rf"^(?:{roots_re})/(?:[^/]+/)*"
        r"(?:Spec/.*|Proof/Spec/.*|Proof/[^/]+/Spec[^/]*)\.lean$"
    )
    return ref_re, spec_re


PURITY_REF_PATH_RE, PURITY_SPEC_PATH_RE = _build_purity_path_regexes(SCOPES)
PURITY_FORBIDDEN_DECL_RE = re.compile(
    r"^(?:(?:public|private|protected|noncomputable|unsafe|partial|local|"
    r"scoped|meta|nonrec)\s+)*"
    r"(theorem|lemma|axiom|elab|elab_rules|macro|macro_rules|syntax|declare_syntax_cat)\b"
)
PURITY_REF_FORBIDDEN_IMP_RE = re.compile(
    r"(?:^|\.)(?:Kraken|Frontend\.C0|T\.Logic|Src|Spec|Proof)(?:\.|$)"
)
# Pre-existing `theorem` declarations in `Bitblast/Ref/*` (3 files, shrink-only).
PURITY_REF_GF_THEOREMS: dict[str, frozenset[str]] = {
    f"LeanQbe/T/Examples/Bitblast/Ref/{mod}.lean": frozenset(names.split())
    for mod, names in (
        (
            "Aig",
            "extends_rfl extends_trans initVals_size foldl_stepVal_size evalNodes_size "
            "foldl_stepVal_getElem_lt foldl_stepVal_prefix evalNodes_extend evalNode_extend "
            "lsr1_lt_of_lt_two_mul evalLit_extend_node evalLit_extend evalNode_zero "
            "evalNode_atom arr_take_size arr_take_getElem evalNode_take_eq evalLit_take_eq "
            "take_succ_toList evalNode_gate evalLit_zero evalLit_one u32_xor1_lsr1 "
            "u32_xor1_and1 evalLit_xor_one pushNode_extends pushNode_wf pushNode_evalLit "
            "SliceDenotes.extend",
        ),
        (
            "BVProg",
            "allU32_of_isU32_and parseVars_allU32 parseCwords_allU32 parseNodes_allU32 "
            "parseWords_allU32 u32OfBytesLE_word bytesToWordsLE_wordsToBytesLE "
            "parse_wordsToBytesLE parse_of_words unsat_of_bv_solve_words",
        ),
        (
            "Tseitin",
            "litToDimacs_eval litToDimacs_neg_eval clause_sat_of_mem_eval andClauses_sat "
            "iteClauses_sat foldl_cnf_sat tseitin_sound_of_clauses u32_xor1_shr1_toNat "
            "u32_and_and1_ne_zero detectIte_bounds detectIte_evalNode gateClauses_sat "
            "tseitin_sound foldl_cnf_clauses_toList litToDimacs_bounds "
            "tseitinClauses_length_le tseitinClauses_lit_bounds validDimacs_tseitin "
            "parseDimacs_encodeDimacs_tseitin",
        ),
    )
}
PURITY_SPEC_DEPS_RE = re.compile(
    r"^(?:(?:public|private|protected|noncomputable|unsafe|partial|local|"
    r"scoped|meta|nonrec)\s+)*(?:def|abbrev)\s+deps\b"
)
PURITY_SPEC_FORBIDDEN_EXACT: frozenset[str] = frozenset(
    {
        "LeanQbe.T.Logic.C0Step",
        "LeanQbe.T.Logic.ControlComb",
        "LeanQbe.T.Logic.SlabChain",
        "Kraken.SeparationTactics",
    }
)
PURITY_SPEC_SHARED_LEAVES: frozenset[str] = frozenset(
    {"Core", "Layout", "HdrView", "Header", "Inv", "Solver"}
)
PURITY_SPEC_RAW_IDX_RE = re.compile(r"\b(?:ws'?|kbuf'?|hdr)\[[0-9]+\]\?")
PURITY_SPEC_LEGACY_RE = re.compile(
    r"(?:SafetySlice|m6HdrW2aSpec|readModelFromWork|[Ss]tep13|(?:^|_)s13|S13)"
)
PURITY_SPEC_FIELD_START_RE = re.compile(r"(?:^|[\s{,])(pre|post)\s*:=", re.MULTILINE)
PURITY_SPEC_NEXT_FIELD_RE = re.compile(r"^[ \t]*(?:extFrame|pre|mem|post|postMem)\s*:=")
PURITY_SPEC_TOP_END_RE = re.compile(
    r"^(?:@\[|(?:public|private|protected|noncomputable|unsafe|partial|local|"
    r"scoped|meta|nonrec)?\s*(?:def|abbrev|structure|inductive|class|end|section|namespace)\b)"
)

# Exact per-file `[P-Spec]` grandfather ceilings (`0` new files permitted; shrink-only).
_PURITY_SPEC_GF_SPEC = """\
Examples/Arisca/Spec: Driver=31 Header=23 Module=12 Parse=13 Poly=35 Sem=2
Examples/Arisca/Spec/Driver: Base ar_check_main ar_daxpy ar_dcanon ar_dlit ar_dmul ar_do_cone
  ar_do_gate ar_dzero ar_install_rule ar_mask6 ar_setup_dynamic ar_ttsim arisca_check_aig
  arisca_check_bytes
Examples/Arisca/Spec/Header: Base ar_aalloc ar_cadd ar_cfrom_small ar_cmul ar_cneg ar_cpow2
  ar_csub ar_next_word ar_rd32 u64_mul128
Examples/Arisca/Spec/Lib: WasmGuest
Examples/Arisca/Spec/Module: Base arisca_full_solve_and_check_aig
  arisca_full_solve_and_check_bytes
Examples/Arisca/Spec/Parse: Base ar_parse_aig ar_parse_art_header_and_tables ar_pch ar_pnum
  ar_pvarint
Examples/Arisca/Spec/Poly: Base ar_add_q ar_apply ar_build_R ar_build_sp0 ar_compact ar_gallop
  ar_load_rule ar_mcmp ar_merge_products ar_mhas_from ar_msig ar_munion ar_mvanish ar_sigbit
  ar_sort_combine ar_store_rule
Examples/Bitblast/Spec: Aig=25 ArtSolver=11 Driver=17 Hdr=3 OpsCore=29 OpsDivCpop=21
  OpsShiftMul=27 Tseitin=19 Validate=11
Examples/Bitblast/Spec/Aig: Base bv_aig_beq bv_aig_init bv_aig_ite bv_aig_not bv_aig_or bv_aig_xor
  bv_hash_pair bv_lits_alloc bv_lits_mark bv_lits_release bv_mk_and
Examples/Bitblast/Spec/ArtSolver: bv_check_miter_root bv_eval_miter_with_retry bv_fill_miter_olit
  bv_solve_bytes_arisca bv_solve_bytes_arisca_native
Examples/Bitblast/Spec/Driver: Base=2 bv_eval_node=3 bv_eval_ops_core bv_eval_ops_div_cpop
  bv_eval_ops_shift_mul bv_eval_program=3 bv_init_workspace bv_solve_bytes
Examples/Bitblast/Spec/Lib: AigTemplates=2 AtSpecs=3 DriverTemplates=5 OpsCoreTemplates
  OpsDivCpopExterns=2 OpsShiftMulExterns=2
Examples/Bitblast/Spec/OpsCore: Base bv_blast_add bv_blast_and bv_blast_append
  bv_blast_bin_bitwise bv_blast_eq bv_blast_extract bv_blast_get_lsb_d bv_blast_not bv_blast_or
  bv_blast_ult bv_blast_xor bv_full_adder_carry bv_slice_ok
Examples/Bitblast/Spec/OpsDivCpop: Base bv_blast_add_into bv_blast_cpop bv_blast_cpop_layer
  bv_blast_ite_into bv_blast_ite_slice bv_blast_sub_with_borrow bv_blast_udiv bv_blast_udiv_umod
  bv_blast_umod
Examples/Bitblast/Spec/OpsShiftMul: Base bv_blast_ashr bv_blast_ashrc bv_blast_clz bv_blast_mul
  bv_blast_replicate bv_blast_reverse bv_blast_rotl bv_blast_rotr bv_blast_shift_var bv_blast_shl
  bv_blast_ushr bv_copy_lits
Examples/Bitblast/Spec/Tseitin: Base bv_coi_mark bv_dec_len bv_dimacs_write bv_lit_bytes
  bv_write_clause_end bv_write_dec bv_write_dimacs_hdr bv_write_lit
Examples/Bitblast/Spec/Validate: Base bv_count_atoms bv_read_u32 bv_validate bv_validate_node
Examples/Cec/Witness/Spec: Core
Examples/Kissat/Spec: Analyze=13 Arena=6 ArrSet=41 Compact=25 Config=36 Deduce=10 Dense=25
  Dimacs=20 DimacsDoc=50 Eliminate=17 Extend=13 Float64=35 Forward=19 HdrFrame=5 Heap=10
  Internal=6 Learn=11 Lucky=11 Minimize=14 PropSearch=19 Reduce=12 Search=23 Sweep=42 Tiers=39
  Transitive=11 Vivify=26
Examples/Kissat/Spec/Analyze: Base=25 kissat_analyze kissat_analyze_core
  kissat_analyze_failed_literal kissat_analyze_reason_side_literals
  kissat_restore_bump_analyzed_mode
Examples/Kissat/Spec/Arena: Base kissat_allocate_clause kissat_arena_next
Examples/Kissat/Spec/Backbone: Base=5 kissat_count_watches
Examples/Kissat/Spec/Backtrack: Base=2 kissat_deactivate_variable
Examples/Kissat/Spec/Clause: Base=6
Examples/Kissat/Spec/Collect: Base=3 kissat_dense_collect kissat_flush_elim_large_clauses
  kissat_flush_large_connected kissat_flush_large_watches_dedup kissat_mark_reason_clauses_impl
  kissat_move_redundant_buffered kissat_move_redundant_clauses_to_end kissat_move_redundant_pass2
  kissat_sparse_collect kissat_sparse_collect_impl kissat_sparse_sweep_clause
  kissat_watch_large_clauses
Examples/Kissat/Spec/Compact: Base=32 kissat_compact kissat_compact_arena
  kissat_compact_assign_map kissat_compact_binaries kissat_compact_flush_trail kissat_compact_heap
  kissat_compact_queue kissat_compact_queue_sift kissat_compact_record_extend
  kissat_compact_variables kissat_compacting
Examples/Kissat/Spec/Config: kissat_config_flag kissat_config_get kissat_config_has_id
  kissat_config_masks kissat_config_presets kissat_config_restartint kissat_config_stable
  kissat_config_target kissat_set_configuration
Examples/Kissat/Spec/Congruence: Base=3
Examples/Kissat/Spec/Decide: Base=3
Examples/Kissat/Spec/Deduce: Base=27 kissat_analyze_literal kissat_analyze_reason
  kissat_binary_on_the_fly_strengthen kissat_deduce_first_uip_clause
  kissat_large_on_the_fly_strengthen kissat_on_the_fly_subsume kissat_reset_analyzed
Examples/Kissat/Spec/Definition: Base=3
Examples/Kissat/Spec/Dense: Base=28 kissat_count_occurrences kissat_dense_flush_units
  kissat_dense_propagate kissat_dense_propagate_literal kissat_enter_dense_mode
  kissat_enter_dense_mode_cong kissat_enter_dense_mode_extended kissat_enter_dense_mode_opts
  kissat_forward_mark_removed_clause kissat_resume_sparse_mode kissat_resume_sparse_nosort
Examples/Kissat/Spec/Dimacs: Base kissat_check_model kissat_is_digit kissat_is_ws kissat_next_lit
  kissat_parse_header kissat_read_nat kissat_skip_clause kissat_skip_ws1 kissat_skip_ws_comments
Examples/Kissat/Spec/Eliminate: Base=47 kissat_bve_collect_occurrences
  kissat_bve_commit_resolvents kissat_bve_extend_need kissat_bve_flush_units_while_connected
  kissat_bve_weaken_clauses kissat_bve_weaken_unit kissat_elim_heap_pop kissat_elim_heap_update
  kissat_eliminate kissat_eliminate_variable kissat_eliminate_variables
  kissat_generate_resolvent_pair_lit kissat_has_elim_candidates
Examples/Kissat/Spec/Extend: Base=3 kissat_extend kissat_extend_stack kissat_unpermute_model
  kissat_weaken_binary kissat_weaken_clause
Examples/Kissat/Spec/Factor: Base=6
Examples/Kissat/Spec/Float64: Base f64s_add f64u_add f64u_add_slow f64u_div f64u_from_u64
  f64u_inv_u64 f64u_log10_u64 f64u_msb64 f64u_mul f64u_round_pack f64u_sub f64u_to_u64
  kissat_get_watermark4 kissat_nlogpown kissat_set_watermark4 u64_mul128
Examples/Kissat/Spec/Forward: Base=21 kissat_forward_check_clause kissat_forward_collect_and_sort
  kissat_forward_connect_subsumer kissat_forward_flush_large kissat_forward_reconnect_irredundant
  kissat_forward_scan_literal kissat_forward_subsume_during_elimination
  kissat_remove_duplicated_binaries
Examples/Kissat/Spec/Gates: Base=2
Examples/Kissat/Spec/Heap: Base kissat_bubble_down kissat_bubble_up kissat_pop_heap
  kissat_push_heap
Examples/Kissat/Spec/Internal: Base=2 kissat_calc_extend_cap kissat_calc_max_vars
  kissat_calc_scratch_cap kissat_classify kissat_fixed_bytes kissat_init_arenas
  kissat_init_fresh_variable kissat_init_header kissat_init_ptrs kissat_zero_tables_part1
  kissat_zero_tables_part2
Examples/Kissat/Spec/Kitten: Base
Examples/Kissat/Spec/Learn: Base=19 kissat_determine_new_level kissat_eagerly_subsume_last_learned
  kissat_learn_clause kissat_one_literal_on_conflict_level
Examples/Kissat/Spec/Lib: ArrContract
Examples/Kissat/Spec/Limits: Base=2
Examples/Kissat/Spec/Lucky: Base=16 kissat_lucky kissat_lucky_order kissat_lucky_polar
  kissat_lucky_scan
Examples/Kissat/Spec/Minimize: Base=3 kissat_minimize_literal kissat_minimize_mark
  kissat_shrink_and_minimize_impl kissat_shrink_block kissat_shrink_lower_literal
  kissat_sort_deduced_clause
Examples/Kissat/Spec/Parse: Base=4
Examples/Kissat/Spec/Probe: Base=3
Examples/Kissat/Spec/PropSearch: Base=35 kissat_flush_delayed_slow kissat_flush_delayed_watches
  kissat_flush_trail kissat_propagate_beyond_conflicts kissat_propagate_ignore
  kissat_propagate_ignore_hot kissat_propagate_watch_overflow kissat_search_propagate
Examples/Kissat/Spec/Reduce: Base=18 kissat_reduce kissat_reduce_purge kissat_reducible_less
  kissat_reducible_sift kissat_sort_reducibles
Examples/Kissat/Spec/Ref: Base=98 Dimacs=2 Sweep=21
Examples/Kissat/Spec/Reorder: Base
Examples/Kissat/Spec/Restart: Base=3
Examples/Kissat/Spec/Search: Base=14 kissat_preprocess kissat_search kissat_simplify
  kissat_solve_bytes kissat_solve_bytes_seeded
Examples/Kissat/Spec/Substitute: Base=3
Examples/Kissat/Spec/Sweep: Base=50 kissat_sweep kissat_sweep_add_cone
  kissat_sweep_add_imported_clause kissat_sweep_apply_core kissat_sweep_backbone_units
  kissat_sweep_collect_candidates kissat_sweep_equivalence_classes kissat_sweep_next_scheduled
  kissat_sweep_randomize_phases kissat_sweep_refine_partition_stack kissat_sweep_refine_signatures
  kissat_sweep_schedule_inner kissat_sweep_schedule_outer kissat_sweep_simulate kissat_sweep_solve
  kissat_sweep_substitute_arena kissat_sweep_substitute_literal kissat_sweep_variable
  kissat_sweep_variables
Examples/Kissat/Spec/Tiers: Base=2 kissat_add_ticks kissat_bump_delay
  kissat_compute_and_set_tier_limits kissat_compute_tier_limits_mode kissat_decision_rate_allow
  kissat_decision_rate_init kissat_decision_rate_update kissat_delaying kissat_get_tier1_limit
  kissat_get_tier2_limit kissat_get_watermark=2 kissat_record_glue_used kissat_reduce_delay
  kissat_set_watermark=2 kissat_sync_tier_limits kissat_tiers_ensure_init kissat_tiers_init
  kissat_update_tier_limits
Examples/Kissat/Spec/Transitive: Base=23 kissat_transitive_less kissat_transitive_reduce_literal
  kissat_transitive_reduction kissat_transitive_sort_candidates
Examples/Kissat/Spec/Vivify: Base=23 kissat_recompute_and_promote kissat_vivify
  kissat_vivify_best_implied kissat_vivify_best_watch_slice kissat_vivify_clause
  kissat_vivify_collect kissat_vivify_commit kissat_vivify_deduce kissat_vivify_finish
  kissat_vivify_instantiate kissat_vivify_mark_garbage kissat_vivify_reestablish
  kissat_vivify_sift_counts kissat_vivify_simplify kissat_vivify_sort_by_counts
  kissat_vivify_sort_schedule kissat_vivify_sort_sift kissat_vivify_subsumes_binary
  kissat_vivify_subsumes_clause kissat_vivify_tier kissat_vivify_tier_match kissat_vivify_unreason
Examples/Kissat/Spec/Walk: Base=18
Examples/Kissat/Spec/Watch: Base=3
Examples/LratBytes/Spec: Prog=19
Examples/LratBytes/Spec/Prog: lb_check_prf lb_parse_dimacs_body lb_parse_dimacs_header
  lb_rat_check lb_rat_exhaustive lb_read_add_lits lb_rup_check lrat_check_bytes
Examples/Vibesat/Spec: Cardinality=7 Search=15 XorGaussWasm=39
Examples/Vibesat/Spec/Cardinality: Base=2 vibesat_card_refute vibesat_card_uf_find
Examples/Vibesat/Spec/Lib: Wasm
Examples/Vibesat/Spec/Search: Base vibesat_preprocess_m6 vibesat_solve_bytes_wasm
Examples/Vibesat/Spec/XorGaussWasm: vg_check_base_recs vg_check_bin_evs vg_check_clause_evs
  vg_check_deriv_steps vg_clear_marks vg_expected_mask vg_popcnt32 vg_rd16 vg_rd32 vg_rd8 vg_wr16
  vg_wr32 vg_wr8 vibesat_commit_vxg1 vibesat_export_vin1 vibesat_verify_vxg1 vibesat_xorgauss_wasm
  vibesat_xorgauss_wasm_fuel
LeanLCNF/Runtime/Spec: BigNum=117 Containers=70 Ffi=60 Rt=22 Strings=71
LeanLCNF/Runtime/Spec/Lib: AllocCompat=2 NatAllocCompat=2
"""


def _expand_purity_spec_gf(spec_text: str) -> dict[str, int]:
    out: dict[str, int] = {}
    cur_dir = ""
    for line in spec_text.splitlines():
        if not line.strip():
            continue
        if not line.startswith("  "):
            cur_dir, rest = line.split(":", 1)
        else:
            rest = line
        for tok in rest.split():
            stem, _, cnt_s = tok.partition("=")
            out[f"LeanQbe/T/{cur_dir}/{stem}.lean"] = int(cnt_s) if cnt_s else 1
    return out


PURITY_SPEC_GF_MAX_VIOLS: dict[str, int] = _expand_purity_spec_gf(_PURITY_SPEC_GF_SPEC)

MODSYS_ROOTS: tuple[str, ...] = ("LeanQbe", "LeanQbeTest", "LeanQbeBootstrap0Test")
M1_DIRECT_EXEC_ROOTS: tuple[str, ...] = (
    "LeanQbe/T/MainFlat.lean",
    "LeanQbe/T/Main.lean",
    "LeanQbe/T/CompileGuard.lean",
    "LeanQbe/T/InlinePlanSeg.lean",
    "LeanQbe/T/Amd64/Isa.lean",
    "LeanQbe/T/Arm64/Isa.lean",
    "LeanQbe/T/Frontend/C0/Elab.lean",
)
# Verified fuel-free FastInterp benchmark executable (`fastinterp_bench`).
M1_VERIFIED_EXEC_ALLOWLIST: frozenset[str] = frozenset({"LeanQbe/T/FastInterp/BenchMain.lean"})
M1_EXTRA_CERT_ELAB_FILES: tuple[str, ...] = tuple(
    f"LeanQbe/T/{m}.lean"
    for m in ("MainCertLayoutStaged", "MainCertSegStaged", "MainCertInline", "MainCertScc")
)
M2_SCOPE_RE = re.compile(
    r"^(?:LeanQbe/(?:.*/)?Build/(?:Inl|Amd64|Arm64)/[^/]+\.lean"
    r"|LeanQbe/T/(?:Amd64|Arm64)/(?:[^/]*Cert[^/]*|LratBytes(?:S[0-3])?)\.lean)$"
)
M3_ALLOWLIST_EXACT_STEMS: frozenset[str] = frozenset(
    (
        "ImageCheckElabCore MainCertInline MainCertInlineMeta MainCertLayoutStaged "
        "MainCertMeta MainCertScc MainCertSegStaged MainCertFlatDecode"
    ).split()
)
M3_ALLOWLIST_EXACT_PATHS: frozenset[str] = frozenset(
    f"LeanQbe/T/Logic/FrameCalc/{m}.lean"
    for m in (
        "AC C0Stepper C0StepperCore FastProp FastPropBv Frame HeadCore HeadExpr "
        "HeadLet Heap KStep Match Registry Repack Rules Session Std/Addr Std/Array "
        "Std/Bytes Std/C0 Std/List Std/Store Steps Tactic"
    ).split()
)
M3_EXACT_PAIR_ALLOWLIST: dict[str, frozenset[str]] = {
    "LeanQbe/T/FlatLemmas.lean": frozenset({"Lean.Elab.Tactic.Basic"}),
}
M4_PROOF_EXACT_MODS: frozenset[str] = frozenset(
    {"LeanQbe.T.Logic.ControlComb", "Kraken.SeparationTactics"}
)
M4_PROOF_PREFIXES: tuple[str, ...] = ("LeanQbe.T.Logic.C0Step",)
M5_KRAKEN_READONLY_ALLOWLIST: dict[str, frozenset[str]] = {
    "LeanQbe/T/Amd64/PrintAsm0Lemmas.lean": frozenset(
        {"Kraken.X64.PrintATT", "Kraken.X64.PrintIntel"}
    ),
    "LeanQbe/T/Logic/MemLemmas.lean": frozenset({"Kraken.Separation"}),
    "LeanQbe/T/OpsLemmas.lean": frozenset({"Kraken.Mem"}),
}
H1_CORE_FORBIDDEN_MODS: frozenset[str] = frozenset(
    {"LeanQbe.T.Live", "LeanQbe.T.LiveW62", "LeanQbe.T.Spill"}
)
H1_BRIDGE_FORBIDDEN_MODS: frozenset[str] = frozenset(
    {"LeanQbe.T.MainHints", "LeanQbe.T.MainSplice"}
)
H1_SCOPE_RE = re.compile(
    r"^(?:LeanQbe/(?:.*/)?Build/.*\.lean"
    r"|LeanQbe/T/Examples/Vibesat/Link(?:/.*)?\.lean"
    r"|LeanQbe/T/MainCert[^/]*\.lean"
    r"|LeanQbe/Claims/.*\.lean)$"
)
H1_CLAIMS_GF: frozenset[str] = frozenset(
    f"LeanQbe/Claims/{arch}/{mod}.lean"
    for arch in ("Arm64", "X64")
    for mod in ("AsmV2", "Compiler", "Kernels", "LcnfRuntime", "Lrat", "WasmSfi")
)

J1_TIER0_ROOTS: tuple[str, ...] = (
    "LeanQbe", "LeanQbeTest", "LeanQbeBootstrap0Test", "Kraken", "scripts", "test", "tools",
)
J1_TIER0_TOP_FILES: frozenset[str] = frozenset(
    (
        "LeanQbe.lean LeanQbeAmd64.lean LeanQbeArm64.lean LeanQbeBootstrap0.lean "
        "LeanQbeClaimsCore.lean LeanQbeClaimsX64.lean LeanQbeClaimsArm64.lean "
        "LeanQbeBedrock2.lean Kraken.lean KrakenAArch64.lean KrakenRISCV.lean "
        "Main.lean MainArm64.lean Att2Intel.lean Bedrock2C.lean "
        "KrakenRunnerX64.lean KrakenRunnerAArch64.lean KrakenRunnerRISCV.lean "
        "scripts/AuditAxioms.lean"
    ).split()
)
J1_FORBIDDEN_IN_TIER0_MOD_PREFIXES: tuple[str, ...] = tuple(
    (
        "LeanQbeNative LeanQbe.Native LeanQbeAttest LeanQbe.Attest Tier1 Bao1xAttest "
        "Bao1xNetlist Bao1xBioNetlist SundanceTactic BvDecideQbe AttestTest AttestToy "
        "AttestGrindDirectTest WordLoop CollatzOneFile"
    ).split()
)
J1_TIER1_ROOTS: tuple[str, ...] = ("tier1", "bv_decide_qbe", "attest", "examples", "bench")
J1_TIER0_EXCLUDED_SUBDIRS: tuple[str, ...] = ()
J1_NATIVE_DECIDE_ALLOWLIST: frozenset[str] = frozenset({"examples/wordloop/WordLoopExec.lean"})
J1_PEDAGOGICAL_BASELINE_DIRS: tuple[str, ...] = ("examples/wordloop",)
J1_TOKEN_SCAN_EXCLUDED_PREFIXES: tuple[str, ...] = (
    "Kraken/AArch64/", "Kraken/X64/", "LeanQbe/Bedrock2/",
)
J1_TOKEN_SCAN_EXCLUDED_FILES: frozenset[str] = frozenset(
    (
        "Kraken.lean KrakenAArch64.lean KrakenRunnerX64.lean KrakenRunnerAArch64.lean "
        "Kraken/RISCV/TacticsTests.lean Att2Intel.lean Bedrock2C.lean LeanQbeBedrock2.lean"
    ).split()
)
J1_SORRY_AX_TEST_ALLOWLIST: frozenset[str] = SORRY_AX_NEGATIVE_TEST_ALLOWLIST
J1_ALLOWED_ATTR_EXACT: Mapping[str, frozenset[str]] = {
    "Kraken/RISCV/Parser/Elab.lean": frozenset(
        {"@[implemented_by parseMetaImpl]", "@[implemented_by parseImpl]"}
    ),
}
J1_BANNED_TOKEN_PRE_RE = re.compile(
    r"native_decide|evalNativeDecide|elabNativeDecideCore|ofReduceBool|ofReduceNat"
    r"|trustCompiler|bv_decide|sorry|mkSorry|mkLabeledSorry|admit|\baxiom\b|elabAxiom"
    r"|\b(?:attribute|extern|implemented_by)\b"
    rf"|{NATIVE_CFG_PRE_RE_S}"
)
J1_BANNED_TOKEN_RE = BannedTokenScanner(
    re.compile(
        rf"\b(?:{BANNED_TOKEN_CORE_WORDS_S})\b"
        r"|(?<!«)\baxiom\b"
        rf"|{PROG_OVERRIDE_RE_S}"
        r"|(?:@|\battribute\s*)\[[^\]]*(?:\b|«)(?:implemented_by|extern|csimp)(?:\b|»)"
        rf"|{NATIVE_CFG_RE_S}",
        re.MULTILINE,
    )
)
