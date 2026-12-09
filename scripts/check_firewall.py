#!/usr/bin/env python3
"""Static incrementality-firewall linter CLI wrapper for LeanQbe module boundaries.

Delegates rule definitions, allowlists, and audit execution to `scripts/firewall/`.
Usage:
  python3 scripts/check_firewall.py [--root .] [--report-only] [--json]
"""

from __future__ import annotations

import sys
from pathlib import Path

_SCRIPTS_DIR = str(Path(__file__).resolve().parent)
if _SCRIPTS_DIR not in sys.path:
    sys.path.insert(0, _SCRIPTS_DIR)

from c0_layout import C0Scope, SCOPES  # noqa: E402, F401
from firewall import (  # noqa: E402, F401
    AMD64_PREFIXES,
    ARCH_PREFIXES,
    ARM64_PREFIXES,
    CERT_ELAB_MODS,
    CERT_MOD_RE,
    COMPILER_SPEC_MOD_RE,
    DATA_PROOF_ALLOWED_LEMMAS,
    DATA_PROOF_EXCLUDED_TOKENS,
    DATA_PROOF_SCOPED_PREFIXES,
    GUARD_LEAF_RE,
    GUARD_TARG_PROOF_RE,
    H1_BRIDGE_FORBIDDEN_MODS,
    H1_CLAIMS_GF,
    H1_CORE_FORBIDDEN_MODS,
    H1_SCOPE_RE,
    INL_MOD_RE,
    J1_BANNED_TOKEN_PRE_RE,
    J1_BANNED_TOKEN_RE,
    J1_FORBIDDEN_IN_TIER0_MOD_PREFIXES,
    J1_NATIVE_DECIDE_ALLOWLIST,
    J1_PEDAGOGICAL_BASELINE_DIRS,
    J1_TIER0_EXCLUDED_SUBDIRS,
    J1_TIER0_ROOTS,
    J1_TIER0_TOP_FILES,
    J1_TIER1_ROOTS,
    J1_TOKEN_SCAN_EXCLUDED_FILES,
    J1_TOKEN_SCAN_EXCLUDED_PREFIXES,
    LeakGroupReport,
    M1_DIRECT_EXEC_ROOTS,
    M1_EXTRA_CERT_ELAB_FILES,
    M1_VERIFIED_EXEC_ALLOWLIST,
    M2_SCOPE_RE,
    M3_ALLOWLIST_EXACT_PATHS,
    M3_ALLOWLIST_EXACT_STEMS,
    M3_EXACT_PAIR_ALLOWLIST,
    M4_PROOF_EXACT_MODS,
    M4_PROOF_PREFIXES,
    M5_KRAKEN_READONLY_ALLOWLIST,
    MODSYS_ROOTS,
    PARAM_FILE_RE,
    PROOF_TOKEN_RE,
    PURITY_FORBIDDEN_DECL_RE,
    PURITY_REF_FORBIDDEN_IMP_RE,
    PURITY_REF_GF_THEOREMS,
    PURITY_REF_PATH_RE,
    PURITY_SPEC_DEPS_RE,
    PURITY_SPEC_FIELD_START_RE,
    PURITY_SPEC_FORBIDDEN_EXACT,
    PURITY_SPEC_LEGACY_RE,
    PURITY_SPEC_NEXT_FIELD_RE,
    PURITY_SPEC_PATH_RE,
    PURITY_SPEC_RAW_IDX_RE,
    PURITY_SPEC_SHARED_LEAVES,
    PURITY_SPEC_TOP_END_RE,
    SPURIOUS_META_MODS,
    TARG_MOD_RE,
    TARG_SUFFIX_RE,
    Violation,
    _discover_modsys_files,
    check_boundary_files,
    check_data_proof_files,
    check_direct_lemmas,
    check_h1_hints_firewall,
    check_j1_jit_tier_firewall,
    check_l5_param_and_guards,
    check_m1_exec_meta_firewall,
    check_m2_build_cert_imports,
    check_m3_public_meta_allowlist,
    check_m4_proof_public_imports,
    check_m5_import_all_repo_wide,
    check_m6_hub_and_leaf_tests,
    check_purity_ref_files,
    check_purity_spec_files,
    discover_data_proof_files,
    discover_purity_ref_files,
    discover_purity_spec_files,
    extract_purity_decl,
    find_transitive_leaks,
    format_human_report,
    main,
    run_audit,
)
from firewall.allowlists import _build_purity_path_regexes  # noqa: E402, F401
from firewall.rules_boundaries import (  # noqa: E402, F401
    _discover_l5_files,
    _flag_chain_violations,
    _is_cert_elab_mod,
    _l5_arch_prefixes,
    _walk_all_imports,
)
from firewall.rules_data_purity import (  # noqa: E402, F401
    _count_pre_post_conjuncts,
    _is_forbidden_spec_import,
    _is_proof_module,
    _strip_outer_parens,
    _walk_lean_files,
)
from firewall.rules_modsys import (  # noqa: E402, F401
    _is_m1_proof_module,
    _is_m3_allowlisted,
    _is_m4_proof_tactic_module,
    _reverse_bfs_reach,
    _shortest_chain_from_imps,
    _walk_m1_shortest_proof_hits,
)
from lean_imports import (  # noqa: E402, F401
    ANY_ATTR_RE,
    BARRELS,
    DECL_RE,
    ImportStmt,
    list_lean_files,
    module_to_path,
    parse_imports,
    rel_path_to_mod,
    scan_import_all_sites,
    strip_lean_code,
)

if __name__ == "__main__":
    sys.exit(main())
