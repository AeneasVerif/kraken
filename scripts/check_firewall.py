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
from firewall import *  # noqa: E402, F401, F403
from firewall import _discover_modsys_files, main  # noqa: E402, F401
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
