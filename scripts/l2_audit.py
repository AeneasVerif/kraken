#!/usr/bin/env python3
"""Single-command deterministic L2 PR audit CLI (N11 + N9).

Consolidates mechanical L2 verification into one structured JSON report:
  1. Zero-disk `git merge-tree --write-tree` against `refs/heads/leanqbe/main`
  2. Exact diff stats, `git diff --check`, and optional `--allow <regex>` scope
  3. Static `.lean` hygiene: `<= 100` cols, `< 2,500` LOC, `0` `@[expose]` on
     theorems/lemmas, `0` banned tokens, and `import all` audit
  4. `sync_hubs.py --check --strict` and `check_firewall.py --require-isa`
     (+ `--data-proof` automatically when supported)
  5. `rdeps_scope.py` + N9 `<60s` Cross-Subsystem Core Canary Frontier trigger
  6. Kernel `collectAxioms` (`⊆ std3`) + `!ci.isUnsafe` audit
  7. Optional `--abi-diff` and C0 SHA-256 memoized ASan+UBSan verification
"""

from __future__ import annotations

import argparse
import collections
import contextlib
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Iterator

SCRIPTS_DIR = Path(__file__).resolve().parent
sys.path.insert(0, str(SCRIPTS_DIR))

from _common import (  # noqa: E402
    audit_axioms_cache_key,
    ensure_worktree,
    format_audit_manifest,
    read_blob_at_commit,
    resolve_audit_axioms_bin,
    resolve_commit,
    resolve_script,
    run_git,
    systemd_scope_available,
    wrap_build_cmd,
)
from lean_imports import (  # noqa: E402
    ARM_PFX,
    AXIOM_DECL_RE,
    BANNED_TOKEN_RE,
    BARRELS,
    DEFAULT_MAX_COL,
    DEFAULT_MAX_LOC,
    DEFAULT_MAX_PROOF_THM_LOC,
    EXE_ROOT_TO_TARGET,
    X64_PFX,
    audit_lean_source,
    classify_module_arch,
    collect_active_headlines,
    collect_hygiene_violations,
    collect_lean_rdeps,
    is_kraken_path as _is_kraken_path,
    is_standalone_non_lake_path,
    mod_to_rel_path,
    modules_to_lake_targets,
    rel_path_to_mod,
    strip_lean_code,
)

from rdeps_scope import compute_rdeps  # noqa: E402

MAX_LOC = DEFAULT_MAX_LOC
MAX_COL = DEFAULT_MAX_COL
MAX_PROOF_THM_LOC = DEFAULT_MAX_PROOF_THM_LOC
CANARY_RDEPS_THRESHOLD = 50
RDEPS_BUILD_CAP = 250
AXIOM_AUDIT_CHUNK_SIZE = 12
C0_ASAN_CACHE_PATH = Path("/tmp/leanqbe_verified_c0_asan.json")

CANARY_FRONTIER: tuple[str, ...] = (
    "LeanQbe.T.CoreHub",
    "LeanQbe.T.PassFlatKit",
    "LeanQbe.T.Wasm.BulkSafety",
    "LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtHeap",
    "LeanQbe.T.MainLinkReuseLegalCalls",
    "LeanQbe.T.Amd64.Targ",
    "LeanQbe.T.Arm64.Targ",
    "LeanQbe.T.Amd64.KissatFidelityParam",
    "LeanQbe.T.Arm64.KissatFidelityParam",
    "LeanQbeTest.T.KissatFidelityCompileGuardX64",
    "LeanQbeTest.T.KissatFidelityCompileGuardArm64",
    "LeanQbe.T.Examples.Kissat.Proofs.Vivify",
    "LeanQbe.T.Examples.Kissat.Proofs.Factor",
    "LeanQbeTest.T.Std3GuardTest",
    "LeanQbe.T.Examples.Cpc.Audit",
    "LeanQbe.T.Examples.Crypto.ChaChaPoly.Cert",
)

CORE_TRIGGER_RE = re.compile(
    r"^(?:lean-toolchain"
    r"|Main(?:Arm64)?\.lean"
    r"|LeanQbe/T/(?:IL|Target|Main[^/]*|Inline[^/]*|MainCertInline[^/]*)\.lean"
    r"|LeanQbe/T/Logic/.*\.lean"
    r"|LeanQbe/T/Native/Std3Guard(?:Elab|C|CInit)\.lean"
    r"|scripts/AuditAxioms(?:IR|C|CInit)?\.lean"
    r"|tier1/Bao1xNetlist/JitCecCore\.lean"
    r"|LeanQbe/T/(?:Amd64|Arm64)/Targ(?:Lemmas)?\.lean)$"
)


def run_merge_tree(repo: Path, base_sha: str, target_sha: str) -> dict[str, object]:
    """Run zero-disk `git merge-tree --write-tree` between two commits."""
    res = run_git(repo, "merge-tree", "--write-tree", base_sha, target_sha)
    lines = [ln.strip() for ln in res.stdout.splitlines() if ln.strip()]
    tree = lines[0] if lines and re.fullmatch(r"[0-9a-f]{40}", lines[0]) else None
    conflicts = [ln for ln in lines[1:] if "CONFLICT" in ln]
    return {
        "status": "pass" if res.returncode == 0 else "fail",
        "clean": res.returncode == 0,
        "tree": tree,
        "conflicts": conflicts[:20],
        "stderr": res.stderr.strip()[:400] if res.returncode != 0 else "",
    }


def collect_diff_stats(
    repo: Path, base_sha: str, target_sha: str, allow_regex: str | None = None
) -> dict[str, object]:
    """Compute exact diff stats, whitespace check, and `--allow` compliance."""
    ns_res = run_git(repo, "diff", "--name-status", base_sha, target_sha, check=True)
    num_res = run_git(repo, "diff", "--numstat", base_sha, target_sha, check=True)
    chk_res = run_git(repo, "diff", "--check", base_sha, target_sha)

    files: list[str] = []
    deletions: list[str] = []
    statuses: dict[str, str] = {}
    for ln in ns_res.stdout.splitlines():
        if not ln.strip():
            continue
        parts = ln.split("\t")
        st = parts[0]
        path = parts[-1]
        files.append(path)
        statuses[path] = st
        if st.startswith("D"):
            deletions.append(path)

    added_loc = 0
    deleted_loc = 0
    for ln in num_res.stdout.splitlines():
        if not ln.strip():
            continue
        parts = ln.split("\t", 2)
        if len(parts) < 3:
            continue
        if parts[0].isdigit():
            added_loc += int(parts[0])
        if parts[1].isdigit():
            deleted_loc += int(parts[1])

    disallowed: list[str] = []
    if allow_regex:
        pat = re.compile(allow_regex)
        disallowed = [f for f in files if not pat.search(f)]

    ws_issues = [ln for ln in chk_res.stdout.splitlines() if ln.strip()]
    ok = (chk_res.returncode == 0) and (not disallowed)
    return {
        "status": "pass" if ok else "fail",
        "files_changed": len(files),
        "added_loc": added_loc,
        "deleted_loc": deleted_loc,
        "files": files,
        "statuses": statuses,
        "deletions": deletions,
        "disallowed_files": disallowed,
        "whitespace_ok": chk_res.returncode == 0,
        "whitespace_issues": ws_issues[:20],
    }


_IMPLEMENTED_BY_ATTR_RE = re.compile(r"@\[[^\]]*\bimplemented_by\b")


def _is_native_path(rel_path: str | Path) -> bool:
    """Return True if `rel_path` resides in the standalone `native/` package."""
    p = rel_path if isinstance(rel_path, Path) else Path(rel_path)
    return bool(p.parts) and p.parts[0] == "native"


def _is_native_gate_path(rel_path: str | Path) -> bool:
    """Return True if `rel_path` is covered by `native/check.sh` (`native/` or `attest/`)."""
    p = rel_path if isinstance(rel_path, Path) else Path(rel_path)
    return bool(p.parts) and p.parts[0] in ("native", "attest")


def _native_banned_hits(text: str) -> list[dict[str, object]]:
    """Re-scan `native/` Lean source for banned tokens, exempting `@[extern` attrs."""
    cleaned = strip_lean_code(text)
    banned_by_line: dict[int, str] = {}
    for m in _IMPLEMENTED_BY_ATTR_RE.finditer(cleaned):
        lineno = cleaned[: m.start()].count("\n") + 1
        banned_by_line.setdefault(lineno, m.group(0).replace("\n", " ")[:90])
    for idx, raw_clean in enumerate(cleaned.splitlines(), 1):
        code = raw_clean.strip()
        if code and (BANNED_TOKEN_RE.search(code) or AXIOM_DECL_RE.search(code)):
            banned_by_line.setdefault(idx, code[:90])
    return [{"line": ln, "text": banned_by_line[ln]} for ln in sorted(banned_by_line)]


def audit_lean_text(rel_path: str, text: str) -> dict[str, object]:
    """Audit a single `.lean` source string for hygiene invariants."""
    rep = audit_lean_source(
        rel_path,
        text,
        max_loc=MAX_LOC,
        max_col=MAX_COL,
        max_proof_thm_loc=MAX_PROOF_THM_LOC,
    )
    if _is_native_path(rel_path) and rep["banned_hits"]:
        rep["banned_hits"] = _native_banned_hits(text)
    return rep


def audit_static_hygiene(
    repo: Path,
    target_sha: str,
    changed_files: list[str],
    deletions: set[str],
    *,
    base_sha: str | None = None,
) -> dict[str, object]:
    """Run LOC, line-width, `@[expose]`, banned-token, `import all`, and P0-5 checks."""
    lean_files = [
        f for f in changed_files if f.endswith(".lean") and f not in deletions
    ]
    file_reports: list[dict[str, object]] = []
    violations: list[str] = []
    total_import_all = 0
    max_loc = 0
    max_col = 0

    for rel in lean_files:
        txt = read_blob_at_commit(repo, target_sha, rel)
        if txt is None:
            continue
        rep = audit_lean_text(rel, txt)
        file_reports.append(rep)
        loc = int(rep["loc"])  # type: ignore[arg-type]
        max_loc = max(max_loc, loc)
        total_import_all += int(rep["total_import_all"])  # type: ignore[arg-type]
        for ln_info in rep["long_lines"]:  # type: ignore[attr-defined]
            max_col = max(max_col, int(ln_info["cols"]))
        base_loc: int | None = None
        if rep["over_loc"] and base_sha:
            base_txt = read_blob_at_commit(repo, base_sha, rel)
            if base_txt is not None:
                base_loc = len(base_txt.splitlines())
        violations.extend(
            collect_hygiene_violations(
                rel,
                rep,
                base_loc=base_loc,
                max_loc=MAX_LOC,
                max_col=MAX_COL,
                max_proof_thm_loc=MAX_PROOF_THM_LOC,
                first_long_line_only=True,
                banned_label="banned token",
            )
        )

    return {
        "status": "pass" if not violations else "fail",
        "checked_lean_files": len(file_reports),
        "max_loc": max_loc,
        "max_col_violation": max_col,
        "total_import_all": total_import_all,
        "violations": violations[:40],
    }


@contextlib.contextmanager
def target_worktree_ctx(
    repo: Path, target_sha: str, *, worktree_pool: Path | None, dry_run: bool
) -> Iterator[Path]:
    """Provide a clean checkout worktree at `target_sha`."""
    head_res = run_git(repo, "rev-parse", "HEAD")
    dirty_res = run_git(repo, "status", "--porcelain")
    if (
        dry_run
        and head_res.returncode == 0
        and head_res.stdout.strip() == target_sha
        and not dirty_res.stdout.strip()
    ):
        yield repo
        return

    if dry_run or worktree_pool is None:
        with tempfile.TemporaryDirectory(prefix="l2-audit-wt-") as td:
            wt = Path(td) / "wt"
            run_git(repo, "worktree", "add", "--detach", str(wt), target_sha, check=True)
            try:
                yield wt
            finally:
                run_git(repo, "worktree", "remove", "--force", str(wt))
                run_git(repo, "worktree", "prune")
        return

    pool = worktree_pool.resolve()
    ensure_worktree(repo, pool, target_sha, checkout_detached=True)
    yield pool


def run_sync_hubs_check(wt: Path) -> dict[str, object]:
    """Run `sync_hubs.py --check --strict` against `wt`."""
    script = resolve_script(wt, "sync_hubs.py", SCRIPTS_DIR)
    res = subprocess.run(
        [
            "timeout",
            "60",
            sys.executable,
            "-B",
            str(script),
            "--root",
            str(wt),
            "--check",
            "--strict",
        ],
        capture_output=True,
        text=True,
        check=False,
    )
    return {
        "status": "pass" if res.returncode == 0 else "fail",
        "output": (res.stdout or res.stderr).strip()[:500],
    }


def run_firewall_check(wt: Path) -> dict[str, object]:
    """Run `check_firewall.py --require-isa` (+ `--data-proof` if supported)."""
    script = resolve_script(wt, "check_firewall.py", SCRIPTS_DIR)
    help_res = subprocess.run(
        [sys.executable, "-B", str(script), "--help"],
        capture_output=True,
        text=True,
        check=False,
    )
    help_text = help_res.stdout + help_res.stderr
    has_data_proof = "--data-proof" in help_text
    cmd = [
        "timeout",
        "60",
        sys.executable,
        "-B",
        str(script),
        "--root",
        str(wt),
        "--require-isa",
        "--json",
    ]
    for flag in ("--data-proof", "--purity-ref", "--purity-spec", "--modsys"):
        if flag in help_text:
            cmd.append(flag)
    res = subprocess.run(cmd, capture_output=True, text=True, check=False)
    parsed = None
    try:
        parsed = json.loads(res.stdout)
    except json.JSONDecodeError:
        parsed = None
    return {
        "status": "pass" if res.returncode == 0 else "fail",
        "data_proof_flag": has_data_proof,
        "report": parsed if parsed is not None else (res.stdout or res.stderr).strip()[:500],
    }


def run_native_check(
    wt: Path,
    changed_files: list[str],
    deletions: set[str],
) -> dict[str, object]:
    """Run `native/check.sh --static-only` when files under `native/` or `attest/` changed."""
    native_changed = [f for f in changed_files if _is_native_gate_path(f)]
    if not native_changed:
        return {"status": "skip", "reason": "no_native_changes"}
    if all(f in deletions for f in native_changed) and not (wt / "native").exists():
        return {"status": "skip", "reason": "native_removed"}
    script = wt / "native" / "check.sh"
    if not script.is_file():
        return {
            "status": "fail",
            "changed_files": native_changed,
            "output": "missing native/check.sh",
        }
    res = subprocess.run(
        ["timeout", "90", "bash", str(script), "--static-only"],
        cwd=str(wt),
        capture_output=True,
        text=True,
        check=False,
    )
    combined = "\n".join(
        part for part in (res.stdout.strip(), res.stderr.strip()) if part
    )
    return {
        "status": "pass" if res.returncode == 0 else "fail",
        "changed_files": native_changed,
        "output": combined[:800],
    }


def compute_exact_lean_rdeps(
    wt: Path, changed_files: list[str]
) -> tuple[list[str], list[str]]:
    """Compute exact non-barrel reverse-import closure of changed `.lean` files."""
    seeds: set[str] = set()
    for f in changed_files:
        if not f.endswith(".lean"):
            continue
        p = wt / f
        if not p.is_file():
            continue
        rel = Path(f)
        if _is_kraken_path(rel) or is_standalone_non_lake_path(rel):
            continue
        mod = rel_path_to_mod(rel)
        if mod not in BARRELS:
            seeds.add(mod)
    if not seeds:
        return [], []
    rdeps = collect_lean_rdeps(wt, seeds, barrels=BARRELS, max_rdeps=None)
    return sorted(seeds), (rdeps or [])


def plan_rdeps_and_canary(
    wt: Path,
    changed_files: list[str],
    base_sha: str,
) -> dict[str, object]:
    """Compute `rdeps_scope.py` result and N9 Core Canary Frontier targets."""
    root_changed = [f for f in changed_files if not _is_native_gate_path(f)]
    if changed_files and not root_changed:
        capped_mods: list[str] | None = []
    else:
        capped_mods = compute_rdeps(
            wt,
            root_changed,
            max_rdeps=RDEPS_BUILD_CAP,
            base=base_sha,
        )
        if capped_mods is not None:
            capped_mods = [
                m
                for m in capped_mods
                if not is_standalone_non_lake_path(mod_to_rel_path(m))
            ]
    seeds, exact_mods = compute_exact_lean_rdeps(wt, changed_files)
    core_touched = [f for f in changed_files if CORE_TRIGGER_RE.match(f)]
    canary_triggered = (
        len(exact_mods) > CANARY_RDEPS_THRESHOLD or bool(core_touched)
    )
    present_canary = [
        m for m in CANARY_FRONTIER if (wt / mod_to_rel_path(m)).is_file()
    ]
    absent_canary = [m for m in CANARY_FRONTIER if m not in present_canary]

    build_targets: list[str] = []
    if canary_triggered:
        build_targets.extend(present_canary)
        if capped_mods is not None:
            build_targets.extend(modules_to_lake_targets(capped_mods))
        else:
            build_targets.extend(modules_to_lake_targets(seeds))
    elif capped_mods is not None:
        build_targets.extend(modules_to_lake_targets(capped_mods))
    elif seeds:
        build_targets.extend(modules_to_lake_targets(seeds))

    dedup_targets = sorted(set(build_targets))
    return {
        "rdeps_capped_pass": capped_mods is not None,
        "rdeps_capped_count": len(capped_mods) if capped_mods is not None else None,
        "exact_rdeps_count": len(exact_mods),
        "exact_rdeps_sample": exact_mods[:25],
        "seed_mods": seeds,
        "core_files_touched": core_touched,
        "canary_triggered": canary_triggered,
        "canary_present": present_canary,
        "canary_absent": absent_canary,
        "build_targets": dedup_targets,
    }


def execute_lake_build(
    wt: Path, targets: list[str], timeout_sec: int = 600
) -> dict[str, object]:
    """Run wrapped `lake build --wfail` over `targets`."""
    if not targets:
        return {"status": "skip", "reason": "no_targets", "targets": []}
    cmd = wrap_build_cmd(
        ["lake", "build", "--wfail", *targets], timeout_sec=timeout_sec
    )
    res = subprocess.run(
        cmd, cwd=str(wt), capture_output=True, text=True, check=False
    )
    err_lines = [
        ln
        for ln in (res.stdout + "\n" + res.stderr).splitlines()
        if "error" in ln.lower() or "warning:" in ln.lower()
    ]
    return {
        "status": "pass" if res.returncode == 0 else "fail",
        "returncode": res.returncode,
        "target_count": len(targets),
        "targets": targets,
        "errors": err_lines[:30],
    }


def collect_active_headlines_for_mods(
    wt: Path, mods: set[str]
) -> dict[str, list[str]]:
    """Map audited module -> headline constants from `scripts/headlines.d/*.txt`."""
    out: dict[str, list[str]] = collections.defaultdict(list)
    for mod, const in collect_active_headlines(wt):
        if mod in mods:
            out[mod].append(const)
    return out


def _chunk_modules(mods: list[str], chunk_size: int) -> list[list[str]]:
    """Split module list into chunks of at most `chunk_size` elements."""
    if chunk_size <= 0:
        raise ValueError(f"chunk_size must be positive, got {chunk_size}")
    return [mods[i : i + chunk_size] for i in range(0, len(mods), chunk_size)]


def run_axiom_audit(
    wt: Path,
    built_targets: list[str],
    *,
    dry_run: bool,
    chunk_size: int = AXIOM_AUDIT_CHUNK_SIZE,
) -> dict[str, object]:
    """Run kernel `collectAxioms` + `!isUnsafe` via `audit_axioms` (with `lean --run` fallback)."""
    rev_exe = {v: k for k, v in EXE_ROOT_TO_TARGET.items()}
    mods = sorted(
        {
            rev_exe.get(t, t)
            for t in built_targets
            if not is_standalone_non_lake_path(mod_to_rel_path(rev_exe.get(t, t)))
            and (wt / mod_to_rel_path(rev_exe.get(t, t))).is_file()
        }
    )
    if not mods:
        return {"status": "skip", "reason": "no_lean_modules", "groups": []}

    headlines = collect_active_headlines_for_mods(wt, set(mods))
    arch_cache: dict[str, str] = {}
    grouped: dict[str, list[str]] = collections.defaultdict(list)
    for m in mods:
        arch = classify_module_arch(wt, m, arch_cache, set())
        grouped[arch].append(m)

    groups: list[tuple[str, list[str], list[tuple[str, str]]]] = []
    for arch in ("generic", "x64", "arm64"):
        ms = grouped.get(arch, [])
        if not ms:
            continue
        chunks = _chunk_modules(ms, chunk_size)
        for idx, chunk_ms in enumerate(chunks, 1):
            grp_name = arch if len(chunks) == 1 else f"{arch}_{idx}"
            entries = [(m, c) for m in chunk_ms for c in headlines.get(m, [])]
            groups.append((grp_name, chunk_ms, entries))
    for idx, m in enumerate(grouped.get("conflict", []), 1):
        entries = [(m, c) for c in headlines.get(m, [])]
        groups.append((f"solo_{idx}", [m], entries))

    group_meta = [
        {"group": g, "modules": ms, "headline_consts": len(entries)}
        for g, ms, entries in groups
    ]
    if dry_run:
        return {"status": "planned", "groups": group_meta}

    active_groups = [(g, ms, entries) for g, ms, entries in groups if entries]
    if not active_groups:
        return {
            "status": "skip",
            "reason": "no_headline_theorems",
            "groups": group_meta,
            "chunk_runs": [],
            "stdout": "",
            "stderr": "",
        }

    audit_bin = resolve_audit_axioms_bin(wt)
    use_systemd = systemd_scope_available()

    if audit_bin is not None:
        with tempfile.TemporaryDirectory(prefix="l2-axioms-") as td:
            manifest_p = Path(td) / "audit_manifest.txt"
            manifest_p.write_text(
                format_audit_manifest((g, entries) for g, _, entries in active_groups),
                encoding="utf-8",
            )
            cmd = wrap_build_cmd(
                ["lake", "env", str(audit_bin), str(manifest_p)],
                timeout_sec=180,
                use_systemd=use_systemd,
            )
            res = subprocess.run(
                cmd, cwd=str(wt), capture_output=True, text=True, check=False
            )
        ok = res.returncode == 0
        chunk_runs = [
            {
                "group": g,
                "module_count": len(ms),
                "headline_consts": len(entries),
                "status": "pass" if ok else "fail",
                "returncode": res.returncode,
                "backend": "audit_axioms",
            }
            for g, ms, entries in active_groups
        ]
        return {
            "status": "pass" if ok else "fail",
            "backend": "audit_axioms",
            "audit_axioms_bin": str(audit_bin),
            "groups": group_meta,
            "chunk_runs": chunk_runs,
            "stdout": res.stdout.strip()[:1200],
            "stderr": res.stderr.strip()[:1200],
        }

    # Safe fallback when compiled `audit_axioms` isn't built yet: run
    # `scripts/AuditAxioms.lean` per active group via `lake env lean --run`.
    # Note: `AuditAxioms.lean` imports `scripts.AuditAxiomsIR`, so this path
    # requires `scripts/AuditAxiomsIR.olean` (build via `lake build audit_axioms`
    # or `lake build AuditAxiomsIR`); if absent, a non-zero exit is annotated below.
    audit_src = resolve_script(wt, "AuditAxioms.lean", SCRIPTS_DIR)
    ir_src = audit_src.parent / "AuditAxiomsIR.lean"
    ir_olean = wt / ".lake" / "build" / "lib" / "lean" / "scripts" / "AuditAxiomsIR.olean"
    if not audit_src.is_file():
        return {
            "status": "fail",
            "backend": "lean_run_fallback",
            "reason": f"missing {audit_src}",
            "groups": group_meta,
            "chunk_runs": [],
            "stdout": "",
            "stderr": f"missing {audit_src}",
        }

    all_ok = True
    stdout_parts: list[str] = []
    stderr_parts: list[str] = []
    chunk_runs = []
    with tempfile.TemporaryDirectory(prefix="l2-axioms-fb-") as td:
        td_p = Path(td)
        for grp, ms, entries in active_groups:
            manifest_p = td_p / f"{grp}.txt"
            manifest_p.write_text(
                format_audit_manifest([(grp, entries)]), encoding="utf-8"
            )
            cmd = wrap_build_cmd(
                ["lake", "env", "lean", "--run", str(audit_src), str(manifest_p)],
                timeout_sec=180,
                use_systemd=use_systemd,
            )
            res = subprocess.run(
                cmd, cwd=str(wt), capture_output=True, text=True, check=False
            )
            out_s = res.stdout.strip()
            err_s = res.stderr.strip()
            # Lean 4.38 forbids `lean --run` on modules with `[init]` declarations
            # (e.g. `scripts/AuditAxioms.lean`), and fresh worktrees lack
            # `scripts/AuditAxiomsIR.olean`. Build & run compiled `audit_axioms`.
            combined_fb = f"{out_s}\n{err_s}"
            needs_compiled_audit = res.returncode != 0 and (
                "cannot evaluate `[init]` declaration" in combined_fb
                or (ir_src.is_file() and not ir_olean.is_file())
                or "unknown module prefix 'scripts'" in combined_fb
            )
            if needs_compiled_audit:
                local_bin = wt / ".lake" / "build" / "bin" / "audit_axioms"
                audit_key = audit_axioms_cache_key(wt)
                local_key = wt / ".lake" / "build" / "bin" / "audit_axioms.key"
                bin_fresh = (
                    local_bin.is_file()
                    and os.access(local_bin, os.X_OK)
                    and (
                        audit_key is None
                        or (
                            local_key.is_file()
                            and local_key.read_text(encoding="utf-8").strip() == audit_key
                        )
                    )
                )
                if not bin_fresh:
                    bcmd = wrap_build_cmd(
                        ["lake", "build", "--wfail", "audit_axioms"],
                        timeout_sec=300,
                        use_systemd=use_systemd,
                    )
                    bres = subprocess.run(
                        bcmd, cwd=str(wt), capture_output=True, text=True, check=False
                    )
                    if bres.returncode == 0 and audit_key is not None:
                        try:
                            local_key.write_text(f"{audit_key}\n", encoding="utf-8")
                        except OSError:
                            pass
                if local_bin.is_file() and os.access(local_bin, os.X_OK):
                    rcmd = wrap_build_cmd(
                        ["lake", "env", str(local_bin), str(manifest_p)],
                        timeout_sec=180,
                        use_systemd=use_systemd,
                    )
                    res = subprocess.run(
                        rcmd, cwd=str(wt), capture_output=True, text=True, check=False
                    )
                    out_s = res.stdout.strip()
                    err_s = res.stderr.strip()
            if res.returncode != 0 and ir_src.is_file() and not ir_olean.is_file():
                hint = (
                    f"missing {ir_olean}; build `lake build audit_axioms` "
                    "(or `lake build AuditAxiomsIR`)"
                )
                err_s = f"{err_s}\n{hint}" if err_s else hint
            if out_s:
                stdout_parts.append(out_s)
            if err_s:
                stderr_parts.append(err_s)
            ok_chunk = res.returncode == 0
            if not ok_chunk:
                all_ok = False
            chunk_runs.append(
                {
                    "group": grp,
                    "module_count": len(ms),
                    "headline_consts": len(entries),
                    "status": "pass" if ok_chunk else "fail",
                    "returncode": res.returncode,
                    "backend": "lean_run_fallback",
                }
            )
    return {
        "status": "pass" if all_ok else "fail",
        "backend": "lean_run_fallback",
        "groups": group_meta,
        "chunk_runs": chunk_runs,
        "stdout": "\n".join(stdout_parts)[:1200],
        "stderr": "\n".join(stderr_parts)[:1200],
    }


def extract_c0_sha256(
    wt: Path, c0_target: str
) -> tuple[str | None, Path | None, str]:
    """Extract C0-direct C99 into a temp file and return `(sha256, tmp_path, err)`."""
    ext = wt / "bench" / "kissat" / "extract_c0_direct.py"
    if not ext.is_file():
        return None, None, f"missing {ext}"
    fd, raw_path = tempfile.mkstemp(prefix="l2-c0-", suffix=".c")
    os.close(fd)
    out_p = Path(raw_path)
    res = subprocess.run(
        [
            "timeout",
            "30",
            sys.executable,
            "-B",
            str(ext),
            "--target",
            c0_target,
            "--out",
            str(out_p),
        ],
        cwd=str(wt),
        capture_output=True,
        text=True,
        check=False,
    )
    if res.returncode != 0:
        out_p.unlink(missing_ok=True)
        return None, None, (res.stderr or res.stdout).strip()[:400]
    digest = hashlib.sha256(out_p.read_bytes()).hexdigest()
    return digest, out_p, ""


def load_c0_memo(cache_path: Path) -> dict[str, object]:
    """Load `/tmp/leanqbe_verified_c0_asan.json` safely."""
    if not cache_path.is_file():
        return {}
    try:
        data = json.loads(cache_path.read_text(encoding="utf-8"))
        return data if isinstance(data, dict) else {}
    except (json.JSONDecodeError, OSError):
        return {}


def save_c0_memo(cache_path: Path, data: dict[str, object]) -> None:
    """Atomically persist C0 SHA-256 ASan verification memo cache."""
    cache_path.parent.mkdir(parents=True, exist_ok=True)
    fd, tmp_raw = tempfile.mkstemp(
        prefix=cache_path.name + ".", dir=str(cache_path.parent)
    )
    os.close(fd)
    tmp_p = Path(tmp_raw)
    tmp_p.write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")
    os.replace(tmp_p, cache_path)


def run_c0_asan_check(
    wt: Path,
    c0_target: str | None,
    target_sha: str,
    *,
    dry_run: bool,
    cache_path: Path = C0_ASAN_CACHE_PATH,
) -> dict[str, object]:
    """Run SHA-256 memoized C0-direct ASan+UBSan canary verification."""
    if not c0_target:
        return {"status": "skip", "reason": "not_requested"}
    digest, tmp_c, err = extract_c0_sha256(wt, c0_target)
    if tmp_c is not None:
        tmp_c.unlink(missing_ok=True)
    if digest is None:
        return {"status": "fail", "target": c0_target, "error": err}

    memo_key = f"{c0_target}:{digest}"
    memo = load_c0_memo(cache_path)
    if memo.get(memo_key, {}).get("verified") is True:  # type: ignore[union-attr]
        return {
            "status": "pass",
            "target": c0_target,
            "c0_sha256": digest,
            "memo_hit": True,
        }
    if dry_run:
        return {
            "status": "planned",
            "target": c0_target,
            "c0_sha256": digest,
            "memo_hit": False,
        }

    with tempfile.TemporaryDirectory(prefix="l2-c0asan-") as td:
        td_p = Path(td)
        build_sh = wt / "bench" / "kissat" / "build_c0_direct.sh"
        bin_path = td_p / f"bench_c0direct_{c0_target}_asan"
        bres = subprocess.run(
            [
                "timeout",
                "120",
                "bash",
                str(build_sh),
                "--target",
                c0_target,
                "--asan",
                "--out-dir",
                str(td_p / "build"),
                "--out",
                str(bin_path),
            ],
            cwd=str(wt),
            capture_output=True,
            text=True,
            check=False,
        )
        if bres.returncode != 0:
            return {
                "status": "fail",
                "target": c0_target,
                "c0_sha256": digest,
                "memo_hit": False,
                "error": (bres.stderr or bres.stdout).strip()[:400],
            }

        cnf_dir = td_p / "cnfs"
        gen_py = wt / "bench" / "kissat" / "gen_canary_cnfs.py"
        gres = subprocess.run(
            ["timeout", "60", sys.executable, "-B", str(gen_py), str(cnf_dir)],
            cwd=str(wt),
            capture_output=True,
            text=True,
            check=False,
        )
        if gres.returncode != 0:
            return {
                "status": "fail",
                "target": c0_target,
                "c0_sha256": digest,
                "error": (gres.stderr or gres.stdout).strip()[:400],
            }
        cnfs = sorted(str(p) for p in cnf_dir.glob("*.cnf"))
        if not cnfs:
            return {
                "status": "fail",
                "target": c0_target,
                "c0_sha256": digest,
                "error": "no canary CNFs generated",
            }
        rres = subprocess.run(
            [
                "timeout",
                "300",
                str(bin_path),
                "--poison-work",
                "67108864",
                "2000000",
                *cnfs,
            ],
            cwd=str(wt),
            capture_output=True,
            text=True,
            check=False,
        )
        if rres.returncode != 0:
            return {
                "status": "fail",
                "target": c0_target,
                "c0_sha256": digest,
                "memo_hit": False,
                "error": (rres.stderr or rres.stdout).strip()[:500],
            }

    memo[memo_key] = {
        "verified": True,
        "target": c0_target,
        "c0_sha256": digest,
        "commit": target_sha,
    }
    save_c0_memo(cache_path, memo)
    return {
        "status": "pass",
        "target": c0_target,
        "c0_sha256": digest,
        "memo_hit": False,
        "canaries_run": len(cnfs),
    }


def _dump_mod_signatures(wt: Path, mod: str) -> dict[str, str] | None:
    """Dump public constant type strings for `mod` via Lean `Environment`."""
    lean_code = "\n".join(
        [
            "import Lean",
            "open Lean Meta",
            "#eval show IO Unit from do",
            "  initSearchPath (← findSysroot)",
            f"  let env ← importModules #[{{ module := `{mod} }}] {{}} (loadExts := false)",
            "  let targetIdx := env.getModuleIdx? `" + mod,
            "  let names := env.constants.fold (init := #[]) fun acc nm _ =>",
            "    if !nm.isInternal && env.getModuleIdxFor? nm == targetIdx then",
            "      acc.push nm",
            "    else acc",
            '  let ctx : Core.Context := { fileName := "<abi>", fileMap := default }',
            "  let st : Core.State := { env := env }",
            "  let _ ← (Core.CoreM.toIO (ctx := ctx) (s := st)) <| MetaM.run' do",
            "    for nm in names do",
            "      if let some ci := env.find? nm then",
            "        let rawTy := (← ppExpr ci.type).pretty (width := 1000)",
            '        let tyStr := String.intercalate " " (rawTy.splitOn "\\n")',
            '        IO.println s!"SIG\\t{nm}\\t{ci.levelParams.length}\\t{tyStr}"',
        ]
    )
    cmd = wrap_build_cmd(["lake", "env", "lean", "--stdin"], timeout_sec=120)
    res = subprocess.run(
        cmd, cwd=str(wt), input=lean_code, capture_output=True, text=True, check=False
    )
    if res.returncode != 0:
        return None
    sigs: dict[str, str] = {}
    for ln in res.stdout.splitlines():
        if ln.startswith("SIG\t"):
            parts = ln.split("\t", 3)
            if len(parts) == 4:
                sigs[parts[1]] = f"{parts[2]}:{parts[3]}"
    return sigs


def run_abi_diff(
    repo: Path,
    base_sha: str,
    target_wt: Path,
    changed_files: list[str],
    deletions: set[str],
    *,
    dry_run: bool,
) -> dict[str, object]:
    """Check public constant ABI parity for modified `LeanQbe/` modules."""
    common_mods: list[str] = []
    for f in changed_files:
        if not f.startswith("LeanQbe/") or not f.endswith(".lean") or f in deletions:
            continue
        if read_blob_at_commit(repo, base_sha, f) is not None:
            mod = rel_path_to_mod(Path(f))
            if mod not in BARRELS:
                common_mods.append(mod)
    if not common_mods:
        return {"status": "skip", "reason": "no_modified_existing_modules", "modules": []}
    if dry_run:
        return {"status": "planned", "modules": common_mods}

    # Build common modules at target and compare against temporary base checkout.
    changes: list[dict[str, object]] = []
    with target_worktree_ctx(
        repo, base_sha, worktree_pool=None, dry_run=True
    ) as base_wt:
        bres = execute_lake_build(base_wt, common_mods, timeout_sec=300)
        if bres["status"] != "pass":
            return {"status": "fail", "reason": "base_build_failed", "detail": bres}
        for mod in common_mods:
            bsig = _dump_mod_signatures(base_wt, mod)
            tsig = _dump_mod_signatures(target_wt, mod)
            if bsig is None or tsig is None:
                changes.append({"module": mod, "error": "sig_dump_failed"})
                continue
            removed = sorted(set(bsig) - set(tsig))
            changed_tys = sorted(
                k for k in (set(bsig) & set(tsig)) if bsig[k] != tsig[k]
            )
            if removed or changed_tys:
                changes.append(
                    {
                        "module": mod,
                        "removed": removed[:20],
                        "changed_types": changed_tys[:20],
                    }
                )
    return {
        "status": "pass" if not changes else "fail",
        "modules": common_mods,
        "abi_diffs": changes,
    }


def run_audit(
    repo: Path,
    base_ref: str,
    target_ref: str,
    *,
    main_ref: str = "refs/heads/leanqbe/main",
    worktree_pool: Path | None = Path("/var/tmp/wt-pool/l2"),
    allow_regex: str | None = None,
    c0_target: str | None = None,
    abi_diff: bool = False,
    dry_run: bool = False,
) -> dict[str, object]:
    """Execute the full N11 + N9 audit pipeline and return JSON report."""
    base_sha = resolve_commit(repo, base_ref)
    target_sha = resolve_commit(repo, target_ref)
    try:
        main_sha = resolve_commit(repo, main_ref)
    except RuntimeError:
        main_sha = base_sha

    merge_res = run_merge_tree(repo, main_sha, target_sha)
    diff_res = collect_diff_stats(repo, base_sha, target_sha, allow_regex=allow_regex)
    changed_files: list[str] = diff_res["files"]  # type: ignore[assignment]
    deletions = set(diff_res["deletions"])  # type: ignore[arg-type]

    hygiene_res = audit_static_hygiene(
        repo, target_sha, changed_files, deletions, base_sha=base_sha
    )

    with target_worktree_ctx(
        repo,
        target_sha,
        worktree_pool=worktree_pool,
        dry_run=dry_run,
    ) as wt:
        hubs_res = run_sync_hubs_check(wt)
        fw_res = run_firewall_check(wt)
        native_res = run_native_check(wt, changed_files, deletions)
        rdeps_info = plan_rdeps_and_canary(wt, changed_files, base_sha)
        targets: list[str] = rdeps_info["build_targets"]  # type: ignore[assignment]

        if dry_run:
            build_res: dict[str, object] = {
                "status": "planned",
                "target_count": len(targets),
                "targets": targets,
            }
        else:
            build_res = execute_lake_build(wt, targets)

        if build_res["status"] == "fail":
            axiom_res: dict[str, object] = {
                "status": "skip",
                "reason": "build_failed",
            }
        else:
            axiom_res = run_axiom_audit(wt, targets, dry_run=dry_run)

        abi_res: dict[str, object] = (
            run_abi_diff(
                repo,
                base_sha,
                wt,
                changed_files,
                deletions,
                dry_run=dry_run,
            )
            if abi_diff
            else {"status": "skip", "reason": "not_requested"}
        )
        c0_res = run_c0_asan_check(
            wt, c0_target, target_sha, dry_run=dry_run
        )

    steps = {
        "merge_tree": merge_res,
        "diff_stats": diff_res,
        "static_hygiene": hygiene_res,
        "native_check": native_res,
        "sync_hubs": hubs_res,
        "check_firewall": fw_res,
        "rdeps_canary": rdeps_info,
        "lake_build": build_res,
        "axiom_audit": axiom_res,
        "abi_diff": abi_res,
        "c0_asan": c0_res,
    }
    failed = [
        name
        for name, rep in steps.items()
        if isinstance(rep, dict) and rep.get("status") == "fail"
    ]
    return {
        "ok": not failed,
        "mode": "dry-run" if dry_run else "audit",
        "base": base_sha,
        "target": target_sha,
        "main_ref": main_sha,
        "failed_steps": failed,
        "steps": steps,
    }


def format_human(report: dict[str, object]) -> str:
    """Render concise human-readable L2 audit summary."""
    st = report["steps"]  # type: ignore[index]
    rc = st["rdeps_canary"]  # type: ignore[index]
    ds = st["diff_stats"]  # type: ignore[index]
    verdict = "PASS" if report["ok"] else "FAIL"
    lines = [
        f"l2_audit {verdict} ({report['mode']}): "
        f"target={str(report['target'])[:8]} vs base={str(report['base'])[:8]}",
        f"  merge-tree: {st['merge_tree']['status']} "
        f"(conflicts={len(st['merge_tree']['conflicts'])})",
        f"  diff: {ds['files_changed']} files (+{ds['added_loc']}/-{ds['deleted_loc']}), "
        f"status={ds['status']}",
        f"  hygiene: {st['static_hygiene']['status']} "
        f"(max_loc={st['static_hygiene']['max_loc']}, "
        f"import_all={st['static_hygiene']['total_import_all']})",
        f"  hubs={st['sync_hubs']['status']}, firewall={st['check_firewall']['status']}"
        + (
            f", native_check={st['native_check']['status']}"
            if isinstance(st.get("native_check"), dict)
            and st["native_check"].get("status") != "skip"
            else ""
        ),
        f"  rdeps={rc['exact_rdeps_count']} (capped_ok={rc['rdeps_capped_pass']}), "
        f"canary_triggered={rc['canary_triggered']} "
        f"(targets={len(rc['build_targets'])})",
        f"  build={st['lake_build']['status']}, axioms={st['axiom_audit']['status']}, "
        f"abi={st['abi_diff']['status']}, c0_asan={st['c0_asan']['status']}",
    ]
    if report["failed_steps"]:
        lines.append(f"  failed_steps: {report['failed_steps']}")
    return "\n".join(lines)


def main(argv: list[str] | None = None) -> int:
    """CLI entrypoint for `scripts/l2_audit.py`."""
    ap = argparse.ArgumentParser(
        description="Deterministic N11+N9 L2 PR audit tool."
    )
    ap.add_argument("--root", default=".", help="Repository root (default: .)")
    ap.add_argument("--base", required=True, help="Base commit/ref.")
    ap.add_argument("--target", required=True, help="Target commit/ref.")
    ap.add_argument(
        "--main-ref",
        default="refs/heads/leanqbe/main",
        help="Main integration ref for zero-disk merge-tree (default: refs/heads/leanqbe/main).",
    )
    ap.add_argument(
        "--worktree-pool",
        default="/var/tmp/wt-pool/l2",
        help="Persistent pooled worktree path (default: /var/tmp/wt-pool/l2).",
    )
    ap.add_argument(
        "--allow",
        default=None,
        help="Optional regex that all changed file paths must match.",
    )
    ap.add_argument(
        "--c0-target",
        choices=("fidelity", "plain"),
        default=None,
        help="Optional Kissat C0 ASan+UBSan SHA-256 memoized check target.",
    )
    ap.add_argument(
        "--abi-diff",
        action="store_true",
        help="Verify public declaration ABI parity against --base.",
    )
    ap.add_argument(
        "--dry-run",
        action="store_true",
        help="Run zero-disk/static/rdeps/canary simulation without lake build.",
    )
    ap.add_argument(
        "--json",
        action="store_true",
        help="Emit full machine-readable JSON output.",
    )
    args = ap.parse_args(argv)

    repo = Path(args.root).resolve()
    pool = Path(args.worktree_pool) if args.worktree_pool else None
    report = run_audit(
        repo,
        args.base,
        args.target,
        main_ref=args.main_ref,
        worktree_pool=pool,
        allow_regex=args.allow,
        c0_target=args.c0_target,
        abi_diff=args.abi_diff,
        dry_run=args.dry_run,
    )
    if args.json:
        print(json.dumps(report, indent=2))
    else:
        print(format_human(report))
    return 0 if report["ok"] else 1


if __name__ == "__main__":
    sys.exit(main())
