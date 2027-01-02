#!/usr/bin/env python3
"""Shared process, cgroup, git, worktree, and `check.sh` helpers for `scripts/`."""

from __future__ import annotations

import hashlib
import json
import os
import re
import shutil
import stat
import subprocess
import sys
from collections.abc import Callable, Iterable, Mapping, Sequence
from dataclasses import dataclass
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parent
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

from _lean_lexer import (  # noqa: E402
    strip_lean_code as strip_lean_comments_and_strings,
)
from lean_imports import (  # noqa: E402
    ARISCA_ARM_PFX,
    ARISCA_X64_PFX,
    ARM_PFX,
    BITBLAST_ARM_PFX,
    BITBLAST_X64_PFX,
    BREP_ARM_PFX,
    BREP_X64_PFX,
    CEC_ARM_PFX,
    CEC_X64_PFX,
    END_SCOPE_RE,
    FLINT_ARM_PFX,
    FLINT_X64_PFX,
    KISSAT_ARM_PFX,
    KISSAT_X64_PFX,
    LEANKERNEL_AMD64_PFX,
    LEANKERNEL_ARM_PFX,
    NS_OPEN_RE,
    NUMOPT_ARM_PFX,
    NUMOPT_X64_PFX,
    SEC_OPEN_RE,
    VIBESAT_ARM_PFX,
    VIBESAT_X64_PFX,
    X64_PFX,
    classify_module_arch,
    collect_active_headlines,
    compute_import_closure,
    list_lean_files,
    mod_to_rel_path,
    parse_imports,
    run_git,
)

DEFAULT_CGROUP_SLICE = "leanqbe-builds.slice"
LEANQBE_MOD_PREFIXES: tuple[str, ...] = (
    "LeanQbe.", "LeanQbeTest.", "LeanQbeBootstrap0Test.",
)
DEF_MAIN_RE = re.compile(r"^(?:(?:public|private|protected|noncomputable)\s+)*def\s+main\b")


def resolve_lake_cache_dir(
    root: Path | None = None,
    *,
    env: Mapping[str, str] | None = None,
    home: Path | None = None,
) -> Path:
    """Resolve the canonical unified `LAKE_CACHE_DIR` via `scripts/common.sh`."""
    repo_root = SCRIPTS_DIR.parent if root is None else root
    eff_home = Path.home() if home is None else home
    sub_env: dict[str, str] = {
        "PATH": os.environ.get("PATH", "/usr/bin:/bin"),
        "HOME": str(eff_home),
    }
    if env is None:
        sub_env.update(os.environ)
        if home is not None:
            sub_env["HOME"] = str(eff_home)
    else:
        sub_env["LEANQBE_NO_LEAN_PROBE"] = "1"
        sub_env.update(env)
    out = subprocess.check_output(
        [
            "bash",
            "-c",
            'source "$1"; leanqbe_resolve_lake_cache_dir "$2"',
            "_",
            str(SCRIPTS_DIR / "common.sh"),
            str(repo_root),
        ],
        env=sub_env,
        text=True,
    ).strip()
    return Path(out)


def _user_bus_available() -> bool:
    """Zero-cgroup D-Bus socket check (mirrors `leanqbe_scope_available` in scripts/common.sh)."""
    if not os.path.isdir("/run/systemd/system") or shutil.which("systemd-run") is None:
        return False
    socks = [f"/run/user/{os.geteuid()}/bus"]
    if os.environ.get("XDG_RUNTIME_DIR"):
        socks.append(os.path.join(os.environ["XDG_RUNTIME_DIR"], "bus"))
    addr = os.environ.get("DBUS_SESSION_BUS_ADDRESS", "")
    if addr.startswith("unix:path="):
        socks.append(addr[len("unix:path="):].split(",", 1)[0])
    return any(stat.S_ISSOCK(os.stat(x).st_mode) for x in socks if os.path.exists(x))


def systemd_scope_available() -> bool:
    """Return True if a user systemd D-Bus socket exists (no transient memcg probe)."""
    if os.environ.get("CHECK_NO_SCOPE") == "1":
        return False
    return _user_bus_available()


def build_cgroup_cmd(
    cmd: Sequence[str],
    *,
    memory_max: str = "12G",
    timeout_sec: int | None = 600,
    env_vars: Mapping[str, str] | None = None,
    slice_name: str = DEFAULT_CGROUP_SLICE,
    unit_name: str | None = None,
    use_systemd: bool | None = None,
) -> list[str]:
    """Build `[systemd-run ...] [timeout ...] [env ...] <cmd>` command argv."""
    inner: list[str] = list(cmd)
    if env_vars:
        inner = ["env", *(f"{k}={v}" for k, v in env_vars.items()), *inner]
    if timeout_sec is not None and timeout_sec > 0:
        inner = ["timeout", "--foreground", str(timeout_sec), *inner]
    if not (systemd_scope_available() if use_systemd is None else use_systemd):
        return inner
    prefix = ["systemd-run", "--user", "--scope", "--quiet"]
    if unit_name:
        prefix.append(f"--unit={unit_name}")
    prefix.extend([
        f"--slice={slice_name}", "-p", f"MemoryMax={memory_max}",
        "-p", "MemorySwapMax=0", "-p", "OOMPolicy=kill",
    ])
    return [*prefix, *inner]


def run_cgroup(
    cmd: Sequence[str],
    *,
    memory_max: str = "12G",
    timeout_sec: int | None = 600,
    env_vars: Mapping[str, str] | None = None,
    slice_name: str = DEFAULT_CGROUP_SLICE,
    unit_name: str | None = None,
    use_systemd: bool | None = None,
    runner: Callable[..., subprocess.CompletedProcess[str]] = subprocess.run,
    **run_kwargs: object,
) -> subprocess.CompletedProcess[str]:
    """Run `cmd` inside a swap-disabled systemd scope (when available)."""
    wrapped = build_cgroup_cmd(
        cmd, memory_max=memory_max, timeout_sec=timeout_sec, env_vars=env_vars,
        slice_name=slice_name, unit_name=unit_name, use_systemd=use_systemd,
    )
    run_kwargs.setdefault("check", False)
    return runner(wrapped, **run_kwargs)


def wrap_build_cmd(
    cmd: Sequence[str],
    *,
    timeout_sec: int = 600,
    memory_max: str = "12G",
    use_systemd: bool | None = None,
) -> list[str]:
    """Wrap Lake build/audit command with cache env, `timeout`, and systemd cgroup."""
    return build_cgroup_cmd(
        cmd,
        memory_max=memory_max,
        timeout_sec=timeout_sec,
        env_vars={
            "LAKE_ARTIFACT_CACHE": "true", "LAKE_RESTORE_ARTIFACTS": "true",
            "LAKE_JOBS": "2", "LEAN_NUM_THREADS": "2",
        },
        use_systemd=use_systemd,
    )


def git_ok(
    repo: Path, *args: str, check: bool = True, text: bool = True
) -> subprocess.CompletedProcess:
    """Execute `git -C <repo> <args...>` defaulting to `check=True`."""
    return run_git(repo, *args, check=check, text=text)


def find_lean_toolchain_dir(root: Path) -> Path:
    """Locate the active Lean 4 toolchain directory for `root` (containing `lean.h`)."""
    elan = shutil.which("elan")
    if elan:
        res = subprocess.run(
            [elan, "which", "lean"], cwd=str(root), capture_output=True, text=True, check=False
        )
        if res.returncode == 0 and res.stdout.strip():
            tc = Path(res.stdout.strip()).resolve().parent.parent
            if (tc / "include" / "lean" / "lean.h").is_file():
                return tc
    lean_bin = shutil.which("lean")
    if lean_bin:
        tc = Path(lean_bin).resolve().parent.parent
        if (tc / "include" / "lean" / "lean.h").is_file():
            return tc
    tc_file = root / "lean-toolchain"
    if tc_file.is_file():
        tc_raw = tc_file.read_text(encoding="utf-8").strip()
        tail = tc_raw.split(":", 1)[-1]
        elan_home = Path(os.environ.get("ELAN_HOME") or (Path.home() / ".elan"))
        tc_base = elan_home / "toolchains"
        if tc_base.is_dir():
            exact = tc_base / tc_raw.replace("/", "--").replace(":", "---")
            cands = [exact]
            if ":nightly-" in tc_raw:
                lhs, rhs = tc_raw.split(":", 1)
                if not lhs.endswith("-nightly"):
                    cands.append(
                        tc_base / f"{lhs}-nightly:{rhs}".replace("/", "--").replace(":", "---")
                    )
            cands.extend(sorted(tc_base.glob(f"*{tail}*")))
            for cand in cands:
                if (cand / "include" / "lean" / "lean.h").is_file():
                    return cand
    raise RuntimeError("could not locate Lean toolchain directory")


def resolve_commit(repo: Path, ref: str) -> str:
    """Resolve `ref` to a 40-char commit SHA or raise `RuntimeError`."""
    res = run_git(repo, "rev-parse", "--verify", f"{ref}^{{commit}}")
    if res.returncode != 0:
        raise RuntimeError(f"cannot resolve commit '{ref}': {res.stderr.strip()}")
    return res.stdout.strip()


def try_resolve_commit(repo: Path, ref: str) -> str | None:
    """Resolve `ref` to commit SHA, returning `None` if unresolvable."""
    try:
        return resolve_commit(repo, ref)
    except RuntimeError:
        return None


def read_blob_at_commit(repo: Path, commit: str, rel_path: str) -> str | None:
    """Read tracked file text at `commit` via `git show` (zero disk)."""
    res = run_git(repo, "show", f"{commit}:{rel_path}")
    return res.stdout if res.returncode == 0 else None


def is_dirty_worktree(wt_path: Path) -> bool | None:
    """Return True if worktree has modified/untracked files, None on git error."""
    res = run_git(wt_path, "status", "--porcelain", "--untracked-files=normal")
    return None if res.returncode != 0 else bool(res.stdout.strip())


def git_dirty_paths(repo: Path) -> set[str]:
    """Return modified/untracked repo-relative paths reported by `git status`."""
    res = run_git(repo, "status", "--porcelain")
    if res.returncode != 0:
        return set()
    return {ln[3:].split(" -> ")[-1].strip() for ln in res.stdout.splitlines() if len(ln) > 3}


@dataclass(frozen=True)
class GitFreshnessIndex:
    """Git dirty-status and commit timestamp (`%ct`) index for artifact freshness."""

    is_git_repo: bool
    repo_root: Path | None
    dirty_paths: frozenset[str]
    commit_times: dict[str, int]
    root_rel_prefix: str = ""


def _git_dirty_paths_nul(repo_root: Path, pathspecs: Sequence[str] | None = None) -> frozenset[str]:
    cmd = [
        "git",
        "-C",
        str(repo_root),
        "-c",
        "core.quotepath=false",
        "status",
        "--porcelain=v1",
        "-z",
        "-uall",
    ]
    if pathspecs is not None:
        cmd.extend(["--", *pathspecs])
    st_res = subprocess.run(cmd, capture_output=True, check=False)
    if st_res.returncode != 0:
        return frozenset()
    dirty: set[str] = set()
    tokens = st_res.stdout.split(b"\0")
    idx = 0
    while idx < len(tokens):
        tok = tokens[idx]
        idx += 1
        if len(tok) < 4:
            continue
        code = tok[:2].decode("utf-8", errors="replace")
        dirty.add(tok[3:].decode("utf-8", errors="replace"))
        if (code[0] in ("R", "C") or code[1] in ("R", "C")) and idx < len(tokens):
            if tokens[idx]:
                dirty.add(tokens[idx].decode("utf-8", errors="replace"))
            idx += 1
    return frozenset(dirty)


def _run_git_log_first_ok(repo_root: Path, tail_args: Sequence[str]) -> str | None:
    for extra in (("--first-parent", "--diff-merges=first-parent"), ()):
        proc = subprocess.run(
            ["git", "-C", str(repo_root), "-c", "core.quotepath=false", "log", *extra, *tail_args],
            capture_output=True,
            text=True,
            check=False,
        )
        if proc.returncode == 0:
            return proc.stdout
    return None


def load_git_freshness_index(
    root: Path, src_paths: Iterable[Path] | None = None
) -> GitFreshnessIndex:
    """Collect dirty flags and last-commit `%ct` timestamps for tracked Lean sources.

    When `src_paths` is `None`, loads all `.lean` files in one bulk `git log` pass;
    when provided, queries only those paths (skipping dirty files).
    """
    rev = subprocess.run(
        ["git", "-C", str(root), "rev-parse", "--is-inside-work-tree", "--show-toplevel"],
        capture_output=True,
        text=True,
        check=False,
    )
    rev_lines = rev.stdout.splitlines() if rev.returncode == 0 else []
    if len(rev_lines) < 2 or rev_lines[0].strip() != "true" or not rev_lines[1].strip():
        return GitFreshnessIndex(False, None, frozenset(), {})
    repo_root = Path(rev_lines[1].strip()).resolve()
    try:
        prefix = root.resolve().relative_to(repo_root).as_posix()
        root_rel_prefix = "" if prefix == "." else prefix
    except ValueError:
        root_rel_prefix = ""

    rels: list[str] | None = None
    if src_paths is not None:
        rels = []
        seen: set[str] = set()
        for sp in src_paths:
            try:
                rel = sp.resolve().relative_to(repo_root).as_posix()
            except ValueError:
                continue
            if rel not in seen:
                seen.add(rel)
                rels.append(rel)
        if not rels:
            return GitFreshnessIndex(True, repo_root, frozenset(), {}, root_rel_prefix)

    dirty = _git_dirty_paths_nul(repo_root, rels)
    commit_times: dict[str, int] = {}
    if rels is None:
        log_out = _run_git_log_first_ok(
            repo_root, ("--format=CT:%ct", "--name-only", "--", "*.lean")
        )
        if log_out:
            cur_ct = 0
            for raw_ln in log_out.splitlines():
                if raw_ln.startswith("CT:"):
                    ts_str = raw_ln[3:].strip()
                    cur_ct = int(ts_str) if ts_str.isdigit() else 0
                elif raw_ln and raw_ln not in commit_times:
                    commit_times[raw_ln] = cur_ct
    else:
        for rel in rels:
            if rel in dirty:
                continue
            log_out = _run_git_log_first_ok(repo_root, ("-s", "-1", "--format=%ct", "--", rel))
            if log_out is not None:
                ts_str = log_out.strip()
                if ts_str.isdigit():
                    commit_times[rel] = int(ts_str)

    return GitFreshnessIndex(True, repo_root, dirty, commit_times, root_rel_prefix)


def _trace_outputs_o(trace_path: Path) -> tuple[float, set[str] | None] | None:
    """Return `(trace_mtime, outputs['o'] set or None)` if `trace_path` is a regular file."""
    try:
        tst = trace_path.lstat()
        if not stat.S_ISREG(tst.st_mode):
            return None
        raw = trace_path.read_text(encoding="utf-8", errors="replace")
    except OSError:
        return None
    try:
        data = json.loads(raw)
    except ValueError:
        return (tst.st_mtime, None)
    if isinstance(data, dict):
        outputs = data.get("outputs")
        if isinstance(outputs, dict) and isinstance(outputs.get("o"), list):
            return (tst.st_mtime, {x for x in outputs["o"] if isinstance(x, str)})
    return (tst.st_mtime, None)


def artifact_mtime(
    art_path: Path,
    *,
    stem_trace: bool = False,
    sidecars: Iterable[str] = (".trace", ".hash"),
    require_sidecars_fresh: Iterable[str] = (),
) -> float:
    """Return effective build timestamp, honoring Lake `.trace` / `.hash` sidecar times.

    For any existing regular sidecar listed in `require_sidecars_fresh` (e.g. `(".private",)`),
    caps the returned timestamp at that sidecar's effective freshness timestamp so a newer
    primary artifact or `.trace` cannot mask a stale sidecar. When Lake restores a read-only
    cache hardlink for the sidecar (old `st_mtime`) alongside a fresh `<sidecar>.hash` whose
    hash matches `<stem>.trace`'s `outputs.o` entry, the verified hash/trace mtime is honored.
    """
    art_mtime = art_path.stat().st_mtime
    cands = [art_path.with_name(art_path.name + sfx) for sfx in sidecars]
    trace_path = art_path.with_suffix(".trace") if stem_trace else None
    if trace_path is not None:
        cands.append(trace_path)
    for sidecar in cands:
        if sidecar.is_file():
            try:
                art_mtime = max(art_mtime, sidecar.stat().st_mtime)
            except OSError:
                pass
    trace_info: tuple[float, set[str] | None] | None = None
    trace_loaded = False
    for sfx in require_sidecars_fresh:
        req = art_path.with_name(art_path.name + sfx)
        try:
            st = req.lstat()
        except OSError:
            continue
        if not stat.S_ISREG(st.st_mode):
            continue
        req_mtime = st.st_mtime
        if req_mtime < art_mtime:
            req_hash = req.with_name(req.name + ".hash")
            try:
                hst = req_hash.lstat()
                if stat.S_ISREG(hst.st_mode):
                    h_str = req_hash.read_text(encoding="utf-8", errors="replace").strip()
                    if h_str:
                        if trace_path is not None and not trace_loaded:
                            trace_info = _trace_outputs_o(trace_path)
                            trace_loaded = True
                        if trace_info is not None and trace_info[1] is not None:
                            if f"{h_str}{art_path.suffix}{sfx}" in trace_info[1]:
                                req_mtime = max(req_mtime, hst.st_mtime, trace_info[0])
                        else:
                            req_mtime = max(req_mtime, hst.st_mtime)
            except OSError:
                pass
        art_mtime = min(art_mtime, req_mtime)
    return art_mtime


def source_freshness_mtime(
    src_path: Path,
    git_idx: GitFreshnessIndex,
    *,
    repo_rel: str | None = None,
) -> tuple[bool, float | None]:
    """Return `(source_exists, reference_mtime)` using git `%ct` for clean tracked files."""
    if not src_path.is_file():
        return (False, None)
    if git_idx.is_git_repo and git_idx.repo_root is not None:
        rel = repo_rel
        if rel is None:
            try:
                rel = src_path.resolve().relative_to(git_idx.repo_root).as_posix()
            except ValueError:
                rel = None
        if (
            rel is not None
            and rel not in git_idx.dirty_paths
            and rel in git_idx.commit_times
        ):
            return (True, float(git_idx.commit_times[rel]))
    try:
        return (True, src_path.stat().st_mtime)
    except OSError:
        return (False, None)


def ensure_worktree(
    repo: Path, wt: Path, target_sha: str, *, checkout_detached: bool = True
) -> None:
    """Create or reset pooled worktree `wt` to `target_sha`, preserving `.lake`."""
    wt_res = wt.resolve()
    if not (wt_res / ".git").exists():
        wt_res.parent.mkdir(parents=True, exist_ok=True)
        run_git(repo, "worktree", "add", "--detach", str(wt_res), target_sha, check=True)
        return
    run_git(wt_res, "merge", "--abort")
    reset_args = ("reset", "--hard") if checkout_detached else ("reset", "--hard", target_sha)
    run_git(wt_res, *reset_args, check=True)
    run_git(wt_res, "clean", "-fd", "-e", ".lake")
    if checkout_detached:
        run_git(wt_res, "checkout", "--detach", target_sha, check=True)


def resolve_script(wt: Path, name: str, fallback_dir: Path = SCRIPTS_DIR) -> Path:
    """Prefer `wt/scripts/<name>` when present, else fall back to `fallback_dir/<name>`."""
    cand = wt / "scripts" / name
    return cand if cand.is_file() else fallback_dir / name


def resolve_warm_main_wt() -> Path:
    """Return the warm-main worktree root (`WARM_MAIN_CACHE_WT` -> `$XDG_CACHE_HOME/lean-qbe/warm-main-wt`)."""
    warm_wt = os.environ.get("WARM_MAIN_CACHE_WT", "").strip()
    if warm_wt:
        return Path(warm_wt)
    xdg_raw = os.environ.get("XDG_CACHE_HOME", "").strip()
    cache_root = Path(xdg_raw) if xdg_raw else (Path.home() / ".cache")
    return cache_root / "lean-qbe" / "warm-main-wt"


def audit_axioms_cache_key(root: Path) -> str | None:
    """Compute 16-char SHA-256 key over `lean-toolchain`, `AuditAxioms*`, and `Std3Guard*`."""
    tc, src = root / "lean-toolchain", resolve_script(root, "AuditAxioms.lean")
    if not (tc.is_file() and src.is_file()):
        return None
    h = hashlib.sha256()
    h.update(tc.read_bytes())
    h.update(src.read_bytes())
    for extra in (
        src.parent / "AuditAxiomsIR.lean",
        src.parent / "AuditAxiomsC.lean",
        src.parent / "AuditAxiomsCEmit.lean",
        src.parent / "AuditAxiomsCInit.lean",
        root / "LeanQbe" / "T" / "Native" / "Std3GuardElab.lean",
        root / "LeanQbe" / "T" / "Native" / "Std3GuardC.lean",
        root / "LeanQbe" / "T" / "Native" / "Std3GuardCEmit.lean",
        root / "LeanQbe" / "T" / "Native" / "Std3GuardCInit.lean",
    ):
        if extra.is_file():
            h.update(extra.read_bytes())
    return h.hexdigest()[:16]


def resolve_audit_axioms_bin(root: Path) -> Path | None:
    """Locate prebuilt `audit_axioms` binary matching current toolchain + source key."""
    key = audit_axioms_cache_key(root)
    if key is None:
        return None
    local_bin = root / ".lake" / "build" / "bin" / "audit_axioms"
    local_key = root / ".lake" / "build" / "bin" / "audit_axioms.key"
    if local_bin.is_file() and os.access(local_bin, os.X_OK) and local_key.is_file():
        if local_key.read_text(encoding="utf-8").strip() == key:
            return local_bin
    xdg = Path(os.environ.get("XDG_CACHE_HOME") or (Path.home() / ".cache"))
    cache_dir = Path(os.environ.get("AUDIT_AXIOMS_CACHE_DIR") or (xdg / "lean-qbe"))
    cache_bin = cache_dir / f"audit_axioms-{key}"
    return cache_bin if cache_bin.is_file() and os.access(cache_bin, os.X_OK) else None


def format_audit_manifest(groups: Iterable[tuple[str, Iterable[tuple[str, str]]]]) -> str:
    """Render `GROUP <name>` + `<Module> <Const>` manifest text for `audit_axioms`."""
    lines: list[str] = []
    for grp, entries in groups:
        entry_list = list(entries)
        if not entry_list:
            continue
        lines.append(f"GROUP {grp}")
        lines.extend(f"{mod} {const}" for mod, const in entry_list)
    return "\n".join(lines) + ("\n" if lines else "")


def _has_root_main(root: Path, mod: str, memo: dict[str, bool], stack: set[str]) -> bool:
    """Return True if `mod` (or its LeanQbe imports) defines top-level `def main`."""
    if mod in memo:
        return memo[mod]
    if mod in stack:
        return False
    p = root / mod_to_rel_path(mod)
    if not p.is_file():
        return False
    nxt = stack | {mod}
    found = any(
        imp.module.startswith(LEANQBE_MOD_PREFIXES) and _has_root_main(root, imp.module, memo, nxt)
        for imp in parse_imports(p)[1]
    )
    if not found:
        scopes: list[str] = []
        for raw_ln in p.read_text(encoding="utf-8").splitlines():
            s = raw_ln.strip()
            if NS_OPEN_RE.match(s):
                scopes.append("ns")
            elif SEC_OPEN_RE.match(s):
                scopes.append("sec")
            elif END_SCOPE_RE.match(s) and scopes:
                scopes.pop()
            elif "ns" not in scopes and DEF_MAIN_RE.match(raw_ln):
                found = True
                break
    memo[mod] = found
    return found


def select_scoped_test_modules(
    root: Path, scope: str, headlines_path: Path, changed_path: Path
) -> list[str]:
    """Select `LeanQbeTest.*`/`LeanQbeBootstrap0Test.*` modules for `x64`/`arm64` scope."""
    cache: dict[str, str] = {}
    want: list[str] = []
    seen: set[str] = set()
    for raw in headlines_path.read_text(encoding="utf-8").splitlines():
        parts = raw.split()
        if len(parts) < 2:
            continue
        mod = parts[0]
        if not mod.startswith(("LeanQbeTest.", "LeanQbeBootstrap0Test.")) or mod in seen:
            continue
        arch = classify_module_arch(
            root, mod, cache, recurse_prefixes=LEANQBE_MOD_PREFIXES, missing_status="conflict"
        )
        if arch in ("generic", scope):
            seen.add(mod)
            want.append(mod)
    for ln in changed_path.read_text(encoding="utf-8").splitlines():
        f = ln.strip()
        if (
            f.startswith(("LeanQbeTest/", "LeanQbeBootstrap0Test/"))
            and f.endswith(".lean")
            and (root / f).is_file()
        ):
            mod = f[:-5].replace("/", ".")
            if mod not in seen:
                seen.add(mod)
                want.append(mod)
    return want


def plan_audit_batches(
    root: Path, tmp_dir: Path, scope: str, rdeps_filter_path: Path | None = None
) -> None:
    """Emit `selected_headlines.txt` and `audit_manifest.txt` for `check.sh` Step 4."""
    def read_set(name: str) -> set[str]:
        p = tmp_dir / f"closure_{name}.txt"
        return set(p.read_text(encoding="utf-8").splitlines()) if p.exists() else set()

    c_gen = read_set("LeanQbe")
    c_x64, c_arm = read_set("LeanQbeAmd64") - c_gen, read_set("LeanQbeArm64") - c_gen
    cache: dict[str, str] = {}
    if scope == "rdeps" and rdeps_filter_path is not None and rdeps_filter_path.is_file():
        rdeps_allowed: set[str] | None = {
            ln.strip()
            for ln in rdeps_filter_path.read_text(encoding="utf-8").splitlines()
            if ln.strip()
        }
    else:
        rdeps_allowed = None
    main_memo: dict[str, bool] = {}
    buckets: dict[str, list[tuple[str, str]]] = {b: [] for b in ("generic", "x64", "arm64")}
    solo, conflict = {}, {}
    selected: list[str] = []

    for raw in (tmp_dir / "headlines_all.txt").read_text(encoding="utf-8").splitlines():
        s = raw.strip()
        if not s or s.startswith("#"):
            continue
        parts = s.split()
        if len(parts) < 2:
            continue
        mod, const = parts[0], parts[1]
        if rdeps_allowed is not None and mod not in rdeps_allowed:
            continue
        b = classify_module_arch(
            root, mod, cache, c_gen=c_gen, x64_only=c_x64, arm_only=c_arm,
            recurse_prefixes=LEANQBE_MOD_PREFIXES, missing_status="conflict",
        )
        if (scope == "x64" and b == "arm64") or (scope == "arm64" and b == "x64"):
            continue
        selected.append(f"{mod} {const}")
        if b == "conflict":
            conflict.setdefault(mod, []).append((mod, const))
        elif _has_root_main(root, mod, main_memo, set()):
            solo.setdefault(mod, []).append((mod, const))
        else:
            buckets[b].append((mod, const))

    (tmp_dir / "selected_headlines.txt").write_text(
        "\n".join(selected) + ("\n" if selected else ""), encoding="utf-8"
    )
    groups: list[tuple[str, list[tuple[str, str]]]] = [
        (b, buckets[b]) for b in ("generic", "x64", "arm64") if buckets[b]
    ]
    groups.extend((f"solo_{i}", e) for i, e in enumerate(solo.values(), 1))
    groups.extend((f"conflict_{i}", e) for i, e in enumerate(conflict.values(), 1))
    (tmp_dir / "audit_manifest.txt").write_text(format_audit_manifest(groups), encoding="utf-8")


def check_import_closures(root: Path, tmp_dir: Path, raw_scope: str) -> list[str]:
    """Verify Step 3 arch isolation and `LeanQbe/T/` reachability."""
    scope = "full" if raw_scope == "rdeps" else raw_scope
    has_external = False
    manifest_p = root / "lake-manifest.json"
    if manifest_p.is_file():
        try:
            has_external = bool(json.loads(manifest_p.read_text(encoding="utf-8")).get("packages"))
        except Exception:
            has_external = False

    def lean_closure(root_mod: str) -> list[str]:
        f = tmp_dir / f"Closure_{root_mod}.lean"
        f.write_text(
            f"import Lean\nimport {root_mod}\nopen Lean in\n#eval show CoreM Unit from do\n"
            '  for n in (← getEnv).header.moduleNames do\n    IO.println s!"MOD {n}"\n',
            encoding="utf-8",
        )
        out = subprocess.check_output(["lake", "env", "lean", str(f)], cwd=str(root), text=True)
        return [ln[4:].strip() for ln in out.splitlines() if ln.startswith("MOD ")]

    imp_cache: dict[str, list] = {}
    case_roots = {
        "x64": ["LeanQbe", "LeanQbeAmd64"],
        "arm64": ["LeanQbe", "LeanQbeArm64"],
        "full": ["LeanQbe", "LeanQbeAmd64", "LeanQbeArm64"],
    }[scope]

    closures: dict[str, set[str]] = {}
    for r in case_roots:
        c = lean_closure(r) if has_external else sorted(
            compute_import_closure([r], root, import_cache=imp_cache)
        )
        closures[r] = set(c)
        (tmp_dir / f"closure_{r}.txt").write_text("\n".join(c) + "\n", encoding="utf-8")

    errors: list[str] = []
    if "LeanQbe" in closures:
        bad = sorted(m for m in closures["LeanQbe"] if m.startswith((*X64_PFX, *ARM_PFX)))
        if bad:
            errors.append(f"the generic LeanQbe imports an architecture ({', '.join(bad)})")
    for r, bad_pfx, msg in (
        ("LeanQbeAmd64", ARM_PFX, "LeanQbeAmd64 imports AArch64/Arm64"),
        ("LeanQbeArm64", X64_PFX, "LeanQbeArm64 imports X64/Amd64"),
    ):
        if r in closures:
            bad = sorted(m for m in closures[r] if m.startswith(bad_pfx))
            if bad:
                errors.append(f"{msg} ({', '.join(bad)})")
    for r in case_roots:
        if r not in closures[r]:
            errors.append(f"could not compute the closure of {r}")

    extra_specs = [
        ("bootstrap0", ["LeanQbeBootstrap0"], "bootstrap0_closure.txt"),
        ("bootstrap0_test", [
            p.with_suffix("").as_posix().replace("/", ".")
            for p in list_lean_files(root, "LeanQbeBootstrap0Test")
        ], "bootstrap0_test_closure.txt"),
        ("xed", [
            m for m in (
                "LeanQbe.T.Examples.Xed.Spec",
                "LeanQbe.T.Examples.Xed.Db",
                "LeanQbe.T.Examples.Xed.Summary",
            )
            if (root / mod_to_rel_path(m)).is_file()
        ], "xed_closure.txt"),
        ("rv32", [
            p.with_suffix("").as_posix().replace("/", ".")
            for p in list_lean_files(root, "LeanQbe/T/Rv32")
        ], "rv32_closure.txt"),
    ]
    for key, roots_list, out_name in extra_specs:
        mods = sorted(compute_import_closure(roots_list, root, import_cache=imp_cache))
        closures[key] = set(mods)
        (tmp_dir / out_name).write_text("\n".join(mods) + "\n", encoding="utf-8")

    bad_xed = sorted(m for m in closures.get("xed", set()) if m.startswith((*X64_PFX, *ARM_PFX)))
    if bad_xed:
        errors.append(f"LeanQbeXed imports an architecture ({', '.join(bad_xed)})")

    bad_rv32 = sorted(m for m in closures.get("rv32", set()) if m.startswith((*X64_PFX, *ARM_PFX)))
    if bad_rv32:
        errors.append(f"LeanQbeRv32 imports an architecture ({', '.join(bad_rv32)})")

    kraken_core_roots = [
        p.with_suffix("").as_posix().replace("/", ".")
        for p in list_lean_files(root, "Kraken")
        if len(p.parts) == 2 and p.name != "SeparationTests.lean"
    ]
    if kraken_core_roots:
        c_kcore = compute_import_closure(kraken_core_roots, root, import_cache=imp_cache)
        closures["kraken_core"] = c_kcore
        bad_kcore = sorted(
            m for m in c_kcore
            if m in ("Kraken", "KrakenAArch64", "KrakenRISCV")
            or m.startswith((*X64_PFX, *ARM_PFX, "Kraken.RISCV."))
        )
        if bad_kcore:
            errors.append(f"KrakenCore imports an architecture ({', '.join(bad_kcore)})")

    if scope != "arm64":
        for key, label in (
            ("bootstrap0", "LeanQbeBootstrap0"),
            ("bootstrap0_test", "LeanQbeBootstrap0Test"),
        ):
            if any(m.startswith(ARM_PFX) for m in closures[key]):
                errors.append(f"{label} imports AArch64/Arm64 modules")

    c_x64_full = closures.get("LeanQbeAmd64", set())
    c_arm_full = closures.get("LeanQbeArm64", set())
    for rel in list_lean_files(root, "LeanQbe/T", include_untracked=False):
        f = rel.as_posix()
        m = f[:-5].replace("/", ".")
        if m.startswith((
            "LeanQbe.T.Amd64.", *KISSAT_X64_PFX, *BITBLAST_X64_PFX, *ARISCA_X64_PFX,
            *VIBESAT_X64_PFX, *CEC_X64_PFX, *LEANKERNEL_AMD64_PFX, *NUMOPT_X64_PFX,
            *FLINT_X64_PFX, *BREP_X64_PFX,
        )):
            if scope != "arm64" and m not in c_x64_full:
                errors.append(f"{f} is not imported by LeanQbeAmd64.lean")
        elif m.startswith("LeanQbe.T.Bootstrap0."):
            if scope != "arm64" and m not in closures.get("bootstrap0", set()):
                errors.append(f"{f} is not imported by LeanQbeBootstrap0.lean")
        elif m.startswith("LeanQbe.T.Examples.Xed."):
            if m not in closures.get("xed", set()):
                errors.append(f"{f} is not imported by LeanQbeXed (Spec/Db/Summary)")
        elif m.startswith("LeanQbe.T.Rv32."):
            if m not in closures.get("rv32", set()):
                errors.append(f"{f} is not imported by LeanQbeRv32")
        elif m.startswith((
            "LeanQbe.T.Arm64.", *KISSAT_ARM_PFX, *BITBLAST_ARM_PFX, *ARISCA_ARM_PFX,
            *VIBESAT_ARM_PFX, *CEC_ARM_PFX, *LEANKERNEL_ARM_PFX, *NUMOPT_ARM_PFX,
            *FLINT_ARM_PFX, *BREP_ARM_PFX,
        )):
            if scope != "x64" and m not in c_arm_full:
                errors.append(f"{f} is not imported by LeanQbeArm64.lean")
        elif m not in closures.get("LeanQbe", set()):
            errors.append(f"{f} is not imported by the root LeanQbe.lean (so it is not built)")
    return errors


def main(argv: list[str] | None = None) -> int:
    args = list(sys.argv[1:] if argv is None else argv)
    if not args:
        print(
            "Usage: _common.py <collect-headlines|scoped-tests|audit-batches|"
            "check-closures|find-audit-axioms|audit-axioms-key>",
            file=sys.stderr,
        )
        return 2
    cmd = args[0]
    if cmd == "collect-headlines":
        entries = collect_active_headlines(Path(args[1]).resolve())
        lines = [f"{m} {c}" for m, c in entries]
        out_path = Path(args[2] if len(args) == 3 else args[3])
        out_path.write_text("\n".join(lines) + ("\n" if lines else ""), encoding="utf-8")
        return 0
    if cmd == "scoped-tests":
        mods = select_scoped_test_modules(
            Path(args[1]).resolve(), args[2], Path(args[3]), Path(args[4])
        )
        for m in mods:
            print(m)
        return 0
    if cmd == "audit-batches":
        rf = Path(args[4]) if len(args) > 4 and args[4] else None
        plan_audit_batches(Path(args[1]).resolve(), Path(args[2]), args[3], rf)
        return 0
    if cmd == "check-closures":
        errs = check_import_closures(Path(args[1]).resolve(), Path(args[2]), args[3])
        if errs:
            print("\n".join(f"FAIL: {e}" for e in errs), file=sys.stderr)
            return 1
        return 0
    if cmd == "find-audit-axioms":
        p = resolve_audit_axioms_bin(Path(args[1]).resolve())
        if p is not None:
            print(p)
        return 0 if p is not None else 1
    if cmd == "audit-axioms-key":
        k = audit_axioms_cache_key(Path(args[1]).resolve())
        if k is not None:
            print(k)
        return 0 if k is not None else 1
    print(f"unknown _common command: {cmd}", file=sys.stderr)
    return 2


if __name__ == "__main__":
    sys.exit(main())
