#!/usr/bin/env python3
"""Single-flight coordinator for heavy LeanQbe certificate families (P0-1).

Prevents concurrent worktrees from duplicating CPU on identical heavy cert builds:
  - `LeanQbe.T.Examples.Kissat.Build.{Amd64,Arm64}.Full`
  - `LeanQbe.T.{Amd64,Arm64}.AriscaCertWasmFull`
  - `LeanQbe.T.Examples.Bitblast.Build.{Amd64,Arm64}.KLinked`
  - `LeanQbe.T.{Amd64,Arm64}.KissatFidelityObj`

Protocol:
  1. Compute deterministic content key over sorted `(module, git_blob_id)` for
     the module's import closure (via `scripts/_common.py`) plus `lean-toolchain`
     and `lakefile.toml`.
  2. Acquire advisory `flock` on `<lock_dir>/leanqbe_sf_<key>.lock` (default `/tmp`).
  3. Holder writes status metadata and builds the heavy root at a boosted `-j`
     into the shared `LAKE_CACHE_DIR`, then marks `"done"` and releases the lock.
  4. Waiters poll `flock` up to `--wait-timeout` (default 1200s); once the holder
     finishes, waiters exit 0 so their own `lake build` restores via hardlinks.
     If the wait times out, waiters log and exit 0 gracefully (never deadlock).
  5. Opt out completely via `LEANQBE_NO_SINGLEFLIGHT=1`.
"""

from __future__ import annotations

import argparse
import fcntl
import hashlib
import json
import os
import shlex
import sys
import time
from collections.abc import Callable, Sequence
from dataclasses import asdict, dataclass
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parent
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

from _common import (  # noqa: E402
    DEFAULT_CGROUP_SLICE,
    compute_import_closure,
    mod_to_rel_path,
    run_cgroup,
)
from lake_cache_gc import resolve_lake_cache_dir  # noqa: E402

HEAVY_X64_ROOTS: tuple[str, ...] = (
    "LeanQbe.T.Examples.Kissat.Build.Amd64.Full",
    "LeanQbe.T.Amd64.KissatFidelityObj",
    "LeanQbe.T.Examples.Bitblast.Build.Amd64.KLinked",
    "LeanQbe.T.Amd64.AriscaCertWasmFull",
)

HEAVY_ARM64_ROOTS: tuple[str, ...] = (
    "LeanQbe.T.Examples.Kissat.Build.Arm64.Full",
    "LeanQbe.T.Arm64.KissatFidelityObj",
    "LeanQbe.T.Examples.Bitblast.Build.Arm64.KLinked",
    "LeanQbe.T.Arm64.AriscaCertWasmFull",
)

HEAVY_CERT_ROOTS: tuple[str, ...] = (*HEAVY_X64_ROOTS, *HEAVY_ARM64_ROOTS)

DEFAULT_WAIT_TIMEOUT = 1200.0
DEFAULT_LOCK_DIR = Path("/tmp")


@dataclass(frozen=True)
class SingleFlightResult:
    root: str
    key: str
    lock_path: str
    role: str  # "disabled" | "dry_run" | "cache_warm" | "holder" | "waited" | "wait_timeout"
    returncode: int
    elapsed_sec: float


def normalize_lake_target(raw: str) -> str:
    """Strip Lake target prefixes (`@/`, `@`, `+`) and `:facet` suffixes."""
    t = raw.strip()
    if t.startswith("@/"):
        t = t[2:]
    elif t.startswith(("@", "+")):
        t = t[1:]
    if ":" in t:
        t = t.split(":", 1)[0]
    if t.endswith(".lean"):
        t = t[:-5].replace("/", ".")
    return t


def select_heavy_roots(root: Path, targets: Sequence[str]) -> list[str]:
    """Return existing heavy cert root modules covered by `targets`."""
    non_opt = [t for t in targets if t and not t.startswith("-")]
    chosen: list[str] = []
    seen: set[str] = set()

    def _add(mod: str) -> None:
        if mod not in seen and (root / mod_to_rel_path(mod)).is_file():
            seen.add(mod)
            chosen.append(mod)

    if not non_opt:
        # Empty target list builds Lake defaultTargets (includes both arches).
        for mod in HEAVY_CERT_ROOTS:
            _add(mod)
        return chosen

    for raw in non_opt:
        norm = normalize_lake_target(raw)
        if norm == "LeanQbeAmd64":
            for mod in HEAVY_X64_ROOTS:
                _add(mod)
        elif norm == "LeanQbeArm64":
            for mod in HEAVY_ARM64_ROOTS:
                _add(mod)
        elif norm in HEAVY_CERT_ROOTS:
            _add(norm)
    return chosen


def git_blob_id(path: Path, cache: dict[Path, str] | None = None) -> str:
    """Compute exact Git blob SHA-1 for `path` (matches `git hash-object`)."""
    if cache is not None and path in cache:
        return cache[path]
    if not path.is_file():
        digest = "<missing>"
    else:
        data = path.read_bytes()
        header = f"blob {len(data)}\0".encode("ascii")
        h = hashlib.sha1()
        h.update(header)
        h.update(data)
        digest = h.hexdigest()
    if cache is not None:
        cache[path] = digest
    return digest


_LAKE_PKG_BUILD_KEYS = frozenset({
    "name",
    "srcDir",
    "buildDir",
    "libDir",
    "binDir",
    "irDir",
    "buildType",
    "backend",
    "platformIndependent",
    "requiresModuleSystem",
    "enableArtifactCache",
    "restoreAllArtifacts",
    "allowImportAll",
    "allowNonModules",
    "precompileModules",
    "precompileImports",
    "precompileArgs",
    "leanOptions",
    "moreLeanArgs",
    "weakLeanArgs",
    "moreLeancArgs",
    "weakLeancArgs",
    "moreLinkArgs",
    "weakLinkArgs",
    "moreLinkObjs",
    "weakLinkObjs",
    "moreLinkLibs",
    "weakLinkLibs",
    "dynlibs",
    "plugins",
    "nativeFacets",
    "bootstrap",
    "extraDepTargets",
    "require",
    "meta_if",
})


def _glob_matches_mod(pat: str, mod: str) -> bool:
    if pat.endswith(".*"):
        base = pat[:-2]
        return mod == base or mod.startswith(base + ".")
    if pat.endswith(".+"):
        base = pat[:-2]
        return mod.startswith(base + ".")
    return mod == pat


def _lean_lib_matches_mod(entry: dict[str, object], mod: str) -> bool:
    name = entry.get("name")
    roots_val = entry.get("roots")
    if isinstance(roots_val, list):
        roots = [r for r in roots_val if isinstance(r, str)]
    elif isinstance(name, str) and name:
        roots = [name]
    else:
        roots = []
    globs_val = entry.get("globs")
    if isinstance(globs_val, list):
        globs = [g for g in globs_val if isinstance(g, str)]
    else:
        globs = list(roots)
    return mod in roots or any(_glob_matches_mod(pat, mod) for pat in globs)


def _normalize_lib_for_closure(
    entry: dict[str, object],
    closure_set: set[str],
    pkg_precompile: bool,
) -> dict[str, object]:
    if entry.get("precompileLibrary") or pkg_precompile:
        return dict(entry)
    norm = dict(entry)
    for field in ("roots", "globs"):
        vals = norm.get(field)
        if isinstance(vals, list):
            norm[field] = [
                pat
                for pat in vals
                if isinstance(pat, str)
                and (pat.endswith((".*", ".+")) or any(_glob_matches_mod(pat, m) for m in closure_set))
            ]
    return norm


def _scoped_lakefile_digest(
    root: Path,
    root_mod: str,
    closure: list[str],
    blob_cache: dict[Path, str],
) -> str:
    """Hash only `lakefile.toml` inputs relevant to `root_mod`'s import closure."""
    import json
    import tomllib

    lakefile = root / "lakefile.toml"
    try:
        raw = lakefile.read_text(encoding="utf-8")
    except OSError:
        return f"raw:{git_blob_id(lakefile, blob_cache)}"
    try:
        doc = tomllib.loads(raw)
    except tomllib.TOMLDecodeError:
        return f"raw:{git_blob_id(lakefile, blob_cache)}"

    libs = [x for x in doc.get("lean_lib", []) if isinstance(x, dict)]
    exes = [x for x in doc.get("lean_exe", []) if isinstance(x, dict)]
    extern_libs = [x for x in doc.get("extern_lib", []) if isinstance(x, dict)]
    targets = [x for x in doc.get("target", []) if isinstance(x, dict)]

    # Lake's `Package.findModule?` searches `leanLibs` in reverse order (`findSomeRev?`).
    rev_libs = list(reversed(libs))
    needed_names: set[str] = set()
    extra_deps = doc.get("extraDepTargets")
    if isinstance(extra_deps, list):
        needed_names.update(x for x in extra_deps if isinstance(x, str))

    closure_set = set(closure)
    for mod in closure:
        for entry in rev_libs:
            if _lean_lib_matches_mod(entry, mod):
                lib_name = entry.get("name")
                if isinstance(lib_name, str) and lib_name:
                    needed_names.add(lib_name)
                break

    relevant_exes: list[dict[str, object]] = []
    for exe in exes:
        exe_name = exe.get("name")
        if exe.get("root") == root_mod or (isinstance(exe_name, str) and exe_name in needed_names):
            relevant_exes.append(exe)
            exe_needs = exe.get("needs")
            if isinstance(exe_needs, list):
                needed_names.update(x for x in exe_needs if isinstance(x, str))

    libs_by_name = {
        entry["name"]: entry
        for entry in libs
        if isinstance(entry.get("name"), str)
    }
    queue = sorted(needed_names)
    seen_names: set[str] = set()
    while queue:
        cur = queue.pop()
        if cur in seen_names:
            continue
        seen_names.add(cur)
        entry = libs_by_name.get(cur)
        if entry is None:
            continue
        for key in ("needs", "extraDepTargets"):
            vals = entry.get(key)
            if isinstance(vals, list):
                for dep in vals:
                    if isinstance(dep, str) and dep not in seen_names:
                        queue.append(dep)

    pkg_precompile = bool(doc.get("precompileModules"))
    scoped_libs = [
        _normalize_lib_for_closure(entry, closure_set, pkg_precompile)
        for entry in libs
        if isinstance(entry.get("name"), str) and entry["name"] in seen_names
    ]
    scoped_externs = [
        entry
        for entry in extern_libs
        if isinstance(entry.get("name"), str) and entry["name"] in seen_names
    ]
    scoped_targets = [
        entry
        for entry in targets
        if isinstance(entry.get("name"), str) and entry["name"] in seen_names
    ]
    pkg_cfg = {k: doc[k] for k in sorted(doc) if k in _LAKE_PKG_BUILD_KEYS}
    payload = {
        "pkg": pkg_cfg,
        "lean_lib": scoped_libs,
        "lean_exe": relevant_exes,
        "extern_lib": scoped_externs,
        "target": scoped_targets,
    }
    digest = hashlib.sha256(
        json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    ).hexdigest()
    return f"scoped:{digest}"


def compute_singleflight_key(
    root: Path,
    root_mod: str,
    *,
    import_cache: dict[str, list] | None = None,
    blob_cache: dict[Path, str] | None = None,
) -> str:
    """Compute deterministic 24-hex-char key over import closure blobs + scoped config."""
    imp_cache = {} if import_cache is None else import_cache
    b_cache = {} if blob_cache is None else blob_cache

    closure = sorted(compute_import_closure([root_mod], root, import_cache=imp_cache))
    h = hashlib.sha256()
    h.update(f"root:{root_mod}\n".encode("utf-8"))
    toolchain_blob = git_blob_id(root / "lean-toolchain", b_cache)
    h.update(f"cfg:lean-toolchain:{toolchain_blob}\n".encode("utf-8"))
    lakefile_digest = _scoped_lakefile_digest(root, root_mod, closure, b_cache)
    h.update(f"cfg:lakefile.toml:{lakefile_digest}\n".encode("utf-8"))

    for mod in closure:
        p = root / mod_to_rel_path(mod)
        if p.is_file():
            h.update(f"mod:{mod}:{git_blob_id(p, b_cache)}\n".encode("utf-8"))
    return h.hexdigest()[:24]


def _read_lock_meta(fd: int) -> dict[str, object]:
    try:
        os.lseek(fd, 0, os.SEEK_SET)
        raw = os.read(fd, 65536).decode("utf-8", errors="replace").strip()
        if not raw:
            return {}
        data = json.loads(raw)
        return data if isinstance(data, dict) else {}
    except (OSError, json.JSONDecodeError):
        return {}


def _write_lock_meta(fd: int, payload: dict[str, object]) -> None:
    encoded = (json.dumps(payload, sort_keys=True) + "\n").encode("utf-8")
    os.lseek(fd, 0, os.SEEK_SET)
    os.ftruncate(fd, 0)
    os.write(fd, encoded)
    try:
        os.fsync(fd)
    except OSError:
        pass


def compute_boost_jobs(base_jobs: int | None = None) -> int:
    """Choose conservative boosted job count for the single-flight holder."""
    if base_jobs is not None and base_jobs > 0:
        return base_jobs
    try:
        mem_avail_kib = 0
        with open("/proc/meminfo", encoding="utf-8") as fh:
            for line in fh:
                if line.startswith("MemAvailable:"):
                    mem_avail_kib = int(line.split()[1])
                    break
        mem_avail_mib = mem_avail_kib // 1024
    except OSError:
        mem_avail_mib = 65536
    reserve_mib = int(os.environ.get("LEANQBE_MEM_RESERVE_MIB", "32768"))
    per_job_mib = int(os.environ.get("LEANQBE_MEM_PER_JOB_MIB", "4096"))
    headroom = mem_avail_mib - reserve_mib
    mem_jobs = 1 if headroom < per_job_mib else headroom // per_job_mib
    ncpu = os.cpu_count() or 4
    try:
        load1 = os.getloadavg()[0]
    except OSError:
        load1 = 0.0
    idle = max(1, int(ncpu - load1))
    cpu_jobs = max(1, (idle * 2) // 3)
    return max(1, min(16, mem_jobs, cpu_jobs))


def run_singleflight_for_root(
    root: Path,
    root_mod: str,
    *,
    lock_dir: Path = DEFAULT_LOCK_DIR,
    wait_timeout: float = DEFAULT_WAIT_TIMEOUT,
    poll_interval: float = 0.25,
    jobs: int | None = None,
    mem_max: str = "48G",
    build_timeout: int = 3600,
    wfail: bool = True,
    dry_run: bool = False,
    use_systemd: bool | None = None,
    build_fn: Callable[[str, str, int], int] | None = None,
    cache_dir: str | None = None,
    import_cache: dict[str, list] | None = None,
    blob_cache: dict[Path, str] | None = None,
) -> SingleFlightResult:
    """Coordinate single-flight build for one heavy cert root."""
    t0 = time.monotonic()
    key = compute_singleflight_key(
        root, root_mod, import_cache=import_cache, blob_cache=blob_cache
    )
    lock_path = lock_dir / f"leanqbe_sf_{key}.lock"
    eff_jobs = compute_boost_jobs(jobs)
    eff_cache_dir = (
        cache_dir
        if cache_dir is not None
        else str(resolve_lake_cache_dir(root))
    )

    if os.environ.get("LEANQBE_NO_SINGLEFLIGHT") == "1":
        return SingleFlightResult(
            root=root_mod,
            key=key,
            lock_path=str(lock_path),
            role="disabled",
            returncode=0,
            elapsed_sec=time.monotonic() - t0,
        )

    if dry_run:
        return SingleFlightResult(
            root=root_mod,
            key=key,
            lock_path=str(lock_path),
            role="dry_run",
            returncode=0,
            elapsed_sec=time.monotonic() - t0,
        )

    lock_dir.mkdir(parents=True, exist_ok=True)
    fd = os.open(str(lock_path), os.O_CREAT | os.O_RDWR, 0o666)
    waited = False
    acquired = False
    try:
        try:
            fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
            acquired = True
        except BlockingIOError:
            waited = True
            print(
                f"heavy_singleflight: waiting on {root_mod} "
                f"(key={key}, lock={lock_path}, timeout={wait_timeout:g}s)",
                file=sys.stderr,
                flush=True,
            )
            deadline = time.monotonic() + max(0.0, wait_timeout)
            step = min(max(0.02, poll_interval), 0.5)
            while True:
                now = time.monotonic()
                if now >= deadline:
                    print(
                        f"heavy_singleflight: wait timeout ({wait_timeout:g}s) for "
                        f"{root_mod} (key={key}); proceeding gracefully",
                        file=sys.stderr,
                        flush=True,
                    )
                    return SingleFlightResult(
                        root=root_mod,
                        key=key,
                        lock_path=str(lock_path),
                        role="wait_timeout",
                        returncode=0,
                        elapsed_sec=time.monotonic() - t0,
                    )
                time.sleep(min(step, max(0.0, deadline - now)))
                try:
                    fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
                    acquired = True
                    break
                except BlockingIOError:
                    step = min(1.0, step * 1.25)

        meta = _read_lock_meta(fd)
        same_cache = meta.get("cache_dir", "") == eff_cache_dir
        if meta.get("state") == "done" and meta.get("rc") == 0 and same_cache:
            role = "waited" if waited else "cache_warm"
            if waited:
                print(
                    f"heavy_singleflight: holder completed {root_mod} "
                    f"(key={key}, waited={time.monotonic() - t0:.1f}s); restoring from cache",
                    file=sys.stderr,
                    flush=True,
                )
            return SingleFlightResult(
                root=root_mod,
                key=key,
                lock_path=str(lock_path),
                role=role,
                returncode=0,
                elapsed_sec=time.monotonic() - t0,
            )
        if waited and meta.get("state") == "failed":
            # Holder encountered a build error; let caller's own build report it cleanly.
            print(
                f"heavy_singleflight: previous holder failed for {root_mod} "
                f"(key={key}, rc={meta.get('rc')}); proceeding to caller build",
                file=sys.stderr,
                flush=True,
            )
            return SingleFlightResult(
                root=root_mod,
                key=key,
                lock_path=str(lock_path),
                role="waited",
                returncode=0,
                elapsed_sec=time.monotonic() - t0,
            )

        # We are the active holder: mark building and run the boosted build.
        _write_lock_meta(
            fd,
            {
                "state": "building",
                "pid": os.getpid(),
                "root": root_mod,
                "key": key,
                "jobs": eff_jobs,
                "cache_dir": eff_cache_dir,
                "started": time.time(),
            },
        )
        print(
            f"heavy_singleflight: holder building {root_mod} "
            f"(key={key}, jobs={eff_jobs}, mem={mem_max})",
            file=sys.stderr,
            flush=True,
        )

        if build_fn is not None:
            rc = int(build_fn(root_mod, key, eff_jobs))
        else:
            cmd = ["lake", "build"]
            if wfail:
                cmd.append("--wfail")
            cmd.append(root_mod)
            env_vars = {
                "LAKE_ARTIFACT_CACHE": os.environ.get("LAKE_ARTIFACT_CACHE", "true"),
                "LAKE_RESTORE_ARTIFACTS": os.environ.get("LAKE_RESTORE_ARTIFACTS", "true"),
                "LAKE_CACHE_DIR": eff_cache_dir,
                "LEAN_NUM_THREADS": str(eff_jobs),
            }
            proc = run_cgroup(
                cmd,
                memory_max=mem_max,
                timeout_sec=build_timeout,
                env_vars=env_vars,
                slice_name=DEFAULT_CGROUP_SLICE,
                use_systemd=use_systemd,
                cwd=str(root),
            )
            rc = proc.returncode

        _write_lock_meta(
            fd,
            {
                "state": "done" if rc == 0 else "failed",
                "rc": rc,
                "pid": os.getpid(),
                "root": root_mod,
                "key": key,
                "jobs": eff_jobs,
                "cache_dir": eff_cache_dir,
                "finished": time.time(),
            },
        )
        return SingleFlightResult(
            root=root_mod,
            key=key,
            lock_path=str(lock_path),
            role="holder",
            returncode=rc,
            elapsed_sec=time.monotonic() - t0,
        )
    finally:
        if acquired:
            try:
                fcntl.flock(fd, fcntl.LOCK_UN)
            except OSError:
                pass
        os.close(fd)


def _make_shell_build_fn(
    root: Path, template: str, cache_dir: str
) -> Callable[[str, str, int], int]:
    import subprocess

    def _run(root_mod: str, key: str, eff_jobs: int) -> int:
        argv = [
            tok.replace("{root}", root_mod)
            .replace("{key}", key)
            .replace("{jobs}", str(eff_jobs))
            for tok in shlex.split(template)
        ]
        env = os.environ.copy()
        env["LEAN_NUM_THREADS"] = str(eff_jobs)
        env["LAKE_CACHE_DIR"] = cache_dir
        env["LEANQBE_SF_ROOT"] = root_mod
        env["LEANQBE_SF_KEY"] = key
        return subprocess.run(argv, cwd=str(root), env=env, check=False).returncode

    return _run


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Single-flight lock coordinator for heavy LeanQbe cert builds."
    )
    parser.add_argument(
        "--root",
        type=Path,
        default=Path(__file__).resolve().parent.parent,
        help="Repository root directory.",
    )
    parser.add_argument(
        "--lock-dir",
        type=Path,
        default=Path(os.environ.get("LEANQBE_SF_LOCK_DIR", str(DEFAULT_LOCK_DIR))),
        help="Directory for /tmp/leanqbe_sf_<key>.lock files (default: /tmp).",
    )
    parser.add_argument(
        "--wait-timeout",
        type=float,
        default=float(os.environ.get("LEANQBE_SF_WAIT_TIMEOUT", str(DEFAULT_WAIT_TIMEOUT))),
        help="Maximum seconds a waiter blocks before proceeding gracefully (default: 1200).",
    )
    parser.add_argument(
        "--poll-interval",
        type=float,
        default=0.25,
        help="Initial waiter flock poll interval in seconds (default: 0.25).",
    )
    parser.add_argument(
        "--jobs",
        type=int,
        default=None,
        help="Explicit holder LEAN_NUM_THREADS (default: adaptive boosted).",
    )
    parser.add_argument(
        "--mem",
        default="48G",
        help="systemd MemoryMax for holder build (default: 48G).",
    )
    parser.add_argument(
        "--build-timeout",
        type=int,
        default=3600,
        help="Holder build timeout in seconds (default: 3600).",
    )
    parser.add_argument(
        "--no-wfail",
        action="store_true",
        help="Do not pass --wfail to lake build.",
    )
    parser.add_argument(
        "--no-systemd",
        action="store_true",
        help="Disable systemd-run scope wrapper for holder build.",
    )
    parser.add_argument(
        "--roots",
        nargs="+",
        default=None,
        help="Explicit heavy root module(s) to single-flight.",
    )
    parser.add_argument(
        "--targets",
        nargs="*",
        default=None,
        help="Lake build targets from which to auto-detect heavy cert roots.",
    )
    parser.add_argument(
        "--key-only",
        action="store_true",
        help="Print `<root> <key>` for each selected root and exit 0.",
    )
    parser.add_argument(
        "--detect-targets",
        action="store_true",
        help="Print detected heavy cert roots for --targets and exit 0.",
    )
    parser.add_argument(
        "--dry-run",
        action="store_true",
        help="Compute keys and report plan without acquiring locks or building.",
    )
    parser.add_argument(
        "--build-cmd",
        default=None,
        help="Custom build command template for testing ({root}, {key}, {jobs}).",
    )
    parser.add_argument(
        "--json",
        action="store_true",
        help="Emit JSON results summary.",
    )
    args = parser.parse_args(argv)
    repo_root = args.root.resolve()

    if args.roots is not None:
        selected = [normalize_lake_target(r) for r in args.roots if r.strip()]
    elif args.targets is not None:
        selected = select_heavy_roots(repo_root, args.targets)
    else:
        selected = select_heavy_roots(repo_root, [])

    if args.detect_targets:
        for mod in selected:
            print(mod)
        return 0

    if not selected:
        if args.json:
            print(json.dumps({"results": []}))
        return 0

    imp_cache: dict[str, list] = {}
    b_cache: dict[Path, str] = {}

    if args.key_only:
        for mod in selected:
            key = compute_singleflight_key(
                repo_root, mod, import_cache=imp_cache, blob_cache=b_cache
            )
            print(f"{mod} {key}")
        return 0

    eff_cache_dir = str(resolve_lake_cache_dir(repo_root))
    build_fn = (
        _make_shell_build_fn(repo_root, args.build_cmd, eff_cache_dir)
        if args.build_cmd is not None
        else None
    )
    use_systemd = False if args.no_systemd else None

    results: list[SingleFlightResult] = []
    final_rc = 0
    for mod in selected:
        res = run_singleflight_for_root(
            repo_root,
            mod,
            lock_dir=args.lock_dir,
            wait_timeout=args.wait_timeout,
            poll_interval=args.poll_interval,
            jobs=args.jobs,
            mem_max=args.mem,
            build_timeout=args.build_timeout,
            wfail=not args.no_wfail,
            dry_run=args.dry_run,
            use_systemd=use_systemd,
            build_fn=build_fn,
            cache_dir=eff_cache_dir,
            import_cache=imp_cache,
            blob_cache=b_cache,
        )
        results.append(res)
        if res.returncode != 0:
            final_rc = res.returncode
            break

    if args.json:
        print(json.dumps({"results": [asdict(r) for r in results]}, indent=2))
    return final_rc


if __name__ == "__main__":
    sys.exit(main())
