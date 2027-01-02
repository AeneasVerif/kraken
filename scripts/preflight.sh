#!/usr/bin/env bash
# <2s local pre-flight gate before launching any `lake build` or posting `[done]`.
# Usage: scripts/preflight.sh [--kissat] [BASE_REF]
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT"
RUN_KISSAT=0
BASE="HEAD~1"
BASE_SET=0

while [ $# -gt 0 ]; do
  case "$1" in
    --kissat)
      RUN_KISSAT=1
      shift
      ;;
    -h|--help)
      echo "Usage: scripts/preflight.sh [--kissat] [BASE_REF]"
      exit 0
      ;;
    *)
      if [ "$BASE_SET" -eq 0 ]; then
        BASE="$1"
        BASE_SET=1
        shift
      else
        echo "ERROR: unexpected argument: $1" >&2
        exit 2
      fi
      ;;
  esac
done

export GIT_OPTIONAL_LOCKS=0
PREFLIGHT_TMP="$(mktemp -d "${TMPDIR:-/tmp}/preflight.XXXXXX")"
STEP_NAMES=()
STEP_HEADERS=()
STEP_OUTS=()
STEP_ERRS=()
STEP_PIDS=()

_cleanup_preflight() {
  local pid
  for pid in "${STEP_PIDS[@]:-}"; do
    if [ -n "$pid" ] && kill -0 "$pid" 2>/dev/null; then
      pkill -P "$pid" 2>/dev/null || true
      kill "$pid" 2>/dev/null || true
    fi
  done
  wait 2>/dev/null || true
  rm -rf "$PREFLIGHT_TMP"
}
trap _cleanup_preflight EXIT

HAS_BASE_COMMIT=0
if git rev-parse --verify "${BASE}^{commit}" >/dev/null 2>&1; then
  HAS_BASE_COMMIT=1
fi

launch_step() {
  local name="$1"
  local header="$2"
  shift 2
  local idx="${#STEP_NAMES[@]}"
  local out_f="$PREFLIGHT_TMP/step_${idx}.out"
  local err_f="$PREFLIGHT_TMP/step_${idx}.err"
  STEP_NAMES+=("$name")
  STEP_HEADERS+=("$header")
  STEP_OUTS+=("$out_f")
  STEP_ERRS+=("$err_f")
  ( "$@" ) >"$out_f" 2>"$err_f" &
  STEP_PIDS+=($!)
}

step_1_whitespace() {
  if [ "$HAS_BASE_COMMIT" -eq 1 ]; then
    git diff --check "$BASE" -- . ':!Kraken' ':!Kraken*.lean' ':!bugfinders' ':!Att2Intel.lean' ':!Bedrock2C.lean' ':!README.md'
  else
    git diff --check -- . ':!Kraken' ':!Kraken*.lean' ':!bugfinders' ':!Att2Intel.lean' ':!Bedrock2C.lean' ':!README.md'
  fi
}

step_1b_commit_msgs() {
  if [ "$HAS_BASE_COMMIT" -ne 1 ]; then
    return 0
  fi
  timeout 15 python3 -B - "$BASE" <<'PY'
import re, subprocess, sys
base = sys.argv[1]
pat = re.compile(r"(?:^|[^0-9A-Za-z_])#[0-9]+")
merge_pfx = re.compile(r"^Merge PR #[0-9]+:")
log_args = ["git", "log", "-z", "--format=%H%n%B", f"{base}..HEAD"]
for upstream_ref in ("origin/main", "upstream/main"):
    if subprocess.run(
        ["git", "rev-parse", "--verify", f"{upstream_ref}^{{commit}}"],
        stdout=subprocess.DEVNULL,
        stderr=subprocess.DEVNULL,
    ).returncode == 0:
        log_args.append(f"^{upstream_ref}")
raw = subprocess.check_output(log_args, text=True)
bad = []
for rec in raw.split("\0"):
    if not rec:
        continue
    sha, _, msg = rec.partition("\n")
    subj, _, rest = msg.partition("\n")
    cleaned_subj = merge_pfx.sub("", subj, count=1)
    for ln_idx, ln in enumerate([cleaned_subj, *rest.splitlines()], 1):
        m = pat.search(ln)
        if m:
            bad.append(f"{sha[:8]}:{ln_idx}: disallowed '{m.group(0).strip()}' in commit message")
if bad:
    print("FAIL: commit message(s) contain #[0-9]+ GitHub auto-link syntax:", file=sys.stderr)
    for b in bad[:20]:
        print(f"  {b}", file=sys.stderr)
    sys.exit(1)
PY
}

step_1c_large_files() {
  timeout 15 python3 -B - "$BASE" "$ROOT" <<'PY'
import os
import subprocess
import sys
from pathlib import Path

base = sys.argv[1]
root = Path(sys.argv[2]).resolve()
sys.path.insert(0, str(root / "scripts"))
from lean_imports import run_git as _run_git  # noqa: E402

NON_LEAN_LIMIT = 100 * 1024  # 102,400 B
LEAN_LIMIT = 256 * 1024      # 262,144 B
# Self-contained C11 engine & 51-case SolveSpace A/B benchmark kept as single files per alignment.
LARGE_FILE_ALLOWLIST = {
    "LeanQbe/T/Examples/BRep/runtime/brep_exact_core.c",
    "LeanQbe/T/Examples/BRep/test/srf_ab_benchmark.cpp",
    "LeanQbe/T/Examples/Quartz/Bao1x/Verify/BioCrypto/Demo/bao-httpd/bins/bao1x-httpd/src/crypto.rs",
    "LeanQbe/T/Examples/Quartz/Bao1x/Verify/BioCrypto/Demo/bao-httpd/bins/bao1x-httpd/src/main.rs",
    "LeanQbe/T/Examples/Quartz/Bao1x/Verify/BioCrypto/Demo/bao-httpd/bins/bao1x-httpd/src/ssh_server.rs",
    "LeanQbe/T/Examples/Quartz/Bao1x/Verify/BioCrypto/Demo/bao-httpd/crates/bao-server/src/lib.rs",
    "LeanQbe/T/Examples/Quartz/Bao1x/Verify/BioCrypto/Demo/bao-httpd/crates/bao-tcp-fast/src/pool.rs",
    "LeanQbe/T/Examples/Quartz/Bao1x/Verify/BioCrypto/Demo/bao-httpd/crates/bao-tcp-fast/tests/protocol_suite.rs",
    "LeanQbe/T/Examples/Quartz/Bao1x/Verify/BioCrypto/Demo/bao-httpd/crates/bao1x-acme-net/src/lib.rs",
    "LeanQbe/T/Examples/Quartz/Bao1x/Verify/BioCrypto/Demo/bao-httpd/crates/bao1x-boot-rt/tools/mkuf2.py",
    "LeanQbe/T/Examples/Quartz/Bao1x/Verify/BioCrypto/Demo/bao-httpd/crates/bao1x-mlkem-bio/src/bio3_driver.rs",
    "LeanQbe/T/Examples/Quartz/Bao1x/Verify/BioCrypto/Demo/bao-httpd/crates/bao1x-p256-bio/src/lib.rs",
    "LeanQbe/T/Examples/Quartz/Bao1x/Verify/BioCrypto/Demo/bao-httpd/crates/bao1x-usb-ncm/src/ncm.rs",
    "LeanQbe/T/Examples/Quartz/Bao1x/Verify/BioCrypto/Demo/bao-httpd/crates/bao1x-zkne-sym/src/bio_core3_ghash.rs",
    "LeanQbe/T/Examples/Quartz/Bao1x/Verify/BioCrypto/Demo/bao-httpd/crates/ssh-slim/src/session.rs",
    "LeanQbe/T/Examples/Quartz/Bao1x/Verify/BioCrypto/Demo/bao-httpd/crates/tls-slim/src/handshake.rs",
    "LeanQbe/T/Examples/Quartz/Bao1x/Verify/BioCrypto/Demo/bao-httpd/crates/tls-slim/tests/openssl_interop.rs",
}


def run_git(*args: str, text: bool = True):
    return _run_git(root, *args, text=text)


base_ref: str | None = None
if run_git("rev-parse", "--verify", f"{base}^{{commit}}").returncode == 0:
    mb = run_git("merge-base", base, "HEAD")
    base_ref = mb.stdout.strip() if (mb.returncode == 0 and mb.stdout.strip()) else base
elif run_git("rev-parse", "--verify", "HEAD^{commit}").returncode == 0:
    base_ref = "HEAD"

candidates: set[str] = set()
if base_ref is not None:
    diff_res = run_git(
        "-c", "core.quotepath=false",
        "diff", "--name-only", "-z", "--no-renames", "--diff-filter=ACMR",
        base_ref,
        text=False,
    )
    if diff_res.returncode == 0:
        for raw_b in diff_res.stdout.split(b"\0"):
            if raw_b:
                candidates.add(raw_b.decode("utf-8"))
else:
    idx_res = run_git("-c", "core.quotepath=false", "ls-files", "-z", "--cached", text=False)
    if idx_res.returncode == 0:
        for raw_b in idx_res.stdout.split(b"\0"):
            if raw_b:
                candidates.add(raw_b.decode("utf-8"))

untracked_res = run_git(
    "-c", "core.quotepath=false", "ls-files", "-z", "--others", "--exclude-standard", text=False
)
if untracked_res.returncode == 0:
    for raw_b in untracked_res.stdout.split(b"\0"):
        if raw_b:
            candidates.add(raw_b.decode("utf-8"))

root_str = os.fspath(root)
oversized: list[tuple[str, int, int]] = []
for rel in sorted(candidates):
    if rel in LARGE_FILE_ALLOWLIST:
        continue
    full_str = os.path.join(root_str, rel)
    if not os.path.isfile(full_str):
        continue
    new_size = os.path.getsize(full_str)
    limit = LEAN_LIMIT if rel.endswith(".lean") else NON_LEAN_LIMIT
    if new_size > limit:
        oversized.append((rel, new_size, limit))

old_sizes: dict[str, int] = {}
if oversized and base_ref is not None:
    batch_rels = [rel for rel, _, _ in oversized if "\n" not in rel]
    nl_rels = [rel for rel, _, _ in oversized if "\n" in rel]
    for rel in nl_rels:
        sz_res = run_git("cat-file", "-s", f"{base_ref}:{rel}")
        if sz_res.returncode == 0 and sz_res.stdout.strip().isdigit():
            old_sizes[rel] = int(sz_res.stdout.strip())
    if batch_rels:
        payload = "\n".join(f"{base_ref}:{rel}" for rel in batch_rels) + "\n"
        proc = subprocess.run(
            ["git", "-C", root_str, "cat-file", "--batch-check=%(objecttype) %(objectsize)"],
            input=payload,
            capture_output=True,
            text=True,
            check=False,
        )
        if proc.returncode == 0:
            lines = proc.stdout.splitlines()
            for rel, line in zip(batch_rels, lines):
                parts = line.rsplit(" ", 1)
                if (
                    len(parts) == 2
                    and parts[0] in ("blob", "tree", "commit", "tag")
                    and parts[1].isdigit()
                ):
                    old_sizes[rel] = int(parts[1])
        else:
            for rel in batch_rels:
                sz_res = run_git("cat-file", "-s", f"{base_ref}:{rel}")
                if sz_res.returncode == 0 and sz_res.stdout.strip().isdigit():
                    old_sizes[rel] = int(sz_res.stdout.strip())

errs: list[str] = []
for rel, new_size, limit in oversized:
    old_size = old_sizes.get(rel)
    if old_size is None or new_size > old_size:
        kind = ".lean" if rel.endswith(".lean") else "non-.lean"
        old_desc = "new" if old_size is None else f"was {old_size} B"
        errs.append(
            f"{rel}: large {kind} file ({new_size} B > {limit} B limit, {old_desc}); "
            "fetch large external data outside git or split generated blobs"
        )

if errs:
    print("FAIL: large-file git-history guard rejected oversized file(s):", file=sys.stderr)
    for e in errs[:20]:
        print(f"  {e}", file=sys.stderr)
    sys.exit(1)
PY
}

step_3c2_headlines() {
  timeout 15 python3 -B - "$ROOT" <<'PY'
import sys
from pathlib import Path
root = Path(sys.argv[1]).resolve()
sys.path.insert(0, str(root / "scripts"))
from lean_imports import check_headlines_static
errs = check_headlines_static(root)
if errs:
    print("FAIL: scripts/headlines.d/ static check failed:", file=sys.stderr)
    for e in errs[:40]:
        print(f"  {e}", file=sys.stderr)
    sys.exit(1)
PY
}

step_3c3_claims_parity() {
  local claims_changed
  claims_changed="$({
    if [ "$HAS_BASE_COMMIT" -eq 1 ]; then
      git diff --name-only "$BASE" -- LeanQbe/Claims/ scripts/check_claims_parity.py 2>/dev/null || true
    else
      git diff --name-only HEAD -- LeanQbe/Claims/ scripts/check_claims_parity.py 2>/dev/null || true
    fi
    git ls-files --others --exclude-standard LeanQbe/Claims/ 2>/dev/null || true
  } | head -n 1 || true)"
  if [ -n "$claims_changed" ]; then
    echo "== preflight: 3c3. LeanQbe/Claims/ X64/Arm64 parity guard (<1s) =="
    timeout 15 python3 -B "$ROOT/scripts/check_claims_parity.py" --root "$ROOT"
  fi
}

step_4_kissat_c0() {
  local kissat_c0_changed kissat_fid_changed
  local -a fid_bench_paths=(
    bench/kissat/work_sizing.h
    bench/kissat/kissat_cli.c
    bench/kissat/bench_main.c
    bench/kissat/extract_c0_direct.py
    bench/kissat/gen_fidelity_sentinels.py
    bench/kissat/check_fidelity_sentinels.py
    bench/kissat/fidelity_sentinel_golden.json
  )
  kissat_c0_changed="$({
    if [ "$HAS_BASE_COMMIT" -eq 1 ]; then
      git diff --name-only --diff-filter=ACMR "$BASE" -- LeanQbe/T/Examples/Kissat 2>/dev/null || true
    else
      git diff --name-only --diff-filter=ACMR HEAD -- LeanQbe/T/Examples/Kissat 2>/dev/null || true
    fi
    git ls-files --others --exclude-standard LeanQbe/T/Examples/Kissat 2>/dev/null || true
  } | sort -u \
    | grep -E '^LeanQbe/T/Examples/Kissat/(Src/)?[^/]*\.lean$' \
    | grep -vE '(Proof|Lemmas|Spec|Arena|Inl|Hub|Bridge|Nv|SatSound)[0-9]*\.lean$' || true)"

  kissat_fid_changed="$({
    printf '%s\n' "$kissat_c0_changed"
    if [ "$HAS_BASE_COMMIT" -eq 1 ]; then
      git diff --name-only --diff-filter=ACMR "$BASE" -- \
        'LeanQbe/T/Examples/Kissat/Src/*.lean' "${fid_bench_paths[@]}" 2>/dev/null || true
    else
      git diff --name-only --diff-filter=ACMR HEAD -- \
        'LeanQbe/T/Examples/Kissat/Src/*.lean' "${fid_bench_paths[@]}" 2>/dev/null || true
    fi
    git ls-files --others --exclude-standard -- \
      'LeanQbe/T/Examples/Kissat/Src/*.lean' "${fid_bench_paths[@]}" 2>/dev/null || true
  } | sed '/^$/d' | head -n 1 || true)"

  if [ -n "$kissat_c0_changed" ]; then
    echo "== preflight: 4. Kissat C0-direct C99 syntax & warning fail-fast (<1s) =="
    local tmp_c="$PREFLIGHT_TMP/preflight-c0.c"
    local tgt="fidelity"
    timeout 30 python3 -B bench/kissat/extract_c0_direct.py --target "$tgt" --out "$tmp_c"
    timeout 30 clang -std=c99 -O2 -fwrapv -fno-strict-aliasing -Wall -Wextra -Werror \
      -Wno-unused-variable -ILeanQbe/T/Frontend/C0 -fsyntax-only "$tmp_c"
    echo "preflight C0-direct ($tgt): OK (c0_sha256=$(sha256sum "$tmp_c" | awk '{print $1}'))"
  fi

  if [ -n "$kissat_fid_changed" ] && \
     [ -f "$ROOT/bench/kissat/check_fidelity_sentinels.py" ] && \
     [ "${PREFLIGHT_SKIP_FIDELITY:-0}" != "1" ]; then
    echo "== preflight: 4b. Kissat Tier-1 hermetic fidelity & anti-degradation sentinels (<20s) =="
    timeout 60 python3 -B "$ROOT/bench/kissat/check_fidelity_sentinels.py" --tier1 --hermetic
  fi
}

step_4c_boringssl_fidelity() {
  local bssl_changed
  bssl_changed="$({
    if [ "$HAS_BASE_COMMIT" -eq 1 ]; then
      git diff --name-only --diff-filter=ACMR "$BASE" -- \
        LeanQbe/T/Examples/BoringSsl docs/boringssl_deviation_ledger.md \
        scripts/check_boringssl_fidelity.py test/boringssl 2>/dev/null || true
    else
      git diff --name-only --diff-filter=ACMR HEAD -- \
        LeanQbe/T/Examples/BoringSsl docs/boringssl_deviation_ledger.md \
        scripts/check_boringssl_fidelity.py test/boringssl 2>/dev/null || true
    fi
    git ls-files --others --exclude-standard -- \
      LeanQbe/T/Examples/BoringSsl docs/boringssl_deviation_ledger.md \
      scripts/check_boringssl_fidelity.py test/boringssl 2>/dev/null || true
  } | sed '/^$/d' | head -n 1 || true)"

  if [ -n "$bssl_changed" ] && [ -f "$ROOT/scripts/check_boringssl_fidelity.py" ]; then
    echo "== preflight: 4c. BoringSSL UPSTREAM provenance, ledger & ABI parity (<2s) =="
    timeout 15 python3 -B "$ROOT/scripts/check_boringssl_fidelity.py" --root "$ROOT"
    if [ -d "/google/src/files/head/depot/google3/third_party/openssl/boringssl/src/include" ] && \
       [ -f "$ROOT/test/boringssl/check_upstream_abi.py" ]; then
      timeout 15 python3 -B "$ROOT/test/boringssl/check_upstream_abi.py" --root "$ROOT"
    fi
  fi
}

step_4d_leankernel_fidelity() {
  local lk_changed
  lk_changed="$({
    if [ "$HAS_BASE_COMMIT" -eq 1 ]; then
      git diff --name-only --diff-filter=ACMRD "$BASE" -- \
        LeanQbe/T/Examples/LeanKernel scripts/check_lk_upstream_fidelity.py 2>/dev/null || true
    else
      git diff --name-only --diff-filter=ACMRD HEAD -- \
        LeanQbe/T/Examples/LeanKernel scripts/check_lk_upstream_fidelity.py 2>/dev/null || true
    fi
    git ls-files --others --exclude-standard -- \
      LeanQbe/T/Examples/LeanKernel scripts/check_lk_upstream_fidelity.py 2>/dev/null || true
  } | sed '/^$/d' | head -n 1 || true)"

  if [ -n "$lk_changed" ] && [ -f "$ROOT/scripts/check_lk_upstream_fidelity.py" ]; then
    echo "== preflight: 4d. LeanKernel upstream fidelity & deviation revert guard (<2s) =="
    timeout 30 python3 -B "$ROOT/scripts/check_lk_upstream_fidelity.py" --root "$ROOT" --verify-revert
  fi
}

step_3d_native_static() {
  local ns_timeout="${NATIVE_STATIC_TIMEOUT_SEC:-240}"
  if [ "${LEANQBE_NO_SCAN_CACHE:-0}" = "1" ] || ! git rev-parse --is-inside-work-tree >/dev/null 2>&1; then
    NATIVE_STATIC_TIMEOUT_SEC="$ns_timeout" timeout "$ns_timeout" bash "$ROOT/native/check.sh" --static-only
    return $?
  fi
  timeout "$ns_timeout" python3 -B - "$ROOT" "$ns_timeout" <<'PY'
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

root = Path(sys.argv[1]).resolve()
ns_timeout = sys.argv[2] if len(sys.argv) > 2 and sys.argv[2] else "240"
sys.path.insert(0, str(root / "scripts"))
from _lean_lexer import (  # noqa: E402
    ATTR_OVERRIDE_PRE_RE as attr_override_pre_re,
    AXIOM_BYPASS_RE as axiom_bypass_re,
    AXIOM_DECL_CTOR_RE as axiom_decl_re,
    REPO_P03_PRE_RE as p03_pre_re,
)
from lean_imports import (  # noqa: E402
    compute_import_closure,
    parse_imports,
    parse_imports_text,
)

native_check = root / "native" / "check.sh"
lean_imports_py = root / "scripts" / "lean_imports.py"
lean_lexer_py = root / "scripts" / "_lean_lexer.py"
preflight_sh = root / "scripts" / "preflight.sh"
sha_h = hashlib.sha256(native_check.read_bytes())
for extra_path in (lean_imports_py, lean_lexer_py, preflight_sh):
    if extra_path.is_file():
        sha_h.update(b"\0")
        sha_h.update(extra_path.read_bytes())
script_sha = sha_h.hexdigest()

cache_home = Path(os.environ.get("XDG_CACHE_HOME") or (Path.home() / ".cache"))
cache_path = cache_home / "lean-qbe" / "native_static_scan_v1.json"

TARGETED_EXACT = frozenset(
    {
        "lean-toolchain",
        "LeanQbeTest/T/AsmV2NativeBridgeX64Test.lean",
        "LeanQbeTest/T/AsmV2NativeBridgeArm64Test.lean",
        "bv_decide_qbe/BvDecideQbe/FFI.lean",
        "LeanQbeTest/T/Std3GuardTest.lean",
        "LeanQbeTest/T/SoundnessP0TcbGuardTest.lean",
        "examples/collatz_onefile/CollatzOneFile.lean",
        "LeanQbeTest/T/CompilerCoverageFixture.lean",
        "bv_decide_qbe/BvDecideQbeTest/UnitTest.lean",
        "tier1/Bench/GrindCheckers/Common/MetaBench.lean",
        "tier1/Examples/PolyDenote/bench/Bench.lean",
        "tier1/Bao1xNetlist/AuditObsNegativeTest.lean",
    }
)
TARGETED_PREFIXES = ("native/", "attest/", "LeanQbe/T/Native/")
TARGETED_DIRS = frozenset({"native", "attest", "LeanQbe/T/Native"})


def is_targeted(rel: str) -> bool:
    clean = rel.rstrip("/")
    return rel.startswith(TARGETED_PREFIXES) or clean in TARGETED_EXACT or clean in TARGETED_DIRS


def run_full_static() -> int:
    env = dict(os.environ)
    env["NATIVE_STATIC_TIMEOUT_SEC"] = ns_timeout
    return subprocess.run(
        ["timeout", ns_timeout, "bash", str(native_check), "--static-only"],
        env=env,
        check=False,
    ).returncode


# 1. Inspect working-tree / index changes and untracked files in one git invocation.
st_res = subprocess.run(
    ["git", "-C", str(root), "status", "--porcelain=v1", "-z", "-uall"],
    capture_output=True,
    check=False,
)
if st_res.returncode != 0:
    sys.exit(run_full_static())

dirty_paths: set[str] = set()
tokens = st_res.stdout.split(b"\0")
idx = 0
while idx < len(tokens):
    tok = tokens[idx]
    idx += 1
    if not tok:
        continue
    if len(tok) < 4:
        sys.exit(run_full_static())
    code = tok[:2].decode("utf-8", errors="replace")
    path_s = tok[3:].decode("utf-8")
    dirty_paths.add(path_s)
    if code[0] in ("R", "C") or code[1] in ("R", "C"):
        if idx < len(tokens) and tokens[idx]:
            dirty_paths.add(tokens[idx].decode("utf-8"))
        idx += 1

# 2. Read indexed blob hashes for all tracked files in one git invocation.
ls_res = subprocess.run(
    ["git", "-C", str(root), "ls-files", "-s", "-z"],
    capture_output=True,
    check=False,
)
if ls_res.returncode != 0:
    sys.exit(run_full_static())

lean_index: dict[str, str] = {}
targeted_index: list[tuple[str, str]] = []
for raw_entry in ls_res.stdout.split(b"\0"):
    if not raw_entry:
        continue
    meta, _, rel_b = raw_entry.partition(b"\t")
    if not rel_b:
        continue
    parts = meta.split()
    if len(parts) < 2:
        continue
    blob_sha = parts[1].decode("ascii", errors="ignore")
    rel = rel_b.decode("utf-8")
    if is_targeted(rel):
        targeted_index.append((rel, blob_sha))
    elif rel.endswith(".lean"):
        lean_index[rel] = blob_sha

targeted_index.sort()
targeted_payload = json.dumps(
    {"script": script_sha, "targeted": targeted_index},
    separators=(",", ":"),
).encode("utf-8")
targeted_key = hashlib.sha256(targeted_payload).hexdigest()

cache_data: dict[str, object] = {}
if cache_path.is_file():
    try:
        loaded = json.loads(cache_path.read_text(encoding="utf-8"))
        if isinstance(loaded, dict):
            cache_data = loaded
    except (OSError, json.JSONDecodeError):
        cache_data = {}

targeted_keys = [k for k in cache_data.get("targeted_keys", []) if isinstance(k, str)]
blobs_by_script = cache_data.get("blobs_by_script", {})
if not isinstance(blobs_by_script, dict):
    blobs_by_script = {}
clean_blobs = set(
    b for b in blobs_by_script.get(script_sha, []) if isinstance(b, str)
)

def save_cache(new_keys: list[str], updated_blobs: set[str]) -> None:
    try:
        cache_path.parent.mkdir(parents=True, exist_ok=True)
        # Keep a small bounded history across scripts/worktrees.
        blobs_map = {
            k: v
            for k, v in blobs_by_script.items()
            if isinstance(k, str) and isinstance(v, list) and k != script_sha
        }
        if len(blobs_map) > 3:
            for old_k in list(blobs_map.keys())[:-3]:
                blobs_map.pop(old_k, None)
        blobs_list = sorted(updated_blobs)
        if len(blobs_list) > 60000:
            blobs_list = blobs_list[-60000:]
        blobs_map[script_sha] = blobs_list
        payload = {
            "targeted_keys": new_keys[-32:],
            "blobs_by_script": blobs_map,
        }
        tmp = cache_path.with_name(f"{cache_path.name}.tmp.{os.getpid()}")
        tmp.write_text(json.dumps(payload, separators=(",", ":")), encoding="utf-8")
        os.replace(tmp, cache_path)
    except OSError:
        pass

def blob_cache_key(rel: str, blob_sha: str) -> str:
    cls = "archive" if rel.startswith(("archive/", "bugfinders/")) else "live"
    return f"{cls}:{blob_sha}"


targeted_dirty = any(is_targeted(p) for p in dirty_paths)
if targeted_dirty or targeted_key not in targeted_keys:
    rc = run_full_static()
    if rc != 0:
        sys.exit(rc)
    new_keys = [k for k in targeted_keys if k != targeted_key]
    if not targeted_dirty:
        new_keys.append(targeted_key)
    for rel, blob_sha in lean_index.items():
        if rel not in dirty_paths:
            clean_blobs.add(blob_cache_key(rel, blob_sha))
    save_cache(new_keys, clean_blobs)
    sys.exit(0)

# 3. Cache hit for native/attest/allowlist Checks 1, 3b/3c allowlists, 4..8.
# First verify live transitive closure from native/attest runtime seeds (<5ms)
# so indirect transitive paths (`Interp -> ... -> FastInterp.* -> ByteArrayLE`)
# always trigger `native/check.sh --static-only` even when `ByteArrayLE` was not
# directly imported in the edited file.
NATIVE_CLOSURE_SEED_RELS = (
    "LeanQbe/T/Native/ExecConfigElab.lean",
    "LeanQbe/T/Native/Std3GuardElab.lean",
    "LeanQbe/T/Native/ExecConfig.lean",
    "LeanQbe/T/Native/Std3Guard.lean",
    "LeanQbe/T/Native/Spec.lean",
    "LeanQbe/T/Native/NatBytes.lean",
    "LeanQbe/T/Native/Arena.lean",
    "LeanQbe/T/Native/VerifiedImage.lean",
    "LeanQbe/T/Native/Image.lean",
    "LeanQbe/T/Native/Portable.lean",
    "LeanQbe/T/Native/InterpArenaBytes.lean",
    "LeanQbe/T/Native/InterpArena.lean",
    "LeanQbe/T/Native/InterpVM.lean",
    "LeanQbe/T/Native/Interp.lean",
    "LeanQbe/T/Native/InterpCodecBytes.lean",
    "LeanQbe/T/Native/InterpCodec.lean",
)
closure_seed_mods: list[str] = [
    rel[:-5].replace("/", ".")
    for rel in NATIVE_CLOSURE_SEED_RELS
    if (root / rel).is_file()
]
attest_hook = root / "attest" / "LeanQbeAttest.lean"
if attest_hook.is_file():
    closure_seed_mods.extend(imp.module for imp in parse_imports(attest_hook)[1])
if (
    closure_seed_mods
    and "LeanQbe.T.FastInterp.ByteArrayLE" in compute_import_closure(closure_seed_mods, root)
):
    sys.exit(run_full_static())

# Pre-screen only dirty, untracked, or uncached `.lean` files using exact
# repo-wide triggers imported from `_lean_lexer` (shared with `native/check.sh`);
# any candidate hit delegates to full `native/check.sh --static-only`.


def _is_protected_native_mod(mod: str) -> bool:
    return (
        mod in ("LeanQbeNative", "LeanQbe.Native", "LeanQbeAttest", "LeanQbe.Attest", "LeanQbe.T.Native")
        or mod.startswith(("LeanQbe.Native.", "LeanQbe.Attest.", "LeanQbe.T.Native."))
    )


to_scan: list[tuple[str, str | None]] = []
seen_rel: set[str] = set()
for rel, blob_sha in lean_index.items():
    bkey = blob_cache_key(rel, blob_sha)
    if rel in dirty_paths or bkey not in clean_blobs:
        seen_rel.add(rel)
        to_scan.append((rel, None if rel in dirty_paths else bkey))
for rel in sorted(dirty_paths):
    if rel.endswith(".lean") and not is_targeted(rel) and rel not in seen_rel:
        seen_rel.add(rel)
        to_scan.append((rel, None))

new_clean_blobs: set[str] = set()
for rel, clean_blob in to_scan:
    p = root / rel
    if not p.is_file() or ".lake" in p.parts or ".git" in p.parts:
        continue
    txt = p.read_text(encoding="utf-8")
    hit = False
    if "import" in txt:
        try:
            imps = parse_imports_text(txt)[1]
        except ValueError:
            hit = True
            imps = []
        for imp in imps:
            if imp.is_all and _is_protected_native_mod(imp.module):
                hit = True
                break
    if not hit and "runAttestedWith" in txt:
        hit = True
    if not hit and "axiomDecl" in txt and axiom_decl_re.search(txt):
        hit = True
    if not hit and ("xiom" in txt or "addDeclWithoutChecking" in txt) and axiom_bypass_re.search(txt):
        hit = True
    if not hit and not rel.startswith(("archive/", "bugfinders/")) and (
        p03_pre_re.search(txt) or ("attribute" in txt and attr_override_pre_re.search(txt))
    ):
        hit = True
    if not hit and ("terpHook" in txt or "_interp_hook_obs" in txt):
        hit = True
    if hit:
        rc = run_full_static()
        sys.exit(rc)
    if clean_blob is not None:
        new_clean_blobs.add(clean_blob)

if new_clean_blobs:
    clean_blobs.update(new_clean_blobs)
    save_cache(targeted_keys, clean_blobs)

print(
    f"native/check.sh (static cached): OK "
    f"(clean_blobs={len(clean_blobs)}, scanned={len(to_scan)})"
)
PY
}

step_3e_pack64_vm() {
  local fastinterp_changed=""
  if [ "$HAS_BASE_COMMIT" -eq 1 ] && [ "${LEANQBE_NO_SCAN_CACHE:-0}" != "1" ]; then
    fastinterp_changed="$({
      git diff --name-only --diff-filter=ACMRD "$BASE" -- \
        LeanQbe/T/FastInterp \
        scripts/check_pack64_vm.py \
        lakefile.toml \
        lean-toolchain 2>/dev/null || true
      git ls-files --others --exclude-standard -- \
        LeanQbe/T/FastInterp \
        scripts/check_pack64_vm.py \
        lakefile.toml \
        lean-toolchain 2>/dev/null || true
    } | head -n 1 || true)"
    if [ -z "$fastinterp_changed" ]; then
      timeout 15 python3 -B - "$ROOT" <<'PY'
import os
from pathlib import Path
import sys

root = Path(sys.argv[1]).resolve()
sys.path.insert(0, str(root / "scripts"))
import check_pack64_vm as cp

if hasattr(cp, "check_pack64_sources"):
    sys.exit(
        cp.check_pack64_sources(
            root,
            source_ok_suffix=" [obj check skipped: FastInterp unchanged vs base]",
        )
    )
os.execvp(
    "python3",
    ["python3", "-B", str(root / "scripts/check_pack64_vm.py"), "--root", str(root)],
)
PY
      return $?
    fi
  fi
  timeout 30 python3 -B "$ROOT/scripts/check_pack64_vm.py" --root "$ROOT"
}

step_3h_olean_bloat() {
  local -a args=(
    --root "$ROOT"
    --top 0
    --no-census
    --check-simp-bombs
    --fail-on-simp-bombs
  )
  if [ "$HAS_BASE_COMMIT" -eq 1 ]; then
    args+=(--base "$BASE")
    if [ -d "$ROOT/.lake/build/lib/lean" ]; then
      args+=(
        --fail-on-priv-regression "${LEANQBE_PRIV_RATCHET_MB:-0.0}"
        --fail-on-pub-eq-def-regression "${LEANQBE_PUB_EQ_DEF_RATCHET:-0}"
        --check-biocrypto-budget
        --fail-on-biocrypto-budget
        --biocrypto-new-only
      )
    fi
  fi
  timeout 90 python3 -B "$ROOT/scripts/audit_olean_bloat.py" "${args[@]}"
}

step_3i_eager_fallbacks() {
  if [ "$HAS_BASE_COMMIT" -eq 1 ]; then
    timeout 15 python3 -B "$ROOT/scripts/lint_eager_fallbacks.py" --root "$ROOT" --base "$BASE"
  else
    timeout 15 python3 -B "$ROOT/scripts/lint_eager_fallbacks.py" --root "$ROOT"
  fi
}

launch_step "1" "== preflight: 1. whitespace & conflict markers ==" step_1_whitespace
launch_step "1b" "== preflight: 1b. commit-message #[0-9]+ guard (<1s) ==" step_1b_commit_msgs
launch_step "1c" "== preflight: 1c. large-file git-history guard (<1s) ==" step_1c_large_files
launch_step "2a" "== preflight: 2. firewall & strict hub sync (<1s) ==" \
  timeout 30 python3 -B scripts/check_firewall.py --root "$ROOT" --require-isa --data-proof --purity-ref --purity-spec --modsys
launch_step "2b" "" \
  timeout 30 python3 -B scripts/sync_hubs.py --root "$ROOT" --check --strict
step_3_lean_hygiene() {
  if [ "$HAS_BASE_COMMIT" -eq 1 ]; then
    timeout 30 python3 -B scripts/lean_imports.py preflight-hygiene --base "$BASE" --root "$ROOT"
  else
    timeout 30 python3 -B scripts/lean_imports.py preflight-hygiene --root "$ROOT"
  fi
}

STEP_3_HDR="== preflight: 3. changed .lean hygiene "
STEP_3_HDR+="(tokens, <2500 LOC, <=450L/decl, <=100c all, tracked imports, "
STEP_3_HDR+="@[expose], P0-5, legacy ratchet) =="
launch_step "3" "$STEP_3_HDR" step_3_lean_hygiene
launch_step "3b" "== preflight: 3b. P0-1 TCB diff guard (unsafe) & C0 per-function Spec/Proofs guards (<1s) ==" \
  timeout 30 python3 -B scripts/lean_imports.py preflight-tcb-c0 "$BASE" "$ROOT"

if [ -f "$ROOT/scripts/check_readme_claims.py" ]; then
  launch_step "3c" "== preflight: 3c. README soundness claims & manifest guard (<1s) ==" \
    timeout 15 python3 -B "$ROOT/scripts/check_readme_claims.py" --root "$ROOT" --fast
fi

if [ -d "$ROOT/scripts/headlines.d" ]; then
  launch_step "3c2" "== preflight: 3c2. headlines.d/ static module & duplicate guard (<1s) ==" \
    step_3c2_headlines
fi

if [ -f "$ROOT/scripts/check_claims_parity.py" ]; then
  launch_step "3c3" "" step_3c3_claims_parity
fi

if [ -f "$ROOT/native/check.sh" ]; then
  launch_step "3d" "== preflight: 3d. native/ TCB & import-all guard (<1s) ==" \
    step_3d_native_static
fi

if [ -f "$ROOT/scripts/check_pack64_vm.py" ]; then
  launch_step "3e" "== preflight: 3e. Pack64VM primary switch-cliff & disasm guard (<1s) ==" \
    step_3e_pack64_vm
fi

if [ -f "$ROOT/scripts/check_wasm_bytes_sha256.py" ]; then
  launch_step "3f" "== preflight: 3f. guestWmWasmBytes canonical SHA-256 guard (<1s) ==" \
    timeout 15 python3 -B "$ROOT/scripts/check_wasm_bytes_sha256.py" --root "$ROOT"
fi

if [ -f "$ROOT/scripts/check_boot0_bytes_sha256.py" ]; then
  launch_step "3g" "== preflight: 3g. bao1xBoot0Bytes canonical SHA-256 guard (<1s) ==" \
    timeout 15 python3 -B "$ROOT/scripts/check_boot0_bytes_sha256.py" --root "$ROOT"
fi

if [ -f "$ROOT/scripts/audit_olean_bloat.py" ]; then
  launch_step "3h" "== preflight: 3h. simp-bomb & .olean.private bloat ratchet (<2s) ==" \
    step_3h_olean_bloat
fi

if [ -f "$ROOT/scripts/lint_eager_fallbacks.py" ]; then
  launch_step "3i" "== preflight: 3i. eager-fallback thunk lint (<1s) ==" \
    step_3i_eager_fallbacks
fi

launch_step "4" "" step_4_kissat_c0
launch_step "4c" "" step_4c_boringssl_fidelity
launch_step "4d" "" step_4d_leankernel_fidelity

for i in "${!STEP_PIDS[@]}"; do
  pid="${STEP_PIDS[$i]}"
  rc=0
  wait "$pid" || rc=$?
  STEP_PIDS[$i]=""
  if [ -n "${STEP_HEADERS[$i]}" ]; then
    echo "${STEP_HEADERS[$i]}"
  fi
  if [ -s "${STEP_OUTS[$i]}" ]; then
    cat "${STEP_OUTS[$i]}"
  fi
  if [ -s "${STEP_ERRS[$i]}" ]; then
    cat "${STEP_ERRS[$i]}" >&2
  fi
  if [ "$rc" -ne 0 ]; then
    exit "$rc"
  fi
done

if [ "$RUN_KISSAT" -eq 1 ]; then
  echo "== preflight: 5. Kissat dual-arch fast preflight gate =="
  bash "$ROOT/scripts/kissat_fast_check.sh"
fi

echo "== preflight: ALL PASSED =="
