#!/usr/bin/env bash
# lean-qbe quality gate. Run from anywhere: scripts/check.sh
#
# Environment knobs:
#   CHECK_SCOPE=full|auto|class0|rdeps|x64|arm64 (or `--scope <scope>`)
#       Defaults to `full` when `CHECK_BASE` is unset (100% backward compatible), or `auto`
#       when `CHECK_BASE` is set. In `auto` mode (with `CHECK_BASE` defaulting to `HEAD~1`),
#       a fail-closed classifier selects:
#         - `class0`: ONLY when >=1 files changed, 0 `.lean`/gate/toolchain files changed, and
#           100% of changed files match the non-Lean allowlist (0 `lake` calls, <15s).
#         - `rdeps`:  Graph-driven reverse-dependency scope via `scripts/rdeps_scope.py` when
#           changed files are non-core `.lean` + safe non-`.lean` files with `0` deletions and
#           `|rdeps| <= CHECK_RDEPS_MAX` (default `250`). Uses a 2-slot fast-lane lock
#           (`/tmp/leanqbe_check_fast_{0,1}.lock`) and `MemoryMax=16G`.
#         - `x64`:    ONLY when `rdeps` fails closed and 100% of changed `.lean` files are under
#           `LeanQbe/T/Amd64/` or `LeanQbeTest/T/*{X64,Amd64}*.lean`, and any non-`.lean` files
#           are docs / `scripts/headlines.d/amd64.txt`. Skips `LeanQbeArm64` & `leanqbe-arm64`.
#         - `arm64`:  Symmetric for `LeanQbe/T/Arm64/` / `LeanQbeTest/T/*Arm64*.lean`.
#         - `full`:   Fail-closed default for any other file or empty/unresolvable diff.
#   CHECK_RDEPS_MAX=<N>
#       Maximum reverse-dependency closure size allowed for `rdeps` before failing closed
#       (default: `250`).
#   LAKE_JOBS=<N|auto>
#       Sets `LEAN_NUM_THREADS=$LAKE_JOBS` for Step 1 `lake build` (defaults to
#       `${LEAN_NUM_THREADS:-auto}`: adaptive from idle cores & MemAvailable keeping
#       >= 32 GiB free; explicit integer `LAKE_JOBS` or `LEAN_NUM_THREADS` is always
#       respected). Lake 5.0 controls build concurrency via `LEAN_NUM_THREADS`.
#   CHECK_LOCK_FILE=<path>
#       Advisory `flock` lockfile serializing heavy Step 1 `lake build` (`full|x64|arm64`)
#       (default: `/tmp/leanqbe_check_build.lock`). Fast-lane `rdeps` builds use a 2-slot
#       lock (`${CHECK_FAST_LOCK_PREFIX:-/tmp/leanqbe_check_fast}_{0,1}.lock`). Set
#       `CHECK_NO_LOCK=1` to bypass.
#   CHECK_MEM_MAX=<size>
#       `MemoryMax` passed to `systemd-run --user --scope --slice=leanqbe-builds.slice`
#       (with `MemorySwapMax=0`, `OOMPolicy=kill`) for Step 1 `lake build`
#       (default: `48G` for heavy scopes, `16G` via `CHECK_FAST_MEM_MAX` for `rdeps`).
#       Set `CHECK_NO_SCOPE=1` to bypass.
#   CHECK_TIMES=0|1
#       Set to `1` to enable standalone Step 5 re-elaboration CPU timing.
#
# Steps (for Lean scopes `full`, `x64`, `arm64`):
#  1. Builds scoped targets with warnings as errors (`lake build --wfail`, including
#     `LeanQbeBootstrap0` & `LeanQbeBootstrap0Test` in `full` and `x64` scopes).
#  2. Fails on any `sorry` (build log and source files) and scans all tracked `.lean` files
#     for `sorry`, `admit`, non-meta `axiom `, `@[implemented_by]`, `@[extern]`, `trustCompiler`,
#     and native-code tactics (`bv_decide`, `native_decide`, `decide +native`, `ofReduceBool`,
#     `ofReduceNat`) outside comments and string/char literals.
#  3. Checks import closures (`LeanQbe` arch-free, `LeanQbeAmd64` / `LeanQbeBootstrap0` /
#     `LeanQbeBootstrap0Test` no AArch64, `LeanQbeArm64` no X64, `LeanQbeRv32` / `LeanQbeXed`
#     arch-free, reachability of `LeanQbe/T/` from `LeanQbe`, `LeanQbe{Amd64,Arm64,Rv32,Xed}`,
#     and `LeanQbeBootstrap0`; no retired untyped files).
#  3b. Incrementality firewall (`check_firewall.py --require-isa --data-proof --purity-ref --purity-spec --modsys`)
#      and barrel/hub lint (`sync_hubs.py --check --strict`).
#  4. Single-session compiled `.olean` axiom & `isUnsafe` audit (`audit_axioms --strict-std3`
#     over `importModules (loadExts := true) (trustLevel := 0)`) for active `scripts/headlines.d/*.txt`,
#     plus `#print axioms` verification from the Step 1 build log (`<= std3` and `!isUnsafe`).
#  5. Standalone re-elaboration timing when `CHECK_TIMES=1`.
#
# Every command runs under `timeout`. Exit code 0 iff all checks pass.
set -uo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT"

# shellcheck source=scripts/common.sh
source "$ROOT/scripts/common.sh"
leanqbe_export_lake_cache "$ROOT"

classify_stdin() {
  python3 -B "$ROOT/scripts/lean_imports.py" classify-stdin
}

MODE="run"
CLI_JOBS=""
CLI_SCOPE=""
while [ $# -gt 0 ]; do
  case "$1" in
    --classify-stdin) MODE="classify_stdin"; shift ;;
    --print-scope) MODE="print_scope"; shift ;;
    --scope)
      [ $# -ge 2 ] && [ -n "$2" ] || { echo "check.sh: $1 requires a non-empty argument" >&2; exit 2; }
      CLI_SCOPE="$2"; shift 2 ;;
    --scope=*)
      CLI_SCOPE="${1#--scope=}"
      [ -n "$CLI_SCOPE" ] || { echo "check.sh: --scope requires a non-empty argument" >&2; exit 2; }
      shift ;;
    -j|--jobs)
      [ $# -ge 2 ] && [ -n "$2" ] || { echo "check.sh: $1 requires a non-empty argument" >&2; exit 2; }
      CLI_JOBS="$2"; shift 2 ;;
    --jobs=*)
      CLI_JOBS="${1#--jobs=}"
      [ -n "$CLI_JOBS" ] || { echo "check.sh: --jobs requires a non-empty argument" >&2; exit 2; }
      shift ;;
    -h|--help)
      sed -n '2,51p' "${BASH_SOURCE[0]}"
      exit 0 ;;
    *)
      echo "check.sh: unknown option: $1" >&2
      exit 2 ;;
  esac
done

if [ "$MODE" = "classify_stdin" ]; then
  classify_stdin
  exit $?
fi

BUILD_TIMEOUT="${BUILD_TIMEOUT:-3600}"
LEAN_TIMEOUT="${LEAN_TIMEOUT:-600}"
LAKE_JOBS="${CLI_JOBS:-${LAKE_JOBS:-${LEAN_NUM_THREADS:-auto}}}"
USER_CHECK_LOCK_FILE="${CHECK_LOCK_FILE+set}"
USER_CHECK_MEM_MAX="${CHECK_MEM_MAX+set}"
CHECK_LOCK_FILE="${CHECK_LOCK_FILE:-/tmp/leanqbe_check_build.lock}"
CHECK_FAST_LOCK_PREFIX="${CHECK_FAST_LOCK_PREFIX:-/tmp/leanqbe_check_fast}"
CHECK_MEM_MAX="${CHECK_MEM_MAX:-48G}"
CHECK_FAST_MEM_MAX="${CHECK_FAST_MEM_MAX:-16G}"
CHECK_RDEPS_MAX="${CHECK_RDEPS_MAX:-250}"
CHECK_NO_LOCK="${CHECK_NO_LOCK:-0}"
CHECK_NO_SCOPE="${CHECK_NO_SCOPE:-0}"
ALLOWED="propext Classical.choice Quot.sound"

if [ -n "$CLI_SCOPE" ]; then
  CHECK_SCOPE="$CLI_SCOPE"
elif [ -z "${CHECK_SCOPE:-}" ]; then
  if [ -n "${CHECK_BASE:-}" ]; then
    CHECK_SCOPE="auto"
  else
    CHECK_SCOPE="full"
  fi
fi

case "$CHECK_SCOPE" in
  auto|class0|rdeps|x64|arm64|full) ;;
  *) echo "FAIL: invalid CHECK_SCOPE='$CHECK_SCOPE' (expected auto|class0|rdeps|x64|arm64|full)" >&2; exit 2 ;;
esac

rdeps_scope_ok() {
  [ -n "$CHANGED_FILES" ] && [ -f "$ROOT/scripts/rdeps_scope.py" ] \
    && printf '%s\n' "$CHANGED_FILES" | timeout 60 python3 -B "$ROOT/scripts/rdeps_scope.py" \
      --root "$ROOT" --changed - --base "$CHECK_BASE" \
      --max-rdeps "$CHECK_RDEPS_MAX" --check-only >/dev/null 2>&1
}

CHANGED_FILES=""
RESOLVED_SCOPE="$CHECK_SCOPE"
if [ "$CHECK_SCOPE" = "auto" ] || [ "$CHECK_SCOPE" = "rdeps" ]; then
  CHECK_BASE="${CHECK_BASE:-HEAD~1}"
  if git rev-parse --verify "${CHECK_BASE}^{commit}" >/dev/null 2>&1; then
    if CHANGED_FILES="$({
      git diff --name-only --no-renames "${CHECK_BASE}...HEAD" &&
      git diff --name-only --no-renames HEAD &&
      git ls-files --others --exclude-standard
    } | sort -u)"; then
      if [ "$CHECK_SCOPE" = "auto" ]; then
        has_deleted=0
        while IFS= read -r cf; do
          [ -n "$cf" ] && [ ! -f "$ROOT/$cf" ] && { has_deleted=1; break; }
        done <<<"$CHANGED_FILES"
        STATIC_SCOPE="$(printf '%s\n' "$CHANGED_FILES" | classify_stdin)"
        if [ "$has_deleted" -eq 1 ]; then
          RESOLVED_SCOPE="full"
        elif [ "$STATIC_SCOPE" = "class0" ]; then
          RESOLVED_SCOPE="class0"
        elif rdeps_scope_ok; then
          RESOLVED_SCOPE="rdeps"
        else
          RESOLVED_SCOPE="$STATIC_SCOPE"
        fi
      elif rdeps_scope_ok; then
        RESOLVED_SCOPE="rdeps"
      else
        RESOLVED_SCOPE="full"
      fi
    else
      RESOLVED_SCOPE="full"
    fi
  else
    RESOLVED_SCOPE="full"
  fi
fi

if [ "$MODE" = "print_scope" ]; then
  printf '%s\n' "$RESOLVED_SCOPE"
  exit 0
fi

TMP="$(mktemp -d "${TMPDIR:-/tmp}/leanqbe-check.XXXXXX")"
_LEANQBE_CLEANUP_PATHS+=("$TMP")
leanqbe_register_traps
fail=0
err() { echo "FAIL: $*"; fail=1; }

scan_lean_forbidden_tokens() {
  timeout 60 python3 -B "$ROOT/scripts/lean_imports.py" scan-forbidden "$ROOT"
}

check_e1_g5_hygiene() {
  local failed=0
  if git ls-files --cached 'LeanQbe/*.lean' 'LeanQbe/**/*.lean' \
      | grep -v '^LeanQbe/T/' \
      | grep -v '^LeanQbe/Claims/' \
      | grep -v '^LeanQbe/Bedrock2/'; then
    err "retired untyped E1 .lean files remain tracked under LeanQbe/ outside LeanQbe/{T,Claims,Bedrock2}/"
    failed=1
  fi
  if git ls-files --cached 'LeanQbeTest/*.lean' 'LeanQbeTest/**/*.lean' \
      | grep -v '^LeanQbeTest/T/'; then
    err "retired untyped E1 .lean files remain tracked under LeanQbeTest/ outside LeanQbeTest/T/"
    failed=1
  fi
  if git ls-files --cached 'LeanQbeTest/*SpikeS2*' 'LeanQbeTest/**/*SpikeS2*' | grep .; then
    err "temporary SpikeS2 files remain tracked under LeanQbeTest/"
    failed=1
  fi
  local g5_re='^\s*(public\s+|meta\s+)*import\s+(all\s+)?LeanQbe\.'
  if git ls-files -z 'LeanQbe/T/*.lean' 'LeanQbe/T/**/*.lean' \
      | (set +o pipefail; xargs -0 grep -HnE "$g5_re" 2>/dev/null) \
      | grep -vE ':[0-9]+:\s*(public\s+|meta\s+)*import\s+(all\s+)?LeanQbe\.(T|Claims|Bedrock2)\.'; then
    err "LeanQbe/T module imports untyped E1 module (G5 violation)"
    failed=1
  fi
  return "$failed"
}

gate_bash_n() {
  local shf pid rc=0
  local -a pids=() files=()
  while IFS= read -r shf; do
    [ -f "$shf" ] || continue
    files+=("$shf")
    timeout 30 bash -n "$shf" &
    pids+=("$!")
  done < <(git ls-files --cached --others --exclude-standard '*.sh' | sort -u)
  for idx in "${!pids[@]}"; do
    if ! wait "${pids[$idx]}"; then
      echo "bash -n failed: ${files[$idx]}" >&2
      rc=1
    fi
  done
  return "$rc"
}

gate_py_compile() {
  local -a py_files=()
  mapfile -t py_files < <(git ls-files --cached --others --exclude-standard '*.py' | sort -u)
  if [ "${#py_files[@]}" -gt 0 ]; then
    timeout 30 env PYTHONDONTWRITEBYTECODE=1 PYTHONPYCACHEPREFIX="$TMP/pycache" \
      python3 -m py_compile "${py_files[@]}"
  fi
}

gate_bootstrap0_g5() {
  if git ls-files -z 'LeanQbeBootstrap0Test/*.lean' 'LeanQbeBootstrap0Test/**/*.lean' \
      | (set +o pipefail; xargs -0 grep -HnE '^\s*(public\s+|meta\s+)*import\s+(all\s+)?LeanQbe\.([^T]|T[^.])' 2>/dev/null); then
    return 1
  fi
  return 0
}

gate_conflicts() {
  local cf rc=0
  while IFS= read -r cf; do
    [ -f "$cf" ] || continue
    if grep -nE '^(<{7}|={7}|>{7})( |$)' "$cf"; then
      echo "merge conflict marker in $cf" >&2
      rc=1
    fi
  done <<<"$CHANGED_FILES"
  return "$rc"
}

gate_olean_bloat() {
  local scope_mode="${1:-full}"
  local ratchet_mb="${LEANQBE_PRIV_RATCHET_MB:-0.0}"
  local eq_def_ratchet="${LEANQBE_PUB_EQ_DEF_RATCHET:-0}"
  local base_ref="${CHECK_BASE:-HEAD~1}"
  if [ "$scope_mode" = "class0" ] || [ -z "${CHECK_BASE:-}" ]; then
    timeout 30 python3 -B "$ROOT/scripts/audit_olean_bloat.py" \
      --root "$ROOT" --top 0 --no-census \
      --check-simp-bombs --fail-on-simp-bombs || return $?
    if [ "$scope_mode" != "class0" ] && git rev-parse --verify "${base_ref}^{commit}" >/dev/null 2>&1; then
      timeout 60 python3 -B "$ROOT/scripts/audit_olean_bloat.py" \
        --root "$ROOT" --base "$base_ref" --top 0 --no-census \
        --fail-on-priv-regression "$ratchet_mb" \
        --fail-on-pub-eq-def-regression "$eq_def_ratchet" || return $?
    fi
    return 0
  fi
  local -a args=(
    --root "$ROOT" --top 0 --no-census
    --check-simp-bombs --fail-on-simp-bombs
  )
  if git rev-parse --verify "${base_ref}^{commit}" >/dev/null 2>&1; then
    args+=(
      --base "$base_ref"
      --fail-on-priv-regression "$ratchet_mb"
      --fail-on-pub-eq-def-regression "$eq_def_ratchet"
    )
  fi
  timeout 60 python3 -B "$ROOT/scripts/audit_olean_bloat.py" "${args[@]}"
}

run_scripts_unit_tests() {
  local no_lake="${1:-0}"
  local -a env_args=(-u CHECK_SCOPE -u CHECK_BASE PYTHONDONTWRITEBYTECODE=1)
  [ "$no_lake" = "1" ] && env_args+=(CHECK_NO_LAKE_TESTS=1)
  if [ -f "$ROOT/scripts/run_py_tests.sh" ]; then
    env "${env_args[@]}" bash "$ROOT/scripts/run_py_tests.sh" --suite scripts_core
  else
    timeout 180 env "${env_args[@]}" python3 -B -m unittest discover -s "$ROOT/scripts" -p 'test_*.py'
  fi
}

GATE_HEADERS=()
GATE_MSGS=()
GATE_LOGS=()
GATE_TAILS=()
GATE_PIDS=()

launch_gate() {
  local header="$1" err_msg="$2" log_file="$3" tail_on_fail="$4"
  shift 4
  GATE_HEADERS+=("$header")
  GATE_MSGS+=("$err_msg")
  GATE_LOGS+=("$log_file")
  GATE_TAILS+=("$tail_on_fail")
  "$@" >"$log_file" 2>&1 &
  GATE_PIDS+=("$!")
}

wait_gates() {
  local i pid rc header msg log tail_n
  for i in "${!GATE_PIDS[@]}"; do
    pid="${GATE_PIDS[$i]}"
    header="${GATE_HEADERS[$i]}"
    msg="${GATE_MSGS[$i]}"
    log="${GATE_LOGS[$i]}"
    tail_n="${GATE_TAILS[$i]}"
    rc=0
    wait "$pid" || rc=$?
    [ -n "$header" ] && echo "$header"
    if [ "$tail_n" -gt 0 ]; then
      if [ "$rc" -ne 0 ] && [ -s "$log" ]; then
        tail -n "$tail_n" "$log"
      fi
    elif [ -s "$log" ]; then
      cat "$log"
    fi
    if [ "$rc" -ne 0 ]; then
      err "$msg"
    fi
  done
  GATE_HEADERS=()
  GATE_MSGS=()
  GATE_LOGS=()
  GATE_TAILS=()
  GATE_PIDS=()
}

echo "== check.sh: scope=$RESOLVED_SCOPE (requested=$CHECK_SCOPE)"

# Collect active headline lines (<Module> <const>) into $TMP/headlines_all.txt
python3 -B "$ROOT/scripts/_common.py" collect-headlines "$ROOT" "$TMP/headlines_all.txt"

headline_total="$(wc -l <"$TMP/headlines_all.txt" | tr -d ' ')"

if [ "$RESOLVED_SCOPE" = "class0" ]; then
  gidx=0
  launch_gate "== 1c0. shell syntax (bash -n)" "bash -n failed on one or more .sh files" "$TMP/c0_gate_$((gidx++)).log" 0 gate_bash_n
  launch_gate "== 2c0. python syntax (py_compile)" "python3 -m py_compile failed" "$TMP/c0_gate_$((gidx++)).log" 0 gate_py_compile
  launch_gate "== 2c0b. Python unit tests & pure-Python gates (0 lake calls)" "scripts unit tests failed (scripts_core)" "$TMP/scripts_unittest.log" 60 \
    run_scripts_unit_tests 1
  launch_gate "" "run_py_tests.sh failed" "$TMP/run_py_tests.log" 60 \
    env CHECK_NO_LAKE_TESTS=1 bash "$ROOT/scripts/run_py_tests.sh"
  launch_gate "" "incrementality firewall check failed (check_firewall.py)" "$TMP/c0_gate_$((gidx++)).log" 0 \
    timeout 60 python3 -B "$ROOT/scripts/check_firewall.py" --root "$ROOT" --require-isa --data-proof --purity-ref --purity-spec --modsys
  launch_gate "" "barrel/hub check failed (sync_hubs.py --check --strict)" "$TMP/c0_gate_$((gidx++)).log" 0 \
    timeout 60 python3 -B "$ROOT/scripts/sync_hubs.py" --root "$ROOT" --check --strict
  if [ -f "$ROOT/scripts/check_readme_claims.py" ]; then
    launch_gate "" "README soundness claims & manifest guard failed (check_readme_claims.py --fast)" "$TMP/c0_gate_$((gidx++)).log" 0 \
      timeout 15 python3 -B "$ROOT/scripts/check_readme_claims.py" --root "$ROOT" --fast
  fi
  if [ -f "$ROOT/scripts/check_claims_parity.py" ]; then
    launch_gate "" "LeanQbe/Claims/ X64/Arm64 parity guard failed (check_claims_parity.py)" "$TMP/c0_gate_$((gidx++)).log" 0 \
      timeout 15 python3 -B "$ROOT/scripts/check_claims_parity.py" --root "$ROOT"
  fi
  if [ -f "$ROOT/scripts/check_wasm_bytes_sha256.py" ]; then
    launch_gate "" "guestWmWasmBytes SHA-256 guard failed (check_wasm_bytes_sha256.py)" "$TMP/c0_gate_$((gidx++)).log" 0 \
      timeout 15 python3 -B "$ROOT/scripts/check_wasm_bytes_sha256.py" --root "$ROOT"
  fi
  launch_gate "== 3c0. forbidden tokens, native-code tactics & tracked-file hygiene (0 lake calls)" \
    "forbidden token (sorry/admit/axiom/@[implemented_by]/@[extern]/trustCompiler/native tactic) in a .lean file" \
    "$TMP/c0_gate_$((gidx++)).log" 0 scan_lean_forbidden_tokens
  if [ -f "$ROOT/native/check.sh" ]; then
    launch_gate "" "native/ static TCB guard failed (native/check.sh --static-only)" "$TMP/c0_gate_$((gidx++)).log" 0 \
      timeout 30 bash "$ROOT/native/check.sh" --static-only
  fi
  if [ -f "$ROOT/scripts/check_pack64_vm.py" ]; then
    launch_gate "" "Pack64VM primary switch-cliff / disasm guard failed (check_pack64_vm.py)" "$TMP/c0_gate_$((gidx++)).log" 0 \
      timeout 30 python3 -B "$ROOT/scripts/check_pack64_vm.py" --root "$ROOT"
  fi
  if [ -f "$ROOT/scripts/audit_olean_bloat.py" ]; then
    launch_gate "" "simp-bomb guard failed (audit_olean_bloat.py --check-simp-bombs)" "$TMP/c0_gate_$((gidx++)).log" 0 \
      gate_olean_bloat class0
  fi
  launch_gate "" "E1/G5 hygiene check failed" "$TMP/c0_gate_$((gidx++)).log" 0 check_e1_g5_hygiene
  launch_gate "" "merge conflict marker in changed file(s)" "$TMP/c0_gate_$((gidx++)).log" 0 gate_conflicts
  wait_gates

  if [ "$headline_total" -le 0 ]; then
    err "no active headline theorems found in scripts/headlines.d/"
  fi

  if [ $fail -eq 0 ]; then
    echo "== check.sh: ALL PASSED (class0, 0 lake calls)"
  else
    echo "== check.sh: FAILED"
  fi
  exit $fail
fi

# Determine scoped Step 1 build targets
if [ "$RESOLVED_SCOPE" = "full" ]; then
  TARGETS=(LeanQbe LeanQbeAmd64 LeanQbeArm64 LeanQbeClaimsCore LeanQbeClaimsX64 LeanQbeClaimsArm64 LeanQbeTest LeanQbeBootstrap0 LeanQbeBootstrap0Test LeanQbeXed KrakenRISCV LeanQbeRv32 leanqbe leanqbe-arm64)
elif [ "$RESOLVED_SCOPE" = "rdeps" ]; then
  printf '%s\n' "$CHANGED_FILES" >"$TMP/changed_files.txt"
  if mapfile -t TARGETS < <(
    timeout 60 python3 -B "$ROOT/scripts/rdeps_scope.py" \
      --root "$ROOT" --changed "$TMP/changed_files.txt" \
      --base "${CHECK_BASE:-HEAD~1}" \
      --max-rdeps "$CHECK_RDEPS_MAX" \
      --out-headlines "$TMP/rdeps_headlines_filter.txt"
  ) && [ "${#TARGETS[@]}" -gt 0 ]; then
    :
  else
    echo "   rdeps exceeded cap or hit core/deleted file; failing closed to full"
    RESOLVED_SCOPE="full"
    TARGETS=(LeanQbe LeanQbeAmd64 LeanQbeArm64 LeanQbeClaimsCore LeanQbeClaimsX64 LeanQbeClaimsArm64 LeanQbeTest LeanQbeBootstrap0 LeanQbeBootstrap0Test LeanQbeXed KrakenRISCV LeanQbeRv32 leanqbe leanqbe-arm64)
  fi
else
  TARGETS=(LeanQbe LeanQbeClaimsCore LeanQbeXed KrakenRISCV LeanQbeRv32)
  if [ "$RESOLVED_SCOPE" = "x64" ]; then
    TARGETS+=(LeanQbeAmd64 LeanQbeClaimsX64 LeanQbeBootstrap0 LeanQbeBootstrap0Test leanqbe)
  else
    TARGETS+=(LeanQbeArm64 LeanQbeClaimsArm64 leanqbe-arm64)
  fi
  printf '%s\n' "$CHANGED_FILES" >"$TMP/changed_files.txt"
  mapfile -t SCOPED_TESTS < <(
    timeout 60 python3 -B "$ROOT/scripts/_common.py" scoped-tests "$ROOT" \
      "$RESOLVED_SCOPE" "$TMP/headlines_all.txt" "$TMP/changed_files.txt"
  )
  TARGETS+=("${SCOPED_TESTS[@]}")
fi

LAKE_JOBS_WAS_AUTO=0
if [ "$LAKE_JOBS" = "auto" ]; then
  LAKE_JOBS_WAS_AUTO=1
  if [ "$RESOLVED_SCOPE" = "rdeps" ]; then
    LAKE_JOBS="$(leanqbe_adaptive_jobs 8)"
  else
    LAKE_JOBS="$(leanqbe_adaptive_jobs 16)"
  fi
fi

ACTIVE_MEM_MAX="$CHECK_MEM_MAX"
if [ "$RESOLVED_SCOPE" = "rdeps" ] && [ -z "$USER_CHECK_MEM_MAX" ]; then
  ACTIVE_MEM_MAX="$CHECK_FAST_MEM_MAX"
elif [ -z "$USER_CHECK_MEM_MAX" ] && [ "$LAKE_JOBS_WAS_AUTO" -eq 1 ]; then
  ACTIVE_MEM_MAX="$(leanqbe_adaptive_mem_gib "$LAKE_JOBS" 48 64)G"
fi

echo "== 1. build (warnings as errors, LAKE_JOBS=$LAKE_JOBS, MemoryMax=$ACTIVE_MEM_MAX): ${TARGETS[*]}"
if [ "${LEANQBE_NO_SINGLEFLIGHT:-0}" != "1" ] && leanqbe_targets_need_singleflight "${TARGETS[@]}"; then
  echo "   single-flight check for heavy cert roots (LAKE_CACHE_DIR=${LAKE_CACHE_DIR:-<default>})"
  sf_rc=0
  leanqbe_maybe_singleflight "$ROOT" "$LAKE_JOBS" "$ACTIVE_MEM_MAX" "$BUILD_TIMEOUT" 1 -- "${TARGETS[@]}" \
    >"$TMP/singleflight.log" 2>&1 || sf_rc=$?
  [ -s "$TMP/singleflight.log" ] && tail -n 40 "$TMP/singleflight.log"
  if [ "$sf_rc" -ne 0 ]; then
    echo "   single-flight holder exited with $sf_rc; running scoped lake build for full diagnostics"
  fi
fi
cgroup_lock_args=()
if [ "$RESOLVED_SCOPE" = "rdeps" ] && [ -z "$USER_CHECK_LOCK_FILE" ]; then
  cgroup_lock_args=(--fast-lock "$CHECK_FAST_LOCK_PREFIX")
else
  cgroup_lock_args=(--lock "$CHECK_LOCK_FILE")
fi
rc=0
run_cgroup --mem "$ACTIVE_MEM_MAX" --unit-prefix leanqbe-check \
  --timeout "$BUILD_TIMEOUT" --log "$TMP/build.log" "${cgroup_lock_args[@]}" -- \
  env "LEAN_NUM_THREADS=$LAKE_JOBS" lake build --wfail "${TARGETS[@]}" || rc=$?
leanqbe_print_build_summary "$TMP/build.log"
[ $rc -eq 0 ] || err "lake build exited with $rc (124 = timeout); full log: rerun 'lake build --wfail ${TARGETS[*]}'"

STANDALONE_LEAN_SCRIPTS=(
  scripts/GenNvCert.lean
  scripts/GenOracle.lean
  scripts/GenOracleCommon.lean
  scripts/GenOracleX64.lean
  scripts/GenOracleArm64.lean
  scripts/KissatEmitSmokeX64.lean
  test/asm_elf64/emit_m0_test.lean
  test/asm_elf64/emit_x64_m0_test.lean
  test/cec/emit_cec_cpp.lean
  test/wasm_spec/wasm_lean_bridge.lean
)
STANDALONE_PIDS=()
STANDALONE_NAMES=()
STANDALONE_LOGS=()
for script in "${STANDALONE_LEAN_SCRIPTS[@]}"; do
  if [ "$RESOLVED_SCOPE" = "full" ] || printf '%s\n' "$CHANGED_FILES" | grep -qxF "$script"; then
    if [ -f "$ROOT/$script" ]; then
      leanqbe_throttle_jobs "${LAKE_JOBS:-4}"
      s_log="$TMP/standalone_${#STANDALONE_PIDS[@]}.log"
      STANDALONE_NAMES+=("$script")
      STANDALONE_LOGS+=("$s_log")
      timeout "$LEAN_TIMEOUT" lake env lean -DwarningAsError=true "$ROOT/$script" >"$s_log" 2>&1 &
      STANDALONE_PIDS+=("$!")
    fi
  fi
done
for i in "${!STANDALONE_PIDS[@]}"; do
  s_rc=0
  wait "${STANDALONE_PIDS[$i]}" || s_rc=$?
  script="${STANDALONE_NAMES[$i]}"
  s_log="${STANDALONE_LOGS[$i]}"
  echo "== 1b. standalone script typecheck ($script)"
  [ -s "$s_log" ] && cat "$s_log"
  [ "$s_rc" -eq 0 ] || err "$script failed typecheck (--wfail)"
done

echo "== 2. sorry"
if leanqbe_has_sorry_in_log "$TMP/build.log"; then
  err "sorry in the build"
fi

gidx=0
launch_gate "== 2b. forbidden tokens & native-code tactics across all tracked .lean files" \
  "forbidden token (sorry/admit/axiom/@[implemented_by]/@[extern]/trustCompiler/native tactic) in a .lean file" \
  "$TMP/gate_$((gidx++)).log" 0 scan_lean_forbidden_tokens
if [ -f "$ROOT/native/check.sh" ]; then
  launch_gate "" "native/ static TCB guard failed (native/check.sh --static-only)" \
    "$TMP/gate_$((gidx++)).log" 0 timeout 30 bash "$ROOT/native/check.sh" --static-only
fi

launch_gate "== 3. import closures" "import closure or reachability check failed" \
  "$TMP/gate_$((gidx++)).log" 0 timeout 60 python3 -B "$ROOT/scripts/_common.py" check-closures "$ROOT" "$TMP" "$RESOLVED_SCOPE"
launch_gate "" "E1/G5 hygiene check failed" "$TMP/gate_$((gidx++)).log" 0 check_e1_g5_hygiene
launch_gate "" "LeanQbeBootstrap0Test module imports untyped E1 module (G5 violation)" \
  "$TMP/gate_$((gidx++)).log" 0 gate_bootstrap0_g5

if [ -f "$ROOT/scripts/check_firewall.py" ]; then
  launch_gate "== 3b. incrementality firewall & barrel hub lint" \
    "incrementality firewall check failed (check_firewall.py)" "$TMP/gate_$((gidx++)).log" 0 \
    timeout 60 python3 -B "$ROOT/scripts/check_firewall.py" --root "$ROOT" --require-isa --data-proof --purity-ref --purity-spec --modsys
else
  echo "== 3b. incrementality firewall & barrel hub lint"
  err "missing $ROOT/scripts/check_firewall.py"
fi
if [ -f "$ROOT/scripts/sync_hubs.py" ]; then
  launch_gate "" "barrel/hub check failed (sync_hubs.py --check --strict)" \
    "$TMP/gate_$((gidx++)).log" 0 timeout 60 python3 -B "$ROOT/scripts/sync_hubs.py" --root "$ROOT" --check --strict
fi
if [ "$RESOLVED_SCOPE" = "full" ] || printf '%s\n' "$CHANGED_FILES" | grep -q '^scripts/'; then
  launch_gate "== 3c. scripts unit tests (scripts_core)" \
    "scripts unit tests failed (scripts_core)" "$TMP/scripts_unittest.log" 60 \
    run_scripts_unit_tests 0
fi
if [ "$RESOLVED_SCOPE" = "full" ]; then
  launch_gate "== 3c1. fast Python unit suites (run_py_tests.sh)" \
    "run_py_tests.sh failed" "$TMP/run_py_tests.log" 60 \
    bash "$ROOT/scripts/run_py_tests.sh"
else
  py_suites=()
  py_suite_rules=(
    'perf:^(scripts/perf/|bench/kissat/)'
    'kissat:^bench/kissat/'
    'bv_decide:^bv_decide_qbe/scripts/'
    'cec:^tools/cec/'
    'bench_sundance:^(scripts|bench)/sundance/'
    'sundance:^scripts/sundance/'
    'firewall:^scripts/firewall/'
    'tools_roundtrip:^tools/roundtrip_audit/'
    'tools_cpc:^tools/cpc/'
    'tools_run:^tools/leanqbe_run/'
  )
  for rule in "${py_suite_rules[@]}"; do
    suite="${rule%%:*}"
    pat="${rule#*:}"
    if printf '%s\n' "$CHANGED_FILES" | grep -qE "$pat"; then
      py_suites+=(--suite "$suite")
    fi
  done
  if [ "${#py_suites[@]}" -gt 0 ]; then
    launch_gate "== 3c1. incremental Python unit suites (${py_suites[*]})" \
      "run_py_tests.sh (${py_suites[*]}) failed" "$TMP/run_py_tests.log" 60 \
      bash "$ROOT/scripts/run_py_tests.sh" "${py_suites[@]}"
  fi
fi

step4_header="== 4. axiom & isUnsafe audit"
if [ -f "$ROOT/scripts/check_readme_claims.py" ]; then
  launch_gate "$step4_header" "README claims manifest & headlines verification failed" \
    "$TMP/gate_$((gidx++)).log" 0 timeout 15 python3 -B "$ROOT/scripts/check_readme_claims.py" --root "$ROOT" --fast --verify-headlines
  step4_header=""
fi
if [ -f "$ROOT/scripts/check_claims_parity.py" ]; then
  launch_gate "$step4_header" "LeanQbe/Claims/ X64/Arm64 parity guard failed (check_claims_parity.py)" \
    "$TMP/gate_$((gidx++)).log" 0 timeout 15 python3 -B "$ROOT/scripts/check_claims_parity.py" --root "$ROOT"
  step4_header=""
fi
if [ -f "$ROOT/scripts/check_wasm_bytes_sha256.py" ]; then
  launch_gate "$step4_header" "guestWmWasmBytes SHA-256 guard failed (check_wasm_bytes_sha256.py)" \
    "$TMP/gate_$((gidx++)).log" 0 timeout 15 python3 -B "$ROOT/scripts/check_wasm_bytes_sha256.py" --root "$ROOT"
  step4_header=""
fi
if [ -f "$ROOT/scripts/check_pack64_vm.py" ]; then
  launch_gate "$step4_header" "Pack64VM primary switch-cliff / disasm guard failed (check_pack64_vm.py)" \
    "$TMP/gate_$((gidx++)).log" 0 timeout 30 python3 -B "$ROOT/scripts/check_pack64_vm.py" --root "$ROOT"
  step4_header=""
fi
if [ -f "$ROOT/scripts/audit_olean_bloat.py" ]; then
  launch_gate "$step4_header" "simp-bomb / .olean.private bloat ratchet failed (audit_olean_bloat.py)" \
    "$TMP/gate_$((gidx++)).log" 0 gate_olean_bloat "$RESOLVED_SCOPE"
  step4_header=""
fi
wait_gates
[ -n "$step4_header" ] && echo "$step4_header"
# Build log: every `#print axioms` that the build printed.
grep -E "depends on axioms|does not depend on any axioms" "$TMP/build.log" >"$TMP/axioms.txt" || true
# Headline theorems: `<Module> <constant>` from scripts/headlines.d/*.txt,
# filtered by CHECK_SCOPE, audited in a single compiled `audit_axioms` session
# (`importModules (loadExts := false)`, O(V+E) shared `Std.HashSet Name`,
# verifying `<= std3` and `!isUnsafe`).
want=0
got=0
if [ "$headline_total" -gt 0 ]; then
  rdeps_filter_arg=""
  [ "$RESOLVED_SCOPE" = "rdeps" ] && [ -f "$TMP/rdeps_headlines_filter.txt" ] \
    && rdeps_filter_arg="$TMP/rdeps_headlines_filter.txt"
  timeout 60 python3 -B "$ROOT/scripts/_common.py" audit-batches "$ROOT" "$TMP" "$RESOLVED_SCOPE" "$rdeps_filter_arg" \
    || err "headline audit batching failed"

  want="$(wc -l <"$TMP/selected_headlines.txt" | tr -d ' ')"
  if [ "$want" -gt 0 ]; then
    audit_key="$(cat "$ROOT/lean-toolchain" "$ROOT/scripts/AuditAxioms.lean" "$ROOT/scripts/AuditAxiomsIR.lean" | sha256sum | cut -c1-16)"
    local_bin="$ROOT/.lake/build/bin/audit_axioms"
    local_key_file="$ROOT/.lake/build/bin/audit_axioms.key"
    cache_dir="${AUDIT_AXIOMS_CACHE_DIR:-${XDG_CACHE_HOME:-$HOME/.cache}/lean-qbe}"
    cache_bin="$cache_dir/audit_axioms-${audit_key}"
    AUDIT_BIN=""
    if [ -x "$local_bin" ] && [ -f "$local_key_file" ] \
        && [ "$(cat "$local_key_file" 2>/dev/null || true)" = "$audit_key" ]; then
      AUDIT_BIN="$local_bin"
    elif [ -x "$cache_bin" ]; then
      AUDIT_BIN="$cache_bin"
    else
      if run_cgroup --mem "$ACTIVE_MEM_MAX" --unit-prefix leanqbe-audit \
          --timeout "$LEAN_TIMEOUT" --log "$TMP/audit_build.log" -- \
          env "LEAN_NUM_THREADS=$LAKE_JOBS" lake build --wfail audit_axioms; then
        AUDIT_BIN="$local_bin"
        printf '%s\n' "$audit_key" >"$local_key_file" 2>/dev/null || true
        if mkdir -p "$cache_dir" 2>/dev/null; then
          cp -f "$local_bin" "$cache_bin.tmp.$$" 2>/dev/null \
            && chmod +x "$cache_bin.tmp.$$" 2>/dev/null \
            && mv -f "$cache_bin.tmp.$$" "$cache_bin" 2>/dev/null \
            || rm -f "$cache_bin.tmp.$$" 2>/dev/null || true
        fi
      else
        cat "$TMP/audit_build.log" >&2
        err "failed to build audit_axioms executable"
      fi
    fi

    if [ -n "$AUDIT_BIN" ]; then
      if timeout "$LEAN_TIMEOUT" lake env "$AUDIT_BIN" --strict-std3 "$TMP/audit_manifest.txt" \
          >"$TMP/audit_axioms.out" 2>&1; then
        cat "$TMP/audit_axioms.out"
        got="$(sed -n 's/^audit_axioms: TOTAL \([0-9][0-9]*\) theorems verified.*/\1/p' \
          "$TMP/audit_axioms.out" | tail -n 1)"
        got="${got:-0}"
      else
        cat "$TMP/audit_axioms.out" >&2
        err "audit_axioms failed (disallowed axiom, unsafe decl, or missing theorem)"
      fi
    fi
  elif [ "$RESOLVED_SCOPE" = "rdeps" ]; then
    echo "   0 headline theorems match rdeps scope; passing cleanly"
  else
    err "no headline theorems selected for scope=$RESOLVED_SCOPE"
  fi
else
  err "no headline theorem to audit in scripts/headlines.d/"
fi
ax_lines="$(grep -c . "$TMP/axioms.txt" || true)"
ax_lines="${ax_lines:-0}"
echo "$ax_lines build-log axiom lines; $got/$want headline theorems verified (0 unsafe, <= std3)"
[ "$got" -eq "$want" ] || err "$got verified headline theorems for $want expected headline theorems"
while IFS= read -r line; do
  [ -n "$line" ] || continue
  case "$line" in
    *"does not depend on any axioms") continue ;;
    *"depends on axioms: ["*"]") ;;
    *) err "axiom report is not one complete line (Lean breaks a long report over lines), so its axioms cannot be read: $line"; continue ;;
  esac
  axs="$(sed -n 's/.*depends on axioms: \[\(.*\)\].*/\1/p' <<<"$line" | tr -d ' ' | tr ',' ' ')"
  for a in $axs; do
    case " $ALLOWED " in *" $a "*) ;; *) err "disallowed axiom $a: $line" ;; esac
  done
done <"$TMP/axioms.txt"

if [ "${CHECK_TIMES:-0}" = "1" ]; then
  echo "== 5. check times (CPU)"
  time_check() { # $1 = .lean file; appends "<CPU seconds> <exit code> <file>" to $TMP/times.txt
    local cpu rc
    cpu="$( { TIMEFORMAT='%U %S'; time timeout "$LEAN_TIMEOUT" lake env lean "$1" >/dev/null 2>&1; } 2>&1 )"
    rc=$?
    echo "$(awk '{print int($1 + $2 + 0.5)}' <<<"$cpu") $rc $1" >>"$TMP/times.txt"
  }
  : >"$TMP/timed.txt"
  cand_arches=()
  [ "$RESOLVED_SCOPE" != "arm64" ] && cand_arches+=(Amd64)
  [ "$RESOLVED_SCOPE" != "x64" ] && cand_arches+=(Arm64)
  for rel in \
      LeanQbe/T/Examples/Kissat/Proofs/Full.lean \
      LeanQbe/T/Examples/Kissat/Proofs/FullNv.lean \
      LeanQbe/T/Examples/Kissat/Build/Inl/Full.lean; do
    [ -f "$rel" ] && echo "$rel" >>"$TMP/timed.txt"
  done
  for arch in "${cand_arches[@]}"; do
    for mod in LratBytes KissatPlainMode \
        KissatFidelityParam BitblastFidelityParam; do
      [ -f "LeanQbe/T/$arch/$mod.lean" ] && echo "LeanQbe/T/$arch/$mod.lean" >>"$TMP/timed.txt"
    done
    [ -f "LeanQbe/T/Examples/Kissat/Build/$arch/Full.lean" ] \
      && echo "LeanQbe/T/Examples/Kissat/Build/$arch/Full.lean" >>"$TMP/timed.txt"
  done
  git ls-files 'LeanQbe/*Lemmas*.lean' 'LeanQbe/**/*Lemmas*.lean' | sort -u | xargs wc -l \
    | grep -v ' total$' | sort -rn | head -n 5 | awk '{print $2}' >>"$TMP/timed.txt"
  : >"$TMP/times.txt"
  times_jobs="${CHECK_TIMES_JOBS:-4}"
  while IFS= read -r f; do
    [ -f "$f" ] || continue
    leanqbe_throttle_jobs "$times_jobs"
    time_check "$f" &
  done <"$TMP/timed.txt"
  wait
  while read -r cpu rc f; do
    printf '%4d s  %s\n' "$cpu" "$f"
    [ "$rc" -eq 0 ] || err "$f failed to check (exit code $rc; 124 = timeout)"
  done <"$TMP/times.txt"
else
  echo "== 5. standalone timing skipped (set CHECK_TIMES=1 to run) =="
fi

if [ $fail -eq 0 ]; then echo "== check.sh: ALL PASSED"; else echo "== check.sh: FAILED"; fi
exit $fail
