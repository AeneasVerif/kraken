#!/usr/bin/env bash
# Non-blocking, singleton-locked main-HEAD cache warmer (P0-1).
#
# Builds default Lake targets in a dedicated detached worktree (NEVER `../main`)
# so the unified `LAKE_CACHE_DIR` stays warm for all worktrees. Loops if the
# target ref advances while a build is in flight.
#
# Usage:
#   scripts/warm_main_cache.sh [OPTIONS]
#
# Options:
#   --background, --detach   Launch detached in background and return immediately
#   --ref <git-ref>          Ref to warm (default: refs/heads/leanqbe/main, else main, else HEAD)
#   --worktree <dir>         Dedicated cache worktree path
#                            (default: ~/.cache/lean-qbe/warm-main-wt)
#   --lock <path>            Singleton flock path (default: /tmp/leanqbe_warm_main_cache.lock)
#   --log <path>             Log file for --background mode
#   -j, --jobs <N|auto>      LEAN_NUM_THREADS (default: auto)
#   -m, --mem <SIZE>         systemd MemoryMax (default: adaptive up to 64G)
#   -t, --timeout <SEC>      Per-iteration build timeout (default: 7200)
#   --targets <t1 t2 ...>    Space-separated Lake targets
#                            (default: LeanQbe LeanQbeAmd64 LeanQbeArm64 leanqbe leanqbe-arm64)
#   --once                   Warm once without looping if ref advances
#   --max-iters <N>          Max consecutive ref-advance iterations (default: 10)
#   --build-cmd <cmd>        Custom shell command overriding `lake build` (for testing)
#   --dry-run                Print resolved plan and exit 0 without mutating worktree or building
#   -h, --help               Show this help message and exit
set -euo pipefail

usage() {
  sed -n '2,26p' "${BASH_SOURCE[0]}"
}

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
# shellcheck source=scripts/common.sh
source "$ROOT/scripts/common.sh"

BACKGROUND=0
WARM_REF="${WARM_MAIN_CACHE_REF:-}"
WORKTREE="${WARM_MAIN_CACHE_WT:-${XDG_CACHE_HOME:-$HOME/.cache}/lean-qbe/warm-main-wt}"
LOCK_FILE="${WARM_MAIN_CACHE_LOCK:-/tmp/leanqbe_warm_main_cache.lock}"
LOG_FILE="${WARM_MAIN_CACHE_LOG:-/tmp/leanqbe_warm_main_cache.log}"
JOBS="${WARM_MAIN_CACHE_JOBS:-auto}"
MEM="${WARM_MAIN_CACHE_MEM:-}"
TIMEOUT="${WARM_MAIN_CACHE_TIMEOUT:-7200}"
TARGETS_STR="${WARM_MAIN_CACHE_TARGETS:-LeanQbe LeanQbeAmd64 LeanQbeArm64 leanqbe leanqbe-arm64}"
ONCE=0
MAX_ITERS=10
BUILD_CMD=""
DRY_RUN=0

RAW_ARGS=("$@")
while [ $# -gt 0 ]; do
  case "$1" in
    --background|--detach) BACKGROUND=1; shift ;;
    --ref)
      [ $# -ge 2 ] || { echo "warm_main_cache.sh: --ref requires an argument" >&2; exit 2; }
      WARM_REF="$2"; shift 2 ;;
    --worktree)
      [ $# -ge 2 ] || { echo "warm_main_cache.sh: --worktree requires an argument" >&2; exit 2; }
      WORKTREE="$2"; shift 2 ;;
    --lock)
      [ $# -ge 2 ] || { echo "warm_main_cache.sh: --lock requires an argument" >&2; exit 2; }
      LOCK_FILE="$2"; shift 2 ;;
    --log)
      [ $# -ge 2 ] || { echo "warm_main_cache.sh: --log requires an argument" >&2; exit 2; }
      LOG_FILE="$2"; shift 2 ;;
    -j|--jobs)
      [ $# -ge 2 ] || { echo "warm_main_cache.sh: $1 requires an argument" >&2; exit 2; }
      JOBS="$2"; shift 2 ;;
    -m|--mem)
      [ $# -ge 2 ] || { echo "warm_main_cache.sh: $1 requires an argument" >&2; exit 2; }
      MEM="$2"; shift 2 ;;
    -t|--timeout)
      [ $# -ge 2 ] || { echo "warm_main_cache.sh: $1 requires an argument" >&2; exit 2; }
      TIMEOUT="$2"; shift 2 ;;
    --targets)
      [ $# -ge 2 ] || { echo "warm_main_cache.sh: --targets requires an argument" >&2; exit 2; }
      TARGETS_STR="$2"; shift 2 ;;
    --once) ONCE=1; shift ;;
    --max-iters)
      [ $# -ge 2 ] || { echo "warm_main_cache.sh: --max-iters requires an argument" >&2; exit 2; }
      MAX_ITERS="$2"; shift 2 ;;
    --build-cmd)
      [ $# -ge 2 ] || { echo "warm_main_cache.sh: --build-cmd requires an argument" >&2; exit 2; }
      BUILD_CMD="$2"; shift 2 ;;
    --dry-run) DRY_RUN=1; shift ;;
    -h|--help) usage; exit 0 ;;
    *)
      echo "warm_main_cache.sh: unknown option: $1" >&2
      exit 2 ;;
  esac
done

resolve_warm_ref() {
  if [ -n "$WARM_REF" ]; then
    printf '%s\n' "$WARM_REF"
    return 0
  fi
  local cand
  for cand in refs/heads/leanqbe/main refs/heads/main HEAD; do
    if git -C "$ROOT" rev-parse --verify "${cand}^{commit}" >/dev/null 2>&1; then
      printf '%s\n' "$cand"
      return 0
    fi
  done
  printf 'HEAD\n'
}

WARM_REF="$(resolve_warm_ref)"
TARGET_SHA="$(git -C "$ROOT" rev-parse --verify "${WARM_REF}^{commit}" 2>/dev/null)" || {
  echo "warm_main_cache.sh: cannot resolve git ref '$WARM_REF' in $ROOT" >&2
  exit 1
}

leanqbe_export_lake_cache "$ROOT"

resolve_jobs_and_mem() {
  local eff_jobs="$JOBS"
  local eff_mem="$MEM"
  if [ "$eff_jobs" = "auto" ]; then
    eff_jobs="$(leanqbe_adaptive_jobs 16)"
  fi
  if [ -z "$eff_mem" ]; then
    eff_mem="$(leanqbe_adaptive_mem_gib "$eff_jobs" 48 64)G"
  fi
  printf '%s %s\n' "$eff_jobs" "$eff_mem"
}

if [ "$DRY_RUN" -eq 1 ]; then
  read -r EFF_JOBS EFF_MEM <<<"$(resolve_jobs_and_mem)"
  echo "warm_main_cache [dry-run]: ref=$WARM_REF sha=$TARGET_SHA worktree=$WORKTREE lock=$LOCK_FILE jobs=$EFF_JOBS mem=$EFF_MEM cache=$LAKE_CACHE_DIR targets=($TARGETS_STR)"
  exit 0
fi

if [ "$BACKGROUND" -eq 1 ]; then
  # Fast non-blocking check: if already locked, another warmer is running and will pick up HEAD.
  mkdir -p "$(dirname "$LOCK_FILE")" "$(dirname "$LOG_FILE")" 2>/dev/null || true
  if command -v flock >/dev/null 2>&1; then
    exec 8>>"$LOCK_FILE"
    if ! flock -n 8; then
      exec 8>&-
      echo "warm_main_cache: already running (lock=$LOCK_FILE); exiting cleanly"
      exit 0
    fi
    exec 8>&-
  fi
  # Rebuild argv without --background/--detach.
  fwd_args=()
  for a in "${RAW_ARGS[@]}"; do
    case "$a" in
      --background|--detach) ;;
      *) fwd_args+=("$a") ;;
    esac
  done
  nohup bash "${BASH_SOURCE[0]}" "${fwd_args[@]}" </dev/null >>"$LOG_FILE" 2>&1 &
  bg_pid=$!
  disown "$bg_pid" 2>/dev/null || true
  echo "warm_main_cache: started detached (pid=$bg_pid, ref=$WARM_REF, sha=${TARGET_SHA:0:9}, log=$LOG_FILE)"
  exit 0
fi

mkdir -p "$(dirname "$LOCK_FILE")" 2>/dev/null || true
if command -v flock >/dev/null 2>&1; then
  exec 8>>"$LOCK_FILE"
  if ! flock -n 8; then
    exec 8>&-
    echo "warm_main_cache: another instance holds $LOCK_FILE; skipping"
    exit 0
  fi
fi

leanqbe_register_traps

ensure_cache_worktree() {
  local sha="$1"
  if [ ! -e "$WORKTREE/.git" ]; then
    mkdir -p "$(dirname "$WORKTREE")"
    git -C "$ROOT" worktree add --detach "$WORKTREE" "$sha" >/dev/null
    return 0
  fi
  git -C "$WORKTREE" merge --abort >/dev/null 2>&1 || true
  git -C "$WORKTREE" reset --hard >/dev/null
  git -C "$WORKTREE" clean -fd -e .lake >/dev/null
  git -C "$WORKTREE" checkout --detach "$sha" >/dev/null
}

prune_cache_worktree() {
  local wt="$1"
  [ -e "$wt/.git" ] && [ -d "$wt/.lake/build" ] || return 0
  local pruner="$wt/scripts/prune_lake_stale.py"
  if [ ! -f "$pruner" ]; then
    pruner="$ROOT/scripts/prune_lake_stale.py"
  fi
  [ -f "$pruner" ] || return 0
  echo "warm_main_cache: pruning stale .lake/build artifacts in $wt"
  timeout 120 python3 -B "$pruner" --root "$wt" --apply || {
    echo "warm_main_cache: prune_lake_stale.py failed in $wt (rc=$?)" >&2
    exit 1
  }
}

read -ra TARGETS <<<"$TARGETS_STR"
LAST_SHA_FILE="$WORKTREE/.lake/warm_main_last_sha"
iter=0
while [ "$iter" -lt "$MAX_ITERS" ]; do
  iter=$((iter + 1))
  cur_sha="$(git -C "$ROOT" rev-parse --verify "${WARM_REF}^{commit}" 2>/dev/null)" || {
    echo "warm_main_cache: failed to resolve $WARM_REF" >&2
    exit 1
  }
  if [ -f "$LAST_SHA_FILE" ] && [ "$(cat "$LAST_SHA_FILE" 2>/dev/null || true)" = "$cur_sha" ]; then
    prune_cache_worktree "$WORKTREE"
    echo "warm_main_cache: already warm at ${cur_sha:0:9} ($WARM_REF)"
    break
  fi

  ensure_cache_worktree "$cur_sha"
  prune_cache_worktree "$WORKTREE"
  leanqbe_export_lake_cache "$WORKTREE"
  read -r EFF_JOBS EFF_MEM <<<"$(resolve_jobs_and_mem)"
  echo "warm_main_cache: iter=$iter warming ${cur_sha:0:9} ($WARM_REF) in $WORKTREE (jobs=$EFF_JOBS, mem=$EFF_MEM, cache=$LAKE_CACHE_DIR)"

  rc=0
  if [ -n "$BUILD_CMD" ]; then
    (
      cd "$WORKTREE"
      WARM_SHA="$cur_sha" LEAN_NUM_THREADS="$EFF_JOBS" LAKE_CACHE_DIR="$LAKE_CACHE_DIR" \
        bash -c "$BUILD_CMD"
    ) 8>&- || rc=$?
  else
    leanqbe_configure_build_slice leanqbe-builds.slice
    (
      cd "$WORKTREE"
      run_cgroup --mem "$EFF_MEM" --unit-prefix leanqbe-warm --timeout "$TIMEOUT" -- \
        env \
        "LAKE_ARTIFACT_CACHE=$LAKE_ARTIFACT_CACHE" \
        "LAKE_RESTORE_ARTIFACTS=$LAKE_RESTORE_ARTIFACTS" \
        "LAKE_CACHE_DIR=$LAKE_CACHE_DIR" \
        "LEAN_NUM_THREADS=$EFF_JOBS" \
        lake build --wfail "${TARGETS[@]}"
    ) 8>&- || rc=$?
  fi

  if [ "$rc" -ne 0 ]; then
    echo "warm_main_cache: build failed at ${cur_sha:0:9} (rc=$rc)" >&2
    exit "$rc"
  fi

  mkdir -p "$(dirname "$LAST_SHA_FILE")"
  printf '%s\n' "$cur_sha" >"$LAST_SHA_FILE"

  if [ "$ONCE" -eq 1 ]; then
    break
  fi
  next_sha="$(git -C "$ROOT" rev-parse --verify "${WARM_REF}^{commit}" 2>/dev/null || true)"
  if [ -z "$next_sha" ] || [ "$next_sha" = "$cur_sha" ]; then
    break
  fi
  echo "warm_main_cache: $WARM_REF advanced ${cur_sha:0:9} -> ${next_sha:0:9}; looping"
done

exec 8>&- 2>/dev/null || true
exit 0
