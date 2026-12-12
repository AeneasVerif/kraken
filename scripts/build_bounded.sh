#!/usr/bin/env bash
# Resource-bounded Lake build runner with slice, memory, timeout, and thread caps.
#
# Usage:
#   scripts/build_bounded.sh [-j <jobs>] [-m <mem_max>] [-t <timeout_sec>]
#                            [--threads <N>] [--allow-broad] [--no-wfail]
#                            [--dry-run] [--] [<lake build targets...>]
#
# Defaults:
#   -j auto           Adaptive Lake concurrency from idle cores & MemAvailable (>=32G free);
#                     explicit `-j N` is always respected
#   -m 18G            systemd MemoryMax bound (scales up to 64G when -j auto and -m unset)
#   -t 600            Execution timeout in seconds
#   --threads <N>     Alias for -j / --jobs (LEAN_NUM_THREADS)
#   --wfail           Fail on warnings (lake build --wfail ON by default)
#
# Broad Target Guard:
#   Unless --allow-broad is passed, bare umbrella targets (LeanQbe, LeanQbeAmd64,
#   LeanQbeArm64, LeanQbeTest, LeanQbeBootstrap0*) or target lists
#   lacking a concrete target are rejected to prevent accidental heavy builds.
#
set -euo pipefail

usage() {
  cat <<'EOF'
Usage: scripts/build_bounded.sh [OPTIONS] [--] [<lake build targets...>]

Options:
  -j, --jobs <N|auto>  Lake build concurrency / thread cap (LEAN_NUM_THREADS, default: auto)
  --threads <N|auto>   Alias for -j / --jobs (LEAN_NUM_THREADS)
  -m, --mem <SIZE>     systemd MemoryMax bound (default: 18G; scales with -j auto when unset)
  -t, --timeout <SEC>  Timeout in seconds (default: 600)
  --allow-broad        Allow umbrella targets (LeanQbe, LeanQbeAmd64, LeanQbeArm64,
                       LeanQbeTest, LeanQbeBootstrap0*) or empty targets
  --allow-beam         Allow running even when a lean-beam daemon is active on this worktree
  --stop-beam          Auto-stop any active lean-beam daemon on this worktree before building
  --no-wfail           Do not pass --wfail to lake build
  --wfail              Pass --wfail to lake build (default: enabled)
  --dry-run            Print the exact command and exit 0 without executing
  -h, --help           Show this help message and exit
EOF
}

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT"

JOBS="auto"
USER_JOBS=0
MEM="18G"
USER_MEM=0
TIMEOUT="600"
ALLOW_BROAD=0
ALLOW_BEAM=0
STOP_BEAM=0
WFAIL=1
DRY_RUN=0
TARGETS=()

while [ $# -gt 0 ]; do
  case "$1" in
    -j)
      [ $# -ge 2 ] && [ -n "$2" ] || { echo "build_bounded.sh: error: -j requires a non-empty argument" >&2; exit 2; }
      JOBS="$2"; USER_JOBS=1; shift 2 ;;
    -j*)
      val="${1#-j}"
      [ -n "$val" ] || { echo "build_bounded.sh: error: -j requires a non-empty argument" >&2; exit 2; }
      JOBS="$val"; USER_JOBS=1; shift ;;
    --jobs)
      [ $# -ge 2 ] && [ -n "$2" ] || { echo "build_bounded.sh: error: --jobs requires a non-empty argument" >&2; exit 2; }
      JOBS="$2"; USER_JOBS=1; shift 2 ;;
    --jobs=*)
      val="${1#--jobs=}"
      [ -n "$val" ] || { echo "build_bounded.sh: error: --jobs requires a non-empty argument" >&2; exit 2; }
      JOBS="$val"; USER_JOBS=1; shift ;;
    --threads)
      [ $# -ge 2 ] && [ -n "$2" ] || { echo "build_bounded.sh: error: --threads requires a non-empty argument" >&2; exit 2; }
      JOBS="$2"; USER_JOBS=1; shift 2 ;;
    --threads=*)
      val="${1#--threads=}"
      [ -n "$val" ] || { echo "build_bounded.sh: error: --threads requires a non-empty argument" >&2; exit 2; }
      JOBS="$val"; USER_JOBS=1; shift ;;
    -m)
      [ $# -ge 2 ] && [ -n "$2" ] || { echo "build_bounded.sh: error: -m requires a non-empty argument" >&2; exit 2; }
      MEM="$2"; USER_MEM=1; shift 2 ;;
    -m*)
      val="${1#-m}"
      [ -n "$val" ] || { echo "build_bounded.sh: error: -m requires a non-empty argument" >&2; exit 2; }
      MEM="$val"; USER_MEM=1; shift ;;
    --mem)
      [ $# -ge 2 ] && [ -n "$2" ] || { echo "build_bounded.sh: error: --mem requires a non-empty argument" >&2; exit 2; }
      MEM="$2"; USER_MEM=1; shift 2 ;;
    --mem=*)
      val="${1#--mem=}"
      [ -n "$val" ] || { echo "build_bounded.sh: error: --mem requires a non-empty argument" >&2; exit 2; }
      MEM="$val"; USER_MEM=1; shift ;;
    -t)
      [ $# -ge 2 ] && [ -n "$2" ] || { echo "build_bounded.sh: error: -t requires a non-empty argument" >&2; exit 2; }
      TIMEOUT="$2"; shift 2 ;;
    -t*)
      val="${1#-t}"
      [ -n "$val" ] || { echo "build_bounded.sh: error: -t requires a non-empty argument" >&2; exit 2; }
      TIMEOUT="$val"; shift ;;
    --timeout)
      [ $# -ge 2 ] && [ -n "$2" ] || { echo "build_bounded.sh: error: --timeout requires a non-empty argument" >&2; exit 2; }
      TIMEOUT="$2"; shift 2 ;;
    --timeout=*)
      val="${1#--timeout=}"
      [ -n "$val" ] || { echo "build_bounded.sh: error: --timeout requires a non-empty argument" >&2; exit 2; }
      TIMEOUT="$val"; shift ;;
    --allow-broad)
      ALLOW_BROAD=1; shift ;;
    --allow-beam)
      ALLOW_BEAM=1; shift ;;
    --stop-beam)
      STOP_BEAM=1; shift ;;
    --wfail)
      WFAIL=1; shift ;;
    --no-wfail)
      WFAIL=0; shift ;;
    --dry-run)
      DRY_RUN=1; shift ;;
    -h|--help)
      usage
      exit 0 ;;
    --)
      shift
      TARGETS+=("$@")
      break ;;
    -*)
      echo "build_bounded.sh: error: unknown option '$1'" >&2
      usage >&2
      exit 2 ;;
    *)
      TARGETS+=("$1")
      shift ;;
  esac
done

if [ "$ALLOW_BROAD" -eq 0 ]; then
  has_non_option=0
  for tgt in "${TARGETS[@]}"; do
    case "$tgt" in
      -*) ;;
      *) has_non_option=1 ;;
    esac
  done
  if [ "$has_non_option" -eq 0 ]; then
    echo "build_bounded.sh: error: no build targets specified. Bare builds default to all umbrella targets (including heavy Kissat builds). Specify explicit fine-grained targets (e.g. LeanQbeCore, LeanQbeAmd64Core, LeanQbeTest.T.Smoke) or pass --allow-broad to override." >&2
    exit 2
  fi
  for tgt in "${TARGETS[@]}"; do
    case "$tgt" in
      -*) continue ;;
    esac
    norm="$tgt"
    norm="${norm#@/}"
    norm="${norm#@}"
    norm="${norm#+}"
    norm="${norm%%:*}"
    case "$norm" in
      LeanQbe|LeanQbeAmd64|LeanQbeArm64|LeanQbeTest|LeanQbeBootstrap0*)
        echo "build_bounded.sh: error: broad umbrella target '$tgt' rejected. Use fine-grained targets (e.g. LeanQbeCore, LeanQbeAmd64Core, LeanQbeArm64Core, LeanQbeCompileGuards, or a specific module) or pass --allow-broad to override." >&2
        exit 2
        ;;
    esac
  done
fi

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
# shellcheck source=scripts/common.sh
source "$ROOT/scripts/common.sh"
leanqbe_export_lake_cache "$ROOT"

if [ "$JOBS" != "auto" ] && ! [[ "$JOBS" =~ ^[1-9][0-9]*$ ]]; then
  echo "build_bounded.sh: error: -j/--jobs must be a positive integer or 'auto', got '$JOBS'" >&2
  exit 2
fi

if [ "$JOBS" = "auto" ]; then
  mem_cap_gib=0
  if [ "$USER_MEM" -eq 1 ] && [[ "$MEM" =~ ^([0-9]+)[Gg]$ ]]; then
    mem_cap_gib="${BASH_REMATCH[1]}"
  fi
  JOBS="$(leanqbe_adaptive_jobs 16 "$mem_cap_gib")"
  if [ "$USER_MEM" -eq 0 ]; then
    MEM="$(leanqbe_adaptive_mem_gib "$JOBS" 18 64)G"
  fi
fi

WFAIL_ARGS=()
if [ "$WFAIL" -eq 1 ]; then
  WFAIL_ARGS=(--wfail)
fi

UNIT="leanqbe-build-$$-$(date +%s).scope"
cgroup_cmd=()
build_cgroup_cmd cgroup_cmd "$MEM" "$UNIT" leanqbe-builds.slice -- \
  env \
  LAKE_ARTIFACT_CACHE=true \
  LAKE_RESTORE_ARTIFACTS=true \
  "LEAN_NUM_THREADS=$JOBS" \
  lake \
  build \
  "${WFAIL_ARGS[@]}" \
  "${TARGETS[@]}"

cmd=(timeout "$TIMEOUT" "${cgroup_cmd[@]}")

if [ "$DRY_RUN" -eq 1 ]; then
  printf '%q' "${cmd[0]}"
  for ((i = 1; i < ${#cmd[@]}; i++)); do
    printf ' %q' "${cmd[i]}"
  done
  printf '\n'
  exit 0
fi

if [ "$ALLOW_BEAM" -eq 0 ] && [ "${LEANQBE_ALLOW_BEAM:-0}" != "1" ]; then
  root_phys="$(cd "$ROOT" && pwd -P)"
  beam_hash="$(printf '%s' "$root_phys" | sha256sum | cut -c1-16)"
  beam_unit="lean-beam-${beam_hash}.service"
  beam_sess="/tmp/lean-beam-${USER:-$(id -un)}/${beam_hash}"
  beam_active=0
  if command -v systemctl >/dev/null 2>&1 && systemctl --user is-active --quiet "$beam_unit" 2>/dev/null; then
    beam_active=1
  elif [ -d "$beam_sess" ] && { pgrep -f "$beam_sess" >/dev/null 2>&1 \
      || [[ "$(timeout 5 bash "$ROOT/scripts/beam_bounded.sh" status </dev/null 2>/dev/null || true)" == *'"state":"running"'* ]]; }; then
    beam_active=1
  fi
  if [ "$beam_active" -eq 1 ]; then
    if [ "$STOP_BEAM" -eq 1 ] || [ "${LEANQBE_AUTO_STOP_BEAM:-0}" = "1" ]; then
      bash "$ROOT/scripts/beam_bounded.sh" stop >/dev/null 2>&1 || true
    else
      open_out="$(timeout 5 bash "$ROOT/scripts/beam_bounded.sh" open-files </dev/null 2>/dev/null || echo "unknown")"
      if [[ "$open_out" == *'"files":[]'* ]] || [[ "$open_out" == "[]" ]]; then
        echo "build_bounded.sh: auto-stopping idle lean-beam daemon ($beam_unit) with 0 open files" >&2
        bash "$ROOT/scripts/beam_bounded.sh" stop >/dev/null 2>&1 || true
      else
        echo "build_bounded.sh: error: active lean-beam daemon detected ($beam_unit). Run 'scripts/beam_bounded.sh stop' first, or pass --stop-beam / --allow-beam." >&2
        exit 2
      fi
    fi
  fi
fi

leanqbe_configure_build_slice leanqbe-builds.slice
leanqbe_maybe_singleflight "$ROOT" "$JOBS" "$MEM" "$TIMEOUT" "$WFAIL" -- "${TARGETS[@]}"

if [ "${cgroup_cmd[0]}" = "systemd-run" ]; then
  _LEANQBE_SCOPE_UNIT="$UNIT"
  leanqbe_register_traps
  rc=0
  "${cmd[@]}" &
  _LEANQBE_BUILD_PID=$!
  wait "$_LEANQBE_BUILD_PID" || rc=$?
  _LEANQBE_BUILD_PID=""
  exit "$rc"
fi

exec "${cmd[@]}"
