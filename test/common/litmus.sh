#!/usr/bin/env bash
# Shared litmus test runner sourced by test/run.sh (x64) and test/arm64/run.sh (AArch64).
# Expected variables from caller:
#   ROOT                 repository root
#   LITMUS_PREFIX        mktemp directory prefix (e.g. leanqbe-test, leanqbe-arm64)
#   LITMUS_TARGET        lake build target (e.g. leanqbe, leanqbe-arm64)
#   LITMUS_BIN           compiler binary path (relative to $ROOT)
#   LITMUS_CC            C compiler / cross-compiler
#   LITMUS_RUN           optional emulator command (empty for native x64)
#   LITMUS_LABEL         label for LeanQbe output lines (e.g. leanqbe, arm64)
#   LITMUS_QBE_LABEL     label for stock QBE output lines (e.g. "stock qbe", "stock qbe arm64")
#   LITMUS_QBE_ARGS      optional array of extra flags for stock QBE (e.g. (-t arm64))
#   LITMUS_LINK_TIMEOUT  optional link timeout in seconds (default: 60)
#   LITMUS_FILTER_SFRAME set to 1 to suppress harmless cross-ld SFrame warnings
# Optional environment variables:
#   OUT, SKIP_BUILD, NOQBE, QBE, QBE_SRC, TEST_JOBS

litmus_run_suite() {
  cd "$ROOT"
  OUT_USER="${OUT+set}"
  OUT="${OUT:-$(mktemp -d "${TMPDIR:-/tmp}/${LITMUS_PREFIX}.XXXXXX")}"
  cleanup() { if [ -z "$OUT_USER" ]; then rm -rf "$OUT"; fi; }
  trap cleanup EXIT

  if [ "${SKIP_BUILD:-0}" != "1" ]; then
    if ! timeout 1800 lake build "$LITMUS_TARGET" >"$OUT/build.log" 2>&1; then
      tail -20 "$OUT/build.log"
      return 1
    fi
  fi
  if [ -z "${NOQBE:-}" ] && [ -z "${QBE:-}" ]; then
    if ! QBE="$("$ROOT/scripts/ensure_qbe.sh")"; then
      echo "FAIL: could not locate or build stock QBE (set QBE, QBE_SRC, or NOQBE=1)" >&2
      return 1
    fi
  fi

  local link_timeout="${LITMUS_LINK_TIMEOUT:-60}"
  local filter_sframe="${LITMUS_FILTER_SFRAME:-0}"
  local run_cmd=()
  if [ -n "${LITMUS_RUN:-}" ]; then
    read -r -a run_cmd <<<"$LITMUS_RUN"
  fi

  link_logged() {
    local out_bin="$1" src_c="$2" src_s="$3" log="$4"
    rm -f "$out_bin"
    if [ "$filter_sframe" = "1" ]; then
      timeout "$link_timeout" "$LITMUS_CC" -O1 -o "$out_bin" "$src_c" "$src_s" 2>&1 \
        | { grep -v -e 'SFrame' || true; } >>"$log"
    else
      timeout "$link_timeout" "$LITMUS_CC" -O1 -o "$out_bin" "$src_c" "$src_s" >>"$log" 2>&1
    fi
    [ -x "$out_bin" ]
  }

  run_harness() {
    local h="$1" name log rc=0
    name="$(basename "$h" _main.c)"
    log="$OUT/$name.log"
    : >"$log"
    if timeout 60 "$LITMUS_BIN" "$name" >"$OUT/$name.s" &&
       link_logged "$OUT/$name" "$h" "$OUT/$name.s" "$log"; then
      if timeout 60 ${run_cmd[@]+"${run_cmd[@]}"} "$OUT/$name" >"$OUT/$name.out" 2>&1; then
        echo "PASS $name ($LITMUS_LABEL)" >>"$log"
      else
        echo "FAIL $name ($LITMUS_LABEL): run" >>"$log"
        cat "$OUT/$name.out" >>"$log"
        rc=1
      fi
    else
      echo "FAIL $name ($LITMUS_LABEL): emit, assemble or link" >>"$log"
      rc=1
    fi
    if [ -z "${NOQBE:-}" ]; then
      if timeout 60 "$LITMUS_BIN" --il "$name" >"$OUT/$name.ssa" &&
         timeout 60 "$QBE" ${LITMUS_QBE_ARGS[@]+"${LITMUS_QBE_ARGS[@]}"} \
           -o "$OUT/$name.qbe.s" "$OUT/$name.ssa" &&
         link_logged "$OUT/$name.qbe" "$h" "$OUT/$name.qbe.s" "$log"; then
        if timeout 60 ${run_cmd[@]+"${run_cmd[@]}"} "$OUT/$name.qbe" >"$OUT/$name.qbe.out" 2>&1; then
          echo "PASS $name ($LITMUS_QBE_LABEL)" >>"$log"
        else
          echo "FAIL $name ($LITMUS_QBE_LABEL): run" >>"$log"
          cat "$OUT/$name.qbe.out" >>"$log"
          rc=1
        fi
      else
        echo "FAIL $name ($LITMUS_QBE_LABEL): print, qbe or link" >>"$log"
        rc=1
      fi
    fi
    return "$rc"
  }

  local max_jobs="${TEST_JOBS:-8}"
  local fail=0 running=0
  local logs=()
  local h name
  for h in test/*_main.c; do
    [ -f "$h" ] || continue
    while [ "$running" -ge "$max_jobs" ]; do
      wait -n || fail=1
      running=$((running - 1))
    done
    name="$(basename "$h" _main.c)"
    logs+=("$OUT/$name.log")
    run_harness "$h" &
    running=$((running + 1))
  done
  while [ "$running" -gt 0 ]; do
    wait -n || fail=1
    running=$((running - 1))
  done
  local log
  for log in "${logs[@]}"; do
    cat "$log"
  done
  if [ -n "$OUT_USER" ]; then
    echo "outputs in $OUT"
  fi
  return "$fail"
}
