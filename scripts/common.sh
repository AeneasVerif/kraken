#!/usr/bin/env bash
# Shared shell helpers for LeanQbe gate, build, and CI scripts.

_LEANQBE_SCOPE_UNIT=""
_LEANQBE_BUILD_PID=""
_LEANQBE_LOCK_FD=""
_LEANQBE_CLEANUP_PATHS=()
_LEANQBE_SLICE_CONFIGURED=""

leanqbe_resolve_toolchain_dir() {
  local root="${1:-}"
  if [ -z "$root" ]; then
    root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
  fi
  local elan_home="${ELAN_HOME:-${HOME}/.elan}"
  local tc_file="${root}/lean-toolchain"
  if [ -f "$tc_file" ]; then
    local tc=""
    tc="$(awk 'NF {gsub(/^[ \t]+|[ \t]+$/, ""); print; exit}' "$tc_file")"
    if [ -n "$tc" ]; then
      local tc_dir="${tc//\//--}"
      tc_dir="${tc_dir//:/---}"
      local -a cands=("$tc_dir")
      # Elan maps `org/repo:nightly-YYYY-MM-DD` -> `org--repo-nightly---nightly-YYYY-MM-DD`.
      if [[ "$tc" == *":nightly-"* ]]; then
        local lhs="${tc%%:*}" rhs="${tc#*:}"
        if [[ "$lhs" != *"-nightly" ]]; then
          local alt="${lhs}-nightly:${rhs}"
          alt="${alt//\//--}"
          alt="${alt//:/---}"
          cands+=("$alt")
        fi
      fi
      local cand
      for cand in "${cands[@]}"; do
        if [ -d "${elan_home}/toolchains/${cand}/lake/cache" ]; then
          printf '%s\n' "${elan_home}/toolchains/${cand}"
          return 0
        fi
      done
      for cand in "${cands[@]}"; do
        if [ -d "${elan_home}/toolchains/${cand}" ]; then
          printf '%s\n' "${elan_home}/toolchains/${cand}"
          return 0
        fi
      done
    fi
  fi
  if [ "${LEANQBE_NO_LEAN_PROBE:-0}" != "1" ] && command -v lean >/dev/null 2>&1; then
    local prefix=""
    prefix="$(lean --print-prefix 2>/dev/null || true)"
    if [ -n "$prefix" ] && [ -d "$prefix" ]; then
      printf '%s\n' "$prefix"
      return 0
    fi
  fi
  return 1
}

leanqbe_resolve_lake_cache_dir() {
  local root="${1:-}"
  if [ -n "${LAKE_CACHE_DIR:-}" ]; then
    printf '%s\n' "$LAKE_CACHE_DIR"
    return 0
  fi
  local tc_root=""
  if tc_root="$(leanqbe_resolve_toolchain_dir "$root")" && [ -n "$tc_root" ]; then
    if [ -d "${tc_root}/lake/cache" ] || [[ "$tc_root" == *"/toolchains/"* ]]; then
      printf '%s\n' "${tc_root}/lake/cache"
      return 0
    fi
  fi
  local xdg="${XDG_CACHE_HOME:-${HOME}/.cache}"
  printf '%s\n' "${xdg}/lake"
}

leanqbe_export_lake_cache() {
  local root="${1:-}"
  export LAKE_ARTIFACT_CACHE="${LAKE_ARTIFACT_CACHE:-true}"
  export LAKE_RESTORE_ARTIFACTS="${LAKE_RESTORE_ARTIFACTS:-true}"
  # Guard against empty LAKE_CACHE_DIR="" (which Lake treats as disabling the cache).
  if [ -z "${LAKE_CACHE_DIR:-}" ]; then
    local resolved=""
    resolved="$(leanqbe_resolve_lake_cache_dir "$root")"
    if [ -n "$resolved" ]; then
      export LAKE_CACHE_DIR="$resolved"
    else
      unset LAKE_CACHE_DIR
    fi
  fi
}

leanqbe_resolve_clang() {
  local root="${1:-}"
  if [ -z "$root" ]; then
    root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
  fi
  if [ -n "${CLANG:-}" ]; then
    if [ -f "$CLANG" ] && [ -x "$CLANG" ]; then
      printf '%s\n' "$CLANG"
      return 0
    fi
    local env_clang=""
    env_clang="$(command -v "$CLANG" 2>/dev/null || true)"
    if [ -n "$env_clang" ] && [ -f "$env_clang" ] && [ -x "$env_clang" ]; then
      printf '%s\n' "$env_clang"
      return 0
    fi
  fi
  local path_clang=""
  path_clang="$(command -v clang 2>/dev/null || true)"
  if [ -n "$path_clang" ] && [ -f "$path_clang" ] && [ -x "$path_clang" ]; then
    printf '%s\n' "$path_clang"
    return 0
  fi
  local tc=""
  tc="$(leanqbe_resolve_toolchain_dir "$root" 2>/dev/null || true)"
  if [ -n "$tc" ] && [ -f "${tc}/bin/clang" ] && [ -x "${tc}/bin/clang" ]; then
    printf '%s\n' "${tc}/bin/clang"
    return 0
  fi
  echo "leanqbe_resolve_clang: no clang found (checked CLANG, PATH, and elan toolchain)" >&2
  return 1
}

leanqbe_clang_extra_flags() {
  local clang_bin="${1:-}"
  local root="${2:-}"
  [ -n "$clang_bin" ] || return 0
  if [ -z "$root" ]; then
    root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
  fi
  local resolved_bin="$clang_bin"
  if [[ "$resolved_bin" != */* ]]; then
    resolved_bin="$(command -v "$resolved_bin" 2>/dev/null || printf '%s' "$resolved_bin")"
  fi
  if command -v readlink >/dev/null 2>&1 && [ -e "$resolved_bin" ]; then
    resolved_bin="$(readlink -f "$resolved_bin" 2>/dev/null || printf '%s' "$resolved_bin")"
  fi
  local bin_dir=""
  bin_dir="$(cd "$(dirname "$resolved_bin")" 2>/dev/null && pwd -P || true)"
  local tc=""
  tc="$(leanqbe_resolve_toolchain_dir "$root" 2>/dev/null || true)"
  if [ -n "$tc" ]; then
    local tc_real=""
    tc_real="$(cd "$tc" 2>/dev/null && pwd -P || printf '%s' "$tc")"
    if [ "$bin_dir" = "${tc_real}/bin" ] && [ -d "${tc}/include/clang" ]; then
      printf '%s\n' "-isystem" "${tc}/include/clang"
      return 0
    fi
  fi
  local cand_tc="${bin_dir%/bin}"
  if [ "$cand_tc" != "$bin_dir" ] && [[ "$cand_tc" == *"/toolchains/"* ]] && [ -d "${cand_tc}/include/clang" ]; then
    printf '%s\n' "-isystem" "${cand_tc}/include/clang"
  fi
}

leanqbe_clangxx_extra_flags() {
  local cxx_bin="${1:-clang++}"
  command -v "$cxx_bin" >/dev/null 2>&1 || return 0
  printf '%s\n' "-Wno-unknown-warning-option" "-Wno-gcc-install-dir-libstdcxx"
  if printf '#include <array>\nint main(){return 0;}\n' \
      | "$cxx_bin" -std=c++20 -x c++ - -fsyntax-only >/dev/null 2>&1; then
    return 0
  fi
  local triple="" gcc_dir="" ver=""
  for triple in x86_64-linux-gnu aarch64-linux-gnu; do
    [ -d "/usr/lib/gcc/$triple" ] || continue
    for gcc_dir in $(ls -d "/usr/lib/gcc/$triple"/* 2>/dev/null | sort -Vr); do
      ver="$(basename "$gcc_dir")"
      if [ -d "/usr/include/c++/$ver" ] && \
          printf '#include <array>\nint main(){return 0;}\n' \
            | "$cxx_bin" --gcc-install-dir="$gcc_dir" -std=c++20 -x c++ - -fsyntax-only >/dev/null 2>&1; then
        printf '%s\n' "--gcc-install-dir=$gcc_dir"
        return 0
      fi
    done
  done
}

leanqbe_clang_extra_flags_array() {
  local arr_name="${1:-}"
  local clang_bin="${2:-}"
  local root="${3:-}"
  [[ "$arr_name" =~ ^[A-Za-z_][A-Za-z0-9_]*$ ]] || {
    echo "leanqbe_clang_extra_flags_array: invalid array name '$arr_name'" >&2
    return 2
  }
  eval "${arr_name}=()"
  local _flag=""
  while IFS= read -r _flag; do
    [ -n "$_flag" ] && eval "${arr_name}+=(\"\$_flag\")"
  done < <(leanqbe_clang_extra_flags "$clang_bin" "$root")
}

leanqbe_write_clang_wrapper() {
  local wrapper_path="${1:?leanqbe_write_clang_wrapper: missing wrapper_path}"
  local clang_bin="${2:?leanqbe_write_clang_wrapper: missing clang_bin}"
  shift 2
  mkdir -p "$(dirname "$wrapper_path")"
  {
    printf '#!/usr/bin/env bash\nexec %q' "$clang_bin"
    local _arg=""
    for _arg in "$@"; do
      printf ' %q' "$_arg"
    done
    printf ' "$@"\n'
  } > "$wrapper_path"
  chmod +x "$wrapper_path"
}

leanqbe_resolve_cc_cmd() {
  local arr_name="${1:-}"
  local root="${2:-}"
  local mode="${3:-}"
  [[ "$arr_name" =~ ^[A-Za-z_][A-Za-z0-9_]*$ ]] || {
    echo "leanqbe_resolve_cc_cmd: invalid array name '$arr_name'" >&2
    return 2
  }
  local _cc_bin="${CC:-}"
  if [ -z "$_cc_bin" ]; then
    if ! _cc_bin="$(leanqbe_resolve_clang "$root" 2>/dev/null)"; then
      if [ "$mode" = "--fallback-cc" ]; then
        _cc_bin="$(command -v gcc || command -v cc || true)"
      fi
    fi
  fi
  if [ -z "$_cc_bin" ]; then
    echo "leanqbe_resolve_cc_cmd: no C compiler found (checked CC, CLANG, PATH, elan toolchain)" >&2
    return 1
  fi
  local -a _cc_extra=()
  leanqbe_clang_extra_flags_array _cc_extra "$_cc_bin" "$root"
  eval "${arr_name}=(\"\$_cc_bin\")"
  local _flag=""
  for _flag in "${_cc_extra[@]+"${_cc_extra[@]}"}"; do
    eval "${arr_name}+=(\"\$_flag\")"
  done
}

leanqbe_export_cc_with_wrapper() {
  local wrapper_dir="${1:?leanqbe_export_cc_with_wrapper: missing wrapper_dir}"
  local root="${2:-}"
  local -a _cc_cmd=()
  leanqbe_resolve_cc_cmd _cc_cmd "$root" || return 1
  if [ "${#_cc_cmd[@]}" -gt 1 ]; then
    local _wrapper="${wrapper_dir%/}/clang"
    leanqbe_write_clang_wrapper "$_wrapper" "${_cc_cmd[@]}"
    CC="$_wrapper"
  else
    CC="${_cc_cmd[0]}"
  fi
  export CC
}

leanqbe_mem_total_mib() {
  if [ -n "${LEANQBE_TEST_MEM_TOTAL_MIB:-}" ]; then
    printf '%s\n' "$LEANQBE_TEST_MEM_TOTAL_MIB"
    return 0
  fi
  if [ -r /proc/meminfo ]; then
    awk '/^MemTotal:/ {printf "%d\n", int($2 / 1024); found=1; exit} END {if (!found) print 0}' /proc/meminfo
  else
    printf '0\n'
  fi
}

leanqbe_mem_avail_mib() {
  if [ -n "${LEANQBE_TEST_MEM_AVAIL_MIB:-}" ]; then
    printf '%s\n' "$LEANQBE_TEST_MEM_AVAIL_MIB"
    return 0
  fi
  if [ -r /proc/meminfo ]; then
    awk '/^MemAvailable:/ {printf "%d\n", int($2 / 1024); found=1; exit} END {if (!found) print 0}' /proc/meminfo
  else
    printf '0\n'
  fi
}

leanqbe_adaptive_jobs() {
  local max_jobs="${1:-${LEANQBE_ADAPTIVE_MAX_JOBS:-16}}"
  local mem_cap_gib="${2:-0}"
  local reserve_mib="${LEANQBE_MEM_RESERVE_MIB:-32768}"
  local per_job_mib="${LEANQBE_MEM_PER_JOB_MIB:-4096}"
  local ncpu load1 mem_avail_mib

  if [ -n "${LEANQBE_TEST_NPROC:-}" ]; then
    ncpu="$LEANQBE_TEST_NPROC"
  else
    ncpu="$(nproc 2>/dev/null || echo 4)"
  fi
  if [ -n "${LEANQBE_TEST_LOAD1:-}" ]; then
    load1="$LEANQBE_TEST_LOAD1"
  elif [ -r /proc/loadavg ]; then
    load1="$(awk '{print $1}' /proc/loadavg)"
  else
    load1="0"
  fi
  mem_avail_mib="$(leanqbe_mem_avail_mib)"

  awk -v ncpu="$ncpu" -v load1="$load1" -v avail="$mem_avail_mib" \
      -v reserve="$reserve_mib" -v per_job="$per_job_mib" \
      -v max_j="$max_jobs" -v cap_gib="$mem_cap_gib" 'BEGIN {
    idle = int(ncpu - load1)
    if (idle < 1) idle = 1
    cpu_jobs = int(idle / 2)
    if (cpu_jobs < 1) cpu_jobs = 1

    headroom = avail - reserve
    if (headroom < per_job) {
      mem_jobs = 1
    } else {
      mem_jobs = int(headroom / per_job)
      if (mem_jobs < 1) mem_jobs = 1
    }

    jobs = (cpu_jobs < mem_jobs) ? cpu_jobs : mem_jobs
    if (cap_gib > 0) {
      cap_jobs = int((cap_gib * 1024) / per_job)
      if (cap_jobs < 1) cap_jobs = 1
      if (jobs > cap_jobs) jobs = cap_jobs
    }
    if (max_j > 0 && jobs > max_j) jobs = max_j
    if (jobs < 1) jobs = 1
    printf "%d\n", jobs
  }'
}

leanqbe_adaptive_mem_gib() {
  local jobs="${1:-4}"
  local min_gib="${2:-18}"
  local max_gib="${3:-64}"
  local per_job_gib="${LEANQBE_MEM_PER_JOB_GIB:-4}"
  local want=$(( jobs * per_job_gib ))
  if [ "$want" -lt "$min_gib" ]; then
    want="$min_gib"
  fi
  if [ "$want" -gt "$max_gib" ]; then
    want="$max_gib"
  fi
  printf '%d\n' "$want"
}

leanqbe_slice_mem_limits() {
  if [ -n "${LEANQBE_SLICE_MEM_HIGH:-}" ] && [ -n "${LEANQBE_SLICE_MEM_MAX:-}" ]; then
    printf '%s %s\n' "$LEANQBE_SLICE_MEM_HIGH" "$LEANQBE_SLICE_MEM_MAX"
    return 0
  fi
  local total_mib total_gib max_gib high_gib
  total_mib="$(leanqbe_mem_total_mib)"
  total_gib=$(( total_mib / 1024 ))
  if [ "$total_gib" -lt 8 ]; then
    printf '3G 4G\n'
    return 0
  fi
  if [ "$total_gib" -ge 64 ]; then
    local by_res=$(( total_gib - 32 ))
    local by_pct=$(( (total_gib * 85) / 100 ))
    max_gib=$(( by_res < by_pct ? by_res : by_pct ))
  else
    max_gib=$(( (total_gib * 75) / 100 ))
    [ "$max_gib" -lt 4 ] && max_gib=4
  fi
  high_gib=$(( (max_gib * 90) / 100 ))
  if [ "$high_gib" -ge "$max_gib" ]; then
    high_gib=$(( max_gib - 1 ))
  fi
  [ "$high_gib" -lt 1 ] && high_gib=1
  printf '%s %s\n' "${LEANQBE_SLICE_MEM_HIGH:-${high_gib}G}" "${LEANQBE_SLICE_MEM_MAX:-${max_gib}G}"
}

leanqbe_configure_build_slice() {
  local slice="${1:-leanqbe-builds.slice}"
  [ "${CHECK_NO_SCOPE:-0}" = "1" ] && return 0
  [ "${LEANQBE_NO_SLICE_LIMITS:-0}" = "1" ] && return 0
  [ "${_LEANQBE_SLICE_CONFIGURED:-}" = "$slice" ] && [ "${LEANQBE_FORCE_SLICE_LIMITS:-0}" != "1" ] && return 0
  command -v systemctl >/dev/null 2>&1 || return 0
  leanqbe_scope_available || return 0

  local cur_max=""
  cur_max="$(systemctl --user show "$slice" -p MemoryMax --value 2>/dev/null || true)"
  if [ "${LEANQBE_FORCE_SLICE_LIMITS:-0}" != "1" ] && [ -n "$cur_max" ] && [ "$cur_max" != "infinity" ]; then
    _LEANQBE_SLICE_CONFIGURED="$slice"
    return 0
  fi

  local high_val="" max_val=""
  read -r high_val max_val <<<"$(leanqbe_slice_mem_limits)"
  if [ -n "$high_val" ] && [ -n "$max_val" ]; then
    systemctl --user set-property --runtime "$slice" \
      "MemoryHigh=${high_val}" "MemoryMax=${max_val}" >/dev/null 2>&1 || true
  fi
  _LEANQBE_SLICE_CONFIGURED="$slice"
  return 0
}

leanqbe_targets_need_singleflight() {
  local tgt norm has_non_opt=0
  for tgt in "$@"; do
    case "$tgt" in
      --no-build) return 1 ;;
      -*) continue ;;
    esac
    has_non_opt=1
    norm="$tgt"
    norm="${norm#@/}"
    norm="${norm#@}"
    norm="${norm#+}"
    norm="${norm%%:*}"
    norm="${norm%.lean}"
    norm="${norm//\//.}"
    case "$norm" in
      LeanQbeAmd64|LeanQbeArm64) return 0 ;;
      LeanQbe.T.Examples.Kissat.Build.Amd64.Full|LeanQbe.T.Examples.Kissat.Build.Arm64.Full) return 0 ;;
      LeanQbe.T.Amd64.AriscaCertWasmFull|LeanQbe.T.Arm64.AriscaCertWasmFull) return 0 ;;
      LeanQbe.T.Examples.Bitblast.Build.Amd64.KLinked|LeanQbe.T.Examples.Bitblast.Build.Arm64.KLinked) return 0 ;;
      LeanQbe.T.Amd64.KissatFidelityObj|LeanQbe.T.Arm64.KissatFidelityObj) return 0 ;;
    esac
  done
  [ "$has_non_opt" -eq 0 ] && return 0
  return 1
}

leanqbe_maybe_singleflight() {
  local root="$1" jobs="$2" mem="$3" timeout_sec="$4" wfail="$5"
  shift 5
  [ "${1:-}" = "--" ] && shift
  [ "${LEANQBE_NO_SINGLEFLIGHT:-0}" = "1" ] && return 0
  [ -f "$root/scripts/heavy_singleflight.py" ] || return 0
  leanqbe_targets_need_singleflight "$@" || return 0

  local -a sf_args=(
    --root "$root"
    --mem "$mem"
    --build-timeout "$timeout_sec"
  )
  [ -n "$jobs" ] && [ "$jobs" != "auto" ] && sf_args+=(--jobs "$jobs")
  [ "$wfail" = "0" ] && sf_args+=(--no-wfail)
  [ "${CHECK_NO_SCOPE:-0}" = "1" ] && sf_args+=(--no-systemd)
  sf_args+=(--targets "$@")

  python3 -B "$root/scripts/heavy_singleflight.py" "${sf_args[@]}"
}

leanqbe_cleanup() {
  [ -n "${_LEANQBE_SCOPE_UNIT:-}" ] && { systemctl --user stop "${_LEANQBE_SCOPE_UNIT%.scope}.scope" >/dev/null 2>&1 || true; _LEANQBE_SCOPE_UNIT=""; }
  [ -n "${_LEANQBE_BUILD_PID:-}" ] && { kill "$_LEANQBE_BUILD_PID" 2>/dev/null || true; _LEANQBE_BUILD_PID=""; }
  [ "${_LEANQBE_LOCK_FD:-}" = "9" ] && { exec 9>&- 2>/dev/null || true; _LEANQBE_LOCK_FD=""; }
  if [ "${#_LEANQBE_CLEANUP_PATHS[@]}" -gt 0 ]; then
    rm -rf "${_LEANQBE_CLEANUP_PATHS[@]}"
    _LEANQBE_CLEANUP_PATHS=()
  fi
}

leanqbe_register_traps() {
  trap leanqbe_cleanup EXIT
  trap 'leanqbe_cleanup; exit 130' INT
  trap 'leanqbe_cleanup; exit 143' TERM
  trap 'leanqbe_cleanup; exit 129' HUP
}

leanqbe_scope_available() {
  [ "${CHECK_NO_SCOPE:-0}" != "1" ] || return 1
  [ -d /run/systemd/system ] || return 1
  command -v systemd-run >/dev/null 2>&1 || return 1
  local _uid="${EUID:-$(id -u)}"
  if [ -S "/run/user/${_uid}/bus" ]; then
    return 0
  fi
  if [ -n "${XDG_RUNTIME_DIR:-}" ] && [ -S "${XDG_RUNTIME_DIR}/bus" ]; then
    return 0
  fi
  if [[ "${DBUS_SESSION_BUS_ADDRESS:-}" == unix:path=* ]]; then
    local _dbus_sock="${DBUS_SESSION_BUS_ADDRESS#unix:path=}"
    _dbus_sock="${_dbus_sock%%,*}"
    [ -S "$_dbus_sock" ] && return 0
  fi
  return 1
}

build_cgroup_cmd() {
  local _leanqbe_out_var="$1" _mem_max="$2" _unit="$3" _slice="$4"
  shift 4; [ "${1:-}" = "--" ] && shift
  local -a _res=()
  if [ "${LEANQBE_FORCE_SCOPE:-0}" = "1" ] || leanqbe_scope_available; then
    _res=(systemd-run --user --scope --quiet)
    [ -n "$_unit" ] && _res+=("--unit=$_unit")
    _res+=("--slice=$_slice" -p "MemoryMax=$_mem_max" -p MemorySwapMax=0 -p OOMPolicy=kill)
  fi
  _res+=("$@")
  local -n _leanqbe_out_ref="$_leanqbe_out_var"
  _leanqbe_out_ref=("${_res[@]}")
}

run_cgroup() {
  local mem="${CHECK_MEM_MAX:-48G}" slice="leanqbe-builds.slice" unit="" unit_prefix="leanqbe-cgroup"
  local timeout_sec="" log_path="" lock_file="" fast_lock_prefix=""
  while [ $# -gt 0 ]; do
    case "$1" in
      --mem) mem="$2"; shift 2 ;;
      --slice) slice="$2"; shift 2 ;;
      --unit) unit="$2"; shift 2 ;;
      --unit-prefix) unit_prefix="$2"; shift 2 ;;
      --timeout) timeout_sec="$2"; shift 2 ;;
      --log) log_path="$2"; shift 2 ;;
      --lock) lock_file="$2"; shift 2 ;;
      --fast-lock) fast_lock_prefix="$2"; shift 2 ;;
      --) shift; break ;;
      *) break ;;
    esac
  done
  [ $# -gt 0 ] || { echo "run_cgroup: missing command" >&2; return 2; }

  local -a inner_cmd=("$@") cgroup_cmd=()
  [ -n "$timeout_sec" ] && [ "$timeout_sec" != "0" ] && inner_cmd=(timeout --foreground "$timeout_sec" "${inner_cmd[@]}")
  local candidate_unit="${unit:-${unit_prefix}-${$}-$(date +%s)}"
  build_cgroup_cmd cgroup_cmd "$mem" "$candidate_unit" "$slice" -- "${inner_cmd[@]}"
  _LEANQBE_SCOPE_UNIT=""
  if [ "${cgroup_cmd[0]}" = "systemd-run" ]; then
    leanqbe_configure_build_slice "$slice"
    _LEANQBE_SCOPE_UNIT="$candidate_unit"
  fi

  local use_lock=0 active_lock="" slot cand
  if [ "${CHECK_NO_LOCK:-0}" != "1" ] && command -v flock >/dev/null 2>&1; then
    if [ -n "$fast_lock_prefix" ]; then
      use_lock=1; mkdir -p "$(dirname "$fast_lock_prefix")" 2>/dev/null || true
      for slot in 0 1; do
        cand="${fast_lock_prefix}_${slot}.lock"; exec 9>>"$cand"
        if flock -n 9; then active_lock="$cand"; _LEANQBE_LOCK_FD=9; break; fi
        exec 9>&-
      done
      if [ -z "$active_lock" ]; then
        active_lock="${fast_lock_prefix}_$(( $$ % 2 )).lock"
        echo "   waiting for fast build lock: $active_lock"
        exec 9>>"$active_lock"; flock 9; _LEANQBE_LOCK_FD=9
      fi
    elif [ -n "$lock_file" ]; then
      use_lock=1; mkdir -p "$(dirname "$lock_file")" 2>/dev/null || true
      flock -n "$lock_file" true 2>/dev/null || echo "   waiting for build lock: $lock_file"
      exec 9>>"$lock_file"; flock 9; _LEANQBE_LOCK_FD=9
    fi
  fi

  local rc=0
  if [ -n "$log_path" ]; then "${cgroup_cmd[@]}" 9>&- >"$log_path" 2>&1 & else "${cgroup_cmd[@]}" 9>&- & fi
  _LEANQBE_BUILD_PID=$!
  wait "$_LEANQBE_BUILD_PID" || rc=$?
  _LEANQBE_BUILD_PID=""
  [ "$use_lock" -eq 1 ] && [ "${_LEANQBE_LOCK_FD:-}" = "9" ] && { exec 9>&- 2>/dev/null || true; _LEANQBE_LOCK_FD=""; }
  [ -n "${_LEANQBE_SCOPE_UNIT:-}" ] && { systemctl --user stop "${_LEANQBE_SCOPE_UNIT%.scope}.scope" >/dev/null 2>&1 || true; _LEANQBE_SCOPE_UNIT=""; }
  return "$rc"
}

run_bounded() {
  local mem="12G" timeout_sec="" slice="leanqbe-builds.slice"
  while [ "$#" -gt 0 ]; do
    case "$1" in
      --mem)
        [ "$#" -ge 2 ] || { echo "run_bounded: --mem requires a value" >&2; return 2; }
        mem="$2"; shift 2 ;;
      --timeout)
        [ "$#" -ge 2 ] || { echo "run_bounded: --timeout requires a value" >&2; return 2; }
        timeout_sec="$2"; shift 2 ;;
      --slice)
        [ "$#" -ge 2 ] || { echo "run_bounded: --slice requires a value" >&2; return 2; }
        slice="$2"; shift 2 ;;
      --) shift; break ;;
      *) break ;;
    esac
  done
  [ "$#" -gt 0 ] || { echo "run_bounded: missing command" >&2; return 2; }
  local -a cgroup_cmd=()
  build_cgroup_cmd cgroup_cmd "$mem" "" "$slice" -- "$@"
  if [ "${cgroup_cmd[0]}" = "systemd-run" ]; then
    leanqbe_configure_build_slice "$slice"
  fi
  if [ -n "$timeout_sec" ] && [ "$timeout_sec" != "0" ]; then
    timeout "$timeout_sec" "${cgroup_cmd[@]}"
  else
    "${cgroup_cmd[@]}"
  fi
}

leanqbe_print_build_summary() {
  grep -E '^(✖|error|warning)|warning:|error:' "$1" | head -n 100 || true
  tail -n 1 "$1" || true
}

leanqbe_has_sorry_in_log() {
  grep -n "declaration uses 'sorry'\|declaration uses \`sorry\`\|sorryAx" "$1"
}

leanqbe_throttle_jobs() {
  while [ "$(jobs -rp | wc -l)" -ge "$1" ]; do wait -n 2>/dev/null || true; done
}
