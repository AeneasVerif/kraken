#!/usr/bin/env bash
# Shared Bash benchmark utilities: SMT-aware idle CPU selection, canonical 18-CNF
# Kissat staging, static ELF64 verification, and 4-layer DevRez lease/SmartNIC guards.

BENCH_UTIL_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
BENCH_UTIL_PY="${BENCH_UTIL_DIR}/bench_util.py"

DEVREZ_RES_BIN="/google/bin/releases/corp-volcano-devrez-cli/reservation.par"
DEVREZ_NE_BIN="/google/bin/releases/msv-eng/clis/ne/node_entities_cli"
DEVREZ_SSH_OPTS=(
  -o BatchMode=yes
  -o StrictHostKeyChecking=no
  -o UserKnownHostsFile=/dev/null
  -o ConnectTimeout=15
)

bench_pick_idle_cpu() {
  local sample_sec="${1:-0.10}"
  python3 -B "$BENCH_UTIL_PY" pick-idle-cpu --sample-sec "$sample_sec"
}

bench_populate_kissat_18_cnfs() {
  local root="$1" out_dir="$2" _arr_var="$3"
  local -n _arr_ref="$_arr_var"
  mapfile -t _arr_ref < <(
    timeout 60 python3 -B "$BENCH_UTIL_PY" stage-kissat-cnfs --root "$root" --out-dir "$out_dir"
  )
}

bench_verify_static_elf() {
  local arch="$1" b="$2"
  local readelf_bin="${READELF:-$(command -v readelf || command -v llvm-readelf || true)}"
  [[ -n "$readelf_bin" ]] || { echo "ERROR: readelf / llvm-readelf not found in PATH" >&2; exit 2; }
  local hdr phdrs
  hdr="$("$readelf_bin" -h "$b" 2>&1)" || {
    echo "ERROR: binary $b is not a readable ELF file" >&2
    exit 3
  }
  grep -qE 'Class:[[:space:]]+ELF64' <<<"$hdr" || {
    echo "ERROR: binary $b is not ELF64" >&2
    exit 3
  }
  if [[ "$arch" == "x86_64" ]]; then
    grep -qE 'Machine:[[:space:]]+Advanced Micro Devices X86-64' <<<"$hdr" || {
      echo "ERROR: binary $b is not x86-64 ELF64" >&2
      exit 3
    }
  else
    grep -qE 'Machine:[[:space:]]+AArch64' <<<"$hdr" || {
      echo "ERROR: binary $b is not AArch64 ELF64" >&2
      exit 3
    }
  fi
  phdrs="$("$readelf_bin" -lW "$b" 2>&1)" || {
    echo "ERROR: failed to inspect ELF program headers of $b" >&2
    exit 4
  }
  if grep -qE '^[[:space:]]*INTERP([[:space:]]|$)' <<<"$phdrs"; then
    echo "ERROR: binary $b has PT_INTERP (dynamically linked); must be static!" >&2
    grep -E '^[[:space:]]*INTERP([[:space:]]|$)|Requesting program interpreter' <<<"$phdrs" >&2 || true
    exit 4
  fi
}

bench_verify_static_elf_dir() {
  local arch="$1" bins_dir="$2"
  local checked_bins=0 b
  for b in "$bins_dir"/*; do
    [[ -x "$b" && -f "$b" ]] || continue
    bench_verify_static_elf "$arch" "$b"
    checked_bins=$((checked_bins + 1))
  done
  if [[ "$checked_bins" -eq 0 ]]; then
    echo "ERROR: no executable binaries found in $bins_dir" >&2
    exit 3
  fi
  echo "PRE_FLIGHT: $checked_bins binaries verified static ELF64 with 0 PT_INTERP ($arch)."
}

bench_verify_ref_dir() {
  local arch="$1" ref_dir="$2"
  python3 -B "$BENCH_UTIL_PY" verify-ref-dir --arch "$arch" --ref-dir "$ref_dir"
}

devrez_ensure_prodssh() {
  if [[ -z "${SSH_AUTH_SOCK:-}" ]]; then
    SSH_AUTH_SOCK="$(ls "${HOME}"/.ssh/agent/s.* 2>/dev/null | head -n 1 || true)"
    export SSH_AUTH_SOCK
  fi
  gcertstatus >/dev/null
  ssh-add -L | grep -q 'id_ecdsa_google' || {
    echo "ERROR: no ProdSSH cert in SSH_AUTH_SOCK=${SSH_AUTH_SOCK:-}" >&2
    exit 2
  }
}

devrez_release_and_post_audit() {
  local lease_id="$1" compute_fqdn="${2:-}" remote_dir="${3:-}"
  if [[ -n "$compute_fqdn" && -n "$remote_dir" ]]; then
    timeout 25 ssh "${DEVREZ_SSH_OPTS[@]}" "root@${compute_fqdn}" "rm -rf '${remote_dir}'" 2>/dev/null || true
  fi
  if [[ -n "$lease_id" ]]; then
    local attempt
    for attempt in 1 2 3; do
      if timeout 25 "$DEVREZ_RES_BIN" release "$lease_id" 2>&1; then break; fi
      sleep 2
    done
    if timeout 20 "$DEVREZ_RES_BIN" --agent list --json | grep -q "$lease_id"; then
      timeout 25 stubby call blade:ti-devrez-devrez DevRezService.DeleteReservation \
        "reservation_id: '${lease_id}'" || true
    fi
  fi
  local post_json
  post_json="$(timeout 20 "$DEVREZ_RES_BIN" --agent list --json || true)"
  echo "POST_AUDIT: $post_json"
}

devrez_request_one() {
  local pool="$1" fam="$2" gen="$3" duration="$4" purpose="$5"
  echo "Requesting DevRez lease: pool=$pool family=$fam genus=$gen duration=$duration..." >&2
  timeout 600 "$DEVREZ_RES_BIN" --agent request \
    -o "$pool" -f "$fam" -g "$gen" --setup_name='*' \
    "--duration=${duration}" --cli_poll_timeout=8m \
    --purpose="$purpose" --json
}

devrez_acquire_lease() {
  local arch="$1" purpose="$2" pool="${3:-kernel-development}" duration="${4:-1h}"
  local req_out=""
  if [[ "$arch" == "x86_64" ]]; then
    req_out="$(
      devrez_request_one "$pool" astoria turin "$duration" "$purpose" \
      || devrez_request_one "$pool" astoria genoa "$duration" "$purpose" \
      || devrez_request_one "$pool" arcadia milan "$duration" "$purpose"
    )"
  else
    req_out="$(
      devrez_request_one "$pool" athena maple "$duration" "$purpose" \
      || devrez_request_one "$pool" conan altra "$duration" "$purpose"
    )"
  fi
  python3 -B "$BENCH_UTIL_PY" parse-lease-req <<<"$req_out"
}

devrez_resolve_and_verify_host() {
  local base_host="$1" arch="$2" out_dir="${3:-}"
  local ne_out compute_host compute_fqdn lscpu_out
  ne_out="$("$DEVREZ_NE_BIN" lookup "$base_host" 2>&1 || true)"
  [[ -n "$out_dir" ]] && printf '%s\n' "$ne_out" >"$out_dir/node_entities.txt"
  compute_host="$(python3 -B "$BENCH_UTIL_PY" resolve-compute-host --base-host "$base_host" --arch "$arch" <<<"$ne_out")"
  compute_fqdn="${compute_host}.prod.google.com"
  lscpu_out="$(ssh "${DEVREZ_SSH_OPTS[@]}" "root@${compute_fqdn}" "uname -a; lscpu")"
  [[ -n "$out_dir" ]] && printf '%s\n' "$lscpu_out" >"$out_dir/host_meta.txt"
  if [[ "$arch" == "x86_64" ]]; then
    grep -q "x86_64" <<<"$lscpu_out" || { echo "ERROR: remote host is not x86_64!" >&2; exit 6; }
  else
    grep -q "aarch64" <<<"$lscpu_out" || { echo "ERROR: remote host is not aarch64!" >&2; exit 6; }
    if grep -Eq "0xd0c|Neoverse-N1" <<<"$lscpu_out" && grep -Eq "^CPU\(s\):[[:space:]]*16\b" <<<"$lscpu_out"; then
      echo "ERROR: landed on 16-core Diorite SmartNIC! Aborting." >&2
      exit 6
    fi
  fi
  printf '%s\n' "$compute_fqdn"
}
