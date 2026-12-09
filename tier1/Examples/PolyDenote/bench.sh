#!/usr/bin/env bash
# Reproduce the kernel benchmark of tier1/Examples/PolyDenote.
#
#   ./bench.sh            run bench/Run.lean and print one table row per measurement
#   ./bench.sh --olean    also report .olean sizes of the theorem for N=1000
#
# Every Lean process runs under the repository's resource limits.
set -euo pipefail
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
PKG="$(cd "$HERE/../.." && pwd)"
ROOT="$(cd "$PKG/.." && pwd)"
cd "$HERE"
# shellcheck source=../../../scripts/common.sh
source "$ROOT/scripts/common.sh"

run() {
  local -a cgroup_cmd=()
  build_cgroup_cmd cgroup_cmd 16G "" leanqbe-builds.slice -- env -u LAKE_CACHE_DIR "$@"
  timeout "${BENCH_TIMEOUT:-1800}" "${cgroup_cmd[@]}"
}

(cd "$PKG" && run lake build PolyDenote)
out="$(mktemp -d "${TMPDIR:-/tmp}/poly_denote_bench.XXXXXX")"
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$PKG/.lake/build/lib/lean:$out"
run lean -o "$out/Bench.olean" bench/Bench.lean
run lean bench/Run.lean

if [ "${1:-}" = "--olean" ]; then
  echo "# .olean bytes of 'theorem : T = denote ctx data' at N=1000, V=16"
  printf 'import Bench\n' > "$out/empty.lean"
  run lean --root="$out" -o "$out/empty.olean" "$out/empty.lean"
  empty=$(stat -c %s "$out/empty.olean")
  for row in base poly denoteK listRec compactList; do
    printf 'import Bench\nset_option maxRecDepth 1000000 in\n#emit %s 1000 16\n' "$row" \
      > "$out/emit.lean"
    run lean --root="$out" -o "$out/emit.olean" "$out/emit.lean"
    echo "$row	$(( $(stat -c %s "$out/emit.olean") - empty ))"
  done
fi
