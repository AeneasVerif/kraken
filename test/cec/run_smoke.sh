#!/usr/bin/env bash
# End-to-end native C++20 ASan+UBSan smoke test for LeanQbe CEC v2 (Stage P0 + M3a Hybrid).
# Generates C++20, circuit buffers, and binaries strictly under /tmp/.
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
cd "$ROOT"

OUT_USER="${OUT+set}"
OUT="${OUT:-$(mktemp -d "${TMPDIR:-/tmp}/leanqbe-cec-smoke.XXXXXX")}"
cleanup() {
  if [ -z "$OUT_USER" ]; then
    rm -rf "$OUT"
  fi
}
trap cleanup EXIT
mkdir -p "$OUT/cases" "$OUT/aiger"
echo "outputs in $OUT"

echo "== 1. build CEC/Kissat/Bitblast/Arisca/PrintCpp & emit C++20 into $OUT =="
if [ "${SKIP_BUILD:-0}" != "1" ]; then
  timeout 300 bash "$ROOT/scripts/build_bounded.sh" -t 300 \
    LeanQbe.T.PrintCpp \
    LeanQbe.T.Examples.Bitblast.Src.Aig \
    LeanQbe.T.Examples.Bitblast.Src.Tseitin \
    LeanQbe.T.Examples.Kissat.Src.Full \
    LeanQbe.T.Examples.Arisca.WasmFull.Module \
    LeanQbe.T.Examples.Cec.Src.HybModule
fi
timeout 120 lake env lean --run "$ROOT/test/cec/emit_cec_cpp.lean" "$OUT"

echo "== 2. generate AIGER pairs & CEC2/CEH2 test cases into $OUT/cases =="
timeout 30 python3 -B - "$OUT/aiger" <<'PY'
import pathlib, struct, sys

out = pathlib.Path(sys.argv[1])

def write_aag(p: pathlib.Path, n_in: int, gates: list[tuple[int, int]], outs: list[int]) -> None:
    lines = [f"aag {n_in + len(gates)} {n_in} 0 {len(outs)} {len(gates)}"]
    lines.extend(str(2 * (i + 1)) for i in range(n_in))
    lines.extend(str(o) for o in outs)
    for idx, (l0, l1) in enumerate(gates):
        lines.append(f"{2 * (n_in + 1 + idx)} {l0} {l1}")
    p.write_text("\n".join(lines) + "\n", encoding="ascii")

def write_aig(p: pathlib.Path, n_in: int, gates: list[tuple[int, int]], outs: list[int]) -> None:
    hdr = f"aig {n_in + len(gates)} {n_in} 0 {len(outs)} {len(gates)}\n".encode("ascii")
    out_b = "".join(f"{o}\n" for o in outs).encode("ascii")
    body = bytearray()
    def enc_uleb(v: int) -> None:
        while True:
            b = v & 0x7F
            v >>= 7
            if v:
                body.append(b | 0x80)
            else:
                body.append(b)
                return
    for idx, (l0, l1) in enumerate(gates):
        lhs = 2 * (n_in + 1 + idx)
        hi, lo = (l0, l1) if l0 >= l1 else (l1, l0)
        enc_uleb(lhs - hi)
        enc_uleb(hi - lo)
    p.write_bytes(hdr + out_b + bytes(body))

sys.path.insert(0, str(pathlib.Path("test/cec").resolve()))
import produce_cec2 as p2

def build_split(fn0, fn1, n_pi: int):
    g0, g1 = p2.Aig(n_pi), p2.Aig(n_pi)
    o0, o1 = fn0(g0), fn1(g1)
    return g0, o0, g1, o1

g0, o0, g1, o1 = build_split(
    lambda g: p2._add_ripple(g, [g.pi(i) for i in range(8)], [g.pi(8 + i) for i in range(8)], g.pi(16)),
    lambda g: p2._add_cla(g, [g.pi(i) for i in range(8)], [g.pi(8 + i) for i in range(8)], g.pi(16)),
    17,
)
write_aag(out / "add8_rip.aag", 17, g0.gates, o0)
write_aag(out / "add8_cla.aag", 17, g1.gates, o1)

m0, mo0, m1, mo1 = build_split(
    lambda g: p2._mul_wallace(g, [g.pi(i) for i in range(4)], [g.pi(4 + i) for i in range(4)]),
    lambda g: p2._mul_array(g, [g.pi(i) for i in range(4)], [g.pi(4 + i) for i in range(4)], bug=False),
    8,
)
write_aig(out / "mul4_wal.aig", 8, m0.gates, mo0)
write_aig(out / "mul4_arr.aig", 8, m1.gates, mo1)

mb, mob, _, _ = build_split(
    lambda g: p2._mul_array(g, [g.pi(i) for i in range(4)], [g.pi(4 + i) for i in range(4)], bug=True),
    lambda g: [],
    8,
)
write_aig(out / "mul4_bug.aig", 8, mb.gates, mob)
PY

gen_case() {
  local name="$1"; shift
  timeout 60 python3 -B "$ROOT/test/cec/produce_cec2.py" "$@" \
    --prob-out "$OUT/cases/$name.prob" --hints-out "$OUT/cases/$name.hints"
}

gen_case adder_eq_8_fraig        --circuit adder_eq       --width 8  --mode fraig
gen_case adder_eq_8_flags1       --circuit adder_eq       --width 8  --mode fraig --flags1
gen_case adder_eq_16_fraig       --circuit adder_eq       --width 16 --mode fraig
gen_case adder_eq_16_mono        --circuit adder_eq       --width 16 --mode mono
gen_case mul_eq_4_fraig          --circuit mul_eq         --width 4  --mode fraig
gen_case mul_eq_6_fraig          --circuit mul_eq         --width 6  --mode fraig
gen_case mul_eq_6_mono           --circuit mul_eq         --width 6  --mode mono
gen_case bv_add_assoc_8          --circuit bv_add_assoc   --width 8  --mode fraig
gen_case bv_mul_comm_4           --circuit bv_mul_comm    --width 4  --mode fraig
gen_case bv_dist_xor_16          --circuit bv_dist_xor    --width 16 --mode fraig
gen_case adder_bug_8_fraig       --circuit adder_bug      --width 8  --mode fraig
gen_case adder_bug_16_fraig      --circuit adder_bug      --width 16 --mode fraig
gen_case adder_rare_bug_16_fraig --circuit adder_rare_bug --width 16 --mode fraig
gen_case mul_bug_4_fraig         --circuit mul_bug        --width 4  --mode fraig
gen_case mul_bug_6_fraig         --circuit mul_bug        --width 6  --mode fraig
gen_case aag_pair_adder8         --aig0 "$OUT/aiger/add8_rip.aag" --aig1 "$OUT/aiger/add8_cla.aag"
gen_case aig_pair_mul4           --aig0 "$OUT/aiger/mul4_wal.aig" --aig1 "$OUT/aiger/mul4_arr.aig"
gen_case aig_pair_bug            --aig0 "$OUT/aiger/mul4_wal.aig" --aig1 "$OUT/aiger/mul4_bug.aig"

# M3a ARiSCA cut-cone cases: 8/16/32-bit Booth-vs-array multiplier-in-netlist + random glue
gen_case booth_net_eq_8          --circuit booth_net_eq   --width 8  --art-cut
gen_case booth_net_eq_16         --circuit booth_net_eq   --width 16 --art-cut
gen_case booth_net_eq_32         --circuit booth_net_eq   --width 32 --art-cut
gen_case two_mul_net_eq_8        --circuit two_mul_net_eq --width 8  --art-cut
gen_case booth_net_bug_8         --circuit booth_net_bug  --width 8  --art-cut
gen_case booth_net_bug_8_lie     --circuit booth_net_bug  --width 8  --force-art-cut

echo "== 3. compile C++20 harness & native ARiSCA solver under clang++ -fsanitize=address,undefined =="
# shellcheck source=scripts/common.sh
source "$ROOT/scripts/common.sh"
CLANGXX_EXTRA="$(leanqbe_clangxx_extra_flags clang++ | tr '\n' ' ')"
CXX_FLAGS="$CLANGXX_EXTRA -std=c++20 -O2 -Wall -Wextra -Werror -fsanitize=address,undefined -DTQBE_NATIVE_MEM"
RT_INC="$ROOT/LeanQbe/T/Runtime"
AR_SRC="$ROOT/LeanQbe/T/Examples/Arisca/WasmGuestFull/src"

timeout 120 clang++ $CXX_FLAGS -I"$RT_INC" -I"$OUT" -c "$OUT/cec_linked.cpp" -o "$OUT/cec_linked.o"
AR_OBJS=()
for mod in circuit poly art_emit reduce solve_driver; do
  timeout 60 clang++ $CLANGXX_EXTRA -std=c++20 -O2 -fsanitize=address,undefined -DARISCA_FREESTANDING=1 \
    -Werror=unsafe-buffer-usage -I"$AR_SRC" -c "$AR_SRC/${mod}.cpp" -o "$OUT/ar_${mod}.o"
  AR_OBJS+=("$OUT/ar_${mod}.o")
done
timeout 60 clang++ $CXX_FLAGS -I"$RT_INC" -I"$AR_SRC" -I"$OUT" \
  "$ROOT/test/cec/smoke_driver.cpp" "$OUT/cec_linked.o" "${AR_OBJS[@]}" -o "$OUT/cec_smoke_asan"

echo "== 4. run end-to-end ASan+UBSan CEC v2 hybrid smoke suite =="
timeout 180 "$OUT/cec_smoke_asan" "$OUT/cases"

echo "== test/cec/run_smoke.sh: ALL PASSED =="
