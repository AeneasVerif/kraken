#!/usr/bin/env bash
# End-to-end smoke and scaling test for tools/cec/:
#   1. Builds cec_cli (verified LeanQbe cec_check_bytes) & cec_sweep_gen (C++20).
#   2. Tests aig2cec2.py on ASCII (.aag) pairs, binary (.aig) pairs, and single miters.
#   3. Tests parametric ripple-vs-CLA adders (w = 16, 64, 256, 512) -> rc=20.
#   4. Tests mutated nonequivalent circuits (carry bug, rare-trigger bug, mul bug) -> rc=10.
#   5. Tests >1 GiB work arena (--work-mb 1536) and multi-output sharding (cec_shard.py).
# All build outputs and fixtures live in a temporary directory under /tmp/.
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
cd "$ROOT"

TMP="$(mktemp -d "${TMPDIR:-/tmp}/cec-tools-test.XXXXXX")"
cleanup() {
  rm -rf "$TMP"
}
trap cleanup EXIT

CEC_CLI="${CEC_CLI:-$TMP/cec_cli}"
SWEEPER="${SWEEPER:-$TMP/build/cec_sweep_gen}"

echo "== [1/5] Build cec_cli and cec_sweep_gen into $TMP =="
if [ ! -x "$CEC_CLI" ]; then
  timeout 600 bash "$ROOT/tools/cec/build_cec_cli.sh" -o "$CEC_CLI"
fi
timeout 60 make -C "$ROOT/tools/cec" BUILD="$TMP/build"

echo "== [2/5] Generate parametric adders (w=16,64,256,512), mutants, and AIGER fixtures =="
mkdir -p "$TMP/cases" "$TMP/aiger"
timeout 60 python3 -B - "$ROOT" "$TMP" <<'PY'
import pathlib, struct, sys

root = pathlib.Path(sys.argv[1])
tmp = pathlib.Path(sys.argv[2])
sys.path.insert(0, str(root / "tools" / "cec"))
import aig2cec2 as a2c

class Aig:
    def __init__(self, n_pi: int) -> None:
        self.n_pi = n_pi
        self.gates: list[tuple[int, int]] = []

    def pi(self, i: int) -> int:
        return 2 * (i + 1)

    def mk_and(self, a: int, b: int) -> int:
        if a == 0 or b == 0 or a == (b ^ 1): return 0
        if a == 1 or a == b: return b
        if b == 1: return a
        nid = self.n_pi + 1 + len(self.gates)
        self.gates.append((a, b))
        return nid * 2

    def mk_or(self, a: int, b: int) -> int:
        return self.mk_and(a ^ 1, b ^ 1) ^ 1

    def mk_xor(self, a: int, b: int, alt: bool = False) -> int:
        if alt:
            return self.mk_and(self.mk_or(a, b), self.mk_and(a, b) ^ 1)
        return self.mk_and(self.mk_and(a, b) ^ 1, self.mk_and(a ^ 1, b ^ 1) ^ 1)

def add_ripple(g: Aig, xs: list[int], ys: list[int], c: int) -> list[int]:
    sums = []
    for x, y in zip(xs, ys):
        p = g.mk_xor(x, y)
        sums.append(g.mk_xor(p, c))
        c = g.mk_or(g.mk_and(x, y), g.mk_and(p, c))
    return sums + [c]

def add_cla(g: Aig, xs: list[int], ys: list[int], c: int, bug: str = "") -> list[int]:
    sums, w = [], len(xs)
    for off in range(0, w, 4):
        blk = min(4, w - off)
        ps = [g.mk_or(xs[off + j], ys[off + j]) for j in range(blk)]
        gs = [g.mk_and(xs[off + j], ys[off + j]) for j in range(blk)]
        cs = [c]
        for j in range(blk):
            term, cur_g = c, gs[j]
            for k in range(j, -1, -1):
                term = g.mk_and(ps[k], term)
            for m in range(j):
                acc = gs[m]
                for k in range(j, m, -1):
                    acc = g.mk_and(ps[k], acc)
                cur_g = g.mk_or(cur_g, acc)
            bad = (bug == "carry" and off + blk == w and j == blk - 1)
            cs.append(cur_g if bad else g.mk_or(cur_g, term))
        for j in range(blk):
            sums.append(g.mk_xor(g.mk_xor(xs[off + j], ys[off + j], True), cs[j], True))
        c = cs[blk]
    if bug == "rare":
        cond = 1
        for k in range(w):
            px = xs[k] ^ (((0x5A3C >> (k % 16)) & 1) ^ 1)
            py = ys[k] ^ (((0x3C5A >> (k % 16)) & 1) ^ 1)
            cond = g.mk_and(cond, g.mk_and(px, py))
        sums[-1] = g.mk_xor(sums[-1], cond)
    return sums + [c]

def mul_array(g: Aig, xs: list[int], ys: list[int], bug: bool = False) -> list[int]:
    w = len(xs)
    pp = [[g.mk_and(xs[i], ys[j]) for j in range(w)] for i in range(w)]
    if bug:
        pp[w - 1][w - 1] = 0
    acc = [0] * (2 * w)
    for i in range(w):
        c = 0
        for j in range(w):
            a0 = acc[i + j]
            s1 = g.mk_xor(a0, pp[i][j])
            acc[i + j] = g.mk_xor(s1, c)
            c = g.mk_or(g.mk_and(a0, pp[i][j]), g.mk_and(c, s1))
        acc[i + w] = c
    return acc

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

for w in (16, 64, 256, 512):
    g = Aig(2 * w + 1)
    xs = [g.pi(i) for i in range(w)]
    ys = [g.pi(w + i) for i in range(w)]
    cin = g.pi(2 * w)
    o0 = add_ripple(g, xs, ys, cin)
    o1 = add_cla(g, xs, ys, cin)
    (tmp / "cases" / f"add_eq_{w}.cec2").write_bytes(
        a2c.encode_cec2(g.n_pi, g.gates, list(zip(o0, o1)))
    )

for kind, w in (("carry", 64), ("carry", 256), ("rare", 32), ("rare", 64)):
    g = Aig(2 * w + 1)
    xs = [g.pi(i) for i in range(w)]
    ys = [g.pi(w + i) for i in range(w)]
    cin = g.pi(2 * w)
    o0 = add_ripple(g, xs, ys, cin)
    o1 = add_cla(g, xs, ys, cin, bug=kind)
    (tmp / "cases" / f"add_bug_{kind}_{w}.cec2").write_bytes(
        a2c.encode_cec2(g.n_pi, g.gates, list(zip(o0, o1)))
    )

# Multiplier mutant
gm = Aig(12)
xs = [gm.pi(i) for i in range(6)]
ys = [gm.pi(6 + i) for i in range(6)]
m0 = mul_array(gm, xs, ys, bug=False)
m1 = mul_array(gm, xs, ys, bug=True)
(tmp / "cases" / "mul_bug_6.cec2").write_bytes(
    a2c.encode_cec2(gm.n_pi, gm.gates, list(zip(m0, m1)))
)

# AIGER fixtures (.aag pair, .aig pair, single .aig miter)
ga, gb = Aig(33), Aig(33)
oa = add_ripple(ga, [ga.pi(i) for i in range(16)], [ga.pi(16 + i) for i in range(16)], ga.pi(32))
ob = add_cla(gb, [gb.pi(i) for i in range(16)], [gb.pi(16 + i) for i in range(16)], gb.pi(32))
write_aag(tmp / "aiger" / "add16_rip.aag", 33, ga.gates, oa)
write_aag(tmp / "aiger" / "add16_cla.aag", 33, gb.gates, ob)
write_aig(tmp / "aiger" / "add16_rip.aig", 33, ga.gates, oa)
write_aig(tmp / "aiger" / "add16_cla.aig", 33, gb.gates, ob)

gmit = Aig(33)
xs_m = [gmit.pi(i) for i in range(16)]
ys_m = [gmit.pi(16 + i) for i in range(16)]
cin_m = gmit.pi(32)
om0 = add_ripple(gmit, xs_m, ys_m, cin_m)
om1 = add_cla(gmit, xs_m, ys_m, cin_m)
mit_outs = [gmit.mk_xor(a, b) for a, b in zip(om0, om1)]
write_aig(tmp / "aiger" / "add16_miter.aig", 33, gmit.gates, mit_outs)
PY

timeout 30 python3 -B "$ROOT/tools/cec/aig2cec2.py" \
  --aig0 "$TMP/aiger/add16_rip.aag" --aig1 "$TMP/aiger/add16_cla.aag" \
  -o "$TMP/cases/aag_pair_16.cec2"
timeout 30 python3 -B "$ROOT/tools/cec/aig2cec2.py" \
  --aig0 "$TMP/aiger/add16_rip.aig" --aig1 "$TMP/aiger/add16_cla.aig" \
  -o "$TMP/cases/aig_pair_16.cec2"
timeout 30 python3 -B "$ROOT/tools/cec/aig2cec2.py" \
  --miter "$TMP/aiger/add16_miter.aig" \
  -o "$TMP/cases/aig_miter_16.cec2"

run_verify() {
  local name="$1"
  local expect_rc="$2"
  shift 2
  local prob="$TMP/cases/$name.cec2"
  local hints="$TMP/cases/$name.ceh2"
  timeout 60 "$SWEEPER" "$prob" "$hints"
  set +e
  timeout 60 "$CEC_CLI" "$prob" "$hints" "$@"
  local rc=$?
  set -e
  if [ "$rc" -ne "$expect_rc" ]; then
    echo "FAIL: $name expected rc=$expect_rc, got rc=$rc" >&2
    exit 1
  fi
  echo "PASS: $name -> rc=$rc"
}

echo "== [3/5] Verify equivalent adders (w=16,64,256,512) & AIGER cases (expect rc=20) =="
for w in 16 64 256 512; do
  run_verify "add_eq_${w}" 20
done
run_verify "aag_pair_16" 20
run_verify "aig_pair_16" 20
run_verify "aig_miter_16" 20

echo "== [4/5] Verify mutated nonequivalent circuits & >1 GiB arena (expect rc=10) =="
run_verify "add_bug_carry_64" 10
run_verify "add_bug_carry_256" 10
run_verify "add_bug_rare_32" 10
run_verify "add_bug_rare_64" 10 --work-mb 1536
run_verify "mul_bug_6" 10

echo "== [5/5] Test multi-output sharding (cec_shard.py split & parallel run) =="
timeout 30 python3 -B "$ROOT/tools/cec/cec_shard.py" split \
  "$TMP/cases/add_eq_256.cec2" -o "$TMP/shards_eq" --shards 8
set +e
timeout 120 python3 -B "$ROOT/tools/cec/cec_shard.py" run \
  "$TMP/cases/add_eq_256.cec2" --cec-cli "$CEC_CLI" --sweeper "$SWEEPER" \
  --shards 8 --jobs 4
rc_eq=$?
set -e
[ "$rc_eq" -eq 20 ] || { echo "FAIL: shard eq expected 20, got $rc_eq" >&2; exit 1; }
echo "PASS: shard add_eq_256 (8 shards, 4 jobs) -> rc=$rc_eq"

set +e
timeout 120 python3 -B "$ROOT/tools/cec/cec_shard.py" run \
  "$TMP/cases/add_bug_carry_256.cec2" --cec-cli "$CEC_CLI" --sweeper "$SWEEPER" \
  --shards 8 --jobs 4 --trim-coi
rc_bug=$?
set -e
[ "$rc_bug" -eq 10 ] || { echo "FAIL: shard bug expected 10, got $rc_bug" >&2; exit 1; }
echo "PASS: shard add_bug_carry_256 (8 shards, --trim-coi) -> rc=$rc_bug"

echo "== [6/6] ASan+UBSan --sim-words 1 (n_pi=9,7,0) & CLI validation =="
timeout 60 make -C "$ROOT/tools/cec" BUILD="$TMP/asan_build" \
  CXXFLAGS="-std=c++20 -O1 -g -Wall -Wextra -Werror -fsanitize=address,undefined"
ASAN_SWEEPER="$TMP/asan_build/cec_sweep_gen"
timeout 30 python3 -B - "$ROOT" "$TMP/cases" <<'PY'
import pathlib, sys
root = pathlib.Path(sys.argv[1])
out = pathlib.Path(sys.argv[2])
sys.path.insert(0, str(root / "tools" / "cec"))
import aig2cec2 as a2c

# n_pi=9, n_gates=1 equivalent pair
(out / "sim1_npi9.cec2").write_bytes(a2c.encode_cec2(9, [(2, 4)], [(20, 20)]))
# n_pi=7, n_gates=1 equivalent pair
(out / "sim1_npi7.cec2").write_bytes(a2c.encode_cec2(7, [(2, 4)], [(16, 16)]))
# n_pi=0 constant miters (equivalent and non-equivalent)
(out / "sim1_npi0.cec2").write_bytes(a2c.encode_cec2(0, [(0, 0)], [(2, 0)]))
(out / "sim1_npi0_sat.cec2").write_bytes(a2c.encode_cec2(0, [(0, 0)], [(2, 1)]))
PY
for c in sim1_npi9 sim1_npi7 sim1_npi0; do
  timeout 30 "$ASAN_SWEEPER" "$TMP/cases/$c.cec2" "$TMP/cases/$c.ceh2" --sim-words 1
  set +e
  timeout 30 "$CEC_CLI" "$TMP/cases/$c.cec2" "$TMP/cases/$c.ceh2"
  rc=$?
  set -e
  [ "$rc" -eq 20 ] || { echo "FAIL: $c expected rc=20, got $rc" >&2; exit 1; }
done
timeout 30 "$ASAN_SWEEPER" "$TMP/cases/sim1_npi9.cec2" "$TMP/cases/sim1_npi9_w8.ceh2" --sim-words 8
timeout 30 "$ASAN_SWEEPER" "$TMP/cases/sim1_npi0_sat.cec2" "$TMP/cases/sim1_npi0_sat.ceh2" --sim-words 1
set +e
timeout 30 "$CEC_CLI" "$TMP/cases/sim1_npi0_sat.cec2" "$TMP/cases/sim1_npi0_sat.ceh2"
rc=$?
set -e
[ "$rc" -eq 10 ] || { echo "FAIL: sim1_npi0_sat expected rc=10, got $rc" >&2; exit 1; }
if "$ASAN_SWEEPER" "$TMP/cases/sim1_npi9.cec2" "$TMP/cases/bad.ceh2" --mode bogus 2>/dev/null; then
  echo "FAIL: invalid --mode should fail" >&2
  exit 1
fi
if "$ASAN_SWEEPER" "$TMP/cases/sim1_npi9.cec2" "$TMP/cases/bad.ceh2" --sim-words abc 2>/dev/null; then
  echo "FAIL: non-numeric --sim-words should fail" >&2
  exit 1
fi
echo "PASS: ASan+UBSan --sim-words 1 & CLI validation"

echo "== test_cec_tools.sh: ALL PASSED =="
