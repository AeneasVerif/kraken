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
timeout 180 make -C "$ROOT/tools/cec" BUILD="$TMP/build"

echo "== [2/5] Generate parametric adders (w=16,64,256,512), mutants, and AIGER fixtures =="
mkdir -p "$TMP/cases" "$TMP/aiger"
timeout 60 python3 -B - "$ROOT" "$TMP" <<'PY'
import pathlib, struct, sys

root = pathlib.Path(sys.argv[1])
tmp = pathlib.Path(sys.argv[2])
sys.path.insert(0, str(root / "tools" / "cec"))
import aig2cec2 as a2c
import test_aig_fixtures as tf

Aig = tf.Aig
add_ripple = lambda g, xs, ys, c: tf.add_ripple(g, xs, ys, c, include_carry=True)
add_cla = lambda g, xs, ys, c, bug="": tf.add_cla(g, xs, ys, c, bug=bug, alt_xor=True, include_carry=True)
mul_array = lambda g, xs, ys, bug=False: tf.mul_array(g, xs, ys, bug=bug)
write_aag = lambda p, n_in, gates, outs: tf.write_aag(p, n_in, outs, gates, comment=None)
write_aig = lambda p, n_in, gates, outs: tf.write_aig(p, n_in, outs, gates, comment=None)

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

echo "== [2b] aig2cec2 AIGER 1.9 B/J/F section skip (binary + ASCII) =="
timeout 30 python3 -B - "$ROOT" "$TMP/aiger" <<'PY'
import pathlib, sys
root = pathlib.Path(sys.argv[1]); out = pathlib.Path(sys.argv[2])
sys.path.insert(0, str(root / "tools" / "cec"))
import aig2cec2 as a2c
# y = x0 & x1 : M=3 I=2 L=0 O=1 A=1, AND lhs=6 rhs0=4 rhs1=2 -> deltas 2,2
and5 = b"aig 3 2 0 1 1\n6\n" + bytes([2, 2])
# B=1, C=0, J=2 (sizes 2,1 -> 3 literal lines), F=1: 7 property lines in total.
and19 = b"aig 3 2 0 1 1 1 0 2 1\n6\n" + b"6\n" + b"2\n1\n" + b"2\n4\n6\n" + b"3\n" + bytes([2, 2])
aag19 = b"aag 3 2 0 1 1 1 0 2 1\n2\n4\n6\n6\n2\n1\n2\n4\n6\n3\n6 4 2\n"
# Edge case: J=1 with size 0 (0 justice literal lines) and F=1.
and19_j0 = b"aig 3 2 0 1 1 0 0 1 1\n6\n" + b"0\n" + b"3\n" + bytes([2, 2])
aag19_j0 = b"aag 3 2 0 1 1 0 0 1 1\n2\n4\n6\n0\n3\n6 4 2\n"
for name, bs in [
    ("and5.aig", and5),
    ("and19.aig", and19),
    ("and19.aag", aag19),
    ("and19_j0.aig", and19_j0),
    ("and19_j0.aag", aag19_j0),
]:
    (out / name).write_bytes(bs)
ref = a2c.read_aiger(out / "and5.aig")
for name in ("and19.aig", "and19.aag", "and19_j0.aig", "and19_j0.aag"):
    got = a2c.read_aiger(out / name)
    assert got == ref, f"{name}: 1.9 section skip mismatch: {got} != {ref}"
assert (
    a2c.build_cec2_from_pair(out / "and19.aag", out / "and5.aig")
    == a2c.build_cec2_from_pair(out / "and19.aig", out / "and5.aig")
)
# C>0 and >9 fields must be rejected cleanly.
for name, bs, msg_sub in [
    ("c1.aig", b"aig 3 2 0 1 1 0 1\n6\n6\n" + bytes([2, 2]), "constraints"),
    ("c1.aag", b"aag 3 2 0 1 1 0 1\n2\n4\n6\n6\n6 4 2\n", "constraints"),
    ("f10.aig", b"aig 3 2 0 1 1 0 0 0 0 0\n6\n" + bytes([2, 2]), "max 9"),
    ("f10.aag", b"aag 3 2 0 1 1 0 0 0 0 0\n2\n4\n6\n6 4 2\n", "max 9"),
]:
    (out / name).write_bytes(bs)
    try:
        a2c.read_aiger(out / name)
    except ValueError as exc:
        assert msg_sub in str(exc), f"{name}: unexpected ValueError message: {exc}"
        continue
    raise AssertionError(f"{name}: expected ValueError")
print("PASS: aig2cec2 AIGER 1.9 section skip")
PY
timeout 30 python3 -B "$ROOT/tools/cec/aig2cec2.py" \
  --aig0 "$TMP/aiger/and19.aig" --aig1 "$TMP/aiger/and5.aig" \
  -o "$TMP/cases/aig19_pair.cec2"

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
run_verify "aig19_pair" 20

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
timeout 180 make -C "$ROOT/tools/cec" BUILD="$TMP/asan_build" \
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
timeout 30 "$ASAN_SWEEPER" "$TMP/cases/sim1_npi9.cec2" \
  "$TMP/cases/sim1_npi9_w8.ceh2" --sim-words 8
timeout 30 "$ASAN_SWEEPER" "$TMP/cases/sim1_npi0_sat.cec2" \
  "$TMP/cases/sim1_npi0_sat.ceh2" --sim-words 1
set +e
timeout 30 "$CEC_CLI" "$TMP/cases/sim1_npi0_sat.cec2" "$TMP/cases/sim1_npi0_sat.ceh2"
rc=$?
set -e
[ "$rc" -eq 10 ] || { echo "FAIL: sim1_npi0_sat expected rc=10, got $rc" >&2; exit 1; }
if "$ASAN_SWEEPER" "$TMP/cases/sim1_npi9.cec2" "$TMP/cases/bad.ceh2" --mode bogus 2>/dev/null; then
  echo "FAIL: invalid --mode should fail" >&2
  exit 1
fi
if "$ASAN_SWEEPER" "$TMP/cases/sim1_npi9.cec2" "$TMP/cases/bad.ceh2" \
    --sim-words abc 2>/dev/null; then
  echo "FAIL: non-numeric --sim-words should fail" >&2
  exit 1
fi
echo "PASS: ASan+UBSan --sim-words 1 & CLI validation"

echo "== [7/7] Test K4 OP_EQUIV_SIM (k=1..12), CEX bailout, K1 tick-cap & K7 n_out =="
timeout 60 python3 -B - "$ROOT" "$TMP/k4_cases" "$ASAN_SWEEPER" "$CEC_CLI" <<'PY'
import pathlib, struct, subprocess, sys

root = pathlib.Path(sys.argv[1])
out_dir = pathlib.Path(sys.argv[2])
sweeper = sys.argv[3]
cec_cli = sys.argv[4]
out_dir.mkdir(parents=True, exist_ok=True)
sys.path.insert(0, str(root / "tools" / "cec"))
import aig2cec2 as a2c
import test_aig_fixtures as tf

parse_ceh2, enc_ceh2 = tf.parse_ceh2, tf.enc_ceh2

def run_cli(prob_p, hint_p, extra=None):
    cmd = [cec_cli, str(prob_p), str(hint_p)] + (extra or [])
    return subprocess.run(cmd, check=False, stdout=subprocess.PIPE,
                          stderr=subprocess.PIPE, text=True)

# 1. Direct k = 1 OP_EQUIV_SIM check + k = 1 CEX via sweeper
p_k1 = out_dir / "sim_k1.cec2"
h_k1 = out_dir / "sim_k1.ceh2"
p_k1.write_bytes(a2c.encode_cec2(1, [(2, 2)], [(4, 2)]))
h_k1.write_bytes(enc_ceh2([
    (1, (3,)),                # OP_STRASH stop=3
    (6, (2, 2, 0, 1, 0, 1)),  # OP_EQUIV_SIM target=2, ref=2, flags=0, cut=[1], cone=[]
    (4, (0,)),                # OP_OUTPUT_SAT cone=[]
]))
r1 = run_cli(p_k1, h_k1)
assert r1.returncode == 20, f"k=1 equiv expected rc=20, got {r1.returncode}: {r1.stderr}"

p_k1_sat = out_dir / "sim_k1_sat.cec2"
h_k1_sat = out_dir / "sim_k1_sat.ceh2"
p_k1_sat.write_bytes(a2c.encode_cec2(1, [(2, 2)], [(4, 3)]))
subprocess.run([sweeper, str(p_k1_sat), str(h_k1_sat), "-q"], check=True)
assert any(t == 5 for t, _ in parse_ceh2(h_k1_sat.read_bytes())), "expected OP_CEX_PI for k=1"
r1s = run_cli(p_k1_sat, h_k1_sat)
assert r1s.returncode == 10, f"k=1 sat expected rc=10, got {r1s.returncode}"

# 2. Equivalent cut tests k = 2..12 (explicitly exercising k = 2..12 incl. 6, 7, 8, 12)
for k in range(2, 13):
    gk = tf.Aig(k, simplify=False)
    pis = [gk.pi(i) for i in range(k)]
    if k == 2:
        lhs, rhs = gk.mk_and(pis[0], gk.mk_or(pis[0], pis[1])), pis[0]
    else:
        lhs = gk.xor_tree(pis, alt=False, rev=False)
        rhs = gk.xor_tree(pis, alt=True, rev=True)
    prob_p = out_dir / f"sim_k{k}.cec2"
    hint_p = out_dir / f"sim_k{k}.ceh2"
    prob_p.write_bytes(a2c.encode_cec2(k, gk.gates, [(lhs, rhs)]))
    subprocess.run([sweeper, str(prob_p), str(hint_p),
                    "--merge-budget", "0", "--out-budget", "0", "-q"], check=True)
    recs = parse_ceh2(hint_p.read_bytes())
    sim_recs = [w for t, w in recs if t == 6]
    assert sim_recs, f"k={k}: expected OP_EQUIV_SIM record, got tags={[t for t, _ in recs]}"
    assert any(w[3] == k for w in sim_recs), (
        f"k={k}: expected cut width {k}, got {[w[3] for w in sim_recs]}"
    )
    res = run_cli(prob_p, hint_p)
    assert res.returncode == 20, f"k={k}: expected rc=20, got {res.returncode}: {res.stderr}"

# 3. Rare 1-in-4096 bug over k=12 cut caught by OP_EQUIV_SIM CexPi (CDCL budget=0!)
g12 = tf.Aig(12, simplify=False)
pis12 = [g12.pi(i) for i in range(12)]
lhs12 = g12.xor_tree(pis12, alt=False, rev=False)
rhs12 = g12.xor_tree(pis12, alt=True, rev=True)
cond12 = pis12[0] ^ ((0xAAA >> 0) & 1 ^ 1)
for idx in range(1, 12):
    lit = pis12[idx] ^ (((0xAAA >> idx) & 1) ^ 1)
    cond12 = g12.mk_and(cond12, lit)
bug12 = g12.mk_xor(rhs12, cond12, alt=False)
p_cex12 = out_dir / "sim_k12_cex.cec2"
h_cex12 = out_dir / "sim_k12_cex.ceh2"
p_cex12.write_bytes(a2c.encode_cec2(12, g12.gates, [(lhs12, bug12)]))
subprocess.run([sweeper, str(p_cex12), str(h_cex12), "--sim-words", "1",
                "--merge-budget", "0", "--out-budget", "0", "-q"], check=True)
recs12 = parse_ceh2(h_cex12.read_bytes())
assert [t for t, _ in recs12] == [5], f"expected OP_CEX_PI only, got {[t for t, _ in recs12]}"
r_cex12 = run_cli(p_cex12, h_cex12)
assert r_cex12.returncode == 10, f"k=12 cex expected rc=10, got {r_cex12.returncode}"

# 4. --sim-max-cut 0 fallback & --kitten-tick-cap 2048 encoding on k=8
p_k8 = out_dir / "sim_k8.cec2"
h_k8_sat = out_dir / "sim_k8_sat.ceh2"
subprocess.run([sweeper, str(p_k8), str(h_k8_sat),
                "--sim-max-cut", "0", "--kitten-tick-cap", "2048", "-q"], check=True)
recs8 = parse_ceh2(h_k8_sat.read_bytes())
assert all(t != 6 for t, _ in recs8), "--sim-max-cut 0 should emit zero OP_EQUIV_SIM"
sat_recs8 = [w for t, w in recs8 if t == 2]
assert sat_recs8 and all(w[2] == (2048 << 1) for w in sat_recs8), (
    f"expected OP_EQUIV_SAT flags==4096, got {[w[2] for w in sat_recs8]}"
)
r8_sat = run_cli(p_k8, h_k8_sat)
assert r8_sat.returncode == 20, f"k=8 tick-cap fallback expected rc=20, got {r8_sat.returncode}"

# 5. K7 large-output sanity (n_out = 70000 > 65536)
n_out_k7 = 70000
p_k7 = out_dir / "k7_70k.cec2"
h_k7 = out_dir / "k7_70k.ceh2"
p_k7.write_bytes(
    struct.pack("<5I", 0x32434543, 2, 2, 1, n_out_k7)
    + struct.pack("<2I", 2, 4)
    + struct.pack("<2I", 6, 6) * n_out_k7
)
subprocess.run([sweeper, str(p_k7), str(h_k7), "-q"], check=True)
r_k7 = run_cli(p_k7, h_k7, ["--work-mb", "256"])
assert r_k7.returncode == 20, f"K7 n_out=70000 expected rc=20, got {r_k7.returncode}: {r_k7.stderr}"
PY

for bad_opt in "--sim-max-cut 13" "--sim-max-cut abc" \
               "--kitten-tick-cap 1048577" "--kitten-tick-cap abc"; do
  # shellcheck disable=SC2086
  if "$ASAN_SWEEPER" "$TMP/cases/sim1_npi9.cec2" "$TMP/cases/bad.ceh2" $bad_opt 2>/dev/null; then
    echo "FAIL: invalid option '$bad_opt' should fail" >&2
    exit 1
  fi
done
echo "PASS: K4 OP_EQUIV_SIM (k=1..12), CEX bailout, K1 tick-cap & K7 n_out=70000"

echo "== test_cec_tools.sh: ALL PASSED =="
