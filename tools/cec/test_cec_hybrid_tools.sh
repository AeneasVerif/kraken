#!/usr/bin/env bash
# Self-contained smoke + ASan/UBSan test suite for hybrid arithmetic CEC tools:
#   1. Builds `cec_hyb_gen` (release -O3 and ASan+UBSan) via tools/cec/Makefile.
#   2. Generates general-purpose wide multiplier & MAC miters (w = 16, 32, 64:
#      array vs Wallace/CSA, array vs radix-4 Booth, MAC-fused, mid-circuit muxed
#      multiplier) + nonequivalent multiplier mutants + non-multiplier adders.
#   3. Verifies `cec_hyb_gen` detects word bundles, proves `arisca::solve_aig`
#      Miter OK, emits structurally valid CEH2 (`OP_EQUIV_ART_CUT` tag=3 and
#      `OP_EQUIV_ART_CUT_AUX` tag=8), replays CEH2 invariants matching
#      `Cec/Src/ArtBridge.lean`, and catches mutants via fast `OP_CEX_PI` bailout.
#   4. Tests `--art-cut-spec`, `--no-art-cut` A/B behavior, `cec_hyb_cli.c` strict
#      C99 compilation, and `cec_shard.py --hybrid` smart per-shard dispatch.
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
cd "$ROOT"

TMP="$(mktemp -d "${TMPDIR:-/tmp}/cec-hyb-test.XXXXXX")"
cleanup() {
  rm -rf "$TMP"
}
trap cleanup EXIT

HYB_GEN="${HYB_GEN:-$TMP/build/cec_hyb_gen}"
ASAN_HYB_GEN="$TMP/asan_build/cec_hyb_gen"

echo "== [1/5] Build cec_hyb_gen (release + ASan/UBSan) and check cec_hyb_cli.c C99 =="
timeout 120 make -C "$ROOT/tools/cec" -j4 BUILD="$TMP/build" "$TMP/build/cec_hyb_gen"
timeout 120 make -C "$ROOT/tools/cec" -j4 BUILD="$TMP/asan_build" \
  CXXFLAGS="-std=c++20 -O1 -g -Wall -Wextra -Werror -fsanitize=address,undefined" \
  "$TMP/asan_build/cec_hyb_gen"

cat >"$TMP/hyb_stub.c" <<'C'
#include <stdint.h>
uint64_t cec_check_bytes_hybrid(const uint8_t *prob_ptr, uint64_t prob_len,
                                const uint8_t *hints_ptr, uint64_t hints_len,
                                const void *vm_ctx, const void *hd) {
  (void)prob_ptr; (void)prob_len; (void)hints_ptr; (void)hints_len;
  (void)vm_ctx; (void)hd;
  return 20ULL;
}
C
timeout 30 gcc -std=c99 -O2 -Wall -Wextra -Werror \
  "$ROOT/tools/cec/cec_hyb_cli.c" "$TMP/hyb_stub.c" -o "$TMP/cec_hyb_cli_stub"
timeout 30 "$TMP/cec_hyb_cli_stub" -h >/dev/null
bash -n "$ROOT/tools/cec/build_cec_cli.sh" "$ROOT/tools/cec/build_cec_hyb_cli.sh"
timeout 15 bash "$ROOT/tools/cec/build_cec_hyb_cli.sh" -h >/dev/null
timeout 15 bash "$ROOT/tools/cec/build_cec_hyb_cli.sh" --arch x64 --dry-run >"$TMP/hyb_dry_x64.txt"
grep -q 'HybEmitData' "$TMP/hyb_dry_x64.txt"
timeout 15 bash "$ROOT/tools/cec/build_cec_hyb_cli.sh" --arch arm64 --debug --wasm "$TMP/mock.wasm" --dry-run \
  >"$TMP/hyb_dry_arm64.txt" 2>/dev/null
grep -q 'emitArm64DebugAsm' "$TMP/hyb_dry_arm64.txt"
if [ "${TEST_BUILD_HYB_CLI:-0}" = "1" ] && [ -z "${CEC_HYB_CLI:-}" ]; then
  timeout 900 bash "$ROOT/tools/cec/build_cec_hyb_cli.sh" -o "$TMP/cec_hyb_cli"
  export CEC_HYB_CLI="$TMP/cec_hyb_cli"
fi

echo "== [2/5] Generate general-purpose multiplier/MAC/mid-circuit miters & mutants =="
mkdir -p "$TMP/cases"
timeout 60 python3 -B - "$ROOT" "$TMP" <<'PY'
import pathlib, shutil, subprocess, sys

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

    def mk_xor(self, a: int, b: int) -> int:
        return self.mk_and(self.mk_and(a, b) ^ 1, self.mk_and(a ^ 1, b ^ 1) ^ 1)

    def mk_ha(self, a: int, b: int) -> tuple[int, int]:
        return self.mk_xor(a, b), self.mk_and(a, b)

    def mk_fa(self, a: int, b: int, c: int) -> tuple[int, int]:
        p = self.mk_xor(a, b)
        s = self.mk_xor(p, c)
        cout = self.mk_or(self.mk_and(a, b), self.mk_and(p, c))
        return s, cout

    def mk_mux(self, sel: int, t: int, f: int) -> int:
        return self.mk_or(self.mk_and(sel, t), self.mk_and(sel ^ 1, f))

    def mk_mux_xor(self, sel: int, t: int, f: int) -> int:
        return self.mk_xor(f, self.mk_and(sel, self.mk_xor(t, f)))

def add_ripple(g: Aig, xs: list[int], ys: list[int], c: int = 0) -> list[int]:
    out = []
    for x, y in zip(xs, ys):
        s, c = g.mk_fa(x, y, c)
        out.append(s)
    return out

def add_cla(g: Aig, xs: list[int], ys: list[int], c: int = 0) -> list[int]:
    w = len(xs)
    sums = []
    for off in range(0, w, 4):
        blk = min(4, w - off)
        ps = [g.mk_or(xs[off + j], ys[off + j]) for j in range(blk)]
        gs = [g.mk_and(xs[off + j], ys[off + j]) for j in range(blk)]
        cs = [c]
        for j in range(blk):
            term = c
            for k in range(j, -1, -1):
                term = g.mk_and(ps[k], term)
            cur_g = gs[j]
            for m in range(j):
                acc = gs[m]
                for k in range(j, m, -1):
                    acc = g.mk_and(ps[k], acc)
                cur_g = g.mk_or(cur_g, acc)
            cs.append(g.mk_or(cur_g, term))
        for j in range(blk):
            sums.append(g.mk_xor(g.mk_xor(xs[off + j], ys[off + j]), cs[j]))
        c = cs[blk]
    return sums

def mul_array(g: Aig, xs: list[int], ys: list[int], out_w: int, bug_bit: int = -1) -> list[int]:
    w = len(xs)
    acc = [0] * out_w
    for i in range(w):
        c = 0
        for j in range(w):
            if i + j >= out_w:
                break
            pp = g.mk_and(xs[i], ys[j])
            if bug_bit >= 0 and i == w - 1 and j == bug_bit:
                pp ^= 1
            s, c = g.mk_fa(acc[i + j], pp, c)
            acc[i + j] = s
        if i + w < out_w:
            acc[i + w] = c
    return acc

def mul_wallace(g: Aig, xs: list[int], ys: list[int], out_w: int) -> list[int]:
    cols: list[list[int]] = [[] for _ in range(out_w)]
    for i, x in enumerate(xs):
        for j, y in enumerate(ys):
            if i + j < out_w:
                cols[i + j].append(g.mk_and(x, y))
    while any(len(c) > 2 for c in cols):
        nxt: list[list[int]] = [[] for _ in range(out_w)]
        for k in range(out_w):
            col = cols[k]
            idx = 0
            while idx + 3 <= len(col):
                s, c = g.mk_fa(col[idx], col[idx + 1], col[idx + 2])
                nxt[k].append(s)
                if k + 1 < out_w:
                    nxt[k + 1].append(c)
                idx += 3
            while idx + 2 <= len(col):
                s, c = g.mk_ha(col[idx], col[idx + 1])
                nxt[k].append(s)
                if k + 1 < out_w:
                    nxt[k + 1].append(c)
                idx += 2
            while idx < len(col):
                nxt[k].append(col[idx])
                idx += 1
        cols = nxt
    v0 = [cols[k][0] if len(cols[k]) >= 1 else 0 for k in range(out_w)]
    v1 = [cols[k][1] if len(cols[k]) >= 2 else 0 for k in range(out_w)]
    return add_cla(g, v0, v1)

def mul_booth_r4(g: Aig, xs: list[int], ys: list[int], out_w: int, bug: bool = False) -> list[int]:
    n = len(xs)
    # Unsigned radix-4 Booth over zero-extended multiplier `ys`:
    # pairs (y_{2k+1}, y_{2k}, y_{2k-1}) with y_{-1}=0, y_{>=n}=0.
    cols: list[list[int]] = [[] for _ in range(out_w)]
    ext_y = [0] + ys + [0, 0]
    for k in range(0, n + 1, 2):
        ym = ext_y[k]
        y0 = ext_y[k + 1]
        yp = ext_y[k + 2]
        # neg = yp; one = y0 ^ ym; two = (yp & ~y0 & ~ym) | (~yp & y0 & ym)
        neg = yp
        one = g.mk_xor(y0, ym)
        two = g.mk_or(g.mk_and(yp, g.mk_and(y0 ^ 1, ym ^ 1)),
                      g.mk_and(yp ^ 1, g.mk_and(y0, ym)))
        if bug and k == 2:
            two = 0
        pp_row = []
        for i in range(n + 1):
            xi = xs[i] if i < n else 0
            xm = xs[i - 1] if i > 0 else 0
            mag = g.mk_or(g.mk_and(one, xi), g.mk_and(two, xm))
            bit = g.mk_xor(mag, neg)
            pp_row.append(bit)
        for i, bit in enumerate(pp_row):
            if k + i < out_w:
                cols[k + i].append(bit)
        if k < out_w:
            cols[k].append(neg)
        # Unsigned n-bit Booth row: when neg=1, (~mag)+1 yields 2^(k+n+1) - 2^k*mag;
        # subtract neg * 2^(k+n+1) mod 2^out_w by adding neg at bits [k+n+1 .. out_w-1].
        if k + n + 1 < out_w:
            for j in range(k + n + 1, out_w):
                cols[j].append(neg)

    while any(len(c) > 2 for c in cols):
        nxt: list[list[int]] = [[] for _ in range(out_w)]
        for k in range(out_w):
            col = cols[k]
            idx = 0
            while idx + 3 <= len(col):
                s, c = g.mk_fa(col[idx], col[idx + 1], col[idx + 2])
                nxt[k].append(s)
                if k + 1 < out_w:
                    nxt[k + 1].append(c)
                idx += 3
            while idx + 2 <= len(col):
                s, c = g.mk_ha(col[idx], col[idx + 1])
                nxt[k].append(s)
                if k + 1 < out_w:
                    nxt[k + 1].append(c)
                idx += 2
            while idx < len(col):
                nxt[k].append(col[idx])
                idx += 1
        cols = nxt
    v0 = [cols[k][0] if len(cols[k]) >= 1 else 0 for k in range(out_w)]
    v1 = [cols[k][1] if len(cols[k]) >= 2 else 0 for k in range(out_w)]
    return add_cla(g, v0, v1)

def emit_mul_case(name: str, w: int, out_w: int, kind: str) -> None:
    n_pi = 2 * w + (out_w if kind == "mac" else (1 + out_w if kind == "mux" else 0))
    g = Aig(n_pi)
    xs = [g.pi(i) for i in range(w)]
    ys = [g.pi(w + i) for i in range(w)]
    o0 = mul_array(g, xs, ys, out_w)
    if kind == "wallace":
        o1 = mul_wallace(g, xs, ys, out_w)
    elif kind == "booth":
        o1 = mul_booth_r4(g, xs, ys, out_w)
    elif kind == "booth_bug":
        o1 = mul_booth_r4(g, xs, ys, out_w, bug=True)
    elif kind == "mac":
        cs = [g.pi(2 * w + i) for i in range(out_w)]
        o0 = add_ripple(g, o0, cs)
        o1 = add_cla(g, mul_booth_r4(g, xs, ys, out_w), cs)
    elif kind == "mux":
        sel = g.pi(2 * w)
        ds = [g.pi(2 * w + 1 + i) for i in range(out_w)]
        m1 = mul_booth_r4(g, xs, ys, out_w)
        o0 = [g.mk_mux(sel, a, d) for a, d in zip(o0, ds)]
        o1 = [g.mk_mux(sel, b, d) for b, d in zip(m1, ds)]
    elif kind == "pp_bug":
        o1 = mul_array(g, xs, ys, out_w, bug_bit=w // 2)
    else:
        raise ValueError(kind)
    (tmp / "cases" / f"{name}.cec2").write_bytes(
        a2c.encode_cec2(g.n_pi, g.gates, list(zip(o0, o1)))
    )

emit_mul_case("mul_wallace_16", 16, 32, "wallace")
emit_mul_case("mul_booth_16", 16, 32, "booth")
emit_mul_case("mul_booth_32", 32, 64, "booth")
emit_mul_case("mul_wallace_64", 64, 64, "wallace")
emit_mul_case("mac_fused_16", 16, 32, "mac")
emit_mul_case("mid_mul_mux_16", 16, 32, "mux")
emit_mul_case("mul_bug_pp_16", 16, 32, "pp_bug")
emit_mul_case("mul_bug_booth_32", 32, 64, "booth_bug")

# Non-multiplier 64-bit adder (Pass 1 closes with art_cuts=0)
ga = Aig(128)
xa = [ga.pi(i) for i in range(64)]
ya = [ga.pi(64 + i) for i in range(64)]
(tmp / "cases" / "add_eq_64.cec2").write_bytes(
    a2c.encode_cec2(ga.n_pi, ga.gates, list(zip(add_ripple(ga, xa, ya), add_cla(ga, xa, ya))))
)

# Mixed shard case: [add_eq_64 (64 bits) ++ mul_wallace_16 (32 bits)]
gm = Aig(128 + 32)
xm = [gm.pi(i) for i in range(64)]
ym = [gm.pi(64 + i) for i in range(64)]
ax = [gm.pi(128 + i) for i in range(16)]
ay = [gm.pi(128 + 16 + i) for i in range(16)]
add_outs = list(zip(add_ripple(gm, xm, ym), add_cla(gm, xm, ym)))
mul_outs = list(zip(mul_array(gm, ax, ay, 32), mul_wallace(gm, ax, ay, 32)))
(tmp / "cases" / "mixed_add_mul.cec2").write_bytes(
    a2c.encode_cec2(gm.n_pi, gm.gates, add_outs + mul_outs)
)

# (a) mul_muxed_operands_32 & (d) mutant:
# Differently-synthesized forwarding tag comparators + 4:1 muxes + sign-extension feeding 32-bit multiplier.
def emit_muxed_operands_case(name: str, bug: bool = False) -> None:
    # Inputs: 4x24-bit operand A banks, 4x24-bit operand B banks, 4-bit src/dst tags (6x4=24), is_signed
    w_in = 24
    g = Aig(4 * w_in + 4 * w_in + 24 + 1)
    a_banks = [[g.pi(b * w_in + i) for i in range(w_in)] for b in range(4)]
    b_banks = [[g.pi(4 * w_in + b * w_in + i) for i in range(w_in)] for b in range(4)]
    tags = [[g.pi(8 * w_in + t * 4 + k) for k in range(4)] for t in range(6)]
    is_signed = g.pi(8 * w_in + 24)

    def eq_tree(u: list[int], v: list[int]) -> int:
        bits = [g.mk_or(g.mk_and(ui, vi), g.mk_and(ui ^ 1, vi ^ 1)) for ui, vi in zip(u, v)]
        return g.mk_and(g.mk_and(bits[0], bits[1]), g.mk_and(bits[2], bits[3]))

    def eq_chain(u: list[int], v: list[int]) -> int:
        # Different associativity & De Morgan polarity so WorkingAig does not strash them directly.
        d = [g.mk_xor(ui, vi) for ui, vi in zip(u, v)]
        return g.mk_or(g.mk_or(g.mk_or(d[0], d[1]), d[2]), d[3]) ^ 1

    sa0_l = eq_tree(tags[0], tags[1])
    sa1_l = eq_tree(tags[0], tags[2])
    sb0_l = eq_tree(tags[3], tags[4])
    sb1_l = eq_tree(tags[3], tags[5])

    sa0_r = eq_chain(tags[0], tags[1])
    sa1_r = eq_chain(tags[0], tags[2])
    sb0_r = eq_chain(tags[3], tags[4])
    sb1_r = eq_chain(tags[3], tags[5])

    # LHS: AOI/AND-OR 2:1 mux tree + mux-based sign extension to 32 bits
    def mux4_aoi(s1: int, s0: int, d0: int, d1: int, d2: int, d3: int) -> int:
        return g.mk_mux(s1, g.mk_mux(s0, d2, d3), g.mk_mux(s0, d0, d1))

    # RHS: XOR-based 4:1 mux tree + AND-based sign extension (with optional mutant bug)
    def mux4_xor(s1: int, s0: int, d0: int, d1: int, d2: int, d3: int) -> int:
        return g.mk_mux_xor(s1, g.mk_mux_xor(s0, d2, d3), g.mk_mux_xor(s0, d0, d1))

    al24 = [mux4_aoi(sa1_l, sa0_l, a_banks[0][i], a_banks[1][i], a_banks[2][i], a_banks[3][i]) for i in range(w_in)]
    bl24 = [mux4_aoi(sb1_l, sb0_l, b_banks[0][i], b_banks[1][i], b_banks[2][i], b_banks[3][i]) for i in range(w_in)]
    sext_al = g.mk_mux(is_signed, al24[w_in - 1], 0)
    sext_bl = g.mk_mux(is_signed, bl24[w_in - 1], 0)
    al32 = al24 + [sext_al] * (32 - w_in)
    bl32 = bl24 + [sext_bl] * (32 - w_in)

    ar24 = [mux4_xor(sa1_r, sa0_r, a_banks[0][i], a_banks[1][i], a_banks[2][i], a_banks[3][i]) for i in range(w_in)]
    br24 = [mux4_xor(sb1_r, sb0_r, b_banks[0][i], b_banks[1][i], b_banks[2][i], b_banks[3][i]) for i in range(w_in)]
    if bug:
        ar24[7] ^= 1
    sext_ar = g.mk_and(is_signed, ar24[w_in - 1])
    sext_br = g.mk_and(is_signed, br24[w_in - 1])
    ar32 = ar24 + [sext_ar] * (32 - w_in)
    br32 = br24 + [sext_br] * (32 - w_in)

    o0 = mul_array(g, al32, bl32, 32)
    o1 = mul_booth_r4(g, ar32, br32, 32)
    (tmp / "cases" / f"{name}.cec2").write_bytes(
        a2c.encode_cec2(g.n_pi, g.gates, list(zip(o0, o1)))
    )

emit_muxed_operands_case("mul_muxed_operands_32", bug=False)
emit_muxed_operands_case("mul_muxed_operands_32_bug", bug=True)

# (b) mul_nibble_reordered_32: 4-bit nibble-reversed output ordering [3,2,1,0, 7,6,5,4, ...]
gn = Aig(32)
xn = [gn.pi(i) for i in range(16)]
yn = [gn.pi(16 + i) for i in range(16)]
n0 = mul_array(gn, xn, yn, 32)
n1 = mul_booth_r4(gn, xn, yn, 32)
nib_perm = [off + (3 - k) for off in range(0, 32, 4) for k in range(4)]
(tmp / "cases" / "mul_nibble_reordered_32.cec2").write_bytes(
    a2c.encode_cec2(gn.n_pi, gn.gates, [(n0[i], n1[i]) for i in nib_perm])
)

# (c) mul_two_lanes_32: 64-output miter with two independent 32-bit multipliers (interleaved)
gt = Aig(64)
x0t = [gt.pi(i) for i in range(16)]
y0t = [gt.pi(16 + i) for i in range(16)]
x1t = [gt.pi(32 + i) for i in range(16)]
y1t = [gt.pi(48 + i) for i in range(16)]
l0_a = mul_array(gt, x0t, y0t, 32)
l0_b = mul_booth_r4(gt, x0t, y0t, 32)
l1_a = mul_array(gt, x1t, y1t, 32)
l1_b = mul_wallace(gt, x1t, y1t, 32)
interleaved_outs = []
for i in range(32):
    interleaved_outs.append((l0_a[i], l0_b[i]))
    interleaved_outs.append((l1_a[i], l1_b[i]))
(tmp / "cases" / "mul_two_lanes_32.cec2").write_bytes(
    a2c.encode_cec2(gt.n_pi, gt.gates, interleaved_outs)
)

# (c2) mul_two_lanes_shared_32: 64-output miter with two 32-bit multipliers sharing one operand + select
gs = Aig(1 + 16 + 16 + 16 + 16)
sel_s = gs.pi(0)
sa = [gs.pi(1 + i) for i in range(16)]
sb_alt = [gs.pi(17 + i) for i in range(16)]
sc0 = [gs.pi(33 + i) for i in range(16)]
sc1 = [gs.pi(49 + i) for i in range(16)]
# Shared muxed operand A (tests both pre-ART sweep + multi-lane splitting)
sa_l = [gs.mk_mux(sel_s, sa[i], sb_alt[i]) for i in range(16)]
sa_r = [gs.mk_mux_xor(sel_s, sa[i], sb_alt[i]) for i in range(16)]
s0_a = mul_array(gs, sa_l, sc0, 32)
s0_b = mul_booth_r4(gs, sa_r, sc0, 32)
s1_a = mul_array(gs, sa_l, sc1, 32)
s1_b = mul_wallace(gs, sa_r, sc1, 32)
(tmp / "cases" / "mul_two_lanes_shared_32.cec2").write_bytes(
    a2c.encode_cec2(gs.n_pi, gs.gates, list(zip(s0_a, s0_b)) + list(zip(s1_a, s1_b)))
)

def build_wide_sel_pair(g: Aig, sel_pis: list[int]) -> tuple[int, int]:
    """Build two differently-synthesized 30-PI combinational selector cones (sel_L, sel_R)."""
    assert len(sel_pis) == 30
    # Spec cone: pairwise eq/threshold + tree reduction (with 4-PI sub-trees).
    def eq4_l(a: list[int], b: list[int]) -> int:
        bits = [g.mk_or(g.mk_and(u, v), g.mk_and(u ^ 1, v ^ 1)) for u, v in zip(a, b)]
        return g.mk_and(g.mk_and(bits[0], bits[1]), g.mk_and(bits[2], bits[3]))

    def eq4_r(a: list[int], b: list[int]) -> int:
        d = [g.mk_xor(u, v) for u, v in zip(a, b)]
        return g.mk_or(g.mk_or(g.mk_or(d[0], d[1]), d[2]), d[3]) ^ 1

    c0_l = eq4_l(sel_pis[0:4], sel_pis[4:8])
    c1_l = eq4_l(sel_pis[8:12], sel_pis[12:16])
    c2_l = g.mk_or(g.mk_and(sel_pis[16], sel_pis[17]), g.mk_xor(sel_pis[18], sel_pis[19]))
    par_l = sel_pis[20]
    for p in sel_pis[21:30]:
        par_l = g.mk_xor(par_l, p)
    sel_l = g.mk_or(g.mk_and(g.mk_or(c0_l, c1_l), c2_l), par_l)

    c0_r = eq4_r(sel_pis[0:4], sel_pis[4:8])
    c1_r = eq4_r(sel_pis[8:12], sel_pis[12:16])
    # De Morgan rewrite of (s16 & s17) | (s18 ^ s19)
    c2_r = g.mk_and(g.mk_and(sel_pis[16], sel_pis[17]) ^ 1,
                    g.mk_xor(sel_pis[18], sel_pis[19]) ^ 1) ^ 1
    par_r = sel_pis[29]
    for p in reversed(sel_pis[20:29]):
        par_r = g.mk_xor(p, par_r)
    sel_r = g.mk_and(g.mk_and(g.mk_and(c0_r ^ 1, c1_r ^ 1) ^ 1, c2_r) ^ 1, par_r ^ 1) ^ 1
    return sel_l, sel_r

# (d) mul_hold_mux_wide_sel_32 (+ mutant):
# 32-bit multiplier wrapped behind an outer 2:1 hold mux with 30-PI selector cone,
# shared feedback/hold branch, sibling non-arithmetic POs, and spec gates strictly < impl gates.
def emit_hold_mux_wide_sel_32(name: str, bug: bool = False) -> None:
    # 30 sel + 32 xs + 32 ys + 32 hold + 16 sibling = 142 PIs
    g2 = Aig(30 + 32 + 32 + 32 + 16)
    sel_pis = [g2.pi(i) for i in range(30)]
    xs = [g2.pi(30 + i) for i in range(32)]
    ys = [g2.pi(62 + i) for i in range(32)]
    hold = [g2.pi(94 + i) for i in range(32)]
    sib_a = [g2.pi(126 + i) for i in range(8)]
    sib_b = [g2.pi(134 + i) for i in range(8)]

    def build_sel_l() -> int:
        def eq4_l(a: list[int], b: list[int]) -> int:
            bits = [g2.mk_or(g2.mk_and(u, v), g2.mk_and(u ^ 1, v ^ 1)) for u, v in zip(a, b)]
            return g2.mk_and(g2.mk_and(bits[0], bits[1]), g2.mk_and(bits[2], bits[3]))
        c0 = eq4_l(sel_pis[0:4], sel_pis[4:8])
        c1 = eq4_l(sel_pis[8:12], sel_pis[12:16])
        c2 = g2.mk_or(g2.mk_and(sel_pis[16], sel_pis[17]), g2.mk_xor(sel_pis[18], sel_pis[19]))
        par = sel_pis[20]
        for p in sel_pis[21:30]:
            par = g2.mk_xor(par, p)
        return g2.mk_or(g2.mk_and(g2.mk_or(c0, c1), c2), par)

    def build_sel_r() -> int:
        def eq4_r(a: list[int], b: list[int]) -> int:
            d = [g2.mk_xor(u, v) for u, v in zip(a, b)]
            return g2.mk_or(g2.mk_or(g2.mk_or(d[0], d[1]), d[2]), d[3]) ^ 1
        c0 = eq4_r(sel_pis[0:4], sel_pis[4:8])
        c1 = eq4_r(sel_pis[8:12], sel_pis[12:16])
        c2 = g2.mk_and(g2.mk_and(sel_pis[16], sel_pis[17]) ^ 1,
                       g2.mk_xor(sel_pis[18], sel_pis[19]) ^ 1) ^ 1
        par = sel_pis[29]
        for p in reversed(sel_pis[20:29]):
            par = g2.mk_xor(p, par)
        return g2.mk_and(g2.mk_and(g2.mk_and(c0 ^ 1, c1 ^ 1) ^ 1, c2) ^ 1, par ^ 1) ^ 1

    # Spec side first
    sel_l = build_sel_l()
    mul_l = mul_array(g2, xs, ys, 32)
    ol_mul = [g2.mk_mux(sel_l, m, h) for m, h in zip(mul_l, hold)]
    sib_add_l = add_ripple(g2, sib_a, sib_b)
    sib_mux_l = [g2.mk_mux(sel_l, s, hold[i]) for i, s in enumerate(sib_add_l)]
    sib_flag_l = g2.mk_or(sib_add_l[0], sib_add_l[7])

    # Impl side second (note: ol_mul < mul_r, AND inverted selector with XOR mux!)
    sel_r = build_sel_r()
    mul_r = mul_booth_r4(g2, xs, ys, 32, bug=bug)
    or_mul = [g2.mk_mux_xor(sel_r ^ 1, h, m) for m, h in zip(mul_r, hold)]
    sib_add_r = add_cla(g2, sib_a, sib_b)
    sib_mux_r = [g2.mk_mux_xor(sel_r ^ 1, hold[i], s) for i, s in enumerate(sib_add_r)]
    sib_flag_r = g2.mk_and(sib_add_r[0] ^ 1, sib_add_r[7] ^ 1) ^ 1

    outs = list(zip(ol_mul, or_mul)) + list(zip(sib_mux_l, sib_mux_r)) + [(sib_flag_l, sib_flag_r)]
    (tmp / "cases" / f"{name}.cec2").write_bytes(a2c.encode_cec2(g2.n_pi, g2.gates, outs))

emit_hold_mux_wide_sel_32("mul_hold_mux_wide_sel_32", bug=False)
emit_hold_mux_wide_sel_32("mul_hold_mux_wide_sel_32_bug", bug=True)

# (e) mul_four_lanes_hold_mux_32:
# 4x32-bit multiplier lanes sharing a 30-PI outer hold-mux selector + shuffled/nibble-reversed
# PO indices + 64 non-arithmetic sibling POs, with all spec gates < impl gates.
def emit_four_lanes_hold_mux_32() -> None:
    # 30 sel + 4*(16+16+32) + 64 sib = 350 PIs
    g = Aig(30 + 4 * 64 + 64)
    sel_pis = [g.pi(i) for i in range(30)]
    lanes = []
    off = 30
    for _ in range(4):
        xs = [g.pi(off + i) for i in range(16)]
        ys = [g.pi(off + 16 + i) for i in range(16)]
        hold = [g.pi(off + 32 + i) for i in range(32)]
        lanes.append((xs, ys, hold))
        off += 64
    sib_x = [g.pi(off + i) for i in range(32)]
    sib_y = [g.pi(off + 32 + i) for i in range(32)]

    sel_l, sel_r = build_wide_sel_pair(g, sel_pis)

    # Spec cones
    spec_lanes = []
    for xs, ys, hold in lanes:
        m = mul_array(g, xs, ys, 32)
        spec_lanes.append([g.mk_mux(sel_l, a, h) for a, h in zip(m, hold)])
    sib_add_l = add_ripple(g, sib_x, sib_y)
    sib_xor_l = [g.mk_mux(sel_l, g.mk_xor(sx, sy), sx) for sx, sy in zip(sib_x, sib_y)]

    # Impl cones (alternating Booth r4 and Wallace + CLA, commuted/XOR muxes)
    impl_lanes = []
    for li, (xs, ys, hold) in enumerate(lanes):
        m = mul_booth_r4(g, xs, ys, 32) if (li % 2 == 0) else mul_wallace(g, xs, ys, 32)
        if li % 2 == 0:
            impl_lanes.append([g.mk_mux(sel_r ^ 1, h, b) for b, h in zip(m, hold)])
        else:
            impl_lanes.append([g.mk_mux_xor(sel_r, b, h) for b, h in zip(m, hold)])
    sib_add_r = add_cla(g, sib_x, sib_y)
    sib_xor_r = [g.mk_mux_xor(sel_r ^ 1, sx, g.mk_xor(sx, sy)) for sx, sy in zip(sib_x, sib_y)]

    # Nibble-reverse each lane and interleave/shuffle with the 64 non-arithmetic sibling POs.
    nib = [k0 + (3 - k1) for k0 in range(0, 32, 4) for k1 in range(4)]
    lane_pairs = [[(spec_lanes[li][b], impl_lanes[li][b]) for b in nib] for li in range(4)]
    sib_pairs = list(zip(sib_add_l, sib_add_r)) + list(zip(sib_xor_l, sib_xor_r))

    outs = []
    # Interleave 2 sibling POs + 1 bit from each of the 4 lanes in rotated order
    for i in range(32):
        outs.append(sib_pairs[2 * i])
        for li in range(4):
            outs.append(lane_pairs[(li + i) % 4][i])
        outs.append(sib_pairs[2 * i + 1])

    (tmp / "cases" / "mul_four_lanes_hold_mux_32.cec2").write_bytes(
        a2c.encode_cec2(g.n_pi, g.gates, outs)
    )

emit_four_lanes_hold_mux_32()

# (f) mul_high_half_dropped_msb_32:
# Arbitrarily shuffled 32-bit product (array vs radix-4 Booth) where MSBs drop in
# functional simulation support, verifying monotonic `(pi_supp, coi_gates, depth)`
# `_struct` ordering recovers exact LSB->MSB order without relying on fixed perms.
gh = Aig(32)
xh = [gh.pi(i) for i in range(16)]
yh = [gh.pi(16 + i) for i in range(16)]
h0 = mul_array(gh, xh, yh, 32)
h1 = mul_booth_r4(gh, xh, yh, 32)
shuf_perm = list(range(32))
# Deterministic permutation (neither asc, desc, nib4, byte8, nor half16)
shuf_perm[0:16] = [3, 0, 2, 1, 7, 4, 6, 5, 11, 8, 10, 9, 15, 12, 14, 13]
shuf_perm[16:32] = [31, 18, 29, 16, 27, 20, 25, 22, 23, 24, 21, 26, 19, 28, 17, 30]
(tmp / "cases" / "mul_high_half_dropped_msb_32.cec2").write_bytes(
    a2c.encode_cec2(gh.n_pi, gh.gates, [(h0[i], h1[i]) for i in shuf_perm])
)

# (g) trivial_w2_no_art: degenerate w=2 bundle (cut <= 2) must be skipped by ART detection (art_cuts=0)
gt2 = Aig(2)
tx0, tx1 = gt2.pi(0), gt2.pi(1)
tl0 = gt2.mk_xor(tx0, tx1)
tr0 = gt2.mk_or(gt2.mk_and(tx0, tx1 ^ 1), gt2.mk_and(tx0 ^ 1, tx1))
tl1 = gt2.mk_and(tx0, tx1)
tr1 = gt2.mk_or(tx0 ^ 1, tx1 ^ 1) ^ 1
(tmp / "cases" / "trivial_w2_no_art.cec2").write_bytes(
    a2c.encode_cec2(gt2.n_pi, gt2.gates, [(tl0, tr0), (tl1, tr1)])
)

# (h) mul_hold_mux_eq_low_mixed_pol_32 (+ mutant):
# Exercises Bug 1 (eq0 && eq1 low bits [0..3] must still peel to preserve w=32),
# Bug 2 (impl targets have mixed odd polarities so orient=1 fails -> orient=0 +
# outer-mux promotion for d1l < ol < d1r), and Bug 4 (fast Pass-2 sibling probe).
def emit_hold_mux_eq_low_mixed_pol_32(name: str, bug: bool = False) -> None:
    # 30 sel + 16 xs + 16 ys + 32 hold + 16 sibling = 110 PIs
    g3 = Aig(30 + 16 + 16 + 32 + 16)
    sel_pis = [g3.pi(i) for i in range(30)]
    xs = [g3.pi(30 + i) for i in range(16)]
    ys = [g3.pi(46 + i) for i in range(16)]
    hold = [g3.pi(62 + i) for i in range(32)]
    sib_a = [g3.pi(94 + i) for i in range(8)]
    sib_b = [g3.pi(102 + i) for i in range(8)]
    sel_l, sel_r = build_wide_sel_pair(g3, sel_pis)

    # Spec cones + outer hold muxes emitted first (`d1l < ol_mul`).
    mul_l = mul_array(g3, xs, ys, 32)
    ol_mul = [g3.mk_mux(sel_l, m, h) for m, h in zip(mul_l, hold)]
    sib_add_l = add_ripple(g3, sib_a, sib_b)
    sib_mux_l = [g3.mk_mux(sel_l, s, hold[i]) for i, s in enumerate(sib_add_l)]

    # Impl cones emitted AFTER `ol_mul` (`ol_mul < d1r`):
    # - bits [0..3] use structurally identical array gates (Pass-1 strash + eq0 && eq1)
    # - mixed_bits force odd root literal polarity `(nd << 1) | 1` via `(v & x0) | (v & ~x0)`
    arr_low4 = mul_array(g3, xs, ys, 4)
    booth_r = mul_booth_r4(g3, xs, ys, 32, bug=bug)
    mixed_bits = {5, 7, 11, 14, 17, 21, 25, 29}
    mul_r = []
    for j in range(32):
        v = arr_low4[j] if (j < 4 and not bug) else booth_r[j]
        if j in mixed_bits:
            v = g3.mk_or(g3.mk_and(v, xs[0]), g3.mk_and(v, xs[0] ^ 1))
        mul_r.append(v)
    or_mul = [g3.mk_mux_xor(sel_r ^ 1, hold[j], mul_r[j]) for j in range(32)]
    sib_add_r = add_cla(g3, sib_a, sib_b)
    sib_mux_r = [g3.mk_mux_xor(sel_r ^ 1, hold[i], s) for i, s in enumerate(sib_add_r)]

    # Nibble-reverse multiplier outputs so low bits [0..3] sit inside [0..31].
    nib = [off + (3 - k) for off in range(0, 32, 4) for k in range(4)]
    outs = [(ol_mul[j], or_mul[j]) for j in nib] + list(zip(sib_mux_l, sib_mux_r))
    (tmp / "cases" / f"{name}.cec2").write_bytes(a2c.encode_cec2(g3.n_pi, g3.gates, outs))

emit_hold_mux_eq_low_mixed_pol_32("mul_hold_mux_eq_low_mixed_pol_32", bug=False)
emit_hold_mux_eq_low_mixed_pol_32("mul_hold_mux_eq_low_mixed_pol_32_bug", bug=True)

# (i) mul_high_coi_func1_msb_34:
# Signed-16 x unsigned-16 -> 34-bit product where MSBs [32, 33] depend functionally on
# only 1 cut input (`xs[15]`) across random patterns while keeping large structural
# support (`pi_supp=32`) and COI (`coi_gates >> 256`). Must NOT trigger `out_multi_lsb`.
gs34 = Aig(32)
xs16 = [gs34.pi(i) for i in range(16)]
ys16 = [gs34.pi(16 + i) for i in range(16)]
xs34 = xs16 + [xs16[15]] * 18
ys34 = ys16 + [0] * 18
s0_34 = mul_array(gs34, xs34, ys34, 34)
s1_34 = mul_booth_r4(gs34, xs34, ys34, 34)
nib34 = [off + (3 - k) for off in range(0, 32, 4) for k in range(4)] + [32, 33]
(tmp / "cases" / "mul_high_coi_func1_msb_34.cec2").write_bytes(
    a2c.encode_cec2(gs34.n_pi, gs34.gates, [(s0_34[i], s1_34[i]) for i in nib34])
)

# (j) mul_hold_mux_promoted_34 (+ mutant):
# Signed-17 x signed-17 -> 34-bit product wrapped behind an outer 2:1 hold mux with
# 30-PI selector, spec gates < impl gates, and mixed impl polarities (requires outer-mux promote).
def emit_hold_mux_promoted_34(name: str, bug: bool = False) -> None:
    nw = 17
    g4 = Aig(30 + 2 * nw + 34 + 16)
    sel_pis = [g4.pi(i) for i in range(30)]
    xs = [g4.pi(30 + i) for i in range(nw)]
    ys = [g4.pi(30 + nw + i) for i in range(nw)]
    hold = [g4.pi(30 + 2 * nw + i) for i in range(34)]
    sib_a = [g4.pi(30 + 2 * nw + 34 + i) for i in range(8)]
    sib_b = [g4.pi(30 + 2 * nw + 42 + i) for i in range(8)]
    sel_l, sel_r = build_wide_sel_pair(g4, sel_pis)

    xs34 = xs + [xs[nw - 1]] * (34 - nw)
    ys34 = ys + [ys[nw - 1]] * (34 - nw)
    mul_l = mul_array(g4, xs34, ys34, 34)
    ol_mul = [g4.mk_mux(sel_l, m, h) for m, h in zip(mul_l, hold)]
    sib_add_l = add_ripple(g4, sib_a, sib_b)
    sib_mux_l = [g4.mk_mux(sel_l, s, hold[i]) for i, s in enumerate(sib_add_l)]

    booth_r = mul_booth_r4(g4, xs34, ys34, 34, bug=bug)
    mixed_bits = {4, 7, 11, 15, 19, 23, 27, 31}
    mul_r = []
    for j in range(34):
        v = booth_r[j]
        if j in mixed_bits:
            v = g4.mk_or(g4.mk_and(v, xs[0]), g4.mk_and(v, xs[0] ^ 1))
        mul_r.append(v)
    or_mul = [g4.mk_mux_xor(sel_r ^ 1, hold[j], mul_r[j]) for j in range(34)]
    sib_add_r = add_cla(g4, sib_a, sib_b)
    sib_mux_r = [g4.mk_mux_xor(sel_r ^ 1, hold[i], s) for i, s in enumerate(sib_add_r)]

    outs = [(ol_mul[j], or_mul[j]) for j in nib34] + list(zip(sib_mux_l, sib_mux_r))
    (tmp / "cases" / f"{name}.cec2").write_bytes(a2c.encode_cec2(g4.n_pi, g4.gates, outs))

emit_hold_mux_promoted_34("mul_hold_mux_promoted_34", bug=False)
emit_hold_mux_promoted_34("mul_hold_mux_promoted_34_bug", bug=True)

# (k) 4-lane 32/34-bit peeled hold-mux bundles with d1l < ol < d1r < or_
# (exercises OP_RE_STRASH tag=7 for both identical AND-OR muxes and mixed AND-OR/XOR muxes).
def emit_four_lanes_hold_mux_32_34(name: str, mixed_outer: bool, bug: bool = False) -> None:
    lane_specs = [(16, 32), (17, 34), (17, 34), (16, 32)]
    total_bits = sum(w for _, w in lane_specs)
    total_ops = sum(2 * nw + w for nw, w in lane_specs)
    g5 = Aig(30 + total_ops)
    sel_pis = [g5.pi(i) for i in range(30)]
    lanes = []
    off = 30
    for nw, w in lane_specs:
        xs = [g5.pi(off + i) for i in range(nw)]
        ys = [g5.pi(off + nw + i) for i in range(nw)]
        hold = [g5.pi(off + 2 * nw + i) for i in range(w)]
        lanes.append((nw, w, xs, ys, hold))
        off += 2 * nw + w

    sel_l, sel_r = build_wide_sel_pair(g5, sel_pis)
    # Force sel_l == sel_r on impl side with inverted polarity when identical muxes are used,
    # keeping d1l < ol < d1r < or_.
    spec_lanes = []
    for nw, w, xs, ys, hold in lanes:
        xs_e = xs + [xs[nw - 1]] * (w - nw)
        ys_e = ys + [ys[nw - 1]] * (w - nw)
        m = mul_array(g5, xs_e, ys_e, w)
        spec_lanes.append([g5.mk_mux(sel_l, mv, h) for mv, h in zip(m, hold)])

    impl_lanes = []
    mixed_bits = {4, 9, 14, 19, 25, 30}
    for li, (nw, w, xs, ys, hold) in enumerate(lanes):
        xs_e = xs + [xs[nw - 1]] * (w - nw)
        ys_e = ys + [ys[nw - 1]] * (w - nw)
        bm = mul_booth_r4(g5, xs_e, ys_e, w, bug=(bug and li == 1))
        mr = []
        for j in range(w):
            v = bm[j]
            if j in mixed_bits:
                v = g5.mk_or(g5.mk_and(v, xs[0]), g5.mk_and(v, xs[0] ^ 1))
            mr.append(v)
        if mixed_outer and (li % 2 == 1):
            impl_lanes.append([g5.mk_mux_xor(sel_r ^ 1, hold[j], mr[j]) for j in range(w)])
        elif mixed_outer:
            impl_lanes.append([g5.mk_mux(sel_r ^ 1, hold[j], mr[j]) for j in range(w)])
        else:
            impl_lanes.append([g5.mk_mux(sel_r, mr[j], hold[j]) for j in range(w)])

    outs = []
    for li, (_, w, _, _, _) in enumerate(lanes):
        for j in range(w):
            outs.append((spec_lanes[li][j], impl_lanes[li][j]))
    assert len(outs) == total_bits
    (tmp / "cases" / f"{name}.cec2").write_bytes(a2c.encode_cec2(g5.n_pi, g5.gates, outs))

emit_four_lanes_hold_mux_32_34("mul_four_lanes_identical_hold_mux_32_34", mixed_outer=False)
emit_four_lanes_hold_mux_32_34("mul_four_lanes_mixed_hold_mux_32_34", mixed_outer=True)
emit_four_lanes_hold_mux_32_34("mul_four_lanes_mixed_hold_mux_32_34_bug", mixed_outer=True, bug=True)

# (k2) Two parallel hold-muxed multipliers where lane A verifies via `clean_swept`
# (COI pre-merge with cut >= orig_pi_coi_cnt) and lane B verifies via `swept`
# (muxed operands shrunk from 49 PIs -> 34 cut nodes), testing cross-bundle COI isolation.
def emit_two_lanes_clean_vs_swept_32_34(name: str, bug: bool = False) -> None:
    # 30 sel + (17 + 17 + 34) lane A + (1 + 16 + 16 + 16 + 32) lane B = 179 PIs
    g6 = Aig(30 + (17 + 17 + 34) + (1 + 16 + 16 + 16 + 32))
    off = 0
    sel_pis = [g6.pi(off + i) for i in range(30)]; off += 30
    xa = [g6.pi(off + i) for i in range(17)]; off += 17
    ya = [g6.pi(off + i) for i in range(17)]; off += 17
    hold_a = [g6.pi(off + i) for i in range(34)]; off += 34

    sel_b = g6.pi(off); off += 1
    xb0 = [g6.pi(off + i) for i in range(16)]; off += 16
    xb1 = [g6.pi(off + i) for i in range(16)]; off += 16
    yb = [g6.pi(off + i) for i in range(16)]; off += 16
    hold_b = [g6.pi(off + i) for i in range(32)]; off += 32

    sel_l, sel_r = build_wide_sel_pair(g6, sel_pis)

    # Spec cones + outer hold muxes emitted first (`d1l < ol < d1r`).
    xa_l34 = xa + [xa[16]] * 17
    ya_34 = ya + [ya[16]] * 17
    ma_l = mul_array(g6, xa_l34, ya_34, 34)
    oa_l = [g6.mk_mux(sel_l, m, h) for m, h in zip(ma_l, hold_a)]

    xb_l = [g6.mk_mux(sel_b, xb0[i], xb1[i]) for i in range(16)]
    mb_l = mul_array(g6, xb_l, yb, 32)
    ob_l = [g6.mk_mux(sel_l, m, h) for m, h in zip(mb_l, hold_b)]

    mixed_bits = {4, 9, 14, 19, 25, 30}
    # Lane A impl: De Morgan equivalent rewrite inside COI keeps cut == orig_pi_coi_cnt -> clean_swept.
    alt_xa0 = g6.mk_xor(
        xa[0],
        g6.mk_xor(g6.mk_and(xa[1], ya[1]), g6.mk_or(xa[1] ^ 1, ya[1] ^ 1) ^ 1),
    )
    xa_r = [alt_xa0] + xa[1:]
    xa_r34 = xa_r + [xa_r[16]] * 17
    ma_r_raw = mul_booth_r4(g6, xa_r34, ya_34, 34, bug=bug)
    ma_r = [
        g6.mk_or(g6.mk_and(ma_r_raw[j], xa[0]), g6.mk_and(ma_r_raw[j], xa[0] ^ 1))
        if j in mixed_bits else ma_r_raw[j]
        for j in range(34)
    ]
    oa_r = [g6.mk_mux_xor(sel_r ^ 1, hold_a[j], ma_r[j]) for j in range(34)]

    # Lane B impl: XOR-muxed operand shrinks 49 PIs -> 34 cut nodes via `swept`.
    xb_r = [g6.mk_mux_xor(sel_b, xb0[i], xb1[i]) for i in range(16)]
    mb_r_raw = mul_booth_r4(g6, xb_r, yb, 32)
    mb_r = [
        g6.mk_or(g6.mk_and(mb_r_raw[j], xb0[0]), g6.mk_and(mb_r_raw[j], xb0[0] ^ 1))
        if j in mixed_bits else mb_r_raw[j]
        for j in range(32)
    ]
    ob_r = [g6.mk_mux(sel_r ^ 1, hold_b[j], mb_r[j]) for j in range(32)]

    outs = list(zip(oa_l, oa_r)) + list(zip(ob_l, ob_r))
    (tmp / "cases" / f"{name}.cec2").write_bytes(a2c.encode_cec2(g6.n_pi, g6.gates, outs))

emit_two_lanes_clean_vs_swept_32_34("mul_two_lanes_clean_vs_swept_32_34", bug=False)
emit_two_lanes_clean_vs_swept_32_34("mul_two_lanes_clean_vs_swept_32_34_bug", bug=True)

# (l) C1a/C1c: Relaxed MFFC (shared internal And fanout) + OR-on-HA vanishing pair.
def emit_relaxed_mffc_or_ha_16() -> None:
    w = 16
    g = Aig(2 * w)
    xs = [g.pi(i) for i in range(w)]
    ys = [g.pi(w + i) for i in range(w)]
    o0 = mul_array(g, xs, ys, 2 * w)
    # Variant Wallace where internal HA carries also fan out to redundant OR(s, c) taps.
    cols: list[list[int]] = [[] for _ in range(2 * w)]
    for i, x in enumerate(xs):
        for j, y in enumerate(ys):
            cols[i + j].append(g.mk_and(x, y))
    while any(len(c) > 2 for c in cols):
        nxt: list[list[int]] = [[] for _ in range(2 * w)]
        for k in range(2 * w):
            col = cols[k]
            idx = 0
            while idx + 3 <= len(col):
                s, c = g.mk_fa(col[idx], col[idx + 1], col[idx + 2])
                nxt[k].append(s)
                if k + 1 < 2 * w:
                    nxt[k + 1].append(c)
                idx += 3
            while idx + 2 <= len(col):
                a, b = col[idx], col[idx + 1]
                s, c = g.mk_ha(a, b)
                # Shared fanout on carry/OR-on-HA: `(a | b) ^ (s ^ c)` vanishes cleanly via C1a+C1c.
                or_ab = g.mk_or(a, b)
                van = g.mk_xor(or_ab, g.mk_or(s, c))
                s = g.mk_xor(s, van)
                nxt[k].append(s)
                if k + 1 < 2 * w:
                    nxt[k + 1].append(c)
                idx += 2
            while idx < len(col):
                nxt[k].append(col[idx])
                idx += 1
        cols = nxt
    v0 = [cols[k][0] if len(cols[k]) >= 1 else 0 for k in range(2 * w)]
    v1 = [cols[k][1] if len(cols[k]) >= 2 else 0 for k in range(2 * w)]
    o1 = add_cla(g, v0, v1)
    (tmp / "cases" / "mul_relaxed_mffc_or_ha_16.cec2").write_bytes(
        a2c.encode_cec2(g.n_pi, g.gates, list(zip(o0, o1)))
    )

emit_relaxed_mffc_or_ha_16()

# (m) C2: Fused 4-cut PP + FA (`AdderLut4`, `expl=1`), plus mutant.
def emit_fused_pp_lut4_16(name: str, bug: bool = False) -> None:
    w = 16
    g = Aig(2 * w)
    xs = [g.pi(i) for i in range(w)]
    ys = [g.pi(w + i) for i in range(w)]
    # LHS (`mul_wallace`) creates explicit `x_i & y_j` nodes in RawAig so `AdderLut4` finds `g_lit`,
    # while differing globally from the RHS array so Pass 1 routes through ARiSCA.
    o0 = mul_wallace(g, xs, ys, 2 * w)
    acc = [0] * (2 * w)
    for i in range(w):
        c = 0
        for j in range(w):
            x, y = xs[i], ys[j]
            d = acc[i + j]
            if bug and i == 3 and j == 5:
                d ^= 1
            if i >= 1 and j >= 1 and (i + j) < 2 * w - 1:
                # Re-associated 4-cut XOR3(x & y, d, c) and MAJ(x & y, d, c) without creating `x & y`.
                de = g.mk_xor(d, c)
                t_pos = g.mk_and(g.mk_and(x, de ^ 1), y)
                t_neg = g.mk_or(g.mk_and(x ^ 1, de), g.mk_and(y ^ 1, de))
                s = g.mk_or(t_pos, t_neg)
                d_or_e = g.mk_or(d, c)
                c_maj = g.mk_or(g.mk_and(d, c), g.mk_and(g.mk_and(x, d_or_e), y))
                acc[i + j] = s
                c = c_maj
            else:
                pp = g.mk_and(x, y)
                s, c = g.mk_fa(d, pp, c)
                acc[i + j] = s
        if i + w < 2 * w:
            acc[i + w] = c
    (tmp / "cases" / f"{name}.cec2").write_bytes(
        a2c.encode_cec2(g.n_pi, g.gates, list(zip(o0, acc)))
    )

emit_fused_pp_lut4_16("mul_fused_pp_lut4_16", bug=False)
emit_fused_pp_lut4_16("mul_fused_pp_lut4_16_bug", bug=True)

# (n) Selective cut widening + 256-bit `check_cut_sim_valid` on correlated shared outer cone.
def emit_corr_widen_24() -> None:
    w = 24
    g = Aig(2 * w)
    xs = [g.pi(i) for i in range(w)]
    ys = [g.pi(w + i) for i in range(w)]
    # Shared node `sh = xs[0] ^ ys[0]` enters correlated re-encoded operand pairs `(u ^ sh) ^ sh`.
    sh = g.mk_xor(xs[0], ys[0])
    xs_l = [g.mk_xor(g.mk_xor(xs[k], sh), sh) if k < 6 else xs[k] for k in range(w)]
    xs_r = [g.mk_xor(g.mk_xor(xs[k] ^ 1, sh ^ 1), sh) if k < 6 else xs[k] for k in range(w)]
    o0 = mul_array(g, xs_l, ys, 2 * w)
    o1 = mul_booth_r4(g, xs_r, ys, 2 * w)
    (tmp / "cases" / "mul_corr_widen_24.cec2").write_bytes(
        a2c.encode_cec2(g.n_pi, g.gates, list(zip(o0, o1)))
    )

emit_corr_widen_24()

# (o) Unsigned/mixed Booth MAC (`W4` ratio=100 + `no_tier` schedule coverage).
def emit_mac_booth_w4_16() -> None:
    w = 16
    g = Aig(3 * w + w)
    xs = [g.pi(i) for i in range(w)]
    ys = [g.pi(w + i) for i in range(w)]
    cs = [g.pi(2 * w + i) for i in range(2 * w)]
    m0 = mul_wallace(g, xs, ys, 2 * w)
    m1 = mul_booth_r4(g, xs, ys, 2 * w)
    o0 = add_ripple(g, m0, cs)
    o1 = add_cla(g, m1, cs)
    (tmp / "cases" / "mac_booth_w4_16.cec2").write_bytes(
        a2c.encode_cec2(g.n_pi, g.gates, list(zip(o0, o1)))
    )

emit_mac_booth_w4_16()

# Upper-half shifted-product `(x * z) >> W` miters with Brent-Kung `$lcu` DCE (`OP_EQUIV_ART_CUT_AUX`, tag=8)
def add_lcu_bk(g: Aig, v0: list[int], v1: list[int]) -> list[int]:
    n = len(v0)
    ps = [g.mk_xor(v0[i], v1[i]) for i in range(n)]
    gs = [g.mk_and(v0[i], v1[i]) for i in range(n)]
    G, P = list(gs), list(ps)
    step = 1
    while step < n:
        for i in range(2 * step - 1, n, 2 * step):
            G[i] = g.mk_or(G[i], g.mk_and(P[i], G[i - step]))
            P[i] = g.mk_and(P[i], P[i - step])
        step *= 2
    step //= 2
    while step >= 1:
        for i in range(3 * step - 1, n, 2 * step):
            G[i] = g.mk_or(G[i], g.mk_and(P[i], G[i - step]))
        step //= 2
    return [ps[0]] + [g.mk_xor(ps[i], G[i - 1]) for i in range(1, n)]

def mul_csa_lcu_upper(g: Aig, xs: list[int], ys: list[int], booth: bool) -> list[int]:
    w = len(xs)
    out_w = 2 * w
    cols: list[list[int]] = [[] for _ in range(out_w)]
    if not booth:
        for i, x in enumerate(xs):
            for j, y in enumerate(ys):
                cols[i + j].append(g.mk_and(x, y))
    else:
        ext_y = [0] + ys + [0, 0]
        for k in range(0, w + 1, 2):
            ym, y0, yp = ext_y[k], ext_y[k + 1], ext_y[k + 2]
            neg = yp
            one = g.mk_xor(y0, ym)
            two = g.mk_or(g.mk_and(yp, g.mk_and(y0 ^ 1, ym ^ 1)),
                          g.mk_and(yp ^ 1, g.mk_and(y0, ym)))
            for i in range(w + 1):
                if k + i >= out_w:
                    break
                xi = xs[i] if i < w else 0
                xm = xs[i - 1] if i > 0 else 0
                mag = g.mk_or(g.mk_and(one, xi), g.mk_and(two, xm))
                cols[k + i].append(g.mk_xor(mag, neg))
            if k < out_w:
                cols[k].append(neg)
            if k + w + 1 < out_w:
                for j in range(k + w + 1, out_w):
                    cols[j].append(neg)
    while any(len(c) > 2 for c in cols):
        nxt: list[list[int]] = [[] for _ in range(out_w)]
        for k in range(out_w):
            col = cols[k]
            idx = 0
            while idx + 3 <= len(col):
                s, c = g.mk_fa(col[idx], col[idx + 1], col[idx + 2])
                nxt[k].append(s)
                if k + 1 < out_w:
                    nxt[k + 1].append(c)
                idx += 3
            while idx + 2 <= len(col):
                s, c = g.mk_ha(col[idx], col[idx + 1])
                nxt[k].append(s)
                if k + 1 < out_w:
                    nxt[k + 1].append(c)
                idx += 2
            while idx < len(col):
                nxt[k].append(col[idx])
                idx += 1
        cols = nxt
    v0 = [cols[k][0] if len(cols[k]) >= 1 else 0 for k in range(out_w)]
    v1 = [cols[k][1] if len(cols[k]) >= 2 else 0 for k in range(out_w)]
    return add_lcu_bk(g, v0, v1)[w:]

def emit_upper_lcu_case(name: str, w: int, bug_mode: str = "") -> None:
    g = Aig(2 * w)
    xs = [g.pi(i) for i in range(w)]
    ys = [g.pi(w + i) for i in range(w)]
    o0 = mul_csa_lcu_upper(g, xs, ys, booth=False)
    o1 = mul_csa_lcu_upper(g, xs, ys, booth=True)
    if bug_mode == "flip0":
        o1[0] ^= 1
    elif bug_mode == "rare":
        cond = 1
        for k in range(w):
            tx = 1 if k in (0, w - 1) else 0
            tz = 1 if k in (0, 1, w - 1) else 0
            cond = g.mk_and(cond, xs[k] if tx else (xs[k] ^ 1))
            cond = g.mk_and(cond, ys[k] if tz else (ys[k] ^ 1))
        o1[0] = g.mk_xor(o1[0], cond)
    # Trim DCE'd lower sum gates via reachability (`clean`) before writing CEC2.
    used: set[int] = set()
    stk = [l >> 1 for l in (*o0, *o1) if l >= 2]
    while stk:
        nd = stk.pop()
        if nd <= g.n_pi or nd in used:
            continue
        used.add(nd)
        l0, l1 = g.gates[nd - (g.n_pi + 1)]
        stk.append(l0 >> 1)
        stk.append(l1 >> 1)
    remap = {i: i for i in range(g.n_pi + 1)}
    cgates: list[tuple[int, int]] = []
    for nd in sorted(used):
        l0, l1 = g.gates[nd - (g.n_pi + 1)]
        remap[nd] = g.n_pi + 1 + len(cgates)
        cgates.append(((remap[l0 >> 1] << 1) | (l0 & 1), (remap[l1 >> 1] << 1) | (l1 & 1)))
    outs = [((remap[a >> 1] << 1) | (a & 1), (remap[b >> 1] << 1) | (b & 1))
            for a, b in zip(o0, o1)]
    (tmp / "cases" / f"{name}.cec2").write_bytes(a2c.encode_cec2(g.n_pi, cgates, outs))

for uw in (16, 24, 32):
    emit_upper_lcu_case(f"mul_upper_lcu_{uw}", uw)
emit_upper_lcu_case("mul_upper_lcu_16_bug", 16, bug_mode="flip0")
emit_upper_lcu_case("mul_upper_lcu_16_rare_bug", 16, bug_mode="rare")

if shutil.which("yosys"):
    ydir = tmp / "yosys_upper"
    ydir.mkdir(parents=True, exist_ok=True)
    for uw, signed_ch, flow, cmd in [
        (16, "u", "bo", "proc; flatten; opt; booth; opt; techmap; aigmap; clean"),
        (16, "s", "sbn", "synth -booth -noabc; techmap; aigmap; clean"),
        (24, "u", "bo", "proc; flatten; opt; booth; opt; techmap; aigmap; clean"),
        (32, "s", "sbn", "synth -booth -noabc; techmap; aigmap; clean"),
    ]:
        sign_kw = "signed " if signed_ch == "s" else ""
        vfile = ydir / f"t1_{uw}{signed_ch}.v"
        vfile.write_text(
            f"module top(input [{uw-1}:0] a, b, c, d, output [{uw-1}:0] y);\n"
            f"  wire {sign_kw}[{uw-1}:0] x = a ^ c;\n"
            f"  wire {sign_kw}[{uw-1}:0] z = b + d;\n"
            f"  wire {sign_kw}[{2*uw-1}:0] p = x * z;\n"
            f"  assign y = p[{2*uw-1}:{uw}];\n"
            f"endmodule\n"
        )
        for tag_f, ycmd in [("orig", "proc; flatten; opt; techmap; aigmap; clean"), (flow, cmd)]:
            aag = ydir / f"t1_{uw}{signed_ch}_{tag_f}.aag"
            subprocess.run(
                ["yosys", "-q", "-p", f"read_verilog {vfile}; hierarchy -top top; {ycmd}; write_aiger -ascii -zinit {aag}"],
                check=True,
            )
        cec2_p = tmp / "cases" / f"yosys_t1_upper_{uw}{signed_ch}_orig_{flow}.cec2"
        subprocess.run(
            ["python3", "-B", str(root / "tools" / "cec" / "aig2cec2.py"),
             "--aig0", str(ydir / f"t1_{uw}{signed_ch}_orig.aag"),
             "--aig1", str(ydir / f"t1_{uw}{signed_ch}_{flow}.aag"),
             "-o", str(cec2_p)],
            check=True,
        )

# PR 3A tests:
# (p1) High-fanout small-cone pre-adder (`b + d` with `is_core_arith` & `supp > 12`, `fanout >= 4`)
def emit_hfo_pre_adder_16(name: str, bug: bool = False) -> None:
    w = 16
    g = Aig(3 * w)
    xs = [g.pi(i) for i in range(w)]
    bs = [g.pi(w + i) for i in range(w)]
    ds = [g.pi(2 * w + i) for i in range(w)]
    z_l = add_ripple(g, bs, ds)
    z_r = add_cla(g, bs, ds)
    if bug:
        z_r[w - 2] ^= 1
    o0 = mul_array(g, xs, z_l, 2 * w)
    o1 = mul_booth_r4(g, xs, z_r, 2 * w)
    (tmp / "cases" / f"{name}.cec2").write_bytes(
        a2c.encode_cec2(g.n_pi, g.gates, list(zip(o0, o1)))
    )

emit_hfo_pre_adder_16("mul_hfo_pre_adder_16", bug=False)
emit_hfo_pre_adder_16("mul_hfo_pre_adder_16_bug", bug=True)

# (p2) No-shrink COI merge + clean-strashed fallback (`PreArtSwept` finds COI merge, cut >= orig_pi_coi_cnt)
def emit_pre_no_shrink_16() -> None:
    w = 16
    g = Aig(2 * w + 2)
    xs = [g.pi(i) for i in range(w)]
    ys = [g.pi(w + i) for i in range(w)]
    s0, s1 = g.pi(2 * w), g.pi(2 * w + 1)
    # Differently-synthesized 2-PI gate merged inside COI while leaving cut >= 2*w.
    tag_l = g.mk_and(s0, s1)
    tag_r = g.mk_or(s0 ^ 1, s1 ^ 1) ^ 1
    xs_l = [g.mk_xor(xs[0], tag_l)] + xs[1:]
    xs_r = [g.mk_xor(xs[0], tag_r)] + xs[1:]
    o0 = mul_array(g, xs_l, ys, 2 * w)
    o1 = mul_booth_r4(g, xs_r, ys, 2 * w)
    (tmp / "cases" / "mul_pre_no_shrink_16.cec2").write_bytes(
        a2c.encode_cec2(g.n_pi, g.gates, list(zip(o0, o1)))
    )

emit_pre_no_shrink_16()

# (p3) Internal multiplier bundle `(p ^ e) + f` (`detect_internal_bundles` + `OP_RE_STRASH`)
def emit_internal_xor_add_16(name: str, bug: bool = False) -> None:
    w = 16
    g = Aig(2 * w + 2 * (2 * w))
    xs = [g.pi(i) for i in range(w)]
    ys = [g.pi(w + i) for i in range(w)]
    es = [g.pi(2 * w + i) for i in range(2 * w)]
    fs = [g.pi(4 * w + i) for i in range(2 * w)]
    p0 = mul_array(g, xs, ys, 2 * w)
    xo0 = [g.mk_xor(p0[i], es[i]) for i in range(2 * w)]
    p1 = mul_booth_r4(g, xs, ys, 2 * w, bug=bug)
    xo1 = [g.mk_xor(p1[i], es[i]) for i in range(2 * w)]
    o0 = add_cla(g, xo0, fs)
    o1 = add_cla(g, xo1, fs)
    (tmp / "cases" / f"{name}.cec2").write_bytes(
        a2c.encode_cec2(g.n_pi, g.gates, list(zip(o0, o1)))
    )

emit_internal_xor_add_16("mul_internal_xor_add_16", bug=False)
emit_internal_xor_add_16("mul_internal_xor_add_16_bug", bug=True)

# (p4) Minimal-frontier DAG separating two sequential internal multipliers `(a*b ^ e) + (c*d)`
def emit_two_internal_dag_16(name: str, bug: bool = False) -> None:
    w = 16
    g = Aig(4 * w + 2 * w)
    a = [g.pi(i) for i in range(w)]
    b = [g.pi(w + i) for i in range(w)]
    c = [g.pi(2 * w + i) for i in range(w)]
    d = [g.pi(3 * w + i) for i in range(w)]
    es = [g.pi(4 * w + i) for i in range(2 * w)]
    p1_l = mul_array(g, a, b, 2 * w)
    p2_l = mul_array(g, c, d, 2 * w)
    xo0 = [g.mk_xor(p1_l[i], es[i]) for i in range(2 * w)]
    p1_r = mul_booth_r4(g, a, b, 2 * w, bug=bug)
    p2_r = mul_wallace(g, c, d, 2 * w)
    xo1 = [g.mk_xor(p1_r[i], es[i]) for i in range(2 * w)]
    o0 = add_cla(g, xo0, p2_l)
    o1 = add_cla(g, xo1, p2_r)
    (tmp / "cases" / f"{name}.cec2").write_bytes(
        a2c.encode_cec2(g.n_pi, g.gates, list(zip(o0, o1)))
    )

emit_two_internal_dag_16("mul_two_internal_dag_16", bug=False)
emit_two_internal_dag_16("mul_two_internal_dag_16_bug", bug=True)

# (p5) Outer bitwise-XOR peeling `mul(x, y) ^ g` with differently-synthesized multi-gate glue `g`
def emit_outer_xor_peel_16(name: str, bug: bool = False) -> None:
    w = 16
    g = Aig(2 * w + 2 * (2 * w))
    xs = [g.pi(i) for i in range(w)]
    ys = [g.pi(w + i) for i in range(w)]
    u = [g.pi(2 * w + i) for i in range(2 * w)]
    v = [g.pi(4 * w + i) for i in range(2 * w)]
    m0 = mul_array(g, xs, ys, 2 * w)
    m1 = mul_booth_r4(g, xs, ys, 2 * w, bug=bug)
    gl = add_ripple(g, u, v)
    gr = add_cla(g, u, v)
    o0 = [g.mk_xor(m0[i], gl[i]) for i in range(2 * w)]
    o1 = [g.mk_xor(m1[i], gr[i]) for i in range(2 * w)]
    (tmp / "cases" / f"{name}.cec2").write_bytes(
        a2c.encode_cec2(g.n_pi, g.gates, list(zip(o0, o1)))
    )

emit_outer_xor_peel_16("mul_outer_xor_peel_16", bug=False)
emit_outer_xor_peel_16("mul_outer_xor_peel_16_bug", bug=True)

# (p6) Signedness-muxed 16x16 multiplier with 2 control bits collapsing via b_sgn = (~c0) & c1 (34 -> 33 PIs)
def emit_signed_mux_b_sgn_16(name: str, bug: bool = False) -> None:
    w = 16
    g = Aig(2 * w + 2)
    xs = [g.pi(i) for i in range(w)]
    ys = [g.pi(w + i) for i in range(w)]
    c0, c1 = g.pi(2 * w), g.pi(2 * w + 1)
    b_sgn_l = g.mk_and(c0 ^ 1, c1)
    b_sgn_r = g.mk_or(c0, c1 ^ 1) ^ 1
    xs_l = xs + [g.mk_and(b_sgn_l, xs[-1])] * w
    ys_l = ys + [g.mk_and(b_sgn_l, ys[-1])] * w
    xs_r = xs + [g.mk_and(b_sgn_r, xs[-1])] * w
    ys_r = ys + [g.mk_and(b_sgn_r, ys[-1])] * w
    o0 = mul_array(g, xs_l, ys_l, 2 * w)
    o1 = mul_booth_r4(g, xs_r, ys_r, 2 * w, bug=bug)
    (tmp / "cases" / f"{name}.cec2").write_bytes(
        a2c.encode_cec2(g.n_pi, g.gates, list(zip(o0, o1)))
    )

emit_signed_mux_b_sgn_16("mul_signed_mux_b_sgn_16", bug=False)
emit_signed_mux_b_sgn_16("mul_signed_mux_b_sgn_16_bug", bug=True)
PY

echo "== [3/5] Validate cec_hyb_gen + CEH2 ArtBridge invariants + --no-art-cut A/B =="
timeout 300 python3 -u -B - "$HYB_GEN" "$TMP" <<'PY'
import os, pathlib, shutil, struct, subprocess, sys, time

hyb_gen = sys.argv[1]
tmp = pathlib.Path(sys.argv[2])
cec_hyb_cli = os.environ.get("CEC_HYB_CLI", "")
if not cec_hyb_cli and pathlib.Path("/tmp/cec_hyb_cli").is_file():
    cec_hyb_cli = "/tmp/cec_hyb_cli"

def read_cec2(p: pathlib.Path):
    b = p.read_bytes()
    magic, ver, n_pi, n_gates, n_out = struct.unpack_from("<5I", b, 0)
    assert magic == 0x32434543 and ver == 2
    words = struct.unpack_from(f"<{2 * (n_gates + n_out)}I", b, 20)
    gates = [(words[2 * i], words[2 * i + 1]) for i in range(n_gates)]
    off = 2 * n_gates
    outs = [(words[off + 2 * i], words[off + 2 * i + 1]) for i in range(n_out)]
    return n_pi, gates, outs

def validate_ceh2_art_bridge(prob_p: pathlib.Path, ceh2_p: pathlib.Path, expect_art: bool, expect_cex: bool,
                             stats_out: dict | None = None):
    n_pi, gates, outs = read_cec2(prob_p)
    orig_len = n_pi + 1 + len(gates)
    b = ceh2_p.read_bytes()
    magic, n_ops = struct.unpack_from("<2I", b, 0)
    assert magic == 0x32484543
    pos = 8
    cur = n_pi + 1
    subst = [0] + [2 * i for i in range(1, n_pi + 1)] + [0xFFFFFFFF] * len(gates)
    new_gates = []
    ht = {}
    def mk_and(l0: int, l1: int) -> int:
        if l0 == 0 or l1 == 0 or l0 == (l1 ^ 1): return 0
        if l0 == 1 or l0 == l1: return l1
        if l1 == 1: return l0
        if l0 > l1: l0, l1 = l1, l0
        key = (l0, l1)
        if key in ht: return ht[key]
        nid = n_pi + 1 + len(new_gates)
        new_gates.append(key)
        ht[key] = nid * 2
        return nid * 2

    art_widths = []
    art_dims = []
    art_aux_cuts = 0
    re_strash_ops = 0
    re_strash_nodes = 0
    cex_count = 0
    out_count = 0
    for _ in range(n_ops):
        tag, op_len = struct.unpack_from("<2I", b, pos)
        pos += 8
        pl = struct.unpack_from(f"<{op_len // 4}I", b, pos)
        pos += op_len
        if tag == 1:  # OP_STRASH
            assert len(pl) == 1
            stop = pl[0]
            assert cur <= stop <= orig_len
            while cur < stop:
                l0, l1 = gates[cur - (n_pi + 1)]
                subst[cur] = mk_and(subst[l0 >> 1] ^ (l0 & 1), subst[l1 >> 1] ^ (l1 & 1))
                cur += 1
        elif tag == 2:  # OP_EQUIV_SAT
            tgt, ref_lit, flags, n_cone = pl[:4]
            assert len(pl) == 4 + n_cone
            assert n_pi < tgt < cur
            new_len = n_pi + 1 + len(new_gates)
            if flags & 1:
                assert (ref_lit >> 1) < cur
                rw = subst[ref_lit >> 1] ^ (ref_lit & 1)
            else:
                assert (ref_lit >> 1) < new_len
                rw = ref_lit
            prev = n_pi
            for nd in pl[4:]:
                assert prev < nd < new_len
                prev = nd
            subst[tgt] = rw
        elif tag == 3:  # OP_EQUIV_ART_CUT
            w, n_cut, n_cone = pl[:3]
            art_widths.append(w)
            art_dims.append((w, n_cut, n_cone))
            assert 1 <= w <= 128
            assert len(pl) == 3 + 3 * w + n_cut + n_cone
            lhs = pl[3 : 3 + w]
            rhs = pl[3 + w : 3 + 2 * w]
            cut = pl[3 + 2 * w : 3 + 2 * w + n_cut]
            cone = pl[3 + 2 * w + n_cut : 3 + 2 * w + n_cut + n_cone]
            tgts = pl[3 + 2 * w + n_cut + n_cone :]
            new_len = n_pi + 1 + len(new_gates)
            assert n_cut + n_cone < new_len
            mapped = {0}
            for nd in cut:
                assert 0 < nd < new_len and nd not in mapped
                mapped.add(nd)
            prev = n_pi
            for nd in cone:
                assert prev < nd < new_len and nd not in mapped
                l0, l1 = new_gates[nd - (n_pi + 1)]
                assert (l0 >> 1) in mapped and (l1 >> 1) in mapped
                mapped.add(nd)
                prev = nd
            for lit in (*lhs, *rhs):
                assert (lit >> 1) in mapped
            for j in range(w):
                t = tgts[j]
                assert n_pi < t < cur
                assert subst[t] == lhs[j], f"ArtBridge mismatch at bit {j}: subst[{t}]={subst[t]} != lhs={lhs[j]}"
            for j in range(w):
                subst[tgts[j]] = rhs[j]
        elif tag == 4:  # OP_OUTPUT_SAT
            out_count += 1
            for ol, or_ in outs:
                nl = subst[ol >> 1] ^ (ol & 1)
                nr = subst[or_ >> 1] ^ (or_ & 1)
                assert nl == nr, f"expected strash collapse after ART cut, got {nl} != {nr}"
        elif tag == 5:  # OP_CEX_PI
            cex_count += 1
            n_words = pl[0]
            assert len(pl) == 1 + n_words
            pi_bits = [((pl[1 + (k >> 5)] >> (k & 31)) & 1) for k in range(n_pi)]
            ev = [0] + pi_bits + [0] * len(gates)
            for idx, (l0, l1) in enumerate(gates):
                ev[n_pi + 1 + idx] = (ev[l0 >> 1] ^ (l0 & 1)) & (ev[l1 >> 1] ^ (l1 & 1))
            assert any((ev[ol >> 1] ^ (ol & 1)) != (ev[or_ >> 1] ^ (or_ & 1)) for ol, or_ in outs)
        elif tag == 6:  # OP_EQUIV_SIM
            tgt, ref_lit, flags, n_cut, n_cone = pl[:5]
            assert len(pl) == 5 + n_cut + n_cone
            assert n_pi < tgt < cur and n_cut <= 12
            new_len = n_pi + 1 + len(new_gates)
            if flags & 1:
                assert (ref_lit >> 1) < cur
                rw = subst[ref_lit >> 1] ^ (ref_lit & 1)
            else:
                assert (ref_lit >> 1) < new_len
                rw = ref_lit
            prev = 0
            for cnd in pl[5 : 5 + n_cut]:
                assert prev < cnd < new_len
                prev = cnd
            prev = n_pi
            for nd in pl[5 + n_cut :]:
                assert prev < nd < new_len
                prev = nd
            subst[tgt] = rw
        elif tag == 7:  # OP_RE_STRASH
            assert op_len >= 4 and (op_len & 3) == 0
            n_nodes = pl[0]
            assert len(pl) == 1 + n_nodes and n_nodes == ((op_len - 4) >> 2)
            re_strash_ops += 1
            re_strash_nodes += n_nodes
            for g in pl[1:]:
                assert n_pi < g < cur, f"OP_RE_STRASH bad node {g} (n_pi={n_pi}, cur={cur})"
                l0, l1 = gates[g - (n_pi + 1)]
                subst[g] = mk_and(subst[l0 >> 1] ^ (l0 & 1), subst[l1 >> 1] ^ (l1 & 1))
        elif tag == 8:  # OP_EQUIV_ART_CUT_AUX
            w_lo, w_hi, n_cut, n_cone, n_aux = pl[:5]
            art_widths.append(w_hi)
            art_aux_cuts += 1
            assert 1 <= w_hi <= 128 and w_lo <= 128 and (w_lo + w_hi) <= 128
            assert op_len == 20 + 4 * (3 * w_hi + 2 * w_lo + n_cut + n_cone + 2 * n_aux)
            assert len(pl) == 5 + 3 * w_hi + 2 * w_lo + n_cut + n_cone + 2 * n_aux
            off = 5
            lhs = pl[off : off + w_hi]; off += w_hi
            rhs = pl[off : off + w_hi]; off += w_hi
            cut = pl[off : off + n_cut]; off += n_cut
            cone = pl[off : off + n_cone]; off += n_cone
            aux_gates = pl[off : off + 2 * n_aux]; off += 2 * n_aux
            aux_olits = pl[off : off + 2 * w_lo]; off += 2 * w_lo
            tgts = pl[off : off + w_hi]
            new_len = n_pi + 1 + len(new_gates)
            assert n_cut + n_cone < new_len
            mapped = {0}
            for nd in cut:
                assert 0 < nd < new_len and nd not in mapped
                mapped.add(nd)
            prev = n_pi
            for nd in cone:
                assert prev < nd < new_len and nd not in mapped
                l0, l1 = new_gates[nd - (n_pi + 1)]
                assert (l0 >> 1) in mapped and (l1 >> 1) in mapped
                mapped.add(nd)
                prev = nd
            for lit in (*lhs, *rhs):
                assert (lit >> 1) in mapped
            nv_tot = 1 + n_cut + n_cone
            for i in range(n_aux):
                r0, r1 = aux_gates[2 * i], aux_gates[2 * i + 1]
                assert (r0 >> 1) < nv_tot and (r1 >> 1) < nv_tot, f"non-topo aux gate {i}"
                nv_tot += 1
            for ol in aux_olits:
                assert (ol >> 1) < nv_tot, f"OOB aux olit {ol} >= 2*{nv_tot}"
            for j in range(w_hi):
                t = tgts[j]
                assert n_pi < t < cur and subst[t] == lhs[j]
            for j in range(w_hi):
                subst[tgts[j]] = rhs[j]
        else:
            raise AssertionError(f"unexpected tag {tag}")
    assert pos == len(b)
    if expect_cex:
        assert cex_count == 1
    else:
        assert out_count == 1
    if expect_art:
        assert len(art_widths) >= 1
    else:
        assert len(art_widths) == 0
    if stats_out is not None:
        stats_out["re_strash_ops"] = re_strash_ops
        stats_out["re_strash_nodes"] = re_strash_nodes
        stats_out["art_aux_cuts"] = art_aux_cuts
        stats_out["art_dims"] = art_dims
    return art_widths

eq_cases = [
    ("mul_wallace_16", 1),
    ("mul_booth_16", 1),
    ("mul_booth_32", 1),
    ("mul_wallace_64", 1),
    ("mac_fused_16", 1),
    ("mid_mul_mux_16", 1),
    ("mul_muxed_operands_32", 1),
    ("mul_nibble_reordered_32", 1),
    ("mul_two_lanes_32", 2),
    ("mul_two_lanes_shared_32", 2),
    ("mul_hold_mux_wide_sel_32", 1),
    ("mul_four_lanes_hold_mux_32", 4),
    ("mul_high_half_dropped_msb_32", 1),
    ("mul_hold_mux_eq_low_mixed_pol_32", 1),
    ("mul_high_coi_func1_msb_34", 1),
    ("mul_hold_mux_promoted_34", 1),
    ("mul_four_lanes_identical_hold_mux_32_34", 4),
    ("mul_four_lanes_mixed_hold_mux_32_34", 4),
    ("mul_two_lanes_clean_vs_swept_32_34", 2),
    ("mul_relaxed_mffc_or_ha_16", 1),
    ("mul_fused_pp_lut4_16", 1),
    ("mul_corr_widen_24", 1),
    ("mac_booth_w4_16", 1),
    ("mul_hfo_pre_adder_16", 1),
    ("mul_pre_no_shrink_16", 1),
    ("mul_internal_xor_add_16", 1),
    ("mul_two_internal_dag_16", 2),
    ("mul_outer_xor_peel_16", 1),
    ("mul_signed_mux_b_sgn_16", 1),
    ("trivial_w2_no_art", 0),
    ("add_eq_64", 0),
]
for name, min_arts in eq_cases:
    prob = tmp / "cases" / f"{name}.cec2"
    ceh2 = tmp / "cases" / f"{name}.ceh2"
    t0 = time.monotonic()
    res = subprocess.run([hyb_gen, str(prob), str(ceh2)], capture_output=True, text=True, check=True)
    dt = time.monotonic() - t0
    print(res.stdout.strip())
    ceh2_stats = {}
    widths = validate_ceh2_art_bridge(prob, ceh2, expect_art=(min_arts > 0), expect_cex=False,
                                     stats_out=ceh2_stats)
    arts = len(widths)
    assert arts >= min_arts, f"{name}: expected art_cuts >= {min_arts}, got {arts}"
    if name in ("mul_muxed_operands_32", "mul_hold_mux_wide_sel_32", "mul_four_lanes_hold_mux_32",
                "mul_hold_mux_eq_low_mixed_pol_32", "mul_high_coi_func1_msb_34",
                "mul_hold_mux_promoted_34",
                "mul_four_lanes_identical_hold_mux_32_34",
                "mul_four_lanes_mixed_hold_mux_32_34"):
        assert "status=UNSAT_ART_STRASH" in res.stdout, res.stdout
    if name == "mul_hold_mux_eq_low_mixed_pol_32":
        assert widths == [32], f"expected full w=32 (no low-bit truncation), got {widths}"
        assert ceh2_stats["re_strash_ops"] >= 1, ceh2_stats
        assert dt < 10.0, f"mul_hold_mux_eq_low_mixed_pol_32 took {dt:.2f}s >= 10s"
    if name == "mul_high_coi_func1_msb_34":
        assert widths == [34], f"expected full w=34 (no MSB->LSB split), got {widths}"
    if name == "mul_hold_mux_promoted_34":
        assert widths == [34], f"expected full w=34, got {widths}"
        assert ceh2_stats["re_strash_ops"] == 1 and ceh2_stats["re_strash_nodes"] > 0, ceh2_stats
        assert "re_strash=1" in res.stdout, res.stdout
        assert dt < 5.0, f"mul_hold_mux_promoted_34 took {dt:.2f}s >= 5s"
    if name in ("mul_four_lanes_identical_hold_mux_32_34", "mul_four_lanes_mixed_hold_mux_32_34"):
        assert widths == [32, 34, 34, 32], f"{name}: expected [32, 34, 34, 32], got {widths}"
        assert ceh2_stats["re_strash_ops"] == 4 and ceh2_stats["re_strash_nodes"] > 0, ceh2_stats
        assert "re_strash=4" in res.stdout, res.stdout
        assert dt < 25.0, f"{name} took {dt:.2f}s >= 25s"
    if name == "mul_two_lanes_clean_vs_swept_32_34":
        assert "status=UNSAT_ART_STRASH" in res.stdout, res.stdout
        assert widths == [34, 32], f"{name}: expected [34, 32], got {widths}"
        assert ceh2_stats["re_strash_ops"] == 2 and ceh2_stats["re_strash_nodes"] > 0, ceh2_stats
        assert "re_strash=2" in res.stdout, res.stdout
        assert ceh2_stats["art_dims"] == [(34, 34, 6838), (32, 34, 4153)], ceh2_stats
        assert dt < 20.0, f"{name} took {dt:.2f}s >= 20s"
        v_ceh2 = tmp / "cases" / f"{name}_v.ceh2"
        v_res = subprocess.run([hyb_gen, str(prob), str(v_ceh2), "-v"], capture_output=True, text=True, check=True)
        assert "[art] verify_clean tag=po_contig_asc orient=0 w=34 cut=34 cone=6838 -> OK" in v_res.stderr, v_res.stderr
        assert "[art] verify tag=po_contig_asc orient=0 w=32 cut=34 cone=4153 -> OK" in v_res.stderr, v_res.stderr
    if name == "mul_four_lanes_hold_mux_32":
        assert widths == [32, 32, 32, 32], f"expected [32, 32, 32, 32], got {widths}"
        assert dt < 20.0, f"mul_four_lanes_hold_mux_32 took {dt:.2f}s >= 20s"
    if name in ("mul_hfo_pre_adder_16", "mul_pre_no_shrink_16",
                "mul_internal_xor_add_16", "mul_outer_xor_peel_16",
                "mul_signed_mux_b_sgn_16"):
        assert "status=UNSAT_ART_STRASH" in res.stdout, res.stdout
        assert widths == [32], f"{name}: expected [32], got {widths}"
        assert dt < 15.0, f"{name} took {dt:.2f}s >= 15s"
    if name == "mul_two_internal_dag_16":
        assert "status=UNSAT_ART_STRASH" in res.stdout, res.stdout
        assert widths == [32, 32], f"{name}: expected [32, 32], got {widths}"
        assert dt < 20.0, f"{name} took {dt:.2f}s >= 20s"
    if cec_hyb_cli:
        cli_res = subprocess.run([cec_hyb_cli, str(prob), str(ceh2)], capture_output=True, text=True)
        assert cli_res.returncode == 20, (
            f"{name}: cec_hyb_cli replay rc={cli_res.returncode} != 20\n{cli_res.stderr}"
        )
    print(f"PASS {name}: validated CEH2 (art_cuts={arts}, re_strash={ceh2_stats['re_strash_ops']}, widths={widths}, dt={dt:.2f}s)")

# A/B check: --no-art-cut leaves wide hold-muxed multiplier UNKNOWN while --art-cut closes
no_art_hold = tmp / "cases" / "mul_hold_mux_wide_sel_32_noart.ceh2"
res_noart_hold = subprocess.run(
    [hyb_gen, str(tmp / "cases" / "mul_hold_mux_wide_sel_32.cec2"), str(no_art_hold),
     "--no-art-cut", "--out-budget", "2000"],
    capture_output=True, text=True, check=True,
)
assert "status=UNKNOWN" in res_noart_hold.stdout and "art_cuts=0" in res_noart_hold.stdout, res_noart_hold.stdout
print("PASS A/B mul_hold_mux_wide_sel_32 --no-art-cut -> UNKNOWN while --art-cut -> UNSAT_ART_STRASH")

# A/B check: --no-pre-art-sweep fails on mul_muxed_operands_32 while --pre-art-sweep succeeds
no_pre_ceh2 = tmp / "cases" / "mul_muxed_operands_32_nopre.ceh2"
res_nopre = subprocess.run(
    [hyb_gen, str(tmp / "cases" / "mul_muxed_operands_32.cec2"), str(no_pre_ceh2),
     "--no-pre-art-sweep", "--art-timeout-ms", "1500"],
    capture_output=True, text=True, check=True,
)
assert "status=UNKNOWN" in res_nopre.stdout and "art_cuts=0" in res_nopre.stdout, res_nopre.stdout
print("PASS A/B --no-pre-art-sweep -> UNKNOWN while --pre-art-sweep -> UNSAT_ART_STRASH")

# A/B check: high-fanout small-cone pre-adder requires --pre-art-sweep
hfo_nopre_ceh2 = tmp / "cases" / "mul_hfo_pre_adder_16_nopre.ceh2"
res_hfo_nopre = subprocess.run(
    [hyb_gen, str(tmp / "cases" / "mul_hfo_pre_adder_16.cec2"), str(hfo_nopre_ceh2),
     "--no-pre-art-sweep", "--art-timeout-ms", "500"],
    capture_output=True, text=True, check=True,
)
assert "status=UNKNOWN" in res_hfo_nopre.stdout and "art_cuts=0" in res_hfo_nopre.stdout, res_hfo_nopre.stdout
print("PASS A/B mul_hfo_pre_adder_16 --no-pre-art-sweep -> UNKNOWN while --pre-art-sweep -> UNSAT_ART_STRASH")

# A/B check: --no-art-cut leaves wide Booth/Wallace multiplier UNKNOWN
no_art_ceh2 = tmp / "cases" / "mul_booth_32_noart.ceh2"
res_noart = subprocess.run(
    [hyb_gen, str(tmp / "cases" / "mul_booth_32.cec2"), str(no_art_ceh2),
     "--no-art-cut", "--out-budget", "2000"],
    capture_output=True, text=True, check=True,
)
assert "status=UNKNOWN" in res_noart.stdout and "art_cuts=0" in res_noart.stdout, res_noart.stdout
print("PASS A/B --no-art-cut -> UNKNOWN while --art-cut -> UNSAT_ART_STRASH")

# Explicit --art-cut-spec check on mul_wallace_16
spec_file = tmp / "cases" / "mul16.spec"
spec_file.write_text("mul0: " + " ".join(str(i) for i in range(32)) + "\n")
spec_ceh2 = tmp / "cases" / "mul_wallace_16_spec.ceh2"
subprocess.run(
    [hyb_gen, str(tmp / "cases" / "mul_wallace_16.cec2"), str(spec_ceh2), "--art-cut-spec", str(spec_file)],
    capture_output=True, text=True, check=True,
)
validate_ceh2_art_bridge(tmp / "cases" / "mul_wallace_16.cec2", spec_ceh2, expect_art=True, expect_cex=False)
print("PASS --art-cut-spec explicit bundle")

# Pass-2 fast-probe non-hang check: covering only lane 0 of mul_two_lanes_32 via --art-cut-spec
# leaves lane 1 uncovered in Pass 2 and must finish UNKNOWN quickly (< 10s, not stall on 200K).
partial_spec = tmp / "cases" / "two_lanes_p0.spec"
partial_spec.write_text("lane0: " + " ".join(str(2 * i) for i in range(32)) + "\n")
partial_ceh2 = tmp / "cases" / "mul_two_lanes_partial_p2.ceh2"
t_p2 = time.monotonic()
res_p2 = subprocess.run(
    [hyb_gen, str(tmp / "cases" / "mul_two_lanes_32.cec2"), str(partial_ceh2),
     "--art-cut-spec", str(partial_spec)],
    capture_output=True, text=True, check=True,
)
dt_p2 = time.monotonic() - t_p2
assert "status=UNKNOWN" in res_p2.stdout and "art_cuts=1" in res_p2.stdout, res_p2.stdout
assert dt_p2 < 10.0, f"Pass-2 partial-cover took {dt_p2:.2f}s >= 10s"
print(f"PASS Pass-2 fast-probe non-hang (art_cuts=1, status=UNKNOWN, dt={dt_p2:.2f}s)")

# CLI flag smoke tests on w=34 hold-mux promoted case (explicit --no-re-strash exercises promote fallback):
promo34_prob = tmp / "cases" / "mul_hold_mux_promoted_34.cec2"
promo34_flags_ceh2 = tmp / "cases" / "mul_hold_mux_promoted_34_flags.ceh2"
res_promo_flags = subprocess.run(
    [hyb_gen, str(promo34_prob), str(promo34_flags_ceh2),
     "--no-re-strash", "--arisca-max-terms", "500000", "--arisca-promo-ms", "60000",
     "--arisca-promo-max-terms", "2000000", "-v"],
    capture_output=True, text=True, check=True,
)
assert "status=UNSAT_ART_STRASH" in res_promo_flags.stdout and "art_cuts=1" in res_promo_flags.stdout, res_promo_flags.stdout
assert "re_strash=0" in res_promo_flags.stdout, res_promo_flags.stdout
assert "[art] promote" in res_promo_flags.stderr, res_promo_flags.stderr
promo_stats = {}
w_promo = validate_ceh2_art_bridge(promo34_prob, promo34_flags_ceh2, expect_art=True, expect_cex=False,
                                   stats_out=promo_stats)
assert w_promo == [34] and promo_stats["re_strash_ops"] == 0, (w_promo, promo_stats)
print("PASS CLI --no-re-strash + --arisca-max-terms/--arisca-promo-ms/--arisca-promo-max-terms on w=34 mux")

promo34_tiny_ceh2 = tmp / "cases" / "mul_hold_mux_promoted_34_tiny_ms.ceh2"
res_promo_tiny = subprocess.run(
    [hyb_gen, str(promo34_prob), str(promo34_tiny_ceh2),
     "--no-re-strash", "--art-timeout-ms", "500", "--arisca-promo-ms", "1"],
    capture_output=True, text=True, check=True,
)
assert "status=UNKNOWN" in res_promo_tiny.stdout and "art_cuts=0" in res_promo_tiny.stdout, res_promo_tiny.stdout
print("PASS A/B --no-re-strash --arisca-promo-ms 1 -> UNKNOWN while 60000 -> UNSAT_ART_STRASH")

promo34_unb_ceh2 = tmp / "cases" / "mul_hold_mux_promoted_34_unb.ceh2"
res_promo_unb = subprocess.run(
    [hyb_gen, str(promo34_prob), str(promo34_unb_ceh2), "--no-re-strash", "--arisca-promo-ms", "0"],
    capture_output=True, text=True, check=True,
)
assert "status=UNSAT_ART_STRASH" in res_promo_unb.stdout and "art_cuts=1" in res_promo_unb.stdout, res_promo_unb.stdout
print("PASS CLI --no-re-strash --arisca-promo-ms 0 (unbounded promote)")

# Malformed OP_RE_STRASH (tag=7) rejection tests against verified cec_hyb_cli
if cec_hyb_cli:
    mal_prob = tmp / "cases" / "trivial_w2_no_art.cec2"
    n_pi_m, _, _ = read_cec2(mal_prob)
    cur_after_one = n_pi_m + 2
    def mk_malformed_ceh2(payload_ops: bytes) -> pathlib.Path:
        # OP_STRASH(stop = n_pi + 2), then custom payload, then OP_OUTPUT_SAT(0)
        ops = [
            struct.pack("<III", 1, 4, cur_after_one),
            payload_ops,
            struct.pack("<II", 4, 0),
        ]
        p = tmp / "cases" / "malformed_re_strash.ceh2"
        p.write_bytes(struct.pack("<II", 0x32484543, 3) + b"".join(ops))
        return p

    mal_cases = [
        ("op_len<4", struct.pack("<II", 7, 0)),
        ("unaligned_op_len", struct.pack("<II", 7, 6) + b"\x00" * 6),
        ("n_nodes_mismatch", struct.pack("<IIII", 7, 8, 2, n_pi_m + 1)),
        ("g<=n_pi", struct.pack("<IIII", 7, 8, 1, n_pi_m)),
        ("g>=cur", struct.pack("<IIII", 7, 8, 1, cur_after_one)),
    ]
    for label, op_bytes in mal_cases:
        mp = mk_malformed_ceh2(op_bytes)
        cli_res = subprocess.run([cec_hyb_cli, str(mal_prob), str(mp)], capture_output=True, text=True)
        assert cli_res.returncode == 0, (
            f"malformed OP_RE_STRASH ({label}) must fail closed (rc=0), got rc={cli_res.returncode}"
        )
    # Truncated OP_RE_STRASH payload (EOF before op_len bytes)
    trunc_p = tmp / "cases" / "malformed_re_strash_trunc.ceh2"
    trunc_p.write_bytes(struct.pack("<IIIII", 0x32484543, 1, 7, 8, 1))
    cli_trunc = subprocess.run([cec_hyb_cli, str(mal_prob), str(trunc_p)], capture_output=True, text=True)
    assert cli_trunc.returncode == 0, f"truncated OP_RE_STRASH rc={cli_trunc.returncode} != 0"
    print("PASS malformed OP_RE_STRASH rejection on cec_hyb_cli (6 cases fail closed)")

    # Malformed OP_EQUIV_ART_CUT_AUX (tag=8) rejection tests against verified cec_hyb_cli
    def mk_malformed_aux_ceh2(payload_words: list[int], tag_val: int = 8) -> pathlib.Path:
        op_len = 4 * len(payload_words)
        op8 = struct.pack(f"<II{len(payload_words)}I", tag_val, op_len, *payload_words)
        ops = [
            struct.pack("<III", 1, 4, cur_after_one),
            op8,
            struct.pack("<II", 4, 0),
        ]
        p = tmp / "cases" / "malformed_art_aux.ceh2"
        p.write_bytes(struct.pack("<II", 0x32484543, 3) + b"".join(ops))
        return p

    # Base valid structural template for w_lo=1, w_hi=1, n_cut=0, n_cone=0, n_aux=1
    tgt_node = n_pi_m + 1
    mal_aux_cases = [
        ("w_hi==0", [1, 0, 0, 0, 0]),
        ("w_lo+w_hi>128", [65, 64] + [0] * (3 + 3 * 64 + 2 * 65)),
        ("op_len_mismatch", [1, 1, 0, 0, 0, 0, 0]),
        ("non_topo_aux_gate", [1, 1, 0, 0, 1, 0, 0, 2, 0, 0, 0, tgt_node]),
        ("oob_aux_olit", [1, 1, 0, 0, 0, 0, 0, 2, 0, tgt_node]),
    ]
    for label, pwords in mal_aux_cases:
        mp = mk_malformed_aux_ceh2(pwords)
        cli_res = subprocess.run([cec_hyb_cli, str(mal_prob), str(mp)], capture_output=True, text=True)
        assert cli_res.returncode == 0, (
            f"malformed OP_EQUIV_ART_CUT_AUX ({label}) must fail closed (rc=0), got rc={cli_res.returncode}"
        )
    trunc_aux = tmp / "cases" / "malformed_art_aux_trunc.ceh2"
    trunc_aux.write_bytes(struct.pack("<IIIIIIII", 0x32484543, 1, 8, 48, 1, 1, 0, 0))
    cli_trunc_aux = subprocess.run([cec_hyb_cli, str(mal_prob), str(trunc_aux)], capture_output=True, text=True)
    assert cli_trunc_aux.returncode == 0, f"truncated OP_EQUIV_ART_CUT_AUX rc={cli_trunc_aux.returncode} != 0"
    print("PASS malformed OP_EQUIV_ART_CUT_AUX rejection on cec_hyb_cli (6 cases fail closed)")

# Upper-half shifted-product equivalence & CEX/rare-bug tests (OP_EQUIV_ART_CUT_AUX tag=8)
upper_cases = [("mul_upper_lcu_16", 16), ("mul_upper_lcu_24", 24), ("mul_upper_lcu_32", 32)]
if shutil.which("yosys"):
    upper_cases += [
        ("yosys_t1_upper_16u_orig_bo", 16),
        ("yosys_t1_upper_16s_orig_sbn", 16),
        ("yosys_t1_upper_24u_orig_bo", 24),
        ("yosys_t1_upper_32s_orig_sbn", 32),
    ]
for name, uw in upper_cases:
    prob = tmp / "cases" / f"{name}.cec2"
    ceh2 = tmp / "cases" / f"{name}.ceh2"
    res = subprocess.run([hyb_gen, str(prob), str(ceh2)], capture_output=True, text=True, check=True)
    print(res.stdout.strip())
    assert "status=UNSAT_ART_STRASH" in res.stdout, res.stdout
    ustats = {}
    uwidths = validate_ceh2_art_bridge(prob, ceh2, expect_art=True, expect_cex=False, stats_out=ustats)
    assert uwidths == [uw] and ustats["art_aux_cuts"] == 1, (uwidths, ustats)
    if cec_hyb_cli:
        cli_res = subprocess.run([cec_hyb_cli, str(prob), str(ceh2)], capture_output=True, text=True)
        assert cli_res.returncode == 20, (
            f"{name}: cec_hyb_cli replay rc={cli_res.returncode} != 20\n{cli_res.stderr}"
        )
    print(f"PASS {name}: OP_EQUIV_ART_CUT_AUX w={uw} verified")

rare_prob = tmp / "cases" / "mul_upper_lcu_16_rare_bug.cec2"
rare_ceh2 = tmp / "cases" / "mul_upper_lcu_16_rare_bug.ceh2"
res_rare = subprocess.run([hyb_gen, str(rare_prob), str(rare_ceh2)], capture_output=True, text=True, check=True)
print(res_rare.stdout.strip())
assert "status=UNSAT" not in res_rare.stdout and "art_cuts=0" in res_rare.stdout, res_rare.stdout
if cec_hyb_cli:
    cli_rare = subprocess.run([cec_hyb_cli, str(rare_prob), str(rare_ceh2)], capture_output=True, text=True)
    assert cli_rare.returncode != 20, f"rare upper-half bug false accepted! rc={cli_rare.returncode}"
print("PASS mul_upper_lcu_16_rare_bug: 0 false accepts")

# Mutant CEX bailout checks
for name in ("mul_bug_pp_16", "mul_bug_booth_32", "mul_muxed_operands_32_bug",
             "mul_hold_mux_wide_sel_32_bug", "mul_hold_mux_eq_low_mixed_pol_32_bug",
             "mul_hold_mux_promoted_34_bug", "mul_four_lanes_mixed_hold_mux_32_34_bug",
             "mul_two_lanes_clean_vs_swept_32_34_bug",
             "mul_fused_pp_lut4_16_bug", "mul_upper_lcu_16_bug",
             "mul_hfo_pre_adder_16_bug", "mul_internal_xor_add_16_bug",
             "mul_two_internal_dag_16_bug", "mul_outer_xor_peel_16_bug",
             "mul_signed_mux_b_sgn_16_bug"):
    prob = tmp / "cases" / f"{name}.cec2"
    ceh2 = tmp / "cases" / f"{name}.ceh2"
    res = subprocess.run([hyb_gen, str(prob), str(ceh2)], capture_output=True, text=True, check=True)
    print(res.stdout.strip())
    assert "status=SAT_SIM" in res.stdout, res.stdout
    validate_ceh2_art_bridge(prob, ceh2, expect_art=False, expect_cex=True)
    if cec_hyb_cli:
        cli_res = subprocess.run([cec_hyb_cli, str(prob), str(ceh2)], capture_output=True, text=True)
        assert cli_res.returncode == 10, (
            f"{name}: cec_hyb_cli replay rc={cli_res.returncode} != 10\n{cli_res.stderr}"
        )
    print(f"PASS {name}: fast CEX bailout verified")
PY

echo "== [4/5] ASan+UBSan pass on cec_hyb_gen (equivalent + mutant + CLI guards) =="
asan_pids=()
run_asan_bg() {
  timeout 120 "$ASAN_HYB_GEN" "$@" &
  asan_pids+=($!)
}
run_asan_bg "$TMP/cases/mul_wallace_16.cec2" "$TMP/cases/asan_eq16.ceh2"
run_asan_bg "$TMP/cases/mid_mul_mux_16.cec2" "$TMP/cases/asan_mux16.ceh2"
run_asan_bg "$TMP/cases/mul_muxed_operands_32.cec2" "$TMP/cases/asan_muxed32.ceh2"
run_asan_bg "$TMP/cases/mul_nibble_reordered_32.cec2" "$TMP/cases/asan_nib32.ceh2"
for pid in "${asan_pids[@]}"; do
  wait "$pid"
done
asan_pids=()
run_asan_bg "$TMP/cases/mul_hold_mux_wide_sel_32.cec2" "$TMP/cases/asan_hold32.ceh2"
run_asan_bg "$TMP/cases/mul_hold_mux_eq_low_mixed_pol_32.cec2" "$TMP/cases/asan_hold_mix32.ceh2"
run_asan_bg "$TMP/cases/mul_high_coi_func1_msb_34.cec2" "$TMP/cases/asan_msb34.ceh2"
run_asan_bg "$TMP/cases/mul_hold_mux_promoted_34.cec2" "$TMP/cases/asan_promo34.ceh2"
for pid in "${asan_pids[@]}"; do
  wait "$pid"
done
asan_pids=()
run_asan_bg "$TMP/cases/mul_four_lanes_identical_hold_mux_32_34.cec2" "$TMP/cases/asan_4id.ceh2"
run_asan_bg "$TMP/cases/mul_four_lanes_mixed_hold_mux_32_34.cec2" "$TMP/cases/asan_4mix.ceh2"
run_asan_bg "$TMP/cases/mul_two_lanes_clean_vs_swept_32_34.cec2" "$TMP/cases/asan_2clean_swept.ceh2"
run_asan_bg "$TMP/cases/mul_hold_mux_promoted_34.cec2" "$TMP/cases/asan_promo34_fb.ceh2" \
  --no-re-strash --arisca-max-terms 500000 --arisca-promo-ms 60000 --arisca-promo-max-terms 2000000
for pid in "${asan_pids[@]}"; do
  wait "$pid"
done
asan_pids=()
run_asan_bg "$TMP/cases/mul_fused_pp_lut4_16.cec2" "$TMP/cases/asan_lut4_16.ceh2"
run_asan_bg "$TMP/cases/mul_relaxed_mffc_or_ha_16.cec2" "$TMP/cases/asan_mffc16.ceh2"
run_asan_bg "$TMP/cases/mul_corr_widen_24.cec2" "$TMP/cases/asan_widen24.ceh2"
for pid in "${asan_pids[@]}"; do
  wait "$pid"
done
asan_pids=()
timeout 180 "$ASAN_HYB_GEN" "$TMP/cases/mul_hfo_pre_adder_16.cec2" "$TMP/cases/asan_hfo16.ceh2" &
asan_pids+=($!)
timeout 180 "$ASAN_HYB_GEN" "$TMP/cases/mul_pre_no_shrink_16.cec2" "$TMP/cases/asan_noshrink16.ceh2" &
asan_pids+=($!)
timeout 180 "$ASAN_HYB_GEN" "$TMP/cases/mul_outer_xor_peel_16.cec2" "$TMP/cases/asan_xorpeel16.ceh2" &
asan_pids+=($!)
timeout 180 "$ASAN_HYB_GEN" "$TMP/cases/mul_signed_mux_b_sgn_16.cec2" "$TMP/cases/asan_bsgn16.ceh2" &
asan_pids+=($!)
for pid in "${asan_pids[@]}"; do
  wait "$pid"
done
asan_pids=()
timeout 180 "$ASAN_HYB_GEN" "$TMP/cases/mul_internal_xor_add_16.cec2" "$TMP/cases/asan_int16.ceh2" &
asan_pids+=($!)
timeout 180 "$ASAN_HYB_GEN" "$TMP/cases/mul_two_internal_dag_16.cec2" "$TMP/cases/asan_twodag16.ceh2" &
asan_pids+=($!)
for pid in "${asan_pids[@]}"; do
  wait "$pid"
done
timeout 120 "$ASAN_HYB_GEN" "$TMP/cases/mul_internal_xor_add_16_bug.cec2" "$TMP/cases/asan_int16_bug.ceh2"
timeout 120 "$ASAN_HYB_GEN" "$TMP/cases/mul_bug_booth_32.cec2" "$TMP/cases/asan_bug32.ceh2"
timeout 120 "$ASAN_HYB_GEN" "$TMP/cases/mul_hold_mux_promoted_34_bug.cec2" "$TMP/cases/asan_promo34_bug.ceh2"
timeout 120 "$ASAN_HYB_GEN" "$TMP/cases/mul_four_lanes_mixed_hold_mux_32_34_bug.cec2" "$TMP/cases/asan_4mix_bug.ceh2"
# ASan scales default arisca_deadline_ms=3500ms by 8x (28s/call); upper-half miters run up to 4
# standard attempts (~112s) before upper-half reconstruction (~15s), so allow 240s in parallel.
asan_pids=()
timeout 240 "$ASAN_HYB_GEN" "$TMP/cases/mul_upper_lcu_16.cec2" "$TMP/cases/asan_upper16.ceh2" &
asan_pids+=($!)
timeout 240 "$ASAN_HYB_GEN" "$TMP/cases/mul_upper_lcu_32.cec2" "$TMP/cases/asan_upper32.ceh2" &
asan_pids+=($!)
timeout 240 "$ASAN_HYB_GEN" "$TMP/cases/mul_upper_lcu_16_rare_bug.cec2" "$TMP/cases/asan_upper16_rare.ceh2" &
asan_pids+=($!)
for pid in "${asan_pids[@]}"; do
  wait "$pid"
done
for bad_args in \
  "--mode bogus" \
  "--arisca-max-terms 0" \
  "--arisca-max-terms abc" \
  "--arisca-max-terms" \
  "--arisca-promo-ms -1" \
  "--arisca-promo-ms abc" \
  "--arisca-promo-ms" \
  "--arisca-promo-max-terms 0" \
  "--arisca-promo-max-terms abc" \
  "--arisca-promo-max-terms"; do
  # shellcheck disable=SC2086
  if "$ASAN_HYB_GEN" "$TMP/cases/mul_wallace_16.cec2" "$TMP/cases/bad.ceh2" $bad_args 2>/dev/null; then
    echo "FAIL: invalid CLI ($bad_args) should fail" >&2
    exit 1
  fi
done
echo "PASS: ASan+UBSan clean"

echo "== [5/5] Test cec_shard.py --hybrid smart dispatch =="
cat >"$TMP/mock_cec_cli.sh" <<'SH'
#!/usr/bin/env bash
echo "MOCK_CEC_CLI $1" >> "${MOCK_LOG}"
exit 20
SH
cat >"$TMP/mock_hyb_cli.sh" <<'SH'
#!/usr/bin/env bash
echo "MOCK_HYB_CLI $1" >> "${MOCK_LOG}"
exit 20
SH
chmod +x "$TMP/mock_cec_cli.sh" "$TMP/mock_hyb_cli.sh"
export MOCK_LOG="$TMP/dispatch.log"

set +e
timeout 120 python3 -B "$ROOT/tools/cec/cec_shard.py" run \
  "$TMP/cases/mixed_add_mul.cec2" \
  --sweeper "$HYB_GEN" \
  --cec-cli "$TMP/mock_cec_cli.sh" \
  --cec-hyb-cli "$TMP/mock_hyb_cli.sh" \
  --hybrid --art-cut --shard-size 64 --jobs 2 --trim-coi
rc_sh=$?
set -e
[ "$rc_sh" -eq 20 ] || { echo "FAIL: hybrid shard expected rc=20, got $rc_sh" >&2; exit 1; }
grep -q "MOCK_CEC_CLI .*shard_0000.cec2" "$MOCK_LOG" || {
  echo "FAIL: pure adder shard 0 should dispatch to cec_cli" >&2
  cat "$MOCK_LOG" >&2
  exit 1
}
grep -q "MOCK_HYB_CLI .*shard_0001.cec2" "$MOCK_LOG" || {
  echo "FAIL: multiplier shard 1 should dispatch to cec_hyb_cli" >&2
  cat "$MOCK_LOG" >&2
  exit 1
}
echo "PASS: cec_shard.py --hybrid smart dispatch (adder->cec_cli, mul->cec_hyb_cli)"

: > "$MOCK_LOG"
set +e
timeout 120 python3 -B "$ROOT/tools/cec/cec_shard.py" run \
  "$TMP/cases/mixed_add_mul.cec2" \
  --sweeper "$HYB_GEN" \
  --cec-cli "$TMP/mock_cec_cli.sh" \
  --cec-hyb-cli "$TMP/mock_hyb_cli.sh" \
  --hybrid --art-cut --auto-shards --shards 2 --jobs 2 --trim-coi
rc_auto=$?
set -e
[ "$rc_auto" -eq 20 ] || { echo "FAIL: auto-shards hybrid expected rc=20, got $rc_auto" >&2; exit 1; }
grep -q "MOCK_CEC_CLI" "$MOCK_LOG" && grep -q "MOCK_HYB_CLI" "$MOCK_LOG" || {
  echo "FAIL: --auto-shards should separate adder and multiplier into distinct hybrid/plain shards" >&2
  cat "$MOCK_LOG" >&2
  exit 1
}
echo "PASS: cec_shard.py --hybrid --auto-shards (auto COI clusters adder->cec_cli, mul->cec_hyb_cli)"

echo "== test_cec_hybrid_tools.sh: ALL PASSED =="
