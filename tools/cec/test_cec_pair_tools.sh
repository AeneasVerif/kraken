#!/usr/bin/env bash
set -euo pipefail

# End-to-end verification of tools/cec/aig_rmap_gen.py, cec_pair_cli.c, and
# build_cec_pair_cli.sh on combinational L=0 (equiv, CEX, permuted/const PIs,
# malformed input) and sequential L>=1 circuits under strict C99, PROT_NONE
# guard pages, and ASan/UBSan.

ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
TMP="$(mktemp -d "${TMPDIR:-/tmp}/cec-pair-tools-test.XXXXXX")"
trap 'rm -rf "$TMP"' EXIT
mkdir -p "$TMP/aiger" "$TMP/rmap" "$TMP/hints" "$TMP/bin"

echo "== [1/6] Build verified x64 cec_pair_cli (-O2 + ASan/UBSan) =="
ASM_X64="${CEC_PAIR_ASM:-$ROOT/.lake/build/bin/cec_pair_x64.s}"
CLI_O2="$TMP/bin/cec_pair_cli"
CLI_ASAN="$TMP/bin/cec_pair_cli_asan"

if [ ! -s "$ASM_X64" ]; then
  timeout 600 bash "$ROOT/tools/cec/build_cec_pair_cli.sh" \
    --arch x64 -o "$CLI_O2" --save-asm "$ASM_X64"
  timeout 600 bash "$ROOT/tools/cec/build_cec_pair_cli.sh" \
    --arch x64 --debug --emit-asm-only -o "$TMP/bin/cec_pair_debug_x64.s"
  grep -q '\.cfi_startproc' "$TMP/bin/cec_pair_debug_x64.s"
else
  echo "== Using cached certified x64 assembly: $ASM_X64 =="
  timeout 120 cc -std=c99 -O2 -Wall -Wextra -Werror -no-pie \
    "$ROOT/tools/cec/cec_pair_cli.c" "$ASM_X64" -o "$CLI_O2" 2>"$TMP/cc_o2.log" || {
      cat "$TMP/cc_o2.log" >&2
      exit 1
    }
  grep -v -e 'SFrame' "$TMP/cc_o2.log" >&2 || true
fi
timeout 15 bash "$ROOT/tools/cec/build_cec_pair_cli.sh" --arch x64 --debug --dry-run \
  >"$TMP/pair_dry_x64.txt" 2>/dev/null
grep -q 'emitX64DebugAsm' "$TMP/pair_dry_x64.txt"
timeout 15 bash "$ROOT/tools/cec/build_cec_pair_cli.sh" --arch arm64 --debug --dry-run \
  >"$TMP/pair_dry_arm64.txt" 2>/dev/null
grep -q 'emitArm64DebugAsm' "$TMP/pair_dry_arm64.txt"
timeout 120 cc -std=c99 -O2 -Wall -Wextra -Werror -no-pie \
  -fsanitize=address,undefined -fno-omit-frame-pointer -g \
  "$ROOT/tools/cec/cec_pair_cli.c" "$ASM_X64" -o "$CLI_ASAN" 2>"$TMP/cc_asan.log" || {
    cat "$TMP/cc_asan.log" >&2
    exit 1
  }
grep -v -e 'SFrame' "$TMP/cc_asan.log" >&2 || true
grep -q 'cec_check_aiger_pair:' "$ASM_X64"
if [ "${TEST_ARM64_ASM:-0}" = 1 ]; then
  ASM_ARM64="$TMP/bin/cec_pair_arm64.s"
  timeout 600 bash "$ROOT/tools/cec/build_cec_pair_cli.sh" \
    --arch arm64 --emit-asm-only -o "$ASM_ARM64"
  grep -q 'cec_check_aiger_pair:' "$ASM_ARM64"
fi

echo "== [2/6] Synthesize AIGER fixtures (comb L=0, const-PI, seq L=1/L=2, malformed) =="
timeout 30 python3 -B - "$TMP" <<'PY'
import pathlib
import struct
import sys

tmp = pathlib.Path(sys.argv[1])


def enc_uleb(v: int) -> bytes:
    out = bytearray()
    while True:
        b = v & 0x7F
        v >>= 7
        if v:
            out.append(b | 0x80)
        else:
            out.append(b)
            return bytes(out)


def write_aig(
    path: pathlib.Path,
    n_pi: int,
    latches: list[tuple[int, int]],
    outs: list[int],
    ands: list[tuple[int, int]],
    syms: list[str] | None = None,
) -> None:
    M = n_pi + len(latches) + len(ands)
    lines = [f"aig {M} {n_pi} {len(latches)} {len(outs)} {len(ands)}\n".encode("ascii")]
    for nxt, rst in latches:
        if rst == 0:
            lines.append(f"{nxt}\n".encode("ascii"))
        else:
            lines.append(f"{nxt} {rst}\n".encode("ascii"))
    for o in outs:
        lines.append(f"{o}\n".encode("ascii"))
    body = bytearray()
    for idx, (rhs0, rhs1) in enumerate(ands):
        lhs = 2 * (1 + n_pi + len(latches) + idx)
        hi, lo = (rhs0, rhs1) if rhs0 >= rhs1 else (rhs1, rhs0)
        assert lhs > hi >= lo
        body.extend(enc_uleb(lhs - hi))
        body.extend(enc_uleb(hi - lo))
    tail = b""
    if syms:
        tail = ("".join(f"{s}\n" for s in syms) + "c\npair-test\n").encode("ascii")
    path.write_bytes(b"".join(lines) + bytes(body) + tail)


def write_aag(
    path: pathlib.Path,
    n_pi: int,
    latches: list[tuple[int, int]],
    outs: list[int],
    ands: list[tuple[int, int]],
    syms: list[str] | None = None,
) -> None:
    M = n_pi + len(latches) + len(ands)
    lines = [f"aag {M} {n_pi} {len(latches)} {len(outs)} {len(ands)}"]
    lines.extend(str(2 * (1 + i)) for i in range(n_pi))
    for idx, (nxt, rst) in enumerate(latches):
        var_lit = 2 * (1 + n_pi + idx)
        if rst == 0:
            lines.append(f"{var_lit} {nxt}")
        else:
            lines.append(f"{var_lit} {nxt} {rst}")
    lines.extend(str(o) for o in outs)
    for idx, (rhs0, rhs1) in enumerate(ands):
        lhs = 2 * (1 + n_pi + len(latches) + idx)
        lines.append(f"{lhs} {rhs0} {rhs1}")
    if syms:
        lines.extend(syms)
        lines.append("c")
        lines.append("pair-test")
    path.write_text("\n".join(lines) + "\n", encoding="ascii")


def write_cex_hints(path: pathlib.Path, pi_bits: list[int]) -> None:
    n_words = max(1, (len(pi_bits) + 31) // 32)
    words = [0] * n_words
    for idx, bit in enumerate(pi_bits):
        if bit:
            words[idx // 32] |= 1 << (idx % 32)
    payload = struct.pack(f"<{1 + n_words}I", n_words, *words)
    # CEH2 header (8 B) + single op CEC_OP_CEX_PI=5
    hdr = struct.pack("<4I", 0x32484543, 1, 5, len(payload))
    path.write_bytes(hdr + payload)


# 1. Combinational 16-bit ripple vs CLA adder (.aig and .aag)
def build_add16(cla: bool, bug: bool = False):
    next_var = 1 + 33
    ands: list[tuple[int, int]] = []

    def mk_and(a: int, b: int) -> int:
        nonlocal next_var
        if a == 0 or b == 0:
            return 0
        if a == 1:
            return b
        if b == 1:
            return a
        if a == b:
            return a
        if a == (b ^ 1):
            return 0
        lhs = 2 * next_var
        next_var += 1
        ands.append((a, b))
        return lhs

    def mk_or(a: int, b: int) -> int:
        return mk_and(a ^ 1, b ^ 1) ^ 1

    def mk_xor(a: int, b: int) -> int:
        return mk_and(mk_or(a, b), mk_and(a, b) ^ 1)

    xs = [2 * (1 + i) for i in range(16)]
    ys = [2 * (1 + 16 + i) for i in range(16)]
    cin = 2 * (1 + 32)
    outs = []
    c = cin
    if not cla:
        for i in range(16):
            s0 = mk_xor(xs[i], ys[i])
            outs.append(mk_xor(s0, c))
            c = mk_or(mk_and(xs[i], ys[i]), mk_and(c, s0))
    else:
        ps = [mk_xor(xs[i], ys[i]) for i in range(16)]
        gs = [mk_and(xs[i], ys[i]) for i in range(16)]
        for i in range(16):
            outs.append(mk_xor(ps[i], c))
            if bug and i == 15:
                c = mk_and(gs[i], ps[i])
            else:
                c = mk_or(gs[i], mk_and(ps[i], c))
    outs.append(c ^ 1 if bug else c)
    return 33, outs, ands


I_add, o_rip, g_rip = build_add16(cla=False)
_, o_cla, g_cla = build_add16(cla=True, bug=False)
_, o_bug, g_bug = build_add16(cla=True, bug=True)
add_syms = [f"i{i} x{i}" for i in range(16)] + [f"i{16 + i} y{i}" for i in range(16)] + ["i32 cin"]
add_syms += [f"o{i} out{i}" for i in range(17)]
write_aig(tmp / "aiger/add16_rip.aig", I_add, [], o_rip, g_rip)
write_aig(tmp / "aiger/add16_cla.aig", I_add, [], o_cla, g_cla)
write_aig(tmp / "aiger/add16_rip_sym.aig", I_add, [], o_rip, g_rip, syms=add_syms)
write_aig(tmp / "aiger/add16_cla_sym.aig", I_add, [], o_cla, g_cla, syms=add_syms)
write_aag(tmp / "aiger/add16_rip.aag", I_add, [], o_rip, g_rip, syms=add_syms)
write_aag(tmp / "aiger/add16_cla.aag", I_add, [], o_cla, g_cla, syms=add_syms)
write_aig(tmp / "aiger/add16_bug.aig", I_add, [], o_bug, g_bug)
# Carry-out flips when x=0, y=0, cin=0
write_cex_hints(tmp / "hints/add16_bug.ceh2", [0] * 33)

# 2. Const PI + symmetric gates test:
#    gold(a, b, en): if en then (a & b) else 0, vs impl(a, b, en): (a & b)
#    Under --const en=1, gold == impl (rc=20); without const (en=0), CEX (rc=10).
#    lits: a=2, b=4, en=6 -> and0=(2,4)->8, and1=(8,6)->10
write_aig(
    tmp / "aiger/const_gold.aig",
    3,
    [],
    [10],
    [(2, 4), (8, 6)],
    syms=["i0 a", "i1 b", "i2 en", "o0 z"],
)
write_aig(
    tmp / "aiger/const_impl.aig",
    3,
    [],
    [10],
    [(2, 4), (8, 8)],
    syms=["i0 a", "i1 b", "i2 en", "o0 z"],
)
write_cex_hints(tmp / "hints/const_cex.ceh2", [1, 1, 0])

# 3. Symbolic partial specialization via --const a=1:
#    gold(a, b): a & b; impl(a, b): b (var 2 -> lit 4)
#    Under --const a=1: both equal symbolic b -> rc=20; without const: a=0, b=1 -> CEX rc=10.
write_aig(
    tmp / "aiger/perm_gold.aig",
    2,
    [],
    [6],
    [(2, 4)],
    syms=["i0 a", "i1 b"],
)
write_aig(
    tmp / "aiger/perm_impl.aig",
    2,
    [],
    [4],
    [],
    syms=["i0 a", "i1 b"],
)
write_cex_hints(tmp / "hints/perm_cex.ceh2", [0, 1])

# 4. Sequential L=1 accept + mutant CEX
write_aig(tmp / "aiger/seq1_gold.aig", 1, [(6, 0)], [6], [(2, 4)], syms=["i0 x", "l0 s0"])
write_aig(
    tmp / "aiger/seq1_impl.aig", 1, [(8, 0)], [8], [(2, 4), (6, 6)], syms=["i0 x", "l0 s0"]
)
write_aig(tmp / "aiger/seq1_bug.aig", 1, [(2, 0)], [2], [], syms=["i0 x", "l0 s0"])
write_cex_hints(tmp / "hints/seq1_cex.ceh2", [1, 0])

# 5. Sequential L=2 permuted latches by symbol name + extra free latch
#    Gold: l0 state_a = x & state_a, l1 state_b = x | state_b, out = state_a ^ state_b
#    Impl: swapped latch order l0=state_b, l1=state_a, plus extra l2=unused_aux
#    lits in gold: x=2, a=4, b=6
#      g0=(2,4)->8 (x&a)
#      g1=(3,7)->10 (neg(x)|neg(b) negated -> ~10 = 11) => 11 is x|b
#      out = xor(4,6): (a|b) & ~(a&b); ~a&~b is g2=(5,7)->12 so a|b is 13;
#      a&b is g3=(4,6)->14 so ~(a&b) is 15; g4=(15,13)->16
write_aig(
    tmp / "aiger/seq2_gold.aig",
    1,
    [(8, 0), (11, 0)],
    [16],
    [(2, 4), (3, 7), (5, 7), (4, 6), (13, 15)],
    syms=["i0 x", "l0 state_a", "l1 state_b"],
)
#    Impl (.aag for cross-format test): x=2, b=4, a=6, unused=8
#      b_next: (~x & ~b) -> 10, negated -> 11
#      a_next: (x & a) -> 12
#      out = (b|a) & ~(b&a): g2=(5,7)->14 (~ -> 15), g3=(4,6)->16 (~ -> 17), g4=(15,17)->18
write_aag(
    tmp / "aiger/seq2_impl.aag",
    1,
    [(11, 0), (12, 0), (2, 0)],
    [18],
    [(3, 5), (2, 6), (5, 7), (4, 6), (15, 17)],
    syms=["i0 x", "l0 state_b", "l1 state_a", "l2 unused_aux"],
)
write_aig(
    tmp / "aiger/seq2_impl.aig",
    1,
    [(11, 0), (12, 0), (2, 0)],
    [18],
    [(3, 5), (2, 6), (5, 7), (4, 6), (15, 17)],
    syms=["i0 x", "l0 state_b", "l1 state_a", "l2 unused_aux"],
)

# 6. Malformed files
(tmp / "aiger/empty.aig").write_bytes(b"")
(tmp / "aiger/trunc.aig").write_bytes(b"aig 3 2 0 1 1\n6\n\x02")
(tmp / "aiger/bad_hdr.aig").write_bytes(b"aig nope 2 0 1 1\n")
(tmp / "rmap/bad_magic.bin").write_bytes(
    struct.pack("<4I", 0xDEAD0001, 1, 1, 0) + b"\x00\x00\x00\x00"
)
(tmp / "rmap/bad_trunc.bin").write_bytes(struct.pack("<2I", 0x31504D52, 1))
PY

echo "== [3/6] Test aig_rmap_gen.py unit cases & error rejection =="
RMAP_GEN="$ROOT/tools/cec/aig_rmap_gen.py"
timeout 30 python3 -B "$RMAP_GEN" \
  --aig0 "$TMP/aiger/add16_rip.aag" --aig1 "$TMP/aiger/add16_cla.aag" \
  --const cin=0 -o "$TMP/rmap/add16_aag.bin"
timeout 30 python3 -B "$RMAP_GEN" \
  --aig0 "$TMP/aiger/const_gold.aig" --aig1 "$TMP/aiger/const_impl.aig" \
  --const en=1 -o "$TMP/rmap/const_en1.bin"
timeout 30 python3 -B "$RMAP_GEN" \
  --aig0 "$TMP/aiger/perm_gold.aig" --aig1 "$TMP/aiger/perm_impl.aig" \
  --const a=1 -o "$TMP/rmap/perm_11.bin"
timeout 30 python3 -B "$RMAP_GEN" \
  --aig0 "$TMP/aiger/seq1_gold.aig" --aig1 "$TMP/aiger/seq1_impl.aig" \
  -o "$TMP/rmap/seq1.bin"
timeout 30 python3 -B "$RMAP_GEN" \
  --aig0 "$TMP/aiger/seq2_gold.aig" --aig1 "$TMP/aiger/seq2_impl.aag" \
  --match-mode name --allow-free-impl -o "$TMP/rmap/seq2.bin"
timeout 30 python3 -B "$RMAP_GEN" \
  --aig0 "$TMP/aiger/seq2_gold.aig" --aig1 "$TMP/aiger/seq2_impl.aig" \
  --match-mode name --free-latch unused_aux -o "$TMP/rmap/seq2_bin.bin"
cmp -s "$TMP/rmap/seq2.bin" "$TMP/rmap/seq2_bin.bin"

# Verify bad unmatched latch without --allow-free-impl fails cleanly
if timeout 30 python3 -B "$RMAP_GEN" \
  --aig0 "$TMP/aiger/seq2_gold.aig" --aig1 "$TMP/aiger/seq2_impl.aag" \
  --match-mode name -o "$TMP/rmap/should_fail.bin" 2>/dev/null; then
  echo "FAIL: expected aig_rmap_gen to reject unmatched latch without --allow-free-impl" >&2
  exit 1
fi
# Verify malformed .aig fails cleanly
if timeout 30 python3 -B "$RMAP_GEN" \
  --aig0 "$TMP/aiger/trunc.aig" --aig1 "$TMP/aiger/seq1_impl.aig" \
  -o "$TMP/rmap/should_fail2.bin" 2>/dev/null; then
  echo "FAIL: expected aig_rmap_gen to reject truncated .aig" >&2
  exit 1
fi

run_case() {
  local cli="$1"
  local tag="$2"
  local expect_rc="$3"
  shift 3
  set +e
  local out
  out="$(timeout 60 "$cli" "$@" 2>"$TMP/$tag.err")"
  local rc=$?
  set -e
  if [ "$rc" -ne "$expect_rc" ]; then
    echo "FAIL [$tag]: expected rc=$expect_rc, got rc=$rc (out=$out)" >&2
    cat "$TMP/$tag.err" >&2 || true
    exit 1
  fi
  case "$expect_rc" in
    20) echo "$out" | grep -q '^s EQUIVALENT$' ||
          { echo "FAIL [$tag]: missing s EQUIVALENT" >&2; exit 1; } ;;
    10) echo "$out" | grep -q '^s COUNTEREXAMPLE$' ||
          { echo "FAIL [$tag]: missing s COUNTEREXAMPLE" >&2; exit 1; } ;;
    0)  echo "$out" | grep -q '^s UNKNOWN$' ||
          { echo "FAIL [$tag]: missing s UNKNOWN" >&2; exit 1; } ;;
  esac
  echo "PASS [$tag] -> rc=$rc ($out)"
}

for label_cli in "o2:$CLI_O2" "asan:$CLI_ASAN"; do
  lbl="${label_cli%%:*}"
  cli="${label_cli#*:}"
  echo "== [4/6] Combinational L=0 & const-PI tests ($lbl) =="
  run_case "$cli" "${lbl}_add16_aig" 20 "$TMP/aiger/add16_rip.aig" "$TMP/aiger/add16_cla.aig"
  run_case "$cli" "${lbl}_add16_sym" 20 \
    "$TMP/aiger/add16_rip_sym.aig" "$TMP/aiger/add16_cla_sym.aig"
  run_case "$cli" "${lbl}_add16_work16" 20 \
    "$TMP/aiger/add16_rip.aig" "$TMP/aiger/add16_cla.aig" - - --work-mb 16
  run_case "$cli" "${lbl}_add16_cex" 10 \
    "$TMP/aiger/add16_rip.aig" "$TMP/aiger/add16_bug.aig" - "$TMP/hints/add16_bug.ceh2"
  run_case "$cli" "${lbl}_const_eq" 20 \
    "$TMP/aiger/const_gold.aig" "$TMP/aiger/const_impl.aig" "$TMP/rmap/const_en1.bin" -
  run_case "$cli" "${lbl}_const_ne" 10 \
    "$TMP/aiger/const_gold.aig" "$TMP/aiger/const_impl.aig" - "$TMP/hints/const_cex.ceh2"
  run_case "$cli" "${lbl}_perm_eq" 20 \
    "$TMP/aiger/perm_gold.aig" "$TMP/aiger/perm_impl.aig" "$TMP/rmap/perm_11.bin" -
  run_case "$cli" "${lbl}_perm_ne" 10 \
    "$TMP/aiger/perm_gold.aig" "$TMP/aiger/perm_impl.aig" - "$TMP/hints/perm_cex.ceh2"

  echo "== [5/6] Sequential L=1 & permuted L=2 tests ($lbl) =="
  run_case "$cli" "${lbl}_seq1_eq" 20 \
    "$TMP/aiger/seq1_gold.aig" "$TMP/aiger/seq1_impl.aig" "$TMP/rmap/seq1.bin" -
  run_case "$cli" "${lbl}_seq1_ne" 10 \
    "$TMP/aiger/seq1_gold.aig" "$TMP/aiger/seq1_bug.aig" \
    "$TMP/rmap/seq1.bin" "$TMP/hints/seq1_cex.ceh2"
  run_case "$cli" "${lbl}_seq2_perm" 20 \
    "$TMP/aiger/seq2_gold.aig" "$TMP/aiger/seq2_impl.aig" "$TMP/rmap/seq2.bin" - -q

  echo "== [6/6] Malformed / unsupported input rejection & guard-page safety ($lbl) =="
  run_case "$cli" "${lbl}_empty" 0 "$TMP/aiger/empty.aig" "$TMP/aiger/const_impl.aig"
  run_case "$cli" "${lbl}_trunc" 0 "$TMP/aiger/trunc.aig" "$TMP/aiger/const_impl.aig"
  run_case "$cli" "${lbl}_bad_hdr" 0 "$TMP/aiger/bad_hdr.aig" "$TMP/aiger/const_impl.aig"
  run_case "$cli" "${lbl}_ascii_aag" 0 "$TMP/aiger/add16_rip.aag" "$TMP/aiger/add16_cla.aig"
  run_case "$cli" "${lbl}_bad_magic" 0 \
    "$TMP/aiger/seq1_gold.aig" "$TMP/aiger/seq1_impl.aig" "$TMP/rmap/bad_magic.bin"
  run_case "$cli" "${lbl}_bad_rmap_len" 0 \
    "$TMP/aiger/seq1_gold.aig" "$TMP/aiger/seq1_impl.aig" "$TMP/rmap/bad_trunc.bin"
done

echo "ALL cec_pair_tools tests PASSED!"
