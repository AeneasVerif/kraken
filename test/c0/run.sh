#!/usr/bin/env bash
# C0 frontend layout parity, PrintC (C99) + PrintCpp (C++20) differential & strict-UBSan suite.
# Set C0_STRICT_UB=1 to compile reference C without -fwrapv/-fno-strict-aliasing under
# -fsanitize=undefined,address,signed-integer-overflow,shift -fno-sanitize-recover=all.
# Writes all generated headers, sources, objects, and binaries strictly under /tmp/.
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
cd "$ROOT"

OUT_USER="${OUT+set}"
OUT="${OUT:-$(mktemp -d "${TMPDIR:-/tmp}/leanqbe-c0.XXXXXX")}"
cleanup() {
  if [ -z "$OUT_USER" ]; then
    rm -rf "$OUT"
  fi
}
trap cleanup EXIT
mkdir -p "$OUT/logs" "$OUT/bin"
echo "outputs in $OUT (C0_STRICT_UB=${C0_STRICT_UB:-0})"

# Discover clang (PATH or elan toolchain) and ensure <stddef.h> + sanitizer support are probed.
RAW_CLANG="$(command -v clang || true)"
if [ -z "$RAW_CLANG" ]; then
  TOOLCHAIN_CLANG="$HOME/.elan/toolchains/leanprover--lean4-nightly---nightly-2026-11-08/bin/clang"
  if [ -x "$TOOLCHAIN_CLANG" ]; then
    RAW_CLANG="$TOOLCHAIN_CLANG"
  fi
fi
GCC_INC_DIR="$(gcc -print-file-name=include 2>/dev/null || true)"
HAS_CLANG=0
CLANG_HAS_FULL_SAN=0
CLANG_HAS_TRAP_SAN=0
if [ -n "$RAW_CLANG" ]; then
  HAS_CLANG=1
  if ! echo '#include <stddef.h>' | "$RAW_CLANG" -x c - -fsyntax-only >/dev/null 2>&1 \
      && [ -n "$GCC_INC_DIR" ] && [ -d "$GCC_INC_DIR" ]; then
    cat > "$OUT/bin/clang" <<EOF
#!/usr/bin/env bash
exec "$RAW_CLANG" -isystem "$GCC_INC_DIR" "\$@"
EOF
    chmod +x "$OUT/bin/clang"
    export PATH="$OUT/bin:$PATH"
  elif ! command -v clang >/dev/null 2>&1; then
    ln -sf "$RAW_CLANG" "$OUT/bin/clang"
    export PATH="$OUT/bin:$PATH"
  fi
  if echo 'int main(void){return 0;}' | clang -x c - \
      -fsanitize=undefined,address,signed-integer-overflow,shift -fno-sanitize-recover=all \
      -o "$OUT/probe_clang_san" >/dev/null 2>&1; then
    CLANG_HAS_FULL_SAN=1
    rm -f "$OUT/probe_clang_san"
  elif echo 'int main(void){return 0;}' | clang -x c - \
      -fsanitize=undefined,signed-integer-overflow,shift -fsanitize-trap=all \
      -o "$OUT/probe_clang_trap" >/dev/null 2>&1; then
    CLANG_HAS_TRAP_SAN=1
    rm -f "$OUT/probe_clang_trap"
  fi
fi

HAS_CLANGXX_SAN=0
if command -v clang++ >/dev/null 2>&1; then
  if echo 'int main(){return 0;}' | clang++ -x c++ - -fsanitize=undefined,address \
      -o "$OUT/probe_clangxx" >/dev/null 2>&1; then
    HAS_CLANGXX_SAN=1
    rm -f "$OUT/probe_clangxx"
  fi
fi

STRICT_UB="${C0_STRICT_UB:-0}"
STRICT_SAN_FLAGS="-fsanitize=undefined,address,signed-integer-overflow,shift -fno-sanitize-recover=all"
CLANG_STRICT_SAN_FLAGS=""
if [ "$CLANG_HAS_FULL_SAN" -eq 1 ]; then
  CLANG_STRICT_SAN_FLAGS="$STRICT_SAN_FLAGS"
elif [ "$CLANG_HAS_TRAP_SAN" -eq 1 ]; then
  CLANG_STRICT_SAN_FLAGS="-fsanitize=undefined,signed-integer-overflow,shift -fsanitize-trap=all"
fi

if [ "$STRICT_UB" = "1" ]; then
  C99_FLAGS="-std=c99 -O2 -Wall -Wextra -Werror"
  C11_FLAGS="-std=c11 -O2 -Wall -Wextra -Werror"
  GCC_REF_SAN="$STRICT_SAN_FLAGS"
  CLANG_REF_SAN="$CLANG_STRICT_SAN_FLAGS"
else
  C99_FLAGS="-std=c99 -O2 -fwrapv -fno-strict-aliasing -Wall -Wextra -Werror"
  C11_FLAGS="-std=c11 -O2 -fwrapv -fno-strict-aliasing -Wall -Wextra -Werror"
  GCC_REF_SAN=""
  CLANG_REF_SAN="$CLANG_STRICT_SAN_FLAGS"
fi

CPP_INC="-I$ROOT/LeanQbe/T/Runtime -I$ROOT/LeanQbe/T/Frontend/C0 -I$ROOT/test/c0 -I$OUT"
CPP_FLAGS="-std=c++20 -O2 -Wall -Wextra -Werror $CPP_INC"

echo "== 1. build C0 frontend, PrintC & C0Test, generate C++20 + C99 suites into $OUT =="
if [ "${SKIP_BUILD:-0}" != "1" ]; then
  timeout 600 lake build --wfail LeanQbe.T.Frontend.C0 LeanQbe.T.PrintC LeanQbeTest.T.C0Test
else
  echo "SKIP_BUILD=1: skipping lake build LeanQbe.T.Frontend.C0 LeanQbe.T.PrintC LeanQbeTest.T.C0Test"
fi
timeout 120 lake env lean --run LeanQbeTest/T/C0Test.lean "$OUT"

run_v1_d2() {
  echo "== 2. (V1) compile & run C99/C11 layout parity checks (gcc + clang strict/UBSan) =="
  (
    timeout 60 gcc $C99_FLAGS $GCC_REF_SAN "$ROOT/test/c0/test_layout_check.c" \
      -o "$OUT/layout_gcc_c99"
    ASAN_OPTIONS="detect_leaks=0" timeout 60 "$OUT/layout_gcc_c99"
  ) &
  local p1=$!
  (
    timeout 60 gcc $C11_FLAGS $GCC_REF_SAN "$ROOT/test/c0/test_layout_check.c" \
      -o "$OUT/layout_gcc_c11"
    ASAN_OPTIONS="detect_leaks=0" timeout 60 "$OUT/layout_gcc_c11"
  ) &
  local p2=$!
  local p3=""
  if [ "$HAS_CLANG" -eq 1 ]; then
    (
      timeout 60 clang $C99_FLAGS $CLANG_REF_SAN "$ROOT/test/c0/test_layout_check.c" \
        -o "$OUT/layout_clang"
      ASAN_OPTIONS="detect_leaks=0" timeout 60 "$OUT/layout_clang"
    ) &
    p3=$!
  fi
  wait "$p1"; wait "$p2"
  if [ -n "$p3" ]; then wait "$p3"; fi

  cat > "$OUT/d2_main.cpp" <<'EOF'
#include "c0.h"
#include "d2_diff.h"
int main() { return run_d2_tests(); }
EOF

  echo "== 3. (D2) compile native C99 fixtures & run C++20 differential suite =="
  run_d2_pair() {
    local TAG="$1" CC="$2" CXX="$3" CC_EXTRA="$4" CXX_EXTRA="$5"
    local src_pids=()
    echo "--- [$TAG: $CC / $CXX ${CXX_EXTRA:-O2}] ---"
    for src in test_layout.c proplit.c lean_rc.c v4_sum_pos64.c extra_cf.c; do
      timeout 60 "$CC" $C99_FLAGS $CC_EXTRA -I"$ROOT/LeanQbe/T/Frontend/C0" \
        -c "$ROOT/test/c0/$src" -o "$OUT/${src%.c}.$TAG.o" &
      src_pids+=($!)
    done
    for pid in "${src_pids[@]}"; do wait "$pid"; done
    timeout 60 "$CXX" $CPP_FLAGS $CXX_EXTRA \
      "$OUT/d2_main.cpp" \
      "$OUT/test_layout.$TAG.o" \
      "$OUT/proplit.$TAG.o" \
      "$OUT/lean_rc.$TAG.o" \
      "$OUT/v4_sum_pos64.$TAG.o" \
      "$OUT/extra_cf.$TAG.o" \
      -o "$OUT/d2_runner_$TAG"
    ASAN_OPTIONS="detect_leaks=0" timeout 60 "$OUT/d2_runner_$TAG"
  }
  run_d2_pair gcc_base gcc g++ "$GCC_REF_SAN" "$GCC_REF_SAN" >"$OUT/logs/d2_gcc.log" 2>&1 &
  local pd1=$!
  if [ "$HAS_CLANGXX_SAN" -eq 1 ]; then
    run_d2_pair clang_san clang clang++ "$STRICT_SAN_FLAGS" "$STRICT_SAN_FLAGS" \
      >"$OUT/logs/d2_san.log" 2>&1 &
  else
    run_d2_pair gpp_san gcc g++ "$STRICT_SAN_FLAGS" "$STRICT_SAN_FLAGS" \
      >"$OUT/logs/d2_san.log" 2>&1 &
  fi
  local pd2=$!

  echo "== 3b. (PrintC + XED ILD) pure-C99 strict-UBSan/ASan differential check =="
  (
    cat > "$OUT/d2_printc_main.c" <<'EOF'
#include "c0.h"
#include "c0_layout_printc.h"
#include "c0_proplit_printc.h"
#include "c0_leanrc_printc.h"
#include "c0_v4_printc.h"
#include "c0_extra_printc.h"
#include "c0_xedild_printc.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* Native C99 declarations */
uint32_t pack_watch_bin(uint32_t lit, bool bin);
void set_clause_bits(void *c, uint32_t glue, bool garbage, uint32_t used);
uint32_t read_clause_header_word(void *c);
uint64_t read_lean_header_word(void *o);
void *lean_box(uint64_t n);
uint64_t lean_unbox(void *o);
void lean_inc(void *o);
void lean_dec(void *o);
uint32_t analyze_goto_demo(uint32_t *buf, uint32_t n, uint32_t limit);
typedef struct { uint32_t _0; uint32_t _1; } nat_u32_pair_t;
nat_u32_pair_t divmod_u32(uint32_t a, uint32_t b);
int32_t find_guarded(int32_t *arr, uint64_t n, int32_t target);
uint64_t sum_pos64(int64_t *arr, uint64_t n);
uint32_t test_intrinsics(uint32_t x32, uint64_t x64, double d);
typedef struct { uint32_t _0; uint32_t _1; uint32_t _2; } nat_u32_t3_t;
nat_u32_t3_t test_switch_loops(uint32_t mode, uint32_t n);
uint32_t xed_ild_decode_len(const uint8_t *buf, uint64_t cap);

static uint64_t g_nat_freed = 0ULL;
static uint64_t g_pc_freed = 0ULL;
void c0_free_obj(void *o) { g_nat_freed ^= (uint64_t)(uintptr_t)o; }
void pc_c0_free_obj(uint64_t o) { g_pc_freed ^= o; }

#define PC_ASSERT(c) do { if (!(c)) { fprintf(stderr, "PrintC diff fail L%d\n", __LINE__); abort(); } } while (0)

int main(void) {
  PC_ASSERT(pack_watch_bin(0x12345u, true) == pc_pack_watch_bin(0x12345u, true));
  PC_ASSERT(pack_watch_bin(0u, false) == pc_pack_watch_bin(0u, false));

  uint64_t c1[2] = {0}, c2[2] = {0};
  set_clause_bits(c1, 77u, true, 19u);
  pc_set_clause_bits((uint64_t)(uintptr_t)c2, 77u, true, 19u);
  PC_ASSERT(memcmp(c1, c2, 16) == 0);
  PC_ASSERT(read_clause_header_word(c1) == pc_read_clause_header_word((uint64_t)(uintptr_t)c2));

  uint32_t demo[5] = {3u, 0u, 7u, 100u, 2u};
  PC_ASSERT(analyze_goto_demo(demo, 5u, 50u) ==
            pc_analyze_goto_demo((uint64_t)(uintptr_t)demo, 5u, 50u));

  nat_u32_pair_t dm1 = divmod_u32(1000u, 7u);
  tqbe_ret_u32_u32_t dm2 = pc_divmod_u32(1000u, 7u);
  PC_ASSERT(dm1._0 == dm2._0 && dm1._1 == dm2._1);

  int32_t arr[4] = {-5, 12, 42, 99};
  PC_ASSERT((uint32_t)find_guarded(arr, 4ULL, 42) ==
            pc_find_guarded((uint64_t)(uintptr_t)arr, 4ULL, 42u));

  int64_t sarr[5] = {-10, 25, 0, -3, 17};
  PC_ASSERT(sum_pos64(sarr, 5ULL) == pc_sum_pos64((uint64_t)(uintptr_t)sarr, 5ULL));

  PC_ASSERT(test_intrinsics(0x12345678u, 0x9ABCDEF012345678ULL, 42.5) ==
            pc_test_intrinsics(0x12345678u, 0x9ABCDEF012345678ULL, 42.5));

  for (uint32_t m = 0u; m < 12u; ++m) {
    nat_u32_t3_t s1 = test_switch_loops(m, 9u);
    tqbe_ret_u32_u32_u32_t s2 = pc_test_switch_loops(m, 9u);
    PC_ASSERT(s1._0 == s2._0 && s1._1 == s2._1 && s1._2 == s2._2);
  }

  /* All 16 Intel XED v2026.08.23 live instruction vectors from XedDbD1Test.lean */
  static const struct { uint8_t bytes[15]; uint32_t cap; uint32_t exp_len; } xed_vecs[16] = {
    {{0x90}, 1, 1},
    {{0xC3}, 1, 1},
    {{0x48, 0x89, 0xD8}, 3, 3},
    {{0x48, 0x01, 0xF8}, 3, 3},
    {{0x48, 0x83, 0xC0, 0x01}, 4, 4},
    {{0x48, 0xB8, 1, 2, 3, 4, 5, 6, 7, 8}, 10, 10},
    {{0x48, 0x0F, 0xAF, 0xC3}, 4, 4},
    {{0x0F, 0xB6, 0xC1}, 3, 3},
    {{0x48, 0x8D, 0x44, 0x8C, 0x10}, 5, 5},
    {{0x48, 0x8B, 0x05, 0x78, 0x56, 0x34, 0x12}, 7, 7},
    {{0xEB, 0x04}, 2, 2},
    {{0xE8, 0x10, 0x00, 0x00, 0x00}, 5, 5},
    {{0x0F, 0x84, 0x20, 0x00, 0x00, 0x00}, 6, 6},
    {{0xC4, 0xE2, 0xE9, 0xF7, 0xC3}, 5, 5},
    {{0xC4, 0xE3, 0xFB, 0xF0, 0xC3, 0x07}, 6, 6},
    {{0xC5, 0xF8, 0x77}, 3, 3},
  };
  for (size_t i = 0; i < 16; ++i) {
    uint32_t nl = xed_ild_decode_len(xed_vecs[i].bytes, xed_vecs[i].cap);
    uint32_t pl = pc_xed_ild_decode_len((uint64_t)(uintptr_t)xed_vecs[i].bytes, xed_vecs[i].cap);
    PC_ASSERT(nl == xed_vecs[i].exp_len && pl == xed_vecs[i].exp_len);
    if (xed_vecs[i].cap > 1) {
      uint32_t tn = xed_ild_decode_len(xed_vecs[i].bytes, xed_vecs[i].cap - 1);
      uint32_t tp = pc_xed_ild_decode_len((uint64_t)(uintptr_t)xed_vecs[i].bytes, xed_vecs[i].cap - 1);
      PC_ASSERT(tn == 0u && tp == 0u);
    }
  }
  printf("D2 PrintC + XED ILD strict C99 UBSan/ASan checks passed.\n");
  return 0;
}
EOF
    STRICT_C99_PC="-std=c99 -O2 -Wall -Wextra -Werror -Wpedantic $STRICT_SAN_FLAGS"
    for pc in c0_layout c0_proplit c0_leanrc c0_v4 c0_extra c0_xedild; do
      timeout 60 gcc $STRICT_C99_PC -I"$ROOT/LeanQbe/T/Runtime" -I"$OUT" \
        -c "$OUT/${pc}_printc.c" -o "$OUT/${pc}_printc.o"
    done
    for nat in test_layout.c proplit.c lean_rc.c v4_sum_pos64.c extra_cf.c xed_ild_probe.c; do
      timeout 60 gcc -std=c99 -O2 -Wall -Wextra -Werror $STRICT_SAN_FLAGS \
        -I"$ROOT/LeanQbe/T/Frontend/C0" -c "$ROOT/test/c0/$nat" -o "$OUT/${nat%.c}.strict.o"
    done
    timeout 60 gcc -std=c99 -O2 -Wall -Wextra -Werror $STRICT_SAN_FLAGS \
      -I"$ROOT/LeanQbe/T/Frontend/C0" -I"$OUT" "$OUT/d2_printc_main.c" \
      "$OUT"/c0_*_printc.o "$OUT"/*.strict.o -lm -o "$OUT/d2_printc_runner"
    ASAN_OPTIONS="detect_leaks=0" timeout 60 "$OUT/d2_printc_runner"
  ) >"$OUT/logs/d2_printc.log" 2>&1 &
  local pd3=$!

  local d2_fail=0
  wait "$pd1" || d2_fail=1
  wait "$pd2" || d2_fail=1
  wait "$pd3" || d2_fail=1
  cat "$OUT/logs/d2_gcc.log"
  cat "$OUT/logs/d2_san.log"
  cat "$OUT/logs/d2_printc.log"
  return "$d2_fail"
}

run_neg_diag() {
  echo "== 5. (Negative diagnostics) verify #203 token-level parse & register bitfield errors =="
  cat > "$OUT/neg_diag.lean" <<'EOF'
import LeanQbe.T.Frontend.C0
open LeanQbe.T.Frontend.C0

private def assertErrContains (label : String) (r : Except String α)
    (subs : List String) : IO Unit := do
  match r with
  | .ok _ => throw (IO.userError s!"{label}: expected failure, got .ok")
  | .error e =>
    for s in subs do
      if (e.splitOn s).length ≤ 1 then
        throw (IO.userError s!"{label}: error '{e}' missing '{s}'")

def main : IO Unit := do
  assertErrContains "parse-tok" (parseC0 "u32 f(u32 x) { return x + ; }")
    ["line 1", "symbol ';'"]
  assertErrContains "parse-do" (parseC0 "u32 f(u32 x) { do { x = 1; } x; }")
    ["while", "identifier 'x'"]
  let bfSrc :=
    "typedef struct { u32 x : 5; u32 y : 27; } bf_t; u32 f(bf_t v) { v.x += 3; return v.x; }"
  let regSrc := "typedef struct { u32 x; u32 y; } p_t; u32 f(p_t v) { v.x += 3; return v.x; }"
  assertErrContains "reg-bf" (parseC0 bfSrc >>= lowerTranslationUnit) ["register bitfield", "v.x"]
  assertErrContains "reg-val" (parseC0 regSrc >>= lowerTranslationUnit) ["register bitfield", "v.x"]
  IO.println "Negative diagnostics (#203) passed."
EOF
  timeout 60 lake env lean --run "$OUT/neg_diag.lean"
}

echo "== 2-5. running Steps 2+3 (V1+D2+PrintC) and Step 5 concurrently with Step 4 (111 probes) =="
run_v1_d2 >"$OUT/logs/v1_d2.log" 2>&1 &
pid_v1_d2=$!
run_neg_diag >"$OUT/logs/neg_diag.log" 2>&1 &
pid_neg_diag=$!

# Precompile tqbe_rt.hpp for g++ (.gch) and tqbe_rt.h for gcc strict-UBSan (.gch).
ln -sf "$ROOT/LeanQbe/T/Runtime/tqbe_rt.hpp" "$OUT/tqbe_rt.hpp"
timeout 60 g++ -std=c++20 -O2 -w -DTQBE_CATCH_UB=1 -I"$ROOT/LeanQbe/T/Runtime" -x c++-header \
  "$OUT/tqbe_rt.hpp" -o "$OUT/tqbe_rt.hpp.gch" >"$OUT/logs/pch_gpp.log" 2>&1 &
pid_gch=$!
pid_pch=""
if [ "$HAS_CLANGXX_SAN" -eq 1 ]; then
  timeout 60 clang++ -std=c++20 -O2 -w -fsanitize=undefined,address -DTQBE_CATCH_UB=1 \
    -x c++-header "$ROOT/LeanQbe/T/Runtime/tqbe_rt.hpp" -o "$OUT/tqbe_rt.hpp.pch" \
    >"$OUT/logs/pch_clang.log" 2>&1 &
  pid_pch=$!
fi

step4_rc=0
timeout 360 python3 -B - "$ROOT" "$OUT" "$pid_gch" "${pid_pch:-0}" \
  "$STRICT_UB" "$HAS_CLANG" "$CLANG_HAS_FULL_SAN" "$CLANG_HAS_TRAP_SAN" "$HAS_CLANGXX_SAN" \
  >"$OUT/logs/probes.log" 2>&1 <<'PY' || step4_rc=$?
import concurrent.futures, glob, os, re, struct, subprocess, sys, time

ROOT, OUT = sys.argv[1], sys.argv[2]
STRICT_UB = sys.argv[5] == "1"
HAS_CLANG = sys.argv[6] == "1"
CLANG_HAS_FULL_SAN = sys.argv[7] == "1"
CLANG_HAS_TRAP_SAN = sys.argv[8] == "1"
HAS_CLANGXX_SAN = sys.argv[9] == "1"

PDIR = os.path.join(OUT, "probes")
os.makedirs(PDIR, exist_ok=True)
WIDTH = {
    "u8": 8, "u16": 16, "u32": 32, "u64": 64,
    "i8": 8, "i16": 16, "i32": 32, "i64": 64,
    "bool": 1, "f64": 64,
}

EXPECTED_REJ = {
    "x_goto_inner_label", "x_regloop", "y_arrparam", "z_floatsuf",
}
NOT_REJ = {
    "rej_chain_assign", "rej_decl_multi_noinit", "rej_define_expr", "rej_dowhile0_macro",
    "rej_empty_ret", "rej_for_comma", "rej_ifelse_all_ret_loop", "rej_sizeof_var",
    "rej_void_cast",
}
# N8/N10 probes: lowered matches C99/IEEE-754 clang (differs on gcc 40-bit bf extension / -O2 NaN)
USE_CLANG_REF = {"bf1", "bf_promo", "bf_signed", "y_float"}
# Probes whose buffer dump embeds process-local pointer addresses
PTR_IN_BUF = {"x_list", "x_ptrptr"}
# Probes that explicitly test C0 two's-complement wrapping on inputs that are C99 signed/shift UB
# (e.g. INT_MIN * -1, -INT_MIN, 1 << 31, u16 * u16 int-promotion overflow, u8 << 24 sign shift).
# Under C0_STRICT_UB=1 we assert strict UBSan catches all 7 without -fwrapv AND verify PrintC
# (compiled WITHOUT -fwrapv under strict UBSan) matches C0's wrapping reference!
WRAPV_INTENTIONAL = {"divmod", "lit", "mem1", "misc_ops", "promo", "shift", "x_misc2"}

STRICT_SAN = [
    "-fsanitize=undefined,address,signed-integer-overflow,shift",
    "-fno-sanitize-recover=all",
]
CLANG_SAN = (
    STRICT_SAN if CLANG_HAS_FULL_SAN else
    (["-fsanitize=undefined,signed-integer-overflow,shift", "-fsanitize-trap=all"]
     if CLANG_HAS_TRAP_SAN else [])
)

def parse_specs(path):
    specs = []
    for line in open(path):
        m = re.match(r"\s*//T\s+(\w+)\s+(\S+)\s*:(.*?):(.*)$", line)
        if not m:
            continue
        fn, ret, ats, sets = m.group(1), m.group(2), m.group(3).split(), m.group(4)
        rets = (
            [] if ret == "void" else
            (ret.strip("()").split(",") if ret.startswith("(") else [ret])
        )
        calls = []
        for cs in sets.split("|"):
            cs = cs.strip()
            if not cs and ats:
                continue
            vals = re.findall(r"\w+\[[^\]]*\](?:\+\d+)?|[^\s]+", cs)
            assert len(vals) == len(ats), (path, fn, cs, ats)
            calls.append(vals)
        specs.append((fn, rets, ats, calls))
    return specs

def buf_bytes(v):
    m = re.match(r"(\w+)\[([^\]]*)\](?:\+(\d+))?$", v)
    ty, items, off = m.group(1), m.group(2), int(m.group(3) or 0)
    w = WIDTH[ty] // 8 if ty != "bool" else 1
    data = b""
    for it in items.split(","):
        if it.strip():
            data += (eval(it) & ((1 << (8 * w)) - 1)).to_bytes(w, "little")
    return data, off

def scalar_u(ty, v):
    if ty == "f64":
        return struct.unpack("<Q", struct.pack("<d", float(eval(v))))[0]
    return eval(v) & ((1 << WIDTH[ty]) - 1)

def gen_driver(name, specs, mode):
    # mode in ("nat", "cpp", "printc")
    L = []
    if mode == "cpp":
        L += [
            '#include "tqbe_rt.hpp"',
            f'#include "{name}.hpp"', "#include <tuple>",
        ]
    elif mode == "printc":
        L += [
            f'#include "{ROOT}/LeanQbe/T/Frontend/C0/c0.h"',
            f'#include "{name}_printc.c"',
        ]
    else:
        L += [f'#include "{ROOT}/test/c0/probes/{name}.c"']
    L += ["#include <stdio.h>", "#include <stdlib.h>", "#include <string.h>", "#include <stdint.h>"]
    if mode == "cpp":
        L += [
            "template<size_t N> static unsigned long long val(::tqbe::bits<N> b){ "
            "return b.data; }",
            "static unsigned long long val(bool b){ return b; }",
            "static unsigned long long val(::tqbe::fval<::tqbe::Fmt::d> f){ return f.raw.data; }",
            "template<class... X> static void pr(const std::tuple<X...>& t){ "
            "std::apply([](auto&... x){ ((printf(\" %llx\", val(x))), ...); }, t); }",
            "template<class X> static void pr(const X& x){ printf(\" %llx\", val(x)); }",
        ]
    L += [
        "static void dump(const char*nm, const unsigned char*b, size_t n){ "
        "printf(\" %s=\", nm); for(size_t i=0;i<n;i++) printf(\"%02x\", b[i]); }"
    ]
    L += ["int main(void){"]
    idx = 0
    for fn, rets, ats, calls in specs:
        for vals in calls:
            L.append(f"  {{ printf(\"%d {fn} ->\", {idx});")
            idx += 1
            args, bufs = [], []
            if mode == "cpp":
                L.append("  ::tqbe::Mem mem;")
            for k, (ty, v) in enumerate(zip(ats, vals)):
                if ty == "p":
                    data, off = buf_bytes(v)
                    n = len(data)
                    init = ",".join(str(b) for b in data)
                    L.append(
                        f"  static const unsigned char i{k}[] = {{{init}}}; "
                        f"unsigned char *b{k} = (unsigned char*)malloc({max(n,1)}); "
                        f"memcpy(b{k}, i{k}, {n});"
                    )
                    bufs.append((k, n))
                    if mode == "cpp":
                        L.append(f"  mem.map_bytes((uint64_t)(uintptr_t)b{k}, b{k}, {n});")
                        args.append(f"::tqbe::bits<64>((uint64_t)(uintptr_t)b{k} + {off})")
                    elif mode == "printc":
                        args.append(f"((uint64_t)(uintptr_t)(b{k} + {off}))")
                    else:
                        args.append(f"(void*)(b{k} + {off})")
                else:
                    u = scalar_u(ty, v)
                    if mode == "cpp":
                        if ty == "bool":
                            val_str = "true" if u else "false"
                        elif ty == "f64":
                            val_str = f"::tqbe::fval<::tqbe::Fmt::d>::from_u64({u}ULL)"
                        else:
                            val_str = f"::tqbe::bits<{WIDTH[ty]}>({u}ULL)"
                        args.append(val_str)
                    elif mode == "printc":
                        if ty == "f64":
                            L.append(
                                f"  double d{k}; {{ uint64_t t = {u}ULL; "
                                f"memcpy(&d{k}, &t, 8); }}"
                            )
                            args.append(f"d{k}")
                        elif ty == "bool":
                            args.append("true" if u else "false")
                        else:
                            args.append(f"(uint{WIDTH[ty]}_t){u}ULL")
                    else:
                        if ty == "f64":
                            L.append(
                                f"  double d{k}; {{ uint64_t t = {u}ULL; "
                                f"memcpy(&d{k}, &t, 8); }}"
                            )
                            args.append(f"d{k}")
                        elif ty == "bool":
                            args.append("true" if u else "false")
                        else:
                            args.append(f"({ty}){u}ULL")
            if mode == "cpp":
                cpp_kw = {
                    "alignas", "alignof", "and", "and_eq", "asm", "auto", "bitand", "bitor",
                    "bool", "break", "case", "catch", "char", "char8_t", "char16_t", "char32_t",
                    "class", "compl", "concept", "const", "consteval", "constexpr", "constinit",
                    "const_cast", "continue", "co_await", "co_return", "co_yield", "decltype",
                    "default", "delete", "do", "double", "dynamic_cast", "else", "enum",
                    "explicit", "export", "extern", "false", "float", "for", "friend", "goto",
                    "if", "inline", "int", "long", "mutable", "namespace", "new", "noexcept",
                    "not", "not_eq", "nullptr", "operator", "or", "or_eq", "private", "protected",
                    "public", "register", "reinterpret_cast", "requires", "return", "short",
                    "signed", "sizeof", "static", "static_assert", "static_cast", "struct",
                    "switch", "template", "this", "thread_local", "throw", "true", "try",
                    "typedef", "typeid", "typename", "union", "unsigned", "using", "virtual",
                    "void", "volatile", "wchar_t", "while", "xor", "xor_eq",
                }
                cpp_fn = f"fn_{fn}" if fn in cpp_kw else fn
                call = f"c0p_{name}::{cpp_fn}({', '.join(['mem'] + args)})"
                L.append(f"  try {{ auto r = {call}; pr(r);")
                for k, n in bufs:
                    L.append(
                        f"  {{ unsigned char o[{max(n,1)}]; "
                        f"for (size_t i=0;i<{n};i++) "
                        f"o[i]=mem.read_byte((uint64_t)(uintptr_t)b{k}+i); "
                        f"dump(\"b{k}\", o, {n}); }}"
                    )
                L.append(
                    "  } catch (const ::tqbe::UbException& e) { "
                    "printf(\" UB(%s)\", e.what()); "
                    "} catch (const ::tqbe::ExitException& e) { "
                    "printf(\" EXIT(%s)\", e.target.c_str()); }"
                )
            else:
                callee = f"pc_{fn}" if mode == "printc" else fn
                call = f"{callee}({', '.join(args)})"
                if not rets:
                    L.append(f"  {call};")
                elif len(rets) == 1:
                    rt = rets[0]
                    if rt == "f64":
                        L.append(
                            f"  {{ double r = {call}; uint64_t t; "
                            f"memcpy(&t,&r,8); printf(\" %llx\", (unsigned long long)t); }}"
                        )
                    elif rt == "bool":
                        L.append(
                            f"  {{ bool r = {call}; "
                            f"printf(\" %llx\", (unsigned long long)r); }}"
                        )
                    else:
                        cty = f"uint{WIDTH[rt]}_t" if mode == "printc" else rt
                        L.append(
                            f"  {{ {cty} r = {call}; "
                            f"printf(\" %llx\", (unsigned long long)(u{WIDTH[rt]})r); }}"
                        )
                else:
                    L.append(f"  {{ __typeof__({call}) r = {call};")
                    for j, rt in enumerate(rets):
                        if rt == "f64":
                            L.append(
                                f"    {{ uint64_t t; memcpy(&t, &r._{j}, 8); "
                                f"printf(\" %llx\", (unsigned long long)t); }}"
                            )
                        else:
                            cast = (
                                "(unsigned long long)" if rt == "bool"
                                else f"(unsigned long long)(u{WIDTH[rt]})"
                            )
                            L.append(f"    printf(\" %llx\", {cast}r._{j});")
                    L.append("  }")
                for k, n in bufs:
                    L.append(f"  dump(\"b{k}\", b{k}, {n}); " + f"free(b{k});")
                if not bufs:
                    pass
            if mode == "cpp":
                for k, _ in bufs:
                    L.append(f"  free(b{k});")
            L.append("  printf(\"\\n\"); }")
    L.append("  return 0; }")
    return "\n".join(L) + "\n", idx

probe_paths = sorted(glob.glob(os.path.join(ROOT, "test/c0/probes/*.c")))
names = [os.path.basename(p)[:-2] for p in probe_paths]
assert len(names) == 111, f"expected 111 probes, got {len(names)}"

lean = """import LeanQbe.T.Frontend.C0
import LeanQbe.T.PrintC
import LeanQbe.T.PrintCpp
open LeanQbe.T LeanQbe.T.Frontend.C0
def emitBoth (hpp cpath ns : String) (fns : List Fn) : IO Unit := do
  match PrintCpp.buildSymMap fns, PrintC.ppModulePrefixed "pc_" fns with
  | .error e, _ => throw (IO.userError e)
  | _, .error e => throw (IO.userError e)
  | .ok symMap, .ok csrc =>
    let decls := String.join (fns.map (PrintCpp.ppFnDecl symMap))
    let defs := String.intercalate "\\n" (fns.map (PrintCpp.ppFn symMap))
    IO.FS.writeFile hpp (
      "#pragma once\\n#include \\"tqbe_rt.hpp\\"\\nnamespace " ++ ns ++ " {\\n"
      ++ decls ++ "\\n" ++ defs ++ "\\n}\\n")
    IO.FS.writeFile cpath csrc
"""
linemap = {}
for n in names:
    hpp = os.path.join(PDIR, f"{n}.hpp")
    cpath = os.path.join(PDIR, f"{n}_printc.c")
    for p in (hpp, cpath):
        if os.path.exists(p):
            os.remove(p)
    ln = lean.count("\n") + 1
    lean += (
        f'namespace P_{n}\n'
        f'c0_file! p "{ROOT}/test/c0/probes/{n}.c"\n'
        f'#eval emitBoth "{hpp}" "{cpath}" "c0p_{n}" p_fns\n'
        f'end P_{n}\n'
    )
    linemap[ln + 1] = n

lean_file = os.path.join(PDIR, "all_probes.lean")
open(lean_file, "w").write(lean)
r = subprocess.run(
    ["timeout", "240", "lake", "env", "lean", lean_file],
    cwd=ROOT, capture_output=True, text=True,
)
errs = {}
cur = None
for ln in (r.stdout + r.stderr).split("\n"):
    m = re.match(r".*all_probes\.lean:(\d+):\d+: error: (.*)$", ln)
    if m:
        cur = linemap.get(int(m.group(1)))
        if cur:
            errs[cur] = m.group(2)
        continue
    if cur and ln.strip() and not re.match(r".*all_probes\.lean:\d+", ln):
        errs[cur] += " " + ln.strip()
    else:
        cur = None

gch_path = os.path.join(OUT, "tqbe_rt.hpp.gch")
pch_path = os.path.join(OUT, "tqbe_rt.hpp.pch")
for pid_str in (sys.argv[3], sys.argv[4]):
    pid = int(pid_str)
    if pid <= 0:
        continue
    while os.path.exists(f"/proc/{pid}"):
        try:
            with open(f"/proc/{pid}/stat") as fh:
                if fh.read().split()[2] == "Z":
                    break
        except OSError:
            break
        time.sleep(0.05)

use_gch = os.path.isfile(gch_path)
use_pch = os.path.isfile(pch_path)
rt_dir = os.path.join(ROOT, "LeanQbe/T/Runtime")
san_env = dict(os.environ, ASAN_OPTIONS="detect_leaks=0", UBSAN_OPTIONS="print_stacktrace=0")

def compare_lines(n, tag, total, nat_lines, cand_lines):
    if len(cand_lines) != total:
        return f"FAIL {n} ({tag}) line count mismatch ({len(cand_lines)} vs {total})"
    for i, (la, lb) in enumerate(zip(nat_lines, cand_lines)):
        if n == "call_order" and any(x in la for x in ("k1 ", "k1n ", "k3c ")):
            continue
        if n in PTR_IN_BUF:
            ra, rb = la.split(" b0=")[0], lb.split(" b0=")[0]
            if ra != rb:
                return f"FAIL {n} ({tag}) case {i} return mismatch:\n  nat: {la}\n  got: {lb}"
        elif la != lb:
            return f"FAIL {n} ({tag}) case {i} mismatch:\n  nat: {la}\n  got: {lb}"
    return None

def check_one(n):
    hpp = os.path.join(PDIR, f"{n}.hpp")
    cpath = os.path.join(PDIR, f"{n}_printc.c")
    is_rej = (n.startswith("rej_") and n not in NOT_REJ) or n in EXPECTED_REJ
    if is_rej:
        if os.path.exists(hpp) or n not in errs:
            return f"FAIL {n}: expected rejection, got accepted (err={errs.get(n)})"
        return ("REJ", 0, 0)
    if not os.path.exists(hpp) or not os.path.exists(cpath):
        return f"FAIL {n}: unexpectedly rejected: {errs.get(n, '(no message)')}"
    specs = parse_specs(os.path.join(ROOT, "test/c0/probes", f"{n}.c"))
    nat_src, total = gen_driver(n, specs, mode="nat")
    low_src, _ = gen_driver(n, specs, mode="cpp")
    pc_src, _ = gen_driver(n, specs, mode="printc")
    nat_c = os.path.join(PDIR, f"{n}_nat.c")
    low_cpp = os.path.join(PDIR, f"{n}_low.cpp")
    pc_c = os.path.join(PDIR, f"{n}_pc_drv.c")
    open(nat_c, "w").write(nat_src)
    open(low_cpp, "w").write(low_src)
    open(pc_c, "w").write(pc_src)

    use_clang = (n in USE_CLANG_REF) and HAS_CLANG
    cc = "clang" if use_clang else "gcc"
    inc = ["-I", os.path.join(ROOT, "LeanQbe/T/Frontend/C0")]
    wrap_caught = 0

    if STRICT_UB:
        strict_cc_san = CLANG_SAN if use_clang else STRICT_SAN
        nat_strict_bin = os.path.join(PDIR, f"{n}_nat_strict")
        cs = subprocess.run(
            ["timeout", "60", cc, "-std=c99", "-O2", "-w"] + strict_cc_san
            + inc + [nat_c, "-lm", "-o", nat_strict_bin],
            capture_output=True, text=True,
        )
        if cs.returncode != 0:
            return f"FAIL {n} strict native {cc} compile: {cs.stderr[:500]}"
        rs = subprocess.run(
            ["timeout", "10", nat_strict_bin], capture_output=True, text=True, env=san_env,
        )
        if n in WRAPV_INTENTIONAL:
            if rs.returncode == 0:
                return (
                    f"FAIL {n}: expected strict C99 UBSan to catch wrapv UB, "
                    "but exited 0 without -fwrapv"
                )
            wrap_caught = 1
            # Reference output for C0's two's-complement wrapv spec:
            nat_bin = os.path.join(PDIR, f"{n}_nat")
            cw = subprocess.run(
                ["timeout", "60", cc, "-std=c99", "-O2", "-fwrapv", "-w"]
                + inc + [nat_c, "-lm", "-o", nat_bin],
                capture_output=True, text=True,
            )
            if cw.returncode != 0:
                return f"FAIL {n} wrapv ref {cc} compile: {cw.stderr[:500]}"
            rn = subprocess.run(
                ["timeout", "10", nat_bin], capture_output=True, text=True, env=san_env,
            )
            if rn.returncode != 0:
                return f"FAIL {n} wrapv ref run rc={rn.returncode}"
        else:
            if rs.returncode != 0:
                return (
                    f"FAIL {n}: strict C99 UBSan/ASan hit (rc={rs.returncode}): "
                    f"{rs.stderr[:400]}"
                )
            rn = rs
    else:
        nat_bin = os.path.join(PDIR, f"{n}_nat")
        c1 = subprocess.run(
            ["timeout", "60", cc, "-std=c99", "-O2", "-fwrapv", "-fno-strict-aliasing", "-w"]
            + inc + [nat_c, "-lm", "-o", nat_bin],
            capture_output=True, text=True,
        )
        if c1.returncode != 0:
            return f"FAIL {n} native {cc} compile: {c1.stderr[:500]}"
        rn = subprocess.run(
            ["timeout", "10", nat_bin], capture_output=True, text=True, env=san_env,
        )
        if rn.returncode != 0:
            return f"FAIL {n} native run rc={rn.returncode}"

    nat_lines = rn.stdout.strip().split("\n") if rn.stdout.strip() else []
    if len(nat_lines) != total:
        return f"FAIL {n} native line count mismatch ({len(nat_lines)} vs {total})"

    # PrintC leg: ALWAYS compiled WITHOUT -fwrapv/-fno-strict-aliasing under strict C99 UBSan/ASan!
    pc_bin = os.path.join(PDIR, f"{n}_printc_bin")
    cpc = subprocess.run(
        ["timeout", "60", "gcc", "-std=c99", "-O2", "-w"] + STRICT_SAN
        + ["-I", rt_dir, "-I", PDIR, pc_c, "-lm", "-o", pc_bin],
        capture_output=True, text=True,
    )
    if cpc.returncode != 0:
        return f"FAIL {n} PrintC strict C99 compile: {cpc.stderr[:500]}"
    rpc = subprocess.run(
        ["timeout", "10", pc_bin], capture_output=True, text=True, env=san_env,
    )
    if rpc.returncode != 0:
        return f"FAIL {n} PrintC strict C99 run rc={rpc.returncode}: {rpc.stderr[:300]}"
    pc_lines = rpc.stdout.strip().split("\n") if rpc.stdout.strip() else []
    err_pc = compare_lines(n, "PrintC-strict-UBSan", total, nat_lines, pc_lines)
    if err_pc:
        return err_pc

    # PrintCpp C++20 legs
    gpp_flags = (["-I", OUT] if use_gch else []) + ["-I", rt_dir]
    cxx_legs = [("g++", "gpp", [], gpp_flags)]
    if HAS_CLANGXX_SAN:
        clang_flags = (["-include-pch", pch_path] if use_pch else []) + ["-I", rt_dir]
        cxx_legs.append(("clang++", "clangxx_san", STRICT_SAN, clang_flags))
    else:
        cxx_legs.append(("g++", "gpp_san", STRICT_SAN, gpp_flags))

    for cxx, tag, extra, inc_flags in cxx_legs:
        binp = os.path.join(PDIR, f"{n}_{tag}")
        c2 = subprocess.run(
            ["timeout", "60", cxx, "-std=c++20", "-O2", "-w", "-DTQBE_CATCH_UB=1"] + extra
            + inc_flags + ["-I", PDIR, low_cpp, "-o", binp],
            capture_output=True, text=True,
        )
        if c2.returncode != 0:
            return f"FAIL {n} lowered {tag} compile: {c2.stderr[:500]}"
        rl = subprocess.run(
            ["timeout", "10", binp], capture_output=True, text=True, env=san_env,
        )
        if rl.returncode != 0:
            return f"FAIL {n} lowered {tag} run rc={rl.returncode}: {rl.stderr[:300]}"
        low_lines = rl.stdout.strip().split("\n") if rl.stdout.strip() else []
        err_cpp = compare_lines(n, tag, total, nat_lines, low_lines)
        if err_cpp:
            return err_cpp

    checked = sum(
        1 for la in nat_lines
        if not (n == "call_order" and any(x in la for x in ("k1 ", "k1n ", "k3c ")))
    )
    return ("PASS", checked, wrap_caught)

failures, rej_cnt, pass_cnt, case_cnt, wrap_cnt = [], 0, 0, 0, 0
with concurrent.futures.ThreadPoolExecutor(16) as ex:
    for res in ex.map(check_one, names):
        if isinstance(res, str):
            failures.append(res)
        elif res[0] == "REJ":
            rej_cnt += 1
        else:
            pass_cnt += 1
            case_cnt += res[1]
            wrap_cnt += res[2]

for f in failures:
    print(f, file=sys.stderr)
if failures:
    sys.exit(1)
if STRICT_UB and wrap_cnt != len(WRAPV_INTENTIONAL):
    print(
        f"FAIL: expected {len(WRAPV_INTENTIONAL)} intentional wrapv UB catches, got {wrap_cnt}",
        file=sys.stderr,
    )
    sys.exit(1)
mode_desc = (
    f"C0_STRICT_UB=1 ({pass_cnt - wrap_cnt} strict-clean + {wrap_cnt} wrapv-UB caught)"
    if STRICT_UB else "default"
)
print(
    f"Regression probes passed [PrintC strict-UBSan + PrintCpp ASan/UBSan, {mode_desc}]: "
    f"{pass_cnt} matched ({case_cnt} cases), {rej_cnt} rejected as expected."
)
PY

fail=0
if ! wait "$pid_gch"; then
  echo "FAIL: g++ precompiled header build failed:" >&2
  cat "$OUT/logs/pch_gpp.log" >&2 || true
  fail=1
fi
if [ -n "$pid_pch" ] && ! wait "$pid_pch"; then
  echo "FAIL: clang++ precompiled header build failed:" >&2
  cat "$OUT/logs/pch_clang.log" >&2 || true
  fail=1
fi
if ! wait "$pid_v1_d2"; then
  echo "FAIL: Steps 2-3 (V1 + D2 + PrintC) failed:" >&2
  fail=1
fi
cat "$OUT/logs/v1_d2.log"
echo "== 4. (Regression) all 111 adversarial differential probes under test/c0/probes/ =="
cat "$OUT/logs/probes.log"
if [ "$step4_rc" -ne 0 ]; then
  echo "FAIL: Step 4 (111 probes) exited with rc=$step4_rc" >&2
  fail=1
fi
if ! wait "$pid_neg_diag"; then
  echo "FAIL: Step 5 (negative diagnostics) failed:" >&2
  fail=1
fi
cat "$OUT/logs/neg_diag.log"

if [ "$fail" -ne 0 ]; then
  exit 1
fi

echo "== test/c0/run.sh: ALL PASSED =="
