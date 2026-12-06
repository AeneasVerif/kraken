#!/usr/bin/env bash
# C99 & Header PrintC UBSan/ASan, Rule-A6 trap-default, and C++20 extern-"C" ABI tests.
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
cd "$ROOT"

OUT_USER="${OUT+set}"
OUT="${OUT:-$(mktemp -d "${TMPDIR:-/tmp}/leanqbe-c99.XXXXXX")}"
cleanup() {
  if [ -z "$OUT_USER" ]; then
    rm -rf "$OUT"
  fi
}
trap cleanup EXIT
echo "outputs in $OUT"

# Toolchain compiler discovery (prefer PATH, fall back to elan toolchain clang + gcc stddef include)
CLANG_BIN="$(command -v clang || true)"
if [ -z "$CLANG_BIN" ]; then
  TOOLCHAIN_CLANG="$HOME/.elan/toolchains/leanprover--lean4-nightly---nightly-2026-11-08/bin/clang"
  if [ -x "$TOOLCHAIN_CLANG" ]; then
    CLANG_BIN="$TOOLCHAIN_CLANG"
  fi
fi
GCC_INC_DIR="$(gcc -print-file-name=include 2>/dev/null || true)"
CLANG_EXTRA_FLAGS=()
if [ -n "$CLANG_BIN" ] && [ -n "$GCC_INC_DIR" ] && [ -d "$GCC_INC_DIR" ]; then
  if ! echo '#include <stddef.h>' | "$CLANG_BIN" -x c - -fsyntax-only >/dev/null 2>&1; then
    CLANG_EXTRA_FLAGS=(-isystem "$GCC_INC_DIR")
  fi
fi
if [ -n "$CLANG_BIN" ]; then
  if echo 'int main(void){return 0;}' | "$CLANG_BIN" "${CLANG_EXTRA_FLAGS[@]}" \
      -fsanitize=undefined,signed-integer-overflow,shift -fsanitize-trap=all \
      -x c - -c -o "$OUT/probe_clang_ub.o" 2>/dev/null; then
    CLANG_EXTRA_FLAGS+=(-fsanitize=undefined,signed-integer-overflow,shift -fsanitize-trap=all)
    rm -f "$OUT/probe_clang_ub.o"
  fi
fi

echo "== 1. build PrintCTest & generate C99 + .h suites into $OUT =="
if [ "${SKIP_BUILD:-0}" != "1" ]; then
  timeout 600 lake build --wfail LeanQbe.T.PrintC LeanQbe.T.Driver leanqbe LeanQbeTest.T.PrintCTest
else
  echo "SKIP_BUILD=1: skipping lake build"
fi
timeout 120 lake env lean --run LeanQbeTest/T/PrintCTest.lean "$OUT"

RT_INC="$ROOT/LeanQbe/T/Runtime"
STRICT_C99="-std=c99 -O2 -Wall -Wextra -Werror -Wpedantic -fsanitize=undefined,address,signed-integer-overflow,shift -fno-sanitize-recover=all"

echo "== 2. Compile all generated C99 TUs under strict GCC UBSan/ASan (-Wpedantic) & Clang C99 =="
for cfile in "$OUT"/gen_*.c; do
  bn="$(basename "$cfile")"
  timeout 60 gcc $STRICT_C99 -I"$RT_INC" -c "$cfile" -o "$OUT/$bn.gcc.o"
  if [ -n "$CLANG_BIN" ]; then
    timeout 60 "$CLANG_BIN" "${CLANG_EXTRA_FLAGS[@]}" -std=c99 -O2 -Wall -Wextra -Werror -Wpedantic \
      -I"$RT_INC" -c "$cfile" -o "$OUT/$bn.clang.o"
  fi
done

echo "== 3. Verify all emitted .h headers compile standalone in C99 and C++20 =="
for hfile in "$OUT"/gen_*.h; do
  bn="$(basename "$hfile")"
  timeout 60 gcc -std=c99 -O2 -Wall -Wextra -Werror -Wpedantic -I"$OUT" -x c - -c -o /dev/null <<EOF
#include "$bn"
EOF
  timeout 60 g++ -std=c++20 -O2 -Wall -Wextra -Werror -I"$OUT" -x c++ - -c -o /dev/null <<EOF
#include "$bn"
EOF
done

echo "== 4. Run test_c_ub (UBSan + ASan + sparse mem + Rule A6 catch + ChaCha/Bignum/LRAT/ext) =="
timeout 60 gcc $STRICT_C99 -DTQBE_C_CATCH_UB=1 -DTQBE_C_EXIT_CALLBACK=1 -DTQBE_C_MEM_CALLBACKS=1 \
  -I"$RT_INC" -I"$OUT" "$ROOT/test/c/test_c_ub.c" \
  "$OUT/gen_edge.c" "$OUT/gen_chacha.c" "$OUT/gen_bignum.c" "$OUT/gen_lrat.c" "$OUT/gen_ext.c" \
  -lm -o "$OUT/test_c_ub"
ASAN_OPTIONS="detect_leaks=0" timeout 60 "$OUT/test_c_ub"

echo "== 5. Run test_c_trap_default (Rule A6 __builtin_trap default + C++20 extern C link) =="
timeout 60 gcc $STRICT_C99 -I"$RT_INC" -I"$OUT" "$ROOT/test/c/test_c_trap_default.c" \
  "$OUT/gen_edge.c" "$OUT/gen_ext.c" -lm -o "$OUT/test_c_trap_default"
ASAN_OPTIONS="detect_leaks=0" timeout 60 "$OUT/test_c_trap_default"

# Also link standalone UnionFind C99 + C++20 extern "C" caller
timeout 60 g++ -std=c++20 -O2 -Wall -Wextra -Werror -fsanitize=undefined,address \
  -I"$OUT" -x c++ - -x none "$OUT/gen_uf.c.gcc.o" \
  -o "$OUT/test_cpp_link" <<'EOF'
#include "gen_uf.h"
#include <cstdint>
int main() {
  uint64_t p[16];
  for (uint64_t i = 0; i < 16; ++i) p[i] = i;
  fn_union(reinterpret_cast<uint64_t>(p), 3ULL, 9ULL);
  return find(reinterpret_cast<uint64_t>(p), 3ULL) ==
         find(reinterpret_cast<uint64_t>(p), 9ULL) ? 0 : 1;
}
EOF
ASAN_OPTIONS="detect_leaks=0" timeout 60 "$OUT/test_cpp_link"

echo "== 6. Verify leanqbe CLI --emit=c99, --emit=h, and --sym-prefix end-to-end =="
.lake/build/bin/leanqbe --emit=c99 -o "$OUT/cli_lrat.c" --header "$OUT/cli_lrat.h" lrat_bytes
.lake/build/bin/leanqbe --emit=c99 --sym-prefix c0_ -o "$OUT/cli_lrat_pfx.c" \
  --header "$OUT/cli_lrat_pfx.h" lrat_bytes
timeout 60 gcc $STRICT_C99 -I"$RT_INC" -I"$OUT" -c "$OUT/cli_lrat.c" -o "$OUT/cli_lrat.o"
timeout 60 gcc $STRICT_C99 -I"$RT_INC" -I"$OUT" -c "$OUT/cli_lrat_pfx.c" -o "$OUT/cli_lrat_pfx.o"
timeout 60 gcc -std=c99 -O2 -Wall -Wextra -Werror -Wpedantic -I"$OUT" -x c - -c -o /dev/null <<'EOF'
#include "cli_lrat.h"
#include "cli_lrat_pfx.h"
EOF

echo "== test/c/run.sh: ALL PASSED =="
