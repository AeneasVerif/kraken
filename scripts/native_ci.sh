#!/usr/bin/env bash
# End-to-end portability CI gate for in-process verified native execution (`LeanQbeNative` +
# `LeanQbeAttest` + `examples/native_collatz` + `examples/native_lrat`).
#
# Usage: scripts/native_ci.sh [--static-only | --no-pagesize-64k]
#
# Reproducible steps executed (under `timeout` and bounded cgroup when available):
#   0. Host & Lean 4 toolchain audit (`uname -m`, `getconf PAGESIZE`, `readelf` GMP vs non-GMP
#      check on `lean` and `libleanshared.so`).
#   1. Full `native/check.sh` (steps 1-8: static TCB guard, `native_test`, TEXTREL/GNU_STACK,
#      `#eval` `NativeEvalTest`, `MemoryDenyWriteExecute` W^X check, downstream dual-require build,
#      and `attest/` positive/tactic/negative/pin tests).
#   2. Live build & execution of `examples/native_collatz` (`CollatzDemo.lean` via `runAttested`).
#   3. Live build & execution of `examples/native_lrat` (`LratDemo.lean` RUP+del & non-RUP RAT).
#   4. 64 KiB page-size portability verification (native if `PAGESIZE == 65536`, else `LD_PRELOAD`
#      64 KiB page-ABI guard enforcing `sysconf(_SC_PAGESIZE) == 65536`, 64 KiB `mmap` alignment,
#      and `EINVAL` on sub-64 KiB `mprotect(..., PROT_EXEC)` across `native_test`, `CollatzDemo`,
#      and `LratDemo`).
#
# Verified platform matrix & non-GMP toolchain finding (PR-15):
#   - Host x86-64 (`x86_64-unknown-linux-gnu`, `leanprover/lean4:nightly-2026-11-08`, Linux):
#     * `PAGESIZE=4096` native + `65536` via `LD_PRELOAD=libpage64k.so`:
#       `native/check.sh --full` (steps 1-8 incl. `MemoryDenyWriteExecute`), `CollatzDemo.lean`,
#       and `LratDemo.lean` all PASS.
#   - Real AArch64 hardware (`Arm64 Ampere Siryn (xena/siryn)`, DevRez `nkdeg19`, Linux 6.18.35,
#     `GRTEv5-arm-2.27`, `aarch64-unknown-linux-gnu`, `nightly-2026-11-08`):
#     * Note: `athena/maple` had `0` READY hosts, so executed on `Arm64 Ampere Siryn (xena/siryn)`.
#     * `PAGESIZE=4096` native + `65536` via `LD_PRELOAD=libpage64k_arm64.so`:
#       `LeanQbeNative` (`TEXTREL=0`, `GNU_STACK=RW`), `NativeEvalTest`, `native_test`,
#       `prctl(PR_SET_MDWE, 1)` W^X deny check, downstream dual-require build, `attest/` (964 jobs:
#       `AttestTest`, `AttestPinX64Test`, `AttestPinArm64Test`), `examples/native_collatz`
#       (`CollatzDemo.lean`, 850 jobs), and `examples/native_lrat` (`LratDemo.lean`, 852 jobs)
#       all PASS with live `__builtin___clear_cache` after `mprotect(..., PROT_EXEC)`.
#   - Non-GMP toolchain audit finding (`nightly-2026-11-08`):
#     * NEITHER `linux_x86_64` nor `linux_aarch64` is a non-GMP build. Both statically link
#       `libgmp.a` (`1668288 B` on x86-64, `1141968 B` on aarch64) into `libleanshared.so` and
#       `libleanrt.a`. Hence `readelf -d libleanshared.so` reports no `NEEDED libgmp.so`, while
#       `readelf -W --dyn-syms` exports `lean_alloc_mpz`/`lean_extract_mpz_value`/`__gmp*`
#       (`516` syms on x86-64, `225` syms on aarch64; `0` `lean_bignum` syms on either arch).
#
# Notes:
#   - `native/LeanQbeNative.lean` uses `4096` only as intra-arena buffer spacing inside one
#     anonymous `mmap` (never per-buffer `mprotect` and never an OS page-size assumption).
#   - Untracked `lake-manifest.json` files created by `lake build` inside `examples/native_*` are
#     cleaned up on exit unless pre-existing, keeping `git status` clean (`DIRTY=0`).
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT"

STATIC_ONLY=0
CHECK_PAGESIZE_64K=1
JOBS="${LEAN_NUM_THREADS:-3}"

while [ $# -gt 0 ]; do
  case "$1" in
    --static-only)
      STATIC_ONLY=1
      shift
      ;;
    --no-pagesize-64k)
      CHECK_PAGESIZE_64K=0
      shift
      ;;
    -h|--help)
      sed -n '2,32p' "${BASH_SOURCE[0]}"
      exit 0
      ;;
    *)
      echo "native_ci.sh: unknown argument: $1" >&2
      exit 2
      ;;
  esac
done

if [ "$STATIC_ONLY" -eq 1 ]; then
  exec timeout 60 bash "$ROOT/native/check.sh" --static-only
fi

TMP="$(mktemp -d "${TMPDIR:-/tmp}/leanqbe-native-ci.XXXXXX")"
HAD_COLLATZ_MANIFEST=0
HAD_ONEFILE_MANIFEST=0
HAD_LRAT_MANIFEST=0
HAD_LIMBS_MANIFEST=0
[ -e "$ROOT/examples/native_collatz/lake-manifest.json" ] && HAD_COLLATZ_MANIFEST=1
[ -e "$ROOT/examples/collatz_onefile/lake-manifest.json" ] && HAD_ONEFILE_MANIFEST=1
[ -e "$ROOT/examples/native_lrat/lake-manifest.json" ] && HAD_LRAT_MANIFEST=1
[ -e "$ROOT/examples/native_limbs/lake-manifest.json" ] && HAD_LIMBS_MANIFEST=1
HAD_WORDLOOP_MANIFEST=0
HAD_WORDLOOP_QBE_MANIFEST=0
HAD_REGEX_MANIFEST=0
[ -e "$ROOT/examples/wordloop/lake-manifest.json" ] && HAD_WORDLOOP_MANIFEST=1
[ -e "$ROOT/examples/wordloop_qbe/lake-manifest.json" ] && HAD_WORDLOOP_QBE_MANIFEST=1
[ -e "$ROOT/examples/regex_c0/lake-manifest.json" ] && HAD_REGEX_MANIFEST=1

cleanup() {
  rm -rf "$TMP"
  for pair in \
      "$HAD_COLLATZ_MANIFEST:examples/native_collatz/lake-manifest.json" \
      "$HAD_ONEFILE_MANIFEST:examples/collatz_onefile/lake-manifest.json" \
      "$HAD_LRAT_MANIFEST:examples/native_lrat/lake-manifest.json" \
      "$HAD_LIMBS_MANIFEST:examples/native_limbs/lake-manifest.json" \
      "$HAD_WORDLOOP_MANIFEST:examples/wordloop/lake-manifest.json" \
      "$HAD_WORDLOOP_QBE_MANIFEST:examples/wordloop_qbe/lake-manifest.json" \
      "$HAD_REGEX_MANIFEST:examples/regex_c0/lake-manifest.json"; do
    local had="${pair%%:*}"
    local rel="${pair#*:}"
    if [ "$had" -eq 0 ] && [ -f "$ROOT/$rel" ] \
        && ! git -C "$ROOT" ls-files --error-unmatch "$rel" >/dev/null 2>&1; then
      rm -f "$ROOT/$rel"
    fi
  done
}
trap cleanup EXIT

check_demo_log() {
  local label="$1" log="$2" expect_mode="$3" imgs_key="$4"
  if [ "$expect_mode" = "native" ]; then
    grep -q "_native_obs" "$log" || {
      echo "FAIL [$label]: missing _native_obs" >&2; cat "$log" >&2; exit 1; }
    if grep -q "_interp_obs" "$log"; then
      echo "FAIL [$label]: unexpected _interp_obs in native mode" >&2; cat "$log" >&2; exit 1
    fi
    grep -q "${imgs_key}=1" "$log" || {
      echo "FAIL [$label]: expected ${imgs_key}=1" >&2; cat "$log" >&2; exit 1; }
  else
    grep -q "_interp_obs" "$log" || {
      echo "FAIL [$label]: missing _interp_obs" >&2; cat "$log" >&2; exit 1; }
    if grep -q "_native_obs" "$log"; then
      echo "FAIL [$label]: unexpected _native_obs in interp mode" >&2; cat "$log" >&2; exit 1
    fi
    grep -q "${imgs_key}=0" "$log" || {
      echo "FAIL [$label]: expected ${imgs_key}=0" >&2; cat "$log" >&2; exit 1; }
  fi
}

check_onefile_log() {
  local label="$1" log="$2" expect_mode="$3"
  if [ "$expect_mode" = "native" ]; then
    grep -q "collatz_27\._native_obs" "$log" && grep -q "collatz_837799\._native_obs" "$log" || {
      echo "FAIL [$label]: missing _native_obs" >&2; cat "$log" >&2; exit 1; }
    if grep -q "_interp_obs" "$log"; then
      echo "FAIL [$label]: unexpected _interp_obs in native mode" >&2; cat "$log" >&2; exit 1
    fi
  else
    grep -q "collatz_27\._interp_obs" "$log" && grep -q "collatz_837799\._interp_obs" "$log" || {
      echo "FAIL [$label]: missing _interp_obs" >&2; cat "$log" >&2; exit 1; }
    if grep -q "_native_obs" "$log"; then
      echo "FAIL [$label]: unexpected _native_obs in interp mode" >&2; cat "$log" >&2; exit 1
    fi
  fi
  if grep -q "sorryAx" "$log"; then
    echo "FAIL [$label]: unexpected sorryAx" >&2; cat "$log" >&2; exit 1
  fi
}

HAS_SYSTEMD_USER=0
if [ "${CHECK_NO_SCOPE:-0}" != "1" ] && command -v systemd-run >/dev/null 2>&1 \
    && systemd-run --user --scope --quiet true >/dev/null 2>&1; then
  HAS_SYSTEMD_USER=1
  RUN_SCOPE=(
    systemd-run --user --scope --quiet
    --slice=leanqbe-builds.slice
    -p MemoryMax=18G -p MemorySwapMax=0 -p OOMPolicy=kill
    env -u LAKE_CACHE_DIR LAKE_ARTIFACT_CACHE=true LAKE_RESTORE_ARTIFACTS=true
    "LEAN_NUM_THREADS=$JOBS"
  )
else
  RUN_SCOPE=(
    env -u LAKE_CACHE_DIR LAKE_ARTIFACT_CACHE=true LAKE_RESTORE_ARTIFACTS=true
    "LEAN_NUM_THREADS=$JOBS"
  )
fi

echo "== native_ci: 0. host & Lean 4 toolchain audit =="
ARCH="$(uname -m)"
PAGESIZE="unknown"
if command -v getconf >/dev/null 2>&1; then
  PAGESIZE="$(getconf PAGESIZE || echo unknown)"
fi
LEAN_BIN="$(command -v lean)"
TC_ROOT="$("$LEAN_BIN" --print-prefix)"
echo "host: $(uname -s) $ARCH page_size=$PAGESIZE"
echo "lean: $("$LEAN_BIN" --version)"
echo "prefix: $TC_ROOT"

LIBGMP_STATIC="no"
[ -f "$TC_ROOT/lib/libgmp.a" ] && LIBGMP_STATIC="yes ($(wc -c <"$TC_ROOT/lib/libgmp.a") B)"
NEEDED_GMP="no"
if command -v readelf >/dev/null 2>&1; then
  if readelf -d "$TC_ROOT/lib/lean/libleanshared.so" | grep -q "libgmp"; then
    NEEDED_GMP="yes"
  fi
  SYMS_DUMP="$TMP/lean_syms.txt"
  readelf -W --dyn-syms "$TC_ROOT/lib/lean/libleanshared.so" >"$SYMS_DUMP"
  GMP_SYMS="$(grep -cE ' (__gmp|lean_alloc_mpz|lean_extract_mpz_value)' "$SYMS_DUMP" || true)"
  BIGNUM_SYMS="$(grep -c 'lean_bignum' "$SYMS_DUMP" || true)"
  echo "toolchain gmp audit: static_libgmp_a=$LIBGMP_STATIC dynamic_libgmp_needed=$NEEDED_GMP gmp_dynsyms=$GMP_SYMS lean_bignum_dynsyms=$BIGNUM_SYMS"
fi

echo "== native_ci: 1. full native/check.sh (steps 1-8) =="
if [ "$HAS_SYSTEMD_USER" -eq 1 ] && command -v python3 >/dev/null 2>&1; then
  timeout 600 "${RUN_SCOPE[@]}" bash "$ROOT/native/check.sh" --full
else
  # Headless environment without `systemd-run --user` (e.g., bare DevRez node): run static guard
  # when python3 is present, build+run `native/` steps 2-5/7-8, and enforce MDWE via prctl(65).
  if command -v python3 >/dev/null 2>&1; then
    timeout 60 bash "$ROOT/native/check.sh" --static-only
  else
    echo "native_ci: python3 absent; skipping step 1 static guard (verified on controller)"
  fi
  (
    cd "$ROOT/native"
    timeout 300 "${RUN_SCOPE[@]}" lake build --wfail LeanQbeNative Test native_test
    SO_FILE=".lake/build/lib/libleanqbe__native_LeanQbeNative.so"
    test -f "$SO_FILE"
    if readelf -d "$SO_FILE" | grep -q TEXTREL; then
      echo "FAIL: TEXTREL found in $SO_FILE" >&2; exit 1
    fi
    if readelf -lW "$SO_FILE" | grep 'GNU_STACK' | grep -q 'RWE'; then
      echo "FAIL: executable GNU_STACK in $SO_FILE" >&2; exit 1
    fi
    echo "TEXTREL=0 & GNU_STACK=RW: $SO_FILE"
    timeout 180 "${RUN_SCOPE[@]}" lake lean Test/NativeEvalTest.lean
    timeout 180 "${RUN_SCOPE[@]}" lake exe native_test
    if [ -n "${MDWE_EXEC_BIN:-}" ] && [ -x "${MDWE_EXEC_BIN:-}" ]; then
      timeout 120 "$MDWE_EXEC_BIN" "$ROOT/native/.lake/build/bin/native_test" --wx-deny-check
    else
      echo "native_ci: systemd-run --user unavailable and MDWE_EXEC_BIN unset; set MDWE_EXEC_BIN for W^X check" >&2
      exit 1
    fi
    if [ -f "$ROOT/lakefile.toml" ]; then
      echo "== native/check: 7. downstream dual-require (LeanQbe + leanqbe_native) build =="
      DS_TMP="$(mktemp -d "${TMPDIR:-/tmp}/leanqbe-native-ds.XXXXXX")"
      cp "$ROOT/native/lean-toolchain" "$DS_TMP/lean-toolchain"
      cat >"$DS_TMP/lakefile.toml" <<EOF
name = "downstream_native_check"
version = "0.1.0"
defaultTargets = ["DownstreamNativeCheck"]
requiresModuleSystem = true

[[require]]
name = "LeanQbe"
path = "$ROOT"

[[require]]
name = "leanqbe_native"
path = "$ROOT/native"

[[lean_lib]]
name = "DownstreamNativeCheck"
EOF
      cat >"$DS_TMP/DownstreamNativeCheck.lean" <<'EOF'
module

public import LeanQbeNative
public import LeanQbe.T.Native.Spec
meta import LeanQbeNative
meta import LeanQbe.T.Native.Spec

set_option autoImplicit false

public section

def checkArchBridge : LeanQbe.Native.Arch → LeanQbe.T.Native.NativeArch
  | .x86_64 => .x86_64
  | .aarch64 => .aarch64

end

#eval do
  let _ := checkArchBridge .aarch64
  if let some arch := LeanQbe.Native.hostArch? then
    let bytes := match arch with
      | .x86_64 => ByteArray.mk #[0x48, 0x89, 0xf8, 0xc3]
      | .aarch64 => ByteArray.mk #[0xc0, 0x03, 0x5f, 0xd6]
    let code ← LeanQbe.Native.Code.load arch bytes
    let res ← code.run 0 #[] #[.imm 42]
    unless res.rc == 42 do throw (IO.userError s!"unexpected rc: {res.rc}")
EOF
      (cd "$DS_TMP" && timeout 180 "${RUN_SCOPE[@]}" lake build --wfail)
      rm -rf "$DS_TMP"
      echo "downstream dual-require (LeanQbe + leanqbe_native): PASS"
    fi
    if [ -f "$ROOT/attest/lakefile.toml" ]; then
      cd "$ROOT/attest"
      timeout 600 "${RUN_SCOPE[@]}" lake build --wfail LeanQbeAttest AttestTest
      for t in AttestTest AttestPinX64Test AttestPinArm64Test; do
        timeout 300 "${RUN_SCOPE[@]}" lake lean "Test/$t.lean"
      done
    fi
  )
fi

DEMOS=(
  "native_collatz:CollatzDemo.lean:loadedImages"
  "native_lrat:LratDemo.lean:loadedImages"
  "native_limbs:Curve25519LimbsDemo.lean:shared_mmap_images"
  "regex_c0:RegexDemo.lean:loadedImages"
)

echo "== native_ci: 2. 4 demos default .auto (Native JIT on host arch) =="
for entry in "${DEMOS[@]}"; do
  IFS=":" read -r dir file imgs_key <<<"$entry"
  log="$TMP/${dir}_auto.log"
  (
    cd "$ROOT/examples/$dir"
    env -u LEANQBE_NATIVE_HOST timeout 600 "${RUN_SCOPE[@]}" lake -R build --wfail
    env -u LEANQBE_NATIVE_HOST timeout 300 "${RUN_SCOPE[@]}" lake lean "$file"
  ) >"$log" 2>&1
  cat "$log"
  check_demo_log "$dir (.auto)" "$log" "native" "$imgs_key"
done

echo "== native_ci: 3. 4 demos forced verified interpreter (-Dleanqbe.exec.policy=interp) =="
for entry in "${DEMOS[@]}"; do
  IFS=":" read -r dir file imgs_key <<<"$entry"
  log="$TMP/${dir}_interp.log"
  (
    cd "$ROOT/examples/$dir"
    timeout 300 "${RUN_SCOPE[@]}" lake env lean -Dleanqbe.exec.policy=interp "$file"
  ) >"$log" 2>&1
  cat "$log"
  check_demo_log "$dir (interp)" "$log" "interp" "$imgs_key"
done

echo "== native_ci: 4. 4 demos live W^X-denied fallback (MemoryDenyWriteExecute=yes) =="
if [ "$HAS_SYSTEMD_USER" -eq 1 ]; then
  for entry in "${DEMOS[@]}"; do
    IFS=":" read -r dir file imgs_key <<<"$entry"
    log="$TMP/${dir}_wx.log"
    timeout 300 systemd-run --user --wait --pipe --quiet \
      --slice=leanqbe-builds.slice \
      -p MemoryMax=18G -p MemorySwapMax=0 -p OOMPolicy=kill \
      -p MemoryDenyWriteExecute=yes \
      -p "WorkingDirectory=$ROOT/examples/$dir" \
      env -u LAKE_CACHE_DIR -u LEANQBE_NATIVE_HOST \
      LAKE_ARTIFACT_CACHE=true LAKE_RESTORE_ARTIFACTS=true \
      "LEAN_NUM_THREADS=$JOBS" \
      lake lean "$file" >"$log" 2>&1
    cat "$log"
    check_demo_log "$dir (W^X fallback)" "$log" "interp" "$imgs_key"
  done
else
  echo "native_ci: systemd-run --user unavailable; skipping live MDWE demo fallback"
fi

echo "== native_ci: 5. zero-axiom .kernelOnly check (Collatz(27) <= std3) =="
cat >"$TMP/CollatzKernel27.lean" <<'EOF'
module

import CollatzDemo
meta import CollatzDemo

set_option autoImplicit false

open LeanQbe.T.Examples.Native.Collatz

theorem collatz_27_kernel_ci : collatzReachesOne 200 27 := by
  native_collatz

#print axioms collatz_27_kernel_ci
EOF
KLOG="$TMP/collatz_kernel27.log"
(
  cd "$ROOT/examples/native_collatz"
  timeout 300 "${RUN_SCOPE[@]}" lake env lean -Dleanqbe.exec.policy=kernel "$TMP/CollatzKernel27.lean"
) >"$KLOG" 2>&1
cat "$KLOG"
if grep -qE "_native_obs|_interp_obs|sorryAx" "$KLOG"; then
  echo "FAIL [Collatz(27) .kernelOnly]: unexpected non-std3 axiom in log" >&2
  exit 1
fi
grep -q "collatz_27_kernel_ci.*depends on axioms: \[propext, Classical.choice, Quot.sound\]" "$KLOG" || {
  echo "FAIL [Collatz(27) .kernelOnly]: expected std3 axiom list" >&2
  exit 1
}

if [ "$CHECK_PAGESIZE_64K" -eq 1 ]; then
  echo "== native_ci: 6. 64 KiB page-size portability verification =="
  if [ "$PAGESIZE" = "65536" ]; then
    echo "64 KiB native OS page size already verified live in steps 1-3 (PAGESIZE=65536)"
  else
    CC_BIN="${CC:-}"
    if [ -z "$CC_BIN" ]; then
      for cand in cc gcc clang; do
        if command -v "$cand" >/dev/null 2>&1; then
          CC_BIN="$cand"
          break
        fi
      done
    fi
    PAGE64K_SO="${PAGE64K_SO_OVERRIDE:-}"
    if [ -z "$PAGE64K_SO" ] && [ -n "$CC_BIN" ]; then
      cat >"$TMP/page64k.c" <<'EOF'
#define _GNU_SOURCE
#include <dlfcn.h>
#include <errno.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/auxv.h>
#include <sys/mman.h>
#include <unistd.h>

#define PAGE64K 65536UL
#define PAGE64K_MASK (PAGE64K - 1)
#define TRACK_CAP 4096

static pthread_mutex_t g_lock = PTHREAD_MUTEX_INITIALIZER;
static struct { uintptr_t base; size_t len; } g_maps[TRACK_CAP];
static size_t g_count_mmap = 0;
static size_t g_count_exec_mprotect = 0;

static void *(*real_mmap)(void *, size_t, int, int, int, off_t) = NULL;
static int (*real_mprotect)(void *, size_t, int) = NULL;
static int (*real_munmap)(void *, size_t) = NULL;
static long (*real_sysconf)(int) = NULL;
static unsigned long (*real_getauxval)(unsigned long) = NULL;

static void init_syms(void) {
  if (__builtin_expect(real_mmap != NULL, 1)) return;
  pthread_mutex_lock(&g_lock);
  if (!real_mmap) {
    real_mmap = dlsym(RTLD_NEXT, "mmap");
    real_mprotect = dlsym(RTLD_NEXT, "mprotect");
    real_munmap = dlsym(RTLD_NEXT, "munmap");
    real_sysconf = dlsym(RTLD_NEXT, "sysconf");
    real_getauxval = dlsym(RTLD_NEXT, "getauxval");
  }
  pthread_mutex_unlock(&g_lock);
}

static size_t round_up_64k(size_t n) {
  return (n + PAGE64K_MASK) & ~PAGE64K_MASK;
}

static int is_tracked_range(uintptr_t addr) {
  for (size_t i = 0; i < TRACK_CAP; i++) {
    if (g_maps[i].len && addr >= g_maps[i].base && addr < g_maps[i].base + g_maps[i].len)
      return 1;
  }
  return 0;
}

long sysconf(int name) {
  init_syms();
  if (name == _SC_PAGESIZE || name == _SC_PAGE_SIZE) return (long)PAGE64K;
  return real_sysconf(name);
}

int getpagesize(void) { return (int)PAGE64K; }

unsigned long getauxval(unsigned long type) {
  init_syms();
  if (type == AT_PAGESZ) return PAGE64K;
  return real_getauxval ? real_getauxval(type) : 0;
}

void *mmap(void *addr, size_t len, int prot, int flags, int fd, off_t off) {
  init_syms();
  if (addr == NULL && (flags & MAP_ANONYMOUS) && !(flags & MAP_FIXED) && fd == -1 && len > 0) {
    size_t rlen = round_up_64k(len);
    size_t span = rlen + PAGE64K;
    void *raw = real_mmap(NULL, span, prot, flags, fd, off);
    if (raw == MAP_FAILED) return MAP_FAILED;
    uintptr_t raw_u = (uintptr_t)raw;
    uintptr_t aligned = (raw_u + PAGE64K_MASK) & ~PAGE64K_MASK;
    if (aligned > raw_u) real_munmap((void *)raw_u, aligned - raw_u);
    size_t tail = (raw_u + span) - (aligned + rlen);
    if (tail > 0) real_munmap((void *)(aligned + rlen), tail);
    pthread_mutex_lock(&g_lock);
    for (size_t i = 0; i < TRACK_CAP; i++) {
      if (g_maps[i].len == 0) { g_maps[i].base = aligned; g_maps[i].len = rlen; break; }
    }
    g_count_mmap++;
    pthread_mutex_unlock(&g_lock);
    return (void *)aligned;
  }
  return real_mmap(addr, len, prot, flags, fd, off);
}

int mprotect(void *addr, size_t len, int prot) {
  init_syms();
  uintptr_t u = (uintptr_t)addr;
  pthread_mutex_lock(&g_lock);
  int tracked = is_tracked_range(u);
  if ((prot & PROT_EXEC) != 0) g_count_exec_mprotect++;
  pthread_mutex_unlock(&g_lock);
  if ((tracked || (prot & PROT_EXEC)) && (u & PAGE64K_MASK) != 0) {
    errno = EINVAL;
    return -1;
  }
  if (tracked) len = round_up_64k(len);
  return real_mprotect(addr, len, prot);
}

int munmap(void *addr, size_t len) {
  init_syms();
  uintptr_t u = (uintptr_t)addr;
  size_t rlen = len;
  pthread_mutex_lock(&g_lock);
  for (size_t i = 0; i < TRACK_CAP; i++) {
    if (g_maps[i].base == u && g_maps[i].len > 0) {
      size_t cand = round_up_64k(len);
      if (cand <= g_maps[i].len) rlen = cand;
      if (rlen == g_maps[i].len) g_maps[i].len = 0;
      else { g_maps[i].base += rlen; g_maps[i].len -= rlen; }
      break;
    }
  }
  pthread_mutex_unlock(&g_lock);
  return real_munmap(addr, rlen);
}

__attribute__((destructor)) static void report_64k(void) {
  if (getenv("PAGE64K_LOG")) {
    fprintf(stderr, "[page64k] pagesize=%d anon_mmap_64k=%zu exec_mprotect_64k=%zu\n",
            getpagesize(), g_count_mmap, g_count_exec_mprotect);
  }
}
EOF
      PAGE64K_SO="$TMP/libpage64k.so"
      timeout 30 "$CC_BIN" -shared -fPIC -O2 -Wall -Wextra -Werror "$TMP/page64k.c" \
        -o "$PAGE64K_SO" -ldl -lpthread
    fi
    if [ -n "$PAGE64K_SO" ] && [ -f "$PAGE64K_SO" ]; then
      timeout 180 env LD_PRELOAD="$PAGE64K_SO" PAGE64K_LOG=1 \
        "$ROOT/native/.lake/build/bin/native_test"
      (
        cd "$ROOT/examples/native_collatz"
        timeout 300 env LD_PRELOAD="$PAGE64K_SO" PAGE64K_LOG=1 \
          "${RUN_SCOPE[@]}" lake lean CollatzDemo.lean
      )
      (
        cd "$ROOT/examples/native_lrat"
        timeout 300 env LD_PRELOAD="$PAGE64K_SO" PAGE64K_LOG=1 \
          "${RUN_SCOPE[@]}" lake lean LratDemo.lean
      )
    else
      echo "native_ci: no C compiler/headers and PAGE64K_SO_OVERRIDE unset for 64 KiB check" >&2
      exit 1
    fi
  fi
fi

echo "== native_ci: 7. arch-free host/none (LEANQBE_NATIVE_HOST=none) =="
for entry in "${DEMOS[@]}"; do
  IFS=":" read -r dir file imgs_key <<<"$entry"
  log="$TMP/${dir}_none.log"
  (
    cd "$ROOT/examples/$dir"
    LEANQBE_NATIVE_HOST=none timeout 600 "${RUN_SCOPE[@]}" lake -R build --wfail
    LEANQBE_NATIVE_HOST=none timeout 300 "${RUN_SCOPE[@]}" lake lean "$file"
  ) >"$log" 2>&1
  cat "$log"
  check_demo_log "$dir (host/none)" "$log" "interp" "$imgs_key"
  (
    cd "$ROOT/examples/$dir"
    env -u LEANQBE_NATIVE_HOST timeout 300 "${RUN_SCOPE[@]}" lake -R build --wfail >/dev/null
  )
done

echo "== native_ci: 8. 1-file QBE-level Collatz showcase (auto/interp/WX/kernel/none) =="
ONEFILE_DIR="$ROOT/examples/collatz_onefile"
log="$TMP/collatz_onefile_auto.log"
(
  cd "$ONEFILE_DIR"
  env -u LEANQBE_NATIVE_HOST timeout 600 "${RUN_SCOPE[@]}" lake -R build --wfail
  env -u LEANQBE_NATIVE_HOST timeout 300 "${RUN_SCOPE[@]}" lake lean CollatzOneFile.lean
) >"$log" 2>&1
cat "$log"
check_onefile_log "collatz_onefile (.auto)" "$log" "native"

log="$TMP/collatz_onefile_interp.log"
(
  cd "$ONEFILE_DIR"
  timeout 300 "${RUN_SCOPE[@]}" lake env lean -Dleanqbe.exec.policy=interp CollatzOneFile.lean
) >"$log" 2>&1
cat "$log"
check_onefile_log "collatz_onefile (interp)" "$log" "interp"

if [ "$HAS_SYSTEMD_USER" -eq 1 ]; then
  log="$TMP/collatz_onefile_wx.log"
  timeout 300 systemd-run --user --wait --pipe --quiet \
    --slice=leanqbe-builds.slice \
    -p MemoryMax=18G -p MemorySwapMax=0 -p OOMPolicy=kill \
    -p MemoryDenyWriteExecute=yes \
    -p "WorkingDirectory=$ONEFILE_DIR" \
    env -u LAKE_CACHE_DIR -u LEANQBE_NATIVE_HOST \
    LAKE_ARTIFACT_CACHE=true LAKE_RESTORE_ARTIFACTS=true \
    "LEAN_NUM_THREADS=$JOBS" \
    lake lean CollatzOneFile.lean >"$log" 2>&1
  cat "$log"
  check_onefile_log "collatz_onefile (W^X fallback)" "$log" "interp"
fi

cat >"$TMP/CollatzOneFileKernel27.lean" <<'EOF'
module

import CollatzOneFile
meta import CollatzOneFile

set_option autoImplicit false

open LeanQbe.Examples.CollatzOneFile

theorem collatz_27_onefile_kernel : collatzReachesOne 200 27 := by
  qbe_exec (collatzProc 27 200)

#print axioms collatz_27_onefile_kernel
EOF
OKLOG="$TMP/collatz_onefile_kernel27.log"
(
  cd "$ONEFILE_DIR"
  timeout 300 "${RUN_SCOPE[@]}" lake env lean -Dleanqbe.exec.policy=kernel "$TMP/CollatzOneFileKernel27.lean"
) >"$OKLOG" 2>&1
cat "$OKLOG"
if grep -qE "_native_obs|_interp_obs|sorryAx" "$OKLOG"; then
  echo "FAIL [collatz_onefile (kernel)]: unexpected non-std3 axiom in log" >&2
  exit 1
fi
grep -q "collatz_27_onefile_kernel.*depends on axioms: \[propext, Classical.choice, Quot.sound\]" "$OKLOG" || {
  echo "FAIL [collatz_onefile (kernel)]: expected std3 axiom list" >&2
  exit 1
}

log="$TMP/collatz_onefile_none.log"
(
  cd "$ONEFILE_DIR"
  LEANQBE_NATIVE_HOST=none timeout 600 "${RUN_SCOPE[@]}" lake -R build --wfail
  LEANQBE_NATIVE_HOST=none timeout 300 "${RUN_SCOPE[@]}" lake lean CollatzOneFile.lean
) >"$log" 2>&1
cat "$log"
check_onefile_log "collatz_onefile (host/none)" "$log" "interp"
(
  cd "$ONEFILE_DIR"
  env -u LEANQBE_NATIVE_HOST timeout 300 "${RUN_SCOPE[@]}" lake -R build --wfail >/dev/null
)

echo "== native_ci: 9. WordLoop compiled through LeanQbe.T (auto/interp/none) =="
WORDLOOP_DIR="$ROOT/examples/wordloop_qbe"
log="$TMP/wordloop_qbe_auto.log"
(
  cd "$WORDLOOP_DIR"
  env -u LEANQBE_NATIVE_HOST timeout 900 "${RUN_SCOPE[@]}" lake -R build --wfail
  env -u LEANQBE_NATIVE_HOST timeout 300 "${RUN_SCOPE[@]}" lake lean WordLoopQbeExec.lean
) >"$log" 2>&1
cat "$log"
check_onefile_log "wordloop_qbe (.auto)" "$log" "native"

log="$TMP/wordloop_qbe_interp.log"
(
  cd "$WORDLOOP_DIR"
  timeout 300 "${RUN_SCOPE[@]}" lake env lean -Dleanqbe.exec.policy=interp WordLoopQbeExec.lean
) >"$log" 2>&1
cat "$log"
check_onefile_log "wordloop_qbe (interp)" "$log" "interp"

log="$TMP/wordloop_qbe_none.log"
(
  cd "$WORDLOOP_DIR"
  LEANQBE_NATIVE_HOST=none timeout 900 "${RUN_SCOPE[@]}" lake -R build --wfail
  LEANQBE_NATIVE_HOST=none timeout 300 "${RUN_SCOPE[@]}" lake lean WordLoopQbeExec.lean
) >"$log" 2>&1
cat "$log"
check_onefile_log "wordloop_qbe (host/none)" "$log" "interp"
(
  cd "$WORDLOOP_DIR"
  env -u LEANQBE_NATIVE_HOST timeout 900 "${RUN_SCOPE[@]}" lake -R build --wfail >/dev/null
)

echo "== native_ci.sh: ALL PASSED ($ARCH, PAGESIZE=$PAGESIZE) =="
