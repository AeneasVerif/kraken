#!/usr/bin/env bash
# AArch64 litmus tests. For each test/<name>_main.c:
#  1. ours: emit <name>.s with leanqbe-arm64 (Arm64.isa), cross-assemble with the harness,
#     run under qemu-aarch64;
#  2. stock QBE: print <name>.ssa with `leanqbe-arm64 --il`, compile with stock QBE `-t arm64`, run.
# Stock QBE is built from a copy of the reference checkout (never inside it) unless $QBE is set;
# set NOQBE=1 to skip step 2. Exit code 0 iff every run exits 0. Everything under timeout.
set -uo pipefail
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
LITMUS_PREFIX="leanqbe-arm64"
LITMUS_TARGET="leanqbe-arm64"
LITMUS_BIN=".lake/build/bin/leanqbe-arm64"
LITMUS_CC="${CC_AARCH64:-aarch64-linux-gnu-gcc}"
LITMUS_RUN="${QEMU_ARM64:-qemu-aarch64 -L /usr/aarch64-linux-gnu}"
LITMUS_LABEL="arm64"
LITMUS_QBE_LABEL="stock qbe arm64"
LITMUS_QBE_ARGS=(-t arm64)
LITMUS_LINK_TIMEOUT=120
LITMUS_FILTER_SFRAME=1
# shellcheck source=test/common/litmus.sh
source "$ROOT/test/common/litmus.sh"
litmus_run_suite
