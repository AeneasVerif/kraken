#!/usr/bin/env bash
# Native x64 + AArch64 differential test suite for LeanQbe.T.{Amd64,Arm64}.Bignum
# (`mul4x4`, `addMod25519`, `subMod25519`).
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
# shellcheck source=test/common/clang_probe.sh
source "$ROOT/test/common/clang_probe.sh"

leanqbe_run_dual_arch_asm_suite \
  "test/t_bignum/run.sh" \
  "bignum" \
  "LeanQbe.T.Amd64.Bignum LeanQbe.T.Amd64.PrintATTAlign LeanQbe.T.Arm64.Bignum LeanQbe.T.Arm64.PrintAlign" \
  "test/t_bignum/bignum_main.c" \
  "mul4x4 addMod25519 subMod25519"
