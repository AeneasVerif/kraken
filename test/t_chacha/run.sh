#!/usr/bin/env bash
# Native x64 + AArch64 RFC 8439 §2.3.2 and differential test suite for
# LeanQbe.T.{Amd64,Arm64}.ChaCha (`chacha20Block`).
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
# shellcheck source=test/common/clang_probe.sh
source "$ROOT/test/common/clang_probe.sh"

leanqbe_run_dual_arch_asm_suite \
  "test/t_chacha/run.sh" \
  "chacha" \
  "LeanQbe.T.Amd64.ChaCha LeanQbe.T.Amd64.PrintATTAlign LeanQbe.T.Arm64.ChaCha LeanQbe.T.Arm64.PrintAlign" \
  "test/t_chacha/chacha_main.c" \
  "chacha"
