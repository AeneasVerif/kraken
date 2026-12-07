#!/usr/bin/env bash
# Litmus tests. For each test/<name>_main.c:
#  1. ours: emit <name>.s with leanqbe, assemble, link with the harness, run;
#  2. stock QBE: print <name>.ssa with `leanqbe --il`, compile it with stock QBE, link, run.
# Stock QBE is built from a copy of the reference checkout (never inside it) unless $QBE is set;
# set NOQBE=1 to skip step 2. Exit code 0 iff every run exits 0. Everything under timeout.
set -uo pipefail
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
LITMUS_PREFIX="leanqbe-test"
LITMUS_TARGET="leanqbe"
LITMUS_BIN=".lake/build/bin/leanqbe"
LITMUS_CC="${CC:-cc}"
LITMUS_RUN=""
LITMUS_LABEL="leanqbe"
LITMUS_QBE_LABEL="stock qbe"
LITMUS_QBE_ARGS=()
LITMUS_LINK_TIMEOUT=60
LITMUS_FILTER_SFRAME=0
# shellcheck source=test/common/litmus.sh
source "$ROOT/test/common/litmus.sh"
litmus_run_suite
