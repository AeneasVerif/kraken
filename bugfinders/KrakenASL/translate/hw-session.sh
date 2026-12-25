#!/usr/bin/env bash
# KrakenASL hardware test session (see translate/README.md, "Running on hardware").
#
#   bash bugfinders/KrakenASL/translate/hw-session.sh preflight      # on the target: can it run?
#   bash bugfinders/KrakenASL/translate/hw-session.sh run [--out F]  # on the target: build, run, package
#   bash bugfinders/KrakenASL/translate/hw-session.sh kvm [--out F]  # on the target: the same, in a VM
#   bash bugfinders/KrakenASL/translate/hw-session.sh all [--out F]  # on the target (Linux): run + kvm
#   bash bugfinders/KrakenASL/translate/hw-session.sh judge F.tar.gz # here (needs lake): compare, report
#   bash bugfinders/KrakenASL/translate/hw-session.sh selftest       # here: run under qemu-aarch64, judge
#   bash bugfinders/KrakenASL/translate/hw-session.sh export         # here: regenerate bugfinders/KrakenASL/hwtests
#   bash bugfinders/KrakenASL/translate/hw-session.sh check          # here: fail if hwtests is out of date
#
# `run` needs no root and no network: it builds one static binary per checked-in test with the
# machine's own assembler and linker, runs each on one CPU of every core type, and writes
# results-<host>-<UTC time>.tar.gz in the current directory. `kvm` runs the kvm* tests at EL0 in
# a minimal virtual machine (Linux: /dev/kvm; macOS on Apple silicon: Hypervisor.framework), with
# a guest and a monitor it builds there (translate/kvm/). The work is in hw-session.py. This
# script runs under macOS's bash 3.2 and BSD tools.

set -u
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
py="$here/hw-session.py"

have() { command -v "$1" >/dev/null 2>&1; }

preflight() {
  # Prints what is present and missing; returns non-zero if `run` cannot work. With $1 = qemu,
  # checks for a run under qemu-aarch64 with the cross tools instead of a native one.
  local ok=1 os arch pre="${KRAKEN_AARCH64_PREFIX:-}"
  os="$(uname -s)"; arch="$(uname -m)"
  echo "machine: $os $arch ($(uname -r))"
  if [ "${1:-}" = qemu ]; then
    if have qemu-aarch64; then echo "  ok      qemu-aarch64"; else
      echo "  MISSING qemu-aarch64"; ok=0; fi
    [ -n "$pre" ] || pre=aarch64-linux-gnu-
  elif [ "$os" != Linux ] || [ "$arch" != aarch64 ]; then
    echo "  MISSING AArch64 Linux: this is $os $arch (use 'selftest' to run under QEMU)"; ok=0
  fi
  if have python3; then echo "  ok      python3 ($(python3 --version 2>&1))"; else
    echo "  MISSING python3 (required)"; ok=0; fi
  local gnu=0 clang=0
  if have "${pre}as" && have "${pre}ld"; then gnu=1; fi
  if have clang && { have ld.lld || have "${pre}ld"; }; then clang=1; fi
  if [ $gnu = 1 ]; then echo "  ok      GNU as + ld (${pre}as, ${pre}ld)"; else
    echo "  missing GNU as + ld (${pre}as, ${pre}ld)"; fi
  if [ $clang = 1 ]; then echo "  ok      clang + ld.lld/ld (fallback)"; else
    echo "  missing clang + ld.lld (fallback)"; fi
  if [ $gnu = 0 ] && [ $clang = 0 ]; then
    echo "  MISSING an assembler and linker: install binutils (as, ld) or clang and lld"; ok=0
  fi
  if have taskset; then echo "  ok      taskset (one run per core type)"; else
    echo "  missing taskset (optional: tests then run once, unpinned; util-linux has it)"; fi
  local t
  for t in timeout tar sha256sum git lscpu; do
    if have $t; then echo "  ok      $t"; else echo "  missing $t (optional)"; fi
  done
  if [ -r /sys/devices/system/cpu/cpu0/regs/identification/midr_el1 ]; then
    echo "  ok      MIDR_EL1 in /sys (CPUs grouped by core type)"
  else
    echo "  missing MIDR_EL1 in /sys (optional: tests then run once, unpinned)"
  fi
  if [ -r "$here/../hwtests/SHA256SUMS" ]; then echo "  ok      test data (bugfinders/KrakenASL/hwtests)"
  else echo "  MISSING bugfinders/KrakenASL/hwtests/SHA256SUMS (git pull?)"; ok=0; fi
  if [ $ok = 1 ]; then echo "preflight: OK"; return 0; fi
  echo "preflight: cannot run (see MISSING above)"; return 1
}

preflight_kvm() {
  # As `preflight`, for the `kvm` step.
  local ok=1 os arch
  os="$(uname -s)"; arch="$(uname -m)"
  echo "machine: $os $arch ($(uname -r)); kvm step"
  if have python3; then echo "  ok      python3 ($(python3 --version 2>&1))"; else
    echo "  MISSING python3 (required)"; ok=0; fi
  if [ "$os" = Darwin ]; then
    [ "$arch" = arm64 ] || { echo "  MISSING Apple silicon: this is $arch"; ok=0; }
    if xcode-select -p >/dev/null 2>&1 && have clang; then
      echo "  ok      command line tools ($(xcode-select -p))"
    else echo "  MISSING Xcode command line tools (xcode-select --install)"; ok=0; fi
    if have codesign; then echo "  ok      codesign"; else echo "  MISSING codesign"; ok=0; fi
    if [ "$(sysctl -n kern.hv_support 2>/dev/null)" = 1 ]; then
      echo "  ok      Hypervisor.framework (kern.hv_support = 1)"
    else
      echo "  MISSING hypervisor support (kern.hv_support is not 1: run on the Mac, not in a VM)"
      ok=0
    fi
    if have taskpolicy; then echo "  ok      taskpolicy (a second run on the efficiency cores)"
    else echo "  missing taskpolicy (optional)"; fi
  elif [ "$os" = Linux ] && [ "$arch" = aarch64 ]; then
    if [ -r /dev/kvm ] && [ -w /dev/kvm ]; then echo "  ok      /dev/kvm (read and write)"
    elif [ -e /dev/kvm ]; then
      echo "  MISSING access to /dev/kvm ($(ls -l /dev/kvm 2>&1); join its group, e.g. kvm)"
      ok=0
    else echo "  MISSING /dev/kvm (no KVM in this kernel, or inside a VM)"; ok=0; fi
    if have cc || have gcc || have clang; then echo "  ok      C compiler"; else
      echo "  MISSING a C compiler (cc, gcc or clang)"; ok=0; fi
    if have as || have clang; then echo "  ok      assembler (as or clang)"; else
      echo "  MISSING an assembler (binutils as, or clang)"; ok=0; fi
    if [ -r /sys/devices/system/cpu/cpu0/regs/identification/midr_el1 ]; then
      echo "  ok      MIDR_EL1 in /sys (one run per core type)"
    else echo "  missing MIDR_EL1 in /sys (optional: one run, unpinned)"; fi
  else
    echo "  MISSING AArch64 Linux with /dev/kvm, or macOS on Apple silicon: this is $os $arch"
    ok=0
  fi
  if [ -r "$here/../hwtests/SHA256SUMS" ]; then echo "  ok      test data (bugfinders/KrakenASL/hwtests)"
  else echo "  MISSING bugfinders/KrakenASL/hwtests/SHA256SUMS (git pull?)"; ok=0; fi
  if [ $ok = 1 ]; then echo "preflight kvm: OK"; return 0; fi
  echo "preflight kvm: cannot run (see MISSING above)"; return 1
}

cmd="${1:-}"; shift || true
case "$cmd" in
  preflight)
    if [ "$(uname -s)" = Darwin ]; then preflight_kvm; exit $?; fi
    preflight; r=$?
    if [ -e /dev/kvm ]; then echo; preflight_kvm || r=1; fi
    exit $r ;;
  run)
    preflight >/dev/null || { preflight; exit 1; }
    exec python3 "$py" run "$@" ;;
  kvm)
    preflight_kvm >/dev/null || { preflight_kvm; exit 1; }
    exec python3 "$py" kvm "$@" ;;
  all)
    preflight >/dev/null || { preflight; exit 1; }
    preflight_kvm >/dev/null || { preflight_kvm; exit 1; }
    exec python3 "$py" all "$@" ;;
  judge)
    [ $# -ge 1 ] || { echo "usage: $0 judge RESULTS.tar.gz" >&2; exit 2; }
    exec python3 "$py" judge "$@" ;;
  selftest)
    preflight qemu >/dev/null || { preflight qemu; exit 1; }
    exec python3 "$py" selftest "$@" ;;
  export) exec python3 "$py" export ;;
  check) exec python3 "$py" export --check ;;
  *)
    sed -n '2,19p' "${BASH_SOURCE[0]}" | sed 's/^# \{0,1\}//'
    exit 2 ;;
esac
