# Hardware session results

Judge reports of `translate/hw-session.sh` runs on real processors (`translate/README.md`,
"Running on hardware"). Only the reports are kept here: the result tarballs (per-test dumps,
environment captures) are not checked in.

## Session 1 (2026-12-20)

What was run: the checked-in tests of commit `ac1c6b323` (`hwtests/`, 1632 tests: main 1350,
tagdata 12, tagbr 12, missp 108, straddle 72, unpred 78; `hwtests/SHA256SUMS` sha256
`a4a95fad5d9db8bb529be7f087fca795b19ee073bb727871b9cd8fb2ee185b92`), built on each machine with
its GNU binutils, one CPU of each core type. Judged at `7c3dd48bb`, a descendant with identical
test data whose tagged-branch spec predictions use top-byte-ignore on (`witnessTbi`).

- [2026-12-20-frame.md](2026-12-20-frame.md): Steam Frame, SteamOS, kernel 7.2.0. Three core
  types by `MIDR_EL1` (`env/cpus.txt`): Cortex-A520 r0p1 (`0x410fd801`, cpu 0), Cortex-A720 r0p1
  (`0x410fd811`, cpu 2), Cortex-X4 r0p1 (`0x410fd821`, cpu 7). 4 KiB pages, 48-bit VA; no MTE
  (`HWCAP2_MTE` 0); GCS configured in the kernel but not enabled for the process; BTI and PAC
  present.
- [2026-12-20-lima-m3.md](2026-12-20-lima-m3.md): Debian 13 guest (kernel 6.12) under Lima on an
  M3 MacBook Air. `MIDR_EL1` as seen in the VM: `0x610f0000` (Apple implementer). The guest
  kernel chooses the OS configuration; no MTE for the process (`HWCAP2_MTE` 0), BTI and PAC
  present.

Both reports: **PASS**. Summary in `ASL_FINDINGS.md`, "Hardware session 1 (2026-12-20)".

Session 1 predates `NOP` in scope: its data has no `NOP` tests (135 classes, main 1350). The
checked-in data has since been re-exported with `NOP` (136 classes) and then with `DSB` (137
classes), so `judge` refuses these tarballs at the current commit (the data differs); judge them
at `7c3dd48bb`.

## Session 2 (2026-12-23)

What was run: the checked-in tests of commit `42fe2286d` (`hwtests/`, 1652 user-mode tests: main
1370, tagdata 12, tagbr 12, missp 108, straddle 72, unpred 78; `hwtests/SHA256SUMS` sha256
`a1fd34bbce22e3105a4869604d0381660a2c0211645cd72d5be960172d5f0ca4`) and the `kvm` step (kvmcal
274, kvmalign 108, kvmsa0 108, kvme0e 108, kvmtbi 36), built on each machine with its own tools.
All three runs used that commit with a clean tree, and were judged at it.

- [2026-12-23-frame.md](2026-12-23-frame.md): the Steam Frame of session 1, SteamOS (`BUILD_ID`
  20261201.6121205), kernel 7.2.0. Steps: user and kvm (`hw-session.sh all`). The same three core
  types: Cortex-A520 r0p1 (`0x410fd801`, cpu 0), Cortex-A720 r0p1 (`0x410fd811`, cpu 2),
  Cortex-X4 r0p1 (`0x410fd821`, cpu 7). The kvm monitor (`vmm-kvm`, `/dev/kvm`) is pinned to each
  in turn; the guest sees the core's `MIDR_EL1` and `ID_AA64MMFR0_EL1` `0x1100022200101122`
  (`BigEnd` 1, `BigEndEL0` 0).
- [2026-12-23-lima-m3.md](2026-12-23-lima-m3.md): Debian 13 guest (kernel 6.12.111) under Lima on
  the M3 MacBook Air of session 1. Step: user. `MIDR_EL1` as seen in the VM: `0x610f0000`.
- [2026-12-23-mac-m3-kvm.md](2026-12-23-mac-m3-kvm.md): macOS 26.7.3 (25G342) on the same M3,
  outside the VM. Step: kvm, through Hypervisor.framework (`vmm-hvf`). macOS has no CPU affinity:
  the step ran once unpinned and once under background QoS (`taskpolicy -b`), meant to run on the
  efficiency cores; the guest sees `MIDR_EL1` `0x610f0000` in both runs, so which cores ran cannot
  be verified. `ID_AA64MMFR0_EL1` `0x10000f100002` (`BigEnd` 0, `BigEndEL0` 0). The host and user
  names were redacted from the tarball before judging; its `REDACTION.txt` records that the result
  files are byte-identical to the run's.

The guest image is the same on both kvm machines (sha256 `7d2aef1101c4d6fe...`), assembled by GNU
`as` on the Frame and by Apple's clang (Mach-O) on the Mac. On the Mac the calibration is checked
against the spec only: the M3's user-mode results are in the Lima tarball, and `judge` compares
the calibration with user mode only within one tarball.

All three reports: **PASS**. Summary in `ASL_FINDINGS.md`, "Hardware session 2 and the kvm
session (2026-12-23)".

## Judging again

With the result tarball (kept by its owner) at a commit whose `hwtests/` data is identical:

```sh
bash bugfinders/KrakenASL/translate/hw-session.sh judge results-<host>-<time>.tar.gz
```

`judge` refuses if the data or the generator's tests differ from the results', recomputes both
models' predictions at the checkout, and writes the report next to the tarball. Session 1
tarballs judge at `7c3dd48bb`, session 2 tarballs at `42fe2286d`.
