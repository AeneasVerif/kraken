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

## Judging again

With the result tarball (kept by its owner) at a commit whose `hwtests/` data is identical:

```sh
bash KrakenASL/translate/hw-session.sh judge results-<host>-<time>.tar.gz
```

`judge` refuses if the data or the generator's tests differ from the results', recomputes both
models' predictions at the checkout, and writes the report next to the tarball.
