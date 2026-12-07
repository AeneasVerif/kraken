# Kraken Catch-Up Delta (`120924f9` + PR 277 `095595dc`) & Local ISA Validation Status

This note supersedes the obsolete C3 catch-up plans targeting `77a5a3d3` (`kraken_catchup_merge_plan.md`, `kraken_catchup_exact_patch_cookbook.md`, and `kraken_catchup_addendum.md`) and documents the verified delta against `leanprover/lean4:nightly-2026-11-08` and local host validation tools.

## 1. Why the `77a5a3d3` Plans Are Obsolete

| Axis | Historic `77a5a3d3` Plan | Live Upstream Reality (`120924f9` + PR 277 `095595dc`) |
|---|---|---|
| **Axis A/C (`Effects.resolve_label`)** | Assumed `Effects.resolve_label` from PR 233 remained in `Effects.All` | **Reverted upstream** by PR 287 (`edd5526f`, `labels-2`), which drops `[Labels]` from `Effects.All`. |
| **Axis B (Dependent `Layout p`)** | Planned a dependent `LayoutSpec` (`Design L`, never created) around PR 231's dependent `Layout (p : Program)` | **Eliminated by PR 277** (`095595dc` / merge `8deb72bc`), which restores non-dependent `structure Layout` in `Kraken/Layout.lean` (`Layout.dirSize`, `Program.size p l`, `Layout.apply prog l`, `Program.AssemblableWith`). |
| **Base-less SIB Parser** | Not handled | Upstream PR 272 (`362599ff`) fixes base-less SIB parsing (`lea 4(,%rdi,4), %rcx`). `LeanQbeTest/T/KrakenIsaRoundTripX64Test.lean` is updated to be forward-compatible (verifying round-trip equality when parsed, and accepting the 4 pre-PR 272 gaps until PR 272 is merged). |
| **AAPCS64 CallConv** | Absent | Upstream PR 286 (`9ad59dd8`) adds AAPCS64 `CallConv`; PR 288 deletes `Kraken/{X64,AArch64}/Examples/Examples.lean`. |
| **Toolchain** | Assumed matching toolchain | Upstream targets `nightly-2026-09-21`; LeanQbe runs on `nightly-2026-11-08` — audit `grind`/`simp`/coercion changes in `Kraken/` during the single catch-up window. |

## 2. Measured 3-Way Conflict & Local `Kraken/` Audit

- Three-way `git merge-tree bf9a5e33 <head> <120924f9|095595dc>` surfaces **6 conflict hunks across 3 files**:
  1. `Kraken/Tactics.lean` (4 hunks)
  2. `Kraken/X64/SemanticsTests.lean` (1 hunk)
  3. `Kraken/X64/WP/Host.lean` (1 hunk — local `Host.*` extensions vs upstream `WellFormedLayout`/`Program.toExecutable`)
- Local post-cookbook `Kraken/` commits to re-verify on catch-up: `e9ad28c9` (indirect call/jmp), `0509c0c9` (indirect/tail ASM + Arm64 `symAddr` WP + CFI), `5682d109` (`kstep`/`kprologue`), `ea1e948a` (`PRFM` prefetch).
- `refs/heads/leanqbe/kraken-catchup-wip` is absent; execute catch-up in one dedicated window once upstream PR 277 lands in `aeneasverif/kraken/main`, keeping `0` edits under `Kraken/` outside that window.

## 3. Verified Local ISA Validation Environment

Checked on host `andreser-xl.c.googlers.com`:

| Tool / Binary | Status | Impact on `test/kraken_isa/run.sh` |
|---|---|---|
| `gcc`, `as`, `objdump` | Installed (`/usr/bin/{gcc,as,objdump}`) | Local x86-64 native assembly & disassembly available. |
| `LeanQbeTest.T.KrakenIsaRoundTrip{X64,Arm64}Test` | Built & passing (`lake build --wfail`) | Verified 18 x64 suites (2,820 dirs round-tripped; forward-compatible with PR 272). |
| `krakenrunner_x64`, `krakenrunner_aarch64` | Not built in `.lake/build/bin/` | Tier 1 (`x64`/`arm64`) runner comparison requires building `krakenrunner_*`. |
| `clang`, `llvm-mc`, `llvm-objdump` | Not installed in `PATH` | Tier 2 dual-assembler (`gas` vs `llvm-mc`) skipped/unavailable locally. |
| `qemu-aarch64`, `aarch64-linux-gnu-{gcc,as}` | Not installed in `PATH` | Tier 1 AArch64 execution (`test/kraken_isa/arm64/tier1.py`) requires cross toolchain + QEMU. |
| `xed` / `xed64`, `sde`, `asli` | Not installed in `PATH` | Tier 2 XED CLI cross-check and Arm ASL operational oracle remain external/CI-provisioned; static bit-level encodings remain formally verified in `LeanQbe/T/{Amd64,Arm64}/AsmV2/`. |
