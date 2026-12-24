# KrakenASL translator

Turns Arm's machine-readable A64 specification (ASL) into KrakenASL's Lean model of it. Arm's
release may not be redistributed, so only this tooling is committed; every spec file, and everything
derived from one, is written to `bugfinders/KrakenASL/.cache/` and `bugfinders/KrakenASL/Generated/` (both git-ignored).

## Running it

```sh
KRAKEN_ASL_DIR=~/armasl opam exec -- python3 bugfinders/KrakenASL/translate/prepare.py
```

`KRAKEN_ASL_DIR` names a directory holding the three tarballs below; without it they are downloaded
from Arm's site. `KRAKEN_HERDTOOLS` may name a local herdtools7 clone to copy instead of cloning from
GitHub. `--offline` never downloads. Requirements: Python 3.12 (for `tarfile` filters), git, OCaml with dune, zarith and
menhir (herdtools7's own build requirements).

## Pinned inputs

| Input | Pin |
|---|---|
| `ISA_A64_xml_A_profile-2026-12_na.tar.gz` | SHA-256 `a056287c…` (full value in `prepare.py`) |
| `SysReg_xml_A_profile-2026-12_na.tar.gz` | SHA-256 `751f04d7…` |
| `AARCHMRS_A_profile-2026-12_na.tar.gz` | SHA-256 `a1c8c7b3…` |
| herdtools7 (`aslref`, `asllib`, `bundler.py`; BSD-3-Clause) | commit `ec1267466` |

The release is the one the Arm ARM DDI 0487 N.a (14 Dec 2026) documents.

## Pipeline

1. **Fetch and verify** the tarballs by SHA-256.
2. **Build** `aslref` and our slicer from the pinned herdtools7 with dune (a workspace in the cache).
3. **Bundle** the XML into ASL with herdtools7's `bundler.py`: the shared pseudocode, one function per
   instruction class (`instr_<page>[_iclass_<class>]`), the system registers and the feature list.
   Register options are herdtools7's own (`BUNDLER_REG_OPTIONS`). Two features the pseudocode tests are
   missing from `Features.json` and are added (`EXTRA_FEATURES`); one register type the shared
   pseudocode also declares is dropped from the register file.
4. **Slice** (`slicer/`): keep every declaration reachable from `roots.txt`, using asllib's own
   dependency analysis, as Arm's original text.
   - `replaced.txt`: left out; `asl/replacements.asl` defines them. **Trusted.**
   - `cuts.txt`: kept as a signature with an `unreachable` body, a model failure if reached. A cut
     reached where Kraken runs makes soundness unprovable; a cut reached where Kraken faults makes
     completeness silent there. So a wrong cut never makes a theorem false, but it can make it
     claim less (`TRUST.md`). A cut `impdef`
     function loses `impdef`, so that it lowers to a model failure rather than to an oracle (a free
     input of the state, which a theorem would quantify over instead of having to avoid).
5. **Type-check** the slice, `asl/interface.asl` and `asl/replacements.asl` strictly with `aslref`,
   and pin the one `recurselimit` (`check-recurselimit.py --pin`, under "Our ASL").
6. **Lower** to Lean (`ocaml/lower.ml`, **trusted**): type-checks again with asllib exactly as `aslref`
   does, then translates construct by construct into `bugfinders/KrakenASL/Generated/Spec.lean`, which runs on
   `bugfinders/KrakenASL/Asl/Runtime.lean` and `Env.lean` (trusted). Bitvectors carry their width at run time.
   An `impdef` function with a result becomes an oracle, a field of the state. A recursive group
   is bounded by its one `recurselimit`, as in `aslref`: the limited member counts its live
   activations (`f_rec room`), the others take it as a parameter (`g_with lim`) and must not form
   a cycle without it (`TRUST.md`, "Recursion"). Anything the lowering does not handle stops it.
   - **Typed registers** (`typed_reg`): a state global whose name starts with `_` (a register) is a
     field of type `BitVec n` when declared as bits of a literal width `n`, so no state has it at
     another width; reads give `⟨n, field⟩`, writes check the width (`Asl.Bits.toReg`), initial
     values prove it (`Asl.Bits.toBV … (by decide)`). The exceptions are listed in `untyped_regs`
     with a reason each (`_PC`, `_SP_EL0`, `_R`, `_Z`); any other register that cannot be typed
     stops the lowering. `typed_globals` names the non-register globals typed the same way. The
     number typed is pinned (`typed_count`): if a new release or slice changes it, the lowering
     stops, and the count, and `bugfinders/KrakenASL/TRUST.md` ("Typed registers"), must be updated.

## Checking the lowering against `aslref`

`--step` runs the Lean side through `KrakenASL.step`, the trusted step glue (encoding check, PC
advance unless the instruction branched); the `aslref` side advances the PC itself when `_PC` is
unchanged, so the glue is checked against an independent reference.

```sh
lake build kraken_asl_run
opam exec -- python3 bugfinders/KrakenASL/translate/difftest.py --seed 2 --per-class 20
```

For random words of every class in `roots.txt` and random registers, flags, memory, feature sets
and implementation-defined values, runs the class in `aslref` and in the Lean model from the same
state and compares the outcome (normal end, exception kind or failure), every register, SP_EL0,
NZCV, PC and memory. `ARBITRARY` takes `aslref`'s choices on both sides.

In half of the tests the configuration is "wild": each system register of the slice that no test
otherwise sets (`SYSREGS` in `difftest.py`) is random with probability 1/2, and so is each feature
the slice asks about, so that the code of configurations `Inv` excludes (EL2 and EL3 controls,
VHE, alignment checks, big-endian data, MTE, GCS, profiling, ...) runs too. In 7 of 8 tests
`EDSCR.STATUS` says the processor is running (with `EDSCR` zero, as in `St.init`, the spec's
`Halted()` holds and skips profiling, pointer and branch-target checks). Both sides set the same
values; `Diff/Run.lean` is a test-only executable, and nothing the proofs use changes. Any
difference fails the run, including a test where only one side stops at a `recurselimit`.
`--config depth2|depth3` runs every test in a fixed configuration that nests `ELUsingAArch32` 2 or
3 deep (`RECURSION_CONFIGS`; CI runs both).
`--json OUT.json` writes the outcome counts, and `--lean-bin PATH` runs a built `kraken_asl_run`
instead of `lake exe` (for parallel runs).

### At depth, and function coverage

```sh
lake build kraken_asl_run
bugfinders/KrakenASL/translate/difftest-deep.sh    # -s SEEDS -n PER_CLASS -p PARALLEL -o OUT; -h for all
```

runs `difftest.py` for seeds 1 to 10 with 50 tests per class, each seed with and without `--step`,
four runs at a time. It writes into `/tmp/kraken-difftest-deep` a log and an outcome summary per
run, `summary.txt` (one line per run and the totals) and `coverage.md`, and fails if any run
disagrees.

`coverage.md` is the function-level coverage of the test, on the `aslref` side: for every function
of the slice and of `asl/replacements.asl` (each body, getter and setter), how often the tests
executed it, and the functions never executed, each triaged in `coverage-triage.txt`:
`unreachable` under the test's configuration (with the reason), `cut` or `replaced` (reachable only
through code the slice cuts or replaces), or `gap` (the generator does not reach it). A
never-executed function without a triage entry is listed as `UNTRIAGED`; an entry for a function
that did run is listed as stale. With `--coverage OUT.json`, `difftest.py` runs `aslref` on copies
of the slice, the replacements and each harness that `coverage.py` instruments with a `__debug__`
statement at the start of every function. The instrumentation exists only for the test run: the
slice that `prepare.py` lowers and the Lean translation the proofs use are unchanged. The Lean
side runs that translation, so an instrumentation that changed behaviour would show up as
disagreements.

## Our ASL

- `asl/interface.asl`: what the release uses but never declares: `IsFeatureImplemented` (the feature
  parameter), two decode markers, eight register-family types (each given its EL1 layout; trusted),
  and implementation parameters as ASL `config` values. After `prepare.py`, `famcheck.py`
  (`ocaml/famcheck.ml`) checks every field accessed through a family type against each member
  register's layout and compares the report with `famcheck-expected.txt` (`ASL_FINDINGS.md`,
  finding 3); `--update` rewrites the pinned report.
- `asl/replacements.asl`: exception entry (ends in a fault), Kraken's flat data memory in place of
  the spec's translated single-copy access, the memory-partitioning label (any value), and Arm's
  `ELUsingAArch32` with its recursion limit raised from 1 to 3 (`ASL_FINDINGS.md`, finding 22).
- `check-features.py`: fails unless `Cls.requires` (`Features.lean`) lists, for every class in
  `roots.txt`, exactly the features its decode tests before an Undefined Instruction exception
  (none today), and on a test the table cannot express; it prints, for triage only, where the
  instruction XML's `arch_variant` names other features (the XML also names features a class only
  reads).
- `check-recurselimit.py`: fails unless Arm's `ELUsingAArch32` still carries limit 1 and the slice
  and our ASL carry no limit but our replacement's (`--pin`, also run by `prepare.py`); then it
  runs `aslref` on the deepest nesting with our limit lowered to 2 (a recursion-limit error) and
  at 3 (runs), and on a depth-2 configuration at 1 and 2: evidence that 3 is needed.
  `Proofs/RecLimit.lean` proves that 3 suffices. CI runs it.
- `gen-noretired.py`: writes the part of `Proofs/NoRetired.lean` after its marker line, one lemma
  per function of `Generated/Spec.lean` that the memory check and the stack alignment fault reach
  (`NR`: no behaviour ends the instruction with reason `Retired`), callees first, in the order of
  `Generated/Spec.lean`. It chooses only the list and the shape; Lean proves every lemma.
  `--check` (run by CI after `prepare.py`) fails when the file differs from what the script
  writes: after a change to the slice (`roots.txt`, `extra-roots.txt`, `cuts.txt`,
  `replaced.txt`, `asl/`) or to the lowering changes what those functions call, or their order.
  Then run `python3 bugfinders/KrakenASL/translate/gen-noretired.py`, rebuild, and commit
  `Proofs/NoRetired.lean`. Either mode fails if a root reaches `EndOfInstruction`.

## Kraken against the spec, and against processors

- `lake exe kraken_asl_diff SEED COUNT` (`Diff/Kraken.lean`): random instructions in the encoder's
  scope, run through Kraken's `Instr.interp` and, encoded, through `KrakenASL.step` from the proved
  witness state; `UNSOUND`/`INCOMPLETE` verdicts as in `RATCHET.md`.
- `translate/hw-diff.py [--qemu | --native | --ssh HOST]`: the same tests run as a static AArch64
  Linux binary that executes the word and dumps the state from a signal handler. Native on an
  AArch64 host, `qemu-aarch64` otherwise, or on a remote machine. QEMU is not evidence about real
  processors, so a disagreement seen only under QEMU never changes the theorems or the lists of
  exceptions; the script still exits 1 on it, so that CI flags it for investigation.

### The hardware harness

`lake exe kraken_asl_diff hw SEED COUNT` cycles through the 137 classes, so `COUNT` tests give each
class `COUNT / 137`. Each test's word runs at the address the generator chose (`ADR`/`ADRP` see that
PC; the address is often the first or last word of a page), with a trapping landing pad (`brk`) at
the next address and at a branch's target, so the PC at the trap tells taken from fall-through and
the registers (X30 too) are compared. Register-indirect branches get a landing address in their
register. Everything the test touches stays in 0x08000000-0x18010000 (mapped in 64 KiB chunks, so
4, 16 and 64 KiB pages all work), clear of the harness (0x20000000) and the data memory (0x100000).
A load (literal) reaches only `±1 MiB` from its word, so it runs at 0x110010-0x1F0000 instead,
above the data memory's chunk: its label is a word of the data memory seven times in 8 (the load
completes) and otherwise an unmapped word below that chunk (every side faults). A prefetch's
address is any value (it touches nothing).
Binaries are not BTI-guarded (GAP-7). The script prints, per class, how many tests ran (`--classes`
for the full table), branch taken/fall-through counts and the `ADRP` page cases; it exits 1 on any
disagreement, on any test it could not run, or when a class has fewer than `--min-per-class N`
tests that ran.

Requirements: python3 and GNU as/ld for AArch64 (`aarch64-linux-gnu-as`/`-ld`, or the native
`as`/`ld` on an AArch64 host; `KRAKEN_AARCH64_PREFIX` overrides the prefix), plus `lake` to generate
the tests, or `--tests FILE` with saved output of `kraken_asl_diff hw`. The binaries are static and
need nothing on the machine that runs them but Linux (and `timeout`, for `--ssh`).

```sh
# Under QEMU (any host):
python3 bugfinders/KrakenASL/translate/hw-diff.py --qemu --seed 1 --count 800 --min-per-class 4
# On an AArch64 Linux machine, from a checkout there:
python3 bugfinders/KrakenASL/translate/hw-diff.py --native --seed 1 --count 800 --min-per-class 4
# Built here, run on HOST over ssh (all binaries copied at once, run in a loop, outputs fetched):
python3 bugfinders/KrakenASL/translate/hw-diff.py --ssh HOST --seed 1 --count 800 --min-per-class 4
```

What QEMU cannot show: it does not check SP alignment (`SCTLR_EL1.SA0`; Kraken's misaligned-SP fault
is only testable on a processor) or data alignment, and it is one implementation's reading of the
architecture, so its agreement is not evidence about processors and its disagreements never
justify an errata override. Instruction fetch and PC alignment faults are not exercised (GAP-1).

Negative controls (18 Dec 2026, under QEMU, seed 1 x 300, using `--tests` on a copy of the
generator's output with one prediction changed in both of Kraken's runs): N flipped in an
`ADDS` (immediate) test, and a `BL` target moved by 4, are both reported as `KRAKEN!=HW` (`nzcv:
kraken 0000 hw 1000`; `pc: kraken 0x146c2560 hw 0x146c255c`), exit status 1.


## Running on hardware

`translate/hw-session.sh` runs a fixed, checked-in set of hardware tests (`bugfinders/KrakenASL/hwtests/`) on
an AArch64 Linux machine and judges the results back here. The data holds inputs only (each
test's instruction as Kraken prints it, its word and address, landing pad, registers, flags and
data memory); it holds no prediction of either model. `judge` regenerates the tests from the
generator, refuses to judge if they differ from the data by a single byte, and recomputes both
models' predictions here. The kinds of test:

| kind | tests | expected on Linux hardware |
|---|---|---|
| `main` | 10 per class, random (`kraken_asl_diff hw`) | the processor agrees with both models |
| `tagdata` | loads/stores, tagged base (#399) | completes as for the untagged address; Kraken faults (`known #399 (tagged data)`) |
| `tagbr` | `BR`/`BLR`/`RET` to a tagged address (#399) | lands at the untagged address, as the spec does with top-byte-ignore on (`witnessTbi`); Kraken's PC keeps the tag, so the theorems are silent (`known #399 (tagged branch: Kraken differs, spec agrees with hardware)`); the spec disagreeing is `SPEC!=HW` |
| `missp` | loads/stores/pairs through a misaligned SP | the processor faults (`SCTLR_EL1.SA0` set), as Kraken and the spec do; completing is `SA0 CLEAR?` |
| `straddle` | pairs with one element in an unmapped 64 KiB chunk (both edges, X and SP base) | every side faults; completing fails. The fault address, whether a faulting `STP` wrote its mapped half and whether the base was written back are recorded |
| `unpred` | the CONSTRAINED UNPREDICTABLE shapes of `Instr.unpredictable` (#396) | recorded only, per shape, next to Kraken's one meaning; never fails |

Any `KRAKEN!=HW`, `SPEC!=HW`, test that did not run, `#399 CHANGED`, `SA0 CLEAR?` or completing
straddle makes `judge` exit 1. Under QEMU (`selftest`) the `missp` tests are `qemu: not checked`
(QEMU's user mode does not check SP alignment); everything else is checked there too.

On the machine (no root and no network needed; it changes nothing on the system, writes only a
temporary directory and the tarball in the current directory, and takes about a minute): it needs
python3 and either GNU `as`+`ld` (binutils) or `clang`+`ld.lld`; `taskset` (util-linux) to run on
each core type. Each test is a tiny static process that maps memory at fixed low addresses (never
replacing a mapping), runs one instruction and exits from a signal handler.

```sh
# Steam Frame (SteamOS), in a terminal (desktop mode or ssh):
git clone https://github.com/zrlk/kraken.git && cd kraken     # or: git pull; at the commit to test
bash bugfinders/KrakenASL/translate/hw-session.sh preflight              # lists what is present or missing
bash bugfinders/KrakenASL/translate/hw-session.sh run                    # prints the tarball's path at the end
# send back results-<host>-<UTC time>.tar.gz

# Lima VM on an Apple silicon Mac (the guest is AArch64 Linux):
limactl start --name=kasl template://ubuntu && limactl shell kasl
sudo apt-get install -y git python3 binutils util-linux       # inside the VM
git clone https://github.com/zrlk/kraken.git && cd kraken
bash bugfinders/KrakenASL/translate/hw-session.sh preflight
bash bugfinders/KrakenASL/translate/hw-session.sh run --out /tmp/lima    # Lima shares /tmp/lima with the Mac

# Back here (needs lake and a build of kraken_asl_diff), at the commit the results name:
bash bugfinders/KrakenASL/translate/hw-session.sh judge results-<host>-<time>.tar.gz
```

`run` checks the data against `hwtests/SHA256SUMS`, builds one binary per test with the
machine's own tools, groups CPUs by `MIDR_EL1` (from `/sys`) and runs every test once on the first
CPU of each group (`taskset`, 10 s timeout each); without `MIDR_EL1` in `/sys`, without `taskset`
or with one core type, it runs once, unpinned, and records why. The tarball holds the raw dump of
every test per core type, an index, logs, the commit and data checksums, a `MANIFEST` (sha256 of
every file) and the environment: `uname`, `/proc/cpuinfo`, `lscpu`, each CPU's `MIDR_EL1`,
`REVIDR_EL1` and capacity, the page size and highest mapped address, the kernel's `ARM64_*`
configuration (VA bits, page size, MTE, GCS, BTI, pointer authentication, tagged address ABI) if
`/proc/config.gz` or `/boot/config-*` exists, `dmesg` lines about CPU features (if readable), tool
versions, and a probe's output per core type (`PR_GET_TAGGED_ADDR_CTRL`, SVE vector length,
enabled pointer authentication keys, shadow stack status, `AT_HWCAP`/`2`/`3`, and, when
`HWCAP_CPUID` is set, the EL0-readable ID registers `MIDR_EL1`, `REVIDR_EL1`,
`ID_AA64ISAR0/1/2_EL1`, `ID_AA64PFR0/1_EL1`, `ID_AA64MMFR0/1/2_EL1`). `judge` prints a table per core
type and writes a Markdown report next to the tarball.

In a VM the guest kernel sets the OS configuration (`SA0`, top-byte-ignore, page size), so a VM
tests the processor under that kernel, not under the host's OS; the VM's vCPUs cannot be pinned
to performance or efficiency cores, and the `MIDR_EL1` the guest sees (recorded) may be what the
hypervisor reports rather than the core's.

### The `kvm` step: EL0 under other EL1 configurations

The user-mode tests can only show what the processor does under Linux's EL1 configuration.
`hw-session.sh kvm` runs further tests at EL0 inside a minimal virtual machine, under EL1
configurations Linux never gives a process: exactly the ones the assumptions exclude. In each,
the spec (`kraken_asl_diff hwcfg`, the witness with the configuration's `SCTLR_EL1` and
`TCR_EL1`; test code in `Diff/`, nothing trusted) predicts an outcome that differs from Linux's,
and Kraken keeps Linux's. If the processor agrees with the spec there, the assumption is shown
on hardware to be needed, and Kraken's divergence there to be expected: negative controls for
the assumptions.

| kind | configuration | outside | the spec predicts | Kraken |
|---|---|---|---|---|
| `kvmcal` | Linux's: `A` 0, `SA0` 1, `E0E` 0, `TBI0` 1 | nothing (calibration) | as in user mode | agrees |
| `kvmalign` | `SCTLR_EL1.A` set | `Inv.noAlignCheck` (GAP-9) | an alignment fault for a misaligned access | completes |
| `kvmsa0` | `SCTLR_EL1.SA0` clear | `StackOK` (completeness; GAPS.md, stack alignment) | a misaligned-SP access completes | faults |
| `kvme0e` | `SCTLR_EL1.E0E` set | `Inv.littleEndian` (GAP-11) | big-endian loads and stores | little-endian |
| `kvmtbi` | `TCR_EL1.TBI0` clear | `Low`, `MemLow` (GAP-2, #399) | tagged data addresses fault (translation); a tagged branch keeps the tag and the fetch faults | the same, unlike `tagdata`/`tagbr` |

`judge` compares, per test, the processor with the spec's prediction in that configuration
(`HW == SPEC`, or `SPEC!=HW`, which fails). A fault is compared by class, from `ESR_EL1`:
alignment, SP alignment, translation (or address size), permission, other. Where Kraken differs
from the processor, the spec's prediction differs from its Linux one and Kraken matches the
Linux one, it is `KRAKEN divergence: outside <clause>, expected`; Kraken faulting where the
processor completes claims nothing; anything else is `KRAKEN!=HW` and fails. A configuration bit
the processor does not implement (it reads back as Linux's, e.g. `E0E` without mixed-endian
support) is reported, and those tests are judged against the Linux prediction. The calibration
is the first 274 tests of `main` under Linux's configuration: it must match the spec and, when
the same tarball holds user-mode results for the same core type (`all`), the user-mode outcomes
exactly; otherwise `judge` refuses that core type's kvm results (`REFUSED: the calibration ...`),
a guard against a fault in the mini-OS.

The pieces, all in `translate/kvm/` and built on the target by the session:

- `guest.S`: the guest, entered at EL1. It builds identity-mapped page tables (Normal write-back
  memory) and turns the MMU on (with the MMU off every access is Device memory, and a misaligned
  access faults whatever `A` says; the calibration would catch that), maps each test's 64 KiB
  chunks at EL0 as the user-mode harness does (`hwharness.code_words`), sets `SCTLR_EL1` and
  `TCR_EL1`, loads the registers, NZCV and SP, returns to EL0 at the word, and records the first
  exception (the landing pad's `BRK` or a fault: `ESR_EL1`, `FAR_EL1`, `ELR_EL1`, registers, data
  memory). It ends with PSCI `SYSTEM_OFF`. It is assembled without a linker (its code section is
  the image), identically by GNU `as`, clang for ELF, and Apple's clang for Mach-O.
- `vmm-kvm.c` (Linux, `/dev/kvm`) and `vmm-hvf.c` (macOS, Hypervisor.framework; ad-hoc signed
  with the `com.apple.security.hypervisor` entitlement): one vCPU, one RAM region, no devices.
  On Linux the monitor is pinned to one CPU of each core type in turn; macOS has no CPU
  affinity, so it runs once as is and once with background QoS (`taskpolicy -b`, meant for the
  efficiency cores; the guest sees the same `MIDR_EL1` either way, so which cores ran is not
  verifiable).
- `kvm.py`: the protocol between them (layouts of the input and the output), the batch runner,
  and the configurations; `qemu-vmm.py`: QEMU's system emulator standing in for a monitor, for
  development and CI only.

QEMU's TCG implements `A`, `E0E` and `TBI0`, and the guest passes the judge there (CI runs it);
it does not check SP alignment, so `kvmsa0` completes under TCG whatever `SA0` says: only
hardware tests `SA0`. Hardware session 2 (`hwresults/`, `ASL_FINDINGS.md` finding 23) ran the
step on a Steam Frame's Cortex-A520, Cortex-A720 and Cortex-X4 and on an Apple M3 under macOS:
the processor matched the spec in every configuration, `SA0` clear included; the M3 does not
implement `E0E` at EL0.

```sh
# Steam Frame (SteamOS; /dev/kvm readable and writable by the user), in the clone:
bash bugfinders/KrakenASL/translate/hw-session.sh preflight      # also checks the kvm step's needs
bash bugfinders/KrakenASL/translate/hw-session.sh all            # user-mode tests and the kvm step, one tarball

# Apple silicon Mac, on macOS itself (not in the Lima VM), with the command line tools:
git clone https://github.com/zrlk/kraken.git && cd kraken
bash bugfinders/KrakenASL/translate/hw-session.sh preflight      # command line tools, codesign, kern.hv_support
bash bugfinders/KrakenASL/translate/hw-session.sh kvm            # the kvm step only (user mode: in Lima, above)
```

On macOS the step needs only the command line tools (`xcode-select --install`): clang, codesign
and the system's python3; the script runs under bash 3.2. The judge is the same command as above.

`bash bugfinders/KrakenASL/translate/hw-session.sh selftest` runs `run` under `qemu-aarch64` with the cross
tools, with synthetic kvm results (each the spec's prediction; with `KRAKEN_QEMU_SYSTEM` set to a
`qemu-system-aarch64`, the guest under TCG instead), then `judge`, then checks that `judge`
refuses kvm results whose calibration is wrong: the whole pipeline without hardware (CI runs it,
with `check`; about 30 s).
After the generator changes (`rndInstr`, `rndHwTest`, `memFix`, the `hwkind` modes), regenerate
the data with `hw-session.sh export` (one command; `check` fails until then) and commit it apart
from the code; results made with the old data must then be judged at the old commit.
`KRAKEN_HW_TOOLS=clang` forces clang and `ld.lld`; `KRAKEN_AARCH64_PREFIX` sets the cross prefix.
