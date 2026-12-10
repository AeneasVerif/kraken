#!/usr/bin/env python3
'''Reproducer for KT-01 (kraken_bugs_ledger.md, PR #275):
`krakenrunner_x64` and `krakenrunner_aarch64`:
1. Skip `prog.usedLabels` validation, so undefined labels (`movq $missing, %rax`) hit
   `opaque unresolvedLabel` `panic!`, silently evaluate to `0`, and exit `0`!
2. Fail when the input `.S` file omits a trailing newline (`_end:` concatenated onto last line).
3. Fail to reject user-defined reserved `_start:` labels.
'''
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
RUNNER_X64 = ROOT / ".lake/build/bin/krakenrunner_x64"


def run_asm(src: str) -> subprocess.CompletedProcess:
    with tempfile.NamedTemporaryFile("w", suffix=".S", delete=False) as tf:
        tf.write(src)
        tmp_path = Path(tf.name)
    try:
        return subprocess.run(
            [str(RUNNER_X64), str(tmp_path)],
            cwd=str(ROOT),
            capture_output=True,
            text=True,
            timeout=30,
        )
    finally:
        tmp_path.unlink(missing_ok=True)


def main() -> int:
    assert RUNNER_X64.exists(), f"missing binary: {RUNNER_X64} (run `lake build krakenrunner_x64`)"

    # 1. Undefined label must fail with non-zero exit code (not panic and exit 0 with value 0).
    r_undef = run_asm("movq $missing_label_kt01, %rax\n")
    assert r_undef.returncode != 0, (
        f"KT-01: krakenrunner_x64 exited 0 on undefined label!\nstdout={r_undef.stdout[:200]}\nstderr={r_undef.stderr[:200]}"
    )

    # 2. Missing trailing newline must still succeed cleanly.
    r_nonl = run_asm("movq $1, %rax")
    assert r_nonl.returncode == 0, (
        f"KT-01: krakenrunner_x64 failed on input without trailing newline: rc={r_nonl.returncode} stderr={r_nonl.stderr[:200]}"
    )

    # 3. User-defined reserved `_start:` label must be rejected.
    r_dup = run_asm("_start:\n  movq $1, %rax\n")
    assert r_dup.returncode != 0, (
        f"KT-01: krakenrunner_x64 accepted duplicate reserved `_start:` label (rc=0)"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
