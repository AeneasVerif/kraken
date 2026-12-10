#!/usr/bin/env python3
'''Reproducer for KP-10 (kraken_bugs_ledger.md):
`att2intel` emits `.intel_syntax noprefix` without restoring `.att_syntax` at the end.
Splicing its output into an AT&T `.S` translation unit leaves `.intel_syntax noprefix` active,
causing GNU `as` eager `.weak`/`.equ` alias rewrites and silent misassembly of following code.
'''
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
ATT2INTEL = ROOT / ".lake/build/bin/att2intel"


def main() -> int:
    assert ATT2INTEL.exists(), f"missing binary: {ATT2INTEL} (run `lake build att2intel`)"
    with tempfile.NamedTemporaryFile("w", suffix=".S", delete=False) as tf:
        tf.write("movq $1, %rax\n")
        tmp_path = Path(tf.name)
    try:
        proc = subprocess.run(
            [str(ATT2INTEL), str(tmp_path)],
            cwd=str(ROOT),
            capture_output=True,
            text=True,
            timeout=30,
        )
    finally:
        tmp_path.unlink(missing_ok=True)

    assert proc.returncode == 0, f"att2intel failed: {proc.stderr}"
    lines = [ln.strip() for ln in proc.stdout.splitlines() if ln.strip()]
    assert lines and lines[-1] == ".att_syntax", (
        f"KP-10: att2intel did not restore `.att_syntax` at end of output; got lines={lines!r}"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
