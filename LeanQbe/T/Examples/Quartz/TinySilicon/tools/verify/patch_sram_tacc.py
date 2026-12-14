#!/usr/bin/env python3
"""
Corner-Parameterized Foundry SRAM Verilog Wrapper Patcher (`patch_sram_tacc.py`)
Supports BOTH `ihp-sg13cmos5l` (`TTIHP27a`) AND `ihp-sg13g2` (`TT4x2`).

1. Patches `(posedge A_CLK *> (A_DOUT : A_DIN)) = (1.0, 1.0);` -> exact foundry corner
   `T_ACC` (`5.44` ns Slow / `3.25` ns Typ / `1.84` ns Fast, or MTM triple `1.84:3.25:5.44`)
   with hard `assert n >= 1`.
2. For `ihp-sg13cmos5l`: patches the `A_DLY` `$stop` batch-hang bomb (`#0 -> #1.0`,
   `$realtime >= 1.0` guard, `$stop -> $fatal(1, ...)`).
3. For `ihp-sg13g2`: injects the identical SDF-safe `#1.0` + `$fatal(1, ...)` `A_DLY` check
   and explicit `` `timescale 1ns/10ps `` header.
"""
import argparse
import re
from pathlib import Path

ADLY_PATCHED_BLOCK = """// ---- Patched simulation-only check: A_DLY must be tied high (SDF-safe #1.0 + $fatal) ----
`ifndef SYNTHESIS
    initial begin
      #1.0; // wait for t=0 SDF tiehi->A_DLY INTERCONNECT to settle
      if (A_DLY !== 1'b1) begin
        $display("%m FATAL: A_DLY must be tied to 1'b1 (saw %b) at time %0t.", A_DLY, $time);
        $fatal(1, "A_DLY not tied high");
      end
    end

    always @(A_DLY) begin
      if ($realtime >= 1.0 && A_DLY !== 1'b1) begin
        $display("%m FATAL: A_DLY dropped from 1'b1 (observed %b) at time %0t.", A_DLY, $time);
        $fatal(1, "A_DLY glitched");
      end
    end
`endif"""

CMOS5L_ADLY_BLOCK_RE = re.compile(
    r"// ---- Simulation-only check: A_DLY must be tied high.*?"
    r"`ifndef\s+SYNTHESIS\s*"
    r"initial\s+begin\s*#0;.*?\$stop;.*?end\s*"
    r"always\s*@\s*\(\s*A_DLY\s*\)\s*begin.*?\$stop;.*?end\s*"
    r"`endif",
    re.S,
)


def patch_sram(in_path: Path, out_path: Path, tacc_ns: str, pdk: str):
    src = in_path.read_text()

    if "`timescale" not in src:
        src = "`timescale 1ns/10ps\n" + src

    src, n1 = re.subn(
        r"\(posedge\s+A_CLK\s*\*>\s*\(A_DOUT\s*:\s*A_DIN\)\)\s*=\s*\([^)]+\)",
        f"(posedge A_CLK *> (A_DOUT : A_DIN)) = ({tacc_ns}, {tacc_ns})",
        src,
    )
    src, n2 = re.subn(
        r"\(A_CLK\s*=>\s*A_DOUT\)\s*=\s*\([^)]+\)",
        f"(A_CLK => A_DOUT) = ({tacc_ns}, {tacc_ns})",
        src,
    )
    src, n3 = re.subn(
        r"parameter\s+access_time\s*=\s*[0-9.]+",
        f"parameter access_time = {tacc_ns}",
        src,
    )
    assert (n1 + n2 + n3) >= 1, f"FATAL: SRAM T_ACC regex matched 0 times in {in_path}!"

    if pdk == "sg13cmos5l":
        src, n_adly = CMOS5L_ADLY_BLOCK_RE.subn(ADLY_PATCHED_BLOCK, src)
        assert n_adly == 1, f"FATAL: Expected 1 sg13cmos5l A_DLY $stop block in {in_path}, matched {n_adly}!"
        assert "$stop" not in src, f"FATAL: Residual $stop still present in patched {in_path}!"
        adly_msg = "patched cmos5l A_DLY (#0->$stop => #1.0->$fatal)"
    elif pdk == "sg13g2":
        src, n_inj = re.subn(r"(`ifdef\s+FUNCTIONAL)", ADLY_PATCHED_BLOCK + "\n\n\\1", src, count=1)
        assert n_inj == 1, f"FATAL: Could not inject A_DLY check into sg13g2 SRAM wrapper {in_path}!"
        adly_msg = "injected sg13g2 A_DLY (#1.0->$fatal)"
    else:
        raise ValueError(f"Unsupported --pdk: {pdk} (expected sg13cmos5l or sg13g2)")

    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(src)
    print(f"[PATCH-SRAM] pdk={pdk} tacc={tacc_ns}ns arcs={n1 + n2 + n3} | {adly_msg} -> {out_path}", flush=True)


def main():
    ap = argparse.ArgumentParser(description="Patch foundry SRAM wrapper T_ACC and A_DLY check.")
    ap.add_argument("--pdk", required=True, choices=["sg13cmos5l", "sg13g2"])
    ap.add_argument("--in", dest="inp", required=True)
    ap.add_argument("--out", required=True)
    ap.add_argument("--tacc-ns", required=True)
    args = ap.parse_args()
    patch_sram(Path(args.inp), Path(args.out), args.tacc_ns, args.pdk)


if __name__ == "__main__":
    main()
