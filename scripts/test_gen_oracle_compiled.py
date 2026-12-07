#!/usr/bin/env python3
"""Unit tests for bootstrap-safe `GenOracle*`, `regen_all_certs.py`, and `run_devrez.sh`."""

from __future__ import annotations

import contextlib
import io
import os
import struct
import subprocess
import sys
import tempfile
import tomllib
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
SCRIPTS_DIR = REPO_ROOT / "scripts"
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

import regen_all_certs as rac  # noqa: E402


def _make_elf64(
    e_machine: int,
    *,
    e_type: int = 2,
    with_pt_interp: bool = False,
) -> bytes:
    """Construct a minimal valid 64-bit LE ELF header + program header for `readelf -h/-lW`."""
    ehdr_size = 64
    phdr_size = 56
    ehdr = bytearray(ehdr_size)
    ehdr[0:4] = b"\x7fELF"
    ehdr[4] = 2  # ELFCLASS64
    ehdr[5] = 1  # ELFDATA2LSB
    ehdr[6] = 1  # EV_CURRENT
    struct.pack_into("<H", ehdr, 16, e_type)  # ET_EXEC=2, ET_DYN=3 (PIE / static-PIE)
    struct.pack_into("<H", ehdr, 18, e_machine)  # EM_X86_64=62, EM_AARCH64=183
    struct.pack_into("<I", ehdr, 20, 1)  # EV_CURRENT
    struct.pack_into("<Q", ehdr, 32, ehdr_size)  # e_phoff
    struct.pack_into("<H", ehdr, 52, ehdr_size)  # e_ehsize
    struct.pack_into("<H", ehdr, 54, phdr_size)  # e_phentsize
    struct.pack_into("<H", ehdr, 56, 1)  # e_phnum

    phdr = bytearray(phdr_size)
    interp_bytes = b"/lib/ld-linux.so.2\x00" if with_pt_interp else b""
    seg_off = ehdr_size + phdr_size
    struct.pack_into("<I", phdr, 0, 3 if with_pt_interp else 1)  # PT_INTERP=3, PT_LOAD=1
    struct.pack_into("<I", phdr, 4, 4)  # PF_R
    struct.pack_into("<Q", phdr, 8, seg_off if with_pt_interp else 0)
    struct.pack_into("<Q", phdr, 16, 0x400000)
    struct.pack_into("<Q", phdr, 24, 0x400000)
    struct.pack_into("<Q", phdr, 32, len(interp_bytes) if with_pt_interp else seg_off)
    struct.pack_into("<Q", phdr, 40, len(interp_bytes) if with_pt_interp else seg_off)
    struct.pack_into("<Q", phdr, 48, 1 if with_pt_interp else 0x1000)
    return bytes(ehdr + phdr + interp_bytes)


class TestGenOracleCompiled(unittest.TestCase):
    def test_lakefile_exe_targets_and_zero_bootstrap_imports(self) -> None:
        data = tomllib.loads((REPO_ROOT / "lakefile.toml").read_text(encoding="utf-8"))
        defaults = set(data["defaultTargets"])
        exes = {entry["name"]: entry for entry in data.get("lean_exe", [])}
        expected = {
            "gen_oracle": "scripts.GenOracle",
            "gen_oracle_common": "scripts.GenOracleCommon",
            "gen_oracle_x64": "scripts.GenOracleX64",
            "gen_oracle_arm64": "scripts.GenOracleArm64",
        }
        for name, root_mod in expected.items():
            self.assertIn(name, exes)
            self.assertEqual(exes[name]["root"], root_mod)
            self.assertTrue(exes[name].get("allowNonModules", False))
            self.assertNotIn(name, defaults)

        banned = (
            ".Build.",
            "LeanQbe.T.Amd64.Targ",
            "LeanQbe.T.Arm64.Targ",
            "LeanQbe.T.Examples.Vibesat.Link.Common",
        )
        for rel in (
            "LeanQbeTest/T/SegCertOracleDriver.lean",
            "scripts/GenOracleX64.lean",
            "scripts/GenOracleArm64.lean",
            "scripts/GenOracleCommon.lean",
        ):
            text = (REPO_ROOT / rel).read_text(encoding="utf-8")
            for ln in text.splitlines():
                if ln.lstrip().startswith(("import ", "public import ", "meta import ")):
                    for mod in banned:
                        self.assertNotIn(mod, ln, f"{rel} should not import {mod}: {ln}")

        self.assertEqual(rac.check_oracle_driver_parity(REPO_ROOT), [])

    def test_single_pass_downstream_zero_intermediate_rebuilds(self) -> None:
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            rc = rac.main(["--root", str(REPO_ROOT), "--stage", "all", "--dry-run"])
        self.assertEqual(rc, 0)
        lines = buf.getvalue().splitlines()
        build_cmds = [ln for ln in lines if "scripts/build_bounded.sh" in ln]
        self.assertEqual(
            len(build_cmds),
            1,
            f"expected exactly 1 initial build_bounded.sh (0 intermediate rebuilds), got {build_cmds}",
        )
        par_down = [ln for ln in lines if "all-downstream" in ln]
        self.assertEqual(
            par_down,
            [
                "  [dry-run-par] .lake/build/bin/gen_oracle_x64 all-downstream",
                "  [dry-run-par] .lake/build/bin/gen_oracle_arm64 all-downstream",
            ],
        )

        # Verify --out-dir forwards --out-root cleanly to both all-downstream processes.
        buf_out = io.StringIO()
        with tempfile.TemporaryDirectory() as tmp:
            with contextlib.redirect_stdout(buf_out):
                rc_out = rac.main(
                    [
                        "--root",
                        str(REPO_ROOT),
                        "--out-dir",
                        tmp,
                        "--stage",
                        "downstream",
                        "--skip-build",
                        "--dry-run",
                    ]
                )
            self.assertEqual(rc_out, 0)
            resolved_tmp = str(Path(tmp).resolve())
            self.assertIn(
                f".lake/build/bin/gen_oracle_x64 all-downstream --out-root {resolved_tmp}",
                buf_out.getvalue(),
            )
            self.assertIn(
                f".lake/build/bin/gen_oracle_arm64 all-downstream --out-root {resolved_tmp}",
                buf_out.getvalue(),
            )

    def test_needed_build_targets(self) -> None:
        self.assertEqual(
            rac.needed_build_targets(
                want_plans=True, want_oracle=False, want_det=False,
                want_down=False, interpreted=False,
            ),
            ["gen_oracle_common"],
        )
        self.assertEqual(
            rac.needed_build_targets(
                want_plans=False, want_oracle=False, want_det=True,
                want_down=False, interpreted=False,
            ),
            ["gen_oracle_common"],
        )
        self.assertEqual(
            rac.needed_build_targets(
                want_plans=True, want_oracle=True, want_det=False,
                want_down=False, interpreted=False,
            ),
            ["gen_oracle_common", "gen_oracle_x64", "gen_oracle_arm64"],
        )
        self.assertEqual(
            rac.needed_build_targets(
                want_plans=False, want_oracle=False, want_det=False,
                want_down=True, interpreted=False,
            ),
            ["gen_oracle_x64", "gen_oracle_arm64"],
        )
        self.assertEqual(
            rac.needed_build_targets(
                want_plans=False, want_oracle=False, want_det=False,
                want_down=False, interpreted=False,
            ),
            [],
        )
        self.assertEqual(
            rac.needed_build_targets(
                want_plans=True, want_oracle=True, want_det=True,
                want_down=True, interpreted=True,
            ),
            list(rac.INTERPRETED_BUILD_LIBS),
        )
        self.assertIn("LeanQbeTest.T.SegCertOracleDriver", rac.INTERPRETED_BUILD_LIBS)

    def test_resolve_oracle_cmd_compiled_fallback_and_interpreted(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            # Without compiled binary (non-dry-run), falls back cleanly to lean --run.
            self.assertEqual(
                rac._resolve_oracle_cmd(
                    root, "x64", "kissat", "/out", interpreted=False, dry_run=False
                ),
                ["lake", "env", "lean", "--run", "scripts/GenOracleX64.lean", "kissat", "/out"],
            )
            # Dry-run compiled mode plans the native binary path.
            self.assertEqual(
                rac._resolve_oracle_cmd(
                    root, "x64", "kissat", "/out", interpreted=False, dry_run=True
                ),
                [".lake/build/bin/gen_oracle_x64", "kissat", "/out"],
            )
            # Once binary exists, compiled mode uses it and --interpreted overrides it.
            bin_path = root / ".lake/build/bin/gen_oracle_x64"
            bin_path.parent.mkdir(parents=True, exist_ok=True)
            bin_path.write_text("", encoding="utf-8")
            self.assertEqual(
                rac._resolve_oracle_cmd(
                    root, "x64", "kissat", "/out", interpreted=False, dry_run=False
                ),
                [".lake/build/bin/gen_oracle_x64", "kissat", "/out"],
            )
            self.assertEqual(
                rac._resolve_oracle_cmd(
                    root, "x64", "kissat", "/out", interpreted=True, dry_run=False
                ),
                ["lake", "env", "lean", "--run", "scripts/GenOracleX64.lean", "kissat", "/out"],
            )

    def test_dry_run_compiled_and_interpreted_modes(self) -> None:
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            rc = rac.main(["--root", str(REPO_ROOT), "--stage", "kissat-oracle", "--dry-run"])
        self.assertEqual(rc, 0)
        out = buf.getvalue()
        self.assertIn("gen_oracle_common gen_oracle_x64 gen_oracle_arm64", out)
        self.assertIn(".lake/build/bin/gen_oracle_x64 kissat", out)
        self.assertIn(".lake/build/bin/gen_oracle_arm64 kissat", out)
        self.assertIn("--no-finalize", out)
        self.assertIn(".lake/build/bin/gen_oracle_common kissat-finalize", out)

        buf2 = io.StringIO()
        with contextlib.redirect_stdout(buf2):
            rc2 = rac.main([
                "--root", str(REPO_ROOT), "--stage", "kissat-oracle",
                "--interpreted", "--dry-run",
            ])
        self.assertEqual(rc2, 0)
        out2 = buf2.getvalue()
        self.assertIn("LeanQbeTest.T.SegCertOracleDriver", out2)
        self.assertIn("lake env lean --run scripts/GenOracleX64.lean kissat", out2)
        self.assertIn("lake env lean --run scripts/GenOracleCommon.lean kissat-finalize", out2)

    def test_run_devrez_pt_interp_static_elf_guard(self) -> None:
        script = REPO_ROOT / "bench/kissat/run_devrez.sh"
        self.assertTrue(script.is_file())
        with tempfile.TemporaryDirectory() as tmp:
            tdir = Path(tmp)
            # 1. Static x86_64 ET_EXEC + static-PIE ET_DYN (0 PT_INTERP) -> PASS!
            x64_dir = tdir / "x64_ok"
            x64_dir.mkdir()
            for nm, et in (("c1", 2), ("c4_static_pie", 3)):
                p = x64_dir / nm
                p.write_bytes(_make_elf64(62, e_type=et, with_pt_interp=False))
                os.chmod(p, 0o755)
            res_ok = subprocess.run(
                ["bash", str(script), "--verify-bins-only", "x86_64", str(x64_dir)],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(res_ok.returncode, 0, res_ok.stderr)
            self.assertIn("0 PT_INTERP", res_ok.stdout)

            # 2. Static aarch64 ET_DYN static-PIE -> PASS; wrong arch -> exit 3!
            arm_dir = tdir / "arm_ok"
            arm_dir.mkdir()
            p_arm = arm_dir / "c4_arm"
            p_arm.write_bytes(_make_elf64(183, e_type=3, with_pt_interp=False))
            os.chmod(p_arm, 0o755)
            res_arm = subprocess.run(
                ["bash", str(script), "--verify-bins-only", "aarch64", str(arm_dir)],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(res_arm.returncode, 0, res_arm.stderr)

            res_wrong_isa = subprocess.run(
                ["bash", str(script), "--verify-bins-only", "x86_64", str(arm_dir)],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(res_wrong_isa.returncode, 3)

            # 3. Cross-arch dynamic aarch64 ELF with PT_INTERP -> REJECTED (exit 4)!
            dyn_dir = tdir / "arm_dyn"
            dyn_dir.mkdir()
            p_dyn = dyn_dir / "c4_dyn"
            p_dyn.write_bytes(_make_elf64(183, e_type=3, with_pt_interp=True))
            os.chmod(p_dyn, 0o755)
            res_dyn = subprocess.run(
                ["bash", str(script), "--verify-bins-only", "aarch64", str(dyn_dir)],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(res_dyn.returncode, 4)
            self.assertIn("PT_INTERP", res_dyn.stderr)


if __name__ == "__main__":
    unittest.main()
