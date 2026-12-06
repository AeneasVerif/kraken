#!/usr/bin/env python3
"""Unit tests for compiled `GenOracle*` executables and parallel `regen_all_certs.py`."""

from __future__ import annotations

import contextlib
import io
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


class TestGenOracleCompiled(unittest.TestCase):
    def test_lakefile_exe_targets_and_clean_imports(self) -> None:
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
            "LeanQbe.T.Amd64.Targ",
            "LeanQbe.T.Arm64.Targ",
            "LeanQbe.T.Examples.Kissat.Build.Inl.Full",
            "LeanQbe.T.Examples.Vibesat.Link.Common",
        )
        for rel in ("scripts/GenOracleX64.lean", "scripts/GenOracleArm64.lean"):
            text = (REPO_ROOT / rel).read_text(encoding="utf-8")
            for mod in banned:
                self.assertNotIn(mod, text, f"{rel} should not import {mod}")

    def test_downstream_waves_partition_and_order(self) -> None:
        flattened = [t for wave in rac.DOWNSTREAM_WAVES for t in wave]
        self.assertEqual(len(flattened), len(set(flattened)))
        self.assertEqual(set(flattened), set(rac.DOWNSTREAM_TARGETS))
        wave_idx = {t: i for i, wave in enumerate(rac.DOWNSTREAM_WAVES) for t in wave}
        self.assertLess(wave_idx["bitblast"], wave_idx["arisca"])
        self.assertLess(wave_idx["bitblast"], wave_idx["cec"])
        self.assertLess(wave_idx["arisca"], wave_idx["cec-art"])
        self.assertLess(wave_idx["cec"], wave_idx["cec-art"])
        self.assertLess(wave_idx["cec"], wave_idx["cec-frontdoor"])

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
        self.assertIn("LeanQbeTest.T.SegCertCrossOracle", out2)
        self.assertIn("lake env lean --run scripts/GenOracleX64.lean kissat", out2)
        self.assertIn("lake env lean --run scripts/GenOracleCommon.lean kissat-finalize", out2)


if __name__ == "__main__":
    unittest.main()
