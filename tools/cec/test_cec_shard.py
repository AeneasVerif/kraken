#!/usr/bin/env python3
"""Self-contained unit tests for generic word-group sharding and hybrid dispatch.

Tests coverage:
  (a) --groups atomic packing + non-contiguous out_indices extraction parity
  (b) tag-3 / tag-7 / tag-8 hybrid dispatch routing (including tag-8 upper-half product)
  (c) --keep-going + --report JSON output + --retry-merge-unknown fallback
"""

from __future__ import annotations

import ast
import json
import os
import pathlib
import struct
import subprocess
import sys
import tempfile
import time
import unittest

# Import cec_shard module
TOOLS_DIR = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(TOOLS_DIR))
import cec_shard  # noqa: E402


def create_mock_miter(
    path: pathlib.Path,
    n_pi: int = 4,
    n_out: int = 6,
) -> tuple[int, list[tuple[int, int]], list[tuple[int, int]]]:
    """Create a deterministic synthetic CEC2 miter with non-trivial gate logic."""
    # Primary inputs: literals 2, 4, ..., 2 * n_pi
    # Node indexing: 0 = const 0; 1..n_pi = PIs; n_pi+1.. = gates
    gates: list[tuple[int, int]] = []
    # g0 = PI0 & PI1
    gates.append((2, 4))
    # g1 = PI2 & PI3
    gates.append((6, 8))
    # g2 = g0 & g1
    g0_lit = (n_pi + 1) << 1
    g1_lit = (n_pi + 2) << 1
    gates.append((g0_lit, g1_lit))
    # g3 = PI0 & ~PI2
    gates.append((2, 6 | 1))
    # g4 = PI1 & ~PI3
    gates.append((4, 8 | 1))
    # g5 = g3 & g4
    g3_lit = (n_pi + 4) << 1
    g4_lit = (n_pi + 5) << 1
    gates.append((g3_lit, g4_lit))

    # Construct n_out outputs
    all_lits = [
        (n_pi + 1) << 1,      # g0
        (n_pi + 2) << 1,      # g1
        (n_pi + 3) << 1,      # g2
        (n_pi + 4) << 1,      # g3
        (n_pi + 5) << 1,      # g4
        (n_pi + 6) << 1,      # g5
    ]
    outs: list[tuple[int, int]] = []
    for i in range(n_out):
        lit = all_lits[i % len(all_lits)]
        # Output i compares lit with itself (equivalent miter point)
        outs.append((lit, lit))

    cec_shard.write_cec2(path, n_pi, gates, outs)
    return n_pi, gates, outs


def make_ceh2_stream(ops: list[tuple[int, bytes]]) -> bytes:
    """Pack a binary CEH2 hint stream."""
    buf = bytearray()
    buf.extend(struct.pack("<2I", cec_shard.CEH2_MAGIC, len(ops)))
    for tag, payload in ops:
        buf.extend(struct.pack("<2I", tag, len(payload)))
        buf.extend(payload)
    return bytes(buf)


def eval_cec2(
    n_pi: int,
    gates: list[tuple[int, int]],
    outs: list[tuple[int, int]],
    inputs: list[int],
) -> list[int]:
    """Evaluate CEC2 circuit on given boolean inputs, returning output values."""
    vals = [0] * (n_pi + 1 + len(gates))
    for i, b in enumerate(inputs):
        vals[1 + i] = 1 if b else 0

    def get_lit(lit: int) -> int:
        nd = lit >> 1
        inv = lit & 1
        return (vals[nd] ^ inv) & 1

    for g_idx, (l0, l1) in enumerate(gates):
        nd = n_pi + 1 + g_idx
        vals[nd] = get_lit(l0) & get_lit(l1)

    return [get_lit(ol) ^ get_lit(or_) for ol, or_ in outs]


class TestWordGroupSharding(unittest.TestCase):
    """(a) Test --groups atomic packing + non-contiguous out_indices extraction parity."""

    def setUp(self):
        self.tmp_dir = tempfile.TemporaryDirectory()
        self.tmp = pathlib.Path(self.tmp_dir.name)

    def tearDown(self):
        self.tmp_dir.cleanup()

    def test_parse_groups_valid_and_unassigned(self):
        # 6 outputs, specify groups for 4 outputs; remaining 2 should become singletons
        groups = cec_shard.parse_groups([[0, 1], [4, 5]], 6)
        self.assertEqual(groups, [[0, 1], [4, 5], [2], [3]])

    def test_parse_groups_from_file_and_string(self):
        json_file = self.tmp / "groups.json"
        json_file.write_text("[[2, 3], [0, 1]]", encoding="utf-8")
        from_file = cec_shard.parse_groups(json_file, 4)
        self.assertEqual(from_file, [[2, 3], [0, 1]])

        from_str = cec_shard.parse_groups("[[3], [1, 2]]", 4)
        self.assertEqual(from_str, [[3], [1, 2], [0]])

    def test_parse_groups_validation_errors(self):
        # Duplicate index
        with self.assertRaises(ValueError):
            cec_shard.parse_groups([[0, 1], [1, 2]], 4)
        # Out of bounds index
        with self.assertRaises(ValueError):
            cec_shard.parse_groups([[0, 4]], 4)
        # Negative index
        with self.assertRaises(ValueError):
            cec_shard.parse_groups([[-1, 0]], 4)

    def test_pack_groups_atomic(self):
        # Multi-bit words should never be split across shard boundaries
        groups = [[0, 1, 2, 3], [4, 5, 6, 7], [8, 9]]
        # shard_size=4: exact fits
        packed4 = cec_shard.pack_groups(groups, shard_size=4, shards=None, n_out=10)
        self.assertEqual(packed4, [[0, 1, 2, 3], [4, 5, 6, 7], [8, 9]])

        # shard_size=3: group 0 has size 4 > 3, must not be split
        packed3 = cec_shard.pack_groups(groups, shard_size=3, shards=None, n_out=10)
        self.assertEqual(packed3, [[0, 1, 2, 3], [4, 5, 6, 7], [8, 9]])

        # Greedy packing of smaller groups
        small_groups = [[0, 1], [2], [3], [4, 5, 6], [7]]
        packed_greedy = cec_shard.pack_groups(small_groups, shard_size=4, shards=None, n_out=8)
        self.assertEqual(packed_greedy, [[0, 1, 2, 3], [4, 5, 6, 7]])

    def test_non_contiguous_out_indices_extraction_parity(self):
        prob = self.tmp / "prob.cec2"
        n_pi, gates, outs = create_mock_miter(prob, n_pi=4, n_out=6)

        # Groups with arbitrary non-contiguous output index order
        groups_spec = [[5, 2, 0], [4, 1, 3]]
        out_dir = self.tmp / "shards"
        manifest = cec_shard.create_shards(
            prob,
            out_dir,
            shards=None,
            shard_size=3,
            prefix="test_shard",
            trim_coi=True,
            groups=groups_spec,
        )

        self.assertEqual(len(manifest), 2)
        self.assertEqual(manifest[0]["out_indices"], [5, 2, 0])
        self.assertEqual(manifest[1]["out_indices"], [4, 1, 3])

        # Verify manifest.json contains out_indices
        manifest_data = json.loads((out_dir / "manifest.json").read_text(encoding="utf-8"))
        self.assertEqual(manifest_data["shards"][0]["out_indices"], [5, 2, 0])
        self.assertEqual(manifest_data["shards"][1]["out_indices"], [4, 1, 3])

        # Verify functional extraction parity over all 16 input combinations
        shard0_path = pathlib.Path(str(manifest[0]["path"]))
        shard1_path = pathlib.Path(str(manifest[1]["path"]))
        s0_pi, s0_gates, s0_outs = cec_shard.read_cec2(shard0_path)
        s1_pi, s1_gates, s1_outs = cec_shard.read_cec2(shard1_path)

        for mask in range(16):
            inp = [(mask >> b) & 1 for b in range(4)]
            orig_vals = eval_cec2(n_pi, gates, outs, inp)
            s0_vals = eval_cec2(s0_pi, s0_gates, s0_outs, inp)
            s1_vals = eval_cec2(s1_pi, s1_gates, s1_outs, inp)

            # Shard 0 was extracted from [5, 2, 0]
            self.assertEqual(s0_vals[0], orig_vals[5])
            self.assertEqual(s0_vals[1], orig_vals[2])
            self.assertEqual(s0_vals[2], orig_vals[0])

            # Shard 1 was extracted from [4, 1, 3]
            self.assertEqual(s1_vals[0], orig_vals[4])
            self.assertEqual(s1_vals[1], orig_vals[1])
            self.assertEqual(s1_vals[2], orig_vals[3])


class TestHybridDispatchRouting(unittest.TestCase):
    """(b) Test tag-3 / tag-7 / tag-8 hybrid dispatch routing (including tag-8 upper-half product)."""

    def setUp(self):
        self.tmp_dir = tempfile.TemporaryDirectory()
        self.tmp = pathlib.Path(self.tmp_dir.name)

    def tearDown(self):
        self.tmp_dir.cleanup()

    def test_ceh2_has_art_cut_tag_detection(self):
        # Tag 3: OP_EQUIV_ART_CUT
        p3 = self.tmp / "tag3.ceh2"
        p3.write_bytes(make_ceh2_stream([(3, b"\x00" * 16)]))
        self.assertTrue(cec_shard.ceh2_has_art_cut(p3))

        # Tag 7: OP_RE_STRASH
        p7 = self.tmp / "tag7.ceh2"
        p7.write_bytes(make_ceh2_stream([(7, b"\x00" * 12)]))
        self.assertTrue(cec_shard.ceh2_has_art_cut(p7))

        # Tag 8: OP_EQUIV_ART_CUT_AUX (tag-8-only upper-half-product stream)
        p8 = self.tmp / "tag8_upper_half.ceh2"
        p8.write_bytes(make_ceh2_stream([(8, b"\x00" * 24)]))
        self.assertTrue(cec_shard.ceh2_has_art_cut(p8))

        # Mixed tags including tag 8
        pmixed = self.tmp / "mixed.ceh2"
        pmixed.write_bytes(make_ceh2_stream([(1, b"\x00" * 8), (8, b"\x00" * 16)]))
        self.assertTrue(cec_shard.ceh2_has_art_cut(pmixed))

        # Non-hybrid tags (e.g. tag 1, tag 2)
        p_plain = self.tmp / "plain.ceh2"
        p_plain.write_bytes(make_ceh2_stream([(1, b"\x00" * 8), (2, b"\x00" * 8)]))
        self.assertFalse(cec_shard.ceh2_has_art_cut(p_plain))

        # Non-existent or empty
        self.assertFalse(cec_shard.ceh2_has_art_cut(self.tmp / "nonexistent.ceh2"))
        p_empty = self.tmp / "empty.ceh2"
        p_empty.write_bytes(b"")
        self.assertFalse(cec_shard.ceh2_has_art_cut(p_empty))

    def test_dispatch_routing_for_all_hybrid_tags(self):
        prob = self.tmp / "test.cec2"
        create_mock_miter(prob, n_pi=2, n_out=2)

        # Helper to run dispatch test with a given tag
        log_path = self.tmp / "dispatch.log"
        mock_cec = self.tmp / "mock_cec.py"
        mock_cec.write_text(
            f"import sys, pathlib\npathlib.Path('{log_path}').write_text('CEC_CLI', encoding='utf-8')\nsys.exit(20)\n",
            encoding="utf-8",
        )
        mock_hyb = self.tmp / "mock_hyb.py"
        mock_hyb.write_text(
            f"import sys, pathlib\npathlib.Path('{log_path}').write_text('CEC_HYB_CLI', encoding='utf-8')\nsys.exit(20)\n",
            encoding="utf-8",
        )

        # Test tags 3, 7, 8 (all must route to cec_hyb_cli)
        for tag in (3, 7, 8):
            mock_sw = self.tmp / f"mock_sw_tag{tag}.py"
            mock_sw.write_text(
                "import sys, pathlib, struct\n"
                "p = pathlib.Path(sys.argv[2])\n"
                f"p.write_bytes(struct.pack('<2I', 0x32484543, 1) + struct.pack('<2I', {tag}, 4) + b'\\x00' * 4)\n",
                encoding="utf-8",
            )
            entry = {"index": 0, "path": str(prob)}
            idx, rc, _ = cec_shard._run_one_shard(
                entry,
                sweeper=f"{sys.executable} {mock_sw}",
                cec_cli=f"{sys.executable} {mock_cec}",
                cec_hyb_cli=f"{sys.executable} {mock_hyb}",
                work_mb=None,
                extra_sweeper_args=[],
            )
            self.assertEqual(rc, 20)
            self.assertEqual(log_path.read_text(encoding="utf-8").strip(), "CEC_HYB_CLI")

        # Test non-hybrid tag 1 (must route to standard cec_cli)
        mock_sw_plain = self.tmp / "mock_sw_plain.py"
        mock_sw_plain.write_text(
            "import sys, pathlib, struct\n"
            "p = pathlib.Path(sys.argv[2])\n"
            "p.write_bytes(struct.pack('<2I', 0x32484543, 1) + struct.pack('<2I', 1, 4) + b'\\x00' * 4)\n",
            encoding="utf-8",
        )
        entry = {"index": 0, "path": str(prob)}
        idx, rc, _ = cec_shard._run_one_shard(
            entry,
            sweeper=f"{sys.executable} {mock_sw_plain}",
            cec_cli=f"{sys.executable} {mock_cec}",
            cec_hyb_cli=f"{sys.executable} {mock_hyb}",
            work_mb=None,
            extra_sweeper_args=[],
        )
        self.assertEqual(rc, 20)
        self.assertEqual(log_path.read_text(encoding="utf-8").strip(), "CEC_CLI")

        # Test tag 8 without cec_hyb_cli configured (must fall back to cec_cli)
        mock_sw_tag8 = self.tmp / "mock_sw_tag8.py"
        entry = {"index": 0, "path": str(prob)}
        idx, rc, _ = cec_shard._run_one_shard(
            entry,
            sweeper=f"{sys.executable} {mock_sw_tag8}",
            cec_cli=f"{sys.executable} {mock_cec}",
            cec_hyb_cli=None,
            work_mb=None,
            extra_sweeper_args=[],
        )
        self.assertEqual(rc, 20)
        self.assertEqual(log_path.read_text(encoding="utf-8").strip(), "CEC_CLI")


class TestKeepGoingReportAndRetryMerge(unittest.TestCase):
    """(c) Test --keep-going + --report JSON output + --retry-merge-unknown."""

    def setUp(self):
        self.tmp_dir = tempfile.TemporaryDirectory()
        self.tmp = pathlib.Path(self.tmp_dir.name)

    def tearDown(self):
        self.tmp_dir.cleanup()

    def test_keep_going_and_report_json(self):
        prob = self.tmp / "prob.cec2"
        create_mock_miter(prob, n_pi=4, n_out=6)

        # Mock sweeper: touch .ceh2
        mock_sw = self.tmp / "mock_sw.py"
        mock_sw.write_text(
            "import sys, pathlib\npathlib.Path(sys.argv[2]).write_bytes(b'')\n",
            encoding="utf-8",
        )

        # Mock solver: shard 0 returns 10 (CEX), shard 1 returns 20 (EQ)
        mock_solver = self.tmp / "mock_solver.py"
        mock_solver.write_text(
            "import sys\n"
            "prob = sys.argv[1]\n"
            "if '0000' in prob:\n"
            "    sys.exit(10)\n"
            "else:\n"
            "    sys.exit(20)\n",
            encoding="utf-8",
        )

        report_file = self.tmp / "report.json"
        cmd = [
            sys.executable,
            str(TOOLS_DIR / "cec_shard.py"),
            "run",
            str(prob),
            "--cec-cli", f"{sys.executable} {mock_solver}",
            "--sweeper", f"{sys.executable} {mock_sw}",
            "--shard-size", "3",
            "--keep-going",
            "--report", str(report_file),
            "--work-dir", str(self.tmp / "work"),
        ]

        res = subprocess.run(cmd, capture_output=True, text=True, check=False)
        self.assertEqual(res.returncode, 10)

        # Check report
        self.assertTrue(report_file.is_file())
        rep = json.loads(report_file.read_text(encoding="utf-8"))
        self.assertEqual(rep["verdict"], "COUNTEREXAMPLE")
        self.assertEqual(rep["rc"], 10)
        self.assertEqual(rep["total_shards"], 2)
        self.assertEqual(rep["shards"][0]["verdict"], "COUNTEREXAMPLE")
        self.assertEqual(rep["shards"][0]["rc"], 10)
        self.assertEqual(rep["shards"][1]["verdict"], "EQUIVALENT")
        self.assertEqual(rep["shards"][1]["rc"], 20)
        self.assertEqual(rep["shards"][0]["out_indices"], [0, 1, 2])
        self.assertEqual(rep["shards"][1]["out_indices"], [3, 4, 5])

    def test_retry_merge_unknown_success(self):
        # 3 shards: shard 0 -> 20, shard 1 -> 0 (UNKNOWN), shard 2 -> 20
        # When shard 1 is merged with shard 2 (merged_0001_0002.cec2), solver returns 20!
        prob = self.tmp / "prob.cec2"
        create_mock_miter(prob, n_pi=4, n_out=6)

        mock_sw = self.tmp / "mock_sw.py"
        mock_sw.write_text(
            "import sys, pathlib\npathlib.Path(sys.argv[2]).write_bytes(b'')\n",
            encoding="utf-8",
        )

        mock_solver = self.tmp / "mock_solver.py"
        mock_solver.write_text(
            "import sys\n"
            "prob = sys.argv[1]\n"
            "if 'merged' in prob:\n"
            "    sys.exit(20)\n"
            "elif '0001' in prob:\n"
            "    sys.exit(0)\n"  # Shard 1 alone is UNKNOWN
            "else:\n"
            "    sys.exit(20)\n",
            encoding="utf-8",
        )

        # Run without retry-merge-unknown: should fail with rc=0 (UNKNOWN)
        res_no_retry = subprocess.run([
            sys.executable,
            str(TOOLS_DIR / "cec_shard.py"),
            "run",
            str(prob),
            "--cec-cli", f"{sys.executable} {mock_solver}",
            "--sweeper", f"{sys.executable} {mock_sw}",
            "--shard-size", "2",
            "--work-dir", str(self.tmp / "work_no_retry"),
        ], capture_output=True, text=True, check=False)
        self.assertEqual(res_no_retry.returncode, 0)
        self.assertIn("s UNKNOWN", res_no_retry.stdout)

        # Run with --retry-merge-unknown: should merge shard 1 with adjacent shard and succeed with rc=20
        report_file = self.tmp / "merge_report.json"
        res_retry = subprocess.run([
            sys.executable,
            str(TOOLS_DIR / "cec_shard.py"),
            "run",
            str(prob),
            "--cec-cli", f"{sys.executable} {mock_solver}",
            "--sweeper", f"{sys.executable} {mock_sw}",
            "--shard-size", "2",
            "--retry-merge-unknown",
            "--report", str(report_file),
            "--work-dir", str(self.tmp / "work_retry"),
        ], capture_output=True, text=True, check=False)
        self.assertEqual(res_retry.returncode, 20)
        self.assertIn("s EQUIVALENT", res_retry.stdout)

        rep = json.loads(report_file.read_text(encoding="utf-8"))
        self.assertEqual(rep["verdict"], "EQUIVALENT")
        self.assertEqual(rep["rc"], 20)
        self.assertTrue(all(s["rc"] == 20 for s in rep["shards"]))

    def test_retry_merge_disabled_with_groups(self):
        # When --groups is supplied, --retry-merge-unknown must NOT be triggered
        prob = self.tmp / "prob.cec2"
        create_mock_miter(prob, n_pi=4, n_out=6)

        mock_sw = self.tmp / "mock_sw.py"
        mock_sw.write_text(
            "import sys, pathlib\npathlib.Path(sys.argv[2]).write_bytes(b'')\n",
            encoding="utf-8",
        )

        mock_solver = self.tmp / "mock_solver.py"
        mock_solver.write_text(
            "import sys\n"
            "prob = sys.argv[1]\n"
            "if '0001' in prob:\n"
            "    sys.exit(0)\n"  # UNKNOWN
            "else:\n"
            "    sys.exit(20)\n",
            encoding="utf-8",
        )

        groups_arg = json.dumps([[0, 1], [2, 3], [4, 5]])
        res = subprocess.run([
            sys.executable,
            str(TOOLS_DIR / "cec_shard.py"),
            "run",
            str(prob),
            "--cec-cli", f"{sys.executable} {mock_solver}",
            "--sweeper", f"{sys.executable} {mock_sw}",
            "--shard-size", "2",
            "--groups", groups_arg,
            "--retry-merge-unknown",
            "--work-dir", str(self.tmp / "work_groups"),
        ], capture_output=True, text=True, check=False)
        # Should stay UNKNOWN (rc=0) because --groups disables retry-merge-unknown
        self.assertEqual(res.returncode, 0)
        self.assertIn("s UNKNOWN", res.stdout)


class TestCliCompatibility(unittest.TestCase):
    """Test standard CLI commands and backward compatibility."""

    def setUp(self):
        self.tmp_dir = tempfile.TemporaryDirectory()
        self.tmp = pathlib.Path(self.tmp_dir.name)

    def tearDown(self):
        self.tmp_dir.cleanup()

    def test_split_and_run_legacy_flags(self):
        prob = self.tmp / "prob.cec2"
        create_mock_miter(prob, n_pi=4, n_out=8)

        # Test split with --shards
        out_shards = self.tmp / "shards"
        res_split = subprocess.run([
            sys.executable,
            str(TOOLS_DIR / "cec_shard.py"),
            "split",
            str(prob),
            "-o", str(out_shards),
            "--shards", "4",
        ], capture_output=True, text=True, check=False)
        self.assertEqual(res_split.returncode, 0)
        self.assertTrue((out_shards / "manifest.json").is_file())

        # Test run with --shards
        mock_sw = self.tmp / "mock_sw.py"
        mock_sw.write_text(
            "import sys, pathlib\npathlib.Path(sys.argv[2]).write_bytes(b'')\n",
            encoding="utf-8",
        )
        mock_solver = self.tmp / "mock_solver.py"
        mock_solver.write_text("import sys\nsys.exit(20)\n", encoding="utf-8")

        res_run = subprocess.run([
            sys.executable,
            str(TOOLS_DIR / "cec_shard.py"),
            "run",
            str(prob),
            "--cec-cli", f"{sys.executable} {mock_solver}",
            "--sweeper", f"{sys.executable} {mock_sw}",
            "--shards", "4",
            "--trim-coi",
        ], capture_output=True, text=True, check=False)
        self.assertEqual(res_run.returncode, 20)
        self.assertIn("s EQUIVALENT", res_run.stdout)


class TestAutoShardClustering(unittest.TestCase):
    """Test --auto-shards COI clustering and balanced parallel shard dispatch."""

    def setUp(self):
        self.tmp_dir = tempfile.TemporaryDirectory()
        self.tmp = pathlib.Path(self.tmp_dir.name)

    def tearDown(self):
        self.tmp_dir.cleanup()

    def _build_interleaved_lanes_cec2(
        self, path: pathlib.Path, bug_lane: int | None = None
    ) -> list[list[int]]:
        # 4 lanes sharing 2 global control PIs (c0, c1), each with two 4-bit inputs (8 PIs/lane).
        # Output index layout is interleaved across lanes: out[4*k + lane] = lane's bit k.
        n_lanes = 4
        lane_w = 4
        n_ctrl = 2
        n_pi = n_ctrl + n_lanes * 2 * lane_w
        gates: list[tuple[int, int]] = []

        def mk_and(a: int, b: int) -> int:
            if a == 0 or b == 0 or a == (b ^ 1):
                return 0
            if a == 1 or a == b:
                return b
            if b == 1:
                return a
            nid = n_pi + 1 + len(gates)
            gates.append((a, b))
            return nid * 2

        def mk_or(a: int, b: int) -> int:
            return mk_and(a ^ 1, b ^ 1) ^ 1

        def mk_xor(a: int, b: int) -> int:
            return mk_and(mk_or(a, b), mk_and(a, b) ^ 1)

        c0, c1 = 2 * 1, 2 * 2
        ctrl_l = mk_and(c0 ^ 1, c1)
        ctrl_r = mk_or(c0, c1 ^ 1) ^ 1

        lane_outs: list[list[tuple[int, int]]] = []
        for l_idx in range(n_lanes):
            base = n_ctrl + l_idx * (2 * lane_w)
            xs = [2 * (1 + base + i) for i in range(lane_w)]
            ys = [2 * (1 + base + lane_w + i) for i in range(lane_w)]
            outs_l: list[tuple[int, int]] = []
            acc_l, acc_r = ctrl_l, ctrl_r
            for k in range(lane_w):
                # Cumulative cone: bit k depends on xs[0..k], ys[0..k], and shared ctrl
                acc_l = mk_xor(acc_l, mk_and(xs[k], ys[k]))
                acc_r = mk_xor(acc_r, mk_and(ys[k], xs[k]))
                ol = acc_l
                or_ = acc_r ^ (1 if (bug_lane == l_idx and k == lane_w - 1) else 0)
                outs_l.append((ol, or_))
            lane_outs.append(outs_l)

        outs: list[tuple[int, int]] = []
        expected_groups: list[list[int]] = [[] for _ in range(n_lanes)]
        for k in range(lane_w):
            for l_idx in range(n_lanes):
                expected_groups[l_idx].append(len(outs))
                outs.append(lane_outs[l_idx][k])

        cec_shard.write_cec2(path, n_pi, gates, outs)
        return expected_groups

    def test_auto_cluster_interleaved_lanes_with_shared_ctrl(self):
        prob = self.tmp / "lanes_eq.cec2"
        expected_groups = self._build_interleaved_lanes_cec2(prob)
        n_pi, gates, outs = cec_shard.read_cec2(prob)
        clusters = cec_shard.auto_cluster_outputs(n_pi, gates, outs)
        self.assertEqual([sorted(c) for c in clusters], expected_groups)

    def test_auto_shards_split_and_run_eq_and_mutated(self):
        eq_prob = self.tmp / "lanes_eq.cec2"
        bug_prob = self.tmp / "lanes_bug.cec2"
        expected_groups = self._build_interleaved_lanes_cec2(eq_prob, bug_lane=None)
        self._build_interleaved_lanes_cec2(bug_prob, bug_lane=2)

        out_dir = self.tmp / "auto_split"
        manifest = cec_shard.create_shards(
            eq_prob, out_dir, shards=2, shard_size=None, prefix="auto",
            trim_coi=True, auto_shards=True,
        )
        self.assertEqual(len(manifest), 2)
        self.assertEqual(
            set(manifest[0]["out_indices"]),
            set(expected_groups[0] + expected_groups[2]),
        )
        self.assertEqual(
            set(manifest[1]["out_indices"]),
            set(expected_groups[1] + expected_groups[3]),
        )

        # Verify against real cec_sweep_gen C++ sweeper + lightweight SAT/CEH2 checker
        sweeper_bin = self.tmp / "cec_sweep_gen"
        subprocess.run(
            ["g++", "-std=c++20", "-O2", "-pthread",
             str(TOOLS_DIR / "cec_sweep_gen.cpp"), "-o", str(sweeper_bin)],
            check=True,
        )
        mock_cli = self.tmp / "ceh2_verdict.py"
        mock_cli.write_text(
            "import struct, sys, pathlib\n"
            "b = pathlib.Path(sys.argv[2]).read_bytes()\n"
            "magic, n_ops = struct.unpack_from('<2I', b, 0)\n"
            "assert magic == 0x32484543\n"
            "pos = 8\n"
            "has_cex = False\n"
            "for _ in range(n_ops):\n"
            "    tag, op_len = struct.unpack_from('<2I', b, pos)\n"
            "    pos += 8 + op_len\n"
            "    if tag == 5: has_cex = True\n"
            "sys.exit(10 if has_cex else 20)\n",
            encoding="utf-8",
        )

        res_eq = subprocess.run([
            sys.executable, str(TOOLS_DIR / "cec_shard.py"),
            "run", str(eq_prob),
            "--sweeper", str(sweeper_bin),
            "--cec-cli", f"{sys.executable} {mock_cli}",
            "--auto-shards", "-j", "2", "--trim-coi",
        ], capture_output=True, text=True, check=False)
        self.assertEqual(res_eq.returncode, 20, res_eq.stderr)
        self.assertIn("s EQUIVALENT (2 shards verified)", res_eq.stdout)

        res_bug = subprocess.run([
            sys.executable, str(TOOLS_DIR / "cec_shard.py"),
            "run", str(bug_prob),
            "--sweeper", str(sweeper_bin),
            "--cec-cli", f"{sys.executable} {mock_cli}",
            "--auto-shards", "-j", "2", "--trim-coi",
        ], capture_output=True, text=True, check=False)
        self.assertEqual(res_bug.returncode, 10, res_bug.stderr)
        self.assertIn("s COUNTEREXAMPLE", res_bug.stdout)


class TestAiger19SeqPairSharding(unittest.TestCase):
    """Test AIGER 1.9 sequential pair step-miter building and auto-sharded dispatch."""

    def setUp(self):
        self.tmp_dir = tempfile.TemporaryDirectory()
        self.tmp = pathlib.Path(self.tmp_dir.name)

    def tearDown(self):
        self.tmp_dir.cleanup()

    @staticmethod
    def _enc_uleb(v: int) -> bytes:
        out = bytearray()
        while True:
            b = v & 0x7F
            v >>= 7
            if v:
                out.append(b | 0x80)
            else:
                out.append(b)
                return bytes(out)

    def _write_aig19(
        self, path: pathlib.Path, I: int, latches: list[tuple[int, int]],
        outs: list[int], ands: list[tuple[int, int]],
        syms: list[str] | None = None,
        bad: list[int] | None = None,
        constr: list[int] | None = None,
        just: list[list[int]] | None = None,
    ) -> None:
        L, O, A = len(latches), len(outs), len(ands)
        M = I + L + A
        B = len(bad or [])
        C = len(constr or [])
        J = len(just or [])
        hdr = f"aig {M} {I} {L} {O} {A}"
        if B or C or J:
            hdr += f" {B} {C} {J} 0"
        lines = [hdr + "\n"]
        for nx, rst in latches:
            lines.append(f"{nx} {rst}\n")
        for o in outs:
            lines.append(f"{o}\n")
        for b in bad or []:
            lines.append(f"{b}\n")
        for c in constr or []:
            lines.append(f"{c}\n")
        for j in just or []:
            lines.append(f"{len(j)}\n")
        for j in just or []:
            for jl in j:
                lines.append(f"{jl}\n")
        blob = bytearray("".join(lines).encode("ascii"))
        for k, (r0, r1) in enumerate(ands):
            lhs = 2 * (I + L + 1 + k)
            if r0 < r1:
                r0, r1 = r1, r0
            blob.extend(self._enc_uleb(lhs - r0))
            blob.extend(self._enc_uleb(r0 - r1))
        if syms:
            blob.extend(("".join(f"{s}\n" for s in syms)).encode("ascii"))
        path.write_bytes(bytes(blob))

    def test_seq_aiger19_auto_shards_eq_and_mutated_and_rejects_bad(self):
        # Gold has l0 s0 (rst=0), l1 s1 (rst=1). Impl maps l0->s1 (rst=1), l1->s0 (rst=0), l2->aux (free)
        gold = self.tmp / "seq_gold.aig"
        impl_eq = self.tmp / "seq_impl_eq.aig"
        impl_bug = self.tmp / "seq_impl_bug.aig"
        impl_c1 = self.tmp / "seq_c1.aig"
        impl_bad_rst = self.tmp / "seq_bad_rst.aig"

        # Rewrite cleanly with l1 matching r0=0 (non-inverted)
        self._write_aig19(
            gold, I=2, latches=[(10, 0), (12, 1)], outs=[6, 8],
            ands=[(2, 6), (4, 8)], syms=["i0 x0", "i1 x1", "l0 s0", "l1 s1"],
            bad=[0], just=[[6]],
        )
        # Impl: l0=s1 (rst=1), l1=s0 (rst=0), l2=aux (rst=0); vars x0=2,x1=4,s1=6,s0=8,aux=10
        # s1_nx = (4,6)->12, (12,12)->14; s0_nx = (2,8)->16; outs=[8, 6]
        self._write_aig19(
            impl_eq, I=2, latches=[(14, 1), (16, 0), (2, 0)], outs=[8, 6],
            ands=[(4, 6), (12, 12), (2, 8)], syms=["i0 x0", "i1 x1", "l0 s1", "l1 s0", "l2 aux"],
            bad=[0], just=[[6]],
        )
        self._write_aig19(
            impl_bug, I=2, latches=[(14, 1), (17, 0), (2, 0)], outs=[8, 6],
            ands=[(4, 6), (12, 12), (2, 8)], syms=["i0 x0", "i1 x1", "l0 s1", "l1 s0", "l2 aux"],
        )
        self._write_aig19(
            impl_c1, I=1, latches=[], outs=[2], ands=[], constr=[2],
        )
        self._write_aig19(
            impl_bad_rst, I=2, latches=[(14, 1), (16, 1), (2, 0)], outs=[8, 6],
            ands=[(4, 6), (12, 12), (2, 8)], syms=["i0 x0", "i1 x1", "l0 s1", "l1 s0", "l2 aux"],
        )

        # Reject C > 0 and reset mismatch
        with self.assertRaisesRegex(ValueError, "constraints"):
            cec_shard.build_aiger_pair_cec2(gold, impl_c1)
        with self.assertRaisesRegex(ValueError, "reset mismatch"):
            cec_shard.build_aiger_pair_cec2(gold, impl_bad_rst, match_mode="name", allow_free_impl=True)

        sweeper_bin = self.tmp / "cec_sweep_gen"
        subprocess.run(
            ["g++", "-std=c++20", "-O2", "-pthread",
             str(TOOLS_DIR / "cec_sweep_gen.cpp"), "-o", str(sweeper_bin)],
            check=True,
        )
        mock_cli = self.tmp / "ceh2_verdict.py"
        mock_cli.write_text(
            "import struct, sys, pathlib\n"
            "b = pathlib.Path(sys.argv[2]).read_bytes()\n"
            "magic, n_ops = struct.unpack_from('<2I', b, 0)\n"
            "assert magic == 0x32484543\n"
            "pos, has_cex = 8, False\n"
            "for _ in range(n_ops):\n"
            "    tag, op_len = struct.unpack_from('<2I', b, pos)\n"
            "    pos += 8 + op_len\n"
            "    if tag == 5: has_cex = True\n"
            "sys.exit(10 if has_cex else 20)\n",
            encoding="utf-8",
        )

        # 2 lanes (x0/s0 vs x1/s1) auto-sharded into 2 balanced COI shards -> rc=20
        split_dir = self.tmp / "seq_shards"
        res_eq = subprocess.run([
            sys.executable, str(TOOLS_DIR / "cec_shard.py"),
            "run", "--aig0", str(gold), "--aig1", str(impl_eq),
            "--match-mode", "name", "--allow-free-impl",
            "--sweeper", str(sweeper_bin),
            "--cec-cli", f"{sys.executable} {mock_cli}",
            "--auto-shards", "-j", "2", "--trim-coi",
            "--work-dir", str(split_dir), "--keep-shards",
        ], capture_output=True, text=True, check=False)
        self.assertEqual(res_eq.returncode, 20, res_eq.stderr)
        manifest = json.loads((split_dir / "manifest.json").read_text(encoding="utf-8"))
        self.assertEqual(len(manifest["shards"]), 2)

        # Mutated sequential pair -> rc=10
        res_bug = subprocess.run([
            sys.executable, str(TOOLS_DIR / "cec_shard.py"),
            "run", "--aig0", str(gold), "--aig1", str(impl_bug),
            "--match-mode", "name", "--allow-free-impl",
            "--sweeper", str(sweeper_bin),
            "--cec-cli", f"{sys.executable} {mock_cli}",
            "--auto-shards", "-j", "2", "--trim-coi",
        ], capture_output=True, text=True, check=False)
        self.assertEqual(res_bug.returncode, 10, res_bug.stderr)
        self.assertIn("s COUNTEREXAMPLE", res_bug.stdout)

        # Direct unsharded pair verifier path (--cec-pair-cli --shards 1)
        mock_pair_cli = self.tmp / "mock_pair_cli.py"
        mock_pair_cli.write_text(
            "import sys\n"
            "assert len(sys.argv) >= 5\n"
            "sys.exit(20)\n",
            encoding="utf-8",
        )
        res_pair = subprocess.run([
            sys.executable, str(TOOLS_DIR / "cec_shard.py"),
            "run", "--aig0", str(gold), "--aig1", str(impl_eq),
            "--match-mode", "name", "--allow-free-impl",
            "--sweeper", str(sweeper_bin),
            "--cec-pair-cli", f"{sys.executable} {mock_pair_cli}",
            "--shards", "1",
        ], capture_output=True, text=True, check=False)
        self.assertEqual(res_pair.returncode, 20, res_pair.stderr)
        self.assertIn("EQUIVALENT", res_pair.stdout)


class TestPerShardSubprocessTimeout(unittest.TestCase):
    """PR-R44-4: bounded per-shard timeouts emit UNKNOWN (rc=0) instead of hanging."""

    def setUp(self):
        self.tmp_dir = tempfile.TemporaryDirectory()
        self.tmp = pathlib.Path(self.tmp_dir.name)

    def tearDown(self):
        self.tmp_dir.cleanup()

    def test_shard_solver_timeout_emits_unknown_record_and_finishes_fast(self):
        prob = self.tmp / "prob.cec2"
        create_mock_miter(prob, n_pi=4, n_out=6)

        mock_sw = self.tmp / "mock_sw.py"
        mock_sw.write_text(
            "import sys, pathlib\npathlib.Path(sys.argv[2]).write_bytes(b'')\n",
            encoding="utf-8",
        )
        mock_solver = self.tmp / "mock_solver_hang.py"
        mock_solver.write_text(
            "import sys, time\n"
            "if '0000' in sys.argv[1]:\n"
            "    time.sleep(15)\n"
            "sys.exit(20)\n",
            encoding="utf-8",
        )
        report_file = self.tmp / "timeout_report.json"
        t0 = time.monotonic()
        res = subprocess.run(
            [
                sys.executable,
                str(TOOLS_DIR / "cec_shard.py"),
                "run",
                str(prob),
                "--cec-cli", f"{sys.executable} {mock_solver}",
                "--sweeper", f"{sys.executable} {mock_sw}",
                "--shard-size", "3",
                "--shard-timeout", "0.25",
                "--report", str(report_file),
                "--work-dir", str(self.tmp / "work"),
            ],
            capture_output=True,
            text=True,
            timeout=10,
            check=False,
        )
        elapsed = time.monotonic() - t0
        self.assertLess(elapsed, 5.0)
        self.assertEqual(res.returncode, 0, res.stdout + res.stderr)
        self.assertIn("s UNKNOWN", res.stdout)
        self.assertIn("timed out", res.stderr)

        rep = json.loads(report_file.read_text(encoding="utf-8"))
        self.assertEqual(rep["verdict"], "UNKNOWN")
        self.assertEqual(rep["rc"], 0)
        self.assertEqual(rep["shards"][0]["verdict"], "UNKNOWN")
        self.assertEqual(rep["shards"][0]["rc"], 0)
        self.assertIn("timed out", rep["shards"][0]["info"])
        self.assertEqual(rep["shards"][1]["verdict"], "EQUIVALENT")
        self.assertEqual(rep["shards"][1]["rc"], 20)

    def test_sweeper_and_direct_aiger_pair_timeouts(self):
        prob = self.tmp / "prob.cec2"
        create_mock_miter(prob, n_pi=2, n_out=2)

        hang_sw = self.tmp / "hang_sw.py"
        hang_sw.write_text("import time\ntime.sleep(15)\n", encoding="utf-8")
        fast_sw = self.tmp / "fast_sw.py"
        fast_sw.write_text(
            "import sys, pathlib\npathlib.Path(sys.argv[2]).write_bytes(b'')\n",
            encoding="utf-8",
        )
        fast_cli = self.tmp / "fast_cli.py"
        fast_cli.write_text("import sys\nsys.exit(20)\n", encoding="utf-8")
        hang_pair_cli = self.tmp / "hang_pair_cli.py"
        hang_pair_cli.write_text("import time\ntime.sleep(15)\n", encoding="utf-8")

        t0 = time.monotonic()
        idx, rc, info = cec_shard._run_one_shard(
            {"index": 0, "path": str(prob)},
            sweeper=f"{sys.executable} {hang_sw}",
            cec_cli=f"{sys.executable} {fast_cli}",
            cec_hyb_cli=None,
            work_mb=None,
            extra_sweeper_args=[],
            shard_timeout=0.2,
        )
        self.assertLess(time.monotonic() - t0, 5.0)
        self.assertEqual(idx, 0)
        self.assertEqual(rc, 0)
        self.assertIn("sweeper timed out", info)

        aig = self.tmp / "pair.aag"
        aig.write_text("aag 1 1 0 1 0\n2\n2\ni0 x0\n", encoding="utf-8")
        res_pair = subprocess.run(
            [
                sys.executable,
                str(TOOLS_DIR / "cec_shard.py"),
                "run",
                "--aig0", str(aig),
                "--aig1", str(aig),
                "--sweeper", f"{sys.executable} {fast_sw}",
                "--cec-pair-cli", f"{sys.executable} {hang_pair_cli}",
                "--shards", "1",
                "--shard-timeout", "0.2",
            ],
            capture_output=True,
            text=True,
            timeout=10,
            check=False,
        )
        self.assertEqual(res_pair.returncode, 0, res_pair.stdout + res_pair.stderr)
        self.assertIn("s UNKNOWN", res_pair.stdout)
        self.assertIn("solver timed out", res_pair.stderr)

        bad_arg = subprocess.run(
            [
                sys.executable,
                str(TOOLS_DIR / "cec_shard.py"),
                "run",
                str(prob),
                "--cec-cli", f"{sys.executable} {fast_cli}",
                "--sweeper", f"{sys.executable} {fast_sw}",
                "--shard-timeout", "-1",
            ],
            capture_output=True,
            text=True,
            timeout=10,
            check=False,
        )
        self.assertEqual(bad_arg.returncode, 2)

    def test_all_subprocess_calls_specify_timeout(self):
        src = pathlib.Path(cec_shard.__file__).read_text(encoding="utf-8")
        tree = ast.parse(src)
        missing: list[int] = []
        for node in ast.walk(tree):
            if (
                isinstance(node, ast.Call)
                and isinstance(node.func, ast.Attribute)
                and isinstance(node.func.value, ast.Name)
                and node.func.value.id == "subprocess"
                and node.func.attr in ("run", "check_output", "check_call", "call")
            ):
                if not any(kw.arg == "timeout" for kw in node.keywords):
                    missing.append(node.lineno)
        self.assertEqual(missing, [], f"subprocess call(s) missing timeout=: lines {missing}")


if __name__ == "__main__":
    unittest.main()
