#!/usr/bin/env python3
"""Fast offline unit & shell-regression tests for `bench/sundance/run_devrez.sh`.

Covers PR-R96-1 pre-launch hardening with ZERO DevRez leases acquired:
  - `bash -n`, `--help`, and `--verify-bins-only` (x86_64/aarch64 static ELF64 + PT_INTERP reject).
  - Gap 1: `pick_live_ssh_sock`, per-arch `CM_SOCK` + `ControlMaster=auto` + `ControlPersist=2h`,
    single-session `gzip -1 -c` streaming (including preserving `results.jsonl` when `WORK_RC != 0`),
    clean `ssh -S "$CM_SOCK" -O exit` before lease release, and fallback `scp` on empty stream.
  - Gap 2: stale `/tmp/sundance_stage_*` auto-reuse guard (`git_rev`, `manifest.json`, `lanes.tsv`,
    `tier`, external solvers) and `--restage` flag.
  - Gap 3: `--strict-silicon` (`astoria/turin` Zen 5 family 26 / `9B45` on `x86_64`,
    `athena/maple` `Neoverse-V2` on `aarch64`, and non-strict fallback when omitted).
"""
from __future__ import annotations

import gzip
import json
import os
import pathlib
import shutil
import socket
import struct
import subprocess
import sys
import tempfile
import unittest

sys.dont_write_bytecode = True

PERF_DIR = pathlib.Path(__file__).resolve().parent
ROOT = PERF_DIR.parents[1]
RUN_DEVREZ_SH = ROOT / "bench/sundance/run_devrez.sh"
if str(PERF_DIR) not in sys.path:
    sys.path.insert(0, str(PERF_DIR))

import stage_c0_8suite_static as stg8  # noqa: E402


def make_elf64_bytes(e_machine: int, *, with_pt_interp: bool = False) -> bytes:
    """Build a minimal 64-bit little-endian ELF header + PT_LOAD/PT_INTERP phdr for `readelf`."""
    ehdr = bytearray(64)
    ehdr[0:4] = b"\x7fELF"
    ehdr[4] = 2  # ELFCLASS64
    ehdr[5] = 1  # ELFDATA2LSB
    ehdr[6] = 1  # EV_CURRENT
    struct.pack_into("<HHI", ehdr, 16, 2, e_machine, 1)  # ET_EXEC, e_machine, EV_CURRENT
    struct.pack_into("<Q", ehdr, 32, 64)                  # e_phoff
    struct.pack_into("<HHH", ehdr, 52, 64, 56, 1)         # e_ehsize, e_phentsize, e_phnum
    phdr = bytearray(56)
    struct.pack_into("<I", phdr, 0, 3 if with_pt_interp else 1)  # PT_INTERP=3, PT_LOAD=1
    return bytes(ehdr) + bytes(phdr)


def current_git_short_sha() -> str:
    res = subprocess.run(
        ["git", "-C", str(ROOT), "rev-parse", "--short=9", "HEAD"],
        capture_output=True, text=True, check=True,
    )
    return res.stdout.strip()


def write_exe(path: pathlib.Path, body: str) -> pathlib.Path:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text("#!/usr/bin/env bash\nset -euo pipefail\n" + body + "\n", encoding="utf-8")
    path.chmod(0o755)
    return path


def compile_tiny_static_runner(out_bin: pathlib.Path, work_dir: pathlib.Path) -> pathlib.Path:
    """Compile a minimal static x86_64 C99 `remote_sundance_runner` stub for offline tests."""
    src = work_dir / "tiny_runner.c"
    src.write_text(
        "#include <stdio.h>\n"
        "#include <string.h>\n"
        "int main(int argc, char **argv) {\n"
        "  const char *out_p = NULL;\n"
        "  for (int i = 1; i < argc; i++) {\n"
        "    if (strcmp(argv[i], \"--out\") == 0 && i + 1 < argc) out_p = argv[++i];\n"
        "  }\n"
        "  if (out_p) {\n"
        "    FILE *f = fopen(out_p, \"w\");\n"
        "    if (!f) return 2;\n"
        "    fprintf(f, \"{\\\"schema\\\":\\\"sundance_bench_v1\\\",\\\"verdict\\\":\\\"unsat\\\",\\\"check_rc\\\":1}\\n\");\n"
        "    fclose(f);\n"
        "  }\n"
        "  fprintf(stderr, \"TINY_RUNNER_OK\\n\");\n"
        "  return 0;\n"
        "}\n",
        encoding="utf-8",
    )
    cc_bin = stg8.resolve_cc_for_arch("x86_64")
    base_link, _ = stg8.probe_static_linker(cc_bin, "x86_64", work_dir)
    out_bin.parent.mkdir(parents=True, exist_ok=True)
    subprocess.run([*base_link, "-std=c99", "-O2", str(src), "-o", str(out_bin)], check=True)
    return out_bin


class TestSundanceDevRezGlue(unittest.TestCase):
    _tmp_ctx: tempfile.TemporaryDirectory[str]
    _static_runner_x64: pathlib.Path

    @classmethod
    def setUpClass(cls) -> None:
        cls._tmp_ctx = tempfile.TemporaryDirectory(prefix="sun_devrez_glue_cls_")
        cls._static_runner_x64 = compile_tiny_static_runner(
            pathlib.Path(cls._tmp_ctx.name) / "remote_sundance_runner",
            pathlib.Path(cls._tmp_ctx.name),
        )

    @classmethod
    def tearDownClass(cls) -> None:
        cls._tmp_ctx.cleanup()

    def _make_bundle(self, bdir: pathlib.Path, arch: str, *, git_rev: str | None = None, tier: str = "dev") -> None:
        (bdir / "bin").mkdir(parents=True, exist_ok=True)
        runner = bdir / "bin/remote_sundance_runner"
        if arch == "x86_64":
            shutil.copy2(self._static_runner_x64, runner)
        else:
            runner.write_bytes(make_elf64_bytes(0xB7))
            runner.chmod(0o755)
        (bdir / "instances.tsv").write_text("#id\ttheory\tkind\trel\tsha\texp\tcert\n", encoding="utf-8")
        (bdir / "lanes.tsv").write_text(
            "sun_c0\tsundance_4stage\tbin/remote_sundance_runner\t-\t-\n",
            encoding="utf-8",
        )
        if git_rev is not None:
            (bdir / "manifest.json").write_text(
                json.dumps({
                    "schema": "sundance_stage_v1",
                    "arch": arch,
                    "git_rev": git_rev,
                    "tier": tier,
                    "checker": "checkcore",
                }) + "\n",
                encoding="utf-8",
            )

    def _setup_mock_devrez(
        self,
        tdir: pathlib.Path,
        *,
        lscpu_by_arch: dict[str, str] | None = None,
        gzip_payload: bytes | None = None,
        corrupt_gz: bool = False,
        remote_work_rc: int = 0,
        reject_families: set[str] | None = None,
        live_sock_path: pathlib.Path | None = None,
    ) -> dict[str, pathlib.Path]:
        mock_bin = tdir / "mock_bin"
        mock_bin.mkdir(parents=True, exist_ok=True)
        lease_state = tdir / "active_lease.txt"
        events_log = tdir / "events.log"
        ssh_args_log = tdir / "ssh_args.log"
        scp_log = tdir / "scp.log"
        req_log = tdir / "req.log"

        write_exe(mock_bin / "gcertstatus", "exit 0")
        if live_sock_path is not None:
            write_exe(
                mock_bin / "ssh-add",
                f'if [[ "${{SSH_AUTH_SOCK:-}}" == "{live_sock_path}" ]]; then\n'
                "  echo 'ecdsa-sha2-nistp256 AAAAE2VjZHNh id_ecdsa_google'\n"
                "else\n"
                "  echo 'The agent has no identities.' >&2\n"
                "  exit 1\n"
                "fi",
            )
        else:
            write_exe(mock_bin / "ssh-add", "echo 'ecdsa-sha2-nistp256 AAAAE2VjZHNh id_ecdsa_google'")

        rej_expr = " ".join(sorted(reject_families or set()))
        res_par = write_exe(
            mock_bin / "reservation.par",
            f"""STATE="{lease_state}"
REQ_LOG="{req_log}"
EV_LOG="{events_log}"
REJECT_GENS="{rej_expr}"
if [[ "${{2:-}}" == "list" ]]; then
  if [[ -s "$STATE" ]]; then
    IFS='|' read -r lid bhost <"$STATE"
    printf '[{{"reservation_id":"%s","hostnames":["%s"]}}]\\n' "$lid" "$bhost"
  else
    echo '[]'
  fi
elif [[ "${{2:-}}" == "request" ]]; then
  fam=""; gen=""
  prev=""
  for arg in "$@"; do
    case "$prev" in
      -f) fam="$arg" ;;
      -g) gen="$arg" ;;
    esac
    prev="$arg"
  done
  printf '%s:%s\\n' "$fam" "$gen" >>"$REQ_LOG"
  for r in $REJECT_GENS; do
    if [[ "$gen" == "$r" ]]; then
      echo "No capacity for $fam/$gen" >&2
      exit 1
    fi
  done
  if [[ "$fam" == "athena" || "$fam" == "conan" ]]; then
    bhost="athena77"
  else
    bhost="astoria88"
  fi
  lid="lease-${{fam}}-${{gen}}"
  printf '%s|%s\\n' "$lid" "$bhost" >"$STATE"
  printf 'ACQUIRE:%s:%s\\n' "$fam" "$gen" >>"$EV_LOG"
  printf '{{"reservation_id":"%s","hostnames":["%s"]}}\\n' "$lid" "$bhost"
elif [[ "${{1:-}}" == "release" ]]; then
  printf 'RELEASE:%s\\n' "${{2:-}}" >>"$EV_LOG"
  rm -f "$STATE"
  echo 'released'
fi""",
        )

        ne_cli = write_exe(
            mock_bin / "node_entities_cli",
            """HOST="${2:-astoria88}"
if [[ "$HOST" == athena* || "$HOST" == conan* ]]; then
  cat <<EOF
Entity 0:
  type: HOST
  arch: ARM64
  hostname: ${HOST}-n1
EOF
else
  cat <<EOF
Entity 0:
  type: HOST
  arch: X86_64
  hostname: ${HOST}
EOF
fi""",
        )

        lscpu_map = lscpu_by_arch or {
            "x86_64": "Linux astoria88 x86_64\\nArchitecture: x86_64\\nCPU family: 26\\nModel name: AMD EPYC 9B45\\nCPU(s): 128\\n",
            "aarch64": "Linux athena77-n1 aarch64\\nArchitecture: aarch64\\nModel name: Neoverse-V2\\nCPU(s): 72\\n",
        }
        gz_b64 = ""
        if corrupt_gz:
            import base64
            gz_b64 = base64.b64encode(b"\x1f\x8b\x08\x00corrupt_truncated_gz").decode("ascii")
        elif gzip_payload is not None:
            import base64
            gz_b64 = base64.b64encode(gzip.compress(gzip_payload)).decode("ascii")

        write_exe(
            mock_bin / "ssh",
            f"""ARGS_LOG="{ssh_args_log}"
EV_LOG="{events_log}"
printf '%s\\n' "$*" >>"$ARGS_LOG"
if [[ " $* " == *" -O exit "* ]]; then
  printf 'CM_EXIT:%s\\n' "$*" >>"$EV_LOG"
  exit 0
fi
TARGET=""
for tok in "$@"; do
  if [[ "$tok" == root@* ]]; then TARGET="$tok"; break; fi
done
CMD="${{@: -1}}"
if [[ "$CMD" == *"lscpu"* ]]; then
  if [[ "$TARGET" == root@athena* || "$TARGET" == root@conan* ]]; then
    printf '%b' '{lscpu_map["aarch64"]}'
  else
    printf '%b' '{lscpu_map["x86_64"]}'
  fi
elif [[ "$CMD" == *"tar -x"* ]]; then
  cat >/dev/null
elif [[ "$CMD" == *"remote_sundance_runner"* ]]; then
  printf 'MOCK_REMOTE_STDERR_LINE\\n' >&2
  if [[ -n "{gz_b64}" ]]; then
    printf '%s' "{gz_b64}" | base64 -d
  fi
  exit {remote_work_rc}
fi""",
        )

        write_exe(
            mock_bin / "scp",
            f"""printf '%s\\n' "$*" >>"{scp_log}"
DST="${{@: -1}}"
if [[ "$DST" != *":"* ]]; then
  printf '{{"schema":"sundance_bench_v1","verdict":"sat","check_rc":0}}\\n' >"$DST"
fi""",
        )

        return {
            "mock_bin": mock_bin,
            "res_par": res_par,
            "ne_cli": ne_cli,
            "lease_state": lease_state,
            "events_log": events_log,
            "ssh_args_log": ssh_args_log,
            "scp_log": scp_log,
            "req_log": req_log,
        }

    def test_shell_syntax_help_and_verify_bins_only(self) -> None:
        syn = subprocess.run(["bash", "-n", str(RUN_DEVREZ_SH)], capture_output=True, text=True)
        self.assertEqual(syn.returncode, 0, syn.stderr)

        hlp = subprocess.run(["bash", str(RUN_DEVREZ_SH), "--help"], capture_output=True, text=True, check=True)
        for flag in ("--restage", "--strict-silicon", "--verify-bins-only", "--dual-check", "--full-4stage"):
            self.assertIn(flag, hlp.stdout)

        with tempfile.TemporaryDirectory(prefix="sun_verify_dry_") as td:
            tdir = pathlib.Path(td)
            for arch, mach in (("x86_64", 0x3E), ("aarch64", 0xB7)):
                bdir = tdir / arch / "bin"
                bdir.mkdir(parents=True)
                bp = bdir / "remote_sundance_runner"
                bp.write_bytes(make_elf64_bytes(mach, with_pt_interp=False))
                bp.chmod(0o755)
                ok = subprocess.run(
                    ["bash", str(RUN_DEVREZ_SH), "--verify-bins-only", arch, str(bdir)],
                    capture_output=True, text=True, check=True,
                )
                self.assertIn("0 PT_INTERP", ok.stdout)

            dyn = tdir / "dyn_x64/bin"
            dyn.mkdir(parents=True)
            dp = dyn / "dyn_bin"
            dp.write_bytes(make_elf64_bytes(0x3E, with_pt_interp=True))
            dp.chmod(0o755)
            bad_dyn = subprocess.run(
                ["bash", str(RUN_DEVREZ_SH), "--verify-bins-only", "x86_64", str(dyn)],
                capture_output=True, text=True,
            )
            self.assertNotEqual(bad_dyn.returncode, 0)
            self.assertIn("PT_INTERP", bad_dyn.stderr)

            bad_arch = subprocess.run(
                ["bash", str(RUN_DEVREZ_SH), "--verify-bins-only", "aarch64", str(tdir / "x86_64/bin")],
                capture_output=True, text=True,
            )
            self.assertNotEqual(bad_arch.returncode, 0)

    def test_gap1_control_master_pick_sock_gzip_stream_and_work_rc(self) -> None:
        txt = RUN_DEVREZ_SH.read_text(encoding="utf-8")
        for token in (
            "pick_live_ssh_sock",
            "ControlMaster=auto",
            "ServerAliveInterval=30",
            "ServerAliveCountMax=10",
            "ControlPersist=2h",
            "WORK_RC=0",
            "gzip -1 -c",
        ):
            self.assertIn(token, txt)

        with tempfile.TemporaryDirectory(prefix="sun_gap1_") as td:
            tdir = pathlib.Path(td)
            agent_dir = tdir / ".ssh/agent"
            agent_dir.mkdir(parents=True)
            live_sock = agent_dir / "s.live"
            sock = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
            sock.bind(str(live_sock))
            try:
                bundle = tdir / "bundle"
                self._make_bundle(bundle / "x86_64", "x86_64")
                self._make_bundle(bundle / "aarch64", "aarch64")

                payload = (
                    b'{"schema":"sundance_bench_v1","verdict":"unsat","check_rc":1}\n'
                    b'{"schema":"sundance_bench_v1","verdict":"sat","check_rc":0}\n'
                )

                # (a) Dual-arch single-session gzip stream: zero scp results download, ControlMaster exited before release.
                mocks = self._setup_mock_devrez(
                    tdir / "m_ok", gzip_payload=payload, remote_work_rc=0, live_sock_path=live_sock,
                )
                env = dict(
                    os.environ,
                    HOME=str(tdir),
                    PATH=f"{mocks['mock_bin']}:{os.environ.get('PATH', '')}",
                    SSH_AUTH_SOCK="/tmp/nonexistent_stale_sock",
                    SUNDANCE_DEVREZ_RES_BIN=str(mocks["res_par"]),
                    SUNDANCE_DEVREZ_NE_BIN=str(mocks["ne_cli"]),
                )
                out_ok = tdir / "out_ok"
                run_ok = subprocess.run(
                    ["bash", str(RUN_DEVREZ_SH), "--dual-arch", "--tier", "dev",
                     "--bundle-dir", str(bundle), "--out-dir", str(out_ok)],
                    env=env, capture_output=True, text=True, check=True,
                )
                self.assertIn("POST_AUDIT: []", run_ok.stdout)
                self.assertFalse(mocks["lease_state"].exists())

                for arch in ("x86_64", "aarch64"):
                    res_p = out_ok / arch / "results.jsonl"
                    self.assertEqual(res_p.read_bytes(), payload)
                    self.assertFalse((out_ok / arch / "results.jsonl.gz").exists())
                    self.assertIn("MOCK_REMOTE_STDERR_LINE", (out_ok / arch / "bench_stdout.log").read_text())

                ssh_args = mocks["ssh_args_log"].read_text(encoding="utf-8")
                self.assertIn("ControlMaster=auto", ssh_args)
                self.assertIn("ControlPersist=2h", ssh_args)
                self.assertIn("ServerAliveInterval=30", ssh_args)
                self.assertIn("ServerAliveCountMax=10", ssh_args)
                self.assertIn("/tmp/devrez_sun_cm_x86_64_", ssh_args)
                self.assertIn("/tmp/devrez_sun_cm_aarch64_", ssh_args)
                scp_lines = mocks["scp_log"].read_text(encoding="utf-8") if mocks["scp_log"].exists() else ""
                self.assertNotIn(":/export/", scp_lines)

                events = mocks["events_log"].read_text(encoding="utf-8").splitlines()
                cm_idxs = [i for i, ln in enumerate(events) if ln.startswith("CM_EXIT:")]
                rel_idxs = [i for i, ln in enumerate(events) if ln.startswith("RELEASE:")]
                self.assertEqual(len(cm_idxs), 2)
                self.assertEqual(len(rel_idxs), 2)
                for ci, ri in zip(cm_idxs, rel_idxs):
                    self.assertLess(ci, ri, f"ControlMaster must close before lease release: {events}")

                # (b) Remote runner exits WORK_RC=1 (e.g., integrity failure): results.jsonl STILL saved before exit 1!
                mocks_err = self._setup_mock_devrez(
                    tdir / "m_err", gzip_payload=payload, remote_work_rc=1, live_sock_path=live_sock,
                )
                env_err = dict(env, PATH=f"{mocks_err['mock_bin']}:{os.environ.get('PATH', '')}",
                               SUNDANCE_DEVREZ_RES_BIN=str(mocks_err["res_par"]),
                               SUNDANCE_DEVREZ_NE_BIN=str(mocks_err["ne_cli"]))
                out_err = tdir / "out_err"
                run_err = subprocess.run(
                    ["bash", str(RUN_DEVREZ_SH), "--arch", "x86_64", "--tier", "dev",
                     "--bundle-dir", str(bundle / "x86_64"), "--out-dir", str(out_err)],
                    env=env_err, capture_output=True, text=True,
                )
                self.assertEqual(run_err.returncode, 1)
                self.assertEqual((out_err / "x86_64/results.jsonl").read_bytes(), payload)
                self.assertIn("MOCK_REMOTE_STDERR_LINE", (out_err / "x86_64/bench_stdout.log").read_text())
                self.assertIn("POST_AUDIT: []", run_err.stdout)
                self.assertFalse(mocks_err["lease_state"].exists())

                # (c) Empty gzip stream falls back to scp cleanly.
                mocks_fb = self._setup_mock_devrez(
                    tdir / "m_fb", gzip_payload=None, remote_work_rc=0, live_sock_path=live_sock,
                )
                env_fb = dict(env, PATH=f"{mocks_fb['mock_bin']}:{os.environ.get('PATH', '')}",
                              SUNDANCE_DEVREZ_RES_BIN=str(mocks_fb["res_par"]),
                              SUNDANCE_DEVREZ_NE_BIN=str(mocks_fb["ne_cli"]))
                out_fb = tdir / "out_fb"
                subprocess.run(
                    ["bash", str(RUN_DEVREZ_SH), "--arch", "x86_64", "--tier", "dev",
                     "--bundle-dir", str(bundle / "x86_64"), "--out-dir", str(out_fb)],
                    env=env_fb, capture_output=True, text=True, check=True,
                )
                self.assertIn("results.jsonl", mocks_fb["scp_log"].read_text(encoding="utf-8"))
                self.assertTrue((out_fb / "x86_64/results.jsonl").is_file())

                # (d) Corrupt gzip stream removes bad stream and falls back cleanly to scp.
                mocks_cor = self._setup_mock_devrez(
                    tdir / "m_cor", corrupt_gz=True, remote_work_rc=0, live_sock_path=live_sock,
                )
                env_cor = dict(env, PATH=f"{mocks_cor['mock_bin']}:{os.environ.get('PATH', '')}",
                               SUNDANCE_DEVREZ_RES_BIN=str(mocks_cor["res_par"]),
                               SUNDANCE_DEVREZ_NE_BIN=str(mocks_cor["ne_cli"]))
                out_cor = tdir / "out_cor"
                run_cor = subprocess.run(
                    ["bash", str(RUN_DEVREZ_SH), "--arch", "x86_64", "--tier", "dev",
                     "--bundle-dir", str(bundle / "x86_64"), "--out-dir", str(out_cor)],
                    env=env_cor, capture_output=True, text=True, check=True,
                )
                self.assertIn("gzip -dc failed", run_cor.stderr)
                self.assertIn("results.jsonl", mocks_cor["scp_log"].read_text(encoding="utf-8"))
                self.assertFalse((out_cor / "x86_64/results.jsonl.gz").exists())
                self.assertTrue((out_cor / "x86_64/results.jsonl").is_file())
            finally:
                sock.close()

    def test_gap2_stale_default_stage_guard_and_restage(self) -> None:
        head_sha = current_git_short_sha()
        with tempfile.TemporaryDirectory(prefix="sun_gap2_") as td:
            tdir = pathlib.Path(td)
            stage_prefix = tdir / "sundance_stage"
            default_x64 = pathlib.Path(f"{stage_prefix}_x64")
            stage_calls = tdir / "stage_calls.log"
            mock_stage = tdir / "mock_stage.py"
            mock_stage.write_text(
                f"""import argparse, json, pathlib, shutil, sys
ap = argparse.ArgumentParser()
ap.add_argument("--arch", required=True)
ap.add_argument("--tier", required=True)
ap.add_argument("--out-dir", type=pathlib.Path, required=True)
ap.add_argument("--external-dir", default="")
args = ap.parse_args()
with open({str(stage_calls)!r}, "a", encoding="utf-8") as f:
    f.write(f"{{args.arch}}:{{args.tier}}:{{args.out_dir}}\\n")
bdir = args.out_dir
(bdir / "bin").mkdir(parents=True, exist_ok=True)
shutil.copy2({str(self._static_runner_x64)!r}, bdir / "bin/remote_sundance_runner")
(bdir / "instances.tsv").write_text("#id\\ttheory\\tkind\\trel\\tsha\\texp\\tcert\\n", encoding="utf-8")
(bdir / "lanes.tsv").write_text("sun_c0\\tsundance_4stage\\tbin/remote_sundance_runner\\t-\\t-\\n", encoding="utf-8")
(bdir / "manifest.json").write_text(json.dumps({{
    "schema": "sundance_stage_v1",
    "arch": args.arch,
    "git_rev": {head_sha!r},
    "tier": args.tier,
    "checker": "checkcore",
}}) + "\\n", encoding="utf-8")
""",
                encoding="utf-8",
            )

            env = dict(
                os.environ,
                SUNDANCE_DEVREZ_STAGE_PREFIX=str(stage_prefix),
                SUNDANCE_DEVREZ_STAGE_SCRIPT=str(mock_stage),
                LEANQBE_SUNDANCE_REF_SOLVERS=str(tdir / "no_ref_solvers"),
            )

            # 1) Seed Dec-8 stale cached dir (`git_rev=57bf83cf8` != HEAD) + stale marker file -> auto-restage!
            self._make_bundle(default_x64, "x86_64", git_rev="57bf83cf8", tier="dev")
            stale_marker = default_x64 / "bin/stale_dec8_marker"
            stale_marker.write_bytes(make_elf64_bytes(0x3E))
            stale_marker.chmod(0o755)
            subprocess.run(
                ["bash", str(RUN_DEVREZ_SH), "--tier", "dev", "--arch", "x86_64",
                 "--local-only", "--shm-min-mb", "0", "--out-dir", str(tdir / "out1")],
                env=env, capture_output=True, text=True, check=True,
            )
            self.assertEqual(len(stage_calls.read_text().splitlines()), 1)
            self.assertFalse(stale_marker.exists(), "stale cached dir must be wiped before restaging")
            self.assertEqual(json.loads((default_x64 / "manifest.json").read_text())["git_rev"], head_sha)

            # 2) Fresh HEAD cached dir -> reused WITHOUT restaging.
            subprocess.run(
                ["bash", str(RUN_DEVREZ_SH), "--tier", "dev", "--arch", "x86_64",
                 "--local-only", "--shm-min-mb", "0", "--out-dir", str(tdir / "out2")],
                env=env, capture_output=True, text=True, check=True,
            )
            self.assertEqual(len(stage_calls.read_text().splitlines()), 1)

            # 3) Fresh HEAD cached dir + --restage -> forced clean restage.
            marker2 = default_x64 / "bin/should_be_wiped"
            marker2.write_bytes(make_elf64_bytes(0x3E))
            marker2.chmod(0o755)
            subprocess.run(
                ["bash", str(RUN_DEVREZ_SH), "--tier", "dev", "--arch", "x86_64",
                 "--restage", "--local-only", "--shm-min-mb", "0", "--out-dir", str(tdir / "out3")],
                env=env, capture_output=True, text=True, check=True,
            )
            self.assertEqual(len(stage_calls.read_text().splitlines()), 2)
            self.assertFalse(marker2.exists())

            # 4) Tier mismatch (`smoke` requested when `dev` cached) -> auto-restage.
            subprocess.run(
                ["bash", str(RUN_DEVREZ_SH), "--tier", "smoke", "--arch", "x86_64",
                 "--local-only", "--shm-min-mb", "0", "--out-dir", str(tdir / "out4")],
                env=env, capture_output=True, text=True, check=True,
            )
            self.assertEqual(len(stage_calls.read_text().splitlines()), 3)

            # 4b) Missing lane binary referenced in cached lanes.tsv -> auto-restage.
            with (default_x64 / "lanes.tsv").open("a", encoding="utf-8") as lf:
                lf.write("broken_lane\texternal_smt2\tbin/does_not_exist\t-\t-\n")
            subprocess.run(
                ["bash", str(RUN_DEVREZ_SH), "--tier", "smoke", "--arch", "x86_64",
                 "--local-only", "--shm-min-mb", "0", "--out-dir", str(tdir / "out4b")],
                env=env, capture_output=True, text=True, check=True,
            )
            self.assertEqual(len(stage_calls.read_text().splitlines()), 4)

            # 5) Explicit missing --bundle-dir without --restage fails loudly instead of falling back to /tmp/sundance_stage_*.
            bad_bundle = subprocess.run(
                ["bash", str(RUN_DEVREZ_SH), "--tier", "dev", "--arch", "x86_64",
                 "--bundle-dir", str(tdir / "missing_bundle"), "--local-only",
                 "--shm-min-mb", "0", "--out-dir", str(tdir / "out5")],
                env=env, capture_output=True, text=True,
            )
            self.assertEqual(bad_bundle.returncode, 2)
            self.assertEqual(len(stage_calls.read_text().splitlines()), 4)

    def test_gap3_strict_silicon_pinning(self) -> None:
        payload = b'{"schema":"sundance_bench_v1","verdict":"unsat","check_rc":1}\n'
        with tempfile.TemporaryDirectory(prefix="sun_gap3_") as td:
            tdir = pathlib.Path(td)
            bundle = tdir / "bundle"
            self._make_bundle(bundle / "x86_64", "x86_64")
            self._make_bundle(bundle / "aarch64", "aarch64")

            # (a) x86_64 --strict-silicon refuses fallback when astoria/turin has no capacity.
            m_nofallback = self._setup_mock_devrez(
                tdir / "nofallback", gzip_payload=payload, reject_families={"turin"},
            )
            env_nf = dict(
                os.environ,
                PATH=f"{m_nofallback['mock_bin']}:{os.environ.get('PATH', '')}",
                SSH_AUTH_SOCK="/tmp/mock_sock",
                SUNDANCE_DEVREZ_RES_BIN=str(m_nofallback["res_par"]),
                SUNDANCE_DEVREZ_NE_BIN=str(m_nofallback["ne_cli"]),
            )
            nf_run = subprocess.run(
                ["bash", str(RUN_DEVREZ_SH), "--arch", "x86_64", "--tier", "dev",
                 "--strict-silicon", "--bundle-dir", str(bundle / "x86_64"),
                 "--out-dir", str(tdir / "out_nf")],
                env=env_nf, capture_output=True, text=True,
            )
            self.assertNotEqual(nf_run.returncode, 0)
            self.assertEqual(m_nofallback["req_log"].read_text().splitlines(), ["astoria:turin"])
            self.assertFalse(m_nofallback["lease_state"].exists())

            # (b) x86_64 without --strict-silicon falls back to astoria:genoa cleanly.
            m_fb = self._setup_mock_devrez(
                tdir / "fallback_ok",
                gzip_payload=payload,
                reject_families={"turin"},
                lscpu_by_arch={
                    "x86_64": "Linux astoria88 x86_64\\nArchitecture: x86_64\\nCPU family: 260\\nModel name: AMD EPYC 9654\\n",
                    "aarch64": "Linux athena77-n1 aarch64\\nArchitecture: aarch64\\nModel name: Neoverse-V2\\n",
                },
            )
            env_fb = dict(env_nf, PATH=f"{m_fb['mock_bin']}:{os.environ.get('PATH', '')}",
                          SUNDANCE_DEVREZ_RES_BIN=str(m_fb["res_par"]),
                          SUNDANCE_DEVREZ_NE_BIN=str(m_fb["ne_cli"]))
            fb_run = subprocess.run(
                ["bash", str(RUN_DEVREZ_SH), "--arch", "x86_64", "--tier", "dev",
                 "--bundle-dir", str(bundle / "x86_64"), "--out-dir", str(tdir / "out_fb")],
                env=env_fb, capture_output=True, text=True, check=True,
            )
            self.assertEqual(m_fb["req_log"].read_text().splitlines(), ["astoria:turin", "astoria:genoa"])
            self.assertIn("POST_AUDIT: []", fb_run.stdout)

            # (c) --strict-silicon rejects wrong x86_64 CPU (Genoa family 25) with rc=6 and releases lease.
            m_bad_x64 = self._setup_mock_devrez(
                tdir / "bad_x64",
                gzip_payload=payload,
                lscpu_by_arch={
                    "x86_64": "Linux astoria88 x86_64\\nArchitecture: x86_64\\nCPU family: 260\\nModel name: AMD EPYC 9654\\n",
                    "aarch64": "Linux athena77-n1 aarch64\\nArchitecture: aarch64\\nModel name: Neoverse-V2\\n",
                },
            )
            env_bx64 = dict(env_nf, PATH=f"{m_bad_x64['mock_bin']}:{os.environ.get('PATH', '')}",
                            SUNDANCE_DEVREZ_RES_BIN=str(m_bad_x64["res_par"]),
                            SUNDANCE_DEVREZ_NE_BIN=str(m_bad_x64["ne_cli"]))
            bx64_run = subprocess.run(
                ["bash", str(RUN_DEVREZ_SH), "--arch", "x86_64", "--tier", "dev",
                 "--strict-silicon", "--bundle-dir", str(bundle / "x86_64"),
                 "--out-dir", str(tdir / "out_bx64")],
                env=env_bx64, capture_output=True, text=True,
            )
            self.assertEqual(bx64_run.returncode, 6)
            self.assertIn("AMD EPYC 9B45 / Zen 5", bx64_run.stderr)
            self.assertIn("POST_AUDIT: []", bx64_run.stdout)
            self.assertFalse(m_bad_x64["lease_state"].exists())

            # (d) --strict-silicon rejects wrong aarch64 CPU (Neoverse-N1 64c) with rc=6 and releases lease.
            m_bad_arm = self._setup_mock_devrez(
                tdir / "bad_arm",
                gzip_payload=payload,
                lscpu_by_arch={
                    "x86_64": "Linux astoria88 x86_64\\nArchitecture: x86_64\\nCPU family: 26\\nModel name: AMD EPYC 9B45\\n",
                    "aarch64": "Linux athena77-n1 aarch64\\nArchitecture: aarch64\\nModel name: Neoverse-N1\\nCPU(s): 64\\n",
                },
            )
            env_barm = dict(env_nf, PATH=f"{m_bad_arm['mock_bin']}:{os.environ.get('PATH', '')}",
                            SUNDANCE_DEVREZ_RES_BIN=str(m_bad_arm["res_par"]),
                            SUNDANCE_DEVREZ_NE_BIN=str(m_bad_arm["ne_cli"]))
            barm_run = subprocess.run(
                ["bash", str(RUN_DEVREZ_SH), "--arch", "aarch64", "--tier", "dev",
                 "--strict-silicon", "--bundle-dir", str(bundle / "aarch64"),
                 "--out-dir", str(tdir / "out_barm")],
                env=env_barm, capture_output=True, text=True,
            )
            self.assertEqual(barm_run.returncode, 6)
            self.assertIn("Arm Neoverse-V2", barm_run.stderr)
            self.assertIn("POST_AUDIT: []", barm_run.stdout)
            self.assertFalse(m_bad_arm["lease_state"].exists())

            # (e) Dual-arch --strict-silicon succeeds on Zen 5 + Neoverse-V2 with zero fallback requests.
            m_strict_ok = self._setup_mock_devrez(tdir / "strict_ok", gzip_payload=payload)
            env_sok = dict(env_nf, PATH=f"{m_strict_ok['mock_bin']}:{os.environ.get('PATH', '')}",
                           SUNDANCE_DEVREZ_RES_BIN=str(m_strict_ok["res_par"]),
                           SUNDANCE_DEVREZ_NE_BIN=str(m_strict_ok["ne_cli"]))
            sok_run = subprocess.run(
                ["bash", str(RUN_DEVREZ_SH), "--dual-arch", "--tier", "dev",
                 "--strict-silicon", "--bundle-dir", str(bundle),
                 "--out-dir", str(tdir / "out_sok")],
                env=env_sok, capture_output=True, text=True, check=True,
            )
            self.assertEqual(m_strict_ok["req_log"].read_text().splitlines(), ["astoria:turin", "athena:maple"])
            self.assertIn("STRICT_SILICON_OK (x86_64)", sok_run.stdout)
            self.assertIn("STRICT_SILICON_OK (aarch64)", sok_run.stdout)
            self.assertFalse(m_strict_ok["lease_state"].exists())


if __name__ == "__main__":
    unittest.main()
