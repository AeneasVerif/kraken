"""Shared differential oracle + ELF64 link/execution verification helpers for M0."""

from __future__ import annotations

from dataclasses import dataclass
from pathlib import Path
import re
import subprocess
import tempfile

REPO_ROOT = Path(__file__).resolve().parents[2]

COMMON_C_HARNESSES: tuple[tuple[str, Path], ...] = (
    ("tracer", REPO_ROOT / "test" / "tracer_main.c"),
    ("ifelse", REPO_ROOT / "test" / "ifelse_main.c"),
    ("sumto", REPO_ROOT / "test" / "sumto_main.c"),
    ("evenodd", REPO_ROOT / "test" / "evenodd_main.c"),
    ("nested", REPO_ROOT / "test" / "nested_main.c"),
    ("swap", REPO_ROOT / "test" / "swap_main.c"),
    ("spill10", REPO_ROOT / "test" / "spill10_main.c"),
    ("callinc", REPO_ROOT / "test" / "callinc_main.c"),
    ("twice", REPO_ROOT / "test" / "twice_main.c"),
    ("sumcall", REPO_ROOT / "test" / "sumcall_main.c"),
    ("uf", REPO_ROOT / "test" / "uf_main.c"),
    ("lrat_trim", REPO_ROOT / "test" / "lrat_trim_main.c"),
    ("lrat_bytes", REPO_ROOT / "test" / "lrat_bytes_main.c"),
    ("chacha20", REPO_ROOT / "test" / "t_chacha" / "chacha_main.c"),
)


@dataclass(frozen=True)
class M0ArchConfig:
    arch_key: str  # "x64" | "arm64"
    tmp_prefix: str
    emit_lean: Path
    memory_max: str
    unit_stem: str
    objcopy_bin: str
    gas_bin: str
    llvm_triple: str
    gcc_bin: str
    ld_bin: str
    run_prefix: tuple[str, ...] = ()
    require_x_mapping: bool = False
    word_step: int = 1
    slice_bytes: int = 16
    extra_harnesses: tuple[tuple[str, Path], ...] = ()
    stage3_label: str = "native executions"


def run(cmd: list[str], *, cwd: Path | None = None, timeout: int = 120) -> str:
    res = subprocess.run(
        cmd, cwd=cwd, capture_output=True, text=True, check=False, timeout=timeout
    )
    if res.returncode != 0:
        raise RuntimeError(
            f"command failed ({res.returncode}): {' '.join(cmd)}\n"
            f"stdout:\n{res.stdout}\nstderr:\n{res.stderr}"
        )
    return res.stdout


def extract_text_and_relocs(
    obj_path: Path, tmp_bin: Path, *, objcopy_bin: str = "objcopy"
) -> tuple[bytes, str]:
    run([objcopy_bin, "-O", "binary", "--only-section=.text", str(obj_path), str(tmp_bin)])
    relocs = run(["readelf", "-rW", str(obj_path)])
    return tmp_bin.read_bytes(), relocs


def parse_relocs(
    readelf_r: str, *, full_sym: bool = True, sort_out: bool = True
) -> list[tuple[int, str, str]]:
    pat = (
        r"^\s*([0-9a-fA-F]+)\s+[0-9a-fA-F]+\s+(\S+)\s+[0-9a-fA-F]+\s+(\S+.*)$"
        if full_sym
        else r"^\s*([0-9a-fA-F]+)\s+[0-9a-fA-F]+\s+(\S+)\s+[0-9a-fA-F]+\s+(\S+)"
    )
    out = []
    for line in readelf_r.splitlines():
        m = re.match(pat, line)
        if m:
            sym = m.group(3).strip() if full_sym else m.group(3)
            out.append((int(m.group(1), 16), m.group(2), sym))
    return sorted(out) if sort_out else out


def verify_elf_symtab(obj_path: Path, *, require_x_mapping: bool = False) -> None:
    re_s = run(["readelf", "-sW", str(obj_path)])
    entries = []
    for line in re_s.splitlines():
        m = re.match(
            r"^\s*(\d+):\s+([0-9a-fA-F]+)\s+\d+\s+(\S+)\s+(\S+)\s+\S+\s+(\S+)\s*(.*)$",
            line,
        )
        if m:
            entries.append((int(m.group(1)), m.group(4), m.group(6).strip()))
    assert entries, f"empty symtab in {obj_path}"
    saw_global = False
    has_x = False
    for _, bind, name in entries:
        if bind == "GLOBAL":
            saw_global = True
        elif bind == "LOCAL" and saw_global:
            raise AssertionError(f"LOCAL symbol {name} after GLOBAL in {obj_path}")
        if name == "$x":
            has_x = True
    if require_x_mapping:
        assert has_x, f"missing $x mapping symbol in {obj_path}"


def check_text_eq(
    stem: str,
    oracle: str,
    lean_txt: bytes,
    ref_txt: bytes,
    *,
    word_step: int = 1,
    slice_bytes: int = 16,
) -> None:
    if lean_txt == ref_txt:
        return
    for i in range(0, min(len(lean_txt), len(ref_txt)), word_step):
        lw = lean_txt[i : i + slice_bytes].hex()
        rw = ref_txt[i : i + slice_bytes].hex()
        if lw != rw:
            raise AssertionError(
                f"{stem}: .text mismatch vs {oracle} at +0x{i:x}: lean={lw} {oracle}={rw} "
                f"(len lean={len(lean_txt)} {oracle}={len(ref_txt)})"
            )
    raise AssertionError(
        f"{stem}: .text length mismatch vs {oracle}: {len(lean_txt)} vs {len(ref_txt)}"
    )


def diff_one(
    stem: str,
    s_path: Path,
    lean_o: Path,
    out_dir: Path,
    cfg: M0ArchConfig,
    *,
    require_both: bool = True,
    check_llvm: bool = True,
) -> tuple[int, str]:
    lean_txt, lean_rel = extract_text_and_relocs(
        lean_o, out_dir / f"{stem}.lean.bin", objcopy_bin=cfg.objcopy_bin
    )
    verify_elf_symtab(lean_o, require_x_mapping=cfg.require_x_mapping)

    gas_o = out_dir / f"{stem}.gas.o"
    run([cfg.gas_bin, "-o", str(gas_o), str(s_path)])
    gas_txt, gas_rel = extract_text_and_relocs(
        gas_o, out_dir / f"{stem}.gas.bin", objcopy_bin=cfg.objcopy_bin
    )

    full_sym = cfg.arch_key == "x64"
    lean_rel_p = parse_relocs(lean_rel, full_sym=full_sym, sort_out=full_sym)
    gas_rel_p = parse_relocs(gas_rel, full_sym=full_sym, sort_out=full_sym)

    if not check_llvm:
        check_text_eq(
            stem, "GAS", lean_txt, gas_txt, word_step=cfg.word_step, slice_bytes=cfg.slice_bytes
        )
        if lean_rel_p != gas_rel_p:
            raise AssertionError(f"{stem}: reloc mismatch vs GAS:\nlean:\n{lean_rel}\ngas:\n{gas_rel}")
        return len(lean_txt), "GAS"

    llvm_o = out_dir / f"{stem}.llvm.o"
    run(["llvm-mc", f"-triple={cfg.llvm_triple}", "-filetype=obj", "-o", str(llvm_o), str(s_path)])
    llvm_txt, llvm_rel = extract_text_and_relocs(
        llvm_o, out_dir / f"{stem}.llvm.bin", objcopy_bin=cfg.objcopy_bin
    )
    llvm_rel_p = parse_relocs(llvm_rel, full_sym=full_sym, sort_out=full_sym)

    if require_both:
        check_text_eq(
            stem, "llvm-mc", lean_txt, llvm_txt, word_step=cfg.word_step, slice_bytes=cfg.slice_bytes
        )
        check_text_eq(
            stem, "GAS", lean_txt, gas_txt, word_step=cfg.word_step, slice_bytes=cfg.slice_bytes
        )
        if lean_rel_p != llvm_rel_p:
            raise AssertionError(f"{stem}: reloc mismatch vs llvm-mc")
        if lean_rel_p != gas_rel_p:
            raise AssertionError(
                f"{stem}: reloc mismatch vs GAS"
                + (f":\nlean:\n{lean_rel}\ngas:\n{gas_rel}" if cfg.arch_key == "arm64" else "")
            )
        return len(lean_txt), "both"

    eq_gas = (lean_txt == gas_txt) and (lean_rel_p == gas_rel_p)
    eq_llvm = (lean_txt == llvm_txt) and (lean_rel_p == llvm_rel_p)
    if not (eq_gas or eq_llvm):
        check_text_eq(
            stem, "GAS", lean_txt, gas_txt, word_step=cfg.word_step, slice_bytes=cfg.slice_bytes
        )
        raise AssertionError(f"{stem}: reloc mismatch vs GAS and llvm-mc")
    matched = "both" if (eq_gas and eq_llvm) else ("GAS" if eq_gas else "llvm-mc")
    return len(lean_txt), matched


def link_and_run_harnesses(out_dir: Path, tag: str, cfg: M0ArchConfig) -> int:
    harnesses = [*COMMON_C_HARNESSES, *cfg.extra_harnesses]
    if cfg.arch_key == "arm64":
        # Preserve original ordering (arm64 unionfind_main right after uf_main)
        idx = next(i for i, (n, _) in enumerate(harnesses) if n == "uf") + 1
        harnesses = [
            *COMMON_C_HARNESSES[:idx],
            *cfg.extra_harnesses,
            *COMMON_C_HARNESSES[idx:],
        ]
    ran = 0
    for name, main_c in harnesses:
        obj = out_dir / f"{name}_{tag}.lean.o"
        exe = out_dir / f"{name}_{tag}.exe"
        run([cfg.gcc_bin, "-O1", "-o", str(exe), str(main_c), str(obj)])
        run([*cfg.run_prefix, str(exe)], timeout=60)
        ran += 1

    bn_objs = [
        str(out_dir / f"{s}_{tag}.lean.o")
        for s in ("bignum_mul4x4", "bignum_add25519", "bignum_sub25519")
    ]
    bn_exe = out_dir / f"bignum_{tag}.exe"
    bn_main = REPO_ROOT / "test" / "t_bignum" / "bignum_main.c"
    run([cfg.gcc_bin, "-O1", "-o", str(bn_exe), str(bn_main), *bn_objs])
    run([*cfg.run_prefix, str(bn_exe)], timeout=60)
    ran += 1

    so_path = out_dir / f"m0_test_{tag}.so"
    run([
        cfg.ld_bin, "-shared", "-o", str(so_path),
        str(out_dir / f"sumto_{tag}.lean.o"),
        str(out_dir / f"chacha20_{tag}.lean.o"),
        *bn_objs,
    ])
    dyn = run(["readelf", "--dyn-syms", str(so_path)])
    for sym in ("sumto", "chacha20", "mul4x4", "addMod25519", "subMod25519"):
        assert sym in dyn, f"missing dynamic symbol {sym} in {so_path}"
    return ran


def run_m0_verification(cfg: M0ArchConfig) -> int:
    with tempfile.TemporaryDirectory(prefix=cfg.tmp_prefix) as td:
        out_dir = Path(td)
        cmd = [
            "timeout", "180",
            "systemd-run", "--user", "--scope", "--slice=leanqbe-builds.slice",
            "-p", f"MemoryMax={cfg.memory_max}", "-p", "MemorySwapMax=0", "-p", "OOMPolicy=kill",
            "env", "LEAN_NUM_THREADS=2",
            "lake", "env", "lean", "--run", str(cfg.emit_lean), str(out_dir),
        ]
        emit_out = run(cmd, cwd=REPO_ROOT, timeout=200)
        print(emit_out.strip())

        unit_bytes, _ = diff_one(
            cfg.unit_stem,
            out_dir / f"{cfg.unit_stem}.s",
            out_dir / f"{cfg.unit_stem}.lean.o",
            out_dir,
            cfg,
            require_both=True,
            check_llvm=True,
        )
        if cfg.arch_key == "x64":
            print(
                f"Stage 1 PASS: {cfg.unit_stem} ({unit_bytes} B .text) "
                "100% byte-for-byte identical vs llvm-mc 21.1.8 and GAS 2.47"
            )
        else:
            print(
                f"Stage 1 PASS: {cfg.unit_stem} ({unit_bytes} B .text) "
                "100% byte-for-byte identical vs GAS 2.47 and llvm-mc 21.1.8"
            )

        s_files = sorted(p for p in out_dir.glob("*_noalign.s"))
        suite_names = [p.name[:-len("_noalign.s")] for p in s_files]
        total_suite_bytes = 0
        counts = {"both": 0, "GAS": 0, "llvm-mc": 0}
        llvm_suites = 0
        for name in suite_names:
            for tag in ("noalign", "align"):
                stem = f"{name}_{tag}"
                if cfg.arch_key == "x64":
                    nbytes, matched = diff_one(
                        stem,
                        out_dir / f"{stem}.s",
                        out_dir / f"{stem}.lean.o",
                        out_dir,
                        cfg,
                        require_both=(tag == "noalign"),
                        check_llvm=True,
                    )
                    counts[matched] += 1
                else:
                    s_txt = (out_dir / f"{stem}.s").read_text()
                    no_lit = "=" not in s_txt
                    if no_lit:
                        llvm_suites += 1
                    nbytes, _ = diff_one(
                        stem,
                        out_dir / f"{stem}.s",
                        out_dir / f"{stem}.lean.o",
                        out_dir,
                        cfg,
                        require_both=True,
                        check_llvm=no_lit,
                    )
                total_suite_bytes += nbytes

        if cfg.arch_key == "x64":
            print(
                f"Stage 2 PASS: {len(suite_names)} suites x 2 modes ({total_suite_bytes} B .text) "
                f"100% byte-for-byte identical (both={counts['both']}, GAS={counts['GAS']}, llvm-mc={counts['llvm-mc']})"
            )
        else:
            print(
                f"Stage 2 PASS: {len(suite_names)} suites x 2 modes ({total_suite_bytes} B .text) "
                f"100% byte-for-byte identical vs GAS 2.47 (+ {llvm_suites} suite-modes vs llvm-mc 21.1.8)"
            )

        ran_no = link_and_run_harnesses(out_dir, "noalign", cfg)
        ran_al = link_and_run_harnesses(out_dir, "align", cfg)
        print(f"Stage 3 PASS: {ran_no + ran_al} {cfg.stage3_label} + ld -shared clean")
    return 0
