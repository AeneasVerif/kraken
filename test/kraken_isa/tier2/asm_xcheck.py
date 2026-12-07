#!/usr/bin/env python3
"""Tier-2 Kraken ISA validation: GAS vs llvm-mc bytes & disassembler->Kraken equivalence."""

from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import random
import re
import shutil
import subprocess
import sys
import tempfile

REPO_ROOT = Path(__file__).resolve().parents[3]
PREBUILT_ROOT = Path(os.environ.get("KISA_BIN_ROOT") or REPO_ROOT).resolve()
ALLOWLIST_PATH = Path(__file__).resolve().with_name("allow_x64.txt")

X64_REGS = [
    "rax", "rbx", "rcx", "rdx", "rsi", "rdi", "rbp",
    "r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15",
]
X64_ALIAS = {
    "rax": "[re]?a[xl]", "rbx": "[re]?b[xl]", "rcx": "[re]?c[xl]", "rdx": "[re]?d[xl]",
    "rsi": "[re]?sil?", "rdi": "[re]?dil?", "rbp": "[re]?bpl?",
}
ARM_REGS = [f"x{i}" for i in range(31)]
BOUNDARY_64 = [
    0, 1, 2, 0x7f, 0x80, 0xff, 0x7fff, 0x8000, 0xffff,
    0x7fffffff, 0x80000000, 0xffffffff, 0xdeadbeef00000005,
    0x7fffffffffffffff, 0x8000000000000000, 0xffffffffffffffff,
]
X64_STACK_BASE = 0x7ffecafee200 - 0x180
ARM_STACK_BASE = 0xcafe200 - 0x180


LLVM_CROSSTOOL_BIN = Path(
    "/google/src/head/depot/google3/third_party/crosstool/v18/stable/installs/llvm/bin"
)


def _find_tool(names: list[str]) -> str | None:
    for name in names:
        hit = shutil.which(name)
        if hit:
            return hit
        cand = LLVM_CROSSTOOL_BIN / name
        if cand.is_file() and os.access(cand, os.X_OK):
            return str(cand)
    return None


def resolve_bins() -> tuple[Path, Path]:
    """Return (bin_dir, runner_cwd) containing pre-built leanqbe/krakenrunner binaries."""
    local_bin = REPO_ROOT / ".lake" / "build" / "bin"
    req = ("leanqbe", "leanqbe-arm64", "krakenrunner_x64", "krakenrunner_aarch64")
    if all((local_bin / b).is_file() for b in req):
        return local_bin, REPO_ROOT
    pre_bin = PREBUILT_ROOT / ".lake" / "build" / "bin"
    if all((pre_bin / b).is_file() for b in req):
        return pre_bin, PREBUILT_ROOT
    raise FileNotFoundError(f"missing required binaries {req} in {local_bin} or {pre_bin}")


def load_allowlist(path: Path) -> dict[str, dict[str, str]]:
    """Parse allow_x64.txt into {category: {pattern: reason}}."""
    allow: dict[str, dict[str, str]] = {"RAW_ALIGN_DIFF": {}, "STRIP_DIFF": {}, "PARSER_GAP": {}}
    if not path.is_file():
        return allow
    for raw in path.read_text(encoding="utf-8").splitlines():
        s = raw.strip()
        if not s or s.startswith("#"):
            continue
        cat, pat, reason = (part.strip() for part in s.split("|", 2))
        allow.setdefault(cat, {})[pat] = reason
    return allow


def run_cmd(cmd: list[str], *, cwd: Path | None = None, inp: str | None = None) -> str:
    """Run subprocess with timeout and return stdout."""
    res = subprocess.run(
        cmd, cwd=cwd, input=inp, capture_output=True, text=True, check=True, timeout=120
    )
    return res.stdout


def assemble_text_bytes(
    asm_text: str, stem: Path, as_cmd: list[str], llvm_cmd: list[str], objcopy_cmd: list[str]
) -> tuple[bytes, bytes]:
    """Assemble asm_text with GAS and llvm-mc and return (.text_gas, .text_llvm)."""
    s_path = stem.with_suffix(".S")
    g_obj, l_obj = stem.with_suffix(".gas.o"), stem.with_suffix(".llvm.o")
    g_bin, l_bin = stem.with_suffix(".gas.bin"), stem.with_suffix(".llvm.bin")
    s_path.write_text(asm_text, encoding="utf-8")
    run_cmd([*as_cmd, "-o", str(g_obj), str(s_path)])
    run_cmd([*llvm_cmd, "-o", str(l_obj), str(s_path)])
    run_cmd([*objcopy_cmd, "-O", "binary", "--only-section=.text", str(g_obj), str(g_bin)])
    run_cmd([*objcopy_cmd, "-O", "binary", "--only-section=.text", str(l_obj), str(l_bin)])
    return g_bin.read_bytes(), l_bin.read_bytes()


def _asm_cmds_for(arch: str) -> tuple[list[str] | None, list[str] | None, list[str] | None]:
    llvm_mc = _find_tool(["llvm-mc"])
    clang = _find_tool(["clang"])
    llvm_oc = _find_tool(["llvm-objcopy", "objcopy"])
    if arch == "x64":
        as_cmd = [_find_tool(["as"]), "--64"] if _find_tool(["as"]) else None
        llvm_cmd = (
            [llvm_mc, "-triple=x86_64", "-filetype=obj"]
            if llvm_mc
            else ([clang, "--target=x86_64-linux-gnu", "-c", "-x", "assembler"] if clang else None)
        )
        oc_cmd = [_find_tool(["objcopy"])] if _find_tool(["objcopy"]) else ([llvm_oc] if llvm_oc else None)
        return as_cmd, llvm_cmd, oc_cmd
    as_bin = _find_tool(["aarch64-linux-gnu-as", "aarch64-none-elf-as"])
    as_cmd = [as_bin] if as_bin else None
    llvm_cmd = (
        [llvm_mc, "-triple=aarch64", "-filetype=obj"]
        if llvm_mc
        else ([clang, "--target=aarch64-linux-gnu", "-c", "-x", "assembler"] if clang else None)
    )
    oc_bin = _find_tool(["aarch64-linux-gnu-objcopy", "llvm-objcopy"])
    oc_cmd = [oc_bin] if oc_bin else None
    return as_cmd, llvm_cmd, oc_cmd


def check_dual_assembler(
    arch: str, tool: Path, progs: list[str], out_dir: Path, allow: dict[str, dict[str, str]]
) -> dict[str, object]:
    """Compare GAS vs LLVM .text bytes on raw and .p2align-stripped emitted programs."""
    as_cmd, llvm_cmd, oc_cmd = _asm_cmds_for(arch)
    prog_texts: dict[str, str] = {prog: run_cmd([str(tool), prog]) for prog in progs}
    if as_cmd is None or llvm_cmd is None or oc_cmd is None:
        return {
            "progs": len(progs),
            "raw_identical": 0,
            "raw_allowlisted": [],
            "raw_unexpected": [],
            "stripped_identical": 0,
            "stripped_diffs": [],
            "texts": prog_texts,
            "skipped": True,
        }
    raw_diffs, strip_diffs, raw_allow = [], [], []
    for prog in progs:
        asm = prog_texts[prog]
        g_raw, l_raw = assemble_text_bytes(
            asm, out_dir / f"{arch}_{prog}_raw", as_cmd, llvm_cmd, oc_cmd
        )
        if g_raw != l_raw:
            entry = (prog, len(g_raw), len(l_raw))
            if arch == "x64" and prog in allow["RAW_ALIGN_DIFF"]:
                raw_allow.append((*entry, allow["RAW_ALIGN_DIFF"][prog]))
            else:
                raw_diffs.append(entry)
        stripped = "\n".join(
            ln for ln in asm.splitlines() if not ln.strip().startswith(".p2align")
        ) + "\n"
        g_str, l_str = assemble_text_bytes(
            stripped, out_dir / f"{arch}_{prog}_strip", as_cmd, llvm_cmd, oc_cmd
        )
        if g_str != l_str:
            if not (arch == "x64" and prog in allow["STRIP_DIFF"]):
                strip_diffs.append((prog, len(g_str), len(l_str)))
    return {
        "progs": len(progs),
        "raw_identical": len(progs) - len(raw_diffs) - len(raw_allow),
        "raw_allowlisted": raw_allow,
        "raw_unexpected": raw_diffs,
        "stripped_identical": len(progs) - len(strip_diffs),
        "stripped_diffs": strip_diffs,
        "texts": prog_texts,
        "skipped": False,
    }


def extract_nonbranch_lines(arch: str, texts: dict[str, str]) -> list[str]:
    """Deduplicate emitted non-branch instruction lines across all programs."""
    seen: set[str] = set()
    lines: list[str] = []
    for asm in texts.values():
        for raw in asm.splitlines():
            st = raw.strip()
            if not st or st.startswith(".") or st.endswith(":"):
                continue
            mn = st.split()[0]
            if arch == "x64":
                if mn in ("jmp", "call", "ret", "retq") or mn.startswith("j"):
                    continue
            elif (
                mn in ("b", "bl", "blr", "br", "ret", "cbz", "cbnz", "tbz", "tbnz")
                or mn.startswith("b.")
            ):
                continue
            if st not in seen:
                seen.add(st)
                lines.append(st)
    return lines


def parse_objdump_insns(txt: str) -> list[str]:
    """Extract normalized disassembled instruction strings from --no-show-raw-insn output."""
    insns: list[str] = []
    for ln in txt.splitlines():
        m = re.match(r"^\s*[0-9a-fA-F]+:\s+(.+)$", ln)
        if not m:
            continue
        ins = m.group(1).strip()
        if not ins or re.fullmatch(r"[0-9a-fA-F]{2}(?:\s+[0-9a-fA-F]{2})*", ins):
            continue
        ins = re.sub(r"\s*//.*$", "", ins).strip()
        ins = re.sub(r"\s+#\s+.*$", "", ins).strip()
        ins = re.sub(r"\s+", " ", ins)
        insns.append(ins)
    return insns


def check_canary(arch: str, runner: Path, cwd: Path) -> None:
    """Assert krakenrunner --batch works from cwd before dispatching full batches."""
    if arch == "x64":
        seq, reg, val = ["movq $5, %rax"], "rax", 5
    else:
        seq, reg, val = ["movz x1, #5, lsl #0"], "x1", 5
    out = json.loads(run_cmd([str(runner), "--batch"], cwd=cwd, inp=json.dumps(seq)))
    assert len(out) == 1 and out[0]["ok"] and out[0]["state"]["regs"][reg] == val, (
        f"canary failed for {arch}: {out}"
    )


def run_kraken_batch(runner: Path, cwd: Path, seqs: list[str]) -> list[dict]:
    """Run sequences through krakenrunner --batch in parallel 100-item chunks."""
    if not seqs:
        return []
    chunks = [seqs[i : i + 100] for i in range(0, len(seqs), 100)]
    with ThreadPoolExecutor(8) as ex:
        results = ex.map(
            lambda c: json.loads(run_cmd([str(runner), "--batch"], cwd=cwd, inp=json.dumps(c))),
            chunks,
        )
        return [item for sub in results for item in sub]


def x64_used_regs(line: str) -> set[str]:
    return {
        r for r in X64_REGS
        if re.search("%" + X64_ALIAS.get(r, r + "[dwb]?") + r"\b", line)
    }


def arm_used_regs(line: str) -> set[str]:
    return {r for r in ARM_REGS if re.search(r"\b[xw]" + r[1:] + r"\b", line)}


def make_prelude(arch: str, line: str, vec_idx: int, rng: random.Random) -> list[str]:
    """Build register+flag prelude for one test vector without clobbering operand regs."""
    if arch == "x64":
        used = x64_used_regs(line)
        in_mem = " ".join(re.findall(r"\([^)]*\)", line))
        pre = ["subq $0x180, %rsp", "movabsq $5, %r14", "movabsq $3, %r15"]
        flag_insns = [
            "cmpq %r15, %r14", "cmpq %r14, %r15", "cmpq %r14, %r14", "addq %r15, %r14"
        ]
        pre.append(flag_insns[vec_idx % 4])
        for r in X64_REGS:
            pat = "%" + X64_ALIAS.get(r, r + "[dwb]?") + r"\b"
            if re.search(pat, in_mem):
                pre.append(f"movabsq ${X64_STACK_BASE}, %{r}")
            elif r in used:
                bval = BOUNDARY_64[(vec_idx * 3 + len(r)) % len(BOUNDARY_64)]
                v = bval if vec_idx < 2 else rng.getrandbits(64)
                if line.startswith(("div", "idiv")) and v == 0:
                    v = 3
                pre.append(f"movabsq ${v}, %{r}")
        m_sib = re.search(r"\(\s*%([a-z0-9]+)?\s*,\s*%([a-z0-9]+)", in_mem)
        if m_sib:
            for r in X64_REGS:
                if re.fullmatch(X64_ALIAS.get(r, r + "[dwb]?"), m_sib.group(2)):
                    pre.append(f"movabsq $2, %{r}")
        for xm in sorted(set(re.findall(r"%[xyz]mm(\d+)\b", line))):
            v0 = rng.getrandbits(64)
            tmp = next(r for r in reversed(X64_REGS) if r not in used)
            pre.extend([
                f"movabsq ${v0}, %{tmp}",
                f"movq %{tmp}, -16(%rsp)",
                f"movq %{tmp}, -8(%rsp)",
                f"vmovdqu32 -16(%rsp), %xmm{xm}",
            ])
        return pre

    used = arm_used_regs(line)
    in_mem = " ".join(re.findall(r"\[[^\]]*\]", line))
    m_base = re.search(r"\[\s*([xw]\d+|sp)", in_mem)
    base_idx = m_base.group(1)[1:] if (m_base and m_base.group(1) != "sp") else None
    pre = ["sub sp, sp, #0x180", "subs xzr, x27, x27"]
    nzcv = (0b0000, 0b0100, 0b1010, 0b0011)[vec_idx % 4]
    pre.append(f"ccmp x27, x27, #{nzcv}, ne")
    for r in ARM_REGS:
        idx = r[1:]
        if re.search(r"\b[xw]" + idx + r"\b", in_mem):
            v = ARM_STACK_BASE if idx == base_idx else 2
        elif r in used:
            bval = BOUNDARY_64[(vec_idx * 5 + int(idx)) % len(BOUNDARY_64)]
            v = bval if vec_idx < 2 else rng.getrandbits(64)
        else:
            continue
        pre.append(f"movz {r}, #{v & 0xffff}, lsl #0")
        for k in (1, 2, 3):
            pre.append(f"movk {r}, #{(v >> (16 * k)) & 0xffff}, lsl #{16 * k}")
    return pre


def probe_xed() -> str:
    """Check if XED is available in PATH or tool/sde without downloading anything."""
    for cand in (
        REPO_ROOT / "tool/sde/xed64",
        REPO_ROOT / "tool/sde/xed",
        shutil.which("xed64"),
        shutil.which("xed"),
    ):
        if cand and Path(cand).is_file():
            return str(cand)
    return "not installed (skipped)"


def check_disasm_equiv(
    arch: str, lines: list[str], runner: Path, cwd: Path, out_dir: Path,
    nvec: int, seed: int, allow: dict[str, dict[str, str]],
) -> dict[str, object]:
    """Assemble unique lines, disassemble with GNU/LLVM objdump, and compare Kraken semantics."""
    as_cmd, llvm_cmd, _ = _asm_cmds_for(arch)
    asm_tool = as_cmd or llvm_cmd
    assert asm_tool is not None, f"no assembler found for {arch}"
    gnu_od_bin = _find_tool(["objdump"] if arch == "x64" else ["aarch64-linux-gnu-objdump"])
    gnu_od = (
        ([gnu_od_bin, "-d", "-M", "suffix", "--no-show-raw-insn"] if arch == "x64"
         else [gnu_od_bin, "-d", "--no-show-raw-insn"])
        if gnu_od_bin else None
    )
    llvm_od_bin = _find_tool(["llvm-objdump"])
    llvm_od = [llvm_od_bin, "-d", "--no-show-raw-insn"] if llvm_od_bin else None

    sfile, ofile = out_dir / f"{arch}_lines.S", out_dir / f"{arch}_lines.o"
    sfile.write_text(".text\n" + "\n".join(lines) + "\n", encoding="utf-8")
    run_cmd([*asm_tool, "-o", str(ofile), str(sfile)])
    d_llvm = parse_objdump_insns(run_cmd([*llvm_od, str(ofile)])) if llvm_od else lines
    d_gnu = parse_objdump_insns(run_cmd([*gnu_od, str(ofile)])) if gnu_od else d_llvm
    assert len(d_gnu) == len(lines) and len(d_llvm) == len(lines), (
        f"{arch}: disasm count mismatch orig={len(lines)} gnu={len(d_gnu)} llvm={len(d_llvm)}"
    )

    rng = random.Random(seed)
    pres = [[make_prelude(arch, l, v, rng) for v in range(nvec)] for l in lines]
    build = lambda ins_l, ep=(): [
        "\n".join(pre + [ins, *ep]) for ins, plist in zip(ins_l, pres) for pre in plist
    ]
    ro_l = run_kraken_batch(runner, cwd, build(lines))
    rg_l = run_kraken_batch(runner, cwd, build(d_gnu))
    rl_l = run_kraken_batch(runner, cwd, build(d_llvm))

    undef_idxs: list[int] = []
    allow_gaps, unexp_gaps, mismatches = [], [], []
    agree = 0
    for idx, l in enumerate(lines):
        ok_all = True
        for v in range(nvec):
            i = idx * nvec + v
            ro, rg, rl = ro_l[i], rg_l[i], rl_l[i]
            if not ro["ok"]:
                ok_all = False
                if arch == "x64" and l in allow["PARSER_GAP"]:
                    allow_gaps.append((l, allow["PARSER_GAP"][l]))
                elif arch == "x64":
                    undef_idxs.append(idx)
                else:
                    unexp_gaps.append(("orig", l, ro["error"]))
                break
            if not rg["ok"] or not rl["ok"]:
                ok_all = False
                if not rg["ok"]:
                    unexp_gaps.append(("gnu", l, d_gnu[idx], rg["error"]))
                if not rl["ok"]:
                    unexp_gaps.append(("llvm", l, d_llvm[idx], rl["error"]))
                break
            if rg["state"] != ro["state"] or rl["state"] != ro["state"]:
                ok_all = False
                mismatches.append((l, d_gnu[idx], d_llvm[idx], v))
        if ok_all:
            agree += 1

    if arch == "x64" and undef_idxs:
        agree += check_x64_undef_lines(
            undef_idxs, lines, d_gnu, d_llvm, pres, runner, cwd, nvec, unexp_gaps, mismatches
        )

    return {
        "lines": len(lines),
        "vectors": nvec,
        "agree_lines": agree,
        "allow_gaps": allow_gaps,
        "unexp_gaps": unexp_gaps,
        "mismatches": mismatches,
    }


def check_x64_undef_lines(
    idxs: list[int], lines: list[str], d_gnu: list[str], d_llvm: list[str],
    pres: list[list[list[str]]], runner: Path, cwd: Path, nvec: int,
    unexp_gaps: list, mismatches: list,
) -> int:
    """Verify x64 undef-flag ops via unused-scratch state & defined-flag capture."""
    sub_l = [lines[i] for i in idxs]
    sub_g = [d_gnu[i] for i in idxs]
    sub_lvm = [d_llvm[i] for i in idxs]
    sub_p = [pres[i] for i in idxs]
    spare_pairs = []
    for l in sub_l:
        used = x64_used_regs(l)
        spares = [r for r in reversed(X64_REGS) if r not in used]
        spare_pairs.append((spares[0], spares[1]))

    def mk_seqs(ins_l, flag_cc: str | None = None):
        seqs = []
        for ins, plist, (u1, u2) in zip(ins_l, sub_p, spare_pairs):
            if flag_cc:
                ep = [f"set{flag_cc} %{u1}b", f"movq $0, %{u2}", f"addq %{u2}, %{u2}"]
            else:
                ep = [f"movq $0, %{u1}", f"addq %{u1}, %{u1}"]
            for pre in plist:
                seqs.append("\n".join(pre + [ins, *ep]))
        return seqs

    variants = [None, "c", "z", "s", "p", "o"]
    passed = [True] * len(idxs)
    for fc in variants:
        ro = run_kraken_batch(runner, cwd, mk_seqs(sub_l, fc))
        rg = run_kraken_batch(runner, cwd, mk_seqs(sub_g, fc))
        rl = run_kraken_batch(runner, cwd, mk_seqs(sub_lvm, fc))
        for k, idx in enumerate(idxs):
            for v in range(nvec):
                pos = k * nvec + v
                if fc is None and not ro[pos]["ok"]:
                    passed[k] = False
                    unexp_gaps.append(("orig-undef", lines[idx], ro[pos]["error"]))
                    break
                if ro[pos]["ok"] != rg[pos]["ok"] or ro[pos]["ok"] != rl[pos]["ok"]:
                    passed[k] = False
                    unexp_gaps.append(
                        (f"disasm-flag-{fc}", lines[idx], d_gnu[idx], d_llvm[idx])
                    )
                    break
                if ro[pos]["ok"] and (
                    rg[pos]["state"] != ro[pos]["state"]
                    or rl[pos]["state"] != ro[pos]["state"]
                ):
                    passed[k] = False
                    mismatches.append(
                        (lines[idx], d_gnu[idx], d_llvm[idx], f"flag={fc},v={v}")
                    )
    return sum(passed)


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--arch", choices=("both", "x64", "arm64"), default="both")
    ap.add_argument("--out", type=Path, default=None, help="Temp dir for generated .S/.o/.bin")
    ap.add_argument("--vectors", type=int, default=4)
    ap.add_argument("--seed", type=int, default=1)
    args = ap.parse_args()

    bin_dir, runner_cwd = resolve_bins()
    allow = load_allowlist(ALLOWLIST_PATH)
    progs = run_cmd([str(bin_dir / "leanqbe"), "--list"]).splitlines()
    arches = ["x64", "arm64"] if args.arch == "both" else [args.arch]

    tmp_ctx = tempfile.TemporaryDirectory(prefix="kisa_t2_") if args.out is None else None
    out_dir = Path(tmp_ctx.name) if tmp_ctx else args.out
    out_dir.mkdir(parents=True, exist_ok=True)
    try:
        print(
            f"Tier-2 asm_xcheck: {len(progs)} programs, vectors={args.vectors}, "
            f"xed={probe_xed()}"
        )
        failed = False
        for arch in arches:
            tool = bin_dir / ("leanqbe" if arch == "x64" else "leanqbe-arm64")
            runner = bin_dir / ("krakenrunner_x64" if arch == "x64" else "krakenrunner_aarch64")
            check_canary(arch, runner, runner_cwd)

            asm_res = check_dual_assembler(arch, tool, progs, out_dir, allow)
            lines = extract_nonbranch_lines(arch, asm_res["texts"])  # type: ignore[arg-type]
            dis_res = check_disasm_equiv(
                arch, lines, runner, runner_cwd, out_dir, args.vectors, args.seed, allow
            )
            if asm_res.get("skipped"):
                print(f"[{arch}] dual-asm: SKIPPED (missing GNU/LLVM cross assembler on host)")
            else:
                print(
                    f"[{arch}] dual-asm: raw_eq={asm_res['raw_identical']}/{asm_res['progs']} "
                    f"(allow={len(asm_res['raw_allowlisted'])}), "
                    f"stripped_eq={asm_res['stripped_identical']}/{asm_res['progs']}, "
                    f"unexp_raw={len(asm_res['raw_unexpected'])}, "
                    f"unexp_strip={len(asm_res['stripped_diffs'])}"
                )
            for item in asm_res["raw_allowlisted"]:  # type: ignore[attr-defined]
                print(
                    f"  allowlisted raw diff: {item[0]} ({item[1]}B vs {item[2]}B): {item[3]}"
                )
            print(
                f"[{arch}] disasm->Kraken: {dis_res['agree_lines']}/{dis_res['lines']} lines "
                f"x {dis_res['vectors']} vecs agree "
                f"(allow_gaps={len(dis_res['allow_gaps'])}, "
                f"unexp_gaps={len(dis_res['unexp_gaps'])}, "
                f"mismatches={len(dis_res['mismatches'])})"
            )
            for g in dis_res["allow_gaps"]:  # type: ignore[attr-defined]
                print(f"  allowlisted parser gap: `{g[0]}`: {g[1]}")
            for g in dis_res["unexp_gaps"]:  # type: ignore[attr-defined]
                print(f"  UNEXPECTED GAP: {g}")
            for m in dis_res["mismatches"]:  # type: ignore[attr-defined]
                print(f"  MISMATCH: {m}")
            if (
                asm_res["raw_unexpected"]
                or asm_res["stripped_diffs"]
                or dis_res["unexp_gaps"]
                or dis_res["mismatches"]
            ):
                failed = True
        return 1 if failed else 0
    finally:
        if tmp_ctx is not None:
            tmp_ctx.cleanup()


if __name__ == "__main__":
    sys.exit(main())
