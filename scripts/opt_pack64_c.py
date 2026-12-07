#!/usr/bin/env python3
"""Generic 256/128-way threaded-dispatch C pass for Lean-generated `Pack64VM.c`.

Transforms ONLY Lean's generic `if (lean_uint8_dec_eq(op, k) == 0)` dispatch ladder
inside `lp_*runPackedLoop___redArg` (or `runPackedLoop`) into an exhaustive 256-way
`switch ((uint8_t)op)` (zero range check, zero `& 127` mask!) or legacy 128-way
`switch ((uint8_t)(op & 127U))` so Clang/LLVM tail-duplicates the indirect jump into
every bytecode handler.

Zero input-program knowledge: operates purely on Lean's generic interpreter loop.
Fails loudly (`ValueError` / non-zero exit) if the expected dispatch structure does
not match, and uses atomic temp-file replacement so hard-linked Lake cache files are
never mutated in place.
"""

from __future__ import annotations

import argparse
import os
import re
import shutil
import subprocess
import sys
import tempfile
import tomllib
from dataclasses import dataclass
from pathlib import Path

OPT_MARKER_128 = "/* opt_pack64_c: unified 128-way threaded switch */"
OPT_MARKER_256 = "/* opt_pack64_c: unified 256-way threaded switch */"
OPT_MARKER_THREADED_256 = "/* opt_pack64_c: unified 256-way direct-threaded dispatch */"
OPT_MARKER = OPT_MARKER_THREADED_256

DEFAULT_LEANC_ARGS = [
    "-O3",
    "-DNDEBUG",
    "-mllvm", "-tail-dup-pred-size=500",
    "-mllvm", "-tail-dup-indirect-size=100",
    "-mllvm", "-tail-dup-placement-threshold=100",
    "-mllvm", "-tail-dup-size=100",
    "-mllvm", "-enable-tail-merge=false",
]

FUNC_DEF_RE = re.compile(
    r"LEAN_EXPORT\s+lean_object\*\s+"
    r"(lp_[A-Za-z0-9_]*runPackedLoop(?:___redArg)?)\s*\([^;{}]*\)\s*\{"
)

FIRST_RUNG_RE = re.compile(
    r"(?P<kvar>[A-Za-z_][A-Za-z0-9_]*)\s*=\s*(?P<kval>[0-9]+)\s*;\s*"
    r"(?P<eqvar>[A-Za-z_][A-Za-z0-9_]*)\s*=\s*lean_uint8_dec_eq\(\s*"
    r"(?P<opvar>[A-Za-z_][A-Za-z0-9_]*)\s*,\s*(?P=kvar)\s*\)\s*;\s*"
    r"if\s*\(\s*(?P=eqvar)\s*==\s*0\s*\)\s*\{"
)

NESTED_RUNG_RE = re.compile(
    r"^\s*(?:uint8_t\s+[A-Za-z_][A-Za-z0-9_]*\s*;\s*)*"
    r"(?P<kvar>[A-Za-z_][A-Za-z0-9_]*)\s*=\s*(?P<kval>[0-9]+)\s*;\s*"
    r"(?P<eqvar>[A-Za-z_][A-Za-z0-9_]*)\s*=\s*lean_uint8_dec_eq\(\s*"
    r"(?P<opvar>[A-Za-z_][A-Za-z0-9_]*)\s*,\s*(?P=kvar)\s*\)\s*;\s*"
    r"if\s*\(\s*(?P=eqvar)\s*==\s*0\s*\)\s*\{"
)

ELSE_OPEN_RE = re.compile(r"\s*else\s*\{")


@dataclass(frozen=True)
class TransformStats:
    func_name: str
    op_var: str
    num_arms: int
    has_cold_255: bool
    inlined_jps: int
    table_size: int = 256


def _find_matching_brace(text: str, open_idx: int) -> int:
    """Return index of the `}` matching `{` at `open_idx`, skipping C strings/comments."""
    if open_idx >= len(text) or text[open_idx] != "{":
        raise ValueError(f"expected '{{' at index {open_idx}")
    depth = 0
    i = open_idx
    n = len(text)
    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""
        if ch == "/" and nxt == "/":
            nl = text.find("\n", i + 2)
            i = n if nl == -1 else nl + 1
            continue
        if ch == "/" and nxt == "*":
            end = text.find("*/", i + 2)
            if end == -1:
                raise ValueError("unterminated C block comment")
            i = end + 2
            continue
        if ch in ('"', "'"):
            quote = ch
            i += 1
            while i < n:
                if text[i] == "\\":
                    i += 2
                elif text[i] == quote:
                    i += 1
                    break
                else:
                    i += 1
            continue
        if ch == "{":
            depth += 1
        elif ch == "}":
            depth -= 1
            if depth == 0:
                return i
        i += 1
    raise ValueError(f"unmatched '{{' starting at index {open_idx}")


def _extract_if_else_pair(body: str, open_then: int) -> tuple[str, str, int]:
    """Given `{` of `if (...) { then } else { els }`, return `(then_inner, els_inner, after_els)`."""
    close_then = _find_matching_brace(body, open_then)
    then_inner = body[open_then + 1 : close_then]
    m_else = ELSE_OPEN_RE.match(body, close_then + 1)
    if not m_else:
        raise ValueError(f"expected `else {{` after `}}` at offset {close_then}")
    open_else = m_else.end() - 1
    close_else = _find_matching_brace(body, open_else)
    else_inner = body[open_else + 1 : close_else]
    return then_inner, else_inner, close_else + 1


def _parse_dispatch_ladder(
    body: str, min_arms: int
) -> tuple[int, int, str, list[tuple[int, str, str, str]], str]:
    """Locate and parse the `lean_uint8_dec_eq` dispatch ladder inside `body`.

    Returns `(span_start, span_end, op_var, rungs, fallback_body)` where each rung is
    `(opcode_val, kvar, eqvar, arm_body)` in exact ladder evaluation order.
    """
    m0 = FIRST_RUNG_RE.search(body)
    if not m0:
        raise ValueError("could not locate `lean_uint8_dec_eq` dispatch ladder")

    span_start = m0.start()
    op_var = m0.group("opvar")
    k0 = int(m0.group("kval"))
    then_inner, else_inner, span_end = _extract_if_else_pair(body, m0.end() - 1)

    seen_ops: set[int] = {k0}
    rungs: list[tuple[int, str, str, str]] = [
        (k0, m0.group("kvar"), m0.group("eqvar"), else_inner.strip())
    ]
    cur = then_inner

    while True:
        mn = NESTED_RUNG_RE.match(cur)
        if not mn:
            fallback_body = cur.strip()
            break
        if mn.group("opvar") != op_var:
            raise ValueError(
                f"dispatch ladder switched operand from `{op_var}` to `{mn.group('opvar')}`"
            )
        kv = int(mn.group("kval"))
        if kv in seen_ops:
            raise ValueError(f"duplicate opcode {kv} in dispatch ladder")
        next_then, arm_else, after_else = _extract_if_else_pair(cur, mn.end() - 1)
        trailing = cur[after_else:].strip()
        if trailing:
            raise ValueError(
                f"unexpected trailing code after else-branch of opcode {kv}: {trailing[:80]!r}"
            )
        seen_ops.add(kv)
        rungs.append((kv, mn.group("kvar"), mn.group("eqvar"), arm_else.strip()))
        cur = next_then

    if len(rungs) < min_arms:
        raise ValueError(
            f"dispatch ladder has only {len(rungs)} arms (< required minimum {min_arms})"
        )
    return span_start, span_end, op_var, rungs, fallback_body


def _materialize_ladder_consts(
    arm_body: str,
    known_consts: dict[str, int],
    outer_declared: set[str],
) -> str:
    """Bind any Lean-CSE-reused ladder `kvar`/`eqvar` referenced in `arm_body` to its exact const.

    At rung `i`'s else-branch, every prior `eqvar_j (j < i)` equals `0`, `eqvar_i` equals `1`,
    and every `kvar_j (j <= i)` equals `k_j`. Re-materializing referenced vars preserves exact
    semantics when replacing the nested `if` ladder with a flat `switch`.
    """
    idents = set(re.findall(r"\b[A-Za-z_][A-Za-z0-9_]*\b", arm_body))
    needed = sorted(idents & known_consts.keys())
    if not needed:
        return arm_body
    prefix_lines: list[str] = []
    for var in needed:
        if re.search(rf"\b{re.escape(var)}\s*=(?!=)", arm_body):
            raise ValueError(f"arm unexpectedly assigns to dispatch-ladder variable `{var}`")
        val = known_consts[var]
        if var in outer_declared:
            prefix_lines.append(f"{var} = {val};")
        else:
            prefix_lines.append(f"const uint8_t {var} = {val};")
    return "\n".join(prefix_lines) + "\n" + arm_body


def _inline_shared_tail_jps(func_body: str, min_refs: int = 3) -> tuple[str, int]:
    """Inline any small shared `v___jp_*:` tail-funnel blocks referenced `>= min_refs` times.

    Only inlines blocks that have no internal labels, no `return`, and end in `goto _start;`,
    so `set1`/`br` join-point funnels never block LLVM tail-duplication.
    """
    jp_pat = re.compile(r"^(v___jp_[0-9]+_):\s*\{", re.M)
    blocks: dict[str, tuple[int, int, str]] = {}
    for m in jp_pat.finditer(func_body):
        label = m.group(1)
        open_idx = m.end() - 1
        close_idx = _find_matching_brace(func_body, open_idx)
        inner = func_body[open_idx + 1 : close_idx].strip()
        blocks[label] = (m.start(), close_idx + 1, inner)

    inlined = 0
    for label, (_, _, inner) in list(blocks.items()):
        goto_re = re.compile(rf"\bgoto\s+{re.escape(label)}\s*;")
        refs = len(goto_re.findall(func_body))
        if refs < min_refs:
            continue
        if not inner.endswith("goto _start;"):
            continue
        if re.search(r"\breturn\b|^[A-Za-z_][A-Za-z0-9_]*:\s*$", inner, re.M):
            continue
        if len(inner.splitlines()) > 45:
            continue
        replacement = "{\n" + inner + "\n}"
        func_body = goto_re.sub(lambda _m, r=replacement: r, func_body)
        inlined += 1

    return func_body, inlined


def _build_switch_128(op_var: str, arms: dict[int, str], fallback_body: str) -> tuple[str, bool]:
    """Build exhaustive 128-way `switch ((uint8_t)(op_var & 127U))` from parsed `arms`."""
    has_cold_255 = 255 in arms
    if has_cold_255 and 127 in arms:
        raise ValueError("dispatch ladder contains both opcode 127 and cold escape 255")
    bad_high = sorted(k for k in arms if k >= 127 and k != 255)
    if bad_high:
        if bad_high == [127] and not has_cold_255:
            pass
        else:
            raise ValueError(
                f"opcode(s) {bad_high} out of 128-way range (expected 0..126 plus optional 255)"
            )

    mapped: dict[int, str] = {}
    for k, code in arms.items():
        slot = 127 if k == 255 else k
        mapped[slot] = code

    default_body = mapped.get(127, fallback_body or "goto _start;")
    missing_slots = [k for k in range(127) if k not in mapped]

    lines: list[str] = [
        OPT_MARKER_128,
        f"switch ((uint8_t)({op_var} & 127U)) {{",
    ]
    for k in range(127):
        if k in mapped:
            lines.append(f"case {k}: {{")
            lines.append(mapped[k])
            lines.append("} break;")
    for k in missing_slots:
        lines.append(f"case {k}:")
    lines.append("case 127:")
    lines.append("default: {")
    lines.append(default_body)
    lines.append("} break;")
    lines.append("}")
    return "\n".join(lines), has_cold_255


def _build_switch_256(op_var: str, arms: dict[int, str], fallback_body: str) -> tuple[str, bool]:
    """Build exhaustive 256-way `switch ((uint8_t)op_var)` from parsed `arms`."""
    bad = sorted(k for k in arms if k < 0 or k > 255)
    if bad:
        raise ValueError(f"opcode(s) {bad} out of 256-way uint8 range (expected 0..255)")
    has_cold_255 = 255 in arms
    default_body = fallback_body or "goto _start;"
    missing_slots = [k for k in range(256) if k not in arms]

    lines: list[str] = [
        OPT_MARKER_256,
        f"switch ((uint8_t)({op_var})) {{",
    ]
    for k in range(256):
        if k in arms:
            lines.append(f"case {k}: {{")
            lines.append(arms[k])
            lines.append("} break;")
    for k in missing_slots:
        lines.append(f"case {k}:")
    lines.append("default: {")
    lines.append(default_body)
    lines.append("} break;")
    lines.append("}")
    return "\n".join(lines), has_cold_255


def _build_threaded_256(
    op_var: str,
    w_var: str,
    pc_expr: str,
    arms: dict[int, str],
    fallback_body: str,
) -> tuple[str, bool]:
    """Build exhaustive 256-way direct-threaded computed-goto dispatch (with ISO C switch fallback)."""
    bad = sorted(k for k in arms if k < 0 or k > 255)
    if bad:
        raise ValueError(f"opcode(s) {bad} out of 256-way uint8 range (expected 0..255)")
    has_cold_255 = 255 in arms
    default_body = fallback_body or "goto _start;"
    missing_slots = [k for k in range(256) if k not in arms]
    jt_entries = ", ".join(f"&&_p64_op_{k}" if k in arms else "&&_p64_def" for k in range(256))

    lines: list[str] = [
        OPT_MARKER_THREADED_256,
        "#if defined(__GNUC__) || defined(__clang__)",
        "#define _P64_CASE(k) _p64_op_##k:",
        "#define _P64_DEFAULT _p64_def:",
        "#define _P64_BREAK",
        f"#define _P64_DISPATCH() do {{ uint8_t _p64_op = lean_byte_array_uget({w_var}, {pc_expr}); "
        "goto *_p64_jt[_p64_op]; } while (0)",
        f"static const void * const _p64_jt[256] = {{ {jt_entries} }};",
        f"goto *_p64_jt[(uint8_t)({op_var})];",
        "#else",
        "#define _P64_CASE(k) case k:",
        "#define _P64_DEFAULT default:",
        "#define _P64_BREAK break;",
        "#define _P64_DISPATCH() goto _start",
        f"switch ((uint8_t)({op_var})) {{",
        "#endif",
    ]
    for k in range(256):
        if k in arms:
            lines.append(f"_P64_CASE({k}) {{")
            lines.append(arms[k])
            lines.append("} _P64_BREAK")
    if missing_slots:
        lines.append("#if !defined(__GNUC__) && !defined(__clang__)")
        for k in missing_slots:
            lines.append(f"case {k}:")
        lines.append("#endif")
    lines.append("_P64_DEFAULT {")
    lines.append(default_body)
    lines.append("} _P64_BREAK")
    lines.append("#if !defined(__GNUC__) && !defined(__clang__)")
    lines.append("}")
    lines.append("#endif")
    return "\n".join(lines), has_cold_255


def transform_pack64_c(
    src: str,
    *,
    min_arms: int = 64,
    allow_already_transformed: bool = False,
    mode: str = "256",
) -> tuple[str, TransformStats]:
    """Rewrite `runPackedLoop`'s `if`-ladder into 256-way direct-threaded dispatch or switch."""
    if OPT_MARKER_THREADED_256 in src or OPT_MARKER_256 in src or OPT_MARKER_128 in src:
        if allow_already_transformed:
            tsize = 128 if OPT_MARKER_128 in src else 256
            return src, TransformStats("already_transformed", "", tsize, True, 0, tsize)
        raise ValueError("input C file already contains opt_pack64_c transform marker")
    if mode not in ("256", "threaded256", "switch256", "128", "auto"):
        raise ValueError(
            f"unsupported switch mode `{mode}` (expected 256, threaded256, switch256, 128, or auto)"
        )

    matches = list(FUNC_DEF_RE.finditer(src))
    if not matches:
        raise ValueError("could not find `runPackedLoop` definition in C source")
    # Prefer `runPackedLoop___redArg` over wrapper `runPackedLoop`.
    target = next((m for m in matches if m.group(1).endswith("___redArg")), matches[0])
    func_name = target.group(1)
    open_brace = target.end() - 1
    close_brace = _find_matching_brace(src, open_brace)

    func_body = src[open_brace + 1 : close_brace]
    span_start, span_end, op_var, rungs, fallback_body = _parse_dispatch_ladder(
        func_body, min_arms=min_arms
    )
    outer_declared = {rungs[0][1], rungs[0][2]}
    known: dict[str, int] = {}
    arms: dict[int, str] = {}
    for kv, kvar, eqvar, arm_body in rungs:
        known[kvar] = kv
        known[eqvar] = 1
        arms[kv] = _materialize_ladder_consts(arm_body, known, outer_declared)
        known[eqvar] = 0
    fallback_body = _materialize_ladder_consts(fallback_body, known, outer_declared)

    use_threaded = mode in ("256", "threaded256", "auto")
    if use_threaded:
        m_uget = re.search(
            rf"\b{re.escape(op_var)}\s*=\s*lean_byte_array_uget\(\s*"
            r"([A-Za-z_][A-Za-z0-9_]*)\s*,\s*([^;()]+)\s*\)\s*;",
            func_body[:span_start],
        )
        if not m_uget:
            raise ValueError(
                f"could not locate `{op_var} = lean_byte_array_uget(w, pc)` before dispatch ladder"
            )
        w_var, pc_expr = m_uget.group(1).strip(), m_uget.group(2).strip()
        switch_code, has_cold_255 = _build_threaded_256(op_var, w_var, pc_expr, arms, fallback_body)
        table_size = 256
    elif mode == "128":
        switch_code, has_cold_255 = _build_switch_128(op_var, arms, fallback_body)
        table_size = 128
    else:
        switch_code, has_cold_255 = _build_switch_256(op_var, arms, fallback_body)
        table_size = 256

    new_body = func_body[:span_start] + switch_code + func_body[span_end:]
    new_body, inlined_jps = _inline_shared_tail_jps(new_body)
    if use_threaded:
        new_body = re.sub(r"\bgoto\s+_start\s*;", "_P64_DISPATCH();", new_body)
        new_body = (
            new_body
            + "\n#undef _P64_CASE\n#undef _P64_DEFAULT\n#undef _P64_BREAK\n#undef _P64_DISPATCH\n"
        )

    out_src = src[: open_brace + 1] + new_body + src[close_brace:]
    stats = TransformStats(
        func_name=func_name,
        op_var=op_var,
        num_arms=len(arms),
        has_cold_255=has_cold_255,
        inlined_jps=inlined_jps,
        table_size=table_size,
    )
    return out_src, stats


def load_pack64_leanc_args(root: Path) -> list[str]:
    """Read `moreLeancArgs` for `LeanQbePack64VM` from `lakefile.toml` (or defaults)."""
    lf = root / "lakefile.toml"
    if lf.is_file():
        data = tomllib.loads(lf.read_text(encoding="utf-8"))
        for lib in data.get("lean_lib", []):
            if lib.get("name") == "LeanQbePack64VM":
                args = lib.get("moreLeancArgs")
                if isinstance(args, list) and args:
                    return [str(a) for a in args]
    return list(DEFAULT_LEANC_ARGS)


def find_lean_toolchain_dir(root: Path) -> Path:
    elan = shutil.which("elan")
    if elan:
        res = subprocess.run(
            [elan, "which", "lean"], cwd=str(root), capture_output=True, text=True, check=False
        )
        if res.returncode == 0 and res.stdout.strip():
            tc = Path(res.stdout.strip()).resolve().parent.parent
            if (tc / "include" / "lean" / "lean.h").is_file():
                return tc
    lean_bin = shutil.which("lean")
    if lean_bin:
        tc = Path(lean_bin).resolve().parent.parent
        if (tc / "include" / "lean" / "lean.h").is_file():
            return tc
    raise RuntimeError("could not locate Lean toolchain directory")


def atomic_write_text(path: Path, text: str) -> None:
    """Write `text` via temp file + `os.replace` so hard-linked cache inodes are never mutated."""
    path.parent.mkdir(parents=True, exist_ok=True)
    fd, tmp_name = tempfile.mkstemp(prefix=f".{path.name}.", dir=str(path.parent))
    try:
        with os.fdopen(fd, "w", encoding="utf-8") as fh:
            fh.write(text)
        os.replace(tmp_name, path)
    except BaseException:
        if os.path.exists(tmp_name):
            os.unlink(tmp_name)
        raise


def compile_pack64_vm_obj(
    opt_c_path: Path,
    out_obj_path: Path,
    root: Path,
    *,
    export_syms: bool = True,
) -> None:
    """Compile `opt_c_path` to `out_obj_path` atomically with `LeanQbePack64VM` flags."""
    tc = find_lean_toolchain_dir(root)
    clang = tc / "bin" / "clang"
    if not clang.is_file():
        raise RuntimeError(f"missing toolchain clang at `{clang}`")
    inc_dir = tc / "include"
    leanc_args = load_pack64_leanc_args(root)
    env = dict(os.environ)
    env.pop("C_INCLUDE_PATH", None)

    out_obj_path.parent.mkdir(parents=True, exist_ok=True)
    fd, tmp_obj = tempfile.mkstemp(prefix=f".{out_obj_path.name}.", suffix=".o", dir=str(out_obj_path.parent))
    os.close(fd)
    try:
        cmd = [
            str(clang), "-c", "-o", tmp_obj, str(opt_c_path),
            "-I", str(inc_dir), "-fdata-sections", "-ffunction-sections", "-fPIC",
            "--sysroot", str(tc), "-nostdinc", "-isystem", str(inc_dir / "clang"),
            *leanc_args,
        ]
        if export_syms:
            cmd.append("-DLEAN_EXPORTING")
        subprocess.run(cmd, check=True, env=env)
        os.replace(tmp_obj, out_obj_path)
    except BaseException:
        if os.path.exists(tmp_obj):
            os.unlink(tmp_obj)
        raise


def run_cli(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("input", nargs="?", default=None, help="Input Pack64VM.c path")
    ap.add_argument("-o", "--output", default=None, help="Output transformed C path")
    ap.add_argument("--in-place", action="store_true", help="Atomically rewrite input C file")
    ap.add_argument(
        "--build",
        action="store_true",
        help="Transform .lake/build/ir/.../Pack64VM.c -> Pack64VM.opt.c and compile .c.o.export",
    )
    ap.add_argument("--check", action="store_true", help="Validate transform without writing")
    ap.add_argument("--root", default=None, help="Repo root (default: parent of scripts/)")
    ap.add_argument("--min-arms", type=int, default=64, help="Minimum expected dispatch arms")
    ap.add_argument(
        "--mode",
        choices=("256", "threaded256", "switch256", "128", "auto"),
        default="256",
        help="Dispatch mode: 256-way direct-threaded (default), switch256, or legacy 128-way",
    )
    args = ap.parse_args(argv)

    root = Path(args.root).resolve() if args.root else Path(__file__).resolve().parent.parent
    default_c = root / ".lake/build/ir/LeanQbe/T/FastInterp/Pack64VM.c"
    in_path = Path(args.input).resolve() if args.input else default_c

    if not in_path.is_file():
        print(f"ERROR: missing input C file `{in_path}`", file=sys.stderr)
        return 1

    src = in_path.read_text(encoding="utf-8")
    try:
        out_src, stats = transform_pack64_c(src, min_arms=args.min_arms, mode=args.mode)
    except ValueError as exc:
        print(f"ERROR: opt_pack64_c failed on `{in_path}`: {exc}", file=sys.stderr)
        return 1

    if args.check:
        print(
            f"opt_pack64_c: check OK ({stats.func_name}; op_var={stats.op_var}, "
            f"arms={stats.num_arms}, table={stats.table_size}, cold_255={stats.has_cold_255}, "
            f"inlined_jps={stats.inlined_jps})"
        )
        return 0

    if args.build:
        ir_dir = in_path.parent
        opt_c = Path(args.output).resolve() if args.output else (ir_dir / "Pack64VM.opt.c")
        atomic_write_text(opt_c, out_src)
        obj_export = ir_dir / "Pack64VM.c.o.export"
        compile_pack64_vm_obj(opt_c, obj_export, root, export_syms=True)
        obj_noexport = ir_dir / "Pack64VM.c.o"
        if obj_noexport.is_file():
            compile_pack64_vm_obj(opt_c, obj_noexport, root, export_syms=False)
        print(
            f"opt_pack64_c: built {obj_export.name} ({stats.func_name}; "
            f"arms={stats.num_arms}, table={stats.table_size}, cold_255={stats.has_cold_255}, "
            f"inlined_jps={stats.inlined_jps})"
        )
        return 0

    if args.in_place:
        atomic_write_text(in_path, out_src)
    elif args.output:
        atomic_write_text(Path(args.output).resolve(), out_src)
    else:
        sys.stdout.write(out_src)
        return 0

    print(
        f"opt_pack64_c: OK ({stats.func_name}; arms={stats.num_arms}, "
        f"cold_255={stats.has_cold_255}, inlined_jps={stats.inlined_jps})"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(run_cli())
