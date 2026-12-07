#!/usr/bin/env python3
"""QBE (`.qbe`/`.ssa`/`tqbe`) and C0 `#include` front-end helpers for `leanqbe_run`."""

from __future__ import annotations

from pathlib import Path
import re
from typing import Any


class FrontendError(Exception):
    """Input front-end syntax or type error."""


_STOCK_FN_HEADER_RE = re.compile(
    r"^(?:export\s+|thread\s+)*function\s+"
    r"(?:(w|l|b|h|s|d)\s+)?\$([A-Za-z_.$][A-Za-z0-9_.$]*)\s*\(([^)]*)\)\s*\{\s*$"
)
_TQBE_FN_START_RE = re.compile(r"^(?:tqbe\s+)?\$([A-Za-z_][A-Za-z0-9_]*)\s*\(")
_C0_INCLUDE_RE = re.compile(r'^\s*#\s*include\s+"([^"]+)"')

_QBE_CMP_OPS: frozenset[str] = frozenset({
    f"c{op}{ty}"
    for op in ("eq", "ne", "ult", "ule", "ugt", "uge", "slt", "sle", "sgt", "sge")
    for ty in ("w", "l")
})
_QBE_BIN_OPS: dict[str, str] = {
    "add": "add",
    "sub": "sub",
    "mul": "mul",
    "and": "and",
    "or": "or",
    "xor": "xor",
    "shl": "shl",
    "shr": "lshr",
    "sar": "ashr",
    "div": "sdiv",
    "udiv": "udiv",
    "rem": "srem",
    "urem": "urem",
}
_QBE_LOAD_SPECS: dict[str, tuple[str, str | None]] = {
    "loadl": ("l", None),
    "loadw": ("w", "sext"),
    "loadsw": ("w", "sext"),
    "loaduw": ("w", "zext"),
    "loadsh": ("i16", "sext"),
    "loaduh": ("i16", "zext"),
    "loadsb": ("i8", "sext"),
    "loadub": ("i8", "zext"),
}
_QBE_STORE_TYS: dict[str, str] = {
    "storel": "l",
    "storew": "w",
    "storeh": "i16",
    "storeb": "i8",
}
_QBE_EXT_SPECS: dict[str, tuple[str, str]] = {
    "extsw": ("w", "sext"),
    "extuw": ("w", "zext"),
    "extsh": ("i16", "sext"),
    "extuh": ("i16", "zext"),
    "extsb": ("i8", "sext"),
    "extub": ("i8", "zext"),
}


def _sanitize_ident(raw: str) -> str:
    cleaned = re.sub(r"[^A-Za-z0-9_]", "_", raw)
    if not cleaned or cleaned[0].isdigit():
        cleaned = "v_" + cleaned
    return cleaned


def _strip_qbe_comments(src: str) -> list[tuple[int, str]]:
    out: list[tuple[int, str]] = []
    for idx, raw in enumerate(src.splitlines(), 1):
        line = raw.split("#", 1)[0].strip()
        if line:
            out.append((idx, line))
    return out


def _norm_qbe_scalar_ty(ty: str, lineno: int) -> str:
    if ty in ("w", "b", "h"):
        return "w"
    if ty == "l":
        return "l"
    raise FrontendError(f".qbe line {lineno}: unsupported QBE type '{ty}' (supported: w, l)")


def _split_top_commas(text: str) -> list[str]:
    parts: list[str] = []
    depth = 0
    cur: list[str] = []
    for ch in text:
        if ch == "(":
            depth += 1
            cur.append(ch)
        elif ch == ")":
            depth = max(0, depth - 1)
            cur.append(ch)
        elif ch == "," and depth == 0:
            item = "".join(cur).strip()
            if item:
                parts.append(item)
            cur = []
        else:
            cur.append(ch)
    tail = "".join(cur).strip()
    if tail:
        parts.append(tail)
    return parts


def _parse_qbe_call_args(
    raw: str,
    env: dict[str, tuple[str, str]],
    emitted: list[str],
    coerce_fn: Any,
    lineno: int,
) -> list[str]:
    if not raw.strip():
        return []
    out: list[str] = []
    for item in _split_top_commas(raw):
        toks = item.split()
        if len(toks) != 2:
            raise FrontendError(
                f".qbe line {lineno}: call arg '{item}' requires type prefix (e.g. 'l %x')"
            )
        aty = _norm_qbe_scalar_ty(toks[0], lineno)
        out.append(coerce_fn(toks[1], aty, env, emitted, lineno))
    return out


def _convert_one_stock_qbe_fn(
    name: str,
    ret_ty: str | None,
    params_raw: str,
    body_lines: list[tuple[int, str]],
    hdr_lineno: int,
) -> str:
    params: list[tuple[str, str]] = []
    var_types: dict[str, str] = {}
    if params_raw.strip():
        for item in _split_top_commas(params_raw):
            if item == "...":
                raise FrontendError(
                    f".qbe line {hdr_lineno}: variadic QBE functions are not supported"
                )
            toks = item.split()
            if len(toks) != 2 or not toks[1].startswith("%"):
                raise FrontendError(
                    f".qbe line {hdr_lineno}: invalid parameter '{item}' "
                    f"(expected 'w %x' or 'l %x')"
                )
            pty = _norm_qbe_scalar_ty(toks[0], hdr_lineno)
            pnm = _sanitize_ident(toks[1][1:])
            params.append((pnm, pty))
            var_types[pnm] = pty

    blocks: list[tuple[str, int, list[tuple[int, str]]]] = []
    cur_lbl: str | None = None
    cur_lbl_line = hdr_lineno
    cur_stmts: list[tuple[int, str]] = []
    for lineno, line in body_lines:
        if line.startswith("@"):
            if cur_lbl is not None:
                blocks.append((cur_lbl, cur_lbl_line, cur_stmts))
            lbl = _sanitize_ident(line[1:].strip())
            if not lbl:
                raise FrontendError(f".qbe line {lineno}: empty @label")
            cur_lbl = lbl
            cur_lbl_line = lineno
            cur_stmts = []
        else:
            if cur_lbl is None:
                raise FrontendError(
                    f".qbe line {lineno}: instruction before entry @label in ${name}"
                )
            cur_stmts.append((lineno, line))
    if cur_lbl is not None:
        blocks.append((cur_lbl, cur_lbl_line, cur_stmts))
    if not blocks:
        raise FrontendError(f".qbe line {hdr_lineno}: function ${name} has no @label blocks")

    non_param_vars: list[str] = []
    phi_map: dict[tuple[str, str], list[tuple[str, str]]] = {}
    block_names = {b[0] for b in blocks}

    for b_lbl, _, stmts in blocks:
        for lineno, stmt in stmts:
            m_assign = re.match(r"^%(\S+)\s*=([A-Za-z0-9]+)\s+(.*)$", stmt)
            if m_assign:
                vnm = _sanitize_ident(m_assign.group(1))
                vty = _norm_qbe_scalar_ty(m_assign.group(2), lineno)
                rhs = m_assign.group(3).strip()
                prev = var_types.get(vnm)
                if prev is not None and prev != vty:
                    var_types[vnm] = "l"
                elif prev is None:
                    var_types[vnm] = vty
                    non_param_vars.append(vnm)
                if rhs.startswith("phi ") or rhs.startswith("phi\t"):
                    entries: list[tuple[str, str]] = []
                    for arm in _split_top_commas(rhs[3:].strip()):
                        atoks = arm.split()
                        if len(atoks) != 2 or not atoks[0].startswith("@"):
                            raise FrontendError(
                                f".qbe line {lineno}: malformed phi arm '{arm}'"
                            )
                        entries.append((_sanitize_ident(atoks[0][1:]), atoks[1]))
                    phi_map[(b_lbl, vnm)] = entries

    state_vars = list(params) + [(v, var_types[v]) for v in non_param_vars]
    tmp_counter = 0

    def fresh(prefix: str = "qtmp") -> str:
        nonlocal tmp_counter
        tmp_counter += 1
        return f"{prefix}_{tmp_counter}"

    def coerce_operand(
        raw_tok: str,
        want_ty: str,
        env: dict[str, tuple[str, str]],
        emitted: list[str],
        lineno: int,
    ) -> str:
        tok = raw_tok.strip()
        if tok.startswith("%"):
            vnm = _sanitize_ident(tok[1:])
            if vnm not in env:
                raise FrontendError(f".qbe line {lineno}: unbound temporary '%{tok[1:]}'")
            cur_ssa, cur_ty = env[vnm]
            if cur_ty == want_ty:
                return f"%{cur_ssa}"
            t = fresh("cast")
            if cur_ty == "l" and want_ty == "w":
                emitted.append(f"    %{t} =w trunc %{cur_ssa}")
            elif cur_ty == "w" and want_ty == "l":
                emitted.append(f"    %{t} =l zext %{cur_ssa}")
            else:
                raise FrontendError(f".qbe line {lineno}: cannot coerce {cur_ty} to {want_ty}")
            return f"%{t}"
        if re.fullmatch(r"-?(?:0x[0-9A-Fa-f]+|[0-9]+)", tok):
            val = int(tok, 0)
            bits = {"w": 32, "i16": 16, "i8": 8}.get(want_ty, 64)
            val &= (1 << bits) - 1
            return f"{val}:{want_ty}"
        raise FrontendError(f".qbe line {lineno}: unsupported operand '{tok}'")

    def assign_var(
        vnm: str,
        expr_ssa: str,
        expr_ty: str,
        env: dict[str, tuple[str, str]],
        emitted: list[str],
        lineno: int,
    ) -> None:
        slot_ty = var_types[vnm]
        if expr_ty == slot_ty:
            env[vnm] = (expr_ssa, slot_ty)
            return
        t = fresh("slot")
        if expr_ty == "w" and slot_ty == "l":
            emitted.append(f"    %{t} =l zext %{expr_ssa}")
        elif expr_ty == "l" and slot_ty == "w":
            emitted.append(f"    %{t} =w trunc %{expr_ssa}")
        else:
            raise FrontendError(f".qbe line {lineno}: incompatible assignment to %{vnm}")
        env[vnm] = (t, slot_ty)

    def edge_jump(
        src_lbl: str,
        dst_lbl: str,
        env: dict[str, tuple[str, str]],
        emitted: list[str],
        lineno: int,
    ) -> str:
        if dst_lbl not in block_names:
            raise FrontendError(f".qbe line {lineno}: jump to undefined block '@{dst_lbl}'")
        args_out: list[str] = []
        for sv_name, sv_ty in state_vars:
            phi_arms = phi_map.get((dst_lbl, sv_name))
            if phi_arms is not None:
                chosen = next((op for pred, op in phi_arms if pred == src_lbl), None)
                if chosen is None:
                    raise FrontendError(
                        f".qbe line {lineno}: @{dst_lbl} phi for %{sv_name} "
                        f"missing incoming arm for @{src_lbl}"
                    )
                args_out.append(coerce_operand(chosen, sv_ty, env, emitted, lineno))
            else:
                args_out.append(f"%{env[sv_name][0]}")
        joined = ", ".join(args_out)
        return f"jmp @blk_{dst_lbl}({joined})" if args_out else f"jmp @blk_{dst_lbl}"

    rendered_blocks: list[str] = []
    for idx, (b_lbl, b_lineno, stmts) in enumerate(blocks):
        env: dict[str, tuple[str, str]] = {}
        b_params: list[str] = []
        for sv_name, sv_ty in state_vars:
            bp = f"bp_{idx}_{sv_name}"
            env[sv_name] = (bp, sv_ty)
            b_params.append(f"%{bp}:{sv_ty}")
        emitted: list[str] = []
        terminated = False

        for s_idx, (lineno, stmt) in enumerate(stmts):
            if terminated:
                break
            if stmt == "hlt":
                emitted.append("    hlt")
                terminated = True
                continue
            if stmt == "ret" or stmt.startswith(("ret ", "ret\t")):
                arg_part = stmt[3:].strip()
                if ret_ty is None:
                    emitted.append("    ret")
                else:
                    if not arg_part:
                        raise FrontendError(f".qbe line {lineno}: missing return value in ${name}")
                    rop = coerce_operand(
                        arg_part, _norm_qbe_scalar_ty(ret_ty, lineno), env, emitted, lineno
                    )
                    emitted.append(f"    ret {rop}")
                terminated = True
                continue
            if stmt.startswith(("jmp ", "jmp\t")):
                target_raw = stmt[3:].strip()
                if not target_raw.startswith("@"):
                    raise FrontendError(f".qbe line {lineno}: jmp expects @label")
                emitted.append(
                    f"    {edge_jump(b_lbl, _sanitize_ident(target_raw[1:]), env, emitted, lineno)}"
                )
                terminated = True
                continue
            if stmt.startswith(("jnz ", "jnz\t")):
                j_parts = _split_top_commas(stmt[3:].strip())
                if len(j_parts) != 3 or not (
                    j_parts[1].startswith("@") and j_parts[2].startswith("@")
                ):
                    raise FrontendError(
                        f".qbe line {lineno}: jnz expects 'cond, @true, @false'"
                    )
                cond_tok = j_parts[0]
                cond_ty = "w"
                if cond_tok.startswith("%"):
                    cnm = _sanitize_ident(cond_tok[1:])
                    if cnm in env:
                        cond_ty = env[cnm][1]
                cop = coerce_operand(cond_tok, cond_ty, env, emitted, lineno)
                cb = fresh("jcond")
                cmp_op = "cnel" if cond_ty == "l" else "cnew"
                emitted.append(f"    %{cb} =b {cmp_op} {cop}, 0:{cond_ty}")
                t_pre: list[str] = []
                f_pre: list[str] = []
                t_jmp = edge_jump(b_lbl, _sanitize_ident(j_parts[1][1:]), env, t_pre, lineno)
                f_jmp = edge_jump(b_lbl, _sanitize_ident(j_parts[2][1:]), env, f_pre, lineno)
                t_body = "; ".join([*(s.strip() for s in t_pre), t_jmp])
                f_body = "; ".join([*(s.strip() for s in f_pre), f_jmp])
                emitted.append(f"    jnz %{cb}, {{ {t_body} }}, {{ {f_body} }}")
                terminated = True
                continue

            op_head = stmt.split(None, 1)[0]
            if op_head in _QBE_STORE_TYS:
                sty = _QBE_STORE_TYS[op_head]
                s_args = _split_top_commas(stmt[len(op_head) :].strip())
                if len(s_args) != 2:
                    raise FrontendError(f".qbe line {lineno}: {op_head} expects 'val, addr'")
                if sty in ("w", "l"):
                    vop = coerce_operand(s_args[0], sty, env, emitted, lineno)
                else:
                    wop = coerce_operand(s_args[0], "w", env, emitted, lineno)
                    tr = fresh("strunc")
                    emitted.append(f"    %{tr} ={sty} trunc {wop}")
                    vop = f"%{tr}"
                aop = coerce_operand(s_args[1], "l", env, emitted, lineno)
                emitted.append(f"    store {sty} {vop}, {aop}")
            elif stmt.startswith(("call ", "call\t")):
                m_vc = re.match(r"^call\s+\$([A-Za-z0-9_.$]+)\s*\((.*)\)\s*$", stmt)
                if not m_vc:
                    raise FrontendError(f".qbe line {lineno}: malformed call '{stmt}'")
                cargs = _parse_qbe_call_args(
                    m_vc.group(2), env, emitted, coerce_operand, lineno
                )
                emitted.append(f"    call ${m_vc.group(1)}({', '.join(cargs)})")
            else:
                m_asgn = re.match(r"^%(\S+)\s*=([A-Za-z0-9]+)\s+(.*)$", stmt)
                if not m_asgn:
                    raise FrontendError(
                        f".qbe line {lineno}: unrecognized QBE statement '{stmt}'"
                    )
                vnm = _sanitize_ident(m_asgn.group(1))
                dst_ty = _norm_qbe_scalar_ty(m_asgn.group(2), lineno)
                rhs = m_asgn.group(3).strip()
                if not rhs.startswith(("phi ", "phi\t")):
                    _emit_qbe_rhs_assign(
                        vnm, dst_ty, rhs, env, emitted, fresh, coerce_operand, assign_var, lineno
                    )

            if s_idx + 1 == len(stmts) and not terminated and idx + 1 < len(blocks):
                nxt_lbl = blocks[idx + 1][0]
                emitted.append(f"    {edge_jump(b_lbl, nxt_lbl, env, emitted, lineno)}")
                terminated = True

        if not terminated:
            if idx + 1 < len(blocks):
                nxt_lbl = blocks[idx + 1][0]
                emitted.append(f"    {edge_jump(b_lbl, nxt_lbl, env, emitted, b_lineno)}")
            else:
                raise FrontendError(
                    f".qbe line {b_lineno}: block @{b_lbl} in ${name} lacks a terminator"
                )

        hdr = f"  @blk_{b_lbl}({', '.join(b_params)}) {{" if b_params else f"  @blk_{b_lbl} {{"
        rendered_blocks.append("\n".join([hdr, *emitted, "  }"]))

    param_sig = ", ".join(f"%{p}:{t}" for p, t in params)
    ret_sig = f" -> {_norm_qbe_scalar_ty(ret_ty, hdr_lineno)}" if ret_ty else " -> ()"
    entry_args = [f"%{p}" for p, _ in params] + [f"0:{var_types[v]}" for v in non_param_vars]
    entry_lbl = blocks[0][0]
    entry_jmp = (
        f"jmp @blk_{entry_lbl}({', '.join(entry_args)})"
        if entry_args
        else f"jmp @blk_{entry_lbl}"
    )
    return "\n".join([
        f"tqbe ${name}({param_sig}){ret_sig} {{",
        *rendered_blocks,
        f"  {{ {entry_jmp} }}",
        "}",
    ])


def _emit_qbe_rhs_assign(
    vnm: str,
    dst_ty: str,
    rhs: str,
    env: dict[str, tuple[str, str]],
    emitted: list[str],
    fresh: Any,
    coerce_operand: Any,
    assign_var: Any,
    lineno: int,
) -> None:
    if rhs.startswith(("call ", "call\t")):
        m_c = re.match(r"^call\s+\$([A-Za-z0-9_.$]+)\s*\((.*)\)\s*$", rhs)
        if not m_c:
            raise FrontendError(f".qbe line {lineno}: malformed call '{rhs}'")
        cargs = _parse_qbe_call_args(m_c.group(2), env, emitted, coerce_operand, lineno)
        out_ssa = fresh("call")
        emitted.append(f"    %{out_ssa} ={dst_ty} call ${m_c.group(1)}({', '.join(cargs)})")
        assign_var(vnm, out_ssa, dst_ty, env, emitted, lineno)
        return

    parts = rhs.split(None, 1)
    op = parts[0]
    rest = parts[1].strip() if len(parts) > 1 else ""
    raw_args = _split_top_commas(rest) if rest else []

    if op in ("copy", "neg"):
        if len(raw_args) != 1:
            raise FrontendError(f".qbe line {lineno}: {op} expects 1 operand")
        a0 = coerce_operand(raw_args[0], dst_ty, env, emitted, lineno)
        out_ssa = fresh(op)
        emitted.append(f"    %{out_ssa} ={dst_ty} {op} {a0}")
        assign_var(vnm, out_ssa, dst_ty, env, emitted, lineno)
    elif op in _QBE_BIN_OPS:
        if len(raw_args) != 2:
            raise FrontendError(f".qbe line {lineno}: {op} expects 2 operands")
        a0 = coerce_operand(raw_args[0], dst_ty, env, emitted, lineno)
        a1 = coerce_operand(raw_args[1], dst_ty, env, emitted, lineno)
        out_ssa = fresh(op)
        emitted.append(f"    %{out_ssa} ={dst_ty} {_QBE_BIN_OPS[op]} {a0}, {a1}")
        assign_var(vnm, out_ssa, dst_ty, env, emitted, lineno)
    elif op in _QBE_CMP_OPS:
        if len(raw_args) != 2:
            raise FrontendError(f".qbe line {lineno}: {op} expects 2 operands")
        cmp_ty = "l" if op.endswith("l") else "w"
        a0 = coerce_operand(raw_args[0], cmp_ty, env, emitted, lineno)
        a1 = coerce_operand(raw_args[1], cmp_ty, env, emitted, lineno)
        cb = fresh("cmpb")
        out_ssa = fresh("cmp")
        emitted.append(f"    %{cb} =b {op} {a0}, {a1}")
        emitted.append(f"    %{out_ssa} ={dst_ty} ofBool %{cb}")
        assign_var(vnm, out_ssa, dst_ty, env, emitted, lineno)
    elif op in _QBE_EXT_SPECS:
        if len(raw_args) != 1:
            raise FrontendError(f".qbe line {lineno}: {op} expects 1 operand")
        src_w_ty, ext_op = _QBE_EXT_SPECS[op]
        w0 = coerce_operand(raw_args[0], "w", env, emitted, lineno)
        if src_w_ty != "w":
            tr = fresh("etrunc")
            emitted.append(f"    %{tr} ={src_w_ty} trunc {w0}")
            src_ref = f"%{tr}"
        else:
            src_ref = w0
        out_ssa = fresh(op)
        if src_w_ty == "w" and dst_ty == "w":
            emitted.append(f"    %{out_ssa} =w copy {src_ref}")
        else:
            emitted.append(f"    %{out_ssa} ={dst_ty} {ext_op} {src_ref}")
        assign_var(vnm, out_ssa, dst_ty, env, emitted, lineno)
    elif op in _QBE_LOAD_SPECS:
        if len(raw_args) != 1:
            raise FrontendError(f".qbe line {lineno}: {op} expects 1 address")
        mem_ty, ext_kind = _QBE_LOAD_SPECS[op]
        aop = coerce_operand(raw_args[0], "l", env, emitted, lineno)
        raw_ld = fresh("ld")
        emitted.append(f"    %{raw_ld} ={mem_ty} load {aop}")
        if mem_ty == dst_ty:
            out_ssa = raw_ld
        elif mem_ty == "l" and dst_ty == "w":
            out_ssa = fresh("ldtr")
            emitted.append(f"    %{out_ssa} =w trunc %{raw_ld}")
        else:
            out_ssa = fresh("ldext")
            emitted.append(f"    %{out_ssa} ={dst_ty} {ext_kind or 'zext'} %{raw_ld}")
        assign_var(vnm, out_ssa, dst_ty, env, emitted, lineno)
    else:
        raise FrontendError(f".qbe line {lineno}: unsupported QBE opcode '{op}'")


def parse_qbe_file_to_tqbe_exprs(src: str) -> list[str]:
    """Parse either stock QBE (`function ...`) or `tqbe` (`$fn(...) { ... }`) into `Fn` terms."""
    cleaned = _strip_qbe_comments(src)
    if not cleaned:
        raise FrontendError(".qbe input file is empty")

    if any(_STOCK_FN_HEADER_RE.match(ln) for _, ln in cleaned):
        exprs: list[str] = []
        i = 0
        n = len(cleaned)
        while i < n:
            lineno, line = cleaned[i]
            m = _STOCK_FN_HEADER_RE.match(line)
            if not m:
                raise FrontendError(
                    f".qbe line {lineno}: expected 'function [w|l] $name(...) {{', got '{line}'"
                )
            ret_ty, fn_name, params_raw = m.group(1), m.group(2), m.group(3)
            i += 1
            body: list[tuple[int, str]] = []
            closed = False
            while i < n:
                b_lineno, b_line = cleaned[i]
                i += 1
                if b_line == "}":
                    closed = True
                    break
                body.append((b_lineno, b_line))
            if not closed:
                raise FrontendError(
                    f".qbe line {lineno}: unclosed function '${fn_name}' (missing '}}')"
                )
            exprs.append(_convert_one_stock_qbe_fn(fn_name, ret_ty, params_raw, body, lineno))
        return exprs

    stripped = re.sub(r"--[^\n]*", "", src)
    chunks: list[str] = []
    cur: list[str] = []
    depth = 0
    seen_brace = False
    for ch in stripped:
        cur.append(ch)
        if ch == "{":
            depth += 1
            seen_brace = True
        elif ch == "}":
            depth -= 1
            if depth < 0:
                raise FrontendError(".qbe syntax error: unexpected closing '}'")
            if seen_brace and depth == 0:
                chunk = "".join(cur).strip()
                if chunk:
                    chunks.append(chunk)
                cur = []
                seen_brace = False
    if depth != 0:
        raise FrontendError(".qbe syntax error: unbalanced '{' in tqbe input")
    rem = "".join(cur).strip()
    if rem:
        raise FrontendError(f".qbe syntax error: trailing text '{rem[:60]}'")
    if not chunks:
        raise FrontendError(".qbe syntax error: no function definitions found")

    normalized: list[str] = []
    for chunk in chunks:
        if not _TQBE_FN_START_RE.match(chunk):
            raise FrontendError(
                f".qbe syntax error: expected '$name(...) -> ty {{ ... }}' or "
                f"'function ...', got '{chunk.splitlines()[0][:60]}'"
            )
        normalized.append(chunk if chunk.startswith("tqbe") else f"tqbe {chunk}")
    return normalized


def collect_c0_headers(c0_path: Path, include_dirs: list[Path]) -> dict[str, str]:
    """Recursively collect local `#include "..."` files (excluding `c0.h`) for `parseC0`."""
    search_dirs = [c0_path.parent, *include_dirs]
    headers: dict[str, str] = {}
    queue: list[str] = [c0_path.read_text(encoding="utf-8")]
    while queue:
        src = queue.pop()
        for line in src.splitlines():
            m = _C0_INCLUDE_RE.match(line)
            if not m:
                continue
            hname = m.group(1)
            if hname == "c0.h" or hname.endswith("/c0.h") or hname in headers:
                continue
            for sdir in search_dirs:
                cand = (sdir / hname).resolve()
                if cand.is_file():
                    htxt = cand.read_text(encoding="utf-8")
                    headers[hname] = htxt
                    queue.append(htxt)
                    break
    return headers
