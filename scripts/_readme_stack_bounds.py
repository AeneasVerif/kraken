"""Stack-bound extraction and README/manifest/Nv-docstring checks for check_readme_claims.py."""

from __future__ import annotations

import re
import sys
from pathlib import Path
from typing import Any

_SCRIPTS_DIR = Path(__file__).resolve().parent
if str(_SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(_SCRIPTS_DIR))

from _lean_lexer import strip_lean_code_checked as strip_lean_comments_and_strings_checked  # noqa: E402

_FENCE_RE = re.compile(r"^(`{3,}|~{3,})")


def _get_stripped_lean(
    path: Path,
    stripped_cache: dict[Path, tuple[str, str, str | None]] | None,
) -> tuple[str, str, str | None]:
    if stripped_cache is not None:
        hit = stripped_cache.get(path)
        if hit is not None:
            return hit
    raw = path.read_text(encoding="utf-8")
    stripped, unclosed_err = strip_lean_comments_and_strings_checked(raw)
    res = (raw, stripped, unclosed_err)
    if stripped_cache is not None:
        stripped_cache[path] = res
    return res


def _iter_readme_lines_outside_fences(text: str) -> list[tuple[int, str]]:
    """Return 1-based (lineno, line) pairs outside fenced markdown code blocks."""
    if "```" not in text and "~~~" not in text:
        return list(enumerate(text.splitlines(), 1))
    result: list[tuple[int, str]] = []
    in_fence = False
    fence_char = ""
    fence_len = 0
    for lineno, line in enumerate(text.splitlines(), 1):
        stripped = line.lstrip()
        if stripped and stripped[0] in ("`", "~"):
            m = _FENCE_RE.match(stripped)
            if m:
                marker = m.group(1)
                if not in_fence:
                    in_fence = True
                    fence_char = marker[0]
                    fence_len = len(marker)
                elif marker[0] == fence_char and len(marker) >= fence_len:
                    if not stripped[len(marker):].strip():
                        in_fence = False
                continue
        if not in_fence:
            result.append((lineno, line))
    return result


_DUAL_STACK_RE = re.compile(
    r"`?(?:≤\s*)?([0-9][0-9,]*)\s*B`?(?:\s+x86-64)?\s*/\s*"
    r"`?(?:≤\s*)?([0-9][0-9,]*)\s*B`?(?:\s+Arm64)?(?:\s+(?:host|guest))?\s+stack"
)
_PREFIX_DUAL_STACK_RE = re.compile(
    r"(?:(?:host|guest)\s+)?stack\s+`?(?:≤\s*)?([0-9][0-9,]*)`?\s*B`?"
    r"(?:\s*\(x(?:86-)?64\)|\s+x(?:86-)?64)?\s*/\s*"
    r"`?(?:≤\s*)?([0-9][0-9,]*)`?\s*B`?"
    r"(?:\s*\(arm64\)|\s+arm64)?",
    re.IGNORECASE,
)
_SINGLE_STACK_RE = re.compile(r"`?(?:≤\s*)?([0-9][0-9,]*)\s*B`?(?:\s+(?:host|guest))?\s+stack")
_EXACT_SINGLE_STACK_RE = re.compile(
    r"(`?[≤<≥>]?\s*`?)([0-9][0-9,]*)\s*B`?(?:\s+host)?\s+stack"
)
_CLAIMS_BOUND_THEOREM_RE = re.compile(
    r"theorem\s+(\S*(?:entry_bound|bound_eq)\S*)\s*:(?:(?!:=)[\s\S])*?=\s*(\d+)\s*:=",
    re.S,
)
_CLAIMS_GUEST_BOUND_THEOREM_RE = re.compile(
    r"theorem\s+(\S*(?:stack_bound|GuestBound_def)\S*)\s*:(?:(?!:=)[\s\S])*?=\s*(\d+)\s*:=",
    re.S,
)
_CLAIMS_BOUNDS_LE_THEOREM_RE = re.compile(
    r"theorem\s+(\S*bounds_le\S*)\s*:(?:(?!:=)[\s\S])*?Nat\.ble\s+\S+\.2\s+(\d+)\s*\)\s*=\s*true\s*:=",
    re.S,
)
_CLAIMS_BOUND_LE_THEOREM_RE = re.compile(
    r"theorem\s+(\S*bound_le\S*)\s*:(?:(?!:=)[\s\S])*?(?:≤|<=)\s*(\d+)\s*:=",
    re.S,
)
_MANIFEST_STACK_VERDICT_RE = re.compile(r"^stack_bound_(\d+)$")
_MANIFEST_NOTE_STACK_RE = re.compile(
    r"(?P<le>(?:<=|≤)\s*)?(?P<n1>[0-9][0-9,]*)\s*B\s+(?:(?:host|guest)\s+)?stack"
    r"|entry_bound\s*=\s*(?P<n2>[0-9][0-9,]*)\s*B"
)
_CLAIMS_ARCH_FILE_RE = re.compile(r"^LeanQbe/Claims/(X64|Arm64)/([^/]+)\.lean$")
_DOC_COMMENT_RE = re.compile(r"/-[-!][\s\S]*?-/", re.S)
_NV_EXACT_BOUND_DOC_RE = re.compile(
    r"(?:exact\s+(?:[A-Za-z0-9_-]+\s+){0,3}bound\s*(?:\(\s*)?`?(?P<n1>[0-9][0-9,]*)`?"
    r"|entry_bound\s*=\s*`?(?P<n2>[0-9][0-9,]*)`?"
    r"|(?P<le>(?:≤|<=)\s*)?`?(?P<n3>[0-9][0-9,]*)\s*B`?(?:\s+[A-Za-z0-9_-]+)?\s+stack)",
    re.IGNORECASE,
)



def _extract_claims_stack_bounds_detailed(
    root: Path,
    *,
    _stripped_cache: dict[Path, tuple[str, str, str | None]] | None = None,
) -> tuple[dict[tuple[str, str], int], set[tuple[str, str]], dict[tuple[str, str], int]]:
    """Extract `(primary_bounds, le_only_keys, host_le_bounds)` from LeanQbe/Claims/{X64,Arm64}."""
    bounds: dict[tuple[str, str], int] = {}
    le_only: set[tuple[str, str]] = set()
    le_bounds: dict[tuple[str, str], int] = {}
    for arch in ("X64", "Arm64"):
        arch_dir = root / "LeanQbe" / "Claims" / arch
        if not arch_dir.is_dir():
            continue
        for lean_file in sorted(arch_dir.glob("*.lean")):
            _, txt, _ = _get_stripped_lean(lean_file, _stripped_cache)
            key = (arch, lean_file.stem)
            for m in _CLAIMS_BOUNDS_LE_THEOREM_RE.finditer(txt):
                le_bounds[key] = int(m.group(2))
            if key not in le_bounds:
                for m in _CLAIMS_BOUND_LE_THEOREM_RE.finditer(txt):
                    le_bounds[key] = int(m.group(2))
                    break
            for m in _CLAIMS_BOUND_THEOREM_RE.finditer(txt):
                bounds[key] = int(m.group(2))
                break
            if key not in bounds:
                for m in _CLAIMS_GUEST_BOUND_THEOREM_RE.finditer(txt):
                    bounds[key] = int(m.group(2))
                    break
            if key not in bounds and key in le_bounds:
                bounds[key] = le_bounds[key]
                le_only.add(key)
    return bounds, le_only, le_bounds


def _extract_claims_stack_bounds(
    root: Path,
    *,
    _stripped_cache: dict[Path, tuple[str, str, str | None]] | None = None,
) -> dict[tuple[str, str], int]:
    """Extract `(arch_dir, module_stem) -> bound_bytes` from LeanQbe/Claims/{X64,Arm64}."""
    return _extract_claims_stack_bounds_detailed(root, _stripped_cache=_stripped_cache)[0]


def _scope_stack_line(mod_stem: str, line: str) -> str | None:
    """Return the slice of `line` relevant to `mod_stem`, or None if `mod_stem` is absent."""
    if mod_stem == "Cec" and ("CecFrontDoor" in line or "CecHybrid" in line):
        m_plain = re.search(
            r"(?<![A-Za-z])(?:cecCert|Claims/X64/Cec\.lean|Claims/Arm64/Cec\.lean)", line
        )
        if not m_plain:
            return None
        if "CecHybrid" in line:
            m_hyb = re.search(r"\b(?:CecHybrid|Hybrid)\b", line[m_plain.end() :])
            if m_hyb:
                return line[: m_plain.end() + m_hyb.start()]
        return line
    if mod_stem == "CecHybridGuest":
        m_guest = re.search(
            r"\bWasmGuest\b(?:(?!\bWasmGuest\b)[^\n|])*?guest\s+stack", line
        )
        if m_guest:
            return line[m_guest.start() : m_guest.end()]
        if re.search(r"\bCecHybridGuest\b|Claims/(?:X64|Arm64)/CecHybridGuest\.lean", line):
            return line
        return None
    if mod_stem == "Bitblast" and ("BitblastArisca" in line or "baCert" in line):
        if not re.search(r"\bkbCert\b|Claims/(?:X64|Arm64)/Bitblast\.lean", line):
            return None
    if mod_stem == "Arisca" and ("AriscaWasm" in line or "WasmGuest" in line):
        if not re.search(r"Claims/(?:X64|Arm64)/Arisca\.lean", line):
            return None
        m_ar = re.search(r"(?:C0 checker|arisca_check_bytes)[^\n|]*?stack", line)
        return line[m_ar.start() : m_ar.end()] if m_ar else line
    if not re.search(
        rf"\b{re.escape(mod_stem)}\b|Claims/(?:X64|Arm64)/{re.escape(mod_stem)}\.lean", line
    ):
        return None
    if mod_stem == "BitblastArisca":
        m_host = re.search(r"\b(?:BitblastArisca|baCert)\b[^\n|]*?host\s+stack", line)
        if m_host:
            return line[m_host.start() : m_host.end()]
        m_guest = re.search(r"\bguest\b", line)
        return line[: m_guest.start()] if m_guest else line
    if mod_stem == "AriscaWasm":
        m_guest = re.search(
            r"\bWasmGuest\b(?:(?!\bWasmGuest\b)[^\n|])*?guest\s+stack", line
        )
        if m_guest:
            return line[m_guest.start() : m_guest.end()]
        if re.search(r"Claims/(?:X64|Arm64)/AriscaWasm\.lean", line) and re.search(
            r"\bguest\s+stack\b", line
        ):
            return line
        return None
    if mod_stem == "CecHybrid":
        out = line
        m_cec = re.search(
            r"(?<![A-Za-z])(?:cecCert|Claims/(?:X64|Arm64)/Cec\.lean)", out
        )
        if m_cec:
            m_hyb = re.search(r"\b(?:CecHybrid|Hybrid)\b", out[m_cec.end() :])
            if m_hyb:
                out = out[m_cec.end() + m_hyb.start() :]
        if "CecHybridGuest" in out or "WasmGuest" in out:
            m_guest = re.search(r"\b(?:WasmGuest|CecHybridGuest)\b", out)
            if m_guest:
                out = out[: m_guest.start()]
        return out
    if mod_stem == "CecFrontDoor" and "CecFrontDoor19" in line:
        m_fd = re.search(r"\bCecFrontDoor\b[^\n|]*?stack", line)
        if m_fd:
            end_pos = m_fd.end()
            m_fd19 = re.search(r"\bCecFrontDoor19\b", line[m_fd.start() : end_pos])
            if m_fd19:
                return line[m_fd.start() : m_fd.start() + m_fd19.start()]
            return line[m_fd.start() : end_pos]
        return line
    if mod_stem == "CecFrontDoor19" and re.search(r"\bCecFrontDoor\b", line):
        m_fd19 = re.search(r"\bCecFrontDoor19\b[^\n|]*?stack", line)
        if m_fd19:
            return line[m_fd19.start() : m_fd19.end()]
        return None
    if mod_stem == "AigerWitness" and "AigerBmc" in line:
        m_wit = re.search(r"\b(?:safety-witness|AigerWitness)\b[^\n|]*?stack", line)
        if m_wit:
            seg = line[m_wit.start() : m_wit.end()]
            m_bmc = re.search(r"\b(?:AigerBmc|bounded model checker)\b", seg)
            return seg[: m_bmc.start()] if m_bmc else seg
        return None
    if mod_stem == "AigerBmc" and "AigerWitness" in line:
        m_bmc2 = re.search(r"\bAigerBmc\b[^\n|]*?stack", line)
        if m_bmc2:
            return line[m_bmc2.start() : m_bmc2.end()]
        m_bmc = re.search(r"\bbounded model checker\b[^\n|]*?stack", line)
        if m_bmc:
            return line[m_bmc.start() : m_bmc.end()]
        return None
    return line


def check_manifest_stack_bounds(
    root: Path,
    claims: list[dict[str, Any]],
    *,
    _stripped_cache: dict[Path, tuple[str, str, str | None]] | None = None,
) -> list[str]:
    """Check 9b: Verify `stack_bound_<N>` verdicts & prose stack notes in docs/claims.d/*.json."""
    claims_bounds, le_only, _ = _extract_claims_stack_bounds_detailed(
        root, _stripped_cache=_stripped_cache
    )
    if not claims_bounds:
        return []
    errors: list[str] = []
    for claim in claims:
        rel_file = str(claim.get("file", ""))
        m_file = _CLAIMS_ARCH_FILE_RE.match(rel_file)
        if not m_file:
            continue
        arch, stem = m_file.group(1), m_file.group(2)
        cid = str(claim.get("id", "<unknown>"))
        eff_stem = "Arisca" if (stem == "ByteSem" and cid.startswith("arisca_")) else stem
        key = (arch, eff_stem)
        if key not in claims_bounds:
            continue
        expected = claims_bounds[key]
        is_le_only = key in le_only
        for verdict in claim.get("verdicts", []) or []:
            m_v = _MANIFEST_STACK_VERDICT_RE.match(str(verdict))
            if not m_v:
                continue
            actual = int(m_v.group(1))
            if actual != expected:
                errors.append(
                    f"claim '{cid}' ({rel_file}): verdict '{verdict}' != "
                    f"Claims/{key[0]}/{key[1]}.lean stack bound {expected}"
                )
        notes = str(claim.get("notes", "") or "")
        if "stack" in notes or "entry_bound" in notes:
            # Skip multi-entry `--plain` claims whose notes cite `fullCfgCert` dual bounds.
            if cid.endswith("_plain"):
                continue
            for m_n in _MANIFEST_NOTE_STACK_RE.finditer(notes):
                is_le_note = bool(m_n.group("le"))
                actual = int((m_n.group("n1") or m_n.group("n2")).replace(",", ""))
                if is_le_note:
                    if is_le_only:
                        if actual != expected:
                            errors.append(
                                f"claim '{cid}' ({rel_file}): notes '{m_n.group(0)}' != "
                                f"Claims/{key[0]}/{key[1]}.lean stack bound <= {expected}"
                            )
                    elif actual < expected:
                        errors.append(
                            f"claim '{cid}' ({rel_file}): notes '{m_n.group(0)}' under-claims "
                            f"Claims/{key[0]}/{key[1]}.lean exact stack bound {expected}"
                        )
                else:
                    if actual != expected:
                        errors.append(
                            f"claim '{cid}' ({rel_file}): notes '{m_n.group(0)}' != "
                            f"Claims/{key[0]}/{key[1]}.lean stack bound {expected}"
                        )
    return errors


def check_claims_nv_docstrings(
    root: Path,
    *,
    _stripped_cache: dict[Path, tuple[str, str, str | None]] | None = None,
) -> list[str]:
    """Check 9c: Verify `LeanQbe/Claims/{X64,Arm64}/*Nv.lean` docstrings match base `entry_bound`."""
    claims_bounds, le_only, _ = _extract_claims_stack_bounds_detailed(
        root, _stripped_cache=_stripped_cache
    )
    if not claims_bounds:
        return []
    errors: list[str] = []
    for arch in ("X64", "Arm64"):
        arch_dir = root / "LeanQbe" / "Claims" / arch
        if not arch_dir.is_dir():
            continue
        for nv_file in sorted(arch_dir.glob("*Nv.lean")):
            base_stem = nv_file.stem[:-2]
            key = (arch, base_stem)
            if key not in claims_bounds or key in le_only:
                continue
            expected = claims_bounds[key]
            raw, _, _ = _get_stripped_lean(nv_file, _stripped_cache)
            rel_nv = nv_file.relative_to(root)
            for m_doc in _DOC_COMMENT_RE.finditer(raw):
                doc_text = m_doc.group(0)
                doc_start_line = raw.count("\n", 0, m_doc.start()) + 1
                for m_b in _NV_EXACT_BOUND_DOC_RE.finditer(doc_text):
                    if m_b.group("le"):
                        continue
                    num_s = m_b.group("n1") or m_b.group("n2") or m_b.group("n3")
                    if not num_s:
                        continue
                    got = int(num_s.replace(",", ""))
                    if got != expected:
                        lineno = doc_start_line + doc_text.count("\n", 0, m_b.start())
                        errors.append(
                            f"{rel_nv}:{lineno}: stale docstring exact bound {got} != "
                            f"Claims/{arch}/{base_stem}.lean proved bound {expected}"
                        )
    return errors


def _iter_readme_stack_blocks(readme_text: str) -> list[tuple[int, str, list[tuple[int, int]]]]:
    """Group bullet continuations into logical blocks while keeping tables/headings per line.

    Returns `(first_lineno, joined_text, [(char_offset, lineno), ...])` for each block.
    """
    blocks: list[tuple[int, str, list[tuple[int, int]]]] = []
    cur_lines: list[tuple[int, str]] = []
    cur_bullet_indent = -1

    def _flush() -> None:
        nonlocal cur_bullet_indent
        if not cur_lines:
            return
        parts: list[str] = []
        offsets: list[tuple[int, int]] = []
        pos = 0
        for lno, txt in cur_lines:
            if parts:
                pos += 1
            offsets.append((pos, lno))
            parts.append(txt)
            pos += len(txt)
        blocks.append((cur_lines[0][0], " ".join(parts), offsets))
        cur_lines.clear()
        cur_bullet_indent = -1

    for lineno, line in _iter_readme_lines_outside_fences(readme_text):
        stripped = line.strip()
        indent = len(line) - len(line.lstrip())
        if not stripped or stripped.startswith("#") or stripped.startswith("|"):
            _flush()
            if stripped:
                blocks.append((lineno, stripped, [(0, lineno)]))
            continue
        m_li = re.match(r"^(\s*)[-*]\s+(.*)$", line)
        if m_li is not None:
            _flush()
            cur_bullet_indent = len(m_li.group(1))
            cur_lines.append((lineno, stripped))
            continue
        if cur_lines and indent > cur_bullet_indent:
            cur_lines.append((lineno, stripped))
            continue
        _flush()
        blocks.append((lineno, stripped, [(0, lineno)]))
    _flush()
    return blocks


def _offset_to_lineno(offsets: list[tuple[int, int]], pos: int) -> int:
    lno = offsets[0][1]
    for off, ln in offsets:
        if off <= pos:
            lno = ln
        else:
            break
    return lno


def check_readme_stack_bounds(
    root: Path,
    readme_path: Path,
    readme_text: str,
    *,
    _stripped_cache: dict[Path, tuple[str, str, str | None]] | None = None,
) -> list[str]:
    """Check 9: Verify README/docs stack bounds match proved bounds in LeanQbe/Claims/."""
    claims_bounds, le_only, le_bounds = _extract_claims_stack_bounds_detailed(
        root, _stripped_cache=_stripped_cache
    )
    if not claims_bounds:
        return []
    errors: list[str] = []
    rel_readme = readme_path.relative_to(root)
    dual_specs = (
        ("KissatFidelity", "KissatFidelity"),
        ("Arisca", "Arisca"),
        ("AriscaWasm", "AriscaWasm"),
        ("Bitblast", "Bitblast"),
        ("BitblastArisca", "BitblastArisca"),
        ("CecFrontDoor", "CecFrontDoor"),
        ("CecFrontDoor19", "CecFrontDoor19"),
        ("Vibesat", "Vibesat"),
        ("VibesatClosed", "VibesatClosed"),
        ("WasmSfi", "WasmSfi"),
        ("WasmSfiBulk", "WasmSfiBulk"),
        ("Cec", "Cec"),
        ("CecHybrid", "CecHybrid"),
        ("CecHybridGuest", "CecHybridGuest"),
        ("AigerWitness", "AigerWitness"),
        ("AigerBmc", "AigerBmc"),
        ("LcnfRuntimeCore", "LcnfRuntimeCore"),
    )
    stack_col_idx: int | None = None
    prev_table_cells: list[str] | None = None
    _table_dual_re = re.compile(
        r"`?(?:≤\s*)?([0-9][0-9,]*)\s*B`?(?:\s*\(?(?:x(?:86-)?64)\)?|\s+x(?:86-)?64)?\s*/\s*"
        r"`?(?:≤\s*)?([0-9][0-9,]*)\s*B`?(?:\s*\(?(?:arm64|aarch64)\)?|\s+(?:arm64|aarch64))?",
        re.IGNORECASE,
    )
    _table_single_re = re.compile(r"(`?[≤<≥>]?\s*`?)([0-9][0-9,]*)\s*B`?")
    for _start_ln, block_text, offsets in _iter_readme_stack_blocks(readme_text):
        is_table_row = block_text.startswith("|")
        if not is_table_row:
            stack_col_idx = None
            prev_table_cells = None
        else:
            cells = [c.strip() for c in block_text.strip("|").split("|")]
            if cells and all(re.fullmatch(r":?-{2,}:?", c) for c in cells if c):
                if prev_table_cells is not None:
                    stack_col_idx = next(
                        (i for i, c in enumerate(prev_table_cells) if "stack" in c.lower()),
                        None,
                    )
                prev_table_cells = None
                continue
            prev_table_cells = cells
        has_stack_col = is_table_row and stack_col_idx is not None
        if "stack" not in block_text and not has_stack_col:
            continue

        for mod_stem, label in dual_specs:
            x64_exp = claims_bounds.get(("X64", mod_stem))
            arm_exp = claims_bounds.get(("Arm64", mod_stem))
            if x64_exp is None or arm_exp is None:
                continue
            # Also check AriscaWasm's separate host wrapper `≤ 32,768 B stack` bound.
            if mod_stem == "AriscaWasm" and re.search(
                r"\bAriscaWasm\b|Claims/(?:X64|Arm64)/AriscaWasm\.lean", block_text
            ):
                host_x64 = le_bounds.get(("X64", "AriscaWasm"))
                host_arm = le_bounds.get(("Arm64", "AriscaWasm"))
                if host_x64 is not None and host_x64 == host_arm:
                    m_hw = re.search(
                        r"host\s+wrapper\s*\(\s*`?≤\s*([0-9][0-9,]*)\s*B`?\s+stack\s*\)",
                        block_text,
                    )
                    if m_hw:
                        got_hw = int(m_hw.group(1).replace(",", ""))
                        if got_hw != host_x64:
                            ln_hw = _offset_to_lineno(offsets, m_hw.start())
                            errors.append(
                                f"{rel_readme}:{ln_hw}: AriscaWasm host stack bound mismatch: "
                                f"README says <= {got_hw} B, Claims/ has <= {host_x64} B"
                            )

            scan_line = _scope_stack_line(mod_stem, block_text)
            if scan_line is None:
                continue
            scan_base = block_text.find(scan_line)
            if scan_base < 0:
                scan_base = 0
            m_dual = _DUAL_STACK_RE.search(scan_line) or _PREFIX_DUAL_STACK_RE.search(scan_line)
            if m_dual:
                got_x64 = int(m_dual.group(1).replace(",", ""))
                got_arm = int(m_dual.group(2).replace(",", ""))
                if got_x64 != x64_exp or got_arm != arm_exp:
                    lineno = _offset_to_lineno(offsets, scan_base + m_dual.start())
                    errors.append(
                        f"{rel_readme}:{lineno}: {label} stack bound mismatch: README says "
                        f"{got_x64} B / {got_arm} B, Claims/ has {x64_exp} B / {arm_exp} B"
                    )
                continue
            m_x64 = re.search(
                rf"Claims/X64/{re.escape(mod_stem)}\.lean"
                rf"(?:[^\n]{{0,40}}?\(\s*{_SINGLE_STACK_RE.pattern}\s*\)"
                rf"|`?\s*,\s*{_SINGLE_STACK_RE.pattern})",
                scan_line,
            )
            if m_x64:
                got_x64 = int((m_x64.group(1) or m_x64.group(2)).replace(",", ""))
                if got_x64 != x64_exp:
                    lineno = _offset_to_lineno(offsets, scan_base + m_x64.start())
                    errors.append(
                        f"{rel_readme}:{lineno}: X64/{mod_stem} stack bound mismatch: README says "
                        f"{got_x64} B, Claims/ has {x64_exp} B"
                    )
            m_arm = re.search(
                rf"Claims/Arm64/{re.escape(mod_stem)}\.lean"
                rf"(?:[^\n]{{0,40}}?\(\s*{_SINGLE_STACK_RE.pattern}\s*\)"
                rf"|`?\s*,\s*{_SINGLE_STACK_RE.pattern})",
                scan_line,
            )
            if m_arm:
                got_arm = int((m_arm.group(1) or m_arm.group(2)).replace(",", ""))
                if got_arm != arm_exp:
                    lineno = _offset_to_lineno(offsets, scan_base + m_arm.start())
                    errors.append(
                        f"{rel_readme}:{lineno}: Arm64/{mod_stem} stack bound mismatch: README says "
                        f"{got_arm} B, Claims/ has {arm_exp} B"
                    )
            if m_x64 or m_arm:
                continue
            is_le_only = ("X64", mod_stem) in le_only and ("Arm64", mod_stem) in le_only
            if has_stack_col and stack_col_idx is not None:
                if mod_stem == "KissatFidelity" and "--plain" in block_text:
                    continue
                row_cells = [c.strip() for c in block_text.strip("|").split("|")]
                if stack_col_idx < len(row_cells):
                    scell = row_cells[stack_col_idx]
                    td_matches = list(_table_dual_re.finditer(scell))
                    if td_matches:
                        pairs = [
                            (int(m.group(1).replace(",", "")), int(m.group(2).replace(",", "")))
                            for m in td_matches
                        ]
                        if (x64_exp, arm_exp) not in pairs:
                            got_x64, got_arm = pairs[0]
                            errors.append(
                                f"{rel_readme}:{_start_ln}: {label} stack bound mismatch: README "
                                f"says {got_x64} B / {got_arm} B, Claims/ has {x64_exp} B / {arm_exp} B"
                            )
                        continue
                    m_ts = _table_single_re.search(scell)
                    if m_ts and (is_le_only or x64_exp == arm_exp or mod_stem == "CecHybrid"):
                        has_ineq = any(ch in m_ts.group(1) for ch in "≤<≥>")
                        if not (has_ineq and not is_le_only):
                            got = int(m_ts.group(2).replace(",", ""))
                            if got != x64_exp or got != arm_exp:
                                errors.append(
                                    f"{rel_readme}:{_start_ln}: {label} stack bound mismatch: "
                                    f"README says {got} B, Claims/ has {x64_exp} B / {arm_exp} B"
                                )
                            continue
            if x64_exp == arm_exp or mod_stem == "CecHybrid":
                for m_single in _EXACT_SINGLE_STACK_RE.finditer(scan_line):
                    has_ineq = any(ch in m_single.group(1) for ch in "≤<≥>")
                    if has_ineq and not is_le_only:
                        continue
                    got = int(m_single.group(2).replace(",", ""))
                    if got != x64_exp or got != arm_exp:
                        lineno = _offset_to_lineno(offsets, scan_base + m_single.start())
                        errors.append(
                            f"{rel_readme}:{lineno}: {label} stack bound mismatch: README says "
                            f"{got} B, Claims/ has {x64_exp} B / {arm_exp} B"
                        )
    return errors


