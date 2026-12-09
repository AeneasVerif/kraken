#!/usr/bin/env python3
"""Shared Lean 4 module import, comment, and header parsing utilities."""

from __future__ import annotations

import collections
import hashlib
import json
import multiprocessing
import os
import re
import subprocess
import sys
import threading
from concurrent.futures import ProcessPoolExecutor
from collections.abc import Callable, Iterable, Mapping, Sequence
from collections.abc import Set as AbstractSet
from dataclasses import dataclass
from pathlib import Path
from typing import TypeVar

_IDENT_PART_RE_S = r"(?:[A-Za-z_][A-Za-z0-9_']*|«[^«»\n]+»)"
_MOD_IDENT_RE_S = rf"{_IDENT_PART_RE_S}(?:\.{_IDENT_PART_RE_S})*"

IMPORT_LINE_RE = re.compile(
    r"^\s*(?:(public|private)\s+)?(?:(meta)\s+)?import\s+(?:(all)\s+)?"
    rf"({_MOD_IDENT_RE_S})(?:\s+(--.*))?\s*$"
)

IMPORT_RE = IMPORT_LINE_RE

_FAST_SINGLE_IMPORT_RE = re.compile(
    r"^(?:(public|private)\s+)?(?:(meta)\s+)?import\s+(?:(all)\s+)?"
    r"([A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*)$"
)
_HDR_MOD_TOKEN_RE = re.compile(_MOD_IDENT_RE_S)


def normalize_module_ident(raw_mod: str) -> str:
    """Normalize a Lean module identifier by unquoting any `«...»` components."""
    return raw_mod.replace("«", "").replace("»", "") if "«" in raw_mod else raw_mod

DEFAULT_MAX_LOC = 2500
DEFAULT_MAX_COL = 100
DEFAULT_MAX_DECL_LOC = 450
DEFAULT_MAX_PROOF_THM_LOC = DEFAULT_MAX_DECL_LOC

PROOF_SHARD_PREFIXES: tuple[str, ...] = (
    "LeanQbe/T/Examples/Kissat/Proofs/",
    "LeanQbe/T/Examples/Bitblast/Proofs/",
    "LeanQbe/T/Examples/Arisca/Proofs/",
    "LeanQbe/T/Examples/Vibesat/Proofs/",
    "LeanQbe/T/Examples/Cec/Proofs/",
    "LeanQbe/T/Examples/Cec/FrontDoor/Proofs/",
    "LeanQbe/T/Examples/Cec/Bmc/Proofs/",
    "LeanQbe/T/Examples/Cec/Witness/Proofs/",
    "LeanQbe/T/Examples/LratBytes/Proofs/",
    # Legacy singular `Proof/` prefixes retained for guard tests & regression protection.
    "LeanQbe/T/Examples/Kissat/Proof/",
    "LeanQbe/T/Examples/Bitblast/Proof/",
    "LeanQbe/T/Examples/Arisca/Proof/",
)
LOCAL_MODULE_ROOTS: frozenset[str] = frozenset({
    "LeanQbe",
    "LeanQbeAmd64",
    "LeanQbeArm64",
    "LeanQbeBootstrap0",
    "LeanQbeTest",
    "LeanQbeBootstrap0Test",
    "Kraken",
    "KrakenAArch64",
    "LeanQbeBedrock2",
})
HUNK_NEW_RE = re.compile(r"^@@ -\d+(?:,\d+)? \+(\d+)(?:,(\d+))? @@")

BANNED_TOKEN_RE = re.compile(
    r"\b(?:sorry|sorryAx|admit|bv_decide|native_decide|ofReduceBool|ofReduceNat"
    r"|trustCompiler|elabAxiom)\b"
    r"|\+native\b"
    r"|\bnative\s*:=\s*true\b"
)
BANNED_ATTR_RE = re.compile(r"@\[[^\]]*\b(?:implemented_by|extern)\b")
# Temporary pure-Lean-reference + `@[extern c inline "..."]` polyfill for fixed-width
# `ByteArray` LE load/store primitives (until upstream `leanprover/lean4#16763` lands).
EXTERN_C_INLINE_POLYFILL_ALLOWLIST: frozenset[str] = frozenset({
    "LeanQbe/T/FastInterp/ByteArrayLE.lean",
})
# Standalone/Wave-1 FFI modules permitted `@[extern c inline "..."]` (arbitrary `@[extern "..."]`,
# `@[implemented_by ...]`, `unsafe`, `axiom`, `sorry`, and `native_decide` remain banned).
EXTERN_C_INLINE_FFI_ALLOWLIST: frozenset[str] = frozenset({
    "native/LeanQbeNative.lean",
    "bv_decide_qbe/BvDecideQbe/FFI.lean",
    "bv_decide_qbe/BvDecideQbe/AriscaFFI.lean",
    "bv_decide_qbe/BvDecideQbe/CecFFI.lean",
    "bv_decide_qbe/BvDecideQbe/FFIUtil.lean",
    "bv_decide_qbe/BvDecideQbePlugin.lean",
})
_ATTR_BLOCK_RE = re.compile(r"@\[[^\]]*\]")
_EXTERN_C_INLINE_ATTR_RE = re.compile(
    r'^@\[(?:\s*(?:expose|inline)\s*,)*\s*extern\s+c\s+inline\s+""'
    r'(?:\s*,\s*(?:expose|inline))*\s*\]$'
)
_POLYFILL_OPAQUE_RE = re.compile(r"\bopaque\b")
# Per-file exemptions from the hygiene checks, for `examples/wordloop`: its language definitions
# are kept as originally written, and `word_exec!` is the documented compiled-evaluation tactic.
LONG_LINE_ALLOWLIST: frozenset[str] = frozenset({"examples/wordloop/WordLoop.lean"})
BANNED_TOKEN_ALLOWLIST: Mapping[str, frozenset[str]] = {
    "examples/wordloop/WordLoopExec.lean": frozenset({"native_decide"}),
}
# Negative soundness tests that construct ``sorryAx name literals to assert fail-closed rejection.
SORRY_AX_NEGATIVE_TEST_ALLOWLIST: frozenset[str] = frozenset({
    "attest/Test/AttestTest.lean",
    "attest/Test/AttestInterpTest.lean",
    "attest/Test/AttestInterpX64Test.lean",
    "attest/Test/AttestInterpArm64Test.lean",
})
# `word_exec` finds a run's value with `Meta.evalExpr`, an `unsafe` API; the run is then proved by
# a standard tactic, so the `unsafe` code is not trusted.
UNSAFE_ALLOWLIST: frozenset[str] = frozenset({"examples/wordloop/WordLoopExec.lean"})


def is_allowed_extern_attr(rel_path: str, cleaned_attr: str) -> bool:
    """True when `cleaned_attr` is an allowlisted `@[... extern c inline ""]` attribute."""
    norm = rel_path.lstrip("./")
    return (
        (norm in EXTERN_C_INLINE_POLYFILL_ALLOWLIST or norm in EXTERN_C_INLINE_FFI_ALLOWLIST)
        and bool(_EXTERN_C_INLINE_ATTR_RE.match(cleaned_attr.strip()))
    )


def is_allowed_banned_line(rel_path: str, line: str) -> bool:
    """True when every banned token on `line` is allowlisted for `rel_path`."""
    norm = rel_path.lstrip("./")
    allowed = BANNED_TOKEN_ALLOWLIST.get(norm, frozenset())
    allow_quoted_sorry_ax = norm in SORRY_AX_NEGATIVE_TEST_ALLOWLIST
    if not allowed and not allow_quoted_sorry_ax:
        return False
    if AXIOM_DECL_RE.search(line):
        return False
    matches = list(BANNED_TOKEN_RE.finditer(line))
    if not matches:
        return False
    for m in matches:
        tok = m.group(0)
        if tok in allowed:
            continue
        if (
            allow_quoted_sorry_ax
            and tok == "sorryAx"
            and m.start() > 0
            and line[m.start() - 1] == "`"
        ):
            continue
        return False
    return True


AXIOM_DECL_RE = re.compile(r"(?<!«)\baxiom\b")
BAD_IMPORT_ALL_RE = re.compile(
    r"^\s*(?:public\s+(?:meta\s+)?import\s+all\b"
    r"|(?:meta\s+)?import\s+all\s+LeanQbe\b)"
)
ANY_IMPORT_ALL_RE = re.compile(
    r"^\s*(?:(?:public|private|meta)\s+)*import\s+all\b"
)
CONFLICT_RE = re.compile(r"^(?:<{7}|={7}|>{7})(?: |$)")
EXPOSE_ATTR_RE = re.compile(r"@\[[^\]]*\bexpose\b[^\]]*\]")
ANY_ATTR_RE = re.compile(r"@\[[^\]]*\]")
THM_DECL_RE = re.compile(
    r"^(?:(?:public|private|protected|noncomputable|unsafe|local|scoped|"
    r"meta|nonrec)\s+)*(?:theorem|lemma)\b(?:\s+([^\s:({\[<\"|]+))?"
)
DECL_RE = re.compile(
    r"^(?:(?:public|private|protected|noncomputable|unsafe|partial|local|"
    r"scoped|meta|nonrec)\s+)*"
    r"(theorem|lemma|def|abbrev|instance|example|structure|inductive|class|"
    r"opaque|macro|macro_rules|elab|elab_rules)\b(?:\s+([^\s:({\[<\"|]+))?"
)
MODIFIER_ONLY_RE = re.compile(
    r"^(?:(?:@\[[^\]]*\]|public|private|protected|noncomputable|unsafe|"
    r"partial|local|scoped|meta|nonrec)(?:\s+|$))+$"
)
NS_OPEN_RE = re.compile(r"^namespace\s+(\S+)")
SEC_OPEN_RE = re.compile(
    r"^(?:(?:@\[[^\]]*\]|public|private|protected|noncomputable)\s+)*"
    r"section(?:\s+(\S+))?(?:\s|$)"
)
MUTUAL_OPEN_RE = re.compile(r"^mutual(?:\s|$)")
END_SCOPE_RE = re.compile(r"^end(?:\s+(\S+))?(?:\s|$)")
TOP_DECL_RE = re.compile(
    r"^(?:(?:public|private|protected|noncomputable|unsafe|partial|local|"
    r"scoped|meta|nonrec)\s+)*(?:(?:theorem|lemma|def|abbrev|structure|"
    r"inductive|class|instance|axiom|opaque|example|macro|macro_rules|syntax|"
    r"elab|elab_rules|declare_syntax_cat|section|namespace|end|open|variable|"
    r"universe|set_option|attribute|mutual|initialize|builtin_initialize|"
    r"register_simp_attr|deriving|export|notation|infix|infixl|infixr|"
    r"prefix|postfix|run_cmd|#print|#check|#guard|#eval|#reduce)\b"
    r"|c0_[A-Za-z0-9_]*!(?:\s|$))"
)


@dataclass(frozen=True)
class ImportEntry:
    """Single parsed Lean import statement for 3-way merge algebra."""

    module: str
    is_public: bool
    is_meta: bool = False
    is_all: bool = False
    comment: str | None = None

    @property
    def key(self) -> tuple[str, bool]:
        """Identity key `(module, is_meta)` allowing normal + meta import pairs."""
        return (self.module, self.is_meta)

    @property
    def tier(self) -> tuple[int, bool, bool]:
        """Deterministic formatting tier matching LeanQbe conventions."""
        if self.is_public and not self.is_meta and not self.is_all:
            return (0, False, False)
        if self.is_public and self.is_meta and not self.is_all:
            return (1, False, False)
        if not self.is_public and not self.is_meta and not self.is_all:
            return (2, False, False)
        if not self.is_public and not self.is_meta and self.is_all:
            return (3, False, False)
        if not self.is_public and self.is_meta and not self.is_all:
            return (4, False, False)
        if not self.is_public and self.is_meta and self.is_all:
            return (5, False, False)
        return (6 if not self.is_public else 1, self.is_meta, self.is_all)

    def format_line(self) -> str:
        """Render canonical Lean import line."""
        parts: list[str] = []
        if self.is_public:
            parts.append("public")
        if self.is_meta:
            parts.append("meta")
        parts.append("import")
        if self.is_all:
            parts.append("all")
        parts.append(self.module)
        line = " ".join(parts)
        if self.comment:
            line = f"{line} {self.comment}"
        return line


@dataclass(frozen=True)
class ImportStmt:
    """Parsed Lean import statement with line number and visibility."""

    line: int
    module: str
    is_public: bool
    is_meta: bool = False
    is_all: bool = False
    comment: str | None = None

    def to_entry(self) -> ImportEntry:
        """Convert to line-free `ImportEntry`."""
        return ImportEntry(
            module=self.module,
            is_public=self.is_public,
            is_meta=self.is_meta,
            is_all=self.is_all,
            comment=self.comment,
        )


@dataclass
class ParsedLeanFile:
    """Split representation of a Lean file's top header and body."""

    preamble: str
    has_module: bool
    has_prelude: bool
    blank_after_module: bool
    imports: dict[tuple[str, bool], ImportEntry]
    sep_blank_lines: int
    body: str
    has_header: bool


def mod_to_rel_path(mod: str) -> Path:
    """Convert a Lean module name into its relative `.lean` path."""
    return Path(mod.replace(".", "/") + ".lean")


def rel_path_to_mod(rel: Path | str) -> str:
    """Convert a relative `.lean` path into its Lean module name."""
    if isinstance(rel, str):
        s = rel[:-5] if rel.endswith(".lean") else os.path.splitext(rel)[0]
        return s.replace("/", ".")
    s = rel.as_posix()
    if s.endswith(".lean"):
        return s[:-5].replace("/", ".")
    return ".".join(rel.with_suffix("").parts)


def module_to_path(root: Path, mod: str) -> Path | None:
    """Resolve a workspace-local Lean module name to a `.lean` path."""
    cand = os.path.join(os.fspath(root), mod.replace(".", "/") + ".lean")
    return Path(cand) if os.path.isfile(cand) else None


def advance_block_comment(raw: str, depth: int) -> int:
    """Update nested `/- ... -/` comment depth across one line."""
    i = 0
    n = len(raw)
    while i < n:
        ch = raw[i]
        nxt = raw[i + 1] if i + 1 < n else ""
        if ch == "/" and nxt == "-":
            depth += 1
            i += 2
            continue
        if ch == "-" and nxt == "/":
            depth = max(0, depth - 1)
            i += 2
            continue
        i += 1
    return depth


def strip_comments_line(
    raw_line: str, depth: int
) -> tuple[str, int, bool]:
    """Strip `--` and nested `/- ... -/` comments from a single line."""
    if depth == 0:
        if "-" not in raw_line:
            return raw_line.strip(), 0, False
        if "/-" not in raw_line:
            return raw_line.split("--", 1)[0].strip(), 0, False
    elif "/-" not in raw_line and "-/" not in raw_line:
        return "", depth, False

    out: list[str] = []
    i = 0
    n = len(raw_line)
    saw_doc_open = False
    while i < n:
        ch = raw_line[i]
        nxt = raw_line[i + 1] if i + 1 < n else ""
        if depth > 0:
            if ch == "/" and nxt == "-":
                depth += 1
                i += 2
                continue
            if ch == "-" and nxt == "/":
                depth = max(0, depth - 1)
                i += 2
                continue
            i += 1
            continue
        if ch == "-" and nxt == "-":
            break
        if ch == "/" and nxt == "-":
            if i + 2 < n and raw_line[i + 2] == "!":
                saw_doc_open = True
            depth = 1
            i += 2
            continue
        out.append(ch)
        i += 1
    return "".join(out).strip(), depth, saw_doc_open


def _parse_imports_lines(lines: Iterable[str]) -> tuple[bool, list[ImportStmt]]:
    """Parse Lean 4 header imports across newlines, block comments, `prelude`, and guillemets."""
    uses_mod = seen_mod = seen_pre = seen_imp = False
    imports: list[ImportStmt] = []
    depth = state = imp_line = 0
    imp_vis: str | None = None
    imp_meta = False
    match_fast = _FAST_SINGLE_IMPORT_RE.match
    match_tok = _HDR_MOD_TOKEN_RE.match

    for lineno, raw_line in enumerate(lines, start=1):
        if depth == 0 and state == 0 and "-" not in raw_line and "«" not in raw_line:
            s = raw_line.strip()
            if not s:
                continue
            if s == "module" and not (seen_mod or seen_pre or seen_imp):
                uses_mod = seen_mod = True
                continue
            if s == "prelude" and not (seen_pre or seen_imp):
                seen_pre = True
                continue
            if s[0] not in ("i", "p", "m"):
                break
            m = match_fast(s)
            if m is not None:
                seen_imp = True
                vis = m.group(1)
                is_pub = (vis == "public") if uses_mod else (vis != "private")
                imports.append(
                    ImportStmt(lineno, m.group(4), is_pub, m.group(2) is not None, m.group(3) is not None)
                )
                continue

        pos, n, stop = 0, len(raw_line), False
        while pos < n:
            if depth > 0:
                m_c = _STRIP_COMMENT_RE.search(raw_line, pos)
                if m_c is None:
                    break
                depth += 1 if raw_line[m_c.start()] == "/" else -1
                pos = m_c.start() + 2
                continue
            while pos < n and raw_line[pos].isspace():
                pos += 1
            if pos >= n or raw_line.startswith("--", pos):
                break
            if raw_line.startswith("/-", pos):
                if raw_line.startswith(("/-!", "/--"), pos):
                    stop = True
                    break
                depth = 1
                pos += 2
                continue
            m_tok = match_tok(raw_line, pos)
            if m_tok is None:
                stop = True
                break
            raw_tok, pos = m_tok.group(0), m_tok.end()
            if state == 0:
                if raw_tok == "module" and not (seen_mod or seen_pre or seen_imp):
                    uses_mod = seen_mod = True
                elif raw_tok == "prelude" and not (seen_pre or seen_imp):
                    seen_pre = True
                elif raw_tok in ("public", "private"):
                    imp_line, imp_vis, imp_meta, state = lineno, raw_tok, False, 1
                elif raw_tok == "meta":
                    imp_line, imp_vis, imp_meta, state = lineno, None, True, 2
                elif raw_tok == "import":
                    imp_line, imp_vis, imp_meta, state = lineno, None, False, 3
                else:
                    stop = True
                    break
            elif state == 1 and raw_tok == "meta":
                imp_meta, state = True, 2
            elif state in (1, 2) and raw_tok == "import":
                state = 3
            elif state in (1, 2):
                stop = True
                break
            elif state == 3 and raw_tok == "all":
                state = 4
            else:
                rem = raw_line[pos:].strip()
                cmt = rem if rem.startswith("--") else None
                if cmt is not None:
                    pos = n
                is_pub = (imp_vis == "public") if uses_mod else (imp_vis != "private")
                imports.append(
                    ImportStmt(
                        imp_line, normalize_module_ident(raw_tok), is_pub, imp_meta, state == 4, cmt
                    )
                )
                seen_imp, state = True, 0
        if stop:
            break
    return uses_mod, imports


def parse_imports_text(text: str) -> tuple[bool, list[ImportStmt]]:
    """Parse header import statements from an in-memory Lean source string."""
    return _parse_imports_lines(text.splitlines())


def parse_imports(path: Path | str) -> tuple[bool, list[ImportStmt]]:
    """Parse header import statements from a Lean file quickly.

    Stops immediately at the first non-comment, non-import line so large proof
    or data modules are scanned in microseconds.
    """
    with open(path, "r", encoding="utf-8") as fh:
        return _parse_imports_lines(fh)


def seen_module_or_import(has_module: bool, seen_import: bool) -> bool:
    """Return True if `module` or any `import` has already been parsed."""
    return has_module or seen_import


def split_lean_file(text: str) -> ParsedLeanFile:
    """Parse top-of-file module/prelude/import header separately from the body."""
    lines = text.splitlines(keepends=True)
    n = len(lines)
    preamble_lines: list[str] = []
    pending: list[str] = []
    imports: dict[tuple[str, bool], ImportEntry] = {}
    has_module = False
    has_prelude = False
    seen_header_token = False
    seen_import = False
    blank_after_module = False
    last_hdr_idx = -1
    depth = 0

    for i, raw in enumerate(lines):
        if depth > 0:
            pending.append(raw)
            depth = advance_block_comment(raw, depth)
            continue
        s = raw.strip()
        if not s:
            pending.append(raw)
            continue
        if s.startswith("--"):
            pending.append(raw)
            continue
        if s.startswith("/-!"):
            break
        if s.startswith("/-"):
            depth = advance_block_comment(raw, 0)
            pending.append(raw)
            continue
        if s == "module" and not seen_module_or_import(has_module, seen_import):
            preamble_lines.extend(pending)
            pending.clear()
            has_module = True
            seen_header_token = True
            last_hdr_idx = i
            continue
        if s == "prelude" and not seen_import:
            if not seen_header_token:
                preamble_lines.extend(pending)
            pending.clear()
            has_prelude = True
            seen_header_token = True
            last_hdr_idx = i
            continue
        m = IMPORT_LINE_RE.match(raw)
        if m:
            if not seen_header_token:
                preamble_lines.extend(pending)
            elif not seen_import and any(not p.strip() for p in pending):
                blank_after_module = True
            pending.clear()
            seen_header_token = True
            seen_import = True
            last_hdr_idx = i
            entry = ImportEntry(
                module=normalize_module_ident(m.group(4)),
                is_public=(m.group(1) == "public"),
                is_meta=(m.group(2) is not None),
                is_all=(m.group(3) is not None),
                comment=m.group(5),
            )
            prev = imports.get(entry.key)
            if prev is None:
                imports[entry.key] = entry
            else:
                imports[entry.key] = ImportEntry(
                    module=entry.module,
                    is_public=(prev.is_public and entry.is_public),
                    is_meta=entry.is_meta,
                    is_all=(prev.is_all or entry.is_all),
                    comment=prev.comment or entry.comment,
                )
            continue
        break

    if last_hdr_idx == -1:
        return ParsedLeanFile(
            preamble="",
            has_module=False,
            has_prelude=False,
            blank_after_module=False,
            imports={},
            sep_blank_lines=0,
            body=text,
            has_header=False,
        )

    body_start = last_hdr_idx + 1
    sep_blanks = 0
    while body_start < n and not lines[body_start].strip():
        sep_blanks += 1
        body_start += 1
    body = "".join(lines[body_start:])
    return ParsedLeanFile(
        preamble="".join(preamble_lines),
        has_module=has_module,
        has_prelude=has_prelude,
        blank_after_module=blank_after_module,
        imports=imports,
        sep_blank_lines=sep_blanks,
        body=body,
        has_header=True,
    )


_STRIP_NORMAL_RE = re.compile(r'--|/-|"|\'|«')
_STRIP_INTERP_CODE_RE = re.compile(r'--|/-|"|\'|«|\{|\}')
_STRIP_COMMENT_RE = re.compile(r'/-|-/')
_STRIP_STR_RE = re.compile(r'\\|"')
_STRIP_INTERP_STR_RE = re.compile(r'\\|"|\{')
_GUILLEMET_SANITIZE_RE = re.compile(r'["\'/{}\-\\]')


def _strip_lean_lines(src: str) -> tuple[str, list[bool]]:
    """Strip Lean comments, normal/raw/interpolated strings, and char literals; flag doc opens."""
    out: list[str] = []
    doc_opens: list[bool] = []
    cur_doc = False
    i = 0
    n = len(src)
    depth = 0
    in_str = False
    in_interp_str = False
    interp_braces: list[int] = []
    find_nl = src.find
    count_nl = src.count
    search_normal = _STRIP_NORMAL_RE.search
    search_interp_code = _STRIP_INTERP_CODE_RE.search
    search_comment = _STRIP_COMMENT_RE.search
    search_str = _STRIP_STR_RE.search
    search_interp_str = _STRIP_INTERP_STR_RE.search

    def _record_newlines(nl_cnt: int, *, emit: bool) -> None:
        nonlocal cur_doc
        if nl_cnt <= 0:
            return
        if emit:
            out.append("\n" * nl_cnt)
        if cur_doc:
            doc_opens.append(True)
            if nl_cnt > 1:
                doc_opens.extend([False] * (nl_cnt - 1))
            cur_doc = False
        else:
            doc_opens.extend([False] * nl_cnt)

    while i < n:
        if depth > 0:
            m = search_comment(src, i)
            pos = m.start() if m else n
            _record_newlines(count_nl("\n", i, pos), emit=True)
            if m is None:
                break
            depth += 1 if src[pos] == "/" else -1
            i = pos + 2
            continue

        if in_str or in_interp_str:
            m = (search_str if in_str else search_interp_str)(src, i)
            pos = m.start() if m else n
            _record_newlines(count_nl("\n", i, pos), emit=True)
            if m is None:
                break
            ch_s = src[pos]
            if ch_s == "\\":
                if pos + 1 < n:
                    if src[pos + 1] == "\n":
                        _record_newlines(1, emit=True)
                    i = pos + 2
                else:
                    i = pos + 1
            elif ch_s == '"':
                in_str = in_interp_str = False
                i = pos + 1
            else:
                out.append(" {")
                interp_braces.append(1)
                in_interp_str = False
                i = pos + 1
            continue

        m = (search_interp_code if interp_braces else search_normal)(src, i)
        if m is None:
            out.append(src[i:])
            _record_newlines(count_nl("\n", i, n), emit=False)
            break

        pos = m.start()
        ch = src[pos]
        if ch == '"':
            h = pos
            while h > i and src[h - 1] == "#":
                h -= 1
            if (
                h > i
                and src[h - 1] == "r"
                and (h - 1 == 0 or not (src[h - 2].isalnum() or src[h - 2] in "_'!?"))
            ):
                r_start = h - 1
                if r_start > i:
                    out.append(src[i:r_start])
                    _record_newlines(count_nl("\n", i, r_start), emit=False)
                out.append('""')
                n_hashes = pos - h
                close_delim = '"' + ("#" * n_hashes)
                end_pos = find_nl(close_delim, pos + 1)
                if end_pos == -1:
                    _record_newlines(count_nl("\n", pos + 1, n), emit=True)
                    break
                _record_newlines(count_nl("\n", pos + 1, end_pos), emit=True)
                i = end_pos + 1 + n_hashes
                continue

        if pos > i:
            out.append(src[i:pos])
            _record_newlines(count_nl("\n", i, pos), emit=False)

        if ch == "-":
            nl = find_nl("\n", pos + 2)
            if nl == -1:
                break
            i = nl
        elif ch == "/":
            if not interp_braces and pos + 2 < n and src[pos + 2] in ("!", "-"):
                cur_doc = True
            depth = 1
            i = pos + 2
        elif ch == '"':
            if pos >= 2 and src[pos - 1] == "!" and (src[pos - 2].isalnum() or src[pos - 2] in "_'"):
                in_interp_str = True
                out.append('""')
                i = pos + 1
            else:
                in_str = True
                out.append('""')
                i = pos + 1
        elif ch == "«":
            end_g = find_nl("»", pos + 1)
            if end_g == -1:
                out.append("«")
                i = pos + 1
            else:
                inner = src[pos + 1 : end_g]
                _record_newlines(count_nl("\n", pos + 1, end_g), emit=False)
                out.append("«" + _GUILLEMET_SANITIZE_RE.sub("_", inner) + "»")
                i = end_g + 1
        elif ch == "{":
            interp_braces[-1] += 1
            out.append("{")
            i = pos + 1
        elif ch == "}":
            interp_braces[-1] -= 1
            if interp_braces[-1] == 0:
                interp_braces.pop()
                out.append('} ""')
                in_interp_str = True
            else:
                out.append("}")
            i = pos + 1
        else:
            if pos == 0 or not (src[pos - 1].isalnum() or src[pos - 1] in "_'"):
                if pos + 3 < n and src[pos + 1] == "\\" and src[pos + 2] != "\n":
                    j = pos + 3
                    while j < n and src[j] != "\n" and src[j] != "'" and j - pos < 12:
                        j += 1
                    if j < n and src[j] == "'":
                        out.append("''")
                        i = j + 1
                        continue
                elif (
                    pos + 2 < n
                    and src[pos + 1] not in ("\\", "\n", "'")
                    and src[pos + 2] == "'"
                ):
                    out.append("''")
                    i = pos + 3
                    continue
            out.append("'")
            i = pos + 1

    doc_opens.append(cur_doc)
    return "".join(out), doc_opens


def strip_lean_code(src: str) -> str:
    """Strip Lean comments, strings, and char literals, preserving line numbers."""
    cleaned, _ = _strip_lean_lines(src)
    return cleaned


def is_proof_shard_path(rel_path: str) -> bool:
    """Return True if `rel_path` is a P0-5 `*/Proofs/` (or legacy `*/Proof/`) shard."""
    return rel_path.startswith(PROOF_SHARD_PREFIXES)


def is_local_module(mod: str) -> bool:
    """Return True if `mod` belongs to a repo-local Lake library root."""
    return mod.split(".", 1)[0] in LOCAL_MODULE_ROOTS


def parse_diff_changed_lines(diff_text: str) -> dict[str, set[int]]:
    """Parse `git diff -U0 --no-renames` into `{rel_path: {1-based changed lines}}`."""
    out: dict[str, set[int]] = {}
    cur_file: str | None = None
    for raw in diff_text.splitlines():
        if raw.startswith("+++ "):
            if raw == "+++ /dev/null":
                cur_file = None
            elif raw.startswith("+++ b/"):
                cur_file = raw[6:]
                out.setdefault(cur_file, set())
            else:
                cur_file = None
            continue
        if cur_file is None:
            continue
        m = HUNK_NEW_RE.match(raw)
        if m:
            start = int(m.group(1))
            count = 1 if m.group(2) is None else int(m.group(2))
            if count > 0:
                out[cur_file].update(range(start, start + count))
    return out


def check_tracked_local_imports(
    root: Path,
    rel_path: str,
    text: str,
    tracked_files: AbstractSet[str],
) -> list[str]:
    """Verify every local `LeanQbe*`/`Kraken*` import in `text` is git-tracked and present."""
    errs: list[str] = []
    _, imps = parse_imports_text(text)
    for imp in imps:
        if not is_local_module(imp.module):
            continue
        imp_rel = mod_to_rel_path(imp.module).as_posix()
        on_disk = (root / imp_rel).is_file()
        if imp_rel not in tracked_files:
            if on_disk:
                errs.append(
                    f"{rel_path}:{imp.line}: imported local module `{imp.module}` "
                    f"({imp_rel}) is untracked (exists on disk but not git-tracked)"
                )
            else:
                errs.append(
                    f"{rel_path}:{imp.line}: imported local module `{imp.module}` "
                    f"({imp_rel}) is missing / not git-tracked"
                )
        elif not on_disk:
            errs.append(
                f"{rel_path}:{imp.line}: imported local module `{imp.module}` "
                f"({imp_rel}) is tracked in git but missing from working tree"
            )
    return errs


def _pop_scope(scopes: list, end_name: str | None) -> None:
    """Pop matching Lean `namespace`/`section`/`mutual` scope(s) from stack."""
    if not scopes:
        return
    if end_name is not None:
        for pos in range(len(scopes) - 1, -1, -1):
            if scopes[pos][1] == end_name:
                del scopes[pos:]
                return
    scopes.pop()


def expand_braces(pattern: str) -> list[str]:
    """Expand a single `{a,b}` brace group into concrete glob patterns."""
    m = re.search(r"\{([^{}]+)\}", pattern)
    if not m:
        return [pattern]
    prefix, suffix = pattern[: m.start()], pattern[m.end() :]
    out: list[str] = []
    for part in m.group(1).split(","):
        out.extend(expand_braces(f"{prefix}{part}{suffix}"))
    return out


_TIER1_HEADLINE_PKG_DIRS: tuple[tuple[str, ...], ...] = (
    ("tier1",),
    ("tier1", "Test"),
    ("bv_decide_qbe",),
    ("sundance_tactic",),
    ("sundance_tactic", "Test"),
    ("attest", "Test"),
)
_TIER0_HEADLINE_ROOT_NS: frozenset[str] = LOCAL_MODULE_ROOTS | frozenset({
    "LeanQbeXed",
    "KrakenRunnerX64",
    "KrakenRunnerAArch64",
    "Main",
    "MainArm64",
    "Att2Intel",
    "Bedrock2C",
    "scripts",
})


def _is_tier0_headline_mod(mod: str) -> bool:
    root_ns = mod.split(".", 1)[0]
    return root_ns in _TIER0_HEADLINE_ROOT_NS or root_ns.startswith("LeanQbeClaims")


def _tier1_headline_mod_exists(root: Path, mod: str) -> bool:
    mod_rel = mod_to_rel_path(mod)
    return any(root.joinpath(*pkg_parts, mod_rel).is_file() for pkg_parts in _TIER1_HEADLINE_PKG_DIRS)


def check_headlines_static(root: Path) -> list[str]:
    """Verify every `<Module> <Const>` in `scripts/headlines.d/**/*.txt` exists on disk & is unique."""
    hdir = root / "scripts" / "headlines.d"
    if not hdir.is_dir():
        return []
    errs: list[str] = []
    seen: dict[tuple[str, str], str] = {}
    for p in sorted(p for p in hdir.rglob("*.txt") if not p.name.startswith(".")):
        rel_h = p.relative_to(root).as_posix()
        in_tier1 = "tier1" in p.relative_to(hdir).parts
        saw_tier1_group = False
        for lineno, raw in enumerate(p.read_text(encoding="utf-8").splitlines(), 1):
            s = raw.strip()
            if not s or s.startswith("#"):
                continue
            parts = s.split()
            if in_tier1 and parts[0] == "GROUP":
                if len(parts) != 3 or parts[2] != "TIER1_ATTEST_OBS":
                    errs.append(
                        f"{rel_h}:{lineno}: expected `GROUP <suite> TIER1_ATTEST_OBS`, got `{s}`"
                    )
                else:
                    saw_tier1_group = True
                continue
            if len(parts) != 2 or parts[0] == "GROUP":
                errs.append(f"{rel_h}:{lineno}: expected `<Module> <Const>`, got `{s}`")
                continue
            mod, const = parts
            if in_tier1:
                if not saw_tier1_group:
                    errs.append(
                        f"{rel_h}:{lineno}: Tier-1 entry `{s}` missing preceding "
                        "`GROUP <suite> TIER1_ATTEST_OBS` header"
                    )
                if _is_tier0_headline_mod(mod):
                    errs.append(
                        f"{rel_h}:{lineno}: Tier-0 module `{mod}` forbidden in Tier-1 manifest"
                    )
                elif not _tier1_headline_mod_exists(root, mod):
                    errs.append(
                        f"{rel_h}:{lineno}: missing Tier-1 module `{mod}` "
                        f"(tier1/{mod_to_rel_path(mod).as_posix()})"
                    )
            else:
                mod_path = root / mod_to_rel_path(mod)
                if not mod_path.is_file():
                    errs.append(
                        f"{rel_h}:{lineno}: missing module `{mod}` "
                        f"({mod_to_rel_path(mod).as_posix()})"
                    )
            key = (mod, const)
            if key in seen:
                errs.append(
                    f"{rel_h}:{lineno}: duplicate headline `{mod} {const}` (also in {seen[key]})"
                )
            else:
                seen[key] = f"{rel_h}:{lineno}"
    return errs


_AUDIT_BANNED_PRE_RE = re.compile(
    r"\b(?:sorry|sorryAx|admit|bv_decide|native_decide|ofReduceBool|ofReduceNat"
    r"|trustCompiler|elabAxiom|axiom|opaque)\b|\+native|\bnative\s*:=\s*true\b"
)
_MULTILINE_NATIVE_CFG_RE = re.compile(r"\bnative\s*:=\s*true\b")
_WEIRD_NEWLINES = ("\r", "\x0b", "\x0c", "\x85", "\u2028", "\u2029")
UNSAFE_TOKEN_RE = re.compile(r"(?<![A-Za-z0-9_'.])unsafe(?![A-Za-z0-9_'])")


_T = TypeVar("_T")
_R = TypeVar("_R")


def _fork_pool_workers(n_items: int, threshold: int = 32) -> int:
    """Return worker count for a Linux `fork` pool, or 0 for inline execution."""
    if n_items < threshold or threading.active_count() > 1:
        return 0
    if "fork" not in multiprocessing.get_all_start_methods():
        return 0
    workers = min(16, os.cpu_count() or 1)
    return workers if workers > 1 else 0


def _map_fork_or_inline(
    fn: Callable[[_T], _R],
    items: Sequence[_T],
    *,
    threshold: int = 32,
    chunksize: int = 1,
) -> list[_R]:
    """Map `fn` across `items` via a `fork` pool when large enough, else inline."""
    workers = _fork_pool_workers(len(items), threshold=threshold)
    if not workers:
        return [fn(item) for item in items]
    ctx = multiprocessing.get_context("fork")
    with ProcessPoolExecutor(max_workers=workers, mp_context=ctx) as pool:
        return list(pool.map(fn, items, chunksize=chunksize))


def audit_lean_source(
    rel_path: str,
    text: str,
    *,
    max_loc: int = DEFAULT_MAX_LOC,
    max_col: int = DEFAULT_MAX_COL,
    max_proof_thm_loc: int = DEFAULT_MAX_PROOF_THM_LOC,
    max_decl_loc: int | None = None,
) -> dict[str, object]:
    """Audit a single `.lean` source string for hygiene and P0-5 rules."""
    eff_max_decl_loc = max_proof_thm_loc if max_decl_loc is None else max_decl_loc
    raw_lines = text.splitlines()
    loc = len(raw_lines)
    over_loc = loc >= max_loc
    long_lines: list[dict[str, object]] = []
    expose_on_thm: list[int] = []
    banned_by_line: dict[int, str] = {}
    bad_import_all: list[int] = []
    import_all_lines: list[int] = []
    total_import_all = 0
    conflicts: list[int] = []

    is_proof_shard = is_proof_shard_path(rel_path)
    is_polyfill = rel_path.lstrip("./") in EXTERN_C_INLINE_POLYFILL_ALLOWLIST
    proof_import_all: list[int] = []
    proof_expose_section: list[dict[str, int]] = []
    proof_long_theorems: list[dict[str, object]] = []
    long_decls: list[dict[str, object]] = []

    _, header_imps = parse_imports_text(text)
    header_all_lines: set[int] = set()
    for imp in header_imps:
        if not imp.is_all:
            continue
        header_all_lines.add(imp.line)
        import_all_lines.append(imp.line)
        total_import_all += 1
        if is_proof_shard:
            proof_import_all.append(imp.line)
        if imp.is_public or imp.module == "LeanQbe" or imp.module.startswith("LeanQbe."):
            bad_import_all.append(imp.line)

    cleaned, doc_opens = _strip_lean_lines(text)
    if "@[" in cleaned and ("extern" in cleaned or "implemented_by" in cleaned):
        for m in BANNED_ATTR_RE.finditer(cleaned):
            full = _ATTR_BLOCK_RE.match(cleaned, m.start())
            if full is not None and is_allowed_extern_attr(rel_path, full.group(0)):
                continue
            lineno = cleaned.count("\n", 0, m.start()) + 1
            banned_by_line.setdefault(lineno, m.group(0).replace("\n", " ")[:120])
    if "native" in cleaned and "true" in cleaned:
        for m in _MULTILINE_NATIVE_CFG_RE.finditer(cleaned):
            lineno = cleaned.count("\n", 0, m.start()) + 1
            banned_by_line.setdefault(lineno, m.group(0).replace("\n", " ")[:120])

    cleaned_lines = cleaned.splitlines()
    # Pad if trailing newline edge cases cause a mismatch.
    while len(cleaned_lines) < loc:
        cleaned_lines.append("")
    while len(doc_opens) < loc:
        doc_opens.append(False)

    has_banned_pre = bool(_AUDIT_BANNED_PRE_RE.search(cleaned))
    has_import_all = "import" in cleaned and "all" in cleaned
    has_expose_text = "expose" in cleaned

    pending_expose = False
    scopes: list[tuple[str, str | None, bool, int]] = []
    flagged_expose_secs: set[int] = set()
    in_decl: tuple[str, str, str, int, int] | None = None
    last_decl_code_ln = 0

    def _flush_decl() -> None:
        nonlocal in_decl
        if in_decl is None:
            return
        decl_kind, decl_name, decl_ns, decl_start, _ = in_decl
        span = last_decl_code_ln - decl_start + 1
        if span > eff_max_decl_loc:
            long_decls.append(
                {
                    "kind": decl_kind,
                    "name": decl_name,
                    "ns": decl_ns,
                    "start_line": decl_start,
                    "end_line": last_decl_code_ln,
                    "lines": span,
                }
            )
        if (
            is_proof_shard
            and decl_kind in ("theorem", "lemma")
            and span > max_proof_thm_loc
        ):
            proof_long_theorems.append(
                {
                    "name": decl_name,
                    "start_line": decl_start,
                    "end_line": last_decl_code_ln,
                    "lines": span,
                }
            )
        in_decl = None

    for idx, raw in enumerate(raw_lines, 1):
        if raw and raw[0] in "<=>" and CONFLICT_RE.match(raw):
            conflicts.append(idx)
        if len(raw) > max_col:
            long_lines.append({"line": idx, "cols": len(raw)})

        raw_clean = cleaned_lines[idx - 1]
        code = raw_clean.strip()
        if not code:
            if in_decl is not None and doc_opens[idx - 1]:
                indent = 0 if (not raw or not raw[0].isspace()) else len(raw) - len(raw.lstrip())
                if indent <= in_decl[4]:
                    _flush_decl()
            continue

        indent = 0 if not raw[0].isspace() else len(raw) - len(raw.lstrip())
        is_doc_start = doc_opens[idx - 1]
        without_attrs = ANY_ATTR_RE.sub("", code).strip() if "@[" in code else code

        if in_decl is not None:
            decl_indent = in_decl[4]
            # Close declaration before the next top-level command, attribute, or doc comment.
            if indent <= decl_indent and (
                is_doc_start
                or code.startswith("@[")
                or (without_attrs and TOP_DECL_RE.match(without_attrs))
            ):
                _flush_decl()

        if has_import_all and idx not in header_all_lines and "import" in code and "all" in code:
            if BAD_IMPORT_ALL_RE.match(code):
                bad_import_all.append(idx)
            if ANY_IMPORT_ALL_RE.match(code):
                import_all_lines.append(idx)
                total_import_all += 1
                if is_proof_shard:
                    proof_import_all.append(idx)
        if has_banned_pre and (
            BANNED_TOKEN_RE.search(code)
            or AXIOM_DECL_RE.search(code)
            or (is_polyfill and _POLYFILL_OPAQUE_RE.search(code))
        ):
            banned_by_line.setdefault(idx, code[:120])

        has_expose = has_expose_text and ("expose" in code) and bool(EXPOSE_ATTR_RE.search(code))

        # Track section/namespace/mutual scopes when not inside a declaration body.
        if in_decl is None:
            m_ns = NS_OPEN_RE.match(code) if code.startswith("namespace") else None
            m_sec = SEC_OPEN_RE.match(code) if "section" in code else None
            if m_ns:
                scopes.append(("ns", m_ns.group(1), False, idx))
            elif code.startswith("mutual") and MUTUAL_OPEN_RE.match(code):
                scopes.append(("mutual", None, False, idx))
            elif m_sec:
                sec_expose = has_expose or pending_expose
                scopes.append(("sec", m_sec.group(1), sec_expose, idx))
                pending_expose = False
            elif code.startswith("end"):
                m_end = END_SCOPE_RE.match(code)
                if m_end:
                    _pop_scope(scopes, m_end.group(1))

            m_decl = DECL_RE.match(without_attrs)
            is_thm = bool(m_decl and m_decl.group(1) in ("theorem", "lemma"))
            if is_thm:
                if has_expose or pending_expose:
                    expose_on_thm.append(idx)
                pending_expose = False
                if is_proof_shard:
                    for kind, _sname, sec_exp, sec_ln in scopes:
                        if kind == "sec" and sec_exp and sec_ln not in flagged_expose_secs:
                            flagged_expose_secs.add(sec_ln)
                            proof_expose_section.append(
                                {"section_line": sec_ln, "theorem_line": idx}
                            )
            else:
                if has_expose:
                    pending_expose = (
                        not m_sec
                        and (not without_attrs or bool(MODIFIER_ONLY_RE.match(without_attrs)))
                    )
                elif pending_expose:
                    if not (not without_attrs or MODIFIER_ONLY_RE.match(without_attrs)):
                        pending_expose = False

            if m_decl:
                ns_prefix = ".".join(
                    sname for skind, sname, _, _ in scopes if skind == "ns" and sname
                )
                in_decl = (
                    m_decl.group(1),
                    m_decl.group(2) or "<anon>",
                    ns_prefix,
                    idx,
                    indent,
                )
                last_decl_code_ln = idx
        else:
            if has_expose:
                is_sec = bool(SEC_OPEN_RE.match(code)) if "section" in code else False
                pending_expose = (
                    not is_sec
                    and (not without_attrs or bool(MODIFIER_ONLY_RE.match(without_attrs)))
                )
            elif pending_expose:
                if not (not without_attrs or MODIFIER_ONLY_RE.match(without_attrs)):
                    pending_expose = False
            last_decl_code_ln = idx

    _flush_decl()

    banned_hits = [
        {"line": ln, "text": banned_by_line[ln]} for ln in sorted(banned_by_line)
    ]
    return {
        "file": rel_path,
        "loc": loc,
        "over_loc": over_loc,
        "long_lines": long_lines,
        "expose_on_thm": expose_on_thm,
        "banned_hits": banned_hits,
        "bad_import_all": bad_import_all,
        "import_all_lines": import_all_lines,
        "total_import_all": total_import_all,
        "conflicts": conflicts,
        "proof_import_all": proof_import_all,
        "proof_expose_section": proof_expose_section,
        "proof_long_theorems": proof_long_theorems,
        "long_decls": long_decls,
    }


SUBSYSTEM_HUBS: tuple[str, ...] = (
    "LeanQbe.T.CoreHub",
    "LeanQbe.T.Wasm.Hub", "LeanQbe.T.Frontend.C0.Hub", "LeanQbe.T.LeanLCNF.Hub",
    "LeanQbe.T.FastInterp.Hub", "LeanQbe.T.Examples.Hub",
    "LeanQbe.T.Examples.Kissat.BaseHub",
)
ROOT_LIBS: tuple[str, ...] = (
    "LeanQbe", "LeanQbeAmd64", "LeanQbeArm64", "LeanQbeBootstrap0",
)
ALL_HUBS: tuple[str, ...] = ROOT_LIBS + SUBSYSTEM_HUBS
BARRELS: frozenset[str] = frozenset(ALL_HUBS)
BARREL_PATHS: frozenset[str] = frozenset(mod_to_rel_path(m).as_posix() for m in ALL_HUBS)
KRAKEN_ROOT_FILES: frozenset[str] = frozenset({
    "Kraken.lean", "KrakenAArch64.lean",
    "KrakenRunnerX64.lean", "KrakenRunnerAArch64.lean", "Att2Intel.lean", "Bedrock2C.lean",
})
BEDROCK2_FROZEN_PREFIX = "LeanQbe/Bedrock2/"
BEDROCK2_ROOT_FILES: frozenset[str] = frozenset({"LeanQbeBedrock2.lean", "Bedrock2C.lean"})
STANDALONE_NON_LAKE_DIRS: frozenset[str] = frozenset(
    {"bv_decide_qbe", "sundance_tactic", "tier1", "native", "attest", "archive", "test"}
)
KISSAT_X64_PFX: tuple[str, ...] = (
    "LeanQbe.T.Examples.Kissat.Build.Amd64.",
    "LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.",
)
KISSAT_ARM_PFX: tuple[str, ...] = (
    "LeanQbe.T.Examples.Kissat.Build.Arm64.",
    "LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.",
)
BITBLAST_X64_PFX: tuple[str, ...] = (
    "LeanQbe.T.Examples.Bitblast.Build.Amd64.",
    "LeanQbe.T.Examples.Bitblast.Build.Oracle.Amd64.",
)
BITBLAST_ARM_PFX: tuple[str, ...] = (
    "LeanQbe.T.Examples.Bitblast.Build.Arm64.",
    "LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.",
)
ARISCA_X64_PFX: tuple[str, ...] = (
    "LeanQbe.T.Examples.Arisca.Build.Amd64.",
    "LeanQbe.T.Examples.Arisca.Build.Oracle.Amd64.",
)
ARISCA_ARM_PFX: tuple[str, ...] = (
    "LeanQbe.T.Examples.Arisca.Build.Arm64.",
    "LeanQbe.T.Examples.Arisca.Build.Oracle.Arm64.",
)
VIBESAT_X64_PFX: tuple[str, ...] = (
    "LeanQbe.T.Examples.Vibesat.Link.Amd64",
)
VIBESAT_ARM_PFX: tuple[str, ...] = (
    "LeanQbe.T.Examples.Vibesat.Link.Arm64",
)
CEC_X64_PFX: tuple[str, ...] = (
    "LeanQbe.T.Examples.Cec.Build.Amd64.",
    "LeanQbe.T.Examples.Cec.Build.Oracle.Amd64.",
)
CEC_ARM_PFX: tuple[str, ...] = (
    "LeanQbe.T.Examples.Cec.Build.Arm64.",
    "LeanQbe.T.Examples.Cec.Build.Oracle.Arm64.",
)
X64_PFX: tuple[str, ...] = (
    "Kraken.X64", "LeanQbe.T.Amd64.", *KISSAT_X64_PFX, *BITBLAST_X64_PFX, *ARISCA_X64_PFX,
    *VIBESAT_X64_PFX, *CEC_X64_PFX,
)
ARM_PFX: tuple[str, ...] = (
    "Kraken.AArch64", "LeanQbe.T.Arm64.", *KISSAT_ARM_PFX, *BITBLAST_ARM_PFX, *ARISCA_ARM_PFX,
    *VIBESAT_ARM_PFX, *CEC_ARM_PFX,
)
EXE_ROOT_TO_TARGET: dict[str, str] = {"Main": "leanqbe", "MainArm64": "leanqbe-arm64"}

FORBIDDEN_TOKENS_PRE_RE = re.compile(
    r"\b(?:sorry|sorryAx|admit|bv_decide|native_decide|ofReduceBool|ofReduceNat"
    r"|trustCompiler|elabAxiom|axiom|implemented_by|extern)\b|\+native|\bnative\s*:=\s*true\b"
)
FORBIDDEN_CLASS0_RE = re.compile(
    r"^(?:lakefile\.toml|lean-toolchain|lake-manifest\.json"
    r"|scripts/(?:check\.sh|common\.sh|_common\.py|lean_imports\.py|headlines\.d/))"
)
CLASS0_RE = re.compile(
    r"^(?:(?:LeanQbe-)?README\.md|NOTES\.md|DEVELOPER\.md|CONTRIBUTING\.md|docs/.*|img/.*|bench/.*"
    r"|test/.*\.(?:c|h|py|sh|cnf|lrat)|scripts/(?:fast_land|all|preflight)\.sh"
    r"|scripts/(?:test_infra_speedup|select_tests)\.py)$"
)
X64_LEAN_RE = re.compile(
    r"^(?:LeanQbe/T/Amd64/.*"
    r"|LeanQbe/T/Examples/(?:Kissat|Bitblast|Arisca|Cec)/Build/(?:Oracle/)?Amd64/.*"
    r"|LeanQbe/T/Examples/Vibesat/Link/Amd64(?:/.*)?"
    r"|LeanQbeTest/T/[^/]*(?:X64|Amd64)[^/]*)\.lean$"
)
ARM64_LEAN_RE = re.compile(
    r"^(?:LeanQbe/T/Arm64/.*"
    r"|LeanQbe/T/Examples/(?:Kissat|Bitblast|Arisca|Cec)/Build/(?:Oracle/)?Arm64/.*"
    r"|LeanQbe/T/Examples/Vibesat/Link/Arm64(?:/.*)?"
    r"|LeanQbeTest/T/[^/]*Arm64[^/]*)\.lean$"
)
_ARCH_NONLEAN_TAIL = r"(?:LeanQbe-)?README\.md|NOTES\.md|DEVELOPER\.md|CONTRIBUTING\.md|docs/.*"
X64_NONLEAN_RE = re.compile(rf"^(?:{_ARCH_NONLEAN_TAIL}|scripts/headlines\.d/amd64\.txt)$")
ARM64_NONLEAN_RE = re.compile(rf"^(?:{_ARCH_NONLEAN_TAIL}|scripts/headlines\.d/arm64\.txt)$")


def run_git(
    repo: Path, *args: str, check: bool = False, text: bool = True
) -> subprocess.CompletedProcess:
    """Execute `git -C <repo> <args...>` capturing stdout/stderr."""
    return subprocess.run(
        ["git", "-C", str(repo), *args], capture_output=True, text=text, check=check
    )


def is_kraken_path(rel: Path | str) -> bool:
    """Return True if `rel` resides under `Kraken/` or is a root Kraken file."""
    p = rel if isinstance(rel, Path) else Path(rel)
    return (bool(p.parts) and p.parts[0] == "Kraken") or (p.name in KRAKEN_ROOT_FILES)


def is_bedrock2_frozen_path(rel: Path | str) -> bool:
    """Return True if `rel` resides in the frozen Bedrock2 library/CLI."""
    s = rel.as_posix() if isinstance(rel, Path) else rel.replace("\\", "/")
    return s.startswith(BEDROCK2_FROZEN_PREFIX) or s in BEDROCK2_ROOT_FILES


def is_standalone_non_lake_path(rel: Path | str) -> bool:
    """Return True if `rel` is a standalone non-Lake script/fixture `.lean` file."""
    p = rel if isinstance(rel, Path) else Path(rel)
    if not p.parts:
        return False
    if p.parts[0] in STANDALONE_NON_LAKE_DIRS:
        return True
    if p.parts[0] == "scripts" and p.as_posix() != "scripts/AuditAxioms.lean":
        return True
    return False


def modules_to_lake_targets(mods: Iterable[str]) -> list[str]:
    """Map executable root modules (`Main`, `MainArm64`) to Lake exe targets."""
    return sorted({EXE_ROOT_TO_TARGET.get(m, m) for m in mods})


def list_lean_file_strs(
    root: Path | str,
    *paths: str,
    include_untracked: bool = True,
    excludes: tuple[str, ...] = (),
) -> list[str]:
    """List `.lean` repo-relative POSIX paths via `git ls-files` (with `rglob` fallback)."""
    root_path = root if isinstance(root, Path) else Path(root)
    cmd = ["ls-files", "-z", "--cached"]
    if include_untracked:
        cmd.extend(["--others", "--exclude-standard"])
    cmd.extend(paths if paths else ("*.lean",))
    cmd.extend(f":(exclude){ex}" for ex in excludes)
    res = run_git(root_path, *cmd, text=False)
    if res.returncode == 0:
        rel_strs = {
            b.decode("utf-8")
            for b in res.stdout.split(b"\0")
            if b.endswith(b".lean") and b != b".lean" and not b.endswith(b"/.lean")
        }
        if not any("//" in s or s.startswith("./") for s in rel_strs):
            return sorted(rel_strs, key=lambda s: s.split("/"))
        return [p.as_posix() for p in sorted(Path(s) for s in rel_strs)]
    bases = [root_path / p for p in paths] if paths else [root_path]
    ex_parts = [Path(ex).parts for ex in excludes]
    out = {
        p.relative_to(root_path)
        for base in bases if base.is_dir()
        for p in base.rglob("*.lean")
        if not any(
            p.relative_to(root_path).parts[: len(ep)] == ep
            for ep in ex_parts
        )
    }
    return [p.as_posix() for p in sorted(out)]


def list_lean_files(
    root: Path, *paths: str, include_untracked: bool = True, excludes: tuple[str, ...] = ()
) -> list[Path]:
    """List `.lean` repo-relative paths via `git ls-files` (with `rglob` fallback)."""
    return [
        Path(s)
        for s in list_lean_file_strs(
            root, *paths, include_untracked=include_untracked, excludes=excludes
        )
    ]


def compute_import_closure(
    roots: Iterable[str], root: Path, *, import_cache: dict[str, list[ImportStmt]] | None = None
) -> set[str]:
    """Compute transitive import closure of `roots` across local `.lean` files."""
    cache = import_cache if import_cache is not None else {}
    root_str = os.fspath(root)
    seen: set[str] = set()
    stack = list(roots)
    while stack:
        mod = stack.pop()
        if mod in seen:
            continue
        seen.add(mod)
        imps = cache.get(mod)
        if imps is None:
            path_str = os.path.join(root_str, mod.replace(".", "/") + ".lean")
            if not os.path.isfile(path_str):
                continue
            with open(path_str, "r", encoding="utf-8") as fh:
                _, imps = _parse_imports_lines(fh)
            cache[mod] = imps
        for imp in imps:
            if imp.module not in seen:
                stack.append(imp.module)
    return seen


def bfs_rdeps(
    seeds: Iterable[str], rgraph: Mapping[str, Iterable[str]], *, max_rdeps: int | None = None
) -> list[str] | None:
    """Run BFS over `rgraph` from `seeds`, returning `None` if `max_rdeps` exceeded."""
    seed_list = sorted(set(seeds))
    if not seed_list:
        return []
    if max_rdeps is not None and len(seed_list) > max_rdeps:
        return None
    seen = set(seed_list)
    q: collections.deque[str] = collections.deque(seed_list)
    while q:
        cur = q.popleft()
        for nxt in rgraph.get(cur, ()):
            if nxt not in seen:
                seen.add(nxt)
                if max_rdeps is not None and len(seen) > max_rdeps:
                    return None
                q.append(nxt)
    return sorted(seen)


LAKE_TRACE_MODES: frozenset[str] = frozenset({"graph", "lake"})
LAKE_EDIT_KINDS: frozenset[str] = frozenset({"olean", "ir", "proof"})


def lake_trace_rdeps(
    seeds: Iterable[str],
    rev_imports: Mapping[str, Iterable[tuple[str, ImportStmt]]],
    is_module_map: Mapping[str, bool],
    *,
    edit_kind: str = "olean",
    seed_edit_kinds: Mapping[str, str] | None = None,
    max_rdeps: int | None = None,
) -> list[str] | None:
    """Compute exact Lean 4.37 / Lake 5.0 reverse rebuild closure for `seeds`.

    Mirrors `ModuleImportInfo.addImport` (`Lake/Build/Module.lean:358-446`):
      - `trans`: `.olean` / `transTrace` (normal `import` stops after 1 hop;
        `public import` propagates; `public meta import` injects `meta` here).
      - `meta`: `.olean + .ir.sig + .ir` / `metaTransTrace` (propagates
        unconditionally across ALL imports, including private `import`, and
        rebuilds every `meta import` / `public meta import` consumer).
      - `all`: `.olean + .server + .private + .ir.sig + .ir` / `allTransTrace`
        (rebuilds `import all` consumers).
      - `legacy`: non-`module` transitive trace (`legacyTransTrace`).
    """
    if edit_kind not in LAKE_EDIT_KINDS:
        raise ValueError(f"invalid edit_kind {edit_kind!r}; expected one of {sorted(LAKE_EDIT_KINDS)}")
    seed_list = sorted(set(seeds))
    if not seed_list:
        return []
    if max_rdeps is not None and len(seed_list) > max_rdeps:
        return None

    rebuilt: set[str] = set(seed_list)
    dirty_ch: set[tuple[str, str]] = set()
    q: collections.deque[tuple[str, str]] = collections.deque()

    def _add_ch(mod: str, ch: str) -> None:
        key = (mod, ch)
        if key not in dirty_ch:
            dirty_ch.add(key)
            q.append(key)

    for s in seed_list:
        sk = seed_edit_kinds.get(s, edit_kind) if seed_edit_kinds is not None else edit_kind
        if sk not in LAKE_EDIT_KINDS:
            raise ValueError(f"invalid seed edit_kind {sk!r} for {s}")
        if sk == "olean":
            _add_ch(s, "trans")
            _add_ch(s, "meta")
            _add_ch(s, "all")
            _add_ch(s, "legacy")
        elif sk == "ir":
            _add_ch(s, "meta")
            _add_ch(s, "all")
            _add_ch(s, "legacy")
        else:  # "proof"
            _add_ch(s, "all")
            _add_ch(s, "legacy")

    while q:
        b, ch = q.popleft()
        for a, imp in rev_imports.get(b, ()):
            a_is_mod = is_module_map.get(a, True)
            if ch == "legacy":
                _add_ch(a, "legacy")
                if not a_is_mod and a not in rebuilt:
                    rebuilt.add(a)
                    if max_rdeps is not None and len(rebuilt) > max_rdeps:
                        return None
            elif ch == "all":
                if imp.is_all:
                    _add_ch(a, "all")
                    if a_is_mod and a not in rebuilt:
                        rebuilt.add(a)
                        if max_rdeps is not None and len(rebuilt) > max_rdeps:
                            return None
            elif ch == "meta":
                _add_ch(a, "meta")
                if imp.is_meta:
                    if not imp.is_all:
                        _add_ch(a, "all")
                        if a_is_mod and a not in rebuilt:
                            rebuilt.add(a)
                            if max_rdeps is not None and len(rebuilt) > max_rdeps:
                                return None
                    if imp.is_public:
                        _add_ch(a, "trans")
            elif ch == "trans":
                if not imp.is_all and not imp.is_meta:
                    _add_ch(a, "all")
                    if a_is_mod and a not in rebuilt:
                        rebuilt.add(a)
                        if max_rdeps is not None and len(rebuilt) > max_rdeps:
                            return None
                    if imp.is_public:
                        _add_ch(a, "trans")

    return sorted(rebuilt)


def _non_proof_code_lines(text: str) -> list[str]:
    """Return non-empty cleaned lines outside `theorem`/`lemma` proof bodies (after `:=`)."""
    raw_lines = text.splitlines()
    cleaned, doc_opens = _strip_lean_lines(text)
    cleaned_lines = cleaned.splitlines()
    while len(cleaned_lines) < len(raw_lines):
        cleaned_lines.append("")
    while len(doc_opens) < len(raw_lines):
        doc_opens.append(False)

    out: list[str] = []
    in_thm: tuple[int, bool] | None = None  # (decl_indent, seen_assign)

    for idx, raw in enumerate(raw_lines):
        code = cleaned_lines[idx].strip()
        indent = len(raw) - len(raw.lstrip())
        is_doc_start = doc_opens[idx]
        without_attrs = ANY_ATTR_RE.sub("", code).strip() if code else ""

        if in_thm is not None:
            decl_indent, _ = in_thm
            if indent <= decl_indent and (
                is_doc_start
                or code.startswith("@[")
                or (without_attrs and TOP_DECL_RE.match(without_attrs))
            ):
                in_thm = None

        if not code:
            continue

        if in_thm is None:
            m_decl = DECL_RE.match(without_attrs)
            if m_decl and m_decl.group(1) in ("theorem", "lemma"):
                if ":=" in code:
                    sig_prefix = code.split(":=", 1)[0].rstrip()
                    out.append(f"{sig_prefix} :=")
                    in_thm = (indent, True)
                else:
                    out.append(code)
                    in_thm = (indent, False)
            else:
                out.append(code)
        else:
            decl_indent, seen_assign = in_thm
            if not seen_assign:
                if ":=" in code:
                    sig_prefix = code.split(":=", 1)[0].rstrip()
                    out.append(f"{sig_prefix} :=")
                    in_thm = (decl_indent, True)
                else:
                    out.append(code)
            # Lines strictly inside proof body after `:=` are excluded.
    return out


def classify_lean_diff_edit_kind(base_text: str, head_text: str) -> str:
    """Conservatively classify a `.lean` edit as `'proof'` or `'olean'`.

    Returns `'proof'` ONLY when both versions are `module` files with identical
    import headers and identical cleaned code outside `theorem`/`lemma` proof
    bodies (comments, docstrings, whitespace, or proof-body-only changes).
    """
    base_mod, base_imps = parse_imports_text(base_text)
    head_mod, head_imps = parse_imports_text(head_text)
    if not (base_mod and head_mod):
        return "olean"
    base_sig = [(i.module, i.is_public, i.is_meta, i.is_all) for i in base_imps]
    head_sig = [(i.module, i.is_public, i.is_meta, i.is_all) for i in head_imps]
    if base_sig != head_sig:
        return "olean"
    if _non_proof_code_lines(base_text) == _non_proof_code_lines(head_text):
        return "proof"
    return "olean"


def classify_git_edit_kind(root: Path, rel_str: str, base: str | None) -> str:
    """Classify a workspace `.lean` file against `base` as `'proof'` or `'olean'`."""
    if not base:
        return "olean"
    base_ref = base
    if run_git(root, "rev-parse", "--verify", f"{base}^{{commit}}").returncode != 0:
        return "olean"
    mb = run_git(root, "merge-base", base, "HEAD")
    if mb.returncode == 0 and mb.stdout.strip():
        base_ref = mb.stdout.strip()
    old = run_git(root, "show", f"{base_ref}:{rel_str}")
    if old.returncode != 0:
        return "olean"
    p = root / rel_str
    if not p.is_file():
        return "olean"
    return classify_lean_diff_edit_kind(old.stdout, p.read_text(encoding="utf-8"))


def _scan_import_all_one(args: tuple[str, str]) -> list[tuple[str, ImportStmt]]:
    """Parse header imports of one file and return any `import all` statements."""
    root_str, rel_str = args
    full_str = os.path.join(root_str, rel_str)
    if not os.path.isfile(full_str):
        return []
    with open(full_str, "r", encoding="utf-8") as fh:
        _, imps = _parse_imports_lines(fh)
    return [(rel_str, imp) for imp in imps if imp.is_all]


_DEFAULT_MODSYS_IMPORT_ALL_ROOTS: tuple[str, ...] = (
    "LeanQbe",
    "LeanQbeTest",
    "LeanQbeBootstrap0Test",
)
_EXTRA_IMPORT_ALL_ROOTS: tuple[str, ...] = (
    "bv_decide_qbe",
    "sundance_tactic",
    "tier1",
    "attest",
    "examples",
    "bench/grind_checkers",
)
IMPORT_ALL_SCAN_ROOTS: tuple[str, ...] = (
    *_DEFAULT_MODSYS_IMPORT_ALL_ROOTS,
    *_EXTRA_IMPORT_ALL_ROOTS,
)


def scan_import_all_sites(
    root: Path,
    *,
    roots: tuple[str, ...] = IMPORT_ALL_SCAN_ROOTS,
    allowlist: AbstractSet[str] | Mapping[str, AbstractSet[str]] | None = None,
) -> list[tuple[str, ImportStmt]]:
    """Return `(rel_path, ImportStmt)` for every non-allowlisted `import all` under `roots`."""
    eff_roots = (
        IMPORT_ALL_SCAN_ROOTS
        if roots == _DEFAULT_MODSYS_IMPORT_ALL_ROOTS
        else roots
    )
    present_roots = tuple(r for r in eff_roots if (root / r).is_dir())
    if not present_roots:
        return []
    rel_paths = list_lean_files(
        root,
        *present_roots,
        excludes=(
            "Kraken", "LeanQbe/Bedrock2",
            "native", "archive", "third_party", ".lake", ".git",
        ),
    )
    root_str = os.fspath(root)
    work_items = [
        (root_str, rel.as_posix())
        for rel in rel_paths
        if ".lake" not in rel.parts and ".git" not in rel.parts
    ]
    raw_hits: list[tuple[str, ImportStmt]] = []
    for file_hits in _map_fork_or_inline(
        _scan_import_all_one, work_items, threshold=256, chunksize=128
    ):
        if file_hits:
            raw_hits.extend(file_hits)
    if allowlist is None:
        return raw_hits
    hits: list[tuple[str, ImportStmt]] = []
    for rel_str, imp in raw_hits:
        if isinstance(allowlist, Mapping):
            if imp.module in allowlist.get(rel_str, ()):
                continue
        elif rel_str in allowlist:
            continue
        hits.append((rel_str, imp))
    return hits


def collect_lean_rdeps(
    root: Path,
    seeds: Iterable[str],
    *,
    lean_rel_paths: Iterable[Path | str] | None = None,
    read_imports_fn: Callable[[Path], Iterable[str | ImportStmt]] | None = None,
    barrels: AbstractSet[str] = BARRELS,
    max_rdeps: int | None = None,
    trace_mode: str = "graph",
    edit_kind: str = "olean",
    seed_edit_kinds: Mapping[str, str] | None = None,
) -> list[str] | None:
    """Build non-barrel reverse-import closure of `seeds`.

    `trace_mode`:
      - `'graph'` (default): treats all import edges uniformly (backward-compatible BFS).
      - `'lake'`: exact Lean 4.37 / Lake 5.0 trace propagation (`transTrace`,
        `metaTransTrace`, `allTransTrace`, `legacyTransTrace`) parameterized by
        `edit_kind` (`'olean'`, `'ir'`, `'proof'`) or per-seed `seed_edit_kinds`.
    """
    if trace_mode not in LAKE_TRACE_MODES:
        raise ValueError(f"invalid trace_mode {trace_mode!r}; expected one of {sorted(LAKE_TRACE_MODES)}")
    seed_set = set(seeds)
    if not seed_set:
        return []
    if max_rdeps is not None and len(seed_set) > max_rdeps:
        return None
    raw_paths = list(lean_rel_paths) if lean_rel_paths is not None else list_lean_files(root)

    if trace_mode == "lake":
        rev_imports: dict[str, list[tuple[str, ImportStmt]]] = collections.defaultdict(list)
        is_module_map: dict[str, bool] = {}
        for raw_rel in raw_paths:
            rel = raw_rel if isinstance(raw_rel, Path) else Path(raw_rel)
            if is_kraken_path(rel) or is_standalone_non_lake_path(rel):
                continue
            mod = rel_path_to_mod(rel)
            if mod in barrels:
                continue
            if read_imports_fn is not None:
                raw_imps = list(read_imports_fn(rel))
                if raw_imps and isinstance(raw_imps[0], ImportStmt):
                    is_module_map[mod] = True
                    stmts = [i for i in raw_imps if isinstance(i, ImportStmt)]
                else:
                    is_module_map[mod] = False
                    stmts = [
                        ImportStmt(line=0, module=str(i), is_public=True)
                        for i in raw_imps
                    ]
            else:
                full = root / rel
                if not full.is_file():
                    continue
                uses_mod, stmts = parse_imports(full)
                is_module_map[mod] = uses_mod
            for imp in stmts:
                if imp.module not in barrels:
                    rev_imports[imp.module].append((mod, imp))
        return lake_trace_rdeps(
            seed_set,
            rev_imports,
            is_module_map,
            edit_kind=edit_kind,
            seed_edit_kinds=seed_edit_kinds,
            max_rdeps=max_rdeps,
        )

    rgraph: dict[str, list[str]] = collections.defaultdict(list)
    for raw_rel in raw_paths:
        rel = raw_rel if isinstance(raw_rel, Path) else Path(raw_rel)
        if is_kraken_path(rel) or is_standalone_non_lake_path(rel):
            continue
        mod = rel_path_to_mod(rel)
        if mod in barrels:
            continue
        if read_imports_fn is not None:
            imps = (
                i.module if isinstance(i, ImportStmt) else str(i)
                for i in read_imports_fn(rel)
            )
        else:
            full = root / rel
            if not full.is_file():
                continue
            imps = (imp.module for imp in parse_imports(full)[1])
        for imp_mod in imps:
            if imp_mod not in barrels:
                rgraph[imp_mod].append(mod)
    return bfs_rdeps(seed_set, rgraph, max_rdeps=max_rdeps)


def classify_module_arch(
    root: Path,
    mod: str,
    cache: dict[str, str],
    stack: set[str] | None = None,
    *,
    c_gen: AbstractSet[str] = frozenset(),
    x64_only: AbstractSet[str] = frozenset(),
    arm_only: AbstractSet[str] = frozenset(),
    recurse_prefixes: tuple[str, ...] | None = None,
    missing_status: str = "generic",
    import_cache: dict[str, list[ImportStmt]] | None = None,
) -> str:
    """Classify a Lean module as `generic`, `x64`, `arm64`, or `conflict`."""
    if mod in cache:
        return cache[mod]
    if mod in c_gen:
        cache[mod] = "generic"
        return "generic"
    if mod in x64_only or mod == "LeanQbeAmd64" or mod.startswith(X64_PFX):
        cache[mod] = "x64"
        return "x64"
    if mod in arm_only or mod == "LeanQbeArm64" or mod.startswith(ARM_PFX):
        cache[mod] = "arm64"
        return "arm64"
    cur_stack = stack if stack is not None else set()
    if mod in cur_stack:
        return "generic"
    p = root / mod_to_rel_path(mod)
    if not p.is_file():
        return missing_status
    if import_cache is not None and mod in import_cache:
        imps = import_cache[mod]
    else:
        _, imps = parse_imports(p)
        if import_cache is not None:
            import_cache[mod] = imps

    arches: set[str] = set()
    nxt = cur_stack | {mod}
    for imp in imps:
        im = imp.module
        if im in c_gen:
            continue
        is_direct = (
            im in ("LeanQbeAmd64", "LeanQbeArm64") or im in x64_only or im in arm_only
            or im.startswith(X64_PFX) or im.startswith(ARM_PFX)
        )
        if recurse_prefixes is not None and not is_direct and not im.startswith(recurse_prefixes):
            continue
        sub = classify_module_arch(
            root, im, cache, nxt, c_gen=c_gen, x64_only=x64_only, arm_only=arm_only,
            recurse_prefixes=recurse_prefixes, missing_status=missing_status,
            import_cache=import_cache,
        )
        if sub in ("x64", "arm64", "conflict"):
            arches.add(sub)
    res = (
        "conflict" if ("conflict" in arches or {"x64", "arm64"} <= arches)
        else "x64" if "x64" in arches
        else "arm64" if "arm64" in arches
        else "generic"
    )
    cache[mod] = res
    return res


def read_headline_entries(lines: Iterable[str]) -> list[tuple[str, str]]:
    """Parse `<module> <constant>` pairs from headline lines."""
    entries: list[tuple[str, str]] = []
    for raw in lines:
        s = raw.strip()
        if s and not s.startswith("#"):
            parts = s.split()
            if parts[0] == "GROUP":
                continue
            if len(parts) >= 2:
                entries.append((parts[0], parts[1]))
    return entries


def collect_active_headlines(root: Path) -> list[tuple[str, str]]:
    """Collect Tier-0 `<module> <constant>` entries from `scripts/headlines.d/**/*.txt` (excluding `tier1/`)."""
    hdir = root / "scripts" / "headlines.d"
    files = (
        sorted(
            p
            for p in hdir.rglob("*.txt")
            if not p.name.startswith(".") and "tier1" not in p.relative_to(hdir).parts
        )
        if hdir.is_dir()
        else []
    )
    out: list[tuple[str, str]] = []
    for fp in files:
        out.extend(read_headline_entries(fp.read_text(encoding="utf-8").splitlines()))
    return out


def collect_hygiene_violations(
    rel_path: str,
    rep: Mapping[str, object],
    *,
    base_loc: int | None = None,
    changed_lines: AbstractSet[int] | None = None,
    base_long_decls: Mapping[tuple[str, str, str], int] | None = None,
    max_loc: int = DEFAULT_MAX_LOC,
    max_col: int = DEFAULT_MAX_COL,
    max_proof_thm_loc: int = DEFAULT_MAX_PROOF_THM_LOC,
    max_decl_loc: int | None = None,
    first_long_line_only: bool = False,
    banned_label: str = "forbidden token",
    ban_all_import_all: bool = False,
    import_all_allowlist: AbstractSet[str] = frozenset(),
) -> list[str]:
    """Format static hygiene violations from an `audit_lean_source` report."""
    eff_max_decl = max_proof_thm_loc if max_decl_loc is None else max_decl_loc
    errs: list[str] = []
    loc = int(rep["loc"])  # type: ignore[arg-type]
    if rep["over_loc"]:
        if base_loc is not None and base_loc >= max_loc:
            if loc > base_loc:
                errs.append(
                    f"{rel_path}: grandfathered file grew {base_loc} -> {loc} LOC (>= {max_loc})"
                )
        else:
            errs.append(f"{rel_path}: {loc} LOC >= {max_loc}")

    long_lines: list[dict[str, object]] = rep["long_lines"]  # type: ignore[assignment]
    if rel_path in LONG_LINE_ALLOWLIST:
        long_lines = []
    if changed_lines is not None and not is_proof_shard_path(rel_path):
        active_long_lines = [
            ln_info for ln_info in long_lines if int(ln_info["line"]) in changed_lines
        ]
    else:
        active_long_lines = long_lines
    for ln_info in (active_long_lines[:1] if first_long_line_only else active_long_lines):
        errs.append(f"{rel_path}:{ln_info['line']}: line width {ln_info['cols']} > {max_col}")

    errs.extend(
        f"{rel_path}:{ln}: merge conflict marker"
        for ln in rep["conflicts"]  # type: ignore[attr-defined]
    )
    bad_all: list[int] = rep["bad_import_all"]  # type: ignore[assignment]
    proof_all: list[int] = rep["proof_import_all"]  # type: ignore[assignment]
    errs.extend(f"{rel_path}:{ln}: forbidden `import all`" for ln in bad_all)
    errs.extend(
        f"{rel_path}:{ln}: forbidden `import all` in Proof/ shard"
        for ln in proof_all if ln not in bad_all
    )
    if ban_all_import_all and rel_path not in import_all_allowlist:
        flagged_all = set(bad_all) | set(proof_all)
        all_lines: list[int] = rep.get("import_all_lines", [])  # type: ignore[assignment]
        errs.extend(
            f"{rel_path}:{ln}: forbidden `import all` (M5 repo-wide ban)"
            for ln in all_lines if ln not in flagged_all
        )
    errs.extend(
        f"{rel_path}:{hit['line']}: {banned_label} in `{hit['text']}`"
        for hit in rep["banned_hits"]  # type: ignore[attr-defined]
        if not is_allowed_banned_line(rel_path, str(hit["text"]))
    )
    errs.extend(
        f"{rel_path}:{ln}: @[expose] on theorem/lemma"
        for ln in rep["expose_on_thm"]  # type: ignore[attr-defined]
    )
    errs.extend(
        f"{rel_path}:{s['theorem_line']}: theorem/lemma inside file-level "
        f"`@[expose] public section` (line {s['section_line']})"
        for s in rep["proof_expose_section"]  # type: ignore[attr-defined]
    )

    raw_long_decls = rep.get("long_decls")
    if raw_long_decls is not None:
        is_proof_shard = is_proof_shard_path(rel_path)
        for d in raw_long_decls:  # type: ignore[attr-defined]
            d_kind = str(d["kind"])
            d_name = str(d["name"])
            d_ns = str(d.get("ns", ""))
            d_start = int(d["start_line"])
            d_end = int(d["end_line"])
            d_lines = int(d["lines"])
            if not is_proof_shard and changed_lines is not None:
                if not any(d_start <= ln <= d_end for ln in changed_lines):
                    continue
                key = (d_ns, d_kind, d_name)
                if (
                    base_long_decls is not None
                    and d_name != "<anon>"
                    and key in base_long_decls
                    and base_long_decls[key] > eff_max_decl
                ):
                    if d_lines > base_long_decls[key]:
                        errs.append(
                            f"{rel_path}:{d_start}: grandfathered {d_kind} `{d_name}` "
                            f"grew {base_long_decls[key]} -> {d_lines} lines "
                            f"(> {eff_max_decl})"
                        )
                    continue
            errs.append(
                f"{rel_path}:{d_start}: {d_kind} `{d_name}` is "
                f"{d_lines} lines > {eff_max_decl} (L{d_start}-L{d_end})"
            )
    else:
        errs.extend(
            f"{rel_path}:{t['start_line']}: theorem `{t['name']}` is "
            f"{t['lines']} lines > {max_proof_thm_loc} (L{t['start_line']}-L{t['end_line']})"
            for t in rep["proof_long_theorems"]  # type: ignore[attr-defined]
        )
    return errs


def _scan_forbidden_one(args: tuple[str, str]) -> list[str]:
    """Scan one relative `.lean` file under `root_str` for banned tokens/axioms."""
    root_str, rel_str = args
    full_str = os.path.join(root_str, rel_str)
    if not os.path.isfile(full_str):
        return [f"{rel_str}: tracked file missing from working tree"]
    with open(full_str, "r", encoding="utf-8") as fh:
        raw_txt = fh.read()
    is_polyfill = rel_str.lstrip("./") in EXTERN_C_INLINE_POLYFILL_ALLOWLIST
    if not is_polyfill and not FORBIDDEN_TOKENS_PRE_RE.search(raw_txt):
        return []
    cleaned = strip_lean_code(raw_txt)
    has_tok = bool(FORBIDDEN_TOKENS_PRE_RE.search(cleaned))
    has_opaque = is_polyfill and ("opaque" in cleaned)
    if not has_tok and not has_opaque:
        return []
    hits: list[str] = []
    for lineno, line in enumerate(cleaned.splitlines(), 1):
        if not line:
            continue
        if (
            (has_tok and (
                AXIOM_DECL_RE.search(line)
                or (BANNED_TOKEN_RE.search(line) and not is_allowed_banned_line(rel_str, line))
            ))
            or (has_opaque and _POLYFILL_OPAQUE_RE.search(line))
        ):
            hits.append(f"{rel_str}:{lineno}: {line.strip()}")
    if has_tok and "native" in cleaned and "true" in cleaned:
        for m in _MULTILINE_NATIVE_CFG_RE.finditer(cleaned):
            ln_no = cleaned.count(chr(10), 0, m.start()) + 1
            hit_str = f"{rel_str}:{ln_no}: {m.group(0).replace(chr(10), ' ')}"
            if hit_str not in hits:
                hits.append(hit_str)
    if has_tok and "@[" in cleaned and ("extern" in cleaned or "implemented_by" in cleaned):
        for m in BANNED_ATTR_RE.finditer(cleaned):
            full = _ATTR_BLOCK_RE.match(cleaned, m.start())
            if full is not None and is_allowed_extern_attr(rel_str, full.group(0)):
                continue
            hits.append(f"{rel_str}:{cleaned.count(chr(10), 0, m.start()) + 1}: {m.group(0)}")
    return hits


_SCAN_CACHE_MAX_ENTRIES = 30000


def _scan_cache_version() -> str:
    """Return a short hash invalidating cached clean verdicts if scanner rules change."""
    h = hashlib.sha256()
    h.update(b"lexer:v2:r49\0")
    for pat in (
        FORBIDDEN_TOKENS_PRE_RE.pattern,
        BANNED_TOKEN_RE.pattern,
        BANNED_ATTR_RE.pattern,
        AXIOM_DECL_RE.pattern,
        _ATTR_BLOCK_RE.pattern,
        _EXTERN_C_INLINE_ATTR_RE.pattern,
        _POLYFILL_OPAQUE_RE.pattern,
        _MULTILINE_NATIVE_CFG_RE.pattern,
    ):
        h.update(pat.encode("utf-8"))
        h.update(b"\0")
    for rel in sorted(EXTERN_C_INLINE_POLYFILL_ALLOWLIST):
        h.update(f"polyfill:{rel}\0".encode("utf-8"))
    for rel in sorted(EXTERN_C_INLINE_FFI_ALLOWLIST):
        h.update(f"ffi:{rel}\0".encode("utf-8"))
    for rel in sorted(SORRY_AX_NEGATIVE_TEST_ALLOWLIST):
        h.update(f"sorryax:{rel}\0".encode("utf-8"))
    for rel, toks in sorted(BANNED_TOKEN_ALLOWLIST.items()):
        h.update(f"tok:{rel}:{','.join(sorted(toks))}\0".encode("utf-8"))
    return h.hexdigest()[:16]


def _forbidden_scan_cache_path() -> Path | None:
    """Return path to `~/.cache/lean-qbe/forbidden_scan.json`, or None if disabled."""
    if os.environ.get("LEANQBE_NO_SCAN_CACHE") == "1":
        return None
    xdg = os.environ.get("XDG_CACHE_HOME") or os.path.join(os.path.expanduser("~"), ".cache")
    return Path(xdg) / "lean-qbe" / "forbidden_scan.json"


def _load_clean_blob_cache(cache_path: Path | None, version: str) -> set[str]:
    """Load clean git-blob cache keys matching `version`."""
    if cache_path is None or not cache_path.is_file():
        return set()
    try:
        data = json.loads(cache_path.read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return set()
    if not isinstance(data, dict) or data.get("version") != version:
        return set()
    keys = data.get("clean")
    return {k for k in keys if isinstance(k, str)} if isinstance(keys, list) else set()


def _save_clean_blob_cache(
    cache_path: Path | None, version: str, known_clean: set[str], new_clean: set[str]
) -> None:
    """Atomically merge `new_clean` blob keys into the persistent scan cache."""
    if cache_path is None or not new_clean:
        return
    try:
        merged = _load_clean_blob_cache(cache_path, version) | known_clean | new_clean
        if len(merged) > _SCAN_CACHE_MAX_ENTRIES:
            keep = set(new_clean)
            for k in sorted(merged):
                if len(keep) >= _SCAN_CACHE_MAX_ENTRIES:
                    break
                keep.add(k)
            merged = keep
        cache_path.parent.mkdir(parents=True, exist_ok=True)
        tmp = cache_path.with_name(f"{cache_path.name}.tmp.{os.getpid()}")
        payload = json.dumps({"version": version, "clean": sorted(merged)}, separators=(",", ":"))
        tmp.write_text(payload, encoding="utf-8")
        os.replace(tmp, cache_path)
    except OSError:
        pass


def _scan_forbidden_git_index(
    root: Path, excludes: tuple[str, ...]
) -> tuple[list[str], dict[str, str], set[str]] | None:
    """Collect sorted `.lean` paths, clean tracked blob SHAs, and untracked/dirty exclusions."""
    ex_args = [f":(exclude){ex}" for ex in excludes]
    ls_res = run_git(root, "ls-files", "-s", "-z", "--cached", "*.lean", *ex_args, text=False)
    if ls_res.returncode != 0:
        return None
    diff_res = run_git(root, "diff-files", "--name-only", "-z", "*.lean", *ex_args, text=False)
    untr_res = run_git(
        root, "ls-files", "-z", "--others", "--exclude-standard", "*.lean", *ex_args, text=False
    )
    if diff_res.returncode != 0 or untr_res.returncode != 0:
        return None

    dirty_or_untracked: set[str] = set()
    for raw_b in diff_res.stdout.split(b"\0"):
        if raw_b and raw_b.endswith(b".lean"):
            dirty_or_untracked.add(raw_b.decode("utf-8"))
    untracked: set[str] = set()
    for raw_b in untr_res.stdout.split(b"\0"):
        if raw_b and raw_b.endswith(b".lean") and raw_b != b".lean" and not raw_b.endswith(b"/.lean"):
            rel = raw_b.decode("utf-8")
            untracked.add(rel)
            dirty_or_untracked.add(rel)

    blob_by_rel: dict[str, str] = {}
    all_rels: set[str] = set(untracked)
    for rec in ls_res.stdout.split(b"\0"):
        if not rec:
            continue
        meta, _, path_b = rec.partition(b"\t")
        if not path_b.endswith(b".lean") or path_b == b".lean" or path_b.endswith(b"/.lean"):
            continue
        rel = path_b.decode("utf-8")
        all_rels.add(rel)
        parts = meta.split()
        if len(parts) == 3 and parts[2] == b"0":
            sha = parts[1].decode("ascii")
            if rel in blob_by_rel:
                dirty_or_untracked.add(rel)
            else:
                blob_by_rel[rel] = sha
        else:
            dirty_or_untracked.add(rel)

    if not any("//" in s or s.startswith("./") for s in all_rels):
        sorted_rels = sorted(all_rels, key=lambda s: s.split("/"))
    else:
        sorted_rels = [p.as_posix() for p in sorted(Path(s) for s in all_rels)]
    return sorted_rels, blob_by_rel, dirty_or_untracked


def scan_forbidden_tokens_with_count(
    root: Path, *, subdir: str | None = None
) -> tuple[int, list[str]]:
    """Scan tracked/untracked non-Kraken `.lean` files (optionally restricted to `subdir`)."""
    excludes = (
        "Kraken", "Kraken*.lean", "LeanQbe/Bedrock2", "LeanQbeBedrock2.lean",
        "Att2Intel.lean", "Bedrock2C.lean",
    )
    sub_norm = subdir.strip().strip("/") if subdir else ""
    sub_pfx = f"{sub_norm}/" if sub_norm else ""
    root_str = os.fspath(root)
    cache_path = _forbidden_scan_cache_path()
    cache_ver = _scan_cache_version() if cache_path is not None else ""
    git_info = _scan_forbidden_git_index(root, excludes) if cache_path is not None else None

    if git_info is None:
        all_rels = [rel.as_posix() for rel in list_lean_files(root, excludes=excludes)]
        if sub_pfx:
            all_rels = [r for r in all_rels if r.startswith(sub_pfx)]
        total_files = len(all_rels)
        items = [(root_str, r) for r in all_rels]
        clean_keys: set[str] = set()
        key_by_rel: dict[str, str] = {}
    else:
        sorted_rels, blob_by_rel, dirty_or_untracked = git_info
        if sub_pfx:
            sorted_rels = [r for r in sorted_rels if r.startswith(sub_pfx)]
        total_files = len(sorted_rels)
        clean_keys = _load_clean_blob_cache(cache_path, cache_ver)
        items = []
        key_by_rel = {}
        for rel_str in sorted_rels:
            sha = blob_by_rel.get(rel_str)
            if sha is not None and rel_str not in dirty_or_untracked:
                is_allowlisted = (
                    rel_str.lstrip("./") in EXTERN_C_INLINE_POLYFILL_ALLOWLIST
                    or rel_str.lstrip("./") in EXTERN_C_INLINE_FFI_ALLOWLIST
                    or rel_str.lstrip("./") in SORRY_AX_NEGATIVE_TEST_ALLOWLIST
                    or rel_str.lstrip("./") in BANNED_TOKEN_ALLOWLIST
                )
                ckey = f"{sha}:{rel_str}" if is_allowlisted else sha
                if ckey in clean_keys and os.path.isfile(os.path.join(root_str, rel_str)):
                    continue
                key_by_rel[rel_str] = ckey
            items.append((root_str, rel_str))

    hits: list[str] = []
    dirty_hits_rels: set[str] = set()
    for (_, rel_str), file_hits in zip(
        items,
        _map_fork_or_inline(_scan_forbidden_one, items, threshold=64, chunksize=128),
    ):
        if file_hits:
            hits.extend(file_hits)
            dirty_hits_rels.add(rel_str)

    if key_by_rel:
        new_clean = {
            ckey for rel_str, ckey in key_by_rel.items()
            if rel_str not in dirty_hits_rels
        }
        _save_clean_blob_cache(cache_path, cache_ver, clean_keys, new_clean)

    return total_files, hits


def scan_forbidden_tokens(root: Path, *, subdir: str | None = None) -> list[str]:
    """Scan all tracked/untracked non-Kraken `.lean` files for banned tokens/axioms."""
    _, hits = scan_forbidden_tokens_with_count(root, subdir=subdir)
    return hits


def classify_scope_paths(files: Iterable[str]) -> str:
    """Classify changed paths into `class0`, `x64`, `arm64`, or `full`."""
    items = [ln.strip() for ln in files if ln.strip()]
    if not items:
        return "full"
    if all(
        (not f.endswith(".lean")) and (not FORBIDDEN_CLASS0_RE.match(f)) and CLASS0_RE.fullmatch(f)
        for f in items
    ):
        return "class0"
    lean_files = [f for f in items if f.endswith(".lean")]
    nonlean_files = [f for f in items if not f.endswith(".lean")]
    if (
        lean_files
        and all(X64_LEAN_RE.fullmatch(f) and "Arm64" not in f for f in lean_files)
        and all(X64_NONLEAN_RE.fullmatch(f) for f in nonlean_files)
    ):
        return "x64"
    if (
        lean_files
        and all(
            ARM64_LEAN_RE.fullmatch(f) and "X64" not in f and "Amd64" not in f for f in lean_files
        )
        and all(ARM64_NONLEAN_RE.fullmatch(f) for f in nonlean_files)
    ):
        return "arm64"
    return "full"


def _batch_read_git_blobs(root: Path, rev: str, rel_paths: list[str]) -> dict[str, str]:
    """Read tracked blobs at `rev` using one `git cat-file --batch` invocation."""
    out: dict[str, str] = {}
    if not rel_paths:
        return out
    newline_paths = [r for r in rel_paths if "\n" in r]
    batch_paths = [r for r in rel_paths if "\n" not in r]
    for rel in newline_paths:
        res = run_git(root, "show", f"{rev}:{rel}")
        if res.returncode == 0:
            out[rel] = res.stdout
    if not batch_paths:
        return out
    payload = "".join(f"{rev}:{rel}\n" for rel in batch_paths).encode("utf-8")
    proc = subprocess.run(
        ["git", "-C", str(root), "cat-file", "--batch"],
        input=payload,
        capture_output=True,
        check=False,
    )
    if proc.returncode != 0:
        for rel in batch_paths:
            res = run_git(root, "show", f"{rev}:{rel}")
            if res.returncode == 0:
                out[rel] = res.stdout
        return out
    buf = proc.stdout
    pos = 0
    for rel in batch_paths:
        nl = buf.find(b"\n", pos)
        if nl == -1:
            break
        hdr = buf[pos:nl].decode("utf-8", errors="replace")
        pos = nl + 1
        if hdr.endswith(" missing") or hdr.endswith(" ambiguous"):
            continue
        parts = hdr.rsplit(" ", 2)
        if len(parts) != 3:
            continue
        obj_type, size = parts[1], int(parts[2])
        raw_blob = buf[pos : pos + size]
        pos += size + 1
        if obj_type == "blob":
            out[rel] = raw_blob.decode("utf-8")
    return out


def _batch_diff_changed_lines(
    root: Path, base_ref: str, rel_paths: list[str]
) -> dict[str, set[int]]:
    """Run batched `git diff -U0` across `rel_paths` and return `{rel: {1-based lines}}`."""
    out: dict[str, set[int]] = {}
    if not rel_paths:
        return out
    if len(rel_paths) > 200:
        d_res = run_git(
            root, "-c", "core.quotepath=false", "diff", "-U0",
            "--no-renames", "--src-prefix=a/", "--dst-prefix=b/",
            base_ref, "--", "*.lean",
        )
        if d_res.returncode == 0:
            out.update(parse_diff_changed_lines(d_res.stdout))
        return out
    d_res = run_git(
        root, "-c", "core.quotepath=false", "diff", "-U0",
        "--no-renames", "--src-prefix=a/", "--dst-prefix=b/",
        base_ref, "--", *rel_paths,
    )
    if d_res.returncode == 0:
        out.update(parse_diff_changed_lines(d_res.stdout))
    return out


def _hygiene_worker(
    args: tuple[str, str, set[str] | None],
) -> tuple[str, dict[str, object] | None, list[str]]:
    """Audit one changed `.lean` file and check its local imports."""
    root_str, rel_path, tracked_lean = args
    full_str = os.path.join(root_str, rel_path)
    if not os.path.isfile(full_str):
        return rel_path, None, []
    with open(full_str, "r", encoding="utf-8") as fh:
        text = fh.read()
    rep = audit_lean_source(
        rel_path, text, max_loc=DEFAULT_MAX_LOC, max_col=DEFAULT_MAX_COL,
        max_proof_thm_loc=DEFAULT_MAX_PROOF_THM_LOC,
        max_decl_loc=DEFAULT_MAX_DECL_LOC,
    )
    imp_errs = (
        check_tracked_local_imports(Path(root_str), rel_path, text, tracked_lean)
        if tracked_lean is not None
        else []
    )
    return rel_path, rep, imp_errs


def _audit_base_long_decls_worker(
    args: tuple[str, str],
) -> tuple[str, dict[tuple[str, str, str], int]]:
    """Audit `base_txt` to build the grandfathered long-decl baseline map."""
    rel_path, base_txt = args
    base_rep = audit_lean_source(
        rel_path, base_txt, max_loc=DEFAULT_MAX_LOC,
        max_col=DEFAULT_MAX_COL,
        max_proof_thm_loc=DEFAULT_MAX_PROOF_THM_LOC,
        max_decl_loc=DEFAULT_MAX_DECL_LOC,
    )
    base_long_decls: dict[tuple[str, str, str], int] = {}
    for bd in base_rep["long_decls"]:  # type: ignore[attr-defined]
        bname = str(bd["name"])
        if bname == "<anon>":
            continue
        bkey = (str(bd.get("ns", "")), str(bd["kind"]), bname)
        blines = int(bd["lines"])
        if blines > base_long_decls.get(bkey, 0):
            base_long_decls[bkey] = blines
    return rel_path, base_long_decls


def run_preflight_lean_hygiene(root: Path, base: str) -> tuple[int, list[str]]:
    """Run static `.lean` hygiene over files changed since `base` + working tree."""
    changed: set[str] = set()
    cmds = [("diff", "--name-only", "HEAD"), ("ls-files", "--others", "--exclude-standard")]
    base_tree_ref: str | None = None
    if run_git(root, "rev-parse", "--verify", f"{base}^{{commit}}").returncode == 0:
        cmds.insert(0, ("diff", "--name-only", f"{base}...HEAD"))
        mb = run_git(root, "merge-base", base, "HEAD")
        base_tree_ref = mb.stdout.strip() if mb.returncode == 0 else base
    elif run_git(root, "rev-parse", "--verify", "HEAD^{commit}").returncode == 0:
        base_tree_ref = "HEAD"

    for git_args in cmds:
        r = run_git(root, *git_args)
        if r.returncode == 0:
            changed.update(
                ln.strip() for ln in r.stdout.splitlines()
                if ln.strip().endswith(".lean")
                and not ln.strip().startswith(
                    ("bv_decide_qbe/", "sundance_tactic/", "tier1/", "native/")
                )
            )

    changed = {
        f for f in changed
        if not f.startswith("archive/")
        and not is_kraken_path(f)
        and not is_bedrock2_frozen_path(f)
    }

    tracked_lean: set[str] | None = None
    tr_res = run_git(root, "ls-files", "-z", "--cached", text=False)
    if tr_res.returncode == 0:
        tracked_lean = {
            b.decode("utf-8")
            for b in tr_res.stdout.split(b"\0")
            if b and b.endswith(b".lean")
        }

    sorted_changed = sorted(changed)
    root_str = os.fspath(root)
    worker_args = [(root_str, f, tracked_lean) for f in sorted_changed]
    file_results = _map_fork_or_inline(
        _hygiene_worker, worker_args, threshold=32, chunksize=16
    )

    needs_base_files: list[str] = []
    needs_diff_files: list[str] = []
    for f, rep, _ in file_results:
        if rep is None:
            continue
        if rep["over_loc"] or rep["long_lines"] or rep["long_decls"]:
            needs_base_files.append(f)
            if rep["long_lines"] or rep["long_decls"]:
                needs_diff_files.append(f)

    base_blobs: dict[str, str] = {}
    diff_lines_by_file: dict[str, set[int]] = {}
    base_long_decls_by_file: dict[str, dict[tuple[str, str, str], int]] = {}
    if needs_base_files and base_tree_ref is not None:
        base_blobs = _batch_read_git_blobs(root, base_tree_ref, needs_base_files)
        diff_targets = [f for f in needs_diff_files if f in base_blobs]
        if diff_targets:
            diff_lines_by_file = _batch_diff_changed_lines(root, base_tree_ref, diff_targets)
        long_decl_items = [
            (f, base_blobs[f])
            for f, rep, _ in file_results
            if rep is not None and rep["long_decls"] and f in base_blobs
        ]
        if long_decl_items:
            for rel_f, bmap in _map_fork_or_inline(
                _audit_base_long_decls_worker, long_decl_items, threshold=16
            ):
                base_long_decls_by_file[rel_f] = bmap

    errs: list[str] = []
    for f, rep, imp_errs in file_results:
        if rep is None:
            continue
        base_txt = base_blobs.get(f)
        base_loc = len(base_txt.splitlines()) if base_txt is not None else None
        changed_lines = (
            diff_lines_by_file.get(f, set())
            if (base_txt is not None and (rep["long_lines"] or rep["long_decls"]))
            else None
        )
        base_long_decls = base_long_decls_by_file.get(f)
        errs.extend(
            collect_hygiene_violations(
                f, rep, base_loc=base_loc, changed_lines=changed_lines,
                base_long_decls=base_long_decls,
            )
        )
        errs.extend(imp_errs)
    return len(changed), errs


_FORK_CFN_CACHE: dict[tuple[str, str], frozenset[str] | None] | None = None


def _ensure_c0_layout():
    """Lazily import `c0_layout` while avoiding duplicate `lean_imports` loads."""
    sys.modules.setdefault("lean_imports", sys.modules[__name__])
    scripts_dir = str(Path(__file__).resolve().parent)
    if scripts_dir not in sys.path:
        sys.path.insert(0, scripts_dir)
    import c0_layout  # noqa: E402
    return c0_layout


def _tcb_c0_file_worker(
    args: tuple[str, str, set[int], str | None],
) -> list[str]:
    """Check P0-1 `unsafe` diff guard and C0 Spec/Proofs rules for one `.lean` file."""
    c0_layout = _ensure_c0_layout()

    root_str, rel, changed_lines, prefetched_text = args
    in_c0_scope = c0_layout.find_scope_for_new_tree(rel) is not None
    if not in_c0_scope and not changed_lines:
        return []
    if prefetched_text is not None:
        raw_text = prefetched_text
    else:
        full_str = os.path.join(root_str, rel)
        if not os.path.isfile(full_str):
            return []
        with open(full_str, "r", encoding="utf-8") as fh:
            raw_text = fh.read()

    if not in_c0_scope:
        if "unsafe" not in raw_text and "-/" not in raw_text:
            return []
        if not any(ch in raw_text for ch in _WEIRD_NEWLINES):
            raw_lines = raw_text.splitlines()
            if not any(
                1 <= ln <= len(raw_lines)
                and ("unsafe" in raw_lines[ln - 1] or "-/" in raw_lines[ln - 1])
                for ln in changed_lines
            ):
                return []
        else:
            raw_lines = raw_text.splitlines()
    else:
        raw_lines = raw_text.splitlines()

    cleaned_lines = strip_lean_code(raw_text).splitlines()
    while len(cleaned_lines) < len(raw_lines):
        cleaned_lines.append("")

    errs: list[str] = []
    if changed_lines:
        n_clean = len(cleaned_lines)
        for ln in sorted(changed_lines):
            if 1 <= ln <= n_clean:
                code = cleaned_lines[ln - 1].strip()
                if code and "unsafe" in code and UNSAFE_TOKEN_RE.search(code):
                    if (
                        rel == "scripts/AuditAxioms.lean"
                        and "unsafe enableInitializersExecution" in code
                    ):
                        continue
                    if rel in UNSAFE_ALLOWLIST:
                        continue
                    errs.append(f"{rel}:{ln}: forbidden TCB token `unsafe` in `{code[:90]}`")

    if in_c0_scope:
        cfn_cache = _FORK_CFN_CACHE if _FORK_CFN_CACHE is not None else {}
        errs.extend(
            c0_layout.check_changed_file(
                rel,
                raw_text,
                cleaned_lines,
                changed_lines,
                Path(root_str),
                raw_lines=raw_lines,
                cfn_cache=cfn_cache,
                fail_on_gf_r7=True,
            )
        )
    return errs


def run_preflight_tcb_c0_guards(root: Path, base: str) -> tuple[int, list[str]]:
    """Run P0-1 TCB (`unsafe`) diff guard and C0 per-function Spec/Proofs guards."""
    global _FORK_CFN_CACHE
    c0_layout = _ensure_c0_layout()

    base_ref: str | None = None
    if run_git(root, "rev-parse", "--verify", f"{base}^{{commit}}").returncode == 0:
        mb = run_git(root, "merge-base", base, "HEAD")
        base_ref = mb.stdout.strip() if (mb.returncode == 0 and mb.stdout.strip()) else base
    elif run_git(root, "rev-parse", "--verify", "HEAD^{commit}").returncode == 0:
        base_ref = "HEAD"

    changed_lines_map: dict[str, set[int]] = {}
    prefetched: dict[str, str] = {}

    def _add_full_file_lines(*git_args: str) -> None:
        res = run_git(root, *git_args, text=False)
        if res.returncode != 0:
            return
        for raw_b in res.stdout.split(b"\0"):
            if not raw_b:
                continue
            rel = raw_b.decode("utf-8")
            if rel not in changed_lines_map:
                p = root / rel
                if p.is_file():
                    txt = p.read_text(encoding="utf-8")
                    prefetched[rel] = txt
                    changed_lines_map[rel] = set(range(1, len(txt.splitlines()) + 1))

    if base_ref is not None:
        diff_res = run_git(
            root, "-c", "core.quotepath=false",
            "diff", "-U0", "--no-renames", "--diff-filter=ACMR",
            "--src-prefix=a/", "--dst-prefix=b/",
            base_ref, "--", "*.lean",
        )
        if diff_res.returncode == 0:
            changed_lines_map.update(parse_diff_changed_lines(diff_res.stdout))
        name_res = run_git(
            root, "-c", "core.quotepath=false",
            "diff", "--name-only", "-z", "--no-renames", "--diff-filter=ACMR",
            base_ref, "--", "*.lean",
            text=False,
        )
        if name_res.returncode == 0:
            for raw_b in name_res.stdout.split(b"\0"):
                if raw_b:
                    changed_lines_map.setdefault(raw_b.decode("utf-8"), set())
    else:
        _add_full_file_lines("ls-files", "-z", "--cached", "--", "*.lean")

    _add_full_file_lines(
        "ls-files", "-z", "--others", "--exclude-standard", "--", "*.lean"
    )

    root_str = os.fspath(root)
    work_items: list[tuple[str, str, set[int], str | None]] = []
    touched_scopes: dict[str, object] = {}
    for rel in sorted(changed_lines_map):
        if rel.startswith("archive/") or is_kraken_path(rel):
            continue
        if not os.path.isfile(os.path.join(root_str, rel)):
            continue
        found = c0_layout.find_scope_for_new_tree(rel)
        if found is not None:
            touched_scopes[found[0].name] = found[0]
        work_items.append((root_str, rel, changed_lines_map[rel], prefetched.get(rel)))

    cfn_cache: dict[tuple[str, str], frozenset[str] | None] = {}
    for scope in touched_scopes.values():
        c0_layout.extract_scope_all_cfns(scope, root, cfn_cache)

    errs: list[str] = []
    prev_cache = _FORK_CFN_CACHE
    _FORK_CFN_CACHE = cfn_cache
    try:
        for file_errs in _map_fork_or_inline(
            _tcb_c0_file_worker, work_items, threshold=32, chunksize=16
        ):
            if file_errs:
                errs.extend(file_errs)
    finally:
        _FORK_CFN_CACHE = prev_cache

    errs.extend(c0_layout.check_legacy_ratchet(changed_lines_map, base_ref, root, cfn_cache=cfn_cache))
    return len(changed_lines_map), errs


def _cli_main(argv: list[str] | None = None) -> int:
    args = list(sys.argv[1:] if argv is None else argv)
    if not args:
        print(
            "Usage: lean_imports.py "
            "<preflight-hygiene|preflight-tcb-c0|classify-stdin|scan-forbidden>",
            file=sys.stderr,
        )
        return 2
    cmd = args[0]
    if cmd == "preflight-hygiene":
        base = args[1] if len(args) > 1 else "HEAD~1"
        root = Path(args[2]).resolve() if len(args) > 2 else Path.cwd()
        count, errs = run_preflight_lean_hygiene(root, base)
        if errs:
            print("\n".join(f"FAIL: {e}" for e in errs[:40]), file=sys.stderr)
            return 1
        print(f"preflight .lean hygiene: OK ({count} changed file(s))")
        return 0
    if cmd == "preflight-tcb-c0":
        base = args[1] if len(args) > 1 else "HEAD~1"
        root = Path(args[2]).resolve() if len(args) > 2 else Path.cwd()
        count, errs = run_preflight_tcb_c0_guards(root, base)
        if errs:
            print("\n".join(f"FAIL: {e}" for e in errs[:40]), file=sys.stderr)
            return 1
        print(f"preflight P0-1 / Kissat guards: OK ({count} changed .lean file(s))")
        return 0
    if cmd == "classify-stdin":
        print(classify_scope_paths(sys.stdin))
        return 0
    if cmd == "scan-forbidden":
        subdir: str | None = None
        rest = args[1:]
        pos_args: list[str] = []
        idx = 0
        while idx < len(rest):
            if rest[idx] == "--dir":
                if idx + 1 >= len(rest):
                    print("scan-forbidden: --dir requires a relative directory", file=sys.stderr)
                    return 2
                subdir = rest[idx + 1]
                idx += 2
            elif rest[idx].startswith("--dir="):
                subdir = rest[idx].split("=", 1)[1]
                idx += 1
            else:
                pos_args.append(rest[idx])
                idx += 1
        target_root = Path(pos_args[0]).resolve() if pos_args else Path.cwd()
        n_files, hits = scan_forbidden_tokens_with_count(target_root, subdir=subdir)
        if hits:
            print("\n".join(hits[:50]), file=sys.stderr)
            return 1
        if subdir:
            print(
                f"token scan ({subdir}): OK ({n_files} .lean files, "
                "0 axiom / 0 sorry / 0 native_decide)"
            )
        return 0
    print(f"unknown subcommand: {cmd}", file=sys.stderr)
    return 2


if __name__ == "__main__":
    sys.exit(_cli_main())
