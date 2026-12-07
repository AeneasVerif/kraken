#!/usr/bin/env python3
"""Deterministic synthetic scaling benchmark generators for CPC (`tools/cpc/`).

Generates paired `.smt2` (SMT-LIB 2.6) and `.cpc` (cvc5 Cooperating Proof
Calculus) unsatisfiable benchmarks across four structural stress families:

  * `chain N`      : Equality transitivity chain of length N (`O(N)` steps/nodes).
  * `double d`     : Binary DAG sharing of depth d (`2^d` unfolded AST nodes,
                     `O(d)` DAG nodes and `nary_cong` steps; tests DAG immunity).
  * `resolution N` : Propositional Horn/unit resolution chain of length N.
  * `scopes D`     : Nested `assume-push` / `step-pop` scope stack of depth D.

All generators stream directly to output files in `O(1)` working memory so
`N = 100,000+` (and `1,000,000+`) scales smoothly, produce byte-identical
deterministic output across runs, and emit exact expected verdicts & counts.
"""

from __future__ import annotations

import argparse
from dataclasses import asdict, dataclass
import hashlib
import json
from pathlib import Path
import sys
from typing import Any, Callable, TextIO

FAMILIES: tuple[str, ...] = ("chain", "double", "resolution", "scopes")

DEFAULT_SUITE_SPECS: list[tuple[str, int]] = [
    ("chain", 10),
    ("chain", 100),
    ("chain", 1_000),
    ("chain", 10_000),
    ("chain", 100_000),
    ("double", 4),
    ("double", 16),
    ("double", 32),
    ("double", 64),
    ("resolution", 10),
    ("resolution", 100),
    ("resolution", 1_000),
    ("resolution", 10_000),
    ("resolution", 100_000),
    ("scopes", 4),
    ("scopes", 16),
    ("scopes", 64),
    ("scopes", 256),
    ("scopes", 1_000),
]

_WRITE_CHUNK_LINES = 2048


@dataclass(frozen=True)
class ScaleCaseSpec:
    """Exact deterministic specification and expected verdict for a scale case."""

    case_id: str
    family: str
    param: int
    expected_smt2_status: str
    expected_verdict: str
    expected_refutation: bool
    expected_holes: int
    expected_steps: int
    expected_assumes: int
    expected_cmds: int
    max_scope_depth: int
    rules_used: tuple[str, ...]
    corrupt: bool = False
    bv_width: int = 64
    unfolded_nodes_lower_bound: int = 0


@dataclass(frozen=True)
class ScaleCaseMeta:
    """On-disk metadata and SHA-256 checksums for a generated `.smt2`/`.cpc` pair."""

    spec: ScaleCaseSpec
    smt2_path: str
    cpc_path: str
    smt2_bytes: int
    cpc_bytes: int
    smt2_sha256: str
    cpc_sha256: str

    def to_flat_dict(self) -> dict[str, Any]:
        data = asdict(self.spec)
        data["rules_used"] = ",".join(self.spec.rules_used)
        data.update(
            {
                "smt2_path": self.smt2_path,
                "cpc_path": self.cpc_path,
                "smt2_bytes": self.smt2_bytes,
                "cpc_bytes": self.cpc_bytes,
                "smt2_sha256": self.smt2_sha256,
                "cpc_sha256": self.cpc_sha256,
            }
        )
        return data


class _BufferedWriter:
    """Line-buffered writer minimizing syscall overhead at 100k+ lines."""

    def __init__(self, stream: TextIO, chunk_lines: int = _WRITE_CHUNK_LINES) -> None:
        self._stream = stream
        self._chunk_lines = chunk_lines
        self._buf: list[str] = []

    def line(self, text: str) -> None:
        self._buf.append(text)
        if len(self._buf) >= self._chunk_lines:
            self.flush()

    def raw(self, text: str) -> None:
        if self._buf:
            self.flush()
        self._stream.write(text)

    def flush(self) -> None:
        if self._buf:
            self._stream.write("\n".join(self._buf) + "\n")
            self._buf.clear()


def compute_spec(
    family: str,
    param: int,
    *,
    bv_width: int = 64,
    corrupt: bool = False,
) -> ScaleCaseSpec:
    """Return the exact deterministic spec and expected verdict for `(family, param)`."""
    if family not in FAMILIES:
        raise ValueError(f"unknown family {family!r}; expected one of {FAMILIES}")
    if param < 1:
        raise ValueError(f"param must be >= 1, got {param}")
    if bv_width < 1:
        raise ValueError(f"bv_width must be >= 1, got {bv_width}")

    suffix = "_corrupt" if corrupt else ""
    case_id = f"{family}_{param}{suffix}"
    expected_verdict = "reject" if corrupt else "accept"
    expected_refutation = not corrupt

    if family == "chain":
        rules = ("contra",) if param == 1 else ("trans", "contra")
        return ScaleCaseSpec(
            case_id=case_id,
            family=family,
            param=param,
            expected_smt2_status="unsat",
            expected_verdict=expected_verdict,
            expected_refutation=expected_refutation,
            expected_holes=0,
            expected_steps=param,
            expected_assumes=param + 1,
            expected_cmds=4 * param + 4,
            max_scope_depth=0,
            rules_used=rules,
            corrupt=corrupt,
            bv_width=bv_width,
        )

    if family == "double":
        return ScaleCaseSpec(
            case_id=case_id,
            family=family,
            param=param,
            expected_smt2_status="unsat",
            expected_verdict=expected_verdict,
            expected_refutation=expected_refutation,
            expected_holes=0,
            expected_steps=param + 1,
            expected_assumes=2,
            expected_cmds=3 * param + 7,
            max_scope_depth=0,
            rules_used=("nary_cong", "contra"),
            corrupt=corrupt,
            bv_width=bv_width,
            unfolded_nodes_lower_bound=1 << (param + 1),
        )

    if family == "resolution":
        return ScaleCaseSpec(
            case_id=case_id,
            family=family,
            param=param,
            expected_smt2_status="unsat",
            expected_verdict=expected_verdict,
            expected_refutation=expected_refutation,
            expected_holes=0,
            expected_steps=param,
            expected_assumes=param + 1,
            expected_cmds=3 * param + 1,
            max_scope_depth=0,
            rules_used=("resolution",),
            corrupt=corrupt,
            bv_width=bv_width,
        )

    # family == "scopes"
    if param == 1:
        expected_steps = 2
        rules = ("scope", "contra")
    else:
        expected_steps = 2 * param
        rules = ("trans", "scope", "contra")
    expected_cmds = 6 * param + 3
    return ScaleCaseSpec(
        case_id=case_id,
        family=family,
        param=param,
        expected_smt2_status="unsat",
        expected_verdict=expected_verdict,
        expected_refutation=expected_refutation,
        expected_holes=0,
        expected_steps=expected_steps,
        expected_assumes=1,
        expected_cmds=expected_cmds,
        max_scope_depth=param,
        rules_used=rules,
        corrupt=corrupt,
        bv_width=bv_width,
    )


def _write_smt2_footer(w: _BufferedWriter, with_get_proof: bool) -> None:
    w.line("(check-sat)")
    if with_get_proof:
        w.line("(get-proof)")
    w.flush()


def _stream_chain(
    smt2_out: TextIO,
    cpc_out: TextIO,
    param: int,
    *,
    with_get_proof: bool,
    corrupt: bool,
) -> None:
    sw = _BufferedWriter(smt2_out)
    cw = _BufferedWriter(cpc_out)

    sw.line("(set-logic QF_LIA)")
    sw.line("(set-info :status unsat)")
    for i in range(param + 1):
        decl = f"(declare-const x{i} Int)"
        sw.line(decl)
        cw.line(decl)

    for i in range(param):
        sw.line(f"(assert (= x{i} x{i + 1}))")
        cw.line(f"(define @t{i} () (= x{i} x{i + 1}))")
    sw.line(f"(assert (not (= x0 x{param})))")
    _write_smt2_footer(sw, with_get_proof)

    cw.line(f"(define @goal () (= x0 x{param}))")
    cw.line("(define @ngoal () (not @goal))")
    for i in range(param):
        cw.line(f"(assume @a{i} @t{i})")
    cw.line("(assume @an @ngoal)")

    if param == 1:
        prem_pair = "@a0 @a0" if corrupt else "@a0 @an"
        cw.line(f"(step @p1 false :rule contra :premises ({prem_pair}))")
    else:
        cw.line("(step @p1 (= x0 x2) :rule trans :premises (@a0 @a1))")
        for i in range(2, param):
            cw.line(f"(step @p{i} (= x0 x{i + 1}) :rule trans :premises (@p{i - 1} @a{i}))")
        final_concl = "true" if corrupt else "false"
        cw.line(f"(step @p{param} {final_concl} :rule contra :premises (@p{param - 1} @an))")
    cw.flush()


def _stream_let_chain(
    sw: _BufferedWriter, prefix: str, base_var: str, depth: int
) -> None:
    """Stream nested SMT-LIB2 `let` doubling chain without deep recursion."""
    for i in range(1, depth + 1):
        op = "bvadd" if i % 2 == 1 else "bvand"
        prev = base_var if i == 1 else f"{prefix}{i - 1}"
        sw.line(f"(let (({prefix}{i} ({op} {prev} {prev})))")
    sw.raw(f"{prefix}{depth}")
    for _ in range(depth):
        sw.raw(")")


def _stream_double(
    smt2_out: TextIO,
    cpc_out: TextIO,
    param: int,
    *,
    bv_width: int,
    with_get_proof: bool,
    corrupt: bool,
) -> None:
    sw = _BufferedWriter(smt2_out)
    cw = _BufferedWriter(cpc_out)

    sw.line("(set-logic QF_BV)")
    sw.line("(set-info :status unsat)")
    for v in ("x", "y"):
        decl = f"(declare-const {v} (_ BitVec {bv_width}))"
        sw.line(decl)
        cw.line(decl)

    sw.line("(assert (= x y))")
    sw.line("(assert (not (=")
    _stream_let_chain(sw, "t", "x", param)
    sw.raw("\n")
    _stream_let_chain(sw, "s", "y", param)
    sw.line(")))")
    _write_smt2_footer(sw, with_get_proof)

    for i in range(1, param + 1):
        op = "bvadd" if i % 2 == 1 else "bvand"
        pt = "x" if i == 1 else f"@t{i - 1}"
        ps = "y" if i == 1 else f"@s{i - 1}"
        cw.line(f"(define @t{i} () ({op} {pt} {pt}))")
        cw.line(f"(define @s{i} () ({op} {ps} {ps}))")
    cw.line(f"(define @eq_d () (= @t{param} @s{param}))")
    cw.line("(define @neq_d () (not @eq_d))")
    cw.line("(assume @p0 (= x y))")
    cw.line("(assume @p_neg @neq_d)")

    for i in range(1, param + 1):
        cw.line(
            f"(step @p{i} (= @t{i} @s{i}) :rule nary_cong "
            f":premises (@p{i - 1} @p{i - 1}) :args (@t{i}))"
        )
    final_prem = "@p0 @p_neg" if corrupt else f"@p{param} @p_neg"
    cw.line(f"(step @p{param + 1} false :rule contra :premises ({final_prem}))")
    cw.flush()


def _stream_resolution(
    smt2_out: TextIO,
    cpc_out: TextIO,
    param: int,
    *,
    with_get_proof: bool,
    corrupt: bool,
) -> None:
    sw = _BufferedWriter(smt2_out)
    cw = _BufferedWriter(cpc_out)

    sw.line("(set-logic QF_UF)")
    sw.line("(set-info :status unsat)")
    for i in range(param):
        decl = f"(declare-const b{i} Bool)"
        sw.line(decl)
        cw.line(decl)

    sw.line("(assert b0)")
    cw.line("(assume @a0 b0)")
    for i in range(1, param):
        clause = f"(or (not b{i - 1}) b{i})"
        sw.line(f"(assert {clause})")
        cw.line(f"(assume @a{i} {clause})")
    neg_last = f"(not b{param - 1})"
    sw.line(f"(assert {neg_last})")
    cw.line(f"(assume @an {neg_last})")
    _write_smt2_footer(sw, with_get_proof)

    if param == 1:
        pol = "false" if corrupt else "true"
        cw.line(f"(step @p1 false :rule resolution :premises (@a0 @an) :args ({pol} b0))")
    else:
        cw.line("(step @p1 b1 :rule resolution :premises (@a0 @a1) :args (true b0))")
        for i in range(2, param):
            cw.line(
                f"(step @p{i} b{i} :rule resolution "
                f":premises (@p{i - 1} @a{i}) :args (true b{i - 1}))"
            )
        pol = "false" if corrupt else "true"
        cw.line(
            f"(step @p{param} false :rule resolution "
            f":premises (@p{param - 1} @an) :args ({pol} b{param - 1}))"
        )
    cw.flush()


def _stream_scopes(
    smt2_out: TextIO,
    cpc_out: TextIO,
    param: int,
    *,
    with_get_proof: bool,
    corrupt: bool,
) -> None:
    sw = _BufferedWriter(smt2_out)
    cw = _BufferedWriter(cpc_out)

    sw.line("(set-logic QF_LIA)")
    sw.line("(set-info :status unsat)")
    for i in range(param + 1):
        decl = f"(declare-const a{i} Int)"
        sw.line(decl)
        cw.line(decl)

    sw.raw("(assert (not ")
    for i in range(param):
        if i > 0 and i % 64 == 0:
            sw.raw("\n")
        sw.raw(f"(=> (= a{i} a{i + 1}) ")
    sw.raw(f"(= a0 a{param})")
    # Close D implications + outer `not` + outer `assert`.
    close_parens = ")" * (param + 2)
    sw.line(close_parens)
    _write_smt2_footer(sw, with_get_proof)

    for i in range(param):
        cw.line(f"(define @e{i} () (= a{i} a{i + 1}))")
    cw.line(f"(define @goal () (= a0 a{param}))")
    cw.line(f"(define @f{param - 1} () (=> @e{param - 1} @goal))")
    for i in range(param - 2, -1, -1):
        cw.line(f"(define @f{i} () (=> @e{i} @f{i + 1}))")
    cw.line("(assume @neg (not @f0))")

    for i in range(param):
        cw.line(f"(assume-push @h{i} @e{i})")

    if param == 1:
        innermost = "@h0"
    else:
        cw.line("(step @t1 (= a0 a2) :rule trans :premises (@h0 @h1))")
        for i in range(2, param):
            cw.line(f"(step @t{i} (= a0 a{i + 1}) :rule trans :premises (@t{i - 1} @h{i}))")
        innermost = f"@t{param - 1}"

    pop_start = 1 if corrupt else 0
    for i in range(param - 1, pop_start - 1, -1):
        prem = innermost if i == param - 1 else f"@s{i + 1}"
        cw.line(f"(step-pop @s{i} @f{i} :rule scope :premises ({prem}))")
    top_scope = f"@s{pop_start}"
    cw.line(f"(step @final false :rule contra :premises ({top_scope} @neg))")
    cw.flush()


_STREAMERS: dict[str, Callable[..., None]] = {
    "chain": _stream_chain,
    "double": _stream_double,
    "resolution": _stream_resolution,
    "scopes": _stream_scopes,
}


def stream_case(
    family: str,
    param: int,
    smt2_out: TextIO,
    cpc_out: TextIO,
    *,
    bv_width: int = 64,
    with_get_proof: bool = False,
    corrupt: bool = False,
) -> ScaleCaseSpec:
    """Stream `.smt2` and `.cpc` contents to text streams and return exact spec."""
    spec = compute_spec(family, param, bv_width=bv_width, corrupt=corrupt)
    if family == "double":
        _stream_double(
            smt2_out,
            cpc_out,
            param,
            bv_width=bv_width,
            with_get_proof=with_get_proof,
            corrupt=corrupt,
        )
    else:
        _STREAMERS[family](
            smt2_out,
            cpc_out,
            param,
            with_get_proof=with_get_proof,
            corrupt=corrupt,
        )
    return spec


def _file_digest_and_size(path: Path) -> tuple[str, int]:
    digest = hashlib.sha256()
    size = 0
    with path.open("rb") as fh:
        while True:
            chunk = fh.read(1024 * 1024)
            if not chunk:
                break
            digest.update(chunk)
            size += len(chunk)
    return digest.hexdigest(), size


def write_case(
    family: str,
    param: int,
    smt2_path: Path,
    cpc_path: Path,
    *,
    bv_width: int = 64,
    with_get_proof: bool = False,
    corrupt: bool = False,
) -> ScaleCaseMeta:
    """Write a deterministic `.smt2` + `.cpc` pair to disk and return metadata."""
    smt2_path.parent.mkdir(parents=True, exist_ok=True)
    cpc_path.parent.mkdir(parents=True, exist_ok=True)
    with smt2_path.open("w", encoding="utf-8", newline="\n") as sfh, cpc_path.open(
        "w", encoding="utf-8", newline="\n"
    ) as cfh:
        spec = stream_case(
            family,
            param,
            sfh,
            cfh,
            bv_width=bv_width,
            with_get_proof=with_get_proof,
            corrupt=corrupt,
        )
    s_sha, s_sz = _file_digest_and_size(smt2_path)
    c_sha, c_sz = _file_digest_and_size(cpc_path)
    return ScaleCaseMeta(
        spec=spec,
        smt2_path=str(smt2_path),
        cpc_path=str(cpc_path),
        smt2_bytes=s_sz,
        cpc_bytes=c_sz,
        smt2_sha256=s_sha,
        cpc_sha256=c_sha,
    )


def generate_suite(
    out_dir: Path,
    specs: list[tuple[str, int]] | None = None,
    *,
    bv_width: int = 64,
    with_get_proof: bool = False,
    include_corrupt: bool = False,
) -> dict[str, Any]:
    """Generate a deterministic scaling suite and write `manifest.{json,tsv}`."""
    out_dir.mkdir(parents=True, exist_ok=True)
    chosen = specs if specs is not None else list(DEFAULT_SUITE_SPECS)
    records: list[ScaleCaseMeta] = []

    for family, param in chosen:
        variants = [False, True] if include_corrupt else [False]
        for is_corrupt in variants:
            case_spec = compute_spec(
                family, param, bv_width=bv_width, corrupt=is_corrupt
            )
            smt2_path = out_dir / f"{case_spec.case_id}.smt2"
            cpc_path = out_dir / f"{case_spec.case_id}.cpc"
            meta = write_case(
                family,
                param,
                smt2_path,
                cpc_path,
                bv_width=bv_width,
                with_get_proof=with_get_proof,
                corrupt=is_corrupt,
            )
            rel_meta = ScaleCaseMeta(
                spec=meta.spec,
                smt2_path=smt2_path.name,
                cpc_path=cpc_path.name,
                smt2_bytes=meta.smt2_bytes,
                cpc_bytes=meta.cpc_bytes,
                smt2_sha256=meta.smt2_sha256,
                cpc_sha256=meta.cpc_sha256,
            )
            records.append(rel_meta)

    flat_rows = [r.to_flat_dict() for r in records]
    manifest = {
        "schema": 1,
        "count": len(flat_rows),
        "cases": flat_rows,
    }
    (out_dir / "manifest.json").write_text(
        json.dumps(manifest, indent=2) + "\n", encoding="utf-8"
    )

    tsv_cols = [
        "case_id",
        "family",
        "param",
        "expected_smt2_status",
        "expected_verdict",
        "expected_refutation",
        "expected_holes",
        "expected_steps",
        "expected_assumes",
        "expected_cmds",
        "max_scope_depth",
        "rules_used",
        "corrupt",
        "smt2_path",
        "cpc_path",
        "smt2_bytes",
        "cpc_bytes",
        "smt2_sha256",
        "cpc_sha256",
    ]
    tsv_lines = ["\t".join(tsv_cols)]
    for row in flat_rows:
        tsv_lines.append("\t".join(str(row[c]) for c in tsv_cols))
    (out_dir / "manifest.tsv").write_text(
        "\n".join(tsv_lines) + "\n", encoding="utf-8"
    )
    return manifest


def _parse_suite_spec_arg(raw: str) -> list[tuple[str, int]]:
    out: list[tuple[str, int]] = []
    for item in raw.split(","):
        token = item.strip()
        if not token:
            continue
        if ":" not in token:
            raise argparse.ArgumentTypeError(
                f"invalid spec {token!r}; expected FAMILY:N (e.g. chain:1000)"
            )
        fam, num_s = token.split(":", 1)
        if fam not in FAMILIES:
            raise argparse.ArgumentTypeError(
                f"unknown family {fam!r}; expected one of {FAMILIES}"
            )
        try:
            n = int(num_s)
        except ValueError as exc:
            raise argparse.ArgumentTypeError(f"invalid integer {num_s!r}") from exc
        if n < 1:
            raise argparse.ArgumentTypeError(f"param must be >= 1, got {n}")
        out.append((fam, n))
    return out


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--family",
        choices=FAMILIES,
        help="single benchmark family to generate",
    )
    parser.add_argument(
        "--param",
        "-n",
        type=int,
        help="size parameter N / d / D for single-case generation",
    )
    parser.add_argument(
        "--out-dir",
        type=Path,
        required=True,
        help="output directory for generated .smt2/.cpc files and manifest",
    )
    parser.add_argument(
        "--suite",
        action="store_true",
        help="generate the full scaling suite + manifest.{json,tsv}",
    )
    parser.add_argument(
        "--specs",
        default=None,
        help="comma-separated FAMILY:N list for --suite (e.g. chain:1000,double:64)",
    )
    parser.add_argument(
        "--bv-width",
        type=int,
        default=64,
        help="bitvector width for `double` family (default: 64)",
    )
    parser.add_argument(
        "--with-get-proof",
        action="store_true",
        help="append `(get-proof)` after `(check-sat)` in .smt2 files",
    )
    parser.add_argument(
        "--corrupt",
        action="store_true",
        help="generate a deliberately invalid proof (`expected_verdict=reject`)",
    )
    parser.add_argument(
        "--include-corrupt",
        action="store_true",
        help="in --suite mode, also emit corrupted reject counterpart for each case",
    )
    parser.add_argument(
        "--json",
        action="store_true",
        help="print JSON summary to stdout",
    )
    args = parser.parse_args(argv)

    if args.suite:
        specs = _parse_suite_spec_arg(args.specs) if args.specs else None
        manifest = generate_suite(
            args.out_dir,
            specs,
            bv_width=args.bv_width,
            with_get_proof=args.with_get_proof,
            include_corrupt=args.include_corrupt,
        )
        if args.json:
            print(json.dumps(manifest, indent=2))
        else:
            print(
                f"generated {manifest['count']} synthetic scaling case(s) "
                f"in {args.out_dir}"
            )
        return 0

    if not args.family or args.param is None:
        parser.error("either --suite or both --family and --param are required")

    spec = compute_spec(
        args.family, args.param, bv_width=args.bv_width, corrupt=args.corrupt
    )
    smt2_path = args.out_dir / f"{spec.case_id}.smt2"
    cpc_path = args.out_dir / f"{spec.case_id}.cpc"
    meta = write_case(
        args.family,
        args.param,
        smt2_path,
        cpc_path,
        bv_width=args.bv_width,
        with_get_proof=args.with_get_proof,
        corrupt=args.corrupt,
    )
    flat = meta.to_flat_dict()
    if args.json:
        print(json.dumps(flat, indent=2))
    else:
        print(
            f"{spec.case_id}: verdict={spec.expected_verdict} "
            f"steps={spec.expected_steps} cmds={spec.expected_cmds} "
            f"depth={spec.max_scope_depth} "
            f"({meta.smt2_bytes}B smt2, {meta.cpc_bytes}B cpc)"
        )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
