#!/usr/bin/env python3
"""Pure-Python CPC1/CPCP wire codec, validator, and adversarial certificate fuzzer.

Implements the exact wire layouts of `Cpc.Wire.{Format,Opcodes}` and
`Sundance.Ref.Wire` so `fuzz_cert_adversarial.py`, `gen_micro_suite.py`, and
`export_leanqbe_vcs.py` share one canonical encoder/validator with zero
duplication.

Adversarial mutations attack every soundness boundary in `Cpc/CheckCore/Src/*`:
- `bvp1_opcode_swap` (`0x0085` <-> `0x0088` magic-byte collision)
- `flag_flip` (`subLfk` / `subLia` / `subLrat` flag mutations)
- `pad8_corrupt` (non-zero 8-byte alignment padding bytes)
- `truncate` (header / section truncation)
- `topo_cycle` (out-of-order topological DAG child or step premise index)
- `dangling_step` (OOB `concl`, `prems`, or `assert` index)
- `corrupt_litmap` / `corrupt_vmap` (duplicate var IDs, zero var, wrong sort)
- `corrupt_bb_split` (invalid B&B split bounds / post-order violation)
- `forge_sub_blob` (corrupted `CC01`/`LFK1`/`ORD1`/`BVP1`/`LRAT` payloads)
- `sat_prob_forged_cert` (satisfiable `PROB` paired with forged/transplanted certs)
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass, field
import json
from pathlib import Path
import random
import shlex
import struct
import subprocess
import sys
import tempfile
from typing import Sequence

CPC_PROB_MAGIC = 0x31435043
CPC_CERT_MAGIC = 0x50435043
CPC_WIRE_VERSION = 1
CPC_NONE_ID = 0xFFFFFFFF

CC01_MAGIC = 0x31304343
LFK1_MAGIC = 0x314B464C
ORD1_MAGIC = 0x3144524F
BVP1_MAGIC = 0x31505642

SORT_BOOL = 0
SORT_INT = 1
SORT_REAL = 2
SORT_BV = 3
SORT_ARRAY = 4
SORT_USORT = 5
SORT_SEQ = 6
SORT_CHAR = 7
SORT_REGLAN = 8
SORT_DT = 9

SYM_FUN = 0
SYM_VAR = 1
SYM_CTOR = 2
SYM_SEL = 3

AR_INLINE0 = 0
AR_INLINE1 = 1
AR_INLINE2 = 2
AR_POOLED = 3
AR_LITERAL = 4
AR_SYMREF = 5
AR_SYMAPP = 6

NOP_SYM_REF = 0x0000
NOP_SYM_APP = 0x0001
NOP_BOOL_TRUE = 0x0002
NOP_BOOL_FALSE = 0x0003
NOP_INT_POS = 0x0004
NOP_INT_NEG = 0x0005
NOP_BV_LIT = 0x0006
NOP_NOT = 0x0008
NOP_AND = 0x0009
NOP_OR = 0x000A
NOP_XOR = 0x000B
NOP_IMPLIES = 0x000C
NOP_EQ = 0x000D
NOP_DISTINCT = 0x000E
NOP_ITE = 0x000F
NOP_INT_NEGOP = 0x0020
NOP_INT_ABS = 0x0021
NOP_INT_ADD = 0x0022
NOP_INT_SUB = 0x0023
NOP_INT_MUL = 0x0024
NOP_INT_LE = 0x0029
NOP_INT_LT = 0x002A
NOP_INT_GE = 0x002B
NOP_INT_GT = 0x002C
NOP_TO_REAL = 0x0030
NOP_REAL_NEGOP = 0x0033
NOP_REAL_ADD = 0x0035
NOP_REAL_SUB = 0x0036
NOP_REAL_MUL = 0x0037
NOP_REAL_LE = 0x003A
NOP_REAL_LT = 0x003B
NOP_REAL_GE = 0x003C
NOP_REAL_GT = 0x003D
NOP_REAL_LIT = 0x003E
NOP_BVNOT = 0x0040
NOP_BVNEG = 0x0041
NOP_BVAND = 0x0043
NOP_BVOR = 0x0044
NOP_BVXOR = 0x0045
NOP_BVADD = 0x0049
NOP_BVSUB = 0x004A
NOP_BVMUL = 0x004B
NOP_BVUDIV = 0x004C
NOP_BVSHL = 0x0051
NOP_BVLSHR = 0x0052
NOP_BVASHR = 0x0053
NOP_BVCOMP = 0x0054
NOP_BVCONCAT = 0x0055
NOP_BVEXTRACT = 0x0056
NOP_BVULT = 0x005C
NOP_BVULE = 0x005D
NOP_BVSLT = 0x0060
NOP_ARRAY_SELECT = 0x0080
NOP_ARRAY_STORE = 0x0081
NOP_FORALL = 0x00A0
NOP_EXISTS = 0x00A1
NOP_DT_TESTER = 0x00A3

STEP_ASSUME = 0x0001
STEP_CNF_AND_POS = 0x0040
STEP_CNF_OR_POS = 0x0042
STEP_SUB_CC = 0x0082
STEP_SUB_LRAT = 0x0083
STEP_SUB_LFK = 0x0084
STEP_SUB_BVP = 0x0085
STEP_SUB_LIA = 0x0087
STEP_SUB_ART = 0x0088
STEP_INSTANTIATE = 0x00C0
STEP_SKOLEMIZE = 0x00C1
STEP_DT_SPLIT = 0x00D0
STEP_DT_INJECTIVE = 0x00D1
STEP_DT_CLASH = 0x00D2
STEP_DT_COLLAPSE_SEL = 0x00D3
STEP_DT_COLLAPSE_TEST = 0x00D4
STEP_DT_CYCLE = 0x00D6

VALID_AR_CODES = frozenset(range(7))


def align8(n: int) -> int:
    return ((n + 7) // 8) * 8


def pad8_bytes(data: bytes) -> bytes:
    rem = len(data) % 8
    return data if rem == 0 else data + b"\x00" * (8 - rem)


def u32s_to_bytes(words: Sequence[int]) -> bytes:
    return b"".join(struct.pack("<I", w & 0xFFFFFFFF) for w in words)


def u64s_to_bytes(words: Sequence[int]) -> bytes:
    return b"".join(struct.pack("<Q", w & 0xFFFFFFFFFFFFFFFF) for w in words)


def int_to_u64(x: int) -> int:
    return x & 0xFFFFFFFFFFFFFFFF


def encode_leb128(n: int) -> bytes:
    out = bytearray()
    while n >= 128:
        out.append((n & 0x7F) | 0x80)
        n >>= 7
    out.append(n)
    return bytes(out)


def encode_lrat_lit(lit: int) -> bytes:
    if lit == 0:
        return b"\x00"
    if lit > 0:
        return encode_leb128(2 * lit)
    return encode_leb128(2 * (-lit) + 1)


def encode_lrat(steps: Sequence[tuple[str, int, Sequence[int], Sequence[int]]]) -> bytes:
    """Encode binary LRAT steps: ('a', id, lits, hints) or ('d', 0, [], del_ids)."""
    out = bytearray()
    for kind, cid, lits, hints in steps:
        if kind == "a":
            out.append(0x61)
            out.extend(encode_leb128(2 * cid))
            for lit in lits:
                out.extend(encode_lrat_lit(lit))
            out.append(0)
            for h in hints:
                out.extend(encode_leb128(2 * h))
            out.append(0)
        elif kind == "d":
            out.append(0x64)
            for did in hints:
                out.extend(encode_leb128(2 * did))
            out.append(0)
        else:
            raise ValueError(f"unknown LRAT step kind {kind!r}")
    return bytes(out)


def encode_lit_map(entries: Sequence[tuple[int, int]]) -> bytes:
    words: list[int] = []
    for var_id, term_id in entries:
        words.extend((var_id, term_id))
    return u32s_to_bytes(words)


def encode_bb_tree(nodes: Sequence[tuple[int, int, int, int, int, int]]) -> bytes:
    words: list[int] = []
    for n in nodes:
        words.extend(n)
    return u32s_to_bytes(words)


def encode_cc01(
    nodes: Sequence[tuple[int, int, int, int]],
    eqs: Sequence[tuple[int, int]],
    diseqs: Sequence[tuple[int, int]],
    goal_lhs: int = 0,
    goal_rhs: int = 0,
) -> bytes:
    words: list[int] = [CC01_MAGIC, len(nodes), len(eqs), len(diseqs), goal_lhs, goal_rhs]
    for tag, sym, a0, a1 in nodes:
        words.extend((tag, sym, a0, a1))
    for u, v in eqs:
        words.extend((u, v))
    for u, v in diseqs:
        words.extend((u, v))
    return u32s_to_bytes(words)


def encode_lfk1_prob(n_vars: int, hyps: Sequence[tuple[int, Sequence[tuple[int, int]]]]) -> bytes:
    tot_terms = sum(len(terms) for _, terms in hyps)
    words: list[int] = [
        LFK1_MAGIC | (n_vars << 32),
        len(hyps) | (tot_terms << 32),
    ]
    for kind, terms in hyps:
        words.append((kind & 0xFF) | (len(terms) << 8))
        for var, coeff in terms:
            words.append(var)
            words.append(int_to_u64(coeff))
    return u64s_to_bytes(words)


def encode_lfk1_cert_i64(weights: Sequence[int]) -> bytes:
    words: list[int] = [len(weights) | (1 << 32), 0]
    for w in weights:
        words.append(int_to_u64(w))
    return u64s_to_bytes(words)


def encode_ord1_prob(n_vars: int, edges: Sequence[tuple[int, int, int]]) -> bytes:
    words: list[int] = [ORD1_MAGIC | (n_vars << 32), len(edges)]
    for u, v, k in edges:
        words.append(u | (v << 32))
        words.append(int_to_u64(k))
    return u64s_to_bytes(words)


def encode_bvpoly_poly(terms: Sequence[tuple[int, int, int]]) -> list[int]:
    words: list[int] = [len(terms)]
    for coeff, m0, m1 in terms:
        words.extend((coeff & 0xFFFFFFFFFFFFFFFF, m0, m1))
    return words


def encode_bvp1_64_prob(
    width: int,
    mode: int,
    lhs_prods: Sequence[tuple[Sequence[tuple[int, int, int]], Sequence[tuple[int, int, int]]]],
    rhs_prods: Sequence[tuple[Sequence[tuple[int, int, int]], Sequence[tuple[int, int, int]]]],
    hyps: Sequence[Sequence[tuple[int, int, int]]],
) -> bytes:
    words: list[int] = [BVP1_MAGIC, width, mode, len(lhs_prods), len(rhs_prods), len(hyps)]
    for a, b in lhs_prods:
        words.extend(encode_bvpoly_poly(a))
        words.extend(encode_bvpoly_poly(b))
    for a, b in rhs_prods:
        words.extend(encode_bvpoly_poly(a))
        words.extend(encode_bvpoly_poly(b))
    for h in hyps:
        words.extend(encode_bvpoly_poly(h))
    return u64s_to_bytes(words)


def encode_bvp1_64_cert(cofactors: Sequence[Sequence[tuple[int, int, int]]]) -> bytes:
    words: list[int] = []
    for q in cofactors:
        words.extend(encode_bvpoly_poly(q))
    return u64s_to_bytes(words)


@dataclass(frozen=True)
class SortRec:
    self_id: int
    kind: int
    a: int = 0
    b: int = 0

    def to_words(self) -> tuple[int, int, int, int]:
        return (self.self_id, self.kind, self.a, self.b)


@dataclass(frozen=True)
class SymRec:
    self_id: int
    kind: int
    arity: int
    ret_sort: int
    arg_pool_off: int = 0

    def to_words(self) -> tuple[int, int, int, int]:
        return (self.self_id, (self.kind & 0xFF) | (self.arity << 8), self.ret_sort, self.arg_pool_off)


@dataclass(frozen=True)
class NodeRec:
    op: int
    ar: int
    sort_id: int
    a0: int = 0
    a1: int = 0

    def to_words(self) -> tuple[int, int, int, int]:
        return (self.a0, self.a1, (self.op & 0xFFFF) | ((self.ar & 0xFFFF) << 16), self.sort_id)


@dataclass(frozen=True)
class StepRec:
    opc: int
    concl: int
    prems: tuple[int, ...] = ()
    args: tuple[int, ...] = ()
    flags: int = 0

    def to_words(self) -> list[int]:
        w0 = (self.opc & 0xFFFF) | ((self.flags & 0xFFFF) << 16)
        return [w0, self.concl, len(self.prems), len(self.args), *self.prems, *self.args]


@dataclass
class ProbSpec:
    sorts: list[SortRec] = field(default_factory=list)
    syms: list[SymRec] = field(default_factory=list)
    nodes: list[NodeRec] = field(default_factory=list)
    pool: list[int] = field(default_factory=list)
    lits: list[int] = field(default_factory=list)
    asserts: list[int] = field(default_factory=list)
    lemmas: list[int] = field(default_factory=list)
    dt_raw: list[int] = field(default_factory=list)

    def encode(self) -> bytes:
        sort_off = 64
        sym_off = align8(sort_off + len(self.sorts) * 16)
        node_off = align8(sym_off + len(self.syms) * 16)
        pool_off = align8(node_off + len(self.nodes) * 16)
        lit_off = align8(pool_off + len(self.pool) * 4)
        assert_off = align8(lit_off + len(self.lits) * 8)
        lemma_off = align8(assert_off + len(self.asserts) * 4)
        dt_off = align8(lemma_off + len(self.lemmas) * 4)
        total = align8(dt_off + len(self.dt_raw) * 4)
        hdr = [
            CPC_PROB_MAGIC,
            CPC_WIRE_VERSION,
            len(self.sorts),
            len(self.syms),
            len(self.nodes),
            len(self.pool),
            len(self.lits),
            len(self.asserts),
            len(self.lemmas),
            len(self.dt_raw),
            total,
            0,
            0,
            0,
            0,
            0,
        ]
        parts = [
            u32s_to_bytes(hdr),
            pad8_bytes(u32s_to_bytes([w for s in self.sorts for w in s.to_words()])),
            pad8_bytes(u32s_to_bytes([w for s in self.syms for w in s.to_words()])),
            pad8_bytes(u32s_to_bytes([w for n in self.nodes for w in n.to_words()])),
            pad8_bytes(u32s_to_bytes(self.pool)),
            pad8_bytes(u64s_to_bytes(self.lits)),
            pad8_bytes(u32s_to_bytes(self.asserts)),
            pad8_bytes(u32s_to_bytes(self.lemmas)),
            pad8_bytes(u32s_to_bytes(self.dt_raw)),
        ]
        blob = b"".join(parts)
        assert len(blob) == total
        return blob


@dataclass
class CertSpec:
    sorts_x: list[SortRec] = field(default_factory=list)
    syms_x: list[SymRec] = field(default_factory=list)
    nodes_x: list[NodeRec] = field(default_factory=list)
    pool_x: list[int] = field(default_factory=list)
    lit_x: list[int] = field(default_factory=list)
    steps: list[StepRec] = field(default_factory=list)
    aux: bytes = b""
    max_depth: int = 0
    scratch_bytes: int = 4096

    def encode(self) -> bytes:
        step_words = [w for st in self.steps for w in st.to_words()]
        hdr = [
            CPC_CERT_MAGIC,
            CPC_WIRE_VERSION,
            len(self.sorts_x),
            len(self.syms_x),
            len(self.nodes_x),
            len(self.pool_x),
            len(self.lit_x),
            len(self.steps),
            len(step_words),
            self.max_depth,
            self.scratch_bytes,
            len(self.aux),
            0,
            0,
            0,
            0,
        ]
        return b"".join(
            [
                u32s_to_bytes(hdr),
                pad8_bytes(u32s_to_bytes([w for s in self.sorts_x for w in s.to_words()])),
                pad8_bytes(u32s_to_bytes([w for s in self.syms_x for w in s.to_words()])),
                pad8_bytes(u32s_to_bytes([w for n in self.nodes_x for w in n.to_words()])),
                pad8_bytes(u32s_to_bytes(self.pool_x)),
                pad8_bytes(u64s_to_bytes(self.lit_x)),
                pad8_bytes(u32s_to_bytes(step_words)),
                pad8_bytes(self.aux),
            ]
        )


def _is_valid_node_op(op: int) -> bool:
    return (
        op <= 0x000F
        or 0x0020 <= op <= 0x003E
        or 0x0040 <= op <= 0x006E
        or 0x0080 <= op <= 0x0082
        or 0x0090 <= op <= 0x0095
        or 0x00A0 <= op <= 0x00A4
        or 0x00B0 <= op <= 0x00D5
    )


def _is_valid_step_op(opc: int) -> bool:
    return (
        0x0001 <= opc <= 0x0004
        or 0x0010 <= opc <= 0x001A
        or 0x0020 <= opc <= 0x003C
        or 0x0040 <= opc <= 0x0054
        or 0x0060 <= opc <= 0x0064
        or 0x0070 <= opc <= 0x0073
        or 0x0080 <= opc <= 0x0088
        or 0x0090 <= opc <= 0x0099
        or 0x00A0 <= opc <= 0x00AC
        or 0x00B0 <= opc <= 0x00B3
        or 0x00C0 <= opc <= 0x00CE
        or 0x00D0 <= opc <= 0x00D9
        or 0x00E0 <= opc <= 0x00E9
    )


def validate_prob_bytes(prob: bytes) -> tuple[bool, str]:
    """Validate structural CPC1 PROB invariants mirroring `Check/Validate.lean`."""
    if len(prob) < 64 or len(prob) >= 0x100000000:
        return False, "bad_len"
    hdr = struct.unpack_from("<16I", prob, 0)
    magic, ver, ns, nsym, nn, npool, nlit, nass, nlem, ndt, pbytes, _rom, r0, r1, r2, r3 = hdr
    if magic != CPC_PROB_MAGIC or ver != CPC_WIRE_VERSION or any((r0, r1, r2, r3)):
        return False, "bad_header"
    if any(x > 0x04000000 for x in (ns, nsym, nn, npool, nlit, nass, nlem, ndt)):
        return False, "count_overflow"

    off = 64
    sections: list[tuple[int, int]] = []
    for raw_len in (ns * 16, nsym * 16, nn * 16, npool * 4, nlit * 8, nass * 4, nlem * 4, ndt * 4):
        sections.append((off, raw_len))
        nxt = align8(off + raw_len)
        if nxt > len(prob):
            return False, "truncated"
        if any(prob[off + raw_len : nxt]):
            return False, "nonzero_pad8"
        off = nxt
    if len(prob) != off or pbytes != off:
        return False, "size_mismatch"

    sort_off, sym_off, node_off, pool_off = sections[0][0], sections[1][0], sections[2][0], sections[3][0]
    assert_off, lemma_off, dt_off = sections[5][0], sections[6][0], sections[7][0]

    for i in range(ns):
        sid, kind, a, b = struct.unpack_from("<4I", prob, sort_off + i * 16)
        if sid != i or kind > SORT_DT:
            return False, "bad_sort"
        if kind == SORT_BV and a == 0:
            return False, "zero_bv_width"
        if kind == SORT_ARRAY and (a >= i or b >= i):
            return False, "array_sort_cycle"
    for i in range(nsym):
        _, w1, _, _ = struct.unpack_from("<4I", prob, sym_off + i * 16)
        if (w1 & 0xFF) > SYM_SEL:
            return False, "bad_sym_kind"

    pool = struct.unpack_from(f"<{npool}I", prob, pool_off) if npool else ()
    for i in range(nn):
        a0, a1, w2, sid = struct.unpack_from("<4I", prob, node_off + i * 16)
        op, ar = w2 & 0xFFFF, w2 >> 16
        if ar not in VALID_AR_CODES or not _is_valid_node_op(op) or sid >= ns:
            return False, "bad_node"
        if ar == AR_INLINE0 and op == NOP_SYM_REF:
            return False, "inline0_symref"
        if ar == AR_INLINE1 and a0 >= i:
            return False, "topo_inline1"
        if ar == AR_INLINE2 and (a0 >= i or a1 >= i):
            return False, "topo_inline2"
        if ar == AR_POOLED:
            if a0 > npool or a1 > npool - a0:
                return False, "pool_oob"
            if op in (NOP_FORALL, NOP_EXISTS):
                if a1 == 0 or pool[a0 + a1 - 1] >= i:
                    return False, "topo_quant"
            elif any(pool[a0 + k] >= i for k in range(a1)):
                return False, "topo_pooled"
        if ar == AR_SYMAPP:
            if a0 > npool or a1 > npool - a0 or a1 < 1:
                return False, "symapp_oob"
            if any(pool[a0 + k] >= i for k in range(1, a1)):
                return False, "topo_symapp"

    for base, cnt in ((assert_off, nass), (lemma_off, nlem)):
        for k in range(cnt):
            if struct.unpack_from("<I", prob, base + k * 4)[0] >= nn:
                return False, "oob_assert_or_lemma"

    pos = 0
    while pos < ndt:
        if pos + 2 > ndt:
            return False, "bad_dt_table"
        nc = struct.unpack_from("<I", prob, dt_off + (pos + 1) * 4)[0]
        pos += 2
        for _ in range(nc):
            if pos + 2 > ndt:
                return False, "bad_dt_ctor"
            nsel = struct.unpack_from("<I", prob, dt_off + (pos + 1) * 4)[0]
            pos += 2 + nsel
            if pos > ndt:
                return False, "bad_dt_sels"
    return True, "ok"


def validate_cert_bytes(prob: bytes, cert: bytes) -> tuple[bool, str]:
    """Validate structural CPCP CERT invariants mirroring `Check/Validate.lean` & `Full.lean`."""
    ok_p, msg_p = validate_prob_bytes(prob)
    if not ok_p:
        return False, f"prob:{msg_p}"
    if len(cert) < 64 or len(cert) >= 0x100000000:
        return False, "cert_bad_len"
    phdr = struct.unpack_from("<16I", prob, 0)
    n_psorts, n_pnodes, n_ppool = phdr[2], phdr[4], phdr[5]
    hdr = struct.unpack_from("<16I", cert, 0)
    magic, ver, nsx, nsymx, nnx, npx, nlx, nst, sw, md, _scr, ab, r0, r1, r2, r3 = hdr
    if magic != CPC_CERT_MAGIC or ver != CPC_WIRE_VERSION or any((r0, r1, r2, r3)):
        return False, "cert_bad_header"
    if any(x > 0x04000000 for x in (nsx, nsymx, nnx, npx, nlx, nst, sw, md)) or ab > 0x20000000:
        return False, "cert_count_overflow"

    off = 64
    secs: list[tuple[int, int]] = []
    for raw_len in (nsx * 16, nsymx * 16, nnx * 16, npx * 4, nlx * 8, sw * 4, ab):
        secs.append((off, raw_len))
        nxt = align8(off + raw_len)
        if nxt > len(cert):
            return False, "cert_truncated"
        if any(cert[off + raw_len : nxt]):
            return False, "cert_nonzero_pad8"
        off = nxt
    if len(cert) != off:
        return False, "cert_size_mismatch"

    total_nodes = n_pnodes + nnx
    step_off, aux_off = secs[5][0], secs[6][0]
    step_ws = struct.unpack_from(f"<{sw}I", cert, step_off) if sw else ()
    pos = 0
    for s in range(nst):
        if pos + 4 > sw:
            return False, "step_truncated"
        w0, concl, np, na = step_ws[pos : pos + 4]
        opc, flags = w0 & 0xFFFF, w0 >> 16
        if not _is_valid_step_op(opc):
            return False, "invalid_step_op"
        if opc == STEP_SUB_ART:
            return False, "sub_art_disabled_phase1"
        if opc == STEP_SUB_LIA and flags != 0:
            return False, "sub_lia_reserved_flags"
        if opc == STEP_SUB_LRAT and flags != 0:
            return False, "sub_lrat_bad_flags"
        if opc == STEP_SUB_LFK and flags > 1:
            return False, "sub_lfk_bad_flags"
        if concl != CPC_NONE_ID and concl >= total_nodes:
            return False, "oob_concl"
        if pos + 4 + np + na > sw:
            return False, "step_body_oob"
        if any(pid >= s for pid in step_ws[pos + 4 : pos + 4 + np]):
            return False, "prem_not_preceding"
        args = step_ws[pos + 4 + np : pos + 4 + np + na]
        if opc == STEP_SUB_LRAT:
            if na != 6:
                return False, "sub_lrat_bad_na"
            lm_off, n_lits, dim_off, dim_len, lr_off, lr_len = args
            if lm_off + n_lits * 8 > ab or dim_off + dim_len > ab or lr_off + lr_len > ab:
                return False, "sub_lrat_aux_oob"
            seen_vars: set[int] = set()
            for li in range(n_lits):
                v, tid = struct.unpack_from("<2I", cert, aux_off + lm_off + li * 8)
                if v == 0 or tid >= n_pnodes or v in seen_vars:
                    return False, "bad_lit_map"
                seen_vars.add(v)
        elif opc == STEP_SUB_BVP:
            if flags != 0 or na != 4:
                return False, "sub_bvp_bad_args"
            bp_off, bp_len, bc_off, bc_len = args
            if bp_off + bp_len > ab or bc_off + bc_len > ab or bp_len < 48:
                return False, "sub_bvp_aux_oob"
            if struct.unpack_from("<Q", cert, aux_off + bp_off)[0] != BVP1_MAGIC:
                return False, "bad_bvp1_magic"
        elif opc == STEP_SUB_CC:
            if flags != 0 or na != 4:
                return False, "sub_cc_bad_args"
            cc_off, cc_len, map_off, n_cc = args
            if cc_off + cc_len > ab or map_off + n_cc * 4 > ab or cc_len < 24:
                return False, "sub_cc_aux_oob"
            if struct.unpack_from("<I", cert, aux_off + cc_off)[0] != CC01_MAGIC:
                return False, "bad_cc01_magic"
        elif opc == STEP_SUB_LFK:
            if na != 4:
                return False, "sub_lfk_bad_na"
            lp_off, lp_len, lc_off, lc_len = args
            if lp_off + lp_len > ab or lp_len < 16:
                return False, "sub_lfk_aux_oob"
            want_magic = LFK1_MAGIC if flags == 0 else ORD1_MAGIC
            if struct.unpack_from("<I", cert, aux_off + lp_off)[0] != want_magic:
                return False, "bad_lfk_or_ord_magic"
            if flags == 0 and (lc_off + lc_len > ab or lc_len < 16):
                return False, "sub_lfk_cert_oob"
        elif opc == STEP_SUB_LIA:
            if na != 3:
                return False, "sub_lia_bad_na"
            tree_off, n_bb, root_idx = args
            if n_bb == 0 or root_idx >= n_bb or tree_off + n_bb * 24 > ab:
                return False, "sub_lia_tree_oob"
            for bi in range(n_bb):
                tag, w1, w2, w3, w4, w5 = struct.unpack_from(
                    "<6I", cert, aux_off + tree_off + bi * 24
                )
                if tag > 1:
                    return False, "bad_bb_tag"
                if tag == 1 and (w4 >= bi or w5 >= bi or w3 > 1):
                    return False, "bad_bb_split"
        pos += 4 + np + na
    if pos != sw:
        return False, "step_words_mismatch"
    return True, "ok"


@dataclass(frozen=True)
class CertSeed:
    name: str
    theory: str
    prob: bytes
    cert: bytes
    is_sat_prob: bool = False


def build_valid_seeds() -> list[CertSeed]:
    """Build valid CPC1 PROB+CERT seed fixtures mirroring `SundanceCheckerTest.lean`."""
    seeds: list[CertSeed] = []

    # 1. Prop: (and p (not p)) -> subLrat
    p_prop = ProbSpec(
        sorts=[SortRec(0, SORT_BOOL)],
        syms=[SymRec(0, SYM_FUN, 0, 0)],
        nodes=[
            NodeRec(NOP_SYM_REF, AR_SYMREF, 0, 0, 0),
            NodeRec(NOP_NOT, AR_INLINE1, 0, 0, 0),
            NodeRec(NOP_AND, AR_INLINE2, 0, 0, 1),
            NodeRec(NOP_BOOL_FALSE, AR_INLINE0, 0, 0, 0),
        ],
        asserts=[2],
    ).encode()
    lm = pad8_bytes(encode_lit_map([(1, 0)]))
    dim_raw = b"p cnf 1 2\n1 0\n-1 0\n"
    dim = pad8_bytes(dim_raw)
    lrat = encode_lrat([("a", 3, [], [1, 2])])
    c_prop = CertSpec(
        steps=[
            StepRec(STEP_ASSUME, 2, (), (0,)),
            StepRec(
                STEP_SUB_LRAT,
                3,
                (0,),
                (0, 1, len(lm), len(dim_raw), len(lm) + len(dim), len(lrat)),
            ),
        ],
        aux=lm + dim + pad8_bytes(lrat),
    ).encode()
    seeds.append(CertSeed("prop_lrat", "QF_BOOL", p_prop, c_prop))

    # 2. QF_UF: a = b, not (f(a) = f(b)) -> CC01
    p_uf = ProbSpec(
        sorts=[SortRec(0, SORT_BOOL), SortRec(1, SORT_USORT, 0)],
        syms=[
            SymRec(0, SYM_FUN, 0, 1, 0),
            SymRec(1, SYM_FUN, 0, 1, 0),
            SymRec(2, SYM_FUN, 1, 1, 0),
        ],
        pool=[1, 2, 0, 2, 1],
        nodes=[
            NodeRec(NOP_SYM_REF, AR_SYMREF, 1, 0, 0),
            NodeRec(NOP_SYM_REF, AR_SYMREF, 1, 1, 0),
            NodeRec(NOP_SYM_APP, AR_SYMAPP, 1, 1, 2),
            NodeRec(NOP_SYM_APP, AR_SYMAPP, 1, 3, 2),
            NodeRec(NOP_EQ, AR_INLINE2, 0, 0, 1),
            NodeRec(NOP_EQ, AR_INLINE2, 0, 2, 3),
            NodeRec(NOP_NOT, AR_INLINE1, 0, 5, 0),
            NodeRec(NOP_BOOL_FALSE, AR_INLINE0, 0, 0, 0),
        ],
        asserts=[4, 6],
    ).encode()
    cc_blob = encode_cc01(
        [(0, 0, 0, 0), (0, 1, 0, 0), (1, 2, 0, 0), (1, 2, 1, 0)], [(0, 1)], [(2, 3)]
    )
    cc_pad = pad8_bytes(cc_blob)
    cc_map = u32s_to_bytes([0, 1, 2, 3])
    c_uf = CertSpec(
        steps=[
            StepRec(STEP_ASSUME, 4, (), (0,)),
            StepRec(STEP_ASSUME, 6, (), (1,)),
            StepRec(STEP_SUB_CC, 7, (0, 1), (0, len(cc_blob), len(cc_pad), 4)),
        ],
        aux=cc_pad + pad8_bytes(cc_map),
        scratch_bytes=8192,
    ).encode()
    seeds.append(CertSeed("uf_cc01", "QF_UF", p_uf, c_uf))

    # 3. QF_LRA: x <= 0, 0 < x -> LFK1
    p_lra = ProbSpec(
        sorts=[SortRec(0, SORT_BOOL), SortRec(1, SORT_REAL)],
        syms=[SymRec(0, SYM_FUN, 0, 1, 0)],
        nodes=[
            NodeRec(NOP_SYM_REF, AR_SYMREF, 1, 0, 0),
            NodeRec(NOP_REAL_LIT, AR_LITERAL, 1, 0, 0),
            NodeRec(NOP_REAL_LE, AR_INLINE2, 0, 0, 1),
            NodeRec(NOP_REAL_LT, AR_INLINE2, 0, 1, 0),
            NodeRec(NOP_BOOL_FALSE, AR_INLINE0, 0, 0, 0),
        ],
        asserts=[2, 3],
    ).encode()
    lp = encode_lfk1_prob(2, [(0, [(1, 1)]), (1, [(1, -1)])])
    lc = encode_lfk1_cert_i64([1, 1])
    lp_pad = pad8_bytes(lp)
    lc_pad = pad8_bytes(lc)
    vmap_lra = u32s_to_bytes([1, 0, 0])
    c_lra = CertSpec(
        steps=[
            StepRec(STEP_ASSUME, 2, (), (0,)),
            StepRec(STEP_ASSUME, 3, (), (1,)),
            StepRec(STEP_SUB_LFK, 4, (0, 1), (0, len(lp), len(lp_pad), len(lc)), flags=0),
        ],
        aux=lp_pad + lc_pad + vmap_lra,
    ).encode()
    seeds.append(CertSeed("lra_lfk1", "QF_LRA", p_lra, c_lra))

    # 4. QF_IDL: x <= y + (-1), y <= x + 0 -> ORD1
    p_ord = ProbSpec(
        sorts=[SortRec(0, SORT_BOOL), SortRec(1, SORT_INT)],
        syms=[SymRec(0, SYM_FUN, 0, 1, 0), SymRec(1, SYM_FUN, 0, 1, 0)],
        lits=[1, 0],
        nodes=[
            NodeRec(NOP_SYM_REF, AR_SYMREF, 1, 0, 0),
            NodeRec(NOP_SYM_REF, AR_SYMREF, 1, 1, 0),
            NodeRec(NOP_INT_NEG, AR_LITERAL, 1, 0, 1),
            NodeRec(NOP_INT_ADD, AR_INLINE2, 1, 1, 2),
            NodeRec(NOP_INT_LE, AR_INLINE2, 0, 0, 3),
            NodeRec(NOP_INT_LE, AR_INLINE2, 0, 1, 0),
            NodeRec(NOP_BOOL_FALSE, AR_INLINE0, 0, 0, 0),
        ],
        asserts=[4, 5],
    ).encode()
    op_blob = encode_ord1_prob(2, [(0, 1, -1), (1, 0, 0)])
    op_pad = pad8_bytes(op_blob)
    vmap_ord = u32s_to_bytes([0, 0, 1])
    c_ord = CertSpec(
        steps=[
            StepRec(STEP_ASSUME, 4, (), (0,)),
            StepRec(STEP_ASSUME, 5, (), (1,)),
            StepRec(STEP_SUB_LFK, 6, (0, 1), (0, len(op_blob), 0, 0), flags=1),
        ],
        aux=op_pad + pad8_bytes(vmap_ord),
    ).encode()
    seeds.append(CertSeed("ord_ord1", "QF_IDL", p_ord, c_ord))

    # 5. QF_LIA: 2 * x = 1 -> B&B post-order tree
    p_lia = ProbSpec(
        sorts=[SortRec(0, SORT_BOOL), SortRec(1, SORT_INT)],
        syms=[SymRec(0, SYM_FUN, 0, 1, 0)],
        lits=[0, 1, 2],
        nodes=[
            NodeRec(NOP_SYM_REF, AR_SYMREF, 1, 0, 0),
            NodeRec(NOP_INT_POS, AR_LITERAL, 1, 2, 1),
            NodeRec(NOP_INT_POS, AR_LITERAL, 1, 1, 1),
            NodeRec(NOP_INT_MUL, AR_INLINE2, 1, 1, 0),
            NodeRec(NOP_EQ, AR_INLINE2, 0, 3, 2),
            NodeRec(NOP_BOOL_FALSE, AR_INLINE0, 0, 0, 0),
        ],
        asserts=[4],
    ).encode()
    l_left = encode_lfk1_prob(2, [(2, [(1, 2), (0, -1)]), (0, [(1, 1), (0, 0)])])
    l_right = encode_lfk1_prob(2, [(2, [(1, 2), (0, -1)]), (0, [(1, -1), (0, 1)])])
    lc_l = encode_lfk1_cert_i64([1, -2])
    lc_r = encode_lfk1_cert_i64([1, 2])
    vmap_lia = u32s_to_bytes([0, 0, 0])
    tree_bytes = b"\x00" * 72  # 3 nodes * 24 B, filled below
    off_l_p = len(tree_bytes)
    off_l_c = off_l_p + len(pad8_bytes(l_left))
    off_r_p = off_l_c + len(pad8_bytes(lc_l)) + len(pad8_bytes(vmap_lia))
    off_r_c = off_r_p + len(pad8_bytes(l_right))
    tree = encode_bb_tree(
        [
            (0, off_l_p, len(l_left), off_l_c, len(lc_l), 0),
            (0, off_r_p, len(l_right), off_r_c, len(lc_r), 0),
            (1, 0, 0, 0, 0, 1),
        ]
    )
    aux_lia = (
        tree
        + pad8_bytes(l_left)
        + pad8_bytes(lc_l)
        + pad8_bytes(vmap_lia)
        + pad8_bytes(l_right)
        + pad8_bytes(lc_r)
        + pad8_bytes(vmap_lia)
    )
    c_lia = CertSpec(
        steps=[StepRec(STEP_ASSUME, 4, (), (0,)), StepRec(STEP_SUB_LIA, 5, (0,), (0, 3, 2), flags=0)],
        aux=aux_lia,
    ).encode()
    seeds.append(CertSeed("lia_bb", "QF_LIA", p_lia, c_lia))

    # 6. QF_BV: 1bv8 = 0bv8 -> StepOp.subBvp (0x0085) 64-bit BVP1
    p_bv = ProbSpec(
        sorts=[SortRec(0, SORT_BOOL), SortRec(1, SORT_BV, 8)],
        lits=[0, 1],
        nodes=[
            NodeRec(NOP_BV_LIT, AR_LITERAL, 1, 1, 1),
            NodeRec(NOP_BV_LIT, AR_LITERAL, 1, 0, 1),
            NodeRec(NOP_EQ, AR_INLINE2, 0, 0, 1),
            NodeRec(NOP_BOOL_FALSE, AR_INLINE0, 0, 0, 0),
        ],
        asserts=[2],
    ).encode()
    bp = encode_bvp1_64_prob(8, 1, [], [], [[(1, 0, 0)]])
    bc = encode_bvp1_64_cert([[(1, 0, 0)]])
    bp_pad = pad8_bytes(bp)
    bc_pad = pad8_bytes(bc)
    c_bv = CertSpec(
        steps=[
            StepRec(STEP_ASSUME, 2, (), (0,)),
            StepRec(STEP_SUB_BVP, 3, (0,), (0, len(bp), len(bp_pad), len(bc)), flags=0),
        ],
        aux=bp_pad + bc_pad + pad8_bytes(u32s_to_bytes([0])),
        scratch_bytes=8192,
    ).encode()
    seeds.append(CertSeed("bv_bvp1", "QF_BV", p_bv, c_bv))

    # 7. QF_DT: Zero = Succ(Zero) -> dtClash + subLrat
    p_dt = ProbSpec(
        sorts=[SortRec(0, SORT_BOOL), SortRec(1, SORT_DT, 0)],
        syms=[
            SymRec(0, SYM_CTOR, 0, 1, 0),
            SymRec(1, SYM_CTOR, 1, 1, 0),
            SymRec(2, SYM_SEL, 1, 1, 1),
        ],
        pool=[1, 1, 1, 0],
        dt_raw=[1, 2, 0, 0, 1, 1, 2],
        nodes=[
            NodeRec(NOP_SYM_REF, AR_SYMREF, 1, 0, 0),
            NodeRec(NOP_SYM_APP, AR_SYMAPP, 1, 2, 2),
            NodeRec(NOP_EQ, AR_INLINE2, 0, 0, 1),
            NodeRec(NOP_NOT, AR_INLINE1, 0, 2, 0),
            NodeRec(NOP_BOOL_FALSE, AR_INLINE0, 0, 0, 0),
        ],
        asserts=[2],
    ).encode()
    lm_dt = pad8_bytes(encode_lit_map([(1, 2)]))
    dim_dt_raw = b"p cnf 1 2\n1 0\n-1 0\n"
    dim_dt = pad8_bytes(dim_dt_raw)
    lrat_dt = encode_lrat([("a", 3, [], [1, 2])])
    c_dt = CertSpec(
        steps=[
            StepRec(STEP_ASSUME, 2, (), (0,)),
            StepRec(STEP_DT_CLASH, 3, (), (0, 1)),
            StepRec(
                STEP_SUB_LRAT,
                4,
                (0, 1),
                (0, 1, len(lm_dt), len(dim_dt_raw), len(lm_dt) + len(dim_dt), len(lrat_dt)),
            ),
        ],
        aux=lm_dt + dim_dt + pad8_bytes(lrat_dt),
    ).encode()
    seeds.append(CertSeed("dt_clash", "QF_DT", p_dt, c_dt))

    # 8. Quantifiers: (forall ((x Int)) (P x)), not (P 0) -> instantiate + subLrat
    p_qi = ProbSpec(
        sorts=[SortRec(0, SORT_BOOL), SortRec(1, SORT_INT)],
        syms=[SymRec(0, SYM_FUN, 1, 0, 0), SymRec(1, SYM_VAR, 0, 1, 0)],
        pool=[1, 0, 0, 0, 1, 0, 3],
        lits=[0],
        nodes=[
            NodeRec(NOP_SYM_REF, AR_SYMREF, 1, 1, 0),
            NodeRec(NOP_SYM_APP, AR_SYMAPP, 0, 1, 2),
            NodeRec(NOP_FORALL, AR_POOLED, 0, 3, 2),
            NodeRec(NOP_INT_POS, AR_LITERAL, 1, 0, 1),
            NodeRec(NOP_SYM_APP, AR_SYMAPP, 0, 5, 2),
            NodeRec(NOP_NOT, AR_INLINE1, 0, 4, 0),
            NodeRec(NOP_NOT, AR_INLINE1, 0, 2, 0),
            NodeRec(NOP_OR, AR_INLINE2, 0, 6, 4),
            NodeRec(NOP_BOOL_FALSE, AR_INLINE0, 0, 0, 0),
        ],
        asserts=[2, 5],
    ).encode()
    lm_qi = pad8_bytes(encode_lit_map([(1, 2), (2, 4)]))
    dim_qi_raw = b"p cnf 2 3\n1 0\n-2 0\n-1 2 0\n"
    dim_qi = pad8_bytes(dim_qi_raw)
    lrat_qi = encode_lrat([("a", 4, [], [1, 3, 2])])
    c_qi = CertSpec(
        steps=[
            StepRec(STEP_ASSUME, 2, (), (0,)),
            StepRec(STEP_ASSUME, 5, (), (1,)),
            StepRec(STEP_INSTANTIATE, 7, (), (2, 3)),
            StepRec(
                STEP_SUB_LRAT,
                8,
                (0, 1, 2),
                (0, 2, len(lm_qi), len(dim_qi_raw), len(lm_qi) + len(dim_qi), len(lrat_qi)),
            ),
        ],
        aux=lm_qi + dim_qi + pad8_bytes(lrat_qi),
    ).encode()
    seeds.append(CertSeed("quant_inst", "UF", p_qi, c_qi))

    return seeds


def build_sat_probs() -> list[CertSeed]:
    """Build genuinely satisfiable PROB fixtures paired with forged/transplanted certs."""
    seeds = build_valid_seeds()
    sat_cases: list[CertSeed] = []
    # 1. Prop SAT: (or p (not p))
    p_sat_prop = ProbSpec(
        sorts=[SortRec(0, SORT_BOOL)],
        syms=[SymRec(0, SYM_FUN, 0, 0)],
        nodes=[
            NodeRec(NOP_SYM_REF, AR_SYMREF, 0, 0, 0),
            NodeRec(NOP_NOT, AR_INLINE1, 0, 0, 0),
            NodeRec(NOP_OR, AR_INLINE2, 0, 0, 1),
            NodeRec(NOP_BOOL_FALSE, AR_INLINE0, 0, 0, 0),
        ],
        asserts=[2],
    ).encode()
    sat_cases.append(CertSeed("sat_prop", "QF_BOOL", p_sat_prop, seeds[0].cert, is_sat_prob=True))

    # 2. BV SAT: x = x (with valid subBvp cert? No, empty/forged cert!)
    p_sat_bv = ProbSpec(
        sorts=[SortRec(0, SORT_BOOL), SortRec(1, SORT_BV, 8)],
        syms=[SymRec(0, SYM_FUN, 0, 1)],
        nodes=[
            NodeRec(NOP_SYM_REF, AR_SYMREF, 1, 0, 0),
            NodeRec(NOP_EQ, AR_INLINE2, 0, 0, 0),
            NodeRec(NOP_BOOL_FALSE, AR_INLINE0, 0, 0, 0),
        ],
        asserts=[1],
    ).encode()
    sat_cases.append(CertSeed("sat_bv", "QF_BV", p_sat_bv, seeds[5].cert, is_sat_prob=True))
    return sat_cases


MUTATION_OPS: tuple[str, ...] = (
    "bvp1_opcode_swap",
    "flag_flip",
    "pad8_corrupt",
    "truncate",
    "topo_cycle",
    "dangling_step",
    "corrupt_litmap",
    "corrupt_vmap",
    "corrupt_bb_split",
    "forge_sub_blob",
    "sat_prob_forged_cert",
)


@dataclass(frozen=True)
class AdversarialMutant:
    mutant_id: str
    op: str
    seed_name: str
    prob: bytes
    cert: bytes
    is_sat_prob: bool = False


def _cert_step_offset(cert: bytes, target_idx: int) -> int | None:
    hdr = struct.unpack_from("<16I", cert, 0)
    nsx, nsymx, nnx, npx, nlx, nst, sw = hdr[2:9]
    if target_idx >= nst:
        return None
    off = 64
    for raw_len in (nsx * 16, nsymx * 16, nnx * 16, npx * 4, nlx * 8):
        off = align8(off + raw_len)
    pos = 0
    for s in range(target_idx + 1):
        if pos + 4 > sw:
            return None
        if s == target_idx:
            return off + pos * 4
        np, na = struct.unpack_from("<2I", cert, off + (pos + 2) * 4)
        pos += 4 + np + na
    return None


def _cert_aux_offset(cert: bytes) -> int:
    hdr = struct.unpack_from("<16I", cert, 0)
    nsx, nsymx, nnx, npx, nlx, _nst, sw = hdr[2:9]
    off = 64
    for raw_len in (nsx * 16, nsymx * 16, nnx * 16, npx * 4, nlx * 8, sw * 4):
        off = align8(off + raw_len)
    return off


def mutate_seed(seed: CertSeed, op: str, idx: int, rng: random.Random) -> AdversarialMutant:
    """Apply a concrete adversarial mutation `op` to `seed`."""
    p = bytearray(seed.prob)
    c = bytearray(seed.cert)

    if op == "bvp1_opcode_swap":
        off = _cert_step_offset(c, 1)
        if off is not None:
            w0 = struct.unpack_from("<I", c, off)[0]
            opc = w0 & 0xFFFF
            new_opc = STEP_SUB_ART if opc == STEP_SUB_BVP else STEP_SUB_BVP
            struct.pack_into("<I", c, off, (w0 & 0xFFFF0000) | new_opc)
    elif op == "flag_flip":
        nst = struct.unpack_from("<I", c, 28)[0]
        off = _cert_step_offset(c, nst - 1)
        if off is not None:
            w0 = struct.unpack_from("<I", c, off)[0]
            flags = w0 >> 16
            new_flags = (flags ^ 1) if flags in (0, 1) else 2
            if new_flags == flags:
                new_flags = 1
            struct.pack_into("<I", c, off, (w0 & 0xFFFF) | (new_flags << 16))
    elif op == "pad8_corrupt":
        ab = struct.unpack_from("<I", c, 44)[0]
        aux_off = _cert_aux_offset(c)
        if ab % 8 != 0 and aux_off + ab < len(c):
            c[aux_off + ab] ^= 0xAA
        else:
            p[48] = 0x5A
    elif op == "truncate":
        cut = max(1, rng.randint(1, min(20, len(c) // 2)))
        if idx % 2 == 0:
            del c[-cut:]
        else:
            del p[-cut:]
    elif op == "topo_cycle":
        nn = struct.unpack_from("<I", p, 16)[0]
        if nn > 0:
            ns = struct.unpack_from("<I", p, 8)[0]
            nsym = struct.unpack_from("<I", p, 12)[0]
            node_off = align8(align8(64 + ns * 16) + nsym * 16)
            struct.pack_into("<4I", p, node_off, 0, 0, NOP_NOT | (AR_INLINE1 << 16), 0)
    elif op == "dangling_step":
        nst = struct.unpack_from("<I", c, 28)[0]
        off = _cert_step_offset(c, nst - 1)
        if off is not None:
            nn = struct.unpack_from("<I", p, 16)[0]
            struct.pack_into("<I", c, off + 4, nn + 99)
    elif op == "corrupt_litmap":
        aux_off = _cert_aux_offset(c)
        if aux_off + 8 <= len(c):
            struct.pack_into("<I", c, aux_off, 0)
    elif op == "corrupt_vmap":
        ab = struct.unpack_from("<I", c, 44)[0]
        aux_off = _cert_aux_offset(c)
        if ab >= 8 and aux_off + ab - 4 <= len(c):
            # Target the trailing vmap table at the end of aux (OOB TermId).
            struct.pack_into("<I", c, aux_off + ab - 4, 0x00FFFFFF)
    elif op == "corrupt_bb_split":
        aux_off = _cert_aux_offset(c)
        if aux_off + 72 <= len(c):
            struct.pack_into("<I", c, aux_off + 48 + 16, 2)
    elif op == "forge_sub_blob":
        aux_off = _cert_aux_offset(c)
        if aux_off + 4 <= len(c):
            c[aux_off] ^= 0xFF
    elif op == "sat_prob_forged_cert":
        pass

    return AdversarialMutant(
        mutant_id=f"{seed.name}_{op}_{idx}",
        op=op,
        seed_name=seed.name,
        prob=bytes(p),
        cert=bytes(c),
        is_sat_prob=seed.is_sat_prob,
    )


def generate_mutants(seed: int = 202605, count: int = 80) -> list[AdversarialMutant]:
    """Generate `count` deterministic adversarial binary certificate mutants."""
    rng = random.Random(seed)
    seeds = build_valid_seeds()
    sat_seeds = build_sat_probs()
    mutants: list[AdversarialMutant] = []
    for i in range(count):
        op = MUTATION_OPS[i % len(MUTATION_OPS)]
        if op == "sat_prob_forged_cert":
            base = sat_seeds[i % len(sat_seeds)]
        elif op == "bvp1_opcode_swap":
            base = seeds[5]  # bv_bvp1
        elif op == "corrupt_bb_split":
            base = seeds[4]  # lia_bb
        elif op == "corrupt_litmap":
            base = seeds[0]  # prop_lrat
        elif op == "corrupt_vmap":
            base = seeds[2]  # lra_lfk1
        elif op == "pad8_corrupt":
            base = seeds[0]  # prop_lrat (non-8B-aligned aux tail)
        else:
            base = seeds[i % len(seeds)]
        mutants.append(mutate_seed(base, op, i, rng))
    return mutants


def validate_cert_semantics(prob: bytes, cert: bytes) -> tuple[bool, str]:
    """Verify structural framing PLUS core semantic step-premise entailment checks."""
    ok, msg = validate_cert_bytes(prob, cert)
    if not ok:
        return False, msg
    phdr = struct.unpack_from("<16I", prob, 0)
    ns, nsym, nn, _npool, _nlit, nass, nlem, _ndt = phdr[2:10]
    sort_off = 64
    sym_off = align8(sort_off + ns * 16)
    node_off = align8(sym_off + nsym * 16)
    pool_off = align8(node_off + nn * 16)
    lit_off = align8(pool_off + phdr[5] * 4)
    assert_off = align8(lit_off + phdr[6] * 8)
    asserts = struct.unpack_from(f"<{nass}I", prob, assert_off) if nass else ()
    nodes = [struct.unpack_from("<4I", prob, node_off + i * 16) for i in range(nn)]

    chdr = struct.unpack_from("<16I", cert, 0)
    nsx, nsymx, nnx, npx, nlx, nst, sw = chdr[2:9]
    step_off = 64
    for raw_len in (nsx * 16, nsymx * 16, nnx * 16, npx * 4, nlx * 8):
        step_off = align8(step_off + raw_len)
    aux_off = align8(step_off + sw * 4)
    step_ws = struct.unpack_from(f"<{sw}I", cert, step_off) if sw else ()
    facts: list[int] = []
    pos = 0
    for _ in range(nst):
        w0, concl, np, na = step_ws[pos : pos + 4]
        opc = w0 & 0xFFFF
        prems = step_ws[pos + 4 : pos + 4 + np]
        args = step_ws[pos + 4 + np : pos + 4 + np + na]
        if opc == STEP_ASSUME:
            if na < 1 or args[0] >= nass or asserts[args[0]] != concl:
                return False, "assume_mismatch"
        elif opc == STEP_SUB_LRAT:
            lm_off, n_lits, dim_off, dim_len, _lr_off, _lr_len = args
            dim_txt = cert[aux_off + dim_off : aux_off + dim_off + dim_len].decode("ascii", "replace")
            lmap = {
                v: tid
                for v, tid in (
                    struct.unpack_from("<2I", cert, aux_off + lm_off + li * 8) for li in range(n_lits)
                )
            }
            prem_tids = [facts[pid] for pid in prems]
            for ln in dim_txt.splitlines():
                ln = ln.strip()
                if not ln or ln.startswith(("c", "p ")):
                    continue
                lits = [int(t) for t in ln.split()[:-1]]
                entailed = False
                for pt in prem_tids:
                    if _clause_entailed_by(lits, pt, nodes, lmap):
                        entailed = True
                        break
                if not entailed:
                    return False, "sub_lrat_unentailed_clause"
        elif opc == STEP_SUB_BVP:
            bp_off, bp_len, bc_off, bc_len = args
            ab = chdr[11]
            vmap_off = align8(max(bp_off + bp_len, bc_off + bc_len))
            if vmap_off + 4 > ab:
                return False, "sub_bvp_no_vmap"
            nv = struct.unpack_from("<I", cert, aux_off + vmap_off)[0]
            if vmap_off + (1 + nv) * 4 > ab:
                return False, "sub_bvp_vmap_oob"
            for vi in range(nv):
                vtid = struct.unpack_from("<I", cert, aux_off + vmap_off + (1 + vi) * 4)[0]
                if vtid >= nn:
                    return False, "sub_bvp_vtid_oob"
                sid = nodes[vtid][3]
                if struct.unpack_from("<I", prob, sort_off + sid * 16 + 4)[0] != SORT_BV:
                    return False, "sub_bvp_vtid_sort"
            mode = struct.unpack_from("<Q", cert, aux_off + bp_off + 16)[0]
            if mode == 1:
                # Verify at least one premise matches a constant mismatch or non-var node
                if not any(
                    nodes[facts[p]][2] & 0xFFFF == NOP_EQ
                    and (nodes[nodes[facts[p]][0]][2] & 0xFFFF == NOP_BV_LIT)
                    and (nodes[nodes[facts[p]][1]][2] & 0xFFFF == NOP_BV_LIT)
                    for p in prems
                ):
                    return False, "sub_bvp_unjustified_hyp"
        elif opc == STEP_SUB_LFK:
            lp_off, lp_len, lc_off, lc_len = args
            ab = chdr[11]
            vmap_off = align8(max(lp_off + lp_len, lc_off + lc_len))
            if vmap_off + 4 > ab:
                return False, "sub_lfk_no_vmap"
            n_vars = struct.unpack_from("<Q", cert, aux_off + lp_off)[0] >> 32
            if vmap_off + (1 + n_vars) * 4 > ab:
                return False, "sub_lfk_vmap_oob"
            for vi in range(1, n_vars):
                vtid = struct.unpack_from("<I", cert, aux_off + vmap_off + (1 + vi) * 4)[0]
                if vtid >= nn:
                    return False, "sub_lfk_vtid_oob"
        facts.append(concl)
        pos += 4 + np + na
    return True, "ok"


def _clause_entailed_by(
    lits: Sequence[int], tid: int, nodes: Sequence[tuple[int, int, int, int]], lmap: dict[int, int]
) -> bool:
    for lit in lits:
        v = abs(lit)
        mtid = lmap.get(v)
        if mtid is None:
            continue
        if lit > 0 and mtid == tid:
            return True
        if lit < 0:
            a0, _a1, w2, _sid = nodes[tid]
            if (w2 & 0xFFFF) == NOP_NOT and (w2 >> 16) == AR_INLINE1 and a0 == mtid:
                return True
    a0, a1, w2, _sid = nodes[tid]
    op, ar = w2 & 0xFFFF, w2 >> 16
    if op == NOP_AND and ar == AR_INLINE2:
        return _clause_entailed_by(lits, a0, nodes, lmap) or _clause_entailed_by(
            lits, a1, nodes, lmap
        )
    if op == NOP_OR and ar == AR_INLINE2:
        return _clause_entailed_by(lits, a0, nodes, lmap) and _clause_entailed_by(
            lits, a1, nodes, lmap
        )
    return False


def run_checker_on_mutants(
    mutants: Sequence[AdversarialMutant], checker_cmd: str | None = None
) -> dict[str, object]:
    """Check all mutants with pure-Python validator and optional native `cpc_check_sundance_core_bytes`."""
    accepted_sat = 0
    accepted_mutants = 0
    crashes = 0
    struct_rejected = 0

    with tempfile.TemporaryDirectory(prefix="sun_adv_") as tmp:
        wdir = Path(tmp)
        for m in mutants:
            ok_cert, _ = validate_cert_semantics(m.prob, m.cert)
            if not ok_cert:
                struct_rejected += 1
            if checker_cmd is not None:
                pp = wdir / "prob.bin"
                cp = wdir / "cert.bin"
                pp.write_bytes(m.prob)
                cp.write_bytes(m.cert)
                cmd = [
                    tok.format(prob=str(pp), cert=str(cp)) for tok in shlex.split(checker_cmd)
                ]
                proc = subprocess.run(cmd, capture_output=True, text=True, timeout=5.0, check=False)
                if proc.returncode not in (0, 1):
                    crashes += 1
                elif proc.returncode == 1 or proc.stdout.strip() == "1":
                    accepted_mutants += 1
                    if m.is_sat_prob:
                        accepted_sat += 1
            elif m.is_sat_prob and ok_cert:
                accepted_sat += 1

    return {
        "total": len(mutants),
        "struct_rejected": struct_rejected,
        "accepted_mutants": accepted_mutants,
        "accepted_sat": accepted_sat,
        "crashes": crashes,
    }


def main(argv: Sequence[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Sundance adversarial CPCP certificate fuzzer.")
    ap.add_argument("--seed", type=int, default=202605)
    ap.add_argument("--count", type=int, default=80)
    ap.add_argument("--checker-cmd", help="Optional checker command using {prob},{cert}")
    args = ap.parse_args(argv)

    seeds = build_valid_seeds()
    for s in seeds:
        ok, reason = validate_cert_bytes(s.prob, s.cert)
        if not ok:
            raise AssertionError(f"Valid seed {s.name} failed validation: {reason}")
    mutants = generate_mutants(seed=args.seed, count=args.count)
    res = run_checker_on_mutants(mutants, checker_cmd=args.checker_cmd)
    print(json.dumps({"fuzzer": "fuzz_cert_adversarial", "seeds": len(seeds), **res}))
    return 0 if res["accepted_sat"] == 0 and res["crashes"] == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
