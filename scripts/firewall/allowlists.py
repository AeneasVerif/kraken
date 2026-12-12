"""Allowlists, grandfather sets, scope regexes, and module matchers for firewall rules."""

from __future__ import annotations

import re
import sys
from collections.abc import Iterable, Mapping
from pathlib import Path

_SCRIPTS_DIR = str(Path(__file__).resolve().parent.parent)
if _SCRIPTS_DIR not in sys.path:
    sys.path.insert(0, _SCRIPTS_DIR)

from _lean_lexer import (  # noqa: E402
    BANNED_TOKEN_CORE_WORDS_S,
    SORRY_AX_NEGATIVE_TEST_ALLOWLIST,
)
from c0_layout import C0Scope, SCOPES  # noqa: E402
from lean_imports import (  # noqa: E402
    BannedTokenScanner,
    NATIVE_CFG_PRE_RE_S,
    NATIVE_CFG_RE_S,
    PROG_OVERRIDE_RE_S,
)

TARG_MOD_RE = re.compile(r"^LeanQbe\.T\.(?:Amd64|Arm64)\.Targ(?:Lemmas)?$")
COMPILER_SPEC_MOD_RE = re.compile(r"^LeanQbe\.T\.[A-Za-z0-9_]+Spec$")
SPURIOUS_META_MODS: frozenset[str] = frozenset(
    {
        "LeanQbe.T.PrintC",
        "LeanQbe.T.PrintCpp",
        "LeanQbe.T.PrintQbe",
        "LeanQbe.T.Legal",
    }
)
DATA_PROOF_ALLOWED_LEMMAS: frozenset[str] = frozenset({"LeanQbe.T.MainLemmas"})
PROOF_TOKEN_RE = re.compile(r"(?:Proof|Lemmas|Audit|Spec)")
DATA_PROOF_SCOPED_PREFIXES: tuple[str, ...] = (
    "LeanQbe.T.Examples.Kissat.Src.",
)
DATA_PROOF_EXCLUDED_TOKENS: tuple[str, ...] = (
    "Proof",
    "Lemmas",
    "Audit",
    "Spec",
    "Tactics",
    "Util",
)
TARG_SUFFIX_RE = re.compile(r"\.Targ(?:Lemmas)?$")
PARAM_FILE_RE = re.compile(r"^LeanQbe/T/(Amd64|Arm64)/[^/]+Param\.lean$")
GUARD_LEAF_RE = re.compile(r"^LeanQbeTest/T/[^/]*CompileGuard[^/]*\.lean$")
CERT_MOD_RE = re.compile(r"^LeanQbe\.T\.(?:Amd64|Arm64)\..*Cert.*$")
INL_MOD_RE = re.compile(
    r"^LeanQbe\.T\.Examples\.Kissat\.(?:Full.*Inl(?:Base|[0-9]+)?|Build\.Inl\..*)$"
)
GUARD_TARG_PROOF_RE = re.compile(
    r"^LeanQbe\.T\.(?:Amd64|Arm64)\.(?:Targ.*|ScalarTarg|.*Lemmas.*|Kissat.*)$"
)
CERT_ELAB_MODS = frozenset(
    {
        "LeanQbe.T.MainCertInline",
        "LeanQbe.T.MainCertScc",
        "LeanQbe.T.MainCertSegElab",
        "LeanQbe.T.MainCertSlices",
        "LeanQbe.T.MainLinkSplice",
    }
)
AMD64_PREFIXES = (
    "LeanQbe.T.Amd64.",
    "LeanQbe.T.Examples.Kissat.Build.Amd64.",
    "LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.",
    "LeanQbe.T.Examples.Bitblast.Build.Amd64.",
    "LeanQbe.T.Examples.Bitblast.Build.Oracle.Amd64.",
    "LeanQbe.T.Examples.Arisca.Build.Amd64.",
    "LeanQbe.T.Examples.Arisca.Build.Oracle.Amd64.",
    "LeanQbe.T.Examples.Vibesat.Link.Amd64",
    "LeanQbe.T.Examples.Cec.Build.Amd64.",
    "LeanQbe.T.Examples.Cec.Build.Oracle.Amd64.",
    "LeanQbe.T.Examples.LeanKernel.Accel.JitX64.",
    "Kraken.X64",
)
ARM64_PREFIXES = (
    "LeanQbe.T.Arm64.",
    "LeanQbe.T.Examples.Kissat.Build.Arm64.",
    "LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.",
    "LeanQbe.T.Examples.Bitblast.Build.Arm64.",
    "LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.",
    "LeanQbe.T.Examples.Arisca.Build.Arm64.",
    "LeanQbe.T.Examples.Arisca.Build.Oracle.Arm64.",
    "LeanQbe.T.Examples.Vibesat.Link.Arm64",
    "LeanQbe.T.Examples.Cec.Build.Arm64.",
    "LeanQbe.T.Examples.Cec.Build.Oracle.Arm64.",
    "LeanQbe.T.Examples.LeanKernel.Accel.JitA64.",
    "Kraken.AArch64",
)
ARCH_PREFIXES = (*AMD64_PREFIXES, *ARM64_PREFIXES)


def _build_purity_path_regexes(
    scopes: Iterable[C0Scope] = SCOPES,
) -> tuple[re.Pattern[str], re.Pattern[str]]:
    """Derive `P-Ref` and `P-Spec` path regexes cleanly from `c0_layout.SCOPES`."""
    roots_re = "|".join(re.escape(scope.root.rstrip("/")) for scope in scopes)
    ref_re = re.compile(rf"^(?:{roots_re})/Ref/.*\.lean$")
    spec_re = re.compile(
        rf"^(?:{roots_re})/(?:[^/]+/)*"
        r"(?:Spec/.*|Proof/Spec/.*|Proof/[^/]+/Spec[^/]*)\.lean$"
    )
    return ref_re, spec_re


PURITY_REF_PATH_RE, PURITY_SPEC_PATH_RE = _build_purity_path_regexes(SCOPES)
PURITY_FORBIDDEN_DECL_RE = re.compile(
    r"^(?:(?:public|private|protected|noncomputable|unsafe|partial|local|"
    r"scoped|meta|nonrec)\s+)*"
    r"(theorem|lemma|axiom|elab|elab_rules|macro|macro_rules|syntax|declare_syntax_cat)\b"
)
PURITY_REF_FORBIDDEN_IMP_RE = re.compile(
    r"(?:^|\.)(?:Kraken|Frontend\.C0|T\.Logic|Src|Spec|Proof)(?:\.|$)"
)
# Pre-existing `theorem` declarations in `Bitblast/Ref/*` (3 files, 1,847 LOC)
# audited at `d25c114e`; shrink-only and guarded by a self-pruning unit test
# until extracted out of `Bitblast/Ref/` (see W0b / Wave B).
PURITY_REF_GF_THEOREMS: dict[str, frozenset[str]] = {
    "LeanQbe/T/Examples/Bitblast/Ref/Aig.lean": frozenset(
        {
            "extends_rfl",
            "extends_trans",
            "initVals_size",
            "foldl_stepVal_size",
            "evalNodes_size",
            "foldl_stepVal_getElem_lt",
            "foldl_stepVal_prefix",
            "evalNodes_extend",
            "evalNode_extend",
            "lsr1_lt_of_lt_two_mul",
            "evalLit_extend_node",
            "evalLit_extend",
            "evalNode_zero",
            "evalNode_atom",
            "arr_take_size",
            "arr_take_getElem",
            "evalNode_take_eq",
            "evalLit_take_eq",
            "take_succ_toList",
            "evalNode_gate",
            "evalLit_zero",
            "evalLit_one",
            "u32_xor1_lsr1",
            "u32_xor1_and1",
            "evalLit_xor_one",
            "pushNode_extends",
            "pushNode_wf",
            "pushNode_evalLit",
            "SliceDenotes.extend",
        }
    ),
    "LeanQbe/T/Examples/Bitblast/Ref/BVProg.lean": frozenset(
        {
            "allU32_of_isU32_and",
            "parseVars_allU32",
            "parseCwords_allU32",
            "parseNodes_allU32",
            "parseWords_allU32",
            "u32OfBytesLE_word",
            "bytesToWordsLE_wordsToBytesLE",
            "parse_wordsToBytesLE",
            "parse_of_words",
            "unsat_of_bv_solve_words",
        }
    ),
    "LeanQbe/T/Examples/Bitblast/Ref/Tseitin.lean": frozenset(
        {
            "litToDimacs_eval",
            "litToDimacs_neg_eval",
            "clause_sat_of_mem_eval",
            "andClauses_sat",
            "iteClauses_sat",
            "foldl_cnf_sat",
            "tseitin_sound_of_clauses",
            "u32_xor1_shr1_toNat",
            "u32_and_and1_ne_zero",
            "detectIte_bounds",
            "detectIte_evalNode",
            "gateClauses_sat",
            "tseitin_sound",
            "foldl_cnf_clauses_toList",
            "litToDimacs_bounds",
            "tseitinClauses_length_le",
            "tseitinClauses_lit_bounds",
            "validDimacs_tseitin",
            "parseDimacs_encodeDimacs_tseitin",
        }
    ),
}
PURITY_SPEC_DEPS_RE = re.compile(
    r"^(?:(?:public|private|protected|noncomputable|unsafe|partial|local|"
    r"scoped|meta|nonrec)\s+)*(?:def|abbrev)\s+deps\b"
)
PURITY_SPEC_FORBIDDEN_EXACT: frozenset[str] = frozenset(
    {
        "LeanQbe.T.Logic.C0Step",
        "LeanQbe.T.Logic.ControlComb",
        "LeanQbe.T.Logic.SlabChain",
        "Kraken.SeparationTactics",
    }
)
PURITY_SPEC_SHARED_LEAVES: frozenset[str] = frozenset(
    {"Core", "Layout", "HdrView", "Header", "Inv", "Solver"}
)
PURITY_SPEC_RAW_IDX_RE = re.compile(r"\b(?:ws'?|kbuf'?|hdr)\[[0-9]+\]\?")
PURITY_SPEC_LEGACY_RE = re.compile(
    r"(?:SafetySlice|m6HdrW2aSpec|readModelFromWork|[Ss]tep13|(?:^|_)s13|S13)"
)
PURITY_SPEC_FIELD_START_RE = re.compile(r"(?:^|[\s{,])(pre|post)\s*:=", re.MULTILINE)
PURITY_SPEC_NEXT_FIELD_RE = re.compile(r"^[ \t]*(?:extFrame|pre|mem|post|postMem)\s*:=")
PURITY_SPEC_TOP_END_RE = re.compile(
    r"^(?:@\[|(?:public|private|protected|noncomputable|unsafe|partial|local|"
    r"scoped|meta|nonrec)?\s*(?:def|abbrev|structure|inductive|class|end|section|namespace)\b)"
)

MODSYS_ROOTS: tuple[str, ...] = ("LeanQbe", "LeanQbeTest", "LeanQbeBootstrap0Test")
M1_DIRECT_EXEC_ROOTS: tuple[str, ...] = (
    "LeanQbe/T/MainFlat.lean",
    "LeanQbe/T/Main.lean",
    "LeanQbe/T/CompileGuard.lean",
    "LeanQbe/T/InlinePlanSeg.lean",
    "LeanQbe/T/Amd64/Isa.lean",
    "LeanQbe/T/Arm64/Isa.lean",
    "LeanQbe/T/Frontend/C0/Elab.lean",
)
# Narrow explicit allowlist solely for the verified fuel-free FastInterp benchmark executable:
# `fastinterp_bench` (`LeanQbe.T.FastInterp.BenchMain`) MUST pass erased `ModuleOk`/`Spec6At`
# proofs into `Verified6.ofSpec` so `VM.runSafe` executes fuel-free without `unsafe`.
# ZERO relaxation for compiler/CLI/ISA roots in `M1_DIRECT_EXEC_ROOTS` or `*Cert*Elab*` modules.
M1_VERIFIED_EXEC_ALLOWLIST: frozenset[str] = frozenset(
    {
        "LeanQbe/T/FastInterp/BenchMain.lean",
    }
)
M1_EXTRA_CERT_ELAB_FILES: tuple[str, ...] = (
    "LeanQbe/T/MainCertLayoutStaged.lean",
    "LeanQbe/T/MainCertSegStaged.lean",
    "LeanQbe/T/MainCertInline.lean",
    "LeanQbe/T/MainCertScc.lean",
)
M2_SCOPE_RE = re.compile(
    r"^(?:LeanQbe/(?:.*/)?Build/(?:Inl|Amd64|Arm64)/[^/]+\.lean"
    r"|LeanQbe/T/(?:Amd64|Arm64)/(?:[^/]*Cert[^/]*|LratBytes(?:S[0-3])?)\.lean)$"
)
M3_ALLOWLIST_EXACT_STEMS: frozenset[str] = frozenset(
    {
        "ImageCheckElabCore",
        "MainCertInline",
        "MainCertInlineMeta",
        "MainCertLayoutStaged",
        "MainCertMeta",
        "MainCertScc",
        "MainCertSegStaged",
        "MainCertFlatDecode",
        "StepSimp",
        "C0Grind",
    }
)
M3_ALLOWLIST_EXACT_PATHS: frozenset[str] = frozenset(
    {
        "LeanQbe/T/Logic/FrameCalc/AC.lean",
        "LeanQbe/T/Logic/FrameCalc/C0Stepper.lean",
        "LeanQbe/T/Logic/FrameCalc/C0StepperCore.lean",
        "LeanQbe/T/Logic/FrameCalc/FastProp.lean",
        # Meta-only `public meta def` signatures expose `Lean.Meta.Grind.GoalM`.
        "LeanQbe/T/Logic/FrameCalc/FastPropBv.lean",
        "LeanQbe/T/Logic/FrameCalc/Frame.lean",
        "LeanQbe/T/Logic/FrameCalc/HeadCore.lean",
        "LeanQbe/T/Logic/FrameCalc/HeadExpr.lean",
        "LeanQbe/T/Logic/FrameCalc/HeadLet.lean",
        "LeanQbe/T/Logic/FrameCalc/Heap.lean",
        "LeanQbe/T/Logic/FrameCalc/KStep.lean",
        "LeanQbe/T/Logic/FrameCalc/Match.lean",
        "LeanQbe/T/Logic/FrameCalc/Registry.lean",
        "LeanQbe/T/Logic/FrameCalc/Repack.lean",
        "LeanQbe/T/Logic/FrameCalc/Rules.lean",
        "LeanQbe/T/Logic/FrameCalc/Session.lean",
        "LeanQbe/T/Logic/FrameCalc/Std/Addr.lean",
        "LeanQbe/T/Logic/FrameCalc/Std/Array.lean",
        "LeanQbe/T/Logic/FrameCalc/Std/Bytes.lean",
        "LeanQbe/T/Logic/FrameCalc/Std/C0.lean",
        "LeanQbe/T/Logic/FrameCalc/Std/List.lean",
        "LeanQbe/T/Logic/FrameCalc/Std/Store.lean",
        "LeanQbe/T/Logic/FrameCalc/Steps.lean",
        "LeanQbe/T/Logic/FrameCalc/Tactic.lean",
    }
)
# Narrow exact `(file, module)` exceptions where a public tactic's type signature requires
# `Lean.Elab.Tactic.Basic` (`t_kernel_rfl`); blocks `Lean` or any other `public meta import`.
M3_EXACT_PAIR_ALLOWLIST: dict[str, frozenset[str]] = {
    "LeanQbe/T/FlatLemmas.lean": frozenset({"Lean.Elab.Tactic.Basic"}),
}
M4_PROOF_EXACT_MODS: frozenset[str] = frozenset(
    {
        "LeanQbe.T.Logic.ControlComb",
        "Kraken.SeparationTactics",
    }
)
M4_PROOF_PREFIXES: tuple[str, ...] = (
    "LeanQbe.T.Logic.C0Step",
)
# Read-only external `import all Kraken.*` exceptions that still fail compilation
# without `all`; every `(file, target)` pair is strictly scoped and non-public/non-meta.
M5_KRAKEN_READONLY_ALLOWLIST: dict[str, frozenset[str]] = {
    "LeanQbe/T/Amd64/PrintAsm0Lemmas.lean": frozenset(
        {
            "Kraken.X64.PrintATT",
            "Kraken.X64.PrintIntel",
        }
    ),
    "LeanQbe/T/Logic/MemLemmas.lean": frozenset(
        {
            "Kraken.Separation",
        }
    ),
    "LeanQbe/T/OpsLemmas.lean": frozenset(
        {
            "Kraken.Mem",
        }
    ),
}
H1_CORE_FORBIDDEN_MODS: frozenset[str] = frozenset(
    {
        "LeanQbe.T.Live",
        "LeanQbe.T.LiveW62",
        "LeanQbe.T.Spill",
    }
)
H1_BRIDGE_FORBIDDEN_MODS: frozenset[str] = frozenset(
    {
        "LeanQbe.T.MainHints",
        "LeanQbe.T.MainSplice",
    }
)
H1_SCOPE_RE = re.compile(
    r"^(?:LeanQbe/(?:.*/)?Build/.*\.lean"
    r"|LeanQbe/T/Examples/Vibesat/Link(?:/.*)?\.lean"
    r"|LeanQbe/T/MainCert[^/]*\.lean"
    r"|LeanQbe/Claims/.*\.lean)$"
)
# Exact 12 legacy live-hint Claims modules; shrink-only and guarded by a self-pruning unit
# test until migrated onto precomputed Build/* oracles.
H1_CLAIMS_GF: frozenset[str] = frozenset(
    {
        "LeanQbe/Claims/Arm64/AsmV2.lean",
        "LeanQbe/Claims/Arm64/Compiler.lean",
        "LeanQbe/Claims/Arm64/Kernels.lean",
        "LeanQbe/Claims/Arm64/LcnfRuntime.lean",
        "LeanQbe/Claims/Arm64/Lrat.lean",
        "LeanQbe/Claims/Arm64/WasmSfi.lean",
        "LeanQbe/Claims/X64/AsmV2.lean",
        "LeanQbe/Claims/X64/Compiler.lean",
        "LeanQbe/Claims/X64/Kernels.lean",
        "LeanQbe/Claims/X64/LcnfRuntime.lean",
        "LeanQbe/Claims/X64/Lrat.lean",
        "LeanQbe/Claims/X64/WasmSfi.lean",
    }
)

# Directories whose `.lean` files are strictly Tier 0 (`<= std3`, zero attest/tactic deps).
J1_TIER0_ROOTS: tuple[str, ...] = (
    "LeanQbe",
    "LeanQbeTest",
    "LeanQbeBootstrap0Test",
    "Kraken",
    "scripts",
    "test",
    "tools",
)
J1_TIER0_TOP_FILES: frozenset[str] = frozenset(
    {
        "LeanQbe.lean",
        "LeanQbeAmd64.lean",
        "LeanQbeArm64.lean",
        "LeanQbeBootstrap0.lean",
        "LeanQbeClaimsCore.lean",
        "LeanQbeClaimsX64.lean",
        "LeanQbeClaimsArm64.lean",
        "LeanQbeBedrock2.lean",
        "Kraken.lean",
        "KrakenAArch64.lean",
        "KrakenRISCV.lean",
        "Main.lean",
        "MainArm64.lean",
        "Att2Intel.lean",
        "Bedrock2C.lean",
        "KrakenRunnerX64.lean",
        "KrakenRunnerAArch64.lean",
        "KrakenRunnerRISCV.lean",
        "scripts/AuditAxioms.lean",
    }
)
# Module prefixes forbidden from appearing ANYWHERE in Tier-0 transitive import closure.
J1_FORBIDDEN_IN_TIER0_MOD_PREFIXES: tuple[str, ...] = (
    "LeanQbeNative",
    "LeanQbe.Native",
    "LeanQbeAttest",
    "LeanQbe.Attest",
    "Tier1",
    "Bao1xAttest",
    "Bao1xNetlist",
    "Bao1xBioNetlist",
    "SundanceTactic",
    "BvDecideQbe",
    "AttestTest",
    "AttestToy",
    "AttestGrindDirectTest",
    "WordLoop",
    "CollatzOneFile",
)
# Tier-1 directories scanned for [J1-b] native-eval token bans and [J1-d] toolchain parity.
J1_TIER1_ROOTS: tuple[str, ...] = (
    "tier1",
    "bv_decide_qbe",
    "attest",
    "examples",
    "bench",
)
# Transitional Tier-0 exclusion tuple (emptied in JIT-CONSOL-5; retained empty for unit tests).
J1_TIER0_EXCLUDED_SUBDIRS: tuple[str, ...] = ()
# Sole pedagogical comparison file permitted `native_decide` (never imported by Tier 0/1).
J1_NATIVE_DECIDE_ALLOWLIST: frozenset[str] = frozenset(
    {
        "examples/wordloop/WordLoopExec.lean",
    }
)
# Pedagogical baseline directory excluded from verified Tier-1 `WordLoopExec` import check.
J1_PEDAGOGICAL_BASELINE_DIRS: tuple[str, ...] = ("examples/wordloop",)
# Legacy/frozen Tier-0 subtrees excluded from [J1-b] token scanning.
# Note: `Kraken/RISCV/` and shared `Kraken/*.lean` are scanned continuously!
J1_TOKEN_SCAN_EXCLUDED_PREFIXES: tuple[str, ...] = (
    "Kraken/AArch64/",
    "Kraken/X64/",
    "LeanQbe/Bedrock2/",
)
J1_TOKEN_SCAN_EXCLUDED_FILES: frozenset[str] = frozenset(
    {
        "Kraken.lean",
        "KrakenAArch64.lean",
        "KrakenRunnerX64.lean",
        "KrakenRunnerAArch64.lean",
        # Standalone `bv_decide` tactic-ergonomics test suite (never imported by `KrakenRISCV`).
        "Kraken/RISCV/TacticsTests.lean",
        "Att2Intel.lean",
        "Bedrock2C.lean",
        "LeanQbeBedrock2.lean",
    }
)
# Negative soundness tests permitted backtick-quoted ``sorryAx name literals only.
J1_SORRY_AX_TEST_ALLOWLIST: frozenset[str] = SORRY_AX_NEGATIVE_TEST_ALLOWLIST
# Narrow exact-line attribute allowlist for non-`extern c inline` legitimate attributes:
# - `Kraken/RISCV/Parser/Elab.lean`: upstream Kraken assembly parser (`parseMetaImpl`/`parseImpl`)
# - `tier1/Tier1/Gpu/NumOptGpu.lean`: Tier-1 zero-TCB Vulkan GPU Stage-1 FFI symbols
J1_ALLOWED_ATTR_EXACT: Mapping[str, frozenset[str]] = {
    "Kraken/RISCV/Parser/Elab.lean": frozenset(
        {"@[implemented_by parseMetaImpl]", "@[implemented_by parseImpl]"}
    ),
    "tier1/Tier1/Gpu/NumOptGpu.lean": frozenset(
        {
            '@[extern "lean_numopt_gpu_probe_available"]',
            '@[extern "lean_numopt_gpu_solve_stage1"]',
        }
    ),
}
J1_BANNED_TOKEN_PRE_RE = re.compile(
    r"native_decide|evalNativeDecide|elabNativeDecideCore|ofReduceBool|ofReduceNat"
    r"|trustCompiler|bv_decide|sorry|mkSorry|mkLabeledSorry|admit|\baxiom\b|elabAxiom"
    r"|\b(?:attribute|extern|implemented_by)\b"
    rf"|{NATIVE_CFG_PRE_RE_S}"
)
J1_BANNED_TOKEN_RE = BannedTokenScanner(
    re.compile(
        rf"\b(?:{BANNED_TOKEN_CORE_WORDS_S})\b"
        r"|(?<!«)\baxiom\b"
        rf"|{PROG_OVERRIDE_RE_S}"
        r"|(?:@|\battribute\s*)\[[^\]]*(?:\b|«)(?:implemented_by|extern|csimp)(?:\b|»)"
        rf"|{NATIVE_CFG_RE_S}",
        re.MULTILINE,
    )
)
