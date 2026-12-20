"""Allowlists, grandfather sets, scope regexes, and module matchers for firewall rules."""

from __future__ import annotations

import re
import sys
from collections.abc import Iterable, Mapping
from pathlib import Path

_SCRIPTS_DIR = str(Path(__file__).resolve().parent.parent)
if _SCRIPTS_DIR not in sys.path:
    sys.path.insert(0, _SCRIPTS_DIR)

from _lean_lexer import BANNED_TOKEN_CORE_WORDS_S, SORRY_AX_NEGATIVE_TEST_ALLOWLIST  # noqa: E402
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
    f"LeanQbe.T.{m}" for m in ("PrintC", "PrintCpp", "PrintQbe", "Legal")
)
DATA_PROOF_ALLOWED_LEMMAS: frozenset[str] = frozenset({"LeanQbe.T.MainLemmas"})
PROOF_TOKEN_RE = re.compile(r"(?:Proof|Lemmas|Audit|Spec)")
DATA_PROOF_SCOPED_PREFIXES: tuple[str, ...] = ("LeanQbe.T.Examples.Kissat.Src.",)
DATA_PROOF_EXCLUDED_TOKENS: tuple[str, ...] = (
    "Proof", "Lemmas", "Audit", "Spec", "Tactics", "Util",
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
    f"LeanQbe.T.{m}"
    for m in ("MainCertInline", "MainCertScc", "MainCertSegElab", "MainCertSlices", "MainLinkSplice")
)


def _arch_prefixes(arch: str, jits: tuple[str, ...], krk: str) -> tuple[str, ...]:
    ex = tuple(
        f"LeanQbe.T.Examples.{s}.Build.{sub}{arch}."
        for s in ("Kissat", "Bitblast", "Arisca", "Cec")
        for sub in ("", "Oracle.")
    )
    lk = tuple(
        f"LeanQbe.T.Examples.LeanKernel.Accel.{j}"
        if "." in j
        else f"LeanQbe.T.Examples.LeanKernel.Accel.{j}."
        for j in jits
    )
    return (
        f"LeanQbe.T.{arch}.",
        *ex,
        f"LeanQbe.T.Examples.Vibesat.Link.{arch}",
        *lk,
        f"LeanQbe.T.Examples.NumOpt.{arch}.",
        f"LeanQbe.T.Examples.Flint.{arch}.",
        f"LeanQbe.T.Examples.BRep.{arch}.",
        f"LeanQbe.T.Examples.BRep.Query.{arch}.",
        f"Kraken.{krk}",
    )


AMD64_PREFIXES = _arch_prefixes("Amd64", ("JitX64", "JitWpX64", "Hook.DispatchWpX64"), "X64")
ARM64_PREFIXES = _arch_prefixes("Arm64", ("JitA64", "JitWpA64", "Hook.DispatchWpA64"), "AArch64")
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
# Exact per-file `[P-Ref]` grandfathered theorems (`0` files grandfathered repo-wide).
PURITY_REF_GF_THEOREMS: dict[str, frozenset[str]] = {}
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

# Exact per-file `[P-Spec]` grandfather ceilings (`0` files grandfathered repo-wide).
_PURITY_SPEC_GF_SPEC = ""


def _expand_purity_spec_gf(spec_text: str) -> dict[str, int]:
    out: dict[str, int] = {}
    cur_dir = ""
    for line in spec_text.splitlines():
        if not line.strip():
            continue
        if not line.startswith("  "):
            cur_dir, rest = line.split(":", 1)
        else:
            rest = line
        for tok in rest.split():
            stem, _, cnt_s = tok.partition("=")
            out[f"LeanQbe/T/{cur_dir}/{stem}.lean"] = int(cnt_s) if cnt_s else 1
    return out


PURITY_SPEC_GF_MAX_VIOLS: dict[str, int] = _expand_purity_spec_gf(_PURITY_SPEC_GF_SPEC)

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
# Verified fuel-free FastInterp benchmark executable (`fastinterp_bench`).
M1_VERIFIED_EXEC_ALLOWLIST: frozenset[str] = frozenset({"LeanQbe/T/FastInterp/BenchMain.lean"})
M1_EXTRA_CERT_ELAB_FILES: tuple[str, ...] = tuple(
    f"LeanQbe/T/{m}.lean"
    for m in ("MainCertLayoutStaged", "MainCertSegStaged", "MainCertInline", "MainCertScc")
)
M2_SCOPE_RE = re.compile(
    r"^(?:LeanQbe/(?:.*/)?Build/(?:Inl|Amd64|Arm64)/[^/]+\.lean"
    r"|LeanQbe/T/(?:Amd64|Arm64)/(?:[^/]*Cert[^/]*|LratBytes(?:S[0-3]?)?)\.lean)$"
)
M3_ALLOWLIST_EXACT_STEMS: frozenset[str] = frozenset(
    (
        "ImageCheckElabCore MainCertInline MainCertInlineMeta MainCertLayoutStaged "
        "MainCertMeta MainCertScc MainCertSegStaged MainCertFlatDecode"
    ).split()
)
M3_ALLOWLIST_EXACT_PATHS: frozenset[str] = frozenset(
    {
        "LeanQbe/T/Native/Std3GuardC.lean",
        "LeanQbe/T/Native/Std3GuardCEmit.lean",
        "LeanQbe/T/Native/Std3GuardCInit.lean",
        *(
            f"LeanQbe/T/Logic/FrameCalc/{m}.lean"
            for m in (
                "AC C0Stepper C0StepperCore FastProp FastPropBv Frame HeadCore HeadExpr "
                "HeadLet Heap KStep Match Registry Repack Rules Session Std/Addr Std/Array "
                "Std/Bytes Std/C0 Std/List Std/Store Steps Tactic"
            ).split()
        ),
    }
)
M3_EXACT_PAIR_ALLOWLIST: dict[str, frozenset[str]] = {
    "LeanQbe/T/FlatLemmas.lean": frozenset({"Lean.Elab.Tactic.Basic"}),
    "LeanQbe/T/Trie.lean": frozenset({"Lean.ToExpr"}),
}
M4_PROOF_EXACT_MODS: frozenset[str] = frozenset(
    {"LeanQbe.T.Logic.ControlComb", "Kraken.SeparationTactics"}
)
M4_PROOF_PREFIXES: tuple[str, ...] = ("LeanQbe.T.Logic.C0Step",)
M5_KRAKEN_READONLY_ALLOWLIST: dict[str, frozenset[str]] = {
    "LeanQbe/T/Amd64/PrintAsm0Lemmas.lean": frozenset(
        {"Kraken.X64.PrintATT", "Kraken.X64.PrintIntel"}
    ),
    "LeanQbe/T/Logic/MemLemmas.lean": frozenset({"Kraken.Separation"}),
    "LeanQbe/T/OpsLemmas.lean": frozenset({"Kraken.Mem"}),
}
# Pre-existing cross-file public FQN collisions pending peer-held owner cleanup (shrink-only!).
M7_FQN_COLLISION_ALLOWLIST: frozenset[str] = frozenset(
    {
        # Peer-held by BoringSsl Lead (`FlightHelpers.lean:599` vs `FsmFinHelpers.lean:283`).
        "LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Server.srvAeadState_set_seq",
    }
)
H1_CORE_FORBIDDEN_MODS: frozenset[str] = frozenset(
    {"LeanQbe.T.Live", "LeanQbe.T.LiveW62", "LeanQbe.T.Spill"}
)
H1_BRIDGE_FORBIDDEN_MODS: frozenset[str] = frozenset(
    {"LeanQbe.T.MainHints", "LeanQbe.T.MainSplice"}
)
H1_SCOPE_RE = re.compile(
    r"^(?:LeanQbe/(?:.*/)?Build/.*\.lean"
    r"|LeanQbe/T/Examples/Vibesat/Link(?:/.*)?\.lean"
    r"|LeanQbe/T/MainCert[^/]*\.lean"
    r"|LeanQbe/Claims/.*\.lean)$"
)
H1_CLAIMS_GF: frozenset[str] = frozenset({"LeanQbe/Claims/X64/LcnfRuntime.lean"})

J1_TIER0_ROOTS: tuple[str, ...] = (
    "LeanQbe", "LeanQbeTest", "LeanQbeBootstrap0Test", "Kraken",
    "JasminRISCV", "PlvRISCV", "float_soundness", "scripts", "test", "tools",
)
J1_TIER0_TOP_FILES: frozenset[str] = frozenset(
    (
        "LeanQbe.lean LeanQbeAmd64.lean LeanQbeArm64.lean LeanQbeBootstrap0.lean "
        "LeanQbeClaimsCore.lean LeanQbeClaimsX64.lean LeanQbeClaimsArm64.lean "
        "LeanQbeBedrock2.lean Kraken.lean KrakenAArch64.lean KrakenRISCV.lean "
        "JasminRISCV.lean PlvRISCV.lean "
        "Main.lean MainArm64.lean Att2Intel.lean Bedrock2C.lean "
        "KrakenRunnerX64.lean KrakenRunnerAArch64.lean KrakenRunnerRISCV.lean "
        "scripts/AuditAxioms.lean scripts/AuditAxiomsIR.lean "
        "scripts/AuditAxiomsC.lean scripts/AuditAxiomsCEmit.lean scripts/AuditAxiomsCInit.lean"
    ).split()
)
J1_FORBIDDEN_IN_TIER0_MOD_PREFIXES: tuple[str, ...] = tuple(
    (
        "LeanQbeNative LeanQbe.Native LeanQbeAttest LeanQbe.Attest Tier1 Bao1xAttest "
        "Bao1xNetlist Bao1xBioNetlist SundanceTactic BvDecideQbe AttestTest AttestToy "
        "AttestGrindDirectTest WordLoop CollatzOneFile"
    ).split()
)
J1_TIER1_ROOTS: tuple[str, ...] = ("tier1", "bv_decide_qbe", "attest", "examples", "bench")
J1_TIER0_EXCLUDED_SUBDIRS: tuple[str, ...] = ()
J1_NATIVE_DECIDE_ALLOWLIST: frozenset[str] = frozenset({"examples/wordloop/WordLoopExec.lean"})
J1_PEDAGOGICAL_BASELINE_DIRS: tuple[str, ...] = ("examples/wordloop",)
J1_TOKEN_SCAN_EXCLUDED_PREFIXES: tuple[str, ...] = (
    "Kraken/AArch64/", "Kraken/X64/", "LeanQbe/Bedrock2/",
)
J1_TOKEN_SCAN_EXCLUDED_FILES: frozenset[str] = frozenset(
    (
        "Kraken.lean KrakenAArch64.lean KrakenRunnerX64.lean KrakenRunnerAArch64.lean "
        "Kraken/RISCV/TacticsTests.lean Att2Intel.lean Bedrock2C.lean LeanQbeBedrock2.lean"
    ).split()
)
J1_SORRY_AX_TEST_ALLOWLIST: frozenset[str] = SORRY_AX_NEGATIVE_TEST_ALLOWLIST
J1_ALLOWED_ATTR_EXACT: Mapping[str, frozenset[str]] = {
    "Kraken/RISCV/Parser/Elab.lean": frozenset(
        {"@[implemented_by parseMetaImpl]", "@[implemented_by parseImpl]"}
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
