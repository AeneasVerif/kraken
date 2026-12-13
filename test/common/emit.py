#!/usr/bin/env python3
"""Unified target-parameterized assembly emitter CLI (`test/common/emit.py`)."""
from __future__ import annotations

import os
import pathlib
import signal
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parents[2]

ARCH_CFG: dict[str, dict[str, str]] = {
    "x64": {
        "ns": "Amd64",
        "pr_mod": "PrintATTAlign",
        "isa": "x64Isa",
        "legal": "x64LegalTarget",
        "pp_fn": '(fun c => toATTAligned c ++ "\\n")',
        "hdr_pfx": '".text\\n.globl "',
        "hdr_sep": '"\\n"',
        "to_asm": "toATTAligned",
    },
    "arm64": {
        "ns": "Arm64",
        "pr_mod": "PrintAlign",
        "isa": "armIsa",
        "legal": "armLegalTarget",
        "pp_fn": '(fun c => ".p2align 2\\n" ++ toAsmAligned c ++ "\\n")',
        "hdr_pfx": '".text\\n.globl "',
        "hdr_sep": '"\\n.p2align 2\\n"',
        "to_asm": "toAsmAligned",
    },
}


def _render_template(arch: str, suite: str) -> str:
    c = ARCH_CFG[arch]
    hdr = f"import LeanQbe.T.{c['ns']}.Isa\nimport LeanQbe.T.{c['ns']}.{c['pr_mod']}\nset_option autoImplicit false\n"
    if suite == "kissat":
        mod = "LeanQbe.T.Examples.Kissat.Src.Full"
        ns = "LeanQbe.T.Examples.Kissat.Src.Full"
        fns = "kissatFns"
        return (
            f"import {mod}\nimport LeanQbe.T.Driver\n{hdr}\n"
            f"open LeanQbe.T {ns} LeanQbe.T.{c['ns']}\n\n"
            f"public def main (args : List String) : IO Unit := do\n"
            f'  let outPath : System.FilePath := args.headD "/tmp/{suite}_{arch}.s"\n'
            f"  let dirs ← IO.ofExcept (Driver.compileFns {c['isa']} {c['legal']} {fns})\n"
            f"  IO.FS.writeFile outPath (Driver.emitAsm {c['pp_fn']} {fns} dirs)\n"
        )
    if suite == "plain":
        mod = "LeanQbe.T.Examples.Kissat.Src.PlainMode"
        ns = "LeanQbe.T.Examples.Kissat.Src.PlainMode"
        fns = "kissatCfgFns"
        return (
            f"import {mod}\nimport LeanQbe.T.Driver\n{hdr}\n"
            f"open LeanQbe.T {ns} LeanQbe.T.{c['ns']}\n\n"
            f"public def main (args : List String) : IO Unit := do\n"
            f'  let outPath : System.FilePath := args.headD "/tmp/{suite}_{arch}.s"\n'
            f"  let dirs ← IO.ofExcept (Driver.compileFns {c['isa']} {c['legal']} {fns})\n"
            f"  IO.FS.writeFile outPath (Driver.emitAsm {c['pp_fn']} {fns} dirs)\n"
        )
    if suite == "lcnf":
        return (
            "import LeanQbe.T.LeanLCNF.Lower1Fast\nimport LeanQbe.T.LeanLCNF.Demo\n"
            f"import LeanQbe.T.LeanLCNF.Coverage\nimport LeanQbe.T.Driver\n{hdr}\n"
            f"open LeanQbe.T LeanQbe.T.LeanLCNF LeanQbe.T.{c['ns']}\n\n"
            "private def emitOne (tag : String) (m : LcModule) (out : System.FilePath) : IO Unit := do\n"
            "  let t0 ← IO.monoMsNow\n"
            "  let fns := Frontend.C0.tflatFnsToFns (← IO.ofExcept (lowerModuleHoFast m))\n"
            f"  let dirs ← IO.ofExcept (Driver.compileFns {c['isa']} {c['legal']} fns)\n"
            f"  IO.FS.writeFile out (Driver.emitAsm {c['pp_fn']} fns dirs)\n"
            f'  IO.eprintln s!"emit_{arch} ({{tag}}): {{fns.length}} functions in {{(← IO.monoMsNow) - t0}} ms"\n\n'
            "def main (args : List String) : IO Unit := do\n"
            f'  emitOne "demo" Demo.lcnfProgram (args.headD "lcnf_{arch}.s")\n'
            '  match args with\n  | _ :: covOut :: _ => emitOne "cov" Coverage.covProgram covOut\n  | _ => pure ()\n'
        )
    if suite == "lcnf_c0rt":
        return (
            "import LeanQbe.T.LeanLCNF.Lower1Fast\nimport LeanQbe.T.LeanLCNF.LcnfC0Full\n"
            "import LeanQbe.T.LeanLCNF.LcnfC0Demo\nimport LeanQbe.T.LeanLCNF.Demo\n"
            f"import LeanQbe.T.LeanLCNF.Coverage\nimport LeanQbe.T.Driver\n{hdr}\n"
            f"open LeanQbe.T LeanQbe.T.LeanLCNF LeanQbe.T.{c['ns']}\n\n"
            "private def covNoFloatMod : LcModule :=\n"
            "  let m := Coverage.covProgram\n"
            '  let bad (n : String) : Bool := n.contains "floatBench" || n.contains "applyFloat"\n'
            '  { m with roots := m.roots.filter (!bad ·), decls := m.decls.filter (fun d => !bad d.name),\n'
            '           externs := m.externs.filter (fun e => !e.name.startsWith "Float.") }\n\n'
            "private def emitFns (tag : String) (fns : List Fn) (out : System.FilePath) : IO Unit := do\n"
            "  let t0 ← IO.monoMsNow\n"
            f"  let dirs ← IO.ofExcept (Driver.compileFns {c['isa']} {c['legal']} fns)\n"
            f"  IO.FS.writeFile out (Driver.emitAsm {c['pp_fn']} fns dirs)\n"
            f'  IO.eprintln s!"emit_c0rt_{arch} ({{tag}}): {{fns.length}} functions in {{(← IO.monoMsNow) - t0}} ms"\n\n'
            "def main (args : List String) : IO Unit := do\n"
            "  let [rtOut, p5Out, c0demoOut, demoOut] := args\n"
            f'    | throw (IO.userError "usage: emit_c0rt_{arch} <rt.s> <p5_nf.s> <c0demo.s> <demo.s|->")\n'
            '  emitFns "rtC0Core" rtC0CoreMod.fns rtOut\n'
            '  emitFns "cov_nofloat" (Frontend.C0.tflatFnsToFns (← IO.ofExcept (lowerModuleHoFast covNoFloatMod))) p5Out\n'
            '  emitFns "c0demo" demoNatStrProgMod.fns c0demoOut\n'
            '  if demoOut != "-" then\n'
            '    emitFns "demo" (Frontend.C0.tflatFnsToFns (← IO.ofExcept (lowerModuleHoFast Demo.lcnfProgram))) demoOut\n'
        )
    if suite == "bignum":
        return (
            f"import LeanQbe.T.{c['ns']}.Bignum\nimport LeanQbe.T.{c['ns']}.{c['pr_mod']}\n"
            f"set_option autoImplicit false\nopen LeanQbe.T.{c['ns']}.Bignum\n\n"
            f"private def emitFn (name body : String) : String := {c['hdr_pfx']} ++ name ++ {c['hdr_sep']} ++ body ++ \"\\n\"\n\n"
            "def main (args : List String) : IO UInt32 := do\n"
            '  let outDir := args.headD "/tmp/leanqbe-tbignum"\n'
            f'  IO.FS.writeFile s!"{{outDir}}/mul4x4_{arch}.s" (emitFn "mul4x4" (LeanQbe.T.{c["ns"]}.{c["to_asm"]} mul4x4Compiled.code))\n'
            f'  IO.FS.writeFile s!"{{outDir}}/addMod25519_{arch}.s" (emitFn "addMod25519" (LeanQbe.T.{c["ns"]}.{c["to_asm"]} addMod25519Compiled.code))\n'
            f'  IO.FS.writeFile s!"{{outDir}}/subMod25519_{arch}.s" (emitFn "subMod25519" (LeanQbe.T.{c["ns"]}.{c["to_asm"]} subMod25519Compiled.code))\n'
            "  return 0\n"
        )
    if suite == "chacha":
        return (
            f"import LeanQbe.T.{c['ns']}.ChaCha\nimport LeanQbe.T.{c['ns']}.{c['pr_mod']}\n"
            f"set_option autoImplicit false\nopen LeanQbe.T.{c['ns']}.ChaCha\n\n"
            "def main (args : List String) : IO UInt32 := do\n"
            '  let outDir := args.headD "/tmp/leanqbe-tchacha"\n'
            f'  let asm := {c["hdr_pfx"]} ++ "chacha20Block" ++ {c["hdr_sep"]} ++ LeanQbe.T.{c["ns"]}.{c["to_asm"]} compiled.code ++ "\\n"\n'
            f'  IO.FS.writeFile s!"{{outDir}}/chacha_{arch}.s" asm\n'
            "  return 0\n"
        )
    raise ValueError(f"unknown suite {suite}")


SUITES = ("kissat", "plain", "lcnf", "lcnf_c0rt", "bignum", "chacha")
TEMPLATES: dict[tuple[str, str], str] = {
    (a, s): _render_template(a, s) for a in ("x64", "arm64") for s in SUITES
}
SUITE_ALIASES = {
    "kissat": "kissat", "solver": "kissat", "dmin": "kissat", "plain": "plain",
    "lcnf": "lcnf", "lcnf_c0rt": "lcnf_c0rt", "c0rt": "lcnf_c0rt",
    "bignum": "bignum", "t_bignum": "bignum", "chacha": "chacha", "t_chacha": "chacha",
}
ARCH_ALIASES = {
    "x64": "x64", "x86_64": "x64", "x86-64": "x64", "amd64": "x64",
    "arm64": "arm64", "aarch64": "arm64", "arm": "arm64",
}


def get_lean_cmd_and_env() -> tuple[list[str], dict[str, str]]:
    env = os.environ.copy()
    stage = env.get("STAGE_LEAN_PATH", "")
    if stage:
        lake_lib = str(ROOT / ".lake/build/lib/lean")
        env["LEAN_PATH"] = ":".join(p for p in (stage, lake_lib, env.get("LEAN_PATH", "")) if p)
        return ["lean"], env
    if env.get("LEAN_PATH", ""):
        return ["lean"], env
    return ["lake", "env", "lean"], env


def parse_args(argv: list[str]) -> tuple[list[str], str, dict[str, list[str]], dict[str, str]]:
    arch: str | None = None
    both = False
    suite_raw: str | None = None
    rest: list[str] = []
    x64_args: list[str] = []
    arm64_args: list[str] = []
    write_paths: dict[str, str] = {}
    write_single: str | None = None
    i = 0
    while i < len(argv):
        tok = argv[i]
        if tok == "--arch" and i + 1 < len(argv):
            arch = ARCH_ALIASES.get(argv[i + 1].lower())
            if arch is None:
                raise ValueError(f"invalid --arch '{argv[i + 1]}'")
            i += 2
        elif tok == "--both-arches":
            both = True
            i += 1
        elif tok == "--suite" and i + 1 < len(argv):
            suite_raw = argv[i + 1].lower()
            i += 2
        elif tok == "--x64-arg" and i + 1 < len(argv):
            x64_args.append(argv[i + 1])
            i += 2
        elif tok == "--arm64-arg" and i + 1 < len(argv):
            arm64_args.append(argv[i + 1])
            i += 2
        elif tok == "--write-source" and i + 1 < len(argv):
            write_single = argv[i + 1]
            i += 2
        elif tok == "--write-x64" and i + 1 < len(argv):
            write_paths["x64"] = argv[i + 1]
            i += 2
        elif tok == "--write-arm64" and i + 1 < len(argv):
            write_paths["arm64"] = argv[i + 1]
            i += 2
        elif tok in ("-h", "--help"):
            print("usage: python3 -B test/common/emit.py (--arch <x64|arm64> | --both-arches) --suite <suite> [args...]")
            sys.exit(0)
        else:
            rest.append(tok)
            i += 1
    if suite_raw is None or suite_raw not in SUITE_ALIASES:
        raise ValueError("missing or invalid --suite <kissat|plain|lcnf|lcnf_c0rt|bignum|chacha>")
    suite = SUITE_ALIASES[suite_raw]
    if both:
        if arch is not None:
            raise ValueError("cannot specify both --arch and --both-arches")
        has_per = bool(x64_args or arm64_args)
        return ["x64", "arm64"], suite, {"x64": x64_args if has_per else rest, "arm64": arm64_args if has_per else rest}, write_paths
    if arch is None:
        raise ValueError("missing --arch <x64|arm64> or --both-arches")
    if write_single:
        write_paths[arch] = write_single
    per = x64_args if (arch == "x64" and x64_args) else (arm64_args if (arch == "arm64" and arm64_args) else rest)
    return [arch], suite, {arch: per}, write_paths


def main(argv: list[str]) -> int:
    try:
        arches, suite, arch_args, write_paths = parse_args(argv)
    except ValueError as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        return 2
    if write_paths:
        for arch in arches:
            dst = pathlib.Path(write_paths[arch])
            dst.parent.mkdir(parents=True, exist_ok=True)
            dst.write_text(TEMPLATES[(arch, suite)], encoding="utf-8")
        return 0

    cmd_prefix, env = get_lean_cmd_and_env()
    procs: list[tuple[str, subprocess.Popen[bytes]]] = []

    def terminate_children() -> None:
        for _, p in procs:
            if p.poll() is None:
                try:
                    p.terminate()
                except OSError:
                    pass
        for _, p in procs:
            if p.poll() is None:
                try:
                    p.wait(timeout=3)
                except subprocess.TimeoutExpired:
                    try:
                        p.kill()
                    except OSError:
                        pass

    old_term = signal.signal(signal.SIGTERM, lambda s, _f: (terminate_children(), sys.exit(128 + s)))
    old_int = signal.signal(signal.SIGINT, lambda s, _f: (terminate_children(), sys.exit(128 + s)))
    try:
        with tempfile.TemporaryDirectory(prefix="leanqbe_emit_") as tmpdir:
            for arch in arches:
                script = os.path.join(tmpdir, f"emit_{arch}_{suite}.lean")
                pathlib.Path(script).write_text(TEMPLATES[(arch, suite)], encoding="utf-8")
                procs.append((arch, subprocess.Popen([*cmd_prefix, "--run", script, *arch_args[arch]], env=env)))
            rc = 0
            for arch, p in procs:
                ret = p.wait()
                if ret != 0:
                    print(f"ERROR: emit ({arch}, {suite}) exited with status {ret}", file=sys.stderr)
                    rc = rc or ret
            return rc
    finally:
        terminate_children()
        signal.signal(signal.SIGTERM, old_term)
        signal.signal(signal.SIGINT, old_int)


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
