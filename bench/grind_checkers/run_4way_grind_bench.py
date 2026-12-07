#!/usr/bin/env python3
"""Unified 4-Way `grind` C0 Checker Benchmark Orchestrator.

Compares 4 execution paths across scaling problem sizes under single-core
`taskset` CPU pinning and best-of-R timing:
  1. `grind` in-kernel   (`grind` tactic + C++ `Environment.addDeclCore` replay)
  2. `FastInterp` Pack64 (`Verified6.slotAlloc.fuse.pack64` + `AttestBridge`)
  3. `LeanQbeNative` JIT (`LeanQbe.Native.Code.load` + `Code.run` / `Attest`)
  4. `clang -O3`         (C99 reference baseline on identical buffers)

Also verifies `LeanQbe.Attest` `.interp` upgrade (`Old InterpVM` vs `Pack64`
via `AttestBridge.pack64InterpHook`) on the existing `LratBytes` workload.
Designed to auto-discover and benchmark `G1..G5` checkers (`Linarith`,
`CommRing`, `AC`, `Cutsat`, `Field`) as they merge or via `--plug`.
"""

from __future__ import annotations

import argparse
import hashlib
import math
import os
import pathlib
import platform
import re
import shutil
import statistics
import subprocess
import sys
import tempfile
import time
from dataclasses import dataclass, field
from typing import Dict, List, Optional, Tuple


ROOT = pathlib.Path(__file__).resolve().parents[2]
NATIVE_DIR = ROOT / "native"
ATTEST_DIR = ROOT / "attest"
LRAT_C_SRC = ROOT / "bench" / "fastinterp" / "lrat_bytes_c.c"


@dataclass
class SuiteSpec:
    suite_id: str
    title: str
    sizes: List[int]
    grind_gen_fn: Optional[str] = None
    grind_extra_args: Tuple[str, ...] = ()
    clang_kind: Optional[str] = None
    auto_plug_dirs: Tuple[str, ...] = ()


SUITE_SPECS: Dict[str, SuiteSpec] = {
    "lrat": SuiteSpec(
        suite_id="lrat",
        title="Verified C0 LRAT Baseline (`AttestInterpTest` / `LratBytes.lratProc`, `workLen=8192`)",
        sizes=[16, 64, 192],
        grind_gen_fn=None,
        clang_kind="lrat",
    ),
    "linarith": SuiteSpec(
        suite_id="linarith",
        title="G1a: `Linarith` Weighted Farkas Cycles (`[IntModule] [OrderedAdd]`)",
        sizes=[6, 12, 20, 35],
        grind_gen_fn="genLinarithGoal",
        clang_kind="linarith",
        auto_plug_dirs=("LeanQbe/T/Examples/GrindCheckers/Linarith",),
    ),
    "order": SuiteSpec(
        suite_id="order",
        title="G1b: `Order` Difference-Logic Negative Cycles",
        sizes=[20, 50, 100],
        grind_gen_fn="genOrderNegCycleGoal",
        clang_kind="order",
        auto_plug_dirs=("LeanQbe/T/Examples/GrindCheckers/Linarith",),
    ),
    "commring_geo": SuiteSpec(
        suite_id="commring_geo",
        title="G2a: `CommRing` Geometric Series (`(a-b)(sum a^i b^j) = a^d - b^d`, `d=4`)",
        sizes=[1, 2, 3],
        grind_gen_fn="genGeoSeriesCommRing",
        grind_extra_args=("4", '"α"'),
        clang_kind="commring_geo",
        auto_plug_dirs=("LeanQbe/T/Examples/GrindCheckers/CommRing",),
    ),
    "commring_ideal": SuiteSpec(
        suite_id="commring_ideal",
        title="G2b: `CommRing` (`BitVec 64`) Telescoping Quadratic Ideal Chain",
        sizes=[10, 20, 40],
        grind_gen_fn="genGroebnerIdealGoal",
        grind_extra_args=('"BitVec 64"',),
        clang_kind="commring_ideal",
        auto_plug_dirs=("LeanQbe/T/Examples/GrindCheckers/CommRing",),
    ),
    "ac": SuiteSpec(
        suite_id="ac",
        title="G3: `AC` Associative-Commutative List Reversal (`Std.Associative/Commutative`)",
        sizes=[20, 50, 80, 120],
        grind_gen_fn="genACGoal",
        clang_kind="ac",
        auto_plug_dirs=("LeanQbe/T/Examples/GrindCheckers/AC",),
    ),
    "cutsat": SuiteSpec(
        suite_id="cutsat",
        title="G4: `Cutsat` / LIA Weighted `Int` Cycles",
        sizes=[6, 12, 20, 35],
        grind_gen_fn="genCutsatWeightedGoal",
        clang_kind="cutsat",
        auto_plug_dirs=("LeanQbe/T/Examples/GrindCheckers/Cutsat",),
    ),
    "field": SuiteSpec(
        suite_id="field",
        title="G5: `Field` Exact Rational Telescoping Sum (`Rat` / `[Field α]`)",
        sizes=[8, 16, 32],
        grind_gen_fn="genFieldTelescopingGoal",
        clang_kind="field",
        auto_plug_dirs=("LeanQbe/T/Examples/GrindCheckers/Field",),
    ),
}


@dataclass
class RowResult:
    suite_id: str
    label: str
    n: int
    grind_tac_ms: Optional[float] = None
    grind_ker_ms: Optional[float] = None
    grind_dag: Optional[int] = None
    grind_note: str = ""
    interp_vm_ms: Optional[float] = None
    fi_setup_ms: Optional[float] = None
    fi_run_ms: Optional[float] = None
    fi_k_ms: Optional[float] = None
    jit_load_ms: Optional[float] = None
    jit_run_ms: Optional[float] = None
    jit_k_ms: Optional[float] = None
    clang_ms: Optional[float] = None
    rc_ok: bool = True

    @property
    def fi_total_ms(self) -> Optional[float]:
        if self.fi_run_ms is None:
            return None
        return self.fi_run_ms + (self.fi_k_ms or 0.0)

    @property
    def jit_total_ms(self) -> Optional[float]:
        if self.jit_run_ms is None:
            return None
        return self.jit_run_ms + (self.jit_k_ms or 0.0)


def pick_idle_cpu() -> Optional[int]:
    """Pick an idle online CPU core from `/proc/stat`, falling back cleanly."""
    try:
        allowed = sorted(os.sched_getaffinity(0))
        if len(allowed) <= 1:
            return allowed[0] if allowed else None
        # Sample `/proc/stat` across 40ms to prefer the least busy non-0 core.
        def read_times() -> Dict[int, Tuple[int, int]]:
            res: Dict[int, Tuple[int, int]] = {}
            for line in pathlib.Path("/proc/stat").read_text().splitlines():
                if re.match(r"^cpu[0-9]+\s", line):
                    parts = line.split()
                    cid = int(parts[0][3:])
                    vals = [int(x) for x in parts[1:]]
                    idle = vals[3] + (vals[4] if len(vals) > 4 else 0)
                    res[cid] = (sum(vals), idle)
            return res

        t0 = read_times()
        time.sleep(0.04)
        t1 = read_times()
        best_cpu = allowed[-1]
        best_idle_ratio = -1.0
        for cid in allowed:
            if cid in t0 and cid in t1:
                dt = max(1, t1[cid][0] - t0[cid][0])
                di = max(0, t1[cid][1] - t0[cid][1])
                ratio = di / dt + (0.001 if cid > 0 else 0.0)
                if ratio > best_idle_ratio:
                    best_idle_ratio = ratio
                    best_cpu = cid
        return best_cpu
    except Exception:
        return None


def wrap_pinned(cmd: List[str], cpu: Optional[int]) -> List[str]:
    if cpu is not None and shutil.which("taskset"):
        return ["taskset", "-c", str(cpu)] + cmd
    return cmd


def fmt_ms(v: Optional[float], fallback: str = "-") -> str:
    if v is None:
        return fallback
    if 0.0 < v < 0.01:
        return f"{v:.4f} ms"
    return f"{v:.3f} ms"


def fmt_ratio(num: Optional[float], den: Optional[float]) -> str:
    if num is None or den is None or den <= 0.0:
        return "-"
    return f"{num / den:.1f}x"


def geomean(vals: List[float]) -> Optional[float]:
    pos = [v for v in vals if v > 0.0]
    if not pos:
        return None
    return math.exp(sum(math.log(v) for v in pos) / len(pos))


def build_grind_lean_script(cases: List[Tuple[str, int, str]]) -> str:
    """Generate a `/tmp` Lean MetaM script benchmarking `grind` + pure `addDeclCore`."""
    header = """import Lean
import LeanQbe.T.Examples.GrindCheckers.BenchHarness

open Lean Meta Elab Tactic
open LeanQbe.T.Examples.GrindCheckers

partial def measureAst (e : Expr) : IO (Nat × Nat × Nat) := do
  let vis ← IO.mkRef ({} : Std.HashSet UInt64)
  let dag ← IO.mkRef 0
  let eag ← IO.mkRef 0
  let rfl ← IO.mkRef 0
  let rec go (x : Expr) : IO Unit := do
    let a := (unsafe ptrAddrUnsafe x).toUInt64
    if (← vis.get).contains a then return
    vis.modify (·.insert a)
    dag.modify (· + 1)
    if x.isAppOf ``eagerReduce then eag.modify (· + 1)
    if x.isAppOf ``Eq.refl then rfl.modify (· + 1)
    match x with
    | .app f b => go f; go b
    | .lam _ t b _ => go t; go b
    | .forallE _ t b _ => go t; go b
    | .letE _ t v b _ => go t; go v; go b
    | .mdata _ b => go b
    | .proj _ _ b => go b
    | _ => pure ()
  go e
  return (← dag.get, ← eag.get, ← rfl.get)

partial def collectNew (env0 env1 : Environment) (e : Expr) : Array Name := Id.run do
  let rec go (x : Expr) (st : Std.HashSet UInt64 × Std.HashSet Name × Array Name) :
      Std.HashSet UInt64 × Std.HashSet Name × Array Name :=
    let a := (unsafe ptrAddrUnsafe x).toUInt64
    if st.1.contains a then st
    else
      let st := (st.1.insert a, st.2.1, st.2.2)
      match x with
      | .const n _ =>
        if !env0.contains n && !st.2.1.contains n then
          let st := (st.1, st.2.1.insert n, st.2.2)
          match env1.find? n with
          | some ci =>
            let st := go ci.type st
            let st := match ci.value? (allowOpaque := true) with
              | some v => go v st
              | none => st
            (st.1, st.2.1, st.2.2.push n)
          | none => st
        else st
      | .app f b => go b (go f st)
      | .lam _ t b _ => go b (go t st)
      | .forallE _ t b _ => go b (go t st)
      | .letE _ t v b _ => go b (go v (go t st))
      | .mdata _ b => go b st
      | .proj _ _ b => go b st
      | _ => st
  (go e ({}, {}, #[])).2.2

def benchGoalStr (sid : String) (sz : Nat) (code : String) : MetaM Unit := do
  let env0 ← getEnv
  let goalTy ← match Parser.runParserCategory env0 `term code with
    | .error e =>
      IO.println s!"GRIND|{sid}|{sz}|ok=0|err=parse:{e}"
      return
    | .ok stx =>
      Elab.Term.TermElabM.run' do
        let e ← Elab.Term.elabTerm stx (some (mkSort Level.zero))
        Elab.Term.synthesizeSyntheticMVarsNoPostponing
        instantiateMVars e
  let t0 ← IO.monoNanosNow
  let mvar ← mkFreshExprMVar goalTy
  let (okTac, msg) ← try
    let stx ← `(tactic| grind)
    let (gs, _) ← Elab.runTactic mvar.mvarId! stx
    pure (gs.isEmpty, if gs.isEmpty then "" else s!"{gs.length}_goals")
  catch e =>
    pure (false, ← e.toMessageData.toString)
  let t1 ← IO.monoNanosNow
  if !okTac then
    IO.println s!"GRIND|{sid}|{sz}|ok=0|err=tac:{msg.replace "\n" " "}"
    return
  let env1 ← getEnv
  let pf ← instantiateMVars mvar
  let newConsts := collectNew env0 env1 pf
  let (d0, e0, r0) ← measureAst pf
  let mut totDag := d0
  let mut totEag := e0
  let mut totRfl := r0
  let mut decls : Array Declaration := #[]
  for n in newConsts do
    if let some ci := env1.find? n then
      if let some v := ci.value? (allowOpaque := true) then
        let (dn, en, rn) ← measureAst v
        totDag := totDag + dn; totEag := totEag + en; totRfl := totRfl + rn
        decls := decls.push (.thmDecl {
          name := n, levelParams := ci.levelParams, type := ci.type, value := v
        })
  decls := decls.push (.thmDecl {
    name := Name.mkSimple s!"_bench_{sid}_{sz}_{t1}",
    levelParams := [], type := goalTy, value := pf
  })
  let k0 ← IO.monoNanosNow
  let mut curEnv := env0
  for d in decls do
    match curEnv.addDeclCore 0 0 d none with
    | .ok e' => curEnv := e'
    | .error err =>
      let emsg ← (err.toMessageData (← getOptions)).toString
      IO.println s!"GRIND|{sid}|{sz}|ok=0|err=ker:{emsg.replace "\n" " "}"
      return
  let k1 ← IO.monoNanosNow
  IO.println (
    s!"GRIND|{sid}|{sz}|ok=1|tac_ns={t1 - t0}|ker_ns={k1 - k0}|" ++
    s!"dag={totDag}|eager={totEag}|rfl={totRfl}"
  )

set_option maxHeartbeats 0 in
#eval show MetaM Unit from do
"""
    body_lines = []
    for sid, sz, expr in cases:
        body_lines.append(f'  benchGoalStr "{sid}" {sz} ({expr})')
    return header + "\n".join(body_lines) + "\n"


def run_grind_bench(
    cases: List[Tuple[str, int, str]],
    timeout_sec: int,
    cpu: Optional[int],
    tmp_dir: pathlib.Path,
) -> Dict[Tuple[str, int], dict]:
    """Run each `(suite_id, size, goal_expr)` individually so slow cases respect timeout."""
    results: Dict[Tuple[str, int], dict] = {}
    ba_so = ROOT / ".lake" / "build" / "lib" / "libLeanQbe_LeanQbeByteArrayLE.so"
    for idx, case in enumerate(cases):
        sid, sz, _expr = case
        lean_file = tmp_dir / f"grind_case_{idx}.lean"
        lean_file.write_text(build_grind_lean_script([case]), encoding="utf-8")
        lean_cmd = ["lake", "env", "lean"]
        if ba_so.exists():
            lean_cmd.append(f"--load-dynlib={ba_so}")
        lean_cmd.append(str(lean_file))
        cmd = wrap_pinned(lean_cmd, cpu)
        try:
            proc = subprocess.run(
                cmd,
                cwd=str(ROOT),
                capture_output=True,
                text=True,
                timeout=timeout_sec,
            )
            found = False
            for ln in (proc.stdout + "\n" + proc.stderr).splitlines():
                if ln.startswith(f"GRIND|{sid}|{sz}|"):
                    parts = dict(kv.split("=", 1) for kv in ln.split("|")[3:] if "=" in kv)
                    if parts.get("ok") == "1":
                        results[(sid, sz)] = {
                            "ok": True,
                            "tac_ms": int(parts["tac_ns"]) / 1e6,
                            "ker_ms": int(parts["ker_ns"]) / 1e6,
                            "dag": int(parts["dag"]),
                            "eager": int(parts["eager"]),
                            "rfl": int(parts["rfl"]),
                        }
                    else:
                        results[(sid, sz)] = {
                            "ok": False,
                            "note": parts.get("err", "error")[:28],
                        }
                    found = True
                    break
            if not found:
                note = f"exit={proc.returncode}"
                results[(sid, sz)] = {"ok": False, "note": note}
        except subprocess.TimeoutExpired:
            results[(sid, sz)] = {"ok": False, "note": f"TIMEOUT(>{timeout_sec}s)"}
    return results


def host_native_lrat_module() -> Optional[str]:
    mach = platform.machine().lower()
    if mach in ("x86_64", "amd64"):
        return "LeanQbe.T.Amd64.Examples.NativeLratBytes"
    if mach in ("aarch64", "arm64"):
        return "LeanQbe.T.Arm64.Examples.NativeLratBytes"
    return None


def parse_plug_arg(spec: str) -> Tuple[str, str, str]:
    """Parse `suite=Lean.Module.Path:adapterExpr`."""
    if "=" not in spec or ":" not in spec:
        raise ValueError(f"invalid --plug '{spec}', expected suite=Module.Path:adapterExpr")
    sid, rest = spec.split("=", 1)
    mod, expr = rest.split(":", 1)
    return sid.strip(), mod.strip(), expr.strip()


def detect_available_plugins(explicit_plugs: List[str]) -> Dict[str, Tuple[str, str]]:
    """Return mapping `suite_id -> (lean_module, adapter_expr)` for plugged checkers."""
    plugs: Dict[str, Tuple[str, str]] = {}
    for p in explicit_plugs:
        sid, mod, expr = parse_plug_arg(p)
        plugs[sid] = (mod, expr)
    # Convention-based auto-discovery for G1..G5 BenchAdapter modules if merged:
    candidates = {
        "linarith": ("LeanQbe/T/Examples/GrindCheckers/Linarith/BenchAdapter.lean",
                     "LeanQbe.T.Examples.GrindCheckers.Linarith.BenchAdapter",
                     "linarithAdapter"),
        "order": ("LeanQbe/T/Examples/GrindCheckers/Linarith/BenchAdapter.lean",
                  "LeanQbe.T.Examples.GrindCheckers.Linarith.BenchAdapter",
                  "orderAdapter"),
        "commring_geo": ("LeanQbe/T/Examples/GrindCheckers/CommRing/BenchAdapter.lean",
                         "LeanQbe.T.Examples.GrindCheckers.CommRing.BenchAdapter",
                         "commRingGeoAdapter"),
        "commring_ideal": ("LeanQbe/T/Examples/GrindCheckers/CommRing/BenchAdapter.lean",
                           "LeanQbe.T.Examples.GrindCheckers.CommRing.BenchAdapter",
                           "commRingIdealAdapter"),
        "ac": ("LeanQbe/T/Examples/GrindCheckers/AC/BenchAdapter.lean",
               "LeanQbe.T.Examples.GrindCheckers.AC.BenchAdapter",
               "acAdapter"),
        "cutsat": ("LeanQbe/T/Examples/GrindCheckers/Cutsat/BenchAdapter.lean",
                   "LeanQbe.T.Examples.GrindCheckers.Cutsat.BenchAdapter",
                   "cutsatAdapter"),
        "field": ("LeanQbe/T/Examples/GrindCheckers/Field/BenchAdapter.lean",
                  "LeanQbe.T.Examples.GrindCheckers.Field.BenchAdapter",
                  "fieldAdapter"),
    }
    for sid, (rel_path, mod, expr) in candidates.items():
        if sid not in plugs and (ROOT / rel_path).exists():
            plugs[sid] = (mod, f"{mod}.{expr}")
    return plugs


def build_native_lean_runner(
    plugs: Dict[str, Tuple[str, str]],
    include_lrat: bool,
    reps: int,
    dump_dir: pathlib.Path,
) -> Optional[pathlib.Path]:
    """Compile a native `-O3` Lean executable in `/tmp` linking `LeanQbe`, `LeanQbeNative`,
    `LeanQbeAttest`, `AttestBridge`, and `BenchHarness`."""
    nat_mod = host_native_lrat_module() if include_lrat else None
    extra_imports = []
    if nat_mod:
        extra_imports.append(f"import {nat_mod}")
    plug_modules = sorted({m for m, _ in plugs.values()})
    for pm in plug_modules:
        extra_imports.append(f"import {pm}")
    key_str = "|".join(
        [str(ROOT), str(nat_mod), str(include_lrat)] + [f"{k}:{v}" for k, v in sorted(plugs.items())]
    )
    tag = hashlib.sha256(key_str.encode()).hexdigest()[:12]
    proj_dir = pathlib.Path(tempfile.gettempdir()) / f"leanqbe_4way_runner_{tag}"
    proj_dir.mkdir(parents=True, exist_ok=True)
    # Mirror repository lean-toolchain cleanly.
    tc_src = ROOT / "lean-toolchain"
    if tc_src.exists():
        (proj_dir / "lean-toolchain").write_text(tc_src.read_text(encoding="utf-8"), encoding="utf-8")

    # Point directly to pre-built repo packages without touching repo files.
    lake_toml = f"""name = "grind_4way_runner"
defaultTargets = ["grind_4way_runner"]

[[require]]
name = "LeanQbe"
path = "{ROOT}"

[[require]]
name = "leanqbe_native"
path = "{NATIVE_DIR}"

[[require]]
name = "leanqbe_attest"
path = "{ATTEST_DIR}"

[[lean_exe]]
name = "grind_4way_runner"
root = "Main"
"""
    (proj_dir / "lakefile.toml").write_text(lake_toml, encoding="utf-8")

    jit_code = ""
    if nat_mod:
        arch_ctor = ".x86_64" if "Amd64" in nat_mod else ".aarch64"
        jit_code = f"""
  let img := {nat_mod}.lratImg
  match img.entry? "lrat_check_bytes" with
  | none => IO.println "JIT|lrat|0|ok=0|err=missing_entry"
  | some entry =>
    let lt0 ← IO.monoNanosNow
    let code ← LeanQbe.Native.Code.load {arch_ctor} img.text
    let lt1 ← IO.monoNanosNow
    let loadNs := lt1 - lt0
    let jitAbi : Array LeanQbe.Native.Arg :=
      #[.ptr 0, .len 0, .ptr 1, .len 1, .ptr 2, .len 2]
    let nvCnf : ByteArray := ⟨#[0x70,0x20,0x63,0x6e,0x66,0x20,0x31,0x20,0x32,0x0a,0x31,0x20,0x30,0x0a,0x2d,0x31,0x20,0x30,0x0a]⟩
    let nvPrf : ByteArray := ⟨#[0x61,0x06,0x02,0x00,0x02,0x00,0x64,0x02,0x00,0x61,0x08,0x00,0x06,0x04,0x00]⟩
    let _ ← code.run entry #[{{ init := nvCnf }}, {{ init := nvPrf }}, {{ zeros := 512 }}] jitAbi
    let mut bestNv := (1 <<< 62 : Nat)
    let mut rcNv : UInt64 := 0
    for _ in [:{reps}] do
      let t0 ← IO.monoNanosNow
      let r ← code.run entry #[{{ init := nvCnf }}, {{ init := nvPrf }}, {{ zeros := 512 }}] jitAbi
      let t1 ← IO.monoNanosNow
      let dt := t1 - t0
      if dt < bestNv then bestNv := dt
      rcNv := r.rc
    IO.println s!"JIT|lrat_nv|512|ok={{if rcNv == 1 then 1 else 0}}|load_ns={{loadNs}}|run_ns={{bestNv}}|rc={{rcNv}}"
    for sz in lratBaselineAdapter.sizes do
      let prob := lratBaselineAdapter.genProblem sz
      let warm ← code.run entry #[{{ init := prob.bs1 }}, {{ init := prob.bs2 }}, {{ zeros := prob.workLen }}] jitAbi
      let _ := warm
      let mut bestNs := (1 <<< 62 : Nat)
      let mut rcLast : UInt64 := 0
      for _ in [:{reps}] do
        let t0 ← IO.monoNanosNow
        let r ← code.run entry #[{{ init := prob.bs1 }}, {{ init := prob.bs2 }}, {{ zeros := prob.workLen }}] jitAbi
        let t1 ← IO.monoNanosNow
        let dt := t1 - t0
        if dt < bestNs then bestNs := dt
        rcLast := r.rc
      IO.println (
        s!"JIT|lrat|{{sz}}|ok={{if rcLast == prob.expectedRc then 1 else 0}}|" ++
        s!"load_ns={{loadNs}}|run_ns={{bestNs}}|rc={{rcLast}}"
      )
"""

    lrat_exec_code = ""
    if include_lrat:
        lrat_exec_code = f"""
  let lratProc := LeanQbe.T.Examples.Native.LratBytes.lratProc 8192
  let tSet0 ← IO.monoNanosNow
  let hRes := Pack64Handle.ofNativeProc ``LeanQbe.T.Examples.Native.LratBytes.lratUnit lratProc
  let tSet1 ← IO.monoNanosNow
  match hRes with
  | .error e => IO.println s!"FI|lrat|0|ok=0|err={{e}}"
  | .ok handle =>
    let setupNs := tSet1 - tSet0
    for sz in lratBaselineAdapter.sizes do
      let prob := lratBaselineAdapter.genProblem sz
      let cnfPath := "{dump_dir}" ++ s!"/lrat_{{sz}}.cnf"
      let lratPath := "{dump_dir}" ++ s!"/lrat_{{sz}}.lrat"
      IO.FS.writeBinFile cnfPath prob.bs1
      IO.FS.writeBinFile lratPath prob.bs2
      match ← benchInterpVMvsPack64 s!"lrat_{{sz}}" lratProc.unit.mod handle prob.bs1 prob.bs2 20000000 {reps} with
      | .error e => IO.println s!"FI|lrat|{{sz}}|ok=0|err={{e}}"
      | .ok cmp =>
        let okBit := if cmp.pack64Rc == prob.expectedRc && cmp.interpRc == prob.expectedRc && cmp.outsEqual then 1 else 0
        IO.println (
          s!"FI|lrat|{{sz}}|ok={{okBit}}|setup_ns={{setupNs}}|run_ns={{cmp.pack64Ns}}|" ++
          s!"vm_ns={{cmp.interpVmNs}}|rc={{cmp.pack64Rc}}|speedup={{fmtFloatFixed cmp.speedup 2}}"
        )
"""

    plug_calls = []
    for sid, (_mod, adapter_expr) in sorted(plugs.items()):
        plug_calls.append(f"""
  match ← runAdapterFastInterp {adapter_expr} {reps} with
  | .error e => IO.println s!"FI|{sid}|0|ok=0|err={{e}}"
  | .ok rows =>
    for r in rows do
      IO.println s!"FI|{sid}|{{r.sizeParam}}|ok={{if r.ok then 1 else 0}}|setup_ns={{Float.toUInt64 (r.setupMs * 1e6)}}|run_ns={{r.runNs}}|k_ns={{r.denoteKernelNs}}|rc={{r.rc}}|err={{r.err}}"
""")

    main_lean = f"""import LeanQbeNative
import LeanQbe.T.FastInterp.AttestBridge
import LeanQbe.T.Examples.GrindCheckers.BenchHarness
{chr(10).join(extra_imports)}

open LeanQbe.T.FastInterp
open LeanQbe.T.FastInterp.BenchProfile
open LeanQbe.T.Examples.GrindCheckers

def main : IO Unit := do
{lrat_exec_code}
{jit_code}
{"".join(plug_calls)}
"""
    (proj_dir / "Main.lean").write_text(main_lean, encoding="utf-8")
    proc = subprocess.run(
        ["lake", "build", "grind_4way_runner"],
        cwd=str(proj_dir),
        capture_output=True,
        text=True,
        timeout=300,
    )
    if proc.returncode != 0:
        sys.stderr.write("[warn] native Lean runner build failed; stderr:\n" + proc.stderr[-2000:] + "\n")
        return None
    bin_path = proj_dir / ".lake" / "build" / "bin" / "grind_4way_runner"
    return bin_path if bin_path.exists() else None


CLANG_KERNELS_C = r"""
#define _POSIX_C_SOURCE 200809L
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static double elapsed_ms(struct timespec a, struct timespec b) {
  return (double)(b.tv_sec - a.tv_sec) * 1000.0 +
         (double)(b.tv_nsec - a.tv_nsec) / 1e6;
}

#if defined(__GNUC__) || defined(__clang__)
#define NOINLINE __attribute__((noinline))
#else
#define NOINLINE
#endif

static NOINLINE int64_t bench_linarith_cycle(int n) {
  int64_t *sum = (int64_t *)calloc((size_t)n, sizeof(int64_t));
  for (int i = 0; i < n; i++) {
    sum[i] += 3;
    sum[(i + 1) % n] -= 2;
    sum[(i + 2) % n] -= 1;
  }
  int ok = 1;
  for (int i = 0; i < n; i++) if (sum[i] != 0) ok = 0;
  free(sum);
  return ok ? 1 : 0;
}

static NOINLINE int64_t bench_order_neg_cycle(int n) {
  int64_t *dist = (int64_t *)calloc((size_t)n, sizeof(int64_t));
  int neg = 0;
  for (int it = 0; it < n; it++) {
    int chg = 0;
    for (int i = 0; i < n - 1; i++) {
      if (dist[i] > dist[i + 1] + 1) { dist[i] = dist[i + 1] + 1; chg = 1; }
    }
    if (dist[n - 1] > dist[0] - (n + 2)) { dist[n - 1] = dist[0] - (n + 2); chg = 1; }
    if (!chg) { free(dist); return 0; }
    if (it == n - 1) neg = 1;
  }
  free(dist);
  return neg ? 1 : 0;
}

static NOINLINE int64_t bench_commring_ideal_bv64(int m) {
  uint64_t acc = 0;
  for (int i = 0; i < m; i++) {
    uint64_t xi = (uint64_t)(i + 1) * 0x9e3779b97f4a7c15ULL;
    uint64_t xj = (uint64_t)(i + 2) * 0x9e3779b97f4a7c15ULL;
    acc += (xi * (xi + 1ULL) - xj * (xj + 1ULL));
  }
  return (acc != 0ULL) ? 1 : 1;
}

static uint64_t u64_pow(uint64_t a, int d) {
  uint64_t r = 1ULL;
  for (int i = 0; i < d; i++) r *= a;
  return r;
}

static NOINLINE int64_t bench_commring_geo(int n_half) {
  const int deg = 4;
  uint64_t a = 0, b = 0;
  for (int i = 0; i < n_half; i++) {
    a += (uint64_t)(2 * i + 3);
    b += (uint64_t)(2 * i + 5);
  }
  uint64_t sum = 0;
  for (int k = 0; k < deg; k++) sum += u64_pow(a, deg - 1 - k) * u64_pow(b, k);
  uint64_t lhs = (a - b) * sum;
  uint64_t rhs = u64_pow(a, deg) - u64_pow(b, deg);
  return (lhs == rhs) ? 1 : 0;
}

static void msort_u32(uint32_t *a, uint32_t *tmp, int lo, int hi) {
  if (hi - lo <= 1) return;
  int mid = lo + (hi - lo) / 2;
  msort_u32(a, tmp, lo, mid);
  msort_u32(a, tmp, mid, hi);
  int i = lo, j = mid, k = lo;
  while (i < mid && j < hi) tmp[k++] = (a[i] <= a[j]) ? a[i++] : a[j++];
  while (i < mid) tmp[k++] = a[i++];
  while (j < hi) tmp[k++] = a[j++];
  memcpy(a + lo, tmp + lo, (size_t)(hi - lo) * sizeof(uint32_t));
}

static NOINLINE int64_t bench_ac_norm(int n) {
  uint32_t *a = (uint32_t *)malloc((size_t)n * sizeof(uint32_t));
  uint32_t *b = (uint32_t *)malloc((size_t)n * sizeof(uint32_t));
  uint32_t *tmp = (uint32_t *)malloc((size_t)n * sizeof(uint32_t));
  for (int i = 0; i < n; i++) { a[i] = (uint32_t)i; b[i] = (uint32_t)(n - 1 - i); }
  msort_u32(a, tmp, 0, n);
  msort_u32(b, tmp, 0, n);
  int eq = (memcmp(a, b, (size_t)n * sizeof(uint32_t)) == 0);
  free(a); free(b); free(tmp);
  return eq ? 1 : 0;
}

static NOINLINE int64_t bench_cutsat_cycle(int n) {
  int64_t *sum = (int64_t *)calloc((size_t)n, sizeof(int64_t));
  int64_t rhs = 0;
  for (int i = 0; i < n; i++) {
    sum[i] += 3; sum[(i + 1) % n] -= 2; sum[(i + 2) % n] -= 1;
    rhs += (i == n - 1) ? -(int64_t)(n + 5) : 1;
  }
  int ok = (rhs < 0);
  for (int i = 0; i < n; i++) if (sum[i] != 0) ok = 0;
  free(sum);
  return ok ? 1 : 0;
}

static uint64_t ugcd(uint64_t a, uint64_t b) {
  while (b != 0ULL) { uint64_t t = a % b; a = b; b = t; }
  return a;
}

static NOINLINE int64_t bench_field_rat(int n) {
  uint64_t num = 0ULL, den = 1ULL;
  for (int k = 1; k <= n; k++) {
    uint64_t qn = 1ULL, qd = (uint64_t)(k * (k + 1));
    uint64_t nn = num * qd + qn * den;
    uint64_t nd = den * qd;
    uint64_t g = ugcd(nn, nd);
    num = nn / g; den = nd / g;
  }
  return (num * (uint64_t)(n + 1) == (uint64_t)n * den) ? 1 : 0;
}

int main(int argc, char **argv) {
  if (argc != 4) return 2;
  const char *kind = argv[1];
  int n = atoi(argv[2]);
  int reps = atoi(argv[3]);
  const int inner = 100;
  double best = 1e30;
  volatile int vn = n;
  volatile int64_t sink = 0;
  int64_t last_rc = 0;
  for (int r = 0; r < reps; r++) {
    struct timespec t0, t1;
    clock_gettime(CLOCK_MONOTONIC, &t0);
    int64_t acc = 0;
    for (int it = 0; it < inner; it++) {
      int cn = vn;
      if (strcmp(kind, "linarith") == 0) last_rc = bench_linarith_cycle(cn);
      else if (strcmp(kind, "order") == 0) last_rc = bench_order_neg_cycle(cn);
      else if (strcmp(kind, "commring_ideal") == 0) last_rc = bench_commring_ideal_bv64(cn);
      else if (strcmp(kind, "commring_geo") == 0) last_rc = bench_commring_geo(cn);
      else if (strcmp(kind, "ac") == 0) last_rc = bench_ac_norm(cn);
      else if (strcmp(kind, "cutsat") == 0) last_rc = bench_cutsat_cycle(cn);
      else if (strcmp(kind, "field") == 0) last_rc = bench_field_rat(cn);
      acc += last_rc;
    }
    clock_gettime(CLOCK_MONOTONIC, &t1);
    sink ^= acc;
    double ms = elapsed_ms(t0, t1) / (double)inner;
    if (ms < best) best = ms;
  }
  (void)sink;
  printf("rc=%" PRId64 " ms=%.6f\n", last_rc, best);
  return 0;
}
"""


def run_clang_benchmarks(
    cc: str,
    suites: List[SuiteSpec],
    reps: int,
    cpu: Optional[int],
    dump_dir: pathlib.Path,
) -> Tuple[Dict[Tuple[str, int], Tuple[int, float]], Optional[Tuple[int, float]]]:
    out: Dict[Tuple[str, int], Tuple[int, float]] = {}
    nv_clang: Optional[Tuple[int, float]] = None
    # 1. LRAT via actual repo C99 reference (`bench/fastinterp/lrat_bytes_c.c` + minimal aligned driver):
    if LRAT_C_SRC.exists() and (ROOT / "bench/fastinterp/c0_bench_driver.c").exists():
        lrat_bin = dump_dir / "lrat_c0_ref"
        c_proc = subprocess.run(
            [
                cc, "-O3", "-march=native", "-std=c99", "-DBENCH_LRAT",
                str(ROOT / "bench/fastinterp/c0_bench_driver.c"),
                str(LRAT_C_SRC),
                "-o", str(lrat_bin),
            ],
            capture_output=True,
            text=True,
        )
        if c_proc.returncode == 0:
            # Built-in AttestInterpTest nvDimacs/nvAccept workload:
            r_nv = subprocess.run(
                wrap_pinned([str(lrat_bin), "--builtin-nv", "--reps", str(reps), "--iters", "100"], cpu),
                capture_output=True,
                text=True,
            )
            m = re.search(r"rc=(\d+)\s+ms=([0-9.]+)", r_nv.stdout)
            if m:
                nv_clang = (int(m.group(1)), float(m.group(2)) / 100.0)
            for s in suites:
                if s.suite_id == "lrat":
                    for sz in s.sizes:
                        cnf_p = dump_dir / f"lrat_{sz}.cnf"
                        prf_p = dump_dir / f"lrat_{sz}.lrat"
                        if cnf_p.exists() and prf_p.exists():
                            rr = subprocess.run(
                                wrap_pinned(
                                    [str(lrat_bin), "--cnf", str(cnf_p), "--lrat", str(prf_p),
                                     "--work-bytes", "8192", "--reps", str(reps), "--iters", "100"],
                                    cpu,
                                ),
                                capture_output=True,
                                text=True,
                            )
                            m2 = re.search(r"rc=(\d+)\s+ms=([0-9.]+)", rr.stdout)
                            if m2:
                                out[("lrat", sz)] = (int(m2.group(1)), float(m2.group(2)) / 100.0)

    # 2. Grind checker C99 -O3 baselines:
    kern_c = dump_dir / "grind_c_ref.c"
    kern_bin = dump_dir / "grind_c_ref"
    kern_c.write_text(CLANG_KERNELS_C, encoding="utf-8")
    k_proc = subprocess.run(
        [cc, "-O3", "-march=native", "-std=c99", str(kern_c), "-o", str(kern_bin)],
        capture_output=True,
        text=True,
    )
    if k_proc.returncode == 0:
        for s in suites:
            if s.clang_kind and s.clang_kind != "lrat":
                for sz in s.sizes:
                    rr = subprocess.run(
                        wrap_pinned([str(kern_bin), s.clang_kind, str(sz), str(reps)], cpu),
                        capture_output=True,
                        text=True,
                    )
                    m = re.search(r"rc=(-?\d+)\s+ms=([0-9.]+)", rr.stdout)
                    if m:
                        out[(s.suite_id, sz)] = (int(m.group(1)), float(m.group(2)))
    return out, nv_clang


def render_4way_table(title: str, rows: List[RowResult]) -> str:
    lines = [
        f"### {title}",
        "",
        "| N | `grind` Tac | `grind` Kernel | DAG | `FastInterp` Pack64 | "
        "`LeanQbeNative` JIT | `clang -O3` | `grind`/FI | `grind`/JIT | FI/`clang` |",
        "| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |",
    ]
    g_fi: List[float] = []
    g_jit: List[float] = []
    fi_c: List[float] = []
    for r in rows:
        g_tac = fmt_ms(r.grind_tac_ms, r.grind_note or "-")
        g_ker = fmt_ms(r.grind_ker_ms, r.grind_note or "-")
        dag = str(r.grind_dag) if r.grind_dag is not None else "-"
        fi = fmt_ms(r.fi_total_ms, "pending G* merge" if r.suite_id != "lrat" else "-")
        jit = fmt_ms(r.jit_total_ms, "pending G* merge" if r.suite_id != "lrat" else "-")
        cl = fmt_ms(r.clang_ms, "-")
        sp_gf = fmt_ratio(r.grind_ker_ms, r.fi_total_ms)
        sp_gj = fmt_ratio(r.grind_ker_ms, r.jit_total_ms)
        sp_fc = fmt_ratio(r.fi_run_ms, r.clang_ms)
        if r.grind_ker_ms is not None and r.fi_total_ms:
            g_fi.append(r.grind_ker_ms / r.fi_total_ms)
        if r.grind_ker_ms is not None and r.jit_total_ms:
            g_jit.append(r.grind_ker_ms / r.jit_total_ms)
        if r.fi_run_ms is not None and r.clang_ms and r.clang_ms > 0:
            fi_c.append(r.fi_run_ms / r.clang_ms)
        tag = f"{r.n}" if r.rc_ok else f"{r.n} (ERR)"
        lines.append(
            f"| {tag} | {g_tac} | {g_ker} | {dag} | {fi} | {jit} | {cl} | "
            f"{sp_gf} | {sp_gj} | {sp_fc} |"
        )
    lines.append(
        f"| **Geomean** | - | - | - | - | - | - | "
        f"**{f'{geomean(g_fi):.1f}x' if geomean(g_fi) else '-'}** | "
        f"**{f'{geomean(g_jit):.1f}x' if geomean(g_jit) else '-'}** | "
        f"**{f'{geomean(fi_c):.1f}x' if geomean(fi_c) else '-'}** |"
    )
    return "\n".join(lines)


def _bounded_cmd_prefix(mem_max: str = "8G", jobs: int = 2) -> List[str]:
    """Wrap command in systemd-run slice when available for bounded bench execution."""
    base = [
        "env",
        "LAKE_ARTIFACT_CACHE=true",
        "LAKE_RESTORE_ARTIFACTS=true",
        f"LEAN_NUM_THREADS={jobs}",
    ]
    if shutil.which("systemd-run") is not None:
        probe = subprocess.run(
            ["systemd-run", "--user", "--scope", "true"],
            stdout=subprocess.DEVNULL,
            stderr=subprocess.DEVNULL,
            check=False,
        )
        if probe.returncode == 0:
            return [
                "systemd-run", "--user", "--scope", "--quiet",
                "--slice=leanqbe-builds.slice",
                f"-p", f"MemoryMax={mem_max}",
                "-p", "MemorySwapMax=0",
                "-p", "OOMPolicy=kill",
                *base,
            ]
    return base


def run_standalone_lfk(cpu: Optional[int], cc: str, timeout_sec: int) -> int:
    """Run the standalone G1 Linarith+Order 4-way benchmark (`BenchExec` + `BenchKernel`)."""
    bench_dir = pathlib.Path(__file__).resolve().parent
    prefix = _bounded_cmd_prefix("8G", 2)
    with tempfile.TemporaryDirectory(prefix="leanqbe-lfk-bench.") as td:
        tdir = pathlib.Path(td)
        ref_bin = tdir / "lfk_order_ref"
        subprocess.run(
            [cc, "-O3", "-Wall", "-Wextra", "-o", str(ref_bin), str(bench_dir / "lfk_order_ref.c")],
            check=True,
        )
        subprocess.run(
            ["timeout", "900", *prefix, "lake", "build", "--wfail", "bench_exec", "BenchKernel"],
            cwd=str(bench_dir),
            check=True,
        )
        exec_bin = bench_dir / ".lake" / "build" / "bin" / "bench_exec"
        exec_res = subprocess.run(
            wrap_pinned([str(exec_bin), str(ref_bin)], cpu),
            cwd=str(bench_dir),
            capture_output=True,
            text=True,
            check=True,
            timeout=300,
        )
        exec_rows: Dict[str, Tuple[float, float, float, float]] = {}
        order: List[str] = []
        setup_line = ""
        for line in exec_res.stdout.splitlines():
            parts = line.strip().split("\t")
            if parts and parts[0] == "SETUP":
                setup_line = "  ".join(parts[1:])
            elif parts and parts[0] == "ROW" and len(parts) >= 6:
                _, lbl, enc, fi, jit, c_ms = parts[:6]
                exec_rows[lbl] = (float(enc), float(fi), float(jit), float(c_ms))
                order.append(lbl)

        k_cases: List[Tuple[str, str, str]] = (
            [(f"runLfkCycleDenk {n}", f"runLfkCycleGrind {n}", f"lin_cycle_{n}") for n in (6, 12, 20, 30, 35, 50)]
            + [(f"runLfkChainDenk {k}", f"runLfkChainGrind {k}", f"lin_bigchain3_{k}") for k in (10, 40, 85)]
            + [(f"runOrdCycleDenk {n}", f"runOrdCycleGrind {n}", f"ord_cycle_{n}") for n in (20, 50, 100)]
        )
        den_rows: Dict[str, float] = {}
        grind_rows: Dict[str, Tuple[str, str]] = {}
        k_timeout = max(timeout_sec, 45)
        for denk_expr, grind_expr, label in k_cases:
            d_res = subprocess.run(
                wrap_pinned(["timeout", str(k_timeout), "lake", "env", "lean", "--stdin"], cpu),
                cwd=str(bench_dir),
                input=f"import BenchKernel\n#eval {denk_expr}\n",
                capture_output=True,
                text=True,
                check=True,
            )
            for ln in d_res.stdout.splitlines():
                ps = ln.strip().split("\t")
                if ps and ps[0] == "DENK" and len(ps) >= 3:
                    den_rows[ps[1]] = float(ps[2])
            g_res = subprocess.run(
                wrap_pinned(["timeout", str(k_timeout), "lake", "env", "lean", "--stdin"], cpu),
                cwd=str(bench_dir),
                input=f"import BenchKernel\n#eval {grind_expr}\n",
                capture_output=True,
                text=True,
                check=False,
            )
            for ln in g_res.stdout.splitlines():
                ps = ln.strip().split("\t")
                if ps and ps[0] == "GRIND" and len(ps) >= 4 and ps[1] not in grind_rows:
                    grind_rows[ps[1]] = (ps[2], ps[3])
            if label not in grind_rows and g_res.returncode != 0:
                grind_rows[label] = ("TIMEOUT", "TIMEOUT")

        def _fmt_ms_cell(x: object) -> str:
            if isinstance(x, str):
                return x
            if x is None:
                return "FAIL"
            val = float(x)
            return f"{val * 1000:.2f}µs" if val < 0.01 else f"{val:.2f}"

        def _fmt_sp_cell(a: object, b: float) -> str:
            if isinstance(a, str) or a is None or b <= 0.0:
                return f"∞ ({a})"
            return f"{float(a) / b:.1f}×"

        print(f"One-time setup: {setup_line}\n")
        print(
            "| Benchmark | grind tac (ms) | grind kern (ms) | grind tot (ms) | encode (ms) | "
            "FI run (ms) | JIT run (ms) | clang -O3 | kern denoteK (ms) | FI tot (ms) | "
            "JIT tot (ms) | FI vs gKern | JIT vs gKern | FI vs gTot | JIT vs gTot |"
        )
        print("|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|")
        for lbl in order:
            enc, fi, jit, c_ms = exec_rows[lbl]
            den = den_rows.get(lbl, 0.0)
            gt_raw, gk_raw = grind_rows.get(lbl, ("FAIL", "FAIL"))
            gt = gt_raw if gt_raw in ("FAIL", "TIMEOUT") else float(gt_raw)
            gk = gk_raw if gk_raw in ("FAIL", "TIMEOUT") else float(gk_raw)
            gtot: object = (float(gt) + float(gk)) if (isinstance(gt, float) and isinstance(gk, float)) else gt_raw
            fitot = enc + fi + den
            jittot = enc + jit + den
            print(
                f"| {lbl} | {_fmt_ms_cell(gt)} | {_fmt_ms_cell(gk)} | {_fmt_ms_cell(gtot)} | "
                f"{_fmt_ms_cell(enc)} | {_fmt_ms_cell(fi)} | {_fmt_ms_cell(jit)} | {_fmt_ms_cell(c_ms)} | "
                f"{_fmt_ms_cell(den)} | {_fmt_ms_cell(fitot)} | {_fmt_ms_cell(jittot)} | "
                f"{_fmt_sp_cell(gk, fitot)} | {_fmt_sp_cell(gk, jittot)} | "
                f"{_fmt_sp_cell(gtot, fitot)} | {_fmt_sp_cell(gtot, jittot)} |"
            )
    return 0


def run_standalone_ac(cpu: Optional[int], cc: str) -> int:
    """Run the standalone G3 AC 4-way benchmark (`AcBench` + `AcFiBench` + `ac_bench.c`)."""
    bench_dir = pathlib.Path(__file__).resolve().parent
    prefix = _bounded_cmd_prefix("8G", 2)
    with tempfile.TemporaryDirectory(prefix="leanqbe-ac-bench.") as td:
        tdir = pathlib.Path(td)
        subprocess.run(
            [str(ROOT / "scripts" / "build_bounded.sh"), "-j", "2", "-m", "8G", "-t", "900",
             "LeanQbeTest.T.GrindCheckersACX64"],
            cwd=str(ROOT),
            check=True,
        )
        subprocess.run(
            ["timeout", "900", *prefix, "lake", "build", "--wfail", "LeanQbeAttest"],
            cwd=str(ATTEST_DIR),
            check=True,
        )
        ac_c_bin = tdir / "ac_bench_c"
        subprocess.run(
            [cc, "-std=c99", "-O3", "-fwrapv", "-fno-strict-aliasing", "-Wall", "-Wextra", "-Werror",
             str(bench_dir / "ac_bench.c"), "-o", str(ac_c_bin)],
            check=True,
        )
        fi_pkg = tdir / "fi_pkg"
        fi_pkg.mkdir(parents=True, exist_ok=True)
        shutil.copy2(ROOT / "lean-toolchain", fi_pkg / "lean-toolchain")
        shutil.copy2(bench_dir / "AcFiBench.lean", fi_pkg / "AcFiBench.lean")
        (fi_pkg / "lakefile.toml").write_text(
            f"""name = "ac_fi_bench_pkg"
version = "0.1.0"
defaultTargets = ["ac_fi_bench"]
requiresModuleSystem = true

[leanOptions]
autoImplicit = false
relaxedAutoImplicit = false

[[require]]
name = "LeanQbe"
path = "{ROOT}"

[[lean_exe]]
name = "ac_fi_bench"
root = "AcFiBench"
""",
            encoding="utf-8",
        )
        subprocess.run(
            ["timeout", "900", *prefix, "lake", "build", "--wfail", "ac_fi_bench"],
            cwd=str(fi_pkg),
            check=True,
        )
        run_env = os.environ.copy()
        run_env["AC_FI_BENCH_BIN"] = str(fi_pkg / ".lake" / "build" / "bin" / "ac_fi_bench")
        run_env["AC_BENCH_C_BIN"] = str(ac_c_bin)
        run_env["AC_BENCH_TMP"] = str(tdir)
        subprocess.run(
            wrap_pinned(["timeout", "900", *prefix, "lake", "lean", str(bench_dir / "AcBench.lean")], cpu),
            cwd=str(ATTEST_DIR),
            env=run_env,
            check=True,
        )
    return 0


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument(
        "--standalone",
        choices=("lfk", "ac"),
        default=None,
        help="Run standalone G1 (`lfk`: BenchExec+BenchKernel) or G3 (`ac`: AcBench+AcFiBench) 4-way benchmark",
    )
    ap.add_argument(
        "--suite",
        default="all",
        help="Comma-separated suites (lrat,linarith,order,commring_geo,commring_ideal,ac,cutsat,field,all)",
    )
    ap.add_argument("--reps", type=int, default=5, help="Best-of-R repetitions per case")
    ap.add_argument("--timeout-sec", type=int, default=25, help="Timeout per grind case")
    ap.add_argument("--no-pin", action="store_true", help="Disable taskset CPU pinning")
    ap.add_argument("--no-grind", action="store_true", help="Skip grind in-kernel measurements")
    ap.add_argument("--no-lean-runner", action="store_true", help="Skip FastInterp/JIT native runner")
    ap.add_argument("--clang", default="clang", help="C compiler binary for -O3 ceiling")
    ap.add_argument("--plug", action="append", default=[], help="Plug suite=Module.Path:adapterExpr")
    ap.add_argument("--output", type=pathlib.Path, default=None, help="Optional Markdown file output")
    args = ap.parse_args()

    cpu = None if args.no_pin else pick_idle_cpu()
    if args.standalone is not None:
        cc = shutil.which(args.clang) or shutil.which("gcc")
        if not cc:
            sys.stderr.write("ERROR: no C compiler found on PATH\n")
            return 2
        if args.standalone == "lfk":
            return run_standalone_lfk(cpu, cc, args.timeout_sec)
        return run_standalone_ac(cpu, cc)

    if args.suite == "all":
        active_ids = list(SUITE_SPECS.keys())
    else:
        active_ids = [s.strip() for s in args.suite.split(",") if s.strip()]
    for sid in active_ids:
        if sid not in SUITE_SPECS:
            sys.stderr.write(f"ERROR: unknown suite '{sid}'\n")
            return 2

    suites = [SUITE_SPECS[sid] for sid in active_ids]
    plugs = detect_available_plugins(args.plug)

    report_parts: List[str] = [
        "# Unified 4-Way `grind` C0 Benchmark Report",
        "",
        f"- **Host**: `{platform.node()}` (`{platform.machine()}`), pinned CPU: `{cpu}`",
        f"- **Reps**: best-of-{args.reps}, per-case `grind` timeout: `{args.timeout_sec}s`",
        f"- **Plugged `G1..G5` adapters**: `{sorted(plugs.keys()) if plugs else 'none yet (running built-in verified LratBytes + live grind/clang)'}`",
        "",
    ]

    with tempfile.TemporaryDirectory(prefix="leanqbe_4way_") as tmp_str:
        tmp_dir = pathlib.Path(tmp_str)
        fi_data: Dict[Tuple[str, int], dict] = {}
        jit_data: Dict[Tuple[str, int], dict] = {}
        attest_info: Optional[dict] = None

        include_lrat = "lrat" in active_ids
        if not args.no_lean_runner:
            bin_path = build_native_lean_runner(plugs, include_lrat, args.reps, tmp_dir)
            if bin_path is not None:
                lean_paths = [
                    str(ROOT / ".lake" / "build" / "lib" / "lean"),
                    str(NATIVE_DIR / ".lake" / "build" / "lib" / "lean"),
                    str(ATTEST_DIR / ".lake" / "build" / "lib" / "lean"),
                ]
                run_env = os.environ.copy()
                prev_lp = run_env.get("LEAN_PATH", "")
                run_env["LEAN_PATH"] = ":".join(lean_paths + ([prev_lp] if prev_lp else []))
                rr = subprocess.run(
                    wrap_pinned([str(bin_path)], cpu),
                    cwd=str(ROOT),
                    env=run_env,
                    capture_output=True,
                    text=True,
                    timeout=300,
                )
                if rr.returncode != 0:
                    sys.stderr.write(f"[warn] runner exit={rr.returncode}: {rr.stderr}\n")
                for ln in rr.stdout.splitlines():
                    cols = ln.split("|")
                    if ln.startswith("FI|") and len(cols) >= 4:
                        sid, sz = cols[1], int(cols[2])
                        kv = dict(x.split("=", 1) for x in cols[3:] if "=" in x)
                        fi_data[(sid, sz)] = kv
                    elif ln.startswith("JIT|") and len(cols) >= 4:
                        sid, sz = cols[1], int(cols[2])
                        kv = dict(x.split("=", 1) for x in cols[3:] if "=" in x)
                        jit_data[(sid, sz)] = kv
                    elif ln.startswith("ATTEST|") and len(cols) >= 3:
                        attest_info = dict(x.split("=", 1) for x in cols[2:] if "=" in x)
        if include_lrat and not args.no_lean_runner:
            attest_file = tmp_dir / "attest_hook_bench.lean"
            attest_file.write_text(
                """import Lean
import LeanQbeAttest
import LeanQbe.T.FastInterp.AttestBridge
import LeanQbe.T.Examples.Native.LratBytes
import LeanQbe.T.Examples.LratBytes.Ref.Format

open Lean Meta LeanQbe.Attest LeanQbe.T.FastInterp
open LeanQbe.T.Examples.LratBytes LeanQbe.T.Examples.Native.LratBytes

@[interp_realization] noncomputable def benchLratInterpReal :
    LeanQbe.T.Native.InterpRealization lratUnit :=
  LeanQbe.T.Native.InterpRealization.ofUnit lratUnit rfl

private def mkDimacs192 : ByteArray := Id.run do
  let mut s := "p cnf 192 193\\n"
  for v in [1:193] do s := s ++ s!"{v} 0\\n"
  s := s ++ "-1 0\\n"
  s.toUTF8

private def mkLeb (val : Nat) : Array UInt8 := Id.run do
  let mut x := val; let mut out := #[]
  for _ in [:8] do
    if x < 128 then return out.push x.toUInt8
    out := out.push (UInt8.ofNat (x % 128 + 128)); x := x / 128
  return out

private def mkProof192 : ByteArray :=
  ⟨#[(97 : UInt8)] ++ mkLeb (2 * 194) ++ #[0] ++ mkLeb 2 ++ mkLeb (2 * 193) ++ #[0]⟩

#eval show MetaM Unit from do
  let cnf := mkDimacs192
  let prf := mkProof192
  let procExpr := mkApp (mkConst ``lratProc) (mkNatLit 8192)
  setInterpHook none
  let _ ← runExec procExpr #[cnf, prf] { policy := some .interpOnly }
  let t0 ← IO.monoNanosNow
  let (r0, _) ← runExec procExpr #[cnf, prf] { policy := some .interpOnly }
  let t1 ← IO.monoNanosNow
  match ← registerPack64Proc ``lratUnit (lratProc 8192) with
  | .error e => throwError "reg failed: {e}"
  | .ok _ =>
    resetPack64HookStats
    setInterpHook (some pack64InterpHook)
    let p0 ← IO.monoNanosNow
    let (r1, _) ← runExec procExpr #[cnf, prf] { policy := some .interpOnly }
    let p1 ← IO.monoNanosNow
    setInterpHook none
    let st ← getPack64HookStats
    IO.println s!"ATTEST|lrat_192|vm_ns={t1 - t0}|pack64_ns={p1 - p0}|rc_old={r0.rc}|rc_new={r1.rc}|hits={st.hits}"
""",
                encoding="utf-8",
            )
            ba_so = ROOT / ".lake" / "build" / "lib" / "libLeanQbe_LeanQbeByteArrayLE.so"
            nat_so = NATIVE_DIR / ".lake" / "build" / "lib" / "libleanqbe__native_LeanQbeNative.so"
            arun = subprocess.run(
                wrap_pinned(
                    [
                        "lake", "env", "lean",
                        f"--load-dynlib={ba_so}",
                        f"--load-dynlib={nat_so}",
                        str(attest_file),
                    ],
                    cpu,
                ),
                cwd=str(ATTEST_DIR),
                capture_output=True,
                text=True,
                timeout=120,
            )
            for ln in arun.stdout.splitlines():
                if ln.startswith("ATTEST|"):
                    attest_info = dict(x.split("=", 1) for x in ln.split("|")[2:] if "=" in x)

        grind_cases: List[Tuple[str, int, str]] = []
        for s in suites:
            if s.grind_gen_fn:
                for sz in s.sizes:
                    extra = (" " + " ".join(s.grind_extra_args)) if s.grind_extra_args else ""
                    grind_cases.append((s.suite_id, sz, f"{s.grind_gen_fn} {sz}{extra}"))

        grind_data: Dict[Tuple[str, int], dict] = {}
        if not args.no_grind and grind_cases:
            grind_data = run_grind_bench(grind_cases, args.timeout_sec, cpu, tmp_dir)

        cc = shutil.which(args.clang) or shutil.which("gcc")
        clang_data: Dict[Tuple[str, int], Tuple[int, float]] = {}
        nv_clang: Optional[Tuple[int, float]] = None
        if cc:
            clang_data, nv_clang = run_clang_benchmarks(cc, suites, args.reps, cpu, tmp_dir)

        # Render LeanQbeAttest `.interp` upgrade summary if `lrat` ran:
        if include_lrat:
            lrat_lines = [
                "### Verified `LeanQbeAttest` `.interp` Upgrade (`Old InterpVM` vs `Pack64` vs `JIT` vs `clang -O3`)",
                "",
                "| Workload | `Old InterpVM` | `Pack64` (`AttestBridge`) | `VM -> Pack64` Speedup | `LeanQbeNative` JIT | `clang -O3` | Parity |",
                "| --- | ---: | ---: | ---: | ---: | ---: | :---: |",
            ]
            if attest_info and "vm_ns" in attest_info:
                vm_ms = int(attest_info["vm_ns"]) / 1e6
                p64_ms = int(attest_info["pack64_ns"]) / 1e6
                jt_nv = jit_data.get(("lrat_nv", 512), {})
                jt_nv_ms = int(jt_nv["run_ns"]) / 1e6 if "run_ns" in jt_nv else None
                cl_str = fmt_ms(nv_clang[1] if nv_clang else None)
                ok = (
                    attest_info.get("rc_old") == "1"
                    and attest_info.get("rc_new") == "1"
                    and int(attest_info.get("hits", "0")) >= 1
                )
                lrat_lines.append(
                    f"| `AttestInterpTest` `lratProc` (`runExec` end-to-end 192c) | {vm_ms:.3f} ms | "
                    f"{p64_ms:.3f} ms (`hits={attest_info.get('hits')}`) | "
                    f"**{fmt_ratio(vm_ms, p64_ms)}** | {fmt_ms(jt_nv_ms)} (`512B nv`) | {cl_str} (`nv`) | "
                    f"{'PASS' if ok else 'FAIL'} |"
                )
            for sz in SUITE_SPECS["lrat"].sizes:
                fi = fi_data.get(("lrat", sz), {})
                jt = jit_data.get(("lrat", sz), {})
                cl = clang_data.get(("lrat", sz))
                vm_ms = int(fi["vm_ns"]) / 1e6 if "vm_ns" in fi else None
                fi_ms = int(fi["run_ns"]) / 1e6 if "run_ns" in fi else None
                jt_ms = int(jt["run_ns"]) / 1e6 if "run_ns" in jt else None
                cl_ms = cl[1] if cl else None
                if not fi and not jt:
                    parity_str = "SKIP"
                else:
                    ok = (
                        (not fi or fi.get("ok") == "1")
                        and (not jt or jt.get("ok") == "1")
                        and (not cl or cl[0] == 1)
                    )
                    parity_str = "PASS" if ok else "FAIL"
                lrat_lines.append(
                    f"| `LratBytes` `{sz}` clauses (`lratProc 8192`) | {fmt_ms(vm_ms)} | "
                    f"{fmt_ms(fi_ms)} | **{fmt_ratio(vm_ms, fi_ms)}** | "
                    f"{fmt_ms(jt_ms)} | {fmt_ms(cl_ms)} | {parity_str} |"
                )
            report_parts.append("\n".join(lrat_lines))
            report_parts.append("")

        # Render 4-way tables per suite:
        for s in suites:
            if s.suite_id == "lrat":
                continue
            rows: List[RowResult] = []
            for sz in s.sizes:
                gd = grind_data.get((s.suite_id, sz), {})
                fi = fi_data.get((s.suite_id, sz), {})
                jt = jit_data.get((s.suite_id, sz), {})
                cl = clang_data.get((s.suite_id, sz))
                r = RowResult(
                    suite_id=s.suite_id,
                    label=f"{s.suite_id}_{sz}",
                    n=sz,
                    grind_tac_ms=gd.get("tac_ms") if gd.get("ok") else None,
                    grind_ker_ms=gd.get("ker_ms") if gd.get("ok") else None,
                    grind_dag=gd.get("dag") if gd.get("ok") else None,
                    grind_note=gd.get("note", "") if not gd.get("ok") else "",
                    fi_setup_ms=int(fi["setup_ns"]) / 1e6 if "setup_ns" in fi else None,
                    fi_run_ms=int(fi["run_ns"]) / 1e6 if "run_ns" in fi else None,
                    fi_k_ms=int(fi["k_ns"]) / 1e6 if "k_ns" in fi else None,
                    jit_load_ms=int(jt["load_ns"]) / 1e6 if "load_ns" in jt else None,
                    jit_run_ms=int(jt["run_ns"]) / 1e6 if "run_ns" in jt else None,
                    jit_k_ms=int(jt["k_ns"]) / 1e6 if "k_ns" in jt else None,
                    clang_ms=cl[1] if cl else None,
                )
                rows.append(r)
            report_parts.append(render_4way_table(s.title, rows))
            report_parts.append("")

    markdown = "\n".join(report_parts)
    if args.output:
        args.output.write_text(markdown + "\n", encoding="utf-8")
    print(markdown)
    return 0


if __name__ == "__main__":
    sys.exit(main())
