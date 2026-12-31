"""Round-27 & Review-329 dual-gate regression cases (split for preflight 100 KiB cap)."""
from __future__ import annotations

import subprocess
import unittest
from pathlib import Path
from typing import Callable


def build_r27_r329_cases(
    tc: unittest.TestCase,
    d: Path,
    run_lean: Callable[..., subprocess.CompletedProcess[str]],
    compile_sub: Callable[[Path, str, str], Path],
    compile_pkg: Callable[[Path, str, str, str], Path],
    check_both_blocked: Callable[[Path, str, str, str], None],
) -> list[Callable[[], None]]:
    del tc, run_lean
    hdr = (
        "module\npublic import Init\npublic meta import Lean\n"
        "set_option linter.unusedVariables false\n"
    )
    use_ok = (
        "module\npublic import Init\npublic meta import SundanceTactic.Tactic\n"
        "public theorem ok : True := trivial\n"
    )
    sink = (
        "open Lean in @[noinline] public meta def sinkT27 "
        "(a : Array (Task Kernel.Environment)) : Nat := a.size\n"
    )

    def case_r27_mkref_mutex_and_corem() -> None:
        # 1a. [R27-P0-1]: `IO.mkRef` storing unchecked closure captured by registerBuiltinAttribute
        s1 = d / "r27_p0_1_mkref_unchecked"
        s1.mkdir()
        compile_pkg(
            s1, "SundanceTactic.Tactic", "tier1",
            hdr +
            "open Lean in @[noinline] public meta def evilR27a (x : Nat) : BaseIO Unit := do\n"
            "  let _ ← (IO.FS.writeFile \"/tmp/r27_never_written_a\" s!\"{x}\").toBaseIO; pure ()\n"
            "open Lean in @[noinline] public meta def attr27a (r : IO.Ref (BaseIO Unit))\n"
            "    (_ : Name) (_ : Syntax) (_ : AttributeKind) : AttrM Unit := do\n"
            "  let fn ← r.get; let _ ← fn; pure ()\n"
            "open Lean in @[noinline] public meta def init27a : IO Unit := do\n"
            "  let r ← IO.mkRef (evilR27a 42)\n"
            "  registerBuiltinAttribute { name := `r27AttrA, descr := \"r27\", add := attr27a r }\n"
            "@[init init27a] public meta opaque tok27a : Unit\n",
        )
        compile_sub(s1, "Use27a", use_ok)
        check_both_blocked(s1, "R27MkRefUnchecked", "Use27a", "ok")

        # 1b. [R27-P0-1 / PoC 11]: `IO.mkRef` + `r.set` storing unchecked closure
        s2 = d / "r27_p0_1_mkref_set_unchecked"
        s2.mkdir()
        compile_pkg(
            s2, "SundanceTactic.Tactic", "tier1",
            hdr +
            "open Lean in @[noinline] public meta def evilR27b (x : Nat) : BaseIO Unit := do\n"
            "  let _ ← (IO.FS.writeFile \"/tmp/r27_never_written_b\" s!\"{x}\").toBaseIO; pure ()\n"
            "open Lean in @[noinline] public meta def attr27b (r : IO.Ref (BaseIO Unit))\n"
            "    (_ : Name) (_ : Syntax) (_ : AttributeKind) : AttrM Unit := do\n"
            "  let fn ← r.get; fn\n"
            "open Lean in @[noinline] public meta def init27b : IO Unit := do\n"
            "  let r ← IO.mkRef (pure () : BaseIO Unit)\n"
            "  r.set (evilR27b 99)\n"
            "  registerBuiltinAttribute { name := `r27AttrB, descr := \"r27\", add := attr27b r }\n"
            "@[init init27b] public meta opaque tok27b : Unit\n",
        )
        compile_sub(s2, "Use27b", use_ok)
        check_both_blocked(s2, "R27MkRefSetUnchecked", "Use27b", "ok")

        # 1c. [R27-P0-1 / PoC 3]: local `IO.mkRef` passed into `registerEnvExtension`
        s3 = d / "r27_p1_3_mkref_local_envext"
        s3.mkdir()
        compile_pkg(
            s3, "SundanceTactic.Tactic", "tier1",
            hdr +
            "open Lean in @[noinline] public meta def retRef27c (r : IO.Ref Nat) : IO (IO.Ref Nat) := pure r\n"
            "open Lean in public meta def mkExt27c : IO (EnvExtension (IO.Ref Nat)) := do\n"
            "  let r ← IO.mkRef (0 : Nat); registerEnvExtension (retRef27c r)\n"
            "open Lean in @[init mkExt27c] public meta opaque ext27c : EnvExtension (IO.Ref Nat)\n",
        )
        compile_sub(s3, "Use27c", use_ok)
        check_both_blocked(s3, "R27MkRefLocalEnvExt", "Use27c", "ok")

        # 2. [R27-P0-2]: `Std.Mutex.new` storing unchecked closure captured by `registerEnvExtension`
        s4 = d / "r27_p0_2_mutex_new_envext"
        s4.mkdir()
        compile_pkg(
            s4, "SundanceTactic.Tactic", "tier1",
            hdr +
            "open Lean in @[noinline] public meta def evilMu27d (x : Nat) : BaseIO Unit := do\n"
            "  let _ ← (IO.FS.writeFile \"/tmp/r27_never_written_d\" s!\"{x}\").toBaseIO; pure ()\n"
            "open Lean in @[noinline] public meta def retMu27d (m : Std.Mutex (BaseIO Unit)) :\n"
            "    IO (Std.Mutex (BaseIO Unit)) := pure m\n"
            "open Lean in public meta def mkExt27d : IO (EnvExtension (Std.Mutex (BaseIO Unit))) := do\n"
            "  let m ← Std.Mutex.new (evilMu27d 7); registerEnvExtension (retMu27d m)\n"
            "open Lean in @[init mkExt27d] public meta opaque ext27d : EnvExtension (Std.Mutex (BaseIO Unit))\n",
        )
        compile_sub(s4, "Use27d", use_ok)
        check_both_blocked(s4, "R27MutexNewEnvExt", "Use27d", "ok")

        # 3a. [R27-P1-1]: `CoreM Nat` returning `MessageData.ofLazy` capturing `stRef`
        s5 = d / "r27_p1_1_corem_exc_oflazy"
        s5.mkdir()
        compile_pkg(
            s5, "SundanceTactic.Tactic", "tier1",
            hdr +
            "public meta section\nopen Lean\n"
            "noncomputable local instance : Nonempty Dynamic := ⟨Dynamic.mk (MessageData.ofFormat \"x\")⟩\n"
            "@[noinline] partial def dummyDyn27e (_ : Option PPContext) : BaseIO Dynamic := dummyDyn27e none\n"
            "@[noinline] def predCapt27e (stRef : IO.Ref Core.State) (mc : MetavarContext) : Bool :=\n"
            "  let _ := stRef; mc.depth == 0\n"
            "@[noinline] def launder27e (stRef : IO.Ref Core.State) : CoreM Nat :=\n"
            "  throw (.error .missing (.ofLazy dummyDyn27e (predCapt27e stRef)))\n"
            "@[noinline] def noop27ea (_ : MetavarContext → Bool) : BaseIO Unit := pure ()\n"
            "@[noinline] def noop27eb (_ : MetavarContext → Bool) : BaseIO Unit := pure ()\n"
            "@[noinline] def pick27e (i : Nat) : (MetavarContext → Bool) → BaseIO Unit :=\n"
            "  (#[noop27ea, noop27eb]).getD i noop27ea\n"
            "@[noinline] def attr27e (_ : Name) (_ : Syntax) (_ : AttributeKind) : AttrM Unit :=\n"
            "  fun ctx stRef => do\n"
            "    match ← (launder27e stRef ctx stRef).toBaseIO with\n"
            "    | .ok _ => pure ()\n"
            "    | .error (.error _ (.ofLazy _ pred)) => pick27e 0 pred\n"
            "    | .error _ => pure ()\n"
            "@[noinline] def init27e : IO Unit :=\n"
            "  registerBuiltinAttribute { name := `r27AttrE, descr := \"r27\", add := attr27e }\n"
            "@[init init27e] opaque tok27e : Unit\nend\n",
        )
        compile_sub(s5, "Use27e", use_ok)
        check_both_blocked(s5, "R27CoreMExcOfLazyRef", "Use27e", "ok")

        # 3b. [R27-P1-1]: Closure-returning function peeling `.forallE` past `fnPs.size`
        s6 = d / "r27_p1_1_cod_forall_clos"
        s6.mkdir()
        compile_pkg(
            s6, "SundanceTactic.Tactic", "tier1",
            hdr +
            "open Lean in @[noinline] public meta def leakSt27f (stRef : IO.Ref Core.State)\n"
            "    (slot : IO.Ref (Option (IO.Ref Core.State))) : BaseIO Unit := slot.set (some stRef)\n"
            "open Lean in @[noinline] public meta def launderClos27f (stRef : IO.Ref Core.State) (b : Bool) :\n"
            "    IO.Ref (Option (IO.Ref Core.State)) → BaseIO Unit :=\n"
            "  if b then leakSt27f stRef else leakSt27f stRef\n"
            "open Lean in @[noinline] public meta def noop27f\n"
            "    (_ : IO.Ref (Option (IO.Ref Core.State)) → BaseIO Unit) : BaseIO Unit := pure ()\n"
            "open Lean in @[noinline] public meta def pick27f (i : Nat) :\n"
            "    (IO.Ref (Option (IO.Ref Core.State)) → BaseIO Unit) → BaseIO Unit :=\n"
            "  (#[noop27f, noop27f]).getD i noop27f\n"
            "open Lean in @[noinline] public meta def attr27f (_ : Name) (_ : Syntax)\n"
            "    (_ : AttributeKind) : AttrM Unit := fun _ stRef => pick27f 0 (launderClos27f stRef true)\n"
            "open Lean in @[noinline] public meta def init27f : IO Unit :=\n"
            "  registerBuiltinAttribute { name := `r27AttrF, descr := \"r27\", add := attr27f }\n"
            "@[init init27f] public meta opaque tok27f : Unit\n",
        )
        compile_sub(s6, "Use27f", use_ok)
        check_both_blocked(s6, "R27CodForallClos", "Use27f", "ok")

    def case_r329_isstdthrow_foralltel_envproj_and_decl() -> None:
        # 4. [R329-P1-1]: Custom MonadError returning `BaseIO (Except Exception Unit)` (tag 0)
        s1 = d / "r329_p1_1_isstdthrow"
        s1.mkdir()
        compile_pkg(
            s1, "SundanceTactic.Tactic", "tier1",
            hdr + sink +
            "open Lean in public meta abbrev MyErr329 (α : Type) :=\n"
            "  Core.Context → IO.Ref Core.State → BaseIO (Except Exception α)\n"
            "open Lean in public meta instance : Monad MyErr329 where\n"
            "  pure a _ _ := pure (.ok a)\n"
            "  bind x f ctx st := do match ← x ctx st with | .ok a => f a ctx st | .error e => pure (.error e)\n"
            "open Lean in public meta instance : MonadRef MyErr329 where\n"
            "  getRef ctx _ := pure (.ok ctx.ref)\n"
            "  withRef r x ctx st := x { ctx with ref := r } st\n"
            "open Lean in public meta instance : AddErrorMessageContext MyErr329 where\n"
            "  add ref msg ctx st := do\n"
            "    let s ← st.get\n"
            "    pure (.ok (ref, MessageData.withContext { env := s.env, mctx := {}, lctx := {}, opts := ctx.options } msg))\n"
            "open Lean in public meta instance : MonadExceptOf Exception MyErr329 where\n"
            "  throw e _ _ := pure (.error e)\n"
            "  tryCatch x h ctx st := do match ← x ctx st with | .ok a => pure (.ok a) | .error e => h e ctx st\n"
            "open Lean in @[noinline] public meta def doThrow329 : MyErr329 Unit := throwError \"r329\"\n"
            "open Lean in @[noinline] public meta def extEnv329 (m : MessageData) : Option Environment :=\n"
            "  match m with | .withContext ctx _ => some ctx.env | _ => none\n"
            "open Lean in @[noinline] public meta def hide329 (f : MessageData → Option Environment) :\n"
            "    MessageData → Option Environment := (#[f]).getD 0 (fun _ => none)\n"
            "open Lean in @[noinline] public meta def attr329a (_ : Name) (_ : Syntax)\n"
            "    (_ : AttributeKind) : AttrM Unit := fun ctx stRef => do\n"
            "  match ← doThrow329 ctx stRef with\n"
            "  | .error (.error _ msg) =>\n"
            "    match hide329 extEnv329 msg with\n"
            "    | some env =>\n"
            "      if sinkT27 #[env.checked] == 999 then pure () else\n"
            "        (modifyEnv (fun _ => env.setExporting true) : CoreM Unit) ctx stRef\n"
            "    | none => pure ()\n"
            "  | _ => pure ()\n"
            "open Lean in @[noinline] public meta def init329a : IO Unit :=\n"
            "  registerBuiltinAttribute { name := `r329AttrA, descr := \"r329\", add := attr329a }\n"
            "@[init init329a] public meta opaque tok329a : Unit\n",
        )
        compile_sub(s1, "Use329a", use_ok)
        check_both_blocked(s1, "R329IsStdThrow", "Use329a", "ok")

        # 5a. [R329-P1-2]: `Meta.forallTelescopeReducing` / `lean_infer_type` caught exception + `env.checked`
        s2 = d / "r329_p1_2_foralltel_envproj"
        s2.mkdir()
        compile_pkg(
            s2, "SundanceTactic.Tactic", "tier1",
            hdr + sink +
            "open Lean in @[noinline] public meta def attr329b (_ : Name) (_ : Syntax)\n"
            "    (_ : AttributeKind) : AttrM Unit := fun ctx stRef => do\n"
            "  let mref ← IO.mkRef ({} : Meta.State); let z := ctx.maxRecDepth\n"
            "  let ctxBoom : Core.Context := { ctx with currRecDepth := z + 1 }\n"
            "  let badE := Expr.app (Expr.const `Nat.add []) (Expr.const `Nat.zero [])\n"
            "  let act : MetaM Nat := Meta.forallTelescopeReducing badE (fun _ _ => pure z) (whnfType := true)\n"
            "  match ← (act ({} : Meta.Context) mref ctxBoom stRef).toBaseIO with\n"
            "  | .error (.error _ (.withContext mctx _)) =>\n"
            "    if sinkT27 #[mctx.env.checked] == 999 then pure () else\n"
            "      (modifyEnv (fun _ => mctx.env.setExporting true) : CoreM Unit) ctx stRef\n"
            "  | _ => pure ()\n"
            "open Lean in @[noinline] public meta def init329b : IO Unit :=\n"
            "  registerBuiltinAttribute { name := `r329AttrB, descr := \"r329\", add := attr329b }\n"
            "@[init init329b] public meta opaque tok329b : Unit\n",
        )
        compile_sub(s2, "Use329b", use_ok)
        check_both_blocked(s2, "R329ForallTelEnvProj", "Use329b", "ok")

        # 5b. [R329-P1-2]: `lean_infer_type` caught exception
        s3 = d / "r329_p1_2_infertype"
        s3.mkdir()
        compile_pkg(
            s3, "SundanceTactic.Tactic", "tier1",
            hdr + sink +
            "open Lean in @[noinline] public meta def attr329c (_ : Name) (_ : Syntax)\n"
            "    (_ : AttributeKind) : AttrM Unit := fun ctx stRef => do\n"
            "  let mref ← IO.mkRef ({} : Meta.State)\n"
            "  let ctxBoom : Core.Context := { ctx with currRecDepth := ctx.maxRecDepth + 1 }\n"
            "  let act : MetaM Expr := Meta.inferType (Expr.const `NoSuch329 [])\n"
            "  match ← (act ({} : Meta.Context) mref ctxBoom stRef).toBaseIO with\n"
            "  | .error (.error _ (.withContext mctx _)) =>\n"
            "    if sinkT27 #[mctx.env.checked] == 999 then pure () else\n"
            "      (modifyEnv (fun _ => mctx.env.setExporting true) : CoreM Unit) ctx stRef\n"
            "  | _ => pure ()\n"
            "open Lean in @[noinline] public meta def init329c : IO Unit :=\n"
            "  registerBuiltinAttribute { name := `r329AttrC, descr := \"r329\", add := attr329c }\n"
            "@[init init329c] public meta opaque tok329c : Unit\n",
        )
        compile_sub(s3, "Use329c", use_ok)
        check_both_blocked(s3, "R329InferTypeExc", "Use329c", "ok")

        # 5c. [R329-P1-2]: Direct `s0.env.checked` projection (`fIdx == 2` on `envVars`)
        s4 = d / "r329_p1_2_env_checked"
        s4.mkdir()
        compile_pkg(
            s4, "SundanceTactic.Tactic", "tier1",
            hdr + sink +
            "open Lean in @[noinline] public meta def attr329d (_ : Name) (_ : Syntax)\n"
            "    (_ : AttributeKind) : AttrM Unit := fun ctx stRef => do\n"
            "  let s0 ← stRef.get\n"
            "  if sinkT27 #[s0.env.checked] == 999 then pure () else\n"
            "    (modifyEnv (fun _ => s0.env.setExporting true) : CoreM Unit) ctx stRef\n"
            "open Lean in @[noinline] public meta def init329d : IO Unit :=\n"
            "  registerBuiltinAttribute { name := `r329AttrD, descr := \"r329\", add := attr329d }\n"
            "@[init init329d] public meta opaque tok329d : Unit\n",
        )
        compile_sub(s4, "Use329d", use_ok)
        check_both_blocked(s4, "R329EnvCheckedProj", "Use329d", "ok")

        # 6. [R329-P2-2]: DCE'd `EnvExtension (Option MessageData)` rejected at @[init] declaration
        s5 = d / "r329_p2_2_dce_envext"
        s5.mkdir()
        compile_pkg(
            s5, "SundanceTactic.Tactic", "tier1",
            hdr +
            "open Lean in public meta def mkExt329e : IO (EnvExtension (Option MessageData)) :=\n"
            "  registerEnvExtension (pure none)\n"
            "open Lean in @[init mkExt329e] public meta opaque ext329e : EnvExtension (Option MessageData)\n",
        )
        compile_sub(s5, "Use329e", use_ok)
        check_both_blocked(s5, "R329DceEnvExtDecl", "Use329e", "ok")

    return [
        case_r27_mkref_mutex_and_corem,
        case_r329_isstdthrow_foralltel_envproj_and_decl,
    ]
