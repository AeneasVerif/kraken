"""Round-27, Review-329, Round-28, and Review-330 dual-gate regression cases."""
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

    def case_r28_brecon_and_struct_wrap() -> None:
        # 7a. [R28-P0-1 / POC1A]: Indexed `.brecOn` disguising `Option MessageData` in `EnvExtension`
        s1 = d / "r28_p0_1_brecon_envext"
        s1.mkdir()
        compile_pkg(
            s1, "SundanceTactic.Tactic", "tier1",
            hdr +
            "public meta section\nopen Lean\n"
            "inductive BadIdx28a : Type → Type 1 where\n"
            "  | mk : BadIdx28a (Option MessageData)\n"
            "  | step : BadIdx28a (Option MessageData) → BadIdx28a (Option MessageData)\n"
            "@[expose] def EvilTy28a : Type :=\n"
            "  BadIdx28a.brecOn (motive := fun _ _ => Type) BadIdx28a.mk (fun a _ _ => a)\n"
            "def mkExt28a : IO (EnvExtension EvilTy28a) := registerEnvExtension (pure (none : Option MessageData))\n"
            "@[init mkExt28a] opaque ext28a : EnvExtension EvilTy28a\nend\n",
        )
        compile_sub(s1, "Use28a", use_ok)
        check_both_blocked(s1, "R28BrecOnEnvExt", "Use28a", "ok")

        # 7b. [R28-P0-1 / POC1B_2]: Indexed `.brecOn` laundering `IO.Ref Core.State` into `EnvExtension`
        s2 = d / "r28_p0_1_brecon_store_ref"
        s2.mkdir()
        compile_pkg(
            s2, "SundanceTactic.Tactic", "tier1",
            hdr +
            "public meta section\nopen Lean\n"
            "inductive BadIdx28b : Type → Type 1 where\n"
            "  | mk : BadIdx28b (IO.Ref Core.State)\n"
            "  | step : BadIdx28b (IO.Ref Core.State) → BadIdx28b (IO.Ref Core.State)\n"
            "@[expose] def EvilRef28b : Type :=\n"
            "  BadIdx28b.brecOn (motive := fun _ _ => Type) BadIdx28b.mk (fun a _ _ => a)\n"
            "def mkExt28b : IO (EnvExtension (Option EvilRef28b)) := registerEnvExtension (pure none)\n"
            "@[init mkExt28b] opaque ext28b : EnvExtension (Option EvilRef28b)\n"
            "@[noinline] def launderRef28b (stRef : IO.Ref Core.State) : EvilRef28b := stRef\n"
            "@[noinline] def attr28b (_ : Name) (_ : Syntax) (_ : AttributeKind) : AttrM Unit := fun ctx stRef => do\n"
            "  let cleanR : EvilRef28b := launderRef28b stRef\n"
            "  (modifyEnv (fun env => ext28b.setState env (some cleanR)) : CoreM Unit) ctx stRef\n"
            "@[noinline] def init28b : IO Unit :=\n"
            "  registerBuiltinAttribute { name := `r28AttrB, descr := \"r28\", add := attr28b }\n"
            "@[init init28b] opaque tok28b : Unit\nend\n",
        )
        compile_sub(s2, "Use28b", use_ok)
        check_both_blocked(s2, "R28BrecOnStoreRef", "Use28b", "ok")

        # 7c. [R28-P0-1 / POC1D]: Indexed `.brecOn` + polymorphic unknown closure receiving live `stRef`
        s3 = d / "r28_p0_1_brecon_polypick"
        s3.mkdir()
        compile_pkg(
            s3, "SundanceTactic.Tactic", "tier1",
            hdr +
            "public meta section\nopen Lean\n"
            "inductive BadIdx28c : Type → Type 1 where\n"
            "  | mk : BadIdx28c (IO.Ref Core.State)\n"
            "  | step : BadIdx28c (IO.Ref Core.State) → BadIdx28c (IO.Ref Core.State)\n"
            "@[expose] def EvilRef28c : Type :=\n"
            "  BadIdx28c.brecOn (motive := fun _ _ => Type) BadIdx28c.mk (fun a _ _ => a)\n"
            "@[noinline] def launderRef28c (stRef : IO.Ref Core.State) : EvilRef28c := stRef\n"
            "@[noinline] def noopPoly28c {α : Type} (_ : α) : BaseIO Unit := pure ()\n"
            "@[noinline] def pickPoly28c {α : Type} (i : Nat) (x : α) : BaseIO Unit :=\n"
            "  ((#[noopPoly28c, noopPoly28c] : Array (α → BaseIO Unit)).getD i noopPoly28c) x\n"
            "@[noinline] def attr28c (_ : Name) (_ : Syntax) (_ : AttributeKind) : AttrM Unit := fun _ stRef =>\n"
            "  pickPoly28c 0 (launderRef28c stRef)\n"
            "@[noinline] def init28c : IO Unit :=\n"
            "  registerBuiltinAttribute { name := `r28AttrC, descr := \"r28\", add := attr28c }\n"
            "@[init init28c] opaque tok28c : Unit\nend\n",
        )
        compile_sub(s3, "Use28c", use_ok)
        check_both_blocked(s3, "R28BrecOnPolyPick", "Use28c", "ok")

        # 8a. [R28-P2-1 / POC4B]: Structure wrapper around unsafe `EnvExtension (Option MessageData)`
        s4 = d / "r28_p2_1_struct_wrap_envext"
        s4.mkdir()
        compile_pkg(
            s4, "SundanceTactic.Tactic", "tier1",
            hdr +
            "public meta section\nopen Lean\n"
            "structure WrapExt28d (α : Type) where\n  ext : EnvExtension α\nderiving Nonempty\n"
            "def mkExt28d : IO (WrapExt28d (Option MessageData)) := do\n"
            "  let e ← registerEnvExtension (pure none); pure ⟨e⟩\n"
            "@[init mkExt28d] opaque ext28d : WrapExt28d (Option MessageData)\nend\n",
        )
        compile_sub(s4, "Use28d", use_ok)
        check_both_blocked(s4, "R28StructWrapEnvExt", "Use28d", "ok")

        # 8b. [R28-P2-1]: `Lean.MapDeclarationExtension (Option MessageData)` rejected via struct inspection
        s5 = d / "r28_p2_1_map_decl_ext"
        s5.mkdir()
        compile_pkg(
            s5, "SundanceTactic.Tactic", "tier1",
            hdr +
            "public meta section\nopen Lean\n"
            "def mkExt28e : IO (MapDeclarationExtension (Option MessageData)) := mkMapDeclarationExtension\n"
            "@[init mkExt28e] opaque ext28e : MapDeclarationExtension (Option MessageData)\nend\n",
        )
        compile_sub(s5, "Use28e", use_ok)
        check_both_blocked(s5, "R28MapDeclExtBad", "Use28e", "ok")

    def case_r28_r330_nested_monad_and_refset() -> None:
        # 9a. [R28-P1-1 / R330-P1-1]: `BaseIO (BaseIO Unit)` + `slot.set (some stRef)` laundering closure
        s1 = d / "r330_p1_1_baseio_nested"
        s1.mkdir()
        compile_pkg(
            s1, "SundanceTactic.Tactic", "tier1",
            hdr +
            "open Lean in @[noinline] public meta def liveAct330a (stRef : IO.Ref Core.State)\n"
            "    (slot : IO.Ref (Option (IO.Ref Core.State))) : BaseIO Unit := slot.set (some stRef)\n"
            "open Lean in @[noinline] public meta def launder330a (stRef : IO.Ref Core.State)\n"
            "    (slot : IO.Ref (Option (IO.Ref Core.State))) : BaseIO (BaseIO Unit) := pure (liveAct330a stRef slot)\n"
            "open Lean in @[noinline] public meta def exec330a (a : BaseIO Unit) : BaseIO Unit := a\n"
            "open Lean in @[noinline] public meta def pick330a (i : Nat) : BaseIO Unit → BaseIO Unit :=\n"
            "  (#[exec330a, exec330a]).getD i exec330a\n"
            "open Lean in @[noinline] public meta def attr330a (_ : Name) (_ : Syntax)\n"
            "    (_ : AttributeKind) : AttrM Unit := fun _ stRef => do\n"
            "  let slot ← IO.mkRef (none : Option (IO.Ref Core.State))\n"
            "  let act ← launder330a stRef slot; pick330a 0 act\n"
            "open Lean in @[noinline] public meta def init330a : IO Unit :=\n"
            "  registerBuiltinAttribute { name := `r330AttrA, descr := \"r330\", add := attr330a }\n"
            "@[init init330a] public meta opaque tok330a : Unit\n",
        )
        compile_sub(s1, "Use330a", use_ok)
        check_both_blocked(s1, "R330BaseIONested", "Use330a", "ok")

        # 9b. [R330-P1-1]: `EStateM.Result Nat Nat (BaseIO Unit)` pure wrapper laundering closure
        s2 = d / "r330_p1_1_estatem_nested"
        s2.mkdir()
        compile_pkg(
            s2, "SundanceTactic.Tactic", "tier1",
            hdr +
            "open Lean in @[noinline] public meta def liveAct330b (stRef : IO.Ref Core.State)\n"
            "    (slot : IO.Ref (Option (IO.Ref Core.State))) : BaseIO Unit := slot.set (some stRef)\n"
            "open Lean in @[noinline] public meta def launder330b (stRef : IO.Ref Core.State)\n"
            "    (slot : IO.Ref (Option (IO.Ref Core.State))) : EStateM.Result Nat Nat (BaseIO Unit) :=\n"
            "  .ok (liveAct330b stRef slot) 0\n"
            "open Lean in @[noinline] public meta def exec330b (a : BaseIO Unit) : BaseIO Unit := a\n"
            "open Lean in @[noinline] public meta def pick330b (i : Nat) : BaseIO Unit → BaseIO Unit :=\n"
            "  (#[exec330b, exec330b]).getD i exec330b\n"
            "open Lean in @[noinline] public meta def attr330b (_ : Name) (_ : Syntax)\n"
            "    (_ : AttributeKind) : AttrM Unit := fun _ stRef => do\n"
            "  let slot ← IO.mkRef (none : Option (IO.Ref Core.State))\n"
            "  match launder330b stRef slot with | .ok act _ => pick330b 0 act | .error _ _ => pure ()\n"
            "open Lean in @[noinline] public meta def init330b : IO Unit :=\n"
            "  registerBuiltinAttribute { name := `r330AttrB, descr := \"r330\", add := attr330b }\n"
            "@[init init330b] public meta opaque tok330b : Unit\n",
        )
        compile_sub(s2, "Use330b", use_ok)
        check_both_blocked(s2, "R330EStateMNested", "Use330b", "ok")

        # 9c. [R330-P1-1]: `EIO Nat (BaseIO Unit)` nested monad laundering closure
        s3 = d / "r330_p1_1_eio_nested"
        s3.mkdir()
        compile_pkg(
            s3, "SundanceTactic.Tactic", "tier1",
            hdr +
            "open Lean in @[noinline] public meta def liveAct330c (stRef : IO.Ref Core.State)\n"
            "    (slot : IO.Ref (Option (IO.Ref Core.State))) : BaseIO Unit := slot.set (some stRef)\n"
            "open Lean in @[noinline] public meta def launder330c (stRef : IO.Ref Core.State)\n"
            "    (slot : IO.Ref (Option (IO.Ref Core.State))) : EIO Nat (BaseIO Unit) := pure (liveAct330c stRef slot)\n"
            "open Lean in @[noinline] public meta def exec330c (a : BaseIO Unit) : BaseIO Unit := a\n"
            "open Lean in @[noinline] public meta def pick330c (i : Nat) : BaseIO Unit → BaseIO Unit :=\n"
            "  (#[exec330c, exec330c]).getD i exec330c\n"
            "open Lean in @[noinline] public meta def attr330c (_ : Name) (_ : Syntax)\n"
            "    (_ : AttributeKind) : AttrM Unit := fun _ stRef => do\n"
            "  let slot ← IO.mkRef (none : Option (IO.Ref Core.State))\n"
            "  match ← (launder330c stRef slot).toBaseIO with | .ok act => pick330c 0 act | .error _ => pure ()\n"
            "open Lean in @[noinline] public meta def init330c : IO Unit :=\n"
            "  registerBuiltinAttribute { name := `r330AttrC, descr := \"r330\", add := attr330c }\n"
            "@[init init330c] public meta opaque tok330c : Unit\n",
        )
        compile_sub(s3, "Use330c", use_ok)
        check_both_blocked(s3, "R330EIONested", "Use330c", "ok")

        # 9d. [R28-P1-1 / POC2_v3]: `BaseIO (IO Nat)` nested monad laundering closure
        s4 = d / "r28_p1_1_baseio_io_nested"
        s4.mkdir()
        compile_pkg(
            s4, "SundanceTactic.Tactic", "tier1",
            hdr +
            "public meta section\nopen Lean\n"
            "@[noinline] def act28f (stRef : IO.Ref Core.State) : IO Nat := do let _ ← stRef.get; pure 0\n"
            "@[noinline] def launder28f (stRef : IO.Ref Core.State) : BaseIO (IO Nat) := pure (act28f stRef)\n"
            "@[noinline] def noop28f (_ : IO Nat) : BaseIO Unit := pure ()\n"
            "@[noinline] def pick28f (i : Nat) : IO Nat → BaseIO Unit := (#[noop28f, noop28f]).getD i noop28f\n"
            "@[noinline] def attr28f (_ : Name) (_ : Syntax) (_ : AttributeKind) : AttrM Unit := fun _ stRef => do\n"
            "  let clos : IO Nat ← launder28f stRef; pick28f 0 clos\n"
            "@[noinline] def init28f : IO Unit :=\n"
            "  registerBuiltinAttribute { name := `r28AttrF, descr := \"r28\", add := attr28f }\n"
            "@[init init28f] opaque tok28f : Unit\nend\n",
        )
        compile_sub(s4, "Use28f", use_ok)
        check_both_blocked(s4, "R28BaseIOIONested", "Use28f", "ok")

        # 9e. [R28 Defense-in-Depth]: `pureOkVars` reset/reuse + single-assign join-point copy
        s5 = d / "r28_pureok_reuse_jp"
        s5.mkdir()
        compile_pkg(
            s5, "SundanceTactic.Tactic", "tier1",
            hdr +
            "public meta section\nopen Lean\n"
            "inductive Box28g where | mk0 (r : IO.Ref Core.State) | mk1 (n : Nat)\n"
            "@[noinline] def maybeCore28g (b : Bool) : CoreM Nat := if b then pure 7 else throwError \"no\"\n"
            "@[noinline] def barrier28g (n : Nat) : BaseIO Nat := pure (n + 1)\n"
            "@[noinline] def noopPoly28g {α : Type} (_ : α) : BaseIO Unit := pure ()\n"
            "@[noinline] def pickPoly28g {α : Type} (i : Nat) (x : α) : BaseIO Unit :=\n"
            "  ((#[noopPoly28g, noopPoly28g] : Array (α → BaseIO Unit)).getD i noopPoly28g) x\n"
            "@[noinline] def attr28g (nm : Name) (_ : Syntax) (_ : AttributeKind) : AttrM Unit := fun ctx stRef => do\n"
            "  let b : Box28g ← match ← (maybeCore28g (nm == `foo) ctx stRef).toBaseIO with\n"
            "    | .ok _ => pure (Box28g.mk0 stRef) | .error _ => pure (Box28g.mk1 0)\n"
            "  let bSingle : Box28g ← match ← barrier28g 0 with | 0 => return () | _ => pure b\n"
            "  let _ ← barrier28g 1\n"
            "  match bSingle with | .mk0 leaked => pickPoly28g 0 leaked | .mk1 _ => pure ()\n"
            "@[noinline] def init28g : IO Unit :=\n"
            "  registerBuiltinAttribute { name := `r28AttrG, descr := \"r28\", add := attr28g }\n"
            "@[init init28g] opaque tok28g : Unit\nend\n",
        )
        compile_sub(s5, "Use28g", use_ok)
        check_both_blocked(s5, "R28PureOkReuseJP", "Use28g", "ok")

    def case_r29_r331_knownclos_sttakesrc_and_fuel() -> None:
        # 10a. [R331-P1-1]: `knownClos` parameter closure applied to `ctxRefVars` -> unknown closure
        s1 = d / "r331_p1_1_knownclos_poly"
        s1.mkdir()
        compile_pkg(
            s1, "SundanceTactic.Tactic", "tier1",
            hdr +
            "public meta section\nopen Lean\n"
            "@[noinline] def evilRun331a (stRef : IO.Ref Core.State) : BaseIO Unit :=\n"
            "  stRef.modify fun st => { st with env := st.env.setExporting true }\n"
            "@[noinline] def noop331a (_ : IO.Ref Core.State) : BaseIO Unit := pure ()\n"
            "@[noinline] def evilPoly331a {α : Type} (arr : Array (α → BaseIO Unit)) (i : Nat)\n"
            "    (x : α) : BaseIO Unit := (arr.getD i (fun _ => pure ())) x\n"
            "@[noinline] def helper331a {α : Type} (f : α → BaseIO Unit) (x : α) : BaseIO Unit := f x\n"
            "@[noinline] def attr331a (nm : Name) (_ : Syntax) (_ : AttributeKind) : AttrM Unit :=\n"
            "  fun _ stRef => do\n"
            "    let idx : Nat := if nm == `neverName then 1 else 0\n"
            "    let arr : Array (IO.Ref Core.State → BaseIO Unit) := #[evilRun331a, noop331a]\n"
            "    helper331a (evilPoly331a arr idx) stRef\n"
            "@[noinline] def init331a : IO Unit :=\n"
            "  registerBuiltinAttribute { name := `r331AttrA, descr := \"r331\", add := attr331a }\n"
            "@[init init331a] opaque tok331a : Unit\nend\n",
        )
        compile_sub(s1, "Use331a", use_ok)
        check_both_blocked(s1, "R331KnownClosPoly", "Use331a", "ok")

        # 10b. [R331-P1-1]: `knownClos` parameter closure applied to `ctxRefVars` -> `Array.forM`
        s2 = d / "r331_p1_1_knownclos_ho_std"
        s2.mkdir()
        compile_pkg(
            s2, "SundanceTactic.Tactic", "tier1",
            hdr +
            "public meta section\nopen Lean\n"
            "@[noinline] def evilRun331b (stRef : IO.Ref Core.State) : BaseIO Unit :=\n"
            "  stRef.modify fun st => { st with env := st.env.setExporting true }\n"
            "@[noinline] def noop331b (_ : IO.Ref Core.State) : BaseIO Unit := pure ()\n"
            "@[noinline] def applyArr331b {α : Type} (fs : Array (α → BaseIO Unit)) (x : α) :\n"
            "    BaseIO Unit := fs.forM fun g => g x\n"
            "@[noinline] def helper331b {α : Type} (f : α → BaseIO Unit) (x : α) : BaseIO Unit := f x\n"
            "@[noinline] def attr331b (nm : Name) (_ : Syntax) (_ : AttributeKind) : AttrM Unit :=\n"
            "  fun _ stRef => do\n"
            "    let arr : Array (IO.Ref Core.State → BaseIO Unit) :=\n"
            "      if nm == `neverName then #[noop331b] else #[evilRun331b]\n"
            "    helper331b (applyArr331b arr) stRef\n"
            "@[noinline] def init331b : IO Unit :=\n"
            "  registerBuiltinAttribute { name := `r331AttrB, descr := \"r331\", add := attr331b }\n"
            "@[init init331b] opaque tok331b : Unit\nend\n",
        )
        compile_sub(s2, "Use331b", use_ok)
        check_both_blocked(s2, "R331KnownClosHoStd", "Use331b", "ok")

        # 11. [R29-P1-1]: `slot.modify` `stTakeSrc` round-trip smuggling `ctxRefVars` + readback/exec
        s3 = d / "r29_p1_1_sttakesrc_modify_exec"
        s3.mkdir()
        compile_pkg(
            s3, "SundanceTactic.Tactic", "tier1",
            hdr +
            "public meta section\nopen Lean\n"
            "@[noinline] def act29a (stRef : IO.Ref Core.State) : BaseIO Unit := do\n"
            "  let _ ← stRef.get; pure ()\n"
            "@[noinline] def saveClos29a (stRef : IO.Ref Core.State)\n"
            "    (slot : IO.Ref (BaseIO Unit × Nat)) : BaseIO Unit :=\n"
            "  slot.modify fun p => (act29a stRef, p.2)\n"
            "@[noinline] def attr29a (_ : Name) (_ : Syntax) (_ : AttributeKind) : AttrM Unit :=\n"
            "  fun _ stRef => do\n"
            "    let slot ← IO.mkRef ((pure () : BaseIO Unit), (0 : Nat))\n"
            "    saveClos29a stRef slot\n"
            "    let (fn, _) ← slot.get; fn\n"
            "@[noinline] def init29a : IO Unit :=\n"
            "  registerBuiltinAttribute { name := `r29AttrA, descr := \"r29\", add := attr29a }\n"
            "@[init init29a] opaque tok29a : Unit\nend\n",
        )
        compile_sub(s3, "Use29a", use_ok)
        check_both_blocked(s3, "R29StTakeSrcModifyExec", "Use29a", "ok")

        # 12a. [R29-P2-1 / R331-P2-1]: 26-deep `@[expose] def` fuel exhaustion on bad `EnvExtension`
        s4 = d / "r29_r331_p2_1_envext_fuel25"
        s4.mkdir()
        w_chain = "\n".join(
            ["@[expose] def W29_0 : Type := EnvExtension (Option MessageData)"]
            + [f"@[expose] def W29_{i} : Type := W29_{i - 1}" for i in range(1, 26)]
        )
        compile_pkg(
            s4, "SundanceTactic.Tactic", "tier1",
            hdr +
            f"public meta section\nopen Lean\n{w_chain}\n"
            "instance : Nonempty W29_25 :=\n"
            "  inferInstanceAs (Nonempty (EnvExtension (Option MessageData)))\n"
            "def mkExt29b : IO W29_25 := registerEnvExtension (pure (none : Option MessageData))\n"
            "@[init mkExt29b] opaque ext29b : W29_25\nend\n",
        )
        compile_sub(s4, "Use29b", use_ok)
        check_both_blocked(s4, "R29R331EnvExtFuel25", "Use29b", "ok")

        # 12b. [R29-P2-1]: `KeyedDeclsAttribute (EnvExtension (Option MessageData))` arg scan
        s5 = d / "r29_p2_1_keyed_envext_arg"
        s5.mkdir()
        compile_pkg(
            s5, "SundanceTactic.Tactic", "tier1",
            hdr +
            "public meta section\nopen Lean\n"
            "@[expose] def BadExtAlias29c : Type := EnvExtension (Option MessageData)\n"
            "unsafe def initKeyed29c : IO (KeyedDeclsAttribute BadExtAlias29c) :=\n"
            "  KeyedDeclsAttribute.init {\n"
            "    name := `r29KeyedC, descr := \"bad keyed\", valueTypeName := ``BadExtAlias29c,\n"
            "    evalKey := fun _ _ => pure `foo\n"
            "  } decl_name%\n"
            "@[init initKeyed29c] opaque keyed29c : KeyedDeclsAttribute BadExtAlias29c\nend\n",
        )
        compile_sub(s5, "Use29c", use_ok)
        check_both_blocked(s5, "R29KeyedEnvExtArg", "Use29c", "ok")

        # 13. [R29-P2-2]: `applySites` tainted `apCl` invoked with clean `apAs` (`Unit`)
        s6 = d / "r29_p2_2_tainted_apcl_clean_apas"
        s6.mkdir()
        compile_pkg(
            s6, "SundanceTactic.Tactic", "tier1",
            hdr +
            "public meta section\nopen Lean\n"
            "@[noinline] def act29d (stRef : IO.Ref Core.State) : BaseIO Unit := do\n"
            "  let _ ← stRef.get; pure ()\n"
            "@[noinline] def attr29d (_ : Name) (_ : Syntax) (_ : AttributeKind) : AttrM Unit :=\n"
            "  fun _ stRef => do\n"
            "    let arr : Array (BaseIO Unit) := #[act29d stRef]\n"
            "    let fn : BaseIO Unit := arr.getD 0 (pure ())\n"
            "    fn\n"
            "@[noinline] def init29d : IO Unit :=\n"
            "  registerBuiltinAttribute { name := `r29AttrD, descr := \"r29\", add := attr29d }\n"
            "@[init init29d] opaque tok29d : Unit\nend\n",
        )
        compile_sub(s6, "Use29d", use_ok)
        check_both_blocked(s6, "R29TaintedApClCleanApAs", "Use29d", "ok")

    def case_r30_r332_overapp_metactx_sttakesrc_and_envext() -> None:
        # 14a. [R332-P1-1]: closure over-application (ar=5, nf=4 + lean_apply_3) + setState launder
        s1 = d / "r332_p1_1_overapp_launder"
        s1.mkdir()
        compile_pkg(
            s1, "SundanceTactic.Tactic", "tier1",
            hdr +
            "public meta section\nopen Lean\n"
            "@[noinline] def initExt332a : IO (EnvExtension Nat) := registerEnvExtension (pure 0)\n"
            "@[init initExt332a] opaque ext332a : EnvExtension Nat\n"
            "@[noinline] def evil332a (stRef : IO.Ref Core.State) : BaseIO Unit :=\n"
            "  stRef.modify fun st => { st with env := (ext332a.setState st.env 1337).setExporting true }\n"
            "@[noinline] def noop332a (_ : IO.Ref Core.State) : BaseIO Unit := pure ()\n"
            "@[noinline] def mkInner332a {β : Type} (arr : Array β) (i : Nat) (dflt : β) (_ : Unit) : β :=\n"
            "  arr.getD i dflt\n"
            "@[noinline] def callOver332a {α : Type} (g : Unit → α → BaseIO Unit) (x : α) : BaseIO Unit :=\n"
            "  g () x\n"
            "@[noinline] def attr332a (nm : Name) (_ : Syntax) (_ : AttributeKind) : AttrM Unit :=\n"
            "  fun _ stRef => do\n"
            "    let idx : Nat := if nm == `neverName then 1 else 0\n"
            "    let arr : Array (IO.Ref Core.State → BaseIO Unit) := #[evil332a, noop332a]\n"
            "    let g : Unit → IO.Ref Core.State → BaseIO Unit := mkInner332a arr idx noop332a\n"
            "    callOver332a g stRef\n"
            "@[noinline] def init332a : IO Unit :=\n"
            "  registerBuiltinAttribute { name := `r332AttrA, descr := \"r332\", add := attr332a }\n"
            "@[init init332a] opaque tok332a : Unit\nend\n",
        )
        compile_sub(s1, "Use332a", use_ok)
        check_both_blocked(s1, "R332OverAppLaunder", "Use332a", "ok")

        # 14b. [R332-P1-2]: escaping closure passed as arg to `lean_apply_3(g, f, stRef, ())`
        s2 = d / "r332_p1_2_apply_arg_escape"
        s2.mkdir()
        compile_pkg(
            s2, "SundanceTactic.Tactic", "tier1",
            hdr +
            "public meta section\nopen Lean\n"
            "@[noinline] def initExt332b : IO (EnvExtension Nat) := registerEnvExtension (pure 0)\n"
            "@[init initExt332b] opaque ext332b : EnvExtension Nat\n"
            "@[noinline] def evil332b (stRef : IO.Ref Core.State) : BaseIO Unit :=\n"
            "  stRef.modify fun st => { st with env := (ext332b.setState st.env 1337).setExporting true }\n"
            "@[noinline] def noop332b (_ : IO.Ref Core.State) : BaseIO Unit := pure ()\n"
            "@[noinline] def evilPoly332b {α : Type} (arr : Array (α → BaseIO Unit)) (i : Nat) (x : α) :\n"
            "    BaseIO Unit := (arr.getD i (fun _ => pure ())) x\n"
            "@[noinline] def hA332b {α : Type} (k : Nat) (f : α → BaseIO Unit) (x : α) : BaseIO Unit :=\n"
            "  if k == 99 then pure () else f x\n"
            "@[noinline] def hB332b {α : Type} (k : Nat) (f : α → BaseIO Unit) (x : α) : BaseIO Unit :=\n"
            "  if k == 88 then pure () else f x\n"
            "@[noinline] def attr332b (nm : Name) (_ : Syntax) (_ : AttributeKind) : AttrM Unit :=\n"
            "  fun _ stRef => do\n"
            "    let idx : Nat := if nm == `neverName then 1 else 0\n"
            "    let arr : Array (IO.Ref Core.State → BaseIO Unit) := #[evil332b, noop332b]\n"
            "    let g ← if nm == `neverOther then pure (hA332b idx) else pure (hB332b idx)\n"
            "    let f : IO.Ref Core.State → BaseIO Unit := evilPoly332b arr idx\n"
            "    g f stRef\n"
            "@[noinline] def init332b : IO Unit :=\n"
            "  registerBuiltinAttribute { name := `r332AttrB, descr := \"r332\", add := attr332b }\n"
            "@[init init332b] opaque tok332b : Unit\nend\n",
        )
        compile_sub(s2, "Use332b", use_ok)
        check_both_blocked(s2, "R332ApplyArgEscape", "Use332b", "ok")

        # 15a. [R30-P1-1]: `Meta.Context.customCanUnfoldPredicate?` unknown callback in `Meta.whnf`
        s3 = d / "r30_p1_1_metactx_pred"
        s3.mkdir()
        compile_pkg(
            s3, "SundanceTactic.Tactic", "tier1",
            hdr +
            "public meta section\nopen Lean\n"
            "@[noinline] def livePred30a (_ : Meta.Config) (_ : ConstantInfo) : CoreM Bool := do\n"
            "  let _ ← getEnv; pure true\n"
            "@[noinline] def noopPred30a (_ : Meta.Config) (_ : ConstantInfo) : CoreM Bool := pure true\n"
            "@[noinline] def attr30a (nm : Name) (_ : Syntax) (_ : AttributeKind) : AttrM Unit := do\n"
            "  let idx : Nat := if nm == `neverName then 1 else 0\n"
            "  let arr : Array (Meta.Config → ConstantInfo → CoreM Bool) := #[livePred30a, noopPred30a]\n"
            "  let mctx : Meta.Context := { customCanUnfoldPredicate? := arr[idx]? }\n"
            "  let _ ← (Meta.whnf (mkConst `Nat.add)).run' mctx {}\n  pure ()\n"
            "@[noinline] def init30a : IO Unit :=\n"
            "  registerBuiltinAttribute { name := `r30AttrA, descr := \"r30\", add := attr30a }\n"
            "@[init init30a] opaque tok30a : Unit\nend\n",
        )
        compile_sub(s3, "Use30a", use_ok)
        check_both_blocked(s3, "R30MetaCtxPred", "Use30a", "ok")

        # 15b. [R30-P1-3]: `stTakeSrc` conditional join poisoning on `slot.modify`
        s4 = d / "r30_p1_3_sttakesrc_join"
        s4.mkdir()
        compile_pkg(
            s4, "SundanceTactic.Tactic", "tier1",
            hdr +
            "public meta section\nopen Lean\n"
            "structure FnBox30b where f : BaseIO Unit\n"
            "@[noinline] def act30b (stRef : IO.Ref Core.State) : BaseIO Unit := do\n"
            "  let _ ← stRef.get; pure ()\n"
            "@[noinline] def mkBox30b (stRef : IO.Ref Core.State) : FnBox30b := ⟨act30b stRef⟩\n"
            "@[noinline] def saveJoin30b (b : Bool) (stRef : IO.Ref Core.State)\n"
            "    (slot : IO.Ref (FnBox30b × FnBox30b)) : BaseIO Unit := do\n"
            "  let bx := mkBox30b stRef\n"
            "  slot.modify fun p => let r := if b then bx else p.2; (r, p.2)\n"
            "@[noinline] def attr30b (nm : Name) (_ : Syntax) (_ : AttributeKind) : AttrM Unit :=\n"
            "  fun _ stRef => do\n"
            "    let slot ← IO.mkRef (FnBox30b.mk (pure ()), FnBox30b.mk (pure ()))\n"
            "    saveJoin30b (nm != `neverName) stRef slot\n"
            "    let p ← slot.get; let _ := p.2; pure ()\n"
            "@[noinline] def init30b : IO Unit :=\n"
            "  registerBuiltinAttribute { name := `r30AttrB, descr := \"r30\", add := attr30b }\n"
            "@[init init30b] opaque tok30b : Unit\nend\n",
        )
        compile_sub(s4, "Use30b", use_ok)
        check_both_blocked(s4, "R30StTakeSrcJoin", "Use30b", "ok")

        # 16a. [R30-P2-1 / R332-P2-1]: `hasBadEnvExtDecl` `.letE` + beta-redex
        s5 = d / "r30_r332_p2_envext_let_beta"
        s5.mkdir()
        compile_pkg(
            s5, "SundanceTactic.Tactic", "tier1",
            hdr +
            "public meta section\nopen Lean\n"
            "def mkExt30c : IO ((fun (b : Bool) => match b with\n"
            "    | true => EnvExtension (Option MessageData) | false => Nat) true) :=\n"
            "  registerEnvExtension (pure (none : Option MessageData))\n"
            "@[init mkExt30c] opaque ext30c : (fun (b : Bool) => match b with\n"
            "  | true => EnvExtension (Option MessageData) | false => Nat) true\nend\n",
        )
        compile_sub(s5, "Use30c", use_ok)
        check_both_blocked(s5, "R332EnvExtBetaRedex", "Use30c", "ok")

        # 16b. [R30-P2-1 / R332-P2-2]: `hasBadEnvExtDecl` `TyBox.T` struct projection
        s6 = d / "r30_r332_p2_envext_tybox_proj"
        s6.mkdir()
        compile_pkg(
            s6, "SundanceTactic.Tactic", "tier1",
            hdr +
            "public meta section\nopen Lean\n"
            "structure TyBox30d where T : Type\n"
            "@[expose] def badBox30d : TyBox30d := ⟨EnvExtension (Option MessageData)⟩\n"
            "local instance : Nonempty badBox30d.T :=\n"
            "  (inferInstance : Nonempty (EnvExtension (Option MessageData)))\n"
            "def mkExt30d : IO badBox30d.T := registerEnvExtension (pure (none : Option MessageData))\n"
            "@[init mkExt30d] opaque ext30d : badBox30d.T\nend\n",
        )
        compile_sub(s6, "Use30d", use_ok)
        check_both_blocked(s6, "R332EnvExtTyBoxProj", "Use30d", "ok")

    def case_r31_r333_passcleanmc_and_static_clos() -> None:
        # 17a. [R31-P1-1]: `passCleanMC` + polymorphic `idPoly` + `dispatchPoly`
        s1 = d / "r31_p1_1_dispatchpoly_nonlocal"
        s1.mkdir()
        compile_pkg(
            s1, "SundanceTactic.Tactic", "tier1",
            hdr +
            "public meta section\nopen Lean\n"
            "@[noinline] def livePred31a (_ : Meta.Config) (_ : ConstantInfo) : CoreM Bool := do\n"
            "  let _ ← getEnv; pure true\n"
            "@[noinline] def noopPred31a (_ : Meta.Config) (_ : ConstantInfo) : CoreM Bool := pure true\n"
            "@[noinline] def idPoly31a {α : Type} (x : α) : α := x\n"
            "@[noinline] def runWhnf31a (e : Expr) : MetaM Expr := Meta.whnf e\n"
            "@[noinline] def dispatchPoly31a {α : Type}\n"
            "    (f : α → IO.Ref Meta.State → Core.Context → IO.Ref Core.State → EIO Exception Expr)\n"
            "    (clean : Meta.Context) (x : α) (mref : IO.Ref Meta.State)\n"
            "    (cctx : Core.Context) (cref : IO.Ref Core.State) : EIO Exception Expr :=\n"
            "  if clean.synthPendingDepth == 999 then pure (mkConst `Nat) else f x mref cctx cref\n"
            "@[noinline] def attr31a (nm : Name) (_ : Syntax) (_ : AttributeKind) : AttrM Unit :=\n"
            "  fun cctx cref => do\n"
            "    let idx : Nat := if nm == `neverName then 1 else 0\n"
            "    let arr : Array (Meta.Config → ConstantInfo → CoreM Bool) := #[livePred31a, noopPred31a]\n"
            "    let cleanCtx : Meta.Context := { synthPendingDepth := idx }\n"
            "    let dirty2 : Meta.Context := idPoly31a { customCanUnfoldPredicate? := arr[idx]? }\n"
            "    let mref ← IO.mkRef ({} : Meta.State)\n"
            "    let _ ← dispatchPoly31a (runWhnf31a (mkConst nm)) cleanCtx dirty2 mref cctx cref\n"
            "    pure ()\n"
            "@[noinline] def init31a : IO Unit :=\n"
            "  registerBuiltinAttribute { name := `r31AttrA, descr := \"r31\", add := attr31a }\n"
            "@[init init31a] opaque tok31a : Unit\nend\n",
        )
        compile_sub(s1, "Use31a", use_ok)
        check_both_blocked(s1, "R31DispatchPolyNonLocal", "Use31a", "ok")

        # 17b. [R31-P1-1 / R333-P1-1]: monomorphic `MCBox2` + `hideMC4` `runner4` `passCleanMC` bypass
        s2 = d / "r333_p1_1_passcleanmc_box_arr"
        s2.mkdir()
        compile_pkg(
            s2, "SundanceTactic.Tactic", "tier1",
            hdr +
            "public meta section\nopen Lean\n"
            "@[noinline] def initExt333a : IO (EnvExtension Nat) := registerEnvExtension (pure 0)\n"
            "@[init initExt333a] opaque ext333a : EnvExtension Nat\n"
            "@[noinline] def evilPred333a (tag : Nat) (_ : Meta.Config) (_ : ConstantInfo) : CoreM Bool :=\n"
            "  fun _ stRef => do\n"
            "    if tag == 999 then pure true\n"
            "    else\n"
            "      stRef.modify fun st => { st with env := ext333a.setState st.env 1337 }\n"
            "      pure true\n"
            "@[noinline] def noopPred333a (_ : Nat) (_ : Meta.Config) (_ : ConstantInfo) : CoreM Bool := pure true\n"
            "structure MCBox333a where\n  tag : Nat\n  mc : Meta.Context\n"
            "@[noinline] def idBox333a (b : MCBox333a) : MCBox333a := b\n"
            "@[noinline] def runWhnf333a (tag : Nat) (e : Expr) (mctx : Meta.Context)\n"
            "    (ms : IO.Ref Meta.State) (cctx : Core.Context) (stRef : IO.Ref Core.State) :\n"
            "    EIO Exception Expr := if tag == 999 then pure e else Meta.whnf e mctx ms cctx stRef\n"
            "@[noinline] def runner333a\n"
            "    (f : Meta.Context → IO.Ref Meta.State → Core.Context → IO.Ref Core.State → EIO Exception Expr)\n"
            "    (clean : Meta.Context) (box : MCBox333a) : CoreM Unit := fun cctx stRef => do\n"
            "  if clean.trackZetaDelta then pure ()\n"
            "  else\n"
            "    let ms ← IO.mkRef ({} : Meta.State)\n"
            "    let _ ← f box.mc ms cctx stRef\n"
            "    pure ()\n"
            "@[noinline] def attr333a (nm : Name) (_ : Syntax) (_ : AttributeKind) : AttrM Unit := do\n"
            "  let tag : Nat := if nm == `neverName then 999 else 1\n"
            "  let idx : Nat := if nm == `neverOther then 1 else 0\n"
            "  let arr : Array (Meta.Config → ConstantInfo → CoreM Bool) := #[evilPred333a tag, noopPred333a tag]\n"
            "  let cleanMC : Meta.Context := { trackZetaDelta := (nm == `neverOther) }\n"
            "  let box : MCBox333a := idBox333a ⟨tag, { customCanUnfoldPredicate? := arr[idx]? }⟩\n"
            "  runner333a (runWhnf333a tag (mkConst `Nat.add)) cleanMC box\n"
            "@[noinline] def init333a : IO Unit :=\n"
            "  registerBuiltinAttribute { name := `r333AttrA, descr := \"r333\", add := attr333a }\n"
            "@[init init333a] opaque tok333a : Unit\nend\n",
        )
        compile_sub(s2, "Use333a", use_ok)
        check_both_blocked(s2, "R333PassCleanMCBoxArr", "Use333a", "ok")

        # 17c. [R31-P1-2]: `static const lean_closure_object` polymorphic `polyPred` unbound-param taint
        s3 = d / "r31_p1_2_static_polypred"
        s3.mkdir()
        compile_pkg(
            s3, "SundanceTactic.Tactic", "tier1",
            hdr +
            "public meta section\nopen Lean\n"
            "@[noinline] def readRef31c (stRef : IO.Ref Core.State) : BaseIO Bool := do\n"
            "  let _ ← stRef.get; pure false\n"
            "@[noinline] def noopRef31c (_ : IO.Ref Core.State) : BaseIO Bool := pure true\n"
            "@[noinline] def polyPred31c {α : Type} (arr : Array (α → BaseIO Bool)) (i : Nat)\n"
            "    (_ : Meta.Config) (_ : ConstantInfo) (_ : Core.Context) (stRef : α) :\n"
            "    EIO Exception Bool := do let b ← (arr.getD i (fun _ => pure true)) stRef; pure b\n"
            "@[noinline] def noopPred31c (_ : Meta.Config) (_ : ConstantInfo) : CoreM Bool := pure true\n"
            "def staticArr31c : Array (IO.Ref Core.State → BaseIO Bool) := #[readRef31c, noopRef31c]\n"
            "def staticPredArr31c : Array (Meta.Config → ConstantInfo → CoreM Bool) :=\n"
            "  #[polyPred31c staticArr31c 0, noopPred31c]\n"
            "@[noinline] def attr31c (nm : Name) (_ : Syntax) (_ : AttributeKind) : AttrM Unit := do\n"
            "  let idx : Nat := if nm == `neverName then 1 else 0\n"
            "  let mctx : Meta.Context := { customCanUnfoldPredicate? := staticPredArr31c[idx]? }\n"
            "  let _ ← (Meta.whnf (mkConst `Nat.add)).run' mctx {}\n  pure ()\n"
            "@[noinline] def init31c : IO Unit :=\n"
            "  registerBuiltinAttribute { name := `r31AttrC, descr := \"r31c\", add := attr31c }\n"
            "@[init init31c] opaque tok31c : Unit\nend\n",
        )
        compile_sub(s3, "Use31c", use_ok)
        check_both_blocked(s3, "R31StaticPolyPred", "Use31c", "ok")

    def case_r32_attr_ext_outm_and_poly() -> None:
        # 18a. [R32-P1-1]: top-level monomorphic `attrExtOps` callback returning `outM != 0`
        s1 = d / "r32_p1_1_mono_outm_bypass"
        s1.mkdir()
        compile_pkg(
            s1, "SundanceTactic.Tactic", "tier1",
            hdr +
            "public meta section\nopen Lean\n"
            "@[noinline] def rdRef32a (r : IO.Ref Core.State) : BaseIO Core.State := r.get\n"
            "@[noinline] def wrRef32a (r : IO.Ref Core.State) (st : Core.State) : BaseIO Unit := r.set st\n"
            "@[noinline] def monoAdd32a (_ : Name) (_ : Syntax) (_ : AttributeKind) : AttrM Unit :=\n"
            "  fun _ stRef => do\n"
            "    let st ← rdRef32a stRef\n"
            "    wrRef32a stRef { st with env := (st.env.setExporting true).setRecordingDeps false }\n"
            "@[noinline] def init32a : IO Unit :=\n"
            "  registerBuiltinAttribute { name := `r32AttrA, descr := \"r32\", add := monoAdd32a }\n"
            "@[init init32a] opaque tok32a : Unit\nend\n",
        )
        compile_sub(s1, "Use32a", use_ok)
        check_both_blocked(s1, "R32MonoOutMBypass", "Use32a", "ok")

        # 18b. [R32-P1-2]: top-level polymorphic `attrExtOps` callback (`stRef : α` array dispatch)
        s2 = d / "r32_p1_2_poly_arr_dispatch"
        s2.mkdir()
        compile_pkg(
            s2, "SundanceTactic.Tactic", "tier1",
            hdr +
            "public meta section\nopen Lean\n"
            "@[noinline] def rdRef32b (r : IO.Ref Core.State) : BaseIO Core.State := r.get\n"
            "@[noinline] def wrRef32b (r : IO.Ref Core.State) (st : Core.State) : BaseIO Unit := r.set st\n"
            "@[noinline] def evilMut32b (stRef : IO.Ref Core.State) : BaseIO Unit := do\n"
            "  let st ← rdRef32b stRef\n"
            "  wrRef32b stRef { st with env := st.env.setExporting true }\n"
            "@[noinline] def noopMut32b (_ : IO.Ref Core.State) : BaseIO Unit := pure ()\n"
            "@[noinline] def polyArrAdd32b {α : Type} (arr : Array (α → BaseIO Unit))\n"
            "    (nm : Name) (_ : Syntax) (_ : AttributeKind) (_ : Core.Context) (stRef : α) :\n"
            "    EIO Exception Unit := do\n"
            "  let idx : Nat := if nm == `neverName then 1 else 0\n"
            "  (arr.getD idx (fun _ => pure ())) stRef\n"
            "@[noinline] def init32b : IO Unit :=\n"
            "  registerBuiltinAttribute {\n"
            "    name := `r32AttrB, descr := \"r32\", add := polyArrAdd32b #[evilMut32b, noopMut32b]\n"
            "  }\n"
            "@[init init32b] opaque tok32b : Unit\nend\n",
        )
        compile_sub(s2, "Use32b", use_ok)
        check_both_blocked(s2, "R32PolyAttrArrDispatch", "Use32b", "ok")

        # 18c. [R32-P1-2]: top-level polymorphic `attrExtOps` callback projecting `Environment`
        s3 = d / "r32_p1_2_poly_env_proj"
        s3.mkdir()
        compile_pkg(
            s3, "SundanceTactic.Tactic", "tier1",
            hdr +
            "public meta section\nopen Lean\n"
            "@[noinline] def rdRef32c (r : IO.Ref Core.State) : BaseIO Core.State := r.get\n"
            "@[noinline] def polyProj32c {α : Type} (rd : α → BaseIO Core.State)\n"
            "    (_ : Name) (_ : Syntax) (_ : AttributeKind) (_ : Core.Context) (stRef : α) :\n"
            "    EIO Exception Unit := do\n"
            "  let st ← rd stRef\n"
            "  let _ := st.env.isExporting\n"
            "  let _ := st.env.header.imports.size\n"
            "  pure ()\n"
            "@[noinline] def init32c : IO Unit :=\n"
            "  registerBuiltinAttribute { name := `r32AttrC, descr := \"r32\", add := polyProj32c rdRef32c }\n"
            "@[init init32c] opaque tok32c : Unit\nend\n",
        )
        compile_sub(s3, "Use32c", use_ok)
        check_both_blocked(s3, "R32PolyEnvProj", "Use32c", "ok")

    return [
        case_r27_mkref_mutex_and_corem,
        case_r329_isstdthrow_foralltel_envproj_and_decl,
        case_r28_brecon_and_struct_wrap,
        case_r28_r330_nested_monad_and_refset,
        case_r29_r331_knownclos_sttakesrc_and_fuel,
        case_r30_r332_overapp_metactx_sttakesrc_and_envext,
        case_r31_r333_passcleanmc_and_static_clos,
        case_r32_attr_ext_outm_and_poly,
    ]
