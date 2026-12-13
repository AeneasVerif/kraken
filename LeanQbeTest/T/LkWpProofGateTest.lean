/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Flat
import LeanQbe.T.Module
import LeanQbe.T.PrintC
import LeanQbe.T.PrintCpp
import LeanQbe.T.FlatInterp
import LeanQbe.T.FastInterp.RB64
import LeanQbe.T.FastInterp.Descr
import LeanQbe.T.FastInterp.Mem
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Frontend.C0.ProjectElab
import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Std.Alloc.Growable.Src.Header
import LeanQbe.T.Examples.LeanKernel.Accel.Lqb0
import LeanQbe.T.Examples.LeanKernel.Accel.InterpSpec
import LeanQbe.T.Examples.LeanKernel.Accel.EvalFuelFree
import LeanQbe.T.Examples.LeanKernel.Accel.Cert
import LeanQbe.T.Examples.LeanKernel.Accel.WpTrigger
import LeanQbe.T.Examples.LeanKernel.Accel.Hook.HookElab
import LeanQbe.T.Examples.LeanKernel.Accel.Hook.Codec
import LeanQbe.T.Examples.LeanKernel.Accel.Hook.EnvPinned
import LeanQbe.T.Examples.LeanKernel.Accel.Hook.Dispatch
import LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofGate
import LeanQbe.T.Examples.LeanKernel.Accel.Hook.DispatchWp
import LeanQbe.T.Examples.LeanKernel.Accel.Hook.DispatchWpCert
meta import Lean
meta import Lean.Elab.Command
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Frontend.C0.Elab
meta import LeanQbe.T.Frontend.C0.ProjectElab
meta import LeanQbe.T.PrintC
meta import LeanQbe.T.PrintCpp
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.FastInterp.RB64
meta import LeanQbe.T.FastInterp.Descr
meta import LeanQbe.T.FastInterp.Mem
meta import LeanQbe.T.Std.Alloc.Growable.Src.Header
meta import LeanQbe.T.Examples.LeanKernel.Accel.Lqb0
meta import LeanQbe.T.Examples.LeanKernel.Accel.InterpSpec
meta import LeanQbe.T.Examples.LeanKernel.Accel.EvalFuelFree
meta import LeanQbe.T.Examples.LeanKernel.Accel.Cert
meta import LeanQbe.T.Examples.LeanKernel.Accel.WpTrigger
meta import LeanQbe.T.Examples.LeanKernel.Accel.Hook.Codec
meta import LeanQbe.T.Examples.LeanKernel.Accel.Hook.EnvPinned
meta import LeanQbe.T.Examples.LeanKernel.Accel.Hook.Dispatch
meta import LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofGate
meta import LeanQbe.T.Examples.LeanKernel.Accel.Hook.DispatchWp
meta import LeanQbe.T.Examples.LeanKernel.Accel.Hook.DispatchWpCert

/-!
# Proof-Gated `Wp` Trigger & `<= std3` Proof-Term Gate Verification Suite (`LkWpProofGateTest`)

Arch-isolated (`0` X64 / Arm64 imports, `<= std3`, `0` hardcoded personal paths) verification:
1. **Architecture-isolation guard** (`0` `Kraken.X64`/`Kraken.AArch64`/`Amd64`/`Arm64` imports).
2. **Dynamic sysroot + live `<lean/lean.h>` v4.37.0 C11/C++17 ABI & `libleanshared` oracle**:
   static-asserts `lk_proof_gate.h` layouts against `<lean/lean.h>` and executes the
   `PrintC`-compiled 71-fn `lkWpHookMod` directly on live persistent (`m_rc == 0`) `lean_object*`
   `Environment`, `Name`, `ConstantInfo`, `QuotVal`, and `False.elim (fvar x)` `Expr`s, asserting
   zero refcount mutation.
3. **`WpTrigger` pure witnesses**: `runSafeLqb0Wp` & `evalWpLqb0` agreement on `progCopyXor`.
4. **Closed C0 proof-gate & `Wp` dispatch test suite (`lkWpTestMod`)**:
   - Exact `std3` axiom whitelist (`propext`, `Quot.sound`, `Classical.choice`) vs hostile
     rejections (`sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, custom & cross-mixed names).
   - Transitive DFS over `defnInfo`, `thmInfo` (`TheoremVal.value`), `quotInfo`, `inductInfo`,
     `ctorInfo`, `recInfo` (`RecursorRule.rhs`), DAG sharing, and `lam`/`forallE`/`letE`/`mdata`/
     `proj`, rejecting hidden `sorryAx`, `unsafeDef`/`partialDef`, `opaqueInfo`, spoofed keys,
     missing constants, unforced `Thunk`s, and bounded stack/visited/step exhaustion.
   - **Contradictory-context `False.elim (fvar x)` mutation test**: BOTH honest `hasFVar` cache
     bit (`1ULL << 40`) AND corrupted `Expr.Data = 0ULL` (defense-in-depth DFS catch) tested on
     both `app (False.elim) (fvar x)` and `app (fvar x) (False.elim)`.
   - End-to-end `lk_ro_recognize_wp_trigger` & `lk_hook_prepare_wp_ro` on 5-arg `runSafeLqb0Wp`
     (`kind = 2`) and 4-arg `evalWpLqb0` (`kind = 3`), plus hostile proof/pin/ground rejections.
5. **4-way differential parity** on `lkWpTestMod`: `FlatInterp`, unfused & fused `FastInterp.RB64`,
   `PrintC` C99 (`-O2 -Wall -Wextra -Werror -fsanitize=address,undefined`), and `PrintCpp` C++20.
6. **`#assert_std3` axiom audit** on exported `WpTrigger` & `DispatchWpCert` theorems.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.LkWpProofGateTest

open _root_.Std
open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.LeanKernel.Accel
open LeanQbe.T.Examples.LeanKernel.Accel.Cert
open LeanQbe.T.Examples.LeanKernel.Accel.Hook
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.Codec
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.EnvPinned
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.Dispatch
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofGate
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.DispatchWp
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.DispatchWpCert

/-! ## 1. Architecture-Isolation Guard (`0` X64 / Arm64 Imports) -/

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "Kraken.AArch64" ||
      s.startsWith "LeanQbe.T.Amd64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "LkWpProofGateTest leaked arch imports: {arch.toList}"

private def zeroMemRegion (base : BitVec 64) (len : Nat) : Mem 64 :=
  (List.replicate len (0 : UInt8)).At base

private def runFlatOn (m : LeanQbe.T.Module) (fn : Sym) (argTys retTys : List Ty)
    (args : Tup Val argTys) (m0 : Mem 64) (fuel : Nat := 6000000) :
    IO (Tup Val retTys × Mem 64) :=
  match interpModuleStack m fuel fn argTys retTys args m0 with
  | .ok res m' => pure (res, m')
  | .ub => throw (IO.userError s!"FlatInterp {fn}: ub")
  | .outOfFuel => throw (IO.userError s!"FlatInterp {fn}: outOfFuel")
  | .exit f _ _ => throw (IO.userError s!"FlatInterp {fn}: exit {f}")

private def assertEqIO {α : Type} [BEq α] [Repr α] (got exp : α) (msg : String) : IO Unit := do
  if got != exp then
    throw (IO.userError s!"{msg}: got {repr got}, expected {repr exp}")

private def runCmdChecked (exe : String) (args : Array String) : IO String := do
  let out ← IO.Process.output { cmd := exe, args := args }
  if out.exitCode != 0 then
    throw (IO.userError s!"{exe} failed (exit {out.exitCode}):\n{out.stderr}\n{out.stdout}")
  pure out.stdout

private def resolveTool (envVar fallback : String) : IO String := do
  match ← IO.getEnv envVar with
  | some v => if v.isEmpty then pure fallback else pure v
  | none => pure fallback

private meta def resolveLeanSysroot : IO System.FilePath := do
  match ← IO.getEnv "LEAN_SYSROOT" with
  | some s => if !s.isEmpty then return ⟨s⟩
  | none => pure ()
  Lean.findSysroot

/-! ## 2. Live `<lean/lean.h>` v4.37.0 C11/C++17 ABI & `libleanshared` Runtime Oracle -/

private def lkWpAbiOracleSrc : String :=
  "#include <stddef.h>\n" ++
  "#include <stdint.h>\n" ++
  "#include <stdio.h>\n" ++
  "#include <string.h>\n" ++
  "#include <lean/lean.h>\n\n" ++
  "typedef uint8_t u8;\n" ++
  "typedef uint16_t u16;\n" ++
  "typedef uint32_t u32;\n" ++
  "typedef uint64_t u64;\n" ++
  "typedef int32_t i32;\n" ++
  "#ifdef __cplusplus\n" ++
  "#define _Static_assert static_assert\n" ++
  "#define LK_SA(c, m) static_assert((c), m)\n" ++
  "extern \"C\" {\n" ++
  "void lean_initialize_runtime_module(void);\n" ++
  "#else\n" ++
  "#define LK_SA(c, m) _Static_assert((c), m)\n" ++
  "extern void lean_initialize_runtime_module(void);\n" ++
  "#endif\n" ++
  "#include \"c0_growable_alloc.h\"\n" ++
  "#include \"lk_proof_gate.h\"\n" ++
  "uint32_t lk_ro_name_is_std3_axiom(uint64_t nm_o);\n" ++
  "uint32_t lk_ro_name_is_std_quot(uint64_t nm_o);\n" ++
  "uint32_t lk_ro_cinfo_is_safe_decl(uint64_t ci_o);\n" ++
  "uint32_t lk_ro_check_expr_std3(uint64_t env, uint64_t proof_o, LkProofGateScratch *sc);\n" ++
  "#ifdef __cplusplus\n" ++
  "}\n" ++
  "#endif\n\n" ++
  "LK_SA(sizeof(LkHookObj) == sizeof(lean_object), \"LkHookObj size\");\n" ++
  "LK_SA(sizeof(LkHookString) == sizeof(lean_string_object), \"LkHookString size\");\n" ++
  "LK_SA(sizeof(LkProofGateScratch) == 80, \"LkProofGateScratch size\");\n" ++
  "LK_SA(offsetof(LkProofGateScratch, wl) == 56, \"LkProofGateScratch.wl\");\n" ++
  "LK_SA(sizeof(LkWpTrigger) == 48, \"LkWpTrigger size\");\n" ++
  "LK_SA(offsetof(LkWpTrigger, proof_expr) == 40, \"LkWpTrigger.proof_expr\");\n" ++
  "LK_SA(sizeof(LkWpHookConfig) == 32, \"LkWpHookConfig size\");\n\n" ++
  "static lean_object *mk_name1(const char *s, uint64_t h) {\n" ++
  "  lean_object *nm = lean_alloc_ctor(LK_H_NAME_STR, 2, 8);\n" ++
  "  lean_ctor_set(nm, 0, lean_box(0));\n" ++
  "  lean_ctor_set(nm, 1, lean_mk_string(s));\n" ++
  "  lean_ctor_set_uint64(nm, sizeof(void *) * 2, h);\n" ++
  "  lean_mark_persistent(nm);\n" ++
  "  return nm;\n" ++
  "}\n" ++
  "static lean_object *mk_name2(const char *p, const char *s, uint64_t h) {\n" ++
  "  lean_object *nm = lean_alloc_ctor(LK_H_NAME_STR, 2, 8);\n" ++
  "  lean_ctor_set(nm, 0, mk_name1(p, h ^ 0x9E37ULL));\n" ++
  "  lean_ctor_set(nm, 1, lean_mk_string(s));\n" ++
  "  lean_ctor_set_uint64(nm, sizeof(void *) * 2, h);\n" ++
  "  lean_mark_persistent(nm);\n" ++
  "  return nm;\n" ++
  "}\n" ++
  "static lean_object *mk_cval(lean_object *nm) {\n" ++
  "  lean_object *ty = lean_alloc_ctor(LK_H_EXPR_SORT, 1, 8);\n" ++
  "  lean_ctor_set(ty, 0, lean_box(0));\n" ++
  "  lean_ctor_set_uint64(ty, sizeof(void *) * 1, 0ULL);\n" ++
  "  lean_object *cv = lean_alloc_ctor(0, 3, 0);\n" ++
  "  lean_ctor_set(cv, 0, nm);\n" ++
  "  lean_ctor_set(cv, 1, lean_box(0));\n" ++
  "  lean_ctor_set(cv, 2, ty);\n" ++
  "  lean_mark_persistent(cv);\n" ++
  "  return cv;\n" ++
  "}\n" ++
  "static lean_object *mk_ax_ci(lean_object *nm, uint8_t is_unsafe) {\n" ++
  "  lean_object *av = lean_alloc_ctor(0, 1, 1);\n" ++
  "  lean_ctor_set(av, 0, mk_cval(nm));\n" ++
  "  lean_ctor_set_uint8(av, sizeof(void *) * 1, is_unsafe);\n" ++
  "  lean_object *ci = lean_alloc_ctor(LK_CINFO_AXIOM, 1, 0);\n" ++
  "  lean_ctor_set(ci, 0, av);\n" ++
  "  lean_mark_persistent(ci);\n" ++
  "  return ci;\n" ++
  "}\n" ++
  "static lean_object *mk_quot_ci(lean_object *nm, uint8_t kind) {\n" ++
  "  lean_object *qv = lean_alloc_ctor(0, 1, 1);\n" ++
  "  lean_ctor_set(qv, 0, mk_cval(nm));\n" ++
  "  lean_ctor_set_uint8(qv, sizeof(void *) * 1, kind);\n" ++
  "  lean_object *ci = lean_alloc_ctor(LK_CINFO_QUOT, 1, 0);\n" ++
  "  lean_ctor_set(ci, 0, qv);\n" ++
  "  lean_mark_persistent(ci);\n" ++
  "  return ci;\n" ++
  "}\n" ++
  "static lean_object *mk_defn_ci(lean_object *nm, uint8_t safety) {\n" ++
  "  lean_object *ty = lean_alloc_ctor(LK_H_EXPR_SORT, 1, 8);\n" ++
  "  lean_ctor_set(ty, 0, lean_box(0));\n" ++
  "  lean_ctor_set_uint64(ty, sizeof(void *) * 1, 0ULL);\n" ++
  "  lean_object *dv = lean_alloc_ctor(0, 4, 1);\n" ++
  "  lean_ctor_set(dv, 0, mk_cval(nm));\n" ++
  "  lean_ctor_set(dv, 1, ty);\n" ++
  "  lean_ctor_set(dv, 2, lean_box(0));\n" ++
  "  lean_ctor_set(dv, 3, lean_box(0));\n" ++
  "  lean_ctor_set_uint8(dv, sizeof(void *) * 4, safety);\n" ++
  "  lean_object *ci = lean_alloc_ctor(LK_CINFO_DEFN, 1, 0);\n" ++
  "  lean_ctor_set(ci, 0, dv);\n" ++
  "  lean_mark_persistent(ci);\n" ++
  "  return ci;\n" ++
  "}\n" ++
  "static lean_object *mk_ctrie_leaf(lean_object *nm, lean_object *ci) {\n" ++
  "  lean_object *lf = lean_alloc_ctor(LK_H_CTRIE_LEAF, 2, 0);\n" ++
  "  lean_ctor_set(lf, 0, nm); lean_ctor_set(lf, 1, ci);\n" ++
  "  return lf;\n" ++
  "}\n" ++
  "static lean_object *mk_ctrie_inner(lean_object *pre, lean_object **ch, size_t n) {\n" ++
  "  lean_object *arr = lean_alloc_array(n, n);\n" ++
  "  for (size_t i = 0; i < n; i++) lean_array_set_core(arr, i, ch[i]);\n" ++
  "  lean_object *tr = lean_alloc_ctor(LK_H_CTRIE_INNER, 2, 0);\n" ++
  "  lean_ctor_set(tr, 0, pre); lean_ctor_set(tr, 1, arr);\n" ++
  "  return tr;\n" ++
  "}\n" ++
  "static lean_object *mk_env(lean_object **root_ch, size_t n) {\n" ++
  "  lean_object *tr_in = mk_ctrie_inner(lean_box(0), root_ch, n);\n" ++
  "  lean_object *tree = lean_alloc_ctor(LK_H_ITREE_MOD, 2, 0);\n" ++
  "  lean_ctor_set(tree, 0, lean_box(0)); lean_ctor_set(tree, 1, tr_in);\n" ++
  "  lean_object *ic = lean_alloc_ctor(0, 2, 0);\n" ++
  "  lean_ctor_set(ic, 0, lean_box(0)); lean_ctor_set(ic, 1, tree);\n" ++
  "  lean_object *cm = lean_alloc_ctor(0, 2, 0);\n" ++
  "  lean_ctor_set(cm, 0, ic); lean_ctor_set(cm, 1, lean_box(0));\n" ++
  "  lean_object *env = lean_alloc_ctor(0, 1, 0);\n" ++
  "  lean_ctor_set(env, 0, cm);\n" ++
  "  lean_mark_persistent(env);\n" ++
  "  return env;\n" ++
  "}\n\n" ++
  "int main(void) {\n" ++
  "  lean_initialize_runtime_module();\n" ++
  "  lean_object *n_propext = mk_name1(\"propext\", 11ULL);\n" ++
  "  lean_object *n_qsound = mk_name2(\"Quot\", \"sound\", 12ULL);\n" ++
  "  lean_object *n_choice = mk_name2(\"Classical\", \"choice\", 13ULL);\n" ++
  "  lean_object *n_sorry = mk_name1(\"sorryAx\", 14ULL);\n" ++
  "  lean_object *n_redb = mk_name2(\"Lean\", \"ofReduceBool\", 15ULL);\n" ++
  "  lean_object *n_trust = mk_name2(\"Lean\", \"trustCompiler\", 16ULL);\n" ++
  "  lean_object *n_myax = mk_name1(\"MyAxiom\", 17ULL);\n" ++
  "  lean_object *n_qch = mk_name2(\"Quot\", \"choice\", 18ULL);\n" ++
  "  lean_object *n_csnd = mk_name2(\"Classical\", \"sound\", 19ULL);\n" ++
  "  lean_object *n_lprop = mk_name2(\"Lean\", \"propext\", 20ULL);\n" ++
  "  /* 1. Exact std3 whitelist on live persistent libleanshared Name objects */\n" ++
  "  if (lk_ro_name_is_std3_axiom((uint64_t)(uintptr_t)n_propext) != 1u) return 1;\n" ++
  "  if (lk_ro_name_is_std3_axiom((uint64_t)(uintptr_t)n_qsound) != 1u) return 2;\n" ++
  "  if (lk_ro_name_is_std3_axiom((uint64_t)(uintptr_t)n_choice) != 1u) return 3;\n" ++
  "  if (lk_ro_name_is_std3_axiom((uint64_t)(uintptr_t)n_sorry) != 0u) return 4;\n" ++
  "  if (lk_ro_name_is_std3_axiom((uint64_t)(uintptr_t)n_redb) != 0u) return 5;\n" ++
  "  if (lk_ro_name_is_std3_axiom((uint64_t)(uintptr_t)n_trust) != 0u) return 6;\n" ++
  "  if (lk_ro_name_is_std3_axiom((uint64_t)(uintptr_t)n_myax) != 0u) return 7;\n" ++
  "  if (lk_ro_name_is_std3_axiom((uint64_t)(uintptr_t)n_qch) != 0u) return 8;\n" ++
  "  if (lk_ro_name_is_std3_axiom((uint64_t)(uintptr_t)n_csnd) != 0u) return 9;\n" ++
  "  if (lk_ro_name_is_std3_axiom((uint64_t)(uintptr_t)n_lprop) != 0u) return 10;\n" ++
  "  if (lk_ro_name_is_std3_axiom((uint64_t)(uintptr_t)lean_box(0)) != 0u) return 11;\n" ++
  "  if (n_propext->m_rc != 0 || n_qsound->m_rc != 0 || n_choice->m_rc != 0 ||\n" ++
  "      n_sorry->m_rc != 0 || n_redb->m_rc != 0 || n_trust->m_rc != 0) return 12;\n" ++
  "  /* 2. ConstantInfo safety gate & Quot whitelist on live persistent objects */\n" ++
  "  lean_object *n_quot = mk_name1(\"Quot\", 12ULL);\n" ++
  "  lean_object *n_qmk = mk_name2(\"Quot\", \"mk\", 31ULL);\n" ++
  "  lean_object *n_qlift = mk_name2(\"Quot\", \"lift\", 32ULL);\n" ++
  "  lean_object *n_qind = mk_name2(\"Quot\", \"ind\", 33ULL);\n" ++
  "  lean_object *n_badquot = mk_name1(\"BadQuot\", 15ULL);\n" ++
  "  if (lk_ro_name_is_std_quot((uint64_t)(uintptr_t)n_quot) != 1u) return 30;\n" ++
  "  if (lk_ro_name_is_std_quot((uint64_t)(uintptr_t)n_qmk) != 1u) return 31;\n" ++
  "  if (lk_ro_name_is_std_quot((uint64_t)(uintptr_t)n_qlift) != 1u) return 32;\n" ++
  "  if (lk_ro_name_is_std_quot((uint64_t)(uintptr_t)n_qind) != 1u) return 33;\n" ++
  "  if (lk_ro_name_is_std_quot((uint64_t)(uintptr_t)n_badquot) != 0u) return 34;\n" ++
  "  if (lk_ro_name_is_std_quot((uint64_t)(uintptr_t)n_qsound) != 0u) return 35;\n" ++
  "  lean_object *ci_prop = mk_ax_ci(n_propext, 0);\n" ++
  "  lean_object *ci_uprop = mk_ax_ci(n_propext, 1);\n" ++
  "  lean_object *ci_sorry = mk_ax_ci(n_sorry, 0);\n" ++
  "  lean_object *ci_quot = mk_quot_ci(n_quot, LK_QUOT_KIND_TYPE);\n" ++
  "  lean_object *ci_quot_badk = mk_quot_ci(n_quot, LK_QUOT_KIND_CTOR);\n" ++
  "  lean_object *ci_badquot = mk_quot_ci(n_badquot, LK_QUOT_KIND_TYPE);\n" ++
  "  if (lk_ro_cinfo_is_safe_decl((uint64_t)(uintptr_t)ci_prop) != 1u) return 13;\n" ++
  "  if (lk_ro_cinfo_is_safe_decl((uint64_t)(uintptr_t)ci_uprop) != 0u) return 14;\n" ++
  "  if (lk_ro_cinfo_is_safe_decl((uint64_t)(uintptr_t)ci_sorry) != 0u) return 15;\n" ++
  "  if (lk_ro_cinfo_is_safe_decl((uint64_t)(uintptr_t)ci_quot) != 1u) return 36;\n" ++
  "  if (lk_ro_cinfo_is_safe_decl((uint64_t)(uintptr_t)ci_quot_badk) != 0u) return 37;\n" ++
  "  if (lk_ro_cinfo_is_safe_decl((uint64_t)(uintptr_t)ci_badquot) != 0u) return 38;\n" ++
  "  if (ci_prop->m_rc != 0 || ci_sorry->m_rc != 0 || ci_quot->m_rc != 0) return 16;\n" ++
  "  /* 3. Non-vacuous live persistent env + False.elim (fvar x) & BadQuot & child-mask */\n" ++
  "  lean_object *n_false = mk_name1(\"False\", 20ULL);\n" ++
  "  lean_object *n_fe = lean_alloc_ctor(LK_H_NAME_STR, 2, 8);\n" ++
  "  lean_ctor_set(n_fe, 0, n_false);\n" ++
  "  lean_ctor_set(n_fe, 1, lean_mk_string(\"elim\"));\n" ++
  "  lean_ctor_set_uint64(n_fe, sizeof(void *) * 2, 21ULL);\n" ++
  "  lean_mark_persistent(n_fe);\n" ++
  "  lean_object *ci_fe = mk_defn_ci(n_fe, LK_DEF_SAFETY_SAFE);\n" ++
  "  lean_object *sub_f[1] = { mk_ctrie_leaf(n_fe, ci_fe) };\n" ++
  "  lean_object *root_ch[4] = {\n" ++
  "    mk_ctrie_leaf(n_propext, ci_prop),\n" ++
  "    mk_ctrie_leaf(n_quot, ci_quot),\n" ++
  "    mk_ctrie_leaf(n_badquot, ci_badquot),\n" ++
  "    mk_ctrie_inner(n_false, sub_f, 1)\n" ++
  "  };\n" ++
  "  lean_object *env = mk_env(root_ch, 4);\n" ++
  "  uint64_t env_u = (uint64_t)(uintptr_t)env;\n" ++
  "  lean_object *e_fe = lean_alloc_ctor(LK_H_EXPR_CONST, 2, 8);\n" ++
  "  lean_ctor_set(e_fe, 0, n_fe); lean_ctor_set(e_fe, 1, lean_box(0));\n" ++
  "  lean_ctor_set_uint64(e_fe, sizeof(void *) * 2, 0ULL);\n" ++
  "  lean_mark_persistent(e_fe);\n" ++
  "  lean_object *e_quot = lean_alloc_ctor(LK_H_EXPR_CONST, 2, 8);\n" ++
  "  lean_ctor_set(e_quot, 0, n_quot); lean_ctor_set(e_quot, 1, lean_box(0));\n" ++
  "  lean_ctor_set_uint64(e_quot, sizeof(void *) * 2, 0ULL);\n" ++
  "  lean_mark_persistent(e_quot);\n" ++
  "  lean_object *e_badq = lean_alloc_ctor(LK_H_EXPR_CONST, 2, 8);\n" ++
  "  lean_ctor_set(e_badq, 0, n_badquot); lean_ctor_set(e_badq, 1, lean_box(0));\n" ++
  "  lean_ctor_set_uint64(e_badq, sizeof(void *) * 2, 0ULL);\n" ++
  "  lean_mark_persistent(e_badq);\n" ++
  "  lean_object *e_fv_honest = lean_alloc_ctor(LK_H_EXPR_FVAR, 1, 8);\n" ++
  "  lean_ctor_set(e_fv_honest, 0, mk_name1(\"x\", 22ULL));\n" ++
  "  lean_ctor_set_uint64(e_fv_honest, sizeof(void *) * 1, (1ULL << 40));\n" ++
  "  lean_object *e_app_honest = lean_alloc_ctor(LK_H_EXPR_APP, 2, 8);\n" ++
  "  lean_ctor_set(e_app_honest, 0, e_fe); lean_ctor_set(e_app_honest, 1, e_fv_honest);\n" ++
  "  lean_ctor_set_uint64(e_app_honest, sizeof(void *) * 2, (1ULL << 40));\n" ++
  "  lean_mark_persistent(e_app_honest);\n" ++
  "  lean_object *e_fv_corrupt = lean_alloc_ctor(LK_H_EXPR_FVAR, 1, 8);\n" ++
  "  lean_ctor_set(e_fv_corrupt, 0, mk_name1(\"x\", 22ULL));\n" ++
  "  lean_ctor_set_uint64(e_fv_corrupt, sizeof(void *) * 1, 0ULL);\n" ++
  "  lean_object *e_app_corrupt = lean_alloc_ctor(LK_H_EXPR_APP, 2, 8);\n" ++
  "  lean_ctor_set(e_app_corrupt, 0, e_fe); lean_ctor_set(e_app_corrupt, 1, e_fv_corrupt);\n" ++
  "  lean_ctor_set_uint64(e_app_corrupt, sizeof(void *) * 2, 0ULL);\n" ++
  "  lean_mark_persistent(e_app_corrupt);\n" ++
  "  lean_object *e_sort_dirty = lean_alloc_ctor(LK_H_EXPR_SORT, 1, 8);\n" ++
  "  lean_ctor_set(e_sort_dirty, 0, lean_box(0));\n" ++
  "  lean_ctor_set_uint64(e_sort_dirty, sizeof(void *) * 1, (1ULL << 43));\n" ++
  "  lean_object *e_app_dirty_child = lean_alloc_ctor(LK_H_EXPR_APP, 2, 8);\n" ++
  "  lean_ctor_set(e_app_dirty_child, 0, e_fe);\n" ++
  "  lean_ctor_set(e_app_dirty_child, 1, e_sort_dirty);\n" ++
  "  lean_ctor_set_uint64(e_app_dirty_child, sizeof(void *) * 2, 0ULL);\n" ++
  "  lean_mark_persistent(e_app_dirty_child);\n" ++
  "  uint64_t stk[32], vis[32], pairs[128];\n" ++
  "  LkProofGateScratch pg;\n" ++
  "  memset(&pg, 0, sizeof(pg));\n" ++
  "  pg.expr_stk = stk; pg.expr_cap = 32ULL;\n" ++
  "  pg.vis_buf = vis; pg.vis_cap = 32ULL; pg.max_steps = 256ULL;\n" ++
  "  pg.wl.pairs = pairs; pg.wl.cap_pairs = 64ULL; pg.wl.max_steps = 256ULL;\n" ++
  "  /* Positive checks prove env is live & non-vacuous! */\n" ++
  "  if (lk_ro_check_expr_std3(env_u, (uint64_t)(uintptr_t)e_fe, &pg) != 1u) return 40;\n" ++
  "  if (lk_ro_check_expr_std3(env_u, (uint64_t)(uintptr_t)e_quot, &pg) != 1u) return 41;\n" ++
  "  /* Negative checks genuinely exercise proof_o & DFS on live env */\n" ++
  "  if (lk_ro_check_expr_std3(env_u, (uint64_t)(uintptr_t)e_app_honest, &pg) != 0u)\n" ++
  "    return 17;\n" ++
  "  if (lk_ro_check_expr_std3(env_u, (uint64_t)(uintptr_t)e_app_corrupt, &pg) != 0u)\n" ++
  "    return 18;\n" ++
  "  if (lk_ro_check_expr_std3(env_u, (uint64_t)(uintptr_t)e_badq, &pg) != 0u) return 42;\n" ++
  "  if (lk_ro_check_expr_std3(env_u, (uint64_t)(uintptr_t)e_app_dirty_child, &pg) != 0u)\n" ++
  "    return 43;\n" ++
  "  if (env->m_rc != 0 || e_fe->m_rc != 0 || e_app_honest->m_rc != 0 ||\n" ++
  "      e_app_corrupt->m_rc != 0 || e_badq->m_rc != 0) return 19;\n" ++
  "  printf(\"LKWP_ABI_ORACLE_OK\\n\");\n" ++
  "  return 0;\n" ++
  "}\n"

#eval show Lean.CoreM Unit from do
  let sysroot ← resolveLeanSysroot
  let incDir := (← IO.getEnv "LEAN_INCLUDE_DIR").getD (sysroot / "include").toString
  let libDir := (← IO.getEnv "LEAN_LIB_DIR").getD (sysroot / "lib" / "lean").toString
  let cc ← resolveTool "CC" "cc"
  let cxx ← resolveTool "CXX" "c++"
  let hdrs := getC0Headers (← Lean.getEnv)
  let some hGrow := hdrs.get? "c0_growable_alloc.h"
    | throwError "missing live c0_growable_alloc.h header"
  let some hHook := hdrs.get? "lk_accel_hook.h"
    | throwError "missing live lk_accel_hook.h header"
  let some hPg := hdrs.get? "lk_proof_gate.h"
    | throwError "missing live lk_proof_gate.h header"
  let hookCSrc ← match PrintC.ppTModule lkWpHookMod with
    | .ok s => pure s | .error e => throwError "PrintC lkWpHookMod failed: {e}"
  let tmpBase := (← IO.getEnv "TMPDIR").getD "/tmp"
  let stamp ← IO.monoNanosNow
  let dir : System.FilePath := s!"{tmpBase}/lkwp_abi_oracle_{stamp}"
  IO.FS.createDirAll dir
  try
    IO.FS.writeFile (dir / "c0_growable_alloc.h") hGrow
    IO.FS.writeFile (dir / "lk_accel_hook.h") hHook
    IO.FS.writeFile (dir / "lk_proof_gate.h") hPg
    IO.FS.writeFile (dir / "lk_wp_hook.c") hookCSrc
    IO.FS.writeFile (dir / "oracle.c") lkWpAbiOracleSrc
    IO.FS.writeFile (dir / "oracle.cpp") lkWpAbiOracleSrc
    let hookObj := dir / "lk_wp_hook.o"
    let _ ← runCmdChecked cc
      #[ "-std=c99", "-O2", "-Wall", "-Wextra", "-Werror"
       , "-I", dir.toString, "-I", "LeanQbe/T/Runtime"
       , "-c", (dir / "lk_wp_hook.c").toString, "-o", hookObj.toString ]
    let cBin := dir / "oracle_c11"
    let _ ← runCmdChecked cc
      #[ "-std=c11", "-O2", "-I", dir.toString, "-I", incDir
       , (dir / "oracle.c").toString, hookObj.toString
       , "-L", libDir, s!"-Wl,-rpath,{libDir}", "-lleanshared"
       , "-o", cBin.toString ]
    let outC ← runCmdChecked cBin.toString #[]
    if !outC.trimAscii.toString.endsWith "LKWP_ABI_ORACLE_OK" then
      throwError "unexpected C11 ABI oracle output: {outC}"
    let cppBin := dir / "oracle_cpp17"
    let _ ← runCmdChecked cxx
      #[ "-std=c++17", "-O2", "-I", dir.toString, "-I", incDir
       , (dir / "oracle.cpp").toString, hookObj.toString
       , "-L", libDir, s!"-Wl,-rpath,{libDir}", "-lleanshared"
       , "-o", cppBin.toString ]
    let outCpp ← runCmdChecked cppBin.toString #[]
    if !outCpp.trimAscii.toString.endsWith "LKWP_ABI_ORACLE_OK" then
      throwError "unexpected C++17 ABI oracle output: {outCpp}"
  finally
    try IO.FS.removeDirAll dir catch _ => pure ()

/-! ## 3. `WpTrigger` Concrete Witnesses (`runSafeLqb0Wp` & `evalWpLqb0`) -/

private theorem hCopyXorWithin :
    CallSafeWithin (encodeMod0 progCopyXor) sampleInBuf 8 (2 ^ 6) :=
  rfl

/-- Concrete `runSafeLqb0Wp` & `evalWpLqb0` agreement witness on `progCopyXor` (`<= std3`). -/
theorem test_wpTrigger_progCopyXor :
    runSafeLqb0Wp (encodeMod0 progCopyXor) sampleInBuf 8 (2 ^ 6) hCopyXorWithin =
      .ok (4, sampleOutBuf) ∧
    evalWpLqb0 (encodeMod0 progCopyXor) sampleInBuf 8
      (callSafeWithin_to_callSafe hCopyXorWithin) = (4, sampleOutBuf) := by
  refine ⟨nv_progCopyXor_runSafe, ?_⟩
  have h1 := runSafeLqb0Wp_eq_ok_evalWpLqb0 hCopyXorWithin
  rw [show runSafeLqb0Wp (encodeMod0 progCopyXor) sampleInBuf 8 (2 ^ 6) hCopyXorWithin =
    .ok (4, sampleOutBuf) from nv_progCopyXor_runSafe] at h1
  exact (Res.ok.inj h1).symm

/-! ## 4. Closed C0 Proof-Gate & `Wp` Dispatch Test Suite (`lkWpTestMod`) -/

lk_hook_c0! lkWpDrvHelpers "
#include \"c0_growable_alloc.h\"
#include \"lk_proof_gate.h\"

u64 lkwp_bump(u64 *cur, u64 end, u64 bytes) {
  u64 sz = (bytes + 7ULL) & (~7ULL);
  if (*cur + sz > end) {
    return 0ULL;
  }
  u64 p = *cur;
  *cur = p + sz;
  u64 i = 0ULL;
  while (i < sz) {
    *((u8 *)(p + i)) = (u8)0;
    i = i + 1ULL;
  }
  return p;
}

void lkwp_init_hdr(u64 p, u32 tag, u32 num_objs, u32 cs_sz, i32 rc) {
  LkHookObj *h = (LkHookObj *)p;
  h->m_rc = rc;
  h->m_cs_sz = (u16)cs_sz;
  h->m_other = (u8)num_objs;
  h->m_tag = (u8)tag;
}

u64 lkwp_mk_str(u64 *cur, u64 end, u64 w0, u64 w1, u64 len) {
  u64 p = lkwp_bump(cur, end, 32ULL + len + 1ULL);
  lkwp_init_hdr(p, LK_H_TAG_STRING, 0u, 0u, 0);
  LkHookString *s = (LkHookString *)p;
  s->m_size = len + 1ULL;
  s->m_capacity = len + 1ULL;
  s->m_length = len;
  u64 i = 0ULL;
  while (i < len) {
    u64 b = (i < 8ULL) ? ((w0 >> (i * 8ULL)) & 255ULL)
                       : ((w1 >> ((i - 8ULL) * 8ULL)) & 255ULL);
    s->m_data[i] = (u8)b;
    i = i + 1ULL;
  }
  s->m_data[len] = (u8)0;
  return p;
}

u64 lkwp_mk_name_str(u64 *cur, u64 end, u64 parent, u64 str_o, u64 h) {
  u64 p = lkwp_bump(cur, end, 32ULL);
  lkwp_init_hdr(p, LK_H_NAME_STR, 2u, 32u, 0);
  *((u64 *)(p + 8ULL)) = parent;
  *((u64 *)(p + 16ULL)) = str_o;
  *((u64 *)(p + 24ULL)) = h;
  return p;
}

u64 lkwp_mk_name_num(u64 *cur, u64 end, u64 parent, u64 num_nat, u64 h) {
  u64 p = lkwp_bump(cur, end, 32ULL);
  lkwp_init_hdr(p, LK_H_NAME_NUM, 2u, 32u, 0);
  *((u64 *)(p + 8ULL)) = parent;
  *((u64 *)(p + 16ULL)) = num_nat;
  *((u64 *)(p + 24ULL)) = h;
  return p;
}

u64 lkwp_mk_sort_expr(u64 *cur, u64 end, u64 data) {
  u64 ex = lkwp_bump(cur, end, 24ULL);
  lkwp_init_hdr(ex, LK_H_EXPR_SORT, 1u, 24u, 0);
  *((u64 *)(ex + 8ULL)) = 1ULL;
  *((u64 *)(ex + 16ULL)) = data;
  return ex;
}

u64 lkwp_mk_bvar_expr(u64 *cur, u64 end, u64 idx_nat, u64 data) {
  u64 ex = lkwp_bump(cur, end, 24ULL);
  lkwp_init_hdr(ex, LK_H_EXPR_BVAR, 1u, 24u, 0);
  *((u64 *)(ex + 8ULL)) = idx_nat;
  *((u64 *)(ex + 16ULL)) = data;
  return ex;
}

u64 lkwp_mk_fvar_expr(u64 *cur, u64 end, u64 nm_o, u64 data) {
  u64 ex = lkwp_bump(cur, end, 24ULL);
  lkwp_init_hdr(ex, LK_H_EXPR_FVAR, 1u, 24u, 0);
  *((u64 *)(ex + 8ULL)) = nm_o;
  *((u64 *)(ex + 16ULL)) = data;
  return ex;
}

u64 lkwp_mk_mvar_expr(u64 *cur, u64 end, u64 nm_o, u64 data) {
  u64 ex = lkwp_bump(cur, end, 24ULL);
  lkwp_init_hdr(ex, LK_H_EXPR_MVAR, 1u, 24u, 0);
  *((u64 *)(ex + 8ULL)) = nm_o;
  *((u64 *)(ex + 16ULL)) = data;
  return ex;
}

u64 lkwp_mk_nat_expr(u64 *cur, u64 end, u64 nat_o, u64 data) {
  u64 lit = lkwp_bump(cur, end, 16ULL);
  lkwp_init_hdr(lit, LK_H_LIT_NAT, 1u, 16u, 0);
  *((u64 *)(lit + 8ULL)) = nat_o;
  u64 ex = lkwp_bump(cur, end, 24ULL);
  lkwp_init_hdr(ex, LK_H_EXPR_LIT, 1u, 24u, 0);
  *((u64 *)(ex + 8ULL)) = lit;
  *((u64 *)(ex + 16ULL)) = data;
  return ex;
}

u64 lkwp_mk_const_expr(u64 *cur, u64 end, u64 nm_o, u64 data) {
  u64 ex = lkwp_bump(cur, end, 32ULL);
  lkwp_init_hdr(ex, LK_H_EXPR_CONST, 2u, 32u, 0);
  *((u64 *)(ex + 8ULL)) = nm_o;
  *((u64 *)(ex + 16ULL)) = LK_H_LIST_NIL;
  *((u64 *)(ex + 24ULL)) = data;
  return ex;
}

u64 lkwp_mk_app_expr(u64 *cur, u64 end, u64 fn_o, u64 arg_o, u64 data) {
  u64 ex = lkwp_bump(cur, end, 32ULL);
  lkwp_init_hdr(ex, LK_H_EXPR_APP, 2u, 32u, 0);
  *((u64 *)(ex + 8ULL)) = fn_o;
  *((u64 *)(ex + 16ULL)) = arg_o;
  *((u64 *)(ex + 24ULL)) = data;
  return ex;
}

u64 lkwp_mk_lam_expr(u64 *cur, u64 end, u64 tag, u64 bty, u64 body) {
  u64 ex = lkwp_bump(cur, end, 40ULL);
  lkwp_init_hdr(ex, (u32)tag, 3u, 40u, 0);
  *((u64 *)(ex + 8ULL)) = LK_H_NAME_ANON;
  *((u64 *)(ex + 16ULL)) = bty;
  *((u64 *)(ex + 24ULL)) = body;
  *((u64 *)(ex + 32ULL)) = 0ULL;
  return ex;
}

u64 lkwp_mk_let_expr(u64 *cur, u64 end, u64 ty, u64 val, u64 body) {
  u64 ex = lkwp_bump(cur, end, 48ULL);
  lkwp_init_hdr(ex, LK_H_EXPR_LETE, 4u, 48u, 0);
  *((u64 *)(ex + 8ULL)) = LK_H_NAME_ANON;
  *((u64 *)(ex + 16ULL)) = ty;
  *((u64 *)(ex + 24ULL)) = val;
  *((u64 *)(ex + 32ULL)) = body;
  *((u64 *)(ex + 40ULL)) = 0ULL;
  return ex;
}

u64 lkwp_mk_mdata_expr(u64 *cur, u64 end, u64 sub) {
  u64 ex = lkwp_bump(cur, end, 32ULL);
  lkwp_init_hdr(ex, LK_H_EXPR_MDATA, 2u, 32u, 0);
  *((u64 *)(ex + 8ULL)) = LK_H_LIST_NIL;
  *((u64 *)(ex + 16ULL)) = sub;
  *((u64 *)(ex + 24ULL)) = 0ULL;
  return ex;
}

u64 lkwp_mk_proj_expr(u64 *cur, u64 end, u64 tnm, u64 sub) {
  u64 ex = lkwp_bump(cur, end, 40ULL);
  lkwp_init_hdr(ex, LK_H_EXPR_PROJ, 3u, 40u, 0);
  *((u64 *)(ex + 8ULL)) = tnm;
  *((u64 *)(ex + 16ULL)) = 1ULL;
  *((u64 *)(ex + 24ULL)) = sub;
  *((u64 *)(ex + 32ULL)) = 0ULL;
  return ex;
}

u64 lkwp_mk_cval(u64 *cur, u64 end, u64 nm, u64 ty_ex) {
  u64 cv = lkwp_bump(cur, end, 32ULL);
  lkwp_init_hdr(cv, 0u, 3u, 32u, 0);
  *((u64 *)(cv + 8ULL)) = nm;
  *((u64 *)(cv + 16ULL)) = LK_H_LIST_NIL;
  *((u64 *)(cv + 24ULL)) = ty_ex;
  return cv;
}

u64 lkwp_mk_axiom_ci(u64 *cur, u64 end, u64 cv, u32 is_unsafe) {
  u64 av = lkwp_bump(cur, end, 24ULL);
  lkwp_init_hdr(av, 0u, 1u, 24u, 0);
  *((u64 *)(av + 8ULL)) = cv;
  *((u8 *)(av + 8ULL + (u64)LK_AXIOM_IS_UNSAFE_OFF)) = (u8)is_unsafe;
  u64 ci = lkwp_bump(cur, end, 16ULL);
  lkwp_init_hdr(ci, LK_CINFO_AXIOM, 1u, 16u, 0);
  *((u64 *)(ci + 8ULL)) = av;
  return ci;
}

u64 lkwp_mk_thm_ci(u64 *cur, u64 end, u64 cv, u64 val_ex) {
  u64 tv = lkwp_bump(cur, end, 32ULL);
  lkwp_init_hdr(tv, 0u, 3u, 32u, 0);
  *((u64 *)(tv + 8ULL)) = cv;
  *((u64 *)(tv + 16ULL)) = val_ex;
  *((u64 *)(tv + 24ULL)) = LK_H_LIST_NIL;
  u64 ci = lkwp_bump(cur, end, 16ULL);
  lkwp_init_hdr(ci, LK_CINFO_THM, 1u, 16u, 0);
  *((u64 *)(ci + 8ULL)) = tv;
  return ci;
}

u64 lkwp_mk_defn_ci(u64 *cur, u64 end, u64 cv, u64 val_ex, u32 safety) {
  u64 dv = lkwp_bump(cur, end, 48ULL);
  lkwp_init_hdr(dv, 0u, 4u, 48u, 0);
  *((u64 *)(dv + 8ULL)) = cv;
  *((u64 *)(dv + 16ULL)) = val_ex;
  *((u64 *)(dv + 24ULL)) = 1ULL;
  *((u64 *)(dv + 32ULL)) = LK_H_LIST_NIL;
  *((u8 *)(dv + 8ULL + (u64)LK_DEFN_SAFETY_OFF)) = (u8)safety;
  u64 ci = lkwp_bump(cur, end, 16ULL);
  lkwp_init_hdr(ci, LK_CINFO_DEFN, 1u, 16u, 0);
  *((u64 *)(ci + 8ULL)) = dv;
  return ci;
}

u64 lkwp_mk_opaque_ci(u64 *cur, u64 end, u64 cv, u64 val_ex) {
  u64 ov = lkwp_bump(cur, end, 40ULL);
  lkwp_init_hdr(ov, 0u, 3u, 40u, 0);
  *((u64 *)(ov + 8ULL)) = cv;
  *((u64 *)(ov + 16ULL)) = val_ex;
  *((u64 *)(ov + 24ULL)) = LK_H_LIST_NIL;
  u64 ci = lkwp_bump(cur, end, 16ULL);
  lkwp_init_hdr(ci, LK_CINFO_OPAQUE, 1u, 16u, 0);
  *((u64 *)(ci + 8ULL)) = ov;
  return ci;
}

u64 lkwp_mk_list_cons(u64 *cur, u64 end, u64 hd, u64 tl) {
  u64 c = lkwp_bump(cur, end, 24ULL);
  lkwp_init_hdr(c, LK_H_LIST_CONS, 2u, 24u, 0);
  *((u64 *)(c + 8ULL)) = hd;
  *((u64 *)(c + 16ULL)) = tl;
  return c;
}

void lkwp_set_cval_lps(u64 cv, u64 lps_l) {
  *((u64 *)(cv + 16ULL)) = lps_l;
}

void lkwp_set_induct_lists(u64 ind_ci, u64 all_l, u64 ctors_l) {
  u64 iv = *((u64 *)(ind_ci + 8ULL));
  *((u64 *)(iv + 32ULL)) = all_l;
  *((u64 *)(iv + 40ULL)) = ctors_l;
}

void lkwp_set_rec_all(u64 rec_ci, u64 all_l) {
  u64 rv = *((u64 *)(rec_ci + 8ULL));
  *((u64 *)(rv + 16ULL)) = all_l;
}

u64 lkwp_mk_quot_ci(u64 *cur, u64 end, u64 cv, u32 kind) {
  u64 qv = lkwp_bump(cur, end, 24ULL);
  lkwp_init_hdr(qv, 0u, 1u, 24u, 0);
  *((u64 *)(qv + 8ULL)) = cv;
  *((u8 *)(qv + 8ULL + (u64)LK_QUOTVAL_KIND_OFF)) = (u8)kind;
  u64 ci = lkwp_bump(cur, end, 16ULL);
  lkwp_init_hdr(ci, LK_CINFO_QUOT, 1u, 16u, 0);
  *((u64 *)(ci + 8ULL)) = qv;
  return ci;
}

u64 lkwp_mk_induct_ci(u64 *cur, u64 end, u64 cv, u32 is_unsafe) {
  u64 iv = lkwp_bump(cur, end, 64ULL);
  lkwp_init_hdr(iv, 0u, 6u, 64u, 0);
  *((u64 *)(iv + 8ULL)) = cv;
  *((u64 *)(iv + 16ULL)) = 1ULL;
  *((u64 *)(iv + 24ULL)) = 1ULL;
  *((u64 *)(iv + 32ULL)) = LK_H_LIST_NIL;
  *((u64 *)(iv + 40ULL)) = LK_H_LIST_NIL;
  *((u64 *)(iv + 48ULL)) = 1ULL;
  *((u8 *)(iv + 8ULL + (u64)LK_INDUCT_IS_UNSAFE_OFF)) = (u8)is_unsafe;
  u64 ci = lkwp_bump(cur, end, 16ULL);
  lkwp_init_hdr(ci, LK_CINFO_INDUCT, 1u, 16u, 0);
  *((u64 *)(ci + 8ULL)) = iv;
  return ci;
}

u64 lkwp_mk_ctor_ci(u64 *cur, u64 end, u64 cv, u64 ind_nm, u32 is_unsafe) {
  u64 rv = lkwp_bump(cur, end, 56ULL);
  lkwp_init_hdr(rv, 0u, 5u, 56u, 0);
  *((u64 *)(rv + 8ULL)) = cv;
  *((u64 *)(rv + 16ULL)) = ind_nm;
  *((u64 *)(rv + 24ULL)) = 1ULL;
  *((u64 *)(rv + 32ULL)) = 1ULL;
  *((u64 *)(rv + 40ULL)) = 1ULL;
  *((u8 *)(rv + 8ULL + (u64)LK_CTOR_IS_UNSAFE_OFF)) = (u8)is_unsafe;
  u64 ci = lkwp_bump(cur, end, 16ULL);
  lkwp_init_hdr(ci, LK_CINFO_CTOR, 1u, 16u, 0);
  *((u64 *)(ci + 8ULL)) = rv;
  return ci;
}

u64 lkwp_mk_rec_ci(u64 *cur, u64 end, u64 cv, u64 rule_nm, u64 rhs_ex, u32 is_unsafe) {
  u64 rule = lkwp_bump(cur, end, 32ULL);
  lkwp_init_hdr(rule, 0u, 3u, 32u, 0);
  *((u64 *)(rule + 8ULL)) = rule_nm;
  *((u64 *)(rule + 16ULL)) = 1ULL;
  *((u64 *)(rule + 24ULL)) = rhs_ex;
  u64 rlist = lkwp_bump(cur, end, 24ULL);
  lkwp_init_hdr(rlist, LK_H_LIST_CONS, 2u, 24u, 0);
  *((u64 *)(rlist + 8ULL)) = rule;
  *((u64 *)(rlist + 16ULL)) = LK_H_LIST_NIL;
  u64 rv = lkwp_bump(cur, end, 72ULL);
  lkwp_init_hdr(rv, 0u, 7u, 72u, 0);
  *((u64 *)(rv + 8ULL)) = cv;
  *((u64 *)(rv + 16ULL)) = LK_H_LIST_NIL;
  *((u64 *)(rv + 24ULL)) = 1ULL;
  *((u64 *)(rv + 32ULL)) = 1ULL;
  *((u64 *)(rv + 40ULL)) = 1ULL;
  *((u64 *)(rv + 48ULL)) = 1ULL;
  *((u64 *)(rv + 56ULL)) = rlist;
  *((u8 *)(rv + 8ULL + (u64)LK_REC_IS_UNSAFE_OFF)) = (u8)is_unsafe;
  u64 ci = lkwp_bump(cur, end, 16ULL);
  lkwp_init_hdr(ci, LK_CINFO_REC, 1u, 16u, 0);
  *((u64 *)(ci + 8ULL)) = rv;
  return ci;
}

u64 lkwp_mk_ctrie_leaf(u64 *cur, u64 end, u64 nm, u64 ci) {
  u64 lf = lkwp_bump(cur, end, 24ULL);
  lkwp_init_hdr(lf, LK_H_CTRIE_LEAF, 2u, 24u, 0);
  *((u64 *)(lf + 8ULL)) = nm;
  *((u64 *)(lf + 16ULL)) = ci;
  return lf;
}

u64 lkwp_mk_ctrie_inner(u64 *cur, u64 end, u64 prefix, u64 *children, u64 n_ch) {
  u64 ca = lkwp_bump(cur, end, 24ULL + n_ch * 8ULL);
  lkwp_init_hdr(ca, LK_H_TAG_ARRAY, 0u, 0u, 0);
  LkHookArray *carr = (LkHookArray *)ca;
  carr->m_size = n_ch;
  carr->m_capacity = n_ch;
  u64 i = 0ULL;
  while (i < n_ch) {
    carr->m_data[i] = children[i];
    i = i + 1ULL;
  }
  u64 tr_in = lkwp_bump(cur, end, 24ULL);
  lkwp_init_hdr(tr_in, LK_H_CTRIE_INNER, 2u, 24u, 0);
  *((u64 *)(tr_in + 8ULL)) = prefix;
  *((u64 *)(tr_in + 16ULL)) = ca;
  return tr_in;
}

u64 lkwp_mk_ctrie_node(u64 *cur, u64 end, u64 prefix, u64 val_ci, u64 *children, u64 n_ch) {
  u64 ca = lkwp_bump(cur, end, 24ULL + n_ch * 8ULL);
  lkwp_init_hdr(ca, LK_H_TAG_ARRAY, 0u, 0u, 0);
  LkHookArray *carr = (LkHookArray *)ca;
  carr->m_size = n_ch;
  carr->m_capacity = n_ch;
  u64 i = 0ULL;
  while (i < n_ch) {
    carr->m_data[i] = children[i];
    i = i + 1ULL;
  }
  u64 tr_nd = lkwp_bump(cur, end, 32ULL);
  lkwp_init_hdr(tr_nd, LK_H_CTRIE_NODE, 3u, 32u, 0);
  *((u64 *)(tr_nd + 8ULL)) = prefix;
  *((u64 *)(tr_nd + 16ULL)) = val_ci;
  *((u64 *)(tr_nd + 24ULL)) = ca;
  return tr_nd;
}

u64 lkwp_mk_env_nodes(u64 *cur, u64 end, u64 *nodes, u64 n_nodes, u32 lazy_unforced) {
  u64 tree = 0ULL;
  if (lazy_unforced != 0u) {
    u64 th = lkwp_bump(cur, end, 24ULL);
    lkwp_init_hdr(th, LK_H_TAG_THUNK, 0u, 0u, 0);
    LkHookThunk *tp = (LkHookThunk *)th;
    tp->m_value = 0ULL;
    tp->m_closure = 1ULL;
    tree = lkwp_bump(cur, end, 32ULL);
    lkwp_init_hdr(tree, LK_H_ITREE_LAZY, 3u, 32u, 0);
    *((u64 *)(tree + 8ULL)) = LK_H_NAME_ANON;
    *((u64 *)(tree + 16ULL)) = LK_H_OPT_NONE;
    *((u64 *)(tree + 24ULL)) = th;
  } else {
    u64 tr_in = lkwp_mk_ctrie_inner(cur, end, LK_H_NAME_ANON, nodes, n_nodes);
    tree = lkwp_bump(cur, end, 24ULL);
    lkwp_init_hdr(tree, LK_H_ITREE_MOD, 2u, 24u, 0);
    *((u64 *)(tree + 8ULL)) = LK_H_NAME_ANON;
    *((u64 *)(tree + 16ULL)) = tr_in;
  }
  u64 iconsts = lkwp_bump(cur, end, 24ULL);
  lkwp_init_hdr(iconsts, 0u, 2u, 24u, 0);
  *((u64 *)(iconsts + 8ULL)) = 1ULL;
  *((u64 *)(iconsts + 16ULL)) = tree;
  u64 cmap = lkwp_bump(cur, end, 24ULL);
  lkwp_init_hdr(cmap, 0u, 2u, 24u, 0);
  *((u64 *)(cmap + 8ULL)) = iconsts;
  *((u64 *)(cmap + 16ULL)) = 1ULL;
  u64 env = lkwp_bump(cur, end, 16ULL);
  lkwp_init_hdr(env, 0u, 1u, 16u, 0);
  *((u64 *)(env + 8ULL)) = cmap;
  return env;
}

LkProofGateScratch *lkwp_mk_pg(u64 *cur, u64 end, u64 expr_cap, u64 vis_cap, u64 max_steps) {
  LkProofGateScratch *pg = (LkProofGateScratch *)lkwp_bump(cur, end, 80ULL);
  pg->expr_stk = (u64 *)lkwp_bump(cur, end, expr_cap * 8ULL);
  pg->expr_cap = expr_cap;
  pg->expr_sp = 0ULL;
  pg->vis_buf = (u64 *)lkwp_bump(cur, end, vis_cap * 8ULL);
  pg->vis_cap = vis_cap;
  pg->vis_len = 0ULL;
  pg->max_steps = max_steps;
  pg->wl.pairs = (u64 *)lkwp_bump(cur, end, 128ULL * 16ULL);
  pg->wl.cap_pairs = 128ULL;
  pg->wl.max_steps = 4096ULL;
  return pg;
}
"

lk_hook_c0! lkWpDrvGate "
#include \"c0_growable_alloc.h\"
#include \"lk_proof_gate.h\"

extern u64 lkwp_bump(u64 *cur, u64 end, u64 bytes);
extern u64 lkwp_mk_str(u64 *cur, u64 end, u64 w0, u64 w1, u64 len);
extern u64 lkwp_mk_name_str(u64 *cur, u64 end, u64 parent, u64 str_o, u64 h);
extern u64 lkwp_mk_name_num(u64 *cur, u64 end, u64 parent, u64 num_nat, u64 h);
extern u64 lkwp_mk_sort_expr(u64 *cur, u64 end, u64 data);
extern u64 lkwp_mk_bvar_expr(u64 *cur, u64 end, u64 idx_nat, u64 data);
extern u64 lkwp_mk_fvar_expr(u64 *cur, u64 end, u64 nm_o, u64 data);
extern u64 lkwp_mk_mvar_expr(u64 *cur, u64 end, u64 nm_o, u64 data);
extern u64 lkwp_mk_nat_expr(u64 *cur, u64 end, u64 nat_o, u64 data);
extern u64 lkwp_mk_const_expr(u64 *cur, u64 end, u64 nm_o, u64 data);
extern u64 lkwp_mk_app_expr(u64 *cur, u64 end, u64 fn_o, u64 arg_o, u64 data);
extern u64 lkwp_mk_lam_expr(u64 *cur, u64 end, u64 tag, u64 bty, u64 body);
extern u64 lkwp_mk_let_expr(u64 *cur, u64 end, u64 ty, u64 val, u64 body);
extern u64 lkwp_mk_mdata_expr(u64 *cur, u64 end, u64 sub);
extern u64 lkwp_mk_proj_expr(u64 *cur, u64 end, u64 tnm, u64 sub);
extern u64 lkwp_mk_list_cons(u64 *cur, u64 end, u64 hd, u64 tl);
extern void lkwp_set_cval_lps(u64 cv, u64 lps_l);
extern void lkwp_set_induct_lists(u64 ind_ci, u64 all_l, u64 ctors_l);
extern void lkwp_set_rec_all(u64 rec_ci, u64 all_l);
extern u64 lkwp_mk_cval(u64 *cur, u64 end, u64 nm, u64 ty_ex);
extern u64 lkwp_mk_axiom_ci(u64 *cur, u64 end, u64 cv, u32 is_unsafe);
extern u64 lkwp_mk_thm_ci(u64 *cur, u64 end, u64 cv, u64 val_ex);
extern u64 lkwp_mk_defn_ci(u64 *cur, u64 end, u64 cv, u64 val_ex, u32 safety);
extern u64 lkwp_mk_opaque_ci(u64 *cur, u64 end, u64 cv, u64 val_ex);
extern u64 lkwp_mk_quot_ci(u64 *cur, u64 end, u64 cv, u32 kind);
extern u64 lkwp_mk_induct_ci(u64 *cur, u64 end, u64 cv, u32 is_unsafe);
extern u64 lkwp_mk_ctor_ci(u64 *cur, u64 end, u64 cv, u64 ind_nm, u32 is_unsafe);
extern u64 lkwp_mk_rec_ci(u64 *cur, u64 end, u64 cv, u64 rule_nm, u64 rhs_ex, u32 is_unsafe);
extern u64 lkwp_mk_ctrie_leaf(u64 *cur, u64 end, u64 nm, u64 ci);
extern u64 lkwp_mk_ctrie_inner(u64 *cur, u64 end, u64 prefix, u64 *children, u64 n_ch);
extern u64 lkwp_mk_ctrie_node(
    u64 *cur, u64 end, u64 prefix, u64 val_ci, u64 *children, u64 n_ch);
extern u64 lkwp_mk_env_nodes(u64 *cur, u64 end, u64 *nodes, u64 n_nodes, u32 lazy_unforced);
extern LkProofGateScratch *lkwp_mk_pg(
    u64 *cur, u64 end, u64 expr_cap, u64 vis_cap, u64 max_steps);
extern u32 lk_ro_name_is_std3_axiom(u64 nm_o);
extern u32 lk_ro_name_is_std_quot(u64 nm_o);
extern u32 lk_ro_cinfo_is_safe_decl(u64 ci_o);
extern u32 lk_ro_check_expr_std3(u64 env, u64 proof_o, LkProofGateScratch *sc);

u64 lkwp_test_std3_names_and_cinfo(u64 arena, u64 arena_len) {
  u64 cur = arena;
  u64 end = arena + arena_len;
  u64 s_prop = lkwp_mk_str(&cur, end, 0x00747865706F7270ULL, 0ULL, 7ULL);
  u64 s_quot = lkwp_mk_str(&cur, end, 0x746F7551ULL, 0ULL, 4ULL);
  u64 s_snd = lkwp_mk_str(&cur, end, 0x646E756F73ULL, 0ULL, 5ULL);
  u64 s_clas = lkwp_mk_str(&cur, end, 0x6163697373616C43ULL, 0x6CULL, 9ULL);
  u64 s_chc = lkwp_mk_str(&cur, end, 0x6563696F6863ULL, 0ULL, 6ULL);
  u64 s_sorry = lkwp_mk_str(&cur, end, 0x78417972726F73ULL, 0ULL, 7ULL);
  u64 s_lean = lkwp_mk_str(&cur, end, 0x6E61654CULL, 0ULL, 4ULL);
  u64 s_redb = lkwp_mk_str(&cur, end, 0x656375646552666FULL, 0x6C6F6F42ULL, 12ULL);
  u64 s_trust = lkwp_mk_str(&cur, end, 0x6D6F437473757274ULL, 0x72656C6970ULL, 13ULL);
  u64 s_myax = lkwp_mk_str(&cur, end, 0x7841794DULL, 0ULL, 4ULL);
  u64 nm_prop = lkwp_mk_name_str(&cur, end, LK_H_NAME_ANON, s_prop, 11ULL);
  u64 nm_quot = lkwp_mk_name_str(&cur, end, LK_H_NAME_ANON, s_quot, 12ULL);
  u64 nm_qsound = lkwp_mk_name_str(&cur, end, nm_quot, s_snd, 13ULL);
  u64 nm_clas = lkwp_mk_name_str(&cur, end, LK_H_NAME_ANON, s_clas, 14ULL);
  u64 nm_choice = lkwp_mk_name_str(&cur, end, nm_clas, s_chc, 15ULL);
  u64 nm_sorry = lkwp_mk_name_str(&cur, end, LK_H_NAME_ANON, s_sorry, 16ULL);
  u64 nm_lean = lkwp_mk_name_str(&cur, end, LK_H_NAME_ANON, s_lean, 17ULL);
  u64 nm_redb = lkwp_mk_name_str(&cur, end, nm_lean, s_redb, 18ULL);
  u64 nm_trust = lkwp_mk_name_str(&cur, end, nm_lean, s_trust, 19ULL);
  u64 nm_myax = lkwp_mk_name_str(&cur, end, LK_H_NAME_ANON, s_myax, 20ULL);
  u64 nm_qch = lkwp_mk_name_str(&cur, end, nm_quot, s_chc, 21ULL);
  u64 nm_csnd = lkwp_mk_name_str(&cur, end, nm_clas, s_snd, 22ULL);
  u64 nm_lprop = lkwp_mk_name_str(&cur, end, nm_lean, s_prop, 23ULL);
  u64 nm_num = lkwp_mk_name_num(&cur, end, nm_quot, 1ULL, 24ULL);
  /* 1. Exact std3 whitelist */
  if (lk_ro_name_is_std3_axiom(nm_prop) != 1u) { return 101ULL; }
  if (lk_ro_name_is_std3_axiom(nm_qsound) != 1u) { return 102ULL; }
  if (lk_ro_name_is_std3_axiom(nm_choice) != 1u) { return 103ULL; }
  if (lk_ro_name_is_std3_axiom(nm_sorry) != 0u) { return 104ULL; }
  if (lk_ro_name_is_std3_axiom(nm_redb) != 0u) { return 105ULL; }
  if (lk_ro_name_is_std3_axiom(nm_trust) != 0u) { return 106ULL; }
  if (lk_ro_name_is_std3_axiom(nm_myax) != 0u) { return 107ULL; }
  if (lk_ro_name_is_std3_axiom(nm_qch) != 0u) { return 108ULL; }
  if (lk_ro_name_is_std3_axiom(nm_csnd) != 0u) { return 109ULL; }
  if (lk_ro_name_is_std3_axiom(nm_lprop) != 0u) { return 110ULL; }
  if (lk_ro_name_is_std3_axiom(nm_num) != 0u) { return 111ULL; }
  if (lk_ro_name_is_std3_axiom(LK_H_NAME_ANON) != 0u) { return 112ULL; }
  /* 2. ConstantInfo safety check across all 8 tags */
  u64 ty0 = lkwp_mk_sort_expr(&cur, end, 0ULL);
  u64 cv_prop = lkwp_mk_cval(&cur, end, nm_prop, ty0);
  u64 cv_qsound = lkwp_mk_cval(&cur, end, nm_qsound, ty0);
  u64 cv_choice = lkwp_mk_cval(&cur, end, nm_choice, ty0);
  u64 cv_sorry = lkwp_mk_cval(&cur, end, nm_sorry, ty0);
  u64 cv_redb = lkwp_mk_cval(&cur, end, nm_redb, ty0);
  u64 cv_trust = lkwp_mk_cval(&cur, end, nm_trust, ty0);
  u64 cv_myax = lkwp_mk_cval(&cur, end, nm_myax, ty0);
  if (lk_ro_cinfo_is_safe_decl(lkwp_mk_axiom_ci(&cur, end, cv_prop, 0u)) != 1u) { return 120ULL; }
  if (lk_ro_cinfo_is_safe_decl(lkwp_mk_axiom_ci(&cur, end, cv_qsound, 0u)) != 1u) { return 121ULL; }
  if (lk_ro_cinfo_is_safe_decl(lkwp_mk_axiom_ci(&cur, end, cv_choice, 0u)) != 1u) { return 122ULL; }
  if (lk_ro_cinfo_is_safe_decl(lkwp_mk_axiom_ci(&cur, end, cv_prop, 1u)) != 0u) { return 123ULL; }
  if (lk_ro_cinfo_is_safe_decl(lkwp_mk_axiom_ci(&cur, end, cv_sorry, 0u)) != 0u) { return 124ULL; }
  if (lk_ro_cinfo_is_safe_decl(lkwp_mk_axiom_ci(&cur, end, cv_redb, 0u)) != 0u) { return 125ULL; }
  if (lk_ro_cinfo_is_safe_decl(lkwp_mk_axiom_ci(&cur, end, cv_trust, 0u)) != 0u) { return 126ULL; }
  if (lk_ro_cinfo_is_safe_decl(lkwp_mk_defn_ci(&cur, end, cv_myax, ty0, LK_DEF_SAFETY_SAFE)) !=
      1u) {
    return 127ULL;
  }
  if (lk_ro_cinfo_is_safe_decl(lkwp_mk_defn_ci(&cur, end, cv_myax, ty0, LK_DEF_SAFETY_UNSAFE)) !=
      0u) {
    return 128ULL;
  }
  if (lk_ro_cinfo_is_safe_decl(lkwp_mk_defn_ci(&cur, end, cv_myax, ty0, LK_DEF_SAFETY_PARTIAL)) !=
      0u) {
    return 129ULL;
  }
  if (lk_ro_cinfo_is_safe_decl(lkwp_mk_thm_ci(&cur, end, cv_myax, ty0)) != 1u) { return 130ULL; }
  if (lk_ro_cinfo_is_safe_decl(lkwp_mk_opaque_ci(&cur, end, cv_myax, ty0)) != 0u) { return 131ULL; }
  /* Quot whitelist & QuotVal.kind exact matching */
  u64 nm_qmk = lkwp_mk_name_str(&cur, end, nm_quot,
    lkwp_mk_str(&cur, end, 0x6B6DULL, 0ULL, 2ULL), 25ULL);
  u64 nm_qlift = lkwp_mk_name_str(&cur, end, nm_quot,
    lkwp_mk_str(&cur, end, 0x7466696CULL, 0ULL, 4ULL), 26ULL);
  u64 nm_qind = lkwp_mk_name_str(&cur, end, nm_quot,
    lkwp_mk_str(&cur, end, 0x646E69ULL, 0ULL, 3ULL), 27ULL);
  u64 nm_badq = lkwp_mk_name_str(&cur, end, LK_H_NAME_ANON,
    lkwp_mk_str(&cur, end, 0x746F7551646142ULL, 0ULL, 7ULL), 28ULL);
  if (lk_ro_name_is_std_quot(nm_quot) != 1u) { return 140ULL; }
  if (lk_ro_name_is_std_quot(nm_qmk) != 1u) { return 141ULL; }
  if (lk_ro_name_is_std_quot(nm_qlift) != 1u) { return 142ULL; }
  if (lk_ro_name_is_std_quot(nm_qind) != 1u) { return 143ULL; }
  if (lk_ro_name_is_std_quot(nm_badq) != 0u) { return 144ULL; }
  if (lk_ro_name_is_std_quot(nm_qsound) != 0u) { return 145ULL; }
  if (lk_ro_name_is_std_quot(nm_num) != 0u) { return 146ULL; }
  if (lk_ro_name_is_std_quot(LK_H_NAME_ANON) != 0u) { return 147ULL; }
  u64 cv_quot = lkwp_mk_cval(&cur, end, nm_quot, ty0);
  u64 cv_qmk = lkwp_mk_cval(&cur, end, nm_qmk, ty0);
  u64 cv_qlift = lkwp_mk_cval(&cur, end, nm_qlift, ty0);
  u64 cv_qind = lkwp_mk_cval(&cur, end, nm_qind, ty0);
  u64 cv_badq = lkwp_mk_cval(&cur, end, nm_badq, ty0);
  if (lk_ro_cinfo_is_safe_decl(lkwp_mk_quot_ci(&cur, end, cv_quot, LK_QUOT_KIND_TYPE)) != 1u) {
    return 132ULL;
  }
  if (lk_ro_cinfo_is_safe_decl(lkwp_mk_quot_ci(&cur, end, cv_qmk, LK_QUOT_KIND_CTOR)) != 1u) {
    return 148ULL;
  }
  if (lk_ro_cinfo_is_safe_decl(lkwp_mk_quot_ci(&cur, end, cv_qlift, LK_QUOT_KIND_LIFT)) != 1u) {
    return 149ULL;
  }
  if (lk_ro_cinfo_is_safe_decl(lkwp_mk_quot_ci(&cur, end, cv_qind, LK_QUOT_KIND_IND)) != 1u) {
    return 150ULL;
  }
  if (lk_ro_cinfo_is_safe_decl(lkwp_mk_quot_ci(&cur, end, cv_quot, LK_QUOT_KIND_CTOR)) != 0u) {
    return 151ULL;
  }
  if (lk_ro_cinfo_is_safe_decl(lkwp_mk_quot_ci(&cur, end, cv_qmk, LK_QUOT_KIND_TYPE)) != 0u) {
    return 152ULL;
  }
  if (lk_ro_cinfo_is_safe_decl(lkwp_mk_quot_ci(&cur, end, cv_badq, LK_QUOT_KIND_TYPE)) != 0u) {
    return 153ULL;
  }
  if (lk_ro_cinfo_is_safe_decl(lkwp_mk_quot_ci(&cur, end, cv_myax, LK_QUOT_KIND_TYPE)) != 0u) {
    return 154ULL;
  }
  if (lk_ro_cinfo_is_safe_decl(lkwp_mk_induct_ci(&cur, end, cv_myax, 0u)) != 1u) { return 133ULL; }
  if (lk_ro_cinfo_is_safe_decl(lkwp_mk_induct_ci(&cur, end, cv_myax, 1u)) != 0u) { return 134ULL; }
  if (lk_ro_cinfo_is_safe_decl(lkwp_mk_ctor_ci(&cur, end, cv_myax, nm_myax, 0u)) != 1u) {
    return 135ULL;
  }
  if (lk_ro_cinfo_is_safe_decl(lkwp_mk_ctor_ci(&cur, end, cv_myax, nm_myax, 1u)) != 0u) {
    return 136ULL;
  }
  if (lk_ro_cinfo_is_safe_decl(lkwp_mk_rec_ci(&cur, end, cv_myax, nm_myax, ty0, 0u)) != 1u) {
    return 137ULL;
  }
  if (lk_ro_cinfo_is_safe_decl(lkwp_mk_rec_ci(&cur, end, cv_myax, nm_myax, ty0, 1u)) != 0u) {
    return 138ULL;
  }
  return 0ULL;
}

u64 lkwp_test_proof_gate_dfs(u64 arena, u64 arena_len) {
  u64 cur = arena;
  u64 end = arena + arena_len;
  LkProofGateScratch *pg = lkwp_mk_pg(&cur, end, 64ULL, 64ULL, 2048ULL);
  u64 ty0 = lkwp_mk_sort_expr(&cur, end, 0ULL);
  /* Names */
  u64 nm_prop = lkwp_mk_name_str(&cur, end, LK_H_NAME_ANON,
    lkwp_mk_str(&cur, end, 0x00747865706F7270ULL, 0ULL, 7ULL), 101ULL);
  u64 nm_quot = lkwp_mk_name_str(&cur, end, LK_H_NAME_ANON,
    lkwp_mk_str(&cur, end, 0x746F7551ULL, 0ULL, 4ULL), 102ULL);
  u64 nm_qsound = lkwp_mk_name_str(&cur, end, nm_quot,
    lkwp_mk_str(&cur, end, 0x646E756F73ULL, 0ULL, 5ULL), 103ULL);
  u64 nm_clas = lkwp_mk_name_str(&cur, end, LK_H_NAME_ANON,
    lkwp_mk_str(&cur, end, 0x6163697373616C43ULL, 0x6CULL, 9ULL), 104ULL);
  u64 nm_choice = lkwp_mk_name_str(&cur, end, nm_clas,
    lkwp_mk_str(&cur, end, 0x6563696F6863ULL, 0ULL, 6ULL), 105ULL);
  u64 nm_sorry = lkwp_mk_name_str(&cur, end, LK_H_NAME_ANON,
    lkwp_mk_str(&cur, end, 0x78417972726F73ULL, 0ULL, 7ULL), 106ULL);
  u64 nm_lean = lkwp_mk_name_str(&cur, end, LK_H_NAME_ANON,
    lkwp_mk_str(&cur, end, 0x6E61654CULL, 0ULL, 4ULL), 107ULL);
  u64 nm_redb = lkwp_mk_name_str(&cur, end, nm_lean,
    lkwp_mk_str(&cur, end, 0x656375646552666FULL, 0x6C6F6F42ULL, 12ULL), 108ULL);
  u64 nm_trust = lkwp_mk_name_str(&cur, end, nm_lean,
    lkwp_mk_str(&cur, end, 0x6D6F437473757274ULL, 0x72656C6970ULL, 13ULL), 109ULL);
  u64 nm_myax = lkwp_mk_name_str(&cur, end, LK_H_NAME_ANON,
    lkwp_mk_str(&cur, end, 0x7841794DULL, 0ULL, 4ULL), 110ULL);
  u64 nm_thm_ok = lkwp_mk_name_str(&cur, end, LK_H_NAME_ANON,
    lkwp_mk_str(&cur, end, 0x6B6F5F74ULL, 0ULL, 4ULL), 111ULL);
  u64 nm_def_ok = lkwp_mk_name_str(&cur, end, LK_H_NAME_ANON,
    lkwp_mk_str(&cur, end, 0x6B6F5F64ULL, 0ULL, 4ULL), 112ULL);
  u64 nm_rec_ok = lkwp_mk_name_str(&cur, end, LK_H_NAME_ANON,
    lkwp_mk_str(&cur, end, 0x6B6F5F72ULL, 0ULL, 4ULL), 113ULL);
  u64 nm_qt_ok = lkwp_mk_name_str(&cur, end, LK_H_NAME_ANON,
    lkwp_mk_str(&cur, end, 0x6B6F5F71ULL, 0ULL, 4ULL), 114ULL);
  u64 nm_ind_ok = lkwp_mk_name_str(&cur, end, LK_H_NAME_ANON,
    lkwp_mk_str(&cur, end, 0x6B6F5F69ULL, 0ULL, 4ULL), 115ULL);
  u64 nm_ctr_ok = lkwp_mk_name_str(&cur, end, LK_H_NAME_ANON,
    lkwp_mk_str(&cur, end, 0x6B6F5F63ULL, 0ULL, 4ULL), 116ULL);
  u64 nm_thm_bad = lkwp_mk_name_str(&cur, end, LK_H_NAME_ANON,
    lkwp_mk_str(&cur, end, 0x64625F74ULL, 0ULL, 4ULL), 117ULL);
  u64 nm_def_bad = lkwp_mk_name_str(&cur, end, LK_H_NAME_ANON,
    lkwp_mk_str(&cur, end, 0x64625F64ULL, 0ULL, 4ULL), 118ULL);
  u64 nm_rec_bad = lkwp_mk_name_str(&cur, end, LK_H_NAME_ANON,
    lkwp_mk_str(&cur, end, 0x64625F72ULL, 0ULL, 4ULL), 119ULL);
  u64 nm_op_bad = lkwp_mk_name_str(&cur, end, LK_H_NAME_ANON,
    lkwp_mk_str(&cur, end, 0x64625F6FULL, 0ULL, 4ULL), 120ULL);
  u64 nm_part_bad = lkwp_mk_name_str(&cur, end, LK_H_NAME_ANON,
    lkwp_mk_str(&cur, end, 0x64625F70ULL, 0ULL, 4ULL), 121ULL);
  u64 nm_false = lkwp_mk_name_str(&cur, end, LK_H_NAME_ANON,
    lkwp_mk_str(&cur, end, 0x65736C6146ULL, 0ULL, 5ULL), 122ULL);
  u64 nm_fe = lkwp_mk_name_str(&cur, end, nm_false,
    lkwp_mk_str(&cur, end, 0x6D696C65ULL, 0ULL, 4ULL), 123ULL);
  u64 nm_spoof = lkwp_mk_name_str(&cur, end, LK_H_NAME_ANON,
    lkwp_mk_str(&cur, end, 0x666F7073ULL, 0ULL, 4ULL), 124ULL);
  u64 nm_miss = lkwp_mk_name_str(&cur, end, LK_H_NAME_ANON,
    lkwp_mk_str(&cur, end, 0x7373696DULL, 0ULL, 4ULL), 125ULL);
  /* Subexpressions */
  u64 e_prop = lkwp_mk_const_expr(&cur, end, nm_prop, 0ULL);
  u64 e_qsound = lkwp_mk_const_expr(&cur, end, nm_qsound, 0ULL);
  u64 e_choice = lkwp_mk_const_expr(&cur, end, nm_choice, 0ULL);
  u64 e_sorry = lkwp_mk_const_expr(&cur, end, nm_sorry, 0ULL);
  u64 e_redb = lkwp_mk_const_expr(&cur, end, nm_redb, 0ULL);
  u64 e_trust = lkwp_mk_const_expr(&cur, end, nm_trust, 0ULL);
  u64 e_myax = lkwp_mk_const_expr(&cur, end, nm_myax, 0ULL);
  u64 e_std3_mix = lkwp_mk_app_expr(&cur, end, e_prop,
    lkwp_mk_app_expr(&cur, end, e_qsound, e_choice, 0ULL), 0ULL);
  u64 e_rec_ok = lkwp_mk_const_expr(&cur, end, nm_rec_ok, 0ULL);
  u64 e_qt_ok = lkwp_mk_const_expr(&cur, end, nm_quot, 0ULL);
  u64 e_ind_ok = lkwp_mk_const_expr(&cur, end, nm_ind_ok, 0ULL);
  u64 e_ctr_ok = lkwp_mk_const_expr(&cur, end, nm_ctr_ok, 0ULL);
  /* Rich DAG proof body exercising lam, forallE, letE, mdata, proj, bvar (with looseBVarRange=1
   * inside binder body!), Quot, & DAG diamond */
  u64 e_thm_val = lkwp_mk_lam_expr(&cur, end, (u64)LK_H_EXPR_LAM,
    lkwp_mk_lam_expr(&cur, end, (u64)LK_H_EXPR_FORALLE, e_ind_ok, e_ctr_ok),
    lkwp_mk_let_expr(&cur, end, e_qt_ok, e_std3_mix,
      lkwp_mk_mdata_expr(&cur, end,
        lkwp_mk_proj_expr(&cur, end, nm_ind_ok,
          lkwp_mk_app_expr(&cur, end, e_rec_ok,
            lkwp_mk_app_expr(&cur, end, e_std3_mix,
              lkwp_mk_bvar_expr(&cur, end, 1ULL, (1ULL << 44ULL)), 0ULL), 0ULL)))));
  u64 e_thm_ok = lkwp_mk_const_expr(&cur, end, nm_thm_ok, 0ULL);
  u64 e_def_ok = lkwp_mk_const_expr(&cur, end, nm_def_ok, 0ULL);
  u64 e_fe = lkwp_mk_const_expr(&cur, end, nm_fe, 0ULL);
  /* Build ConstantInfos */
  u64 ci_prop = lkwp_mk_axiom_ci(&cur, end, lkwp_mk_cval(&cur, end, nm_prop, ty0), 0u);
  u64 ci_qsound = lkwp_mk_axiom_ci(&cur, end, lkwp_mk_cval(&cur, end, nm_qsound, ty0), 0u);
  u64 ci_choice = lkwp_mk_axiom_ci(&cur, end, lkwp_mk_cval(&cur, end, nm_choice, ty0), 0u);
  u64 ci_sorry = lkwp_mk_axiom_ci(&cur, end, lkwp_mk_cval(&cur, end, nm_sorry, ty0), 0u);
  u64 ci_redb = lkwp_mk_axiom_ci(&cur, end, lkwp_mk_cval(&cur, end, nm_redb, ty0), 0u);
  u64 ci_trust = lkwp_mk_axiom_ci(&cur, end, lkwp_mk_cval(&cur, end, nm_trust, ty0), 0u);
  u64 ci_myax = lkwp_mk_axiom_ci(&cur, end, lkwp_mk_cval(&cur, end, nm_myax, ty0), 0u);
  u64 ci_thm_ok = lkwp_mk_thm_ci(&cur, end, lkwp_mk_cval(&cur, end, nm_thm_ok, ty0), e_thm_val);
  u64 ci_def_ok = lkwp_mk_defn_ci(&cur, end, lkwp_mk_cval(&cur, end, nm_def_ok, ty0),
    e_thm_ok, LK_DEF_SAFETY_SAFE);
  u64 ci_rec_ok = lkwp_mk_rec_ci(&cur, end, lkwp_mk_cval(&cur, end, nm_rec_ok, ty0),
    nm_ctr_ok, e_prop, 0u);
  lkwp_set_rec_all(ci_rec_ok, lkwp_mk_list_cons(&cur, end, nm_ind_ok, LK_H_LIST_NIL));
  u64 ci_quot_ok = lkwp_mk_quot_ci(&cur, end, lkwp_mk_cval(&cur, end, nm_quot, ty0),
    LK_QUOT_KIND_TYPE);
  u64 ci_badquot = lkwp_mk_quot_ci(&cur, end, lkwp_mk_cval(&cur, end, nm_qt_ok, ty0),
    LK_QUOT_KIND_TYPE);
  u64 ci_ind_ok = lkwp_mk_induct_ci(&cur, end, lkwp_mk_cval(&cur, end, nm_ind_ok, ty0), 0u);
  lkwp_set_induct_lists(ci_ind_ok,
    lkwp_mk_list_cons(&cur, end, nm_ind_ok, LK_H_LIST_NIL),
    lkwp_mk_list_cons(&cur, end, nm_ctr_ok, LK_H_LIST_NIL));
  u64 ci_ctr_ok = lkwp_mk_ctor_ci(&cur, end, lkwp_mk_cval(&cur, end, nm_ctr_ok, ty0),
    nm_ind_ok, 0u);
  u64 ci_thm_bad = lkwp_mk_thm_ci(&cur, end, lkwp_mk_cval(&cur, end, nm_thm_bad, ty0), e_sorry);
  u64 ci_def_bad = lkwp_mk_defn_ci(&cur, end, lkwp_mk_cval(&cur, end, nm_def_bad, ty0),
    e_sorry, LK_DEF_SAFETY_SAFE);
  u64 ci_rec_bad = lkwp_mk_rec_ci(&cur, end, lkwp_mk_cval(&cur, end, nm_rec_bad, ty0),
    nm_ctr_ok, e_sorry, 0u);
  u64 ci_op_bad = lkwp_mk_opaque_ci(&cur, end, lkwp_mk_cval(&cur, end, nm_op_bad, ty0), ty0);
  u64 ci_part_bad = lkwp_mk_defn_ci(&cur, end, lkwp_mk_cval(&cur, end, nm_part_bad, ty0),
    ty0, LK_DEF_SAFETY_PARTIAL);
  /* False.elim is 100% safe <= std3 (zero axioms)! */
  u64 ci_fe = lkwp_mk_defn_ci(&cur, end, lkwp_mk_cval(&cur, end, nm_fe, ty0),
    ty0, LK_DEF_SAFETY_SAFE);
  /* Assemble sorted 2-level ConstTrie environment (19 root children, hashes 101..124) */
  u64 *sub1 = (u64 *)lkwp_bump(&cur, end, 8ULL);
  sub1[0] = lkwp_mk_ctrie_leaf(&cur, end, nm_qsound, ci_qsound);
  u64 tr_quot = lkwp_mk_ctrie_node(&cur, end, nm_quot, ci_quot_ok, sub1, 1ULL);
  u64 *sub2 = (u64 *)lkwp_bump(&cur, end, 8ULL);
  sub2[0] = lkwp_mk_ctrie_leaf(&cur, end, nm_choice, ci_choice);
  u64 tr_clas = lkwp_mk_ctrie_inner(&cur, end, nm_clas, sub2, 1ULL);
  u64 *sub3 = (u64 *)lkwp_bump(&cur, end, 16ULL);
  sub3[0] = lkwp_mk_ctrie_leaf(&cur, end, nm_redb, ci_redb);
  sub3[1] = lkwp_mk_ctrie_leaf(&cur, end, nm_trust, ci_trust);
  u64 tr_lean = lkwp_mk_ctrie_inner(&cur, end, nm_lean, sub3, 2ULL);
  u64 *sub4 = (u64 *)lkwp_bump(&cur, end, 8ULL);
  sub4[0] = lkwp_mk_ctrie_leaf(&cur, end, nm_fe, ci_fe);
  u64 tr_false = lkwp_mk_ctrie_inner(&cur, end, nm_false, sub4, 1ULL);
  u64 *nodes = (u64 *)lkwp_bump(&cur, end, 19ULL * 8ULL);
  nodes[0] = lkwp_mk_ctrie_leaf(&cur, end, nm_prop, ci_prop);
  nodes[1] = tr_quot;
  nodes[2] = tr_clas;
  nodes[3] = lkwp_mk_ctrie_leaf(&cur, end, nm_sorry, ci_sorry);
  nodes[4] = tr_lean;
  nodes[5] = lkwp_mk_ctrie_leaf(&cur, end, nm_myax, ci_myax);
  nodes[6] = lkwp_mk_ctrie_leaf(&cur, end, nm_thm_ok, ci_thm_ok);
  nodes[7] = lkwp_mk_ctrie_leaf(&cur, end, nm_def_ok, ci_def_ok);
  nodes[8] = lkwp_mk_ctrie_leaf(&cur, end, nm_rec_ok, ci_rec_ok);
  nodes[9] = lkwp_mk_ctrie_leaf(&cur, end, nm_qt_ok, ci_badquot);
  nodes[10] = lkwp_mk_ctrie_leaf(&cur, end, nm_ind_ok, ci_ind_ok);
  nodes[11] = lkwp_mk_ctrie_leaf(&cur, end, nm_ctr_ok, ci_ctr_ok);
  nodes[12] = lkwp_mk_ctrie_leaf(&cur, end, nm_thm_bad, ci_thm_bad);
  nodes[13] = lkwp_mk_ctrie_leaf(&cur, end, nm_def_bad, ci_def_bad);
  nodes[14] = lkwp_mk_ctrie_leaf(&cur, end, nm_rec_bad, ci_rec_bad);
  nodes[15] = lkwp_mk_ctrie_leaf(&cur, end, nm_op_bad, ci_op_bad);
  nodes[16] = lkwp_mk_ctrie_leaf(&cur, end, nm_part_bad, ci_part_bad);
  nodes[17] = tr_false;
  /* Spoofed key: nm_spoof maps to ci_prop (whose cval.name = propext!) */
  nodes[18] = lkwp_mk_ctrie_leaf(&cur, end, nm_spoof, ci_prop);
  u64 env = lkwp_mk_env_nodes(&cur, end, nodes, 19ULL, 0u);
  /* Positive: rich transitive std3 DAG proof */
  if (lk_ro_check_expr_std3(env, e_def_ok, pg) != 1u) { return 201ULL; }
  if (((LkHookObj *)env)->m_rc != 0 || ((LkHookObj *)e_def_ok)->m_rc != 0) { return 202ULL; }
  /* Positive: standalone False.elim (zero axioms, ground) is accepted */
  if (lk_ro_check_expr_std3(env, e_fe, pg) != 1u) { return 203ULL; }
  /* Negative 1..9: direct & transitive hostile constants */
  if (lk_ro_check_expr_std3(env, e_sorry, pg) != 0u) { return 204ULL; }
  if (lk_ro_check_expr_std3(env, lkwp_mk_const_expr(&cur, end, nm_thm_bad, 0ULL), pg) != 0u) {
    return 205ULL;
  }
  if (lk_ro_check_expr_std3(env, lkwp_mk_const_expr(&cur, end, nm_def_bad, 0ULL), pg) != 0u) {
    return 206ULL;
  }
  if (lk_ro_check_expr_std3(env, lkwp_mk_const_expr(&cur, end, nm_rec_bad, 0ULL), pg) != 0u) {
    return 207ULL;
  }
  if (lk_ro_check_expr_std3(env, e_redb, pg) != 0u) { return 208ULL; }
  if (lk_ro_check_expr_std3(env, e_trust, pg) != 0u) { return 209ULL; }
  if (lk_ro_check_expr_std3(env, e_myax, pg) != 0u) { return 210ULL; }
  if (lk_ro_check_expr_std3(env, lkwp_mk_const_expr(&cur, end, nm_op_bad, 0ULL), pg) != 0u) {
    return 211ULL;
  }
  if (lk_ro_check_expr_std3(env, lkwp_mk_const_expr(&cur, end, nm_part_bad, 0ULL), pg) != 0u) {
    return 212ULL;
  }
  /* Negative 10: spoofed key nm_spoof -> ci_prop & non-whitelisted quotInfo nm_qt_ok rejected! */
  if (lk_ro_check_expr_std3(env, lkwp_mk_const_expr(&cur, end, nm_spoof, 0ULL), pg) != 0u) {
    return 213ULL;
  }
  if (lk_ro_check_expr_std3(env, lkwp_mk_const_expr(&cur, end, nm_qt_ok, 0ULL), pg) != 0u) {
    return 223ULL;
  }
  /* Negative 11: MANDATORY CONTRADICTORY-CONTEXT MUTATION TEST `False.elim (fvar x)`!
   * Case A: honest Expr.Data hasFVar bit (1ULL << 40) */
  u64 e_fv_hon = lkwp_mk_fvar_expr(&cur, end, nm_myax, (1ULL << 40ULL));
  u64 e_fe_fvar_hon = lkwp_mk_app_expr(&cur, end, e_fe, e_fv_hon, (1ULL << 40ULL));
  if (lk_ro_check_expr_std3(env, e_fe_fvar_hon, pg) != 0u) { return 214ULL; }
  /* Case B: CORRUPTED Expr.Data = 0ULL on both app and fvar (forged ground cache bits!)
   * Test BOTH argument orders so False.elim resolves safely first AND fvar still fails closed! */
  u64 e_fv_cor = lkwp_mk_fvar_expr(&cur, end, nm_myax, 0ULL);
  u64 e_fe_fvar_cor1 = lkwp_mk_app_expr(&cur, end, e_fe, e_fv_cor, 0ULL);
  u64 e_fe_fvar_cor2 = lkwp_mk_app_expr(&cur, end, e_fv_cor, e_fe, 0ULL);
  if (lk_ro_check_expr_std3(env, e_fe_fvar_cor1, pg) != 0u) { return 215ULL; }
  if (lk_ro_check_expr_std3(env, e_fe_fvar_cor2, pg) != 0u) { return 216ULL; }
  /* Negative 12: mvar with corrupted Expr.Data = 0ULL still rejected in DFS */
  u64 e_mv_cor = lkwp_mk_mvar_expr(&cur, end, nm_myax, 0ULL);
  if (lk_ro_check_expr_std3(env, lkwp_mk_app_expr(&cur, end, e_fe, e_mv_cor, 0ULL), pg) != 0u) {
    return 217ULL;
  }
  /* Negative 13: missing constant & unforced lazy Thunk */
  if (lk_ro_check_expr_std3(env, lkwp_mk_const_expr(&cur, end, nm_miss, 0ULL), pg) != 0u) {
    return 218ULL;
  }
  u64 env_lazy = lkwp_mk_env_nodes(&cur, end, nodes, 1ULL, 1u);
  if (lk_ro_check_expr_std3(env_lazy, e_prop, pg) != 0u) { return 219ULL; }
  /* Negative 14: resource bounds fail-closed (expr_cap, vis_cap, max_steps) */
  pg->expr_cap = 1ULL;
  if (lk_ro_check_expr_std3(env, e_def_ok, pg) != 0u) { return 220ULL; }
  pg->expr_cap = 64ULL;
  pg->vis_cap = 1ULL;
  if (lk_ro_check_expr_std3(env, e_def_ok, pg) != 0u) { return 221ULL; }
  pg->vis_cap = 64ULL;
  pg->max_steps = 2ULL;
  if (lk_ro_check_expr_std3(env, e_def_ok, pg) != 0u) { return 222ULL; }
  return 0ULL;
}
"

lk_hook_c0! lkWpDrvAudit "
#include \"c0_growable_alloc.h\"
#include \"lk_proof_gate.h\"

extern u64 lkwp_bump(u64 *cur, u64 end, u64 bytes);
extern u64 lkwp_mk_str(u64 *cur, u64 end, u64 w0, u64 w1, u64 len);
extern u64 lkwp_mk_name_str(u64 *cur, u64 end, u64 parent, u64 str_o, u64 h);
extern u64 lkwp_mk_sort_expr(u64 *cur, u64 end, u64 data);
extern u64 lkwp_mk_bvar_expr(u64 *cur, u64 end, u64 idx_nat, u64 data);
extern u64 lkwp_mk_const_expr(u64 *cur, u64 end, u64 nm_o, u64 data);
extern u64 lkwp_mk_app_expr(u64 *cur, u64 end, u64 fn_o, u64 arg_o, u64 data);
extern u64 lkwp_mk_lam_expr(u64 *cur, u64 end, u64 tag, u64 bty, u64 body);
extern u64 lkwp_mk_proj_expr(u64 *cur, u64 end, u64 tnm, u64 sub);
extern u64 lkwp_mk_list_cons(u64 *cur, u64 end, u64 hd, u64 tl);
extern void lkwp_set_cval_lps(u64 cv, u64 lps_l);
extern void lkwp_set_induct_lists(u64 ind_ci, u64 all_l, u64 ctors_l);
extern void lkwp_set_rec_all(u64 rec_ci, u64 all_l);
extern u64 lkwp_mk_cval(u64 *cur, u64 end, u64 nm, u64 ty_ex);
extern u64 lkwp_mk_axiom_ci(u64 *cur, u64 end, u64 cv, u32 is_unsafe);
extern u64 lkwp_mk_defn_ci(u64 *cur, u64 end, u64 cv, u64 val_ex, u32 safety);
extern u64 lkwp_mk_quot_ci(u64 *cur, u64 end, u64 cv, u32 kind);
extern u64 lkwp_mk_induct_ci(u64 *cur, u64 end, u64 cv, u32 is_unsafe);
extern u64 lkwp_mk_ctor_ci(u64 *cur, u64 end, u64 cv, u64 ind_nm, u32 is_unsafe);
extern u64 lkwp_mk_rec_ci(u64 *cur, u64 end, u64 cv, u64 rule_nm, u64 rhs_ex, u32 is_unsafe);
extern u64 lkwp_mk_ctrie_leaf(u64 *cur, u64 end, u64 nm, u64 ci);
extern u64 lkwp_mk_ctrie_node(
    u64 *cur, u64 end, u64 prefix, u64 val_ci, u64 *children, u64 n_ch);
extern u64 lkwp_mk_env_nodes(u64 *cur, u64 end, u64 *nodes, u64 n_nodes, u32 lazy_unforced);
extern LkProofGateScratch *lkwp_mk_pg(
    u64 *cur, u64 end, u64 expr_cap, u64 vis_cap, u64 max_steps);
extern u32 lk_ro_check_expr_std3(u64 env, u64 proof_o, LkProofGateScratch *sc);

/* Adversarial audit regressions for P1 #1 (CollectAxioms parity), P1 #2 (Quot whitelist),
 * and P1 #3 (forged root Expr.Data = 0 with dirty child flags vs valid binder looseBVarRange). */
u64 lkwp_test_audit_regressions(u64 arena, u64 arena_len) {
  u64 cur = arena;
  u64 end = arena + arena_len;
  LkProofGateScratch *pg = lkwp_mk_pg(&cur, end, 64ULL, 64ULL, 2048ULL);
  u64 ty0 = lkwp_mk_sort_expr(&cur, end, 0ULL);
  /* Names (strictly ascending hashes 201..216) */
  u64 nm_badax = lkwp_mk_name_str(&cur, end, LK_H_NAME_ANON,
    lkwp_mk_str(&cur, end, 0x7841646162ULL, 0ULL, 5ULL), 201ULL);
  u64 nm_inner = lkwp_mk_name_str(&cur, end, LK_H_NAME_ANON,
    lkwp_mk_str(&cur, end, 0x72656E6E49ULL, 0ULL, 5ULL), 202ULL);
  u64 nm_inner_mk = lkwp_mk_name_str(&cur, end, nm_inner,
    lkwp_mk_str(&cur, end, 0x6B6DULL, 0ULL, 2ULL), 203ULL);
  u64 nm_mut_a = lkwp_mk_name_str(&cur, end, LK_H_NAME_ANON,
    lkwp_mk_str(&cur, end, 0x4174754DULL, 0ULL, 4ULL), 204ULL);
  u64 nm_mut_b = lkwp_mk_name_str(&cur, end, LK_H_NAME_ANON,
    lkwp_mk_str(&cur, end, 0x4274754DULL, 0ULL, 4ULL), 205ULL);
  u64 nm_rec_all = lkwp_mk_name_str(&cur, end, LK_H_NAME_ANON,
    lkwp_mk_str(&cur, end, 0x41636552ULL, 0ULL, 4ULL), 206ULL);
  u64 nm_rec_ct = lkwp_mk_name_str(&cur, end, LK_H_NAME_ANON,
    lkwp_mk_str(&cur, end, 0x43636552ULL, 0ULL, 4ULL), 207ULL);
  u64 nm_badq = lkwp_mk_name_str(&cur, end, LK_H_NAME_ANON,
    lkwp_mk_str(&cur, end, 0x746F7551646142ULL, 0ULL, 7ULL), 208ULL);
  u64 nm_quot = lkwp_mk_name_str(&cur, end, LK_H_NAME_ANON,
    lkwp_mk_str(&cur, end, 0x746F7551ULL, 0ULL, 4ULL), 209ULL);
  u64 nm_spfq = lkwp_mk_name_str(&cur, end, LK_H_NAME_ANON,
    lkwp_mk_str(&cur, end, 0x71667073ULL, 0ULL, 4ULL), 210ULL);
  u64 nm_poly = lkwp_mk_name_str(&cur, end, LK_H_NAME_ANON,
    lkwp_mk_str(&cur, end, 0x796C6F70ULL, 0ULL, 4ULL), 211ULL);
  u64 nm_u = lkwp_mk_name_str(&cur, end, LK_H_NAME_ANON,
    lkwp_mk_str(&cur, end, 0x75ULL, 0ULL, 1ULL), 212ULL);
  u64 nm_ok_i = lkwp_mk_name_str(&cur, end, LK_H_NAME_ANON,
    lkwp_mk_str(&cur, end, 0x496B4FULL, 0ULL, 3ULL), 213ULL);
  u64 nm_ok_c = lkwp_mk_name_str(&cur, end, LK_H_NAME_ANON,
    lkwp_mk_str(&cur, end, 0x436B4FULL, 0ULL, 3ULL), 214ULL);
  /* 1. Hidden badAx inside `inductive Inner | Inner.mk : badAx -> Inner` */
  u64 e_badax = lkwp_mk_const_expr(&cur, end, nm_badax, 0ULL);
  u64 e_inner = lkwp_mk_const_expr(&cur, end, nm_inner, 0ULL);
  u64 ty_inner_mk = lkwp_mk_lam_expr(&cur, end, (u64)LK_H_EXPR_FORALLE, e_badax, e_inner);
  u64 ci_badax = lkwp_mk_axiom_ci(&cur, end, lkwp_mk_cval(&cur, end, nm_badax, ty0), 0u);
  u64 ci_inner = lkwp_mk_induct_ci(&cur, end, lkwp_mk_cval(&cur, end, nm_inner, ty0), 0u);
  lkwp_set_induct_lists(ci_inner,
    lkwp_mk_list_cons(&cur, end, nm_inner, LK_H_LIST_NIL),
    lkwp_mk_list_cons(&cur, end, nm_inner_mk, LK_H_LIST_NIL));
  u64 ci_inner_mk = lkwp_mk_ctor_ci(&cur, end, lkwp_mk_cval(&cur, end, nm_inner_mk, ty_inner_mk),
    nm_inner, 0u);
  /* 2. Mutual inductive MutA whose `.all` references MutB (which depends on badAx in its type) */
  u64 ci_mut_a = lkwp_mk_induct_ci(&cur, end, lkwp_mk_cval(&cur, end, nm_mut_a, ty0), 0u);
  lkwp_set_induct_lists(ci_mut_a,
    lkwp_mk_list_cons(&cur, end, nm_mut_b, LK_H_LIST_NIL), LK_H_LIST_NIL);
  u64 ci_mut_b = lkwp_mk_induct_ci(&cur, end, lkwp_mk_cval(&cur, end, nm_mut_b, e_badax), 0u);
  /* 3. Recursor whose `.all` references Inner, and Recursor whose `rules[].ctor` is Inner.mk */
  u64 ci_rec_all = lkwp_mk_rec_ci(&cur, end, lkwp_mk_cval(&cur, end, nm_rec_all, ty0),
    nm_ok_c, ty0, 0u);
  lkwp_set_rec_all(ci_rec_all, lkwp_mk_list_cons(&cur, end, nm_inner, LK_H_LIST_NIL));
  u64 ci_rec_ct = lkwp_mk_rec_ci(&cur, end, lkwp_mk_cval(&cur, end, nm_rec_ct, ty0),
    nm_inner_mk, ty0, 0u);
  /* 4. Fake BadQuot, valid Quot, spoofed key spfq -> Quot, and universe-polymorphic safe defn */
  u64 ci_badq = lkwp_mk_quot_ci(&cur, end, lkwp_mk_cval(&cur, end, nm_badq, ty0),
    LK_QUOT_KIND_TYPE);
  u64 ci_quot = lkwp_mk_quot_ci(&cur, end, lkwp_mk_cval(&cur, end, nm_quot, ty0),
    LK_QUOT_KIND_TYPE);
  u64 cv_poly = lkwp_mk_cval(&cur, end, nm_poly, lkwp_mk_sort_expr(&cur, end, (1ULL << 43ULL)));
  lkwp_set_cval_lps(cv_poly, lkwp_mk_list_cons(&cur, end, nm_u, LK_H_LIST_NIL));
  u64 ci_poly = lkwp_mk_defn_ci(&cur, end, cv_poly,
    lkwp_mk_sort_expr(&cur, end, (1ULL << 43ULL)), LK_DEF_SAFETY_SAFE);
  u64 ci_ok_i = lkwp_mk_induct_ci(&cur, end, lkwp_mk_cval(&cur, end, nm_ok_i, ty0), 0u);
  lkwp_set_induct_lists(ci_ok_i,
    lkwp_mk_list_cons(&cur, end, nm_ok_i, LK_H_LIST_NIL),
    lkwp_mk_list_cons(&cur, end, nm_ok_c, LK_H_LIST_NIL));
  u64 ci_ok_c = lkwp_mk_ctor_ci(&cur, end, lkwp_mk_cval(&cur, end, nm_ok_c, ty0), nm_ok_i, 0u);
  /* Assemble sorted ConstTrie (12 root entries, hashes 201..214) */
  u64 *sub_in = (u64 *)lkwp_bump(&cur, end, 8ULL);
  sub_in[0] = lkwp_mk_ctrie_leaf(&cur, end, nm_inner_mk, ci_inner_mk);
  u64 tr_inner = lkwp_mk_ctrie_node(&cur, end, nm_inner, ci_inner, sub_in, 1ULL);
  u64 *nodes = (u64 *)lkwp_bump(&cur, end, 12ULL * 8ULL);
  nodes[0] = lkwp_mk_ctrie_leaf(&cur, end, nm_badax, ci_badax);
  nodes[1] = tr_inner;
  nodes[2] = lkwp_mk_ctrie_leaf(&cur, end, nm_mut_a, ci_mut_a);
  nodes[3] = lkwp_mk_ctrie_leaf(&cur, end, nm_mut_b, ci_mut_b);
  nodes[4] = lkwp_mk_ctrie_leaf(&cur, end, nm_rec_all, ci_rec_all);
  nodes[5] = lkwp_mk_ctrie_leaf(&cur, end, nm_rec_ct, ci_rec_ct);
  nodes[6] = lkwp_mk_ctrie_leaf(&cur, end, nm_badq, ci_badq);
  nodes[7] = lkwp_mk_ctrie_leaf(&cur, end, nm_quot, ci_quot);
  nodes[8] = lkwp_mk_ctrie_leaf(&cur, end, nm_spfq, ci_quot);
  nodes[9] = lkwp_mk_ctrie_leaf(&cur, end, nm_poly, ci_poly);
  nodes[10] = lkwp_mk_ctrie_leaf(&cur, end, nm_ok_i, ci_ok_i);
  nodes[11] = lkwp_mk_ctrie_leaf(&cur, end, nm_ok_c, ci_ok_c);
  u64 env = lkwp_mk_env_nodes(&cur, end, nodes, 12ULL, 0u);
  /* P1 #1: Expr.proj Inner 0 (Sort 0) MUST reject badAx hidden in Inner.ctors -> Inner.mk! */
  u64 e_proj_bad = lkwp_mk_proj_expr(&cur, end, nm_inner, ty0);
  if (lk_ro_check_expr_std3(env, e_proj_bad, pg) != 0u) { return 401ULL; }
  /* P1 #1: Positive Expr.proj OkI 0 (Sort 0) passes! */
  u64 e_proj_ok = lkwp_mk_proj_expr(&cur, end, nm_ok_i, ty0);
  if (lk_ro_check_expr_std3(env, e_proj_ok, pg) != 1u) { return 402ULL; }
  /* P1 #1: InductiveVal.all -> MutB -> badAx rejected! */
  if (lk_ro_check_expr_std3(env, lkwp_mk_const_expr(&cur, end, nm_mut_a, 0ULL), pg) != 0u) {
    return 403ULL;
  }
  /* P1 #1: ConstructorVal.induct -> Inner -> Inner.mk -> badAx rejected! */
  if (lk_ro_check_expr_std3(env, lkwp_mk_const_expr(&cur, end, nm_inner_mk, 0ULL), pg) != 0u) {
    return 404ULL;
  }
  /* P1 #1: RecursorVal.all -> Inner -> badAx AND RecursorRule.ctor -> Inner.mk rejected! */
  if (lk_ro_check_expr_std3(env, lkwp_mk_const_expr(&cur, end, nm_rec_all, 0ULL), pg) != 0u) {
    return 405ULL;
  }
  if (lk_ro_check_expr_std3(env, lkwp_mk_const_expr(&cur, end, nm_rec_ct, 0ULL), pg) != 0u) {
    return 406ULL;
  }
  /* P1 #2: Fake BadQuot & spoofed key spfq -> Quot rejected, while genuine Quot passes! */
  if (lk_ro_check_expr_std3(env, lkwp_mk_const_expr(&cur, end, nm_badq, 0ULL), pg) != 0u) {
    return 407ULL;
  }
  if (lk_ro_check_expr_std3(env, lkwp_mk_const_expr(&cur, end, nm_spfq, 0ULL), pg) != 0u) {
    return 408ULL;
  }
  if (lk_ro_check_expr_std3(env, lkwp_mk_const_expr(&cur, end, nm_quot, 0ULL), pg) != 1u) {
    return 409ULL;
  }
  /* P1 #3: Forged root Expr.Data = 0 with dirty child bits 40..43 ALL rejected! */
  u64 d40 = lkwp_mk_app_expr(&cur, end, ty0, lkwp_mk_sort_expr(&cur, end, (1ULL << 40ULL)), 0ULL);
  u64 d41 = lkwp_mk_app_expr(&cur, end, ty0, lkwp_mk_sort_expr(&cur, end, (1ULL << 41ULL)), 0ULL);
  u64 d42 = lkwp_mk_app_expr(&cur, end, ty0, lkwp_mk_sort_expr(&cur, end, (1ULL << 42ULL)), 0ULL);
  u64 d43 = lkwp_mk_app_expr(&cur, end, ty0, lkwp_mk_sort_expr(&cur, end, (1ULL << 43ULL)), 0ULL);
  if (lk_ro_check_expr_std3(env, d40, pg) != 0u) { return 410ULL; }
  if (lk_ro_check_expr_std3(env, d41, pg) != 0u) { return 411ULL; }
  if (lk_ro_check_expr_std3(env, d42, pg) != 0u) { return 412ULL; }
  if (lk_ro_check_expr_std3(env, d43, pg) != 0u) { return 413ULL; }
  /* P1 #3: Valid binder body with looseBVarRange = 1 (bit 44) & universe-poly env decl PASS! */
  u64 e_lam_bvar = lkwp_mk_lam_expr(&cur, end, (u64)LK_H_EXPR_LAM, ty0,
    lkwp_mk_bvar_expr(&cur, end, 1ULL, (1ULL << 44ULL)));
  if (lk_ro_check_expr_std3(env, e_lam_bvar, pg) != 1u) { return 414ULL; }
  if (lk_ro_check_expr_std3(env, lkwp_mk_const_expr(&cur, end, nm_poly, 0ULL), pg) != 1u) {
    return 415ULL;
  }
  return 0ULL;
}
"

lk_hook_c0! lkWpDrvDispatch "
#include \"c0_growable_alloc.h\"
#include \"lk_proof_gate.h\"

extern u64 lkwp_bump(u64 *cur, u64 end, u64 bytes);
extern u64 lkwp_mk_str(u64 *cur, u64 end, u64 w0, u64 w1, u64 len);
extern u64 lkwp_mk_name_str(u64 *cur, u64 end, u64 parent, u64 str_o, u64 h);
extern u64 lkwp_mk_sort_expr(u64 *cur, u64 end, u64 data);
extern u64 lkwp_mk_fvar_expr(u64 *cur, u64 end, u64 nm_o, u64 data);
extern u64 lkwp_mk_nat_expr(u64 *cur, u64 end, u64 nat_o, u64 data);
extern u64 lkwp_mk_const_expr(u64 *cur, u64 end, u64 nm_o, u64 data);
extern u64 lkwp_mk_app_expr(u64 *cur, u64 end, u64 fn_o, u64 arg_o, u64 data);
extern u64 lkwp_mk_cval(u64 *cur, u64 end, u64 nm, u64 ty_ex);
extern u64 lkwp_mk_axiom_ci(u64 *cur, u64 end, u64 cv, u32 is_unsafe);
extern u64 lkwp_mk_thm_ci(u64 *cur, u64 end, u64 cv, u64 val_ex);
extern u64 lkwp_mk_defn_ci(u64 *cur, u64 end, u64 cv, u64 val_ex, u32 safety);
extern u64 lkwp_mk_opaque_ci(u64 *cur, u64 end, u64 cv, u64 val_ex);
extern u64 lkwp_mk_ctrie_leaf(u64 *cur, u64 end, u64 nm, u64 ci);
extern u64 lkwp_mk_ctrie_inner(u64 *cur, u64 end, u64 prefix, u64 *children, u64 n_ch);
extern u64 lkwp_mk_env_nodes(u64 *cur, u64 end, u64 *nodes, u64 n_nodes, u32 lazy_unforced);
extern LkProofGateScratch *lkwp_mk_pg(
    u64 *cur, u64 end, u64 expr_cap, u64 vis_cap, u64 max_steps);
extern u32 lk_ro_recognize_wp_trigger(
    u64 expr_o, u64 rsl_wp_name, u64 eval_wp_name, LkWpTrigger *out);
extern u32 lk_hook_prepare_wp_ro(
    u64 env, u64 expr_o, LkWpHookConfig *cfg, LkProofGateScratch *pg, LkWpTrigger *trig);

u64 lkwp_test_dispatch_wp_e2e(u64 arena, u64 arena_len) {
  u64 cur = arena;
  u64 end = arena + arena_len;
  LkProofGateScratch *pg = lkwp_mk_pg(&cur, end, 64ULL, 64ULL, 2048ULL);
  LkWpTrigger *tr = (LkWpTrigger *)lkwp_bump(&cur, end, 48ULL);
  u64 ty0 = lkwp_mk_sort_expr(&cur, end, 0ULL);
  u64 ty_bad = lkwp_mk_nat_expr(&cur, end, (7ULL << 1ULL) | 1ULL, 0ULL);
  /* Names */
  u64 nm_rsl = lkwp_mk_name_str(&cur, end, LK_H_NAME_ANON,
    lkwp_mk_str(&cur, end, 0x70576C7372ULL, 0ULL, 5ULL), 301ULL);
  u64 nm_evl = lkwp_mk_name_str(&cur, end, LK_H_NAME_ANON,
    lkwp_mk_str(&cur, end, 0x70576C7665ULL, 0ULL, 5ULL), 302ULL);
  u64 nm_oth = lkwp_mk_name_str(&cur, end, LK_H_NAME_ANON,
    lkwp_mk_str(&cur, end, 0x726568746FULL, 0ULL, 5ULL), 303ULL);
  u64 nm_prop = lkwp_mk_name_str(&cur, end, LK_H_NAME_ANON,
    lkwp_mk_str(&cur, end, 0x00747865706F7270ULL, 0ULL, 7ULL), 304ULL);
  u64 nm_sorry = lkwp_mk_name_str(&cur, end, LK_H_NAME_ANON,
    lkwp_mk_str(&cur, end, 0x78417972726F73ULL, 0ULL, 7ULL), 305ULL);
  u64 nm_pf_ok = lkwp_mk_name_str(&cur, end, LK_H_NAME_ANON,
    lkwp_mk_str(&cur, end, 0x6B6F6670ULL, 0ULL, 4ULL), 306ULL);
  u64 nm_pf_sr = lkwp_mk_name_str(&cur, end, LK_H_NAME_ANON,
    lkwp_mk_str(&cur, end, 0x72736670ULL, 0ULL, 4ULL), 307ULL);
  u64 nm_pf_op = lkwp_mk_name_str(&cur, end, LK_H_NAME_ANON,
    lkwp_mk_str(&cur, end, 0x706F6670ULL, 0ULL, 4ULL), 308ULL);
  u64 nm_false = lkwp_mk_name_str(&cur, end, LK_H_NAME_ANON,
    lkwp_mk_str(&cur, end, 0x65736C6146ULL, 0ULL, 5ULL), 309ULL);
  u64 nm_fe = lkwp_mk_name_str(&cur, end, nm_false,
    lkwp_mk_str(&cur, end, 0x6D696C65ULL, 0ULL, 4ULL), 310ULL);
  /* Constants */
  u64 e_prop = lkwp_mk_const_expr(&cur, end, nm_prop, 0ULL);
  u64 e_sorry = lkwp_mk_const_expr(&cur, end, nm_sorry, 0ULL);
  u64 ci_rsl = lkwp_mk_defn_ci(&cur, end, lkwp_mk_cval(&cur, end, nm_rsl, ty0),
    ty0, LK_DEF_SAFETY_SAFE);
  u64 ci_rsl_bad = lkwp_mk_defn_ci(&cur, end, lkwp_mk_cval(&cur, end, nm_rsl, ty_bad),
    ty0, LK_DEF_SAFETY_SAFE);
  u64 ci_prop = lkwp_mk_axiom_ci(&cur, end, lkwp_mk_cval(&cur, end, nm_prop, ty0), 0u);
  u64 ci_sorry = lkwp_mk_axiom_ci(&cur, end, lkwp_mk_cval(&cur, end, nm_sorry, ty0), 0u);
  u64 ci_pf_ok = lkwp_mk_thm_ci(&cur, end, lkwp_mk_cval(&cur, end, nm_pf_ok, ty0), e_prop);
  u64 ci_pf_sr = lkwp_mk_thm_ci(&cur, end, lkwp_mk_cval(&cur, end, nm_pf_sr, ty0), e_sorry);
  u64 ci_pf_op = lkwp_mk_opaque_ci(&cur, end, lkwp_mk_cval(&cur, end, nm_pf_op, ty0), e_prop);
  u64 ci_fe = lkwp_mk_defn_ci(&cur, end, lkwp_mk_cval(&cur, end, nm_fe, ty0),
    ty0, LK_DEF_SAFETY_SAFE);
  u64 *sub_f = (u64 *)lkwp_bump(&cur, end, 8ULL);
  sub_f[0] = lkwp_mk_ctrie_leaf(&cur, end, nm_fe, ci_fe);
  u64 tr_false = lkwp_mk_ctrie_inner(&cur, end, nm_false, sub_f, 1ULL);
  u64 *nodes = (u64 *)lkwp_bump(&cur, end, 7ULL * 8ULL);
  nodes[0] = lkwp_mk_ctrie_leaf(&cur, end, nm_rsl, ci_rsl);
  nodes[1] = lkwp_mk_ctrie_leaf(&cur, end, nm_prop, ci_prop);
  nodes[2] = lkwp_mk_ctrie_leaf(&cur, end, nm_sorry, ci_sorry);
  nodes[3] = lkwp_mk_ctrie_leaf(&cur, end, nm_pf_ok, ci_pf_ok);
  nodes[4] = lkwp_mk_ctrie_leaf(&cur, end, nm_pf_sr, ci_pf_sr);
  nodes[5] = lkwp_mk_ctrie_leaf(&cur, end, nm_pf_op, ci_pf_op);
  nodes[6] = tr_false;
  u64 env_ok = lkwp_mk_env_nodes(&cur, end, nodes, 7ULL, 0u);
  nodes[0] = lkwp_mk_ctrie_leaf(&cur, end, nm_rsl, ci_rsl_bad);
  u64 env_bad_pin = lkwp_mk_env_nodes(&cur, end, nodes, 7ULL, 0u);
  LkPinEntry *pins = (LkPinEntry *)lkwp_bump(&cur, end, 32ULL);
  pins[0].name_obj = nm_rsl;
  pins[0].expected_cinfo = ci_rsl;
  pins[0].pin_kind = LK_PIN_KIND_DEFN;
  LkWpHookConfig *cfg = (LkWpHookConfig *)lkwp_bump(&cur, end, 32ULL);
  cfg->rsl_wp_name = nm_rsl;
  cfg->eval_wp_name = nm_evl;
  cfg->pins = pins;
  cfg->num_pins = 1ULL;
  /* Common trigger args */
  u64 e_prog = lkwp_mk_nat_expr(&cur, end, (17ULL << 1ULL) | 1ULL, 0ULL);
  u64 e_in = lkwp_mk_nat_expr(&cur, end, (25ULL << 1ULL) | 1ULL, 0ULL);
  u64 e_scr = lkwp_mk_nat_expr(&cur, end, (8ULL << 1ULL) | 1ULL, 0ULL);
  u64 e_fuel = lkwp_mk_nat_expr(&cur, end, (64ULL << 1ULL) | 1ULL, 0ULL);
  u64 h_ok = lkwp_mk_const_expr(&cur, end, nm_pf_ok, 0ULL);
  /* 1. Positive: 5-arg runSafeLqb0Wp prog inBuf scrLen fuel h_ok */
  u64 r1 = lkwp_mk_app_expr(&cur, end, lkwp_mk_const_expr(&cur, end, nm_rsl, 0ULL), e_prog, 0ULL);
  u64 r2 = lkwp_mk_app_expr(&cur, end, r1, e_in, 0ULL);
  u64 r3 = lkwp_mk_app_expr(&cur, end, r2, e_scr, 0ULL);
  u64 r4 = lkwp_mk_app_expr(&cur, end, r3, e_fuel, 0ULL);
  u64 r5_ok = lkwp_mk_app_expr(&cur, end, r4, h_ok, 0ULL);
  if (lk_hook_prepare_wp_ro(env_ok, r5_ok, cfg, pg, tr) != LK_HOOK_ERR_OK) { return 301ULL; }
  if (tr->kind != LK_TRIG_RUN_SAFE_LQB0_WP || tr->scr_len != 8ULL ||
      tr->fuel != 64ULL || tr->proof_expr != h_ok) {
    return 302ULL;
  }
  if (((LkHookObj *)env_ok)->m_rc != 0 || ((LkHookObj *)r5_ok)->m_rc != 0) { return 303ULL; }
  /* 2. Positive: 4-arg evalWpLqb0 prog inBuf scrLen h_ok */
  u64 v1 = lkwp_mk_app_expr(&cur, end, lkwp_mk_const_expr(&cur, end, nm_evl, 0ULL), e_prog, 0ULL);
  u64 v2 = lkwp_mk_app_expr(&cur, end, v1, e_in, 0ULL);
  u64 v3 = lkwp_mk_app_expr(&cur, end, v2, e_scr, 0ULL);
  u64 v4_ok = lkwp_mk_app_expr(&cur, end, v3, h_ok, 0ULL);
  if (lk_hook_prepare_wp_ro(env_ok, v4_ok, cfg, pg, tr) != LK_HOOK_ERR_OK) { return 304ULL; }
  if (tr->kind != LK_TRIG_EVAL_WP_LQB0 || tr->scr_len != 8ULL ||
      tr->fuel != 0ULL || tr->proof_expr != h_ok) {
    return 305ULL;
  }
  /* 3. Negative: False.elim (fvar x) honest hasFVar bit -> LK_HOOK_ERR_NON_GROUND */
  u64 e_fe = lkwp_mk_const_expr(&cur, end, nm_fe, 0ULL);
  u64 h_fv_hon = lkwp_mk_app_expr(&cur, end, e_fe,
    lkwp_mk_fvar_expr(&cur, end, nm_oth, (1ULL << 40ULL)), (1ULL << 40ULL));
  u64 v4_fv_hon = lkwp_mk_app_expr(&cur, end, v3, h_fv_hon, 0ULL);
  if (lk_ro_recognize_wp_trigger(v4_fv_hon, nm_rsl, nm_evl, tr) != LK_HOOK_ERR_NON_GROUND) {
    return 306ULL;
  }
  if (lk_hook_prepare_wp_ro(env_ok, v4_fv_hon, cfg, pg, tr) != LK_HOOK_ERR_NON_GROUND) {
    return 307ULL;
  }
  /* 4. Negative: False.elim (fvar x) CORRUPTED Expr.Data = 0ULL -> caught by PROOF_GATE! */
  u64 e_fv_cor = lkwp_mk_fvar_expr(&cur, end, nm_oth, 0ULL);
  u64 h_fv_cor = lkwp_mk_app_expr(&cur, end, e_fe, e_fv_cor, 0ULL);
  u64 v4_fv_cor = lkwp_mk_app_expr(&cur, end, v3, h_fv_cor, 0ULL);
  if (lk_ro_recognize_wp_trigger(v4_fv_cor, nm_rsl, nm_evl, tr) != LK_HOOK_ERR_OK) {
    return 308ULL;
  }
  if (lk_hook_prepare_wp_ro(env_ok, v4_fv_cor, cfg, pg, tr) != LK_HOOK_ERR_PROOF_GATE) {
    return 309ULL;
  }
  u64 h_fv_cor2 = lkwp_mk_app_expr(&cur, end, e_fv_cor, e_fe, 0ULL);
  u64 v4_fv_cor2 = lkwp_mk_app_expr(&cur, end, v3, h_fv_cor2, 0ULL);
  if (lk_hook_prepare_wp_ro(env_ok, v4_fv_cor2, cfg, pg, tr) != LK_HOOK_ERR_PROOF_GATE) {
    return 316ULL;
  }
  /* 5. Negative: disallowed ax hidden in thmInfo.value & opaqueInfo -> PROOF_GATE */
  u64 v4_sr = lkwp_mk_app_expr(&cur, end, v3, lkwp_mk_const_expr(&cur, end, nm_pf_sr, 0ULL), 0ULL);
  if (lk_hook_prepare_wp_ro(env_ok, v4_sr, cfg, pg, tr) != LK_HOOK_ERR_PROOF_GATE) {
    return 310ULL;
  }
  u64 r5_op = lkwp_mk_app_expr(&cur, end, r4, lkwp_mk_const_expr(&cur, end, nm_pf_op, 0ULL), 0ULL);
  if (lk_hook_prepare_wp_ro(env_ok, r5_op, cfg, pg, tr) != LK_HOOK_ERR_PROOF_GATE) {
    return 311ULL;
  }
  /* 6. Negative: valid proof, tampered EnvPinned -> LK_HOOK_ERR_ENV_UNPINNED */
  if (lk_hook_prepare_wp_ro(env_bad_pin, v4_ok, cfg, pg, tr) != LK_HOOK_ERR_ENV_UNPINNED) {
    return 312ULL;
  }
  /* 7. Negative: non-ground outer trigger -> LK_HOOK_ERR_NON_GROUND */
  u64 v4_ng = lkwp_mk_app_expr(&cur, end, v3, h_ok, (1ULL << 41ULL));
  if (lk_hook_prepare_wp_ro(env_ok, v4_ng, cfg, pg, tr) != LK_HOOK_ERR_NON_GROUND) {
    return 313ULL;
  }
  /* 8. Negative: wrong head name & oversized scr_len */
  u64 w1 = lkwp_mk_app_expr(&cur, end, lkwp_mk_const_expr(&cur, end, nm_oth, 0ULL), e_prog, 0ULL);
  u64 w2 = lkwp_mk_app_expr(&cur, end, w1, e_in, 0ULL);
  u64 w3 = lkwp_mk_app_expr(&cur, end, w2, e_scr, 0ULL);
  u64 w4 = lkwp_mk_app_expr(&cur, end, w3, h_ok, 0ULL);
  if (lk_hook_prepare_wp_ro(env_ok, w4, cfg, pg, tr) != LK_HOOK_ERR_NOT_TRIGGER) {
    return 314ULL;
  }
  u64 e_big_scr = lkwp_mk_nat_expr(&cur, end,
    ((LK_LQB0_MAX_ARENA_LEN + 1ULL) << 1ULL) | 1ULL, 0ULL);
  u64 b3 = lkwp_mk_app_expr(&cur, end, v2, e_big_scr, 0ULL);
  u64 b4 = lkwp_mk_app_expr(&cur, end, b3, h_ok, 0ULL);
  if (lk_hook_prepare_wp_ro(env_ok, b4, cfg, pg, tr) != LK_HOOK_ERR_BAD_NAT) {
    return 315ULL;
  }
  return 0ULL;
}
"

private def lkWpTestMod : LeanQbe.T.Module :=
  { fns := lkWpHookMod.fns ++ lkWpDrvHelpers_fns ++ lkWpDrvGate_fns ++ lkWpDrvAudit_fns ++
      lkWpDrvDispatch_fns
    externs := []
    exits := [] }

#guard lkWpHookMod.fns.length == 71
#guard lkWpHookMod.fns.all Fn.noStackAlloc == true
#guard lkWpTestMod.checkAcyclic == true
#guard (PrintC.ppTModule lkWpTestMod).isOk
#guard (PrintC.ppTHeader lkWpTestMod).isOk
#guard (PrintCpp.ppTModule lkWpTestMod).isOk

/-! ## 5. 4-Way Differential Parity (`FlatInterp`, Unfused/Fused `RB64`, `PrintC`, `PrintCpp`) -/

private def lkWpEntryNames : List Sym :=
  [ "lkwp_test_std3_names_and_cinfo"
  , "lkwp_test_proof_gate_dfs"
  , "lkwp_test_audit_regressions"
  , "lkwp_test_dispatch_wp_e2e" ]

-- 5.1 `FlatInterp`
#eval show IO Unit from do
  let m0 := zeroMemRegion 4096#64 65536
  for fn in lkWpEntryNames do
    let ((rc, ()), _) ← runFlatOn lkWpTestMod fn [i64, i64] [i64] (4096#64, 65536#64, ()) m0
    assertEqIO rc 0#64 s!"FlatInterp {fn}"

-- 5.2 Unfused & Fused `FastInterp.RB64`
private def runLkWpFastSuite (fused : Bool) : IO Unit := do
  let prog ← match FastInterp.RB64.compileModuleRoOpt lkWpTestMod 0 0x24000 fused fused true with
    | .ok p => pure p
    | .error _ => throw (IO.userError s!"FastInterp RB64 compile failed (fused={fused})")
  let m0 := (zeroMemRegion 4096#64 65536).union (zeroMemRegion 0x20000#64 16384)
  for fn in lkWpEntryNames do
    match FastInterp.AVM.run prog 6000000 (FastInterp.AVM.init prog fn [4096, 65536] m0) with
    | .done [r] _ => assertEqIO r 0 s!"FastInterp(fused={fused}) {fn}"
    | .done _ _ => throw (IO.userError s!"FastInterp(fused={fused}) {fn}: bad arity")
    | .outOfFuel => throw (IO.userError s!"FastInterp(fused={fused}) {fn}: outOfFuel")
    | .trap => throw (IO.userError s!"FastInterp(fused={fused}) {fn}: trap")

#eval runLkWpFastSuite false
#eval runLkWpFastSuite true

-- 5.3 `PrintC` C99 (`-O2 -Wall -Wextra -Werror -fsanitize=address,undefined`) & `PrintCpp` C++20
private def lkWpC99Driver : String :=
  "#include <stdio.h>\n" ++
  "#include <stdint.h>\n" ++
  "#include <string.h>\n" ++
  "#include \"lkwp_test.h\"\n\n" ++
  "#define CHECK(call) do { \\\n" ++
  "  uint64_t r = (call); \\\n" ++
  "  if (r != 0ULL) { \\\n" ++
  "    fprintf(stderr, \"FAIL %s -> %llu\\n\", #call, (unsigned long long)r); return 1; \\\n" ++
  "  } \\\n" ++
  "} while (0)\n\n" ++
  "static uint64_t arena_words[16384];\n\n" ++
  "int main(void) {\n" ++
  "  uint64_t base = (uint64_t)(uintptr_t)arena_words;\n" ++
  "  uint64_t len = (uint64_t)sizeof(arena_words);\n" ++
  "  memset(arena_words, 0, sizeof(arena_words));\n" ++
  "  CHECK(lkwp_test_std3_names_and_cinfo(base, len));\n" ++
  "  memset(arena_words, 0, sizeof(arena_words));\n" ++
  "  CHECK(lkwp_test_proof_gate_dfs(base, len));\n" ++
  "  memset(arena_words, 0, sizeof(arena_words));\n" ++
  "  CHECK(lkwp_test_audit_regressions(base, len));\n" ++
  "  memset(arena_words, 0, sizeof(arena_words));\n" ++
  "  CHECK(lkwp_test_dispatch_wp_e2e(base, len));\n" ++
  "  printf(\"LKWP_C99_ASAN_UBSAN_OK\\n\");\n" ++
  "  return 0;\n" ++
  "}\n"

#eval show IO Unit from do
  let cc ← resolveTool "CC" "cc"
  let cxx ← resolveTool "CXX" "c++"
  let cSrc ← match PrintC.ppTModule lkWpTestMod with
    | .ok s => pure s | .error e => throw (IO.userError e)
  let hSrc ← match PrintC.ppTHeader lkWpTestMod with
    | .ok s => pure s | .error e => throw (IO.userError e)
  let cppSrc ← match PrintCpp.ppTModule lkWpTestMod with
    | .ok s => pure s | .error e => throw (IO.userError e)
  let tmpBase := (← IO.getEnv "TMPDIR").getD "/tmp"
  let stamp ← IO.monoNanosNow
  let dir : System.FilePath := s!"{tmpBase}/lkwp_c99_cpp_{stamp}"
  IO.FS.createDirAll dir
  try
    IO.FS.writeFile (dir / "lkwp_test.h") hSrc
    IO.FS.writeFile (dir / "lkwp_test.c") cSrc
    IO.FS.writeFile (dir / "driver.c") lkWpC99Driver
    IO.FS.writeFile (dir / "lkwp_test.cpp") cppSrc
    let bin := dir / "lkwp_c99_asan"
    let _ ← runCmdChecked cc
      #[ "-std=c99", "-O2", "-Wall", "-Wextra", "-Werror"
       , "-fsanitize=address,undefined", "-fno-sanitize-recover=all"
       , "-I", dir.toString, "-I", "LeanQbe/T/Runtime"
       , (dir / "lkwp_test.c").toString, (dir / "driver.c").toString
       , "-o", bin.toString ]
    let out ← runCmdChecked bin.toString #[]
    if !out.trimAscii.toString.endsWith "LKWP_C99_ASAN_UBSAN_OK" then
      throw (IO.userError s!"unexpected C99 ASan/UBSan output: {out}")
    let cppObj := dir / "lkwp_test_cpp.o"
    let _ ← runCmdChecked cxx
      #[ "-std=c++20", "-O2", "-Wall", "-Wextra", "-Werror"
       , "-I", dir.toString, "-I", "LeanQbe/T/Runtime"
       , "-c", (dir / "lkwp_test.cpp").toString, "-o", cppObj.toString ]
  finally
    try IO.FS.removeDirAll dir catch _ => pure ()

/-! ## 6. `<= std3` Axiom Hygiene Audit Gate -/

#assert_std3 LeanQbe.T.Examples.LeanKernel.Accel.callSafeWithin_to_callSafe
#assert_std3 LeanQbe.T.Examples.LeanKernel.Accel.runSafeLqb0Wp_irrel
#assert_std3 LeanQbe.T.Examples.LeanKernel.Accel.evalWpLqb0_irrel
#assert_std3 LeanQbe.T.Examples.LeanKernel.Accel.runSafeLqb0Wp_eq_ok_of_soundInterp
#assert_std3 LeanQbe.T.Examples.LeanKernel.Accel.evalWpLqb0_eq_soundInterp
#assert_std3 LeanQbe.T.Examples.LeanKernel.Accel.evalWpLqb0_det_between
#assert_std3 LeanQbe.T.Examples.LeanKernel.Accel.runSafeLqb0Wp_eq_ok_evalWpLqb0
#assert_std3 LeanQbe.T.Examples.LeanKernel.Accel.Hook.DispatchWpCert.lkWpHookMod_moduleOk
#assert_std3 LeanQbe.T.Examples.LeanKernel.Accel.Hook.DispatchWpCert.lkWpHookUnit
#assert_std3 LeanQbe.T.Examples.LeanKernel.Accel.Hook.DispatchWpCert.lk_ro_name_is_std3_axiom_sound
#assert_std3 LeanQbe.T.Examples.LeanKernel.Accel.Hook.DispatchWpCert.lk_ro_name_is_std_quot_sound
#assert_std3 LeanQbe.T.Examples.LeanKernel.Accel.Hook.DispatchWpCert.lk_ro_cinfo_is_safe_decl_sound
#assert_std3 DispatchWpCert.lk_ro_cinfo_is_safe_decl_rejects_badQuot_sound
#assert_std3 LeanQbe.T.Examples.LeanKernel.Accel.Hook.DispatchWpCert.lk_ro_check_expr_std3_sound
#assert_std3 DispatchWpCert.lk_ro_check_expr_std3_rejects_falseElim_fvar_sound
#assert_std3 DispatchWpCert.lk_ro_recognize_wp_trigger_sound
#assert_std3 DispatchWpCert.lk_hook_prepare_wp_ro_sound
#assert_std3 DispatchWpCert.lkWpHook_linkedCertScc_prepare_wp_ro_sound
#assert_std3 DispatchWpCert.nv_roThmValAt_sat
#assert_std3 DispatchWpCert.nv_lk_hook_prepare_wp_ro_sat
#assert_std3 LkWpProofGateTest.test_wpTrigger_progCopyXor

end LeanQbeTest.T.LkWpProofGateTest
