/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Flat
import LeanQbe.T.Module
import LeanQbe.T.FlatInterp
import LeanQbe.T.Native.InterpVM
import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.PrintC
import LeanQbe.T.Frontend.C0.Cpp.Elab
import LeanQbe.T.Examples.Sundance.Src.LiraTableau
import LeanQbe.T.Examples.Sundance.Src.LraSimplex
import LeanQbe.T.Examples.Sundance.Src.LiraBb
import LeanQbe.T.Examples.Sundance.Src.FarkasEmit
import LeanQbe.T.Examples.Sundance.Src.LiraSmt2
meta import Lean.Elab.Command
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.Native.InterpVM
meta import LeanQbe.T.PrintC
meta import LeanQbe.T.Frontend.C0.Cpp.Elab
meta import LeanQbe.T.Examples.Sundance.Src.LiraTableau
meta import LeanQbe.T.Examples.Sundance.Src.LraSimplex
meta import LeanQbe.T.Examples.Sundance.Src.LiraBb
meta import LeanQbe.T.Examples.Sundance.Src.FarkasEmit
meta import LeanQbe.T.Examples.Sundance.Src.LiraSmt2
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Audit R86 `P0-22` & `P1-21` Sundance IDL Fallback & Conflict-Preservation Regression Suite

Arch-isolated (`0` X64/Arm64 imports, strict `[M6]` private-import leaf test, `<= std3`, `0` sorry):
1. **`P0-22` exact counterexample** (`{lvl 0: x <= 5, push 1: x >= 10, push 2: 2*y <= 4}`):
   `lra_idl_fallback_to_tableau` records conflict level `1`; `backtrack(1)` preserves `has_conflict`
   and `conf_hyps = {-1, -2}` so `check_lra` / `check_lira` return `LIRA_UNSAT (20)`;
   `backtrack(0)` clears the conflict and restores `LIRA_SAT (10)`.
2. **Pure tableau sibling** (opposite-bound conflict at level 1 -> push 2 -> `backtrack(1)` ->
   same-level `backtrack(1)` -> `backtrack(0)`).
3. **`P1-21` exact counterexample** (active IDL 3-cycle conflict `{a - b <= 0, b - c <= 0,
   c - a + 1 <= 0}` followed by non-IDL `2*d <= 4`): `lra_assert_hyp` checks `has_conflict` BEFORE
   `idl_decode_hyp`, keeping `idl_mode = 1`, `has_conflict = 1`, `n_conf = 3`, and valid witness.
4. **Ground `nt == 0` contradiction** (`1 <= 0` at level 1 -> non-IDL fallback at level 2 ->
   `backtrack(1)` stays `UNSAT (20)`, `backtrack(0)` restores `SAT (10)`).
5. Executed across **`FlatInterp` (`interpModule`)**, **`InterpVM` (`interpFlatCallBA`)**, and
   **`PrintC` (`gcc -std=c99 -O1 -fsanitize=address,undefined`)** with exact parity.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.SundanceR86IdlFallbackTest

open LeanQbe.T
open LeanQbe.T.Native
open LeanQbe.T.Frontend.C0.Cpp
open LeanQbe.T.Examples.Sundance.Src.LiraTableau
open LeanQbe.T.Examples.Sundance.Src.LraSimplex
open LeanQbe.T.Examples.Sundance.Src.LiraBb
open LeanQbe.T.Examples.Sundance.Src.FarkasEmit
open LeanQbe.T.Examples.Sundance.Src.LiraSmt2

-- Architecture-isolation guard: 0 X64/Arm64 imports.
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "Kraken.AArch64" ||
      s.startsWith "LeanQbe.T.Amd64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SundanceR86IdlFallbackTest leaked arch imports: {arch.toList}"

cpp0_decl! (wf := true, prune_inline := true) r86_idl_scens "
#include \"sundance_p1_5_farkas.hpp\"

namespace sundance::lira {

extern \"C\" u64 scen_r86_idl_fallback_and_conflict(u8 *pool, u64 pool_cap) {
  if (pool_cap < 786432ULL) { return 0ULL; }
  u64 slice = 262144ULL;

  // Case 1 (P0-22 exact counterexample): lvl0 x<=5, push1 x>=10, push2 2*y<=4 (fallback),
  // backtrack(1) MUST return UNSAT (20), backtrack(0) MUST return SAT (10).
  u64 h1 = sundance_lira_ctx_new(pool, slice, 16u, 64u, 4096u);
  if (h1 == 0ULL) { return 501ULL; }
  LiraTableau *t1 = reinterpret_cast<LiraBbState *>(h1)->tab;
  u32 *vs1 = reinterpret_cast<u32 *>(&t1->limb_scr[360u]);
  i64 *cs1 = reinterpret_cast<i64 *>(&t1->limb_scr[384u]);
  u32 vx = sundance_lira_add_var(h1, 1u, 100u, 1u);
  u32 vy = sundance_lira_add_var(h1, 1u, 101u, 1u);
  vs1[0u] = vx; cs1[0u] = 1;
  u32 hx_le5 = sundance_lira_add_hyp_i64(h1, 0u, -5, vs1, cs1, 1u);
  sundance_lira_set_hyp_meta(h1, hx_le5, 1, 200u);
  vs1[0u] = vx; cs1[0u] = -1;
  u32 hx_ge10 = sundance_lira_add_hyp_i64(h1, 0u, 10, vs1, cs1, 1u);
  sundance_lira_set_hyp_meta(h1, hx_ge10, 2, 201u);
  vs1[0u] = vy; cs1[0u] = 2;
  u32 h2y_le4 = sundance_lira_add_hyp_i64(h1, 0u, -4, vs1, cs1, 1u);
  sundance_lira_set_hyp_meta(h1, h2y_le4, 3, 202u);

  if (sundance_lira_assert_hyp(h1, hx_le5) != 1u) { return 502ULL; }
  if (sundance_lira_push(h1) != 1u) { return 503ULL; }
  if (sundance_lira_assert_hyp(h1, hx_ge10) != 1u) { return 504ULL; }
  if (sundance_lira_push(h1) != 1u) { return 505ULL; }
  if (sundance_lira_assert_hyp(h1, h2y_le4) != 1u) { return 506ULL; }
  if (t1->idl_mode != 0u) { return 507ULL; }
  sundance_lira_backtrack(h1, 1u);
  if (sundance_lira_check_lra(h1) != 20ULL) { return 508ULL; }
  if (sundance_lira_check_lira(h1) != 20ULL) { return 509ULL; }
  i32 *cl1 = reinterpret_cast<i32 *>(&t1->limb_scr[440u]);
  u32 nc1 = sundance_lira_extract_conflict_lits(h1, cl1, 8u);
  if (nc1 != 2u) { return 510ULL; }
  if (!((cl1[0u] == -1 && cl1[1u] == -2) || (cl1[0u] == -2 && cl1[1u] == -1))) { return 511ULL; }
  sundance_lira_backtrack(h1, 1u);
  if (sundance_lira_check_lra(h1) != 20ULL) { return 512ULL; }
  sundance_lira_backtrack(h1, 0u);
  if (sundance_lira_check_lra(h1) != 10ULL) { return 513ULL; }

  // Case 2 (pure tableau mode): opposite-bound conflict at lvl 1 -> push lvl 2 -> backtrack(1)
  if (sundance_lira_push(h1) != 1u) { return 514ULL; }
  if (sundance_lira_assert_hyp(h1, hx_ge10) != 1u) { return 515ULL; }
  if (sundance_lira_push(h1) != 1u) { return 516ULL; }
  if (sundance_lira_assert_hyp(h1, h2y_le4) != 1u) { return 517ULL; }
  sundance_lira_backtrack(h1, 1u);
  if (sundance_lira_check_lra(h1) != 20ULL) { return 518ULL; }
  sundance_lira_backtrack(h1, 0u);
  if (sundance_lira_check_lra(h1) != 10ULL) { return 519ULL; }

  // Case 3 (P1-21): active IDL 3-cycle conflict + non-IDL hyp must NOT wipe has_conflict/conf_hyps
  u64 h2 = sundance_lira_ctx_new(pool + slice, slice, 16u, 64u, 4096u);
  if (h2 == 0ULL) { return 520ULL; }
  LiraTableau *t2 = reinterpret_cast<LiraBbState *>(h2)->tab;
  u32 *vs2 = reinterpret_cast<u32 *>(&t2->limb_scr[360u]);
  i64 *cs2 = reinterpret_cast<i64 *>(&t2->limb_scr[384u]);
  u32 va = sundance_lira_add_var(h2, 1u, 300u, 1u);
  u32 vb = sundance_lira_add_var(h2, 1u, 301u, 1u);
  u32 vc = sundance_lira_add_var(h2, 1u, 302u, 1u);
  u32 vd = sundance_lira_add_var(h2, 1u, 303u, 1u);
  vs2[0u] = va; vs2[1u] = vb; cs2[0u] = 1; cs2[1u] = -1;
  u32 hc0 = sundance_lira_add_hyp_i64(h2, 0u, 0, vs2, cs2, 2u);
  sundance_lira_set_hyp_meta(h2, hc0, 10, 400u);
  vs2[0u] = vb; vs2[1u] = vc; cs2[0u] = 1; cs2[1u] = -1;
  u32 hc1 = sundance_lira_add_hyp_i64(h2, 0u, 0, vs2, cs2, 2u);
  sundance_lira_set_hyp_meta(h2, hc1, 11, 401u);
  vs2[0u] = vc; vs2[1u] = va; cs2[0u] = 1; cs2[1u] = -1;
  u32 hc2 = sundance_lira_add_hyp_i64(h2, 0u, 1, vs2, cs2, 2u);
  sundance_lira_set_hyp_meta(h2, hc2, 12, 402u);
  vs2[0u] = vd; cs2[0u] = 2;
  u32 h_non = sundance_lira_add_hyp_i64(h2, 0u, -4, vs2, cs2, 1u);
  sundance_lira_set_hyp_meta(h2, h_non, 13, 403u);

  if (sundance_lira_assert_hyp(h2, hc0) != 1u) { return 521ULL; }
  if (sundance_lira_push(h2) != 1u) { return 522ULL; }
  if (sundance_lira_assert_hyp(h2, hc1) != 1u) { return 523ULL; }
  if (sundance_lira_assert_hyp(h2, hc2) != 1u) { return 524ULL; }
  if (sundance_lira_check_lra(h2) != 20ULL) { return 525ULL; }
  if (t2->idl_mode != 1u || t2->has_conflict == 0u || t2->n_conf != 3u) { return 526ULL; }
  if (sundance_lira_assert_hyp(h2, h_non) != 1u) { return 527ULL; }
  if (t2->idl_mode != 1u || t2->has_conflict == 0u || t2->n_conf != 3u) { return 528ULL; }
  if (sundance_lira_check_lra(h2) != 20ULL) { return 529ULL; }
  if (sundance_lira_push(h2) != 1u) { return 530ULL; }
  sundance_lira_backtrack(h2, 1u);
  if (t2->has_conflict == 0u || t2->n_conf != 3u) { return 531ULL; }
  if (sundance_lira_check_lra(h2) != 20ULL) { return 532ULL; }
  sundance_lira_backtrack(h2, 0u);
  if (t2->has_conflict != 0u) { return 533ULL; }
  if (sundance_lira_check_lra(h2) != 10ULL) { return 534ULL; }

  // Case 4: ground nt == 0 contradiction (1 <= 0) at lvl 1 -> non-IDL fallback at lvl 2
  u64 h3 = sundance_lira_ctx_new(pool + 2ULL * slice, slice, 16u, 64u, 4096u);
  if (h3 == 0ULL) { return 535ULL; }
  LiraTableau *t3 = reinterpret_cast<LiraBbState *>(h3)->tab;
  u32 *vs3 = reinterpret_cast<u32 *>(&t3->limb_scr[360u]);
  i64 *cs3 = reinterpret_cast<i64 *>(&t3->limb_scr[384u]);
  u32 vz = sundance_lira_add_var(h3, 1u, 500u, 1u);
  u32 h_gfalse = sundance_lira_add_hyp_i64(h3, 0u, 1, vs3, cs3, 0u);
  vs3[0u] = vz; cs3[0u] = 2;
  u32 h_2z = sundance_lira_add_hyp_i64(h3, 0u, -4, vs3, cs3, 1u);
  if (sundance_lira_push(h3) != 1u) { return 536ULL; }
  if (sundance_lira_assert_hyp(h3, h_gfalse) != 1u) { return 537ULL; }
  if (sundance_lira_push(h3) != 1u) { return 538ULL; }
  if (sundance_lira_assert_hyp(h3, h_2z) != 1u) { return 539ULL; }
  sundance_lira_backtrack(h3, 1u);
  if (sundance_lira_check_lra(h3) != 20ULL) { return 540ULL; }
  sundance_lira_backtrack(h3, 0u);
  if (sundance_lira_check_lra(h3) != 10ULL) { return 541ULL; }

  return 10ULL;
}

} // namespace sundance::lira
"

private def r86TestMod : LeanQbe.T.Module :=
  { fns := sundanceLiraCoreMod.fns ++ r86_idl_scens_fns
    externs := []
    exits := [] }

#guard r86TestMod.checkAcyclic == true
#guard r86TestMod.externs.isEmpty
#guard (PrintC.ppTModule r86TestMod).isOk
#guard (PrintC.ppTHeader r86TestMod).isOk

#assert_std3 LeanQbe.T.Examples.Sundance.Src.LraSimplex.lraSimplexFns_wf
#assert_std3 LeanQbe.T.Examples.Sundance.Src.FarkasEmit.sundanceLiraCoreMod_wf

meta section
open Lean LeanQbeTest.T.Common.AxiomAudit

#eval show MetaM Unit from do
  checkAllowedAxioms
    [ ``LeanQbe.T.Examples.Sundance.Src.LraSimplex.lraSimplexFns_wf
    , ``LeanQbe.T.Examples.Sundance.Src.FarkasEmit.sundanceLiraCoreMod_wf
    ]

#eval show IO Unit from do
  -- 1. Exact QBE-IR `FlatInterp` (`interpModule`) execution
  let poolSz := 786432
  let m0 : Mem 64 := (List.replicate (poolSz + 64) (0 : UInt8)).At 0#64
  let rcFlat ← match interpModule r86TestMod 10000000 "scen_r86_idl_fallback_and_conflict"
      [i64, i64] [i64] (0#64, BitVec.ofNat 64 poolSz, ()) m0 with
    | .ok (r, ()) _ => pure r.toNat.toUInt64
    | _ => throw (IO.userError "scen_r86_idl_fallback_and_conflict: FlatInterp failed")
  unless rcFlat == 10 do
    throw (IO.userError s!"r86_idl_fallback: FlatInterp expected 10, got {rcFlat}")

  -- 2. Verified `InterpVM` (`interpFlatCallBA`) execution
  let fm := FlatModule.ofModule r86TestMod
  let abi : NativeAbi :=
    { args := #[.scratchPtr 0, .scratchLen 0]
      scratch := #[poolSz]
      outs := #[] }
  let rcVm ← match interpFlatCallBA fm "scen_r86_idl_fallback_and_conflict" abi #[] 10000000 with
    | .ok rc _ => pure rc
    | _ => throw (IO.userError "scen_r86_idl_fallback_and_conflict: InterpVM failed")
  unless rcVm == 10 do
    throw (IO.userError s!"scen_r86_idl_fallback_and_conflict: InterpVM expected 10, got {rcVm}")

  -- 3. `PrintC` C99 + ASan + UBSan execution
  let cSrc ← match PrintC.ppTModule r86TestMod with
    | .ok s => pure s | .error e => throw (IO.userError e)
  let hSrc ← match PrintC.ppTHeader r86TestMod with
    | .ok s => pure s | .error e => throw (IO.userError e)
  let stamp ← IO.monoNanosNow
  let dir : System.FilePath := s!"/tmp/sundance_r86_idl_test_{stamp}"
  IO.FS.createDirAll dir
  try
    let hFile := dir / "r86_test.h"
    let cFile := dir / "r86_test.c"
    let mFile := dir / "main.c"
    let binFile := dir / "r86_asan"
    IO.FS.writeFile hFile hSrc
    IO.FS.writeFile cFile cSrc
    let mainC :=
      "#include <stdint.h>\n#include <stdlib.h>\n#include \"r86_test.h\"\n" ++
      "int main(void) {\n" ++
      "  size_t sz = 786432;\n" ++
      "  uint8_t *p = (uint8_t *)calloc(1, sz);\n" ++
      "  if (!p) return 2;\n" ++
      "  uint64_t rc = scen_r86_idl_fallback_and_conflict((uint64_t)(uintptr_t)p, sz);\n" ++
      "  free(p);\n" ++
      "  return (rc == 10ULL) ? 0 : (int)rc;\n" ++
      "}\n"
    IO.FS.writeFile mFile mainC
    let cc ← IO.Process.output
      { cmd := "/usr/bin/gcc"
      , args := #["-std=c99", "-O1", "-fsanitize=address,undefined", "-fno-omit-frame-pointer",
                  "-fno-sanitize-recover=all", "-Wno-unused-function", "-Wno-unused-label",
                  "-Wno-unused-but-set-variable", "-I", dir.toString, "-I", "LeanQbe/T/Runtime",
                  cFile.toString, mFile.toString, "-o", binFile.toString] }
    if cc.exitCode != 0 then
      throw (IO.userError s!"gcc ASan compile failed:\n{cc.stderr}")
    let p ← IO.Process.output { cmd := binFile.toString, args := #[] }
    if p.exitCode != 0 then
      throw (IO.userError s!"r86_asan failed (rc={p.exitCode}): {p.stdout} {p.stderr}")
  finally
    IO.FS.removeDirAll dir |>.catchExceptions fun _ => pure ()
end

end LeanQbeTest.T.SundanceR86IdlFallbackTest
