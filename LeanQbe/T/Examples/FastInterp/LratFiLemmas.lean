/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.FastInterp.KitLemmas
public import LeanQbe.T.Det.Frame
public import LeanQbe.T.Examples.LratBytes.Proofs.LegacyEnv

/-!
# LratBytes FastInterp Base-0 Proofs (`FastInterp.LratFiLemmas`)

Proofs only (`0` definitions, `<= std3` axioms, ZERO C0 wrapper needed since `lrat_check_bytes`
is already null- and alignment-agnostic):
1. Structural facts (`lratBytesModule_externs`, `lratBytesModule_exits`, `lratCheckBytes_mem`,
   `lratBytesExactEnv_noExit`).
2. `lratCheckBytesExactSpec_base0`: instantiates `lratCheckBytesExactSpec` at canonical base-0
   `(0, len1, len1, len2, len1+len2, n)` over `(fiInitBytes cnf prf n).At 0`.
3. `lrat_check_bytes_base0_wp` & `lrat_check_bytes_base0_unsat_wp`: canonical `FI6`-ready base-0
   `Func.wp` proving `rc = if runLratCheckBytes cnf prf n then 1#64 else 0#64` and UNSAT soundness
   via `runLratCheckBytes_sound`.
4. `lrat_check_bytes_base0_detOutcome`, `lrat_check_bytes_base0_detOutcome_unsat`, and
   `lrat_check_bytes_base0_encoded_unsat`: Level-S + Level-A `detOutcome` corollaries.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.FastInterp

open Std.Sat
open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.LratBytes

/-! ## 1. Structural Facts & Exit-Insensitivity -/

public theorem lratBytesModule_externs : lratBytesModule.externs = [] := rfl

public theorem lratBytesModule_exits : lratBytesModule.exits = [] := rfl

public theorem lratCheckBytes_mem_module :
    ⟨"lrat_check_bytes", [i64, i64, i64, i64, i64, i64], [i64], lratCheckBytes⟩ ∈
      lratBytesModule.fns := by
  simp [lratBytesModule, lratBytesFns]

public theorem lratBytesExactEnv_noExit :
    ∀ f as bs xs m Q X X',
      lratBytesExactEnv f as bs xs m Q X → lratBytesExactEnv f as bs xs m Q X' := by
  intro f as bs xs m Q X X' h
  rcases bs with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> exact h

/-! ## 2. Base-0 `lratCheckBytesExactSpec` Instantiation & `FI6`-Ready `Func.wp` -/

private theorem lratCheckBytesExactSpec_base0 (cnf prf : List UInt8) (n : Nat)
    (hfit : cnf.length + prf.length + n < 2 ^ 64) :
    lratCheckBytesExactSpec (fiCanonArgs cnf.length prf.length n)
      ((fiInitBytes cnf prf n).At 0#64)
      (fun r m' =>
        r.1 = (if runLratCheckBytes cnf prf n then 1#64 else 0#64) ∧
        (bytes 0#64 cnf ⋆ bytes (fiPtr2 cnf.length) prf ⋆
          region (fiPtrOut cnf.length prf.length) n) m')
      (fun _ _ _ _ => False) := by
  have h12 : cnf.length + prf.length < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_right _ n) hfit
  have h1 : cnf.length < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h12
  have hc_fit : (0#64 : BitVec 64).toNat + cnf.length < 2 ^ 64 := by
    rw [BitVec.toNat_zero, Nat.zero_add]; exact h1
  have hp_fit : (fiPtr2 cnf.length).toNat + prf.length < 2 ^ 64 := by
    unfold fiPtr2; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1]; exact h12
  have hw_fit : (fiPtrOut cnf.length prf.length).toNat + n < 2 ^ 64 := by
    unfold fiPtrOut; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h12]; exact hfit
  have hbytes : (bytes 0#64 cnf ⋆ bytes (fiPtr2 cnf.length) prf ⋆
      region (fiPtrOut cnf.length prf.length) n) =
      (Eq (cnf.At 0#64) ⋆ Eq (prf.At (fiPtr2 cnf.length)) ⋆
        region (fiPtrOut cnf.length prf.length) n) := by unfold bytes; ac_rfl
  refine ⟨0#64, fiPtr2 cnf.length, fiPtrOut cnf.length prf.length, cnf, prf, n, emp,
    rfl, hc_fit, hp_fit, hw_fit, ?_, fun r m' hr hm' => ?_⟩
  · rw [Std.ExtHashMap.sep_emp, ← hbytes]; exact fiInitMem_to_regions (Nat.le_of_lt hfit)
  · rw [Std.ExtHashMap.sep_emp, ← hbytes] at hm'; exact ⟨hr, hm'⟩

/-- Canonical `FI6`-ready base-0 `Func.wp` directly wrapping `lratCheckBytesExactSpec`:
pins the exact return code `r.1 = if runLratCheckBytes cnf prf n then 1#64 else 0#64` and
restores `(bytes 0 cnf ⋆ bytes len1 prf ⋆ region (len1+len2) n) m'`. -/
public theorem lrat_check_bytes_base0_wp (cnf prf : List UInt8) (n : Nat)
    (hfit : cnf.length + prf.length + n < 2 ^ 64) :
    Func.wp (Env.ofModule lratBytesModule lratBytesExactEnv) lratCheckBytes
      (fiCanonArgs cnf.length prf.length n)
      ((fiInitBytes cnf prf n).At 0#64)
      (fun r m' =>
        r.1 = (if runLratCheckBytes cnf prf n then 1#64 else 0#64) ∧
        (bytes 0#64 cnf ⋆ bytes (fiPtr2 cnf.length) prf ⋆
          region (fiPtrOut cnf.length prf.length) n) m')
      (fun _ _ _ _ => False) :=
  lratBytesExactEnv_moduleOk.ofModule.wp_mem lratCheckBytes_mem_module
    ⟨List.mem_append_left _ (List.mem_map_of_mem lratCheckBytes_mem_module),
      lratCheckBytesExactSpec_base0 cnf prf n hfit⟩

private theorem runLratCheckBytes_unsat_of_ite {cnf prf : List UInt8} {n : Nat}
    {r : BitVec 64} (hr : r = (if runLratCheckBytes cnf prf n then 1#64 else 0#64))
    (h1 : r = 1#64) : ∃ f : CNF Nat, parseDimacs cnf = some f ∧ f.Unsat := by
  by_cases hrun : runLratCheckBytes cnf prf n = true
  · exact runLratCheckBytes_sound hrun
  · simp [hrun] at hr; rw [hr] at h1; exact absurd h1 (by decide)

/-- Canonical `FI6`-ready base-0 `Func.wp` with UNSAT soundness corollary via
`runLratCheckBytes_sound`: `rc ∈ {0, 1}`, exact `rc = if runLratCheckBytes ... then 1 else 0`,
and `rc = 1 → ∃ f, parseDimacs cnf = some f ∧ f.Unsat`. -/
public theorem lrat_check_bytes_base0_unsat_wp (cnf prf : List UInt8) (n : Nat)
    (hfit : cnf.length + prf.length + n < 2 ^ 64) :
    Func.wp (Env.ofModule lratBytesModule lratBytesExactEnv) lratCheckBytes
      (fiCanonArgs cnf.length prf.length n)
      ((fiInitBytes cnf prf n).At 0#64)
      (fun r m' =>
        r.1 = (if runLratCheckBytes cnf prf n then 1#64 else 0#64) ∧
        (r.1 = 1#64 → ∃ f : CNF Nat, parseDimacs cnf = some f ∧ f.Unsat) ∧
        (bytes 0#64 cnf ⋆ bytes (fiPtr2 cnf.length) prf ⋆
          region (fiPtrOut cnf.length prf.length) n) m')
      (fun _ _ _ _ => False) :=
  wp_mono (fun _ _ h => ⟨h.1, fun h1 => runLratCheckBytes_unsat_of_ite h.1 h1, h.2⟩)
    (fun _ _ _ _ h => h) (lratCheckBytes Val Cont (fiCanonArgs cnf.length prf.length n))
    ((fiInitBytes cnf prf n).At 0#64) (lrat_check_bytes_base0_wp cnf prf n hfit)

/-! ## 3. Level-S + Level-A `detOutcome` & UNSAT Corollaries -/

/-- Level-S + Level-A operational determinism corollary at base-0 for `lratBytesModule`:
`detOutcome` returns exact `if runLratCheckBytes cnf prf n then 1#64 else 0#64`, preserves the
3-buffer footprint, and terminates in finite fuel. -/
public theorem lrat_check_bytes_base0_detOutcome (cnf prf : List UInt8) (n : Nat)
    (hfit : cnf.length + prf.length + n < 2 ^ 64) :
    let fn : Fn := ⟨"lrat_check_bytes", [i64, i64, i64, i64, i64, i64], [i64], lratCheckBytes⟩
    let out := detOutcome lratBytesModule fn
      (fiCanonArgs cnf.length prf.length n) ((fiInitBytes cnf prf n).At 0#64)
    (out.1.1 = (if runLratCheckBytes cnf prf n then 1#64 else 0#64) ∧
      (bytes 0#64 cnf ⋆ bytes (fiPtr2 cnf.length) prf ⋆
        region (fiPtrOut cnf.length prf.length) n) out.2) ∧
      ∃ fuel, interpFn lratBytesModule fuel fn
        (fiCanonArgs cnf.length prf.length n) ((fiInitBytes cnf prf n).At 0#64) =
        .ok out.1 out.2 := by
  haveI : ModuleNoStackAlloc lratBytesModule := ⟨by t_kernel_rfl⟩
  exact detOutcome_spec (Q := fun r m' =>
    r.1 = (if runLratCheckBytes cnf prf n then 1#64 else 0#64) ∧
    (bytes 0#64 cnf ⋆ bytes (fiPtr2 cnf.length) prf ⋆
      region (fiPtrOut cnf.length prf.length) n) m')
    lratBytesExactEnv_moduleOk rfl lratCheckBytes_mem_module
    (lratCheckBytesExactSpec_base0 cnf prf n hfit)

/-- UNSAT soundness corollary on `detOutcome` at base-0 via `runLratCheckBytes_sound`. -/
public theorem lrat_check_bytes_base0_detOutcome_unsat (cnf prf : List UInt8) (n : Nat)
    (hfit : cnf.length + prf.length + n < 2 ^ 64)
    (h1 : (detOutcome lratBytesModule
      ⟨"lrat_check_bytes", [i64, i64, i64, i64, i64, i64], [i64], lratCheckBytes⟩
      (fiCanonArgs cnf.length prf.length n) ((fiInitBytes cnf prf n).At 0#64)).1.1 = 1#64) :
    ∃ f : CNF Nat, parseDimacs cnf = some f ∧ f.Unsat :=
  runLratCheckBytes_unsat_of_ite (lrat_check_bytes_base0_detOutcome cnf prf n hfit).1.1 h1

/-- Direct encoded-CNF UNSAT corollary at base-0: if `lrat_check_bytes` returns `1#64` on
`encodeDimacs f` for any `ValidDimacsCnf f`, then `f.Unsat`. -/
public theorem lrat_check_bytes_base0_encoded_unsat {f : CNF Nat} (hv : ValidDimacsCnf f)
    (prf : List UInt8) (n : Nat)
    (hfit : (encodeDimacs f).length + prf.length + n < 2 ^ 64)
    (h1 : (detOutcome lratBytesModule
      ⟨"lrat_check_bytes", [i64, i64, i64, i64, i64, i64], [i64], lratCheckBytes⟩
      (fiCanonArgs (encodeDimacs f).length prf.length n)
      ((fiInitBytes (encodeDimacs f) prf n).At 0#64)).1.1 = 1#64) :
    f.Unsat := by
  obtain ⟨f', hparse, hunsat⟩ :=
    lrat_check_bytes_base0_detOutcome_unsat (encodeDimacs f) prf n hfit h1
  rw [parseDimacs_encodeDimacs hv, Option.some.injEq] at hparse
  exact hparse ▸ hunsat

end LeanQbe.T.Examples.FastInterp
