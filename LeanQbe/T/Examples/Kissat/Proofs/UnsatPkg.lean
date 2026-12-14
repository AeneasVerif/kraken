/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.UnsatPkg
public import LeanQbe.T.Examples.Kissat.Proofs.Lib.ContractLemmas
import LeanQbe.T.InlineLemmas
import LeanQbe.T.Logic.MemLemmas
import Std.Internal.Sat.CNF

/-!
# FullMem-Free Top-Level UNSAT Soundness & NV Lifts (`Proofs.UnsatPkg`)

Pure, `FullMem`-free theorems for `Spec.UnsatPkg` (`0` `Proof.*` imports, `0` `public section`):
1. Concrete `8,192 B` / `6,144 B` `Mem 64` UNSAT payload and bound lemmas (`nvM6*`, `m6Nv*`).
2. Generic UNSAT soundness and concrete non-vacuity lifts (`fid_solve_bytes_sound_of_fn`,
   `fid_solve_bytes_host_sound`, `fid_unsat_nv_of_fn`, `moduleCheckAcyclic_of_moduleOk`,
   `fullM6_unsat_nv`, `solveBytesSpec_xfree`) backed by canonical `Spec.Solver.solveBytesSpec`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Spec

open Std Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open Kraken.Bedrock2.Test

private theorem nv_sep_append {P Q : Mem 64 → Prop} {a b : BitVec 64} {bs1 bs2 : List UInt8}
    (hb : b = a + BitVec.ofNat 64 bs1.length) (hlen : bs1.length + bs2.length ≤ 2 ^ 64)
    (h1 : P (bs1.At a)) (h2 : Q (bs2.At b)) : (P ⋆ Q) ((bs1 ++ bs2).At a) := by
  have heq := congrFun (Mem.At_append_sep bs1 bs2 a hlen) ((bs1 ++ bs2).At a)
  rw [← hb] at heq
  exact sep_mono2 (fun _ h => h ▸ h1) (fun _ h => h ▸ h2) _ (heq.mp rfl)

public theorem parseDimacs_fullNvUnsatBytes :
    parseDimacs fullNvUnsatBytes = some fullNvUnsatCnf := rfl

public theorem nvM6UnsatWorkPtr_eq_fullNvWorkPtr :
    nvM6UnsatWorkPtr = fullNvWorkPtr nvM6UnsatBytes := rfl

public theorem nvM6_payload_sep (cnfBytes : List UInt8) (hlen : cnfBytes.length ≤ 4096) :
    (bytes nvM6CnfPtr cnfBytes ⋆ region (fullNvWorkPtr cnfBytes) nvM6WorkLen)
      ((cnfBytes ++ List.replicate nvM6WorkLen 0).At nvM6CnfPtr) :=
  nv_sep_append rfl
    (by unfold nvM6WorkLen; rw [List.length_replicate]; omega)
    rfl ⟨List.replicate nvM6WorkLen 0, List.length_replicate, rfl⟩

public theorem nvM6UnsatInitMem_sep :
    (bytes nvM6CnfPtr nvM6UnsatBytes ⋆ region nvM6UnsatWorkPtr nvM6WorkLen)
      nvM6UnsatInitMem := by
  rw [nvM6UnsatWorkPtr_eq_fullNvWorkPtr]
  exact nvM6_payload_sep nvM6UnsatBytes (by decide)

public theorem parseDimacs_nvM6UnsatBytes :
    parseDimacs nvM6UnsatBytes = some nvM6UnsatCnf :=
  parseDimacs_fullNvUnsatBytes

public theorem nvM6UnsatCnf_unsat : nvM6UnsatCnf.Unsat := by
  rw [CNF.unsat_iff_not_sat]; intro α hsat
  rw [nvM6UnsatCnf, fullNvUnsatCnf, CNF.sat_add, CNF.sat_add] at hsat
  rcases hsat with ⟨hc2, hc1, _⟩
  rw [CNF.Clause.sat_iff_exists_mem_eq] at hc1 hc2
  obtain ⟨⟨v1, p1⟩, hm1, he1⟩ := hc1; obtain ⟨⟨v2, p2⟩, hm2, he2⟩ := hc2
  rw [← CNF.Clause.mem_literals_iff] at hm1 hm2; simp at hm1 hm2
  rcases hm1 with ⟨rfl, rfl⟩; rcases hm2 with ⟨rfl, rfl⟩; exact nomatch (he1.symm.trans he2)

public theorem nvM6Unsat_header :
    parseHeader nvM6UnsatBytes = some (1, 2, nvM6UnsatBytes.drop 9) := rfl

public theorem nvM6Unsat_unitTrace :
    UnitUnsatTrace 1 (List.replicate 2 0#8) (nvM6UnsatBytes.drop 9) 2 := by
  have hcl1 : parseClause 1 (nvM6UnsatBytes.drop 9) =
      some (CNF.Clause.ofLiterals [kissatLitToDimacsLiteral 0], nvM6UnsatBytes.drop 13) := rfl
  have hcl2 : parseClause 1 (nvM6UnsatBytes.drop 13) =
      some (CNF.Clause.ofLiterals [kissatLitToDimacsLiteral 1], nvM6UnsatBytes.drop 18) := rfl
  exact UnitUnsatTrace.step (l := 0) (by decide) hcl1 (by decide)
    (UnitUnsatTrace.conflict (l := 1) (by decide) hcl2 (by decide) ⟨CNF.empty, rfl⟩)

public theorem not_fullInitAvailInsufficient_of_le {avail mv nc : Nat}
    (hge : fullFixedBytes mv + nc * 40 + 136 ≤ avail) (hnc : nc ≤ 122) :
    ¬ fullInitAvailInsufficient avail mv nc := by
  rintro (hlt | ⟨max_v, _, _, h8192, hrem⟩)
  · omega
  · unfold fullInitMaxDynBytes at hrem
    split at hrem <;> omega

public theorem nvM6_unsat_bound :
    fullUnitUnsatWorkOk 1 2 nvM6WorkLen := by
  unfold fullUnitUnsatWorkOk nvM6WorkLen fullM6ExtBytes fullFixedBytes valsBytes markBytes
    u32FullBytes fullMinDepthOf
  decide

public theorem m6NvWorkLen_eq : m6NvWorkLen = 6144 := rfl

public theorem m6NvPayload_eq (cnfBytes : List UInt8) :
    m6NvPayload cnfBytes = cnfBytes ++ List.replicate 6144 0 := rfl

public theorem m6NvPayload_length (cnfBytes : List UInt8) :
    (m6NvPayload cnfBytes).length = cnfBytes.length + m6NvWorkLen := by
  simp only [m6NvPayload, List.length_append, List.length_replicate]

public theorem m6NvPayload_sep (cnfBytes : List UInt8) (hcb : cnfBytes.length ≤ 2048) :
    (bytes nvM6CnfPtr cnfBytes ⋆ region (fullNvWorkPtr cnfBytes) m6NvWorkLen)
      ((m6NvPayload cnfBytes).At nvM6CnfPtr) :=
  nv_sep_append rfl
    (by unfold m6NvWorkLen; rw [List.length_replicate]; omega)
    rfl ⟨List.replicate m6NvWorkLen 0, List.length_replicate, rfl⟩

public theorem m6Nv_unsat_bound :
    fullUnitUnsatWorkOk 1 2 m6NvWorkLen := by
  unfold fullUnitUnsatWorkOk m6NvWorkLen fullM6ExtBytes fullFixedBytes valsBytes markBytes
    u32FullBytes fullMinDepthOf
  decide

/-- Canonical `Solver.solveBytesSpec` is exit-insensitive (`XFree`). -/
public theorem solveBytesSpec_xfree : Solver.solveBytesSpec.XFree := by
  unfold Solver.solveBytesSpec
  exact Spec.Lib.FnContract.toSpec_xfree _

/-- Generic byte-level UNSAT soundness for any `kissat_solve_bytes` function `body` in `M.fns`
under `ModuleOk Γ M` and canonical `Solver.solveBytesSpec`. -/
public theorem fid_solve_bytes_sound_of_fn {Γ : Env} {M : LeanQbe.T.Module}
    {body : Func [i64, i64, i64, i64, i64] [i64]}
    (hM : ModuleOk Γ M)
    (hMem : (⟨"kissat_solve_bytes", [i64, i64, i64, i64, i64], [i64], body⟩ : Fn) ∈ M.fns)
    (hSb : ∀ a m Q X, Solver.solveBytesSpec a m Q X →
      Γ "kissat_solve_bytes" [i64, i64, i64, i64, i64] [i64] a m Q X)
    {cnf_ptr work_ptr fuel : BitVec 64} {cnfBytes : List UInt8}
    {wlen : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hcfit : cnf_ptr.toNat + cnfBytes.length < 2 ^ 64)
    (hwfit : work_ptr.toNat + wlen < 2 ^ 64)
    (hm : (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ R) m) :
    Func.wp Γ body
      (cnf_ptr, BitVec.ofNat 64 cnfBytes.length, work_ptr, BitVec.ofNat 64 wlen, fuel, ()) m
      (fun rs m' =>
        match rs with
        | (r, ()) =>
          (r = 0#64 ∨ r = 10#64 ∨ r = 20#64) ∧
          (r = 20#64 → ∃ cnf, parseDimacs cnfBytes = some cnf ∧ cnf.Unsat) ∧
          (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ R) m')
      (fun _ _ _ _ => False) := by
  obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hMem
  have hfn := (hM.fnsOk pre _ post hsplit).2.2
  refine hfn _ m _ (fun _ _ _ _ => False) (hSb _ m _ _ ?_)
  unfold Solver.solveBytesSpec
  refine Spec.Lib.FnContract.intro (cnfBytes, wlen) R ⟨rfl, rfl, hcfit, hwfit⟩ hm ?_
  rintro ⟨r, ⟨⟩⟩ ⟨⟩ m' ⟨hdom, h20, _⟩ hm'
  exact ⟨hdom, h20, hm'⟩

/-- Host-framed machine-memory UNSAT lift (`(Eq m' ⋆ F_host) st_dmem`). -/
public theorem fid_solve_bytes_host_sound
    {cnf_ptr work_ptr : BitVec 64} {cnfBytes : List UInt8} {wlen : Nat}
    {R F_host : Mem 64 → Prop} {r : BitVec 64} {m' st_dmem : Mem 64}
    (hpost :
      (r = 0#64 ∨ r = 10#64 ∨ r = 20#64) ∧
      (r = 20#64 → ∃ cnf, parseDimacs cnfBytes = some cnf ∧ cnf.Unsat) ∧
      (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ R) m')
    (hhost : (Eq m' ⋆ F_host) st_dmem) :
    (r = 0#64 ∨ r = 10#64 ∨ r = 20#64) ∧
    (r = 20#64 → ∃ cnf, parseDimacs cnfBytes = some cnf ∧ cnf.Unsat) ∧
    (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ R ⋆ F_host) st_dmem :=
  ⟨hpost.1, hpost.2.1, sep_mono (fun _ hm0 => by subst hm0; exact hpost.2.2) hhost⟩

/-- Generic concrete `8,192 B` `Mem 64` UNSAT non-vacuity (`r = 20#64`, `XPost := False`) for any
`kissat_solve_bytes` function `body` in `M.fns` backed by `Solver.solveBytesSpec`. -/
public theorem fid_unsat_nv_of_fn {Γ : Env} {M : LeanQbe.T.Module}
    {body : Func [i64, i64, i64, i64, i64] [i64]}
    (hM : ModuleOk Γ M)
    (hMem : (⟨"kissat_solve_bytes", [i64, i64, i64, i64, i64], [i64], body⟩ : Fn) ∈ M.fns)
    (hSb : ∀ a m Q X, Solver.solveBytesSpec a m Q X →
      Γ "kissat_solve_bytes" [i64, i64, i64, i64, i64] [i64] a m Q X) :
    Func.wp Γ body
      (nvM6CnfPtr, BitVec.ofNat 64 nvM6UnsatBytes.length,
        nvM6UnsatWorkPtr, BitVec.ofNat 64 nvM6WorkLen, 16#64, ())
      nvM6UnsatInitMem
      (fun rs m' =>
        match rs with
        | (r, ()) =>
          r = 20#64 ∧ nvM6UnsatCnf.Unsat ∧
          (bytes nvM6CnfPtr nvM6UnsatBytes ⋆ region nvM6UnsatWorkPtr nvM6WorkLen) m')
      (fun _ _ _ _ => False) := by
  obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hMem
  have hfn := (hM.fnsOk pre _ post hsplit).2.2
  have hm0 :
      (bytes nvM6CnfPtr nvM6UnsatBytes ⋆ region nvM6UnsatWorkPtr nvM6WorkLen ⋆ emp)
        nvM6UnsatInitMem := by
    rw [Std.ExtHashMap.sep_emp]
    exact nvM6UnsatInitMem_sep
  refine hfn _ nvM6UnsatInitMem _ (fun _ _ _ _ => False) (hSb _ nvM6UnsatInitMem _ _ ?_)
  unfold Solver.solveBytesSpec
  refine Spec.Lib.FnContract.intro (nvM6UnsatBytes, nvM6WorkLen) emp
    ⟨rfl, rfl, by decide, by decide⟩ hm0 ?_
  rintro ⟨r, ⟨⟩⟩ ⟨⟩ m' ⟨_, _, htr⟩ hm'
  have hr20 := htr ⟨1, 2, 9, by decide, by decide, by decide, nvM6_unsat_bound, by decide,
    nvM6Unsat_header, nvM6Unsat_unitTrace⟩
  rw [Std.ExtHashMap.sep_emp] at hm'
  exact ⟨hr20, nvM6UnsatCnf_unsat, hm'⟩

/-- Reconstructs `M.checkAcyclic = true` in `O(1)` from `ModuleOk Γ M`. -/
public theorem moduleCheckAcyclic_of_moduleOk {Γ : Env} {M : LeanQbe.T.Module}
    (hM : ModuleOk Γ M) : M.checkAcyclic = true := by
  simp only [LeanQbe.T.Module.checkAcyclic, Bool.and_eq_true]
  refine ⟨listNodup_iff.mpr hM.nodup,
    checkFnsCallsOk_of_forall _ _ [] _ fun pre fn post hsp => ?_⟩
  simpa using (hM.fnsOk pre fn post hsp).2.1

/-- Concrete Tier-3b UNSAT non-vacuity (`fullM6_unsat_nv`):
For ANY `solveBody` satisfying `Solver.solveBytesSpec` on concrete `8,192 B`
`nvM6UnsatInitMem` (`(x1) ∧ (~x1)`), deterministically yields `r = 20#64`, `nvM6UnsatCnf.Unsat`,
and restored workspace region (`XPost := False`, `<= std3`). -/
public theorem fullM6_unsat_nv (Γ : Env) (solveBody : Func [i64, i64, i64, i64, i64] [i64])
    (hwp : ∀ (a : Tup Val [i64, i64, i64, i64, i64]) (m : Mem 64)
      (Q : Post [i64]) (X : XPost),
      Solver.solveBytesSpec a m Q X → Func.wp Γ solveBody a m Q X) :
    Func.wp Γ solveBody
      (nvM6CnfPtr, BitVec.ofNat 64 nvM6UnsatBytes.length,
        nvM6UnsatWorkPtr, BitVec.ofNat 64 nvM6WorkLen, 16#64, ())
      nvM6UnsatInitMem
      (fun rs m' =>
        match rs with
        | (r, ()) =>
          r = 20#64 ∧ nvM6UnsatCnf.Unsat ∧
          (bytes nvM6CnfPtr nvM6UnsatBytes ⋆ region nvM6UnsatWorkPtr nvM6WorkLen) m')
      (fun _ _ _ _ => False) := by
  have hm0 : (bytes nvM6CnfPtr nvM6UnsatBytes ⋆ region nvM6UnsatWorkPtr nvM6WorkLen ⋆ emp)
      nvM6UnsatInitMem := by
    rw [Std.ExtHashMap.sep_emp]
    exact nvM6UnsatInitMem_sep
  refine hwp _ _ _ _ ?_
  unfold Solver.solveBytesSpec
  refine Spec.Lib.FnContract.intro (nvM6UnsatBytes, nvM6WorkLen) emp
    ⟨rfl, rfl, by decide, by decide⟩ hm0 ?_
  rintro ⟨r, ⟨⟩⟩ ⟨⟩ m' ⟨_, _, htr⟩ hm'
  have hr20 := htr ⟨1, 2, 9, by decide, by decide, by decide, nvM6_unsat_bound, by decide,
    nvM6Unsat_header, nvM6Unsat_unitTrace⟩
  rw [Std.ExtHashMap.sep_emp] at hm'
  exact ⟨hr20, nvM6UnsatCnf_unsat, hm'⟩

/-- Canonical `Solver.solveBytesDualSpec` is exit-insensitive (`XFree`). -/
public theorem solveBytesDualSpec_xfree : Solver.solveBytesDualSpec.XFree := by
  unfold Solver.solveBytesDualSpec
  exact Spec.Lib.FnContract.toSpec_xfree _

/-- Canonical `Solver.solveBytesSeededDualSpec` is exit-insensitive (`XFree`). -/
public theorem solveBytesSeededDualSpec_xfree : Solver.solveBytesSeededDualSpec.XFree := by
  unfold Solver.solveBytesSeededDualSpec
  exact Spec.Lib.FnContract.toSpec_xfree _

/-- Dual SAT+UNSAT specification strictly refines UNSAT-only `Solver.solveBytesSpec`. -/
public theorem solveBytesSpec_le_dual :
    Solver.solveBytesSpec.Le Solver.solveBytesDualSpec := by
  rintro ⟨cp, cl, wp, wl, fuel, ⟨⟩⟩ m Q X ⟨⟨bs, w⟩, R, hpre, hm, hk⟩
  exact ⟨(bs, w), R, hpre, hm, fun ⟨r, ()⟩ () m' ⟨hpost, _⟩ hm' =>
    hk (r, ()) () m' hpost hm'⟩

/-- Generic byte-level dual SAT+UNSAT soundness for any `kissat_solve_bytes` function `body`
in `M.fns` under `ModuleOk Γ M` and canonical `Solver.solveBytesDualSpec`. -/
public theorem fid_solve_bytes_dual_sound_of_fn {Γ : Env} {M : LeanQbe.T.Module}
    {body : Func [i64, i64, i64, i64, i64] [i64]}
    (hM : ModuleOk Γ M)
    (hMem : (⟨"kissat_solve_bytes", [i64, i64, i64, i64, i64], [i64], body⟩ : Fn) ∈ M.fns)
    (hSb : ∀ a m Q X, Solver.solveBytesDualSpec a m Q X →
      Γ "kissat_solve_bytes" [i64, i64, i64, i64, i64] [i64] a m Q X)
    {cnf_ptr work_ptr fuel : BitVec 64} {cnfBytes : List UInt8}
    {wlen : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hcfit : cnf_ptr.toNat + cnfBytes.length < 2 ^ 64)
    (hwfit : work_ptr.toNat + wlen < 2 ^ 64)
    (hm : (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ R) m) :
    Func.wp Γ body
      (cnf_ptr, BitVec.ofNat 64 cnfBytes.length, work_ptr, BitVec.ofNat 64 wlen, fuel, ()) m
      (fun rs m' =>
        match rs with
        | (r, ()) =>
          (r = 0#64 ∨ r = 10#64 ∨ r = 20#64) ∧
          (r = 20#64 → ∃ cnf, parseDimacs cnfBytes = some cnf ∧ cnf.Unsat) ∧
          (r = 10#64 → ∃ cnf α, parseDimacs cnfBytes = some cnf ∧ cnf.Sat α) ∧
          (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ R) m')
      (fun _ _ _ _ => False) := by
  obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hMem
  have hfn := (hM.fnsOk pre _ post hsplit).2.2
  refine hfn _ m _ (fun _ _ _ _ => False) (hSb _ m _ _ ?_)
  unfold Solver.solveBytesDualSpec
  refine Spec.Lib.FnContract.intro (cnfBytes, wlen) R ⟨rfl, rfl, hcfit, hwfit⟩ hm ?_
  rintro ⟨r, ⟨⟩⟩ ⟨⟩ m' ⟨⟨hdom, h20, _⟩, h10⟩ hm'
  exact ⟨hdom, h20, h10, hm'⟩

/-- Host-framed machine-memory dual SAT+UNSAT lift (`(Eq m' ⋆ F_host) st_dmem`). -/
public theorem fid_solve_bytes_dual_host_sound
    {cnf_ptr work_ptr : BitVec 64} {cnfBytes : List UInt8} {wlen : Nat}
    {R F_host : Mem 64 → Prop} {r : BitVec 64} {m' st_dmem : Mem 64}
    (hpost :
      (r = 0#64 ∨ r = 10#64 ∨ r = 20#64) ∧
      (r = 20#64 → ∃ cnf, parseDimacs cnfBytes = some cnf ∧ cnf.Unsat) ∧
      (r = 10#64 → ∃ cnf α, parseDimacs cnfBytes = some cnf ∧ cnf.Sat α) ∧
      (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ R) m')
    (hhost : (Eq m' ⋆ F_host) st_dmem) :
    (r = 0#64 ∨ r = 10#64 ∨ r = 20#64) ∧
    (r = 20#64 → ∃ cnf, parseDimacs cnfBytes = some cnf ∧ cnf.Unsat) ∧
    (r = 10#64 → ∃ cnf α, parseDimacs cnfBytes = some cnf ∧ cnf.Sat α) ∧
    (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ R ⋆ F_host) st_dmem :=
  ⟨hpost.1, hpost.2.1, hpost.2.2.1,
    sep_mono (fun _ hm0 => by subst hm0; exact hpost.2.2.2) hhost⟩

end LeanQbe.T.Examples.Kissat.Spec
