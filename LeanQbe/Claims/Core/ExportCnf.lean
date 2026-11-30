module

public import LeanQbe.T.Examples.Kissat.ExportCnfEntryProof0
import LeanQbe.T.Examples.Kissat.ExportCnfEntryProof

/-!
# Kissat Simplify-Export Entry Soundness (`LeanQbe/Claims/Core/ExportCnf.lean`)

## Plain-English Claim
`kissat_simplify_export_bytes_sound` verifies the typed QBE IR entry function
`kissat_simplify_export_bytes_body` on `Mem 64`: given disjoint input DIMACS bytes, workspace
region, and output descriptor/buffer (plus caller assumptions for externs `kissat_init_workspace`
and `kissat_simplify_export_loaded`), execution returns status `r ∈ {0#64, 1#64, 10#64, 20#64}`,
preserves frame memory `R`, and whenever `r ≠ 0#64` (`0 < out_len ≤ buf.length`), the written
`outBytes` parse via `parseDimacs` to `cnfOut` preserving UNSAT (`cnfOut.Unsat → F0.Unsat`, with
`r = 20#64` directly witnessing `F0.Unsat`).

## Trusted Definitions (TCB)
* DIMACS parser and CNF semantics (`parseDimacs`, `parseHeader`, `CNF.Unsat`).
* Separation predicates and extern contracts (`exportOutMem`, `fullM6MemInitExactSpec`,
  `kissatSimplifyExportLoadedSpec`, `UnitUnsatTrace`).
* QBE IR AST and WP semantics (`kissat_simplify_export_bytes_body`, `Func.wp`, `Mem 64`).

## Explicit Non-Claims / Known Gaps (at `03105688`)
* **IR-only `12`-function module with `4` externs**: Verified at IR `Func.wp` / `ModuleOk` level
  for `exportCnfEntryMod` (`12` IR functions, `4` extern declarations including
  `kissat_init_workspace` and `kissat_simplify_export_loaded` assumed in `Γ`); NOT linked into an
  x86-64 or AArch64 `LinkedCert`.
* **UNSAT preservation only, NOT full equisatisfiability**: Proves `cnfOut.Unsat → F0.Unsat` (and
  `r = 20#64 → F0.Unsat`), not converse `F0.Unsat → cnfOut.Unsat` or model extension.
* Standard Lean kernel axioms (`propext`, `Classical.choice`, `Quot.sound`) only.
-/

set_option autoImplicit false

namespace LeanQbe.Claims.Core.ExportCnf

open Std.Sat
open Kraken
open LeanQbe.T
open LeanQbe.T.Examples.LratBytes
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Src
open LeanQbe.T.Examples.Kissat.Ref hiding isDimacsWs isDimacsDigit dimacsBound
  parseHeader parseClauseAux parseClause parseClauses parseDimacs
open LeanQbe.T.Examples.Kissat.Proof.Spec hiding
  fullM6WorkBase fullM6WorkHdr m6ExtAddr_fullM6WorkHdr
  region_work_to_m6_workBase region_work_from_m6_hdrMem
open LeanQbe.T.Examples.Kissat.ExportCnfFmt
open LeanQbe.T.Examples.Kissat.ExportCnfState
open LeanQbe.T.Examples.Kissat.ExportCnfEntry
open LeanQbe.T.Examples.Kissat.ExportCnfEntryProof

public section

/-- IR WP soundness for `kissat_simplify_export_bytes_body` (`std3` axioms only). -/
theorem kissat_simplify_export_bytes_sound (Γ : Env)
    (hMemInit : ∀ a m Q X, fullM6MemInitExactSpec a m Q X →
      Γ "kissat_init_workspace" [i64, i64, i64, i64, i64] [i64] a m Q X)
    (hLoaded : ∀ a m Q X, kissatSimplifyExportLoadedSpec a m Q X →
      Γ "kissat_simplify_export_loaded" [i64, i64, i64] [i64] a m Q X)
    {cnf_ptr work_ptr fuel outDesc out_ptr old_len : BitVec 64}
    {cnfBytes buf : List UInt8} {wlen : Nat} {R : Mem 64 → Prop} {m : Mem 64} {X : XPost}
    (hcfit : cnf_ptr.toNat + cnfBytes.length < 2 ^ 64)
    (hwfit : work_ptr.toNat + wlen < 2 ^ 64)
    (hout_ne : outDesc ≠ 0#64) (hout_al : (outDesc &&& 7#64) = 0#64)
    (hout_fit : outDesc.toNat + 24 < 2 ^ 64)
    (hcap : buf.length < 2 ^ 64) (hout_nz : 0 < buf.length → out_ptr ≠ 0#64)
    (hout_fit2 : out_ptr.toNat + buf.length < 2 ^ 64)
    (hm : (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆
      exportOutMem outDesc out_ptr (BitVec.ofNat 64 buf.length) old_len ⋆
      bytes out_ptr buf ⋆ R) m) :
    Func.wp Γ kissat_simplify_export_bytes_body
      (cnf_ptr, BitVec.ofNat 64 cnfBytes.length, work_ptr,
        BitVec.ofNat 64 wlen, fuel, outDesc, ()) m
      (fun (r, ()) m' =>
        ∃ (outBytes : List UInt8) (out_len : Nat),
          (r = 0#64 ∨ r = 1#64 ∨ r = 10#64 ∨ r = 20#64) ∧
          out_len < 2 ^ 64 ∧
          (0 < out_len ∧ out_len ≤ buf.length ↔ r ≠ 0#64) ∧
          (r = 0#64 →
            (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆
              exportOutMem outDesc out_ptr (BitVec.ofNat 64 buf.length)
                (BitVec.ofNat 64 out_len) ⋆ bytes out_ptr buf ⋆ R) m') ∧
          (0 < out_len ∧ out_len ≤ buf.length →
            outBytes.length = out_len ∧
            (∃ F0 cnfOut, parseDimacs cnfBytes = some F0 ∧
              parseDimacs outBytes = some cnfOut ∧ (cnfOut.Unsat → F0.Unsat)) ∧
            (r = 20#64 → outBytes = unsatDimacsBytes ∧
              ∃ F0, parseDimacs cnfBytes = some F0 ∧ F0.Unsat) ∧
            (r = 10#64 → outBytes = satEmptyDimacsBytes ∧
              ∃ F0, parseDimacs cnfBytes = some F0) ∧
            (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆
              exportOutMem outDesc out_ptr (BitVec.ofNat 64 buf.length)
                (BitVec.ofNat 64 out_len) ⋆
              bytes out_ptr (outBytes ++ buf.drop out_len) ⋆ R) m') ∧
          (∀ mv nc i0,
            cnf_ptr ≠ 0#64 → work_ptr ≠ 0#64 → 0 < fuel.toNat →
            fullAlignPad work_ptr + fullM6HdrTotalBytes ≤ wlen →
            fullAlignPad work_ptr + fullM6ExtBytes + fullFixedBytes mv + nc * 40 + 136 ≤ wlen →
            i0 ≤ cnfBytes.length →
            parseHeader cnfBytes = some (mv, nc, cnfBytes.drop i0) →
            UnitUnsatTrace mv (List.replicate (2 * mv) 0#8) (cnfBytes.drop i0) nc →
            12 ≤ buf.length → r = 20#64))
      X :=
  LeanQbe.T.Examples.Kissat.ExportCnfEntryProof.kissat_simplify_export_bytes_sound
    Γ hMemInit hLoaded hcfit hwfit hout_ne hout_al hout_fit hcap hout_nz hout_fit2 hm

end

/-- Module shape sanity check: `exportCnfEntryMod` has `12` functions and `4` externs. -/
example : exportCnfEntryMod.fns.length = 12 := rfl
example : exportCnfEntryMod.externs.length = 4 := rfl

#print axioms LeanQbe.Claims.Core.ExportCnf.kissat_simplify_export_bytes_sound

end LeanQbe.Claims.Core.ExportCnf
