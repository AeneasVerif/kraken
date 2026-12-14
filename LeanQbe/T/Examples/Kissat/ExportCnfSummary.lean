module

public import LeanQbe.T.Examples.Kissat.ExportCnfEntryProof0
import LeanQbe.T.Examples.Kissat.ExportCnfEntryProof

/-!
# Kissat Simplify-Export Entry Soundness (`LeanQbe/T/Examples/Kissat/ExportCnfSummary.lean`)

**Assurance Level:** **QBE** (`ir_conditional` — IR `Func.wp` wrapper over `exportCnfEntryMod`
conditional on `hMemInit` and `hLoaded`.

## Plain-English Claim
`kissat_simplify_export_bytes_sound` verifies the typed QBE IR entry function
`kissat_simplify_export_bytes_body` on `Mem 64`: given disjoint input DIMACS bytes, workspace
region, and output descriptor/buffer (plus caller environment assumptions `hMemInit` for extern
`kissat_init_workspace` and `hLoaded` for internal `kissat_simplify_export_loaded`), execution
returns status `r ∈ {0#64, 1#64, 10#64, 20#64}`, preserves frame memory `R`, and whenever
`r ≠ 0#64` (`0 < out_len ≤ buf.length`), the written `outBytes` parse via `parseDimacs` to
`cnfOut` preserving UNSAT (`cnfOut.Unsat → F0.Unsat`, with `r = 20#64` witnessing `F0.Unsat`).

## Trusted Definitions (TCB)
* DIMACS parser and CNF semantics (`parseDimacs`, `parseHeader`, `CNF.Unsat`).
* Separation predicates and assumed contracts (`exportOutMem`, `UnitUnsatTrace`,
  `fullM6MemInitExactSpec`, `kissatSimplifyExportLoadedSpec`, restated inline in
  `section KeyDefinitions` below via kernel-checked equivalences).
* QBE IR AST and WP semantics (`kissat_simplify_export_bytes_body`, `Func.wp`, `Mem 64`).

## Explicit Non-Claims / Known Gaps
* **IR-conditional (`ir_conditional`) wrapper**: `exportCnfEntryMod` has `12` internal IR
  functions (including `kissat_simplify_export_loaded`, which is NOT an extern) and `4` externs
  (`kissat_backtrack`, `kissat_init_workspace`, `kissat_parse_dimacs_body_impl`,
  `kissat_preprocess`). However, `kissat_simplify_export_bytes_sound` leaves `hMemInit` and
  `hLoaded` (`kissatSimplifyExportLoadedSpec`, which already assumes `cnfOut.Unsat → F0.Unsat`)
  as hypotheses in `Γ` rather than linking `ExportCnfEntryProof0` (which still assumes
  `fullM6PreprocessSpec`), and is NOT linked into an x86-64 or AArch64 `LinkedCert`.
* **UNSAT preservation only, NOT equisatisfiability, 0 NV witnesses**: Proves
  `cnfOut.Unsat → F0.Unsat` (and `r = 20#64 → F0.Unsat`), not converse `F0.Unsat → cnfOut.Unsat`.
  Only module-dimension `example` checks appear here (no execution witnesses).
* Standard Lean kernel axioms (`propext`, `Classical.choice`, `Quot.sound`) enforced via
  `#guard_msgs in #print axioms`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.ExportCnfSummary

open Std.Internal.Sat
open Kraken
open LeanQbe.T
open LeanQbe.T.Examples.LratBytes
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref hiding isDimacsWs isDimacsDigit dimacsBound
  parseHeader parseClauseAux parseClause parseClauses parseDimacs
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Compact
open LeanQbe.T.Examples.Kissat.Spec.Search
open LeanQbe.T.Examples.Kissat.Proofs.Search
open LeanQbe.T.Examples.Kissat.ExportCnfFmt
open LeanQbe.T.Examples.Kissat.ExportCnfState
open LeanQbe.T.Examples.Kissat.ExportCnfEntry
open LeanQbe.T.Examples.Kissat.ExportCnfEntryProof

public section

section KeyDefinitions

/-- 24-byte `KissatExportOut` C descriptor layout `{ u64 out_ptr; u64 out_cap; u64 out_len; }`. -/
theorem exportOutMem_def (outDesc outPtr outCap outLen : BitVec 64) (mem : Mem 64) :
    exportOutMem outDesc outPtr outCap outLen mem ↔
      (cell64 outDesc outPtr ⋆
       cell64 (outDesc + 8#64) outCap ⋆
       cell64 (outDesc + 16#64) outLen) mem := Iff.rfl

/-- Deterministic unit-propagation UNSAT witness trace on `k + 1` DIMACS clauses: either a unit
clause directly falsified under `vals` (with valid remaining clauses), or an unassigned unit
clause whose propagation leads recursively to a `UnitUnsatTrace`. -/
theorem UnitUnsatTrace_iff (mv : Nat) (vals : List (BitVec 8)) (bs : List UInt8) (n : Nat) :
    UnitUnsatTrace mv vals bs n ↔
      ∃ k, n = k + 1 ∧ ∃ l rest, l < 2 * mv ∧
        LeanQbe.T.Examples.Kissat.Ref.parseClause mv bs =
          some (CNF.Clause.ofLiterals [kissatLitToDimacsLiteral l], rest) ∧
        ((vals[l]?.getD 0#8 = 0xFF#8 ∧
          ∃ cnf, LeanQbe.T.Examples.Kissat.Ref.parseClauses mv k CNF.empty rest = some cnf) ∨
         (vals[l]?.getD 0#8 = 0#8 ∧
           UnitUnsatTrace mv ((vals.set l 1#8).set (l ^^^ 1) 0xFF#8) rest k)) := by
  constructor
  · intro h
    cases h with
    | conflict hl hcl hval htail => exact ⟨_, rfl, _, _, hl, hcl, Or.inl ⟨hval, htail⟩⟩
    | step hl hcl hval hnext => exact ⟨_, rfl, _, _, hl, hcl, Or.inr ⟨hval, hnext⟩⟩
  · rintro ⟨k, rfl, l, rest, hl, hcl, ⟨hval, htail⟩ | ⟨hval, hnext⟩⟩
    · exact UnitUnsatTrace.conflict hl hcl hval htail
    · exact UnitUnsatTrace.step hl hcl hval hnext

/-- Extern assumption contract for `kissat_init_workspace(cnf_ptr, cend, work_base, avail, fuel)`:
returns `0#64` (preserving `region`) when `avail` is too small for the header/tables, or returns
the initialized `hp` pointer alongside `Eq (h0.At hp) ⋆ array64 (hp - 2304#64) ext0 ⋆ ArrSet`
and clean solver state. -/
theorem fullM6MemInitExactSpec_def
    (cnf_ptr cend work_base avail fuel : BitVec 64)
    (m : Mem 64) (Q : Post [i64]) (X : XPost) :
    fullM6MemInitExactSpec (cnf_ptr, cend, work_base, avail, fuel, ()) m Q X ↔
      ∃ (cnfBytes : List UInt8) (R : Mem 64 → Prop),
        cend = cnf_ptr + BitVec.ofNat 64 cnfBytes.length ∧
        cnf_ptr.toNat + cnfBytes.length < 2 ^ 64 ∧
        work_base.toNat + avail.toNat < 2 ^ 64 ∧
        (bytes cnf_ptr cnfBytes ⋆ region work_base avail.toNat ⋆ R) m ∧
        (∀ m', (bytes cnf_ptr cnfBytes ⋆ region work_base avail.toNat ⋆ R) m' →
          (avail.toNat < fullM6HdrTotalBytes ∨
            ∀ mv nc rest,
              Ref.parseHeader cnfBytes = some (mv, nc, rest) →
              fullInitAvailInsufficient (avail.toNat - fullM6ExtBytes) mv nc) →
          Q (0#64, ()) m') ∧
        (∀ (h0 : FullHdr) (ext0 : List (BitVec 64)) (vs0 : ArrVals) (j : Nat) (rest : List UInt8)
            (Pad : Mem 64 → Prop) (m' : Mem 64),
          let hp := work_base + BitVec.ofNat 64 fullM6ExtBytes
          hp ≠ 0#64 →
          M6Geom hp ext0 → SearchHdrBounds h0 → h0.min_depth.toNat ≤ 1000 →
          ArrLensOk h0 ArrayFieldTag.all vs0 →
          SearchSparseInv (shiftDownCnf CNF.empty) h0 vs0 →
          Ref.parseHeader cnfBytes = some (h0.d.mv.toNat, h0.d.nc.toNat, rest) →
          j ≤ cnfBytes.length → cnfBytes.drop j = rest →
          h0.cur_vars = h0.d.mv → h0.d.cur = cnf_ptr + BitVec.ofNat 64 j →
          h0.arena_len = 0#64 → h0.wlen = 1#64 → h0.trail_end = 0#64 →
          h0.propagated = 0#64 → h0.cur_level = 0#64 → h0.fuel = fuel →
          h0.oom = 0#64 → h0.inconsistent = 0#64 → h0.probing = 0#64 →
          vs0.values = List.replicate (2 * h0.max_vars.toNat) 0#8 →
          vs0.watch_vec = List.replicate (4 * h0.max_vars.toNat) 0#32 →
          (∀ m_body,
            (region hp 1152 ⋆ region (hp - 2304#64) 2304 ⋆
              ArrRegionSet h0 ArrayFieldTag.all ⋆ swpSchedRegion h0 ⋆ Pad) m_body →
            region work_base avail.toNat m_body) →
          (bytes cnf_ptr cnfBytes ⋆ Eq (h0.At hp) ⋆ array64 (hp - 2304#64) ext0 ⋆
            ArrSet h0 ArrayFieldTag.all vs0 ⋆ swpSchedRegion h0 ⋆ Pad ⋆ R) m' →
          Q (hp, ()) m') :=
  Iff.rfl

/-- Assumed `Γ` contract for internal `kissat_simplify_export_loaded(hp, cnf_end, outDesc)`: takes
a freshly initialized `SearchPrepMem` + `exportOutMem` + output buffer `buf`, returns status
`r ∈ {0#64, 1#64, 10#64, 20#64}`, preserves `R`, writes UNSAT-preserving DIMACS bytes when
`r ≠ 0#64`, and forces `r = 20#64` on any `UnitUnsatTrace` when `12 ≤ buf.length`. -/
theorem kissatSimplifyExportLoadedSpec_def
    (h cnf_end outDesc : BitVec 64)
    (m : Mem 64) (Q : Post [i64]) (X : XPost) :
    kissatSimplifyExportLoadedSpec (h, cnf_end, outDesc, ()) m Q X ↔
      ∃ (hd : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals)
        (cnf_ptr out_ptr : BitVec 64)
        (cnfBytes buf : List UInt8) (i0 : Nat) (R : Mem 64 → Prop),
        cnf_end = cnf_ptr + BitVec.ofNat 64 cnfBytes.length ∧
        cnf_ptr.toNat + cnfBytes.length < 2 ^ 64 ∧
        i0 ≤ cnfBytes.length ∧
        parseHeader cnfBytes = some (hd.d.mv.toNat, hd.d.nc.toNat, cnfBytes.drop i0) ∧
        M6Geom h ext ∧
        SearchHdrBounds hd ∧
        ArrLensOk hd preprocessArrs vs ∧
        SearchSparseInv (shiftDownCnf CNF.empty) hd vs ∧
        hd.cur_vars = hd.d.mv ∧
        hd.d.cur = cnf_ptr + BitVec.ofNat 64 i0 ∧
        hd.cur_level = 0#64 ∧
        hd.trail_end = 0#64 ∧
        hd.propagated = 0#64 ∧
        hd.arena_len = 0#64 ∧
        hd.oom = 0#64 ∧
        hd.probing = 0#64 ∧
        hd.inconsistent = 0#64 ∧
        vs.values = List.replicate (2 * hd.max_vars.toNat) 0#8 ∧
        vs.watch_vec = List.replicate (4 * hd.max_vars.toNat) 0#32 ∧
        outDesc ≠ 0#64 ∧
        (outDesc &&& 7#64) = 0#64 ∧
        outDesc.toNat + 24 < 2 ^ 64 ∧
        buf.length < 2 ^ 64 ∧
        (0 < buf.length → out_ptr ≠ 0#64) ∧
        out_ptr.toNat + buf.length < 2 ^ 64 ∧
        (bytes cnf_ptr cnfBytes ⋆ SearchPrepMem h hd ext vs ⋆
          exportOutMem outDesc out_ptr (BitVec.ofNat 64 buf.length) 0#64 ⋆
          bytes out_ptr buf ⋆ R) m ∧
        ∀ (r : BitVec 64) (hd' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals)
          (outBytes : List UInt8) (written : Nat) (m' : Mem 64),
          M6Geom h ext' →
          CompactCfgCompat hd hd' →
          SearchHdrBounds hd' →
          ArrLensOk hd' preprocessArrs vs' →
          (r = 0#64 ∨ r = 1#64 ∨ r = 10#64 ∨ r = 20#64) →
          written < 2 ^ 64 →
          (r = 0#64 →
            (written = 0 ∨ buf.length < written) ∧
            (bytes cnf_ptr cnfBytes ⋆ SearchPrepMem h hd' ext' vs' ⋆
              exportOutMem outDesc out_ptr (BitVec.ofNat 64 buf.length)
                (BitVec.ofNat 64 written) ⋆ bytes out_ptr buf ⋆ R) m') →
          (r ≠ 0#64 →
            0 < written ∧
            written ≤ buf.length ∧
            outBytes.length = written ∧
            (∃ F0 cnfOut, parseDimacs cnfBytes = some F0 ∧
              parseDimacs outBytes = some cnfOut ∧ (cnfOut.Unsat → F0.Unsat)) ∧
            (r = 20#64 →
              outBytes = unsatDimacsBytes ∧
              ∃ F0, parseDimacs cnfBytes = some F0 ∧ F0.Unsat) ∧
            (r = 10#64 →
              outBytes = satEmptyDimacsBytes ∧
              ∃ F0, parseDimacs cnfBytes = some F0) ∧
            (bytes cnf_ptr cnfBytes ⋆ SearchPrepMem h hd' ext' vs' ⋆
              exportOutMem outDesc out_ptr (BitVec.ofNat 64 buf.length)
                (BitVec.ofNat 64 written) ⋆
              bytes out_ptr (outBytes ++ buf.drop written) ⋆ R) m') →
          (UnitUnsatTrace hd.d.mv.toNat (List.replicate (2 * hd.d.mv.toNat) 0#8)
              (cnfBytes.drop i0) hd.d.nc.toNat →
            12 ≤ buf.length → r = 20#64) →
          Q (r, ()) m' := Iff.rfl

end KeyDefinitions

/-- IR WP soundness for `kissat_simplify_export_bytes_body` (`std3` axioms only).
See `exportOutMem_def`, `UnitUnsatTrace_iff`, `fullM6MemInitExactSpec_def`, and
`kissatSimplifyExportLoadedSpec_def` above for the restated extern and trace predicates. -/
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
            ¬ fullInitAvailInsufficient (wlen - fullAlignPad work_ptr - fullM6ExtBytes) mv nc →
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

/-- info:
'LeanQbe.T.Examples.Kissat.ExportCnfSummary.kissat_simplify_export_bytes_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms
  LeanQbe.T.Examples.Kissat.ExportCnfSummary.kissat_simplify_export_bytes_sound

end LeanQbe.T.Examples.Kissat.ExportCnfSummary
