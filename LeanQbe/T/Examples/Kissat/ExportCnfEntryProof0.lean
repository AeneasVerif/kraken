/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.ExportCnfEntry
public import LeanQbe.T.Examples.Kissat.ExportCnfStateProof
public import LeanQbe.T.Examples.Kissat.Spec.HdrRecord
public import LeanQbe.T.Examples.Kissat.Spec.HdrFrame
public import LeanQbe.T.Examples.Kissat.Spec.ArrSet
public import LeanQbe.T.Examples.Kissat.Spec.Dense.Base
public import LeanQbe.T.Examples.Kissat.Spec.Compact.Base
public import LeanQbe.T.Examples.Kissat.Spec.Parse.kissat_parse_dimacs_body_impl
public import LeanQbe.T.Examples.Kissat.Spec.Search.kissat_preprocess
public import LeanQbe.T.Examples.Kissat.Spec.UnsatPkg
public import LeanQbe.T.Examples.Kissat.Proofs.Search.Callees
public import LeanQbe.T.Examples.Kissat.Proofs.Search.SolveBytesHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Watch
import LeanQbe.T.Examples.Kissat.Proofs.Full.Adapters3Base
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.BitVec
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Rules
import Kraken.Mem
import Kraken.Separation

/-!
# Verified Simplified-CNF Exporter — Shard E3 Helpers & Sub-Function WP (`ExportCnfEntryProof0`)

Shared DIMACS helpers, `KissatExportOut` layout predicate, `FullM6Hdr` workspace &
`XPost`-polymorphic `Spec` contracts, and WP proofs for `kissat_emit_trivial_cnf_bytes` and
`kissat_simplify_export_loaded` (zero dependency on `FullM6Proof`, `FullM6SatSound`, or
`FullM6OrchProof2`). Top-level entry theorems live in `ExportCnfEntryProof`.
-/

set_option autoImplicit false
set_option framecalc.check false

namespace LeanQbe.T.Examples.Kissat.ExportCnfEntryProof

open Std.Sat
open Kraken
open Kraken.Bedrock2.Test
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.LratBytes
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref hiding isDimacsWs isDimacsDigit dimacsBound
  skipWsCommentsAux skipWsComments skipWs skipWs1 parseDigitsAux parseNat
  parseHeader parseClauseAux parseClause parseClauses parseDimacs
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Compact
open LeanQbe.T.Examples.Kissat.Spec.Search
open LeanQbe.T.Examples.Kissat.ExportCnfFmt
open LeanQbe.T.Examples.Kissat.ExportCnfState
open LeanQbe.T.Examples.Kissat.ExportCnfEntry
open scoped LeanQbe.T.FC

/-! ## 1. Pure DIMACS Constants, `KissatExportOut` Layout, & State Helpers -/

@[expose] public section

/-- Alignment byte padding modulo `8` computed by `(8 - (p & 7)) & 7`. -/
abbrev fullAlignPad := Proofs.Search.alignPad

/-- Total M6 extended header + `FullHdr` byte size (`2,304 + 1,152 = 3,456` bytes). -/
abbrev fullM6HdrTotalBytes : Nat := Proofs.Search.m6HdrTotalBytes

/-- Canonical ASCII contradiction DIMACS bytes `"p cnf 0 1\n0\n"` (`12` bytes). -/
def unsatDimacsBytes : List UInt8 :=
  emitDimacsHdrBytes 0 1 ++ [asciiZero, asciiNewline]

/-- Canonical ASCII empty-SAT DIMACS bytes `"p cnf 0 0\n"` (`10` bytes). -/
def satEmptyDimacsBytes : List UInt8 :=
  emitDimacsHdrBytes 0 0

/-- 24-byte `KissatExportOut` struct `{ u64 out_ptr; u64 out_cap; u64 out_len; }`. -/
def exportOutMem (outDesc outPtr outCap outLen : BitVec 64) : Mem 64 → Prop :=
  cell64 outDesc outPtr ⋆
  cell64 (outDesc + 8#64) outCap ⋆
  cell64 (outDesc + 16#64) outLen

/-- Aligned base address of the `M6Hdr` workspace (`work_ptr + fullAlignPad work_ptr`). -/
def fullM6WorkBase (work_ptr : BitVec 64) : BitVec 64 :=
  work_ptr + BitVec.ofNat 64 (fullAlignPad work_ptr)

/-- Aligned `FullHdr *h` pointer placed `fullM6ExtBytes = 2304` bytes past `fullM6WorkBase`. -/
def fullM6WorkHdr (work_ptr : BitVec 64) : BitVec 64 :=
  fullM6WorkBase work_ptr + BitVec.ofNat 64 fullM6ExtBytes

end

public section

theorem fullAlignPad_lt8 (p : BitVec 64) : fullAlignPad p < 8 := Proofs.Search.alignPad_lt8 p

theorem m6ExtAddr_fullM6WorkHdr (work_ptr : BitVec 64) :
    fullM6WorkHdr work_ptr - 2304#64 = fullM6WorkBase work_ptr := by
  unfold fullM6WorkHdr fullM6ExtBytes
  exact BitVec.add_sub_cancel (fullM6WorkBase work_ptr) 2304#64

/-- Split `region work_ptr wlen` into leading alignment padding `[work_ptr .. +pad)` and the
8-byte-aligned `M6Hdr` workspace `[fullM6WorkBase work_ptr .. +(wlen - pad))`. -/
theorem region_work_to_m6_workBase {work_ptr : BitVec 64} {wlen : Nat} {m : Mem 64}
    (hle : fullAlignPad work_ptr + fullM6HdrTotalBytes ≤ wlen) (hfit : wlen ≤ 2 ^ 64)
    (hm : region work_ptr wlen m) :
    (region work_ptr (fullAlignPad work_ptr) ⋆
      region (fullM6WorkBase work_ptr) (wlen - fullAlignPad work_ptr)) m := by
  have heq : fullAlignPad work_ptr + (wlen - fullAlignPad work_ptr) = wlen := by omega
  exact (congrFun (region_merge_eq heq hfit) m).mpr hm

theorem unsatDimacsBytes_len : unsatDimacsBytes.length = 12 := by
  decide

theorem unsatDimacsBytes_eq_emit : unsatDimacsBytes = emitDimacsBytes 0 [[]] := by
  decide

theorem parseDimacs_unsatDimacsBytes :
    parseDimacs unsatDimacsBytes = some (kissatCnfToDimacs [[]]) := by
  rw [unsatDimacsBytes_eq_emit]
  exact parseDimacs_emitDimacsBytes (by decide) (by decide) (by decide)

theorem unsatDimacsCnf_unsat : (kissatCnfToDimacs [[]]).Unsat := by
  intro α
  have hce : kissatClauseToDimacs [] = CNF.Clause.empty :=
    CNF.Clause.ext (by simp [kissatClauseToDimacs, CNF.Clause.literals_ofLiterals])
  have heq : kissatCnfToDimacs [[]] = CNF.empty.add CNF.Clause.empty := by
    simp [kissatCnfToDimacs, CNF.empty, CNF.add, hce]
  rw [heq, CNF.eval_add, CNF.eval_empty, CNF.Clause.eval_empty]
  rfl

theorem satEmptyDimacsBytes_len : satEmptyDimacsBytes.length = 10 := by
  decide

theorem satEmptyDimacsBytes_eq_emit : satEmptyDimacsBytes = emitDimacsBytes 0 [] := by
  decide

theorem parseDimacs_satEmptyDimacsBytes :
    parseDimacs satEmptyDimacsBytes = some (kissatCnfToDimacs []) := by
  rw [satEmptyDimacsBytes_eq_emit]
  exact parseDimacs_emitDimacsBytes (by decide) (by decide) (by decide)

theorem satEmptyDimacsCnf_not_unsat : ¬ (kissatCnfToDimacs []).Unsat := by
  intro hu
  have h : kissatCnfToDimacs [] = CNF.empty := by simp [kissatCnfToDimacs, CNF.empty]
  have hev := hu (fun _ => false)
  rw [h, CNF.eval_empty] at hev
  exact Bool.false_ne_true hev.symm

private theorem parseClauseAux_vars_pos :
    ∀ {fuel mv : Nat} {acc : List (Literal Nat)} {bs : List UInt8}
      {cl : CNF.Clause Nat} {rest : List UInt8},
      (∀ l ∈ acc, 1 ≤ l.1) →
      parseClauseAux fuel mv acc bs = some (cl, rest) →
      ∀ l ∈ cl.literals, 1 ≤ l.1
  | 0, _, _, _, _, _, _, h => by cases h
  | fuel + 1, mv, acc, bs, cl, rest, hacc, h => by
    dsimp only [parseClauseAux] at h
    rw [Dimacs.parseClauseAux.eq_2,
      show Dimacs.skipWsComments = skipWsComments from rfl,
      show Dimacs.parseNat = parseNat from rfl] at h
    cases hs : skipWsComments bs with
    | nil => simp [hs] at h
    | cons b bs' =>
      rw [hs] at h
      split at h
      · next _ heq => cases heq
      · next _ rest1 heq =>
        cases heq
        cases hpn : parseNat bs' with
        | none => rw [hpn] at h; cases h
        | some p =>
          obtain ⟨v, r'⟩ := p
          rw [hpn] at h; dsimp only at h
          rcases hbv : (1 ≤ v && v ≤ mv) with _ | _
          · simp only [hbv, Bool.false_eq_true, ↓reduceIte] at h; cases h
          · simp only [hbv, ↓reduceIte] at h
            refine parseClauseAux_vars_pos (fun l hl => ?_) h
            rcases List.mem_cons.mp hl with rfl | hl'
            · simp only [Bool.and_eq_true, decide_eq_true_eq] at hbv; exact hbv.1
            · exact hacc l hl'
      · next _ b1 rest1 _ heq =>
        cases heq
        cases hpn : parseNat (b :: bs') with
        | none => rw [hpn] at h; cases h
        | some p =>
          obtain ⟨v, r'⟩ := p
          cases v with
          | zero =>
            rw [hpn] at h
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            intro l hl
            rw [CNF.Clause.literals_ofLiterals, List.mem_reverse] at hl
            exact hacc l hl
          | succ v' =>
            rw [hpn] at h
            rcases hbv : (1 ≤ v' + 1 && v' + 1 ≤ mv) with _ | _
            · simp only [hbv, Bool.false_eq_true, ↓reduceIte] at h; cases h
            · simp only [hbv, ↓reduceIte] at h
              refine parseClauseAux_vars_pos (fun l hl => ?_) h
              rcases List.mem_cons.mp hl with rfl | hl'
              · exact Nat.succ_pos v'
              · exact hacc l hl'

private theorem parseClauses_vars_pos {mv : Nat} :
    ∀ {nc : Nat} {acc : CNF Nat} {bs : List UInt8} {cnf : CNF Nat},
      CnfVarsPos acc → parseClauses mv nc acc bs = some cnf → CnfVarsPos cnf
  | 0, acc, bs, cnf, hacc, h => by
    dsimp only [parseClauses] at h
    rw [Dimacs.parseClauses.eq_1, show Dimacs.skipWsComments = skipWsComments from rfl] at h
    by_cases he : (skipWsComments bs).isEmpty
    · simp only [he, ↓reduceIte, Option.some.injEq] at h
      exact h ▸ hacc
    · simp [he] at h
  | nc + 1, acc, bs, cnf, hacc, h => by
    dsimp only [parseClauses] at h
    rw [Dimacs.parseClauses.eq_2, show Dimacs.parseClause = parseClause from rfl] at h
    cases hc : parseClause mv bs with
    | none => simp [hc] at h
    | some p =>
      rcases p with ⟨cl, bs''⟩
      simp only [hc, Bind.bind, Option.bind_some] at h
      exact parseClauses_vars_pos
        (cnfVarsPos_add hacc (parseClauseAux_vars_pos (fun _ hm => absurd hm List.not_mem_nil) hc))
        h

theorem parseDimacs_vars_pos {bs : List UInt8} {cnf : CNF Nat}
    (h : parseDimacs bs = some cnf) : CnfVarsPos cnf := by
  unfold parseDimacs at h
  cases hh : parseHeader bs with
  | none => simp [hh] at h
  | some hdr =>
    simp only [hh, Bind.bind, Option.bind_some] at h
    exact parseClauses_vars_pos cnfVarsPos_empty h

private theorem emitDimacsHdrBytes_len_pos (mv nc : Nat) :
    0 < (emitDimacsHdrBytes mv nc).length := by
  unfold emitDimacsHdrBytes dimacsHeaderPrefix
  simp only [List.length_append, List.length_cons, List.length_nil]
  omega

theorem exportStateBytes_len_pos (h : FullHdr) (vs : ArrVals) :
    0 < (exportStateBytes h vs).length := by
  unfold exportStateBytes emitDimacsBytes
  simp only [List.length_append]
  exact Nat.lt_of_lt_of_le (emitDimacsHdrBytes_len_pos _ _) (Nat.le_add_right _ _)

theorem exportStateBytes_inconsistent_eq {h : FullHdr} {vs : ArrVals}
    (hinc : h.inconsistent ≠ 0#64) :
    exportStateBytes h vs = unsatDimacsBytes := by
  unfold exportStateBytes exportStateClauses exportStateMv
  have hL : (if h.inconsistent ≠ 0#64 then [[]] else
      exportTrailUnitClauses h vs ++ exportBinClauses h vs ++ exportArenaClauses h vs) = [[]] :=
    ite_eq_left hinc
  have hM : (if h.inconsistent ≠ 0#64 then 0 else h.cur_vars.toNat) = 0 :=
    ite_eq_left hinc
  rw [hL, hM, ← unsatDimacsBytes_eq_emit]

end

/-! ## 2. Separation-Logic `Spec` Contracts (`XPost`-Polymorphic) -/

@[expose] public section

/-- Canonical `M6Hdr`-aware preprocessing contract (`Spec.Search.preprocessSpec`). -/
abbrev fullM6PreprocessSpec : Spec [i64] [i64] := preprocessSpec

/-- Canonical `kissat_init_workspace` specification (`Proofs.Search.initWorkspaceSpec`). -/
abbrev fullM6MemInitExactSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  Proofs.Search.initWorkspaceSpec

/-- `XPost`-polymorphic WP contract for
`kissat_emit_trivial_cnf_bytes(out, cap, out_len_ptr, is_unsat)`.
Writes `"p cnf 0 1\n0\n"` (`12 B`, ret `20#64`) if `is_unsat ≠ 0#64`, or `"p cnf 0 0\n"`
(`10 B`, ret `10#64`) otherwise, leaving `buf` intact when `buf.length < want.length`. -/
def kissatEmitTrivialCnfBytesSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun args m Q _ =>
    ∃ (out out_len_ptr old_len is_unsat : BitVec 64) (buf : List UInt8)
      (R : Mem 64 → Prop),
      args = (out, BitVec.ofNat 64 buf.length, out_len_ptr, is_unsat, ()) ∧
      buf.length < 2 ^ 64 ∧
      (bytes out buf ⋆ cell64 out_len_ptr old_len ⋆ R) m ∧
      ∀ (r : BitVec 64) (m' : Mem 64),
        (buf.length <
            (if is_unsat ≠ 0#64 then unsatDimacsBytes else satEmptyDimacsBytes).length →
          r = 0#64 ∧
          (bytes out buf ⋆ cell64 out_len_ptr (BitVec.ofNat 64
            (if is_unsat ≠ 0#64 then unsatDimacsBytes else satEmptyDimacsBytes).length) ⋆
            R) m') →
        ((if is_unsat ≠ 0#64 then unsatDimacsBytes else satEmptyDimacsBytes).length ≤
            buf.length →
          r = (if is_unsat ≠ 0#64 then (20#64 : BitVec 64) else 10#64) ∧
          (bytes out ((if is_unsat ≠ 0#64 then unsatDimacsBytes else satEmptyDimacsBytes) ++
              buf.drop
                (if is_unsat ≠ 0#64 then unsatDimacsBytes else satEmptyDimacsBytes).length) ⋆
            cell64 out_len_ptr (BitVec.ofNat 64
              (if is_unsat ≠ 0#64 then unsatDimacsBytes else satEmptyDimacsBytes).length) ⋆
            R) m') →
        Q (r, ()) m'

/-- `XPost`-polymorphic WP contract for
`kissat_simplify_export_loaded(hp, cnf_end, out)` after `kissat_init_workspace`
(with `out_len = 0#64`). -/
def kissatSimplifyExportLoadedSpec : Spec [i64, i64, i64] [i64] :=
  fun (hp, cnf_end, outDesc, ()) m Q _ =>
    ∃ (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals)
      (cnf_ptr out_ptr : BitVec 64)
      (cnfBytes buf : List UInt8) (i0 : Nat) (R : Mem 64 → Prop),
      cnf_end = cnf_ptr + BitVec.ofNat 64 cnfBytes.length ∧
      cnf_ptr.toNat + cnfBytes.length < 2 ^ 64 ∧
      i0 ≤ cnfBytes.length ∧
      parseHeader cnfBytes = some (h.d.mv.toNat, h.d.nc.toNat, cnfBytes.drop i0) ∧
      M6Geom hp ext ∧
      SearchHdrBounds h ∧
      ArrLensOk h preprocessArrs vs ∧
      SearchSparseInv (shiftDownCnf CNF.empty) h vs ∧
      h.cur_vars = h.d.mv ∧
      h.d.cur = cnf_ptr + BitVec.ofNat 64 i0 ∧
      h.cur_level = 0#64 ∧
      h.trail_end = 0#64 ∧
      h.propagated = 0#64 ∧
      h.arena_len = 0#64 ∧
      h.oom = 0#64 ∧
      h.probing = 0#64 ∧
      h.inconsistent = 0#64 ∧
      vs.values = List.replicate (2 * h.max_vars.toNat) 0#8 ∧
      vs.watch_vec = List.replicate (4 * h.max_vars.toNat) 0#32 ∧
      outDesc ≠ 0#64 ∧
      (outDesc &&& 7#64) = 0#64 ∧
      outDesc.toNat + 24 < 2 ^ 64 ∧
      buf.length < 2 ^ 64 ∧
      (0 < buf.length → out_ptr ≠ 0#64) ∧
      out_ptr.toNat + buf.length < 2 ^ 64 ∧
      (bytes cnf_ptr cnfBytes ⋆ SearchPrepMem hp h ext vs ⋆
        exportOutMem outDesc out_ptr (BitVec.ofNat 64 buf.length) 0#64 ⋆
        bytes out_ptr buf ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals)
        (outBytes : List UInt8) (written : Nat) (m' : Mem 64),
        M6Geom hp ext' →
        CompactCfgCompat h h' →
        SearchHdrBounds h' →
        ArrLensOk h' preprocessArrs vs' →
        (r = 0#64 ∨ r = 1#64 ∨ r = 10#64 ∨ r = 20#64) →
        written < 2 ^ 64 →
        (r = 0#64 →
          (written = 0 ∨ buf.length < written) ∧
          (bytes cnf_ptr cnfBytes ⋆ SearchPrepMem hp h' ext' vs' ⋆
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
          (bytes cnf_ptr cnfBytes ⋆ SearchPrepMem hp h' ext' vs' ⋆
            exportOutMem outDesc out_ptr (BitVec.ofNat 64 buf.length)
              (BitVec.ofNat 64 written) ⋆
            bytes out_ptr (outBytes ++ buf.drop written) ⋆ R) m') →
        (UnitUnsatTrace h.d.mv.toNat (List.replicate (2 * h.d.mv.toNat) 0#8)
            (cnfBytes.drop i0) h.d.nc.toNat →
          12 ≤ buf.length → r = 20#64) →
        Q (r, ()) m'

/-- Top-level `XPost`-polymorphic `Mem 64` WP contract for
`kissat_simplify_export_bytes(cnf_ptr, cnf_len, work_ptr, work_cap, fuel, out)`. -/
def kissatSimplifyExportBytesSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (cnf_ptr, cnf_len, work_ptr, work_cap, fuel, outDesc, ()) m Q _ =>
    ∃ (cnfBytes buf : List UInt8) (wlen : Nat) (out_ptr old_len : BitVec 64)
      (R : Mem 64 → Prop),
      cnf_len = BitVec.ofNat 64 cnfBytes.length ∧
      work_cap = BitVec.ofNat 64 wlen ∧
      cnf_ptr.toNat + cnfBytes.length < 2 ^ 64 ∧
      work_ptr.toNat + wlen < 2 ^ 64 ∧
      outDesc ≠ 0#64 ∧
      (outDesc &&& 7#64) = 0#64 ∧
      outDesc.toNat + 24 < 2 ^ 64 ∧
      buf.length < 2 ^ 64 ∧
      (0 < buf.length → out_ptr ≠ 0#64) ∧
      out_ptr.toNat + buf.length < 2 ^ 64 ∧
      (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆
        exportOutMem outDesc out_ptr (BitVec.ofNat 64 buf.length) old_len ⋆
        bytes out_ptr buf ⋆ R) m ∧
      ∀ (r : BitVec 64) (outBytes : List UInt8) (written : Nat) (m' : Mem 64),
        (r = 0#64 ∨ r = 1#64 ∨ r = 10#64 ∨ r = 20#64) →
        written < 2 ^ 64 →
        (r = 0#64 →
          (written = 0 ∨ buf.length < written) ∧
          (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆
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
          (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆
            exportOutMem outDesc out_ptr (BitVec.ofNat 64 buf.length)
              (BitVec.ofNat 64 written) ⋆
            bytes out_ptr (outBytes ++ buf.drop written) ⋆ R) m') →
        (∀ mv nc i0,
          cnf_ptr ≠ 0#64 → work_ptr ≠ 0#64 → 0 < fuel.toNat →
          fullAlignPad work_ptr + fullM6HdrTotalBytes ≤ wlen →
          ¬ fullInitAvailInsufficient (wlen - fullAlignPad work_ptr - fullM6ExtBytes) mv nc →
          i0 ≤ cnfBytes.length →
          parseHeader cnfBytes = some (mv, nc, cnfBytes.drop i0) →
          UnitUnsatTrace mv (List.replicate (2 * mv) 0#8) (cnfBytes.drop i0) nc →
          12 ≤ buf.length → r = 20#64) →
        Q (r, ()) m'

/-- Specification slice covering only the three `ExportCnfEntry` C0 functions. -/
def exportCnfEntryOnlyEnv : Env :=
  fun f as rs =>
    if h : f = "kissat_emit_trivial_cnf_bytes" ∧
        as = [i64, i64, i64, i64] ∧ rs = [i64] then
      h.2.1 ▸ h.2.2 ▸ kissatEmitTrivialCnfBytesSpec
    else if h : f = "kissat_simplify_export_loaded" ∧
        as = [i64, i64, i64] ∧ rs = [i64] then
      h.2.1 ▸ h.2.2 ▸ kissatSimplifyExportLoadedSpec
    else if h : f = "kissat_simplify_export_bytes" ∧
        as = [i64, i64, i64, i64, i64, i64] ∧ rs = [i64] then
      h.2.1 ▸ h.2.2 ▸ kissatSimplifyExportBytesSpec
    else
      fun _ _ _ _ => False

def specCast {as as' rs rs' : List Ty} (ha : as = as') (hr : rs = rs')
    (S : Spec as' rs') : Spec as rs :=
  @Eq.rec _ as' (fun x _ => Spec x rs)
    (@Eq.rec _ rs' (fun y _ => Spec as' y) S rs hr.symm) as ha.symm

/-- Standalone closed specification environment for `exportCnfEntryMod` (`12` C0 functions +
`4` Kissat M6 extern contracts). -/
def exportCnfEntryEnv : Env :=
  fun f as rs xs m Q X =>
    exportCnfEntryOnlyEnv f as rs xs m Q X ∨
    (∃ h : f = "kissat_init_workspace" ∧ as = [i64, i64, i64, i64, i64] ∧ rs = [i64],
      specCast h.2.1 h.2.2 fullM6MemInitExactSpec xs m Q X) ∨
    (∃ h : f = "kissat_parse_dimacs_body_impl" ∧ as = [i64, i64] ∧ rs = [i64],
      specCast h.2.1 h.2.2 Spec.Parse.parseDimacsBodyImplSpec xs m Q X) ∨
    (∃ h : f = "kissat_preprocess" ∧ as = [i64] ∧ rs = [i64],
      specCast h.2.1 h.2.2 fullM6PreprocessSpec xs m Q X) ∨
    exportCnfStateEnv f as rs xs m Q X

end

public section

theorem fullM6PreprocessSpec_of {hp : BitVec 64} {F0 : CNF Nat}
    {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hm6 : M6Geom hp ext) (hb : SearchHdrBounds h) (hlen : ArrLensOk h preprocessArrs vs)
    (hinv : SearchSparseInv F0 h vs) (hcl0 : h.cur_level = 0#64)
    (hm : (SearchPrepMem hp h ext vs ⋆ R) m)
    (hQ : ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals)
      (m' : Mem 64),
      M6Geom hp ext' → CompactCfgCompat h h' → SearchHdrBounds h' →
      ArrLensOk h' preprocessArrs vs' →
      (r = 0#64 ∨ r = 1#64 ∨ r = 10#64 ∨ r = 20#64) →
      h'.fuel.toNat ≤ h.fuel.toNat →
      (r = 20#64 → F0.Unsat) →
      (r = 1#64 → SearchSparseInv F0 h' vs' ∧ h'.cur_level = 0#64) →
      (r = 10#64 → h'.extend_len.toNat ≤ h'.extend_cap.toNat) →
      (SearchPrepMem hp h' ext' vs' ⋆ R) m' → Q (r, ()) m') :
    fullM6PreprocessSpec (hp, ()) m Q X :=
  ⟨F0, h, ext, vs, R, hm6, hb, hlen, hinv, hcl0, hm, hQ⟩

theorem fullM6PreprocessSpec_monoX {xs : Tup Val [i64]} {m : Mem 64} {Q : Post [i64]}
    {X X' : XPost} (h : fullM6PreprocessSpec xs m Q X) :
    fullM6PreprocessSpec xs m Q X' := by
  rcases xs with ⟨_, ⟨⟩⟩; exact h

theorem fullM6MemInitExactSpec_of {cnf_ptr cend work_base avail fuel : BitVec 64}
    {cnfBytes : List UInt8} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hcend : cend = cnf_ptr + BitVec.ofNat 64 cnfBytes.length)
    (hcfit : cnf_ptr.toNat + cnfBytes.length < 2 ^ 64)
    (hwfit : work_base.toNat + avail.toNat < 2 ^ 64)
    (hm : (bytes cnf_ptr cnfBytes ⋆ region work_base avail.toNat ⋆ R) m)
    (hfail : ∀ m', (bytes cnf_ptr cnfBytes ⋆ region work_base avail.toNat ⋆ R) m' →
      (avail.toNat < fullM6HdrTotalBytes ∨
        ∀ mv nc rest, Ref.parseHeader cnfBytes = some (mv, nc, rest) →
          fullInitAvailInsufficient (avail.toNat - fullM6ExtBytes) mv nc) →
      Q (0#64, ()) m')
    (hok : ∀ (h0 : FullHdr) (ext0 : List (BitVec 64)) (vs0 : ArrVals) (j : Nat)
      (rest : List UInt8) (Pad : Mem 64 → Prop) (m' : Mem 64),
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
          Proofs.Search.ArrRegionSet h0 ArrayFieldTag.all ⋆ swpSchedRegion h0 ⋆ Pad) m_body →
        region work_base avail.toNat m_body) →
      (bytes cnf_ptr cnfBytes ⋆ Eq (h0.At hp) ⋆ array64 (hp - 2304#64) ext0 ⋆
        ArrSet h0 ArrayFieldTag.all vs0 ⋆ swpSchedRegion h0 ⋆ Pad ⋆ R) m' →
      Q (hp, ()) m') :
    fullM6MemInitExactSpec (cnf_ptr, cend, work_base, avail, fuel, ()) m Q X :=
  ⟨cnfBytes, R, hcend, hcfit, hwfit, hm, hfail, hok⟩

theorem fullM6MemInitExactSpec_monoX
    {xs : Tup Val [i64, i64, i64, i64, i64]} {m : Mem 64} {Q : Post [i64]} {X X' : XPost}
    (h : fullM6MemInitExactSpec xs m Q X) : fullM6MemInitExactSpec xs m Q X' := by
  rcases xs with ⟨_, _, _, _, _, ⟨⟩⟩; exact h

/-! ## 3. BitVec Helpers & Sub-Function WP Proofs -/

theorem bv64_ofNat_lt_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a < BitVec.ofNat 64 b) = true ↔ a < b := by
  simp [BitVec.lt_def, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem bv64_ofNat_le_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a ≤ BitVec.ofNat 64 b) = true ↔ a ≤ b := by
  simp [BitVec.le_def, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem bv64_sub_of_le {a b : Nat} (ha : a < 2 ^ 64) (hba : b ≤ a) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (by
        rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega)]
        exact hba),
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

theorem bv64_ofNat_toNat {n : Nat} (hn : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

theorem bv64_allOnes_sub (x : BitVec 64) :
    BitVec.allOnes 64 - x = BitVec.ofNat 64 (2 ^ 64 - 1 - x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_allOnes]; omega),
    BitVec.toNat_allOnes, bv64_ofNat_toNat (by omega)]

theorem bv64_alignPad (p : BitVec 64) :
    ((8#64 - (p &&& 7#64)) &&& 7#64) = BitVec.ofNat 64 (fullAlignPad p) :=
  Proofs.Search.align_pad_bv_eq p

@[local framecalc norm] private theorem exportOutMem_norm
    (outDesc outPtr outCap outLen : BitVec 64) :
    exportOutMem outDesc outPtr outCap outLen =
      (cell64 outDesc outPtr ⋆
        cell64 (outDesc + 8#64) outCap ⋆
        cell64 (outDesc + 16#64) outLen) := rfl

/-- WP correctness of `kissat_emit_trivial_cnf_bytes(out, cap, out_len_ptr, is_unsat)`. -/
theorem kissat_emit_trivial_cnf_bytes_wp (Γ : Env)
    (hByte : ∀ a m Q X, kissatEmitByteSpec a m Q X →
      Γ "kissat_emit_byte" [i64, i64, i64, i64] [i64] a m Q X)
    (hHdr : ∀ a m Q X, kissatEmitDimacsHdrSpec a m Q X →
      Γ "kissat_emit_dimacs_hdr" [i64, i64, i64, i64, i64] [i64] a m Q X) :
    ∀ args m Q X, kissatEmitTrivialCnfBytesSpec args m Q X →
      Func.wp Γ kissat_emit_trivial_cnf_bytes_body args m Q X := by
  rintro args m Q X ⟨out, out_len_ptr, old_len, is_unsat, buf, R, rfl, hcap, hm, hQ⟩
  sym =>
  fsteps_nogrp
  · ftactic =>
      have hne : is_unsat ≠ 0#64 := ‹_›
      rw [ite_eq_left hne, unsatDimacsBytes_len]
      intro _; exact ⟨rfl, by framecalc⟩
  · ftactic =>
      have hne : is_unsat ≠ 0#64 := ‹_›
      rw [ite_eq_left hne, unsatDimacsBytes_len]
      intro hge
      have hlt : buf.length < 12 :=
        (bv64_ofNat_lt_iff hcap (by decide)).mp (by simpa using hc)
      exact absurd hlt (by omega)
  · ftactic =>
      have hne : is_unsat ≠ 0#64 := ‹_›
      have hge : 12 ≤ buf.length := by
        have hnc : ¬ buf.length % 2 ^ 64 < BitVec.toNat (12 : BitVec 64) := ‹_›
        rw [Nat.mod_eq_of_lt hcap, show BitVec.toNat (12 : BitVec 64) = 12 by decide] at hnc
        exact Nat.le_of_not_lt hnc
      refine wp_call_of_spec _ _ (hHdr _ _ _ _ ⟨out, buf, 0, 0#64, 1#64,
        cell64 out_len_ptr 12#64 ⋆ R, rfl, hcap, by decide, by framecalc, fun m2 _ hm2 => ?_⟩)
      dsimp only at hm2 ⊢
      rw [show BitVec.toNat (0#64 : BitVec 64) = 0 by decide,
          show BitVec.toNat (1#64 : BitVec 64) = 1 by decide] at hm2
      refine wp_call_of_spec _ _ (hByte _ _ _ _ ⟨out, writeSlice buf 0 (emitDimacsHdrBytes 0 1),
        10, 48#64, cell64 out_len_ptr 12#64 ⋆ R,
        by
          rw [writeSlice_length, Nat.zero_add, show (0#64 : BitVec 64).toNat = 0 by decide,
            show (1#64 : BitVec 64).toNat = 1 by decide,
            show (emitDimacsHdrBytes 0 1).length = 10 by decide]; rfl,
        by rw [writeSlice_length]; exact hcap,
        by decide, by framecalc using hm2, fun m3 _ hm3 => ?_⟩)
      dsimp only at hm3 ⊢
      rw [show BitVec.toNat (48#64 : BitVec 64) = 48 by decide] at hm3
      refine wp_call_of_spec _ _ (hByte _ _ _ _ ⟨out,
        writeSlice (writeSlice buf 0 (emitDimacsHdrBytes 0 1)) 10 [UInt8.ofNat 48],
        11, 10#64, cell64 out_len_ptr 12#64 ⋆ R,
        by simp only [writeSlice_length]; rfl,
        by simp only [writeSlice_length]; exact hcap,
        by decide, by framecalc using hm3, fun m4 _ hm4 => ?_⟩)
      dsimp only at hm4 ⊢
      have hws1 : writeSlice (writeSlice (writeSlice buf 0 (emitDimacsHdrBytes 0 1)) 10 [48])
          11 [10] = unsatDimacsBytes ++ buf.drop 12 := by
        rw [show (10 : Nat) = 0 + (emitDimacsHdrBytes 0 1).length by decide, ← writeSlice_append,
          show (11 : Nat) = 0 + (emitDimacsHdrBytes 0 1 ++ [48]).length by decide,
          ← writeSlice_append]
        have hfit := writeSlice_fit buf 0 unsatDimacsBytes (by rw [unsatDimacsBytes_len]; omega)
        rw [unsatDimacsBytes_len] at hfit
        simpa [unsatDimacsBytes, asciiZero, asciiNewline, List.append_assoc] using hfit
      rw [show UInt8.ofNat (BitVec.toNat (10#64 : BitVec 64)) = 10 by decide,
          show UInt8.ofNat 48 = 48 by decide, hws1] at hm4
      rw [show (11 + 1 : Nat) = 12 by decide]
      sym =>
      fsteps_nogrp
      · ftactic => rw [ite_eq_left hne, unsatDimacsBytes_len]; intro hlt; omega
      · ftactic =>
          rw [ite_eq_left hne, ite_eq_left hne, unsatDimacsBytes_len]
          intro _; exact ⟨rfl, by framecalc⟩
  · ftactic =>
      have hze : is_unsat = 0#64 := ‹_›
      rw [ite_eq_right (fun h => absurd hze h), satEmptyDimacsBytes_len]
      intro _; exact ⟨rfl, by framecalc⟩
  · ftactic =>
      have hze : is_unsat = 0#64 := ‹_›
      rw [ite_eq_right (fun h => absurd hze h), satEmptyDimacsBytes_len]
      intro hge
      have hlt : buf.length < 10 :=
        (bv64_ofNat_lt_iff hcap (by decide)).mp (by simpa using hc)
      exact absurd hlt (by omega)
  · ftactic =>
      have hze : is_unsat = 0#64 := ‹_›
      have hge : 10 ≤ buf.length := by
        have hnc : ¬ buf.length % 2 ^ 64 < BitVec.toNat (10 : BitVec 64) := ‹_›
        rw [Nat.mod_eq_of_lt hcap, show BitVec.toNat (10 : BitVec 64) = 10 by decide] at hnc
        exact Nat.le_of_not_lt hnc
      refine wp_call_of_spec _ _ (hHdr _ _ _ _ ⟨out, buf, 0, 0#64, 0#64,
        cell64 out_len_ptr 10#64 ⋆ R, rfl, hcap, by decide, by framecalc, fun m2 _ hm2 => ?_⟩)
      dsimp only at hm2 ⊢
      have hws : writeSlice buf 0 (emitDimacsHdrBytes 0 0) =
          satEmptyDimacsBytes ++ buf.drop 10 := by
        have hfit := writeSlice_fit buf 0 satEmptyDimacsBytes
          (by rw [satEmptyDimacsBytes_len]; omega)
        rw [satEmptyDimacsBytes_len] at hfit
        simpa [satEmptyDimacsBytes] using hfit
      rw [show (0#64 : BitVec 64).toNat = 0 by decide] at hm2 ⊢
      rw [hws] at hm2
      rw [Nat.zero_add, show (emitDimacsHdrBytes 0 0).length = 10 by decide]
      sym =>
      fsteps_nogrp
      · ftactic =>
          rw [ite_eq_right (fun h => absurd hze h), satEmptyDimacsBytes_len]; intro hlt; omega
      · ftactic =>
          rw [ite_eq_right (fun h => absurd hze h), ite_eq_right (fun h => absurd hze h),
            satEmptyDimacsBytes_len]
          intro _; exact ⟨rfl, by framecalc⟩

private theorem call_emit_triv {Γ : Env}
    (hTriv : ∀ a m Q X, kissatEmitTrivialCnfBytesSpec a m Q X →
      Γ "kissat_emit_trivial_cnf_bytes" [i64, i64, i64, i64] [i64] a m Q X)
    {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    {cnf_ptr outDesc out_ptr old_len is_unsat : BitVec 64}
    {cnfBytes buf : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hcap : buf.length < 2 ^ 64)
    (hm : (bytes cnf_ptr cnfBytes ⋆ SearchPrepMem hp h ext vs ⋆
      cell64 outDesc out_ptr ⋆ cell64 (outDesc + 8#64) (BitVec.ofNat 64 buf.length) ⋆
      cell64 (outDesc + 16#64) old_len ⋆ bytes out_ptr buf ⋆ R) m)
    (hk : ∀ r m',
      (buf.length <
          (if is_unsat ≠ 0#64 then unsatDimacsBytes else satEmptyDimacsBytes).length →
        r = 0#64 ∧
        (bytes cnf_ptr cnfBytes ⋆ SearchPrepMem hp h ext vs ⋆
          exportOutMem outDesc out_ptr (BitVec.ofNat 64 buf.length) (BitVec.ofNat 64
            (if is_unsat ≠ 0#64 then unsatDimacsBytes else satEmptyDimacsBytes).length) ⋆
          bytes out_ptr buf ⋆ R) m') →
      ((if is_unsat ≠ 0#64 then unsatDimacsBytes else satEmptyDimacsBytes).length ≤ buf.length →
        r = (if is_unsat ≠ 0#64 then (20#64 : BitVec 64) else 10#64) ∧
        (bytes cnf_ptr cnfBytes ⋆ SearchPrepMem hp h ext vs ⋆
          exportOutMem outDesc out_ptr (BitVec.ofNat 64 buf.length) (BitVec.ofNat 64
            (if is_unsat ≠ 0#64 then unsatDimacsBytes else satEmptyDimacsBytes).length) ⋆
          bytes out_ptr ((if is_unsat ≠ 0#64 then unsatDimacsBytes else satEmptyDimacsBytes) ++
            buf.drop (if is_unsat ≠ 0#64 then unsatDimacsBytes else satEmptyDimacsBytes).length) ⋆
          R) m') →
      Q (r, ()) m') :
    wp Γ Q X (.call (as := [i64, i64, i64, i64]) (bs := [i64])
      "kissat_emit_trivial_cnf_bytes"
      (Arg.var out_ptr, Arg.var (BitVec.ofNat 64 buf.length),
        Arg.var (outDesc + 16#64), Arg.imm is_unsat, ())
      fun p => Expr.ret (Arg.var p.fst, ())) m := by
  refine wp_call_of_spec _ _ (hTriv _ _ _ _ ⟨out_ptr, outDesc + 16#64, old_len, is_unsat, buf,
    bytes cnf_ptr cnfBytes ⋆ SearchPrepMem hp h ext vs ⋆ cell64 outDesc out_ptr ⋆
      cell64 (outDesc + 8#64) (BitVec.ofNat 64 buf.length) ⋆ R,
    rfl, hcap, by dsimp only [SearchPrepMem] at hm ⊢; framecalc using hm,
    fun r m' h0 h1 => ?_⟩)
  sym =>
  fsteps_nogrp
  · ftactic => intro hlt; obtain ⟨hr0, hm0⟩ := h0 hlt; exact ⟨hr0, by framecalc using hm0⟩
  · ftactic => intro hle; obtain ⟨hr1, hm1⟩ := h1 hle; exact ⟨hr1, by framecalc using hm1⟩

private theorem searchHdrBounds_of_cfg {h h' : FullHdr} (hcf : h.CfgEq h')
    (hb : SearchHdrBounds h) (hd : DenseHdrBounds h')
    (htmp : h'.tmp_len.toNat ≤ h'.max_vars.toNat)
    (hmcl : h'.min_clr_len.toNat ≤ h'.max_vars.toNat) : SearchHdrBounds h' :=
  have hm : h'.d.mv = h.d.mv := congrArg FullHdrCfg.mv hcf
  have hn : h'.d.nc = h.d.nc := congrArg FullHdrCfg.nc hcf
  have hbv : h'.bva_cap = h.bva_cap := congrArg FullHdrCfg.bva_cap hcf
  have hmx : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hcf
  have hdl : h'.delayed_cap = h.delayed_cap := congrArg FullHdrCfg.delayed_cap hcf
  have hrd : h'.red_cap = h.red_cap := congrArg FullHdrCfg.red_cap hcf
  have hex : h'.extend_cap = h.extend_cap := congrArg FullHdrCfg.extend_cap hcf
  have hsc : h'.scratch_cap = h.scratch_cap := congrArg FullHdrCfg.scratch_cap hcf
  { dense := hd, tmp_len_le := htmp, min_clr_len_le := hmcl, mv_lt := hm ▸ hb.mv_lt
    nc_lt := hn ▸ hb.nc_lt, bva_sum := hm ▸ hbv ▸ hmx ▸ hb.bva_sum
    delayed_cap_lt := hdl ▸ hb.delayed_cap_lt, red_cap_lt := hrd ▸ hb.red_cap_lt
    extend_cap_lt := hex ▸ hb.extend_cap_lt, scratch_cap_lt := hsc ▸ hb.scratch_cap_lt }

private theorem marksClear_congr {h h' : FullHdr} {vs vs' : ArrVals}
    (hmv : h'.max_vars = h.max_vars) (hmk : vs'.mark = vs.mark) (hlm : vs'.lit_mark = vs.lit_mark)
    (hmc : MarksClear h vs) : MarksClear h' vs' :=
  ⟨by unfold VarMarksClear at *; rw [hmk, hmv]; exact hmc.1,
   by unfold LitMarksClear at *; rw [hlm, hmv]; exact hmc.2⟩

private theorem coreWitness_congr_hdr {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h h' : FullHdr} {vs vs' : ArrVals}
    (hcv : h'.cur_vars = h.cur_vars) (hal : h'.arena_len = h.arena_len)
    (hwl : h'.wlen = h.wlen) (hdm : h'.dense_mode = h.dense_mode)
    (hte : h'.trail_end = h.trail_end) (hcl : h'.cur_level = h.cur_level)
    (hinc : h'.inconsistent = h.inconsistent) (hva : vs'.values = vs.values)
    (hlv : vs'.level = vs.level) (hrs : vs'.reason = vs.reason) (htr : vs'.trail = vs.trail)
    (htp : vs'.trail_pos = vs.trail_pos) (hft : vs'.frame_trail = vs.frame_trail)
    (hwv : vs'.watch_vec = vs.watch_vec) (har : vs'.arena = vs.arena)
    (hws : vs'.watch_stk = vs.watch_stk) (hw : CoreWitnessInv F0 F_cur h vs) :
    CoreWitnessInv F0 F_cur h' vs' :=
  { ext_sound := hcv ▸ hw.ext_sound, inconsistent_sound := hinc ▸ hw.inconsistent_sound
    arena := by change ArenaClausesInv _ _ _ _; rw [hcv, hal, har]; exact hw.arena
    watches := by
      change ModeWatchesInv _ _ _ _ _ _ _ _
      rw [hcv, hal, hwl, hdm, har, hwv, hws]; exact hw.watches
    cur_level_le := hcl ▸ hte ▸ hw.cur_level_le, trail_lits_lt := hte ▸ hcv ▸ htr ▸ hw.trail_lits_lt
    trail_vars_nodup := hte ▸ htr ▸ hw.trail_vars_nodup, vals_domain := hcv ▸ hva ▸ hw.vals_domain
    vals_neg_iff := hcv ▸ hva ▸ hw.vals_neg_iff
    trail_vals_true := hte ▸ hva ▸ htr ▸ hw.trail_vals_true
    vals_pos_on_trail := hcv ▸ hte ▸ hva ▸ hlv ▸ htr ▸ hw.vals_pos_on_trail
    vals_lvl_le := hcv ▸ hcl ▸ hva ▸ hlv ▸ hw.vals_lvl_le
    dec_earliest := hte ▸ hlv ▸ hrs ▸ htr ▸ hw.dec_earliest
    levels_inhabited := hcl ▸ hte ▸ hlv ▸ htr ▸ hw.levels_inhabited
    vals_level0_sound := hcv ▸ hva ▸ hlv ▸ hw.vals_level0_sound
    trail_pos_inv := hte ▸ htp ▸ htr ▸ hw.trail_pos_inv
    vals_level0_rsn_none := hcv ▸ hva ▸ hlv ▸ hrs ▸ hw.vals_level0_rsn_none
    frame_trail_lt := hcl ▸ hte ▸ hft ▸ hw.frame_trail_lt
    frame_trail_mono := hcl ▸ hft ▸ hw.frame_trail_mono
    frame_trail_before_lt := hcl ▸ hft ▸ hlv ▸ htr ▸ hw.frame_trail_before_lt
    reason_inv := by rw [hte, hcv, hva, hal, hrs, htr, hlv, har]; exact hw.reason_inv
    reason_lit_mem := by rw [hte, hrs, htr, har]; exact hw.reason_lit_mem
    srch_ok := by rw [hal, har]; exact hw.srch_ok }

/-- WP correctness of `kissat_simplify_export_loaded(hp, cnf_end, out)`. -/
theorem kissat_simplify_export_loaded_wp (Γ : Env)
    (hParse : ∀ a m Q X, Spec.Parse.parseDimacsBodyImplSpec a m Q X →
      Γ "kissat_parse_dimacs_body_impl" [i64, i64] [i64] a m Q X)
    (hPre : ∀ a m Q X, fullM6PreprocessSpec a m Q X →
      Γ "kissat_preprocess" [i64] [i64] a m Q X)
    (hTriv : ∀ a m Q X, kissatEmitTrivialCnfBytesSpec a m Q X →
      Γ "kissat_emit_trivial_cnf_bytes" [i64, i64, i64, i64] [i64] a m Q X)
    (hExp : ∀ a m Q X, kissatExportCnfBytesSpec a m Q X →
      Γ "kissat_export_cnf_bytes" [i64, i64, i64, i64] [i64] a m Q X) :
    ∀ args m Q X, kissatSimplifyExportLoadedSpec args m Q X →
      Func.wp Γ kissat_simplify_export_loaded_body args m Q X := by
  rintro ⟨hp, cnf_end, outDesc, ⟨⟩⟩ m Q X hs
  obtain ⟨h, ext, vs, cnf_ptr, out_ptr, cnfBytes, buf, i0, R,
    rfl, hcfit, hi0_le, hph, hm6, hsb, hlen, hsp, hcv, hdcur, hcl0, hte0, hprop0,
    hal0, hoom0, hprb0, hinc0, hvals0, hwvec0, hout_ne, hout_al, hout_fit,
    hcap, hout_nz, hout_fit2, hm, hQ⟩ := hs
  obtain ⟨F0_e, hw0⟩ := hsp
  have hsub : Spec.Parse.parseArrs ⊆ preprocessArrs := by decide
  have hpnd : Spec.Parse.parseArrs.Nodup := by decide
  have hpre_nd : preprocessArrs.Nodup := preprocessArrs_nodup
  have hpb : Spec.Parse.ParseHdrBounds h :=
    { dense := hsb.dense, mv_lt := hsb.mv_lt, mv_le_max := by have := hsb.bva_sum; omega
      nc_lt := hsb.nc_lt, delayed_cap_lt := hsb.delayed_cap_lt, extend_cap_lt := hsb.extend_cap_lt
      extend_len_le := hw0.extend_len_le, tmp_len_le := hsb.tmp_len_le }
  have hpsp : Spec.Parse.ParseSparseInv (shiftDownCnf CNF.empty) h vs := ⟨F0_e,
    { witness := hw0.witness, watch_ok := hw0.watch_ok, cur_level_zero := hcl0
      marks_clear := hw0.marks_clear, arena_nodup := hw0.arena_nodup
      last_learned := hw0.last_learned, first_red_ok := hw0.first_red_ok
      extend_len_le := hw0.extend_len_le
      dense_zero := hw0.dense_zero }⟩
  have hpre_parse : Spec.Parse.ParseBodyPre hp (cnf_ptr + BitVec.ofNat 64 cnfBytes.length)
      cnf_ptr cnfBytes i0 h ext vs :=
    { m6 := hm6, bounds := hpb, lens := Proofs.Full.arrLensOk_sub hsub hlen
      cend_eq := rfl, cnf_fit := hcfit, i0_le := hi0_le
      header_ok := hph
      cur_vars_eq := hcv, d_cur_eq := hdcur, cur_level_zero := hcl0, trail_end_zero := hte0
      propagated_zero := hprop0, arena_len_zero := hal0, oom_zero := hoom0
      probing_zero := hprb0, inconsistent_zero := hinc0
      values_zero := hvals0, wvec_zero := hwvec0, sparse := hpsp }
  have hm00 : ((Eq (h.At hp) ⋆ ArrSet h preprocessArrs vs) ⋆
      (array64 (hp - 2304#64) ext ⋆
        (bytes cnf_ptr cnfBytes ⋆ swpSchedRegion h ⋆
          exportOutMem outDesc out_ptr (BitVec.ofNat 64 buf.length) 0#64 ⋆
          bytes out_ptr buf ⋆ R))) m := by
    dsimp only [SearchPrepMem] at hm; exact sep_cast hm (by ac_rfl)
  have hm_carve := Proofs.Full.arrSet_carve_mem hsub hpre_nd hpnd hp h vs hm00
  have hm_parse : (bytes cnf_ptr cnfBytes ⋆ Spec.Parse.ParseM6Mem hp h ext vs ⋆
      (ArrSet h (preprocessArrs.filter (· ∉ Spec.Parse.parseArrs)) vs ⋆ swpSchedRegion h ⋆
        exportOutMem outDesc out_ptr (BitVec.ofNat 64 buf.length) 0#64 ⋆
        bytes out_ptr buf ⋆ R)) m := by
    dsimp only [Spec.Parse.ParseM6Mem]; exact sep_cast hm_carve (by ac_rfl)
  sym =>
  fsteps_nogrp
  ftactic =>
    refine wp_call_of_spec _ _ (hParse _ _ _ _ ⟨cnf_ptr, cnfBytes, i0, h, ext, vs,
      ArrSet h (preprocessArrs.filter (· ∉ Spec.Parse.parseArrs)) vs ⋆ swpSchedRegion h ⋆
        exportOutMem outDesc out_ptr (BitVec.ofNat 64 buf.length) 0#64 ⋆
        bytes out_ptr buf ⋆ R,
      hpre_parse, hm_parse, fun pb h1 ext1 vs1_sub m1 hpst hm1 => ?_⟩)
    dsimp only at hm1 ⊢
    let vs1 := Proofs.Full.patchArr Spec.Parse.parseArrs vs1_sub vs
    have hm1_a : ((Eq (h1.At hp) ⋆ ArrSet h1 Spec.Parse.parseArrs vs1_sub) ⋆
        (ArrSet h (preprocessArrs.filter (· ∉ Spec.Parse.parseArrs)) vs ⋆
          (array64 (hp - 2304#64) ext1 ⋆
            (bytes cnf_ptr cnfBytes ⋆ swpSchedRegion h ⋆
              exportOutMem outDesc out_ptr (BitVec.ofNat 64 buf.length) 0#64 ⋆
              bytes out_ptr buf ⋆ R)))) m1 := by
      dsimp only [Spec.Parse.ParseM6Mem] at hm1; exact sep_cast hm1 (by ac_rfl)
    have hm1_merged := Proofs.Full.arrSet_merge_mem hsub hpre_nd hpnd hp hpst.cfg hm1_a
    have hswp1 : swpSchedRegion h = swpSchedRegion h1 := swpSchedRegion_cfgEq hpst.cfg.symm
    have hm1_full : (bytes cnf_ptr cnfBytes ⋆ SearchPrepMem hp h1 ext1 vs1 ⋆
        exportOutMem outDesc out_ptr (BitVec.ofNat 64 buf.length) 0#64 ⋆
        bytes out_ptr buf ⋆ R) m1 := by
      dsimp only [SearchPrepMem]; rw [← hswp1]; exact sep_cast hm1_merged (by ac_rfl)
    have hcmp1 : CompactCfgCompat h h1 := CompactCfgCompat.of_cfgEq hpst.cfg
    have hmv1 : h1.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hpst.cfg
    have hsb1 : SearchHdrBounds h1 := searchHdrBounds_of_cfg hpst.cfg hsb hpst.bounds.dense
      hpst.bounds.tmp_len_le (by rw [hpst.min_clr_len, hmv1]; exact hsb.min_clr_len_le)
    have hlen1 : ArrLensOk h1 preprocessArrs vs1 :=
      Proofs.Full.arrLensOk_patch hpst.cfg hpst.lens hlen
    have hnot_ut_of : ∀ {x : BitVec 64}, x ≠ 20#64 → pb = x →
        ¬ UnitUnsatTrace h.d.mv.toNat (List.replicate (2 * h.d.mv.toNat) 0#8)
          (cnfBytes.drop i0) h.d.nc.toNat := by
      intro x hne hpx hu
      have hmv_le : h.d.mv.toNat ≤ h.max_vars.toNat := by have := hsb.bva_sum; omega
      have hvals_take : vs.values.take (2 * h.d.mv.toNat) =
          List.replicate (2 * h.d.mv.toNat) 0#8 := by
        rw [hvals0, List.take_replicate, Nat.min_eq_left (by omega)]
      have h20 := hpst.unit_trace (hvals_take ▸ hu)
      rw [hpx] at h20; exact hne h20
    clear hm1 hm1_a hm1_merged
    rw [exportOutMem_norm] at hm1_full
    sym =>
    fsteps_nogrp
    · ftactic =>
        have hpz : pb = 0#64 := ‹_›
        have hnot_ut := hnot_ut_of (by decide) hpz
        subst hpz
        exact hQ 0#64 h1 ext1 vs1 [] 0 m1 hpst.m6 hcmp1 hsb1 hlen1
          (Or.inl rfl) (by decide) (fun _ => ⟨Or.inl rfl, by framecalc using hm1_full⟩)
          (fun h => absurd rfl h) (fun hu _ => absurd hu hnot_ut)
    · ftactic =>
        have hp20 : pb = 20#64 := ‹_›
        obtain ⟨F0, hparse0, hunsat0⟩ := hpst.r20_unsat hp20
        refine call_emit_triv hTriv hcap (hp := hp) (h := h1) (ext := ext1) (vs := vs1)
          (cnf_ptr := cnf_ptr) (cnfBytes := cnfBytes) (old_len := 0#64) (R := R)
          (by dsimp only [SearchPrepMem]; framecalc using hm1_full) fun r m2 ha hb => ?_
        have hne1 : (1#64 : BitVec 64) ≠ 0#64 := by decide
        by_cases hlt12 : buf.length < 12
        · obtain ⟨rfl, hm2'⟩ := ha (by simpa [hne1, unsatDimacsBytes_len] using hlt12)
          exact hQ 0#64 h1 ext1 vs1 [] 12 m2 hpst.m6 hcmp1 hsb1 hlen1
            (Or.inl rfl) (by decide)
            (fun _ => ⟨Or.inr hlt12, by simpa [hne1, unsatDimacsBytes_len] using hm2'⟩)
            (fun h => absurd rfl h) (fun _ hge12 => absurd hlt12 (by omega))
        · have hge12 : 12 ≤ buf.length := Nat.le_of_not_lt hlt12
          obtain ⟨rfl, hm2'⟩ := hb (by simpa [hne1, unsatDimacsBytes_len] using hge12)
          exact hQ 20#64 h1 ext1 vs1 unsatDimacsBytes 12 m2 hpst.m6 hcmp1 hsb1 hlen1
            (Or.inr (Or.inr (Or.inr rfl))) (by decide)
            (fun h => absurd h (by decide))
            (fun _ => ⟨by decide, hge12, unsatDimacsBytes_len,
              ⟨F0, kissatCnfToDimacs [[]], hparse0, parseDimacs_unsatDimacsBytes,
                fun _ => hunsat0⟩,
              fun _ => ⟨rfl, F0, hparse0, hunsat0⟩, fun h => absurd h (by decide),
              by simpa [hne1, unsatDimacsBytes_len] using hm2'⟩)
            (fun _ _ => rfl)
    · ftactic =>
        have hp1 : pb = 1#64 := by
          rcases hpst.ret_cases with rfl | rfl | rfl
          · exact absurd rfl ‹_›
          · rfl
          · exact absurd rfl ‹_›
        obtain ⟨cnfIn, hparse_in, hsp_p, hcl1⟩ := hpst.r1_inv hp1
        obtain ⟨F_cur1, hw1⟩ := hsp_p
        have hcnf_pos : CnfVarsPos cnfIn := parseDimacs_vars_pos hparse_in
        have hnot_ut := hnot_ut_of (by decide) hp1
        have e_ar : vs1.arena = vs1_sub.arena := Proofs.Full.patchArr_mem (a := .arena) (by decide)
        have e_wv : vs1.watch_vec = vs1_sub.watch_vec :=
          Proofs.Full.patchArr_mem (a := .watch_vec) (by decide)
        have e_ws : vs1.watch_stk = vs1_sub.watch_stk :=
          Proofs.Full.patchArr_mem (a := .watch_stk) (by decide)
        have e_mk : vs1.mark = vs1_sub.mark := Proofs.Full.patchArr_mem (a := .mark) (by decide)
        have e_lm : vs1.lit_mark = vs1_sub.lit_mark :=
          Proofs.Full.patchArr_mem (a := .lit_mark) (by decide)
        have e_ll : vs1.last_learned = vs1_sub.last_learned :=
          Proofs.Full.patchArr_mem (a := .last_learned) (by decide)
        have e_gu : vs1.glue_used = vs1_sub.glue_used :=
          Proofs.Full.patchArr_mem (a := .glue_used) (by decide)
        have hcw1 := coreWitness_congr_hdr rfl rfl rfl rfl rfl rfl rfl
          (Proofs.Full.patchArr_mem (a := .values) (by decide))
          (Proofs.Full.patchArr_mem (a := .level) (by decide))
          (Proofs.Full.patchArr_mem (a := .reason) (by decide))
          (Proofs.Full.patchArr_mem (a := .trail) (by decide))
          (Proofs.Full.patchArr_mem (a := .trail_pos) (by decide))
          (Proofs.Full.patchArr_mem (a := .frame_trail) (by decide))
          e_wv e_ar e_ws hw1.witness
        have hsp1 : SearchSparseInv (shiftDownCnf cnfIn) h1 vs1 := ⟨F_cur1,
          { witness := hcw1
            watch_ok := Proofs.Dense.denseWatchLargeOk_congr hw1.watch_ok rfl rfl rfl rfl
              e_ar e_wv e_ws
            frame_dec_ok := searchFrameDecOk_of_zero hcl1 _
            marks_clear := marksClear_congr rfl e_mk e_lm hw1.marks_clear
            arena_nodup := by rw [e_ar]; exact hw1.arena_nodup
            last_learned := by rw [e_ar, e_ll]; exact hw1.last_learned
            first_red_ok := by rw [e_ar]; exact hw1.first_red_ok
            extend_len_le := hw1.extend_len_le, dense_zero := hw1.dense_zero
            swp_sched_len_le := by
              rw [e_gu, hpst.glue_used23_eq, hmv1]
              exact hw0.swp_sched_len_le }⟩
        refine wp_call_of_spec _ _ (hPre _ _ _ _ ?_)
        dsimp only [vals, Arg.val]
        refine fullM6PreprocessSpec_of
          hpst.m6 hsb1 hlen1 hsp1 hcl1 (by dsimp only [SearchPrepMem]; framecalc using hm1_full)
          fun pp h2 ext2 vs2 m2 hm6_2 hcmp2 hsb2 hlen2 hpp _ h20p h1p _ hm2 => ?_
        dsimp only at hm2 ⊢
        have hcmp12 : CompactCfgCompat h h2 := hcmp1.trans hcmp2
        sym =>
        fsteps_nogrp
        · ftactic =>
            have hunsat0 : cnfIn.Unsat := shiftDownCnf_unsat hcnf_pos (h20p ‹_›)
            refine call_emit_triv hTriv hcap (hp := hp) (h := h2) (ext := ext2) (vs := vs2)
              (cnf_ptr := cnf_ptr) (cnfBytes := cnfBytes) (old_len := 0#64) (R := R)
              (by dsimp only [SearchPrepMem]; framecalc using hm2) fun r m3 ha hb => ?_
            have hne1 : (1#64 : BitVec 64) ≠ 0#64 := by decide
            by_cases hlt12 : buf.length < 12
            · obtain ⟨rfl, hm3'⟩ := ha (by simpa [hne1, unsatDimacsBytes_len] using hlt12)
              exact hQ 0#64 h2 ext2 vs2 [] 12 m3 hm6_2 hcmp12 hsb2 hlen2
                (Or.inl rfl) (by decide)
                (fun _ => ⟨Or.inr hlt12,
                  by simpa [hne1, unsatDimacsBytes_len] using hm3'⟩)
                (fun h => absurd rfl h) (fun hu _ => absurd hu hnot_ut)
            · have hge12 : 12 ≤ buf.length := Nat.le_of_not_lt hlt12
              obtain ⟨rfl, hm3'⟩ := hb (by simpa [hne1, unsatDimacsBytes_len] using hge12)
              exact hQ 20#64 h2 ext2 vs2 unsatDimacsBytes 12 m3 hm6_2 hcmp12 hsb2 hlen2
                (Or.inr (Or.inr (Or.inr rfl))) (by decide)
                (fun h => absurd h (by decide))
                (fun _ => ⟨by decide, hge12, unsatDimacsBytes_len,
                  ⟨cnfIn, kissatCnfToDimacs [[]], hparse_in, parseDimacs_unsatDimacsBytes,
                    fun _ => hunsat0⟩,
                  fun _ => ⟨rfl, cnfIn, hparse_in, hunsat0⟩, fun h => absurd h (by decide),
                  by simpa [hne1, unsatDimacsBytes_len] using hm3'⟩)
                (fun _ _ => rfl)
        · ftactic =>
            refine call_emit_triv hTriv hcap (hp := hp) (h := h2) (ext := ext2) (vs := vs2)
              (cnf_ptr := cnf_ptr) (cnfBytes := cnfBytes) (old_len := 0#64) (R := R)
              (by dsimp only [SearchPrepMem]; framecalc using hm2) fun r m3 ha hb => ?_
            have hze0 : ¬ ((0#64 : BitVec 64) ≠ 0#64) := fun h => h rfl
            by_cases hlt10 : buf.length < 10
            · obtain ⟨rfl, hm3'⟩ := ha (by simpa [hze0, satEmptyDimacsBytes_len] using hlt10)
              exact hQ 0#64 h2 ext2 vs2 [] 10 m3 hm6_2 hcmp12 hsb2 hlen2
                (Or.inl rfl) (by decide)
                (fun _ => ⟨Or.inr hlt10,
                  by simpa [hze0, satEmptyDimacsBytes_len] using hm3'⟩)
                (fun h => absurd rfl h) (fun hu _ => absurd hu hnot_ut)
            · have hge10 : 10 ≤ buf.length := Nat.le_of_not_lt hlt10
              obtain ⟨rfl, hm3'⟩ := hb (by simpa [hze0, satEmptyDimacsBytes_len] using hge10)
              exact hQ 10#64 h2 ext2 vs2 satEmptyDimacsBytes 10 m3 hm6_2 hcmp12 hsb2 hlen2
                (Or.inr (Or.inr (Or.inl rfl))) (by decide)
                (fun h => absurd h (by decide))
                (fun _ => ⟨by decide, hge10, satEmptyDimacsBytes_len,
                  ⟨cnfIn, kissatCnfToDimacs [], hparse_in, parseDimacs_satEmptyDimacsBytes,
                    fun hu => absurd hu satEmptyDimacsCnf_not_unsat⟩,
                  fun h => absurd h (by decide), fun _ => ⟨rfl, cnfIn, hparse_in⟩,
                  by simpa [hze0, satEmptyDimacsBytes_len] using hm3'⟩)
                (fun hu _ => absurd hu hnot_ut)
        · ftactic =>
            exact hQ 0#64 h2 ext2 vs2 [] 0 m2 hm6_2 hcmp12 hsb2 hlen2
              (Or.inl rfl) (by decide) (fun _ => ⟨Or.inl rfl, by framecalc using hm2⟩)
              (fun h => absurd rfl h) (fun hu _ => absurd hu hnot_ut)
        · ftactic =>
            obtain ⟨hsp2, hcl2⟩ := h1p ‹pp = 1#64›
            obtain ⟨F_cur2, hw2⟩ := hsp2
            refine wp_call_of_spec _ _ (hExp _ _ _ _ ?_)
            dsimp only [vals, Arg.val]
            refine ⟨hp, shiftDownCnf cnfIn, F_cur2, h2, vs2,
              out_ptr, outDesc + 16#64, 0#64, buf,
              swpSchedRegion h2 ⋆ bytes cnf_ptr cnfBytes ⋆ array64 (hp - 2304#64) ext2 ⋆
                cell64 outDesc out_ptr ⋆ cell64 (outDesc + 8#64) (BitVec.ofNat 64 buf.length) ⋆
                R,
              rfl, hcap, hsb2.dense, hlen2, hw2.witness, by framecalc using hm2,
              fun ok h3 vs3 outBytes written m3 hcfg3 hb3 hlen3 hw3 hl03 hnoop3 _ hinc3 _ _ _ _ _ _
                hok hwr_lt hok0 hok1 => ?_⟩
            obtain ⟨hh3, _⟩ := hnoop3 hcl2
            have hswp3 : swpSchedRegion h2 = swpSchedRegion h3 :=
              congrArg swpSchedRegion hh3.symm
            have hsb3 : SearchHdrBounds h3 := hh3 ▸ hsb2
            have hcmp13 : CompactCfgCompat h h3 := hh3 ▸ hcmp12
            sym =>
            fsteps_nogrp
            · ftactic =>
                obtain rfl := ‹ok = 0#64›
                obtain ⟨_, _, hm3'⟩ := hok0 rfl
                refine wp_join_group (ts := [])
                  (fun _ m' => ∃ out_len' : Nat, out_len' < 2 ^ 64 ∧
                    (out_len' = 0 ∨ buf.length < out_len') ∧
                    (bytes cnf_ptr cnfBytes ⋆ SearchPrepMem hp h3 ext2 vs3 ⋆
                      exportOutMem outDesc out_ptr (BitVec.ofNat 64 buf.length)
                        (BitVec.ofNat 64 out_len') ⋆ bytes out_ptr buf ⋆ R) m')
                  (fun _ _ m' ⟨out_len', hlt', hcond', hm'⟩ => by
                    sym =>
                    fsteps_nogrp
                    exact hQ 0#64 h3 ext2 vs3 [] out_len' m' hm6_2 hcmp13 hsb3 hlen3
                      (Or.inl rfl) hlt' (fun _ => ⟨hcond', hm'⟩) (fun h => absurd rfl h)
                      (fun hu _ => absurd hu hnot_ut))
                  (fun J hJ => by
                    sym =>
                    fsteps_nogrp
                    · ftactic =>
                        refine ⟨0, by decide, Or.inl rfl, ?_⟩
                        try dsimp only [SearchPrepMem]
                        rw [← hswp3]; framecalc
                    · ftactic =>
                        have hlt_w : buf.length < written := by
                          have hnc : ¬ written % 2 ^ 64 ≤ buf.length % 2 ^ 64 := ‹_›
                          rw [Nat.mod_eq_of_lt hwr_lt, Nat.mod_eq_of_lt hcap] at hnc
                          exact Nat.lt_of_not_ge hnc
                        refine ⟨written, hwr_lt, Or.inr hlt_w, ?_⟩
                        try dsimp only [SearchPrepMem]
                        rw [← hswp3]; framecalc)
            · ftactic =>
                have hok_eq1 : ok = 1#64 := hok.elim (fun h0 => absurd h0 ‹ok ≠ 0#64›) id
                obtain ⟨hout_eq, hwr_eq, hwr_le, ⟨cnfOut, hpOut, _, huOut⟩, hm3'⟩ := hok1 hok_eq1
                have hwr_pos : 0 < written := by
                  rw [hwr_eq, hout_eq]; exact exportStateBytes_len_pos h3 vs3
                have hu_dim : cnfOut.Unsat → cnfIn.Unsat :=
                  fun hu => shiftDownCnf_unsat hcnf_pos (huOut hu)
                sym =>
                fsteps_nogrp
                · ftactic =>
                    have hinc_ne : h3.inconsistent ≠ 0#64 := ‹_›
                    have hout_unsat : outBytes = unsatDimacsBytes := by
                      rw [hout_eq]; exact exportStateBytes_inconsistent_eq hinc_ne
                    have hunsat0 : cnfIn.Unsat := shiftDownCnf_unsat hcnf_pos
                      (hw3.ext_sound.2 (hw3.inconsistent_sound hinc_ne))
                    exact hQ 20#64 h3 ext2 vs3 outBytes written _ hm6_2 hcmp13 hsb3 hlen3
                      (Or.inr (Or.inr (Or.inr rfl))) hwr_lt (fun h => absurd h (by decide))
                      (fun _ => ⟨hwr_pos, hwr_le, hwr_eq.symm,
                        ⟨cnfIn, cnfOut, hparse_in, hpOut, hu_dim⟩,
                        fun _ => ⟨hout_unsat, cnfIn, hparse_in, hunsat0⟩,
                        fun h => absurd h (by decide),
                        by try dsimp only [SearchPrepMem]
                           rw [← hswp3]; framecalc using hm3'⟩)
                      (fun hu _ => absurd hu hnot_ut)
                · ftactic =>
                    exact hQ 1#64 h3 ext2 vs3 outBytes written _ hm6_2 hcmp13 hsb3 hlen3
                      (Or.inr (Or.inl rfl)) hwr_lt (fun h => absurd h (by decide))
                      (fun _ => ⟨hwr_pos, hwr_le, hwr_eq.symm,
                        ⟨cnfIn, cnfOut, hparse_in, hpOut, hu_dim⟩,
                        fun h => absurd h (by decide), fun h => absurd h (by decide),
                        by try dsimp only [SearchPrepMem]
                           rw [← hswp3]; framecalc using hm3'⟩)
                      (fun hu _ => absurd hu hnot_ut)

end

end LeanQbe.T.Examples.Kissat.ExportCnfEntryProof
