/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.ExportCnfState
public import LeanQbe.T.Examples.Kissat.ExportCnfFmtProof
public import LeanQbe.T.Examples.Kissat.Spec.HdrRecord
public import LeanQbe.T.Examples.Kissat.Spec.HdrFrame
public import LeanQbe.T.Examples.Kissat.Spec.ArrSet
public import LeanQbe.T.Examples.Kissat.Spec.Arena.Base
public import LeanQbe.T.Examples.Kissat.Spec.Dense.Base
public import LeanQbe.T.Examples.Kissat.Spec.Backtrack.kissat_backtrack
public import LeanQbe.T.Examples.Kissat.Spec.Search.Base
public import LeanQbe.T.Examples.Kissat.Spec.Ref.Base
public import LeanQbe.T.Examples.Kissat.Spec.Ref.Dimacs
public import LeanQbe.T.Logic.Bytes
public import LeanQbe.T.Logic.Rules
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Arena
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Watch
import LeanQbe.T.Examples.Kissat.Proofs.Full.Adapters3Base
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.ControlComb
import Kraken.Mem
import Kraken.Separation

/-!
# Verification and UNSAT-Soundness Proofs for `ExportCnfState`

Proves (`0` `import all`, `0` `@[expose]` on theorems/lemmas, `<= std3`,
`0` legacy `Proof.*` imports):
1. Pure clause extraction from `(h : FullHdr, vs : ArrVals)` (`exportTrailUnitClauses`,
   `exportBinSliceClauses`, `exportBinClauses`, `exportArenaClauses`, `exportStateClauses`,
   `exportStateBytes`), exact size/byte-length bounds (`< 2^31` clauses, `< 2^36` bytes — zero
   64-bit overflow), and semantic soundness:
   - `exportStateBytes_sound`: under `CoreWitnessInv F0 F_cur h vs` at level 0,
     `parseDimacs (exportStateBytes h vs) = some cnfOut` and `cnfOut.Unsat → F0.Unsat`.
   - `exportStateBytes_sound_dimacs`: 1-based input `cnfIn` corollary
     (`cnfOut.Unsat → cnfIn.Unsat`).
2. `XPost`-polymorphic parametric `(Γ : Env)` WP proofs for all five C0 functions:
   - `kissat_export_arena_next_wp`
   - `kissat_export_trail_units_wp`
   - `kissat_export_bin_clauses_wp` (uniformly covering sparse 2WL and dense occurrence watch modes)
   - `kissat_export_arena_clauses_wp` (`PH_SHRK`-aware, filtering `(hdr & (PH_GARB | PH_RED)) == 0`)
   - `kissat_export_cnf_bytes_wp` (optional `kissat_backtrack(h, 0ULL)` against
     `Spec.Backtrack.backtrackSpec`, inconsistent `"p cnf 0 1\n0\n"`, 2-pass count/emit).
3. Closed module certification (`exportCnfStateEnv_moduleOk`, `exportCnfStateFns_sound_in`) ready
   for direct compositional integration into any Kissat assembly.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.ExportCnfState

open Std Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.LratBytes
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref hiding dimacsBound parseDimacs
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Search
open LeanQbe.T.Examples.Kissat.ExportCnfFmt
open Kraken.Bedrock2.Test
open scoped LeanQbe.T.FC LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto

/-! ## 1. Pure Clause Extraction and `XPost`-Polymorphic `Spec` Contracts -/

@[expose] public section

/-- Level-0 trail unit clauses `[l]` extracted from `vs.trail[0 ..< h.trail_end)`. -/
def exportTrailUnitClauses (h : FullHdr) (vs : ArrVals) : List (List Nat) :=
  ((vs.trail.take h.trail_end.toNat).map BitVec.toNat).map fun l => [l]

/-- Deduplicated binary watch clauses `[l0, l1]` (`l0 < l1`) extracted from watch-stack slice
`wstk[p ..< p + rem)` (works identically in sparse 2WL and dense occurrence watch modes). -/
def exportBinSliceClauses (wstk : List (BitVec 32)) (l0 p : Nat) : Nat → List (List Nat)
  | 0 => []
  | fuel + 1 =>
    let w0 := wstk[p]?.getD 0#32
    if (w0 &&& 0x80000000#32) ≠ 0#32 then
      let l1 := (w0 &&& 0x7FFFFFFF#32).toNat
      let rest := exportBinSliceClauses wstk l0 (p + 1) fuel
      if l0 < l1 then [l0, l1] :: rest else rest
    else
      match fuel with
      | 0 => []
      | fuel' + 1 => exportBinSliceClauses wstk l0 (p + 2) fuel'

/-- All deduplicated binary clauses `[l0, l1]` (`l0 < l1`) across `0 ..< 2 * h.cur_vars`. -/
def exportBinClauses (h : FullHdr) (vs : ArrVals) : List (List Nat) :=
  (List.range (2 * h.cur_vars.toNat)).flatMap fun l0 =>
    exportBinSliceClauses vs.watch_stk l0 (watchOff vs.watch_vec l0) (watchSize vs.watch_vec l0)

/-- Predicate selecting live irredundant arena clauses (`(hdr & (PH_GARB | PH_RED)) == 0`). -/
def fullArenaClauseIrredLiveCore (ar : List (BitVec 32)) (r : Nat) : Bool :=
  (arenaHdr ar r &&& 0x00480000#32) == 0#32

/-- All live irredundant arena clauses in scan order (`arenaClauseRefs`). -/
def exportArenaClauses (h : FullHdr) (vs : ArrVals) : List (List Nat) :=
  ((arenaClauseRefs vs.arena h.arena_len.toNat).filter
    (fullArenaClauseIrredLiveCore vs.arena)).map (arenaClauseLits vs.arena)

/-- Complete exported 0-based Kissat clause list for a level-0 state `(h, vs)`. -/
def exportStateClauses (h : FullHdr) (vs : ArrVals) : List (List Nat) :=
  if h.inconsistent ≠ 0#64 then [[]]
  else exportTrailUnitClauses h vs ++ exportBinClauses h vs ++ exportArenaClauses h vs

/-- Declared DIMACS header `max_var` for level-0 state `h`. -/
def exportStateMv (h : FullHdr) : Nat :=
  if h.inconsistent ≠ 0#64 then 0 else h.cur_vars.toNat

/-- Complete emitted ASCII DIMACS byte stream for level-0 state `(h, vs)`. -/
def exportStateBytes (h : FullHdr) (vs : ArrVals) : List UInt8 :=
  emitDimacsBytes (exportStateMv h) (exportStateClauses h vs)

/-- `XPost`-polymorphic WP contract for `kissat_export_arena_next(h, cref)`. -/
def kissatExportArenaNextSpec : Spec [i64, i64] [i64] :=
  fun args m Q _ =>
    ∃ (hp : BitVec 64) (h : FullHdr) (ar : List (BitVec 32)) (cref : BitVec 64)
      (R : Mem 64 → Prop),
      args = (hp, cref, ()) ∧
      DenseHdrBounds h ∧
      ar.length = h.arena_cap.toNat ∧
      cref.toNat ≤ h.arena_len.toNat ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ R) m ∧
      Q (BitVec.ofNat 64 (arenaNextOff ar h.arena_len.toNat cref.toNat), ()) m

/-- `XPost`-polymorphic WP contract for `kissat_export_trail_units(h, out, cap, pos, cnt_ptr)`. -/
def kissatExportTrailUnitsSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun args m Q _ =>
    ∃ (hp : BitVec 64) (h : FullHdr) (vs : ArrVals) (out cnt_ptr : BitVec 64)
      (buf : List UInt8) (pos cnt0 : Nat) (R : Mem 64 → Prop),
      let emitBs := (exportTrailUnitClauses h vs).flatMap emitDimacsClauseBytes
      args = (hp, out, BitVec.ofNat 64 buf.length, BitVec.ofNat 64 pos, cnt_ptr, ()) ∧
      DenseHdrBounds h ∧
      vs.trail.length = h.max_vars.toNat ∧
      buf.length < 2 ^ 64 ∧
      pos + emitBs.length < 2 ^ 64 ∧
      cnt0 + h.trail_end.toNat < 2 ^ 64 ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.trail vs.trail ⋆ bytes out buf ⋆
        cell64 cnt_ptr (BitVec.ofNat 64 cnt0) ⋆ R) m ∧
      ∀ m',
        (Eq (h.At hp) ⋆ array (t := i32) h.trail vs.trail ⋆
          bytes out (writeSlice buf pos emitBs) ⋆
          cell64 cnt_ptr (BitVec.ofNat 64 (cnt0 + h.trail_end.toNat)) ⋆ R) m' →
        Q (BitVec.ofNat 64 (pos + emitBs.length), ()) m'

/-- `XPost`-polymorphic WP contract for `kissat_export_bin_clauses(h, out, cap, pos, cnt_ptr)`. -/
def kissatExportBinClausesSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun args m Q _ =>
    ∃ (hp : BitVec 64) (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals)
      (out cnt_ptr : BitVec 64) (buf : List UInt8) (pos cnt0 : Nat) (R : Mem 64 → Prop),
      let cls := exportBinClauses h vs
      let emitBs := cls.flatMap emitDimacsClauseBytes
      args = (hp, out, BitVec.ofNat 64 buf.length, BitVec.ofNat 64 pos, cnt_ptr, ()) ∧
      DenseHdrBounds h ∧
      vs.watch_vec.length = 4 * h.max_vars.toNat ∧
      vs.watch_stk.length = h.wcap.toNat ∧
      ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat h.dense_mode
        vs.arena vs.watch_vec vs.watch_stk ∧
      buf.length < 2 ^ 64 ∧
      pos + emitBs.length < 2 ^ 64 ∧
      cnt0 + cls.length < 2 ^ 64 ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
        array (t := i32) h.watch_stk vs.watch_stk ⋆ bytes out buf ⋆
        cell64 cnt_ptr (BitVec.ofNat 64 cnt0) ⋆ R) m ∧
      ∀ m',
        (Eq (h.At hp) ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
          array (t := i32) h.watch_stk vs.watch_stk ⋆
          bytes out (writeSlice buf pos emitBs) ⋆
          cell64 cnt_ptr (BitVec.ofNat 64 (cnt0 + cls.length)) ⋆ R) m' →
        Q (BitVec.ofNat 64 (pos + emitBs.length), ()) m'

/-- `XPost`-polymorphic WP contract for `kissat_export_arena_clauses(h, out, cap, pos, cnt_ptr)`. -/
def kissatExportArenaClausesSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun args m Q _ =>
    ∃ (hp : BitVec 64) (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals)
      (out cnt_ptr : BitVec 64) (buf : List UInt8) (pos cnt0 : Nat) (R : Mem 64 → Prop),
      let cls := exportArenaClauses h vs
      let emitBs := cls.flatMap emitDimacsClauseBytes
      args = (hp, out, BitVec.ofNat 64 buf.length, BitVec.ofNat 64 pos, cnt_ptr, ()) ∧
      DenseHdrBounds h ∧
      vs.arena.length = h.arena_cap.toNat ∧
      ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena ∧
      buf.length < 2 ^ 64 ∧
      pos + emitBs.length < 2 ^ 64 ∧
      cnt0 + cls.length < 2 ^ 64 ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.arena vs.arena ⋆ bytes out buf ⋆
        cell64 cnt_ptr (BitVec.ofNat 64 cnt0) ⋆ R) m ∧
      ∀ m',
        (Eq (h.At hp) ⋆ array (t := i32) h.arena vs.arena ⋆
          bytes out (writeSlice buf pos emitBs) ⋆
          cell64 cnt_ptr (BitVec.ofNat 64 (cnt0 + cls.length)) ⋆ R) m' →
        Q (BitVec.ofNat 64 (pos + emitBs.length), ()) m'

/-- Top-level `XPost`-polymorphic WP contract for `kissat_export_cnf_bytes(h, out, cap, lenp)`.
Establishes valid ASCII DIMACS grammar (`parseDimacs outBytes = some cnfOut`) and UNSAT soundness
(`cnfOut.Unsat → F0.Unsat`) directly from `CoreWitnessInv` + `DenseHdrBounds` + `ArrLensOk`,
while preserving `CoreWitnessInv` and safe untouched `out` on dry-run or insufficient capacity. -/
def kissatExportCnfBytesSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun args m Q _ =>
    ∃ (hp : BitVec 64) (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals)
      (out out_len_ptr old_len : BitVec 64) (buf : List UInt8) (R : Mem 64 → Prop),
      args = (hp, out, BitVec.ofNat 64 buf.length, out_len_ptr, ()) ∧
      buf.length < 2 ^ 64 ∧
      DenseHdrBounds h ∧
      ArrLensOk h preprocessArrs vs ∧
      CoreWitnessInv F0 F_cur h vs ∧
      (Eq (h.At hp) ⋆ ArrSet h preprocessArrs vs ⋆ bytes out buf ⋆
        cell64 out_len_ptr old_len ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (outBytes : List UInt8) (written : Nat)
        (m' : Mem 64),
        h.CfgEq h' →
        DenseHdrBounds h' →
        ArrLensOk h' preprocessArrs vs' →
        CoreWitnessInv F0 F_cur h' vs' →
        h'.cur_level = 0#64 →
        (h.cur_level = 0#64 → h' = h ∧ vs' = vs) →
        h'.cur_vars = h.cur_vars →
        h'.inconsistent = h.inconsistent →
        h'.arena_len = h.arena_len →
        h'.wlen = h.wlen →
        h'.dense_mode = h.dense_mode →
        vs'.arena = vs.arena →
        vs'.watch_vec = vs.watch_vec →
        vs'.watch_stk = vs.watch_stk →
        (r = 0#64 ∨ r = 1#64) →
        written < 2 ^ 64 →
        (r = 0#64 →
          (written = 0 ∨ written = (exportStateBytes h' vs').length) ∧
          (exportStateMv h' < dimacsBound →
            (exportStateClauses h' vs').length < dimacsBound →
            written = (exportStateBytes h' vs').length ∧ buf.length < written) ∧
          (Eq (h'.At hp) ⋆ ArrSet h' preprocessArrs vs' ⋆ bytes out buf ⋆
            cell64 out_len_ptr (BitVec.ofNat 64 written) ⋆ R) m') →
        (r = 1#64 →
          outBytes = exportStateBytes h' vs' ∧
          written = outBytes.length ∧
          written ≤ buf.length ∧
          (∃ cnfOut : CNF Nat,
            parseDimacs outBytes = some cnfOut ∧
            cnfOut = kissatCnfToDimacs (exportStateClauses h' vs') ∧
            (cnfOut.Unsat → F0.Unsat)) ∧
          (Eq (h'.At hp) ⋆ ArrSet h' preprocessArrs vs' ⋆
            bytes out (outBytes ++ buf.drop written) ⋆
            cell64 out_len_ptr (BitVec.ofNat 64 written) ⋆ R) m') →
        Q (r, ()) m'

/-- Closed specification environment for `exportCnfStateMod` (`4` formatter fns + `5` exporter fns +
extern `kissat_backtrack`). -/
def exportCnfStateEnv : Env :=
  fun f as rs =>
    if h : f = "kissat_backtrack" ∧ as = [i64, i64] ∧ rs = [] then
      h.2.1 ▸ h.2.2 ▸ Spec.Backtrack.backtrackSpec
    else if h : f = "kissat_export_arena_next" ∧ as = [i64, i64] ∧ rs = [i64] then
      h.2.1 ▸ h.2.2 ▸ kissatExportArenaNextSpec
    else if h : f = "kissat_export_trail_units" ∧
        as = [i64, i64, i64, i64, i64] ∧ rs = [i64] then
      h.2.1 ▸ h.2.2 ▸ kissatExportTrailUnitsSpec
    else if h : f = "kissat_export_bin_clauses" ∧
        as = [i64, i64, i64, i64, i64] ∧ rs = [i64] then
      h.2.1 ▸ h.2.2 ▸ kissatExportBinClausesSpec
    else if h : f = "kissat_export_arena_clauses" ∧
        as = [i64, i64, i64, i64, i64] ∧ rs = [i64] then
      h.2.1 ▸ h.2.2 ▸ kissatExportArenaClausesSpec
    else if h : f = "kissat_export_cnf_bytes" ∧
        as = [i64, i64, i64, i64] ∧ rs = [i64] then
      h.2.1 ▸ h.2.2 ▸ kissatExportCnfBytesSpec
    else
      exportCnfFmtEnv f as rs

end

/-! ## 2. Pure Size Bounds, Disjoint-Interval Pigeonhole, and Semantic Soundness -/

public section

private theorem arenaScanRefs_fuel_ge {ar : List (BitVec 32)} {alen : Nat} :
    ∀ {f1 f2 pos : Nat}, alen - pos ≤ f1 → alen - pos ≤ f2 →
      arenaScanRefs ar alen pos f1 = arenaScanRefs ar alen pos f2
  | 0, 0, _, _, _ => rfl
  | 0, _ + 1, pos, h1, _ => by
    have hgt : ¬ (pos + 3 ≤ alen) := by omega
    simp [arenaScanRefs, hgt]
  | _ + 1, 0, pos, _, h2 => by
    have hgt : ¬ (pos + 3 ≤ alen) := by omega
    simp [arenaScanRefs, hgt]
  | f1 + 1, f2 + 1, pos, h1, h2 => by
    unfold arenaScanRefs
    by_cases hle : pos + 3 ≤ alen
    · simp only [hle, ↓reduceIte]
      have hb := Proofs.Dense.arenaNextOff_bounds (ar := ar) (alen := alen) (cref := pos) hle
      congr 1
      exact arenaScanRefs_fuel_ge (by omega) (by omega)
    · simp [hle]

private theorem nodup_not_mem_erase_self {a : Nat} :
    ∀ {xs : List Nat}, xs.Nodup → a ∉ xs.erase a
  | [], _ => by simp
  | x :: xs, hnd => by
    rw [List.nodup_cons] at hnd
    by_cases h : x == a
    · have hxa : x = a := beq_iff_eq.mp h
      subst hxa
      simp [List.erase_cons_head, hnd.1]
    · have hne : x ≠ a := fun heq => h (beq_iff_eq.mpr heq)
      rw [List.erase_cons_tail (by simpa using h)]
      intro hm
      rcases List.mem_cons.mp hm with rfl | hrest
      · exact hne rfl
      · exact nodup_not_mem_erase_self hnd.2 hrest

private theorem nodup_length_le_of_lt :
    ∀ (N : Nat) (xs : List Nat), xs.Nodup → (∀ x ∈ xs, x < N) → xs.length ≤ N
  | 0, [], _, _ => Nat.zero_le 0
  | 0, x :: _, _, hlt => absurd (hlt x (by simp)) (by omega)
  | N + 1, xs, hnd, hlt => by
    by_cases hmem : N ∈ xs
    · have hnd' : (xs.erase N).Nodup := hnd.erase N
      have hlt' : ∀ x ∈ xs.erase N, x < N := by
        intro x hx
        have hx_in : x ∈ xs := List.mem_of_mem_erase hx
        have hltN : x < N + 1 := hlt x hx_in
        have hne : x ≠ N := fun heq => nodup_not_mem_erase_self hnd (heq ▸ hx)
        omega
      have ih := nodup_length_le_of_lt N (xs.erase N) hnd' hlt'
      have hlen : (xs.erase N).length = xs.length - 1 := List.length_erase_of_mem hmem
      have hpos : 0 < xs.length := List.length_pos_of_mem hmem
      omega
    · have ih := nodup_length_le_of_lt N xs hnd fun x hx => by
        have h1 := hlt x hx
        have hne : x ≠ N := fun heq => hmem (heq ▸ hx)
        omega
      omega

private theorem nodup_map_inj {α β : Type} {f : α → β} (hinj : ∀ a b, f a = f b → a = b) :
    ∀ {xs : List α}, xs.Nodup → (xs.map f).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, hnd => by
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, nodup_map_inj hinj hnd.2⟩
    obtain ⟨y, hy, hfy⟩ := List.mem_map.mp hm
    exact hnd.1 ((hinj y x hfy) ▸ hy)

private theorem range_map_add_nodup (off sz : Nat) :
    ((List.range sz).map (off + ·)).Nodup :=
  nodup_map_inj (fun _ _ h => by omega) List.nodup_range

private theorem mem_range_map_add_iff {off sz x : Nat} :
    x ∈ (List.range sz).map (off + ·) ↔ off ≤ x ∧ x < off + sz := by
  rw [List.mem_map]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [List.mem_range] at hi; omega
  · rintro ⟨h1, h2⟩
    exact ⟨x - off, List.mem_range.mpr (by omega), by omega⟩

private theorem flatMap_length_sum {α β : Type} (xs : List α) (f : α → List β) :
    (xs.flatMap f).length = (xs.map fun x => (f x).length).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, ih]

private theorem flatMap_range_intervals_nodup {off sz : Nat → Nat} :
    ∀ (n : Nat),
      (∀ l1 l2, l1 < n → l2 < n → l1 ≠ l2 → 0 < sz l1 → 0 < sz l2 →
        off l1 + sz l1 ≤ off l2 ∨ off l2 + sz l2 ≤ off l1) →
      ((List.range n).flatMap fun l => (List.range (sz l)).map (off l + ·)).Nodup
  | 0, _ => by simp
  | n + 1, hdisj => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.nodup_append]
    refine ⟨flatMap_range_intervals_nodup n (fun l1 l2 h1 h2 => hdisj l1 l2 (by omega) (by omega)),
      range_map_add_nodup (off n) (sz n), ?_⟩
    intro x hx y hy hxy
    subst hxy
    rw [List.mem_flatMap] at hx
    obtain ⟨l, hl, hxl⟩ := hx
    rw [List.mem_range] at hl
    rw [mem_range_map_add_iff] at hxl hy
    have hp1 : 0 < sz l := by omega
    have hp2 : 0 < sz n := by omega
    rcases hdisj l n (by omega) (by omega) (by omega) hp1 hp2 with h | h <;> omega

theorem watchStackLayout_sum_sizes_le {cur_vars wlen : Nat} {wvec wstk : List (BitVec 32)}
    (h : WatchStackLayout cur_vars wlen wvec wstk) :
    ((List.range (2 * cur_vars)).map (watchSize wvec)).sum ≤ wlen := by
  let idxList :=
    (List.range (2 * cur_vars)).flatMap fun l =>
      (List.range (watchSize wvec l)).map (watchOff wvec l + ·)
  have hlen : idxList.length = ((List.range (2 * cur_vars)).map (watchSize wvec)).sum := by
    dsimp only [idxList]
    rw [flatMap_length_sum]
    congr 1
    apply List.map_congr_left
    intro l _
    simp
  have hnd : idxList.Nodup := flatMap_range_intervals_nodup (2 * cur_vars) h.disjoint
  have hlt : ∀ x ∈ idxList, x < wlen := by
    intro x hx
    rw [List.mem_flatMap] at hx
    obtain ⟨l, hl, hxl⟩ := hx
    rw [List.mem_range] at hl
    rw [mem_range_map_add_iff] at hxl
    have hb := h.bounds l hl
    omega
  rw [← hlen]
  exact nodup_length_le_of_lt wlen idxList hnd hlt

private theorem emitDimacsClauseBytes_length_le {cl : List Nat}
    (hcl : ∀ l ∈ cl, l < 2 ^ 64) :
    (emitDimacsClauseBytes cl).length ≤ 22 * cl.length + 2 := by
  unfold emitDimacsClauseBytes
  rw [List.length_append, List.length_cons, List.length_cons, List.length_nil]
  suffices (cl.flatMap emitDimacsLitBytes).length ≤ 22 * cl.length by omega
  induction cl with
  | nil => simp
  | cons l ls ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have h1 := emitDimacsLitBytes_length_le_22 (hcl l (by simp))
    have h2 := ih (fun x hx => hcl x (by simp [hx]))
    omega

theorem exportTrailUnitClauses_length {h : FullHdr} {vs : ArrVals}
    (hb : DenseHdrBounds h) (htrl : vs.trail.length = h.max_vars.toNat) :
    (exportTrailUnitClauses h vs).length = h.trail_end.toNat := by
  unfold exportTrailUnitClauses
  simp only [List.length_map, List.length_take]
  have := hb.trail_end_le; have := hb.cur_vars_le
  omega

theorem exportTrailUnitClauses_bytes_le {h : FullHdr} {vs : ArrVals}
    (hb : DenseHdrBounds h) (htrl : vs.trail.length = h.max_vars.toNat) :
    ((exportTrailUnitClauses h vs).flatMap emitDimacsClauseBytes).length ≤
      24 * h.trail_end.toNat := by
  have hbound : ∀ (xs : List (BitVec 32)),
      (((xs.map BitVec.toNat).map fun l => [l]).flatMap emitDimacsClauseBytes).length ≤
        24 * xs.length := by
    intro xs
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.flatMap_cons, List.length_append, List.length_cons]
      have hx : x.toNat < 2 ^ 64 := lt_trans x.isLt (by decide : 2 ^ 32 < 2 ^ 64)
      have h1 := emitDimacsClauseBytes_length_le (cl := [x.toNat]) (by simp [hx])
      simp only [List.length_singleton] at h1
      omega
  have hh := hbound (vs.trail.take h.trail_end.toNat)
  have ht : (vs.trail.take h.trail_end.toNat).length = h.trail_end.toNat := by
    rw [List.length_take]
    have := hb.trail_end_le; have := hb.cur_vars_le; omega
  rw [ht] at hh
  exact hh

theorem exportTrailUnitClauses_sound {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hb : DenseHdrBounds h)
    (htrl : vs.trail.length = h.max_vars.toNat) (hw : CoreWitnessInv F0 F_cur h vs)
    (hl0 : h.cur_level = 0#64) :
    ∀ cl ∈ exportTrailUnitClauses h vs,
      (∀ l ∈ cl, l < 2 * h.cur_vars.toNat) ∧ (cnfOfClauses F_cur).EntailsClause (cnfClause cl) := by
  intro cl hcl
  unfold exportTrailUnitClauses at hcl
  rw [List.mem_map] at hcl
  obtain ⟨l, hl, rfl⟩ := hcl
  rw [List.mem_map] at hl
  obtain ⟨bv, hbv, rfl⟩ := hl
  obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hbv
  have htrl_lt : h.trail_end.toNat ≤ vs.trail.length := by
    have := hb.trail_end_le; have := hb.cur_vars_le; omega
  have hi_te : i < h.trail_end.toNat := by rw [List.length_take] at hi; omega
  rw [List.getElem_take] at hget
  have hget_opt : (vs.trail[i]?.getD 0#32).toNat = bv.toNat := by
    rw [List.getElem?_eq_getElem (by omega), Option.getD_some, hget]
  have hlit_lt := hw.trail_lits_lt i hi_te
  have hlvl_le := hw.lvl_le i hi_te
  have hcl0 : h.cur_level.toNat = 0 := by rw [hl0]; rfl
  rw [hcl0] at hlvl_le
  have hlvl_z : (vs.level[(vs.trail[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = 0 := by omega
  have hent := hw.level0_sound i hi_te hlvl_z
  rw [hget_opt] at hlit_lt hent
  exact ⟨fun x hx => by rw [List.mem_singleton.mp hx]; exact hlit_lt, hent⟩

/-- Unified sparse/dense slice validity predicate (`WatchSliceOk` when `dense_mode = 0`,
`DenseWatchSliceOk` otherwise). -/
private def ModeWatchSliceOk (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals)
    (l0 p rem : Nat) : Prop :=
  if h.dense_mode = 0#64 then
    WatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena vs.watch_stk l0 p rem
  else
    DenseWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena vs.watch_stk l0 p rem

private theorem modeWatchesInv_slice {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    (hw : ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat h.dense_mode
      vs.arena vs.watch_vec vs.watch_stk)
    {l0 : Nat} (hl0 : l0 < 2 * h.cur_vars.toNat) :
    ModeWatchSliceOk F_cur h vs l0 (watchOff vs.watch_vec l0) (watchSize vs.watch_vec l0) := by
  by_cases hdm : h.dense_mode = 0#64
  · simp only [ModeWatchesInv, hdm, ↓reduceIte] at hw
    simp only [ModeWatchSliceOk, hdm, ↓reduceIte]
    exact hw.slices l0 hl0
  · simp only [ModeWatchesInv, hdm, ↓reduceIte] at hw
    simp only [ModeWatchSliceOk, hdm, ↓reduceIte]
    exact hw.slices l0 hl0

private theorem modeWatchesInv_layout {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    (hw : ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat h.dense_mode
      vs.arena vs.watch_vec vs.watch_stk) :
    WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk := by
  unfold ModeWatchesInv at hw
  split at hw
  · exact hw.layout
  · exact hw.layout

private theorem modeWatchSlice_step {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    {l0 p rem : Nat} (hms : ModeWatchSliceOk F_cur h vs l0 p rem) (hpos : 0 < rem) :
    ∃ w0, vs.watch_stk[p]? = some w0 ∧
      ((w0 &&& 0x80000000#32) ≠ 0#32 →
        (w0 &&& 0x7FFFFFFF#32).toNat < 2 * h.cur_vars.toNat ∧
        (cnfOfClauses F_cur).EntailsClause (cnfClause [l0, (w0 &&& 0x7FFFFFFF#32).toNat]) ∧
        ModeWatchSliceOk F_cur h vs l0 (p + 1) (rem - 1)) ∧
      ((w0 &&& 0x80000000#32) = 0#32 →
        2 ≤ rem ∧ ModeWatchSliceOk F_cur h vs l0 (p + 2) (rem - 2)) := by
  by_cases hdm : h.dense_mode = 0#64
  · rw [ModeWatchSliceOk, ite_eq_left hdm] at hms
    cases hms with
    | empty => omega
    | @bin _ r' w0 hp hflag _ hlt hent hrest =>
      refine ⟨w0, hp, fun _ => ⟨hlt, hent, by simp [ModeWatchSliceOk, hdm]; exact hrest⟩,
        fun hz => absurd hz hflag⟩
    | @large _ r' w0 _ hp _ hflag _ _ hrest =>
      refine ⟨w0, hp, fun hne => absurd hflag hne,
        fun _ => ⟨by omega, by simp [ModeWatchSliceOk, hdm]; exact hrest⟩⟩
  · rw [ModeWatchSliceOk, ite_eq_right hdm] at hms
    cases hms with
    | empty => omega
    | @bin _ r' w0 hp hflag _ hlt hent hrest =>
      refine ⟨w0, hp, fun _ => ⟨hlt, hent, by simp [ModeWatchSliceOk, hdm]; exact hrest⟩,
        fun hz => absurd hz hflag⟩
    | @occ _ r' w0 _ hp _ hflag _ _ _ hrest =>
      refine ⟨w0, hp, fun hne => absurd hflag hne,
        fun _ => ⟨by omega, by simp [ModeWatchSliceOk, hdm]; exact hrest⟩⟩

private theorem exportBinSliceClauses_props {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    (hb : DenseHdrBounds h) {l0 : Nat} (hl0 : l0 < 2 * h.cur_vars.toNat) :
    ∀ {rem p : Nat}, ModeWatchSliceOk F_cur h vs l0 p rem →
      (exportBinSliceClauses vs.watch_stk l0 p rem).length ≤ rem ∧
      ((exportBinSliceClauses vs.watch_stk l0 p rem).flatMap emitDimacsClauseBytes).length ≤
        46 * rem ∧
      ∀ cl ∈ exportBinSliceClauses vs.watch_stk l0 p rem,
        (∀ l ∈ cl, l < 2 * h.cur_vars.toNat) ∧
        (cnfOfClauses F_cur).EntailsClause (cnfClause cl) := by
  intro rem
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
    intro p hslice
    cases rem with
    | zero => simp [exportBinSliceClauses]
    | succ r =>
      obtain ⟨w0, hget, hbin, hlg⟩ := modeWatchSlice_step hslice (Nat.succ_pos r)
      have hmax := hb.max_vars_lt; unfold Ref.dimacsBound at hmax
      have hcv := hb.cur_vars_le
      have hl0_64 : l0 < 2 ^ 64 := by omega
      unfold exportBinSliceClauses
      rw [hget, Option.getD_some]
      by_cases hflag : (w0 &&& 0x80000000#32) ≠ 0#32
      · rw [ite_eq_left hflag]
        obtain ⟨hl1, hent, hrest⟩ := hbin hflag
        have hrest' : ModeWatchSliceOk F_cur h vs l0 (p + 1) r := by simpa using hrest
        obtain ⟨hlen_r, hbytes_r, hsound_r⟩ := ih r (by omega) hrest'
        have hl1_64 : (w0 &&& 0x7FFFFFFF#32).toNat < 2 ^ 64 := by omega
        by_cases hlt : l0 < (w0 &&& 0x7FFFFFFF#32).toNat
        · rw [ite_eq_left hlt]
          have hcl_len := emitDimacsClauseBytes_length_le
            (cl := [l0, (w0 &&& 0x7FFFFFFF#32).toNat]) (fun l hl => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
              rcases hl with rfl | rfl <;> assumption)
          simp only [List.length_cons, List.length_nil] at hcl_len
          refine ⟨by simp; omega, ?_, ?_⟩
          · simp only [List.flatMap_cons, List.length_append]; omega
          · intro cl hcl
            rcases List.mem_cons.mp hcl with rfl | hmem
            · exact ⟨fun l hl => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
                rcases hl with rfl | rfl <;> assumption, hent⟩
            · exact hsound_r cl hmem
        · rw [ite_eq_right hlt]
          exact ⟨by omega, by omega, hsound_r⟩
      · have hz : (w0 &&& 0x80000000#32) = 0#32 :=
          Classical.byContradiction fun hne => hflag hne
        rw [ite_eq_right hflag]
        obtain ⟨hge2, hrest⟩ := hlg hz
        cases r with
        | zero => omega
        | succ r' =>
          have hrest' : ModeWatchSliceOk F_cur h vs l0 (p + 2) r' := by simpa using hrest
          obtain ⟨hlen_r, hbytes_r, hsound_r⟩ := ih r' (by omega) hrest'
          dsimp only
          exact ⟨by omega, by omega, hsound_r⟩

theorem exportBinClauses_props {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    (hb : DenseHdrBounds h)
    (hw : ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat h.dense_mode
      vs.arena vs.watch_vec vs.watch_stk) :
    (exportBinClauses h vs).length ≤ h.wlen.toNat ∧
    ((exportBinClauses h vs).flatMap emitDimacsClauseBytes).length ≤ 46 * h.wlen.toNat ∧
    ∀ cl ∈ exportBinClauses h vs,
      (∀ l ∈ cl, l < 2 * h.cur_vars.toNat) ∧ (cnfOfClauses F_cur).EntailsClause (cnfClause cl) := by
  have hsum := watchStackLayout_sum_sizes_le (modeWatchesInv_layout hw)
  have hlen_go : ∀ (xs : List Nat), (∀ l ∈ xs, l < 2 * h.cur_vars.toNat) →
      (xs.flatMap fun l0 =>
        exportBinSliceClauses vs.watch_stk l0 (watchOff vs.watch_vec l0)
          (watchSize vs.watch_vec l0)).length ≤
      (xs.map (watchSize vs.watch_vec)).sum ∧
      ((xs.flatMap fun l0 =>
        exportBinSliceClauses vs.watch_stk l0 (watchOff vs.watch_vec l0)
          (watchSize vs.watch_vec l0)).flatMap emitDimacsClauseBytes).length ≤
      46 * (xs.map (watchSize vs.watch_vec)).sum ∧
      ∀ cl ∈ (xs.flatMap fun l0 =>
        exportBinSliceClauses vs.watch_stk l0 (watchOff vs.watch_vec l0)
          (watchSize vs.watch_vec l0)),
        (∀ l ∈ cl, l < 2 * h.cur_vars.toNat) ∧
        (cnfOfClauses F_cur).EntailsClause (cnfClause cl) := by
    intro xs hxs
    induction xs with
    | nil => simp
    | cons l0 ls ih =>
      have hl0 : l0 < 2 * h.cur_vars.toNat := hxs l0 (by simp)
      have h1 := exportBinSliceClauses_props hb hl0 (modeWatchesInv_slice hw hl0)
      have h2 := ih (fun x hx => hxs x (by simp [hx]))
      simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons,
        List.flatMap_append]
      refine ⟨by omega, by omega, fun cl hcl => ?_⟩
      rcases List.mem_append.mp hcl with hcl1 | hcl2
      · exact h1.2.2 cl hcl1
      · exact h2.2.2 cl hcl2
  obtain ⟨h1, h2, h3⟩ := hlen_go (List.range (2 * h.cur_vars.toNat))
    (fun l hl => List.mem_range.mp hl)
  exact ⟨Nat.le_trans h1 hsum, Nat.le_trans h2 (Nat.mul_le_mul_left 46 hsum), h3⟩

private theorem arenaClauseGarb_false_of_irredLive {ar : List (BitVec 32)} {r : Nat}
    (hirr : fullArenaClauseIrredLiveCore ar r = true) :
    arenaClauseGarb ar r = false := by
  unfold fullArenaClauseIrredLiveCore at hirr
  have h0 : (arenaHdr ar r &&& 0x00480000#32) = 0#32 := beq_iff_eq.mp hirr
  have hsub : (0x00480000#32 &&& 0x00080000#32) = 0x00080000#32 := by decide
  have hg : (arenaHdr ar r &&& 0x00080000#32) = 0#32 := by
    rw [← hsub, ← BitVec.and_assoc, h0]; decide
  simp [arenaClauseGarb, hg]

private theorem exportArenaScan_props {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    (hb : DenseHdrBounds h) (har_len : vs.arena.length = h.arena_cap.toNat)
    (ha : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena) :
    ∀ (fuel pos : Nat),
      (∀ r ∈ arenaScanRefs vs.arena h.arena_len.toNat pos fuel,
        r ∈ arenaClauseRefs vs.arena h.arena_len.toNat) →
      let cls := ((arenaScanRefs vs.arena h.arena_len.toNat pos fuel).filter
        (fullArenaClauseIrredLiveCore vs.arena)).map (arenaClauseLits vs.arena)
      cls.length ≤ h.arena_len.toNat - pos ∧
      (cls.flatMap emitDimacsClauseBytes).length ≤ 22 * (h.arena_len.toNat - pos) := by
  intro fuel
  induction fuel with
  | zero => intro pos _; simp [arenaScanRefs]
  | succ fuel ih =>
    intro pos hsub
    unfold arenaScanRefs
    by_cases hle : pos + 3 ≤ h.arena_len.toNat
    · rw [ite_eq_left hle]
      have hpos_mem : pos ∈ arenaClauseRefs vs.arena h.arena_len.toNat :=
        hsub pos (by simp [arenaScanRefs, hle])
      have hwf := ha.refs_wf pos hpos_mem
      have hrest_sub : ∀ r ∈ arenaScanRefs vs.arena h.arena_len.toNat
          (arenaNextOff vs.arena h.arena_len.toNat pos) fuel,
          r ∈ arenaClauseRefs vs.arena h.arena_len.toNat :=
        fun r hr => hsub r (by simp [arenaScanRefs, hle, hr])
      obtain ⟨hl_r, hb_r⟩ := ih (arenaNextOff vs.arena h.arena_len.toNat pos) hrest_sub
      have hstep : pos + 3 + arenaClauseSize vs.arena pos ≤
          arenaNextOff vs.arena h.arena_len.toNat pos := hwf.2.2.1
      have hnxt_le : arenaNextOff vs.arena h.arena_len.toNat pos ≤ h.arena_len.toNat := hwf.2.2.2.1
      have hmax := hb.max_vars_lt; unfold Ref.dimacsBound at hmax
      have hcv := hb.cur_vars_le
      by_cases hlive : fullArenaClauseIrredLiveCore vs.arena pos = true
      · simp only [List.filter_cons, hlive, ↓reduceIte, List.map_cons, List.length_cons,
          List.flatMap_cons, List.length_append]
        have hng := arenaClauseGarb_false_of_irredLive hlive
        have hlits_len :
            (arenaClauseLits vs.arena pos).length = arenaClauseSize vs.arena pos := by
          unfold arenaClauseLits
          rw [List.length_map, List.length_take, List.length_drop]
          have := hb.arena_len_le; omega
        have hcl_b := emitDimacsClauseBytes_length_le (cl := arenaClauseLits vs.arena pos)
          fun l hl => Nat.lt_trans (ha.lits_lt pos hpos_mem hng l hl) (by omega)
        rw [hlits_len] at hcl_b
        exact ⟨by omega, by omega⟩
      · have hlf : fullArenaClauseIrredLiveCore vs.arena pos = false :=
          Bool.eq_false_iff.mpr hlive
        simp only [List.filter_cons, hlf, Bool.false_eq_true, ↓reduceIte]
        exact ⟨by omega, by omega⟩
    · rw [ite_eq_right hle]; simp

theorem exportArenaClauses_props {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    (hb : DenseHdrBounds h) (har_len : vs.arena.length = h.arena_cap.toNat)
    (ha : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena) :
    (exportArenaClauses h vs).length ≤ h.arena_len.toNat ∧
    ((exportArenaClauses h vs).flatMap emitDimacsClauseBytes).length ≤ 22 * h.arena_len.toNat ∧
    ∀ cl ∈ exportArenaClauses h vs,
      (∀ l ∈ cl, l < 2 * h.cur_vars.toNat) ∧ (cnfOfClauses F_cur).EntailsClause (cnfClause cl) := by
  obtain ⟨h1, h2⟩ := exportArenaScan_props hb har_len ha h.arena_len.toNat 0 (fun _ hr => hr)
  refine ⟨by simpa [exportArenaClauses, arenaClauseRefs] using h1,
    by simpa [exportArenaClauses, arenaClauseRefs] using h2, ?_⟩
  intro cl hcl
  unfold exportArenaClauses at hcl
  rw [List.mem_map] at hcl
  obtain ⟨r, hr, rfl⟩ := hcl
  rw [List.mem_filter] at hr
  have hng := arenaClauseGarb_false_of_irredLive hr.2
  exact ⟨ha.lits_lt r hr.1 hng, ha.entails r hr.1 hng⟩

theorem exportState_counts_lt {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hb : DenseHdrBounds h)
    (htrl : vs.trail.length = h.max_vars.toNat)
    (har_len : vs.arena.length = h.arena_cap.toNat)
    (hw : CoreWitnessInv F0 F_cur h vs) :
    (exportTrailUnitClauses h vs).length + (exportBinClauses h vs).length +
      (exportArenaClauses h vs).length < 2 ^ 31 ∧
    ((exportTrailUnitClauses h vs).flatMap emitDimacsClauseBytes).length +
      ((exportBinClauses h vs).flatMap emitDimacsClauseBytes).length +
      ((exportArenaClauses h vs).flatMap emitDimacsClauseBytes).length < 2 ^ 36 ∧
    (exportStateBytes h vs).length < 2 ^ 36 := by
  have ht_l := exportTrailUnitClauses_length hb htrl
  have ht_b := exportTrailUnitClauses_bytes_le hb htrl
  obtain ⟨hb_l, hb_b, _⟩ := exportBinClauses_props hb hw.watches
  obtain ⟨ha_l, ha_b, _⟩ := exportArenaClauses_props hb har_len hw.arena
  have hmx := hb.max_vars_lt; have har := hb.arena_cap_lt; have hwc := hb.wcap_lt
  unfold Ref.dimacsBound at hmx har hwc
  have hcv := hb.cur_vars_le; have hte := hb.trail_end_le
  have hal := hb.arena_len_le; have hwl := hb.wlen_le
  refine ⟨by omega, by omega, ?_⟩
  unfold exportStateBytes exportStateMv exportStateClauses emitDimacsBytes
  by_cases hinc : h.inconsistent ≠ 0#64
  · rw [ite_eq_left hinc, ite_eq_left hinc]
    decide
  · rw [ite_eq_right hinc, ite_eq_right hinc]
    simp only [List.length_append, List.flatMap_append]
    have hhdr := emitDimacsHdrBytes_length_le_48 (mv := h.cur_vars.toNat)
      (nc := (exportTrailUnitClauses h vs).length + (exportBinClauses h vs).length +
        (exportArenaClauses h vs).length) (by omega) (by omega)
    omega

/-- Semantic UNSAT lift from 1-based exported DIMACS `kissatCnfToDimacs clauses` back to
0-based `cnfOfClauses F_cur` whenever every exported clause is entailed by `F_cur`. -/
theorem kissatCnfToDimacs_unsat_of_entails {F_cur clauses : List (List Nat)}
    (hent : ∀ cl ∈ clauses, (cnfOfClauses F_cur).EntailsClause (cnfClause cl))
    (hu : (kissatCnfToDimacs clauses).Unsat) :
    (cnfOfClauses F_cur).Unsat := by
  rw [CNF.unsat_iff_not_sat] at hu ⊢
  intro α hα
  apply hu (fun v => α (v - 1))
  rw [CNF.sat_iff_all_mem_sat]
  intro clD hclD
  rw [CNF.Internal.mem_iff, kissatCnfToDimacs, List.mem_toArray, List.mem_map] at hclD
  obtain ⟨cl, hcl, rfl⟩ := hclD
  have hsat_cl : (cnfClause cl).Sat α := CNF.entails_clause_def.mp (hent cl hcl) α hα
  rw [CNF.Clause.sat_iff_exists_mem_eq] at hsat_cl ⊢
  obtain ⟨⟨v, p⟩, hmem, heq⟩ := hsat_cl
  rw [← CNF.Clause.mem_literals_iff, cnfClause, CNF.Clause.literals_ofLiterals,
    List.mem_map] at hmem
  obtain ⟨l, hl, hlit_eq⟩ := hmem
  cases hlit_eq
  refine ⟨kissatLitToDimacs l, ?_, ?_⟩
  · rw [← CNF.Clause.mem_literals_iff, kissatClauseToDimacs, CNF.Clause.literals_ofLiterals]
    exact List.mem_map.mpr ⟨l, hl, rfl⟩
  · simpa [kissatLitToDimacs, litToLiteral] using heq

/-- Complete pure DIMACS grammar & UNSAT-soundness for `exportStateBytes h vs` at level 0. -/
theorem exportStateBytes_sound {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hb : DenseHdrBounds h)
    (htrl : vs.trail.length = h.max_vars.toNat)
    (har_len : vs.arena.length = h.arena_cap.toNat)
    (hw : CoreWitnessInv F0 F_cur h vs)
    (hl0 : h.cur_level = 0#64)
    (hmv : exportStateMv h < dimacsBound)
    (hnc : (exportStateClauses h vs).length < dimacsBound) :
    let cnfOut := kissatCnfToDimacs (exportStateClauses h vs)
    parseDimacs (exportStateBytes h vs) = some cnfOut ∧
    (cnfOut.Unsat → F0.Unsat) := by
  intro cnfOut
  by_cases hinc : h.inconsistent ≠ 0#64
  · have hmv0 : exportStateMv h = 0 := by simp [exportStateMv, hinc]
    have hcls0 : exportStateClauses h vs = [[]] := by simp [exportStateClauses, hinc]
    refine ⟨?_, fun _ => hw.ext_sound.2 (hw.inconsistent_sound hinc)⟩
    dsimp only [cnfOut]
    unfold exportStateBytes
    rw [hmv0, hcls0]
    exact parseDimacs_emitDimacsBytes (mv := 0) (clauses := [[]])
      (by simp [dimacsBound]) (by simp [dimacsBound]) (by simp)
  · have hmv0 : exportStateMv h = h.cur_vars.toNat := by simp [exportStateMv, hinc]
    have hcls0 : exportStateClauses h vs =
        exportTrailUnitClauses h vs ++ exportBinClauses h vs ++ exportArenaClauses h vs := by
      simp [exportStateClauses, hinc]
    have htrl' := exportTrailUnitClauses_sound hb htrl hw hl0
    have hbin := (exportBinClauses_props hb hw.watches).2.2
    have harn := (exportArenaClauses_props hb har_len hw.arena).2.2
    have hall : ∀ cl ∈ exportStateClauses h vs,
        (∀ l ∈ cl, l < 2 * h.cur_vars.toNat) ∧
        (cnfOfClauses F_cur).EntailsClause (cnfClause cl) := by
      intro cl hcl
      rw [hcls0] at hcl
      simp only [List.mem_append] at hcl
      rcases hcl with (h1 | h2) | h3
      · exact htrl' cl h1
      · exact hbin cl h2
      · exact harn cl h3
    have hvars : ∀ cl ∈ exportStateClauses h vs, ∀ l ∈ cl, litVar l < exportStateMv h := by
      intro cl hcl l hl
      rw [hmv0]
      exact Nat.div_lt_of_lt_mul ((hall cl hcl).1 l hl)
    exact ⟨parseDimacs_emitDimacsBytes hmv hnc hvars,
      fun hu => hw.ext_sound.2
        (kissatCnfToDimacs_unsat_of_entails (fun cl hcl => (hall cl hcl).2) hu)⟩

/-- 1-based input DIMACS corollary (`F0 = shiftDownCnf cnfIn`, `CnfVarsPos cnfIn`):
unsatisfiability of the exported simplified CNF directly proves `cnfIn.Unsat`. -/
theorem exportStateBytes_sound_dimacs {cnfIn : CNF Nat}
    {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    (hb : DenseHdrBounds h) (htrl : vs.trail.length = h.max_vars.toNat)
    (har_len : vs.arena.length = h.arena_cap.toNat) (hpos : CnfVarsPos cnfIn)
    (hw : CoreWitnessInv (shiftDownCnf cnfIn) F_cur h vs)
    (hl0 : h.cur_level = 0#64)
    (hmv : exportStateMv h < dimacsBound)
    (hnc : (exportStateClauses h vs).length < dimacsBound) :
    let cnfOut := kissatCnfToDimacs (exportStateClauses h vs)
    parseDimacs (exportStateBytes h vs) = some cnfOut ∧
    (cnfOut.Unsat → cnfIn.Unsat) := by
  obtain ⟨hp, hu⟩ := exportStateBytes_sound hb htrl har_len hw hl0 hmv hnc
  exact ⟨hp, fun huo => shiftDownCnf_unsat hpos (hu huo)⟩

/-! ## 3. Parametric `(Γ : Env)` WP Proofs for All Five C0 Functions -/

private theorem bv32_setWidth64_toNat (x : BitVec 32) : (x.setWidth 64).toNat = x.toNat := by
  have hx : x.toNat < 2 ^ 64 := lt_trans x.isLt (by decide : 2 ^ 32 < 2 ^ 64)
  simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hx]

private theorem mod64_lt_elim {a b : Nat} (h : a % 2 ^ 64 < b % 2 ^ 64)
    (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : a < b := by
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h

private theorem mod64_lt_l {a b : Nat} (h : a % 2 ^ 64 < b) (ha : a < 2 ^ 64) : a < b := by
  rwa [Nat.mod_eq_of_lt ha] at h

private theorem mod64_lt_r {a b : Nat} (h : a < b % 2 ^ 64) (hb : b < 2 ^ 64) : a < b := by
  rwa [Nat.mod_eq_of_lt hb] at h

private theorem mod64_le_elim {a b : Nat} (h : ¬ b % 2 ^ 64 < a % 2 ^ 64)
    (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : a ≤ b := by
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h; omega

private theorem mod64_le_l {a b : Nat} (h : ¬ b < a % 2 ^ 64) (ha : a < 2 ^ 64) : a ≤ b := by
  rw [Nat.mod_eq_of_lt ha] at h; omega

private theorem mod64_le_r {a b : Nat} (h : ¬ b % 2 ^ 64 < a) (hb : b < 2 ^ 64) : a ≤ b := by
  rw [Nat.mod_eq_of_lt hb] at h; omega

private theorem nat_land_mod64 (w : BitVec 32) :
    (w.toNat &&& 2147483647) % 2 ^ 64 = w.toNat &&& 2147483647 := by
  apply Nat.mod_eq_of_lt
  have h : (w &&& 0x7FFFFFFF#32).toNat < 2 ^ 32 := BitVec.isLt _
  rw [BitVec.toNat_and] at h
  exact lt_trans h (by decide : 2 ^ 32 < 2 ^ 64)

private theorem bv64_mul4_div4 (n : Nat) (hn : n * 4 < 2 ^ 64) :
    (BitVec.ofNat 64 n * 4#64).toNat / 4 = n := by
  simp [BitVec.toNat_mul, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.mod_eq_of_lt hn]

private theorem nat_mul4_div4 (n : Nat) (hn : n * 4 < 2 ^ 64) : n * 4 % 2 ^ 64 / 4 = n := by
  rw [Nat.mod_eq_of_lt hn]; omega

private theorem nat_mod_mul4_div4 (n : Nat) (hn : n * 4 < 2 ^ 64) :
    n % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 = n := by
  rw [Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64),
    Nat.mod_eq_of_lt hn]; omega

private theorem bv64_add_mul4_div4 (a b : Nat) (h : (a + b) * 4 < 2 ^ 64) :
    ((BitVec.ofNat 64 a + BitVec.ofNat 64 b) * 4#64).toNat / 4 = a + b := by
  simp [BitVec.toNat_mul, BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : a < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : b < 2 ^ 64), Nat.mod_eq_of_lt (by omega : a + b < 2 ^ 64),
    Nat.mod_eq_of_lt h]

private theorem bv64_add_ofNat1 (n : Nat) :
    (BitVec.ofNat 64 n + 1 : BitVec 64) = BitVec.ofNat 64 (n + 1) := by
  rw [show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv_add_ofNat]

private theorem bv64_uge_2e28_elim {n : Nat} (h : BitVec.toNat (268435456 : BitVec 64) ≤ n % 2 ^ 64)
    (hn : n < 2 ^ 64) : dimacsBound ≤ n := by
  rw [Nat.mod_eq_of_lt hn, show BitVec.toNat (268435456 : BitVec 64) = dimacsBound by decide] at h
  exact h

private theorem bv64_ult_2e28_elim {n : Nat}
    (h : ¬ BitVec.toNat (268435456 : BitVec 64) ≤ n % 2 ^ 64) (hn : n < 2 ^ 64) :
    n < dimacsBound := by
  rw [Nat.mod_eq_of_lt hn, show BitVec.toNat (268435456 : BitVec 64) = dimacsBound by decide] at h
  omega

private theorem call_emit_byte_at {Γ : Env}
    (hByte : ∀ a m Q X, kissatEmitByteSpec a m Q X →
      Γ "kissat_emit_byte" [i64, i64, i64, i64] [i64] a m Q X)
    {out b : BitVec 64} {buf pre : List UInt8} {pos0 : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hcap : buf.length < 2 ^ 64) (hpos : pos0 + pre.length + 1 < 2 ^ 64)
    (hm : (bytes out (writeSlice buf pos0 pre) ⋆ F) m)
    (hQ : ∀ m',
      (bytes out (writeSlice buf pos0 (pre ++ [UInt8.ofNat b.toNat])) ⋆ F) m' →
      Q (BitVec.ofNat 64 (pos0 + (pre ++ [UInt8.ofNat b.toNat]).length), ()) m') :
    Γ "kissat_emit_byte" [i64, i64, i64, i64] [i64]
      (out, BitVec.ofNat 64 buf.length, BitVec.ofNat 64 (pos0 + pre.length), b, ()) m Q X := by
  apply hByte
  have hwl : (writeSlice buf pos0 pre).length = buf.length := writeSlice_length buf pos0 pre
  refine ⟨out, writeSlice buf pos0 pre, pos0 + pre.length, b, F,
    by rw [hwl], by rw [hwl]; exact hcap, hpos, hm, fun m' _ hm' => ?_⟩
  rw [← writeSlice_append] at hm'
  have hlen : pos0 + (pre ++ [UInt8.ofNat b.toNat]).length = pos0 + pre.length + 1 := by simp; omega
  rw [← hlen]
  exact hQ m' hm'

private theorem call_emit_lit_at {Γ : Env}
    (hLit : ∀ a m Q X, kissatEmitDimacsLitSpec a m Q X →
      Γ "kissat_emit_dimacs_lit" [i64, i64, i64, i64] [i64] a m Q X)
    {out lit : BitVec 64} {buf pre : List UInt8} {pos0 : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hcap : buf.length < 2 ^ 64)
    (hpos : pos0 + pre.length + (emitDimacsLitBytes lit.toNat).length < 2 ^ 64)
    (hm : (bytes out (writeSlice buf pos0 pre) ⋆ F) m)
    (hQ : ∀ m',
      (bytes out (writeSlice buf pos0 (pre ++ emitDimacsLitBytes lit.toNat)) ⋆ F) m' →
      Q (BitVec.ofNat 64 (pos0 + (pre ++ emitDimacsLitBytes lit.toNat).length), ()) m') :
    Γ "kissat_emit_dimacs_lit" [i64, i64, i64, i64] [i64]
      (out, BitVec.ofNat 64 buf.length, BitVec.ofNat 64 (pos0 + pre.length), lit, ()) m Q X := by
  apply hLit
  have hwl : (writeSlice buf pos0 pre).length = buf.length := writeSlice_length buf pos0 pre
  refine ⟨out, writeSlice buf pos0 pre, pos0 + pre.length, lit, F,
    by rw [hwl], by rw [hwl]; exact hcap, hpos, hm, fun m' _ hm' => ?_⟩
  rw [← writeSlice_append] at hm'
  have hlen : pos0 + (pre ++ emitDimacsLitBytes lit.toNat).length =
      pos0 + pre.length + (emitDimacsLitBytes lit.toNat).length := by simp; omega
  rw [← hlen]
  exact hQ m' hm'

/-! ### 3.1 `kissat_export_arena_next` -/

theorem kissat_export_arena_next_wp (Γ : Env) :
    ∀ args m Q X, kissatExportArenaNextSpec args m Q X →
      Func.wp Γ kissat_export_arena_next_body args m Q X := by
  rintro args m Q X ⟨hp, h, ar, cref, R, rfl, hb, har_len, hcref_le, hm, hQ⟩
  have hale := hb.arena_len_le
  have hcap := hb.arena_cap_lt; unfold Ref.dimacsBound at hcap
  have hcref_lt64 : cref.toNat + 3 < 2 ^ 64 := by omega
  have hal_lt64 : h.arena_len.toNat < 2 ^ 64 := by omega
  have hidx2 : ((cref + 2#64) * 4#64).toNat / 4 = cref.toNat + 2 := by
    simp [BitVec.toNat_mul, BitVec.toNat_add,
      Nat.mod_eq_of_lt (by omega : cref.toNat + 2 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : (cref.toNat + 2) * 4 < 2 ^ 64)]
  have hidx2' := nat_mod_mul4_div4 (cref.toNat + 2) (by omega)
  have hidx0' := nat_mul4_div4 cref.toNat (by omega)
  sym =>
  fsteps_nogrp
  · ftactic =>
      have hc' : h.arena_len.toNat < (cref.toNat + 3) % 2 ^ 64 := hc
      have hgt : cref.toNat + 3 > h.arena_len.toNat := mod64_lt_r hc' hcref_lt64
      simpa [arenaNextOff, hgt] using hQ
  · ftactic =>
      have hc0 : ¬ h.arena_len.toNat < (cref.toNat + BitVec.toNat 3) % 2 ^ 64 :=
        ‹¬ h.arena_len.toNat < (cref.toNat + BitVec.toNat 3) % 2 ^ 64›
      change ¬ h.arena_len.toNat < (cref.toNat + 3) % 2 ^ 64 at hc0
      have hle3 := mod64_le_l hc0 hcref_lt64
      have hcref2_lt : cref.toNat + 2 < ar.length := by omega
      have hsz32 := (ar[cref.toNat + 2]'hcref2_lt).isLt
      have hc' : _ := hc
      change h.arena_len.toNat <
        (cref.toNat + 3 +
          ar[(cref.toNat + 2) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4].toNat) % 2 ^ 64 at hc'
      simp only [hidx2'] at hc'
      have hgtp : cref.toNat + 3 + (ar[cref.toNat + 2]'hcref2_lt).toNat > h.arena_len.toNat :=
        mod64_lt_r hc' (by omega)
      simpa [arenaNextOff, show ¬ (cref.toNat + 3 > h.arena_len.toNat) by omega,
        List.getElem?_eq_getElem hcref2_lt, hgtp] using hQ
  · ftactic =>
      have hc0 : ¬ h.arena_len.toNat < (cref.toNat + BitVec.toNat 3) % 2 ^ 64 :=
        ‹¬ h.arena_len.toNat < (cref.toNat + BitVec.toNat 3) % 2 ^ 64›
      change ¬ h.arena_len.toNat < (cref.toNat + 3) % 2 ^ 64 at hc0
      have hle3 := mod64_le_l hc0 hcref_lt64
      have hcref_lt : cref.toNat < ar.length := by omega
      have hcref2_lt : cref.toNat + 2 < ar.length := by omega
      have hsz32 := (ar[cref.toNat + 2]'hcref2_lt).isLt
      have hc' : _ := hc
      change ¬ h.arena_len.toNat <
        (cref.toNat + 3 +
          ar[(cref.toNat + 2) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4].toNat) % 2 ^ 64 at hc'
      simp only [hidx2'] at hc'
      have hlep := mod64_le_l hc' (by omega)
      let p0 := cref.toNat + 3 + (ar[cref.toNat + 2]'hcref2_lt).toNat
      have hp0_bv : cref + 3 + (ar[((cref + 2#64) * 4#64).toNat / 4]'(by
            rw [hidx2]; exact hcref2_lt)).setWidth 64 = BitVec.ofNat 64 p0 := by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_add, BitVec.toNat_mul,
          Nat.mod_eq_of_lt (by omega : cref.toNat + 2 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : (cref.toNat + 2) * 4 < 2 ^ 64),
          Nat.mod_eq_of_lt hcref_lt64, p0]
      refine wp_join_state_pure (ts := [i64]) (α := Unit)
        (proj := fun _ =>
          (BitVec.ofNat 64 (arenaNextOff ar h.arena_len.toNat cref.toNat), ()))
        (Inv := fun _ => True) (fun _ _ _ => by c0_hsteps_nogrp; exact hQ)
        (fun Jshrk hJshrk => ?_)
      sym =>
      fsteps_nogrp
      · ftactic =>
          have hshrk : ar[cref.toNat]'hcref_lt &&& 0x00800000#32 ≠ 0#32 := by
            simpa [hidx0'] using hc
          have hnext_eq : arenaNextOff ar h.arena_len.toNat cref.toNat =
              arenaSkipShrk ar h.arena_len.toNat p0 (h.arena_len.toNat - p0) := by
            unfold arenaNextOff
            simp [show ¬ (cref.toNat + 3 > h.arena_len.toNat) by omega,
              List.getElem?_eq_getElem hcref_lt, List.getElem?_eq_getElem hcref2_lt,
              show ¬ (p0 > h.arena_len.toNat) by omega, hshrk, p0]
          obtain ⟨R_arr, hm_arr⟩ : ∃ R_arr : Mem 64 → Prop,
              (array (t := i32) h.arena ar ⋆ R_arr) m :=
            ⟨_, by framecalc using hm⟩
          refine wp_while_state_pure (ts := [i64]) (α := Nat)
            (proj := fun p => (BitVec.ofNat 64 p, ())) (μ := fun p => h.arena_len.toNat - p)
            (Inv := fun p => p ≤ h.arena_len.toNat ∧
              arenaSkipShrk ar h.arena_len.toNat p (h.arena_len.toNat - p) =
                arenaSkipShrk ar h.arena_len.toNat p0 (h.arena_len.toNat - p0))
            (fun J hLoop => ?_) (fun J p ⟨hple, hskip⟩ hLoop => ?_)
          · c0_hsteps_nogrp
            rw [hp0_bv]
            exact hLoop p0 ⟨hlep, rfl⟩
          · have hplt_lt64 : p < 2 ^ 64 := by omega
            sym =>
              fsteps
              · ftactic =>
                  have hc_p : p % 2 ^ 64 < h.arena_len.toNat := by assumption
                  have hplt := mod64_lt_l hc_p hplt_lt64
                  have hpar : p < ar.length := by omega
                  refine FC.Head.head_wp_load rfl
                    (c0_load_array hm_arr
                      (hi := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hplt_lt64]; exact hpar)
                      rfl (by decide)) ?_
                  c0_hstraight
                  c0_hsplit
                  · have hne : ar[p]'hpar ≠ 0xFFFFFFFF#32 := by
                      simpa [Nat.mod_eq_of_lt hplt_lt64] using hc
                    have hstep : arenaSkipShrk ar h.arena_len.toNat (p + 1)
                        (h.arena_len.toNat - (p + 1)) =
                        arenaSkipShrk ar h.arena_len.toNat p (h.arena_len.toNat - p) := by
                      have hs : h.arena_len.toNat - p =
                          (h.arena_len.toNat - (p + 1)) + 1 := by omega
                      conv => rhs; rw [hs]; unfold arenaSkipShrk
                      simp [hplt, List.getElem?_eq_getElem hpar, hne]
                    c0_hstraight
                    rw [bv64_add_ofNat1]
                    exact hLoop (p + 1) (by omega) ⟨by omega, by rw [hstep, hskip]⟩
                  · have heq_sent : ar[p]'hpar = 0xFFFFFFFF#32 := by
                      simpa [Nat.mod_eq_of_lt hplt_lt64] using hc
                    have hstep : arenaSkipShrk ar h.arena_len.toNat p
                        (h.arena_len.toNat - p) = p + 1 := by
                      have hs : h.arena_len.toNat - p =
                          (h.arena_len.toNat - (p + 1)) + 1 := by omega
                      conv => lhs; rw [hs]; unfold arenaSkipShrk
                      simp [hplt, List.getElem?_eq_getElem hpar, heq_sent]
                    c0_hsteps
                    rw [bv64_add_ofNat1, show p + 1 = arenaNextOff ar h.arena_len.toNat
                      cref.toNat by rw [hnext_eq, ← hskip, hstep]]
                    exact hJshrk () trivial
              · ftactic =>
                  have hge := mod64_le_r hc hplt_lt64
                  have hpe : p = h.arena_len.toNat := by omega
                  have hstep : arenaSkipShrk ar h.arena_len.toNat p
                      (h.arena_len.toNat - p) = h.arena_len.toNat := by
                    simp [hpe, arenaSkipShrk]
                  rw [show p = arenaNextOff ar h.arena_len.toNat cref.toNat by
                    rw [hnext_eq, ← hskip, hstep, hpe]]
                  exact hJshrk () trivial
      · ftactic =>
          have hnoshrk : ar[cref.toNat]'hcref_lt &&& 0x00800000#32 = 0#32 := by
            simpa [hidx0'] using hc
          have hnext_eq : arenaNextOff ar h.arena_len.toNat cref.toNat = p0 := by
            unfold arenaNextOff
            simp [p0, show ¬ (cref.toNat + 3 > h.arena_len.toNat) by omega,
              List.getElem?_eq_getElem hcref_lt, List.getElem?_eq_getElem hcref2_lt,
              show ¬ (p0 > h.arena_len.toNat) by omega, hnoshrk]
          rw [hp0_bv, ← hnext_eq]; exact hJshrk () trivial

/-! ### 3.2 `kissat_export_trail_units` -/

private def trailPrefixBytes (vs : ArrVals) (i : Nat) : List UInt8 :=
  (((vs.trail.take i).map BitVec.toNat).map fun l => [l]).flatMap emitDimacsClauseBytes

private theorem trailPrefixBytes_zero (vs : ArrVals) :
    trailPrefixBytes vs 0 = [] := rfl

private theorem trailPrefixBytes_succ {vs : ArrVals} {i : Nat} (hi : i < vs.trail.length) :
    trailPrefixBytes vs (i + 1) =
      trailPrefixBytes vs i ++
        (emitDimacsLitBytes (vs.trail[i]'hi).toNat ++ [48, 10]) := by
  unfold trailPrefixBytes
  rw [List.take_add_one, List.getElem?_eq_getElem hi]
  simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil,
    List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    emitDimacsClauseBytes, asciiZero, asciiNewline]
  rfl

private theorem trailPrefixBytes_mono_len {vs : ArrVals} {i j : Nat}
    (hij : i ≤ j) (hj : j ≤ vs.trail.length) :
    (trailPrefixBytes vs i).length ≤ (trailPrefixBytes vs j).length := by
  induction j with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0; exact Nat.le_refl _
  | succ j ih =>
    by_cases h : i = j + 1
    · subst h; exact Nat.le_refl _
    · rw [trailPrefixBytes_succ (by omega), List.length_append]
      have := ih (by omega) (by omega)
      omega

theorem kissat_export_trail_units_wp (Γ : Env)
    (hByte : ∀ a m Q X, kissatEmitByteSpec a m Q X →
      Γ "kissat_emit_byte" [i64, i64, i64, i64] [i64] a m Q X)
    (hLit : ∀ a m Q X, kissatEmitDimacsLitSpec a m Q X →
      Γ "kissat_emit_dimacs_lit" [i64, i64, i64, i64] [i64] a m Q X) :
    ∀ args m Q X, kissatExportTrailUnitsSpec args m Q X →
      Func.wp Γ kissat_export_trail_units_body args m Q X := by
  rintro args m Q X ⟨hp, h, vs, out, cnt_ptr, buf, pos0, cnt0, R, rfl, hb, htrl_len,
    hcap, hpos_fit, hcnt_fit, hm, hQ⟩
  have hte_le := hb.trail_end_le; have hcv_le := hb.cur_vars_le
  have hmx := hb.max_vars_lt; unfold Ref.dimacsBound at hmx
  have hte_lt64 : h.trail_end.toNat < 2 ^ 64 := by omega
  sym =>
  fsteps_nogrp
  · ftactic =>
      refine wp_while_state (ts := [i64, i64]) (α := Nat)
        (proj := fun i =>
          (BitVec.ofNat 64 (pos0 + (trailPrefixBytes vs i).length), BitVec.ofNat 64 i, ()))
        (μ := fun i => h.trail_end.toNat - i)
        (Inv := fun i m1 => i ≤ h.trail_end.toNat ∧
          (array (t := i32) h.trail vs.trail ⋆
            bytes out (writeSlice buf pos0 (trailPrefixBytes vs i)) ⋆
            cell64 cnt_ptr (BitVec.ofNat 64 cnt0) ⋆
            (Eq (h.At hp) ⋆ R)) m1)
        (fun J hLoop => ?_) (fun J i m1 ⟨hile, hm1⟩ hLoop => ?_)
      · c0_hsteps_nogrp
        have h0 := hLoop 0 m ⟨Nat.zero_le _, by
          rw [trailPrefixBytes_zero, writeSlice_nil]; framecalc using hm⟩
        simpa [trailPrefixBytes_zero] using h0
      · clear hm
        have hilt64 : i < 2 ^ 64 := by omega
        have himul : (BitVec.ofNat 64 i * 4#64).toNat / 4 = i := bv64_mul4_div4 i (by omega)
        sym =>
        fsteps_nogrp
        · ftactic =>
            have hilt := mod64_lt_l hc hilt64
            have hi_trl : i < vs.trail.length := by omega
            have hpre_succ := trailPrefixBytes_succ hi_trl
            have hlen_succ_le : (trailPrefixBytes vs (i + 1)).length ≤
                ((exportTrailUnitClauses h vs).flatMap emitDimacsClauseBytes).length :=
              trailPrefixBytes_mono_len (by omega) (by omega)
            rw [hpre_succ, List.length_append, List.length_append, List.length_cons,
              List.length_cons, List.length_nil] at hlen_succ_le
            have hm1' : (bytes out (writeSlice buf pos0 (trailPrefixBytes vs i)) ⋆
                (array (t := i32) h.trail vs.trail ⋆ cell64 cnt_ptr (BitVec.ofNat 64 cnt0) ⋆
                  (Eq (h.At hp) ⋆ R))) m1 := by framecalc using hm1
            simp only [himul]
            have hlit_bv := bv32_setWidth64_toNat (vs.trail[i]'hi_trl)
            refine wp_call_of_spec _ _ (call_emit_lit_at hLit hcap
              (by dsimp only [Arg.val]; rw [hlit_bv]; omega) hm1' fun m2 hm2 => ?_)
            dsimp only [Arg.val] at hm2 ⊢
            refine wp_call_of_spec _ _ (call_emit_byte_at hByte hcap
              (by simp only [List.length_append, hlit_bv]; omega) hm2 fun m3 hm3 => ?_)
            dsimp only [Arg.val] at hm3 ⊢
            refine wp_call_of_spec _ _ (call_emit_byte_at hByte hcap
              (by simp only [List.length_append, List.length_singleton, hlit_bv]; omega) hm3
              fun m4 hm4 => ?_)
            c0_hsteps_nogrp
            dsimp only [Arg.val] at hm4 ⊢
            have hpre_eq : trailPrefixBytes vs i ++
                emitDimacsLitBytes ((vs.trail[i]'hi_trl).setWidth 64).toNat ++
                [UInt8.ofNat (BitVec.toNat (48 : BitVec 64))] ++
                [UInt8.ofNat (BitVec.toNat (10 : BitVec 64))] =
                trailPrefixBytes vs (i + 1) := by
              rw [hlit_bv, hpre_succ, List.append_assoc, List.append_assoc]; rfl
            rw [hpre_eq] at hm4 ⊢
            rw [bv64_add_ofNat1]
            exact hLoop (i + 1) m4 (by omega) ⟨by omega, by framecalc using hm4⟩
        · ftactic =>
            have hge := mod64_le_r hc hilt64
            have hieq : i = h.trail_end.toNat := by omega
            subst hieq
            have hfull : (exportTrailUnitClauses h vs).flatMap emitDimacsClauseBytes =
                trailPrefixBytes vs h.trail_end.toNat := rfl
            apply hQ; rw [hfull]; framecalc

/-! ### 3.3 `kissat_export_bin_clauses` -/

private def binPrefixClauses (vs : ArrVals) (n : Nat) : List (List Nat) :=
  (List.range n).flatMap fun l0 =>
    exportBinSliceClauses vs.watch_stk l0 (watchOff vs.watch_vec l0) (watchSize vs.watch_vec l0)

private theorem binPrefixClauses_zero (vs : ArrVals) :
    binPrefixClauses vs 0 = [] := rfl

private theorem binPrefixClauses_succ (vs : ArrVals) (n : Nat) :
    binPrefixClauses vs (n + 1) =
      binPrefixClauses vs n ++
        exportBinSliceClauses vs.watch_stk n (watchOff vs.watch_vec n)
          (watchSize vs.watch_vec n) := by
  unfold binPrefixClauses
  rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]

private theorem binPrefixClauses_mono_len (vs : ArrVals) {i j : Nat} (hij : i ≤ j) :
    (binPrefixClauses vs i).length ≤ (binPrefixClauses vs j).length ∧
    ((binPrefixClauses vs i).flatMap emitDimacsClauseBytes).length ≤
      ((binPrefixClauses vs j).flatMap emitDimacsClauseBytes).length := by
  induction j with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | succ j ih =>
    by_cases h : i = j + 1
    · subst h; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    · have hih := ih (by omega)
      rw [binPrefixClauses_succ, List.length_append, List.flatMap_append, List.length_append]
      exact ⟨by omega, by omega⟩

theorem kissat_export_bin_clauses_wp (Γ : Env)
    (hByte : ∀ a m Q X, kissatEmitByteSpec a m Q X →
      Γ "kissat_emit_byte" [i64, i64, i64, i64] [i64] a m Q X)
    (hLit : ∀ a m Q X, kissatEmitDimacsLitSpec a m Q X →
      Γ "kissat_emit_dimacs_lit" [i64, i64, i64, i64] [i64] a m Q X) :
    ∀ args m Q X, kissatExportBinClausesSpec args m Q X →
      Func.wp Γ kissat_export_bin_clauses_body args m Q X := by
  rintro args m Q X ⟨hp, F_cur, h, vs, out, cnt_ptr, buf, pos0, cnt0, R, rfl, hb,
    hwvec_len, hwstk_len, hwat, hcap, hpos_fit, hcnt_fit, hm, hQ⟩
  have hwlen_le := hb.wlen_le; have hcv_le := hb.cur_vars_le
  have hmx := hb.max_vars_lt; have hwc := hb.wcap_lt; unfold Ref.dimacsBound at hmx hwc
  have h2cv_lt64 : 2 * h.cur_vars.toNat < 2 ^ 64 := by omega
  have hlay := modeWatchesInv_layout hwat
  sym =>
  fsteps_nogrp
  · ftactic =>
      refine wp_while_state (ts := [i64, i64, i64]) (α := Nat)
        (proj := fun l0 =>
          let preCls := binPrefixClauses vs l0
          (BitVec.ofNat 64 (pos0 + (preCls.flatMap emitDimacsClauseBytes).length),
            BitVec.ofNat 64 (cnt0 + preCls.length), BitVec.ofNat 64 l0, ()))
        (μ := fun l0 => 2 * h.cur_vars.toNat - l0)
        (Inv := fun l0 m1 => l0 ≤ 2 * h.cur_vars.toNat ∧
          (array (t := i32) h.watch_vec vs.watch_vec ⋆
            array (t := i32) h.watch_stk vs.watch_stk ⋆
            bytes out
              (writeSlice buf pos0 ((binPrefixClauses vs l0).flatMap emitDimacsClauseBytes)) ⋆
            cell64 cnt_ptr (BitVec.ofNat 64 cnt0) ⋆ (Eq (h.At hp) ⋆ R)) m1)
        (fun J hLoop => ?_) (fun J l0 m1 ⟨hl0_le, hm1⟩ hLoop => ?_)
      · c0_hsteps_nogrp
        have h0 := hLoop 0 m ⟨Nat.zero_le _, by
          rw [binPrefixClauses_zero, List.flatMap_nil, writeSlice_nil]; framecalc using hm⟩
        simpa [binPrefixClauses_zero] using h0
      · clear hm
        have hl0_lt64 : l0 < 2 ^ 64 := by omega
        have hcv2_lt64 : h.cur_vars.toNat * BitVec.toNat (2 : BitVec 64) < 2 ^ 64 := by
          change h.cur_vars.toNat * 2 < 2 ^ 64; omega
        sym =>
        fsteps_nogrp
        · ftactic =>
            have hl0_lt : l0 < 2 * h.cur_vars.toNat := by
              have hc' := mod64_lt_elim hc hl0_lt64 hcv2_lt64
              change l0 < h.cur_vars.toNat * 2 at hc'; omega
            have h2l0_lt : 2 * l0 < vs.watch_vec.length := by omega
            have h2l1_lt : 2 * l0 + 1 < vs.watch_vec.length := by omega
            have h2l0 : (BitVec.ofNat 64 l0 * 2#64).toNat = 2 * l0 := by
              simp [BitVec.toNat_mul, Nat.mod_eq_of_lt hl0_lt64,
                Nat.mod_eq_of_lt (by omega : l0 * 2 < 2 ^ 64)]; omega
            have hidx0_bv : (BitVec.ofNat 64 l0 * 2#64 * 4#64).toNat / 4 = 2 * l0 := by
              simp [BitVec.toNat_mul, h2l0, Nat.mod_eq_of_lt (by omega : 2 * l0 * 4 < 2 ^ 64)]
            have hidx1_bv : ((BitVec.ofNat 64 l0 * 2#64 + 1#64) * 4#64).toNat / 4 = 2 * l0 + 1 := by
              simp [BitVec.toNat_mul, BitVec.toNat_add, h2l0,
                Nat.mod_eq_of_lt (by omega : 2 * l0 + 1 < 2 ^ 64),
                Nat.mod_eq_of_lt (by omega : (2 * l0 + 1) * 4 < 2 ^ 64)]
            sym =>
            fsteps_nogrp
            ftactic =>
              have hwb := hlay.bounds l0 hl0_lt
              have hslice0 := modeWatchesInv_slice hwat hl0_lt
              let off0 := watchOff vs.watch_vec l0; let sz0 := watchSize vs.watch_vec l0
              let end0 := off0 + sz0; let pre0 := binPrefixClauses vs l0
              let fullSlice := exportBinSliceClauses vs.watch_stk l0 off0 sz0
              have hoff_nat : (vs.watch_vec[2 * l0]'h2l0_lt).toNat = off0 := by
                simp [off0, watchOff, List.getElem?_eq_getElem h2l0_lt]
              have hsz_nat : (vs.watch_vec[2 * l0 + 1]'h2l1_lt).toNat = sz0 := by
                simp [sz0, watchSize, List.getElem?_eq_getElem h2l1_lt]
              have hsucc_bound := binPrefixClauses_mono_len vs
                (i := l0 + 1) (j := 2 * h.cur_vars.toNat) (by omega)
              rw [binPrefixClauses_succ] at hsucc_bound
              have htot_cnt : cnt0 + pre0.length + fullSlice.length < 2 ^ 64 := by
                have h1 := hsucc_bound.1; rw [List.length_append] at h1
                change pre0.length + fullSlice.length ≤ (exportBinClauses h vs).length at h1
                omega
              have htot_pos : pos0 + (pre0.flatMap emitDimacsClauseBytes).length +
                  (fullSlice.flatMap emitDimacsClauseBytes).length < 2 ^ 64 := by
                have h2 := hsucc_bound.2; rw [List.flatMap_append, List.length_append] at h2
                change (pre0.flatMap emitDimacsClauseBytes).length + (fullSlice.flatMap
                  emitDimacsClauseBytes).length ≤ ((exportBinClauses h vs).flatMap
                  emitDimacsClauseBytes).length at h2; omega
              have hend_lt64 : end0 < 2 ^ 64 := by omega
              have hsz_bv : (vs.watch_vec[2 * l0 + 1]'h2l1_lt).setWidth 64 =
                  BitVec.ofNat 64 sz0 := by
                apply BitVec.eq_of_toNat_eq
                simp [hsz_nat, Nat.mod_eq_of_lt (by omega : sz0 < 2 ^ 64)]
              have hoff_bv : (vs.watch_vec[2 * l0]'h2l0_lt).setWidth 64 =
                  BitVec.ofNat 64 off0 := by
                apply BitVec.eq_of_toNat_eq
                simp [hoff_nat, Nat.mod_eq_of_lt (by omega : off0 < 2 ^ 64)]
              simp only [hidx0_bv, hidx1_bv, hoff_bv, hsz_bv, bv_add_ofNat]
              refine wp_while_state (ts := [i64, i64, i64]) (α := Nat × Nat × List (List Nat))
                (proj := fun (p, _, doneCls) =>
                  (BitVec.ofNat 64
                      (pos0 + ((pre0 ++ doneCls).flatMap emitDimacsClauseBytes).length),
                    BitVec.ofNat 64 (cnt0 + (pre0 ++ doneCls).length), BitVec.ofNat 64 p, ()))
                (μ := fun (p, _, _) => end0 - p)
                (Inv := fun (p, rem, doneCls) mi => p + rem = end0 ∧
                  ModeWatchSliceOk F_cur h vs l0 p rem ∧
                  doneCls ++ exportBinSliceClauses vs.watch_stk l0 p rem = fullSlice ∧
                  (array (t := i32) h.watch_stk vs.watch_stk ⋆
                    (array (t := i32) h.watch_vec vs.watch_vec ⋆
                    bytes out
                      (writeSlice buf pos0 ((pre0 ++ doneCls).flatMap emitDimacsClauseBytes)) ⋆
                    cell64 cnt_ptr (BitVec.ofNat 64 cnt0) ⋆
                    (Eq (h.At hp) ⋆ R))) mi)
                (fun Ji hIn => ?_) (fun Ji ⟨p, rem, doneCls⟩ mi ⟨hpr, hsl, hsplit, hmi⟩ hIn => ?_)
              · c0_hsteps_nogrp
                have h0 := hIn (off0, sz0, []) m1 ⟨rfl, hslice0, rfl, by
                  dsimp only [pre0]; framecalc using hm1⟩
                simpa [pre0] using h0
              · clear hm1
                have hp_lt64 : p < 2 ^ 64 := by omega
                dsimp only
                c0_hstraight; refine wp_jnz_of ?_ ?_
                · intro hc
                  simp only [Arg.val, BitVec.ult_iff_toNat_lt, BitVec.toNat_ofNat] at hc
                  have hp_lt : p < end0 := mod64_lt_elim hc hp_lt64 hend_lt64
                  have hrem_pos : 0 < rem := by omega
                  have hp_wstk : p < vs.watch_stk.length := by omega
                  obtain ⟨w0, hw0_get, hbin_st, hlg_st⟩ := modeWatchSlice_step hsl hrem_pos
                  have hw0_at : vs.watch_stk[p]'hp_wstk = w0 := by
                    have hg := hw0_get
                    rwa [List.getElem?_eq_getElem hp_wstk, Option.some.injEq] at hg
                  have hp_bv : (BitVec.ofNat 64 p).toNat = p := Nat.mod_eq_of_lt hp_lt64
                  have hp_bv4 : (BitVec.ofNat 64 p * 4#64).toNat / 4 = p := by
                    simp [BitVec.toNat_mul, hp_bv]
                    omega
                  have hp_mod4 : p * 4 % 2 ^ 64 / 4 = p := by omega
                  have hw0_at' :
                      vs.watch_stk[(BitVec.ofNat 64 p * 4#64).toNat / 4]'(by omega) = w0 := by
                    simpa only [hp_bv4] using hw0_at
                  sym =>
                    fsteps
                    · ftactic =>
                        have hflag_ne : (w0 &&& 0x80000000#32) ≠ 0#32 := by
                          simpa [hp_mod4, hw0_at] using
                            (by assumption :
                              ¬ vs.watch_stk[p % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4] &&&
                                2147483648 = 0)
                        obtain ⟨hl1_lt, _, hrest_sl⟩ := hbin_st hflag_ne
                        have hrem_eq : rem = (rem - 1) + 1 := by omega
                        let l1 := (w0 &&& 0x7FFFFFFF#32).toNat
                        have hl0_lt_l1 : l0 < l1 := by
                          simpa [Nat.mod_eq_of_lt hl0_lt64, hp_mod4, hw0_at,
                            nat_land_mod64 w0, l1] using hc
                        have hslice_eq : exportBinSliceClauses vs.watch_stk l0 p rem =
                            [l0, l1] ::
                              exportBinSliceClauses vs.watch_stk l0 (p + 1) (rem - 1) := by
                          conv => lhs; rw [hrem_eq]; unfold exportBinSliceClauses
                          rw [hw0_get, Option.getD_some, ite_eq_left hflag_ne,
                            ite_eq_left hl0_lt_l1]
                        rw [hslice_eq] at hsplit
                        have hdone_len : ((pre0 ++ doneCls).flatMap emitDimacsClauseBytes).length +
                            (emitDimacsLitBytes l0).length + (emitDimacsLitBytes l1).length + 2 ≤
                            (pre0.flatMap emitDimacsClauseBytes).length +
                              (fullSlice.flatMap emitDimacsClauseBytes).length := by
                          rw [← hsplit]; simp only [List.flatMap_append, List.flatMap_cons,
                            List.length_append, emitDimacsClauseBytes, List.flatMap_nil,
                            List.append_nil, List.length_cons, List.length_nil]; omega
                        have hcnt_step : cnt0 + (pre0 ++ doneCls).length + 1 < 2 ^ 64 := by
                          have hl : doneCls.length + 1 ≤ fullSlice.length := by rw [← hsplit]; simp
                          simp only [List.length_append]; omega
                        have hmi' : (bytes out (writeSlice buf pos0
                            ((pre0 ++ doneCls).flatMap emitDimacsClauseBytes)) ⋆
                            (array (t := i32) h.watch_stk vs.watch_stk ⋆
                              array (t := i32) h.watch_vec vs.watch_vec ⋆
                              cell64 cnt_ptr (BitVec.ofNat 64 cnt0) ⋆
                              (Eq (h.At hp) ⋆ R))) mi := by
                          framecalc using hmi
                        have hl0_arg : (BitVec.ofNat 64 l0).toNat = l0 := Nat.mod_eq_of_lt hl0_lt64
                        have hl1_arg :
                            ((w0 &&& (2147483647 : BitVec 32)).setWidth 64).toNat = l1 := by
                          rw [bv32_setWidth64_toNat]; rfl
                        refine wp_call_of_spec _ _ (call_emit_lit_at hLit hcap
                          (by dsimp only [Arg.val]; rw [hl0_arg]; omega) hmi' fun m2 hm2 => ?_)
                        dsimp only [Arg.val] at hm2 ⊢
                        refine wp_call_of_spec _ _ (call_emit_lit_at hLit hcap (by
                          dsimp only [Arg.val]
                          simp only [List.length_append, hl0_arg, hw0_at', hl1_arg]; omega)
                          hm2 fun m3 hm3 => ?_)
                        dsimp only [Arg.val] at hm3 ⊢
                        refine wp_call_of_spec _ _ (call_emit_byte_at hByte hcap (by
                          simp only [List.length_append, hl0_arg, hw0_at', hl1_arg]; omega)
                          hm3 fun m4 hm4 => ?_)
                        dsimp only [Arg.val] at hm4 ⊢
                        refine wp_call_of_spec _ _ (call_emit_byte_at hByte hcap
                          (by simp only [List.length_append, List.length_singleton, hl0_arg,
                            hw0_at', hl1_arg]; omega) hm4 fun m5 hm5 => ?_)
                        c0_hsteps_nogrp
                        dsimp only [Arg.val] at hm5 ⊢
                        let newCl := [l0, l1]
                        have hbytes_eq : (pre0 ++ doneCls).flatMap emitDimacsClauseBytes ++
                            emitDimacsLitBytes (BitVec.ofNat 64 l0).toNat ++
                            emitDimacsLitBytes
                              ((vs.watch_stk[(BitVec.ofNat 64 p * 4#64).toNat / 4]'(by omega) &&&
                              (2147483647 : BitVec 32)).setWidth 64).toNat ++
                            [UInt8.ofNat (BitVec.toNat (48 : BitVec 64))] ++
                            [UInt8.ofNat (BitVec.toNat (10 : BitVec 64))] =
                            (pre0 ++ (doneCls ++ [newCl])).flatMap emitDimacsClauseBytes := by
                          simp only [hl0_arg, hw0_at', hl1_arg]
                          simp [newCl, List.append_assoc, List.flatMap_append,
                            emitDimacsClauseBytes]
                        rw [hbytes_eq] at hm5 ⊢
                        rw [bv64_add_ofNat1, bv64_add_ofNat1]
                        have hcnt_eq : cnt0 + (pre0 ++ doneCls).length + 1 =
                            cnt0 + (pre0 ++ (doneCls ++ [newCl])).length := by
                          simp [List.length_append, Nat.add_assoc]
                        rw [hcnt_eq]
                        exact hIn (p + 1, rem - 1, doneCls ++ [newCl]) m5 (by dsimp only; omega)
                          ⟨by omega, hrest_sl, by simpa [newCl, List.append_assoc] using hsplit,
                            by framecalc using hm5⟩
                    · ftactic =>
                        have hflag_ne : (w0 &&& 0x80000000#32) ≠ 0#32 := by
                          simpa [hp_mod4, hw0_at] using
                            (by assumption :
                              ¬ vs.watch_stk[p % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4] &&&
                                2147483648 = 0)
                        obtain ⟨_, _, hrest_sl⟩ := hbin_st hflag_ne
                        have hrem_eq : rem = (rem - 1) + 1 := by omega
                        have hnot_lt : ¬ (l0 < (w0 &&& 0x7FFFFFFF#32).toNat) := by
                          simpa [Nat.mod_eq_of_lt hl0_lt64, hp_mod4, hw0_at,
                            nat_land_mod64 w0] using hc
                        have hslice_eq : exportBinSliceClauses vs.watch_stk l0 p rem =
                            exportBinSliceClauses vs.watch_stk l0 (p + 1) (rem - 1) := by
                          conv => lhs; rw [hrem_eq]; unfold exportBinSliceClauses
                          rw [hw0_get, Option.getD_some, ite_eq_left hflag_ne, ite_eq_right hnot_lt]
                        rw [hslice_eq] at hsplit; rw [bv64_add_ofNat1]
                        exact hIn (p + 1, rem - 1, doneCls) mi (by dsimp only; omega)
                          ⟨by omega, hrest_sl, hsplit, hmi⟩
                    · ftactic =>
                        have hflag_z : (w0 &&& 0x80000000#32) = 0#32 := by
                          simpa [hp_mod4, hw0_at] using hc
                        obtain ⟨hge2, hrest_sl⟩ := hlg_st hflag_z
                        have hrem_eq : rem = (rem - 2) + 2 := by omega
                        have hslice_eq : exportBinSliceClauses vs.watch_stk l0 p rem =
                            exportBinSliceClauses vs.watch_stk l0 (p + 2) (rem - 2) := by
                          conv => lhs; rw [hrem_eq]; unfold exportBinSliceClauses
                          rw [hw0_get, Option.getD_some, ite_eq_right (fun h => absurd hflag_z h)]
                        rw [hslice_eq] at hsplit
                        rw [show (2 : BitVec 64) = BitVec.ofNat 64 2 from rfl, bv_add_ofNat]
                        exact hIn (p + 2, rem - 2, doneCls) mi (by dsimp only; omega)
                          ⟨by omega, hrest_sl, hsplit, hmi⟩
                · intro hc
                  simp only [Arg.val] at hc
                  have hge : end0 ≤ p := Nat.le_of_not_lt fun hlt => by
                    apply Bool.eq_false_iff.mp hc
                    rw [BitVec.ult_iff_toNat_lt, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                      Nat.mod_eq_of_lt hp_lt64, Nat.mod_eq_of_lt hend_lt64]
                    exact hlt
                  have hrem0 : rem = 0 := by omega
                  subst hrem0
                  simp only [exportBinSliceClauses, List.append_nil] at hsplit
                  have hnext_pre : pre0 ++ doneCls = binPrefixClauses vs (l0 + 1) := by
                    rw [hsplit, binPrefixClauses_succ]
                  c0_hsteps_nogrp
                  rw [bv64_add_ofNat1]
                  rw [hnext_pre] at hmi
                  have hres := hLoop (l0 + 1) mi (by omega) ⟨by omega, by framecalc using hmi⟩
                  dsimp only at hres
                  rwa [← hnext_pre] at hres
        · ftactic =>
            have hge : 2 * h.cur_vars.toNat ≤ l0 := by
              have hc' := mod64_le_elim hc hcv2_lt64 hl0_lt64
              change h.cur_vars.toNat * 2 ≤ l0 at hc'; omega
            have hl0_eq : l0 = 2 * h.cur_vars.toNat := by omega
            subst hl0_eq
            have hfull : exportBinClauses h vs =
                binPrefixClauses vs (2 * h.cur_vars.toNat) := rfl
            apply hQ; rw [hfull]; framecalc

/-! ### 3.4 `kissat_export_arena_clauses` -/

private def arenaScanClauses (h : FullHdr) (vs : ArrVals) (pos fuel : Nat) : List (List Nat) :=
  ((arenaScanRefs vs.arena h.arena_len.toNat pos fuel).filter
    (fullArenaClauseIrredLiveCore vs.arena)).map (arenaClauseLits vs.arena)

private def arenaLitPrefixBytes (vs : ArrVals) (cref i : Nat) : List UInt8 :=
  (((vs.arena.drop (cref + 3)).take i).map BitVec.toNat).flatMap emitDimacsLitBytes

private theorem arenaLitPrefixBytes_zero (vs : ArrVals) (cref : Nat) :
    arenaLitPrefixBytes vs cref 0 = [] := rfl

private theorem arenaLitPrefixBytes_succ {vs : ArrVals} {cref i : Nat}
    (hi : cref + 3 + i < vs.arena.length) :
    arenaLitPrefixBytes vs cref (i + 1) =
      arenaLitPrefixBytes vs cref i ++ emitDimacsLitBytes (vs.arena[cref + 3 + i]'hi).toNat := by
  unfold arenaLitPrefixBytes
  have hlt : i < (vs.arena.drop (cref + 3)).length := by rw [List.length_drop]; omega
  rw [List.take_add_one, List.getElem?_eq_getElem hlt]
  simp [List.getElem_drop]

private theorem arenaLitPrefixBytes_mono_len {vs : ArrVals} {cref i j : Nat}
    (hij : i ≤ j) (hj : cref + 3 + j ≤ vs.arena.length) :
    (arenaLitPrefixBytes vs cref i).length ≤ (arenaLitPrefixBytes vs cref j).length := by
  induction j with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0; exact Nat.le_refl _
  | succ j ih =>
    by_cases h : i = j + 1
    · subst h; exact Nat.le_refl _
    · rw [arenaLitPrefixBytes_succ (by omega), List.length_append]
      have := ih (by omega) (by omega)
      omega

theorem kissat_export_arena_clauses_wp (Γ : Env)
    (hByte : ∀ a m Q X, kissatEmitByteSpec a m Q X →
      Γ "kissat_emit_byte" [i64, i64, i64, i64] [i64] a m Q X)
    (hLit : ∀ a m Q X, kissatEmitDimacsLitSpec a m Q X →
      Γ "kissat_emit_dimacs_lit" [i64, i64, i64, i64] [i64] a m Q X)
    (hArenaNext : ∀ a m Q X, kissatExportArenaNextSpec a m Q X →
      Γ "kissat_export_arena_next" [i64, i64] [i64] a m Q X) :
    ∀ args m Q X, kissatExportArenaClausesSpec args m Q X →
      Func.wp Γ kissat_export_arena_clauses_body args m Q X := by
  rintro args m Q X ⟨hp, F_cur, h, vs, out, cnt_ptr, buf, pos0, cnt0, R, rfl, hb,
    har_len, ha, hcap, hpos_fit, hcnt_fit, hm, hQ⟩
  have hale := hb.arena_len_le
  have hcap_ar := hb.arena_cap_lt; unfold Ref.dimacsBound at hcap_ar
  have hal_lt64 : h.arena_len.toNat < 2 ^ 64 := by omega
  sym =>
  fsteps_nogrp
  · ftactic =>
      refine wp_while_state (ts := [i64, i64, i64]) (α := Nat × List (List Nat))
        (proj := fun (cref, doneCls) =>
          (BitVec.ofNat 64 (pos0 + (doneCls.flatMap emitDimacsClauseBytes).length),
            BitVec.ofNat 64 (cnt0 + doneCls.length), BitVec.ofNat 64 cref, ()))
        (μ := fun (cref, _) => h.arena_len.toNat - cref)
        (Inv := fun (cref, doneCls) m1 =>
          cref ≤ h.arena_len.toNat ∧
          (∀ r ∈ arenaScanRefs vs.arena h.arena_len.toNat cref (h.arena_len.toNat - cref),
            r ∈ arenaClauseRefs vs.arena h.arena_len.toNat) ∧
          doneCls ++ arenaScanClauses h vs cref (h.arena_len.toNat - cref) =
            exportArenaClauses h vs ∧
          (array (t := i32) h.arena vs.arena ⋆
            bytes out (writeSlice buf pos0 (doneCls.flatMap emitDimacsClauseBytes)) ⋆
            cell64 cnt_ptr (BitVec.ofNat 64 cnt0) ⋆
            (Eq (h.At hp) ⋆ R)) m1)
        (fun J hLoop => ?_)
        (fun J ⟨cref, doneCls⟩ m1 ⟨hcref_le, hsub, hsplit, hm1⟩ hLoop => ?_)
      · c0_hsteps_nogrp
        have h0 := hLoop (0, []) m ⟨Nat.zero_le _, fun _ hr => hr,
          by simp [arenaScanClauses, exportArenaClauses, arenaClauseRefs],
          by rw [List.flatMap_nil, writeSlice_nil]; framecalc using hm⟩
        simpa using h0
      · clear hm
        have hcref_lt64 : cref < 2 ^ 64 := by omega
        have hcref3_lt64 : cref + 3 < 2 ^ 64 := by omega
        dsimp only
        sym =>
        fsteps_nogrp
        · ftactic =>
            have hle3 : cref + 3 ≤ h.arena_len.toNat := mod64_le_l
              (by simpa [show BitVec.toNat (3 : BitVec 64) = 3 from rfl] using hc)
              hcref3_lt64
            have hcref_lt : cref < vs.arena.length := by omega
            have hcref2_lt : cref + 2 < vs.arena.length := by omega
            have hcmul : (BitVec.ofNat 64 cref * 4#64).toNat / 4 = cref :=
              bv64_mul4_div4 cref (by omega)
            have hc2mul : ((BitVec.ofNat 64 cref + 2#64) * 4#64).toNat / 4 = cref + 2 :=
              bv64_add_mul4_div4 cref 2 (by omega)
            sym =>
            fsteps_nogrp
            ftactic =>
              have hf_eq : h.arena_len.toNat - cref = (h.arena_len.toNat - cref - 1) + 1 := by omega
              have hnxt_bd := Proofs.Dense.arenaNextOff_bounds (ar := vs.arena)
                (alen := h.arena_len.toNat) (cref := cref) hle3
              let nxt := arenaNextOff vs.arena h.arena_len.toNat cref
              have hrefs_step :
                  arenaScanRefs vs.arena h.arena_len.toNat cref (h.arena_len.toNat - cref) =
                  cref :: arenaScanRefs vs.arena h.arena_len.toNat nxt
                    (h.arena_len.toNat - nxt) := by
                conv => lhs; rw [hf_eq]; unfold arenaScanRefs
                rw [ite_eq_left hle3]; congr 1
                exact arenaScanRefs_fuel_ge (ar := vs.arena) (alen := h.arena_len.toNat)
                  (f1 := h.arena_len.toNat - cref - 1) (f2 := h.arena_len.toNat - nxt)
                  (pos := nxt) (by omega) (by omega)
              have hcref_mem : cref ∈ arenaClauseRefs vs.arena h.arena_len.toNat :=
                hsub cref (by rw [hrefs_step]; simp)
              have hsub_nxt : ∀ r ∈ arenaScanRefs vs.arena h.arena_len.toNat nxt
                  (h.arena_len.toNat - nxt), r ∈ arenaClauseRefs vs.arena h.arena_len.toNat :=
                fun r hr => hsub r (by rw [hrefs_step]; simp [hr])
              have hwf := ha.refs_wf cref hcref_mem
              let sz := arenaClauseSize vs.arena cref
              have hhdr_at : vs.arena[cref]'hcref_lt = arenaHdr vs.arena cref := by
                simp only [arenaHdr, List.getElem?_eq_getElem hcref_lt, Option.getD_some]
              have hsz_nat : (vs.arena[cref + 2]'hcref2_lt).toNat = sz := by
                simp only [sz, arenaClauseSize, List.getElem?_eq_getElem hcref2_lt,
                  Option.getD_some]
              have hsz_bv : (vs.arena[cref + 2]'hcref2_lt).setWidth 64 = BitVec.ofNat 64 sz :=
                BitVec.eq_of_toNat_eq (by
                  simp [hsz_nat, Nat.mod_eq_of_lt (by omega : sz < 2 ^ 64)])
              simp only [hcmul, hc2mul, hhdr_at]
              refine wp_join_state (ts := [i64, i64]) (α := List (List Nat))
                (proj := fun doneCls' =>
                  (BitVec.ofNat 64 (pos0 + (doneCls'.flatMap emitDimacsClauseBytes).length),
                    BitVec.ofNat 64 (cnt0 + doneCls'.length), ()))
                (Inv := fun doneCls' m2 =>
                  doneCls' ++ arenaScanClauses h vs nxt (h.arena_len.toNat - nxt) =
                    exportArenaClauses h vs ∧
                  (array (t := i32) h.arena vs.arena ⋆
                    bytes out (writeSlice buf pos0 (doneCls'.flatMap emitDimacsClauseBytes)) ⋆
                    cell64 cnt_ptr (BitVec.ofNat 64 cnt0) ⋆
                    (Eq (h.At hp) ⋆ R)) m2)
                (fun _ doneCls' m2 ⟨hsplit', hm2⟩ => ?_)
                (fun Jif hJif => ?_)
              · refine wp_call_of_spec _ _ (hArenaNext _ _ _ _
                  ⟨hp, h, vs.arena, BitVec.ofNat 64 cref,
                    bytes out (writeSlice buf pos0 (doneCls'.flatMap emitDimacsClauseBytes)) ⋆
                      cell64 cnt_ptr (BitVec.ofNat 64 cnt0) ⋆ R,
                    rfl, hb, har_len,
                    by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcref_lt64]; exact hcref_le,
                    by framecalc using hm2, ?_⟩)
                c0_hsteps_nogrp
                rw [show arenaNextOff vs.arena h.arena_len.toNat
                    (BitVec.ofNat 64 cref).toNat = nxt by
                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcref_lt64]]
                exact hLoop (nxt, doneCls') m2 (by dsimp only; omega)
                  ⟨hnxt_bd.2, hsub_nxt, hsplit', hm2⟩
              · c0_hstraight; refine wp_jnz_of ?_ ?_
                · intro hc
                  simp only [Arg.val, beq_iff_eq] at hc
                  have hlive : fullArenaClauseIrredLiveCore vs.arena cref = true := by
                    simpa [fullArenaClauseIrredLiveCore] using hc
                  have hscan_step : arenaScanClauses h vs cref (h.arena_len.toNat - cref) =
                      arenaClauseLits vs.arena cref ::
                        arenaScanClauses h vs nxt (h.arena_len.toNat - nxt) := by
                    unfold arenaScanClauses
                    rw [hrefs_step, List.filter_cons, ite_eq_left hlive, List.map_cons]
                  rw [hscan_step] at hsplit
                  have hsz_bd : cref + 3 + sz ≤ vs.arena.length := by omega
                  have hlit_full : arenaLitPrefixBytes vs cref sz =
                      (arenaClauseLits vs.arena cref).flatMap emitDimacsLitBytes := rfl
                  have hcl_fit : pos0 + (doneCls.flatMap emitDimacsClauseBytes).length +
                      (arenaLitPrefixBytes vs cref sz).length + 2 < 2 ^ 64 := by
                    have hle_b : (doneCls.flatMap emitDimacsClauseBytes).length +
                        (arenaLitPrefixBytes vs cref sz).length + 2 ≤
                        ((exportArenaClauses h vs).flatMap emitDimacsClauseBytes).length := by
                      rw [← hsplit]; simp only [List.flatMap_append, List.flatMap_cons,
                        List.length_append, emitDimacsClauseBytes,
                        List.length_cons, List.length_nil, hlit_full]; omega
                    omega
                  have hcnt_step : cnt0 + doneCls.length + 1 < 2 ^ 64 := by
                    have hl : doneCls.length + 1 ≤ (exportArenaClauses h vs).length := by
                      rw [← hsplit]; simp
                    omega
                  have hsz_lt64 : sz < 2 ^ 64 := by omega
                  c0_hstraight
                  rw [hsz_bv]
                  refine wp_while_state (ts := [i64, i64]) (α := Nat)
                    (proj := fun i =>
                      (BitVec.ofNat 64 (pos0 + (doneCls.flatMap emitDimacsClauseBytes ++
                          arenaLitPrefixBytes vs cref i).length),
                        BitVec.ofNat 64 i, ()))
                    (μ := fun i => sz - i)
                    (Inv := fun i mi => i ≤ sz ∧
                      (array (t := i32) h.arena vs.arena ⋆
                        bytes out (writeSlice buf pos0 (doneCls.flatMap emitDimacsClauseBytes ++
                          arenaLitPrefixBytes vs cref i)) ⋆
                        cell64 cnt_ptr (BitVec.ofNat 64 cnt0) ⋆
                        (Eq (h.At hp) ⋆ R)) mi)
                    (fun Ji hIn => ?_) (fun Ji i mi ⟨hile, hmi⟩ hIn => ?_)
                  · c0_hsteps_nogrp
                    have h0 := hIn 0 m1 ⟨Nat.zero_le _, by
                      rw [arenaLitPrefixBytes_zero, List.append_nil]; framecalc using hm1⟩
                    simpa [arenaLitPrefixBytes_zero] using h0
                  · clear hm1
                    have hilt64 : i < 2 ^ 64 := by omega
                    dsimp only
                    sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hilt : i < sz := by
                          have hc' := mod64_lt_l hc hilt64
                          rwa [Nat.mod_eq_of_lt hsz_lt64] at hc'
                        have hi_ar : cref + 3 + i < vs.arena.length := by omega
                        have hidx_mul :
                            ((BitVec.ofNat 64 cref + 3#64 + BitVec.ofNat 64 i) * 4#64).toNat / 4 =
                            cref + 3 + i := by
                          simp [BitVec.toNat_mul, BitVec.toNat_add, Nat.mod_eq_of_lt hcref_lt64,
                            Nat.mod_eq_of_lt hilt64,
                            Nat.mod_eq_of_lt (by omega : cref + 3 < 2 ^ 64),
                            Nat.mod_eq_of_lt (by omega : cref + 3 + i < 2 ^ 64),
                            Nat.mod_eq_of_lt (by omega : (cref + 3 + i) * 4 < 2 ^ 64)]
                        have hlit_bv := bv32_setWidth64_toNat (vs.arena[cref + 3 + i]'hi_ar)
                        have hstep_len := arenaLitPrefixBytes_mono_len (vs := vs)
                          (cref := cref) (i := i + 1) (j := sz) (by omega) hsz_bd
                        rw [arenaLitPrefixBytes_succ hi_ar, List.length_append] at hstep_len
                        have hmi' : (bytes out (writeSlice buf pos0
                            (doneCls.flatMap emitDimacsClauseBytes ++
                              arenaLitPrefixBytes vs cref i)) ⋆
                            (array (t := i32) h.arena vs.arena ⋆
                              cell64 cnt_ptr (BitVec.ofNat 64 cnt0) ⋆
                              (Eq (h.At hp) ⋆ R))) mi := by
                          framecalc using hmi
                        simp only [hidx_mul]
                        refine wp_call_of_spec _ _ ?_
                        dsimp only [vals, Arg.val]
                        refine call_emit_lit_at hLit hcap
                          (by simp only [List.length_append, hlit_bv]; omega)
                          hmi' fun m2 hm2 => ?_
                        c0_hsteps_nogrp
                        have hpre_eq : doneCls.flatMap emitDimacsClauseBytes ++
                            arenaLitPrefixBytes vs cref i ++
                            emitDimacsLitBytes
                              ((vs.arena[cref + 3 + i]'hi_ar).setWidth 64).toNat =
                            doneCls.flatMap emitDimacsClauseBytes ++
                              arenaLitPrefixBytes vs cref (i + 1) := by
                          rw [hlit_bv, List.append_assoc, arenaLitPrefixBytes_succ hi_ar]
                        rw [hpre_eq] at hm2 ⊢
                        rw [bv64_add_ofNat1]
                        exact hIn (i + 1) m2 (by omega) ⟨by omega, by framecalc using hm2⟩
                    · ftactic =>
                        have hieq : i = sz := by
                          have hc' := hc
                          rw [Nat.mod_eq_of_lt hilt64, Nat.mod_eq_of_lt hsz_lt64] at hc'; omega
                        subst hieq
                        have hmi' : (bytes out (writeSlice buf pos0
                            (doneCls.flatMap emitDimacsClauseBytes ++
                              arenaLitPrefixBytes vs cref sz)) ⋆
                            (array (t := i32) h.arena vs.arena ⋆
                              cell64 cnt_ptr (BitVec.ofNat 64 cnt0) ⋆
                              (Eq (h.At hp) ⋆ R))) mi := by
                          framecalc using hmi
                        refine wp_call_of_spec _ _ ?_
                        dsimp only [vals, Arg.val]
                        refine call_emit_byte_at hByte hcap
                          (by simp only [List.length_append]; omega) hmi' fun m2 hm2 => ?_
                        dsimp only [Arg.val] at hm2 ⊢
                        refine wp_call_of_spec _ _ ?_
                        dsimp only [vals, Arg.val]
                        refine call_emit_byte_at hByte hcap
                          (by simp only [List.length_append, List.length_singleton]; omega) hm2
                          fun m3 hm3 => ?_
                        c0_hsteps_nogrp
                        let newCl := arenaClauseLits vs.arena cref
                        have hbytes_eq : doneCls.flatMap emitDimacsClauseBytes ++
                              arenaLitPrefixBytes vs cref sz ++
                              [UInt8.ofNat (BitVec.toNat (48 : BitVec 64))] ++
                              [UInt8.ofNat (BitVec.toNat (10 : BitVec 64))] =
                            (doneCls ++ [newCl]).flatMap emitDimacsClauseBytes := by
                          simp only [List.append_assoc, List.flatMap_append,
                            List.flatMap_singleton, emitDimacsClauseBytes, newCl, hlit_full]
                          rfl
                        rw [hbytes_eq] at hm3 ⊢
                        rw [bv64_add_ofNat1, show cnt0 + doneCls.length + 1 =
                          cnt0 + (doneCls ++ [newCl]).length by simp [Nat.add_assoc]]
                        exact hJif (doneCls ++ [newCl]) m3
                          ⟨by simpa [newCl, List.append_assoc] using hsplit,
                            by framecalc using hm3⟩
                · intro hc
                  simp only [Arg.val] at hc
                  have hnlive : fullArenaClauseIrredLiveCore vs.arena cref = false :=
                    beq_false_of_ne (by simpa [beq_iff_eq] using Bool.eq_false_iff.mp hc)
                  have hscan_step : arenaScanClauses h vs cref (h.arena_len.toNat - cref) =
                      arenaScanClauses h vs nxt (h.arena_len.toNat - nxt) := by
                    unfold arenaScanClauses
                    rw [hrefs_step, List.filter_cons, hnlive]; simp
                  rw [hscan_step] at hsplit
                  c0_hsteps_nogrp
                  exact hJif doneCls m1 ⟨hsplit, hm1⟩
        · ftactic =>
            have hgt3 : ¬ (cref + 3 ≤ h.arena_len.toNat) := Nat.not_le_of_gt (mod64_lt_r
              (by simpa [show BitVec.toNat (3 : BitVec 64) = 3 from rfl] using hc)
              hcref3_lt64)
            have hscan_nil : arenaScanClauses h vs cref (h.arena_len.toNat - cref) = [] := by
              unfold arenaScanClauses
              cases hf : h.arena_len.toNat - cref with
              | zero => simp [arenaScanRefs]
              | succ _ => simp [arenaScanRefs, hgt3]
            rw [hscan_nil, List.append_nil] at hsplit
            subst hsplit
            apply hQ; framecalc

/-! ### 3.5 `kissat_export_cnf_bytes` -/

private theorem arrSet_carve_single (a : ArrayFieldTag) (ha : a ∈ preprocessArrs)
    (h : FullHdr) (vs : ArrVals) :
    ArrSet h preprocessArrs vs =
      (arrAtom h a vs ⋆ ArrSet h (preprocessArrs.filter (· ≠ a)) vs) :=
  ArrSet.extract_filter ha preprocessArrs_nodup

private theorem arrSet_carve_watch (h : FullHdr) (vs : ArrVals) :
    ArrSet h preprocessArrs vs =
      (array (t := i32) h.watch_vec vs.watch_vec ⋆
        array (t := i32) h.watch_stk vs.watch_stk ⋆
        ArrSet h (preprocessArrs.filter (· ∉ [.watch_vec, .watch_stk])) vs) := by
  have hsub : [.watch_vec, .watch_stk] ⊆ preprocessArrs := by decide
  have hnd : ([.watch_vec, .watch_stk] : List ArrayFieldTag).Nodup := by decide
  rw [ArrSet.carve [.watch_vec, .watch_stk] hsub preprocessArrs_nodup hnd,
    ArrSet.cons, ArrSet.cons, ArrSet.nil, sep_emp]
  simp only [arrAtom, sep_assoc]

theorem kissat_export_cnf_bytes_wp (Γ : Env)
    (hBacktrack : ∀ a m Q X, Spec.Backtrack.backtrackSpec a m Q X →
      Γ "kissat_backtrack" [i64, i64] [] a m Q X)
    (hByte : ∀ a m Q X, kissatEmitByteSpec a m Q X →
      Γ "kissat_emit_byte" [i64, i64, i64, i64] [i64] a m Q X)
    (hHdr : ∀ a m Q X, kissatEmitDimacsHdrSpec a m Q X →
      Γ "kissat_emit_dimacs_hdr" [i64, i64, i64, i64, i64] [i64] a m Q X)
    (hTrail : ∀ a m Q X, kissatExportTrailUnitsSpec a m Q X →
      Γ "kissat_export_trail_units" [i64, i64, i64, i64, i64] [i64] a m Q X)
    (hBin : ∀ a m Q X, kissatExportBinClausesSpec a m Q X →
      Γ "kissat_export_bin_clauses" [i64, i64, i64, i64, i64] [i64] a m Q X)
    (hArena : ∀ a m Q X, kissatExportArenaClausesSpec a m Q X →
      Γ "kissat_export_arena_clauses" [i64, i64, i64, i64, i64] [i64] a m Q X) :
    ∀ args m Q X, kissatExportCnfBytesSpec args m Q X →
      Func.wp Γ kissat_export_cnf_bytes_body args m Q X := by
  rintro args m Q X ⟨hp, F0, F_cur, h, vs, out, out_len_ptr, old_len, buf, R, rfl, hcap,
    hb, hlen, hw, hm, hQ⟩
  have hmx := hb.max_vars_lt; unfold Ref.dimacsBound at hmx
  have hcl_lt64 : h.cur_level.toNat < 2 ^ 64 := by
    have := hw.cur_level_le; have := hb.trail_end_le
    have := hb.cur_vars_le; omega
  unfold Func.wp kissat_export_cnf_bytes_body; dsimp only
  -- Step (a): optional backtrack to level 0
  refine wp_join_group (ts := [])
    (fun () m1 =>
      ∃ (h1 : FullHdr) (vs1 : ArrVals),
        h.CfgEq h1 ∧
        DenseHdrBounds h1 ∧
        ArrLensOk h1 preprocessArrs vs1 ∧
        CoreWitnessInv F0 F_cur h1 vs1 ∧
        h1.cur_level = 0#64 ∧
        (h.cur_level = 0#64 → h1 = h ∧ vs1 = vs) ∧
        h1.cur_vars = h.cur_vars ∧
        h1.inconsistent = h.inconsistent ∧
        h1.arena_len = h.arena_len ∧
        h1.wlen = h.wlen ∧
        h1.dense_mode = h.dense_mode ∧
        vs1.arena = vs.arena ∧
        vs1.watch_vec = vs.watch_vec ∧
        vs1.watch_stk = vs.watch_stk ∧
        (Eq (h1.At hp) ⋆ ArrSet h1 preprocessArrs vs1 ⋆ bytes out buf ⋆
          cell64 out_len_ptr old_len ⋆ R) m1) ?_ ?_
  · rintro _ ⟨⟩ m1 ⟨h1, vs1, hcfg1, hb1, hlen1, hw1, hl0, hnoop1, hcv1, hinc1, hal1, hwl1, hdm1,
      har1, hwv1, hws1, hm1⟩
    clear hm
    have htrl1 : vs1.trail.length = h1.max_vars.toNat := hlen1 .trail (by decide)
    have har_len1 : vs1.arena.length = h1.arena_cap.toNat := hlen1 .arena (by decide)
    have hwvec_len1 : vs1.watch_vec.length = 4 * h1.max_vars.toNat :=
      hlen1 .watch_vec (by decide)
    have hwstk_len1 : vs1.watch_stk.length = h1.wcap.toNat := hlen1 .watch_stk (by decide)
    have hm1_h : (Eq (h1.At hp) ⋆ cell64 out_len_ptr old_len ⋆
        ArrSet h1 preprocessArrs vs1 ⋆ bytes out buf ⋆ R) m1 := by
      framecalc using hm1
    clear hm1
    sym =>
    fsteps_nogrp
    · -- Step (b1): inconsistent != 0, cap < 12 -> store 12, return 0
      ftactic =>
        have hinc_ne : h1.inconsistent ≠ 0#64 := ‹_›
        have hcap_lt12 : buf.length < 12 := mod64_lt_elim hc hcap (by decide)
        have hes_bytes : exportStateBytes h1 vs1 = emitDimacsBytes 0 [[]] := by
          simp [exportStateBytes, exportStateMv, exportStateClauses, hinc_ne]
        have hes_len : (exportStateBytes h1 vs1).length = 12 := by rw [hes_bytes]; decide
        refine hQ 0#64 h1 vs1 [] 12 _ hcfg1 hb1 hlen1 hw1 hl0 hnoop1 hcv1 hinc1 hal1 hwl1 hdm1
          har1 hwv1 hws1 (Or.inl rfl) (by decide) ?_ (fun h' => by cases h')
        exact fun _ => ⟨Or.inr hes_len.symm, fun _ _ => ⟨hes_len.symm, by omega⟩,
          by framecalc⟩
    · -- Step (b2): inconsistent != 0, cap >= 12 -> emit "p cnf 0 1\n0\n" (12 bytes)
      ftactic =>
        have hinc_ne : h1.inconsistent ≠ 0#64 := ‹_›
        have hcap_ge12 : 12 ≤ buf.length := mod64_le_elim hc (by decide) hcap
        have hes_bytes : exportStateBytes h1 vs1 = emitDimacsBytes 0 [[]] := by
          simp [exportStateBytes, exportStateMv, exportStateClauses, hinc_ne]
        have hes_len : (exportStateBytes h1 vs1).length = 12 := by rw [hes_bytes]; decide
        refine wp_call_of_spec _ _ (hHdr _ _ _ _
          ⟨out, buf, 0, 0#64, 1#64, Eq (h1.At hp) ⋆ ArrSet h1 preprocessArrs vs1 ⋆
            cell64 out_len_ptr 12#64 ⋆ R,
            rfl, hcap, by decide, by framecalc, fun m3 _ hm3 => ?_⟩)
        dsimp only
        rw [show BitVec.ofNat 64 (0 + (emitDimacsHdrBytes (0#64).toNat (1#64).toNat).length) =
            BitVec.ofNat 64 (0 + (emitDimacsHdrBytes 0 1).length) from rfl]
        change (bytes out (writeSlice buf 0 (emitDimacsHdrBytes 0 1)) ⋆
          (Eq (h1.At hp) ⋆ ArrSet h1 preprocessArrs vs1 ⋆ cell64 out_len_ptr 12#64 ⋆ R)) m3 at hm3
        refine wp_call_of_spec _ _ (call_emit_byte_at hByte hcap (by decide) hm3 fun m4 hm4 => ?_)
        dsimp only [Arg.val] at hm4 ⊢
        refine wp_call_of_spec _ _ (call_emit_byte_at hByte hcap (by decide) hm4 fun m5 hm5 => ?_)
        dsimp only [Arg.val] at hm5 ⊢
        have hbs_eq : emitDimacsHdrBytes 0 1 ++ [UInt8.ofNat (BitVec.toNat (48 : BitVec 64))] ++
            [UInt8.ofNat (BitVec.toNat (10 : BitVec 64))] = exportStateBytes h1 vs1 := by
          rw [hes_bytes]; decide
        have hlen_eq : (emitDimacsHdrBytes 0 1 ++ [UInt8.ofNat (BitVec.toNat (48 : BitVec 64))] ++
            [UInt8.ofNat (BitVec.toNat (10 : BitVec 64))]).length = 12 := by rw [hbs_eq, hes_len]
        rw [hbs_eq, writeSlice_fit buf 0 (exportStateBytes h1 vs1) (by rw [hes_len]; omega)] at hm5
        simp only [List.take_zero, List.nil_append, Nat.zero_add, hes_len] at hm5
        rw [show BitVec.ofNat 64 (0 + (emitDimacsHdrBytes 0 1 ++
            [UInt8.ofNat (BitVec.toNat (48 : BitVec 64))] ++
            [UInt8.ofNat (BitVec.toNat (10 : BitVec 64))]).length) = BitVec.ofNat 64 12 by
          rw [hlen_eq]]
        have hm5_s : (cell64 out_len_ptr 12#64 ⋆
            (Eq (h1.At hp) ⋆ ArrSet h1 preprocessArrs vs1 ⋆
              bytes out (exportStateBytes h1 vs1 ++ buf.drop 12) ⋆ R)) m5 := by
          framecalc using hm5
        refine wp_store_sep (store_cell64 (a := out_len_ptr) 12#64 hm5_s) fun m6 hm6 => ?_
        c0_hsteps_nogrp
        obtain ⟨hp_d, hu_d⟩ := exportStateBytes_sound hb1 htrl1 har_len1 hw1 hl0
          (by simp [exportStateMv, hinc_ne, dimacsBound])
          (by simp [exportStateClauses, hinc_ne, dimacsBound])
        refine hQ 1#64 h1 vs1 (exportStateBytes h1 vs1) 12 _ hcfg1 hb1 hlen1 hw1 hl0 hnoop1
          hcv1 hinc1 hal1 hwl1 hdm1 har1 hwv1 hws1 (Or.inr rfl) (by decide)
          (fun h' => by cases h') ?_
        exact fun _ => ⟨rfl, hes_len.symm, hcap_ge12, ⟨kissatCnfToDimacs
          (exportStateClauses h1 vs1), hp_d, rfl, hu_d⟩, by framecalc using hm6⟩
    · -- Step (c1): inconsistent == 0, mv >= dimacsBound -> store 0, return 0
      ftactic =>
        have hinc_z : h1.inconsistent = 0#64 := ‹h1.inconsistent = 0#64›
        have hmv_eq : exportStateMv h1 = h1.cur_vars.toNat := by simp [exportStateMv, hinc_z]
        have hcv_lt64 : h1.cur_vars.toNat < 2 ^ 64 := by
          have := hb1.cur_vars_le; have := hb1.max_vars_lt; unfold Ref.dimacsBound at this; omega
        have hmv_ge : dimacsBound ≤ h1.cur_vars.toNat := by
          have hc' := hc
          rw [show BitVec.toNat (268435456 : BitVec 64) = dimacsBound by decide] at hc'
          exact hc'
        refine hQ 0#64 h1 vs1 [] 0 _ hcfg1 hb1 hlen1 hw1 hl0 hnoop1 hcv1 hinc1 hal1 hwl1 hdm1
          har1 hwv1 hws1 (Or.inl rfl) (by decide) ?_ (fun h' => by cases h')
        exact fun _ => ⟨Or.inl rfl, fun hmv_lt _ => absurd (hmv_eq ▸ hmv_lt) (by omega),
          by framecalc⟩
    · -- Step (c2): inconsistent == 0, mv < dimacsBound -> Pass 1 (dry-run, cap = 0)
      ftactic =>
        have hinc_z : h1.inconsistent = 0#64 := ‹h1.inconsistent = 0#64›
        have hmv_eq : exportStateMv h1 = h1.cur_vars.toNat := by simp [exportStateMv, hinc_z]
        have hcls_eq : exportStateClauses h1 vs1 = exportTrailUnitClauses h1 vs1 ++
            exportBinClauses h1 vs1 ++ exportArenaClauses h1 vs1 := by
          simp [exportStateClauses, hinc_z]
        have hcv_lt64 : h1.cur_vars.toNat < 2 ^ 64 := by
          have := hb1.cur_vars_le; have := hb1.max_vars_lt; unfold Ref.dimacsBound at this; omega
        have hmv_lt : h1.cur_vars.toNat < dimacsBound := by
          have hc' := hc
          rw [show BitVec.toNat (268435456 : BitVec 64) = dimacsBound by decide] at hc'
          omega
        clear hc
        obtain ⟨hcnt_lt31, hbody_lt36, htot_lt36⟩ :=
          exportState_counts_lt hb1 htrl1 har_len1 hw1
        have ht_len := exportTrailUnitClauses_length hb1 htrl1
        let trailBs := (exportTrailUnitClauses h1 vs1).flatMap emitDimacsClauseBytes
        let binBs := (exportBinClauses h1 vs1).flatMap emitDimacsClauseBytes
        let arenaBs := (exportArenaClauses h1 vs1).flatMap emitDimacsClauseBytes
        let bodyBs := trailBs ++ binBs ++ arenaBs
        let clauseCnt := h1.trail_end.toNat + (exportBinClauses h1 vs1).length +
            (exportArenaClauses h1 vs1).length
        have hclauseCnt_eq : clauseCnt = (exportStateClauses h1 vs1).length := by
          rw [hcls_eq, List.length_append, List.length_append, ht_len]
        have hbodyBs_len : bodyBs.length = trailBs.length + binBs.length + arenaBs.length := by
          simp [bodyBs, Nat.add_assoc]
        have hbody_lt : trailBs.length + binBs.length + arenaBs.length < 2 ^ 36 := hbody_lt36
        have hcnt_lt' : h1.trail_end.toNat + (exportBinClauses h1 vs1).length +
            (exportArenaClauses h1 vs1).length < 2 ^ 31 := by rw [← ht_len]; exact hcnt_lt31
        -- Pass 1a: trail units (dry-run with buf := [])
        refine wp_call_of_spec _ _ (hTrail _ _ _ _ ?_)
        dsimp only [vals, Arg.val]
        refine ⟨hp, h1, vs1, out, out_len_ptr, [], 0, 0,
          ArrSet h1 (preprocessArrs.filter (· ≠ .trail)) vs1 ⋆ bytes out buf ⋆ R,
          rfl, hb1, htrl1, by decide, by omega, by omega, ?_, fun m3 hm3 => ?_⟩
        · clear hm1_h
          rw [arrSet_carve_single .trail (by decide) h1 vs1] at *
          simp only [arrAtom] at *
          unfold bytes; rw [← eq_nil_At out]
          framecalc
        rw [writeSlice_nil_buf] at hm3
        have hm3_all : (Eq (h1.At hp) ⋆ ArrSet h1 preprocessArrs vs1 ⋆ bytes out [] ⋆
            cell64 out_len_ptr (BitVec.ofNat 64 (0 + h1.trail_end.toNat)) ⋆
            bytes out buf ⋆ R) m3 := by
          rw [arrSet_carve_single .trail (by decide) h1 vs1]
          simp only [arrAtom]
          framecalc using hm3
        clear hm3
        -- Pass 1b: binary clauses (dry-run)
        have hm3_bin : (Eq (h1.At hp) ⋆ array (t := i32) h1.watch_vec vs1.watch_vec ⋆
            array (t := i32) h1.watch_stk vs1.watch_stk ⋆ bytes out [] ⋆
            cell64 out_len_ptr (BitVec.ofNat 64 (0 + h1.trail_end.toNat)) ⋆
            (ArrSet h1 (preprocessArrs.filter (· ∉ [.watch_vec, .watch_stk])) vs1 ⋆
              bytes out buf ⋆ R)) m3 := by
          rw [arrSet_carve_watch h1 vs1] at hm3_all
          framecalc using hm3_all
        clear hm3_all
        refine wp_call_of_spec _ _ (hBin _ _ _ _ ⟨hp, F_cur, h1, vs1, out, out_len_ptr, [],
          0 + trailBs.length, 0 + h1.trail_end.toNat,
          ArrSet h1 (preprocessArrs.filter (· ∉ [.watch_vec, .watch_stk])) vs1 ⋆ bytes out buf ⋆ R,
          rfl, hb1, hwvec_len1, hwstk_len1, hw1.watches, by decide, by omega, by omega,
          hm3_bin, fun m4 hm4 => ?_⟩)
        dsimp only; rw [writeSlice_nil_buf] at hm4
        have hm4_all : (Eq (h1.At hp) ⋆ ArrSet h1 preprocessArrs vs1 ⋆ bytes out [] ⋆
            cell64 out_len_ptr
              (BitVec.ofNat 64 (0 + h1.trail_end.toNat + (exportBinClauses h1 vs1).length)) ⋆
            bytes out buf ⋆ R) m4 := by
          rw [arrSet_carve_watch h1 vs1]
          framecalc using hm4
        clear hm4
        -- Pass 1c: arena clauses (dry-run)
        have hm4_ar : (Eq (h1.At hp) ⋆ array (t := i32) h1.arena vs1.arena ⋆ bytes out [] ⋆
            cell64 out_len_ptr
              (BitVec.ofNat 64 (0 + h1.trail_end.toNat + (exportBinClauses h1 vs1).length)) ⋆
            (ArrSet h1 (preprocessArrs.filter (· ≠ .arena)) vs1 ⋆ bytes out buf ⋆ R)) m4 := by
          rw [arrSet_carve_single .arena (by decide) h1 vs1] at hm4_all
          simp only [arrAtom] at hm4_all
          framecalc using hm4_all
        clear hm4_all
        refine wp_call_of_spec _ _ (hArena _ _ _ _ ⟨hp, F_cur, h1, vs1, out, out_len_ptr, [],
          0 + trailBs.length + binBs.length,
          0 + h1.trail_end.toNat + (exportBinClauses h1 vs1).length,
          ArrSet h1 (preprocessArrs.filter (· ≠ .arena)) vs1 ⋆ bytes out buf ⋆ R,
          rfl, hb1, har_len1, hw1.arena, by decide, by omega, by omega, hm4_ar, fun m5 hm5 => ?_⟩)
        dsimp only; rw [writeSlice_nil_buf] at hm5
        have hm5_restored : (cell64 out_len_ptr (BitVec.ofNat 64 clauseCnt) ⋆
            Eq (h1.At hp) ⋆ ArrSet h1 preprocessArrs vs1 ⋆ bytes out buf ⋆ R) m5 := by
          have hm5_all : (bytes out [] ⋆ (cell64 out_len_ptr (BitVec.ofNat 64 (0 +
              h1.trail_end.toNat + (exportBinClauses h1 vs1).length +
              (exportArenaClauses h1 vs1).length)) ⋆
              Eq (h1.At hp) ⋆ ArrSet h1 preprocessArrs vs1 ⋆ bytes out buf ⋆ R)) m5 := by
            rw [arrSet_carve_single .arena (by decide) h1 vs1]
            simp only [arrAtom]
            framecalc using hm5
          change (Eq (([] : List UInt8).At out) ⋆ _) m5 at hm5_all
          rw [← eq_nil_At out, emp_sep] at hm5_all
          simpa [clauseCnt, Nat.zero_add, Nat.add_assoc] using hm5_all
        clear hm5
        sym =>
        fsteps_nogrp
        · -- clause_cnt >= dimacsBound -> store 0, return 0
          ftactic =>
            have hcnt_ge := bv64_uge_2e28_elim hc (by omega)
            refine hQ 0#64 h1 vs1 [] 0 _ hcfg1 hb1 hlen1 hw1 hl0 hnoop1 hcv1 hinc1 hal1 hwl1 hdm1
              har1 hwv1 hws1 (Or.inl rfl) (by decide) ?_ (fun h' => by cases h')
            exact fun _ => ⟨Or.inl rfl, fun _ hnc_lt => absurd (hclauseCnt_eq ▸ hnc_lt) (by omega),
              by framecalc⟩
        · -- clause_cnt < dimacsBound -> compute hdr_len (dry-run) and check need <= cap
          ftactic =>
            have hcnt_lt := bv64_ult_2e28_elim hc (by omega); clear hc
            let hdrBs := emitDimacsHdrBytes h1.cur_vars.toNat clauseCnt
            have hhdr_le48 : hdrBs.length ≤ 48 :=
              emitDimacsHdrBytes_length_le_48 (by omega) (by omega)
            have hes_eq : exportStateBytes h1 vs1 = hdrBs ++ bodyBs := by
              unfold exportStateBytes emitDimacsBytes
              rw [hmv_eq, ← hclauseCnt_eq, hcls_eq]
              simp [hdrBs, bodyBs, trailBs, binBs, arenaBs, List.flatMap_append]
            have hneed_eq : hdrBs.length + bodyBs.length = (exportStateBytes h1 vs1).length := by
              rw [hes_eq]; exact (@List.length_append _ hdrBs bodyBs).symm
            have hhdr_args : emitDimacsHdrBytes h1.cur_vars.toNat
                (BitVec.ofNat 64 clauseCnt).toNat = hdrBs := by
              simp [hdrBs, Nat.mod_eq_of_lt (by omega : clauseCnt < 2 ^ 64)]
            have hm5_dry : (bytes out [] ⋆ (Eq (h1.At hp) ⋆ ArrSet h1 preprocessArrs vs1 ⋆
                bytes out buf ⋆ cell64 out_len_ptr (BitVec.ofNat 64 clauseCnt) ⋆ R)) m5 := by
              unfold bytes; rw [← eq_nil_At out, emp_sep]; framecalc using hm5_restored
            clear hm5_restored
            refine wp_call_of_spec _ _ (hHdr _ _ _ _ ?_)
            dsimp only [vals, Arg.val]
            refine ⟨out, [], 0,
              h1.cur_vars, BitVec.ofNat 64 clauseCnt,
              Eq (h1.At hp) ⋆ ArrSet h1 preprocessArrs vs1 ⋆ bytes out buf ⋆
                cell64 out_len_ptr (BitVec.ofNat 64 clauseCnt) ⋆ R,
              rfl, by decide, by rw [hhdr_args]; omega, hm5_dry, fun m6 _ hm6 => ?_⟩
            rw [writeSlice_nil_buf] at hm6
            have hm6_restored : (cell64 out_len_ptr (BitVec.ofNat 64 clauseCnt) ⋆
                Eq (h1.At hp) ⋆ ArrSet h1 preprocessArrs vs1 ⋆ bytes out buf ⋆ R) m6 := by
              change (Eq (([] : List UInt8).At out) ⋆ _) m6 at hm6
              rw [← eq_nil_At out, emp_sep] at hm6; framecalc using hm6
            clear hm6
            rw [hhdr_args, Nat.zero_add]
            have hbody_bv : BitVec.ofNat 64 (0 + trailBs.length + binBs.length + arenaBs.length) =
                BitVec.ofNat 64 bodyBs.length := by rw [hbodyBs_len, Nat.zero_add]
            have hneed_bv : BitVec.ofNat 64 hdrBs.length + BitVec.ofNat 64 bodyBs.length =
                BitVec.ofNat 64 (exportStateBytes h1 vs1).length := by rw [bv_add_ofNat, hneed_eq]
            rw [hbody_bv]
            sym =>
            fsteps_nogrp
            · -- need > cap -> store need, return 0 without touching out
              ftactic =>
                rw [hneed_eq] at hc
                have hneed_gt := mod64_lt_elim hc hcap (by omega)
                refine hQ 0#64 h1 vs1 [] (exportStateBytes h1 vs1).length _ hcfg1 hb1 hlen1 hw1 hl0
                  hnoop1 hcv1 hinc1 hal1 hwl1 hdm1 har1 hwv1 hws1 (Or.inl rfl) (by omega) ?_
                  (fun h' => by cases h')
                exact fun _ => ⟨Or.inr rfl, fun _ _ => ⟨rfl, hneed_gt⟩,
                  by rw [← hneed_bv]; framecalc⟩
            · -- need <= cap -> Pass 2 (full write into out[0 ..< need))
              ftactic =>
                rw [hneed_eq] at hc
                have hneed_le : (exportStateBytes h1 vs1).length ≤ buf.length := by
                  have hc' : ¬ buf.length % 2 ^ 64 <
                      (exportStateBytes h1 vs1).length % 2 ^ 64 := hc
                  rw [Nat.mod_eq_of_lt hcap, Nat.mod_eq_of_lt (by omega :
                    (exportStateBytes h1 vs1).length < 2 ^ 64)] at hc'; omega
                -- Pass 2a: header
                refine wp_call_of_spec _ _ (hHdr _ _ _ _ ?_)
                dsimp only [vals, Arg.val]
                refine ⟨out, buf, 0,
                  h1.cur_vars, BitVec.ofNat 64 clauseCnt,
                  Eq (h1.At hp) ⋆ ArrSet h1 preprocessArrs vs1 ⋆ cell64 out_len_ptr 0#64 ⋆ R,
                  rfl, hcap, by rw [hhdr_args]; omega, by framecalc, fun m9 _ hm9 => ?_⟩
                rw [hhdr_args] at hm9 ⊢; rw [Nat.zero_add]
                -- Pass 2b: trail units
                have hbl1 := writeSlice_length buf 0 hdrBs
                have hm9_tr : (Eq (h1.At hp) ⋆ array (t := i32) h1.trail vs1.trail ⋆
                    bytes out (writeSlice buf 0 hdrBs) ⋆ cell64 out_len_ptr 0#64 ⋆
                    (ArrSet h1 (preprocessArrs.filter (· ≠ .trail)) vs1 ⋆ R)) m9 := by
                  rw [arrSet_carve_single .trail (by decide) h1 vs1] at hm9
                  simp only [arrAtom] at hm9
                  framecalc using hm9
                refine wp_call_of_spec _ _ (hTrail _ _ _ _ ⟨hp, h1, vs1, out, out_len_ptr,
                  writeSlice buf 0 hdrBs, hdrBs.length, 0,
                  ArrSet h1 (preprocessArrs.filter (· ≠ .trail)) vs1 ⋆ R,
                  by rw [hbl1]; rfl, hb1, htrl1, by rw [hbl1]; exact hcap, by omega, by omega,
                  hm9_tr, fun m10 hm10 => ?_⟩)
                dsimp only
                rw [← Nat.zero_add hdrBs.length, ← writeSlice_append (pos := 0)] at hm10
                have hm10_all : (Eq (h1.At hp) ⋆ ArrSet h1 preprocessArrs vs1 ⋆
                    bytes out (writeSlice buf 0 (hdrBs ++ trailBs)) ⋆
                    cell64 out_len_ptr (BitVec.ofNat 64 (0 + h1.trail_end.toNat)) ⋆ R) m10 := by
                  rw [arrSet_carve_single .trail (by decide) h1 vs1]
                  simp only [arrAtom]
                  framecalc using hm10
                clear hm10
                -- Pass 2c: binary clauses
                have hbl2 := writeSlice_length buf 0 (hdrBs ++ trailBs)
                have hm10_bin : (Eq (h1.At hp) ⋆ array (t := i32) h1.watch_vec vs1.watch_vec ⋆
                    array (t := i32) h1.watch_stk vs1.watch_stk ⋆
                    bytes out (writeSlice buf 0 (hdrBs ++ trailBs)) ⋆
                    cell64 out_len_ptr (BitVec.ofNat 64 (0 + h1.trail_end.toNat)) ⋆
                    (ArrSet h1 (preprocessArrs.filter (· ∉ [.watch_vec, .watch_stk])) vs1 ⋆ R))
                    m10 := by
                  rw [arrSet_carve_watch h1 vs1] at hm10_all
                  framecalc using hm10_all
                clear hm10_all
                refine wp_call_of_spec _ _ (hBin _ _ _ _ ⟨hp, F_cur, h1, vs1, out, out_len_ptr,
                  writeSlice buf 0 (hdrBs ++ trailBs), hdrBs.length + trailBs.length,
                  0 + h1.trail_end.toNat,
                  ArrSet h1 (preprocessArrs.filter (· ∉ [.watch_vec, .watch_stk])) vs1 ⋆ R,
                  by rw [hbl2]; rfl, hb1, hwvec_len1, hwstk_len1, hw1.watches,
                  by rw [hbl2]; exact hcap, by omega, by omega, hm10_bin, fun m11 hm11 => ?_⟩)
                dsimp only
                rw [show hdrBs.length + trailBs.length = (hdrBs ++ trailBs).length by simp,
                  ← Nat.zero_add (hdrBs ++ trailBs).length,
                  ← writeSlice_append (pos := 0)] at hm11
                have hm11_all : (Eq (h1.At hp) ⋆ ArrSet h1 preprocessArrs vs1 ⋆
                    bytes out (writeSlice buf 0 (hdrBs ++ trailBs ++ binBs)) ⋆
                    cell64 out_len_ptr (BitVec.ofNat 64
                      (0 + h1.trail_end.toNat + (exportBinClauses h1 vs1).length)) ⋆ R) m11 := by
                  rw [arrSet_carve_watch h1 vs1]
                  framecalc using hm11
                clear hm11
                -- Pass 2d: arena clauses
                have hbl3 := writeSlice_length buf 0 (hdrBs ++ trailBs ++ binBs)
                have hm11_ar : (Eq (h1.At hp) ⋆ array (t := i32) h1.arena vs1.arena ⋆
                    bytes out (writeSlice buf 0 (hdrBs ++ trailBs ++ binBs)) ⋆
                    cell64 out_len_ptr (BitVec.ofNat 64
                      (0 + h1.trail_end.toNat + (exportBinClauses h1 vs1).length)) ⋆
                    (ArrSet h1 (preprocessArrs.filter (· ≠ .arena)) vs1 ⋆ R)) m11 := by
                  rw [arrSet_carve_single .arena (by decide) h1 vs1] at hm11_all
                  simp only [arrAtom] at hm11_all
                  framecalc using hm11_all
                clear hm11_all
                refine wp_call_of_spec _ _ (hArena _ _ _ _ ⟨hp, F_cur, h1, vs1, out, out_len_ptr,
                  writeSlice buf 0 (hdrBs ++ trailBs ++ binBs),
                  hdrBs.length + trailBs.length + binBs.length,
                  0 + h1.trail_end.toNat + (exportBinClauses h1 vs1).length,
                  ArrSet h1 (preprocessArrs.filter (· ≠ .arena)) vs1 ⋆ R,
                  by rw [hbl3]; rfl, hb1, har_len1, hw1.arena,
                  by rw [hbl3]; exact hcap, by omega, by omega, hm11_ar, fun m12 hm12 => ?_⟩)
                dsimp only
                rw [show hdrBs.length + trailBs.length + binBs.length =
                    (hdrBs ++ trailBs ++ binBs).length by simp [Nat.add_assoc],
                  ← Nat.zero_add (hdrBs ++ trailBs ++ binBs).length,
                  ← writeSlice_append (pos := 0)] at hm12
                have hfull_bs : hdrBs ++ trailBs ++ binBs ++ arenaBs =
                    exportStateBytes h1 vs1 := by
                  rw [hes_eq]; simp [bodyBs, List.append_assoc]
                have hfull_len : hdrBs.length + trailBs.length + binBs.length + arenaBs.length =
                    (exportStateBytes h1 vs1).length := by rw [← hneed_eq, hbodyBs_len]; omega
                rw [hfull_bs, writeSlice_fit buf 0 (exportStateBytes h1 vs1)
                  (by simpa using hneed_le)] at hm12
                simp only [List.take_zero, List.nil_append, Nat.zero_add] at hm12; rw [hfull_len]
                have hm12_s : (cell64 out_len_ptr (BitVec.ofNat 64 (0 + h1.trail_end.toNat +
                    (exportBinClauses h1 vs1).length + (exportArenaClauses h1 vs1).length)) ⋆
                    (Eq (h1.At hp) ⋆ ArrSet h1 preprocessArrs vs1 ⋆
                      bytes out (exportStateBytes h1 vs1 ++
                        buf.drop (exportStateBytes h1 vs1).length) ⋆ R)) m12 := by
                  rw [arrSet_carve_single .arena (by decide) h1 vs1]
                  simp only [arrAtom]
                  framecalc using hm12
                refine wp_store_sep (store_cell64 (a := out_len_ptr)
                    (BitVec.ofNat 64 (exportStateBytes h1 vs1).length) hm12_s)
                  fun m13 hm13 => ?_
                c0_hsteps_nogrp
                obtain ⟨hp_d, hu_d⟩ := exportStateBytes_sound hb1 htrl1 har_len1 hw1 hl0
                  (by rw [hmv_eq]; exact hmv_lt) (by rw [← hclauseCnt_eq]; exact hcnt_lt)
                refine hQ 1#64 h1 vs1 (exportStateBytes h1 vs1) (exportStateBytes h1 vs1).length _
                  hcfg1 hb1 hlen1 hw1 hl0 hnoop1 hcv1 hinc1 hal1 hwl1 hdm1 har1 hwv1 hws1
                  (Or.inr rfl) (by omega) (fun h' => by cases h') ?_
                exact fun _ => ⟨rfl, rfl, hneed_le, ⟨kissatCnfToDimacs
                  (exportStateClauses h1 vs1), hp_d, rfl, hu_d⟩, by framecalc using hm13⟩
  · -- Backtrack branch for Step (a)
    intro Jbt hJbt
    have hm_h : (Eq (h.At hp) ⋆ ArrSet h preprocessArrs vs ⋆
        (bytes out buf ⋆ cell64 out_len_ptr old_len ⋆ R)) m := by
      framecalc using hm
    clear hm
    sym =>
    fsteps_nogrp
    · ftactic =>
        have hcl_pos : 0 < h.cur_level.toNat := by
          simpa [show BitVec.toNat (0 : BitVec 64) = 0 by decide] using hc
        have hmv_lt31 : h.max_vars.toNat < 2 ^ 31 := by
          have := hb.max_vars_lt; unfold Ref.dimacsBound at this; omega
        have hbt_sub : Proofs.Full.backtrackArrs ⊆ preprocessArrs := by decide
        refine wp_call_of_spec _ _ (hBacktrack _ _ _ _ ?_)
        dsimp only [vals, Arg.val]
        refine Proofs.Full.backtrack_cw_le preprocessArrs_nodup hbt_sub
          hmv_lt31 hb.cur_vars_le hb.trail_end_le hb.propagated_le hlen hw hm_h
          fun h1 vs1 m1 bm hlen1 hw1 hun hm1 => ?_
        c0_hsteps_nogrp
        have hcl0 : h1.cur_level = 0#64 := by
          apply BitVec.eq_of_toNat_eq
          have hc1 := bm.cl_min
          rw [show BitVec.toNat (0 : BitVec 64) = 0 by decide, Nat.min_zero] at hc1
          exact hc1
        exact hJbt () m1 ⟨h1, vs1, bm.df.cfg, bm.denseBounds hb, hlen1, hw1, hcl0,
          fun hz0 => absurd (congrArg BitVec.toNat hz0) (by
            rw [show (0#64 : BitVec 64).toNat = 0 from rfl]; omega),
          bm.df.cur_vars, bm.inc, bm.al, bm.wl, bm.dm,
          hun .arena (by decide), hun .watch_vec (by decide), hun .watch_stk (by decide),
          by framecalc using hm1⟩
    · ftactic =>
        have hcl0 : h.cur_level = 0#64 := by
          apply BitVec.eq_of_toNat_eq
          have hc' := hc
          change ¬ BitVec.toNat (0 : BitVec 64) < h.cur_level.toNat at hc'
          have hz : BitVec.toNat (0 : BitVec 64) = 0 := by decide
          rw [hz] at hc'
          rw [show (0#64 : BitVec 64).toNat = 0 from rfl]; omega
        exact ⟨h, vs, FullHdr.CfgEq.refl h, hb, hlen, hw, hcl0, fun _ => ⟨rfl, rfl⟩,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by framecalc using hm_h⟩

/-! ## 4. Closed Module Certification & Compositional Soundness for Downstream Shards -/

/-- Compositional soundness of all `5` exporter functions in any enclosing environment `Γ`
(enabling direct drop-in integration into Kissat assemblies). -/
theorem exportCnfStateFns_sound_in (Γ : Env)
    (hBacktrack : ∀ a m Q X, Spec.Backtrack.backtrackSpec a m Q X →
      Γ "kissat_backtrack" [i64, i64] [] a m Q X)
    (hByte : ∀ a m Q X, kissatEmitByteSpec a m Q X →
      Γ "kissat_emit_byte" [i64, i64, i64, i64] [i64] a m Q X)
    (hLit : ∀ a m Q X, kissatEmitDimacsLitSpec a m Q X →
      Γ "kissat_emit_dimacs_lit" [i64, i64, i64, i64] [i64] a m Q X)
    (hHdr : ∀ a m Q X, kissatEmitDimacsHdrSpec a m Q X →
      Γ "kissat_emit_dimacs_hdr" [i64, i64, i64, i64, i64] [i64] a m Q X)
    (hArenaNext : ∀ a m Q X, kissatExportArenaNextSpec a m Q X →
      Γ "kissat_export_arena_next" [i64, i64] [i64] a m Q X)
    (hTrail : ∀ a m Q X, kissatExportTrailUnitsSpec a m Q X →
      Γ "kissat_export_trail_units" [i64, i64, i64, i64, i64] [i64] a m Q X)
    (hBin : ∀ a m Q X, kissatExportBinClausesSpec a m Q X →
      Γ "kissat_export_bin_clauses" [i64, i64, i64, i64, i64] [i64] a m Q X)
    (hArena : ∀ a m Q X, kissatExportArenaClausesSpec a m Q X →
      Γ "kissat_export_arena_clauses" [i64, i64, i64, i64, i64] [i64] a m Q X)
    (hSpecArenaNext : ∀ a m Q X,
      Γ "kissat_export_arena_next" [i64, i64] [i64] a m Q X →
        kissatExportArenaNextSpec a m Q X)
    (hSpecTrail : ∀ a m Q X,
      Γ "kissat_export_trail_units" [i64, i64, i64, i64, i64] [i64] a m Q X →
        kissatExportTrailUnitsSpec a m Q X)
    (hSpecBin : ∀ a m Q X,
      Γ "kissat_export_bin_clauses" [i64, i64, i64, i64, i64] [i64] a m Q X →
        kissatExportBinClausesSpec a m Q X)
    (hSpecArena : ∀ a m Q X,
      Γ "kissat_export_arena_clauses" [i64, i64, i64, i64, i64] [i64] a m Q X →
        kissatExportArenaClausesSpec a m Q X)
    (hSpecCnf : ∀ a m Q X,
      Γ "kissat_export_cnf_bytes" [i64, i64, i64, i64] [i64] a m Q X →
        kissatExportCnfBytesSpec a m Q X) :
    ∀ f ∈ exportCnfState_fns, ∀ xs m Q X,
      Γ f.name f.as f.rs xs m Q X → Func.wp Γ f.body xs m Q X := by
  intro f hf xs m Q X hlk
  simp only [exportCnfState_fns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · dsimp only [kissat_export_arena_next] at hlk ⊢
    exact kissat_export_arena_next_wp Γ xs m Q X (hSpecArenaNext xs m Q X hlk)
  · dsimp only [kissat_export_trail_units] at hlk ⊢
    exact kissat_export_trail_units_wp Γ hByte hLit xs m Q X (hSpecTrail xs m Q X hlk)
  · dsimp only [kissat_export_bin_clauses] at hlk ⊢
    exact kissat_export_bin_clauses_wp Γ hByte hLit xs m Q X (hSpecBin xs m Q X hlk)
  · dsimp only [kissat_export_arena_clauses] at hlk ⊢
    exact kissat_export_arena_clauses_wp Γ hByte hLit hArenaNext xs m Q X
      (hSpecArena xs m Q X hlk)
  · dsimp only [kissat_export_cnf_bytes] at hlk ⊢
    exact kissat_export_cnf_bytes_wp Γ hBacktrack hByte hHdr hTrail hBin hArena xs m Q X
      (hSpecCnf xs m Q X hlk)

/-- All `9` functions in `exportCnfStateMod` satisfy `exportCnfStateEnv`. -/
theorem exportCnfStateEnv_sound :
    ∀ f ∈ exportCnfStateMod.fns, ∀ xs m Q X,
      exportCnfStateEnv f.name f.as f.rs xs m Q X →
      Func.wp exportCnfStateEnv f.body xs m Q X := by
  intro f hf xs m Q X hlk
  rw [show exportCnfStateMod.fns = exportCnfFmt_fns ++ exportCnfState_fns from rfl,
    List.mem_append] at hf
  rcases hf with hf | hf
  · have hEq : ∀ g ∈ exportCnfFmt_fns,
        exportCnfStateEnv g.name g.as g.rs = exportCnfFmtEnv g.name g.as g.rs := by
      intro g hg
      simp only [exportCnfFmt_fns, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl <;>
        (funext a' m' Q' X'; simp [exportCnfStateEnv, exportCnfFmtEnv,
          kissat_emit_byte, kissat_emit_u64, kissat_emit_dimacs_lit, kissat_emit_dimacs_hdr])
    rw [hEq f hf] at hlk
    exact exportCnfFmtFns_sound_in exportCnfStateEnv
      (fun g hg a' m' Q' X' hs => by rw [hEq g hg]; exact hs) f hf xs m Q X hlk
  · exact exportCnfStateFns_sound_in exportCnfStateEnv
      (fun _ _ _ _ h => by simpa [exportCnfStateEnv] using h)
      (fun _ _ _ _ h => by simpa [exportCnfStateEnv, exportCnfFmtEnv] using h)
      (fun _ _ _ _ h => by simpa [exportCnfStateEnv, exportCnfFmtEnv] using h)
      (fun _ _ _ _ h => by simpa [exportCnfStateEnv, exportCnfFmtEnv] using h)
      (fun _ _ _ _ h => by simpa [exportCnfStateEnv] using h)
      (fun _ _ _ _ h => by simpa [exportCnfStateEnv] using h)
      (fun _ _ _ _ h => by simpa [exportCnfStateEnv] using h)
      (fun _ _ _ _ h => by simpa [exportCnfStateEnv] using h)
      (fun _ _ _ _ h => by simpa [exportCnfStateEnv] using h)
      (fun _ _ _ _ h => by simpa [exportCnfStateEnv] using h)
      (fun _ _ _ _ h => by simpa [exportCnfStateEnv] using h)
      (fun _ _ _ _ h => by simpa [exportCnfStateEnv] using h)
      (fun _ _ _ _ h => by simpa [exportCnfStateEnv] using h)
      f hf xs m Q X hlk

/-- `ModuleOk` certification for `exportCnfStateMod` (`9` fns, `1` extern `kissat_backtrack`, `0`
exits). -/
theorem exportCnfStateEnv_moduleOk : ModuleOk exportCnfStateEnv exportCnfStateMod :=
  Module.moduleOk_of_checkAcyclic exportCnfStateMod_checkAcyclic exportCnfStateAllFns_wf
    exportCnfStateEnv_sound

/-- Direct `exportCnfStateEnv` WP soundness corollary for `kissat_export_cnf_bytes`. -/
theorem kissat_export_cnf_bytes_sound :
    ∀ args m Q X, kissatExportCnfBytesSpec args m Q X →
      Func.wp exportCnfStateEnv kissat_export_cnf_bytes_body args m Q X :=
  kissat_export_cnf_bytes_wp exportCnfStateEnv
    (fun _ _ _ _ h => by simpa [exportCnfStateEnv] using h)
    (fun _ _ _ _ h => by simpa [exportCnfStateEnv, exportCnfFmtEnv] using h)
    (fun _ _ _ _ h => by simpa [exportCnfStateEnv, exportCnfFmtEnv] using h)
    (fun _ _ _ _ h => by simpa [exportCnfStateEnv] using h)
    (fun _ _ _ _ h => by simpa [exportCnfStateEnv] using h)
    (fun _ _ _ _ h => by simpa [exportCnfStateEnv] using h)

/-- 1-based input DIMACS end-to-end WP corollary (`F0 = shiftDownCnf cnfIn`, `CnfVarsPos cnfIn`):
when `kissat_export_cnf_bytes` returns `1#64`, `outBytes` parses via `LratBytes.parseDimacs` to a
valid `cnfOut : CNF Nat` satisfying `cnfOut.Unsat → cnfIn.Unsat`. -/
theorem kissat_export_cnf_bytes_sound_dimacs
    {hp : BitVec 64} {cnfIn : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals}
    {out out_len_ptr old_len : BitVec 64} {buf : List UInt8} {R : Mem 64 → Prop}
    {m : Mem 64} {X : XPost}
    (hcap : buf.length < 2 ^ 64)
    (hb : DenseHdrBounds h)
    (hlen : ArrLensOk h preprocessArrs vs)
    (hpos : CnfVarsPos cnfIn)
    (hw : CoreWitnessInv (shiftDownCnf cnfIn) F_cur h vs)
    (hm : (Eq (h.At hp) ⋆ ArrSet h preprocessArrs vs ⋆ bytes out buf ⋆
      cell64 out_len_ptr old_len ⋆ R) m) :
    Func.wp exportCnfStateEnv kissat_export_cnf_bytes_body
      (hp, out, BitVec.ofNat 64 buf.length, out_len_ptr, ()) m
      (fun (r, ()) m' =>
        ∃ (h' : FullHdr) (vs' : ArrVals) (outBytes : List UInt8) (written : Nat),
          h.CfgEq h' ∧
          DenseHdrBounds h' ∧
          ArrLensOk h' preprocessArrs vs' ∧
          CoreWitnessInv (shiftDownCnf cnfIn) F_cur h' vs' ∧
          h'.cur_level = 0#64 ∧
          (r = 0#64 ∨ r = 1#64) ∧
          (r = 0#64 →
            (Eq (h'.At hp) ⋆ ArrSet h' preprocessArrs vs' ⋆ bytes out buf ⋆
              cell64 out_len_ptr (BitVec.ofNat 64 written) ⋆ R) m') ∧
          (r = 1#64 →
            outBytes = exportStateBytes h' vs' ∧
            written = outBytes.length ∧
            written ≤ buf.length ∧
            (∃ cnfOut : CNF Nat,
              parseDimacs outBytes = some cnfOut ∧
              (cnfOut.Unsat → cnfIn.Unsat)) ∧
            (Eq (h'.At hp) ⋆ ArrSet h' preprocessArrs vs' ⋆
              bytes out (outBytes ++ buf.drop written) ⋆
              cell64 out_len_ptr (BitVec.ofNat 64 written) ⋆ R) m'))
      X := by
  refine kissat_export_cnf_bytes_sound _ m _ X
    ⟨hp, shiftDownCnf cnfIn, F_cur, h, vs, out, out_len_ptr, old_len, buf, R,
      rfl, hcap, hb, hlen, hw, hm, ?_⟩
  intro r h' vs' outBytes written m' hcfg' hb' hlen' hw' hl0 _ _ _ _ _ _ _ _ _ hr _ h0 h1
  refine ⟨h', vs', outBytes, written, hcfg', hb', hlen', hw', hl0, hr,
    fun hh0 => (h0 hh0).2.2, fun hh1 => ?_⟩
  obtain ⟨hbs, hw_eq, hle, ⟨cnfOut, hp_out, _, hu⟩, hm'⟩ := h1 hh1
  exact ⟨hbs, hw_eq, hle, ⟨cnfOut, hp_out, fun huOut => shiftDownCnf_unsat hpos (hu huOut)⟩, hm'⟩

end

end LeanQbe.T.Examples.Kissat.ExportCnfState
