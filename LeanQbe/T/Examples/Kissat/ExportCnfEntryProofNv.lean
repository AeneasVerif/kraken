/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.ExportCnfEntryProof
public import LeanQbe.T.Examples.Kissat.Spec.HdrRecord
public import LeanQbe.T.Examples.Kissat.Spec.HdrFrame
public import LeanQbe.T.Examples.Kissat.Spec.ArrSet
public import LeanQbe.T.Examples.Kissat.Spec.Arena.Base
public import LeanQbe.T.Examples.Kissat.Spec.Dense.Base
public import LeanQbe.T.Examples.Kissat.Spec.Internal.Base
public import LeanQbe.T.Examples.Kissat.Spec.Search.Base
public import LeanQbe.T.Examples.Kissat.Spec.Ref.Base
public import LeanQbe.T.Examples.Kissat.Spec.Ref.Dimacs
public import LeanQbe.T.Examples.Kissat.Spec.UnsatPkg
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Internal.Basic
public import LeanQbe.T.NvKit.Layout
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Tactic
import Kraken.Mem
import Kraken.Separation

/-!
# Verified Simplified-CNF Exporter — Shard E3 Concrete `Mem 64` Non-Vacuity (`<= std3`)

Concrete `Mem 64` non-vacuity witnesses (`XPost := False`, `<= std3`) built uniformly via
`NvKit.Layout.SolverByteLayout` and `FrameCalc.C0Stepper` (`0` `C0HeadStep`/`C0StepRules`
imports, `0` hand-copied HOAS ASTs):
1. `export_entry_unit_unknown_nv`: deterministic `r = 1#64` simplified CNF export through real
   `kissat_export_cnf_bytes` (`exportCnfEntryEnv`) on a unit-clause `(FullHdr, ArrVals)`.
2. `export_entry_inconsistent_nv`: deterministic `r = 20#64` emission of `"p cnf 0 1\n0\n"` when
   `h->inconsistent != 0` on `pp = 1` (`BUG-CROSS-01` fix).
3. `export_entry_sat_nv`: deterministic `r = 10#64` emission of `"p cnf 0 0\n"` (`10 B`)
   on `pp = 10`.
-/

set_option autoImplicit false
set_option framecalc.check false

namespace LeanQbe.T.Examples.Kissat.ExportCnfEntryProof

open Std Std.Internal.Sat Std.ExtHashMap
open Kraken
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.NvKit LeanQbe.T.ProofUtil
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.LratBytes
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref hiding isDimacsWs isDimacsDigit dimacsBound
  skipWsCommentsAux skipWsComments skipWs skipWs1 parseDigitsAux parseNat
  parseHeader parseClauseAux parseClause parseClauses parseDimacs
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Search
open LeanQbe.T.Examples.Kissat.ExportCnfFmt
open LeanQbe.T.Examples.Kissat.ExportCnfState
open LeanQbe.T.Examples.Kissat.ExportCnfEntry

public section

/-! ## 1. Concrete `FullHdr` / `ArrVals` Fixtures & `NvKit.SolverByteLayout` (`<= std3`) -/

def nvOutDescPtr : BitVec 64 := 0x4000#64
def nvOutBufPtr : BitVec 64 := 0x4018#64
def nvM6CnfPtr : BitVec 64 := 0x1000#64
def nvM6WorkLen : Nat := 8192

/-- Concrete SAT DIMACS `"p cnf 2 1\n1 2 0\n"` (`(x1 ∨ x2)`, `16` bytes). -/
def nvM6SatBytes : List UInt8 :=
  [112, 32, 99, 110, 102, 32, 50, 32, 49, 10, 49, 32, 50, 32, 48, 10]

/-- Parsed `CNF Nat` for `nvM6SatBytes`. -/
def nvM6SatCnf : CNF Nat :=
  CNF.empty.add (CNF.Clause.ofLiterals [(1, true), (2, true)])

/-- `16`-byte UNSAT empty-clause DIMACS CNF `"p cnf 2 1\n  0  \n"` for `BUG-CROSS-01` NV. -/
def nvM6EmptyClBytes : List UInt8 :=
  [112, 32, 99, 110, 102, 32, 50, 32, 49, 10, 32, 32, 48, 32, 32, 10]

/-- Parsed `CNF Nat` for `nvM6EmptyClBytes`. -/
def nvM6EmptyClCnf : CNF Nat := CNF.empty.add CNF.Clause.empty

def nvM6SatWorkPtr : BitVec 64 := nvM6CnfPtr + BitVec.ofNat 64 nvM6SatBytes.length
def nvM6SatHp : BitVec 64 := 6416#64
def nvM6ExtInitWords : List (BitVec 64) := m6Magic :: List.replicate 287 0#64

private theorem nvM6EmptyClCnf_unsat : nvM6EmptyClCnf.Unsat := by
  intro α; rw [nvM6EmptyClCnf, CNF.eval_add, CNF.eval_empty, CNF.Clause.eval_empty]; rfl

private theorem nvM6SatCnf_not_unsat : ¬ nvM6SatCnf.Unsat := by
  rw [CNF.unsat_iff_not_sat]
  intro hu
  refine hu (fun v => v == 1) ?_
  rw [nvM6SatCnf, CNF.sat_add]
  refine ⟨?_, CNF.sat_empty⟩
  rw [CNF.Clause.sat_iff_exists_mem_eq]
  exact ⟨(1, true), by rw [← CNF.Clause.mem_literals_iff]; simp, rfl⟩

private theorem nvM6ExtInitWords_len : nvM6ExtInitWords.length = 288 := by
  rw [nvM6ExtInitWords, List.length_cons, List.length_replicate]

private def nvEmptyHdr : FullHdr :=
  ⟨⟨0#64, 0#64, 0#64, 0#64⟩,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- Concrete `FullHdr` for `nvM6SatBytes` (`mv = 2, nc = 1`) at `nvM6SatHp = 6416#64`. -/
def nvM6SatHdr : FullHdr :=
  let h0 : FullHdr := Spec.Internal.initPtrsUpd
    { nvEmptyHdr with d := ⟨2#64, 1#64, 0#64, 0#64⟩ } nvM6SatHp 2
  let pWstk := h0.arena
  let pTail := pWstk + 4#64
  { h0 with
    arena_cap := 0#64, wcap := 1#64, arena_len := 0#64, wlen := 1#64,
    watch_stk := pWstk, delayed := pTail, red_refs := pTail,
    extend_stk := pTail, scratch_buf := pTail,
    trail_end := 1#64, confl_type := 1#64, confl_lit0 := 1#64, confl_lit1 := 1#64,
    max_vars := 2#64, cur_vars := 2#64, bva_cap := 0#64, unassigned := 0#64,
    delayed_cap := 0#64, red_cap := 0#64, extend_cap := 0#64, scratch_cap := 0#64 }

/-- Concrete solved `ArrVals` for `(x1 ∨ x2)` with `values = [1#8, 0xFF#8, 1#8, 0xFF#8]`. -/
def nvM6SatVs : ArrVals where
  values := [1#8, 0xFF#8, 1#8, 0xFF#8]
  lit_mark := List.replicate 4 0#8
  mark := List.replicate 2 0#8
  flags := List.replicate 2 0#32
  level := List.replicate 2 0#32
  reason := List.replicate 2 0xFFFFFFFF#32
  trail := List.replicate 2 0#32
  trail_pos := List.replicate 2 0#32
  tmp_lits := List.replicate 2 0#32
  min_clr := List.replicate 2 0#32
  frame_trail := List.replicate 3 0#32
  frame_dec := List.replicate 3 0#32
  watch_vec := List.replicate 8 0#32
  repr := List.replicate 4 0#32
  min_stk := List.replicate 6 0#32
  arena := []
  watch_stk := [0#32]
  walk_vals := List.replicate 4 0#8
  phases := List.replicate 2 0#8
  phases_target := List.replicate 2 0#8
  phases_best := List.replicate 2 0#8
  walk_best := List.replicate 2 0#8
  heap := List.replicate 2 0#32
  pos := List.replicate 2 0#32
  shrink_stk := List.replicate 2 0#32
  q_prev := List.replicate 2 0#32
  q_next := List.replicate 2 0#32
  q_stamp := List.replicate 2 0#32
  wsort := List.replicate 4 0#32
  work_stk1 := List.replicate 4 0#32
  work_stk2 := List.replicate 4 0#32
  tarjan_mark := List.replicate 4 0#32
  tarjan_reach := List.replicate 4 0#32
  score := List.replicate 2 0#64
  sim_sig := List.replicate 2 0#64
  glue_used := List.replicate 64 0#32
  last_learned := List.replicate 16 0xFFFFFFFF#32
  delayed := []
  red_refs := []
  extend_stk := []
  scratch_buf := []

/-- Deterministic `1`-unit-clause `(FullHdr, ArrVals)` (`"p cnf 2 1\n1 0\n"`). -/
def nvM6UnitHdr : FullHdr :=
  { nvM6SatHdr with trail_end := 1#64, unassigned := 1#64 }

def nvM6UnitVs : ArrVals :=
  { nvM6SatVs with values := [1#8, 0xFF#8, 0#8, 0#8] }

/-- `inconsistent = 1#64` `(FullHdr, ArrVals)` witnessing `BUG-CROSS-01` fix. -/
def nvM6InconsHdr : FullHdr :=
  { nvM6SatHdr with trail_end := 0#64, unassigned := 2#64, inconsistent := 1#64 }

def nvM6InconsVs : ArrVals :=
  { nvM6SatVs with values := [0#8, 0#8, 0#8, 0#8] }

/-- Shared tail slots after `values` in `mkExportLayout`. -/
private def nvExportTailSlots : List SolverSlot :=
  [ .work 8
  , .imm (bytesOf (t := i8) nvM6SatVs.lit_mark) 4
  , .imm (bytesOf (t := i8) nvM6SatVs.mark) 6
  , .imm (bytesOf (t := i8) nvM6SatVs.phases) 6
  , .imm (bytesOf (t := i8) nvM6SatVs.phases_target) 6
  , .imm (bytesOf (t := i8) nvM6SatVs.phases_best) 6
  , .imm (bytesOf (t := i8) nvM6SatVs.walk_best) 6
  , .imm (bytesOf (t := i32) nvM6SatVs.flags) 8
  , .imm (bytesOf (t := i32) nvM6SatVs.level) 8
  , .imm (bytesOf (t := i32) nvM6SatVs.reason) 8
  , .imm (bytesOf (t := i32) nvM6SatVs.trail) 8
  , .imm (bytesOf (t := i32) nvM6SatVs.trail_pos) 8
  , .imm (bytesOf (t := i32) nvM6SatVs.tmp_lits) 8
  , .imm (bytesOf (t := i32) nvM6SatVs.heap) 8
  , .imm (bytesOf (t := i32) nvM6SatVs.pos) 8
  , .imm (bytesOf (t := i32) nvM6SatVs.min_clr) 8
  , .imm (bytesOf (t := i32) nvM6SatVs.shrink_stk) 8
  , .imm (bytesOf (t := i32) nvM6SatVs.q_prev) 8
  , .imm (bytesOf (t := i32) nvM6SatVs.q_next) 8
  , .imm (bytesOf (t := i32) nvM6SatVs.q_stamp) 8
  , .imm (bytesOf (t := i32) nvM6SatVs.frame_trail) 4
  , .imm (bytesOf (t := i32) nvM6SatVs.frame_dec) 4
  , .imm (bytesOf (t := i32) nvM6SatVs.watch_vec)
  , .imm (bytesOf (t := i32) nvM6SatVs.repr)
  , .imm (bytesOf (t := i32) nvM6SatVs.wsort)
  , .imm (bytesOf (t := i32) nvM6SatVs.work_stk1)
  , .imm (bytesOf (t := i32) nvM6SatVs.work_stk2)
  , .imm (bytesOf (t := i32) nvM6SatVs.tarjan_mark)
  , .imm (bytesOf (t := i32) nvM6SatVs.tarjan_reach)
  , .imm (bytes64 nvM6SatVs.score)
  , .imm (bytes64 nvM6SatVs.sim_sig)
  , .work 24
  , .imm (bytesOf (t := i32) nvM6SatVs.glue_used)
  , .imm (bytesOf (t := i32) nvM6SatVs.last_learned)
  , .work 16
  , .imm (bytesOf (t := i32) nvM6SatVs.arena)
  , .imm (bytesOf (t := i32) nvM6SatVs.watch_stk)
  , .imm (bytesOf (t := i32) nvM6SatVs.delayed)
  , .imm (bytesOf (t := i32) nvM6SatVs.red_refs)
  , .imm (bytesOf (t := i32) nvM6SatVs.extend_stk)
  , .imm (bytesOf (t := i32) nvM6SatVs.scratch_buf)
  , .work 3908
  , .work 4080
  , .imm (bytes64 [nvOutBufPtr, 64#64, 99#64])
  , .imm (List.replicate 64 0) ]

/-- Parameterized `NvKit.SolverByteLayout` constructing the contiguous `Mem 64` slab for any
16-byte CNF buffer, `FullHdr` (`CfgEq nvM6SatHdr`), and `4`-byte `values` array. -/
private def mkExportLayout (cnfBs : List UInt8) (h : FullHdr) (vals : List (Val i8)) :
    SolverByteLayout where
  base := nvM6CnfPtr
  depth := 4
  slots :=
    [ .imm cnfBs
    , .imm (bytes64 nvM6ExtInitWords)
    , .imm (bytes64 [2#64, 1#64, 0#64, 0#64])
    , .imm (bytes64 (Proofs.Internal.hdrWords140 h))
    , .imm (bytesOf (t := i8) vals) 4 ] ++ nvExportTailSlots

/-- Unused-array + alignment padding region inside `mkExportLayout`. -/
noncomputable def nvSatPad : Mem 64 → Prop :=
  SolverByteLayout.slotsPadsPred nvM6CnfPtr
      (mkExportLayout nvM6SatBytes nvM6SatHdr nvM6SatVs.values).slots
    ⋆ region nvM6SatHdr.walk_vals 8
    ⋆ region nvM6SatHdr.min_stk 24
    ⋆ region nvM6SatHdr.scratch_buf 3908

/-- Functional sequential byte overwrite into `Mem 64` (used by `ExportCnfEntryTest`). -/
def storeBytes (m : Mem 64) (p : BitVec 64) : List UInt8 → Mem 64
  | [] => m
  | b :: bs => storeBytes (storeMem m i8 p (BitVec.ofNat 8 b.toNat)) (p + 1#64) bs

/-- Concrete `Mem 64` for `(nvM6UnitHdr, nvM6UnitVs)` via `NvKit.Layout`. -/
def nvExportUnitMem : Mem 64 :=
  (mkExportLayout nvM6SatBytes nvM6UnitHdr nvM6UnitVs.values).toMem

/-- Concrete `Mem 64` for `(nvM6InconsHdr, nvM6InconsVs)` (`BUG-CROSS-01` regression). -/
def nvExportInconsMem : Mem 64 :=
  (mkExportLayout nvM6EmptyClBytes nvM6InconsHdr nvM6InconsVs.values).toMem

/-- Concrete `Mem 64` for `(nvM6SatHdr, nvM6SatVs)` (`export_entry_sat_nv` with `pp = 10`). -/
def nvExportSatLoadedMem : Mem 64 :=
  (mkExportLayout nvM6SatBytes nvM6SatHdr nvM6SatVs.values).toMem

private def nvOrderTailArrs : List ArrayFieldTag :=
  [.lit_mark, .mark, .phases, .phases_target, .phases_best, .walk_best,
   .flags, .level, .reason, .trail, .trail_pos,
   .tmp_lits, .heap, .pos, .min_clr, .shrink_stk,
   .q_prev, .q_next, .q_stamp, .frame_trail, .frame_dec,
   .watch_vec, .repr, .wsort, .work_stk1, .work_stk2,
   .tarjan_mark, .tarjan_reach, .score, .sim_sig,
   .glue_used, .last_learned, .arena, .watch_stk, .delayed,
   .red_refs, .extend_stk, .scratch_buf]

private theorem arrSet_preprocess_eq_order (h : FullHdr) (vs : ArrVals) :
    ArrSet h preprocessArrs vs = ArrSet h (.values :: nvOrderTailArrs) vs := by
  rw [ArrSet.carve (.values :: nvOrderTailArrs) (by decide) preprocessArrs_nodup (by decide)]
  rw [show preprocessArrs.filter (· ∉ (.values :: nvOrderTailArrs)) = [] from by decide,
    ArrSet.nil, sep_emp]

private theorem array_eq_bytes {t : Ty} (a : BitVec 64) (xs : List (Val t))
    (h : t.bytes * xs.length ≤ 2 ^ 64) : array a xs = bytes a (bytesOf xs) := by
  funext m
  exact propext ⟨fun hm => (array_eq_bytesOf a xs h hm).symm,
    fun hm => by rw [bytes] at hm; subst hm; exact array_bytes a xs h⟩

private theorem array64_eq_bytes64 (a : BitVec 64) (xs : List (BitVec 64))
    (h : 8 * xs.length ≤ 2 ^ 64) : array64 a xs = bytes a (bytes64 xs) := by
  rw [array64_eq_array, array_eq_bytes (t := i64) a xs (by simpa [i64, Ty.bytes, Ty.size] using h)]
  rfl

private theorem exportOutMem_eq_bytes64 (outPtr outCap oldLen : BitVec 64) :
    exportOutMem nvOutDescPtr outPtr outCap oldLen =
      bytes nvOutDescPtr (bytes64 [outPtr, outCap, oldLen]) := by
  rw [← array64_eq_bytes64 _ _ (by simp)]
  unfold exportOutMem
  rw [array64_cons, array64_cons, array64_cons, array64_nil, sep_emp,
    show nvOutDescPtr + 8 + 8 = nvOutDescPtr + 16#64 by decide,
    show nvOutDescPtr + 8 = nvOutDescPtr + 8#64 from rfl]
  sep_perm

private theorem nvExportTailSlots_wf : ∀ s ∈ nvExportTailSlots, s.Wf := by
  intro s hs
  simp only [nvExportTailSlots, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by simp [SolverSlot.imm, SolverSlot.work], fun h => by first | rfl | cases h⟩

private theorem nvExportTailSlots_len : slotsTotalLen nvExportTailSlots = 8896 := by
  simp only [nvExportTailSlots, slotsTotalLen, SolverSlot.span, SolverSlot.imm, SolverSlot.work,
    bytes64_length, bytesOf_length, nvM6SatVs, List.length_cons, List.length_nil,
    List.length_replicate, Ty.bytes, Ty.size]

private noncomputable def slotsAddrs : BitVec 64 → List SolverSlot → List (BitVec 64)
  | _, [] => []
  | p, s :: rest => p :: slotsAddrs (p + BitVec.ofNat 64 s.span) rest

private noncomputable def zipSlotsPred : List (BitVec 64) → List SolverSlot → Mem 64 → Prop
  | p :: ps, s :: ss => s.pred p ⋆ zipSlotsPred ps ss
  | _, _ => emp

private theorem slotsPred_eq_zip : ∀ (p : BitVec 64) (ss : List SolverSlot),
    SolverByteLayout.slotsPred p ss = zipSlotsPred (slotsAddrs p ss) ss
  | _, [] => rfl
  | p, s :: rest => by
    dsimp only [SolverByteLayout.slotsPred, slotsAddrs, zipSlotsPred]
    rw [slotsPred_eq_zip]

private theorem arrAtom_sat_eq_bytes (a : ArrayFieldTag)
    (hle : a.elemTy.bytes * (nvM6SatVs.get a).length ≤ 2 ^ 64) :
    arrAtom nvM6SatHdr a nvM6SatVs =
      bytes (a.ptr nvM6SatHdr) (bytesOf (t := a.elemTy) (nvM6SatVs.get a)) := by
  cases a <;> first
    | (dsimp only [arrAtom, ArrayFieldTag.elemTy, ArrVals.get] at hle ⊢
       exact array64_eq_bytes64 _ _ (by simpa [i64, Ty.bytes, Ty.size] using hle))
    | exact array_eq_bytes _ _ hle

private noncomputable def tagsBytesPred : List ArrayFieldTag → Mem 64 → Prop
  | [] => emp
  | a :: rest => bytes (a.ptr nvM6SatHdr) (bytesOf (t := a.elemTy) (nvM6SatVs.get a)) ⋆
      tagsBytesPred rest

private theorem arrSet_sat_eq_tagsBytes : ∀ (as : List ArrayFieldTag),
    (∀ a ∈ as, a.elemTy.bytes * (nvM6SatVs.get a).length ≤ 2 ^ 64) →
    ArrSet nvM6SatHdr as nvM6SatVs = tagsBytesPred as
  | [], _ => rfl
  | a :: rest, hall => by
    rw [ArrSet.cons, tagsBytesPred, arrAtom_sat_eq_bytes a (hall a List.mem_cons_self),
      arrSet_sat_eq_tagsBytes rest (fun x hx => hall x (List.mem_cons_of_mem _ hx))]

private theorem tailSlots_eq :
    SolverByteLayout.slotsPred nvM6SatHdr.walk_vals nvExportTailSlots =
      (ArrSet nvM6SatHdr nvOrderTailArrs nvM6SatVs ⋆
        region nvM6SatHdr.walk_vals 8 ⋆
        region nvM6SatHdr.min_stk 24 ⋆
        region (nvM6SatHdr.arena - 16#64) 16 ⋆
        region nvM6SatHdr.scratch_buf 3908 ⋆
        region (nvM6SatWorkPtr + BitVec.ofNat 64 nvM6WorkLen) 4080 ⋆
        exportOutMem nvOutDescPtr nvOutBufPtr 64#64 99#64 ⋆
        bytes nvOutBufPtr (List.replicate 64 0)) := by
  have haddrs : slotsAddrs nvM6SatHdr.walk_vals nvExportTailSlots =
      [nvM6SatHdr.walk_vals, nvM6SatHdr.lit_mark, nvM6SatHdr.mark, nvM6SatHdr.phases,
       nvM6SatHdr.phases_target, nvM6SatHdr.phases_best, nvM6SatHdr.walk_best,
       nvM6SatHdr.flags, nvM6SatHdr.level, nvM6SatHdr.reason, nvM6SatHdr.trail,
       nvM6SatHdr.trail_pos, nvM6SatHdr.tmp_lits, nvM6SatHdr.heap, nvM6SatHdr.pos,
       nvM6SatHdr.min_clr, nvM6SatHdr.shrink_stk, nvM6SatHdr.q_prev, nvM6SatHdr.q_next,
       nvM6SatHdr.q_stamp, nvM6SatHdr.frame_trail, nvM6SatHdr.frame_dec,
       nvM6SatHdr.watch_vec, nvM6SatHdr.repr, nvM6SatHdr.wsort, nvM6SatHdr.work_stk1,
       nvM6SatHdr.work_stk2, nvM6SatHdr.tarjan_mark, nvM6SatHdr.tarjan_reach,
       nvM6SatHdr.score, nvM6SatHdr.sim_sig, nvM6SatHdr.min_stk, nvM6SatHdr.glue_used,
       nvM6SatHdr.last_learned, nvM6SatHdr.arena - 16#64, nvM6SatHdr.arena,
       nvM6SatHdr.watch_stk, nvM6SatHdr.delayed, nvM6SatHdr.red_refs,
       nvM6SatHdr.extend_stk, nvM6SatHdr.scratch_buf, nvM6SatHdr.scratch_buf,
       nvM6SatWorkPtr + BitVec.ofNat 64 nvM6WorkLen, nvOutDescPtr, nvOutBufPtr] := by
    set_option maxRecDepth 2048 in rfl
  have hall : ∀ a ∈ nvOrderTailArrs,
      a.elemTy.bytes * (nvM6SatVs.get a).length ≤ 2 ^ 64 := by
    intro a ha; cases a <;> first | exact absurd ha (by decide) |
      (dsimp only [ArrayFieldTag.elemTy, ArrVals.get, nvM6SatVs, Ty.bytes, Ty.size]; decide)
  rw [slotsPred_eq_zip, haddrs, arrSet_sat_eq_tagsBytes _ hall, exportOutMem_eq_bytes64]
  dsimp only [zipSlotsPred, nvExportTailSlots, SolverSlot.pred, SolverSlot.imm, SolverSlot.work,
    nvOrderTailArrs, tagsBytesPred, ArrayFieldTag.ptr, ArrayFieldTag.elemTy, ArrVals.get]
  simp only [sep_emp, Bool.false_eq_true, ↓reduceIte]
  have h64 : ∀ xs : List (BitVec 64), bytes64 xs = bytesOf (t := i64) xs := fun _ => rfl
  rw [h64 nvM6SatVs.score, h64 nvM6SatVs.sim_sig]; sep_perm

private theorem mkExportLayout_sep {cnfBs : List UInt8} {h : FullHdr} {vals : List (Val i8)}
    (hcnf : cnfBs.length = 16)
    (hcfg : h.CfgEq nvM6SatHdr) (hd : h.d = ⟨2#64, 1#64, 0#64, 0#64⟩)
    (hvals_len : vals.length = 4) :
    let vs : ArrVals := { nvM6SatVs with values := vals }
    (bytes nvM6CnfPtr cnfBs ⋆
      SearchPrepMem nvM6SatHp h nvM6ExtInitWords vs ⋆
      exportOutMem nvOutDescPtr nvOutBufPtr 64#64 99#64 ⋆
      bytes nvOutBufPtr (List.replicate 64 0) ⋆
      nvSatPad ⋆
      region (nvM6SatWorkPtr + BitVec.ofNat 64 nvM6WorkLen) 4080)
      (mkExportLayout cnfBs h vals).toMem := by
  intro vs
  have htot : (mkExportLayout cnfBs h vals).totalLen = 12376 := by
    simp only [SolverByteLayout.totalLen, mkExportLayout, List.cons_append, List.nil_append,
      slotsTotalLen, SolverSlot.span, SolverSlot.imm, hcnf, bytes64_length, bytesOf_length,
      nvM6ExtInitWords_len, Proofs.Internal.hdrWords140_len, hvals_len, nvExportTailSlots_len,
      List.length_cons, List.length_nil, Ty.bytes, Ty.size]
  have hL_wf : (mkExportLayout cnfBs h vals).Wf := by
    refine ⟨?_, by rw [htot]; dsimp only [mkExportLayout]; decide,
      by rw [htot]; dsimp only [mkExportLayout]; decide⟩
    intro s hs
    simp only [mkExportLayout, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with (rfl | rfl | rfl | rfl | rfl) | htail
    · exact ⟨Nat.le_refl _, fun _ => rfl⟩
    · exact ⟨Nat.le_refl _, fun _ => rfl⟩
    · exact ⟨Nat.le_refl _, fun _ => rfl⟩
    · exact ⟨Nat.le_refl _, fun _ => rfl⟩
    · exact ⟨Nat.le_refl _, fun _ => rfl⟩
    · exact nvExportTailSlots_wf s htail
  have hms := SolverByteLayout.mem_slots hL_wf
  have hpads_eq :
      SolverByteLayout.slotsPadsPred nvM6CnfPtr (mkExportLayout cnfBs h vals).slots =
      SolverByteLayout.slotsPadsPred nvM6CnfPtr
        (mkExportLayout nvM6SatBytes nvM6SatHdr nvM6SatVs.values).slots := by
    simp only [mkExportLayout, List.cons_append, List.nil_append, SolverByteLayout.slotsPadsPred,
      SolverSlot.span, SolverSlot.imm, hcnf, bytes64_length, bytesOf_length,
      nvM6ExtInitWords_len, Proofs.Internal.hdrWords140_len, hvals_len,
      show nvM6SatBytes.length = 16 from rfl, show nvM6SatVs.values.length = 4 from rfl,
      List.length_cons, List.length_nil, Ty.bytes, Ty.size]
  have hhd_d : Eq (h.d.At nvM6SatHp) = bytes nvM6SatHp (bytes64 [2#64, 1#64, 0#64, 0#64]) := by
    have hb : ({ mv := 2#64, nc := 1#64, cur := 0#64, val := 0#64 : KissatDimacs }).toBytes =
        bytes64 [2#64, 1#64, 0#64, 0#64] := by delta KissatDimacs.toBytes; simp [bytes64]
    rw [hd]; change bytes nvM6SatHp _ = bytes nvM6SatHp _; rw [hb]
  have hswp : swpSchedRegion h = region (nvM6SatHdr.arena - 16#64) 16 := by
    rw [← swpSchedRegion_cfgEq hcfg]; rfl
  have htail_congr : ArrSet nvM6SatHdr nvOrderTailArrs vs =
      ArrSet nvM6SatHdr nvOrderTailArrs nvM6SatVs :=
    ArrSet.congr_vals fun a ha => by
      cases a <;> first | exact absurd ha (by decide) | rfl
  have harr_eq : ArrSet h preprocessArrs vs =
      (array (t := i8) nvM6SatHdr.values vals ⋆ ArrSet nvM6SatHdr nvOrderTailArrs nvM6SatVs) := by
    rw [ArrSet.congr_hdr hcfg, arrSet_preprocess_eq_order, ArrSet.cons, htail_congr]; rfl
  change (SolverByteLayout.slotsPred nvM6CnfPtr (mkExportLayout cnfBs h vals).slots ⋆
    SolverByteLayout.slotsPadsPred nvM6CnfPtr (mkExportLayout cnfBs h vals).slots) _ at hms
  rw [hpads_eq] at hms
  generalize hmem : (mkExportLayout cnfBs h vals).toMem = m0 at hms ⊢
  generalize hpads_var :
    SolverByteLayout.slotsPadsPred nvM6CnfPtr
      (mkExportLayout nvM6SatBytes nvM6SatHdr nvM6SatVs.values).slots = PadsPred at hms ⊢
  simp only [mkExportLayout, List.cons_append, List.nil_append,
    SolverByteLayout.slotsPred, SolverSlot.pred, SolverSlot.span, SolverSlot.imm,
    hcnf, bytes64_length, bytesOf_length, nvM6ExtInitWords_len, Proofs.Internal.hdrWords140_len,
    hvals_len, List.length_cons, List.length_nil, Ty.bytes, Ty.size,
    Bool.false_eq_true, ↓reduceIte] at hms
  rw [show nvM6CnfPtr + BitVec.ofNat 64 (16 + 0) = nvM6SatWorkPtr by decide,
    show nvM6SatWorkPtr + BitVec.ofNat 64 (8 * 288 + 0) = nvM6SatHp by decide,
    show nvM6SatHp + BitVec.ofNat 64 (8 * (0 + 1 + 1 + 1 + 1) + 0) = nvM6SatHp + 32#64 by decide,
    show nvM6SatHp + 32#64 + BitVec.ofNat 64 (8 * 140 + 0) = nvM6SatHdr.values by decide,
    show nvM6SatHdr.values + BitVec.ofNat 64 (1 * 4 + 4) = nvM6SatHdr.walk_vals by decide,
    tailSlots_eq] at hms
  dsimp only [SearchPrepMem, nvSatPad]
  rw [hpads_var, Proofs.Internal.hdrAt_eq_dimacs_array64 nvM6SatHp h, hhd_d, harr_eq, hswp,
    show nvM6SatHp - 2304#64 = nvM6SatWorkPtr by decide,
    array64_eq_bytes64 _ nvM6ExtInitWords (by rw [nvM6ExtInitWords_len]; decide),
    array64_eq_bytes64 _ (Proofs.Internal.hdrWords140 h)
      (by rw [Proofs.Internal.hdrWords140_len]; decide),
    array_eq_bytes _ vals (by rw [hvals_len, Ty.bytes, Ty.size]; decide)]
  fperm hms

private theorem nvExportUnitMem_sep :
    (bytes nvM6CnfPtr nvM6SatBytes ⋆
      SearchPrepMem nvM6SatHp nvM6UnitHdr nvM6ExtInitWords nvM6UnitVs ⋆
      exportOutMem nvOutDescPtr nvOutBufPtr 64#64 99#64 ⋆
      bytes nvOutBufPtr (List.replicate 64 0) ⋆
      nvSatPad ⋆
      region (nvM6SatWorkPtr + BitVec.ofNat 64 nvM6WorkLen) 4080) nvExportUnitMem :=
  mkExportLayout_sep rfl rfl rfl rfl

private theorem nvExportInconsMem_sep :
    (bytes nvM6CnfPtr nvM6EmptyClBytes ⋆
      SearchPrepMem nvM6SatHp nvM6InconsHdr nvM6ExtInitWords nvM6InconsVs ⋆
      exportOutMem nvOutDescPtr nvOutBufPtr 64#64 99#64 ⋆
      bytes nvOutBufPtr (List.replicate 64 0) ⋆
      nvSatPad ⋆
      region (nvM6SatWorkPtr + BitVec.ofNat 64 nvM6WorkLen) 4080) nvExportInconsMem :=
  mkExportLayout_sep rfl rfl rfl rfl

private theorem nvExportSatMem_sep :
    (bytes nvM6CnfPtr nvM6SatBytes ⋆
      SearchPrepMem nvM6SatHp nvM6SatHdr nvM6ExtInitWords nvM6SatVs ⋆
      exportOutMem nvOutDescPtr nvOutBufPtr 64#64 99#64 ⋆
      bytes nvOutBufPtr (List.replicate 64 0) ⋆
      nvSatPad ⋆
      region (nvM6SatWorkPtr + BitVec.ofNat 64 nvM6WorkLen) 4080) nvExportSatLoadedMem :=
  mkExportLayout_sep rfl rfl rfl rfl

/-! ## 2. Compact `CoreWitnessInv` & Output-Size Bounds -/

private theorem nv_zero_watches_ok {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    (hcur : h.cur_vars = 2#64) (hwv : vs.watch_vec = List.replicate 8 0#32)
    (hwl : h.wlen = 1#64) :
    WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      vs.arena vs.watch_vec vs.watch_stk := by
  have hcn : h.cur_vars.toNat = 2 := by rw [hcur]; rfl
  have hwn : h.wlen.toNat = 1 := by rw [hwl]; rfl
  rw [hcn, hwn]
  refine ⟨⟨fun l hl => by
      rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3) with rfl | rfl | rfl | rfl <;>
        simp [watchOff, watchSize, hwv],
      fun l hl hs => by
        rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3) with rfl | rfl | rfl | rfl <;>
          simp [watchSize, hwv] at hs,
      fun l1 _ h1 _ _ hp _ => by
        rcases (by omega : l1 = 0 ∨ l1 = 1 ∨ l1 = 2 ∨ l1 = 3) with rfl | rfl | rfl | rfl <;>
          simp [watchSize, hwv] at hp,
      fun l hl _ hi => by
        rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3) with rfl | rfl | rfl | rfl <;>
          simp [watchSize, hwv] at hi⟩,
    fun l hl => by
      rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3) with rfl | rfl | rfl | rfl <;>
        · simp [watchOff, watchSize, hwv]; exact WatchSliceOk.empty⟩

private theorem nvUnitCur_not_unsat : ¬ (cnfOfClauses [[0]]).Unsat := by
  intro hu
  have hcl : (cnfClause [0]).Sat (fun _ => true) := by
    rw [CNF.Clause.sat_iff_exists_mem_eq]
    refine ⟨(0, true), ?_, rfl⟩
    rw [← CNF.Clause.mem_literals_iff, cnfClause, List.map_singleton, litToLiteral,
      CNF.Clause.literals_ofLiterals]
    exact List.mem_singleton_self _
  have hsat : (cnfOfClauses [[0]]).Sat (fun _ => true) :=
    CNF.sat_of_all_mem_sat fun cl h => by
      rw [CNF.Internal.mem_iff] at h
      have hl : cl ∈ ([cnfClause [0]] : List (CNF.Clause Nat)) := by simpa [cnfOfClauses] using h
      rcases List.mem_singleton.mp hl with rfl; exact hcl
  exact Bool.false_ne_true ((hu (fun _ => true)).symm.trans ((CNF.sat_def _ _).mp hsat))

private theorem nvM6Unit_denseBounds : DenseHdrBounds nvM6UnitHdr :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

private theorem nvM6Incons_denseBounds : DenseHdrBounds nvM6InconsHdr :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

private theorem nvM6Unit_arrLens : ArrLensOk nvM6UnitHdr preprocessArrs nvM6UnitVs := by
  intro a ha
  cases a <;> first | exact absurd ha (by decide) |
    (dsimp only [ArrVals.get, expectedArrLen, nvM6UnitHdr, nvM6SatHdr, nvM6UnitVs, nvM6SatVs,
      nvEmptyHdr, Spec.Internal.initPtrsUpd, Spec.Internal.fullMinDepthOf]; decide)

private theorem nvM6Incons_arrLens : ArrLensOk nvM6InconsHdr preprocessArrs nvM6InconsVs := by
  intro a ha
  cases a <;> first | exact absurd ha (by decide) |
    (dsimp only [ArrVals.get, expectedArrLen, nvM6InconsHdr, nvM6SatHdr, nvM6InconsVs, nvM6SatVs,
      nvEmptyHdr, Spec.Internal.initPtrsUpd, Spec.Internal.fullMinDepthOf]; decide)

private theorem nvM6Unit_witnessInv :
    CoreWitnessInv (shiftDownCnf nvM6SatCnf) [[0]] nvM6UnitHdr nvM6UnitVs := by
  have hte : nvM6UnitHdr.trail_end.toNat = 1 := rfl
  have hcl : nvM6UnitHdr.cur_level.toNat = 0 := rfl
  have htrl : nvM6UnitVs.trail = [0#32, 0#32] := rfl
  have hlvl : nvM6UnitVs.level = [0#32, 0#32] := rfl
  have htp : nvM6UnitVs.trail_pos = [0#32, 0#32] := rfl
  have hrs : nvM6UnitVs.reason = [0xFFFFFFFF#32, 0xFFFFFFFF#32] := rfl
  have hft : nvM6UnitVs.frame_trail = [0#32, 0#32, 0#32] := rfl
  have har0 : arenaClauseRefs nvM6UnitVs.arena nvM6UnitHdr.arena_len.toNat = [] := rfl
  refine
    { ext_sound := ⟨fun cl hcl' l hl => by
          simp only [List.mem_singleton] at hcl'; subst hcl'
          simp only [List.mem_singleton] at hl; subst hl; decide,
        fun hunsat => False.elim (nvUnitCur_not_unsat hunsat)⟩
      inconsistent_sound := fun h => absurd rfl h
      arena := ⟨Or.inl rfl,
        (fun _ hr => by rw [har0] at hr; cases hr),
        (fun _ hr _ => by rw [har0] at hr; cases hr),
        (fun _ hr _ _ _ => by rw [har0] at hr; cases hr),
        (fun _ hr _ => by rw [har0] at hr; cases hr)⟩
      watches := by
        simp only [ModeWatchesInv, show nvM6UnitHdr.dense_mode = 0#64 from rfl, ↓reduceIte]
        exact nv_zero_watches_ok rfl rfl rfl
      cur_level_le := by decide
      trail_lits_lt := fun i hi => by
        rw [hte] at hi; obtain rfl : i = 0 := (by omega); decide
      trail_vars_nodup := fun _ _ hi hj _ => by rw [hte] at hi hj; omega
      vals_domain := fun l hl => by
        have hl4 : l < 4 := by simpa [show nvM6UnitHdr.cur_vars.toNat = 2 from rfl] using hl
        rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3) with rfl | rfl | rfl | rfl <;> decide
      vals_neg_iff := fun l hl => by
        have hl4 : l < 4 := by simpa [show nvM6UnitHdr.cur_vars.toNat = 2 from rfl] using hl
        rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3) with rfl | rfl | rfl | rfl <;> decide
      trail_vals_true := fun i hi => by
        rw [hte] at hi; obtain rfl : i = 0 := (by omega); rfl
      vals_pos_on_trail := fun l hl _ hpos => by
        have hl4 : l < 4 := by simpa [show nvM6UnitHdr.cur_vars.toNat = 2 from rfl] using hl
        rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3) with rfl | rfl | rfl | rfl <;>
          simp [hlvl] at hpos
      vals_lvl_le := fun l hl _ => by
        have hl4 : l < 4 := by simpa [show nvM6UnitHdr.cur_vars.toNat = 2 from rfl] using hl
        rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3) with rfl | rfl | rfl | rfl <;>
          simp [hcl, hlvl]
      dec_earliest := fun _ j _ hj _ hp => by
        rw [hte] at hj; obtain rfl : j = 0 := (by omega)
        rw [htrl, hlvl] at hp; exact absurd hp.1 (by decide)
      levels_inhabited := fun _ _ h2 => by rw [hcl] at h2; omega
      vals_level0_sound := fun l hl hv _ => by
        have hl4 : l < 4 := by simpa [show nvM6UnitHdr.cur_vars.toNat = 2 from rfl] using hl
        rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3) with rfl | rfl | rfl | rfl
        · exact entails_mem_cnfOfClauses (by simp)
        · cases hv
        · cases hv
        · cases hv
      trail_pos_inv := fun i hi => by
        rw [hte] at hi; obtain rfl : i = 0 := (by omega); rw [htrl, htp]; rfl
      vals_level0_rsn_none := fun l hl _ _ => by
        have hl4 : l < 4 := by simpa [show nvM6UnitHdr.cur_vars.toNat = 2 from rfl] using hl
        rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3) with rfl | rfl | rfl | rfl <;>
          simp [hrs]
      frame_trail_lt := fun L hL => by
        rw [hcl] at hL; obtain rfl : L = 0 := (by omega); rw [hte, hft]; decide
      frame_trail_mono := fun L1 L2 _ hL2 => by
        rw [hcl] at hL2; obtain rfl : L1 = 0 := (by omega); obtain rfl : L2 = 0 := (by omega)
        exact Nat.le_refl _
      frame_trail_before_lt := fun _ _ h2 => by rw [hcl] at h2; omega
      reason_inv := fun i hi hn => by
        rw [hte] at hi; obtain rfl : i = 0 := (by omega); rw [htrl, hrs] at hn; exact absurd rfl hn
      reason_lit_mem := fun i hi hn => by
        rw [hte] at hi; obtain rfl : i = 0 := (by omega); rw [htrl, hrs] at hn; exact absurd rfl hn
      srch_ok := fun _ hr => by rw [har0] at hr; cases hr }

private theorem nvM6Incons_witnessInv :
    CoreWitnessInv (shiftDownCnf nvM6EmptyClCnf) [[]] nvM6InconsHdr nvM6InconsVs := by
  have hte : nvM6InconsHdr.trail_end.toNat = 0 := rfl
  have hcl : nvM6InconsHdr.cur_level.toNat = 0 := rfl
  have hft : nvM6InconsVs.frame_trail = [0#32, 0#32, 0#32] := rfl
  have har0 : arenaClauseRefs nvM6InconsVs.arena nvM6InconsHdr.arena_len.toNat = [] := rfl
  refine
    { ext_sound := ⟨(fun cl hcl' _ hl => by
          simp only [List.mem_singleton] at hcl'; subst hcl'; cases hl),
        fun _ => by
          refine CNF.unsat_of_mem_unsat (c := CNF.Clause.empty) ?_ CNF.Clause.unsat_empty
          rw [CNF.Internal.mem_iff]
          have he : shiftDownClause CNF.Clause.empty = CNF.Clause.empty :=
            CNF.Clause.ext (by simp [shiftDownClause, CNF.Clause.literals_ofLiterals])
          simp only [nvM6EmptyClCnf, shiftDownCnf, Array.mem_map]
          exact ⟨CNF.Clause.empty, by simp [CNF.empty, CNF.add], he⟩⟩
      inconsistent_sound := fun _ => unsat_of_entails_nil (entails_mem_cnfOfClauses (by simp))
      arena := ⟨Or.inl rfl,
        (fun _ hr => by rw [har0] at hr; cases hr),
        (fun _ hr _ => by rw [har0] at hr; cases hr),
        (fun _ hr _ _ _ => by rw [har0] at hr; cases hr),
        (fun _ hr _ => by rw [har0] at hr; cases hr)⟩
      watches := by
        simp only [ModeWatchesInv, show nvM6InconsHdr.dense_mode = 0#64 from rfl, ↓reduceIte]
        exact nv_zero_watches_ok rfl rfl rfl
      cur_level_le := by decide
      trail_lits_lt := fun _ hi => by rw [hte] at hi; omega
      trail_vars_nodup := fun _ _ hi _ _ => by rw [hte] at hi; omega
      vals_domain := fun l hl => by
        have hl4 : l < 4 := by simpa [show nvM6InconsHdr.cur_vars.toNat = 2 from rfl] using hl
        rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3) with rfl | rfl | rfl | rfl <;> decide
      vals_neg_iff := fun l hl => by
        have hl4 : l < 4 := by simpa [show nvM6InconsHdr.cur_vars.toNat = 2 from rfl] using hl
        rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3) with rfl | rfl | rfl | rfl <;> decide
      trail_vals_true := fun _ hi => by rw [hte] at hi; omega
      vals_pos_on_trail := fun l hl hv => by
        have hl4 : l < 4 := by simpa [show nvM6InconsHdr.cur_vars.toNat = 2 from rfl] using hl
        rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3) with rfl | rfl | rfl | rfl <;> cases hv
      vals_lvl_le := fun l hl hv => by
        have hl4 : l < 4 := by simpa [show nvM6InconsHdr.cur_vars.toNat = 2 from rfl] using hl
        rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3) with rfl | rfl | rfl | rfl <;> cases hv
      dec_earliest := fun _ _ _ hj _ _ => by rw [hte] at hj; omega
      levels_inhabited := fun _ _ h2 => by rw [hcl] at h2; omega
      vals_level0_sound := fun l hl hv => by
        have hl4 : l < 4 := by simpa [show nvM6InconsHdr.cur_vars.toNat = 2 from rfl] using hl
        rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3) with rfl | rfl | rfl | rfl <;> cases hv
      trail_pos_inv := fun _ hi => by rw [hte] at hi; omega
      vals_level0_rsn_none := fun l hl hv => by
        have hl4 : l < 4 := by simpa [show nvM6InconsHdr.cur_vars.toNat = 2 from rfl] using hl
        rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3) with rfl | rfl | rfl | rfl <;> cases hv
      frame_trail_lt := fun L hL => by
        rw [hcl] at hL; obtain rfl : L = 0 := (by omega); rw [hte, hft]; decide
      frame_trail_mono := fun L1 L2 _ hL2 => by
        rw [hcl] at hL2; obtain rfl : L1 = 0 := (by omega); obtain rfl : L2 = 0 := (by omega)
        exact Nat.le_refl _
      frame_trail_before_lt := fun _ _ h2 => by rw [hcl] at h2; omega
      reason_inv := fun _ hi _ => by rw [hte] at hi; omega
      reason_lit_mem := fun _ hi _ => by rw [hte] at hi; omega
      srch_ok := fun _ hr => by rw [har0] at hr; cases hr }

private theorem exportBinSliceClauses_len2 (wstk : List (BitVec 32)) (l0 p : Nat) :
    ∀ fuel cl, cl ∈ exportBinSliceClauses wstk l0 p fuel → cl.length = 2
  | 0, _, h => by rw [exportBinSliceClauses.eq_1] at h; cases h
  | f + 1, _, h => by
    rw [exportBinSliceClauses.eq_def] at h; dsimp only at h
    split at h
    · split at h
      · rcases List.mem_cons.mp h with rfl | hrest
        · rfl
        · exact exportBinSliceClauses_len2 wstk l0 (p + 1) f _ hrest
      · exact exportBinSliceClauses_len2 wstk l0 (p + 1) f _ h
    · cases f with
      | zero => cases h
      | succ f' => exact exportBinSliceClauses_len2 wstk l0 (p + 2) f' _ h

private theorem nv2_exportStateBytes_bounds {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals}
    (hb : DenseHdrBounds h) (htrl : vs.trail.length = h.max_vars.toNat)
    (har_len : vs.arena.length = h.arena_cap.toNat) (hw : CoreWitnessInv F0 F_cur h vs)
    (hl0 : h.cur_level = 0#64) (hcv : h.cur_vars = 2#64) (hinc : h.inconsistent = 0#64)
    (harl : h.arena_len = 0#64) (hwln : h.wlen = 1#64) :
    exportStateMv h < dimacsBound ∧ (exportStateClauses h vs).length < dimacsBound ∧
      (exportStateBytes h vs).length ≤ 64 := by
  have hcv_n : h.cur_vars.toNat = 2 := by rw [hcv]; rfl
  have harl_n : h.arena_len.toNat = 0 := by rw [harl]; rfl
  have hwl_n : h.wlen.toNat = 1 := by rw [hwln]; rfl
  have hmv_eq : exportStateMv h = 2 := by simp [exportStateMv, hinc, hcv_n]
  have htr_len : (exportTrailUnitClauses h vs).length ≤ 2 := by
    rw [exportTrailUnitClauses_length hb htrl]; have := hb.trail_end_le; rw [hcv_n] at this; omega
  have hbin_len : (exportBinClauses h vs).length ≤ 1 := by
    have := (exportBinClauses_props hb hw.watches).1; omega
  have har_nil : exportArenaClauses h vs = [] := by
    have h0 := (exportArenaClauses_props hb har_len hw.arena).1; rw [harl_n] at h0
    exact List.length_eq_zero_iff.mp (by omega)
  have hcl_eq : exportStateClauses h vs =
      exportTrailUnitClauses h vs ++ exportBinClauses h vs := by
    simp [exportStateClauses, hinc, har_nil]
  have hcl_lt : (exportStateClauses h vs).length < dimacsBound := by
    rw [hcl_eq, List.length_append]; unfold dimacsBound; omega
  have hmv_lt : exportStateMv h < dimacsBound := by rw [hmv_eq]; unfold dimacsBound; omega
  have hlit_le : ∀ l, l < 4 → (emitDimacsLitBytes l).length ≤ 3 := fun l hl => by
    rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3) with rfl | rfl | rfl | rfl <;> decide
  have hcl_le : ∀ cl : List Nat, (∀ l ∈ cl, l < 4) →
      (emitDimacsClauseBytes cl).length ≤ 3 * cl.length + 2 := by
    intro cl hls; unfold emitDimacsClauseBytes
    induction cl with
    | nil => simp
    | cons l rest ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
      have hl3 := hlit_le l (hls l List.mem_cons_self)
      have ihr := ih (fun x hx => hls x (List.mem_cons_of_mem _ hx))
      simp only [List.length_nil] at ihr ⊢; omega
  have hsum_le : ∀ (bound : Nat) (cs : List (List Nat)),
      (∀ cl ∈ cs, (emitDimacsClauseBytes cl).length ≤ bound) →
      (cs.flatMap emitDimacsClauseBytes).length ≤ bound * cs.length := by
    intro bound cs hcs
    induction cs with
    | nil => simp
    | cons c rest ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      have h1 := hcs c List.mem_cons_self
      have h2 := ih (fun x hx => hcs x (List.mem_cons_of_mem _ hx))
      rw [Nat.mul_succ]; omega
  have htr_bytes : ((exportTrailUnitClauses h vs).flatMap emitDimacsClauseBytes).length ≤ 10 := by
    have h1 := hsum_le 5 (exportTrailUnitClauses h vs) fun cl hcl => by
      have hlen1 : cl.length = 1 := by
        unfold exportTrailUnitClauses at hcl; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hcl; rfl
      have h2 := hcl_le cl (fun l hl => by
        have := (exportTrailUnitClauses_sound hb htrl hw hl0 cl hcl).1 l hl; omega)
      omega
    omega
  have hbin_bytes : ((exportBinClauses h vs).flatMap emitDimacsClauseBytes).length ≤ 8 := by
    have h1 := hsum_le 8 (exportBinClauses h vs) fun cl hcl => by
      have hlen2 : cl.length = 2 := by
        unfold exportBinClauses at hcl; obtain ⟨_, _, hm⟩ := List.mem_flatMap.mp hcl
        exact exportBinSliceClauses_len2 _ _ _ _ _ hm
      have h2 := hcl_le cl (fun l hl => by
        have := ((exportBinClauses_props hb hw.watches).2.2 cl hcl).1 l hl; omega)
      omega
    omega
  have hhdr_len :
      (emitDimacsHdrBytes (exportStateMv h) (exportStateClauses h vs).length).length ≤ 10 := by
    unfold emitDimacsHdrBytes dimacsHeaderPrefix
    rw [natToBytes_of_lt_10 (by omega),
      natToBytes_of_lt_10 (by rw [hcl_eq, List.length_append]; omega)]
    simp
  refine ⟨hmv_lt, hcl_lt, ?_⟩
  unfold exportStateBytes emitDimacsBytes
  rw [hcl_eq, List.length_append, List.flatMap_append, List.length_append, List.length_append]
  rw [hcl_eq, List.length_append] at hhdr_len
  omega

/-! ## 3. Deterministic Witness Environments & `FrameCalc` Non-Vacuity Proofs (`<= std3`) -/

private noncomputable def mkWitnessPreEnv (code : BitVec 64) (h : FullHdr) (vs : ArrVals) : Env :=
  fun f as rs xs m Q X =>
    if heq : f = "kissat_preprocess" ∧ as = [i64] ∧ rs = [i64] then
      specCast heq.2.1 heq.2.2 (fun (h_arg, ()) m0 Q0 _ =>
        ∃ R0 : Mem 64 → Prop, h_arg = nvM6SatHp ∧
          (SearchPrepMem nvM6SatHp h nvM6ExtInitWords vs ⋆ R0) m0 ∧
          Q0 (code, ()) m0) xs m Q X
    else exportCnfEntryEnv f as rs xs m Q X

noncomputable def mkWitnessEnv (code : BitVec 64) (cnfBs : List UInt8)
    (h : FullHdr) (vs : ArrVals) : Env :=
  fun f as rs xs m Q X =>
    if heq : f = "kissat_parse_dimacs_body_impl" ∧ as = [i64, i64] ∧ rs = [i64] then
      specCast heq.2.1 heq.2.2 (fun (h_arg, cend, ()) m0 Q0 _ =>
        ∃ R0 : Mem 64 → Prop, h_arg = nvM6SatHp ∧
          cend = nvM6CnfPtr + BitVec.ofNat 64 cnfBs.length ∧
          (bytes nvM6CnfPtr cnfBs ⋆ Eq (h.At nvM6SatHp) ⋆
            ArrSet h preprocessArrs vs ⋆ R0) m0 ∧
          Q0 (1#64, ()) m0) xs m Q X
    else mkWitnessPreEnv code h vs f as rs xs m Q X

private theorem mkWitnessEnv_parse (code : BitVec 64) (cnfBs : List UInt8)
    (h : FullHdr) (vs : ArrVals) :
    mkWitnessEnv code cnfBs h vs "kissat_parse_dimacs_body_impl" [i64, i64] [i64] =
      (fun (h_arg, cend, ()) m0 Q0 _ =>
        ∃ R0 : Mem 64 → Prop, h_arg = nvM6SatHp ∧
          cend = nvM6CnfPtr + BitVec.ofNat 64 cnfBs.length ∧
          (bytes nvM6CnfPtr cnfBs ⋆ Eq (h.At nvM6SatHp) ⋆
            ArrSet h preprocessArrs vs ⋆ R0) m0 ∧
          Q0 (1#64, ()) m0) := by
  funext ⟨_, _, _⟩ m Q X; simp [mkWitnessEnv, specCast]

private theorem mkWitnessEnv_pre (code : BitVec 64) (cnfBs : List UInt8)
    (h : FullHdr) (vs : ArrVals) :
    mkWitnessEnv code cnfBs h vs "kissat_preprocess" [i64] [i64] =
      (fun (h_arg, ()) m0 Q0 _ =>
        ∃ R0 : Mem 64 → Prop, h_arg = nvM6SatHp ∧
          (SearchPrepMem nvM6SatHp h nvM6ExtInitWords vs ⋆ R0) m0 ∧
          Q0 (code, ()) m0) := by
  funext ⟨_, _⟩ m Q X; simp [mkWitnessEnv, mkWitnessPreEnv, specCast]

private theorem mkWitnessEnv_triv (code : BitVec 64) (cnfBs : List UInt8)
    (h : FullHdr) (vs : ArrVals) :
    mkWitnessEnv code cnfBs h vs "kissat_emit_trivial_cnf_bytes" [i64, i64, i64, i64] [i64] =
      exportCnfEntryEnv "kissat_emit_trivial_cnf_bytes" [i64, i64, i64, i64] [i64] := by
  funext a m Q X; simp [mkWitnessEnv, mkWitnessPreEnv]

private theorem mkWitnessEnv_cnf_bytes (code : BitVec 64) (cnfBs : List UInt8)
    (h : FullHdr) (vs : ArrVals) :
    mkWitnessEnv code cnfBs h vs "kissat_export_cnf_bytes" [i64, i64, i64, i64] [i64] =
      exportCnfEntryEnv "kissat_export_cnf_bytes" [i64, i64, i64, i64] [i64] := by
  funext a m Q X; simp [mkWitnessEnv, mkWitnessPreEnv]

private theorem nvM6SatCnf_varsPos : CnfVarsPos nvM6SatCnf := by
  intro cl hcl lit hlit
  rw [CNF.Internal.mem_iff] at hcl
  have h1 : cl ∈ ([CNF.Clause.ofLiterals [(1, true), (2, true)]] : List (CNF.Clause Nat)) := by
    simpa [nvM6SatCnf, CNF.empty, CNF.add] using hcl
  rcases List.mem_singleton.mp h1 with rfl
  rw [CNF.Clause.literals_ofLiterals] at hlit
  rcases List.mem_cons.mp hlit with rfl | h2
  · decide
  · rcases List.mem_singleton.mp h2 with rfl; decide

/-- Shared `FrameCalc` `C0Stepper` prefix driver for `kissat_simplify_export_loaded_body`
through `kissat_parse_dimacs_body_impl`, `outDesc` loads, and `kissat_preprocess` (`code`). -/
private theorem nv_loaded_after_pre {code : BitVec 64} {cnfBs : List UInt8}
    {h : FullHdr} {vs : ArrVals} {m0 : Mem 64} {Q : Post [i64]}
    (hm0 : (bytes nvM6CnfPtr cnfBs ⋆ SearchPrepMem nvM6SatHp h nvM6ExtInitWords vs ⋆
      exportOutMem nvOutDescPtr nvOutBufPtr 64#64 99#64 ⋆ bytes nvOutBufPtr (List.replicate 64 0) ⋆
      nvSatPad ⋆ region (nvM6SatWorkPtr + BitVec.ofNat 64 nvM6WorkLen) 4080) m0)
    (hstep :
      (code = 10#64 →
        ∀ Q' : Post [i64],
          (∀ p m3, Q p m3 → Q' p m3) →
          exportCnfEntryEnv "kissat_emit_trivial_cnf_bytes" [i64, i64, i64, i64] [i64]
            (nvOutBufPtr, 64#64, nvOutDescPtr + 16#64, 0#64, ()) m0 Q'
            (fun _ _ _ _ => False)) ∧
      (code = 1#64 →
        ∀ Q' : Post [i64],
          (∀ p m3,
            p.1 ≠ 0#64 →
            ∀ (h3 : FullHdr) (R3 : Mem 64 → Prop),
              (Eq (h3.At nvM6SatHp) ⋆ R3) m3 →
              (if h3.inconsistent != 0#64 then Q (20#64, ()) m3 else Q (1#64, ()) m3) →
              Q' p m3) →
          exportCnfEntryEnv "kissat_export_cnf_bytes" [i64, i64, i64, i64] [i64]
            (nvM6SatHp, nvOutBufPtr, 64#64, nvOutDescPtr + 16#64, ()) m0 Q'
            (fun _ _ _ _ => False)))
    (hcode : code = 1#64 ∨ code = 10#64) :
    Func.wp (mkWitnessEnv code cnfBs h vs) kissat_simplify_export_loaded_body
      (nvM6SatHp, nvM6CnfPtr + BitVec.ofNat 64 cnfBs.length, nvOutDescPtr, ()) m0
      Q (fun _ _ _ _ => False) := by
  unfold Func.wp kissat_simplify_export_loaded_body; dsimp only
  have hm0' : (bytes nvM6CnfPtr cnfBs ⋆ Eq (h.At nvM6SatHp) ⋆ ArrSet h preprocessArrs vs ⋆
      (swpSchedRegion h ⋆ array64 (nvM6SatHp - 2304#64) nvM6ExtInitWords ⋆
        exportOutMem nvOutDescPtr nvOutBufPtr 64#64 99#64 ⋆
        bytes nvOutBufPtr (List.replicate 64 0) ⋆
        nvSatPad ⋆ region (nvM6SatWorkPtr + BitVec.ofNat 64 nvM6WorkLen) 4080)) m0 := by
    fperm [SearchPrepMem] hm0
  refine wp_call_of_spec _ _ ?_
  rw [mkWitnessEnv_parse]
  refine ⟨_, rfl, rfl, hm0', ?_⟩
  have hld_ptr : loadVal m0 i64 nvOutDescPtr = some nvOutBufPtr :=
    loadVal_cell64 (R := bytes nvM6CnfPtr cnfBs ⋆
      SearchPrepMem nvM6SatHp h nvM6ExtInitWords vs ⋆
      cell64 (nvOutDescPtr + 8#64) 64#64 ⋆ cell64 (nvOutDescPtr + 16#64) 99#64 ⋆
      bytes nvOutBufPtr (List.replicate 64 0) ⋆
      nvSatPad ⋆ region (nvM6SatWorkPtr + BitVec.ofNat 64 nvM6WorkLen) 4080)
      (by fperm [exportOutMem] hm0)
  have hld_cap : loadVal m0 i64 (nvOutDescPtr + 8#64) = some 64#64 :=
    loadVal_cell64 (R := bytes nvM6CnfPtr cnfBs ⋆
      SearchPrepMem nvM6SatHp h nvM6ExtInitWords vs ⋆
      cell64 nvOutDescPtr nvOutBufPtr ⋆ cell64 (nvOutDescPtr + 16#64) 99#64 ⋆
      bytes nvOutBufPtr (List.replicate 64 0) ⋆
      nvSatPad ⋆ region (nvM6SatWorkPtr + BitVec.ofNat 64 nvM6WorkLen) 4080)
      (by fperm [exportOutMem] hm0)
  sym =>
    fsteps_nogrp
    ftactic => refine FC.C0Stepper.wp_load_of _ _ _ _ _ _ _ _ hld_ptr ?_
    fsteps_nogrp
    ftactic => refine FC.C0Stepper.wp_load_of _ _ _ _ _ _ _ _ hld_cap ?_
    fsteps_nogrp
    ftactic =>
      refine wp_call_of_spec _ _ ?_
      rw [mkWitnessEnv_pre]
      refine ⟨bytes nvM6CnfPtr cnfBs ⋆ exportOutMem nvOutDescPtr nvOutBufPtr 64#64 99#64 ⋆
          bytes nvOutBufPtr (List.replicate 64 0) ⋆
          nvSatPad ⋆ region (nvM6SatWorkPtr + BitVec.ofNat 64 nvM6WorkLen) 4080,
        rfl, by fperm hm0, ?_⟩
      rcases hcode with rfl | rfl
      · sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_call_of_spec _ _ ?_
            rw [mkWitnessEnv_cnf_bytes]
            refine hstep.2 rfl _ (fun p m3 hp_ne h3 R3 hm3_f hq3 => ?_)
          fsteps_nogrp
          · tactic =>
              simp only [show (h3.inconsistent != 0#64) = true from
                bne_iff_ne.mpr (by assumption), ↓reduceIte] at hq3
              exact hq3
          · tactic =>
              simp only [show (h3.inconsistent != 0#64) = false from by
                rw [show h3.inconsistent = 0#64 from by assumption]; rfl,
                Bool.false_eq_true, ↓reduceIte] at hq3
              exact hq3
      · sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_call_of_spec _ _ ?_
            rw [mkWitnessEnv_triv]
            refine hstep.1 rfl _ (fun p m3 hq3 => ?_)
          fsteps_nogrp
          tactic => exact hq3

private theorem nv_loaded_export_branch {cnfBs : List UInt8}
    {h : FullHdr} {vs : ArrVals} {m0 : Mem 64} {Q : Post [i64]}
    (hm0 : (bytes nvM6CnfPtr cnfBs ⋆ SearchPrepMem nvM6SatHp h nvM6ExtInitWords vs ⋆
      exportOutMem nvOutDescPtr nvOutBufPtr 64#64 99#64 ⋆ bytes nvOutBufPtr (List.replicate 64 0) ⋆
      nvSatPad ⋆ region (nvM6SatWorkPtr + BitVec.ofNat 64 nvM6WorkLen) 4080) m0)
    (hexp : ∀ Q' : Post [i64],
      (∀ p m3,
        p.1 ≠ 0#64 →
        ∀ (h3 : FullHdr) (R3 : Mem 64 → Prop),
          (Eq (h3.At nvM6SatHp) ⋆ R3) m3 →
          (if h3.inconsistent != 0#64 then Q (20#64, ()) m3 else Q (1#64, ()) m3) →
          Q' p m3) →
      exportCnfEntryEnv "kissat_export_cnf_bytes" [i64, i64, i64, i64] [i64]
        (nvM6SatHp, nvOutBufPtr, 64#64, nvOutDescPtr + 16#64, ()) m0 Q'
        (fun _ _ _ _ => False)) :
    Func.wp (mkWitnessEnv 1#64 cnfBs h vs) kissat_simplify_export_loaded_body
      (nvM6SatHp, nvM6CnfPtr + BitVec.ofNat 64 cnfBs.length, nvOutDescPtr, ()) m0
      Q (fun _ _ _ _ => False) :=
  nv_loaded_after_pre hm0 (hstep := ⟨(fun h => by cases h), fun _ => hexp⟩) (Or.inl rfl)

/-- Concrete Witness 3 (`XPost := False`, `<= std3`): `kissat_simplify_export_loaded` on
`nvExportUnitMem` (`nvM6UnitHdr`/`nvM6UnitVs` on `"p cnf 2 1\n1 2 0\n"`) deterministically runs REAL
`kissat_export_cnf_bytes` (`exportCnfEntryEnv`), returning **`r = 1#64`**, writing
`0 < written ≤ 64` valid simplified DIMACS bytes parsing back to `some cnfOut`
(`cnfOut.Unsat → nvM6SatCnf.Unsat`). -/
theorem export_entry_unit_unknown_nv :
    Func.wp (mkWitnessEnv 1#64 nvM6SatBytes nvM6UnitHdr nvM6UnitVs)
      kissat_simplify_export_loaded_body
      (nvM6SatHp, nvM6CnfPtr + BitVec.ofNat 64 nvM6SatBytes.length, nvOutDescPtr, ())
      nvExportUnitMem
      (fun (r, ()) m' =>
        ∃ (h' : FullHdr) (vs' : ArrVals) (outBytes : List UInt8) (written : Nat)
          (cnfOut : CNF Nat),
          r = 1#64 ∧ 0 < written ∧ written ≤ 64 ∧ outBytes.length = written ∧
          parseDimacs outBytes = some cnfOut ∧ (cnfOut.Unsat → nvM6SatCnf.Unsat) ∧
          (bytes nvM6CnfPtr nvM6SatBytes ⋆
            SearchPrepMem nvM6SatHp h' nvM6ExtInitWords vs' ⋆
            exportOutMem nvOutDescPtr nvOutBufPtr 64#64 (BitVec.ofNat 64 written) ⋆
            bytes nvOutBufPtr (outBytes ++ List.replicate (64 - written) 0) ⋆
            nvSatPad ⋆
            region (nvM6SatWorkPtr + BitVec.ofNat 64 nvM6WorkLen) 4080) m')
      (fun _ _ _ _ => False) := by
  refine nv_loaded_export_branch nvExportUnitMem_sep fun Q' hQ' => ?_
  refine exportCnfEntryEnv_cnf_bytes _ _ _ _ ?_
  have hm2 : (Eq (nvM6UnitHdr.At nvM6SatHp) ⋆ ArrSet nvM6UnitHdr preprocessArrs nvM6UnitVs ⋆
      bytes nvOutBufPtr (List.replicate 64 0) ⋆ cell64 (nvOutDescPtr + 16#64) 99#64 ⋆
      (swpSchedRegion nvM6UnitHdr ⋆ bytes nvM6CnfPtr nvM6SatBytes ⋆
        array64 (nvM6SatHp - 2304#64) nvM6ExtInitWords ⋆
        cell64 nvOutDescPtr nvOutBufPtr ⋆ cell64 (nvOutDescPtr + 8#64) 64#64 ⋆
        nvSatPad ⋆ region (nvM6SatWorkPtr + BitVec.ofNat 64 nvM6WorkLen) 4080))
      nvExportUnitMem := by
    fperm [SearchPrepMem, exportOutMem] nvExportUnitMem_sep
  refine ⟨nvM6SatHp, shiftDownCnf nvM6SatCnf, [[0]], nvM6UnitHdr, nvM6UnitVs, nvOutBufPtr,
    nvOutDescPtr + 16#64, 99#64, List.replicate 64 0, _, rfl, by decide,
    nvM6Unit_denseBounds, nvM6Unit_arrLens, nvM6Unit_witnessInv, hm2,
    fun ok h3 vs3 outBytes written m3 hcfg3 hb3 hlen3 hw3 hl03 _ hcv3 hinc3 hal3 hwl3 _
      _ _ _ hok _ hok0 hok1 => ?_⟩
  have htrl3 : vs3.trail.length = h3.max_vars.toNat := hlen3 .trail (by decide)
  have har_len3 : vs3.arena.length = h3.arena_cap.toNat := hlen3 .arena (by decide)
  have hcv2 : h3.cur_vars = 2#64 := by rw [hcv3]; rfl
  have hinc0 : h3.inconsistent = 0#64 := by rw [hinc3]; rfl
  have harl0 : h3.arena_len = 0#64 := by rw [hal3]; rfl
  have hwln1 : h3.wlen = 1#64 := by rw [hwl3]; rfl
  have ⟨hmv_lt, hcl_lt, hbs_le⟩ :=
    nv2_exportStateBytes_bounds hb3 htrl3 har_len3 hw3 hl03 hcv2 hinc0 harl0 hwln1
  have hok_ne : ok ≠ 0#64 := by
    intro h0
    have ⟨_, hbd, _⟩ := hok0 h0
    have ⟨hweq, hlt64⟩ := hbd hmv_lt hcl_lt
    simp only [List.length_replicate] at hlt64; omega
  have hok1' : ok = 1#64 := hok.elim (fun h0 => absurd h0 hok_ne) id
  obtain ⟨hout_eq, hwr_eq, hwr_le, ⟨cnfOut, hpOut, _, huOut⟩, hm3⟩ := hok1 hok1'
  have hwr_pos : 0 < written := by rw [hwr_eq, hout_eq]; exact exportStateBytes_len_pos h3 vs3
  have hwr_le64 : written ≤ 64 := by simpa using hwr_le
  have hu_dim : cnfOut.Unsat → nvM6SatCnf.Unsat :=
    fun hu => shiftDownCnf_unsat nvM6SatCnf_varsPos (huOut hu)
  have hm3_m6 : (bytes nvM6CnfPtr nvM6SatBytes ⋆
      SearchPrepMem nvM6SatHp h3 nvM6ExtInitWords vs3 ⋆
      exportOutMem nvOutDescPtr nvOutBufPtr 64#64 (BitVec.ofNat 64 written) ⋆
      bytes nvOutBufPtr (outBytes ++ List.replicate (64 - written) 0) ⋆
      nvSatPad ⋆ region (nvM6SatWorkPtr + BitVec.ofNat 64 nvM6WorkLen) 4080) m3 := by
    rw [List.drop_replicate] at hm3
    dsimp only [SearchPrepMem]; rw [swpSchedRegion_cfgEq hcfg3]
    fperm [exportOutMem] hm3
  have hm3_hdr : (Eq (h3.At nvM6SatHp) ⋆
      (ArrSet h3 preprocessArrs vs3 ⋆
        bytes nvOutBufPtr (outBytes ++ (List.replicate 64 (0 : UInt8)).drop written) ⋆
        cell64 (nvOutDescPtr + 16#64) (BitVec.ofNat 64 written) ⋆
        swpSchedRegion nvM6UnitHdr ⋆ bytes nvM6CnfPtr nvM6SatBytes ⋆
        array64 (nvM6SatHp - 2304#64) nvM6ExtInitWords ⋆
        cell64 nvOutDescPtr nvOutBufPtr ⋆ cell64 (nvOutDescPtr + 8#64) 64#64 ⋆
        nvSatPad ⋆ region (nvM6SatWorkPtr + BitVec.ofNat 64 nvM6WorkLen) 4080)) m3 := by
    fperm hm3
  refine hQ' (ok, ()) m3 hok_ne h3 _ hm3_hdr ?_
  rw [hinc0]; dsimp only
  exact ⟨h3, vs3, outBytes, written, cnfOut, rfl, hwr_pos, hwr_le64, hwr_eq.symm, hpOut,
    hu_dim, hm3_m6⟩

/-- Concrete Witness 4 (`XPost := False`, `<= std3`): `kissat_simplify_export_loaded` on
`nvExportInconsMem` (`nvM6InconsHdr` with `inconsistent = 1#64` on `pp = 1#64`, `BUG-CROSS-01`)
deterministically returns **`r = 20#64`**, emits `unsatDimacsBytes` (`"p cnf 0 1\n0\n"`, `12 B`),
and certifies `nvM6EmptyClCnf.Unsat`. -/
theorem export_entry_inconsistent_nv :
    Func.wp (mkWitnessEnv 1#64 nvM6EmptyClBytes nvM6InconsHdr nvM6InconsVs)
      kissat_simplify_export_loaded_body
      (nvM6SatHp, nvM6CnfPtr + BitVec.ofNat 64 nvM6EmptyClBytes.length, nvOutDescPtr, ())
      nvExportInconsMem
      (fun (r, ()) m' =>
        ∃ (h' : FullHdr) (vs' : ArrVals),
          r = 20#64 ∧ nvM6EmptyClCnf.Unsat ∧
          (bytes nvM6CnfPtr nvM6EmptyClBytes ⋆
            SearchPrepMem nvM6SatHp h' nvM6ExtInitWords vs' ⋆
            exportOutMem nvOutDescPtr nvOutBufPtr 64#64 12#64 ⋆
            bytes nvOutBufPtr (unsatDimacsBytes ++ List.replicate 52 0) ⋆
            nvSatPad ⋆
            region (nvM6SatWorkPtr + BitVec.ofNat 64 nvM6WorkLen) 4080) m')
      (fun _ _ _ _ => False) := by
  refine nv_loaded_export_branch nvExportInconsMem_sep fun Q' hQ' => ?_
  refine exportCnfEntryEnv_cnf_bytes _ _ _ _ ?_
  have hm2 : (Eq (nvM6InconsHdr.At nvM6SatHp) ⋆ ArrSet nvM6InconsHdr preprocessArrs nvM6InconsVs ⋆
      bytes nvOutBufPtr (List.replicate 64 0) ⋆ cell64 (nvOutDescPtr + 16#64) 99#64 ⋆
      (swpSchedRegion nvM6InconsHdr ⋆ bytes nvM6CnfPtr nvM6EmptyClBytes ⋆
        array64 (nvM6SatHp - 2304#64) nvM6ExtInitWords ⋆
        cell64 nvOutDescPtr nvOutBufPtr ⋆ cell64 (nvOutDescPtr + 8#64) 64#64 ⋆
        nvSatPad ⋆ region (nvM6SatWorkPtr + BitVec.ofNat 64 nvM6WorkLen) 4080))
      nvExportInconsMem := by
    fperm [SearchPrepMem, exportOutMem] nvExportInconsMem_sep
  refine ⟨nvM6SatHp, shiftDownCnf nvM6EmptyClCnf, [[]], nvM6InconsHdr, nvM6InconsVs, nvOutBufPtr,
    nvOutDescPtr + 16#64, 99#64, List.replicate 64 0, _, rfl, by decide,
    nvM6Incons_denseBounds, nvM6Incons_arrLens, nvM6Incons_witnessInv, hm2,
    fun ok h3 vs3 outBytes written m3 hcfg3 _ _ _ _ _ _ hinc3 _ _ _ _ _ _ hok _ hok0 hok1 => ?_⟩
  have hinc1 : h3.inconsistent = 1#64 := by rw [hinc3]; rfl
  have hinc_ne : h3.inconsistent ≠ 0#64 := by rw [hinc1]; decide
  have hbs : exportStateBytes h3 vs3 = unsatDimacsBytes := exportStateBytes_inconsistent_eq hinc_ne
  have hok_ne : ok ≠ 0#64 := by
    intro h0
    have ⟨_, hbd, _⟩ := hok0 h0
    have hmv0 : exportStateMv h3 < dimacsBound := by simp [exportStateMv, hinc_ne, dimacsBound]
    have hnc1 : (exportStateClauses h3 vs3).length < dimacsBound := by
      simp [exportStateClauses, hinc_ne, dimacsBound]
    have ⟨hweq, hlt64⟩ := hbd hmv0 hnc1
    rw [hbs, unsatDimacsBytes_len] at hweq
    simp only [List.length_replicate] at hlt64; omega
  have hok1' : ok = 1#64 := hok.elim (fun h0 => absurd h0 hok_ne) id
  obtain ⟨hout_eq, hwr_eq, _, _, hm3⟩ := hok1 hok1'
  have h12 : written = 12 := by rw [hwr_eq, hout_eq, hbs, unsatDimacsBytes_len]
  have hm3_m6 : (bytes nvM6CnfPtr nvM6EmptyClBytes ⋆
      SearchPrepMem nvM6SatHp h3 nvM6ExtInitWords vs3 ⋆
      exportOutMem nvOutDescPtr nvOutBufPtr 64#64 12#64 ⋆
      bytes nvOutBufPtr (unsatDimacsBytes ++ List.replicate 52 0) ⋆
      nvSatPad ⋆ region (nvM6SatWorkPtr + BitVec.ofNat 64 nvM6WorkLen) 4080) m3 := by
    rw [h12, hout_eq, hbs, List.drop_replicate] at hm3
    dsimp only [SearchPrepMem]; rw [swpSchedRegion_cfgEq hcfg3]
    fperm [exportOutMem] hm3
  have hm3_hdr : (Eq (h3.At nvM6SatHp) ⋆
      (ArrSet h3 preprocessArrs vs3 ⋆
        bytes nvOutBufPtr (outBytes ++ (List.replicate 64 (0 : UInt8)).drop written) ⋆
        cell64 (nvOutDescPtr + 16#64) (BitVec.ofNat 64 written) ⋆
        swpSchedRegion nvM6InconsHdr ⋆ bytes nvM6CnfPtr nvM6EmptyClBytes ⋆
        array64 (nvM6SatHp - 2304#64) nvM6ExtInitWords ⋆
        cell64 nvOutDescPtr nvOutBufPtr ⋆ cell64 (nvOutDescPtr + 8#64) 64#64 ⋆
        nvSatPad ⋆ region (nvM6SatWorkPtr + BitVec.ofNat 64 nvM6WorkLen) 4080)) m3 := by
    fperm hm3
  refine hQ' (ok, ()) m3 hok_ne h3 _ hm3_hdr ?_
  rw [hinc1]; dsimp only
  exact ⟨h3, vs3, rfl, nvM6EmptyClCnf_unsat, hm3_m6⟩

/-- Concrete Witness 5 (`XPost := False`, `<= std3`): `kissat_simplify_export_loaded` on
`nvExportSatLoadedMem` (`nvM6SatHdr`/`nvM6SatVs` with `pp = 10#64`) deterministically returns
**`r = 10#64`**, emits `satEmptyDimacsBytes` (`"p cnf 0 0\n"`, `10 B`), parses back to
`some CNF.empty`, and certifies `¬ nvM6SatCnf.Unsat`. -/
theorem export_entry_sat_nv :
    Func.wp (mkWitnessEnv 10#64 nvM6SatBytes nvM6SatHdr nvM6SatVs)
      kissat_simplify_export_loaded_body
      (nvM6SatHp, nvM6CnfPtr + BitVec.ofNat 64 nvM6SatBytes.length, nvOutDescPtr, ())
      nvExportSatLoadedMem
      (fun (r, ()) m' =>
        r = 10#64 ∧ ¬ nvM6SatCnf.Unsat ∧
        (∃ cnfOut : CNF Nat, parseDimacs satEmptyDimacsBytes = some cnfOut ∧
          (cnfOut.Unsat → nvM6SatCnf.Unsat)) ∧
        (bytes nvM6CnfPtr nvM6SatBytes ⋆
          SearchPrepMem nvM6SatHp nvM6SatHdr nvM6ExtInitWords nvM6SatVs ⋆
          exportOutMem nvOutDescPtr nvOutBufPtr 64#64 10#64 ⋆
          bytes nvOutBufPtr (satEmptyDimacsBytes ++ List.replicate 54 0) ⋆
          nvSatPad ⋆
          region (nvM6SatWorkPtr + BitVec.ofNat 64 nvM6WorkLen) 4080) m')
      (fun _ _ _ _ => False) := by
  refine nv_loaded_after_pre nvExportSatMem_sep
    (hstep := ⟨(fun _ Q' hQ' => ?_), fun h => by cases h⟩) (Or.inr rfl)
  refine exportCnfEntryEnv_triv _ _ _ _ ?_
  have hm2_tr :
      (bytes nvOutBufPtr (List.replicate 64 0) ⋆ cell64 (nvOutDescPtr + 16#64) 99#64 ⋆
        (bytes nvM6CnfPtr nvM6SatBytes ⋆
          SearchPrepMem nvM6SatHp nvM6SatHdr nvM6ExtInitWords nvM6SatVs ⋆
          cell64 nvOutDescPtr nvOutBufPtr ⋆ cell64 (nvOutDescPtr + 8#64) 64#64 ⋆
          nvSatPad ⋆ region (nvM6SatWorkPtr + BitVec.ofNat 64 nvM6WorkLen) 4080))
        nvExportSatLoadedMem := by
    fperm [exportOutMem] nvExportSatMem_sep
  refine ⟨nvOutBufPtr, nvOutDescPtr + 16#64, 99#64, 0#64, List.replicate 64 0, _,
    rfl, by decide, hm2_tr, fun r m3 _ hpos => ?_⟩
  have ⟨hr10, hm3⟩ := hpos (by decide)
  have hr10' : r = 10#64 := by simpa using hr10
  have hm3_m6 : (bytes nvM6CnfPtr nvM6SatBytes ⋆
      SearchPrepMem nvM6SatHp nvM6SatHdr nvM6ExtInitWords nvM6SatVs ⋆
      exportOutMem nvOutDescPtr nvOutBufPtr 64#64 10#64 ⋆
      bytes nvOutBufPtr (satEmptyDimacsBytes ++ List.replicate 54 0) ⋆
      nvSatPad ⋆ region (nvM6SatWorkPtr + BitVec.ofNat 64 nvM6WorkLen) 4080) m3 := by
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, List.drop_replicate,
      show satEmptyDimacsBytes.length = 10 from rfl] at hm3
    fperm [exportOutMem] hm3
  exact hQ' (r, ()) m3 ⟨hr10', nvM6SatCnf_not_unsat, ⟨kissatCnfToDimacs [],
    parseDimacs_satEmptyDimacsBytes, fun hunsat => False.elim <| Bool.false_ne_true
      ((hunsat (fun _ => true)).symm.trans (CNF.eval_empty _))⟩, hm3_m6⟩

end

end LeanQbe.T.Examples.Kissat.ExportCnfEntryProof
