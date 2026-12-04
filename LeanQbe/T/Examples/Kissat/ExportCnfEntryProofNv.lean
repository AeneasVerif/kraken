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
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.C0Step
import LeanQbe.T.Logic.C0HeadStep
import Kraken.Mem
import Kraken.Separation

/-!
# Verified Simplified-CNF Exporter — Shard E3 Concrete `Mem 64` Non-Vacuity (`<= std3`)

Concrete `Mem 64` non-vacuity witnesses (`XPost := False`, `<= std3`) for `ExportCnfEntry`
(`exportCnfEntryEnv`, `0` legacy `Proof.*` imports, `0` `Src.*` imports):
1. `export_entry_unit_unknown_nv`: deterministic `r = 1#64` simplified CNF export through real
   `kissat_export_cnf_bytes` (`exportCnfEntryEnv`) on a unit-clause `(FullHdr, ArrVals)`.
2. `export_entry_inconsistent_nv`: deterministic `r = 20#64` emission of `"p cnf 0 1\n0\n"` when
   `h->inconsistent != 0` on `pp = 1` (`BUG-CROSS-01` fix).
3. `export_entry_sat_nv`: deterministic `r = 10#64` emission of `"p cnf 0 0\n"` (`10 B`)
   on `pp = 10`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.ExportCnfEntryProof

open Std Std.Sat Std.ExtHashMap
open Kraken
open Kraken.Bedrock2.Test
open LeanQbe.T
open LeanQbe.T.ProofUtil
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

/-! ## 1. Pure Separation Byte-Packing Helpers (`<= std3`) -/

private theorem nv_sep_append {P Q : Mem 64 → Prop} {a b : BitVec 64}
    {bs1 bs2 : List UInt8} (hb : b = a + BitVec.ofNat 64 bs1.length)
    (hbd : bs1.length + bs2.length ≤ 2 ^ 64)
    (h1 : P (bs1.At a)) (h2 : Q (bs2.At b)) : (P ⋆ Q) ((bs1 ++ bs2).At a) := by
  have heq : Eq ((bs1 ++ bs2).At a) ((bs1 ++ bs2).At a) := rfl
  rw [eq_append_At a bs1 bs2 hbd, ← hb] at heq
  exact sep_mono (fun _ hx => Eq.mp (congrArg P hx) h1)
    (sep_mono_r (fun _ hx => Eq.mp (congrArg Q hx) h2) heq)

private theorem nv_arr_pad_p {t : Ty} {a : BitVec 64} {xs : List (Val t)}
    (n pad : Nat) (hn : t.bytes * xs.length = n) (hbd : n + pad ≤ 2 ^ 64) :
    (bytesOf xs ++ List.replicate pad 0).length = n + pad ∧
    (array (t := t) a xs ⋆ region (a + BitVec.ofNat 64 n) pad)
      ((bytesOf xs ++ List.replicate pad 0).At a) := by
  refine ⟨by rw [List.length_append, bytesOf_length, List.length_replicate, hn], ?_⟩
  exact nv_sep_append (by rw [bytesOf_length, hn])
    (by rw [bytesOf_length, List.length_replicate]; omega)
    (array_bytes a xs (by omega)) ⟨List.replicate pad 0, List.length_replicate, rfl⟩

private theorem nv_arr_p {t : Ty} {a : BitVec 64} {xs : List (Val t)}
    (n : Nat) (hn : t.bytes * xs.length = n) (hbd : n ≤ 2 ^ 64) :
    (bytesOf xs).length = n ∧ array (t := t) a xs ((bytesOf xs).At a) :=
  ⟨by rw [bytesOf_length, hn], array_bytes a xs (by omega)⟩

private theorem nv_arr64_p {a : BitVec 64} {xs : List (BitVec 64)}
    (n : Nat) (hn : 8 * xs.length = n) (hbd : n ≤ 2 ^ 64) :
    (bytes64 xs).length = n ∧ array64 a xs ((bytes64 xs).At a) :=
  ⟨by rw [bytes64_length, hn], array64_bytes a xs (by omega)⟩

private theorem nv_join_pair {P Q : Mem 64 → Prop} {a b : BitVec 64}
    {bs1 bs2 : List UInt8} {n1 n2 : Nat}
    (h1 : bs1.length = n1 ∧ P (bs1.At a))
    (h2 : bs2.length = n2 ∧ Q (bs2.At b))
    (hb : b = a + BitVec.ofNat 64 n1) (hbd : n1 + n2 ≤ 2 ^ 64) :
    (bs1 ++ bs2).length = n1 + n2 ∧ (P ⋆ Q) ((bs1 ++ bs2).At a) :=
  ⟨by rw [List.length_append, h1.1, h2.1],
    nv_sep_append (h1.1 ▸ hb) (by omega) h1.2 h2.2⟩

private theorem nv_sep_reorg {P Q : Mem 64 → Prop} {bs : List UInt8}
    {a : BitVec 64} {n : Nat}
    (h : bs.length = n ∧ P (bs.At a)) (himp : ∀ m, P m → Q m) :
    bs.length = n ∧ Q (bs.At a) :=
  ⟨h.1, himp _ h.2⟩

/-! ## 2. Concrete `FullHdr` / `ArrVals` Fixture & `KissatExportOut` Layout (`<= std3`) -/

/-- Shared 8-byte aligned `KissatExportOut` descriptor address (`0x4000#64`). -/
@[expose] def nvOutDescPtr : BitVec 64 := 0x4000#64

/-- Shared output buffer base address immediately following `nvOutDescPtr` (`0x4018#64`). -/
@[expose] def nvOutBufPtr : BitVec 64 := 0x4018#64

/-- Concrete CNF pointer (`0x1000#64`) and `8,192 B` workspace length for NV fixtures. -/
@[expose] def nvM6CnfPtr : BitVec 64 := 0x1000#64

/-- Concrete `8,192 B` workspace size. -/
@[expose] def nvM6WorkLen : Nat := 8192

/-- Concrete SAT DIMACS `"p cnf 2 1\n1 2 0\n"` (`(x1 ∨ x2)`, `16` bytes). -/
@[expose] def nvM6SatBytes : List UInt8 :=
  [112, 32, 99, 110, 102, 32, 50, 32, 49, 10, 49, 32, 50, 32, 48, 10]

/-- Parsed `CNF Nat` for `nvM6SatBytes`. -/
@[expose] def nvM6SatCnf : CNF Nat :=
  CNF.empty.add (CNF.Clause.ofLiterals [(1, true), (2, true)])

/-- Concrete workspace base address immediately following `nvM6SatBytes`. -/
@[expose] def nvM6SatWorkPtr : BitVec 64 :=
  nvM6CnfPtr + BitVec.ofNat 64 nvM6SatBytes.length

/-- Concrete aligned `FullHdr *h` pointer `2,304` bytes past `nvM6SatWorkPtr` (`6416#64`). -/
@[expose] def nvM6SatHp : BitVec 64 := 6416#64

/-- Canonical initialized `288`-word `M6HdrExt` header (`m6Magic` at word `0`). -/
@[expose] def nvM6ExtInitWords : List (BitVec 64) :=
  m6Magic :: List.replicate 287 0#64

private theorem nvM6SatCnf_sat : ∃ α, nvM6SatCnf.Sat α := by
  refine ⟨fun v => v == 1, ?_⟩
  rw [nvM6SatCnf, CNF.sat_add]
  refine ⟨?_, CNF.sat_empty⟩
  rw [CNF.Clause.sat_iff_exists_mem_eq]
  exact ⟨(1, true), by rw [← CNF.Clause.mem_literals_iff]; simp, rfl⟩

private theorem nvM6SatCnf_not_unsat : ¬ nvM6SatCnf.Unsat := by
  rw [CNF.unsat_iff_not_sat]
  exact fun h => let ⟨α, hα⟩ := nvM6SatCnf_sat; h α hα

private theorem nvM6ExtInitWords_len : nvM6ExtInitWords.length = 288 := by
  rw [nvM6ExtInitWords, List.length_cons, List.length_replicate]

@[expose] def nvEmptyHdr : FullHdr :=
  ⟨⟨0#64, 0#64, 0#64, 0#64⟩,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- Concrete `FullHdr` for `nvM6SatBytes` (`mv = 2, nc = 1`) at `nvM6SatHp = 6416#64`. -/
@[expose] def nvM6SatHdr : FullHdr :=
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
@[expose] def nvM6SatVs : ArrVals where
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

@[expose] def nvM6SatBlockHdr : List UInt8 :=
  bytes64 [2#64, 1#64, 0#64, 0#64] ++ bytes64 (Proofs.Internal.hdrWords140 nvM6SatHdr)

@[expose] def nvM6SatBlockBytes : List UInt8 :=
  (bytesOf (t := i8) nvM6SatVs.values ++ List.replicate 4 0) ++
  (bytesOf (t := i8) nvM6SatVs.walk_vals ++ List.replicate 4 0) ++
  (bytesOf (t := i8) nvM6SatVs.lit_mark ++ List.replicate 4 0) ++
  (bytesOf (t := i8) nvM6SatVs.mark ++ List.replicate 6 0) ++
  (bytesOf (t := i8) nvM6SatVs.phases ++ List.replicate 6 0) ++
  (bytesOf (t := i8) nvM6SatVs.phases_target ++ List.replicate 6 0) ++
  (bytesOf (t := i8) nvM6SatVs.phases_best ++ List.replicate 6 0) ++
  (bytesOf (t := i8) nvM6SatVs.walk_best ++ List.replicate 6 0)

@[expose] def nvM6SatBlockU32A : List UInt8 :=
  (bytesOf (t := i32) nvM6SatVs.flags ++ List.replicate 8 0) ++
  (bytesOf (t := i32) nvM6SatVs.level ++ List.replicate 8 0) ++
  (bytesOf (t := i32) nvM6SatVs.reason ++ List.replicate 8 0) ++
  (bytesOf (t := i32) nvM6SatVs.trail ++ List.replicate 8 0) ++
  (bytesOf (t := i32) nvM6SatVs.trail_pos ++ List.replicate 8 0)

@[expose] def nvM6SatBlockU32B : List UInt8 :=
  (bytesOf (t := i32) nvM6SatVs.tmp_lits ++ List.replicate 8 0) ++
  (bytesOf (t := i32) nvM6SatVs.heap ++ List.replicate 8 0) ++
  (bytesOf (t := i32) nvM6SatVs.pos ++ List.replicate 8 0) ++
  (bytesOf (t := i32) nvM6SatVs.min_clr ++ List.replicate 8 0) ++
  (bytesOf (t := i32) nvM6SatVs.shrink_stk ++ List.replicate 8 0)

@[expose] def nvM6SatBlockU32C : List UInt8 :=
  (bytesOf (t := i32) nvM6SatVs.q_prev ++ List.replicate 8 0) ++
  (bytesOf (t := i32) nvM6SatVs.q_next ++ List.replicate 8 0) ++
  (bytesOf (t := i32) nvM6SatVs.q_stamp ++ List.replicate 8 0) ++
  (bytesOf (t := i32) nvM6SatVs.frame_trail ++ List.replicate 4 0) ++
  (bytesOf (t := i32) nvM6SatVs.frame_dec ++ List.replicate 4 0)

@[expose] def nvM6SatBlockWvec : List UInt8 :=
  bytesOf (t := i32) nvM6SatVs.watch_vec ++
  bytesOf (t := i32) nvM6SatVs.repr ++
  bytesOf (t := i32) nvM6SatVs.wsort ++
  bytesOf (t := i32) nvM6SatVs.work_stk1 ++
  bytesOf (t := i32) nvM6SatVs.work_stk2 ++
  bytesOf (t := i32) nvM6SatVs.tarjan_mark ++
  bytesOf (t := i32) nvM6SatVs.tarjan_reach ++
  bytes64 nvM6SatVs.score ++
  bytes64 nvM6SatVs.sim_sig

@[expose] def nvM6SatBlockTail : List UInt8 :=
  bytesOf (t := i32) nvM6SatVs.min_stk ++
  bytesOf (t := i32) nvM6SatVs.glue_used ++
  bytesOf (t := i32) nvM6SatVs.last_learned ++
  bytesOf (t := i32) nvM6SatVs.arena ++
  bytesOf (t := i32) nvM6SatVs.watch_stk ++
  bytesOf (t := i32) nvM6SatVs.delayed ++
  bytesOf (t := i32) nvM6SatVs.red_refs ++
  bytesOf (t := i32) nvM6SatVs.extend_stk ++
  bytesOf (t := i32) nvM6SatVs.scratch_buf ++
  List.replicate 3924 0

@[expose] def nvM6SatArenaBytes : List UInt8 :=
  nvM6SatBlockHdr ++ nvM6SatBlockBytes ++ nvM6SatBlockU32A ++ nvM6SatBlockU32B ++
  nvM6SatBlockU32C ++ nvM6SatBlockWvec ++ nvM6SatBlockTail

@[expose] def nvM6MemBytes : List UInt8 :=
  nvM6SatBytes ++ bytes64 nvM6ExtInitWords ++ nvM6SatArenaBytes

/-- Unused-array + alignment padding region inside `nvM6SatArenaBytes` (`walk_vals`, `min_stk`,
alignment pads, and `3,924 B` slack). -/
@[expose] def nvSatPad : Mem 64 → Prop :=
  region (nvM6SatHdr.values + 4#64) 4 ⋆ region nvM6SatHdr.walk_vals 8 ⋆
  region (nvM6SatHdr.lit_mark + 4#64) 4 ⋆ region (nvM6SatHdr.mark + 2#64) 6 ⋆
  region (nvM6SatHdr.phases + 2#64) 6 ⋆ region (nvM6SatHdr.phases_target + 2#64) 6 ⋆
  region (nvM6SatHdr.phases_best + 2#64) 6 ⋆ region (nvM6SatHdr.walk_best + 2#64) 6 ⋆
  region (nvM6SatHdr.flags + 8#64) 8 ⋆ region (nvM6SatHdr.level + 8#64) 8 ⋆
  region (nvM6SatHdr.reason + 8#64) 8 ⋆ region (nvM6SatHdr.trail + 8#64) 8 ⋆
  region (nvM6SatHdr.trail_pos + 8#64) 8 ⋆
  region (nvM6SatHdr.tmp_lits + 8#64) 8 ⋆ region (nvM6SatHdr.heap + 8#64) 8 ⋆
  region (nvM6SatHdr.pos + 8#64) 8 ⋆ region (nvM6SatHdr.min_clr + 8#64) 8 ⋆
  region (nvM6SatHdr.shrink_stk + 8#64) 8 ⋆
  region (nvM6SatHdr.q_prev + 8#64) 8 ⋆ region (nvM6SatHdr.q_next + 8#64) 8 ⋆
  region (nvM6SatHdr.q_stamp + 8#64) 8 ⋆ region (nvM6SatHdr.frame_trail + 12#64) 4 ⋆
  region (nvM6SatHdr.frame_dec + 12#64) 4 ⋆
  region nvM6SatHdr.min_stk 24 ⋆ region nvM6SatHdr.scratch_buf 3924

private def nvGrpBytes : List ArrayFieldTag :=
  [.values, .lit_mark, .mark, .phases, .phases_target, .phases_best, .walk_best]

private def nvGrpU32A : List ArrayFieldTag :=
  [.flags, .level, .reason, .trail, .trail_pos]

private def nvGrpU32B : List ArrayFieldTag :=
  [.tmp_lits, .heap, .pos, .min_clr, .shrink_stk]

private def nvGrpU32C : List ArrayFieldTag :=
  [.q_prev, .q_next, .q_stamp, .frame_trail, .frame_dec]

private def nvGrpWvec : List ArrayFieldTag :=
  [.watch_vec, .repr, .wsort, .work_stk1, .work_stk2,
   .tarjan_mark, .tarjan_reach, .score, .sim_sig]

private def nvGrpTail : List ArrayFieldTag :=
  [.glue_used, .last_learned, .arena, .watch_stk, .delayed,
   .red_refs, .extend_stk, .scratch_buf]

private def nvSatPrepArrs : List ArrayFieldTag :=
  nvGrpBytes ++ nvGrpU32A ++ nvGrpU32B ++ nvGrpU32C ++ nvGrpWvec ++ nvGrpTail

private theorem arrSet_preprocess_eq_nv (h : FullHdr) (vs : ArrVals) :
    ArrSet h preprocessArrs vs = ArrSet h nvSatPrepArrs vs := by
  rw [ArrSet.carve nvSatPrepArrs (by decide) preprocessArrs_nodup (by decide)]
  rw [show preprocessArrs.filter (· ∉ nvSatPrepArrs) = [] from by decide, ArrSet.nil, sep_emp]

private theorem nvJ {bs1 bs2 : List UInt8} {a1 a2 : BitVec 64} {n1 n2 : Nat}
    {P1 P2 : Mem 64 → Prop} (h1 : bs1.length = n1 ∧ P1 (bs1.At a1))
    (h2 : bs2.length = n2 ∧ P2 (bs2.At a2))
    (ha : a2 = a1 + BitVec.ofNat 64 n1 := by decide)
    (hf : n1 + n2 ≤ 2 ^ 64 := by decide) :
    (bs1 ++ bs2).length = n1 + n2 ∧ (P1 ⋆ P2) ((bs1 ++ bs2).At a1) :=
  nv_join_pair h1 h2 ha hf

private theorem nvAP (t : Ty) (a : BitVec 64) (xs : List (Val t)) (n pad : Nat)
    (hl : t.bytes * xs.length = n := by simp [nvM6SatVs, Ty.bytes, Ty.size])
    (hf : n + pad ≤ 2 ^ 64 := by decide) :
    (bytesOf (t := t) xs ++ List.replicate pad 0).length = n + pad ∧
      (array (t := t) a xs ⋆ region (a + BitVec.ofNat 64 n) pad)
        ((bytesOf (t := t) xs ++ List.replicate pad 0).At a) :=
  nv_arr_pad_p n pad hl hf

private theorem nvA (t : Ty) (a : BitVec 64) (xs : List (Val t)) (n : Nat)
    (hl : t.bytes * xs.length = n := by simp [nvM6SatVs, Ty.bytes, Ty.size])
    (hf : n ≤ 2 ^ 64 := by decide) :
    (bytesOf (t := t) xs).length = n ∧ array (t := t) a xs ((bytesOf (t := t) xs).At a) :=
  nv_arr_p n hl hf

private theorem nvM6SatArena_ok :
    nvM6SatArenaBytes.length = 5888 ∧
      (Eq (nvM6SatHdr.At nvM6SatHp) ⋆
        ArrSet nvM6SatHdr preprocessArrs nvM6SatVs ⋆ nvSatPad)
        (nvM6SatArenaBytes.At nvM6SatHp) := by
  have hHdr_d : (bytes64 [2#64, 1#64, 0#64, 0#64]).length = 32 ∧
      Eq (nvM6SatHdr.d.At nvM6SatHp) ((bytes64 [2#64, 1#64, 0#64, 0#64]).At nvM6SatHp) := by
    have hd : nvM6SatHdr.d = ⟨2#64, 1#64, 0#64, 0#64⟩ := rfl
    have hb : ({ mv := 2#64, nc := 1#64, cur := 0#64, val := 0#64 : KissatDimacs }).toBytes =
        bytes64 [2#64, 1#64, 0#64, 0#64] := by
      delta KissatDimacs.toBytes; simp [bytes64]
    exact ⟨by decide, by change bytes nvM6SatHp nvM6SatHdr.d.toBytes _; rw [hd, hb]; rfl⟩
  have hHdr := nv_sep_reorg
    (nvJ hHdr_d
      (nv_arr64_p (a := nvM6SatHp + 32) (xs := Proofs.Internal.hdrWords140 nvM6SatHdr)
        1120 (by rw [Proofs.Internal.hdrWords140_len]) (by decide))
      rfl)
    (Q := Eq (nvM6SatHdr.At nvM6SatHp)) fun _ hm => by
      rw [Proofs.Internal.hdrAt_eq_dimacs_array64]; exact hm
  have hWalk : (bytesOf (t := i8) nvM6SatVs.walk_vals ++ List.replicate 4 0).length = 8 ∧
      region nvM6SatHdr.walk_vals 8
        ((bytesOf (t := i8) nvM6SatVs.walk_vals ++ List.replicate 4 0).At nvM6SatHdr.walk_vals) :=
    ⟨by simp [nvM6SatVs, bytesOf_length, Ty.bytes, Ty.size],
     ⟨_, by simp [nvM6SatVs, bytesOf_length, Ty.bytes, Ty.size], rfl⟩⟩
  let pBytesPad : Mem 64 → Prop :=
    region (nvM6SatHdr.values + 4#64) 4 ⋆ region nvM6SatHdr.walk_vals 8 ⋆
    region (nvM6SatHdr.lit_mark + 4#64) 4 ⋆ region (nvM6SatHdr.mark + 2#64) 6 ⋆
    region (nvM6SatHdr.phases + 2#64) 6 ⋆ region (nvM6SatHdr.phases_target + 2#64) 6 ⋆
    region (nvM6SatHdr.phases_best + 2#64) 6 ⋆ region (nvM6SatHdr.walk_best + 2#64) 6
  have hBytes := nv_sep_reorg
    (nvJ (nvJ (nvJ (nvJ (nvJ (nvJ (nvJ
        (nvAP i8 nvM6SatHdr.values nvM6SatVs.values 4 4 rfl)
        hWalk)
      (nvAP i8 nvM6SatHdr.lit_mark nvM6SatVs.lit_mark 4 4))
      (nvAP i8 nvM6SatHdr.mark nvM6SatVs.mark 2 6))
      (nvAP i8 nvM6SatHdr.phases nvM6SatVs.phases 2 6))
      (nvAP i8 nvM6SatHdr.phases_target nvM6SatVs.phases_target 2 6))
      (nvAP i8 nvM6SatHdr.phases_best nvM6SatVs.phases_best 2 6))
      (nvAP i8 nvM6SatHdr.walk_best nvM6SatVs.walk_best 2 6))
    (Q := ArrSet nvM6SatHdr nvGrpBytes nvM6SatVs ⋆ pBytesPad) fun _ hm => by
      dsimp only [pBytesPad]
      simp only [nvGrpBytes, ArrSet.cons, ArrSet.nil, sep_emp, arrAtom]
      exact sep_ac hm
  let pU32APad : Mem 64 → Prop :=
    region (nvM6SatHdr.flags + 8#64) 8 ⋆ region (nvM6SatHdr.level + 8#64) 8 ⋆
    region (nvM6SatHdr.reason + 8#64) 8 ⋆ region (nvM6SatHdr.trail + 8#64) 8 ⋆
    region (nvM6SatHdr.trail_pos + 8#64) 8
  have hU32A := nv_sep_reorg
    (nvJ (nvJ (nvJ (nvJ
        (nvAP i32 nvM6SatHdr.flags nvM6SatVs.flags 8 8)
        (nvAP i32 nvM6SatHdr.level nvM6SatVs.level 8 8))
      (nvAP i32 nvM6SatHdr.reason nvM6SatVs.reason 8 8))
      (nvAP i32 nvM6SatHdr.trail nvM6SatVs.trail 8 8))
      (nvAP i32 nvM6SatHdr.trail_pos nvM6SatVs.trail_pos 8 8))
    (Q := ArrSet nvM6SatHdr nvGrpU32A nvM6SatVs ⋆ pU32APad) fun _ hm => by
      dsimp only [pU32APad]
      simp only [nvGrpU32A, ArrSet.cons, ArrSet.nil, sep_emp, arrAtom]
      exact sep_ac hm
  let pU32BPad : Mem 64 → Prop :=
    region (nvM6SatHdr.tmp_lits + 8#64) 8 ⋆ region (nvM6SatHdr.heap + 8#64) 8 ⋆
    region (nvM6SatHdr.pos + 8#64) 8 ⋆ region (nvM6SatHdr.min_clr + 8#64) 8 ⋆
    region (nvM6SatHdr.shrink_stk + 8#64) 8
  have hU32B := nv_sep_reorg
    (nvJ (nvJ (nvJ (nvJ
        (nvAP i32 nvM6SatHdr.tmp_lits nvM6SatVs.tmp_lits 8 8)
        (nvAP i32 nvM6SatHdr.heap nvM6SatVs.heap 8 8))
      (nvAP i32 nvM6SatHdr.pos nvM6SatVs.pos 8 8))
      (nvAP i32 nvM6SatHdr.min_clr nvM6SatVs.min_clr 8 8))
      (nvAP i32 nvM6SatHdr.shrink_stk nvM6SatVs.shrink_stk 8 8))
    (Q := ArrSet nvM6SatHdr nvGrpU32B nvM6SatVs ⋆ pU32BPad) fun _ hm => by
      dsimp only [pU32BPad]
      simp only [nvGrpU32B, ArrSet.cons, ArrSet.nil, sep_emp, arrAtom]
      exact sep_ac hm
  let pU32CPad : Mem 64 → Prop :=
    region (nvM6SatHdr.q_prev + 8#64) 8 ⋆ region (nvM6SatHdr.q_next + 8#64) 8 ⋆
    region (nvM6SatHdr.q_stamp + 8#64) 8 ⋆ region (nvM6SatHdr.frame_trail + 12#64) 4 ⋆
    region (nvM6SatHdr.frame_dec + 12#64) 4
  have hU32C := nv_sep_reorg
    (nvJ (nvJ (nvJ (nvJ
        (nvAP i32 nvM6SatHdr.q_prev nvM6SatVs.q_prev 8 8)
        (nvAP i32 nvM6SatHdr.q_next nvM6SatVs.q_next 8 8))
      (nvAP i32 nvM6SatHdr.q_stamp nvM6SatVs.q_stamp 8 8))
      (nvAP i32 nvM6SatHdr.frame_trail nvM6SatVs.frame_trail 12 4))
      (nvAP i32 nvM6SatHdr.frame_dec nvM6SatVs.frame_dec 12 4))
    (Q := ArrSet nvM6SatHdr nvGrpU32C nvM6SatVs ⋆ pU32CPad) fun _ hm => by
      dsimp only [pU32CPad]
      simp only [nvGrpU32C, ArrSet.cons, ArrSet.nil, sep_emp, arrAtom]
      exact sep_ac hm
  have hWvec := nv_sep_reorg
    (nvJ (nvJ (nvJ (nvJ (nvJ (nvJ (nvJ (nvJ
        (nvA i32 nvM6SatHdr.watch_vec nvM6SatVs.watch_vec 32)
        (nvA i32 nvM6SatHdr.repr nvM6SatVs.repr 16))
      (nvA i32 nvM6SatHdr.wsort nvM6SatVs.wsort 16))
      (nvA i32 nvM6SatHdr.work_stk1 nvM6SatVs.work_stk1 16))
      (nvA i32 nvM6SatHdr.work_stk2 nvM6SatVs.work_stk2 16))
      (nvA i32 nvM6SatHdr.tarjan_mark nvM6SatVs.tarjan_mark 16))
      (nvA i32 nvM6SatHdr.tarjan_reach nvM6SatVs.tarjan_reach 16))
      (nv_arr64_p (a := nvM6SatHdr.score) (xs := nvM6SatVs.score) 16 rfl (by decide)))
      (nv_arr64_p (a := nvM6SatHdr.sim_sig) (xs := nvM6SatVs.sim_sig) 16 rfl (by decide)))
    (Q := ArrSet nvM6SatHdr nvGrpWvec nvM6SatVs) fun _ hm => by
      simp only [nvGrpWvec, ArrSet.cons, ArrSet.nil, sep_emp, arrAtom]
      exact sep_ac hm
  have hMinStk : (bytesOf (t := i32) nvM6SatVs.min_stk).length = 24 ∧
      region nvM6SatHdr.min_stk 24 ((bytesOf (t := i32) nvM6SatVs.min_stk).At nvM6SatHdr.min_stk) :=
    ⟨by simp [nvM6SatVs, bytesOf_length, Ty.bytes, Ty.size],
     ⟨_, by simp [nvM6SatVs, bytesOf_length, Ty.bytes, Ty.size], rfl⟩⟩
  have hSlack : (List.replicate 3924 (0 : UInt8)).length = 3924 ∧
      region nvM6SatHdr.scratch_buf 3924
        ((List.replicate 3924 0).At nvM6SatHdr.scratch_buf) :=
    ⟨List.length_replicate, ⟨List.replicate 3924 0, List.length_replicate, rfl⟩⟩
  have hTail := nv_sep_reorg
    (nvJ (nvJ (nvJ (nvJ (nvJ (nvJ (nvJ (nvJ (nvJ
        hMinStk
        (nvA i32 nvM6SatHdr.glue_used nvM6SatVs.glue_used 256))
      (nvA i32 nvM6SatHdr.last_learned nvM6SatVs.last_learned 64))
      (nvA i32 nvM6SatHdr.arena nvM6SatVs.arena 0))
      (nvA i32 nvM6SatHdr.watch_stk nvM6SatVs.watch_stk 4 rfl))
      (nvA i32 nvM6SatHdr.delayed nvM6SatVs.delayed 0))
      (nvA i32 nvM6SatHdr.red_refs nvM6SatVs.red_refs 0))
      (nvA i32 nvM6SatHdr.extend_stk nvM6SatVs.extend_stk 0))
      (nvA i32 nvM6SatHdr.scratch_buf nvM6SatVs.scratch_buf 0)) hSlack)
    (Q := ArrSet nvM6SatHdr nvGrpTail nvM6SatVs ⋆
        (region nvM6SatHdr.min_stk 24 ⋆ region nvM6SatHdr.scratch_buf 3924))
    fun _ hm => by
      simp only [nvGrpTail, ArrSet.cons, ArrSet.nil, sep_emp, arrAtom]
      exact sep_ac hm
  have hpad : (pBytesPad ⋆ pU32APad ⋆ pU32BPad ⋆ pU32CPad ⋆
      region nvM6SatHdr.min_stk 24 ⋆ region nvM6SatHdr.scratch_buf 3924) = nvSatPad := by
    dsimp only [pBytesPad, pU32APad, pU32BPad, pU32CPad]; simp only [nvSatPad, sep_assoc]
  have h06 := nv_sep_reorg
    (nvJ (nvJ (nvJ (nvJ (nvJ (nvJ hHdr hBytes) hU32A) hU32B) hU32C) hWvec) hTail
      (by decide) (by omega))
    (Q := Eq (nvM6SatHdr.At nvM6SatHp) ⋆
        ArrSet nvM6SatHdr preprocessArrs nvM6SatVs ⋆ nvSatPad)
    fun _ hm => by
      rw [arrSet_preprocess_eq_nv]
      simp only [nvSatPrepArrs, ArrSet.append]
      rw [← hpad]
      exact sep_ac hm
  exact ⟨h06.1, h06.2⟩

private theorem nvM6Mem_ok :
    (bytes nvM6CnfPtr nvM6SatBytes ⋆
      SearchPrepMem nvM6SatHp nvM6SatHdr nvM6ExtInitWords nvM6SatVs ⋆ nvSatPad)
      (nvM6MemBytes.At nvM6CnfPtr) := by
  have hExt := nv_arr64_p (a := nvM6SatWorkPtr) (xs := nvM6ExtInitWords) 2304
    (by rw [nvM6ExtInitWords_len]) (by decide)
  have hM6 := nv_sep_reorg
    (nvJ hExt nvM6SatArena_ok rfl (by decide))
    (Q := SearchPrepMem nvM6SatHp nvM6SatHdr nvM6ExtInitWords nvM6SatVs ⋆ nvSatPad)
    fun _ hm => by
      unfold SearchPrepMem
      rw [show nvM6SatHp - 2304#64 = nvM6SatWorkPtr from rfl]
      exact sep_ac hm
  exact sep_ac (nvJ ⟨rfl, rfl⟩ hM6 rfl (by decide)).2

private theorem nv_exportOutMem_bytes64 (outPtr outCap oldLen : BitVec 64) :
    (bytes64 [outPtr, outCap, oldLen]).length = 24 ∧
    exportOutMem nvOutDescPtr outPtr outCap oldLen
      ((bytes64 [outPtr, outCap, oldLen]).At nvOutDescPtr) := by
  have ha := nv_arr64_p (a := nvOutDescPtr) (xs := [outPtr, outCap, oldLen]) 24 rfl (by decide)
  refine ⟨ha.1, ?_⟩
  unfold exportOutMem
  have ha2 := ha.2
  simp only [array64_eq_array, array, show nvOutDescPtr + 8#64 + 8#64 =
    nvOutDescPtr + 16#64 by decide, show BitVec.ofNat 64 i64.bytes = 8#64 by decide] at ha2
  rw [_root_.Std.ExtHashMap.sep_emp] at ha2
  exact sep_ac ha2

/-! ## 3. Deterministic Concrete `Mem 64` Non-Vacuity (`r = 1#64`, `r = 20#64`, `r = 10#64`) -/

/-- Functional sequential byte overwrite into `Mem 64` for concrete witness assembly. -/
@[expose] def storeBytes (m : Mem 64) (p : BitVec 64) : List UInt8 → Mem 64
  | [] => m
  | b :: bs => storeBytes (storeMem m i8 p (BitVec.ofNat 8 b.toNat)) (p + 1#64) bs

private theorem eq_bytes_cons (p : BitVec 64) (b : UInt8) (bs : List UInt8)
    (h : bs.length + 1 ≤ 2 ^ 64) :
    bytes p (b :: bs) =
      (Kraken.Bedrock2.Test.byte1 p (BitVec.ofNat 64 b.toNat) ⋆ bytes (p + 1#64) bs) := by
  change Eq (([b] ++ bs).At p) = _
  rw [eq_append_At p [b] bs (by simp; omega)]
  simp only [List.length_singleton, Kraken.Bedrock2.Test.byte1]
  have hb : Int.toBytes 1 (BitVec.ofNat 64 b.toNat).toNat = [b] := by
    have hlt : b.toNat < 2 ^ 64 := Nat.lt_trans b.toNat_lt (by decide : 2 ^ 8 < 2 ^ 64)
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    exact toBytes_u8 b
  rw [hb]; rfl

private theorem storeBytes_bytes_frame :
    ∀ {bs0 bs1 : List UInt8} {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64},
      bs0.length = bs1.length → bs0.length < 2 ^ 64 →
      (bytes p bs0 ⋆ R) m → (bytes p bs1 ⋆ R) (storeBytes m p bs1)
  | [], [], _, _, m, _, _, hm => by simpa [storeBytes] using hm
  | b0 :: bs0, b1 :: bs1, p, R, m, hlen, hlt, hm => by
    have hlen' : bs0.length = bs1.length := by simpa using hlen
    rw [eq_bytes_cons p b0 bs0 (by simp at hlt; omega)] at hm
    have hs := (store_byte1 (BitVec.ofNat 8 b1.toNat)
      (sep_ac hm : (Kraken.Bedrock2.Test.byte1 p (BitVec.ofNat 64 b0.toNat) ⋆
        (bytes (p + 1#64) bs0 ⋆ R)) m)).2
    have hblt : b1.toNat < 2 ^ 64 := Nat.lt_trans b1.toNat_lt (by decide : 2 ^ 8 < 2 ^ 64)
    have hsw : (BitVec.ofNat 8 b1.toNat).setWidth 64 = BitVec.ofNat 64 b1.toNat := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt b1.toNat_lt, Nat.mod_eq_of_lt hblt]
    rw [hsw] at hs
    have hhs : (bytes (p + 1#64) bs0 ⋆
        (Kraken.Bedrock2.Test.byte1 p (BitVec.ofNat 64 b1.toNat) ⋆ R))
        (storeMem m i8 p (BitVec.ofNat 8 b1.toNat)) := sep_ac hs
    have hrec := storeBytes_bytes_frame hlen' (by simp at hlt; omega) hhs
    have hgoal : (Kraken.Bedrock2.Test.byte1 p (BitVec.ofNat 64 b1.toNat) ⋆
        bytes (p + 1#64) bs1 ⋆ R)
        (storeBytes (storeMem m i8 p (BitVec.ofNat 8 b1.toNat)) (p + 1#64) bs1) := sep_ac hrec
    rw [eq_bytes_cons p b1 bs1 (by simp at hlt; omega)]
    exact sep_ac hgoal

private theorem nv_base_sat_mem_sep :
    (bytes nvM6CnfPtr nvM6SatBytes ⋆
      SearchPrepMem nvM6SatHp nvM6SatHdr nvM6ExtInitWords nvM6SatVs ⋆
      nvSatPad ⋆
      region (nvM6SatWorkPtr + BitVec.ofNat 64 nvM6WorkLen) 4080 ⋆
      exportOutMem nvOutDescPtr nvOutBufPtr 64#64 99#64 ⋆
      bytes nvOutBufPtr (List.replicate 64 0))
      ((nvM6MemBytes ++ (List.replicate 4080 0 ++ bytes64 [nvOutBufPtr, 64#64, 99#64] ++
        List.replicate 64 0)).At nvM6CnfPtr) := by
  have hm_len : nvM6MemBytes.length = 8208 := by
    have h1 : nvM6SatBlockHdr.length = 1152 := by
      simp only [nvM6SatBlockHdr, List.length_append, bytes64_length,
        Proofs.Internal.hdrWords140_len]; decide
    have h2 : nvM6SatBlockBytes.length = 64 := by
      simp only [nvM6SatBlockBytes, List.length_append, List.length_replicate, bytesOf_length,
        nvM6SatVs, Ty.bytes, Ty.size, List.length_cons, List.length_nil]
    have h3 : nvM6SatBlockU32A.length = 80 := by
      simp only [nvM6SatBlockU32A, List.length_append, List.length_replicate, bytesOf_length,
        nvM6SatVs, Ty.bytes, Ty.size]
    have h4 : nvM6SatBlockU32B.length = 80 := by
      simp only [nvM6SatBlockU32B, List.length_append, List.length_replicate, bytesOf_length,
        nvM6SatVs, Ty.bytes, Ty.size]
    have h5 : nvM6SatBlockU32C.length = 80 := by
      simp only [nvM6SatBlockU32C, List.length_append, List.length_replicate, bytesOf_length,
        nvM6SatVs, Ty.bytes, Ty.size]
    have h6 : nvM6SatBlockWvec.length = 160 := by
      simp only [nvM6SatBlockWvec, List.length_append, bytes64_length, bytesOf_length,
        nvM6SatVs, Ty.bytes, Ty.size]; decide
    have h7 : nvM6SatBlockTail.length = 348 + 3924 := by
      simp only [nvM6SatBlockTail, List.length_append, List.length_replicate, bytesOf_length,
        nvM6SatVs, Ty.bytes, Ty.size, List.length_cons, List.length_nil]
    have ha : nvM6SatArenaBytes.length = 5888 := by
      simp only [nvM6SatArenaBytes, List.length_append, h1, h2, h3, h4, h5, h6, h7]
    have hx : (bytes64 nvM6ExtInitWords).length = 2304 := by
      rw [bytes64_length, nvM6ExtInitWords_len]
    have hs : nvM6SatBytes.length = 16 := by decide
    simp only [nvM6MemBytes, List.length_append, ha, hx, hs]
  have hm1 : (bytes nvM6CnfPtr nvM6SatBytes ⋆
      SearchPrepMem nvM6SatHp nvM6SatHdr nvM6ExtInitWords nvM6SatVs ⋆ nvSatPad)
      (nvM6MemBytes.At nvM6CnfPtr) := nvM6Mem_ok
  have ha : (List.replicate 4080 (0 : UInt8)).length = 4080 ∧
      region (nvM6SatWorkPtr + BitVec.ofNat 64 nvM6WorkLen) 4080
        ((List.replicate 4080 (0 : UInt8)).At (nvM6SatWorkPtr + BitVec.ofNat 64 nvM6WorkLen)) :=
    ⟨List.length_replicate, ⟨List.replicate 4080 0, List.length_replicate, rfl⟩⟩
  have hb := nv_exportOutMem_bytes64 nvOutBufPtr 64#64 99#64
  have hab := nv_join_pair ha hb (by decide) (by decide)
  have hc : (List.replicate 64 (0 : UInt8)).length = 64 ∧
      bytes nvOutBufPtr (List.replicate 64 0)
        ((List.replicate 64 (0 : UInt8)).At nvOutBufPtr) := ⟨List.length_replicate, rfl⟩
  have habc := nv_join_pair hab hc (by decide) (by decide)
  have haddr : nvM6SatWorkPtr + BitVec.ofNat 64 nvM6WorkLen =
      nvM6CnfPtr + BitVec.ofNat 64 nvM6MemBytes.length := by rw [hm_len]; decide
  have hsep := nv_sep_append haddr (by rw [hm_len, habc.1]; decide) hm1 habc.2
  rw [List.append_assoc] at hsep ⊢
  exact sep_ac hsep

/-- `16`-byte UNSAT empty-clause DIMACS CNF `"p cnf 2 1\n  0  \n"` for `BUG-CROSS-01` NV. -/
@[expose] def nvM6EmptyClBytes : List UInt8 :=
  [112, 32, 99, 110, 102, 32, 50, 32, 49, 10, 32, 32, 48, 32, 32, 10]

/-- Parsed `CNF Nat` for `nvM6EmptyClBytes`. -/
@[expose] def nvM6EmptyClCnf : CNF Nat := CNF.empty.add CNF.Clause.empty

theorem parseDimacs_nvM6EmptyClBytes :
    parseDimacs nvM6EmptyClBytes = some nvM6EmptyClCnf := by
  have h : (CNF.Clause.ofLiterals ([] : List (Std.Sat.Literal Nat))) = CNF.Clause.empty :=
    CNF.Clause.ext (by simp [CNF.Clause.literals_ofLiterals])
  rw [nvM6EmptyClCnf, ← h]
  rfl

theorem nvM6EmptyClCnf_unsat : nvM6EmptyClCnf.Unsat := by
  intro α
  rw [nvM6EmptyClCnf, CNF.eval_add, CNF.eval_empty, CNF.Clause.eval_empty]
  rfl

/-- Deterministic `1`-unit-clause `(FullHdr, ArrVals)` (`"p cnf 2 1\n1 0\n"`). -/
@[expose] def nvM6UnitHdr : FullHdr :=
  { nvM6SatHdr with trail_end := 1#64, unassigned := 1#64 }

@[expose] def nvM6UnitVs : ArrVals :=
  { nvM6SatVs with values := [1#8, 0xFF#8, 0#8, 0#8] }

/-- `inconsistent = 1#64` `(FullHdr, ArrVals)` witnessing `BUG-CROSS-01` fix. -/
@[expose] def nvM6InconsHdr : FullHdr :=
  { nvM6SatHdr with trail_end := 0#64, unassigned := 2#64, inconsistent := 1#64 }

@[expose] def nvM6InconsVs : ArrVals :=
  { nvM6SatVs with values := [0#8, 0#8, 0#8, 0#8] }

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
      have hl : cl ∈ ([cnfClause [0]] : List (CNF.Clause Nat)) := by
        simpa [cnfOfClauses] using h
      rcases List.mem_singleton.mp hl with rfl
      exact hcl
  exact Bool.false_ne_true ((hu (fun _ => true)).symm.trans ((CNF.sat_def _ _).mp hsat))

private theorem nvM6Unit_denseBounds : DenseHdrBounds nvM6UnitHdr :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

private theorem nvM6Unit_arrLens : ArrLensOk nvM6UnitHdr preprocessArrs nvM6UnitVs := by
  intro a ha
  cases a <;> first | exact absurd ha (by decide) |
    (simp [ArrVals.get, expectedArrLen, nvM6UnitHdr, nvM6SatHdr, nvM6UnitVs, nvM6SatVs,
      nvEmptyHdr, Spec.Internal.initPtrsUpd, Spec.Internal.fullMinDepthOf] <;> rfl)

private theorem nvM6Unit_witnessInv :
    CoreWitnessInv (shiftDownCnf nvM6SatCnf) [[0]] nvM6UnitHdr nvM6UnitVs := by
  have hcur : nvM6UnitHdr.cur_vars = 2#64 := rfl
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
          exact nv_zero_watches_ok hcur rfl rfl
        cur_level_le := by decide
        trail_lits_lt := fun i hi => by
          rw [hte] at hi; obtain rfl : i = 0 := by omega
          decide
        trail_vars_nodup := fun _ _ hi hj _ => by rw [hte] at hi hj; omega
        vals_domain := fun l hl => by
          have hl4 : l < 4 := by simpa [show nvM6UnitHdr.cur_vars.toNat = 2 from rfl] using hl
          rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3) with rfl | rfl | rfl | rfl <;> decide
        vals_true_iff := fun l hl => by
          have hl4 : l < 4 := by simpa [show nvM6UnitHdr.cur_vars.toNat = 2 from rfl] using hl
          rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3) with rfl | rfl | rfl | rfl
          · exact ⟨fun _ => ⟨0, by decide, rfl⟩, fun _ => rfl⟩
          · exact ⟨(fun h => by cases h),
              fun ⟨i, hi, h⟩ => by
                rw [hte] at hi; obtain rfl : i = 0 := by omega
                rw [htrl] at h; revert h; decide⟩
          · exact ⟨(fun h => by cases h),
              fun ⟨i, hi, h⟩ => by
                rw [hte] at hi; obtain rfl : i = 0 := by omega
                rw [htrl] at h; revert h; decide⟩
          · exact ⟨(fun h => by cases h),
              fun ⟨i, hi, h⟩ => by
                rw [hte] at hi; obtain rfl : i = 0 := by omega
                rw [htrl] at h; revert h; decide⟩
        vals_false_iff := fun l hl => by
          have hl4 : l < 4 := by simpa [show nvM6UnitHdr.cur_vars.toNat = 2 from rfl] using hl
          rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3) with rfl | rfl | rfl | rfl
          · exact ⟨(fun h => by cases h),
              fun ⟨i, hi, h⟩ => by
                rw [hte] at hi; obtain rfl : i = 0 := by omega
                rw [htrl] at h; revert h; decide⟩
          · exact ⟨fun _ => ⟨0, by decide, rfl⟩, fun _ => rfl⟩
          · exact ⟨(fun h => by cases h),
              fun ⟨i, hi, h⟩ => by
                rw [hte] at hi; obtain rfl : i = 0 := by omega
                rw [htrl] at h; revert h; decide⟩
          · exact ⟨(fun h => by cases h),
              fun ⟨i, hi, h⟩ => by
                rw [hte] at hi; obtain rfl : i = 0 := by omega
                rw [htrl] at h; revert h; decide⟩
        lvl_le := fun i hi => by
          rw [hte] at hi; obtain rfl : i = 0 := by omega
          rw [hcl, htrl, hlvl]; decide
        dec_earliest := fun _ j _ hj _ hp => by
          rw [hte] at hj; obtain rfl : j = 0 := by omega
          rw [htrl, hlvl] at hp; exact absurd hp.1 (by decide)
        levels_inhabited := fun _ _ h2 => by rw [hcl] at h2; omega
        level0_sound := fun i hi _ => by
          rw [hte] at hi; obtain rfl : i = 0 := by omega
          exact entails_mem_cnfOfClauses (by simp [nvM6UnitVs, nvM6SatVs])
        trail_pos_inv := fun i hi => by
          rw [hte] at hi; obtain rfl : i = 0 := by omega
          rw [htrl, htp]; rfl
        level0_rsn_none := fun i hi _ => by
          rw [hte] at hi; obtain rfl : i = 0 := by omega
          rw [htrl, hrs]; rfl
        frame_trail_lt := fun L hL => by
          rw [hcl] at hL; obtain rfl : L = 0 := by omega
          rw [hte, hft]; decide
        frame_trail_mono := fun L1 L2 _ hL2 => by
          rw [hcl] at hL2
          obtain rfl : L1 = 0 := (by omega)
          obtain rfl : L2 = 0 := (by omega)
          exact Nat.le_refl _
        frame_trail_before_lt := fun _ _ h2 => by rw [hcl] at h2; omega
        reason_inv := fun i hi hn => by
          rw [hte] at hi; obtain rfl : i = 0 := by omega
          rw [htrl, hrs] at hn; exact absurd rfl hn
        reason_lit_mem := fun i hi hn => by
          rw [hte] at hi; obtain rfl : i = 0 := by omega
          rw [htrl, hrs] at hn; exact absurd rfl hn
        srch_ok := fun _ hr => by rw [har0] at hr; cases hr }

private theorem nvM6Incons_denseBounds : DenseHdrBounds nvM6InconsHdr :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

private theorem nvM6Incons_arrLens : ArrLensOk nvM6InconsHdr preprocessArrs nvM6InconsVs := by
  intro a ha
  cases a <;> first | exact absurd ha (by decide) |
    (simp [ArrVals.get, expectedArrLen, nvM6InconsHdr, nvM6SatHdr, nvM6InconsVs, nvM6SatVs,
      nvEmptyHdr, Spec.Internal.initPtrsUpd, Spec.Internal.fullMinDepthOf] <;> rfl)

private theorem nvM6Incons_witnessInv :
    CoreWitnessInv (shiftDownCnf nvM6EmptyClCnf) [[]] nvM6InconsHdr nvM6InconsVs := by
  have hcur : nvM6InconsHdr.cur_vars = 2#64 := rfl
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
        inconsistent_sound := fun _ =>
          unsat_of_entails_nil (entails_mem_cnfOfClauses (by simp))
        arena := ⟨Or.inl rfl,
          (fun _ hr => by rw [har0] at hr; cases hr),
          (fun _ hr _ => by rw [har0] at hr; cases hr),
          (fun _ hr _ _ _ => by rw [har0] at hr; cases hr),
          (fun _ hr _ => by rw [har0] at hr; cases hr)⟩
        watches := by
          simp only [ModeWatchesInv, show nvM6InconsHdr.dense_mode = 0#64 from rfl, ↓reduceIte]
          exact nv_zero_watches_ok hcur rfl rfl
        cur_level_le := by decide
        trail_lits_lt := fun _ hi => by rw [hte] at hi; omega
        trail_vars_nodup := fun _ _ hi _ _ => by rw [hte] at hi; omega
        vals_domain := fun l hl => by
          have hl4 : l < 4 := by simpa [show nvM6InconsHdr.cur_vars.toNat = 2 from rfl] using hl
          rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3) with rfl | rfl | rfl | rfl <;> decide
        vals_true_iff := fun l hl => by
          have hl4 : l < 4 := by simpa [show nvM6InconsHdr.cur_vars.toNat = 2 from rfl] using hl
          rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3) with rfl | rfl | rfl | rfl <;>
            exact ⟨(fun h => by cases h), fun ⟨_, hi, _⟩ => by rw [hte] at hi; omega⟩
        vals_false_iff := fun l hl => by
          have hl4 : l < 4 := by simpa [show nvM6InconsHdr.cur_vars.toNat = 2 from rfl] using hl
          rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3) with rfl | rfl | rfl | rfl <;>
            exact ⟨(fun h => by cases h), fun ⟨_, hi, _⟩ => by rw [hte] at hi; omega⟩
        lvl_le := fun _ hi => by rw [hte] at hi; omega
        dec_earliest := fun _ _ _ hj _ _ => by rw [hte] at hj; omega
        levels_inhabited := fun _ _ h2 => by rw [hcl] at h2; omega
        level0_sound := fun _ hi _ => by rw [hte] at hi; omega
        trail_pos_inv := fun _ hi => by rw [hte] at hi; omega
        level0_rsn_none := fun _ hi _ => by rw [hte] at hi; omega
        frame_trail_lt := fun L hL => by
          rw [hcl] at hL; obtain rfl : L = 0 := by omega
          rw [hte, hft]; decide
        frame_trail_mono := fun L1 L2 _ hL2 => by
          rw [hcl] at hL2
          obtain rfl : L1 = 0 := (by omega)
          obtain rfl : L2 = 0 := (by omega)
          exact Nat.le_refl _
        frame_trail_before_lt := fun _ _ h2 => by rw [hcl] at h2; omega
        reason_inv := fun _ hi _ => by rw [hte] at hi; omega
        reason_lit_mem := fun _ hi _ => by rw [hte] at hi; omega
        srch_ok := fun _ hr => by rw [har0] at hr; cases hr }

private theorem arrSet_preprocess_tail (h : FullHdr) (vs : ArrVals) :
    ArrSet h preprocessArrs vs =
      (array (t := i8) h.values vs.values ⋆ ArrSet h preprocessArrs.tail vs) := rfl

private theorem arrSet_tail_congr_vals {h : FullHdr} {vs vs' : ArrVals}
    (heq : ∀ a, a ≠ .values → vs' a = vs a) :
    ArrSet h preprocessArrs.tail vs' = ArrSet h preprocessArrs.tail vs :=
  ArrSet.congr_vals fun a ha => heq a fun hval => by
    subst hval; revert ha; decide

/-- Concrete `Mem 64` for `(nvM6UnitHdr, nvM6UnitVs)`
(`SearchPrepMem` + `exportOutMem` + `64 B` buf). -/
@[expose] def nvExportUnitMem : Mem 64 :=
  let base := (nvM6MemBytes ++ (List.replicate 4080 0 ++ bytes64 [nvOutBufPtr, 64#64, 99#64] ++
    List.replicate 64 0)).At nvM6CnfPtr
  let m1 := storeMem base i64 (nvM6SatHp + 144) 1#64
  let m2 := storeMem m1 i64 (nvM6SatHp + 792) 1#64
  storeBytes m2 (nvM6SatHdr.values + 2#64) [0, 0]

theorem nvExportUnitMem_sep :
    (bytes nvM6CnfPtr nvM6SatBytes ⋆
      SearchPrepMem nvM6SatHp nvM6UnitHdr nvM6ExtInitWords nvM6UnitVs ⋆
      exportOutMem nvOutDescPtr nvOutBufPtr 64#64 99#64 ⋆
      bytes nvOutBufPtr (List.replicate 64 0) ⋆
      nvSatPad ⋆
      region (nvM6SatWorkPtr + BitVec.ofNat 64 nvM6WorkLen) 4080) nvExportUnitMem := by
  let base := (nvM6MemBytes ++ (List.replicate 4080 0 ++ bytes64 [nvOutBufPtr, 64#64, 99#64] ++
    List.replicate 64 0)).At nvM6CnfPtr
  have hb00 := nv_base_sat_mem_sep
  unfold SearchPrepMem at hb00
  have hb0 : (Eq (nvM6SatHdr.At nvM6SatHp) ⋆
      (bytes nvM6CnfPtr nvM6SatBytes ⋆ array64 (nvM6SatHp - 2304#64) nvM6ExtInitWords ⋆
        ArrSet nvM6SatHdr preprocessArrs nvM6SatVs ⋆
        nvSatPad ⋆ region (nvM6SatWorkPtr + BitVec.ofNat 64 nvM6WorkLen) 4080 ⋆
        exportOutMem nvOutDescPtr nvOutBufPtr 64#64 99#64 ⋆
        bytes nvOutBufPtr (List.replicate 64 0))) base := sep_ac hb00
  rw [Proofs.Internal.hdrAt_eq_dimacs_array64 nvM6SatHp nvM6SatHdr] at hb0
  have hb0' : (array64 (nvM6SatHp + 32) (Proofs.Internal.hdrWords140 nvM6SatHdr) ⋆
      (Eq (nvM6SatHdr.d.At nvM6SatHp) ⋆
        bytes nvM6CnfPtr nvM6SatBytes ⋆ array64 (nvM6SatHp - 2304#64) nvM6ExtInitWords ⋆
        ArrSet nvM6SatHdr preprocessArrs nvM6SatVs ⋆
        nvSatPad ⋆ region (nvM6SatWorkPtr + BitVec.ofNat 64 nvM6WorkLen) 4080 ⋆
        exportOutMem nvOutDescPtr nvOutBufPtr 64#64 99#64 ⋆
        bytes nvOutBufPtr (List.replicate 64 0))) base := sep_ac hb0
  have h1 := (store_array64 1#64 (i := 14) (by rw [Proofs.Internal.hdrWords140_len]; decide) hb0').2
  have h2 := (store_array64 1#64 (i := 95)
    (by rw [List.length_set, Proofs.Internal.hdrWords140_len]; decide) h1).2
  have hw_eq : ((Proofs.Internal.hdrWords140 nvM6SatHdr).set 14 1#64).set 95 1#64 =
      Proofs.Internal.hdrWords140 nvM6UnitHdr := rfl
  rw [hw_eq] at h2
  let m2 := storeMem (storeMem base
    i64 (nvM6SatHp + 32 + BitVec.ofNat 64 (8 * 14)) 1#64)
    i64 (nvM6SatHp + 32 + BitVec.ofNat 64 (8 * 95)) 1#64
  have h2h : (Eq (nvM6UnitHdr.At nvM6SatHp) ⋆
      (bytes nvM6CnfPtr nvM6SatBytes ⋆ array64 (nvM6SatHp - 2304#64) nvM6ExtInitWords ⋆
        ArrSet nvM6SatHdr preprocessArrs nvM6SatVs ⋆
        nvSatPad ⋆ region (nvM6SatWorkPtr + BitVec.ofNat 64 nvM6WorkLen) 4080 ⋆
        exportOutMem nvOutDescPtr nvOutBufPtr 64#64 99#64 ⋆
        bytes nvOutBufPtr (List.replicate 64 0))) m2 := by
    rw [Proofs.Internal.hdrAt_eq_dimacs_array64 nvM6SatHp nvM6UnitHdr]
    exact sep_ac h2
  have h2v : (array (t := i8) nvM6SatHdr.values nvM6SatVs.values ⋆
      (Eq (nvM6UnitHdr.At nvM6SatHp) ⋆ bytes nvM6CnfPtr nvM6SatBytes ⋆
        array64 (nvM6SatHp - 2304#64) nvM6ExtInitWords ⋆
        ArrSet nvM6SatHdr preprocessArrs.tail nvM6SatVs ⋆
        nvSatPad ⋆ region (nvM6SatWorkPtr + BitVec.ofNat 64 nvM6WorkLen) 4080 ⋆
        exportOutMem nvOutDescPtr nvOutBufPtr 64#64 99#64 ⋆
        bytes nvOutBufPtr (List.replicate 64 0))) m2 := by
    rw [arrSet_preprocess_tail] at h2h; exact sep_ac h2h
  have h3 := (store_array (t := i8) 0#8 (by decide) (i := 2) (by decide) h2v).2
  have h4 := (store_array (t := i8) 0#8 (by decide) (i := 3) (by decide) h3).2
  have hvs_eq : (nvM6SatVs.values.set 2 0#8).set 3 0#8 = nvM6UnitVs.values := rfl
  have ha_congr : ArrSet nvM6SatHdr preprocessArrs.tail nvM6SatVs =
      ArrSet nvM6UnitHdr preprocessArrs.tail nvM6UnitVs :=
    (ArrSet.congr_hdr (rfl : nvM6SatHdr.CfgEq nvM6UnitHdr)).trans
      (arrSet_tail_congr_vals fun a ha => by cases a <;> first | exact absurd rfl ha | rfl)
  rw [hvs_eq, ha_congr] at h4
  dsimp only [m2] at h4
  have heq : nvExportUnitMem =
      storeMem (storeMem (storeMem (storeMem base
        i64 (nvM6SatHp + 144) 1#64) i64 (nvM6SatHp + 792) 1#64)
        i8 (nvM6SatHdr.values + 2#64) 0#8) i8 (nvM6SatHdr.values + 3#64) 0#8 := by
    simp only [nvExportUnitMem, base, storeBytes, BitVec.add_assoc]; rfl
  have heq_addr : (nvM6SatHp + 32 + BitVec.ofNat 64 (8 * 14) = nvM6SatHp + 144) ∧
      (nvM6SatHp + 32 + BitVec.ofNat 64 (8 * 95) = nvM6SatHp + 792) ∧
      (nvM6SatHdr.values + BitVec.ofNat 64 (i8.bytes * 2) = nvM6SatHdr.values + 2#64) ∧
      (nvM6SatHdr.values + BitVec.ofNat 64 (i8.bytes * 3) = nvM6SatHdr.values + 3#64) :=
    ⟨by decide, by decide, by decide, by decide⟩
  rw [heq_addr.1, heq_addr.2.1, heq_addr.2.2.1, heq_addr.2.2.2, ← heq] at h4
  have hgoal : (bytes nvM6CnfPtr nvM6SatBytes ⋆
      SearchPrepMem nvM6SatHp nvM6UnitHdr nvM6ExtInitWords nvM6UnitVs ⋆
      exportOutMem nvOutDescPtr nvOutBufPtr 64#64 99#64 ⋆
      bytes nvOutBufPtr (List.replicate 64 0) ⋆
      nvSatPad ⋆
      region (nvM6SatWorkPtr + BitVec.ofNat 64 nvM6WorkLen) 4080) nvExportUnitMem := by
    unfold SearchPrepMem
    rw [arrSet_preprocess_tail nvM6UnitHdr nvM6UnitVs,
      show nvM6UnitHdr.values = nvM6SatHdr.values from rfl]
    exact sep_ac h4
  exact hgoal

/-- Concrete `Mem 64` for `(nvM6InconsHdr, nvM6InconsVs)` (`BUG-CROSS-01` regression witness). -/
@[expose] def nvExportInconsMem : Mem 64 :=
  let base := (nvM6MemBytes ++ (List.replicate 4080 0 ++ bytes64 [nvOutBufPtr, 64#64, 99#64] ++
    List.replicate 64 0)).At nvM6CnfPtr
  let m0 := storeBytes base nvM6CnfPtr nvM6EmptyClBytes
  let m1 := storeMem m0 i64 (nvM6SatHp + 144) 0#64
  let m2 := storeMem m1 i64 (nvM6SatHp + 792) 2#64
  let m3 := storeMem m2 i64 (nvM6SatHp + 1024) 1#64
  storeBytes m3 nvM6SatHdr.values [0, 0, 0, 0]

/-- Concrete `Mem 64` for `(nvM6SatHdr, nvM6SatVs)` (`export_entry_sat_nv` with `pp = 10`). -/
@[expose] def nvExportSatLoadedMem : Mem 64 :=
  (nvM6MemBytes ++ (List.replicate 4080 0 ++ bytes64 [nvOutBufPtr, 64#64, 99#64] ++
    List.replicate 64 0)).At nvM6CnfPtr

theorem nvExportInconsMem_sep :
    (bytes nvM6CnfPtr nvM6EmptyClBytes ⋆
      SearchPrepMem nvM6SatHp nvM6InconsHdr nvM6ExtInitWords nvM6InconsVs ⋆
      exportOutMem nvOutDescPtr nvOutBufPtr 64#64 99#64 ⋆
      bytes nvOutBufPtr (List.replicate 64 0) ⋆
      nvSatPad ⋆
      region (nvM6SatWorkPtr + BitVec.ofNat 64 nvM6WorkLen) 4080) nvExportInconsMem := by
  let base := (nvM6MemBytes ++ (List.replicate 4080 0 ++ bytes64 [nvOutBufPtr, 64#64, 99#64] ++
    List.replicate 64 0)).At nvM6CnfPtr
  have hb0 : (bytes nvM6CnfPtr nvM6SatBytes ⋆
      (SearchPrepMem nvM6SatHp nvM6SatHdr nvM6ExtInitWords nvM6SatVs ⋆
        nvSatPad ⋆ region (nvM6SatWorkPtr + BitVec.ofNat 64 nvM6WorkLen) 4080 ⋆
        exportOutMem nvOutDescPtr nvOutBufPtr 64#64 99#64 ⋆
        bytes nvOutBufPtr (List.replicate 64 0))) base := sep_ac nv_base_sat_mem_sep
  have hb := storeBytes_bytes_frame (bs0 := nvM6SatBytes) (bs1 := nvM6EmptyClBytes)
    (by decide) (by decide) hb0
  unfold SearchPrepMem at hb
  have h0 : (Eq (nvM6SatHdr.At nvM6SatHp) ⋆
      (bytes nvM6CnfPtr nvM6EmptyClBytes ⋆ array64 (nvM6SatHp - 2304#64) nvM6ExtInitWords ⋆
        ArrSet nvM6SatHdr preprocessArrs nvM6SatVs ⋆
        nvSatPad ⋆ region (nvM6SatWorkPtr + BitVec.ofNat 64 nvM6WorkLen) 4080 ⋆
        exportOutMem nvOutDescPtr nvOutBufPtr 64#64 99#64 ⋆
        bytes nvOutBufPtr (List.replicate 64 0)))
      (storeBytes base nvM6CnfPtr nvM6EmptyClBytes) := sep_ac hb
  rw [Proofs.Internal.hdrAt_eq_dimacs_array64 nvM6SatHp nvM6SatHdr] at h0
  have hf : (array64 (nvM6SatHp + 32) (Proofs.Internal.hdrWords140 nvM6SatHdr) ⋆
      (Eq (nvM6SatHdr.d.At nvM6SatHp) ⋆
        bytes nvM6CnfPtr nvM6EmptyClBytes ⋆ array64 (nvM6SatHp - 2304#64) nvM6ExtInitWords ⋆
        ArrSet nvM6SatHdr preprocessArrs nvM6SatVs ⋆
        nvSatPad ⋆ region (nvM6SatWorkPtr + BitVec.ofNat 64 nvM6WorkLen) 4080 ⋆
        exportOutMem nvOutDescPtr nvOutBufPtr 64#64 99#64 ⋆
        bytes nvOutBufPtr (List.replicate 64 0)))
      (storeBytes base nvM6CnfPtr nvM6EmptyClBytes) := sep_ac h0
  have h1 := (store_array64 0#64 (i := 14) (by rw [Proofs.Internal.hdrWords140_len]; decide) hf).2
  have h2 := (store_array64 2#64 (i := 95)
    (by rw [List.length_set, Proofs.Internal.hdrWords140_len]; decide) h1).2
  have h3 := (store_array64 1#64 (i := 124)
    (by rw [List.length_set, List.length_set, Proofs.Internal.hdrWords140_len]; decide) h2).2
  have hw_eq : (((Proofs.Internal.hdrWords140 nvM6SatHdr).set 14 0#64).set 95 2#64).set 124 1#64 =
      Proofs.Internal.hdrWords140 nvM6InconsHdr := rfl
  rw [hw_eq] at h3
  let m3h := storeMem (storeMem (storeMem (storeBytes base nvM6CnfPtr nvM6EmptyClBytes)
    i64 (nvM6SatHp + 32 + BitVec.ofNat 64 (8 * 14)) 0#64)
    i64 (nvM6SatHp + 32 + BitVec.ofNat 64 (8 * 95)) 2#64)
    i64 (nvM6SatHp + 32 + BitVec.ofNat 64 (8 * 124)) 1#64
  have h3h : (Eq (nvM6InconsHdr.At nvM6SatHp) ⋆
      (bytes nvM6CnfPtr nvM6EmptyClBytes ⋆ array64 (nvM6SatHp - 2304#64) nvM6ExtInitWords ⋆
        ArrSet nvM6SatHdr preprocessArrs nvM6SatVs ⋆
        nvSatPad ⋆ region (nvM6SatWorkPtr + BitVec.ofNat 64 nvM6WorkLen) 4080 ⋆
        exportOutMem nvOutDescPtr nvOutBufPtr 64#64 99#64 ⋆
        bytes nvOutBufPtr (List.replicate 64 0))) m3h := by
    rw [Proofs.Internal.hdrAt_eq_dimacs_array64 nvM6SatHp nvM6InconsHdr]
    exact sep_ac h3
  have h3v : (array (t := i8) nvM6SatHdr.values nvM6SatVs.values ⋆
      (Eq (nvM6InconsHdr.At nvM6SatHp) ⋆ bytes nvM6CnfPtr nvM6EmptyClBytes ⋆
        array64 (nvM6SatHp - 2304#64) nvM6ExtInitWords ⋆
        ArrSet nvM6SatHdr preprocessArrs.tail nvM6SatVs ⋆
        nvSatPad ⋆ region (nvM6SatWorkPtr + BitVec.ofNat 64 nvM6WorkLen) 4080 ⋆
        exportOutMem nvOutDescPtr nvOutBufPtr 64#64 99#64 ⋆
        bytes nvOutBufPtr (List.replicate 64 0))) m3h := by
    rw [arrSet_preprocess_tail] at h3h; exact sep_ac h3h
  have h4 := (store_array (t := i8) 0#8 (by decide) (i := 0) (by decide) h3v).2
  have h5 := (store_array (t := i8) 0#8 (by decide) (i := 1) (by decide) h4).2
  have h6 := (store_array (t := i8) 0#8 (by decide) (i := 2) (by decide) h5).2
  have h7 := (store_array (t := i8) 0#8 (by decide) (i := 3) (by decide) h6).2
  have hvs_eq : (((nvM6SatVs.values.set 0 0#8).set 1 0#8).set 2 0#8).set 3 0#8 =
      nvM6InconsVs.values := rfl
  have ha_congr : ArrSet nvM6SatHdr preprocessArrs.tail nvM6SatVs =
      ArrSet nvM6InconsHdr preprocessArrs.tail nvM6InconsVs :=
    (ArrSet.congr_hdr (rfl : nvM6SatHdr.CfgEq nvM6InconsHdr)).trans
      (arrSet_tail_congr_vals fun a ha => by cases a <;> first | exact absurd rfl ha | rfl)
  rw [hvs_eq, ha_congr] at h7
  dsimp only [m3h] at h7
  let m3 := storeMem (storeMem (storeMem (storeBytes base nvM6CnfPtr nvM6EmptyClBytes)
    i64 (nvM6SatHp + 144) 0#64) i64 (nvM6SatHp + 792) 2#64)
    i64 (nvM6SatHp + 1024) 1#64
  have heq : nvExportInconsMem =
      storeMem (storeMem (storeMem (storeMem m3 i8 nvM6SatHdr.values 0#8)
        i8 (nvM6SatHdr.values + 1#64) 0#8) i8 (nvM6SatHdr.values + 2#64) 0#8)
        i8 (nvM6SatHdr.values + 3#64) 0#8 := by
    simp only [nvExportInconsMem, m3, base, storeBytes, BitVec.add_assoc]; rfl
  have ha1 : nvM6SatHp + 32 + BitVec.ofNat 64 (8 * 14) = nvM6SatHp + 144 := by decide
  have ha2 : nvM6SatHp + 32 + BitVec.ofNat 64 (8 * 95) = nvM6SatHp + 792 := by decide
  have ha3 : nvM6SatHp + 32 + BitVec.ofNat 64 (8 * 124) = nvM6SatHp + 1024 := by decide
  have hb0a : nvM6SatHdr.values + BitVec.ofNat 64 (i8.bytes * 0) = nvM6SatHdr.values := by decide
  have hb1a : nvM6SatHdr.values + BitVec.ofNat 64 (i8.bytes * 1) = nvM6SatHdr.values + 1#64 := by
    decide
  have hb2a : nvM6SatHdr.values + BitVec.ofNat 64 (i8.bytes * 2) = nvM6SatHdr.values + 2#64 := by
    decide
  have hb3a : nvM6SatHdr.values + BitVec.ofNat 64 (i8.bytes * 3) = nvM6SatHdr.values + 3#64 := by
    decide
  rw [ha1, ha2, ha3, hb0a, hb1a, hb2a, hb3a] at h7
  have hgoal : (bytes nvM6CnfPtr nvM6EmptyClBytes ⋆
      SearchPrepMem nvM6SatHp nvM6InconsHdr nvM6ExtInitWords nvM6InconsVs ⋆
      exportOutMem nvOutDescPtr nvOutBufPtr 64#64 99#64 ⋆
      bytes nvOutBufPtr (List.replicate 64 0) ⋆
      nvSatPad ⋆
      region (nvM6SatWorkPtr + BitVec.ofNat 64 nvM6WorkLen) 4080) nvExportInconsMem := by
    rw [heq]
    unfold SearchPrepMem
    rw [arrSet_preprocess_tail nvM6InconsHdr nvM6InconsVs,
      show nvM6InconsHdr.values = nvM6SatHdr.values from rfl]
    exact sep_ac h7
  exact hgoal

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
    rw [exportTrailUnitClauses_length hb htrl]; have := hb.trail_end_le
    rw [hcv_n] at this; omega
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
    intro cl hls
    unfold emitDimacsClauseBytes
    induction cl with
    | nil => simp
    | cons l rest ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
      have hl3 := hlit_le l (hls l List.mem_cons_self)
      have ihr := ih (fun x hx => hls x (List.mem_cons_of_mem _ hx))
      simp only [List.length_nil] at ihr ⊢
      omega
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
    have hb := hsum_le 5 (exportTrailUnitClauses h vs) fun cl hcl => by
      have h1 : cl.length = 1 := by
        unfold exportTrailUnitClauses at hcl; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hcl; rfl
      have h2 := hcl_le cl (fun l hl => by
        have := (exportTrailUnitClauses_sound hb htrl hw hl0 cl hcl).1 l hl; omega)
      omega
    omega
  have hbin_bytes : ((exportBinClauses h vs).flatMap emitDimacsClauseBytes).length ≤ 8 := by
    have hb := hsum_le 8 (exportBinClauses h vs) fun cl hcl => by
      have h1 : cl.length = 2 := by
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

/-- Deterministic preprocess-hook environment on `nvM6SatHp` linking REAL `exportCnfEntryEnv`. -/
@[expose] def mkWitnessPreEnv (code : BitVec 64) (h : FullHdr) (vs : ArrVals) : Env :=
  fun f as rs xs m Q X =>
    if heq : f = "kissat_preprocess" ∧ as = [i64] ∧ rs = [i64] then
      specCast heq.2.1 heq.2.2 (fun (h_arg, ()) m0 Q0 _ =>
        ∃ R0 : Mem 64 → Prop, h_arg = nvM6SatHp ∧
          (SearchPrepMem nvM6SatHp h nvM6ExtInitWords vs ⋆ R0) m0 ∧
          Q0 (code, ()) m0) xs m Q X
    else exportCnfEntryEnv f as rs xs m Q X

/-- Deterministic `kissat_parse_dimacs_body_impl`-hook environment on `nvM6SatHp`. -/
@[expose] def mkWitnessEnv (code : BitVec 64) (cnfBs : List UInt8)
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
  funext ⟨a1, a2, _⟩ m Q X; simp [mkWitnessEnv, specCast]

private theorem mkWitnessEnv_pre (code : BitVec 64) (cnfBs : List UInt8)
    (h : FullHdr) (vs : ArrVals) :
    mkWitnessEnv code cnfBs h vs "kissat_preprocess" [i64] [i64] =
      (fun (h_arg, ()) m0 Q0 _ =>
        ∃ R0 : Mem 64 → Prop, h_arg = nvM6SatHp ∧
          (SearchPrepMem nvM6SatHp h nvM6ExtInitWords vs ⋆ R0) m0 ∧
          Q0 (code, ()) m0) := by
  funext ⟨a1, _⟩ m Q X; simp [mkWitnessEnv, mkWitnessPreEnv, specCast]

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

private theorem load_hdr_inconsistent {hp : BitVec 64} {h : FullHdr} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (Eq (h.At hp) ⋆ R) m) :
    loadVal m i64 (hp + 1024#64) = some h.inconsistent := by
  rw [Proofs.Internal.hdrAt_eq_dimacs_array64 hp h, sep_assoc] at hm
  have hm' : (array64 (hp + 32) (Proofs.Internal.hdrWords140 h) ⋆ (Eq (h.d.At hp) ⋆ R)) m :=
    sep_ac hm
  have hld := loadVal_array64 (i := 124) (by rw [Proofs.Internal.hdrWords140_len]; decide) hm'
  have hg := Proofs.Internal.hdrWords140_ge105 (i := 124) h (by decide)
  rw [List.getElem?_eq_getElem (by rw [Proofs.Internal.hdrWords140_len]; decide)] at hg
  have hval :
      (Proofs.Internal.hdrWords140 h)[124]'(by rw [Proofs.Internal.hdrWords140_len]; decide) =
      h.inconsistent :=
    Option.some.inj (hg.symm.trans rfl)
  rw [hval] at hld
  simpa only [BitVec.add_assoc, show (32 : BitVec 64) + BitVec.ofNat 64 (8 * 124) = 1024#64 by
    decide] using hld

private theorem nv_loaded_step_to_branch {code : BitVec 64} {cnfBs : List UInt8}
    {h : FullHdr} {vs : ArrVals} {m0 : Mem 64} {Q : Post [i64]}
    (hm0 : (bytes nvM6CnfPtr cnfBs ⋆ SearchPrepMem nvM6SatHp h nvM6ExtInitWords vs ⋆
      exportOutMem nvOutDescPtr nvOutBufPtr 64#64 99#64 ⋆ bytes nvOutBufPtr (List.replicate 64 0) ⋆
      nvSatPad ⋆ region (nvM6SatWorkPtr + BitVec.ofNat 64 nvM6WorkLen) 4080) m0)
    (hcont : ∀ m2,
      (Eq (h.At nvM6SatHp) ⋆ ArrSet h preprocessArrs vs ⋆
        bytes nvOutBufPtr (List.replicate 64 0) ⋆ cell64 (nvOutDescPtr + 16#64) 99#64 ⋆
        (bytes nvM6CnfPtr cnfBs ⋆ array64 (nvM6SatHp - 2304#64) nvM6ExtInitWords ⋆
          cell64 nvOutDescPtr nvOutBufPtr ⋆ cell64 (nvOutDescPtr + 8#64) 64#64 ⋆
          nvSatPad ⋆ region (nvM6SatWorkPtr + BitVec.ofNat 64 nvM6WorkLen) 4080)) m2 →
      wp (mkWitnessEnv code cnfBs h vs) Q (fun _ _ _ _ => False)
        (Expr.let_
          { sig := [i64, i64]
            code := OpCode.cmp CmpOp.eq i64 Ty.bool (by simp)
            args := (Arg.var code, Arg.imm 20#64, ()) } fun pb20 =>
          Expr.jnz (Arg.var pb20.fst)
            (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64])
              "kissat_emit_trivial_cnf_bytes"
              (Arg.var nvOutBufPtr, Arg.var 64#64, Arg.var (nvOutDescPtr + 16#64),
                Arg.imm 1#64, ())
              (fun r => Expr.ret (Arg.var r.fst, ())))
            (Expr.let_
              { sig := [i64, i64]
                code := OpCode.cmp CmpOp.eq i64 Ty.bool (by simp)
                args := (Arg.var code, Arg.imm 10#64, ()) } fun pb10 =>
              Expr.jnz (Arg.var pb10.fst)
                (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64])
                  "kissat_emit_trivial_cnf_bytes"
                  (Arg.var nvOutBufPtr, Arg.var 64#64, Arg.var (nvOutDescPtr + 16#64),
                    Arg.imm 0#64, ())
                  (fun r => Expr.ret (Arg.var r.fst, ())))
                (Expr.let_
                  { sig := [i64, i64]
                    code := OpCode.cmp CmpOp.ne i64 Ty.bool (by simp)
                    args := (Arg.var code, Arg.imm 1#64, ()) } fun pne1 =>
                  Expr.jnz (Arg.var pne1.fst) (Expr.ret (Arg.imm 0#64, ()))
                    (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64])
                      "kissat_export_cnf_bytes"
                      (Arg.var nvM6SatHp, Arg.var nvOutBufPtr, Arg.var 64#64,
                        Arg.var (nvOutDescPtr + 16#64), ())
                      (fun p =>
                        Expr.let_
                          { sig := [i64, i64]
                            code := OpCode.cmp CmpOp.eq i64 Ty.bool (by simp)
                            args := (Arg.var p.fst, Arg.imm 0#64, ()) } fun pb =>
                          Expr.jnz (Arg.var pb.fst)
                            (Expr.group (fun _Js => Blocks.cons
                              (fun (_ : Tup Val []) => Expr.ret (Arg.imm 0#64, ())) Blocks.nil)
                              fun Js =>
                              Expr.let_
                                { sig := [i64, i64]
                                  code := OpCode.add i64
                                  args := (Arg.var nvOutDescPtr, Arg.imm 16#64, ()) } fun p1 =>
                                Expr.load i64 (Arg.var p1.fst) fun ld2 =>
                                  Expr.let_
                                    { sig := [i64, i64]
                                      code := OpCode.cmp CmpOp.ule i64 Ty.bool (by simp)
                                      args := (Arg.var ld2, Arg.var 64#64, ()) } fun pc =>
                                    Expr.jnz (Arg.var pc.fst)
                                      (Expr.let_
                                        { sig := [i64, i64]
                                          code := OpCode.add i64
                                          args := (Arg.var nvOutDescPtr, Arg.imm 16#64, ()) }
                                        fun p2 =>
                                          Expr.store (t := i64) (Arg.imm 0#64) (Arg.var p2.fst)
                                            (Expr.jump Js.fst ()))
                                      (Expr.jump Js.fst ()))
                            (Expr.let_
                              { sig := [i64, i64]
                                code := OpCode.add i64
                                args := (Arg.var nvM6SatHp, Arg.imm 1024#64, ()) } fun pi =>
                              Expr.load i64 (Arg.var pi.fst) fun linc =>
                                Expr.let_
                                  { sig := [i64, i64]
                                    code := OpCode.cmp CmpOp.ne i64 Ty.bool (by simp)
                                    args := (Arg.var linc, Arg.imm 0#64, ()) } fun pne =>
                                  Expr.jnz (Arg.var pne.fst) (Expr.ret (Arg.imm 20#64, ()))
                                    (Expr.ret (Arg.imm 1#64, ())))))))) m2) :
    Func.wp (mkWitnessEnv code cnfBs h vs) kissat_simplify_export_loaded_body
      (nvM6SatHp, nvM6CnfPtr + BitVec.ofNat 64 cnfBs.length, nvOutDescPtr, ()) m0
      Q (fun _ _ _ _ => False) := by
  unfold Func.wp kissat_simplify_export_loaded_body; dsimp only
  have hm0' : (bytes nvM6CnfPtr cnfBs ⋆ Eq (h.At nvM6SatHp) ⋆ ArrSet h preprocessArrs vs ⋆
      (array64 (nvM6SatHp - 2304#64) nvM6ExtInitWords ⋆
        exportOutMem nvOutDescPtr nvOutBufPtr 64#64 99#64 ⋆
        bytes nvOutBufPtr (List.replicate 64 0) ⋆
        nvSatPad ⋆ region (nvM6SatWorkPtr + BitVec.ofNat 64 nvM6WorkLen) 4080)) m0 := by
    unfold SearchPrepMem at hm0; exact sep_ac hm0
  refine wp_call_of_spec _ _ ?_
  rw [mkWitnessEnv_parse]
  refine ⟨_, rfl, rfl, hm0', ?_⟩
  c0_hsteps_nogrp
  have hld_ptr : loadVal m0 i64 nvOutDescPtr = some nvOutBufPtr :=
    loadVal_cell64 (R := bytes nvM6CnfPtr cnfBs ⋆
      SearchPrepMem nvM6SatHp h nvM6ExtInitWords vs ⋆
      cell64 (nvOutDescPtr + 8#64) 64#64 ⋆ cell64 (nvOutDescPtr + 16#64) 99#64 ⋆
      bytes nvOutBufPtr (List.replicate 64 0) ⋆
      nvSatPad ⋆ region (nvM6SatWorkPtr + BitVec.ofNat 64 nvM6WorkLen) 4080)
      (by unfold exportOutMem at hm0; exact sep_ac hm0)
  have hld_cap : loadVal m0 i64 (nvOutDescPtr + 8#64) = some 64#64 :=
    loadVal_cell64 (R := bytes nvM6CnfPtr cnfBs ⋆
      SearchPrepMem nvM6SatHp h nvM6ExtInitWords vs ⋆
      cell64 nvOutDescPtr nvOutBufPtr ⋆ cell64 (nvOutDescPtr + 16#64) 99#64 ⋆
      bytes nvOutBufPtr (List.replicate 64 0) ⋆
      nvSatPad ⋆ region (nvM6SatWorkPtr + BitVec.ofNat 64 nvM6WorkLen) 4080)
      (by unfold exportOutMem at hm0; exact sep_ac hm0)
  refine wp_load_of hld_ptr ?_
  c0_hsteps_nogrp
  refine wp_load_of hld_cap ?_
  c0_hsteps_nogrp
  refine wp_call_of_spec _ _ ?_
  rw [mkWitnessEnv_pre]
  refine ⟨bytes nvM6CnfPtr cnfBs ⋆ exportOutMem nvOutDescPtr nvOutBufPtr 64#64 99#64 ⋆
      bytes nvOutBufPtr (List.replicate 64 0) ⋆
      nvSatPad ⋆ region (nvM6SatWorkPtr + BitVec.ofNat 64 nvM6WorkLen) 4080,
    rfl, sep_ac hm0, ?_⟩
  have hm2_exp : (Eq (h.At nvM6SatHp) ⋆ ArrSet h preprocessArrs vs ⋆
      bytes nvOutBufPtr (List.replicate 64 0) ⋆ cell64 (nvOutDescPtr + 16#64) 99#64 ⋆
      (bytes nvM6CnfPtr cnfBs ⋆ array64 (nvM6SatHp - 2304#64) nvM6ExtInitWords ⋆
        cell64 nvOutDescPtr nvOutBufPtr ⋆ cell64 (nvOutDescPtr + 8#64) 64#64 ⋆
        nvSatPad ⋆ region (nvM6SatWorkPtr + BitVec.ofNat 64 nvM6WorkLen) 4080)) m0 := by
    unfold exportOutMem at hm0'; exact sep_ac hm0'
  exact hcont m0 hm2_exp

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
  refine nv_loaded_step_to_branch nvExportUnitMem_sep fun m2 hm2_exp => ?_
  c0_hsteps_nogrp
  refine wp_call_of_spec _ _ ?_
  rw [mkWitnessEnv_cnf_bytes]
  refine exportCnfEntryEnv_cnf_bytes _ _ _ _ ?_
  refine ⟨nvM6SatHp, shiftDownCnf nvM6SatCnf, [[0]], nvM6UnitHdr, nvM6UnitVs, nvOutBufPtr,
    nvOutDescPtr + 16#64, 99#64, List.replicate 64 0, _, rfl, by decide,
    nvM6Unit_denseBounds, nvM6Unit_arrLens, nvM6Unit_witnessInv, hm2_exp,
    fun ok h3 vs3 outBytes written m3 _ hb3 hlen3 hw3 hl03 _ hcv3 hinc3 hal3 hwl3 _
      har3 _ _ hok _ hok0 hok1 => ?_⟩
  have htrl3 : vs3.trail.length = h3.max_vars.toNat := hlen3 .trail (by decide)
  have har_len3 : vs3.arena.length = h3.arena_cap.toNat := hlen3 .arena (by decide)
  have hcv2 : h3.cur_vars = 2#64 := by rw [hcv3]; rfl
  have hinc0 : h3.inconsistent = 0#64 := by rw [hinc3]; rfl
  have harl0 : h3.arena_len = 0#64 := by rw [hal3]; rfl
  have hwln1 : h3.wlen = 1#64 := by rw [hwl3]; rfl
  have ⟨hmv_lt, hcl_lt, hbs_le⟩ :=
    nv2_exportStateBytes_bounds hb3 htrl3 har_len3 hw3 hl03 hcv2 hinc0 harl0 hwln1
  c0_hsteps_nogrp
  · exfalso
    have ⟨_, hbd, _⟩ := hok0 ‹_›
    have ⟨hweq, hlt64⟩ := hbd hmv_lt hcl_lt
    simp only [List.length_replicate] at hlt64
    omega
  · have hok1' : ok = 1#64 := hok.elim (fun h0 => absurd h0 ‹_›) id
    obtain ⟨hout_eq, hwr_eq, hwr_le, ⟨cnfOut, hpOut, _, huOut⟩, hm3⟩ := hok1 hok1'
    have hm3_f : (Eq (h3.At nvM6SatHp) ⋆
        (ArrSet h3 preprocessArrs vs3 ⋆
          bytes nvOutBufPtr (outBytes ++ (List.replicate 64 (0 : UInt8)).drop written) ⋆
          cell64 (nvOutDescPtr + 16#64) (BitVec.ofNat 64 written) ⋆
          bytes nvM6CnfPtr nvM6SatBytes ⋆
          array64 (nvM6SatHp - 2304#64) nvM6ExtInitWords ⋆ cell64 nvOutDescPtr nvOutBufPtr ⋆
          cell64 (nvOutDescPtr + 8#64) 64#64 ⋆
          nvSatPad ⋆ region (nvM6SatWorkPtr + BitVec.ofNat 64 nvM6WorkLen) 4080)) m3 := sep_ac hm3
    refine wp_load_of (load_hdr_inconsistent hm3_f) ?_
    c0_hsteps_nogrp
    have hwr_pos : 0 < written := by rw [hwr_eq, hout_eq]; exact exportStateBytes_len_pos h3 vs3
    have hwr_le64 : written ≤ 64 := by simpa using hwr_le
    have hu_dim : cnfOut.Unsat → nvM6SatCnf.Unsat :=
      fun hu => shiftDownCnf_unsat nvM6SatCnf_varsPos (huOut hu)
    have hm3_m6 : (bytes nvM6CnfPtr nvM6SatBytes ⋆
        SearchPrepMem nvM6SatHp h3 nvM6ExtInitWords vs3 ⋆
        exportOutMem nvOutDescPtr nvOutBufPtr 64#64 (BitVec.ofNat 64 written) ⋆
        bytes nvOutBufPtr (outBytes ++ List.replicate (64 - written) 0) ⋆
        nvSatPad ⋆ region (nvM6SatWorkPtr + BitVec.ofNat 64 nvM6WorkLen) 4080) m3 := by
      unfold SearchPrepMem exportOutMem
      rw [List.drop_replicate] at hm3
      exact sep_ac hm3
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
  refine nv_loaded_step_to_branch nvExportInconsMem_sep fun m2 hm2_exp => ?_
  c0_hsteps_nogrp
  refine wp_call_of_spec _ _ ?_
  rw [mkWitnessEnv_cnf_bytes]
  refine exportCnfEntryEnv_cnf_bytes _ _ _ _ ?_
  refine ⟨nvM6SatHp, shiftDownCnf nvM6EmptyClCnf, [[]], nvM6InconsHdr, nvM6InconsVs, nvOutBufPtr,
    nvOutDescPtr + 16#64, 99#64, List.replicate 64 0, _, rfl, by decide,
    nvM6Incons_denseBounds, nvM6Incons_arrLens, nvM6Incons_witnessInv, hm2_exp,
    fun ok h3 vs3 outBytes written m3 _ _ _ _ _ _ _ hinc3 _ _ _ _ _ _ hok _ hok0 hok1 => ?_⟩
  have hinc1 : h3.inconsistent = 1#64 := by rw [hinc3]; rfl
  have hinc_ne : h3.inconsistent ≠ 0#64 := by rw [hinc1]; decide
  have hbs : exportStateBytes h3 vs3 = unsatDimacsBytes :=
    exportStateBytes_inconsistent_eq hinc_ne
  c0_hsteps_nogrp
  · exfalso
    have ⟨_, hbd, _⟩ := hok0 ‹_›
    have hmv0 : exportStateMv h3 < dimacsBound := by
      simp [exportStateMv, hinc_ne, dimacsBound]
    have hnc1 : (exportStateClauses h3 vs3).length < dimacsBound := by
      simp [exportStateClauses, hinc_ne, dimacsBound]
    have ⟨hweq, hlt64⟩ := hbd hmv0 hnc1
    rw [hbs, unsatDimacsBytes_len] at hweq
    simp only [List.length_replicate] at hlt64
    omega
  · have hok1' : ok = 1#64 := hok.elim (fun h0 => absurd h0 ‹_›) id
    obtain ⟨hout_eq, hwr_eq, _, _, hm3⟩ := hok1 hok1'
    have hm3_f : (Eq (h3.At nvM6SatHp) ⋆
        (ArrSet h3 preprocessArrs vs3 ⋆
          bytes nvOutBufPtr (outBytes ++ (List.replicate 64 (0 : UInt8)).drop written) ⋆
          cell64 (nvOutDescPtr + 16#64) (BitVec.ofNat 64 written) ⋆
          bytes nvM6CnfPtr nvM6EmptyClBytes ⋆
          array64 (nvM6SatHp - 2304#64) nvM6ExtInitWords ⋆ cell64 nvOutDescPtr nvOutBufPtr ⋆
          cell64 (nvOutDescPtr + 8#64) 64#64 ⋆
          nvSatPad ⋆ region (nvM6SatWorkPtr + BitVec.ofNat 64 nvM6WorkLen) 4080)) m3 := sep_ac hm3
    refine wp_load_of (load_hdr_inconsistent hm3_f) ?_
    c0_hsteps_nogrp
    have h12 : written = 12 := by rw [hwr_eq, hout_eq, hbs, unsatDimacsBytes_len]
    have hm3_m6 : (bytes nvM6CnfPtr nvM6EmptyClBytes ⋆
        SearchPrepMem nvM6SatHp h3 nvM6ExtInitWords vs3 ⋆
        exportOutMem nvOutDescPtr nvOutBufPtr 64#64 12#64 ⋆
        bytes nvOutBufPtr (unsatDimacsBytes ++ List.replicate 52 0) ⋆
        nvSatPad ⋆ region (nvM6SatWorkPtr + BitVec.ofNat 64 nvM6WorkLen) 4080) m3 := by
      unfold SearchPrepMem exportOutMem
      rw [h12, hout_eq, hbs, List.drop_replicate] at hm3
      exact sep_ac hm3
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
  refine nv_loaded_step_to_branch (sep_ac nv_base_sat_mem_sep) fun m2 hm2_exp => ?_
  c0_hsteps_nogrp
  refine wp_call_of_spec _ _ ?_
  rw [mkWitnessEnv_triv]
  refine exportCnfEntryEnv_triv _ _ _ _ ?_
  have hm2_tr : (bytes nvOutBufPtr (List.replicate 64 0) ⋆ cell64 (nvOutDescPtr + 16#64) 99#64 ⋆
      (Eq (nvM6SatHdr.At nvM6SatHp) ⋆ ArrSet nvM6SatHdr preprocessArrs nvM6SatVs ⋆
        bytes nvM6CnfPtr nvM6SatBytes ⋆ array64 (nvM6SatHp - 2304#64) nvM6ExtInitWords ⋆
        cell64 nvOutDescPtr nvOutBufPtr ⋆ cell64 (nvOutDescPtr + 8#64) 64#64 ⋆
        nvSatPad ⋆ region (nvM6SatWorkPtr + BitVec.ofNat 64 nvM6WorkLen) 4080)) m2 :=
    sep_ac hm2_exp
  refine ⟨nvOutBufPtr, nvOutDescPtr + 16#64, 99#64, 0#64, List.replicate 64 0, _,
    rfl, by decide, hm2_tr, fun r m3 h0 hpos => ?_⟩
  have h10_lt : 10 ≤ (List.replicate 64 (0 : UInt8)).length := by decide
  have hr10 : r = 10#64 := (hpos h10_lt).1
  have hm3 := (hpos h10_lt).2
  have hm3_m6 : (bytes nvM6CnfPtr nvM6SatBytes ⋆
      SearchPrepMem nvM6SatHp nvM6SatHdr nvM6ExtInitWords nvM6SatVs ⋆
      exportOutMem nvOutDescPtr nvOutBufPtr 64#64 10#64 ⋆
      bytes nvOutBufPtr (satEmptyDimacsBytes ++ List.replicate 54 0) ⋆
      nvSatPad ⋆ region (nvM6SatWorkPtr + BitVec.ofNat 64 nvM6WorkLen) 4080) m3 := by
    unfold SearchPrepMem exportOutMem
    rw [List.drop_replicate] at hm3
    exact sep_ac hm3
  c0_hsteps_nogrp
  refine ⟨hr10, nvM6SatCnf_not_unsat, ⟨kissatCnfToDimacs [], parseDimacs_satEmptyDimacsBytes,
    fun hunsat => False.elim <| Bool.false_ne_true
      ((hunsat (fun _ => true)).symm.trans (CNF.eval_empty _))⟩, hm3_m6⟩

end

end LeanQbe.T.Examples.Kissat.ExportCnfEntryProof
