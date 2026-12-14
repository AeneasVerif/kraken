/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.HdrRecord
public import LeanQbe.T.Examples.Kissat.Spec.HdrFrame
public import LeanQbe.T.Examples.Kissat.Spec.ArrSet
public import LeanQbe.T.Examples.Kissat.Spec.Arena.Base
public import LeanQbe.T.Examples.Kissat.Spec.Clause.Base
public import LeanQbe.T.Examples.Kissat.Spec.Dense.Base
public import LeanQbe.T.Examples.Kissat.Spec.Watch.Base
public import LeanQbe.T.Examples.Kissat.Spec.Ref.Base
public import LeanQbe.T.Examples.Kissat.Spec.Ref.Dimacs
public import LeanQbe.T.Examples.Kissat.Spec.Ref.Sweep
public import LeanQbe.T.Logic.CanonicalEnv
public import Std.Internal.Sat.CNF.Basic

/-!
# Canonical Upward-Only Specification Module for `Congruence` (`Spec.Congruence`)

Coalesced specification module defining `Congruence` contracts and `specs` matching
`Src.Congruence.fns` 1-to-1 (`0` `Src.*` imports, `0` `Proof.*` imports).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Congruence

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Clause
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch

/-! ## 1. Exact Transitive Array Footprint Lists (`Spec.ArrSet`) -/

/-- Exact `11`-array footprint of `kissat_congruence_merge` (`addBinArrs` + `.repr`). -/
@[expose] def congMergeArrs : List ArrayFieldTag :=
  addBinArrs ++ [.repr]

/-- Exact `3`-array footprint of `kissat_congruence_mark_trail`. -/
@[expose] def congMarkTrailArrs : List ArrayFieldTag :=
  [.trail, .repr, .tarjan_mark]

/-- Exact `19`-array footprint of `kissat_congruence_unit_fold`. -/
@[expose] def congUnitFoldArrs : List ArrayFieldTag :=
  assignUnitArrs ++ [.arena, .watch_vec, .watch_stk, .repr, .tarjan_mark]

/-- Exact `21`-array footprint of `kissat_congruence_equiv_fold`. -/
@[expose] def congEquivFoldArrs : List ArrayFieldTag :=
  congUnitFoldArrs ++ [.wsort, .glue_used]

/-- Exact `7`-array footprint of `kissat_congruence_has_clause_k` and
`kissat_congruence_try_xor_ite`. -/
@[expose] def congHasClauseKArrs : List ArrayFieldTag :=
  [.tmp_lits, .lit_mark, .watch_vec, .watch_stk, .arena, .values, .scratch_buf]

/-- Exact `10`-array footprint of `kissat_congruence_extract_xor_k`. -/
@[expose] def congExtractXorKArrs : List ArrayFieldTag :=
  congHasClauseKArrs ++ [.work_stk1, .work_stk2, .tarjan_reach]

/-- Exact `3`-array footprint of `kissat_congruence_count_binaries` and
`kissat_congruence_match_binary`. -/
@[expose] def congCountBinsArrs : List ArrayFieldTag :=
  [.watch_vec, .watch_stk, .work_stk1]

/-- Exact `13`-array footprint of `kissat_congruence_extract_binaries`. -/
@[expose] def congExtractBinsArrs : List ArrayFieldTag :=
  addBinArrs ++ [.arena, .work_stk1, .scratch_buf]

/-- Exact `23`-array footprint of `kissat_congruence_find_units_equivs`. -/
@[expose] def congFindUnitsArrs : List ArrayFieldTag :=
  congEquivFoldArrs ++ [.lit_mark, .tmp_lits, .scratch_buf]

/-- Exact `21`-array footprint of `kissat_congruence_eval_equiv`. -/
@[expose] def congEvalEquivArrs : List ArrayFieldTag :=
  congEquivFoldArrs ++ [.scratch_buf]

/-- Exact `2`-array footprint of `kissat_congruence_ht_remove`. -/
@[expose] def congHtRemoveArrs : List ArrayFieldTag :=
  [.tmp_lits, .scratch_buf]

/-- Exact `4`-array header footprint of `kissat_cong_save_clear_bins`. -/
@[expose] def congSaveClearBinsArrs : List ArrayFieldTag :=
  [.values, .watch_vec, .watch_stk, .lit_mark]

/-- Exact `13`-array header footprint of `kissat_cong_restore_bins`. -/
@[expose] def congRestoreBinsArrs : List ArrayFieldTag :=
  assignUnitArrs ++ [.watch_vec, .watch_stk]

/-- Exact `9`-array footprint of `kissat_congruence_extract_and_clause`. -/
@[expose] def congExtractAndArrs : List ArrayFieldTag :=
  [.scratch_buf, .work_stk1, .work_stk2, .tmp_lits, .min_clr, .wsort, .watch_vec, .watch_stk,
   .lit_mark]

/-- Exact `13`-array footprint of `kissat_congruence_extract_gates`. -/
@[expose] def congExtractGatesArrs : List ArrayFieldTag :=
  congExtractXorKArrs ++ [.min_clr, .wsort, .red_refs]

/-- Exact `5`-array footprint of `kissat_congruence_match_and`. -/
@[expose] def congMatchAndArrs : List ArrayFieldTag :=
  [.scratch_buf, .repr, .values, .tmp_lits, .lit_mark]

/-- Exact `5`-array footprint of `kissat_congruence_match_xor`. -/
@[expose] def congMatchXorArrs : List ArrayFieldTag :=
  [.scratch_buf, .repr, .values, .tmp_lits, .min_clr]

/-- Exact `1`-array footprint of `kissat_congruence_enqueue_var`. -/
@[expose] def congEnqVarArrs : List ArrayFieldTag :=
  [.scratch_buf]

/-- Exact `24`-array footprint of `kissat_congruence_eval_gate`,
`kissat_congruence_worklist_extract`, and `kissat_congruence_worklist_merge`. -/
@[expose] def congEvalGateArrs : List ArrayFieldTag :=
  congFindUnitsArrs ++ [.min_clr]

/-- Exact `24`-array footprint of `kissat_congruence_forward_subsume`. -/
@[expose] def congFwdSubsumeArrs : List ArrayFieldTag :=
  assignUnitArrs ++ [.arena, .watch_vec, .watch_stk, .repr, .wsort, .lit_mark, .tmp_lits,
    .min_clr, .scratch_buf, .work_stk2]

/-- Exact `4`-array read-only footprint of `kissat_congruence_copy_condbin`. -/
@[expose] def congCopyCondbinArrs : List ArrayFieldTag :=
  [.watch_vec, .watch_stk, .arena, .values]

/-- Exact `10`-array footprint of `kissat_congruence_extract_ites`. -/
@[expose] def congExtractItesArrs : List ArrayFieldTag :=
  [.flags, .values, .arena, .scratch_buf, .tarjan_reach, .watch_vec, .watch_stk, .wsort,
   .work_stk1, .work_stk2]

/-- Exact `29`-array transitive footprint of top-level `kissat_congruence`. -/
@[expose] def congAllArrs : List ArrayFieldTag :=
  assignUnitArrs ++ [.lit_mark, .tmp_lits, .min_clr, .watch_vec, .repr, .arena, .watch_stk,
    .wsort, .glue_used, .work_stk1, .work_stk2, .tarjan_mark, .tarjan_reach, .red_refs,
    .scratch_buf]

/-! ## 2. Capacity Bounds, Literal Marks & Union-Find Predicates -/

/-- Scratch and reducible-ref capacity bounds required across `Congruence`. -/
structure CongCapBounds (h : FullHdr) : Prop where
  scratch_cap_lt : h.scratch_cap.toNat < dimacsBound
  red_cap_lt : h.red_cap.toNat < 2 * dimacsBound

/-- All literal marks `lit_mark[0 ..< 2 * max_vars)` are cleared to `0#8`. -/
@[expose] def CongLitMarksClear (max_vars : Nat) (lm : List (BitVec 8)) : Prop :=
  ∀ l < 2 * max_vars, lm[l]?.getD 0#8 = 0#8

/-- Union-find parent monotonicity (`repr[l] ≤ l`) on `0 ..< nlits`. -/
@[expose] def CongReprWf (nlits : Nat) (repr : List (BitVec 32)) : Prop :=
  nlits ≤ repr.length ∧ ∀ l < nlits, (repr[l]?.getD 0#32).toNat ≤ l

/-- Semantic union-find invariant: parent monotonicity plus `F_cur ⊨ (l ↔ repr[l])`. -/
@[expose] def CongReprInv (F_cur : List (List Nat)) (nlits : Nat)
    (repr : List (BitVec 32)) : Prop :=
  CongReprWf nlits repr ∧
  ∀ l < nlits, LitEquiv (cnfOfClauses F_cur) l (repr[l]?.getD 0#32).toNat

/-- Read-only level-0 `values` domain and unit soundness for `Congruence`. -/
structure CongValsSound (F_cur : List (List Nat)) (cur_vars : Nat)
    (vals : List (BitVec 8)) : Prop where
  domain : ∀ l < 2 * cur_vars,
    vals[l]?.getD 0#8 = 0#8 ∨ vals[l]?.getD 0#8 = 1#8 ∨ vals[l]?.getD 0#8 = 0xFF#8
  true_sound : ∀ l < 2 * cur_vars,
    vals[l]?.getD 0#8 = 1#8 → (cnfOfClauses F_cur).EntailsClause (cnfClause [l])
  false_sound : ∀ l < 2 * cur_vars,
    vals[l]?.getD 0#8 = 0xFF#8 → (cnfOfClauses F_cur).EntailsClause (cnfClause [l ^^^ 1])

/-- Shared dense-mode congruence invariant (`DenseHdrBounds`, `CongCapBounds`,
`CoreWitnessInv`, `ArenaVarsNodup`, `cur_level = 0`, `dense_mode ≠ 0`). -/
structure CongDenseCore (F0 : CNF Nat) (F_cur : List (List Nat))
    (h : FullHdr) (vs : ArrVals) : Prop where
  bounds : DenseHdrBounds h
  caps : CongCapBounds h
  witness : CoreWitnessInv F0 F_cur h vs
  nodup : ArenaVarsNodup h.arena_len.toNat vs.arena
  first_red_ok : FirstReducibleOk h.arena_len.toNat h.first_reducible vs.arena
  cur_level_zero : h.cur_level = 0#64
  dense_nonzero : h.dense_mode ≠ 0#64

/-! ## 3. Pure Gate, Hash-Table, Worklist, Pair-Sort & Conditional-ITE Predicates -/

/-- Boolean XOR sum of literals in `xs` under assignment `α`. -/
@[expose] def xorEvalList (α : Nat → Bool) (xs : List Nat) : Bool :=
  xs.foldr (fun x acc => evalLitVal α x != acc) false

/-- Semantic multi-input XOR gate definition: `g ↔ (xs[0] ⊕ xs[1] ⊕ ...)` in every model. -/
@[expose] def XorListGateDef (f : CNF Nat) (g : Nat) (xs : List Nat) : Prop :=
  ∀ α : Nat → Bool, f.Sat α → evalLitVal α g = xorEvalList α xs

/-- Maximum AND gate arity (`congruenceandarity = 1,000,000`). -/
@[expose] def congAndArityMax : Nat := 1000000

/-- Maximum dynamic power-of-2 `occ_bkt` (`2^22 = 4,194,304`). -/
@[expose] def congOccBktMax : Nat := 4194304

/-- Maximum dynamic congruence hash-table bucket count (`8,388,608`). -/
@[expose] def congHashMaxSz : Nat := 8388608

/-- Garbage gate flag (`CONG_GARB_FLAG = 0x04000000`). -/
@[expose] def congGarbFlag : BitVec 32 := 0x04000000#32

/-- Decoded arity of a gate meta word: 26-bit for `tag = 3` (wide AND), 8-bit otherwise. -/
@[expose] def congGateArity (mword : BitVec 32) : Nat :=
  if (mword >>> 28) = 3#32 then (mword &&& 0x03FFFFFF#32).toNat
  else (mword &&& 0xFF#32).toNat

/-- Physical payload word stride (`3` when collapsed-ITE flag `0x08000000` is set). -/
@[expose] def congGateStride (mword : BitVec 32) : Nat :=
  if (mword &&& 0x08000000#32) ≠ 0#32 then 3 else congGateArity mword

/-- Valid extracted gate parameterized by maximum AND arity `maxA ≤ 1,000,000`. -/
@[expose] def CongGateAt (maxA : Nat) (F_cur : List (List Nat)) (cur_vars : Nat)
    (scr : List (BitVec 32)) (g_len g : Nat) : Prop :=
  ∃ (lhs mword : BitVec 32) (eff_arity : Nat),
    scr[g]? = some lhs ∧ scr[g + 1]? = some mword ∧
    lhs.toNat < 2 * cur_vars ∧
    let tag := (mword >>> 28).toNat
    let arity := congGateArity mword
    let stride := congGateStride mword
    g + 2 + stride ≤ g_len ∧ arity ≤ stride ∧ arity ≤ cur_vars ∧ arity ≤ maxA ∧
    eff_arity ≤ arity ∧
    ((mword &&& 0x08000000#32) ≠ 0#32 → (tag = 0 ∨ tag = 1) ∧ arity = 2) ∧
    (eff_arity < arity → scr[g + 2 + eff_arity]? = some 0xFFFFFFFF#32) ∧
    (∀ k < eff_arity, ∃ r : BitVec 32,
      scr[g + 2 + k]? = some r ∧ r ≠ 0xFFFFFFFF#32 ∧ r.toNat < 2 * cur_vars) ∧
    ((mword &&& congGarbFlag) = 0#32 →
      2 ≤ eff_arity ∧
      (((tag = 0 ∧ 2 ≤ arity ∧ arity ≤ 64 ∨ tag = 3 ∧ 65 ≤ arity) ∧
          AndGateDef (cnfOfClauses F_cur) lhs.toNat
            (((scr.drop (g + 2)).take eff_arity).map BitVec.toNat)) ∨
       (tag = 1 ∧ 2 ≤ arity ∧ arity ≤ 4 ∧
          XorListGateDef (cnfOfClauses F_cur) lhs.toNat
            (((scr.drop (g + 2)).take eff_arity).map BitVec.toNat)) ∨
       (tag = 2 ∧ arity = 3 ∧ eff_arity = 3 ∧
          IteGateDef (cnfOfClauses F_cur) lhs.toNat
            (scr[g + 2]?.getD 0#32).toNat (scr[g + 3]?.getD 0#32).toNat
            (scr[g + 4]?.getD 0#32).toNat)))

/-- Contiguous sequence of valid `CongGateAt maxA` gates in `scr[g ..< g_len)`. -/
inductive CongGateSeqOk (maxA : Nat) (F_cur : List (List Nat)) (cur_vars : Nat)
    (scr : List (BitVec 32)) (g_len : Nat) : Nat → Prop where
  | done : CongGateSeqOk maxA F_cur cur_vars scr g_len g_len
  | step {g : Nat} (hg : CongGateAt maxA F_cur cur_vars scr g_len g) :
      CongGateSeqOk maxA F_cur cur_vars scr g_len
        (g + 2 + congGateStride (scr[g + 1]?.getD 0#32)) →
      CongGateSeqOk maxA F_cur cur_vars scr g_len g

/-- `target` is a gate head reached from `cur` by stepping via `congGateStride`. -/
inductive CongGateInSeq (scr : List (BitVec 32)) (g_len target : Nat) : Nat → Prop where
  | here (hlt : target < g_len) : CongGateInSeq scr g_len target target
  | step {g : Nat} (hlt : g + 1 < g_len) :
      CongGateInSeq scr g_len target (g + 2 + congGateStride (scr[g + 1]?.getD 0#32)) →
      CongGateInSeq scr g_len target g

/-- Every non-empty, non-tombstone hash slot in `scr[ht_off ..< ht_off + ht_sz)` points to a valid
gate. -/
@[expose] def CongHtInv (maxA : Nat) (F_cur : List (List Nat)) (cur_vars : Nat)
    (scr0 scr : List (BitVec 32)) (g_len ht_off ht_sz : Nat) : Prop :=
  ∀ k < ht_sz,
    let ent := scr[ht_off + k]?.getD 0xFFFFFFFF#32
    ent = 0xFFFFFFFF#32 ∨ ent = 0xFFFFFFFE#32 ∨
      (CongGateAt maxA F_cur cur_vars scr0 g_len ent.toNat ∧
       CongGateInSeq scr0 g_len ent.toNat 0)

/-- Clause hash-table invariant on `vs.scratch_buf[ht_off ..< ht_off + ht_sz)` when `64 ≤ ht_sz`. -/
@[expose] def CongClHtInv (h : FullHdr) (vs : ArrVals) (ht_off ht_sz : Nat) : Prop :=
  64 ≤ ht_sz →
    ht_off + ht_sz ≤ h.scratch_cap.toNat ∧
    (∃ p : Nat, 6 ≤ p ∧ ht_sz = 2 ^ p) ∧
    (∃ e < ht_sz, vs.scratch_buf[ht_off + e]? = some 0xFFFFFFFF#32) ∧
    ∀ idx < ht_sz,
      let cr := vs.scratch_buf[ht_off + idx]?.getD 0xFFFFFFFF#32
      cr = 0xFFFFFFFF#32 ∨ cr.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat

/-- Bitset word count for `inq` (`max 1 ((cur_vars + 31) / 32)`). -/
@[expose] def congInqWords (cur_vars : Nat) : Nat :=
  max 1 ((cur_vars + 31) / 32)

/-- Dynamic power-of-2 congruence control layout (`occ_bkt = 2^p ≤ 4,194,304`). -/
@[expose] def CongCtrlLayout (h : FullHdr) (scr : List (BitVec 32)) (g_len ctrl_off occ_bkt
    bkt_off tail_off inq_off q_off ht_off ht_sz : Nat) : Prop :=
  let inq_words := congInqWords h.cur_vars.toNat
  0 < ctrl_off ∧ ctrl_off < h.scratch_cap.toNat ∧ ctrl_off + 12 ≤ h.scratch_cap.toNat ∧
  g_len ≤ ctrl_off ∧ g_len ≤ 0x03FFFFFF ∧
  scr[ctrl_off]?.getD 0#32 = BitVec.ofNat 32 occ_bkt ∧
  scr[ctrl_off + 1]?.getD 0#32 = BitVec.ofNat 32 bkt_off ∧
  scr[ctrl_off + 2]?.getD 0#32 = BitVec.ofNat 32 inq_off ∧
  scr[ctrl_off + 3]?.getD 0#32 = BitVec.ofNat 32 q_off ∧
  scr[ctrl_off + 6]?.getD 0#32 = BitVec.ofNat 32 ht_off ∧
  scr[ctrl_off + 7]?.getD 0#32 = BitVec.ofNat 32 ht_sz ∧
  scr[ctrl_off + 9]?.getD 0#32 = BitVec.ofNat 32 tail_off ∧
  0 < occ_bkt ∧ occ_bkt ≤ congOccBktMax ∧ (∃ p : Nat, 1 ≤ p ∧ p ≤ 22 ∧ occ_bkt = 2 ^ p) ∧
  0 < ht_sz ∧
  ctrl_off + 12 ≤ q_off ∧ q_off + occ_bkt ≤ inq_off ∧
  inq_off + inq_words ≤ tail_off ∧ tail_off + occ_bkt ≤ bkt_off ∧
  bkt_off + occ_bkt ≤ ht_off ∧ ht_off + ht_sz ≤ h.scratch_cap.toNat ∧
  (scr[ctrl_off + 4]?.getD 0#32).toNat < occ_bkt ∧
  (scr[ctrl_off + 5]?.getD 0#32).toNat ≤ occ_bkt ∧
  (∀ k < (scr[ctrl_off + 5]?.getD 0#32).toNat,
    (scr[q_off + ((scr[ctrl_off + 4]?.getD 0#32).toNat + k) % occ_bkt]?.getD 0#32).toNat <
      2 * h.cur_vars.toNat)

/-- Queue context passed to `kissat_congruence_enqueue_var` and `kissat_congruence_eval_equiv`. -/
@[expose] def CongQueueCtx (h : FullHdr) (scr : List (BitVec 32))
    (g_len ctrl_off ht_off ht_sz : Nat) : Prop :=
  ctrl_off = 0 ∨ ctrl_off = h.scratch_cap.toNat ∨
  ∃ occ_bkt bkt_off tail_off inq_off q_off,
    CongCtrlLayout h scr g_len ctrl_off occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz

/-- Pointwise invariant across `n` adjacent `(u32, u32)` pairs stored in `a[0 ..< 2*n)`. -/
@[expose] def CongPairsOk (P : BitVec 32 → BitVec 32 → Prop) (a : List (BitVec 32))
    (n : Nat) : Prop :=
  ∀ k < n, P (a[2 * k]?.getD 0#32) (a[2 * k + 1]?.getD 0#32)

/-- Max-heap property at node `j` within prefix `hi`. -/
@[expose] def MaxHeapAt (xs : List (BitVec 64)) (hi j : Nat) : Prop :=
  (2 * j + 1 < hi → xs[2 * j + 1]?.getD 0#64 ≤ xs[j]?.getD 0#64) ∧
  (2 * j + 2 < hi → xs[2 * j + 2]?.getD 0#64 ≤ xs[j]?.getD 0#64)

/-- Max-heap range invariant on `[lo, hi)`. -/
@[expose] def MaxHeapRange (xs : List (BitVec 64)) (lo hi : Nat) : Prop :=
  ∀ j, lo ≤ j → j < hi → MaxHeapAt xs hi j

/-- Non-decreasing sortedness of `xs` on `[lo, hi)`. -/
@[expose] def SortedRange64 (xs : List (BitVec 64)) (lo hi : Nat) : Prop :=
  ∀ i j, lo ≤ i → i ≤ j → j < hi → xs[i]?.getD 0#64 ≤ xs[j]?.getD 0#64

/-- Packed `(a, b)` conditional binary pair `(lit ∨ a ∨ b)` with distinct variables. -/
@[expose] def CondBinElemOk (F_cur : List (List Nat)) (cur_vars lit : Nat)
    (w : BitVec 64) : Prop :=
  let a := (w >>> 32).toNat
  let b := (w &&& 0xFFFFFFFF#64).toNat
  a < 2 * cur_vars ∧ b < 2 * cur_vars ∧
  a / 2 ≠ b / 2 ∧ a / 2 ≠ lit / 2 ∧ b / 2 ≠ lit / 2 ∧
  (cnfOfClauses F_cur).EntailsClause (cnfClause [lit, a, b])

/-- Packed `(lhs, rhs)` conditional equivalence `¬lit → (lhs ↔ rhs)` with distinct vars. -/
@[expose] def CondEqElemOk (F_cur : List (List Nat)) (cur_vars lit : Nat)
    (w : BitVec 64) : Prop :=
  let lhs := (w >>> 32).toNat
  let rhs := (w &&& 0xFFFFFFFF#64).toNat
  lhs < 2 * cur_vars ∧ rhs < 2 * cur_vars ∧
  lhs / 2 ≠ rhs / 2 ∧ lhs / 2 ≠ lit / 2 ∧ rhs / 2 ≠ lit / 2 ∧
  (cnfOfClauses F_cur).EntailsClause (cnfClause [lit, lhs, litNeg rhs]) ∧
  (cnfOfClauses F_cur).EntailsClause (cnfClause [lit, litNeg lhs, rhs])

/-- Small-footprint specification of `kissat_congruence_find(repr, l)`:
union-find root lookup with path compression preserving `CongReprInv`. -/
@[expose] def congFindSpec : Spec [i64, i32] [i32] :=
  fun (repr_ptr, l, ()) m Q _ =>
    ∃ (F_cur : List (List Nat)) (nlits : Nat) (repr : List (BitVec 32))
      (R : Mem 64 → Prop),
      CongReprInv F_cur nlits repr ∧ l.toNat < nlits ∧
      (array (t := i32) repr_ptr repr ⋆ R) m ∧
      ∀ (r : BitVec 32) (repr' : List (BitVec 32)) (m' : Mem 64),
        repr'.length = repr.length → CongReprInv F_cur nlits repr' →
        r.toNat ≤ l.toNat → r.toNat < nlits → LitEquiv (cnfOfClauses F_cur) l.toNat r.toNat →
        (array (t := i32) repr_ptr repr' ⋆ R) m' → Q (r, ()) m'

/-- Small-footprint `ArrSet` (`11` arrays) specification of `kissat_congruence_merge(h, a, b)`. -/
@[expose] def congMergeSpec : Spec [i64, i32, i32] [.bool] :=
  fun (hp, a, b, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals)
      (ar : List (BitVec 32)) (R : Mem 64 → Prop),
      DenseHdrBounds h ∧ ArrLensOk h congMergeArrs vs ∧
      ClauseTrailOk F0 F_cur h vs ∧
      ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat h.dense_mode
        ar vs.watch_vec vs.watch_stk ∧
      h.cur_level = 0#64 ∧ h.dense_mode ≠ 0#64 ∧
      CongReprInv F_cur (2 * h.cur_vars.toNat) vs.repr ∧
      a.toNat < 2 * h.cur_vars.toNat ∧ b.toNat < 2 * h.cur_vars.toNat ∧
      LitEquiv (cnfOfClauses F_cur) a.toNat b.toNat ∧
      (Eq (h.At hp) ⋆ ArrSet h congMergeArrs vs ⋆ R) m ∧
      ∀ (ch : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        h.CfgEq h' → DenseHdrBounds h' → ArrLensOk h' congMergeArrs vs' →
        ClauseTrailOk F0 F_cur h' vs' →
        ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat h'.dense_mode
          ar vs'.watch_vec vs'.watch_stk →
        h'.cur_level = 0#64 → h'.dense_mode = h.dense_mode →
        h'.cur_vars = h.cur_vars → h'.fuel = h.fuel → h'.arena_len = h.arena_len →
        h'.first_reducible = h.first_reducible →
        h'.tmp_len = h.tmp_len → h'.min_clr_len = h.min_clr_len →
        h'.extend_len = h.extend_len → h'.delayed_len = h.delayed_len →
        h'.d = h.d →
        vs'.frame_trail = vs.frame_trail →
        CongReprInv F_cur (2 * h'.cur_vars.toNat) vs'.repr →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        (Eq (h'.At hp) ⋆ ArrSet h' congMergeArrs vs' ⋆ R) m' → Q (ch, ()) m'

/-- Small-footprint `ArrSet` (`3` arrays) specification of
`kissat_congruence_mark_trail(h, prev_te, ep)`. -/
@[expose] def congMarkTrailSpec : Spec [i64, i64, i32] [] :=
  fun (hp, _prev_te, _ep, ()) m Q _ =>
    ∃ (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      h.max_vars.toNat < 2 * dimacsBound ∧
      h.cur_vars.toNat ≤ h.max_vars.toNat ∧
      h.trail_end.toNat ≤ h.cur_vars.toNat ∧
      ArrLensOk h congMarkTrailArrs vs ∧
      CongReprInv F_cur (2 * h.cur_vars.toNat) vs.repr ∧
      (Eq (h.At hp) ⋆ ArrSet h congMarkTrailArrs vs ⋆ R) m ∧
      ∀ (repr' tmk' : List (BitVec 32)) (m' : Mem 64),
        let vs' := (vs.set .repr repr').set .tarjan_mark tmk'
        ArrLensOk h congMarkTrailArrs vs' →
        CongReprInv F_cur (2 * h.cur_vars.toNat) repr' →
        (Eq (h.At hp) ⋆ ArrSet h congMarkTrailArrs vs' ⋆ R) m' → Q () m'

/-- Small-footprint `ArrSet` (`19` arrays) specification of
`kissat_congruence_unit_fold(h, lit, next_ep)`. -/
@[expose] def congUnitFoldSpec : Spec [i64, i32, i32] [i64] :=
  fun (hp, lit, _next_ep, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals)
      (R : Mem 64 → Prop),
      ArrLensOk h congUnitFoldArrs vs ∧
      CongDenseCore F0 F_cur h vs ∧
      CongReprInv F_cur (2 * h.cur_vars.toNat) vs.repr ∧
      (lit = 0xFFFFFFFF#32 ∨ (lit.toNat < 2 * h.cur_vars.toNat ∧
        (cnfOfClauses F_cur).EntailsClause (cnfClause [lit.toNat]))) ∧
      (Eq (h.At hp) ⋆ ArrSet h congUnitFoldArrs vs ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        h.CfgEq h' → ArrLensOk h' congUnitFoldArrs vs' →
        CongDenseCore F0 F_cur h' vs' →
        h'.cur_vars = h.cur_vars → h'.fuel = h.fuel → h'.arena_len = h.arena_len →
        h'.tmp_len = h.tmp_len → h'.min_clr_len = h.min_clr_len →
        h'.extend_len = h.extend_len → h'.delayed_len = h.delayed_len → h'.d = h.d →
        arenaClauseRefs vs'.arena h'.arena_len.toNat =
          arenaClauseRefs vs.arena h.arena_len.toNat →
        CongReprInv F_cur (2 * h'.cur_vars.toNat) vs'.repr →
        (r = 0#64 ∨ r = 1#64 ∨ r = 2#64) →
        (r = 2#64 → h'.inconsistent ≠ 0#64 ∧ F0.Unsat) →
        (Eq (h'.At hp) ⋆ ArrSet h' congUnitFoldArrs vs' ⋆ R) m' → Q (r, ()) m'

/-- Small-footprint `ArrSet` (`1` array) specification of
`kissat_congruence_enqueue_var(h, ctrl_off, lit)`. -/
@[expose] def congEnqVarSpec : Spec [i64, i64, i32] [] :=
  fun (hp, ctrl_off, _lit, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (g_len ht_off ht_sz : Nat) (R : Mem 64 → Prop),
      h.cur_vars.toNat ≤ h.max_vars.toNat ∧
      h.scratch_cap.toNat < dimacsBound ∧
      ArrLensOk h congEnqVarArrs vs ∧
      CongQueueCtx h vs.scratch_buf g_len ctrl_off.toNat ht_off ht_sz ∧
      (Eq (h.At hp) ⋆ ArrSet h congEnqVarArrs vs ⋆ R) m ∧
      ∀ (scr' : List (BitVec 32)) (m' : Mem 64),
        scr'.length = h.scratch_cap.toNat →
        CongQueueCtx h scr' g_len ctrl_off.toNat ht_off ht_sz →
        ((ctrl_off.toNat = 0 ∨ h.scratch_cap.toNat ≤ ctrl_off.toNat) →
          scr' = vs.scratch_buf) →
        (∀ occ_bkt bkt_off tail_off inq_off q_off,
          CongCtrlLayout h vs.scratch_buf g_len ctrl_off.toNat occ_bkt bkt_off tail_off
            inq_off q_off ht_off ht_sz →
          scr'[ctrl_off.toNat]? = some (BitVec.ofNat 32 occ_bkt) ∧
          scr'[ctrl_off.toNat + 1]? = some (BitVec.ofNat 32 bkt_off) ∧
          scr'[ctrl_off.toNat + 2]? = some (BitVec.ofNat 32 inq_off) ∧
          scr'[ctrl_off.toNat + 3]? = some (BitVec.ofNat 32 q_off) ∧
          scr'[ctrl_off.toNat + 4]? = vs.scratch_buf[ctrl_off.toNat + 4]? ∧
          scr'[ctrl_off.toNat + 6]? = some (BitVec.ofNat 32 ht_off) ∧
          scr'[ctrl_off.toNat + 7]? = some (BitVec.ofNat 32 ht_sz) ∧
          scr'[ctrl_off.toNat + 8]? = vs.scratch_buf[ctrl_off.toNat + 8]? ∧
          scr'[ctrl_off.toNat + 9]? = some (BitVec.ofNat 32 tail_off) ∧
          scr'[ctrl_off.toNat + 10]? = vs.scratch_buf[ctrl_off.toNat + 10]? ∧
          scr'[ctrl_off.toNat + 11]? = vs.scratch_buf[ctrl_off.toNat + 11]? ∧
          (∀ idx, idx ≠ ctrl_off.toNat + 5 →
            ¬ (q_off ≤ idx ∧ idx < q_off + occ_bkt) →
            ¬ (inq_off ≤ idx ∧ idx < inq_off + congInqWords h.cur_vars.toNat) →
            scr'[idx]? = vs.scratch_buf[idx]?)) →
        (Eq (h.At hp) ⋆ ArrSet h congEnqVarArrs (vs.set .scratch_buf scr') ⋆ R) m' →
        Q () m'

/-- Small-footprint `ArrSet` (`20` arrays) specification of
`kissat_congruence_equiv_fold(h, a, b, next_ep)`. -/
@[expose] def congEquivFoldSpec : Spec [i64, i32, i32, i32] [i64] :=
  fun (hp, a, b, _next_ep, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals)
      (R : Mem 64 → Prop),
      ArrLensOk h congEquivFoldArrs vs ∧
      CongDenseCore F0 F_cur h vs ∧
      CongReprInv F_cur (2 * h.cur_vars.toNat) vs.repr ∧
      a.toNat < 2 * h.cur_vars.toNat ∧ b.toNat < 2 * h.cur_vars.toNat ∧
      LitEquiv (cnfOfClauses F_cur) a.toNat b.toNat ∧
      (Eq (h.At hp) ⋆ ArrSet h congEquivFoldArrs vs ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        h.CfgEq h' → ArrLensOk h' congEquivFoldArrs vs' →
        CongDenseCore F0 F_cur h' vs' →
        h'.cur_vars = h.cur_vars → h'.fuel = h.fuel → h'.arena_len = h.arena_len →
        h'.tmp_len = h.tmp_len → h'.min_clr_len = h.min_clr_len →
        h'.extend_len = h.extend_len → h'.delayed_len = h.delayed_len → h'.d = h.d →
        arenaClauseRefs vs'.arena h'.arena_len.toNat =
          arenaClauseRefs vs.arena h.arena_len.toNat →
        CongReprInv F_cur (2 * h'.cur_vars.toNat) vs'.repr →
        (r = 0#64 ∨ r = 1#64 ∨ r = 2#64) →
        (r = 2#64 → h'.inconsistent ≠ 0#64 ∧ F0.Unsat) →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        (Eq (h'.At hp) ⋆ ArrSet h' congEquivFoldArrs vs' ⋆ R) m' → Q (r, ()) m'

/-- Small-footprint `ArrSet` (`21` arrays) specification of
`kissat_congruence_eval_equiv(h, a, b, next_ep, ctrl_off)`. -/
@[expose] def congEvalEquivSpec : Spec [i64, i32, i32, i32, i64] [i64] :=
  fun (hp, a, b, _next_ep, ctrl_off, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals)
      (g_len ht_off ht_sz : Nat) (R : Mem 64 → Prop),
      ArrLensOk h congEvalEquivArrs vs ∧
      CongDenseCore F0 F_cur h vs ∧
      CongReprInv F_cur (2 * h.cur_vars.toNat) vs.repr ∧
      a.toNat < 2 * h.cur_vars.toNat ∧ b.toNat < 2 * h.cur_vars.toNat ∧
      LitEquiv (cnfOfClauses F_cur) a.toNat b.toNat ∧
      CongQueueCtx h vs.scratch_buf g_len ctrl_off.toNat ht_off ht_sz ∧
      (Eq (h.At hp) ⋆ ArrSet h congEvalEquivArrs vs ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        h.CfgEq h' → ArrLensOk h' congEvalEquivArrs vs' →
        CongDenseCore F0 F_cur h' vs' →
        h'.cur_vars = h.cur_vars → h'.fuel = h.fuel → h'.arena_len = h.arena_len →
        h'.tmp_len = h.tmp_len → h'.min_clr_len = h.min_clr_len →
        h'.extend_len = h.extend_len → h'.delayed_len = h.delayed_len → h'.d = h.d →
        arenaClauseRefs vs'.arena h'.arena_len.toNat =
          arenaClauseRefs vs.arena h.arena_len.toNat →
        CongReprInv F_cur (2 * h'.cur_vars.toNat) vs'.repr →
        CongQueueCtx h' vs'.scratch_buf g_len ctrl_off.toNat ht_off ht_sz →
        ((ctrl_off.toNat = 0 ∨ h.scratch_cap.toNat ≤ ctrl_off.toNat) →
          vs'.scratch_buf = vs.scratch_buf) →
        (∀ occ_bkt bkt_off tail_off inq_off q_off,
          CongCtrlLayout h vs.scratch_buf g_len ctrl_off.toNat occ_bkt bkt_off tail_off
            inq_off q_off ht_off ht_sz →
          vs'.scratch_buf[ctrl_off.toNat]? = some (BitVec.ofNat 32 occ_bkt) ∧
          vs'.scratch_buf[ctrl_off.toNat + 1]? = some (BitVec.ofNat 32 bkt_off) ∧
          vs'.scratch_buf[ctrl_off.toNat + 2]? = some (BitVec.ofNat 32 inq_off) ∧
          vs'.scratch_buf[ctrl_off.toNat + 3]? = some (BitVec.ofNat 32 q_off) ∧
          vs'.scratch_buf[ctrl_off.toNat + 4]? = vs.scratch_buf[ctrl_off.toNat + 4]? ∧
          vs'.scratch_buf[ctrl_off.toNat + 6]? = some (BitVec.ofNat 32 ht_off) ∧
          vs'.scratch_buf[ctrl_off.toNat + 7]? = some (BitVec.ofNat 32 ht_sz) ∧
          vs'.scratch_buf[ctrl_off.toNat + 8]? = vs.scratch_buf[ctrl_off.toNat + 8]? ∧
          vs'.scratch_buf[ctrl_off.toNat + 9]? = some (BitVec.ofNat 32 tail_off) ∧
          vs'.scratch_buf[ctrl_off.toNat + 10]? = vs.scratch_buf[ctrl_off.toNat + 10]? ∧
          vs'.scratch_buf[ctrl_off.toNat + 11]? = vs.scratch_buf[ctrl_off.toNat + 11]? ∧
          (∀ idx, idx ≠ ctrl_off.toNat + 5 →
            ¬ (q_off ≤ idx ∧ idx < q_off + occ_bkt) →
            ¬ (inq_off ≤ idx ∧ idx < inq_off + congInqWords h.cur_vars.toNat) →
            vs'.scratch_buf[idx]? = vs.scratch_buf[idx]?)) →
        (r = 0#64 ∨ r = 1#64 ∨ r = 2#64) →
        (r = 2#64 → h'.inconsistent ≠ 0#64 ∧ F0.Unsat) →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        (Eq (h'.At hp) ⋆ ArrSet h' congEvalEquivArrs vs' ⋆ R) m' → Q (r, ()) m'

/-- Pure `array (t := i32)` specification of `kissat_congruence_emit_xor(scr, g_len, x0, x1, x2)`.
-/
@[expose] def congEmitXorSpec : Spec [i64, i64, i32, i32, i32] [i64] :=
  fun (scr_ptr, g_len, x0, x1, x2, ()) m Q _ =>
    ∃ (maxA : Nat) (F_cur : List (List Nat)) (cur_vars : Nat) (scr : List (BitVec 32))
      (R : Mem 64 → Prop),
      2 ≤ maxA ∧ maxA ≤ congAndArityMax ∧
      x0.toNat < 2 * cur_vars ∧ x1.toNat < 2 * cur_vars ∧ x2.toNat < 2 * cur_vars ∧
      2 ≤ cur_vars ∧ g_len.toNat + 4 ≤ scr.length ∧ scr.length < 2 ^ 32 ∧
      XorGateDef (cnfOfClauses F_cur) (litNeg x0.toNat) x1.toNat x2.toNat ∧
      CongGateSeqOk maxA F_cur cur_vars scr g_len.toNat 0 ∧
      (array (t := i32) scr_ptr scr ⋆ R) m ∧
      ∀ (scr' : List (BitVec 32)) (m' : Mem 64),
        scr'.length = scr.length →
        (∀ idx < g_len.toNat, scr'[idx]? = scr[idx]?) →
        (∀ idx, g_len.toNat + 4 ≤ idx → scr'[idx]? = scr[idx]?) →
        CongGateSeqOk maxA F_cur cur_vars scr' (g_len.toNat + 4) 0 →
        (array (t := i32) scr_ptr scr' ⋆ R) m' → Q (g_len + 4#64, ()) m'

/-- Small-footprint `ArrSet` (`7` arrays) specification of
`kissat_congruence_has_clause_k(h, k, ht_off, ht_sz)`. -/
@[expose] def congHasClauseKSpec : Spec [i64, i32, i64, i64] [.bool] :=
  fun (hp, k, ht_off, ht_sz, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals)
      (R : Mem 64 → Prop),
      DenseHdrBounds h ∧ CongCapBounds h ∧ ArrLensOk h congHasClauseKArrs vs ∧
      ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat h.dense_mode
        vs.arena vs.watch_vec vs.watch_stk ∧
      (∀ l < 2 * h.cur_vars.toNat,
        vs.values[l]?.getD 0#8 = 0#8 ∨ vs.values[l]?.getD 0#8 = 1#8 ∨
        vs.values[l]?.getD 0#8 = 0xFF#8) ∧
      (∀ l < 2 * h.cur_vars.toNat, vs.values[l]?.getD 0#8 = 0xFF#8 →
        (cnfOfClauses F_cur).EntailsClause (cnfClause [l ^^^ 1])) ∧
      ExtUnsatSound F0 h.cur_vars.toNat F_cur ∧
      CongLitMarksClear h.max_vars.toNat vs.lit_mark ∧
      h.cur_level = 0#64 ∧ 3 ≤ k.toNat ∧ k.toNat ≤ 5 ∧ k.toNat ≤ h.cur_vars.toNat ∧
      CongClHtInv h vs ht_off.toNat ht_sz.toNat ∧
      (∀ i < k.toNat, (vs.tmp_lits[i]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) ∧
      (∀ i j, i < j → j < k.toNat →
        (vs.tmp_lits[i]?.getD 0#32).toNat / 2 ≠ (vs.tmp_lits[j]?.getD 0#32).toNat / 2) ∧
      (Eq (h.At hp) ⋆ ArrSet h congHasClauseKArrs vs ⋆ R) m ∧
      ∀ (ok : Bool) (lm' : List (BitVec 8)) (m' : Mem 64),
        let vs' := vs.set .lit_mark lm'
        lm'.length = 2 * h.max_vars.toNat →
        CongLitMarksClear h.max_vars.toNat lm' →
        (ok = true → (cnfOfClauses F_cur).EntailsClause
          (cnfClause ((List.range k.toNat).map fun i => (vs.tmp_lits[i]?.getD 0#32).toNat))) →
        (Eq (h.At hp) ⋆ ArrSet h congHasClauseKArrs vs' ⋆ R) m' → Q (ok, ()) m'

/-- Pure `array (t := i32)` specification of
`kissat_congruence_emit_xor4(scr, g_len, x0, x1, x2, x3)`. -/
@[expose] def congEmitXor4Spec : Spec [i64, i64, i32, i32, i32, i32] [i64] :=
  fun (scr_ptr, g_len, x0, x1, x2, x3, ()) m Q _ =>
    ∃ (maxA : Nat) (F_cur : List (List Nat)) (cur_vars : Nat) (scr : List (BitVec 32))
      (R : Mem 64 → Prop),
      3 ≤ maxA ∧ maxA ≤ congAndArityMax ∧
      x0.toNat < 2 * cur_vars ∧ x1.toNat < 2 * cur_vars ∧
      x2.toNat < 2 * cur_vars ∧ x3.toNat < 2 * cur_vars ∧
      3 ≤ cur_vars ∧ g_len.toNat + 5 ≤ scr.length ∧ scr.length < 2 ^ 32 ∧
      XorListGateDef (cnfOfClauses F_cur) (litNeg x0.toNat) [x1.toNat, x2.toNat, x3.toNat] ∧
      CongGateSeqOk maxA F_cur cur_vars scr g_len.toNat 0 ∧
      (array (t := i32) scr_ptr scr ⋆ R) m ∧
      ∀ (scr' : List (BitVec 32)) (m' : Mem 64),
        scr'.length = scr.length →
        (∀ idx < g_len.toNat, scr'[idx]? = scr[idx]?) →
        (∀ idx, g_len.toNat + 5 ≤ idx → scr'[idx]? = scr[idx]?) →
        CongGateSeqOk maxA F_cur cur_vars scr' (g_len.toNat + 5) 0 →
        (array (t := i32) scr_ptr scr' ⋆ R) m' → Q (g_len + 5#64, ()) m'

/-- Small-footprint `ArrSet` (`10` arrays) specification of
`kissat_congruence_extract_xor_k(h, k_neg, g_len, g_cap, ht_off, ht_sz)`. -/
@[expose] def congExtractXorKSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (hp, k_neg, g_len, g_cap, ht_off, ht_sz, ()) m Q _ =>
    let k : BitVec 32 := k_neg.setWidth 32
    let neg_p : BitVec 32 := (k_neg >>> 32).setWidth 32
    ∃ (maxA : Nat) (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals)
      (R : Mem 64 → Prop),
      4 ≤ maxA ∧ maxA ≤ congAndArityMax ∧
      DenseHdrBounds h ∧ CongCapBounds h ∧ ArrLensOk h congExtractXorKArrs vs ∧
      ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat h.dense_mode
        vs.arena vs.watch_vec vs.watch_stk ∧
      (∀ l < 2 * h.cur_vars.toNat,
        vs.values[l]?.getD 0#8 = 0#8 ∨ vs.values[l]?.getD 0#8 = 1#8 ∨
        vs.values[l]?.getD 0#8 = 0xFF#8) ∧
      (∀ l < 2 * h.cur_vars.toNat, vs.values[l]?.getD 0#8 = 0xFF#8 →
        (cnfOfClauses F_cur).EntailsClause (cnfClause [l ^^^ 1])) ∧
      ExtUnsatSound F0 h.cur_vars.toNat F_cur ∧
      CongLitMarksClear h.max_vars.toNat vs.lit_mark ∧
      h.cur_level = 0#64 ∧ 3 ≤ k.toNat ∧ k.toNat ≤ 5 ∧ k.toNat ≤ h.cur_vars.toNat ∧
      g_len.toNat ≤ g_cap.toNat ∧ g_cap.toNat ≤ h.scratch_cap.toNat ∧
      CongClHtInv h vs ht_off.toNat ht_sz.toNat ∧
      CongGateSeqOk maxA F_cur h.cur_vars.toNat vs.scratch_buf g_len.toNat 0 ∧
      (∀ i < k.toNat, (vs.work_stk2[i]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) ∧
      (neg_p &&& 1#32).toNat = (List.range k.toNat).foldl
        (fun acc i => acc ^^^ ((vs.work_stk2[i]?.getD 0#32).toNat % 2)) 0 ∧
      (cnfOfClauses F_cur).EntailsClause (cnfClause
        ((List.range k.toNat).map fun i => (vs.work_stk2[i]?.getD 0#32).toNat)) ∧
      (Eq (h.At hp) ⋆ ArrSet h congExtractXorKArrs vs ⋆ R) m ∧
      ∀ (ret : BitVec 64) (tmp' : List (BitVec 32)) (lm' : List (BitVec 8))
        (scr' : List (BitVec 32)) (m' : Mem 64),
        let vs' := ((vs.set .tmp_lits tmp').set .lit_mark lm').set .scratch_buf scr'
        tmp'.length = h.max_vars.toNat → lm'.length = 2 * h.max_vars.toNat →
        scr'.length = h.scratch_cap.toNat →
        CongLitMarksClear h.max_vars.toNat lm' →
        g_len.toNat ≤ ret.toNat → ret.toNat ≤ g_cap.toNat →
        (∀ idx < g_len.toNat, scr'[idx]? = vs.scratch_buf[idx]?) →
        (∀ idx, g_cap.toNat ≤ idx → scr'[idx]? = vs.scratch_buf[idx]?) →
        CongGateSeqOk maxA F_cur h.cur_vars.toNat scr' ret.toNat 0 →
        (Eq (h.At hp) ⋆ ArrSet h congExtractXorKArrs vs' ⋆ R) m' → Q (ret, ()) m'

/-- Small-footprint `ArrSet` (`7` arrays) specification of
`kissat_congruence_try_xor_ite(h, ab, c, g_len_cap, ht_off, ht_sz)`. -/
@[expose] def congTryXorIteSpec : Spec [i64, i64, i32, i64, i64, i64] [i64] :=
  fun (hp, ab, cl, g_len_cap, ht_off, ht_sz, ()) m Q _ =>
    let a : BitVec 32 := ab.setWidth 32
    let b : BitVec 32 := (ab >>> 32).setWidth 32
    let g_len : BitVec 64 := g_len_cap &&& 0xFFFFFFFF#64
    let g_cap : BitVec 64 := g_len_cap >>> 32
    ∃ (maxA : Nat) (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals)
      (R : Mem 64 → Prop),
      2 ≤ maxA ∧ maxA ≤ congAndArityMax ∧
      DenseHdrBounds h ∧ CongCapBounds h ∧ ArrLensOk h congHasClauseKArrs vs ∧
      ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat h.dense_mode
        vs.arena vs.watch_vec vs.watch_stk ∧
      (∀ l < 2 * h.cur_vars.toNat,
        vs.values[l]?.getD 0#8 = 0#8 ∨ vs.values[l]?.getD 0#8 = 1#8 ∨
        vs.values[l]?.getD 0#8 = 0xFF#8) ∧
      (∀ l < 2 * h.cur_vars.toNat, vs.values[l]?.getD 0#8 = 0xFF#8 →
        (cnfOfClauses F_cur).EntailsClause (cnfClause [l ^^^ 1])) ∧
      ExtUnsatSound F0 h.cur_vars.toNat F_cur ∧
      CongLitMarksClear h.max_vars.toNat vs.lit_mark ∧
      h.cur_level = 0#64 ∧
      a.toNat < 2 * h.cur_vars.toNat ∧ b.toNat < 2 * h.cur_vars.toNat ∧
      cl.toNat < 2 * h.cur_vars.toNat ∧
      a.toNat / 2 ≠ b.toNat / 2 ∧ a.toNat / 2 ≠ cl.toNat / 2 ∧ b.toNat / 2 ≠ cl.toNat / 2 ∧
      (cnfOfClauses F_cur).EntailsClause (cnfClause [a.toNat, b.toNat, cl.toNat]) ∧
      g_len.toNat + 5 ≤ g_cap.toNat ∧ g_cap.toNat ≤ h.scratch_cap.toNat ∧
      CongClHtInv h vs ht_off.toNat ht_sz.toNat ∧
      CongGateSeqOk maxA F_cur h.cur_vars.toNat vs.scratch_buf g_len.toNat 0 ∧
      (Eq (h.At hp) ⋆ ArrSet h congHasClauseKArrs vs ⋆ R) m ∧
      ∀ (ret : BitVec 64) (tmp' : List (BitVec 32)) (lm' : List (BitVec 8))
        (scr' : List (BitVec 32)) (m' : Mem 64),
        let vs' := ((vs.set .tmp_lits tmp').set .lit_mark lm').set .scratch_buf scr'
        tmp'.length = h.max_vars.toNat → lm'.length = 2 * h.max_vars.toNat →
        scr'.length = h.scratch_cap.toNat →
        CongLitMarksClear h.max_vars.toNat lm' →
        g_len.toNat ≤ ret.toNat → ret.toNat ≤ g_cap.toNat →
        (∀ idx < g_len.toNat, scr'[idx]? = vs.scratch_buf[idx]?) →
        (∀ idx, g_cap.toNat ≤ idx → scr'[idx]? = vs.scratch_buf[idx]?) →
        CongGateSeqOk maxA F_cur h.cur_vars.toNat scr' ret.toNat 0 →
        (Eq (h.At hp) ⋆ ArrSet h congHasClauseKArrs vs' ⋆ R) m' → Q (ret, ()) m'

/-- Small-footprint `ArrSet` (`3` arrays) specification of
`kissat_congruence_count_binaries(h)`. -/
@[expose] def congCountBinsSpec : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      WatchHdrBounds h ∧ ArrLensOk h congCountBinsArrs vs ∧
      (∀ l < 2 * h.cur_vars.toNat,
        watchOff vs.watch_vec l + watchSize vs.watch_vec l ≤ h.wcap.toNat) ∧
      (Eq (h.At hp) ⋆ ArrSet h congCountBinsArrs vs ⋆ R) m ∧
      ∀ (ws1' : List (BitVec 32)) (m' : Mem 64),
        ws1'.length = 2 * h.max_vars.toNat →
        (Eq (h.At hp) ⋆ ArrSet h congCountBinsArrs (vs.set .work_stk1 ws1') ⋆ R) m' → Q () m'

/-- Small-footprint `ArrSet` (`3` arrays, read-only) specification of
`kissat_congruence_match_binary(h, x, l, k)`. -/
@[expose] def congMatchBinarySpec : Spec [i64, i32, i32, i32] [.bool] :=
  fun (hp, x, l, k, ()) m Q _ =>
    ∃ (F_cur : List (List Nat)) (h : FullHdr) (alen : Nat) (ar : List (BitVec 32))
      (vs : ArrVals) (R : Mem 64 → Prop),
      WatchHdrBounds h ∧ ArrLensOk h congCountBinsArrs vs ∧
      ModeWatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat h.dense_mode
        ar vs.watch_vec vs.watch_stk ∧
      x.toNat < 2 * h.cur_vars.toNat ∧
      (Eq (h.At hp) ⋆ ArrSet h congCountBinsArrs vs ⋆ R) m ∧
      ∀ ok : Bool,
        (ok = true →
          (cnfOfClauses F_cur).EntailsClause (cnfClause [x.toNat ^^^ 1, l.toNat]) ∨
          (cnfOfClauses F_cur).EntailsClause (cnfClause [x.toNat ^^^ 1, k.toNat])) →
        Q (ok, ()) m

/-- Pure `array (t := i32)` specification of
`kissat_congruence_sift_lex_pairs(scr, start, n)`. -/
@[expose] def congSiftLexPairsSpec : Spec [i64, i64, i64] [] :=
  fun (ap, start, n, ()) m Q _ =>
    ∃ (P : BitVec 32 → BitVec 32 → Prop) (a : List (BitVec 32)) (R : Mem 64 → Prop),
      start.toNat < n.toNat ∧ 2 * n.toNat ≤ a.length ∧ a.length < 2 ^ 61 ∧
      CongPairsOk P a n.toNat ∧ (array (t := i32) ap a ⋆ R) m ∧
      ∀ a' m',
        a'.length = a.length → CongPairsOk P a' n.toNat →
        (∀ idx, 2 * n.toNat ≤ idx → a'[idx]? = a[idx]?) →
        (array (t := i32) ap a' ⋆ R) m' → Q () m'

/-- Pure `array (t := i32)` specification of
`kissat_congruence_sort_lex_pairs(scr, np)`. -/
@[expose] def congSortLexPairsSpec : Spec [i64, i64] [] :=
  fun (ap, np, ()) m Q _ =>
    ∃ (P : BitVec 32 → BitVec 32 → Prop) (a : List (BitVec 32)) (R : Mem 64 → Prop),
      (∀ x y, P x y → P y x) ∧
      2 * np.toNat ≤ a.length ∧ a.length < 2 ^ 61 ∧
      CongPairsOk P a np.toNat ∧ (array (t := i32) ap a ⋆ R) m ∧
      ∀ a' m',
        a'.length = a.length → CongPairsOk P a' np.toNat →
        (∀ idx, 2 * np.toNat ≤ idx → a'[idx]? = a[idx]?) →
        (array (t := i32) ap a' ⋆ R) m' → Q () m'

/-- Small-footprint `ArrSet` (`13` arrays) specification of
`kissat_congruence_extract_binaries(h, tick_lim)`. -/
@[expose] def congExtractBinariesSpec : Spec [i64, i64] [i64] :=
  fun (hp, _tick_lim, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals)
      (R : Mem 64 → Prop),
      ArrLensOk h congExtractBinsArrs vs ∧
      CongDenseCore F0 F_cur h vs ∧
      (Eq (h.At hp) ⋆ ArrSet h congExtractBinsArrs vs ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        h.CfgEq h' → ArrLensOk h' congExtractBinsArrs vs' →
        CongDenseCore F0 F_cur h' vs' →
        h'.cur_vars = h.cur_vars → h'.fuel = h.fuel → h'.arena_len = h.arena_len →
        h'.tmp_len = h.tmp_len → h'.min_clr_len = h.min_clr_len →
        h'.extend_len = h.extend_len → h'.delayed_len = h.delayed_len → h'.d = h.d →
        vs'.arena = vs.arena → vs'.frame_trail = vs.frame_trail →
        (r = 1#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        (Eq (h'.At hp) ⋆ ArrSet h' congExtractBinsArrs vs' ⋆ R) m' → Q (r, ()) m'

/-- Small-footprint `ArrSet` (`23` arrays) specification of
`kissat_congruence_find_units_equivs(h, ctrl_off)`. -/
@[expose] def congFindUnitsEquivsSpec : Spec [i64, i64] [i64] :=
  fun (hp, ctrl_off, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals)
      (g_len ht_off ht_sz : Nat) (R : Mem 64 → Prop),
      ArrLensOk h congFindUnitsArrs vs ∧
      CongDenseCore F0 F_cur h vs ∧
      CongLitMarksClear h.max_vars.toNat vs.lit_mark ∧
      CongReprInv F_cur (2 * h.cur_vars.toNat) vs.repr ∧
      CongQueueCtx h vs.scratch_buf g_len ctrl_off.toNat ht_off ht_sz ∧
      (Eq (h.At hp) ⋆ ArrSet h congFindUnitsArrs vs ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        h.CfgEq h' → ArrLensOk h' congFindUnitsArrs vs' →
        CongDenseCore F0 F_cur h' vs' →
        CongLitMarksClear h'.max_vars.toNat vs'.lit_mark →
        h'.cur_vars = h.cur_vars → h'.fuel = h.fuel → h'.arena_len = h.arena_len →
        h'.tmp_len = h.tmp_len → h'.min_clr_len = h.min_clr_len →
        h'.extend_len = h.extend_len → h'.delayed_len = h.delayed_len → h'.d = h.d →
        arenaClauseRefs vs'.arena h'.arena_len.toNat =
          arenaClauseRefs vs.arena h.arena_len.toNat →
        CongReprInv F_cur (2 * h'.cur_vars.toNat) vs'.repr →
        CongQueueCtx h' vs'.scratch_buf g_len ctrl_off.toNat ht_off ht_sz →
        ((ctrl_off.toNat = 0 ∨ h.scratch_cap.toNat ≤ ctrl_off.toNat) →
          vs'.scratch_buf = vs.scratch_buf) →
        (∀ occ_bkt bkt_off tail_off inq_off q_off,
          CongCtrlLayout h vs.scratch_buf g_len ctrl_off.toNat occ_bkt bkt_off tail_off
            inq_off q_off ht_off ht_sz →
          vs'.scratch_buf[ctrl_off.toNat]? = some (BitVec.ofNat 32 occ_bkt) ∧
          vs'.scratch_buf[ctrl_off.toNat + 1]? = some (BitVec.ofNat 32 bkt_off) ∧
          vs'.scratch_buf[ctrl_off.toNat + 2]? = some (BitVec.ofNat 32 inq_off) ∧
          vs'.scratch_buf[ctrl_off.toNat + 3]? = some (BitVec.ofNat 32 q_off) ∧
          vs'.scratch_buf[ctrl_off.toNat + 4]? = vs.scratch_buf[ctrl_off.toNat + 4]? ∧
          vs'.scratch_buf[ctrl_off.toNat + 6]? = some (BitVec.ofNat 32 ht_off) ∧
          vs'.scratch_buf[ctrl_off.toNat + 7]? = some (BitVec.ofNat 32 ht_sz) ∧
          vs'.scratch_buf[ctrl_off.toNat + 8]? = vs.scratch_buf[ctrl_off.toNat + 8]? ∧
          vs'.scratch_buf[ctrl_off.toNat + 9]? = some (BitVec.ofNat 32 tail_off) ∧
          vs'.scratch_buf[ctrl_off.toNat + 10]? = vs.scratch_buf[ctrl_off.toNat + 10]? ∧
          vs'.scratch_buf[ctrl_off.toNat + 11]? = vs.scratch_buf[ctrl_off.toNat + 11]? ∧
          (∀ idx, idx ≠ ctrl_off.toNat + 5 →
            ¬ (q_off ≤ idx ∧ idx < q_off + occ_bkt) →
            ¬ (inq_off ≤ idx ∧ idx < inq_off + congInqWords h.cur_vars.toNat) →
            vs'.scratch_buf[idx]? = vs.scratch_buf[idx]?)) →
        (r = 1#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        (Eq (h'.At hp) ⋆ ArrSet h' congFindUnitsArrs vs' ⋆ R) m' → Q (r, ()) m'

/-- Small-footprint `ArrSet` (`9` arrays) specification of
`kissat_congruence_extract_and_clause(h, usz, g_len, g_cap, tick_lim)`. -/
@[expose] def congExtractAndClauseSpec : Spec [i64, i32, i64, i64, i64] [i64] :=
  fun (hp, usz, g_len, g_cap, _tick_lim, ()) m Q _ =>
    ∃ (maxA : Nat) (F_cur : List (List Nat)) (h : FullHdr) (alen : Nat)
      (ar : List (BitVec 32)) (vs : ArrVals) (R : Mem 64 → Prop),
      maxA ≤ congAndArityMax ∧
      WatchHdrBounds h ∧ CongCapBounds h ∧ ArrLensOk h congExtractAndArrs vs ∧
      ModeWatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat h.dense_mode
        ar vs.watch_vec vs.watch_stk ∧
      CongLitMarksClear h.max_vars.toNat vs.lit_mark ∧
      3 ≤ usz.toNat ∧ usz.toNat - 1 ≤ maxA ∧ usz.toNat ≤ h.cur_vars.toNat ∧
      g_len.toNat ≤ g_cap.toNat ∧ g_cap.toNat ≤ h.scratch_cap.toNat ∧
      CongGateSeqOk maxA F_cur h.cur_vars.toNat vs.scratch_buf g_len.toNat 0 ∧
      (∀ j < usz.toNat, (vs.work_stk2[j]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) ∧
      (∀ j < usz.toNat, ∀ j2 < usz.toNat, j ≠ j2 →
        (vs.work_stk2[j]?.getD 0#32).toNat ≠ (vs.work_stk2[j2]?.getD 0#32).toNat) ∧
      (cnfOfClauses F_cur).EntailsClause (cnfClause
        ((List.range usz.toNat).map fun j => (vs.work_stk2[j]?.getD 0#32).toNat)) ∧
      (Eq (h.At hp) ⋆ ArrSet h congExtractAndArrs vs ⋆ R) m ∧
      ∀ (ret rsz' : BitVec 64) (tmp' : List (BitVec 32)) (lm' : List (BitVec 8))
        (mclr' wsort' scr' : List (BitVec 32)) (m' : Mem 64),
        let h' := h.set_res_sz rsz'
        let vs' := ((((vs.set .tmp_lits tmp').set .lit_mark lm').set .min_clr mclr').set
          .wsort wsort').set .scratch_buf scr'
        ArrLensOk h' congExtractAndArrs vs' →
        CongLitMarksClear h'.max_vars.toNat lm' →
        g_len.toNat ≤ ret.toNat → ret.toNat ≤ g_cap.toNat →
        (∀ idx < g_len.toNat, scr'[idx]? = vs.scratch_buf[idx]?) →
        (∀ idx, g_cap.toNat ≤ idx → scr'[idx]? = vs.scratch_buf[idx]?) →
        CongGateSeqOk maxA F_cur h.cur_vars.toNat scr' ret.toNat 0 →
        (Eq (h'.At hp) ⋆ ArrSet h' congExtractAndArrs vs' ⋆ R) m' → Q (ret, ()) m'

/-- Small-footprint `ArrSet` (`13` arrays) specification of
`kissat_congruence_extract_gates(h, g_start, g_cap, tick_lim)`. -/
@[expose] def congExtractGatesSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (hp, g_start, g_cap, _tick_lim, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals)
      (R : Mem 64 → Prop),
      DenseHdrBounds h ∧ CongCapBounds h ∧ ArrLensOk h congExtractGatesArrs vs ∧
      ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat h.dense_mode
        vs.arena vs.watch_vec vs.watch_stk ∧
      CongValsSound F_cur h.cur_vars.toNat vs.values ∧
      ExtUnsatSound F0 h.cur_vars.toNat F_cur ∧
      CongLitMarksClear h.max_vars.toNat vs.lit_mark ∧
      h.cur_level = 0#64 ∧ h.dense_mode ≠ 0#64 ∧
      g_start.toNat ≤ g_cap.toNat ∧ g_cap.toNat ≤ h.scratch_cap.toNat ∧
      CongGateSeqOk 64 F_cur h.cur_vars.toNat vs.scratch_buf g_start.toNat 0 ∧
      (Eq (h.At hp) ⋆ ArrSet h congExtractGatesArrs vs ⋆ R) m ∧
      ∀ (ret rsz' : BitVec 64) (vs' : ArrVals) (m' : Mem 64),
        let h' := h.set_res_sz rsz'
        ArrLensOk h' congExtractGatesArrs vs' →
        vs'.arena = vs.arena → vs'.values = vs.values →
        vs'.watch_vec = vs.watch_vec → vs'.watch_stk = vs.watch_stk →
        CongLitMarksClear h'.max_vars.toNat vs'.lit_mark →
        g_start.toNat ≤ ret.toNat → ret.toNat ≤ g_cap.toNat →
        CongGateSeqOk congAndArityMax F_cur h.cur_vars.toNat vs'.scratch_buf ret.toNat 0 →
        (Eq (h'.At hp) ⋆ ArrSet h' congExtractGatesArrs vs' ⋆ R) m' → Q (ret, ()) m'

/-- Small-footprint `ArrSet` (`5` arrays) specification of
`kissat_congruence_match_and(h, ent, ua, raw)`. -/
@[expose] def congMatchAndSpec : Spec [i64, i32, i32, .bool] [.bool] :=
  fun (hp, ent, ua, raw, ()) m Q _ =>
    ∃ (maxA : Nat) (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals)
      (scr0 : List (BitVec 32)) (g_len : Nat) (R : Mem 64 → Prop),
      maxA ≤ congAndArityMax ∧
      h.max_vars.toNat < 2 * dimacsBound ∧ h.cur_vars.toNat ≤ h.max_vars.toNat ∧
      h.scratch_cap.toNat < dimacsBound ∧
      ArrLensOk h congMatchAndArrs vs ∧
      CongValsSound F_cur h.cur_vars.toNat vs.values ∧
      CongLitMarksClear h.max_vars.toNat vs.lit_mark ∧
      CongReprInv F_cur (2 * h.cur_vars.toNat) vs.repr ∧
      g_len ≤ h.scratch_cap.toNat ∧
      (∀ idx < g_len, vs.scratch_buf[idx]? = scr0[idx]?) ∧
      CongGateAt maxA F_cur h.cur_vars.toNat scr0 g_len ent.toNat ∧
      ((scr0[ent.toNat + 1]?.getD 0#32 >>> 28) = 0#32 ∨
       (scr0[ent.toNat + 1]?.getD 0#32 >>> 28) = 3#32) ∧
      (raw = false → ∀ k < congGateArity (scr0[ent.toNat + 1]?.getD 0#32),
        ∃ r : BitVec 32, scr0[ent.toNat + 2 + k]? = some r ∧ r.toNat < 2 * h.cur_vars.toNat) ∧
      (raw = true → ∀ k < ua.toNat, (vs.tmp_lits[k]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) ∧
      ua.toNat ≤ h.cur_vars.toNat ∧
      (Eq (h.At hp) ⋆ ArrSet h congMatchAndArrs vs ⋆ R) m ∧
      ∀ (ok : Bool) (repr' : List (BitVec 32)) (lm' : List (BitVec 8)) (m' : Mem 64),
        let vs' := (vs.set .repr repr').set .lit_mark lm'
        repr'.length = 2 * h.max_vars.toNat →
        lm'.length = 2 * h.max_vars.toNat →
        CongLitMarksClear h.max_vars.toNat lm' →
        CongReprInv F_cur (2 * h.cur_vars.toNat) repr' →
        (ok = true → 2 ≤ ua.toNat ∧ ua.toNat ≤ congAndArityMax ∧
          ∀ α : Nat → Bool, (cnfOfClauses F_cur).Sat α →
            evalLitVal α (scr0[ent.toNat]?.getD 0#32).toNat =
              (List.range ua.toNat).all fun k =>
                evalLitVal α (vs.tmp_lits[k]?.getD 0#32).toNat) →
        (Eq (h.At hp) ⋆ ArrSet h congMatchAndArrs vs' ⋆ R) m' → Q (ok, ()) m'

/-- Small-footprint `ArrSet` (`5` arrays) specification of
`kissat_congruence_match_xor(h, ent, ua, raw)`. -/
@[expose] def congMatchXorSpec : Spec [i64, i32, i32, .bool] [i32] :=
  fun (hp, ent, ua, raw, ()) m Q _ =>
    ∃ (maxA : Nat) (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals)
      (scr0 : List (BitVec 32)) (g_len : Nat) (R : Mem 64 → Prop),
      maxA ≤ congAndArityMax ∧
      h.max_vars.toNat < 2 * dimacsBound ∧ h.cur_vars.toNat ≤ h.max_vars.toNat ∧
      h.scratch_cap.toNat < dimacsBound ∧
      ArrLensOk h congMatchXorArrs vs ∧
      CongValsSound F_cur h.cur_vars.toNat vs.values ∧
      CongReprInv F_cur (2 * h.cur_vars.toNat) vs.repr ∧
      2 ≤ h.cur_vars.toNat ∧ g_len ≤ h.scratch_cap.toNat ∧
      (∀ idx < g_len, vs.scratch_buf[idx]? = scr0[idx]?) ∧
      CongGateAt maxA F_cur h.cur_vars.toNat scr0 g_len ent.toNat ∧
      (scr0[ent.toNat + 1]?.getD 0#32 >>> 28) = 1#32 ∧
      (raw = false → ∀ k < congGateArity (scr0[ent.toNat + 1]?.getD 0#32),
        ∃ r : BitVec 32, scr0[ent.toNat + 2 + k]? = some r ∧ r.toNat < 2 * h.cur_vars.toNat) ∧
      ua.toNat ≤ h.cur_vars.toNat ∧
      (∀ k < ua.toNat, (vs.tmp_lits[k]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) ∧
      (Eq (h.At hp) ⋆ ArrSet h congMatchXorArrs vs ⋆ R) m ∧
      ∀ (ml : BitVec 32) (repr' mclr' : List (BitVec 32)) (m' : Mem 64),
        let vs' := (vs.set .repr repr').set .min_clr mclr'
        repr'.length = 2 * h.max_vars.toNat → mclr'.length = h.max_vars.toNat →
        CongReprInv F_cur (2 * h.cur_vars.toNat) repr' →
        (ml ≠ 0xFFFFFFFF#32 → 2 ≤ ua.toNat ∧ ua.toNat ≤ 4 ∧
          ml.toNat < 2 * h.cur_vars.toNat ∧
          ∀ α : Nat → Bool, (cnfOfClauses F_cur).Sat α →
            evalLitVal α ml.toNat =
              xorEvalList α ((vs.tmp_lits.take ua.toNat).map BitVec.toNat)) →
        (Eq (h.At hp) ⋆ ArrSet h congMatchXorArrs vs' ⋆ R) m' → Q (ml, ()) m'

/-- Small-footprint `ArrSet` (`2` arrays) specification of
`kissat_congruence_ht_remove(h, ht_off, ht_sz, g, tag_arity)`. -/
@[expose] def congHtRemoveSpec : Spec [i64, i64, i64, i64, i64] [] :=
  fun (hp, ht_off, ht_sz, _g, tag_arity, ()) m Q _ =>
    let harity := (tag_arity &&& 0xFFFFFFFF#64).toNat
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      h.max_vars.toNat < 2 * dimacsBound ∧ h.scratch_cap.toNat < dimacsBound ∧
      ArrLensOk h congHtRemoveArrs vs ∧
      harity ≤ h.max_vars.toNat ∧
      0 < ht_sz.toNat ∧ ht_off.toNat + ht_sz.toNat ≤ h.scratch_cap.toNat ∧
      (Eq (h.At hp) ⋆ ArrSet h congHtRemoveArrs vs ⋆ R) m ∧
      ∀ (scr' : List (BitVec 32)) (m' : Mem 64),
        scr'.length = h.scratch_cap.toNat →
        (∀ idx, idx < ht_off.toNat ∨ ht_off.toNat + ht_sz.toNat ≤ idx →
          scr'[idx]? = vs.scratch_buf[idx]?) →
        (∀ k < ht_sz.toNat,
          scr'[ht_off.toNat + k]? = vs.scratch_buf[ht_off.toNat + k]? ∨
          scr'[ht_off.toNat + k]? = some 0xFFFFFFFE#32) →
        (Eq (h.At hp) ⋆ ArrSet h congHtRemoveArrs (vs.set .scratch_buf scr') ⋆ R) m' →
        Q () m'

/-- Small-footprint `ArrSet` (`24` arrays) specification of
`kissat_congruence_eval_gate(h, g, ht_off, ht_sz, next_ep, ctrl_off)`. -/
@[expose] def congEvalGateSpec : Spec [i64, i64, i64, i64, i32, i64] [i64] :=
  fun (hp, g, ht_off, ht_sz, _next_ep, ctrl_off, ()) m Q _ =>
    ∃ (maxA : Nat) (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals)
      (scr0 : List (BitVec 32)) (g_len occ_bkt bkt_off tail_off inq_off q_off : Nat)
      (R : Mem 64 → Prop),
      maxA ≤ congAndArityMax ∧ ArrLensOk h congEvalGateArrs vs ∧
      CongDenseCore F0 F_cur h vs ∧
      CongLitMarksClear h.max_vars.toNat vs.lit_mark ∧
      CongReprInv F_cur (2 * h.cur_vars.toNat) vs.repr ∧
      0 < ht_sz.toNat ∧ ht_sz.toNat < 2 ^ 30 ∧
      g.toNat < g_len ∧ g_len ≤ ht_off.toNat ∧
      ht_off.toNat + ht_sz.toNat ≤ h.scratch_cap.toNat ∧
      (∀ idx < g_len, vs.scratch_buf[idx]? = scr0[idx]?) ∧
      CongGateAt maxA F_cur h.cur_vars.toNat scr0 g_len g.toNat ∧
      CongGateSeqOk maxA F_cur h.cur_vars.toNat scr0 g_len 0 ∧
      CongGateInSeq scr0 g_len g.toNat 0 ∧
      CongHtInv maxA F_cur h.cur_vars.toNat scr0 vs.scratch_buf
        g_len ht_off.toNat ht_sz.toNat ∧
      CongCtrlLayout h vs.scratch_buf g_len ctrl_off.toNat occ_bkt bkt_off tail_off
        inq_off q_off ht_off.toNat ht_sz.toNat ∧
      let mode := vs.scratch_buf[ctrl_off.toNat + 10]?.getD 0#32
      let dst := vs.scratch_buf[ctrl_off.toNat + 11]?.getD 0#32
      ((mode ≠ 0xFFFFFFFF#32 ∧ mode ≠ 0xFFFFFFFE#32 ∧ mode ≠ 0xFFFFFFFD#32) →
        dst.toNat < 2 * h.cur_vars.toNat ∧ LitEquiv (cnfOfClauses F_cur) mode.toNat dst.toNat) ∧
      (Eq (h.At hp) ⋆ ArrSet h congEvalGateArrs vs ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        h.CfgEq h' → ArrLensOk h' congEvalGateArrs vs' →
        CongDenseCore F0 F_cur h' vs' →
        CongLitMarksClear h'.max_vars.toNat vs'.lit_mark →
        h'.cur_vars = h.cur_vars → h'.fuel = h.fuel → h'.arena_len = h.arena_len →
        h'.tmp_len = h.tmp_len → h'.min_clr_len = h.min_clr_len →
        h'.extend_len = h.extend_len → h'.delayed_len = h.delayed_len → h'.d = h.d →
        arenaClauseRefs vs'.arena h'.arena_len.toNat =
          arenaClauseRefs vs.arena h.arena_len.toNat →
        CongReprInv F_cur (2 * h'.cur_vars.toNat) vs'.repr →
        let stride0 := congGateStride (scr0[g.toNat + 1]?.getD 0#32)
        (∀ idx < g_len, (idx < g.toNat ∨ g.toNat + 2 + stride0 ≤ idx) →
          vs'.scratch_buf[idx]? = scr0[idx]?) →
        CongGateSeqOk maxA F_cur h'.cur_vars.toNat vs'.scratch_buf g_len 0 →
        congGateStride (vs'.scratch_buf[g.toNat + 1]?.getD 0#32) = stride0 →
        congGateArity (vs'.scratch_buf[g.toNat + 1]?.getD 0#32) ≤
          congGateArity (scr0[g.toNat + 1]?.getD 0#32) →
        CongHtInv maxA F_cur h'.cur_vars.toNat vs'.scratch_buf vs'.scratch_buf
          g_len ht_off.toNat ht_sz.toNat →
        CongCtrlLayout h' vs'.scratch_buf g_len ctrl_off.toNat occ_bkt bkt_off tail_off
          inq_off q_off ht_off.toNat ht_sz.toNat →
        vs'.scratch_buf[ctrl_off.toNat + 4]? = vs.scratch_buf[ctrl_off.toNat + 4]? ∧
        vs'.scratch_buf[ctrl_off.toNat + 8]? = vs.scratch_buf[ctrl_off.toNat + 8]? ∧
        vs'.scratch_buf[ctrl_off.toNat + 9]? = some (BitVec.ofNat 32 tail_off) ∧
        vs'.scratch_buf[ctrl_off.toNat + 10]? = vs.scratch_buf[ctrl_off.toNat + 10]? ∧
        vs'.scratch_buf[ctrl_off.toNat + 11]? = vs.scratch_buf[ctrl_off.toNat + 11]? ∧
        (∀ idx < h.scratch_cap.toNat, idx < ht_off.toNat →
          (idx < g.toNat ∨ g.toNat + 2 + stride0 ≤ idx) →
          idx ≠ ctrl_off.toNat + 5 →
          ¬ (q_off ≤ idx ∧ idx < q_off + occ_bkt) →
          ¬ (inq_off ≤ idx ∧ idx < inq_off + congInqWords h.cur_vars.toNat) →
          vs'.scratch_buf[idx]? = vs.scratch_buf[idx]?) →
        ((r &&& 2#64) ≠ 0#64 → F0.Unsat) →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        (Eq (h'.At hp) ⋆ ArrSet h' congEvalGateArrs vs' ⋆ R) m' → Q (r, ()) m'

/-- Valid 3-word occurrence node offset in `[g_len, occ_end)`. -/
@[expose] def CongOccNodeOff (g_len occ_end nd : Nat) : Prop :=
  g_len ≤ nd ∧ nd + 2 < occ_end ∧ (nd - g_len) % 3 = 0

/-- Singly-linked occurrence pointer chain starting at `cur` through `scr[u + 2]`,
terminated by `0xFFFFFFFF`. -/
@[expose] def CongOccNext (scr : List (BitVec 32)) : BitVec 32 → List Nat → Prop
  | cur, [] => cur = 0xFFFFFFFF#32
  | cur, u :: rest =>
      cur = BitVec.ofNat 32 u ∧
      CongOccNext scr (scr[u + 2]?.getD 0xFFFFFFFF#32) rest

/-- FIFO tail pointer of an occurrence bucket chain (`0xFFFFFFFF` if empty, last node otherwise). -/
@[expose] def CongOccTail (tail : BitVec 32) : List Nat → Prop
  | [] => tail = 0xFFFFFFFF#32
  | [u] => tail = BitVec.ofNat 32 u
  | _ :: v :: rest => CongOccTail tail (v :: rest)

/-- Disjoint acyclic FIFO bucket-list invariant on `scr[g_len ..< occ_end)`,
`scr[bkt_off ..< bkt_off + occ_bkt)`, and `scr[tail_off ..< tail_off + occ_bkt)`. -/
@[expose] def CongOccListsOk (g_len occ_end ctrl_off occ_bkt bkt_off tail_off : Nat)
    (scr : List (BitVec 32)) : Prop :=
  g_len ≤ occ_end ∧ occ_end ≤ ctrl_off ∧ (occ_end - g_len) % 3 = 0 ∧
  (∀ nd, CongOccNodeOff g_len occ_end nd →
    let gn := scr[nd]?.getD 0#32
    gn.toNat < g_len ∧ CongGateInSeq scr g_len gn.toNat 0) ∧
  ∃ chains : Nat → List Nat,
    (∀ b < occ_bkt,
      (∀ u ∈ chains b, CongOccNodeOff g_len occ_end u) ∧
      (chains b).Nodup ∧
      CongOccNext scr (scr[bkt_off + b]?.getD 0xFFFFFFFF#32) (chains b) ∧
      CongOccTail (scr[tail_off + b]?.getD 0xFFFFFFFF#32) (chains b)) ∧
    (∀ b1 < occ_bkt, ∀ b2 < occ_bkt, b1 ≠ b2 → ∀ u ∈ chains b1, u ∉ chains b2)

/-- Small-footprint `ArrSet` (`24` arrays) specification of
`kissat_congruence_worklist_extract(h, g_len, ctrl_off, tick_lim)`. -/
@[expose] def congWorklistExtractSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (hp, g_len, ctrl_off, _tick_lim, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals)
      (occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz : Nat) (R : Mem 64 → Prop),
      ArrLensOk h congEvalGateArrs vs ∧
      CongDenseCore F0 F_cur h vs ∧
      CongLitMarksClear h.max_vars.toNat vs.lit_mark ∧
      CongReprInv F_cur (2 * h.cur_vars.toNat) vs.repr ∧
      0 < g_len.toNat ∧ g_len.toNat ≤ ctrl_off.toNat ∧
      CongGateSeqOk congAndArityMax F_cur h.cur_vars.toNat vs.scratch_buf g_len.toNat 0 ∧
      CongCtrlLayout h vs.scratch_buf g_len.toNat ctrl_off.toNat occ_bkt bkt_off tail_off
        inq_off q_off ht_off ht_sz ∧
      CongHtInv congAndArityMax F_cur h.cur_vars.toNat vs.scratch_buf vs.scratch_buf
        g_len.toNat ht_off ht_sz ∧
      (Eq (h.At hp) ⋆ ArrSet h congEvalGateArrs vs ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (ht_sz' : Nat) (m' : Mem 64),
        h.CfgEq h' → ArrLensOk h' congEvalGateArrs vs' →
        CongDenseCore F0 F_cur h' vs' →
        CongLitMarksClear h'.max_vars.toNat vs'.lit_mark →
        h'.cur_vars = h.cur_vars → h'.fuel = h.fuel → h'.arena_len = h.arena_len →
        h'.tmp_len = h.tmp_len → h'.min_clr_len = h.min_clr_len →
        h'.extend_len = h.extend_len → h'.delayed_len = h.delayed_len → h'.d = h.d →
        arenaClauseRefs vs'.arena h'.arena_len.toNat =
          arenaClauseRefs vs.arena h.arena_len.toNat →
        CongReprInv F_cur (2 * h'.cur_vars.toNat) vs'.repr →
        CongGateSeqOk congAndArityMax F_cur h'.cur_vars.toNat vs'.scratch_buf g_len.toNat 0 →
        CongCtrlLayout h' vs'.scratch_buf g_len.toNat ctrl_off.toNat occ_bkt bkt_off tail_off
          inq_off q_off ht_off ht_sz' →
        CongHtInv congAndArityMax F_cur h'.cur_vars.toNat vs'.scratch_buf vs'.scratch_buf
          g_len.toNat ht_off ht_sz' →
        (∃ occ_end, CongOccListsOk g_len.toNat occ_end ctrl_off.toNat occ_bkt bkt_off tail_off
          vs'.scratch_buf) →
        (r = 1#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        (Eq (h'.At hp) ⋆ ArrSet h' congEvalGateArrs vs' ⋆ R) m' → Q (r, ()) m'

/-- Small-footprint `ArrSet` (`24` arrays) specification of
`kissat_congruence_worklist_merge(h, g_len, ctrl_off, tick_lim)`. -/
@[expose] def congWorklistMergeSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (hp, g_len, ctrl_off, _tick_lim, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals)
      (occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz : Nat) (R : Mem 64 → Prop),
      ArrLensOk h congEvalGateArrs vs ∧
      CongDenseCore F0 F_cur h vs ∧
      CongLitMarksClear h.max_vars.toNat vs.lit_mark ∧
      CongReprInv F_cur (2 * h.cur_vars.toNat) vs.repr ∧
      0 < g_len.toNat ∧ g_len.toNat ≤ ctrl_off.toNat ∧
      CongGateSeqOk congAndArityMax F_cur h.cur_vars.toNat vs.scratch_buf g_len.toNat 0 ∧
      CongCtrlLayout h vs.scratch_buf g_len.toNat ctrl_off.toNat occ_bkt bkt_off tail_off
        inq_off q_off ht_off ht_sz ∧
      CongHtInv congAndArityMax F_cur h.cur_vars.toNat vs.scratch_buf vs.scratch_buf
        g_len.toNat ht_off ht_sz ∧
      (∃ occ_end, CongOccListsOk g_len.toNat occ_end ctrl_off.toNat occ_bkt bkt_off tail_off
        vs.scratch_buf) ∧
      (Eq (h.At hp) ⋆ ArrSet h congEvalGateArrs vs ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        h.CfgEq h' → ArrLensOk h' congEvalGateArrs vs' →
        CongDenseCore F0 F_cur h' vs' →
        CongLitMarksClear h'.max_vars.toNat vs'.lit_mark →
        h'.cur_vars = h.cur_vars → h'.fuel = h.fuel → h'.arena_len = h.arena_len →
        h'.tmp_len = h.tmp_len → h'.min_clr_len = h.min_clr_len →
        h'.extend_len = h.extend_len → h'.delayed_len = h.delayed_len → h'.d = h.d →
        arenaClauseRefs vs'.arena h'.arena_len.toNat =
          arenaClauseRefs vs.arena h.arena_len.toNat →
        CongReprInv F_cur (2 * h'.cur_vars.toNat) vs'.repr →
        (r = 1#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        (Eq (h'.At hp) ⋆ ArrSet h' congEvalGateArrs vs' ⋆ R) m' → Q (r, ()) m'

/-- Pure `array (t := i32)` specification of
`kissat_congruence_sift_pairs(a, start, n)`. -/
@[expose] def congSiftPairsSpec : Spec [i64, i64, i64] [] :=
  fun (ap, start, n, ()) m Q _ =>
    ∃ (P : BitVec 32 → BitVec 32 → Prop) (a : List (BitVec 32)) (R : Mem 64 → Prop),
      start.toNat < n.toNat ∧ 2 * n.toNat ≤ a.length ∧ a.length < 2 ^ 61 ∧
      CongPairsOk P a n.toNat ∧ (array (t := i32) ap a ⋆ R) m ∧
      ∀ a' m',
        a'.length = a.length → CongPairsOk P a' n.toNat →
        (∀ idx, 2 * n.toNat ≤ idx → a'[idx]? = a[idx]?) →
        (array (t := i32) ap a' ⋆ R) m' → Q () m'

/-- Pure `array (t := i32)` specification of
`kissat_congruence_sort_pairs(a, n)`. -/
@[expose] def congSortPairsSpec : Spec [i64, i64] [] :=
  fun (ap, n, ()) m Q _ =>
    ∃ (P : BitVec 32 → BitVec 32 → Prop) (a : List (BitVec 32)) (R : Mem 64 → Prop),
      2 * n.toNat ≤ a.length ∧ a.length < 2 ^ 61 ∧
      CongPairsOk P a n.toNat ∧ (array (t := i32) ap a ⋆ R) m ∧
      ∀ a' m',
        a'.length = a.length → CongPairsOk P a' n.toNat →
        (∀ idx, 2 * n.toNat ≤ idx → a'[idx]? = a[idx]?) →
        (array (t := i32) ap a' ⋆ R) m' → Q () m'

/-- Small-footprint `ArrSet` (`24` arrays) specification of
`kissat_congruence_forward_subsume(h, tick_lim)`. -/
@[expose] def congFwdSubsumeSpec : Spec [i64, i64] [i64] :=
  fun (hp, _tick_lim, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals)
      (R : Mem 64 → Prop),
      ArrLensOk h congFwdSubsumeArrs vs ∧
      CongDenseCore F0 F_cur h vs ∧
      CongLitMarksClear h.max_vars.toNat vs.lit_mark ∧
      CongReprInv F_cur (2 * h.cur_vars.toNat) vs.repr ∧
      (Eq (h.At hp) ⋆ ArrSet h congFwdSubsumeArrs vs ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        h.CfgEq h' → ArrLensOk h' congFwdSubsumeArrs vs' →
        CongDenseCore F0 F_cur h' vs' →
        CongLitMarksClear h'.max_vars.toNat vs'.lit_mark →
        h'.cur_vars = h.cur_vars → h'.fuel = h.fuel → h'.arena_len = h.arena_len →
        h'.tmp_len = h.tmp_len → h'.min_clr_len = h.min_clr_len →
        h'.extend_len = h.extend_len → h'.delayed_len = h.delayed_len → h'.d = h.d →
        arenaClauseRefs vs'.arena h'.arena_len.toNat =
          arenaClauseRefs vs.arena h.arena_len.toNat →
        (∀ idx, h.arena_len.toNat ≤ idx → vs'.arena[idx]? = vs.arena[idx]?) →
        CongReprInv F_cur (2 * h'.cur_vars.toNat) vs'.repr →
        (r = 1#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
        (Eq (h'.At hp) ⋆ ArrSet h' congFwdSubsumeArrs vs' ⋆ R) m' → Q (r, ()) m'

/-- Pure `array64` specification of `kissat_congruence_u64_sift(a, start, n)`. -/
@[expose] def congU64SiftSpec : Spec [i64, i64, i64] [] :=
  fun (a, start, n, ()) m Q _ =>
    ∃ (xs : List (BitVec 64)) (R : Mem 64 → Prop),
      start.toNat ≤ n.toNat ∧ n.toNat ≤ xs.length ∧ xs.length < 2 ^ 61 ∧
      MaxHeapRange xs (start.toNat + 1) n.toNat ∧
      (array64 a xs ⋆ R) m ∧
      ∀ (xs' : List (BitVec 64)) (m' : Mem 64),
        xs'.length = xs.length →
        (∀ k, n.toNat ≤ k → k < xs.length → xs'[k]? = xs[k]?) →
        (∀ k < n.toNat, ∃ j < n.toNat, xs'[k]? = xs[j]?) →
        MaxHeapRange xs' start.toNat n.toNat →
        (array64 a xs' ⋆ R) m' → Q () m'

/-- Pure `array64` specification of `kissat_congruence_u64_sort(a, n)`. -/
@[expose] def congU64SortSpec : Spec [i64, i64] [] :=
  fun (a, n, ()) m Q _ =>
    ∃ (xs : List (BitVec 64)) (R : Mem 64 → Prop),
      n.toNat ≤ xs.length ∧ xs.length < 2 ^ 61 ∧
      (array64 a xs ⋆ R) m ∧
      ∀ (xs' : List (BitVec 64)) (m' : Mem 64),
        xs'.length = xs.length →
        (∀ k, n.toNat ≤ k → k < xs.length → xs'[k]? = xs[k]?) →
        (∀ k < n.toNat, ∃ j < n.toNat, xs'[k]? = xs[j]?) →
        SortedRange64 xs' 0 n.toNat →
        (array64 a xs' ⋆ R) m' → Q () m'

/-- Pure `array64` specification of `kissat_congruence_bsearch_u64(a, lo, hi, key)`. -/
@[expose] def congBsearchU64Spec : Spec [i64, i64, i64, i64] [.bool] :=
  fun (a, lo, hi, key, ()) m Q _ =>
    ∃ (xs : List (BitVec 64)) (R : Mem 64 → Prop),
      lo.toNat ≤ hi.toNat ∧ hi.toNat ≤ xs.length ∧ xs.length < 2 ^ 61 ∧
      SortedRange64 xs lo.toNat hi.toNat ∧
      (array64 a xs ⋆ R) m ∧
      ∀ r : Bool,
        (r = true ↔ ∃ idx, lo.toNat ≤ idx ∧ idx < hi.toNat ∧ xs[idx]? = some key) →
        Q (r, ()) m

/-- Small-footprint `ArrSet` (`4` arrays + external `array64`) specification of
`kissat_congruence_copy_condbin(h, lit, out, cap)`. -/
@[expose] def congCopyCondbinSpec : Spec [i64, i32, i64, i64] [i64] :=
  fun (hp, lit, out, cap, ()) m Q _ =>
    ∃ (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals) (out0 : List (BitVec 64))
      (R : Mem 64 → Prop),
      DenseHdrBounds h ∧ ArrLensOk h congCopyCondbinArrs vs ∧
      ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena ∧
      ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat h.dense_mode
        vs.arena vs.watch_vec vs.watch_stk ∧
      CongValsSound F_cur h.cur_vars.toNat vs.values ∧
      h.cur_level = 0#64 ∧ h.dense_mode ≠ 0#64 ∧
      lit.toNat < 2 * h.cur_vars.toNat ∧
      out0.length = cap.toNat ∧ cap.toNat < 2 ^ 61 ∧
      (Eq (h.At hp) ⋆ ArrSet h congCopyCondbinArrs vs ⋆ array64 out out0 ⋆ R) m ∧
      ∀ (cnt : BitVec 64) (out' : List (BitVec 64)) (m' : Mem 64),
        out'.length = cap.toNat → cnt.toNat ≤ cap.toNat →
        SortedRange64 out' 0 cnt.toNat →
        (∀ k < cnt.toNat, CondBinElemOk F_cur h.cur_vars.toNat lit.toNat (out'[k]?.getD 0#64)) →
        (Eq (h.At hp) ⋆ ArrSet h congCopyCondbinArrs vs ⋆ array64 out out' ⋆ R) m' →
        Q (cnt, ()) m'

/-- Pure two-array `array64` specification of
`kissat_congruence_extract_condeq(cb, m, ceq, cap)`. -/
@[expose] def congExtractCondeqSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (cb, m, ceq, cap, ()) mem0 Q _ =>
    ∃ (F_cur : List (List Nat)) (cur_vars lit : Nat) (cb_xs ceq0 : List (BitVec 64))
      (R : Mem 64 → Prop),
      m.toNat ≤ cb_xs.length ∧ cb_xs.length < 2 ^ 61 ∧
      SortedRange64 cb_xs 0 m.toNat ∧
      (∀ k < m.toNat, CondBinElemOk F_cur cur_vars lit (cb_xs[k]?.getD 0#64)) ∧
      ceq0.length = cap.toNat ∧ cap.toNat < 2 ^ 61 ∧
      (array64 cb cb_xs ⋆ array64 ceq ceq0 ⋆ R) mem0 ∧
      ∀ (u : BitVec 64) (ceq' : List (BitVec 64)) (mem' : Mem 64),
        ceq'.length = cap.toNat → u.toNat ≤ cap.toNat →
        (∀ k < u.toNat, CondEqElemOk F_cur cur_vars lit (ceq'[k]?.getD 0#64)) →
        (array64 cb cb_xs ⋆ array64 ceq ceq' ⋆ R) mem' → Q (u, ()) mem'

/-- Small-footprint specification of
`kissat_congruence_merge_condeq(h, cond, pos_n, neg_n, g_len, g_cap)`
over `.scratch_buf` (`u32`) and `.work_stk1` / `.work_stk2` (`u64`). -/
@[expose] def congMergeCondeqSpec : Spec [i64, i32, i64, i64, i32, i32] [i32] :=
  fun (hp, cond, pos_n, neg_n, g_len, g_cap, ()) m Q _ =>
    ∃ (maxA : Nat) (F_cur : List (List Nat)) (h : FullHdr)
      (scr : List (BitVec 32)) (wk1 wk2 : List (BitVec 64)) (R : Mem 64 → Prop),
      3 ≤ maxA ∧ maxA ≤ congAndArityMax ∧
      h.max_vars.toNat < 2 * dimacsBound ∧ h.cur_vars.toNat ≤ h.max_vars.toNat ∧
      h.scratch_cap.toNat < dimacsBound ∧
      3 ≤ h.cur_vars.toNat ∧ cond.toNat < 2 * h.cur_vars.toNat ∧
      scr.length = h.scratch_cap.toNat ∧ g_cap.toNat ≤ h.scratch_cap.toNat ∧
      pos_n.toNat ≤ wk1.length ∧ neg_n.toNat ≤ wk2.length ∧
      wk1.length < 2 ^ 61 ∧ wk2.length < 2 ^ 61 ∧
      (∀ k < pos_n.toNat,
        CondEqElemOk F_cur h.cur_vars.toNat (litNeg cond.toNat) (wk1[k]?.getD 0#64)) ∧
      (∀ k < neg_n.toNat,
        CondEqElemOk F_cur h.cur_vars.toNat cond.toNat (wk2[k]?.getD 0#64)) ∧
      CongGateSeqOk maxA F_cur h.cur_vars.toNat scr g_len.toNat 0 ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆
        array64 h.work_stk1 wk1 ⋆ array64 h.work_stk2 wk2 ⋆ R) m ∧
      ∀ (ret : BitVec 32) (scr' : List (BitVec 32)) (m' : Mem 64),
        scr'.length = h.scratch_cap.toNat →
        (g_len.toNat ≤ g_cap.toNat → g_len.toNat ≤ ret.toNat ∧ ret.toNat ≤ g_cap.toNat) →
        (∀ idx < g_len.toNat, scr'[idx]? = scr[idx]?) →
        CongGateSeqOk maxA F_cur h.cur_vars.toNat scr' ret.toNat 0 →
        (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆
          array64 h.work_stk1 wk1 ⋆ array64 h.work_stk2 wk2 ⋆ R) m' → Q (ret, ()) m'

/-- Small-footprint `ArrSet` (`10` arrays) specification of
`kissat_congruence_extract_ites(h, g_len, g_cap, tick_lim)`. -/
@[expose] def congExtractItesSpec : Spec [i64, i32, i32, i64] [i32] :=
  fun (hp, g_len, g_cap, _tick_lim, ()) m Q _ =>
    ∃ (maxA : Nat) (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals)
      (R : Mem 64 → Prop),
      3 ≤ maxA ∧ maxA ≤ congAndArityMax ∧
      DenseHdrBounds h ∧ CongCapBounds h ∧ ArrLensOk h congExtractItesArrs vs ∧
      ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena ∧
      ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat h.dense_mode
        vs.arena vs.watch_vec vs.watch_stk ∧
      CongValsSound F_cur h.cur_vars.toNat vs.values ∧
      h.cur_level = 0#64 ∧ h.dense_mode ≠ 0#64 ∧
      g_len.toNat ≤ g_cap.toNat ∧ g_cap.toNat ≤ h.scratch_cap.toNat ∧
      CongGateSeqOk maxA F_cur h.cur_vars.toNat vs.scratch_buf g_len.toNat 0 ∧
      (Eq (h.At hp) ⋆ ArrSet h congExtractItesArrs vs ⋆ R) m ∧
      ∀ (ret : BitVec 32) (wlen' wu' oom' : BitVec 64) (vs' : ArrVals) (m' : Mem 64),
        let h' := ((h.set_wlen wlen').set_wusable wu').set_oom oom'
        DenseHdrBounds h' → ArrLensOk h' congExtractItesArrs vs' →
        ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat h'.dense_mode
          vs'.arena vs'.watch_vec vs'.watch_stk →
        vs'.flags = vs.flags → vs'.values = vs.values → vs'.arena = vs.arena →
        g_len.toNat ≤ ret.toNat → ret.toNat ≤ g_cap.toNat →
        (∀ idx < g_len.toNat, vs'.scratch_buf[idx]? = vs.scratch_buf[idx]?) →
        CongGateSeqOk maxA F_cur h'.cur_vars.toNat vs'.scratch_buf ret.toNat 0 →
        (Eq (h'.At hp) ⋆ ArrSet h' congExtractItesArrs vs' ⋆ R) m' → Q (ret, ()) m'

/-- Small-footprint `ArrSet` (`4` header arrays + `array (t := i32) buf_p buf`) specification of
`kissat_cong_save_clear_bins(h, buf, cap)`. -/
@[expose] def congSaveClearBinsSpec : Spec [i64, i64, i64] [i64] :=
  fun (hp, buf_p, cap, ()) m Q _ =>
    ∃ (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals)
      (ar buf : List (BitVec 32)) (R : Mem 64 → Prop),
      WatchHdrBounds h ∧ h.arena_cap.toNat < 2 * dimacsBound ∧
      h.arena_len.toNat ≤ h.arena_cap.toNat ∧
      ArrLensOk h congSaveClearBinsArrs vs ∧
      ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat h.dense_mode
        ar vs.watch_vec vs.watch_stk ∧
      CongValsSound F_cur h.cur_vars.toNat vs.values ∧
      CongLitMarksClear h.max_vars.toNat vs.lit_mark ∧
      h.cur_level = 0#64 ∧
      cap.toNat ≤ buf.length ∧ buf.length < 2 ^ 61 ∧
      (Eq (h.At hp) ⋆ ArrSet h congSaveClearBinsArrs vs ⋆ array (t := i32) buf_p buf ⋆ R) m ∧
      ∀ (nb nb_bin' oom' : BitVec 64) (wv' : List (BitVec 32)) (lm' : List (BitVec 8))
        (buf' : List (BitVec 32)) (m' : Mem 64),
        let wlen' : BitVec 64 := if 0 < h.wcap.toNat then 1#64 else 0#64
        let h' := (((h.set_wlen wlen').set_wusable 0#64).set_num_binary nb_bin').set_oom oom'
        let vs' := (vs.set .watch_vec wv').set .lit_mark lm'
        ArrLensOk h' congSaveClearBinsArrs vs' →
        ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat h'.dense_mode
          ar vs'.watch_vec vs'.watch_stk →
        CongLitMarksClear h'.max_vars.toNat vs'.lit_mark →
        buf'.length = buf.length → nb.toNat ≤ cap.toNat → nb.toNat % 2 = 0 →
        (∀ k, 2 * k + 1 < nb.toNat →
          (buf'[2 * k]?.getD 0#32).toNat < 2 * h.cur_vars.toNat ∧
          (buf'[2 * k + 1]?.getD 0#32).toNat < 2 * h.cur_vars.toNat ∧
          (cnfOfClauses F_cur).EntailsClause
            (cnfClause [(buf'[2 * k]?.getD 0#32).toNat, (buf'[2 * k + 1]?.getD 0#32).toNat])) →
        (Eq (h'.At hp) ⋆ ArrSet h' congSaveClearBinsArrs vs' ⋆
          array (t := i32) buf_p buf' ⋆ R) m' →
        Q (nb, ()) m'

/-- Small-footprint `ArrSet` (`14` header arrays + `array (t := i32) buf_p buf`) specification of
`kissat_cong_restore_bins(h, buf, nb_words)`. -/
@[expose] def congRestoreBinsSpec : Spec [i64, i64, i64] [] :=
  fun (hp, buf_p, nb_words, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals)
      (ar buf : List (BitVec 32)) (R : Mem 64 → Prop),
      DenseHdrBounds h ∧ ArrLensOk h (congRestoreBinsArrs ++ [.wsort]) vs ∧
      ClauseTrailOk F0 F_cur h vs ∧
      ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat h.dense_mode
        ar vs.watch_vec vs.watch_stk ∧
      h.cur_level = 0#64 ∧
      nb_words.toNat ≤ buf.length ∧ buf.length < 2 ^ 61 ∧ nb_words.toNat % 2 = 0 ∧
      (∀ k, 2 * k + 1 < nb_words.toNat →
        (buf[2 * k]?.getD 0#32).toNat < 2 * h.cur_vars.toNat ∧
        (buf[2 * k + 1]?.getD 0#32).toNat < 2 * h.cur_vars.toNat ∧
        (cnfOfClauses F_cur).EntailsClause
          (cnfClause [(buf[2 * k]?.getD 0#32).toNat, (buf[2 * k + 1]?.getD 0#32).toNat])) ∧
      (Eq (h.At hp) ⋆ ArrSet h (congRestoreBinsArrs ++ [.wsort]) vs ⋆
        array (t := i32) buf_p buf ⋆ R) m ∧
      ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        h.CfgEq h' → DenseHdrBounds h' → ArrLensOk h' (congRestoreBinsArrs ++ [.wsort]) vs' →
        h'.cur_vars = h.cur_vars → h'.fuel = h.fuel → h'.arena_len = h.arena_len →
        h'.first_reducible = h.first_reducible →
        h'.tmp_len = h.tmp_len → h'.min_clr_len = h.min_clr_len →
        h'.extend_len = h.extend_len → h'.delayed_len = h.delayed_len → h'.d = h.d →
        h'.cur_level = 0#64 → h'.dense_mode = h.dense_mode →
        ClauseTrailOk F0 F_cur h' vs' →
        ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat h'.dense_mode
          ar vs'.watch_vec vs'.watch_stk →
        (h'.inconsistent ≠ 0#64 → F0.Unsat) →
        (Eq (h'.At hp) ⋆ ArrSet h' (congRestoreBinsArrs ++ [.wsort]) vs' ⋆
          array (t := i32) buf_p buf ⋆ R) m' →
        Q () m'

/-- Small-footprint `ArrSet` (`28` arrays) specification of
`kissat_congruence(h, tick_lim)`. -/
@[expose] def congDenseSpec : Spec [i64, i64] [i64] :=
  fun (hp, _tick_lim, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals)
      (R : Mem 64 → Prop),
      ArrLensOk h congAllArrs vs ∧
      CongDenseCore F0 F_cur h vs ∧
      CongLitMarksClear h.max_vars.toNat vs.lit_mark ∧
      (Eq (h.At hp) ⋆ ArrSet h congAllArrs vs ⋆ R) m ∧
      ∀ (r : BitVec 64) (F_cur' : List (List Nat)) (h' : FullHdr) (vs' : ArrVals)
        (m' : Mem 64),
        h.CfgEq h' → ArrLensOk h' congAllArrs vs' →
        CongDenseCore F0 F_cur' h' vs' →
        CongLitMarksClear h'.max_vars.toNat vs'.lit_mark →
        h'.cur_vars = h.cur_vars → h'.fuel = h.fuel → h'.arena_len = h.arena_len →
        h'.tmp_len = h.tmp_len → h'.min_clr_len = h.min_clr_len →
        h'.extend_len = h.extend_len → h'.delayed_len = h.delayed_len → h'.d = h.d →
        arenaClauseRefs vs'.arena h'.arena_len.toNat =
          arenaClauseRefs vs.arena h.arena_len.toNat →
        (r = 1#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        (Eq (h'.At hp) ⋆ ArrSet h' congAllArrs vs' ⋆ R) m' → Q (r, ()) m'

/-- Canonical `39`-function specification table for `Src.Congruence.fns`. -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"kissat_congruence_find", [i64, i32], [i32], congFindSpec, true⟩
  , ⟨"kissat_congruence_merge", [i64, i32, i32], [.bool], congMergeSpec, true⟩
  , ⟨"kissat_congruence_mark_trail", [i64, i64, i32], [], congMarkTrailSpec, true⟩
  , ⟨"kissat_congruence_unit_fold", [i64, i32, i32], [i64], congUnitFoldSpec, true⟩
  , ⟨"kissat_congruence_enqueue_var", [i64, i64, i32], [], congEnqVarSpec, true⟩
  , ⟨"kissat_congruence_equiv_fold", [i64, i32, i32, i32], [i64], congEquivFoldSpec, true⟩
  , ⟨"kissat_congruence_eval_equiv", [i64, i32, i32, i32, i64], [i64], congEvalEquivSpec, true⟩
  , ⟨"kissat_congruence_emit_xor", [i64, i64, i32, i32, i32], [i64], congEmitXorSpec, true⟩
  , ⟨"kissat_congruence_has_clause_k", [i64, i32, i64, i64], [.bool],
      congHasClauseKSpec, true⟩
  , ⟨"kissat_congruence_emit_xor4", [i64, i64, i32, i32, i32, i32], [i64],
      congEmitXor4Spec, true⟩
  , ⟨"kissat_congruence_extract_xor_k", [i64, i64, i64, i64, i64, i64], [i64],
      congExtractXorKSpec, true⟩
  , ⟨"kissat_congruence_try_xor_ite", [i64, i64, i32, i64, i64, i64], [i64],
      congTryXorIteSpec, true⟩
  , ⟨"kissat_congruence_count_binaries", [i64], [], congCountBinsSpec, true⟩
  , ⟨"kissat_congruence_match_binary", [i64, i32, i32, i32], [.bool],
      congMatchBinarySpec, true⟩
  , ⟨"kissat_congruence_sift_lex_pairs", [i64, i64, i64], [], congSiftLexPairsSpec, true⟩
  , ⟨"kissat_congruence_sort_lex_pairs", [i64, i64], [], congSortLexPairsSpec, true⟩
  , ⟨"kissat_congruence_extract_binaries", [i64, i64], [i64], congExtractBinariesSpec, true⟩
  , ⟨"kissat_congruence_find_units_equivs", [i64, i64], [i64], congFindUnitsEquivsSpec, true⟩
  , ⟨"kissat_congruence_extract_and_clause", [i64, i32, i64, i64, i64], [i64],
      congExtractAndClauseSpec, true⟩
  , ⟨"kissat_congruence_extract_gates", [i64, i64, i64, i64], [i64],
      congExtractGatesSpec, true⟩
  , ⟨"kissat_congruence_match_and", [i64, i32, i32, .bool], [.bool], congMatchAndSpec, true⟩
  , ⟨"kissat_congruence_match_xor", [i64, i32, i32, .bool], [i32], congMatchXorSpec, true⟩
  , ⟨"kissat_congruence_ht_remove", [i64, i64, i64, i64, i64], [], congHtRemoveSpec, true⟩
  , ⟨"kissat_congruence_eval_gate", [i64, i64, i64, i64, i32, i64], [i64],
      congEvalGateSpec, true⟩
  , ⟨"kissat_congruence_worklist_extract", [i64, i64, i64, i64], [i64],
      congWorklistExtractSpec, true⟩
  , ⟨"kissat_congruence_worklist_merge", [i64, i64, i64, i64], [i64],
      congWorklistMergeSpec, true⟩
  , ⟨"kissat_congruence_sift_pairs", [i64, i64, i64], [], congSiftPairsSpec, true⟩
  , ⟨"kissat_congruence_sort_pairs", [i64, i64], [], congSortPairsSpec, true⟩
  , ⟨"kissat_congruence_forward_subsume", [i64, i64], [i64], congFwdSubsumeSpec, true⟩
  , ⟨"kissat_congruence_u64_sift", [i64, i64, i64], [], congU64SiftSpec, true⟩
  , ⟨"kissat_congruence_u64_sort", [i64, i64], [], congU64SortSpec, true⟩
  , ⟨"kissat_congruence_bsearch_u64", [i64, i64, i64, i64], [.bool], congBsearchU64Spec, true⟩
  , ⟨"kissat_congruence_copy_condbin", [i64, i32, i64, i64], [i64], congCopyCondbinSpec, true⟩
  , ⟨"kissat_congruence_extract_condeq", [i64, i64, i64, i64], [i64],
      congExtractCondeqSpec, true⟩
  , ⟨"kissat_congruence_merge_condeq", [i64, i32, i64, i64, i32, i32], [i32],
      congMergeCondeqSpec, true⟩
  , ⟨"kissat_congruence_extract_ites", [i64, i32, i32, i64], [i32], congExtractItesSpec, true⟩
  , ⟨"kissat_cong_save_clear_bins", [i64, i64, i64], [i64], congSaveClearBinsSpec, true⟩
  , ⟨"kissat_cong_restore_bins", [i64, i64, i64], [], congRestoreBinsSpec, true⟩
  , ⟨"kissat_congruence", [i64, i64], [i64], congDenseSpec, true⟩ ]

end LeanQbe.T.Examples.Kissat.Spec.Congruence
