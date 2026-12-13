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
# Shared Congruence Invariants, Footprints & Frame Helpers (`Spec.Congruence.Base`)

Pure array-footprint tag lists (`Spec.ArrSet`), Option D header frame helpers (`FullHdr.CfgEq`),
union-find `CongReprInv`, unified gate (`CongGateAt`, `CongGateSeqOk`, `CongGateInSeq`,
`CongHtInv`, `CongClHtInv`), worklist (`CongCtrlLayout`, `CongQueueCtx`), pair-sort
(`CongPairsOk`), and conditional-ITE (`MaxHeapRange`, `SortedRange64`, `CondBinElemOk`,
`CondEqElemOk`) predicates shared across all `32` per-function specifications under
`Spec/Congruence/*.lean`.

Zero `Spec` function contracts, zero theorems, zero `Src.*` imports, zero `Proof.*` imports,
zero `FullMem`.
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

end LeanQbe.T.Examples.Kissat.Spec.Congruence
