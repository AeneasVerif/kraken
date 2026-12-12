/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.SmtLib2.Sort
public import LeanQbe.T.Examples.Cpc.Wire.Format
public import LeanQbe.T.Examples.Cpc.Wire.Opcodes
public import LeanQbe.T.Examples.Cpc.Wire.Decode
public import LeanQbe.T.Examples.Cpc.Wire.Wf
public import LeanQbe.T.Examples.Cpc.Dag.View
public import LeanQbe.T.Examples.Cpc.Dag.Typing
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.Header
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.HeaderLemmas
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Core
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Inv
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.SpecMeta
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.Base
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.NodeLit
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.DecodeBridge
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.TypingTables
import LeanQbe.T.Logic.FrameCalc.Std.BytesU32
import Init.Omega

/-!
# Full `PROB` & `PROB ‖ CERT` Table Typing Soundness Bridge (`TypingBridge`)

Connects C0 byte-level Pass-1 invariants (`RawProbValid`, `RawCertTablesValid`) to
`Wire.splitIn0`, `Wire.decodeCert`, `Wire.Prob.Wf`, `DagView.validateTables?`,
`DagView.Wf`, `DagView.FullWf`, `DagView.StrictBinders`, and `DagView.QuantifierFree`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate

open LeanQbe.T.FC.BytesU32
open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Cpc.Dag
open LeanQbe.T.Examples.Cpc.CheckCore.Src
open LeanQbe.T.Examples.Cpc.CheckCore.Spec LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs

/-! ## 1. List, Limb, and Record Helpers -/

private theorem getLast?_append_singleton {α : Type} (xs : List α) (x : α) :
    (xs ++ [x]).getLast? = some x := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b ys => exact ih

private theorem map_range_getLast? {α : Type} (f : Nat → α) {n : Nat} (hn : 1 ≤ n) :
    ((List.range n).map f).getLast? = some (f (n - 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel, List.range_succ, List.map_append, List.map_cons, List.map_nil]
  exact getLast?_append_singleton _ _

public theorem nr_op_toUInt16_eq (nr : CpcNodeRec) :
    (UInt32.ofBitVec nr.op_ar).toUInt16 = UInt16.ofNat (nr.op_ar &&& 0xFFFF#32).toNat := by
  apply UInt16.toNat_inj.mp
  have h1 : (nr.op_ar &&& 0xFFFF#32).toNat = nr.op_ar.toNat % 65536 := by
    rw [BitVec.toNat_and, show (0xFFFF#32 : BitVec 32).toNat = 2 ^ 16 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  simp only [UInt32.toNat_toUInt16, UInt16.toNat_ofNat', h1]
  change nr.op_ar.toNat % 65536 = (nr.op_ar.toNat % 65536) % 65536
  rw [Nat.mod_mod]

public theorem arityCode_of_toUInt16_toNat {ar : ArityCode} {k : Nat}
    (h : ar.toUInt16.toNat = k) :
    (k = 0 → ar = .inline0) ∧
    (k = 1 → ar = .inline1) ∧
    (k = 2 → ar = .inline2) ∧
    (k = 3 → ar = .pooled) ∧
    (k = 4 → ar = .literal) ∧
    (k = 5 → ar = .symRef) ∧
    (k = 6 → ar = .symApp) := by
  cases ar <;> { dsimp [ArityCode.toUInt16] at h; subst h; decide }

private theorem isNonBinderRecB_of_nodeOp {r : NodeRec} {op : NodeOp}
    (hop : NodeOp.ofUInt16? r.op = some op) (hnb : isBinderNodeOp op = false) :
    isNonBinderRecB r = true := by
  have hcode : op.toUInt16 = r.op := toUInt16_of_nodeOpOfUInt16? hop
  unfold isNonBinderRecB
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, ← hcode]
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;> intro heq <;> {
    have h1 := congrArg NodeOp.ofUInt16? heq
    rw [NodeOp.ofUInt16?_toUInt16, NodeOp.ofUInt16?_toUInt16] at h1
    cases h1
    cases hnb
  }

private theorem symAppArgsMatchB_of_getElem {acc : Array ValidNodeInfo} :
    ∀ (cids : List Nat) (dom : List SmtSort),
      cids.length = dom.length →
      (∀ j < cids.length,
        ∃ c s, cids[j]? = some c ∧ dom[j]? = some s ∧
          ∃ hc : c < acc.size, acc[c].sort = s) →
      symAppArgsMatchB acc cids dom = true
  | [], [], _, _ => rfl
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen
  | c :: cs, s :: ss, hlen, hmatch => by
    rcases hmatch 0 (Nat.zero_lt_succ _) with ⟨c', s', hc0, hs0, hcLt, hsEq⟩
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hc0 hs0
    subst hc0; subst hs0
    have htail : ∀ j < cs.length,
        ∃ c1 s1, cs[j]? = some c1 ∧ ss[j]? = some s1 ∧
          ∃ hc1 : c1 < acc.size, acc[c1].sort = s1 := by
      intro j hj
      simpa using hmatch (j + 1) (Nat.succ_lt_succ hj)
    have hih := symAppArgsMatchB_of_getElem cs ss (by simp at hlen; exact hlen) htail
    dsimp only [symAppArgsMatchB]; rw [dite_eq_left hcLt]
    simp only [hsEq, beq_self_eq_true, Bool.true_and, hih]

private theorem rawOpChildren_inline {poolBs : List UInt8} {poolWordOff : Nat} {nr : CpcNodeRec} :
    ((nr.op_ar >>> 16) = 0#32 → rawOpChildren poolBs poolWordOff nr = []) ∧
    ((nr.op_ar >>> 16) = 1#32 → rawOpChildren poolBs poolWordOff nr = [nr.a0.toNat]) ∧
    ((nr.op_ar >>> 16) = 2#32 →
      rawOpChildren poolBs poolWordOff nr = [nr.a0.toNat, nr.a1.toNat]) ∧
    ((nr.op_ar >>> 16) = 3#32 →
      rawOpChildren poolBs poolWordOff nr =
        (List.range nr.a1.toNat).map fun j =>
          u32AtBytes poolBs (poolWordOff + nr.a0.toNat + j)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h; unfold rawOpChildren; rw [h]; rfl
  · intro h; unfold rawOpChildren rawOpChildAt; rw [h]; rfl
  · intro h; unfold rawOpChildren rawOpChildAt; rw [h]; rfl
  · intro h
    unfold rawOpChildren rawOpChildAt
    rw [h]
    dsimp only
    simp only [show (3#32 : BitVec 32) ≠ 1#32 by decide,
      show (3#32 : BitVec 32) ≠ 2#32 by decide, ↓reduceIte]
    apply List.map_congr_left
    intro j _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u32AtBytes_lt _ _)]

/-! ## 2. Combined `SortsMatchRaw`, `SymsMatchRaw`, and `NodesMatchRaw` Invariants -/

private def SortsMatchRaw (in0 cert : List UInt8) (nProbSorts : Nat)
    (sorts : Array SmtSort) : Prop :=
  ∀ sid < sorts.size,
    ∃ s, sorts[sid]? = some s ∧
      phase1SortPack s = some (rawSortPack in0 cert nProbSorts sid)

private theorem sortsMatchRaw_getElem {in0 cert : List UInt8} {nProbSorts : Nat}
    {sorts : Array SmtSort} (hm : SortsMatchRaw in0 cert nProbSorts sorts)
    (sid : Nat) (h : sid < sorts.size) :
    phase1SortPack sorts[sid] = some (rawSortPack in0 cert nProbSorts sid) := by
  rcases hm sid h with ⟨s, hsGet, hsPack⟩
  rw [Array.getElem?_eq_getElem h] at hsGet
  rwa [Option.some.inj hsGet]

private theorem sortsMatchRaw_of_getElem? {in0 cert : List UInt8} {nProbSorts : Nat}
    {sorts : Array SmtSort} (hm : SortsMatchRaw in0 cert nProbSorts sorts)
    {sid : Nat} {s : SmtSort} (hget : sorts[sid]? = some s) :
    phase1SortPack s = some (rawSortPack in0 cert nProbSorts sid) := by
  have hlt : sid < sorts.size := by
    cases hd : decide (sid < sorts.size) with
    | true => exact of_decide_eq_true hd
    | false =>
      rw [Array.getElem?_eq_none (Nat.le_of_not_lt (of_decide_eq_false hd))] at hget
      cases hget
  rw [Array.getElem?_eq_getElem hlt] at hget
  rw [← Option.some.inj hget]
  exact sortsMatchRaw_getElem hm sid hlt

private def SymsMatchRaw (in0 cert : List UInt8) (nProbSorts : Nat)
    (syms : Array (SymKind × FunSig)) : Prop :=
  ∀ symId < syms.size,
    ∃ entry, syms[symId]? = some entry ∧
      entry.1 = .funSym ∧
      entry.2.args.length = ((rawSymRec in0 cert symId).kind_arity >>> 8).toNat ∧
      phase1SortPack entry.2.ret =
        some (rawSortPack in0 cert nProbSorts (rawSymRec in0 cert symId).ret_sort.toNat) ∧
      (∀ j < ((rawSymRec in0 cert symId).kind_arity >>> 8).toNat,
        let domSid := u32AtBytes (rawSymPoolSlice in0 cert symId).1
          ((rawSymPoolSlice in0 cert symId).2 / 4 +
            (rawSymRec in0 cert symId).arg_pool_off.toNat + j)
        ∃ domS, entry.2.args[j]? = some domS ∧
          phase1SortPack domS = some (rawSortPack in0 cert nProbSorts domSid))

private def NodesMatchRaw (in0 cert : List UInt8) (acc : Array ValidNodeInfo) : Prop :=
  ∀ (c : Nat) (hc : c < acc.size),
    phase1SortPack acc[c].sort = some (rawNodeSpack in0 cert c) ∧
    acc[c].varSymId? = none ∧
    (rawNodeNatLitCode in0 cert c ≠ 0xFFFFFFFFFFFFFFFF#64 → (acc[c].natLit?).isSome = true) ∧
    ((rawNodeNatLitCode in0 cert c).toNat < 0xFFFFFFFFFFFFFFFE →
      acc[c].natLit? = some (rawNodeNatLitCode in0 cert c).toNat)

private theorem nodesMatchRaw_push {in0 cert : List UInt8} {acc : Array ValidNodeInfo}
    {info : ValidNodeInfo} (hacc : NodesMatchRaw in0 cert acc)
    (hsp : phase1SortPack info.sort = some (rawNodeSpack in0 cert acc.size))
    (hvar : info.varSymId? = none)
    (hns : rawNodeNatLitCode in0 cert acc.size ≠ 0xFFFFFFFFFFFFFFFF#64 →
      info.natLit?.isSome = true)
    (hnv : (rawNodeNatLitCode in0 cert acc.size).toNat < 0xFFFFFFFFFFFFFFFE →
      info.natLit? = some (rawNodeNatLitCode in0 cert acc.size).toNat) :
    NodesMatchRaw in0 cert (acc.push info) := by
  intro c hc
  rw [Array.size_push] at hc
  by_cases hlt : c < acc.size
  · simp only [Array.getElem_push_lt hlt]
    exact hacc c hlt
  · have heq : c = acc.size := by omega
    subst heq
    simp only [Array.getElem_push_eq]
    exact ⟨hsp, hvar, hns, hnv⟩

/-! ## 3. Single-Node & Node-Table Bridge (`validateNodeRec?` & `validateNodeTable?`) -/

public theorem validateNodeRec?_lit_of_raw {in0 cert litBs : List UInt8}
    {localPool : Array UInt32} {localLits : Array UInt64}
    {sorts : Array SmtSort} {syms : Array (SymKind × FunSig)}
    {acc : Array ValidNodeInfo} {r : NodeRec}
    {litOff : Nat} {nr : CpcNodeRec} {declSort : SmtSort} {declSp : BitVec 64}
    (hlits : ∀ i (hi : i < localLits.size),
      localLits[i] = UInt64.ofBitVec (u64AtByteOff litBs litOff i))
    (hsortLt : r.sortId.toNat < sorts.size)
    (hdSort : sorts[r.sortId.toNat]'hsortLt = declSort)
    (hdPack : phase1SortPack declSort = some declSp)
    (harR : r.ar = .literal)
    (ha0Eq : r.a0 = UInt32.ofBitVec nr.a0)
    (ha1Eq : r.a1 = UInt32.ofBitVec nr.a1)
    (hopEq : r.op = UInt16.ofNat (nr.op_ar &&& 0xFFFF#32).toNat)
    (hspSelf : rawNodeSpack in0 cert acc.size = declSp)
    (hnrSelf : rawNodeRec in0 cert acc.size = nr)
    (har4 : (nr.op_ar >>> 16) = 4#32)
    (hlitMatch :
      if acc.size < (probHdrAt in0).toWire.nNodes.toNat then
        u64AtByteOff in0 (probHdrAt in0).toWire.layout.litOff nr.a0.toNat =
          u64AtByteOff litBs litOff nr.a0.toNat
      else
        u64AtByteOff cert (certHdrAt cert).toWire.layout.litXOff nr.a0.toNat =
          u64AtByteOff litBs litOff nr.a0.toNat)
    (hlit : RawNodeLitOk litBs litOff localLits.size
      (nr.op_ar &&& 0xFFFF#32) declSp nr.a0 nr.a1) :
    ∃ info : ValidNodeInfo,
      validateNodeRec? localPool localLits sorts syms acc r = some info ∧
      isNonBinderRecB r = true ∧
      phase1SortPack info.sort = some (rawNodeSpack in0 cert acc.size) ∧
      info.varSymId? = none ∧
      (rawNodeNatLitCode in0 cert acc.size ≠ 0xFFFFFFFFFFFFFFFF#64 →
        info.natLit?.isSome = true) ∧
      ((rawNodeNatLitCode in0 cert acc.size).toNat < 0xFFFFFFFFFFFFFFFE →
        info.natLit? = some (rawNodeNatLitCode in0 cert acc.size).toNat) := by
  rcases hlit with ⟨hbnd, hcases⟩
  have ha0N : r.a0.toNat = nr.a0.toNat := by rw [ha0Eq]; rfl
  have ha1N : r.a1.toNat = nr.a1.toNat := by rw [ha1Eq]; rfl
  have hbndR : ¬ (r.a0.toNat + r.a1.toNat > localLits.size) := by omega
  have hext := extractLitLimbs?_of_raw litOff hlits r.a0.toNat r.a1.toNat (by omega)
  let ls := (List.range r.a1.toNat).map fun j =>
    UInt64.ofBitVec (u64AtByteOff litBs litOff (r.a0.toNat + j))
  rcases hcases with
    ⟨hop4, hdI, htop⟩ | ⟨hop5, hdI, ha1Pos, htop⟩ | ⟨hop6, htag3, ha1Want, htop⟩
  · have hdEq : declSort = .int := (phase1SortPack_eq_int_iff hdPack).mp hdI
    have hrOp : r.op = 0x0004 := by rw [hopEq, hop4]; rfl
    have hopSome : NodeOp.ofUInt16? r.op = some .intPos := by rw [hrOp]; rfl
    have hnb : isNonBinderRecB r = true := isNonBinderRecB_of_nodeOp hopSome rfl
    have hnz : nonZeroTopLimbB ls = true := by
      rw [nonZeroTopLimbB_eq_getLast]
      rcases htop with ha1Z | htopNe
      · have h0 : r.a1.toNat = 0 := by omega
        simp [ls, h0]
      · by_cases ha1Z : nr.a1.toNat = 0
        · have h0 : r.a1.toNat = 0 := by omega
          simp [ls, h0]
        · have ha1P : 1 ≤ r.a1.toNat := by omega
          rw [map_range_getLast? _ ha1P]
          dsimp only
          rw [bne_iff_ne]
          intro hzero
          apply htopNe
          have hidx : r.a0.toNat + (r.a1.toNat - 1) = nr.a0.toNat + nr.a1.toNat - 1 := by omega
          rw [← hidx]
          exact congrArg UInt64.toBitVec hzero
    refine ⟨{ sort := .int, natLit? := some (limbsToNat ls) }, ?_, hnb, ?_, rfl,
      fun _ => rfl, ?_⟩
    · dsimp only [validateNodeRec?, bind, Bind.bind, Option.bind]
      rw [dite_eq_left hsortLt, hopSome, harR]; dsimp only
      rw [ite_eq_right hbndR, hext]; dsimp only [bind, Bind.bind, Option.bind]
      rw [hdSort, hdEq, beq_self_eq_true]; change (if (true && nonZeroTopLimbB ls) = true then
        some ({ sort := .int, natLit? := some (limbsToNat ls) } : ValidNodeInfo) else none) = _
      rw [hnz]; rfl
    · rw [hspSelf, hdI]; rfl
    · intro hsmall
      unfold rawNodeNatLitCode at hsmall ⊢
      dsimp only at hsmall ⊢
      simp only [hnrSelf, har4, hop4, bne_self_eq_false, Bool.false_or,
        Bool.false_eq_true, ↓reduceIte] at hsmall ⊢
      by_cases ha1Zero : nr.a1 = 0#32
      · simp only [ha1Zero, ↓reduceIte] at hsmall ⊢
        have hr1Z : r.a1.toNat = 0 := by rw [ha1N, ha1Zero]; rfl
        dsimp only [ls]; rw [hr1Z]; rfl
      · simp only [ha1Zero, ↓reduceIte] at hsmall ⊢
        by_cases ha1Gt1 : 1 < nr.a1.toNat
        · simp only [ha1Gt1, ↓reduceIte] at hsmall
          exact absurd hsmall (by decide)
        · simp only [ha1Gt1, ↓reduceIte] at hsmall ⊢
          have ha1One : nr.a1.toNat = 1 := by
            have hne0 : nr.a1.toNat ≠ 0 := fun h => ha1Zero (BitVec.eq_of_toNat_eq h)
            omega
          have hr1One : r.a1.toNat = 1 := by omega
          have hls1 : ls = [UInt64.ofBitVec (u64AtByteOff litBs litOff nr.a0.toNat)] := by
            simp [ls, hr1One, ha0N]
          have hvalEq :
              (if acc.size < (probHdrAt in0).toWire.nNodes.toNat then
                u64AtByteOff in0 (probHdrAt in0).toWire.layout.litOff nr.a0.toNat
              else
                u64AtByteOff cert (certHdrAt cert).toWire.layout.litXOff nr.a0.toNat) =
              u64AtByteOff litBs litOff nr.a0.toNat := by
            split at hlitMatch <;> rename_i hcond <;> simp [hcond, hlitMatch]
          rw [hvalEq] at hsmall ⊢
          by_cases hbig : 0xFFFFFFFFFFFFFFFE ≤ (u64AtByteOff litBs litOff nr.a0.toNat).toNat
          · simp only [hbig, ↓reduceIte] at hsmall
            exact absurd hsmall (by decide)
          · simp only [hbig, ↓reduceIte] at hsmall ⊢
            rw [hls1]
            dsimp only [limbsToNat]; rw [Nat.zero_mul, Nat.add_zero]; rfl
  · have hdEq : declSort = .int := (phase1SortPack_eq_int_iff hdPack).mp hdI
    have hrOp : r.op = 0x0005 := by rw [hopEq, hop5]; rfl
    have hopSome : NodeOp.ofUInt16? r.op = some .intNeg := by rw [hrOp]; rfl
    have hnb : isNonBinderRecB r = true := isNonBinderRecB_of_nodeOp hopSome rfl
    have ha1P : 1 ≤ r.a1.toNat := by omega
    have hnotEmpty : ls.isEmpty = false := by
      rw [List.isEmpty_eq_false_iff]
      intro hnil
      have hlen := congrArg List.length hnil
      simp [ls] at hlen; omega
    have hnz : nonZeroTopLimbB ls = true := by
      rw [nonZeroTopLimbB_eq_getLast, map_range_getLast? _ ha1P]
      dsimp only; rw [bne_iff_ne]
      intro hzero; apply htop
      have hidx : r.a0.toNat + (r.a1.toNat - 1) = nr.a0.toNat + nr.a1.toNat - 1 := by omega
      rw [← hidx]; exact congrArg UInt64.toBitVec hzero
    have hbadNat : rawNodeNatLitCode in0 cert acc.size = 0xFFFFFFFFFFFFFFFF#64 := by
      unfold rawNodeNatLitCode; dsimp only; simp [hnrSelf, har4, hop5]
    refine ⟨{ sort := .int }, ?_, hnb, by rw [hspSelf, hdI]; rfl, rfl,
      fun hne => absurd hbadNat hne,
      fun hlt => by rw [hbadNat] at hlt; exact absurd hlt (by decide)⟩
    dsimp only [validateNodeRec?, bind, Bind.bind, Option.bind]
    rw [dite_eq_left hsortLt, hopSome, harR]; dsimp only
    rw [ite_eq_right hbndR, hext]; dsimp only [bind, Bind.bind, Option.bind]
    rw [hdSort, hdEq, beq_self_eq_true]
    change (if ((true && !ls.isEmpty) && nonZeroTopLimbB ls) = true then
      some ({ sort := .int } : ValidNodeInfo) else none) = _
    rw [hnotEmpty, hnz]; rfl
  · rcases (phase1SortPack_bv_tag_iff hdPack).mp htag3 with
      ⟨w, hw1, _, hdEq, hloW, _⟩
    rw [hloW] at ha1Want htop
    have hrOp : r.op = 0x0006 := by rw [hopEq, hop6]; rfl
    have hopSome : NodeOp.ofUInt16? r.op = some .bvLit := by rw [hrOp]; rfl
    have hnb : isNonBinderRecB r = true := isNonBinderRecB_of_nodeOp hopSome rfl
    have hbadNat : rawNodeNatLitCode in0 cert acc.size = 0xFFFFFFFFFFFFFFFF#64 := by
      unfold rawNodeNatLitCode; dsimp only; simp [hnrSelf, har4, hop6]
    have hcanon : bvLitCanonicalB w ls = true := by
      dsimp only [bvLitCanonicalB]
      have hlenW : (ls.length == (w + 63) / 64) = true := by
        simp [ls, ha1N, ha1Want]
      rw [hlenW, Bool.true_and]
      rcases htop with hrem0 | hsh0
      · simp [hrem0]
      · by_cases hrem0 : w % 64 == 0
        · simp [hrem0]
        · simp only [hrem0, Bool.false_or]
          have ha1P : 1 ≤ r.a1.toNat := by omega
          rw [map_range_getLast? _ ha1P]
          dsimp only; rw [beq_iff_eq]
          apply UInt64.toNat_inj.mp
          have hrU64 : (w % 64).toUInt64.toNat % 64 = w % 64 := by
            have hr64 : w % 64 < 64 := Nat.mod_lt _ (by decide)
            have hrlt : w % 64 < 2 ^ 64 := Nat.lt_trans hr64 (by decide)
            change ((w % 64) % (2 ^ 64)) % 64 = w % 64
            rw [Nat.mod_eq_of_lt hrlt, Nat.mod_eq_of_lt hr64]
          rw [UInt64.toNat_shiftRight, hrU64]
          have hidx : r.a0.toNat + (r.a1.toNat - 1) = nr.a0.toNat + nr.a1.toNat - 1 := by omega
          rw [hidx]
          have htn := congrArg BitVec.toNat hsh0
          rwa [BitVec.toNat_ushiftRight] at htn
    refine ⟨{ sort := .bv w }, ?_, hnb, by rw [← hdEq, hspSelf]; exact hdPack, rfl,
      fun hne => absurd hbadNat hne,
      fun hlt => by rw [hbadNat] at hlt; exact absurd hlt (by decide)⟩
    dsimp only [validateNodeRec?, bind, Bind.bind, Option.bind]
    rw [dite_eq_left hsortLt, hopSome, harR]; dsimp only
    rw [ite_eq_right hbndR, hext, hdSort, hdEq]; dsimp only [bind, Bind.bind, Option.bind]
    change (if bvLitCanonicalB w ls = true then
      some ({ sort := .bv w } : ValidNodeInfo) else none) = _
    rw [ite_eq_left hcanon]

private theorem validateNodeRec?_of_rawOneNodeOk {isCert : Bool} {in0 cert : List UInt8}
    {localPool : Array UInt32} {localLits : Array UInt64}
    {sorts : Array SmtSort} {syms : Array (SymKind × FunSig)}
    {acc : Array ValidNodeInfo} {r : NodeRec}
    (hsortsSz : sorts.size = rawSortBound isCert in0 cert)
    (hsymsSz : syms.size = rawSymBound isCert in0 cert)
    (hsorts : SortsMatchRaw in0 cert (probHdrAt in0).toWire.nSorts.toNat sorts)
    (hsyms : SymsMatchRaw in0 cert (probHdrAt in0).toWire.nSorts.toNat syms)
    (hnodes : NodesMatchRaw in0 cert acc)
    (hpoolSz : localPool.size = (rawLocalPoolLit isCert in0 cert).2.2.1)
    (hlitsSz : localLits.size = (rawLocalPoolLit isCert in0 cert).2.2.2.2)
    (hpool : ∀ i (hi : i < localPool.size),
      localPool[i] = UInt32.ofNat (u32AtBytes (rawLocalPoolLit isCert in0 cert).1
        ((rawLocalPoolLit isCert in0 cert).2.1 / 4 + i)))
    (hlits : ∀ i (hi : i < localLits.size),
      localLits[i] = UInt64.ofBitVec (u64AtByteOff (rawLocalPoolLit isCert in0 cert).1
        (rawLocalPoolLit isCert in0 cert).2.2.2.1 i))
    (hselfSide : if isCert then (probHdrAt in0).toWire.nNodes.toNat ≤ acc.size
                 else acc.size < (probHdrAt in0).toWire.nNodes.toNat)
    (hwire : (rawNodeRec in0 cert acc.size).toWire? = some r)
    (hok : RawOneNodeOk isCert in0 cert acc.size) :
    ∃ info : ValidNodeInfo,
      validateNodeRec? localPool localLits sorts syms acc r = some info ∧
      isNonBinderRecB r = true ∧
      NodesMatchRaw in0 cert (acc.push info) := by
  have hlitMatch0 :
      if acc.size < (probHdrAt in0).toWire.nNodes.toNat then
        ∀ idx, u64AtByteOff in0 (probHdrAt in0).toWire.layout.litOff idx =
          u64AtByteOff (rawLocalPoolLit isCert in0 cert).1
            (rawLocalPoolLit isCert in0 cert).2.2.2.1 idx
      else
        ∀ idx, u64AtByteOff cert (certHdrAt cert).toWire.layout.litXOff idx =
          u64AtByteOff (rawLocalPoolLit isCert in0 cert).1
            (rawLocalPoolLit isCert in0 cert).2.2.2.1 idx := by
    cases isCert with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hselfSide
      simp [hselfSide, rawLocalPoolLit]
    | true =>
      simp only [↓reduceIte] at hselfSide
      have hnotLt : ¬ acc.size < (probHdrAt in0).toWire.nNodes.toNat := by omega
      simp [hnotLt, rawLocalPoolLit]
  dsimp only [RawOneNodeOk, RawNodeSymOk] at hok
  have hspSelf0 : rawNodeSpack in0 cert acc.size =
      rawSortPack in0 cert (probHdrAt in0).toWire.nSorts.toNat
        (rawNodeRec in0 cert acc.size).sort_id.toNat := rfl
  rcases hrl : rawLocalPoolLit isCert in0 cert with ⟨poolBs, poolOff, nPool, litOff, nLit⟩
  rw [hrl] at hok hpoolSz hlitsSz hpool hlits hlitMatch0
  dsimp only at hok hpoolSz hlitsSz hpool hlits hlitMatch0
  generalize hnr : rawNodeRec in0 cert acc.size = nr at hok hwire hspSelf0
  rcases hok with ⟨hsidBnd, harLe6, hbody⟩
  rcases CpcNodeRec.toWire?_of_ar_le6 (nr := nr) harLe6 with ⟨arCode, harCodeN, hwEq⟩
  rw [hwire] at hwEq
  have hrEq := Option.some.inj hwEq
  have ha0Eq : r.a0 = UInt32.ofBitVec nr.a0 := by rw [hrEq]
  have ha1Eq : r.a1 = UInt32.ofBitVec nr.a1 := by rw [hrEq]
  have ha0N : r.a0.toNat = nr.a0.toNat := by rw [ha0Eq]; rfl
  have ha1N : r.a1.toNat = nr.a1.toNat := by rw [ha1Eq]; rfl
  have hopEq : r.op = UInt16.ofNat (nr.op_ar &&& 0xFFFF#32).toNat := by
    rw [hrEq]; exact nr_op_toUInt16_eq nr
  have harR : r.ar = arCode := by rw [hrEq]
  have hsidN : r.sortId.toNat = nr.sort_id.toNat := by rw [hrEq]; rfl
  have hsortLt : r.sortId.toNat < sorts.size := by omega
  have hdPack0 : phase1SortPack (sorts[r.sortId.toNat]'hsortLt) =
      some (rawSortPack in0 cert (probHdrAt in0).toWire.nSorts.toNat nr.sort_id.toNat) := by
    rcases hsorts r.sortId.toNat hsortLt with ⟨s, hsGet, hsPack⟩
    rw [hsidN] at hsPack
    rw [Array.getElem?_eq_getElem hsortLt] at hsGet
    rwa [Option.some.inj hsGet]
  have harCases := arityCode_of_toUInt16_toNat harCodeN
  rcases hbody with ⟨har56, hsymOk⟩ | ⟨har4, hlitOk⟩ | ⟨harLe3, harShape, hopCases⟩
  · -- Symbol node (`ar ∈ {5, 6}`)
    rcases hsymOk with
      ⟨har5, hop0, ha1Z, hsymBnd, harYr0, hretSp⟩ |
      ⟨harNe5, hop1, ha1Ge2, hpoolBnd, hsymBnd, harYrEq, hretSp, hplt, hargSp⟩
    · have harEq5 : r.ar = .symRef := by
        rw [harR]; exact harCases.2.2.2.2.2.1 (by rw [har5]; rfl)
      have hrOp : r.op = 0x0000 := by rw [hopEq, hop0]; rfl
      have hopSome : NodeOp.ofUInt16? r.op = some .symRef := by rw [hrOp]; rfl
      have hrA1 : r.a1 = 0 := by rw [ha1Eq, ha1Z]; rfl
      have hsymLt : r.a0.toNat < syms.size := by omega
      rcases hsyms r.a0.toNat hsymLt with ⟨⟨skind, fsig⟩, heGet, hkindF, hargsLen, hretPack, _⟩
      dsimp only at hkindF hargsLen hretPack
      rw [Array.getElem?_eq_getElem hsymLt] at heGet
      have heEq := Option.some.inj heGet
      rw [ha0N] at hargsLen hretPack
      have hargsEmpty : fsig.args.isEmpty = true := by
        rw [List.isEmpty_iff, ← List.length_eq_zero_iff, hargsLen, harYr0]; rfl
      have hretEq : fsig.ret = sorts[r.sortId.toNat]'hsortLt :=
        phase1SortPack_inj (by rwa [hretSp] at hretPack) hdPack0
      have hbadNat : rawNodeNatLitCode in0 cert acc.size = 0xFFFFFFFFFFFFFFFF#64 := by
        unfold rawNodeNatLitCode; dsimp only
        simp [hnr, har5]
      refine ⟨{ sort := sorts[r.sortId.toNat]'hsortLt }, ?_,
        isNonBinderRecB_of_nodeOp hopSome rfl,
        nodesMatchRaw_push hnodes (by rwa [hspSelf0]) rfl (fun hne => absurd hbadNat hne)
          (fun hlt => by rw [hbadNat] at hlt; exact absurd hlt (by decide))⟩
      dsimp only [validateNodeRec?, bind, Bind.bind, Option.bind]
      rw [dite_eq_left hsortLt, hopSome, harEq5, hrA1]; dsimp only
      rw [dite_eq_left hsymLt, heEq]; dsimp only
      rw [hkindF, hargsEmpty, hretEq]
      simp only [beq_self_eq_true, Bool.true_and, ↓reduceIte]
      rfl
    · have har6 : (nr.op_ar >>> 16) = 6#32 := by
        rcases har56 with h5 | h6
        · exact absurd h5 harNe5
        · exact h6
      have harEq6 : r.ar = .symApp := by
        rw [harR]; exact harCases.2.2.2.2.2.2 (by rw [har6]; rfl)
      have hrOp : r.op = 0x0001 := by rw [hopEq, hop1]; rfl
      have hopSome : NodeOp.ofUInt16? r.op = some .symApp := by rw [hrOp]; rfl
      have hoffLt : r.a0.toNat < localPool.size := by omega
      have hpoolLe : ¬ (r.a0.toNat + r.a1.toNat > localPool.size) := by omega
      have hrA1NotLt2 : ¬ (r.a1.toNat < 2) := by omega
      have hsymIdEq : (localPool[r.a0.toNat]'hoffLt).toNat =
          u32AtBytes poolBs (poolOff / 4 + nr.a0.toNat) := by
        rw [hpool r.a0.toNat hoffLt, ha0N, UInt32.toNat_ofNat',
          Nat.mod_eq_of_lt (u32AtBytes_lt _ _)]
      have hsymLt : (localPool[r.a0.toNat]'hoffLt).toNat < syms.size := by omega
      rcases hsyms (localPool[r.a0.toNat]'hoffLt).toNat hsymLt with
        ⟨⟨skind, fsig⟩, heGet, hkindF, hargsLen, hretPack, hdomMatch⟩
      dsimp only at hkindF hargsLen hretPack hdomMatch
      rw [Array.getElem?_eq_getElem hsymLt] at heGet
      have heEq := Option.some.inj heGet
      rw [hsymIdEq] at hargsLen hretPack hdomMatch
      have hretEq : fsig.ret = sorts[r.sortId.toNat]'hsortLt :=
        phase1SortPack_inj (by rwa [hretSp] at hretPack) hdPack0
      have hargsLen' : fsig.args.length = r.a1.toNat - 1 := by
        rw [hargsLen, harYrEq, ha1N]
      have hplt' : RawPoolLt poolBs (poolOff / 4 + (r.a0.toNat + 1))
          (r.a1.toNat - 1) acc.size := by
        intro j hj
        rw [ha0N]
        have ha : poolOff / 4 + (nr.a0.toNat + 1) + j =
            poolOff / 4 + nr.a0.toNat + 1 + j := by omega
        rw [ha]; exact hplt j (by omega)
      have hextCh := extractPoolChildren?_of_rawPoolLt (poolWordOff := poolOff / 4) hpool
        (r.a1.toNat - 1) (r.a0.toNat + 1) acc.size (by omega) hplt'
      let argIds := (List.range (r.a1.toNat - 1)).map fun j =>
        u32AtBytes poolBs (poolOff / 4 + (r.a0.toNat + 1) + j)
      have hmatchB : symAppArgsMatchB acc argIds fsig.args = true := by
        apply symAppArgsMatchB_of_getElem argIds fsig.args
          (by simp [argIds, hargsLen'])
        intro j hj
        simp only [argIds, List.length_map, List.length_range] at hj
        have hjAr :
            j < ((rawSymRec in0 cert (u32AtBytes poolBs (poolOff / 4 + nr.a0.toNat))).kind_arity
              >>> 8).toNat := by
          rw [harYrEq]; omega
        rcases hdomMatch j hjAr with ⟨domS, hdomGet, hdomPack⟩
        let cid := u32AtBytes poolBs (poolOff / 4 + (r.a0.toNat + 1) + j)
        have hcidLt : cid < acc.size := hplt' j hj
        have hcGet : argIds[j]? = some cid := by
          simp [argIds, List.getElem?_map, List.getElem?_range hj, cid]
        have hcidEq : cid = u32AtBytes poolBs (poolOff / 4 + nr.a0.toNat + 1 + j) := by
          dsimp only [cid]; congr 1; omega
        have hspEq := hargSp j (by omega)
        have hcPack : phase1SortPack acc[cid].sort = some (rawNodeSpack in0 cert cid) :=
          (hnodes cid hcidLt).1
        have hsortEq : acc[cid].sort = domS := by
          apply phase1SortPack_inj hcPack
          rwa [hcidEq, hspEq]
        exact ⟨cid, domS, hcGet, hdomGet, hcidLt, hsortEq⟩
      have hbadNat : rawNodeNatLitCode in0 cert acc.size = 0xFFFFFFFFFFFFFFFF#64 := by
        unfold rawNodeNatLitCode; dsimp only
        simp [hnr, har6]
      refine ⟨{ sort := sorts[r.sortId.toNat]'hsortLt }, ?_,
        isNonBinderRecB_of_nodeOp hopSome rfl,
        nodesMatchRaw_push hnodes (by rwa [hspSelf0]) rfl (fun hne => absurd hbadNat hne)
          (fun hlt => by rw [hbadNat] at hlt; exact absurd hlt (by decide))⟩
      dsimp only [validateNodeRec?, bind, Bind.bind, Option.bind]
      rw [dite_eq_left hsortLt, hopSome, harEq6]; dsimp only
      rw [ite_eq_right (by simp only [hrA1NotLt2, hpoolLe, decide_false]; decide)]
      rw [dite_eq_left hoffLt, dite_eq_left hsymLt, heEq]; dsimp only
      rw [ite_eq_right (by simp only [hkindF, hargsLen', hretEq, bne_self_eq_false]; decide)]
      rw [hextCh]; dsimp only [bind, Bind.bind, Option.bind]
      change (if symAppArgsMatchB acc argIds fsig.args = true then _ else none) = _
      rw [ite_eq_left hmatchB]
  · -- Literal node (`ar = 4`)
    have harEq4 : r.ar = .literal := by
      rw [harR]; exact harCases.2.2.2.2.1 (by rw [har4]; rfl)
    have hlitMatch :
        if acc.size < (probHdrAt in0).toWire.nNodes.toNat then
          u64AtByteOff in0 (probHdrAt in0).toWire.layout.litOff nr.a0.toNat =
            u64AtByteOff poolBs litOff nr.a0.toNat
        else
          u64AtByteOff cert (certHdrAt cert).toWire.layout.litXOff nr.a0.toNat =
            u64AtByteOff poolBs litOff nr.a0.toNat := by
      split at hlitMatch0 <;> rename_i hc <;> simp [hc, hlitMatch0 nr.a0.toNat]
    rw [← hlitsSz] at hlitOk
    rcases validateNodeRec?_lit_of_raw (in0 := in0) (cert := cert) (localPool := localPool)
      (syms := syms) hlits hsortLt rfl hdPack0 harEq4 ha0Eq ha1Eq hopEq hspSelf0 hnr har4
      hlitMatch hlitOk with ⟨info, hval, hnb, hspI, hvarI, hnsI, hnvI⟩
    exact ⟨info, hval, hnb, nodesMatchRaw_push hnodes hspI hvarI hnsI hnvI⟩
  · -- Operator node (`ar ≤ 3`)
    have hchLt : ∀ c ∈ rawOpChildren poolBs (poolOff / 4) nr, c < acc.size := by
      rcases harShape with
        ⟨har0, _, _⟩ | ⟨har1, hc0, _⟩ | ⟨har2, hc0, hc1⟩ | ⟨har3, _, _, hplt⟩
      · rw [(rawOpChildren_inline).1 har0]; simp
      · rw [(rawOpChildren_inline).2.1 har1]; simp [hc0]
      · rw [(rawOpChildren_inline).2.2.1 har2]; simp [hc0, hc1]
      · rw [(rawOpChildren_inline).2.2.2 har3]
        intro c hc; rw [List.mem_map] at hc
        rcases hc with ⟨j, hj, rfl⟩
        rw [List.mem_range] at hj
        exact hplt j hj
    have hchSp : ∀ c (hc : c < acc.size),
        phase1SortPack acc[c].sort = some (rawNodeSpack in0 cert c) :=
      fun c hc => (hnodes c hc).1
    have hchNatS : ∀ c (hc : c < acc.size),
        rawNodeNatLitCode in0 cert c ≠ 0xFFFFFFFFFFFFFFFF#64 →
        (acc[c].natLit?).isSome = true :=
      fun c hc => (hnodes c hc).2.2.1
    have hchNatV : ∀ c (hc : c < acc.size),
        (rawNodeNatLitCode in0 cert c).toNat < 0xFFFFFFFFFFFFFFFE →
        acc[c].natLit? = some (rawNodeNatLitCode in0 cert c).toNat :=
      fun c hc => (hnodes c hc).2.2.2
    have hopTyped : ∃ nodeOp : NodeOp,
        NodeOp.ofUInt16? r.op = some nodeOp ∧
        isNonOpNodeTag nodeOp = false ∧
        isBinderNodeOp nodeOp = false ∧
        checkOpTypingB acc nodeOp (rawOpChildren poolBs (poolOff / 4) nr)
          (sorts[r.sortId.toNat]'hsortLt) = true := by
      rw [hopEq]
      rcases hopCases with ⟨_, hcore⟩ | ⟨_, hint⟩ | ⟨_, hbvIdx⟩ | ⟨_, hbvSimp⟩
      · exact checkOpTypingB_of_rawOpCoreOk hdPack0 hchLt hchSp hcore
      · exact checkOpTypingB_of_rawOpIntOk hdPack0 hchLt hchSp hint
      · exact checkOpTypingB_of_rawOpBvIdxOk hdPack0 hchLt hchSp hchNatS hchNatV hbvIdx
      · exact checkOpTypingB_of_rawOpBvSimpleOk hdPack0 hchLt hchSp hbvSimp
    rcases hopTyped with ⟨nodeOp, hopSome, hnonOp, hnonBind, htypeOk⟩
    have hbadNat : rawNodeNatLitCode in0 cert acc.size = 0xFFFFFFFFFFFFFFFF#64 := by
      unfold rawNodeNatLitCode; dsimp only
      have hne4 : (nr.op_ar >>> 16 != 4#32) = true := by
        rw [bne_iff_ne]; intro h4; rw [h4] at harLe3; exact absurd harLe3 (by decide)
      simp [hnr, hne4]
    refine ⟨{ sort := sorts[r.sortId.toNat]'hsortLt }, ?_,
      isNonBinderRecB_of_nodeOp hopSome hnonBind,
      nodesMatchRaw_push hnodes (by rwa [hspSelf0]) rfl (fun hne => absurd hbadNat hne)
        (fun hlt => by rw [hbadNat] at hlt; exact absurd hlt (by decide))⟩
    rcases harShape with
      ⟨har0, ha0Z, ha1Z⟩ | ⟨har1, hc0, ha1Z⟩ | ⟨har2, hc0, hc1⟩ | ⟨har3, ha1Ge3, hpLe, hplt⟩
    · have harEq0 : r.ar = .inline0 := by
        rw [harR]; exact harCases.1 (by rw [har0]; rfl)
      have hrA0 : r.a0 = 0 := by rw [ha0Eq, ha0Z]; rfl
      have hrA1 : r.a1 = 0 := by rw [ha1Eq, ha1Z]; rfl
      rw [(rawOpChildren_inline).1 har0] at htypeOk
      dsimp only [validateNodeRec?, bind, Bind.bind, Option.bind]
      rw [dite_eq_left hsortLt, hopSome, harEq0]; dsimp only
      simp only [hnonOp, hnonBind, hrA0, hrA1, bne_self_eq_false, Bool.or_self,
        Bool.false_eq_true, ↓reduceIte, htypeOk]
    · have harEq1 : r.ar = .inline1 := by
        rw [harR]; exact harCases.2.1 (by rw [har1]; rfl)
      have hrA1 : r.a1 = 0 := by rw [ha1Eq, ha1Z]; rfl
      have hnotGe : ¬ (r.a0.toNat ≥ acc.size) := by omega
      rw [(rawOpChildren_inline).2.1 har1, ← ha0N] at htypeOk
      dsimp only [validateNodeRec?, bind, Bind.bind, Option.bind]
      rw [dite_eq_left hsortLt, hopSome, harEq1]; dsimp only
      simp only [hnonOp, hnonBind, hnotGe, decide_false, hrA1, bne_self_eq_false,
        Bool.or_self, Bool.false_eq_true, ↓reduceIte, htypeOk]
    · have harEq2 : r.ar = .inline2 := by
        rw [harR]; exact harCases.2.2.1 (by rw [har2]; rfl)
      have hnotGe0 : ¬ (r.a0.toNat ≥ acc.size) := by omega
      have hnotGe1 : ¬ (r.a1.toNat ≥ acc.size) := by omega
      rw [(rawOpChildren_inline).2.2.1 har2, ← ha0N, ← ha1N] at htypeOk
      dsimp only [validateNodeRec?, bind, Bind.bind, Option.bind]
      rw [dite_eq_left hsortLt, hopSome, harEq2]; dsimp only
      simp only [hnonOp, hnonBind, hnotGe0, hnotGe1, decide_false, Bool.or_self,
        Bool.false_eq_true, ↓reduceIte, htypeOk]
    · have harEq3 : r.ar = .pooled := by
        rw [harR]; exact harCases.2.2.2.1 (by rw [har3]; rfl)
      have hnotGeP : ¬ (r.a0.toNat + r.a1.toNat > localPool.size) := by omega
      have ha1Ge3R : r.a1.toNat ≥ 3 := by omega
      have hplt' : RawPoolLt poolBs (poolOff / 4 + r.a0.toNat) r.a1.toNat acc.size := by
        rwa [ha0N, ha1N]
      have hext := extractPoolChildren?_of_rawPoolLt (poolWordOff := poolOff / 4) hpool
        r.a1.toNat r.a0.toNat acc.size (by omega) hplt'
      have hchEq : rawOpChildren poolBs (poolOff / 4) nr =
          (List.range r.a1.toNat).map fun j =>
            u32AtBytes poolBs (poolOff / 4 + r.a0.toNat + j) := by
        simp only [ha0N, ha1N]; exact (rawOpChildren_inline).2.2.2 har3
      rw [hchEq] at htypeOk
      dsimp only [validateNodeRec?, bind, Bind.bind, Option.bind]
      rw [dite_eq_left hsortLt, hopSome, harEq3]; dsimp only
      simp only [hnonOp, hnonBind, Bool.false_eq_true, ↓reduceIte, ha1Ge3R, decide_true,
        Bool.not_true, hnotGeP, decide_false, Bool.or_self]
      rw [hext]; dsimp only [bind, Bind.bind, Option.bind]; rw [ite_eq_left htypeOk]

private theorem validateNodeTable?_of_raw {isCert : Bool} {in0 cert : List UInt8}
    {localPool : Array UInt32} {localLits : Array UInt64}
    {sorts : Array SmtSort} {syms : Array (SymKind × FunSig)}
    (hsortsSz : sorts.size = rawSortBound isCert in0 cert)
    (hsymsSz : syms.size = rawSymBound isCert in0 cert)
    (hsorts : SortsMatchRaw in0 cert (probHdrAt in0).toWire.nSorts.toNat sorts)
    (hsyms : SymsMatchRaw in0 cert (probHdrAt in0).toWire.nSorts.toNat syms)
    (hpoolSz : localPool.size = (rawLocalPoolLit isCert in0 cert).2.2.1)
    (hlitsSz : localLits.size = (rawLocalPoolLit isCert in0 cert).2.2.2.2)
    (hpool : ∀ i (hi : i < localPool.size),
      localPool[i] = UInt32.ofNat (u32AtBytes (rawLocalPoolLit isCert in0 cert).1
        ((rawLocalPoolLit isCert in0 cert).2.1 / 4 + i)))
    (hlits : ∀ i (hi : i < localLits.size),
      localLits[i] = UInt64.ofBitVec (u64AtByteOff (rawLocalPoolLit isCert in0 cert).1
        (rawLocalPoolLit isCert in0 cert).2.2.2.1 i))
    (rs : List NodeRec) (acc : Array ValidNodeInfo)
    (hnodes : NodesMatchRaw in0 cert acc)
    (hside : ∀ i < rs.length,
      if isCert then (probHdrAt in0).toWire.nNodes.toNat ≤ acc.size + i
      else acc.size + i < (probHdrAt in0).toWire.nNodes.toNat)
    (hwire : ∀ i (hi : i < rs.length),
      (rawNodeRec in0 cert (acc.size + i)).toWire? = some rs[i])
    (hraw : ∀ i < rs.length, RawOneNodeOk isCert in0 cert (acc.size + i)) :
    ∃ outNodes : Array ValidNodeInfo,
      validateNodeTable? localPool localLits sorts syms rs acc = some outNodes ∧
      outNodes.size = acc.size + rs.length ∧
      NodesMatchRaw in0 cert outNodes ∧
      rs.all isNonBinderRecB = true := by
  induction rs generalizing acc with
  | nil =>
    exact ⟨acc, rfl, by simp, hnodes, rfl⟩
  | cons r rs ih =>
    have h0side := hside 0 (Nat.zero_lt_succ _)
    have h0wire := hwire 0 (Nat.zero_lt_succ _)
    have h0raw := hraw 0 (Nat.zero_lt_succ _)
    simp only [Nat.add_zero, List.getElem_cons_zero] at h0side h0wire h0raw
    rcases validateNodeRec?_of_rawOneNodeOk hsortsSz hsymsSz hsorts hsyms hnodes
      hpoolSz hlitsSz hpool hlits h0side h0wire h0raw with ⟨info, hrec, hnb, hnodes'⟩
    dsimp only [validateNodeTable?, Bind.bind, Option.bind]
    rw [hrec]; dsimp only
    have hsideT : ∀ i < rs.length,
        if isCert then (probHdrAt in0).toWire.nNodes.toNat ≤ (acc.push info).size + i
        else (acc.push info).size + i < (probHdrAt in0).toWire.nNodes.toNat := by
      intro i hi
      rw [Array.size_push]
      have ha : (acc.size + 1) + i = acc.size + (i + 1) := by omega
      rw [ha]; exact hside (i + 1) (Nat.succ_lt_succ hi)
    have hwireT : ∀ i (hi : i < rs.length),
        (rawNodeRec in0 cert ((acc.push info).size + i)).toWire? = some rs[i] := by
      intro i hi
      rw [Array.size_push]
      have ha : (acc.size + 1) + i = acc.size + (i + 1) := by omega
      rw [ha]; simpa using hwire (i + 1) (Nat.succ_lt_succ hi)
    have hrawT : ∀ i < rs.length,
        RawOneNodeOk isCert in0 cert ((acc.push info).size + i) := by
      intro i hi
      rw [Array.size_push]
      have ha : (acc.size + 1) + i = acc.size + (i + 1) := by omega
      rw [ha]; exact hraw (i + 1) (Nat.succ_lt_succ hi)
    rcases ih (acc.push info) hnodes' hsideT hwireT hrawT with
      ⟨outNodes, hout, hsz, houtMatch, hallNb⟩
    rw [Array.size_push] at hsz
    refine ⟨outNodes, hout, by simp [List.length_cons]; omega, houtMatch, ?_⟩
    simp [hnb, hallNb]

/-! ## 4. `allBoolNodeIdsB` & `StrictBinders` Helpers -/

private theorem allBoolNodeIdsB_of_rawBoolIdsOk {in0 : List UInt8}
    {pNodes : Array ValidNodeInfo} {ids : Array TermId}
    (idsWordOff : Nat)
    (hnodesSz : pNodes.size = (probHdrAt in0).toWire.nNodes.toNat)
    (hnodes : NodesMatchRaw in0 [] pNodes)
    (hids : ∀ i (hi : i < ids.size),
      ids[i] = UInt32.ofNat (u32AtBytes in0 (idsWordOff + i)))
    (hok : RawBoolIdsOk in0 idsWordOff ids.size (probHdrAt in0).toWire.nNodes.toNat) :
    allBoolNodeIdsB pNodes ids.toList = true := by
  unfold allBoolNodeIdsB
  rw [List.all_eq_true]
  intro tid hmem
  rcases List.getElem_of_mem hmem with ⟨k, hk, hget⟩
  simp only [Array.length_toList] at hk
  rw [Array.getElem_toList hk] at hget
  subst hget
  have htidNat : ids[k].toNat = u32AtBytes in0 (idsWordOff + k) := by
    rw [hids k hk, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (u32AtBytes_lt _ _)]
  rcases hok k hk with ⟨hltN, hsp0⟩
  rw [← htidNat] at hltN hsp0
  have hltP : ids[k].toNat < pNodes.size := by omega
  have hpack := (hnodes ids[k].toNat hltP).1
  have hsBool : pNodes[ids[k].toNat].sort = .bool :=
    (phase1SortPack_eq_bool_iff hpack).mp hsp0
  simp [hltP, hsBool]

private theorem strictBinders_of_all_funSym (d : DagView)
    (hp : ∀ i (hi : i < d.prob.syms.size), d.prob.syms[i].kind = .funSym)
    (hc : ∀ i (hi : i < d.cert.symsX.size), d.cert.symsX[i].kind = .funSym) :
    d.StrictBinders := by
  have hrec : ∀ r : NodeRec, strictVarRefB d r = true := by
    intro r
    unfold strictVarRefB
    split
    · cases hsr : d.symRec? r.a0.toNat with
      | none => rfl
      | some sym =>
        dsimp only
        unfold DagView.symRec? at hsr
        by_cases h1 : r.a0.toNat < d.prob.syms.size
        · simp only [h1, ↓reduceDIte, Option.some.injEq] at hsr
          rw [← hsr, hp _ h1]; rfl
        · by_cases h2 : r.a0.toNat - d.prob.syms.size < d.cert.symsX.size
          · simp only [h1, h2, ↓reduceDIte, Option.some.injEq] at hsr
            rw [← hsr, hc _ h2]; rfl
          · simp [h1, h2] at hsr
    · rfl
  unfold DagView.StrictBinders DagView.strictBindersB
  simp only [Bool.and_eq_true, List.all_eq_true]
  exact ⟨fun r _ => hrec r, fun r _ => hrec r⟩

/-! ## 5. Top-Level `PROB` & `PROB ‖ CERT` Table Soundness Bridges -/

private theorem validateProbTables?_of_rawProbValid {in0 : List UInt8} (hv : RawProbValid in0) :
    ∃ (p : Prob) (rom : List UInt8)
      (pSorts : Array SmtSort) (pSyms : Array (SymKind × FunSig))
      (pNodes : Array ValidNodeInfo),
      splitIn0 in0 = some (p, rom) ∧
      p.header = (probHdrAt in0).toWire ∧
      p.WellFramed ∧
      validateProbTables? p = some (pSorts, pSyms, pNodes) ∧
      pSorts.size = p.header.nSorts.toNat ∧
      pSyms.size = p.header.nSyms.toNat ∧
      pNodes.size = p.header.nNodes.toNat ∧
      SortsMatchRaw in0 [] p.header.nSorts.toNat pSorts ∧
      SymsMatchRaw in0 [] p.header.nSorts.toNat pSyms ∧
      NodesMatchRaw in0 [] pNodes ∧
      p.nodes.toList.all isNonBinderRecB = true ∧
      (∀ i (hi : i < p.syms.size), p.syms[i].kind = .funSym) := by
  rcases splitIn0_of_rawProbValid hv with
    ⟨p, rom, hsp, hhdr, hwf, _, hwSort, hwSym, hwNode, hwPool, hwLit, hwAss, hwLem⟩
  rcases hv with ⟨hpf, hSorts, hSyms, hNodes, hAss, hLem, hdt0⟩
  have hpb := probLayout_bounds hpf
  dsimp only at hpb
  have hwfB : p.wellFramedB = true := hwf
  have hwSizes : p.sorts.size = p.header.nSorts.toNat ∧
      p.syms.size = p.header.nSyms.toNat ∧
      p.nodes.size = p.header.nNodes.toNat ∧
      p.pool.size = p.header.nPool.toNat ∧
      p.lits.size = p.header.nLit.toNat ∧
      p.asserts.size = p.header.nAsserts.toNat ∧
      p.lemmas.size = p.header.nLemmas.toNat := by
    unfold Prob.wellFramedB at hwfB
    simp only [Bool.and_eq_true, beq_iff_eq] at hwfB
    exact ⟨hwfB.1.1.1.1.1.1.1.1.1.2, hwfB.1.1.1.1.1.1.1.1.2, hwfB.1.1.1.1.1.1.1.2,
      hwfB.1.1.1.1.1.1.2, hwfB.1.1.1.1.1.2, hwfB.1.1.1.1.2, hwfB.1.1.1.2⟩
  rcases hwSizes with ⟨hszS, hszSy, hszN, hszP, hszL, hszA, hszLm⟩
  have hnS : (probHdrAt in0).toWire.nSorts.toNat = p.header.nSorts.toNat := by rw [hhdr]
  have hnSy : (probHdrAt in0).toWire.nSyms.toNat = p.header.nSyms.toNat := by rw [hhdr]
  have hnN : (probHdrAt in0).toWire.nNodes.toNat = p.header.nNodes.toNat := by rw [hhdr]
  have hdt0 : p.header.nDt = 0 := by rw [hhdr, hdt0]
  -- 1. Sorts
  have hsortRes := resolveSortTable?_of_rawSortTableOk (bs := in0) p.sorts.toList #[] 0
    (by intro i hi; simp only [Array.length_toList, hszS, ← hnS] at hi
        simpa [hpb.1] using hSorts i hi)
    (by intro i hi; simp only [Array.length_toList] at hi
        simpa using hwSort i hi)
  rcases hsortRes with ⟨pSorts, hpSortsRes, hpSortsSz, _, hpSortsPost⟩
  simp only [Array.size_empty, Nat.zero_add, Array.length_toList, hszS] at hpSortsSz hpSortsPost
  have hpSortsMatch : SortsMatchRaw in0 [] p.header.nSorts.toNat pSorts := by
    intro sid hsid
    have hsidH : sid < p.header.nSorts.toNat := by omega
    rcases hpSortsPost sid hsidH with ⟨s, hsGet, hsPack⟩
    refine ⟨s, hsGet, ?_⟩
    unfold rawSortPack rawSortRec
    simp [hsidH, hsPack]
  -- 2. Symbols
  have hsymRes := resolveSymTable?_of_rawSymTableOk (bs := in0) (localPool := p.pool)
    (sorts := pSorts) p.header.layout.symOff (p.header.layout.poolOff / 4) hwPool
    p.syms.toList #[] 0
    (by intro i hi; simp only [Array.length_toList, hszSy, ← hnSy] at hi
        simpa [hhdr, hszP, hpSortsSz] using hSyms i hi)
    (by intro i hi; simp only [Array.length_toList] at hi
        simpa using hwSym i hi)
  rcases hsymRes with ⟨pSyms, hpSymsRes, hpSymsSz, _, hpSymsPost⟩
  simp only [Array.size_empty, Nat.zero_add, Array.length_toList, hszSy] at hpSymsSz hpSymsPost
  have hsymOffEq : p.header.layout.symOff = 64 + 16 * p.header.nSorts.toNat := by
    rw [hhdr, hpb.2.1]
  have hpSymsMatch : SymsMatchRaw in0 [] p.header.nSorts.toNat pSyms := by
    intro symId hsymId
    have hsymP : symId < p.header.nSyms.toNat := by omega
    have hsymLtH : symId < (probHdrAt in0).toWire.nSyms.toNat := by omega
    rcases hpSymsPost symId hsymP with ⟨entry, heGet, heKind, heLen, heRet, heDom⟩
    have hyrEq : rawSymRec in0 [] symId =
        symRecAt in0 (p.header.layout.symOff + 16 * symId) := by
      unfold rawSymRec; dsimp only; simp only [hsymLtH, ↓reduceIte, hsymOffEq, hnS]
      congr 1; omega
    have hsliceEq : rawSymPoolSlice in0 [] symId = (in0, p.header.layout.poolOff) := by
      unfold rawSymPoolSlice; dsimp only; simp [hsymLtH, hhdr]
    refine ⟨entry, heGet, heKind, by rw [hyrEq]; exact heLen, ?_, ?_⟩
    · rw [hyrEq]; exact sortsMatchRaw_of_getElem? hpSortsMatch heRet
    · rw [hyrEq, hsliceEq]
      intro j hj
      rcases heDom j hj with ⟨domS, hdomSorts, hdomArgs⟩
      exact ⟨domS, hdomArgs, sortsMatchRaw_of_getElem? hpSortsMatch hdomSorts⟩
  -- 3. Nodes
  have hnodeOffEq : p.header.layout.nodeOff =
      64 + 16 * (p.header.nSorts.toNat + p.header.nSyms.toNat) := by
    rw [hhdr, hpb.2.2.1]
  have hnodesRes := validateNodeTable?_of_raw (isCert := false) (in0 := in0) (cert := [])
    (localPool := p.pool) (localLits := p.lits) (sorts := pSorts) (syms := pSyms)
    (by simp [rawSortBound, hpSortsSz, hhdr])
    (by simp [rawSymBound, hpSymsSz, hhdr])
    (by rwa [← hhdr])
    (by rwa [← hhdr])
    (by simp [rawLocalPoolLit, hszP, hhdr])
    (by simp [rawLocalPoolLit, hszL, hhdr])
    (by intro i hi; simpa [rawLocalPoolLit, hhdr] using hwPool i hi)
    (by intro i hi; simpa [rawLocalPoolLit, hhdr] using hwLit i hi)
    p.nodes.toList #[]
    (fun _ hc => absurd hc (Nat.not_lt_zero _))
    (by intro i hi; simp only [Array.length_toList, hszN, ← hnN] at hi; simpa using hi)
    (by intro i hi
        simp only [Array.size_empty, Nat.zero_add, Array.getElem_toList]
        simp only [Array.length_toList] at hi
        have hiH : i < (probHdrAt in0).toWire.nNodes.toNat := by omega
        have hnr : rawNodeRec in0 [] i = nodeRecAt in0 (p.header.layout.nodeOff + 16 * i) := by
          unfold rawNodeRec; simp only [hiH, ↓reduceIte, hnodeOffEq, hnS, hnSy]
          congr 1; omega
        rw [hnr]; exact hwNode i hi)
    (by intro i hi; simp only [Array.length_toList, hszN, ← hnN] at hi
        simpa using hNodes i hi)
  rcases hnodesRes with ⟨pNodes, hpNodesRes, hpNodesSz, hpNodesMatch, hpNb⟩
  simp only [Array.size_empty, Nat.zero_add, Array.length_toList, hszN] at hpNodesSz
  -- 4. Bool asserts & lemmas
  have hassOk := allBoolNodeIdsB_of_rawBoolIdsOk (p.header.layout.assertOff / 4)
    (by omega) hpNodesMatch hwAss (by rwa [hszA, hhdr])
  have hlemOk := allBoolNodeIdsB_of_rawBoolIdsOk (p.header.layout.lemmaOff / 4)
    (by omega) hpNodesMatch hwLem (by rwa [hszLm, hhdr])
  -- 5. All `PROB.SYM` entries have `.funSym`
  have hpFun : ∀ i (hi : i < p.syms.size), p.syms[i].kind = .funSym := by
    intro i hi
    have hiH : i < (probHdrAt in0).toWire.nSyms.toNat := by omega
    have hw1 := hwSym i hi
    have hw2 := CpcSymRec.toWire?_of_rawOneSymOk (hSyms i hiH)
    rw [← hhdr] at hw2
    rw [hw1] at hw2
    have hr := Option.some.inj hw2
    rw [hr]
  refine ⟨p, rom, pSorts, pSyms, pNodes, hsp, hhdr, hwf, ?_, hpSortsSz, hpSymsSz, hpNodesSz,
    hpSortsMatch, hpSymsMatch, hpNodesMatch, hpNb, hpFun⟩
  unfold validateProbTables?
  simp [hwfB, hdt0, hpSortsRes, hpSymsRes, hpNodesRes, hassOk, hlemOk]

/-- Soundness bridge for `cpc_validate_prob`: `RawProbValid in0` implies `splitIn0` succeeds
with `p.Wf`, `(DagView.ofProb p).Wf`, `(DagView.ofProb p).FullWf`, and
`(DagView.ofProb p).QuantifierFree`. -/
public theorem probValid_bridge {in0 : List UInt8} (hv : RawProbValid in0) :
    ∃ (p : Prob) (rom : List UInt8),
      splitIn0 in0 = some (p, rom) ∧
      p.Wf ∧
      (DagView.ofProb p).Wf ∧
      (DagView.ofProb p).FullWf ∧
      (DagView.ofProb p).QuantifierFree := by
  rcases validateProbTables?_of_rawProbValid hv with
    ⟨p, rom, _, _, _, hsp, _, _, hvp, _, _, _, _, _, _, hpNb, hpFun⟩
  have hpwf : p.Wf := by
    unfold Prob.Wf Prob.checkWf
    simp [hvp]
  have hdwf : (DagView.ofProb p).Wf := (DagView.ofProb_wf_iff p).mpr hpwf
  have hsb : (DagView.ofProb p).StrictBinders :=
    strictBinders_of_all_funSym (DagView.ofProb p) hpFun
      (fun _ hi => absurd hi (Nat.not_lt_zero _))
  have hqf : (DagView.ofProb p).QuantifierFree := by
    unfold DagView.QuantifierFree DagView.isQuantifierFreeB DagView.ofProb emptyCert
    simp [hpNb]
  exact ⟨p, rom, hsp, hpwf, hdwf, ⟨hdwf, hsb⟩, hqf⟩

/-- Lift `PROB` table invariants across arbitrary `cert` via `PROB` closure (`NodeLit`). -/
private theorem lift_prob_tables_to_cert {in0 : List UInt8} (cert : List UInt8)
    {p : Prob} {pSorts : Array SmtSort} {pSyms : Array (SymKind × FunSig)}
    {pNodes : Array ValidNodeInfo}
    (hhdr : p.header = (probHdrAt in0).toWire)
    (hpf : RawProbValid in0)
    (hpSortsSz : pSorts.size = p.header.nSorts.toNat)
    (hpSymsSz : pSyms.size = p.header.nSyms.toNat)
    (hpNodesSz : pNodes.size = p.header.nNodes.toNat)
    (hpSorts : SortsMatchRaw in0 [] p.header.nSorts.toNat pSorts)
    (hpSyms : SymsMatchRaw in0 [] p.header.nSorts.toNat pSyms)
    (hpNodes : NodesMatchRaw in0 [] pNodes) :
    SortsMatchRaw in0 cert p.header.nSorts.toNat pSorts ∧
    SymsMatchRaw in0 cert p.header.nSorts.toNat pSyms ∧
    NodesMatchRaw in0 cert pNodes := by
  have hnS : (probHdrAt in0).toWire.nSorts.toNat = p.header.nSorts.toNat := by rw [hhdr]
  have hnSy : (probHdrAt in0).toWire.nSyms.toNat = p.header.nSyms.toNat := by rw [hhdr]
  have hnN : (probHdrAt in0).toWire.nNodes.toNat = p.header.nNodes.toNat := by rw [hhdr]
  refine ⟨?_, ?_, ?_⟩
  · intro sid hsid
    have hsidH : sid < (probHdrAt in0).toWire.nSorts.toNat := by omega
    rcases hpSorts sid hsid with ⟨s, hsGet, hsPack⟩
    refine ⟨s, hsGet, ?_⟩
    rw [hhdr, rawSortPack_cert_irrel hsidH, ← hhdr]
    exact hsPack
  · intro symId hsymId
    have hsymH : symId < (probHdrAt in0).toWire.nSyms.toNat := by omega
    rcases hpSyms symId hsymId with ⟨entry, heGet, hkind, hlen, hret, hdom⟩
    have hyrEq : rawSymRec in0 cert symId = rawSymRec in0 [] symId := by
      unfold rawSymRec; simp [hsymH]
    have hslEq : rawSymPoolSlice in0 cert symId = rawSymPoolSlice in0 [] symId := by
      unfold rawSymPoolSlice; simp [hsymH]
    have hpb := probLayout_bounds hpf.1
    have hsymOffEq : (probHdrAt in0).toWire.layout.symOff =
        64 + 16 * (probHdrAt in0).toWire.nSorts.toNat := hpb.2.1
    have hyrSym : rawSymRec in0 [] symId =
        symRecAt in0 ((probHdrAt in0).toWire.layout.symOff + 16 * symId) := by
      unfold rawSymRec; simp only [hsymH, ↓reduceIte, hsymOffEq]; congr 1; omega
    have hsymRaw := hpf.2.2.1 symId hsymH
    rw [← hyrSym] at hsymRaw
    have hretLt : (rawSymRec in0 [] symId).ret_sort.toNat <
        (probHdrAt in0).toWire.nSorts.toNat := hsymRaw.2.2.1
    refine ⟨entry, heGet, hkind, by rw [hyrEq]; exact hlen, ?_, ?_⟩
    · rw [hyrEq, hhdr, rawSortPack_cert_irrel hretLt, ← hhdr]; exact hret
    · rw [hyrEq, hslEq]
      intro j hj
      rcases hdom j hj with ⟨domS, hdomGet, hdomPack⟩
      have hslP : rawSymPoolSlice in0 [] symId =
          (in0, (probHdrAt in0).toWire.layout.poolOff) := by
        unfold rawSymPoolSlice; simp [hsymH]
      have hdomLt : u32AtBytes (rawSymPoolSlice in0 [] symId).1
          ((rawSymPoolSlice in0 [] symId).2 / 4 +
            (rawSymRec in0 [] symId).arg_pool_off.toNat + j) <
          (probHdrAt in0).toWire.nSorts.toNat := by
        rw [hslP]; exact hsymRaw.2.2.2.2 j hj
      refine ⟨domS, hdomGet, ?_⟩
      rw [hhdr, rawSortPack_cert_irrel hdomLt, ← hhdr]; exact hdomPack
  · intro c hc
    have hcH : c < (probHdrAt in0).toWire.nNodes.toNat := by omega
    have hsidLt : (rawNodeRec in0 [] c).sort_id.toNat <
        (probHdrAt in0).toWire.nSorts.toNat := by
      have h1 := (hpf.2.2.2.1 c hcH).1
      simpa only [rawSortBound, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] using h1
    rcases hpNodes c hc with ⟨hsp, hvar, hns, hnv⟩
    rw [← rawNodeSpack_cert_irrel (cert := cert) hcH hsidLt] at hsp
    rw [← rawNodeNatLitCode_cert_irrel (cert := cert) hcH] at hns hnv
    exact ⟨hsp, hvar, hns, hnv⟩

/-- Soundness bridge for `cpc_validate_cert_core`: `RawCertTablesValid in0 cert` implies
`splitIn0`, `decodeCert`, `p.Wf`, `DagView.validateTables?`, `StrictBinders`, `QuantifierFree`,
and per-node `phase1SortPack` alignment with `rawNodeSpack`. -/
public theorem certTablesValid_bridge {in0 cert : List UInt8}
    (hv : RawCertTablesValid in0 cert) :
    ∃ (p : Prob) (rom : List UInt8) (c : Cert)
      (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
      (allNodes : Array ValidNodeInfo),
      splitIn0 in0 = some (p, rom) ∧
      decodeCert cert = some c ∧
      p.Wf ∧
      ({ prob := p, cert := c } : DagView).validateTables? =
        some (allSorts, allSyms, allNodes) ∧
      ({ prob := p, cert := c } : DagView).StrictBinders ∧
      ({ prob := p, cert := c } : DagView).QuantifierFree ∧
      allNodes.size = p.header.nNodes.toNat + c.header.nNodesX.toNat ∧
      (∀ (nid : Nat) (hn : nid < allNodes.size),
        phase1SortPack allNodes[nid].sort = some (rawNodeSpack in0 cert nid)) := by
  rcases hv with ⟨hpv, hcf, htotSBnd, htotSyBnd, htotNBnd, hSortsX, hSymsX, hNodesX⟩
  rcases validateProbTables?_of_rawProbValid hpv with
    ⟨p, rom, pSorts, pSyms, pNodes, hsp, hpHdr, hpWf, hvp,
      hpSortsSz, hpSymsSz, hpNodesSz, hpSortsM, hpSymsM, hpNodesM, hpNb, hpFun⟩
  rcases decodeCert_of_rawCertTablesValid
      ⟨hpv, hcf, htotSBnd, htotSyBnd, htotNBnd, hSortsX, hSymsX, hNodesX⟩ with
    ⟨c, hdc, hcHdr, hcWf, hwSortX, hwSymX, hwNodeX, hwPoolX, hwLitX⟩
  have hcb := certLayout_bounds hcf
  dsimp only at hcb
  have hcWfB : c.wellFramedB = true := hcWf
  have hcSizes : c.sortsX.size = c.header.nSortsX.toNat ∧
      c.symsX.size = c.header.nSymsX.toNat ∧
      c.nodesX.size = c.header.nNodesX.toNat ∧
      c.poolX.size = c.header.nPoolX.toNat ∧
      c.litsX.size = c.header.nLitX.toNat := by
    unfold Cert.wellFramedB at hcWfB
    simp only [Bool.and_eq_true, beq_iff_eq] at hcWfB
    exact ⟨hcWfB.1.1.1.1.1.1.1.1.1.2, hcWfB.1.1.1.1.1.1.1.1.2, hcWfB.1.1.1.1.1.1.1.2,
      hcWfB.1.1.1.1.1.1.2, hcWfB.1.1.1.1.1.2⟩
  rcases hcSizes with ⟨hcszS, hcszSy, hcszN, hcszP, hcszL⟩
  have hnPS : (probHdrAt in0).toWire.nSorts.toNat = p.header.nSorts.toNat := by rw [hpHdr]
  have hnPSy : (probHdrAt in0).toWire.nSyms.toNat = p.header.nSyms.toNat := by rw [hpHdr]
  have hnPN : (probHdrAt in0).toWire.nNodes.toNat = p.header.nNodes.toNat := by rw [hpHdr]
  have hnCS : (certHdrAt cert).toWire.nSortsX.toNat = c.header.nSortsX.toNat := by rw [hcHdr]
  have hnCSy : (certHdrAt cert).toWire.nSymsX.toNat = c.header.nSymsX.toNat := by rw [hcHdr]
  have hnCN : (certHdrAt cert).toWire.nNodesX.toNat = c.header.nNodesX.toNat := by rw [hcHdr]
  rcases lift_prob_tables_to_cert cert hpHdr hpv hpSortsSz hpSymsSz hpNodesSz
    hpSortsM hpSymsM hpNodesM with ⟨hpSortsC, hpSymsC, hpNodesC⟩
  -- 1. Combined `allSorts`
  have hsortXRes := resolveSortTable?_of_rawSortTableOk (bs := cert) c.sortsX.toList pSorts 0
    (by intro i hi; simp only [Array.length_toList, hcszS, ← hnCS] at hi
        simpa [hcb.1, hpSortsSz, hpHdr] using hSortsX i hi)
    (by intro i hi; simp only [Array.length_toList] at hi
        simpa using hwSortX i hi)
  rcases hsortXRes with ⟨allSorts, hallSortsRes, hallSortsSz, hallSortsPre, hallSortsPost⟩
  simp only [Nat.zero_add, Array.length_toList, hcszS, hpSortsSz] at hallSortsSz hallSortsPost
  have hallSortsM : SortsMatchRaw in0 cert p.header.nSorts.toNat allSorts := by
    intro sid hsid
    by_cases hlt : sid < p.header.nSorts.toNat
    · have hltP : sid < pSorts.size := by omega
      rcases hpSortsC sid hltP with ⟨s, hsGetP, hsPack⟩
      exact ⟨s, (hallSortsPre sid hltP).trans hsGetP, hsPack⟩
    · have hk : sid - p.header.nSorts.toNat < c.header.nSortsX.toNat := by omega
      rcases hallSortsPost (sid - p.header.nSorts.toNat) hk with ⟨s, hsGet, hsPack⟩
      have hidx : p.header.nSorts.toNat + (sid - p.header.nSorts.toNat) = sid := by omega
      rw [hidx] at hsGet
      refine ⟨s, hsGet, ?_⟩
      unfold rawSortPack rawSortRec
      simp [hlt, hsPack]
  -- 2. Combined `allSyms`
  have hsymXRes := resolveSymTable?_of_rawSymTableOk (bs := cert) (localPool := c.poolX)
    (sorts := allSorts) c.header.layout.symXOff (c.header.layout.poolXOff / 4) hwPoolX
    c.symsX.toList pSyms 0
    (by intro i hi; simp only [Array.length_toList, hcszSy, ← hnCSy] at hi
        simpa [hcHdr, hpHdr, hcszP, hallSortsSz, hpSymsSz] using hSymsX i hi)
    (by intro i hi; simp only [Array.length_toList] at hi
        simpa using hwSymX i hi)
  rcases hsymXRes with ⟨allSyms, hallSymsRes, hallSymsSz, hallSymsPre, hallSymsPost⟩
  simp only [Nat.zero_add, Array.length_toList, hcszSy, hpSymsSz] at hallSymsSz hallSymsPost
  have hsymXOffEq : c.header.layout.symXOff = 64 + 16 * c.header.nSortsX.toNat := by
    rw [hcHdr, hcb.2.1]
  have hallSymsM : SymsMatchRaw in0 cert p.header.nSorts.toNat allSyms := by
    intro symId hsymId
    by_cases hlt : symId < p.header.nSyms.toNat
    · have hltP : symId < pSyms.size := by omega
      rcases hpSymsC symId hltP with ⟨entry, heGetP, hkind, hlen, hret, hdom⟩
      exact ⟨entry, (hallSymsPre symId hltP).trans heGetP, hkind, hlen, hret, hdom⟩
    · have hnotLtH : ¬ symId < (probHdrAt in0).toWire.nSyms.toNat := by omega
      have hk : symId - p.header.nSyms.toNat < c.header.nSymsX.toNat := by omega
      rcases hallSymsPost (symId - p.header.nSyms.toNat) hk with
        ⟨entry, heGet, heKind, heLen, heRet, heDom⟩
      have hidx : p.header.nSyms.toNat + (symId - p.header.nSyms.toNat) = symId := by omega
      rw [hidx] at heGet
      have hyrEq : rawSymRec in0 cert symId =
          symRecAt cert (c.header.layout.symXOff + 16 * (symId - p.header.nSyms.toNat)) := by
        unfold rawSymRec; dsimp only
        simp only [hnotLtH, ↓reduceIte]
        rw [hsymXOffEq, hnCS, hnPSy]
        congr 1; omega
      have hslEq : rawSymPoolSlice in0 cert symId = (cert, c.header.layout.poolXOff) := by
        unfold rawSymPoolSlice; dsimp only; simp [hnotLtH, hcHdr]
      refine ⟨entry, heGet, heKind, by rw [hyrEq]; exact heLen, ?_, ?_⟩
      · rw [hyrEq]; exact sortsMatchRaw_of_getElem? hallSortsM heRet
      · rw [hyrEq, hslEq]
        intro j hj
        rcases heDom j hj with ⟨domS, hdomSorts, hdomArgs⟩
        exact ⟨domS, hdomArgs, sortsMatchRaw_of_getElem? hallSortsM hdomSorts⟩
  -- 3. Combined `allNodes`
  have hnodeXOffEq : c.header.layout.nodeXOff =
      64 + 16 * (c.header.nSortsX.toNat + c.header.nSymsX.toNat) := by
    rw [hcHdr, hcb.2.2.1]
  have hnodesXRes := validateNodeTable?_of_raw (isCert := true) (in0 := in0) (cert := cert)
    (localPool := c.poolX) (localLits := c.litsX) (sorts := allSorts) (syms := allSyms)
    (by simp [rawSortBound, hallSortsSz, hpHdr, hcHdr])
    (by simp [rawSymBound, hallSymsSz, hpHdr, hcHdr])
    (by rwa [← hpHdr])
    (by rwa [← hpHdr])
    (by simp [rawLocalPoolLit, hcszP, hcHdr])
    (by simp [rawLocalPoolLit, hcszL, hcHdr])
    (by intro i hi; simpa [rawLocalPoolLit, hcHdr] using hwPoolX i hi)
    (by intro i hi; simpa [rawLocalPoolLit, hcHdr] using hwLitX i hi)
    c.nodesX.toList pNodes hpNodesC
    (by intro i _; simp only [↓reduceIte, hpNodesSz, hnPN]; omega)
    (by intro i hi
        simp only [Array.getElem_toList]
        simp only [Array.length_toList] at hi
        have hnotLt : ¬ pNodes.size + i < (probHdrAt in0).toWire.nNodes.toNat := by omega
        have hnr : rawNodeRec in0 cert (pNodes.size + i) =
            nodeRecAt cert (c.header.layout.nodeXOff + 16 * i) := by
          unfold rawNodeRec; dsimp only
          simp only [hnotLt, ↓reduceIte]
          rw [hnodeXOffEq, hnCS, hnCSy, hpNodesSz, hnPN]
          congr 1; omega
        rw [hnr]; exact hwNodeX i hi)
    (by intro i hi; simp only [Array.length_toList, hcszN, ← hnCN] at hi
        simpa [RawNodePrefixOk, hpNodesSz, hpHdr] using hNodesX i hi)
  rcases hnodesXRes with ⟨allNodes, hallNodesRes, hallNodesSz, hallNodesM, hcNb⟩
  simp only [Array.length_toList, hcszN, hpNodesSz] at hallNodesSz
  have hcFun : ∀ i (hi : i < c.symsX.size), c.symsX[i].kind = .funSym := by
    intro i hi
    have hiH : i < (certHdrAt cert).toWire.nSymsX.toNat := by omega
    have hw1 := hwSymX i hi
    have hw2 := CpcSymRec.toWire?_of_rawOneSymOk (hSymsX i hiH)
    rw [← hcHdr] at hw2
    rw [hw1] at hw2
    have hr := Option.some.inj hw2
    rw [hr]
  have hpWfProp : p.Wf := by
    unfold Prob.Wf Prob.checkWf
    simp [hvp]
  have hvt : ({ prob := p, cert := c } : DagView).validateTables? =
      some (allSorts, allSyms, allNodes) := by
    unfold DagView.validateTables?
    simp [hcWfB, hvp, hallSortsRes, hallSymsRes, hallNodesRes]
  have hsb : ({ prob := p, cert := c } : DagView).StrictBinders :=
    strictBinders_of_all_funSym { prob := p, cert := c } hpFun hcFun
  have hqf : ({ prob := p, cert := c } : DagView).QuantifierFree := by
    unfold DagView.QuantifierFree DagView.isQuantifierFreeB
    simp [hpNb, hcNb]
  exact ⟨p, rom, c, allSorts, allSyms, allNodes, hsp, hdc, hpWfProp, hvt, hsb, hqf,
    hallNodesSz, fun nid hn => (hallNodesM nid hn).1⟩

/-- Under `RawCertTablesValid`, `allNodes` has exact size `nNodes + nNodesX` and
`rawNodeSpack in0 cert nid = 0#64 ↔ allNodes[nid].sort = .bool`. -/
public theorem validateTables_spack_bool_iff {in0 cert : List UInt8}
    {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo}
    (hv : RawCertTablesValid in0 cert)
    (hsp : splitIn0 in0 = some (p, rom))
    (hdc : decodeCert cert = some c)
    (hvt : ({ prob := p, cert := c } : DagView).validateTables? =
      some (allSorts, allSyms, allNodes)) :
    allNodes.size = p.header.nNodes.toNat + c.header.nNodesX.toNat ∧
    ∀ (nid : Nat) (hn : nid < allNodes.size),
      (rawNodeSpack in0 cert nid = 0#64 ↔ allNodes[nid].sort = .bool) := by
  rcases certTablesValid_bridge hv with
    ⟨p', rom', c', s', sy', n', hsp', hdc', _, hvt', _, _, hsz', hpack'⟩
  rw [hsp] at hsp'; cases Option.some.inj hsp'
  rw [hdc] at hdc'; cases Option.some.inj hdc'
  rw [hvt] at hvt'; cases Option.some.inj hvt'
  exact ⟨hsz', fun nid hn => phase1SortPack_eq_bool_iff (hpack' nid hn)⟩

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate
