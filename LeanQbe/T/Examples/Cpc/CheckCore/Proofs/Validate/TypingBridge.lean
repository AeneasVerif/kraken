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

/-! ## 1. List, Limb, Arithmetic, and Record Helpers -/

private theorem add_one_add_tb (a i : Nat) : a + 1 + i = a + (i + 1) := by
  rw [Nat.add_assoc, Nat.add_comm 1 i]

private theorem add_mul16_add (a b : Nat) : 64 + 16 * a + 16 * b = 64 + 16 * (a + b) := by
  rw [Nat.add_assoc, ← Nat.mul_add]

private theorem opt_bind_eq {α β : Type} {x : Option α} {f : α → Option β} {a : α} {y : Option β}
    (hx : x = some a) (hf : f a = y) : (x >>= f) = y := by
  change Option.bind x f = y; rw [hx]; exact hf

private theorem ite_false_eq {α : Type} {a : Bool} {x y z : α}
    (ha : a = false) (hb : y = z) : (if a = true then x else y) = z := by
  rw [ha]; exact hb

private theorem ite_false_ite_true {α : Type} {a b : Bool} {x y z : α}
    (ha : a = false) (hb : b = true) :
    (if a = true then x else if b = true then y else z) = y := by
  rw [ha, hb]; rfl

private theorem getLast?_append_singleton {α : Type} (xs : List α) (x : α) :
    (xs ++ [x]).getLast? = some x := by
  induction xs with
  | nil => rfl
  | cons _ rest ih => cases rest with | nil => rfl | cons _ _ => exact ih

private theorem map_range_getLast? {α : Type} (f : Nat → α) {n : Nat} (hn : 1 ≤ n) :
    ((List.range n).map f).getLast? = some (f (n - 1)) := by
  cases n with
  | zero => cases hn
  | succ m =>
    rw [Nat.add_sub_cancel, List.range_succ, List.map_append, List.map_cons, List.map_nil]
    exact getLast?_append_singleton _ _

public theorem nr_op_toUInt16_eq (nr : CpcNodeRec) :
    (UInt32.ofBitVec nr.op_ar).toUInt16 = UInt16.ofNat (nr.op_ar &&& 0xFFFF#32).toNat := by
  apply UInt16.toNat_inj.mp
  have h1 : (nr.op_ar &&& 0xFFFF#32).toNat = nr.op_ar.toNat % 65536 := by
    rw [BitVec.toNat_and, show (0xFFFF#32 : BitVec 32).toNat = 2 ^ 16 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  rw [UInt32.toNat_toUInt16, UInt16.toNat_ofNat', h1]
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
  rw [Bool.and_eq_true, Bool.and_eq_true, bne_iff_ne, bne_iff_ne, bne_iff_ne, ← hcode]
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;> intro heq <;> {
    have h1 := congrArg NodeOp.ofUInt16? heq
    rw [NodeOp.ofUInt16?_toUInt16, NodeOp.ofUInt16?_toUInt16] at h1
    cases h1; cases hnb
  }

private theorem symAppArgsMatchB_of_getElem {acc : Array ValidNodeInfo}
    (cids : List Nat) (dom : List SmtSort) (hlen : cids.length = dom.length)
    (hmatch : ∀ j < cids.length,
      ∃ c s, cids[j]? = some c ∧ dom[j]? = some s ∧
        ∃ hc : c < acc.size, acc[c].sort = s) :
    symAppArgsMatchB acc cids dom = true := by
  induction cids generalizing dom with
  | nil => cases dom with | nil => rfl | cons _ _ => cases hlen
  | cons c cs ih =>
    cases dom with
    | nil => cases hlen
    | cons s ss =>
      rcases hmatch 0 (Nat.zero_lt_succ _) with ⟨c', s', hc0, hs0, hcLt, hsEq⟩
      obtain rfl := Option.some.inj hc0; obtain rfl := Option.some.inj hs0
      dsimp only [symAppArgsMatchB]
      rw [dite_eq_left hcLt, hsEq, beq_self_eq_true, Bool.true_and]
      exact ih ss (Nat.succ.inj hlen) fun j hj => hmatch (j + 1) (Nat.succ_lt_succ hj)

private theorem rawOpChildren_inline {poolBs : List UInt8} {poolWordOff : Nat} {nr : CpcNodeRec} :
    ((nr.op_ar >>> 16) = 0#32 → rawOpChildren poolBs poolWordOff nr = []) ∧
    ((nr.op_ar >>> 16) = 1#32 → rawOpChildren poolBs poolWordOff nr = [nr.a0.toNat]) ∧
    ((nr.op_ar >>> 16) = 2#32 →
      rawOpChildren poolBs poolWordOff nr = [nr.a0.toNat, nr.a1.toNat]) ∧
    ((nr.op_ar >>> 16) = 3#32 →
      rawOpChildren poolBs poolWordOff nr =
        (List.range nr.a1.toNat).map fun j =>
          u32AtBytes poolBs (poolWordOff + nr.a0.toNat + j)) := by
  refine ⟨fun h => by unfold rawOpChildren; rw [h]; rfl,
    fun h => by unfold rawOpChildren rawOpChildAt; rw [h]; rfl,
    fun h => by unfold rawOpChildren rawOpChildAt; rw [h]; rfl, fun h => ?_⟩
  unfold rawOpChildren rawOpChildAt; rw [h]; dsimp only; rw [ite_eq_left rfl]
  apply List.map_congr_left; intro j _
  rw [ite_eq_right (by decide), ite_eq_right (by decide),
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u32AtBytes_lt _ _)]

private theorem rawNodeNatLitCode_eq_bad {in0 cert : List UInt8} {idx : Nat} {nr : CpcNodeRec}
    (hnr : rawNodeRec in0 cert idx = nr)
    (hbad : (nr.op_ar >>> 16) ≠ 4#32 ∨ (nr.op_ar &&& 0xFFFF#32) ≠ 0x0004#32) :
    rawNodeNatLitCode in0 cert idx = 0xFFFFFFFFFFFFFFFF#64 := by
  unfold rawNodeNatLitCode; dsimp only; rw [hnr]
  have ht : ((nr.op_ar >>> 16 != 4#32) || (nr.op_ar &&& 0xFFFF#32 != 0x0004#32)) = true :=
    (Bool.or_eq_true _ _).mpr (hbad.imp bne_iff_ne.mpr bne_iff_ne.mpr)
  rw [ite_eq_left ht]

private theorem topLimb_nz_of_ne {litBs : List UInt8} {litOff a0 a1 : Nat} (ha1Pos : 1 ≤ a1)
    (htop : u64AtByteOff litBs litOff (a0 + a1 - 1) ≠ 0#64) :
    nonZeroTopLimbB ((List.range a1).map fun j =>
      UInt64.ofBitVec (u64AtByteOff litBs litOff (a0 + j))) = true := by
  rw [nonZeroTopLimbB_eq_getLast, map_range_getLast? _ ha1Pos]; dsimp only; rw [bne_iff_ne]
  intro hzero; apply htop
  rw [Nat.add_sub_assoc ha1Pos]; exact congrArg UInt64.toBitVec hzero

private theorem rawLocalPoolLit_litMatch {isCert : Bool} {in0 cert poolBs : List UInt8}
    {poolOff nPool litOff nLit idx a0 : Nat}
    (hrl : rawLocalPoolLit isCert in0 cert = (poolBs, poolOff, nPool, litOff, nLit))
    (hselfSide : if isCert then (probHdrAt in0).toWire.nNodes.toNat ≤ idx
                 else idx < (probHdrAt in0).toWire.nNodes.toNat) :
    if idx < (probHdrAt in0).toWire.nNodes.toNat then
      u64AtByteOff in0 (probHdrAt in0).toWire.layout.litOff a0 = u64AtByteOff poolBs litOff a0
    else
      u64AtByteOff cert (certHdrAt cert).toWire.layout.litXOff a0 =
        u64AtByteOff poolBs litOff a0 := by
  cases isCert <;> unfold rawLocalPoolLit at hrl
  · rw [ite_eq_right Bool.false_ne_true] at hselfSide hrl
    rw [ite_eq_left hselfSide]; exact congrArg (fun x => u64AtByteOff x.1 x.2.2.2.1 a0) hrl
  · rw [ite_eq_left rfl] at hselfSide hrl
    rw [ite_eq_right (Nat.not_lt.mpr hselfSide)]
    exact congrArg (fun x => u64AtByteOff x.1 x.2.2.2.1 a0) hrl

private theorem rawNodeNatLitCode_intPos_eq {in0 cert litBs : List UInt8} {litOff idx : Nat}
    {nr : CpcNodeRec} (hnrSelf : rawNodeRec in0 cert idx = nr)
    (har4 : (nr.op_ar >>> 16) = 4#32) (hop4 : (nr.op_ar &&& 0xFFFF#32) = 0x0004#32)
    (hlitMatch :
      if idx < (probHdrAt in0).toWire.nNodes.toNat then
        u64AtByteOff in0 (probHdrAt in0).toWire.layout.litOff nr.a0.toNat =
          u64AtByteOff litBs litOff nr.a0.toNat
      else
        u64AtByteOff cert (certHdrAt cert).toWire.layout.litXOff nr.a0.toNat =
          u64AtByteOff litBs litOff nr.a0.toNat)
    (hsmall : (rawNodeNatLitCode in0 cert idx).toNat < 0xFFFFFFFFFFFFFFFE) :
    limbsToNat ((List.range nr.a1.toNat).map fun j =>
      UInt64.ofBitVec (u64AtByteOff litBs litOff (nr.a0.toNat + j))) =
      (rawNodeNatLitCode in0 cert idx).toNat := by
  unfold rawNodeNatLitCode at hsmall ⊢; dsimp only at hsmall ⊢
  rw [hnrSelf, har4, hop4, bne_self_eq_false, Bool.false_or,
    ite_eq_right Bool.false_ne_true] at hsmall ⊢
  by_cases ha1Zero : nr.a1 = 0#32
  · rw [ite_eq_left ha1Zero] at hsmall ⊢
    rw [show nr.a1.toNat = 0 by rw [ha1Zero]; rfl]; rfl
  · rw [ite_eq_right ha1Zero] at hsmall ⊢
    by_cases ha1Gt1 : 1 < nr.a1.toNat
    · rw [ite_eq_left ha1Gt1] at hsmall; exact absurd hsmall (by decide)
    · rw [ite_eq_right ha1Gt1] at hsmall ⊢
      have ha1One : nr.a1.toNat = 1 := Nat.le_antisymm (Nat.le_of_not_lt ha1Gt1)
        (Nat.pos_of_ne_zero fun h => ha1Zero (BitVec.eq_of_toNat_eq h))
      have hvalEq :
          (if idx < (probHdrAt in0).toWire.nNodes.toNat then
            u64AtByteOff in0 (probHdrAt in0).toWire.layout.litOff nr.a0.toNat
          else
            u64AtByteOff cert (certHdrAt cert).toWire.layout.litXOff nr.a0.toNat) =
          u64AtByteOff litBs litOff nr.a0.toNat := by
        by_cases hcond : idx < (probHdrAt in0).toWire.nNodes.toNat
        · rw [ite_eq_left hcond] at hlitMatch ⊢; exact hlitMatch
        · rw [ite_eq_right hcond] at hlitMatch ⊢; exact hlitMatch
      rw [hvalEq] at hsmall ⊢
      by_cases hbig : 0xFFFFFFFFFFFFFFFE ≤ (u64AtByteOff litBs litOff nr.a0.toNat).toNat
      · rw [ite_eq_left hbig] at hsmall; exact absurd hsmall (by decide)
      · rw [ite_eq_right hbig] at hsmall ⊢
        rw [ha1One]; dsimp only [List.range, List.range.loop, List.map, limbsToNat]
        rw [Nat.zero_mul, Nat.add_zero]; rfl

/-! ## 2. Combined `SortsMatchRaw`, `SymsMatchRaw`, and `NodesMatchRaw` Invariants -/

private def SortsMatchRaw (in0 cert : List UInt8) (nProbSorts : Nat)
    (sorts : Array SmtSort) : Prop :=
  ∀ sid < sorts.size,
    ∃ s, sorts[sid]? = some s ∧ phase1SortPack s = some (rawSortPack in0 cert nProbSorts sid)

private theorem sortsMatchRaw_getElem {in0 cert : List UInt8} {nProbSorts : Nat}
    {sorts : Array SmtSort} (hm : SortsMatchRaw in0 cert nProbSorts sorts)
    (sid : Nat) (h : sid < sorts.size) :
    phase1SortPack sorts[sid] = some (rawSortPack in0 cert nProbSorts sid) := by
  rcases hm sid h with ⟨s, hsGet, hsPack⟩
  rw [Array.getElem?_eq_getElem h] at hsGet
  exact Option.some.inj hsGet ▸ hsPack

private theorem sortsMatchRaw_of_getElem? {in0 cert : List UInt8} {nProbSorts : Nat}
    {sorts : Array SmtSort} (hm : SortsMatchRaw in0 cert nProbSorts sorts)
    {sid : Nat} {s : SmtSort} (hget : sorts[sid]? = some s) :
    phase1SortPack s = some (rawSortPack in0 cert nProbSorts sid) := by
  by_cases hlt : sid < sorts.size
  · rw [Array.getElem?_eq_getElem hlt] at hget
    exact Option.some.inj hget ▸ sortsMatchRaw_getElem hm sid hlt
  · rw [Array.getElem?_eq_none (Nat.le_of_not_lt hlt)] at hget; cases hget

private def SymEntryOk (in0 cert : List UInt8) (nProbSorts symId : Nat)
    (syms : Array (SymKind × FunSig)) : Prop :=
  ∃ entry, syms[symId]? = some entry ∧ entry.1 = .funSym ∧
    entry.2.args.length = ((rawSymRec in0 cert symId).kind_arity >>> 8).toNat ∧
    phase1SortPack entry.2.ret =
      some (rawSortPack in0 cert nProbSorts (rawSymRec in0 cert symId).ret_sort.toNat) ∧
    (∀ j < ((rawSymRec in0 cert symId).kind_arity >>> 8).toNat,
      let domSid := u32AtBytes (rawSymPoolSlice in0 cert symId).1
        ((rawSymPoolSlice in0 cert symId).2 / 4 +
          (rawSymRec in0 cert symId).arg_pool_off.toNat + j)
      ∃ domS, entry.2.args[j]? = some domS ∧
        phase1SortPack domS = some (rawSortPack in0 cert nProbSorts domSid))

private def SymsMatchRaw (in0 cert : List UInt8) (nProbSorts : Nat)
    (syms : Array (SymKind × FunSig)) : Prop :=
  ∀ symId < syms.size, SymEntryOk in0 cert nProbSorts symId syms

private theorem symEntry_matchRaw {in0 cert bs : List UInt8} {nProbSorts symId poolOff : Nat}
    {sorts : Array SmtSort} {syms : Array (SymKind × FunSig)} {yr : CpcSymRec}
    {entry : SymKind × FunSig} (hSortsM : SortsMatchRaw in0 cert nProbSorts sorts)
    (heGet : syms[symId]? = some entry) (heKind : entry.1 = .funSym)
    (hyrEq : rawSymRec in0 cert symId = yr) (hslEq : rawSymPoolSlice in0 cert symId = (bs, poolOff))
    (heLen : entry.2.args.length = (yr.kind_arity >>> 8).toNat)
    (heRet : sorts[yr.ret_sort.toNat]? = some entry.2.ret)
    (heDom : ∀ j < (yr.kind_arity >>> 8).toNat,
      ∃ domS, sorts[u32AtBytes bs (poolOff / 4 + yr.arg_pool_off.toNat + j)]? = some domS ∧
        entry.2.args[j]? = some domS) :
    SymEntryOk in0 cert nProbSorts symId syms := by
  refine ⟨entry, heGet, heKind, hyrEq.symm ▸ heLen,
    by rw [hyrEq]; exact sortsMatchRaw_of_getElem? hSortsM heRet, ?_⟩
  rw [hyrEq, hslEq]; intro j hj
  rcases heDom j hj with ⟨domS, hdomSorts, hdomArgs⟩
  exact ⟨domS, hdomArgs, sortsMatchRaw_of_getElem? hSortsM hdomSorts⟩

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
  intro c hc; rw [Array.size_push] at hc
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hc) with hlt | rfl
  · rw [Array.getElem_push_lt hlt]; exact hacc c hlt
  · rw [Array.getElem_push_eq]; exact ⟨hsp, hvar, hns, hnv⟩

private theorem nodesMatchRaw_push_nonLit {in0 cert : List UInt8} {acc : Array ValidNodeInfo}
    {s : SmtSort} {nr : CpcNodeRec} (hnodes : NodesMatchRaw in0 cert acc)
    (hsp : phase1SortPack s = some (rawNodeSpack in0 cert acc.size))
    (hnr : rawNodeRec in0 cert acc.size = nr)
    (hbad : (nr.op_ar >>> 16) ≠ 4#32 ∨ (nr.op_ar &&& 0xFFFF#32) ≠ 0x0004#32) :
    NodesMatchRaw in0 cert (acc.push { sort := s }) :=
  have hb := rawNodeNatLitCode_eq_bad hnr hbad
  nodesMatchRaw_push hnodes hsp rfl (fun hne => absurd hb hne)
    (fun hlt => absurd (hb ▸ hlt) (by decide))

/-! ## 3. Minimal Stepping Lemmas for `validateNodeRec?` (Concrete `ArityCode`) -/

section ValNodeStep
variable {localPool : Array UInt32} {localLits : Array UInt64}
  {sorts : Array SmtSort} {syms : Array (SymKind × FunSig)}
  {acc : Array ValidNodeInfo} {a0 a1 : UInt32} {rop : UInt16} {sortId : SortId}

private theorem valNode_symRef {skind : SymKind} {fsig : FunSig}
    (hsortLt : sortId.toNat < sorts.size) (hop : NodeOp.ofUInt16? rop = some .symRef)
    (ha1 : a1 = 0) (hsymLt : a0.toNat < syms.size)
    (heEq : syms[a0.toNat]'hsymLt = (skind, fsig)) (hkind : skind = .funSym)
    (hargs : fsig.args.isEmpty = true) (hret : fsig.ret = sorts[sortId.toNat]'hsortLt) :
    validateNodeRec? localPool localLits sorts syms acc
      { a0, a1, op := rop, ar := .symRef, sortId } =
      some { sort := sorts[sortId.toNat]'hsortLt } := by
  dsimp only [validateNodeRec?, bind, Bind.bind, Option.bind]
  rw [dite_eq_left hsortLt, hop]; dsimp only
  refine ite_false_eq (by rw [ha1]; rfl) ?_
  rw [dite_eq_left hsymLt, heEq]; dsimp only
  rw [hkind, hargs, hret, beq_self_eq_true, Bool.true_and, ite_eq_left rfl]; rfl

private theorem valNode_symApp {skind : SymKind} {fsig : FunSig} {argIds : List Nat}
    (hsortLt : sortId.toNat < sorts.size) (hop : NodeOp.ofUInt16? rop = some .symApp)
    (ha1 : ¬ a1.toNat < 2) (hpoolLe : ¬ a0.toNat + a1.toNat > localPool.size)
    (hoffLt : a0.toNat < localPool.size)
    (hsymLt : (localPool[a0.toNat]'hoffLt).toNat < syms.size)
    (heEq : syms[(localPool[a0.toNat]'hoffLt).toNat]'hsymLt = (skind, fsig))
    (hkind : skind = .funSym) (hlen : fsig.args.length = a1.toNat - 1)
    (hret : fsig.ret = sorts[sortId.toNat]'hsortLt)
    (hext : extractPoolChildren? localPool acc.size (a0.toNat + 1) (a1.toNat - 1) = some argIds)
    (hmatch : symAppArgsMatchB acc argIds fsig.args = true) :
    validateNodeRec? localPool localLits sorts syms acc
      { a0, a1, op := rop, ar := .symApp, sortId } =
      some { sort := sorts[sortId.toNat]'hsortLt } := by
  dsimp only [validateNodeRec?, bind, Bind.bind, Option.bind]
  rw [dite_eq_left hsortLt, hop]; dsimp only
  refine ite_false_eq (by rw [decide_eq_false ha1, decide_eq_false hpoolLe]; rfl) ?_
  rw [dite_eq_left hoffLt, dite_eq_left hsymLt, heEq]; dsimp only
  refine ite_false_eq (by
    rw [hkind, hlen, hret, show (SymKind.funSym != .funSym) = false from rfl,
      bne_self_eq_false, bne_self_eq_false]; rfl) ?_
  exact opt_bind_eq hext (ite_eq_left hmatch)

private theorem valNode_inline0 {op : NodeOp}
    (hsortLt : sortId.toNat < sorts.size) (hop : NodeOp.ofUInt16? rop = some op)
    (hnonOp : isNonOpNodeTag op = false) (hnonBind : isBinderNodeOp op = false)
    (ha0 : a0 = 0) (ha1 : a1 = 0)
    (htype : checkOpTypingB acc op [] (sorts[sortId.toNat]'hsortLt) = true) :
    validateNodeRec? localPool localLits sorts syms acc
      { a0, a1, op := rop, ar := .inline0, sortId } =
      some { sort := sorts[sortId.toNat]'hsortLt } := by
  dsimp only [validateNodeRec?, bind, Bind.bind, Option.bind]
  rw [dite_eq_left hsortLt, hop]; dsimp only
  exact ite_false_ite_true (by rw [hnonOp, hnonBind, ha0, ha1]; rfl) htype

private theorem valNode_inline1 {op : NodeOp}
    (hsortLt : sortId.toNat < sorts.size) (hop : NodeOp.ofUInt16? rop = some op)
    (hnonOp : isNonOpNodeTag op = false) (hnonBind : isBinderNodeOp op = false)
    (hc0 : ¬ a0.toNat ≥ acc.size) (ha1 : a1 = 0)
    (htype : checkOpTypingB acc op [a0.toNat] (sorts[sortId.toNat]'hsortLt) = true) :
    validateNodeRec? localPool localLits sorts syms acc
      { a0, a1, op := rop, ar := .inline1, sortId } =
      some { sort := sorts[sortId.toNat]'hsortLt } := by
  dsimp only [validateNodeRec?, bind, Bind.bind, Option.bind]
  rw [dite_eq_left hsortLt, hop]; dsimp only
  exact ite_false_ite_true (by rw [hnonOp, hnonBind, decide_eq_false hc0, ha1]; rfl) htype

private theorem valNode_inline2 {op : NodeOp}
    (hsortLt : sortId.toNat < sorts.size) (hop : NodeOp.ofUInt16? rop = some op)
    (hnonOp : isNonOpNodeTag op = false) (hnonBind : isBinderNodeOp op = false)
    (hc0 : ¬ a0.toNat ≥ acc.size) (hc1 : ¬ a1.toNat ≥ acc.size)
    (htype : checkOpTypingB acc op [a0.toNat, a1.toNat] (sorts[sortId.toNat]'hsortLt) = true) :
    validateNodeRec? localPool localLits sorts syms acc
      { a0, a1, op := rop, ar := .inline2, sortId } =
      some { sort := sorts[sortId.toNat]'hsortLt } := by
  dsimp only [validateNodeRec?, bind, Bind.bind, Option.bind]
  rw [dite_eq_left hsortLt, hop]; dsimp only
  exact ite_false_ite_true
    (by rw [hnonOp, hnonBind, decide_eq_false hc0, decide_eq_false hc1]; rfl) htype

private theorem valNode_pooled {op : NodeOp} {cs : List Nat}
    (hsortLt : sortId.toNat < sorts.size) (hop : NodeOp.ofUInt16? rop = some op)
    (hnonOp : isNonOpNodeTag op = false) (hnonBind : isBinderNodeOp op = false)
    (hge3 : a1.toNat ≥ 3) (hpoolLe : ¬ a0.toNat + a1.toNat > localPool.size)
    (hext : extractPoolChildren? localPool acc.size a0.toNat a1.toNat = some cs)
    (htype : checkOpTypingB acc op cs (sorts[sortId.toNat]'hsortLt) = true) :
    validateNodeRec? localPool localLits sorts syms acc
      { a0, a1, op := rop, ar := .pooled, sortId } =
      some { sort := sorts[sortId.toNat]'hsortLt } := by
  dsimp only [validateNodeRec?, bind, Bind.bind, Option.bind]
  rw [dite_eq_left hsortLt, hop]; dsimp only
  have hcntOk : decide (if false = true then a1.toNat ≥ 2 else a1.toNat ≥ 3) = true :=
    decide_eq_true (by rw [ite_eq_right Bool.false_ne_true]; exact hge3)
  exact ite_false_eq (by rw [hnonOp, hnonBind, hcntOk, decide_eq_false hpoolLe]; rfl)
    (opt_bind_eq hext (ite_eq_left htype))

end ValNodeStep

/-! ## 4. Single-Node & Node-Table Bridge (`validateNodeRec?` & `validateNodeTable?`) -/

private def LitNodeGoal (in0 cert : List UInt8) (localPool : Array UInt32)
    (localLits : Array UInt64) (sorts : Array SmtSort) (syms : Array (SymKind × FunSig))
    (acc : Array ValidNodeInfo) (r : NodeRec) : Prop :=
  ∃ info : ValidNodeInfo,
    validateNodeRec? localPool localLits sorts syms acc r = some info ∧
    isNonBinderRecB r = true ∧
    phase1SortPack info.sort = some (rawNodeSpack in0 cert acc.size) ∧
    info.varSymId? = none ∧
    (rawNodeNatLitCode in0 cert acc.size ≠ 0xFFFFFFFFFFFFFFFF#64 → info.natLit?.isSome = true) ∧
    ((rawNodeNatLitCode in0 cert acc.size).toNat < 0xFFFFFFFFFFFFFFFE →
      info.natLit? = some (rawNodeNatLitCode in0 cert acc.size).toNat)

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
  change LitNodeGoal in0 cert localPool localLits sorts syms acc r
  rcases r with ⟨a0, a1, rop, ar, sortId⟩; subst harR
  dsimp only at hsortLt hdSort ha0Eq ha1Eq hopEq
  rcases hlit with ⟨hbnd, hcases⟩
  have ha0N : a0.toNat = nr.a0.toNat := by rw [ha0Eq]; rfl
  have ha1N : a1.toNat = nr.a1.toNat := by rw [ha1Eq]; rfl
  have hbndLe : a0.toNat + a1.toNat ≤ localLits.size := ha0N.symm ▸ ha1N.symm ▸ hbnd
  have hbndR : ¬ (a0.toNat + a1.toNat > localLits.size) := Nat.not_lt.mpr hbndLe
  have hext := extractLitLimbs?_of_raw litOff hlits a0.toNat a1.toNat hbndLe
  let ls := (List.range a1.toNat).map fun j =>
    UInt64.ofBitVec (u64AtByteOff litBs litOff (a0.toNat + j))
  rcases hcases with
    ⟨hop4, hdI, htop⟩ | ⟨hop5, hdI, ha1Pos, htop⟩ | ⟨hop6, htag3, ha1Want, htop⟩
  · have hdEq : declSort = .int := (phase1SortPack_eq_int_iff hdPack).mp hdI
    have hopSome : NodeOp.ofUInt16? rop = some .intPos := by rw [hopEq, hop4]; rfl
    have hnz : nonZeroTopLimbB ls = true := by
      rcases htop with ha1Z | htopNe
      · dsimp only [ls]; rw [ha1N, ha1Z]; rfl
      · by_cases ha1Z : nr.a1.toNat = 0
        · dsimp only [ls]; rw [ha1N, ha1Z]; rfl
        · dsimp only [ls]; rw [ha0N, ha1N]
          exact topLimb_nz_of_ne (Nat.pos_of_ne_zero ha1Z) htopNe
    refine ⟨{ sort := .int, natLit? := some (limbsToNat ls) }, ?_,
      isNonBinderRecB_of_nodeOp hopSome rfl, by rw [hspSelf, hdI]; rfl, rfl, fun _ => rfl,
      fun hsmall => congrArg some (by
        dsimp only [ls]; rw [ha0N, ha1N]
        exact rawNodeNatLitCode_intPos_eq hnrSelf har4 hop4 hlitMatch hsmall)⟩
    dsimp only [validateNodeRec?, bind, Bind.bind, Option.bind]
    rw [dite_eq_left hsortLt, hopSome]; dsimp only [NodeOp.casesOn, NodeOp.intPos]
    rw [ite_eq_right hbndR, hext]; dsimp only
    rw [hdSort, hdEq, beq_self_eq_true, Bool.true_and, ite_eq_left hnz]
  · have hdEq : declSort = .int := (phase1SortPack_eq_int_iff hdPack).mp hdI
    have hopSome : NodeOp.ofUInt16? rop = some .intNeg := by rw [hopEq, hop5]; rfl
    have hnotEmpty : ls.isEmpty = false := by
      rw [List.isEmpty_eq_false_iff]; intro hnil
      have hlen := congrArg List.length hnil
      dsimp only [ls] at hlen
      rw [List.length_map, List.length_range, List.length_nil, ha1N] at hlen
      rw [hlen] at ha1Pos; cases ha1Pos
    have hnz : nonZeroTopLimbB ls = true := by
      dsimp only [ls]; rw [ha0N, ha1N]; exact topLimb_nz_of_ne ha1Pos htop
    have hbadNat := rawNodeNatLitCode_eq_bad hnrSelf (.inr (by rw [hop5]; decide))
    refine ⟨{ sort := .int }, ?_, isNonBinderRecB_of_nodeOp hopSome rfl,
      by rw [hspSelf, hdI]; rfl, rfl, fun hne => absurd hbadNat hne,
      fun hlt => absurd (hbadNat ▸ hlt) (by decide)⟩
    dsimp only [validateNodeRec?, bind, Bind.bind, Option.bind]
    rw [dite_eq_left hsortLt, hopSome]; dsimp only [NodeOp.casesOn, NodeOp.intNeg]
    rw [ite_eq_right hbndR, hext]; dsimp only
    rw [hdSort, hdEq, beq_self_eq_true, hnotEmpty, hnz]; rfl
  · rcases (phase1SortPack_bv_tag_iff hdPack).mp htag3 with ⟨w, hw1, _, hdEq, hloW, _⟩
    rw [hloW] at ha1Want htop
    have hopSome : NodeOp.ofUInt16? rop = some .bvLit := by rw [hopEq, hop6]; rfl
    have hbadNat := rawNodeNatLitCode_eq_bad hnrSelf (.inr (by rw [hop6]; decide))
    have hcanon : bvLitCanonicalB w ls = true := by
      dsimp only [bvLitCanonicalB]
      have hlenW : (ls.length == (w + 63) / 64) = true := by
        dsimp only [ls]; rw [List.length_map, List.length_range, ha1N, ha1Want, beq_self_eq_true]
      rw [hlenW, Bool.true_and]
      rcases htop with hrem0 | hsh0
      · rw [hrem0]; rfl
      · by_cases hrem0 : (w % 64 == 0) = true
        · rw [hrem0, Bool.true_or]
        · rw [Bool.eq_false_iff.mpr hrem0, Bool.false_or]
          have ha1Pos : 1 ≤ nr.a1.toNat := by
            rw [ha1Want]
            exact Nat.div_pos (Nat.le_trans (by decide : 64 ≤ 1 + 63) (Nat.add_le_add_right hw1 63))
              (by decide)
          rw [map_range_getLast? _ (ha1N.symm ▸ ha1Pos)]; dsimp only; rw [beq_iff_eq]
          apply UInt64.toNat_inj.mp
          have hrU64 : (w % 64).toUInt64.toNat % 64 = w % 64 := by
            have hr64 : w % 64 < 64 := Nat.mod_lt _ (by decide)
            change ((w % 64) % (2 ^ 64)) % 64 = w % 64
            rw [Nat.mod_eq_of_lt (Nat.lt_trans hr64 (by decide)), Nat.mod_eq_of_lt hr64]
          rw [UInt64.toNat_shiftRight, hrU64, ha0N, ha1N, ← Nat.add_sub_assoc ha1Pos]
          have htn := congrArg BitVec.toNat hsh0
          rwa [BitVec.toNat_ushiftRight] at htn
    refine ⟨{ sort := .bv w }, ?_, isNonBinderRecB_of_nodeOp hopSome rfl,
      by rw [← hdEq, hspSelf]; exact hdPack, rfl, fun hne => absurd hbadNat hne,
      fun hlt => absurd (hbadNat ▸ hlt) (by decide)⟩
    dsimp only [validateNodeRec?, bind, Bind.bind, Option.bind]
    rw [dite_eq_left hsortLt, hopSome]; dsimp only [NodeOp.casesOn, NodeOp.bvLit]
    rw [ite_eq_right hbndR, hext, hdSort, hdEq]; dsimp only; rw [ite_eq_left hcanon]

private theorem rawOpChildren_lt {poolBs : List UInt8} {poolOff nPool bound : Nat}
    {nr : CpcNodeRec}
    (harShape : ((nr.op_ar >>> 16) = 0#32 ∧ nr.a0 = 0#32 ∧ nr.a1 = 0#32) ∨
      ((nr.op_ar >>> 16) = 1#32 ∧ nr.a0.toNat < bound ∧ nr.a1 = 0#32) ∨
      ((nr.op_ar >>> 16) = 2#32 ∧ nr.a0.toNat < bound ∧ nr.a1.toNat < bound) ∨
      ((nr.op_ar >>> 16) = 3#32 ∧ 3 ≤ nr.a1.toNat ∧ nr.a0.toNat + nr.a1.toNat ≤ nPool ∧
        RawPoolLt poolBs (poolOff / 4 + nr.a0.toNat) nr.a1.toNat bound)) :
    ∀ c ∈ rawOpChildren poolBs (poolOff / 4) nr, c < bound := by
  rcases harShape with
    ⟨har0, _, _⟩ | ⟨har1, hc0, _⟩ | ⟨har2, hc0, hc1⟩ | ⟨har3, _, _, hplt⟩
  · rw [(rawOpChildren_inline).1 har0]; intro _ h; cases h
  · rw [(rawOpChildren_inline).2.1 har1]
    intro c hc; rcases List.mem_cons.mp hc with rfl | h; exact hc0; cases h
  · rw [(rawOpChildren_inline).2.2.1 har2]
    intro c hc; rcases List.mem_cons.mp hc with rfl | h1
    · exact hc0
    · rcases List.mem_cons.mp h1 with rfl | h2; exact hc1; cases h2
  · rw [(rawOpChildren_inline).2.2.2 har3]
    intro c hc; rcases List.mem_map.mp hc with ⟨j, hj, rfl⟩
    exact hplt j (List.mem_range.mp hj)

private def OneNodeGoal (in0 cert : List UInt8) (localPool : Array UInt32)
    (localLits : Array UInt64) (sorts : Array SmtSort) (syms : Array (SymKind × FunSig))
    (acc : Array ValidNodeInfo) (r : NodeRec) : Prop :=
  ∃ info : ValidNodeInfo,
    validateNodeRec? localPool localLits sorts syms acc r = some info ∧
    isNonBinderRecB r = true ∧ NodesMatchRaw in0 cert (acc.push info)

section NodeTableVal
variable {isCert : Bool} {in0 cert poolBs : List UInt8} {poolOff nPool litOff nLit : Nat}
  {localPool : Array UInt32} {localLits : Array UInt64}
  {sorts : Array SmtSort} {syms : Array (SymKind × FunSig)}

private theorem validateNodeRec?_of_rawOneNodeOk {acc : Array ValidNodeInfo} {r : NodeRec}
    (hrl : rawLocalPoolLit isCert in0 cert = (poolBs, poolOff, nPool, litOff, nLit))
    (hsortsSz : sorts.size = rawSortBound isCert in0 cert)
    (hsymsSz : syms.size = rawSymBound isCert in0 cert)
    (hsorts : SortsMatchRaw in0 cert (probHdrAt in0).toWire.nSorts.toNat sorts)
    (hsyms : SymsMatchRaw in0 cert (probHdrAt in0).toWire.nSorts.toNat syms)
    (hnodes : NodesMatchRaw in0 cert acc)
    (hpoolSz : localPool.size = nPool) (hlitsSz : localLits.size = nLit)
    (hpool : ∀ i (hi : i < localPool.size),
      localPool[i] = UInt32.ofNat (u32AtBytes poolBs (poolOff / 4 + i)))
    (hlits : ∀ i (hi : i < localLits.size),
      localLits[i] = UInt64.ofBitVec (u64AtByteOff poolBs litOff i))
    (hselfSide : if isCert then (probHdrAt in0).toWire.nNodes.toNat ≤ acc.size
                 else acc.size < (probHdrAt in0).toWire.nNodes.toNat)
    (hwire : (rawNodeRec in0 cert acc.size).toWire? = some r)
    (hok : RawOneNodeOk isCert in0 cert acc.size) :
    OneNodeGoal in0 cert localPool localLits sorts syms acc r := by
  dsimp only [RawOneNodeOk, RawNodeSymOk] at hok; rw [hrl] at hok; dsimp only at hok
  have hspSelf0 : rawNodeSpack in0 cert acc.size =
      rawSortPack in0 cert (probHdrAt in0).toWire.nSorts.toNat
        (rawNodeRec in0 cert acc.size).sort_id.toNat := rfl
  generalize hnr : rawNodeRec in0 cert acc.size = nr at hok hwire hspSelf0
  rcases hok with ⟨hsidBnd, harLe6, hbody⟩
  rcases CpcNodeRec.toWire?_of_ar_le6 (nr := nr) harLe6 with ⟨arCode, harCodeN, hwEq⟩
  rw [hwire] at hwEq; obtain rfl := Option.some.inj hwEq
  have hopEq := nr_op_toUInt16_eq nr
  have hsortLt : (UInt32.ofBitVec nr.sort_id).toNat < sorts.size := hsortsSz.symm ▸ hsidBnd
  have hdPack0 : phase1SortPack (sorts[(UInt32.ofBitVec nr.sort_id).toNat]'hsortLt) =
      some (rawSortPack in0 cert (probHdrAt in0).toWire.nSorts.toNat nr.sort_id.toNat) :=
    sortsMatchRaw_getElem hsorts nr.sort_id.toNat hsortLt
  have harCases := arityCode_of_toUInt16_toNat harCodeN
  rcases hbody with ⟨har56, hsymOk⟩ | ⟨har4, hlitOk⟩ | ⟨harLe3, harShape, hopCases⟩
  · rcases hsymOk with
      ⟨har5, hop0, ha1Z, hsymBnd, harYr0, hretSp⟩ |
      ⟨harNe5, hop1, ha1Ge2, hpoolBnd, hsymBnd, harYrEq, hretSp, hplt, hargSp⟩
    · have hopSome : NodeOp.ofUInt16? (UInt32.ofBitVec nr.op_ar).toUInt16 = some .symRef := by
        rw [hopEq, hop0]; rfl
      have hsymLt : (UInt32.ofBitVec nr.a0).toNat < syms.size := hsymsSz.symm ▸ hsymBnd
      rcases hsyms (UInt32.ofBitVec nr.a0).toNat hsymLt with
        ⟨⟨skind, fsig⟩, heGet, hkindF, hargsLen, hretPack, _⟩
      dsimp only at hkindF hargsLen hretPack; rw [Array.getElem?_eq_getElem hsymLt] at heGet
      have hargsEmpty : fsig.args.isEmpty = true := by
        rw [List.isEmpty_iff, ← List.length_eq_zero_iff, hargsLen]
        change ((rawSymRec in0 cert nr.a0.toNat).kind_arity >>> 8).toNat = 0; rw [harYr0]; rfl
      refine ⟨{ sort := sorts[(UInt32.ofBitVec nr.sort_id).toNat]'hsortLt }, ?_,
        isNonBinderRecB_of_nodeOp hopSome rfl,
        nodesMatchRaw_push_nonLit hnodes (hspSelf0.symm ▸ hdPack0) hnr
          (.inl (by rw [har5]; decide))⟩
      rw [show arCode = .symRef from harCases.2.2.2.2.2.1 (by rw [har5]; rfl)]
      exact valNode_symRef hsortLt hopSome (by rw [ha1Z]; rfl) hsymLt (Option.some.inj heGet)
        hkindF hargsEmpty (phase1SortPack_inj (hretSp ▸ hretPack) hdPack0)
    · have har6 : (nr.op_ar >>> 16) = 6#32 := har56.resolve_left harNe5
      have hopSome : NodeOp.ofUInt16? (UInt32.ofBitVec nr.op_ar).toUInt16 = some .symApp := by
        rw [hopEq, hop1]; rfl
      have hpoolLe' : (UInt32.ofBitVec nr.a0).toNat + (UInt32.ofBitVec nr.a1).toNat ≤
          localPool.size := hpoolSz.symm ▸ hpoolBnd
      have hoffLt : (UInt32.ofBitVec nr.a0).toNat < localPool.size :=
        Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right
          (Nat.lt_of_lt_of_le (by decide : 0 < 2) ha1Ge2)) hpoolLe'
      have hsymIdEq : (localPool[(UInt32.ofBitVec nr.a0).toNat]'hoffLt).toNat =
          u32AtBytes poolBs (poolOff / 4 + nr.a0.toNat) := by
        rw [hpool (UInt32.ofBitVec nr.a0).toNat hoffLt, UInt32.toNat_ofNat',
          Nat.mod_eq_of_lt (u32AtBytes_lt _ _)]; rfl
      have hsymLt : (localPool[(UInt32.ofBitVec nr.a0).toNat]'hoffLt).toNat < syms.size :=
        hsymsSz.symm ▸ hsymIdEq.symm ▸ hsymBnd
      rcases hsyms (localPool[(UInt32.ofBitVec nr.a0).toNat]'hoffLt).toNat hsymLt with
        ⟨⟨skind, fsig⟩, heGet, hkindF, hargsLen, hretPack, hdomMatch⟩
      dsimp only at hkindF hargsLen hretPack hdomMatch
      rw [Array.getElem?_eq_getElem hsymLt] at heGet; rw [hsymIdEq] at hargsLen hretPack hdomMatch
      have hargsLen' : fsig.args.length = (UInt32.ofBitVec nr.a1).toNat - 1 :=
        hargsLen.trans harYrEq
      have hplt' : RawPoolLt poolBs (poolOff / 4 + (nr.a0.toNat + 1)) (nr.a1.toNat - 1) acc.size :=
        fun j hj => by rw [← Nat.add_assoc (poolOff / 4) nr.a0.toNat 1]; exact hplt j hj
      have hpoolSub : nr.a0.toNat + 1 + (nr.a1.toNat - 1) ≤ localPool.size := by
        rw [Nat.add_assoc, Nat.add_sub_cancel' (Nat.le_trans (by decide : 1 ≤ 2) ha1Ge2)]
        exact hpoolLe'
      have hextCh := extractPoolChildren?_of_rawPoolLt (poolWordOff := poolOff / 4) hpool
        (nr.a1.toNat - 1) (nr.a0.toNat + 1) acc.size hpoolSub hplt'
      let argIds := (List.range (nr.a1.toNat - 1)).map fun j =>
        u32AtBytes poolBs (poolOff / 4 + (nr.a0.toNat + 1) + j)
      have hmatchB : symAppArgsMatchB acc argIds fsig.args = true := by
        refine symAppArgsMatchB_of_getElem argIds fsig.args
          (by dsimp only [argIds]; rw [List.length_map, List.length_range, hargsLen']; rfl)
          fun j hj => ?_
        dsimp only [argIds] at hj; rw [List.length_map, List.length_range] at hj
        rcases hdomMatch j (harYrEq.symm ▸ hj) with ⟨domS, hdomGet, hdomPack⟩
        let cid := u32AtBytes poolBs (poolOff / 4 + (nr.a0.toNat + 1) + j)
        have hcidLt : cid < acc.size := hplt' j hj
        have hcidEq : cid = u32AtBytes poolBs (poolOff / 4 + nr.a0.toNat + 1 + j) := by
          dsimp only [cid]; rw [← Nat.add_assoc (poolOff / 4) nr.a0.toNat 1]
        exact ⟨cid, domS,
          by dsimp only [argIds]; rw [List.getElem?_map, List.getElem?_range hj]; rfl,
          hdomGet, hcidLt,
          phase1SortPack_inj (hnodes cid hcidLt).1 (hcidEq.symm ▸ (hargSp j hj).symm ▸ hdomPack)⟩
      refine ⟨{ sort := sorts[(UInt32.ofBitVec nr.sort_id).toNat]'hsortLt }, ?_,
        isNonBinderRecB_of_nodeOp hopSome rfl,
        nodesMatchRaw_push_nonLit hnodes (hspSelf0.symm ▸ hdPack0) hnr
          (.inl (by rw [har6]; decide))⟩
      rw [show arCode = .symApp from harCases.2.2.2.2.2.2 (by rw [har6]; rfl)]
      exact valNode_symApp hsortLt hopSome (Nat.not_lt.mpr ha1Ge2) (Nat.not_lt.mpr hpoolLe')
        hoffLt hsymLt (Option.some.inj heGet) hkindF hargsLen'
        (phase1SortPack_inj (hretSp ▸ hretPack) hdPack0) hextCh hmatchB
  · rw [← hlitsSz] at hlitOk
    rcases validateNodeRec?_lit_of_raw (in0 := in0) (cert := cert) (localPool := localPool)
      (syms := syms)
      (r := ⟨UInt32.ofBitVec nr.a0, UInt32.ofBitVec nr.a1,
        (UInt32.ofBitVec nr.op_ar).toUInt16, arCode, UInt32.ofBitVec nr.sort_id⟩)
      hlits hsortLt rfl hdPack0 (harCases.2.2.2.2.1 (by rw [har4]; rfl)) rfl rfl hopEq
      hspSelf0 hnr har4 (rawLocalPoolLit_litMatch hrl hselfSide) hlitOk with
      ⟨info, hval, hnb, hspI, hvarI, hnsI, hnvI⟩
    exact ⟨info, hval, hnb, nodesMatchRaw_push hnodes hspI hvarI hnsI hnvI⟩
  · have hchLt := rawOpChildren_lt harShape
    have hopTyped : ∃ nodeOp : NodeOp,
        NodeOp.ofUInt16? (UInt32.ofBitVec nr.op_ar).toUInt16 = some nodeOp ∧
        isNonOpNodeTag nodeOp = false ∧ isBinderNodeOp nodeOp = false ∧
        checkOpTypingB acc nodeOp (rawOpChildren poolBs (poolOff / 4) nr)
          (sorts[(UInt32.ofBitVec nr.sort_id).toNat]'hsortLt) = true := by
      rw [hopEq]
      rcases hopCases with ⟨_, hcore⟩ | ⟨_, hint⟩ | ⟨_, hbvIdx⟩ | ⟨_, hbvSimp⟩
      · exact checkOpTypingB_of_rawOpCoreOk hdPack0 hchLt (fun c hc => (hnodes c hc).1) hcore
      · exact checkOpTypingB_of_rawOpIntOk hdPack0 hchLt (fun c hc => (hnodes c hc).1) hint
      · exact checkOpTypingB_of_rawOpBvIdxOk hdPack0 hchLt (fun c hc => (hnodes c hc).1)
          (fun c hc => (hnodes c hc).2.2.1) (fun c hc => (hnodes c hc).2.2.2) hbvIdx
      · exact checkOpTypingB_of_rawOpBvSimpleOk hdPack0 hchLt (fun c hc => (hnodes c hc).1) hbvSimp
    rcases hopTyped with ⟨nodeOp, hopSome, hnonOp, hnonBind, htypeOk⟩
    refine ⟨{ sort := sorts[(UInt32.ofBitVec nr.sort_id).toNat]'hsortLt }, ?_,
      isNonBinderRecB_of_nodeOp hopSome hnonBind,
      nodesMatchRaw_push_nonLit hnodes (hspSelf0.symm ▸ hdPack0) hnr
        (.inl fun h4 => absurd (h4 ▸ harLe3) (by decide))⟩
    rcases harShape with
      ⟨har0, ha0Z, ha1Z⟩ | ⟨har1, hc0, ha1Z⟩ | ⟨har2, hc0, hc1⟩ | ⟨har3, ha1Ge3, hpLe, hplt⟩
    · rw [show arCode = .inline0 from harCases.1 (by rw [har0]; rfl)]
      rw [(rawOpChildren_inline).1 har0] at htypeOk
      exact valNode_inline0 hsortLt hopSome hnonOp hnonBind
        (by rw [ha0Z]; rfl) (by rw [ha1Z]; rfl) htypeOk
    · rw [show arCode = .inline1 from harCases.2.1 (by rw [har1]; rfl)]
      rw [(rawOpChildren_inline).2.1 har1] at htypeOk
      exact valNode_inline1 hsortLt hopSome hnonOp hnonBind
        (Nat.not_le.mpr hc0) (by rw [ha1Z]; rfl) htypeOk
    · rw [show arCode = .inline2 from harCases.2.2.1 (by rw [har2]; rfl)]
      rw [(rawOpChildren_inline).2.2.1 har2] at htypeOk
      exact valNode_inline2 hsortLt hopSome hnonOp hnonBind
        (Nat.not_le.mpr hc0) (Nat.not_le.mpr hc1) htypeOk
    · rw [show arCode = .pooled from harCases.2.2.2.1 (by rw [har3]; rfl)]
      have hpLe' : (UInt32.ofBitVec nr.a0).toNat + (UInt32.ofBitVec nr.a1).toNat ≤
          localPool.size := hpoolSz.symm ▸ hpLe
      have hext := extractPoolChildren?_of_rawPoolLt (poolWordOff := poolOff / 4) hpool
        nr.a1.toNat nr.a0.toNat acc.size hpLe' hplt
      rw [(rawOpChildren_inline).2.2.2 har3] at htypeOk
      exact valNode_pooled hsortLt hopSome hnonOp hnonBind ha1Ge3 (Nat.not_lt.mpr hpLe')
        hext htypeOk

private theorem validateNodeTable?_of_raw
    (hrl : rawLocalPoolLit isCert in0 cert = (poolBs, poolOff, nPool, litOff, nLit))
    (hsortsSz : sorts.size = rawSortBound isCert in0 cert)
    (hsymsSz : syms.size = rawSymBound isCert in0 cert)
    (hsorts : SortsMatchRaw in0 cert (probHdrAt in0).toWire.nSorts.toNat sorts)
    (hsyms : SymsMatchRaw in0 cert (probHdrAt in0).toWire.nSorts.toNat syms)
    (hpoolSz : localPool.size = nPool) (hlitsSz : localLits.size = nLit)
    (hpool : ∀ i (hi : i < localPool.size),
      localPool[i] = UInt32.ofNat (u32AtBytes poolBs (poolOff / 4 + i)))
    (hlits : ∀ i (hi : i < localLits.size),
      localLits[i] = UInt64.ofBitVec (u64AtByteOff poolBs litOff i))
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
  | nil => exact ⟨acc, rfl, (Nat.add_zero _).symm, hnodes, rfl⟩
  | cons r rs ih =>
    have h0side := hside 0 (Nat.zero_lt_succ _)
    have h0wire := hwire 0 (Nat.zero_lt_succ _)
    have h0raw := hraw 0 (Nat.zero_lt_succ _)
    rw [Nat.add_zero] at h0side h0raw; rw [Nat.add_zero, List.getElem_cons_zero] at h0wire
    rcases validateNodeRec?_of_rawOneNodeOk hrl hsortsSz hsymsSz hsorts hsyms hnodes
      hpoolSz hlitsSz hpool hlits h0side h0wire h0raw with ⟨info, hrec, hnb, hnodes'⟩
    dsimp only [validateNodeTable?]; rw [hrec]; dsimp only
    rcases ih (acc.push info) hnodes'
      (fun i hi => by
        rw [Array.size_push, add_one_add_tb]; exact hside (i + 1) (Nat.succ_lt_succ hi))
      (fun i hi => by
        rw [Array.size_push, add_one_add_tb]; exact hwire (i + 1) (Nat.succ_lt_succ hi))
      (fun i hi => by
        rw [Array.size_push, add_one_add_tb]; exact hraw (i + 1) (Nat.succ_lt_succ hi)) with
      ⟨outNodes, hout, hsz, houtMatch, hallNb⟩
    rw [Array.size_push] at hsz
    exact ⟨outNodes, hout, hsz.trans (add_one_add_tb acc.size rs.length), houtMatch, by
      dsimp only [List.all]; rw [hnb, hallNb]; rfl⟩

end NodeTableVal

/-! ## 5. `allBoolNodeIdsB`, `StrictBinders`, & Shared Table Helpers -/

private theorem allBoolNodeIdsB_of_rawBoolIdsOk {in0 : List UInt8}
    {pNodes : Array ValidNodeInfo} {ids : Array TermId}
    (idsWordOff : Nat)
    (hnodesSz : pNodes.size = (probHdrAt in0).toWire.nNodes.toNat)
    (hnodes : NodesMatchRaw in0 [] pNodes)
    (hids : ∀ i (hi : i < ids.size),
      ids[i] = UInt32.ofNat (u32AtBytes in0 (idsWordOff + i)))
    (hok : RawBoolIdsOk in0 idsWordOff ids.size (probHdrAt in0).toWire.nNodes.toNat) :
    allBoolNodeIdsB pNodes ids.toList = true := by
  unfold allBoolNodeIdsB; rw [List.all_eq_true]
  intro tid hmem
  rcases List.getElem_of_mem hmem with ⟨k, hk, hget⟩
  rw [Array.length_toList] at hk; rw [Array.getElem_toList hk] at hget; subst hget
  have htidNat : ids[k].toNat = u32AtBytes in0 (idsWordOff + k) := by
    rw [hids k hk, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (u32AtBytes_lt _ _)]
  rcases hok k hk with ⟨hltN, hsp0⟩
  rw [← htidNat] at hltN hsp0
  have hltP : ids[k].toNat < pNodes.size := hnodesSz.symm ▸ hltN
  have hsBool : pNodes[ids[k].toNat].sort = .bool :=
    (phase1SortPack_eq_bool_iff (hnodes ids[k].toNat hltP).1).mp hsp0
  rw [dite_eq_left hltP, hsBool]; exact beq_self_eq_true SmtSort.bool

private theorem strictBinders_of_all_funSym (d : DagView)
    (hp : ∀ i (hi : i < d.prob.syms.size), d.prob.syms[i].kind = .funSym)
    (hc : ∀ i (hi : i < d.cert.symsX.size), d.cert.symsX[i].kind = .funSym) :
    d.StrictBinders := by
  have hrec : ∀ r : NodeRec, strictVarRefB d r = true := by
    intro r; unfold strictVarRefB
    by_cases har : (r.ar == .symRef) = true
    · rw [ite_eq_left har]
      cases hsr : d.symRec? r.a0.toNat with
      | none => rfl
      | some sym =>
        dsimp only; unfold DagView.symRec? at hsr
        by_cases h1 : r.a0.toNat < d.prob.syms.size
        · rw [dite_eq_left h1] at hsr; rw [← Option.some.inj hsr, hp _ h1]; rfl
        · rw [dite_eq_right h1] at hsr
          by_cases h2 : r.a0.toNat - d.prob.syms.size < d.cert.symsX.size
          · rw [dite_eq_left h2] at hsr; rw [← Option.some.inj hsr, hc _ h2]; rfl
          · rw [dite_eq_right h2] at hsr; cases hsr
    · rw [ite_eq_right har]
  unfold DagView.StrictBinders DagView.strictBindersB
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
  exact ⟨fun r _ => hrec r, fun r _ => hrec r⟩

private theorem all_funSym_of_raw {bs : List UInt8} {syms : Array SymRec}
    {symOff count baseId sortBound poolWordOff nPool : Nat}
    (hsz : syms.size = count)
    (hraw : RawSymTableOk bs symOff count baseId sortBound poolWordOff nPool)
    (hw : ∀ i (hi : i < syms.size), (symRecAt bs (symOff + 16 * i)).toWire? = some syms[i]) :
    ∀ i (hi : i < syms.size), syms[i].kind = .funSym := by
  intro i hi
  have hw2 := CpcSymRec.toWire?_of_rawOneSymOk (hraw i (hsz ▸ hi))
  rw [hw i hi] at hw2; rw [Option.some.inj hw2]

private theorem prob_wellFramed_sizes {p : Prob} (hwf : p.wellFramedB = true) :
    p.sorts.size = p.header.nSorts.toNat ∧ p.syms.size = p.header.nSyms.toNat ∧
    p.nodes.size = p.header.nNodes.toNat ∧ p.pool.size = p.header.nPool.toNat ∧
    p.lits.size = p.header.nLit.toNat ∧ p.asserts.size = p.header.nAsserts.toNat ∧
    p.lemmas.size = p.header.nLemmas.toNat := by
  unfold Prob.wellFramedB at hwf; simp only [Bool.and_eq_true, beq_iff_eq] at hwf
  exact ⟨hwf.1.1.1.1.1.1.1.1.1.2, hwf.1.1.1.1.1.1.1.1.2, hwf.1.1.1.1.1.1.1.2,
    hwf.1.1.1.1.1.1.2, hwf.1.1.1.1.1.2, hwf.1.1.1.1.2, hwf.1.1.1.2⟩
private theorem cert_wellFramed_sizes {c : Cert} (hwf : c.wellFramedB = true) :
    c.sortsX.size = c.header.nSortsX.toNat ∧ c.symsX.size = c.header.nSymsX.toNat ∧
    c.nodesX.size = c.header.nNodesX.toNat ∧ c.poolX.size = c.header.nPoolX.toNat ∧
    c.litsX.size = c.header.nLitX.toNat := by
  unfold Cert.wellFramedB at hwf; simp only [Bool.and_eq_true, beq_iff_eq] at hwf
  exact ⟨hwf.1.1.1.1.1.1.1.1.1.2, hwf.1.1.1.1.1.1.1.1.2, hwf.1.1.1.1.1.1.1.2,
    hwf.1.1.1.1.1.1.2, hwf.1.1.1.1.1.2⟩
private theorem prob_wf_of_validateTables? {p : Prob}
    {res : Array SmtSort × Array (SymKind × FunSig) × Array ValidNodeInfo}
    (hvp : validateProbTables? p = some res) : p.Wf := by
  unfold Prob.Wf Prob.checkWf; rw [hvp]; rfl

private theorem validateProbTables?_eq_some {p : Prob}
    {pSorts : Array SmtSort} {pSyms : Array (SymKind × FunSig)} {pNodes : Array ValidNodeInfo}
    (hwf : p.wellFramedB = true) (hdt0 : p.header.nDt = 0)
    (hs : resolveSortTable? p.sorts.toList #[] = some pSorts)
    (hsy : resolveSymTable? p.pool pSorts p.syms.toList #[] = some pSyms)
    (hn : validateNodeTable? p.pool p.lits pSorts pSyms p.nodes.toList #[] = some pNodes)
    (ha : allBoolNodeIdsB pNodes p.asserts.toList = true)
    (hl : allBoolNodeIdsB pNodes p.lemmas.toList = true) :
    validateProbTables? p = some (pSorts, pSyms, pNodes) :=
  ite_false_eq (by rw [hwf, hdt0]; rfl)
    (opt_bind_eq hs (opt_bind_eq hsy (opt_bind_eq hn (by rw [ha, hl]; rfl))))

private theorem dagView_validateTables?_eq_some {p : Prob} {c : Cert}
    {pSorts allSorts : Array SmtSort} {pSyms allSyms : Array (SymKind × FunSig)}
    {pNodes allNodes : Array ValidNodeInfo}
    (hcWf : c.wellFramedB = true)
    (hvp : validateProbTables? p = some (pSorts, pSyms, pNodes))
    (hs : resolveSortTable? c.sortsX.toList pSorts = some allSorts)
    (hsy : resolveSymTable? c.poolX allSorts c.symsX.toList pSyms = some allSyms)
    (hn : validateNodeTable? c.poolX c.litsX allSorts allSyms c.nodesX.toList pNodes =
      some allNodes) :
    ({ prob := p, cert := c } : DagView).validateTables? = some (allSorts, allSyms, allNodes) :=
  ite_false_eq (by rw [hcWf]; rfl)
    (opt_bind_eq hvp (opt_bind_eq hs (opt_bind_eq hsy (opt_bind_eq hn rfl))))

/-! ## 6. Top-Level `PROB` & `PROB ‖ CERT` Table Soundness Bridges -/

private def ProbTablesProps (in0 : List UInt8) (p : Prob) (rom : List UInt8)
    (pSorts : Array SmtSort) (pSyms : Array (SymKind × FunSig))
    (pNodes : Array ValidNodeInfo) : Prop :=
  splitIn0 in0 = some (p, rom) ∧ p.header = (probHdrAt in0).toWire ∧ p.WellFramed ∧
  validateProbTables? p = some (pSorts, pSyms, pNodes) ∧
  pSorts.size = p.header.nSorts.toNat ∧ pSyms.size = p.header.nSyms.toNat ∧
  pNodes.size = p.header.nNodes.toNat ∧
  SortsMatchRaw in0 [] p.header.nSorts.toNat pSorts ∧
  SymsMatchRaw in0 [] p.header.nSorts.toNat pSyms ∧ NodesMatchRaw in0 [] pNodes ∧
  p.nodes.toList.all isNonBinderRecB = true ∧
  (∀ i (hi : i < p.syms.size), p.syms[i].kind = .funSym)

private def ProbTablesGoal (in0 : List UInt8) : Prop :=
  ∃ p rom pSorts pSyms pNodes, ProbTablesProps in0 p rom pSorts pSyms pNodes

private theorem validateProbTables?_of_rawProbValid {in0 : List UInt8} (hv : RawProbValid in0) :
    ProbTablesGoal in0 := by
  rcases splitIn0_of_rawProbValid hv with
    ⟨p, rom, hsp, hhdr, hwf, _, hwSort, hwSym, hwNode, hwPool, hwLit, hwAss, hwLem⟩
  have hpb := probLayout_bounds hv.1; dsimp only at hpb
  have hsz := prob_wellFramed_sizes hwf
  rcases resolveSortTable?_of_rawSortTableOk (bs := in0) p.sorts.toList #[] 0
    (fun i hi => by
      rw [Array.length_toList, hsz.1, hhdr] at hi; rw [Array.size_empty, Nat.zero_add]
      have h1 := hv.2.1 i hi; rw [hpb.1, Nat.zero_add] at h1; exact h1)
    (fun i hi => by
      rw [Nat.zero_add, Array.getElem_toList]; exact hwSort i (Array.length_toList ▸ hi)) with
    ⟨pSorts, hpSortsRes, hpSortsSz, _, hpSortsPost⟩
  rw [Array.size_empty, Nat.zero_add, Array.length_toList, hsz.1] at hpSortsSz
  have hpSortsMatch : SortsMatchRaw in0 [] p.header.nSorts.toNat pSorts := by
    intro sid hsid
    have hsidH : sid < p.header.nSorts.toNat := hpSortsSz ▸ hsid
    rcases hpSortsPost sid (Array.length_toList.symm ▸ hsz.1.symm ▸ hsidH) with ⟨s, hsGet, hsPack⟩
    rw [Array.size_empty, Nat.zero_add] at hsGet; rw [Nat.zero_add] at hsPack
    exact ⟨s, hsGet, by unfold rawSortPack rawSortRec; rw [ite_eq_left hsidH]; exact hsPack⟩
  rcases resolveSymTable?_of_rawSymTableOk (bs := in0) (localPool := p.pool)
    (sorts := pSorts) p.header.layout.symOff (p.header.layout.poolOff / 4) hwPool
    p.syms.toList #[] 0
    (fun i hi => by
      rw [Array.length_toList, hsz.2.1, hhdr] at hi
      rw [Array.size_empty, Nat.zero_add, hsz.2.2.2.1, hpSortsSz, hhdr]
      have h1 := hv.2.2.1 i hi; rw [Nat.zero_add] at h1; exact h1)
    (fun i hi => by
      rw [Nat.zero_add, Array.getElem_toList]; exact hwSym i (Array.length_toList ▸ hi)) with
    ⟨pSyms, hpSymsRes, hpSymsSz, _, hpSymsPost⟩
  rw [Array.size_empty, Nat.zero_add, Array.length_toList, hsz.2.1] at hpSymsSz
  have hsymOffEq : p.header.layout.symOff = 64 + 16 * p.header.nSorts.toNat := by rw [hhdr, hpb.2.1]
  have hpSymsMatch : SymsMatchRaw in0 [] p.header.nSorts.toNat pSyms := by
    intro symId hsymId
    have hsymP : symId < p.header.nSyms.toNat := hpSymsSz ▸ hsymId
    have hsymLtH : symId < (probHdrAt in0).toWire.nSyms.toNat := hhdr ▸ hsymP
    rcases hpSymsPost symId (Array.length_toList.symm ▸ hsz.2.1.symm ▸ hsymP) with
      ⟨entry, heGet, heKind, heLen, heRet, heDom⟩
    rw [Array.size_empty, Nat.zero_add] at heGet; rw [Nat.zero_add] at heLen heRet heDom
    exact symEntry_matchRaw hpSortsMatch heGet heKind
      (by unfold rawSymRec; dsimp only; rw [ite_eq_left hsymLtH, hsymOffEq, hhdr, add_mul16_add])
      (by unfold rawSymPoolSlice; dsimp only; rw [ite_eq_left hsymLtH, hhdr])
      heLen heRet heDom
  have hnodeOffEq : p.header.layout.nodeOff =
      64 + 16 * (p.header.nSorts.toNat + p.header.nSyms.toNat) := by rw [hhdr, hpb.2.2.1]
  rcases validateNodeTable?_of_raw (isCert := false) (in0 := in0) (cert := [])
    (localPool := p.pool) (localLits := p.lits) (sorts := pSorts) (syms := pSyms)
    (by unfold rawLocalPoolLit; rw [ite_eq_right Bool.false_ne_true, ← hhdr])
    (by dsimp only [rawSortBound]; rw [ite_eq_right Bool.false_ne_true, hpSortsSz, hhdr])
    (by dsimp only [rawSymBound]; rw [ite_eq_right Bool.false_ne_true, hpSymsSz, hhdr])
    (hhdr ▸ hpSortsMatch) (hhdr ▸ hpSymsMatch) hsz.2.2.2.1 hsz.2.2.2.2.1 hwPool hwLit
    p.nodes.toList #[] (fun _ hc => absurd hc (Nat.not_lt_zero _))
    (fun i hi => by
      rw [Array.length_toList, hsz.2.2.1, hhdr] at hi
      rw [ite_eq_right Bool.false_ne_true, Array.size_empty, Nat.zero_add]; exact hi)
    (fun i hi => by
      rw [Array.size_empty, Nat.zero_add, Array.getElem_toList]
      rw [Array.length_toList] at hi
      have hiH : i < (probHdrAt in0).toWire.nNodes.toNat := hhdr ▸ hsz.2.2.1 ▸ hi
      have hnr : rawNodeRec in0 [] i = nodeRecAt in0 (p.header.layout.nodeOff + 16 * i) := by
        unfold rawNodeRec; dsimp only; rw [ite_eq_left hiH, hnodeOffEq, hhdr, add_mul16_add]
      rw [hnr]; exact hwNode i hi)
    (fun i hi => by
      rw [Array.length_toList, hsz.2.2.1, hhdr] at hi; rw [Array.size_empty, Nat.zero_add]
      have h1 := hv.2.2.2.1 i hi
      rw [ite_eq_right Bool.false_ne_true, Nat.zero_add] at h1; exact h1)
    with ⟨pNodes, hpNodesRes, hpNodesSz, hpNodesMatch, hpNb⟩
  rw [Array.size_empty, Nat.zero_add, Array.length_toList, hsz.2.2.1] at hpNodesSz
  have hassOk := allBoolNodeIdsB_of_rawBoolIdsOk (p.header.layout.assertOff / 4)
    (hhdr ▸ hpNodesSz) hpNodesMatch hwAss (by rw [hsz.2.2.2.2.2.1, hhdr]; exact hv.2.2.2.2.1)
  have hlemOk := allBoolNodeIdsB_of_rawBoolIdsOk (p.header.layout.lemmaOff / 4)
    (hhdr ▸ hpNodesSz) hpNodesMatch hwLem (by rw [hsz.2.2.2.2.2.2, hhdr]; exact hv.2.2.2.2.2.1)
  exact ⟨p, rom, pSorts, pSyms, pNodes, hsp, hhdr, hwf,
    validateProbTables?_eq_some hwf (hhdr.symm ▸ hv.2.2.2.2.2.2) hpSortsRes hpSymsRes hpNodesRes
      hassOk hlemOk,
    hpSortsSz, hpSymsSz, hpNodesSz, hpSortsMatch, hpSymsMatch, hpNodesMatch, hpNb,
    all_funSym_of_raw (hhdr ▸ hsz.2.1) hv.2.2.1 (hhdr ▸ hwSym)⟩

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
  rcases validateProbTables?_of_rawProbValid hv with ⟨p, rom, _, _, _, hp⟩
  have hpwf : p.Wf := prob_wf_of_validateTables? hp.2.2.2.1
  have hdwf : (DagView.ofProb p).Wf := (DagView.ofProb_wf_iff p).mpr hpwf
  have hsb : (DagView.ofProb p).StrictBinders :=
    strictBinders_of_all_funSym (DagView.ofProb p) hp.2.2.2.2.2.2.2.2.2.2.2
      (fun _ hi => absurd hi (Nat.not_lt_zero _))
  have hqf : (DagView.ofProb p).QuantifierFree := by
    unfold DagView.QuantifierFree DagView.isQuantifierFreeB DagView.ofProb emptyCert
    dsimp only; rw [hp.2.2.2.2.2.2.2.2.2.2.1]; rfl
  exact ⟨p, rom, hp.1, hpwf, hdwf, ⟨hdwf, hsb⟩, hqf⟩

/-- Lift `PROB` table invariants across arbitrary `cert` via `PROB` closure (`NodeLit`). -/
private theorem lift_prob_tables_to_cert {in0 : List UInt8} (cert : List UInt8)
    {p : Prob} {pSorts : Array SmtSort} {pSyms : Array (SymKind × FunSig)}
    {pNodes : Array ValidNodeInfo}
    (hhdr : p.header = (probHdrAt in0).toWire) (hpf : RawProbValid in0)
    (hpSortsSz : pSorts.size = p.header.nSorts.toNat)
    (hpSymsSz : pSyms.size = p.header.nSyms.toNat)
    (hpNodesSz : pNodes.size = p.header.nNodes.toNat)
    (hpSorts : SortsMatchRaw in0 [] p.header.nSorts.toNat pSorts)
    (hpSyms : SymsMatchRaw in0 [] p.header.nSorts.toNat pSyms)
    (hpNodes : NodesMatchRaw in0 [] pNodes) :
    SortsMatchRaw in0 cert p.header.nSorts.toNat pSorts ∧
    SymsMatchRaw in0 cert p.header.nSorts.toNat pSyms ∧
    NodesMatchRaw in0 cert pNodes := by
  refine ⟨?_, ?_, ?_⟩
  · intro sid hsid
    have hsidH : sid < (probHdrAt in0).toWire.nSorts.toNat := hhdr ▸ hpSortsSz ▸ hsid
    rcases hpSorts sid hsid with ⟨s, hsGet, hsPack⟩
    exact ⟨s, hsGet, by rw [hhdr, rawSortPack_cert_irrel hsidH, ← hhdr]; exact hsPack⟩
  · intro symId hsymId
    have hsymH : symId < (probHdrAt in0).toWire.nSyms.toNat := hhdr ▸ hpSymsSz ▸ hsymId
    rcases hpSyms symId hsymId with ⟨entry, heGet, hkind, hlen, hret, hdom⟩
    have hyrEq : rawSymRec in0 cert symId = rawSymRec in0 [] symId := by
      unfold rawSymRec; dsimp only; rw [ite_eq_left hsymH, ite_eq_left hsymH]
    have hslEq : rawSymPoolSlice in0 cert symId = rawSymPoolSlice in0 [] symId := by
      unfold rawSymPoolSlice; dsimp only; rw [ite_eq_left hsymH, ite_eq_left hsymH]
    have hyrSym : rawSymRec in0 [] symId =
        symRecAt in0 ((probHdrAt in0).toWire.layout.symOff + 16 * symId) := by
      unfold rawSymRec; dsimp only
      rw [ite_eq_left hsymH, (probLayout_bounds hpf.1).2.1, add_mul16_add]
    have hsymRaw := hpf.2.2.1 symId hsymH; rw [← hyrSym] at hsymRaw
    refine ⟨entry, heGet, hkind, hyrEq.symm ▸ hlen,
      by rw [hyrEq, hhdr, rawSortPack_cert_irrel hsymRaw.2.2.1, ← hhdr]; exact hret, ?_⟩
    rw [hyrEq, hslEq]; intro j hj
    rcases hdom j hj with ⟨domS, hdomGet, hdomPack⟩
    have hdomLt : u32AtBytes (rawSymPoolSlice in0 [] symId).1
        ((rawSymPoolSlice in0 [] symId).2 / 4 +
          (rawSymRec in0 [] symId).arg_pool_off.toNat + j) <
        (probHdrAt in0).toWire.nSorts.toNat := by
      rw [show rawSymPoolSlice in0 [] symId = (in0, (probHdrAt in0).toWire.layout.poolOff) by
        unfold rawSymPoolSlice; dsimp only; rw [ite_eq_left hsymH]]
      exact hsymRaw.2.2.2.2 j hj
    exact ⟨domS, hdomGet, by rw [hhdr, rawSortPack_cert_irrel hdomLt, ← hhdr]; exact hdomPack⟩
  · intro c hc
    have hcH : c < (probHdrAt in0).toWire.nNodes.toNat := hhdr ▸ hpNodesSz ▸ hc
    have hsidLt : (rawNodeRec in0 [] c).sort_id.toNat < (probHdrAt in0).toWire.nSorts.toNat := by
      have h1 := (hpf.2.2.2.1 c hcH).1
      dsimp only [rawSortBound] at h1
      rw [ite_eq_right Bool.false_ne_true, Nat.zero_add] at h1; exact h1
    rcases hpNodes c hc with ⟨hsp, hvar, hns, hnv⟩
    rw [← rawNodeSpack_cert_irrel (cert := cert) hcH hsidLt] at hsp
    rw [← rawNodeNatLitCode_cert_irrel (cert := cert) hcH] at hns hnv
    exact ⟨hsp, hvar, hns, hnv⟩

private def CertTablesProps (in0 cert : List UInt8) (p : Prob) (rom : List UInt8)
    (c : Cert) (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
    (allNodes : Array ValidNodeInfo) : Prop :=
  splitIn0 in0 = some (p, rom) ∧ decodeCert cert = some c ∧ p.Wf ∧
  ({ prob := p, cert := c } : DagView).validateTables? = some (allSorts, allSyms, allNodes) ∧
  ({ prob := p, cert := c } : DagView).StrictBinders ∧
  ({ prob := p, cert := c } : DagView).QuantifierFree ∧
  allNodes.size = p.header.nNodes.toNat + c.header.nNodesX.toNat ∧
  (∀ (nid : Nat) (hn : nid < allNodes.size),
    phase1SortPack allNodes[nid].sort = some (rawNodeSpack in0 cert nid))

private def CertTablesGoal (in0 cert : List UInt8) : Prop :=
  ∃ p rom c allSorts allSyms allNodes,
    CertTablesProps in0 cert p rom c allSorts allSyms allNodes

private theorem certTablesValid_bridge_core {in0 cert : List UInt8}
    (hv : RawCertTablesValid in0 cert) : CertTablesGoal in0 cert := by
  rcases decodeCert_of_rawCertTablesValid hv with
    ⟨c, hdc, hcHdr, hcWf, hwSortX, hwSymX, hwNodeX, hwPoolX, hwLitX⟩
  rcases validateProbTables?_of_rawProbValid hv.1 with ⟨p, rom, pSorts, pSyms, pNodes, hp⟩
  have hcb := certLayout_bounds hv.2.1; dsimp only at hcb
  have hcsz := cert_wellFramed_sizes hcWf
  have hpHdr := hp.2.1; have hpSortsSz := hp.2.2.2.2.1; have hpSymsSz := hp.2.2.2.2.2.1
  have hpNodesSz := hp.2.2.2.2.2.2.1
  have hLift := lift_prob_tables_to_cert cert hpHdr hv.1 hpSortsSz hpSymsSz hpNodesSz
    hp.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2.2.1
  rcases resolveSortTable?_of_rawSortTableOk (bs := cert) c.sortsX.toList pSorts 0
    (fun i hi => by
      rw [Array.length_toList, hcsz.1, hcHdr] at hi; rw [Nat.zero_add, hpSortsSz, hpHdr]
      have h1 := hv.2.2.2.2.2.1 i hi; rw [hcb.1] at h1; exact h1)
    (fun i hi => by
      rw [Nat.zero_add, Array.getElem_toList]; exact hwSortX i (Array.length_toList ▸ hi)) with
    ⟨allSorts, hallSortsRes, hallSortsSz, hallSortsPre, hallSortsPost⟩
  rw [Array.length_toList, hcsz.1, hpSortsSz] at hallSortsSz
  have hallSortsM : SortsMatchRaw in0 cert p.header.nSorts.toNat allSorts := by
    intro sid hsid
    by_cases hlt : sid < p.header.nSorts.toNat
    · have hltP : sid < pSorts.size := hpSortsSz.symm ▸ hlt
      rcases hLift.1 sid hltP with ⟨s, hsGetP, hsPack⟩
      exact ⟨s, (hallSortsPre sid hltP).trans hsGetP, hsPack⟩
    · have hge := Nat.le_of_not_lt hlt
      rcases hallSortsPost (sid - p.header.nSorts.toNat)
        (Array.length_toList.symm ▸ hcsz.1.symm ▸
          Nat.sub_lt_left_of_lt_add hge (hallSortsSz ▸ hsid)) with ⟨s, hsGet, hsPack⟩
      rw [hpSortsSz, Nat.add_sub_cancel' hge] at hsGet; rw [Nat.zero_add] at hsPack
      exact ⟨s, hsGet, by unfold rawSortPack rawSortRec; rw [ite_eq_right hlt]; exact hsPack⟩
  rcases resolveSymTable?_of_rawSymTableOk (bs := cert) (localPool := c.poolX)
    (sorts := allSorts) c.header.layout.symXOff (c.header.layout.poolXOff / 4) hwPoolX
    c.symsX.toList pSyms 0
    (fun i hi => by
      rw [Array.length_toList, hcsz.2.1, hcHdr] at hi
      rw [Nat.zero_add, hcsz.2.2.2.1, hallSortsSz, hpSymsSz, hcHdr, hpHdr]
      exact hv.2.2.2.2.2.2.1 i hi)
    (fun i hi => by
      rw [Nat.zero_add, Array.getElem_toList]; exact hwSymX i (Array.length_toList ▸ hi)) with
    ⟨allSyms, hallSymsRes, hallSymsSz, hallSymsPre, hallSymsPost⟩
  rw [Array.length_toList, hcsz.2.1, hpSymsSz] at hallSymsSz
  have hsymXOffEq : c.header.layout.symXOff = 64 + 16 * c.header.nSortsX.toNat := by
    rw [hcHdr, hcb.2.1]
  have hallSymsM : SymsMatchRaw in0 cert p.header.nSorts.toNat allSyms := by
    intro symId hsymId
    by_cases hlt : symId < p.header.nSyms.toNat
    · have hltP : symId < pSyms.size := hpSymsSz.symm ▸ hlt
      rcases hLift.2.1 symId hltP with ⟨entry, heGetP, hkind, hlen, hret, hdom⟩
      exact ⟨entry, (hallSymsPre symId hltP).trans heGetP, hkind, hlen, hret, hdom⟩
    · have hge := Nat.le_of_not_lt hlt
      have hnotLtH : ¬ symId < (probHdrAt in0).toWire.nSyms.toNat := hpHdr ▸ hlt
      rcases hallSymsPost (symId - p.header.nSyms.toNat)
        (Array.length_toList.symm ▸ hcsz.2.1.symm ▸
          Nat.sub_lt_left_of_lt_add hge (hallSymsSz ▸ hsymId)) with
        ⟨entry, heGet, heKind, heLen, heRet, heDom⟩
      rw [hpSymsSz, Nat.add_sub_cancel' hge] at heGet; rw [Nat.zero_add] at heLen heRet heDom
      exact symEntry_matchRaw hallSortsM heGet heKind
        (by unfold rawSymRec; dsimp only
            rw [ite_eq_right hnotLtH, hsymXOffEq, hcHdr, hpHdr, add_mul16_add])
        (by unfold rawSymPoolSlice; dsimp only; rw [ite_eq_right hnotLtH, hcHdr])
        heLen heRet heDom
  have hnodeXOffEq : c.header.layout.nodeXOff =
      64 + 16 * (c.header.nSortsX.toNat + c.header.nSymsX.toNat) := by rw [hcHdr, hcb.2.2.1]
  rcases validateNodeTable?_of_raw (isCert := true) (in0 := in0) (cert := cert)
    (localPool := c.poolX) (localLits := c.litsX) (sorts := allSorts) (syms := allSyms)
    (by unfold rawLocalPoolLit; rw [ite_eq_left rfl, ← hcHdr])
    (by dsimp only [rawSortBound]; rw [ite_eq_left rfl, hallSortsSz, hpHdr, hcHdr])
    (by dsimp only [rawSymBound]; rw [ite_eq_left rfl, hallSymsSz, hpHdr, hcHdr])
    (hpHdr ▸ hallSortsM) (hpHdr ▸ hallSymsM) hcsz.2.2.2.1 hcsz.2.2.2.2 hwPoolX hwLitX
    c.nodesX.toList pNodes hLift.2.2
    (fun i _ => by rw [ite_eq_left rfl, hpNodesSz, hpHdr]; exact Nat.le_add_right _ _)
    (fun i hi => by
      rw [Array.getElem_toList]; rw [Array.length_toList] at hi
      have hnotLt : ¬ pNodes.size + i < (probHdrAt in0).toWire.nNodes.toNat :=
        Nat.not_lt.mpr (by rw [hpNodesSz, hpHdr]; exact Nat.le_add_right _ _)
      have hnr : rawNodeRec in0 cert (pNodes.size + i) =
          nodeRecAt cert (c.header.layout.nodeXOff + 16 * i) := by
        unfold rawNodeRec; dsimp only
        rw [ite_eq_right hnotLt, hnodeXOffEq, hcHdr, hpNodesSz, hpHdr,
          Nat.add_sub_cancel_left, add_mul16_add]
      rw [hnr]; exact hwNodeX i hi)
    (fun i hi => by
      rw [Array.length_toList, hcsz.2.2.1, hcHdr] at hi
      have h1 := hv.2.2.2.2.2.2.2 i hi
      rw [ite_eq_left rfl, ← hpHdr, ← hpNodesSz] at h1; exact h1)
    with ⟨allNodes, hallNodesRes, hallNodesSz, hallNodesM, hcNb⟩
  rw [Array.length_toList, hcsz.2.2.1, hpNodesSz] at hallNodesSz
  have hcFun := all_funSym_of_raw (hcHdr ▸ hcsz.2.1) hv.2.2.2.2.2.2.1 (hcHdr ▸ hwSymX)
  have hqf : ({ prob := p, cert := c } : DagView).QuantifierFree := by
    unfold DagView.QuantifierFree DagView.isQuantifierFreeB
    dsimp only; rw [hp.2.2.2.2.2.2.2.2.2.2.1, hcNb]; rfl
  exact ⟨p, rom, c, allSorts, allSyms, allNodes, hp.1, hdc, prob_wf_of_validateTables? hp.2.2.2.1,
    dagView_validateTables?_eq_some hcWf hp.2.2.2.1 hallSortsRes hallSymsRes hallNodesRes,
    strictBinders_of_all_funSym { prob := p, cert := c } hp.2.2.2.2.2.2.2.2.2.2.2 hcFun, hqf,
    hallNodesSz, fun nid hn => (hallNodesM nid hn).1⟩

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
        phase1SortPack allNodes[nid].sort = some (rawNodeSpack in0 cert nid)) :=
  certTablesValid_bridge_core hv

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
  rcases certTablesValid_bridge_core hv with ⟨p', rom', c', s', sy', n', hc⟩
  rcases Prod.mk.inj (Option.some.inj (hc.1.symm.trans hsp)) with ⟨rfl, rfl⟩
  obtain rfl := Option.some.inj (hc.2.1.symm.trans hdc)
  rcases Prod.mk.inj (Option.some.inj (hc.2.2.2.1.symm.trans hvt)) with ⟨rfl, h2⟩
  rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
  exact ⟨hc.2.2.2.2.2.2.1, fun nid hn => phase1SortPack_eq_bool_iff (hc.2.2.2.2.2.2.2 nid hn)⟩

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate
