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
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.NodeSym
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.DecodeBridge
import LeanQbe.T.Logic.BvBits

/-!
# Phase-1 Sort-Pack, Table Resolution, & Operator Typing Bridges (`TypingTables`)

Pure `<= std3` helpers connecting C0 `rawSortPack`, `RawSortTableOk`, `RawSymTableOk`,
literal/pool extractors, and `RawOp{Core,Int,BvSimple,BvIdx}Ok` to `Wire.Wf`
(`resolveSortTable?`, `resolveSymTable?`, `checkOpTypingB`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate

open LeanQbe.T.BvBits
open LeanQbe.T.FC.BytesU32
open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Cpc.Dag
open LeanQbe.T.Examples.Cpc.CheckCore.Src
open LeanQbe.T.Examples.Cpc.CheckCore.Spec LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs

private theorem add_one_add (a i : Nat) : a + 1 + i = a + (i + 1) := by
  rw [Nat.add_assoc, Nat.add_comm 1 i]

private theorem add_add_one (a b j : Nat) : a + (b + 1) + j = a + b + (j + 1) := by
  rw [← Nat.add_assoc a b 1, add_one_add]

private theorem bv64_ofNat_eq_setWidth (x : BitVec 32) :
    BitVec.ofNat 64 x.toNat = BitVec.setWidth 64 x :=
  BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, BitVec.toNat_setWidth])

private def OpTyped (acc : Array ValidNodeInfo) (cs : List Nat) (n : Nat)
    (ds : SmtSort) : Prop :=
  ∃ nodeOp : NodeOp,
    NodeOp.ofUInt16? (UInt16.ofNat n) = some nodeOp ∧
    isNonOpNodeTag nodeOp = false ∧ isBinderNodeOp nodeOp = false ∧
    checkOpTypingB acc nodeOp cs ds = true

private theorem opRange_typed {acc : Array ValidNodeInfo} {cs : List Nat} {ds : SmtSort}
    {lo hi n : Nat} (hlo : lo ≤ n) (hhi : n ≤ hi)
    (h : ∀ k < hi - lo + 1, OpTyped acc cs (lo + k) ds) : OpTyped acc cs n ds :=
  Nat.add_sub_cancel' hlo ▸ h (n - lo) (Nat.lt_succ_of_le (Nat.sub_le_sub_right hhi lo))

/-! ## 1. `phase1SortPack` Injectivity & Characterization -/

@[expose] public def phase1SortPack : SmtSort → Option (BitVec 64)
  | .bool     => some 0#64
  | .int      => some 0x0000000100000000#64
  | .real     => some 0x0000000200000000#64
  | .bv w     =>
    if 1 ≤ w ∧ w < maxBvWidth then
      some ((3#64 <<< 32) ||| BitVec.ofNat 64 w)
    else
      none
  | .usort id =>
    if id < 2 ^ 32 then
      some ((5#64 <<< 32) ||| BitVec.ofNat 64 id)
    else
      none
  | .dt id =>
    if id < 2 ^ 32 then
      some ((9#64 <<< 32) ||| BitVec.ofNat 64 id)
    else
      none
  | _ => none

private theorem pack32_hi_lo (tag : BitVec 32) {w : Nat} (hw : w < 2 ^ 32) :
    ((BitVec.setWidth 64 tag <<< 32) ||| BitVec.ofNat 64 w) >>> 32 = BitVec.setWidth 64 tag ∧
    (BitVec.setWidth 32 ((BitVec.setWidth 64 tag <<< 32) ||| BitVec.ofNat 64 w)).toNat = w := by
  have heq : BitVec.ofNat 64 w = BitVec.setWidth 64 (BitVec.ofNat 32 w) :=
    BitVec.eq_of_toNat_eq (by
      rw [bv_toNat_ofNat_lt (Nat.lt_trans hw (by decide)),
          bv_toNat_setWidth_of_le _ (by decide), bv_toNat_ofNat_lt hw])
  rw [heq, bv64_pack_hi32, bv64_pack_lo32, bv_toNat_ofNat_lt hw]
  exact ⟨rfl, rfl⟩

public theorem phase1SortPack_tag_lo {s : SmtSort} {sp : BitVec 64}
    (h : phase1SortPack s = some sp) :
    (s = .bool ∧ sp = 0#64 ∧ (sp >>> 32) = 0#64) ∨
    (s = .int ∧ sp = 0x0000000100000000#64 ∧ (sp >>> 32) = 1#64) ∨
    (s = .real ∧ sp = 0x0000000200000000#64 ∧ (sp >>> 32) = 2#64) ∨
    (∃ w, 1 ≤ w ∧ w < maxBvWidth ∧ s = .bv w ∧
      sp = (3#64 <<< 32) ||| BitVec.ofNat 64 w ∧
      (sp >>> 32) = 3#64 ∧ (BitVec.setWidth 32 sp).toNat = w) ∨
    (∃ id, id < 2 ^ 32 ∧ s = .usort id ∧
      sp = (5#64 <<< 32) ||| BitVec.ofNat 64 id ∧
      (sp >>> 32) = 5#64 ∧ (BitVec.setWidth 32 sp).toNat = id) ∨
    (∃ id, id < 2 ^ 32 ∧ s = .dt id ∧
      sp = (9#64 <<< 32) ||| BitVec.ofNat 64 id ∧
      (sp >>> 32) = 9#64 ∧ (BitVec.setWidth 32 sp).toNat = id) := by
  cases s with
  | bool => cases h; exact Or.inl ⟨rfl, rfl, rfl⟩
  | int => cases h; exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
  | real => cases h; exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
  | bv w =>
    dsimp only [phase1SortPack] at h
    rcases Wire.ite_some_elim h with ⟨hcond, rfl⟩
    rcases pack32_hi_lo 3#32 (Nat.lt_trans hcond.2 (by decide)) with ⟨hhi, hlo⟩
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨w, hcond.1, hcond.2, rfl, rfl, hhi, hlo⟩)))
  | usort id =>
    dsimp only [phase1SortPack] at h
    rcases Wire.ite_some_elim h with ⟨hcond, rfl⟩
    rcases pack32_hi_lo 5#32 hcond with ⟨hhi, hlo⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨id, hcond, rfl, rfl, hhi, hlo⟩))))
  | dt id =>
    dsimp only [phase1SortPack] at h
    rcases Wire.ite_some_elim h with ⟨hcond, rfl⟩
    rcases pack32_hi_lo 9#32 hcond with ⟨hhi, hlo⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨id, hcond, rfl, rfl, hhi, hlo⟩))))
  | array _ _ | seq _ | char | regLan => cases h

private def decodePhase1Sort (sp : BitVec 64) : SmtSort :=
  let tag := sp >>> 32
  let lo := (BitVec.setWidth 32 sp).toNat
  if tag = 0#64 then .bool else if tag = 1#64 then .int
  else if tag = 2#64 then .real else if tag = 3#64 then .bv lo
  else if tag = 5#64 then .usort lo else .dt lo

private theorem decodePhase1Sort_eq {s : SmtSort} {sp : BitVec 64}
    (h : phase1SortPack s = some sp) : decodePhase1Sort sp = s := by
  rcases phase1SortPack_tag_lo h with
    ⟨rfl, _, ht⟩ | ⟨rfl, _, ht⟩ | ⟨rfl, _, ht⟩ | ⟨_, _, _, rfl, _, ht, hl⟩ |
    ⟨_, _, rfl, _, ht, hl⟩ | ⟨_, _, rfl, _, ht, hl⟩ <;>
    first | (dsimp only [decodePhase1Sort]; rw [ht]; rfl)
          | (dsimp only [decodePhase1Sort]; rw [ht, hl]; rfl)

public theorem phase1SortPack_inj {s1 s2 : SmtSort} {sp : BitVec 64}
    (h1 : phase1SortPack s1 = some sp) (h2 : phase1SortPack s2 = some sp) :
    s1 = s2 :=
  (decodePhase1Sort_eq h1).symm.trans (decodePhase1Sort_eq h2)

private theorem phase1SortPack_eq_iff {s s0 : SmtSort} {sp sp0 : BitVec 64}
    (h : phase1SortPack s = some sp) (h0 : phase1SortPack s0 = some sp0) :
    sp = sp0 ↔ s = s0 :=
  ⟨fun hsp => phase1SortPack_inj h (hsp ▸ h0), fun hs => Option.some.inj ((hs ▸ h).symm.trans h0)⟩

public theorem phase1SortPack_eq_bool_iff {s : SmtSort} {sp : BitVec 64}
    (h : phase1SortPack s = some sp) :
    sp = 0#64 ↔ s = .bool :=
  phase1SortPack_eq_iff h rfl

public theorem phase1SortPack_eq_int_iff {s : SmtSort} {sp : BitVec 64}
    (h : phase1SortPack s = some sp) :
    sp = 0x0000000100000000#64 ↔ s = .int :=
  phase1SortPack_eq_iff h rfl

public theorem phase1SortPack_eq_real_iff {s : SmtSort} {sp : BitVec 64}
    (h : phase1SortPack s = some sp) :
    sp = 0x0000000200000000#64 ↔ s = .real :=
  phase1SortPack_eq_iff h rfl

public theorem phase1SortPack_bv_tag_iff {s : SmtSort} {sp : BitVec 64}
    (h : phase1SortPack s = some sp) :
    (sp >>> 32) = 3#64 ↔
      ∃ w, 1 ≤ w ∧ w < maxBvWidth ∧ s = .bv w ∧
        (BitVec.setWidth 32 sp).toNat = w ∧
        sp = (3#64 <<< 32) ||| BitVec.ofNat 64 w := by
  constructor
  · intro htag
    rcases phase1SortPack_tag_lo h with
      ⟨_, _, ht⟩ | ⟨_, _, ht⟩ | ⟨_, _, ht⟩ | ⟨w, h1, h2, hs, hsp, _, hlo⟩ |
      ⟨_, _, _, _, ht, _⟩ | ⟨_, _, _, _, ht, _⟩ <;>
      first | exact ⟨w, h1, h2, hs, hlo, hsp⟩ | (rw [htag] at ht; exact absurd ht (by decide))
  · rintro ⟨w, _, hwM, _, _, rfl⟩
    exact (pack32_hi_lo 3#32 (Nat.lt_trans hwM (by decide))).1

public theorem phase1SortPack_dt_tag_iff {s : SmtSort} {sp : BitVec 64}
    (h : phase1SortPack s = some sp) :
    (sp >>> 32) = 9#64 ↔
      ∃ d, d < 2 ^ 32 ∧ s = .dt d ∧
        (BitVec.setWidth 32 sp).toNat = d ∧
        sp = (9#64 <<< 32) ||| BitVec.ofNat 64 d := by
  constructor
  · intro htag
    rcases phase1SortPack_tag_lo h with
      ⟨_, _, ht⟩ | ⟨_, _, ht⟩ | ⟨_, _, ht⟩ | ⟨_, _, _, _, _, ht, _⟩ |
      ⟨_, _, _, _, ht, _⟩ | ⟨d, hd, hs, hsp, _, hlo⟩ <;>
      first | exact ⟨d, hd, hs, hlo, hsp⟩ | (rw [htag] at ht; exact absurd ht (by decide))
  · rintro ⟨d, hd, _, _, rfl⟩
    exact (pack32_hi_lo 9#32 hd).1

private theorem phase1SortPack_mkBv {w : Nat} (hw1 : 1 ≤ w) (hwM : w < maxBvWidth) :
    phase1SortPack (.bv w) = some ((3#64 <<< 32) ||| BitVec.ofNat 64 w) := by
  dsimp only [phase1SortPack]; rw [ite_eq_left ⟨hw1, hwM⟩]

/-! ## 2. Sort Table Resolution Bridge (`resolveSortTable?`) -/

private theorem resolveSortRec?_of_rawOneSortOk {acc : Array SmtSort} {sr : CpcSortRec}
    {r : SortRec} (hwire : sr.toWire? = some r) (hok : RawOneSortOk sr acc.size) :
    ∃ s : SmtSort,
      resolveSortRec? acc r = some s ∧
      phase1SortPack s =
        some ((BitVec.setWidth 64 sr.kind <<< 32) ||| BitVec.setWidth 64 sr.a) := by
  rcases CpcSortRec.toWire?_of_rawOneSortOk hok with ⟨r', hr', hself, hb0, hcases⟩
  rw [hwire] at hr'; cases hr'
  rcases r with ⟨rself, rkind, ra, rb⟩; dsimp only at hself hb0 hcases
  have hnf : ¬ ((rself.toNat != acc.size) = true) := by
    rw [bne_eq_false_iff_eq.mpr hself]; exact Bool.false_ne_true
  rcases hcases with
    ⟨hkR, haR, hkS, haS⟩ | ⟨hkR, haR, hkS, haS⟩ | ⟨hkR, haR, hw1, hwM, hkS⟩ | ⟨hkR, haR, hkS⟩
  · subst hkR
    exact ⟨.bool, by dsimp only [resolveSortRec?]; rw [ite_eq_right hnf, haR, hb0]; rfl,
      by rw [hkS, haS]; rfl⟩
  · subst hkR
    exact ⟨.int, by dsimp only [resolveSortRec?]; rw [ite_eq_right hnf, haR, hb0]; rfl,
      by rw [hkS, haS]; rfl⟩
  · subst hkR
    refine ⟨.bv sr.a.toNat, ?_,
      by rw [phase1SortPack_mkBv hw1 hwM, hkS, bv64_ofNat_eq_setWidth]; rfl⟩
    have haNat : ra.toNat = sr.a.toNat := by rw [haR]; rfl
    dsimp only [resolveSortRec?]; rw [ite_eq_right hnf, hb0, haNat, decide_eq_true hw1,
      decide_eq_true hwM]; rfl
  · subst hkR
    refine ⟨.usort sr.a.toNat, ?_, by
      dsimp only [phase1SortPack]; rw [ite_eq_left sr.a.isLt, hkS, bv64_ofNat_eq_setWidth]; rfl⟩
    have haNat : ra.toNat = sr.a.toNat := by rw [haR]; rfl
    dsimp only [resolveSortRec?]; rw [ite_eq_right hnf, hb0, haNat]; rfl

public theorem resolveSortTable?_of_rawSortTableOk {bs : List UInt8}
    (rs : List SortRec) (initSorts : Array SmtSort) (baseIdx : Nat)
    (hraw : ∀ i < rs.length, RawOneSortOk (sortRecAt bs (64 + 16 * (baseIdx + i)))
      (initSorts.size + i))
    (hwire : ∀ i (hi : i < rs.length),
      (sortRecAt bs (64 + 16 * (baseIdx + i))).toWire? = some rs[i]) :
    ∃ outSorts : Array SmtSort,
      resolveSortTable? rs initSorts = some outSorts ∧
      outSorts.size = initSorts.size + rs.length ∧
      (∀ i < initSorts.size, outSorts[i]? = initSorts[i]?) ∧
      (∀ i < rs.length,
        let sr := sortRecAt bs (64 + 16 * (baseIdx + i))
        ∃ s, outSorts[initSorts.size + i]? = some s ∧
          phase1SortPack s =
            some ((BitVec.setWidth 64 sr.kind <<< 32) ||| BitVec.setWidth 64 sr.a)) := by
  induction rs generalizing initSorts baseIdx with
  | nil =>
    exact ⟨initSorts, rfl, (Nat.add_zero _).symm, fun _ _ => rfl,
      fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | cons r rs ih =>
    have h0ok := hraw 0 (Nat.zero_lt_succ _)
    have h0w := hwire 0 (Nat.zero_lt_succ _)
    rw [Nat.add_zero, Nat.add_zero] at h0ok
    rw [Nat.add_zero, List.getElem_cons_zero] at h0w
    rcases resolveSortRec?_of_rawOneSortOk h0w h0ok with ⟨s, hsRes, hsPack⟩
    dsimp only [resolveSortTable?]; rw [hsRes]
    rcases ih (initSorts.push s) (baseIdx + 1)
      (fun i hi => by
        rw [Array.size_push, add_one_add baseIdx i, add_one_add initSorts.size i]
        exact hraw (i + 1) (Nat.succ_lt_succ hi))
      (fun i hi => by rw [add_one_add baseIdx i]; exact hwire (i + 1) (Nat.succ_lt_succ hi)) with
      ⟨outSorts, hout, hsz, hpre, hpost⟩
    rw [Array.size_push] at hsz
    refine ⟨outSorts, hout, hsz.trans (add_one_add initSorts.size rs.length), ?_, ?_⟩
    · intro i hi
      have hiPush : i < (initSorts.push s).size := (Array.size_push s).symm ▸ Nat.lt_succ_of_lt hi
      rw [hpre i hiPush, Array.getElem?_eq_getElem hiPush, Array.getElem?_eq_getElem hi,
        Array.getElem_push_lt hi]
    · intro i hi
      cases i with
      | zero =>
        rw [Nat.add_zero, Nat.add_zero]
        have hiPush : initSorts.size < (initSorts.push s).size :=
          (Array.size_push s).symm ▸ Nat.lt_succ_self _
        exact ⟨s, by rw [hpre _ hiPush, Array.getElem?_eq_getElem hiPush, Array.getElem_push_eq],
          hsPack⟩
      | succ j =>
        rcases hpost j (Nat.lt_of_succ_lt_succ hi) with ⟨sj, hsjGet, hsjPack⟩
        rw [Array.size_push, add_one_add initSorts.size j] at hsjGet
        rw [add_one_add baseIdx j] at hsjPack
        exact ⟨sj, hsjGet, hsjPack⟩

/-! ## 3. Symbol Table Resolution Bridge (`resolvePoolSorts?`, `resolveSymTable?`) -/

private theorem resolvePoolSorts?_of_rawPoolLt {bs : List UInt8}
    {localPool : Array UInt32} {sorts : Array SmtSort}
    (poolWordOff : Nat)
    (hpool : ∀ i (hi : i < localPool.size),
      localPool[i] = UInt32.ofNat (u32AtBytes bs (poolWordOff + i))) :
    ∀ (cnt off : Nat),
      off + cnt ≤ localPool.size →
      RawPoolLt bs (poolWordOff + off) cnt sorts.size →
      resolvePoolSorts? localPool sorts off cnt =
        some ((List.range cnt).map fun j =>
          let sid := u32AtBytes bs (poolWordOff + off + j)
          if h : sid < sorts.size then sorts[sid] else .bool) := by
  intro cnt; induction cnt with
  | zero => intro _ _ _; rfl
  | succ cnt ih =>
    intro off hbnd hplt
    have hoffLt : off < localPool.size :=
      Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.zero_lt_succ cnt)) hbnd
    have h0 := hplt 0 (Nat.zero_lt_succ _); rw [Nat.add_zero] at h0
    have hsidNat : localPool[off].toNat = u32AtBytes bs (poolWordOff + off) := by
      rw [hpool off hoffLt, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (u32AtBytes_lt _ _)]
    have hsidLt : localPool[off].toNat < sorts.size := hsidNat ▸ h0
    dsimp only [resolvePoolSorts?]
    rw [dite_eq_left hoffLt, dite_eq_left hsidLt,
      ih (off + 1) ((add_one_add off cnt).symm ▸ hbnd)
        (fun j hj => by rw [add_add_one]; exact hplt (j + 1) (Nat.succ_lt_succ hj))]
    dsimp only; congr 1
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    · rw [dite_eq_left (c := u32AtBytes bs (poolWordOff + off + 0) < sorts.size) h0]; congr 1
    · apply List.map_congr_left; intro j _; dsimp only [Function.comp]; rw [add_add_one]

private theorem resolveSymRec?_of_rawOneSymOk {bs : List UInt8}
    {localPool : Array UInt32} {sorts : Array SmtSort}
    {initSyms : Array (SymKind × FunSig)} {r : SymRec} {yr0 : CpcSymRec}
    (poolWordOff : Nat)
    (hpool : ∀ i (hi : i < localPool.size),
      localPool[i] = UInt32.ofNat (u32AtBytes bs (poolWordOff + i)))
    (hrEq : r = ⟨UInt32.ofBitVec yr0.self_id, .funSym,
      (UInt32.ofBitVec yr0.kind_arity) >>> 8, UInt32.ofBitVec yr0.ret_sort,
      UInt32.ofBitVec yr0.arg_pool_off⟩)
    (hself : yr0.self_id.toNat = initSyms.size) (hretLt : yr0.ret_sort.toNat < sorts.size)
    (hpoolBnd : yr0.arg_pool_off.toNat + (yr0.kind_arity >>> 8).toNat ≤ localPool.size)
    (hplt : RawPoolLt bs (poolWordOff + yr0.arg_pool_off.toNat)
      (yr0.kind_arity >>> 8).toNat sorts.size) :
    resolveSymRec? localPool sorts initSyms r =
      some (.funSym,
        { args := (List.range (yr0.kind_arity >>> 8).toNat).map fun j =>
            let sid := u32AtBytes bs (poolWordOff + yr0.arg_pool_off.toNat + j)
            if h : sid < sorts.size then sorts[sid] else .bool
          ret := sorts[yr0.ret_sort.toNat]'hretLt }) := by
  subst hrEq
  have harVal : SymRec.arityValid ((UInt32.ofBitVec yr0.kind_arity) >>> 8) = true := by
    dsimp only [SymRec.arityValid]; rw [decide_eq_true_eq]
    change (yr0.kind_arity >>> 8).toNat < 16777216
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    exact Nat.div_lt_of_lt_mul yr0.kind_arity.isLt
  have hselfF : ((UInt32.ofBitVec yr0.self_id).toNat != initSyms.size) = false :=
    bne_eq_false_iff_eq.mpr hself
  have hkF : (!((SymKind.funSym == .funSym) ||
      (SymKind.funSym == .varSym && ((UInt32.ofBitVec yr0.kind_arity) >>> 8) == 0))) = false := rfl
  have hretLt' : (UInt32.ofBitVec yr0.ret_sort).toNat < sorts.size := hretLt
  have hpoolBnd' : (UInt32.ofBitVec yr0.arg_pool_off).toNat +
      ((UInt32.ofBitVec yr0.kind_arity) >>> 8).toNat ≤ localPool.size := hpoolBnd
  have hps' : resolvePoolSorts? localPool sorts (UInt32.ofBitVec yr0.arg_pool_off).toNat
      ((UInt32.ofBitVec yr0.kind_arity) >>> 8).toNat = _ :=
    resolvePoolSorts?_of_rawPoolLt (sorts := sorts) poolWordOff hpool
      (yr0.kind_arity >>> 8).toNat yr0.arg_pool_off.toNat hpoolBnd hplt
  dsimp only [resolveSymRec?]
  rw [hselfF, harVal, Bool.not_true, Bool.false_or, ite_eq_right Bool.false_ne_true,
    hkF, ite_eq_right Bool.false_ne_true, dite_eq_left hretLt', ite_eq_left hpoolBnd', hps']; rfl

public theorem resolveSymTable?_of_rawSymTableOk {bs : List UInt8}
    {localPool : Array UInt32} {sorts : Array SmtSort}
    (symOff poolWordOff : Nat)
    (hpool : ∀ i (hi : i < localPool.size),
      localPool[i] = UInt32.ofNat (u32AtBytes bs (poolWordOff + i)))
    (rs : List SymRec) (initSyms : Array (SymKind × FunSig)) (baseIdx : Nat)
    (hraw : ∀ i < rs.length,
      RawOneSymOk bs poolWordOff localPool.size sorts.size (initSyms.size + i)
        (symRecAt bs (symOff + 16 * (baseIdx + i))))
    (hwire : ∀ i (hi : i < rs.length),
      (symRecAt bs (symOff + 16 * (baseIdx + i))).toWire? = some rs[i]) :
    ∃ outSyms : Array (SymKind × FunSig),
      resolveSymTable? localPool sorts rs initSyms = some outSyms ∧
      outSyms.size = initSyms.size + rs.length ∧
      (∀ i < initSyms.size, outSyms[i]? = initSyms[i]?) ∧
      (∀ i < rs.length,
        let yr := symRecAt bs (symOff + 16 * (baseIdx + i))
        let arity := (yr.kind_arity >>> 8).toNat
        ∃ entry, outSyms[initSyms.size + i]? = some entry ∧
          entry.1 = .funSym ∧
          entry.2.args.length = arity ∧
          sorts[yr.ret_sort.toNat]? = some entry.2.ret ∧
          (∀ j < arity,
            let domSid := u32AtBytes bs (poolWordOff + yr.arg_pool_off.toNat + j)
            ∃ domS, sorts[domSid]? = some domS ∧ entry.2.args[j]? = some domS)) := by
  induction rs generalizing initSyms baseIdx with
  | nil =>
    exact ⟨initSyms, rfl, (Nat.add_zero _).symm, fun _ _ => rfl,
      fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | cons r rs ih =>
    have h0ok := hraw 0 (Nat.zero_lt_succ _)
    have h0w := hwire 0 (Nat.zero_lt_succ _)
    rw [Nat.add_zero, Nat.add_zero] at h0ok
    rw [Nat.add_zero, List.getElem_cons_zero] at h0w
    have hwEq := CpcSymRec.toWire?_of_rawOneSymOk h0ok
    rw [h0w] at hwEq
    rcases h0ok with ⟨hself, _, hretLt, hpoolBnd, hplt⟩
    let yr0 := symRecAt bs (symOff + 16 * baseIdx)
    dsimp only [resolveSymTable?]
    rw [resolveSymRec?_of_rawOneSymOk (yr0 := yr0) poolWordOff hpool
      (Option.some.inj hwEq) hself hretLt hpoolBnd hplt]
    let e0 : SymKind × FunSig :=
      (.funSym,
        { args := (List.range (yr0.kind_arity >>> 8).toNat).map fun j =>
            let sid := u32AtBytes bs (poolWordOff + yr0.arg_pool_off.toNat + j)
            if h : sid < sorts.size then sorts[sid] else .bool
          ret := sorts[yr0.ret_sort.toNat]'hretLt })
    rcases ih (initSyms.push e0) (baseIdx + 1)
      (fun i hi => by
        rw [Array.size_push, add_one_add baseIdx i, add_one_add initSyms.size i]
        exact hraw (i + 1) (Nat.succ_lt_succ hi))
      (fun i hi => by rw [add_one_add baseIdx i]; exact hwire (i + 1) (Nat.succ_lt_succ hi)) with
      ⟨outSyms, hout, hsz, hpre, hpost⟩
    rw [Array.size_push] at hsz
    refine ⟨outSyms, hout, hsz.trans (add_one_add initSyms.size rs.length), ?_, ?_⟩
    · intro i hi
      have hiPush : i < (initSyms.push e0).size := (Array.size_push e0).symm ▸ Nat.lt_succ_of_lt hi
      rw [hpre i hiPush, Array.getElem?_eq_getElem hiPush, Array.getElem?_eq_getElem hi,
        Array.getElem_push_lt hi]
    · intro i hi
      cases i with
      | zero =>
        rw [Nat.add_zero, Nat.add_zero]
        have hiPush : initSyms.size < (initSyms.push e0).size :=
          (Array.size_push e0).symm ▸ Nat.lt_succ_self _
        refine ⟨e0, ?_, rfl, ?_, Array.getElem?_eq_getElem hretLt, ?_⟩
        · rw [hpre initSyms.size hiPush, Array.getElem?_eq_getElem hiPush, Array.getElem_push_eq]
        · dsimp only [e0]; rw [List.length_map, List.length_range]
        · intro j hj
          have hdomLt := hplt j hj
          refine ⟨sorts[u32AtBytes bs (poolWordOff + yr0.arg_pool_off.toNat + j)]'hdomLt,
            Array.getElem?_eq_getElem hdomLt, ?_⟩
          dsimp only [e0]
          rw [List.getElem?_map, List.getElem?_range hj, Option.map_some, dite_eq_left hdomLt]
      | succ j =>
        rcases hpost j (Nat.lt_of_succ_lt_succ hi) with
          ⟨ej, hejGet, hejKind, hejLen, hejRet, hejDom⟩
        rw [Array.size_push, add_one_add initSyms.size j] at hejGet
        rw [add_one_add baseIdx j] at hejLen hejRet hejDom
        exact ⟨ej, hejGet, hejKind, hejLen, hejRet, hejDom⟩

/-! ## 4. Pool/Literal Extractors & `checkOpTypingB` Helpers -/

public theorem allEqSort_eq_true_iff (s0 : SmtSort) :
    ∀ (ss : List SmtSort), allEqSort s0 ss = true ↔ ∀ s ∈ ss, s = s0
  | [] => ⟨fun _ _ h => absurd h List.not_mem_nil, fun _ => rfl⟩
  | s :: ss => by
    dsimp only [allEqSort]
    rw [Bool.and_eq_true, beq_iff_eq, allEqSort_eq_true_iff s0 ss]
    exact ⟨fun ⟨h1, h2⟩ s' hs => (List.mem_cons.mp hs).elim (fun h => h ▸ h1) (h2 s'),
      fun h => ⟨h s (List.mem_cons_self ..), fun s' hs => h s' (List.mem_cons_of_mem s hs)⟩⟩

private theorem sumBvWidths_loop_map (acc : Nat) :
    ∀ (ws : List Nat),
      sumBvWidths?.loop acc (ws.map SmtSort.bv) = some (acc + ws.sum)
  | [] => by dsimp only [List.map, sumBvWidths?.loop]; rw [List.sum_nil, Nat.add_zero]
  | w :: ws => by
    dsimp only [List.map, sumBvWidths?.loop]
    rw [sumBvWidths_loop_map (acc + w) ws, List.sum_cons, Nat.add_assoc]

public theorem sumBvWidths?_map_bv (w0 : Nat) (ws : List Nat) :
    sumBvWidths? ((w0 :: ws).map SmtSort.bv) = some (w0 :: ws).sum := by
  dsimp only [sumBvWidths?, List.map]
  rw [sumBvWidths_loop_map w0 ws, List.sum_cons]

public theorem nonZeroTopLimbB_eq_getLast :
    ∀ (ls : List UInt64),
      nonZeroTopLimbB ls =
        match ls.getLast? with
        | none => true
        | some top => top != 0
  | [] => rfl
  | [_] => rfl
  | _ :: y :: zs => nonZeroTopLimbB_eq_getLast (y :: zs)

public theorem extractLitLimbs?_of_raw {bs : List UInt8} {localLits : Array UInt64}
    (litOff : Nat)
    (hlits : ∀ i (hi : i < localLits.size),
      localLits[i] = UInt64.ofBitVec (u64AtByteOff bs litOff i))
    (off cnt : Nat) (hbnd : off + cnt ≤ localLits.size) :
    extractLitLimbs? localLits off cnt =
      some ((List.range cnt).map fun j => UInt64.ofBitVec (u64AtByteOff bs litOff (off + j))) := by
  let ls := (List.range cnt).map fun j => UInt64.ofBitVec (u64AtByteOff bs litOff (off + j))
  show extractLitLimbs? localLits off cnt = some ls
  have hlen : cnt = ls.length := by dsimp only [ls]; rw [List.length_map, List.length_range]
  rw [hlen]
  apply extractLitLimbs?_of_getElem
  intro j hj
  dsimp only [ls] at hj
  rw [List.length_map, List.length_range] at hj
  have hoffLt : off + j < localLits.size := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj off) hbnd
  rw [Array.getElem?_eq_getElem hoffLt, hlits (off + j) hoffLt]
  dsimp only [ls]; rw [List.getElem?_map, List.getElem?_range hj]; rfl

public theorem extractPoolChildren?_of_rawPoolLt {bs : List UInt8}
    {localPool : Array UInt32} (poolWordOff : Nat)
    (hpool : ∀ i (hi : i < localPool.size),
      localPool[i] = UInt32.ofNat (u32AtBytes bs (poolWordOff + i))) :
    ∀ (cnt off bound : Nat),
      off + cnt ≤ localPool.size →
      RawPoolLt bs (poolWordOff + off) cnt bound →
      extractPoolChildren? localPool bound off cnt =
        some ((List.range cnt).map fun j => u32AtBytes bs (poolWordOff + off + j)) := by
  intro cnt; induction cnt with
  | zero => intro _ _ _ _; rfl
  | succ cnt ih =>
    intro off bound hbnd hplt
    have hoffLt : off < localPool.size :=
      Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.zero_lt_succ cnt)) hbnd
    have h0 := hplt 0 (Nat.zero_lt_succ _); rw [Nat.add_zero] at h0
    have hcidEq : localPool[off].toNat = u32AtBytes bs (poolWordOff + off) := by
      rw [hpool off hoffLt, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (u32AtBytes_lt _ _)]
    have hcidLt : localPool[off].toNat < bound := hcidEq ▸ h0
    dsimp only [extractPoolChildren?]
    rw [dite_eq_left hoffLt, ite_eq_left hcidLt,
      ih (off + 1) bound ((add_one_add off cnt).symm ▸ hbnd)
        (fun j hj => by rw [add_add_one]; exact hplt (j + 1) (Nat.succ_lt_succ hj))]
    dsimp only; congr 1
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, hcidEq]
    congr 1
    apply List.map_congr_left; intro j _; dsimp only [Function.comp]; rw [add_add_one]

/-! ## 5. Operator Typing Bridges (`RawOp{Core,Int,BvSimple,BvIdx}Ok` → `checkOpTypingB`) -/

public theorem nonArr4_of_eq {sp v : BitVec 64} (h : sp = v) (hv : (v >>> 32) ≠ 4#64) :
    (sp >>> 32) ≠ 4#64 := h ▸ hv

private theorem mkBv_tag3_ne4_loc (w : Nat) (hwM : w < maxBvWidth) :
    ((((3#64 <<< 32) ||| BitVec.ofNat 64 w) : BitVec 64) >>> 32) ≠ 4#64 := by
  have hhi : (((3#64 <<< 32) ||| BitVec.ofNat 64 w) : BitVec 64) >>> 32 = 3#64 :=
    (pack32_hi_lo 3#32 (Nat.lt_trans hwM (by decide))).1
  rw [hhi]; decide

private theorem allEqSort_map_of_eq {acc : Array ValidNodeInfo} {s0 : SmtSort} {cs : List Nat}
    (h : ∀ c ∈ cs, ∃ hc : c < acc.size, acc[c].sort = s0) :
    allEqSort s0 (cs.map fun c => if h : c < acc.size then acc[c].sort else .bool) = true := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    rcases h c (List.mem_cons_self ..) with ⟨hc, hs⟩
    dsimp only [List.map, allEqSort]
    rw [dite_eq_left hc, hs, beq_self_eq_true, Bool.true_and]
    exact ih fun c' hc' => h c' (List.mem_cons_of_mem c hc')

private theorem chk_bvconcat {acc : Array ValidNodeInfo} {c0 c1 : Nat} {rs : List Nat}
    {w0 : Nat} {ws : List Nat}
    (hmap : ((c0 :: c1 :: rs).map fun c => if h : c < acc.size then acc[c].sort else .bool) =
      (w0 :: ws).map SmtSort.bv)
    (htw1 : 1 ≤ (w0 :: ws).sum) (htwM : (w0 :: ws).sum < maxBvWidth) :
    checkOpTypingB acc .bvconcat (c0 :: c1 :: rs) (.bv (w0 :: ws).sum) = true := by
  dsimp only [checkOpTypingB, NodeOp.casesOn, NodeOp.bvconcat, List.length]
  rw [ite_eq_right (Nat.not_lt.mpr (Nat.le_add_left 2 rs.length)), hmap, sumBvWidths?_map_bv]
  dsimp only; rw [decide_eq_true htw1, decide_eq_true htwM, beq_self_eq_true]; rfl

private theorem intBin_op_typed {acc : Array ValidNodeInfo} {c0 c1 n : Nat}
    (hlo : 0x23 ≤ n) (hhi : n ≤ 0x28)
    (hB : checkOpTypingB acc .intSub [c0, c1] .int = true)
    (hM : checkOpTypingB acc .intMul [c0, c1] .int = true) :
    OpTyped acc [c0, c1] n .int :=
  opRange_typed hlo hhi fun k hk => by
    rcases k with _ | _ | _ | _ | _ | _ | k
    · exact ⟨.intSub, rfl, rfl, rfl, hB⟩
    · exact ⟨.intMul, rfl, rfl, rfl, hM⟩
    · exact ⟨.intDiv, rfl, rfl, rfl, hB⟩
    · exact ⟨.intMod, rfl, rfl, rfl, hB⟩
    · exact ⟨.intDivTotal, rfl, rfl, rfl, hB⟩
    · exact ⟨.intModTotal, rfl, rfl, rfl, hB⟩
    · exact absurd hk (Nat.not_lt.mpr (Nat.le_add_left 6 k))

private theorem intCmp_op_typed {acc : Array ValidNodeInfo} {c0 c1 n : Nat}
    (hlo : 0x29 ≤ n) (hhi : n ≤ 0x2C)
    (hP : checkOpTypingB acc .intLe [c0, c1] .bool = true) :
    OpTyped acc [c0, c1] n .bool :=
  opRange_typed hlo hhi fun k hk => by
    rcases k with _ | _ | _ | _ | k
    · exact ⟨.intLe, rfl, rfl, rfl, hP⟩
    · exact ⟨.intLt, rfl, rfl, rfl, hP⟩
    · exact ⟨.intGe, rfl, rfl, rfl, hP⟩
    · exact ⟨.intGt, rfl, rfl, rfl, hP⟩
    · exact absurd hk (Nat.not_lt.mpr (Nat.le_add_left 4 k))

private theorem bvBin_op_typed {acc : Array ValidNodeInfo} {c0 c1 w : Nat} {op : BitVec 32}
    (hG5 : (0x46 ≤ op.toNat ∧ op.toNat ≤ 0x48) ∨ op = 0x4A#32 ∨
      (0x4C ≤ op.toNat ∧ op.toNat ≤ 0x53))
    (hP : checkOpTypingB acc .bvnand [c0, c1] (.bv w) = true) :
    OpTyped acc [c0, c1] op.toNat (.bv w) := by
  rcases hG5 with ⟨hlo, hhi⟩ | rfl | ⟨hlo, hhi⟩
  · exact opRange_typed hlo hhi fun k hk => by
      rcases k with _ | _ | _ | k
      · exact ⟨.bvnand, rfl, rfl, rfl, hP⟩
      · exact ⟨.bvnor, rfl, rfl, rfl, hP⟩
      · exact ⟨.bvxnor, rfl, rfl, rfl, hP⟩
      · exact absurd hk (Nat.not_lt.mpr (Nat.le_add_left 3 k))
  · exact ⟨.bvsub, rfl, rfl, rfl, hP⟩
  · exact opRange_typed hlo hhi fun k hk => by
      rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k
      · exact ⟨.bvudiv, rfl, rfl, rfl, hP⟩
      · exact ⟨.bvurem, rfl, rfl, rfl, hP⟩
      · exact ⟨.bvsdiv, rfl, rfl, rfl, hP⟩
      · exact ⟨.bvsrem, rfl, rfl, rfl, hP⟩
      · exact ⟨.bvsmod, rfl, rfl, rfl, hP⟩
      · exact ⟨.bvshl, rfl, rfl, rfl, hP⟩
      · exact ⟨.bvlshr, rfl, rfl, rfl, hP⟩
      · exact ⟨.bvashr, rfl, rfl, rfl, hP⟩
      · exact absurd hk (Nat.not_lt.mpr (Nat.le_add_left 8 k))

private theorem bvCmp_op_typed {acc : Array ValidNodeInfo} {c0 c1 n : Nat}
    (hlo : 0x5C ≤ n) (hhi : n ≤ 0x6A)
    (hP : checkOpTypingB acc .bvult [c0, c1] .bool = true) :
    OpTyped acc [c0, c1] n .bool :=
  opRange_typed hlo hhi fun k hk => by
    rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k
    · exact ⟨.bvult, rfl, rfl, rfl, hP⟩
    · exact ⟨.bvule, rfl, rfl, rfl, hP⟩
    · exact ⟨.bvugt, rfl, rfl, rfl, hP⟩
    · exact ⟨.bvuge, rfl, rfl, rfl, hP⟩
    · exact ⟨.bvslt, rfl, rfl, rfl, hP⟩
    · exact ⟨.bvsle, rfl, rfl, rfl, hP⟩
    · exact ⟨.bvsgt, rfl, rfl, rfl, hP⟩
    · exact ⟨.bvsge, rfl, rfl, rfl, hP⟩
    · exact ⟨.bvuaddo, rfl, rfl, rfl, hP⟩
    · exact ⟨.bvsaddo, rfl, rfl, rfl, hP⟩
    · exact ⟨.bvumulo, rfl, rfl, rfl, hP⟩
    · exact ⟨.bvsmulo, rfl, rfl, rfl, hP⟩
    · exact ⟨.bvusubo, rfl, rfl, rfl, hP⟩
    · exact ⟨.bvssubo, rfl, rfl, rfl, hP⟩
    · exact ⟨.bvsdivo, rfl, rfl, rfl, hP⟩
    · exact absurd hk (Nat.not_lt.mpr (Nat.le_add_left 15 k))

public theorem checkOpTypingB_of_rawOpCore_gen {in0 cert : List UInt8}
    {acc : Array ValidNodeInfo} {children : List Nat} {op : BitVec 32}
    {declSp : BitVec 64} {declSort : SmtSort}
    (hdecl : (declSp >>> 32) ≠ 4#64 → phase1SortPack declSort = some declSp)
    (hchLt : ∀ c ∈ children, c < acc.size)
    (hchSp : ∀ c (hc : c < acc.size), (rawNodeSpack in0 cert c >>> 32) ≠ 4#64 →
      phase1SortPack acc[c].sort = some (rawNodeSpack in0 cert c))
    (heqEq : (op = 0x000D#32 ∨ op = 0x000E#32) → ∀ c0 rs, children = c0 :: rs →
      ∀ c ∈ rs, rawNodeSpack in0 cert c = rawNodeSpack in0 cert c0 →
      ∀ (hc : c < acc.size) (hc0 : c0 < acc.size), acc[c].sort = acc[c0].sort)
    (hiteEq : op = 0x000F#32 → ∀ c0 c1 c2, children = [c0, c1, c2] →
      rawNodeSpack in0 cert c2 = declSp → declSp = rawNodeSpack in0 cert c1 →
      ∀ (hc1 : c1 < acc.size) (hc2 : c2 < acc.size),
        declSort = acc[c1].sort ∧ acc[c1].sort = acc[c2].sort)
    (hpurEq : op = 0x0090#32 → ∀ c0, children = [c0] →
      rawNodeSpack in0 cert c0 = declSp → ∀ (hc0 : c0 < acc.size), declSort = acc[c0].sort)
    (hok : RawOpCoreOk in0 cert children op declSp) :
    ∃ nodeOp : NodeOp,
      NodeOp.ofUInt16? (UInt16.ofNat op.toNat) = some nodeOp ∧
      isNonOpNodeTag nodeOp = false ∧
      isBinderNodeOp nodeOp = false ∧
      checkOpTypingB acc nodeOp children declSort = true := by
  change OpTyped acc children op.toNat declSort
  have hdBool (hdB : declSp = 0#64) : declSort = .bool :=
    (phase1SortPack_eq_bool_iff (hdecl (nonArr4_of_eq hdB (by decide)))).mp hdB
  have hcBool {c : Nat} (hc : c < acc.size) (hspB : rawNodeSpack in0 cert c = 0#64) :
      acc[c].sort = .bool :=
    (phase1SortPack_eq_bool_iff (hchSp c hc (nonArr4_of_eq hspB (by decide)))).mp hspB
  dsimp only [RawOpCoreOk] at hok
  rcases hok with
    ⟨hTF, rfl, hdB⟩ | ⟨rfl, c0, rfl, hdB, hsp0⟩ | ⟨hAOX, hlen2, hdB, hall⟩ |
    ⟨rfl, c0, c1, rfl, hdB, hsp0, hsp1⟩ | ⟨hED, hlen2, hdB, c0, rest, hcons, hall⟩ |
    ⟨rfl, c0, c1, c2, rfl, hsp0, hsp2, hd1⟩ | ⟨rfl, c0, rfl, hd0⟩
  · obtain rfl := hdBool hdB
    have hP : checkOpTypingB acc .boolTrue [] .bool = true := by
      dsimp only [checkOpTypingB, NodeOp.casesOn, NodeOp.boolTrue]
      exact beq_self_eq_true SmtSort.bool
    rcases hTF with rfl | rfl
    · exact ⟨.boolTrue, rfl, rfl, rfl, hP⟩
    · exact ⟨.boolFalse, rfl, rfl, rfl, hP⟩
  · obtain rfl := hdBool hdB
    have hc0Lt := hchLt c0 (List.mem_cons_self ..)
    exact ⟨.not, rfl, rfl, rfl, by
      dsimp only [checkOpTypingB, NodeOp.casesOn, NodeOp.not, List.map]
      rw [dite_eq_left hc0Lt, hcBool hc0Lt hsp0, beq_self_eq_true, beq_self_eq_true]; rfl⟩
  · obtain rfl := hdBool hdB
    have hallB := allEqSort_map_of_eq (acc := acc) (s0 := .bool) (cs := children) fun c hcMem =>
      have hcLt := hchLt c hcMem; ⟨hcLt, hcBool hcLt (hall c hcMem)⟩
    have hP : checkOpTypingB acc .and children .bool = true := by
      dsimp only [checkOpTypingB, NodeOp.casesOn, NodeOp.and]
      rw [decide_eq_true hlen2, hallB, beq_self_eq_true]; rfl
    rcases hAOX with rfl | rfl | rfl
    · exact ⟨.and, rfl, rfl, rfl, hP⟩
    · exact ⟨.or, rfl, rfl, rfl, hP⟩
    · exact ⟨.xor, rfl, rfl, rfl, hP⟩
  · obtain rfl := hdBool hdB
    have hc0Lt := hchLt c0 (List.mem_cons_self ..)
    have hc1Lt := hchLt c1 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    exact ⟨.implies, rfl, rfl, rfl, by
      dsimp only [checkOpTypingB, NodeOp.casesOn, NodeOp.implies, List.map]
      rw [dite_eq_left hc0Lt, hcBool hc0Lt hsp0, dite_eq_left hc1Lt, hcBool hc1Lt hsp1,
        beq_self_eq_true, beq_self_eq_true]; rfl⟩
  · obtain rfl := hdBool hdB; subst hcons
    rcases rest with _ | ⟨c1, rs⟩
    · cases Nat.le_of_succ_le_succ hlen2
    · have hc0Lt := hchLt c0 (List.mem_cons_self ..)
      have hc1Lt := hchLt c1 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      have hs1 := heqEq hED c0 (c1 :: rs) rfl c1 (List.mem_cons_self ..)
        (hall c1 (List.mem_cons_of_mem _ (List.mem_cons_self ..))) hc1Lt hc0Lt
      have hallS := allEqSort_map_of_eq (acc := acc) (s0 := acc[c0].sort) (cs := rs) fun c hcRs =>
        have hcMem : c ∈ c0 :: c1 :: rs := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hcRs)
        have hcLt := hchLt c hcMem
        ⟨hcLt, heqEq hED c0 (c1 :: rs) rfl c (List.mem_cons_of_mem _ hcRs)
          (hall c hcMem) hcLt hc0Lt⟩
      have hP : checkOpTypingB acc .eq (c0 :: c1 :: rs) .bool = true := by
        dsimp only [checkOpTypingB, NodeOp.casesOn, NodeOp.eq, List.map]
        rw [dite_eq_left hc0Lt, dite_eq_left hc1Lt, hs1]
        dsimp only [allEqSort]
        rw [beq_self_eq_true, Bool.true_and, hallS, beq_self_eq_true]; rfl
      rcases hED with rfl | rfl
      · exact ⟨.eq, rfl, rfl, rfl, hP⟩
      · exact ⟨.distinct, rfl, rfl, rfl, hP⟩
  · have hc0Lt := hchLt c0 (List.mem_cons_self ..)
    have hc1Lt := hchLt c1 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hc2Lt := hchLt c2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    rcases hiteEq rfl c0 c1 c2 rfl (hsp2.trans hd1.symm) hd1 hc1Lt hc2Lt with ⟨hd1S, hs21⟩
    exact ⟨.ite, rfl, rfl, rfl, by
      dsimp only [checkOpTypingB, NodeOp.casesOn, NodeOp.ite, List.map]
      rw [dite_eq_left hc0Lt, hcBool hc0Lt hsp0, dite_eq_left hc1Lt, dite_eq_left hc2Lt,
        ← hs21, hd1S]
      dsimp only; rw [beq_self_eq_true]; rfl⟩
  · have hc0Lt := hchLt c0 (List.mem_cons_self ..)
    exact ⟨.purify, rfl, rfl, rfl, by
      dsimp only [checkOpTypingB, NodeOp.casesOn, NodeOp.purify, List.map]
      rw [dite_eq_left hc0Lt, hpurEq rfl c0 rfl hd0 hc0Lt]; exact beq_self_eq_true _⟩

public theorem checkOpTypingB_of_rawOpCoreOk {in0 cert : List UInt8}
    {acc : Array ValidNodeInfo} {children : List Nat} {op : BitVec 32}
    {declSp : BitVec 64} {declSort : SmtSort}
    (hdecl : phase1SortPack declSort = some declSp)
    (hchLt : ∀ c ∈ children, c < acc.size)
    (hchSp : ∀ c (hc : c < acc.size),
      phase1SortPack acc[c].sort = some (rawNodeSpack in0 cert c))
    (hok : RawOpCoreOk in0 cert children op declSp) :
    ∃ nodeOp : NodeOp,
      NodeOp.ofUInt16? (UInt16.ofNat op.toNat) = some nodeOp ∧
      isNonOpNodeTag nodeOp = false ∧
      isBinderNodeOp nodeOp = false ∧
      checkOpTypingB acc nodeOp children declSort = true :=
  checkOpTypingB_of_rawOpCore_gen (fun _ => hdecl) hchLt (fun c hc _ => hchSp c hc)
    (fun _ _ _ _ c _ heq hc hc0 =>
      phase1SortPack_inj (by have h := hchSp c hc; rwa [heq] at h) (hchSp _ hc0))
    (fun _ _ c1 c2 _ hsp2 hd1 hc1 hc2 =>
      ⟨phase1SortPack_inj (by rwa [hd1] at hdecl) (hchSp c1 hc1),
       phase1SortPack_inj (hchSp c1 hc1)
         (by have h := hchSp c2 hc2; rwa [hsp2, hd1] at h)⟩)
    (fun _ c0 _ hd0 hc0 =>
      phase1SortPack_inj hdecl (by have h := hchSp c0 hc0; rwa [hd0] at h))
    hok

public theorem checkOpTypingB_of_rawOpInt_gen {in0 cert : List UInt8}
    {acc : Array ValidNodeInfo} {children : List Nat} {op : BitVec 32}
    {declSp : BitVec 64} {declSort : SmtSort}
    (hdecl : (declSp >>> 32) ≠ 4#64 → phase1SortPack declSort = some declSp)
    (hchLt : ∀ c ∈ children, c < acc.size)
    (hchSp : ∀ c (hc : c < acc.size), (rawNodeSpack in0 cert c >>> 32) ≠ 4#64 →
      phase1SortPack acc[c].sort = some (rawNodeSpack in0 cert c))
    (hok : RawOpIntOk in0 cert children op declSp) :
    ∃ nodeOp : NodeOp,
      NodeOp.ofUInt16? (UInt16.ofNat op.toNat) = some nodeOp ∧
      isNonOpNodeTag nodeOp = false ∧
      isBinderNodeOp nodeOp = false ∧
      checkOpTypingB acc nodeOp children declSort = true := by
  change OpTyped acc children op.toNat declSort
  have hcInt {c : Nat} (hc : c < acc.size) (hs : rawNodeSpack in0 cert c = 0x0000000100000000#64) :
      acc[c].sort = .int :=
    (phase1SortPack_eq_int_iff (hchSp c hc (nonArr4_of_eq hs (by decide)))).mp hs
  dsimp only [RawOpIntOk] at hok
  rcases hok with
    ⟨hU1, c0, rfl, hdI, hsp0⟩ | ⟨rfl, c0, rfl, hdB, hsp0⟩ | ⟨hAM, hlen2, hdI, hall⟩ |
    ⟨hlo, hhi, c0, c1, rfl, hdI, hsp0, hsp1⟩ | ⟨hlo, hhi, c0, c1, rfl, hdB, hsp0, hsp1⟩
  · obtain rfl := (phase1SortPack_eq_int_iff (hdecl (nonArr4_of_eq hdI (by decide)))).mp hdI
    have hc0Lt := hchLt c0 (List.mem_cons_self ..)
    have hP : checkOpTypingB acc .intNegOp [c0] .int = true := by
      dsimp only [checkOpTypingB, NodeOp.casesOn, NodeOp.intNegOp, List.map]
      rw [dite_eq_left hc0Lt, hcInt hc0Lt hsp0, beq_self_eq_true, beq_self_eq_true]; rfl
    rcases hU1 with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨.intNegOp, rfl, rfl, rfl, hP⟩
    · exact ⟨.intAbs, rfl, rfl, rfl, hP⟩
    · exact ⟨.intPow2, rfl, rfl, rfl, hP⟩
    · exact ⟨.intLog2, rfl, rfl, rfl, hP⟩
    · exact ⟨.intDivByZero, rfl, rfl, rfl, hP⟩
    · exact ⟨.modByZero, rfl, rfl, rfl, hP⟩
  · obtain rfl := (phase1SortPack_eq_bool_iff (hdecl (nonArr4_of_eq hdB (by decide)))).mp hdB
    have hc0Lt := hchLt c0 (List.mem_cons_self ..)
    exact ⟨.intIsPow2, rfl, rfl, rfl, by
      dsimp only [checkOpTypingB, NodeOp.casesOn, NodeOp.intIsPow2, List.map]
      rw [dite_eq_left hc0Lt, hcInt hc0Lt hsp0, beq_self_eq_true, beq_self_eq_true]; rfl⟩
  · obtain rfl := (phase1SortPack_eq_int_iff (hdecl (nonArr4_of_eq hdI (by decide)))).mp hdI
    have hallI := allEqSort_map_of_eq (acc := acc) (s0 := .int) (cs := children) fun c hcMem =>
      have hcLt := hchLt c hcMem; ⟨hcLt, hcInt hcLt (hall c hcMem)⟩
    have hP : checkOpTypingB acc .intAdd children .int = true := by
      dsimp only [checkOpTypingB, NodeOp.casesOn, NodeOp.intAdd]
      rw [decide_eq_true hlen2, hallI, beq_self_eq_true]; rfl
    rcases hAM with rfl | rfl
    · exact ⟨.intAdd, rfl, rfl, rfl, hP⟩
    · exact ⟨.intMul, rfl, rfl, rfl, hP⟩
  · obtain rfl := (phase1SortPack_eq_int_iff (hdecl (nonArr4_of_eq hdI (by decide)))).mp hdI
    have hc0Lt := hchLt c0 (List.mem_cons_self ..)
    have hc1Lt := hchLt c1 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hs0 := hcInt hc0Lt hsp0; have hs1 := hcInt hc1Lt hsp1
    exact intBin_op_typed hlo hhi
      (by dsimp only [checkOpTypingB, NodeOp.casesOn, NodeOp.intSub, List.map]
          rw [dite_eq_left hc0Lt, hs0, dite_eq_left hc1Lt, hs1,
            beq_self_eq_true, beq_self_eq_true]; rfl)
      (by dsimp only [checkOpTypingB, NodeOp.casesOn, NodeOp.intMul, List.map, allEqSort]
          rw [dite_eq_left hc0Lt, hs0, dite_eq_left hc1Lt, hs1, beq_self_eq_true]; rfl)
  · obtain rfl := (phase1SortPack_eq_bool_iff (hdecl (nonArr4_of_eq hdB (by decide)))).mp hdB
    have hc0Lt := hchLt c0 (List.mem_cons_self ..)
    have hc1Lt := hchLt c1 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    exact intCmp_op_typed hlo hhi (by
      dsimp only [checkOpTypingB, NodeOp.casesOn, NodeOp.intLe, List.map]
      rw [dite_eq_left hc0Lt, hcInt hc0Lt hsp0, dite_eq_left hc1Lt, hcInt hc1Lt hsp1,
        beq_self_eq_true, beq_self_eq_true]; rfl)

public theorem checkOpTypingB_of_rawOpIntOk {in0 cert : List UInt8}
    {acc : Array ValidNodeInfo} {children : List Nat} {op : BitVec 32}
    {declSp : BitVec 64} {declSort : SmtSort}
    (hdecl : phase1SortPack declSort = some declSp)
    (hchLt : ∀ c ∈ children, c < acc.size)
    (hchSp : ∀ c (hc : c < acc.size),
      phase1SortPack acc[c].sort = some (rawNodeSpack in0 cert c))
    (hok : RawOpIntOk in0 cert children op declSp) :
    ∃ nodeOp : NodeOp,
      NodeOp.ofUInt16? (UInt16.ofNat op.toNat) = some nodeOp ∧
      isNonOpNodeTag nodeOp = false ∧
      isBinderNodeOp nodeOp = false ∧
      checkOpTypingB acc nodeOp children declSort = true :=
  checkOpTypingB_of_rawOpInt_gen (fun _ => hdecl) hchLt (fun c hc _ => hchSp c hc) hok

public theorem checkOpTypingB_of_rawOpBvSimple_gen {in0 cert : List UInt8}
    {acc : Array ValidNodeInfo} {children : List Nat} {op : BitVec 32}
    {declSp : BitVec 64} {declSort : SmtSort}
    (hdecl : (declSp >>> 32) ≠ 4#64 → phase1SortPack declSort = some declSp)
    (hchLt : ∀ c ∈ children, c < acc.size)
    (hchSp : ∀ c (hc : c < acc.size), (rawNodeSpack in0 cert c >>> 32) ≠ 4#64 →
      phase1SortPack acc[c].sort = some (rawNodeSpack in0 cert c))
    (hok : RawOpBvSimpleOk in0 cert children op declSp) :
    ∃ nodeOp : NodeOp,
      NodeOp.ofUInt16? (UInt16.ofNat op.toNat) = some nodeOp ∧
      isNonOpNodeTag nodeOp = false ∧
      isBinderNodeOp nodeOp = false ∧
      checkOpTypingB acc nodeOp children declSort = true := by
  change OpTyped acc children op.toNat declSort
  dsimp only [RawOpBvSimpleOk] at hok
  rcases hok with ⟨c0, rest, hcons, hbv0, hcases⟩
  have hc0Lt := hchLt c0 (hcons ▸ List.mem_cons_self ..)
  have hc0Ne4 : (rawNodeSpack in0 cert c0 >>> 32) ≠ 4#64 := by rw [hbv0]; decide
  have hc0Pk := hchSp c0 hc0Lt hc0Ne4
  rcases (phase1SortPack_bv_tag_iff hc0Pk).mp hbv0 with ⟨w0, _, _, hs0, _, _⟩
  have hBv0Pk : phase1SortPack (.bv w0) = some (rawNodeSpack in0 cert c0) := hs0 ▸ hc0Pk
  have hdBv0 (hdEq : declSp = rawNodeSpack in0 cert c0) : declSort = .bv w0 :=
    phase1SortPack_inj (hdEq ▸ hdecl (nonArr4_of_eq hdEq hc0Ne4)) hBv0Pk
  have hcBv0 {c : Nat} (hc : c < acc.size)
      (he : rawNodeSpack in0 cert c = rawNodeSpack in0 cert c0) : acc[c].sort = .bv w0 :=
    phase1SortPack_inj (he ▸ hchSp c hc (nonArr4_of_eq he hc0Ne4)) hBv0Pk
  rcases hcases with
    ⟨hG1, rfl, hdEq⟩ | ⟨rfl, rfl, hdB⟩ | ⟨hG3, rfl, hdI⟩ | ⟨hG4, hrNe, hdEq, hall⟩ |
    ⟨hG5, c1, rfl, hdEq, hsp1⟩ | ⟨rfl, c1, rfl, hd1, hsp1⟩ |
    ⟨rfl, hrNe, hbvAll, htw1, htwM, hdTw⟩ | ⟨hlo, hhi, c1, rfl, hdB, hsp1⟩
  · subst hcons; obtain rfl := hdBv0 hdEq
    have hP : checkOpTypingB acc .bvnot [c0] (.bv w0) = true := by
      dsimp only [checkOpTypingB, NodeOp.casesOn, NodeOp.bvnot, List.map]
      rw [dite_eq_left hc0Lt, hs0]; exact beq_self_eq_true _
    rcases hG1 with rfl | rfl
    · exact ⟨.bvnot, rfl, rfl, rfl, hP⟩
    · exact ⟨.bvneg, rfl, rfl, rfl, hP⟩
  · subst hcons
    obtain rfl := (phase1SortPack_eq_bool_iff (hdecl (nonArr4_of_eq hdB (by decide)))).mp hdB
    exact ⟨.bvnego, rfl, rfl, rfl, by
      dsimp only [checkOpTypingB, NodeOp.casesOn, NodeOp.bvnego, List.map]
      rw [dite_eq_left hc0Lt, hs0]; exact beq_self_eq_true _⟩
  · subst hcons
    obtain rfl := (phase1SortPack_eq_int_iff (hdecl (nonArr4_of_eq hdI (by decide)))).mp hdI
    have hP : checkOpTypingB acc .ubvToInt [c0] .int = true := by
      dsimp only [checkOpTypingB, NodeOp.casesOn, NodeOp.ubvToInt, List.map]
      rw [dite_eq_left hc0Lt, hs0]; exact beq_self_eq_true _
    rcases hG3 with rfl | rfl | rfl
    · exact ⟨.ubvToInt, rfl, rfl, rfl, hP⟩
    · exact ⟨.sbvToInt, rfl, rfl, rfl, hP⟩
    · exact ⟨.bvSize, rfl, rfl, rfl, hP⟩
  · obtain rfl := hdBv0 hdEq
    rcases rest with _ | ⟨c1, rs⟩
    · exact absurd rfl hrNe
    · subst hcons
      have hc1Lt := hchLt c1 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      have hs1 := hcBv0 hc1Lt (hall c1 (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
      have hallS := allEqSort_map_of_eq (acc := acc) (s0 := .bv w0) (cs := rs) fun c hcRs =>
        have hcMem : c ∈ c0 :: c1 :: rs := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hcRs)
        have hcLt := hchLt c hcMem; ⟨hcLt, hcBv0 hcLt (hall c hcMem)⟩
      have hP : checkOpTypingB acc .bvand (c0 :: c1 :: rs) (.bv w0) = true := by
        dsimp only [checkOpTypingB, NodeOp.casesOn, NodeOp.bvand, List.map]
        rw [dite_eq_left hc0Lt, hs0, dite_eq_left hc1Lt, hs1]
        dsimp only [allEqSort]; rw [beq_self_eq_true, Bool.true_and, hallS]; rfl
      rcases hG4 with rfl | rfl | rfl | rfl | rfl
      · exact ⟨.bvand, rfl, rfl, rfl, hP⟩
      · exact ⟨.bvor, rfl, rfl, rfl, hP⟩
      · exact ⟨.bvxor, rfl, rfl, rfl, hP⟩
      · exact ⟨.bvadd, rfl, rfl, rfl, hP⟩
      · exact ⟨.bvmul, rfl, rfl, rfl, hP⟩
  · subst hcons; obtain rfl := hdBv0 hdEq
    have hc1Lt := hchLt c1 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    exact bvBin_op_typed hG5 (by
      dsimp only [checkOpTypingB, NodeOp.casesOn, NodeOp.bvnand, List.map]
      rw [dite_eq_left hc0Lt, hs0, dite_eq_left hc1Lt, hcBv0 hc1Lt hsp1]
      dsimp only; rw [beq_self_eq_true, beq_self_eq_true]; rfl)
  · subst hcons
    have hc1Lt := hchLt c1 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hd : declSort = .bv 1 :=
      phase1SortPack_inj (hd1 ▸ hdecl (nonArr4_of_eq hd1 (by decide)))
        (phase1SortPack_mkBv (by decide) (by decide))
    subst hd
    exact ⟨.bvcomp, rfl, rfl, rfl, by
      dsimp only [checkOpTypingB, NodeOp.casesOn, NodeOp.bvcomp, List.map]
      rw [dite_eq_left hc0Lt, hs0, dite_eq_left hc1Lt, hcBv0 hc1Lt hsp1]
      dsimp only; rw [beq_self_eq_true, beq_self_eq_true]; rfl⟩
  · let wOf (c : Nat) : Nat := (BitVec.setWidth 32 (rawNodeSpack in0 cert c)).toNat
    have hmapBv : (children.map fun c => if h : c < acc.size then acc[c].sort else .bool) =
        (children.map wOf).map SmtSort.bv := by
      rw [List.map_map]; apply List.map_congr_left; intro c hcMem
      have hcLt := hchLt c hcMem; dsimp only [Function.comp, wOf]; rw [dite_eq_left hcLt]
      have hbc := hbvAll c hcMem
      rcases (phase1SortPack_bv_tag_iff (hchSp c hcLt (by rw [hbc]; decide))).mp hbc with
        ⟨_, _, _, hsc, hloc, _⟩
      rw [hsc, hloc]
    have hd : declSort = .bv (children.map wOf).sum :=
      phase1SortPack_inj
        (hdTw ▸ hdecl (nonArr4_of_eq hdTw (mkBv_tag3_ne4_loc _ htwM)))
        (phase1SortPack_mkBv htw1 htwM)
    subst hd
    rcases rest with _ | ⟨c1, rs⟩
    · exact absurd rfl hrNe
    · subst hcons
      exact ⟨.bvconcat, rfl, rfl, rfl,
        chk_bvconcat (w0 := wOf c0) (ws := (c1 :: rs).map wOf) hmapBv htw1 htwM⟩
  · subst hcons
    have hc1Lt := hchLt c1 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    obtain rfl := (phase1SortPack_eq_bool_iff (hdecl (nonArr4_of_eq hdB (by decide)))).mp hdB
    exact bvCmp_op_typed hlo hhi (by
      dsimp only [checkOpTypingB, NodeOp.casesOn, NodeOp.bvult, List.map]
      rw [dite_eq_left hc0Lt, hs0, dite_eq_left hc1Lt, hcBv0 hc1Lt hsp1]
      dsimp only; rw [beq_self_eq_true, beq_self_eq_true]; rfl)

public theorem checkOpTypingB_of_rawOpBvSimpleOk {in0 cert : List UInt8}
    {acc : Array ValidNodeInfo} {children : List Nat} {op : BitVec 32}
    {declSp : BitVec 64} {declSort : SmtSort}
    (hdecl : phase1SortPack declSort = some declSp)
    (hchLt : ∀ c ∈ children, c < acc.size)
    (hchSp : ∀ c (hc : c < acc.size),
      phase1SortPack acc[c].sort = some (rawNodeSpack in0 cert c))
    (hok : RawOpBvSimpleOk in0 cert children op declSp) :
    ∃ nodeOp : NodeOp,
      NodeOp.ofUInt16? (UInt16.ofNat op.toNat) = some nodeOp ∧
      isNonOpNodeTag nodeOp = false ∧
      isBinderNodeOp nodeOp = false ∧
      checkOpTypingB acc nodeOp children declSort = true :=
  checkOpTypingB_of_rawOpBvSimple_gen (fun _ => hdecl) hchLt (fun c hc _ => hchSp c hc) hok

public theorem checkOpTypingB_of_rawOpBvIdx_gen {in0 cert : List UInt8}
    {acc : Array ValidNodeInfo} {children : List Nat} {op : BitVec 32}
    {declSp : BitVec 64} {declSort : SmtSort}
    (hdecl : (declSp >>> 32) ≠ 4#64 → phase1SortPack declSort = some declSp)
    (hchLt : ∀ c ∈ children, c < acc.size)
    (hchSp : ∀ c (hc : c < acc.size), (rawNodeSpack in0 cert c >>> 32) ≠ 4#64 →
      phase1SortPack acc[c].sort = some (rawNodeSpack in0 cert c))
    (hchNatSome : ∀ c (hc : c < acc.size),
      rawNodeNatLitCode in0 cert c ≠ 0xFFFFFFFFFFFFFFFF#64 →
      (acc[c].natLit?).isSome = true)
    (hchNatVal : ∀ c (hc : c < acc.size),
      (rawNodeNatLitCode in0 cert c).toNat < 0xFFFFFFFFFFFFFFFE →
      acc[c].natLit? = some (rawNodeNatLitCode in0 cert c).toNat)
    (hok : RawOpBvIdxOk in0 cert children op declSp) :
    ∃ nodeOp : NodeOp,
      NodeOp.ofUInt16? (UInt16.ofNat op.toNat) = some nodeOp ∧
      isNonOpNodeTag nodeOp = false ∧
      isBinderNodeOp nodeOp = false ∧
      checkOpTypingB acc nodeOp children declSort = true := by
  change OpTyped acc children op.toNat declSort
  have hcInt {c : Nat} (hc : c < acc.size) (hs : rawNodeSpack in0 cert c = 0x0000000100000000#64) :
      acc[c].sort = .int :=
    (phase1SortPack_eq_int_iff (hchSp c hc (nonArr4_of_eq hs (by decide)))).mp hs
  dsimp only [RawOpBvIdxOk] at hok
  rcases hok with
    ⟨rfl, cHi, cLo, cBv, rfl, hspHi, hspLo, hbv, hloLeHi, hhiLtW, hdEq⟩ |
    ⟨rfl, cW, cInt, rfl, hspW, hspI, hw1, hwM, hdEq⟩ |
    ⟨hZS, cK, cBv, rfl, hspK, hbv, hkM, hwkM, hdEq⟩ |
    ⟨rfl, cK, cBv, rfl, hspK, hbv, hk1, hkM, hwkM, hdEq⟩ |
    ⟨hRot, cK, cBv, rfl, hspK, hbv, hkNeBad, hdEq⟩
  · have hHiLt := hchLt cHi (List.mem_cons_self ..)
    have hLoLt := hchLt cLo (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hBvLt := hchLt cBv
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    rcases (phase1SortPack_bv_tag_iff (hchSp cBv hBvLt (by rw [hbv]; decide))).mp hbv with
      ⟨w, _, hwM, hsBv, hloBv, _⟩
    rw [hloBv] at hhiLtW
    have hhiSmall : (rawNodeNatLitCode in0 cert cHi).toNat < 0xFFFFFFFFFFFFFFFE :=
      Nat.lt_trans hhiLtW (Nat.lt_trans hwM (by decide))
    have houtM : (rawNodeNatLitCode in0 cert cHi).toNat -
        (rawNodeNatLitCode in0 cert cLo).toNat + 1 < maxBvWidth :=
      Nat.lt_of_le_of_lt (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hhiLtW)) hwM
    have hd : declSort = .bv ((rawNodeNatLitCode in0 cert cHi).toNat -
        (rawNodeNatLitCode in0 cert cLo).toNat + 1) :=
      phase1SortPack_inj
        (hdEq ▸ hdecl (nonArr4_of_eq hdEq (mkBv_tag3_ne4_loc _ houtM)))
        (phase1SortPack_mkBv (Nat.succ_pos _) houtM)
    subst hd
    exact ⟨.bvextract, rfl, rfl, rfl, by
      dsimp only [checkOpTypingB, NodeOp.casesOn, NodeOp.bvextract, List.map]
      rw [dite_eq_left hHiLt, hcInt hHiLt hspHi, dite_eq_left hLoLt, hcInt hLoLt hspLo,
        dite_eq_left hBvLt, hsBv]
      dsimp only
      rw [dite_eq_left hHiLt, hchNatVal cHi hHiLt hhiSmall, dite_eq_left hLoLt,
        hchNatVal cLo hLoLt (Nat.lt_of_le_of_lt hloLeHi hhiSmall)]
      dsimp only; rw [decide_eq_true hloLeHi, decide_eq_true hhiLtW, beq_self_eq_true]; rfl⟩
  · have hWLt := hchLt cW (List.mem_cons_self ..)
    have hILt := hchLt cInt (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hd : declSort = .bv (rawNodeNatLitCode in0 cert cW).toNat :=
      phase1SortPack_inj
        (hdEq ▸ hdecl (nonArr4_of_eq hdEq (mkBv_tag3_ne4_loc _ hwM)))
        (phase1SortPack_mkBv hw1 hwM)
    subst hd
    exact ⟨.intToBv, rfl, rfl, rfl, by
      dsimp only [checkOpTypingB, NodeOp.casesOn, NodeOp.intToBv, List.map]
      rw [dite_eq_left hWLt, hcInt hWLt hspW, dite_eq_left hILt, hcInt hILt hspI]
      dsimp only; rw [dite_eq_left hWLt, hchNatVal cW hWLt (Nat.lt_trans hwM (by decide))]
      dsimp only; rw [decide_eq_true hw1, decide_eq_true hwM, beq_self_eq_true]; rfl⟩
  · have hKLt := hchLt cK (List.mem_cons_self ..)
    have hBvLt := hchLt cBv (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    rcases (phase1SortPack_bv_tag_iff (hchSp cBv hBvLt (by rw [hbv]; decide))).mp hbv with
      ⟨w, hw1, _, hsBv, hloBv, _⟩
    rw [hloBv] at hwkM hdEq
    have hd : declSort = .bv (w + (rawNodeNatLitCode in0 cert cK).toNat) :=
      phase1SortPack_inj
        (hdEq ▸ hdecl (nonArr4_of_eq hdEq (mkBv_tag3_ne4_loc _ hwkM)))
        (phase1SortPack_mkBv (Nat.le_trans hw1 (Nat.le_add_right _ _)) hwkM)
    subst hd
    have hP : checkOpTypingB acc .bvZeroExtend [cK, cBv]
        (.bv (w + (rawNodeNatLitCode in0 cert cK).toNat)) = true := by
      dsimp only [checkOpTypingB, NodeOp.casesOn, NodeOp.bvZeroExtend, List.map]
      rw [dite_eq_left hKLt, hcInt hKLt hspK, dite_eq_left hBvLt, hsBv]
      dsimp only; rw [dite_eq_left hKLt, hchNatVal cK hKLt (Nat.lt_trans hkM (by decide))]
      dsimp only; rw [decide_eq_true hwkM, beq_self_eq_true]; rfl
    rcases hZS with rfl | rfl
    · exact ⟨.bvZeroExtend, rfl, rfl, rfl, hP⟩
    · exact ⟨.bvSignExtend, rfl, rfl, rfl, hP⟩
  · have hKLt := hchLt cK (List.mem_cons_self ..)
    have hBvLt := hchLt cBv (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    rcases (phase1SortPack_bv_tag_iff (hchSp cBv hBvLt (by rw [hbv]; decide))).mp hbv with
      ⟨w, hw1, _, hsBv, hloBv, _⟩
    rw [hloBv] at hwkM hdEq
    have hd : declSort = .bv (w * (rawNodeNatLitCode in0 cert cK).toNat) :=
      phase1SortPack_inj
        (hdEq ▸ hdecl (nonArr4_of_eq hdEq (mkBv_tag3_ne4_loc _ hwkM)))
        (phase1SortPack_mkBv (Nat.mul_pos hw1 hk1) hwkM)
    subst hd
    exact ⟨.bvRepeat, rfl, rfl, rfl, by
      dsimp only [checkOpTypingB, NodeOp.casesOn, NodeOp.bvRepeat, List.map]
      rw [dite_eq_left hKLt, hcInt hKLt hspK, dite_eq_left hBvLt, hsBv]
      dsimp only; rw [dite_eq_left hKLt, hchNatVal cK hKLt (Nat.lt_trans hkM (by decide))]
      dsimp only; rw [decide_eq_true hk1, decide_eq_true hwkM, beq_self_eq_true]; rfl⟩
  · have hKLt := hchLt cK (List.mem_cons_self ..)
    have hBvLt := hchLt cBv (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hbvPk := hchSp cBv hBvLt (by rw [hbv]; decide)
    rcases (phase1SortPack_bv_tag_iff hbvPk).mp hbv with ⟨w, _, _, hsBv, _, _⟩
    have hd : declSort = .bv w :=
      phase1SortPack_inj (hdEq ▸ hdecl (nonArr4_of_eq hdEq (by rw [hbv]; decide))) (hsBv ▸ hbvPk)
    subst hd
    have hP : checkOpTypingB acc .bvRotateLeft [cK, cBv] (.bv w) = true := by
      dsimp only [checkOpTypingB, NodeOp.casesOn, NodeOp.bvRotateLeft, List.map]
      rw [dite_eq_left hKLt, hcInt hKLt hspK, dite_eq_left hBvLt, hsBv]
      dsimp only; rw [dite_eq_left hKLt, hchNatSome cK hKLt hkNeBad, beq_self_eq_true]; rfl
    rcases hRot with rfl | rfl
    · exact ⟨.bvRotateLeft, rfl, rfl, rfl, hP⟩
    · exact ⟨.bvRotateRight, rfl, rfl, rfl, hP⟩

public theorem checkOpTypingB_of_rawOpBvIdxOk {in0 cert : List UInt8}
    {acc : Array ValidNodeInfo} {children : List Nat} {op : BitVec 32}
    {declSp : BitVec 64} {declSort : SmtSort}
    (hdecl : phase1SortPack declSort = some declSp)
    (hchLt : ∀ c ∈ children, c < acc.size)
    (hchSp : ∀ c (hc : c < acc.size),
      phase1SortPack acc[c].sort = some (rawNodeSpack in0 cert c))
    (hchNatSome : ∀ c (hc : c < acc.size),
      rawNodeNatLitCode in0 cert c ≠ 0xFFFFFFFFFFFFFFFF#64 →
      (acc[c].natLit?).isSome = true)
    (hchNatVal : ∀ c (hc : c < acc.size),
      (rawNodeNatLitCode in0 cert c).toNat < 0xFFFFFFFFFFFFFFFE →
      acc[c].natLit? = some (rawNodeNatLitCode in0 cert c).toNat)
    (hok : RawOpBvIdxOk in0 cert children op declSp) :
    ∃ nodeOp : NodeOp,
      NodeOp.ofUInt16? (UInt16.ofNat op.toNat) = some nodeOp ∧
      isNonOpNodeTag nodeOp = false ∧
      isBinderNodeOp nodeOp = false ∧
      checkOpTypingB acc nodeOp children declSort = true :=
  checkOpTypingB_of_rawOpBvIdx_gen (fun _ => hdecl) hchLt (fun c hc _ => hchSp c hc)
    hchNatSome hchNatVal hok

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate
