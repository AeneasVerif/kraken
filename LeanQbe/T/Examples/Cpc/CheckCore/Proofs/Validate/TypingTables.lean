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
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.BytesU32
import Init.Omega

/-!
# Phase-1 Sort-Pack, Table Resolution, & Operator Typing Bridges (`TypingTables`)

Pure `<= std3` helpers connecting C0 `rawSortPack`, `RawSortTableOk`, `RawSymTableOk`,
literal/pool extractors, and `RawOp{Core,Int,BvSimple,BvIdx}Ok` to `Wire.Wf`
(`resolveSortTable?`, `resolveSymTable?`, `checkOpTypingB`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate

open LeanQbe.T.BvBits
open LeanQbe.T.FC.Index64
open LeanQbe.T.FC.BytesU32
open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Cpc.Dag
open LeanQbe.T.Examples.Cpc.CheckCore.Src
open LeanQbe.T.Examples.Cpc.CheckCore.Spec LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs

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
  | bool =>
    dsimp only [phase1SortPack] at h
    simp only [Option.some.injEq] at h
    subst h; exact Or.inl ⟨rfl, rfl, rfl⟩
  | int =>
    dsimp only [phase1SortPack] at h
    simp only [Option.some.injEq] at h
    subst h; exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
  | real =>
    dsimp only [phase1SortPack] at h
    simp only [Option.some.injEq] at h
    subst h; exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
  | bv w =>
    dsimp only [phase1SortPack] at h
    split at h
    · rename_i hcond
      simp only [Option.some.injEq] at h; subst h
      have hw32 : w < 2 ^ 32 := by have hwM : w < 268435456 := hcond.2; omega
      rcases pack32_hi_lo 3#32 hw32 with ⟨hhi, hlo⟩
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨w, hcond.1, hcond.2, rfl, rfl, hhi, hlo⟩)))
    · cases h
  | usort id =>
    dsimp only [phase1SortPack] at h
    split at h
    · rename_i hcond
      simp only [Option.some.injEq] at h; subst h
      rcases pack32_hi_lo 5#32 hcond with ⟨hhi, hlo⟩
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨id, hcond, rfl, rfl, hhi, hlo⟩))))
    · cases h
  | dt id =>
    dsimp only [phase1SortPack] at h
    split at h
    · rename_i hcond
      simp only [Option.some.injEq] at h; subst h
      rcases pack32_hi_lo 9#32 hcond with ⟨hhi, hlo⟩
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨id, hcond, rfl, rfl, hhi, hlo⟩))))
    · cases h
  | array _ _ | seq _ | char | regLan =>
    dsimp only [phase1SortPack] at h; cases h

public theorem phase1SortPack_inj {s1 s2 : SmtSort} {sp : BitVec 64}
    (h1 : phase1SortPack s1 = some sp) (h2 : phase1SortPack s2 = some sp) :
    s1 = s2 := by
  rcases phase1SortPack_tag_lo h1 with
    ⟨rfl, _, ht1⟩ | ⟨rfl, _, ht1⟩ | ⟨rfl, _, ht1⟩ | ⟨w1, _, _, rfl, _, ht1, hl1⟩ |
    ⟨i1, _, rfl, _, ht1, hl1⟩ | ⟨d1, _, rfl, _, ht1, hl1⟩ <;>
  rcases phase1SortPack_tag_lo h2 with
    ⟨rfl, _, ht2⟩ | ⟨rfl, _, ht2⟩ | ⟨rfl, _, ht2⟩ | ⟨w2, _, _, rfl, _, ht2, hl2⟩ |
    ⟨i2, _, rfl, _, ht2, hl2⟩ | ⟨d2, _, rfl, _, ht2, hl2⟩
  all_goals try rfl
  all_goals try (rw [ht1] at ht2; exact absurd ht2 (by decide))
  · rw [← hl1, hl2]
  · rw [← hl1, hl2]
  · rw [← hl1, hl2]

public theorem phase1SortPack_eq_bool_iff {s : SmtSort} {sp : BitVec 64}
    (h : phase1SortPack s = some sp) :
    sp = 0#64 ↔ s = .bool := by
  constructor
  · intro hsp; subst hsp
    exact phase1SortPack_inj h rfl
  · rintro rfl
    exact Option.some.inj h.symm

public theorem phase1SortPack_eq_int_iff {s : SmtSort} {sp : BitVec 64}
    (h : phase1SortPack s = some sp) :
    sp = 0x0000000100000000#64 ↔ s = .int := by
  constructor
  · intro hsp; subst hsp
    exact phase1SortPack_inj h rfl
  · rintro rfl
    exact Option.some.inj h.symm

public theorem phase1SortPack_eq_real_iff {s : SmtSort} {sp : BitVec 64}
    (h : phase1SortPack s = some sp) :
    sp = 0x0000000200000000#64 ↔ s = .real := by
  constructor
  · intro hsp; subst hsp
    exact phase1SortPack_inj h rfl
  · rintro rfl
    exact Option.some.inj h.symm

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
      ⟨_, _, _, _, ht, _⟩ | ⟨_, _, _, _, ht, _⟩
    · rw [htag] at ht; exact absurd ht (by decide)
    · rw [htag] at ht; exact absurd ht (by decide)
    · rw [htag] at ht; exact absurd ht (by decide)
    · exact ⟨w, h1, h2, hs, hlo, hsp⟩
    · rw [htag] at ht; exact absurd ht (by decide)
    · rw [htag] at ht; exact absurd ht (by decide)
  · rintro ⟨w, _, hwM, _, _, rfl⟩
    have hw32 : w < 2 ^ 32 := by change w < 268435456 at hwM; omega
    exact (pack32_hi_lo 3#32 hw32).1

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
      ⟨_, _, _, _, ht, _⟩ | ⟨d, hd, hs, hsp, _, hlo⟩
    · rw [htag] at ht; exact absurd ht (by decide)
    · rw [htag] at ht; exact absurd ht (by decide)
    · rw [htag] at ht; exact absurd ht (by decide)
    · rw [htag] at ht; exact absurd ht (by decide)
    · rw [htag] at ht; exact absurd ht (by decide)
    · exact ⟨d, hd, hs, hlo, hsp⟩
  · rintro ⟨d, hd, _, _, rfl⟩
    exact (pack32_hi_lo 9#32 hd).1

private theorem phase1SortPack_mkBv {w : Nat} (hw1 : 1 ≤ w) (hwM : w < maxBvWidth) :
    phase1SortPack (.bv w) = some ((3#64 <<< 32) ||| BitVec.ofNat 64 w) := by
  dsimp only [phase1SortPack]
  simp only [hw1, hwM, and_self, ↓reduceIte]

/-! ## 2. Sort Table Resolution Bridge (`resolveSortTable?`) -/

private theorem resolveSortRec?_of_rawOneSortOk {acc : Array SmtSort} {sr : CpcSortRec}
    {r : SortRec} (hwire : sr.toWire? = some r) (hok : RawOneSortOk sr acc.size) :
    ∃ s : SmtSort,
      resolveSortRec? acc r = some s ∧
      phase1SortPack s =
        some ((BitVec.setWidth 64 sr.kind <<< 32) ||| BitVec.setWidth 64 sr.a) := by
  rcases CpcSortRec.toWire?_of_rawOneSortOk hok with ⟨r', hr', hself, hb0, hcases⟩
  rw [hwire] at hr'
  cases hr'
  dsimp only [resolveSortRec?]
  have hselfF : (r.self.toNat != acc.size) = false := bne_eq_false_iff_eq.mpr hself
  rw [hselfF]; simp only [Bool.false_eq_true, ↓reduceIte]
  rcases hcases with
    ⟨hkR, haR, hkS, haS⟩ | ⟨hkR, haR, hkS, haS⟩ | ⟨hkR, haR, hw1, hwM, hkS⟩ | ⟨hkR, haR, hkS⟩
  · refine ⟨.bool, ?_, ?_⟩
    · simp only [hkR, haR, hb0]; rfl
    · dsimp only [phase1SortPack]; simp only [hkS, haS]; rfl
  · refine ⟨.int, ?_, ?_⟩
    · simp only [hkR, haR, hb0]; rfl
    · dsimp only [phase1SortPack]; simp only [hkS, haS]; rfl
  · refine ⟨.bv sr.a.toNat, ?_, ?_⟩
    · have haNat : r.a.toNat = sr.a.toNat := by rw [haR]; rfl
      simp only [hkR, haNat, hw1, hwM, hb0, beq_self_eq_true, Bool.and_self]; rfl
    · dsimp only [phase1SortPack]
      simp only [hw1, hwM, and_self, ↓reduceIte, hkS, Option.some.injEq]
      congr 1
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, BitVec.toNat_setWidth]
  · refine ⟨.usort sr.a.toNat, ?_, ?_⟩
    · have haNat : r.a.toNat = sr.a.toNat := by rw [haR]; rfl
      simp only [hkR, haNat, hb0, beq_self_eq_true, ↓reduceIte]
    · dsimp only [phase1SortPack]
      simp only [sr.a.isLt, ↓reduceIte, hkS, Option.some.injEq]
      congr 1
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, BitVec.toNat_setWidth]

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
    exact ⟨initSorts, rfl, by simp, fun _ _ => rfl, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | cons r rs ih =>
    have h0ok := hraw 0 (Nat.zero_lt_succ _)
    have h0w := hwire 0 (Nat.zero_lt_succ _)
    simp only [Nat.add_zero, List.getElem_cons_zero] at h0ok h0w
    rcases resolveSortRec?_of_rawOneSortOk h0w h0ok with ⟨s, hsRes, hsPack⟩
    dsimp only [resolveSortTable?]
    rw [hsRes]
    have hrawTail : ∀ i < rs.length,
        RawOneSortOk (sortRecAt bs (64 + 16 * ((baseIdx + 1) + i)))
          ((initSorts.push s).size + i) := by
      intro i hi
      have h1 := hraw (i + 1) (Nat.succ_lt_succ hi)
      rw [Array.size_push]
      have ha1 : (baseIdx + 1) + i = baseIdx + (i + 1) := by omega
      have ha2 : (initSorts.size + 1) + i = initSorts.size + (i + 1) := by omega
      rwa [ha1, ha2]
    have hwireTail : ∀ i (hi : i < rs.length),
        (sortRecAt bs (64 + 16 * ((baseIdx + 1) + i))).toWire? = some rs[i] := by
      intro i hi
      have h1 := hwire (i + 1) (Nat.succ_lt_succ hi)
      have ha1 : (baseIdx + 1) + i = baseIdx + (i + 1) := by omega
      rw [ha1]; simpa using h1
    rcases ih (initSorts.push s) (baseIdx + 1) hrawTail hwireTail with
      ⟨outSorts, hout, hsz, hpre, hpost⟩
    rw [Array.size_push] at hsz
    refine ⟨outSorts, hout, by simp [List.length_cons]; omega, ?_, ?_⟩
    · intro i hi
      have hiPush : i < (initSorts.push s).size := by rw [Array.size_push]; omega
      rw [hpre i hiPush, Array.getElem?_eq_getElem hiPush, Array.getElem?_eq_getElem hi,
        Array.getElem_push_lt hi]
    · intro i hi
      cases i with
      | zero =>
        simp only [Nat.add_zero]
        have hiPush : initSorts.size < (initSorts.push s).size := by rw [Array.size_push]; omega
        refine ⟨s, ?_, hsPack⟩
        rw [hpre initSorts.size hiPush, Array.getElem?_eq_getElem hiPush, Array.getElem_push_eq]
      | succ j =>
        have hj : j < rs.length := Nat.lt_of_succ_lt_succ hi
        rcases hpost j hj with ⟨sj, hsjGet, hsjPack⟩
        have ha1 : baseIdx + (j + 1) = (baseIdx + 1) + j := by omega
        have ha2 : initSorts.size + (j + 1) = (initSorts.push s).size + j := by
          rw [Array.size_push]; omega
        refine ⟨sj, ?_, ?_⟩
        · rwa [ha2]
        · rwa [ha1]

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
          if h : sid < sorts.size then sorts[sid] else .bool)
  | 0, _, _, _ => rfl
  | cnt + 1, off, hbnd, hplt => by
    have hoffLt : off < localPool.size := by omega
    have h0 := hplt 0 (Nat.zero_lt_succ _)
    rw [Nat.add_zero] at h0
    have hpoolOff := hpool off hoffLt
    have hsidNat : localPool[off].toNat = u32AtBytes bs (poolWordOff + off) := by
      rw [hpoolOff, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (u32AtBytes_lt _ _)]
    have hsidLt : localPool[off].toNat < sorts.size := by rwa [hsidNat]
    have htailPlt : RawPoolLt bs (poolWordOff + (off + 1)) cnt sorts.size := by
      intro j hj
      have h1 := hplt (j + 1) (Nat.succ_lt_succ hj)
      have ha : poolWordOff + (off + 1) + j = poolWordOff + off + (j + 1) := by omega
      rwa [ha]
    dsimp only [resolvePoolSorts?, bind, Bind.bind, Option.bind]
    simp only [hoffLt, hsidLt, ↓reduceDIte]
    rw [resolvePoolSorts?_of_rawPoolLt poolWordOff hpool cnt (off + 1) (by omega) htailPlt]
    dsimp only
    congr 1
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [Nat.add_zero, h0, ↓reduceDIte]
    congr 1
    · congr 1
    · apply List.map_congr_left
      intro j _; dsimp only [Function.comp]
      have ha : poolWordOff + (off + 1) + j = poolWordOff + off + (j + 1) := by omega
      simp only [ha]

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
    exact ⟨initSyms, rfl, by simp, fun _ _ => rfl, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | cons r rs ih =>
    have h0ok := hraw 0 (Nat.zero_lt_succ _)
    have h0w := hwire 0 (Nat.zero_lt_succ _)
    simp only [Nat.add_zero, List.getElem_cons_zero] at h0ok h0w
    have hwEq := CpcSymRec.toWire?_of_rawOneSymOk h0ok
    rw [h0w] at hwEq
    have hrEq : r = ⟨UInt32.ofBitVec (symRecAt bs (symOff + 16 * baseIdx)).self_id,
        .funSym,
        (UInt32.ofBitVec (symRecAt bs (symOff + 16 * baseIdx)).kind_arity) >>> 8,
        UInt32.ofBitVec (symRecAt bs (symOff + 16 * baseIdx)).ret_sort,
        UInt32.ofBitVec (symRecAt bs (symOff + 16 * baseIdx)).arg_pool_off⟩ :=
      Option.some.inj hwEq
    rcases h0ok with ⟨hself, _, hretLt, hpoolBnd, hplt⟩
    let yr0 := symRecAt bs (symOff + 16 * baseIdx)
    have harNat : r.arity.toNat = (yr0.kind_arity >>> 8).toNat := by
      rw [hrEq]; simp only [UInt32.toNat_shiftRight, BitVec.toNat_ushiftRight]; rfl
    have harVal : SymRec.arityValid r.arity = true := by
      simp only [SymRec.arityValid, decide_eq_true_eq]
      change r.arity.toNat < 16777216
      rw [harNat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      have := yr0.kind_arity.isLt; omega
    have hrSelf : r.self.toNat = initSyms.size := by rw [hrEq]; exact hself
    have hrRet : r.retSort.toNat = yr0.ret_sort.toNat := by rw [hrEq]; rfl
    have hrOff : r.argPoolOff.toNat = yr0.arg_pool_off.toNat := by rw [hrEq]; rfl
    have hrKind : r.kind = .funSym := by rw [hrEq]
    have hps := resolvePoolSorts?_of_rawPoolLt (sorts := sorts) poolWordOff hpool
      r.arity.toNat r.argPoolOff.toNat (by rw [hrOff, harNat]; exact hpoolBnd)
      (by rw [hrOff, harNat]; exact hplt)
    have hres0 : resolveSymRec? localPool sorts initSyms r =
        some (.funSym,
          { args := (List.range r.arity.toNat).map fun j =>
              let sid := u32AtBytes bs (poolWordOff + r.argPoolOff.toNat + j)
              if h : sid < sorts.size then sorts[sid] else .bool
            ret := sorts[r.retSort.toNat]'(by rw [hrRet]; exact hretLt) }) := by
      dsimp only [resolveSymRec?, bind, Bind.bind, Option.bind]
      have hbadF : (r.self.toNat != initSyms.size || !SymRec.arityValid r.arity) = false := by
        simp [hrSelf, harVal]
      rw [hbadF]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hkF : (!((r.kind == .funSym) || (r.kind == .varSym && r.arity == 0))) = false := by
        rw [hrKind]; rfl
      rw [hkF]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hrRetLt : r.retSort.toNat < sorts.size := by rw [hrRet]; exact hretLt
      have hrPoolLe : r.argPoolOff.toNat + r.arity.toNat ≤ localPool.size := by
        rw [hrOff, harNat]; exact hpoolBnd
      simp only [hrRetLt, ↓reduceDIte, hrPoolLe, ↓reduceIte, hps, hrKind]
    dsimp only [resolveSymTable?]
    rw [hres0]
    let e0 : SymKind × FunSig :=
      (.funSym,
        { args := (List.range r.arity.toNat).map fun j =>
            let sid := u32AtBytes bs (poolWordOff + r.argPoolOff.toNat + j)
            if h : sid < sorts.size then sorts[sid] else .bool
          ret := sorts[r.retSort.toNat]'(by rw [hrRet]; exact hretLt) })
    have hrawTail : ∀ i < rs.length,
        RawOneSymOk bs poolWordOff localPool.size sorts.size ((initSyms.push e0).size + i)
          (symRecAt bs (symOff + 16 * ((baseIdx + 1) + i))) := by
      intro i hi
      have h1 := hraw (i + 1) (Nat.succ_lt_succ hi)
      rw [Array.size_push]
      have ha1 : (baseIdx + 1) + i = baseIdx + (i + 1) := by omega
      have ha2 : (initSyms.size + 1) + i = initSyms.size + (i + 1) := by omega
      rwa [ha1, ha2]
    have hwireTail : ∀ i (hi : i < rs.length),
        (symRecAt bs (symOff + 16 * ((baseIdx + 1) + i))).toWire? = some rs[i] := by
      intro i hi
      have h1 := hwire (i + 1) (Nat.succ_lt_succ hi)
      have ha1 : (baseIdx + 1) + i = baseIdx + (i + 1) := by omega
      rw [ha1]; simpa using h1
    rcases ih (initSyms.push e0) (baseIdx + 1) hrawTail hwireTail with
      ⟨outSyms, hout, hsz, hpre, hpost⟩
    rw [Array.size_push] at hsz
    refine ⟨outSyms, hout, by simp [List.length_cons]; omega, ?_, ?_⟩
    · intro i hi
      have hiPush : i < (initSyms.push e0).size := by rw [Array.size_push]; omega
      rw [hpre i hiPush, Array.getElem?_eq_getElem hiPush, Array.getElem?_eq_getElem hi,
        Array.getElem_push_lt hi]
    · intro i hi
      cases i with
      | zero =>
        simp only [Nat.add_zero]
        have hiPush : initSyms.size < (initSyms.push e0).size := by rw [Array.size_push]; omega
        have hrRetLt : r.retSort.toNat < sorts.size := by rw [hrRet]; exact hretLt
        refine ⟨e0, ?_, rfl, ?_, ?_, ?_⟩
        · rw [hpre initSyms.size hiPush, Array.getElem?_eq_getElem hiPush, Array.getElem_push_eq]
        · dsimp only [e0, yr0] at harNat ⊢; simp [harNat]
        · dsimp only [e0, yr0] at hrRet hretLt ⊢
          rw [Array.getElem?_eq_getElem hretLt]; congr 1; simp [hrRet]
        · intro j hj
          have hdomLt := hplt j hj
          dsimp only [yr0] at hdomLt harNat hrOff
          refine ⟨sorts[u32AtBytes bs (poolWordOff +
              (symRecAt bs (symOff + 16 * baseIdx)).arg_pool_off.toNat + j)]'hdomLt,
            Array.getElem?_eq_getElem hdomLt, ?_⟩
          dsimp only [e0]
          have hjAr : j < r.arity.toNat := by rwa [harNat]
          rw [List.getElem?_map, List.getElem?_range hjAr]
          simp [hrOff, hdomLt]
      | succ j =>
        have hj : j < rs.length := Nat.lt_of_succ_lt_succ hi
        rcases hpost j hj with ⟨ej, hejGet, hejKind, hejLen, hejRet, hejDom⟩
        have ha1 : baseIdx + (j + 1) = (baseIdx + 1) + j := by omega
        have ha2 : initSyms.size + (j + 1) = (initSyms.push e0).size + j := by
          rw [Array.size_push]; omega
        refine ⟨ej, ?_, hejKind, ?_, ?_, ?_⟩
        · rwa [ha2]
        · rwa [ha1]
        · rwa [ha1]
        · dsimp only at hejDom ⊢; rwa [ha1]

/-! ## 4. Pool/Literal Extractors & `checkOpTypingB` Helpers -/

public theorem allEqSort_eq_true_iff (s0 : SmtSort) :
    ∀ (ss : List SmtSort), allEqSort s0 ss = true ↔ ∀ s ∈ ss, s = s0
  | [] => ⟨fun _ _ h => absurd h (List.not_mem_nil), fun _ => rfl⟩
  | s :: ss => by
    dsimp only [allEqSort]
    simp only [Bool.and_eq_true, beq_iff_eq,
      allEqSort_eq_true_iff s0 ss, List.mem_cons, forall_eq_or_imp]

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
  | [x] => rfl
  | x :: y :: zs => by
    have hne : y :: zs ≠ [] := List.cons_ne_nil y zs
    have hgl : (x :: y :: zs).getLast? = (y :: zs).getLast? := by simp
    rw [hgl]
    exact nonZeroTopLimbB_eq_getLast (y :: zs)

public theorem extractLitLimbs?_of_raw {bs : List UInt8} {localLits : Array UInt64}
    (litOff : Nat)
    (hlits : ∀ i (hi : i < localLits.size),
      localLits[i] = UInt64.ofBitVec (u64AtByteOff bs litOff i))
    (off cnt : Nat) (hbnd : off + cnt ≤ localLits.size) :
    extractLitLimbs? localLits off cnt =
      some ((List.range cnt).map fun j => UInt64.ofBitVec (u64AtByteOff bs litOff (off + j))) := by
  let ls := (List.range cnt).map fun j => UInt64.ofBitVec (u64AtByteOff bs litOff (off + j))
  show extractLitLimbs? localLits off cnt = some ls
  have hlen : cnt = ls.length := by simp [ls]
  rw [hlen]
  apply extractLitLimbs?_of_getElem
  intro j hj
  simp only [ls, List.length_map, List.length_range] at hj
  have hoffLt : off + j < localLits.size := by omega
  rw [Array.getElem?_eq_getElem hoffLt, hlits (off + j) hoffLt]
  simp [ls, hj]

public theorem extractPoolChildren?_of_rawPoolLt {bs : List UInt8}
    {localPool : Array UInt32} (poolWordOff : Nat)
    (hpool : ∀ i (hi : i < localPool.size),
      localPool[i] = UInt32.ofNat (u32AtBytes bs (poolWordOff + i))) :
    ∀ (cnt off bound : Nat),
      off + cnt ≤ localPool.size →
      RawPoolLt bs (poolWordOff + off) cnt bound →
      extractPoolChildren? localPool bound off cnt =
        some ((List.range cnt).map fun j => u32AtBytes bs (poolWordOff + off + j))
  | 0, _, _, _, _ => rfl
  | cnt + 1, off, bound, hbnd, hplt => by
    have hoffLt : off < localPool.size := by omega
    have h0 := hplt 0 (Nat.zero_lt_succ _)
    rw [Nat.add_zero] at h0
    have hcidEq : localPool[off].toNat = u32AtBytes bs (poolWordOff + off) := by
      rw [hpool off hoffLt, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (u32AtBytes_lt _ _)]
    have hcidLt : localPool[off].toNat < bound := by rwa [hcidEq]
    have htailPlt : RawPoolLt bs (poolWordOff + (off + 1)) cnt bound := by
      intro j hj
      have h1 := hplt (j + 1) (Nat.succ_lt_succ hj)
      have ha : poolWordOff + (off + 1) + j = poolWordOff + off + (j + 1) := by omega
      rwa [ha]
    dsimp only [extractPoolChildren?, bind, Bind.bind, Option.bind]
    simp only [hoffLt, ↓reduceDIte, hcidLt, ↓reduceIte]
    rw [extractPoolChildren?_of_rawPoolLt poolWordOff hpool cnt (off + 1) bound
      (by omega) htailPlt]
    dsimp only
    congr 1
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, hcidEq]
    simp only [Nat.add_zero]
    congr 1
    apply List.map_congr_left
    intro j _; dsimp only [Function.comp]; congr 1; omega

/-! ## 5. Operator Typing Bridges (`RawOp{Core,Int,BvSimple,BvIdx}Ok` → `checkOpTypingB`) -/

public theorem nonArr4_of_eq {sp v : BitVec 64} (h : sp = v) (hv : (v >>> 32) ≠ 4#64) :
    (sp >>> 32) ≠ 4#64 := h ▸ hv

private theorem mkBv_tag3_ne4_loc (w : Nat) (hwM : w < maxBvWidth) :
    ((((3#64 <<< 32) ||| BitVec.ofNat 64 w) : BitVec 64) >>> 32) ≠ 4#64 := by
  by_cases hw0 : w = 0
  · subst hw0; decide
  · rcases phase1SortPack_tag_lo (phase1SortPack_mkBv (w := w) (by omega) hwM) with
      ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, _, _, _, _, ht, _⟩ |
      ⟨_, _, h, _, _, _⟩ | ⟨_, _, h, _, _, _⟩ <;>
      first | cases h | (rw [ht]; decide)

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
    have hP : checkOpTypingB acc .boolTrue [] .bool = true := by dsimp only [checkOpTypingB]; simp
    rcases hTF with rfl | rfl
    · exact ⟨.boolTrue, rfl, rfl, rfl, hP⟩
    · exact ⟨.boolFalse, rfl, rfl, rfl, hP⟩
  · obtain rfl := hdBool hdB
    have hc0Lt := hchLt c0 (List.mem_cons_self ..)
    have hs0 := hcBool hc0Lt hsp0
    exact ⟨.not, rfl, rfl, rfl, by dsimp only [checkOpTypingB]; simp [hc0Lt, hs0]⟩
  · obtain rfl := hdBool hdB
    have hallB : allEqSort .bool
        (children.map fun c => if h : c < acc.size then acc[c].sort else .bool) = true := by
      rw [allEqSort_eq_true_iff]; intro s hs; rw [List.mem_map] at hs
      rcases hs with ⟨c, hcMem, rfl⟩; have hcLt := hchLt c hcMem; simp only [hcLt, ↓reduceDIte]
      exact hcBool hcLt (hall c hcMem)
    have hP : checkOpTypingB acc .and children .bool = true := by
      dsimp only [checkOpTypingB]; simp [hlen2, decide_true, hallB]
    rcases hAOX with rfl | rfl | rfl
    · exact ⟨.and, rfl, rfl, rfl, hP⟩
    · exact ⟨.or, rfl, rfl, rfl, hP⟩
    · exact ⟨.xor, rfl, rfl, rfl, hP⟩
  · obtain rfl := hdBool hdB
    have hc0Lt := hchLt c0 (List.mem_cons_self ..)
    have hc1Lt := hchLt c1 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hs0 := hcBool hc0Lt hsp0; have hs1 := hcBool hc1Lt hsp1
    exact ⟨.implies, rfl, rfl, rfl, by dsimp only [checkOpTypingB]; simp [hc0Lt, hc1Lt, hs0, hs1]⟩
  · obtain rfl := hdBool hdB; subst hcons
    rcases rest with _ | ⟨c1, rs⟩
    · simp only [List.length_cons, List.length_nil] at hlen2; omega
    · have hc0Lt := hchLt c0 (List.mem_cons_self ..)
      have hc1Lt := hchLt c1 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      have hallS : allEqSort acc[c0].sort
          (acc[c1].sort :: (rs.map fun c =>
            if h : c < acc.size then acc[c].sort else .bool)) = true := by
        rw [allEqSort_eq_true_iff]; intro s hs
        rcases List.mem_cons.mp hs with rfl | hrs
        · exact heqEq hED c0 (c1 :: rs) rfl c1 (List.mem_cons_self ..)
            (hall c1 (List.mem_cons_of_mem _ (List.mem_cons_self ..))) hc1Lt hc0Lt
        · rw [List.mem_map] at hrs; rcases hrs with ⟨c, hcRs, rfl⟩
          have hcMem : c ∈ c0 :: c1 :: rs := by simp only [List.mem_cons, hcRs, or_true]
          have hcLt := hchLt c hcMem; simp only [hcLt, ↓reduceDIte]
          exact heqEq hED c0 (c1 :: rs) rfl c (List.mem_cons_of_mem _ hcRs)
            (hall c hcMem) hcLt hc0Lt
      have hP : checkOpTypingB acc .eq (c0 :: c1 :: rs) .bool = true := by
        dsimp only [checkOpTypingB]; simp [hc0Lt, hc1Lt, hallS]
      rcases hED with rfl | rfl
      · exact ⟨.eq, rfl, rfl, rfl, hP⟩
      · exact ⟨.distinct, rfl, rfl, rfl, hP⟩
  · have hc0Lt := hchLt c0 (List.mem_cons_self ..)
    have hc1Lt := hchLt c1 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hc2Lt := hchLt c2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have hs0 := hcBool hc0Lt hsp0
    rcases hiteEq rfl c0 c1 c2 rfl (hsp2.trans hd1.symm) hd1 hc1Lt hc2Lt with ⟨hd1S, hs21⟩
    exact ⟨.ite, rfl, rfl, rfl,
      by dsimp only [checkOpTypingB]; simp [hc0Lt, hc1Lt, hc2Lt, hs0, hs21, hd1S]⟩
  · have hc0Lt := hchLt c0 (List.mem_cons_self ..)
    have hd0S := hpurEq rfl c0 rfl hd0 hc0Lt
    exact ⟨.purify, rfl, rfl, rfl, by dsimp only [checkOpTypingB]; simp [hc0Lt, hd0S]⟩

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
  have hcInt {c : Nat} (hc : c < acc.size) (hs : rawNodeSpack in0 cert c = 0x0000000100000000#64) :
      acc[c].sort = .int :=
    (phase1SortPack_eq_int_iff (hchSp c hc (nonArr4_of_eq hs (by decide)))).mp hs
  dsimp only [RawOpIntOk] at hok
  rcases hok with
    ⟨hU1, c0, rfl, hdI, hsp0⟩ | ⟨rfl, c0, rfl, hdB, hsp0⟩ | ⟨hAM, hlen2, hdI, hall⟩ |
    ⟨hlo, hhi, c0, c1, rfl, hdI, hsp0, hsp1⟩ | ⟨hlo, hhi, c0, c1, rfl, hdB, hsp0, hsp1⟩
  · obtain rfl := (phase1SortPack_eq_int_iff (hdecl (nonArr4_of_eq hdI (by decide)))).mp hdI
    have hc0Lt := hchLt c0 (List.mem_cons_self ..); have hs0 := hcInt hc0Lt hsp0
    have hP : checkOpTypingB acc .intNegOp [c0] .int = true := by
      dsimp only [checkOpTypingB]; simp [hc0Lt, hs0]
    rcases hU1 with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨.intNegOp, rfl, rfl, rfl, hP⟩
    · exact ⟨.intAbs, rfl, rfl, rfl, hP⟩
    · exact ⟨.intPow2, rfl, rfl, rfl, hP⟩
    · exact ⟨.intLog2, rfl, rfl, rfl, hP⟩
    · exact ⟨.intDivByZero, rfl, rfl, rfl, hP⟩
    · exact ⟨.modByZero, rfl, rfl, rfl, hP⟩
  · obtain rfl := (phase1SortPack_eq_bool_iff (hdecl (nonArr4_of_eq hdB (by decide)))).mp hdB
    have hc0Lt := hchLt c0 (List.mem_cons_self ..); have hs0 := hcInt hc0Lt hsp0
    exact ⟨.intIsPow2, rfl, rfl, rfl, by dsimp only [checkOpTypingB]; simp [hc0Lt, hs0]⟩
  · obtain rfl := (phase1SortPack_eq_int_iff (hdecl (nonArr4_of_eq hdI (by decide)))).mp hdI
    have hallI : allEqSort .int
        (children.map fun c => if h : c < acc.size then acc[c].sort else .bool) = true := by
      rw [allEqSort_eq_true_iff]; intro s hs; rw [List.mem_map] at hs
      rcases hs with ⟨c, hcMem, rfl⟩; have hcLt := hchLt c hcMem; simp only [hcLt, ↓reduceDIte]
      exact hcInt hcLt (hall c hcMem)
    have hP : checkOpTypingB acc .intAdd children .int = true := by
      dsimp only [checkOpTypingB]; simp [hlen2, decide_true, hallI]
    rcases hAM with rfl | rfl
    · exact ⟨.intAdd, rfl, rfl, rfl, hP⟩
    · exact ⟨.intMul, rfl, rfl, rfl, hP⟩
  · obtain rfl := (phase1SortPack_eq_int_iff (hdecl (nonArr4_of_eq hdI (by decide)))).mp hdI
    have hc0Lt := hchLt c0 (List.mem_cons_self ..)
    have hc1Lt := hchLt c1 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hs0 := hcInt hc0Lt hsp0; have hs1 := hcInt hc1Lt hsp1
    have hP : checkOpTypingB acc .intSub [c0, c1] .int = true := by
      dsimp only [checkOpTypingB]; simp [hc0Lt, hc1Lt, hs0, hs1]
    rcases (show op.toNat = 0x23 ∨ op.toNat = 0x24 ∨ op.toNat = 0x25 ∨
        op.toNat = 0x26 ∨ op.toNat = 0x27 ∨ op.toNat = 0x28 by omega) with
      h1 | h1 | h1 | h1 | h1 | h1
    · rw [h1]; exact ⟨.intSub, rfl, rfl, rfl, hP⟩
    · rw [h1]; exact ⟨.intMul, rfl, rfl, rfl, by
        dsimp only [checkOpTypingB]
        simp [allEqSort, List.length_cons, List.length_nil, decide_true, hc0Lt, hc1Lt, hs0, hs1]⟩
    · rw [h1]; exact ⟨.intDiv, rfl, rfl, rfl, hP⟩
    · rw [h1]; exact ⟨.intMod, rfl, rfl, rfl, hP⟩
    · rw [h1]; exact ⟨.intDivTotal, rfl, rfl, rfl, hP⟩
    · rw [h1]; exact ⟨.intModTotal, rfl, rfl, rfl, hP⟩
  · obtain rfl := (phase1SortPack_eq_bool_iff (hdecl (nonArr4_of_eq hdB (by decide)))).mp hdB
    have hc0Lt := hchLt c0 (List.mem_cons_self ..)
    have hc1Lt := hchLt c1 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hs0 := hcInt hc0Lt hsp0; have hs1 := hcInt hc1Lt hsp1
    have hP : checkOpTypingB acc .intLe [c0, c1] .bool = true := by
      dsimp only [checkOpTypingB]; simp [hc0Lt, hc1Lt, hs0, hs1]
    rcases (show op.toNat = 0x29 ∨ op.toNat = 0x2A ∨ op.toNat = 0x2B ∨ op.toNat = 0x2C
        by omega) with h1 | h1 | h1 | h1 <;> rw [h1]
    · exact ⟨.intLe, rfl, rfl, rfl, hP⟩
    · exact ⟨.intLt, rfl, rfl, rfl, hP⟩
    · exact ⟨.intGe, rfl, rfl, rfl, hP⟩
    · exact ⟨.intGt, rfl, rfl, rfl, hP⟩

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
  dsimp only [RawOpBvSimpleOk] at hok
  rcases hok with ⟨c0, rest, hcons, hbv0, hcases⟩
  have hc0Lt := hchLt c0 (by rw [hcons]; exact List.mem_cons_self ..)
  have hc0Ne4 : (rawNodeSpack in0 cert c0 >>> 32) ≠ 4#64 := by rw [hbv0]; decide
  have hc0Pk := hchSp c0 hc0Lt hc0Ne4
  rcases (phase1SortPack_bv_tag_iff hc0Pk).mp hbv0 with ⟨w0, hw0_1, hw0_M, hs0, _, _⟩
  rcases hcases with
    ⟨hG1, rfl, hdEq⟩ | ⟨rfl, rfl, hdB⟩ | ⟨hG3, rfl, hdI⟩ | ⟨hG4, hrNe, hdEq, hall⟩ |
    ⟨hG5, c1, rfl, hdEq, hsp1⟩ | ⟨rfl, c1, rfl, hd1, hsp1⟩ |
    ⟨rfl, hrNe, hbvAll, htw1, htwM, hdTw⟩ | ⟨hlo, hhi, c1, rfl, hdB, hsp1⟩
  · subst hcons
    have hd : declSort = .bv w0 :=
      phase1SortPack_inj (by have h := hdecl (nonArr4_of_eq hdEq hc0Ne4); rwa [hdEq] at h)
        (by rwa [← hs0])
    subst hd
    have hP : checkOpTypingB acc .bvnot [c0] (.bv w0) = true := by
      dsimp only [checkOpTypingB]; simp [hc0Lt, hs0]
    rcases hG1 with rfl | rfl
    · exact ⟨.bvnot, rfl, rfl, rfl, hP⟩
    · exact ⟨.bvneg, rfl, rfl, rfl, hP⟩
  · subst hcons
    obtain rfl := (phase1SortPack_eq_bool_iff (hdecl (nonArr4_of_eq hdB (by decide)))).mp hdB
    exact ⟨.bvnego, rfl, rfl, rfl, by dsimp only [checkOpTypingB]; simp [hc0Lt, hs0]⟩
  · subst hcons
    obtain rfl := (phase1SortPack_eq_int_iff (hdecl (nonArr4_of_eq hdI (by decide)))).mp hdI
    have hP : checkOpTypingB acc .ubvToInt [c0] .int = true := by
      dsimp only [checkOpTypingB]; simp [hc0Lt, hs0]
    rcases hG3 with rfl | rfl | rfl
    · exact ⟨.ubvToInt, rfl, rfl, rfl, hP⟩
    · exact ⟨.sbvToInt, rfl, rfl, rfl, hP⟩
    · exact ⟨.bvSize, rfl, rfl, rfl, hP⟩
  · have hd : declSort = .bv w0 :=
      phase1SortPack_inj (by have h := hdecl (nonArr4_of_eq hdEq hc0Ne4); rwa [hdEq] at h)
        (by rwa [← hs0])
    subst hd
    rcases rest with _ | ⟨c1, rs⟩
    · exact absurd rfl hrNe
    · subst hcons
      have hc1Lt := hchLt c1 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      have hallS : allEqSort (.bv w0)
          (acc[c1].sort :: (rs.map fun c =>
            if h : c < acc.size then acc[c].sort else .bool)) = true := by
        rw [allEqSort_eq_true_iff]; intro s hs
        rcases List.mem_cons.mp hs with rfl | hrs
        · have he1 := hall c1 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
          exact phase1SortPack_inj
            (by have h := hchSp c1 hc1Lt (by rw [he1]; exact hc0Ne4); rwa [he1] at h)
            (by rwa [← hs0])
        · rw [List.mem_map] at hrs; rcases hrs with ⟨c, hcRs, rfl⟩
          have hcMem : c ∈ c0 :: c1 :: rs := by simp only [List.mem_cons, hcRs, or_true]
          have hcLt := hchLt c hcMem; simp only [hcLt, ↓reduceDIte]
          have hec := hall c hcMem
          exact phase1SortPack_inj
            (by have h := hchSp c hcLt (by rw [hec]; exact hc0Ne4); rwa [hec] at h)
            (by rwa [← hs0])
      have hP : checkOpTypingB acc .bvand (c0 :: c1 :: rs) (.bv w0) = true := by
        dsimp only [checkOpTypingB]; simp [hc0Lt, hc1Lt, hs0, hallS]
      rcases hG4 with rfl | rfl | rfl | rfl | rfl
      · exact ⟨.bvand, rfl, rfl, rfl, hP⟩
      · exact ⟨.bvor, rfl, rfl, rfl, hP⟩
      · exact ⟨.bvxor, rfl, rfl, rfl, hP⟩
      · exact ⟨.bvadd, rfl, rfl, rfl, hP⟩
      · exact ⟨.bvmul, rfl, rfl, rfl, hP⟩
  · subst hcons
    have hc1Lt := hchLt c1 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hd : declSort = .bv w0 :=
      phase1SortPack_inj (by have h := hdecl (nonArr4_of_eq hdEq hc0Ne4); rwa [hdEq] at h)
        (by rwa [← hs0])
    have hs1 : acc[c1].sort = .bv w0 :=
      phase1SortPack_inj
        (by have h := hchSp c1 hc1Lt (by rw [hsp1]; exact hc0Ne4); rwa [hsp1] at h)
        (by rwa [← hs0])
    subst hd
    have hP : checkOpTypingB acc .bvnand [c0, c1] (.bv w0) = true := by
      dsimp only [checkOpTypingB]; simp [hc0Lt, hc1Lt, hs0, hs1]
    rcases (show op.toNat = 0x46 ∨ op.toNat = 0x47 ∨ op.toNat = 0x48 ∨ op.toNat = 0x4A ∨
        op.toNat = 0x4C ∨ op.toNat = 0x4D ∨ op.toNat = 0x4E ∨ op.toNat = 0x4F ∨
        op.toNat = 0x50 ∨ op.toNat = 0x51 ∨ op.toNat = 0x52 ∨ op.toNat = 0x53 by
          rcases hG5 with ⟨_, _⟩ | rfl | ⟨_, _⟩
          · omega
          · exact .inr (.inr (.inr (.inl rfl)))
          · omega) with
      h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> rw [h1]
    · exact ⟨.bvnand, rfl, rfl, rfl, hP⟩
    · exact ⟨.bvnor, rfl, rfl, rfl, hP⟩
    · exact ⟨.bvxnor, rfl, rfl, rfl, hP⟩
    · exact ⟨.bvsub, rfl, rfl, rfl, hP⟩
    · exact ⟨.bvudiv, rfl, rfl, rfl, hP⟩
    · exact ⟨.bvurem, rfl, rfl, rfl, hP⟩
    · exact ⟨.bvsdiv, rfl, rfl, rfl, hP⟩
    · exact ⟨.bvsrem, rfl, rfl, rfl, hP⟩
    · exact ⟨.bvsmod, rfl, rfl, rfl, hP⟩
    · exact ⟨.bvshl, rfl, rfl, rfl, hP⟩
    · exact ⟨.bvlshr, rfl, rfl, rfl, hP⟩
    · exact ⟨.bvashr, rfl, rfl, rfl, hP⟩
  · subst hcons
    have hc1Lt := hchLt c1 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hd : declSort = .bv 1 :=
      phase1SortPack_inj (by have h := hdecl (nonArr4_of_eq hd1 (by decide)); rwa [hd1] at h)
        (phase1SortPack_mkBv (by decide) (by decide))
    have hs1 : acc[c1].sort = .bv w0 :=
      phase1SortPack_inj
        (by have h := hchSp c1 hc1Lt (by rw [hsp1]; exact hc0Ne4); rwa [hsp1] at h)
        (by rwa [← hs0])
    subst hd
    exact ⟨.bvcomp, rfl, rfl, rfl, by dsimp only [checkOpTypingB]; simp [hc0Lt, hc1Lt, hs0, hs1]⟩
  · let wOf (c : Nat) : Nat := (BitVec.setWidth 32 (rawNodeSpack in0 cert c)).toNat
    have hmapBv : (children.map fun c => if h : c < acc.size then acc[c].sort else .bool) =
        (children.map wOf).map SmtSort.bv := by
      rw [List.map_map]; apply List.map_congr_left; intro c hcMem
      have hcLt := hchLt c hcMem; dsimp only [Function.comp, wOf]; simp only [hcLt, ↓reduceDIte]
      have hbc := hbvAll c hcMem
      rcases (phase1SortPack_bv_tag_iff (hchSp c hcLt (by rw [hbc]; decide))).mp hbc with
        ⟨_, _, _, hsc, hloc, _⟩
      rw [hsc, hloc]
    have hd : declSort = .bv (children.map wOf).sum :=
      phase1SortPack_inj
        (by have h := hdecl (nonArr4_of_eq hdTw (mkBv_tag3_ne4_loc _ htwM)); rwa [hdTw] at h)
        (phase1SortPack_mkBv htw1 htwM)
    subst hd
    rcases rest with _ | ⟨c1, rs⟩
    · exact absurd rfl hrNe
    · subst hcons
      refine ⟨.bvconcat, rfl, rfl, rfl, ?_⟩
      dsimp only [checkOpTypingB]
      have hlenNotLt : ¬ (c0 :: c1 :: rs).length < 2 := by
        simp only [List.length_cons, Nat.not_lt]; omega
      simp only [hlenNotLt, ↓reduceIte, hmapBv]
      have hconsMap : List.map wOf (c0 :: c1 :: rs) = wOf c0 :: List.map wOf (c1 :: rs) := rfl
      rw [hconsMap, sumBvWidths?_map_bv]
      dsimp only [wOf] at htw1 htwM ⊢
      simp only [List.map_cons, Bool.and_eq_true, decide_eq_true_eq, beq_self_eq_true,
        and_true] at htw1 htwM ⊢
      exact ⟨htw1, htwM⟩
  · subst hcons
    have hc1Lt := hchLt c1 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    obtain rfl := (phase1SortPack_eq_bool_iff (hdecl (nonArr4_of_eq hdB (by decide)))).mp hdB
    have hs1 : acc[c1].sort = .bv w0 :=
      phase1SortPack_inj
        (by have h := hchSp c1 hc1Lt (by rw [hsp1]; exact hc0Ne4); rwa [hsp1] at h)
        (by rwa [← hs0])
    have hP : checkOpTypingB acc .bvult [c0, c1] .bool = true := by
      dsimp only [checkOpTypingB]; simp [hc0Lt, hc1Lt, hs0, hs1]
    rcases (show op.toNat = 0x5C ∨ op.toNat = 0x5D ∨ op.toNat = 0x5E ∨ op.toNat = 0x5F ∨
        op.toNat = 0x60 ∨ op.toNat = 0x61 ∨ op.toNat = 0x62 ∨ op.toNat = 0x63 ∨
        op.toNat = 0x64 ∨ op.toNat = 0x65 ∨ op.toNat = 0x66 ∨ op.toNat = 0x67 ∨
        op.toNat = 0x68 ∨ op.toNat = 0x69 ∨ op.toNat = 0x6A by omega) with
      h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> rw [h1]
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
    have hsHi := hcInt hHiLt hspHi; have hsLo := hcInt hLoLt hspLo
    rcases (phase1SortPack_bv_tag_iff (hchSp cBv hBvLt (by rw [hbv]; decide))).mp hbv with
      ⟨w, _, hwM, hsBv, hloBv, _⟩
    rw [hloBv] at hhiLtW
    have hhiSmall : (rawNodeNatLitCode in0 cert cHi).toNat < 0xFFFFFFFFFFFFFFFE := by
      change w < 268435456 at hwM; omega
    have hnHi := hchNatVal cHi hHiLt hhiSmall
    have hnLo := hchNatVal cLo hLoLt (by omega)
    have houtM : (rawNodeNatLitCode in0 cert cHi).toNat -
        (rawNodeNatLitCode in0 cert cLo).toNat + 1 < maxBvWidth := by
      change _ < 268435456; change w < 268435456 at hwM; omega
    have hd : declSort = .bv ((rawNodeNatLitCode in0 cert cHi).toNat -
        (rawNodeNatLitCode in0 cert cLo).toNat + 1) :=
      phase1SortPack_inj
        (by have h := hdecl (nonArr4_of_eq hdEq (mkBv_tag3_ne4_loc _ houtM)); rwa [hdEq] at h)
        (phase1SortPack_mkBv (by omega) houtM)
    subst hd
    exact ⟨.bvextract, rfl, rfl, rfl, by
      dsimp only [checkOpTypingB]
      simp [hHiLt, hLoLt, hBvLt, hsHi, hsLo, hsBv, hnHi, hnLo, hloLeHi, hhiLtW, decide_true]⟩
  · have hWLt := hchLt cW (List.mem_cons_self ..)
    have hILt := hchLt cInt (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hsW := hcInt hWLt hspW; have hsI := hcInt hILt hspI
    have hnW := hchNatVal cW hWLt (by change _ < 268435456 at hwM; omega)
    have hd : declSort = .bv (rawNodeNatLitCode in0 cert cW).toNat :=
      phase1SortPack_inj
        (by have h := hdecl (nonArr4_of_eq hdEq (mkBv_tag3_ne4_loc _ hwM)); rwa [hdEq] at h)
        (phase1SortPack_mkBv hw1 hwM)
    subst hd
    exact ⟨.intToBv, rfl, rfl, rfl, by
      dsimp only [checkOpTypingB]; simp [hWLt, hILt, hsW, hsI, hnW, hw1, hwM, decide_true]⟩
  · have hKLt := hchLt cK (List.mem_cons_self ..)
    have hBvLt := hchLt cBv (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hsK := hcInt hKLt hspK
    rcases (phase1SortPack_bv_tag_iff (hchSp cBv hBvLt (by rw [hbv]; decide))).mp hbv with
      ⟨w, hw1, _, hsBv, hloBv, _⟩
    rw [hloBv] at hwkM hdEq
    have hnK := hchNatVal cK hKLt (by change _ < 268435456 at hkM; omega)
    have hd : declSort = .bv (w + (rawNodeNatLitCode in0 cert cK).toNat) :=
      phase1SortPack_inj
        (by have h := hdecl (nonArr4_of_eq hdEq (mkBv_tag3_ne4_loc _ hwkM)); rwa [hdEq] at h)
        (phase1SortPack_mkBv (by omega) hwkM)
    subst hd
    have hP : checkOpTypingB acc .bvZeroExtend [cK, cBv]
        (.bv (w + (rawNodeNatLitCode in0 cert cK).toNat)) = true := by
      dsimp only [checkOpTypingB]; simp [hKLt, hBvLt, hsK, hsBv, hnK, hwkM, decide_true]
    rcases hZS with rfl | rfl
    · exact ⟨.bvZeroExtend, rfl, rfl, rfl, hP⟩
    · exact ⟨.bvSignExtend, rfl, rfl, rfl, hP⟩
  · have hKLt := hchLt cK (List.mem_cons_self ..)
    have hBvLt := hchLt cBv (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hsK := hcInt hKLt hspK
    rcases (phase1SortPack_bv_tag_iff (hchSp cBv hBvLt (by rw [hbv]; decide))).mp hbv with
      ⟨w, hw1, _, hsBv, hloBv, _⟩
    rw [hloBv] at hwkM hdEq
    have hnK := hchNatVal cK hKLt (by change _ < 268435456 at hkM; omega)
    have hd : declSort = .bv (w * (rawNodeNatLitCode in0 cert cK).toNat) :=
      phase1SortPack_inj
        (by have h := hdecl (nonArr4_of_eq hdEq (mkBv_tag3_ne4_loc _ hwkM)); rwa [hdEq] at h)
        (phase1SortPack_mkBv (Nat.mul_pos hw1 hk1) hwkM)
    subst hd
    exact ⟨.bvRepeat, rfl, rfl, rfl, by
      dsimp only [checkOpTypingB]; simp [hKLt, hBvLt, hsK, hsBv, hnK, hk1, hwkM, decide_true]⟩
  · have hKLt := hchLt cK (List.mem_cons_self ..)
    have hBvLt := hchLt cBv (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hsK := hcInt hKLt hspK
    have hbvPk := hchSp cBv hBvLt (by rw [hbv]; decide)
    rcases (phase1SortPack_bv_tag_iff hbvPk).mp hbv with ⟨w, _, _, hsBv, _, _⟩
    have hnSome := hchNatSome cK hKLt hkNeBad
    have hd : declSort = .bv w :=
      phase1SortPack_inj
        (by have h := hdecl (nonArr4_of_eq hdEq (by rw [hbv]; decide)); rwa [hdEq] at h)
        (by rwa [← hsBv])
    subst hd
    have hP : checkOpTypingB acc .bvRotateLeft [cK, cBv] (.bv w) = true := by
      dsimp only [checkOpTypingB]; simp [hKLt, hBvLt, hsK, hsBv, hnSome]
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
