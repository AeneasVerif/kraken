/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.PipeInv
import LeanQbe.T.Examples.Quartz.Elab.Notation
meta import LeanQbe.T.Examples.Quartz.Elab.Notation

@[expose] public section

/-!
# Baochip-1x ICache-Bus Coupling, Refill Coherence & Tag-Uniqueness Preservation
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.ICacheCoh`)

100% Kraken-free (`0` `Kraken.*` imports, `<= std3`, `0` `sorry`, `0` `native_decide`,
`0` `bv_decide`, `0` warnings) 1-step preservation of `ICacheCodeCoherent`, Port-E1 IBus burst
lockstep (`icLdrValid = 0 → env.burstActive = false`), and 4-way ICache tag uniqueness across
live `CoreBusStep` (`icacheBusInv_of_cleanEntry`, `icacheNoTagError_preserve`,
`icacheBusInv_preserve`), plus `env'.codeMem = env.codeMem`.
-/

set_option autoImplicit false
set_option maxRecDepth 200000

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines

open LeanQbe.T.Examples.Quartz Elab Backend
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc AxiTypes
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv Core
open LeanQbe.T.Examples.Quartz.Bao1x.Verify QuartzSimp SramModel
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs CacheSpecs CsrMmuSpecs
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants Rv32IsaSpec CoreInv CoreBridge
  CoreInvConcrete CoreInvPreservation

/-! ## 1. BitVec, Byte-Extraction & Unmasked SRAM Helpers -/

private theorem bv1_or_eq_one_iff (a b : BitVec 1) : (a ||| b) = 1#1 ↔ a = 1#1 ∨ b = 1#1 := by
  rcases bv1_cases a with rfl | rfl <;> rcases bv1_cases b with rfl | rfl <;> decide
private theorem bv1_or_eq_zero_iff (a b : BitVec 1) : (a ||| b) = 0#1 ↔ a = 0#1 ∧ b = 0#1 := by
  rcases bv1_cases a with rfl | rfl <;> rcases bv1_cases b with rfl | rfl <;> decide
private theorem bv1_not_eq_zero_iff (a : BitVec 1) : BitVec.ofBool (a == 0#1) = 0#1 ↔ a = 1#1 := by
  rcases bv1_cases a with rfl | rfl <;> decide
private theorem bv1_double_not (a : BitVec 1) :
    BitVec.ofBool (BitVec.ofBool (a == 0#1) == 0#1) = a := by
  rcases bv1_cases a with rfl | rfl <;> decide
private theorem bv_append_toNat {m n : Nat} (x : BitVec m) (y : BitVec n) :
    (x ++ y).toNat = x.toNat * 2 ^ n + y.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt y.isLt, Nat.shiftLeft_eq]

private theorem bv_readWord32_byte_eq (mem : PhysMem) (addr : BitVec 32) (j : Fin 4) :
    (mem.readWord32 addr).extractLsb' (8 * j.val) 8 = mem (addr + BitVec.ofNat 32 j.val) := by
  rcases j with ⟨jv, hj⟩; match jv, hj with
  | 0, _ =>
    simp only [Nat.mul_zero, BitVec.add_zero]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [PhysMem.readWord32, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
      hi, decide_true, Bool.true_and, Nat.zero_add, ↓reduceIte]
  | 1, _ | 2, _ | 3, _ =>
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [PhysMem.readWord32, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
      hi, decide_true, Bool.true_and]; grind

private theorem bv_readWord64_byte_eq (mem : PhysMem) (addr : BitVec 32) (j : Fin 8) :
    (readWord64 mem addr).extractLsb' (8 * j.val) 8 = mem (addr + BitVec.ofNat 32 j.val) := by
  by_cases h4 : j.val < 4
  · have hEq : (readWord64 mem addr).extractLsb' (8 * j.val) 8 =
        (mem.readWord32 addr).extractLsb' (8 * j.val) 8 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [readWord64, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
        hi, decide_true, Bool.true_and, show 8 * j.val + i < 32 by omega, ↓reduceIte]
    rw [hEq, bv_readWord32_byte_eq mem addr ⟨j.val, h4⟩]
  · have hEq : (readWord64 mem addr).extractLsb' (8 * j.val) 8 =
        (mem.readWord32 (addr + 4#32)).extractLsb' (8 * (j.val - 4)) 8 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [readWord64, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
        hi, decide_true, Bool.true_and, show ¬(8 * j.val + i < 32) by omega, ↓reduceIte,
        show 8 * j.val + i - 32 = 8 * (j.val - 4) + i by omega]
    rw [hEq, bv_readWord32_byte_eq mem (addr + 4#32) ⟨j.val - 4, by omega⟩]
    congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
private theorem bv_lineAddr_add_beat (lineAddr : BitVec 27) (b : Fin 4) :
    BitVec.cast (by decide : 27 + 5 = 32) (lineAddr ++ 0#5) + BitVec.ofNat 32 (8 * b.val) =
      BitVec.cast (by decide : 27 + 2 + 3 = 32) ((lineAddr ++ BitVec.ofNat 2 b.val) ++ 0#3) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_cast, bv_append_toNat, BitVec.toNat_ofNat]
  have hl := lineAddr.isLt; have hb := b.isLt; omega
private theorem bv_lineAddr_split (lineAddr : BitVec 27) (beat : BitVec 2) :
    BitVec.cast (by decide : 20 + 7 + 2 + 3 = 32)
      (((lineAddr.extractLsb' 7 20 ++ lineAddr.extractLsb' 0 7) ++ beat) ++ 0#3) =
    BitVec.cast (by decide : 27 + 2 + 3 = 32) ((lineAddr ++ beat) ++ 0#3) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']; grind

private theorem bv_wordAlign32_from_bank64 (ppn : BitVec 20) (pageOff : BitVec 12) (j : Fin 4) :
    let decAddr : BitVec 32 := BitVec.cast (by decide : 20 + 12 = 32) (ppn ++ pageOff)
    let set := pageOff.extractLsb' 5 7; let beat := pageOff.extractLsb' 3 2
    let wh := pageOff.extractLsb' 2 1
    let addr64 : BitVec 32 :=
      BitVec.cast (by decide : 20 + 7 + 2 + 3 = 32) (((ppn ++ set) ++ beat) ++ 0#3)
    wordAlign32 decAddr + BitVec.ofNat 32 j.val =
      addr64 + BitVec.ofNat 32 ((if wh = 1#1 then 4 else 0) + j.val) := by
  dsimp only; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, wordAlign32_toNat, BitVec.toNat_cast, bv_append_toNat,
    BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  have hpp := ppn.isLt; have hpo := pageOff.isLt; have hj := j.isLt
  have hwh : pageOff.extractLsb' 2 1 = 1#1 ↔ (pageOff.toNat / 4) % 2 = 1 :=
    ⟨fun h => by simpa [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
        using congrArg BitVec.toNat h,
     fun h => BitVec.eq_of_toNat_eq (by simpa [BitVec.extractLsb'_toNat,
        Nat.shiftRight_eq_div_pow] using h)⟩
  by_cases h1 : pageOff.extractLsb' 2 1 = 1#1
  · have hm := hwh.mp h1; simp only [h1, ↓reduceIte]; omega
  · have : (pageOff.toNat / 4) % 2 ≠ 1 := fun hc => h1 (hwh.mpr hc)
    simp only [h1, ↓reduceIte]; omega
private theorem bv_bank64_word_byte (bank64 : BitVec 64) (wh : BitVec 1) (j : Fin 4) :
    (if (wh != 0#1) = true then bank64.extractLsb' 32 32 else bank64.extractLsb' 0 32).extractLsb'
      (8 * j.val) 8 = bank64.extractLsb' (8 * ((if wh = 1#1 then 4 else 0) + j.val)) 8 := by
  rcases bv1_cases wh with rfl | rfl <;>
  · simp only [show (0#1 != 0#1) = false by decide, show (1#1 != 0#1) = true by decide,
      show (0#1 : BitVec 1) ≠ 1#1 by decide, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi, show 8 * j.val + i < 32 by omega,
      show 32 + (8 * j.val + i) = 8 * (4 + j.val) + i by omega]
private theorem bv_pcReg_extracts (pc : BitVec 32) :
    (pc.extractLsb' 0 12).extractLsb' 5 7 = pc.extractLsb' 5 7 ∧
    (pc.extractLsb' 0 12).extractLsb' 3 2 = pc.extractLsb' 3 2 ∧
    (pc.extractLsb' 0 12).extractLsb' 2 1 = pc.extractLsb' 2 1 ∧
    (pc.extractLsb' 5 7 ++ pc.extractLsb' 3 2) = pc.extractLsb' 3 9 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]; grind
private theorem bv_fillLineAddr_split (ppn : BitVec 20) (set : BitVec 7) :
    (BitVec.cast (by decide : 20 + 7 = 27) (ppn ++ set)).extractLsb' 0 7 = set ∧
    (BitVec.cast (by decide : 20 + 7 = 27) (ppn ++ set)).extractLsb' 7 20 = ppn := by
  refine ⟨?_, ?_⟩
  all_goals
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, BitVec.getLsbD_append]; grind
private theorem bv_wayMask_bit_iff (way : BitVec 2) (w : Fin 4) :
    (BitVec.cast (by decide : 1 + 3 = 4) (BitVec.ofBool (way == 3#2) ++
      BitVec.cast (by decide : 1 + 2 = 3) (BitVec.ofBool (way == 2#2) ++
        (BitVec.ofBool (way == 1#2) ++ BitVec.ofBool (way == 0#2))))).extractLsb' w.val 1 = 1#1 ↔
    way = BitVec.ofNat 2 w.val := by revert way w; decide
private theorem syncRam_unmasked_mem_eq {aW dW mW : Nat}
    {cmd : (Ram1w1rsCmd aW dW mW).interp} {r r' : SramModel.SyncRamState aW dW}
    (h : SramModel.SyncRamStep SramModel.expandUnmasked cmd r r') (a : BitVec aW) :
    r'.mem a = if ramWrEn (ramCmdWr cmd) = 1#1 ∧ a = ramWrAddr (ramCmdWr cmd)
      then ramWrData (ramCmdWr cmd) else r.mem a := by
  have hm := h.1 a
  have hAll : (~~~(0#dW)) = BitVec.allOnes dW := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  simpa [SramModel.expandUnmasked, hAll] using hm
private theorem qvec4Get_qvec4OfFn {α : Type} (f : Fin 4 → α) (w : Fin 4) :
    qvec4Get (qvec4OfFn f) w = f w := by
  rcases w with ⟨wv, hw⟩; match wv, hw with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
private theorem qvec_getD_qvec4OfFn {α : Type} (d : α) (f : Fin 4 → α) (w : Fin 4) :
    QVec.getD d (qvec4OfFn f) w.val = f w := by
  rcases w with ⟨wv, hw⟩; match wv, hw with | 0, _ | 1, _ | 2, _ | 3, _ => rfl

/-! ## 2. Live `ICache` & `Mmu` Unit Specifications -/

private theorem bv4_of_hits_eq_zero_iff (h3 h2 h1 h0 : BitVec 1) :
    BitVec.cast (by decide : 1 + 3 = 4)
      (h3 ++ BitVec.cast (by decide : 1 + 2 = 3) (h2 ++ (h1 ++ h0))) = 0#4 ↔
      h0 = 0#1 ∧ h1 = 0#1 ∧ h2 = 0#1 ∧ h3 = 0#1 := by revert h3 h2 h1 h0; decide
private theorem bv4_of_hits_oneHot (h3 h2 h1 h0 : BitVec 1)
    (hAtMostOne : ∀ i j : Fin 4,
      (match i with | 0 => h0 | 1 => h1 | 2 => h2 | 3 => h3) = 1#1 →
      (match j with | 0 => h0 | 1 => h1 | 2 => h2 | 3 => h3) = 1#1 → i = j)
    (hNe0 : BitVec.cast (by decide : 1 + 3 = 4)
      (h3 ++ BitVec.cast (by decide : 1 + 2 = 3) (h2 ++ (h1 ++ h0))) ≠ 0#4) :
    ∃ w : Fin 4,
      (match w with | 0 => h0 | 1 => h1 | 2 => h2 | 3 => h3) = 1#1 ∧
      BitVec.cast (by decide : 1 + 3 = 4)
        (h3 ++ BitVec.cast (by decide : 1 + 2 = 3) (h2 ++ (h1 ++ h0))) = oneHot4 w := by
  rcases bv1_cases h0 with rfl | rfl <;> rcases bv1_cases h1 with rfl | rfl <;>
  rcases bv1_cases h2 with rfl | rfl <;> rcases bv1_cases h3 with rfl | rfl
  · exact absurd rfl hNe0
  · exact ⟨⟨3, by decide⟩, rfl, by decide⟩
  · exact ⟨⟨2, by decide⟩, rfl, by decide⟩
  · exact absurd (hAtMostOne ⟨2, by decide⟩ ⟨3, by decide⟩ rfl rfl) (by decide)
  · exact ⟨⟨1, by decide⟩, rfl, by decide⟩
  · exact absurd (hAtMostOne ⟨1, by decide⟩ ⟨3, by decide⟩ rfl rfl) (by decide)
  · exact absurd (hAtMostOne ⟨1, by decide⟩ ⟨2, by decide⟩ rfl rfl) (by decide)
  · exact absurd (hAtMostOne ⟨1, by decide⟩ ⟨2, by decide⟩ rfl rfl) (by decide)
  · exact ⟨⟨0, by decide⟩, rfl, by decide⟩
  all_goals first
    | exact absurd (hAtMostOne ⟨0, by decide⟩ ⟨1, by decide⟩ rfl rfl) (by decide)
    | exact absurd (hAtMostOne ⟨0, by decide⟩ ⟨2, by decide⟩ rfl rfl) (by decide)
    | exact absurd (hAtMostOne ⟨0, by decide⟩ ⟨3, by decide⟩ rfl rfl) (by decide)

/-- **Live `ICache` 4-Way Tag-Lookup Specification (`icacheLookup_hit_spec`):**
Under 4-way tag uniqueness on `tagsFn : Fin 4 → BitVec 22`, `icacheLookupFn`'s `hit` output:
- has `hit.valid = 0#1` iff NO way matches `(valid = 1, addr = ppn)`;
- when `hit.valid = 1#1`, selects the unique matching way `w : Fin 4` with exact `error` and
  half-bank 32-bit `word`! -/
theorem icacheLookup_hit_spec (st : ICache.ICacheState.interp) (fl : BitVec 1) (fpc : BitVec 32)
    (mmu : ICache.ICacheMmuLatch.interp) (banksFn : Fin 4 → BitVec 64) (tagsFn : Fin 4 → BitVec 22)
    (hUniq : ∀ w1 w2 : Fin 4,
      tagWordValid (tagsFn w1) = 1#1 → tagWordAddr (tagsFn w1) = qget(mmu.tlb.ppn) →
      tagWordValid (tagsFn w2) = 1#1 → tagWordAddr (tagsFn w2) = qget(mmu.tlb.ppn) → w1 = w2) :
    let hit := (evalQFns ICache.icacheLookupFn
      (st, fl, fpc, mmu, qvec4OfFn banksFn, qvec4OfFn tagsFn, ())).2.2.2.2.2.2.2.2.2.2.2.1
    (hit.1 = 0#1 → ∀ w : Fin 4,
      ¬(tagWordValid (tagsFn w) = 1#1 ∧ tagWordAddr (tagsFn w) = qget(mmu.tlb.ppn))) ∧
    (hit.1 = 1#1 → ∃ w : Fin 4,
      tagWordValid (tagsFn w) = 1#1 ∧ tagWordAddr (tagsFn w) = qget(mmu.tlb.ppn) ∧
      hit.2.1 = tagWordError (tagsFn w) ∧
      hit.2.2.1 = if (fpc.extractLsb' 2 1 != 0#1) = true
        then (banksFn w).extractLsb' 32 32 else (banksFn w).extractLsb' 0 32) := by
  let ppn := qget(mmu.tlb.ppn)
  let hOf (w : Fin 4) : BitVec 1 :=
    tagWordValid (tagsFn w) &&& BitVec.ofBool (tagWordAddr (tagsFn w) == ppn)
  let hits : BitVec 4 := BitVec.cast (by decide : 1 + 3 = 4)
    (hOf ⟨3, by decide⟩ ++ BitVec.cast (by decide : 1 + 2 = 3)
      (hOf ⟨2, by decide⟩ ++ (hOf ⟨1, by decide⟩ ++ hOf ⟨0, by decide⟩)))
  have hHitIff : ∀ w : Fin 4, hOf w = 1#1 ↔
      tagWordValid (tagsFn w) = 1#1 ∧ tagWordAddr (tagsFn w) = ppn := fun w => by
    dsimp only [hOf]
    rw [bv1_and_eq_one_iff]
    constructor
    · rintro ⟨hv, ha⟩
      exact ⟨hv, beq_iff_eq.mp (by revert ha; cases (tagWordAddr (tagsFn w) == ppn) <;> decide)⟩
    · rintro ⟨hv, ha⟩; exact ⟨hv, by simp [ha]⟩
  have hDefAll :
      (evalQFns ICache.icacheLookupFn
        (st, fl, fpc, mmu, qvec4OfFn banksFn, qvec4OfFn tagsFn, ())).2.2.2.2.2.2.2.2.2.2.2.1 =
      (BitVec.ofBool (BitVec.ofBool (hits == 0#4) == 0#1),
       tagWordError (CacheCommon.oneHotSelect4 (var := QType.interp) (fn := QType.interpFn)
         (t := .bits 22) (.const hits) (.const (qvec4OfFn tagsFn))).interp,
       if (fpc.extractLsb' 2 1 != 0#1) = true then
         (CacheCommon.oneHotSelect4 (var := QType.interp) (fn := QType.interpFn)
           (t := .bits 64) (.const hits) (.const (qvec4OfFn banksFn))).interp.extractLsb' 32 32
       else (CacheCommon.oneHotSelect4 (var := QType.interp) (fn := QType.interpFn)
           (t := .bits 64) (.const hits)
           (.const (qvec4OfFn banksFn))).interp.extractLsb' 0 32, ()) := by
    dsimp only [evalQFns, ICache.icacheLookupFn, ICache.icacheLookup,
      ICache.icacheWayHit, CacheCommon.wayHits4, CacheCommon.tagHit, CacheCommon.tagValid,
      CacheCommon.tagError, CacheCommon.tagAddr, CacheCommon.oneHotSelect4,
      CacheCommon.oneHotIdx4, ICache.ICacheLookupIn, ICache.ICacheLookupInRec.qtype,
      ICache.ICacheLookupOut, ICache.ICacheLookupOutRec.qtype, ICache.ICacheHitOut,
      ICache.ICacheHitOutRec.qtype, ICache.ICacheMmuLatch, ICache.ICacheMmuLatchRec.qtype,
      ICache.ITlbLatch, ICache.ITlbLatchRec.qtype, qvec4OfFn, hits, hOf, ppn,
      QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp, QPath.get, QPath.upd,
      QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct, QType.interp]
    rfl
  have hDefV := congrArg Prod.fst hDefAll
  have hDefE := congrArg (fun x => x.2.1) hDefAll
  have hDefW := congrArg (fun x => x.2.2.1) hDefAll
  constructor
  · intro hV0 w ⟨hv, ha⟩
    rw [hDefV] at hV0
    have hHits0 : hits = 0#4 := by
      by_cases h0 : hits = 0#4; exact h0; simp [beq_false_of_ne h0] at hV0
    have hAll0 := (bv4_of_hits_eq_zero_iff _ _ _ _).mp hHits0
    have h1 := (hHitIff w).mpr ⟨hv, ha⟩
    rcases w with ⟨wv, hw⟩; match wv, hw with
    | 0, _ => exact absurd (hAll0.1.symm.trans h1) (by decide)
    | 1, _ => exact absurd (hAll0.2.1.symm.trans h1) (by decide)
    | 2, _ => exact absurd (hAll0.2.2.1.symm.trans h1) (by decide)
    | 3, _ => exact absurd (hAll0.2.2.2.symm.trans h1) (by decide)
  · intro hV1
    rw [hDefV] at hV1
    have hHitsNe0 : hits ≠ 0#4 := fun h0 => by simp [h0] at hV1
    have hM : ∀ k : Fin 4,
        (match k with | 0 => hOf ⟨0, by decide⟩ | 1 => hOf ⟨1, by decide⟩
                      | 2 => hOf ⟨2, by decide⟩ | 3 => hOf ⟨3, by decide⟩) = hOf k := by
      rintro ⟨kv, hk⟩; match kv, hk with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
    obtain ⟨w, hMatch, hOh⟩ := bv4_of_hits_oneHot (hOf ⟨3, by decide⟩) (hOf ⟨2, by decide⟩)
      (hOf ⟨1, by decide⟩) (hOf ⟨0, by decide⟩) (fun i j hi hj => by
        rw [hM i] at hi; rw [hM j] at hj
        exact hUniq i j ((hHitIff i).mp hi).1 ((hHitIff i).mp hi).2
          ((hHitIff j).mp hj).1 ((hHitIff j).mp hj).2) hHitsNe0
    obtain ⟨hv, ha⟩ := (hHitIff w).mp (hM w ▸ hMatch)
    refine ⟨w, hv, ha, ?_, ?_⟩
    · rw [hDefE, show hits = oneHot4 w from hOh,
        CacheSpecs.oneHotSelect4_spec (t := .bits 22) w (qvec4OfFn tagsFn), qvec_getD_qvec4OfFn]
    · rw [hDefW, show hits = oneHot4 w from hOh,
        CacheSpecs.oneHotSelect4_spec (t := .bits 64) w (qvec4OfFn banksFn), qvec_getD_qvec4OfFn]

/-- **Live `Mmu` Bare-M-Mode ITLB Identity Translation (`mmuLookup_itlb_paddrHi_of_satpBare`):** -/
theorem mmuLookup_itlb_paddrHi_of_satpBare (lIn : Mmu.MmuLookupIn.qtype.interp)
    (hSatp0 : lIn.2.1.1 = 0#1) :
    (Mmu.mmuLookup.eval lIn).1.2.2.2.2.1 = lIn.2.2.2.2.2.1 := by
  rcases lIn with ⟨st, ⟨sm, sp, mxr, sum, mprv, ⟨⟩⟩, priv, mpp, god, iv, db, dw, dv, ⟨⟩⟩
  dsimp only at hSatp0; subst hSatp0
  change (if ((0#1 &&& _) != 0#1) = true then _ else iv) = iv
  simp

/-- **Live `ICache` Post-Flush Next-State & 8-SRAM Commands (`icacheNext_postFlush_eqs`):** -/
theorem icacheNext_postFlush_eqs (inp : ICache.ICacheNextModIn.interp)
    (hNoRst : inp.1 = 0#1) (hFp0 : icLdrFlushPending (icLoader inp.2.1) = 0#1)
    (hFcDone : (icLdrFlushCounter (icLoader inp.2.1)).extractLsb' 7 1 = 1#1)
    (hNoErr : inp.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1 = 0#1) :
    let res := evalQFns ICache.icacheNextFn inp; let ic' := res.1
    let ldr := icLoader inp.2.1; let ldr' := icLoader ic'; let ctrl := inp.2.2.2.2.1
    let decStuck := ctrl.2.2.2.2.1; let fetchStuck := ctrl.2.2.2.1; let prefetchPc := ctrl.2.1
    let fillV := ctrl.2.2.2.2.2.1
    let cmdRdy := ctrl.2.2.2.2.2.2.1; let rspV := ctrl.2.2.2.2.2.2.2.1
    let rspD := ctrl.2.2.2.2.2.2.2.2.1
    let lastBeat := rspV &&& BitVec.ofBool (icLdrWordIndex ldr == 3#2)
    icDecode ic' = (if (decStuck != 0#1) = true then icDecode inp.2.1
      else (inp.2.2.1.2.2.1, inp.2.2.2.1, inp.2.2.1.1, inp.2.2.1.2.1, ())) ∧
    icLdrValid ldr' = (fillV ||| (BitVec.ofBool (lastBeat == 0#1) &&& icLdrValid ldr)) ∧
    icLdrLineAddr ldr' =
      (if (fillV != 0#1) = true
       then BitVec.cast (by decide : 20 + 7 = 27)
         (qget((icDecode inp.2.1) .mmu.tlb.ppn) ++
          qget((icDecode inp.2.1) .mmu.pageOff).extractLsb' 5 7)
       else icLdrLineAddr ldr) ∧
    icLdrHadError ldr' = (BitVec.ofBool (lastBeat == 0#1) &&& icLdrHadError ldr) ∧
    icLdrCmdSent ldr' = (BitVec.ofBool (lastBeat == 0#1) &&&
      (icLdrCmdSent ldr ||| (icLdrValid ldr &&& cmdRdy))) ∧
    icLdrWayAlloc ldr' = (if (BitVec.ofBool (icLdrValid ldr == 0#1) != 0#1) = true
      then icLdrWayAlloc ldr + 1#2 else icLdrWayAlloc ldr) ∧
    icLdrWordIndex ldr' =
      (if (rspV != 0#1) = true then icLdrWordIndex ldr + 1#2 else icLdrWordIndex ldr) ∧
    (∀ w : Fin 4, let bc := qvec4Get res.2.1 w
      (ramWrEn (ramCmdWr bc) = 1#1 ↔ rspV = 1#1 ∧ icLdrWayAlloc ldr = BitVec.ofNat 2 w.val) ∧
      ramWrAddr (ramCmdWr bc) = ((icLdrLineAddr ldr).extractLsb' 0 7 ++ icLdrWordIndex ldr) ∧
      ramWrData (ramCmdWr bc) = rspD ∧
      ramRdEn (ramCmdRd bc) = BitVec.ofBool (fetchStuck == 0#1) ∧
      ramRdAddr (ramCmdRd bc) = prefetchPc.extractLsb' 3 9) ∧
    (∀ w : Fin 4, let tc := qvec4Get res.2.2 w
      (ramWrEn (ramCmdWr tc) = 1#1 ↔ lastBeat = 1#1 ∧ icLdrWayAlloc ldr = BitVec.ofNat 2 w.val) ∧
      ramWrAddr (ramCmdWr tc) = (icLdrLineAddr ldr).extractLsb' 0 7 ∧
      tagWordValid (ramWrData (ramCmdWr tc)) = 1#1 ∧
      tagWordError (ramWrData (ramCmdWr tc)) = icLdrHadError ldr ∧
      tagWordAddr (ramWrData (ramCmdWr tc)) = (icLdrLineAddr ldr).extractLsb' 7 20 ∧
      ramRdEn (ramCmdRd tc) = BitVec.ofBool (fetchStuck == 0#1) ∧
      ramRdAddr (ramCmdRd tc) = prefetchPc.extractLsb' 5 7) := by
  rcases inp with ⟨rst, ⟨dec, ⟨vld, laddr, herr, fpend, fcnt, frdy, cmdS, wayA, widx, ⟨⟩⟩, ⟨⟩⟩,
    ⟨hv, he, hw, ⟨⟩⟩, mmu, ⟨fl, ppc, fv, fst, dst, fvl, mcr, mrv, mrd, mre, ⟨⟩⟩, ⟨⟩⟩
  dsimp only [icLoader, icLdrFlushPending, icLdrFlushCounter, QPath.get,
    QType.structGetAt] at hNoRst hFp0 hFcDone hNoErr
  subst hNoRst hFp0 hNoErr
  dsimp only [evalQFns, ICache.icacheNextFn, ICache.icacheNext,
    CacheCommon.beatLast, CacheCommon.beatStep, CacheCommon.victimStep, CacheCommon.victimWayMask4,
    CacheCommon.stepFlushCounter, CacheCommon.tagWriteMux, CacheCommon.mkTagWord,
    CacheCommon.mkWayRamFanout4, CacheCommon.mkRamCmd, CacheCommon.icacheCfg,
    ICache.ICacheNextModIn, ICache.ICacheNextModInRec.qtype, ICache.ICacheState,
    ICache.ICacheStateRec.qtype, ICache.ICacheDecodeState, ICache.ICacheDecodeStateRec.qtype,
    ICache.ICacheLoaderState, ICache.ICacheLoaderStateRec.qtype, ICache.ICacheHitOut,
    ICache.ICacheHitOutRec.qtype, ICache.ICacheNextCtrlIn, ICache.ICacheNextCtrlInRec.qtype,
    ICache.ICacheNextOut, icDecode, icLoader, icLdrValid, icLdrLineAddr, icLdrHadError,
    icLdrCmdSent, icLdrWayAlloc, icLdrWordIndex, ramWrEn, ramWrAddr, ramWrData, ramRdEn,
    ramRdAddr, ramCmdWr, ramCmdRd, qvec4Get, QVec.replicate, QVec.modify, QExpr.bfalse,
    QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp, QPath.get, QPath.upd,
    QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct, QType.interp]
  have hFlTags0 : BitVec.ofBool (fcnt.extractLsb' 7 1 == 0#1) = 0#1 := by rw [hFcDone]; decide
  have hAll2 : (BitVec.allOnes 2 : BitVec 2) = 3#2 := by decide
  refine ⟨rfl, ?_, rfl, ?_, ?_, rfl, rfl, ?_, ?_⟩
  · simp [bv1_one_and, hAll2]
  · simp [bv1_one_and, hAll2]
  · rw [bv1_zero_or, hAll2]
  · intro w
    have hMask := bv_wayMask_bit_iff wayA w
    rcases w with ⟨wv, hw⟩; match wv, hw with
    | 0, _ | 1, _ | 2, _ | 3, _ =>
      refine ⟨?_, rfl, rfl, rfl, rfl⟩
      change (mrv &&& (BitVec.cast (by decide : 1 + 3 = 4) (BitVec.ofBool (wayA == 3#2) ++
        BitVec.cast (by decide : 1 + 2 = 3) (BitVec.ofBool (wayA == 2#2) ++
          (BitVec.ofBool (wayA == 1#2) ++ BitVec.ofBool (wayA == 0#2))))).extractLsb' _ 1) =
        1#1 ↔ _
      rw [bv1_and_eq_one_iff, hMask]
  · intro w
    have hMask := bv_wayMask_bit_iff wayA w
    have hTagD : tagWordValid (BitVec.cast (by decide : 20 + 2 = 22)
          (laddr.extractLsb' 7 20 ++ ((herr ||| 0#1) ++ fcnt.extractLsb' 7 1))) = 1#1 ∧
        tagWordError (BitVec.cast (by decide : 20 + 2 = 22)
          (laddr.extractLsb' 7 20 ++ ((herr ||| 0#1) ++ fcnt.extractLsb' 7 1))) = herr ∧
        tagWordAddr (BitVec.cast (by decide : 20 + 2 = 22)
          (laddr.extractLsb' 7 20 ++ ((herr ||| 0#1) ++ fcnt.extractLsb' 7 1))) =
          laddr.extractLsb' 7 20 := by
      rw [hFcDone, bv1_or_zero]
      refine ⟨?_, ?_, ?_⟩
      all_goals
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [tagWordValid, tagWordError, tagWordAddr, BitVec.getLsbD_extractLsb',
          BitVec.getLsbD_cast, BitVec.getLsbD_append]; grind
    have hWrA : (if (fcnt.extractLsb' 7 1 != 0#1) = true then laddr.extractLsb' 0 7
        else fcnt.extractLsb' 0 7) = laddr.extractLsb' 0 7 := by rw [hFcDone]; rfl
    rcases w with ⟨wv, hw⟩; match wv, hw with
    | 0, _ | 1, _ | 2, _ | 3, _ =>
      refine ⟨?_, hWrA, hTagD.1, hTagD.2.1, hTagD.2.2, rfl, rfl⟩
      change (((mrv &&& BitVec.ofBool (widx == BitVec.allOnes 2)) |||
        BitVec.ofBool (fcnt.extractLsb' 7 1 == 0#1)) &&&
        (if (BitVec.ofBool (fcnt.extractLsb' 7 1 == 0#1) != 0#1) = true then 15#4
         else BitVec.cast (by decide : 1 + 3 = 4) (BitVec.ofBool (wayA == 3#2) ++
           BitVec.cast (by decide : 1 + 2 = 3) (BitVec.ofBool (wayA == 2#2) ++
             (BitVec.ofBool (wayA == 1#2) ++ BitVec.ofBool (wayA == 0#2))))).extractLsb' _ 1) =
        1#1 ↔ _
      rw [hFlTags0, bv1_or_zero, hAll2]
      simp only [show (0#1 != 0#1) = false by decide, Bool.false_eq_true, ↓reduceIte]
      rw [bv1_and_eq_one_iff, hMask]

/-! ## 3. O(N) DAG-Preserving `ICacheStepView` (`stepCpuAclk_icacheView`) -/

private theorem qLet {tx t : QType} {nm : String} {a : QExpr QType.interp QType.interpFn tx}
    {body : tx.interp → QEExpr QType.interp QType.interpFn t} {P : t.interp → Prop}
    (h : ∀ x, x = a.interp → P (body x).interp) : P (QEExpr.letE nm a body).interp := h _ rfl
private theorem qBind {tx t : QType} {nm : String} {a : QEExpr QType.interp QType.interpFn tx}
    {body : tx.interp → QEExpr QType.interp QType.interpFn t} {P : t.interp → Prop}
    (h : ∀ x, x = a.interp → P (body x).interp) : P (QEExpr.bind nm a body).interp := h _ rfl
private theorem qUpd {t t2 : QType} {nm : String} {p : QPath}
    {idx : QExpr QType.interp QType.interpFn p.indices}
    {s : QExpr QType.interp QType.interpFn (p.plug t)} {v : QExpr QType.interp QType.interpFn t}
    {body : (p.plug t).interp → QEExpr QType.interp QType.interpFn t2} {P : t2.interp → Prop}
    (h : ∀ x, x = v.interp → ∀ u, u = p.upd s.interp idx.interp (fun _ => x) → P (body u).interp) :
    P (QEExpr.bind nm (QEExpr.upd p idx s v) body).interp := h _ rfl _ rfl
private theorem qSL {tx t : QType} {nm : String} {a : QExpr QType.interp QType.interpFn tx}
    {b : tx.interp → QEExpr QType.interp QType.interpFn t} {P : t.interp → Prop}
    (h : ∀ x, P (b x).interp) : P (QEExpr.letE nm a b).interp := h a.interp
private theorem qSB {tx t : QType} {nm : String} {a : QEExpr QType.interp QType.interpFn tx}
    {b : tx.interp → QEExpr QType.interp QType.interpFn t} {P : t.interp → Prop}
    (h : ∀ x, P (b x).interp) : P (QEExpr.bind nm a b).interp := h a.interp
private theorem qseq_bind_pairL_eq {In State Out : QType} (m : QSeqModule In State Out)
    (st : State.interp) (arg : QEExpr QType.interp QType.interpFn In) :
    (QExpr.get (QPath.hole.pairL Out) (QExpr.var (QEExpr.bind "anf_elem" arg (fun anf_elem =>
      QEExpr.ret (QExpr.call (m.step QType.interp QType.interpFn).interp
        (QExpr.binop QBinop.mkPair (QExpr.var st) (QExpr.var anf_elem))))).interp)
      QExpr.tt).interp = (m.stepFn st arg.interp).1 := rfl
private theorem qcomb_bind_eq {In Out : QType} (m : QCombModule In Out)
    (arg : QEExpr QType.interp QType.interpFn In) :
    (QEExpr.bind "anf_elem" arg (fun anf_elem => QEExpr.ret (QExpr.call
      (m.body QType.interp QType.interpFn).interp (QExpr.var anf_elem)))).interp =
      m.eval arg.interp := rfl
private theorem qfns_bind_eq {In Out : QType}
    (f : ∀ (var : QType → Type) (fn : QType → QType → Type), QFns var fn In Out)
    (arg : QEExpr QType.interp QType.interpFn In) :
    (QEExpr.bind "anf_elem" arg (fun anf_elem => QEExpr.ret (QExpr.call
      (f QType.interp QType.interpFn).interp (QExpr.var anf_elem)))).interp =
      evalQFns f arg.interp := rfl
private theorem qFetchStep_modIn_eq (ft : Fetch.FetchState.interp) (x : Fetch.FetchModIn.interp)
    (r : BitVec 1) (rv : BitVec 32) (h1 : x.1 = r) (h2 : x.2.1 = rv) :
    (Fetch.qFetchStep.stepFn ft x).1 = (Fetch.qFetchStep.stepFn ft (r, rv, x.2.2.1, ())).1 := by
  rcases x with ⟨a, b, c, ⟨⟩⟩; dsimp only at h1 h2; subst h1 h2; rfl

/-- Full O(N) DAG-preserving ICache + Fetch + IBus + 8-SRAM witness on live
`Core.stepCpuAclk (st, inp)`. -/
structure ICacheStepViewAt (st : CpuAclkState.interp) (inp : CpuAclkIn.interp)
    (cpuN : CpuAclkState.interp) (coreO : VexCoreOut.interp) where
  mmuLIn      : Mmu.MmuLookupIn.qtype.interp
  mmuRes      : Mmu.MmuLookupOut.qtype.interp
  icMmu       : ICache.ICacheMmuLatch.interp
  icRes       : ICache.ICacheLookupOut.interp
  ibusCls     : Fetch.IbusRspOut.interp
  stitch      : Fetch.RvcStitchOut.interp
  dec         : Decode.Rv32Decoded.interp
  icFlush     : BitVec 1
  arbIn       : PipeArb.FourStageArbIn.interp
  arbOut      : PipeArb.FourStageArbOut.interp
  jumpIn      : PipeArb.JumpArbIn.interp
  jumpOut     : PipeArb.JumpArbOut.interp
  pcSel       : BitVec 32
  s1OutRdy    : BitVec 1
  s1InRdy     : BitVec 1
  ibusFlush   : BitVec 1
  fIn         : Fetch.FetchStepIn.interp
  icIn        : ICache.ICacheNextModIn.interp
  hMmu        : mmuRes = Mmu.mmuLookup.eval mmuLIn ∧ mmuLIn.2.1.1 = (cpuCsrTrap st).1.2.2.1.1 ∧
                mmuLIn.2.2.2.2.2.1 = (cpuFetch st).2.2.1.extractLsb' 12 20 ∧
                icMmu = ((mmuRes.1.2.2.2.2.1, mmuRes.1.2.1, mmuRes.1.1, mmuRes.1.2.2.1,
                  mmuRes.1.2.2.2.1, ()), (cpuFetch st).2.2.1.extractLsb' 0 12, ())
  hLookup     : icRes = evalQFns ICache.icacheLookupFn (cpuICache st, 0#1, (cpuFetch st).2.2.1,
                  icMmu, inp.2.2.2.2.2.1.1, inp.2.2.2.2.2.1.2.1, ()) ∧
                ibusCls = (Fetch.ibusRspClass (var := QType.interp) (fn := QType.interpFn)
                  (.var (cpuFetch st).2.2.2.2.1) (.var icRes.2.2.2.2.2.1)
                  (.var icRes.2.2.2.2.2.2.1) (.var icRes.2.2.2.1)
                  (.var icRes.2.2.2.2.1)).interp ∧
                stitch = (Fetch.rvcStitcher (var := QType.interp) (fn := QType.interpFn)
                  (Decode.rvcDecomp.body QType.interp QType.interpFn).interp (.var (cpuDecomp st))
                  (.var ((cpuFetch st).2.2.2.2.2.1.extractLsb' 1 1)) (.var ibusCls.2.2.2.1)
                  (.var icRes.2.2.1) (.var inp.2.2.2.2.2.2.1.2.2.1.1)
                  (.var inp.2.2.2.2.2.2.1.2.2.1.2.2.1) (.var inp.2.2.2.2.2.2.1.2.2.1.2.1)).interp ∧
                dec = Decode.rv32Decode.eval stitch.2.2.2.2.2.2.2.1
  hArbJmp     : arbOut = PipeArb.fourStageArb.eval arbIn ∧ jumpOut = PipeArb.jumpArb.eval jumpIn ∧
                (jumpIn.1.1 = 1#1 → arbIn.2.2.2.2.1.2.2.2.2.1 = 1#1) ∧
                (jumpIn.2.1.1 = 1#1 → arbIn.2.2.2.2.1.2.2.2.2.1 = 1#1) ∧
                (jumpIn.2.2.1.1 = 1#1 → arbIn.2.2.2.1.2.2.2.2.1 = 1#1) ∧
                (jumpIn.2.2.2.1.1 = 1#1 → arbIn.2.2.1.2.2.2.2.1 = 1#1) ∧
                jumpIn.2.2.2.2.1.1 = (stitch.2.2.2.2.2.1 &&&
                  dec.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ∧
                (jumpIn.2.2.2.2.1.1 = 1#1 → fIn.2.2.2.1 = 1#1)
  hFetch      : cpuFetch cpuN =
                  (Fetch.qFetchStep.stepFn (cpuFetch st) (inp.1, inp.2.1, fIn, ())).1 ∧
                fIn.1 = (icRes.1 ||| icFlush) ∧ fIn.2.2.1 = arbOut.1.2.2.2.1 ∧
                fIn.2.2.2.2.1 = stitch.2.2.2.1 ∧ fIn.2.2.2.2.2.1 = ibusCls.1 ∧
                fIn.2.2.2.2.2.2.1 =
                  (BitVec.ofBool (BitVec.ofBool (asPtwBv3 (cpuMmu st).2.2.1.1 == 0#3) == 0#1) &&&
                  (cpuMmu st).2.2.1.2.1.extractLsb' 0 1) ∧
                fIn.2.2.2.2.2.2.2.2.1 = ibusFlush ∧ fIn.2.2.2.2.2.2.2.2.2.1 = ibusCls.2.1 ∧
                fIn.2.2.2.2.2.2.2.2.2.2.1 = jumpOut.1 ∧
                s1OutRdy = (BitVec.ofBool (fIn.2.2.1 == 0#1) &&&
                  ((BitVec.ofBool ((cpuFetch st).2.2.2.2.1 == 0#1) |||
                    (fIn.2.2.2.1 ||| BitVec.ofBool (fIn.2.2.2.2.1 == 0#1))) &&&
                   BitVec.ofBool (fIn.2.2.2.2.2.1 == 0#1))) ∧
                s1InRdy = (s1OutRdy &&& BitVec.ofBool (fIn.2.2.2.2.2.2.1 == 0#1)) ∧
                ibusFlush = (arbOut.1.2.1 |||
                  ((fIn.2.2.2.1 &&& BitVec.ofBool (arbOut.1.2.2.2.1 == 0#1)) ||| ibusCls.2.1)) ∧
                pcSel = evalQFns Fetch.nextPcFn ((cpuFetch st).2.2.1, (cpuFetch st).2.1,
                  (cpuFetch st).2.2.2.2.2.1, fIn.2.1, fIn.2.2.2.2.2.2.2.2.2.1,
                  fIn.2.2.2.2.2.2.2.2.2.2.1, fIn.2.2.2.2.2.2.2.2.2.2.2.1, ())
  hICache     : cpuICache cpuN = (evalQFns ICache.icacheNextFn icIn).1 ∧
                icIn = (inp.1, cpuICache st, icRes.2.2.2.2.2.2.2.2.2.2.2.1, icMmu,
                  (icFlush, BitVec.cast (by decide : 31 + 1 = 32) (pcSel.extractLsb' 1 31 ++ 0#1),
                   (cpuFetch st).2.2.2.1, BitVec.ofBool (s1InRdy == 0#1),
                   BitVec.ofBool (s1OutRdy == 0#1),
                   ((cpuFetch st).2.2.2.2.1 &&& (icRes.2.2.2.1 &&&
                     (BitVec.ofBool (icRes.2.2.2.2.2.1 == 0#1) &&&
                      BitVec.ofBool (icRes.2.2.2.2.2.2.1 == 0#1)))),
                   inp.2.2.2.1.1, inp.2.2.2.1.2.1, inp.2.2.2.1.2.2.1,
                   BitVec.ofBool (BitVec.ofBool (asBv2 inp.2.2.2.1.2.2.2.1 ==
                     AxiResp.okay.toQ) == 0#1), ()), ()) ∧
                qget(coreO.ibusCmd.cmdValid) = icRes.2.2.2.2.2.2.2.2.1 ∧
                qget(coreO.ibusCmd.cmdAddr) = icRes.2.2.2.2.2.2.2.2.2.1 ∧
                (projCmdsFromCoreOut coreO).icacheBanks =
                  qvec4Get (evalQFns ICache.icacheNextFn icIn).2.1 ∧
                (projCmdsFromCoreOut coreO).icacheTags =
                  qvec4Get (evalQFns ICache.icacheNextFn icIn).2.2

abbrev ICacheStepView (st : CpuAclkState.interp) (inp : CpuAclkIn.interp) :=
  ICacheStepViewAt st inp (cpuAclkStepFn st inp).1 (cpuAclkStepFn st inp).2
private def ICacheViewGoal (st : CpuAclkState.interp) (inp : CpuAclkIn.interp)
    (out : CpuAclkStepOut.interp) : Prop := Nonempty (ICacheStepViewAt st inp out.1 out.2.1)
private def ICacheViewBody (st : CpuAclkState.interp) (inp : CpuAclkIn.interp)
    (coreO : VexCoreOut.interp) (cpuN : CpuAclkState.interp) : Prop :=
  Nonempty (ICacheStepViewAt st inp cpuN coreO)
private def ICacheViewBody2 (st : CpuAclkState.interp) (inp : CpuAclkIn.interp)
    (cpuN : CpuAclkState.interp) (coreO : VexCoreOut.interp) : Prop :=
  Nonempty (ICacheStepViewAt st inp cpuN coreO)

set_option maxHeartbeats 800000 in
/-- **O(N) DAG-Preserving `Core.stepCpuAclk` ICache View (`stepCpuAclk_icacheView`):** -/
theorem stepCpuAclk_icacheView (st : CpuAclkState.interp) (inp : CpuAclkIn.interp) :
    Nonempty (ICacheStepView st inp) := by
  have hMain : ICacheViewGoal st inp (Core.combEval Core.stepCpuAclk (st, inp)) := by
    dsimp only [Core.combEval, Core.stepCpuAclk]; repeat rw [FastWf.bindQFns_interp]
    dsimp only [QFns.interp]
    refine qLet fun st_ hSt => qLet fun inp_ hInp => qLet fun rst hRst => qLet fun ft hFt =>
      qLet fun decSt hDecSt => qLet fun stages hStages => qLet fun ex hEx => qLet fun mem hMem =>
      qLet fun wb hWb => qLet fun ptwSh hPtwSh => qSL fun _ => qSL fun _ => qSL fun _ =>
      qLet fun csr hCsr => qLet fun mmu hMmu => qLet fun ic hIc => qSL fun _ => qSL fun _ =>
      qLet fun dbgM hDbgM => qSL fun _ => qLet fun dbgInj hDbgInj => qSL fun _ => qSL fun _ =>
      qSB fun _ => qSL fun _ => qSL fun _ => qSB fun _ => qBind fun csrEarly hCsrEarly =>
      qLet fun mmuView hMmuView => qBind fun mmuRes hMmuRes => qLet fun itlbOut hItlbOut =>
      qSL fun _ => qBind fun icMmu hIcMmu => qBind fun icRes hIcRes => qBind fun ibusCls hIbusCls =>
      qBind fun stitch hStitch => qLet fun dec hDec => qLet fun icFlush hIcFlush =>
      qLet fun icPrefHalt hIcPrefHalt => qSB fun _ => qSB fun _ => qSB fun _ => qSB fun _ =>
      qSB fun _ => qSB fun _ => qSB fun _ => qSB fun _ => qBind fun wbCommit hWbCommit =>
      qSB fun _ => qSB fun _ => qSB fun _ => qSB fun _ => qSB fun _ => qSL fun _ => qSL fun _ =>
      qSL fun _ => qLet fun csrJumpValid hCsrJumpValid => qSL fun _ =>
      qLet fun branchJumpValid hBranchJumpValid => qSL fun _ => qSL fun _ =>
      qLet fun csrSelfExc hCsrSelfExc => qSL fun _ => qLet fun reschedNxt hReschedNxt =>
      qLet fun mmuBusy hMmuBusy => qLet fun predJumpVal hPredJumpVal => qSL fun _ =>
      qLet fun decFlushNext hDecFlushNext => qSL fun _ => qSL fun _ => qSL fun _ =>
      qBind fun arbOut hArbOut => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
      qSL fun _ => qSL fun _ => qBind fun jumpOut hJumpOut => qBind fun pcSel hPcSel =>
      qSL fun _ => qSL fun _ => qLet fun ibusFlush hIbusFlush =>
      qLet fun fetcherHalt hFetcherHalt =>
      qLet fun mmuIbusBusy hMmuIbusBusy => qLet fun s1OutRdy hS1OutRdy =>
      qLet fun s1InRdy hS1InRdy => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
      qBind fun fetchRes hFetchRes => qSB fun _ => qSL fun _ => qSL fun _ => qSB fun _ =>
      qSB fun _ => qSB fun _ => qSB fun _ => qSB fun _ => qSL fun _ => qSB fun _ => qSL fun _ =>
      qSB fun _ => qSL fun _ => qSB fun _ => qSB fun _ => qSL fun _ => qSB fun _ =>
      qLet fun icFillValid hIcFillValid => qBind fun icNext hIcNext => qSL fun _ => qSB fun _ =>
      qSL fun _ => qSB fun _ => qBind fun cpuNext hCpuNext => qBind fun coreOut hCoreOut =>
      qSB fun _ => ?_
    repeat first | (refine qLet fun _ _ => ?_) | (refine qBind fun _ _ => ?_)
    rename_i u7 hU7 u5 hU5 u3 hU3 u1 hU1
    have hStEq : st_ = st := hSt; have hInpEq : inp_ = inp := hInp; subst st_; subst inp_
    have hRstEq : rst = inp.1 := hRst; have hFtEq : ft = cpuFetch st := hFt
    have hDecEq : decSt = cpuDecomp st := hDecSt; have hCsrEq : csr = cpuCsrTrap st := hCsr
    have hMmuEq : mmu = cpuMmu st := hMmu; have hIcEq : ic = cpuICache st := hIc
    have hDbgInjEq : dbgInj = inp.2.2.2.2.2.2.1.2.2.1 := by rw [hDbgInj, hDbgM]; rfl
    have hMmuEv := hMmuRes.trans (qcomb_bind_eq Mmu.mmuLookup _)
    have hCsrEv := hCsrEarly.trans (qcomb_bind_eq CsrTrap.csrTrapEarlyMod _)
    have hSatpEq : mmuView.1.1 = (cpuCsrTrap st).1.2.2.1.1 := by
      rw [hMmuView, hCsrEv]; change csr.1.2.2.1.1 = _; rw [hCsrEq]
    have hIcResEv := hIcRes.trans (qfns_bind_eq ICache.icacheLookupFn _)
    have hArbEv := hArbOut.trans (qcomb_bind_eq PipeArb.fourStageArb _)
    have hJmpEv := hJumpOut.trans (qcomb_bind_eq PipeArb.jumpArb _)
    have hPcEv := hPcSel.trans (qfns_bind_eq Fetch.nextPcFn _)
    have hIcNxtEv := hIcNext.trans (qfns_bind_eq ICache.icacheNextFn _)
    dsimp only [ICacheViewGoal]; change ICacheViewBody st inp u1.2.1 u1.1
    have hU1_1 : u1.1 = cpuNext := by
      rw [hU1]; change u3.1 = cpuNext; rw [hU3]; change u5.1 = cpuNext
      rw [hU5]; change u7.1 = cpuNext; rw [hU7]; rfl
    have hU1_2 : u1.2.1 = coreOut := by
      rw [hU1]; change u3.2.1 = coreOut; rw [hU3]; change u5.2.1 = coreOut; rw [hU5]; rfl
    rw [hU1_1, hU1_2, hCpuNext]
    refine qUpd fun vFt hVFt _ hCf0 => qUpd fun _ _ _ hCf1 => qUpd fun _ _ _ hCf2 =>
      qUpd fun _ _ _ hCf3 => qUpd fun _ _ _ hCf4 => qUpd fun _ _ _ hCf5 =>
      qUpd fun _ _ _ hCf6 => qUpd fun _ _ _ hCf7 => qUpd fun vIc hVIc _ hCf8 =>
      qUpd fun _ _ _ hCf9 => ?_
    subst hCf0 hCf1 hCf2 hCf3 hCf4 hCf5 hCf6 hCf7 hCf8 hCf9
    change ICacheViewBody2 st inp _ coreOut; rw [hCoreOut]
    refine qUpd fun _ _ _ hCo0 => qUpd fun _ _ _ hCo1 => qUpd fun _ _ _ hCo2 =>
      qUpd fun _ _ _ hCo3 => qUpd fun _ _ _ hCo4 => qUpd fun vIbus hVIbus _ hCo5 =>
      qUpd fun _ _ _ hCo6 => ?_
    subst hCo0 hCo1 hCo2 hCo3 hCo4 hCo5 hCo6
    dsimp only [ICacheViewBody2]
    have hFtStep : vFt = (Fetch.qFetchStep.stepFn (cpuFetch st) (inp.1, inp.2.1,
        (icPrefHalt, decSt.2.2.2.2.2.1, arbOut.1.2.2.2.1, decFlushNext, stitch.2.2.2.1, ibusCls.1,
         mmuIbusBusy, fetcherHalt, ibusFlush, ibusCls.2.1, jumpOut.1, jumpOut.2.1, ()), ())).1 := by
      have h1 : vFt = (Fetch.qFetchStep.stepFn ft _).1 :=
        hVFt.trans (hFetchRes ▸ qseq_bind_pairL_eq Fetch.qFetchStep ft _)
      rw [h1, hFtEq]; exact qFetchStep_modIn_eq _ _ inp.1 inp.2.1 hRstEq rfl
    have hIcStep : vIc = (evalQFns ICache.icacheNextFn
        (rst, ic, icRes.2.2.2.2.2.2.2.2.2.2.2.1, icMmu,
          (icFlush, BitVec.cast (by decide : 31 + 1 = 32) (pcSel.extractLsb' 1 31 ++ 0#1),
           ft.2.2.2.1, BitVec.ofBool (s1InRdy == 0#1), BitVec.ofBool (s1OutRdy == 0#1),
           icFillValid, inp.2.2.2.1.1, inp.2.2.2.1.2.1, inp.2.2.2.1.2.2.1,
           BitVec.ofBool (BitVec.ofBool (asBv2 inp.2.2.2.1.2.2.2.1 ==
             AxiResp.okay.toQ) == 0#1), ()), ())).1 := by
      rw [hVIc, hIcNxtEv]; rfl
    refine ⟨{
      mmuLIn := _, mmuRes := mmuRes, icMmu := icMmu, icRes := icRes, ibusCls := ibusCls,
      stitch := stitch, dec := dec, icFlush := icFlush, arbIn := _, arbOut := arbOut,
      jumpIn := _, jumpOut := jumpOut, pcSel := pcSel, s1OutRdy := s1OutRdy, s1InRdy := s1InRdy,
      ibusFlush := ibusFlush, fIn := _, icIn := _,
      hMmu := ⟨hMmuEv, hSatpEq, by change ft.2.2.1.extractLsb' 12 20 = _; rw [hFtEq],
        by rw [hIcMmu, hItlbOut, hFtEq]; rfl⟩,
      hLookup := ⟨by rw [hIcResEv]; change evalQFns ICache.icacheLookupFn (ic, 0#1, ft.2.2.1, icMmu,
          inp.2.2.2.2.2.1.1, inp.2.2.2.2.2.1.2.1, ()) = _; rw [hIcEq, hFtEq],
        by rw [hIbusCls, hFtEq]; rfl, by rw [hStitch, hDecEq, hFtEq, hDbgInjEq]; rfl, hDec⟩,
      hArbJmp := ⟨hArbEv, hJmpEv,
        fun h => by
          change (wbCommit.2.1 ||| _) = 1#1; rw [show wbCommit.2.1 = 1#1 from h]; simp [bv1_one_or],
        fun h => by
          change (_ ||| (_ ||| csrJumpValid)) = 1#1
          rw [show csrJumpValid = 1#1 from h]; simp [bv1_or_one],
        fun h => h,
        fun h => by
          change (reschedNxt ||| csrSelfExc) = 1#1
          rw [show reschedNxt = 1#1 from h]; simp [bv1_one_or],
        by rw [show predJumpVal = _ from hPredJumpVal]; rfl,
        fun h => by
          rw [hDecFlushNext]; change (predJumpVal ||| _) = 1#1
          rw [show predJumpVal = 1#1 from h]; simp [bv1_one_or]⟩,
      hFetch := ⟨hFtStep, hIcPrefHalt, rfl, rfl, rfl,
        by rw [hMmuIbusBusy, hMmuBusy, hMmuEq]; rfl, rfl, rfl, rfl,
        by rw [hS1OutRdy, hFtEq]; rfl, by rw [hS1InRdy]; rfl, by rw [hIbusFlush]; rfl,
        by rw [hPcEv, hFtEq]; rfl⟩,
      hICache := ⟨hIcStep,
        by change (rst, ic, icRes.2.2.2.2.2.2.2.2.2.2.2.1, icMmu,
            (icFlush, _, ft.2.2.2.1, BitVec.ofBool (s1InRdy == 0#1),
             BitVec.ofBool (s1OutRdy == 0#1), icFillValid, inp.2.2.2.1.1,
             inp.2.2.2.1.2.1, inp.2.2.2.1.2.2.1,
             BitVec.ofBool (BitVec.ofBool (asBv2 inp.2.2.2.1.2.2.2.1 ==
               AxiResp.okay.toQ) == 0#1), ()), ()) = _
           rw [hRstEq, hIcEq, hFtEq, hIcFillValid, hFtEq]; rfl,
        by change vIbus.1 = _; rw [hVIbus]; rfl, by change vIbus.2.1 = _; rw [hVIbus]; rfl,
        by change qvec4Get (icNext.2.1) = _; rw [hIcNxtEv]; rfl,
        by change qvec4Get (icNext.2.2) = _; rw [hIcNxtEv]; rfl⟩ }⟩
  exact hMain

/-! ## 4. `ICacheBusInv`, `ICacheNoTagError` & 1-Step Preservation Across `CoreBusStep` -/

private theorem bv32_reconstruct_halves (x : BitVec 32) :
    BitVec.cast (by decide : 16 + 16 = 32) (x.extractLsb' 16 16 ++ x.extractLsb' 0 16) = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']; grind

/-- Decode-stage predicted-branch flush condition: while Decode is stalled on a predicted taken
branch/JAL, `pcReg` has jumped ahead of `s1InValid`, and `s1` is flushed before entering `s2`. -/
def icS1PendingFlush (s : CoreBridge.CoreWithRams) : Prop :=
  let ft := Fetch.FetchStateRec.ofQ (cpuFetch s.1)
  let _dec := icDecode (cpuICache s.1); let raw := qget(_dec.fetchData)
  let inst := if (raw.extractLsb' 0 2 != 3#2) = true
    then Decode.rvcDecomp.eval (raw.extractLsb' 0 16) else raw
  ft.s2Valid = 1#1 ∧ qget(_dec.hitValid) = 1#1 ∧ qget(_dec.hitError) = 0#1 ∧
  (Decode.rv32Decode.eval inst).2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = 1#1

private theorem rvcStitcher_quiescent_spec
    (decSt : Fetch.DecompState.interp) (decompInV : BitVec 1) (rspInst injInst : BitVec 32)
    (hBuf0 : (Fetch.DecompStateRec.ofQ decSt).bufValid = 0#1)
    (hT20 : (Fetch.DecompStateRec.ofQ decSt).throw2Reg = 0#1) :
    let sw := (Fetch.rvcStitcher (var := QType.interp) (fn := QType.interpFn)
      (Decode.rvcDecomp.body QType.interp QType.interpFn).interp (.var decSt)
      (.var 0#1) (.var decompInV) (.var rspInst) (.var 0#3) (.var injInst) (.var 0#1)).interp
    sw.2.2.2.2.2.1 = decompInV ∧ (decompInV = 1#1 → sw.2.2.2.2.2.2.2.1 =
      if (rspInst.extractLsb' 0 2 != 3#2) = true
      then Decode.rvcDecomp.eval (rspInst.extractLsb' 0 16) else rspInst) := by
  rcases decSt with ⟨dPc, bData, bV, bVL, t2L, t2R, ⟨⟩⟩
  dsimp only [Fetch.DecompStateRec.ofQ] at hBuf0 hT20; subst hBuf0 hT20
  dsimp only [Fetch.rvcStitcher, Fetch.DecompState, Fetch.DecompStateRec.qtype,
    Fetch.RvcStitchOut, Fetch.RvcStitchOutRec.qtype, QEExpr.interp, QExpr.interp, QUnop.interp,
    QBinop.interp, QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt, QType.default,
    QType.defaultStruct, QType.interp]
  refine ⟨by rcases bv1_cases decompInV with rfl | rfl <;> simp, fun h1 => ?_⟩
  subst h1; simp only [show (1#1 != 0#1) = true by decide, show (0#1 != 0#1) = false by decide,
    bv1_zero_or, Bool.false_eq_true, ↓reduceIte, bv32_reconstruct_halves,
    show (BitVec.ofBool (BitVec.ofBool ((0#3 : BitVec 3) == 0#3) == 0#1) != 0#1) = false by decide]
  by_cases h3 : rspInst.extractLsb' 0 2 = 3#2
  · simp [h3]
  · simp [h3, beq_false_of_ne h3]; rfl
private theorem fourStageArb_decRemoveIt_of_flush (arbIn : PipeArb.FourStageArbIn.interp)
    (hFl : arbIn.2.2.2.2.1.2.2.2.2.1 = 1#1 ∨ arbIn.2.2.2.1.2.2.2.2.1 = 1#1 ∨
      arbIn.2.2.1.2.2.2.2.1 = 1#1) : (PipeArb.fourStageArb.eval arbIn).1.2.1 = 1#1 := by
  let dec := arbIn.2.1; let ex := arbIn.2.2.1; let mem := arbIn.2.2.2.1; let wb := arbIn.2.2.2.2.1
  change (dec.2.2.2.2.2.1 ||| (ex.2.2.2.2.1 ||| ((mem.2.2.2.2.1 |||
    ((wb.2.2.2.2.1 ||| (wb.2.2.2.1 ||| mem.2.2.2.1)) ||| ex.2.2.2.1)) ||| dec.2.2.2.1))) = 1#1
  rcases hFl with hW | hM | hE
  · rw [show wb.2.2.2.2.1 = 1#1 from hW]; simp [bv1_one_or, bv1_or_one]
  · rw [show mem.2.2.2.2.1 = 1#1 from hM]; simp [bv1_one_or, bv1_or_one]
  · rw [show ex.2.2.2.2.1 = 1#1 from hE]; simp [bv1_one_or, bv1_or_one]
private theorem jumpArb_valid_iff (jIn : PipeArb.JumpArbIn.interp) :
    (PipeArb.jumpArb.eval jIn).1 = 1#1 ↔ jIn.1.1 = 1#1 ∨ jIn.2.1.1 = 1#1 ∨
      jIn.2.2.1.1 = 1#1 ∨ jIn.2.2.2.1.1 = 1#1 ∨ jIn.2.2.2.2.1.1 = 1#1 := by
  rcases jIn with ⟨⟨v1, _⟩, ⟨v2, _⟩, ⟨v3, _⟩, ⟨v4, _⟩, ⟨v5, _⟩, ⟨⟩⟩
  change (v1 ||| (v2 ||| (v3 ||| (v4 ||| v5)))) = 1#1 ↔ _; simp only [bv1_or_eq_one_iff]
private theorem fetchNext_bareMMode_step_eqs
    (ft : Fetch.FetchState.interp) (rv : BitVec 32) (fIn : Fetch.FetchStepIn.interp)
    (hBoot : (Fetch.FetchStateRec.ofQ ft).booted = 1#1)
    (hMmu0 : fIn.2.2.2.2.2.2.1 = 0#1) :
    let ft' := Fetch.FetchStateRec.ofQ (Fetch.qFetchStep.stepFn ft (0#1, rv, fIn, ())).1
    let s1OutRdy := BitVec.ofBool (fIn.2.2.1 == 0#1) &&&
      ((BitVec.ofBool (ft.2.2.2.2.1 == 0#1) |||
        (fIn.2.2.2.1 ||| BitVec.ofBool (fIn.2.2.2.2.1 == 0#1))) &&&
       BitVec.ofBool (fIn.2.2.2.2.2.1 == 0#1))
    let pcSel := evalQFns Fetch.nextPcFn (ft.2.2.1, ft.2.1, ft.2.2.2.2.2.1, fIn.2.1,
      fIn.2.2.2.2.2.2.2.2.2.1, fIn.2.2.2.2.2.2.2.2.2.2.1, fIn.2.2.2.2.2.2.2.2.2.2.2.1, ())
    ft'.s1InValid = (if (s1OutRdy != 0#1) = true
      then (BitVec.ofBool (fIn.2.2.2.2.2.2.2.1 == 0#1) &&& BitVec.ofBool (fIn.1 == 0#1))
      else (BitVec.ofBool (fIn.2.2.2.2.2.2.2.2.1 == 0#1) &&& ft.2.2.2.1)) ∧
    ft'.s2Valid = (if (s1OutRdy != 0#1) = true
      then (ft.2.2.2.1 &&& BitVec.ofBool (fIn.2.2.2.2.2.2.2.2.1 == 0#1))
      else (BitVec.ofBool (fIn.2.2.2.2.2.2.2.2.1 == 0#1) &&& ft.2.2.2.2.1)) ∧
    ft'.pcReg = (if ((s1OutRdy ||| (fIn.2.2.2.2.2.2.2.2.2.1 |||
        fIn.2.2.2.2.2.2.2.2.2.2.1)) != 0#1) = true
      then BitVec.cast (by decide : 31 + 1 = 32) (pcSel.extractLsb' 1 31 ++ 0#1)
      else ft.2.2.1) := by
  rcases ft with ⟨bt, inc, pc, s1v, s2v, s2pc, ⟨⟩⟩
  rcases fIn with ⟨icH, t2, dS, dF, nT2, s2H, mB, fH, iF, rF, jV, jP, ⟨⟩⟩
  dsimp only [Fetch.FetchStateRec.ofQ] at hBoot; dsimp only at hMmu0
  subst hBoot; subst hMmu0
  dsimp only [QSeqModule.stepFn, Fetch.qFetchStep, mkSeq, Fetch.fetchNext, Fetch.nextPc,
    evalQFns, Fetch.nextPcFn, Fetch.FetchStateRec.ofQ, Fetch.FetchState,
    Fetch.FetchStateRec.qtype, Fetch.FetchStepIn, Fetch.FetchStepInRec.qtype,
    Fetch.FetchModIn, Fetch.FetchModInRec.qtype, Fetch.NextPcIn, Fetch.NextPcInRec.qtype,
    QExpr.bfalse, QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt, QType.default,
    QType.defaultStruct, QType.interp]
  simp only [show (0#1 != 0#1) = false by decide,
    show BitVec.ofBool ((0#1 : BitVec 1) == 0#1) = 1#1 by decide,
    bv1_and_one, bv1_one_and, Bool.false_eq_true, ↓reduceIte]
  refine ⟨trivial, trivial, ?_⟩
  have hPcEn : ∀ a b c : BitVec 1, ((a &&& b) ||| (c ||| a)) = (a ||| c) := by decide
  rw [hPcEn]; rfl
/-- **ICache Tag-Error-Free Invariant (`ICacheNoTagError`):**
Every valid ICache tag entry across all 4 ways and 128 sets has `tagWordError = 0#1`.
Preserved unconditionally across `CoreBusStep` under `CoreBareMModeInv` + `ICacheBusInv`. -/
def ICacheNoTagError (s : CoreBridge.CoreWithRams) : Prop :=
  ∀ (w : Fin 4) (set : BitVec 7),
    tagWordValid ((s.2.icacheTags w).mem set) = 1#1 →
    tagWordError ((s.2.icacheTags w).mem set) = 0#1
/-- **ICache-Bus Coupling & Refill Coherence Invariant (`ICacheBusInv`):**
Couples `ICache` (`114` FF + `8` SRAMs), `Fetch` (`s1InValid`, `s2Valid`, `pcReg`), and Port-E1
`Bao1xBusEnvState` (`burstActive`, `burstAddr`, `beatIdx`). -/
structure ICacheBusInv (img : ByteArray) (baseAddr : BitVec 32)
    (s : CoreBridge.CoreWithRams) (env : Bao1xBusEnvState) : Prop where
  coherent : ICacheCodeCoherent img baseAddr s
  idleNoBurst : icLdrValid (icLoader (cpuICache s.1)) = 0#1 → env.burstActive = false
  loaderBusSync :
    let ldr := icLoader (cpuICache s.1)
    icLdrValid ldr = 1#1 →
    (icLdrCmdSent ldr = 0#1 → env.burstActive = false ∧ icLdrWordIndex ldr = 0#2) ∧
    (icLdrCmdSent ldr = 1#1 → env.burstActive = true ∧
      env.burstAddr = BitVec.cast (by decide : 27 + 5 = 32) (icLdrLineAddr ldr ++ 0#5) ∧
      env.beatIdx.val = (icLdrWordIndex ldr).toNat)
  loaderDrainsFetch :
    icLdrValid (icLoader (cpuICache s.1)) = 1#1 →
    (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).s1InValid = 0#1 ∧
    (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).s2Valid = 0#1
  loaderLineAbsent :
    let ldr := icLoader (cpuICache s.1)
    icLdrValid ldr = 1#1 → ∀ w : Fin 4,
      ¬(tagWordValid ((s.2.icacheTags w).mem ((icLdrLineAddr ldr).extractLsb' 0 7)) = 1#1 ∧
        tagWordAddr ((s.2.icacheTags w).mem ((icLdrLineAddr ldr).extractLsb' 0 7)) =
          (icLdrLineAddr ldr).extractLsb' 7 20)
  decMissAbsent :
    let _dec := icDecode (cpuICache s.1)
    (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).s2Valid = 1#1 → qget(_dec.hitValid) = 0#1 →
    ∀ w : Fin 4,
      ¬(tagWordValid ((s.2.icacheTags w).mem (qget(_dec.mmu.pageOff).extractLsb' 5 7)) = 1#1 ∧
        tagWordAddr ((s.2.icacheTags w).mem (qget(_dec.mmu.pageOff).extractLsb' 5 7)) =
          qget(_dec.mmu.tlb.ppn))
  s1RdAligned :
    (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).s1InValid = 1#1 → ¬icS1PendingFlush s → ∀ w : Fin 4,
      (s.2.icacheTags w).rdReg =
        (s.2.icacheTags w).mem ((Fetch.FetchStateRec.ofQ (cpuFetch s.1)).pcReg.extractLsb' 5 7) ∧
      (s.2.icacheBanks w).rdReg =
        (s.2.icacheBanks w).mem ((Fetch.FetchStateRec.ofQ (cpuFetch s.1)).pcReg.extractLsb' 3 9)
  tagUnique :
    ∀ (set : BitVec 7) (tag : BitVec 20) (w1 w2 : Fin 4),
      tagWordValid ((s.2.icacheTags w1).mem set) = 1#1 →
      tagWordAddr ((s.2.icacheTags w1).mem set) = tag →
      tagWordValid ((s.2.icacheTags w2).mem set) = 1#1 →
      tagWordAddr ((s.2.icacheTags w2).mem set) = tag → w1 = w2

/-- Direct projection of `ICacheBusInv.tagUnique` in the exact `hIcTagUniq'` shape required by
`PipeInv.pipeGhostInv_preserve_bareMMode`. -/
theorem icacheBusInv_hIcTagUniq {img : ByteArray} {baseAddr : BitVec 32}
    {s : CoreBridge.CoreWithRams} {env : Bao1xBusEnvState}
    (h : ICacheBusInv img baseAddr s env) :
    ∀ (set : BitVec 7), icLdrFlushPending (icLoader (cpuICache s.1)) = 0#1 →
      icacheSetFlushed (cpuICache s.1) set → ∀ (tag : BitVec 20) (w1 w2 : Fin 4),
        tagWordValid ((s.2.icacheTags w1).mem set) = 1#1 →
        tagWordAddr ((s.2.icacheTags w1).mem set) = tag →
        tagWordValid ((s.2.icacheTags w2).mem set) = 1#1 →
        tagWordAddr ((s.2.icacheTags w2).mem set) = tag → w1 = w2 :=
  fun set _ _ tag w1 w2 => h.tagUnique set tag w1 w2
/-- **Clean Entry Establishes `ICacheBusInv` (`icacheBusInv_of_cleanEntry`):** -/
theorem icacheBusInv_of_cleanEntry (img : ByteArray) (baseAddr : BitVec 32)
    (s : CoreBridge.CoreWithRams) (env : Bao1xBusEnvState) (pc0 : BitVec 32)
    (hClean : Bao1xCleanCoreEntry img baseAddr s env pc0) : ICacheBusInv img baseAddr s env :=
  { coherent := hClean.icacheCoherent, idleNoBurst := fun _ => hClean.busEnvIdle.1
  , loaderBusSync := fun h1 => absurd (hClean.loadersIdle.1.symm.trans h1) (by decide)
  , loaderDrainsFetch := fun h1 => absurd (hClean.loadersIdle.1.symm.trans h1) (by decide)
  , loaderLineAbsent := fun h1 => absurd (hClean.loadersIdle.1.symm.trans h1) (by decide)
  , decMissAbsent := fun hS2 => absurd (hClean.fetchPipeEmpty.2.symm.trans hS2) (by decide)
  , s1RdAligned := fun hS1 => absurd (hClean.fetchPipeEmpty.1.symm.trans hS1) (by decide)
  , tagUnique := fun set tag w1 w2 =>
      hClean.bareMMode.coreInv.2.2.2.2.2.2.2.1.2.2.2.2.2.1 set
        hClean.bareMMode.icFlushPendZero (Or.inl hClean.bareMMode.icFlushDone) tag w1 w2 }
/-- Discharge `hS1TagNoErr` from `ICacheNoTagError`. -/
theorem s1TagNoErr_of_noTagError {s : CoreBridge.CoreWithRams} (hNoErr : ICacheNoTagError s) :
    (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).s1InValid = 1#1 →
    ∀ w : Fin 4,
      let set := (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).pcReg.extractLsb' 5 7
      tagWordValid ((s.2.icacheTags w).mem set) = 1#1 →
      tagWordAddr ((s.2.icacheTags w).mem set) =
        (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).pcReg.extractLsb' 12 20 →
      tagWordError ((s.2.icacheTags w).mem set) = 0#1 :=
  fun _ w hv _ => hNoErr w _ hv
/-- Discharge `hS1TagNoErr` when `s1InValid = 1#1` fetches an address inside `img`. -/
theorem s1TagNoErr_of_inImg {img : ByteArray} {baseAddr : BitVec 32}
    {s : CoreBridge.CoreWithRams} {env : Bao1xBusEnvState}
    (hInv : ICacheBusInv img baseAddr s env)
    (hInImg : (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).s1InValid = 1#1 →
      ∃ i, ∃ (_ : i < img.size),
        wordAlign32 (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).pcReg =
          baseAddr + BitVec.ofNat 32 i) :
    (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).s1InValid = 1#1 →
    ∀ w : Fin 4,
      let set := (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).pcReg.extractLsb' 5 7
      tagWordValid ((s.2.icacheTags w).mem set) = 1#1 →
      tagWordAddr ((s.2.icacheTags w).mem set) =
        (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).pcReg.extractLsb' 12 20 →
      tagWordError ((s.2.icacheTags w).mem set) = 0#1 := by
  intro hS1 w set hv ha
  have hLdr0 : icLdrValid (icLoader (cpuICache s.1)) = 0#1 := by
    rcases bv1_cases (icLdrValid (icLoader (cpuICache s.1))) with h0 | h1; exact h0
    exact absurd ((hInv.loaderDrainsFetch h1).1.symm.trans hS1) (by decide)
  obtain ⟨i, hi, hEq⟩ := hInImg hS1
  let pc := (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).pcReg
  have hPcSplit : BitVec.cast (by decide : 20 + 12 = 32)
      (pc.extractLsb' 12 20 ++ pc.extractLsb' 0 12) = pc := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']; grind
  have hWA := bv_wordAlign32_from_bank64 (pc.extractLsb' 12 20) (pc.extractLsb' 0 12) ⟨0, by decide⟩
  dsimp only at hWA
  simp only [hPcSplit, (bv_pcReg_extracts pc).1, (bv_pcReg_extracts pc).2.1,
    (bv_pcReg_extracts pc).2.2.1, Nat.add_zero, BitVec.add_zero] at hWA
  let j8 : Fin 8 := ⟨if pc.extractLsb' 2 1 = 1#1 then 4 else 0, by split <;> decide⟩
  exact (hInv.coherent.validBanksCoherent w (pc.extractLsb' 5 7) (pc.extractLsb' 3 2) hv
    (fun h => absurd (hLdr0.symm.trans h.1) (by decide)) j8 i hi
    (by rw [ha]; exact hWA.symm.trans hEq)).1

/-- **Unconditional Preservation of `ICacheNoTagError` (`icacheNoTagError_preserve`):** -/
theorem icacheNoTagError_preserve (img : ByteArray) (baseAddr : BitVec 32)
    (s s' : CoreBridge.CoreWithRams) (env env' : Bao1xBusEnvState)
    (inp : Core.CpuAclkIn.interp)
    (hBare : CoreBareMModeInv s) (hInv : ICacheBusInv img baseAddr s env)
    (hNoErr : ICacheNoTagError s) (hStep : CoreBusStep s env inp s' env')
    (hNoRst : qget(inp.rst) = 0#1) :
    ICacheNoTagError s' := by
  let effIn := feedCoreBusEnv env inp
  obtain ⟨v⟩ := stepCpuAclk_icacheView s.1 (feedRamsToCpuAclk s.2 effIn)
  have hRst0 : (feedRamsToCpuAclk s.2 effIn).1 = 0#1 := by
    rcases inp with ⟨_, _, _, _, _, _, _, _, ⟨⟩⟩; exact hNoRst
  have hRspErr0 : BitVec.ofBool (BitVec.ofBool
      (asBv2 (feedRamsToCpuAclk s.2 effIn).2.2.2.1.2.2.2.1 == AxiResp.okay.toQ) == 0#1) = 0#1 := by
    have hE : (feedRamsToCpuAclk s.2 effIn).2.2.2.1 = env.ibusRsp := by
      rcases inp with ⟨_, _, _, _, _, _, _, _, ⟨⟩⟩; rfl
    rw [hE, show env.ibusRsp.2.2.2.1 = AxiResp.okay.toQ from env.ibusRsp_props.2.1]; decide
  have hIcEqs := icacheNext_postFlush_eqs v.icIn (by rw [v.hICache.2.1]; exact hRst0)
    (by rw [v.hICache.2.1]; exact hBare.icFlushPendZero)
    (by rw [v.hICache.2.1]; exact hBare.icFlushDone) (by rw [v.hICache.2.1]; exact hRspErr0)
  intro w set hv'
  have hTagStep := hStep.1.2.2.1 w; rw [v.hICache.2.2.2.2.2] at hTagStep
  rw [syncRam_unmasked_mem_eq hTagStep set] at hv' ⊢
  by_cases hWr :
      ramWrEn (ramCmdWr (qvec4Get (evalQFns ICache.icacheNextFn v.icIn).2.2 w)) = 1#1 ∧
      set = ramWrAddr (ramCmdWr (qvec4Get (evalQFns ICache.icacheNextFn v.icIn).2.2 w))
  · simp only [hWr, and_self, ↓reduceIte] at hv' ⊢
    rw [(hIcEqs.2.2.2.2.2.2.2.2 w).2.2.2.1, v.hICache.2.1]
    rcases bv1_cases (icLdrValid (icLoader (cpuICache s.1))) with hL0 | hL1
    · exact (hBare.coreInv.2.2.2.2.2.2.2.1.2.1 hL0).2
    · exact (hInv.coherent.activeLoaderCoherent hL1).1
  · simp only [hWr, ↓reduceIte] at hv' ⊢; exact hNoErr w set hv'

/-- Shared single-cycle ICache/Fetch/IBus step equations extracted from `CoreBusStep` +
`ICacheStepView`. Parameterized by `fullIn`, `rspV`, `lastBeat`, `fillV` for O(1) unification. -/
private structure ICacheStepCtx
    (s s' : CoreBridge.CoreWithRams) (env : Bao1xBusEnvState)
    (inp fullIn : Core.CpuAclkIn.interp) (v : ICacheStepView s.1 fullIn)
    (rspV lastBeat fillV : BitVec 1) : Prop where
  hIbusIn      : fullIn.2.2.2.1 = env.ibusRsp
  hSramBanks   : fullIn.2.2.2.2.2.1.1 = qvec4OfFn (fun w => (s.2.icacheBanks w).rdReg)
  hSramTags    : fullIn.2.2.2.2.2.1.2.1 = qvec4OfFn (fun w => (s.2.icacheTags w).rdReg)
  hDbgIn       : fullIn.2.2.2.2.2.2.1 = inp.2.2.2.2.2.2.1
  hDec'        : icDecode (cpuICache s'.1) =
                   if (BitVec.ofBool (v.s1OutRdy == 0#1) != 0#1) = true
                   then icDecode (cpuICache s.1)
                   else (v.icRes.2.2.2.2.2.2.2.2.2.2.2.1.2.2.1, v.icMmu,
                     v.icRes.2.2.2.2.2.2.2.2.2.2.2.1.1,
                     v.icRes.2.2.2.2.2.2.2.2.2.2.2.1.2.1, ())
  hLdrV'       : icLdrValid (icLoader (cpuICache s'.1)) =
                   (fillV ||| (BitVec.ofBool (lastBeat == 0#1) &&&
                     icLdrValid (icLoader (cpuICache s.1))))
  hLdrAddr'    : icLdrLineAddr (icLoader (cpuICache s'.1)) =
                   if (fillV != 0#1) = true
                   then BitVec.cast (by decide : 20 + 7 = 27)
                     (qget((icDecode (cpuICache s.1)) .mmu.tlb.ppn) ++
                      qget((icDecode (cpuICache s.1)) .mmu.pageOff).extractLsb' 5 7)
                   else icLdrLineAddr (icLoader (cpuICache s.1))
  hLdrErr'     : icLdrHadError (icLoader (cpuICache s'.1)) =
                   (BitVec.ofBool (lastBeat == 0#1) &&& icLdrHadError (icLoader (cpuICache s.1)))
  hLdrCmd'     : icLdrCmdSent (icLoader (cpuICache s'.1)) =
                   (BitVec.ofBool (lastBeat == 0#1) &&& (icLdrCmdSent (icLoader (cpuICache s.1))
                     ||| (icLdrValid (icLoader (cpuICache s.1)) &&& 1#1)))
  hLdrWay'     : icLdrWayAlloc (icLoader (cpuICache s'.1)) =
                   if (BitVec.ofBool (icLdrValid (icLoader (cpuICache s.1)) == 0#1) != 0#1) = true
                   then icLdrWayAlloc (icLoader (cpuICache s.1)) + 1#2
                   else icLdrWayAlloc (icLoader (cpuICache s.1))
  hLdrIdx'     : icLdrWordIndex (icLoader (cpuICache s'.1)) =
                   if (rspV != 0#1) = true then icLdrWordIndex (icLoader (cpuICache s.1)) + 1#2
                   else icLdrWordIndex (icLoader (cpuICache s.1))
  hBanksCmd    : ∀ w : Fin 4,
                 let ldr := icLoader (cpuICache s.1)
                 let bc := qvec4Get (evalQFns ICache.icacheNextFn v.icIn).2.1 w
                 (ramWrEn (ramCmdWr bc) = 1#1 ↔
                   rspV = 1#1 ∧ icLdrWayAlloc ldr = BitVec.ofNat 2 w.val) ∧
                 ramWrAddr (ramCmdWr bc) =
                   ((icLdrLineAddr ldr).extractLsb' 0 7 ++ icLdrWordIndex ldr) ∧
                 ramWrData (ramCmdWr bc) = fullIn.2.2.2.1.2.2.1 ∧
                 ramRdEn (ramCmdRd bc) = BitVec.ofBool (BitVec.ofBool (v.s1InRdy == 0#1) == 0#1) ∧
                 ramRdAddr (ramCmdRd bc) =
                   (BitVec.cast (by decide : 31 + 1 = 32)
                     (v.pcSel.extractLsb' 1 31 ++ 0#1)).extractLsb' 3 9
  hTagsCmd     : ∀ w : Fin 4,
                 let ldr := icLoader (cpuICache s.1)
                 let tc := qvec4Get (evalQFns ICache.icacheNextFn v.icIn).2.2 w
                 (ramWrEn (ramCmdWr tc) = 1#1 ↔
                   lastBeat = 1#1 ∧ icLdrWayAlloc ldr = BitVec.ofNat 2 w.val) ∧
                 ramWrAddr (ramCmdWr tc) = (icLdrLineAddr ldr).extractLsb' 0 7 ∧
                 tagWordValid (ramWrData (ramCmdWr tc)) = 1#1 ∧
                 tagWordError (ramWrData (ramCmdWr tc)) = icLdrHadError ldr ∧
                 tagWordAddr (ramWrData (ramCmdWr tc)) = (icLdrLineAddr ldr).extractLsb' 7 20 ∧
                 ramRdEn (ramCmdRd tc) = BitVec.ofBool (BitVec.ofBool (v.s1InRdy == 0#1) == 0#1) ∧
                 ramRdAddr (ramCmdRd tc) =
                   (BitVec.cast (by decide : 31 + 1 = 32)
                     (v.pcSel.extractLsb' 1 31 ++ 0#1)).extractLsb' 5 7
  hIcCmdV      : qget((cpuAclkStepFn s.1 fullIn).2 .ibusCmd.cmdValid) =
                   (icLdrValid (icLoader (cpuICache s.1)) &&&
                     BitVec.ofBool (icLdrCmdSent (icLoader (cpuICache s.1)) == 0#1))
  hIcCmdA      : qget((cpuAclkStepFn s.1 fullIn).2 .ibusCmd.cmdAddr) =
                   BitVec.cast (by decide : 27 + 5 = 32)
                     (icLdrLineAddr (icLoader (cpuICache s.1)) ++ 0#5)
  hDecMissEq   : v.icRes.2.2.2.1 =
                   BitVec.ofBool (qget((icDecode (cpuICache s.1)) .hitValid) == 0#1)
  hDecDataEq   : v.icRes.2.2.1 = qget((icDecode (cpuICache s.1)) .fetchData)
  hPrefHaltLdr : icLdrValid (icLoader (cpuICache s.1)) = 1#1 → v.fIn.1 = 1#1
  hLdr0OfPref0 : v.fIn.1 = 0#1 → icLdrValid (icLoader (cpuICache s.1)) = 0#1
  hS1InEqOut   : v.s1InRdy = v.s1OutRdy
  hItlbPpn     : v.icMmu.1.1 = (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).pcReg.extractLsb' 12 20
  hItlbPageOff : v.icMmu.2.1 = (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).pcReg.extractLsb' 0 12
  hFtS1'       : (Fetch.FetchStateRec.ofQ (cpuFetch s'.1)).s1InValid =
                   if (v.s1OutRdy != 0#1) = true
                   then (BitVec.ofBool (v.fIn.2.2.2.2.2.2.2.1 == 0#1) &&&
                     BitVec.ofBool (v.fIn.1 == 0#1))
                   else (BitVec.ofBool (v.ibusFlush == 0#1) &&&
                     (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).s1InValid)
  hFtS2'       : (Fetch.FetchStateRec.ofQ (cpuFetch s'.1)).s2Valid =
                   if (v.s1OutRdy != 0#1) = true
                   then ((Fetch.FetchStateRec.ofQ (cpuFetch s.1)).s1InValid &&&
                     BitVec.ofBool (v.ibusFlush == 0#1))
                   else (BitVec.ofBool (v.ibusFlush == 0#1) &&&
                     (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).s2Valid)
  hFtPc'       : (Fetch.FetchStateRec.ofQ (cpuFetch s'.1)).pcReg =
                   if ((v.s1OutRdy ||| (v.ibusCls.2.1 ||| v.jumpOut.1)) != 0#1) = true
                   then BitVec.cast (by decide : 31 + 1 = 32) (v.pcSel.extractLsb' 1 31 ++ 0#1)
                   else (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).pcReg
  hFillProps   : fillV = 1#1 → (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).s2Valid = 1#1 ∧
                   qget((icDecode (cpuICache s.1)) .hitValid) = 0#1 ∧
                   icLdrValid (icLoader (cpuICache s.1)) = 0#1 ∧
                   v.s1OutRdy = 0#1 ∧ v.ibusFlush = 1#1
  hRspVProps   : rspV = 1#1 → env.burstActive = true ∧
                   icLdrValid (icLoader (cpuICache s.1)) = 1#1 ∧
                   icLdrCmdSent (icLoader (cpuICache s.1)) = 1#1 ∧
                   env.burstAddr = BitVec.cast (by decide : 27 + 5 = 32)
                     (icLdrLineAddr (icLoader (cpuICache s.1)) ++ 0#5) ∧
                   env.beatIdx.val = (icLdrWordIndex (icLoader (cpuICache s.1))).toNat ∧
                   fullIn.2.2.2.1.2.2.1 = readWord64 env.codeMem env.ibusBeatAddr
  hRspV0OfLdr0 : icLdrValid (icLoader (cpuICache s.1)) = 0#1 → rspV = 0#1
  hLast0OfLdr0 : icLdrValid (icLoader (cpuICache s.1)) = 0#1 → lastBeat = 0#1
  hF0OfLdr1    : icLdrValid (icLoader (cpuICache s.1)) = 1#1 → fillV = 0#1

private theorem mkICacheStepCtx {img : ByteArray} {baseAddr : BitVec 32}
    {s s' : CoreBridge.CoreWithRams} {env env' : Bao1xBusEnvState}
    {inp : Core.CpuAclkIn.interp}
    (hBare : CoreBareMModeInv s) (hInv : ICacheBusInv img baseAddr s env)
    (hStep : CoreBusStep s env inp s' env') (hNoRst : qget(inp.rst) = 0#1)
    (v : ICacheStepView s.1 (feedRamsToCpuAclk s.2 (feedCoreBusEnv env inp))) :
    let fullIn := feedRamsToCpuAclk s.2 (feedCoreBusEnv env inp)
    let rspV := fullIn.2.2.2.1.2.1
    let lastBeat := rspV &&& BitVec.ofBool (icLdrWordIndex (icLoader (cpuICache s.1)) == 3#2)
    let fillV := (cpuFetch s.1).2.2.2.2.1 &&& (v.icRes.2.2.2.1 &&&
      (BitVec.ofBool (v.icRes.2.2.2.2.2.1 == 0#1) &&&
       BitVec.ofBool (v.icRes.2.2.2.2.2.2.1 == 0#1)))
    ICacheStepCtx s s' env inp fullIn v rspV lastBeat fillV := by
  have hCpuEq := hStep.1.1
  let fullIn := feedRamsToCpuAclk s.2 (feedCoreBusEnv env inp)
  have hRst0 : fullIn.1 = 0#1 := by rcases inp with ⟨_, _, _, _, _, _, _, _, ⟨⟩⟩; exact hNoRst
  have hIbusIn : fullIn.2.2.2.1 = env.ibusRsp := by
    rcases inp with ⟨_, _, _, _, _, _, _, _, ⟨⟩⟩; rfl
  have hSramBanks : fullIn.2.2.2.2.2.1.1 = qvec4OfFn (fun w => (s.2.icacheBanks w).rdReg) := by
    rcases inp with ⟨_, _, _, _, _, _, _, _, ⟨⟩⟩; rfl
  have hSramTags : fullIn.2.2.2.2.2.1.2.1 = qvec4OfFn (fun w => (s.2.icacheTags w).rdReg) := by
    rcases inp with ⟨_, _, _, _, _, _, _, _, ⟨⟩⟩; rfl
  have hDbgIn : fullIn.2.2.2.2.2.2.1 = inp.2.2.2.2.2.2.1 := by
    rcases inp with ⟨_, _, _, _, _, _, _, _, ⟨⟩⟩; rfl
  have hIbusP := env.ibusRsp_props
  have hCmdRdy1 : fullIn.2.2.2.1.1 = 1#1 := by rw [hIbusIn]; exact hIbusP.1
  have hRspErr0 : BitVec.ofBool (BitVec.ofBool
      (asBv2 fullIn.2.2.2.1.2.2.2.1 == AxiResp.okay.toQ) == 0#1) = 0#1 := by
    rw [hIbusIn, show env.ibusRsp.2.2.2.1 = AxiResp.okay.toQ from hIbusP.2.1]; decide
  have hIcEqs := icacheNext_postFlush_eqs v.icIn
    (by rw [v.hICache.2.1]; exact hRst0) (by rw [v.hICache.2.1]; exact hBare.icFlushPendZero)
    (by rw [v.hICache.2.1]; exact hBare.icFlushDone) (by rw [v.hICache.2.1]; exact hRspErr0)
  let ldr := icLoader (cpuICache s.1); let dec := icDecode (cpuICache s.1)
  let ft := Fetch.FetchStateRec.ofQ (cpuFetch s.1); let rspV := fullIn.2.2.2.1.2.1
  let lastBeat := rspV &&& BitVec.ofBool (icLdrWordIndex ldr == 3#2)
  let fillV := (cpuFetch s.1).2.2.2.2.1 &&& (v.icRes.2.2.2.1 &&&
    (BitVec.ofBool (v.icRes.2.2.2.2.2.1 == 0#1) &&&
     BitVec.ofBool (v.icRes.2.2.2.2.2.2.1 == 0#1)))
  have hDecMissEq : v.icRes.2.2.2.1 = BitVec.ofBool (qget(dec.hitValid) == 0#1) := by
    rw [v.hLookup.1]; rfl
  have hPrefHaltLdr : icLdrValid ldr = 1#1 → v.fIn.1 = 1#1 := fun h1 => by
    rw [v.hFetch.2.1, v.hLookup.1]; change ((icLdrValid ldr ||| _) ||| v.icFlush) = 1#1
    rw [h1]; simp [bv1_one_or]
  have hMmuBusy0 : v.fIn.2.2.2.2.2.2.1 = 0#1 := by
    rw [v.hFetch.2.2.2.2.2.1, show asPtwBv3 (cpuMmu s.1).2.2.1.1 = 0#3 from hBare.ptwIdle]; simp
  have hFtEqs := fetchNext_bareMMode_step_eqs (cpuFetch s.1) fullIn.2.1 v.fIn
    hBare.fetchBooted hMmuBusy0
  have hRspV0OfLdr0 : icLdrValid ldr = 0#1 → rspV = 0#1 := fun h0 => by
    dsimp only [rspV]; rw [hIbusIn]; exact hIbusP.2.2.1 (hInv.idleNoBurst h0)
  exact
    { hIbusIn := hIbusIn, hSramBanks := hSramBanks, hSramTags := hSramTags, hDbgIn := hDbgIn
    , hDec' := by rw [hCpuEq, v.hICache.1, hIcEqs.1, v.hICache.2.1]
    , hLdrV' := by rw [hCpuEq, v.hICache.1, hIcEqs.2.1, v.hICache.2.1]
    , hLdrAddr' := by rw [hCpuEq, v.hICache.1, hIcEqs.2.2.1, v.hICache.2.1]
    , hLdrErr' := by rw [hCpuEq, v.hICache.1, hIcEqs.2.2.2.1, v.hICache.2.1]
    , hLdrCmd' := by
        rw [hCpuEq, v.hICache.1, hIcEqs.2.2.2.2.1, v.hICache.2.1]
        change (BitVec.ofBool (lastBeat == 0#1) &&&
          (icLdrCmdSent ldr ||| (icLdrValid ldr &&& fullIn.2.2.2.1.1))) = _; rw [hCmdRdy1]
    , hLdrWay' := by rw [hCpuEq, v.hICache.1, hIcEqs.2.2.2.2.2.1, v.hICache.2.1]
    , hLdrIdx' := by rw [hCpuEq, v.hICache.1, hIcEqs.2.2.2.2.2.2.1, v.hICache.2.1]
    , hBanksCmd := fun w => let h := hIcEqs.2.2.2.2.2.2.2.1 w
        ⟨by rw [h.1, v.hICache.2.1], by rw [h.2.1, v.hICache.2.1],
         by rw [h.2.2.1, v.hICache.2.1], by rw [h.2.2.2.1, v.hICache.2.1],
         by rw [h.2.2.2.2, v.hICache.2.1]⟩
    , hTagsCmd := fun w => let h := hIcEqs.2.2.2.2.2.2.2.2 w
        ⟨by rw [h.1, v.hICache.2.1], by rw [h.2.1, v.hICache.2.1], h.2.2.1,
         by rw [h.2.2.2.1, v.hICache.2.1], by rw [h.2.2.2.2.1, v.hICache.2.1],
         by rw [h.2.2.2.2.2.1, v.hICache.2.1], by rw [h.2.2.2.2.2.2, v.hICache.2.1]⟩
    , hIcCmdV := by rw [v.hICache.2.2.1, v.hLookup.1]; rfl
    , hIcCmdA := by rw [v.hICache.2.2.2.1, v.hLookup.1]; rfl
    , hDecMissEq := hDecMissEq
    , hDecDataEq := by rw [v.hLookup.1]; rfl
    , hPrefHaltLdr := hPrefHaltLdr
    , hLdr0OfPref0 := fun h0 => by
        rcases bv1_cases (icLdrValid ldr) with h | h; exact h
        exact absurd ((hPrefHaltLdr h).symm.trans h0) (by decide)
    , hS1InEqOut := by rw [v.hFetch.2.2.2.2.2.2.2.2.2.2.1, hMmuBusy0]; simp [bv1_and_one]
    , hItlbPpn := by
        rw [v.hMmu.2.2.2]; dsimp only
        rw [v.hMmu.1, mmuLookup_itlb_paddrHi_of_satpBare v.mmuLIn
          (v.hMmu.2.1.trans hBare.satpBare), v.hMmu.2.2.1]; rfl
    , hItlbPageOff := by rw [v.hMmu.2.2.2]; rfl
    , hFtS1' := by
        rw [hCpuEq, v.hFetch.1, hRst0, hFtEqs.1, ← v.hFetch.2.2.2.2.2.2.2.2.2.1,
          v.hFetch.2.2.2.2.2.2.1]; rfl
    , hFtS2' := by
        rw [hCpuEq, v.hFetch.1, hRst0, hFtEqs.2.1, ← v.hFetch.2.2.2.2.2.2.2.2.2.1,
          v.hFetch.2.2.2.2.2.2.1]; rfl
    , hFtPc' := by
        rw [hCpuEq, v.hFetch.1, hRst0, hFtEqs.2.2, ← v.hFetch.2.2.2.2.2.2.2.2.2.1,
          ← v.hFetch.2.2.2.2.2.2.2.2.2.2.2.2, v.hFetch.2.2.2.2.2.2.2.1,
          v.hFetch.2.2.2.2.2.2.2.2.1]; rfl
    , hFillProps := fun hF1 => by
        obtain ⟨hS2, hR1⟩ := (bv1_and_eq_one_iff _ _).mp hF1
        obtain ⟨hMiss, hR2⟩ := (bv1_and_eq_one_iff _ _).mp hR1
        obtain ⟨hRef0, hExc0⟩ := (bv1_and_eq_one_iff _ _).mp hR2
        rw [hDecMissEq, bv1_not_eq_one_iff] at hMiss; rw [bv1_not_eq_one_iff] at hRef0 hExc0
        have hL0 : icLdrValid ldr = 0#1 := by
          rcases bv1_cases (icLdrValid ldr) with h0 | h1; exact h0
          exact absurd ((hInv.loaderDrainsFetch h1).2.symm.trans hS2) (by decide)
        have hS2Halt1 : v.ibusCls.1 = 1#1 := by
          rw [v.hLookup.2.1]; change ((cpuFetch s.1).2.2.2.2.1 &&& (_ ||| (_ |||
            (v.icRes.2.2.2.1 ||| _)))) = 1#1
          rw [hS2, hDecMissEq, hMiss]; simp [bv1_one_or, bv1_or_one]
        have hRedo1 : v.ibusCls.2.1 = 1#1 := by
          rw [v.hLookup.2.1]; change ((cpuFetch s.1).2.2.2.2.1 &&& (_ |||
            (BitVec.ofBool (v.icRes.2.2.2.2.2.2.1 == 0#1) &&& v.icRes.2.2.2.1))) = 1#1
          rw [hS2, hExc0, hDecMissEq, hMiss]; simp [bv1_or_one]
        exact ⟨hS2, hMiss, hL0,
          by rw [v.hFetch.2.2.2.2.2.2.2.2.2.1, v.hFetch.2.2.2.2.1, hS2Halt1]; simp,
          by rw [v.hFetch.2.2.2.2.2.2.2.2.2.2.2.1, hRedo1]; simp [bv1_or_one]⟩
    , hRspVProps := fun hR1 => by
        have hBa : env.burstActive = true := by
          cases hB : env.burstActive
          · exact absurd ((by dsimp only [rspV]; rw [hIbusIn]; exact hIbusP.2.2.1 hB :
              rspV = 0#1).symm.trans hR1) (by decide)
          · rfl
        have hL1 : icLdrValid ldr = 1#1 := by
          rcases bv1_cases (icLdrValid ldr) with h0 | h1
          · rw [hInv.idleNoBurst h0] at hBa; exact False.elim (Bool.false_ne_true hBa)
          · exact h1
        have hC1 : icLdrCmdSent ldr = 1#1 := by
          rcases bv1_cases (icLdrCmdSent ldr) with h0 | h1
          · rw [((hInv.loaderBusSync hL1).1 h0).1] at hBa; exact False.elim (Bool.false_ne_true hBa)
          · exact h1
        have hSync := (hInv.loaderBusSync hL1).2 hC1
        exact ⟨hBa, hL1, hC1, hSync.2.1, hSync.2.2,
          by rw [hIbusIn]; exact (hIbusP.2.2.2 hBa).2⟩
    , hRspV0OfLdr0 := hRspV0OfLdr0
    , hLast0OfLdr0 := fun h0 => by
        change (rspV &&& _) = 0#1; rw [hRspV0OfLdr0 h0]; simp
    , hF0OfLdr1 := fun hL1 => by
        rw [show (cpuFetch s.1).2.2.2.2.1 = 0#1 from (hInv.loaderDrainsFetch hL1).2]; simp }

private theorem icacheStep_loader_tags {img : ByteArray} {baseAddr : BitVec 32}
    {s s' : CoreBridge.CoreWithRams} {env env' : Bao1xBusEnvState}
    {inp : Core.CpuAclkIn.interp}
    (hBare : CoreBareMModeInv s) (hInv : ICacheBusInv img baseAddr s env)
    (hStep : CoreBusStep s env inp s' env')
    (v : ICacheStepView s.1 (feedRamsToCpuAclk s.2 (feedCoreBusEnv env inp)))
    {rspV lastBeat fillV : BitVec 1}
    (hRspDef : rspV = (feedRamsToCpuAclk s.2 (feedCoreBusEnv env inp)).2.2.2.1.2.1)
    (hLbDef : lastBeat = rspV &&& BitVec.ofBool (icLdrWordIndex (icLoader (cpuICache s.1)) == 3#2))
    (c : ICacheStepCtx s s' env inp (feedRamsToCpuAclk s.2 (feedCoreBusEnv env inp)) v
      rspV lastBeat fillV) :
    (icLdrValid (icLoader (cpuICache s'.1)) = 0#1 → env'.burstActive = false) ∧
    (let ldr' := icLoader (cpuICache s'.1)
     icLdrValid ldr' = 1#1 →
       (icLdrCmdSent ldr' = 0#1 → env'.burstActive = false ∧ icLdrWordIndex ldr' = 0#2) ∧
       (icLdrCmdSent ldr' = 1#1 → env'.burstActive = true ∧
         env'.burstAddr = BitVec.cast (by decide : 27 + 5 = 32) (icLdrLineAddr ldr' ++ 0#5) ∧
         env'.beatIdx.val = (icLdrWordIndex ldr').toNat)) ∧
    (icLdrValid (icLoader (cpuICache s'.1)) = 1#1 →
      (Fetch.FetchStateRec.ofQ (cpuFetch s'.1)).s1InValid = 0#1 ∧
      (Fetch.FetchStateRec.ofQ (cpuFetch s'.1)).s2Valid = 0#1) ∧
    (∀ (set : BitVec 7) (tag : BitVec 20) (w1 w2 : Fin 4),
      tagWordValid ((s'.2.icacheTags w1).mem set) = 1#1 →
      tagWordAddr ((s'.2.icacheTags w1).mem set) = tag →
      tagWordValid ((s'.2.icacheTags w2).mem set) = 1#1 →
      tagWordAddr ((s'.2.icacheTags w2).mem set) = tag → w1 = w2) ∧
    (let ldr' := icLoader (cpuICache s'.1)
     icLdrValid ldr' = 1#1 → ∀ w : Fin 4,
       ¬(tagWordValid ((s'.2.icacheTags w).mem ((icLdrLineAddr ldr').extractLsb' 0 7)) = 1#1 ∧
         tagWordAddr ((s'.2.icacheTags w).mem ((icLdrLineAddr ldr').extractLsb' 0 7)) =
           (icLdrLineAddr ldr').extractLsb' 7 20)) := by
  let ldr := icLoader (cpuICache s.1); let ldr' := icLoader (cpuICache s'.1)
  have hIbusP := env.ibusRsp_props; have hEnvStep := hStep.2
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hL0'
    rw [hEnvStep]; dsimp only [Bao1xBusEnvState.step, busCmdOfCoreOut]; rw [c.hIcCmdV]
    rcases bv1_cases (icLdrValid ldr) with hL0 | hL1
    · rw [hInv.idleNoBurst hL0, hL0]; simp
    · rcases bv1_cases (icLdrCmdSent ldr) with hC0 | hC1
      · have hR0 : rspV = 0#1 := by
          rw [hRspDef, c.hIbusIn]; exact hIbusP.2.2.1 ((hInv.loaderBusSync hL1).1 hC0).1
        have hLb0 : lastBeat = 0#1 := by rw [hLbDef, hR0]; simp
        rw [c.hLdrV', hLb0, hL1] at hL0'; simp [bv1_or_one] at hL0'
      · have hSync := (hInv.loaderBusSync hL1).2 hC1
        have hR1 : rspV = 1#1 := by rw [hRspDef, c.hIbusIn]; exact (hIbusP.2.2.2 hSync.1).1
        have hW3 : icLdrWordIndex ldr = 3#2 := by
          by_cases h3 : icLdrWordIndex ldr = 3#2; exact h3
          have hLb0 : lastBeat = 0#1 := by rw [hLbDef, hR1, beq_false_of_ne h3]; decide
          rw [c.hLdrV', hLb0, hL1] at hL0'; simp [bv1_or_one] at hL0'
        have hBeat3 : ¬env.beatIdx.val < 3 := by rw [hSync.2.2, hW3]; decide
        simp [hSync.1, hBeat3, show icLdrCmdSent (icLoader (cpuICache s.1)) = 1#1 from hC1]
  · intro hL1'
    rcases bv1_cases (icLdrValid ldr) with hL0 | hL1
    · have hBaF := hInv.idleNoBurst hL0; have hR0 := c.hRspV0OfLdr0 hL0
      have hC0' : icLdrCmdSent ldr' = 0#1 := by
        have hC0 : icLdrCmdSent ldr = 0#1 := by
          rcases bv1_cases (icLdrCmdSent ldr) with h | h; exact h
          exact absurd (hL0.symm.trans (hBare.coreInv.2.2.2.2.2.2.2.1.1 h)) (by decide)
        rw [c.hLdrCmd', hL0, hC0]; simp
      have hW0' : icLdrWordIndex ldr' = 0#2 := by
        rw [c.hLdrIdx', hR0]; simpa using (hBare.coreInv.2.2.2.2.2.2.2.1.2.1 hL0).1
      have hBaF' : env'.burstActive = false := by
        rw [hEnvStep]; dsimp only [Bao1xBusEnvState.step, busCmdOfCoreOut]
        rw [c.hIcCmdV, hBaF, hL0]; simp
      exact ⟨fun _ => ⟨hBaF', hW0'⟩, fun h => absurd (hC0'.symm.trans h) (by decide)⟩
    · have hF0 := c.hF0OfLdr1 hL1
      rcases bv1_cases (icLdrCmdSent ldr) with hC0 | hC1
      · have ⟨hBaF, hW0⟩ := (hInv.loaderBusSync hL1).1 hC0
        have hR0 : rspV = 0#1 := by rw [hRspDef, c.hIbusIn]; exact hIbusP.2.2.1 hBaF
        have hLb0 : lastBeat = 0#1 := by rw [hLbDef, hR0]; simp
        have hC1' : icLdrCmdSent ldr' = 1#1 := by rw [c.hLdrCmd', hLb0, hL1]; simp [bv1_or_one]
        have hA' : icLdrLineAddr ldr' = icLdrLineAddr ldr := by rw [c.hLdrAddr', hF0]; rfl
        have hW0' : icLdrWordIndex ldr' = 0#2 := by rw [c.hLdrIdx', hR0]; simpa using hW0
        have hEnvS : env'.burstActive = true ∧
            env'.burstAddr = BitVec.cast (by decide : 27 + 5 = 32) (icLdrLineAddr ldr ++ 0#5) ∧
            env'.beatIdx = ⟨0, by decide⟩ := by
          rw [hEnvStep]; dsimp only [Bao1xBusEnvState.step, busCmdOfCoreOut]
          rw [c.hIcCmdV, c.hIcCmdA, hBaF, hL1, hC0]; simp; rfl
        exact ⟨fun h => absurd (hC1'.symm.trans h) (by decide),
          fun _ => ⟨hEnvS.1, by rw [hA']; exact hEnvS.2.1, by rw [hEnvS.2.2, hW0']; rfl⟩⟩
      · have hSync := (hInv.loaderBusSync hL1).2 hC1
        have hR1 : rspV = 1#1 := by rw [hRspDef, c.hIbusIn]; exact (hIbusP.2.2.2 hSync.1).1
        have hLb0 : lastBeat = 0#1 := by
          rcases bv1_cases lastBeat with h0 | h1; exact h0
          rw [c.hLdrV', hF0, h1] at hL1'; simp at hL1'
        have hNe3 : icLdrWordIndex ldr ≠ 3#2 := fun h3 => by
          have : lastBeat = 1#1 := by rw [hLbDef, hR1, h3]; decide
          exact absurd (hLb0.symm.trans this) (by decide)
        have hLt3 : env.beatIdx.val < 3 := by
          rw [hSync.2.2]; have := (icLdrWordIndex ldr).isLt
          have h3 : (3#2 : BitVec 2).toNat = 3 := by decide
          have hNeN : (icLdrWordIndex ldr).toNat ≠ 3 :=
            fun h => hNe3 (BitVec.eq_of_toNat_eq (by rw [h3]; exact h))
          dsimp only [ldr] at hNeN this ⊢; omega
        have hC1' : icLdrCmdSent ldr' = 1#1 := by rw [c.hLdrCmd', hLb0, hC1]; simp [bv1_one_or]
        have hA' : icLdrLineAddr ldr' = icLdrLineAddr ldr := by rw [c.hLdrAddr', hF0]; rfl
        have hIdx' : (icLdrWordIndex ldr').toNat = (icLdrWordIndex ldr).toNat + 1 := by
          rw [c.hLdrIdx', hR1]; simp only [show (1#1 != 0#1) = true by decide, ↓reduceIte,
            BitVec.toNat_add, BitVec.toNat_ofNat]; rw [← hSync.2.2]; omega
        have hEnvS : env'.burstActive = true ∧ env'.burstAddr = env.burstAddr ∧
            env'.beatIdx.val = env.beatIdx.val + 1 := by
          rw [hEnvStep]; dsimp only [Bao1xBusEnvState.step]; simp [hSync.1, hLt3]
        exact ⟨fun h => absurd (hC1'.symm.trans h) (by decide), fun _ =>
          ⟨hEnvS.1, by rw [hA', hEnvS.2.1]; exact hSync.2.1, by rw [hEnvS.2.2, hSync.2.2, hIdx']⟩⟩
  · intro hL1'
    rcases bv1_cases (icLdrValid ldr) with hL0 | hL1
    · have hF1 : fillV = 1#1 := by
        rw [c.hLdrV', hL0] at hL1'; simpa [bv1_and_zero, bv1_or_zero] using hL1'
      obtain ⟨_, _, _, hS1Out0, hFl1⟩ := c.hFillProps hF1
      rw [c.hFtS1', c.hFtS2', hS1Out0, hFl1]; simp
    · obtain ⟨hS10, hS20⟩ := hInv.loaderDrainsFetch hL1
      rw [c.hFtS1', c.hFtS2', hS10, hS20, c.hPrefHaltLdr hL1]
      rcases bv1_cases v.s1OutRdy with h | h <;> simp [h]
  · intro set
    refine tagUnique_preserved_by_tagRamStep
      (fun w => qvec4Get (evalQFns ICache.icacheNextFn v.icIn).2.2 w)
      s.2.icacheTags s'.2.icacheTags
      (fun w => by rw [← v.hICache.2.2.2.2.2]; exact hStep.1.2.2.1 w) set (hInv.tagUnique set) ?_
    intro w1 w2 tag hNe hEn1 hAdr1 _ hTag1
    have hTc1 := c.hTagsCmd w1; have hTc2 := c.hTagsCmd w2
    obtain ⟨hLb1, hWay1⟩ := hTc1.1.mp hEn1
    have hL1 := (c.hRspVProps ((bv1_and_eq_one_iff _ _).mp (hLbDef ▸ hLb1)).1).2.1
    have hSetEq : (icLdrLineAddr ldr).extractLsb' 0 7 = set := by rw [← hAdr1, hTc1.2.1]
    have hTagEq : (icLdrLineAddr ldr).extractLsb' 7 20 = tag := by rw [← hTag1, hTc1.2.2.2.2.1]
    refine ⟨?_, fun _ hOld => by
      rw [← hSetEq, ← hTagEq] at hOld; exact hInv.loaderLineAbsent hL1 w2 hOld⟩
    rintro ⟨hEn2, _, _, _⟩
    have hEq2 := hWay1.symm.trans (hTc2.1.mp hEn2).2
    have hNat : w1.val = w2.val := by
      have := congrArg BitVec.toNat hEq2; simp only [BitVec.toNat_ofNat] at this
      have := w1.isLt; have := w2.isLt; omega
    exact hNe (Fin.ext hNat)
  · intro hL1' w
    have hLb0 : lastBeat = 0#1 := by
      rcases bv1_cases (icLdrValid ldr) with hL0 | hL1
      · exact c.hLast0OfLdr0 hL0
      · rcases bv1_cases lastBeat with h0 | h1; exact h0
        rw [c.hLdrV', c.hF0OfLdr1 hL1, h1] at hL1'; simp at hL1'
    have hNoTagWr : (s'.2.icacheTags w).mem = (s.2.icacheTags w).mem := by
      funext a; have hTS := hStep.1.2.2.1 w; rw [v.hICache.2.2.2.2.2] at hTS
      rw [syncRam_unmasked_mem_eq hTS a]
      have hEn0 :
          ramWrEn (ramCmdWr (qvec4Get (evalQFns ICache.icacheNextFn v.icIn).2.2 w)) ≠ 1#1 :=
        fun h1 => absurd (hLb0.symm.trans ((c.hTagsCmd w).1.mp h1).1) (by decide)
      simp [hEn0]
    rw [hNoTagWr]
    rcases bv1_cases (icLdrValid ldr) with hL0 | hL1
    · have hF1 : fillV = 1#1 := by
        rw [c.hLdrV', hL0] at hL1'; simpa [bv1_and_zero, bv1_or_zero] using hL1'
      obtain ⟨hS2, hMiss, _, _, _⟩ := c.hFillProps hF1
      rw [c.hLdrAddr', hF1]; simp only [show (1#1 != 0#1) = true by decide, ↓reduceIte]
      rw [(bv_fillLineAddr_split _ _).1, (bv_fillLineAddr_split _ _).2]
      exact hInv.decMissAbsent hS2 hMiss w
    · rw [c.hLdrAddr', c.hF0OfLdr1 hL1]
      simp only [show (0#1 != 0#1) = false by decide, Bool.false_eq_true, ↓reduceIte]
      exact hInv.loaderLineAbsent hL1 w

private theorem icacheStep_banks {img : ByteArray} {baseAddr : BitVec 32}
    {s s' : CoreBridge.CoreWithRams} {env env' : Bao1xBusEnvState}
    {inp : Core.CpuAclkIn.interp}
    (hBare : CoreBareMModeInv s) (hInv : ICacheBusInv img baseAddr s env)
    (hImg : PhysMemHasBytes env.codeMem baseAddr img)
    (hStep : CoreBusStep s env inp s' env')
    (v : ICacheStepView s.1 (feedRamsToCpuAclk s.2 (feedCoreBusEnv env inp)))
    {rspV lastBeat fillV : BitVec 1}
    (hLbDef : lastBeat = rspV &&& BitVec.ofBool (icLdrWordIndex (icLoader (cpuICache s.1)) == 3#2))
    (c : ICacheStepCtx s s' env inp (feedRamsToCpuAclk s.2 (feedCoreBusEnv env inp)) v
      rspV lastBeat fillV) :
    (let ldr' := icLoader (cpuICache s'.1)
     ∀ (w : Fin 4) (set : BitVec 7) (beat : BitVec 2),
       let tagW := (s'.2.icacheTags w).mem set
       let addr64 : BitVec 32 :=
         BitVec.cast (by decide : 20 + 7 + 2 + 3 = 32) (((tagWordAddr tagW ++ set) ++ beat) ++ 0#3)
       let bank64 := (s'.2.icacheBanks w).mem (set ++ beat)
       tagWordValid tagW = 1#1 →
       ¬(icLdrValid ldr' = 1#1 ∧ icLdrWayAlloc ldr' = BitVec.ofNat 2 w.val ∧
         (icLdrLineAddr ldr').extractLsb' 0 7 = set) →
       ∀ (j : Fin 8) (i : Nat) (hi : i < img.size),
         addr64 + BitVec.ofNat 32 j.val = baseAddr + BitVec.ofNat 32 i →
         tagWordError tagW = 0#1 ∧ bank64.extractLsb' (8 * j.val) 8 = img[i].toBitVec) ∧
    (let ldr' := icLoader (cpuICache s'.1)
     icLdrValid ldr' = 1#1 → icLdrHadError ldr' = 0#1 ∧
     ∀ (b : Fin 4), b.val < (icLdrWordIndex ldr').toNat →
       let w : Fin 4 := ⟨(icLdrWayAlloc ldr').toNat, (icLdrWayAlloc ldr').isLt⟩
       let addr64 : BitVec 32 := BitVec.cast (by decide : 27 + 2 + 3 = 32)
         ((icLdrLineAddr ldr' ++ BitVec.ofNat 2 b.val) ++ 0#3)
       let bank64 :=
         (s'.2.icacheBanks w).mem ((icLdrLineAddr ldr').extractLsb' 0 7 ++ BitVec.ofNat 2 b.val)
       ∀ (j : Fin 8) (i : Nat) (hi : i < img.size),
         addr64 + BitVec.ofNat 32 j.val = baseAddr + BitVec.ofNat 32 i →
         bank64.extractLsb' (8 * j.val) 8 = img[i].toBitVec) := by
  let ldr := icLoader (cpuICache s.1); let ldr' := icLoader (cpuICache s'.1)
  refine ⟨?_, ?_⟩
  · intro _ w set beat tagW addr64 bank64 hTv' hNotRef' j i hi hAddrEq
    have hTagS := hStep.1.2.2.1 w; rw [v.hICache.2.2.2.2.2] at hTagS
    have hBankS := hStep.1.2.1 w; rw [v.hICache.2.2.2.2.1] at hBankS
    have hTc := c.hTagsCmd w; have hBc := c.hBanksCmd w
    have hTagMem := syncRam_unmasked_mem_eq hTagS set
    have hBankMem := syncRam_unmasked_mem_eq hBankS (set ++ beat)
    let tCmd := qvec4Get (evalQFns ICache.icacheNextFn v.icIn).2.2 w
    let bCmd := qvec4Get (evalQFns ICache.icacheNextFn v.icIn).2.1 w
    change (s'.2.icacheTags w).mem set =
      if ramWrEn (ramCmdWr tCmd) = 1#1 ∧ set = ramWrAddr (ramCmdWr tCmd)
      then ramWrData (ramCmdWr tCmd) else (s.2.icacheTags w).mem set at hTagMem
    change (s'.2.icacheBanks w).mem (set ++ beat) =
      if ramWrEn (ramCmdWr bCmd) = 1#1 ∧ (set ++ beat) = ramWrAddr (ramCmdWr bCmd)
      then ramWrData (ramCmdWr bCmd) else (s.2.icacheBanks w).mem (set ++ beat) at hBankMem
    by_cases hTagWr : ramWrEn (ramCmdWr tCmd) = 1#1 ∧ set = ramWrAddr (ramCmdWr tCmd)
    · obtain ⟨hLb1, hWayEq⟩ := hTc.1.mp hTagWr.1
      obtain ⟨hR1, hW3⟩ := (bv1_and_eq_one_iff _ _).mp (hLbDef ▸ hLb1)
      have hW3' : icLdrWordIndex ldr = 3#2 :=
        beq_iff_eq.mp (by revert hW3; cases (icLdrWordIndex ldr == 3#2) <;> decide)
      obtain ⟨_, hL1, _, hBAddr, hBIdx, hRD⟩ := c.hRspVProps hR1
      have hSetEq : set = (icLdrLineAddr ldr).extractLsb' 0 7 := by rw [hTagWr.2, hTc.2.1]
      have hTagWrEq : tagW = ramWrData (ramCmdWr tCmd) := by
        dsimp only [tagW]; rw [hTagMem]; simp only [hTagWr, and_self, ↓reduceIte]
      have hAddr64Eq : addr64 = BitVec.cast (by decide : 27 + 2 + 3 = 32)
          ((icLdrLineAddr ldr ++ beat) ++ 0#3) := by
        dsimp only [addr64]; rw [hTagWrEq, hTc.2.2.2.2.1, hSetEq]; exact bv_lineAddr_split _ _
      refine ⟨by rw [hTagWrEq, hTc.2.2.2.1]; exact (hInv.coherent.activeLoaderCoherent hL1).1, ?_⟩
      by_cases hB3 : beat = 3#2
      · have hBkWr : ramWrEn (ramCmdWr bCmd) = 1#1 ∧ (set ++ beat) = ramWrAddr (ramCmdWr bCmd) :=
          ⟨hBc.1.mpr ⟨hR1, hWayEq⟩, by rw [hBc.2.1, hSetEq, hB3, hW3']⟩
        dsimp only [bank64]; rw [hBankMem]; simp only [hBkWr, and_self, ↓reduceIte]
        rw [hBc.2.2.1, hRD, bv_readWord64_byte_eq]
        have hBeatAdr : env.ibusBeatAddr = addr64 := by
          dsimp only [Bao1xBusEnvState.ibusBeatAddr]; rw [hBAddr, hBIdx, hW3', hAddr64Eq, hB3]
          exact bv_lineAddr_add_beat (icLdrLineAddr ldr) ⟨3, by decide⟩
        rw [hBeatAdr, hAddrEq, hImg i hi]
      · have hBkNoWr : ¬(ramWrEn (ramCmdWr bCmd) = 1#1 ∧
            (set ++ beat) = ramWrAddr (ramCmdWr bCmd)) := by
          intro h; rw [hBc.2.1, hSetEq, hW3'] at h
          exact hB3 (BitVec.eq_of_getLsbD_eq fun k hk => by
            have := congrArg (fun x : BitVec 9 => x.getLsbD k) h.2
            simp only [BitVec.getLsbD_append, hk, ↓reduceIte] at this; exact this)
        dsimp only [bank64]; rw [hBankMem]; simp only [hBkNoWr, ↓reduceIte]
        have hBLt : beat.toNat < (icLdrWordIndex ldr).toNat := by
          have h3 : (3#2 : BitVec 2).toNat = 3 := by decide
          rw [hW3', h3]; have := beat.isLt
          have : beat.toNat ≠ 3 := fun h => hB3 (BitVec.eq_of_toNat_eq (by rw [h3]; exact h))
          omega
        have hAct := (hInv.coherent.activeLoaderCoherent hL1).2 ⟨beat.toNat, beat.isLt⟩ hBLt
        rw [show (⟨(icLdrWayAlloc ldr).toNat, (icLdrWayAlloc ldr).isLt⟩ : Fin 4) = w from
              Fin.ext (by rw [hWayEq]; simp),
            show BitVec.ofNat 2 beat.toNat = beat from BitVec.eq_of_toNat_eq (by simp)] at hAct
        rw [hSetEq]; exact hAct j i hi (by rw [← hAddr64Eq]; exact hAddrEq)
    · have hTagEq : tagW = (s.2.icacheTags w).mem set := by
        dsimp only [tagW]; rw [hTagMem]; simp [hTagWr]
      rw [hTagEq] at hTv'
      have hNotRefOld : ¬(icLdrValid ldr = 1#1 ∧ icLdrWayAlloc ldr = BitVec.ofNat 2 w.val ∧
          (icLdrLineAddr ldr).extractLsb' 0 7 = set) := by
        rintro ⟨hL1, hWayEq, hSetEq⟩
        rcases bv1_cases lastBeat with hLb0 | hLb1
        · have hF0 := c.hF0OfLdr1 hL1
          exact hNotRef' ⟨by rw [c.hLdrV', hF0, hLb0, hL1]; decide,
            by rw [c.hLdrWay', hL1]; simpa using hWayEq,
            by rw [c.hLdrAddr', hF0]; simpa using hSetEq⟩
        · exact hTagWr ⟨hTc.1.mpr ⟨hLb1, hWayEq⟩, by rw [hTc.2.1]; exact hSetEq.symm⟩
      have hBkNoWr : ¬(ramWrEn (ramCmdWr bCmd) = 1#1 ∧
          (set ++ beat) = ramWrAddr (ramCmdWr bCmd)) := by
        intro h; obtain ⟨hR1, hWayEq⟩ := hBc.1.mp h.1; rw [hBc.2.1] at h
        refine hNotRefOld ⟨(c.hRspVProps hR1).2.1, hWayEq, BitVec.eq_of_getLsbD_eq fun k hk => ?_⟩
        have := congrArg (fun x : BitVec 9 => x.getLsbD (k + 2)) h.2
        simp only [BitVec.getLsbD_append, show ¬(k + 2 < 2) by omega, ↓reduceIte,
          Nat.add_sub_cancel] at this; exact this.symm
      have hBkEq : bank64 = (s.2.icacheBanks w).mem (set ++ beat) := by
        dsimp only [bank64]; rw [hBankMem]; simp [hBkNoWr]
      rw [hTagEq, hBkEq]
      exact hInv.coherent.validBanksCoherent w set beat hTv' hNotRefOld j i hi
        (by rw [← hTagEq]; exact hAddrEq)
  · intro _ hL1'
    rcases bv1_cases (icLdrValid ldr) with hL0 | hL1
    · have hW0' : icLdrWordIndex ldr' = 0#2 := by
        rw [c.hLdrIdx', c.hRspV0OfLdr0 hL0]; simpa using (hBare.coreInv.2.2.2.2.2.2.2.1.2.1 hL0).1
      exact ⟨by rw [c.hLdrErr', (hBare.coreInv.2.2.2.2.2.2.2.1.2.1 hL0).2]; simp,
        fun b hb => by rw [hW0'] at hb; simp at hb⟩
    · have hF0 := c.hF0OfLdr1 hL1
      have hA' : icLdrLineAddr ldr' = icLdrLineAddr ldr := by rw [c.hLdrAddr', hF0]; rfl
      have hWay' : icLdrWayAlloc ldr' = icLdrWayAlloc ldr := by rw [c.hLdrWay', hL1]; rfl
      refine ⟨by rw [c.hLdrErr', (hInv.coherent.activeLoaderCoherent hL1).1]; simp,
        fun b hb j i hi hAddrEq => ?_⟩
      rw [hA'] at hAddrEq; rw [hA', hWay']
      let w : Fin 4 := ⟨(icLdrWayAlloc ldr).toNat, (icLdrWayAlloc ldr).isLt⟩
      have hBankS := hStep.1.2.1 w; rw [v.hICache.2.2.2.2.1] at hBankS
      have hBc := c.hBanksCmd w; rw [syncRam_unmasked_mem_eq hBankS]
      rcases bv1_cases rspV with hR0 | hR1
      · have hIdxEq : icLdrWordIndex ldr' = icLdrWordIndex ldr := by rw [c.hLdrIdx', hR0]; rfl
        have hNoWr : ¬(ramWrEn (ramCmdWr
              (qvec4Get (evalQFns ICache.icacheNextFn v.icIn).2.1 w)) = 1#1 ∧
            ((icLdrLineAddr ldr).extractLsb' 0 7 ++ BitVec.ofNat 2 b.val) =
              ramWrAddr (ramCmdWr
                (qvec4Get (evalQFns ICache.icacheNextFn v.icIn).2.1 w))) :=
          fun h => absurd (hR0.symm.trans (hBc.1.mp h.1).1) (by decide)
        simp only [hNoWr, ↓reduceIte]
        exact (hInv.coherent.activeLoaderCoherent hL1).2 b (hIdxEq ▸ hb) j i hi hAddrEq
      · obtain ⟨_, _, _, hBAddr, hBIdx, hRD⟩ := c.hRspVProps hR1
        have hLb0 : lastBeat = 0#1 := by
          rcases bv1_cases lastBeat with h0 | h1; exact h0
          rw [c.hLdrV', hF0, h1] at hL1'; simp at hL1'
        have hNe3 : icLdrWordIndex ldr ≠ 3#2 := fun h3 => by
          have : lastBeat = 1#1 := by rw [hLbDef, hR1, h3]; decide
          exact absurd (hLb0.symm.trans this) (by decide)
        have hIdx' : (icLdrWordIndex ldr').toNat = (icLdrWordIndex ldr).toNat + 1 := by
          rw [c.hLdrIdx', hR1]; simp only [show (1#1 != 0#1) = true by decide, ↓reduceIte,
            BitVec.toNat_add, BitVec.toNat_ofNat]
          have := (icLdrWordIndex ldr).isLt; have h3 : (3#2 : BitVec 2).toNat = 3 := by decide
          have hNeN : (icLdrWordIndex ldr).toNat ≠ 3 :=
            fun h => hNe3 (BitVec.eq_of_toNat_eq (by rw [h3]; exact h))
          dsimp only [ldr] at hNeN this ⊢; omega
        by_cases hBEq : b.val = (icLdrWordIndex ldr).toNat
        · have hBVec : BitVec.ofNat 2 b.val = icLdrWordIndex ldr :=
            BitVec.eq_of_toNat_eq (by simp [hBEq])
          have hWr : ramWrEn (ramCmdWr
                (qvec4Get (evalQFns ICache.icacheNextFn v.icIn).2.1 w)) = 1#1 ∧
              ((icLdrLineAddr ldr).extractLsb' 0 7 ++ BitVec.ofNat 2 b.val) =
                ramWrAddr (ramCmdWr
                  (qvec4Get (evalQFns ICache.icacheNextFn v.icIn).2.1 w)) :=
            ⟨hBc.1.mpr ⟨hR1, BitVec.eq_of_toNat_eq (by simp [w]; rfl)⟩, by rw [hBc.2.1, hBVec]⟩
          simp only [hWr, and_self, ↓reduceIte]; rw [hBc.2.2.1, hRD, bv_readWord64_byte_eq]
          have hBeatAdr : env.ibusBeatAddr = BitVec.cast (by decide : 27 + 2 + 3 = 32)
              ((icLdrLineAddr ldr ++ BitVec.ofNat 2 b.val) ++ 0#3) := by
            dsimp only [Bao1xBusEnvState.ibusBeatAddr]; rw [hBAddr, hBIdx, ← hBEq]
            exact bv_lineAddr_add_beat (icLdrLineAddr ldr) b
          rw [hBeatAdr, hAddrEq, hImg i hi]
        · have hBLt : b.val < (icLdrWordIndex ldr).toNat := by
            change b.val < (icLdrWordIndex ldr').toNat at hb; omega
          have hNoWr : ¬(ramWrEn (ramCmdWr
                (qvec4Get (evalQFns ICache.icacheNextFn v.icIn).2.1 w)) = 1#1 ∧
              ((icLdrLineAddr ldr).extractLsb' 0 7 ++ BitVec.ofNat 2 b.val) =
                ramWrAddr (ramCmdWr
                  (qvec4Get (evalQFns ICache.icacheNextFn v.icIn).2.1 w))) := by
            intro h; rw [hBc.2.1] at h
            have hEqB : BitVec.ofNat 2 b.val = icLdrWordIndex ldr :=
              BitVec.eq_of_getLsbD_eq fun k hk => by
                have := congrArg (fun x : BitVec 9 => x.getLsbD k) h.2
                simp only [BitVec.getLsbD_append, hk, ↓reduceIte] at this; exact this
            have := congrArg BitVec.toNat hEqB
            simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt b.isLt] at this; exact hBEq this
          simp only [hNoWr, ↓reduceIte]
          exact (hInv.coherent.activeLoaderCoherent hL1).2 b hBLt j i hi hAddrEq

private theorem icacheStep_decode_s1 {img : ByteArray} {baseAddr : BitVec 32}
    {s s' : CoreBridge.CoreWithRams} {env env' : Bao1xBusEnvState}
    {inp : Core.CpuAclkIn.interp}
    (hBare : CoreBareMModeInv s) (hInv : ICacheBusInv img baseAddr s env)
    (hStep : CoreBusStep s env inp s' env')
    (hDbgIdle : DebugMooreQuiescent qget(inp.dbgMoore))
    (hS1TagNoErr : (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).s1InValid = 1#1 →
      ∀ w : Fin 4,
        let set := (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).pcReg.extractLsb' 5 7
        tagWordValid ((s.2.icacheTags w).mem set) = 1#1 →
        tagWordAddr ((s.2.icacheTags w).mem set) =
          (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).pcReg.extractLsb' 12 20 →
        tagWordError ((s.2.icacheTags w).mem set) = 0#1)
    (v : ICacheStepView s.1 (feedRamsToCpuAclk s.2 (feedCoreBusEnv env inp)))
    {rspV lastBeat fillV : BitVec 1}
    (c : ICacheStepCtx s s' env inp (feedRamsToCpuAclk s.2 (feedCoreBusEnv env inp)) v
      rspV lastBeat fillV) :
    ((let _dec' := icDecode (cpuICache s'.1)
      (Fetch.FetchStateRec.ofQ (cpuFetch s'.1)).s2Valid = 1#1 → qget(_dec'.hitValid) = 1#1 →
      qget(_dec'.hitError) = 0#1 ∧
      let decAddr : BitVec 32 :=
        BitVec.cast (by decide : 20 + 12 = 32) (qget(_dec'.mmu.tlb.ppn) ++ qget(_dec'.mmu.pageOff))
      ∀ (j : Fin 4) (i : Nat) (hi : i < img.size),
        wordAlign32 decAddr + BitVec.ofNat 32 j.val = baseAddr + BitVec.ofNat 32 i →
        qget(_dec'.fetchData).extractLsb' (8 * j.val) 8 = img[i].toBitVec) ∧
     (let _dec' := icDecode (cpuICache s'.1)
      (Fetch.FetchStateRec.ofQ (cpuFetch s'.1)).s2Valid = 1#1 → qget(_dec'.hitValid) = 0#1 →
      ∀ w : Fin 4,
        ¬(tagWordValid ((s'.2.icacheTags w).mem (qget(_dec'.mmu.pageOff).extractLsb' 5 7)) = 1#1 ∧
          tagWordAddr ((s'.2.icacheTags w).mem (qget(_dec'.mmu.pageOff).extractLsb' 5 7)) =
            qget(_dec'.mmu.tlb.ppn)))) ∧
    ((Fetch.FetchStateRec.ofQ (cpuFetch s'.1)).s1InValid = 1#1 → ¬icS1PendingFlush s' →
     ∀ w : Fin 4,
       (s'.2.icacheTags w).rdReg =
         (s'.2.icacheTags w).mem ((Fetch.FetchStateRec.ofQ (cpuFetch s'.1)).pcReg.extractLsb' 5 7) ∧
       (s'.2.icacheBanks w).rdReg =
         (s'.2.icacheBanks w).mem
           ((Fetch.FetchStateRec.ofQ (cpuFetch s'.1)).pcReg.extractLsb' 3 9)) := by
  let ldr := icLoader (cpuICache s.1); let dec := icDecode (cpuICache s.1)
  let dec' := icDecode (cpuICache s'.1); let hit := v.icRes.2.2.2.2.2.2.2.2.2.2.2.1
  let ft := Fetch.FetchStateRec.ofQ (cpuFetch s.1)
  let ft' := Fetch.FetchStateRec.ofQ (cpuFetch s'.1)
  have hS2Bit1 : (cpuFetch s.1).2.2.2.2.2.1.extractLsb' 1 1 = 0#1 :=
    (bv32_extract01_of_extract02 _ hBare.s2PcAligned).2
  have hStitchSpec : v.stitch.2.2.2.2.2.1 = v.ibusCls.2.2.2.1 ∧
      (v.ibusCls.2.2.2.1 = 1#1 → v.stitch.2.2.2.2.2.2.2.1 =
        if (qget(dec.fetchData).extractLsb' 0 2 != 3#2) = true
        then Decode.rvcDecomp.eval (qget(dec.fetchData).extractLsb' 0 16)
        else qget(dec.fetchData)) := by
    have hSw := rvcStitcher_quiescent_spec (cpuDecomp s.1) v.ibusCls.2.2.2.1 qget(dec.fetchData)
      inp.2.2.2.2.2.2.1.2.2.1.2.2.1 hBare.decompBufZero hBare.decompThrow2Zero
    have hEq : v.stitch = (Fetch.rvcStitcher (var := QType.interp) (fn := QType.interpFn)
        (Decode.rvcDecomp.body QType.interp QType.interpFn).interp (.var (cpuDecomp s.1))
        (.var 0#1) (.var v.ibusCls.2.2.2.1) (.var qget(dec.fetchData))
        (.var 0#3) (.var inp.2.2.2.2.2.2.1.2.2.1.2.2.1) (.var 0#1)).interp := by
      rw [v.hLookup.2.2.1, hS2Bit1, c.hDecDataEq, c.hDbgIn,
        show inp.2.2.2.2.2.2.1.2.2.1.1 = 0#3 from hDbgIdle.2.1,
        show inp.2.2.2.2.2.2.1.2.2.1.2.1 = 0#1 from hDbgIdle.2.2]
    rw [hEq]; exact hSw
  have hFltEq : ft.s2Valid = 1#1 →
      v.icRes.2.2.2.2.1 = (Mmu.itlbFault (var := QType.interp) (fn := QType.interpFn)
        (.var 0#1) (.var 1#1) (.var 0#1) (.var 0#1) (.var qget(dec.hitError))).interp.2.1 ∧
      v.icRes.2.2.2.2.2.2.1 = (Mmu.itlbFault (var := QType.interp) (fn := QType.interpFn)
        (.var 0#1) (.var 1#1) (.var 0#1) (.var 0#1) (.var qget(dec.hitError))).interp.2.2.1 := by
    intro hS2; have hTlb := hBare.icDecTlbBypass hS2
    constructor
    · rw [v.hLookup.1]
      change (Mmu.itlbFault (var := QType.interp) (fn := QType.interpFn)
        (.var qget((cpuICache s.1) .decode.mmu.tlb.isPaging))
        (.var qget((cpuICache s.1) .decode.mmu.tlb.allowExec))
        (.var qget((cpuICache s.1) .decode.mmu.tlb.exception))
        (.var qget((cpuICache s.1) .decode.mmu.tlb.refilling))
        (.var qget((cpuICache s.1) .decode.hitError))).interp.2.1 = _
      rw [hTlb.1, hTlb.2.1, hTlb.2.2.1, hTlb.2.2.2]; rfl
    · rw [v.hLookup.1]
      change (Mmu.itlbFault (var := QType.interp) (fn := QType.interpFn)
        (.var qget((cpuICache s.1) .decode.mmu.tlb.isPaging))
        (.var qget((cpuICache s.1) .decode.mmu.tlb.allowExec))
        (.var qget((cpuICache s.1) .decode.mmu.tlb.exception))
        (.var qget((cpuICache s.1) .decode.mmu.tlb.refilling))
        (.var qget((cpuICache s.1) .decode.hitError))).interp.2.2.1 = _
      rw [hTlb.1, hTlb.2.1, hTlb.2.2.1, hTlb.2.2.2]; rfl
  have hDecompInIff : v.ibusCls.2.2.2.1 = 1#1 ↔
      ft.s2Valid = 1#1 ∧ qget(dec.hitValid) = 1#1 ∧ qget(dec.hitError) = 0#1 := by
    constructor
    · intro h1; rw [v.hLookup.2.1] at h1
      obtain ⟨hS2, hNotH⟩ := (bv1_and_eq_one_iff _ _).mp h1
      have hH0 : (v.icRes.2.2.2.2.2.1 ||| (v.icRes.2.2.2.2.2.2.1 |||
          (v.icRes.2.2.2.1 ||| v.icRes.2.2.2.2.1))) = 0#1 := by
        change BitVec.ofBool (((cpuFetch s.1).2.2.2.2.1 &&& (v.icRes.2.2.2.2.2.1 |||
          (v.icRes.2.2.2.2.2.2.1 ||| (v.icRes.2.2.2.1 |||
            v.icRes.2.2.2.2.1)))) == 0#1) = 1#1 at hNotH
        rw [bv1_not_eq_one_iff] at hNotH
        simpa [show (cpuFetch s.1).2.2.2.2.1 = 1#1 from hS2, bv1_one_and] using hNotH
      have hM0 : v.icRes.2.2.2.1 = 0#1 :=
        ((bv1_or_eq_zero_iff _ _).mp ((bv1_or_eq_zero_iff _ _).mp
          ((bv1_or_eq_zero_iff _ _).mp hH0).2).2).1
      have hE0 : v.icRes.2.2.2.2.1 = 0#1 :=
        ((bv1_or_eq_zero_iff _ _).mp ((bv1_or_eq_zero_iff _ _).mp
          ((bv1_or_eq_zero_iff _ _).mp hH0).2).2).2
      refine ⟨hS2, by rw [c.hDecMissEq, bv1_not_eq_zero_iff] at hM0; exact hM0, ?_⟩
      rcases bv1_cases qget(dec.hitError) with h0 | h1; exact h0
      have hE1 : v.icRes.2.2.2.2.1 = 1#1 := by
        rw [(hFltEq hS2).1, h1]; decide
      exact absurd (hE1.symm.trans hE0) (by decide)
    · rintro ⟨hS2, hHv1, hHe0⟩
      have hTlb := hBare.icDecTlbBypass hS2; have hFlt := itlbFault_bypass_zero 0#1
      rw [v.hLookup.2.1]
      have hM0 : v.icRes.2.2.2.1 = 0#1 := by rw [c.hDecMissEq, hHv1]; decide
      have hRef0 : v.icRes.2.2.2.2.2.1 = 0#1 := by rw [v.hLookup.1]; exact hTlb.2.2.2
      have hEx0 : v.icRes.2.2.2.2.2.2.1 = 0#1 := by rw [(hFltEq hS2).2, hHe0]; exact hFlt.1
      have hErr0 : v.icRes.2.2.2.2.1 = 0#1 := by rw [(hFltEq hS2).1, hHe0]; exact hFlt.2 rfl
      change ((cpuFetch s.1).2.2.2.2.1 &&& BitVec.ofBool (((cpuFetch s.1).2.2.2.2.1 &&&
        (v.icRes.2.2.2.2.2.1 ||| (v.icRes.2.2.2.2.2.2.1 |||
          (v.icRes.2.2.2.1 ||| v.icRes.2.2.2.2.1)))) == 0#1)) = 1#1
      rw [show (cpuFetch s.1).2.2.2.2.1 = 1#1 from hS2, hRef0, hEx0, hM0, hErr0]; decide
  have hPredIff : v.jumpIn.2.2.2.2.1.1 = 1#1 ↔ icS1PendingFlush s := by
    rw [v.hArbJmp.2.2.2.2.2.2.1, bv1_and_eq_one_iff, hStitchSpec.1, v.hLookup.2.2.2]
    exact ⟨fun ⟨hD1, hP1⟩ => let ⟨hS2, hHv1, hHe0⟩ := hDecompInIff.mp hD1
             ⟨hS2, hHv1, hHe0, hStitchSpec.2 hD1 ▸ hP1⟩,
           fun ⟨hS2, hHv1, hHe0, hP1⟩ => let hD1 := hDecompInIff.mpr ⟨hS2, hHv1, hHe0⟩
             ⟨hD1, by rw [hStitchSpec.2 hD1]; exact hP1⟩⟩
  dsimp only
  refine ⟨?_, ?_⟩
  · have hLdr0OfS2' : ft'.s2Valid = 1#1 → icLdrValid ldr = 0#1 := fun hS2' => by
      rcases bv1_cases (icLdrValid ldr) with h0 | h1; exact h0
      obtain ⟨hS10, hS20⟩ := hInv.loaderDrainsFetch h1
      rw [c.hFtS2', hS10, hS20] at hS2'; rcases bv1_cases v.s1OutRdy with h | h <;> simp [h] at hS2'
    have hTagsEqOfLdr0 : icLdrValid ldr = 0#1 → ∀ w : Fin 4,
        (s'.2.icacheTags w).mem = (s.2.icacheTags w).mem := fun hL0 w => by
      funext a; have hTS := hStep.1.2.2.1 w; rw [v.hICache.2.2.2.2.2] at hTS
      rw [syncRam_unmasked_mem_eq hTS a]
      have hEn0 :
          ramWrEn (ramCmdWr (qvec4Get (evalQFns ICache.icacheNextFn v.icIn).2.2 w)) ≠ 1#1 :=
        fun h1 => absurd ((c.hLast0OfLdr0 hL0).symm.trans ((c.hTagsCmd w).1.mp h1).1) (by decide)
      simp [hEn0]
    rcases bv1_cases v.s1OutRdy with hOut0 | hOut1
    · have hDecEq : icDecode (cpuICache s'.1) = icDecode (cpuICache s.1) := by
        rw [c.hDec', hOut0]; rfl
      have hS2OfS2' : ft'.s2Valid = 1#1 → ft.s2Valid = 1#1 := fun hS2' => by
        rw [c.hFtS2', hOut0] at hS2'
        simp only [show (0#1 != 0#1) = false by decide, Bool.false_eq_true, ↓reduceIte] at hS2'
        exact ((bv1_and_eq_one_iff _ _).mp hS2').2
      refine ⟨fun hS2' hHv' => ?_, fun hS2' hHv0' w => ?_⟩
      · rw [hDecEq] at hHv' ⊢; exact hInv.coherent.decodeLatchCoherent (hS2OfS2' hS2') hHv'
      · rw [hDecEq] at hHv0' ⊢; rw [hTagsEqOfLdr0 (hLdr0OfS2' hS2') w]
        exact hInv.decMissAbsent (hS2OfS2' hS2') hHv0' w
    · have hDecCap : icDecode (cpuICache s'.1) = (hit.2.2.1, v.icMmu, hit.1, hit.2.1, ()) := by
        dsimp only [hit]; rw [c.hDec', hOut1]; rfl
      have hS1AndNoFl : ft'.s2Valid = 1#1 → ft.s1InValid = 1#1 ∧ v.ibusFlush = 0#1 := fun hS2' => by
        rw [c.hFtS2', hOut1] at hS2'
        simp only [show (1#1 != 0#1) = true by decide, ↓reduceIte] at hS2'
        obtain ⟨h1, h2⟩ := (bv1_and_eq_one_iff _ _).mp hS2'
        exact ⟨h1, (bv1_not_eq_one_iff _).mp h2⟩
      have hNoPendOfS2' : ft'.s2Valid = 1#1 → ¬icS1PendingFlush s := fun hS2' hPend => by
        have hDfn1 := v.hArbJmp.2.2.2.2.2.2.2 (hPredIff.mpr hPend)
        have hDecSt0 : v.arbOut.1.2.2.2.1 = 0#1 := by
          rw [v.hFetch.2.2.2.2.2.2.2.2.2.1, v.hFetch.2.2.1] at hOut1
          exact (bv1_not_eq_one_iff _).mp ((bv1_and_eq_one_iff _ _).mp hOut1).1
        have hFl1 : v.ibusFlush = 1#1 := by
          rw [v.hFetch.2.2.2.2.2.2.2.2.2.2.2.1, hDfn1, hDecSt0]; simp [bv1_one_or, bv1_or_one]
        exact absurd ((hS1AndNoFl hS2').2.symm.trans hFl1) (by decide)
      have hHitSpec : ft'.s2Valid = 1#1 →
          (hit.1 = 0#1 → ∀ w : Fin 4,
            ¬(tagWordValid ((s.2.icacheTags w).mem (ft.pcReg.extractLsb' 5 7)) = 1#1 ∧
              tagWordAddr ((s.2.icacheTags w).mem (ft.pcReg.extractLsb' 5 7)) =
                ft.pcReg.extractLsb' 12 20)) ∧
          (hit.1 = 1#1 → ∃ w : Fin 4,
            tagWordValid ((s.2.icacheTags w).mem (ft.pcReg.extractLsb' 5 7)) = 1#1 ∧
            tagWordAddr ((s.2.icacheTags w).mem (ft.pcReg.extractLsb' 5 7)) =
              ft.pcReg.extractLsb' 12 20 ∧
            hit.2.1 = tagWordError ((s.2.icacheTags w).mem (ft.pcReg.extractLsb' 5 7)) ∧
            hit.2.2.1 = if (ft.pcReg.extractLsb' 2 1 != 0#1) = true
              then ((s.2.icacheBanks w).mem (ft.pcReg.extractLsb' 3 9)).extractLsb' 32 32
              else ((s.2.icacheBanks w).mem (ft.pcReg.extractLsb' 3 9)).extractLsb' 0 32) := by
        intro hS2'
        have hAlign := hInv.s1RdAligned (hS1AndNoFl hS2').1 (hNoPendOfS2' hS2')
        have hLk := icacheLookup_hit_spec (cpuICache s.1) 0#1 (cpuFetch s.1).2.2.1 v.icMmu
          (fun w => (s.2.icacheBanks w).rdReg) (fun w => (s.2.icacheTags w).rdReg)
          (fun w1 w2 hv1 ha1 hv2 ha2 => by
            rw [(hAlign w1).1] at hv1 ha1; rw [(hAlign w2).1] at hv2 ha2
            exact hInv.tagUnique _ _ w1 w2 hv1 ha1 hv2 ha2)
        rw [← c.hSramBanks, ← c.hSramTags, ← v.hLookup.1] at hLk
        exact ⟨fun h0 w => by rw [← (hAlign w).1, ← c.hItlbPpn]; exact hLk.1 h0 w,
          fun h1 => by
            obtain ⟨w, hv, ha, he, hw⟩ := hLk.2 h1
            rw [(hAlign w).1] at hv ha he; rw [(hAlign w).2] at hw
            change tagWordAddr _ = v.icMmu.1.1 at ha; rw [c.hItlbPpn] at ha
            exact ⟨w, hv, ha, he, hw⟩⟩
      refine ⟨fun hS2' hHv' => ?_, fun hS2' hHv0' w => ?_⟩
      · have hHit1 : hit.1 = 1#1 := by rw [hDecCap] at hHv'; exact hHv'
        obtain ⟨w, hv, ha, he, hw⟩ := (hHitSpec hS2').2 hHit1
        have hNotRef : ¬(icLdrValid ldr = 1#1 ∧ icLdrWayAlloc ldr = BitVec.ofNat 2 w.val ∧
            (icLdrLineAddr ldr).extractLsb' 0 7 = ft.pcReg.extractLsb' 5 7) :=
          fun h => absurd ((hLdr0OfS2' hS2').symm.trans h.1) (by decide)
        refine ⟨by rw [hDecCap]; change hit.2.1 = 0#1; rw [he]
                   exact hS1TagNoErr (hS1AndNoFl hS2').1 w hv ha, fun j i hi hAddrEq => ?_⟩
        rw [hDecCap] at hAddrEq ⊢; change hit.2.2.1.extractLsb' (8 * j.val) 8 = _
        change wordAlign32 (BitVec.cast (by decide : 20 + 12 = 32) (v.icMmu.1.1 ++ v.icMmu.2.1)) +
          BitVec.ofNat 32 j.val = baseAddr + BitVec.ofNat 32 i at hAddrEq
        rw [c.hItlbPpn, c.hItlbPageOff] at hAddrEq
        have hWA := bv_wordAlign32_from_bank64 (ft.pcReg.extractLsb' 12 20)
          (ft.pcReg.extractLsb' 0 12) j
        dsimp only at hWA
        rw [(bv_pcReg_extracts ft.pcReg).1, (bv_pcReg_extracts ft.pcReg).2.1,
          (bv_pcReg_extracts ft.pcReg).2.2.1] at hWA
        rw [hw, bv_bank64_word_byte]
        let j8 : Fin 8 := ⟨(if ft.pcReg.extractLsb' 2 1 = 1#1 then 4 else 0) + j.val,
          by have := j.isLt; split <;> omega⟩
        have hCoh := hInv.coherent.validBanksCoherent w (ft.pcReg.extractLsb' 5 7)
          (ft.pcReg.extractLsb' 3 2) hv hNotRef j8 i hi (by rw [ha]; exact hWA.symm.trans hAddrEq)
        rw [← (bv_pcReg_extracts ft.pcReg).2.2.2]; exact hCoh.2
      · have hHit0 : hit.1 = 0#1 := by rw [hDecCap] at hHv0'; exact hHv0'
        rw [hTagsEqOfLdr0 (hLdr0OfS2' hS2') w, hDecCap]
        change ¬(tagWordValid ((s.2.icacheTags w).mem (v.icMmu.2.1.extractLsb' 5 7)) = 1#1 ∧
          tagWordAddr ((s.2.icacheTags w).mem (v.icMmu.2.1.extractLsb' 5 7)) = v.icMmu.1.1)
        rw [c.hItlbPpn, c.hItlbPageOff, (bv_pcReg_extracts ft.pcReg).1]
        exact (hHitSpec hS2').1 hHit0 w
  intro hS1' hNotPend' w
  have hTagS := hStep.1.2.2.1 w; rw [v.hICache.2.2.2.2.2] at hTagS
  have hBankS := hStep.1.2.1 w; rw [v.hICache.2.2.2.2.1] at hBankS
  have hTc := c.hTagsCmd w; have hBc := c.hBanksCmd w
  have hNoWrOfL0 : icLdrValid ldr = 0#1 →
      ramWrEn (ramCmdWr (qvec4Get (evalQFns ICache.icacheNextFn v.icIn).2.2 w)) ≠ 1#1 ∧
      ramWrEn (ramCmdWr (qvec4Get (evalQFns ICache.icacheNextFn v.icIn).2.1 w)) ≠ 1#1 := fun hL0 =>
    ⟨fun h1 => absurd ((c.hLast0OfLdr0 hL0).symm.trans (hTc.1.mp h1).1) (by decide),
     fun h1 => absurd ((c.hRspV0OfLdr0 hL0).symm.trans (hBc.1.mp h1).1) (by decide)⟩
  rcases bv1_cases v.s1OutRdy with hOut0 | hOut1
  · rw [c.hFtS1', hOut0] at hS1'
    simp only [show (0#1 != 0#1) = false by decide, Bool.false_eq_true, ↓reduceIte] at hS1'
    obtain ⟨hFl0', hS1⟩ := (bv1_and_eq_one_iff _ _).mp hS1'
    have hFl0 : v.ibusFlush = 0#1 := (bv1_not_eq_one_iff _).mp hFl0'
    have hL0 : icLdrValid ldr = 0#1 := by
      rcases bv1_cases (icLdrValid ldr) with h0 | h1; exact h0
      exact absurd ((hInv.loaderDrainsFetch h1).1.symm.trans hS1) (by decide)
    have hDecEq : icDecode (cpuICache s'.1) = icDecode (cpuICache s.1) := by
      rw [c.hDec', hOut0]; rfl
    have hNotPend : ¬icS1PendingFlush s := fun hPend => by
      have hS2' : ft'.s2Valid = 1#1 := by rw [c.hFtS2', hOut0, hFl0, hPend.1]; simp
      exact hNotPend' ⟨hS2', by rw [hDecEq]; exact hPend.2.1,
        by rw [hDecEq]; exact hPend.2.2.1, by rw [hDecEq]; exact hPend.2.2.2⟩
    have hRedo0 : v.ibusCls.2.1 = 0#1 := by
      rcases bv1_cases v.ibusCls.2.1 with h0 | h1; exact h0
      have hFl1 : v.ibusFlush = 1#1 := by
        rw [v.hFetch.2.2.2.2.2.2.2.2.2.2.2.1, h1]; simp [bv1_or_one]
      exact absurd (hFl0.symm.trans hFl1) (by decide)
    have hJmp0 : v.jumpOut.1 = 0#1 := by
      rcases bv1_cases v.jumpOut.1 with h0 | h1; exact h0
      rw [v.hArbJmp.2.1, jumpArb_valid_iff] at h1
      have hFl1OfRem : v.arbOut.1.2.1 = 1#1 → False := fun hR1 => by
        have h1' : v.ibusFlush = 1#1 := by
          rw [v.hFetch.2.2.2.2.2.2.2.2.2.2.2.1, hR1]; simp [bv1_one_or]
        exact absurd (hFl0.symm.trans h1') (by decide)
      have hRem := fun h => hFl1OfRem (v.hArbJmp.1 ▸ fourStageArb_decRemoveIt_of_flush v.arbIn h)
      rcases h1 with h1 | h2 | h3 | h4 | h5
      · exact False.elim (hRem (Or.inl (v.hArbJmp.2.2.1 h1)))
      · exact False.elim (hRem (Or.inl (v.hArbJmp.2.2.2.1 h2)))
      · exact False.elim (hRem (Or.inr (Or.inl (v.hArbJmp.2.2.2.2.1 h3))))
      · exact False.elim (hRem (Or.inr (Or.inr (v.hArbJmp.2.2.2.2.2.1 h4))))
      · exact False.elim (hNotPend (hPredIff.mp h5))
    have hPcEq : ft'.pcReg = ft.pcReg := by rw [c.hFtPc', hOut0, hRedo0, hJmp0]; rfl
    have hRd0 : BitVec.ofBool (BitVec.ofBool (v.s1InRdy == 0#1) == 0#1) = 0#1 := by
      rw [c.hS1InEqOut, hOut0]; decide
    obtain ⟨hTagNoWr, hBankNoWr⟩ := hNoWrOfL0 hL0
    rw [hTagS.2.1 (by rw [hTc.2.2.2.2.2.1]; exact hRd0),
      hBankS.2.1 (by rw [hBc.2.2.2.1]; exact hRd0), hPcEq,
      syncRam_unmasked_mem_eq hTagS, syncRam_unmasked_mem_eq hBankS]
    simp only [hTagNoWr, hBankNoWr, false_and, ↓reduceIte]; exact hInv.s1RdAligned hS1 hNotPend w
  · rw [c.hFtS1', hOut1] at hS1'
    simp only [show (1#1 != 0#1) = true by decide, ↓reduceIte] at hS1'
    have hL0 := c.hLdr0OfPref0 ((bv1_not_eq_one_iff _).mp ((bv1_and_eq_one_iff _ _).mp hS1').2)
    have hPcEq : ft'.pcReg =
        BitVec.cast (by decide : 31 + 1 = 32) (v.pcSel.extractLsb' 1 31 ++ 0#1) := by
      rw [c.hFtPc', hOut1]; simp [bv1_one_or]
    have hRd1 : BitVec.ofBool (BitVec.ofBool (v.s1InRdy == 0#1) == 0#1) = 1#1 := by
      rw [c.hS1InEqOut, hOut1]; decide
    obtain ⟨hTagNoWr, hBankNoWr⟩ := hNoWrOfL0 hL0
    rw [hTagS.2.2 (by rw [hTc.2.2.2.2.2.1]; exact hRd1) (fun h => hTagNoWr h.1),
      hBankS.2.2 (by rw [hBc.2.2.2.1]; exact hRd1) (fun h => hBankNoWr h.1),
      syncRam_unmasked_mem_eq hTagS, syncRam_unmasked_mem_eq hBankS]
    simp only [hTagNoWr, hBankNoWr, false_and, ↓reduceIte]
    rw [hTc.2.2.2.2.2.2, hBc.2.2.2.2, hPcEq]; exact ⟨rfl, rfl⟩

/-- **Main 1-Step Preservation of `ICacheBusInv` Across Live `CoreBusStep`:**
Preserves `ICacheCodeCoherent`, Port-E1 IBus burst lockstep (`icLdrValid = 0 → env'.burstActive =
false`), fetch-drain & read-port alignment, 4-way tag uniqueness (`hIcTagUniq'`), and
`env'.codeMem = env.codeMem`! -/
theorem icacheBusInv_preserve (img : ByteArray) (baseAddr : BitVec 32)
    (s s' : CoreBridge.CoreWithRams) (env env' : Bao1xBusEnvState)
    (inp : Core.CpuAclkIn.interp)
    (hBare : CoreBareMModeInv s) (hInv : ICacheBusInv img baseAddr s env)
    (hImg : PhysMemHasBytes env.codeMem baseAddr img)
    (hStep : CoreBusStep s env inp s' env')
    (hNoRst : qget(inp.rst) = 0#1) (hDbgIdle : DebugMooreQuiescent qget(inp.dbgMoore))
    (hS1TagNoErr : (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).s1InValid = 1#1 →
      ∀ w : Fin 4,
        let set := (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).pcReg.extractLsb' 5 7
        tagWordValid ((s.2.icacheTags w).mem set) = 1#1 →
        tagWordAddr ((s.2.icacheTags w).mem set) =
          (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).pcReg.extractLsb' 12 20 →
        tagWordError ((s.2.icacheTags w).mem set) = 0#1) :
    ICacheBusInv img baseAddr s' env' ∧ env'.codeMem = env.codeMem := by
  obtain ⟨v⟩ := stepCpuAclk_icacheView s.1 (feedRamsToCpuAclk s.2 (feedCoreBusEnv env inp))
  have c := mkICacheStepCtx hBare hInv hStep hNoRst v
  obtain ⟨hIdle, hSync, hDrain, hUniq, hAbs⟩ := icacheStep_loader_tags hBare hInv hStep v rfl rfl c
  obtain ⟨hBanks, hAct⟩ := icacheStep_banks hBare hInv hImg hStep v rfl c
  obtain ⟨⟨hDecC, hDecM⟩, hS1⟩ := icacheStep_decode_s1 hBare hInv hStep hDbgIdle hS1TagNoErr v c
  exact ⟨{ coherent := ⟨hBanks, hAct, hDecC⟩, idleNoBurst := hIdle, loaderBusSync := hSync
         , loaderDrainsFetch := hDrain, loaderLineAbsent := hAbs, decMissAbsent := hDecM
         , s1RdAligned := hS1, tagUnique := hUniq }, Bao1xBusEnvStep.codeMem_preserved hStep.2⟩

/-! ## 5. Axiom Hygiene Audit (`<= std3`, Zero `sorry`, Zero `native_decide`, Zero `bv_decide`) -/

/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.icacheBusInv_of_cleanEntry'
    depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms icacheBusInv_of_cleanEntry
/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.icacheBusInv_hIcTagUniq'
    depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms icacheBusInv_hIcTagUniq
/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.icacheNoTagError_preserve'
    depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms icacheNoTagError_preserve
/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.icacheBusInv_preserve'
    depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms icacheBusInv_preserve
end LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines
end
