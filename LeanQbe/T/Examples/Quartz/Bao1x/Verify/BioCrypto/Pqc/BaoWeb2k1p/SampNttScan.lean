/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p.SharedAuxExec
import Kraken.OmniSemantics

/-!
# Relocatable `SampleNTT` Candidate Scanner (`Pqc.BaoWeb2k1p.SampNttScan`)

Proves:
- Single-pass instruction-table decoder `checkDecodeAt` / `checkDecodeAt_sound` (reused by all
  Core 0/1 drivers for O(1) instruction fetch certificates with zero recursion-depth overhead).
- `AuxCoreLeakOk` leak-safety predicate for `sharedAuxImg ∪ sharedCoreImg`.
- Halfword-packed polynomial invariant `HasSampledPrefix` / `packPolyU16`.
- Relocatable `CTByteSem` theorems `sampChk_ct` (`.Lsamp_chk`) and `sampScan12_ct`
  (`.Lsamp_ntt_scan`), carrying `AuxCoreLeakOk auxBase Δ`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.BoringSsl.Ref.MlKem768
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

@[expose] public section

/-! ## 1. Single-Pass Halfword-Stream Decode Table & `AuxCoreLeakOk` -/

/-- Verify a sorted list of `(halfwordIdx, size, instr)` entries against halfword stream `hs`
in one single linear pass (structurally recursive on `fuel` for fast kernel `decide`). -/
noncomputable def checkDecodeAt :
    Nat → Nat → List (BitVec 16) → List (Nat × Nat × Instr) → Bool
  | _, _, _, [] => true
  | 0, _, _, _ => false
  | fuel + 1, cur, hs, (k, sz, ins) :: rest =>
    if cur == k then
      match fetchHalfStream hs with
      | some (sz', ins', hs') =>
        sz' == sz && decide (ins' = ins) && checkDecodeAt fuel (cur + sz / 2) hs' rest
      | none => false
    else
      match hs with
      | _ :: hs' => checkDecodeAt fuel (cur + 1) hs' ((k, sz, ins) :: rest)
      | [] => false

private theorem checkDecodeAt_sound_aux {ws : List (BitVec 32)}
    (hfit : 4 * ws.length ≤ 0x1000) :
    ∀ (fuel cur : Nat) (hs : List (BitVec 16)) (tbl : List (Nat × Nat × Instr)),
      hs = (wordsToHalfwords ws).drop cur →
      checkDecodeAt fuel cur hs tbl = true →
      ∀ e ∈ tbl, fetchAtOff (wordsToByteArray ws) (2 * e.1) = some (e.2.1, e.2.2) := by
  intro fuel
  induction fuel with
  | zero =>
    intro _ _ tbl _ hchk
    cases tbl with
    | nil => intro _ hm; cases hm
    | cons _ _ => cases hchk
  | succ fuel ih =>
    intro cur hs tbl hhs hchk
    cases tbl with
    | nil => intro _ hm; cases hm
    | cons hd tl =>
      rcases hd with ⟨k, sz, ins⟩
      unfold checkDecodeAt at hchk
      by_cases hck : (cur == k) = true
      · rw [ite_eq_left hck] at hchk
        have heqk : cur = k := beq_iff_eq.mp hck
        subst heqk
        cases hf : fetchHalfStream hs with
        | none => rw [hf] at hchk; cases hchk
        | some r =>
          rw [hf] at hchk
          rcases r with ⟨sz', ins', nxt⟩
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
          rcases hchk with ⟨⟨rfl, rfl⟩, htl⟩
          rw [hhs] at hf
          have hsnd := fetchHalfStream_sound hfit hf
          intro e hm
          rcases List.mem_cons.mp hm with rfl | hmem
          · exact hsnd.2.1
          · exact ih (cur + sz' / 2) nxt tl hsnd.2.2 htl e hmem
      · rw [ite_eq_right hck] at hchk
        cases hs with
        | nil => cases hchk
        | cons _ rest =>
          have hdrop' : rest = (wordsToHalfwords ws).drop (cur + 1) := by
            have h1 := congrArg List.tail hhs
            simpa [List.tail_drop] using h1
          exact ih (cur + 1) rest ((k, sz, ins) :: tl) hdrop' hchk

theorem checkDecodeAt_sound {ws : List (BitVec 32)} {fuel : Nat} {tbl : List (Nat × Nat × Instr)}
    (hfit : 4 * ws.length ≤ 0x1000)
    (hchk : checkDecodeAt fuel 0 (wordsToHalfs8 ws) tbl = true) :
    ∀ e ∈ tbl, fetchAtOff (wordsToByteArray ws) (2 * e.1) = some (e.2.1, e.2.2) := by
  rw [wordsToHalfs8_eq] at hchk
  exact checkDecodeAt_sound_aux hfit fuel 0 (wordsToHalfwords ws) tbl rfl hchk

/-- Valid instruction boundary PC in `sharedAuxImg` (`auxBase + [0, 360)`) or
`sharedCoreImg` (`auxBase + 0x1e8 + [0, 1768)`). -/
def IsAuxCorePc (auxBase pc : BitVec 32) : Prop :=
  (∃ off : Nat, off < 360 ∧ off % 2 = 0 ∧ pc = auxBase + BitVec.ofNat 32 off ∧
    (off % 4 = 2 →
      ((sharedAuxWords.getD (off / 4) 0#32).extractLsb' 0 16).extractLsb' 0 2 ≠ 3#2)) ∨
  (∃ off : Nat, off < 1768 ∧ off % 2 = 0 ∧ pc = auxBase + 0x1e8#32 + BitVec.ofNat 32 off ∧
    (off % 4 = 2 →
      ((sharedCoreWords.getD (off / 4) 0#32).extractLsb' 0 16).extractLsb' 0 2 ≠ 3#2))

/-- Every `.fetch` in `L` targets a valid instruction boundary in `sharedAuxImg ∪ sharedCoreImg`,
and every `.store` targets the 976 B stack `[0x0c30, 0x1000)`. -/
def AuxCoreLeakOk (auxBase : BitVec 32) (L : LeakTrace 32) : Prop :=
  (∀ pc sz, .fetch pc sz ∈ L → IsAuxCorePc auxBase pc) ∧
  (∀ a mw, .store a mw ∈ L → 0x0c30 ≤ a.toNat ∧ a.toNat < 0x1000)

theorem auxCoreLeakOk_nil (auxBase : BitVec 32) : AuxCoreLeakOk auxBase [] :=
  ⟨(fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩

theorem auxCoreLeakOk_append {auxBase : BitVec 32} {a b : LeakTrace 32}
    (ha : AuxCoreLeakOk auxBase a) (hb : AuxCoreLeakOk auxBase b) :
    AuxCoreLeakOk auxBase (a ++ b) :=
  ⟨fun pc sz h => (List.mem_append.mp h).elim (ha.1 pc sz) (hb.1 pc sz),
   fun addr mw h => (List.mem_append.mp h).elim (ha.2 addr mw) (hb.2 addr mw)⟩

theorem auxCoreLeakOk_cons_auxFetch {auxBase : BitVec 32} {off sz : Nat} {tl : LeakTrace 32}
    (hlt : off < 360) (hev : off % 2 = 0)
    (hlo : off % 4 = 2 →
      ((sharedAuxWords.getD (off / 4) 0#32).extractLsb' 0 16).extractLsb' 0 2 ≠ 3#2)
    (htl : AuxCoreLeakOk auxBase tl) :
    AuxCoreLeakOk auxBase (.fetch (auxBase + BitVec.ofNat 32 off) sz :: tl) :=
  ⟨fun pc' sz' hm => by
     rcases List.mem_cons.mp hm with h | h
     · injection h with hpc _; subst hpc
       exact Or.inl ⟨off, hlt, hev, rfl, hlo⟩
     · exact htl.1 pc' sz' h,
   fun a mw hm => by
     rcases List.mem_cons.mp hm with h | h
     · cases h
     · exact htl.2 a mw h⟩

theorem auxCoreLeakOk_cons_stkStore {auxBase a : BitVec 32} {mw : MemWidth} {tl : LeakTrace 32}
    (hlo : 0x0c30 ≤ a.toNat) (hhi : a.toNat < 0x1000) (htl : AuxCoreLeakOk auxBase tl) :
    AuxCoreLeakOk auxBase (.store a mw :: tl) :=
  ⟨fun pc' sz' hm => by
     rcases List.mem_cons.mp hm with h | h
     · cases h
     · exact htl.1 pc' sz' h,
   fun a' mw' hm => by
     rcases List.mem_cons.mp hm with h | h
     · injection h with ha _; subst ha; exact ⟨hlo, hhi⟩
     · exact htl.2 a' mw' h⟩

theorem auxCoreLeakOk_cons_other {auxBase : BitVec 32} {e : LeakEvent 32} {tl : LeakTrace 32}
    (hf : ∀ pc sz, e ≠ .fetch pc sz) (hs : ∀ a mw, e ≠ .store a mw)
    (htl : AuxCoreLeakOk auxBase tl) :
    AuxCoreLeakOk auxBase (e :: tl) :=
  ⟨fun pc' sz' hm => by
     rcases List.mem_cons.mp hm with h | h
     · exact absurd h.symm (hf pc' sz')
     · exact htl.1 pc' sz' h,
   fun a' mw' hm => by
     rcases List.mem_cons.mp hm with h | h
     · exact absurd h.symm (hs a' mw')
     · exact htl.2 a' mw' h⟩

noncomputable def sampNttWords : List (BitVec 32) := takeWords16 55 sharedAuxWords

noncomputable def sampNttTable : List (Nat × Nat × Instr) := [
  (0x00, 2, ⟨.ADDI .a0 .sp (.int64 460)⟩), (0x01, 2, ⟨.SW .a0 ⟨.sp, .int64 12⟩⟩),
  (0x02, 4, ⟨.ADDI .s1 .x0 (.int64 256)⟩), (0x04, 4, ⟨.ADDI .a0 .x0 (.int64 128)⟩),
  (0x06, 4, ⟨.SW .a0 ⟨.sp, .int64 16⟩⟩), (0x08, 4, ⟨.JAL .ra (.int64 272)⟩),
  (0x0a, 4, ⟨.ADDI .t1 .sp (.int64 240)⟩), (0x0c, 4, ⟨.ADDI .t2 .tp (.int64 12)⟩),
  (0x0e, 4, ⟨.JAL .ra (.int64 280)⟩), (0x10, 2, ⟨.ADDI .a0 .sp (.int64 240)⟩),
  (0x11, 2, ⟨.ADDI .a1 .sp (.int64 264)⟩), (0x12, 2, ⟨.LW .a2 ⟨.sp, .int64 12⟩⟩),
  (0x13, 2, ⟨.LUI .a4 (.int64 1)⟩), (0x14, 4, ⟨.ADDI .a4 .a4 (.int64 (-767))⟩),
  (0x16, 2, ⟨.LUI .x27 (.int64 1)⟩), (0x17, 2, ⟨.ADDI .x27 .x27 (.int64 (-1))⟩),
  (0x18, 4, ⟨.LW .t0 ⟨.a0, .int64 0⟩⟩), (0x1a, 4, ⟨.LW .t1 ⟨.a0, .int64 4⟩⟩),
  (0x1c, 4, ⟨.LW .t2 ⟨.a0, .int64 8⟩⟩), (0x1e, 4, ⟨.ADDI .a0 .a0 (.int64 12)⟩),
  (0x20, 4, ⟨.AND .a3 .t0 .x27⟩), (0x22, 4, ⟨.JAL .x26 (.int64 132)⟩),
  (0x24, 4, ⟨.SRLI .a3 .t0 12⟩), (0x26, 4, ⟨.AND .a3 .a3 .x27⟩),
  (0x28, 4, ⟨.JAL .x26 (.int64 120)⟩), (0x2a, 4, ⟨.ADDI .x0 .x0 (.int64 0)⟩),
  (0x2c, 4, ⟨.SRLI .a3 .t0 24⟩), (0x2e, 4, ⟨.ANDI .a5 .t1 (.int64 15)⟩),
  (0x30, 2, ⟨.SLLI .a5 .a5 8⟩), (0x31, 2, ⟨.OR .a3 .a3 .a5⟩),
  (0x32, 4, ⟨.JAL .x26 (.int64 100)⟩), (0x34, 4, ⟨.SRLI .a3 .t1 4⟩),
  (0x36, 4, ⟨.AND .a3 .a3 .x27⟩), (0x38, 4, ⟨.JAL .x26 (.int64 88)⟩),
  (0x3a, 4, ⟨.ADDI .x0 .x0 (.int64 0)⟩), (0x3c, 4, ⟨.SRLI .a3 .t1 16⟩),
  (0x3e, 4, ⟨.AND .a3 .a3 .x27⟩), (0x40, 4, ⟨.JAL .x26 (.int64 72)⟩),
  (0x42, 4, ⟨.SRLI .a3 .t1 28⟩), (0x44, 4, ⟨.ANDI .a5 .t2 (.int64 255)⟩),
  (0x46, 2, ⟨.SLLI .a5 .a5 4⟩), (0x47, 2, ⟨.OR .a3 .a3 .a5⟩),
  (0x48, 4, ⟨.JAL .x26 (.int64 56)⟩), (0x4a, 4, ⟨.ADDI .x0 .x0 (.int64 0)⟩),
  (0x4c, 4, ⟨.SRLI .a3 .t2 8⟩), (0x4e, 4, ⟨.AND .a3 .a3 .x27⟩),
  (0x50, 4, ⟨.JAL .x26 (.int64 40)⟩), (0x52, 4, ⟨.SRLI .a3 .t2 16⟩),
  (0x54, 4, ⟨.SRLI .a3 .a3 4⟩), (0x56, 4, ⟨.JAL .x26 (.int64 28)⟩),
  (0x58, 4, ⟨.BEQ .s1 .x0 (.int64 184)⟩), (0x5a, 4, ⟨.BNE .a0 .a1 (.int64 (-132))⟩),
  (0x5c, 4, ⟨.SW .a2 ⟨.sp, .int64 12⟩⟩), (0x5e, 2, ⟨.ADDI .a5 .sp (.int64 112)⟩),
  (0x5f, 2, ⟨.ADDI .a5 .a5 (.int64 4)⟩), (0x60, 4, ⟨.BNE .tp .a5 (.int64 (-172))⟩),
  (0x62, 4, ⟨.JAL .x0 (.int64 (-180))⟩), (0x64, 4, ⟨.BEQ .s1 .x0 (.int64 16)⟩),
  (0x66, 4, ⟨.BGEU .a3 .a4 (.int64 12)⟩), (0x68, 4, ⟨.SH .a3 ⟨.a2, .int64 0⟩⟩),
  (0x6a, 2, ⟨.ADDI .a2 .a2 (.int64 2)⟩), (0x6b, 2, ⟨.ADDI .s1 .s1 (.int64 (-1))⟩),
  (0x6c, 4, ⟨.JALR .x0 .x26 (.int64 0)⟩)
]

theorem sampNttImg_eq_words : sampNttImg = wordsToByteArray sampNttWords := by
  unfold sampNttImg sliceFast sampNttWords
  rw [takeWords16_eq, dropWords16_eq_drop]
  rfl

theorem sampNttImg_size : sampNttImg.size = 220 := by
  rw [sampNttImg_eq_words, wordsToByteArray_size]
  decide

private theorem sampNttTable_ok :
    checkDecodeAt 120 0 (wordsToHalfs8 sampNttWords) sampNttTable = true := by
  decide

theorem fetchAtOff_sampNtt {k sz : Nat} {ins : Instr}
    (hm : (k, sz, ins) ∈ sampNttTable) :
    fetchAtOff sampNttImg (2 * k) = some (sz, ins) := by
  rw [sampNttImg_eq_words]
  exact checkDecodeAt_sound (by decide) sampNttTable_ok (k, sz, ins) hm

theorem fetchAtOff_sampNtt_at (idx : Nat) (h : idx < sampNttTable.length) :
    let e := sampNttTable[idx]'h
    fetchAtOff sampNttImg (2 * e.1) = some (e.2.1, e.2.2) := by
  rw [sampNttImg_eq_words]
  exact checkDecodeAt_sound (by decide) sampNttTable_ok _ (List.getElem_mem h)

/-! ## 2. Halfword-Packed Polynomial Specification & Invariant -/

noncomputable def getHalfInStk (stk : List (BitVec 32)) (h : Nat) : BitVec 16 :=
  let w := stk.getD (h / 2) 0#32
  if h % 2 == 1 then w.extractLsb' 16 16 else w.extractLsb' 0 16

noncomputable def packPolyU16 (poly : Poly) : List (BitVec 32) :=
  (List.range 128).map fun k =>
    BitVec.ofNat 16 (poly.getD (2 * k + 1) 0) ++ BitVec.ofNat 16 (poly.getD (2 * k) 0)

theorem packPolyU16_length (poly : Poly) : (packPolyU16 poly).length = 128 := by
  simp [packPolyU16]

structure HasSampledPrefix (stk : List (BitVec 32)) (acc : List Nat) : Prop where
  stkLen : stk.length = 244
  accLe : acc.length ≤ mlkemN
  halfOk : ∀ i, i < acc.length →
    getHalfInStk stk (230 + i) = BitVec.ofNat 16 (acc.reverse.getD i 0)

theorem hasSampledPrefix_nil {stk : List (BitVec 32)} (hlen : stk.length = 244) :
    HasSampledPrefix stk [] :=
  ⟨hlen, by decide, fun _ hi => by cases hi⟩

theorem hasSampledPrefix_push {stk : List (BitVec 32)} {acc : List Nat} {c : Nat}
    (hp : HasSampledPrefix stk acc) (hlt : acc.length < mlkemN) :
    let h := 230 + acc.length
    let stk' := stk.set (h / 2)
      (setHalfInWord32 (stk[h / 2]'(by rw [hp.stkLen]; unfold mlkemN at hlt; omega))
        (h % 2 == 1) (BitVec.ofNat 16 c))
    HasSampledPrefix stk' (c :: acc) := by
  have hlt256 : acc.length < 256 := hlt
  intro h stk'
  refine ⟨by rw [List.length_set, hp.stkLen],
    by simp only [List.length_cons]; unfold mlkemN; omega, fun i hi => ?_⟩
  simp only [List.length_cons] at hi
  by_cases hlast : i = acc.length
  · subst hlast
    have hrev : (c :: acc).reverse.getD acc.length 0 = c := by
      rw [List.reverse_cons]
      have hlenR : acc.reverse.length = acc.length := List.length_reverse ..
      simp [List.getD_eq_getElem?_getD, hlenR]
    rw [hrev]
    unfold getHalfInStk
    dsimp only [stk']
    have hlt2 : h / 2 < stk.length := by rw [hp.stkLen]; omega
    have hgetSet : (stk.set (h / 2)
        (setHalfInWord32 (stk[h / 2]'hlt2) (h % 2 == 1) (BitVec.ofNat 16 c))).getD (h / 2) 0#32 =
        setHalfInWord32 (stk[h / 2]'hlt2) (h % 2 == 1) (BitVec.ofNat 16 c) := by
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [List.length_set]; exact hlt2),
        List.getElem_set_self, Option.getD_some]
    rw [hgetSet]
    unfold setHalfInWord32
    cases h % 2 == 1
    · simp only [Bool.false_eq_true, ↓reduceIte]
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hj, ↓reduceIte,
        Nat.zero_add, decide_true, Bool.true_and]
    · simp only [↓reduceIte]
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hj, decide_true,
        Bool.true_and, show ¬ (16 + j < 16) by omega, ↓reduceIte, show 16 + j - 16 = j by omega]
  · have hilt : i < acc.length := by omega
    have hrev : (c :: acc).reverse.getD i 0 = acc.reverse.getD i 0 := by
      rw [List.reverse_cons]
      have hlenR : i < acc.reverse.length := by rw [List.length_reverse]; exact hilt
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hlenR]
    rw [hrev, ← hp.halfOk i hilt]
    unfold getHalfInStk
    dsimp only [stk']
    by_cases hsame : (230 + i) / 2 = h / 2
    · have hneMod : ((230 + i) % 2 == 1) ≠ (h % 2 == 1) := by
        intro heq
        have h1 : (230 + i) % 2 = h % 2 := by
          have ha : (230 + i) % 2 = 0 ∨ (230 + i) % 2 = 1 := by omega
          have hb : h % 2 = 0 ∨ h % 2 = 1 := by omega
          rcases ha with a | a <;> rcases hb with b | b <;> simp [a, b] at heq ⊢
        omega
      have hlt2 : h / 2 < stk.length := by rw [hp.stkLen]; omega
      have hgetSet : (stk.set (h / 2)
          (setHalfInWord32 (stk[h / 2]'hlt2) (h % 2 == 1) (BitVec.ofNat 16 c))).getD (h / 2) 0#32 =
          setHalfInWord32 (stk[h / 2]'hlt2) (h % 2 == 1) (BitVec.ofNat 16 c) := by
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by rw [List.length_set]; exact hlt2),
          List.getElem_set_self, Option.getD_some]
      have hgetOld : stk.getD (h / 2) 0#32 = stk[h / 2]'hlt2 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt2, Option.getD_some]
      rw [hsame, hgetSet, hgetOld]
      unfold setHalfInWord32
      cases hb : (h % 2 == 1) <;> cases hb2 : ((230 + i) % 2 == 1)
      · exact absurd (hb2.trans hb.symm) hneMod
      · simp only [Bool.false_eq_true, ↓reduceIte]
        apply BitVec.eq_of_getLsbD_eq
        intro j hj
        simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hj, decide_true,
          Bool.true_and, show ¬ (16 + j < 16) by omega, ↓reduceIte, show 16 + j - 16 = j by omega]
      · simp only [Bool.false_eq_true, ↓reduceIte]
        apply BitVec.eq_of_getLsbD_eq
        intro j hj
        simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hj, ↓reduceIte,
          Nat.zero_add, decide_true, Bool.true_and]
      · exact absurd (hb2.trans hb.symm) hneMod
    · have hlti : (230 + i) / 2 < stk.length := by rw [hp.stkLen]; omega
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [List.length_set]; exact hlti),
        List.getElem?_eq_getElem hlti, List.getElem_set_ne (Ne.symm hsame)]

theorem hasSampledPrefix_done_packPolyU16 {stk : List (BitVec 32)} {acc : List Nat}
    (hp : HasSampledPrefix stk acc) (hfull : acc.length = mlkemN) :
    ∀ k (_hk : k < 128),
      stk[115 + k]'(by rw [hp.stkLen]; omega) =
        (packPolyU16 acc.reverse)[k]'(by simp [packPolyU16]; omega) := by
  intro k hk
  have hlo := hp.halfOk (2 * k) (by rw [hfull]; unfold mlkemN; omega)
  have hhi := hp.halfOk (2 * k + 1) (by rw [hfull]; unfold mlkemN; omega)
  unfold getHalfInStk at hlo hhi
  have hd0 : (230 + 2 * k) / 2 = 115 + k := by omega
  have hm0 : ((230 + 2 * k) % 2 == 1) = false := by
    have : (230 + 2 * k) % 2 = 0 := by omega
    simp [this]
  have hd1 : (230 + (2 * k + 1)) / 2 = 115 + k := by omega
  have hm1 : ((230 + (2 * k + 1)) % 2 == 1) = true := by
    have : (230 + (2 * k + 1)) % 2 = 1 := by omega
    simp [this]
  have hlt : 115 + k < stk.length := by rw [hp.stkLen]; omega
  have hg : stk.getD (115 + k) 0#32 = stk[115 + k]'hlt := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
  simp only [hd0, hm0, Bool.false_eq_true, ↓reduceIte, hg] at hlo
  simp only [hd1, hm1, ↓reduceIte, hg] at hhi
  simp only [packPolyU16, List.getElem_map, List.getElem_range]
  rw [← hlo, ← hhi]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h16 : j < 16
  · simp [h16]
  · simp [h16, show j - 16 < 16 by omega, show 16 + (j - 16) = j by omega]

/-! ## 3. Relocatable `.Lsamp_chk` Proof (`sampChk_ct`) -/

private theorem stepReloc_sh_stk {subr : ByteArray} {b roBase : BitVec 32} {off sz h : Nat}
    {rs2 base : Reg} {rf : RegFile 32} {stk ro : List (BitVec 32)} {dm : Mem 32}
    {csrs : CsrFile 32} {R : Mem 32 → Prop} {tr : LeakTrace 32} {post : MachineStateCT 32 → Prop}
    (halB : b.toNat % 4 = 0) (hfitB : b.toNat + subr.size ≤ 0x1000) (hoff : off < subr.size)
    (hstkLen : stk.length = 244) (hh : h / 2 < stk.length)
    (hdec : fetchAtOff subr off = some (sz, ⟨.SH rs2 ⟨base, .int64 0⟩⟩))
    (haddr : rf.get base = kStkBase + BitVec.ofNat 32 (2 * h))
    (hmem : dm =⋆ Eq (words32Mem kStkBase stk) ⋆ Eq (words32Mem roBase ro) ⋆ R)
    (hcont : ∀ dm',
      let v16 := (rf.get rs2).extractLsb' 0 16
      let stk' := stk.set (h / 2) (setHalfInWord32 (stk[h / 2]'hh) (h % 2 == 1) v16)
      (dm' =⋆ Eq (words32Mem kStkBase stk') ⋆ Eq (words32Mem roBase ro) ⋆ R) →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr b) post
        ⟨⟨{ regs := rf, dmem := dm', csrs := csrs },
          pcOf32 (b + BitVec.ofNat 32 off + BitVec.ofNat 32 sz)⟩,
         tr ++ [.fetch (b + BitVec.ofNat 32 off) sz,
                .store (kStkBase + BitVec.ofNat 32 (2 * h)) .W16]⟩) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr b) post
      ⟨⟨{ regs := rf, dmem := dm, csrs := csrs }, pcOf32 (b + BitVec.ofNat 32 off)⟩, tr⟩ := by
  refine byteStepCT_reloc_step halB hfitB hoff hdec ?_
  unfold execDecodedCT execDecoded Instr.interp
  dsimp only [Config.rv32imc, Config.bits, Xlen.bits, Operation.interp, Operation.leakEvents,
    Operation.ctClass, MemExpr.eval, ConstExpr.interp!, Kraken.Effects.All]
  rw [pcOf32_setWidth32, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero,
    haddr, show Int64.ofBitVec (BitVec.zeroExtend 64
      (b + BitVec.ofNat 32 off + BitVec.ofNat 32 sz)) =
      pcOf32 (b + BitVec.ofNat 32 off + BitVec.ofNat 32 sz) from rfl]
  have hmem' : ({ regs := rf, dmem := dm, csrs := csrs } : MachineData 32).dmem =⋆
      Eq (words32Mem kStkBase stk) ⋆ (Eq (words32Mem roBase ro) ⋆ R) := by
    simpa only [← Std.ExtHashMap.sep_assoc] using hmem
  refine store_all_u16_in_words32_sep_cont hh (by decide) (by rw [hstkLen]; decide) hmem'
    fun dm' hdm' => ?_
  rw [← Std.ExtHashMap.sep_assoc] at hdm'
  simpa [Kraken.Effects.All, BitVec.setWidth_eq_extractLsb'] using hcont dm' hdm'

theorem sampChk_ct {auxBase roBase : BitVec 32} {acc : List Nat} {cand : Nat}
    {rf : RegFile 32} {stk ro : List (BitVec 32)} {dm : Mem 32} {csrs : CsrFile 32}
    {R : Mem 32 → Prop} {tr : LeakTrace 32} {post : MachineStateCT 32 → Prop}
    (halAux : auxBase.toNat % 4 = 0) (hfitAux : auxBase.toNat + 220 ≤ 0x1000)
    (hcand : cand < 4096) (hp : HasSampledPrefix stk acc)
    (hs1 : rf.get .s1 = BitVec.ofNat 32 (mlkemN - acc.length))
    (ha2 : rf.get .a2 = kStkBase + BitVec.ofNat 32 (2 * (230 + acc.length)))
    (ha3 : rf.get .a3 = BitVec.ofNat 32 cand)
    (ha4 : rf.get .a4 = BitVec.ofNat 32 mlkemQ)
    (hretEven : (rf.get .x26 &&& ~~~1#32).toNat % 2 = 0)
    (hmem : dm =⋆ Eq (words32Mem kStkBase stk) ⋆ Eq (words32Mem roBase ro) ⋆ R)
    (hcont : ∀ rf' stk' dm' Δ,
      let acc' := sampChkStep acc cand
      AuxCoreLeakOk auxBase Δ →
      (hp' : HasSampledPrefix stk' acc') →
      rf'.get .s1 = BitVec.ofNat 32 (mlkemN - acc'.length) →
      rf'.get .a2 = kStkBase + BitVec.ofNat 32 (2 * (230 + acc'.length)) →
      (∀ r : Reg, r ≠ .a2 → r ≠ .s1 → rf'.get r = rf.get r) →
      (∀ i (hi : i < 244), (i < 115 ∨ 243 ≤ i) →
        stk'[i]'(by rw [hp'.stkLen]; exact hi) = stk[i]'(by rw [hp.stkLen]; exact hi)) →
      (dm' =⋆ Eq (words32Mem kStkBase stk') ⋆ Eq (words32Mem roBase ro) ⋆ R) →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x sampNttImg auxBase) post
        ⟨⟨{ regs := rf', dmem := dm', csrs := csrs }, pcOf32 (rf.get .x26 &&& ~~~1#32)⟩,
          tr ++ Δ⟩) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x sampNttImg auxBase) post
      ⟨⟨{ regs := rf, dmem := dm, csrs := csrs }, pcOf32 (auxBase + 0x0c8#32)⟩, tr⟩ := by
  have hsz : sampNttImg.size = 220 := sampNttImg_size
  have hf0 : fetchAtOff sampNttImg 0x0c8 = some (4, ⟨.BEQ .s1 .x0 (.int64 16)⟩) :=
    fetchAtOff_sampNtt (k := 0x64) (by simp [sampNttTable])
  have hf1 : fetchAtOff sampNttImg 0x0cc = some (4, ⟨.BGEU .a3 .a4 (.int64 12)⟩) :=
    fetchAtOff_sampNtt (k := 0x66) (by simp [sampNttTable])
  have hf2 : fetchAtOff sampNttImg 0x0d0 = some (4, ⟨.SH .a3 ⟨.a2, .int64 0⟩⟩) :=
    fetchAtOff_sampNtt (k := 0x68) (by simp [sampNttTable])
  have hf3 : fetchAtOff sampNttImg 0x0d4 = some (2, ⟨.ADDI .a2 .a2 (.int64 2)⟩) :=
    fetchAtOff_sampNtt (k := 0x6a) (by simp [sampNttTable])
  have hf4 : fetchAtOff sampNttImg 0x0d6 = some (2, ⟨.ADDI .s1 .s1 (.int64 (-1))⟩) :=
    fetchAtOff_sampNtt (k := 0x6b) (by simp [sampNttTable])
  have hf5 : fetchAtOff sampNttImg 0x0d8 = some (4, ⟨.JALR .x0 .x26 (.int64 0)⟩) :=
    fetchAtOff_sampNtt (k := 0x6c) (by simp [sampNttTable])
  have hretPc : auxBase + 0x0c8#32 + (16 : Int64).toBitVec.setWidth 32 = auxBase + 0x0d8#32 := by
    rw [BitVec.add_assoc]; rfl
  have hretPc2 : auxBase + 0x0cc#32 + (12 : Int64).toBitVec.setWidth 32 = auxBase + 0x0d8#32 := by
    rw [BitVec.add_assoc]; rfl
  have hokF : ∀ off sz (tl : LeakTrace 32), off < 360 → off % 2 = 0 →
      (off % 4 = 2 →
        ((sharedAuxWords.getD (off / 4) 0#32).extractLsb' 0 16).extractLsb' 0 2 ≠ 3#2) →
      AuxCoreLeakOk auxBase tl →
      AuxCoreLeakOk auxBase (.fetch (auxBase + BitVec.ofNat 32 off) sz :: tl) :=
    fun _ _ _ h1 h2 h3 h4 => auxCoreLeakOk_cons_auxFetch h1 h2 h3 h4
  have hokTail : ∀ r : BitVec 32,
      AuxCoreLeakOk auxBase [.fetch (auxBase + 0x0d8#32) 4, .jalr r] := fun _ =>
    hokF 0x0d8 4 _ (by decide) (by decide) (by decide)
      (auxCoreLeakOk_cons_other (by simp) (by simp) (auxCoreLeakOk_nil auxBase))
  refine stepReloc_beq halAux (by rw [hsz]; exact hfitAux) (by rw [hsz]; decide) hf0
    (fun _ => by rw [hretPc]; exact even_add_const auxBase 0x0d8 halAux (by omega) (by decide)) ?_
  dsimp only
  by_cases hrem : acc.length < mlkemN
  · have hrem256 : acc.length < 256 := hrem
    have hs1Ne : (rf.get .s1 == rf.get .x0) = false := by
      rw [hs1, RegFile.get_x0]; simp only [beq_eq_false_iff_ne]
      intro h; have hn := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat] at hn; unfold mlkemN at hn; omega
    rw [hs1Ne]
    simp only [Bool.false_eq_true, ↓reduceIte,
      show auxBase + 0x0c8#32 + 4#32 = auxBase + 0x0cc#32 by rw [BitVec.add_assoc]; rfl]
    refine stepReloc_bgeu halAux (by rw [hsz]; exact hfitAux) (by rw [hsz]; decide) hf1
      (fun _ => by
        rw [hretPc2]; exact even_add_const auxBase 0x0d8 halAux (by omega) (by decide)) ?_
    dsimp only
    by_cases hq : cand < mlkemQ
    · have hltB : (!(rf.get .a3).ult (rf.get .a4)) = false := by
        rw [ha3, ha4, BitVec.ult]; unfold mlkemQ at hq ⊢
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : cand < 2 ^ 32),
          Nat.mod_eq_of_lt (by decide : 3329 < 2 ^ 32), hq, decide_true, Bool.not_true]
      rw [hltB]
      simp only [Bool.false_eq_true, ↓reduceIte,
        show auxBase + 0x0cc#32 + 4#32 = auxBase + 0x0d0#32 by rw [BitVec.add_assoc]; rfl]
      let h := 230 + acc.length
      have hh : h / 2 < stk.length := by rw [hp.stkLen]; omega
      refine stepReloc_sh_stk halAux (by rw [hsz]; exact hfitAux) (by rw [hsz]; decide)
        hp.stkLen hh hf2 ha2 hmem fun dm1 hdm1 => ?_
      rw [show auxBase + 0x0d0#32 + 4#32 = auxBase + BitVec.ofNat 32 0x0d4 by
        rw [BitVec.add_assoc]; rfl]
      let rf2 := (rf.set .a2 (kStkBase + BitVec.ofNat 32 (2 * (230 + (acc.length + 1))))).set .s1
        (BitVec.ofNat 32 (mlkemN - (acc.length + 1)))
      have h2Eval : evalAluBlock sampNttImg auxBase 2 0x0d4 rf =
          some (0x0d8, rf2, [.fetch (auxBase + 0x0d4#32) 2, .fetch (auxBase + 0x0d6#32) 2]) := by
        have hi2 : (2 : Int64).toBitVec.setWidth 32 = 2#32 := by decide
        have him1 : (-1 : Int64).toBitVec.setWidth 32 = (-1#32 : BitVec 32) := by decide
        have ha2' : rf.get .a2 + 2#32 =
            kStkBase + BitVec.ofNat 32 (2 * (230 + (acc.length + 1))) := by
          rw [ha2, BitVec.add_assoc, ← BitVec.ofNat_add]
          congr 2
        have hs1' : rf.get .s1 + (-1#32 : BitVec 32) =
            BitVec.ofNat 32 (mlkemN - (acc.length + 1)) := by
          rw [hs1, show mlkemN - acc.length = (mlkemN - (acc.length + 1)) + 1 by
              unfold mlkemN; omega,
            BitVec.ofNat_add, BitVec.add_assoc,
            show BitVec.ofNat 32 1 + (-1#32 : BitVec 32) = 0#32 by decide, BitVec.add_zero]
        have hs1_r :
            (rf.set .a2 (kStkBase + BitVec.ofNat 32 (2 * (230 + (acc.length + 1))))).get .s1 =
              rf.get .s1 := RegFile.get_set_of_ne rf (by decide) _
        simp only [evalAluBlock, hsz, show (0x0d4 : Nat) < 220 by decide,
          show (0x0d4 + 2 : Nat) < 220 by decide, ↓reduceIte, hf3, hf4, stepFlatOp,
          ConstExpr.interp!, hi2, him1, ha2', hs1_r, hs1', List.cons_append, List.nil_append, rf2]
      refine evalAluBlock_sound halAux (by rw [hsz]; exact hfitAux) h2Eval ?_
      have hx26 : rf2.get .x26 = rf.get .x26 := by
        dsimp only [rf2]
        rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide)]
      refine stepReloc_jalr0 halAux (by rw [hsz]; exact hfitAux) (by rw [hsz]; decide) hf5
        (hx26 ▸ hretEven) ?_
      rw [hx26, RegFile.set_x0]; simp only [List.append_assoc]
      have hv16 : (rf.get .a3).extractLsb' 0 16 = BitVec.ofNat 16 cand := by
        rw [ha3]; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_zero]; omega
      have haccEq : sampChkStep acc cand = cand :: acc := by unfold sampChkStep; simp [hrem, hq]
      rw [hv16] at hdm1
      have hp' := hasSampledPrefix_push (c := cand) hp hrem
      have hstB : 0x0c30 ≤ (kStkBase + BitVec.ofNat 32 (2 * h)).toNat ∧
          (kStkBase + BitVec.ofNat 32 (2 * h)).toNat < 0x1000 := by
        simp only [kStkBase, BitVec.toNat_add, BitVec.toNat_ofNat, h]; omega
      have hokΔ : AuxCoreLeakOk auxBase
          ([.fetch (auxBase + 0x0c8#32) 4, .branch false] ++
           ([.fetch (auxBase + 0x0cc#32) 4, .branch false] ++
            ([.fetch (auxBase + 0x0d0#32) 4, .store (kStkBase + BitVec.ofNat 32 (2 * h)) .W16] ++
             ([.fetch (auxBase + 0x0d4#32) 2, .fetch (auxBase + 0x0d6#32) 2] ++
              [.fetch (auxBase + 0x0d8#32) 4, .jalr (rf.get .x26 &&& ~~~1#32)])))) :=
        hokF 0x0c8 4 _ (by decide) (by decide) (by decide) <|
          auxCoreLeakOk_cons_other (by simp) (by simp) <|
          hokF 0x0cc 4 _ (by decide) (by decide) (by decide) <|
          auxCoreLeakOk_cons_other (by simp) (by simp) <|
          hokF 0x0d0 4 _ (by decide) (by decide) (by decide) <|
          auxCoreLeakOk_cons_stkStore hstB.1 hstB.2 <|
          hokF 0x0d4 2 _ (by decide) (by decide) (by decide) <|
          hokF 0x0d6 2 _ (by decide) (by decide) (by decide) (hokTail _)
      refine hcont rf2 _ dm1 _ hokΔ (haccEq ▸ hp')
        (by rw [haccEq]; exact RegFile.get_set_same _ (by decide) _)
        (by rw [haccEq]; dsimp only [rf2]
            rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)]; rfl)
        (fun r h2 h1 => by
          dsimp only [rf2]
          rw [RegFile.get_set_of_ne _ h1.symm, RegFile.get_set_of_ne _ h2.symm])
        (fun i hi hout => by rw [List.getElem_set_ne (by omega)]) hdm1
    · have hgeB : (!(rf.get .a3).ult (rf.get .a4)) = true := by
        rw [ha3, ha4, BitVec.ult]; unfold mlkemQ at hq ⊢
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : cand < 2 ^ 32),
          Nat.mod_eq_of_lt (by decide : 3329 < 2 ^ 32), hq, decide_false, Bool.not_false]
      rw [hgeB, hretPc2]; simp only [↓reduceIte]
      refine stepReloc_jalr0 halAux (by rw [hsz]; exact hfitAux) (by rw [hsz]; decide)
        hf5 hretEven ?_
      rw [RegFile.set_x0]; simp only [List.append_assoc]
      have haccEq : sampChkStep acc cand = acc := by unfold sampChkStep; simp [hrem, hq]
      have hokΔ : AuxCoreLeakOk auxBase
          ([.fetch (auxBase + 0x0c8#32) 4, .branch false] ++
           ([.fetch (auxBase + 0x0cc#32) 4, .branch true] ++
            [.fetch (auxBase + 0x0d8#32) 4, .jalr (rf.get .x26 &&& ~~~1#32)])) :=
        hokF 0x0c8 4 _ (by decide) (by decide) (by decide) <|
          auxCoreLeakOk_cons_other (by simp) (by simp) <|
          hokF 0x0cc 4 _ (by decide) (by decide) (by decide) <|
          auxCoreLeakOk_cons_other (by simp) (by simp) (hokTail _)
      exact hcont rf stk dm _ hokΔ (haccEq.symm ▸ hp) (by rw [haccEq]; exact hs1)
        (by rw [haccEq]; exact ha2) (fun _ _ _ => rfl) (fun _ _ _ => rfl) hmem
  · have hs1Eq : (rf.get .s1 == rf.get .x0) = true := by
      rw [hs1, RegFile.get_x0, show mlkemN - acc.length = 0 by have := hp.accLe; omega]; rfl
    rw [hs1Eq, hretPc]; simp only [↓reduceIte]
    refine stepReloc_jalr0 halAux (by rw [hsz]; exact hfitAux) (by rw [hsz]; decide)
      hf5 hretEven ?_
    rw [RegFile.set_x0]; simp only [List.append_assoc]
    have haccEq : sampChkStep acc cand = acc := by unfold sampChkStep; simp [hrem]
    have hokΔ : AuxCoreLeakOk auxBase
        ([.fetch (auxBase + 0x0c8#32) 4, .branch true] ++
         [.fetch (auxBase + 0x0d8#32) 4, .jalr (rf.get .x26 &&& ~~~1#32)]) :=
      hokF 0x0c8 4 _ (by decide) (by decide) (by decide) <|
        auxCoreLeakOk_cons_other (by simp) (by simp) (hokTail _)
    exact hcont rf stk dm _ hokΔ (haccEq.symm ▸ hp) (by rw [haccEq]; exact hs1)
      (by rw [haccEq]; exact ha2) (fun _ _ _ => rfl) (fun _ _ _ => rfl) hmem

/-! ## 4. Relocatable 12B → 8-Candidate Scan (`sampScan12_ct`, `+0x030..+0x0b0`) -/

private theorem bv32_eq_ofNat_toNat (x : BitVec 32) : x = BitVec.ofNat 32 x.toNat :=
  BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.isLt])

private theorem h12_lt (x : BitVec 32) : (x &&& 0xfff#32).toNat < 4096 := by
  rw [BitVec.toNat_and, show (0xfff#32).toNat = 2 ^ 12 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (by decide)

private theorem callChk_ct {auxBase roBase : BitVec 32} (off : Nat) (imm : Int64)
    {accC : List Nat} {cand : Nat} {rfC : RegFile 32} {stkC ro : List (BitVec 32)}
    {dmC : Mem 32} {csrs : CsrFile 32} {R : Mem 32 → Prop} {trC : LeakTrace 32}
    {post : MachineStateCT 32 → Prop}
    (halAux : auxBase.toNat % 4 = 0) (hfitAux : auxBase.toNat + 220 ≤ 0x1000)
    (hoff : off < 220) (hmod4 : off % 4 = 0)
    (hdec : fetchAtOff sampNttImg off = some (4, ⟨.JAL .x26 (.int64 imm)⟩))
    (htgt : auxBase + BitVec.ofNat 32 off + imm.toBitVec.setWidth 32 = auxBase + 0x0c8#32)
    (hclt : cand < 4096) (hpC : HasSampledPrefix stkC accC)
    (hs1C : rfC.get .s1 = BitVec.ofNat 32 (mlkemN - accC.length))
    (ha2C : rfC.get .a2 = kStkBase + BitVec.ofNat 32 (2 * (230 + accC.length)))
    (ha3C : rfC.get .a3 = BitVec.ofNat 32 cand) (ha4C : rfC.get .a4 = BitVec.ofNat 32 mlkemQ)
    (hdmC : dmC =⋆ Eq (words32Mem kStkBase stkC) ⋆ Eq (words32Mem roBase ro) ⋆ R)
    (hk : ∀ rf' stk' dm' Δ,
      AuxCoreLeakOk auxBase Δ →
      (hp' : HasSampledPrefix stk' (sampChkStep accC cand)) →
      rf'.get .s1 = BitVec.ofNat 32 (mlkemN - (sampChkStep accC cand).length) →
      rf'.get .a2 = kStkBase + BitVec.ofNat 32 (2 * (230 + (sampChkStep accC cand).length)) →
      (∀ r : Reg, r ≠ .a2 → r ≠ .s1 → r ≠ .x26 → rf'.get r = rfC.get r) →
      (∀ i (hi : i < 244), (i < 115 ∨ 243 ≤ i) →
        stk'[i]'(by rw [hp'.stkLen]; exact hi) = stkC[i]'(by rw [hpC.stkLen]; exact hi)) →
      (dm' =⋆ Eq (words32Mem kStkBase stk') ⋆ Eq (words32Mem roBase ro) ⋆ R) →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x sampNttImg auxBase) post
        ⟨⟨{ regs := rf', dmem := dm', csrs := csrs },
          pcOf32 (auxBase + BitVec.ofNat 32 (off + 4))⟩, trC ++ Δ⟩) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x sampNttImg auxBase) post
      ⟨⟨{ regs := rfC, dmem := dmC, csrs := csrs },
        pcOf32 (auxBase + BitVec.ofNat 32 off)⟩, trC⟩ := by
  have hsz := sampNttImg_size
  have hret : (auxBase + BitVec.ofNat 32 off + 4#32).toNat % 2 = 0 := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact even_add_const auxBase (off + 4) halAux (by omega) (by omega)
  refine stepReloc_jal halAux (by rw [hsz]; exact hfitAux) (by rw [hsz]; exact hoff) hdec
    (by rw [htgt]; exact even_add_const auxBase 0x0c8 halAux (by omega) (by decide)) ?_
  rw [htgt]
  have hretEq : ((rfC.set .x26 (auxBase + BitVec.ofNat 32 off + 4#32)).get .x26 &&& ~~~1#32) =
      auxBase + BitVec.ofNat 32 (off + 4) := by
    rw [RegFile.get_set_same _ (by decide), even_and_not1 _ hret, BitVec.add_assoc,
      ← BitVec.ofNat_add]
  refine sampChk_ct halAux hfitAux hclt hpC
    (by rw [RegFile.get_set_of_ne _ (by decide)]; exact hs1C)
    (by rw [RegFile.get_set_of_ne _ (by decide)]; exact ha2C)
    (by rw [RegFile.get_set_of_ne _ (by decide)]; exact ha3C)
    (by rw [RegFile.get_set_of_ne _ (by decide)]; exact ha4C)
    (by rw [hretEq]; exact even_add_const auxBase (off + 4) halAux (by omega) (by omega))
    hdmC fun rf' stk' dm' Δ hokΔ hp' hs1' ha2' hfr' hpres' hdm' => ?_
  rw [hretEq, List.append_assoc]
  have hokJ : AuxCoreLeakOk auxBase ([.fetch (auxBase + BitVec.ofNat 32 off) 4, .jump] ++ Δ) :=
    auxCoreLeakOk_cons_auxFetch (by omega) (by omega) (by omega)
      (auxCoreLeakOk_cons_other (by simp) (by simp) hokΔ)
  exact hk rf' stk' dm' _ hokJ hp' hs1' ha2'
    (fun r h2 h1 hx => (hfr' r h2 h1).trans (RegFile.get_set_of_ne rfC hx.symm _)) hpres' hdm'

private theorem evalAlu_srli_and {auxBase : BitVec 32} {off : Nat} {rs : Reg} (sh : Nat)
    {rf : RegFile 32} {v : BitVec 32} (hoff : off + 4 < 220) (hsh : sh < 32)
    (hfa : fetchAtOff sampNttImg off = some (4, ⟨.SRLI .a3 rs sh⟩))
    (hfb : fetchAtOff sampNttImg (off + 4) = some (4, ⟨.AND .a3 .a3 .x27⟩))
    (hrs : rf.get rs = v) (hx27 : rf.get .x27 = 0xfff#32) :
    evalAluBlock sampNttImg auxBase 2 off rf =
      some (off + 8, (rf.set .a3 (v >>> sh)).set .a3 ((v >>> sh) &&& 0xfff#32),
        [.fetch (auxBase + BitVec.ofNat 32 off) 4,
         .fetch (auxBase + BitVec.ofNat 32 (off + 4)) 4]) := by
  have ha3 : (rf.set .a3 (v >>> sh)).get .a3 = v >>> sh := RegFile.get_set_same rf (by decide) _
  have hx : (rf.set .a3 (v >>> sh)).get .x27 = 0xfff#32 :=
    (RegFile.get_set_of_ne rf (by decide) _).trans hx27
  simp only [evalAluBlock, sampNttImg_size, show off < 220 by omega, hoff, hsh, ↓reduceIte,
    hfa, hfb, stepFlatOp, hrs, ha3, hx, List.cons_append, List.nil_append, Nat.add_assoc]

private theorem evalAlu_nop_srli_and {auxBase : BitVec 32} {off : Nat} {rs : Reg} (sh : Nat)
    {rf : RegFile 32} {v : BitVec 32} (hoff : off + 8 < 220) (hsh : sh < 32)
    (hfa : fetchAtOff sampNttImg off = some (4, ⟨.ADDI .x0 .x0 (.int64 0)⟩))
    (hfb : fetchAtOff sampNttImg (off + 4) = some (4, ⟨.SRLI .a3 rs sh⟩))
    (hfc : fetchAtOff sampNttImg (off + 8) = some (4, ⟨.AND .a3 .a3 .x27⟩))
    (hrs : rf.get rs = v) (hx27 : rf.get .x27 = 0xfff#32) :
    evalAluBlock sampNttImg auxBase 3 off rf =
      some (off + 12, (rf.set .a3 (v >>> sh)).set .a3 ((v >>> sh) &&& 0xfff#32),
        [.fetch (auxBase + BitVec.ofNat 32 off) 4,
         .fetch (auxBase + BitVec.ofNat 32 (off + 4)) 4,
         .fetch (auxBase + BitVec.ofNat 32 (off + 8)) 4]) := by
  have ha3 : (rf.set .a3 (v >>> sh)).get .a3 = v >>> sh := RegFile.get_set_same rf (by decide) _
  have hx : (rf.set .a3 (v >>> sh)).get .x27 = 0xfff#32 :=
    (RegFile.get_set_of_ne rf (by decide) _).trans hx27
  simp only [evalAluBlock, sampNttImg_size, show off < 220 by omega,
    show off + 4 < 220 by omega, hoff, hsh, ↓reduceIte, hfa, hfb, hfc, stepFlatOp,
    RegFile.set_x0, hrs, ha3, hx, List.cons_append, List.nil_append, Nat.add_assoc]

private theorem sampScan12_lo4_ct {auxBase roBase : BitVec 32} {acc : List Nat}
    {w0 w1 : BitVec 32} {rf : RegFile 32} {stk ro : List (BitVec 32)}
    {dm : Mem 32} {csrs : CsrFile 32} {R : Mem 32 → Prop} {tr : LeakTrace 32}
    {post : MachineStateCT 32 → Prop}
    (halAux : auxBase.toNat % 4 = 0) (hfitAux : auxBase.toNat + 220 ≤ 0x1000)
    (hp : HasSampledPrefix stk acc)
    (ht0 : rf.get .t0 = w0) (ht1 : rf.get .t1 = w1)
    (hs1 : rf.get .s1 = BitVec.ofNat 32 (mlkemN - acc.length))
    (ha2 : rf.get .a2 = kStkBase + BitVec.ofNat 32 (2 * (230 + acc.length)))
    (ha3 : rf.get .a3 = w0 &&& 0xfff#32)
    (ha4 : rf.get .a4 = BitVec.ofNat 32 mlkemQ) (hx27 : rf.get .x27 = 0xfff#32)
    (hmem : dm =⋆ Eq (words32Mem kStkBase stk) ⋆ Eq (words32Mem roBase ro) ⋆ R)
    (hcont : ∀ rf' stk' dm' Δ,
      let acc4 := scanCands acc
        [(w0 &&& 0xfff#32).toNat, ((w0 >>> 12) &&& 0xfff#32).toNat,
         ((w0 >>> 24) ||| ((w1 &&& 0xf#32) <<< 8)).toNat, ((w1 >>> 4) &&& 0xfff#32).toNat]
      AuxCoreLeakOk auxBase Δ →
      (hp' : HasSampledPrefix stk' acc4) →
      rf'.get .s1 = BitVec.ofNat 32 (mlkemN - acc4.length) →
      rf'.get .a2 = kStkBase + BitVec.ofNat 32 (2 * (230 + acc4.length)) →
      (∀ r : Reg, r ≠ .a2 → r ≠ .s1 → r ≠ .a3 → r ≠ .a5 → r ≠ .x26 → rf'.get r = rf.get r) →
      (∀ i (hi : i < 244), (i < 115 ∨ 243 ≤ i) →
        stk'[i]'(by rw [hp'.stkLen]; exact hi) = stk[i]'(by rw [hp.stkLen]; exact hi)) →
      (dm' =⋆ Eq (words32Mem kStkBase stk') ⋆ Eq (words32Mem roBase ro) ⋆ R) →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x sampNttImg auxBase) post
        ⟨⟨{ regs := rf', dmem := dm', csrs := csrs }, pcOf32 (auxBase + 0x74#32)⟩, tr ++ Δ⟩) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x sampNttImg auxBase) post
      ⟨⟨{ regs := rf, dmem := dm, csrs := csrs }, pcOf32 (auxBase + 0x44#32)⟩, tr⟩ := by
  have hsz := sampNttImg_size
  have hcand2 : ((w0 >>> 24) ||| ((w1 &&& 0xf#32) <<< 8)).toNat < 4096 := by
    have h24 : (w0 >>> 24).toNat < 256 := by
      have := w0.isLt; simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega
    have h4 : (w1 &&& 0xf#32).toNat < 16 := by
      rw [BitVec.toNat_and, show (0xf#32).toNat = 2 ^ 4 - 1 by decide,
        Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_lt _ (by decide)
    have hs8 : ((w1 &&& 0xf#32) <<< 8).toNat < 4096 := by
      simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
      rw [Nat.mod_eq_of_lt (by omega : (w1 &&& 0xf#32).toNat * 2 ^ 8 < 2 ^ 32)]; omega
    rw [BitVec.toNat_or]
    exact Nat.or_lt_two_pow (n := 12) (by omega) (by omega)
  have hokF : ∀ off sz (tl : LeakTrace 32), off < 360 → off % 2 = 0 →
      (off % 4 = 2 →
        ((sharedAuxWords.getD (off / 4) 0#32).extractLsb' 0 16).extractLsb' 0 2 ≠ 3#2) →
      AuxCoreLeakOk auxBase tl →
      AuxCoreLeakOk auxBase (.fetch (auxBase + BitVec.ofNat 32 off) sz :: tl) :=
    fun _ _ _ h1 h2 h3 h4 => auxCoreLeakOk_cons_auxFetch h1 h2 h3 h4
  -- Cand 0 (`+0x44`)
  refine callChk_ct 0x44 132 halAux hfitAux (by decide) (by decide)
    (fetchAtOff_sampNtt (k := 0x22) (by simp [sampNttTable])) (by rw [BitVec.add_assoc]; rfl)
    (h12_lt w0) hp hs1 ha2 (ha3.trans (bv32_eq_ofNat_toNat _)) ha4 hmem
    fun rf1 stk1 dm1 Δ1 hok1 hp1 hs1_1 ha2_1 hfr1 hpr1 hdm1 => ?_
  -- Cand 1 (`+0x48..+0x54`)
  have hE1 := evalAlu_srli_and (auxBase := auxBase) (off := 0x48) 12 (by decide) (by decide)
    (fetchAtOff_sampNtt (k := 0x24) (by simp [sampNttTable]))
    (fetchAtOff_sampNtt (k := 0x26) (by simp [sampNttTable]))
    ((hfr1 .t0 (by decide) (by decide) (by decide)).trans ht0)
    ((hfr1 .x27 (by decide) (by decide) (by decide)).trans hx27)
  refine evalAluBlock_sound halAux (by rw [hsz]; exact hfitAux) hE1 ?_
  refine callChk_ct 0x50 120 halAux hfitAux (by decide) (by decide)
    (fetchAtOff_sampNtt (k := 0x28) (by simp [sampNttTable])) (by rw [BitVec.add_assoc]; rfl)
    (h12_lt _) hp1
    (by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide)]; exact hs1_1)
    (by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide)]; exact ha2_1)
    (by rw [RegFile.get_set_same _ (by decide)]; exact bv32_eq_ofNat_toNat _)
    (by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        hfr1 .a4 (by decide) (by decide) (by decide)]; exact ha4)
    hdm1 fun rf2 stk2 dm2 Δ2 hok2 hp2 hs1_2 ha2_2 hfr2 hpr2 hdm2 => ?_
  have hfr2_k : ∀ r : Reg, r ≠ .a2 → r ≠ .s1 → r ≠ .a3 → r ≠ .x26 → rf2.get r = rf.get r :=
    fun r h2 h1 h3 hx => by
      rw [hfr2 r h2 h1 hx, RegFile.get_set_of_ne _ h3.symm, RegFile.get_set_of_ne _ h3.symm]
      exact hfr1 r h2 h1 hx
  -- Cand 2 (`+0x54..+0x68`)
  let rf2a := (((rf2.set .a3 (w0 >>> 24)).set .a5 (w1 &&& 0xf#32)).set .a5
    ((w1 &&& 0xf#32) <<< 8)).set .a3 ((w0 >>> 24) ||| ((w1 &&& 0xf#32) <<< 8))
  have hE2 : evalAluBlock sampNttImg auxBase 5 0x54 rf2 =
      some (0x64, rf2a,
        [.fetch (auxBase + 0x54#32) 4, .fetch (auxBase + 0x58#32) 4,
         .fetch (auxBase + 0x5c#32) 4, .fetch (auxBase + 0x60#32) 2,
         .fetch (auxBase + 0x62#32) 2]) := by
    have hfa : fetchAtOff sampNttImg 0x54 = some (4, ⟨.ADDI .x0 .x0 (.int64 0)⟩) :=
      fetchAtOff_sampNtt_at 25 (by decide)
    have hfb : fetchAtOff sampNttImg 0x58 = some (4, ⟨.SRLI .a3 .t0 24⟩) :=
      fetchAtOff_sampNtt_at 26 (by decide)
    have hfc : fetchAtOff sampNttImg 0x5c = some (4, ⟨.ANDI .a5 .t1 (.int64 15)⟩) :=
      fetchAtOff_sampNtt_at 27 (by decide)
    have hfd : fetchAtOff sampNttImg 0x60 = some (2, ⟨.SLLI .a5 .a5 8⟩) :=
      fetchAtOff_sampNtt_at 28 (by decide)
    have hfe : fetchAtOff sampNttImg 0x62 = some (2, ⟨.OR .a3 .a3 .a5⟩) :=
      fetchAtOff_sampNtt_at 29 (by decide)
    have hi15 : (15 : Int64).toBitVec.setWidth 32 = 0xf#32 := by decide
    have ht0_2 : rf2.get .t0 = w0 :=
      (hfr2_k .t0 (by decide) (by decide) (by decide) (by decide)).trans ht0
    have ht1_2 : rf2.get .t1 = w1 :=
      (hfr2_k .t1 (by decide) (by decide) (by decide) (by decide)).trans ht1
    let r1 := rf2.set .a3 (w0 >>> 24)
    let r2 := r1.set .a5 (w1 &&& 0xf#32)
    let r3 := r2.set .a5 ((w1 &&& 0xf#32) <<< 8)
    have hr1t1 : r1.get .t1 = w1 := (RegFile.get_set_of_ne rf2 (by decide) _).trans ht1_2
    have hr2a5 : r2.get .a5 = w1 &&& 0xf#32 := RegFile.get_set_same r1 (by decide) _
    have hr3a3 : r3.get .a3 = w0 >>> 24 := by
      dsimp only [r3, r2, r1]
      rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_same _ (by decide)]
    have hr3a5 : r3.get .a5 = (w1 &&& 0xf#32) <<< 8 := RegFile.get_set_same r2 (by decide) _
    simp only [evalAluBlock, hsz, show (0x54 : Nat) < 220 by decide,
      show (0x54 + 4 : Nat) < 220 by decide, show (0x54 + 4 + 4 : Nat) < 220 by decide,
      show (0x54 + 4 + 4 + 4 : Nat) < 220 by decide,
      show (0x54 + 4 + 4 + 4 + 2 : Nat) < 220 by decide,
      show (24 : Nat) < 32 by decide, show (8 : Nat) < 32 by decide,
      ↓reduceIte, hfa, hfb, hfc, hfd, hfe,
      stepFlatOp, ConstExpr.interp!, hi15, RegFile.set_x0, ht0_2,
      show rf2.set .a3 (w0 >>> 24) = r1 from rfl, hr1t1,
      show r1.set .a5 (w1 &&& 0xf#32) = r2 from rfl, hr2a5,
      show r2.set .a5 ((w1 &&& 0xf#32) <<< 8) = r3 from rfl, hr3a3, hr3a5,
      List.cons_append, List.nil_append, rf2a]
  refine evalAluBlock_sound halAux (by rw [hsz]; exact hfitAux) hE2 ?_
  refine callChk_ct 0x64 100 halAux hfitAux (by decide) (by decide)
    (fetchAtOff_sampNtt (k := 0x32) (by simp [sampNttTable])) (by rw [BitVec.add_assoc]; rfl)
    hcand2 hp2
    (by dsimp only [rf2a]
        rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide)]; exact hs1_2)
    (by dsimp only [rf2a]
        rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide)]; exact ha2_2)
    (by dsimp only [rf2a]; rw [RegFile.get_set_same _ (by decide)]; exact bv32_eq_ofNat_toNat _)
    (by dsimp only [rf2a]
        rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
          hfr2_k .a4 (by decide) (by decide) (by decide) (by decide)]; exact ha4)
    hdm2 fun rf3 stk3 dm3 Δ3 hok3 hp3 hs1_3 ha2_3 hfr3 hpr3 hdm3 => ?_
  have hfr3_k : ∀ r : Reg, r ≠ .a2 → r ≠ .s1 → r ≠ .a3 → r ≠ .a5 → r ≠ .x26 →
      rf3.get r = rf.get r := fun r h2 h1 h3 h5 hx => by
    rw [hfr3 r h2 h1 hx]; dsimp only [rf2a]
    rw [RegFile.get_set_of_ne _ h3.symm, RegFile.get_set_of_ne _ h5.symm,
      RegFile.get_set_of_ne _ h5.symm, RegFile.get_set_of_ne _ h3.symm]
    exact hfr2_k r h2 h1 h3 hx
  -- Cand 3 (`+0x68..+0x74`)
  have hE3 := evalAlu_srli_and (auxBase := auxBase) (off := 0x68) 4 (by decide) (by decide)
    (fetchAtOff_sampNtt (k := 0x34) (by simp [sampNttTable]))
    (fetchAtOff_sampNtt (k := 0x36) (by simp [sampNttTable]))
    ((hfr3_k .t1 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ht1)
    ((hfr3_k .x27 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx27)
  refine evalAluBlock_sound halAux (by rw [hsz]; exact hfitAux) hE3 ?_
  refine callChk_ct 0x70 88 halAux hfitAux (by decide) (by decide)
    (fetchAtOff_sampNtt (k := 0x38) (by simp [sampNttTable])) (by rw [BitVec.add_assoc]; rfl)
    (h12_lt _) hp3
    (by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide)]; exact hs1_3)
    (by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide)]; exact ha2_3)
    (by rw [RegFile.get_set_same _ (by decide)]; exact bv32_eq_ofNat_toNat _)
    (by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        hfr3_k .a4 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact ha4)
    hdm3 fun rf4 stk4 dm4 Δ4 hok4 hp4 hs1_4 ha2_4 hfr4 hpr4 hdm4 => ?_
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  refine hcont rf4 stk4 dm4 _ ?_ hp4 hs1_4 ha2_4
    (fun r h2 h1 h3 h5 hx => by
      rw [hfr4 r h2 h1 hx, RegFile.get_set_of_ne _ h3.symm, RegFile.get_set_of_ne _ h3.symm]
      exact hfr3_k r h2 h1 h3 h5 hx)
    (fun i hi hout => (hpr4 i hi hout).trans <| (hpr3 i hi hout).trans <|
      (hpr2 i hi hout).trans (hpr1 i hi hout)) hdm4
  exact auxCoreLeakOk_append hok1 <|
    hokF 0x48 4 _ (by decide) (by decide) (by decide) <|
    hokF 0x4c 4 _ (by decide) (by decide) (by decide) <|
    auxCoreLeakOk_append hok2 <|
    hokF 0x54 4 _ (by decide) (by decide) (by decide) <|
    hokF 0x58 4 _ (by decide) (by decide) (by decide) <|
    hokF 0x5c 4 _ (by decide) (by decide) (by decide) <|
    hokF 0x60 2 _ (by decide) (by decide) (by decide) <|
    hokF 0x62 2 _ (by decide) (by decide) (by decide) <|
    auxCoreLeakOk_append hok3 <|
    hokF 0x68 4 _ (by decide) (by decide) (by decide) <|
    hokF 0x6c 4 _ (by decide) (by decide) (by decide) hok4

private theorem sampScan12_hi4_ct {auxBase roBase : BitVec 32} {acc : List Nat}
    {w1 w2 : BitVec 32} {rf : RegFile 32} {stk ro : List (BitVec 32)}
    {dm : Mem 32} {csrs : CsrFile 32} {R : Mem 32 → Prop} {tr : LeakTrace 32}
    {post : MachineStateCT 32 → Prop}
    (halAux : auxBase.toNat % 4 = 0) (hfitAux : auxBase.toNat + 220 ≤ 0x1000)
    (hp : HasSampledPrefix stk acc)
    (ht1 : rf.get .t1 = w1) (ht2 : rf.get .t2 = w2)
    (hs1 : rf.get .s1 = BitVec.ofNat 32 (mlkemN - acc.length))
    (ha2 : rf.get .a2 = kStkBase + BitVec.ofNat 32 (2 * (230 + acc.length)))
    (ha4 : rf.get .a4 = BitVec.ofNat 32 mlkemQ) (hx27 : rf.get .x27 = 0xfff#32)
    (hmem : dm =⋆ Eq (words32Mem kStkBase stk) ⋆ Eq (words32Mem roBase ro) ⋆ R)
    (hcont : ∀ rf' stk' dm' Δ,
      let acc4 := scanCands acc
        [((w1 >>> 16) &&& 0xfff#32).toNat, ((w1 >>> 28) ||| ((w2 &&& 0xff#32) <<< 4)).toNat,
         ((w2 >>> 8) &&& 0xfff#32).toNat, ((w2 >>> 16) >>> 4).toNat]
      AuxCoreLeakOk auxBase Δ →
      (hp' : HasSampledPrefix stk' acc4) →
      rf'.get .s1 = BitVec.ofNat 32 (mlkemN - acc4.length) →
      rf'.get .a2 = kStkBase + BitVec.ofNat 32 (2 * (230 + acc4.length)) →
      (∀ r : Reg, r ≠ .a2 → r ≠ .s1 → r ≠ .a3 → r ≠ .a5 → r ≠ .x26 → rf'.get r = rf.get r) →
      (∀ i (hi : i < 244), (i < 115 ∨ 243 ≤ i) →
        stk'[i]'(by rw [hp'.stkLen]; exact hi) = stk[i]'(by rw [hp.stkLen]; exact hi)) →
      (dm' =⋆ Eq (words32Mem kStkBase stk') ⋆ Eq (words32Mem roBase ro) ⋆ R) →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x sampNttImg auxBase) post
        ⟨⟨{ regs := rf', dmem := dm', csrs := csrs }, pcOf32 (auxBase + 0xb0#32)⟩, tr ++ Δ⟩) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x sampNttImg auxBase) post
      ⟨⟨{ regs := rf, dmem := dm, csrs := csrs }, pcOf32 (auxBase + 0x74#32)⟩, tr⟩ := by
  have hsz := sampNttImg_size
  have hcand5 : ((w1 >>> 28) ||| ((w2 &&& 0xff#32) <<< 4)).toNat < 4096 := by
    have h28 : (w1 >>> 28).toNat < 16 := by
      have := w1.isLt; simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega
    have h8 : (w2 &&& 0xff#32).toNat < 256 := by
      rw [BitVec.toNat_and, show (0xff#32).toNat = 2 ^ 8 - 1 by decide,
        Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_lt _ (by decide)
    have hs4 : ((w2 &&& 0xff#32) <<< 4).toNat < 4096 := by
      simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
      rw [Nat.mod_eq_of_lt (by omega : (w2 &&& 0xff#32).toNat * 2 ^ 4 < 2 ^ 32)]; omega
    rw [BitVec.toNat_or]
    exact Nat.or_lt_two_pow (n := 12) (by omega) (by omega)
  have hcand7 : ((w2 >>> 16) >>> 4).toNat < 4096 := by
    have := w2.isLt; simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega
  have hokF : ∀ off sz (tl : LeakTrace 32), off < 360 → off % 2 = 0 →
      (off % 4 = 2 →
        ((sharedAuxWords.getD (off / 4) 0#32).extractLsb' 0 16).extractLsb' 0 2 ≠ 3#2) →
      AuxCoreLeakOk auxBase tl →
      AuxCoreLeakOk auxBase (.fetch (auxBase + BitVec.ofNat 32 off) sz :: tl) :=
    fun _ _ _ h1 h2 h3 h4 => auxCoreLeakOk_cons_auxFetch h1 h2 h3 h4
  -- Cand 4 (`+0x74..+0x84`)
  have hE4 := evalAlu_nop_srli_and (auxBase := auxBase) (off := 0x74) 16 (by decide) (by decide)
    (fetchAtOff_sampNtt (k := 0x3a) (by simp [sampNttTable]))
    (fetchAtOff_sampNtt (k := 0x3c) (by simp [sampNttTable]))
    (fetchAtOff_sampNtt (k := 0x3e) (by simp [sampNttTable])) ht1 hx27
  refine evalAluBlock_sound halAux (by rw [hsz]; exact hfitAux) hE4 ?_
  refine callChk_ct 0x80 72 halAux hfitAux (by decide) (by decide)
    (fetchAtOff_sampNtt (k := 0x40) (by simp [sampNttTable])) (by rw [BitVec.add_assoc]; rfl)
    (h12_lt _) hp
    (by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide)]; exact hs1)
    (by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide)]; exact ha2)
    (by rw [RegFile.get_set_same _ (by decide)]; exact bv32_eq_ofNat_toNat _)
    (by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide)]; exact ha4)
    hmem fun rf5 stk5 dm5 Δ5 hok5 hp5 hs1_5 ha2_5 hfr5 hpr5 hdm5 => ?_
  have hfr5_k : ∀ r : Reg, r ≠ .a2 → r ≠ .s1 → r ≠ .a3 → r ≠ .x26 → rf5.get r = rf.get r :=
    fun r h2 h1 h3 hx => by
      rw [hfr5 r h2 h1 hx, RegFile.get_set_of_ne _ h3.symm, RegFile.get_set_of_ne _ h3.symm]
  -- Cand 5 (`+0x84..+0x94`)
  let rf5a := (((rf5.set .a3 (w1 >>> 28)).set .a5 (w2 &&& 0xff#32)).set .a5
    ((w2 &&& 0xff#32) <<< 4)).set .a3 ((w1 >>> 28) ||| ((w2 &&& 0xff#32) <<< 4))
  have hE5 : evalAluBlock sampNttImg auxBase 4 0x84 rf5 =
      some (0x90, rf5a,
        [.fetch (auxBase + 0x84#32) 4, .fetch (auxBase + 0x88#32) 4,
         .fetch (auxBase + 0x8c#32) 2, .fetch (auxBase + 0x8e#32) 2]) := by
    have hfa : fetchAtOff sampNttImg 0x84 = some (4, ⟨.SRLI .a3 .t1 28⟩) :=
      fetchAtOff_sampNtt_at 38 (by decide)
    have hfb : fetchAtOff sampNttImg 0x88 = some (4, ⟨.ANDI .a5 .t2 (.int64 255)⟩) :=
      fetchAtOff_sampNtt_at 39 (by decide)
    have hfc : fetchAtOff sampNttImg 0x8c = some (2, ⟨.SLLI .a5 .a5 4⟩) :=
      fetchAtOff_sampNtt_at 40 (by decide)
    have hfd : fetchAtOff sampNttImg 0x8e = some (2, ⟨.OR .a3 .a3 .a5⟩) :=
      fetchAtOff_sampNtt_at 41 (by decide)
    have hi255 : (255 : Int64).toBitVec.setWidth 32 = 0xff#32 := by decide
    have ht1_5 : rf5.get .t1 = w1 :=
      (hfr5_k .t1 (by decide) (by decide) (by decide) (by decide)).trans ht1
    have ht2_5 : rf5.get .t2 = w2 :=
      (hfr5_k .t2 (by decide) (by decide) (by decide) (by decide)).trans ht2
    let r1 := rf5.set .a3 (w1 >>> 28)
    let r2 := r1.set .a5 (w2 &&& 0xff#32)
    let r3 := r2.set .a5 ((w2 &&& 0xff#32) <<< 4)
    have hr1t2 : r1.get .t2 = w2 := (RegFile.get_set_of_ne rf5 (by decide) _).trans ht2_5
    have hr2a5 : r2.get .a5 = w2 &&& 0xff#32 := RegFile.get_set_same r1 (by decide) _
    have hr3a3 : r3.get .a3 = w1 >>> 28 := by
      dsimp only [r3, r2, r1]
      rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_same _ (by decide)]
    have hr3a5 : r3.get .a5 = (w2 &&& 0xff#32) <<< 4 := RegFile.get_set_same r2 (by decide) _
    simp only [evalAluBlock, hsz, show (0x84 : Nat) < 220 by decide,
      show (0x84 + 4 : Nat) < 220 by decide, show (0x84 + 4 + 4 : Nat) < 220 by decide,
      show (0x84 + 4 + 4 + 2 : Nat) < 220 by decide,
      show (28 : Nat) < 32 by decide, show (4 : Nat) < 32 by decide,
      ↓reduceIte, hfa, hfb, hfc, hfd,
      stepFlatOp, ConstExpr.interp!, hi255, ht1_5,
      show rf5.set .a3 (w1 >>> 28) = r1 from rfl, hr1t2,
      show r1.set .a5 (w2 &&& 0xff#32) = r2 from rfl, hr2a5,
      show r2.set .a5 ((w2 &&& 0xff#32) <<< 4) = r3 from rfl, hr3a3, hr3a5,
      List.cons_append, List.nil_append, rf5a]
  refine evalAluBlock_sound halAux (by rw [hsz]; exact hfitAux) hE5 ?_
  refine callChk_ct 0x90 56 halAux hfitAux (by decide) (by decide)
    (fetchAtOff_sampNtt (k := 0x48) (by simp [sampNttTable])) (by rw [BitVec.add_assoc]; rfl)
    hcand5 hp5
    (by dsimp only [rf5a]
        rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide)]; exact hs1_5)
    (by dsimp only [rf5a]
        rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide)]; exact ha2_5)
    (by dsimp only [rf5a]; rw [RegFile.get_set_same _ (by decide)]; exact bv32_eq_ofNat_toNat _)
    (by dsimp only [rf5a]
        rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
          hfr5_k .a4 (by decide) (by decide) (by decide) (by decide)]; exact ha4)
    hdm5 fun rf6 stk6 dm6 Δ6 hok6 hp6 hs1_6 ha2_6 hfr6 hpr6 hdm6 => ?_
  have hfr6_k : ∀ r : Reg, r ≠ .a2 → r ≠ .s1 → r ≠ .a3 → r ≠ .a5 → r ≠ .x26 →
      rf6.get r = rf.get r := fun r h2 h1 h3 h5 hx => by
    rw [hfr6 r h2 h1 hx]; dsimp only [rf5a]
    rw [RegFile.get_set_of_ne _ h3.symm, RegFile.get_set_of_ne _ h5.symm,
      RegFile.get_set_of_ne _ h5.symm, RegFile.get_set_of_ne _ h3.symm]
    exact hfr5_k r h2 h1 h3 hx
  -- Cand 6 (`+0x94..+0xa4`)
  have hE6 := evalAlu_nop_srli_and (auxBase := auxBase) (off := 0x94) 8 (by decide) (by decide)
    (fetchAtOff_sampNtt (k := 0x4a) (by simp [sampNttTable]))
    (fetchAtOff_sampNtt (k := 0x4c) (by simp [sampNttTable]))
    (fetchAtOff_sampNtt (k := 0x4e) (by simp [sampNttTable]))
    ((hfr6_k .t2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ht2)
    ((hfr6_k .x27 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx27)
  refine evalAluBlock_sound halAux (by rw [hsz]; exact hfitAux) hE6 ?_
  refine callChk_ct 0xa0 40 halAux hfitAux (by decide) (by decide)
    (fetchAtOff_sampNtt (k := 0x50) (by simp [sampNttTable])) (by rw [BitVec.add_assoc]; rfl)
    (h12_lt _) hp6
    (by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide)]; exact hs1_6)
    (by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide)]; exact ha2_6)
    (by rw [RegFile.get_set_same _ (by decide)]; exact bv32_eq_ofNat_toNat _)
    (by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        hfr6_k .a4 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact ha4)
    hdm6 fun rf7 stk7 dm7 Δ7 hok7 hp7 hs1_7 ha2_7 hfr7 hpr7 hdm7 => ?_
  have hfr7_k : ∀ r : Reg, r ≠ .a2 → r ≠ .s1 → r ≠ .a3 → r ≠ .a5 → r ≠ .x26 →
      rf7.get r = rf.get r := fun r h2 h1 h3 h5 hx => by
    rw [hfr7 r h2 h1 hx, RegFile.get_set_of_ne _ h3.symm, RegFile.get_set_of_ne _ h3.symm]
    exact hfr6_k r h2 h1 h3 h5 hx
  -- Cand 7 (`+0xa4..+0xb0`)
  let rf7a := (rf7.set .a3 (w2 >>> 16)).set .a3 ((w2 >>> 16) >>> 4)
  have hE7 : evalAluBlock sampNttImg auxBase 2 0xa4 rf7 =
      some (0xac, rf7a, [.fetch (auxBase + 0xa4#32) 4, .fetch (auxBase + 0xa8#32) 4]) := by
    have hfa : fetchAtOff sampNttImg 0xa4 = some (4, ⟨.SRLI .a3 .t2 16⟩) :=
      fetchAtOff_sampNtt_at 47 (by decide)
    have hfb : fetchAtOff sampNttImg 0xa8 = some (4, ⟨.SRLI .a3 .a3 4⟩) :=
      fetchAtOff_sampNtt_at 48 (by decide)
    have ht2_7 : rf7.get .t2 = w2 :=
      (hfr7_k .t2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ht2
    have hr1 : (rf7.set .a3 (w2 >>> 16)).get .a3 = w2 >>> 16 :=
      RegFile.get_set_same rf7 (by decide) _
    simp only [evalAluBlock, hsz, show (0xa4 : Nat) < 220 by decide,
      show (0xa4 + 4 : Nat) < 220 by decide,
      show (16 : Nat) < 32 by decide, show (4 : Nat) < 32 by decide,
      ↓reduceIte, hfa, hfb, stepFlatOp, ht2_7, hr1,
      List.cons_append, List.nil_append, rf7a]
  refine evalAluBlock_sound halAux (by rw [hsz]; exact hfitAux) hE7 ?_
  refine callChk_ct 0xac 28 halAux hfitAux (by decide) (by decide)
    (fetchAtOff_sampNtt (k := 0x56) (by simp [sampNttTable])) (by rw [BitVec.add_assoc]; rfl)
    hcand7 hp7
    (by dsimp only [rf7a]
        rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide)]; exact hs1_7)
    (by dsimp only [rf7a]
        rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide)]; exact ha2_7)
    (by dsimp only [rf7a]; rw [RegFile.get_set_same _ (by decide)]; exact bv32_eq_ofNat_toNat _)
    (by dsimp only [rf7a]
        rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
          hfr7_k .a4 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact ha4)
    hdm7 fun rf8 stk8 dm8 Δ8 hok8 hp8 hs1_8 ha2_8 hfr8 hpr8 hdm8 => ?_
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  refine hcont rf8 stk8 dm8 _ ?_ hp8 hs1_8 ha2_8
    (fun r h2 h1 h3 h5 hx => by
      rw [hfr8 r h2 h1 hx]; dsimp only [rf7a]
      rw [RegFile.get_set_of_ne _ h3.symm, RegFile.get_set_of_ne _ h3.symm]
      exact hfr7_k r h2 h1 h3 h5 hx)
    (fun i hi hout => (hpr8 i hi hout).trans <| (hpr7 i hi hout).trans <|
      (hpr6 i hi hout).trans (hpr5 i hi hout)) hdm8
  exact hokF 0x74 4 _ (by decide) (by decide) (by decide) <|
    hokF 0x78 4 _ (by decide) (by decide) (by decide) <|
    hokF 0x7c 4 _ (by decide) (by decide) (by decide) <|
    auxCoreLeakOk_append hok5 <|
    hokF 0x84 4 _ (by decide) (by decide) (by decide) <|
    hokF 0x88 4 _ (by decide) (by decide) (by decide) <|
    hokF 0x8c 2 _ (by decide) (by decide) (by decide) <|
    hokF 0x8e 2 _ (by decide) (by decide) (by decide) <|
    auxCoreLeakOk_append hok6 <|
    hokF 0x94 4 _ (by decide) (by decide) (by decide) <|
    hokF 0x98 4 _ (by decide) (by decide) (by decide) <|
    hokF 0x9c 4 _ (by decide) (by decide) (by decide) <|
    auxCoreLeakOk_append hok7 <|
    hokF 0xa4 4 _ (by decide) (by decide) (by decide) <|
    hokF 0xa8 4 _ (by decide) (by decide) (by decide) hok8

/-- **Relocatable 12-byte (3-word) → 8-candidate scan (`sampScan12_ct`, `+0x030..+0x0b0`):**
scans 3 words `(w0, w1, w2)` at `stk[inIdx .. inIdx + 2]` via 8 calls to `.Lsamp_chk`,
updating `acc` to exact `scanCands acc (cand12Words w0 w1 w2)`, with `AuxCoreLeakOk auxBase Δ`. -/
theorem sampScan12_ct {auxBase roBase : BitVec 32} {acc : List Nat} {inIdx : Nat}
    {rf : RegFile 32} {stk ro : List (BitVec 32)} {dm : Mem 32} {csrs : CsrFile 32}
    {R : Mem 32 → Prop} {tr : LeakTrace 32} {post : MachineStateCT 32 → Prop}
    (halAux : auxBase.toNat % 4 = 0) (hfitAux : auxBase.toNat + 220 ≤ 0x1000)
    (halRo : roBase.toNat % 4 = 0) (hfitRo : roBase.toNat + 4 * ro.length ≤ 0x1000)
    (hinLo : 60 ≤ inIdx) (hinHi : inIdx + 3 ≤ 66)
    (hp : HasSampledPrefix stk acc)
    (ha0 : rf.get .a0 = kStkBase + BitVec.ofNat 32 (4 * inIdx))
    (hs1 : rf.get .s1 = BitVec.ofNat 32 (mlkemN - acc.length))
    (ha2 : rf.get .a2 = kStkBase + BitVec.ofNat 32 (2 * (230 + acc.length)))
    (ha4 : rf.get .a4 = BitVec.ofNat 32 mlkemQ)
    (hx27 : rf.get .x27 = 0xfff#32)
    (hmem : dm =⋆ Eq (words32Mem kStkBase stk) ⋆ Eq (words32Mem roBase ro) ⋆ R)
    (hcont : ∀ rf' stk' dm' Δ,
      let w0 := stk[inIdx]'(by rw [hp.stkLen]; omega)
      let w1 := stk[inIdx + 1]'(by rw [hp.stkLen]; omega)
      let w2 := stk[inIdx + 2]'(by rw [hp.stkLen]; omega)
      let acc' := scanCands acc (cand12Words w0 w1 w2)
      AuxCoreLeakOk auxBase Δ →
      (hp' : HasSampledPrefix stk' acc') →
      rf'.get .a0 = kStkBase + BitVec.ofNat 32 (4 * (inIdx + 3)) →
      rf'.get .s1 = BitVec.ofNat 32 (mlkemN - acc'.length) →
      rf'.get .a2 = kStkBase + BitVec.ofNat 32 (2 * (230 + acc'.length)) →
      rf'.get .a4 = BitVec.ofNat 32 mlkemQ →
      rf'.get .x27 = 0xfff#32 →
      (∀ r : Reg, r ≠ .t0 → r ≠ .t1 → r ≠ .t2 → r ≠ .s1 → r ≠ .a0 → r ≠ .a2 → r ≠ .a3 →
        r ≠ .a5 → r ≠ .x26 → rf'.get r = rf.get r) →
      (∀ i (hi : i < 244), (i < 115 ∨ 243 ≤ i) →
        stk'[i]'(by rw [hp'.stkLen]; exact hi) = stk[i]'(by rw [hp.stkLen]; exact hi)) →
      (dm' =⋆ Eq (words32Mem kStkBase stk') ⋆ Eq (words32Mem roBase ro) ⋆ R) →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x sampNttImg auxBase) post
        ⟨⟨{ regs := rf', dmem := dm', csrs := csrs }, pcOf32 (auxBase + 0x0b0#32)⟩, tr ++ Δ⟩) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x sampNttImg auxBase) post
      ⟨⟨{ regs := rf, dmem := dm, csrs := csrs }, pcOf32 (auxBase + 0x030#32)⟩, tr⟩ := by
  have hsz := sampNttImg_size
  let w0 := stk[inIdx]'(by rw [hp.stkLen]; omega)
  let w1 := stk[inIdx + 1]'(by rw [hp.stkLen]; omega)
  let w2 := stk[inIdx + 2]'(by rw [hp.stkLen]; omega)
  have hfL0 : fetchAtOff sampNttImg 0x30 = some (4, ⟨.LW .t0 ⟨.a0, .int64 0⟩⟩) :=
    fetchAtOff_sampNtt_at 16 (by decide)
  have hfL1 : fetchAtOff sampNttImg 0x34 = some (4, ⟨.LW .t1 ⟨.a0, .int64 4⟩⟩) :=
    fetchAtOff_sampNtt_at 17 (by decide)
  have hfL2 : fetchAtOff sampNttImg 0x38 = some (4, ⟨.LW .t2 ⟨.a0, .int64 8⟩⟩) :=
    fetchAtOff_sampNtt_at 18 (by decide)
  have hfL3 : fetchAtOff sampNttImg 0x3c = some (4, ⟨.ADDI .a0 .a0 (.int64 12)⟩) :=
    fetchAtOff_sampNtt_at 19 (by decide)
  have hfL4 : fetchAtOff sampNttImg 0x40 = some (4, ⟨.AND .a3 .t0 .x27⟩) :=
    fetchAtOff_sampNtt_at 20 (by decide)
  let rf0 := ((((rf.set .t0 w0).set .t1 w1).set .t2 w2).set .a0
    (kStkBase + BitVec.ofNat 32 (4 * (inIdx + 3)))).set .a3 (w0 &&& 0xfff#32)
  let hHintL : Nat → Operation → FlatHint := fun k _ =>
    match k with | 0 => .stk inIdx | 1 => .stk (inIdx + 1) | 2 => .stk (inIdx + 2) | _ => .none
  let ΔL : LeakTrace 32 :=
    [.fetch (auxBase + 0x30#32) 4, .load (kStkBase + BitVec.ofNat 32 (4 * inIdx)) .W32,
     .fetch (auxBase + 0x34#32) 4, .load (kStkBase + BitVec.ofNat 32 (4 * (inIdx + 1))) .W32,
     .fetch (auxBase + 0x38#32) 4, .load (kStkBase + BitVec.ofNat 32 (4 * (inIdx + 2))) .W32,
     .fetch (auxBase + 0x3c#32) 4, .fetch (auxBase + 0x40#32) 4]
  have hLoadEval : evalAutoBlock sampNttImg auxBase kStkBase roBase hHintL 5 0 0x30
      rf stk ro = some (0x44, rf0, stk, ΔL) := by
    have hlen := hp.stkLen
    have hi0 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
    have hi4 : (4 : Int64).toBitVec.setWidth 32 = 4#32 := by decide
    have hi8 : (8 : Int64).toBitVec.setWidth 32 = 8#32 := by decide
    have hi12 : (12 : Int64).toBitVec.setWidth 32 = 12#32 := by decide
    have hA0 : rf.get .a0 + 0#32 = kStkBase + BitVec.ofNat 32 (4 * inIdx) := by
      rw [BitVec.add_zero, ha0]
    have hA1 : rf.get .a0 + 4#32 = kStkBase + BitVec.ofNat 32 (4 * (inIdx + 1)) := by
      rw [ha0, BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2
    have hA2 : rf.get .a0 + 8#32 = kStkBase + BitVec.ofNat 32 (4 * (inIdx + 2)) := by
      rw [ha0, BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2
    have hA3 : rf.get .a0 + 12#32 = kStkBase + BitVec.ofNat 32 (4 * (inIdx + 3)) := by
      rw [ha0, BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2
    have hlt0 : inIdx < stk.length := by omega
    have hlt1 : inIdx + 1 < stk.length := by omega
    have hlt2 : inIdx + 2 < stk.length := by omega
    let r1 := rf.set .t0 w0; let r2 := r1.set .t1 w1; let r3 := r2.set .t2 w2
    let r4 := r3.set .a0 (kStkBase + BitVec.ofNat 32 (4 * (inIdx + 3)))
    have hr1a0 : r1.get .a0 = rf.get .a0 := RegFile.get_set_of_ne rf (by decide) _
    have hr2a0 : r2.get .a0 = rf.get .a0 := (RegFile.get_set_of_ne r1 (by decide) _).trans hr1a0
    have hr3a0 : r3.get .a0 = rf.get .a0 := (RegFile.get_set_of_ne r2 (by decide) _).trans hr2a0
    have hr4t0 : r4.get .t0 = w0 := by
      dsimp only [r4, r3, r2, r1]
      rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)]
    have hr4x27 : r4.get .x27 = 0xfff#32 := by
      dsimp only [r4, r3, r2, r1]
      rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide)]; exact hx27
    simp only [evalAutoBlock, hsz, show (0x30 : Nat) < 220 by decide,
      show (0x30 + 4 : Nat) < 220 by decide, show (0x30 + 4 + 4 : Nat) < 220 by decide,
      show (0x30 + 4 + 4 + 4 : Nat) < 220 by decide,
      show (0x30 + 4 + 4 + 4 + 4 : Nat) < 220 by decide, hfL0, hfL1, hfL2, hfL3, hfL4,
      stepFlatOp, hHintL, MemExpr.eval, ConstExpr.interp!, hi0, hi4, hi8, hi12,
      hlt0, hlt1, hlt2, ↓reduceDIte, ↓reduceIte,
      show rf.set .t0 w0 = r1 from rfl, hr1a0,
      show r1.set .t1 w1 = r2 from rfl, hr2a0,
      show r2.set .t2 w2 = r3 from rfl, hr3a0,
      show r3.set .a0 (kStkBase + BitVec.ofNat 32 (4 * (inIdx + 3))) = r4 from rfl,
      hr4t0, hr4x27, hA0, hA1, hA2, hA3, beq_self_eq_true, List.cons_append, List.nil_append,
      rf0, w0, w1, w2, ΔL]
  have hokL : AuxCoreLeakOk auxBase ΔL :=
    auxCoreLeakOk_cons_auxFetch (by decide) (by decide) (by decide) <|
      auxCoreLeakOk_cons_other (by simp) (by simp) <|
      auxCoreLeakOk_cons_auxFetch (by decide) (by decide) (by decide) <|
      auxCoreLeakOk_cons_other (by simp) (by simp) <|
      auxCoreLeakOk_cons_auxFetch (by decide) (by decide) (by decide) <|
      auxCoreLeakOk_cons_other (by simp) (by simp) <|
      auxCoreLeakOk_cons_auxFetch (by decide) (by decide) (by decide) <|
      auxCoreLeakOk_cons_auxFetch (by decide) (by decide) (by decide) (auxCoreLeakOk_nil auxBase)
  refine evalAutoBlock_sound halAux (by rw [hsz]; exact hfitAux) (by decide)
    (by rw [hp.stkLen]; decide) halRo hfitRo hmem hLoadEval fun dm0 hdm0 => ?_
  have hrf0_keep : ∀ r : Reg, r ≠ .t0 → r ≠ .t1 → r ≠ .t2 → r ≠ .a0 → r ≠ .a3 →
      rf0.get r = rf.get r := fun r ht0 ht1 ht2 ha0' ha3' => by
    dsimp only [rf0]
    rw [RegFile.get_set_of_ne _ ha3'.symm, RegFile.get_set_of_ne _ ha0'.symm,
      RegFile.get_set_of_ne _ ht2.symm, RegFile.get_set_of_ne _ ht1.symm,
      RegFile.get_set_of_ne _ ht0.symm]
  refine sampScan12_lo4_ct (w0 := w0) (w1 := w1) halAux hfitAux hp
    (by dsimp only [rf0]; rw [RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)])
    (by dsimp only [rf0]; rw [RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_same _ (by decide)])
    ((hrf0_keep .s1 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs1)
    ((hrf0_keep .a2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ha2)
    (RegFile.get_set_same _ (by decide) _)
    ((hrf0_keep .a4 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ha4)
    ((hrf0_keep .x27 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx27)
    hdm0 fun rf4 stk4 dm4 Δ4 hok4 hp4 hs1_4 ha2_4 hfr4 hpr4 hdm4 => ?_
  refine sampScan12_hi4_ct (w1 := w1) (w2 := w2) halAux hfitAux hp4
    (by rw [hfr4 .t1 (by decide) (by decide) (by decide) (by decide) (by decide)]; dsimp only [rf0]
        rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)])
    (by rw [hfr4 .t2 (by decide) (by decide) (by decide) (by decide) (by decide)]; dsimp only [rf0]
        rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_same _ (by decide)])
    hs1_4 ha2_4
    (by rw [hfr4 .a4 (by decide) (by decide) (by decide) (by decide) (by decide),
        hrf0_keep .a4 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact ha4)
    (by rw [hfr4 .x27 (by decide) (by decide) (by decide) (by decide) (by decide),
        hrf0_keep .x27 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hx27)
    hdm4 fun rf8 stk8 dm8 Δ8 hok8 hp8 hs1_8 ha2_8 hfr8 hpr8 hdm8 => ?_
  have hcandEq : scanCands (scanCands acc
      [(w0 &&& 0xfff#32).toNat, ((w0 >>> 12) &&& 0xfff#32).toNat,
       ((w0 >>> 24) ||| ((w1 &&& 0xf#32) <<< 8)).toNat, ((w1 >>> 4) &&& 0xfff#32).toNat])
      [((w1 >>> 16) &&& 0xfff#32).toNat, ((w1 >>> 28) ||| ((w2 &&& 0xff#32) <<< 4)).toNat,
       ((w2 >>> 8) &&& 0xfff#32).toNat, ((w2 >>> 16) >>> 4).toNat] =
      scanCands acc (cand12Words w0 w1 w2) := by
    simp only [cand12Words, scanCands, List.foldl_cons, List.foldl_nil]
  rw [List.append_assoc, List.append_assoc]
  rw [hcandEq] at hp8 hs1_8 ha2_8
  exact hcont rf8 stk8 dm8 (ΔL ++ (Δ4 ++ Δ8))
    (auxCoreLeakOk_append hokL (auxCoreLeakOk_append hok4 hok8)) hp8
    (by rw [hfr8 .a0 (by decide) (by decide) (by decide) (by decide) (by decide),
        hfr4 .a0 (by decide) (by decide) (by decide) (by decide) (by decide)]
        dsimp only [rf0]
        rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)])
    hs1_8 ha2_8
    (by rw [hfr8 .a4 (by decide) (by decide) (by decide) (by decide) (by decide),
        hfr4 .a4 (by decide) (by decide) (by decide) (by decide) (by decide),
        hrf0_keep .a4 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact ha4)
    (by rw [hfr8 .x27 (by decide) (by decide) (by decide) (by decide) (by decide),
        hfr4 .x27 (by decide) (by decide) (by decide) (by decide) (by decide),
        hrf0_keep .x27 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hx27)
    (fun r ht0 ht1 ht2 hs1' ha0' ha2' ha3' ha5' hx26' =>
      (hfr8 r ha2' hs1' ha3' ha5' hx26').trans <|
        (hfr4 r ha2' hs1' ha3' ha5' hx26').trans (hrf0_keep r ht0 ht1 ht2 ha0' ha3'))
    (fun i hi hout => (hpr8 i hi hout).trans (hpr4 i hi hout)) hdm8

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p
