/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.Pack64VMStep

/-!
# Soundness Proofs for Chain-Validated Superinstruction Executors (`Pack64SuperChainLemmas`)

Provides parameterized `chain2_*_sound` / `chain3_*_sound` proof combinators (for both
`skipDead = 0` and `skipDead ∈ {1, 3}` `LiveStateRel`/`FrameLiveAgree` bridges) and proves
`execSupN_sound` (`PackStepOutSpec`) for the 15 primary/pair superinstructions
(`2, 5, 7, 8, 15, 19, 20, 30, 36, 43, 52, 53, 55, 73, 79`).
-/

set_option autoImplicit false

namespace LeanQbe.T.FastInterp

/-! ## 1. `Frame.set` Overwrite, Commutativity, & Congruence Lemmas -/

private theorem words_mul8_lt {P : Prog} {pp : PackedProg} (hm : checkMeta P pp = true)
    {pc : Nat} (hpc : pc < P.code.size) : pc * 8 < pp.words.size := by
  have := checkMeta_words_size hm; omega

private theorem words_mul8_add1_lt {P : Prog} {pp : PackedProg} (hm : checkMeta P pp = true)
    {pc : Nat} (hpc : pc < P.code.size) : pc * 8 + 1 < pp.words.size := by
  have := checkMeta_words_size hm; omega

private theorem byteArray_eq_of_getElem {a b : ByteArray} (hsz : a.size = b.size)
    (hget : ∀ j (ha : j < a.size) (hb : j < b.size), a[j]'ha = b[j]'hb) : a = b := by
  cases a with
  | mk da =>
    cases b with
    | mk db => congr 1; exact Array.ext hsz fun j ha hb => hget j ha hb

private theorem frame_set_getElem (hi : ByteArray) (d : Slot) (v : UInt64)
    (hd : Frame.SlotOk hi d) (hhi : hi.size < USize.size) (j : Nat)
      (hj : j < (Frame.set hi d v hd hhi).size) :
    (Frame.set hi d v hd hhi)[j]'hj =
      if d.toNat * 8 ≤ j ∧ j < d.toNat * 8 +
        8 then (v >>> UInt64.ofNat ((j - d.toNat * 8) * 8)).toUInt8
      else hi[j]'(by rw [Frame.set_size] at hj; exact hj) := by
  unfold Frame.set Frame.slotSet st8
  have h := ByteArray.getElem_usetUInt64LE hi (Frame.slotOff d) v
    (by rw [Frame.slotOff_toNat]; exact hd) j hj
  simp only [Frame.slotOff_toNat] at h; exact h

private theorem frame_set_set_same {hi : ByteArray} {d : Slot} {v1 v2 : UInt64}
    {hd : Frame.SlotOk hi d} {hhi : hi.size < USize.size}
    {hd' : Frame.SlotOk (Frame.set hi d v1 hd hhi) d}
      {hhi' : (Frame.set hi d v1 hd hhi).size < USize.size} :
    Frame.set (Frame.set hi d v1 hd hhi) d v2 hd' hhi' = Frame.set hi d v2 hd hhi := by
  refine byteArray_eq_of_getElem (by simp only [Frame.set_size]) fun j hj1 hj2 => ?_
  rw [frame_set_getElem]; conv => rhs; rw [frame_set_getElem]
  by_cases hr : d.toNat * 8 ≤ j ∧ j < d.toNat * 8 + 8
  · simp only [hr, and_self, ↓reduceIte]
  · simp only [hr, ↓reduceIte]; rw [frame_set_getElem]; simp only [hr, ↓reduceIte]

private theorem frame_set_set_comm {hi : ByteArray} {d1 d2 : Slot} {v1 v2 : UInt64} (hne : d1 ≠ d2)
    {hd1 : Frame.SlotOk hi d1} {hd2 : Frame.SlotOk hi d2} {hhi : hi.size < USize.size}
    {hd2' : Frame.SlotOk (Frame.set hi d1 v1 hd1 hhi) d2}
      {hhi1 : (Frame.set hi d1 v1 hd1 hhi).size < USize.size}
    {hd1' : Frame.SlotOk (Frame.set hi d2 v2 hd2 hhi) d1}
      {hhi2 : (Frame.set hi d2 v2 hd2 hhi).size < USize.size} :
    Frame.set (Frame.set hi d1 v1 hd1 hhi) d2 v2 hd2' hhi1 =
      Frame.set (Frame.set hi d2 v2 hd2 hhi) d1 v1 hd1' hhi2 := by
  have hneN : d1.toNat ≠ d2.toNat := fun h => hne (UInt16.toNat.inj h)
  refine byteArray_eq_of_getElem (by simp only [Frame.set_size]) fun j hj1 hj2 => ?_
  rw [frame_set_getElem]; conv => rhs; rw [frame_set_getElem]
  by_cases hr2 : d2.toNat * 8 ≤ j ∧ j < d2.toNat * 8 + 8
  · have hr1 : ¬(d1.toNat * 8 ≤ j ∧ j < d1.toNat * 8 + 8) := by omega
    simp only [hr2, and_self, hr1, ↓reduceIte]
    rw [frame_set_getElem]
    simp only [hr2, and_self, ↓reduceIte]
  · simp only [hr2, ↓reduceIte]; rw [frame_set_getElem]
    by_cases hr1 : d1.toNat * 8 ≤ j ∧ j < d1.toNat * 8 + 8
    · simp only [hr1, and_self, ↓reduceIte]
    · simp only [hr1, ↓reduceIte]; rw [frame_set_getElem]; simp only [hr2, ↓reduceIte]

private theorem cset3_eq_cset2_of_eq12 {hi : ByteArray} {hhi : hi.size < USize.size}
  {d1 d2 d3 : Slot} {v1 v2 v3 : UInt64}
    (heq : d1 = d2) {hd1 : Frame.SlotOk hi d1} {hd2 : Frame.SlotOk hi d2}
      {hd3 : Frame.SlotOk hi d3} :
    cset3 hi hhi d1 d2 d3 v1 v2 v3 hd1 hd2 hd3 = cset2 hi hhi d2 d3 v2 v3 hd2 hd3 := by
  subst heq; unfold cset3 cset2; dsimp only; congr 1; exact frame_set_set_same

private theorem cset3_eq_cset2_of_eq13 {hi : ByteArray} {hhi : hi.size < USize.size}
  {d1 d2 d3 : Slot} {v1 v2 v3 : UInt64}
    (heq : d1 = d3) {hd1 : Frame.SlotOk hi d1} {hd2 : Frame.SlotOk hi d2}
      {hd3 : Frame.SlotOk hi d3} :
    cset3 hi hhi d1 d2 d3 v1 v2 v3 hd1 hd2 hd3 = cset2 hi hhi d2 d3 v2 v3 hd2 hd3 := by
  subst heq
  by_cases h12 : d1 = d2
  · exact cset3_eq_cset2_of_eq12 h12
  · unfold cset3 cset2; dsimp only
    have hcomm := frame_set_set_comm h12 (hi := hi) (v1 := v1) (v2 := v2) (hd1 := hd1) (hd2 := hd2)
      (hhi := hhi)
      (hd2' := chain_slotOk_of_eq (Frame.set_size hi d1 v1 hd1 hhi).symm hd2)
      (hhi1 := chain_lt_of_eq (Frame.set_size hi d1 v1 hd1 hhi) hhi)
      (hd1' := chain_slotOk_of_eq (Frame.set_size hi d2 v2 hd2 hhi).symm hd1)
      (hhi2 := chain_lt_of_eq (Frame.set_size hi d2 v2 hd2 hhi) hhi)
    have hc : ∀ (a b : ByteArray) (_ : a = b) (ha : Frame.SlotOk a d1) (hb : Frame.SlotOk b d1)
        (hza : a.size < USize.size) (hzb : b.size < USize.size), Frame.set a d1 v3 ha hza =
          Frame.set b d1 v3 hb hzb := by
      intro a b hab _ _ _ _; subst hab; rfl
    exact (hc _ _ hcomm _ (chain_slotOk_of_eq ((Frame.set_size _ _ _ _ _).trans (Frame.set_size _ _
      _ _ _)).symm hd1)
      _ (chain_lt_of_eq ((Frame.set_size _ _ _ _ _).trans (Frame.set_size _ _ _ _ _)) hhi)).trans
        frame_set_set_same

public theorem cset3_eq_set_of_eq13_23 {hi : ByteArray} {hhi : hi.size < USize.size}
  {d1 d2 d3 : Slot} {v1 v2 v3 : UInt64}
    (heq1 : d1 = d3) (heq2 : d2 = d3) {hd1 : Frame.SlotOk hi d1} {hd2 : Frame.SlotOk hi d2}
      {hd3 : Frame.SlotOk hi d3} :
    cset3 hi hhi d1 d2 d3 v1 v2 v3 hd1 hd2 hd3 = Frame.set hi d3 v3 hd3 hhi := by
  subst heq1; subst heq2
  rw [cset3_eq_cset2_of_eq12 (hi := hi) (hhi := hhi) (v1 := v1) (v2 := v2) (v3 := v3) (hd1 := hd1)
    (hd2 := hd2) (hd3 := hd3) rfl]
  unfold cset2; dsimp only; exact frame_set_set_same

public theorem cset2_size {hi : ByteArray} {hhi : hi.size < USize.size} {d0 d1 : Slot}
  {v0 v1 : UInt64}
    {hd0 : Frame.SlotOk hi d0} {hd1 : Frame.SlotOk hi d1} : (cset2 hi hhi d0 d1 v0 v1 hd0
      hd1).size = hi.size := by
  unfold cset2; dsimp only; rw [Frame.set_size, Frame.set_size]

public theorem cset3_size {hi : ByteArray} {hhi : hi.size < USize.size} {d0 d1 d2 : Slot}
  {v0 v1 v2 : UInt64}
    {hd0 : Frame.SlotOk hi d0} {hd1 : Frame.SlotOk hi d1} {hd2 : Frame.SlotOk hi d2} :
    (cset3 hi hhi d0 d1 d2 v0 v1 v2 hd0 hd1 hd2).size = hi.size := by
  unfold cset3; dsimp only; rw [Frame.set_size, Frame.set_size, Frame.set_size]

public theorem frame_get_set_eq {hi : ByteArray} {hhi : hi.size < USize.size} {d s : Slot}
  {v : UInt64}
    {hd : Frame.SlotOk hi d} {hs : Frame.SlotOk (Frame.set hi d v hd hhi) s}
      {hhi' : (Frame.set hi d v hd hhi).size < USize.size} :
    Frame.get (Frame.set hi d v hd hhi) s hs hhi' = if s =
      d then v else Frame.get hi s (chain_slotOk_set hs) hhi := by
  by_cases h : s = d
  · simp only [h, ↓reduceIte]; exact frame_get_set_same' rfl
  · simp only [h, ↓reduceIte]; exact frame_get_set_other' (Ne.symm h) (chain_slotOk_set hs)

public theorem frame_get_cset2_eq {hi : ByteArray} {hhi : hi.size < USize.size} {d0 d1 s : Slot}
  {v0 v1 : UInt64}
    {hd0 : Frame.SlotOk hi d0} {hd1 : Frame.SlotOk hi d1}
      {hs : Frame.SlotOk (cset2 hi hhi d0 d1 v0 v1 hd0 hd1) s}
    {hhi' : (cset2 hi hhi d0 d1 v0 v1 hd0 hd1).size < USize.size} :
    Frame.get (cset2 hi hhi d0 d1 v0 v1 hd0 hd1) s hs hhi' =
      if s = d1 then v1 else if s = d0 then v0 else Frame.get hi s
        (chain_slotOk_of_eq cset2_size hs) hhi := by
  unfold cset2 at hs hhi' ⊢; dsimp only at hs hhi' ⊢; rw [frame_get_set_eq]
  split
  · rfl
  · rw [frame_get_set_eq]

public theorem frame_get_cset3_eq {hi : ByteArray} {hhi : hi.size < USize.size} {d0 d1 d2 s : Slot}
  {v0 v1 v2 : UInt64}
    {hd0 : Frame.SlotOk hi d0} {hd1 : Frame.SlotOk hi d1} {hd2 : Frame.SlotOk hi d2}
    {hs : Frame.SlotOk (cset3 hi hhi d0 d1 d2 v0 v1 v2 hd0 hd1 hd2) s}
    {hhi' : (cset3 hi hhi d0 d1 d2 v0 v1 v2 hd0 hd1 hd2).size < USize.size} :
    Frame.get (cset3 hi hhi d0 d1 d2 v0 v1 v2 hd0 hd1 hd2) s hs hhi' =
      if s = d2 then v2 else if s = d1 then v1 else if s = d0 then v0
      else Frame.get hi s (chain_slotOk_of_eq cset3_size hs) hhi := by
  unfold cset3 at hs hhi' ⊢; dsimp only at hs hhi' ⊢; rw [frame_get_set_eq]; split
  · rfl
  · rw [frame_get_set_eq]
    split
    · rfl
    · rw [frame_get_set_eq]

public theorem cset2_congr {hi : ByteArray} {hhi : hi.size < USize.size} {d0 d1 : Slot}
  {v0 v0' v1 v1' : UInt64}
    {hd0 hd0' : Frame.SlotOk hi d0} {hd1 : Frame.SlotOk (Frame.set hi d0 v0 hd0 hhi) d1}
      {hd1' : Frame.SlotOk hi d1}
    {hhi1 : (Frame.set hi d0 v0 hd0 hhi).size < USize.size} (h0 : v0 = v0') (h1 : v1 = v1') :
    Frame.set (Frame.set hi d0 v0 hd0 hhi) d1 v1 hd1 hhi1 =
      cset2 hi hhi d0 d1 v0' v1' hd0' hd1' := by subst h0; subst h1; rfl

public theorem cset3_congr {hi : ByteArray} {hhi : hi.size < USize.size} {d0 d1 d2 : Slot}
  {v0 v0' v1 v1' v2 v2' : UInt64}
    {hd0 hd0' : Frame.SlotOk hi d0} {hd1 : Frame.SlotOk (Frame.set hi d0 v0 hd0 hhi) d1}
      {hd1' : Frame.SlotOk hi d1}
    {hhi1 : (Frame.set hi d0 v0 hd0 hhi).size < USize.size}
    {hd2 : Frame.SlotOk (Frame.set (Frame.set hi d0 v0 hd0 hhi) d1 v1 hd1 hhi1) d2}
      {hd2' : Frame.SlotOk hi d2}
    {hhi2 : (Frame.set (Frame.set hi d0 v0 hd0 hhi) d1 v1 hd1 hhi1).size < USize.size}
    (h0 : v0 = v0') (h1 : v1 = v1') (h2 : v2 = v2') :
    Frame.set (Frame.set (Frame.set hi d0 v0 hd0 hhi) d1 v1 hd1 hhi1) d2 v2 hd2 hhi2 =
      cset3 hi hhi d0 d1 d2 v0' v1' v2' hd0' hd1' hd2' := by subst h0; subst h1; subst h2; rfl

public theorem cset4_congr {hi : ByteArray} {hhi : hi.size < USize.size} {d0 d1 d2 d3 : Slot}
  {v0 v0' v1 v1' v2 v2' v3 v3' : UInt64}
    {hd0 hd0' : Frame.SlotOk hi d0} {hd1 : Frame.SlotOk (Frame.set hi d0 v0 hd0 hhi) d1}
      {hd1' : Frame.SlotOk hi d1}
    {hhi1 : (Frame.set hi d0 v0 hd0 hhi).size < USize.size}
    {hd2 : Frame.SlotOk (Frame.set (Frame.set hi d0 v0 hd0 hhi) d1 v1 hd1 hhi1) d2}
      {hd2' : Frame.SlotOk hi d2}
    {hhi2 : (Frame.set (Frame.set hi d0 v0 hd0 hhi) d1 v1 hd1 hhi1).size < USize.size}
    {hd3 : Frame.SlotOk (Frame.set (Frame.set (Frame.set hi d0 v0 hd0 hhi) d1 v1 hd1 hhi1) d2 v2 hd2
      hhi2) d3}
    {hd3' : Frame.SlotOk hi d3}
    {hhi3 : (Frame.set (Frame.set (Frame.set hi d0 v0 hd0 hhi) d1 v1 hd1 hhi1) d2 v2 hd2 hhi2).size
      < USize.size}
    (h0 : v0 = v0') (h1 : v1 = v1') (h2 : v2 = v2') (h3 : v3 = v3') :
    Frame.set (Frame.set (Frame.set (Frame.set hi d0 v0 hd0 hhi) d1 v1 hd1 hhi1) d2 v2 hd2 hhi2) d3
      v3 hd3 hhi3 =
      cset4 hi hhi d0 d1 d2 d3 v0' v1' v2' v3' hd0' hd1' hd2' hd3' := by
        subst h0; subst h1; subst h2; subst h3; rfl

public theorem cld1_congr {mem : ByteArray} {a b : UInt64} (h : a =
  b) {ha : a.toUSize.toNat < mem.size} {hb : b.toUSize.toNat < mem.size} : ld1 mem a.toUSize ha =
    ld1 mem b.toUSize hb := by subst h; rfl
public theorem cld4_congr {mem : ByteArray} {a b : UInt64} (h : a =
  b) {ha : a.toUSize.toNat + 3 < mem.size} {hb : b.toUSize.toNat + 3 < mem.size}
    {hmem : mem.size < USize.size} : ld4 mem a.toUSize ha hmem = ld4 mem b.toUSize hb hmem := by
      subst h; rfl
public theorem cld8_congr {mem : ByteArray} {a b : UInt64} (h : a =
  b) {ha : a.toUSize.toNat + 7 < mem.size} {hb : b.toUSize.toNat + 7 < mem.size}
    {hmem : mem.size < USize.size} : ld8 mem a.toUSize ha hmem = ld8 mem b.toUSize hb hmem := by
      subst h; rfl
public theorem cst1_congr {mem : ByteArray} {a1 a2 v1 v2 : UInt64} (ha : a1 = a2) (hv : v1 =
  v2) {h1 : a1.toUSize.toNat < mem.size} {h2 : a2.toUSize.toNat < mem.size} : st1 mem a1.toUSize v1
    h1 = st1 mem a2.toUSize v2 h2 := by subst ha; subst hv; rfl
public theorem cst4_congr {mem : ByteArray} {a1 a2 v1 v2 : UInt64} (ha : a1 = a2) (hv : v1 =
  v2) {h1 : a1.toUSize.toNat + 3 < mem.size} {h2 : a2.toUSize.toNat + 3 < mem.size}
    {hmem : mem.size < USize.size} : st4 mem a1.toUSize v1 h1 hmem =
      st4 mem a2.toUSize v2 h2 hmem := by subst ha; subst hv; rfl
public theorem cst8_congr {mem : ByteArray} {a1 a2 v1 v2 : UInt64} (ha : a1 = a2) (hv : v1 =
  v2) {h1 : a1.toUSize.toNat + 7 < mem.size} {h2 : a2.toUSize.toNat + 7 < mem.size}
    {hmem : mem.size < USize.size} : st8 mem a1.toUSize v1 h1 hmem =
      st8 mem a2.toUSize v2 h2 hmem := by subst ha; subst hv; rfl
public theorem st8_size_lt {mem : ByteArray} {a : USize} {v : UInt64} {ha : a.toNat + 7 < mem.size}
  {hmem : mem.size < USize.size} : (st8 mem a v ha hmem).size < USize.size := by
    unfold st8; rw [ByteArray.size_usetUInt64LE]; exact hmem
public theorem if_lt_eq {a a' b b' : UInt64} {t f : USize} (ha : a = a') (hb : b =
  b') : (if a < b then t else f) = (if a' < b' then t else f) := by subst ha; subst hb; rfl
public theorem if_le_eq {a a' b b' : UInt64} {t f : USize} (ha : a = a') (hb : b =
  b') : (if a ≤ b then t else f) = (if a' ≤ b' then t else f) := by subst ha; subst hb; rfl
public theorem if_beq_eq {a a' b : UInt64} {t f : USize} (ha : a = a') : (if (a == b) =
  true then t else f) = (if (a' == b) = true then t else f) := by subst ha; rfl
public theorem if_bne_eq {a a' b : UInt64} {t f : USize} (ha : a = a') : (if (a != b) =
  true then t else f) = (if (a' != b) = true then t else f) := by subst ha; rfl
public theorem set_lt_of_safe {P : Prog} {pc : USize} {hi mem : ByteArray} {d : Slot} {v : UInt64}
    {hd : Frame.SlotOk hi d} {hhi : hi.size < USize.size} {ins : Instr}
    (_ : VM.InstrSafe P ⟨pc, Frame.set hi d v hd hhi, mem, [],
      0⟩ ins) : (Frame.set hi d v hd hhi).size < USize.size := chain_set_lt
public theorem st4_lt_of_safe {P : Prog} {pc : USize} {hi mem : ByteArray} {a : USize} {v : UInt64}
    {ha : a.toNat + 3 < mem.size} {hmem : mem.size < USize.size} {ins : Instr}
    (_ : VM.InstrSafe P ⟨pc, hi, st4 mem a v ha hmem, [],
      0⟩ ins) : (st4 mem a v ha hmem).size < USize.size := st4_size_lt
public theorem if_bne2_eq {a a' b b' : UInt64} {t f : USize} (ha : a = a') (hb : b = b') :
    (if (a != b) = true then t else f) = (if (a' != b') = true then t else f) := by
  subst ha; subst hb; rfl
public theorem if_and_bne_eq {a a' m : UInt64} {t f : USize} (ha : a = a') :
    (if ((a &&& m) != 0) = true then t else f) =
      (if ((a' &&& m) != 0) = true then t else f) := by
  subst ha; rfl
public theorem if_and_beq_eq {a a' m : UInt64} {t f : USize} (ha : a = a') :
    (if ((a &&& m) == 0) = true then t else f) =
      (if ((a' &&& m) == 0) = true then t else f) := by
  subst ha; rfl
public theorem st8_lt_of_safe {P : Prog} {pc : USize} {hi mem : ByteArray} {a : USize} {v : UInt64}
    {ha : a.toNat + 7 < mem.size} {hmem : mem.size < USize.size} {ins : Instr}
    (_ : VM.InstrSafe P ⟨pc, hi, st8 mem a v ha hmem, [],
      0⟩ ins) : (st8 mem a v ha hmem).size < USize.size := st8_size_lt

private theorem packedStepRel_congr_next {P : Prog} {c : BankCfg} {pc1 pc2 : USize}
  {hi1 hi2 mem1 mem2 : ByteArray} {bank : CallBank}
    (hpc : pc1 = pc2) (hhi : hi1 = hi2) (hmem : mem1 =
      mem2) (h : PackedStepRel P c (.next pc1 hi1 mem1 bank)) :
    PackedStepRel P c (.next pc2 hi2 mem2 bank) := by subst hpc; subst hhi; subst hmem; exact h

private theorem stepBank_congr_next {P : Prog} {c : BankCfg} {hc : BankSafe P c} {pc1 pc2 : USize}
  {hi1 hi2 mem1 mem2 : ByteArray} {bank : CallBank}
    (hpc : pc1 = pc2) (hhi : hi1 = hi2) (hmem : mem1 = mem2) (h : stepBank P c hc =
      .next pc1 hi1 mem1 bank) :
    stepBank P c hc = .next pc2 hi2 mem2 bank := by subst hpc; subst hhi; subst hmem; exact h

/-! ## 2. Unified Pair/Triple `stepBank` Chains & `LiveStateRel` Skip-Dead Bridges -/

private theorem step_base_one {P : Prog} {pc pc' : USize} {hi mem hi' mem' : ByteArray}
  {bank : CallBank}
    (hc : BankSafe P ⟨pc, hi, mem, bank⟩) {k : BaseKind} {w : ByteArray} {off : USize}
    {hf : off.toNat + 8 ≤ w.size} {hz : w.size < superWordsLimit}
    (hcode : P.code.uget pc hc.hpc = decodeBaseWord k w off hf hz)
    {hins : VM.InstrSafe ⟨#[], #[], #[], #[], #[], 0, 0⟩ ⟨pc, hi, mem, [], 0⟩
        (decodeBaseWord k w off hf hz)}
    (haux : VM.stepSafeAux ⟨#[], #[], #[], #[], #[], 0, 0⟩ #[] rfl pc hi mem ⟨[], [], 0,
      0⟩ hc.hmem hc.hhi superNilPoolOk
      false (fun hm => Bool.noConfusion hm) (decodeBaseWord k w off hf hz) hins =
        .next pc' hi' mem' ⟨[], [], 0, 0⟩) :
    isCallOrRet (P.code[pc.toNat]'hc.hpc) = false ∧
      stepBank P ⟨pc, hi, mem, bank⟩ hc = .next pc' hi' mem' bank := by
  have hinsP := instrSafe_decodeBaseWord_prog (P2 := P) k w off hf hz hins
  have hauxP := (stepSafeAux_congr_prog (isCallOrRet_decodeBaseWord k w off hf hz) hinsP hins
    hc.hmem hc.hhi).trans haux
  refine ⟨?_, stepBank_of_baseAux hc hcode hauxP⟩
  change isCallOrRet (P.code.uget pc hc.hpc) = false
  rw [hcode]
  exact isCallOrRet_decodeBaseWord k w off hf hz

private theorem pair_bankSteps {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp = true)
    {w : ByteArray} (hw : w = pp.words) {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
    {k1 k2 : BaseKind} {ch : SuperChain} (hpB : PackHaltsByte P pcByte hi mem bank)
    (hInv : Chain2Inv w pcByte hi mem k1 k2 ch) {op : UInt8} (hOp : pb0 w hInv.props.2.2.2.1 = op)
    {sd : UInt8} (hdesc : superDescOfOp? op = some ⟨op, .pair k1 k2, ch, sd⟩)
    {hi1 mem1 hi2 mem2 : ByteArray} {pc2 : USize} (hhi1 : hi1.size < USize.size)
      (hmem1 : mem1.size < USize.size)
    (haux1 : VM.stepSafeAux ⟨#[], #[], #[], #[], #[], 0, 0⟩ #[] rfl (pcByte >>> 3) hi mem
        ⟨[], [], 0, 0⟩
      hInv.props.2.1 hInv.props.1 superNilPoolOk false (fun hm => Bool.noConfusion hm)
      (decodeBaseWord k1 w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1) hInv.h1 =
        .next ((pcByte >>> 3) + 1) hi1 mem1 ⟨[], [], 0, 0⟩)
    (haux2 : VM.stepSafeAux ⟨#[], #[], #[], #[], #[], 0, 0⟩ #[] rfl ((pcByte >>> 3) + 1) hi1 mem1
      ⟨[], [], 0, 0⟩
      hmem1 hhi1 superNilPoolOk false (fun hm => Bool.noConfusion hm)
      (decodeBaseWord k2 w (pcByte + 8) hInv.props.2.2.2.2 hInv.props.2.2.1) (hInv.h2 haux1) =
        .next pc2 hi2 mem2 ⟨[], [], 0, 0⟩) :
    let hm := (checkPacked_sound hchk).1; let hbh := packHaltsByte_bankHalts hm hpB
    ∃ (hc1 : BankSafe P ⟨(pcByte >>> 3) + 1, hi1, mem1, bank⟩),
      isCallOrRet (P.code[(pcByte >>> 3).toNat]'hbh.bankSafe.hpc) = false ∧
      stepBank P ⟨pcByte >>> 3, hi, mem, bank⟩ hbh.bankSafe =
        .next ((pcByte >>> 3) + 1) hi1 mem1 bank ∧
      isCallOrRet (P.code[((pcByte >>> 3) + 1).toNat]'hc1.hpc) = false ∧
      stepBank P ⟨(pcByte >>> 3) + 1, hi1, mem1, bank⟩ hc1 = .next pc2 hi2 mem2 bank ∧
      PackedStepRel P ⟨pcByte >>> 3, hi, mem, bank⟩ (.next pc2 hi2 mem2 bank) ∧
      (k2.isFallthrough = false →
        (simm w (pcByte + 8) hInv.props.2.2.2.2 hInv.props.2.2.1 >>> 3).toUSize * 8 =
        (simm w (pcByte + 8) hInv.props.2.2.2.2 hInv.props.2.2.1).toUSize) := by
  have hm := (checkPacked_sound hchk).1; have hbh := packHaltsByte_bankHalts hm hpB
  have hs := hbh.bankSafe; have hpcB := packHaltsByte_pcByte hm hpB
  have hf1 := hInv.props.2.2.2.1; have hf2 := hInv.props.2.2.2.2; have hz := hInv.props.2.2.1
  have hf1' : ((pcByte >>> 3) * 8).toNat + 8 ≤ w.size := hpcB ▸ hf1
  have hd' : ∃ desc, superDescOfOp? (@pb0 w ((pcByte >>> 3) * 8) hf1') = some desc ∧
    desc.shape = .pair k1 k2 :=
    ⟨⟨op, .pair k1 k2, ch, sd⟩, by rw [pb0_off_eq hpcB.symm hf1' hf1, hOp]; exact hdesc, rfl⟩
  have hnc1 : k1.usesConsts = false := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hnc1⟩ := hInv; exact hnc1
  have hinfo := superPair_info hchk hw hs.hpc hf1' hd' hnc1
  have ho2 : pcByte + (8 : USize) = ((pcByte >>> 3) + (1 : USize)) * 8 := by
    rw [pack_pcByte_add8_u, ← hpcB]
  obtain ⟨hcr1, hstep1⟩ := step_base_one hs
    (hinfo.2.2.2.trans (decodeBaseWord_off_eq hpcB.symm hf1' hf1 hz)) haux1
  have hbh1 := hbh.next hstep1
  obtain ⟨hcr2, hstep2⟩ := step_base_one hbh1.bankSafe
    ((baseWord_code_at_off hchk hw hbh1.bankSafe.hpc hinfo.2.1 hinfo.2.2.1 hInv.1).trans
      (decodeBaseWord_off_eq ho2.symm hinfo.2.1 hf2 hz)) haux2
  refine ⟨hbh1.bankSafe, hcr1, hstep1, hcr2, hstep2,
    PackedStepRel.trans hs hstep1 _ (PackedStepRel.one hbh1.bankSafe _ hstep2), fun hbr2 => ?_⟩
  have hal2' := baseWord_tgt_align_at_off hchk hw hbh1.bankSafe.hpc hinfo.2.1 hinfo.2.2.1 hbr2
  exact u32_and7_eq_zero_shr3_mul8 (by rw [simm_off_eq ho2 hf2 hinfo.2.1 hz]; exact hal2')

private theorem triple_bankSteps {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp = true)
    {w : ByteArray} (hw : w = pp.words) {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
    {k1 k2 k3 : BaseKind} {ch : SuperChain} (hpB : PackHaltsByte P pcByte hi mem bank)
    (hInv : Chain3Inv w pcByte hi mem k1 k2 k3 ch) {op : UInt8} (hOp : pb0 w hInv.props.2.2.2.1 =
      op)
    {sd : UInt8} (hdesc : superDescOfOp? op = some ⟨op, .triple k1 k2 k3, ch, sd⟩)
    {hi1 mem1 hi2 mem2 hi3 mem3 : ByteArray} {pc3 : USize}
    (hhi1 : hi1.size < USize.size) (hmem1 : mem1.size < USize.size)
    (hhi2 : hi2.size < USize.size) (hmem2 : mem2.size < USize.size)
    (haux1 : VM.stepSafeAux ⟨#[], #[], #[], #[], #[], 0, 0⟩ #[] rfl (pcByte >>> 3) hi mem
        ⟨[], [], 0, 0⟩
      hInv.props.2.1 hInv.props.1 superNilPoolOk false (fun hm => Bool.noConfusion hm)
      (decodeBaseWord k1 w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1) hInv.h1 =
        .next ((pcByte >>> 3) + 1) hi1 mem1 ⟨[], [], 0, 0⟩)
    (haux2 : VM.stepSafeAux ⟨#[], #[], #[], #[], #[], 0, 0⟩ #[] rfl ((pcByte >>> 3) + 1) hi1 mem1
      ⟨[], [], 0, 0⟩
      hmem1 hhi1 superNilPoolOk false (fun hm => Bool.noConfusion hm)
      (decodeBaseWord k2 w (pcByte + 8) hInv.props.2.2.2.2.1 hInv.props.2.2.1)
        (hInv.h2 haux1) = .next ((pcByte >>> 3) + 2) hi2 mem2 ⟨[], [], 0, 0⟩)
    (haux3 : VM.stepSafeAux ⟨#[], #[], #[], #[], #[], 0, 0⟩ #[] rfl ((pcByte >>> 3) + 2) hi2 mem2
      ⟨[], [], 0, 0⟩
      hmem2 hhi2 superNilPoolOk false (fun hm => Bool.noConfusion hm)
      (decodeBaseWord k3 w (pcByte + 16) hInv.props.2.2.2.2.2 hInv.props.2.2.1)
        (hInv.h3 hhi1 hmem1 haux1 haux2) = .next pc3 hi3 mem3 ⟨[], [], 0, 0⟩) :
    let hm := (checkPacked_sound hchk).1; let hbh := packHaltsByte_bankHalts hm hpB
    ∃ (hc1 : BankSafe P ⟨(pcByte >>> 3) + 1, hi1, mem1,
      bank⟩) (hc2 : BankSafe P ⟨(pcByte >>> 3) + 2, hi2, mem2, bank⟩),
      isCallOrRet (P.code[(pcByte >>> 3).toNat]'hbh.bankSafe.hpc) = false ∧
      stepBank P ⟨pcByte >>> 3, hi, mem, bank⟩ hbh.bankSafe =
        .next ((pcByte >>> 3) + 1) hi1 mem1 bank ∧
      isCallOrRet (P.code[((pcByte >>> 3) + 1).toNat]'hc1.hpc) = false ∧
      stepBank P ⟨(pcByte >>> 3) + 1, hi1, mem1, bank⟩ hc1 =
        .next ((pcByte >>> 3) + 2) hi2 mem2 bank ∧
      isCallOrRet (P.code[((pcByte >>> 3) + 2).toNat]'hc2.hpc) = false ∧
      stepBank P ⟨(pcByte >>> 3) + 2, hi2, mem2, bank⟩ hc2 = .next pc3 hi3 mem3 bank ∧
      PackedStepRel P ⟨pcByte >>> 3, hi, mem, bank⟩ (.next pc3 hi3 mem3 bank) ∧
      (k3.isFallthrough = false →
        (simm w (pcByte + 16) hInv.props.2.2.2.2.2 hInv.props.2.2.1 >>> 3).toUSize * 8 =
        (simm w (pcByte + 16) hInv.props.2.2.2.2.2 hInv.props.2.2.1).toUSize) := by
  have hm := (checkPacked_sound hchk).1; have hbh := packHaltsByte_bankHalts hm hpB
  have hs := hbh.bankSafe; have hpcB := packHaltsByte_pcByte hm hpB
  have hf1 := hInv.props.2.2.2.1
  have hf2 := hInv.props.2.2.2.2.1
  have hf3 := hInv.props.2.2.2.2.2
  have hz := hInv.props.2.2.1
  have hf1' : ((pcByte >>> 3) * 8).toNat + 8 ≤ w.size := hpcB ▸ hf1
  have hd' : ∃ desc, superDescOfOp? (@pb0 w ((pcByte >>> 3) * 8) hf1') = some desc ∧
    desc.shape = .triple k1 k2 k3 :=
    ⟨⟨op, .triple k1 k2 k3, ch, sd⟩, by rw [pb0_off_eq hpcB.symm hf1' hf1, hOp]; exact hdesc, rfl⟩
  have hnc1 : k1.usesConsts = false := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hnc1⟩ := hInv; exact hnc1
  have hinfo := superTriple_info hchk hw hs.hpc hf1' hd' hnc1
  have ho2 : pcByte + (8 : USize) = ((pcByte >>> 3) + (1 : USize)) * 8 := by
    rw [pack_pcByte_add8_u, ← hpcB]
  have ho3 : pcByte + (16 : USize) = ((pcByte >>> 3) + (2 : USize)) * 8 := by
    rw [pack_pcByte_add16_u, ← hpcB]
  obtain ⟨hcr1, hstep1⟩ := step_base_one hs
    (hinfo.2.2.2.2.2.trans (decodeBaseWord_off_eq hpcB.symm hf1' hf1 hz)) haux1
  have hbh1 := hbh.next hstep1
  obtain ⟨hcr2, hstep2⟩ := step_base_one hbh1.bankSafe
    ((baseWord_code_at_off hchk hw hbh1.bankSafe.hpc hinfo.2.1 hinfo.2.2.2.1 hInv.1).trans
      (decodeBaseWord_off_eq ho2.symm hinfo.2.1 hf2 hz)) haux2
  have hbh2 := hbh1.next hstep2
  obtain ⟨hcr3, hstep3⟩ := step_base_one hbh2.bankSafe
    ((baseWord_code_at_off hchk hw hbh2.bankSafe.hpc hinfo.2.2.1 hinfo.2.2.2.2.1 hInv.2.1).trans
      (decodeBaseWord_off_eq ho3.symm hinfo.2.2.1 hf3 hz)) haux3
  refine ⟨hbh1.bankSafe, hbh2.bankSafe, hcr1, hstep1, hcr2, hstep2, hcr3, hstep3,
    PackedStepRel.trans hs hstep1 _ (PackedStepRel.trans hbh1.bankSafe hstep2 _ (PackedStepRel.one
      hbh2.bankSafe _ hstep3)), fun hbr3 => ?_⟩
  have hal3' := baseWord_tgt_align_at_off hchk hw hbh2.bankSafe.hpc hinfo.2.2.1 hinfo.2.2.2.2.1 hbr3
  exact u32_and7_eq_zero_shr3_mul8 (by rw [simm_off_eq ho3 hf3 hinfo.2.2.1 hz]; exact hal3')

private theorem of_packedStepRel_pcByte {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp =
  true)
    {pcByte pcByte' pcEnd : USize} {hi mem hiEnd memEnd : ByteArray} {bank : CallBank}
    (hpcScale : pcByte' = pcEnd * 8) (hrel : PackedStepRel P ⟨pcByte >>> 3, hi, mem,
      bank⟩ (.next pcEnd hiEnd memEnd bank)) :
    PackStepSpec P pcByte hi mem bank (.next pcByte' hiEnd memEnd bank) := by
  have hm := (checkPacked_sound hchk).1
  refine PackStepSpec.of_packedStepRel fun pc hpcEq hc => ?_
  have hpcSame : pc = pcByte >>> 3 := by rw [hpcEq, pack_pcByte_shr3 hm hc.hpc]
  subst hpcSame
  exact ⟨.next pcEnd hiEnd memEnd bank, (by dsimp only [bankOutToByte]; rw [pack_pc_shl3_u,
    hpcScale]), hrel⟩

private abbrev LiveSkipAgree (P : Prog) (pp : PackedProg) (hchk : checkPacked P pp = true)
    (pcByte pcEnd : USize) (hiFull hiSkip : ByteArray) (hsz : hiSkip.size =
      hiFull.size) (desc : SuperDesc) : Prop :=
  ∀ (idx : Nat) (hidx : idx < P.fns.size),
    let fn := P.fns[idx]'hidx
    fn.entry.toNat ≤ (pcByte >>> 3).toNat →
      (pcByte >>> 3).toNat < fn.entry.toNat + fn.codeLen.toNat →
    fn.entry.toNat ≤ pcEnd.toNat → pcEnd.toNat < fn.entry.toNat + fn.codeLen.toNat →
    let liveBits := computeLiveHintsBits P.fns fn (extractSlice P.code fn)
    superDeadAt desc pp.words P.code.size (checkMeta_words_size (checkPacked_sound hchk).1)
      (checkMeta_words_lt (checkPacked_sound hchk).1)
        (pcByte >>> 3).toNat fn.entry.toNat liveBits = true →
    ∀ (s : Slot), s.toNat < fn.numSlots.toNat →
      liveBitGet (liveBits.getD (pcEnd.toNat - fn.entry.toNat) #[]) s.toNat = true →
      ∀ (h1 : Frame.SlotOk hiFull s) (h2 : Frame.SlotOk hiSkip s) (hz1 : hiFull.size < USize.size),
        Frame.get hiSkip s h2 (hsz ▸ hz1) = Frame.get hiFull s h1 hz1

private theorem liveStep_advance {P : Prog} {idx n : Nat} {s : VM.State} {pc pc' : USize}
    {hi mem hi' mem' : ByteArray} {bank : CallBank} (hg : ProgLiveGate P)
      (hn : VM.SafeHaltsIn P n s)
    (hpc : pc = s.pc) (hmem : mem = s.mem) (hrc : bank.retCount =
      s.retCount) (hbk : CallBankOk bank)
    (hstk : LiveStackRel P s.retCount s.stk bank.toStack) (hidx : idx < P.fns.size)
    (hge : (P.fns[idx]'hidx).entry.toNat ≤ s.pc.toNat)
    (hlt : s.pc.toNat < (P.fns[idx]'hidx).entry.toNat + (P.fns[idx]'hidx).codeLen.toNat)
    (hfnrc : s.retCount = (P.fns[idx]'hidx).retCount)
    (hag : FrameLiveAgree (P.fns[idx]'hidx).numSlots (fnLiveRow P idx (s.pc.toNat -
      (P.fns[idx]'hidx).entry.toNat)) s.hi hi)
    {hc : BankSafe P ⟨pc, hi, mem, bank⟩} (hcr : isCallOrRet (P.code[pc.toNat]'hc.hpc) = false)
    (hstep : stepBank P ⟨pc, hi, mem, bank⟩ hc = .next pc' hi' mem' bank) :
    ∃ (m : Nat) (s' : VM.State) (hm : VM.SafeHaltsIn P m s'),
      n = m + 1 ∧ pc' = s'.pc ∧ mem' = s'.mem ∧ bank.retCount = s'.retCount ∧
      CallBankOk bank ∧ LiveStackRel P s'.retCount s'.stk bank.toStack ∧
      (P.fns[idx]'hidx).entry.toNat ≤ s'.pc.toNat ∧
      s'.pc.toNat < (P.fns[idx]'hidx).entry.toNat + (P.fns[idx]'hidx).codeLen.toNat ∧
      s'.retCount = (P.fns[idx]'hidx).retCount ∧
      FrameLiveAgree (P.fns[idx]'hidx).numSlots
        (fnLiveRow P idx (s'.pc.toNat - (P.fns[idx]'hidx).entry.toNat)) s'.hi hi' ∧
      mem'.size = mem.size ∧
      VM.runSafeSlow P s'.pc s'.hi s'.mem s'.stk s'.retCount ⟨m, hm⟩ =
        VM.runSafeSlow P s.pc s.hi s.mem s.stk s.retCount ⟨n, hn⟩ := by
  have hs0 := VM.SafeHalts.safeStep ⟨n, hn⟩
  have hcr' : isCallOrRet (P.code[s.pc.toNat]'hs0.hpc) = false := by
    have : P.code[s.pc.toNat]'hs0.hpc = P.code[pc.toNat]'hc.hpc := by
      congr 1; exact congrArg USize.toNat hpc.symm
    rw [this]; exact hcr
  obtain ⟨hc', hm0⟩ := stepBank_preserves_live_nonCallRet (c := ⟨pc, hi, mem, bank⟩)
    hg hs0 hpc hmem hrc hbk hstk hidx hge hlt hfnrc hag hcr'
  have hstep' : stepBank P ⟨pc, hi, mem, bank⟩ hc' = .next pc' hi' mem' bank := hstep
  rw [hstep'] at hm0
  cases hA : VM.stepSafe P s hs0 with
  | done _ _ => rw [hA] at hm0; exact False.elim hm0
  | next s' =>
    rw [hA] at hm0
    obtain ⟨hpc', hmem', hrc', hbk', hstk', hge', hlt', hfnrc', hag'⟩ := hm0
    obtain ⟨m, rfl, hm'⟩ := safeHaltsIn_step_pred hn hs0 hA
    have hmsz : mem'.size = mem.size := by
      have h := stepBank_mem_size P ⟨pc, hi, mem, bank⟩ hc; rw [hstep] at h; exact h
    exact ⟨m, s', hm', rfl, hpc', hmem', hrc', hbk', hstk', hge', hlt', hfnrc', hag', hmsz,
      runSafeSlow_next_eq ⟨m + 1, hn⟩ ⟨m, hm'⟩ hA⟩

private theorem packStepSpec_of_live_finish {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp =
  true)
    {pcByte pcByte' pcEnd : USize} {hi mem hiFull hiSkip memEnd : ByteArray} {bank : CallBank}
    {n m : Nat} {s sEnd : VM.State} {idx : Nat} (hidx : idx < P.fns.size)
    (hsp0 : BankSpRel P ⟨pcByte >>> 3, hi, mem, bank⟩)
    (hg : ProgLiveGate P) (hn : VM.SafeHaltsIn P n s) (hmEnd : VM.SafeHaltsIn P m sEnd)
    (hsteps : m < n) (hpc0 : pcByte >>> 3 = s.pc) (hpc0lt : (pcByte >>> 3).toNat < P.code.size)
    (hge0 : (P.fns[idx]'hidx).entry.toNat ≤ s.pc.toNat)
      (hlt0 : s.pc.toNat < (P.fns[idx]'hidx).entry.toNat + (P.fns[idx]'hidx).codeLen.toNat)
    (hpcEnd : pcEnd = sEnd.pc) (hmemEnd : memEnd = sEnd.mem) (hrcEnd : bank.retCount =
      sEnd.retCount)
    (hbkEnd : CallBankOk bank) (hstkEnd : LiveStackRel P sEnd.retCount sEnd.stk bank.toStack)
    (hgeEnd : (P.fns[idx]'hidx).entry.toNat ≤ sEnd.pc.toNat)
      (hltEnd : sEnd.pc.toNat < (P.fns[idx]'hidx).entry.toNat + (P.fns[idx]'hidx).codeLen.toNat)
    (hfnrcEnd : sEnd.retCount = (P.fns[idx]'hidx).retCount)
    (hagEnd : FrameLiveAgree (P.fns[idx]'hidx).numSlots (fnLiveRow P idx (sEnd.pc.toNat -
      (P.fns[idx]'hidx).entry.toNat)) sEnd.hi hiFull)
    (hmsz : memEnd.size = mem.size)
    (hrun : VM.runSafeSlow P sEnd.pc sEnd.hi sEnd.mem sEnd.stk sEnd.retCount ⟨m, hmEnd⟩ =
      VM.runSafeSlow P s.pc s.hi s.mem s.stk s.retCount ⟨n, hn⟩)
    (hpcScale : pcByte' = pcEnd * 8) (hsz : hiSkip.size = hiFull.size) {desc : SuperDesc}
    (hdescW : superDescOfOp?
      (pp.words[(pcByte >>> 3).toNat * 8]'(words_mul8_lt (checkPacked_sound hchk).1 hpc0lt)) =
      some desc)
    (hagree : LiveSkipAgree P pp hchk pcByte pcEnd hiFull hiSkip hsz desc) :
    ∃ (pc' : USize) (m' : Nat) (s' : VM.State) (hm' : VM.SafeHaltsIn P m' s'),
      pcByte' = pc' * 8 ∧ m' < n ∧ PackStateRel P s' ⟨pc', hiSkip, memEnd, bank⟩ ∧
        memEnd.size = mem.size ∧
      VM.runSafeSlow P s'.pc s'.hi s'.mem s'.stk s'.retCount ⟨m', hm'⟩ =
        VM.runSafeSlow P s.pc s.hi s.mem s.stk s.retCount ⟨n, hn⟩ := by
  have hge0' : (P.fns[idx]'hidx).entry.toNat ≤ (pcByte >>> 3).toNat := by rw [hpc0]; exact hge0
  have hlt0' : (pcByte >>> 3).toNat < (P.fns[idx]'hidx).entry.toNat +
    (P.fns[idx]'hidx).codeLen.toNat := by rw [hpc0]; exact hlt0
  have hgeE' : (P.fns[idx]'hidx).entry.toNat ≤ pcEnd.toNat := by rw [hpcEnd]; exact hgeEnd
  have hltE' : pcEnd.toNat < (P.fns[idx]'hidx).entry.toNat + (P.fns[idx]'hidx).codeLen.toNat := by
    rw [hpcEnd]; exact hltEnd
  have hsd := checkPacked_superDead_dirty hchk hidx
    (k := (pcByte >>> 3).toNat - (P.fns[idx]'hidx).entry.toNat) (by omega) (by omega) hpc0lt hdescW
  have hagSkip : FrameLiveAgree (P.fns[idx]'hidx).numSlots
    (fnLiveRow P idx (sEnd.pc.toNat - (P.fns[idx]'hidx).entry.toNat)) sEnd.hi hiSkip := by
    refine hagEnd.congr_right hsz fun sl hsl hlv h1 h2 => ?_
    have hlv' : liveBitGet ((computeLiveHintsBits P.fns (P.fns[idx]'hidx) (extractSlice P.code
      (P.fns[idx]'hidx))).getD
        (pcEnd.toNat - (P.fns[idx]'hidx).entry.toNat) #[]) sl.toNat = true := by
      rw [← hpcEnd] at hlv
      rw [hg.fnLiveRow_getD_eq_liveBitGet hidx (by omega) hsl] at hlv
      exact hlv
    exact hagree idx hidx hge0' hlt0' hgeE' hltE' hsd sl hsl hlv' h1 h2 hagEnd.hiB_lt
  exact ⟨pcEnd, m, sEnd, hmEnd, hpcScale, hsteps,
    ⟨hsp0.of_same_fn hidx hge0' hlt0' hgeE' hltE', hg, hpcEnd, hmemEnd, hrcEnd, hbkEnd, hstkEnd,
      idx, hidx, hgeEnd, hltEnd, hfnrcEnd, hagSkip⟩,
    hmsz, hrun⟩

private theorem packStepSpec_of_liveSteps2 {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp =
  true)
    {pcByte pcByte' pcEnd : USize} {hi mem hi1 mem1 hiFull hiSkip memEnd : ByteArray}
      {bank : CallBank}
    {hc0 : BankSafe P ⟨pcByte >>> 3, hi, mem, bank⟩} {hc1 : BankSafe P ⟨(pcByte >>> 3) + 1, hi1,
      mem1, bank⟩}
    (hcr0 : isCallOrRet (P.code[(pcByte >>> 3).toNat]'hc0.hpc) = false)
    (hstep0 : stepBank P ⟨pcByte >>> 3, hi, mem, bank⟩ hc0 =
      .next ((pcByte >>> 3) + 1) hi1 mem1 bank)
    (hcr1 : isCallOrRet (P.code[((pcByte >>> 3) + 1).toNat]'hc1.hpc) = false)
    (hstep1 : stepBank P ⟨(pcByte >>> 3) + 1, hi1, mem1, bank⟩ hc1 = .next pcEnd hiFull memEnd bank)
    (hpcScale : pcByte' = pcEnd * 8) (hsz : hiSkip.size = hiFull.size) {desc : SuperDesc}
    (hdescW : superDescOfOp?
      (pp.words[(pcByte >>> 3).toNat * 8]'(words_mul8_lt (checkPacked_sound hchk).1 hc0.hpc)) =
      some desc)
    (hagree : LiveSkipAgree P pp hchk pcByte pcEnd hiFull hiSkip hsz desc) :
    PackStepSpec P pcByte hi mem bank (.next pcByte' hiSkip memEnd bank) := by
  have hm := (checkPacked_sound hchk).1; intro pc n s hpcEq hn hsr
  have hpcSame : pc = pcByte >>> 3 := by
    rw [hpcEq, pack_pcByte_shr3 hm (packHaltsAt_bankHalts ⟨s, hn, hsr⟩).bankSafe.hpc]
  subst hpcSame
  obtain ⟨hsp0, hg, hpc0, hmem0, hrc0, hbk0, hstk0, idx, hidx, hge0, hlt0, hfnrc0, hag0⟩ := hsr
  obtain ⟨m1, s1, hm1, rfl, hpc1, hmem1, hrc1, hbk1, hstk1, hge1, hlt1, hfnrc1, hag1, hmsz1,
    hrun1⟩ :=
    liveStep_advance hg hn hpc0 hmem0 hrc0 hbk0 hstk0 hidx hge0 hlt0 hfnrc0 hag0 hcr0 hstep0
  obtain ⟨m2, s2, hm2, rfl, hpc2, hmem2, hrc2, hbk2, hstk2, hge2, hlt2, hfnrc2, hag2, hmsz2,
    hrun2⟩ :=
    liveStep_advance hg hm1 hpc1 hmem1 hrc1 hbk1 hstk1 hidx hge1 hlt1 hfnrc1 hag1 hcr1 hstep1
  exact packStepSpec_of_live_finish hchk hidx hsp0 hg hn hm2 (by omega) hpc0 hc0.hpc hge0 hlt0
    hpc2 hmem2 hrc2 hbk2 hstk2 hge2 hlt2 hfnrc2 hag2 (hmsz2.trans hmsz1) (hrun2.trans hrun1)
      hpcScale hsz hdescW hagree

private theorem packStepSpec_of_liveSteps3 {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp =
  true)
    {pcByte pcByte' pcEnd : USize} {hi mem hi1 mem1 hi2 mem2 hiFull hiSkip memEnd : ByteArray}
      {bank : CallBank}
    {hc0 : BankSafe P ⟨pcByte >>> 3, hi, mem, bank⟩} {hc1 : BankSafe P ⟨(pcByte >>> 3) + 1, hi1,
      mem1, bank⟩} {hc2 : BankSafe P ⟨(pcByte >>> 3) + 2, hi2, mem2, bank⟩}
    (hcr0 : isCallOrRet (P.code[(pcByte >>> 3).toNat]'hc0.hpc) = false)
    (hstep0 : stepBank P ⟨pcByte >>> 3, hi, mem, bank⟩ hc0 =
      .next ((pcByte >>> 3) + 1) hi1 mem1 bank)
    (hcr1 : isCallOrRet (P.code[((pcByte >>> 3) + 1).toNat]'hc1.hpc) = false)
    (hstep1 : stepBank P ⟨(pcByte >>> 3) + 1, hi1, mem1, bank⟩ hc1 =
      .next ((pcByte >>> 3) + 2) hi2 mem2 bank)
    (hcr2 : isCallOrRet (P.code[((pcByte >>> 3) + 2).toNat]'hc2.hpc) = false)
    (hstep2 : stepBank P ⟨(pcByte >>> 3) + 2, hi2, mem2, bank⟩ hc2 = .next pcEnd hiFull memEnd bank)
    (hpcScale : pcByte' = pcEnd * 8) (hsz : hiSkip.size = hiFull.size) {desc : SuperDesc}
    (hdescW : superDescOfOp?
      (pp.words[(pcByte >>> 3).toNat * 8]'(words_mul8_lt (checkPacked_sound hchk).1 hc0.hpc)) =
      some desc)
    (hagree : LiveSkipAgree P pp hchk pcByte pcEnd hiFull hiSkip hsz desc) :
    PackStepSpec P pcByte hi mem bank (.next pcByte' hiSkip memEnd bank) := by
  have hm := (checkPacked_sound hchk).1; intro pc n s hpcEq hn hsr
  have hpcSame : pc = pcByte >>> 3 := by
    rw [hpcEq, pack_pcByte_shr3 hm (packHaltsAt_bankHalts ⟨s, hn, hsr⟩).bankSafe.hpc]
  subst hpcSame
  obtain ⟨hsp0, hg, hpc0, hmem0, hrc0, hbk0, hstk0, idx, hidx, hge0, hlt0, hfnrc0, hag0⟩ := hsr
  obtain ⟨m1, s1, hm1, rfl, hpc1, hmem1, hrc1, hbk1, hstk1, hge1, hlt1, hfnrc1, hag1, hmsz1,
    hrun1⟩ :=
    liveStep_advance hg hn hpc0 hmem0 hrc0 hbk0 hstk0 hidx hge0 hlt0 hfnrc0 hag0 hcr0 hstep0
  obtain ⟨m2, s2, hm2, rfl, hpc2, hmem2, hrc2, hbk2, hstk2, hge2, hlt2, hfnrc2, hag2, hmsz2,
    hrun2⟩ :=
    liveStep_advance hg hm1 hpc1 hmem1 hrc1 hbk1 hstk1 hidx hge1 hlt1 hfnrc1 hag1 hcr1 hstep1
  obtain ⟨m3, s3, hm3, rfl, hpc3, hmem3, hrc3, hbk3, hstk3, hge3, hlt3, hfnrc3, hag3, hmsz3,
    hrun3⟩ :=
    liveStep_advance hg hm2 hpc2 hmem2 hrc2 hbk2 hstk2 hidx hge2 hlt2 hfnrc2 hag2 hcr2 hstep2
  exact packStepSpec_of_live_finish hchk hidx hsp0 hg hn hm3 (by omega) hpc0 hc0.hpc hge0 hlt0
    hpc3 hmem3 hrc3 hbk3 hstk3 hge3 hlt3 hfnrc3 hag3 (hmsz3.trans (hmsz2.trans hmsz1))
      (hrun3.trans (hrun2.trans hrun1)) hpcScale hsz hdescW hagree

private theorem us_add1_toNat {o : USize} {idx sz : Nat} (hz : sz < superWordsLimit)
  (hb : o.toNat + 8 ≤ sz) (hi : idx = o.toNat) :
    (o + 1).toNat = idx + 1 := by
  have h32 : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := USize.le_size; unfold superWordsLimit at hz
  have h1 : (1 : USize).toNat = 1 := by
    change 1 % USize.size = 1
    exact Nat.mod_eq_of_lt (by
      simpa [USize.size] using (by omega : 1 < 2 ^ System.Platform.numBits))
  rw [USize.toNat_add, h1, Nat.mod_eq_of_lt (by omega), hi]

private theorem sb1_step_eq {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp =
  true) {pcByte off : USize}
    {hf : off.toNat + 8 ≤ pp.words.size} (hz : pp.words.size < superWordsLimit)
    {k : Nat} (hlt : (pcByte >>> 3).toNat + k < P.code.size)
      (hoffEq : ((pcByte >>> 3).toNat + k) * 8 = off.toNat) :
    sb1 pp.words off hf hz =
      pp.words[((pcByte >>> 3).toNat + k) * 8 + 1]'(words_mul8_add1_lt (checkPacked_sound hchk).1
        hlt) := by
  change pp.words[(off + 1).toNat]'_ = _; congr 1; exact us_add1_toNat hz hf hoffEq

private theorem sb1_eq_words_get {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp =
  true) {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
    (hpB : PackHaltsByte P pcByte hi mem bank) {hf : pcByte.toNat + 8 ≤ pp.words.size}
      (hz : pp.words.size < superWordsLimit) :
    sb1 pp.words pcByte hf hz =
      pp.words[(pcByte >>> 3).toNat * 8 + 1]'(words_mul8_add1_lt (checkPacked_sound hchk).1
        (packHaltsByte_bankSafe (checkPacked_sound hchk).1 hpB).hpc) := by
  have hm := (checkPacked_sound hchk).1
  have hpcB := packHaltsByte_pcByte hm hpB
  have hpc := (packHaltsByte_bankSafe hm hpB).hpc
  exact sb1_step_eq hchk hz (k := 0) (by omega) (by rw [Nat.add_zero, ← pack_pc_mul8_toNat hm hpc,
    ← hpcB])

private theorem sb1_add8_eq_words_get {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp =
  true) {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
    (hpB : PackHaltsByte P pcByte hi mem bank) {hf : (pcByte + 8).toNat + 8 ≤ pp.words.size}
      (hz : pp.words.size < superWordsLimit) (h1lt : (pcByte >>> 3).toNat + 1 < P.code.size) :
    sb1 pp.words (pcByte + 8) hf hz =
      pp.words[((pcByte >>> 3).toNat + 1) * 8 + 1]'(words_mul8_add1_lt (checkPacked_sound hchk).1
        h1lt) := by
  have hm := (checkPacked_sound hchk).1; have hpcB := packHaltsByte_pcByte hm hpB
  exact sb1_step_eq hchk hz (k := 1) h1lt (by rw [show pcByte + (8 : USize) =
    ((pcByte >>> 3) + 1) * 8 by rw [pack_pcByte_add8_u,
      ← hpcB], pack_pc_mul8_toNat hm (by rw [pack_pc_add1_toNat hm h1lt]; exact h1lt),
        pack_pc_add1_toNat hm h1lt])

private theorem sb1_add16_eq_words_get {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp =
  true) {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
    (hpB : PackHaltsByte P pcByte hi mem bank) {hf : (pcByte + 16).toNat + 8 ≤ pp.words.size}
      (hz : pp.words.size < superWordsLimit) (h2lt : (pcByte >>> 3).toNat + 2 < P.code.size) :
    sb1 pp.words (pcByte + 16) hf hz =
      pp.words[((pcByte >>> 3).toNat + 2) * 8 + 1]'(words_mul8_add1_lt (checkPacked_sound hchk).1
        h2lt) := by
  have hm := (checkPacked_sound hchk).1; have hpcB := packHaltsByte_pcByte hm hpB
  exact sb1_step_eq hchk hz (k := 2) h2lt (by rw [show pcByte + (16 : USize) =
    ((pcByte >>> 3) + 2) * 8 by rw [pack_pcByte_add16_u,
      ← hpcB], pack_pc_mul8_toNat hm (by rw [pack_pc_add2_toNat hm h2lt]; exact h2lt),
        pack_pc_add2_toNat hm h2lt])

private theorem pb0_eq_words_get {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp =
  true) {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
    (hpB : PackHaltsByte P pcByte hi mem bank) {hf : pcByte.toNat + 8 ≤ pp.words.size} :
    pb0 pp.words hf =
      pp.words[(pcByte >>> 3).toNat * 8]'(words_mul8_lt (checkPacked_sound hchk).1
        (packHaltsByte_bankSafe (checkPacked_sound hchk).1 hpB).hpc) := by
  have hm := (checkPacked_sound hchk).1; have hpcB := packHaltsByte_pcByte hm hpB
  have hpc : (pcByte >>> 3).toNat < P.code.size := (packHaltsByte_bankSafe hm hpB).hpc
  change pp.words[pcByte.toNat]'_ = _
  congr 1
  exact (by rw [← pack_pc_mul8_toNat hm hpc, ← hpcB] : (pcByte >>> 3).toNat * 8 = pcByte.toNat).symm

private theorem pimm_ofNat_eq_simm_step {pp : PackedProg} {pcByte off : USize}
    {hf : off.toNat + 8 ≤ pp.words.size} (hz : pp.words.size < superWordsLimit)
    {k : Nat} (hoffEq : off.toNat = ((pcByte >>> 3).toNat + k) * 8)
    (hoff : (USize.ofNat (((pcByte >>> 3).toNat + k) * 8)).toNat + 8 ≤ pp.words.size) :
    pimm pp.words (USize.ofNat (((pcByte >>> 3).toNat + k) * 8)) hoff hz =
      simm pp.words off hf hz := by
  have h32 : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := USize.le_size; unfold superWordsLimit at hz
  have hof : USize.ofNat (((pcByte >>> 3).toNat + k) * 8) = off := by
    apply USize.toNat.inj; rw [hoffEq]
    change (((pcByte >>> 3).toNat + k) * 8) % USize.size = ((pcByte >>> 3).toNat + k) * 8
    exact Nat.mod_eq_of_lt (by simpa [USize.size] using (by omega : ((pcByte >>> 3).toNat + k) * 8 <
      2 ^ System.Platform.numBits))
  exact simm_off_eq hof hoff hf hz

private theorem pc_addK_toNat_of_lt {P : Prog} {pp : PackedProg} (hm : checkMeta P pp =
  true) {pc : USize} {k : Nat} (hk : k ≤ 3) (h : pc.toNat < P.code.size) :
    (pc + USize.ofNat k).toNat = pc.toNat + k := by
  have hc := checkMeta_code_lt hm; unfold packCodeLimit at hc
  have h32 : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := USize.le_size
  have hof : (USize.ofNat k).toNat = k := by
    change k % USize.size = k
    exact Nat.mod_eq_of_lt (by simpa [USize.size] using (by omega : k < 2 ^
      System.Platform.numBits))
  rw [USize.toNat_add, hof, Nat.mod_eq_of_lt (by omega)]

private theorem u8_op2_7_props {op : UInt8} (h : (op == 2 || op == 7) = true) :
    (op == 23 || op == 56) = false := by
  cases op with | ofBitVec op => revert op h; decide

private theorem superDeadAt_op2_7_dirty {op : UInt8} {k3 : BaseKind}
    {words : ByteArray} {codeSize : Nat} {hw : words.size = codeSize * 8}
    {hlt : words.size < packWordsLimit} {pc entry : Nat} {liveBits : Array (Array UInt64)}
    (hop : (op == 2 || op == 7) = true)
    (hsd : superDeadAt ⟨op, .triple .shlI64 .addM64 k3, .triShlAddLd,
      1⟩ words codeSize hw hlt pc entry liveBits = true) :
    ∃ h2 : pc + 2 < codeSize, words[pc * 8 + 1]'(by omega) = words[(pc + 1) * 8 + 1]'(by omega) ∨
      words[pc * 8 + 1]'(by omega) = words[(pc + 2) * 8 + 1]'(by omega) ∨
      (entry ≤ pc ∧ liveBitGet (liveBits.getD (pc - entry + 3) #[]) (words[pc * 8 +
        1]'(by omega)).toNat = false) := by
  have hnb := u8_op2_7_props hop
  unfold superDeadAt at hsd; dsimp only [SuperShape.len] at hsd
  simp only [show ((1 : UInt8) == 0) = false from rfl, show ((1 : UInt8) == 1) = true from rfl,
    hop, hnb, Bool.false_eq_true, ↓reduceIte] at hsd
  split at hsd
  · have h2lt : pc + 2 < codeSize := by omega
    simp only [h2lt, ↓reduceDIte] at hsd
    split at hsd
    · next hov =>
        simp only [Bool.or_eq_true, beq_iff_eq] at hov
        exact ⟨h2lt, hov.elim Or.inl (Or.inr ∘ Or.inl)⟩
    · split at hsd
      · next hge => simp only [Bool.not_eq_true'] at hsd; exact ⟨h2lt, Or.inr (Or.inr ⟨hge, hsd⟩)⟩
      · cases hsd
  · cases hsd

private theorem u8_op23_56_props {op : UInt8} (h : (op == 23 || op == 56) = true) :
    (op == 2 || op == 7) = false ∧ (149 ≤ op && op ≤ 155) = false := by
  cases op with | ofBitVec op => revert op h; decide

private theorem superDeadAt_skip1_br_dirty {desc : SuperDesc} {words : ByteArray} {codeSize : Nat}
  {hw : words.size = codeSize * 8} {hlt : words.size < packWordsLimit} {pc entry : Nat}
    {liveBits : Array (Array UInt64)}
    (hs1 : desc.skipDead = 1) (hL : desc.shape.len = 2)
    (hbr : (desc.op == 23 || desc.op == 56) = true)
    (hsd : superDeadAt desc words codeSize hw hlt pc entry liveBits = true) :
    ∃ (h1lt : pc + 1 < codeSize) (_ : entry ≤ pc),
      let offLast := USize.ofNat ((pc + 1) * 8)
      let hoffLast : offLast.toNat + 8 ≤ words.size := pack_ofNat_mul8_le (by omega) hlt
      let tgt := (pimm words offLast hoffLast hlt >>> 3).toNat
      liveBitGet (liveBits.getD (pc - entry + 2) #[]) (words[pc * 8 + 1]'(by omega)).toNat = false ∧
      entry ≤ tgt ∧ liveBitGet (liveBits.getD (tgt - entry) #[])
        (words[pc * 8 + 1]'(by omega)).toNat = false := by
  have ⟨hn27, hn149⟩ := u8_op23_56_props hbr
  unfold superDeadAt at hsd
  simp only [show (desc.skipDead == 0) = false by rw [hs1]; rfl, show (desc.skipDead == 1) =
    true by rw [hs1]; rfl,
    hn27, hn149, hbr, hL, Bool.false_eq_true, ↓reduceIte] at hsd
  split at hsd
  · split at hsd
    · next hge =>
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hsd
        exact ⟨by omega, hge, hsd.1.1, hsd.1.2, hsd.2⟩
    · cases hsd
  · cases hsd

private theorem u8_range149_155_props {op : UInt8} (h : (149 ≤ op && op ≤ 155) = true) :
    (op == 2 || op == 7) = false ∧ (op == 23 || op == 56) = false := by
  cases op with | ofBitVec op => revert op h; decide

private theorem superDeadAt_cmp_sel_dirty {op : UInt8} {k1 : BaseKind}
    {words : ByteArray} {codeSize : Nat} {hw : words.size = codeSize * 8}
    {hlt : words.size < packWordsLimit} {pc entry : Nat} {liveBits : Array (Array UInt64)}
    (hRange : (149 ≤ op && op ≤ 155) = true)
    (hsd : superDeadAt ⟨op, .pair k1 .select, .pairD1EqS2NeS3NeS4, 1⟩
      words codeSize hw hlt pc entry liveBits = true) :
    ∃ h1 : pc + 1 < codeSize,
      words[pc * 8 + 1]'(by omega) = words[(pc + 1) * 8 + 1]'(by omega) ∨
      (entry ≤ pc ∧ liveBitGet (liveBits.getD (pc - entry + 2) #[])
        (words[pc * 8 + 1]'(by omega)).toNat = false) := by
  have ⟨hn27, hnb⟩ := u8_range149_155_props hRange
  unfold superDeadAt at hsd; dsimp only [SuperShape.len] at hsd
  simp only [show ((1 : UInt8) == 0) = false from rfl, show ((1 : UInt8) == 1) = true from rfl,
    hn27, hRange, hnb, Bool.false_eq_true, ↓reduceIte] at hsd
  split at hsd
  · have h1lt : pc + 1 < codeSize := by omega
    split at hsd
    · next hov => exact ⟨h1lt, Or.inl (beq_iff_eq.mp hov)⟩
    · split at hsd
      · next hge => simp only [Bool.not_eq_true'] at hsd; exact ⟨h1lt, Or.inr ⟨hge, hsd⟩⟩
      · cases hsd
  · cases hsd

private theorem superDeadAt_op40_dirty {words : ByteArray} {codeSize : Nat} {hw : words.size =
  codeSize * 8} {hlt : words.size < packWordsLimit} {pc entry : Nat}
    {liveBits : Array (Array UInt64)}
    (hsd : superDeadAt ⟨40, .triple .addM64 .movI32 .st1, .triAddMovSt1,
      1⟩ words codeSize hw hlt pc entry liveBits = true) :
    ∃ (h2lt : pc + 2 < codeSize) (_ : entry ≤ pc), liveBitGet (liveBits.getD (pc - entry + 3) #[])
      (words[pc * 8 + 1]'(by omega)).toNat = false := by
  unfold superDeadAt at hsd; dsimp only [SuperShape.len] at hsd
  simp only [show ((1 : UInt8) == 0) = false from rfl, show ((1 : UInt8) == 1) = true from rfl,
    show ((40 : UInt8) == 2 || (40 : UInt8) == 7) = false from rfl,
    show (149 ≤ (40 : UInt8) && (40 : UInt8) ≤ 155) = false from rfl,
    show ((40 : UInt8) == 23 || (40 : UInt8) == 56) = false from rfl,
    Bool.false_eq_true, ↓reduceIte] at hsd
  split at hsd
  · split at hsd
    · next hge => simp only [Bool.not_eq_true'] at hsd; exact ⟨by omega, hge, hsd⟩
    · cases hsd
  · cases hsd

private theorem superDeadAt_op33_dirty {words : ByteArray} {codeSize : Nat} {hw : words.size =
  codeSize * 8} {hlt : words.size < packWordsLimit} {pc entry : Nat}
    {liveBits : Array (Array UInt64)}
    (hsd : superDeadAt ⟨33, .triple .addI32 .shlI64 .addM64, .triAddI32ShlAdd,
      3⟩ words codeSize hw hlt pc entry liveBits = true) :
    ∃ h2 : pc + 2 < codeSize,
      (words[pc * 8 + 1]'(by omega) = words[(pc + 2) * 8 + 1]'(by omega) ∧
        words[(pc + 1) * 8 + 1]'(by omega) = words[(pc + 2) * 8 + 1]'(by omega)) ∨
      (entry ≤ pc ∧
        (words[pc * 8 + 1]'(by omega) = words[(pc + 2) * 8 + 1]'(by omega) ∨
          liveBitGet (liveBits.getD (pc - entry + 3) #[]) (words[pc * 8 + 1]'(by omega)).toNat =
            false) ∧
        (words[(pc + 1) * 8 + 1]'(by omega) = words[(pc + 2) * 8 + 1]'(by omega) ∨
          liveBitGet (liveBits.getD (pc - entry + 3) #[])
            (words[(pc + 1) * 8 + 1]'(by omega)).toNat = false)) := by
  unfold superDeadAt at hsd; dsimp only [SuperShape.len] at hsd
  simp only [show ((3 : UInt8) == 0) = false from rfl, show ((3 : UInt8) == 1) = false from rfl,
    show ((3 : UInt8) == 3) = true from rfl,
    show ((33 : UInt8) == 33) = true from rfl, show ((33 : UInt8) == 71) =
      false from rfl, Bool.false_eq_true, Bool.true_and, ↓reduceIte] at hsd
  split at hsd
  · have h2lt : pc + 2 < codeSize := by omega
    simp only [h2lt, ↓reduceDIte] at hsd
    split at hsd
    · next hov => simp only [Bool.and_eq_true, beq_iff_eq] at hov; exact ⟨h2lt, Or.inl hov⟩
    · split at hsd
      · next hge =>
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hsd
          exact ⟨h2lt, Or.inr ⟨hge, hsd.1, hsd.2⟩⟩
      · cases hsd
  · cases hsd

private theorem superDeadAt_skip3_ft_dirty {desc : SuperDesc} {words : ByteArray} {codeSize : Nat}
  {hw : words.size = codeSize * 8} {hlt : words.size < packWordsLimit} {pc entry : Nat}
    {liveBits : Array (Array UInt64)}
    (hs3 : desc.skipDead = 3) (hL : desc.shape.len = 3) (hn33 : desc.op ≠ 33) (hn71 : desc.op ≠ 71)
    (hsd : superDeadAt desc words codeSize hw hlt pc entry liveBits = true) :
    ∃ (h2lt : pc + 2 < codeSize) (_ : entry ≤ pc),
      liveBitGet (liveBits.getD (pc - entry + 3) #[]) (words[pc * 8 + 1]'(by omega)).toNat = false ∧
      liveBitGet (liveBits.getD (pc - entry + 3) #[]) (words[(pc + 1) * 8 + 1]'(by omega)).toNat =
        false := by
  unfold superDeadAt at hsd
  simp only [show (desc.skipDead == 0) = false by rw [hs3]; rfl, show (desc.skipDead == 1) =
    false by rw [hs3]; rfl,
    show (desc.skipDead == 3) = true by rw [hs3]; rfl, beq_false_of_ne hn33, beq_false_of_ne hn71,
      hL,
    Bool.false_eq_true, Bool.false_and, Bool.false_or, ↓reduceIte] at hsd
  split at hsd
  · have h2lt : pc + 2 < codeSize := by omega
    simp only [h2lt, ↓reduceDIte] at hsd
    split at hsd
    · next hge =>
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hsd
        exact ⟨h2lt, hge, hsd.1, hsd.2⟩
    · cases hsd
  · cases hsd

private theorem superDeadAt_op71_dirty {words : ByteArray} {codeSize : Nat} {hw : words.size =
  codeSize * 8} {hlt : words.size < packWordsLimit} {pc entry : Nat}
    {liveBits : Array (Array UInt64)}
    (hsd : superDeadAt ⟨71, .triple .shlI32 .ld1x .jeqI8, .triOpLd1xBr,
      3⟩ words codeSize hw hlt pc entry liveBits = true) :
    ∃ (h2lt : pc + 2 < codeSize) (_ : entry ≤ pc),
      let offLast := USize.ofNat ((pc + 2) * 8)
      let hoffLast : offLast.toNat + 8 ≤ words.size := pack_ofNat_mul8_le (by omega) hlt
      let tgt := (pimm words offLast hoffLast hlt >>> 3).toNat
      liveBitGet (liveBits.getD (pc - entry + 3) #[]) (words[pc * 8 + 1]'(by omega)).toNat = false ∧
      liveBitGet (liveBits.getD (pc - entry + 3) #[]) (words[(pc + 1) * 8 + 1]'(by omega)).toNat =
        false ∧
      entry ≤ tgt ∧
      liveBitGet (liveBits.getD (tgt - entry) #[]) (words[pc * 8 + 1]'(by omega)).toNat = false ∧
      liveBitGet (liveBits.getD (tgt - entry) #[]) (words[(pc + 1) * 8 + 1]'(by omega)).toNat =
        false := by
  unfold superDeadAt at hsd; dsimp only [SuperShape.len] at hsd
  simp only [show ((3 : UInt8) == 0) = false from rfl, show ((3 : UInt8) == 1) = false from rfl,
    show ((3 : UInt8) == 3) = true from rfl,
    show ((71 : UInt8) == 33) = false from rfl, show ((71 : UInt8) == 71) =
      true from rfl, Bool.false_eq_true, Bool.false_and, Bool.false_or, ↓reduceIte] at hsd
  split at hsd
  · have h2lt : pc + 2 < codeSize := by omega
    simp only [h2lt, ↓reduceDIte] at hsd
    split at hsd
    · next hge =>
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hsd
        exact ⟨h2lt, hge, hsd.1.1.1.1, hsd.1.1.1.2, hsd.1.1.2, hsd.1.2, hsd.2⟩
    · cases hsd
  · cases hsd

/-! ## 3. Parameterized `chain2_*_sound` & `chain3_*_sound` Combinators -/

private theorem dead_d1_absurd {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp =
  true) {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
    (hpB : PackHaltsByte P pcByte hi mem bank) {hf1 : pcByte.toNat + 8 ≤ pp.words.size}
      (hz : pp.words.size < superWordsLimit) {row : Array UInt64}
    (hlv : liveBitGet row (ss1 pp.words pcByte hf1 hz).toNat = true)
    (hdead : liveBitGet row (pp.words[(pcByte >>> 3).toNat * 8 + 1]'(words_mul8_add1_lt
      (checkPacked_sound hchk).1
      (packHaltsByte_bankSafe (checkPacked_sound hchk).1 hpB).hpc)).toNat = false) : False := by
  have h1eq := sb1_eq_words_get hchk hpB (hf := hf1) hz
  have hd1 : (ss1 pp.words pcByte hf1 hz).toNat =
    (pp.words[(pcByte >>> 3).toNat * 8 + 1]'(words_mul8_add1_lt (checkPacked_sound hchk).1
      (packHaltsByte_bankSafe (checkPacked_sound hchk).1 hpB).hpc)).toNat := by
    change (sb1 pp.words pcByte hf1 hz).toUInt16.toNat = _; rw [UInt8.toNat_toUInt16, h1eq]
  rw [hd1, hdead] at hlv; cases hlv

private theorem dead_d2_absurd {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp =
  true) {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
    (hpB : PackHaltsByte P pcByte hi mem bank) {hf2 : (pcByte + 8).toNat + 8 ≤ pp.words.size}
      (hz : pp.words.size < superWordsLimit)
    (h1lt : (pcByte >>> 3).toNat + 1 < P.code.size) {row : Array UInt64}
    (hlv : liveBitGet row (ss1 pp.words (pcByte + 8) hf2 hz).toNat = true)
    (hdead : liveBitGet row (pp.words[((pcByte >>> 3).toNat + 1) * 8 + 1]'(words_mul8_add1_lt
      (checkPacked_sound hchk).1 h1lt)).toNat = false) : False := by
  have h2eq := sb1_add8_eq_words_get hchk hpB (hf := hf2) hz h1lt
  have hd2 : (ss1 pp.words (pcByte + 8) hf2 hz).toNat =
    (pp.words[((pcByte >>> 3).toNat + 1) * 8 + 1]'(words_mul8_add1_lt
      (checkPacked_sound hchk).1 h1lt)).toNat := by
    change (sb1 pp.words (pcByte + 8) hf2 hz).toUInt16.toNat = _; rw [UInt8.toNat_toUInt16, h2eq]
  rw [hd2, hdead] at hlv; cases hlv

private theorem cset2_skip_agree {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp =
  true) {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
    (hpB : PackHaltsByte P pcByte hi mem bank) {hf1 : pcByte.toNat + 8 ≤ pp.words.size}
      {hf2 : (pcByte + 8).toNat + 8 ≤ pp.words.size}
    (hz : pp.words.size < superWordsLimit) (h1lt : (pcByte >>> 3).toNat + 1 < P.code.size)
    {hhi : hi.size < USize.size} {v1 v2 : UInt64}
      {hd1 : Frame.SlotOk hi (ss1 pp.words pcByte hf1 hz)}
    {hd2 : Frame.SlotOk hi (ss1 pp.words (pcByte + 8) hf2 hz)} {row : Array UInt64} {sl : Slot}
    (hlv : liveBitGet row sl.toNat = true)
    (hdead1 : liveBitGet row (pp.words[(pcByte >>> 3).toNat * 8 + 1]'(words_mul8_add1_lt
      (checkPacked_sound hchk).1 (by omega))).toNat = false)
    (hdead2 : liveBitGet row (pp.words[((pcByte >>> 3).toNat + 1) * 8 + 1]'(words_mul8_add1_lt
      (checkPacked_sound hchk).1 h1lt)).toNat = false)
    {h1 : Frame.SlotOk (cset2 hi hhi (ss1 pp.words pcByte hf1 hz) (ss1 pp.words (pcByte + 8) hf2 hz)
      v1 v2 hd1 hd2) sl}
    {h2 : Frame.SlotOk hi sl} {hz1 : (cset2 hi hhi (ss1 pp.words pcByte hf1 hz) (ss1 pp.words
      (pcByte + 8) hf2 hz) v1 v2 hd1 hd2).size < USize.size}
    (hsz : hi.size = (cset2 hi hhi (ss1 pp.words pcByte hf1 hz) (ss1 pp.words (pcByte + 8) hf2 hz)
      v1 v2 hd1 hd2).size := cset2_size.symm) :
    Frame.get hi sl h2 (hsz ▸ hz1) =
      Frame.get (cset2 hi hhi (ss1 pp.words pcByte hf1 hz) (ss1 pp.words (pcByte + 8) hf2 hz) v1 v2
        hd1 hd2) sl h1 hz1 := by
  rw [frame_get_cset2_eq]
  have hne2 : sl ≠ ss1 pp.words (pcByte + 8) hf2 hz := fun heq =>
    by subst heq; exact dead_d2_absurd hchk hpB hz h1lt hlv hdead2
  have hne1 : sl ≠ ss1 pp.words pcByte hf1 hz := fun heq =>
    by subst heq; exact dead_d1_absurd hchk hpB hz hlv hdead1
  simp only [hne2, hne1, ↓reduceIte]

public theorem chain2_ft_sound {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp =
  true) {w : ByteArray} (hw : w = pp.words)
    {pcByte : USize} {hi mem : ByteArray} {bank : CallBank} {k1 k2 : BaseKind} {ch : SuperChain}
      {op : UInt8}
    (hpB : PackHaltsByte P pcByte hi mem bank) (hInv : Chain2Inv w pcByte hi mem k1 k2 ch)
    (hOp : pb0 w hInv.props.2.2.2.1 = op) (hdesc : superDescOfOp? op = some ⟨op, .pair k1 k2, ch,
      0⟩)
    {hi1 mem1 hi2 mem2 hiOut memOut : ByteArray} (hhi1 : hi1.size < USize.size)
      (hmem1 : mem1.size < USize.size)
    (haux1 : VM.stepSafeAux ⟨#[], #[], #[], #[], #[], 0, 0⟩ #[] rfl (pcByte >>> 3) hi mem
      ⟨[], [], 0, 0⟩ hInv.props.2.1 hInv.props.1 superNilPoolOk
      false (fun hm => Bool.noConfusion hm)
        (decodeBaseWord k1 w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1) hInv.h1 =
          .next ((pcByte >>> 3) + 1) hi1 mem1 ⟨[], [], 0, 0⟩)
    (haux2 : VM.stepSafeAux ⟨#[], #[], #[], #[], #[], 0, 0⟩ #[] rfl ((pcByte >>> 3) + 1) hi1 mem1
        ⟨[], [], 0,
      0⟩ hmem1 hhi1 superNilPoolOk
      false (fun hm => Bool.noConfusion hm)
        (decodeBaseWord k2 w (pcByte + 8) hInv.props.2.2.2.2 hInv.props.2.2.1)
          (hInv.h2 haux1) = .next ((pcByte >>> 3) + 2) hi2 mem2 ⟨[], [], 0, 0⟩)
    (hhiEq : hi2 = hiOut) (hmemEq : mem2 = memOut) :
    PackStepSpec P pcByte hi mem bank (.next (pcByte + 16) hiOut memOut bank) := by
  have hpcB := packHaltsByte_pcByte (checkPacked_sound hchk).1 hpB
  obtain ⟨_, _, _, _, _, hrel, _⟩ := pair_bankSteps hchk hw hpB hInv hOp hdesc hhi1 hmem1 haux1
    haux2
  exact of_packedStepRel_pcByte hchk (by rw [pack_pcByte_add16_u,
    ← hpcB]) (packedStepRel_congr_next rfl hhiEq hmemEq hrel)

public theorem chain2_jmp_sound {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp =
  true) {w : ByteArray} (hw : w = pp.words)
    {pcByte : USize} {hi mem : ByteArray} {bank : CallBank} {k1 : BaseKind} {op : UInt8}
    (hpB : PackHaltsByte P pcByte hi mem bank) (hInv : Chain2Inv w pcByte hi mem k1 .jmp .none)
    (hOp : pb0 w hInv.props.2.2.2.1 = op) (hdesc : superDescOfOp? op = some ⟨op, .pair k1 .jmp,
      .none, 0⟩)
    {hi1 mem1 : ByteArray} (hhi1 : hi1.size < USize.size) (hmem1 : mem1.size < USize.size)
    (haux1 : VM.stepSafeAux ⟨#[], #[], #[], #[], #[], 0, 0⟩ #[] rfl (pcByte >>> 3) hi mem
      ⟨[], [], 0, 0⟩ hInv.props.2.1 hInv.props.1 superNilPoolOk
      false (fun hm => Bool.noConfusion hm)
        (decodeBaseWord k1 w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1) hInv.h1 =
          .next ((pcByte >>> 3) + 1) hi1 mem1 ⟨[], [], 0, 0⟩) :
    PackStepSpec P pcByte hi mem bank (.next (simm w (pcByte + 8) hInv.props.2.2.2.2
      hInv.props.2.2.1).toUSize hi1 mem1 bank) := by
  obtain ⟨_, _, _, _, _, hrel, hal⟩ :=
    pair_bankSteps hchk hw hpB hInv hOp hdesc hhi1 hmem1 haux1
      (aux_jmp (hhi := hhi1) (hmem := hmem1) (hInv.h2 haux1))
  exact of_packedStepRel_pcByte hchk (hal rfl).symm hrel

public theorem chain2_br_sound {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp =
  true) {w : ByteArray} (hw : w = pp.words)
    {pcByte : USize} {hi mem : ByteArray} {bank : CallBank} {k1 k2 : BaseKind} {ch : SuperChain}
      {op : UInt8}
    (hpB : PackHaltsByte P pcByte hi mem bank) (hInv : Chain2Inv w pcByte hi mem k1 k2 ch)
    (hOp : pb0 w hInv.props.2.2.2.1 = op) (hdesc : superDescOfOp? op = some ⟨op, .pair k1 k2, ch,
      0⟩) (hbr2 : k2.isFallthrough = false)
    {hi1 mem1 hi2 mem2 : ByteArray} {pc2 : USize} (hhi1 : hi1.size < USize.size)
      (hmem1 : mem1.size < USize.size)
    (haux1 : VM.stepSafeAux ⟨#[], #[], #[], #[], #[], 0, 0⟩ #[] rfl (pcByte >>> 3) hi mem
      ⟨[], [], 0, 0⟩ hInv.props.2.1 hInv.props.1 superNilPoolOk
      false (fun hm => Bool.noConfusion hm)
        (decodeBaseWord k1 w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1) hInv.h1 =
          .next ((pcByte >>> 3) + 1) hi1 mem1 ⟨[], [], 0, 0⟩)
    (haux2 : VM.stepSafeAux ⟨#[], #[], #[], #[], #[], 0, 0⟩ #[] rfl ((pcByte >>> 3) + 1) hi1 mem1
        ⟨[], [], 0,
      0⟩ hmem1 hhi1 superNilPoolOk
      false (fun hm => Bool.noConfusion hm)
        (decodeBaseWord k2 w (pcByte + 8) hInv.props.2.2.2.2 hInv.props.2.2.1)
          (hInv.h2 haux1) = .next pc2 hi2 mem2 ⟨[], [], 0, 0⟩)
    (cond : Prop) [Decidable cond]
    (hpcEq : pc2 = if cond then (simm w (pcByte + 8) hInv.props.2.2.2.2 hInv.props.2.2.1 >>>
      3).toUSize else (pcByte >>> 3) + 2) :
    PackStepSpec P pcByte hi mem bank
      (.next (if cond then (simm w (pcByte + 8) hInv.props.2.2.2.2 hInv.props.2.2.1).toUSize else
        pcByte + 16) hi2 mem2 bank) := by
  have hpcB := packHaltsByte_pcByte (checkPacked_sound hchk).1 hpB
  obtain ⟨_, _, _, _, _, hrel, hal⟩ := pair_bankSteps hchk hw hpB hInv hOp hdesc hhi1 hmem1 haux1
    haux2
  have hrel' := packedStepRel_congr_next hpcEq rfl rfl hrel
  by_cases hc : cond
  · simp only [hc, ↓reduceIte]
    exact of_packedStepRel_pcByte hchk (hal hbr2).symm (packedStepRel_congr_next (by simp only [hc,
      ↓reduceIte]) rfl rfl hrel')
  · simp only [hc, ↓reduceIte]
    exact of_packedStepRel_pcByte hchk (by rw [pack_pcByte_add16_u,
      ← hpcB]) (packedStepRel_congr_next (by simp only [hc, ↓reduceIte]) rfl rfl hrel')

public theorem chain2_st4_sound {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp =
  true) {w : ByteArray} (hw : w = pp.words)
    {pcByte : USize} {hi mem : ByteArray} {bank : CallBank} {k1 : BaseKind} {op : UInt8}
    (hpB : PackHaltsByte P pcByte hi mem bank)
      (hInv : Chain2Inv w pcByte hi mem k1 .st4 .pairD1EqS1NeS2)
    (hOp : pb0 w hInv.props.2.2.2.1 = op) (hdesc : superDescOfOp? op = some ⟨op, .pair k1 .st4,
      .pairD1EqS1NeS2, 0⟩)
    {v1 : UInt64} {hd1 : Frame.SlotOk hi (ss1 w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1)}
    (haux1 : VM.stepSafeAux ⟨#[], #[], #[], #[], #[], 0, 0⟩ #[] rfl (pcByte >>> 3) hi mem
      ⟨[], [], 0, 0⟩ hInv.props.2.1 hInv.props.1 superNilPoolOk
      false (fun hm => Bool.noConfusion hm)
        (decodeBaseWord k1 w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1) hInv.h1 =
      .next ((pcByte >>> 3) + 1) (Frame.set hi (ss1 w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1) v1
        hd1 hInv.props.1) mem ⟨[], [], 0, 0⟩)
    {ha2Ok : Frame.SlotOk hi (ss2 w (pcByte + 8) hInv.props.2.2.2.2 hInv.props.2.2.1)}
    {haddr : (Frame.get hi (ss2 w (pcByte + 8) hInv.props.2.2.2.2 hInv.props.2.2.1) ha2Ok
      hInv.props.1).toUSize.toNat + 3 < mem.size} :
    PackStepSpec P pcByte hi mem bank
      (.next (pcByte + 16) (Frame.set hi (ss1 w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1) v1 hd1
        hInv.props.1)
        (st4 mem (Frame.get hi (ss2 w (pcByte + 8) hInv.props.2.2.2.2 hInv.props.2.2.1) ha2Ok
          hInv.props.1).toUSize v1 haddr hInv.props.2.1) bank) := by
  have hch := hInv.hch
  simp only [checkSuperChainPairBytes, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hch
  have hs2 := hInv.h2 haux1; have hhi1 := set_lt_of_safe hs2
  have haux2 := aux_step2 (aux_st4 (hhi := hhi1) (hmem := hInv.props.2.1) hs2)
  exact chain2_ft_sound hchk hw hpB hInv hOp hdesc hhi1 hInv.props.2.1 haux1 haux2 rfl
    (cst4_congr (frame_get_set_other' (chain_u8_toUInt16_ne hch.2) ha2Ok (hs' := aux_ok hs2.2.1)
      (hhi' := hhi1))
      (frame_get_set_same' (chain_u8_toUInt16_eq hch.1.symm) (hs := aux_ok hs2.1) (hhi' := hhi1)))

public theorem chain3_ft_sound {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp =
  true) {w : ByteArray} (hw : w = pp.words)
    {pcByte : USize} {hi mem : ByteArray} {bank : CallBank} {k1 k2 k3 : BaseKind} {ch : SuperChain}
      {op : UInt8}
    (hpB : PackHaltsByte P pcByte hi mem bank) (hInv : Chain3Inv w pcByte hi mem k1 k2 k3 ch)
    (hOp : pb0 w hInv.props.2.2.2.1 = op) (hdesc : superDescOfOp? op = some ⟨op, .triple k1 k2 k3,
      ch, 0⟩)
    {hi1 mem1 hi2 mem2 hi3 mem3 hiOut memOut : ByteArray} (hhi1 : hi1.size < USize.size)
      (hmem1 : mem1.size < USize.size)
    (hhi2 : hi2.size < USize.size) (hmem2 : mem2.size < USize.size)
    (haux1 : VM.stepSafeAux ⟨#[], #[], #[], #[], #[], 0, 0⟩ #[] rfl (pcByte >>> 3) hi mem
      ⟨[], [], 0, 0⟩ hInv.props.2.1 hInv.props.1 superNilPoolOk
      false (fun hm => Bool.noConfusion hm)
        (decodeBaseWord k1 w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1) hInv.h1 =
          .next ((pcByte >>> 3) + 1) hi1 mem1 ⟨[], [], 0, 0⟩)
    (haux2 : VM.stepSafeAux ⟨#[], #[], #[], #[], #[], 0, 0⟩ #[] rfl ((pcByte >>> 3) + 1) hi1 mem1
        ⟨[], [], 0,
      0⟩ hmem1 hhi1 superNilPoolOk
      false (fun hm => Bool.noConfusion hm)
        (decodeBaseWord k2 w (pcByte + 8) hInv.props.2.2.2.2.1 hInv.props.2.2.1)
          (hInv.h2 haux1) = .next ((pcByte >>> 3) + 2) hi2 mem2 ⟨[], [], 0, 0⟩)
    (haux3 : VM.stepSafeAux ⟨#[], #[], #[], #[], #[], 0, 0⟩ #[] rfl ((pcByte >>> 3) + 2) hi2 mem2
        ⟨[], [], 0,
      0⟩ hmem2 hhi2 superNilPoolOk
      false (fun hm => Bool.noConfusion hm)
        (decodeBaseWord k3 w (pcByte + 16) hInv.props.2.2.2.2.2 hInv.props.2.2.1)
          (hInv.h3 hhi1 hmem1 haux1 haux2) = .next ((pcByte >>> 3) + 3) hi3 mem3
            ⟨[], [], 0, 0⟩)
    (hhiEq : hi3 = hiOut) (hmemEq : mem3 = memOut) :
    PackStepSpec P pcByte hi mem bank (.next (pcByte + 24) hiOut memOut bank) := by
  have hpcB := packHaltsByte_pcByte (checkPacked_sound hchk).1 hpB
  obtain ⟨_, _, _, _, _, _, _, _, hrel, _⟩ :=
    triple_bankSteps hchk hw hpB hInv hOp hdesc hhi1 hmem1 hhi2 hmem2 haux1 haux2 haux3
  exact of_packedStepRel_pcByte hchk (by rw [pack_pcByte_add24_u,
    ← hpcB]) (packedStepRel_congr_next rfl hhiEq hmemEq hrel)

public theorem chain3_jmp_sound {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp =
  true) {w : ByteArray} (hw : w = pp.words)
    {pcByte : USize} {hi mem : ByteArray} {bank : CallBank} {k1 k2 : BaseKind} {op : UInt8}
    (hpB : PackHaltsByte P pcByte hi mem bank) (hInv : Chain3Inv w pcByte hi mem k1 k2 .jmp .none)
    (hOp : pb0 w hInv.props.2.2.2.1 = op) (hdesc : superDescOfOp? op = some ⟨op, .triple k1 k2 .jmp,
      .none, 0⟩)
    {hi1 mem1 hi2 mem2 : ByteArray} (hhi1 : hi1.size < USize.size) (hmem1 : mem1.size < USize.size)
    (hhi2 : hi2.size < USize.size) (hmem2 : mem2.size < USize.size)
    (haux1 : VM.stepSafeAux ⟨#[], #[], #[], #[], #[], 0, 0⟩ #[] rfl (pcByte >>> 3) hi mem
      ⟨[], [], 0, 0⟩ hInv.props.2.1 hInv.props.1 superNilPoolOk
      false (fun hm => Bool.noConfusion hm)
        (decodeBaseWord k1 w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1) hInv.h1 =
          .next ((pcByte >>> 3) + 1) hi1 mem1 ⟨[], [], 0, 0⟩)
    (haux2 : VM.stepSafeAux ⟨#[], #[], #[], #[], #[], 0, 0⟩ #[] rfl ((pcByte >>> 3) + 1) hi1 mem1
        ⟨[], [], 0,
      0⟩ hmem1 hhi1 superNilPoolOk
      false (fun hm => Bool.noConfusion hm)
        (decodeBaseWord k2 w (pcByte + 8) hInv.props.2.2.2.2.1 hInv.props.2.2.1)
          (hInv.h2 haux1) = .next ((pcByte >>> 3) + 2) hi2 mem2 ⟨[], [], 0, 0⟩) :
    PackStepSpec P pcByte hi mem bank (.next (simm w (pcByte + 16) hInv.props.2.2.2.2.2
      hInv.props.2.2.1).toUSize hi2 mem2 bank) := by
  obtain ⟨_, _, _, _, _, _, _, _, hrel, hal⟩ :=
    triple_bankSteps hchk hw hpB hInv hOp hdesc hhi1 hmem1 hhi2 hmem2 haux1 haux2
      (aux_jmp (hhi := hhi2) (hmem := hmem2) (hInv.h3 hhi1 hmem1 haux1 haux2))
  exact of_packedStepRel_pcByte hchk (hal rfl).symm hrel

public theorem chain3_br_sound {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp =
  true) {w : ByteArray} (hw : w = pp.words)
    {pcByte : USize} {hi mem : ByteArray} {bank : CallBank} {k1 k2 k3 : BaseKind} {ch : SuperChain}
      {op : UInt8}
    (hpB : PackHaltsByte P pcByte hi mem bank) (hInv : Chain3Inv w pcByte hi mem k1 k2 k3 ch)
    (hOp : pb0 w hInv.props.2.2.2.1 = op) (hdesc : superDescOfOp? op = some ⟨op, .triple k1 k2 k3,
      ch, 0⟩) (hbr3 : k3.isFallthrough = false)
    {hi1 mem1 hi2 mem2 hi3 mem3 hiOut : ByteArray} {pc3 : USize} (hhi1 : hi1.size < USize.size)
      (hmem1 : mem1.size < USize.size)
    (hhi2 : hi2.size < USize.size) (hmem2 : mem2.size < USize.size)
    (haux1 : VM.stepSafeAux ⟨#[], #[], #[], #[], #[], 0, 0⟩ #[] rfl (pcByte >>> 3) hi mem
      ⟨[], [], 0, 0⟩ hInv.props.2.1 hInv.props.1 superNilPoolOk
      false (fun hm => Bool.noConfusion hm)
        (decodeBaseWord k1 w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1) hInv.h1 =
          .next ((pcByte >>> 3) + 1) hi1 mem1 ⟨[], [], 0, 0⟩)
    (haux2 : VM.stepSafeAux ⟨#[], #[], #[], #[], #[], 0, 0⟩ #[] rfl ((pcByte >>> 3) + 1) hi1 mem1
        ⟨[], [], 0,
      0⟩ hmem1 hhi1 superNilPoolOk
      false (fun hm => Bool.noConfusion hm)
        (decodeBaseWord k2 w (pcByte + 8) hInv.props.2.2.2.2.1 hInv.props.2.2.1)
          (hInv.h2 haux1) = .next ((pcByte >>> 3) + 2) hi2 mem2 ⟨[], [], 0, 0⟩)
    (haux3 : VM.stepSafeAux ⟨#[], #[], #[], #[], #[], 0, 0⟩ #[] rfl ((pcByte >>> 3) + 2) hi2 mem2
        ⟨[], [], 0,
      0⟩ hmem2 hhi2 superNilPoolOk
      false (fun hm => Bool.noConfusion hm)
        (decodeBaseWord k3 w (pcByte + 16) hInv.props.2.2.2.2.2 hInv.props.2.2.1)
          (hInv.h3 hhi1 hmem1 haux1 haux2) = .next pc3 hi3 mem3 ⟨[], [], 0, 0⟩)
    (cond : Prop) [Decidable cond]
    (hpcEq : pc3 = if cond then (simm w (pcByte + 16) hInv.props.2.2.2.2.2 hInv.props.2.2.1 >>>
        3).toUSize else (pcByte >>> 3) + 3)
    (hhiEq : hi3 = hiOut) :
    PackStepSpec P pcByte hi mem bank
      (.next (if cond then (simm w (pcByte + 16) hInv.props.2.2.2.2.2
        hInv.props.2.2.1).toUSize else pcByte + 24) hiOut mem3 bank) := by
  have hpcB := packHaltsByte_pcByte (checkPacked_sound hchk).1 hpB
  obtain ⟨_, _, _, _, _, _, _, _, hrel, hal⟩ :=
    triple_bankSteps hchk hw hpB hInv hOp hdesc hhi1 hmem1 hhi2 hmem2 haux1 haux2 haux3
  have hrel' := packedStepRel_congr_next hpcEq hhiEq rfl hrel
  by_cases hc : cond
  · simp only [hc, ↓reduceIte]
    exact of_packedStepRel_pcByte hchk (hal hbr3).symm
      (packedStepRel_congr_next (by simp only [hc, ↓reduceIte]) rfl rfl hrel')
  · simp only [hc, ↓reduceIte]
    exact of_packedStepRel_pcByte hchk (by rw [pack_pcByte_add24_u, ← hpcB])
      (packedStepRel_congr_next (by simp only [hc, ↓reduceIte]) rfl rfl hrel')

public theorem chain2_skip1_cmp_jnz_sound {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp =
  true) {w : ByteArray} (hw : w = pp.words)
    {pcByte : USize} {hi mem : ByteArray} {bank : CallBank} {k1 : BaseKind} {op : UInt8}
    (hpB : PackHaltsByte P pcByte hi mem bank)
    (hInv : Chain2Inv w pcByte hi mem k1 .jnz .pairD1EqS1) (hOp : pb0 w hInv.props.2.2.2.1 = op)
    (hdesc : superDescOfOp? op = some ⟨op, .pair k1 .jnz, .pairD1EqS1,
      1⟩) (_hne2 : op ≠ 2) (hbrOp : (op == 23 || op == 56) = true)
    (cond : Prop) [Decidable cond] {hd1 : Frame.SlotOk hi (ss1 w pcByte hInv.props.2.2.2.1
      hInv.props.2.2.1)}
    (haux1 : VM.stepSafeAux ⟨#[], #[], #[], #[], #[], 0, 0⟩ #[] rfl (pcByte >>> 3) hi mem
      ⟨[], [], 0, 0⟩ hInv.props.2.1 hInv.props.1 superNilPoolOk
      false (fun hm => Bool.noConfusion hm)
        (decodeBaseWord k1 w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1) hInv.h1 =
      .next ((pcByte >>> 3) + 1) (Frame.set hi (ss1 w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1)
        (if cond then 1 else 0) hd1 hInv.props.1) mem ⟨[], [], 0, 0⟩) :
    PackStepOutSpec P w pcByte hi mem bank
      (if cond then .next (simm w (pcByte + 8) hInv.props.2.2.2.2 hInv.props.2.2.1).toUSize hi mem
        bank
       else .next (pcByte + 16) hi mem bank) := by
  subst hw; have hm := (checkPacked_sound hchk).1; have hpcB := packHaltsByte_pcByte hm hpB
  have hch := hInv.hch; simp only [checkSuperChainPairBytes, beq_iff_eq] at hch
  have hs2 := hInv.h2 haux1; have hhi1 := set_lt_of_safe hs2
  have haux2 := aux_br_step2 (aux_jnz (hhi := hhi1) (hmem := hInv.props.2.1) hs2)
  obtain ⟨hc1, hcr0, hstep0, hcr1, hstep1, _, hal⟩ :=
    pair_bankSteps hchk rfl hpB hInv hOp hdesc hhi1 hInv.props.2.1 haux1 haux2
  have hpc0 : (pcByte >>> 3).toNat < P.code.size := (packHaltsByte_bankSafe hm hpB).hpc
  have hdescW : superDescOfOp?
      (pp.words[(pcByte >>> 3).toNat * 8]'(words_mul8_lt hm hpc0)) =
      some ⟨op, .pair k1 .jnz, .pairD1EqS1, 1⟩ := by
        rw [← pb0_eq_words_get hchk hpB (hf := hInv.props.2.2.2.1), hOp]; exact hdesc
  have hcVal : Frame.get _ (ss1 pp.words (pcByte + 8) hInv.props.2.2.2.2 hInv.props.2.2.1)
    (aux_ok hs2) hhi1 = (if cond then 1 else 0) :=
    frame_get_set_same' (chain_u8_toUInt16_eq hch.symm)
  by_cases hc : cond
  · dsimp only [PackStepOutSpec]; simp only [hc, ↓reduceIte]
    have hstep1' := stepBank_congr_next (pc2 := (simm pp.words (pcByte + 8) hInv.props.2.2.2.2
      hInv.props.2.2.1 >>> 3).toUSize) (by rw [hcVal]; simp [hc]) rfl rfl hstep1
    refine packStepSpec_of_liveSteps2 hchk hcr0 hstep0 hcr1 hstep1'
      (hal rfl).symm (Frame.set_size _ _ _ _ _).symm hdescW
      fun idx hidx hge0 hlt0 hge2 hlt2 hsd sl hsl hlv h1 h2 hz1 => ?_
    by_cases hsd1 : sl = ss1 pp.words pcByte hInv.props.2.2.2.1 hInv.props.2.2.1
    · exfalso; subst hsd1
      obtain ⟨h1lt, _, _, _, hdeadTgt⟩ := superDeadAt_skip1_br_dirty rfl rfl hbrOp hsd
      have ho2 : (pcByte + 8).toNat = ((pcByte >>> 3).toNat + 1) * 8 := by
        rw [show pcByte + (8 : USize) = ((pcByte >>> 3) + 1) * 8 by rw [pack_pcByte_add8_u,
          ← hpcB],
            pack_pc_mul8_toNat hm (by rw [pack_pc_add1_toNat hm h1lt]; exact h1lt),
              pack_pc_add1_toNat hm h1lt]
      have hpimm := pimm_ofNat_eq_simm_step (hf := hInv.props.2.2.2.2) hInv.props.2.2.1 (k := 1)
        ho2
        (pack_ofNat_mul8_le (by have := checkMeta_words_size hm; omega) (checkMeta_words_lt hm))
      rw [UInt32.toNat_toUSize, ← hpimm] at hlv
      exact dead_d1_absurd hchk hpB hInv.props.2.2.1 hlv hdeadTgt
    · exact (frame_get_set_other' (Ne.symm hsd1) h2).symm
  · dsimp only [PackStepOutSpec]; simp only [hc, ↓reduceIte]
    have hstep1' := stepBank_congr_next (pc2 := (pcByte >>> 3) + 2) (by rw [hcVal]; simp [hc]) rfl
      rfl hstep1
    refine packStepSpec_of_liveSteps2 hchk hcr0 hstep0 hcr1 hstep1'
      (by rw [pack_pcByte_add16_u, ← hpcB]) (Frame.set_size _ _ _ _ _).symm hdescW
      fun idx hidx hge0 hlt0 hge2 hlt2 hsd sl hsl hlv h1 h2 hz1 => ?_
    by_cases hsd1 : sl = ss1 pp.words pcByte hInv.props.2.2.2.1 hInv.props.2.2.1
    · exfalso; subst hsd1
      obtain ⟨_, _, hdeadFt, _, _⟩ := superDeadAt_skip1_br_dirty rfl rfl hbrOp hsd
      have hpc2 : ((pcByte >>> 3) + 2).toNat = (pcByte >>> 3).toNat + 2 :=
        pc_addK_toNat_of_lt hm (k := 2) (by omega) hpc0
      rw [show ((pcByte >>> 3) + 2).toNat - (P.fns[idx]'hidx).entry.toNat =
        (pcByte >>> 3).toNat - (P.fns[idx]'hidx).entry.toNat + 2 by omega] at hlv
      exact dead_d1_absurd hchk hpB hInv.props.2.2.1 hlv hdeadFt
    · exact (frame_get_set_other' (Ne.symm hsd1) h2).symm

public theorem chain3_skip3_st_sound {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp =
  true) {w : ByteArray} (hw : w = pp.words)
    {pcByte : USize} {hi mem : ByteArray} {bank : CallBank} {k1 k2 k3 : BaseKind} {ch : SuperChain}
      {op : UInt8}
    (hpB : PackHaltsByte P pcByte hi mem bank)
    (hInv : Chain3Inv w pcByte hi mem k1 k2 k3 ch) (hOp : pb0 w hInv.props.2.2.2.1 = op)
    (hdesc : superDescOfOp? op = some ⟨op, .triple k1 k2 k3, ch,
      3⟩) (hne33 : op ≠ 33) (hne71 : op ≠ 71)
    {hi1 hi2 mem3 memOut : ByteArray} {v1 v2 : UInt64}
    {hd1 : Frame.SlotOk hi (ss1 w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1)}
    {hd2 : Frame.SlotOk hi (ss1 w (pcByte + 8) hInv.props.2.2.2.2.1 hInv.props.2.2.1)}
    (hhi1 : hi1.size < USize.size) (hhi2 : hi2.size < USize.size)
    (haux1 : VM.stepSafeAux ⟨#[], #[], #[], #[], #[], 0, 0⟩ #[] rfl (pcByte >>> 3) hi mem
      ⟨[], [], 0, 0⟩ hInv.props.2.1 hInv.props.1 superNilPoolOk
      false (fun hm => Bool.noConfusion hm)
        (decodeBaseWord k1 w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1) hInv.h1 =
          .next ((pcByte >>> 3) + 1) hi1 mem ⟨[], [], 0, 0⟩)
    (haux2 : VM.stepSafeAux ⟨#[], #[], #[], #[], #[], 0, 0⟩ #[] rfl ((pcByte >>> 3) + 1) hi1 mem
        ⟨[], [], 0,
      0⟩ hInv.props.2.1 hhi1 superNilPoolOk
      false (fun hm => Bool.noConfusion hm)
        (decodeBaseWord k2 w (pcByte + 8) hInv.props.2.2.2.2.1 hInv.props.2.2.1)
          (hInv.h2 haux1) = .next ((pcByte >>> 3) + 2) hi2 mem ⟨[], [], 0, 0⟩)
    (haux3 : VM.stepSafeAux ⟨#[], #[], #[], #[], #[], 0, 0⟩ #[] rfl ((pcByte >>> 3) + 2) hi2 mem
        ⟨[], [], 0,
      0⟩ hInv.props.2.1 hhi2 superNilPoolOk
      false (fun hm => Bool.noConfusion hm)
        (decodeBaseWord k3 w (pcByte + 16) hInv.props.2.2.2.2.2 hInv.props.2.2.1)
          (hInv.h3 hhi1 hInv.props.2.1 haux1 haux2) =
            .next ((pcByte >>> 3) + 3) hi2 mem3 ⟨[], [], 0, 0⟩)
    (hhi2Eq : hi2 = cset2 hi hInv.props.1 (ss1 w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1) (ss1 w
      (pcByte + 8) hInv.props.2.2.2.2.1 hInv.props.2.2.1) v1 v2 hd1 hd2)
    (hmemEq : mem3 = memOut) :
    PackStepSpec P pcByte hi mem bank (.next (pcByte + 24) hi memOut bank) := by
  subst hw; have hm := (checkPacked_sound hchk).1; have hpcB := packHaltsByte_pcByte hm hpB
  obtain ⟨hc1, hc2, hcr0, hstep0, hcr1, hstep1, hcr2, hstep2, _, _⟩ :=
    triple_bankSteps hchk rfl hpB hInv hOp hdesc hhi1 hInv.props.2.1 hhi2 hInv.props.2.1 haux1
      haux2 haux3
  have hpc0 : (pcByte >>> 3).toNat < P.code.size := (packHaltsByte_bankSafe hm hpB).hpc
  have hdescW : superDescOfOp?
      (pp.words[(pcByte >>> 3).toNat * 8]'(words_mul8_lt hm hpc0)) =
      some ⟨op, .triple k1 k2 k3, ch, 3⟩ := by
        rw [← pb0_eq_words_get hchk hpB (hf := hInv.props.2.2.2.1), hOp]; exact hdesc
  refine packStepSpec_of_liveSteps3 hchk hcr0 hstep0 hcr1 hstep1 hcr2
    (stepBank_congr_next rfl hhi2Eq hmemEq hstep2) (by rw [pack_pcByte_add24_u,
      ← hpcB]) cset2_size.symm hdescW
    fun idx hidx hge0 hlt0 hge3 hlt3 hsd sl hsl hlv h1 h2 hz1 => ?_
  obtain ⟨h2lt, _, hdead1, hdead2⟩ := superDeadAt_skip3_ft_dirty rfl rfl hne33 hne71 hsd
  have hpc3 : ((pcByte >>> 3) + 3).toNat = (pcByte >>> 3).toNat + 3 :=
    pc_addK_toNat_of_lt hm (k := 3) (by omega) hpc0
  rw [show ((pcByte >>> 3) + 3).toNat - (P.fns[idx]'hidx).entry.toNat =
    (pcByte >>> 3).toNat - (P.fns[idx]'hidx).entry.toNat + 3 by omega] at hlv
  exact cset2_skip_agree hchk hpB hInv.props.2.2.1 (by omega) hlv hdead1 hdead2

public theorem chain3_skip1_op40_sound {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp =
  true) {w : ByteArray} (hw : w = pp.words)
    {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
      (hpB : PackHaltsByte P pcByte hi mem bank)
    (hInv : Chain3Inv w pcByte hi mem .addM64 .movI32 .st1 .triAddMovSt1)
      (hOp : pb0 w hInv.props.2.2.2.1 = 40)
    {hi1 hi2 mem3 memOut : ByteArray} {v1 v2 : UInt64}
    {hd1 : Frame.SlotOk hi (ss1 w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1)}
    {hd2 : Frame.SlotOk hi (ss1 w (pcByte + 8) hInv.props.2.2.2.2.1 hInv.props.2.2.1)}
      (hhi1 : hi1.size < USize.size) (hhi2 : hi2.size < USize.size)
    (haux1 : VM.stepSafeAux ⟨#[], #[], #[], #[], #[], 0, 0⟩ #[] rfl (pcByte >>> 3) hi mem
      ⟨[], [], 0, 0⟩ hInv.props.2.1 hInv.props.1 superNilPoolOk false
        (fun hm => Bool.noConfusion hm)
        (decodeBaseWord .addM64 w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1) hInv.h1 =
          .next ((pcByte >>> 3) + 1) hi1 mem ⟨[], [], 0, 0⟩)
    (haux2 : VM.stepSafeAux ⟨#[], #[], #[], #[], #[], 0, 0⟩ #[] rfl ((pcByte >>> 3) + 1) hi1 mem
        ⟨[], [], 0,
      0⟩ hInv.props.2.1 hhi1 superNilPoolOk false (fun hm => Bool.noConfusion hm)
        (decodeBaseWord .movI32 w (pcByte + 8) hInv.props.2.2.2.2.1 hInv.props.2.2.1)
          (hInv.h2 haux1) = .next ((pcByte >>> 3) + 2) hi2 mem ⟨[], [], 0, 0⟩)
    (haux3 : VM.stepSafeAux ⟨#[], #[], #[], #[], #[], 0, 0⟩ #[] rfl ((pcByte >>> 3) + 2) hi2 mem
        ⟨[], [], 0,
      0⟩ hInv.props.2.1 hhi2 superNilPoolOk false (fun hm => Bool.noConfusion hm)
        (decodeBaseWord .st1 w (pcByte + 16) hInv.props.2.2.2.2.2 hInv.props.2.2.1)
          (hInv.h3 hhi1 hInv.props.2.1 haux1 haux2) =
            .next ((pcByte >>> 3) + 3) hi2 mem3 ⟨[], [], 0, 0⟩)
    (hhi2Eq : hi2 = cset2 hi hInv.props.1 (ss1 w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1) (ss1 w
      (pcByte + 8) hInv.props.2.2.2.2.1 hInv.props.2.2.1) v1 v2 hd1 hd2)
    (hmemEq : mem3 = memOut) :
    PackStepSpec P pcByte hi mem bank (.next (pcByte + 24) (Frame.set hi (ss1 w (pcByte + 8)
      hInv.props.2.2.2.2.1 hInv.props.2.2.1) v2 hd2 hInv.props.1) memOut bank) := by
  subst hw; have hm := (checkPacked_sound hchk).1; have hpcB := packHaltsByte_pcByte hm hpB
  obtain ⟨hc1, hc2, hcr0, hstep0, hcr1, hstep1, hcr2, hstep2, _, _⟩ :=
    triple_bankSteps hchk rfl hpB hInv hOp (sd := 1) rfl hhi1 hInv.props.2.1 hhi2 hInv.props.2.1
      haux1 haux2 haux3
  have hpc0 : (pcByte >>> 3).toNat < P.code.size := (packHaltsByte_bankSafe hm hpB).hpc
  have hdescW : superDescOfOp?
      (pp.words[(pcByte >>> 3).toNat * 8]'(words_mul8_lt hm hpc0)) =
      some ⟨40, .triple .addM64 .movI32 .st1, .triAddMovSt1, 1⟩ := by
        rw [← pb0_eq_words_get hchk hpB (hf := hInv.props.2.2.2.1), hOp]; rfl
  refine packStepSpec_of_liveSteps3 hchk hcr0 hstep0 hcr1 hstep1 hcr2
    (stepBank_congr_next rfl hhi2Eq hmemEq hstep2)
    (by rw [pack_pcByte_add24_u, ← hpcB]) (by rw [Frame.set_size,
      cset2_size]) hdescW fun idx hidx hge0 hlt0 hge3 hlt3 hsd sl hsl hlv h1 h2 hz1 => ?_
  rw [frame_get_set_eq, frame_get_cset2_eq]
  by_cases hs2eq : sl = ss1 pp.words (pcByte + 8) hInv.props.2.2.2.2.1 hInv.props.2.2.1
  · simp only [hs2eq, ↓reduceIte]
  · simp only [hs2eq, ↓reduceIte]
    by_cases hs1eq : sl = ss1 pp.words pcByte hInv.props.2.2.2.1 hInv.props.2.2.1
    · exfalso; subst hs1eq; obtain ⟨_, _, hdead1⟩ := superDeadAt_op40_dirty hsd
      have hpc3 : ((pcByte >>> 3) + 3).toNat = (pcByte >>> 3).toNat + 3 :=
        pc_addK_toNat_of_lt hm (k := 3) (by omega) hpc0
      rw [show ((pcByte >>> 3) + 3).toNat - (P.fns[idx]'hidx).entry.toNat =
        (pcByte >>> 3).toNat - (P.fns[idx]'hidx).entry.toNat + 3 by omega] at hlv
      exact dead_d1_absurd hchk hpB hInv.props.2.2.1 hlv hdead1
    · simp only [hs1eq, ↓reduceIte]

public theorem chain3_skip3_op33_sound {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp =
  true) {w : ByteArray} (hw : w = pp.words)
    {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
      (hpB : PackHaltsByte P pcByte hi mem bank)
    (hInv : Chain3Inv w pcByte hi mem .addI32 .shlI64 .addM64 .triAddI32ShlAdd)
      (hOp : pb0 w hInv.props.2.2.2.1 = 33)
    {hi1 hi2 hi3 : ByteArray} {v1 v2 v3 : UInt64}
    {hd1 : Frame.SlotOk hi (ss1 w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1)}
    {hd2 : Frame.SlotOk hi (ss1 w (pcByte + 8) hInv.props.2.2.2.2.1 hInv.props.2.2.1)}
    {hd3 : Frame.SlotOk hi (ss1 w (pcByte + 16) hInv.props.2.2.2.2.2 hInv.props.2.2.1)}
      (hhi1 : hi1.size < USize.size) (hhi2 : hi2.size < USize.size)
    (haux1 : VM.stepSafeAux ⟨#[], #[], #[], #[], #[], 0, 0⟩ #[] rfl (pcByte >>> 3) hi mem
      ⟨[], [], 0, 0⟩ hInv.props.2.1 hInv.props.1 superNilPoolOk false
        (fun hm => Bool.noConfusion hm)
        (decodeBaseWord .addI32 w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1) hInv.h1 =
          .next ((pcByte >>> 3) + 1) hi1 mem ⟨[], [], 0, 0⟩)
    (haux2 : VM.stepSafeAux ⟨#[], #[], #[], #[], #[], 0, 0⟩ #[] rfl ((pcByte >>> 3) + 1) hi1 mem
        ⟨[], [], 0,
      0⟩ hInv.props.2.1 hhi1 superNilPoolOk false (fun hm => Bool.noConfusion hm)
        (decodeBaseWord .shlI64 w (pcByte + 8) hInv.props.2.2.2.2.1 hInv.props.2.2.1)
          (hInv.h2 haux1) = .next ((pcByte >>> 3) + 2) hi2 mem ⟨[], [], 0, 0⟩)
    (haux3 : VM.stepSafeAux ⟨#[], #[], #[], #[], #[], 0, 0⟩ #[] rfl ((pcByte >>> 3) + 2) hi2 mem
        ⟨[], [], 0,
      0⟩ hInv.props.2.1 hhi2 superNilPoolOk false (fun hm => Bool.noConfusion hm)
        (decodeBaseWord .addM64 w (pcByte + 16) hInv.props.2.2.2.2.2 hInv.props.2.2.1)
          (hInv.h3 hhi1 hInv.props.2.1 haux1 haux2) =
            .next ((pcByte >>> 3) + 3) hi3 mem ⟨[], [], 0, 0⟩)
    (hfullEq : hi3 = cset3 hi hInv.props.1 (ss1 w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1) (ss1 w
      (pcByte + 8) hInv.props.2.2.2.2.1 hInv.props.2.2.1)
        (ss1 w (pcByte + 16) hInv.props.2.2.2.2.2 hInv.props.2.2.1) v1 v2 v3 hd1 hd2 hd3) :
    PackStepSpec P pcByte hi mem bank (.next (pcByte + 24) (Frame.set hi (ss1 w (pcByte + 16)
      hInv.props.2.2.2.2.2 hInv.props.2.2.1) v3 hd3 hInv.props.1) mem bank) := by
  subst hw; have hm := (checkPacked_sound hchk).1; have hpcB := packHaltsByte_pcByte hm hpB
  obtain ⟨hc1, hc2, hcr0, hstep0, hcr1, hstep1, hcr2, hstep2, _, _⟩ :=
    triple_bankSteps hchk rfl hpB hInv hOp (sd := 3) rfl hhi1 hInv.props.2.1 hhi2 hInv.props.2.1
      haux1 haux2 haux3
  have hpc0 : (pcByte >>> 3).toNat < P.code.size := (packHaltsByte_bankSafe hm hpB).hpc
  have hdescW : superDescOfOp?
      (pp.words[(pcByte >>> 3).toNat * 8]'(words_mul8_lt hm hpc0)) =
      some ⟨33, .triple .addI32 .shlI64 .addM64, .triAddI32ShlAdd, 3⟩ := by
        rw [← pb0_eq_words_get hchk hpB (hf := hInv.props.2.2.2.1), hOp]; rfl
  refine packStepSpec_of_liveSteps3 hchk hcr0 hstep0 hcr1 hstep1 hcr2
    (stepBank_congr_next rfl hfullEq rfl hstep2)
    (by rw [pack_pcByte_add24_u, ← hpcB]) (by rw [Frame.set_size,
      cset3_size]) hdescW fun idx hidx hge0 hlt0 hge3 hlt3 hsd sl hsl hlv h1 h2 hz1 => ?_
  rw [frame_get_set_eq, frame_get_cset3_eq]
  by_cases hs3eq : sl = ss1 pp.words (pcByte + 16) hInv.props.2.2.2.2.2 hInv.props.2.2.1
  · simp only [hs3eq, ↓reduceIte]
  · simp only [hs3eq, ↓reduceIte]
    obtain ⟨h2lt, hcases⟩ := superDeadAt_op33_dirty hsd
    have h1eq := sb1_eq_words_get hchk hpB (hf := hInv.props.2.2.2.1) hInv.props.2.2.1
    have h2eq := sb1_add8_eq_words_get hchk hpB (hf := hInv.props.2.2.2.2.1) hInv.props.2.2.1
      (by omega)
    have h3eq := sb1_add16_eq_words_get hchk hpB (hf := hInv.props.2.2.2.2.2) hInv.props.2.2.1
      h2lt
    have hpc3 : ((pcByte >>> 3) + 3).toNat = (pcByte >>> 3).toNat + 3 :=
      pc_addK_toNat_of_lt hm (k := 3) (by omega) hpc0
    have hoff : ((pcByte >>> 3) + 3).toNat - (P.fns[idx]'hidx).entry.toNat =
      (pcByte >>> 3).toNat - (P.fns[idx]'hidx).entry.toNat + 3 := by omega
    by_cases hs2eq : sl = ss1 pp.words (pcByte + 8) hInv.props.2.2.2.2.1 hInv.props.2.2.1
    · exfalso; subst hs2eq
      rcases hcases with ⟨_, h23⟩ | ⟨_, _, h23 | hdead2⟩
      · exact hs3eq (chain_u8_toUInt16_eq (h2eq.trans (h23.trans h3eq.symm)))
      · exact hs3eq (chain_u8_toUInt16_eq (h2eq.trans (h23.trans h3eq.symm)))
      · rw [hoff] at hlv; exact dead_d2_absurd hchk hpB hInv.props.2.2.1 (by omega) hlv hdead2
    · simp only [hs2eq, ↓reduceIte]
      by_cases hs1eq : sl = ss1 pp.words pcByte hInv.props.2.2.2.1 hInv.props.2.2.1
      · exfalso; subst hs1eq
        rcases hcases with ⟨h13, _⟩ | ⟨_, h13 | hdead1, _⟩
        · exact hs3eq (chain_u8_toUInt16_eq (h1eq.trans (h13.trans h3eq.symm)))
        · exact hs3eq (chain_u8_toUInt16_eq (h1eq.trans (h13.trans h3eq.symm)))
        · rw [hoff] at hlv; exact dead_d1_absurd hchk hpB hInv.props.2.2.1 hlv hdead1
      · simp only [hs1eq, ↓reduceIte]

public theorem chain3_skip3_op71_sound {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp =
  true) {w : ByteArray} (hw : w = pp.words)
    {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
      (hpB : PackHaltsByte P pcByte hi mem bank)
    (hInv : Chain3Inv w pcByte hi mem .shlI32 .ld1x .jeqI8 .triOpLd1xBr)
      (hOp : pb0 w hInv.props.2.2.2.1 = 71)
    {hi1 hi2 : ByteArray} {pc3 : USize} {v1 v2 : UInt64}
    {hd1 : Frame.SlotOk hi (ss1 w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1)}
    {hd2 : Frame.SlotOk hi (ss1 w (pcByte + 8) hInv.props.2.2.2.2.1 hInv.props.2.2.1)}
      (hhi1 : hi1.size < USize.size) (hhi2 : hi2.size < USize.size)
    (haux1 : VM.stepSafeAux ⟨#[], #[], #[], #[], #[], 0, 0⟩ #[] rfl (pcByte >>> 3) hi mem
      ⟨[], [], 0, 0⟩ hInv.props.2.1 hInv.props.1 superNilPoolOk false
        (fun hm => Bool.noConfusion hm)
        (decodeBaseWord .shlI32 w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1) hInv.h1 =
          .next ((pcByte >>> 3) + 1) hi1 mem ⟨[], [], 0, 0⟩)
    (haux2 : VM.stepSafeAux ⟨#[], #[], #[], #[], #[], 0, 0⟩ #[] rfl ((pcByte >>> 3) + 1) hi1 mem
        ⟨[], [], 0,
      0⟩ hInv.props.2.1 hhi1 superNilPoolOk false (fun hm => Bool.noConfusion hm)
        (decodeBaseWord .ld1x w (pcByte + 8) hInv.props.2.2.2.2.1 hInv.props.2.2.1)
          (hInv.h2 haux1) = .next ((pcByte >>> 3) + 2) hi2 mem ⟨[], [], 0, 0⟩)
    (haux3 : VM.stepSafeAux ⟨#[], #[], #[], #[], #[], 0, 0⟩ #[] rfl ((pcByte >>> 3) + 2) hi2 mem
        ⟨[], [], 0,
      0⟩ hInv.props.2.1 hhi2 superNilPoolOk false (fun hm => Bool.noConfusion hm)
        (decodeBaseWord .jeqI8 w (pcByte + 16) hInv.props.2.2.2.2.2 hInv.props.2.2.1)
          (hInv.h3 hhi1 hInv.props.2.1 haux1 haux2) = .next pc3 hi2 mem ⟨[], [], 0, 0⟩)
    (cond : Bool) (hpcEq : pc3 = if cond =
      true then (simm w (pcByte + 16) hInv.props.2.2.2.2.2 hInv.props.2.2.1 >>>
        3).toUSize else (pcByte >>> 3) + 3)
    (hhi2Eq : hi2 = cset2 hi hInv.props.1 (ss1 w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1) (ss1 w
      (pcByte + 8) hInv.props.2.2.2.2.1 hInv.props.2.2.1) v1 v2 hd1 hd2) :
    PackStepOutSpec P w pcByte hi mem bank
      (if cond = true then .next (simm w (pcByte + 16) hInv.props.2.2.2.2.2
        hInv.props.2.2.1).toUSize hi mem bank else .next (pcByte + 24) hi mem bank) := by
  subst hw; have hm := (checkPacked_sound hchk).1; have hpcB := packHaltsByte_pcByte hm hpB
  obtain ⟨hc1, hc2, hcr0, hstep0, hcr1, hstep1, hcr2, hstep2, _, hal⟩ :=
    triple_bankSteps hchk rfl hpB hInv hOp (sd := 3) rfl hhi1 hInv.props.2.1 hhi2 hInv.props.2.1
      haux1 haux2 haux3
  have hpc0 : (pcByte >>> 3).toNat < P.code.size := (packHaltsByte_bankSafe hm hpB).hpc
  have hdescW : superDescOfOp?
      (pp.words[(pcByte >>> 3).toNat * 8]'(words_mul8_lt hm hpc0)) =
      some ⟨71, .triple .shlI32 .ld1x .jeqI8, .triOpLd1xBr, 3⟩ := by
        rw [← pb0_eq_words_get hchk hpB (hf := hInv.props.2.2.2.1), hOp]; rfl
  have hstep2' := stepBank_congr_next hpcEq hhi2Eq rfl hstep2
  cases hc : cond with
  | true =>
    dsimp only [PackStepOutSpec]; simp only [↓reduceIte]
    have hstep2t := stepBank_congr_next (pc2 := (simm pp.words (pcByte + 16) hInv.props.2.2.2.2.2
      hInv.props.2.2.1 >>> 3).toUSize) (by simp only [hc, ↓reduceIte]) rfl rfl hstep2'
    refine packStepSpec_of_liveSteps3 hchk hcr0 hstep0 hcr1 hstep1 hcr2
      hstep2t (hal rfl).symm cset2_size.symm hdescW
      fun idx hidx hge0 hlt0 hge3 hlt3 hsd sl hsl hlv h1 h2 hz1 => ?_
    obtain ⟨h2lt, _, _, _, _, hdead1T, hdead2T⟩ := superDeadAt_op71_dirty hsd
    have ho3 : (pcByte + 16).toNat = ((pcByte >>> 3).toNat + 2) * 8 := by
      rw [show pcByte + (16 : USize) = ((pcByte >>> 3) + 2) * 8 by rw [pack_pcByte_add16_u,
        ← hpcB],
          pack_pc_mul8_toNat hm (by rw [pack_pc_add2_toNat hm h2lt]; exact h2lt),
            pack_pc_add2_toNat hm h2lt]
    have hpimm := pimm_ofNat_eq_simm_step (hf := hInv.props.2.2.2.2.2) hInv.props.2.2.1 (k := 2)
      ho3
      (pack_ofNat_mul8_le (by have := checkMeta_words_size hm; omega) (checkMeta_words_lt hm))
    rw [UInt32.toNat_toUSize, ← hpimm] at hlv
    exact cset2_skip_agree hchk hpB hInv.props.2.2.1 (by omega) hlv hdead1T hdead2T
  | false =>
    dsimp only [PackStepOutSpec]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hstep2f := stepBank_congr_next (pc2 := (pcByte >>> 3) + 3) (by simp only [hc,
      Bool.false_eq_true, ↓reduceIte]) rfl rfl hstep2'
    refine packStepSpec_of_liveSteps3 hchk hcr0 hstep0 hcr1 hstep1 hcr2
      hstep2f (by rw [pack_pcByte_add24_u, ← hpcB]) cset2_size.symm hdescW
      fun idx hidx hge0 hlt0 hge3 hlt3 hsd sl hsl hlv h1 h2 hz1 => ?_
    obtain ⟨h2lt, _, hdead1F, hdead2F, _, _, _⟩ := superDeadAt_op71_dirty hsd
    have hpc3 : ((pcByte >>> 3) + 3).toNat = (pcByte >>> 3).toNat + 3 :=
      pc_addK_toNat_of_lt hm (k := 3) (by omega) hpc0
    rw [show ((pcByte >>> 3) + 3).toNat - (P.fns[idx]'hidx).entry.toNat =
      (pcByte >>> 3).toNat - (P.fns[idx]'hidx).entry.toNat + 3 by omega] at hlv
    exact cset2_skip_agree hchk hpB hInv.props.2.2.1 (by omega) hlv hdead1F hdead2F

/-! ## 4. Soundness of Primary & Pair Superinstruction Executors (`15` ops) -/

local macro "cok" h:term : tactic =>
  `(tactic| (have h_ := $h; dsimp only [VM.InstrSafe, decodeBaseWord, Frame.SlotOk] at h_ ⊢;
             (try rw [Frame.set_size] at h_); (try rw [Frame.set_size] at h_); exact h_))

public theorem execSup5_sound {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp =
  true) {w : ByteArray} (hw : w = pp.words)
    {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
      (hpB : PackHaltsByte P pcByte hi mem bank)
    (hInv : Chain2Inv w pcByte hi mem .shlI64 .addM64 .pairD1EqS3NeS2)
      (hOp : pb0 w hInv.props.2.2.2.1 = 5)
    {pcFall : USize} (hpcFall : pcFall = pcByte + 16) :
    PackStepOutSpec P w pcByte hi mem bank
      (execSup5 w pcByte pcFall hi mem hInv
        fun pc' hi' mem' => .next pc' hi' mem' bank) := by
  have hch := hInv.hch
  simp only [checkSuperChainPairBytes, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hch
  have haux1 := aux_shlI64 (hhi := hInv.props.1) (hmem := hInv.props.2.1) hInv.h1
  have hs2 := hInv.h2 haux1; have hhi1 := set_lt_of_safe hs2
  have haux2 := aux_step2 (aux_addM64 (hhi := hhi1) (hmem := hInv.props.2.1) hs2)
  have ha2Ok : Frame.SlotOk hi (ss2 w (pcByte + 8) hInv.props.2.2.2.2 hInv.props.2.2.1) := by
    cok hs2.2.1
  subst hpcFall; dsimp only [execSup5, PackStepOutSpec]
  exact chain2_ft_sound hchk hw hpB hInv hOp rfl hhi1 hInv.props.2.1 haux1 haux2
    (cset2_congr rfl (chain_bin_congr (· + ·) (frame_get_set_other' (chain_u8_toUInt16_ne hch.2)
      ha2Ok (hs' := aux_ok hs2.2.1) (hhi' := hhi1))
      (frame_get_set_same' (chain_u8_toUInt16_eq hch.1.symm) (hs := aux_ok hs2.2.2) (hhi' :=
        hhi1)))) rfl

public theorem execSup7_sound {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp =
  true) {w : ByteArray} (hw : w = pp.words)
    {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
      (hpB : PackHaltsByte P pcByte hi mem bank)
    (hInv : Chain3Inv w pcByte hi mem .shlI64 .addM64 .ld4 .triShlAddLd)
      (hOp : pb0 w hInv.props.2.2.2.1 = 7)
    {pcFall : USize} (hpcFall : pcFall = pcByte + 24) :
    PackStepOutSpec P w pcByte hi mem bank
      (execSup7 w pcByte pcFall hi mem hInv
        fun pc' hi' mem' => .next pc' hi' mem' bank) := by
  subst hw; have hm := (checkPacked_sound hchk).1; have hpcB := packHaltsByte_pcByte hm hpB
  have hch := hInv.hch
  simp only [checkSuperChainTripleBytes, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hch
  have haux1 := aux_shlI64 (hhi := hInv.props.1) (hmem := hInv.props.2.1) hInv.h1
  have hs2 := hInv.h2 haux1; have hhi1 := set_lt_of_safe hs2
  have haux2 := aux_step2 (aux_addM64 (hhi := hhi1) (hmem := hInv.props.2.1) hs2)
  have hs3 := hInv.h3 hhi1 hInv.props.2.1 haux1 haux2; have hhi2 := set_lt_of_safe hs3
  have haux3 := aux_step3 (aux_ld4 (hhi := hhi2) (hmem := hInv.props.2.1) hs3)
  obtain ⟨hc1, hc2, hcr0, hstep0, hcr1, hstep1, hcr2, hstep2, _, _⟩ :=
    triple_bankSteps hchk rfl hpB hInv hOp (sd := 1) rfl hhi1 hInv.props.2.1 hhi2 hInv.props.2.1
      haux1 haux2 haux3
  have ha2Ok : Frame.SlotOk hi (ss2 pp.words (pcByte + 8) hInv.props.2.2.2.2.1 hInv.props.2.2.1) :=
    by cok hs2.2.1
  have hd2Ok : Frame.SlotOk hi (ss1 pp.words (pcByte + 8) hInv.props.2.2.2.2.1 hInv.props.2.2.1) :=
    by cok hs2.1
  have hd3Ok : Frame.SlotOk hi (ss1 pp.words (pcByte + 16) hInv.props.2.2.2.2.2 hInv.props.2.2.1) :=
    by cok hs3.1
  have hv2Eq := chain_bin_congr (· + ·) (frame_get_set_other' (chain_u8_toUInt16_ne hch.1.2) ha2Ok
    (hs' := aux_ok hs2.2.1) (hhi' := hhi1))
    (frame_get_set_same' (chain_u8_toUInt16_eq hch.1.1.symm) (hs := aux_ok hs2.2.2) (hhi' := hhi1))
  have ha3Eq := frame_get_set2_same_add (hd2 := aux_ok hs2.1) (hs2 := aux_ok hs3.2.1) (hhi2 := hhi2)
    (chain_u8_toUInt16_eq hch.2.symm) (chain_u8_toUInt16_ne hch.1.2)
      (chain_u8_toUInt16_eq hch.1.1.symm) ha2Ok
  let d1 := ss1 pp.words pcByte hInv.props.2.2.2.1 hInv.props.2.2.1
  let d2 := ss1 pp.words (pcByte + 8) hInv.props.2.2.2.2.1 hInv.props.2.2.1
  let d3 := ss1 pp.words (pcByte + 16) hInv.props.2.2.2.2.2 hInv.props.2.2.1
  let v1 := Frame.get hi (ss2 pp.words pcByte hInv.props.2.2.2.1 hInv.props.2.2.1) hInv.h1.2
    hInv.props.1 <<< (sb3 pp.words pcByte hInv.props.2.2.2.1 hInv.props.2.2.1).toUInt64
  let v2 := Frame.get hi (ss2 pp.words (pcByte + 8) hInv.props.2.2.2.2.1 hInv.props.2.2.1) ha2Ok
    hInv.props.1 + v1
  have haddr3 : v2.toUSize.toNat + 3 < mem.size := chain_addr_eq ha3Eq (hs3.2.2 hhi2 hs3.2.1)
  let v3 := ld4 mem v2.toUSize haddr3 hInv.props.2.1
  have hstep2' := stepBank_congr_next rfl
    (cset3_congr (hd0' := hInv.h1.1) (hd1' := hd2Ok) (hd2' := hd3Ok) rfl hv2Eq (cld4_congr (hb :=
      haddr3) ha3Eq)) rfl hstep2
  have hpc0 : (pcByte >>> 3).toNat < P.code.size := (packHaltsByte_bankSafe hm hpB).hpc
  have hdescW : superDescOfOp?
      (pp.words[(pcByte >>> 3).toNat * 8]'(words_mul8_lt hm hpc0)) =
      some ⟨7, .triple .shlI64 .addM64 .ld4, .triShlAddLd, 1⟩ := by
        rw [← pb0_eq_words_get hchk hpB (hf := hInv.props.2.2.2.1), hOp]; rfl
  subst hpcFall; dsimp only [execSup7, PackStepOutSpec]
  refine packStepSpec_of_liveSteps3 hchk hcr0 hstep0 hcr1 hstep1 hcr2 hstep2'
    (by rw [pack_pcByte_add24_u, ← hpcB]) (by rw [cset2_size,
      cset3_size]) hdescW fun idx hidx hge0 hlt0 hge3 hlt3 hsd sl hsl hlv h1 h2 hz1 => ?_
  rw [frame_get_cset2_eq, frame_get_cset3_eq]
  change (if sl = d3 then v3 else if sl = d2 then v2 else Frame.get hi sl _ _) =
    (if sl = d3 then v3 else if sl = d2 then v2 else if sl = d1 then v1 else Frame.get hi sl _ _)
  by_cases hs3eq : sl = d3
  · simp only [hs3eq, ↓reduceIte]
  · simp only [hs3eq, ↓reduceIte]
    by_cases hs2eq : sl = d2
    · simp only [hs2eq, ↓reduceIte]
    · simp only [hs2eq, ↓reduceIte]
      by_cases hs1eq : sl = d1
      · exfalso; subst hs1eq
        obtain ⟨h2lt, hov⟩ := superDeadAt_op2_7_dirty rfl hsd
        have h1eq := sb1_eq_words_get hchk hpB (hf := hInv.props.2.2.2.1) hInv.props.2.2.1
        have h2eq := sb1_add8_eq_words_get hchk hpB (hf := hInv.props.2.2.2.2.1) hInv.props.2.2.1
          (by omega)
        have h3eq := sb1_add16_eq_words_get hchk hpB (hf := hInv.props.2.2.2.2.2) hInv.props.2.2.1
          h2lt
        rcases hov with h12 | h13 | ⟨_, hdead⟩
        · exact hs2eq (chain_u8_toUInt16_eq (h1eq.trans (h12.trans h2eq.symm)))
        · exact hs3eq (chain_u8_toUInt16_eq (h1eq.trans (h13.trans h3eq.symm)))
        · have hpc3 : ((pcByte >>> 3) + 3).toNat = (pcByte >>> 3).toNat + 3 :=
            pc_addK_toNat_of_lt hm (k := 3) (by omega) hpc0
          rw [show ((pcByte >>> 3) + 3).toNat - (P.fns[idx]'hidx).entry.toNat =
            (pcByte >>> 3).toNat - (P.fns[idx]'hidx).entry.toNat + 3 by omega] at hlv
          exact dead_d1_absurd hchk hpB hInv.props.2.2.1 hlv hdead
      · simp only [hs1eq, ↓reduceIte]

public theorem execSup2_sound {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp =
  true) {w : ByteArray} (hw : w = pp.words)
    {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
      (hpB : PackHaltsByte P pcByte hi mem bank)
    (hInv : Chain3Inv w pcByte hi mem .shlI64 .addM64 .ld8 .triShlAddLd)
      (hOp : pb0 w hInv.props.2.2.2.1 = 2)
    {pcFall : USize} (hpcFall : pcFall = pcByte + 24) :
    PackStepOutSpec P w pcByte hi mem bank
      (execSup2 w pcByte pcFall hi mem hInv
        fun pc' hi' mem' => .next pc' hi' mem' bank) := by
  subst hw; have hm := (checkPacked_sound hchk).1; have hpcB := packHaltsByte_pcByte hm hpB
  have hch := hInv.hch
  simp only [checkSuperChainTripleBytes, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hch
  have haux1 := aux_shlI64 (hhi := hInv.props.1) (hmem := hInv.props.2.1) hInv.h1
  have hs2 := hInv.h2 haux1; have hhi1 := set_lt_of_safe hs2
  have haux2 := aux_step2 (aux_addM64 (hhi := hhi1) (hmem := hInv.props.2.1) hs2)
  have hs3 := hInv.h3 hhi1 hInv.props.2.1 haux1 haux2; have hhi2 := set_lt_of_safe hs3
  have haux3 := aux_step3 (aux_ld8 (hhi := hhi2) (hmem := hInv.props.2.1) hs3)
  obtain ⟨hc1, hc2, hcr0, hstep0, hcr1, hstep1, hcr2, hstep2, _, _⟩ :=
    triple_bankSteps hchk rfl hpB hInv hOp (sd := 1) rfl hhi1 hInv.props.2.1 hhi2 hInv.props.2.1
      haux1 haux2 haux3
  have ha2Ok : Frame.SlotOk hi (ss2 pp.words (pcByte + 8) hInv.props.2.2.2.2.1 hInv.props.2.2.1) :=
    by cok hs2.2.1
  have hd2Ok : Frame.SlotOk hi (ss1 pp.words (pcByte + 8) hInv.props.2.2.2.2.1 hInv.props.2.2.1) :=
    by cok hs2.1
  have hd3Ok : Frame.SlotOk hi (ss1 pp.words (pcByte + 16) hInv.props.2.2.2.2.2 hInv.props.2.2.1) :=
    by cok hs3.1
  have hv2Eq := chain_bin_congr (· + ·) (frame_get_set_other' (chain_u8_toUInt16_ne hch.1.2) ha2Ok
    (hs' := aux_ok hs2.2.1) (hhi' := hhi1))
    (frame_get_set_same' (chain_u8_toUInt16_eq hch.1.1.symm) (hs := aux_ok hs2.2.2) (hhi' := hhi1))
  have ha3Eq := frame_get_set2_same_add (hd2 := aux_ok hs2.1) (hs2 := aux_ok hs3.2.1) (hhi2 := hhi2)
    (chain_u8_toUInt16_eq hch.2.symm) (chain_u8_toUInt16_ne hch.1.2)
      (chain_u8_toUInt16_eq hch.1.1.symm) ha2Ok
  let d1 := ss1 pp.words pcByte hInv.props.2.2.2.1 hInv.props.2.2.1
  let d2 := ss1 pp.words (pcByte + 8) hInv.props.2.2.2.2.1 hInv.props.2.2.1
  let d3 := ss1 pp.words (pcByte + 16) hInv.props.2.2.2.2.2 hInv.props.2.2.1
  let v1 := Frame.get hi (ss2 pp.words pcByte hInv.props.2.2.2.1 hInv.props.2.2.1) hInv.h1.2
    hInv.props.1 <<< (sb3 pp.words pcByte hInv.props.2.2.2.1 hInv.props.2.2.1).toUInt64
  let v2 := Frame.get hi (ss2 pp.words (pcByte + 8) hInv.props.2.2.2.2.1 hInv.props.2.2.1) ha2Ok
    hInv.props.1 + v1
  have haddr3 : v2.toUSize.toNat + 7 < mem.size := chain_addr_eq ha3Eq (hs3.2.2 hhi2 hs3.2.1)
  let v3 := ld8 mem v2.toUSize haddr3 hInv.props.2.1
  have hstep2' := stepBank_congr_next rfl
    (cset3_congr (hd0' := hInv.h1.1) (hd1' := hd2Ok) (hd2' := hd3Ok) rfl hv2Eq (cld8_congr (hb :=
      haddr3) ha3Eq)) rfl hstep2
  have hpc0 : (pcByte >>> 3).toNat < P.code.size := (packHaltsByte_bankSafe hm hpB).hpc
  have hdescW : superDescOfOp?
      (pp.words[(pcByte >>> 3).toNat * 8]'(words_mul8_lt hm hpc0)) =
      some ⟨2, .triple .shlI64 .addM64 .ld8, .triShlAddLd, 1⟩ := by
        rw [← pb0_eq_words_get hchk hpB (hf := hInv.props.2.2.2.1), hOp]; rfl
  subst hpcFall; dsimp only [execSup2, PackStepOutSpec]
  refine packStepSpec_of_liveSteps3 hchk hcr0 hstep0 hcr1 hstep1 hcr2 hstep2'
    (by rw [pack_pcByte_add24_u, ← hpcB]) (by rw [cset2_size,
      cset3_size]) hdescW fun idx hidx hge0 hlt0 hge3 hlt3 hsd sl hsl hlv h1 h2 hz1 => ?_
  rw [frame_get_cset2_eq, frame_get_cset3_eq]
  change (if sl = d3 then v3 else if sl = d2 then v2 else Frame.get hi sl _ _) =
    (if sl = d3 then v3 else if sl = d2 then v2 else if sl = d1 then v1 else Frame.get hi sl _ _)
  by_cases hs3eq : sl = d3
  · simp only [hs3eq, ↓reduceIte]
  · simp only [hs3eq, ↓reduceIte]
    by_cases hs2eq : sl = d2
    · simp only [hs2eq, ↓reduceIte]
    · simp only [hs2eq, ↓reduceIte]
      by_cases hs1eq : sl = d1
      · exfalso; subst hs1eq
        obtain ⟨h2lt, hov⟩ := superDeadAt_op2_7_dirty rfl hsd
        have h1eq := sb1_eq_words_get hchk hpB (hf := hInv.props.2.2.2.1) hInv.props.2.2.1
        have h2eq := sb1_add8_eq_words_get hchk hpB (hf := hInv.props.2.2.2.2.1) hInv.props.2.2.1
          (by omega)
        have h3eq := sb1_add16_eq_words_get hchk hpB (hf := hInv.props.2.2.2.2.2) hInv.props.2.2.1
          h2lt
        rcases hov with h12 | h13 | ⟨_, hdead⟩
        · exact hs2eq (chain_u8_toUInt16_eq (h1eq.trans (h12.trans h2eq.symm)))
        · exact hs3eq (chain_u8_toUInt16_eq (h1eq.trans (h13.trans h3eq.symm)))
        · have hpc3 : ((pcByte >>> 3) + 3).toNat = (pcByte >>> 3).toNat + 3 :=
          pc_addK_toNat_of_lt hm (k := 3) (by omega) hpc0
          rw [show ((pcByte >>> 3) + 3).toNat - (P.fns[idx]'hidx).entry.toNat =
            (pcByte >>> 3).toNat - (P.fns[idx]'hidx).entry.toNat + 3 by omega] at hlv
          exact dead_d1_absurd hchk hpB hInv.props.2.2.1 hlv hdead
      · simp only [hs1eq, ↓reduceIte]

public theorem execSup8_sound {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp =
  true) {w : ByteArray} (hw : w = pp.words)
    {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
      (hpB : PackHaltsByte P pcByte hi mem bank)
    (hInv : Chain2Inv w pcByte hi mem .addI32 .jmp .none) (hOp : pb0 w hInv.props.2.2.2.1 = 8)
    {pcFall : USize} (hpcFall : pcFall = pcByte + 16) :
    PackStepOutSpec P w pcByte hi mem bank
      (execSup8 w pcByte pcFall hi mem hInv
        fun pc' hi' mem' => .next pc' hi' mem' bank) := by
  subst hpcFall; dsimp only [execSup8, PackStepOutSpec]
  exact chain2_jmp_sound hchk hw hpB hInv hOp rfl chain_set_lt hInv.props.2.1
    (aux_addI32 (hhi := hInv.props.1) (hmem := hInv.props.2.1) hInv.h1)

public theorem execSup19_sound {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp =
  true) {w : ByteArray} (hw : w = pp.words)
    {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
      (hpB : PackHaltsByte P pcByte hi mem bank)
    (hInv : Chain2Inv w pcByte hi mem .addI64 .jmp .none) (hOp : pb0 w hInv.props.2.2.2.1 = 19)
    {pcFall : USize} (hpcFall : pcFall = pcByte + 16) :
    PackStepOutSpec P w pcByte hi mem bank
      (execSup19 w pcByte pcFall hi mem hInv
        fun pc' hi' mem' => .next pc' hi' mem' bank) := by
  subst hpcFall; dsimp only [execSup19, PackStepOutSpec]
  exact chain2_jmp_sound hchk hw hpB hInv hOp rfl chain_set_lt hInv.props.2.1
    (aux_addI64 (hhi := hInv.props.1) (hmem := hInv.props.2.1) hInv.h1)

public theorem execSup36_sound {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp =
  true) {w : ByteArray} (hw : w = pp.words)
    {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
      (hpB : PackHaltsByte P pcByte hi mem bank)
    (hInv : Chain2Inv w pcByte hi mem .mov .jmp .none) (hOp : pb0 w hInv.props.2.2.2.1 = 36)
    {pcFall : USize} (hpcFall : pcFall = pcByte + 16) :
    PackStepOutSpec P w pcByte hi mem bank
      (execSup36 w pcByte pcFall hi mem hInv
        fun pc' hi' mem' => .next pc' hi' mem' bank) := by
  subst hpcFall; dsimp only [execSup36, PackStepOutSpec]
  exact chain2_jmp_sound hchk hw hpB hInv hOp rfl chain_set_lt hInv.props.2.1
    (aux_mov (hhi := hInv.props.1) (hmem := hInv.props.2.1) hInv.h1)

public theorem execSup55_sound {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp =
  true) {w : ByteArray} (hw : w = pp.words)
    {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
      (hpB : PackHaltsByte P pcByte hi mem bank)
    (hInv : Chain2Inv w pcByte hi mem .movI32 .jmp .none) (hOp : pb0 w hInv.props.2.2.2.1 = 55)
    {pcFall : USize} (hpcFall : pcFall = pcByte + 16) :
    PackStepOutSpec P w pcByte hi mem bank
      (execSup55 w pcByte pcFall hi mem hInv
        fun pc' hi' mem' => .next pc' hi' mem' bank) := by
  subst hpcFall; dsimp only [execSup55, PackStepOutSpec]
  exact chain2_jmp_sound hchk hw hpB hInv hOp rfl chain_set_lt hInv.props.2.1
    (aux_movI32 (hhi := hInv.props.1) (hmem := hInv.props.2.1) hInv.h1)

public theorem execSup43_sound {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp =
  true) {w : ByteArray} (hw : w = pp.words)
    {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
      (hpB : PackHaltsByte P pcByte hi mem bank)
    (hInv : Chain2Inv w pcByte hi mem .movI32 .movI32 .none) (hOp : pb0 w hInv.props.2.2.2.1 = 43)
    {pcFall : USize} (hpcFall : pcFall = pcByte + 16) :
    PackStepOutSpec P w pcByte hi mem bank
      (execSup43 w pcByte pcFall hi mem hInv
        fun pc' hi' mem' => .next pc' hi' mem' bank) := by
  have haux1 := aux_movI32 (hhi := hInv.props.1) (hmem := hInv.props.2.1) hInv.h1
  have hs2 := hInv.h2 haux1; have hhi1 := set_lt_of_safe hs2
  subst hpcFall; dsimp only [execSup43, PackStepOutSpec]
  exact chain2_ft_sound hchk hw hpB hInv hOp rfl hhi1 hInv.props.2.1 haux1
    (aux_step2 (aux_movI32 (hhi := hhi1) (hmem := hInv.props.2.1) hs2)) (cset2_congr rfl rfl) rfl

public theorem execSup15_sound {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp =
  true) {w : ByteArray} (hw : w = pp.words)
    {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
      (hpB : PackHaltsByte P pcByte hi mem bank)
    (hInv : Chain2Inv w pcByte hi mem .addI64 .jult .pairD1NeS1NeS2)
      (hOp : pb0 w hInv.props.2.2.2.1 = 15)
    {pcFall : USize} (hpcFall : pcFall = pcByte + 16) :
    PackStepOutSpec P w pcByte hi mem bank
      (execSup15 w pcByte pcFall hi mem hInv
        fun pc' hi' mem' => .next pc' hi' mem' bank) := by
  have hch := hInv.hch; simp only [checkSuperChainPairBytes, Bool.and_eq_true, bne_iff_ne] at hch
  have haux1 := aux_addI64 (hhi := hInv.props.1) (hmem := hInv.props.2.1) hInv.h1
  have hs2 := hInv.h2 haux1; have hhi1 := set_lt_of_safe hs2
  have hs21Ok : Frame.SlotOk hi (ss1 w (pcByte + 8) hInv.props.2.2.2.2 hInv.props.2.2.1) := by
    cok hs2.1
  have hs22Ok : Frame.SlotOk hi (ss2 w (pcByte + 8) hInv.props.2.2.2.2 hInv.props.2.2.1) := by
    cok hs2.2
  subst hpcFall; dsimp only [execSup15, PackStepOutSpec]
  exact chain2_br_sound hchk hw hpB hInv hOp rfl rfl hhi1 hInv.props.2.1 haux1
    (aux_br_step2 (aux_jult (hhi := hhi1) (hmem := hInv.props.2.1) hs2)) _
    (if_lt_eq (frame_get_set_other' (chain_u8_toUInt16_ne hch.1) hs21Ok (hs' := aux_ok hs2.1)
      (hhi' := hhi1))
      (frame_get_set_other' (chain_u8_toUInt16_ne hch.2) hs22Ok (hs' := aux_ok hs2.2) (hhi' :=
        hhi1)))

public theorem execSup79_sound {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp =
  true) {w : ByteArray} (hw : w = pp.words)
    {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
      (hpB : PackHaltsByte P pcByte hi mem bank)
    (hInv : Chain2Inv w pcByte hi mem .addI32 .jult .pairD1EqS1NeS2)
      (hOp : pb0 w hInv.props.2.2.2.1 = 79)
    {pcFall : USize} (hpcFall : pcFall = pcByte + 16) :
    PackStepOutSpec P w pcByte hi mem bank
      (execSup79 w pcByte pcFall hi mem hInv
        fun pc' hi' mem' => .next pc' hi' mem' bank) := by
  have hch := hInv.hch
  simp only [checkSuperChainPairBytes, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hch
  have haux1 := aux_addI32 (hhi := hInv.props.1) (hmem := hInv.props.2.1) hInv.h1
  have hs2 := hInv.h2 haux1; have hhi1 := set_lt_of_safe hs2
  have hs22Ok : Frame.SlotOk hi (ss2 w (pcByte + 8) hInv.props.2.2.2.2 hInv.props.2.2.1) := by
    cok hs2.2
  subst hpcFall; dsimp only [execSup79, PackStepOutSpec]
  exact chain2_br_sound hchk hw hpB hInv hOp rfl rfl hhi1 hInv.props.2.1 haux1
    (aux_br_step2 (aux_jult (hhi := hhi1) (hmem := hInv.props.2.1) hs2)) _
    (if_lt_eq (frame_get_set_same' (chain_u8_toUInt16_eq hch.1.symm) (hs := aux_ok hs2.1) (hhi' :=
      hhi1))
      (frame_get_set_other' (chain_u8_toUInt16_ne hch.2) hs22Ok (hs' := aux_ok hs2.2) (hhi' :=
        hhi1)))

public theorem execSup53_sound {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp =
  true) {w : ByteArray} (hw : w = pp.words)
    {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
      (hpB : PackHaltsByte P pcByte hi mem bank)
    (hInv : Chain2Inv w pcByte hi mem .lshrI .juge .pairD1EqS1NeS2)
      (hOp : pb0 w hInv.props.2.2.2.1 = 53)
    {pcFall : USize} (hpcFall : pcFall = pcByte + 16) :
    PackStepOutSpec P w pcByte hi mem bank
      (execSup53 w pcByte pcFall hi mem hInv
        fun pc' hi' mem' => .next pc' hi' mem' bank) := by
  have hch := hInv.hch
  simp only [checkSuperChainPairBytes, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hch
  have haux1 := aux_lshrI (hhi := hInv.props.1) (hmem := hInv.props.2.1) hInv.h1
  have hs2 := hInv.h2 haux1; have hhi1 := set_lt_of_safe hs2
  have hs22Ok : Frame.SlotOk hi (ss2 w (pcByte + 8) hInv.props.2.2.2.2 hInv.props.2.2.1) := by
    cok hs2.2
  subst hpcFall; dsimp only [execSup53, PackStepOutSpec]
  exact chain2_br_sound hchk hw hpB hInv hOp rfl rfl hhi1 hInv.props.2.1 haux1
    (aux_br_step2 (aux_juge (hhi := hhi1) (hmem := hInv.props.2.1) hs2)) _
    (if_le_eq (frame_get_set_other' (chain_u8_toUInt16_ne hch.2) hs22Ok (hs' := aux_ok hs2.2)
      (hhi' := hhi1))
      (frame_get_set_same' (chain_u8_toUInt16_eq hch.1.symm) (hs := aux_ok hs2.1) (hhi' := hhi1)))

public theorem execSup20_sound {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp =
  true) {w : ByteArray} (hw : w = pp.words)
    {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
      (hpB : PackHaltsByte P pcByte hi mem bank)
    (hInv : Chain2Inv w pcByte hi mem .addI64 .ld4 .pairD1EqS2) (hOp : pb0 w hInv.props.2.2.2.1 =
      20)
    {pcFall : USize} (hpcFall : pcFall = pcByte + 16) :
    PackStepOutSpec P w pcByte hi mem bank
      (execSup20 w pcByte pcFall hi mem hInv
        fun pc' hi' mem' => .next pc' hi' mem' bank) := by
  have hch := hInv.hch; simp only [checkSuperChainPairBytes, beq_iff_eq] at hch
  have haux1 := aux_addI64 (hhi := hInv.props.1) (hmem := hInv.props.2.1) hInv.h1
  have hs2 := hInv.h2 haux1; have hhi1 := set_lt_of_safe hs2
  subst hpcFall; dsimp only [execSup20, PackStepOutSpec]
  exact chain2_ft_sound hchk hw hpB hInv hOp rfl hhi1 hInv.props.2.1 haux1
    (aux_step2 (aux_ld4 (hhi := hhi1) (hmem := hInv.props.2.1) hs2))
    (cset2_congr rfl (cld4_congr (frame_get_set_same' (chain_u8_toUInt16_eq hch.symm) (hs := aux_ok
      hs2.2.1) (hhi' := hhi1)))) rfl

public theorem execSup30_sound {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp =
  true) {w : ByteArray} (hw : w = pp.words)
    {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
      (hpB : PackHaltsByte P pcByte hi mem bank)
    (hInv : Chain2Inv w pcByte hi mem .addM64 .ld4 .pairD1EqS2) (hOp : pb0 w hInv.props.2.2.2.1 =
      30)
    {pcFall : USize} (hpcFall : pcFall = pcByte + 16) :
    PackStepOutSpec P w pcByte hi mem bank
      (execSup30 w pcByte pcFall hi mem hInv
        fun pc' hi' mem' => .next pc' hi' mem' bank) := by
  have hch := hInv.hch; simp only [checkSuperChainPairBytes, beq_iff_eq] at hch
  have haux1 := aux_addM64 (hhi := hInv.props.1) (hmem := hInv.props.2.1) hInv.h1
  have hs2 := hInv.h2 haux1; have hhi1 := set_lt_of_safe hs2
  subst hpcFall; dsimp only [execSup30, PackStepOutSpec]
  exact chain2_ft_sound hchk hw hpB hInv hOp rfl hhi1 hInv.props.2.1 haux1
    (aux_step2 (aux_ld4 (hhi := hhi1) (hmem := hInv.props.2.1) hs2))
    (cset2_congr rfl (cld4_congr (frame_get_set_same' (chain_u8_toUInt16_eq hch.symm) (hs := aux_ok
      hs2.2.1) (hhi' := hhi1)))) rfl

public theorem execSup73_sound {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp =
  true) {w : ByteArray} (hw : w = pp.words)
    {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
      (hpB : PackHaltsByte P pcByte hi mem bank)
    (hInv : Chain2Inv w pcByte hi mem .addM64 .ld8 .pairD1EqS2) (hOp : pb0 w hInv.props.2.2.2.1 =
      73)
    {pcFall : USize} (hpcFall : pcFall = pcByte + 16) :
    PackStepOutSpec P w pcByte hi mem bank
      (execSup73 w pcByte pcFall hi mem hInv
        fun pc' hi' mem' => .next pc' hi' mem' bank) := by
  have hch := hInv.hch; simp only [checkSuperChainPairBytes, beq_iff_eq] at hch
  have haux1 := aux_addM64 (hhi := hInv.props.1) (hmem := hInv.props.2.1) hInv.h1
  have hs2 := hInv.h2 haux1; have hhi1 := set_lt_of_safe hs2
  subst hpcFall; dsimp only [execSup73, PackStepOutSpec]
  exact chain2_ft_sound hchk hw hpB hInv hOp rfl hhi1 hInv.props.2.1 haux1
    (aux_step2 (aux_ld8 (hhi := hhi1) (hmem := hInv.props.2.1) hs2))
    (cset2_congr rfl (cld8_congr (frame_get_set_same' (chain_u8_toUInt16_eq hch.symm) (hs := aux_ok
      hs2.2.1) (hhi' := hhi1)))) rfl

public theorem execSup52_sound {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp =
  true) {w : ByteArray} (hw : w = pp.words)
    {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
      (hpB : PackHaltsByte P pcByte hi mem bank)
    (hInv : Chain2Inv w pcByte hi mem .addI64 .ld8 .pairAny) (hOp : pb0 w hInv.props.2.2.2.1 = 52)
    {pcFall : USize} (hpcFall : pcFall = pcByte + 16) :
    PackStepOutSpec P w pcByte hi mem bank
      (execSup52 w pcByte pcFall hi mem hInv
        fun pc' hi' mem' => .next pc' hi' mem' bank) := by
  have haux1 := aux_addI64 (hhi := hInv.props.1) (hmem := hInv.props.2.1) hInv.h1
  have hs2 := hInv.h2 haux1; have hhi1 := set_lt_of_safe hs2
  let d1 := ss1 w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1
  let a2 := ss2 w (pcByte + 8) hInv.props.2.2.2.2 hInv.props.2.2.1
  have ha2Ok : Frame.SlotOk hi a2 := by cok hs2.2.1
  have haEq : Frame.get _ a2 (aux_ok hs2.2.1) hhi1 =
      (if a2 == d1 then Frame.get hi (ss2 w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1) hInv.h1.2
        hInv.props.1 +
        (simm w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1).toUInt64 else Frame.get hi a2 ha2Ok
          hInv.props.1) := by
    by_cases heq : a2 = d1
    · simp only [heq, beq_self_eq_true, ↓reduceIte]; exact frame_get_set_same' rfl
    · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte]
      exact frame_get_set_other' (Ne.symm heq) ha2Ok
  subst hpcFall; dsimp only [execSup52, PackStepOutSpec]
  exact chain2_ft_sound hchk hw hpB hInv hOp rfl hhi1 hInv.props.2.1 haux1
    (aux_step2 (aux_ld8 (hhi := hhi1) (hmem := hInv.props.2.1) hs2))
    (cset2_congr rfl (cld8_congr haEq)) rfl

private theorem ps1_off_eq_ss1 {w : ByteArray} {o1 o2 : USize} (heq : o1 = o2)
    (h1 : o1.toNat + 8 ≤ w.size) (h2 : o2.toNat + 8 ≤ w.size) (hz : w.size < superWordsLimit) :
    ps1 w o1 h1 hz = ss1 w o2 h2 hz := by subst heq; rfl

private theorem pb2_off_eq_sb2 {w : ByteArray} {o1 o2 : USize} (heq : o1 = o2)
    (h1 : o1.toNat + 8 ≤ w.size) (h2 : o2.toNat + 8 ≤ w.size) (hz : w.size < superWordsLimit) :
    pb2 w o1 h1 hz = sb2 w o2 h2 hz := by subst heq; rfl

private theorem pimm_off_eq_simm {w : ByteArray} {o1 o2 : USize} (heq : o1 = o2)
    (h1 : o1.toNat + 8 ≤ w.size) (h2 : o2.toNat + 8 ≤ w.size) (hz : w.size < superWordsLimit) :
    pimm w o1 h1 hz = simm w o2 h2 hz := by subst heq; rfl

private theorem ugetUInt64LE_u8_congr {consts : ByteArray} {a b : UInt8} (heq : a = b)
    (ha : (a.toUSize * 8).toNat + 8 ≤ consts.size)
    (hb : (b.toUSize * 8).toNat + 8 ≤ consts.size) :
    consts.ugetUInt64LE (a.toUSize * 8) ha = consts.ugetUInt64LE (b.toUSize * 8) hb := by
  subst heq; rfl

/-- Soundness combinator for `ld4x ; jtstC8` (`op 143`, second word decodes `op 50` via
`pp.consts`). -/
public theorem chain2_ld4x_jtstC8_sound {P : Prog} {pp : PackedProg}
    (hchk : checkPacked P pp = true) {consts w : ByteArray} (hc : consts = pp.consts)
    (hw : w = pp.words) {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
    (hpB : PackHaltsByte P pcByte hi mem bank)
    (hInv : Chain2C8Inv consts w pcByte hi mem .ld4x 50 .pairD1EqS1)
    (hOp : pb0 w hInv.props.2.2.2.1 = 143)
    {pcFall : USize} (hpcFall : pcFall = pcByte + 16) :
    PackStepOutSpec P w pcByte hi mem bank
      (execSup143 consts w pcByte pcFall hi mem hInv
        fun pc' hi' mem' => .next pc' hi' mem' bank) := by
  subst hc; subst hw
  have hm := (checkPacked_sound hchk).1
  have hbh := packHaltsByte_bankHalts hm hpB
  have hs := hbh.bankSafe
  have hpcB := packHaltsByte_pcByte hm hpB
  have hf1 := hInv.props.2.2.2.1
  have hf2 := hInv.props.2.2.2.2
  have hz := hInv.props.2.2.1
  have hf1' : ((pcByte >>> 3) * 8).toNat + 8 ≤ pp.words.size := hpcB ▸ hf1
  have hd' : ∃ desc, superDescOfOp? (@pb0 pp.words ((pcByte >>> 3) * 8) hf1') = some desc ∧
      desc.shape = .pair .ld4x .jtstC8 :=
    ⟨⟨143, .pair .ld4x .jtstC8, .pairD1EqS1, 0⟩, by
      rw [pb0_off_eq hpcB.symm hf1' hf1, hOp]; rfl, rfl⟩
  have hinfo := superPair_info hchk rfl hs.hpc hf1' hd'
  have ho2 : pcByte + (8 : USize) = ((pcByte >>> 3) + (1 : USize)) * 8 := by
    rw [pack_pcByte_add8_u, ← hpcB]
  have haux1 := aux_ld4x (hhi := hInv.props.1) (hmem := hInv.props.2.1) hInv.h1
  obtain ⟨_, hstep1⟩ := step_base_one hs
    (hinfo.2.2.2.trans (decodeBaseWord_off_eq hpcB.symm hf1' hf1 hz)) haux1
  have hbh1 := hbh.next hstep1
  have hs1 := hbh1.bankSafe
  have hdec2 := decodeWord_of_checkPacked_base hchk hs1.hpc (by rw [hinfo.2.2.1]; decide)
  have hcode2 := dec_op50 hinfo.2.2.1 hdec2
  have hal2 := u32_and7_eq_zero_shr3_mul8 (imm32 := simm pp.words (pcByte + 8) hf2 hz) (by
    rw [simm_off_eq ho2 hf2 hinfo.2.1 hz]
    exact dec_op50_align hinfo.2.2.1 hdec2)
  let v1 := ld4 mem (Frame.get hi (ss2 pp.words pcByte hf1 hz) hInv.h1.2.1 hInv.props.1 +
    (Frame.get hi (ss3 pp.words pcByte hf1 hz) hInv.h1.2.2.1 hInv.props.1 <<< 2) +
    (simm pp.words pcByte hf1 hz).toUInt64).toUSize
    (hInv.h1.2.2.2 hInv.props.1 hInv.h1.2.1 hInv.h1.2.2.1) hInv.props.2.1
  let hi1 := Frame.set hi (ss1 pp.words pcByte hf1 hz) v1 hInv.h1.1 hInv.props.1
  have hstep2 : stepBank P ⟨(pcByte >>> 3) + 1, hi1, mem, bank⟩ hs1 =
      .next (if (Frame.get hi1 (ps1 pp.words (((pcByte >>> 3) + 1) * 8) hinfo.2.1 hz)
          (cast_hins hcode2 hs1.hins) hs1.hhi &&&
          pp.consts.ugetUInt64LE
            ((pb2 pp.words (((pcByte >>> 3) + 1) * 8) hinfo.2.1 hz).toUSize * 8)
            (pack_u8_mul8_le (dec_op50_bound hinfo.2.2.1 hdec2))) != 0
        then (pimm pp.words (((pcByte >>> 3) + 1) * 8) hinfo.2.1 hz >>> 3).toUSize
        else (pcByte >>> 3) + 2) hi1 mem bank := by
    rw [stepBank_of_instr_eq hs1 hcode2 (cast_hins hcode2 hs1.hins)]
    dsimp only [stepBankAux, stepBankNonCall, isCallOrRet, VM.stepSafeAux, BankOut.ofLoopOut]
    simp only [↓reduceDIte, usize_add_one_add_one]
    rfl
  have hrel := PackedStepRel.trans hs hstep1 _ (PackedStepRel.one hs1 _ hstep2)
  have hch := hInv.hch; simp only [checkSuperChainPairBytes, beq_iff_eq] at hch
  have hs1_eq : ps1 pp.words (((pcByte >>> 3) + 1) * 8) hinfo.2.1 hz =
      ss1 pp.words pcByte hf1 hz :=
    (ps1_off_eq_ss1 ho2.symm hinfo.2.1 hf2 hz).trans (chain_u8_toUInt16_eq hch.symm)
  have hvEq : Frame.get hi1 (ps1 pp.words (((pcByte >>> 3) + 1) * 8) hinfo.2.1 hz)
      (cast_hins hcode2 hs1.hins) hs1.hhi = v1 :=
    frame_get_set_same' hs1_eq
  let mask := pp.consts.ugetUInt64LE ((sb2 pp.words (pcByte + 8) hf2 hz).toUSize * 8)
    (pack_u8_mul8_le hInv.hcb50)
  have hmEq : pp.consts.ugetUInt64LE
        ((pb2 pp.words (((pcByte >>> 3) + 1) * 8) hinfo.2.1 hz).toUSize * 8)
        (pack_u8_mul8_le (dec_op50_bound hinfo.2.2.1 hdec2)) = mask :=
    ugetUInt64LE_u8_congr (pb2_off_eq_sb2 ho2.symm hinfo.2.1 hf2 hz) _ _
  have himmEq : pimm pp.words (((pcByte >>> 3) + 1) * 8) hinfo.2.1 hz =
      simm pp.words (pcByte + 8) hf2 hz :=
    pimm_off_eq_simm ho2.symm hinfo.2.1 hf2 hz
  subst hpcFall; dsimp only [execSup143, PackStepOutSpec]
  have hpcEq : (if (Frame.get hi1 (ps1 pp.words (((pcByte >>> 3) + 1) * 8) hinfo.2.1 hz)
      (cast_hins hcode2 hs1.hins) hs1.hhi &&&
      pp.consts.ugetUInt64LE
        ((pb2 pp.words (((pcByte >>> 3) + 1) * 8) hinfo.2.1 hz).toUSize * 8)
        (pack_u8_mul8_le (dec_op50_bound hinfo.2.2.1 hdec2))) != 0
      then (pimm pp.words (((pcByte >>> 3) + 1) * 8) hinfo.2.1 hz >>> 3).toUSize
      else (pcByte >>> 3) + 2) =
      (if (v1 &&& mask) != 0 then (simm pp.words (pcByte + 8) hf2 hz >>> 3).toUSize
       else (pcByte >>> 3) + 2) := by
    rw [hvEq, hmEq, himmEq]
  have hrel' := packedStepRel_congr_next hpcEq rfl rfl hrel
  cases hcond : ((v1 &&& mask) != 0) with
  | true =>
    simp only [↓reduceIte]
    exact of_packedStepRel_pcByte hchk hal2.symm
      (packedStepRel_congr_next (by rw [hcond]; rfl) rfl rfl hrel')
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact of_packedStepRel_pcByte hchk (by rw [pack_pcByte_add16_u, ← hpcB])
      (packedStepRel_congr_next (by rw [hcond]; rfl) rfl rfl hrel')

private theorem u64_branchless_sel (b : Bool) (va vb : UInt64) :
    (if b then va else vb) = vb ^^^ ((va ^^^ vb) &&& (0 - b.toUInt64)) := by
  cases b
  · change vb = vb ^^^ ((va ^^^ vb) &&& 0)
    apply UInt64.toBitVec_inj.mp
    simp
  · change va = vb ^^^ ((va ^^^ vb) &&& (0 - 1))
    apply UInt64.toBitVec_inj.mp
    have h1 : ((0 : UInt64) - 1).toBitVec = BitVec.allOnes 64 := by decide
    simp only [UInt64.toBitVec_xor, UInt64.toBitVec_and, h1, BitVec.and_allOnes]
    rw [BitVec.xor_comm (x := va.toBitVec), ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

/-- Shared soundness combinator for all `cmp/cmpI ; select` superinstructions (`149..155`,
`skipDead = 1`: skips writing `d1` when overwritten by `d2` or dead at `pc + 2`). -/
public theorem chain2_cmp_select_sound {P : Prog} {pp : PackedProg}
    (hchk : checkPacked P pp = true) {w : ByteArray} (hw : w = pp.words)
    {pcByte : USize} {hi mem : ByteArray} {bank : CallBank} {k1 : BaseKind} {op : UInt8}
    (hpB : PackHaltsByte P pcByte hi mem bank)
    (hInv : Chain2Inv w pcByte hi mem k1 .select .pairD1EqS2NeS3NeS4)
    (hOp : pb0 w hInv.props.2.2.2.1 = op)
    (hdesc : superDescOfOp? op = some ⟨op, .pair k1 .select, .pairD1EqS2NeS3NeS4, 1⟩)
    (hRange : (149 ≤ op && op ≤ 155) = true)
    (b : Bool) {hd1 : Frame.SlotOk hi (ss1 w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1)}
    (haux1 : VM.stepSafeAux ⟨#[], #[], #[], #[], #[], 0, 0⟩ #[] rfl (pcByte >>> 3) hi mem
        ⟨[], [], 0, 0⟩
      hInv.props.2.1 hInv.props.1 superNilPoolOk false (fun hm => Bool.noConfusion hm)
      (decodeBaseWord k1 w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1) hInv.h1 =
      .next ((pcByte >>> 3) + 1)
        (Frame.set hi (ss1 w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1)
          (if b then 1 else 0) hd1 hInv.props.1) mem ⟨[], [], 0, 0⟩)
    {hd2 : Frame.SlotOk hi (ss1 w (pcByte + 8) hInv.props.2.2.2.2 hInv.props.2.2.1)}
    {haOk : Frame.SlotOk hi (ss3 w (pcByte + 8) hInv.props.2.2.2.2 hInv.props.2.2.1)}
    {hbOk : Frame.SlotOk hi (ss4 w (pcByte + 8) hInv.props.2.2.2.2 hInv.props.2.2.1)} :
    PackStepSpec P pcByte hi mem bank
      (.next (pcByte + 16)
        (Frame.set hi (ss1 w (pcByte + 8) hInv.props.2.2.2.2 hInv.props.2.2.1)
          (let va := Frame.get hi (ss3 w (pcByte + 8) hInv.props.2.2.2.2 hInv.props.2.2.1) haOk
             hInv.props.1
           let vb := Frame.get hi (ss4 w (pcByte + 8) hInv.props.2.2.2.2 hInv.props.2.2.1) hbOk
             hInv.props.1
           vb ^^^ ((va ^^^ vb) &&& (0 - b.toUInt64))) hd2 hInv.props.1) mem bank) := by
  subst hw; have hm := (checkPacked_sound hchk).1; have hpcB := packHaltsByte_pcByte hm hpB
  have hch := hInv.hch
  simp only [checkSuperChainPairBytes, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hch
  have hs2 := hInv.h2 haux1; have hhi1 := set_lt_of_safe hs2
  have hcEq := frame_get_set_same' (chain_u8_toUInt16_eq hch.1.1.symm)
    (hs := aux_ok hs2.2.1) (hhi' := hhi1)
  have haEq := frame_get_set_other' (chain_u8_toUInt16_ne hch.1.2) haOk
    (hs' := aux_ok hs2.2.2.1) (hhi' := hhi1)
  have hbEq := frame_get_set_other' (chain_u8_toUInt16_ne hch.2) hbOk
    (hs' := aux_ok hs2.2.2.2) (hhi' := hhi1)
  let d1 := ss1 pp.words pcByte hInv.props.2.2.2.1 hInv.props.2.2.1
  let d2 := ss1 pp.words (pcByte + 8) hInv.props.2.2.2.2 hInv.props.2.2.1
  let v2 :=
    let va := Frame.get hi (ss3 pp.words (pcByte + 8) hInv.props.2.2.2.2 hInv.props.2.2.1) haOk
      hInv.props.1
    let vb := Frame.get hi (ss4 pp.words (pcByte + 8) hInv.props.2.2.2.2 hInv.props.2.2.1) hbOk
      hInv.props.1
    vb ^^^ ((va ^^^ vb) &&& (0 - b.toUInt64))
  let hi1 := Frame.set hi d1 (if b then 1 else 0) hd1 hInv.props.1
  have hsel : (if (Frame.get hi1 (ss2 pp.words (pcByte + 8) hInv.props.2.2.2.2 hInv.props.2.2.1)
      (aux_ok hs2.2.1) hhi1 != 0) = true then
        Frame.get hi1 (ss3 pp.words (pcByte + 8) hInv.props.2.2.2.2 hInv.props.2.2.1)
          (aux_ok hs2.2.2.1) hhi1
      else Frame.get hi1 (ss4 pp.words (pcByte + 8) hInv.props.2.2.2.2 hInv.props.2.2.1)
          (aux_ok hs2.2.2.2) hhi1) = v2 := by
    have hsel_eq : ∀ {c c' a a' d d' : UInt64}, c = c' → a = a' → d = d' →
        (if (c != 0) = true then a else d) = (if (c' != 0) = true then a' else d') := by
      rintro _ _ _ _ _ _ rfl rfl rfl; rfl
    refine (hsel_eq hcEq haEq hbEq).trans ?_
    dsimp only [v2]
    rw [← u64_branchless_sel b]
    cases b <;> rfl
  have hbEqU : (if b then (1 : UInt64) else 0) = b.toUInt64 := by cases b <;> rfl
  obtain ⟨hc1, hcr0, hstep0, hcr1, hstep1, _, _⟩ :=
    pair_bankSteps hchk rfl hpB hInv hOp hdesc hhi1 hInv.props.2.1 haux1
      (aux_step2 (aux_select (hhi := hhi1) (hmem := hInv.props.2.1) hs2))
  have hstep1' := stepBank_congr_next rfl
    (cset2_congr (hd0' := hd1) (hd1' := hd2) hbEqU hsel) rfl hstep1
  have hpc0 : (pcByte >>> 3).toNat < P.code.size := (packHaltsByte_bankSafe hm hpB).hpc
  have hdescW : superDescOfOp?
      (pp.words[(pcByte >>> 3).toNat * 8]'(words_mul8_lt hm hpc0)) =
      some ⟨op, .pair k1 .select, .pairD1EqS2NeS3NeS4, 1⟩ := by
    rw [← pb0_eq_words_get hchk hpB (hf := hInv.props.2.2.2.1), hOp]; exact hdesc
  refine packStepSpec_of_liveSteps2 hchk hcr0 hstep0 hcr1 hstep1'
    (by rw [pack_pcByte_add16_u, ← hpcB]) (by rw [Frame.set_size, cset2_size]) hdescW
    fun idx hidx hge0 hlt0 hge2 hlt2 hsd sl hsl hlv h1 h2 hz1 => ?_
  rw [frame_get_set_eq, frame_get_cset2_eq]
  change (if sl = d2 then v2 else Frame.get hi sl _ _) =
    (if sl = d2 then v2 else if sl = d1 then b.toUInt64 else Frame.get hi sl _ _)
  by_cases hs2eq : sl = d2
  · simp only [hs2eq, ↓reduceIte]
  · simp only [hs2eq, ↓reduceIte]
    by_cases hs1eq : sl = d1
    · exfalso; subst hs1eq
      obtain ⟨h1lt, hov⟩ := superDeadAt_cmp_sel_dirty hRange hsd
      have h1eq := sb1_eq_words_get hchk hpB (hf := hInv.props.2.2.2.1) hInv.props.2.2.1
      have h2eq := sb1_add8_eq_words_get hchk hpB (hf := hInv.props.2.2.2.2) hInv.props.2.2.1 h1lt
      rcases hov with h12 | ⟨_, hdead⟩
      · exact hs2eq (chain_u8_toUInt16_eq (h1eq.trans (h12.trans h2eq.symm)))
      · have hpc2 : ((pcByte >>> 3) + 2).toNat = (pcByte >>> 3).toNat + 2 :=
          pc_addK_toNat_of_lt hm (k := 2) (by omega) hpc0
        rw [show ((pcByte >>> 3) + 2).toNat - (P.fns[idx]'hidx).entry.toNat =
          (pcByte >>> 3).toNat - (P.fns[idx]'hidx).entry.toNat + 2 by omega] at hlv
        exact dead_d1_absurd hchk hpB hInv.props.2.2.1 hlv hdead
    · simp only [hs1eq, ↓reduceIte]

/-! ## 5. General `EBB-SUPER-1` Conditional-Branch Fallthrough Combinators -/

/-- Soundness combinator for EBB conditional-branch + fallthrough superinstructions (`167..172`):
taken branch = 1 VM step (`PackedStepRel.one`), fallthrough = 2 VM steps (`chain2_ft_sound`). -/
public theorem chain2_ebb_ft_sound {P : Prog} {pp : PackedProg}
    (hchk : checkPacked P pp = true) {w : ByteArray} (hw : w = pp.words)
    {pcByte : USize} {hi mem : ByteArray} {bank : CallBank} {k1 k2 : BaseKind} {op : UInt8}
    (hpB : PackHaltsByte P pcByte hi mem bank)
    (hInv : Chain2Inv w pcByte hi mem k1 k2 .none)
    (hOp : pb0 w hInv.props.2.2.2.1 = op)
    (hdesc : superDescOfOp? op = some ⟨op, .pair k1 k2, .none, 0⟩)
    (hbr1 : k1.isFallthrough = false)
    (cond1 : Prop) [Decidable cond1]
    (haux1 : VM.stepSafeAux ⟨#[], #[], #[], #[], #[], 0, 0⟩ #[] rfl (pcByte >>> 3) hi mem
        ⟨[], [], 0, 0⟩
      hInv.props.2.1 hInv.props.1 superNilPoolOk false (fun hm => Bool.noConfusion hm)
      (decodeBaseWord k1 w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1) hInv.h1 =
        .next (if cond1 then (simm w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1 >>> 3).toUSize
          else (pcByte >>> 3) + 1) hi mem ⟨[], [], 0, 0⟩)
    (hi2 mem2 : ¬ cond1 → ByteArray)
    (haux2 : ∀ (hnc : ¬ cond1),
      VM.stepSafeAux ⟨#[], #[], #[], #[], #[], 0, 0⟩ #[] rfl ((pcByte >>> 3) + 1) hi mem
        ⟨[], [], 0, 0⟩
        hInv.props.2.1 hInv.props.1 superNilPoolOk false (fun hm => Bool.noConfusion hm)
        (decodeBaseWord k2 w (pcByte + 8) hInv.props.2.2.2.2 hInv.props.2.2.1)
        (hInv.h2 (by rw [haux1]; simp only [hnc, ↓reduceIte])) =
          .next ((pcByte >>> 3) + 2) (hi2 hnc) (mem2 hnc) ⟨[], [], 0, 0⟩) :
    PackStepOutSpec P w pcByte hi mem bank
      (if hcond : cond1 then
         PackOut.next (simm w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1).toUSize hi mem bank
       else
         PackOut.next (pcByte + 16) (hi2 hcond) (mem2 hcond) bank) := by
  by_cases hc : cond1
  · simp only [hc, ↓reduceDIte, PackStepOutSpec]
    have hm := (checkPacked_sound hchk).1
    have hbh := packHaltsByte_bankHalts hm hpB
    have hs := hbh.bankSafe; have hpcB := packHaltsByte_pcByte hm hpB
    have hf1 := hInv.props.2.2.2.1; have hz := hInv.props.2.2.1
    have hf1' : ((pcByte >>> 3) * 8).toNat + 8 ≤ w.size := hpcB ▸ hf1
    have hd' : ∃ desc, superDescOfOp? (@pb0 w ((pcByte >>> 3) * 8) hf1') = some desc ∧
        desc.shape = .pair k1 k2 :=
      ⟨⟨op, .pair k1 k2, .none, 0⟩, by rw [pb0_off_eq hpcB.symm hf1' hf1, hOp]; exact hdesc, rfl⟩
    have hnc1 : k1.usesConsts = false := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hsh, _, hnc1⟩ := hInv
      exact hnc1
    have hinfo := superPair_info hchk hw hs.hpc hf1' hd' hnc1
    have hal1' := superPair_first_align hchk hw hs.hpc hf1' hd' hbr1
    have hal1 := u32_and7_eq_zero_shr3_mul8 (imm32 := simm w pcByte hf1 hz)
      (by rw [simm_off_eq hpcB hf1 hf1' hz]; exact hal1')
    have haux1t : VM.stepSafeAux ⟨#[], #[], #[], #[], #[], 0, 0⟩ #[] rfl (pcByte >>> 3) hi mem
        ⟨[], [], 0, 0⟩
        hInv.props.2.1 hInv.props.1 superNilPoolOk false (fun hm => Bool.noConfusion hm)
        (decodeBaseWord k1 w pcByte hf1 hz) hInv.h1 =
        .next (simm w pcByte hf1 hz >>> 3).toUSize hi mem ⟨[], [], 0, 0⟩ := by
      rw [haux1]; simp only [hc, ↓reduceIte]
    obtain ⟨_, hstep1⟩ := step_base_one hs
      (hinfo.2.2.2.trans (decodeBaseWord_off_eq hpcB.symm hf1' hf1 hz)) haux1t
    exact of_packedStepRel_pcByte hchk hal1.symm (PackedStepRel.one hs _ hstep1)
  · simp only [hc, ↓reduceDIte, PackStepOutSpec]
    exact chain2_ft_sound hchk hw hpB hInv hOp hdesc hInv.props.1 hInv.props.2.1
      (by rw [haux1]; simp only [hc, ↓reduceIte]) (haux2 hc) rfl rfl

/-- Soundness combinator for EBB conditional-branch + conditional-branch superinstruction
(`op 166` `jeqI8 + jeqI8`): taken1 = 1 VM step, fallthrough1 = 2 VM steps (`chain2_br_sound`). -/
public theorem chain2_ebb_br_sound {P : Prog} {pp : PackedProg}
    (hchk : checkPacked P pp = true) {w : ByteArray} (hw : w = pp.words)
    {pcByte : USize} {hi mem : ByteArray} {bank : CallBank} {k1 k2 : BaseKind} {op : UInt8}
    (hpB : PackHaltsByte P pcByte hi mem bank)
    (hInv : Chain2Inv w pcByte hi mem k1 k2 .none)
    (hOp : pb0 w hInv.props.2.2.2.1 = op)
    (hdesc : superDescOfOp? op = some ⟨op, .pair k1 k2, .none, 0⟩)
    (hbr1 : k1.isFallthrough = false) (hbr2 : k2.isFallthrough = false)
    (cond1 : Prop) [Decidable cond1]
    (haux1 : VM.stepSafeAux ⟨#[], #[], #[], #[], #[], 0, 0⟩ #[] rfl (pcByte >>> 3) hi mem
        ⟨[], [], 0, 0⟩
      hInv.props.2.1 hInv.props.1 superNilPoolOk false (fun hm => Bool.noConfusion hm)
      (decodeBaseWord k1 w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1) hInv.h1 =
        .next (if cond1 then (simm w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1 >>> 3).toUSize
          else (pcByte >>> 3) + 1) hi mem ⟨[], [], 0, 0⟩)
    (cond2 : ¬ cond1 → Prop) [∀ hnc, Decidable (cond2 hnc)]
    (haux2 : ∀ (hnc : ¬ cond1),
      VM.stepSafeAux ⟨#[], #[], #[], #[], #[], 0, 0⟩ #[] rfl ((pcByte >>> 3) + 1) hi mem
        ⟨[], [], 0, 0⟩
        hInv.props.2.1 hInv.props.1 superNilPoolOk false (fun hm => Bool.noConfusion hm)
        (decodeBaseWord k2 w (pcByte + 8) hInv.props.2.2.2.2 hInv.props.2.2.1)
        (hInv.h2 (by rw [haux1]; simp only [hnc, ↓reduceIte])) =
          .next (if cond2 hnc then (simm w (pcByte + 8) hInv.props.2.2.2.2 hInv.props.2.2.1 >>>
            3).toUSize else (pcByte >>> 3) + 2) hi mem ⟨[], [], 0, 0⟩) :
    PackStepOutSpec P w pcByte hi mem bank
      (if hcond : cond1 then
         PackOut.next (simm w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1).toUSize hi mem bank
       else
         PackOut.next (if cond2 hcond then (simm w (pcByte + 8) hInv.props.2.2.2.2
           hInv.props.2.2.1).toUSize else pcByte + 16) hi mem bank) := by
  by_cases hc : cond1
  · simp only [hc, ↓reduceDIte, PackStepOutSpec]
    have hm := (checkPacked_sound hchk).1
    have hbh := packHaltsByte_bankHalts hm hpB
    have hs := hbh.bankSafe; have hpcB := packHaltsByte_pcByte hm hpB
    have hf1 := hInv.props.2.2.2.1; have hz := hInv.props.2.2.1
    have hf1' : ((pcByte >>> 3) * 8).toNat + 8 ≤ w.size := hpcB ▸ hf1
    have hd' : ∃ desc, superDescOfOp? (@pb0 w ((pcByte >>> 3) * 8) hf1') = some desc ∧
        desc.shape = .pair k1 k2 :=
      ⟨⟨op, .pair k1 k2, .none, 0⟩, by rw [pb0_off_eq hpcB.symm hf1' hf1, hOp]; exact hdesc, rfl⟩
    have hnc1 : k1.usesConsts = false := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hsh, _, hnc1⟩ := hInv
      exact hnc1
    have hinfo := superPair_info hchk hw hs.hpc hf1' hd' hnc1
    have hal1' := superPair_first_align hchk hw hs.hpc hf1' hd' hbr1
    have hal1 := u32_and7_eq_zero_shr3_mul8 (imm32 := simm w pcByte hf1 hz)
      (by rw [simm_off_eq hpcB hf1 hf1' hz]; exact hal1')
    have haux1t : VM.stepSafeAux ⟨#[], #[], #[], #[], #[], 0, 0⟩ #[] rfl (pcByte >>> 3) hi mem
        ⟨[], [], 0, 0⟩
        hInv.props.2.1 hInv.props.1 superNilPoolOk false (fun hm => Bool.noConfusion hm)
        (decodeBaseWord k1 w pcByte hf1 hz) hInv.h1 =
        .next (simm w pcByte hf1 hz >>> 3).toUSize hi mem ⟨[], [], 0, 0⟩ := by
      rw [haux1]; simp only [hc, ↓reduceIte]
    obtain ⟨_, hstep1⟩ := step_base_one hs
      (hinfo.2.2.2.trans (decodeBaseWord_off_eq hpcB.symm hf1' hf1 hz)) haux1t
    exact of_packedStepRel_pcByte hchk hal1.symm (PackedStepRel.one hs _ hstep1)
  · simp only [hc, ↓reduceDIte, PackStepOutSpec]
    exact chain2_br_sound hchk hw hpB hInv hOp hdesc hbr2 hInv.props.1 hInv.props.2.1
      (by rw [haux1]; simp only [hc, ↓reduceIte]) (haux2 hc) (cond2 hc) rfl

/-- Soundness combinator for `jtstC8 ; ld4x` (`op 173`, first word decodes `decCTgt` via
`pp.consts`). -/
public theorem chain2_ebb_jtstC8_ld4x_sound {P : Prog} {pp : PackedProg}
    (hchk : checkPacked P pp = true) {consts w : ByteArray} (hc : consts = pp.consts)
    (hw : w = pp.words) {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
    (hpB : PackHaltsByte P pcByte hi mem bank)
    (hInv : Chain2C8FirstInv consts w pcByte hi mem .ld4x .none)
    (hOp : pb0 w hInv.props.2.2.2.1 = 173)
    {pcFall : USize} (hpcFall : pcFall = pcByte + 16) :
    PackStepOutSpec P w pcByte hi mem bank
      (execSup173 consts w pcByte pcFall hi mem hInv
        fun pc' hi' mem' => .next pc' hi' mem' bank) := by
  subst hc; subst hw; subst hpcFall
  have hm := (checkPacked_sound hchk).1
  have hbh := packHaltsByte_bankHalts hm hpB
  have hs := hbh.bankSafe; have hpcB := packHaltsByte_pcByte hm hpB
  have hf1 := hInv.props.2.2.2.1; have hf2 := hInv.props.2.2.2.2; have hz := hInv.props.2.2.1
  have hf1' : ((pcByte >>> 3) * 8).toNat + 8 ≤ pp.words.size := hpcB ▸ hf1
  have hdesc1 : superDescOfOp? (@pb0 pp.words ((pcByte >>> 3) * 8) hf1') =
      some ⟨173, .pair .jtstC8 .ld4x, .none, 0⟩ := by
    rw [pb0_off_eq hpcB.symm hf1' hf1, hOp]; rfl
  have hdec1 := decodeJtstC8_of_checkPacked hchk hs.hpc hdesc1 rfl
  have hcode1 := decCTgt_eq hdec1
  have hal1 := u32_and7_eq_zero_shr3_mul8 (imm32 := simm pp.words pcByte hf1 hz) (by
    rw [simm_off_eq hpcB hf1 hf1' hz]; exact decCTgt_align hdec1)
  have hs1Eq := ps1_off_eq_ss1 hpcB.symm hf1' hf1 hz
  have hb2Eq := pb2_off_eq_sb2 hpcB.symm hf1' hf1 hz
  have himm1Eq := pimm_off_eq_simm hpcB.symm hf1' hf1 hz
  let mask := pp.consts.ugetUInt64LE ((sb2 pp.words pcByte hf1 hz).toUSize * 8)
    (pack_u8_mul8_le hInv.hcb)
  have hmEq : pp.consts.ugetUInt64LE
      ((pb2 pp.words ((pcByte >>> 3) * 8) hf1' hz).toUSize * 8)
      (pack_u8_mul8_le (decCTgt_bound hdec1)) = mask :=
    ugetUInt64LE_u8_congr hb2Eq _ _
  have hgetEq : Frame.get hi (ps1 pp.words ((pcByte >>> 3) * 8) hf1' hz)
      (cast_hins hcode1 hs.hins) hs.hhi =
      Frame.get hi (ss1 pp.words pcByte hf1 hz) hInv.hs1 hInv.props.1 := by
    have hfg : ∀ {s1 s2 : Slot} (_ : s1 = s2) {h1 : Frame.SlotOk hi s1} {h2 : Frame.SlotOk hi s2},
        Frame.get hi s1 h1 hs.hhi = Frame.get hi s2 h2 hInv.props.1 := by
      intro s1 s2 heq; subst heq; intros; rfl
    exact hfg hs1Eq
  have hstep1 : stepBank P ⟨pcByte >>> 3, hi, mem, bank⟩ hs =
      .next (if (Frame.get hi (ss1 pp.words pcByte hf1 hz) hInv.hs1 hInv.props.1 &&& mask) != 0
        then (simm pp.words pcByte hf1 hz >>> 3).toUSize else (pcByte >>> 3) + 1) hi mem bank := by
    rw [stepBank_of_instr_eq hs hcode1 (cast_hins hcode1 hs.hins)]
    dsimp only [stepBankAux, stepBankNonCall, isCallOrRet, VM.stepSafeAux, BankOut.ofLoopOut]
    simp only [↓reduceDIte]
    rw [hgetEq, hmEq, himm1Eq]
  dsimp only [mask] at hstep1
  dsimp only [execSup173]
  split
  · next hcond =>
    dsimp only [PackStepOutSpec]
    have hstep1t : stepBank P ⟨pcByte >>> 3, hi, mem, bank⟩ hs =
        .next (simm pp.words pcByte hf1 hz >>> 3).toUSize hi mem bank := by
      rw [hstep1]; simp only [hcond, ↓reduceIte]
    exact of_packedStepRel_pcByte hchk hal1.symm (PackedStepRel.one hs _ hstep1t)
  · next hcond =>
    dsimp only [PackStepOutSpec]
    have hstep1f : stepBank P ⟨pcByte >>> 3, hi, mem, bank⟩ hs =
        .next ((pcByte >>> 3) + 1) hi mem bank := by
      rw [hstep1]; simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    have hbh1 := hbh.next hstep1f
    have ⟨hwv, hvs⟩ := verifySuperWords_sound (checkPacked_verifySuperWords hchk)
    have hidx1 : (pcByte >>> 3).toNat * 8 = pcByte.toNat := by
      rw [← pack_pc_mul8_toNat hm hs.hpc, ← hpcB]
    have hdescW : superDescOfOp? (pp.words[(pcByte >>> 3).toNat * 8]'(by omega)) =
        some ⟨173, .pair .jtstC8 .ld4x, .none, 0⟩ := by
      rw [← pb0_eq_getElem hf1 hidx1, hOp]; rfl
    have hmatch := hvs (pcByte >>> 3).toNat hs.hpc _ hdescW
    obtain ⟨h1Nat, _, _, _, hbyte2⟩ := hmatch
    have ho2 : pcByte + (8 : USize) = ((pcByte >>> 3) + (1 : USize)) * 8 := by
      rw [pack_pcByte_add8_u, ← hpcB]
    have hf2' : (((pcByte >>> 3) + 1) * 8).toNat + 8 ≤ pp.words.size := ho2 ▸ hf2
    have hidx2 : ((pcByte >>> 3).toNat + 1) * 8 = (((pcByte >>> 3) + 1) * 8).toNat := by
      rw [pack_pc_mul8_toNat hm hbh1.bankSafe.hpc, pack_pc_add1_toNat hm h1Nat]
    have hop2 : @pb0 pp.words (((pcByte >>> 3) + 1) * 8) hf2' = BaseKind.ld4x.opcode := by
      rw [pb0_eq_getElem hf2' hidx2]; exact hbyte2
    have hcode2 := (baseWord_code_at_off hchk rfl hbh1.bankSafe.hpc hf2' hop2 rfl).trans
      (decodeBaseWord_off_eq ho2.symm hf2' hf2 hz)
    have hs2 := hInv.h2 (by simpa [mask] using hcond)
    have haux2 := aux_step2 (aux_ld4x (hhi := hInv.props.1) (hmem := hInv.props.2.1) hs2)
    obtain ⟨_, hstep2⟩ := step_base_one hbh1.bankSafe hcode2 haux2
    exact of_packedStepRel_pcByte hchk (by rw [pack_pcByte_add16_u, ← hpcB])
      (PackedStepRel.trans hs hstep1f _ (PackedStepRel.one hbh1.bankSafe _ hstep2))

end LeanQbe.T.FastInterp
