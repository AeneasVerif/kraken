/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.Pack64SuperChainLemmas

/-!
# Soundness Proofs for Secondary Triple Superinstructions (`Pack64SuperChainLemmas2`)

Companion module to `Pack64SuperChainLemmas` proving `execSupN_sound` (`PackStepOutSpec`) for the
`11` secondary triple superinstructions (`14, 33, 38, 40, 49, 54, 59, 60, 69, 71, 76`), keeping
every FastInterp module strictly under `2,500` LOC.
-/

set_option autoImplicit false

namespace LeanQbe.T.FastInterp

local macro "cok" h:term : tactic =>
  `(tactic| (have h_ := $h; dsimp only [VM.InstrSafe, decodeBaseWord, Frame.SlotOk] at h_ ⊢;
             (try rw [Frame.set_size] at h_); (try rw [Frame.set_size] at h_); exact h_))

private theorem st8_size_lt {mem : ByteArray} {a : USize} {v : UInt64}
    {ha : a.toNat + 7 < mem.size} {hmem : mem.size < USize.size} :
    (st8 mem a v ha hmem).size < USize.size := by
  unfold st8; rw [ByteArray.size_usetUInt64LE]; exact hmem

private theorem subb_diff_congr {a a' b b' c c' : UInt64}
    (ha : a = a') (hb : b = b') (hc : c = c') :
    a - b - (decide (c != 0)).toUInt64 = a' - b' - (decide (c' != 0)).toUInt64 := by
  subst ha; subst hb; subst hc; rfl

private theorem subb_brw_congr {a a' b b' c c' : UInt64}
    (ha : a = a') (hb : b = b') (hc : c = c') :
    ((decide (a < b)).toUInt64 ||| ((decide (a == b)).toUInt64 &&& (decide (c != 0)).toUInt64)) =
    ((decide (a' < b')).toUInt64 ||| ((decide (a' == b')).toUInt64 &&&
      (decide (c' != 0)).toUInt64)) := by
  subst ha; subst hb; subst hc; rfl

private theorem frame_get_set_eq {hi : ByteArray} {hhi : hi.size < USize.size}
    {d s : Slot} {v : UInt64} {hd : Frame.SlotOk hi d}
    {hs : Frame.SlotOk (Frame.set hi d v hd hhi) s}
    {hhi' : (Frame.set hi d v hd hhi).size < USize.size} :
    Frame.get (Frame.set hi d v hd hhi) s hs hhi' =
      if s = d then v else Frame.get hi s (chain_slotOk_set hs) hhi := by
  by_cases h : s = d
  · simp only [h, ↓reduceIte]; exact frame_get_set_same' rfl
  · simp only [h, ↓reduceIte]; exact frame_get_set_other' (Ne.symm h) (chain_slotOk_set hs)

/-! ## 1. `skipDead = 0` Secondary Triples (`49, 59, 54, 76, 69, 60`) -/

public theorem execSup49_sound {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp = true)
    {w : ByteArray} (hw : w = pp.words) {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
    (hpB : PackHaltsByte P pcByte hi mem bank)
    (hInv : Chain3Inv w pcByte hi mem .st8 .addI64 .jmp .none)
    (hOp : pb0 w hInv.props.2.2.2.1 = 49) :
    PackStepOutSpec P w pcByte hi mem bank
      (execSup49 w pcByte hi mem hInv fun pc' hi' mem' => .next pc' hi' mem' bank) := by
  have haux1 := aux_st8 (hhi := hInv.props.1) (hmem := hInv.props.2.1) hInv.h1
  let mem1 := st8 mem
      (Frame.get hi (ss2 w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1) (aux_ok hInv.h1.2.1)
        hInv.props.1).toUSize
      (Frame.get hi (ss1 w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1) (aux_ok hInv.h1.1)
        hInv.props.1)
      (aux_lt (hInv.h1.2.2 hInv.props.1 hInv.h1.2.1)) hInv.props.2.1
  have hmem1 : mem1.size < USize.size := st8_size_lt
  have hs2 := hInv.h2 haux1
  have haux2 := aux2_addI64 (hhi := hInv.props.1) (hmem := hmem1) hs2
  let hi2 := Frame.set hi (ss1 w (pcByte + 8) hInv.props.2.2.2.2.1 hInv.props.2.2.1)
      (Frame.get hi (ss2 w (pcByte +
        8) hInv.props.2.2.2.2.1 hInv.props.2.2.1) (aux_ok hs2.2) hInv.props.1 +
        (simm w (pcByte + 8) hInv.props.2.2.2.2.1 hInv.props.2.2.1).toUInt64)
      (aux_ok hs2.1) hInv.props.1
  have hhi2 : hi2.size < USize.size := chain_set_lt
  have hs3 := hInv.h3 hInv.props.1 hmem1 haux1 haux2
  have haux3 := aux3_jmp (hhi := hhi2) (hmem := hmem1) hs3
  obtain ⟨_, _, _, _, _, _, _, _, hrel⟩ :=
    triple_bankSteps hchk hw hpB hInv hOp (sd := 0) rfl
      hInv.props.1 hmem1 hhi2 hmem1 haux1 haux2 haux3
  have hal := triple_tgt_align hchk hw hpB hInv hOp (sd := 0) rfl rfl hInv.props.1 hmem1 haux1 haux2
  dsimp only [execSup49, PackStepOutSpec]
  exact of_packedStepRel_pcByte hchk hal.symm hrel

public theorem execSup59_sound {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp = true)
    {w : ByteArray} (hw : w = pp.words) {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
    (hpB : PackHaltsByte P pcByte hi mem bank)
    (hInv : Chain3Inv w pcByte hi mem .st8 .addI32 .jmp .none)
    (hOp : pb0 w hInv.props.2.2.2.1 = 59) :
    PackStepOutSpec P w pcByte hi mem bank
      (execSup59 w pcByte hi mem hInv fun pc' hi' mem' => .next pc' hi' mem' bank) := by
  have haux1 := aux_st8 (hhi := hInv.props.1) (hmem := hInv.props.2.1) hInv.h1
  let mem1 := st8 mem
      (Frame.get hi (ss2 w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1) (aux_ok hInv.h1.2.1)
        hInv.props.1).toUSize
      (Frame.get hi (ss1 w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1) (aux_ok hInv.h1.1)
        hInv.props.1)
      (aux_lt (hInv.h1.2.2 hInv.props.1 hInv.h1.2.1)) hInv.props.2.1
  have hmem1 : mem1.size < USize.size := st8_size_lt
  have hs2 := hInv.h2 haux1
  have haux2 := aux2_addI32 (hhi := hInv.props.1) (hmem := hmem1) hs2
  let hi2 := Frame.set hi (ss1 w (pcByte + 8) hInv.props.2.2.2.2.1 hInv.props.2.2.1)
      ((Frame.get hi (ss2 w (pcByte +
        8) hInv.props.2.2.2.2.1 hInv.props.2.2.1) (aux_ok hs2.2) hInv.props.1 +
        (simm w (pcByte + 8) hInv.props.2.2.2.2.1 hInv.props.2.2.1).toUInt64) &&& 0xffffffff)
      (aux_ok hs2.1) hInv.props.1
  have hhi2 : hi2.size < USize.size := chain_set_lt
  have hs3 := hInv.h3 hInv.props.1 hmem1 haux1 haux2
  have haux3 := aux3_jmp (hhi := hhi2) (hmem := hmem1) hs3
  obtain ⟨_, _, _, _, _, _, _, _, hrel⟩ :=
    triple_bankSteps hchk hw hpB hInv hOp (sd := 0) rfl
      hInv.props.1 hmem1 hhi2 hmem1 haux1 haux2 haux3
  have hal := triple_tgt_align hchk hw hpB hInv hOp (sd := 0) rfl rfl hInv.props.1 hmem1 haux1 haux2
  dsimp only [execSup59, PackStepOutSpec]
  exact of_packedStepRel_pcByte hchk hal.symm hrel

public theorem execSup54_sound {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp = true)
    {w : ByteArray} (hw : w = pp.words) {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
    (hpB : PackHaltsByte P pcByte hi mem bank)
    (hInv : Chain3Inv w pcByte hi mem .addM64 .ld1 .jeqI8 .triAddLdBr)
    (hOp : pb0 w hInv.props.2.2.2.1 = 54) :
    PackStepOutSpec P w pcByte hi mem bank
      (execSup54 w pcByte hi mem hInv fun pc' hi' mem' => .next pc' hi' mem' bank) := by
  have hm := (checkPacked_sound hchk).1
  have hpcB := packHaltsByte_pcByte hm hpB
  have hch := hInv.hch
  simp only [checkSuperChainTripleBytes, Bool.and_eq_true, beq_iff_eq] at hch
  have haux1 := aux_addM64 (hhi := hInv.props.1) (hmem := hInv.props.2.1) hInv.h1
  have hs2 := hInv.h2 haux1
  let v1 :=
    Frame.get hi (ss2 w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1) (aux_ok hInv.h1.2.1)
    hInv.props.1 +
      Frame.get hi (ss3 w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1) (aux_ok hInv.h1.2.2)
        hInv.props.1
  let hi1 := Frame.set hi (ss1 w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1) v1
      (aux_ok hInv.h1.1) hInv.props.1
  have hhi1 : hi1.size < USize.size := chain_set_lt
  have haux2 := aux2_ld1 (hhi := hhi1) (hmem := hInv.props.2.1) hs2
  let v2raw := ld1 mem (Frame.get hi1 (ss2 w (pcByte + 8) hInv.props.2.2.2.2.1 hInv.props.2.2.1)
      (aux_ok hs2.2.1) hhi1).toUSize (aux_lt (hs2.2.2 hhi1 hs2.2.1))
  let hi2 := Frame.set hi1 (ss1 w (pcByte + 8) hInv.props.2.2.2.2.1 hInv.props.2.2.1) v2raw
      (aux_ok hs2.1) hhi1
  have hhi2 : hi2.size < USize.size := chain_set_lt
  have hs3 := hInv.h3 hhi1 hInv.props.2.1 haux1 haux2
  have haux3 := aux3_jeqI8 (hhi := hhi2) (hmem := hInv.props.2.1) hs3
  obtain ⟨_, _, _, _, _, _, _, _, hrel⟩ :=
    triple_bankSteps hchk hw hpB hInv hOp (sd := 0) rfl
      hhi1 hInv.props.2.1 hhi2 hInv.props.2.1 haux1 haux2 haux3
  have hal := triple_tgt_align hchk hw hpB hInv hOp (sd :=
    0) rfl rfl hhi1 hInv.props.2.1 haux1 haux2
  have ha2Eq : Frame.get hi1 (ss2 w (pcByte + 8) hInv.props.2.2.2.2.1 hInv.props.2.2.1)
      (aux_ok hs2.2.1) hhi1 = v1 :=
    frame_get_set_same' (chain_u8_toUInt16_eq hch.1.symm)
  have haddr2 : v1.toUSize.toNat < mem.size := chain_addr1_eq ha2Eq (hs2.2.2 hhi1 hs2.2.1)
  let v2 := ld1 mem v1.toUSize haddr2
  have hv2Eq : v2raw = v2 := cld1_congr ha2Eq
  have hb3Eq : Frame.get hi2 (ss1 w (pcByte + 16) hInv.props.2.2.2.2.2 hInv.props.2.2.1)
      (aux_ok hs3) hhi2 = v2 :=
    (frame_get_set_same' (chain_u8_toUInt16_eq hch.2.symm)).trans hv2Eq
  have hrel' := packedStepRel_congr_next
    (if_beq_eq (b := (sb2 w (pcByte + 16) hInv.props.2.2.2.2.2 hInv.props.2.2.1).toUInt64)
      (t := (simm w (pcByte + 16) hInv.props.2.2.2.2.2 hInv.props.2.2.1 >>> 3).toUSize)
      (f := (pcByte >>> 3) + 3) hb3Eq)
    (cset2_congr (hd0' := hInv.h1.1) (hd1' := by cok hs2.1) rfl hv2Eq) rfl hrel
  dsimp only [execSup54, PackStepOutSpec]
  cases hc : (v2 == (sb2 w (pcByte + 16) hInv.props.2.2.2.2.2 hInv.props.2.2.1).toUInt64) with
  | true =>
    simp only [↓reduceIte]
    exact of_packedStepRel_pcByte hchk hal.symm
      (packedStepRel_congr_next (by simp only [hc, ↓reduceIte]) rfl rfl hrel')
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact of_packedStepRel_pcByte hchk (by rw [pack_pcByte_add24_u, ← hpcB])
      (packedStepRel_congr_next (by simp only [hc, Bool.false_eq_true, ↓reduceIte]) rfl rfl hrel')

public theorem execSup76_sound {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp = true)
    {w : ByteArray} (hw : w = pp.words) {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
    (hpB : PackHaltsByte P pcByte hi mem bank)
    (hInv : Chain3Inv w pcByte hi mem .ld4x .ld1x .jneI8 .triOpLd1xBr)
    (hOp : pb0 w hInv.props.2.2.2.1 = 76) :
    PackStepOutSpec P w pcByte hi mem bank
      (execSup76 w pcByte hi mem hInv fun pc' hi' mem' => .next pc' hi' mem' bank) := by
  have hm := (checkPacked_sound hchk).1
  have hpcB := packHaltsByte_pcByte hm hpB
  have hch := hInv.hch
  simp only [checkSuperChainTripleBytes, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hch
  have haux1 := aux_ld4x (hhi := hInv.props.1) (hmem := hInv.props.2.1) hInv.h1
  have hs2 := hInv.h2 haux1
  let v1 := ld4 mem
      (Frame.get hi (ss2 w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1) (aux_ok hInv.h1.2.1)
        hInv.props.1 +
        (Frame.get hi (ss3 w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1) (aux_ok hInv.h1.2.2.1)
          hInv.props.1 <<< 2) +
        (simm w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1).toUInt64).toUSize
      (aux_lt (hInv.h1.2.2.2 hInv.props.1 hInv.h1.2.1 hInv.h1.2.2.1)) hInv.props.2.1
  let hi1 := Frame.set hi (ss1 w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1) v1
      (aux_ok hInv.h1.1) hInv.props.1
  have hhi1 : hi1.size < USize.size := chain_set_lt
  have haux2 := aux2_ld1x (hhi := hhi1) (hmem := hInv.props.2.1) hs2
  let v2raw := ld1 mem
      (Frame.get hi1 (ss2 w (pcByte +
        8) hInv.props.2.2.2.2.1 hInv.props.2.2.1) (aux_ok hs2.2.1) hhi1 +
       Frame.get hi1 (ss3 w (pcByte +
         8) hInv.props.2.2.2.2.1 hInv.props.2.2.1) (aux_ok hs2.2.2.1) hhi1 +
       (simm w (pcByte + 8) hInv.props.2.2.2.2.1 hInv.props.2.2.1).toUInt64).toUSize
      (aux_lt (hs2.2.2.2 hhi1 hs2.2.1 hs2.2.2.1))
  let hi2 := Frame.set hi1 (ss1 w (pcByte + 8) hInv.props.2.2.2.2.1 hInv.props.2.2.1) v2raw
      (aux_ok hs2.1) hhi1
  have hhi2 : hi2.size < USize.size := chain_set_lt
  have hs3 := hInv.h3 hhi1 hInv.props.2.1 haux1 haux2
  have haux3 := aux3_jneI8 (hhi := hhi2) (hmem := hInv.props.2.1) hs3
  obtain ⟨_, _, _, _, _, _, _, _, hrel⟩ :=
    triple_bankSteps hchk hw hpB hInv hOp (sd := 0) rfl
      hhi1 hInv.props.2.1 hhi2 hInv.props.2.1 haux1 haux2 haux3
  have hal := triple_tgt_align hchk hw hpB hInv hOp (sd :=
    0) rfl rfl hhi1 hInv.props.2.1 haux1 haux2
  have hb2Ok : Frame.SlotOk hi (ss2 w (pcByte + 8) hInv.props.2.2.2.2.1 hInv.props.2.2.1) :=
    by cok hs2.2.1
  let a2 :=
    Frame.get hi (ss2 w (pcByte + 8) hInv.props.2.2.2.2.1 hInv.props.2.2.1) hb2Ok hInv.props.1 +
      v1 + (simm w (pcByte + 8) hInv.props.2.2.2.2.1 hInv.props.2.2.1).toUInt64
  have ha2Eq :
      Frame.get hi1 (ss2 w (pcByte +
        8) hInv.props.2.2.2.2.1 hInv.props.2.2.1) (aux_ok hs2.2.1) hhi1 +
      Frame.get hi1 (ss3 w (pcByte +
        8) hInv.props.2.2.2.2.1 hInv.props.2.2.1) (aux_ok hs2.2.2.1) hhi1 +
      (simm w (pcByte + 8) hInv.props.2.2.2.2.1 hInv.props.2.2.1).toUInt64 = a2 :=
    congrArg (· + _) (chain_bin_congr (· + ·)
      (frame_get_set_other' (chain_u8_toUInt16_ne hch.1.2) hb2Ok)
      (frame_get_set_same' (chain_u8_toUInt16_eq hch.1.1.symm)))
  have haddr2 : a2.toUSize.toNat < mem.size :=
    chain_addr1_eq ha2Eq (hs2.2.2.2 hhi1 hs2.2.1 hs2.2.2.1)
  let v2 := ld1 mem a2.toUSize haddr2
  have hv2Eq : v2raw = v2 := cld1_congr ha2Eq
  have hb3Eq : Frame.get hi2 (ss1 w (pcByte + 16) hInv.props.2.2.2.2.2 hInv.props.2.2.1)
      (aux_ok hs3) hhi2 = v2 :=
    (frame_get_set_same' (chain_u8_toUInt16_eq hch.2.symm)).trans hv2Eq
  have hrel' := packedStepRel_congr_next
    (if_bne_eq (b := (sb2 w (pcByte + 16) hInv.props.2.2.2.2.2 hInv.props.2.2.1).toUInt64)
      (t := (simm w (pcByte + 16) hInv.props.2.2.2.2.2 hInv.props.2.2.1 >>> 3).toUSize)
      (f := (pcByte >>> 3) + 3) hb3Eq)
    (cset2_congr (hd0' := hInv.h1.1) (hd1' := by cok hs2.1) rfl hv2Eq) rfl hrel
  dsimp only [execSup76, PackStepOutSpec]
  cases hc : (v2 != (sb2 w (pcByte + 16) hInv.props.2.2.2.2.2 hInv.props.2.2.1).toUInt64) with
  | true =>
    simp only [↓reduceIte]
    exact of_packedStepRel_pcByte hchk hal.symm
      (packedStepRel_congr_next (by simp only [hc, ↓reduceIte]) rfl rfl hrel')
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact of_packedStepRel_pcByte hchk (by rw [pack_pcByte_add24_u, ← hpcB])
      (packedStepRel_congr_next (by simp only [hc, Bool.false_eq_true, ↓reduceIte]) rfl rfl hrel')

public theorem execSup69_sound {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp = true)
    {w : ByteArray} (hw : w = pp.words) {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
    (hpB : PackHaltsByte P pcByte hi mem bank)
    (hInv : Chain3Inv w pcByte hi mem .ld4 .addI64 .andI32 .triLdAddAnd)
    (hOp : pb0 w hInv.props.2.2.2.1 = 69) :
    PackStepOutSpec P w pcByte hi mem bank
      (execSup69 w pcByte hi mem hInv fun pc' hi' mem' => .next pc' hi' mem' bank) := by
  have hm := (checkPacked_sound hchk).1
  have hpcB := packHaltsByte_pcByte hm hpB
  have hch := hInv.hch
  simp only [checkSuperChainTripleBytes, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hch
  have haux1 := aux_ld4 (hhi := hInv.props.1) (hmem := hInv.props.2.1) hInv.h1
  have hs2 := hInv.h2 haux1
  let v1 := ld4 mem
      (Frame.get hi (ss2 w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1) (aux_ok hInv.h1.2.1)
        hInv.props.1).toUSize
      (aux_lt (hInv.h1.2.2 hInv.props.1 hInv.h1.2.1)) hInv.props.2.1
  let hi1 := Frame.set hi (ss1 w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1) v1
      (aux_ok hInv.h1.1) hInv.props.1
  have hhi1 : hi1.size < USize.size := chain_set_lt
  have haux2 := aux2_addI64 (hhi := hhi1) (hmem := hInv.props.2.1) hs2
  let hi2 := Frame.set hi1 (ss1 w (pcByte + 8) hInv.props.2.2.2.2.1 hInv.props.2.2.1)
      (Frame.get hi1 (ss2 w (pcByte +
        8) hInv.props.2.2.2.2.1 hInv.props.2.2.1) (aux_ok hs2.2) hhi1 +
       (simm w (pcByte + 8) hInv.props.2.2.2.2.1 hInv.props.2.2.1).toUInt64)
      (aux_ok hs2.1) hhi1
  have hhi2 : hi2.size < USize.size := chain_set_lt
  have hs3 := hInv.h3 hhi1 hInv.props.2.1 haux1 haux2
  have haux3 := aux3_andI32 (hhi := hhi2) (hmem := hInv.props.2.1) hs3
  obtain ⟨_, _, _, _, _, _, _, _, hrel⟩ :=
    triple_bankSteps hchk hw hpB hInv hOp (sd := 0) rfl
      hhi1 hInv.props.2.1 hhi2 hInv.props.2.1 haux1 haux2 haux3
  have ha2Ok : Frame.SlotOk hi (ss2 w (pcByte + 8) hInv.props.2.2.2.2.1 hInv.props.2.2.1) :=
    by cok hs2.2
  have hv2Eq : Frame.get hi1 (ss2 w (pcByte +
    8) hInv.props.2.2.2.2.1 hInv.props.2.2.1) (aux_ok hs2.2) hhi1 +
      (simm w (pcByte + 8) hInv.props.2.2.2.2.1 hInv.props.2.2.1).toUInt64 =
      Frame.get hi (ss2 w (pcByte + 8) hInv.props.2.2.2.2.1 hInv.props.2.2.1) ha2Ok hInv.props.1 +
        (simm w (pcByte + 8) hInv.props.2.2.2.2.1 hInv.props.2.2.1).toUInt64 :=
    congrArg (· + _) (frame_get_set_other' (chain_u8_toUInt16_ne hch.1.1) ha2Ok)
  have hv3Eq : Frame.get hi2 (ss2 w (pcByte +
    16) hInv.props.2.2.2.2.2 hInv.props.2.2.1) (aux_ok hs3.2) hhi2 &&&
      (simm w (pcByte + 16) hInv.props.2.2.2.2.2 hInv.props.2.2.1).toUInt64 =
      v1 &&& (simm w (pcByte + 16) hInv.props.2.2.2.2.2 hInv.props.2.2.1).toUInt64 :=
    congrArg (· &&& _) (frame_get_set2_other_same (hd1 := aux_ok hInv.h1.1) (hd2 := aux_ok hs2.1)
      (hhi1 := hhi1) (chain_u8_toUInt16_ne hch.2) (chain_u8_toUInt16_eq hch.1.2.symm))
  dsimp only [execSup69, PackStepOutSpec]
  exact of_packedStepRel_pcByte hchk (by rw [pack_pcByte_add24_u, ← hpcB])
    (packedStepRel_congr_next rfl (cset3_congr rfl hv2Eq hv3Eq) rfl hrel)

public theorem execSup60_sound {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp = true)
    {w : ByteArray} (hw : w = pp.words) {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
    (hpB : PackHaltsByte P pcByte hi mem bank)
    (hInv : Chain3Inv w pcByte hi mem .addM64 .ld8 .subb .triAddLdSubb)
    (hOp : pb0 w hInv.props.2.2.2.1 = 60) :
    PackStepOutSpec P w pcByte hi mem bank
      (execSup60 w pcByte hi mem hInv fun pc' hi' mem' => .next pc' hi' mem' bank) := by
  have hm := (checkPacked_sound hchk).1
  have hpcB := packHaltsByte_pcByte hm hpB
  have hch := hInv.hch
  simp only [checkSuperChainTripleBytes, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hch
  have haux1 := aux_addM64 (hhi := hInv.props.1) (hmem := hInv.props.2.1) hInv.h1
  have hs2 := hInv.h2 haux1
  let v1 :=
    Frame.get hi (ss2 w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1) (aux_ok hInv.h1.2.1)
    hInv.props.1 +
      Frame.get hi (ss3 w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1) (aux_ok hInv.h1.2.2)
        hInv.props.1
  let hi1 := Frame.set hi (ss1 w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1) v1
      (aux_ok hInv.h1.1) hInv.props.1
  have hhi1 : hi1.size < USize.size := chain_set_lt
  have haux2 := aux2_ld8 (hhi := hhi1) (hmem := hInv.props.2.1) hs2
  let vaRaw := ld8 mem (Frame.get hi1 (ss2 w (pcByte + 8) hInv.props.2.2.2.2.1 hInv.props.2.2.1)
      (aux_ok hs2.2.1) hhi1).toUSize (aux_lt (hs2.2.2 hhi1 hs2.2.1)) hInv.props.2.1
  let hi2 := Frame.set hi1 (ss1 w (pcByte + 8) hInv.props.2.2.2.2.1 hInv.props.2.2.1) vaRaw
      (aux_ok hs2.1) hhi1
  have hhi2 : hi2.size < USize.size := chain_set_lt
  have hs3 := hInv.h3 hhi1 hInv.props.2.1 haux1 haux2
  have haux3 := aux3_subb (hhi := hhi2) (hmem := hInv.props.2.1) hs3
  obtain ⟨_, _, _, _, _, _, _, _, hrel⟩ :=
    triple_bankSteps hchk hw hpB hInv hOp (sd := 0) rfl
      hhi1 hInv.props.2.1 hhi2 hInv.props.2.1 haux1 haux2 haux3
  have ha2Eq : Frame.get hi1 (ss2 w (pcByte + 8) hInv.props.2.2.2.2.1 hInv.props.2.2.1)
      (aux_ok hs2.2.1) hhi1 = v1 :=
    frame_get_set_same' (chain_u8_toUInt16_eq hch.1.1.1.1.1.symm)
  have haddr : v1.toUSize.toNat + 7 < mem.size := chain_addr_eq ha2Eq (hs2.2.2 hhi1 hs2.2.1)
  let va := ld8 mem v1.toUSize haddr hInv.props.2.1
  have hvaRawEq : vaRaw = va := cld8_congr ha2Eq
  have hvaEq : Frame.get hi2 (ss3 w (pcByte + 16) hInv.props.2.2.2.2.2 hInv.props.2.2.1)
      (aux_ok hs3.2.2.1) hhi2 = va :=
    (frame_get_set_same' (chain_u8_toUInt16_eq hch.1.1.1.1.2.symm)).trans hvaRawEq
  have hvbOk : Frame.SlotOk hi (ss4 w (pcByte + 16) hInv.props.2.2.2.2.2 hInv.props.2.2.1) :=
    by cok hs3.2.2.2.1
  have hcinOk : Frame.SlotOk hi (ss5 w (pcByte + 16) hInv.props.2.2.2.2.2 hInv.props.2.2.1) :=
    by cok hs3.2.2.2.2
  have hvbEq : Frame.get hi2 (ss4 w (pcByte + 16) hInv.props.2.2.2.2.2 hInv.props.2.2.1)
      (aux_ok hs3.2.2.2.1) hhi2 =
      Frame.get hi (ss4 w (pcByte + 16) hInv.props.2.2.2.2.2 hInv.props.2.2.1) hvbOk hInv.props.1 :=
    frame_get_set2_other_other (hd1 := aux_ok hInv.h1.1) (hd2 := aux_ok hs2.1) (hhi1 := hhi1)
      (chain_u8_toUInt16_ne hch.1.1.1.2) (chain_u8_toUInt16_ne hch.1.2) hvbOk
  have hcinEq : Frame.get hi2 (ss5 w (pcByte + 16) hInv.props.2.2.2.2.2 hInv.props.2.2.1)
      (aux_ok hs3.2.2.2.2) hhi2 =
      Frame.get hi (ss5 w (pcByte +
        16) hInv.props.2.2.2.2.2 hInv.props.2.2.1) hcinOk hInv.props.1 :=
    frame_get_set2_other_other (hd1 := aux_ok hInv.h1.1) (hd2 := aux_ok hs2.1) (hhi1 := hhi1)
      (chain_u8_toUInt16_ne hch.1.1.2) (chain_u8_toUInt16_ne hch.2) hcinOk
  have hdiffEq := subb_diff_congr hvaEq hvbEq hcinEq
  have hbrwEq := subb_brw_congr hvaEq hvbEq hcinEq
  dsimp only [execSup60, PackStepOutSpec]
  dsimp only [cset2] at hrel
  exact of_packedStepRel_pcByte hchk (by rw [pack_pcByte_add24_u, ← hpcB])
    (packedStepRel_congr_next rfl (cset4_congr rfl hvaRawEq hdiffEq hbrwEq) rfl hrel)

/-! ## 2. `skipDead > 0` Secondary Triples (`14, 38, 40, 33, 71`) -/

public theorem execSup14_sound {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp = true)
    {w : ByteArray} (hw : w = pp.words) {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
    (hpB : PackHaltsByte P pcByte hi mem bank)
    (hdirImpl : pp.dirtyOk = true → bank.dirtyOk = true)
    (hInv : Chain3Inv w pcByte hi mem .shlI64 .or .st8 .triShlOrSt8)
    (hOp : pb0 w hInv.props.2.2.2.1 = 14) :
    PackStepOutSpec P w pcByte hi mem bank
      (execSup14 w pcByte hi mem hInv fun pc' hi' mem' => .next pc' hi' mem' bank) := by
  subst hw
  have hm := (checkPacked_sound hchk).1
  have hpcB := packHaltsByte_pcByte hm hpB
  have hch := hInv.hch
  simp only [checkSuperChainTripleBytes, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hch
  have haux1 := aux_shlI64 (hhi := hInv.props.1) (hmem := hInv.props.2.1) hInv.h1
  have hs2 := hInv.h2 haux1
  let d1 := ss1 pp.words pcByte hInv.props.2.2.2.1 hInv.props.2.2.1
  let d2 := ss1 pp.words (pcByte + 8) hInv.props.2.2.2.2.1 hInv.props.2.2.1
  let v1 :=
    Frame.get hi (ss2 pp.words pcByte hInv.props.2.2.2.1 hInv.props.2.2.1) (aux_ok hInv.h1.2)
    hInv.props.1 <<<
      (sb3 pp.words pcByte hInv.props.2.2.2.1 hInv.props.2.2.1).toUInt64
  let hi1 := Frame.set hi d1 v1 (aux_ok hInv.h1.1) hInv.props.1
  have hhi1 : hi1.size < USize.size := chain_set_lt
  have haux2 := aux2_or (hhi := hhi1) (hmem := hInv.props.2.1) hs2
  let hi2 := Frame.set hi1 d2
      (Frame.get hi1 (ss2 pp.words (pcByte +
        8) hInv.props.2.2.2.2.1 hInv.props.2.2.1) (aux_ok hs2.2.1) hhi1 |||
       Frame.get hi1 (ss3 pp.words (pcByte +
         8) hInv.props.2.2.2.2.1 hInv.props.2.2.1) (aux_ok hs2.2.2) hhi1)
      (aux_ok hs2.1) hhi1
  have hhi2 : hi2.size < USize.size := chain_set_lt
  have hs3 := hInv.h3 hhi1 hInv.props.2.1 haux1 haux2
  have haux3 := aux3_st8 (hhi := hhi2) (hmem := hInv.props.2.1) hs3
  obtain ⟨hc1, hc2, hcr0, hstep0, hcr1, hstep1, hcr2, hstep2, _⟩ :=
    triple_bankSteps hchk rfl hpB hInv hOp (sd := 3) rfl
      hhi1 hInv.props.2.1 hhi2 hInv.props.2.1 haux1 haux2 haux3
  have hdescW : superDescOfOp? (pp.words[(pcByte >>> 3).toNat * 8]'(by
      have hpc0 : (pcByte >>> 3).toNat < P.code.size := (packHaltsByte_bankSafe hm hpB).hpc
      have := checkMeta_words_size hm; omega)) =
      some ⟨14, .triple .shlI64 .or .st8, .triShlOrSt8, 3⟩ := by
    rw [← pb0_eq_words_get hchk hpB (hf := hInv.props.2.2.2.1), hOp]; rfl
  cases hdir : pp.dirtyOk with
  | false =>
    have hpc0 : (pcByte >>> 3).toNat < P.code.size := (packHaltsByte_bankSafe hm hpB).hpc
    exact False.elim (superDeadAt_skip3_not33_clean rfl (by decide)
      (checkPacked_superDead_clean hchk hdir hpc0 hdescW))
  | true =>
    have ha2Ok : Frame.SlotOk hi (ss2 pp.words (pcByte +
      8) hInv.props.2.2.2.2.1 hInv.props.2.2.1) := by cok hs2.2.1
    have ha3Ok : Frame.SlotOk hi (ss2 pp.words (pcByte +
      16) hInv.props.2.2.2.2.2 hInv.props.2.2.1) := by cok hs3.2.1
    let v2 :=
      Frame.get hi (ss2 pp.words (pcByte +
      8) hInv.props.2.2.2.2.1 hInv.props.2.2.1) ha2Ok hInv.props.1 ||| v1
    have hv2Eq :
        Frame.get hi1 (ss2 pp.words (pcByte +
          8) hInv.props.2.2.2.2.1 hInv.props.2.2.1) (aux_ok hs2.2.1) hhi1 |||
        Frame.get hi1 (ss3 pp.words (pcByte +
          8) hInv.props.2.2.2.2.1 hInv.props.2.2.1) (aux_ok hs2.2.2) hhi1 = v2 :=
      chain_bin_congr (· ||| ·)
        (frame_get_set_other' (chain_u8_toUInt16_ne hch.1.1.1.2) ha2Ok)
        (frame_get_set_same' (chain_u8_toUInt16_eq hch.1.1.1.1.symm))
    have hv3Eq : Frame.get hi2 (ss1 pp.words (pcByte + 16) hInv.props.2.2.2.2.2 hInv.props.2.2.1)
        (aux_ok hs3.1) hhi2 = v2 :=
      (frame_get_set_same' (chain_u8_toUInt16_eq hch.1.1.2.symm)).trans hv2Eq
    have ha3Eq : Frame.get hi2 (ss2 pp.words (pcByte + 16) hInv.props.2.2.2.2.2 hInv.props.2.2.1)
        (aux_ok hs3.2.1) hhi2 =
        Frame.get hi (ss2 pp.words (pcByte +
          16) hInv.props.2.2.2.2.2 hInv.props.2.2.1) ha3Ok hInv.props.1 :=
      frame_get_set2_other_other (hd1 := aux_ok hInv.h1.1) (hd2 := aux_ok hs2.1) (hhi1 := hhi1)
        (chain_u8_toUInt16_ne hch.1.2) (chain_u8_toUInt16_ne hch.2) ha3Ok
    have hhi2Eq : hi2 = cset2 hi hInv.props.1 d1 d2 v1 v2 hInv.h1.1 (by cok hs2.1) :=
      cset2_congr rfl hv2Eq
    have haddr3 := chain_addr_eq ha3Eq (hs3.2.2 hhi2 hs3.2.1)
    have hstep2' := stepBank_congr_next rfl hhi2Eq (cst8_congr ha3Eq hv3Eq (h2 := haddr3)) hstep2
    dsimp only [execSup14, PackStepOutSpec]
    refine packStepSpec_of_liveSteps3 hchk hdir (hdirImpl hdir) hcr0 hstep0 hcr1 hstep1 hcr2 hstep2'
      (by rw [pack_pcByte_add24_u, ← hpcB]) cset2_size.symm hdescW
      fun idx hidx hge0 hlt0 hge3 hlt3 hsd sl hsl hlv h1 h2 hz1 => ?_
    rw [frame_get_cset2_eq]
    obtain ⟨h2lt, _, hdead1, hdead2⟩ :=
      superDeadAt_skip3_ft_dirty rfl rfl (by decide) (by decide) hsd
    have hpc3 : ((pcByte >>> 3) + 3).toNat = (pcByte >>> 3).toNat + 3 :=
      pc_add3_toNat_of_lt hm (packHaltsByte_bankSafe hm hpB).hpc
    have hoff : ((pcByte >>> 3) + 3).toNat - (P.fns[idx]'hidx).entry.toNat =
        (pcByte >>> 3).toNat - (P.fns[idx]'hidx).entry.toNat + 3 := by omega
    by_cases hs2eq : sl = d2
    · exfalso; subst hs2eq
      have h2eq := sb1_add8_eq_words_get hchk hpB (hf :=
        hInv.props.2.2.2.2.1) hInv.props.2.2.1 (by omega)
      have hd2Nat : d2.toNat = (pp.words[((pcByte >>> 3).toNat + 1) * 8 + 1]'(by
        have := checkMeta_words_size hm; omega)).toNat := by
        change (sb1 pp.words (pcByte + 8) hInv.props.2.2.2.2.1 hInv.props.2.2.1).toUInt16.toNat = _
        rw [slot_toNat_u8, h2eq]
      rw [hoff, hd2Nat, hdead2] at hlv; cases hlv
    · simp only [hs2eq, ↓reduceIte]
      by_cases hs1eq : sl = d1
      · exfalso; subst hs1eq
        have h1eq := sb1_eq_words_get hchk hpB (hf := hInv.props.2.2.2.1) hInv.props.2.2.1
        have hd1Nat : d1.toNat = (pp.words[(pcByte >>> 3).toNat * 8 + 1]'(by
          have := checkMeta_words_size hm; omega)).toNat := by
          change (sb1 pp.words pcByte hInv.props.2.2.2.1 hInv.props.2.2.1).toUInt16.toNat = _
          rw [slot_toNat_u8, h1eq]
        rw [hoff, hd1Nat, hdead1] at hlv; cases hlv
      · simp only [hs1eq, ↓reduceIte]

public theorem execSup38_sound {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp = true)
    {w : ByteArray} (hw : w = pp.words) {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
    (hpB : PackHaltsByte P pcByte hi mem bank)
    (hdirImpl : pp.dirtyOk = true → bank.dirtyOk = true)
    (hInv : Chain3Inv w pcByte hi mem .addM64 .ld8 .st8 .triAddLdSt8)
    (hOp : pb0 w hInv.props.2.2.2.1 = 38) :
    PackStepOutSpec P w pcByte hi mem bank
      (execSup38 w pcByte hi mem hInv fun pc' hi' mem' => .next pc' hi' mem' bank) := by
  subst hw
  have hm := (checkPacked_sound hchk).1
  have hpcB := packHaltsByte_pcByte hm hpB
  have hch := hInv.hch
  simp only [checkSuperChainTripleBytes, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hch
  have haux1 := aux_addM64 (hhi := hInv.props.1) (hmem := hInv.props.2.1) hInv.h1
  have hs2 := hInv.h2 haux1
  let d1 := ss1 pp.words pcByte hInv.props.2.2.2.1 hInv.props.2.2.1
  let d2 := ss1 pp.words (pcByte + 8) hInv.props.2.2.2.2.1 hInv.props.2.2.1
  let v1 :=
    Frame.get hi (ss2 pp.words pcByte hInv.props.2.2.2.1 hInv.props.2.2.1) (aux_ok hInv.h1.2.1)
    hInv.props.1 +
      Frame.get hi (ss3 pp.words pcByte hInv.props.2.2.2.1 hInv.props.2.2.1) (aux_ok hInv.h1.2.2)
        hInv.props.1
  let hi1 := Frame.set hi d1 v1 (aux_ok hInv.h1.1) hInv.props.1
  have hhi1 : hi1.size < USize.size := chain_set_lt
  have haux2 := aux2_ld8 (hhi := hhi1) (hmem := hInv.props.2.1) hs2
  let v2raw :=
    ld8 mem (Frame.get hi1 (ss2 pp.words (pcByte + 8) hInv.props.2.2.2.2.1 hInv.props.2.2.1)
      (aux_ok hs2.2.1) hhi1).toUSize (aux_lt (hs2.2.2 hhi1 hs2.2.1)) hInv.props.2.1
  let hi2 := Frame.set hi1 d2 v2raw (aux_ok hs2.1) hhi1
  have hhi2 : hi2.size < USize.size := chain_set_lt
  have hs3 := hInv.h3 hhi1 hInv.props.2.1 haux1 haux2
  have haux3 := aux3_st8 (hhi := hhi2) (hmem := hInv.props.2.1) hs3
  obtain ⟨hc1, hc2, hcr0, hstep0, hcr1, hstep1, hcr2, hstep2, _⟩ :=
    triple_bankSteps hchk rfl hpB hInv hOp (sd := 3) rfl
      hhi1 hInv.props.2.1 hhi2 hInv.props.2.1 haux1 haux2 haux3
  have hdescW : superDescOfOp? (pp.words[(pcByte >>> 3).toNat * 8]'(by
      have hpc0 : (pcByte >>> 3).toNat < P.code.size := (packHaltsByte_bankSafe hm hpB).hpc
      have := checkMeta_words_size hm; omega)) =
      some ⟨38, .triple .addM64 .ld8 .st8, .triAddLdSt8, 3⟩ := by
    rw [← pb0_eq_words_get hchk hpB (hf := hInv.props.2.2.2.1), hOp]; rfl
  cases hdir : pp.dirtyOk with
  | false =>
    have hpc0 : (pcByte >>> 3).toNat < P.code.size := (packHaltsByte_bankSafe hm hpB).hpc
    exact False.elim (superDeadAt_skip3_not33_clean rfl (by decide)
      (checkPacked_superDead_clean hchk hdir hpc0 hdescW))
  | true =>
    have ha2Eq : Frame.get hi1 (ss2 pp.words (pcByte + 8) hInv.props.2.2.2.2.1 hInv.props.2.2.1)
        (aux_ok hs2.2.1) hhi1 = v1 :=
      frame_get_set_same' (chain_u8_toUInt16_eq hch.1.1.1.symm)
    have haddr2 : v1.toUSize.toNat + 7 < mem.size := chain_addr_eq ha2Eq (hs2.2.2 hhi1 hs2.2.1)
    let v2 := ld8 mem v1.toUSize haddr2 hInv.props.2.1
    have hv2Eq : v2raw = v2 := cld8_congr ha2Eq
    have hv3Eq : Frame.get hi2 (ss1 pp.words (pcByte + 16) hInv.props.2.2.2.2.2 hInv.props.2.2.1)
        (aux_ok hs3.1) hhi2 = v2 :=
      (frame_get_set_same' (chain_u8_toUInt16_eq hch.1.1.2.symm)).trans hv2Eq
    have ha3Ok : Frame.SlotOk hi (ss2 pp.words (pcByte +
      16) hInv.props.2.2.2.2.2 hInv.props.2.2.1) := by cok hs3.2.1
    have ha3Eq : Frame.get hi2 (ss2 pp.words (pcByte + 16) hInv.props.2.2.2.2.2 hInv.props.2.2.1)
        (aux_ok hs3.2.1) hhi2 =
        Frame.get hi (ss2 pp.words (pcByte +
          16) hInv.props.2.2.2.2.2 hInv.props.2.2.1) ha3Ok hInv.props.1 :=
      frame_get_set2_other_other (hd1 := aux_ok hInv.h1.1) (hd2 := aux_ok hs2.1) (hhi1 := hhi1)
        (chain_u8_toUInt16_ne hch.1.2) (chain_u8_toUInt16_ne hch.2) ha3Ok
    have hhi2Eq : hi2 = cset2 hi hInv.props.1 d1 d2 v1 v2 hInv.h1.1 (by cok hs2.1) :=
      cset2_congr rfl hv2Eq
    have haddr3 := chain_addr_eq ha3Eq (hs3.2.2 hhi2 hs3.2.1)
    have hstep2' := stepBank_congr_next rfl hhi2Eq (cst8_congr ha3Eq hv3Eq (h2 := haddr3)) hstep2
    dsimp only [execSup38, PackStepOutSpec]
    refine packStepSpec_of_liveSteps3 hchk hdir (hdirImpl hdir) hcr0 hstep0 hcr1 hstep1 hcr2 hstep2'
      (by rw [pack_pcByte_add24_u, ← hpcB]) cset2_size.symm hdescW
      fun idx hidx hge0 hlt0 hge3 hlt3 hsd sl hsl hlv h1 h2 hz1 => ?_
    rw [frame_get_cset2_eq]
    obtain ⟨h2lt, _, hdead1, hdead2⟩ :=
      superDeadAt_skip3_ft_dirty rfl rfl (by decide) (by decide) hsd
    have hpc3 : ((pcByte >>> 3) + 3).toNat = (pcByte >>> 3).toNat + 3 :=
      pc_add3_toNat_of_lt hm (packHaltsByte_bankSafe hm hpB).hpc
    have hoff : ((pcByte >>> 3) + 3).toNat - (P.fns[idx]'hidx).entry.toNat =
        (pcByte >>> 3).toNat - (P.fns[idx]'hidx).entry.toNat + 3 := by omega
    by_cases hs2eq : sl = d2
    · exfalso; subst hs2eq
      have h2eq := sb1_add8_eq_words_get hchk hpB (hf :=
        hInv.props.2.2.2.2.1) hInv.props.2.2.1 (by omega)
      have hd2Nat : d2.toNat = (pp.words[((pcByte >>> 3).toNat + 1) * 8 + 1]'(by
        have := checkMeta_words_size hm; omega)).toNat := by
        change (sb1 pp.words (pcByte + 8) hInv.props.2.2.2.2.1 hInv.props.2.2.1).toUInt16.toNat = _
        rw [slot_toNat_u8, h2eq]
      rw [hoff, hd2Nat, hdead2] at hlv; cases hlv
    · simp only [hs2eq, ↓reduceIte]
      by_cases hs1eq : sl = d1
      · exfalso; subst hs1eq
        have h1eq := sb1_eq_words_get hchk hpB (hf := hInv.props.2.2.2.1) hInv.props.2.2.1
        have hd1Nat : d1.toNat = (pp.words[(pcByte >>> 3).toNat * 8 + 1]'(by
          have := checkMeta_words_size hm; omega)).toNat := by
          change (sb1 pp.words pcByte hInv.props.2.2.2.1 hInv.props.2.2.1).toUInt16.toNat = _
          rw [slot_toNat_u8, h1eq]
        rw [hoff, hd1Nat, hdead1] at hlv; cases hlv
      · simp only [hs1eq, ↓reduceIte]

public theorem execSup40_sound {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp = true)
    {w : ByteArray} (hw : w = pp.words) {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
    (hpB : PackHaltsByte P pcByte hi mem bank)
    (hdirImpl : pp.dirtyOk = true → bank.dirtyOk = true)
    (hInv : Chain3Inv w pcByte hi mem .addM64 .movI32 .st1 .triAddMovSt1)
    (hOp : pb0 w hInv.props.2.2.2.1 = 40) :
    PackStepOutSpec P w pcByte hi mem bank
      (execSup40 w pcByte hi mem hInv fun pc' hi' mem' => .next pc' hi' mem' bank) := by
  subst hw
  have hm := (checkPacked_sound hchk).1
  have hpcB := packHaltsByte_pcByte hm hpB
  have hch := hInv.hch
  simp only [checkSuperChainTripleBytes, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hch
  have haux1 := aux_addM64 (hhi := hInv.props.1) (hmem := hInv.props.2.1) hInv.h1
  have hs2 := hInv.h2 haux1
  let d1 := ss1 pp.words pcByte hInv.props.2.2.2.1 hInv.props.2.2.1
  let d2 := ss1 pp.words (pcByte + 8) hInv.props.2.2.2.2.1 hInv.props.2.2.1
  let v1 :=
    Frame.get hi (ss2 pp.words pcByte hInv.props.2.2.2.1 hInv.props.2.2.1) (aux_ok hInv.h1.2.1)
    hInv.props.1 +
      Frame.get hi (ss3 pp.words pcByte hInv.props.2.2.2.1 hInv.props.2.2.1) (aux_ok hInv.h1.2.2)
        hInv.props.1
  let v2 := (simm pp.words (pcByte + 8) hInv.props.2.2.2.2.1 hInv.props.2.2.1).toUInt64
  let hi1 := Frame.set hi d1 v1 (aux_ok hInv.h1.1) hInv.props.1
  have hhi1 : hi1.size < USize.size := chain_set_lt
  have haux2 := aux2_movI32 (hhi := hhi1) (hmem := hInv.props.2.1) hs2
  let hi2 := Frame.set hi1 d2 v2 (aux_ok hs2) hhi1
  have hhi2 : hi2.size < USize.size := chain_set_lt
  have hs3 := hInv.h3 hhi1 hInv.props.2.1 haux1 haux2
  have haux3 := aux3_st1 (hhi := hhi2) (hmem := hInv.props.2.1) hs3
  obtain ⟨hc1, hc2, hcr0, hstep0, hcr1, hstep1, hcr2, hstep2, _⟩ :=
    triple_bankSteps hchk rfl hpB hInv hOp (sd := 1) rfl
      hhi1 hInv.props.2.1 hhi2 hInv.props.2.1 haux1 haux2 haux3
  have hdescW : superDescOfOp? (pp.words[(pcByte >>> 3).toNat * 8]'(by
      have hpc0 : (pcByte >>> 3).toNat < P.code.size := (packHaltsByte_bankSafe hm hpB).hpc
      have := checkMeta_words_size hm; omega)) =
      some ⟨40, .triple .addM64 .movI32 .st1, .triAddMovSt1, 1⟩ := by
    rw [← pb0_eq_words_get hchk hpB (hf := hInv.props.2.2.2.1), hOp]; rfl
  cases hdir : pp.dirtyOk with
  | false =>
    have hpc0 : (pcByte >>> 3).toNat < P.code.size := (packHaltsByte_bankSafe hm hpB).hpc
    exact False.elim (superDeadAt_skip1_not2_clean rfl (by decide)
      (checkPacked_superDead_clean hchk hdir hpc0 hdescW))
  | true =>
    have hne : (sb1 pp.words (pcByte + 8) hInv.props.2.2.2.2.1 hInv.props.2.2.1).toUInt16 ≠
        (sb2 pp.words (pcByte + 16) hInv.props.2.2.2.2.2 hInv.props.2.2.1).toUInt16 := by
      rw [← chain_u8_toUInt16_eq hch.2]; exact Ne.symm (chain_u8_toUInt16_ne hch.1.1)
    have hv3Eq : Frame.get hi2 (ss1 pp.words (pcByte + 16) hInv.props.2.2.2.2.2 hInv.props.2.2.1)
        (aux_ok hs3.1) hhi2 = v2 :=
      frame_get_set_same' (chain_u8_toUInt16_eq hch.1.2.symm)
    have ha3Eq : Frame.get hi2 (ss2 pp.words (pcByte + 16) hInv.props.2.2.2.2.2 hInv.props.2.2.1)
        (aux_ok hs3.2.1) hhi2 = v1 :=
      frame_get_set2_other_same (hd1 := aux_ok hInv.h1.1) (hd2 := aux_ok hs2) (hhi1 := hhi1)
        hne (chain_u8_toUInt16_eq hch.2.symm)
    have hd2Ok : Frame.SlotOk hi d2 := by cok hs2
    have hhi2Eq : hi2 = cset2 hi hInv.props.1 d1 d2 v1 v2 hInv.h1.1 hd2Ok := cset2_congr rfl rfl
    have haddr3 := chain_addr1_eq ha3Eq (hs3.2.2 hhi2 hs3.2.1)
    have hstep2' := stepBank_congr_next rfl hhi2Eq (cst1_congr ha3Eq hv3Eq (h2 := haddr3)) hstep2
    dsimp only [execSup40, PackStepOutSpec]
    refine packStepSpec_of_liveSteps3 hchk hdir (hdirImpl hdir) hcr0 hstep0 hcr1 hstep1 hcr2 hstep2'
      (by rw [pack_pcByte_add24_u, ← hpcB]) (by rw [Frame.set_size, cset2_size]) hdescW
      fun idx hidx hge0 hlt0 hge3 hlt3 hsd sl hsl hlv h1 h2 hz1 => ?_
    rw [frame_get_set_eq, frame_get_cset2_eq]
    change (if sl = d2 then v2 else Frame.get hi sl _ _) =
      (if sl = d2 then v2 else if sl = d1 then v1 else Frame.get hi sl _ _)
    by_cases hs2eq : sl = d2
    · simp only [hs2eq, ↓reduceIte]
    · simp only [hs2eq, ↓reduceIte]
      by_cases hs1eq : sl = d1
      · exfalso; subst hs1eq
        obtain ⟨h2lt, _, hdead1⟩ := superDeadAt_op40_dirty hsd
        have hpc3 : ((pcByte >>> 3) + 3).toNat = (pcByte >>> 3).toNat + 3 :=
          pc_add3_toNat_of_lt hm (packHaltsByte_bankSafe hm hpB).hpc
        have hoff : ((pcByte >>> 3) + 3).toNat - (P.fns[idx]'hidx).entry.toNat =
            (pcByte >>> 3).toNat - (P.fns[idx]'hidx).entry.toNat + 3 := by omega
        have h1eq := sb1_eq_words_get hchk hpB (hf := hInv.props.2.2.2.1) hInv.props.2.2.1
        have hd1Nat : d1.toNat = (pp.words[(pcByte >>> 3).toNat * 8 + 1]'(by
          have := checkMeta_words_size hm; omega)).toNat := by
          change (sb1 pp.words pcByte hInv.props.2.2.2.1 hInv.props.2.2.1).toUInt16.toNat = _
          rw [slot_toNat_u8, h1eq]
        rw [hoff, hd1Nat, hdead1] at hlv; cases hlv
      · simp only [hs1eq, ↓reduceIte]

public theorem execSup33_sound {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp = true)
    {w : ByteArray} (hw : w = pp.words) {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
    (hpB : PackHaltsByte P pcByte hi mem bank)
    (hdirImpl : pp.dirtyOk = true → bank.dirtyOk = true)
    (hInv : Chain3Inv w pcByte hi mem .addI32 .shlI64 .addM64 .triAddI32ShlAdd)
    (hOp : pb0 w hInv.props.2.2.2.1 = 33) :
    PackStepOutSpec P w pcByte hi mem bank
      (execSup33 w pcByte hi mem hInv fun pc' hi' mem' => .next pc' hi' mem' bank) := by
  subst hw
  have hm := (checkPacked_sound hchk).1
  have hpcB := packHaltsByte_pcByte hm hpB
  have hch := hInv.hch
  simp only [checkSuperChainTripleBytes, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hch
  have haux1 := aux_addI32 (hhi := hInv.props.1) (hmem := hInv.props.2.1) hInv.h1
  have hs2 := hInv.h2 haux1
  let d1 := ss1 pp.words pcByte hInv.props.2.2.2.1 hInv.props.2.2.1
  let d2 := ss1 pp.words (pcByte + 8) hInv.props.2.2.2.2.1 hInv.props.2.2.1
  let d3 := ss1 pp.words (pcByte + 16) hInv.props.2.2.2.2.2 hInv.props.2.2.1
  let v1 := (Frame.get hi (ss2 pp.words pcByte hInv.props.2.2.2.1 hInv.props.2.2.1)
      (aux_ok hInv.h1.2) hInv.props.1 +
        (simm pp.words pcByte hInv.props.2.2.2.1 hInv.props.2.2.1).toUInt64) &&&
      0xffffffff
  let v2 := v1 <<< (sb3 pp.words (pcByte + 8) hInv.props.2.2.2.2.1 hInv.props.2.2.1).toUInt64
  let hi1 := Frame.set hi d1 v1 (aux_ok hInv.h1.1) hInv.props.1
  have hhi1 : hi1.size < USize.size := chain_set_lt
  have haux2 := aux2_shlI64 (hhi := hhi1) (hmem := hInv.props.2.1) hs2
  let hi2 := Frame.set hi1 d2
      (Frame.get hi1 (ss2 pp.words (pcByte +
        8) hInv.props.2.2.2.2.1 hInv.props.2.2.1) (aux_ok hs2.2) hhi1 <<<
       (sb3 pp.words (pcByte + 8) hInv.props.2.2.2.2.1 hInv.props.2.2.1).toUInt64)
      (aux_ok hs2.1) hhi1
  have hhi2 : hi2.size < USize.size := chain_set_lt
  have hs3 := hInv.h3 hhi1 hInv.props.2.1 haux1 haux2
  have haux3 := aux3_addM64 (hhi := hhi2) (hmem := hInv.props.2.1) hs3
  obtain ⟨hc1, hc2, hcr0, hstep0, hcr1, hstep1, hcr2, hstep2, hrel⟩ :=
    triple_bankSteps hchk rfl hpB hInv hOp (sd := 3) rfl
      hhi1 hInv.props.2.1 hhi2 hInv.props.2.1 haux1 haux2 haux3
  have hd2Ok : Frame.SlotOk hi d2 := by cok hs2.1
  have hd3Ok : Frame.SlotOk hi d3 := by cok hs3.1
  have ha3Ok : Frame.SlotOk hi (ss2 pp.words (pcByte +
    16) hInv.props.2.2.2.2.2 hInv.props.2.2.1) := by cok hs3.2.1
  let v3 :=
    Frame.get hi (ss2 pp.words (pcByte +
    16) hInv.props.2.2.2.2.2 hInv.props.2.2.1) ha3Ok hInv.props.1 + v2
  have hv2Eq :
      Frame.get hi1 (ss2 pp.words (pcByte +
        8) hInv.props.2.2.2.2.1 hInv.props.2.2.1) (aux_ok hs2.2) hhi1 <<<
      (sb3 pp.words (pcByte + 8) hInv.props.2.2.2.2.1 hInv.props.2.2.1).toUInt64 = v2 :=
    congrArg (· <<< _) (frame_get_set_same' (chain_u8_toUInt16_eq hch.1.1.1.symm))
  have hv3Eq :
      Frame.get hi2 (ss2 pp.words (pcByte +
        16) hInv.props.2.2.2.2.2 hInv.props.2.2.1) (aux_ok hs3.2.1) hhi2 +
      Frame.get hi2 (ss3 pp.words (pcByte +
        16) hInv.props.2.2.2.2.2 hInv.props.2.2.1) (aux_ok hs3.2.2) hhi2 = v3 :=
    chain_bin_congr (· + ·)
      (frame_get_set2_other_other (hd1 := aux_ok hInv.h1.1) (hd2 := aux_ok hs2.1) (hhi1 := hhi1)
        (chain_u8_toUInt16_ne hch.1.2) (chain_u8_toUInt16_ne hch.2) ha3Ok)
      ((frame_get_set_same' (chain_u8_toUInt16_eq hch.1.1.2.symm)).trans hv2Eq)
  have hfullEq : Frame.set hi2 d3
      (Frame.get hi2 (ss2 pp.words (pcByte +
        16) hInv.props.2.2.2.2.2 hInv.props.2.2.1) (aux_ok hs3.2.1) hhi2 +
       Frame.get hi2 (ss3 pp.words (pcByte +
         16) hInv.props.2.2.2.2.2 hInv.props.2.2.1) (aux_ok hs3.2.2) hhi2)
      (aux_ok hs3.1) hhi2 =
      cset3 hi hInv.props.1 d1 d2 d3 v1 v2 v3 hInv.h1.1 hd2Ok hd3Ok :=
    cset3_congr rfl hv2Eq hv3Eq
  have hstep2' := stepBank_congr_next rfl hfullEq rfl hstep2
  have hrel' := packedStepRel_congr_next rfl hfullEq rfl hrel
  have hdescW : superDescOfOp? (pp.words[(pcByte >>> 3).toNat * 8]'(by
      have hpc0 : (pcByte >>> 3).toNat < P.code.size := (packHaltsByte_bankSafe hm hpB).hpc
      have := checkMeta_words_size hm; omega)) =
      some ⟨33, .triple .addI32 .shlI64 .addM64, .triAddI32ShlAdd, 3⟩ := by
    rw [← pb0_eq_words_get hchk hpB (hf := hInv.props.2.2.2.1), hOp]; rfl
  dsimp only [execSup33, PackStepOutSpec]
  cases hdir : pp.dirtyOk with
  | false =>
    have hpc0 : (pcByte >>> 3).toNat < P.code.size := (packHaltsByte_bankSafe hm hpB).hpc
    obtain ⟨h2lt, h13, h23⟩ :=
      superDeadAt_op33_clean (checkPacked_superDead_clean hchk hdir hpc0 hdescW)
    have h1eq := sb1_eq_words_get hchk hpB (hf := hInv.props.2.2.2.1) hInv.props.2.2.1
    have h2eq := sb1_add8_eq_words_get hchk hpB (hf :=
      hInv.props.2.2.2.2.1) hInv.props.2.2.1 (by omega)
    have h3eq := sb1_add16_eq_words_get hchk hpB (hf := hInv.props.2.2.2.2.2) hInv.props.2.2.1 h2lt
    have hEqHi := cset3_eq_set_of_eq13_23 (hi := hi) (hhi := hInv.props.1) (v1 := v1) (v2 :=
      v2) (v3 := v3)
      (hd1 := hInv.h1.1) (hd2 := hd2Ok) (hd3 := hd3Ok)
      (u16_eq_of_u8_eq (h1eq.trans (h13.trans h3eq.symm)))
      (u16_eq_of_u8_eq (h2eq.trans (h23.trans h3eq.symm)))
    exact of_packedStepRel_pcByte hchk (by rw [pack_pcByte_add24_u, ← hpcB])
      (packedStepRel_congr_next rfl hEqHi rfl hrel')
  | true =>
    refine packStepSpec_of_liveSteps3 hchk hdir (hdirImpl hdir) hcr0 hstep0 hcr1 hstep1 hcr2 hstep2'
      (by rw [pack_pcByte_add24_u, ← hpcB]) (by rw [Frame.set_size, cset3_size]) hdescW
      fun idx hidx hge0 hlt0 hge3 hlt3 hsd sl hsl hlv h1 h2 hz1 => ?_
    rw [frame_get_set_eq, frame_get_cset3_eq]
    change (if sl = d3 then v3 else Frame.get hi sl _ _) =
      (if sl = d3 then v3 else if sl = d2 then v2 else if sl = d1 then v1 else Frame.get hi sl _ _)
    by_cases hs3eq : sl = d3
    · simp only [hs3eq, ↓reduceIte]
    · simp only [hs3eq, ↓reduceIte]
      obtain ⟨h2lt, hcases⟩ := superDeadAt_op33_dirty hsd
      have h1eq := sb1_eq_words_get hchk hpB (hf := hInv.props.2.2.2.1) hInv.props.2.2.1
      have h2eq := sb1_add8_eq_words_get hchk hpB (hf :=
        hInv.props.2.2.2.2.1) hInv.props.2.2.1 (by omega)
      have h3eq := sb1_add16_eq_words_get hchk hpB (hf :=
        hInv.props.2.2.2.2.2) hInv.props.2.2.1 h2lt
      have hpc3 : ((pcByte >>> 3) + 3).toNat = (pcByte >>> 3).toNat + 3 :=
        pc_add3_toNat_of_lt hm (packHaltsByte_bankSafe hm hpB).hpc
      have hoff : ((pcByte >>> 3) + 3).toNat - (P.fns[idx]'hidx).entry.toNat =
          (pcByte >>> 3).toNat - (P.fns[idx]'hidx).entry.toNat + 3 := by omega
      by_cases hs2eq : sl = d2
      · exfalso; subst hs2eq
        rcases hcases with ⟨_, h23⟩ | ⟨_, _, h23 | hdead2⟩
        · exact hs3eq (u16_eq_of_u8_eq (h2eq.trans (h23.trans h3eq.symm)))
        · exact hs3eq (u16_eq_of_u8_eq (h2eq.trans (h23.trans h3eq.symm)))
        · have hd2Nat : d2.toNat = (pp.words[((pcByte >>> 3).toNat + 1) * 8 + 1]'(by
            have := checkMeta_words_size hm; omega)).toNat := by
            change (sb1 pp.words (pcByte +
              8) hInv.props.2.2.2.2.1 hInv.props.2.2.1).toUInt16.toNat = _
            rw [slot_toNat_u8, h2eq]
          rw [hoff, hd2Nat, hdead2] at hlv; cases hlv
      · simp only [hs2eq, ↓reduceIte]
        by_cases hs1eq : sl = d1
        · exfalso; subst hs1eq
          rcases hcases with ⟨h13, _⟩ | ⟨_, h13 | hdead1, _⟩
          · exact hs3eq (u16_eq_of_u8_eq (h1eq.trans (h13.trans h3eq.symm)))
          · exact hs3eq (u16_eq_of_u8_eq (h1eq.trans (h13.trans h3eq.symm)))
          · have hd1Nat : d1.toNat = (pp.words[(pcByte >>> 3).toNat * 8 + 1]'(by
              have := checkMeta_words_size hm; omega)).toNat := by
              change (sb1 pp.words pcByte hInv.props.2.2.2.1 hInv.props.2.2.1).toUInt16.toNat = _
              rw [slot_toNat_u8, h1eq]
            rw [hoff, hd1Nat, hdead1] at hlv; cases hlv
        · simp only [hs1eq, ↓reduceIte]

public theorem execSup71_sound {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp = true)
    {w : ByteArray} (hw : w = pp.words) {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
    (hpB : PackHaltsByte P pcByte hi mem bank)
    (hdirImpl : pp.dirtyOk = true → bank.dirtyOk = true)
    (hInv : Chain3Inv w pcByte hi mem .shlI32 .ld1x .jeqI8 .triOpLd1xBr)
    (hOp : pb0 w hInv.props.2.2.2.1 = 71) :
    PackStepOutSpec P w pcByte hi mem bank
      (execSup71 w pcByte hi mem hInv fun pc' hi' mem' => .next pc' hi' mem' bank) := by
  subst hw
  have hm := (checkPacked_sound hchk).1
  have hpcB := packHaltsByte_pcByte hm hpB
  have hch := hInv.hch
  simp only [checkSuperChainTripleBytes, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hch
  have haux1 := aux_shlI32 (hhi := hInv.props.1) (hmem := hInv.props.2.1) hInv.h1
  have hs2 := hInv.h2 haux1
  let d1 := ss1 pp.words pcByte hInv.props.2.2.2.1 hInv.props.2.2.1
  let d2 := ss1 pp.words (pcByte + 8) hInv.props.2.2.2.2.1 hInv.props.2.2.1
  let v1 := (Frame.get hi (ss2 pp.words pcByte hInv.props.2.2.2.1 hInv.props.2.2.1)
      (aux_ok hInv.h1.2) hInv.props.1 <<<
        (sb3 pp.words pcByte hInv.props.2.2.2.1 hInv.props.2.2.1).toUInt64) &&&
      0xffffffff
  let hi1 := Frame.set hi d1 v1 (aux_ok hInv.h1.1) hInv.props.1
  have hhi1 : hi1.size < USize.size := chain_set_lt
  have haux2 := aux2_ld1x (hhi := hhi1) (hmem := hInv.props.2.1) hs2
  let v2raw := ld1 mem
      (Frame.get hi1 (ss2 pp.words (pcByte +
        8) hInv.props.2.2.2.2.1 hInv.props.2.2.1) (aux_ok hs2.2.1) hhi1 +
       Frame.get hi1 (ss3 pp.words (pcByte +
         8) hInv.props.2.2.2.2.1 hInv.props.2.2.1) (aux_ok hs2.2.2.1) hhi1 +
       (simm pp.words (pcByte + 8) hInv.props.2.2.2.2.1 hInv.props.2.2.1).toUInt64).toUSize
      (aux_lt (hs2.2.2.2 hhi1 hs2.2.1 hs2.2.2.1))
  let hi2 := Frame.set hi1 d2 v2raw (aux_ok hs2.1) hhi1
  have hhi2 : hi2.size < USize.size := chain_set_lt
  have hs3 := hInv.h3 hhi1 hInv.props.2.1 haux1 haux2
  have haux3 := aux3_jeqI8 (hhi := hhi2) (hmem := hInv.props.2.1) hs3
  obtain ⟨hc1, hc2, hcr0, hstep0, hcr1, hstep1, hcr2, hstep2, _⟩ :=
    triple_bankSteps hchk rfl hpB hInv hOp (sd := 3) rfl
      hhi1 hInv.props.2.1 hhi2 hInv.props.2.1 haux1 haux2 haux3
  have hal := triple_tgt_align hchk rfl hpB hInv hOp (sd :=
    3) rfl rfl hhi1 hInv.props.2.1 haux1 haux2
  have hdescW : superDescOfOp? (pp.words[(pcByte >>> 3).toNat * 8]'(by
      have hpc0 : (pcByte >>> 3).toNat < P.code.size := (packHaltsByte_bankSafe hm hpB).hpc
      have := checkMeta_words_size hm; omega)) =
      some ⟨71, .triple .shlI32 .ld1x .jeqI8, .triOpLd1xBr, 3⟩ := by
    rw [← pb0_eq_words_get hchk hpB (hf := hInv.props.2.2.2.1), hOp]; rfl
  cases hdir : pp.dirtyOk with
  | false =>
    have hpc0 : (pcByte >>> 3).toNat < P.code.size := (packHaltsByte_bankSafe hm hpB).hpc
    exact False.elim (superDeadAt_skip3_not33_clean rfl (by decide)
      (checkPacked_superDead_clean hchk hdir hpc0 hdescW))
  | true =>
    have hb2Ok : Frame.SlotOk hi (ss2 pp.words (pcByte +
      8) hInv.props.2.2.2.2.1 hInv.props.2.2.1) := by cok hs2.2.1
    let addr :=
      Frame.get hi (ss2 pp.words (pcByte +
      8) hInv.props.2.2.2.2.1 hInv.props.2.2.1) hb2Ok hInv.props.1 +
        v1 + (simm pp.words (pcByte + 8) hInv.props.2.2.2.2.1 hInv.props.2.2.1).toUInt64
    have ha2Eq :
        Frame.get hi1 (ss2 pp.words (pcByte +
          8) hInv.props.2.2.2.2.1 hInv.props.2.2.1) (aux_ok hs2.2.1) hhi1 +
        Frame.get hi1 (ss3 pp.words (pcByte +
          8) hInv.props.2.2.2.2.1 hInv.props.2.2.1) (aux_ok hs2.2.2.1) hhi1 +
        (simm pp.words (pcByte + 8) hInv.props.2.2.2.2.1 hInv.props.2.2.1).toUInt64 = addr :=
      congrArg (· + _) (chain_bin_congr (· + ·)
        (frame_get_set_other' (chain_u8_toUInt16_ne hch.1.2) hb2Ok)
        (frame_get_set_same' (chain_u8_toUInt16_eq hch.1.1.symm)))
    have haddr : addr.toUSize.toNat < mem.size :=
      chain_addr1_eq ha2Eq (hs2.2.2.2 hhi1 hs2.2.1 hs2.2.2.1)
    let v2 := ld1 mem addr.toUSize haddr
    have hv2Eq : v2raw = v2 := cld1_congr ha2Eq
    have hb3Eq : Frame.get hi2 (ss1 pp.words (pcByte + 16) hInv.props.2.2.2.2.2 hInv.props.2.2.1)
        (aux_ok hs3) hhi2 = v2 :=
      (frame_get_set_same' (chain_u8_toUInt16_eq hch.2.symm)).trans hv2Eq
    have hhi2Eq : hi2 = cset2 hi hInv.props.1 d1 d2 v1 v2 hInv.h1.1 (by cok hs2.1) :=
      cset2_congr rfl hv2Eq
    have hstep2' := stepBank_congr_next
      (if_beq_eq (b := (sb2 pp.words (pcByte + 16) hInv.props.2.2.2.2.2 hInv.props.2.2.1).toUInt64)
        (t := (simm pp.words (pcByte + 16) hInv.props.2.2.2.2.2 hInv.props.2.2.1 >>> 3).toUSize)
        (f := (pcByte >>> 3) + 3) hb3Eq) hhi2Eq rfl hstep2
    dsimp only [execSup71, PackStepOutSpec]
    cases hc : (v2 == (sb2 pp.words (pcByte +
      16) hInv.props.2.2.2.2.2 hInv.props.2.2.1).toUInt64) with
    | true =>
      simp only [↓reduceIte]
      have hstep2t := stepBank_congr_next
        (pc2 := (simm pp.words (pcByte + 16) hInv.props.2.2.2.2.2 hInv.props.2.2.1 >>> 3).toUSize)
        (by simp only [hc, ↓reduceIte]) rfl rfl hstep2'
      refine packStepSpec_of_liveSteps3 hchk hdir (hdirImpl hdir) hcr0 hstep0 hcr1 hstep1 hcr2
        hstep2t
        hal.symm cset2_size.symm hdescW
        fun idx hidx hge0 hlt0 hge3 hlt3 hsd sl hsl hlv h1 h2 hz1 => ?_
      rw [frame_get_cset2_eq]
      obtain ⟨h2lt, _, _, _, _, hdead1T, hdead2T⟩ := superDeadAt_op71_dirty hsd
      have hpimm := pimm_ofNat_eq_simm_add16 hchk hpB (hf := hInv.props.2.2.2.2.2)
        hInv.props.2.2.1 h2lt
        (pack_ofNat_mul8_le (by have := checkMeta_words_size hm; omega) (checkMeta_words_lt hm))
      by_cases hs2eq : sl = d2
      · exfalso; subst hs2eq
        have h2eq := sb1_add8_eq_words_get hchk hpB (hf :=
          hInv.props.2.2.2.2.1) hInv.props.2.2.1 (by omega)
        have hd2Nat : d2.toNat = (pp.words[((pcByte >>> 3).toNat + 1) * 8 + 1]'(by
          have := checkMeta_words_size hm; omega)).toNat := by
          change (sb1 pp.words (pcByte +
            8) hInv.props.2.2.2.2.1 hInv.props.2.2.1).toUInt16.toNat = _
          rw [slot_toNat_u8, h2eq]
        rw [UInt32.toNat_toUSize, ← hpimm, hd2Nat, hdead2T] at hlv; cases hlv
      · simp only [hs2eq, ↓reduceIte]
        by_cases hs1eq : sl = d1
        · exfalso; subst hs1eq
          have h1eq := sb1_eq_words_get hchk hpB (hf := hInv.props.2.2.2.1) hInv.props.2.2.1
          have hd1Nat : d1.toNat = (pp.words[(pcByte >>> 3).toNat * 8 + 1]'(by
            have := checkMeta_words_size hm; omega)).toNat := by
            change (sb1 pp.words pcByte hInv.props.2.2.2.1 hInv.props.2.2.1).toUInt16.toNat = _
            rw [slot_toNat_u8, h1eq]
          rw [UInt32.toNat_toUSize, ← hpimm, hd1Nat, hdead1T] at hlv; cases hlv
        · simp only [hs1eq, ↓reduceIte]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hstep2f := stepBank_congr_next (pc2 := (pcByte >>> 3) + 3)
        (by simp only [hc, Bool.false_eq_true, ↓reduceIte]) rfl rfl hstep2'
      refine packStepSpec_of_liveSteps3 hchk hdir (hdirImpl hdir) hcr0 hstep0 hcr1 hstep1 hcr2
        hstep2f
        (by rw [pack_pcByte_add24_u, ← hpcB]) cset2_size.symm hdescW
        fun idx hidx hge0 hlt0 hge3 hlt3 hsd sl hsl hlv h1 h2 hz1 => ?_
      rw [frame_get_cset2_eq]
      obtain ⟨h2lt, _, hdead1F, hdead2F, _, _, _⟩ := superDeadAt_op71_dirty hsd
      have hpc3 : ((pcByte >>> 3) + 3).toNat = (pcByte >>> 3).toNat + 3 :=
        pc_add3_toNat_of_lt hm (packHaltsByte_bankSafe hm hpB).hpc
      have hoff : ((pcByte >>> 3) + 3).toNat - (P.fns[idx]'hidx).entry.toNat =
          (pcByte >>> 3).toNat - (P.fns[idx]'hidx).entry.toNat + 3 := by omega
      by_cases hs2eq : sl = d2
      · exfalso; subst hs2eq
        have h2eq := sb1_add8_eq_words_get hchk hpB (hf :=
          hInv.props.2.2.2.2.1) hInv.props.2.2.1 (by omega)
        have hd2Nat : d2.toNat = (pp.words[((pcByte >>> 3).toNat + 1) * 8 + 1]'(by
          have := checkMeta_words_size hm; omega)).toNat := by
          change (sb1 pp.words (pcByte +
            8) hInv.props.2.2.2.2.1 hInv.props.2.2.1).toUInt16.toNat = _
          rw [slot_toNat_u8, h2eq]
        rw [hoff, hd2Nat, hdead2F] at hlv; cases hlv
      · simp only [hs2eq, ↓reduceIte]
        by_cases hs1eq : sl = d1
        · exfalso; subst hs1eq
          have h1eq := sb1_eq_words_get hchk hpB (hf := hInv.props.2.2.2.1) hInv.props.2.2.1
          have hd1Nat : d1.toNat = (pp.words[(pcByte >>> 3).toNat * 8 + 1]'(by
            have := checkMeta_words_size hm; omega)).toNat := by
            change (sb1 pp.words pcByte hInv.props.2.2.2.1 hInv.props.2.2.1).toUInt16.toNat = _
            rw [slot_toNat_u8, h1eq]
          rw [hoff, hd1Nat, hdead1F] at hlv; cases hlv
        · simp only [hs1eq, ↓reduceIte]


public theorem execSup24_sound {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp = true)
    {w : ByteArray} (hw : w = pp.words) {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
    (hpB : PackHaltsByte P pcByte hi mem bank)
    (hInv : Chain2Inv w pcByte hi mem .movI32 .st4 .pairD1EqS1NeS2)
    (hOp : pb0 w hInv.props.2.2.2.1 = 24) :
    PackStepOutSpec P w pcByte hi mem bank
      (execSup24 w pcByte hi mem hInv fun pc' hi' mem' => .next pc' hi' mem' bank) := by
  have hm := (checkPacked_sound hchk).1
  have hpcB := packHaltsByte_pcByte hm hpB
  have hch := hInv.hch
  simp only [checkSuperChainPairBytes, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hch
  have haux1 := aux_movI32 (hhi := hInv.props.1) (hmem := hInv.props.2.1) hInv.h1
  have hs2 := hInv.h2 haux1
  let v1 := (simm w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1).toUInt64
  let hi1 :=
    Frame.set hi (ss1 w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1) v1 (aux_ok hInv.h1) hInv.props.1
  have hhi1 : hi1.size < USize.size := chain_set_lt
  have haux2 := aux2_st4 (hhi := hhi1) (hmem := hInv.props.2.1) hs2
  obtain ⟨_, _, _, _, _, hrel⟩ :=
    pair_bankSteps hchk hw hpB hInv hOp (sd := 0) rfl hhi1 hInv.props.2.1 haux1 haux2
  have ha2Ok : Frame.SlotOk hi (ss2 w (pcByte + 8) hInv.props.2.2.2.2 hInv.props.2.2.1) := by
    cok hs2.2.1
  have hvEq : Frame.get hi1 (ss1 w (pcByte +
    8) hInv.props.2.2.2.2 hInv.props.2.2.1) (aux_ok hs2.1) hhi1 = v1 :=
    frame_get_set_same' (chain_u8_toUInt16_eq hch.1.symm)
  have haEq : Frame.get hi1 (ss2 w (pcByte +
    8) hInv.props.2.2.2.2 hInv.props.2.2.1) (aux_ok hs2.2.1) hhi1 =
      Frame.get hi (ss2 w (pcByte + 8) hInv.props.2.2.2.2 hInv.props.2.2.1) ha2Ok hInv.props.1 :=
    frame_get_set_other' (chain_u8_toUInt16_ne hch.2) ha2Ok
  dsimp only [execSup24, PackStepOutSpec]
  exact of_packedStepRel_pcByte hchk (by rw [pack_pcByte_add16_u, ← hpcB])
    (packedStepRel_congr_next rfl rfl (cst4_congr haEq hvEq) hrel)

public theorem execSup62_sound {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp = true)
    {w : ByteArray} (hw : w = pp.words) {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
    (hpB : PackHaltsByte P pcByte hi mem bank)
    (hInv : Chain2Inv w pcByte hi mem .ld4x .addI64 .pairD1NeS2)
    (hOp : pb0 w hInv.props.2.2.2.1 = 62) :
    PackStepOutSpec P w pcByte hi mem bank
      (execSup62 w pcByte hi mem hInv fun pc' hi' mem' => .next pc' hi' mem' bank) := by
  have hm := (checkPacked_sound hchk).1
  have hpcB := packHaltsByte_pcByte hm hpB
  have hch := hInv.hch
  simp only [checkSuperChainPairBytes, bne_iff_ne] at hch
  have haux1 := aux_ld4x (hhi := hInv.props.1) (hmem := hInv.props.2.1) hInv.h1
  have hs2 := hInv.h2 haux1
  let v1 := ld4 mem
      (Frame.get hi (ss2 w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1) (aux_ok hInv.h1.2.1)
        hInv.props.1 +
        (Frame.get hi (ss3 w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1) (aux_ok hInv.h1.2.2.1)
          hInv.props.1 <<< 2) +
        (simm w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1).toUInt64).toUSize
      (aux_lt (hInv.h1.2.2.2 hInv.props.1 hInv.h1.2.1 hInv.h1.2.2.1)) hInv.props.2.1
  let hi1 := Frame.set hi (ss1 w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1) v1
      (aux_ok hInv.h1.1) hInv.props.1
  have hhi1 : hi1.size < USize.size := chain_set_lt
  have haux2 := aux2_addI64 (hhi := hhi1) (hmem := hInv.props.2.1) hs2
  obtain ⟨_, _, _, _, _, hrel⟩ :=
    pair_bankSteps hchk hw hpB hInv hOp (sd := 0) rfl hhi1 hInv.props.2.1 haux1 haux2
  have ha2Ok : Frame.SlotOk hi (ss2 w (pcByte + 8) hInv.props.2.2.2.2 hInv.props.2.2.1) := by
    cok hs2.2
  have hv2Eq : Frame.get hi1 (ss2 w (pcByte +
    8) hInv.props.2.2.2.2 hInv.props.2.2.1) (aux_ok hs2.2) hhi1 +
      (simm w (pcByte + 8) hInv.props.2.2.2.2 hInv.props.2.2.1).toUInt64 =
      Frame.get hi (ss2 w (pcByte + 8) hInv.props.2.2.2.2 hInv.props.2.2.1) ha2Ok hInv.props.1 +
        (simm w (pcByte + 8) hInv.props.2.2.2.2 hInv.props.2.2.1).toUInt64 :=
    congrArg (· + _) (frame_get_set_other' (chain_u8_toUInt16_ne hch) ha2Ok)
  dsimp only [execSup62, PackStepOutSpec]
  exact of_packedStepRel_pcByte hchk (by rw [pack_pcByte_add16_u, ← hpcB])
    (packedStepRel_congr_next rfl (cset2_congr rfl hv2Eq) rfl hrel)

public theorem execSup63_sound {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp = true)
    {w : ByteArray} (hw : w = pp.words) {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
    (hpB : PackHaltsByte P pcByte hi mem bank)
    (hInv : Chain2Inv w pcByte hi mem .ld4x .st4 .pairD1EqS1NeS2)
    (hOp : pb0 w hInv.props.2.2.2.1 = 63) :
    PackStepOutSpec P w pcByte hi mem bank
      (execSup63 w pcByte hi mem hInv fun pc' hi' mem' => .next pc' hi' mem' bank) := by
  have hm := (checkPacked_sound hchk).1
  have hpcB := packHaltsByte_pcByte hm hpB
  have hch := hInv.hch
  simp only [checkSuperChainPairBytes, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hch
  have haux1 := aux_ld4x (hhi := hInv.props.1) (hmem := hInv.props.2.1) hInv.h1
  have hs2 := hInv.h2 haux1
  let v1 := ld4 mem
      (Frame.get hi (ss2 w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1) (aux_ok hInv.h1.2.1)
        hInv.props.1 +
        (Frame.get hi (ss3 w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1) (aux_ok hInv.h1.2.2.1)
          hInv.props.1 <<< 2) +
        (simm w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1).toUInt64).toUSize
      (aux_lt (hInv.h1.2.2.2 hInv.props.1 hInv.h1.2.1 hInv.h1.2.2.1)) hInv.props.2.1
  let hi1 := Frame.set hi (ss1 w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1) v1
      (aux_ok hInv.h1.1) hInv.props.1
  have hhi1 : hi1.size < USize.size := chain_set_lt
  have haux2 := aux2_st4 (hhi := hhi1) (hmem := hInv.props.2.1) hs2
  obtain ⟨_, _, _, _, _, hrel⟩ :=
    pair_bankSteps hchk hw hpB hInv hOp (sd := 0) rfl hhi1 hInv.props.2.1 haux1 haux2
  have ha2Ok : Frame.SlotOk hi (ss2 w (pcByte + 8) hInv.props.2.2.2.2 hInv.props.2.2.1) := by
    cok hs2.2.1
  have hvEq : Frame.get hi1 (ss1 w (pcByte +
    8) hInv.props.2.2.2.2 hInv.props.2.2.1) (aux_ok hs2.1) hhi1 = v1 :=
    frame_get_set_same' (chain_u8_toUInt16_eq hch.1.symm)
  have haEq : Frame.get hi1 (ss2 w (pcByte +
    8) hInv.props.2.2.2.2 hInv.props.2.2.1) (aux_ok hs2.2.1) hhi1 =
      Frame.get hi (ss2 w (pcByte + 8) hInv.props.2.2.2.2 hInv.props.2.2.1) ha2Ok hInv.props.1 :=
    frame_get_set_other' (chain_u8_toUInt16_ne hch.2) ha2Ok
  dsimp only [execSup63, PackStepOutSpec]
  exact of_packedStepRel_pcByte hchk (by rw [pack_pcByte_add16_u, ← hpcB])
    (packedStepRel_congr_next rfl rfl (cst4_congr haEq hvEq) hrel)

public theorem execSup64_sound {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp = true)
    {w : ByteArray} (hw : w = pp.words) {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
    (hpB : PackHaltsByte P pcByte hi mem bank)
    (hInv : Chain2Inv w pcByte hi mem .addM64 .ld4x .pairD1EqS3NeS2)
    (hOp : pb0 w hInv.props.2.2.2.1 = 64) :
    PackStepOutSpec P w pcByte hi mem bank
      (execSup64 w pcByte hi mem hInv fun pc' hi' mem' => .next pc' hi' mem' bank) := by
  have hm := (checkPacked_sound hchk).1
  have hpcB := packHaltsByte_pcByte hm hpB
  have hch := hInv.hch
  simp only [checkSuperChainPairBytes, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hch
  have haux1 := aux_addM64 (hhi := hInv.props.1) (hmem := hInv.props.2.1) hInv.h1
  have hs2 := hInv.h2 haux1
  let v1 :=
    Frame.get hi (ss2 w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1) (aux_ok hInv.h1.2.1)
    hInv.props.1 +
      Frame.get hi (ss3 w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1) (aux_ok hInv.h1.2.2)
        hInv.props.1
  let hi1 := Frame.set hi (ss1 w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1) v1
      (aux_ok hInv.h1.1) hInv.props.1
  have hhi1 : hi1.size < USize.size := chain_set_lt
  have haux2 := aux2_ld4x (hhi := hhi1) (hmem := hInv.props.2.1) hs2
  obtain ⟨_, _, _, _, _, hrel⟩ :=
    pair_bankSteps hchk hw hpB hInv hOp (sd := 0) rfl hhi1 hInv.props.2.1 haux1 haux2
  have hb2Ok : Frame.SlotOk hi (ss2 w (pcByte + 8) hInv.props.2.2.2.2 hInv.props.2.2.1) := by
    cok hs2.2.1
  have haddrEq :
      Frame.get hi1 (ss2 w (pcByte + 8) hInv.props.2.2.2.2 hInv.props.2.2.1) (aux_ok hs2.2.1) hhi1 +
        (Frame.get hi1 (ss3 w (pcByte +
          8) hInv.props.2.2.2.2 hInv.props.2.2.1) (aux_ok hs2.2.2.1) hhi1 <<< 2) +
        (simm w (pcByte + 8) hInv.props.2.2.2.2 hInv.props.2.2.1).toUInt64 =
      Frame.get hi (ss2 w (pcByte + 8) hInv.props.2.2.2.2 hInv.props.2.2.1) hb2Ok hInv.props.1 +
        (v1 <<< 2) + (simm w (pcByte + 8) hInv.props.2.2.2.2 hInv.props.2.2.1).toUInt64 :=
    congrArg (· + _)
      (chain_bin_congr (fun b i => b + (i <<< 2))
        (frame_get_set_other' (chain_u8_toUInt16_ne hch.2) hb2Ok)
        (frame_get_set_same' (chain_u8_toUInt16_eq hch.1.symm)))
  dsimp only [execSup64, PackStepOutSpec]
  exact of_packedStepRel_pcByte hchk (by rw [pack_pcByte_add16_u, ← hpcB])
    (packedStepRel_congr_next rfl (cset2_congr rfl (cld4_congr haddrEq)) rfl hrel)

public theorem execSup23_sound {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp = true)
    {w : ByteArray} (hw : w = pp.words) {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
    (hpB : PackHaltsByte P pcByte hi mem bank)
    (hdirImpl : pp.dirtyOk = true → bank.dirtyOk = true)
    (hInv : Chain2Inv w pcByte hi mem .cmpIult32 .jnz .pairD1EqS1)
    (hOp : pb0 w hInv.props.2.2.2.1 = 23) :
    PackStepOutSpec P w pcByte hi mem bank
      (execSup23 w pcByte hi mem hInv fun pc' hi' mem' => .next pc' hi' mem' bank) := by
  subst hw
  have hm := (checkPacked_sound hchk).1
  have hpcB := packHaltsByte_pcByte hm hpB
  have hch := hInv.hch
  simp only [checkSuperChainPairBytes, beq_iff_eq] at hch
  have haux1 := aux_cmpIult32 (hhi := hInv.props.1) (hmem := hInv.props.2.1) hInv.h1
  have hs2 := hInv.h2 haux1
  let cond := Frame.get hi (ss2 pp.words pcByte hInv.props.2.2.2.1 hInv.props.2.2.1)
      (aux_ok hInv.h1.2) hInv.props.1 <
        (simm pp.words pcByte hInv.props.2.2.2.1 hInv.props.2.2.1).toUInt64
  let hi1 := Frame.set hi (ss1 pp.words pcByte hInv.props.2.2.2.1 hInv.props.2.2.1)
      (if cond then 1 else 0) (aux_ok hInv.h1.1) hInv.props.1
  have hhi1 : hi1.size < USize.size := chain_set_lt
  have haux2 := aux2_jnz (hhi := hhi1) (hmem := hInv.props.2.1) hs2
  obtain ⟨hc1, hcr0, hstep0, hcr1, hstep1, _⟩ :=
    pair_bankSteps hchk rfl hpB hInv hOp (sd := 1) rfl hhi1 hInv.props.2.1 haux1 haux2
  have hal := pair_tgt_align hchk rfl hpB hInv hOp (sd := 1) rfl rfl haux1
  have hdescW : superDescOfOp? (pp.words[(pcByte >>> 3).toNat * 8]'(by
      have hpc0 : (pcByte >>> 3).toNat < P.code.size := (packHaltsByte_bankSafe hm hpB).hpc
      have := checkMeta_words_size hm; omega)) =
      some ⟨23, .pair .cmpIult32 .jnz, .pairD1EqS1, 1⟩ := by
    rw [← pb0_eq_words_get hchk hpB (hf := hInv.props.2.2.2.1), hOp]; rfl
  cases hdir : pp.dirtyOk with
  | false =>
    have hpc0 : (pcByte >>> 3).toNat < P.code.size := (packHaltsByte_bankSafe hm hpB).hpc
    exact False.elim (superDeadAt_skip1_not2_clean rfl (by decide)
      (checkPacked_superDead_clean hchk hdir hpc0 hdescW))
  | true =>
    have hcVal : Frame.get hi1 (ss1 pp.words (pcByte + 8) hInv.props.2.2.2.2 hInv.props.2.2.1)
        (aux_ok hs2) hhi1 = (if cond then 1 else 0) :=
      frame_get_set_same' (chain_u8_toUInt16_eq hch.symm)
    dsimp only [execSup23, PackStepOutSpec]
    by_cases hc : cond
    · simp only [cond] at hc
      simp only [hc, ↓reduceIte]
      have hpcEq : (if (Frame.get hi1 (ss1 pp.words (pcByte +
        8) hInv.props.2.2.2.2 hInv.props.2.2.1)
          (aux_ok hs2) hhi1 != 0) then (simm pp.words (pcByte +
            8) hInv.props.2.2.2.2 hInv.props.2.2.1 >>> 3).toUSize
          else (pcByte >>> 3) + 2) =
          (simm pp.words (pcByte + 8) hInv.props.2.2.2.2 hInv.props.2.2.1 >>> 3).toUSize := by
        rw [hcVal]; simp [cond, hc]
      have hstep1' := stepBank_congr_next hpcEq rfl rfl hstep1
      refine packStepSpec_of_liveSteps2 hchk hdir (hdirImpl hdir) hcr0 hstep0 hcr1 hstep1'
        hal.symm (Frame.set_size _ _ _ _ _).symm hdescW
        fun idx hidx hge0 hlt0 hge2 hlt2 hsd sl hsl hlv h1 h2 hz1 => ?_
      by_cases hsd1 : sl = ss1 pp.words pcByte hInv.props.2.2.2.1 hInv.props.2.2.1
      · exfalso; subst hsd1
        obtain ⟨h1lt, _, _, _, hdeadTgt⟩ := superDeadAt_skip1_br_dirty rfl rfl (by decide) rfl hsd
        have h1eq := sb1_eq_words_get hchk hpB (hf := hInv.props.2.2.2.1) hInv.props.2.2.1
        have hpimm := pimm_ofNat_eq_simm_add8 hchk hpB (hf := hInv.props.2.2.2.2)
          hInv.props.2.2.1 h1lt
          (pack_ofNat_mul8_le (by have := checkMeta_words_size hm; omega) (checkMeta_words_lt hm))
        have hd1Nat : (ss1 pp.words pcByte hInv.props.2.2.2.1 hInv.props.2.2.1).toNat =
            (pp.words[(pcByte >>> 3).toNat * 8 + 1]'(by
              have := checkMeta_words_size hm; omega)).toNat := by
          change (sb1 pp.words pcByte hInv.props.2.2.2.1 hInv.props.2.2.1).toUInt16.toNat = _
          rw [slot_toNat_u8, h1eq]
        rw [UInt32.toNat_toUSize, ← hpimm, hd1Nat, hdeadTgt] at hlv; cases hlv
      · exact (frame_get_set_other' (Ne.symm hsd1) h2).symm
    · simp only [cond] at hc
      simp only [hc, ↓reduceIte]
      have hpcEq : (if (Frame.get hi1 (ss1 pp.words (pcByte +
        8) hInv.props.2.2.2.2 hInv.props.2.2.1)
          (aux_ok hs2) hhi1 != 0) then (simm pp.words (pcByte +
            8) hInv.props.2.2.2.2 hInv.props.2.2.1 >>> 3).toUSize
          else (pcByte >>> 3) + 2) = (pcByte >>> 3) + 2 := by
        rw [hcVal]; simp [cond, hc]
      have hstep1' := stepBank_congr_next hpcEq rfl rfl hstep1
      refine packStepSpec_of_liveSteps2 hchk hdir (hdirImpl hdir) hcr0 hstep0 hcr1 hstep1'
        (by rw [pack_pcByte_add16_u, ← hpcB]) (Frame.set_size _ _ _ _ _).symm hdescW
        fun idx hidx hge0 hlt0 hge2 hlt2 hsd sl hsl hlv h1 h2 hz1 => ?_
      by_cases hsd1 : sl = ss1 pp.words pcByte hInv.props.2.2.2.1 hInv.props.2.2.1
      · exfalso; subst hsd1
        obtain ⟨h1lt, _, hdeadFt, _, _⟩ := superDeadAt_skip1_br_dirty rfl rfl (by decide) rfl hsd
        have h1eq := sb1_eq_words_get hchk hpB (hf := hInv.props.2.2.2.1) hInv.props.2.2.1
        have hpc2 : ((pcByte >>> 3) + 2).toNat = (pcByte >>> 3).toNat + 2 :=
          pc_add2_toNat_of_lt hm (packHaltsByte_bankSafe hm hpB).hpc
        have hoff : ((pcByte >>> 3) + 2).toNat - (P.fns[idx]'hidx).entry.toNat =
            (pcByte >>> 3).toNat - (P.fns[idx]'hidx).entry.toNat + 2 := by omega
        have hd1Nat : (ss1 pp.words pcByte hInv.props.2.2.2.1 hInv.props.2.2.1).toNat =
            (pp.words[(pcByte >>> 3).toNat * 8 + 1]'(by
              have := checkMeta_words_size hm; omega)).toNat := by
          change (sb1 pp.words pcByte hInv.props.2.2.2.1 hInv.props.2.2.1).toUInt16.toNat = _
          rw [slot_toNat_u8, h1eq]
        rw [hoff, hd1Nat, hdeadFt] at hlv; cases hlv
      · exact (frame_get_set_other' (Ne.symm hsd1) h2).symm

public theorem execSup56_sound {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp = true)
    {w : ByteArray} (hw : w = pp.words) {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
    (hpB : PackHaltsByte P pcByte hi mem bank)
    (hdirImpl : pp.dirtyOk = true → bank.dirtyOk = true)
    (hInv : Chain2Inv w pcByte hi mem .cmpIuge32 .jnz .pairD1EqS1)
    (hOp : pb0 w hInv.props.2.2.2.1 = 56) :
    PackStepOutSpec P w pcByte hi mem bank
      (execSup56 w pcByte hi mem hInv fun pc' hi' mem' => .next pc' hi' mem' bank) := by
  subst hw
  have hm := (checkPacked_sound hchk).1
  have hpcB := packHaltsByte_pcByte hm hpB
  have hch := hInv.hch
  simp only [checkSuperChainPairBytes, beq_iff_eq] at hch
  have haux1 := aux_cmpIuge32 (hhi := hInv.props.1) (hmem := hInv.props.2.1) hInv.h1
  have hs2 := hInv.h2 haux1
  let cond := (simm pp.words pcByte hInv.props.2.2.2.1 hInv.props.2.2.1).toUInt64 ≤
      Frame.get hi (ss2 pp.words pcByte hInv.props.2.2.2.1 hInv.props.2.2.1) (aux_ok hInv.h1.2)
        hInv.props.1
  let hi1 := Frame.set hi (ss1 pp.words pcByte hInv.props.2.2.2.1 hInv.props.2.2.1)
      (if cond then 1 else 0) (aux_ok hInv.h1.1) hInv.props.1
  have hhi1 : hi1.size < USize.size := chain_set_lt
  have haux2 := aux2_jnz (hhi := hhi1) (hmem := hInv.props.2.1) hs2
  obtain ⟨hc1, hcr0, hstep0, hcr1, hstep1, _⟩ :=
    pair_bankSteps hchk rfl hpB hInv hOp (sd := 1) rfl hhi1 hInv.props.2.1 haux1 haux2
  have hal := pair_tgt_align hchk rfl hpB hInv hOp (sd := 1) rfl rfl haux1
  have hdescW : superDescOfOp? (pp.words[(pcByte >>> 3).toNat * 8]'(by
      have hpc0 : (pcByte >>> 3).toNat < P.code.size := (packHaltsByte_bankSafe hm hpB).hpc
      have := checkMeta_words_size hm; omega)) =
      some ⟨56, .pair .cmpIuge32 .jnz, .pairD1EqS1, 1⟩ := by
    rw [← pb0_eq_words_get hchk hpB (hf := hInv.props.2.2.2.1), hOp]; rfl
  cases hdir : pp.dirtyOk with
  | false =>
    have hpc0 : (pcByte >>> 3).toNat < P.code.size := (packHaltsByte_bankSafe hm hpB).hpc
    exact False.elim (superDeadAt_skip1_not2_clean rfl (by decide)
      (checkPacked_superDead_clean hchk hdir hpc0 hdescW))
  | true =>
    have hcVal : Frame.get hi1 (ss1 pp.words (pcByte + 8) hInv.props.2.2.2.2 hInv.props.2.2.1)
        (aux_ok hs2) hhi1 = (if cond then 1 else 0) :=
      frame_get_set_same' (chain_u8_toUInt16_eq hch.symm)
    dsimp only [execSup56, PackStepOutSpec]
    by_cases hc : cond
    · simp only [cond] at hc
      simp only [hc, ↓reduceIte]
      have hpcEq : (if (Frame.get hi1 (ss1 pp.words (pcByte +
        8) hInv.props.2.2.2.2 hInv.props.2.2.1)
          (aux_ok hs2) hhi1 != 0) then (simm pp.words (pcByte +
            8) hInv.props.2.2.2.2 hInv.props.2.2.1 >>> 3).toUSize
          else (pcByte >>> 3) + 2) =
          (simm pp.words (pcByte + 8) hInv.props.2.2.2.2 hInv.props.2.2.1 >>> 3).toUSize := by
        rw [hcVal]; simp [cond, hc]
      have hstep1' := stepBank_congr_next hpcEq rfl rfl hstep1
      refine packStepSpec_of_liveSteps2 hchk hdir (hdirImpl hdir) hcr0 hstep0 hcr1 hstep1'
        hal.symm (Frame.set_size _ _ _ _ _).symm hdescW
        fun idx hidx hge0 hlt0 hge2 hlt2 hsd sl hsl hlv h1 h2 hz1 => ?_
      by_cases hsd1 : sl = ss1 pp.words pcByte hInv.props.2.2.2.1 hInv.props.2.2.1
      · exfalso; subst hsd1
        obtain ⟨h1lt, _, _, _, hdeadTgt⟩ := superDeadAt_skip1_br_dirty rfl rfl (by decide) rfl hsd
        have h1eq := sb1_eq_words_get hchk hpB (hf := hInv.props.2.2.2.1) hInv.props.2.2.1
        have hpimm := pimm_ofNat_eq_simm_add8 hchk hpB (hf := hInv.props.2.2.2.2)
          hInv.props.2.2.1 h1lt
          (pack_ofNat_mul8_le (by have := checkMeta_words_size hm; omega) (checkMeta_words_lt hm))
        have hd1Nat : (ss1 pp.words pcByte hInv.props.2.2.2.1 hInv.props.2.2.1).toNat =
            (pp.words[(pcByte >>> 3).toNat * 8 + 1]'(by
              have := checkMeta_words_size hm; omega)).toNat := by
          change (sb1 pp.words pcByte hInv.props.2.2.2.1 hInv.props.2.2.1).toUInt16.toNat = _
          rw [slot_toNat_u8, h1eq]
        rw [UInt32.toNat_toUSize, ← hpimm, hd1Nat, hdeadTgt] at hlv; cases hlv
      · exact (frame_get_set_other' (Ne.symm hsd1) h2).symm
    · simp only [cond] at hc
      simp only [hc, ↓reduceIte]
      have hpcEq : (if (Frame.get hi1 (ss1 pp.words (pcByte +
        8) hInv.props.2.2.2.2 hInv.props.2.2.1)
          (aux_ok hs2) hhi1 != 0) then (simm pp.words (pcByte +
            8) hInv.props.2.2.2.2 hInv.props.2.2.1 >>> 3).toUSize
          else (pcByte >>> 3) + 2) = (pcByte >>> 3) + 2 := by
        rw [hcVal]; simp [cond, hc]
      have hstep1' := stepBank_congr_next hpcEq rfl rfl hstep1
      refine packStepSpec_of_liveSteps2 hchk hdir (hdirImpl hdir) hcr0 hstep0 hcr1 hstep1'
        (by rw [pack_pcByte_add16_u, ← hpcB]) (Frame.set_size _ _ _ _ _).symm hdescW
        fun idx hidx hge0 hlt0 hge2 hlt2 hsd sl hsl hlv h1 h2 hz1 => ?_
      by_cases hsd1 : sl = ss1 pp.words pcByte hInv.props.2.2.2.1 hInv.props.2.2.1
      · exfalso; subst hsd1
        obtain ⟨h1lt, _, hdeadFt, _, _⟩ := superDeadAt_skip1_br_dirty rfl rfl (by decide) rfl hsd
        have h1eq := sb1_eq_words_get hchk hpB (hf := hInv.props.2.2.2.1) hInv.props.2.2.1
        have hpc2 : ((pcByte >>> 3) + 2).toNat = (pcByte >>> 3).toNat + 2 :=
          pc_add2_toNat_of_lt hm (packHaltsByte_bankSafe hm hpB).hpc
        have hoff : ((pcByte >>> 3) + 2).toNat - (P.fns[idx]'hidx).entry.toNat =
            (pcByte >>> 3).toNat - (P.fns[idx]'hidx).entry.toNat + 2 := by omega
        have hd1Nat : (ss1 pp.words pcByte hInv.props.2.2.2.1 hInv.props.2.2.1).toNat =
            (pp.words[(pcByte >>> 3).toNat * 8 + 1]'(by
              have := checkMeta_words_size hm; omega)).toNat := by
          change (sb1 pp.words pcByte hInv.props.2.2.2.1 hInv.props.2.2.1).toUInt16.toNat = _
          rw [slot_toNat_u8, h1eq]
        rw [hoff, hd1Nat, hdeadFt] at hlv; cases hlv
      · exact (frame_get_set_other' (Ne.symm hsd1) h2).symm


end LeanQbe.T.FastInterp
