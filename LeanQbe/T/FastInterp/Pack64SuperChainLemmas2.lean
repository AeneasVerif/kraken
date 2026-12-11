/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.Pack64SuperChainLemmas

/-!
# Soundness Proofs for Secondary Superinstructions (`Pack64SuperChainLemmas2`)

Companion module to `Pack64SuperChainLemmas` instantiating `execSupN_sound` (`PackStepOutSpec`)
for the remaining `17` superinstructions (`14, 23, 24, 33, 38, 40, 49, 54, 56, 59, 60, 62, 63,
64, 69, 71, 76`) via the shared parameterized `chain2_*_sound` / `chain3_*_sound` combinators.
-/

set_option autoImplicit false

namespace LeanQbe.T.FastInterp

local macro "cok" h:term : tactic =>
  `(tactic| (have h_ := $h; dsimp only [VM.InstrSafe, decodeBaseWord, Frame.SlotOk] at h_ ⊢;
             (try rw [Frame.set_size] at h_); (try rw [Frame.set_size] at h_); exact h_))

private theorem subb_diff_congr {a a' b b' c c' : UInt64} (ha : a = a') (hb : b = b') (hc : c =
  c') :
    a - b - (decide (c != 0)).toUInt64 = a' - b' - (decide (c' != 0)).toUInt64 := by
      subst ha; subst hb; subst hc; rfl

private theorem subb_brw_congr {a a' b b' c c' : UInt64} (ha : a = a') (hb : b = b') (hc : c = c') :
    ((decide (a < b)).toUInt64 ||| ((decide (a == b)).toUInt64 &&& (decide (c != 0)).toUInt64)) =
    ((decide (a' < b')).toUInt64 ||| ((decide (a' == b')).toUInt64 &&& (decide (c' !=
      0)).toUInt64)) := by
  subst ha; subst hb; subst hc; rfl

/-! ## 1. `skipDead = 0` Secondary Triples (`59, 54, 76, 69, 60`) -/

public theorem execSup59_sound {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp =
  true) {w : ByteArray} (hw : w = pp.words)
    {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
      (hpB : PackHaltsByte P pcByte hi mem bank)
    (hInv : Chain3Inv w pcByte hi mem .st8 .addI32 .jmp .none) (hOp : pb0 w hInv.props.2.2.2.1 =
      59)
    {pcFall : USize} (hpcFall : pcFall = pcByte + 24) :
    PackStepOutSpec P w pcByte hi mem bank
      (execSup59 w pcByte pcFall hi mem hInv
        fun pc' hi' mem' => .next pc' hi' mem' bank) := by
  have haux1 := aux_st8 (hhi := hInv.props.1) (hmem := hInv.props.2.1) hInv.h1
  have hs2 := hInv.h2 haux1; have hmem1 := st8_lt_of_safe hs2
  subst hpcFall; dsimp only [execSup59, PackStepOutSpec]
  exact chain3_jmp_sound hchk hw hpB hInv hOp rfl hInv.props.1 hmem1 chain_set_lt hmem1 haux1
    (aux_step2 (aux_addI32 (hhi := hInv.props.1) (hmem := hmem1) hs2))

public theorem execSup54_sound {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp =
  true) {w : ByteArray} (hw : w = pp.words)
    {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
      (hpB : PackHaltsByte P pcByte hi mem bank)
    (hInv : Chain3Inv w pcByte hi mem .addM64 .ld1 .jeqI8 .triAddLdBr)
      (hOp : pb0 w hInv.props.2.2.2.1 = 54)
    {pcFall : USize} (hpcFall : pcFall = pcByte + 24) :
    PackStepOutSpec P w pcByte hi mem bank
      (execSup54 w pcByte pcFall hi mem hInv
        fun pc' hi' mem' => .next pc' hi' mem' bank) := by
  have hch := hInv.hch; simp only [checkSuperChainTripleBytes, Bool.and_eq_true, beq_iff_eq] at hch
  have haux1 := aux_addM64 (hhi := hInv.props.1) (hmem := hInv.props.2.1) hInv.h1
  have hs2 := hInv.h2 haux1; have hhi1 := set_lt_of_safe hs2
  have haux2 := aux_step2 (aux_ld1 (hhi := hhi1) (hmem := hInv.props.2.1) hs2)
  have hs3 := hInv.h3 hhi1 hInv.props.2.1 haux1 haux2; have hhi2 := set_lt_of_safe hs3
  have ha2Eq := frame_get_set_same' (chain_u8_toUInt16_eq hch.1.symm) (hs := aux_ok hs2.2.1)
    (hhi' := hhi1)
  have hv2Eq := cld1_congr (mem := mem) (ha := aux_lt (hs2.2.2 hhi1 hs2.2.1))
    (hb := chain_addr1_eq ha2Eq (hs2.2.2 hhi1 hs2.2.1)) ha2Eq
  have hb3Eq := (frame_get_set_same' (chain_u8_toUInt16_eq hch.2.symm) (hs := aux_ok hs3) (hhi' :=
    hhi2)).trans hv2Eq
  subst hpcFall; dsimp only [execSup54, PackStepOutSpec]
  exact chain3_br_sound hchk hw hpB hInv hOp rfl rfl hhi1 hInv.props.2.1 hhi2 hInv.props.2.1 haux1
    haux2
    (aux_br_step3 (aux_jeqI8 (hhi := hhi2) (hmem := hInv.props.2.1) hs3)) _ (if_beq_eq hb3Eq)
    (cset2_congr (hd0' := hInv.h1.1) (hd1' := by cok hs2.1) rfl hv2Eq)

public theorem execSup76_sound {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp =
  true) {w : ByteArray} (hw : w = pp.words)
    {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
      (hpB : PackHaltsByte P pcByte hi mem bank)
    (hInv : Chain3Inv w pcByte hi mem .ld4x .ld1x .jneI8 .triOpLd1xBr)
      (hOp : pb0 w hInv.props.2.2.2.1 = 76)
    {pcFall : USize} (hpcFall : pcFall = pcByte + 24) :
    PackStepOutSpec P w pcByte hi mem bank
      (execSup76 w pcByte pcFall hi mem hInv
        fun pc' hi' mem' => .next pc' hi' mem' bank) := by
  have hch := hInv.hch
  simp only [checkSuperChainTripleBytes, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hch
  have haux1 := aux_ld4x (hhi := hInv.props.1) (hmem := hInv.props.2.1) hInv.h1
  have hs2 := hInv.h2 haux1; have hhi1 := set_lt_of_safe hs2
  have haux2 := aux_step2 (aux_ld1x (hhi := hhi1) (hmem := hInv.props.2.1) hs2)
  have hs3 := hInv.h3 hhi1 hInv.props.2.1 haux1 haux2; have hhi2 := set_lt_of_safe hs3
  have hb2Ok : Frame.SlotOk hi (ss2 w (pcByte + 8) hInv.props.2.2.2.2.1 hInv.props.2.2.1) := by
    cok hs2.2.1
  have ha2Eq := congrArg (· + (simm w (pcByte + 8) hInv.props.2.2.2.2.1 hInv.props.2.2.1).toUInt64)
    (chain_bin_congr (· + ·) (frame_get_set_other' (chain_u8_toUInt16_ne hch.1.2) hb2Ok (hs' :=
      aux_ok hs2.2.1) (hhi' := hhi1))
      (frame_get_set_same' (chain_u8_toUInt16_eq hch.1.1.symm) (hs := aux_ok hs2.2.2.1) (hhi' :=
        hhi1)))
  have hv2Eq := cld1_congr (mem := mem) (ha := aux_lt (hs2.2.2.2 hhi1 hs2.2.1 hs2.2.2.1))
    (hb := chain_addr1_eq ha2Eq (hs2.2.2.2 hhi1 hs2.2.1 hs2.2.2.1)) ha2Eq
  have hb3Eq := (frame_get_set_same' (chain_u8_toUInt16_eq hch.2.symm) (hs := aux_ok hs3) (hhi' :=
    hhi2)).trans hv2Eq
  subst hpcFall; dsimp only [execSup76, PackStepOutSpec]
  exact chain3_br_sound hchk hw hpB hInv hOp rfl rfl hhi1 hInv.props.2.1 hhi2 hInv.props.2.1 haux1
    haux2
    (aux_br_step3 (aux_jneI8 (hhi := hhi2) (hmem := hInv.props.2.1) hs3)) _ (if_bne_eq hb3Eq)
    (cset2_congr (hd0' := hInv.h1.1) (hd1' := by cok hs2.1) rfl hv2Eq)

public theorem execSup69_sound {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp =
  true) {w : ByteArray} (hw : w = pp.words)
    {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
      (hpB : PackHaltsByte P pcByte hi mem bank)
    (hInv : Chain3Inv w pcByte hi mem .ld4 .addI64 .andI32 .triLdAddAnd)
      (hOp : pb0 w hInv.props.2.2.2.1 = 69)
    {pcFall : USize} (hpcFall : pcFall = pcByte + 24) :
    PackStepOutSpec P w pcByte hi mem bank
      (execSup69 w pcByte pcFall hi mem hInv
        fun pc' hi' mem' => .next pc' hi' mem' bank) := by
  have hch := hInv.hch
  simp only [checkSuperChainTripleBytes, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hch
  have haux1 := aux_ld4 (hhi := hInv.props.1) (hmem := hInv.props.2.1) hInv.h1
  have hs2 := hInv.h2 haux1; have hhi1 := set_lt_of_safe hs2
  have haux2 := aux_step2 (aux_addI64 (hhi := hhi1) (hmem := hInv.props.2.1) hs2)
  have hs3 := hInv.h3 hhi1 hInv.props.2.1 haux1 haux2; have hhi2 := set_lt_of_safe hs3
  have ha2Ok : Frame.SlotOk hi (ss2 w (pcByte + 8) hInv.props.2.2.2.2.1 hInv.props.2.2.1) := by
    cok hs2.2
  have hv2Eq := congrArg (· + (simm w (pcByte + 8) hInv.props.2.2.2.2.1 hInv.props.2.2.1).toUInt64)
    (frame_get_set_other' (chain_u8_toUInt16_ne hch.1.1) ha2Ok (hs' := aux_ok hs2.2) (hhi' := hhi1))
  have hv3Eq := congrArg (· &&& (simm w (pcByte + 16) hInv.props.2.2.2.2.2
    hInv.props.2.2.1).toUInt64)
    (frame_get_set2_other_same (hd1 := aux_ok hInv.h1.1) (hd2 := aux_ok hs2.1) (hhi1 := hhi1)
      (hs2 := aux_ok hs3.2) (hhi2 := hhi2)
      (chain_u8_toUInt16_ne hch.2) (chain_u8_toUInt16_eq hch.1.2.symm))
  subst hpcFall; dsimp only [execSup69, PackStepOutSpec]
  exact chain3_ft_sound hchk hw hpB hInv hOp rfl hhi1 hInv.props.2.1 hhi2 hInv.props.2.1 haux1 haux2
    (aux_step3 (aux_andI32 (hhi := hhi2) (hmem := hInv.props.2.1) hs3))
      (cset3_congr rfl hv2Eq hv3Eq) rfl

public theorem execSup60_sound {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp =
  true) {w : ByteArray} (hw : w = pp.words)
    {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
      (hpB : PackHaltsByte P pcByte hi mem bank)
    (hInv : Chain3Inv w pcByte hi mem .addM64 .ld8 .subb .triAddLdSubb)
      (hOp : pb0 w hInv.props.2.2.2.1 = 60)
    {pcFall : USize} (hpcFall : pcFall = pcByte + 24) :
    PackStepOutSpec P w pcByte hi mem bank
      (execSup60 w pcByte pcFall hi mem hInv
        fun pc' hi' mem' => .next pc' hi' mem' bank) := by
  have hch := hInv.hch
  simp only [checkSuperChainTripleBytes, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hch
  have haux1 := aux_addM64 (hhi := hInv.props.1) (hmem := hInv.props.2.1) hInv.h1
  have hs2 := hInv.h2 haux1; have hhi1 := set_lt_of_safe hs2
  have haux2 := aux_step2 (aux_ld8 (hhi := hhi1) (hmem := hInv.props.2.1) hs2)
  have hs3 := hInv.h3 hhi1 hInv.props.2.1 haux1 haux2; have hhi2 := set_lt_of_safe hs3
  have haux3 := aux_step3 (aux_subb (hhi := hhi2) (hmem := hInv.props.2.1) hs3)
  have ha2Eq := frame_get_set_same' (chain_u8_toUInt16_eq hch.1.1.1.1.1.symm) (hs := aux_ok hs2.2.1)
    (hhi' := hhi1)
  have hvaRawEq := cld8_congr (mem := mem) (ha := aux_lt (hs2.2.2 hhi1 hs2.2.1))
    (hb := chain_addr_eq ha2Eq (hs2.2.2 hhi1 hs2.2.1)) (hmem := hInv.props.2.1) ha2Eq
  have hvaEq := (frame_get_set_same' (chain_u8_toUInt16_eq hch.1.1.1.1.2.symm) (hs := aux_ok
    hs3.2.2.1) (hhi' := hhi2)).trans hvaRawEq
  have hvbOk : Frame.SlotOk hi (ss4 w (pcByte + 16) hInv.props.2.2.2.2.2 hInv.props.2.2.1) := by
    cok hs3.2.2.2.1
  have hcinOk : Frame.SlotOk hi (ss5 w (pcByte + 16) hInv.props.2.2.2.2.2 hInv.props.2.2.1) := by
    cok hs3.2.2.2.2
  have hvbEq := frame_get_set2_other_other (hd1 := aux_ok hInv.h1.1) (hd2 := aux_ok hs2.1)
    (hhi1 := hhi1) (hs2 := aux_ok hs3.2.2.2.1) (hhi2 := hhi2)
    (chain_u8_toUInt16_ne hch.1.1.1.2) (chain_u8_toUInt16_ne hch.1.2) hvbOk
  have hcinEq := frame_get_set2_other_other (hd1 := aux_ok hInv.h1.1) (hd2 := aux_ok hs2.1)
    (hhi1 := hhi1) (hs2 := aux_ok hs3.2.2.2.2) (hhi2 := hhi2)
    (chain_u8_toUInt16_ne hch.1.1.2) (chain_u8_toUInt16_ne hch.2) hcinOk
  subst hpcFall; dsimp only [execSup60, PackStepOutSpec]; dsimp only [cset2] at haux3
  exact chain3_ft_sound hchk hw hpB hInv hOp rfl hhi1 hInv.props.2.1 hhi2 hInv.props.2.1 haux1 haux2
    haux3
    (cset4_congr rfl hvaRawEq (subb_diff_congr hvaEq hvbEq hcinEq) (subb_brw_congr hvaEq hvbEq
      hcinEq)) rfl

/-! ## 2. `skipDead > 0` Secondary Triples (`14, 38, 40, 33, 71`) -/

public theorem execSup14_sound {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp =
  true) {w : ByteArray} (hw : w = pp.words)
    {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
      (hpB : PackHaltsByte P pcByte hi mem bank)
    (hInv : Chain3Inv w pcByte hi mem .shlI64 .or .st8 .triShlOrSt8)
      (hOp : pb0 w hInv.props.2.2.2.1 = 14)
    {pcFall : USize} (hpcFall : pcFall = pcByte + 24) :
    PackStepOutSpec P w pcByte hi mem bank
      (execSup14 w pcByte pcFall hi mem hInv
        fun pc' hi' mem' => .next pc' hi' mem' bank) := by
  have hch := hInv.hch
  simp only [checkSuperChainTripleBytes, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hch
  have haux1 := aux_shlI64 (hhi := hInv.props.1) (hmem := hInv.props.2.1) hInv.h1
  have hs2 := hInv.h2 haux1; have hhi1 := set_lt_of_safe hs2
  have haux2 := aux_step2 (aux_or (hhi := hhi1) (hmem := hInv.props.2.1) hs2)
  have hs3 := hInv.h3 hhi1 hInv.props.2.1 haux1 haux2; have hhi2 := set_lt_of_safe hs3
  have ha2Ok : Frame.SlotOk hi (ss2 w (pcByte + 8) hInv.props.2.2.2.2.1 hInv.props.2.2.1) := by
    cok hs2.2.1
  have ha3Ok : Frame.SlotOk hi (ss2 w (pcByte + 16) hInv.props.2.2.2.2.2 hInv.props.2.2.1) := by
    cok hs3.2.1
  have hv2Eq := chain_bin_congr (· ||| ·)
    (frame_get_set_other' (chain_u8_toUInt16_ne hch.1.1.1.2) ha2Ok (hs' := aux_ok hs2.2.1) (hhi' :=
      hhi1))
    (frame_get_set_same' (chain_u8_toUInt16_eq hch.1.1.1.1.symm) (hs := aux_ok hs2.2.2) (hhi' :=
      hhi1))
  have hv3Eq := (frame_get_set_same' (chain_u8_toUInt16_eq hch.1.1.2.symm) (hs := aux_ok hs3.1)
    (hhi' := hhi2)).trans hv2Eq
  have ha3Eq := frame_get_set2_other_other (hd1 := aux_ok hInv.h1.1) (hd2 := aux_ok hs2.1)
    (hhi1 := hhi1) (hs2 := aux_ok hs3.2.1) (hhi2 := hhi2)
    (chain_u8_toUInt16_ne hch.1.2) (chain_u8_toUInt16_ne hch.2) ha3Ok
  subst hpcFall; dsimp only [execSup14, PackStepOutSpec]
  exact chain3_skip3_st_sound hchk hw hpB hInv hOp rfl (by decide) (by decide) hhi1 hhi2
    haux1 haux2
    (aux_step3 (aux_st8 (hhi := hhi2) (hmem := hInv.props.2.1) hs3))
    (cset2_congr (hd0' := hInv.h1.1) (hd1' := by cok hs2.1) rfl hv2Eq)
      (cst8_congr ha3Eq hv3Eq (h2 := chain_addr_eq ha3Eq (hs3.2.2 hhi2 hs3.2.1)))

public theorem execSup38_sound {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp =
  true) {w : ByteArray} (hw : w = pp.words)
    {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
      (hpB : PackHaltsByte P pcByte hi mem bank)
    (hInv : Chain3Inv w pcByte hi mem .addM64 .ld8 .st8 .triAddLdSt8)
      (hOp : pb0 w hInv.props.2.2.2.1 = 38)
    {pcFall : USize} (hpcFall : pcFall = pcByte + 24) :
    PackStepOutSpec P w pcByte hi mem bank
      (execSup38 w pcByte pcFall hi mem hInv
        fun pc' hi' mem' => .next pc' hi' mem' bank) := by
  have hch := hInv.hch
  simp only [checkSuperChainTripleBytes, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hch
  have haux1 := aux_addM64 (hhi := hInv.props.1) (hmem := hInv.props.2.1) hInv.h1
  have hs2 := hInv.h2 haux1; have hhi1 := set_lt_of_safe hs2
  have haux2 := aux_step2 (aux_ld8 (hhi := hhi1) (hmem := hInv.props.2.1) hs2)
  have hs3 := hInv.h3 hhi1 hInv.props.2.1 haux1 haux2; have hhi2 := set_lt_of_safe hs3
  have ha2Eq := frame_get_set_same' (chain_u8_toUInt16_eq hch.1.1.1.symm) (hs := aux_ok hs2.2.1)
    (hhi' := hhi1)
  have hv2Eq := cld8_congr (mem := mem) (ha := aux_lt (hs2.2.2 hhi1 hs2.2.1))
    (hb := chain_addr_eq ha2Eq (hs2.2.2 hhi1 hs2.2.1)) (hmem := hInv.props.2.1) ha2Eq
  have hv3Eq := (frame_get_set_same' (chain_u8_toUInt16_eq hch.1.1.2.symm) (hs := aux_ok hs3.1)
    (hhi' := hhi2)).trans hv2Eq
  have ha3Ok : Frame.SlotOk hi (ss2 w (pcByte + 16) hInv.props.2.2.2.2.2 hInv.props.2.2.1) := by
    cok hs3.2.1
  have ha3Eq := frame_get_set2_other_other (hd1 := aux_ok hInv.h1.1) (hd2 := aux_ok hs2.1)
    (hhi1 := hhi1) (hs2 := aux_ok hs3.2.1) (hhi2 := hhi2)
    (chain_u8_toUInt16_ne hch.1.2) (chain_u8_toUInt16_ne hch.2) ha3Ok
  subst hpcFall; dsimp only [execSup38, PackStepOutSpec]
  exact chain3_skip3_st_sound hchk hw hpB hInv hOp rfl (by decide) (by decide) hhi1 hhi2
    haux1 haux2
    (aux_step3 (aux_st8 (hhi := hhi2) (hmem := hInv.props.2.1) hs3))
    (cset2_congr (hd0' := hInv.h1.1) (hd1' := by cok hs2.1) rfl hv2Eq)
      (cst8_congr ha3Eq hv3Eq (h2 := chain_addr_eq ha3Eq (hs3.2.2 hhi2 hs3.2.1)))

public theorem execSup40_sound {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp =
  true) {w : ByteArray} (hw : w = pp.words)
    {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
      (hpB : PackHaltsByte P pcByte hi mem bank)
    (hInv : Chain3Inv w pcByte hi mem .addM64 .movI32 .st1 .triAddMovSt1)
      (hOp : pb0 w hInv.props.2.2.2.1 = 40)
    {pcFall : USize} (hpcFall : pcFall = pcByte + 24) :
    PackStepOutSpec P w pcByte hi mem bank
      (execSup40 w pcByte pcFall hi mem hInv
        fun pc' hi' mem' => .next pc' hi' mem' bank) := by
  have hch := hInv.hch
  simp only [checkSuperChainTripleBytes, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hch
  have haux1 := aux_addM64 (hhi := hInv.props.1) (hmem := hInv.props.2.1) hInv.h1
  have hs2 := hInv.h2 haux1; have hhi1 := set_lt_of_safe hs2
  have haux2 := aux_step2 (aux_movI32 (hhi := hhi1) (hmem := hInv.props.2.1) hs2)
  have hs3 := hInv.h3 hhi1 hInv.props.2.1 haux1 haux2; have hhi2 := set_lt_of_safe hs3
  have hne : (sb1 w (pcByte + 8) hInv.props.2.2.2.2.1 hInv.props.2.2.1).toUInt16 ≠
    (sb2 w (pcByte + 16) hInv.props.2.2.2.2.2 hInv.props.2.2.1).toUInt16 := by
    rw [← chain_u8_toUInt16_eq hch.2]; exact Ne.symm (chain_u8_toUInt16_ne hch.1.1)
  have hv3Eq := frame_get_set_same' (chain_u8_toUInt16_eq hch.1.2.symm) (hs := aux_ok hs3.1)
    (hhi' := hhi2)
  have ha3Eq := frame_get_set2_other_same (hd1 := aux_ok hInv.h1.1) (hd2 := aux_ok hs2)
    (hhi1 := hhi1) (hs2 := aux_ok hs3.2.1) (hhi2 := hhi2) hne (chain_u8_toUInt16_eq hch.2.symm)
  subst hpcFall; dsimp only [execSup40, PackStepOutSpec]
  exact chain3_skip1_op40_sound hchk hw hpB hInv hOp hhi1 hhi2 haux1 haux2
    (aux_step3 (aux_st1 (hhi := hhi2) (hmem := hInv.props.2.1) hs3))
    (cset2_congr (hd0' := hInv.h1.1) (hd1' := by cok hs2) rfl rfl)
      (cst1_congr ha3Eq hv3Eq (h2 := chain_addr1_eq ha3Eq (hs3.2.2 hhi2 hs3.2.1)))

public theorem execSup33_sound {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp =
  true) {w : ByteArray} (hw : w = pp.words)
    {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
      (hpB : PackHaltsByte P pcByte hi mem bank)
    (hInv : Chain3Inv w pcByte hi mem .addI32 .shlI64 .addM64 .triAddI32ShlAdd)
      (hOp : pb0 w hInv.props.2.2.2.1 = 33)
    {pcFall : USize} (hpcFall : pcFall = pcByte + 24) :
    PackStepOutSpec P w pcByte hi mem bank
      (execSup33 w pcByte pcFall hi mem hInv
        fun pc' hi' mem' => .next pc' hi' mem' bank) := by
  have hch := hInv.hch
  simp only [checkSuperChainTripleBytes, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hch
  have haux1 := aux_addI32 (hhi := hInv.props.1) (hmem := hInv.props.2.1) hInv.h1
  have hs2 := hInv.h2 haux1; have hhi1 := set_lt_of_safe hs2
  have haux2 := aux_step2 (aux_shlI64 (hhi := hhi1) (hmem := hInv.props.2.1) hs2)
  have hs3 := hInv.h3 hhi1 hInv.props.2.1 haux1 haux2; have hhi2 := set_lt_of_safe hs3
  have ha3Ok : Frame.SlotOk hi (ss2 w (pcByte + 16) hInv.props.2.2.2.2.2 hInv.props.2.2.1) := by
    cok hs3.2.1
  have hv2Eq := congrArg (· <<< (sb3 w (pcByte + 8) hInv.props.2.2.2.2.1 hInv.props.2.2.1).toUInt64)
    (frame_get_set_same' (chain_u8_toUInt16_eq hch.1.1.1.symm) (hs := aux_ok hs2.2) (hhi' := hhi1))
  have hv3Eq := chain_bin_congr (· + ·)
    (frame_get_set2_other_other (hd1 := aux_ok hInv.h1.1) (hd2 := aux_ok hs2.1) (hhi1 := hhi1)
      (hs2 := aux_ok hs3.2.1) (hhi2 := hhi2)
      (chain_u8_toUInt16_ne hch.1.2) (chain_u8_toUInt16_ne hch.2) ha3Ok)
    ((frame_get_set_same' (chain_u8_toUInt16_eq hch.1.1.2.symm) (hs := aux_ok hs3.2.2) (hhi' :=
      hhi2)).trans hv2Eq)
  subst hpcFall; dsimp only [execSup33, PackStepOutSpec]
  exact chain3_skip3_op33_sound hchk hw hpB hInv hOp hhi1 hhi2 haux1 haux2
    (aux_step3 (aux_addM64 (hhi := hhi2) (hmem := hInv.props.2.1) hs3))
    (cset3_congr (hd0' := hInv.h1.1) (hd1' := by cok hs2.1) (hd2' := by cok hs3.1) rfl hv2Eq hv3Eq)

public theorem execSup71_sound {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp =
  true) {w : ByteArray} (hw : w = pp.words)
    {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
      (hpB : PackHaltsByte P pcByte hi mem bank)
    (hInv : Chain3Inv w pcByte hi mem .shlI32 .ld1x .jeqI8 .triOpLd1xBr)
      (hOp : pb0 w hInv.props.2.2.2.1 = 71)
    {pcFall : USize} (hpcFall : pcFall = pcByte + 24) :
    PackStepOutSpec P w pcByte hi mem bank
      (execSup71 w pcByte pcFall hi mem hInv
        fun pc' hi' mem' => .next pc' hi' mem' bank) := by
  have hch := hInv.hch
  simp only [checkSuperChainTripleBytes, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hch
  have haux1 := aux_shlI32 (hhi := hInv.props.1) (hmem := hInv.props.2.1) hInv.h1
  have hs2 := hInv.h2 haux1; have hhi1 := set_lt_of_safe hs2
  have haux2 := aux_step2 (aux_ld1x (hhi := hhi1) (hmem := hInv.props.2.1) hs2)
  have hs3 := hInv.h3 hhi1 hInv.props.2.1 haux1 haux2; have hhi2 := set_lt_of_safe hs3
  have hb2Ok : Frame.SlotOk hi (ss2 w (pcByte + 8) hInv.props.2.2.2.2.1 hInv.props.2.2.1) := by
    cok hs2.2.1
  have ha2Eq := congrArg (· + (simm w (pcByte + 8) hInv.props.2.2.2.2.1 hInv.props.2.2.1).toUInt64)
    (chain_bin_congr (· + ·) (frame_get_set_other' (chain_u8_toUInt16_ne hch.1.2) hb2Ok (hs' :=
      aux_ok hs2.2.1) (hhi' := hhi1))
      (frame_get_set_same' (chain_u8_toUInt16_eq hch.1.1.symm) (hs := aux_ok hs2.2.2.1) (hhi' :=
        hhi1)))
  have hv2Eq := cld1_congr (mem := mem) (ha := aux_lt (hs2.2.2.2 hhi1 hs2.2.1 hs2.2.2.1))
    (hb := chain_addr1_eq ha2Eq (hs2.2.2.2 hhi1 hs2.2.1 hs2.2.2.1)) ha2Eq
  have hb3Eq := (frame_get_set_same' (chain_u8_toUInt16_eq hch.2.symm) (hs := aux_ok hs3) (hhi' :=
    hhi2)).trans hv2Eq
  subst hpcFall; dsimp only [execSup71]
  exact chain3_skip3_op71_sound hchk hw hpB hInv hOp hhi1 hhi2 haux1 haux2
    (aux_br_step3 (aux_jeqI8 (hhi := hhi2) (hmem := hInv.props.2.1) hs3)) _ (if_beq_eq hb3Eq)
    (cset2_congr (hd0' := hInv.h1.1) (hd1' := by cok hs2.1) rfl hv2Eq)

/-! ## 3. Remaining Secondary Pairs (`24, 62, 63, 64, 23, 56`) -/

public theorem execSup24_sound {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp =
  true) {w : ByteArray} (hw : w = pp.words)
    {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
      (hpB : PackHaltsByte P pcByte hi mem bank)
    (hInv : Chain2Inv w pcByte hi mem .movI32 .st4 .pairD1EqS1NeS2)
      (hOp : pb0 w hInv.props.2.2.2.1 = 24)
    {pcFall : USize} (hpcFall : pcFall = pcByte + 16) :
    PackStepOutSpec P w pcByte hi mem bank
      (execSup24 w pcByte pcFall hi mem hInv
        fun pc' hi' mem' => .next pc' hi' mem' bank) := by
  subst hpcFall; dsimp only [execSup24, PackStepOutSpec]
  exact chain2_st4_sound hchk hw hpB hInv hOp rfl
    (aux_movI32 (hhi := hInv.props.1) (hmem := hInv.props.2.1) hInv.h1)

public theorem execSup63_sound {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp =
  true) {w : ByteArray} (hw : w = pp.words)
    {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
      (hpB : PackHaltsByte P pcByte hi mem bank)
    (hInv : Chain2Inv w pcByte hi mem .ld4x .st4 .pairD1EqS1NeS2) (hOp : pb0 w hInv.props.2.2.2.1 =
      63)
    {pcFall : USize} (hpcFall : pcFall = pcByte + 16) :
    PackStepOutSpec P w pcByte hi mem bank
      (execSup63 w pcByte pcFall hi mem hInv
        fun pc' hi' mem' => .next pc' hi' mem' bank) := by
  subst hpcFall; dsimp only [execSup63, PackStepOutSpec]
  exact chain2_st4_sound hchk hw hpB hInv hOp rfl
    (aux_ld4x (hhi := hInv.props.1) (hmem := hInv.props.2.1) hInv.h1)

public theorem execSup62_sound {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp =
  true) {w : ByteArray} (hw : w = pp.words)
    {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
      (hpB : PackHaltsByte P pcByte hi mem bank)
    (hInv : Chain2Inv w pcByte hi mem .ld4x .addI64 .pairD1NeS2) (hOp : pb0 w hInv.props.2.2.2.1 =
      62)
    {pcFall : USize} (hpcFall : pcFall = pcByte + 16) :
    PackStepOutSpec P w pcByte hi mem bank
      (execSup62 w pcByte pcFall hi mem hInv
        fun pc' hi' mem' => .next pc' hi' mem' bank) := by
  have hch := hInv.hch; simp only [checkSuperChainPairBytes, bne_iff_ne] at hch
  have haux1 := aux_ld4x (hhi := hInv.props.1) (hmem := hInv.props.2.1) hInv.h1
  have hs2 := hInv.h2 haux1; have hhi1 := set_lt_of_safe hs2
  have ha2Ok : Frame.SlotOk hi (ss2 w (pcByte + 8) hInv.props.2.2.2.2 hInv.props.2.2.1) := by
    cok hs2.2
  subst hpcFall; dsimp only [execSup62, PackStepOutSpec]
  exact chain2_ft_sound hchk hw hpB hInv hOp rfl hhi1 hInv.props.2.1 haux1
    (aux_step2 (aux_addI64 (hhi := hhi1) (hmem := hInv.props.2.1) hs2))
    (cset2_congr rfl (congrArg (· + (simm w (pcByte + 8) hInv.props.2.2.2.2
      hInv.props.2.2.1).toUInt64)
      (frame_get_set_other' (chain_u8_toUInt16_ne hch) ha2Ok (hs' := aux_ok hs2.2) (hhi' := hhi1))))
        rfl

public theorem execSup64_sound {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp =
  true) {w : ByteArray} (hw : w = pp.words)
    {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
      (hpB : PackHaltsByte P pcByte hi mem bank)
    (hInv : Chain2Inv w pcByte hi mem .addM64 .ld4x .pairD1EqS3NeS2)
      (hOp : pb0 w hInv.props.2.2.2.1 = 64)
    {pcFall : USize} (hpcFall : pcFall = pcByte + 16) :
    PackStepOutSpec P w pcByte hi mem bank
      (execSup64 w pcByte pcFall hi mem hInv
        fun pc' hi' mem' => .next pc' hi' mem' bank) := by
  have hch := hInv.hch
  simp only [checkSuperChainPairBytes, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hch
  have haux1 := aux_addM64 (hhi := hInv.props.1) (hmem := hInv.props.2.1) hInv.h1
  have hs2 := hInv.h2 haux1; have hhi1 := set_lt_of_safe hs2
  have hb2Ok : Frame.SlotOk hi (ss2 w (pcByte + 8) hInv.props.2.2.2.2 hInv.props.2.2.1) := by
    cok hs2.2.1
  subst hpcFall; dsimp only [execSup64, PackStepOutSpec]
  exact chain2_ft_sound hchk hw hpB hInv hOp rfl hhi1 hInv.props.2.1 haux1
    (aux_step2 (aux_ld4x (hhi := hhi1) (hmem := hInv.props.2.1) hs2))
    (cset2_congr rfl (cld4_congr (congrArg (· + (simm w (pcByte + 8) hInv.props.2.2.2.2
      hInv.props.2.2.1).toUInt64)
      (chain_bin_congr (fun b i => b + (i <<< 2)) (frame_get_set_other' (chain_u8_toUInt16_ne hch.2)
        hb2Ok (hs' := aux_ok hs2.2.1) (hhi' := hhi1))
        (frame_get_set_same' (chain_u8_toUInt16_eq hch.1.symm) (hs := aux_ok hs2.2.2.1) (hhi' :=
          hhi1)))))) rfl

public theorem execSup23_sound {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp =
  true) {w : ByteArray} (hw : w = pp.words)
    {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
      (hpB : PackHaltsByte P pcByte hi mem bank)
    (hInv : Chain2Inv w pcByte hi mem .cmpIult32 .jnz .pairD1EqS1) (hOp : pb0 w hInv.props.2.2.2.1 =
      23)
    {pcFall : USize} (hpcFall : pcFall = pcByte + 16) :
    PackStepOutSpec P w pcByte hi mem bank
      (execSup23 w pcByte pcFall hi mem hInv
        fun pc' hi' mem' => .next pc' hi' mem' bank) := by
  subst hpcFall; dsimp only [execSup23]
  exact chain2_skip1_cmp_jnz_sound hchk hw hpB hInv hOp rfl (by decide) rfl _
    (aux_cmpIult32 (hhi := hInv.props.1) (hmem := hInv.props.2.1) hInv.h1)

public theorem execSup56_sound {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp =
  true) {w : ByteArray} (hw : w = pp.words)
    {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
      (hpB : PackHaltsByte P pcByte hi mem bank)
    (hInv : Chain2Inv w pcByte hi mem .cmpIuge32 .jnz .pairD1EqS1) (hOp : pb0 w hInv.props.2.2.2.1 =
      56)
    {pcFall : USize} (hpcFall : pcFall = pcByte + 16) :
    PackStepOutSpec P w pcByte hi mem bank
      (execSup56 w pcByte pcFall hi mem hInv
        fun pc' hi' mem' => .next pc' hi' mem' bank) := by
  subst hpcFall; dsimp only [execSup56]
  exact chain2_skip1_cmp_jnz_sound hchk hw hpB hInv hOp rfl (by decide) rfl _
    (aux_cmpIuge32 (hhi := hInv.props.1) (hmem := hInv.props.2.1) hInv.h1)

/-! ## 4. Kissat-Hot Pure-Lean Superinstruction Soundness (`143..155`) -/

public theorem execSup143_sound {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp = true)
    {consts w : ByteArray} (hc : consts = pp.consts) (hw : w = pp.words)
    {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
    (hpB : PackHaltsByte P pcByte hi mem bank)
    (hInv : Chain2C8Inv consts w pcByte hi mem .ld4x 50 .pairD1EqS1)
    (hOp : pb0 w hInv.props.2.2.2.1 = 143)
    {pcFall : USize} (hpcFall : pcFall = pcByte + 16) :
    PackStepOutSpec P w pcByte hi mem bank
      (execSup143 consts w pcByte pcFall hi mem hInv
        fun pc' hi' mem' => .next pc' hi' mem' bank) :=
  chain2_ld4x_jtstC8_sound hchk hc hw hpB hInv hOp hpcFall

public theorem execSup144_sound {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp = true)
    {w : ByteArray} (hw : w = pp.words)
    {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
    (hpB : PackHaltsByte P pcByte hi mem bank)
    (hInv : Chain2Inv w pcByte hi mem .ld4x .jtst8 .pairD1EqS1)
    (hOp : pb0 w hInv.props.2.2.2.1 = 144)
    {pcFall : USize} (hpcFall : pcFall = pcByte + 16) :
    PackStepOutSpec P w pcByte hi mem bank
      (execSup144 w pcByte pcFall hi mem hInv
        fun pc' hi' mem' => .next pc' hi' mem' bank) := by
  have hch := hInv.hch; simp only [checkSuperChainPairBytes, beq_iff_eq] at hch
  have haux1 := aux_ld4x (hhi := hInv.props.1) (hmem := hInv.props.2.1) hInv.h1
  have hs2 := hInv.h2 haux1; have hhi1 := set_lt_of_safe hs2
  subst hpcFall; dsimp only [execSup144, PackStepOutSpec]
  exact chain2_br_sound hchk hw hpB hInv hOp rfl rfl hhi1 hInv.props.2.1 haux1
    (aux_br_step2 (aux_jtst8 (hhi := hhi1) (hmem := hInv.props.2.1) hs2)) _
    (if_and_bne_eq (frame_get_set_same' (chain_u8_toUInt16_eq hch.symm)
      (hs := aux_ok hs2) (hhi' := hhi1)))

public theorem execSup145_sound {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp = true)
    {w : ByteArray} (hw : w = pp.words)
    {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
    (hpB : PackHaltsByte P pcByte hi mem bank)
    (hInv : Chain2Inv w pcByte hi mem .ld1x .jntst8 .pairD1EqS1)
    (hOp : pb0 w hInv.props.2.2.2.1 = 145)
    {pcFall : USize} (hpcFall : pcFall = pcByte + 16) :
    PackStepOutSpec P w pcByte hi mem bank
      (execSup145 w pcByte pcFall hi mem hInv
        fun pc' hi' mem' => .next pc' hi' mem' bank) := by
  have hch := hInv.hch; simp only [checkSuperChainPairBytes, beq_iff_eq] at hch
  have haux1 := aux_ld1x (hhi := hInv.props.1) (hmem := hInv.props.2.1) hInv.h1
  have hs2 := hInv.h2 haux1; have hhi1 := set_lt_of_safe hs2
  subst hpcFall; dsimp only [execSup145, PackStepOutSpec]
  exact chain2_br_sound hchk hw hpB hInv hOp rfl rfl hhi1 hInv.props.2.1 haux1
    (aux_br_step2 (aux_jntst8 (hhi := hhi1) (hmem := hInv.props.2.1) hs2)) _
    (if_and_beq_eq (frame_get_set_same' (chain_u8_toUInt16_eq hch.symm)
      (hs := aux_ok hs2) (hhi' := hhi1)))

public theorem execSup146_sound {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp = true)
    {w : ByteArray} (hw : w = pp.words)
    {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
    (hpB : PackHaltsByte P pcByte hi mem bank)
    (hInv : Chain2Inv w pcByte hi mem .st4x .st4x .none)
    (hOp : pb0 w hInv.props.2.2.2.1 = 146)
    {pcFall : USize} (hpcFall : pcFall = pcByte + 16) :
    PackStepOutSpec P w pcByte hi mem bank
      (execSup146 w pcByte pcFall hi mem hInv
        fun pc' hi' mem' => .next pc' hi' mem' bank) := by
  have haux1 := aux_st4x (hhi := hInv.props.1) (hmem := hInv.props.2.1) hInv.h1
  have hs2 := hInv.h2 haux1; have hmem1 := st4_lt_of_safe hs2
  subst hpcFall; dsimp only [execSup146, PackStepOutSpec]
  exact chain2_ft_sound hchk hw hpB hInv hOp rfl hInv.props.1 hmem1 haux1
    (aux_step2 (aux_st4x (hhi := hInv.props.1) (hmem := hmem1) hs2)) rfl rfl

public theorem execSup147_sound {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp = true)
    {w : ByteArray} (hw : w = pp.words)
    {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
    (hpB : PackHaltsByte P pcByte hi mem bank)
    (hInv : Chain2Inv w pcByte hi mem .ld4x .jne .pairD1EqS1NeS2)
    (hOp : pb0 w hInv.props.2.2.2.1 = 147)
    {pcFall : USize} (hpcFall : pcFall = pcByte + 16) :
    PackStepOutSpec P w pcByte hi mem bank
      (execSup147 w pcByte pcFall hi mem hInv
        fun pc' hi' mem' => .next pc' hi' mem' bank) := by
  have hch := hInv.hch
  simp only [checkSuperChainPairBytes, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hch
  have haux1 := aux_ld4x (hhi := hInv.props.1) (hmem := hInv.props.2.1) hInv.h1
  have hs2 := hInv.h2 haux1; have hhi1 := set_lt_of_safe hs2
  have hs22Ok : Frame.SlotOk hi (ss2 w (pcByte + 8) hInv.props.2.2.2.2 hInv.props.2.2.1) := by
    cok hs2.2
  subst hpcFall; dsimp only [execSup147, PackStepOutSpec]
  exact chain2_br_sound hchk hw hpB hInv hOp rfl rfl hhi1 hInv.props.2.1 haux1
    (aux_br_step2 (aux_jne (hhi := hhi1) (hmem := hInv.props.2.1) hs2)) _
    (if_bne2_eq
      (frame_get_set_same' (chain_u8_toUInt16_eq hch.1.symm) (hs := aux_ok hs2.1) (hhi' := hhi1))
      (frame_get_set_other' (chain_u8_toUInt16_ne hch.2) hs22Ok (hs' := aux_ok hs2.2)
        (hhi' := hhi1)))

public theorem execSup148_sound {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp = true)
    {w : ByteArray} (hw : w = pp.words)
    {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
    (hpB : PackHaltsByte P pcByte hi mem bank)
    (hInv : Chain2Inv w pcByte hi mem .st4x .addI64 .none)
    (hOp : pb0 w hInv.props.2.2.2.1 = 148)
    {pcFall : USize} (hpcFall : pcFall = pcByte + 16) :
    PackStepOutSpec P w pcByte hi mem bank
      (execSup148 w pcByte pcFall hi mem hInv
        fun pc' hi' mem' => .next pc' hi' mem' bank) := by
  have haux1 := aux_st4x (hhi := hInv.props.1) (hmem := hInv.props.2.1) hInv.h1
  have hs2 := hInv.h2 haux1; have hmem1 := st4_lt_of_safe hs2
  subst hpcFall; dsimp only [execSup148, PackStepOutSpec]
  exact chain2_ft_sound hchk hw hpB hInv hOp rfl hInv.props.1 hmem1 haux1
    (aux_step2 (aux_addI64 (hhi := hInv.props.1) (hmem := hmem1) hs2)) rfl rfl

private theorem ite_decide_eq {P : Prop} [Decidable P] (t f : UInt64) :
    (if P then t else f) = (if decide P = true then t else f) := by
  by_cases h : P <;> simp [h]

public theorem execSup149_sound {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp = true)
    {w : ByteArray} (hw : w = pp.words)
    {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
    (hpB : PackHaltsByte P pcByte hi mem bank)
    (hInv : Chain2Inv w pcByte hi mem .cmpUgt .select .pairD1EqS2NeS3NeS4)
    (hOp : pb0 w hInv.props.2.2.2.1 = 149)
    {pcFall : USize} (hpcFall : pcFall = pcByte + 16) :
    PackStepOutSpec P w pcByte hi mem bank
      (execSup149 w pcByte pcFall hi mem hInv
        fun pc' hi' mem' => .next pc' hi' mem' bank) := by
  have haux1 := aux_cmpUgt (hhi := hInv.props.1) (hmem := hInv.props.2.1) hInv.h1
  rw [ite_decide_eq] at haux1
  subst hpcFall; dsimp only [execSup149, PackStepOutSpec]
  exact chain2_cmp_select_sound hchk hw hpB hInv hOp rfl (by decide) _ haux1

public theorem execSup150_sound {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp = true)
    {w : ByteArray} (hw : w = pp.words)
    {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
    (hpB : PackHaltsByte P pcByte hi mem bank)
    (hInv : Chain2Inv w pcByte hi mem .cmpUlt .select .pairD1EqS2NeS3NeS4)
    (hOp : pb0 w hInv.props.2.2.2.1 = 150)
    {pcFall : USize} (hpcFall : pcFall = pcByte + 16) :
    PackStepOutSpec P w pcByte hi mem bank
      (execSup150 w pcByte pcFall hi mem hInv
        fun pc' hi' mem' => .next pc' hi' mem' bank) := by
  have haux1 := aux_cmpUlt (hhi := hInv.props.1) (hmem := hInv.props.2.1) hInv.h1
  rw [ite_decide_eq] at haux1
  subst hpcFall; dsimp only [execSup150, PackStepOutSpec]
  exact chain2_cmp_select_sound hchk hw hpB hInv hOp rfl (by decide) _ haux1

public theorem execSup151_sound {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp = true)
    {w : ByteArray} (hw : w = pp.words)
    {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
    (hpB : PackHaltsByte P pcByte hi mem bank)
    (hInv : Chain2Inv w pcByte hi mem .cmpIne32 .select .pairD1EqS2NeS3NeS4)
    (hOp : pb0 w hInv.props.2.2.2.1 = 151)
    {pcFall : USize} (hpcFall : pcFall = pcByte + 16) :
    PackStepOutSpec P w pcByte hi mem bank
      (execSup151 w pcByte pcFall hi mem hInv
        fun pc' hi' mem' => .next pc' hi' mem' bank) := by
  subst hpcFall; dsimp only [execSup151, PackStepOutSpec]
  exact chain2_cmp_select_sound hchk hw hpB hInv hOp rfl (by decide) _
    (aux_cmpIne32 (hhi := hInv.props.1) (hmem := hInv.props.2.1) hInv.h1)

public theorem execSup152_sound {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp = true)
    {w : ByteArray} (hw : w = pp.words)
    {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
    (hpB : PackHaltsByte P pcByte hi mem bank)
    (hInv : Chain2Inv w pcByte hi mem .cmpIeq32 .select .pairD1EqS2NeS3NeS4)
    (hOp : pb0 w hInv.props.2.2.2.1 = 152)
    {pcFall : USize} (hpcFall : pcFall = pcByte + 16) :
    PackStepOutSpec P w pcByte hi mem bank
      (execSup152 w pcByte pcFall hi mem hInv
        fun pc' hi' mem' => .next pc' hi' mem' bank) := by
  subst hpcFall; dsimp only [execSup152, PackStepOutSpec]
  exact chain2_cmp_select_sound hchk hw hpB hInv hOp rfl (by decide) _
    (aux_cmpIeq32 (hhi := hInv.props.1) (hmem := hInv.props.2.1) hInv.h1)

public theorem execSup153_sound {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp = true)
    {w : ByteArray} (hw : w = pp.words)
    {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
    (hpB : PackHaltsByte P pcByte hi mem bank)
    (hInv : Chain2Inv w pcByte hi mem .cmpUge .select .pairD1EqS2NeS3NeS4)
    (hOp : pb0 w hInv.props.2.2.2.1 = 153)
    {pcFall : USize} (hpcFall : pcFall = pcByte + 16) :
    PackStepOutSpec P w pcByte hi mem bank
      (execSup153 w pcByte pcFall hi mem hInv
        fun pc' hi' mem' => .next pc' hi' mem' bank) := by
  have haux1 := aux_cmpUge (hhi := hInv.props.1) (hmem := hInv.props.2.1) hInv.h1
  rw [ite_decide_eq] at haux1
  subst hpcFall; dsimp only [execSup153, PackStepOutSpec]
  exact chain2_cmp_select_sound hchk hw hpB hInv hOp rfl (by decide) _ haux1

public theorem execSup154_sound {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp = true)
    {w : ByteArray} (hw : w = pp.words)
    {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
    (hpB : PackHaltsByte P pcByte hi mem bank)
    (hInv : Chain2Inv w pcByte hi mem .cmpIuge32 .select .pairD1EqS2NeS3NeS4)
    (hOp : pb0 w hInv.props.2.2.2.1 = 154)
    {pcFall : USize} (hpcFall : pcFall = pcByte + 16) :
    PackStepOutSpec P w pcByte hi mem bank
      (execSup154 w pcByte pcFall hi mem hInv
        fun pc' hi' mem' => .next pc' hi' mem' bank) := by
  have haux1 := aux_cmpIuge32 (hhi := hInv.props.1) (hmem := hInv.props.2.1) hInv.h1
  rw [ite_decide_eq] at haux1
  subst hpcFall; dsimp only [execSup154, PackStepOutSpec]
  exact chain2_cmp_select_sound hchk hw hpB hInv hOp rfl (by decide) _ haux1

public theorem execSup155_sound {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp = true)
    {w : ByteArray} (hw : w = pp.words)
    {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
    (hpB : PackHaltsByte P pcByte hi mem bank)
    (hInv : Chain2Inv w pcByte hi mem .cmpEq .select .pairD1EqS2NeS3NeS4)
    (hOp : pb0 w hInv.props.2.2.2.1 = 155)
    {pcFall : USize} (hpcFall : pcFall = pcByte + 16) :
    PackStepOutSpec P w pcByte hi mem bank
      (execSup155 w pcByte pcFall hi mem hInv
        fun pc' hi' mem' => .next pc' hi' mem' bank) := by
  subst hpcFall; dsimp only [execSup155, PackStepOutSpec]
  exact chain2_cmp_select_sound hchk hw hpB hInv hOp rfl (by decide) _
    (aux_cmpEq (hhi := hInv.props.1) (hmem := hInv.props.2.1) hInv.h1)

/-! ## 5. `FI-SUPEROP-KISSAT-2` Straight-Line Superinstruction Soundness (`156..165`) -/

public theorem execSup156_sound {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp = true)
    {w : ByteArray} (hw : w = pp.words)
    {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
    (hpB : PackHaltsByte P pcByte hi mem bank)
    (hInv : Chain2Inv w pcByte hi mem .ld8d .ld8d .pairD1NeS2)
    (hOp : pb0 w hInv.props.2.2.2.1 = 156)
    {pcFall : USize} (hpcFall : pcFall = pcByte + 16) :
    PackStepOutSpec P w pcByte hi mem bank
      (execSup156 w pcByte pcFall hi mem hInv
        fun pc' hi' mem' => .next pc' hi' mem' bank) := by
  have hch := hInv.hch; simp only [checkSuperChainPairBytes, bne_iff_ne] at hch
  have haux1 := aux_ld8d (hhi := hInv.props.1) (hmem := hInv.props.2.1) hInv.h1
  have hs2 := hInv.h2 haux1; have hhi1 := set_lt_of_safe hs2
  have hb2Ok : Frame.SlotOk hi (ss2 w (pcByte + 8) hInv.props.2.2.2.2 hInv.props.2.2.1) := by
    cok hs2.2.1
  subst hpcFall; dsimp only [execSup156, PackStepOutSpec]
  exact chain2_ft_sound hchk hw hpB hInv hOp rfl hhi1 hInv.props.2.1 haux1
    (aux_step2 (aux_ld8d (hhi := hhi1) (hmem := hInv.props.2.1) hs2))
    (cset2_congr rfl (cld8_congr (congrArg (· + (simm w (pcByte + 8) hInv.props.2.2.2.2
      hInv.props.2.2.1).toUInt64)
      (frame_get_set_other' (chain_u8_toUInt16_ne hch) hb2Ok (hs' := aux_ok hs2.2.1)
        (hhi' := hhi1))))) rfl

public theorem execSup157_sound {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp = true)
    {w : ByteArray} (hw : w = pp.words)
    {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
    (hpB : PackHaltsByte P pcByte hi mem bank)
    (hInv : Chain2Inv w pcByte hi mem .ld8d .jeqI8 .pairD1EqS1)
    (hOp : pb0 w hInv.props.2.2.2.1 = 157)
    {pcFall : USize} (hpcFall : pcFall = pcByte + 16) :
    PackStepOutSpec P w pcByte hi mem bank
      (execSup157 w pcByte pcFall hi mem hInv
        fun pc' hi' mem' => .next pc' hi' mem' bank) := by
  have hch := hInv.hch; simp only [checkSuperChainPairBytes, beq_iff_eq] at hch
  have haux1 := aux_ld8d (hhi := hInv.props.1) (hmem := hInv.props.2.1) hInv.h1
  have hs2 := hInv.h2 haux1; have hhi1 := set_lt_of_safe hs2
  subst hpcFall; dsimp only [execSup157, PackStepOutSpec]
  exact chain2_br_sound hchk hw hpB hInv hOp rfl rfl hhi1 hInv.props.2.1 haux1
    (aux_br_step2 (aux_jeqI8 (hhi := hhi1) (hmem := hInv.props.2.1) hs2)) _
    (if_beq_eq (frame_get_set_same' (chain_u8_toUInt16_eq hch.symm)
      (hs := aux_ok hs2) (hhi' := hhi1)))

public theorem execSup158_sound {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp = true)
    {w : ByteArray} (hw : w = pp.words)
    {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
    (hpB : PackHaltsByte P pcByte hi mem bank)
    (hInv : Chain3Inv w pcByte hi mem .addM64 .ld1 .jsgt8 .triAddLdBr)
    (hOp : pb0 w hInv.props.2.2.2.1 = 158)
    {pcFall : USize} (hpcFall : pcFall = pcByte + 24) :
    PackStepOutSpec P w pcByte hi mem bank
      (execSup158 w pcByte pcFall hi mem hInv
        fun pc' hi' mem' => .next pc' hi' mem' bank) := by
  have hch := hInv.hch; simp only [checkSuperChainTripleBytes, Bool.and_eq_true, beq_iff_eq] at hch
  have haux1 := aux_addM64 (hhi := hInv.props.1) (hmem := hInv.props.2.1) hInv.h1
  have hs2 := hInv.h2 haux1; have hhi1 := set_lt_of_safe hs2
  have haux2 := aux_step2 (aux_ld1 (hhi := hhi1) (hmem := hInv.props.2.1) hs2)
  have hs3 := hInv.h3 hhi1 hInv.props.2.1 haux1 haux2; have hhi2 := set_lt_of_safe hs3
  have ha2Eq := frame_get_set_same' (chain_u8_toUInt16_eq hch.1.symm) (hs := aux_ok hs2.2.1)
    (hhi' := hhi1)
  have hv2Eq := cld1_congr (mem := mem) (ha := aux_lt (hs2.2.2 hhi1 hs2.2.1))
    (hb := chain_addr1_eq ha2Eq (hs2.2.2 hhi1 hs2.2.1)) ha2Eq
  have hb3Eq := (frame_get_set_same' (chain_u8_toUInt16_eq hch.2.symm) (hs := aux_ok hs3)
    (hhi' := hhi2)).trans hv2Eq
  have hmask : (Frame.get _ (ss1 w (pcByte + 16) hInv.props.2.2.2.2.2 hInv.props.2.2.1)
      (aux_ok hs3) hhi2 &&& 0xff) - 1 =
      ld1 mem (Frame.get hi (ss2 w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1) hInv.h1.2.1
        hInv.props.1 + Frame.get hi (ss3 w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1)
        hInv.h1.2.2 hInv.props.1).toUSize (chain_addr1_eq ha2Eq (hs2.2.2 hhi1 hs2.2.1)) - 1 :=
    (congrArg (fun x => (x &&& 0xff) - 1) hb3Eq).trans
      (congrArg (· - 1) (superLd1_and_ff mem _ _))
  subst hpcFall; dsimp only [execSup158, PackStepOutSpec]
  exact chain3_br_sound hchk hw hpB hInv hOp rfl rfl hhi1 hInv.props.2.1 hhi2 hInv.props.2.1 haux1
    haux2
    (aux_br_step3 (aux_jsgt8 (hhi := hhi2) (hmem := hInv.props.2.1) hs3)) _
    (if_lt_eq hmask rfl)
    (cset2_congr (hd0' := hInv.h1.1) (hd1' := by cok hs2.1) rfl hv2Eq)

public theorem execSup159_sound {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp = true)
    {w : ByteArray} (hw : w = pp.words)
    {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
    (hpB : PackHaltsByte P pcByte hi mem bank)
    (hInv : Chain2Inv w pcByte hi mem .lshrI .ld4x .pairD1EqS3NeS2)
    (hOp : pb0 w hInv.props.2.2.2.1 = 159)
    {pcFall : USize} (hpcFall : pcFall = pcByte + 16) :
    PackStepOutSpec P w pcByte hi mem bank
      (execSup159 w pcByte pcFall hi mem hInv
        fun pc' hi' mem' => .next pc' hi' mem' bank) := by
  have hch := hInv.hch
  simp only [checkSuperChainPairBytes, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hch
  have haux1 := aux_lshrI (hhi := hInv.props.1) (hmem := hInv.props.2.1) hInv.h1
  have hs2 := hInv.h2 haux1; have hhi1 := set_lt_of_safe hs2
  have hb2Ok : Frame.SlotOk hi (ss2 w (pcByte + 8) hInv.props.2.2.2.2 hInv.props.2.2.1) := by
    cok hs2.2.1
  subst hpcFall; dsimp only [execSup159, PackStepOutSpec]
  exact chain2_ft_sound hchk hw hpB hInv hOp rfl hhi1 hInv.props.2.1 haux1
    (aux_step2 (aux_ld4x (hhi := hhi1) (hmem := hInv.props.2.1) hs2))
    (cset2_congr rfl (cld4_congr (congrArg (· + (simm w (pcByte + 8) hInv.props.2.2.2.2
      hInv.props.2.2.1).toUInt64)
      (chain_bin_congr (fun b i => b + (i <<< 2))
        (frame_get_set_other' (chain_u8_toUInt16_ne hch.2) hb2Ok (hs' := aux_ok hs2.2.1)
          (hhi' := hhi1))
        (frame_get_set_same' (chain_u8_toUInt16_eq hch.1.symm) (hs := aux_ok hs2.2.2.1)
          (hhi' := hhi1)))))) rfl

public theorem execSup160_sound {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp = true)
    {w : ByteArray} (hw : w = pp.words)
    {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
    (hpB : PackHaltsByte P pcByte hi mem bank)
    (hInv : Chain2Inv w pcByte hi mem .ld4x .ld4x .pairD1NeS2NeS3)
    (hOp : pb0 w hInv.props.2.2.2.1 = 160)
    {pcFall : USize} (hpcFall : pcFall = pcByte + 16) :
    PackStepOutSpec P w pcByte hi mem bank
      (execSup160 w pcByte pcFall hi mem hInv
        fun pc' hi' mem' => .next pc' hi' mem' bank) := by
  have hch := hInv.hch
  simp only [checkSuperChainPairBytes, Bool.and_eq_true, bne_iff_ne] at hch
  have haux1 := aux_ld4x (hhi := hInv.props.1) (hmem := hInv.props.2.1) hInv.h1
  have hs2 := hInv.h2 haux1; have hhi1 := set_lt_of_safe hs2
  have hb2Ok : Frame.SlotOk hi (ss2 w (pcByte + 8) hInv.props.2.2.2.2 hInv.props.2.2.1) := by
    cok hs2.2.1
  have hi2Ok : Frame.SlotOk hi (ss3 w (pcByte + 8) hInv.props.2.2.2.2 hInv.props.2.2.1) := by
    cok hs2.2.2.1
  subst hpcFall; dsimp only [execSup160, PackStepOutSpec]
  exact chain2_ft_sound hchk hw hpB hInv hOp rfl hhi1 hInv.props.2.1 haux1
    (aux_step2 (aux_ld4x (hhi := hhi1) (hmem := hInv.props.2.1) hs2))
    (cset2_congr rfl (cld4_congr (congrArg (· + (simm w (pcByte + 8) hInv.props.2.2.2.2
      hInv.props.2.2.1).toUInt64)
      (chain_bin_congr (fun b i => b + (i <<< 2))
        (frame_get_set_other' (chain_u8_toUInt16_ne hch.1) hb2Ok (hs' := aux_ok hs2.2.1)
          (hhi' := hhi1))
        (frame_get_set_other' (chain_u8_toUInt16_ne hch.2) hi2Ok (hs' := aux_ok hs2.2.2.1)
          (hhi' := hhi1)))))) rfl

public theorem execSup161_sound {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp = true)
    {w : ByteArray} (hw : w = pp.words)
    {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
    (hpB : PackHaltsByte P pcByte hi mem bank)
    (hInv : Chain2Inv w pcByte hi mem .ld8 .jeqI8 .pairD1EqS1)
    (hOp : pb0 w hInv.props.2.2.2.1 = 161)
    {pcFall : USize} (hpcFall : pcFall = pcByte + 16) :
    PackStepOutSpec P w pcByte hi mem bank
      (execSup161 w pcByte pcFall hi mem hInv
        fun pc' hi' mem' => .next pc' hi' mem' bank) := by
  have hch := hInv.hch; simp only [checkSuperChainPairBytes, beq_iff_eq] at hch
  have haux1 := aux_ld8 (hhi := hInv.props.1) (hmem := hInv.props.2.1) hInv.h1
  have hs2 := hInv.h2 haux1; have hhi1 := set_lt_of_safe hs2
  subst hpcFall; dsimp only [execSup161, PackStepOutSpec]
  exact chain2_br_sound hchk hw hpB hInv hOp rfl rfl hhi1 hInv.props.2.1 haux1
    (aux_br_step2 (aux_jeqI8 (hhi := hhi1) (hmem := hInv.props.2.1) hs2)) _
    (if_beq_eq (frame_get_set_same' (chain_u8_toUInt16_eq hch.symm)
      (hs := aux_ok hs2) (hhi' := hhi1)))

public theorem execSup162_sound {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp = true)
    {w : ByteArray} (hw : w = pp.words)
    {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
    (hpB : PackHaltsByte P pcByte hi mem bank)
    (hInv : Chain2Inv w pcByte hi mem .movI32 .st8 .pairD1EqS1NeS2)
    (hOp : pb0 w hInv.props.2.2.2.1 = 162)
    {pcFall : USize} (hpcFall : pcFall = pcByte + 16) :
    PackStepOutSpec P w pcByte hi mem bank
      (execSup162 w pcByte pcFall hi mem hInv
        fun pc' hi' mem' => .next pc' hi' mem' bank) := by
  have hch := hInv.hch
  simp only [checkSuperChainPairBytes, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hch
  have haux1 := aux_movI32 (hhi := hInv.props.1) (hmem := hInv.props.2.1) hInv.h1
  have hs2 := hInv.h2 haux1; have hhi1 := set_lt_of_safe hs2
  have ha2Ok : Frame.SlotOk hi (ss2 w (pcByte + 8) hInv.props.2.2.2.2 hInv.props.2.2.1) := by
    cok hs2.2.1
  subst hpcFall; dsimp only [execSup162, PackStepOutSpec]
  exact chain2_ft_sound hchk hw hpB hInv hOp rfl hhi1 hInv.props.2.1 haux1
    (aux_step2 (aux_st8 (hhi := hhi1) (hmem := hInv.props.2.1) hs2)) rfl
    (cst8_congr
      (frame_get_set_other' (chain_u8_toUInt16_ne hch.2) ha2Ok (hs' := aux_ok hs2.2.1)
        (hhi' := hhi1))
      (frame_get_set_same' (chain_u8_toUInt16_eq hch.1.symm) (hs := aux_ok hs2.1) (hhi' := hhi1)))

public theorem execSup163_sound {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp = true)
    {w : ByteArray} (hw : w = pp.words)
    {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
    (hpB : PackHaltsByte P pcByte hi mem bank)
    (hInv : Chain2Inv w pcByte hi mem .st4 .st4 .none)
    (hOp : pb0 w hInv.props.2.2.2.1 = 163)
    {pcFall : USize} (hpcFall : pcFall = pcByte + 16) :
    PackStepOutSpec P w pcByte hi mem bank
      (execSup163 w pcByte pcFall hi mem hInv
        fun pc' hi' mem' => .next pc' hi' mem' bank) := by
  have haux1 := aux_st4 (hhi := hInv.props.1) (hmem := hInv.props.2.1) hInv.h1
  have hs2 := hInv.h2 haux1; have hmem1 := st4_lt_of_safe hs2
  subst hpcFall; dsimp only [execSup163, PackStepOutSpec]
  exact chain2_ft_sound hchk hw hpB hInv hOp rfl hInv.props.1 hmem1 haux1
    (aux_step2 (aux_st4 (hhi := hInv.props.1) (hmem := hmem1) hs2)) rfl rfl

public theorem execSup164_sound {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp = true)
    {w : ByteArray} (hw : w = pp.words)
    {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
    (hpB : PackHaltsByte P pcByte hi mem bank)
    (hInv : Chain2Inv w pcByte hi mem .orI32 .st4 .pairD1EqS1NeS2)
    (hOp : pb0 w hInv.props.2.2.2.1 = 164)
    {pcFall : USize} (hpcFall : pcFall = pcByte + 16) :
    PackStepOutSpec P w pcByte hi mem bank
      (execSup164 w pcByte pcFall hi mem hInv
        fun pc' hi' mem' => .next pc' hi' mem' bank) := by
  subst hpcFall; dsimp only [execSup164, PackStepOutSpec]
  exact chain2_st4_sound hchk hw hpB hInv hOp rfl
    (aux_orI32 (hhi := hInv.props.1) (hmem := hInv.props.2.1) hInv.h1)

public theorem execSup165_sound {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp = true)
    {w : ByteArray} (hw : w = pp.words)
    {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
    (hpB : PackHaltsByte P pcByte hi mem bank)
    (hInv : Chain2Inv w pcByte hi mem .st4 .addI64 .none)
    (hOp : pb0 w hInv.props.2.2.2.1 = 165)
    {pcFall : USize} (hpcFall : pcFall = pcByte + 16) :
    PackStepOutSpec P w pcByte hi mem bank
      (execSup165 w pcByte pcFall hi mem hInv
        fun pc' hi' mem' => .next pc' hi' mem' bank) := by
  have haux1 := aux_st4 (hhi := hInv.props.1) (hmem := hInv.props.2.1) hInv.h1
  have hs2 := hInv.h2 haux1; have hmem1 := st4_lt_of_safe hs2
  subst hpcFall; dsimp only [execSup165, PackStepOutSpec]
  exact chain2_ft_sound hchk hw hpB hInv hOp rfl hInv.props.1 hmem1 haux1
    (aux_step2 (aux_addI64 (hhi := hInv.props.1) (hmem := hmem1) hs2)) rfl rfl

/-! ## 6. General `EBB-SUPER-1` Conditional-Branch Fallthrough Soundness (`166..173`) -/

public theorem execSup166_sound {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp = true)
    {w : ByteArray} (hw : w = pp.words)
    {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
    (hpB : PackHaltsByte P pcByte hi mem bank)
    (hInv : Chain2Inv w pcByte hi mem .jeqI8 .jeqI8 .none)
    (hOp : pb0 w hInv.props.2.2.2.1 = 166)
    {pcFall : USize} (hpcFall : pcFall = pcByte + 16) :
    PackStepOutSpec P w pcByte hi mem bank
      (execSup166 w pcByte pcFall hi mem hInv
        fun pc' hi' mem' => .next pc' hi' mem' bank) := by
  subst hpcFall; dsimp only [execSup166]
  exact chain2_ebb_br_sound hchk hw hpB hInv hOp rfl rfl rfl _
    (aux_jeqI8 (hhi := hInv.props.1) (hmem := hInv.props.2.1) hInv.h1) _
    fun _ => aux_br_step2 (aux_jeqI8 (hhi := hInv.props.1) (hmem := hInv.props.2.1) _)

public theorem execSup167_sound {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp = true)
    {w : ByteArray} (hw : w = pp.words)
    {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
    (hpB : PackHaltsByte P pcByte hi mem bank)
    (hInv : Chain2Inv w pcByte hi mem .jeqI8 .movI32 .none)
    (hOp : pb0 w hInv.props.2.2.2.1 = 167)
    {pcFall : USize} (hpcFall : pcFall = pcByte + 16) :
    PackStepOutSpec P w pcByte hi mem bank
      (execSup167 w pcByte pcFall hi mem hInv
        fun pc' hi' mem' => .next pc' hi' mem' bank) := by
  subst hpcFall; dsimp only [execSup167]
  exact chain2_ebb_ft_sound hchk hw hpB hInv hOp rfl rfl _
    (aux_jeqI8 (hhi := hInv.props.1) (hmem := hInv.props.2.1) hInv.h1) _ _
    fun _ => aux_step2 (aux_movI32 (hhi := hInv.props.1) (hmem := hInv.props.2.1) _)

public theorem execSup168_sound {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp = true)
    {w : ByteArray} (hw : w = pp.words)
    {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
    (hpB : PackHaltsByte P pcByte hi mem bank)
    (hInv : Chain2Inv w pcByte hi mem .jeqI8 .ld8d .none)
    (hOp : pb0 w hInv.props.2.2.2.1 = 168)
    {pcFall : USize} (hpcFall : pcFall = pcByte + 16) :
    PackStepOutSpec P w pcByte hi mem bank
      (execSup168 w pcByte pcFall hi mem hInv
        fun pc' hi' mem' => .next pc' hi' mem' bank) := by
  subst hpcFall; dsimp only [execSup168]
  exact chain2_ebb_ft_sound hchk hw hpB hInv hOp rfl rfl _
    (aux_jeqI8 (hhi := hInv.props.1) (hmem := hInv.props.2.1) hInv.h1) _ _
    fun _ => aux_step2 (aux_ld8d (hhi := hInv.props.1) (hmem := hInv.props.2.1) _)

public theorem execSup169_sound {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp = true)
    {w : ByteArray} (hw : w = pp.words)
    {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
    (hpB : PackHaltsByte P pcByte hi mem bank)
    (hInv : Chain2Inv w pcByte hi mem .jeqI8 .subI64 .none)
    (hOp : pb0 w hInv.props.2.2.2.1 = 169)
    {pcFall : USize} (hpcFall : pcFall = pcByte + 16) :
    PackStepOutSpec P w pcByte hi mem bank
      (execSup169 w pcByte pcFall hi mem hInv
        fun pc' hi' mem' => .next pc' hi' mem' bank) := by
  subst hpcFall; dsimp only [execSup169]
  exact chain2_ebb_ft_sound hchk hw hpB hInv hOp rfl rfl _
    (aux_jeqI8 (hhi := hInv.props.1) (hmem := hInv.props.2.1) hInv.h1) _ _
    fun _ => aux_step2 (aux_subI64 (hhi := hInv.props.1) (hmem := hInv.props.2.1) _)

public theorem execSup170_sound {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp = true)
    {w : ByteArray} (hw : w = pp.words)
    {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
    (hpB : PackHaltsByte P pcByte hi mem bank)
    (hInv : Chain2Inv w pcByte hi mem .juge .st4x .none)
    (hOp : pb0 w hInv.props.2.2.2.1 = 170)
    {pcFall : USize} (hpcFall : pcFall = pcByte + 16) :
    PackStepOutSpec P w pcByte hi mem bank
      (execSup170 w pcByte pcFall hi mem hInv
        fun pc' hi' mem' => .next pc' hi' mem' bank) := by
  subst hpcFall; dsimp only [execSup170]
  exact chain2_ebb_ft_sound hchk hw hpB hInv hOp rfl rfl _
    (aux_juge (hhi := hInv.props.1) (hmem := hInv.props.2.1) hInv.h1) _ _
    fun _ => aux_step2 (aux_st4x (hhi := hInv.props.1) (hmem := hInv.props.2.1) _)

public theorem execSup171_sound {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp = true)
    {w : ByteArray} (hw : w = pp.words)
    {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
    (hpB : PackHaltsByte P pcByte hi mem bank)
    (hInv : Chain2Inv w pcByte hi mem .jneI8 .ld1x .none)
    (hOp : pb0 w hInv.props.2.2.2.1 = 171)
    {pcFall : USize} (hpcFall : pcFall = pcByte + 16) :
    PackStepOutSpec P w pcByte hi mem bank
      (execSup171 w pcByte pcFall hi mem hInv
        fun pc' hi' mem' => .next pc' hi' mem' bank) := by
  subst hpcFall; dsimp only [execSup171]
  exact chain2_ebb_ft_sound hchk hw hpB hInv hOp rfl rfl _
    (aux_jneI8 (hhi := hInv.props.1) (hmem := hInv.props.2.1) hInv.h1) _ _
    fun _ => aux_step2 (aux_ld1x (hhi := hInv.props.1) (hmem := hInv.props.2.1) _)

public theorem execSup172_sound {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp = true)
    {w : ByteArray} (hw : w = pp.words)
    {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
    (hpB : PackHaltsByte P pcByte hi mem bank)
    (hInv : Chain2Inv w pcByte hi mem .jtst8 .ld4x .none)
    (hOp : pb0 w hInv.props.2.2.2.1 = 172)
    {pcFall : USize} (hpcFall : pcFall = pcByte + 16) :
    PackStepOutSpec P w pcByte hi mem bank
      (execSup172 w pcByte pcFall hi mem hInv
        fun pc' hi' mem' => .next pc' hi' mem' bank) := by
  subst hpcFall; dsimp only [execSup172]
  exact chain2_ebb_ft_sound hchk hw hpB hInv hOp rfl rfl _
    (aux_jtst8 (hhi := hInv.props.1) (hmem := hInv.props.2.1) hInv.h1) _ _
    fun _ => aux_step2 (aux_ld4x (hhi := hInv.props.1) (hmem := hInv.props.2.1) _)

public theorem execSup173_sound {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp = true)
    {consts w : ByteArray} (hc : consts = pp.consts) (hw : w = pp.words)
    {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
    (hpB : PackHaltsByte P pcByte hi mem bank)
    (hInv : Chain2C8FirstInv consts w pcByte hi mem .ld4x .none)
    (hOp : pb0 w hInv.props.2.2.2.1 = 173)
    {pcFall : USize} (hpcFall : pcFall = pcByte + 16) :
    PackStepOutSpec P w pcByte hi mem bank
      (execSup173 consts w pcByte pcFall hi mem hInv
        fun pc' hi' mem' => .next pc' hi' mem' bank) :=
  chain2_ebb_jtstC8_ld4x_sound hchk hc hw hpB hInv hOp hpcFall

end LeanQbe.T.FastInterp
