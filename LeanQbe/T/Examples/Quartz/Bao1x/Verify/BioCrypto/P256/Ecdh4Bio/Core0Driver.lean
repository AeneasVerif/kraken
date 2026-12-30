/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.Core0PreDriver
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.Core0Madd

/-!
# Core 0 Full-Program Execution Driver (`Ecdh4Bio.Core0Driver`)

Proves `core0_full_exec`: for every valid NIST P-256 ECDH input `inp`, Core 0 (`p256_ecdh_4core_c0`)
starting from `initCoreState` executes the exact trace `core0FullTrace inp` and terminates in
`CoreEndState 0` (halt trap at `pc = 0x0210#32`).
-/

set_option autoImplicit false
set_option maxRecDepth 2048
set_option exponentiation.threshold 600

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ImemRam
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Subr

@[expose] public section

/-! ## 1. Decode & Branch Cert Extractors -/

private theorem c0_tail_sl_parts :
    decodeSLBlock4 0 0x01ae 2 = some c0B_01ae ∧
    decodeSLBlock4 0 0x01b4 2 = some c0B_01b4 ∧
    decodeSLBlock4 0 0x01bc 1 = some c0B_01bc ∧
    decodeSLBlock4 0 0x01c0 2 = some c0B_01c0 ∧
    decodeSLBlock4 0 0x01c6 4 = some c0B_01c6 ∧
    decodeSLBlock4 0 0x01d0 2 = some c0B_01d0 ∧
    decodeSLBlock4 0 0x01d8 2 = some c0B_01d8 ∧
    decodeSLBlock4 0 0x01de 4 = some c0B_01de ∧
    decodeSLBlock4 0 0x01ec 1 = some c0B_01ec ∧
    decodeSLBlock4 0 0x01f0 1 = some c0B_01f0 ∧
    decodeSLBlock4 0 0x01f4 3 = some c0B_01f4 ∧
    decodeSLBlock4 0 0x01fe 1 = some c0B_01fe ∧
    decodeSLBlock4 0 0x0202 1 = some c0B_0202 ∧
    decodeSLBlock4 0 0x0206 5 = some c0B_0206 := by
  have h1 := c0_cert_st20
  have h2 := c0_cert_st21
  simp only [c0Chk_st20, c0Chk_st21, Bool.and_eq_true, beq_iff_eq] at h1 h2
  rcases h1 with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩,
    a13⟩, a14⟩, a15⟩, a16⟩, a17⟩, a18⟩, a19⟩, a20⟩, a21⟩, a22⟩, a23⟩, a24⟩, a25⟩
  rcases h2 with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨b1, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩,
    _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  exact ⟨a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, b1⟩

private theorem c0_tail_ctrl_parts :
    checkJalAt 0 0x01b8 .ra 92 2 = true ∧
    checkJalAt 0 0x01ba .ra 350 2 = true ∧
    checkBranchAt 0 0x01be 0 .a0 .x0 8 2 = true ∧
    checkJalAt 0 0x01c4 .x0 (-16) 2 = true ∧
    checkJalAt 0 0x01ce .ra 690 2 = true ∧
    checkJalAt 0 0x01d4 .ra 684 2 = true ∧
    checkJalAt 0 0x01d6 .ra 654 2 = true ∧
    checkJalAt 0 0x01dc .ra 56 2 = true ∧
    checkJalAt 0 0x01e8 .ra 670 2 = true ∧
    checkJalAt 0 0x01ea .ra 634 2 = true ∧
    checkJalAt 0 0x01ee .ra 618 2 = true ∧
    checkJalAt 0 0x01f2 .ra 554 2 = true ∧
    checkJalAt 0 0x01fa .ra 2398 4 = true ∧
    checkJalAt 0 0x0200 .ra 500 2 = true ∧
    checkReadClkAt 0 0x0204 .a0 2 = true := by
  have h1 := c0_cert_st21
  have h2 := c0_cert_st22
  simp only [c0Chk_st21, c0Chk_st22, Bool.and_eq_true] at h1 h2
  rcases h1 with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩,
    _⟩, _⟩, a16⟩, a17⟩, a18⟩, a19⟩, a20⟩, a21⟩, a22⟩, a23⟩, a24⟩, a25⟩
  rcases h2 with ⟨⟨⟨⟨⟨b1, b2⟩, b3⟩, b4⟩, b5⟩, _⟩
  exact ⟨a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, b1, b2, b3, b4, b5⟩

private theorem bv32_neg1_i64 : BitVec.setWidth 32 (-1 : Int64).toBitVec = 0xffffffff#32 := by
  decide +kernel

private theorem bv32_neg16_i64 :
    (0x01c4#32 + BitVec.setWidth 32 (-16 : Int64).toBitVec) &&& ~~~1#32 = 0x01b4#32 := by
  decide +kernel

private theorem c0_blk_01c0_gen (imm1 : Int64)
    (hi1 : BitVec.setWidth 32 imm1.toBitVec = 0xffffffff#32)
    (hblk : decodeSLBlock4 0 0x01c0 2 = some
      [(0x01c0, .imm .addi .a0 .a0 imm1, 2), (0x01c2, .sw .a0 .sp 8, 2)])
    (win : Nat) (hwin : 0 < win ∧ win < 64) (r : SRegs) (im : Imem)
    (him : ImemMatchesImage im (imgOfCore 0)) (hsp : r.sp = c0Sp) (ha0 : r.a0 =
      BitVec.ofNat 32 win) :
    CoreObsIoExec 0
      [(0x01c0#32, none, .pure), (0x01c2#32, some (true, c0IterAddr, 4), .pure)]
      (fun c0 im0 => c0 = r.toCore 0x01c0#32 ∧ im0 = im)
      (fun c' im' =>
        ∃ r' : SRegs, c' = r'.toCore 0x01c4#32 ∧ r'.sp = c0Sp ∧
          im' = im.writeWord (BitVec.ofNat 10 890) (BitVec.ofNat 32 (win - 1))) := by
  have hdec : BitVec.ofNat 32 win + 0xffffffff#32 = BitVec.ofNat 32 (win - 1) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : win < 2 ^ 32),
      Nat.mod_eq_of_lt (by decide +kernel : 0xffffffff < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : win - 1 < 2 ^ 32),
      show win + 0xffffffff = (win - 1) + 2 ^ 32 by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega : win - 1 < 2 ^ 32)]
  have hstk8 : isCoreStackAddr 0 (c0Sp + BitVec.setWidth 32 (8 : Int64).toBitVec) := by
    unfold isCoreStackAddr coreStackBase c0Sp; decide +kernel
  have hpre : SLBlock4PreS 0
      [(0x01c0, .imm .addi .a0 .a0 imm1, 2), (0x01c2, .sw .a0 .sp 8, 2)] r im [] := by
    simp only [SLBlock4PreS, Mini4PreS, execMini4S, SRegs.get, SRegs.set, hsp]
    exact ⟨trivial, hstk8, trivial⟩
  have hb := (coreObsIoExec_of_slBlock4S hblk r im []
    (coreImemLoaded_of_imemMatchesImage 0 him) hpre).1
  dsimp only [evalSLBlock4S, execMini4S, slBlockEndPc, evalImmOp4, SRegs.get, SRegs.set] at hb
  rw [hsp, ha0, hi1, hdec,
    show c0Sp + BitVec.setWidth 32 (8 : Int64).toBitVec = c0IterAddr by decide +kernel,
    show BitVec.extractLsb' 2 10 c0IterAddr = BitVec.ofNat 10 890 by decide +kernel] at hb
  exact hb.conseq (fun _ _ h => h) fun _ _ ⟨hc', hi'⟩ => ⟨_, hc', rfl, hi'⟩

private theorem c0_blk_01de_gen (imm1 : Int64)
    (hi1 : BitVec.setWidth 32 imm1.toBitVec = 0xffffffff#32)
    (hblk : decodeSLBlock4 0 0x01de 4 = some
      [(0x01de, .lw .t0 .sp 16, 2), (0x01e0, .imm .xori .t0 .t0 imm1, 4),
       (0x01e4, .imm .addi .a0 .sp 320, 2), (0x01e6, .imm .addi .a1 .sp 480, 2)])
    (eqW : BitVec 32) {c₈ : BioCoreState} {im₈ : Imem}
    (him8 : ImemMatchesImage im₈ (imgOfCore 0)) (hnt8 : c₈.trapped = false)
    (hnp8 : c₈.pendingWb = none) (hpc8 : c₈.pc = 0x01de#32) (hsp8 : c₈.regs.get .sp = c0Sp)
    (heq8 : im₈.readWord (BitVec.ofNat 10 892) = eqW) :
    CoreObsIoExec 0
      [(0x01de#32, some (false, c0ZeroPAddr, 4), .pure), (0x01e0#32, none, .pure),
       (0x01e4#32, none, .pure), (0x01e6#32, none, .pure)]
      (fun c im => c = c₈ ∧ im = im₈)
      (fun c' im' =>
        im' = im₈ ∧ c'.trapped = false ∧ c'.pendingWb = none ∧ c'.pc = 0x01e8#32 ∧
        c'.regs.get .sp = c0Sp ∧ c'.regs.get .a0 = c0CurX ∧ c'.regs.get .a1 = c0Qx ∧
        c'.regs.get .t0 = eqW ^^^ 0xffffffff#32) := by
  obtain ⟨r₈, hr₈⟩ : ∃ r, r = SRegs.ofCore c₈ := ⟨_, rfl⟩
  have hc8 : r₈.toCore 0x01de#32 = c₈ := by rw [hr₈, ← hpc8]; exact SRegs.toCore_ofCore hnt8 hnp8
  have hsp8' : r₈.sp = c0Sp := by rw [hr₈]; exact hsp8
  have hloc16 : isLocalWordAddr (c0Sp + BitVec.setWidth 32 (16 : Int64).toBitVec) := by
    unfold isLocalWordAddr c0Sp; decide +kernel
  have hpre : SLBlock4PreS 0
      [(0x01de, .lw .t0 .sp 16, 2), (0x01e0, .imm .xori .t0 .t0 imm1, 4),
       (0x01e4, .imm .addi .a0 .sp 320, 2), (0x01e6, .imm .addi .a1 .sp 480, 2)] r₈ im₈ [] := by
    simp only [SLBlock4PreS, Mini4PreS, SRegs.get, hsp8']
    exact ⟨hloc16, trivial, trivial, trivial, trivial⟩
  have hb8 := (coreObsIoExec_of_slBlock4S hblk r₈ im₈ []
    (coreImemLoaded_of_imemMatchesImage 0 him8) hpre).1
  dsimp only [evalSLBlock4S, execMini4S, slBlockEndPc, evalImmOp4, SRegs.get, SRegs.set] at hb8
  rw [hsp8', hi1,
    show c0Sp + BitVec.setWidth 32 (16 : Int64).toBitVec = c0ZeroPAddr by decide +kernel,
    show BitVec.extractLsb' 2 10 c0ZeroPAddr = BitVec.ofNat 10 892 by decide +kernel, heq8,
    show c0Sp + BitVec.setWidth 32 (320 : Int64).toBitVec = c0CurX by decide +kernel,
    show c0Sp + BitVec.setWidth 32 (480 : Int64).toBitVec = c0Qx by decide +kernel] at hb8
  refine hb8.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc8.symm, hi⟩) fun c' im' ⟨hc', hi'⟩ => ?_
  subst hc' hi'
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem c0_cmov_not_eq (b : Bool) (x y : Nat) :
    (if ((if b then (0xffffffff#32 : BitVec 32) else 0#32) ^^^ 0xffffffff#32) =
      0#32 then x else y) =
      if b then x else y := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte,
      show ((0#32 : BitVec 32) ^^^ 0xffffffff#32) ≠ 0#32 by decide +kernel]
  · simp only [↓reduceIte,
      show ((0xffffffff#32 : BitVec 32) ^^^ 0xffffffff#32) = 0#32 by decide +kernel]

private theorem coreObsIoExec_weaken_pushAny {cid : CoreId} {pc : BitVec 32}
    {acc : Option (Bool × BitVec 32 × Nat)} {fid : FifoId} {val : BitVec 32}
    {rest : List CoreStepSpec} {P Q : BioCoreState → Imem → Prop}
    (h : CoreObsIoExec cid ((pc, acc, .fifoPush fid val) :: rest) P Q) :
    CoreObsIoExec cid ((pc, acc, .fifoPushAny fid) :: rest) P Q := by
  cases h with
  | step hstep hrest =>
    refine .step (fun c im sh hp him => ?_) hrest
    rcases hstep c im sh hp him with ⟨hpc, hnt, hma, hq, hng, hblk, hok⟩
    exact ⟨hpc, hnt, hma, hq, hng, hblk, fun hw env =>
      let ⟨c', hsc, hM⟩ := hok hw env
      ⟨c', val, hsc, hM⟩⟩

private theorem coreObsIoExec_weaken_last_pushAny {cid : CoreId}
    {pre : List CoreStepSpec} {pc : BitVec 32} {acc : Option (Bool × BitVec 32 × Nat)}
    {fid : FifoId} {val : BitVec 32} {P Q : BioCoreState → Imem → Prop}
    (h : CoreObsIoExec cid (pre ++ [(pc, acc, .fifoPush fid val)]) P Q) :
    CoreObsIoExec cid (pre ++ [(pc, acc, .fifoPushAny fid)]) P Q := by
  induction pre generalizing P with
  | nil => exact coreObsIoExec_weaken_pushAny h
  | cons hd tl ih =>
    cases h with
    | step hstep hrest => exact .step hstep (ih hrest)

/-! ## 2. Main Loop (`0x01ae..0x01c6`, 64 Windows `63..0`) -/

private theorem c0_win_iter_exec (b : Fin 3) (win k : Nat) (tblX tblY : Nat → Nat)
    (acc : Ecdh4Acc) (hwin : win < 64) (hacc : AccLt acc)
    (htX : ∀ i, tblX i < 2 ^ 256) (htY : ∀ i < 8, tblY i < p256)
    {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 0)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = 0x01b4#32) (hsp : c₀.regs.get .sp = c0Sp)
    (hsh : im₀.readWord (BitVec.ofNat 10 888) = BitVec.ofNat 32 (bankSh b))
    (hiter : im₀.readWord (BitVec.ofNat 10 890) = BitVec.ofNat 32 win)
    (hk : (imemReadFe8 im₀ c0K).val = k)
    (htbl : ∀ i < 8, (imemReadFe8 im₀ (c0TblX i)).val = tblX i)
    (hx : (imemReadFe8 im₀ c0CurX).val = acc.x) :
    let d4 := mkDbl4 k win tblX tblY acc
    let m := mkMadd d4.accOut d4.qx d4.qy d4.zeroQ
    CoreObsIoExec 0 (c0WinTrace b win acc d4 m (win == 0))
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 0) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = (if win = 0 then 0x01c6#32 else 0x01b4#32) ∧ c'.regs.get .sp = c0Sp ∧
        im'.readWord (BitVec.ofNat 10 888) = BitVec.ofNat 32 (bankSh (nextBank3 b)) ∧
        (win ≠ 0 → im'.readWord (BitVec.ofNat 10 890) = BitVec.ofNat 32 (win - 1)) ∧
        (imemReadFe8 im' c0K).val = k ∧
        (∀ i < 8, (imemReadFe8 im' (c0TblX i)).val = tblX i) ∧
        (imemReadFe8 im' c0CurX).val = m.accOut.x ∧
        (imemReadFe8 im' c0SavedX).val = d4.accOut.x) := by
  dsimp only
  let d4 := mkDbl4 k win tblX tblY acc
  let m := mkMadd d4.accOut d4.qx d4.qy d4.zeroQ
  have hd4Lt := mkDbl4_lt k win tblX tblY acc htX htY
  have hnb : next2Bank3 (next2Bank3 b) = nextBank3 b := by
    rcases fin3_cases b with rfl | rfl | rfl <;> rfl
  let r₀ := SRegs.ofCore c₀
  have hc0 : r₀.toCore 0x01b4#32 = c₀ := by rw [← hpc]; exact SRegs.toCore_ofCore hnt hnp
  have hsp0 : r₀.sp = c0Sp := hsp
  have hb0 := (coreObsIoExec_of_slBlock4S c0_tail_sl_parts.2.1 r₀ im₀ []
    (coreImemLoaded_of_imemMatchesImage 0 him) (by simp [SLBlock4PreS, c0B_01b4, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c0B_01b4, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb0
  rw [show 0#32 + BitVec.setWidth 32 (4 : Int64).toBitVec = 4#32 by decide +kernel,
    show 0#32 + BitVec.setWidth 32 (1 : Int64).toBitVec = 1#32 by decide +kernel] at hb0
  unfold c0WinTrace
  simp only [List.flatten_cons, List.flatten_nil, List.cons_append, List.nil_append,
    List.append_nil]
  refine (hb0.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc0.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨hc1, him1⟩ => ?_)
  subst hc1 him1
  refine (jalRaS_exec c0_tail_ctrl_parts.1 { r₀ with a0 := 4#32, a1 := 1#32 } im₁
    (coreImemLoaded_of_imemMatchesImage 0 him) (tgtPc :=
      0x0214) (by decide +kernel) (by decide +kernel)).trans
    (coreObsIoExec_pointwise fun c₂ im₂ ⟨hc2, him2⟩ => ?_)
  subst hc2 him2
  refine (c0_do_dbl4_exec b win k tblX tblY acc hwin hacc 0x01ba#32
    him rfl rfl rfl (by exact hsp0) rfl rfl rfl hsh hiter hk htbl hx).trans
    (coreObsIoExec_pointwise fun c₃ im₃ ⟨him3, hnt3, hnp3, hpc3, hsp3, hsh3, hzq3, hx3, hqx3,
      hpr3⟩ => ?_)
  have hpc3' : c₃.pc = 0x01ba#32 := by
    rw [hpc3]; decide
  let r₃ := SRegs.ofCore c₃
  have hc3 : r₃.toCore 0x01ba#32 = c₃ := by rw [← hpc3']; exact SRegs.toCore_ofCore hnt3 hnp3
  refine ((jalRaS_exec c0_tail_ctrl_parts.2.1 r₃ im₃ (coreImemLoaded_of_imemMatchesImage 0 him3)
    (tgtPc := 0x0318) (by decide +kernel) (by decide +kernel)).conseq
    (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc3.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₄ im₄ ⟨hc4, him4⟩ => ?_)
  subst hc4 him4
  refine (c0_do_madd_exec (next2Bank3 b) d4.accOut d4.qx d4.qy d4.zeroQ hd4Lt.2.2.2 hd4Lt.2.1
    0x01bc#32 him3 rfl rfl rfl (by exact hsp3) rfl hsh3 hzq3 hx3 hqx3).trans
    (coreObsIoExec_pointwise fun c₅ im₅ ⟨him5, hnt5, hnp5, hpc5, hsp5, hsh5, hx5, hsav5,
      hpr5⟩ => ?_)
  rw [hnb] at hsh5
  have hpc5' : c₅.pc = 0x01bc#32 := by rw [hpc5]; decide
  have hpr05 : ∀ w : Nat, w < 1024 → (w = 889 ∨ w = 890 ∨ (896 ≤ w ∧ w < 968)) →
      im₅.readWord (BitVec.ofNat 10 w) = im₂.readWord (BitVec.ofNat 10 w) := fun w hw h =>
    (hpr5 w hw h).trans (hpr3 w hw h)
  have hiter5 : im₅.readWord (BitVec.ofNat 10 890) = BitVec.ofNat 32 win :=
    (hpr05 890 (by decide +kernel) (by decide +kernel)).trans hiter
  have hk5 : (imemReadFe8 im₅ c0K).val = k := by
    rw [c0_readFe8_of_range (p := c0K) (by decide +kernel) (by decide +kernel)
      (fun j hj => hpr05 (c0K.toNat / 4 + j) (by change 960 + j < 1024; omega)
        (by change _ ∨ _ ∨ (896 ≤ 960 + j ∧ 960 + j < 968); omega)), hk]
  have htbl5 : ∀ i < 8, (imemReadFe8 im₅ (c0TblX i)).val = tblX i := fun i hi => by
    have hiT := c0_tblX_toNat hi
    rw [c0_readFe8_of_range (c0_stack_tblX hi).1.2.2 (c0_stack_tblX hi).2
      (fun j hj => hpr05 ((c0TblX i).toNat / 4 + j) (by omega) (by omega)), htbl i hi]
  let r₅ := SRegs.ofCore c₅
  have hc5 : r₅.toCore 0x01bc#32 = c₅ := by rw [← hpc5']; exact SRegs.toCore_ofCore hnt5 hnp5
  have hsp5' : r₅.sp = c0Sp := hsp5
  have hb5 := (coreObsIoExec_of_slBlock4S c0_tail_sl_parts.2.2.1 r₅ im₅ []
    (coreImemLoaded_of_imemMatchesImage 0 him5) (by
      simp only [SLBlock4PreS, c0B_01bc, Mini4PreS, SRegs.get, hsp5', isLocalWordAddr]
      decide +kernel)).1
  dsimp only [evalSLBlock4S, c0B_01bc, execMini4S, slBlockEndPc, SRegs.get, SRegs.set] at hb5
  rw [hsp5', show c0Sp + BitVec.setWidth 32 (8 : Int64).toBitVec = c0IterAddr by decide +kernel,
    show BitVec.extractLsb' 2 10 c0IterAddr = BitVec.ofNat 10 890 by decide +kernel, hiter5] at hb5
  refine (hb5.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc5.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₆ im₆ ⟨hc6, him6⟩ => ?_)
  subst hc6 him6
  by_cases hw0 : win = 0
  · subst hw0
    simp only [beq_self_eq_true, ↓reduceIte]
    have hbr := branchS_exec c0_tail_ctrl_parts.2.2.1 { r₅ with sp := c0Sp, a0 := 0#32 } im₆
      (coreImemLoaded_of_imemMatchesImage 0 him5) (taken := true) (nextPc := 0x01c6)
      (by dsimp only [SRegs.get]; decide +kernel) (by decide +kernel)
    refine hbr.conseq (fun _ _ h => h) fun c' im' ⟨hc', him'⟩ => ?_
    subst hc' him'
    exact ⟨him5, rfl, rfl, rfl, rfl, hsh5, fun h => absurd rfl h, hk5, htbl5, hx5, hsav5⟩
  · have hbeq : (win == 0) = false := beq_false_of_ne hw0
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte, hw0]
    have hntk : evalBrCond 0 (BitVec.ofNat 32 win) 0#32 = false := by
      simp only [evalBrCond, beq_eq_false_iff_ne]
      intro heq; have := congrArg BitVec.toNat heq; simp [BitVec.toNat_ofNat] at this; omega
    have hbr := branchS_exec c0_tail_ctrl_parts.2.2.1
      { r₅ with sp := c0Sp, a0 := BitVec.ofNat 32 win } im₆
      (coreImemLoaded_of_imemMatchesImage 0 him5) (taken := false) (nextPc := 0x01c0)
      hntk (by decide +kernel)
    refine hbr.trans (coreObsIoExec_pointwise fun c₇ im₇ ⟨hc7, him7⟩ => ?_)
    subst hc7 him7
    refine (c0_blk_01c0_gen (-1) bv32_neg1_i64 c0_tail_sl_parts.2.2.2.1 win ⟨by omega, hwin⟩
      { r₅ with sp := c0Sp, a0 := BitVec.ofNat 32 win } im₇ him5 rfl rfl).trans
      (coreObsIoExec_pointwise fun c₈ im₈ ⟨r₈, hc8, hsp8, him8Eq⟩ => ?_)
    subst hc8 him8Eq
    let im8 := im₇.writeWord (BitVec.ofNat 10 890) (BitVec.ofNat 32 (win - 1))
    have hag8 := c0_writeWord_agree im₇ 890 (BitVec.ofNat 32 (win - 1)) (by decide +kernel)
    have him8 : ImemMatchesImage im8 (imgOfCore 0) := c0_imem_preserve him5 hag8 (by decide +kernel)
    have hj := jal0S_exec c0_tail_ctrl_parts.2.2.2.1 r₈ im8
      (coreImemLoaded_of_imemMatchesImage 0 him8) (tgtPc := 0x01b4) bv32_neg16_i64
    refine hj.conseq (fun _ _ h => h) fun c' im' ⟨hc', him'⟩ => ?_
    subst hc' him'
    refine ⟨him8, rfl, rfl, rfl, hsp8,
      (hag8 888 (by decide +kernel) (.inl (by decide +kernel))).trans hsh5,
      fun _ => WordMem.readWord_writeWord_same .., ?_, fun i hi => ?_, ?_, ?_⟩
    · rw [c0_readFe8_of_agree hag8 (by decide +kernel) (by decide +kernel)
        (.inr (by decide +kernel)), hk5]
    · rw [c0_readFe8_of_agree hag8 (c0_stack_tblX hi).1.2.2 (c0_stack_tblX hi).2
        (.inr (by have := c0_tblX_toNat hi; omega)), htbl5 i hi]
    · rw [c0_readFe8_of_agree hag8 (by decide +kernel) (by decide +kernel)
        (.inr (by decide +kernel)), hx5]
    · rw [c0_readFe8_of_agree hag8 (by decide +kernel) (by decide +kernel)
        (.inr (by decide +kernel)), hsav5]

private theorem c0_win_loop_exec (k : Nat) (tblX tblY : Nat → Nat)
    (htX : ∀ i, tblX i < 2 ^ 256) (htY : ∀ i < 8, tblY i < p256) :
    ∀ (rem : Nat) (b : Fin 3) {c₀ : BioCoreState} {im₀ : Imem},
      1 ≤ rem → rem ≤ 64 →
      ImemMatchesImage im₀ (imgOfCore 0) →
      c₀.trapped = false → c₀.pendingWb = none → c₀.pc = 0x01b4#32 →
      c₀.regs.get .sp = c0Sp →
      im₀.readWord (BitVec.ofNat 10 888) = BitVec.ofNat 32 (bankSh b) →
      im₀.readWord (BitVec.ofNat 10 890) = BitVec.ofNat 32 (rem - 1) →
      (imemReadFe8 im₀ c0K).val = k →
      (∀ i < 8, (imemReadFe8 im₀ (c0TblX i)).val = tblX i) →
      (imemReadFe8 im₀ c0CurX).val = (ecdh4MainAcc k tblX tblY (64 - rem)).x →
      CoreObsIoExec 0 (c0WinLoopTrace k tblX tblY rem b)
        (fun c im => c = c₀ ∧ im = im₀)
        (fun c' im' =>
          let d4_0 := mkDbl4 k 0 tblX tblY (ecdh4MainAcc k tblX tblY 63)
          let m_0 := mkMadd d4_0.accOut d4_0.qx d4_0.qy d4_0.zeroQ
          ImemMatchesImage im' (imgOfCore 0) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
          c'.pc = 0x01c6#32 ∧ c'.regs.get .sp = c0Sp ∧
          im'.readWord (BitVec.ofNat 10 888) =
            BitVec.ofNat 32 (bankSh (Nat.iterate nextBank3 rem b)) ∧
          (imemReadFe8 im' c0CurX).val = m_0.accOut.x ∧
          (imemReadFe8 im' c0SavedX).val = d4_0.accOut.x)
  | 0, _, _, _, hge, _, _, _, _, _, _, _, _, _, _, _ => by omega
  | rem + 1, b, c₀, im₀, _, hle, him, hnt, hnp, hpc, hsp, hsh, hiter, hk, htbl, hx => by
    let d := 63 - rem
    let prev := ecdh4MainAcc k tblX tblY d
    have hdEq : 64 - (rem + 1) = d := by omega
    have hwinEq : 63 - d = rem := by omega
    have hacc := ecdh4MainAcc_lt k tblX tblY htX htY d
    have hstep : c0WinLoopTrace k tblX tblY (rem + 1) b =
        c0WinTrace b rem prev (mkDbl4 k rem tblX tblY prev)
          (mkMadd (mkDbl4 k rem tblX tblY prev).accOut (mkDbl4 k rem tblX tblY prev).qx
            (mkDbl4 k rem tblX tblY prev).qy (mkDbl4 k rem tblX tblY prev).zeroQ) (rem == 0) ++
        c0WinLoopTrace k tblX tblY rem (nextBank3 b) := by
      change c0WinTrace b (63 - (63 - rem)) prev (mkDbl4 k (63 - (63 - rem)) tblX tblY prev)
        (mkMadd (mkDbl4 k (63 - (63 - rem)) tblX tblY prev).accOut
          (mkDbl4 k (63 - (63 - rem)) tblX tblY prev).qx
          (mkDbl4 k (63 - (63 - rem)) tblX tblY prev).qy
          (mkDbl4 k (63 - (63 - rem)) tblX tblY prev).zeroQ) (rem == 0) ++
        c0WinLoopTrace k tblX tblY rem (nextBank3 b) = _
      rw [show 63 - (63 - rem) = rem by omega]
    rw [hstep]
    rw [hdEq] at hx
    refine (c0_win_iter_exec b rem k tblX tblY prev (by omega) hacc htX htY
      him hnt hnp hpc hsp hsh hiter hk htbl hx).trans
      (coreObsIoExec_pointwise fun c₁ im₁ ⟨him1, hnt1, hnp1, hpc1, hsp1, hsh1, hiter1,
        hk1, htbl1, hx1, hsav1⟩ => ?_)
    cases rem with
    | zero =>
      have hd63 : d = 63 := rfl
      refine CoreObsIoExec.nil fun c' im' ⟨hc', him'⟩ => ?_
      subst hc' him'
      exact ⟨him1, hnt1, hnp1, hpc1, hsp1, hsh1, hx1, hsav1⟩
    | succ rem' =>
      have hnz : rem' + 1 ≠ 0 := by omega
      simp only [hnz, ↓reduceIte] at hpc1
      have hiter1' := hiter1 hnz
      have hx1' : (imemReadFe8 im₁ c0CurX).val =
        (ecdh4MainAcc k tblX tblY (64 - (rem' + 1))).x := by
        have h64 : 64 - (rem' + 1) = d + 1 := by omega
        rw [h64]
        change (imemReadFe8 im₁ c0CurX).val =
          (let d4 := mkDbl4 k (63 - d) tblX tblY prev
           (mkMadd d4.accOut d4.qx d4.qy d4.zeroQ).accOut).x
        simpa only [hwinEq] using hx1
      refine (c0_win_loop_exec k tblX tblY htX htY (rem' + 1) (nextBank3 b) (by omega) (by omega)
        him1 hnt1 hnp1 hpc1 hsp1 hsh1 hiter1' hk1 htbl1 hx1').conseq (fun _ _ h => h)
        fun c' im' ⟨him', hnt', hnp', hpc', hsp', hsh', hx', hsav'⟩ => ?_
      have hiterN : Nat.iterate nextBank3 (rem' + 1) (nextBank3 b) =
          Nat.iterate nextBank3 (rem' + 2) b := by
        have hsucc : ∀ n : Nat, Nat.iterate nextBank3 n (nextBank3 b) =
            Nat.iterate nextBank3 (n + 1) b := fun n => by
          induction n with
          | zero => rfl
          | succ k ih =>
            change nextBank3 (Nat.iterate nextBank3 k (nextBank3 b)) =
              nextBank3 (Nat.iterate nextBank3 (k + 1) b)
            exact congrArg nextBank3 ih
        exact hsucc (rem' + 1)
      rw [hiterN] at hsh'
      exact ⟨him', hnt', hnp', hpc', hsp', hsh', hx', hsav'⟩

/-! ## 3. Stages 8–10 & Halt (`0x01c6..0x0210`) -/

private theorem c0_stage8_exec (M : Ecdh4Model)
    (hw0Acc : AccLt M.win0Dbl4.accOut)
    (hd1Eq : M.dbl1Step = mkDblStep M.win0Dbl4.accOut
      (ecdh4Mul (calcAPre M.win0Dbl4.accOut.x M.win0Dbl4.accOut.zsq).1
                (calcAPre M.win0Dbl4.accOut.x M.win0Dbl4.accOut.zsq).2) false)
    (hxfEq : M.xFin = if M.eqFlag then M.dbl1Step.xNew else M.win0Madd.accOut.x)
    {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 0)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = 0x01c6#32) (hsp : c₀.regs.get .sp = c0Sp)
    (hsh : im₀.readWord (BitVec.ofNat 10 888) = BitVec.ofNat 32 (bankSh 0))
    (hx : (imemReadFe8 im₀ c0CurX).val = M.win0Madd.accOut.x)
    (hsav : (imemReadFe8 im₀ c0SavedX).val = M.win0Dbl4.accOut.x) :
    let eqW : BitVec 32 := if M.eqFlag then 0xffffffff#32 else 0#32
    CoreObsIoExec 0
      ([(0x01c6#32, none, .fifoPop 1 eqW),
        (0x01c8#32, some (true, c0ZeroPAddr, 4), .pure),
        (0x01ca#32, none, .pure), (0x01cc#32, none, .pure), (0x01ce#32, none, .pure)] ++
       copy8Trace 0x0480 0x0cfc c0CurX c0Qx ++
       [(0x01d0#32, none, .pure), (0x01d2#32, none, .pure), (0x01d4#32, none, .pure)] ++
       copy8Trace 0x0480 0x0cfc c0SavedX c0CurX ++
       [(0x01d6#32, none, .pure)] ++ evAdvWaitATrace 0x0464 c0ShAddr 0 ++
       [(0x01d8#32, none, .pure), (0x01da#32, none, .pure), (0x01dc#32, none, .pure)] ++
       c0DblNTrace 1 false 0 M.win0Dbl4.accOut.x 0 0 false [M.dbl1Step] ++
       [(0x01de#32, some (false, c0ZeroPAddr, 4), .pure),
        (0x01e0#32, none, .pure), (0x01e4#32, none, .pure),
        (0x01e6#32, none, .pure), (0x01e8#32, none, .pure)] ++
       cmov8Trace 0x0486 0x0d0c c0CurX c0Qx ++
       [(0x01ea#32, none, .pure)] ++ evAdvWaitATrace 0x0464 c0ShAddr 0)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 0) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = 0x01ec#32 ∧ c'.regs.get .sp = c0Sp ∧
        im'.readWord (BitVec.ofNat 10 888) = BitVec.ofNat 32 (bankSh 1) ∧
        (imemReadFe8 im' c0CurX).val = M.xFin) := by
  dsimp only
  let eqW : BitVec 32 := if M.eqFlag then 0xffffffff#32 else 0#32
  let r₀ := SRegs.ofCore c₀
  have hc0 : r₀.toCore 0x01c6#32 = c₀ := by rw [← hpc]; exact SRegs.toCore_ofCore hnt hnp
  have hsp0 : r₀.sp = c0Sp := hsp
  have hstk16 : isCoreStackAddr 0 (c0Sp + BitVec.setWidth 32 (16 : Int64).toBitVec) := by
    unfold isCoreStackAddr coreStackBase c0Sp; decide +kernel
  have hb0 := (coreObsIoExec_of_slBlock4S c0_tail_sl_parts.2.2.2.2.1 r₀ im₀ [eqW]
    (coreImemLoaded_of_imemMatchesImage 0 him) (by
      simp only [SLBlock4PreS, c0B_01c6, Mini4PreS, execMini4S, SRegs.get, SRegs.set, hsp0]
      exact ⟨by simp, hstk16, trivial, trivial, trivial⟩)).1
  dsimp only [evalSLBlock4S, c0B_01c6, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb0
  rw [hsp0, show c0Sp + BitVec.setWidth 32 (16 : Int64).toBitVec = c0ZeroPAddr by decide +kernel,
    show BitVec.extractLsb' 2 10 c0ZeroPAddr = BitVec.ofNat 10 892 by decide +kernel,
    show c0Sp + BitVec.setWidth 32 (320 : Int64).toBitVec = c0CurX by decide +kernel,
    show c0Sp + BitVec.setWidth 32 (480 : Int64).toBitVec = c0Qx by decide +kernel] at hb0
  let im1 := im₀.writeWord (BitVec.ofNat 10 892) eqW
  have hag1 := c0_writeWord_agree im₀ 892 eqW (by decide +kernel)
  have him1 : ImemMatchesImage im1 (imgOfCore 0) := c0_imem_preserve him hag1 (by decide +kernel)
  simp only [List.cons_append, List.nil_append, List.append_assoc]
  refine (hb0.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc0.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨hc1, him1Eq⟩ => ?_)
  subst hc1 him1Eq
  refine (c0_call_copy8 c0_tail_ctrl_parts.2.2.2.2.1 (by decide +kernel) (by decide +kernel)
    (src := c0CurX) (dst := c0Qx) him1 rfl rfl rfl rfl rfl rfl
    ⟨c0_local_of_stack c0_stack_curX.1, c0_stack_curX.2⟩ c0_stack_qx (by decide +kernel)
    (.inl (by decide +kernel))).trans
    (coreObsIoExec_pointwise fun c₂ im₂ ⟨him2, hnt2, hnp2, hpc2, hsp2, hqx2, hag2⟩ => ?_)
  have hx1 : (imemReadFe8 im1 c0CurX).val = M.win0Madd.accOut.x := by
    rw [c0_readFe8_of_agree hag1 (by decide +kernel) (by decide +kernel) (.inr (by decide +kernel)),
      hx]
  rw [hx1] at hqx2
  let r₂ := SRegs.ofCore c₂
  have hc2 : r₂.toCore 0x01d0#32 = c₂ := by rw [← hpc2]; exact SRegs.toCore_ofCore hnt2 hnp2
  have hsp2' : r₂.sp = c0Sp := hsp2
  have hb2 := (coreObsIoExec_of_slBlock4S c0_tail_sl_parts.2.2.2.2.2.1 r₂ im₂ []
    (coreImemLoaded_of_imemMatchesImage 0 him2) (by simp [SLBlock4PreS, c0B_01d0, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c0B_01d0, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb2
  rw [hsp2', show c0Sp + BitVec.setWidth 32 (512 : Int64).toBitVec = c0SavedX by decide +kernel,
    show c0Sp + BitVec.setWidth 32 (320 : Int64).toBitVec = c0CurX by decide +kernel] at hb2
  refine (hb2.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc2.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₃ im₃ ⟨hc3, him3⟩ => ?_)
  subst hc3 him3
  refine (c0_call_copy8 c0_tail_ctrl_parts.2.2.2.2.2.1 (by decide +kernel) (by decide +kernel)
    (src := c0SavedX) (dst := c0CurX) him2 rfl rfl rfl rfl rfl rfl
    ⟨c0_local_of_stack c0_stack_savedX.1, c0_stack_savedX.2⟩ c0_stack_curX (by decide +kernel)
    (.inr (by decide +kernel))).trans
    (coreObsIoExec_pointwise fun c₄ im₄ ⟨him4, hnt4, hnp4, hpc4, hsp4, hx4, hag4⟩ => ?_)
  have hsav2 : (imemReadFe8 im₃ c0SavedX).val = M.win0Dbl4.accOut.x := by
    rw [c0_readFe8_of_agree hag2 (by decide +kernel) (by decide +kernel) (.inr (by decide +kernel)),
      c0_readFe8_of_agree hag1 (by decide +kernel) (by decide +kernel) (.inr (by decide +kernel)),
        hsav]
  rw [hsav2] at hx4
  have hsh4 : im₄.readWord (BitVec.ofNat 10 888) = BitVec.ofNat 32 (bankSh 0) := by
    rw [hag4 888 (by decide +kernel) (.inl (by decide +kernel)),
      hag2 888 (by decide +kernel) (.inl (by decide +kernel)),
      hag1 888 (by decide +kernel) (.inl (by decide +kernel)), hsh]
  refine (c0_call_evAdv c0_tail_ctrl_parts.2.2.2.2.2.2.1 (by decide +kernel) (by decide +kernel) 0
    him4 hnt4 hnp4 hpc4 hsp4 hsh4).trans
    (coreObsIoExec_pointwise fun c₅ im₅ ⟨him5, hnt5, hnp5, hpc5, hsp5, hsh5, hag5⟩ => ?_)
  let r₅ := SRegs.ofCore c₅
  have hc5 : r₅.toCore 0x01d8#32 = c₅ := by rw [← hpc5]; exact SRegs.toCore_ofCore hnt5 hnp5
  have hsp5' : r₅.sp = c0Sp := hsp5
  have hb5 := (coreObsIoExec_of_slBlock4S c0_tail_sl_parts.2.2.2.2.2.2.1 r₅ im₅ []
    (coreImemLoaded_of_imemMatchesImage 0 him5) (by simp [SLBlock4PreS, c0B_01d8, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c0B_01d8, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb5
  rw [show 0#32 + BitVec.setWidth 32 (1 : Int64).toBitVec = 1#32 by decide +kernel,
    show 0#32 + BitVec.setWidth 32 (0 : Int64).toBitVec = 0#32 by decide +kernel] at hb5
  refine (hb5.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc5.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₆ im₆ ⟨hc6, him6⟩ => ?_)
  subst hc6 him6
  refine (jalRaS_exec c0_tail_ctrl_parts.2.2.2.2.2.2.2.1 { r₅ with a0 := 1#32, a1 := 0#32 } im₆
    (coreImemLoaded_of_imemMatchesImage 0 him5) (tgtPc :=
      0x0214) (by decide +kernel) (by decide +kernel)).trans
    (coreObsIoExec_pointwise fun c₇ im₇ ⟨hc7, him7⟩ => ?_)
  subst hc7 him7
  have hx5 : (imemReadFe8 im₇ c0CurX).val = M.win0Dbl4.accOut.x := by
    rw [c0_readFe8_of_agree hag5 (by decide +kernel) (by decide +kernel) (.inr (by decide +kernel)),
      hx4]
  rw [hd1Eq]
  refine (c0_do_dbl1_exec 1 M.win0Dbl4.accOut
    (ecdh4Mul (calcAPre M.win0Dbl4.accOut.x M.win0Dbl4.accOut.zsq).1
              (calcAPre M.win0Dbl4.accOut.x M.win0Dbl4.accOut.zsq).2)
    hw0Acc (ecdh4Mul_lt _ _) 0x01de#32 him5 rfl rfl rfl (by exact hsp5') rfl rfl rfl hsh5 hx5).trans
    (coreObsIoExec_pointwise fun c₈ im₈ ⟨him8, hnt8, hnp8, hpc8, hsp8, hsh8, hx8, hpr8⟩ => ?_)
  have hpc8' : c₈.pc = 0x01de#32 := by rw [hpc8]; decide +kernel
  have heq8 : im₈.readWord (BitVec.ofNat 10 892) = eqW := by
    rw [hpr8 892 (by decide +kernel) (by decide +kernel),
      hag5 892 (by decide +kernel) (.inr (by decide +kernel)),
      hag4 892 (by decide +kernel) (.inl (by decide +kernel)),
        hag2 892 (by decide +kernel) (.inl (by decide +kernel))]
    exact WordMem.readWord_writeWord_same ..
  have hqx8 : (imemReadFe8 im₈ c0Qx).val = M.win0Madd.accOut.x := by
    rw [c0_readFe8_of_range (p := c0Qx) (by decide +kernel) (by decide +kernel)
        (fun j hj => hpr8 (c0Qx.toNat / 4 + j) (by change 1008 + j < 1024; omega)
          (by change _ ∨ _ ∨ _ ∨ _ ∨ (1008 ≤ 1008 + j ∧ 1008 + j < 1016); omega)),
      c0_readFe8_of_agree hag5 (by decide +kernel) (by decide +kernel) (.inr (by decide +kernel)),
      c0_readFe8_of_agree hag4 (by decide +kernel) (by decide +kernel) (.inr (by decide +kernel)),
        hqx2]
  refine (c0_blk_01de_gen (-1) bv32_neg1_i64 c0_tail_sl_parts.2.2.2.2.2.2.2.1 eqW
    him8 hnt8 hnp8 hpc8' hsp8 heq8).trans
    (coreObsIoExec_pointwise fun c₉ im₉ ⟨him9, hnt9, hnp9, hpc9, hsp9, ha09, ha19, ht09⟩ => ?_)
  subst him9
  have hnotMask : eqW ^^^ 0xffffffff#32 = 0#32 ∨ eqW ^^^ 0xffffffff#32 = 0xffffffff#32 := by
    dsimp only [eqW]; cases M.eqFlag <;> decide +kernel
  refine (c0_call_cmov8 c0_tail_ctrl_parts.2.2.2.2.2.2.2.2.1 (by decide +kernel) (by decide +kernel)
    (dst := c0CurX) (src := c0Qx) (mask := eqW ^^^ 0xffffffff#32)
    him8 hnt9 hnp9 hpc9 hsp9 ha09 ha19 ht09 hnotMask c0_stack_curX (by decide +kernel)
    ⟨c0_local_of_stack c0_stack_qx.1, c0_stack_qx.2⟩ (.inl (by decide +kernel))).trans
    (coreObsIoExec_pointwise fun c10 im10 ⟨him10, hnt10, hnp10, hpc10, hsp10, _, hx10, hag10⟩ => ?_)
  have hxFin : (imemReadFe8 im10 c0CurX).val = M.xFin := by
    rw [hx10, hx8, hqx8, hxfEq, hd1Eq]
    exact c0_cmov_not_eq M.eqFlag _ _
  have hsh10 : im10.readWord (BitVec.ofNat 10 888) = BitVec.ofNat 32 (bankSh 0) :=
    (hag10 888 (by decide +kernel) (.inl (by decide +kernel))).trans hsh8
  refine (c0_call_evAdv c0_tail_ctrl_parts.2.2.2.2.2.2.2.2.2.1 (by decide +kernel)
    (by decide +kernel) 0
    him10 hnt10 hnp10 hpc10 hsp10 hsh10).conseq (fun _ _ h => h)
    fun c' im' ⟨him', hnt', hnp', hpc', hsp', hsh', hag'⟩ => ?_
  refine ⟨him', hnt', hnp', hpc', hsp', hsh', ?_⟩
  rw [c0_readFe8_of_agree hag' (by decide +kernel) (by decide +kernel) (.inr (by decide +kernel)),
    hxFin]

private theorem c0_stage10_halt_exec (M : Ecdh4Model)
    (hd2Lt : M.d2 < 2 ^ 256) (hshRawEq : M.sharedRaw = ecdh4Mul M.xFin M.d2)
    {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 0)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = 0x01ec#32) (hsp : c₀.regs.get .sp = c0Sp)
    (hsh : im₀.readWord (BitVec.ofNat 10 888) = BitVec.ofNat 32 (bankSh 1))
    (hxFin : (imemReadFe8 im₀ c0CurX).val = M.xFin) :
    CoreObsIoExec 0
      ([(0x01ec#32, none, .pure), (0x01ee#32, none, .pure)] ++
       evWaitTrace 0x0458 c0ShAddr (4#32 <<< 7) ++
       [(0x01f0#32, none, .pure), (0x01f2#32, none, .pure)] ++
       pop8Trace 0x041c 1 c0T0 (w8OfNat M.d2) ++
       [(0x01f4#32, none, .pure), (0x01f6#32, none, .pure), (0x01f8#32, none, .pure),
        (0x01fa#32, none, .pure)] ++
       c0Mul2Trace c0CurX c0CurX c0T0 0x01fe#32 M.xFin M.d2 ++
       [(0x01fe#32, none, .pure), (0x0200#32, none, .pure)] ++
       push8Trace 0x03f4 2 c0CurX (w8OfNat M.sharedRaw) ++
       [(0x0202#32, none, .fifoPop 1 0#32),
        (0x0204#32, none, .readClk),
        (0x0206#32, some (false, c0TstartAddr, 4), .pure),
        (0x0208#32, none, .pure), (0x020a#32, none, .pure), (0x020c#32, none, .pure),
        (0x020e#32, none, .fifoPushAny 3),
        (0x0210#32, none, .halt)])
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' => CoreEndState 0 c' im' ∧ ImemMatchesImage im' (imgOfCore 0)) := by
  let r₀ := SRegs.ofCore c₀
  have hc0 : r₀.toCore 0x01ec#32 = c₀ := by rw [← hpc]; exact SRegs.toCore_ofCore hnt hnp
  have hb0 := (coreObsIoExec_of_slBlock4S c0_tail_sl_parts.2.2.2.2.2.2.2.2.1 r₀ im₀ []
    (coreImemLoaded_of_imemMatchesImage 0 him) (by simp [SLBlock4PreS, c0B_01ec, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c0B_01ec, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb0
  rw [show 0#32 + BitVec.setWidth 32 (4 : Int64).toBitVec = 4#32 by decide +kernel] at hb0
  simp only [List.cons_append, List.nil_append, List.append_assoc]
  refine (hb0.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc0.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨hc1, him1⟩ => ?_)
  subst hc1 him1
  refine (c0_call_evWait c0_tail_ctrl_parts.2.2.2.2.2.2.2.2.2.2.1 (by decide +kernel)
    (by decide +kernel)
    4#32 1 (c0_ev_nz 4#32 1 (.inl rfl)) him rfl rfl rfl (by exact hsp) rfl hsh).trans
    (coreObsIoExec_pointwise fun c₂ im₂ ⟨him2Eq, him2, hnt2, hnp2, hpc2, hsp2⟩ => ?_)
  subst him2Eq
  let r₂ := SRegs.ofCore c₂
  have hc2 : r₂.toCore 0x01f0#32 = c₂ := by rw [← hpc2]; exact SRegs.toCore_ofCore hnt2 hnp2
  have hsp2' : r₂.sp = c0Sp := hsp2
  have hb2 := (coreObsIoExec_of_slBlock4S c0_tail_sl_parts.2.2.2.2.2.2.2.2.2.1 r₂ im₂ []
    (coreImemLoaded_of_imemMatchesImage 0 him2) (by simp [SLBlock4PreS, c0B_01f0, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c0B_01f0, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb2
  rw [hsp2', show c0Sp + BitVec.setWidth 32 (384 : Int64).toBitVec = c0T0 by decide +kernel] at hb2
  refine (hb2.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc2.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₃ im₃ ⟨hc3, him3⟩ => ?_)
  subst hc3 him3
  refine (c0_call_pop8 c0_pop8_f1_cert c0_tail_ctrl_parts.2.2.2.2.2.2.2.2.2.2.2.1
    (by decide +kernel) (by decide +kernel) (ptr := c0T0) (ws := w8OfNat M.d2)
    him2 rfl rfl rfl rfl rfl (w8_len M.d2) c0_stack_t0 (by decide +kernel)).trans
    (coreObsIoExec_pointwise fun c₄ im₄ ⟨him4, hnt4, hnp4, hpc4, hsp4, hd2W, hag4⟩ => ?_)
  have hd2_4 : (imemReadFe8 im₄ c0T0).val = M.d2 := c0_readFe8_of_words hd2W hd2Lt
  have hx4 : (imemReadFe8 im₄ c0CurX).val = M.xFin := by
    rw [c0_readFe8_of_agree hag4 (by decide +kernel) (by decide +kernel) (.inl (by decide +kernel)),
      hxFin]
  let r₄ := SRegs.ofCore c₄
  have hc4 : r₄.toCore 0x01f4#32 = c₄ := by rw [← hpc4]; exact SRegs.toCore_ofCore hnt4 hnp4
  have hsp4' : r₄.sp = c0Sp := hsp4
  have hb4 := (coreObsIoExec_of_slBlock4S c0_tail_sl_parts.2.2.2.2.2.2.2.2.2.2.1 r₄ im₄ []
    (coreImemLoaded_of_imemMatchesImage 0 him4) (by simp [SLBlock4PreS, c0B_01f4, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c0B_01f4, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb4
  rw [hsp4', show c0Sp + BitVec.setWidth 32 (320 : Int64).toBitVec = c0CurX by decide +kernel,
    show c0Sp + BitVec.setWidth 32 (384 : Int64).toBitVec = c0T0 by decide +kernel] at hb4
  refine (hb4.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc4.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₅ im₅ ⟨hc5, him5⟩ => ?_)
  subst hc5 him5
  refine (c0_call_feMul2 c0_tail_ctrl_parts.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide +kernel)
    (by decide +kernel)
    (outPtr := c0CurX) (aPtr := c0CurX) (bPtr := c0T0)
    him4 rfl rfl rfl rfl rfl rfl rfl hx4 hd2_4 c0_stack_curX (by decide +kernel)
    ⟨c0_local_of_stack c0_stack_curX.1, c0_stack_curX.2⟩
    ⟨c0_local_of_stack c0_stack_t0.1,
      c0_stack_t0.2⟩ (.inr (by decide +kernel)) (.inr (by decide +kernel))).trans
    (coreObsIoExec_pointwise fun c₆ im₆ ⟨him6, hnt6, hnp6, hpc6, hsp6, hsh6, _⟩ => ?_)
  rw [← hshRawEq] at hsh6
  let r₆ := SRegs.ofCore c₆
  have hc6 : r₆.toCore 0x01fe#32 = c₆ := by rw [← hpc6]; exact SRegs.toCore_ofCore hnt6 hnp6
  have hsp6' : r₆.sp = c0Sp := hsp6
  have hb6 := (coreObsIoExec_of_slBlock4S c0_tail_sl_parts.2.2.2.2.2.2.2.2.2.2.2.1 r₆ im₆ []
    (coreImemLoaded_of_imemMatchesImage 0 him6) (by simp [SLBlock4PreS, c0B_01fe, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c0B_01fe, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb6
  rw [hsp6', show c0Sp + BitVec.setWidth 32 (320 : Int64).toBitVec =
    c0CurX by decide +kernel] at hb6
  refine (hb6.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc6.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₇ im₇ ⟨hc7, him7⟩ => ?_)
  subst hc7 him7
  have hshW : imemReadWords im₇ c0CurX 8 = w8OfNat M.sharedRaw := by
    have hlt : M.sharedRaw < 2 ^ 256 := hshRawEq ▸ ecdh4Mul_lt _ _
    rw [← imemReadFe8_toList, fe8_eq_of_val_eq (hsh6.trans (fe8OfNat_val M.sharedRaw hlt).symm),
      fe8OfNat_toList]
  refine (c0_call_push8 c0_push8_f2_cert c0_tail_ctrl_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (by decide +kernel) (by decide +kernel) (ptr := c0CurX) him6 rfl rfl rfl rfl rfl hshW
    ⟨c0_local_of_stack c0_stack_curX.1, c0_stack_curX.2⟩).trans
    (coreObsIoExec_pointwise fun c₈ im₈ ⟨him8Eq, him8, hnt8, hnp8, hpc8, hsp8⟩ => ?_)
  subst him8Eq
  let r₈ := SRegs.ofCore c₈
  have hc8 : r₈.toCore 0x0202#32 = c₈ := by rw [← hpc8]; exact SRegs.toCore_ofCore hnt8 hnp8
  have hb8 := (coreObsIoExec_of_slBlock4S c0_tail_sl_parts.2.2.2.2.2.2.2.2.2.2.2.2.1 r₈ im₈ [0#32]
    (coreImemLoaded_of_imemMatchesImage 0 him8) (by simp [SLBlock4PreS, c0B_0202, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c0B_0202, execMini4S, slBlockEndPc, SRegs.get, SRegs.set] at hb8
  refine (hb8.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc8.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₉ im₉ ⟨hc9, him9⟩ => ?_)
  subst hc9 him9
  have hclk : CoreObsIoExec 0 [(0x0204#32, none, .readClk)]
      (fun c im => c = { r₈ with a3 := 0#32 }.toCore 0x0204#32 ∧ im = im₉)
      (fun c im => ∃ tE : BitVec 32,
        c = { r₈ with a3 := 0#32, a0 := tE }.toCore 0x0206#32 ∧ im = im₉) := by
    refine coreObsIoExec_readClk c0_tail_ctrl_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2 ?_
    intro c im ⟨hc, himEq⟩
    subst hc himEq
    refine ⟨coreImemLoaded_of_imemMatchesImage 0 him8, rfl, rfl, rfl, fun v => ⟨v, ?_, rfl⟩⟩
    have hpc' : (0x0204#32 + 2#32) &&& ~~~1#32 = 0x0206#32 := by decide +kernel
    rw [hpc']; rfl
  refine hclk.trans (coreObsIoExec_pointwise fun c10 im10 ⟨tE, hc10, him10⟩ => ?_)
  subst hc10 him10
  have hsp8' : r₈.sp = c0Sp := hsp8
  have hb10 := (coreObsIoExec_of_slBlock4S c0_tail_sl_parts.2.2.2.2.2.2.2.2.2.2.2.2.2
    { r₈ with a3 := 0#32, a0 := tE } im10 [] (coreImemLoaded_of_imemMatchesImage 0 him8) (by
      simp only [SLBlock4PreS, c0B_0206, Mini4PreS, SRegs.get, hsp8', isLocalWordAddr]
      decide +kernel)).1
  dsimp only [evalSLBlock4S, c0B_0206, execMini4S, slBlockEndPc, evalImmOp4, evalBinOp4,
    SRegs.get, SRegs.set] at hb10
  rw [hsp8', show c0Sp + BitVec.setWidth 32 (4 : Int64).toBitVec =
    c0TstartAddr by decide +kernel] at hb10
  have hb10' := coreObsIoExec_weaken_last_pushAny (pre :=
    [(0x0206#32, some (false, c0TstartAddr, 4), .pure),
     (0x0208#32, none, .pure), (0x020a#32, none, .pure), (0x020c#32, none, .pure)]) hb10
  simp only [List.cons_append, List.nil_append] at hb10'
  refine (hb10'.conseq (fun c im ⟨hc, hi⟩ => ⟨by rw [hc, hsp8'], hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c11 im11 ⟨hc11, him11⟩ => ?_)
  subst hc11 him11
  refine coreObsIoExec_halt ?_
  intro c im ⟨hc, himEq⟩
  subst hc himEq
  exact ⟨coreImemLoaded_of_imemMatchesImage 0 him8, rfl, rfl, rfl,
    ⟨coreEndState_of_halt rfl rfl, him8⟩⟩

/-! ## 4. Full-Program Composition (`core0_full_exec`) -/

private theorem flatten_split_c0_exec
    (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16
     a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32
     a33 a34 a35 a36 a37 a38 a39 a40 a41 a42 a43 a44 a45 a46
     z0 z1 z2 z3 z4 z5 z6 z7 z8
     b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11
     w0 w1
     t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12
     e1 e2 e3 e4 e5 e6 e7 e8 e9 : List CoreStepSpec) :
    [a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16,
     a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32,
     a33, a34, a35, a36, a37, a38, a39, a40, a41, a42, a43, a44, a45, a46,
     z0, z1, z2, z3, z4, z5, z6, z7, z8,
     b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11,
     w0, w1,
     t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12,
     e1, e2, e3, e4, e5, e6, e7, e8, e9].flatten =
    [a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16,
     a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32,
     a33, a34, a35, a36, a37, a38, a39, a40, a41, a42, a43, a44, a45, a46].flatten ++
    ((z0 ++ z1 ++ z2 ++ z3 ++ z4 ++ z5 ++ z6 ++ z7 ++ z8) ++
     ((b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11) ++
      (w0 ++ (w1 ++
       ((t1 ++ t2 ++ t3 ++ t4 ++ t5 ++ t6 ++ t7 ++ t8 ++ t9 ++ t10 ++ t11 ++ t12) ++
        (e1 ++ e2 ++ e3 ++ e4 ++ e5 ++ e6 ++ e7 ++ e8 ++ e9)))))) := by
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]

private theorem mkEcdh4ModelAux_elim_c0 (dMain k px py : Nat) (P : Ecdh4Model → Prop)
    (h : ∀ (M : Ecdh4Model),
      M.st1 = mkStage1 px py →
      M.st2 = mkStage2 M.st1 →
      M.fwd6 = ecdh4FwdRun M.st1 M.st2 6 →
      M.sg1 = mkSgRun M.fwd6.zCur constE0Mont →
      M.bwd7 = ecdh4BwdRun M.fwd6 M.sg1.dOut 7 →
      M.win64 = mkWin64Acc k M.bwd7.tblX M.bwd7.tblY →
      M.win0Dbl4 = mkDbl4 k 0 M.bwd7.tblX M.bwd7.tblY
        (ecdh4MainAcc k M.bwd7.tblX M.bwd7.tblY dMain) →
      M.win0Madd = mkMadd M.win0Dbl4.accOut M.win0Dbl4.qx M.win0Dbl4.qy M.win0Dbl4.zeroQ →
      M.dbl1Step = mkDblStep M.win0Dbl4.accOut
        (ecdh4Mul (calcAPre M.win0Dbl4.accOut.x M.win0Dbl4.accOut.zsq).1
                  (calcAPre M.win0Dbl4.accOut.x M.win0Dbl4.accOut.zsq).2) false →
      M.xFin = (if M.eqFlag then M.dbl1Step.xNew else M.win0Madd.accOut.x) →
      M.d2 = ecdh4Sqr M.sg2.dOut →
      M.sharedRaw = ecdh4Mul M.xFin M.d2 →
      P M) :
    P (mkEcdh4ModelAux dMain k px py) := by
  unfold mkEcdh4ModelAux
  exact h _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-- **Core 0 Full-Program Execution Theorem (`core0_full_exec`):**
For every valid NIST P-256 ECDH input `inp`, Core 0 executes `core0FullTrace inp` from
`initCoreState` and halts cleanly in `CoreEndState 0` (`pc = 0x0210#32`, `trapped = true`). -/
theorem core0_full_exec (inp : P256Ecdh4Input) (hV : P256Ecdh4ValidInput inp) :
    CoreObsIoExec 0 (core0FullTrace inp)
      (fun c im => ImemMatchesImage im (imgOfCore 0) ∧ c.trapped = false ∧
        c.pendingWb = none ∧ c.pc = 0#32)
      (fun c im => CoreEndState 0 c im ∧ ImemMatchesImage im (imgOfCore 0)) := by
  have hkLt : ecdh4WordsVal inp.1 < 2 ^ 256 := by
    have := ecdh4WordsVal_lt inp.1; rwa [hV.1] at this
  have hpxLt : ecdh4WordsVal inp.2.1 < 2 ^ 256 := by
    have := ecdh4WordsVal_lt inp.2.1; rwa [hV.2.1] at this
  have hpyLt : ecdh4WordsVal inp.2.2 < 2 ^ 256 := by
    have := ecdh4WordsVal_lt inp.2.2; rwa [hV.2.2.1] at this
  have htr : core0FullTrace inp =
      core0FullTraceOf (ecdh4WordsVal inp.1) (ecdh4WordsVal inp.2.1) (ecdh4WordsVal inp.2.2)
        (mkEcdh4ModelAux 63 (ecdh4WordsVal inp.1) (ecdh4WordsVal inp.2.1)
          (ecdh4WordsVal inp.2.2)) := rfl
  rw [htr]
  apply mkEcdh4ModelAux_elim_c0 63 (ecdh4WordsVal inp.1) (ecdh4WordsVal inp.2.1)
    (ecdh4WordsVal inp.2.2)
    (fun M => CoreObsIoExec 0
      (core0FullTraceOf (ecdh4WordsVal inp.1) (ecdh4WordsVal inp.2.1) (ecdh4WordsVal inp.2.2) M)
      (fun c im => ImemMatchesImage im (imgOfCore 0) ∧ c.trapped = false ∧
        c.pendingWb = none ∧ c.pc = 0#32)
      (fun c im => CoreEndState 0 c im ∧ ImemMatchesImage im (imgOfCore 0)))
  intro M hs1Eq hs2Eq hfwd6Eq hsg1Eq hbwd7Eq hw64Eq hw0Eq hwm0Eq hd1Eq hxfEq hd2Eq hshRawEq
  let k := ecdh4WordsVal inp.1
  let px := ecdh4WordsVal inp.2.1
  let py := ecdh4WordsVal inp.2.2
  have hs1Lt : M.st1.pxM < 2 ^ 256 ∧ M.st1.pyM < 2 ^ 256 ∧
      M.st1.y2M < 2 ^ 256 ∧ M.st1.tblY0 < 2 ^ 256 := by
    rw [hs1Eq]; exact ⟨ecdh4Mul_lt _ _, ecdh4Mul_lt _ _, ecdh4Add_lt _ _, ecdh4Freeze_lt_pow _⟩
  have hs2Lt : M.st2.x1p < 2 ^ 256 ∧ M.st2.y1p < 2 ^ 256 ∧
      M.st2.x2Out < 2 ^ 256 ∧ M.st2.y2p < 2 ^ 256 := by
    rw [hs2Eq]; exact ⟨ecdh4Mul_lt _ _, ecdh4Sqr_lt _, ecdh4Sub_lt _ _, ecdh4Sub_lt _ _⟩
  have hfwd6Lt := hfwd6Eq ▸ ecdh4FwdRun_lt M.st1 M.st2 hs1Lt hs2Lt 6
  have hinv8Lt : M.sg1.dOut < 2 ^ 256 := by rw [hsg1Eq]; exact mkSgRun_dOut_lt _ _
  have hbwd7Lt := hbwd7Eq ▸ ecdh4BwdRun_lt M.fwd6 M.sg1.dOut hinv8Lt hfwd6Lt.2.2.2.2.2.1
    hfwd6Lt.2.2.2.2.2.2.1 7
  have htY0 : M.st1.tblY0 < p256 := by rw [hs1Eq]; exact ecdh4Freeze_lt _
  have hfwdTblY0 : M.fwd6.tblY 0 < p256 := by
    have hkeep : ∀ d, (ecdh4FwdRun M.st1 M.st2 d).tblY 0 = M.st1.tblY0 := by
      intro d; induction d with | zero => rfl | succ _ ih => exact ih
    rw [hfwd6Eq, hkeep 6]; exact htY0
  have htY : ∀ i < 8, M.bwd7.tblY i < p256 := fun i hi =>
    hbwd7Eq ▸ ecdh4BwdRun_tblY_lt_p256 M.fwd6 M.sg1.dOut hfwdTblY0 7 (Nat.le_refl 7) i
      (if h0 : i = 0 then .inl h0 else .inr ⟨by omega, hi⟩)
  have hw0Acc : AccLt M.win0Dbl4.accOut := by
    rw [hw0Eq]
    exact (mkDbl4_lt k 0 M.bwd7.tblX M.bwd7.tblY
      (ecdh4MainAcc k M.bwd7.tblX M.bwd7.tblY 63) hbwd7Lt.2.1 htY).2.2.2
  have hd2Lt : M.d2 < 2 ^ 256 := hd2Eq ▸ ecdh4Sqr_lt _
  refine coreObsIoExec_pointwise fun c₀ im₀ ⟨him0, hnt0, hnp0, hpc0⟩ => ?_
  unfold core0FullTraceOf
  dsimp only
  rw [flatten_split_c0_exec
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    _ _ _ _ _ _ _ _ _
    _ _ _ _ _ _ _ _ _ _ _ _
    _ _
    _ _ _ _ _ _ _ _ _ _ _ _
    _ _ _ _ _ _ _ _ _]
  rw [hs2Eq, hs1Eq]
  refine (c0_stages1to2_exec k px py hkLt hpxLt hpyLt him0 hnt0 hnp0 hpc0).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨him1, hnt1, hnp1, hpc1, hsp1, hsh1, hk1, hx1, ha1,
      htx0_1, htx1_1⟩ => ?_)
  rw [← hs1Eq] at hx1 ha1 htx0_1 htx1_1 ⊢
  rw [← hs2Eq] at hx1 ha1 htx1_1 ⊢
  refine (c0_stages3to4_exec M.st1 M.st2 k hs1Lt hs2Lt him1 hnt1 hnp1 hpc1 hsp1 hsh1 hk1 hx1 ha1
    htx0_1 htx1_1).trans
    (coreObsIoExec_pointwise fun c₂ im₂ ⟨him2, hnt2, hnp2, hpc2, hsp2, hsh2, hk2, htbl2⟩ => ?_)
  rw [← hfwd6Eq] at htbl2
  refine (c0_stages5to6_exec M.fwd6 M.sg1.dOut k hinv8Lt hfwd6Lt.2.2.2.2.2.1
    hfwd6Lt.2.2.2.2.2.2.1 him2 hnt2 hnp2 hpc2 hsp2 hsh2 hk2 htbl2).trans
    (coreObsIoExec_pointwise fun c₃ im₃ ⟨him3, hnt3, hnp3, hpc3, hsp3, hsh3, hk3, hx3,
      htbl3⟩ => ?_)
  rw [← hbwd7Eq] at hx3 htbl3
  let r₃ := SRegs.ofCore c₃
  have hc3 : r₃.toCore 0x01ae#32 = c₃ := by rw [← hpc3]; exact SRegs.toCore_ofCore hnt3 hnp3
  have hsp3' : r₃.sp = c0Sp := hsp3
  have hb3 := (coreObsIoExec_of_slBlock4S c0_tail_sl_parts.1 r₃ im₃ []
    (coreImemLoaded_of_imemMatchesImage 0 him3) (by
      simp only [SLBlock4PreS, c0B_01ae, Mini4PreS, execMini4S, SRegs.get, SRegs.set,
        isCoreStackAddr, coreStackBase, hsp3']
      decide +kernel)).1
  dsimp only [evalSLBlock4S, c0B_01ae, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb3
  rw [hsp3', show 0#32 + BitVec.setWidth 32 (63 : Int64).toBitVec = 63#32 by decide +kernel,
    show c0Sp + BitVec.setWidth 32 (8 : Int64).toBitVec = c0IterAddr by decide +kernel,
    show BitVec.extractLsb' 2 10 c0IterAddr = BitVec.ofNat 10 890 by decide +kernel] at hb3
  let im4 := im₃.writeWord (BitVec.ofNat 10 890) 63#32
  have hag4 := c0_writeWord_agree im₃ 890 63#32 (by decide +kernel)
  have him4 : ImemMatchesImage im4 (imgOfCore 0) := c0_imem_preserve him3 hag4 (by decide +kernel)
  refine (hb3.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc3.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₄ im₄ ⟨hc4, him4Eq⟩ => ?_)
  subst hc4 him4Eq
  have hsh4 : im4.readWord (BitVec.ofNat 10 888) = BitVec.ofNat 32 (bankSh 2) :=
    (hag4 888 (by decide +kernel) (.inl (by decide +kernel))).trans hsh3
  have hiter4 : im4.readWord (BitVec.ofNat 10 890) = 63#32 := WordMem.readWord_writeWord_same ..
  have hk4 : (imemReadFe8 im4 c0K).val = k := by
    rw [c0_readFe8_of_agree hag4 (by decide +kernel) (by decide +kernel) (.inr (by decide +kernel)),
      hk3]
  have htbl4 : ∀ i < 8, (imemReadFe8 im4 (c0TblX i)).val = M.bwd7.tblX i := fun i hi => by
    rw [c0_readFe8_of_agree hag4 (c0_stack_tblX hi).1.2.2 (c0_stack_tblX hi).2
      (.inr (by have := c0_tblX_toNat hi; omega)), htbl3 i hi]
  have hx4 : (imemReadFe8 im4 c0CurX).val = (ecdh4MainAcc k M.bwd7.tblX M.bwd7.tblY 0).x := by
    rw [c0_readFe8_of_agree hag4 (by decide +kernel) (by decide +kernel) (.inr (by decide +kernel)),
      hx3]
    rfl
  refine (c0_win_loop_exec k M.bwd7.tblX M.bwd7.tblY hbwd7Lt.2.1 htY 64 2 (by decide +kernel)
    (by decide +kernel)
    him4 rfl rfl rfl rfl hsh4 hiter4 hk4 htbl4 hx4).trans
    (coreObsIoExec_pointwise fun c₅ im₅ ⟨him5, hnt5, hnp5, hpc5, hsp5, hsh5, hx5, hsav5⟩ => ?_)
  have hb64 : Nat.iterate nextBank3 64 2 = 0 := rfl
  rw [hb64] at hsh5
  rw [← hw0Eq] at hx5 hsav5
  rw [← hwm0Eq] at hx5
  refine (c0_stage8_exec M hw0Acc hd1Eq hxfEq him5 hnt5 hnp5 hpc5 hsp5 hsh5 hx5 hsav5).trans
    (coreObsIoExec_pointwise fun c₆ im₆ ⟨him6, hnt6, hnp6, hpc6, hsp6, hsh6, hx6⟩ => ?_)
  exact c0_stage10_halt_exec M hd2Lt hshRawEq him6 hnt6 hnp6 hpc6 hsp6 hsh6 hx6

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio
