/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.Core1PreDriver
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.Core1DblMadd
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.StripKit

/-!
# Core 1 Full Firmware Driver Verification (`Ecdh4Bio.Core1Driver`)

Completes end-to-end `CoreObsIoExec 1` verification of `p256_ecdh_4core_c1`:
1. `c1_win_loop_exec`: Stage 7 64-window main loop (`0x013c..0x014c`).
2. `c1_stages8to10_exec`: Stage 8 `R == Q` check + 1× dbl + Stage 9 SafeGCD #2 + Stage 10 `m2h`
   through park at `0x0176` (`CoreEndState 1`).
3. `core1_full_exec`: full `_start` (`0x0000`) to park (`0x0176`) theorem matching `core1FullTrace`.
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

private theorem sregs_sp_ofCore (c : BioCoreState) : (SRegs.ofCore c).sp = c.regs.get .sp := rfl

private theorem sl_step {pc n : Nat} {b : List (Nat × MiniOp4 × Nat)}
    {c : BioCoreState} {im : Imem} {tr2 : List CoreStepSpec}
    {Q : BioCoreState → Imem → Prop}
    (hcert : decodeSLBlock4 1 pc n = some b) (him : ImemMatchesImage im (imgOfCore 1))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = BitVec.ofNat 32 pc)
    (hpre : SLBlock4PreS 1 b (SRegs.ofCore c) im [])
    (hcont : ∀ c' im',
      c' = (evalSLBlock4S b (SRegs.ofCore c) im []).1.toCore (BitVec.ofNat 32 (slBlockEndPc pc b)) →
      im' = (evalSLBlock4S b (SRegs.ofCore c) im []).2.1 →
      CoreObsIoExec 1 tr2 (fun c0 im0 => c0 = c' ∧ im0 = im') Q) :
    CoreObsIoExec 1 ((evalSLBlock4S b (SRegs.ofCore c) im []).2.2.2 ++ tr2)
      (fun c0 im0 => c0 = c ∧ im0 = im) Q :=
  ((coreObsIoExec_of_slBlock4S hcert (SRegs.ofCore c) im []
      (coreImemLoaded_of_imemMatchesImage 1 him) hpre).1.conseq
    (fun _ _ h => ⟨h.1.trans (hpc ▸ SRegs.toCore_ofCore hnt hnp).symm, h.2⟩)
    fun _ _ h => h).trans (coreObsIoExec_pointwise fun c' im' h => hcont c' im' h.1 h.2)

private theorem sp_eq {a b d : BitVec 32} (h : a = c1Sp)
    (heq : c1Sp + d = b := by decide +kernel) : a + d = b := h ▸ heq
private theorem bv_zadd_eq {a b : BitVec 32} (h : a = b) : 0#32 + a = b := by
  rw [BitVec.zero_add, h]
private theorem bv_addz_eq {a b : BitVec 32} (h : a = b) : a + 0#32 = b := by
  rw [BitVec.add_zero, h]

/-! ## 1. Decode Cert Extractors & Trace Split -/

noncomputable def c1Stages8to10Trace (M : Ecdh4Model) : List CoreStepSpec :=
  let rzW : BitVec 32 := if M.rZero then 0xffffffff#32 else 0#32
  [ [(0x014e#32, none, .pure), (0x0150#32, none, .pure), (0x0152#32, none, .pure)],
    feFreezeTrace 0x059c#32 0x0424#32 c1T1 c1T1 0x0154#32,
    [(0x0154#32, none, .pure), (0x0156#32, none, .pure)],
    isZeroMaskTrace 0x0cc8#32 c1T1 0x015a#32,
    [(0x015a#32, none, .fifoPush 2 rzW),
     (0x015c#32, none, .pure), (0x015e#32, none, .pure), (0x0160#32, none, .pure)],
    copy8Trace 0x0418 0x0c94 c1SavedY c1CurY,
    [(0x0162#32, none, .pure)], syncAllC1Trace c1Sp 0,
    [(0x0164#32, none, .pure), (0x0166#32, none, .pure), (0x0168#32, none, .pure)],
    c1DblNTrace 1 false M.win0Dbl4.accOut.y 0 0 false [M.dbl1Step],
    [(0x016a#32, none, .pure)], c1SafeGcdTrace M.sg2,
    [(0x016c#32, none, .pure)], syncAllC1Trace c1Sp 0,
    [(0x016e#32, none, .pure), (0x0170#32, none, .pure)],
    evWaitTrace 0x03d0 c1ShAddr (4#32 <<< 7),
    [(0x0172#32, none, .pure)],
    mul2HelperTrace 0x0b9c 0 1 c1Sp (limb32 M.xFin 4) (limb32 M.xFin 5) (limb32 M.xFin 6)
      (limb32 M.xFin 7) (w8OfNat M.d2) ].flatten

private theorem core1FullTraceOf_split (k px : Nat) (M : Ecdh4Model) :
    core1FullTraceOf k px M =
      c1Stages1to2Trace px M ++ (c1Stages3to4Trace M ++ (c1Stages5to6Trace k M ++
      (c1WinLoopTrace k M.bwd7.tblX M.bwd7.tblY 64 2 ++ c1Stages8to10Trace M))) := by
  unfold core1FullTraceOf c1Stages1to2Trace c1Stages3to4Trace c1Stages5to6Trace c1Stages8to10Trace
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]

private theorem c1_st20_hi :
    decodeSLBlock4 1 0x013c 2 = some c1B_013c ∧
    decodeSLBlock4 1 0x0144 1 = some c1B_0144 ∧
    decodeSLBlock4 1 0x0148 2 = some c1B_0148 ∧
    decodeSLBlock4 1 0x014e 2 = some c1B_014e ∧
    decodeSLBlock4 1 0x0154 1 = some c1B_0154 ∧
    decodeSLBlock4 1 0x015a 3 = some c1B_015a ∧
    decodeSLBlock4 1 0x0164 2 = some c1B_0164 ∧
    decodeSLBlock4 1 0x016e 1 = some c1B_016e := by
  have h := c1_cert_st20
  simp only [c1Chk_st20, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩,
    _⟩, _⟩, _⟩, _⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩, h21⟩, h22⟩, h23⟩, _⟩, _⟩
  exact ⟨h16, h17, h18, h19, h20, h21, h22, h23⟩

private theorem c1_st21_hi :
    checkJalAt 1 0x0140 .ra 56 2 = true ∧
    checkJalAt 1 0x0142 .ra 230 2 = true ∧
    checkBranchAt 1 0x0146 0 .a0 .x0 8 2 = true ∧
    checkJalAt 1 0x014c .x0 (-16) 2 = true ∧
    checkJalAt 1 0x0152 .ra 1098 2 = true ∧
    checkJalAt 1 0x0156 .ra 2930 4 = true ∧
    checkJalAt 1 0x0160 .ra 696 2 = true ∧
    checkJalAt 1 0x0162 .ra 674 2 = true ∧
    checkJalAt 1 0x0168 .ra 16 2 = true := by
  have h := c1_cert_st21
  simp only [c1Chk_st21, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩,
    _⟩, _⟩, _⟩, _⟩, _⟩, h17⟩, h18⟩, h19⟩, h20⟩, h21⟩, h22⟩, h23⟩, h24⟩, h25⟩
  exact ⟨h17, h18, h19, h20, h21, h22, h23, h24, h25⟩

private theorem c1_st22_parts :
    checkJalAt 1 0x016a .ra 330 2 = true ∧
    checkJalAt 1 0x016c .ra 664 2 = true ∧
    checkJalAt 1 0x0170 .ra 608 2 = true ∧
    checkJalAt 1 0x0172 .ra 2602 4 = true ∧
    checkJalAt 1 0x0176 .x0 0 2 = true := by
  have h := c1_cert_st22
  simp only [c1Chk_st22, Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

/-! ## 2. Stage 7 Main 64-Window Loop (`0x013c..0x014c`) -/

private theorem c1_dblStep_ok (acc : Ecdh4Acc) (aIn : Nat) (doNextA : Bool) :
    let s := mkDblStep acc aIn doNextA
    s.dVal = ecdh4Sqr s.yIn ∧ s.y4 < 2 ^ 256 ∧ s.pVal < 2 ^ 256 ∧
    s.twoP = ecdh4Dbl s.pVal ∧ s.yNew = ecdh4Sub s.twoP s.y4 :=
  ⟨rfl, ecdh4Sqr_lt _, ecdh4Mul_lt _ _, rfl, rfl⟩

private theorem c1_booth_bounds (k win : Nat) :
    boothMag (boothWin5 k win) < 9 ∧
    (boothSign (boothWin5 k win) = 0 ∨ boothSign (boothWin5 k win) = 1) := by
  have hw5 : boothWin5 k win < 32 := by
    unfold boothWin5
    split <;> omega
  refine ⟨Nat.lt_succ_of_le (boothMag_le_8 _ hw5), ?_⟩
  unfold boothSign
  omega

private theorem c1_nextBank_4 (b : Fin 3) :
    Nat.iterate nextBank3 4 (nextBank3 b) = next2Bank3 b :=
  Fin.ext (by simp [Nat.iterate, nextBank3, next2Bank3]; omega)

private theorem c1_next2_next2 (b : Fin 3) :
    next2Bank3 (next2Bank3 b) = nextBank3 b :=
  Fin.ext (by simp [nextBank3, next2Bank3]; omega)

private theorem c1_win_iter_exec (k : Nat) (tblX tblY : Nat → Nat)
    (htblLe : ∀ i < 8, tblY i ≤ p256) (rem : Nat) (hrem : rem < 64) (b : Fin 3)
    {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 1)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = 0x013c#32) (hsp : c₀.regs.get .sp = c1Sp)
    (hsh : im₀.readWord (BitVec.ofNat 10 904) = BitVec.ofNat 32 (bankSh b))
    (hwin : im₀.readWord (BitVec.ofNat 10 905) = BitVec.ofNat 32 rem)
    (hy0 : (imemReadFe8 im₀ c1CurY).val = (ecdh4MainAcc k tblX tblY (63 - rem)).y)
    (htbl0 : ∀ i < 8, (imemReadFe8 im₀ (c1TblY i)).val = tblY i) :
    let d := 63 - rem
    let prev := ecdh4MainAcc k tblX tblY d
    let d4 := mkDbl4 k (63 - d) tblX tblY prev
    let m := mkMadd d4.accOut d4.qx d4.qy d4.zeroQ
    CoreObsIoExec 1 (c1WinTrace b prev d4 m (rem == 0))
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 1) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = (if rem = 0 then 0x014e#32 else 0x013c#32) ∧ c'.regs.get .sp = c1Sp ∧
        im'.readWord (BitVec.ofNat 10 904) = BitVec.ofNat 32 (bankSh (nextBank3 b)) ∧
        (rem ≠ 0 → im'.readWord (BitVec.ofNat 10 905) = BitVec.ofNat 32 (rem - 1)) ∧
        (imemReadFe8 im' c1CurY).val = (ecdh4MainAcc k tblX tblY (d + 1)).y ∧
        (imemReadFe8 im' c1T1).val = m.rVal ∧
        (imemReadFe8 im' c1SavedY).val = d4.accOut.y ∧
        (∀ i < 8, (imemReadFe8 im' (c1TblY i)).val = tblY i)) := by
  dsimp only [c1WinTrace]
  simp only [List.flatten_cons, List.flatten_nil]
  let d := 63 - rem
  let prev := ecdh4MainAcc k tblX tblY d
  let d4 := mkDbl4 k (63 - d) tblX tblY prev
  let m := mkMadd d4.accOut d4.qx d4.qy d4.zeroQ
  -- 0x013c: a0 = 4, a1 = 1; jal do_dbl_n_c1
  let r₀ := SRegs.ofCore c₀
  have hc0 : r₀.toCore 0x013c#32 = c₀ := by rw [← hpc]; exact SRegs.toCore_ofCore hnt hnp
  have hsp0 : r₀.sp = c1Sp := hsp
  have hb0 := (coreObsIoExec_of_slBlock4S c1_st20_hi.1 r₀ im₀ []
    (coreImemLoaded_of_imemMatchesImage 1 him) ⟨trivial, trivial, trivial⟩).1
  dsimp only [evalSLBlock4S, c1B_013c, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb0
  refine (hb0.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc0.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨hc1, him1⟩ => ?_)
  subst hc1
  rw [him1]
  let r₁ := { r₀ with a0 := 4#32, a1 := 1#32 }
  have hj1 := jalRaS_exec c1_st21_hi.1 r₁ im₀
    (coreImemLoaded_of_imemMatchesImage 1 him) (tgtPc := 0x0178) (by decide) (by decide)
  rw [List.cons_append]
  refine (hj1.conseq (fun c im ⟨hc, himx⟩ => ⟨by simpa [r₁] using hc, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₂ im₂ ⟨hc2, him2⟩ => ?_)
  subst hc2
  rw [him2]
  have hbb := c1_booth_bounds k (63 - d)
  have hsteps : ∀ i (hi : i < [d4.s0, d4.s1, d4.s2, d4.s3].length),
      let s := [d4.s0, d4.s1, d4.s2, d4.s3][i]
      s.dVal = ecdh4Sqr s.yIn ∧ s.y4 < 2 ^ 256 ∧ s.pVal < 2 ^ 256 ∧
      s.twoP = ecdh4Dbl s.pVal ∧ s.yNew = ecdh4Sub s.twoP s.y4 := by
    intro i hi
    rcases (by simp at hi; omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
    · exact c1_dblStep_ok _ _ true
    · exact c1_dblStep_ok _ _ true
    · exact c1_dblStep_ok _ _ true
    · exact c1_dblStep_ok _ _ false
  have hchain : ∀ i (hi : i + 1 < [d4.s0, d4.s1, d4.s2, d4.s3].length),
      [d4.s0, d4.s1, d4.s2, d4.s3][i + 1].yIn = [d4.s0, d4.s1, d4.s2, d4.s3][i].yNew := by
    intro i hi
    rcases (by simp at hi; omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> rfl
  refine (c1_do_dbl_n_exec b true tblY prev.y d4.mag d4.sgn d4.zeroQ
    [d4.s0, d4.s1, d4.s2, d4.s3] (by simp) hbb.1 hbb.2 htblLe rfl hsteps hchain (by simp)
    (ra := 0x0142#32) (by decide) him rfl rfl rfl (by exact hsp0) rfl rfl rfl hsh hy0 htbl0).trans
    (coreObsIoExec_pointwise fun c₃ im₃
      ⟨him3, hnt3, hnp3, hpc3, hsp3, hsh3, hwin3, hy3, htbl3, hsc3⟩ => ?_)
  obtain ⟨hzq3, hqy3⟩ := hsc3 rfl
  simp only [List.length_cons, List.length_nil] at hsh3
  rw [c1_nextBank_4 b] at hsh3
  -- 0x0142: jal do_madd_2y_c1
  let r₃ := SRegs.ofCore c₃
  have hc3 : r₃.toCore 0x0142#32 = c₃ := by rw [← hpc3]; exact SRegs.toCore_ofCore hnt3 hnp3
  have hsp3 : r₃.sp = c1Sp := hsp3
  have hj3 := jalRaS_exec c1_st21_hi.2.1 r₃ im₃
    (coreImemLoaded_of_imemMatchesImage 1 him3) (tgtPc := 0x0228) (by decide) (by decide)
  rw [List.cons_append]
  refine (hj3.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc3.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₄ im₄ ⟨hc4, him4⟩ => ?_)
  subst hc4
  rw [him4]
  refine (c1_do_madd_exec (next2Bank3 b) m rfl tblY (ra := 0x0144#32) (by decide)
    him3 rfl rfl rfl (by exact hsp3) rfl hsh3 hzq3 hy3 hqy3 htbl3).trans
    (coreObsIoExec_pointwise fun c₅ im₅
      ⟨him5, hnt5, hnp5, hpc5, hsp5, hsh5, hwin5, hy5, ht1_5, hsav5, htbl5⟩ => ?_)
  rw [c1_next2_next2 b] at hsh5
  have hwin5' : im₅.readWord (BitVec.ofNat 10 905) = BitVec.ofNat 32 rem :=
    hwin5.trans (hwin3.trans hwin)
  -- 0x0144: lw a0, 4(sp); beqz a0, +8
  let r₅ := SRegs.ofCore c₅
  have hc5 : r₅.toCore 0x0144#32 = c₅ := by rw [← hpc5]; exact SRegs.toCore_ofCore hnt5 hnp5
  have hsp5 : r₅.sp = c1Sp := hsp5
  have hb5 := (coreObsIoExec_of_slBlock4S c1_st20_hi.2.1 r₅ im₅ []
    (coreImemLoaded_of_imemMatchesImage 1 him5)
    (by simp [SLBlock4PreS, c1B_0144, Mini4PreS, SRegs.get, hsp5, c1Sp, isLocalWordAddr])).1
  dsimp only [evalSLBlock4S, c1B_0144, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb5
  rw [show r₅.sp + BitVec.setWidth 32 (4 : Int64).toBitVec = c1IterAddr by rw [hsp5]; decide,
    show BitVec.extractLsb' 2 10 c1IterAddr = BitVec.ofNat 10 905 by decide, hwin5'] at hb5
  refine (hb5.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc5.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₆ im₆ ⟨hc6, him6⟩ => ?_)
  subst hc6
  rw [him6]
  let r₆ := { r₅ with a0 := BitVec.ofNat 32 rem }
  by_cases hr0 : rem = 0
  · subst hr0
    simp only [beq_self_eq_true, ↓reduceIte, List.append_nil]
    have hbr := branchS_exec c1_st21_hi.2.2.1 r₆ im₅
      (coreImemLoaded_of_imemMatchesImage 1 him5) (taken := true) (nextPc := 0x014e)
      (by simp [evalBrCond, SRegs.get, r₆]) (by decide)
    refine hbr.conseq (fun _ _ h => h) fun c' im' ⟨hc', him'⟩ => ?_
    subst hc'
    rw [him']
    exact ⟨him5, rfl, rfl, rfl, hsp5, hsh5, fun h => absurd rfl h, hy5, ht1_5, hsav5, htbl5⟩
  · have hbe : (rem == 0) = false := beq_false_of_ne hr0
    have hne : BitVec.ofNat 32 rem ≠ 0#32 := by
      intro heq
      have := congrArg BitVec.toNat heq
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : rem < 2 ^ 32)] at this
      omega
    simp only [hbe, Bool.false_eq_true, ↓reduceIte, List.append_nil]
    have hbr := branchS_exec c1_st21_hi.2.2.1 r₆ im₅
      (coreImemLoaded_of_imemMatchesImage 1 him5) (taken := false) (nextPc := 0x0148)
      (by simp [evalBrCond, SRegs.get, r₆, hne]) (by decide)
    refine hbr.trans (coreObsIoExec_pointwise fun c₇ im₇ ⟨hc7, him7⟩ => ?_)
    subst hc7
    rw [him7]
    -- 0x0148: addi a0, a0, -1; sw a0, 4(sp); j 0x013c
    have hb7 := (coreObsIoExec_of_slBlock4S c1_st20_hi.2.2.1 r₆ im₅ []
      (coreImemLoaded_of_imemMatchesImage 1 him5)
      (by
        simp [SLBlock4PreS, c1B_0148, Mini4PreS, SRegs.get, SRegs.set, execMini4S, r₆, hsp5,
          c1Sp, isCoreStackAddr, coreStackBase])).1
    dsimp only [evalSLBlock4S, c1B_0148, execMini4S, slBlockEndPc, evalImmOp4,
      SRegs.get, SRegs.set, r₆] at hb7
    have hremM1 : BitVec.ofNat 32 rem + BitVec.setWidth 32 (-1 : Int64).toBitVec =
        BitVec.ofNat 32 (rem - 1) := by
      rw [bv32_int64_neg1]
      exact bv32_add_neg1 (by omega) (by omega)
    rw [show r₅.sp + BitVec.setWidth 32 (4 : Int64).toBitVec = c1IterAddr by rw [hsp5]; decide,
      show BitVec.extractLsb' 2 10 c1IterAddr = BitVec.ofNat 10 905 by decide, hremM1] at hb7
    refine hb7.trans (coreObsIoExec_pointwise fun c₈ im₈ ⟨hc8, him8⟩ => ?_)
    subst hc8
    rw [him8]
    let imF := im₅.writeWord (BitVec.ofNat 10 905) (BitVec.ofNat 32 (rem - 1))
    have hagF : imemAgreeOutside im₅ imF 905 906 := c1_writeWord_agree im₅ 905 _ (by decide)
    have himF : ImemMatchesImage imF (imgOfCore 1) := c1_imem_preserve him5 hagF (by decide)
    let r₈ := { r₆ with a0 := BitVec.ofNat 32 (rem - 1) }
    have hj8 := jal0S_exec c1_st21_hi.2.2.2.1 r₈ imF
      (coreImemLoaded_of_imemMatchesImage 1 himF) (tgtPc := 0x013c) (by decide +kernel)
    refine hj8.conseq (fun _ _ h => h) fun c' im' ⟨hc', him'⟩ => ?_
    subst hc'
    rw [him']
    have hshF : imF.readWord (BitVec.ofNat 10 904) = BitVec.ofNat 32 (bankSh (nextBank3 b)) := by
      rw [hagF 904 (by decide) (by decide)]; exact hsh5
    have hwinF : imF.readWord (BitVec.ofNat 10 905) = BitVec.ofNat 32 (rem - 1) :=
      WordMem.readWord_writeWord_same im₅ _ _
    have hyF : (imemReadFe8 imF c1CurY).val = (ecdh4MainAcc k tblX tblY (d + 1)).y := by
      rw [c1_readFe8_of_agree hagF (by decide) (by decide) (by decide)]; exact hy5
    have ht1F : (imemReadFe8 imF c1T1).val = m.rVal := by
      rw [c1_readFe8_of_agree hagF (by decide) (by decide) (by decide)]; exact ht1_5
    have hsavF : (imemReadFe8 imF c1SavedY).val = d4.accOut.y := by
      rw [c1_readFe8_of_agree hagF (by decide) (by decide) (by decide)]; exact hsav5
    have htblF : ∀ i < 8, (imemReadFe8 imF (c1TblY i)).val = tblY i := by
      intro i hi
      have hti := c1_tblY_toNat hi
      rw [c1_readFe8_of_agree hagF (c1_stack_tblY hi).1.2.2 (c1_stack_tblY hi).2 (.inr (by omega))]
      exact htbl5 i hi
    exact ⟨himF, rfl, rfl, by simp [hr0]; rfl, hsp5, hshF, fun _ => hwinF, hyF, ht1F, hsavF, htblF⟩

private theorem c1_win_loop_exec (k : Nat) (tblX tblY : Nat → Nat)
    (htblLe : ∀ i < 8, tblY i ≤ p256) :
    ∀ (rem : Nat) (_ : 1 ≤ rem) (_ : rem ≤ 64) (b : Fin 3) {c₀ : BioCoreState} {im₀ : Imem},
      ImemMatchesImage im₀ (imgOfCore 1) → c₀.trapped = false → c₀.pendingWb = none →
      c₀.pc = 0x013c#32 → c₀.regs.get .sp = c1Sp →
      im₀.readWord (BitVec.ofNat 10 904) = BitVec.ofNat 32 (bankSh b) →
      im₀.readWord (BitVec.ofNat 10 905) = BitVec.ofNat 32 (rem - 1) →
      (imemReadFe8 im₀ c1CurY).val = (ecdh4MainAcc k tblX tblY (64 - rem)).y →
      (∀ i < 8, (imemReadFe8 im₀ (c1TblY i)).val = tblY i) →
      let d4_0 := mkDbl4 k 0 tblX tblY (ecdh4MainAcc k tblX tblY 63)
      let m_0 := mkMadd d4_0.accOut d4_0.qx d4_0.qy d4_0.zeroQ
      CoreObsIoExec 1 (c1WinLoopTrace k tblX tblY rem b)
        (fun c im => c = c₀ ∧ im = im₀)
        (fun c' im' =>
          ImemMatchesImage im' (imgOfCore 1) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
          c'.pc = 0x014e#32 ∧ c'.regs.get .sp = c1Sp ∧
          im'.readWord (BitVec.ofNat 10 904) =
            BitVec.ofNat 32 (bankSh (Nat.iterate nextBank3 rem b)) ∧
          (imemReadFe8 im' c1T1).val = m_0.rVal ∧
          (imemReadFe8 im' c1SavedY).val = d4_0.accOut.y ∧
          (∀ i < 8, (imemReadFe8 im' (c1TblY i)).val = tblY i))
  | 0, h1, _, _, _, _, _, _, _, _, _, _, _, _, _ => by omega
  | 1, _, _, b, c₀, im₀, him, hnt, hnp, hpc, hsp, hsh, hwin, hy0, htbl0 => by
    dsimp only [c1WinLoopTrace]
    rw [List.append_nil]
    refine (c1_win_iter_exec k tblX tblY htblLe 0 (by decide) b him hnt hnp hpc hsp hsh
      hwin hy0 htbl0).conseq (fun _ _ h => h)
      fun c' im' ⟨him', hnt', hnp', hpc', hsp', hsh', _, _, ht1', hsav', htbl'⟩ =>
      ⟨him', hnt', hnp', by simpa using hpc', hsp', by simpa [Nat.iterate] using hsh', ht1',
        hsav', htbl'⟩
  | rem + 2, _, hle, b, c₀, im₀, him, hnt, hnp, hpc, hsp, hsh, hwin, hy0, htbl0 => by
    dsimp only [c1WinLoopTrace]
    have hidxEq : 63 - (rem + 1) = 64 - (rem + 2) := by omega
    refine (c1_win_iter_exec k tblX tblY htblLe (rem + 1) (by omega) b him hnt hnp hpc hsp hsh
      hwin (by simpa [hidxEq] using hy0) htbl0).trans
      (coreObsIoExec_pointwise fun c₁ im₁
        ⟨him1, hnt1, hnp1, hpc1, hsp1, hsh1, hwin1, hy1, _, _, htbl1⟩ => ?_)
    have hrec := c1_win_loop_exec k tblX tblY htblLe (rem + 1) (by omega) (by omega) (nextBank3 b)
      him1 hnt1 hnp1 (by simpa using hpc1) hsp1 hsh1 (hwin1 (by omega))
      (by rw [show 64 - (rem + 1) = 63 - (rem + 1) + 1 by omega]; exact hy1) htbl1
    refine hrec.conseq (fun _ _ h => h)
      fun c' im' ⟨him', hnt', hnp', hpc', hsp', hsh', ht1', hsav', htbl'⟩ => ?_
    have hcomm : ∀ (n : Nat) (x : Fin 3),
        Nat.iterate nextBank3 n (nextBank3 x) = nextBank3 (Nat.iterate nextBank3 n x) := by
      intro n
      induction n with
      | zero => intro _; rfl
      | succ k ih => intro x; exact congrArg nextBank3 (ih x)
    have hsh'' : im'.readWord (BitVec.ofNat 10 904) =
        BitVec.ofNat 32 (bankSh (Nat.iterate nextBank3 (rem + 2) b)) := by
      simpa [Nat.iterate, hcomm] using hsh'
    exact ⟨him', hnt', hnp', hpc', hsp', hsh'', ht1', hsav', htbl'⟩

/-! ## 3. Stages 8–10 (`0x014e..0x0176`) & `core1_full_exec` -/

private theorem c1_stages8to10_exec (M : Ecdh4Model) (tblY : Nat → Nat)
    (htblLe : ∀ i < 8, tblY i ≤ p256)
    (hRFr : M.rFr = ecdh4Freeze M.win0Madd.rVal)
    (hRZero : M.rZero = decide (M.rFr = 0))
    (hDbl1 : M.dbl1Step = mkDblStep M.win0Dbl4.accOut M.dbl1A0 false)
    (hSg2 : M.sg2 = mkSgRun M.zFin constE0Fin)
    (hSg2Nz : ecdh4Freeze M.zFin ≠ 0) :
    CoreObsIoExec 1 (c1Stages8to10Trace M)
      (fun c im =>
        ImemMatchesImage im (imgOfCore 1) ∧ c.trapped = false ∧ c.pendingWb = none ∧
        c.pc = 0x014e#32 ∧ c.regs.get .sp = c1Sp ∧
        im.readWord (BitVec.ofNat 10 904) = BitVec.ofNat 32 (bankSh 0) ∧
        (imemReadFe8 im c1T1).val = M.win0Madd.rVal ∧
        (imemReadFe8 im c1SavedY).val = M.win0Dbl4.accOut.y ∧
        (∀ i < 8, (imemReadFe8 im (c1TblY i)).val = tblY i))
      (fun c' im' => CoreEndState 1 c' im' ∧ ImemMatchesImage im' (imgOfCore 1)) := by
  refine coreObsIoExec_pointwise fun c₀ im₀
    ⟨him0, hnt0, hnp0, hpc0, hsp0, hsh0, ht1_0, hsav0, htbl0⟩ => ?_
  dsimp only [c1Stages8to10Trace]
  simp only [List.flatten_cons, List.flatten_nil]
  -- 0x014e: feFreeze(c1T1, c1T1) -> 0x0154: isZeroMask(c1T1)
  refine sl_step c1_st20_hi.2.2.2.1 him0 hnt0 hnp0 hpc0
    ⟨trivial, trivial, trivial⟩
    fun _ im₁ hc_sl him_sl => ?_
  dsimp only [evalSLBlock4S, c1B_014e, execMini4S, slBlockEndPc, evalImmOp4, evalBinOp4,
    SRegs.get, SRegs.set] at hc_sl him_sl
  try rw [sregs_sp_ofCore] at hc_sl
  subst hc_sl im₁
  refine (c1_call_feFreeze c1_st21_hi.2.2.2.2.1 (by decide) (by decide)
    (outPtr := c1T1) (xPtr := c1T1) him0 rfl rfl rfl (by exact hsp0)
    (sp_eq hsp0)
    (bv_zadd_eq (sp_eq hsp0))
    c1_stack_t1 (by decide) c1_stack_t1).trans
    (coreObsIoExec_pointwise fun c₂ im₂ h_pt => ?_)
  rcases h_pt with ⟨him2, hnt2, hnp2, hpc2, hsp2, hfr2, _, hag2⟩
  have ht1_2 : (imemReadFe8 im₂ c1T1).val = M.rFr := by rw [hfr2, ht1_0, ← hRFr]
  refine sl_step c1_st20_hi.2.2.2.2.1 him2 hnt2 hnp2 hpc2
    ⟨trivial, trivial⟩
    fun _ im₃ hc_sl him_sl => ?_
  dsimp only [evalSLBlock4S, c1B_0154, execMini4S, slBlockEndPc, evalImmOp4, evalBinOp4,
    SRegs.get, SRegs.set] at hc_sl him_sl
  try rw [sregs_sp_ofCore] at hc_sl
  subst hc_sl im₃
  refine (c1_call_isZeroMask c1_st21_hi.2.2.2.2.2.1 (by decide) (by decide)
    (ptr := c1T1) him2 rfl rfl rfl (by exact hsp2)
    (sp_eq hsp2) c1_stack_t1).trans
    (coreObsIoExec_pointwise fun c₄ im₄ h_pt => ?_)
  rcases h_pt with ⟨him4, hnt4, hnp4, hpc4, hsp4, ha0_4, hag4⟩
  have ha0Eq : c₄.regs.get .a0 = if M.rZero then 0xffffffff#32 else 0#32 := by
    rw [ha0_4, ht1_2, hRZero]
    by_cases hz : M.rFr = 0 <;> simp [hz]
  -- 0x015a: push rzW -> F2; copy8(c1SavedY -> c1CurY); syncAllC1(0 -> 1)
  let r₄ := SRegs.ofCore c₄
  have hc4 : r₄.toCore 0x015a#32 = c₄ := by rw [← hpc4]; exact SRegs.toCore_ofCore hnt4 hnp4
  have hsp4 : r₄.sp = c1Sp := hsp4
  have ha0_4' : r₄.a0 = if M.rZero then 0xffffffff#32 else 0#32 := ha0Eq
  have hb4 := (coreObsIoExec_of_slBlock4S c1_st20_hi.2.2.2.2.2.1 r₄ im₄ []
    (coreImemLoaded_of_imemMatchesImage 1 him4) ⟨trivial, trivial, trivial, trivial⟩).1
  dsimp only [evalSLBlock4S, c1B_015a, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb4
  rw [ha0_4'] at hb4
  refine (hb4.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc4.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₅ im₅ ⟨hc5, him5⟩ => ?_)
  subst hc5
  rw [him5]
  refine (c1_call_copy8 c1_st21_hi.2.2.2.2.2.2.1 (by decide) (by decide)
    (src := c1SavedY) (dst := c1CurY) him4 rfl rfl rfl (by exact hsp4)
    (sp_eq hsp4)
    (sp_eq hsp4)
    ⟨c1_local_of_stack c1_stack_savedY.1, c1_stack_savedY.2⟩ c1_stack_curY (by decide)
    (by decide)).trans
    (coreObsIoExec_pointwise fun c₆ im₆ h_pt => ?_)
  rcases h_pt with ⟨him6, hnt6, hnp6, hpc6, hsp6, hy6, hag6⟩
  have hy6Eq : (imemReadFe8 im₆ c1CurY).val = M.win0Dbl4.accOut.y := by
    rw [hy6, c1_readFe8_of_agree hag4 (by decide) (by decide) (by decide),
      c1_readFe8_of_agree hag2 (by decide) (by decide) (by decide), hsav0]
  have hsh6 : im₆.readWord (BitVec.ofNat 10 904) = BitVec.ofNat 32 (bankSh 0) := by
    rw [hag6 904 (by decide) (by decide), hag4 904 (by decide) (by decide),
      hag2 904 (by decide) (by decide)]; exact hsh0
  refine (c1_call_syncAll c1_st21_hi.2.2.2.2.2.2.2.1 (by decide) (by decide) 0
    him6 hnt6 hnp6 hpc6 hsp6 hsh6).trans
    (coreObsIoExec_pointwise fun c₇ im₇ h_pt => ?_)
  rcases h_pt with ⟨him7, hnt7, hnp7, hpc7, hsp7, hsh7, hag7⟩
  have hy7 : (imemReadFe8 im₇ c1CurY).val = M.win0Dbl4.accOut.y := by
    rw [c1_readFe8_of_agree hag7 (by decide) (by decide) (by decide), hy6Eq]
  -- 0x0164: a0 = 1, a1 = 0; jal do_dbl_n_c1 (1 step, no scan)
  let r₇ := SRegs.ofCore c₇
  have hc7 : r₇.toCore 0x0164#32 = c₇ := by rw [← hpc7]; exact SRegs.toCore_ofCore hnt7 hnp7
  have hsp7 : r₇.sp = c1Sp := hsp7
  have hb7 := (coreObsIoExec_of_slBlock4S c1_st20_hi.2.2.2.2.2.2.1 r₇ im₇ []
    (coreImemLoaded_of_imemMatchesImage 1 him7) ⟨trivial, trivial, trivial⟩).1
  dsimp only [evalSLBlock4S, c1B_0164, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb7
  refine (hb7.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc7.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₈ im₈ ⟨hc8, him8⟩ => ?_)
  subst hc8
  rw [him8]
  let r₈ := { r₇ with a0 := 1#32, a1 := 0#32 }
  have hj8 := jalRaS_exec c1_st21_hi.2.2.2.2.2.2.2.2 r₈ im₇
    (coreImemLoaded_of_imemMatchesImage 1 him7) (tgtPc := 0x0178) (by decide) (by decide)
  rw [List.cons_append]
  refine (hj8.conseq (fun c im ⟨hc, himx⟩ => ⟨by simpa [r₈] using hc, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₉ im₉ ⟨hc9, him9⟩ => ?_)
  subst hc9
  rw [him9]
  have hst1 : ∀ i (hi : i < [M.dbl1Step].length),
      let s := [M.dbl1Step][i]
      s.dVal = ecdh4Sqr s.yIn ∧ s.y4 < 2 ^ 256 ∧ s.pVal < 2 ^ 256 ∧
      s.twoP = ecdh4Dbl s.pVal ∧ s.yNew = ecdh4Sub s.twoP s.y4 := by
    intro i hi
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    rw [hDbl1]
    exact c1_dblStep_ok _ _ false
  have htbl7 : ∀ i < 8, (imemReadFe8 im₇ (c1TblY i)).val = tblY i := by
    intro i hi
    have hti := c1_tblY_toNat hi
    rw [c1_readFe8_of_agree hag7 (c1_stack_tblY hi).1.2.2 (c1_stack_tblY hi).2 (.inr (by omega)),
      c1_readFe8_of_agree hag6 (c1_stack_tblY hi).1.2.2 (c1_stack_tblY hi).2
        (.inl (by simp [c1CurY]; omega)),
      c1_readFe8_of_agree hag4 (c1_stack_tblY hi).1.2.2 (c1_stack_tblY hi).2 (.inr (by omega)),
      c1_readFe8_of_agree hag2 (c1_stack_tblY hi).1.2.2 (c1_stack_tblY hi).2
        (.inl (by simp [c1T1]; omega))]
    exact htbl0 i hi
  refine (c1_do_dbl_n_exec 1 false tblY
    M.win0Dbl4.accOut.y 0 0 false [M.dbl1Step] (by simp) (by decide) (.inl rfl)
    htblLe (by rw [hDbl1]; rfl) hst1 (fun i hi => by simp at hi) (by simp)
    (ra := 0x016a#32) (by decide) him7 rfl rfl rfl (by exact hsp7) rfl rfl rfl hsh7 hy7
    htbl7).trans
    (coreObsIoExec_pointwise fun c₁₀ im₁₀ h_pt => ?_)
  rcases h_pt with ⟨him10, hnt10, hnp10, hpc10, hsp10, hsh10, _, _, _, _⟩
  -- 0x016a: jal safegcd_fg_c1 (M.sg2) -> 0x016c: syncAllC1(0 -> 1) -> evWait(4, 1) -> m2h -> park
  -- 0x0176
  let r₁₀ := SRegs.ofCore c₁₀
  have hc10 : r₁₀.toCore 0x016a#32 = c₁₀ := by rw [← hpc10]; exact SRegs.toCore_ofCore hnt10 hnp10
  have hsp10 : r₁₀.sp = c1Sp := hsp10
  have hj10 := jalRaS_exec c1_st22_parts.1 r₁₀ im₁₀
    (coreImemLoaded_of_imemMatchesImage 1 him10) (tgtPc := 0x02b4) (by decide) (by decide)
  rw [hSg2, List.cons_append]
  refine (hj10.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc10.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁₁ im₁₁ ⟨hc11, him11⟩ => ?_)
  subst hc11
  rw [him11]
  refine (c1_safegcd_exec M.zFin constE0Fin hSg2Nz (ra := 0x016c#32)
    him10 rfl rfl rfl (by exact hsp10) rfl (by decide)).trans
    (coreObsIoExec_pointwise fun c₁₂ im₁₂ h_pt => ?_)
  rcases h_pt with ⟨him12, hnt12, hnp12, hpc12, hsp12, hpres12⟩
  have hsh12 : im₁₂.readWord (BitVec.ofNat 10 904) = BitVec.ofNat 32 (bankSh 0) := by
    rw [hpres12 904 (.inl rfl)]; simpa [Nat.iterate, nextBank3] using hsh10
  refine (c1_call_syncAll c1_st22_parts.2.1 (by decide) (by decide) 0
    him12 hnt12 hnp12 hpc12 hsp12 hsh12).trans
    (coreObsIoExec_pointwise fun c₁₃ im₁₃ h_pt => ?_)
  rcases h_pt with ⟨him13, hnt13, hnp13, hpc13, hsp13, hsh13, _⟩
  refine sl_step c1_st20_hi.2.2.2.2.2.2.2 him13 hnt13 hnp13 hpc13
    ⟨trivial, trivial⟩
    fun _ im₁₄ hc_sl him_sl => ?_
  dsimp only [evalSLBlock4S, c1B_016e, execMini4S, slBlockEndPc, evalImmOp4, evalBinOp4,
    SRegs.get, SRegs.set] at hc_sl him_sl
  try rw [sregs_sp_ofCore] at hc_sl
  subst hc_sl im₁₄
  refine (c1_call_evWait c1_st22_parts.2.2.1 (by decide) (by decide) 4#32 1 (by decide)
    him13 rfl rfl rfl (by exact hsp13) rfl hsh13).trans
    (coreObsIoExec_pointwise fun c₁₅ im₁₅ h_pt => ?_)
  rcases h_pt with ⟨him15Eq, him15, hnt15, hnp15, hpc15, hsp15⟩
  rw [him15Eq] at him15 ⊢
  rw [List.append_nil]
  refine (c1_call_m2h c1_st22_parts.2.2.2.1 (by decide) (by decide) M.xFin M.d2
    him15 hnt15 hnp15 hpc15 hsp15).conseq (fun _ _ h => h)
    fun c' im' ⟨him', hnt', hnp', hpc', _, _⟩ =>
    ⟨coreEndState_of_park (cid := 1) (by decide)
      (coreImemLoaded_of_imemMatchesImage 1 him') hnt' hnp' hpc', him'⟩

private theorem core1_full_exec_of (k px : Nat) (M : Ecdh4Model)
    (hY2MLt : M.st1.y2M < 2 ^ 256) (hTblY0 : M.st1.tblY0 = ecdh4Freeze M.st1.y2M)
    (hY1pLt : M.st2.y1p < 2 ^ 256) (hPValLt : M.st2.pVal < 2 ^ 256)
    (hTwoP : M.st2.twoP = ecdh4Dbl M.st2.pVal) (hY2p : M.st2.y2p = ecdh4Sub M.st2.twoP M.st2.y1p)
    (hFwd : M.fwd6 = ecdh4FwdRun M.st1 M.st2 6)
    (hSg1 : M.sg1 = mkSgRun M.fwd6.zCur constE0Mont)
    (hSg1Nz : ecdh4Freeze M.fwd6.zCur ≠ 0)
    (hBwd : M.bwd7 = ecdh4BwdRun M.fwd6 M.sg1.dOut 7)
    (hTblY0Lt : M.fwd6.tblY 0 < p256)
    (hWin64 : M.win64 = mkWin64Acc k M.bwd7.tblX M.bwd7.tblY)
    (hWin0Dbl : M.win0Dbl4 = mkDbl4 k 0 M.bwd7.tblX M.bwd7.tblY
      (ecdh4MainAcc k M.bwd7.tblX M.bwd7.tblY 63))
    (hWin0Madd : M.win0Madd = mkMadd M.win0Dbl4.accOut M.win0Dbl4.qx M.win0Dbl4.qy M.win0Dbl4.zeroQ)
    (hRFr : M.rFr = ecdh4Freeze M.win0Madd.rVal)
    (hRZero : M.rZero = decide (M.rFr = 0))
    (hDbl1 : M.dbl1Step = mkDblStep M.win0Dbl4.accOut M.dbl1A0 false)
    (hSg2 : M.sg2 = mkSgRun M.zFin constE0Fin)
    (hSg2Nz : ecdh4Freeze M.zFin ≠ 0) :
    CoreObsIoExec 1 (core1FullTraceOf k px M)
      (fun c im => ImemMatchesImage im (imgOfCore 1) ∧ c.trapped = false ∧
        c.pendingWb = none ∧ c.pc = 0#32)
      (fun c im => CoreEndState 1 c im ∧ ImemMatchesImage im (imgOfCore 1)) := by
  rw [core1FullTraceOf_split]
  refine (c1_stages1to2_exec px M hY2MLt hTblY0 hY1pLt hPValLt hTwoP hY2p).trans
    ((c1_stages3to4_exec M hFwd hSg1 hSg1Nz).trans
    ((c1_stages5to6_exec k M hBwd hTblY0Lt hWin64).trans
    (coreObsIoExec_pointwise fun c₁ im₁
      ⟨him1, hnt1, hnp1, hpc1, hsp1, hsh1, hwin1, hy1, htbl1, htblLe⟩ => ?_)))
  have hy1' : (imemReadFe8 im₁ c1CurY).val =
      (ecdh4MainAcc k M.bwd7.tblX M.bwd7.tblY (64 - 64)).y := by
    simpa [ecdh4MainAcc, hWin64] using hy1
  refine (c1_win_loop_exec k M.bwd7.tblX M.bwd7.tblY htblLe 64 (by decide) (by decide) 2
    him1 hnt1 hnp1 hpc1 hsp1 hsh1 hwin1 hy1' htbl1).trans ?_
  have hbank0 : Nat.iterate nextBank3 64 2 = 0 := by decide
  refine (c1_stages8to10_exec M M.bwd7.tblY htblLe hRFr hRZero hDbl1 hSg2 hSg2Nz).conseq ?_
    (fun _ _ h => h)
  intro c im ⟨him, hnt, hnp, hpc, hsp, hsh, ht1, hsav, htbl⟩
  rw [hbank0] at hsh
  rw [← hWin0Dbl] at ht1 hsav
  rw [← hWin0Madd] at ht1
  exact ⟨him, hnt, hnp, hpc, hsp, hsh, ht1, hsav, htbl⟩

private theorem mkEcdh4ModelAux_elim_c1 (dMain k px py : Nat) (P : Ecdh4Model → Prop)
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
      M.rFr = ecdh4Freeze M.win0Madd.rVal →
      M.rZero = decide (M.rFr = 0) →
      M.dbl1Step = mkDblStep M.win0Dbl4.accOut M.dbl1A0 false →
      M.sg2 = mkSgRun M.zFin constE0Fin →
      P M) :
    P (mkEcdh4ModelAux dMain k px py) := by
  unfold mkEcdh4ModelAux
  exact h _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-- **Core 1 End-to-End Firmware Execution Theorem (`core1_full_exec`):**
For every valid NIST P-256 ECDH input `inp`, Core 1 (`p256_ecdh_4core_c1`) executes
`core1FullTrace inp` from reset (`pc = 0`) through all 10 stages and parks cleanly at `0x0176`
(`CoreEndState 1`). -/
theorem core1_full_exec (inp : P256Ecdh4Input) (hV : P256Ecdh4ValidInput inp) :
    CoreObsIoExec 1 (core1FullTrace inp)
      (fun c im => ImemMatchesImage im (imgOfCore 1) ∧ c.trapped = false ∧
        c.pendingWb = none ∧ c.pc = 0#32)
      (fun c im => CoreEndState 1 c im ∧ ImemMatchesImage im (imgOfCore 1)) := by
  have hMod := ecdh4Model_out_eq_expected hV
  change CoreObsIoExec 1
    (core1FullTraceOf (ecdh4WordsVal inp.1) (ecdh4WordsVal inp.2.1)
      (mkEcdh4ModelAux 63 (ecdh4WordsVal inp.1) (ecdh4WordsVal inp.2.1)
        (ecdh4WordsVal inp.2.2))) _ _
  refine mkEcdh4ModelAux_elim_c1 63 (ecdh4WordsVal inp.1) (ecdh4WordsVal inp.2.1)
    (ecdh4WordsVal inp.2.2)
    (fun M => ecdh4Freeze M.fwd6.zCur ≠ 0 → ecdh4Freeze M.zFin ≠ 0 →
      CoreObsIoExec 1 (core1FullTraceOf (ecdh4WordsVal inp.1) (ecdh4WordsVal inp.2.1) M)
        (fun c im => ImemMatchesImage im (imgOfCore 1) ∧ c.trapped = false ∧
          c.pendingWb = none ∧ c.pc = 0#32)
        (fun c im => CoreEndState 1 c im ∧ ImemMatchesImage im (imgOfCore 1)))
    ?_ hMod.1 hMod.2.1
  intro M hs1 hs2 hfwd hsg1 hbwd hw64 hw0Dbl hw0Madd hrFr hrZ hdbl1 hsg2 hSg1Nz hSg2Nz
  have hkeep : ∀ d, (ecdh4FwdRun M.st1 M.st2 d).tblY 0 = M.st1.tblY0 := by
    intro d
    induction d with
    | zero => rfl
    | succ _ ih => exact ih
  have hTblY0Lt : M.fwd6.tblY 0 < p256 := by
    rw [hfwd, hkeep 6, hs1]
    exact ecdh4Freeze_lt _
  exact core1_full_exec_of (ecdh4WordsVal inp.1) (ecdh4WordsVal inp.2.1) M
    (by rw [hs1]; exact ecdh4Add_lt _ _) (by rw [hs1]; rfl)
    (by rw [hs2]; exact ecdh4Sqr_lt _) (by rw [hs2]; exact ecdh4Mul_lt _ _)
    (by rw [hs2]; rfl) (by rw [hs2]; rfl)
    hfwd hsg1 hSg1Nz hbwd hTblY0Lt hw64 hw0Dbl hw0Madd hrFr hrZ hdbl1 hsg2 hSg2Nz

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio
