/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.Core3PreDriver
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.Core3Madd

/-!
# Core 3 Full Firmware Driver Verification (`Ecdh4Bio.Core3Driver`)

Completes end-to-end `CoreObsIoExec 3` verification of `p256_ecdh_4core_c3`:
1. `c3_win_loop_exec`: Stage 7 64-window main loop (`0x0156..0x0166`).
2. `c3_stages8to10_exec`: Stage 8 `R == Q` check + 1× dbl + Stage 9 `run_sg_c3` + Stage 10 `d2`
   through park at `0x01c2` (`CoreEndState 3`).
3. `core3_full_exec`: full `_start` (`0x0000`) to park (`0x01c2`) theorem matching
   `core3FullTrace`.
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

/-! ## 1. Tail Trace Slice & Decode Cert Extractors -/

noncomputable def c3Stages8to10Trace (M : Ecdh4Model) : List CoreStepSpec :=
  let rzW : BitVec 32 := if M.rZero then 0xffffffff#32 else 0#32
  let eqW : BitVec 32 := if M.eqFlag then 0xffffffff#32 else 0#32
  [ [(0x0166#32, none, .fifoPop 2 rzW),
     (0x0168#32, some (true, c3TmpAddr, 4), .pure),
     (0x016a#32, none, .pure), (0x016c#32, none, .pure), (0x016e#32, none, .pure)],
    feFreezeTrace 0x0688#32 0x044c#32 c3Z3 c3Z3 0x0170#32,
    [(0x0170#32, none, .pure), (0x0172#32, none, .pure)],
    isZeroMaskTrace 0x0d4c#32 c3Z3 0x0176#32,
    [(0x0176#32, some (false, c3TmpAddr, 4), .pure),
     (0x0178#32, none, .pure),
     (0x017a#32, some (false, c3ZeroPAddr, 4), .pure),
     (0x017c#32, none, .pure), (0x0180#32, none, .pure),
     (0x0182#32, some (false, c3ZeroQAddr, 4), .pure),
     (0x0184#32, none, .pure), (0x0188#32, none, .pure),
     (0x018a#32, some (true, c3TmpAddr, 4), .pure),
     (0x018c#32, none, .fifoPush 1 eqW),
     (0x018e#32, none, .pure), (0x0190#32, none, .pure), (0x0192#32, none, .pure)],
    copy8Trace 0x0440 0x0d24 c3Z c3ZFin,
    [(0x0194#32, none, .pure), (0x0196#32, none, .pure), (0x0198#32, none, .pure)],
    copy8Trace 0x0440 0x0d24 c3ZOrig c3Z,
    [(0x019a#32, none, .pure), (0x019c#32, none, .pure), (0x019e#32, none, .pure)],
    copy8Trace 0x0440 0x0d24 c3ZsqOrig c3Zsq,
    [(0x01a0#32, none, .pure)], syncAllC3Trace c3Sp 0,
    [(0x01a2#32, none, .pure), (0x01a4#32, none, .pure)],
    c3DblNTrace 1 M.win0Dbl4.accOut M.dbl1A0 [M.dbl1Step],
    [(0x01a6#32, some (false, c3TmpAddr, 4), .pure),
     (0x01a8#32, none, .pure), (0x01ac#32, none, .pure),
     (0x01ae#32, none, .pure), (0x01b0#32, none, .pure)],
    cmov8Trace 0x0446 0x0d34 c3Z c3ZFin,
    [(0x01b2#32, none, .pure)], c3RunSgTrace 0 M.sg2,
    [(0x01b4#32, none, .pure), (0x01b6#32, none, .pure), (0x01b8#32, none, .pure)],
    feSqrCompactTrace 0x0910 0x06e0#32 0x044c#32 c3Sp c3Zsq c3Z 0x01ba#32,
    [(0x01ba#32, none, .pure), (0x01bc#32, none, .pure)],
    push8Trace 0x0380 1 c3Zsq (w8OfNat M.d2),
    [(0x01be#32, none, .pure), (0x01c0#32, none, .pure)],
    evSetTrace 0x03f0 c3ShAddr (4#24 <<< 7) ].flatten

private theorem core3FullTraceOf_split (k py : Nat) (M : Ecdh4Model) :
    core3FullTraceOf k py M =
      c3Stages1to2Trace py M ++ (c3Stages3to4Trace M ++ (c3Stages5to6Trace k M ++
      (c3WinLoopTrace k M.bwd7.tblX M.bwd7.tblY 64 2 ++ c3Stages8to10Trace M))) := by
  unfold core3FullTraceOf c3Stages1to2Trace c3Stages3to4Trace c3Stages5to6Trace c3Stages8to10Trace
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]

private theorem c3_st20_hi :
    decodeSLBlock4 3 0x0156 1 = some c3B_0156 ∧
    decodeSLBlock4 3 0x015c 1 = some c3B_015c ∧
    decodeSLBlock4 3 0x0160 2 = some c3B_0160 ∧
    decodeSLBlock4 3 0x0166 4 = some c3B_0166 ∧
    decodeSLBlock4 3 0x0170 1 = some c3B_0170 ∧
    decodeSLBlock4 3 0x0176 9 = some c3B_0176 ∧
    decodeSLBlock4 3 0x018c 3 = some c3B_018c ∧
    decodeSLBlock4 3 0x0194 2 = some c3B_0194 ∧
    decodeSLBlock4 3 0x019a 2 = some c3B_019a := by
  have h := c3_cert_st20
  simp only [c3Chk_st20, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩,
    _⟩, _⟩, _⟩, _⟩, _⟩, h17⟩, h18⟩, h19⟩, h20⟩, h21⟩, h22⟩, h23⟩, h24⟩, h25⟩
  exact ⟨h17, h18, h19, h20, h21, h22, h23, h24, h25⟩

private theorem c3_st21_hi :
    decodeSLBlock4 3 0x01a2 1 = some c3B_01a2 ∧
    decodeSLBlock4 3 0x01a6 4 = some c3B_01a6 ∧
    decodeSLBlock4 3 0x01b4 2 = some c3B_01b4 ∧
    decodeSLBlock4 3 0x01ba 1 = some c3B_01ba ∧
    decodeSLBlock4 3 0x01be 1 = some c3B_01be ∧
    checkJalAt 3 0x0158 .ra 168 2 = true ∧
    checkJalAt 3 0x015a .ra 314 2 = true ∧
    checkBranchAt 3 0x015e 0 .a0 .x0 8 2 = true ∧
    checkJalAt 3 0x0164 .x0 (-14) 2 = true ∧
    checkJalAt 3 0x016e .ra 1306 2 = true := by
  have h := c3_cert_st21
  simp only [c3Chk_st21, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩,
    _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, h21⟩, h22⟩, h23⟩, h24⟩, h25⟩
  exact ⟨h1, h2, h3, h4, h5, h21, h22, h23, h24, h25⟩

private theorem c3_st22_parts :
    checkJalAt 3 0x0172 .ra 3034 4 = true ∧
    checkJalAt 3 0x0192 .ra 686 2 = true ∧
    checkJalAt 3 0x0198 .ra 680 2 = true ∧
    checkJalAt 3 0x019e .ra 674 2 = true ∧
    checkJalAt 3 0x01a0 .ra 652 2 = true ∧
    checkJalAt 3 0x01a4 .ra 92 2 = true ∧
    checkJalAt 3 0x01b0 .ra 662 2 = true ∧
    checkJalAt 3 0x01b2 .ra 18 2 = true ∧
    checkJalAt 3 0x01b8 .ra 1880 2 = true ∧
    checkJalAt 3 0x01bc .ra 452 2 = true ∧
    checkJalAt 3 0x01c0 .ra 560 2 = true := by
  have h := c3_cert_st22
  simp only [c3Chk_st22, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, _⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

private theorem c3_cmov_not_eq (b : Bool) (x y : Nat) :
    (if ((if b then (0xffffffff#32 : BitVec 32) else 0#32) ^^^ 0xffffffff#32) = 0#32
      then x else y) =
      if b then x else y := by
  cases b <;> rfl

private theorem bv32_c3_neg1_drv : BitVec.setWidth 32 (-1 : Int64).toBitVec = 0xffffffff#32 := by
  decide +kernel

private theorem c3_nat_iterate_succ_drv (f : Fin 3 → Fin 3) (n : Nat) (b : Fin 3) :
    Nat.iterate f n (f b) = Nat.iterate f (n + 1) b := by
  induction n with
  | zero => rfl
  | succ k ih => exact congrArg f ih

private theorem bv32_c3_neg14 :
    (0x0164#32 + BitVec.setWidth 32 (-14 : Int64).toBitVec) &&& ~~~1#32 = 0x0156#32 := by
  decide +kernel

/-! ## 2. Compact Straight-Line Block & Call Helpers -/

private theorem c3_jalRa_step {pc tgtPc : Nat} {ofs : Int64}
    (hjal : checkJalAt 3 pc .ra ofs 2 = true)
    (htgt : (BitVec.ofNat 32 pc + ofs.toBitVec.setWidth 32) &&& ~~~1#32 = BitVec.ofNat 32 tgtPc)
    (hlink : (BitVec.ofNat 32 pc + 2#32) &&& ~~~1#32 = BitVec.ofNat 32 (pc + 2))
    {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 3)) (hnt : c₀.trapped = false)
    (hnp : c₀.pendingWb = none)
    (hpc : c₀.pc = BitVec.ofNat 32 pc) (hsp : c₀.regs.get .sp = c3Sp) :
    CoreObsIoExec 3 [(BitVec.ofNat 32 pc, none, .pure)]
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        im' = im₀ ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = BitVec.ofNat 32 tgtPc ∧ c'.regs.get .sp = c3Sp ∧
        c'.regs.get .ra = BitVec.ofNat 32 (pc + 2)) := by
  obtain ⟨r₀, hr₀⟩ : ∃ r, r = SRegs.ofCore c₀ := ⟨_, rfl⟩
  have hc0 : r₀.toCore (BitVec.ofNat 32 pc) = c₀ := by
    rw [hr₀, ← hpc]; exact SRegs.toCore_ofCore hnt hnp
  exact (jalRaS_exec hjal r₀ im₀ (coreImemLoaded_of_imemMatchesImage 3 him) htgt hlink).conseq
    (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc0.symm, hi⟩) fun _ _ ⟨hc', hi'⟩ => by
      subst hc' hi'; exact ⟨rfl, rfl, rfl, rfl, hr₀ ▸ hsp, rfl⟩

private theorem c3_a0_jalRa_step {pc tgtPc : Nat} {imm ofs : Int64} {v : BitVec 32}
    (hblk : decodeSLBlock4 3 pc 1 = some [(pc, .imm .addi .a0 .x0 imm, 2)])
    (hv : 0#32 + imm.toBitVec.setWidth 32 = v)
    (hjal : checkJalAt 3 (pc + 2) .ra ofs 2 = true)
    (htgt :
      (BitVec.ofNat 32 (pc + 2) + ofs.toBitVec.setWidth 32) &&& ~~~1#32 = BitVec.ofNat 32 tgtPc)
    (hlink : (BitVec.ofNat 32 (pc + 2) + 2#32) &&& ~~~1#32 = BitVec.ofNat 32 (pc + 4))
    {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 3)) (hnt : c₀.trapped = false)
    (hnp : c₀.pendingWb = none)
    (hpc : c₀.pc = BitVec.ofNat 32 pc) (hsp : c₀.regs.get .sp = c3Sp) :
    CoreObsIoExec 3 [(BitVec.ofNat 32 pc, none, .pure), (BitVec.ofNat 32 (pc + 2), none, .pure)]
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        im' = im₀ ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = BitVec.ofNat 32 tgtPc ∧ c'.regs.get .sp = c3Sp ∧
        c'.regs.get .a0 = v ∧ c'.regs.get .ra = BitVec.ofNat 32 (pc + 4)) := by
  obtain ⟨r₀, hr₀⟩ : ∃ r, r = SRegs.ofCore c₀ := ⟨_, rfl⟩
  have hc0 : r₀.toCore (BitVec.ofNat 32 pc) = c₀ := by
    rw [hr₀, ← hpc]; exact SRegs.toCore_ofCore hnt hnp
  have hb := (coreObsIoExec_of_slBlock4S hblk r₀ im₀ []
    (coreImemLoaded_of_imemMatchesImage 3 him) ⟨trivial, trivial⟩).1
  dsimp only [evalSLBlock4S, execMini4S, slBlockEndPc, evalImmOp4, SRegs.get, SRegs.set] at hb
  rw [hv] at hb
  refine (hb.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc0.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun _ _ ⟨hc1, hi1⟩ => ?_)
  subst hc1; rw [hi1]
  exact (jalRaS_exec hjal { r₀ with a0 := v } im₀
    (coreImemLoaded_of_imemMatchesImage 3 him) htgt hlink).conseq (fun _ _ h => h)
    fun _ _ ⟨hc', hi'⟩ => by subst hc' hi'; exact ⟨rfl, rfl, rfl, rfl, hr₀ ▸ hsp, rfl, rfl⟩

private theorem c3_copy8_step {pc : Nat} {o0 o1 jalOfs : Int64} {src dst : BitVec 32}
    (hblk : decodeSLBlock4 3 pc 2 =
      some [(pc, .imm .addi .a0 .sp o0, 2), (pc + 2, .imm .addi .a1 .sp o1, 2)])
    (hp0 : c3Sp + o0.toBitVec.setWidth 32 = src) (hp1 : c3Sp + o1.toBitVec.setWidth 32 = dst)
    (hjal : checkJalAt 3 (pc + 4) .ra jalOfs 2 = true)
    (htgt : (BitVec.ofNat 32 (pc + 4) + jalOfs.toBitVec.setWidth 32) &&& ~~~1#32 = 0x0440#32)
    (hret : (BitVec.ofNat 32 (pc + 4) + 2#32) &&& ~~~1#32 = BitVec.ofNat 32 (pc + 6))
    (hsrcLoc : isLocalWordAddr src ∧ src.toNat + 32 ≤ 0x1000)
    (hdstStk : isCoreStackAddr 3 dst ∧ dst.toNat + 32 ≤ 0x1000)
    (hlo : 900 ≤ dst.toNat / 4)
    (hdisj : src.toNat / 4 + 8 ≤ dst.toNat / 4 ∨ dst.toNat / 4 + 8 ≤ src.toNat / 4)
    {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 3)) (hnt : c₀.trapped = false)
    (hnp : c₀.pendingWb = none)
    (hpc : c₀.pc = BitVec.ofNat 32 pc) (hsp : c₀.regs.get .sp = c3Sp) :
    CoreObsIoExec 3
      ([(BitVec.ofNat 32 pc, none, .pure), (BitVec.ofNat 32 (pc + 2), none, .pure),
        (BitVec.ofNat 32 (pc + 4), none, .pure)] ++
       copy8Trace 0x0440 0x0d24 src dst)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 3) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = BitVec.ofNat 32 (pc + 6) ∧ c'.regs.get .sp = c3Sp ∧
        (imemReadFe8 im' dst).val = (imemReadFe8 im₀ src).val ∧
        imemAgreeOutside im₀ im' (dst.toNat / 4) (dst.toNat / 4 + 8)) := by
  obtain ⟨r₀, hr₀⟩ : ∃ r, r = SRegs.ofCore c₀ := ⟨_, rfl⟩
  have hc0 : r₀.toCore (BitVec.ofNat 32 pc) = c₀ := by
    rw [hr₀, ← hpc]; exact SRegs.toCore_ofCore hnt hnp
  have hb := (coreObsIoExec_of_slBlock4S hblk r₀ im₀ []
    (coreImemLoaded_of_imemMatchesImage 3 him) ⟨trivial, trivial, trivial⟩).1
  dsimp only [evalSLBlock4S, execMini4S, slBlockEndPc, evalImmOp4, SRegs.get, SRegs.set] at hb
  rw [show r₀.sp = c3Sp from hr₀ ▸ hsp, hp0, hp1, show pc + 2 + 2 = pc + 4 by omega] at hb
  refine (hb.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc0.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun _ _ ⟨hc1, hi1⟩ => ?_)
  subst hc1; rw [hi1]
  exact c3_call_copy8 hjal htgt hret him rfl rfl rfl rfl rfl rfl
    hsrcLoc hdstStk hlo hdisj

private theorem c3_blk_0160_gen (imm1 : Int64)
    (hi1 : BitVec.setWidth 32 imm1.toBitVec = 0xffffffff#32)
    (hblk : decodeSLBlock4 3 0x0160 2 = some
      [(0x0160, .imm .addi .a0 .a0 imm1, 2), (0x0162, .sw .a0 .sp 4, 2)])
    (win : Nat) (hwin : 0 < win ∧ win < 64) (r : SRegs) (im : Imem)
    (him : ImemMatchesImage im (imgOfCore 3)) (hsp : r.sp = c3Sp)
    (ha0 : r.a0 = BitVec.ofNat 32 win) :
    CoreObsIoExec 3
      [(0x0160#32, none, .pure), (0x0162#32, some (true, c3IterAddr, 4), .pure)]
      (fun c0 im0 => c0 = r.toCore 0x0160#32 ∧ im0 = im)
      (fun c' im' =>
        ∃ r' : SRegs, c' = r'.toCore 0x0164#32 ∧ r'.sp = c3Sp ∧
          im' = im.writeWord (BitVec.ofNat 10 921) (BitVec.ofNat 32 (win - 1))) := by
  have hdec : BitVec.ofNat 32 win + 0xffffffff#32 = BitVec.ofNat 32 (win - 1) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : win < 2 ^ 32),
      Nat.mod_eq_of_lt (by decide +kernel : 0xffffffff < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : win - 1 < 2 ^ 32),
      show win + 0xffffffff = (win - 1) + 2 ^ 32 by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega : win - 1 < 2 ^ 32)]
  have hstk4 : isCoreStackAddr 3 (c3Sp + BitVec.setWidth 32 (4 : Int64).toBitVec) := by
    unfold isCoreStackAddr coreStackBase c3Sp; decide +kernel
  have hpre : SLBlock4PreS 3
      [(0x0160, .imm .addi .a0 .a0 imm1, 2), (0x0162, .sw .a0 .sp 4, 2)] r im [] := by
    dsimp only [SLBlock4PreS, Mini4PreS, execMini4S, SRegs.get, SRegs.set]
    rw [hsp]; exact ⟨trivial, hstk4, trivial⟩
  have hb := (coreObsIoExec_of_slBlock4S hblk r im []
    (coreImemLoaded_of_imemMatchesImage 3 him) hpre).1
  dsimp only [evalSLBlock4S, execMini4S, slBlockEndPc, evalImmOp4, SRegs.get, SRegs.set] at hb
  rw [hsp, ha0, hi1, hdec,
    show c3Sp + BitVec.setWidth 32 (4 : Int64).toBitVec = c3IterAddr by decide +kernel,
    show BitVec.extractLsb' 2 10 c3IterAddr = BitVec.ofNat 10 921 by decide +kernel] at hb
  exact hb.conseq (fun _ _ h => h) fun _ _ ⟨hc', hi'⟩ => ⟨_, hc', rfl, hi'⟩

private theorem c3_blk_0176_gen (imm1 imm2 : Int64)
    (hi1 : BitVec.setWidth 32 imm1.toBitVec = 0xffffffff#32)
    (hi2 : BitVec.setWidth 32 imm2.toBitVec = 0xffffffff#32)
    (hblk : decodeSLBlock4 3 0x0176 9 = some
      [(0x0176, .lw .a3 .sp 28, 2), (0x0178, .bin .and .a0 .a0 .a3, 2),
       (0x017a, .lw .a3 .sp 24, 2), (0x017c, .imm .xori .a3 .a3 imm1, 4),
       (0x0180, .bin .and .a0 .a0 .a3, 2), (0x0182, .lw .a3 .sp 20, 2),
       (0x0184, .imm .xori .a3 .a3 imm2, 4), (0x0188, .bin .and .a0 .a0 .a3, 2),
       (0x018a, .sw .a0 .sp 28, 2)])
    (z3Z rZ zP zQ : Bool) {c₄ : BioCoreState} {im₄ : Imem}
    (him4 : ImemMatchesImage im₄ (imgOfCore 3)) (hnt4 : c₄.trapped = false)
    (hnp4 : c₄.pendingWb = none) (hpc4 : c₄.pc = 0x0176#32) (hsp4 : c₄.regs.get .sp = c3Sp)
    (ha04 : c₄.regs.get .a0 = if z3Z then 0xffffffff#32 else 0#32)
    (htmp4 : im₄.readWord (BitVec.ofNat 10 927) = if rZ then 0xffffffff#32 else 0#32)
    (hzp4 : im₄.readWord (BitVec.ofNat 10 926) = if zP then 0xffffffff#32 else 0#32)
    (hzq4 : im₄.readWord (BitVec.ofNat 10 925) = if zQ then 0xffffffff#32 else 0#32) :
    let eqW : BitVec 32 := if (z3Z && rZ && !zP && !zQ) then 0xffffffff#32 else 0#32
    CoreObsIoExec 3
      [(0x0176#32, some (false, c3TmpAddr, 4), .pure), (0x0178#32, none, .pure),
       (0x017a#32, some (false, c3ZeroPAddr, 4), .pure), (0x017c#32, none, .pure),
       (0x0180#32, none, .pure), (0x0182#32, some (false, c3ZeroQAddr, 4), .pure),
       (0x0184#32, none, .pure), (0x0188#32, none, .pure),
       (0x018a#32, some (true, c3TmpAddr, 4), .pure)]
      (fun c im => c = c₄ ∧ im = im₄)
      (fun c' im' =>
        ∃ r₅ : SRegs, c' = r₅.toCore 0x018c#32 ∧ r₅.sp = c3Sp ∧ r₅.a0 = eqW ∧
          im' = im₄.writeWord (BitVec.ofNat 10 927) eqW) := by
  dsimp only
  obtain ⟨r₄, hr₄⟩ : ∃ r, r = SRegs.ofCore c₄ := ⟨_, rfl⟩
  have hc4 : r₄.toCore 0x0176#32 = c₄ := by rw [hr₄, ← hpc4]; exact SRegs.toCore_ofCore hnt4 hnp4
  have hsp4' : r₄.sp = c3Sp := hr₄ ▸ hsp4
  have ha04' : r₄.a0 = if z3Z then 0xffffffff#32 else 0#32 := hr₄ ▸ ha04
  have hloc28 : isLocalWordAddr (c3Sp + BitVec.setWidth 32 (28 : Int64).toBitVec) := by
    unfold isLocalWordAddr c3Sp; decide +kernel
  have hloc24 : isLocalWordAddr (c3Sp + BitVec.setWidth 32 (24 : Int64).toBitVec) := by
    unfold isLocalWordAddr c3Sp; decide +kernel
  have hloc20 : isLocalWordAddr (c3Sp + BitVec.setWidth 32 (20 : Int64).toBitVec) := by
    unfold isLocalWordAddr c3Sp; decide +kernel
  have hstk28 : isCoreStackAddr 3 (c3Sp + BitVec.setWidth 32 (28 : Int64).toBitVec) := by
    unfold isCoreStackAddr coreStackBase c3Sp; decide +kernel
  have hpre : SLBlock4PreS 3
      [(0x0176, .lw .a3 .sp 28, 2), (0x0178, .bin .and .a0 .a0 .a3, 2),
       (0x017a, .lw .a3 .sp 24, 2), (0x017c, .imm .xori .a3 .a3 imm1, 4),
       (0x0180, .bin .and .a0 .a0 .a3, 2), (0x0182, .lw .a3 .sp 20, 2),
       (0x0184, .imm .xori .a3 .a3 imm2, 4), (0x0188, .bin .and .a0 .a0 .a3, 2),
       (0x018a, .sw .a0 .sp 28, 2)] r₄ im₄ [] := by
    dsimp only [SLBlock4PreS, Mini4PreS, execMini4S, SRegs.get, SRegs.set]
    rw [hsp4']
    exact ⟨hloc28, trivial, hloc24, trivial, trivial, hloc20, trivial, trivial, hstk28, trivial⟩
  have hb4 := (coreObsIoExec_of_slBlock4S hblk r₄ im₄ []
    (coreImemLoaded_of_imemMatchesImage 3 him4) hpre).1
  dsimp only [evalSLBlock4S, execMini4S, slBlockEndPc, evalImmOp4, evalBinOp4,
    SRegs.get, SRegs.set] at hb4
  rw [hsp4', ha04', hi1, hi2,
    show c3Sp + BitVec.setWidth 32 (28 : Int64).toBitVec = c3TmpAddr by decide +kernel,
    show c3Sp + BitVec.setWidth 32 (24 : Int64).toBitVec = c3ZeroPAddr by decide +kernel,
    show c3Sp + BitVec.setWidth 32 (20 : Int64).toBitVec = c3ZeroQAddr by decide +kernel,
    show BitVec.extractLsb' 2 10 c3TmpAddr = BitVec.ofNat 10 927 by decide +kernel,
    show BitVec.extractLsb' 2 10 c3ZeroPAddr = BitVec.ofNat 10 926 by decide +kernel,
    show BitVec.extractLsb' 2 10 c3ZeroQAddr = BitVec.ofNat 10 925 by decide +kernel,
    htmp4, hzp4, hzq4,
    show (((if z3Z then 0xffffffff#32 else 0#32) &&&
      (if rZ then 0xffffffff#32 else 0#32)) &&&
      ((if zP then 0xffffffff#32 else 0#32) ^^^ 0xffffffff#32)) &&&
      ((if zQ then 0xffffffff#32 else 0#32) ^^^ 0xffffffff#32) =
      if (z3Z && rZ && !zP && !zQ) then 0xffffffff#32 else 0#32 by
        cases z3Z <;> cases rZ <;> cases zP <;> cases zQ <;> decide +kernel] at hb4
  exact hb4.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc4.symm, hi⟩) fun _ _ ⟨hc', hi'⟩ =>
    ⟨_, hc', rfl, rfl, hi'⟩

private theorem c3_blk_01a6_gen (imm1 : Int64)
    (hi1 : BitVec.setWidth 32 imm1.toBitVec = 0xffffffff#32)
    (hblk : decodeSLBlock4 3 0x01a6 4 = some
      [(0x01a6, .lw .t0 .sp 28, 2), (0x01a8, .imm .xori .t0 .t0 imm1, 4),
       (0x01ac, .imm .addi .a0 .sp 224, 2), (0x01ae, .imm .addi .a1 .sp 128, 2)])
    (eqW : BitVec 32) {c15 : BioCoreState} {im15 : Imem}
    (him15 : ImemMatchesImage im15 (imgOfCore 3)) (hnt15 : c15.trapped = false)
    (hnp15 : c15.pendingWb = none) (hpc15 : c15.pc = 0x01a6#32) (hsp15 : c15.regs.get .sp = c3Sp)
    (htmp15 : im15.readWord (BitVec.ofNat 10 927) = eqW) :
    CoreObsIoExec 3
      [(0x01a6#32, some (false, c3TmpAddr, 4), .pure), (0x01a8#32, none, .pure),
       (0x01ac#32, none, .pure), (0x01ae#32, none, .pure)]
      (fun c im => c = c15 ∧ im = im15)
      (fun c' im' =>
        im' = im15 ∧ c'.trapped = false ∧ c'.pendingWb = none ∧ c'.pc = 0x01b0#32 ∧
        c'.regs.get .sp = c3Sp ∧ c'.regs.get .a0 = c3Z ∧ c'.regs.get .a1 = c3ZFin ∧
        c'.regs.get .t0 = eqW ^^^ 0xffffffff#32) := by
  obtain ⟨r15, hr15⟩ : ∃ r, r = SRegs.ofCore c15 := ⟨_, rfl⟩
  have hc15 : r15.toCore 0x01a6#32 = c15 := by
    rw [hr15, ← hpc15]; exact SRegs.toCore_ofCore hnt15 hnp15
  have hsp15' : r15.sp = c3Sp := hr15 ▸ hsp15
  have hloc28 : isLocalWordAddr (c3Sp + BitVec.setWidth 32 (28 : Int64).toBitVec) := by
    unfold isLocalWordAddr c3Sp; decide +kernel
  have hpre : SLBlock4PreS 3
      [(0x01a6, .lw .t0 .sp 28, 2), (0x01a8, .imm .xori .t0 .t0 imm1, 4),
       (0x01ac, .imm .addi .a0 .sp 224, 2), (0x01ae, .imm .addi .a1 .sp 128, 2)] r15 im15 [] := by
    dsimp only [SLBlock4PreS, Mini4PreS, execMini4S, SRegs.get, SRegs.set]
    rw [hsp15']; exact ⟨hloc28, trivial, trivial, trivial, trivial⟩
  have hb15 := (coreObsIoExec_of_slBlock4S hblk r15 im15 []
    (coreImemLoaded_of_imemMatchesImage 3 him15) hpre).1
  dsimp only [evalSLBlock4S, execMini4S, slBlockEndPc, evalImmOp4, SRegs.get, SRegs.set] at hb15
  rw [hsp15', hi1,
    show c3Sp + BitVec.setWidth 32 (28 : Int64).toBitVec = c3TmpAddr by decide +kernel,
    show BitVec.extractLsb' 2 10 c3TmpAddr = BitVec.ofNat 10 927 by decide +kernel, htmp15,
    show c3Sp + BitVec.setWidth 32 (224 : Int64).toBitVec = c3Z by decide +kernel,
    show c3Sp + BitVec.setWidth 32 (128 : Int64).toBitVec = c3ZFin by decide +kernel] at hb15
  exact hb15.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc15.symm, hi⟩) fun _ _ ⟨hc', hi'⟩ => by
    subst hc' hi'; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 3. Stage 7 Main 64-Window Loop (`0x0156..0x0166`) -/

private theorem c3_win_iter_exec (b : Fin 3) (win k : Nat) (tblX tblY : Nat → Nat)
    (acc : Ecdh4Acc) (hwin : win < 64) (hacc : AccLt acc)
    (htX : ∀ i, tblX i < 2 ^ 256) (htY : ∀ i < 8, tblY i < p256)
    {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 3)) (hnt : c₀.trapped = false)
    (hnp : c₀.pendingWb = none)
    (hpc : c₀.pc = 0x0156#32) (hsp : c₀.regs.get .sp = c3Sp)
    (hsh : im₀.readWord (BitVec.ofNat 10 920) = BitVec.ofNat 32 (bankSh b))
    (hit : im₀.readWord (BitVec.ofNat 10 921) = BitVec.ofNat 32 win)
    (hz : (imemReadFe8 im₀ c3Z).val = acc.z) (hzsq : (imemReadFe8 im₀ c3Zsq).val = acc.zsq) :
    let d4 := mkDbl4 k win tblX tblY acc
    let m := mkMadd d4.accOut d4.qx d4.qy d4.zeroQ
    CoreObsIoExec 3 (c3WinTrace b acc d4 m (win == 0))
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 3) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = (if win = 0 then 0x0166#32 else 0x0156#32) ∧ c'.regs.get .sp = c3Sp ∧
        im'.readWord (BitVec.ofNat 10 920) = BitVec.ofNat 32 (bankSh (nextBank3 b)) ∧
        (win ≠ 0 → im'.readWord (BitVec.ofNat 10 921) = BitVec.ofNat 32 (win - 1)) ∧
        im'.readWord (BitVec.ofNat 10 925) = (if m.zeroQ then 0xffffffff#32 else 0#32) ∧
        im'.readWord (BitVec.ofNat 10 926) = (if m.zeroP then 0xffffffff#32 else 0#32) ∧
        (imemReadFe8 im' c3ZOrig).val = d4.accOut.z ∧
        (imemReadFe8 im' c3ZsqOrig).val = d4.accOut.zsq ∧
        (imemReadFe8 im' c3Z3).val = m.z3 ∧
        (imemReadFe8 im' c3Z).val = m.accOut.z ∧ (imemReadFe8 im' c3Zsq).val = m.accOut.zsq) := by
  dsimp only
  let d4 := mkDbl4 k win tblX tblY acc
  let m := mkMadd d4.accOut d4.qx d4.qy d4.zeroQ
  have hd4Lt := mkDbl4_lt k win tblX tblY acc htX htY
  have hnb : next2Bank3 (next2Bank3 b) = nextBank3 b := by
    rcases fin3_cases b with rfl | rfl | rfl <;> rfl
  unfold c3WinTrace
  simp only [List.flatten_cons, List.flatten_nil,
    List.cons_append, List.nil_append, List.append_nil]
  refine (c3_a0_jalRa_step (tgtPc := 0x0200) (v := 4#32) c3_st20_hi.1 (by decide +kernel)
    c3_st21_hi.2.2.2.2.2.1 (by decide +kernel) (by decide +kernel) him hnt hnp hpc hsp).trans
    (coreObsIoExec_pointwise fun _ _ ⟨hi2, hnt2, hnp2, hpc2, hsp2, ha02, hra2⟩ => ?_)
  subst hi2
  refine (c3_do_dbl4_exec b k win tblX tblY acc 0x015a#32 hacc.1 hacc.2.1
    him hnt2 hnp2 hpc2 hsp2 hra2 ha02 hsh hz hzsq).trans
    (coreObsIoExec_pointwise
      fun c₃ im₃ ⟨him3, hnt3, hnp3, hpc3, hsp3, hsh3, hz3, hzsq3, hpr3⟩ => ?_)
  have hpc3' : c₃.pc = 0x015a#32 := by rw [hpc3]; decide +kernel
  have hit3 := (hpr3 921 (by decide +kernel) (.inl rfl)).trans hit
  refine (c3_jalRa_step (tgtPc := 0x0294) c3_st21_hi.2.2.2.2.2.2.1 (by decide +kernel)
    (by decide +kernel) him3 hnt3 hnp3 hpc3' hsp3).trans
    (coreObsIoExec_pointwise fun _ _ ⟨hi4, hnt4, hnp4, hpc4, hsp4, hra4⟩ => ?_)
  subst hi4
  refine (c3_do_madd_exec (next2Bank3 b) d4.accOut d4.qx d4.qy d4.zeroQ 0x015c#32
    hd4Lt.2.2.2.1 hd4Lt.2.2.2.2.1 hd4Lt.2.2.2.2.2.2
    him3 hnt4 hnp4 hpc4 hsp4 hra4 hsh3 hz3 hzsq3).trans
    (coreObsIoExec_pointwise fun c₅ im₅ ⟨him5, hnt5, hnp5, hpc5, hsp5, hsh5, hit5, hzq5, hzp5,
      hzo5, hzsqo5, hz3_5, hz5, hzsq5⟩ => ?_)
  rw [hnb] at hsh5; rw [hit3] at hit5
  have hpc5' : c₅.pc = 0x015c#32 := by rw [hpc5]; decide +kernel
  obtain ⟨r₅, hr₅⟩ : ∃ r, r = SRegs.ofCore c₅ := ⟨_, rfl⟩
  have hc5 : r₅.toCore 0x015c#32 = c₅ := by rw [hr₅, ← hpc5']; exact SRegs.toCore_ofCore hnt5 hnp5
  have hsp5' : r₅.sp = c3Sp := hr₅ ▸ hsp5
  have hloc4 : isLocalWordAddr (c3Sp + BitVec.setWidth 32 (4 : Int64).toBitVec) := by
    unfold isLocalWordAddr c3Sp; decide +kernel
  have hpre5 : SLBlock4PreS 3 c3B_015c r₅ im₅ [] := by
    dsimp only [SLBlock4PreS, c3B_015c, Mini4PreS, SRegs.get]; rw [hsp5']; exact ⟨hloc4, trivial⟩
  have hb5 := (coreObsIoExec_of_slBlock4S c3_st20_hi.2.1 r₅ im₅ []
    (coreImemLoaded_of_imemMatchesImage 3 him5) hpre5).1
  dsimp only [evalSLBlock4S, c3B_015c, execMini4S, slBlockEndPc, SRegs.get, SRegs.set] at hb5
  rw [hsp5', show c3Sp + BitVec.setWidth 32 (4 : Int64).toBitVec = c3IterAddr by decide +kernel,
    show BitVec.extractLsb' 2 10 c3IterAddr = BitVec.ofNat 10 921 by decide +kernel, hit5] at hb5
  refine (hb5.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc5.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun _ _ ⟨hc6, hi6⟩ => ?_)
  subst hc6; rw [hi6]
  by_cases hw0 : win = 0
  · subst hw0
    simp only [beq_self_eq_true, ↓reduceIte]
    refine (branchS_exec c3_st21_hi.2.2.2.2.2.2.2.1 { r₅ with sp := c3Sp, a0 := 0#32 } im₅
      (coreImemLoaded_of_imemMatchesImage 3 him5) (taken := true) (nextPc := 0x0166)
      (by dsimp only [SRegs.get]; decide +kernel) (by decide +kernel)).conseq
      (fun _ _ h => h) fun _ _ ⟨hc', hi'⟩ => ?_
    subst hc' hi'
    exact ⟨him5, rfl, rfl, rfl, rfl, hsh5, fun h => absurd rfl h, hzq5, hzp5, hzo5, hzsqo5,
      hz3_5, hz5, hzsq5⟩
  · simp only [beq_false_of_ne hw0, Bool.false_eq_true, ↓reduceIte, hw0]
    have hntk : evalBrCond 0 (BitVec.ofNat 32 win) 0#32 = false := by
      simp only [evalBrCond, beq_eq_false_iff_ne]
      intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
    refine (branchS_exec c3_st21_hi.2.2.2.2.2.2.2.1
      { r₅ with sp := c3Sp, a0 := BitVec.ofNat 32 win } im₅
      (coreImemLoaded_of_imemMatchesImage 3 him5) (taken := false) (nextPc := 0x0160)
      (by dsimp only [SRegs.get]; exact hntk) (by decide +kernel)).trans
        (coreObsIoExec_pointwise fun _ _ ⟨hc7, hi7⟩ => ?_)
    subst hc7; rw [hi7]
    refine (c3_blk_0160_gen (-1) bv32_c3_neg1_drv c3_st20_hi.2.2.1 win ⟨by omega, hwin⟩
      { r₅ with sp := c3Sp, a0 := BitVec.ofNat 32 win } im₅ him5 rfl rfl).trans
      (coreObsIoExec_pointwise fun _ _ ⟨r₈, hc8, hsp8, him8Eq⟩ => ?_)
    subst hc8 him8Eq
    have hag8 := c3_writeWord_agree im₅ 921 (BitVec.ofNat 32 (win - 1)) (by decide +kernel)
    have him8 := c3_imem_preserve him5 hag8 (by decide +kernel)
    refine (jal0S_exec c3_st21_hi.2.2.2.2.2.2.2.2.1 r₈ _
      (coreImemLoaded_of_imemMatchesImage 3 him8) (tgtPc := 0x0156) bv32_c3_neg14).conseq
      (fun _ _ h => h) fun _ _ ⟨hc', hi'⟩ => ?_
    subst hc' hi'
    exact ⟨him8, rfl, rfl, rfl, hsp8,
      (hag8 920 (by decide +kernel) (.inl (by decide +kernel))).trans hsh5,
      fun _ => WordMem.readWord_writeWord_same ..,
      (hag8 925 (by decide +kernel) (.inr (by decide +kernel))).trans hzq5,
      (hag8 926 (by decide +kernel) (.inr (by decide +kernel))).trans hzp5,
      by rw [c3_readFe8_of_agree hag8 (by decide +kernel) (by decide +kernel)
        (.inr (by decide +kernel)), hzo5],
      by rw [c3_readFe8_of_agree hag8 (by decide +kernel) (by decide +kernel)
        (.inr (by decide +kernel)), hzsqo5],
      by rw [c3_readFe8_of_agree hag8 (by decide +kernel) (by decide +kernel)
        (.inr (by decide +kernel)), hz3_5],
      by rw [c3_readFe8_of_agree hag8 (by decide +kernel) (by decide +kernel)
        (.inr (by decide +kernel)), hz5],
      by rw [c3_readFe8_of_agree hag8 (by decide +kernel) (by decide +kernel)
        (.inr (by decide +kernel)), hzsq5]⟩

private theorem c3_win_loop_exec (k : Nat) (tblX tblY : Nat → Nat)
    (htX : ∀ i, tblX i < 2 ^ 256) (htY : ∀ i < 8, tblY i < p256) :
    ∀ (rem : Nat) (b : Fin 3) {c₀ : BioCoreState} {im₀ : Imem},
      rem < 64 →
      ImemMatchesImage im₀ (imgOfCore 3) → c₀.trapped = false → c₀.pendingWb = none →
      c₀.pc = 0x0156#32 → c₀.regs.get .sp = c3Sp →
      im₀.readWord (BitVec.ofNat 10 920) = BitVec.ofNat 32 (bankSh b) →
      im₀.readWord (BitVec.ofNat 10 921) = BitVec.ofNat 32 rem →
      (imemReadFe8 im₀ c3Z).val = (ecdh4MainAcc k tblX tblY (63 - rem)).z →
      (imemReadFe8 im₀ c3Zsq).val = (ecdh4MainAcc k tblX tblY (63 - rem)).zsq →
      CoreObsIoExec 3 (c3WinLoopTrace k tblX tblY (rem + 1) b)
        (fun c im => c = c₀ ∧ im = im₀)
        (fun c' im' =>
          let d4 := mkDbl4 k 0 tblX tblY (ecdh4MainAcc k tblX tblY 63)
          let m := mkMadd d4.accOut d4.qx d4.qy d4.zeroQ
          ImemMatchesImage im' (imgOfCore 3) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
          c'.pc = 0x0166#32 ∧ c'.regs.get .sp = c3Sp ∧
          im'.readWord (BitVec.ofNat 10 920) =
            BitVec.ofNat 32 (bankSh (Nat.iterate nextBank3 (rem + 1) b)) ∧
          im'.readWord (BitVec.ofNat 10 925) = (if m.zeroQ then 0xffffffff#32 else 0#32) ∧
          im'.readWord (BitVec.ofNat 10 926) = (if m.zeroP then 0xffffffff#32 else 0#32) ∧
          (imemReadFe8 im' c3ZOrig).val = d4.accOut.z ∧
          (imemReadFe8 im' c3ZsqOrig).val = d4.accOut.zsq ∧
          (imemReadFe8 im' c3Z3).val = m.z3 ∧
          (imemReadFe8 im' c3Z).val = m.accOut.z ∧ (imemReadFe8 im' c3Zsq).val = m.accOut.zsq)
  | 0, b, c₀, im₀, _, him, hnt, hnp, hpc, hsp, hsh, hit, hz, hzsq => by
    dsimp only [c3WinLoopTrace]
    rw [List.append_nil]
    exact (c3_win_iter_exec b 0 k tblX tblY (ecdh4MainAcc k tblX tblY 63) (by decide +kernel)
      (ecdh4MainAcc_lt k tblX tblY htX htY 63) htX htY him hnt hnp hpc hsp hsh hit hz hzsq).conseq
      (fun _ _ h => h) fun _ _ ⟨him1, hnt1, hnp1, hpc1, hsp1, hsh1, _, hzq1, hzp1,
        hzo1, hzsqo1, hz3_1, hz1, hzsq1⟩ =>
      ⟨him1, hnt1, hnp1, by simpa using hpc1, hsp1, hsh1, hzq1, hzp1,
        hzo1, hzsqo1, hz3_1, hz1, hzsq1⟩
  | rem + 1, b, c₀, im₀, hlt, him, hnt, hnp, hpc, hsp, hsh, hit, hz, hzsq => by
    change CoreObsIoExec 3
      (let d := 63 - (rem + 1)
       let acc := ecdh4MainAcc k tblX tblY d
       let d4 := mkDbl4 k (63 - d) tblX tblY acc
       let m := mkMadd d4.accOut d4.qx d4.qy d4.zeroQ
       c3WinTrace b acc d4 m (rem + 1 == 0) ++
         c3WinLoopTrace k tblX tblY (rem + 1) (nextBank3 b)) _ _
    dsimp only
    rw [show 63 - (63 - (rem + 1)) = rem + 1 by omega]
    refine (c3_win_iter_exec b (rem + 1) k tblX tblY (ecdh4MainAcc k tblX tblY (63 - (rem + 1)))
      hlt (ecdh4MainAcc_lt k tblX tblY htX htY (63 - (rem + 1))) htX htY
      him hnt hnp hpc hsp hsh hit hz hzsq).trans
      (coreObsIoExec_pointwise fun _ _ ⟨him1, hnt1, hnp1, hpc1, hsp1, hsh1, hit1,
        _, _, _, _, _, hz1, hzsq1⟩ => ?_)
    have hne : rem + 1 ≠ 0 := Nat.succ_ne_zero rem
    have hnextAcc : (mkMadd (mkDbl4 k (rem + 1) tblX tblY
        (ecdh4MainAcc k tblX tblY (63 - (rem + 1)))).accOut
        (mkDbl4 k (rem + 1) tblX tblY (ecdh4MainAcc k tblX tblY (63 - (rem + 1)))).qx
        (mkDbl4 k (rem + 1) tblX tblY (ecdh4MainAcc k tblX tblY (63 - (rem + 1)))).qy
        (mkDbl4 k (rem + 1) tblX tblY (ecdh4MainAcc k tblX tblY (63 - (rem + 1)))).zeroQ).accOut =
        ecdh4MainAcc k tblX tblY (63 - rem) := by
      rw [show 63 - rem = (63 - (rem + 1)) + 1 by omega]
      dsimp only [ecdh4MainAcc]
      rw [show 63 - (63 - (rem + 1)) = rem + 1 by omega]
    rw [hnextAcc] at hz1 hzsq1
    exact (c3_win_loop_exec k tblX tblY htX htY rem (nextBank3 b) (by omega)
      him1 hnt1 hnp1 (by simpa [hne] using hpc1) hsp1 hsh1 (hit1 hne) hz1 hzsq1).conseq
      (fun _ _ h => h) fun _ _ ⟨him', hnt', hnp', hpc', hsp', hsh', hzq', hzp', hzo', hzsqo',
        hz3', hz', hzsq'⟩ =>
      ⟨him', hnt', hnp', hpc', hsp', c3_nat_iterate_succ_drv nextBank3 (rem + 1) b ▸ hsh',
        hzq', hzp', hzo', hzsqo', hz3', hz', hzsq'⟩

/-! ## 4. Stages 8–10 (`0x0166..0x01c2`) -/

private theorem c3_stage10_d2_exec (M : Ecdh4Model) (hD2 : M.d2 = ecdh4Sqr M.sg2.dOut)
    {c19 : BioCoreState} {im19 : Imem}
    (him19 : ImemMatchesImage im19 (imgOfCore 3)) (hnt19 : c19.trapped = false)
    (hnp19 : c19.pendingWb = none) (hpc19 : c19.pc = 0x01b4#32) (hsp19 : c19.regs.get .sp = c3Sp)
    (hsh19 : im19.readWord (BitVec.ofNat 10 920) = BitVec.ofNat 32 (bankSh 1))
    (hz19 : (imemReadFe8 im19 c3Z).val = M.sg2.dOut) :
    CoreObsIoExec 3
      ([(0x01b4#32, none, .pure), (0x01b6#32, none, .pure), (0x01b8#32, none, .pure)] ++
       feSqrCompactTrace 0x0910 0x06e0#32 0x044c#32 c3Sp c3Zsq c3Z 0x01ba#32 ++
       [(0x01ba#32, none, .pure), (0x01bc#32, none, .pure)] ++
       push8Trace 0x0380 1 c3Zsq (w8OfNat M.d2) ++
       [(0x01be#32, none, .pure), (0x01c0#32, none, .pure)] ++
       evSetTrace 0x03f0 c3ShAddr (4#24 <<< 7))
      (fun c im => c = c19 ∧ im = im19)
      (fun c' im' => CoreEndState 3 c' im' ∧ ImemMatchesImage im' (imgOfCore 3)) := by
  simp only [List.cons_append, List.nil_append, List.append_assoc]
  obtain ⟨r19, hr19⟩ : ∃ r, r = SRegs.ofCore c19 := ⟨_, rfl⟩
  have hc19 : r19.toCore 0x01b4#32 = c19 := by
    rw [hr19, ← hpc19]
    exact SRegs.toCore_ofCore hnt19 hnp19
  have hb19 := (coreObsIoExec_of_slBlock4S c3_st21_hi.2.2.1 r19 im19 []
    (coreImemLoaded_of_imemMatchesImage 3 him19) ⟨trivial, trivial, trivial⟩).1
  dsimp only [evalSLBlock4S, c3B_01b4, execMini4S,
    slBlockEndPc, evalImmOp4, SRegs.get, SRegs.set] at hb19
  rw [show r19.sp = c3Sp from hr19 ▸ hsp19,
    show c3Sp + BitVec.setWidth 32 (256 : Int64).toBitVec = c3Zsq by decide +kernel,
    show c3Sp + BitVec.setWidth 32 (224 : Int64).toBitVec = c3Z by decide +kernel] at hb19
  refine (hb19.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc19.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun _ _ ⟨hc20, hi20⟩ => ?_)
  subst hc20 hi20
  refine (c3_call_feSqr c3_st22_parts.2.2.2.2.2.2.2.2.1 (by decide +kernel) (by decide +kernel)
    (outPtr := c3Zsq) (xPtr := c3Z) him19 rfl rfl rfl rfl rfl rfl c3_stack_zsq
    (by decide +kernel) ⟨c3_local_of_stack c3_stack_z.1, c3_stack_z.2⟩).trans
    (coreObsIoExec_pointwise fun c21 im21 ⟨him21, hnt21, hnp21, hpc21, hsp21, hd2_21, hag21⟩ => ?_)
  rw [hz19, ← hD2] at hd2_21
  have hd2W : imemReadWords im21 c3Zsq 8 = w8OfNat M.d2 := by
    rw [← imemReadFe8_toList,
      fe8_eq_of_val_eq (hd2_21.trans (fe8OfNat_val _ (hD2 ▸ ecdh4Sqr_lt _)).symm),
      fe8OfNat_toList]
  have hsh21 :=
    (hag21 920 (by decide +kernel) (.inr (by decide +kernel))
      (.inl (by decide +kernel))).trans hsh19
  obtain ⟨r21, hr21⟩ : ∃ r, r = SRegs.ofCore c21 := ⟨_, rfl⟩
  have hc21 : r21.toCore 0x01ba#32 = c21 := by
    rw [hr21, ← hpc21]
    exact SRegs.toCore_ofCore hnt21 hnp21
  have hb21 := (coreObsIoExec_of_slBlock4S c3_st21_hi.2.2.2.1 r21 im21 []
    (coreImemLoaded_of_imemMatchesImage 3 him21) ⟨trivial, trivial⟩).1
  dsimp only [evalSLBlock4S, c3B_01ba, execMini4S,
    slBlockEndPc, evalImmOp4, SRegs.get, SRegs.set] at hb21
  rw [show r21.sp = c3Sp from hr21 ▸ hsp21,
    show c3Sp + BitVec.setWidth 32 (256 : Int64).toBitVec = c3Zsq by decide +kernel] at hb21
  refine (hb21.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc21.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun _ _ ⟨hc22, hi22⟩ => ?_)
  subst hc22 hi22
  refine (c3_call_push8 c3_push8_f1_cert c3_st22_parts.2.2.2.2.2.2.2.2.2.1 (by decide +kernel)
    (by decide +kernel) (ptr := c3Zsq) him21 rfl rfl rfl rfl rfl hd2W
    ⟨c3_local_of_stack c3_stack_zsq.1, c3_stack_zsq.2⟩).trans
    (coreObsIoExec_pointwise fun c23 im23 ⟨hi23, him23, hnt23, hnp23, hpc23, hsp23⟩ => ?_)
  subst hi23
  obtain ⟨r23, hr23⟩ : ∃ r, r = SRegs.ofCore c23 := ⟨_, rfl⟩
  have hc23 : r23.toCore 0x01be#32 = c23 := by
    rw [hr23, ← hpc23]
    exact SRegs.toCore_ofCore hnt23 hnp23
  have hsp23' : ({ r23 with a3 := 4#32 }.toCore 0x01c0#32).regs.get .sp = c3Sp := hr23 ▸ hsp23
  have hb23 := (coreObsIoExec_of_slBlock4S c3_st21_hi.2.2.2.2.1 r23 im23 []
    (coreImemLoaded_of_imemMatchesImage 3 him23) ⟨trivial, trivial⟩).1
  dsimp only [evalSLBlock4S, c3B_01be, execMini4S,
    slBlockEndPc, evalImmOp4, SRegs.get, SRegs.set] at hb23
  rw [show 0#32 + BitVec.setWidth 32 (4 : Int64).toBitVec = 4#32 by decide +kernel] at hb23
  refine (hb23.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc23.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun _ _ ⟨hc24, hi24⟩ => ?_)
  subst hc24; rw [hi24]
  exact (c3_call_evSet c3_st22_parts.2.2.2.2.2.2.2.2.2.2 (by decide +kernel) (by decide +kernel)
    4#32 4#24 1 (by decide +kernel) him23 rfl rfl rfl hsp23' rfl hsh21).conseq
    (fun _ _ h => h) fun _ _ ⟨hi', him', hnt', hnp', hpc', _⟩ =>
    ⟨coreEndState_of_park (cid := 3) (by decide +kernel)
      (coreImemLoaded_of_imemMatchesImage 3 him') hnt' hnp' hpc', him'⟩

private theorem c3_stages8to10_exec (M : Ecdh4Model)
    (hw0Acc : AccLt M.win0Dbl4.accOut)
    (hZ3Zero : M.z3Zero = decide (ecdh4Freeze M.win0Madd.z3 = 0))
    (hEqFlag : M.eqFlag = (M.z3Zero && M.rZero && !M.win0Madd.zeroP && !M.win0Madd.zeroQ))
    (hDbl1A0 : M.dbl1A0 = ecdh4Mul (calcAPre M.win0Dbl4.accOut.x M.win0Dbl4.accOut.zsq).1
      (calcAPre M.win0Dbl4.accOut.x M.win0Dbl4.accOut.zsq).2)
    (hDbl1 : M.dbl1Step = mkDblStep M.win0Dbl4.accOut M.dbl1A0 false)
    (hZFin : M.zFin = (if M.eqFlag then M.dbl1Step.zNew else M.win0Madd.accOut.z))
    (hSg2 : M.sg2 = mkSgRun M.zFin constE0Fin)
    (hD2 : M.d2 = ecdh4Sqr M.sg2.dOut)
    {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 3)) (hnt : c₀.trapped = false)
    (hnp : c₀.pendingWb = none)
    (hpc : c₀.pc = 0x0166#32) (hsp : c₀.regs.get .sp = c3Sp)
    (hsh : im₀.readWord (BitVec.ofNat 10 920) = BitVec.ofNat 32 (bankSh 0))
    (hzq : im₀.readWord (BitVec.ofNat 10 925) = if M.win0Madd.zeroQ then 0xffffffff#32 else 0#32)
    (hzp : im₀.readWord (BitVec.ofNat 10 926) = if M.win0Madd.zeroP then 0xffffffff#32 else 0#32)
    (hzo : (imemReadFe8 im₀ c3ZOrig).val = M.win0Dbl4.accOut.z)
    (hzsqo : (imemReadFe8 im₀ c3ZsqOrig).val = M.win0Dbl4.accOut.zsq)
    (hz3 : (imemReadFe8 im₀ c3Z3).val = M.win0Madd.z3)
    (hz : (imemReadFe8 im₀ c3Z).val = M.win0Madd.accOut.z) :
    CoreObsIoExec 3 (c3Stages8to10Trace M)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' => CoreEndState 3 c' im' ∧ ImemMatchesImage im' (imgOfCore 3)) := by
  let rzW : BitVec 32 := if M.rZero then 0xffffffff#32 else 0#32
  let eqW : BitVec 32 := if M.eqFlag then 0xffffffff#32 else 0#32
  unfold c3Stages8to10Trace
  simp only [List.flatten_cons, List.flatten_nil,
    List.cons_append, List.nil_append, List.append_nil]
  obtain ⟨r₀, hr₀⟩ : ∃ r, r = SRegs.ofCore c₀ := ⟨_, rfl⟩
  have hc0 : r₀.toCore 0x0166#32 = c₀ := by rw [hr₀, ← hpc]; exact SRegs.toCore_ofCore hnt hnp
  have hsp0 : r₀.sp = c3Sp := hr₀ ▸ hsp
  have hstk28 : isCoreStackAddr 3 (c3Sp + BitVec.setWidth 32 (28 : Int64).toBitVec) := by
    unfold isCoreStackAddr coreStackBase c3Sp; decide +kernel
  have hpre0 : SLBlock4PreS 3 c3B_0166 r₀ im₀ [rzW] := by
    dsimp only [SLBlock4PreS, c3B_0166, Mini4PreS, execMini4S, SRegs.get, SRegs.set]
    rw [hsp0]; exact ⟨List.cons_ne_nil _ _, hstk28, trivial, trivial, trivial⟩
  have hb0 := (coreObsIoExec_of_slBlock4S c3_st20_hi.2.2.2.1 r₀ im₀ [rzW]
    (coreImemLoaded_of_imemMatchesImage 3 him) hpre0).1
  dsimp only [evalSLBlock4S, c3B_0166, execMini4S, slBlockEndPc, evalImmOp4, evalBinOp4,
    SRegs.get, SRegs.set] at hb0
  rw [hsp0, show c3Sp + BitVec.setWidth 32 (28 : Int64).toBitVec = c3TmpAddr by decide +kernel,
    show BitVec.extractLsb' 2 10 c3TmpAddr = BitVec.ofNat 10 927 by decide +kernel,
    show c3Sp + BitVec.setWidth 32 (96 : Int64).toBitVec = c3Z3 by decide +kernel,
    BitVec.zero_add] at hb0
  let im1 := im₀.writeWord (BitVec.ofNat 10 927) rzW
  have hag1 := c3_writeWord_agree im₀ 927 rzW (by decide +kernel)
  have him1 := c3_imem_preserve him hag1 (by decide +kernel)
  refine (hb0.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc0.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun _ _ ⟨hc1, hi1⟩ => ?_)
  subst hc1; rw [hi1]
  refine (c3_call_feFreeze c3_st21_hi.2.2.2.2.2.2.2.2.2 (by decide +kernel) (by decide +kernel)
    (outPtr := c3Z3) (xPtr := c3Z3) him1 rfl rfl rfl rfl rfl rfl c3_stack_z3 (by decide +kernel)
    c3_stack_z3).trans
    (coreObsIoExec_pointwise fun c₂ im₂ ⟨him2, hnt2, hnp2, hpc2, hsp2, hfr2, hag2⟩ => ?_)
  rw [c3_readFe8_of_agree hag1 (by decide +kernel) (by decide +kernel)
    (.inr (by decide +kernel)), hz3] at hfr2
  obtain ⟨r₂, hr₂⟩ : ∃ r, r = SRegs.ofCore c₂ := ⟨_, rfl⟩
  have hc2 : r₂.toCore 0x0170#32 = c₂ := by rw [hr₂, ← hpc2]; exact SRegs.toCore_ofCore hnt2 hnp2
  have hb2 := (coreObsIoExec_of_slBlock4S c3_st20_hi.2.2.2.2.1 r₂ im₂ []
    (coreImemLoaded_of_imemMatchesImage 3 him2) ⟨trivial, trivial⟩).1
  dsimp only [evalSLBlock4S, c3B_0170, execMini4S,
    slBlockEndPc, evalImmOp4, SRegs.get, SRegs.set] at hb2
  rw [show r₂.sp = c3Sp from hr₂ ▸ hsp2,
    show c3Sp + BitVec.setWidth 32 (96 : Int64).toBitVec = c3Z3 by decide +kernel] at hb2
  refine (hb2.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc2.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun _ _ ⟨hc3, hi3⟩ => ?_)
  subst hc3; rw [hi3]
  refine (c3_call_isZeroMask c3_st22_parts.1 (by decide +kernel) (by decide +kernel) (ptr := c3Z3)
    him2 rfl rfl rfl rfl rfl c3_stack_z3).trans
    (coreObsIoExec_pointwise fun c₄ im₄ ⟨him4, hnt4, hnp4, hpc4, hsp4, ha0_4, hag4⟩ => ?_)
  have ha0Eq : c₄.regs.get .a0 = (if M.z3Zero = true then 0xffffffff#32 else 0#32) := by
    rw [ha0_4, hfr2, hZ3Zero]; simp
  have htmp4 := (hag4 927 (by decide +kernel) (.inr (Nat.zero_le _))).trans
    ((hag2 927 (by decide +kernel) (.inl (by decide +kernel))).trans
      (WordMem.readWord_writeWord_same ..))
  have hzp4 := (hag4 926 (by decide +kernel) (.inr (Nat.zero_le _))).trans
    ((hag2 926 (by decide +kernel) (.inl (by decide +kernel))).trans
      ((hag1 926 (by decide +kernel) (.inl (by decide +kernel))).trans hzp))
  have hzq4 := (hag4 925 (by decide +kernel) (.inr (Nat.zero_le _))).trans
    ((hag2 925 (by decide +kernel) (.inl (by decide +kernel))).trans
      ((hag1 925 (by decide +kernel) (.inl (by decide +kernel))).trans hzq))
  have hblk4 := c3_blk_0176_gen (-1) (-1) bv32_c3_neg1_drv bv32_c3_neg1_drv
    c3_st20_hi.2.2.2.2.2.1 M.z3Zero M.rZero M.win0Madd.zeroP M.win0Madd.zeroQ
    him4 hnt4 hnp4 hpc4 hsp4 ha0Eq htmp4 hzp4 hzq4
  rw [← hEqFlag] at hblk4
  refine hblk4.trans (coreObsIoExec_pointwise fun _ _ ⟨r₅, hc5, hsp5, ha05, hi5⟩ => ?_)
  subst hc5 hi5
  let im5 := im₄.writeWord (BitVec.ofNat 10 927) eqW
  have hag5 : imemAgreeOutside im₂ im5 927 928 := fun w hw hout =>
    ((c3_writeWord_agree im₄ 927 eqW (by decide +kernel)) w hw hout).trans
      (hag4 w hw (.inr (Nat.zero_le _)))
  have him5 := c3_imem_preserve him2 hag5 (by decide +kernel)
  have hb5 := (coreObsIoExec_of_slBlock4S c3_st20_hi.2.2.2.2.2.2.1 r₅ im5 []
    (coreImemLoaded_of_imemMatchesImage 3 him5) ⟨trivial, trivial, trivial, trivial⟩).1
  dsimp only [evalSLBlock4S, c3B_018c, execMini4S,
    slBlockEndPc, evalImmOp4, SRegs.get, SRegs.set] at hb5
  rw [hsp5, ha05, show c3Sp + BitVec.setWidth 32 (224 : Int64).toBitVec = c3Z by decide +kernel,
    show c3Sp + BitVec.setWidth 32 (128 : Int64).toBitVec = c3ZFin by decide +kernel] at hb5
  refine hb5.trans (coreObsIoExec_pointwise fun _ _ ⟨hc6, hi6⟩ => ?_)
  subst hc6 hi6
  refine (c3_call_copy8 c3_st22_parts.2.1 (by decide +kernel) (by decide +kernel) (src := c3Z)
    (dst := c3ZFin) him5 rfl rfl rfl rfl rfl rfl ⟨c3_local_of_stack c3_stack_z.1, c3_stack_z.2⟩
    c3_stack_zFin (by decide +kernel) (.inr (by decide +kernel))).trans
    (coreObsIoExec_pointwise fun _ _ ⟨him7, hnt7, hnp7, hpc7, hsp7, hzfin7, hag7⟩ => ?_)
  rw [c3_readFe8_of_agree hag5 (by decide +kernel) (by decide +kernel) (.inr (by decide +kernel)),
    c3_readFe8_of_agree hag2 (by decide +kernel) (by decide +kernel) (.inr (by decide +kernel)),
    c3_readFe8_of_agree hag1 (by decide +kernel) (by decide +kernel)
      (.inr (by decide +kernel)), hz] at hzfin7
  refine (c3_copy8_step c3_st20_hi.2.2.2.2.2.2.2.1 (by decide +kernel) (by decide +kernel)
    c3_st22_parts.2.2.1 (by decide +kernel) (by decide +kernel)
    ⟨c3_local_of_stack c3_stack_zOrig.1, c3_stack_zOrig.2⟩ c3_stack_z (by decide +kernel)
    (.inl (by decide +kernel)) him7 hnt7 hnp7 hpc7 hsp7).trans
    (coreObsIoExec_pointwise fun _ _ ⟨him9, hnt9, hnp9, hpc9, hsp9, hz9, hag9⟩ => ?_)
  rw [c3_readFe8_of_agree hag7 (by decide +kernel) (by decide +kernel) (.inl (by decide +kernel)),
    c3_readFe8_of_agree hag5 (by decide +kernel) (by decide +kernel) (.inr (by decide +kernel)),
    c3_readFe8_of_agree hag2 (by decide +kernel) (by decide +kernel) (.inl (by decide +kernel)),
    c3_readFe8_of_agree hag1 (by decide +kernel) (by decide +kernel)
      (.inr (by decide +kernel)), hzo] at hz9
  refine (c3_copy8_step c3_st20_hi.2.2.2.2.2.2.2.2 (by decide +kernel) (by decide +kernel)
    c3_st22_parts.2.2.2.1 (by decide +kernel) (by decide +kernel)
    ⟨c3_local_of_stack c3_stack_zsqOrig.1, c3_stack_zsqOrig.2⟩ c3_stack_zsq (by decide +kernel)
    (.inl (by decide +kernel)) him9 hnt9 hnp9 hpc9 hsp9).trans
    (coreObsIoExec_pointwise fun _ _ ⟨him11, hnt11, hnp11, hpc11, hsp11, hzsq11, hag11⟩ => ?_)
  rw [c3_readFe8_of_agree hag9 (by decide +kernel) (by decide +kernel) (.inl (by decide +kernel)),
    c3_readFe8_of_agree hag7 (by decide +kernel) (by decide +kernel) (.inl (by decide +kernel)),
    c3_readFe8_of_agree hag5 (by decide +kernel) (by decide +kernel) (.inr (by decide +kernel)),
    c3_readFe8_of_agree hag2 (by decide +kernel) (by decide +kernel) (.inl (by decide +kernel)),
    c3_readFe8_of_agree hag1 (by decide +kernel) (by decide +kernel)
      (.inr (by decide +kernel)), hzsqo] at hzsq11
  have hsh11 := (hag11 920 (by decide +kernel) (.inl (by decide +kernel))).trans
    ((hag9 920 (by decide +kernel) (.inl (by decide +kernel))).trans
      ((hag7 920 (by decide +kernel) (.inl (by decide +kernel))).trans
        ((hag5 920 (by decide +kernel) (.inl (by decide +kernel))).trans
          ((hag2 920 (by decide +kernel) (.inl (by decide +kernel))).trans
            ((hag1 920 (by decide +kernel) (.inl (by decide +kernel))).trans hsh)))))
  refine (c3_call_syncAll c3_st22_parts.2.2.2.2.1 (by decide +kernel) (by decide +kernel) 0
    him11 hnt11 hnp11 hpc11 hsp11 hsh11).trans
    (coreObsIoExec_pointwise fun _ im12 ⟨him12, hnt12, hnp12, hpc12, hsp12, hsh12, hag12⟩ => ?_)
  have hZ : c3Z.toNat / 4 = 976 := by decide +kernel
  have hZsq : c3Zsq.toNat / 4 = 984 := by decide +kernel
  have hz12 : (imemReadFe8 im12 c3Z).val = M.win0Dbl4.accOut.z := by
    rw [c3_readFe8_of_range (p := c3Z) (by decide +kernel) (by decide +kernel) (fun t ht =>
      (hag12 (976 + t) (by omega) (by omega) (by omega)).trans
        (hag11 (976 + t) (by omega) (.inl (by omega)))), hz9]
  have hzsq12 : (imemReadFe8 im12 c3Zsq).val = M.win0Dbl4.accOut.zsq := by
    rw [c3_readFe8_of_range (p := c3Zsq) (by decide +kernel) (by decide +kernel)
      (fun t ht => hag12 (984 + t) (by omega) (by omega) (by omega)), hzsq11]
  have htmp12 := (hag12 927 (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    ((hag11 927 (by decide +kernel) (.inl (by decide +kernel))).trans
      ((hag9 927 (by decide +kernel) (.inl (by decide +kernel))).trans
        ((hag7 927 (by decide +kernel) (.inl (by decide +kernel))).trans
          (WordMem.readWord_writeWord_same ..))))
  have hzfin12 : (imemReadFe8 im12 c3ZFin).val = M.win0Madd.accOut.z := by
    rw [c3_readFe8_of_range (p := c3ZFin) (by decide +kernel) (by decide +kernel) (fun t ht =>
      (hag12 (952 + t) (by omega) (by omega) (by omega)).trans
        ((hag11 (952 + t) (by omega) (.inl (by omega))).trans
          (hag9 (952 + t) (by omega) (.inl (by omega))))), hzfin7]
  refine (c3_a0_jalRa_step (tgtPc := 0x0200) (v := 1#32) c3_st21_hi.1 (by decide +kernel)
    c3_st22_parts.2.2.2.2.2.1 (by decide +kernel) (by decide +kernel)
    him12 hnt12 hnp12 hpc12 hsp12).trans
    (coreObsIoExec_pointwise fun _ _ ⟨hi14, hnt14, hnp14, hpc14, hsp14, ha014, hra14⟩ => ?_)
  subst hi14
  have hdbl1Call := c3_do_dbl1_exec 1 M.win0Dbl4.accOut 0x01a6#32 hw0Acc.1 hw0Acc.2.1
    him12 hnt14 hnp14 hpc14 hsp14 hra14 ha014 hsh12 hz12 hzsq12
  dsimp only at hdbl1Call; rw [← hDbl1A0, ← hDbl1] at hdbl1Call
  refine hdbl1Call.trans
    (coreObsIoExec_pointwise
      fun c15 im15 ⟨him15, hnt15, hnp15, hpc15, hsp15, hsh15, hz15, _, hpr15⟩ => ?_)
  have hpc15' : c15.pc = 0x01a6#32 := by rw [hpc15]; decide +kernel
  have htmp15 := (hpr15 927 (by decide +kernel) (.inr (by decide +kernel))).trans htmp12
  have hzfin15 : (imemReadFe8 im15 c3ZFin).val = M.win0Madd.accOut.z := by
    rw [c3_readFe8_of_range (p := c3ZFin) (by decide +kernel) (by decide +kernel)
      (fun t ht => hpr15 (952 + t) (by omega) (.inr (by omega))), hzfin12]
  refine (c3_blk_01a6_gen (-1) bv32_c3_neg1_drv c3_st21_hi.2.1 eqW him15 hnt15 hnp15 hpc15' hsp15
    htmp15).trans (coreObsIoExec_pointwise fun _ _ ⟨hi16, hnt16, hnp16, hpc16, hsp16, ha016,
      ha116, ht016⟩ => ?_)
  subst hi16
  have hnotMask : eqW ^^^ 0xffffffff#32 = 0#32 ∨ eqW ^^^ 0xffffffff#32 = 0xffffffff#32 := by
    dsimp only [eqW]; cases M.eqFlag <;> decide +kernel
  refine (c3_call_cmov8 c3_st22_parts.2.2.2.2.2.2.1 (by decide +kernel) (by decide +kernel)
    (dst := c3Z) (src := c3ZFin) (mask := eqW ^^^ 0xffffffff#32)
    him15 hnt16 hnp16 hpc16 hsp16 ha016 ha116 ht016 hnotMask c3_stack_z (by decide +kernel)
    ⟨c3_local_of_stack c3_stack_zFin.1, c3_stack_zFin.2⟩ (.inr (by decide +kernel))).trans
    (coreObsIoExec_pointwise fun _ _ ⟨him17, hnt17, hnp17, hpc17, hsp17, hz17, hag17⟩ => ?_)
  dsimp only [eqW] at hz17
  rw [hz15, hzfin15, c3_cmov_not_eq M.eqFlag M.dbl1Step.zNew M.win0Madd.accOut.z, ← hZFin] at hz17
  have hsh17 := (hag17 920 (by decide +kernel) (.inl (by decide +kernel))).trans hsh15
  refine (c3_jalRa_step (tgtPc := 0x01c4) c3_st22_parts.2.2.2.2.2.2.2.1 (by decide +kernel)
    (by decide +kernel) him17 hnt17 hnp17 hpc17 hsp17).trans
    (coreObsIoExec_pointwise fun _ _ ⟨hi18, hnt18, hnp18, hpc18, hsp18, hra18⟩ => ?_)
  subst hi18
  refine (c3_run_sg_exec 0 M.sg2 M.zFin 0x01b4#32 (hSg2 ▸ rfl) (hSg2 ▸ mkSgRun_dOut_lt _ _)
    him17 hnt18 hnp18 hpc18 hsp18 hra18 hsh17 hz17).trans
    (coreObsIoExec_pointwise fun c19 _ ⟨him19, hnt19, hnp19, hpc19, hsp19, hsh19, hz19, _⟩ => ?_)
  have hpc19' : c19.pc = 0x01b4#32 := by rw [hpc19]; decide +kernel
  have h10 := c3_stage10_d2_exec M hD2 him19 hnt19 hnp19 hpc19' hsp19 hsh19 hz19
  simp only [List.cons_append, List.nil_append, List.append_assoc] at h10 ⊢
  exact h10

/-! ## 5. Full-Program Composition (`core3_full_exec`) -/

private theorem mkEcdh4ModelAux_elim_c3 (dMain k px py : Nat) (P : Ecdh4Model → Prop)
    (h : ∀ (M : Ecdh4Model),
      M.px = px → M.st1 = mkStage1 px py → M.st2 = mkStage2 M.st1 →
      M.fwd6 = ecdh4FwdRun M.st1 M.st2 6 → M.sg1 = mkSgRun M.fwd6.zCur constE0Mont →
      M.bwd7 = ecdh4BwdRun M.fwd6 M.sg1.dOut 7 → M.win64 = mkWin64Acc k M.bwd7.tblX M.bwd7.tblY →
      M.win0Dbl4 = mkDbl4 k 0 M.bwd7.tblX M.bwd7.tblY
        (ecdh4MainAcc k M.bwd7.tblX M.bwd7.tblY dMain) →
      M.win0Madd = mkMadd M.win0Dbl4.accOut M.win0Dbl4.qx M.win0Dbl4.qy M.win0Dbl4.zeroQ →
      M.z3Zero = decide (ecdh4Freeze M.win0Madd.z3 = 0) →
      M.eqFlag = (M.z3Zero && M.rZero && !M.win0Madd.zeroP && !M.win0Madd.zeroQ) →
      M.dbl1A0 = ecdh4Mul (calcAPre M.win0Dbl4.accOut.x M.win0Dbl4.accOut.zsq).1
        (calcAPre M.win0Dbl4.accOut.x M.win0Dbl4.accOut.zsq).2 →
      M.dbl1Step = mkDblStep M.win0Dbl4.accOut M.dbl1A0 false →
      M.zFin = (if M.eqFlag then M.dbl1Step.zNew else M.win0Madd.accOut.z) →
      M.sg2 = mkSgRun M.zFin constE0Fin → M.d2 = ecdh4Sqr M.sg2.dOut → P M) :
    P (mkEcdh4ModelAux dMain k px py) :=
  h _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-- **Core 3 Full-Program Execution Theorem (`core3_full_exec`):**
For every valid NIST P-256 ECDH input `inp`, Core 3 executes `core3FullTrace inp` from
`pc = 0#32` and parks cleanly in `CoreEndState 3` (`pc = 0x01c2#32`, `trapped = false`). -/
theorem core3_full_exec (inp : P256Ecdh4Input) (hV : P256Ecdh4ValidInput inp) :
    CoreObsIoExec 3 (core3FullTrace inp)
      (fun c im => ImemMatchesImage im (imgOfCore 3) ∧ c.trapped = false ∧
        c.pendingWb = none ∧ c.pc = 0#32)
      (fun c im => CoreEndState 3 c im ∧ ImemMatchesImage im (imgOfCore 3)) := by
  have hpyLt : ecdh4WordsVal inp.2.2 < 2 ^ 256 := by
    have := ecdh4WordsVal_lt inp.2.2; rwa [hV.2.2.1] at this
  change CoreObsIoExec 3 (core3FullTraceOf (ecdh4WordsVal inp.1) (ecdh4WordsVal inp.2.2)
    (mkEcdh4ModelAux 63 (ecdh4WordsVal inp.1) (ecdh4WordsVal inp.2.1) (ecdh4WordsVal inp.2.2))) _ _
  apply mkEcdh4ModelAux_elim_c3 63 (ecdh4WordsVal inp.1) (ecdh4WordsVal inp.2.1)
    (ecdh4WordsVal inp.2.2)
    (fun M => CoreObsIoExec 3
      (core3FullTraceOf (ecdh4WordsVal inp.1) (ecdh4WordsVal inp.2.2) M) _ _)
  intro M hpxEq hs1Eq hs2Eq hfwd6Eq hsg1Eq hbwd7Eq hw64Eq hw0Eq hwm0Eq hz3ZEq heqEq hd1A0Eq
    hd1Eq hzfEq hsg2Eq hd2Eq
  let k := ecdh4WordsVal inp.1
  let py := ecdh4WordsVal inp.2.2
  have hs1Lt : M.st1.pxM < 2 ^ 256 ∧ M.st1.pyM < 2 ^ 256 ∧
      M.st1.y2M < 2 ^ 256 ∧ M.st1.tblY0 < 2 ^ 256 :=
    hs1Eq ▸ ⟨ecdh4Mul_lt _ _, ecdh4Mul_lt _ _, ecdh4Add_lt _ _, ecdh4Freeze_lt_pow _⟩
  have hs2Lt : M.st2.x1p < 2 ^ 256 ∧ M.st2.y1p < 2 ^ 256 ∧
      M.st2.x2Out < 2 ^ 256 ∧ M.st2.y2p < 2 ^ 256 :=
    hs2Eq ▸ ⟨ecdh4Mul_lt _ _, ecdh4Sqr_lt _, ecdh4Sub_lt _ _, ecdh4Sub_lt _ _⟩
  have hfwd6Lt := hfwd6Eq ▸ ecdh4FwdRun_lt M.st1 M.st2 hs1Lt hs2Lt 6
  have hbwd7Lt := hbwd7Eq ▸ ecdh4BwdRun_lt M.fwd6 M.sg1.dOut (hsg1Eq ▸ mkSgRun_dOut_lt _ _)
    hfwd6Lt.2.2.2.2.2.1 hfwd6Lt.2.2.2.2.2.2.1 7
  have hfwdTblY0 : M.fwd6.tblY 0 < p256 := by
    have hkeep : ∀ d, (ecdh4FwdRun M.st1 M.st2 d).tblY 0 = M.st1.tblY0 := fun d => by
      induction d with | zero => rfl | succ _ ih => exact ih
    rw [hfwd6Eq, hkeep 6, hs1Eq]; exact ecdh4Freeze_lt _
  have htY : ∀ i < 8, M.bwd7.tblY i < p256 := fun i hi =>
    hbwd7Eq ▸ ecdh4BwdRun_tblY_lt_p256 M.fwd6 M.sg1.dOut hfwdTblY0 7 (Nat.le_refl 7) i
      (if h0 : i = 0 then .inl h0 else .inr ⟨by omega, hi⟩)
  have hw0Acc : AccLt M.win0Dbl4.accOut := hw0Eq ▸
    (mkDbl4_lt k 0 M.bwd7.tblX M.bwd7.tblY (ecdh4MainAcc k M.bwd7.tblX M.bwd7.tblY 63)
      hbwd7Lt.2.1 htY).2.2.2
  refine coreObsIoExec_pointwise fun _ _ ⟨him0, hnt0, hnp0, hpc0⟩ => ?_
  rw [core3FullTraceOf_split]
  refine (c3_stages1to2_exec py M hpyLt (hpxEq ▸ hs1Eq) hs2Eq him0 hnt0 hnp0 hpc0).trans
    (coreObsIoExec_pointwise fun _ _ ⟨him1, hnt1, hnp1, hpc1, hsp1, hsh1, hit1, hz1⟩ =>
      (c3_stages3to4_exec M hs1Lt hs2Lt hfwd6Eq hsg1Eq him1 hnt1 hnp1 hpc1 hsp1 hsh1 hit1 hz1).trans
      (coreObsIoExec_pointwise fun _ _ ⟨him2, hnt2, hnp2, hpc2, hsp2, hsh2, hit2, hz2, htbl2⟩ =>
        (c3_stages5to6_exec k M hw64Eq him2 hnt2 hnp2 hpc2 hsp2 hsh2 hit2 hz2 htbl2).trans
        (coreObsIoExec_pointwise fun _ _ ⟨him3, hnt3, hnp3, hpc3, hsp3, hsh3, hit3, hz3, hzsq3⟩ =>
          (c3_win_loop_exec k M.bwd7.tblX M.bwd7.tblY hbwd7Lt.2.1 htY 63 2 (by decide +kernel)
            him3 hnt3 hnp3 hpc3 hsp3 hsh3 hit3 (hz3.trans (congrArg Ecdh4Acc.z hw64Eq))
            (hzsq3.trans (congrArg Ecdh4Acc.zsq hw64Eq))).trans
          (coreObsIoExec_pointwise fun _ _ ⟨him4, hnt4, hnp4, hpc4, hsp4, hsh4, hzq4, hzp4,
            hzo4, hzsqo4, hz3_4, hz4, _⟩ => by
            have hb64 : Nat.iterate nextBank3 64 2 = 0 := rfl
            rw [hb64] at hsh4
            rw [← hw0Eq] at hzq4 hzp4 hzo4 hzsqo4 hz3_4 hz4
            rw [← hwm0Eq] at hzq4 hzp4 hz3_4 hz4
            exact c3_stages8to10_exec M hw0Acc hz3ZEq heqEq hd1A0Eq hd1Eq hzfEq hsg2Eq hd2Eq
              him4 hnt4 hnp4 hpc4 hsp4 hsh4 hzq4 hzp4 hzo4 hzsqo4 hz3_4 hz4))))

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio
