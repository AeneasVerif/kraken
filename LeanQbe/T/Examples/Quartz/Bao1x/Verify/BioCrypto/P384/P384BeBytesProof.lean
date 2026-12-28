/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384.P384CallKit
import LeanQbe.T.Logic.FrameCalc.Lemmas
meta import LeanQbe.T.Logic.FrameCalc.Tactic

/-!
# RV32IMAC Lifting Proof for `fe_from_be_bytes` (`P384BeBytesProof`)

Exact machine-code lifting of `fe_from_be_bytes` (`0x6009_02e4`, 16 B stack) directly over
`P384SafeSteps` (zero panic, zero OOB, full callee-saved register & memory framing).
-/

set_option autoImplicit false
set_option exponentiation.threshold 512

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

@[expose] public section

private theorem pack_be_u32 (b3 b2 b1 b0 : UInt8) :
    let v3 : BitVec 32 := b3.toBitVec.zeroExtend 32
    let v2 : BitVec 32 := b2.toBitVec.zeroExtend 32
    let v1 : BitVec 32 := b1.toBitVec.zeroExtend 32
    let v0 : BitVec 32 := b0.toBitVec.zeroExtend 32
    (((v1 <<< 8) ||| v0) ||| ((v3 <<< 24) ||| (v2 <<< 16))).toNat =
      ((b3.toNat * 256 + b2.toNat) * 256 + b1.toNat) * 256 + b0.toNat := by
  intro v3 v2 v1 v0
  have hNat : ∀ u : UInt8, (u.toBitVec.zeroExtend 32).toNat = u.toNat := fun u => by
    change (u.toBitVec.setWidth 32).toNat = u.toNat
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans u.toBitVec.isLt (by decide))]
    rfl
  have h0 : b0.toNat < 256 := b0.toBitVec.isLt
  have h1 : b1.toNat < 256 := b1.toBitVec.isLt
  have h2 : b2.toNat < 256 := b2.toBitVec.isLt
  have h3 : b3.toNat < 256 := b3.toBitVec.isLt
  have hOrAdd : ∀ (lo hi s : Nat), lo < 2 ^ s → lo ||| (hi <<< s) = lo + hi * 2 ^ s :=
    fun lo hi s hLo => by
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.add_comm, Nat.mul_comm,
        Nat.testBit_two_pow_mul_add _ hLo]
      by_cases hk : k < s
      · simp [hk, show ¬(s ≤ k) by omega]
      · have hlt : lo.testBit k = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hLo
            (Nat.pow_le_pow_right (by decide) (by omega)))
        simp [hk, show s ≤ k by omega, hlt]
  have hShl : ∀ (u : UInt8) (s : Nat), s ≤ 24 →
      ((u.toBitVec.zeroExtend 32) <<< s).toNat = u.toNat * 2 ^ s := fun u s hs => by
    rw [BitVec.toNat_shiftLeft, hNat u, Nat.shiftLeft_eq]
    have hu : u.toNat < 2 ^ 8 := u.toBitVec.isLt
    have hpow : 2 ^ 8 * 2 ^ s ≤ 2 ^ 32 := by
      rw [← Nat.pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le
      (Nat.mul_lt_mul_of_pos_right hu (Nat.two_pow_pos s)) hpow)
  have hA : ((v1 <<< 8) ||| v0).toNat = b0.toNat + b1.toNat * 256 := by
    rw [BitVec.toNat_or, hShl b1 8 (by decide), hNat b0, Nat.or_comm]
    have hEq := hOrAdd b0.toNat b1.toNat 8 h0
    rw [Nat.shiftLeft_eq] at hEq
    exact hEq
  have hB : ((v3 <<< 24) ||| (v2 <<< 16)).toNat = (b2.toNat + b3.toNat * 256) * 65536 := by
    rw [BitVec.toNat_or, hShl b3 24 (by decide), hShl b2 16 (by decide), Nat.or_comm]
    have hEq := hOrAdd (b2.toNat * 2 ^ 16) b3.toNat 24 (by omega)
    rw [Nat.shiftLeft_eq] at hEq
    rw [hEq]
    omega
  have hAB := hOrAdd (b0.toNat + b1.toNat * 256) (b2.toNat + b3.toNat * 256) 16 (by omega)
  rw [Nat.shiftLeft_eq] at hAB
  rw [BitVec.toNat_or, hA, hB]
  change (b0.toNat + b1.toNat * 256) ||| ((b2.toNat + b3.toNat * 256) * 2 ^ 16) = _
  rw [hAB]
  omega

private theorem foldl_be_step (bs : Nat → UInt8) (k : Nat) (acc : Nat) :
    ((List.range (4 * (k + 1))).map bs).foldl (fun a b => a * 256 + b.toNat) acc =
      ((((((List.range (4 * k)).map bs).foldl (fun a b => a * 256 + b.toNat) acc * 256 +
        (bs (4 * k)).toNat) * 256 + (bs (4 * k + 1)).toNat) * 256 +
        (bs (4 * k + 2)).toNat) * 256 + (bs (4 * k + 3)).toNat) := by
  rw [show 4 * (k + 1) = 4 * k + 4 by omega, List.range_add, List.map_append, List.foldl_append]
  rfl

private noncomputable abbrev trBePrologue : List (BitVec 32 × Nat × Operation) :=
  [ (0x600902e4#32, 2, .ADDI .sp .sp (.int64 (-16))),
    (0x600902e6#32, 2, .SW .ra ⟨.sp, .int64 12⟩),
    (0x600902e8#32, 2, .SW .s0 ⟨.sp, .int64 8⟩),
    (0x600902ea#32, 2, .SW .s1 ⟨.sp, .int64 4⟩),
    (0x600902ec#32, 2, .ADD .s1 .x0 .a1),
    (0x600902ee#32, 2, .ADD .s0 .x0 .a0),
    (0x600902f0#32, 4, .ADDI .a2 .x0 (.int64 48)),
    (0x600902f4#32, 2, .ADDI .a1 .x0 (.int64 0)) ]

private noncomputable abbrev trBeInit : List (BitVec 32 × Nat × Operation) :=
  [ (0x600902fe#32, 4, .ADDI .a0 .s1 (.int64 47)),
    (0x60090302#32, 2, .ADDI .a1 .x0 (.int64 12)) ]

private noncomputable abbrev trBeAlu : List (BitVec 32 × Nat × Operation) :=
  [ (0x60090316#32, 2, .SLLI .a2 .a2 8),
    (0x60090318#32, 2, .SLLI .a4 .a4 16),
    (0x6009031a#32, 2, .SLLI .a3 .a3 24),
    (0x6009031c#32, 2, .OR .a2 .a2 .a5),
    (0x6009031e#32, 2, .OR .a3 .a3 .a4),
    (0x60090320#32, 2, .OR .a2 .a2 .a3),
    (0x60090322#32, 2, .ADDI .a1 .a1 (.int64 (-1))) ]

private noncomputable abbrev trBeTail : List (BitVec 32 × Nat × Operation) :=
  [ (0x60090326#32, 2, .ADDI .s0 .s0 (.int64 4)),
    (0x60090328#32, 2, .ADDI .a0 .a0 (.int64 (-4))) ]

private noncomputable abbrev trBeEpi : List (BitVec 32 × Nat × Operation) :=
  [ (0x6009032c#32, 2, .LW .ra ⟨.sp, .int64 12⟩),
    (0x6009032e#32, 2, .LW .s0 ⟨.sp, .int64 8⟩),
    (0x60090330#32, 2, .LW .s1 ⟨.sp, .int64 4⟩),
    (0x60090332#32, 2, .ADDI .sp .sp (.int64 16)) ]

private theorem chk_be_pro : p384CheckTrace trBePrologue := by decide +kernel
private theorem chk_be_init : p384CheckTrace trBeInit := by decide +kernel
private theorem chk_be_alu : p384CheckTrace trBeAlu := by decide +kernel
private theorem chk_be_tail : p384CheckTrace trBeTail := by decide +kernel
private theorem chk_be_epi : p384CheckTrace trBeEpi := by decide +kernel

/-- Exact RV32IMAC lifting of `fe_from_be_bytes(out, bytes)` (`0x6009_02e4`, 16 B stack). -/
theorem fe_from_be_bytes_spec {st0 : MachineState 32} {ra sp pOut pIn : BitVec 32}
    {old : Fe12} {bs : Nat → UInt8} {wsSp : Nat → BitVec 32} {frame : Mem 32 → Prop}
    (hPc : st0.pc = p384Pc64 PC_FE_FROM_BE_BYTES)
    (hRa : st0.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hSp : st0.data.regs.get .sp = sp) (hSpAl : sp.toNat % 4 = 0) (hSpGe : 16 ≤ sp.toNat)
    (hA0 : st0.data.regs.get .a0 = pOut) (hA1 : st0.data.regs.get .a1 = pIn)
    (hOutAl : pOut.toNat % 4 = 0) (hOutWrap : pOut.toNat + 48 ≤ 2 ^ 32)
    (hInWrap : pIn.toNat + 48 ≤ 2 ^ 32)
    (hMem : st0.data.dmem =⋆ stackSep sp 4 wsSp ⋆
      (fe12Sep pOut old ⋆ ((P384Region.byte pIn 48 bs).asSep ⋆ frame))) :
    ∃ steps st1 wsSp', P384SafeSteps steps st0 st1 ∧
      st1.pc = p384Pc64 ra ∧
      st1.data.regs.get .ra = ra ∧
      P384AbiPreserved st0.data.regs st1.data.regs ∧
      st1.data.dmem =⋆ stackSep sp 4 wsSp' ⋆
        (fe12Sep pOut (fe12OfNat (beBytesVal ((List.range 48).map bs))) ⋆
        ((P384Region.byte pIn 48 bs).asSep ⋆ frame)) := by
  let spB : BitVec 32 := sp - 16#32
  have hSpB : spB + 16#32 = sp := BitVec.sub_add_cancel sp 16#32
  have hSpBV : (P384Region.word spB 4 wsSp).Valid := bv32_word_valid_of_sub (n := 4) hSpAl hSpGe
  let c0 := p384CalleeOfRf st0.data.regs
  let m0 : P384Mem := { P384Mem.empty with r0 := .word spB 4 wsSp }
  let cr0 := (((CryptoRegsV2.ofRegFile st0.data.regs).set .sp (.ptr 0 spB 16#32)).set
    .ra (.val ra)).set .a0 (.val pOut) |>.set .a1 (.val pIn)
  have hM0 : (⟨PC_FE_FROM_BE_BYTES, cr0, m0⟩ : P384SymState).Matches
      (fe12Sep pOut old ⋆ ((P384Region.byte pIn 48 bs).asSep ⋆ frame)) st0 :=
    ⟨hPc,
      p384RegsAgree_eq_set (p384RegsAgree_eq_set (p384RegsAgree_eq_set (p384RegsAgree_eq_set
        (p384RegsAgree_ofRegFile m0 st0.data.regs)
        .sp (.ptr 0 spB 16#32) rfl (by rw [hSp]; exact hSpB.symm))
        .ra (.val ra) trivial hRa)
        .a0 (.val pOut) trivial hA0)
        .a1 (.val pIn) trivial hA1,
      p384Mem1_matches hSpBV hMem⟩
  let c1 : P384Callee := { c0 with sp := spB + 0#32, s0 := 0#32 + pOut, s1 := 0#32 + pIn }
  obtain ⟨regs1, w1, st1a, hP1a, hPc1a, hAg1, hMem1a, hOut1⟩ :=
    p384Trace_mem1_checkpoint chk_be_pro hM0
      (fun regs w => (w 1, w 2, w 3, (regs.get .a0).eval, (regs.get .a1).eval,
        (regs.get .a2).eval, p384CalleeOfSym regs))
      (c0.s1, c0.s0, ra, pOut, 0#32 + 0#32, 0#32 + 48#32, c1) rfl
  have hW1 : w1 1 = c0.s1 := congrArg Prod.fst hOut1
  have hW2 : w1 2 = c0.s0 := congrArg (fun x => x.2.1) hOut1
  have hW3 : w1 3 = ra := congrArg (fun x => x.2.2.1) hOut1
  have hA0_1aEq : (regs1.get .a0).eval = pOut := congrArg (fun x => x.2.2.2.1) hOut1
  have hA1_1aEq : (regs1.get .a1).eval = 0#32 + 0#32 := congrArg (fun x => x.2.2.2.2.1) hOut1
  have hA2_1aEq : (regs1.get .a2).eval = 0#32 + 48#32 := congrArg (fun x => x.2.2.2.2.2.1) hOut1
  have hCal1Eq : p384CalleeOfSym regs1 = c1 := congrArg (fun x => x.2.2.2.2.2.2) hOut1
  obtain ⟨st1, hCallMs, hPc1, hRa1, hRegs1a, hDmem1a⟩ :=
    p384Step_call_at 0x600902f6#32 PC_MEMSET 1 (-638) hPc1a
  have hP1 := hP1a.trans hCallMs
  have hMem1' : st1.data.dmem =⋆ fe12Sep pOut old ⋆
      ((P384Region.word spB 4 w1).asSep ⋆ ((P384Region.byte pIn 48 bs).asSep ⋆ frame)) := by
    rw [hDmem1a]; fperm
  obtain ⟨nMs, st2, hMs, hPc2, _, _, hAbi2, hMem2⟩ :=
    memset_fe12_zero_spec hPc1 hRa1 (by decide)
      ((hRegs1a .a0 (by decide)).trans ((hAg1 .a0).1.trans hA0_1aEq))
      (by simpa using (hRegs1a .a1 (by decide)).trans ((hAg1 .a1).1.trans hA1_1aEq))
      (by simpa using (hRegs1a .a2 (by decide)).trans ((hAg1 .a2).1.trans hA2_1aEq))
      hOutWrap hMem1'
  have hCal2 : p384CalleeOfRf st2.data.regs = { c0 with sp := spB, s0 := pOut, s1 := pIn } := by
    rw [p384CalleeOfRf_eq_of_abi hAbi2,
      p384CalleeOfRf_eq_of_abi (p384AbiPreserved_of_ne_ra hRegs1a),
      p384CalleeOfRf_eq_of_agree hAg1, hCal1Eq]
    dsimp only [c1]; simp
  have hS1_2 : st2.data.regs.get .s1 = pIn := congrArg P384Callee.s1 hCal2
  obtain ⟨regs3, st3, hP3, hPc3, hRegs3, hOut3, hMem3Eq⟩ :=
    p384Trace_pure_checkpoint chk_be_init hPc2
      (fun r => ((r.get .a0).eval, (r.get .a1).eval, p384CalleeOfSym r))
      (st2.data.regs.X9 + 47#32, 0#32 + 12#32, p384CalleeOfRf st2.data.regs) rfl
  have hA0_3 : st3.data.regs.get .a0 = pIn + 47#32 := by
    have h := (hRegs3 .a0).trans (congrArg Prod.fst hOut3)
    have hS1' : st2.data.regs.X9 = pIn := hS1_2
    simpa [hS1'] using h
  have hA1_3 : st3.data.regs.get .a1 = 12#32 := by
    simpa using (hRegs3 .a1).trans (congrArg (fun x => x.2.1) hOut3)
  have hCal3 : p384CalleeOfRf st3.data.regs = { c0 with sp := spB, s0 := pOut, s1 := pIn } := by
    rw [← hCal2]
    have h := congrArg (fun x => x.2.2) hOut3
    unfold p384CalleeOfSym at h
    unfold p384CalleeOfRf
    rw [hRegs3 .sp, hRegs3 .gp, hRegs3 .tp, hRegs3 .s0, hRegs3 .s1, hRegs3 .s2,
        hRegs3 .s3, hRegs3 .s4, hRegs3 .s5, hRegs3 .s6, hRegs3 .s7, hRegs3 .s8,
        hRegs3 .s9, hRegs3 .s10, hRegs3 .s11]
    exact h
  have hBr0 := p384Step_beq_at 0x60090304#32 2 .a1 .x0 40 hPc3
  rw [hA1_3, RegFile.get_x0] at hBr0
  dsimp only [show (12#32 == 0#32) = false by decide, ite_false] at hBr0
  let frameLoop : Mem 32 → Prop := (P384Region.word spB 4 w1).asSep ⋆ frame
  let I : Nat → MachineState 32 → Prop := fun rem st =>
    rem ≤ 12 ∧
    st.pc = p384Pc64 (if rem = 0 then 0x6009032c#32 else 0x60090306#32) ∧
    p384CalleeOfRf st.data.regs =
      { c0 with sp := spB, s0 := pOut + BitVec.ofNat 32 (4 * (12 - rem)), s1 := pIn } ∧
    (rem > 0 → st.data.regs.get .a0 = pIn + BitVec.ofNat 32 (4 * rem - 1)) ∧
    st.data.regs.get .a1 = BitVec.ofNat 32 rem ∧
    ∃ wsOut : Nat → BitVec 32,
      (∀ j < 12 - rem, (wsOut j).toNat =
        (((bs (44 - 4 * j)).toNat * 256 + (bs (45 - 4 * j)).toNat) * 256 +
          (bs (46 - 4 * j)).toNat) * 256 + (bs (47 - 4 * j)).toNat) ∧
      st.data.dmem =⋆ (P384Region.word pOut 12 wsOut).asSep ⋆
        ((P384Region.byte pIn 48 bs).asSep ⋆ frameLoop)
  have hInit : I 12 ⟨st3.data, p384Pc64 0x60090306#32⟩ := by
    refine ⟨Nat.le_refl 12, rfl, by simpa using hCal3,
      fun _ => hA0_3, hA1_3, fe12Words ZERO_FE, fun j hj => by omega, ?_⟩
    rw [hMem3Eq]; unfold fe12Sep at hMem2; dsimp only [frameLoop]; fperm
  have hLoopStep : ∀ k st, I (k + 1) st →
      ∃ steps st', P384SafeSteps steps st st' ∧ I k st' := by
    intro k st ⟨hLe, hPcK, hCalK, hA0K, hA1K, wsOut, hLimbsK, hMemK⟩
    have hPcK' : st.pc = p384Pc64 0x60090306#32 := by simpa using hPcK
    have hA0K' : st.data.regs.get .a0 = pIn + BitVec.ofNat 32 (4 * (k + 1) - 1) :=
      hA0K (Nat.succ_pos k)
    have hS0K : st.data.regs.get .s0 = pOut + BitVec.ofNat 32 (4 * (12 - (k + 1))) :=
      congrArg P384Callee.s0 hCalK
    let idx := 12 - (k + 1)
    have hIdxLt : idx < 12 := by omega
    let offOut : BitVec 32 := BitVec.ofNat 32 (4 * idx)
    let offIn : BitVec 32 := BitVec.ofNat 32 (4 * (k + 1) - 1)
    have hOffInEq : offIn = BitVec.ofNat 32 (4 * k + 3) := by
      dsimp only [offIn]; congr 1
    have hSubM1 : offIn + 4294967295#32 = BitVec.ofNat 32 (4 * k + 2) := by
      rw [hOffInEq]; exact bv32_ofNat_sub_one (by omega)
    have hSubM2 : offIn + 4294967294#32 = BitVec.ofNat 32 (4 * k + 1) := by
      apply BitVec.eq_of_toNat_eq
      rw [hOffInEq, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    have hSubM3 : offIn + 4294967293#32 = BitVec.ofNat 32 (4 * k) := by
      apply BitVec.eq_of_toNat_eq
      rw [hOffInEq, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    let b3 := bs (4 * k)
    let b2 := bs (4 * k + 1)
    let b1 := bs (4 * k + 2)
    let b0 := bs (4 * k + 3)
    let v3 : BitVec 32 := b3.toBitVec.zeroExtend 32
    let v2 : BitVec 32 := b2.toBitVec.zeroExtend 32
    let v1 : BitVec 32 := b1.toBitVec.zeroExtend 32
    let v0 : BitVec 32 := b0.toBitVec.zeroExtend 32
    let mK : P384Mem := { P384Mem.empty with
      r0 := .word pOut 12 wsOut, r1 := .byte pIn 48 bs }
    let crK := ((CryptoRegsV2.ofRegFile st.data.regs).set .s0 (.ptr 0 pOut offOut)).set
      .a0 (.ptr 1 pIn offIn)
    have hMK : (⟨0x60090306#32, crK, mK⟩ : P384SymState).Matches frameLoop st :=
      ⟨hPcK', p384RegsAgree_eq_set (p384RegsAgree_eq_set
        (p384RegsAgree_ofRegFile mK st.data.regs)
        .s0 (.ptr 0 pOut offOut) rfl hS0K) .a0 (.ptr 1 pIn offIn) rfl hA0K',
        p384Mem2_matches ⟨hOutAl, hOutWrap⟩ hInWrap hMemK⟩
    have hIn0 : (4 * k + 3) % 4294967296 = 4 * k + 3 := Nat.mod_eq_of_lt (by omega)
    have hIn1 : (4 * k + 2) % 4294967296 = 4 * k + 2 := Nat.mod_eq_of_lt (by omega)
    have hIn2 : (4 * k + 1) % 4294967296 = 4 * k + 1 := Nat.mod_eq_of_lt (by omega)
    have hIn3 : (4 * k) % 4294967296 = 4 * k := Nat.mod_eq_of_lt (by omega)
    have hIn0Lt : 4 * k + 3 < 48 := by omega
    have hIn1Lt : 4 * k + 2 < 48 := by omega
    have hIn2Lt : 4 * k + 1 < 48 := by omega
    have hIn3Lt : 4 * k < 48 := by omega
    have hLb1 : p384SymStep ⟨0x60090306#32, crK, mK⟩ =
        some ⟨0x6009030a#32, crK.set .a2 (.val v1), mK⟩ := by
      rw [p384SymStep_at 0x60090306#32 4 (.LBU .a2 ⟨.a0, .int64 (-1)⟩)]
      simp [crK, mK, v1, b1, p384SymOp, p384SymAlu, p384SymMem, CryptoRegsV2.get_set,
        P384Mem.get, hSubM1, hIn1, hIn1Lt]
    obtain ⟨stB1, hPB1, hMB1⟩ := p384SymStep_sound hMK hLb1
    have hLb2 : p384SymStep ⟨0x6009030a#32, crK.set .a2 (.val v1), mK⟩ =
        some ⟨0x6009030e#32, (crK.set .a2 (.val v1)).set .a3 (.val v3), mK⟩ := by
      rw [p384SymStep_at 0x6009030a#32 4 (.LBU .a3 ⟨.a0, .int64 (-3)⟩)]
      simp [crK, mK, v3, b3, p384SymOp, p384SymAlu, p384SymMem, CryptoRegsV2.get_set,
        P384Mem.get, hSubM3, hIn3, hIn3Lt]
    obtain ⟨stB2, hPB2, hMB2⟩ := p384SymStep_sound hMB1 hLb2
    have hLb3 : p384SymStep ⟨0x6009030e#32, (crK.set .a2 (.val v1)).set .a3 (.val v3), mK⟩ =
        some ⟨0x60090312#32,
          ((crK.set .a2 (.val v1)).set .a3 (.val v3)).set .a4 (.val v2), mK⟩ := by
      rw [p384SymStep_at 0x6009030e#32 4 (.LBU .a4 ⟨.a0, .int64 (-2)⟩)]
      simp [crK, mK, v2, b2, p384SymOp, p384SymAlu, p384SymMem, CryptoRegsV2.get_set,
        P384Mem.get, hSubM2, hIn2, hIn2Lt]
    obtain ⟨stB3, hPB3, hMB3⟩ := p384SymStep_sound hMB2 hLb3
    have hLb4 : p384SymStep ⟨0x60090312#32,
          ((crK.set .a2 (.val v1)).set .a3 (.val v3)).set .a4 (.val v2), mK⟩ =
        some ⟨0x60090316#32,
          (((crK.set .a2 (.val v1)).set .a3 (.val v3)).set .a4 (.val v2)).set .a5 (.val v0),
          mK⟩ := by
      rw [p384SymStep_at 0x60090312#32 4 (.LBU .a5 ⟨.a0, .int64 0⟩)]
      simp [crK, mK, v0, b0, p384SymOp, p384SymAlu, p384SymMem, CryptoRegsV2.get_set,
        P384Mem.get, hOffInEq, hIn0, hIn0Lt]
    obtain ⟨stB4, hPB4, hMB4⟩ := p384SymStep_sound hMB3 hLb4
    let wPack : BitVec 32 := ((v1 <<< 8) ||| v0) ||| ((v3 <<< 24) ||| (v2 <<< 16))
    obtain ⟨csA, stA, hPA, hMA, hOutA⟩ := p384Trace_checkpoint chk_be_alu hMB4
      (fun cs => (cs.pc, cs.mem, cs.regs.get .s0, cs.regs.get .a0,
        (cs.regs.get .a2).eval, (cs.regs.get .a1).eval, p384CalleeOfSym cs.regs))
      (0x60090324#32, mK, .ptr 0 pOut offOut, .ptr 1 pIn offIn,
        wPack, st.data.regs.X11 + 4294967295#32,
        { p384CalleeOfRf st.data.regs with s0 := pOut + offOut }) rfl
    let wsOut' : Nat → BitVec 32 := fun j => if j == idx then wPack else wsOut j
    let mK' : P384Mem := { mK with r0 := .word pOut 12 wsOut' }
    have hOffOutMod : (4 * idx) % 4294967296 = 4 * idx := Nat.mod_eq_of_lt (by omega)
    have hOffOutAl : (4 * idx) % 4 = 0 := by omega
    have hOffOutBnd : 4 * idx + 4 ≤ 48 := by omega
    have hOffOutDiv : (4 * idx) / 4 = idx := by omega
    have hSw : p384SymStep csA = some ⟨0x60090326#32, csA.regs, mK'⟩ := by
      rcases csA with ⟨pcA, regsA, memA⟩
      have hPcA : pcA = 0x60090324#32 := congrArg Prod.fst hOutA
      have hMemA : memA = mK := congrArg (fun x => x.2.1) hOutA
      have hS0A : regsA.get .s0 = .ptr 0 pOut offOut := congrArg (fun x => x.2.2.1) hOutA
      have hA2A : (regsA.get .a2).eval = wPack := congrArg (fun x => x.2.2.2.2.1) hOutA
      subst hPcA; subst hMemA
      rw [p384SymStep_at 0x60090324#32 2 (.SW .a2 ⟨.s0, .int64 0⟩)]
      simp [hS0A, hA2A, mK, mK', offOut, wsOut', p384SymOp, p384SymAlu, p384SymMem,
        P384Mem.get, P384Mem.set, hOffOutMod, hOffOutAl, hOffOutBnd, hOffOutDiv]
    obtain ⟨stW, hPW, hMW⟩ := p384SymStep_sound hMA hSw
    have hS0A : csA.regs.get .s0 = .ptr 0 pOut offOut := congrArg (fun x => x.2.2.1) hOutA
    have hA0A : csA.regs.get .a0 = .ptr 1 pIn offIn := congrArg (fun x => x.2.2.2.1) hOutA
    have hA1A : (csA.regs.get .a1).eval = st.data.regs.X11 + 4294967295#32 :=
      congrArg (fun x => x.2.2.2.2.2.1) hOutA
    have hCalA : p384CalleeOfSym csA.regs =
        { p384CalleeOfRf st.data.regs with s0 := pOut + offOut } :=
      congrArg (fun x => x.2.2.2.2.2.2) hOutA
    have hSub1 : BitVec.ofNat 32 (k + 1) + 4294967295#32 = BitVec.ofNat 32 k :=
      bv32_ofNat_sub_one (by omega)
    have hTail1 : p384SymStep ⟨0x60090326#32, csA.regs, mK'⟩ =
        some ⟨0x60090328#32, csA.regs.set .s0 (.ptr 0 pOut (offOut + 4#32)), mK'⟩ := by
      rw [p384SymStep_at 0x60090326#32 2 (.ADDI .s0 .s0 (.int64 4))]
      simp [p384SymOp, p384SymAlu, hS0A]
    obtain ⟨stT1, hPT1, hMT1⟩ := p384SymStep_sound hMW hTail1
    have hTail2 : p384SymStep ⟨0x60090328#32,
          csA.regs.set .s0 (.ptr 0 pOut (offOut + 4#32)), mK'⟩ =
        some ⟨0x6009032a#32,
          (csA.regs.set .s0 (.ptr 0 pOut (offOut + 4#32))).set .a0
            (.ptr 1 pIn (offIn + 4294967292#32)), mK'⟩ := by
      rw [p384SymStep_at 0x60090328#32 2 (.ADDI .a0 .a0 (.int64 (-4)))]
      simp [p384SymOp, p384SymAlu, CryptoRegsV2.get_set, hA0A]
    obtain ⟨stE, hPT2, hME⟩ := p384SymStep_sound hMT1 hTail2
    have hA1E : stE.data.regs.get .a1 = BitVec.ofNat 32 k := by
      have h := (hME.2.1 .a1).1
      rw [CryptoRegsV2.get_set, CryptoRegsV2.get_set] at h
      simp only [ne_eq, reduceCtorEq, false_and, ↓reduceIte] at h
      rw [h, hA1A]
      have hX11 : st.data.regs.X11 = BitVec.ofNat 32 (k + 1) := hA1K
      rw [hX11]
      exact hSub1
    have hBrE := p384Step_bne_at 0x6009032a#32 2 .a1 .x0 (-36) hME.1
    rw [hA1E, RegFile.get_x0, bv32_ofNat_ne_zero_iff (by omega)] at hBrE
    have hNextPc : (if (k != 0) = true then 0x6009032a#32 + (-36 : Int64).toBitVec.setWidth 32
        else 0x6009032a#32 + BitVec.ofNat 32 2) =
        (if k = 0 then 0x6009032c#32 else 0x60090306#32) := by
      by_cases hk0 : k = 0 <;> simp [hk0]
    rw [hNextPc] at hBrE
    have hIdx1 : 12 - k = idx + 1 := by omega
    have hAdd4 : offOut + 4#32 = BitVec.ofNat 32 (4 * (idx + 1)) := bv32_ofNat_add_four
    have hCalE : p384CalleeOfRf stE.data.regs =
        { c0 with sp := spB, s0 := pOut + BitVec.ofNat 32 (4 * (12 - k)), s1 := pIn } := by
      rw [p384CalleeOfRf_eq_of_agree hME.2.1]
      have hS0E : (((csA.regs.set .s0 (.ptr 0 pOut (offOut + 4#32))).set .a0
          (.ptr 1 pIn (offIn + 4294967292#32))).get .s0).eval =
          pOut + BitVec.ofNat 32 (4 * (12 - k)) := by
        simp [CryptoRegsV2.get_set, RVal.eval, hAdd4, hIdx1]
      have hOther : ∀ r : Reg, r ≠ .s0 → r ≠ .a0 →
          (((csA.regs.set .s0 (.ptr 0 pOut (offOut + 4#32))).set .a0
            (.ptr 1 pIn (offIn + 4294967292#32))).get r).eval =
          (csA.regs.get r).eval := fun r h1 h2 => by
        simp [CryptoRegsV2.get_set, Ne.symm h1, Ne.symm h2]
      unfold p384CalleeOfSym
      rw [hOther .sp (by decide) (by decide), hOther .gp (by decide) (by decide),
          hOther .tp (by decide) (by decide), hS0E,
          hOther .s1 (by decide) (by decide), hOther .s2 (by decide) (by decide),
          hOther .s3 (by decide) (by decide), hOther .s4 (by decide) (by decide),
          hOther .s5 (by decide) (by decide), hOther .s6 (by decide) (by decide),
          hOther .s7 (by decide) (by decide), hOther .s8 (by decide) (by decide),
          hOther .s9 (by decide) (by decide), hOther .s10 (by decide) (by decide),
          hOther .s11 (by decide) (by decide)]
      have hC : p384CalleeOfSym csA.regs =
          { c0 with sp := spB, s0 := pOut + offOut, s1 := pIn } := by
        rw [hCalA, hCalK]
      change { p384CalleeOfSym csA.regs with s0 := pOut + BitVec.ofNat 32 (4 * (12 - k)) } = _
      rw [hC]
    refine ⟨1 + 1 + 1 + 1 + 7 + 1 + 1 + 1 + 1, _,
      (((((((hPB1.trans hPB2).trans hPB3).trans hPB4).trans hPA).trans hPW).trans
        hPT1).trans hPT2).trans hBrE,
      by omega, rfl, hCalE, ?_, hA1E, wsOut', ?_, p384Mem2_unmatch hME.2.2⟩
    · intro hkPos
      have h : stE.data.regs.get .a0 = pIn + (offIn + 4294967292#32) := by
        simpa [CryptoRegsV2.get_set, RVal.eval] using (hME.2.1 .a0).1
      rw [h]
      apply congrArg (pIn + ·)
      apply BitVec.eq_of_toNat_eq
      rw [hOffInEq, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    · intro j hj
      by_cases hjEq : j = idx
      · subst hjEq
        simp only [wsOut', beq_self_eq_true, ↓reduceIte]
        have hP := pack_be_u32 b3 b2 b1 b0
        have h44 : 44 - 4 * idx = 4 * k := by omega
        have h45 : 45 - 4 * idx = 4 * k + 1 := by omega
        have h46 : 46 - 4 * idx = 4 * k + 2 := by omega
        have h47 : 47 - 4 * idx = 4 * k + 3 := by omega
        rw [h44, h45, h46, h47]; exact hP
      · simp only [wsOut', beq_false_of_ne hjEq]
        exact hLimbsK j (by omega)
  obtain ⟨nLoop, st4, hLoop, ⟨_, hPc4, hCal4, _, _, wsOut, hLimbs4, hMem4⟩⟩ :=
    p384Loop_ind I hLoopStep 12 _ hInit
  simp only [↓reduceIte, Nat.sub_zero] at hPc4 hLimbs4
  have hFeEq : wordsToFe12 wsOut = fe12OfNat (beBytesVal ((List.range 48).map bs)) := by
    have hBeRec : ∀ m ≤ 12,
        ((List.range (4 * m)).map bs).foldl (fun a b => a * 256 + b.toNat) 0 *
          2 ^ (32 * (12 - m)) + limbsVal wsOut (12 - m) =
        limbsVal wsOut 12 := by
      intro m hm
      induction m with
      | zero => simp [limbsVal]
      | succ j ih =>
        have h12j : 12 - j = (12 - (j + 1)) + 1 := by omega
        rw [← ih (by omega), h12j]
        simp only [limbsVal]
        have hLj := hLimbs4 (12 - (j + 1)) (by omega)
        have h44 : 44 - 4 * (12 - (j + 1)) = 4 * j := by omega
        have h45 : 45 - 4 * (12 - (j + 1)) = 4 * j + 1 := by omega
        have h46 : 46 - 4 * (12 - (j + 1)) = 4 * j + 2 := by omega
        have h47 : 47 - 4 * (12 - (j + 1)) = 4 * j + 3 := by omega
        rw [h44, h45, h46, h47] at hLj
        rw [foldl_be_step bs j 0, hLj]
        have hPow : 2 ^ (32 * (12 - (j + 1) + 1)) =
            2 ^ 32 * 2 ^ (32 * (12 - (j + 1))) := by
          rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm]
        rw [hPow, show (2 ^ 32 : Nat) = 256 * 256 * 256 * 256 by decide]
        generalize ((List.range (4 * j)).map bs).foldl (fun a b => a * 256 + b.toNat) 0 = A
        generalize 2 ^ (32 * (12 - (j + 1))) = P
        have hMul : ((((A * 256 + (bs (4 * j)).toNat) * 256 + (bs (4 * j + 1)).toNat) * 256 +
            (bs (4 * j + 2)).toNat) * 256 + (bs (4 * j + 3)).toNat) * P =
            A * (256 * 256 * 256 * 256 * P) +
            ((((bs (4 * j)).toNat * 256 + (bs (4 * j + 1)).toNat) * 256 +
              (bs (4 * j + 2)).toNat) * 256 + (bs (4 * j + 3)).toNat) * P := by
          grind
        omega
    have hValEq : beBytesVal ((List.range 48).map bs) = fe12Val (wordsToFe12 wsOut) := by
      have h12 := hBeRec 12 (Nat.le_refl 12)
      rw [show (12 - 12 : Nat) = 0 from rfl, show limbsVal wsOut 0 = 0 from rfl,
        show (32 * 0 : Nat) = 0 from rfl, Nat.pow_zero, Nat.mul_one, Nat.add_zero,
        show (4 * 12 : Nat) = 48 from rfl] at h12
      unfold beBytesVal fe12Val
      rw [h12]
      exact limbsVal_congr (fun i hi => by simp [hi, wordsToFe12])
    apply fe12Val_injective
    rw [hValEq, fe12Val_fe12OfNat_of_lt (fe12Val_lt _)]
  have hMem4' : st4.data.dmem =⋆ (P384Region.word spB 4 w1).asSep ⋆
      (fe12Sep pOut (wordsToFe12 wsOut) ⋆ ((P384Region.byte pIn 48 bs).asSep ⋆ frame)) := by
    rw [wordRegion_eq_fe12Sep] at hMem4; dsimp only [frameLoop] at hMem4; fperm
  let m4 : P384Mem := { P384Mem.empty with r0 := .word spB 4 w1 }
  let cr4 := (CryptoRegsV2.ofRegFile st4.data.regs).set .sp (.ptr 0 spB 0#32)
  have hM4 : (⟨0x6009032c#32, cr4, m4⟩ : P384SymState).Matches
      (fe12Sep pOut (wordsToFe12 wsOut) ⋆ ((P384Region.byte pIn 48 bs).asSep ⋆ frame)) st4 :=
    ⟨hPc4, p384RegsAgree_eq_set (p384RegsAgree_ofRegFile m4 st4.data.regs)
      .sp (.ptr 0 spB 0#32) rfl (by
        have hSp4 : st4.data.regs.get .sp = spB := congrArg P384Callee.sp hCal4
        simp [hSp4, RVal.eval]),
      p384Mem1_matches (bv32_word_valid_of_sub (n := 4) hSpAl hSpGe) hMem4'⟩
  obtain ⟨regs5, w5, st5, hP5, hPc5, hAg5, hMem5, hOut5⟩ :=
    p384Trace_mem1_checkpoint chk_be_epi hM4
      (fun regs _ => ((regs.get .ra).eval, p384CalleeOfSym regs))
      (w1 3, { p384CalleeOfRf st4.data.regs with sp := spB + 16#32, s0 := w1 2, s1 := w1 1 }) rfl
  have hRa5 : st5.data.regs.get .ra = ra :=
    ((hAg5 .ra).1.trans (congrArg Prod.fst hOut5)).trans hW3
  have hCal5 : p384CalleeOfRf st5.data.regs = c0 := by
    have hS5 : p384CalleeOfSym regs5 =
        { p384CalleeOfRf st4.data.regs with sp := spB + 16#32, s0 := w1 2, s1 := w1 1 } :=
      congrArg Prod.snd hOut5
    rw [p384CalleeOfRf_eq_of_agree hAg5, hS5, hCal4, hSpB, hW2, hW1]
    dsimp only [c0, p384CalleeOfRf]
    rw [hSp]
  have hRet := p384Step_ret_at 0x60090334#32 2 hPc5 hRa5 hRaAl
  rw [hFeEq] at hMem5
  refine ⟨8 + 2 + nMs + 2 + 1 + nLoop + 4 + 1, _, w5,
    (((((hP1.trans hMs).trans hP3).trans hBr0).trans hLoop).trans hP5).trans hRet,
    rfl, hRa5, p384AbiPreserved_of_calleeEq hCal5, ?_⟩
  change _ =⋆ stackSep sp 4 w5 ⋆ _
  unfold stackSep; rw [show BitVec.ofNat 32 (4 * 4) = 16#32 from rfl]; exact hMem5

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384
