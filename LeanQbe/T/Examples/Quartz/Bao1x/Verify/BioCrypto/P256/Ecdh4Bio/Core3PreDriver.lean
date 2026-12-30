/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.Core3PreStages14

/-!
# Core 3 Precomputation Drivers — Stages 5–6 (`Ecdh4Bio.Core3PreDriver`)

Proves `c3_stages5to6_exec` (`0x00d2..0x0156`: 7× Stage 5 backward norm + Stage 6 Win64 init +
`S_WIN = 63`), re-exporting Stages 1–4 from `Core3PreStages14`.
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

/-! ## 1. Reusable `SLBlock4` + Call Combo Helpers -/

private theorem c3_sl1_a3 {pc sz : Nat} {imm : Int64} {v : BitVec 32}
    (hblk : decodeSLBlock4 3 pc 1 = some [(pc, .imm .addi .a3 .x0 imm, sz)])
    (hv : 0#32 + imm.toBitVec.setWidth 32 = v)
    {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 3)) (hnt : c₀.trapped = false)
    (hnp : c₀.pendingWb = none)
    (hpc : c₀.pc = BitVec.ofNat 32 pc) (hsp : c₀.regs.get .sp = c3Sp) :
    CoreObsIoExec 3 [(BitVec.ofNat 32 pc, none, .pure)]
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        im' = im₀ ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = BitVec.ofNat 32 (pc + sz) ∧ c'.regs.get .sp = c3Sp ∧ c'.regs.get .a3 = v) := by
  obtain ⟨r₀, hr₀⟩ : ∃ r, r = SRegs.ofCore c₀ := ⟨_, rfl⟩
  have hc0 : r₀.toCore (BitVec.ofNat 32 pc) = c₀ := by
    rw [hr₀, ← hpc]; exact SRegs.toCore_ofCore hnt hnp
  have hb := (coreObsIoExec_of_slBlock4S hblk r₀ im₀ []
    (coreImemLoaded_of_imemMatchesImage 3 him) ⟨trivial, trivial⟩).1
  dsimp only [evalSLBlock4S, execMini4S, slBlockEndPc, evalImmOp4, SRegs.get, SRegs.set] at hb
  rw [hv] at hb
  refine hb.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc0.symm, hi⟩) fun c' im' ⟨hc', hi'⟩ => ?_
  subst hc' hi'
  exact ⟨rfl, rfl, rfl, rfl, hr₀ ▸ hsp, rfl⟩

private theorem c3_evSet_step {pc sz : Nat} {imm : Int64} {ev32 : BitVec 32} {ev24 : BitVec 24}
    {jalOfs : Int64} {b : Fin 3}
    (hblk : decodeSLBlock4 3 pc 1 = some [(pc, .imm .addi .a3 .x0 imm, sz)])
    (hv : 0#32 + imm.toBitVec.setWidth 32 = ev32)
    (hjal : checkJalAt 3 (pc + sz) .ra jalOfs 2 = true)
    (htgt : (BitVec.ofNat 32 (pc + sz) + jalOfs.toBitVec.setWidth 32) &&& ~~~1#32 = 0x03f0#32)
    (hret : (BitVec.ofNat 32 (pc + sz) + 2#32) &&& ~~~1#32 = BitVec.ofNat 32 (pc + sz + 2))
    (hm24 : (ev32 <<< bankSh b).setWidth 24 = ev24 <<< bankSh b)
    {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 3)) (hnt : c₀.trapped = false)
    (hnp : c₀.pendingWb = none)
    (hpc : c₀.pc = BitVec.ofNat 32 pc) (hsp : c₀.regs.get .sp = c3Sp)
    (hsh : im₀.readWord (BitVec.ofNat 10 920) = BitVec.ofNat 32 (bankSh b)) :
    CoreObsIoExec 3
      ([(BitVec.ofNat 32 pc, none, .pure), (BitVec.ofNat 32 (pc + sz), none, .pure)] ++
       evSetTrace 0x03f0 c3ShAddr (ev24 <<< bankSh b))
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        im' = im₀ ∧ ImemMatchesImage im' (imgOfCore 3) ∧ c'.trapped = false ∧
        c'.pendingWb = none ∧ c'.pc = BitVec.ofNat 32 (pc + sz + 2) ∧ c'.regs.get .sp = c3Sp) :=
  (c3_sl1_a3 hblk hv him hnt hnp hpc hsp).trans
    (coreObsIoExec_pointwise fun _ _ ⟨hi, hnt1, hnp1, hpc1, hsp1, ha31⟩ => by
      subst hi
      exact c3_call_evSet hjal htgt hret ev32 ev24 b hm24 him hnt1 hnp1 hpc1 hsp1 ha31 hsh)

private theorem c3_evWait_step {pc sz : Nat} {imm : Int64} {ev32 : BitVec 32}
    {jalOfs : Int64} {b : Fin 3}
    (hblk : decodeSLBlock4 3 pc 1 = some [(pc, .imm .addi .a3 .x0 imm, sz)])
    (hv : 0#32 + imm.toBitVec.setWidth 32 = ev32)
    (hjal : checkJalAt 3 (pc + sz) .ra jalOfs 2 = true)
    (htgt : (BitVec.ofNat 32 (pc + sz) + jalOfs.toBitVec.setWidth 32) &&& ~~~1#32 = 0x03e4#32)
    (hret : (BitVec.ofNat 32 (pc + sz) + 2#32) &&& ~~~1#32 = BitVec.ofNat 32 (pc + sz + 2))
    (hnz : (ev32 <<< bankSh b) ≠ 0#32)
    {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 3)) (hnt : c₀.trapped = false)
    (hnp : c₀.pendingWb = none)
    (hpc : c₀.pc = BitVec.ofNat 32 pc) (hsp : c₀.regs.get .sp = c3Sp)
    (hsh : im₀.readWord (BitVec.ofNat 10 920) = BitVec.ofNat 32 (bankSh b)) :
    CoreObsIoExec 3
      ([(BitVec.ofNat 32 pc, none, .pure), (BitVec.ofNat 32 (pc + sz), none, .pure)] ++
       evWaitTrace 0x03e4 c3ShAddr (ev32 <<< bankSh b))
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        im' = im₀ ∧ ImemMatchesImage im' (imgOfCore 3) ∧ c'.trapped = false ∧
        c'.pendingWb = none ∧ c'.pc = BitVec.ofNat 32 (pc + sz + 2) ∧ c'.regs.get .sp = c3Sp) :=
  (c3_sl1_a3 hblk hv him hnt hnp hpc hsp).trans
    (coreObsIoExec_pointwise fun _ _ ⟨hi, hnt1, hnp1, hpc1, hsp1, ha31⟩ => by
      subst hi; exact c3_call_evWait hjal htgt hret ev32 b hnz him hnt1 hnp1 hpc1 hsp1 ha31 hsh)

private theorem c3_push8_step {pc fnPc : Nat} {fid : FifoId} {ofs jalOfs : Int64} {ptr : BitVec 32}
    {ws : List (BitVec 32)}
    (hblk : decodeSLBlock4 3 pc 1 = some [(pc, .imm .addi .a0 .sp ofs, 2)])
    (hp : c3Sp + ofs.toBitVec.setWidth 32 = ptr)
    (hcert : Push8Cert 3 fid fnPc)
    (hjal : checkJalAt 3 (pc + 2) .ra jalOfs 2 = true)
    (htgt : (BitVec.ofNat 32 (pc + 2) + jalOfs.toBitVec.setWidth 32) &&& ~~~1#32 =
      BitVec.ofNat 32 fnPc)
    (hret : (BitVec.ofNat 32 (pc + 2) + 2#32) &&& ~~~1#32 = BitVec.ofNat 32 (pc + 4))
    (hlocal : isLocalWordAddr ptr ∧ ptr.toNat + 32 ≤ 0x1000)
    {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 3)) (hnt : c₀.trapped = false)
    (hnp : c₀.pendingWb = none)
    (hpc : c₀.pc = BitVec.ofNat 32 pc) (hsp : c₀.regs.get .sp = c3Sp)
    (hws : imemReadWords im₀ ptr 8 = ws) :
    CoreObsIoExec 3
      ([(BitVec.ofNat 32 pc, none, .pure), (BitVec.ofNat 32 (pc + 2), none, .pure)] ++
       push8Trace fnPc fid ptr ws)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        im' = im₀ ∧ ImemMatchesImage im' (imgOfCore 3) ∧ c'.trapped = false ∧
        c'.pendingWb = none ∧ c'.pc = BitVec.ofNat 32 (pc + 4) ∧ c'.regs.get .sp = c3Sp) := by
  obtain ⟨r₀, hr₀⟩ : ∃ r, r = SRegs.ofCore c₀ := ⟨_, rfl⟩
  have hc0 : r₀.toCore (BitVec.ofNat 32 pc) = c₀ := by
    rw [hr₀, ← hpc]; exact SRegs.toCore_ofCore hnt hnp
  have hb := (coreObsIoExec_of_slBlock4S hblk r₀ im₀ []
    (coreImemLoaded_of_imemMatchesImage 3 him) ⟨trivial, trivial⟩).1
  dsimp only [evalSLBlock4S, execMini4S, slBlockEndPc, evalImmOp4, SRegs.get, SRegs.set] at hb
  rw [show r₀.sp = c3Sp from hr₀ ▸ hsp, hp] at hb
  refine (hb.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc0.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun _ _ ⟨hc1, hi1⟩ => ?_)
  subst hc1 hi1
  exact c3_call_push8 hcert hjal htgt hret him rfl rfl rfl rfl rfl hws hlocal

private theorem c3_feSqr_step {pc sz : Nat} {o0 o1 jalOfs : Int64} {outPtr xPtr : BitVec 32}
    (hblk : decodeSLBlock4 3 pc 2 =
      some [(pc, .imm .addi .a0 .sp o0, 2), (pc + 2, .imm .addi .a1 .sp o1, 2)])
    (hp0 : c3Sp + o0.toBitVec.setWidth 32 = outPtr)
    (hp1 : c3Sp + o1.toBitVec.setWidth 32 = xPtr)
    (hjal : checkJalAt 3 (pc + 4) .ra jalOfs sz = true)
    (htgt : (BitVec.ofNat 32 (pc + 4) + jalOfs.toBitVec.setWidth 32) &&& ~~~1#32 = 0x0910#32)
    (hret : (BitVec.ofNat 32 (pc + 4) + BitVec.ofNat 32 sz) &&& ~~~1#32 =
      BitVec.ofNat 32 (pc + 4 + sz))
    (houtStk : isCoreStackAddr 3 outPtr ∧ outPtr.toNat + 32 ≤ 0x1000)
    (hlo : 900 ≤ outPtr.toNat / 4)
    (hxLocal : isLocalWordAddr xPtr ∧ xPtr.toNat + 32 ≤ 0x1000)
    {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 3)) (hnt : c₀.trapped = false)
    (hnp : c₀.pendingWb = none)
    (hpc : c₀.pc = BitVec.ofNat 32 pc) (hsp : c₀.regs.get .sp = c3Sp) :
    CoreObsIoExec 3
      ([(BitVec.ofNat 32 pc, none, .pure), (BitVec.ofNat 32 (pc + 2), none, .pure),
        (BitVec.ofNat 32 (pc + 4), none, .pure)] ++
       feSqrCompactTrace 0x0910 0x06e0#32 0x044c#32 c3Sp outPtr xPtr
         (BitVec.ofNat 32 (pc + 4 + sz)))
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 3) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = BitVec.ofNat 32 (pc + 4 + sz) ∧ c'.regs.get .sp = c3Sp ∧
        (imemReadFe8 im' outPtr).val = ecdh4Sqr (imemReadFe8 im₀ xPtr).val ∧
        (∀ w : Nat, w < 1024 → (w < 900 ∨ 920 ≤ w) →
          (w < outPtr.toNat / 4 ∨ outPtr.toNat / 4 + 8 ≤ w) →
          im'.readWord (BitVec.ofNat 10 w) = im₀.readWord (BitVec.ofNat 10 w))) := by
  obtain ⟨r₀, hr₀⟩ : ∃ r, r = SRegs.ofCore c₀ := ⟨_, rfl⟩
  have hc0 : r₀.toCore (BitVec.ofNat 32 pc) = c₀ := by
    rw [hr₀, ← hpc]; exact SRegs.toCore_ofCore hnt hnp
  have hb := (coreObsIoExec_of_slBlock4S hblk r₀ im₀ []
    (coreImemLoaded_of_imemMatchesImage 3 him) ⟨trivial, trivial, trivial⟩).1
  dsimp only [evalSLBlock4S, execMini4S, slBlockEndPc, evalImmOp4, SRegs.get, SRegs.set] at hb
  rw [show r₀.sp = c3Sp from hr₀ ▸ hsp, hp0, hp1, show pc + 2 + 2 = pc + 4 by omega] at hb
  refine (hb.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc0.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun _ _ ⟨hc1, hi1⟩ => ?_)
  subst hc1 hi1
  exact c3_call_feSqr hjal htgt hret him rfl rfl rfl rfl rfl rfl houtStk hlo hxLocal

private theorem c3_feMul2_step {pc : Nat} {o0 o1 o2 jalOfs : Int64}
    {outPtr aPtr bPtr : BitVec 32} {va vb : Nat}
    (hblk : decodeSLBlock4 3 pc 3 =
      some [(pc, .imm .addi .a0 .sp o0, 2), (pc + 2, .imm .addi .a1 .sp o1, 2),
            (pc + 4, .imm .addi .a2 .sp o2, 2)])
    (hp0 : c3Sp + o0.toBitVec.setWidth 32 = outPtr)
    (hp1 : c3Sp + o1.toBitVec.setWidth 32 = aPtr)
    (hp2 : c3Sp + o2.toBitVec.setWidth 32 = bPtr)
    (hjal : checkJalAt 3 (pc + 6) .ra jalOfs 4 = true)
    (htgt : (BitVec.ofNat 32 (pc + 6) + jalOfs.toBitVec.setWidth 32) &&& ~~~1#32 = 0x0b80#32)
    (hret : (BitVec.ofNat 32 (pc + 6) + 4#32) &&& ~~~1#32 = BitVec.ofNat 32 (pc + 6 + 4))
    (houtStk : isCoreStackAddr 3 outPtr ∧ outPtr.toNat + 32 ≤ 0x1000)
    (hlo : 900 ≤ outPtr.toNat / 4)
    (haLocal : isLocalWordAddr aPtr ∧ aPtr.toNat + 32 ≤ 0x1000)
    (hbLocal : isLocalWordAddr bPtr ∧ bPtr.toNat + 32 ≤ 0x1000)
    (haDisj : aPtr.toNat / 4 + 8 ≤ 900 ∨ 920 ≤ aPtr.toNat / 4)
    (hbDisj : bPtr.toNat / 4 + 8 ≤ 900 ∨ 920 ≤ bPtr.toNat / 4)
    {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 3)) (hnt : c₀.trapped = false)
    (hnp : c₀.pendingWb = none)
    (hpc : c₀.pc = BitVec.ofNat 32 pc) (hsp : c₀.regs.get .sp = c3Sp)
    (ha : (imemReadFe8 im₀ aPtr).val = va) (hbv : (imemReadFe8 im₀ bPtr).val = vb) :
    CoreObsIoExec 3
      ([(BitVec.ofNat 32 pc, none, .pure), (BitVec.ofNat 32 (pc + 2), none, .pure),
        (BitVec.ofNat 32 (pc + 4), none, .pure), (BitVec.ofNat 32 (pc + 6), none, .pure)] ++
       c3Mul2Trace outPtr aPtr bPtr (BitVec.ofNat 32 (pc + 6 + 4)) va vb)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 3) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = BitVec.ofNat 32 (pc + 6 + 4) ∧ c'.regs.get .sp = c3Sp ∧
        (imemReadFe8 im' outPtr).val = ecdh4Mul va vb ∧
        (∀ w : Nat, w < 1024 → (w < 900 ∨ 920 ≤ w) →
          (w < outPtr.toNat / 4 ∨ outPtr.toNat / 4 + 8 ≤ w) →
          im'.readWord (BitVec.ofNat 10 w) = im₀.readWord (BitVec.ofNat 10 w))) := by
  obtain ⟨r₀, hr₀⟩ : ∃ r, r = SRegs.ofCore c₀ := ⟨_, rfl⟩
  have hc0 : r₀.toCore (BitVec.ofNat 32 pc) = c₀ := by
    rw [hr₀, ← hpc]; exact SRegs.toCore_ofCore hnt hnp
  have hb := (coreObsIoExec_of_slBlock4S hblk r₀ im₀ []
    (coreImemLoaded_of_imemMatchesImage 3 him) ⟨trivial, trivial, trivial, trivial⟩).1
  dsimp only [evalSLBlock4S, execMini4S, slBlockEndPc, evalImmOp4, SRegs.get, SRegs.set] at hb
  rw [show r₀.sp = c3Sp from hr₀ ▸ hsp, hp0, hp1, hp2, show pc + 2 + 2 + 2 = pc + 6 by omega] at hb
  have hcall := c3_call_feMul2 hjal htgt hret
    (outPtr := outPtr) (aPtr := aPtr) (bPtr := bPtr) (a := va) (b := vb)
    (c₀ := ({ r₀ with sp := c3Sp, a0 := outPtr, a1 := aPtr, a2 := bPtr }).toCore
      (BitVec.ofNat 32 (pc + 6)))
    him rfl rfl rfl rfl rfl rfl rfl ha hbv
    houtStk hlo haLocal hbLocal haDisj hbDisj
  generalize c3Mul2Trace outPtr aPtr bPtr (BitVec.ofNat 32 (pc + 6 + 4)) va vb = trM at hcall ⊢
  refine (hb.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc0.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun _ _ ⟨hc1, hi1⟩ => ?_)
  subst hc1 hi1; exact hcall

private theorem readWords_of_fe8_val {im : Imem} {ptr : BitVec 32} {v : Nat}
    (hv : (imemReadFe8 im ptr).val = v) (hlt : v < 2 ^ 256) :
    imemReadWords im ptr 8 = w8OfNat v := by
  rw [← imemReadFe8_toList, fe8_eq_of_val_eq (hv.trans (fe8OfNat_val _ hlt).symm),
    fe8OfNat_toList]

/-! ## 2. Stage 5 (7× Backward Norm) & Stage 6 (Win64 Init, `0x00d2..0x0156`) -/

private theorem c3_bwd_part1_exec (b : Fin 3) (bs : Ecdh4BwdStep)
    (hinv2Lt : bs.invZ2 < 2 ^ 256) (hinv3Lt : bs.invZ3 < 2 ^ 256)
    (hinv2Eq : bs.invZ2 = ecdh4Sqr bs.invZIn) (hinv3Eq : bs.invZ3 = ecdh4Mul bs.invZ2 bs.invZIn)
    {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 3)) (hnt : c₀.trapped = false)
    (hnp : c₀.pendingWb = none)
    (hpc : c₀.pc = 0x00d2#32) (hsp : c₀.regs.get .sp = c3Sp)
    (hsh : im₀.readWord (BitVec.ofNat 10 920) = BitVec.ofNat 32 (bankSh b))
    (hz : (imemReadFe8 im₀ c3Z).val = bs.invZIn) :
    CoreObsIoExec 3
      (([(0x00d2#32, none, .pure), (0x00d4#32, none, .pure), (0x00d6#32, none, .pure)] ++
        feSqrCompactTrace 0x0910 0x06e0#32 0x044c#32 c3Sp c3Zsq c3Z 0x00da#32) ++
       (([(0x00da#32, none, .pure), (0x00dc#32, none, .pure)] ++
         push8Trace 0x0380 1 c3Zsq (w8OfNat bs.invZ2)) ++
        (([(0x00de#32, none, .pure), (0x00e0#32, none, .pure)] ++
          evSetTrace 0x03f0 c3ShAddr (4#24 <<< bankSh b)) ++
         (([(0x00e2#32, none, .pure), (0x00e4#32, none, .pure),
            (0x00e6#32, none, .pure), (0x00e8#32, none, .pure)] ++
           c3Mul2Trace c3Y4 c3Zsq c3Z 0x00ec#32 bs.invZ2 bs.invZIn) ++
          (([(0x00ec#32, none, .pure), (0x00ee#32, none, .pure)] ++
            evSetTrace 0x03f0 c3ShAddr (8#24 <<< bankSh b)) ++
           (([(0x00f0#32, none, .pure), (0x00f4#32, none, .pure)] ++
             evWaitTrace 0x03e4 c3ShAddr (32#32 <<< bankSh b)) ++
            (([(0x00f6#32, none, .pure), (0x00f8#32, none, .pure)] ++
              push8Trace 0x036c 0 c3Y4 (w8OfNat bs.invZ3)) ++
             ([(0x00fa#32, none, .pure), (0x00fe#32, none, .pure)] ++
              evSetTrace 0x03f0 c3ShAddr (64#24 <<< bankSh b)))))))))
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 3) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = 0x0100#32 ∧ c'.regs.get .sp = c3Sp ∧
        im'.readWord (BitVec.ofNat 10 920) = BitVec.ofNat 32 (bankSh b) ∧
        (imemReadFe8 im' c3Z).val = bs.invZIn ∧
        (∀ w : Nat, w < 1024 → (w = 921 ∨ (928 ≤ w ∧ w < 984)) →
          im'.readWord (BitVec.ofNat 10 w) = im₀.readWord (BitVec.ofNat 10 w))) := by
  refine (c3_feSqr_step c3_st20_lo.2.1 (by decide +kernel) (by decide +kernel) c3_st21_lo.1
    (by decide +kernel) (by decide +kernel) c3_stack_zsq (by decide +kernel)
    ⟨c3_local_of_stack c3_stack_z.1, c3_stack_z.2⟩ him hnt hnp hpc hsp).trans
    (coreObsIoExec_pointwise fun _ im₂ ⟨him2, hnt2, hnp2, hpc2, hsp2, hzsq2, hag2⟩ => ?_)
  rw [hz, ← hinv2Eq] at hzsq2
  have hsh2 :=
    (hag2 920 (by decide +kernel) (.inr (by decide +kernel)) (.inl (by decide +kernel))).trans hsh
  have hz2 : (imemReadFe8 im₂ c3Z).val = bs.invZIn := by
    rw [c3_readFe8_of_two hag2 (by decide +kernel) (by decide +kernel) (.inr (by decide +kernel))
      (.inl (by decide +kernel)), hz]
  refine (c3_push8_step c3_st20_lo.2.2.1 (by decide +kernel) c3_push8_f1_cert c3_st21_lo.2.1
    (by decide +kernel) (by decide +kernel) ⟨c3_local_of_stack c3_stack_zsq.1, c3_stack_zsq.2⟩
    him2 hnt2 hnp2 hpc2 hsp2 (readWords_of_fe8_val hzsq2 hinv2Lt)).trans
    (coreObsIoExec_pointwise fun _ _ ⟨hi4, him4, hnt4, hnp4, hpc4, hsp4⟩ => ?_)
  subst hi4
  refine (c3_evSet_step c3_st20_lo.2.2.2.1 (by decide +kernel) c3_st21_lo.2.2.1
    (by decide +kernel) (by decide +kernel)
    (c3_evSet_mask24 4#32 4#24 b (.inl ⟨rfl, rfl⟩)) him4 hnt4 hnp4 hpc4 hsp4 hsh2).trans
    (coreObsIoExec_pointwise fun _ _ ⟨hi6, him6, hnt6, hnp6, hpc6, hsp6⟩ => ?_)
  subst hi6
  refine (c3_feMul2_step c3_st20_lo.2.2.2.2.1 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) c3_st21_lo.2.2.2.1 (by decide +kernel) (by decide +kernel)
    c3_stack_y4 (by decide +kernel) ⟨c3_local_of_stack c3_stack_zsq.1, c3_stack_zsq.2⟩
    ⟨c3_local_of_stack c3_stack_z.1, c3_stack_z.2⟩ (.inr (by decide +kernel))
    (.inr (by decide +kernel)) him6 hnt6 hnp6 hpc6 hsp6 hzsq2 hz2).trans
    (coreObsIoExec_pointwise fun _ im₈ ⟨him8, hnt8, hnp8, hpc8, hsp8, hy4_8, hag8⟩ => ?_)
  rw [← hinv3Eq] at hy4_8
  have hsh8 :=
    (hag8 920 (by decide +kernel) (.inr (by decide +kernel)) (.inl (by decide +kernel))).trans hsh2
  refine (c3_evSet_step c3_st20_lo.2.2.2.2.2.1 (by decide +kernel) c3_st21_lo.2.2.2.2.1
    (by decide +kernel) (by decide +kernel)
    (c3_evSet_mask24 8#32 8#24 b (.inr (.inl ⟨rfl, rfl⟩))) him8 hnt8 hnp8 hpc8 hsp8 hsh8).trans
    (coreObsIoExec_pointwise fun _ _ ⟨hi10, him10, hnt10, hnp10, hpc10, hsp10⟩ => ?_)
  subst hi10
  refine (c3_evWait_step c3_st20_lo.2.2.2.2.2.2.1 (by decide +kernel) c3_st21_lo.2.2.2.2.2.1
    (by decide +kernel) (by decide +kernel)
    (c3_ev_nz 32#32 b (.inr (.inr (.inr (.inl rfl))))) him10 hnt10 hnp10 hpc10 hsp10 hsh8).trans
    (coreObsIoExec_pointwise fun _ _ ⟨hi12, him12, hnt12, hnp12, hpc12, hsp12⟩ => ?_)
  subst hi12
  refine (c3_push8_step c3_st20_lo.2.2.2.2.2.2.2.1 (by decide +kernel) c3_push8_f0_cert
    c3_st21_lo.2.2.2.2.2.2.1 (by decide +kernel) (by decide +kernel)
    ⟨c3_local_of_stack c3_stack_y4.1, c3_stack_y4.2⟩ him12 hnt12 hnp12 hpc12 hsp12
    (readWords_of_fe8_val hy4_8 hinv3Lt)).trans
    (coreObsIoExec_pointwise fun _ _ ⟨hi14, him14, hnt14, hnp14, hpc14, hsp14⟩ => ?_)
  subst hi14
  refine (c3_evSet_step c3_st20_lo.2.2.2.2.2.2.2.2.1 (by decide +kernel)
    c3_st21_lo.2.2.2.2.2.2.2.1 (by decide +kernel) (by decide +kernel)
    (c3_evSet_mask24 64#32 64#24 b (.inr (.inr (.inr (.inr ⟨rfl, rfl⟩)))))
    him14 hnt14 hnp14 hpc14 hsp14 hsh8).conseq (fun _ _ h => h)
    fun _ im' ⟨hi', him', hnt', hnp', hpc', hsp'⟩ => ?_
  subst hi'
  have hY4 : c3Y4.toNat / 4 = 992 := by decide +kernel
  have hZsq : c3Zsq.toNat / 4 = 984 := by decide +kernel
  have hagAll : ∀ w : Nat, w < 1024 → (w = 921 ∨ (928 ≤ w ∧ w < 984)) →
      im'.readWord (BitVec.ofNat 10 w) = im₀.readWord (BitVec.ofNat 10 w) := fun w hw h =>
    (hag8 w hw (by omega) (by omega)).trans (hag2 w hw (by omega) (by omega))
  exact ⟨him', hnt', hnp', hpc', hsp', hsh8,
    by rw [c3_readFe8_of_range (p := c3Z) (by decide +kernel) (by decide +kernel)
      (fun t ht => hagAll (976 + t) (by omega) (.inr (by omega))), hz], hagAll⟩

private theorem c3_bv32_neg1_add_neg1 :
    (0xffffffff#32 : BitVec 32) + 0xffffffff#32 = 0xfffffffe#32 := by decide +kernel

private theorem c3_bv32_neg1_toInt : (0xffffffff#32 : BitVec 32).toInt = -1 := by decide +kernel

private theorem c3_bv32_neg2_sge_neg1 : evalBrCond 3 0xfffffffe#32 0xffffffff#32 = false := by
  decide +kernel

private theorem c3_bv32_neg1_sge_neg1 : evalBrCond 3 0xffffffff#32 0xffffffff#32 = true := by
  decide +kernel

private theorem c3_bwd_tail_step_arith (step : Nat) (hstep : step < 7) :
    let itW : BitVec 32 := if step < 6 then BitVec.ofNat 32 (5 - step) else 0xffffffff#32
    let newIt := itW + 0xffffffff#32
    (step = 6 → evalBrCond 3 newIt 0xffffffff#32 = false) ∧
    (step < 6 →
      newIt = (if step + 1 < 6 then BitVec.ofNat 32 (5 - (step + 1)) else 0xffffffff#32) ∧
      evalBrCond 3 newIt 0xffffffff#32 = true) := by
  dsimp only
  refine ⟨fun hs6 => by subst hs6; simp only [show ¬(6 < 6) by omega, ↓reduceIte,
    c3_bv32_neg1_add_neg1, c3_bv32_neg2_sge_neg1], fun hlt6 => ?_⟩
  have hnew : (if step < 6 then BitVec.ofNat 32 (5 - step) else 0xffffffff#32) + 0xffffffff#32 =
      if step + 1 < 6 then BitVec.ofNat 32 (5 - (step + 1)) else 0xffffffff#32 := by
    simp only [hlt6, ↓reduceIte]
    by_cases h5 : step = 5
    · subst h5; simp only [show ¬(5 + 1 < 6) by omega, ↓reduceIte]; exact BitVec.zero_add _
    · simp only [show step + 1 < 6 by omega, ↓reduceIte,
        show 5 - (step + 1) = 5 - step - 1 by omega]
      exact c3_bv32_bwd_dec (5 - step) (by omega) (by omega)
  refine ⟨hnew, ?_⟩
  rw [hnew]
  by_cases h5 : step + 1 < 6
  · simp only [h5, ↓reduceIte, evalBrCond, BitVec.slt,
      bv32_toInt_ofNat_lt_c3 (5 - (step + 1)) (by omega), c3_bv32_neg1_toInt,
      Bool.not_eq_true', decide_eq_false_iff_not]; omega
  · simp only [h5, ↓reduceIte]; exact c3_bv32_neg1_sge_neg1

private theorem c3_bwd_tail_dec_gen (imm1 imm2 : Int64)
    (hi1 : BitVec.setWidth 32 imm1.toBitVec = 0xffffffff#32)
    (hi2 : BitVec.setWidth 32 imm2.toBitVec = 0xffffffff#32)
    (hblk : decodeSLBlock4 3 0x011e 4 = some
      [(0x011e, .lw .a0 .sp 4, 2), (0x0120, .imm .addi .a0 .a0 imm1, 2),
       (0x0122, .sw .a0 .sp 4, 2), (0x0124, .imm .addi .a1 .x0 imm2, 2)])
    (itW : BitVec 32) {c₄ : BioCoreState} {im₄ : Imem}
    (him4 : ImemMatchesImage im₄ (imgOfCore 3)) (hnt4 : c₄.trapped = false)
    (hnp4 : c₄.pendingWb = none) (hpc4 : c₄.pc = 0x011e#32) (hsp4 : c₄.regs.get .sp = c3Sp)
    (hit4 : im₄.readWord (BitVec.ofNat 10 921) = itW) :
    let newIt := itW + 0xffffffff#32
    CoreObsIoExec 3
      [(0x011e#32, some (false, c3IterAddr, 4), .pure), (0x0120#32, none, .pure),
       (0x0122#32, some (true, c3IterAddr, 4), .pure), (0x0124#32, none, .pure)]
      (fun c im => c = c₄ ∧ im = im₄)
      (fun c' im' =>
        ∃ r₅ : SRegs, c' = r₅.toCore 0x0126#32 ∧ r₅.sp = c3Sp ∧ r₅.a0 = newIt ∧
          r₅.a1 = 0xffffffff#32 ∧ im' = im₄.writeWord (BitVec.ofNat 10 921) newIt) := by
  dsimp only
  obtain ⟨r₄, hr₄⟩ : ∃ r, r = SRegs.ofCore c₄ := ⟨_, rfl⟩
  have hc4 : r₄.toCore 0x011e#32 = c₄ := by
    rw [hr₄, ← hpc4]; exact SRegs.toCore_ofCore hnt4 hnp4
  have hsp4' : r₄.sp = c3Sp := hr₄ ▸ hsp4
  have hloc4 : isLocalWordAddr (c3Sp + BitVec.setWidth 32 (4 : Int64).toBitVec) := by
    unfold isLocalWordAddr c3Sp; decide +kernel
  have hstk4 : isCoreStackAddr 3 (c3Sp + BitVec.setWidth 32 (4 : Int64).toBitVec) := by
    unfold isCoreStackAddr coreStackBase c3Sp; decide +kernel
  have hpre : SLBlock4PreS 3
      [(0x011e, .lw .a0 .sp 4, 2), (0x0120, .imm .addi .a0 .a0 imm1, 2),
       (0x0122, .sw .a0 .sp 4, 2), (0x0124, .imm .addi .a1 .x0 imm2, 2)] r₄ im₄ [] := by
    dsimp only [SLBlock4PreS, Mini4PreS, execMini4S, SRegs.get, SRegs.set]
    rw [hsp4']
    exact ⟨hloc4, trivial, hstk4, trivial, trivial⟩
  have hb4 := (coreObsIoExec_of_slBlock4S hblk r₄ im₄ []
    (coreImemLoaded_of_imemMatchesImage 3 him4) hpre).1
  dsimp only [evalSLBlock4S, execMini4S, slBlockEndPc, evalImmOp4, SRegs.get, SRegs.set] at hb4
  rw [hsp4', show c3Sp + BitVec.setWidth 32 (4 : Int64).toBitVec = c3IterAddr by decide +kernel,
    show BitVec.extractLsb' 2 10 c3IterAddr = BitVec.ofNat 10 921 by decide +kernel,
    hit4, hi1, hi2, BitVec.zero_add] at hb4
  exact hb4.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc4.symm, hi⟩) fun _ _ ⟨hc', hi'⟩ =>
    ⟨_, hc', rfl, rfl, rfl, hi'⟩

private theorem c3_bwd_tail_dec_br_exec (b : Fin 3) (step : Nat) (bs : Ecdh4BwdStep)
    (hstep : step < 7) {im₀ : Imem} {c₄ : BioCoreState} {im₄ : Imem}
    (him4 : ImemMatchesImage im₄ (imgOfCore 3)) (hnt4 : c₄.trapped = false)
    (hnp4 : c₄.pendingWb = none) (hpc4 : c₄.pc = 0x011e#32) (hsp4 : c₄.regs.get .sp = c3Sp)
    (hsh4 : im₄.readWord (BitVec.ofNat 10 920) = BitVec.ofNat 32 (bankSh (nextBank3 b)))
    (hit4 : im₄.readWord (BitVec.ofNat 10 921) =
      if step < 6 then BitVec.ofNat 32 (5 - step) else 0xffffffff#32)
    (hz4 : step < 6 → (imemReadFe8 im₄ c3Z).val = bs.invZNext)
    (hpr4 : ∀ w : Nat, w < 1024 → (928 ≤ w ∧ w < 976) →
      im₄.readWord (BitVec.ofNat 10 w) = im₀.readWord (BitVec.ofNat 10 w)) :
    CoreObsIoExec 3
      [(0x011e#32, some (false, c3IterAddr, 4), .pure), (0x0120#32, none, .pure),
       (0x0122#32, some (true, c3IterAddr, 4), .pure), (0x0124#32, none, .pure),
       (0x0126#32, none, .pure)]
      (fun c im => c = c₄ ∧ im = im₄)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 3) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = (if step = 6 then 0x012a#32 else 0x00d2#32) ∧ c'.regs.get .sp = c3Sp ∧
        im'.readWord (BitVec.ofNat 10 920) = BitVec.ofNat 32 (bankSh (nextBank3 b)) ∧
        (step < 6 →
          im'.readWord (BitVec.ofNat 10 921) =
            (if step + 1 < 6 then BitVec.ofNat 32 (5 - (step + 1)) else 0xffffffff#32) ∧
          (imemReadFe8 im' c3Z).val = bs.invZNext) ∧
        (∀ w : Nat, w < 1024 → (928 ≤ w ∧ w < 976) →
          im'.readWord (BitVec.ofNat 10 w) = im₀.readWord (BitVec.ofNat 10 w))) := by
  let itW : BitVec 32 := if step < 6 then BitVec.ofNat 32 (5 - step) else 0xffffffff#32
  let newIt := itW + 0xffffffff#32
  let im5 := im₄.writeWord (BitVec.ofNat 10 921) newIt
  have hag5 := c3_writeWord_agree im₄ 921 newIt (by decide +kernel)
  have him5 : ImemMatchesImage im5 (imgOfCore 3) := c3_imem_preserve him4 hag5 (by decide +kernel)
  have hsh5 := (hag5 920 (by decide +kernel) (.inl (by decide +kernel))).trans hsh4
  have hpr5 : ∀ w : Nat, w < 1024 → (928 ≤ w ∧ w < 976) →
      im5.readWord (BitVec.ofNat 10 w) = im₀.readWord (BitVec.ofNat 10 w) := fun w hw h =>
    (hag5 w hw (.inr (by omega))).trans (hpr4 w hw h)
  have harith := c3_bwd_tail_step_arith step hstep
  refine (c3_bwd_tail_dec_gen (-1) (-1) bv32_c3_neg1 bv32_c3_neg1
    c3_st20_lo.2.2.2.2.2.2.2.2.2.2.2.2.1 itW him4 hnt4 hnp4 hpc4 hsp4 hit4).trans
    (coreObsIoExec_pointwise fun _ _ ⟨r₅, hc5, hsp5, ha05, ha15, him5Eq⟩ => ?_)
  subst hc5 him5Eq
  by_cases hs6 : step = 6
  · refine (branchS_exec c3_st21_lo.2.2.2.2.2.2.2.2.2.2.2.2.1 r₅ im5
      (coreImemLoaded_of_imemMatchesImage 3 him5) (taken := false) (nextPc := 0x012a)
      (by dsimp only [SRegs.get]; rw [ha05, ha15]; exact harith.1 hs6)
      (by decide +kernel)).conseq (fun _ _ h => h) fun _ _ ⟨hc', hi'⟩ => ?_
    subst hc' hi'; simp only [hs6, ↓reduceIte]
    exact ⟨him5, rfl, rfl, rfl, hsp5, hsh5, fun h => by omega, hpr5⟩
  · have hlt6 : step < 6 := by omega
    refine (branchS_exec c3_st21_lo.2.2.2.2.2.2.2.2.2.2.2.2.1 r₅ im5
      (coreImemLoaded_of_imemMatchesImage 3 him5) (taken := true) (nextPc := 0x00d2)
      (by dsimp only [SRegs.get]; rw [ha05, ha15]; exact (harith.2 hlt6).2)
      bv32_c3_neg84).conseq (fun _ _ h => h) fun _ _ ⟨hc', hi'⟩ => ?_
    subst hc' hi'; simp only [hs6, ↓reduceIte]
    exact ⟨him5, rfl, rfl, rfl, hsp5, hsh5, fun _ =>
      ⟨by rw [← (harith.2 hlt6).1]; exact WordMem.readWord_writeWord_same ..,
       by rw [c3_readFe8_of_agree hag5 (by decide +kernel) (by decide +kernel)
            (.inr (by decide +kernel)), hz4 hlt6]⟩, hpr5⟩

private theorem c3_bwd_part2_tail_exec (b : Fin 3) (step : Nat) (bs : Ecdh4BwdStep)
    (hstep : step < 7) {im₀ : Imem} {c₁ : BioCoreState} {im₁ : Imem}
    (him1 : ImemMatchesImage im₁ (imgOfCore 3)) (hnt1 : c₁.trapped = false)
    (hnp1 : c₁.pendingWb = none) (hpc1 : c₁.pc = 0x0116#32) (hsp1 : c₁.regs.get .sp = c3Sp)
    (hsh1 : im₁.readWord (BitVec.ofNat 10 920) = BitVec.ofNat 32 (bankSh b))
    (hit1 : im₁.readWord (BitVec.ofNat 10 921) =
      if step < 6 then BitVec.ofNat 32 (5 - step) else 0xffffffff#32)
    (hz1 : step < 6 → (imemReadFe8 im₁ c3Z).val = bs.invZNext)
    (hpr1 : ∀ w : Nat, w < 1024 → (928 ≤ w ∧ w < 976) →
      im₁.readWord (BitVec.ofNat 10 w) = im₀.readWord (BitVec.ofNat 10 w)) :
    CoreObsIoExec 3
      (([(0x0116#32, none, .pure), (0x011a#32, none, .pure)] ++
        evWaitTrace 0x03e4 c3ShAddr (128#32 <<< bankSh b)) ++
       (([(0x011c#32, none, .pure)] ++ c3AdvSetATrace 0x03fc c3Sp (bankSh b)) ++
        [(0x011e#32, some (false, c3IterAddr, 4), .pure), (0x0120#32, none, .pure),
         (0x0122#32, some (true, c3IterAddr, 4), .pure), (0x0124#32, none, .pure),
         (0x0126#32, none, .pure)]))
      (fun c im => c = c₁ ∧ im = im₁)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 3) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = (if step = 6 then 0x012a#32 else 0x00d2#32) ∧ c'.regs.get .sp = c3Sp ∧
        im'.readWord (BitVec.ofNat 10 920) = BitVec.ofNat 32 (bankSh (nextBank3 b)) ∧
        (step < 6 →
          im'.readWord (BitVec.ofNat 10 921) =
            (if step + 1 < 6 then BitVec.ofNat 32 (5 - (step + 1)) else 0xffffffff#32) ∧
          (imemReadFe8 im' c3Z).val = bs.invZNext) ∧
        (∀ w : Nat, w < 1024 → (928 ≤ w ∧ w < 976) →
          im'.readWord (BitVec.ofNat 10 w) = im₀.readWord (BitVec.ofNat 10 w))) := by
  refine (c3_evWait_step c3_st20_lo.2.2.2.2.2.2.2.2.2.2.2.1 (by decide +kernel)
    c3_st21_lo.2.2.2.2.2.2.2.2.2.2.1 (by decide +kernel) (by decide +kernel)
    (c3_ev_nz 128#32 b (.inr (.inr (.inr (.inr (.inr rfl))))))
    him1 hnt1 hnp1 hpc1 hsp1 hsh1).trans
    (coreObsIoExec_pointwise fun _ _ ⟨hi3, him3, hnt3, hnp3, hpc3, hsp3⟩ => ?_)
  subst hi3
  refine (c3_call_advSetA c3_st21_lo.2.2.2.2.2.2.2.2.2.2.2.1 (by decide +kernel) (by decide +kernel)
    b him3 hnt3 hnp3 hpc3 hsp3 hsh1).trans
    (coreObsIoExec_pointwise fun _ _ ⟨him4, hnt4, hnp4, hpc4, hsp4, hsh4, hag4⟩ =>
      c3_bwd_tail_dec_br_exec b step bs hstep him4 hnt4 hnp4 hpc4 hsp4 hsh4
        ((hag4 921 (by decide +kernel) (.inr (by decide +kernel))).trans hit1)
        (fun hlt => by
          rw [c3_readFe8_of_agree hag4 (by decide +kernel) (by decide +kernel)
            (.inr (by decide +kernel)), hz1 hlt])
        (fun w hw h => (hag4 w hw (.inr (by omega))).trans (hpr1 w hw h)))

private theorem c3_bwd_part2_exec (b : Fin 3) (step : Nat) (bs : Ecdh4BwdStep) (h2v : Nat)
    (hstep : step < 7)
    (hnextEq : step < 6 → bs.invZNext = ecdh4Mul bs.invZIn h2v)
    {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 3)) (hnt : c₀.trapped = false)
    (hnp : c₀.pendingWb = none)
    (hpc : c₀.pc = 0x0100#32) (hsp : c₀.regs.get .sp = c3Sp)
    (hsh : im₀.readWord (BitVec.ofNat 10 920) = BitVec.ofNat 32 (bankSh b))
    (hit : im₀.readWord (BitVec.ofNat 10 921) =
      if step < 6 then BitVec.ofNat 32 (5 - step) else 0xffffffff#32)
    (hz : (imemReadFe8 im₀ c3Z).val = bs.invZIn)
    (hh2 : step < 6 → (imemReadFe8 im₀ (c3Htbl (5 - step))).val = h2v) :
    CoreObsIoExec 3
      ([(0x0100#32, some (false, c3IterAddr, 4), .pure)] ++
       ([(0x0102#32, none, .pure)] ++
        ((if decide (step = 6) then []
          else [(0x0106#32, none, .pure), (0x0108#32, none, .pure), (0x010a#32, none, .pure),
                (0x010e#32, none, .pure), (0x0110#32, none, .pure)] ++
               ((0x0112#32, none, .pure) ::
                c3Mul2Trace c3Z c3Z (c3Htbl (5 - step)) 0x0116#32 bs.invZIn h2v)) ++
         (([(0x0116#32, none, .pure), (0x011a#32, none, .pure)] ++
           evWaitTrace 0x03e4 c3ShAddr (128#32 <<< bankSh b)) ++
          (([(0x011c#32, none, .pure)] ++ c3AdvSetATrace 0x03fc c3Sp (bankSh b)) ++
           [(0x011e#32, some (false, c3IterAddr, 4), .pure), (0x0120#32, none, .pure),
            (0x0122#32, some (true, c3IterAddr, 4), .pure), (0x0124#32, none, .pure),
            (0x0126#32, none, .pure)])))))
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 3) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = (if step = 6 then 0x012a#32 else 0x00d2#32) ∧ c'.regs.get .sp = c3Sp ∧
        im'.readWord (BitVec.ofNat 10 920) = BitVec.ofNat 32 (bankSh (nextBank3 b)) ∧
        (step < 6 →
          im'.readWord (BitVec.ofNat 10 921) =
            (if step + 1 < 6 then BitVec.ofNat 32 (5 - (step + 1)) else 0xffffffff#32) ∧
          (imemReadFe8 im' c3Z).val = bs.invZNext) ∧
        (∀ w : Nat, w < 1024 → (928 ≤ w ∧ w < 976) →
          im'.readWord (BitVec.ofNat 10 w) = im₀.readWord (BitVec.ofNat 10 w))) := by
  obtain ⟨r₀, hr₀⟩ : ∃ r, r = SRegs.ofCore c₀ := ⟨_, rfl⟩
  have hc0 : r₀.toCore 0x0100#32 = c₀ := by rw [hr₀, ← hpc]; exact SRegs.toCore_ofCore hnt hnp
  have hsp0 : r₀.sp = c3Sp := hr₀ ▸ hsp
  have hloc : isLocalWordAddr (c3Sp + BitVec.setWidth 32 (4 : Int64).toBitVec) := by
    unfold isLocalWordAddr c3Sp; decide +kernel
  have hpre0 : SLBlock4PreS 3 c3B_0100 r₀ im₀ [] := by
    dsimp only [SLBlock4PreS, c3B_0100, Mini4PreS, SRegs.get]; rw [hsp0]; exact ⟨hloc, trivial⟩
  have hb0 := (coreObsIoExec_of_slBlock4S c3_st20_lo.2.2.2.2.2.2.2.2.2.1 r₀ im₀ []
    (coreImemLoaded_of_imemMatchesImage 3 him) hpre0).1
  dsimp only [evalSLBlock4S, c3B_0100, execMini4S, slBlockEndPc, SRegs.get, SRegs.set] at hb0
  rw [hsp0, show c3Sp + BitVec.setWidth 32 (4 : Int64).toBitVec = c3IterAddr by decide +kernel,
    show BitVec.extractLsb' 2 10 c3IterAddr = BitVec.ofNat 10 921 by decide +kernel, hit] at hb0
  refine (hb0.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc0.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun _ im₁ ⟨hc1, him1⟩ => ?_)
  subst hc1; rw [him1]
  by_cases hs6 : step = 6
  · subst hs6
    simp only [decide_true, ↓reduceIte, List.nil_append]
    have hbr := branchS_exec c3_st21_lo.2.2.2.2.2.2.2.2.1
      { r₀ with sp := c3Sp, a3 := 0xffffffff#32 } im₀
      (coreImemLoaded_of_imemMatchesImage 3 him) (taken := true) (nextPc := 0x0116)
      (by dsimp only [SRegs.get]; decide +kernel) (by decide +kernel)
    refine hbr.trans (coreObsIoExec_pointwise fun _ _ ⟨hc2, hi2⟩ => ?_)
    subst hc2 hi2
    exact c3_bwd_part2_tail_exec b 6 bs (by decide +kernel) him rfl rfl rfl rfl hsh hit
      (fun h => by omega) (fun _ _ _ => rfl)
  · have hlt6 : step < 6 := by omega
    simp only [hs6, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hntk : evalBrCond 2 (BitVec.ofNat 32 (5 - step)) 0#32 = false := by
      simp only [evalBrCond, BitVec.slt, bv32_toInt_ofNat_lt_c3 (5 - step) (by omega),
        bv32_toInt_ofNat_lt_c3 0 (by decide +kernel), decide_eq_false_iff_not]; omega
    have hbr := branchS_exec c3_st21_lo.2.2.2.2.2.2.2.2.1
      { r₀ with sp := c3Sp, a3 := BitVec.ofNat 32 (5 - step) } im₀
      (coreImemLoaded_of_imemMatchesImage 3 him) (taken := false) (nextPc := 0x0106)
      (by dsimp only [SRegs.get]; exact hntk) (by decide +kernel)
    refine (hbr.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans (by simp [hlt6]), hi⟩)
      fun _ _ h => h).trans (coreObsIoExec_pointwise fun _ _ ⟨hc2, hi2⟩ => ?_)
    subst hc2; rw [hi2]
    have hptr := c3_htbl_ptr_calc (idx := 5 - step) (by omega)
    have hstkH := c3_stack_htbl (i := 5 - step) (by omega)
    have hht := c3_htbl_toNat (i := 5 - step) (by omega)
    have hZ : c3Z.toNat / 4 = 976 := by decide +kernel
    have hb2 := (coreObsIoExec_of_slBlock4S c3_st20_lo.2.2.2.2.2.2.2.2.2.2.1
      { r₀ with sp := c3Sp, a3 := BitVec.ofNat 32 (5 - step) } im₀ []
      (coreImemLoaded_of_imemMatchesImage 3 him)
      ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩).1
    dsimp only [evalSLBlock4S, c3B_0106, execMini4S, slBlockEndPc, evalImmOp4, evalBinOp4,
      SRegs.get, SRegs.set] at hb2
    rw [hptr,
      show c3Sp + BitVec.setWidth 32 (224 : Int64).toBitVec = c3Z by decide +kernel] at hb2
    have hcall2 : CoreObsIoExec 3
        ([(0x0106#32, none, .pure), (0x0108#32, none, .pure), (0x010a#32, none, .pure),
          (0x010e#32, none, .pure), (0x0110#32, none, .pure)] ++
         ((0x0112#32, none, .pure) ::
          c3Mul2Trace c3Z c3Z (c3Htbl (5 - step)) 0x0116#32 bs.invZIn h2v))
        (fun c im =>
          c = ({ r₀ with sp := c3Sp, a3 := BitVec.ofNat 32 (5 - step) }).toCore 0x0106#32 ∧
            im = im₀)
        (fun c' im' =>
          ImemMatchesImage im' (imgOfCore 3) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
          c'.pc = 0x0116#32 ∧ c'.regs.get .sp = c3Sp ∧
          (imemReadFe8 im' c3Z).val = ecdh4Mul bs.invZIn h2v ∧
          (∀ w : Nat, w < 1024 → (w < 900 ∨ 920 ≤ w) →
            (w < c3Z.toNat / 4 ∨ c3Z.toNat / 4 + 8 ≤ w) →
            im'.readWord (BitVec.ofNat 10 w) = im₀.readWord (BitVec.ofNat 10 w))) :=
      hb2.trans (coreObsIoExec_pointwise fun _ _ ⟨hc3, hi3⟩ => by
        subst hc3; rw [hi3]
        exact c3_call_feMul2 c3_st21_lo.2.2.2.2.2.2.2.2.2.1 (by decide +kernel) (by decide +kernel)
          (outPtr := c3Z) (aPtr := c3Z) (bPtr := c3Htbl (5 - step)) him rfl rfl rfl rfl rfl rfl rfl
          hz (hh2 hlt6) c3_stack_z (by decide +kernel)
            ⟨c3_local_of_stack c3_stack_z.1, c3_stack_z.2⟩
          ⟨c3_local_of_stack hstkH.1, hstkH.2⟩ (.inr (by decide +kernel)) (.inr (by omega)))
    refine hcall2.trans
      (coreObsIoExec_pointwise fun _ im₄ ⟨him4, hnt4, hnp4, hpc4, hsp4, hz4, hag4⟩ => ?_)
    rw [← hnextEq hlt6] at hz4
    have htail := c3_bwd_part2_tail_exec b step bs hstep him4 hnt4 hnp4 hpc4 hsp4
      ((hag4 920 (by decide +kernel) (.inr (by decide +kernel)) (.inl (by decide +kernel))).trans
        hsh)
      ((hag4 921 (by decide +kernel) (.inr (by decide +kernel)) (.inl (by decide +kernel))).trans
        hit)
      (fun _ => hz4) (fun w hw h => hag4 w hw (.inr (by omega)) (.inl (by omega)))
    simp only [hs6, ↓reduceIte] at htail
    exact htail

private noncomputable def c3BwdLoopTrace (fwd6 : Ecdh4FwdState) (invZ8 : Nat) :
    Nat → Fin 3 → List CoreStepSpec
  | 0, _ => []
  | rem + 1, b =>
    let step := 6 - rem
    c3BwdIterTrace b (if step < 6 then 5 - step else 0)
      (ecdh4BwdStepAt fwd6 invZ8 step) (if step < 6 then fwd6.h2s (5 - step) else 0)
      (decide (step = 6)) ++
    c3BwdLoopTrace fwd6 invZ8 rem (nextBank3 b)

private theorem c3_bwd_iter_trace_split (b : Fin 3) (step : Nat) (hstep : step < 7)
    (bs : Ecdh4BwdStep) (h2v : Nat) :
    c3BwdIterTrace b (if step < 6 then 5 - step else 0) bs h2v (decide (step = 6)) =
      (([(0x00d2#32, none, .pure), (0x00d4#32, none, .pure), (0x00d6#32, none, .pure)] ++
        feSqrCompactTrace 0x0910 0x06e0#32 0x044c#32 c3Sp c3Zsq c3Z 0x00da#32) ++
       (([(0x00da#32, none, .pure), (0x00dc#32, none, .pure)] ++
         push8Trace 0x0380 1 c3Zsq (w8OfNat bs.invZ2)) ++
        (([(0x00de#32, none, .pure), (0x00e0#32, none, .pure)] ++
          evSetTrace 0x03f0 c3ShAddr (4#24 <<< bankSh b)) ++
         (([(0x00e2#32, none, .pure), (0x00e4#32, none, .pure),
            (0x00e6#32, none, .pure), (0x00e8#32, none, .pure)] ++
           c3Mul2Trace c3Y4 c3Zsq c3Z 0x00ec#32 bs.invZ2 bs.invZIn) ++
          (([(0x00ec#32, none, .pure), (0x00ee#32, none, .pure)] ++
            evSetTrace 0x03f0 c3ShAddr (8#24 <<< bankSh b)) ++
           (([(0x00f0#32, none, .pure), (0x00f4#32, none, .pure)] ++
             evWaitTrace 0x03e4 c3ShAddr (32#32 <<< bankSh b)) ++
            (([(0x00f6#32, none, .pure), (0x00f8#32, none, .pure)] ++
              push8Trace 0x036c 0 c3Y4 (w8OfNat bs.invZ3)) ++
             ([(0x00fa#32, none, .pure), (0x00fe#32, none, .pure)] ++
              evSetTrace 0x03f0 c3ShAddr (64#24 <<< bankSh b))))))))) ++
      ([(0x0100#32, some (false, c3IterAddr, 4), .pure)] ++
       ([(0x0102#32, none, .pure)] ++
        ((if decide (step = 6) then []
          else [(0x0106#32, none, .pure), (0x0108#32, none, .pure), (0x010a#32, none, .pure),
                (0x010e#32, none, .pure), (0x0110#32, none, .pure)] ++
               ((0x0112#32, none, .pure) ::
                c3Mul2Trace c3Z c3Z (c3Htbl (5 - step)) 0x0116#32 bs.invZIn h2v)) ++
         (([(0x0116#32, none, .pure), (0x011a#32, none, .pure)] ++
           evWaitTrace 0x03e4 c3ShAddr (128#32 <<< bankSh b)) ++
          (([(0x011c#32, none, .pure)] ++ c3AdvSetATrace 0x03fc c3Sp (bankSh b)) ++
           [(0x011e#32, some (false, c3IterAddr, 4), .pure), (0x0120#32, none, .pure),
            (0x0122#32, some (true, c3IterAddr, 4), .pure), (0x0124#32, none, .pure),
            (0x0126#32, none, .pure)]))))) := by
  unfold c3BwdIterTrace
  by_cases hs6 : step = 6
  · simp [hs6]
  · have hlt6 : step < 6 := by omega
    simp [hs6, hlt6]

private theorem c3_bwd_loop_exec (fwd6 : Ecdh4FwdState) (invZ8 : Nat) :
    ∀ (rem : Nat) (b : Fin 3) {c₀ : BioCoreState} {im₀ : Imem},
      rem ≤ 7 →
      ImemMatchesImage im₀ (imgOfCore 3) → c₀.trapped = false → c₀.pendingWb = none →
      c₀.pc = (if rem = 0 then 0x012a#32 else 0x00d2#32) → c₀.regs.get .sp = c3Sp →
      im₀.readWord (BitVec.ofNat 10 920) = BitVec.ofNat 32 (bankSh b) →
      (rem > 0 →
        im₀.readWord (BitVec.ofNat 10 921) =
          (if 7 - rem < 6 then BitVec.ofNat 32 (5 - (7 - rem)) else 0xffffffff#32) ∧
        (imemReadFe8 im₀ c3Z).val = (ecdh4BwdRun fwd6 invZ8 (7 - rem)).invZ) →
      (∀ j < 6, (imemReadFe8 im₀ (c3Htbl j)).val = fwd6.h2s j) →
      CoreObsIoExec 3 (c3BwdLoopTrace fwd6 invZ8 rem b)
        (fun c im => c = c₀ ∧ im = im₀)
        (fun c' im' =>
          ImemMatchesImage im' (imgOfCore 3) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
          c'.pc = 0x012a#32 ∧ c'.regs.get .sp = c3Sp ∧
          im'.readWord (BitVec.ofNat 10 920) =
            BitVec.ofNat 32 (bankSh (Nat.iterate nextBank3 rem b)))
  | 0, _, _, _, _, him, hnt, hnp, hpc, hsp, hsh, _, _ =>
    .nil fun _ _ ⟨hc, hi⟩ => by subst hc hi; exact ⟨him, hnt, hnp, by simpa using hpc, hsp, hsh⟩
  | rem + 1, b, c₀, im₀, hle, him, hnt, hnp, hpc, hsp, hsh, hinv, htbl => by
    have hstep : 7 - (rem + 1) = 6 - rem := by omega
    have hpc' : c₀.pc = 0x00d2#32 := by simpa using hpc
    rcases hinv (by omega) with ⟨hit, hz⟩
    rw [hstep] at hit hz
    let step := 6 - rem
    let bs := ecdh4BwdStepAt fwd6 invZ8 step
    dsimp only [c3BwdLoopTrace]
    rw [c3_bwd_iter_trace_split b step (by omega), List.append_assoc]
    refine (c3_bwd_part1_exec b bs (ecdh4Sqr_lt _) (ecdh4Mul_lt _ _) rfl rfl
      him hnt hnp hpc' hsp hsh hz).trans
      (coreObsIoExec_pointwise fun _ im₁ ⟨him1, hnt1, hnp1, hpc1, hsp1, hsh1, hz1, hpr1⟩ => ?_)
    have hit1 := (hpr1 921 (by decide +kernel) (.inl rfl)).trans hit
    have hh2_1 : step < 6 → (imemReadFe8 im₁ (c3Htbl (5 - step))).val =
        (if step < 6 then fwd6.h2s (5 - step) else 0) := fun hlt6 => by
      simp only [hlt6, ↓reduceIte]
      have hhj := c3_htbl_toNat (i := 5 - step) (by omega)
      have hstkJ := c3_stack_htbl (i := 5 - step) (by omega)
      rw [c3_readFe8_of_range hstkJ.1.2.2 hstkJ.2
        (fun t ht => hpr1 ((c3Htbl (5 - step)).toNat / 4 + t) (by omega) (.inr (by omega))),
        htbl (5 - step) (by omega)]
    have hnxtEq : step < 6 → bs.invZNext =
        ecdh4Mul bs.invZIn (if step < 6 then fwd6.h2s (5 - step) else 0) := fun hlt6 => by
      simp only [hlt6, ↓reduceIte, bs, ecdh4BwdStepAt, show 7 - step ≥ 2 by omega, ↓reduceIte,
        show 7 - step - 2 = 5 - step by omega]
    refine (c3_bwd_part2_exec b step bs (if step < 6 then fwd6.h2s (5 - step) else 0) (by omega)
      hnxtEq him1 hnt1 hnp1 hpc1 hsp1 hsh1 hit1 hz1 hh2_1).trans
      (coreObsIoExec_pointwise fun c₂ im₂ ⟨him2, hnt2, hnp2, hpc2, hsp2, hsh2, hnxt2, hpr2⟩ => ?_)
    have hpc2' : c₂.pc = (if rem = 0 then 0x012a#32 else 0x00d2#32) := by
      by_cases hr0 : rem = 0
      · simp [hr0, step] at hpc2 ⊢; exact hpc2
      · simp [hr0, step, show 6 - rem ≠ 6 by omega] at hpc2 ⊢; exact hpc2
    have hinv2 : rem > 0 →
        im₂.readWord (BitVec.ofNat 10 921) =
          (if 7 - rem < 6 then BitVec.ofNat 32 (5 - (7 - rem)) else 0xffffffff#32) ∧
        (imemReadFe8 im₂ c3Z).val = (ecdh4BwdRun fwd6 invZ8 (7 - rem)).invZ := fun hpos => by
      rw [show 7 - rem = step + 1 by omega]; exact hnxt2 (by omega)
    have htbl2 : ∀ j < 6, (imemReadFe8 im₂ (c3Htbl j)).val = fwd6.h2s j := fun j hj => by
      have hhj := c3_htbl_toNat hj; have hstkJ := c3_stack_htbl hj
      rw [c3_readFe8_of_range hstkJ.1.2.2 hstkJ.2 (fun t ht =>
        (hpr2 ((c3Htbl j).toNat / 4 + t) (by omega) (by omega)).trans
          (hpr1 ((c3Htbl j).toNat / 4 + t) (by omega) (.inr (by omega)))), htbl j hj]
    exact (c3_bwd_loop_exec fwd6 invZ8 rem (nextBank3 b) (by omega)
      him2 hnt2 hnp2 hpc2' hsp2 hsh2 hinv2 htbl2).conseq (fun _ _ h => h)
      fun _ _ ⟨him', hnt', hnp', hpc', hsp', hsh'⟩ =>
        ⟨him', hnt', hnp', hpc', hsp', c3_nat_iterate_succ nextBank3 rem b ▸ hsh'⟩

private theorem c3_win64_word_addr (base : BitVec 32) (baseNat baseW j : Nat)
    (hb : base.toNat = baseNat) (hw : baseNat = 4 * baseW) (hj : j < 8)
    (hfit : baseNat + 32 ≤ 0x1000) :
    (base + BitVec.ofNat 32 (4 * j)).toNat = baseNat + 4 * j ∧
    BitVec.extractLsb' 2 10 (base + BitVec.ofNat 32 (4 * j)) = BitVec.ofNat 10 (baseW + j) ∧
    (base + BitVec.ofNat 32 (4 * j)) + 4#32 = base + BitVec.ofNat 32 (4 * (j + 1)) := by
  have h1 : (base + BitVec.ofNat 32 (4 * j)).toNat = baseNat + 4 * j := by
    rw [BitVec.toNat_add, hb, BitVec.toNat_ofNat]; omega
  refine ⟨h1, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, h1, Nat.shiftRight_eq_div_pow]; omega
  · rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

private theorem c3_win64_readFe8 (im : Imem) (mask dst : BitVec 32) (baseW : Nat)
    (hmask : mask = 0#32 ∨ mask = 0xffffffff#32)
    (him : ImemMatchesImage im (imgOfCore 3))
    (hw : ∀ t < 8, im.readWord (BitVec.ofNat 10 (baseW + t)) =
      im.readWord (BitVec.ofNat 10 (857 + t)) &&& mask)
    (hdst : ∀ t < 8, BitVec.ofNat 10 ((dst + BitVec.ofNat 32 (4 * t)).toNat / 4) =
      BitVec.ofNat 10 (baseW + t)) :
    (imemReadFe8 im dst).val = if mask = 0#32 then 0 else ecdh4R := by
  have hrod : ∀ t < 8, BitVec.ofNat 10 ((c3RodataR + BitVec.ofNat 32 (4 * t)).toNat / 4) =
      BitVec.ofNat 10 (857 + t) := fun t ht => by
    congr 1; unfold c3RodataR; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have h0 := hdst 0 (by decide +kernel); simp only [Nat.mul_zero, BitVec.add_zero] at h0
  rcases hmask with rfl | rfl
  · simp only [↓reduceIte]
    have hfe : imemReadFe8 im dst = ⟨0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32⟩ := by
      unfold imemReadFe8
      rw [h0, hdst 1 (by decide +kernel), hdst 2 (by decide +kernel), hdst 3 (by decide +kernel),
        hdst 4 (by decide +kernel), hdst 5 (by decide +kernel), hdst 6 (by decide +kernel),
        hdst 7 (by decide +kernel)]
      simp only [hw 0 (by decide +kernel), hw 1 (by decide +kernel), hw 2 (by decide +kernel),
        hw 3 (by decide +kernel), hw 4 (by decide +kernel), hw 5 (by decide +kernel),
        hw 6 (by decide +kernel), hw 7 (by decide +kernel), BitVec.and_zero]
    rw [hfe]; rfl
  · simp only [show (0xffffffff#32 : BitVec 32) ≠ 0#32 by decide +kernel, ↓reduceIte]
    have hfe : imemReadFe8 im dst = imemReadFe8 im c3RodataR := by
      unfold imemReadFe8
      have r0 := hrod 0 (by decide +kernel); simp only [Nat.mul_zero, BitVec.add_zero] at r0
      rw [h0, hdst 1 (by decide +kernel), hdst 2 (by decide +kernel), hdst 3 (by decide +kernel),
        hdst 4 (by decide +kernel), hdst 5 (by decide +kernel), hdst 6 (by decide +kernel),
        hdst 7 (by decide +kernel), r0, hrod 1 (by decide +kernel), hrod 2 (by decide +kernel),
        hrod 3 (by decide +kernel), hrod 4 (by decide +kernel), hrod 5 (by decide +kernel),
        hrod 6 (by decide +kernel), hrod 7 (by decide +kernel)]
      have hall : (0xffffffff#32 : BitVec 32) = BitVec.allOnes 32 := by decide +kernel
      simp only [hw 0 (by decide +kernel), hw 1 (by decide +kernel), hw 2 (by decide +kernel),
        hw 3 (by decide +kernel), hw 4 (by decide +kernel), hw 5 (by decide +kernel),
        hw 6 (by decide +kernel), hw 7 (by decide +kernel), hall, BitVec.and_allOnes]
    rw [hfe]; exact c3_rodata_r him

private theorem c3_win64_step_gen (imm1 : Int64)
    (hi1 : BitVec.setWidth 32 imm1.toBitVec = 0xffffffff#32)
    (hblk : decodeSLBlock4 3 0x013a 8 = some
      [(0x013a, .lw .a4 .a0 0, 2), (0x013c, .bin .and .a4 .a4 .a3, 2),
       (0x013e, .sw .a4 .a1 0, 2), (0x0140, .sw .a4 .a2 0, 2),
       (0x0142, .imm .addi .a0 .a0 4, 2), (0x0144, .imm .addi .a1 .a1 4, 2),
       (0x0146, .imm .addi .a2 .a2 4, 2), (0x0148, .imm .addi .t0 .t0 imm1, 2)])
    (mask : BitVec 32) (rem j : Nat)
    (hsum : j + (rem + 1) = 8) {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 3)) (hnt : c₀.trapped = false)
    (hnp : c₀.pendingWb = none)
    (hpc : c₀.pc = 0x013a#32) (hsp : c₀.regs.get .sp = c3Sp)
    (ha0 : c₀.regs.get .a0 = c3RodataR + BitVec.ofNat 32 (4 * j))
    (ha1 : c₀.regs.get .a1 = c3Z + BitVec.ofNat 32 (4 * j))
    (ha2 : c₀.regs.get .a2 = c3Zsq + BitVec.ofNat 32 (4 * j))
    (ht0 : c₀.regs.get .t0 = BitVec.ofNat 32 (rem + 1)) (ha3 : c₀.regs.get .a3 = mask)
    (hprev : ∀ t < j,
      im₀.readWord (BitVec.ofNat 10 (976 + t)) =
        im₀.readWord (BitVec.ofNat 10 (857 + t)) &&& mask ∧
      im₀.readWord (BitVec.ofNat 10 (984 + t)) =
        im₀.readWord (BitVec.ofNat 10 (857 + t)) &&& mask) :
    CoreObsIoExec 3
      [(0x013a#32, some (false, c3RodataR + BitVec.ofNat 32 (4 * j), 4), .pure),
       (0x013c#32, none, .pure),
       (0x013e#32, some (true, c3Z + BitVec.ofNat 32 (4 * j), 4), .pure),
       (0x0140#32, some (true, c3Zsq + BitVec.ofNat 32 (4 * j), 4), .pure),
       (0x0142#32, none, .pure), (0x0144#32, none, .pure),
       (0x0146#32, none, .pure), (0x0148#32, none, .pure),
       (0x014a#32, none, .pure)]
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 3) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = (if rem = 0 then 0x014e#32 else 0x013a#32) ∧ c'.regs.get .sp = c3Sp ∧
        c'.regs.get .a0 = c3RodataR + BitVec.ofNat 32 (4 * (j + 1)) ∧
        c'.regs.get .a1 = c3Z + BitVec.ofNat 32 (4 * (j + 1)) ∧
        c'.regs.get .a2 = c3Zsq + BitVec.ofNat 32 (4 * (j + 1)) ∧
        c'.regs.get .t0 = BitVec.ofNat 32 rem ∧ c'.regs.get .a3 = mask ∧
        imemAgreeOutside im₀ im' 976 992 ∧
        (∀ t < j + 1,
          im'.readWord (BitVec.ofNat 10 (976 + t)) =
            im'.readWord (BitVec.ofNat 10 (857 + t)) &&& mask ∧
          im'.readWord (BitVec.ofNat 10 (984 + t)) =
            im'.readWord (BitVec.ofNat 10 (857 + t)) &&& mask)) := by
  obtain ⟨r₀, hr₀⟩ : ∃ r, r = SRegs.ofCore c₀ := ⟨_, rfl⟩
  have hc0 : r₀.toCore 0x013a#32 = c₀ := by rw [hr₀, ← hpc]; exact SRegs.toCore_ofCore hnt hnp
  have hsp0 : r₀.sp = c3Sp := hr₀ ▸ hsp
  have ha00 : r₀.a0 = c3RodataR + BitVec.ofNat 32 (4 * j) := hr₀ ▸ ha0
  have ha10 : r₀.a1 = c3Z + BitVec.ofNat 32 (4 * j) := hr₀ ▸ ha1
  have ha20 : r₀.a2 = c3Zsq + BitVec.ofNat 32 (4 * j) := hr₀ ▸ ha2
  have ht00 : r₀.t0 = BitVec.ofNat 32 (rem + 1) := hr₀ ▸ ht0
  have ha30 : r₀.a3 = mask := hr₀ ▸ ha3
  have h0i : BitVec.setWidth 32 (0 : Int64).toBitVec = 0#32 := by decide +kernel
  have h4i : BitVec.setWidth 32 (4 : Int64).toBitVec = 4#32 := by decide +kernel
  obtain ⟨hsrcNat, hsrcEx, hsrcAdd⟩ :=
    c3_win64_word_addr c3RodataR 0x0d64 857 j (by decide +kernel) (by decide +kernel)
      (by omega) (by decide +kernel)
  obtain ⟨hzNat, hzEx, hzAdd⟩ :=
    c3_win64_word_addr c3Z 0x0f40 976 j (by decide +kernel) (by decide +kernel)
      (by omega) (by decide +kernel)
  obtain ⟨hzsqNat, hzsqEx, hzsqAdd⟩ :=
    c3_win64_word_addr c3Zsq 0x0f60 984 j (by decide +kernel) (by decide +kernel)
      (by omega) (by decide +kernel)
  have ht0Next : BitVec.ofNat 32 (rem + 1) + 0xffffffff#32 = BitVec.ofNat 32 rem := by
    have hr : rem = 0 ∨ rem = 1 ∨ rem = 2 ∨ rem = 3 ∨ rem = 4 ∨ rem = 5 ∨ rem = 6 ∨ rem = 7 := by
      omega
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have hpre : SLBlock4PreS 3
      [(0x013a, .lw .a4 .a0 0, 2), (0x013c, .bin .and .a4 .a4 .a3, 2),
       (0x013e, .sw .a4 .a1 0, 2), (0x0140, .sw .a4 .a2 0, 2),
       (0x0142, .imm .addi .a0 .a0 4, 2), (0x0144, .imm .addi .a1 .a1 4, 2),
       (0x0146, .imm .addi .a2 .a2 4, 2), (0x0148, .imm .addi .t0 .t0 imm1, 2)] r₀ im₀ [] := by
    dsimp only [SLBlock4PreS, Mini4PreS, execMini4S, SRegs.get, SRegs.set]
    rw [ha00, ha10, ha20, h0i, BitVec.add_zero, BitVec.add_zero, BitVec.add_zero]
    refine ⟨⟨?_, ?_⟩, trivial, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩,
      trivial, trivial, trivial, trivial, trivial⟩
    · rw [hsrcNat]; omega
    · rw [hsrcNat]; omega
    · have : coreStackBase 3 ≤ 0x0f40 := by decide +kernel
      rw [hzNat]; omega
    · rw [hzNat]; omega
    · rw [hzNat]; omega
    · have : coreStackBase 3 ≤ 0x0f60 := by decide +kernel
      rw [hzsqNat]; omega
    · rw [hzsqNat]; omega
    · rw [hzsqNat]; omega
  have hb0 := (coreObsIoExec_of_slBlock4S hblk r₀ im₀ []
    (coreImemLoaded_of_imemMatchesImage 3 him) hpre).1
  dsimp only [evalSLBlock4S, execMini4S, slBlockEndPc, evalImmOp4, evalBinOp4,
    SRegs.get, SRegs.set] at hb0
  rw [ha00, ha10, ha20, ht00, ha30, h0i, h4i, hi1, BitVec.add_zero, BitVec.add_zero,
    BitVec.add_zero, hsrcEx, hzEx, hzsqEx, hsrcAdd, hzAdd, hzsqAdd, ht0Next] at hb0
  obtain ⟨wv, hwv⟩ : ∃ w, w = im₀.readWord (BitVec.ofNat 10 (857 + j)) &&& mask := ⟨_, rfl⟩
  rw [← hwv] at hb0
  let im1 := (im₀.writeWord (BitVec.ofNat 10 (976 + j)) wv).writeWord
    (BitVec.ofNat 10 (984 + j)) wv
  have hag1 : imemAgreeOutside im₀ im1 976 992 := fun w hw hout =>
    ((c3_writeWord_agree _ (984 + j) wv (by omega)) w hw (by omega)).trans
      ((c3_writeWord_agree im₀ (976 + j) wv (by omega)) w hw (by omega))
  have him1 : ImemMatchesImage im1 (imgOfCore 3) := c3_imem_preserve him hag1 (by decide +kernel)
  have hprev1 : ∀ t < j + 1,
      im1.readWord (BitVec.ofNat 10 (976 + t)) =
        im1.readWord (BitVec.ofNat 10 (857 + t)) &&& mask ∧
      im1.readWord (BitVec.ofNat 10 (984 + t)) =
        im1.readWord (BitVec.ofNat 10 (857 + t)) &&& mask := fun t ht => by
    rw [hag1 (857 + t) (by omega) (.inl (by omega))]
    by_cases heq : t = j
    · subst heq
      refine ⟨?_, by rw [← hwv]; exact WordMem.readWord_writeWord_same ..⟩
      rw [(c3_writeWord_agree _ (984 + t) wv (by omega)) (976 + t) (by omega) (.inl (by omega)),
        ← hwv]
      exact WordMem.readWord_writeWord_same ..
    · refine ⟨?_, ?_⟩
      · rw [((c3_writeWord_agree _ (984 + j) wv (by omega)) (976 + t) (by omega)
          (.inl (by omega))).trans
          ((c3_writeWord_agree im₀ (976 + j) wv (by omega)) (976 + t) (by omega) (by omega))]
        exact (hprev t (by omega)).1
      · rw [((c3_writeWord_agree _ (984 + j) wv (by omega)) (984 + t) (by omega)
          (by omega)).trans
          ((c3_writeWord_agree im₀ (976 + j) wv (by omega)) (984 + t) (by omega)
            (.inr (by omega)))]
        exact (hprev t (by omega)).2
  obtain ⟨r1, hr1⟩ : ∃ r : SRegs, r =
      { r₀ with
        a0 := c3RodataR + BitVec.ofNat 32 (4 * (j + 1)),
        a1 := c3Z + BitVec.ofNat 32 (4 * (j + 1)),
        a2 := c3Zsq + BitVec.ofNat 32 (4 * (j + 1)),
        a3 := mask, t0 := BitVec.ofNat 32 rem, a4 := wv } := ⟨_, rfl⟩
  rw [← hr1] at hb0
  have hr1Sp : r1.sp = c3Sp := by rw [hr1]; exact hsp0
  have hr1A0 : r1.a0 = c3RodataR + BitVec.ofNat 32 (4 * (j + 1)) := by rw [hr1]
  have hr1A1 : r1.a1 = c3Z + BitVec.ofNat 32 (4 * (j + 1)) := by rw [hr1]
  have hr1A2 : r1.a2 = c3Zsq + BitVec.ofNat 32 (4 * (j + 1)) := by rw [hr1]
  have hr1A3 : r1.a3 = mask := by rw [hr1]
  have hr1T0 : r1.t0 = BitVec.ofNat 32 rem := by rw [hr1]
  refine (hb0.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc0.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun _ _ ⟨hc1, him1Eq⟩ => ?_)
  subst hc1; rw [him1Eq]
  cases rem with
  | zero =>
    refine (branchS_exec c3_st21_lo.2.2.2.2.2.2.2.2.2.2.2.2.2.1 r1 im1
      (coreImemLoaded_of_imemMatchesImage 3 him1) (taken := false) (nextPc := 0x014e)
      (by dsimp only [SRegs.get]; rw [hr1T0]; decide +kernel) (by decide +kernel)).conseq
      (fun _ _ h => h) fun _ _ ⟨hc', hi'⟩ => ?_
    subst hc' hi'
    exact ⟨him1, rfl, rfl, rfl, hr1Sp, hr1A0, hr1A1, hr1A2, hr1T0, hr1A3, hag1, hprev1⟩
  | succ rem' =>
    have htk : evalBrCond 1 (BitVec.ofNat 32 (rem' + 1)) 0#32 = true := by
      simp only [evalBrCond, bne_iff_ne]
      intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
    refine (branchS_exec c3_st21_lo.2.2.2.2.2.2.2.2.2.2.2.2.2.1 r1 im1
      (coreImemLoaded_of_imemMatchesImage 3 him1) (taken := true) (nextPc := 0x013a)
      (by dsimp only [SRegs.get]; rw [hr1T0]; exact htk) bv32_c3_neg16).conseq
      (fun _ _ h => h) fun _ _ ⟨hc', hi'⟩ => ?_
    subst hc' hi'
    exact ⟨him1, rfl, rfl, rfl, hr1Sp, hr1A0, hr1A1, hr1A2, hr1T0, hr1A3, hag1, hprev1⟩

private theorem c3_win64_loop_exec (mask : BitVec 32)
    (hmask : mask = 0#32 ∨ mask = 0xffffffff#32) :
    ∀ (rem j : Nat) {c₀ : BioCoreState} {im₀ : Imem},
      j + (rem + 1) = 8 →
      ImemMatchesImage im₀ (imgOfCore 3) → c₀.trapped = false → c₀.pendingWb = none →
      c₀.pc = 0x013a#32 → c₀.regs.get .sp = c3Sp →
      c₀.regs.get .a0 = c3RodataR + BitVec.ofNat 32 (4 * j) →
      c₀.regs.get .a1 = c3Z + BitVec.ofNat 32 (4 * j) →
      c₀.regs.get .a2 = c3Zsq + BitVec.ofNat 32 (4 * j) →
      c₀.regs.get .t0 = BitVec.ofNat 32 (rem + 1) →
      c₀.regs.get .a3 = mask →
      (∀ t < j,
        im₀.readWord (BitVec.ofNat 10 (976 + t)) =
          im₀.readWord (BitVec.ofNat 10 (857 + t)) &&& mask ∧
        im₀.readWord (BitVec.ofNat 10 (984 + t)) =
          im₀.readWord (BitVec.ofNat 10 (857 + t)) &&& mask) →
      CoreObsIoExec 3 (c3Win64LoopTrace (rem + 1))
        (fun c im => c = c₀ ∧ im = im₀)
        (fun c' im' =>
          ImemMatchesImage im' (imgOfCore 3) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
          c'.pc = 0x014e#32 ∧ c'.regs.get .sp = c3Sp ∧
          (imemReadFe8 im' c3Z).val = (if mask = 0#32 then 0 else ecdh4R) ∧
          (imemReadFe8 im' c3Zsq).val = (if mask = 0#32 then 0 else ecdh4R) ∧
          imemAgreeOutside im₀ im' 976 992)
  | 0, j, c₀, im₀, hsum, him, hnt, hnp, hpc, hsp, ha0, ha1, ha2, ht0, ha3, hprev => by
    have hj7 : j = 7 := by omega
    subst hj7
    dsimp only [c3Win64LoopTrace]
    rw [List.append_nil]
    refine (c3_win64_step_gen (-1) bv32_c3_neg1 c3_st20_lo.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      mask 0 7 rfl him hnt hnp hpc hsp ha0 ha1 ha2 ht0 ha3 hprev).conseq
      (fun _ _ h => h) fun _ im' ⟨him', hnt', hnp', hpc', hsp', _, _, _, _, _, hag', hprev'⟩ =>
      ⟨him', hnt', hnp', hpc', hsp',
       c3_win64_readFe8 im' mask c3Z 976 hmask him' (fun t ht => (hprev' t ht).1) (fun t ht => by
         congr 1; unfold c3Z; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega),
       c3_win64_readFe8 im' mask c3Zsq 984 hmask him' (fun t ht => (hprev' t ht).2) (fun t ht => by
         congr 1; unfold c3Zsq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega),
       hag'⟩
  | rem + 1, j, c₀, im₀, hsum, him, hnt, hnp, hpc, hsp, ha0, ha1, ha2, ht0, ha3, hprev => by
    have hjEq : 7 - (rem + 1) = j := by omega
    conv => arg 2; unfold c3Win64LoopTrace; rw [hjEq]
    refine (c3_win64_step_gen (-1) bv32_c3_neg1 c3_st20_lo.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      mask (rem + 1) j hsum him hnt hnp hpc hsp ha0 ha1 ha2 ht0 ha3
      hprev).trans (coreObsIoExec_pointwise fun _ _
        ⟨him1, hnt1, hnp1, hpc1, hsp1, ha01, ha11, ha21, ht01, ha31, hag1, hprev1⟩ =>
      (c3_win64_loop_exec mask hmask rem (j + 1) (by omega) him1 hnt1 hnp1 hpc1 hsp1
        ha01 ha11 ha21 ht01 ha31 hprev1).conseq (fun _ _ h => h)
        fun _ _ ⟨him', hnt', hnp', hpc', hsp', hz', hzsq', hag'⟩ =>
          ⟨him', hnt', hnp', hpc', hsp', hz', hzsq',
            fun w hw hout => (hag' w hw hout).trans (hag1 w hw hout)⟩)

private theorem c3_bwd_loop_7_eq (fwd6 : Ecdh4FwdState) (invZ8 : Nat) :
    c3BwdLoopTrace fwd6 invZ8 7 0 =
      c3BwdIterTrace 0 5 (ecdh4BwdStepAt fwd6 invZ8 0) (fwd6.h2s 5) false ++
      (c3BwdIterTrace 1 4 (ecdh4BwdStepAt fwd6 invZ8 1) (fwd6.h2s 4) false ++
      (c3BwdIterTrace 2 3 (ecdh4BwdStepAt fwd6 invZ8 2) (fwd6.h2s 3) false ++
      (c3BwdIterTrace 0 2 (ecdh4BwdStepAt fwd6 invZ8 3) (fwd6.h2s 2) false ++
      (c3BwdIterTrace 1 1 (ecdh4BwdStepAt fwd6 invZ8 4) (fwd6.h2s 1) false ++
      (c3BwdIterTrace 2 0 (ecdh4BwdStepAt fwd6 invZ8 5) (fwd6.h2s 0) false ++
      c3BwdIterTrace 0 0 (ecdh4BwdStepAt fwd6 invZ8 6) 0 true))))) := by
  dsimp only [c3BwdLoopTrace, nextBank3]
  simp only [List.append_nil]
  rfl

private theorem c3_stage6_setup_gen (imm968 : Int64)
    (hi968 : 0x012c#32 + 0x1000#32 + BitVec.setWidth 32 imm968.toBitVec = c3RodataR)
    (hblk : decodeSLBlock4 3 0x012a 6 = some
      [(0x012a, .fifoPop .a3 2, 2), (0x012c, .imm .auipc .a0 .x0 1, 4),
       (0x0130, .imm .addi .a0 .a0 imm968, 4), (0x0134, .imm .addi .a1 .sp 224, 2),
       (0x0136, .imm .addi .a2 .sp 256, 2), (0x0138, .imm .addi .t0 .x0 8, 2)])
    (topM : BitVec 32) {c₁ : BioCoreState} {im₁ : Imem}
    (him1 : ImemMatchesImage im₁ (imgOfCore 3)) (hnt1 : c₁.trapped = false)
    (hnp1 : c₁.pendingWb = none) (hpc1 : c₁.pc = 0x012a#32) (hsp1 : c₁.regs.get .sp = c3Sp) :
    CoreObsIoExec 3
      [(0x012a#32, none, .fifoPop 2 topM),
       (0x012c#32, none, .pure), (0x0130#32, none, .pure),
       (0x0134#32, none, .pure), (0x0136#32, none, .pure), (0x0138#32, none, .pure)]
      (fun c im => c = c₁ ∧ im = im₁)
      (fun c₂ im₂ =>
        im₂ = im₁ ∧ c₂.trapped = false ∧ c₂.pendingWb = none ∧ c₂.pc = 0x013a#32 ∧
        c₂.regs.get .sp = c3Sp ∧ c₂.regs.get .a0 = c3RodataR ∧ c₂.regs.get .a1 = c3Z ∧
        c₂.regs.get .a2 = c3Zsq ∧ c₂.regs.get .t0 = 8#32 ∧ c₂.regs.get .a3 = topM) := by
  obtain ⟨r₁, hr₁⟩ : ∃ r, r = SRegs.ofCore c₁ := ⟨_, rfl⟩
  have hc1 : r₁.toCore 0x012a#32 = c₁ := by
    rw [hr₁, ← hpc1]; exact SRegs.toCore_ofCore hnt1 hnp1
  have hb1 := (coreObsIoExec_of_slBlock4S hblk r₁ im₁ [topM]
    (coreImemLoaded_of_imemMatchesImage 3 him1)
    ⟨List.cons_ne_nil _ _, trivial, trivial, trivial, trivial, trivial, trivial⟩).1
  dsimp only [evalSLBlock4S, execMini4S, slBlockEndPc, evalImmOp4, SRegs.get, SRegs.set] at hb1
  rw [show r₁.sp = c3Sp from hr₁ ▸ hsp1,
    show (1 : Int64).toBitVec.setWidth 32 <<< 12 = 0x1000#32 by decide +kernel, hi968,
    show c3Sp + BitVec.setWidth 32 (224 : Int64).toBitVec = c3Z by decide +kernel,
    show c3Sp + BitVec.setWidth 32 (256 : Int64).toBitVec = c3Zsq by decide +kernel,
    show 0#32 + BitVec.setWidth 32 (8 : Int64).toBitVec = 8#32 by decide +kernel] at hb1
  exact hb1.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc1.symm, hi⟩) fun _ _ ⟨hc2, hi2⟩ => by
    subst hc2 hi2; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem c3_stage6_fin_exec (vZ vZsq : Nat) {c₃ : BioCoreState} {im₃ : Imem}
    (him3 : ImemMatchesImage im₃ (imgOfCore 3)) (hnt3 : c₃.trapped = false)
    (hnp3 : c₃.pendingWb = none) (hpc3 : c₃.pc = 0x014e#32) (hsp3 : c₃.regs.get .sp = c3Sp)
    (hsh3 : im₃.readWord (BitVec.ofNat 10 920) = BitVec.ofNat 32 (bankSh 1))
    (hz3 : (imemReadFe8 im₃ c3Z).val = vZ) (hzsq3 : (imemReadFe8 im₃ c3Zsq).val = vZsq) :
    CoreObsIoExec 3
      ((0x014e#32, none, .pure) ::
       (syncAllC3Trace c3Sp 7 ++
        [(0x0150#32, none, .pure), (0x0154#32, some (true, c3IterAddr, 4), .pure)]))
      (fun c im => c = c₃ ∧ im = im₃)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 3) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = 0x0156#32 ∧ c'.regs.get .sp = c3Sp ∧
        im'.readWord (BitVec.ofNat 10 920) = BitVec.ofNat 32 (bankSh 2) ∧
        im'.readWord (BitVec.ofNat 10 921) = 63#32 ∧
        (imemReadFe8 im' c3Z).val = vZ ∧ (imemReadFe8 im' c3Zsq).val = vZsq) := by
  refine (c3_call_syncAll c3_st21_lo.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (by decide +kernel)
    (by decide +kernel) 1 him3 hnt3 hnp3 hpc3 hsp3 hsh3).trans
    (coreObsIoExec_pointwise fun c₄ im₄ ⟨him4, hnt4, hnp4, hpc4, hsp4, hsh4, hag4⟩ => ?_)
  obtain ⟨r₄, hr₄⟩ : ∃ r, r = SRegs.ofCore c₄ := ⟨_, rfl⟩
  have hc4 : r₄.toCore 0x0150#32 = c₄ := by rw [hr₄, ← hpc4]; exact SRegs.toCore_ofCore hnt4 hnp4
  have hsp4' : r₄.sp = c3Sp := hr₄ ▸ hsp4
  have hstk4 : isCoreStackAddr 3 (c3Sp + BitVec.setWidth 32 (4 : Int64).toBitVec) := by
    unfold isCoreStackAddr coreStackBase c3Sp; decide +kernel
  have hpre4 : SLBlock4PreS 3 c3B_0150 r₄ im₄ [] := by
    dsimp only [SLBlock4PreS, c3B_0150, Mini4PreS, execMini4S, SRegs.get, SRegs.set]
    rw [hsp4']; exact ⟨trivial, hstk4, trivial⟩
  have hb4 := (coreObsIoExec_of_slBlock4S c3_st20_lo.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 r₄ im₄ []
    (coreImemLoaded_of_imemMatchesImage 3 him4) hpre4).1
  dsimp only [evalSLBlock4S, c3B_0150, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb4
  rw [hsp4', show 0#32 + BitVec.setWidth 32 (63 : Int64).toBitVec = 63#32 by decide +kernel,
    show c3Sp + BitVec.setWidth 32 (4 : Int64).toBitVec = c3IterAddr by decide +kernel,
    show BitVec.extractLsb' 2 10 c3IterAddr = BitVec.ofNat 10 921 by decide +kernel] at hb4
  have hag5 := c3_writeWord_agree im₄ 921 63#32 (by decide +kernel)
  have him5 := c3_imem_preserve him4 hag5 (by decide +kernel)
  refine hb4.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc4.symm, hi⟩) fun _ _ ⟨hc', hi'⟩ => ?_
  subst hc' hi'
  exact ⟨him5, rfl, rfl, rfl, rfl,
    (hag5 920 (by decide +kernel) (.inl (by decide +kernel))).trans hsh4,
    WordMem.readWord_writeWord_same ..,
    by rw [c3_readFe8_of_agree hag5 (by decide +kernel) (by decide +kernel)
      (.inr (by decide +kernel)),
      c3_readFe8_of_range (p := c3Z) (by decide +kernel) (by decide +kernel)
        (fun t ht => hag4 (976 + t) (by omega) (by omega) (by omega)), hz3],
    by rw [c3_readFe8_of_agree hag5 (by decide +kernel) (by decide +kernel)
      (.inr (by decide +kernel)),
      c3_readFe8_of_range (p := c3Zsq) (by decide +kernel) (by decide +kernel)
        (fun t ht => hag4 (984 + t) (by omega) (by omega) (by omega)), hzsq3]⟩

theorem c3_stages5to6_exec (k : Nat) (M : Ecdh4Model)
    (hw64 : M.win64 = mkWin64Acc k M.bwd7.tblX M.bwd7.tblY)
    {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 3)) (hnt : c₀.trapped = false)
    (hnp : c₀.pendingWb = none)
    (hpc : c₀.pc = 0x00d2#32) (hsp : c₀.regs.get .sp = c3Sp)
    (hsh : im₀.readWord (BitVec.ofNat 10 920) = BitVec.ofNat 32 (bankSh 0))
    (hit : im₀.readWord (BitVec.ofNat 10 921) = 5#32)
    (hz : (imemReadFe8 im₀ c3Z).val = M.sg1.dOut)
    (htbl : ∀ j < 6, (imemReadFe8 im₀ (c3Htbl j)).val = M.fwd6.h2s j) :
    CoreObsIoExec 3 (c3Stages5to6Trace k M)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 3) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = 0x0156#32 ∧ c'.regs.get .sp = c3Sp ∧
        im'.readWord (BitVec.ofNat 10 920) = BitVec.ofNat 32 (bankSh 2) ∧
        im'.readWord (BitVec.ofNat 10 921) = 63#32 ∧
        (imemReadFe8 im' c3Z).val = M.win64.z ∧ (imemReadFe8 im' c3Zsq).val = M.win64.zsq) := by
  let topM : BitVec 32 := if (k / 2 ^ 255) % 2 = 1 then 0xffffffff#32 else 0#32
  have htr : c3Stages5to6Trace k M =
      c3BwdLoopTrace M.fwd6 M.sg1.dOut 7 0 ++
      ([(0x012a#32, none, .fifoPop 2 topM),
        (0x012c#32, none, .pure), (0x0130#32, none, .pure),
        (0x0134#32, none, .pure), (0x0136#32, none, .pure), (0x0138#32, none, .pure)] ++
       (c3Win64LoopTrace 8 ++
        ((0x014e#32, none, .pure) ::
         (syncAllC3Trace c3Sp 7 ++
          [(0x0150#32, none, .pure), (0x0154#32, some (true, c3IterAddr, 4), .pure)])))) := by
    rw [c3_bwd_loop_7_eq]
    unfold c3Stages5to6Trace
    dsimp only [topM]
    simp only [List.flatten_cons, List.flatten_nil, List.cons_append, List.nil_append,
      List.append_nil, List.append_assoc]
  have hmask : topM = 0#32 ∨ topM = 0xffffffff#32 := by
    dsimp only [topM]; split
    · exact .inr rfl
    · exact .inl rfl
  have hw64Eq : (if topM = 0#32 then 0 else ecdh4R) = M.win64.z ∧
      (if topM = 0#32 then 0 else ecdh4R) = M.win64.zsq := by
    rw [hw64]; unfold mkWin64Acc; dsimp only [topM]
    split
    · simp [show (0xffffffff#32 : BitVec 32) ≠ 0#32 by decide +kernel]
    · simp
  rw [htr]
  refine (c3_bwd_loop_exec M.fwd6 M.sg1.dOut 7 0 (Nat.le_refl 7) him hnt hnp
    (by simpa using hpc) hsp hsh (fun _ => ⟨hit, hz⟩) htbl).trans
    (coreObsIoExec_pointwise fun _ _ ⟨him1, hnt1, hnp1, hpc1, hsp1, hsh1⟩ => ?_)
  have hb7 : Nat.iterate nextBank3 7 0 = 1 := rfl
  rw [hb7] at hsh1
  refine (c3_stage6_setup_gen (-968) bv32_c3_neg968 c3_st20_lo.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    topM him1 hnt1 hnp1 hpc1 hsp1).trans
    (coreObsIoExec_pointwise
      fun _ _ ⟨hi2, hnt2, hnp2, hpc2, hsp2, ha02, ha12, ha22, ht02, ha32⟩ => ?_)
  subst hi2
  refine (c3_win64_loop_exec topM hmask 7 0 rfl him1 hnt2 hnp2 hpc2 hsp2
    (by rw [ha02]; simp) (by rw [ha12]; simp) (by rw [ha22]; simp) ht02 ha32
    (fun _ ht => by omega)).trans
    (coreObsIoExec_pointwise fun _ _ ⟨him3, hnt3, hnp3, hpc3, hsp3, hz3, hzsq3, hag3⟩ =>
      (c3_stage6_fin_exec _ _ him3 hnt3 hnp3 hpc3 hsp3
        ((hag3 920 (by decide +kernel) (.inl (by decide +kernel))).trans hsh1)
        hz3 hzsq3).conseq (fun _ _ h => h)
        fun _ _ ⟨him', hnt', hnp', hpc', hsp', hsh', hit', hz', hzsq'⟩ =>
          ⟨him', hnt', hnp', hpc', hsp', hsh', hit', hz'.trans hw64Eq.1, hzsq'.trans hw64Eq.2⟩)

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio
