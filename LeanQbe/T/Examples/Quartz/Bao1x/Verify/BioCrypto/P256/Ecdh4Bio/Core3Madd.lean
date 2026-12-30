/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.Core3CallKit

/-!
# Core 3 `do_madd_2y_c3` (`Ecdh4Bio.Core3Madd`)

Proves `c3_do_madd_exec` (`0x0294..0x036a`).
-/

set_option autoImplicit false
set_option maxRecDepth 4096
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

/-! ## 1. Decode Cert Extractors & Closed `Int64` Helpers -/

private theorem c3_madd0_parts :
    decodeSLBlock4 3 0x0294 3 = some c3B_0294 ∧
    decodeSLBlock4 3 0x029c 2 = some c3B_029c ∧
    decodeSLBlock4 3 0x02a2 2 = some c3B_02a2 ∧
    decodeSLBlock4 3 0x02a8 1 = some c3B_02a8 ∧
    decodeSLBlock4 3 0x02ae 5 = some c3B_02ae ∧
    decodeSLBlock4 3 0x02ba 3 = some c3B_02ba ∧
    decodeSLBlock4 3 0x02c4 1 = some c3B_02c4 ∧
    decodeSLBlock4 3 0x02c8 1 = some c3B_02c8 ∧
    decodeSLBlock4 3 0x02cc 1 = some c3B_02cc ∧
    decodeSLBlock4 3 0x02d0 1 = some c3B_02d0 ∧
    decodeSLBlock4 3 0x02d4 3 = some c3B_02d4 ∧
    decodeSLBlock4 3 0x02de 1 = some c3B_02de ∧
    decodeSLBlock4 3 0x02e2 1 = some c3B_02e2 ∧
    decodeSLBlock4 3 0x02e8 1 = some c3B_02e8 ∧
    decodeSLBlock4 3 0x02ec 1 = some c3B_02ec ∧
    decodeSLBlock4 3 0x02f0 3 = some c3B_02f0 ∧
    decodeSLBlock4 3 0x02fa 1 = some c3B_02fa ∧
    decodeSLBlock4 3 0x02fe 1 = some c3B_02fe ∧
    decodeSLBlock4 3 0x0302 1 = some c3B_0302 ∧
    decodeSLBlock4 3 0x0306 1 = some c3B_0306 ∧
    decodeSLBlock4 3 0x030a 1 = some c3B_030a ∧
    decodeSLBlock4 3 0x030e 3 = some c3B_030e ∧
    decodeSLBlock4 3 0x0318 1 = some c3B_0318 ∧
    decodeSLBlock4 3 0x031c 1 = some c3B_031c ∧
    decodeSLBlock4 3 0x0322 1 = some c3B_0322 := by
  have h := c3_cert_madd0
  simp only [c3Chk_madd0, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩,
    h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩, h21⟩, h22⟩, h23⟩, h24⟩, h25⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    h20, h21, h22, h23, h24, h25⟩

private theorem c3_madd1_parts :
    decodeSLBlock4 3 0x032a 2 = some c3B_032a ∧
    decodeSLBlock4 3 0x0330 8 = some c3B_0330 ∧
    decodeSLBlock4 3 0x034a 4 = some c3B_034a ∧
    decodeSLBlock4 3 0x0358 3 = some c3B_0358 ∧
    decodeSLBlock4 3 0x0360 3 = some c3B_0360 ∧
    decodeSLBlock4 3 0x0368 1 = some c3B_0368 ∧
    checkJalAt 3 0x029a .ra 422 2 = true ∧
    checkJalAt 3 0x02a0 .ra 416 2 = true ∧
    checkJalAt 3 0x02a6 .ra 994 2 = true ∧
    checkJalAt 3 0x02aa .ra 2722 4 = true ∧
    checkJalAt 3 0x02b8 .ra 200 2 = true ∧
    checkJalAt 3 0x02c0 .ra 2240 4 = true ∧
    checkJalAt 3 0x02c6 .ra 226 2 = true ∧
    checkJalAt 3 0x02ca .ra 294 2 = true ∧
    checkJalAt 3 0x02ce .ra 258 2 = true ∧
    checkJalAt 3 0x02d2 .ra 286 2 = true ∧
    checkJalAt 3 0x02da .ra 2214 4 = true ∧
    checkJalAt 3 0x02e0 .ra 200 2 = true ∧
    checkJalAt 3 0x02e4 .ra 236 2 = true ∧
    checkJalAt 3 0x02e6 .ra 278 2 = true ∧
    checkJalAt 3 0x02ea .ra 230 2 = true ∧
    checkJalAt 3 0x02ee .ra 226 2 = true ∧
    checkJalAt 3 0x02f6 .ra 2186 4 = true ∧
    checkJalAt 3 0x02fc .ra 172 2 = true ∧
    checkJalAt 3 0x0300 .ra 240 2 = true := by
  have h := c3_cert_madd1
  simp only [c3Chk_madd1, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩,
    h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩, h21⟩, h22⟩, h23⟩, h24⟩, h25⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    h20, h21, h22, h23, h24, h25⟩

private theorem c3_madd2_parts :
    checkJalAt 3 0x0304 .ra 204 2 = true ∧
    checkJalAt 3 0x0308 .ra 200 2 = true ∧
    checkJalAt 3 0x030c .ra 228 2 = true ∧
    checkJalAt 3 0x0314 .ra 2156 4 = true ∧
    checkJalAt 3 0x031a .ra 122 2 = true ∧
    checkJalAt 3 0x0320 .ra 208 2 = true ∧
    checkJalAt 3 0x0326 .ra 190 2 = true ∧
    checkJalAt 3 0x0328 .ra 212 2 = true ∧
    checkJalAt 3 0x032e .ra 274 2 = true ∧
    checkJalAt 3 0x0348 .ra 254 2 = true ∧
    checkJalAt 3 0x0356 .ra 240 2 = true ∧
    checkJalAt 3 0x035e .ra 232 2 = true ∧
    checkJalAt 3 0x0366 .ra 224 2 = true ∧
    checkRetAt 3 0x036a 2 = true := by
  have h := c3_cert_madd2
  simp only [c3Chk_madd2, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩,
    h12⟩, h13⟩, h14⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩

private theorem bv32_neg1_i64 : BitVec.setWidth 32 (-1 : Int64).toBitVec = 0xffffffff#32 := by
  decide +kernel
private theorem bv32_neg1500_i64 :
    0x0340#32 + 0x1000#32 + BitVec.setWidth 32 (-1500 : Int64).toBitVec = c3RodataR := by
  decide +kernel
private theorem bv32_neg1514_i64 :
    0x034e#32 + 0x1000#32 + BitVec.setWidth 32 (-1514 : Int64).toBitVec = c3RodataR := by
  decide +kernel

/-! ## 2. Reusable `SLBlock4` + Subroutine Combo Helpers -/

private theorem readWords_of_fe8_madd {im : Imem} {ptr : BitVec 32} {v : Nat}
    (hv : (imemReadFe8 im ptr).val = v) (hlt : v < 2 ^ 256) :
    imemReadWords im ptr 8 = w8OfNat v := by
  rw [← imemReadFe8_toList, fe8_eq_of_val_eq (hv.trans (fe8OfNat_val v hlt).symm), fe8OfNat_toList]

private theorem madd_sl1_a3 {pc sz : Nat} {imm : Int64} {v : BitVec 32}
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
  exact hb.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc0.symm, hi⟩) fun _ _ ⟨hc', hi'⟩ => by
    subst hc' hi'; exact ⟨rfl, rfl, rfl, rfl, hr₀ ▸ hsp, rfl⟩

private theorem madd_evSet_step {pc sz : Nat} {imm jalOfs : Int64} {ev32 : BitVec 32}
    {ev24 : BitVec 24} {b : Fin 3}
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
  (madd_sl1_a3 hblk hv him hnt hnp hpc hsp).trans
    (coreObsIoExec_pointwise fun _ _ ⟨hi, hnt1, hnp1, hpc1, hsp1, ha31⟩ => by
      subst hi
      exact c3_call_evSet hjal htgt hret ev32 ev24 b hm24 him hnt1 hnp1 hpc1 hsp1 ha31 hsh)

private theorem madd_evWait_step {pc sz : Nat} {imm jalOfs : Int64} {ev32 : BitVec 32} {b : Fin 3}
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
  (madd_sl1_a3 hblk hv him hnt hnp hpc hsp).trans
    (coreObsIoExec_pointwise fun _ _ ⟨hi, hnt1, hnp1, hpc1, hsp1, ha31⟩ => by
      subst hi; exact c3_call_evWait hjal htgt hret ev32 b hnz him hnt1 hnp1 hpc1 hsp1 ha31 hsh)

private theorem madd_push8_step {pc fnPc : Nat} {fid : FifoId} {ofs jalOfs : Int64}
    {ptr : BitVec 32} {v : Nat}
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
    (hv : (imemReadFe8 im₀ ptr).val = v) (hlt : v < 2 ^ 256) :
    CoreObsIoExec 3
      ([(BitVec.ofNat 32 pc, none, .pure), (BitVec.ofNat 32 (pc + 2), none, .pure)] ++
       push8Trace fnPc fid ptr (w8OfNat v))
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
  exact c3_call_push8 hcert hjal htgt hret him rfl rfl rfl rfl rfl
    (readWords_of_fe8_madd hv hlt) hlocal

private theorem madd_pop8_step {pc : Nat} {ofs jalOfs : Int64} {ptr : BitVec 32} {v : Nat}
    (hblk : decodeSLBlock4 3 pc 1 = some [(pc, .imm .addi .a0 .sp ofs, 2)])
    (hp : c3Sp + ofs.toBitVec.setWidth 32 = ptr)
    (hjal : checkJalAt 3 (pc + 2) .ra jalOfs 2 = true)
    (htgt : (BitVec.ofNat 32 (pc + 2) + jalOfs.toBitVec.setWidth 32) &&& ~~~1#32 = 0x03d0#32)
    (hret : (BitVec.ofNat 32 (pc + 2) + 2#32) &&& ~~~1#32 = BitVec.ofNat 32 (pc + 4))
    (hstk : isCoreStackAddr 3 ptr ∧ ptr.toNat + 32 ≤ 0x1000) (hhi : 900 ≤ ptr.toNat / 4)
    (hlt : v < 2 ^ 256)
    {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 3)) (hnt : c₀.trapped = false)
    (hnp : c₀.pendingWb = none)
    (hpc : c₀.pc = BitVec.ofNat 32 pc) (hsp : c₀.regs.get .sp = c3Sp) :
    CoreObsIoExec 3
      ([(BitVec.ofNat 32 pc, none, .pure), (BitVec.ofNat 32 (pc + 2), none, .pure)] ++
       pop8Trace 0x03d0 2 ptr (w8OfNat v))
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 3) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = BitVec.ofNat 32 (pc + 4) ∧ c'.regs.get .sp = c3Sp ∧
        (imemReadFe8 im' ptr).val = v ∧
        imemAgreeOutside im₀ im' (ptr.toNat / 4) (ptr.toNat / 4 + 8)) := by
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
  exact (c3_call_pop8 c3_pop8_f2_cert hjal htgt hret (ptr := ptr) (ws := w8OfNat v)
    him rfl rfl rfl rfl rfl (w8_len v) hstk hhi).conseq (fun _ _ h => h)
    fun _ _ ⟨him', hnt', hnp', hpc', hsp', hw, hag⟩ =>
      ⟨him', hnt', hnp', hpc', hsp', c3_readFe8_of_words hw hlt, hag⟩

private theorem madd_feMul2_step {pc : Nat} {o0 o1 o2 jalOfs : Int64}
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

private theorem madd_copy8_step {pc : Nat} {o0 o1 jalOfs : Int64} {src dst : BitVec 32}
    (hblk : decodeSLBlock4 3 pc 2 =
      some [(pc, .imm .addi .a0 .sp o0, 2), (pc + 2, .imm .addi .a1 .sp o1, 2)])
    (hp0 : c3Sp + o0.toBitVec.setWidth 32 = src) (hp1 : c3Sp + o1.toBitVec.setWidth 32 = dst)
    (hjal : checkJalAt 3 (pc + 4) .ra jalOfs 2 = true)
    (htgt : (BitVec.ofNat 32 (pc + 4) + jalOfs.toBitVec.setWidth 32) &&& ~~~1#32 = 0x0440#32)
    (hret : (BitVec.ofNat 32 (pc + 4) + 2#32) &&& ~~~1#32 = BitVec.ofNat 32 (pc + 6))
    (hsrcLoc : isLocalWordAddr src ∧ src.toNat + 32 ≤ 0x1000)
    (hdstStk : isCoreStackAddr 3 dst ∧ dst.toNat + 32 ≤ 0x1000) (hlo : 900 ≤ dst.toNat / 4)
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
  subst hc1 hi1
  exact c3_call_copy8 hjal htgt hret him rfl rfl rfl rfl rfl rfl
    hsrcLoc hdstStk hlo hdisj

private theorem madd_cmov8_zq_step {pc : Nat} {o0 o1 jalOfs : Int64} {dst src : BitVec 32}
    {mask : BitVec 32}
    (hblk : decodeSLBlock4 3 pc 3 =
      some [(pc, .lw .t0 .sp 20, 2), (pc + 2, .imm .addi .a0 .sp o0, 2),
            (pc + 4, .imm .addi .a1 .sp o1, 2)])
    (hp0 : c3Sp + o0.toBitVec.setWidth 32 = dst) (hp1 : c3Sp + o1.toBitVec.setWidth 32 = src)
    (hjal : checkJalAt 3 (pc + 6) .ra jalOfs 2 = true)
    (htgt : (BitVec.ofNat 32 (pc + 6) + jalOfs.toBitVec.setWidth 32) &&& ~~~1#32 = 0x0446#32)
    (hret : (BitVec.ofNat 32 (pc + 6) + 2#32) &&& ~~~1#32 = BitVec.ofNat 32 (pc + 8))
    (hmask : mask = 0#32 ∨ mask = 0xffffffff#32)
    (hdstStk : isCoreStackAddr 3 dst ∧ dst.toNat + 32 ≤ 0x1000) (hlo : 900 ≤ dst.toNat / 4)
    (hsrcLoc : isLocalWordAddr src ∧ src.toNat + 32 ≤ 0x1000)
    (hdisj : dst.toNat / 4 + 8 ≤ src.toNat / 4 ∨ src.toNat / 4 + 8 ≤ dst.toNat / 4)
    {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 3)) (hnt : c₀.trapped = false)
    (hnp : c₀.pendingWb = none)
    (hpc : c₀.pc = BitVec.ofNat 32 pc) (hsp : c₀.regs.get .sp = c3Sp)
    (hzq : im₀.readWord (BitVec.ofNat 10 925) = mask) :
    CoreObsIoExec 3
      ([(BitVec.ofNat 32 pc, some (false, c3ZeroQAddr, 4), .pure),
        (BitVec.ofNat 32 (pc + 2), none, .pure), (BitVec.ofNat 32 (pc + 4), none, .pure),
        (BitVec.ofNat 32 (pc + 6), none, .pure)] ++
       cmov8Trace 0x0446 0x0d34 dst src)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 3) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = BitVec.ofNat 32 (pc + 8) ∧ c'.regs.get .sp = c3Sp ∧
        (imemReadFe8 im' dst).val =
          (if mask = 0#32 then (imemReadFe8 im₀ dst).val else (imemReadFe8 im₀ src).val) ∧
        imemAgreeOutside im₀ im' (dst.toNat / 4) (dst.toNat / 4 + 8)) := by
  obtain ⟨r₀, hr₀⟩ : ∃ r, r = SRegs.ofCore c₀ := ⟨_, rfl⟩
  have hc0 : r₀.toCore (BitVec.ofNat 32 pc) = c₀ := by
    rw [hr₀, ← hpc]; exact SRegs.toCore_ofCore hnt hnp
  have hsp0 : r₀.sp = c3Sp := hr₀ ▸ hsp
  have hloc20 : isLocalWordAddr (c3Sp + BitVec.setWidth 32 (20 : Int64).toBitVec) := by
    unfold isLocalWordAddr c3Sp; decide +kernel
  have hpre : SLBlock4PreS 3
      [(pc, .lw .t0 .sp 20, 2), (pc + 2, .imm .addi .a0 .sp o0, 2),
       (pc + 4, .imm .addi .a1 .sp o1, 2)] r₀ im₀ [] := by
    dsimp only [SLBlock4PreS, Mini4PreS, SRegs.get]; rw [hsp0]
    exact ⟨hloc20, trivial, trivial, trivial⟩
  have hb := (coreObsIoExec_of_slBlock4S hblk r₀ im₀ []
    (coreImemLoaded_of_imemMatchesImage 3 him) hpre).1
  dsimp only [evalSLBlock4S, execMini4S, slBlockEndPc, evalImmOp4, SRegs.get, SRegs.set] at hb
  rw [hsp0, show c3Sp + BitVec.setWidth 32 (20 : Int64).toBitVec = c3ZeroQAddr by decide +kernel,
    show BitVec.extractLsb' 2 10 c3ZeroQAddr = BitVec.ofNat 10 925 by decide +kernel,
    hzq, hp0, hp1, show pc + 2 + 2 + 2 = pc + 6 by omega] at hb
  refine (hb.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc0.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun _ _ ⟨hc1, hi1⟩ => ?_)
  subst hc1 hi1
  exact c3_call_cmov8 hjal htgt hret (dst := dst) (src := src) (mask := mask)
    him rfl rfl rfl rfl rfl rfl rfl hmask hdstStk hlo hsrcLoc hdisj

/-! ## 3. `do_madd_2y_c3` (`0x0294..0x036a`) -/

private theorem c3_madd_part1_exec (m : Ecdh4Madd) (ra : BitVec 32)
    (hzsqLt : m.accIn.zsq < 2 ^ 256)
    (hzpEq : m.zeroP = decide (ecdh4Freeze m.accIn.z = 0))
    {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 3)) (hnt : c₀.trapped = false)
    (hnp : c₀.pendingWb = none)
    (hpc : c₀.pc = 0x0294#32) (hsp : c₀.regs.get .sp = c3Sp) (hra : c₀.regs.get .ra = ra)
    (hz : (imemReadFe8 im₀ c3Z).val = m.accIn.z)
    (hzsq : (imemReadFe8 im₀ c3Zsq).val = m.accIn.zsq) :
    let zqW : BitVec 32 := if m.zeroQ then 0xffffffff#32 else 0#32
    let zpW : BitVec 32 := if m.zeroP then 0xffffffff#32 else 0#32
    CoreObsIoExec 3
      (([(0x0294#32, some (true, c3RaAddr, 4), .pure),
         (0x0296#32, none, .pure), (0x0298#32, none, .pure), (0x029a#32, none, .pure)] ++
        copy8Trace 0x0440 0x0d24 c3Z c3ZOrig) ++
       (([(0x029c#32, none, .pure), (0x029e#32, none, .pure), (0x02a0#32, none, .pure)] ++
         copy8Trace 0x0440 0x0d24 c3Zsq c3ZsqOrig) ++
        (([(0x02a2#32, none, .pure), (0x02a4#32, none, .pure), (0x02a6#32, none, .pure)] ++
          feFreezeTrace 0x0688#32 0x044c#32 c3T1 c3Z 0x02a8#32) ++
         (([(0x02a8#32, none, .pure), (0x02aa#32, none, .pure)] ++
           isZeroMaskTrace 0x0d4c#32 c3T1 0x02ae#32) ++
          ([(0x02ae#32, some (true, c3ZeroPAddr, 4), .pure),
            (0x02b0#32, none, .fifoPop 2 zqW),
            (0x02b2#32, some (true, c3ZeroQAddr, 4), .pure),
            (0x02b4#32, none, .fifoPush 1 zpW),
            (0x02b6#32, none, .pure), (0x02b8#32, none, .pure)] ++
           push8Trace 0x0380 1 c3Zsq (w8OfNat m.accIn.zsq))))))
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 3) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = 0x02ba#32 ∧ c'.regs.get .sp = c3Sp ∧
        im'.readWord (BitVec.ofNat 10 923) = ra ∧
        im'.readWord (BitVec.ofNat 10 925) = zqW ∧
        im'.readWord (BitVec.ofNat 10 926) = zpW ∧
        (imemReadFe8 im' c3ZOrig).val = m.accIn.z ∧
        (imemReadFe8 im' c3ZsqOrig).val = m.accIn.zsq ∧
        (imemReadFe8 im' c3Z).val = m.accIn.z ∧
        (imemReadFe8 im' c3Zsq).val = m.accIn.zsq ∧
        (∀ w : Nat, w < 1024 → (w = 920 ∨ w = 921) →
          im'.readWord (BitVec.ofNat 10 w) = im₀.readWord (BitVec.ofNat 10 w))) := by
  dsimp only
  obtain ⟨r₀, hr₀⟩ : ∃ r, r = SRegs.ofCore c₀ := ⟨_, rfl⟩
  have hc0 : r₀.toCore 0x0294#32 = c₀ := by rw [hr₀, ← hpc]; exact SRegs.toCore_ofCore hnt hnp
  have hsp0 : r₀.sp = c3Sp := hr₀ ▸ hsp
  have hstk12 : isCoreStackAddr 3 (c3Sp + BitVec.setWidth 32 (12 : Int64).toBitVec) := by
    unfold isCoreStackAddr coreStackBase c3Sp; decide +kernel
  have hpre0 : SLBlock4PreS 3 c3B_0294 r₀ im₀ [] := by
    dsimp only [SLBlock4PreS, c3B_0294, Mini4PreS, SRegs.get]; rw [hsp0]
    exact ⟨hstk12, trivial, trivial, trivial⟩
  have hb0 := (coreObsIoExec_of_slBlock4S c3_madd0_parts.1 r₀ im₀ []
    (coreImemLoaded_of_imemMatchesImage 3 him) hpre0).1
  dsimp only [evalSLBlock4S, c3B_0294, execMini4S,
    slBlockEndPc, evalImmOp4, SRegs.get, SRegs.set] at hb0
  rw [hsp0, show r₀.ra = ra from hr₀ ▸ hra,
    show c3Sp + BitVec.setWidth 32 (12 : Int64).toBitVec = c3RaAddr by decide +kernel,
    show BitVec.extractLsb' 2 10 c3RaAddr = BitVec.ofNat 10 923 by decide +kernel,
    show c3Sp + BitVec.setWidth 32 (224 : Int64).toBitVec = c3Z by decide +kernel,
    show c3Sp + BitVec.setWidth 32 (32 : Int64).toBitVec = c3ZOrig by decide +kernel] at hb0
  let im1 := im₀.writeWord (BitVec.ofNat 10 923) ra
  have hag1 := c3_writeWord_agree im₀ 923 ra (by decide +kernel)
  have him1 := c3_imem_preserve him hag1 (by decide +kernel)
  have hblk1 : CoreObsIoExec 3
      ([(0x0294#32, some (true, c3RaAddr, 4), .pure),
        (0x0296#32, none, .pure), (0x0298#32, none, .pure), (0x029a#32, none, .pure)] ++
       copy8Trace 0x0440 0x0d24 c3Z c3ZOrig)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 3) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = 0x029c#32 ∧ c'.regs.get .sp = c3Sp ∧
        (imemReadFe8 im' c3ZOrig).val = (imemReadFe8 im1 c3Z).val ∧
        imemAgreeOutside im1 im' (c3ZOrig.toNat / 4) (c3ZOrig.toNat / 4 + 8)) :=
    (hb0.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc0.symm, hi⟩) fun _ _ h => h).trans
      (coreObsIoExec_pointwise fun _ _ ⟨hc1, hi1⟩ => by
        subst hc1; rw [hi1]
        exact c3_call_copy8 c3_madd1_parts.2.2.2.2.2.2.1 (by decide +kernel) (by decide +kernel)
          (src := c3Z) (dst := c3ZOrig) him1 rfl rfl rfl rfl rfl rfl
          ⟨c3_local_of_stack c3_stack_z.1, c3_stack_z.2⟩ c3_stack_zOrig (by decide +kernel)
          (.inr (by decide +kernel)))
  refine hblk1.trans
    (coreObsIoExec_pointwise fun _ im₂ ⟨him2, hnt2, hnp2, hpc2, hsp2, hzo2, hag2⟩ => ?_)
  have hz1 : (imemReadFe8 im1 c3Z).val = m.accIn.z := by
    rw [c3_readFe8_of_agree hag1 (by decide +kernel) (by decide +kernel)
      (.inr (by decide +kernel)), hz]
  rw [hz1] at hzo2
  refine (madd_copy8_step c3_madd0_parts.2.1 (by decide +kernel) (by decide +kernel)
    c3_madd1_parts.2.2.2.2.2.2.2.1 (by decide +kernel) (by decide +kernel)
    ⟨c3_local_of_stack c3_stack_zsq.1, c3_stack_zsq.2⟩ c3_stack_zsqOrig (by decide +kernel)
    (.inr (by decide +kernel)) him2 hnt2 hnp2 hpc2 hsp2).trans
    (coreObsIoExec_pointwise fun c₄ im₄ ⟨him4, hnt4, hnp4, hpc4, hsp4, hzsqo4, hag4⟩ => ?_)
  have hzsq2 : (imemReadFe8 im₂ c3Zsq).val = m.accIn.zsq := by
    rw [c3_readFe8_of_agree hag2 (by decide +kernel) (by decide +kernel) (.inr (by decide +kernel)),
      c3_readFe8_of_agree hag1 (by decide +kernel) (by decide +kernel)
        (.inr (by decide +kernel)), hzsq]
  rw [hzsq2] at hzsqo4
  obtain ⟨r₄, hr₄⟩ : ∃ r, r = SRegs.ofCore c₄ := ⟨_, rfl⟩
  have hc4 : r₄.toCore 0x02a2#32 = c₄ := by rw [hr₄, ← hpc4]; exact SRegs.toCore_ofCore hnt4 hnp4
  have hb4 := (coreObsIoExec_of_slBlock4S c3_madd0_parts.2.2.1 r₄ im₄ []
    (coreImemLoaded_of_imemMatchesImage 3 him4) ⟨trivial, trivial, trivial⟩).1
  dsimp only [evalSLBlock4S, c3B_02a2, execMini4S,
    slBlockEndPc, evalImmOp4, SRegs.get, SRegs.set] at hb4
  rw [show r₄.sp = c3Sp from hr₄ ▸ hsp4,
    show c3Sp + BitVec.setWidth 32 (352 : Int64).toBitVec = c3T1 by decide +kernel,
    show c3Sp + BitVec.setWidth 32 (224 : Int64).toBitVec = c3Z by decide +kernel] at hb4
  have hblk2 : CoreObsIoExec 3
      ([(0x02a2#32, none, .pure), (0x02a4#32, none, .pure), (0x02a6#32, none, .pure)] ++
       feFreezeTrace 0x0688#32 0x044c#32 c3T1 c3Z 0x02a8#32)
      (fun c im => c = c₄ ∧ im = im₄)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 3) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = 0x02a8#32 ∧ c'.regs.get .sp = c3Sp ∧
        (imemReadFe8 im' c3T1).val = ecdh4Freeze (imemReadFe8 im₄ c3Z).val ∧
        imemAgreeOutside im₄ im' (c3T1.toNat / 4) (c3T1.toNat / 4 + 8)) :=
    (hb4.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc4.symm, hi⟩) fun _ _ h => h).trans
      (coreObsIoExec_pointwise fun _ _ ⟨hc5, hi5⟩ => by
        subst hc5; rw [hi5]
        exact c3_call_feFreeze c3_madd1_parts.2.2.2.2.2.2.2.2.1
          (by decide +kernel) (by decide +kernel)
          (outPtr := c3T1) (xPtr := c3Z) him4 rfl rfl rfl rfl rfl rfl c3_stack_t1
          (by decide +kernel) c3_stack_z)
  refine hblk2.trans
    (coreObsIoExec_pointwise fun c₆ im₆ ⟨him6, hnt6, hnp6, hpc6, hsp6, hfr6, hag6⟩ => ?_)
  have hz4 : (imemReadFe8 im₄ c3Z).val = m.accIn.z := by
    rw [c3_readFe8_of_agree hag4 (by decide +kernel) (by decide +kernel) (.inr (by decide +kernel)),
      c3_readFe8_of_agree hag2 (by decide +kernel) (by decide +kernel)
        (.inr (by decide +kernel)), hz1]
  rw [hz4] at hfr6
  obtain ⟨r₆, hr₆⟩ : ∃ r, r = SRegs.ofCore c₆ := ⟨_, rfl⟩
  have hc6 : r₆.toCore 0x02a8#32 = c₆ := by rw [hr₆, ← hpc6]; exact SRegs.toCore_ofCore hnt6 hnp6
  have hb6 := (coreObsIoExec_of_slBlock4S c3_madd0_parts.2.2.2.1 r₆ im₆ []
    (coreImemLoaded_of_imemMatchesImage 3 him6) ⟨trivial, trivial⟩).1
  dsimp only [evalSLBlock4S, c3B_02a8, execMini4S,
    slBlockEndPc, evalImmOp4, SRegs.get, SRegs.set] at hb6
  rw [show r₆.sp = c3Sp from hr₆ ▸ hsp6,
    show c3Sp + BitVec.setWidth 32 (352 : Int64).toBitVec = c3T1 by decide +kernel] at hb6
  have hblk3 : CoreObsIoExec 3
      ([(0x02a8#32, none, .pure), (0x02aa#32, none, .pure)] ++
       isZeroMaskTrace 0x0d4c#32 c3T1 0x02ae#32)
      (fun c im => c = c₆ ∧ im = im₆)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 3) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = 0x02ae#32 ∧ c'.regs.get .sp = c3Sp ∧
        c'.regs.get .a0 = (if (imemReadFe8 im₆ c3T1).val = 0 then 0xffffffff#32 else 0#32) ∧
        imemAgreeOutside im₆ im' 0 0) :=
    (hb6.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc6.symm, hi⟩) fun _ _ h => h).trans
      (coreObsIoExec_pointwise fun _ _ ⟨hc7, hi7⟩ => by
        subst hc7; rw [hi7]
        exact c3_call_isZeroMask c3_madd1_parts.2.2.2.2.2.2.2.2.2.1 (by decide +kernel)
          (by decide +kernel) (ptr := c3T1) him6 rfl rfl rfl rfl rfl c3_stack_t1)
  refine hblk3.trans
    (coreObsIoExec_pointwise fun c₈ im₈ ⟨him8, hnt8, hnp8, hpc8, hsp8, ha0_8, hag8⟩ => ?_)
  let zqW : BitVec 32 := if m.zeroQ then 0xffffffff#32 else 0#32
  let zpW : BitVec 32 := if m.zeroP then 0xffffffff#32 else 0#32
  have hzpW : c₈.regs.get .a0 = zpW := by
    dsimp only [zpW]; rw [ha0_8, hfr6, hzpEq]; by_cases h0 : ecdh4Freeze m.accIn.z = 0 <;> simp [h0]
  obtain ⟨r₈, hr₈⟩ : ∃ r, r = SRegs.ofCore c₈ := ⟨_, rfl⟩
  have hc8 : r₈.toCore 0x02ae#32 = c₈ := by rw [hr₈, ← hpc8]; exact SRegs.toCore_ofCore hnt8 hnp8
  have hsp8' : r₈.sp = c3Sp := hr₈ ▸ hsp8
  have hstk24 : isCoreStackAddr 3 (c3Sp + BitVec.setWidth 32 (24 : Int64).toBitVec) := by
    unfold isCoreStackAddr coreStackBase c3Sp; decide +kernel
  have hstk20 : isCoreStackAddr 3 (c3Sp + BitVec.setWidth 32 (20 : Int64).toBitVec) := by
    unfold isCoreStackAddr coreStackBase c3Sp; decide +kernel
  have hpre8 : SLBlock4PreS 3 c3B_02ae r₈ im₈ [zqW] := by
    dsimp only [SLBlock4PreS, c3B_02ae, Mini4PreS, execMini4S, SRegs.get, SRegs.set]
    rw [hsp8']; exact ⟨hstk24, List.cons_ne_nil _ _, hstk20, trivial, trivial, trivial⟩
  have hb8 := (coreObsIoExec_of_slBlock4S c3_madd0_parts.2.2.2.2.1 r₈ im₈ [zqW]
    (coreImemLoaded_of_imemMatchesImage 3 him8) hpre8).1
  dsimp only [evalSLBlock4S, c3B_02ae, execMini4S,
    slBlockEndPc, evalImmOp4, SRegs.get, SRegs.set] at hb8
  rw [hsp8', show r₈.a0 = zpW from hr₈ ▸ hzpW,
    show c3Sp + BitVec.setWidth 32 (24 : Int64).toBitVec = c3ZeroPAddr by decide +kernel,
    show c3Sp + BitVec.setWidth 32 (20 : Int64).toBitVec = c3ZeroQAddr by decide +kernel,
    show BitVec.extractLsb' 2 10 c3ZeroPAddr = BitVec.ofNat 10 926 by decide +kernel,
    show BitVec.extractLsb' 2 10 c3ZeroQAddr = BitVec.ofNat 10 925 by decide +kernel,
    show c3Sp + BitVec.setWidth 32 (256 : Int64).toBitVec = c3Zsq by decide +kernel] at hb8
  let im9 := (im₈.writeWord (BitVec.ofNat 10 926) zpW).writeWord (BitVec.ofNat 10 925) zqW
  have hag9 : imemAgreeOutside im₆ im9 925 927 := fun w hw hout =>
    ((c3_writeWord_agree _ 925 zqW (by decide +kernel)) w hw (by omega)).trans
      (((c3_writeWord_agree im₈ 926 zpW (by decide +kernel)) w hw (by omega)).trans
        (hag8 w hw (.inr (Nat.zero_le _))))
  have him9 := c3_imem_preserve him6 hag9 (by decide +kernel)
  have hzsq9 : (imemReadFe8 im9 c3Zsq).val = m.accIn.zsq := by
    rw [c3_readFe8_of_agree hag9 (by decide +kernel) (by decide +kernel) (.inr (by decide +kernel)),
      c3_readFe8_of_agree hag6 (by decide +kernel) (by decide +kernel) (.inl (by decide +kernel)),
      c3_readFe8_of_agree hag4 (by decide +kernel) (by decide +kernel)
        (.inr (by decide +kernel)), hzsq2]
  refine (hb8.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc8.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₉ im₉ ⟨hc9, hi9⟩ => ?_)
  subst hc9; rw [hi9]
  refine (c3_call_push8 c3_push8_f1_cert c3_madd1_parts.2.2.2.2.2.2.2.2.2.2.1 (by decide +kernel)
    (by decide +kernel) (ptr := c3Zsq) him9 rfl rfl rfl rfl rfl
    (readWords_of_fe8_madd hzsq9 hzsqLt) ⟨c3_local_of_stack c3_stack_zsq.1, c3_stack_zsq.2⟩).conseq
    (fun _ _ h => h) fun _ _ ⟨hi', him', hnt', hnp', hpc', hsp'⟩ => ?_
  subst hi'
  refine ⟨him', hnt', hnp', hpc', hsp', ?_, WordMem.readWord_writeWord_same .., ?_, ?_, ?_, ?_,
    hzsq9, fun w hw h => (hag9 w hw (by omega)).trans
      ((hag6 w hw (by change w < 1008 ∨ 1016 ≤ w; omega)).trans
      ((hag4 w hw (by change w < 936 ∨ 944 ≤ w; omega)).trans
      ((hag2 w hw (by change w < 928 ∨ 936 ≤ w; omega)).trans (hag1 w hw (by omega)))))⟩
  · rw [hag9 923 (by decide +kernel) (.inl (by decide +kernel)),
      hag6 923 (by decide +kernel) (.inl (by decide +kernel)),
      hag4 923 (by decide +kernel) (.inl (by decide +kernel)),
      hag2 923 (by decide +kernel) (.inl (by decide +kernel))]
    exact WordMem.readWord_writeWord_same ..
  · rw [(c3_writeWord_agree _ 925 zqW (by decide +kernel)) 926
      (by decide +kernel) (.inr (by decide +kernel))]
    exact WordMem.readWord_writeWord_same ..
  · rw [c3_readFe8_of_agree hag9 (by decide +kernel) (by decide +kernel) (.inr (by decide +kernel)),
      c3_readFe8_of_agree hag6 (by decide +kernel) (by decide +kernel) (.inl (by decide +kernel)),
      c3_readFe8_of_agree hag4 (by decide +kernel) (by decide +kernel)
        (.inl (by decide +kernel)), hzo2]
  · rw [c3_readFe8_of_agree hag9 (by decide +kernel) (by decide +kernel) (.inr (by decide +kernel)),
      c3_readFe8_of_agree hag6 (by decide +kernel) (by decide +kernel)
        (.inl (by decide +kernel)), hzsqo4]
  · rw [c3_readFe8_of_agree hag9 (by decide +kernel) (by decide +kernel) (.inr (by decide +kernel)),
      c3_readFe8_of_agree hag6 (by decide +kernel) (by decide +kernel)
        (.inl (by decide +kernel)), hz4]

private theorem c3_madd_part2_exec (b : Fin 3) (m : Ecdh4Madd)
    (hz13Lt : m.z1_3 < 2 ^ 256) (hh2Lt : m.h2 < 2 ^ 256)
    (hz3Lt : m.z3 < 2 ^ 256) (hzsqOutLt : m.zsqOut < 2 ^ 256)
    (hz13Eq : m.z1_3 = ecdh4Mul m.accIn.z m.accIn.zsq) (hz3Eq : m.z3 = ecdh4Mul m.h2 m.accIn.z)
    {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 3)) (hnt : c₀.trapped = false)
    (hnp : c₀.pendingWb = none)
    (hpc : c₀.pc = 0x02ba#32) (hsp : c₀.regs.get .sp = c3Sp)
    (hsh : im₀.readWord (BitVec.ofNat 10 920) = BitVec.ofNat 32 (bankSh b))
    (hz : (imemReadFe8 im₀ c3Z).val = m.accIn.z)
    (hzsq : (imemReadFe8 im₀ c3Zsq).val = m.accIn.zsq) :
    CoreObsIoExec 3
      (([(0x02ba#32, none, .pure), (0x02bc#32, none, .pure),
         (0x02be#32, none, .pure), (0x02c0#32, none, .pure)] ++
        c3Mul2Trace c3Y4 c3Z c3Zsq 0x02c4#32 m.accIn.z m.accIn.zsq) ++
       (([(0x02c4#32, none, .pure), (0x02c6#32, none, .pure)] ++
         push8Trace 0x03a8 3 c3Y4 (w8OfNat m.z1_3)) ++
        (([(0x02c8#32, none, .pure), (0x02ca#32, none, .pure)] ++
          evSetTrace 0x03f0 c3ShAddr (4#24 <<< bankSh b)) ++
         (([(0x02cc#32, none, .pure), (0x02ce#32, none, .pure)] ++
           pop8Trace 0x03d0 2 c3T1 (w8OfNat m.h2)) ++
          (([(0x02d0#32, none, .pure), (0x02d2#32, none, .pure)] ++
            evSetTrace 0x03f0 c3ShAddr (8#24 <<< bankSh b)) ++
           (([(0x02d4#32, none, .pure), (0x02d6#32, none, .pure),
              (0x02d8#32, none, .pure), (0x02da#32, none, .pure)] ++
             c3Mul2Trace c3Z3 c3T1 c3Z 0x02de#32 m.h2 m.accIn.z) ++
            (([(0x02de#32, none, .pure), (0x02e0#32, none, .pure)] ++
              push8Trace 0x03a8 3 c3Z3 (w8OfNat m.z3)) ++
             (([(0x02e2#32, none, .pure), (0x02e4#32, none, .pure)] ++
               pop8Trace 0x03d0 2 c3Zsq (w8OfNat m.zsqOut)) ++
              ([(0x02e6#32, none, .pure)] ++ c3AdvSetATrace 0x03fc c3Sp (bankSh b))))))))))
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 3) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = 0x02e8#32 ∧ c'.regs.get .sp = c3Sp ∧
        im'.readWord (BitVec.ofNat 10 920) = BitVec.ofNat 32 (bankSh (nextBank3 b)) ∧
        (imemReadFe8 im' c3Z3).val = m.z3 ∧ (imemReadFe8 im' c3Zsq).val = m.zsqOut ∧
        (∀ w : Nat, w < 1024 → (w = 921 ∨ w = 923 ∨ w = 925 ∨ w = 926 ∨ (928 ≤ w ∧ w < 944)) →
          im'.readWord (BitVec.ofNat 10 w) = im₀.readWord (BitVec.ofNat 10 w))) := by
  refine (madd_feMul2_step c3_madd0_parts.2.2.2.2.2.1 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) c3_madd1_parts.2.2.2.2.2.2.2.2.2.2.2.1 (by decide +kernel)
    (by decide +kernel) c3_stack_y4 (by decide +kernel)
    ⟨c3_local_of_stack c3_stack_z.1, c3_stack_z.2⟩
    ⟨c3_local_of_stack c3_stack_zsq.1, c3_stack_zsq.2⟩
    (.inr (by decide +kernel)) (.inr (by decide +kernel)) him hnt hnp hpc hsp hz hzsq).trans
    (coreObsIoExec_pointwise fun _ im₂ ⟨him2, hnt2, hnp2, hpc2, hsp2, hz13_2, hag2⟩ => ?_)
  rw [← hz13Eq] at hz13_2
  have hsh2 :=
    (hag2 920 (by decide +kernel) (.inr (by decide +kernel)) (.inl (by decide +kernel))).trans hsh
  refine (madd_push8_step c3_madd0_parts.2.2.2.2.2.2.1 (by decide +kernel) c3_push8_f3_cert
    c3_madd1_parts.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide +kernel) (by decide +kernel)
    ⟨c3_local_of_stack c3_stack_y4.1, c3_stack_y4.2⟩ him2 hnt2 hnp2 hpc2 hsp2 hz13_2 hz13Lt).trans
    (coreObsIoExec_pointwise fun _ _ ⟨hi4, him4, hnt4, hnp4, hpc4, hsp4⟩ => ?_)
  subst hi4
  refine (madd_evSet_step c3_madd0_parts.2.2.2.2.2.2.2.1 (by decide +kernel)
    c3_madd1_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide +kernel) (by decide +kernel)
    (c3_evSet_mask24 4#32 4#24 b (.inl ⟨rfl, rfl⟩)) him4 hnt4 hnp4 hpc4 hsp4 hsh2).trans
    (coreObsIoExec_pointwise fun _ _ ⟨hi6, him6, hnt6, hnp6, hpc6, hsp6⟩ => ?_)
  subst hi6
  refine (madd_pop8_step c3_madd0_parts.2.2.2.2.2.2.2.2.1 (by decide +kernel)
    c3_madd1_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide +kernel) (by decide +kernel)
    c3_stack_t1 (by decide +kernel) hh2Lt him6 hnt6 hnp6 hpc6 hsp6).trans
    (coreObsIoExec_pointwise fun _ im₈ ⟨him8, hnt8, hnp8, hpc8, hsp8, hh2_8, hag8⟩ => ?_)
  have hsh8 := (hag8 920 (by decide +kernel) (.inl (by decide +kernel))).trans hsh2
  refine (madd_evSet_step c3_madd0_parts.2.2.2.2.2.2.2.2.2.1 (by decide +kernel)
    c3_madd1_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide +kernel) (by decide +kernel)
    (c3_evSet_mask24 8#32 8#24 b (.inr (.inl ⟨rfl, rfl⟩))) him8 hnt8 hnp8 hpc8 hsp8 hsh8).trans
    (coreObsIoExec_pointwise fun _ im10 ⟨hi10, him10, hnt10, hnp10, hpc10, hsp10⟩ => ?_)
  subst hi10
  have hz8 : (imemReadFe8 im10 c3Z).val = m.accIn.z := by
    rw [c3_readFe8_of_agree hag8 (by decide +kernel) (by decide +kernel) (.inl (by decide +kernel)),
      c3_readFe8_of_two hag2 (by decide +kernel) (by decide +kernel) (.inr (by decide +kernel))
        (.inl (by decide +kernel)), hz]
  refine (madd_feMul2_step c3_madd0_parts.2.2.2.2.2.2.2.2.2.2.1 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) c3_madd1_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (by decide +kernel) (by decide +kernel) c3_stack_z3 (by decide +kernel)
    ⟨c3_local_of_stack c3_stack_t1.1, c3_stack_t1.2⟩ ⟨c3_local_of_stack c3_stack_z.1, c3_stack_z.2⟩
    (.inr (by decide +kernel)) (.inr (by decide +kernel))
    him10 hnt10 hnp10 hpc10 hsp10 hh2_8 hz8).trans
    (coreObsIoExec_pointwise fun _ im12 ⟨him12, hnt12, hnp12, hpc12, hsp12, hz3_12, hag12⟩ => ?_)
  rw [← hz3Eq] at hz3_12
  refine (madd_push8_step c3_madd0_parts.2.2.2.2.2.2.2.2.2.2.2.1
    (by decide +kernel) c3_push8_f3_cert
    c3_madd1_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide +kernel) (by decide +kernel)
    ⟨c3_local_of_stack c3_stack_z3.1, c3_stack_z3.2⟩
    him12 hnt12 hnp12 hpc12 hsp12 hz3_12 hz3Lt).trans
    (coreObsIoExec_pointwise fun _ _ ⟨hi14, him14, hnt14, hnp14, hpc14, hsp14⟩ => ?_)
  subst hi14
  refine (madd_pop8_step c3_madd0_parts.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide +kernel)
    c3_madd1_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide +kernel) (by decide +kernel)
    c3_stack_zsq (by decide +kernel) hzsqOutLt him14 hnt14 hnp14 hpc14 hsp14).trans
    (coreObsIoExec_pointwise fun _ _ ⟨him16, hnt16, hnp16, hpc16, hsp16, hzsq16, hag16⟩ => ?_)
  have hsh16 := (hag16 920 (by decide +kernel) (.inl (by decide +kernel))).trans
    ((hag12 920 (by decide +kernel) (.inr (by decide +kernel)) (.inl (by decide +kernel))).trans
      hsh8)
  exact (c3_call_advSetA c3_madd1_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide +kernel)
    (by decide +kernel) b him16 hnt16 hnp16 hpc16 hsp16 hsh16).conseq (fun _ _ h => h)
    fun _ _ ⟨him', hnt', hnp', hpc', hsp', hsh', hag'⟩ =>
    ⟨him', hnt', hnp', hpc', hsp', hsh',
     by rw [c3_readFe8_of_agree hag' (by decide +kernel) (by decide +kernel)
       (.inr (by decide +kernel)),
       c3_readFe8_of_agree hag16 (by decide +kernel) (by decide +kernel)
         (.inl (by decide +kernel)), hz3_12],
     by rw [c3_readFe8_of_agree hag' (by decide +kernel) (by decide +kernel)
       (.inr (by decide +kernel)), hzsq16],
     fun w hw h => (hag' w hw (by omega)).trans
       ((hag16 w hw (by change w < 984 ∨ 992 ≤ w; omega)).trans
       ((hag12 w hw (by omega) (by change w < 944 ∨ 952 ≤ w; omega)).trans
       ((hag8 w hw (by change w < 1008 ∨ 1016 ≤ w; omega)).trans
       (hag2 w hw (by omega) (by change w < 992 ∨ 1000 ≤ w; omega)))))⟩

private theorem c3_madd_part3_exec (b : Fin 3) (m : Ecdh4Madd)
    (hxLt : m.accIn.x < 2 ^ 256) (hiLt : m.iVal < 2 ^ 256) (hvLt : m.vVal < 2 ^ 256)
    (hjLt : m.jVal < 2 ^ 256) (hyLt : m.accIn.y < 2 ^ 256) (hp2Lt : m.p2 < 2 ^ 256)
    (hvEq : m.vVal = ecdh4Mul m.accIn.x m.iVal) (hp2Eq : m.p2 = ecdh4Mul m.jVal m.accIn.y)
    {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 3)) (hnt : c₀.trapped = false)
    (hnp : c₀.pendingWb = none)
    (hpc : c₀.pc = 0x02e8#32) (hsp : c₀.regs.get .sp = c3Sp)
    (hsh : im₀.readWord (BitVec.ofNat 10 920) = BitVec.ofNat 32 (bankSh b)) :
    CoreObsIoExec 3
      (([(0x02e8#32, none, .pure), (0x02ea#32, none, .pure)] ++
        pop8Trace 0x03d0 2 c3T1 (w8OfNat m.accIn.x)) ++
       (([(0x02ec#32, none, .pure), (0x02ee#32, none, .pure)] ++
         pop8Trace 0x03d0 2 c3T2 (w8OfNat m.iVal)) ++
        (([(0x02f0#32, none, .pure), (0x02f2#32, none, .pure),
           (0x02f4#32, none, .pure), (0x02f6#32, none, .pure)] ++
          c3Mul2Trace c3A c3T1 c3T2 0x02fa#32 m.accIn.x m.iVal) ++
         (([(0x02fa#32, none, .pure), (0x02fc#32, none, .pure)] ++
           push8Trace 0x03a8 3 c3A (w8OfNat m.vVal)) ++
          (([(0x02fe#32, none, .pure), (0x0300#32, none, .pure)] ++
            evSetTrace 0x03f0 c3ShAddr (4#24 <<< bankSh b)) ++
           (([(0x0302#32, none, .pure), (0x0304#32, none, .pure)] ++
             pop8Trace 0x03d0 2 c3T1 (w8OfNat m.jVal)) ++
            (([(0x0306#32, none, .pure), (0x0308#32, none, .pure)] ++
              pop8Trace 0x03d0 2 c3T2 (w8OfNat m.accIn.y)) ++
             (([(0x030a#32, none, .pure), (0x030c#32, none, .pure)] ++
               evSetTrace 0x03f0 c3ShAddr (8#24 <<< bankSh b)) ++
              (([(0x030e#32, none, .pure), (0x0310#32, none, .pure),
                 (0x0312#32, none, .pure), (0x0314#32, none, .pure)] ++
                c3Mul2Trace c3A c3T1 c3T2 0x0318#32 m.jVal m.accIn.y) ++
               (([(0x0318#32, none, .pure), (0x031a#32, none, .pure)] ++
                 push8Trace 0x0394 2 c3A (w8OfNat m.p2)) ++
                (([(0x031c#32, none, .pure), (0x0320#32, none, .pure)] ++
                  evSetTrace 0x03f0 c3ShAddr (32#24 <<< bankSh b)) ++
                 (([(0x0322#32, none, .pure), (0x0326#32, none, .pure)] ++
                   evWaitTrace 0x03e4 c3ShAddr (128#32 <<< bankSh b)) ++
                  ([(0x0328#32, none, .pure)] ++ c3AdvSetATrace 0x03fc c3Sp (bankSh b))))))))))))))
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 3) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = 0x032a#32 ∧ c'.regs.get .sp = c3Sp ∧
        im'.readWord (BitVec.ofNat 10 920) = BitVec.ofNat 32 (bankSh (nextBank3 b)) ∧
        (∀ w : Nat, w < 1024 → (w = 921 ∨ w = 923 ∨ (925 ≤ w ∧ w < 992)) →
          im'.readWord (BitVec.ofNat 10 w) = im₀.readWord (BitVec.ofNat 10 w))) := by
  refine (madd_pop8_step c3_madd0_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide +kernel)
    c3_madd1_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide +kernel) (by decide +kernel)
    c3_stack_t1 (by decide +kernel) hxLt him hnt hnp hpc hsp).trans
    (coreObsIoExec_pointwise fun _ _ ⟨him2, hnt2, hnp2, hpc2, hsp2, hx2, hag2⟩ => ?_)
  refine (madd_pop8_step c3_madd0_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide +kernel)
    c3_madd1_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide +kernel)
    (by decide +kernel) c3_stack_t2 (by decide +kernel) hiLt him2 hnt2 hnp2 hpc2 hsp2).trans
    (coreObsIoExec_pointwise fun _ im₄ ⟨him4, hnt4, hnp4, hpc4, hsp4, hi4, hag4⟩ => ?_)
  have hx4 : (imemReadFe8 im₄ c3T1).val = m.accIn.x := by
    rw [c3_readFe8_of_agree hag4 (by decide +kernel) (by decide +kernel)
      (.inl (by decide +kernel)), hx2]
  refine (madd_feMul2_step c3_madd0_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    c3_madd1_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide +kernel)
    (by decide +kernel) c3_stack_a (by decide +kernel)
    ⟨c3_local_of_stack c3_stack_t1.1, c3_stack_t1.2⟩
    ⟨c3_local_of_stack c3_stack_t2.1, c3_stack_t2.2⟩
    (.inr (by decide +kernel)) (.inr (by decide +kernel)) him4 hnt4 hnp4 hpc4 hsp4 hx4 hi4).trans
    (coreObsIoExec_pointwise fun _ _ ⟨him6, hnt6, hnp6, hpc6, hsp6, hv6, hag6⟩ => ?_)
  rw [← hvEq] at hv6
  have hsh6 :=
    (hag6 920 (by decide +kernel) (.inr (by decide +kernel)) (.inl (by decide +kernel))).trans
    ((hag4 920 (by decide +kernel) (.inl (by decide +kernel))).trans
      ((hag2 920 (by decide +kernel) (.inl (by decide +kernel))).trans hsh))
  refine (madd_push8_step c3_madd0_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide +kernel)
    c3_push8_f3_cert c3_madd1_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (by decide +kernel) (by decide +kernel) ⟨c3_local_of_stack c3_stack_a.1, c3_stack_a.2⟩
    him6 hnt6 hnp6 hpc6 hsp6 hv6 hvLt).trans
    (coreObsIoExec_pointwise fun _ _ ⟨hi8, him8, hnt8, hnp8, hpc8, hsp8⟩ => ?_)
  subst hi8
  refine (madd_evSet_step c3_madd0_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide +kernel)
    c3_madd1_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (by decide +kernel)
    (by decide +kernel) (c3_evSet_mask24 4#32 4#24 b (.inl ⟨rfl, rfl⟩))
    him8 hnt8 hnp8 hpc8 hsp8 hsh6).trans
    (coreObsIoExec_pointwise fun _ _ ⟨hi10, him10, hnt10, hnp10, hpc10, hsp10⟩ => ?_)
  subst hi10
  refine (madd_pop8_step c3_madd0_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide +kernel)
    c3_madd2_parts.1 (by decide +kernel) (by decide +kernel) c3_stack_t1 (by decide +kernel) hjLt
    him10 hnt10 hnp10 hpc10 hsp10).trans
    (coreObsIoExec_pointwise fun _ _ ⟨him12, hnt12, hnp12, hpc12, hsp12, hj12, hag12⟩ => ?_)
  refine (madd_pop8_step c3_madd0_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide +kernel)
    c3_madd2_parts.2.1 (by decide +kernel) (by decide +kernel) c3_stack_t2 (by decide +kernel) hyLt
    him12 hnt12 hnp12 hpc12 hsp12).trans
    (coreObsIoExec_pointwise fun _ im14 ⟨him14, hnt14, hnp14, hpc14, hsp14, hy14, hag14⟩ => ?_)
  have hj14 : (imemReadFe8 im14 c3T1).val = m.jVal := by
    rw [c3_readFe8_of_agree hag14 (by decide +kernel) (by decide +kernel)
      (.inl (by decide +kernel)), hj12]
  have hsh14 := (hag14 920 (by decide +kernel) (.inl (by decide +kernel))).trans
    ((hag12 920 (by decide +kernel) (.inl (by decide +kernel))).trans hsh6)
  refine (madd_evSet_step c3_madd0_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (by decide +kernel) c3_madd2_parts.2.2.1 (by decide +kernel) (by decide +kernel)
    (c3_evSet_mask24 8#32 8#24 b (.inr (.inl ⟨rfl, rfl⟩)))
    him14 hnt14 hnp14 hpc14 hsp14 hsh14).trans
    (coreObsIoExec_pointwise fun _ _ ⟨hi16, him16, hnt16, hnp16, hpc16, hsp16⟩ => ?_)
  subst hi16
  refine (madd_feMul2_step c3_madd0_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c3_madd2_parts.2.2.2.1
    (by decide +kernel) (by decide +kernel) c3_stack_a (by decide +kernel)
    ⟨c3_local_of_stack c3_stack_t1.1, c3_stack_t1.2⟩
    ⟨c3_local_of_stack c3_stack_t2.1, c3_stack_t2.2⟩
    (.inr (by decide +kernel)) (.inr (by decide +kernel))
    him16 hnt16 hnp16 hpc16 hsp16 hj14 hy14).trans
    (coreObsIoExec_pointwise fun _ _ ⟨him18, hnt18, hnp18, hpc18, hsp18, hp2_18, hag18⟩ => ?_)
  rw [← hp2Eq] at hp2_18
  have hsh18 :=
    (hag18 920 (by decide +kernel) (.inr (by decide +kernel))
      (.inl (by decide +kernel))).trans hsh14
  refine (madd_push8_step c3_madd0_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (by decide +kernel) c3_push8_f2_cert c3_madd2_parts.2.2.2.2.1 (by decide +kernel)
    (by decide +kernel) ⟨c3_local_of_stack c3_stack_a.1, c3_stack_a.2⟩
    him18 hnt18 hnp18 hpc18 hsp18 hp2_18 hp2Lt).trans
    (coreObsIoExec_pointwise fun _ _ ⟨hi20, him20, hnt20, hnp20, hpc20, hsp20⟩ => ?_)
  subst hi20
  refine (madd_evSet_step c3_madd0_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (by decide +kernel) c3_madd2_parts.2.2.2.2.2.1 (by decide +kernel) (by decide +kernel)
    (c3_evSet_mask24 32#32 32#24 b (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))))
    him20 hnt20 hnp20 hpc20 hsp20 hsh18).trans
    (coreObsIoExec_pointwise fun _ _ ⟨hi22, him22, hnt22, hnp22, hpc22, hsp22⟩ => ?_)
  subst hi22
  refine (madd_evWait_step c3_madd0_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    (by decide +kernel) c3_madd2_parts.2.2.2.2.2.2.1 (by decide +kernel) (by decide +kernel)
    (c3_ev_nz 128#32 b (.inr (.inr (.inr (.inr (.inr rfl))))))
    him22 hnt22 hnp22 hpc22 hsp22 hsh18).trans
    (coreObsIoExec_pointwise fun _ _ ⟨hi24, him24, hnt24, hnp24, hpc24, hsp24⟩ => ?_)
  subst hi24
  exact (c3_call_advSetA c3_madd2_parts.2.2.2.2.2.2.2.1 (by decide +kernel) (by decide +kernel) b
    him24 hnt24 hnp24 hpc24 hsp24 hsh18).conseq (fun _ _ h => h)
    fun _ _ ⟨him', hnt', hnp', hpc', hsp', hsh', hag'⟩ =>
    ⟨him', hnt', hnp', hpc', hsp', hsh', fun w hw h =>
      (hag' w hw (by omega)).trans
      ((hag18 w hw (by omega) (by change w < 1000 ∨ 1008 ≤ w; omega)).trans
      ((hag14 w hw (by change w < 1016 ∨ 1024 ≤ w; omega)).trans
      ((hag12 w hw (by change w < 1008 ∨ 1016 ≤ w; omega)).trans
      ((hag6 w hw (by omega) (by change w < 1000 ∨ 1008 ≤ w; omega)).trans
      ((hag4 w hw (by change w < 1016 ∨ 1024 ≤ w; omega)).trans
      (hag2 w hw (by change w < 1008 ∨ 1016 ≤ w; omega)))))))⟩

private theorem madd_cmov_sel (q p : Bool) (a b c : Nat) :
    (if (if q = true then (0xffffffff#32 : BitVec 32) else 0#32) = 0#32 then
      (if (if (p && !q) = true then (0xffffffff#32 : BitVec 32) else 0#32) = 0#32
        then c else b) else a) =
    (if q = true then a else if (p && !q) = true then b else c) := by
  cases q <;> cases p <;> rfl

private theorem c3_madd_part4_exec (m : Ecdh4Madd) (ra : BitVec 32)
    (hzOutEq : m.accOut.z =
      if m.zeroQ then m.accIn.z else if m.zeroP && !m.zeroQ then ecdh4R else m.z3)
    (hzsqOutEq : m.accOut.zsq =
      if m.zeroQ then m.accIn.zsq else if m.zeroP && !m.zeroQ then ecdh4R else m.zsqOut)
    {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 3)) (hnt : c₀.trapped = false)
    (hnp : c₀.pendingWb = none)
    (hpc : c₀.pc = 0x032a#32) (hsp : c₀.regs.get .sp = c3Sp)
    (hraW : im₀.readWord (BitVec.ofNat 10 923) = ra)
    (hzqW : im₀.readWord (BitVec.ofNat 10 925) = if m.zeroQ then 0xffffffff#32 else 0#32)
    (hzpW : im₀.readWord (BitVec.ofNat 10 926) = if m.zeroP then 0xffffffff#32 else 0#32)
    (hzo : (imemReadFe8 im₀ c3ZOrig).val = m.accIn.z)
    (hzsqo : (imemReadFe8 im₀ c3ZsqOrig).val = m.accIn.zsq)
    (hz3 : (imemReadFe8 im₀ c3Z3).val = m.z3) (hzsq : (imemReadFe8 im₀ c3Zsq).val = m.zsqOut) :
    CoreObsIoExec 3
      (([(0x032a#32, none, .pure), (0x032c#32, none, .pure), (0x032e#32, none, .pure)] ++
        copy8Trace 0x0440 0x0d24 c3Z3 c3Z) ++
       (([(0x0330#32, some (false, c3ZeroPAddr, 4), .pure),
          (0x0332#32, some (false, c3ZeroQAddr, 4), .pure),
          (0x0334#32, none, .pure), (0x0338#32, none, .pure),
          (0x033c#32, some (true, c3TmpAddr, 4), .pure),
          (0x033e#32, none, .pure), (0x0340#32, none, .pure),
          (0x0344#32, none, .pure), (0x0348#32, none, .pure)] ++
         cmov8Trace 0x0446 0x0d34 c3Z c3RodataR) ++
        (([(0x034a#32, some (false, c3TmpAddr, 4), .pure),
           (0x034c#32, none, .pure), (0x034e#32, none, .pure),
           (0x0352#32, none, .pure), (0x0356#32, none, .pure)] ++
          cmov8Trace 0x0446 0x0d34 c3Zsq c3RodataR) ++
         (([(0x0358#32, some (false, c3ZeroQAddr, 4), .pure),
            (0x035a#32, none, .pure), (0x035c#32, none, .pure), (0x035e#32, none, .pure)] ++
           cmov8Trace 0x0446 0x0d34 c3Z c3ZOrig) ++
          (([(0x0360#32, some (false, c3ZeroQAddr, 4), .pure),
             (0x0362#32, none, .pure), (0x0364#32, none, .pure), (0x0366#32, none, .pure)] ++
            cmov8Trace 0x0446 0x0d34 c3Zsq c3ZsqOrig) ++
           [(0x0368#32, some (false, c3RaAddr, 4), .pure), (0x036a#32, none, .pure)])))))
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 3) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = (ra &&& ~~~1#32) ∧ c'.regs.get .sp = c3Sp ∧
        (imemReadFe8 im' c3Z).val = m.accOut.z ∧ (imemReadFe8 im' c3Zsq).val = m.accOut.zsq ∧
        (∀ w : Nat, w < 1024 → (w = 920 ∨ w = 921 ∨ w = 925 ∨ w = 926 ∨ (928 ≤ w ∧ w < 952)) →
          im'.readWord (BitVec.ofNat 10 w) = im₀.readWord (BitVec.ofNat 10 w))) := by
  refine (madd_copy8_step c3_madd1_parts.1 (by decide +kernel) (by decide +kernel)
    c3_madd2_parts.2.2.2.2.2.2.2.2.1 (by decide +kernel) (by decide +kernel)
    ⟨c3_local_of_stack c3_stack_z3.1, c3_stack_z3.2⟩ c3_stack_z (by decide +kernel)
    (.inl (by decide +kernel)) him hnt hnp hpc hsp).trans
    (coreObsIoExec_pointwise fun c₂ im₂ ⟨him2, hnt2, hnp2, hpc2, hsp2, hz2, hag2⟩ => ?_)
  rw [hz3] at hz2
  have hzp2 := (hag2 926 (by decide +kernel) (.inl (by decide +kernel))).trans hzpW
  have hzq2 := (hag2 925 (by decide +kernel) (.inl (by decide +kernel))).trans hzqW
  let zqW : BitVec 32 := if m.zeroQ then 0xffffffff#32 else 0#32
  let zpW : BitVec 32 := if m.zeroP then 0xffffffff#32 else 0#32
  let tmpW : BitVec 32 := if m.zeroP && !m.zeroQ then 0xffffffff#32 else 0#32
  have htmpEq : zpW &&& (zqW ^^^ 0xffffffff#32) = tmpW := by
    dsimp only [zpW, zqW, tmpW]; cases m.zeroP <;> cases m.zeroQ <;> decide +kernel
  have htmpMask : tmpW = 0#32 ∨ tmpW = 0xffffffff#32 := by
    dsimp only [tmpW]; cases m.zeroP && !m.zeroQ <;> decide +kernel
  have hzqMask : zqW = 0#32 ∨ zqW = 0xffffffff#32 := by
    dsimp only [zqW]; cases m.zeroQ <;> decide +kernel
  obtain ⟨r₂, hr₂⟩ : ∃ r, r = SRegs.ofCore c₂ := ⟨_, rfl⟩
  have hc2 : r₂.toCore 0x0330#32 = c₂ := by rw [hr₂, ← hpc2]; exact SRegs.toCore_ofCore hnt2 hnp2
  have hsp2' : r₂.sp = c3Sp := hr₂ ▸ hsp2
  have hloc24 : isLocalWordAddr (c3Sp + BitVec.setWidth 32 (24 : Int64).toBitVec) := by
    unfold isLocalWordAddr c3Sp; decide +kernel
  have hloc20 : isLocalWordAddr (c3Sp + BitVec.setWidth 32 (20 : Int64).toBitVec) := by
    unfold isLocalWordAddr c3Sp; decide +kernel
  have hloc28 : isLocalWordAddr (c3Sp + BitVec.setWidth 32 (28 : Int64).toBitVec) := by
    unfold isLocalWordAddr c3Sp; decide +kernel
  have hstk28 : isCoreStackAddr 3 (c3Sp + BitVec.setWidth 32 (28 : Int64).toBitVec) := by
    unfold isCoreStackAddr coreStackBase c3Sp; decide +kernel
  have hpre2 : SLBlock4PreS 3 c3B_0330 r₂ im₂ [] := by
    dsimp only [SLBlock4PreS, c3B_0330, Mini4PreS, execMini4S, SRegs.get, SRegs.set]
    rw [hsp2']
    exact ⟨hloc24, hloc20, trivial, trivial, hstk28, trivial, trivial, trivial, trivial⟩
  have hb2 := (coreObsIoExec_of_slBlock4S c3_madd1_parts.2.1 r₂ im₂ []
    (coreImemLoaded_of_imemMatchesImage 3 him2) hpre2).1
  dsimp only [evalSLBlock4S, c3B_0330, execMini4S, slBlockEndPc, evalImmOp4, evalBinOp4,
    SRegs.get, SRegs.set] at hb2
  rw [hsp2', show c3Sp + BitVec.setWidth 32 (24 : Int64).toBitVec = c3ZeroPAddr by decide +kernel,
    show c3Sp + BitVec.setWidth 32 (20 : Int64).toBitVec = c3ZeroQAddr by decide +kernel,
    show c3Sp + BitVec.setWidth 32 (28 : Int64).toBitVec = c3TmpAddr by decide +kernel,
    show BitVec.extractLsb' 2 10 c3ZeroPAddr = BitVec.ofNat 10 926 by decide +kernel,
    show BitVec.extractLsb' 2 10 c3ZeroQAddr = BitVec.ofNat 10 925 by decide +kernel,
    show BitVec.extractLsb' 2 10 c3TmpAddr = BitVec.ofNat 10 927 by decide +kernel,
    hzp2, hzq2, bv32_neg1_i64, htmpEq,
    show c3Sp + BitVec.setWidth 32 (224 : Int64).toBitVec = c3Z by decide +kernel,
    show BitVec.setWidth 32 (1 : Int64).toBitVec <<< 12 = 0x1000#32 by decide +kernel,
    bv32_neg1500_i64] at hb2
  let im3 := im₂.writeWord (BitVec.ofNat 10 927) tmpW
  have hag3 := c3_writeWord_agree im₂ 927 tmpW (by decide +kernel)
  have him3 := c3_imem_preserve him2 hag3 (by decide +kernel)
  have hblk2 : CoreObsIoExec 3
      ([(0x0330#32, some (false, c3ZeroPAddr, 4), .pure),
        (0x0332#32, some (false, c3ZeroQAddr, 4), .pure),
        (0x0334#32, none, .pure), (0x0338#32, none, .pure),
        (0x033c#32, some (true, c3TmpAddr, 4), .pure),
        (0x033e#32, none, .pure), (0x0340#32, none, .pure),
        (0x0344#32, none, .pure), (0x0348#32, none, .pure)] ++
       cmov8Trace 0x0446 0x0d34 c3Z c3RodataR)
      (fun c im => c = c₂ ∧ im = im₂)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 3) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = 0x034a#32 ∧ c'.regs.get .sp = c3Sp ∧
        (imemReadFe8 im' c3Z).val =
          (if tmpW = 0#32 then (imemReadFe8 im3 c3Z).val else (imemReadFe8 im3 c3RodataR).val) ∧
        imemAgreeOutside im3 im' (c3Z.toNat / 4) (c3Z.toNat / 4 + 8)) :=
    (hb2.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc2.symm, hi⟩) fun _ _ h => h).trans
      (coreObsIoExec_pointwise fun _ _ ⟨hc3, hi3⟩ => by
        subst hc3; rw [hi3]
        exact c3_call_cmov8 c3_madd2_parts.2.2.2.2.2.2.2.2.2.1 (by decide +kernel)
          (by decide +kernel) (dst := c3Z) (src := c3RodataR) (mask := tmpW) him3 rfl rfl rfl
          rfl rfl rfl rfl htmpMask c3_stack_z (by decide +kernel)
          (by unfold c3RodataR isLocalWordAddr; decide +kernel)
          (.inr (by unfold c3RodataR c3Z; decide +kernel)))
  refine hblk2.trans
    (coreObsIoExec_pointwise fun c₄ im₄ ⟨him4, hnt4, hnp4, hpc4, hsp4, hz4, hag4⟩ => ?_)
  have hr3 : (imemReadFe8 im3 c3RodataR).val = ecdh4R := c3_rodata_r him3
  rw [c3_readFe8_of_agree (p := c3Z) hag3 (by decide +kernel) (by decide +kernel)
    (.inr (by decide +kernel)),
    hz2, hr3] at hz4
  have htmp4 := (hag4 927 (by decide +kernel) (.inl (by decide +kernel))).trans
    (WordMem.readWord_writeWord_same ..)
  obtain ⟨r₄, hr₄⟩ : ∃ r, r = SRegs.ofCore c₄ := ⟨_, rfl⟩
  have hc4 : r₄.toCore 0x034a#32 = c₄ := by rw [hr₄, ← hpc4]; exact SRegs.toCore_ofCore hnt4 hnp4
  have hsp4' : r₄.sp = c3Sp := hr₄ ▸ hsp4
  have hpre4 : SLBlock4PreS 3 c3B_034a r₄ im₄ [] := by
    dsimp only [SLBlock4PreS, c3B_034a, Mini4PreS, SRegs.get]; rw [hsp4']
    exact ⟨hloc28, trivial, trivial, trivial, trivial⟩
  have hb4 := (coreObsIoExec_of_slBlock4S c3_madd1_parts.2.2.1 r₄ im₄ []
    (coreImemLoaded_of_imemMatchesImage 3 him4) hpre4).1
  dsimp only [evalSLBlock4S, c3B_034a, execMini4S,
    slBlockEndPc, evalImmOp4, SRegs.get, SRegs.set] at hb4
  rw [hsp4', show c3Sp + BitVec.setWidth 32 (28 : Int64).toBitVec = c3TmpAddr by decide +kernel,
    show BitVec.extractLsb' 2 10 c3TmpAddr = BitVec.ofNat 10 927 by decide +kernel, htmp4,
    show c3Sp + BitVec.setWidth 32 (256 : Int64).toBitVec = c3Zsq by decide +kernel,
    show BitVec.setWidth 32 (1 : Int64).toBitVec <<< 12 = 0x1000#32 by decide +kernel,
    bv32_neg1514_i64] at hb4
  have hblk4 : CoreObsIoExec 3
      ([(0x034a#32, some (false, c3TmpAddr, 4), .pure),
        (0x034c#32, none, .pure), (0x034e#32, none, .pure),
        (0x0352#32, none, .pure), (0x0356#32, none, .pure)] ++
       cmov8Trace 0x0446 0x0d34 c3Zsq c3RodataR)
      (fun c im => c = c₄ ∧ im = im₄)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 3) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = 0x0358#32 ∧ c'.regs.get .sp = c3Sp ∧
        (imemReadFe8 im' c3Zsq).val =
          (if tmpW = 0#32 then (imemReadFe8 im₄ c3Zsq).val else (imemReadFe8 im₄ c3RodataR).val) ∧
        imemAgreeOutside im₄ im' (c3Zsq.toNat / 4) (c3Zsq.toNat / 4 + 8)) :=
    (hb4.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc4.symm, hi⟩) fun _ _ h => h).trans
      (coreObsIoExec_pointwise fun _ _ ⟨hc5, hi5⟩ => by
        subst hc5; rw [hi5]
        exact c3_call_cmov8 c3_madd2_parts.2.2.2.2.2.2.2.2.2.2.1 (by decide +kernel)
          (by decide +kernel) (dst := c3Zsq) (src := c3RodataR) (mask := tmpW) him4 rfl rfl rfl
          rfl rfl rfl rfl htmpMask c3_stack_zsq (by decide +kernel)
          (by unfold c3RodataR isLocalWordAddr; decide +kernel)
          (.inr (by unfold c3RodataR c3Zsq; decide +kernel)))
  refine hblk4.trans
    (coreObsIoExec_pointwise fun _ im₆ ⟨him6, hnt6, hnp6, hpc6, hsp6, hzsq6, hag6⟩ => ?_)
  have hr4 : (imemReadFe8 im₄ c3RodataR).val = ecdh4R := c3_rodata_r him4
  rw [c3_readFe8_of_agree (p := c3Zsq) hag4 (by decide +kernel) (by decide +kernel)
    (.inr (by decide +kernel)),
    c3_readFe8_of_agree (p := c3Zsq) hag3 (by decide +kernel) (by decide +kernel)
      (.inr (by decide +kernel)),
    c3_readFe8_of_agree (p := c3Zsq) hag2 (by decide +kernel) (by decide +kernel)
      (.inr (by decide +kernel)),
    hzsq, hr4] at hzsq6
  have hzq6 := (hag6 925 (by decide +kernel) (.inl (by decide +kernel))).trans
    ((hag4 925 (by decide +kernel) (.inl (by decide +kernel))).trans
      ((hag3 925 (by decide +kernel) (.inl (by decide +kernel))).trans hzq2))
  refine (madd_cmov8_zq_step c3_madd1_parts.2.2.2.1 (by decide +kernel) (by decide +kernel)
    c3_madd2_parts.2.2.2.2.2.2.2.2.2.2.2.1 (by decide +kernel) (by decide +kernel) hzqMask
    c3_stack_z (by decide +kernel) ⟨c3_local_of_stack c3_stack_zOrig.1, c3_stack_zOrig.2⟩
    (.inr (by decide +kernel)) him6 hnt6 hnp6 hpc6 hsp6 hzq6).trans
    (coreObsIoExec_pointwise fun _ _ ⟨him8, hnt8, hnp8, hpc8, hsp8, hz8, hag8⟩ => ?_)
  rw [c3_readFe8_of_agree hag6 (by decide +kernel) (by decide +kernel)
    (.inl (by decide +kernel)), hz4,
    c3_readFe8_of_agree hag6 (by decide +kernel) (by decide +kernel) (.inl (by decide +kernel)),
    c3_readFe8_of_agree hag4 (by decide +kernel) (by decide +kernel) (.inl (by decide +kernel)),
    c3_readFe8_of_agree hag3 (by decide +kernel) (by decide +kernel) (.inr (by decide +kernel)),
    c3_readFe8_of_agree hag2 (by decide +kernel) (by decide +kernel)
      (.inl (by decide +kernel)), hzo,
    madd_cmov_sel m.zeroQ m.zeroP m.accIn.z ecdh4R m.z3, ← hzOutEq] at hz8
  have hzq8 := (hag8 925 (by decide +kernel) (.inl (by decide +kernel))).trans hzq6
  refine (madd_cmov8_zq_step c3_madd1_parts.2.2.2.2.1 (by decide +kernel) (by decide +kernel)
    c3_madd2_parts.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide +kernel) (by decide +kernel) hzqMask
    c3_stack_zsq (by decide +kernel) ⟨c3_local_of_stack c3_stack_zsqOrig.1, c3_stack_zsqOrig.2⟩
    (.inr (by decide +kernel)) him8 hnt8 hnp8 hpc8 hsp8 hzq8).trans
    (coreObsIoExec_pointwise fun c10 im10 ⟨him10, hnt10, hnp10, hpc10, hsp10, hzsq10, hag10⟩ => ?_)
  rw [c3_readFe8_of_agree hag8 (by decide +kernel) (by decide +kernel)
    (.inr (by decide +kernel)), hzsq6,
    c3_readFe8_of_agree hag8 (by decide +kernel) (by decide +kernel) (.inl (by decide +kernel)),
    c3_readFe8_of_agree hag6 (by decide +kernel) (by decide +kernel) (.inl (by decide +kernel)),
    c3_readFe8_of_agree hag4 (by decide +kernel) (by decide +kernel) (.inl (by decide +kernel)),
    c3_readFe8_of_agree hag3 (by decide +kernel) (by decide +kernel) (.inr (by decide +kernel)),
    c3_readFe8_of_agree hag2 (by decide +kernel) (by decide +kernel)
      (.inl (by decide +kernel)), hzsqo,
    madd_cmov_sel m.zeroQ m.zeroP m.accIn.zsq ecdh4R m.zsqOut, ← hzsqOutEq] at hzsq10
  have hz10' : (imemReadFe8 im10 c3Z).val = m.accOut.z := by
    rw [c3_readFe8_of_agree hag10 (by decide +kernel) (by decide +kernel)
      (.inl (by decide +kernel)), hz8]
  have hpres : ∀ w : Nat, w < 1024 →
      (w = 920 ∨ w = 921 ∨ w = 923 ∨ w = 925 ∨ w = 926 ∨ (928 ≤ w ∧ w < 952)) →
      im10.readWord (BitVec.ofNat 10 w) = im₀.readWord (BitVec.ofNat 10 w) := fun w hw h =>
    (hag10 w hw (by change w < 984 ∨ 992 ≤ w; omega)).trans
    ((hag8 w hw (by change w < 976 ∨ 984 ≤ w; omega)).trans
    ((hag6 w hw (by change w < 984 ∨ 992 ≤ w; omega)).trans
    ((hag4 w hw (by change w < 976 ∨ 984 ≤ w; omega)).trans
    ((hag3 w hw (by omega)).trans (hag2 w hw (by change w < 976 ∨ 984 ≤ w; omega))))))
  have hra10 := (hpres 923 (by decide +kernel) (by decide +kernel)).trans hraW
  obtain ⟨r10, hr10⟩ : ∃ r, r = SRegs.ofCore c10 := ⟨_, rfl⟩
  have hc10 : r10.toCore 0x0368#32 = c10 := by
    rw [hr10, ← hpc10]
    exact SRegs.toCore_ofCore hnt10 hnp10
  have hsp10' : r10.sp = c3Sp := hr10 ▸ hsp10
  have hloc12 : isLocalWordAddr (c3Sp + BitVec.setWidth 32 (12 : Int64).toBitVec) := by
    unfold isLocalWordAddr c3Sp; decide +kernel
  have hpre10 : SLBlock4PreS 3 c3B_0368 r10 im10 [] := by
    dsimp only [SLBlock4PreS, c3B_0368, Mini4PreS, SRegs.get]; rw [hsp10']; exact ⟨hloc12, trivial⟩
  have hb10 := (coreObsIoExec_of_slBlock4S c3_madd1_parts.2.2.2.2.2.1 r10 im10 []
    (coreImemLoaded_of_imemMatchesImage 3 him10) hpre10).1
  dsimp only [evalSLBlock4S, c3B_0368, execMini4S, slBlockEndPc, SRegs.get, SRegs.set] at hb10
  rw [hsp10', show c3Sp + BitVec.setWidth 32 (12 : Int64).toBitVec = c3RaAddr by decide +kernel,
    show BitVec.extractLsb' 2 10 c3RaAddr = BitVec.ofNat 10 923 by decide +kernel, hra10] at hb10
  refine (hb10.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc10.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun _ _ ⟨hc11, hi11⟩ => ?_)
  subst hc11; rw [hi11]
  exact (retS_exec c3_madd2_parts.2.2.2.2.2.2.2.2.2.2.2.2.2 { r10 with sp := c3Sp, ra := ra } im10
    (coreImemLoaded_of_imemMatchesImage 3 him10)).conseq (fun _ _ h => h)
    fun _ _ ⟨hc', hi'⟩ => by
      subst hc' hi'
      exact ⟨him10, rfl, rfl, rfl, rfl, hz10', hzsq10, fun w hw h => hpres w hw (by omega)⟩

/-- **Core 3 `do_madd_2y_c3` (`0x0294..0x036a`)**: full mixed addition with constant-time `cmov8`
branching, updating `c3Z`, `c3Zsq`, `c3ZOrig`, `c3ZsqOrig`, `c3Z3`, `c3ZeroQAddr`, `c3ZeroPAddr`
and preserving `c3IterAddr` (`921`). -/
theorem c3_do_madd_exec (b : Fin 3) (acc : Ecdh4Acc) (qx qy : Nat) (zeroQ : Bool) (ra : BitVec 32)
    (hxLt : acc.x < 2 ^ 256) (hyLt : acc.y < 2 ^ 256) (hzsqLt : acc.zsq < 2 ^ 256)
    {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 3)) (hnt : c₀.trapped = false)
    (hnp : c₀.pendingWb = none)
    (hpc : c₀.pc = 0x0294#32) (hsp : c₀.regs.get .sp = c3Sp) (hra : c₀.regs.get .ra = ra)
    (hsh : im₀.readWord (BitVec.ofNat 10 920) = BitVec.ofNat 32 (bankSh b))
    (hz : (imemReadFe8 im₀ c3Z).val = acc.z) (hzsq : (imemReadFe8 im₀ c3Zsq).val = acc.zsq) :
    let m := mkMadd acc qx qy zeroQ
    CoreObsIoExec 3 (c3MaddTrace b m)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 3) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = (ra &&& ~~~1#32) ∧ c'.regs.get .sp = c3Sp ∧
        im'.readWord (BitVec.ofNat 10 920) = BitVec.ofNat 32 (bankSh (next2Bank3 b)) ∧
        im'.readWord (BitVec.ofNat 10 921) = im₀.readWord (BitVec.ofNat 10 921) ∧
        im'.readWord (BitVec.ofNat 10 925) = (if m.zeroQ then 0xffffffff#32 else 0#32) ∧
        im'.readWord (BitVec.ofNat 10 926) = (if m.zeroP then 0xffffffff#32 else 0#32) ∧
        (imemReadFe8 im' c3ZOrig).val = acc.z ∧ (imemReadFe8 im' c3ZsqOrig).val = acc.zsq ∧
        (imemReadFe8 im' c3Z3).val = m.z3 ∧
        (imemReadFe8 im' c3Z).val = m.accOut.z ∧ (imemReadFe8 im' c3Zsq).val = m.accOut.zsq) := by
  dsimp only
  let m := mkMadd acc qx qy zeroQ
  let zqW : BitVec 32 := if m.zeroQ then 0xffffffff#32 else 0#32
  let zpW : BitVec 32 := if m.zeroP then 0xffffffff#32 else 0#32
  have htr : c3MaddTrace b m =
      (([(0x0294#32, some (true, c3RaAddr, 4), .pure),
         (0x0296#32, none, .pure), (0x0298#32, none, .pure), (0x029a#32, none, .pure)] ++
        copy8Trace 0x0440 0x0d24 c3Z c3ZOrig) ++
       (([(0x029c#32, none, .pure), (0x029e#32, none, .pure), (0x02a0#32, none, .pure)] ++
         copy8Trace 0x0440 0x0d24 c3Zsq c3ZsqOrig) ++
        (([(0x02a2#32, none, .pure), (0x02a4#32, none, .pure), (0x02a6#32, none, .pure)] ++
          feFreezeTrace 0x0688#32 0x044c#32 c3T1 c3Z 0x02a8#32) ++
         (([(0x02a8#32, none, .pure), (0x02aa#32, none, .pure)] ++
           isZeroMaskTrace 0x0d4c#32 c3T1 0x02ae#32) ++
          ([(0x02ae#32, some (true, c3ZeroPAddr, 4), .pure),
            (0x02b0#32, none, .fifoPop 2 zqW),
            (0x02b2#32, some (true, c3ZeroQAddr, 4), .pure),
            (0x02b4#32, none, .fifoPush 1 zpW),
            (0x02b6#32, none, .pure), (0x02b8#32, none, .pure)] ++
           push8Trace 0x0380 1 c3Zsq (w8OfNat m.accIn.zsq)))))) ++
      ((([(0x02ba#32, none, .pure), (0x02bc#32, none, .pure),
          (0x02be#32, none, .pure), (0x02c0#32, none, .pure)] ++
         c3Mul2Trace c3Y4 c3Z c3Zsq 0x02c4#32 m.accIn.z m.accIn.zsq) ++
        (([(0x02c4#32, none, .pure), (0x02c6#32, none, .pure)] ++
          push8Trace 0x03a8 3 c3Y4 (w8OfNat m.z1_3)) ++
         (([(0x02c8#32, none, .pure), (0x02ca#32, none, .pure)] ++
           evSetTrace 0x03f0 c3ShAddr (4#24 <<< bankSh b)) ++
          (([(0x02cc#32, none, .pure), (0x02ce#32, none, .pure)] ++
            pop8Trace 0x03d0 2 c3T1 (w8OfNat m.h2)) ++
           (([(0x02d0#32, none, .pure), (0x02d2#32, none, .pure)] ++
             evSetTrace 0x03f0 c3ShAddr (8#24 <<< bankSh b)) ++
            (([(0x02d4#32, none, .pure), (0x02d6#32, none, .pure),
               (0x02d8#32, none, .pure), (0x02da#32, none, .pure)] ++
              c3Mul2Trace c3Z3 c3T1 c3Z 0x02de#32 m.h2 m.accIn.z) ++
             (([(0x02de#32, none, .pure), (0x02e0#32, none, .pure)] ++
               push8Trace 0x03a8 3 c3Z3 (w8OfNat m.z3)) ++
              (([(0x02e2#32, none, .pure), (0x02e4#32, none, .pure)] ++
                pop8Trace 0x03d0 2 c3Zsq (w8OfNat m.zsqOut)) ++
               ([(0x02e6#32, none, .pure)] ++ c3AdvSetATrace 0x03fc c3Sp (bankSh b)))))))))) ++
       ((([(0x02e8#32, none, .pure), (0x02ea#32, none, .pure)] ++
          pop8Trace 0x03d0 2 c3T1 (w8OfNat m.accIn.x)) ++
         (([(0x02ec#32, none, .pure), (0x02ee#32, none, .pure)] ++
           pop8Trace 0x03d0 2 c3T2 (w8OfNat m.iVal)) ++
          (([(0x02f0#32, none, .pure), (0x02f2#32, none, .pure),
             (0x02f4#32, none, .pure), (0x02f6#32, none, .pure)] ++
            c3Mul2Trace c3A c3T1 c3T2 0x02fa#32 m.accIn.x m.iVal) ++
           (([(0x02fa#32, none, .pure), (0x02fc#32, none, .pure)] ++
             push8Trace 0x03a8 3 c3A (w8OfNat m.vVal)) ++
            (([(0x02fe#32, none, .pure), (0x0300#32, none, .pure)] ++
              evSetTrace 0x03f0 c3ShAddr (4#24 <<< bankSh (nextBank3 b))) ++
             (([(0x0302#32, none, .pure), (0x0304#32, none, .pure)] ++
               pop8Trace 0x03d0 2 c3T1 (w8OfNat m.jVal)) ++
              (([(0x0306#32, none, .pure), (0x0308#32, none, .pure)] ++
                pop8Trace 0x03d0 2 c3T2 (w8OfNat m.accIn.y)) ++
               (([(0x030a#32, none, .pure), (0x030c#32, none, .pure)] ++
                 evSetTrace 0x03f0 c3ShAddr (8#24 <<< bankSh (nextBank3 b))) ++
                (([(0x030e#32, none, .pure), (0x0310#32, none, .pure),
                   (0x0312#32, none, .pure), (0x0314#32, none, .pure)] ++
                  c3Mul2Trace c3A c3T1 c3T2 0x0318#32 m.jVal m.accIn.y) ++
                 (([(0x0318#32, none, .pure), (0x031a#32, none, .pure)] ++
                   push8Trace 0x0394 2 c3A (w8OfNat m.p2)) ++
                  (([(0x031c#32, none, .pure), (0x0320#32, none, .pure)] ++
                    evSetTrace 0x03f0 c3ShAddr (32#24 <<< bankSh (nextBank3 b))) ++
                   (([(0x0322#32, none, .pure), (0x0326#32, none, .pure)] ++
                     evWaitTrace 0x03e4 c3ShAddr (128#32 <<< bankSh (nextBank3 b))) ++
                    ([(0x0328#32, none, .pure)] ++
                     c3AdvSetATrace 0x03fc c3Sp (bankSh (nextBank3 b))))))))))))))) ++
        (([(0x032a#32, none, .pure), (0x032c#32, none, .pure), (0x032e#32, none, .pure)] ++
          copy8Trace 0x0440 0x0d24 c3Z3 c3Z) ++
         (([(0x0330#32, some (false, c3ZeroPAddr, 4), .pure),
            (0x0332#32, some (false, c3ZeroQAddr, 4), .pure),
            (0x0334#32, none, .pure), (0x0338#32, none, .pure),
            (0x033c#32, some (true, c3TmpAddr, 4), .pure),
            (0x033e#32, none, .pure), (0x0340#32, none, .pure),
            (0x0344#32, none, .pure), (0x0348#32, none, .pure)] ++
           cmov8Trace 0x0446 0x0d34 c3Z c3RodataR) ++
          (([(0x034a#32, some (false, c3TmpAddr, 4), .pure),
             (0x034c#32, none, .pure), (0x034e#32, none, .pure),
             (0x0352#32, none, .pure), (0x0356#32, none, .pure)] ++
            cmov8Trace 0x0446 0x0d34 c3Zsq c3RodataR) ++
           (([(0x0358#32, some (false, c3ZeroQAddr, 4), .pure),
              (0x035a#32, none, .pure), (0x035c#32, none, .pure), (0x035e#32, none, .pure)] ++
             cmov8Trace 0x0446 0x0d34 c3Z c3ZOrig) ++
            (([(0x0360#32, some (false, c3ZeroQAddr, 4), .pure),
               (0x0362#32, none, .pure), (0x0364#32, none, .pure), (0x0366#32, none, .pure)] ++
              cmov8Trace 0x0446 0x0d34 c3Zsq c3ZsqOrig) ++
             [(0x0368#32, some (false, c3RaAddr, 4), .pure), (0x036a#32, none, .pure)]))))))) := by
    unfold c3MaddTrace; dsimp only [zqW, zpW]
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
  rw [htr]
  refine (c3_madd_part1_exec m ra hzsqLt rfl him hnt hnp hpc hsp hra hz hzsq).trans
    (coreObsIoExec_pointwise fun _ _
      ⟨him1, hnt1, hnp1, hpc1, hsp1, hra1, hzq1, hzp1, hzo1, hzsqo1, hz1, hzsq1, hpr1⟩ => ?_)
  refine (c3_madd_part2_exec b m (ecdh4Mul_lt _ _) (ecdh4Dbl_lt _) (ecdh4Mul_lt _ _) (ecdh4Sqr_lt _)
    rfl rfl him1 hnt1 hnp1 hpc1 hsp1 ((hpr1 920 (by decide +kernel) (.inl rfl)).trans hsh)
    hz1 hzsq1).trans
    (coreObsIoExec_pointwise fun _ _ ⟨him2, hnt2, hnp2, hpc2, hsp2, hsh2, hz3_2, hzsq2, hpr2⟩ => ?_)
  refine (c3_madd_part3_exec (nextBank3 b) m hxLt (ecdh4Sqr_lt _) (ecdh4Mul_lt _ _)
    (ecdh4Mul_lt _ _) hyLt (ecdh4Mul_lt _ _) rfl rfl him2 hnt2 hnp2 hpc2 hsp2 hsh2).trans
    (coreObsIoExec_pointwise fun _ im₃ ⟨him3, hnt3, hnp3, hpc3, hsp3, hsh3, hpr3⟩ => ?_)
  have hra3 := (hpr3 923 (by decide +kernel) (by decide +kernel)).trans
    ((hpr2 923 (by decide +kernel) (by decide +kernel)).trans hra1)
  have hzq3 := (hpr3 925 (by decide +kernel) (by decide +kernel)).trans
    ((hpr2 925 (by decide +kernel) (by decide +kernel)).trans hzq1)
  have hzp3 := (hpr3 926 (by decide +kernel) (by decide +kernel)).trans
    ((hpr2 926 (by decide +kernel) (by decide +kernel)).trans hzp1)
  have hzo3 : (imemReadFe8 im₃ c3ZOrig).val = m.accIn.z := by
    rw [c3_readFe8_of_range (p := c3ZOrig) (by decide +kernel) (by decide +kernel) (fun j hj =>
      (hpr3 (c3ZOrig.toNat / 4 + j) (by change 928 + j < 1024; omega)
        (by change _ ∨ _ ∨ (925 ≤ 928 + j ∧ 928 + j < 992); omega)).trans
      (hpr2 (c3ZOrig.toNat / 4 + j) (by change 928 + j < 1024; omega)
        (by change _ ∨ _ ∨ _ ∨ _ ∨ (928 ≤ 928 + j ∧ 928 + j < 944); omega))), hzo1]
  have hzsqo3 : (imemReadFe8 im₃ c3ZsqOrig).val = m.accIn.zsq := by
    rw [c3_readFe8_of_range (p := c3ZsqOrig) (by decide +kernel) (by decide +kernel) (fun j hj =>
      (hpr3 (c3ZsqOrig.toNat / 4 + j) (by change 936 + j < 1024; omega)
        (by change _ ∨ _ ∨ (925 ≤ 936 + j ∧ 936 + j < 992); omega)).trans
      (hpr2 (c3ZsqOrig.toNat / 4 + j) (by change 936 + j < 1024; omega)
        (by change _ ∨ _ ∨ _ ∨ _ ∨ (928 ≤ 936 + j ∧ 936 + j < 944); omega))), hzsqo1]
  have hz3_3 : (imemReadFe8 im₃ c3Z3).val = m.z3 := by
    rw [c3_readFe8_of_range (p := c3Z3) (by decide +kernel) (by decide +kernel) (fun j hj =>
      hpr3 (c3Z3.toNat / 4 + j) (by change 944 + j < 1024; omega)
        (by change _ ∨ _ ∨ (925 ≤ 944 + j ∧ 944 + j < 992); omega)), hz3_2]
  have hzsq3 : (imemReadFe8 im₃ c3Zsq).val = m.zsqOut := by
    rw [c3_readFe8_of_range (p := c3Zsq) (by decide +kernel) (by decide +kernel) (fun j hj =>
      hpr3 (c3Zsq.toNat / 4 + j) (by change 984 + j < 1024; omega)
        (by change _ ∨ _ ∨ (925 ≤ 984 + j ∧ 984 + j < 992); omega)), hzsq2]
  have hzOutEq : m.accOut.z =
      if m.zeroQ then m.accIn.z else if m.zeroP && !m.zeroQ then ecdh4R else m.z3 := by
    have hq : ∀ (z1 z2 : Bool) (a b c : Ecdh4Acc),
        (if z1 then a else if z2 && !z1 then b else c).z =
          if z1 then a.z else if z2 && !z1 then b.z else c.z := fun z1 z2 _ _ _ => by
      cases z1 <;> cases z2 <;> rfl
    exact hq zeroQ (decide (ecdh4Freeze acc.z = 0)) acc _ _
  have hzsqOutEq : m.accOut.zsq =
      if m.zeroQ then m.accIn.zsq else if m.zeroP && !m.zeroQ then ecdh4R else m.zsqOut := by
    have hq : ∀ (z1 z2 : Bool) (a b c : Ecdh4Acc),
        (if z1 then a else if z2 && !z1 then b else c).zsq =
          if z1 then a.zsq else if z2 && !z1 then b.zsq else c.zsq := fun z1 z2 _ _ _ => by
      cases z1 <;> cases z2 <;> rfl
    exact hq zeroQ (decide (ecdh4Freeze acc.z = 0)) acc _ _
  have hnb2 : nextBank3 (nextBank3 b) = next2Bank3 b := by
    rcases fin3_cases b with rfl | rfl | rfl <;> rfl
  rw [hnb2] at hsh3
  refine (c3_madd_part4_exec m ra hzOutEq hzsqOutEq him3 hnt3 hnp3 hpc3 hsp3 hra3 hzq3 hzp3
    hzo3 hzsqo3 hz3_3 hzsq3).conseq (fun _ _ h => h)
    fun _ _ ⟨him', hnt', hnp', hpc', hsp', hz', hzsq', hpr4⟩ =>
    ⟨him', hnt', hnp', hpc', hsp',
     (hpr4 920 (by decide +kernel) (by decide +kernel)).trans hsh3,
     (hpr4 921 (by decide +kernel) (by decide +kernel)).trans
       ((hpr3 921 (by decide +kernel) (by decide +kernel)).trans
       ((hpr2 921 (by decide +kernel) (by decide +kernel)).trans
         (hpr1 921 (by decide +kernel) (by decide +kernel)))),
     (hpr4 925 (by decide +kernel) (by decide +kernel)).trans hzq3,
     (hpr4 926 (by decide +kernel) (by decide +kernel)).trans hzp3,
     by rw [c3_readFe8_of_range (p := c3ZOrig) (by decide +kernel) (by decide +kernel) (fun j hj =>
       hpr4 (c3ZOrig.toNat / 4 + j) (by change 928 + j < 1024; omega)
         (by change _ ∨ _ ∨ _ ∨ _ ∨ (928 ≤ 928 + j ∧ 928 + j < 952); omega)), hzo3]; rfl,
     by rw [c3_readFe8_of_range (p := c3ZsqOrig) (by decide +kernel)
       (by decide +kernel) (fun j hj =>
       hpr4 (c3ZsqOrig.toNat / 4 + j) (by change 936 + j < 1024; omega)
         (by change _ ∨ _ ∨ _ ∨ _ ∨ (928 ≤ 936 + j ∧ 936 + j < 952); omega)), hzsqo3]; rfl,
     by rw [c3_readFe8_of_range (p := c3Z3) (by decide +kernel) (by decide +kernel) (fun j hj =>
       hpr4 (c3Z3.toNat / 4 + j) (by change 944 + j < 1024; omega)
         (by change _ ∨ _ ∨ _ ∨ _ ∨ (928 ≤ 944 + j ∧ 944 + j < 952); omega)), hz3_3],
     hz', hzsq'⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio
