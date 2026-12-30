/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.Core3CallKit

/-!
# Core 3 `run_sg_c3`, `calc_A_pre_c3`, `do_dbl_n_c3` (`Ecdh4Bio.Core3Dbl`)

Proves:
- `c3_run_sg_exec` (`0x01c4..0x01d6`, tail-calling `syncAllC3`)
- `c3_calc_A_pre_exec` (`0x01d8..0x01fc`)
- `c3_do_dbl4_exec` & `c3_do_dbl1_exec` (`0x0200..0x0290`)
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

/-! ## 1. Decode & Branch Cert Extractors -/

private theorem c3_aux_parts :
    decodeSLBlock4 3 0x01c4 3 = some c3B_01c4 ∧
    decodeSLBlock4 3 0x01cc 1 = some c3B_01cc ∧
    decodeSLBlock4 3 0x01d0 1 = some c3B_01d0 ∧
    decodeSLBlock4 3 0x01d4 1 = some c3B_01d4 ∧
    decodeSLBlock4 3 0x01d8 4 = some c3B_01d8 ∧
    decodeSLBlock4 3 0x01e2 3 = some c3B_01e2 ∧
    decodeSLBlock4 3 0x01ea 3 = some c3B_01ea ∧
    decodeSLBlock4 3 0x01f2 3 = some c3B_01f2 ∧
    decodeSLBlock4 3 0x01fa 1 = some c3B_01fa ∧
    checkJalAt 3 0x01ca .ra 1214 2 = true ∧
    checkJalAt 3 0x01ce .ra 414 2 = true ∧
    checkJalAt 3 0x01d2 .ra 490 2 = true ∧
    checkJalAt 3 0x01d6 .x0 598 2 = true ∧
    checkJalAt 3 0x01e0 .ra 804 2 = true ∧
    checkJalAt 3 0x01e8 .ra 992 2 = true ∧
    checkJalAt 3 0x01f0 .ra 788 2 = true ∧
    checkJalAt 3 0x01f8 .ra 780 2 = true ∧
    checkRetAt 3 0x01fc 2 = true := by
  have h := c3_cert_aux
  simp only [c3Chk_aux, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, _⟩,
    h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩

private theorem c3_dbl0_parts :
    decodeSLBlock4 3 0x0200 3 = some c3B_0200 ∧
    decodeSLBlock4 3 0x0208 1 = some c3B_0208 ∧
    decodeSLBlock4 3 0x020e 3 = some c3B_020e ∧
    decodeSLBlock4 3 0x0218 1 = some c3B_0218 ∧
    decodeSLBlock4 3 0x021e 3 = some c3B_021e ∧
    decodeSLBlock4 3 0x0228 1 = some c3B_0228 ∧
    decodeSLBlock4 3 0x022c 1 = some c3B_022c ∧
    decodeSLBlock4 3 0x0230 1 = some c3B_0230 ∧
    decodeSLBlock4 3 0x0234 1 = some c3B_0234 ∧
    decodeSLBlock4 3 0x0238 2 = some c3B_0238 ∧
    decodeSLBlock4 3 0x023e 1 = some c3B_023e ∧
    decodeSLBlock4 3 0x0242 1 = some c3B_0242 ∧
    decodeSLBlock4 3 0x0246 1 = some c3B_0246 ∧
    decodeSLBlock4 3 0x024a 1 = some c3B_024a ∧
    decodeSLBlock4 3 0x024e 3 = some c3B_024e ∧
    decodeSLBlock4 3 0x0258 1 = some c3B_0258 ∧
    decodeSLBlock4 3 0x025e 3 = some c3B_025e ∧
    decodeSLBlock4 3 0x026a 1 = some c3B_026a ∧
    decodeSLBlock4 3 0x0270 1 = some c3B_0270 ∧
    decodeSLBlock4 3 0x0276 1 = some c3B_0276 ∧
    decodeSLBlock4 3 0x027c 1 = some c3B_027c ∧
    decodeSLBlock4 3 0x0280 1 = some c3B_0280 ∧
    decodeSLBlock4 3 0x0284 1 = some c3B_0284 ∧
    decodeSLBlock4 3 0x028a 1 = some c3B_028a ∧
    decodeSLBlock4 3 0x028e 1 = some c3B_028e := by
  have h := c3_cert_dbl0
  simp only [c3Chk_dbl0, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩,
    h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩, h21⟩, h22⟩, h23⟩, h24⟩, h25⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    h20, h21, h22, h23, h24, h25⟩

private theorem c3_dbl1_parts :
    checkJalAt 3 0x0206 .ra 458 2 = true ∧
    checkJalAt 3 0x020a .ra 434 2 = true ∧
    checkJalAt 3 0x020c .ra (-52) 2 = true ∧
    checkJalAt 3 0x0214 .ra 2412 4 = true ∧
    checkJalAt 3 0x021a .ra 358 2 = true ∧
    checkJalAt 3 0x021c .ra 480 2 = true ∧
    checkJalAt 3 0x0224 .ra 2396 4 = true ∧
    checkJalAt 3 0x022a .ra 382 2 = true ∧
    checkJalAt 3 0x022e .ra 450 2 = true ∧
    checkJalAt 3 0x0232 .ra 414 2 = true ∧
    checkJalAt 3 0x0236 .ra 442 2 = true ∧
    checkJalAt 3 0x023c .ra 1748 2 = true ∧
    checkJalAt 3 0x0240 .ra 400 2 = true ∧
    checkJalAt 3 0x0244 .ra 356 2 = true ∧
    checkJalAt 3 0x0248 .ra 424 2 = true ∧
    checkJalAt 3 0x024c .ra 388 2 = true ∧
    checkBranchAt 3 0x0254 0 .a3 .x0 22 2 = true ∧
    checkJalAt 3 0x0256 .ra (-126) 2 = true ∧
    checkJalAt 3 0x025c .ra 392 2 = true ∧
    checkJalAt 3 0x0264 .ra 2332 4 = true ∧
    checkJalAt 3 0x0268 .x0 8 2 = true ∧
    checkJalAt 3 0x026e .ra 374 2 = true ∧
    checkJalAt 3 0x0274 .ra 380 2 = true ∧
    checkJalAt 3 0x027a .ra 362 2 = true := by
  have h := c3_cert_dbl1
  simp only [c3Chk_dbl1, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩,
    h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩, h21⟩, h22⟩, h23⟩, h24⟩, h25⟩
  exact ⟨h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    h20, h21, h22, h23, h24, h25⟩

private theorem c3_dbl2_parts :
    checkBranchAt 3 0x027e 0 .a3 .x0 10 2 = true ∧
    checkJalAt 3 0x0282 .ra 334 2 = true ∧
    checkJalAt 3 0x0286 .ra 250 2 = true ∧
    checkJalAt 3 0x0288 .ra 372 2 = true ∧
    checkBranchAt 3 0x028c 1 .a3 .x0 (-110) 2 = true ∧
    checkRetAt 3 0x0290 2 = true := by
  have h := c3_cert_dbl2
  simp only [c3Chk_dbl2, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-! ## 2. Closed Helpers & Reusable Block+Call Combinators -/

private theorem bv32_neg1_i64 : BitVec.setWidth 32 (-1 : Int64).toBitVec = 0xffffffff#32 := by
  decide +kernel
private theorem bv32_neg52_i64 :
    (0x020c#32 + BitVec.setWidth 32 (-52 : Int64).toBitVec) &&& ~~~1#32 = 0x01d8#32 := by
  decide +kernel
private theorem bv32_neg126_i64 :
    (0x0256#32 + BitVec.setWidth 32 (-126 : Int64).toBitVec) &&& ~~~1#32 = 0x01d8#32 := by
  decide +kernel
private theorem bv32_neg110_i64 :
    (0x028c#32 + BitVec.setWidth 32 (-110 : Int64).toBitVec) &&& ~~~1#32 = 0x021e#32 := by
  decide +kernel

private theorem dbl_pop8 {pc subPc : Nat} {fid : FifoId} {off ofs : Int64} {ptr : BitVec 32}
    (hdec : decodeSLBlock4 3 pc 1 = some [(pc, .imm .addi .a0 .sp off, 2)])
    (hcert : Pop8Cert 3 fid subPc) (hjal : checkJalAt 3 (pc + 2) .ra ofs 2 = true)
    (htgt : (BitVec.ofNat 32 (pc + 2) + ofs.toBitVec.setWidth 32) &&& ~~~1#32 =
      BitVec.ofNat 32 subPc)
    (hret : (BitVec.ofNat 32 (pc + 2) + 2#32) &&& ~~~1#32 = BitVec.ofNat 32 (pc + 4))
    (hoff : c3Sp + BitVec.setWidth 32 off.toBitVec = ptr)
    (x : Nat) (hxLt : x < 2 ^ 256)
    (hstk : isCoreStackAddr 3 ptr ∧ ptr.toNat + 32 ≤ 0x1000) (hlo : 900 ≤ ptr.toNat / 4)
    {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 3)) (hnt : c₀.trapped = false)
    (hnp : c₀.pendingWb = none) (hpc : c₀.pc = BitVec.ofNat 32 pc)
    (hsp : c₀.regs.get .sp = c3Sp) :
    CoreObsIoExec 3
      ((BitVec.ofNat 32 pc, none, .pure) :: (BitVec.ofNat 32 (pc + 2), none, .pure) ::
        pop8Trace subPc fid ptr (w8OfNat x))
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 3) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = BitVec.ofNat 32 (pc + 4) ∧ c'.regs.get .sp = c3Sp ∧
        (imemReadFe8 im' ptr).val = x ∧
        imemAgreeOutside im₀ im' (ptr.toNat / 4) (ptr.toNat / 4 + 8)) := by
  let r₀ := SRegs.ofCore c₀
  have hc0 : r₀.toCore (BitVec.ofNat 32 pc) = c₀ := by rw [← hpc]; exact SRegs.toCore_ofCore hnt hnp
  have hsp0 : r₀.sp = c3Sp := hsp
  have hb := (coreObsIoExec_of_slBlock4S hdec r₀ im₀ []
    (coreImemLoaded_of_imemMatchesImage 3 him) ⟨trivial, trivial⟩).1
  dsimp only [evalSLBlock4S, execMini4S, slBlockEndPc, evalImmOp4, SRegs.get, SRegs.set] at hb
  rw [hsp0, hoff] at hb
  refine (hb.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc0.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨hc1, hi1⟩ => ?_)
  subst hc1; rw [hi1]
  refine (c3_call_pop8 hcert hjal htgt hret (ptr := ptr) (ws := w8OfNat x)
    him rfl rfl rfl rfl rfl (w8_len x) hstk hlo).conseq (fun _ _ h => h)
    fun c' im' ⟨him', hnt', hnp', hpc', hsp', hw', hag'⟩ =>
      ⟨him', hnt', hnp', hpc', hsp', c3_readFe8_of_words hw' hxLt, hag'⟩

private theorem dbl_push8 {pc subPc : Nat} {fid : FifoId} {off ofs : Int64} {ptr : BitVec 32}
    (hdec : decodeSLBlock4 3 pc 1 = some [(pc, .imm .addi .a0 .sp off, 2)])
    (hcert : Push8Cert 3 fid subPc) (hjal : checkJalAt 3 (pc + 2) .ra ofs 2 = true)
    (htgt : (BitVec.ofNat 32 (pc + 2) + ofs.toBitVec.setWidth 32) &&& ~~~1#32 =
      BitVec.ofNat 32 subPc)
    (hret : (BitVec.ofNat 32 (pc + 2) + 2#32) &&& ~~~1#32 = BitVec.ofNat 32 (pc + 4))
    (hoff : c3Sp + BitVec.setWidth 32 off.toBitVec = ptr)
    (x : Nat) (hxLt : x < 2 ^ 256)
    (hstk : isCoreStackAddr 3 ptr ∧ ptr.toNat + 32 ≤ 0x1000)
    {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 3)) (hnt : c₀.trapped = false)
    (hnp : c₀.pendingWb = none) (hpc : c₀.pc = BitVec.ofNat 32 pc)
    (hsp : c₀.regs.get .sp = c3Sp) (hx : (imemReadFe8 im₀ ptr).val = x) :
    CoreObsIoExec 3
      ((BitVec.ofNat 32 pc, none, .pure) :: (BitVec.ofNat 32 (pc + 2), none, .pure) ::
        push8Trace subPc fid ptr (w8OfNat x))
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        im' = im₀ ∧ ImemMatchesImage im' (imgOfCore 3) ∧ c'.trapped = false ∧
        c'.pendingWb = none ∧ c'.pc = BitVec.ofNat 32 (pc + 4) ∧ c'.regs.get .sp = c3Sp) := by
  let r₀ := SRegs.ofCore c₀
  have hc0 : r₀.toCore (BitVec.ofNat 32 pc) = c₀ := by rw [← hpc]; exact SRegs.toCore_ofCore hnt hnp
  have hsp0 : r₀.sp = c3Sp := hsp
  have hb := (coreObsIoExec_of_slBlock4S hdec r₀ im₀ []
    (coreImemLoaded_of_imemMatchesImage 3 him) ⟨trivial, trivial⟩).1
  dsimp only [evalSLBlock4S, execMini4S, slBlockEndPc, evalImmOp4, SRegs.get, SRegs.set] at hb
  rw [hsp0, hoff] at hb
  refine (hb.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc0.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨hc1, hi1⟩ => ?_)
  subst hc1; rw [hi1]
  have hw : imemReadWords im₀ ptr 8 = w8OfNat x := by
    rw [← imemReadFe8_toList, fe8_eq_of_val_eq (hx.trans (fe8OfNat_val x hxLt).symm),
      fe8OfNat_toList]
  exact c3_call_push8 hcert hjal htgt hret (ptr := ptr) him rfl rfl rfl rfl rfl hw
    ⟨c3_local_of_stack hstk.1, hstk.2⟩

private theorem dbl_evSet {pc len : Nat} {imm ofs : Int64}
    (hdec : decodeSLBlock4 3 pc 1 = some [(pc, .imm .addi .a3 .x0 imm, len)])
    (hjal : checkJalAt 3 (pc + len) .ra ofs 2 = true)
    (htgt : (BitVec.ofNat 32 (pc + len) + ofs.toBitVec.setWidth 32) &&& ~~~1#32 = 0x03f0#32)
    (hret : (BitVec.ofNat 32 (pc + len) + 2#32) &&& ~~~1#32 = BitVec.ofNat 32 (pc + len + 2))
    (m32 : BitVec 32) (m24 : BitVec 24) (b : Fin 3)
    (himm : 0#32 + BitVec.setWidth 32 imm.toBitVec = m32)
    (hmask : BitVec.setWidth 24 (m32 <<< bankSh b) = m24 <<< bankSh b)
    {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 3)) (hnt : c₀.trapped = false)
    (hnp : c₀.pendingWb = none) (hpc : c₀.pc = BitVec.ofNat 32 pc)
    (hsp : c₀.regs.get .sp = c3Sp)
    (hsh : im₀.readWord (BitVec.ofNat 10 920) = BitVec.ofNat 32 (bankSh b)) :
    CoreObsIoExec 3
      ((BitVec.ofNat 32 pc, none, .pure) :: (BitVec.ofNat 32 (pc + len), none, .pure) ::
        evSetTrace 0x03f0 c3ShAddr (m24 <<< bankSh b))
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        im' = im₀ ∧ ImemMatchesImage im' (imgOfCore 3) ∧ c'.trapped = false ∧
        c'.pendingWb = none ∧ c'.pc = BitVec.ofNat 32 (pc + len + 2) ∧ c'.regs.get .sp = c3Sp) := by
  let r₀ := SRegs.ofCore c₀
  have hc0 : r₀.toCore (BitVec.ofNat 32 pc) = c₀ := by rw [← hpc]; exact SRegs.toCore_ofCore hnt hnp
  have hb := (coreObsIoExec_of_slBlock4S hdec r₀ im₀ []
    (coreImemLoaded_of_imemMatchesImage 3 him) ⟨trivial, trivial⟩).1
  dsimp only [evalSLBlock4S, execMini4S, slBlockEndPc, evalImmOp4, SRegs.get, SRegs.set] at hb
  rw [himm] at hb
  refine (hb.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc0.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨hc1, hi1⟩ => ?_)
  subst hc1; rw [hi1]
  exact c3_call_evSet hjal htgt hret m32 m24 b hmask him rfl rfl rfl (by exact hsp) rfl hsh

private theorem dbl_evWait {pc len : Nat} {imm ofs : Int64}
    (hdec : decodeSLBlock4 3 pc 1 = some [(pc, .imm .addi .a3 .x0 imm, len)])
    (hjal : checkJalAt 3 (pc + len) .ra ofs 2 = true)
    (htgt : (BitVec.ofNat 32 (pc + len) + ofs.toBitVec.setWidth 32) &&& ~~~1#32 = 0x03e4#32)
    (hret : (BitVec.ofNat 32 (pc + len) + 2#32) &&& ~~~1#32 = BitVec.ofNat 32 (pc + len + 2))
    (m32 : BitVec 32) (b : Fin 3)
    (himm : 0#32 + BitVec.setWidth 32 imm.toBitVec = m32)
    (hnz : m32 <<< bankSh b ≠ 0#32)
    {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 3)) (hnt : c₀.trapped = false)
    (hnp : c₀.pendingWb = none) (hpc : c₀.pc = BitVec.ofNat 32 pc)
    (hsp : c₀.regs.get .sp = c3Sp)
    (hsh : im₀.readWord (BitVec.ofNat 10 920) = BitVec.ofNat 32 (bankSh b)) :
    CoreObsIoExec 3
      ((BitVec.ofNat 32 pc, none, .pure) :: (BitVec.ofNat 32 (pc + len), none, .pure) ::
        evWaitTrace 0x03e4 c3ShAddr (m32 <<< bankSh b))
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        im' = im₀ ∧ ImemMatchesImage im' (imgOfCore 3) ∧ c'.trapped = false ∧
        c'.pendingWb = none ∧ c'.pc = BitVec.ofNat 32 (pc + len + 2) ∧ c'.regs.get .sp = c3Sp) := by
  let r₀ := SRegs.ofCore c₀
  have hc0 : r₀.toCore (BitVec.ofNat 32 pc) = c₀ := by rw [← hpc]; exact SRegs.toCore_ofCore hnt hnp
  have hb := (coreObsIoExec_of_slBlock4S hdec r₀ im₀ []
    (coreImemLoaded_of_imemMatchesImage 3 him) ⟨trivial, trivial⟩).1
  dsimp only [evalSLBlock4S, execMini4S, slBlockEndPc, evalImmOp4, SRegs.get, SRegs.set] at hb
  rw [himm] at hb
  refine (hb.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc0.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨hc1, hi1⟩ => ?_)
  subst hc1; rw [hi1]
  exact c3_call_evWait hjal htgt hret m32 b hnz him rfl rfl rfl (by exact hsp) rfl hsh

private theorem dbl_feMul2 {pc : Nat} {o0 o1 o2 ofs : Int64} {outPtr aPtr bPtr : BitVec 32}
    (hdec : decodeSLBlock4 3 pc 3 = some
      [(pc, .imm .addi .a0 .sp o0, 2), (pc + 2, .imm .addi .a1 .sp o1, 2),
       (pc + 4, .imm .addi .a2 .sp o2, 2)])
    (hjal : checkJalAt 3 (pc + 6) .ra ofs 4 = true)
    (htgt : (BitVec.ofNat 32 (pc + 6) + ofs.toBitVec.setWidth 32) &&& ~~~1#32 = 0x0b80#32)
    (hret : (BitVec.ofNat 32 (pc + 6) + 4#32) &&& ~~~1#32 = BitVec.ofNat 32 (pc + 10))
    (ho0 : c3Sp + BitVec.setWidth 32 o0.toBitVec = outPtr)
    (ho1 : c3Sp + BitVec.setWidth 32 o1.toBitVec = aPtr)
    (ho2 : c3Sp + BitVec.setWidth 32 o2.toBitVec = bPtr)
    {a b : Nat} {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 3)) (hnt : c₀.trapped = false)
    (hnp : c₀.pendingWb = none) (hpc : c₀.pc = BitVec.ofNat 32 pc)
    (hsp : c₀.regs.get .sp = c3Sp)
    (ha : (imemReadFe8 im₀ aPtr).val = a) (hb : (imemReadFe8 im₀ bPtr).val = b)
    (hout : isCoreStackAddr 3 outPtr ∧ outPtr.toNat + 32 ≤ 0x1000) (hlo : 900 ≤ outPtr.toNat / 4)
    (haLoc : isLocalWordAddr aPtr ∧ aPtr.toNat + 32 ≤ 0x1000)
    (hbLoc : isLocalWordAddr bPtr ∧ bPtr.toNat + 32 ≤ 0x1000)
    (hd1 : aPtr.toNat / 4 + 8 ≤ 900 ∨ 920 ≤ aPtr.toNat / 4)
    (hd2 : bPtr.toNat / 4 + 8 ≤ 900 ∨ 920 ≤ bPtr.toNat / 4) :
    CoreObsIoExec 3
      ((BitVec.ofNat 32 pc, none, .pure) :: (BitVec.ofNat 32 (pc + 2), none, .pure) ::
       (BitVec.ofNat 32 (pc + 4), none, .pure) :: (BitVec.ofNat 32 (pc + 6), none, .pure) ::
        c3Mul2Trace outPtr aPtr bPtr (BitVec.ofNat 32 (pc + 10)) a b)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 3) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = BitVec.ofNat 32 (pc + 10) ∧ c'.regs.get .sp = c3Sp ∧
        (imemReadFe8 im' outPtr).val = ecdh4Mul a b ∧
        ∀ w : Nat, w < 1024 → (w < 900 ∨ 920 ≤ w) →
          (w < outPtr.toNat / 4 ∨ outPtr.toNat / 4 + 8 ≤ w) →
          im'.readWord (BitVec.ofNat 10 w) = im₀.readWord (BitVec.ofNat 10 w)) := by
  let r₀ := SRegs.ofCore c₀
  have hc0 : r₀.toCore (BitVec.ofNat 32 pc) = c₀ := by rw [← hpc]; exact SRegs.toCore_ofCore hnt hnp
  have hsp0 : r₀.sp = c3Sp := hsp
  have hb0 := (coreObsIoExec_of_slBlock4S hdec r₀ im₀ []
    (coreImemLoaded_of_imemMatchesImage 3 him) ⟨trivial, trivial, trivial, trivial⟩).1
  dsimp only [evalSLBlock4S, execMini4S, slBlockEndPc, evalImmOp4, SRegs.get, SRegs.set] at hb0
  have hpc6 : pc + 2 + 2 + 2 = pc + 6 := by omega
  have hpc10 : pc + 6 + 4 = pc + 10 := by omega
  rw [hsp0, ho0, ho1, ho2, hpc6] at hb0
  have hcall := c3_call_feMul2 hjal htgt hret (outPtr := outPtr) (aPtr := aPtr) (bPtr := bPtr)
    (c₀ := { r₀ with sp := c3Sp, a0 := outPtr, a1 := aPtr, a2 := bPtr }.toCore
      (BitVec.ofNat 32 (pc + 6)))
    him rfl rfl rfl rfl rfl rfl rfl ha hb hout hlo haLoc hbLoc hd1 hd2
  rw [hpc10] at hcall
  generalize c3Mul2Trace outPtr aPtr bPtr (BitVec.ofNat 32 (pc + 10)) a b = trM at hcall ⊢
  refine (hb0.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc0.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨hc1, hi1⟩ => ?_)
  subst hc1; rw [hi1]; exact hcall

private theorem dbl_lw_cnt_br {pc f3 nextPc : Nat} {ofs : Int64} {taken : Bool} {v : BitVec 32}
    (hdec : decodeSLBlock4 3 pc 1 = some [(pc, .lw .a3 .sp 8, 2)])
    (hbr : checkBranchAt 3 (pc + 2) f3 .a3 .x0 ofs 2 = true)
    (htk : evalBrCond f3 v 0#32 = taken)
    (htgt : (if taken then (BitVec.ofNat 32 (pc + 2) + ofs.toBitVec.setWidth 32) &&& ~~~1#32
      else (BitVec.ofNat 32 (pc + 2) + 2#32) &&& ~~~1#32) = BitVec.ofNat 32 nextPc)
    {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 3)) (hnt : c₀.trapped = false)
    (hnp : c₀.pendingWb = none) (hpc : c₀.pc = BitVec.ofNat 32 pc)
    (hsp : c₀.regs.get .sp = c3Sp) (hcnt : im₀.readWord (BitVec.ofNat 10 922) = v) :
    CoreObsIoExec 3
      [(BitVec.ofNat 32 pc, some (false, c3CntAddr, 4), .pure),
       (BitVec.ofNat 32 (pc + 2), none, .pure)]
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        im' = im₀ ∧ ImemMatchesImage im' (imgOfCore 3) ∧ c'.trapped = false ∧
        c'.pendingWb = none ∧ c'.pc = BitVec.ofNat 32 nextPc ∧ c'.regs.get .sp = c3Sp) := by
  let r₀ := SRegs.ofCore c₀
  have hc0 : r₀.toCore (BitVec.ofNat 32 pc) = c₀ := by rw [← hpc]; exact SRegs.toCore_ofCore hnt hnp
  have hsp0 : r₀.sp = c3Sp := hsp
  have hb := (coreObsIoExec_of_slBlock4S hdec r₀ im₀ []
    (coreImemLoaded_of_imemMatchesImage 3 him) (by
      dsimp only [SLBlock4PreS, Mini4PreS, SRegs.get]; rw [hsp0]
      exact ⟨by unfold c3Sp isLocalWordAddr; decide +kernel, trivial⟩)).1
  dsimp only [evalSLBlock4S, execMini4S, slBlockEndPc, SRegs.get, SRegs.set] at hb
  rw [hsp0, show c3Sp + BitVec.setWidth 32 (8 : Int64).toBitVec = c3CntAddr by decide +kernel,
    show BitVec.extractLsb' 2 10 c3CntAddr = BitVec.ofNat 10 922 by decide +kernel, hcnt] at hb
  refine (hb.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc0.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨hc1, hi1⟩ => ?_)
  subst hc1; rw [hi1]
  refine (branchS_exec hbr { r₀ with sp := c3Sp, a3 := v } im₀
    (coreImemLoaded_of_imemMatchesImage 3 him) htk htgt).conseq (fun _ _ h => h)
    fun c' im' ⟨hc', hi'⟩ => ?_
  subst hc' hi'; exact ⟨rfl, him, rfl, rfl, rfl, rfl⟩

/-! ## 3. `run_sg_c3` (`0x01c4..0x01d6`) & `calc_A_pre_c3` (`0x01d8..0x01fc`) -/

/-- **Core 3 `run_sg_c3` (`0x01c4..0x01d6`)**: freezes `c3Z`, pushes `zFr` to `F0`, pops `dOut`
from `F1` into `c3Z`, and tail-calls `syncAllC3`, preserving `c3Htbl 0..5` (`928..975`). -/
theorem c3_run_sg_exec (b : Fin 3) (sg : Ecdh4SgRun) (zRaw : Nat) (ra : BitVec 32)
    (hzFrEq : sg.zFr = ecdh4Freeze zRaw) (hdOutLt : sg.dOut < 2 ^ 256)
    {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 3)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = 0x01c4#32) (hsp : c₀.regs.get .sp = c3Sp) (hra : c₀.regs.get .ra = ra)
    (hsh : im₀.readWord (BitVec.ofNat 10 920) = BitVec.ofNat 32 (bankSh b))
    (hz : (imemReadFe8 im₀ c3Z).val = zRaw) :
    CoreObsIoExec 3 (c3RunSgTrace b sg)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 3) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = (ra &&& ~~~1#32) ∧ c'.regs.get .sp = c3Sp ∧
        im'.readWord (BitVec.ofNat 10 920) = BitVec.ofNat 32 (bankSh (nextBank3 b)) ∧
        (imemReadFe8 im' c3Z).val = sg.dOut ∧
        (∀ w : Nat, w < 1024 → (928 ≤ w ∧ w < 976) →
          im'.readWord (BitVec.ofNat 10 w) = im₀.readWord (BitVec.ofNat 10 w))) := by
  unfold c3RunSgTrace
  simp only [List.flatten_cons, List.flatten_nil, List.cons_append, List.nil_append,
    List.append_nil]
  let r₀ := SRegs.ofCore c₀
  have hc0 : r₀.toCore 0x01c4#32 = c₀ := by rw [← hpc]; exact SRegs.toCore_ofCore hnt hnp
  have hsp0 : r₀.sp = c3Sp := hsp
  have hra0 : r₀.ra = ra := hra
  have hb0 := (coreObsIoExec_of_slBlock4S c3_aux_parts.1 r₀ im₀ []
    (coreImemLoaded_of_imemMatchesImage 3 him) (by
      dsimp only [SLBlock4PreS, c3B_01c4, Mini4PreS, SRegs.get]; rw [hsp0]
      exact ⟨by unfold c3Sp isCoreStackAddr coreStackBase; decide, trivial, trivial, trivial⟩)).1
  dsimp only [evalSLBlock4S, c3B_01c4, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb0
  rw [hsp0, hra0,
    show c3Sp + BitVec.setWidth 32 (12 : Int64).toBitVec = c3RaAddr by decide,
    show BitVec.extractLsb' 2 10 c3RaAddr = BitVec.ofNat 10 923 by decide,
    show c3Sp + BitVec.setWidth 32 (352 : Int64).toBitVec = c3T1 by decide,
    show c3Sp + BitVec.setWidth 32 (224 : Int64).toBitVec = c3Z by decide] at hb0
  let im1 := im₀.writeWord (BitVec.ofNat 10 923) ra
  have hag1 := c3_writeWord_agree im₀ 923 ra (by decide)
  have him1 : ImemMatchesImage im1 (imgOfCore 3) := c3_imem_preserve him hag1 (by decide)
  refine (hb0.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc0.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨hc1, him1Eq⟩ => ?_)
  subst hc1; rw [him1Eq]
  refine (c3_call_feFreeze c3_aux_parts.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide)
    (outPtr := c3T1) (xPtr := c3Z) him1 rfl rfl rfl rfl rfl rfl c3_stack_t1 (by decide)
    c3_stack_z).trans
    (coreObsIoExec_pointwise fun c₂ im₂ ⟨him2, hnt2, hnp2, hpc2, hsp2, hfr2, hag2⟩ => ?_)
  rw [c3_readFe8_of_agree hag1 (by decide) (by decide) (.inr (by decide)), hz, ← hzFrEq] at hfr2
  refine (dbl_push8 c3_aux_parts.2.1 c3_push8_f0_cert c3_aux_parts.2.2.2.2.2.2.2.2.2.2.1
    (by decide) (by decide) (by decide) sg.zFr (hzFrEq ▸ ecdh4Freeze_lt_pow _) c3_stack_t1
    him2 hnt2 hnp2 hpc2 hsp2 hfr2).trans
    (coreObsIoExec_pointwise fun c₄ im₄ ⟨him4Eq, _, hnt4, hnp4, hpc4, hsp4⟩ => ?_)
  rw [him4Eq]
  refine (dbl_pop8 c3_aux_parts.2.2.1 c3_pop8_f1_cert c3_aux_parts.2.2.2.2.2.2.2.2.2.2.2.1
    (by decide) (by decide) (by decide) sg.dOut hdOutLt c3_stack_z (by decide)
    him2 hnt4 hnp4 hpc4 hsp4).trans
    (coreObsIoExec_pointwise fun c₆ im₆ ⟨him6, hnt6, hnp6, hpc6, hsp6, hd6, hag6⟩ => ?_)
  have hra6 : im₆.readWord (BitVec.ofNat 10 923) = ra := by
    rw [hag6 923 (by decide) (.inl (by decide)), hag2 923 (by decide) (.inl (by decide))]
    exact WordMem.readWord_writeWord_same ..
  let r₆ := SRegs.ofCore c₆
  have hc6 : r₆.toCore 0x01d4#32 = c₆ := by rw [← hpc6]; exact SRegs.toCore_ofCore hnt6 hnp6
  have hsp6' : r₆.sp = c3Sp := hsp6
  have hb6 := (coreObsIoExec_of_slBlock4S c3_aux_parts.2.2.2.1 r₆ im₆ []
    (coreImemLoaded_of_imemMatchesImage 3 him6) (by
      dsimp only [SLBlock4PreS, c3B_01d4, Mini4PreS, SRegs.get]; rw [hsp6']
      exact ⟨by unfold c3Sp isLocalWordAddr; decide, trivial⟩)).1
  dsimp only [evalSLBlock4S, c3B_01d4, execMini4S, slBlockEndPc, SRegs.get, SRegs.set] at hb6
  rw [hsp6', show c3Sp + BitVec.setWidth 32 (12 : Int64).toBitVec = c3RaAddr by decide,
    show BitVec.extractLsb' 2 10 c3RaAddr = BitVec.ofNat 10 923 by decide, hra6] at hb6
  refine (hb6.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc6.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₇ im₇ ⟨hc7, him7⟩ => ?_)
  subst hc7; rw [him7]
  refine (jal0S_exec c3_aux_parts.2.2.2.2.2.2.2.2.2.2.2.2.1 { r₆ with sp := c3Sp, ra := ra } im₆
    (coreImemLoaded_of_imemMatchesImage 3 him6) (tgtPc := 0x042c) (by decide)).trans
    (coreObsIoExec_pointwise fun c₈ im₈ ⟨hc8, him8⟩ => ?_)
  subst hc8; rw [him8]
  have hsh6 : im₆.readWord (BitVec.ofNat 10 920) = BitVec.ofNat 32 (bankSh b) := by
    rw [hag6 920 (by decide) (.inl (by decide)), hag2 920 (by decide) (.inl (by decide)),
      hag1 920 (by decide) (.inl (by decide)), hsh]
  refine (c3_syncAll_exact b ra him6 rfl rfl rfl rfl rfl hsh6).conseq (fun _ _ h => h)
    fun c' im' ⟨him', hnt', hnp', hpc', hsp', hsh', hag'⟩ => ?_
  refine ⟨him', hnt', hnp', hpc', hsp', hsh', ?_, fun w hw h => ?_⟩
  · rw [c3_readFe8_of_range (p := c3Z) (by decide) (by decide) (fun j hj =>
      hag' (c3Z.toNat / 4 + j) (by change 976 + j < 1024; omega)
        (by change 976 + j ≠ 920; omega) (by change 976 + j ≠ 924; omega)), hd6]
  · exact (hag' w hw (by omega) (by omega)).trans
      ((hag6 w hw (by change w < 976 ∨ 984 ≤ w; omega)).trans
      ((hag2 w hw (by change w < 1008 ∨ 1016 ≤ w; omega)).trans (hag1 w hw (by omega))))

/-- **Core 3 `calc_A_pre_c3` (`0x01d8..0x01fc`)**: given `c3T1 = x` and `c3Zsq = zsq`, computes
`c3A = (calcAPre x zsq).1` and `c3T1 = (calcAPre x zsq).2`. -/
theorem c3_calc_A_pre_exec (x zsq : Nat) (ra : BitVec 32) {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 3)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = 0x01d8#32) (hsp : c₀.regs.get .sp = c3Sp) (hra : c₀.regs.get .ra = ra)
    (hx : (imemReadFe8 im₀ c3T1).val = x) (hzsq : (imemReadFe8 im₀ c3Zsq).val = zsq) :
    CoreObsIoExec 3 c3CalcAPreTrace
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 3) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = (ra &&& ~~~1#32) ∧ c'.regs.get .sp = c3Sp ∧
        (imemReadFe8 im' c3A).val = (calcAPre x zsq).1 ∧
        (imemReadFe8 im' c3T1).val = (calcAPre x zsq).2 ∧
        (∀ w : Nat, w < 1024 → (w < 924 ∨ (925 ≤ w ∧ w < 960) ∨ (968 ≤ w ∧ w < 1000) ∨ 1016 ≤ w) →
          im'.readWord (BitVec.ofNat 10 w) = im₀.readWord (BitVec.ofNat 10 w))) := by
  unfold c3CalcAPreTrace
  simp only [List.flatten_cons, List.flatten_nil, List.cons_append, List.nil_append,
    List.append_nil]
  let r₀ := SRegs.ofCore c₀
  have hc0 : r₀.toCore 0x01d8#32 = c₀ := by rw [← hpc]; exact SRegs.toCore_ofCore hnt hnp
  have hsp0 : r₀.sp = c3Sp := hsp
  have hra0 : r₀.ra = ra := hra
  have hb0 := (coreObsIoExec_of_slBlock4S c3_aux_parts.2.2.2.2.1 r₀ im₀ []
    (coreImemLoaded_of_imemMatchesImage 3 him) (by
      dsimp only [SLBlock4PreS, c3B_01d8, Mini4PreS, SRegs.get]; rw [hsp0]
      exact ⟨by unfold c3Sp isCoreStackAddr coreStackBase; decide, trivial, trivial, trivial,
        trivial⟩)).1
  dsimp only [evalSLBlock4S, c3B_01d8, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb0
  rw [hsp0, hra0,
    show c3Sp + BitVec.setWidth 32 (16 : Int64).toBitVec = c3Ra2Addr by decide,
    show BitVec.extractLsb' 2 10 c3Ra2Addr = BitVec.ofNat 10 924 by decide,
    show c3Sp + BitVec.setWidth 32 (320 : Int64).toBitVec = c3A by decide,
    show c3Sp + BitVec.setWidth 32 (352 : Int64).toBitVec = c3T1 by decide,
    show c3Sp + BitVec.setWidth 32 (256 : Int64).toBitVec = c3Zsq by decide] at hb0
  let im1 := im₀.writeWord (BitVec.ofNat 10 924) ra
  have hag1 := c3_writeWord_agree im₀ 924 ra (by decide)
  have him1 : ImemMatchesImage im1 (imgOfCore 3) := c3_imem_preserve him hag1 (by decide)
  refine (hb0.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc0.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨hc1, him1Eq⟩ => ?_)
  subst hc1; rw [him1Eq]
  refine (c3_call_feAdd c3_aux_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide)
    (outPtr := c3A) (xPtr := c3T1) (yPtr := c3Zsq) him1 rfl rfl rfl rfl rfl rfl rfl c3_stack_a
    (by decide) c3_stack_t1 c3_stack_zsq).trans
    (coreObsIoExec_pointwise fun c₂ im₂ ⟨him2, hnt2, hnp2, hpc2, hsp2, ha2, hag2⟩ => ?_)
  have hx1 : (imemReadFe8 im1 c3T1).val = x := by
    rw [c3_readFe8_of_agree hag1 (by decide) (by decide) (.inr (by decide)), hx]
  have hzsq1 : (imemReadFe8 im1 c3Zsq).val = zsq := by
    rw [c3_readFe8_of_agree hag1 (by decide) (by decide) (.inr (by decide)), hzsq]
  rw [hx1, hzsq1] at ha2
  let r₂ := SRegs.ofCore c₂
  have hc2 : r₂.toCore 0x01e2#32 = c₂ := by rw [← hpc2]; exact SRegs.toCore_ofCore hnt2 hnp2
  have hsp2' : r₂.sp = c3Sp := hsp2
  have hb2 := (coreObsIoExec_of_slBlock4S c3_aux_parts.2.2.2.2.2.1 r₂ im₂ []
    (coreImemLoaded_of_imemMatchesImage 3 him2) ⟨trivial, trivial, trivial, trivial⟩).1
  dsimp only [evalSLBlock4S, c3B_01e2, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb2
  rw [hsp2', show c3Sp + BitVec.setWidth 32 (352 : Int64).toBitVec = c3T1 by decide,
    show c3Sp + BitVec.setWidth 32 (256 : Int64).toBitVec = c3Zsq by decide] at hb2
  refine (hb2.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc2.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₃ im₃ ⟨hc3, him3⟩ => ?_)
  subst hc3; rw [him3]
  refine (c3_call_feSub c3_aux_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide)
    (outPtr := c3T1) (xPtr := c3T1) (yPtr := c3Zsq) him2 rfl rfl rfl rfl rfl rfl rfl c3_stack_t1
    (by decide) c3_stack_t1 c3_stack_zsq).trans
    (coreObsIoExec_pointwise fun c₄ im₄ ⟨him4, hnt4, hnp4, hpc4, hsp4, hd4, hag4⟩ => ?_)
  rw [c3_readFe8_of_agree hag2 (by decide) (by decide) (.inr (by decide)), hx1,
    c3_readFe8_of_agree hag2 (by decide) (by decide) (.inl (by decide)), hzsq1] at hd4
  let r₄ := SRegs.ofCore c₄
  have hc4 : r₄.toCore 0x01ea#32 = c₄ := by rw [← hpc4]; exact SRegs.toCore_ofCore hnt4 hnp4
  have hsp4' : r₄.sp = c3Sp := hsp4
  have hb4 := (coreObsIoExec_of_slBlock4S c3_aux_parts.2.2.2.2.2.2.1 r₄ im₄ []
    (coreImemLoaded_of_imemMatchesImage 3 him4) ⟨trivial, trivial, trivial, trivial⟩).1
  dsimp only [evalSLBlock4S, c3B_01ea, execMini4S, slBlockEndPc, evalImmOp4, evalBinOp4,
    SRegs.get, SRegs.set] at hb4
  rw [hsp4', show c3Sp + BitVec.setWidth 32 (160 : Int64).toBitVec = c3Tmp3 by decide,
    show c3Sp + BitVec.setWidth 32 (352 : Int64).toBitVec = c3T1 by decide, BitVec.zero_add] at hb4
  refine (hb4.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc4.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₅ im₅ ⟨hc5, him5⟩ => ?_)
  subst hc5; rw [him5]
  refine (c3_call_feAdd c3_aux_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide)
    (outPtr := c3Tmp3) (xPtr := c3T1) (yPtr := c3T1) him4 rfl rfl rfl rfl rfl rfl rfl c3_stack_tmp3
    (by decide) c3_stack_t1 c3_stack_t1).trans
    (coreObsIoExec_pointwise fun c₆ im₆ ⟨him6, hnt6, hnp6, hpc6, hsp6, h2d6, hag6⟩ => ?_)
  rw [hd4] at h2d6
  let r₆ := SRegs.ofCore c₆
  have hc6 : r₆.toCore 0x01f2#32 = c₆ := by rw [← hpc6]; exact SRegs.toCore_ofCore hnt6 hnp6
  have hsp6' : r₆.sp = c3Sp := hsp6
  have hb6 := (coreObsIoExec_of_slBlock4S c3_aux_parts.2.2.2.2.2.2.2.1 r₆ im₆ []
    (coreImemLoaded_of_imemMatchesImage 3 him6) ⟨trivial, trivial, trivial, trivial⟩).1
  dsimp only [evalSLBlock4S, c3B_01f2, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb6
  rw [hsp6', show c3Sp + BitVec.setWidth 32 (352 : Int64).toBitVec = c3T1 by decide,
    show c3Sp + BitVec.setWidth 32 (160 : Int64).toBitVec = c3Tmp3 by decide] at hb6
  refine (hb6.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc6.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₇ im₇ ⟨hc7, him7⟩ => ?_)
  subst hc7; rw [him7]
  refine (c3_call_feAdd c3_aux_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide)
    (outPtr := c3T1) (xPtr := c3T1) (yPtr := c3Tmp3) him6 rfl rfl rfl rfl rfl rfl rfl c3_stack_t1
    (by decide) c3_stack_t1 c3_stack_tmp3).trans
    (coreObsIoExec_pointwise fun c₈ im₈ ⟨him8, hnt8, hnp8, hpc8, hsp8, h3d8, hag8⟩ => ?_)
  rw [c3_readFe8_of_agree hag6 (by decide) (by decide) (.inr (by decide)), hd4, h2d6] at h3d8
  have hra8 : im₈.readWord (BitVec.ofNat 10 924) = ra := by
    rw [hag8 924 (by decide) (.inl (by decide)), hag6 924 (by decide) (.inl (by decide)),
      hag4 924 (by decide) (.inl (by decide)), hag2 924 (by decide) (.inl (by decide))]
    exact WordMem.readWord_writeWord_same ..
  let r₈ := SRegs.ofCore c₈
  have hc8 : r₈.toCore 0x01fa#32 = c₈ := by rw [← hpc8]; exact SRegs.toCore_ofCore hnt8 hnp8
  have hsp8' : r₈.sp = c3Sp := hsp8
  have hb8 := (coreObsIoExec_of_slBlock4S c3_aux_parts.2.2.2.2.2.2.2.2.1 r₈ im₈ []
    (coreImemLoaded_of_imemMatchesImage 3 him8) (by
      dsimp only [SLBlock4PreS, c3B_01fa, Mini4PreS, SRegs.get]; rw [hsp8']
      exact ⟨by unfold c3Sp isLocalWordAddr; decide, trivial⟩)).1
  dsimp only [evalSLBlock4S, c3B_01fa, execMini4S, slBlockEndPc, SRegs.get, SRegs.set] at hb8
  rw [hsp8', show c3Sp + BitVec.setWidth 32 (16 : Int64).toBitVec = c3Ra2Addr by decide,
    show BitVec.extractLsb' 2 10 c3Ra2Addr = BitVec.ofNat 10 924 by decide, hra8] at hb8
  refine (hb8.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc8.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₉ im₉ ⟨hc9, him9⟩ => ?_)
  subst hc9; rw [him9]
  refine (retS_exec c3_aux_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 { r₈ with sp := c3Sp, ra := ra }
    im₈ (coreImemLoaded_of_imemMatchesImage 3 him8)).conseq (fun _ _ h => h)
    fun c' im' ⟨hc', him'⟩ => ?_
  subst hc' him'
  refine ⟨him8, rfl, rfl, rfl, rfl, ?_, h3d8, fun w hw h => ?_⟩
  · rw [c3_readFe8_of_agree hag8 (by decide) (by decide) (.inl (by decide)),
      c3_readFe8_of_agree hag6 (by decide) (by decide) (.inr (by decide)),
      c3_readFe8_of_agree hag4 (by decide) (by decide) (.inl (by decide)), ha2]
    rfl
  · exact (hag8 w hw (by change w < 1008 ∨ 1016 ≤ w; omega)).trans
      ((hag6 w hw (by change w < 960 ∨ 968 ≤ w; omega)).trans
      ((hag4 w hw (by change w < 1008 ∨ 1016 ≤ w; omega)).trans
      ((hag2 w hw (by change w < 1000 ∨ 1008 ≤ w; omega)).trans (hag1 w hw (by omega)))))

/-! ## 4. `do_dbl_n_c3` (`0x0200..0x0290`) -/

private def c3DblPres (im₀ im₁ : Imem) : Prop :=
  ∀ w : Nat, w < 1024 → (w = 921 ∨ w = 923 ∨ (925 ≤ w ∧ w < 960)) →
    im₁.readWord (BitVec.ofNat 10 w) = im₀.readWord (BitVec.ofNat 10 w)

private theorem c3DblPres_trans {a b c : Imem} (h1 : c3DblPres a b) (h2 : c3DblPres b c) :
    c3DblPres a c := fun w hw h => (h2 w hw h).trans (h1 w hw h)

private theorem c3_dbl_iter_part1_exec (b : Fin 3) (s : Ecdh4DblStep)
    (hzNewLt : s.zNew < 2 ^ 256) (hdLt : s.dVal < 2 ^ 256) (hzsqNewLt : s.zsqNew < 2 ^ 256)
    (hy4Lt : s.y4 < 2 ^ 256) (hxNewLt : s.xNew < 2 ^ 256)
    (hzNewEq : s.zNew = ecdh4Mul s.yIn s.zIn) (hy4Eq : s.y4 = ecdh4Sqr s.dVal)
    {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 3)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = 0x021e#32) (hsp : c₀.regs.get .sp = c3Sp)
    (hsh : im₀.readWord (BitVec.ofNat 10 920) = BitVec.ofNat 32 (bankSh b))
    (hy : (imemReadFe8 im₀ c3T2).val = s.yIn) (hz : (imemReadFe8 im₀ c3Z).val = s.zIn) :
    CoreObsIoExec 3
      ([(0x021e#32, none, .pure), (0x0220#32, none, .pure),
        (0x0222#32, none, .pure), (0x0224#32, none, .pure)] ++
       c3Mul2Trace c3Z c3T2 c3Z 0x0228#32 s.yIn s.zIn ++
       [(0x0228#32, none, .pure), (0x022a#32, none, .pure)] ++
       push8Trace 0x03a8 3 c3Z (w8OfNat s.zNew) ++
       [(0x022c#32, none, .pure), (0x022e#32, none, .pure)] ++
       evSetTrace 0x03f0 c3ShAddr (4#24 <<< bankSh b) ++
       [(0x0230#32, none, .pure), (0x0232#32, none, .pure)] ++
       pop8Trace 0x03d0 2 c3T1 (w8OfNat s.dVal) ++
       [(0x0234#32, none, .pure), (0x0236#32, none, .pure)] ++
       evSetTrace 0x03f0 c3ShAddr (8#24 <<< bankSh b) ++
       [(0x0238#32, none, .pure), (0x023a#32, none, .pure), (0x023c#32, none, .pure)] ++
       feSqrCompactTrace 0x0910 0x06e0#32 0x044c#32 c3Sp c3Y4 c3T1 0x023e#32 ++
       [(0x023e#32, none, .pure), (0x0240#32, none, .pure)] ++
       pop8Trace 0x03d0 2 c3Zsq (w8OfNat s.zsqNew) ++
       [(0x0242#32, none, .pure), (0x0244#32, none, .pure)] ++
       push8Trace 0x03a8 3 c3Y4 (w8OfNat s.y4) ++
       [(0x0246#32, none, .pure), (0x0248#32, none, .pure)] ++
       evSetTrace 0x03f0 c3ShAddr (16#24 <<< bankSh b) ++
       [(0x024a#32, none, .pure), (0x024c#32, none, .pure)] ++
       pop8Trace 0x03d0 2 c3T1 (w8OfNat s.xNew))
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 3) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = 0x024e#32 ∧ c'.regs.get .sp = c3Sp ∧
        (imemReadFe8 im' c3Z).val = s.zNew ∧ (imemReadFe8 im' c3Zsq).val = s.zsqNew ∧
        (imemReadFe8 im' c3T1).val = s.xNew ∧
        (∀ w : Nat, w < 1024 → (920 ≤ w ∧ w < 976) →
          im'.readWord (BitVec.ofNat 10 w) = im₀.readWord (BitVec.ofNat 10 w))) := by
  have hm := dbl_feMul2 c3_dbl0_parts.2.2.2.2.1 c3_dbl1_parts.2.2.2.2.2.2.1
    (by decide) (by decide) (by decide) (by decide) (by decide)
    him hnt hnp hpc hsp hy hz c3_stack_z (by decide)
    ⟨c3_local_of_stack c3_stack_t2.1, c3_stack_t2.2⟩
    ⟨c3_local_of_stack c3_stack_z.1, c3_stack_z.2⟩ (.inr (by decide)) (.inr (by decide))
  generalize c3Mul2Trace c3Z c3T2 c3Z 0x0228#32 s.yIn s.zIn = trM at hm ⊢
  simp only [List.cons_append, List.nil_append, List.append_assoc]
  refine hm.trans
    (coreObsIoExec_pointwise fun c₂ im₂ ⟨him2, hnt2, hnp2, hpc2, hsp2, hzn2, hag2⟩ => ?_)
  rw [← hzNewEq] at hzn2
  refine (dbl_push8 c3_dbl0_parts.2.2.2.2.2.1 c3_push8_f3_cert c3_dbl1_parts.2.2.2.2.2.2.2.1
    (by decide) (by decide) (by decide) s.zNew hzNewLt c3_stack_z
    him2 hnt2 hnp2 hpc2 hsp2 hzn2).trans
    (coreObsIoExec_pointwise fun c₄ im₄ ⟨him4Eq, _, hnt4, hnp4, hpc4, hsp4⟩ => ?_)
  rw [him4Eq]
  have hsh2 : im₂.readWord (BitVec.ofNat 10 920) = BitVec.ofNat 32 (bankSh b) :=
    (hag2 920 (by decide) (.inr (by decide)) (.inl (by decide))).trans hsh
  refine (dbl_evSet c3_dbl0_parts.2.2.2.2.2.2.1 c3_dbl1_parts.2.2.2.2.2.2.2.2.1
    (by decide) (by decide) 4#32 4#24 b (by decide)
    (c3_evSet_mask24 4#32 4#24 b (.inl ⟨rfl, rfl⟩)) him2 hnt4 hnp4 hpc4 hsp4 hsh2).trans
    (coreObsIoExec_pointwise fun c₆ im₆ ⟨him6Eq, _, hnt6, hnp6, hpc6, hsp6⟩ => ?_)
  rw [him6Eq]
  refine (dbl_pop8 c3_dbl0_parts.2.2.2.2.2.2.2.1 c3_pop8_f2_cert c3_dbl1_parts.2.2.2.2.2.2.2.2.2.1
    (by decide) (by decide) (by decide) s.dVal hdLt c3_stack_t1 (by decide)
    him2 hnt6 hnp6 hpc6 hsp6).trans
    (coreObsIoExec_pointwise fun c₈ im₈ ⟨him8, hnt8, hnp8, hpc8, hsp8, hd8, hag8⟩ => ?_)
  have hsh8 : im₈.readWord (BitVec.ofNat 10 920) = BitVec.ofNat 32 (bankSh b) :=
    (hag8 920 (by decide) (.inl (by decide))).trans hsh2
  refine (dbl_evSet c3_dbl0_parts.2.2.2.2.2.2.2.2.1 c3_dbl1_parts.2.2.2.2.2.2.2.2.2.2.1
    (by decide) (by decide) 8#32 8#24 b (by decide)
    (c3_evSet_mask24 8#32 8#24 b (.inr (.inl ⟨rfl, rfl⟩))) him8 hnt8 hnp8 hpc8 hsp8 hsh8).trans
    (coreObsIoExec_pointwise fun c10 im10 ⟨him10Eq, _, hnt10, hnp10, hpc10, hsp10⟩ => ?_)
  rw [him10Eq]
  let r10 := SRegs.ofCore c10
  have hc10 : r10.toCore 0x0238#32 = c10 := by rw [← hpc10]; exact SRegs.toCore_ofCore hnt10 hnp10
  have hsp10' : r10.sp = c3Sp := hsp10
  have hb10 := (coreObsIoExec_of_slBlock4S c3_dbl0_parts.2.2.2.2.2.2.2.2.2.1 r10 im₈ []
    (coreImemLoaded_of_imemMatchesImage 3 him8) ⟨trivial, trivial, trivial⟩).1
  dsimp only [evalSLBlock4S, c3B_0238, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb10
  rw [hsp10', show c3Sp + BitVec.setWidth 32 (288 : Int64).toBitVec = c3Y4 by decide,
    show c3Sp + BitVec.setWidth 32 (352 : Int64).toBitVec = c3T1 by decide] at hb10
  refine (hb10.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc10.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c11 im11 ⟨hc11, him11⟩ => ?_)
  subst hc11; rw [him11]
  refine (c3_call_feSqr c3_dbl1_parts.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide)
    (outPtr := c3Y4) (xPtr := c3T1) him8 rfl rfl rfl rfl rfl rfl c3_stack_y4 (by decide)
    ⟨c3_local_of_stack c3_stack_t1.1, c3_stack_t1.2⟩).trans
    (coreObsIoExec_pointwise fun c12 im12 ⟨him12, hnt12, hnp12, hpc12, hsp12, hy4_12, hag12⟩ => ?_)
  rw [hd8, ← hy4Eq] at hy4_12
  refine (dbl_pop8 c3_dbl0_parts.2.2.2.2.2.2.2.2.2.2.1 c3_pop8_f2_cert
    c3_dbl1_parts.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) (by decide)
    s.zsqNew hzsqNewLt c3_stack_zsq (by decide) him12 hnt12 hnp12 hpc12 hsp12).trans
    (coreObsIoExec_pointwise fun c14 im14 ⟨him14, hnt14, hnp14, hpc14, hsp14, hzsq14, hag14⟩ => ?_)
  have hy4_14 : (imemReadFe8 im14 c3Y4).val = s.y4 := by
    rw [c3_readFe8_of_agree hag14 (by decide) (by decide) (.inr (by decide)), hy4_12]
  refine (dbl_push8 c3_dbl0_parts.2.2.2.2.2.2.2.2.2.2.2.1 c3_push8_f3_cert
    c3_dbl1_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) (by decide)
    s.y4 hy4Lt c3_stack_y4 him14 hnt14 hnp14 hpc14 hsp14 hy4_14).trans
    (coreObsIoExec_pointwise fun c16 im16 ⟨him16Eq, _, hnt16, hnp16, hpc16, hsp16⟩ => ?_)
  rw [him16Eq]
  have hsh14 : im14.readWord (BitVec.ofNat 10 920) = BitVec.ofNat 32 (bankSh b) := by
    rw [hag14 920 (by decide) (.inl (by decide)),
      hag12 920 (by decide) (.inr (by decide)) (.inl (by decide)), hsh8]
  refine (dbl_evSet c3_dbl0_parts.2.2.2.2.2.2.2.2.2.2.2.2.1
    c3_dbl1_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) 16#32 16#24 b (by decide)
    (c3_evSet_mask24 16#32 16#24 b (.inr (.inr (.inl ⟨rfl, rfl⟩))))
    him14 hnt16 hnp16 hpc16 hsp16 hsh14).trans
    (coreObsIoExec_pointwise fun c18 im18 ⟨him18Eq, _, hnt18, hnp18, hpc18, hsp18⟩ => ?_)
  rw [him18Eq]
  refine (dbl_pop8 c3_dbl0_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.1 c3_pop8_f2_cert
    c3_dbl1_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) (by decide)
    s.xNew hxNewLt c3_stack_t1 (by decide) him14 hnt18 hnp18 hpc18 hsp18).conseq
    (fun _ _ h => h) fun c' im' ⟨him', hnt', hnp', hpc', hsp', hx', hag'⟩ => ?_
  refine ⟨him', hnt', hnp', hpc', hsp', ?_, ?_, hx', fun w hw h => ?_⟩
  · rw [c3_readFe8_of_agree hag' (by decide) (by decide) (.inl (by decide)),
      c3_readFe8_of_agree hag14 (by decide) (by decide) (.inl (by decide)),
      c3_readFe8_of_two hag12 (by decide) (by decide) (.inr (by decide)) (.inl (by decide)),
      c3_readFe8_of_agree hag8 (by decide) (by decide) (.inl (by decide)), hzn2]
  · rw [c3_readFe8_of_agree hag' (by decide) (by decide) (.inl (by decide)), hzsq14]
  · exact (hag' w hw (by change w < 1008 ∨ 1016 ≤ w; omega)).trans
      ((hag14 w hw (by change w < 984 ∨ 992 ≤ w; omega)).trans
      ((hag12 w hw (by omega) (by change w < 992 ∨ 1000 ≤ w; omega)).trans
      ((hag8 w hw (by change w < 1008 ∨ 1016 ≤ w; omega)).trans
      (hag2 w hw (by omega) (by change w < 976 ∨ 984 ≤ w; omega)))))

private theorem c3_bv32_dec_eq (cnt : Nat) (h1 : 1 ≤ cnt) (h4 : cnt ≤ 4) :
    BitVec.ofNat 32 cnt + 0xffffffff#32 = BitVec.ofNat 32 (cnt - 1) := by
  have hc : cnt = 1 ∨ cnt = 2 ∨ cnt = 3 ∨ cnt = 4 := by omega
  rcases hc with rfl | rfl | rfl | rfl <;> decide

private theorem c3_dbl_iter_mid_exec (b : Fin 3) (s : Ecdh4DblStep) (cnt : Nat)
    (hcnt : 1 ≤ cnt ∧ cnt ≤ 4)
    (hpaEq : s.aPreA = (calcAPre s.xNew s.zsqNew).1)
    (hptEq : s.aPreT = (calcAPre s.xNew s.zsqNew).2)
    (haNextEq : cnt ≠ 1 → s.aNext = ecdh4Mul s.aPreA s.aPreT)
    {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 3)) (hnt : c₀.trapped = false)
    (hnp : c₀.pendingWb = none) (hpc : c₀.pc = 0x024e#32) (hsp : c₀.regs.get .sp = c3Sp)
    (hsh : im₀.readWord (BitVec.ofNat 10 920) = BitVec.ofNat 32 (bankSh b))
    (hcntW : im₀.readWord (BitVec.ofNat 10 922) = BitVec.ofNat 32 cnt)
    (hz : (imemReadFe8 im₀ c3Z).val = s.zNew) (hzsq : (imemReadFe8 im₀ c3Zsq).val = s.zsqNew)
    (hx : (imemReadFe8 im₀ c3T1).val = s.xNew) :
    CoreObsIoExec 3
      ([(0x024e#32, some (false, c3CntAddr, 4), .pure), (0x0250#32, none, .pure),
        (0x0252#32, some (true, c3CntAddr, 4), .pure), (0x0254#32, none, .pure)] ++
       if decide (cnt = 1) then
          [(0x026a#32, none, .pure), (0x026e#32, none, .pure)] ++
          evWaitTrace 0x03e4 c3ShAddr (32#32 <<< bankSh b)
       else
          [(0x0256#32, none, .pure)] ++ c3CalcAPreTrace ++
          [(0x0258#32, none, .pure), (0x025c#32, none, .pure)] ++
          evWaitTrace 0x03e4 c3ShAddr (32#32 <<< bankSh b) ++
          [(0x025e#32, none, .pure), (0x0260#32, none, .pure),
           (0x0262#32, none, .pure), (0x0264#32, none, .pure)] ++
          c3Mul2Trace c3A c3A c3T1 0x0268#32 s.aPreA s.aPreT ++
          [(0x0268#32, none, .pure)])
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 3) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = 0x0270#32 ∧ c'.regs.get .sp = c3Sp ∧
        im'.readWord (BitVec.ofNat 10 920) = BitVec.ofNat 32 (bankSh b) ∧
        im'.readWord (BitVec.ofNat 10 922) = BitVec.ofNat 32 (cnt - 1) ∧
        (imemReadFe8 im' c3Z).val = s.zNew ∧ (imemReadFe8 im' c3Zsq).val = s.zsqNew ∧
        (cnt ≠ 1 → (imemReadFe8 im' c3A).val = s.aNext) ∧ c3DblPres im₀ im') := by
  let r₀ := SRegs.ofCore c₀
  have hc0 : r₀.toCore 0x024e#32 = c₀ := by rw [← hpc]; exact SRegs.toCore_ofCore hnt hnp
  have hsp0 : r₀.sp = c3Sp := hsp
  have hdec : BitVec.ofNat 32 cnt + 0xffffffff#32 = BitVec.ofNat 32 (cnt - 1) :=
    c3_bv32_dec_eq cnt hcnt.1 hcnt.2
  have hb0 := (coreObsIoExec_of_slBlock4S c3_dbl0_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 r₀ im₀ []
    (coreImemLoaded_of_imemMatchesImage 3 him) (by
      dsimp only [SLBlock4PreS, c3B_024e, Mini4PreS, execMini4S, SRegs.get, SRegs.set]; rw [hsp0]
      exact ⟨by unfold c3Sp isLocalWordAddr; decide +kernel, trivial,
        by unfold c3Sp isCoreStackAddr coreStackBase; decide +kernel, trivial⟩)).1
  dsimp only [evalSLBlock4S, c3B_024e, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb0
  rw [hsp0, show c3Sp + BitVec.setWidth 32 (8 : Int64).toBitVec = c3CntAddr by decide +kernel,
    show BitVec.extractLsb' 2 10 c3CntAddr = BitVec.ofNat 10 922 by decide +kernel,
    hcntW, bv32_neg1_i64, hdec] at hb0
  let im1 := im₀.writeWord (BitVec.ofNat 10 922) (BitVec.ofNat 32 (cnt - 1))
  have hag1 := c3_writeWord_agree im₀ 922 (BitVec.ofNat 32 (cnt - 1)) (by decide +kernel)
  have him1 : ImemMatchesImage im1 (imgOfCore 3) := c3_imem_preserve him hag1 (by decide +kernel)
  have hsh1 : im1.readWord (BitVec.ofNat 10 920) = BitVec.ofNat 32 (bankSh b) :=
    (hag1 920 (by decide +kernel) (.inl (by decide +kernel))).trans hsh
  have hcnt1 : im1.readWord (BitVec.ofNat 10 922) = BitVec.ofNat 32 (cnt - 1) :=
    WordMem.readWord_writeWord_same ..
  have hz1 : (imemReadFe8 im1 c3Z).val = s.zNew := by
    rw [c3_readFe8_of_agree hag1 (by decide +kernel) (by decide +kernel)
      (.inr (by decide +kernel)), hz]
  have hzsq1 : (imemReadFe8 im1 c3Zsq).val = s.zsqNew := by
    rw [c3_readFe8_of_agree hag1 (by decide +kernel) (by decide +kernel)
      (.inr (by decide +kernel)), hzsq]
  by_cases h1 : cnt = 1
  · subst h1
    simp only [decide_true, ↓reduceIte, List.cons_append, List.nil_append]
    refine (hb0.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc0.symm, hi⟩) fun _ _ h => h).trans
      (coreObsIoExec_pointwise fun c₁ im₁ ⟨hc1, him1Eq⟩ => ?_)
    subst hc1; rw [him1Eq]
    refine (branchS_exec c3_dbl1_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      { r₀ with sp := c3Sp, a3 := BitVec.ofNat 32 (1 - 1) } im1
      (coreImemLoaded_of_imemMatchesImage 3 him1) (taken := true) (nextPc := 0x026a)
      (by dsimp only [SRegs.get]; decide +kernel) (by decide +kernel)).trans
      (coreObsIoExec_pointwise fun c₂ im₂ ⟨hc2, him2⟩ => ?_)
    subst hc2; rw [him2]
    refine (dbl_evWait c3_dbl0_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      c3_dbl1_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide +kernel)
      (by decide +kernel) 32#32 b (by decide +kernel)
      (c3_ev_nz 32#32 b (.inr (.inr (.inr (.inl rfl))))) him1 rfl rfl rfl rfl hsh1).conseq
      (fun _ _ h => h) fun c' im' ⟨hiEq, him', hnt', hnp', hpc', hsp'⟩ => ?_
    subst hiEq
    exact ⟨him', hnt', hnp', hpc', hsp', hsh1, hcnt1, hz1, hzsq1, fun h => absurd rfl h,
      fun w hw h => hag1 w hw (by omega)⟩
  · generalize htrM : c3Mul2Trace c3A c3A c3T1 0x0268#32 s.aPreA s.aPreT = trM
    simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append,
      List.append_assoc]
    have hntk : evalBrCond 0 (BitVec.ofNat 32 (cnt - 1)) 0#32 = false := by
      simp only [evalBrCond, beq_eq_false_iff_ne]
      intro heq; have := congrArg BitVec.toNat heq; simp [BitVec.toNat_ofNat] at this; omega
    refine (hb0.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc0.symm, hi⟩) fun _ _ h => h).trans
      (coreObsIoExec_pointwise fun c₁ im₁ ⟨hc1, him1Eq⟩ => ?_)
    subst hc1; rw [him1Eq]
    refine (branchS_exec c3_dbl1_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      { r₀ with sp := c3Sp, a3 := BitVec.ofNat 32 (cnt - 1) } im1
      (coreImemLoaded_of_imemMatchesImage 3 him1) (taken := false) (nextPc := 0x0256)
      hntk (by decide +kernel)).trans
      (coreObsIoExec_pointwise fun c₂ im₂ ⟨hc2, him2⟩ => ?_)
    subst hc2; rw [him2]
    refine (jalRaS_exec c3_dbl1_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      { r₀ with sp := c3Sp, a3 := BitVec.ofNat 32 (cnt - 1) } im1
      (coreImemLoaded_of_imemMatchesImage 3 him1) (tgtPc := 0x01d8) bv32_neg126_i64
      (by decide +kernel)).trans
      (coreObsIoExec_pointwise fun c₃ im₃ ⟨hc3, him3⟩ => ?_)
    subst hc3; rw [him3]
    have hx1 : (imemReadFe8 im1 c3T1).val = s.xNew := by
      rw [c3_readFe8_of_agree hag1 (by decide +kernel) (by decide +kernel)
        (.inr (by decide +kernel)), hx]
    refine (c3_calc_A_pre_exec s.xNew s.zsqNew 0x0258#32 him1 rfl rfl rfl rfl rfl hx1 hzsq1).trans
      (coreObsIoExec_pointwise fun c₄ im₄ ⟨him4, hnt4, hnp4, hpc4, hsp4, ha4, ht4, hag4⟩ => ?_)
    have hpc4' : c₄.pc = 0x0258#32 := by rw [hpc4]; decide +kernel
    rw [← hpaEq] at ha4; rw [← hptEq] at ht4
    have hsh4 : im₄.readWord (BitVec.ofNat 10 920) = BitVec.ofNat 32 (bankSh b) :=
      (hag4 920 (by decide +kernel) (by decide +kernel)).trans hsh1
    refine (dbl_evWait c3_dbl0_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      c3_dbl1_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide +kernel) (by decide +kernel)
      32#32 b (by decide +kernel) (c3_ev_nz 32#32 b (.inr (.inr (.inr (.inl rfl)))))
      him4 hnt4 hnp4 hpc4' hsp4 hsh4).trans
      (coreObsIoExec_pointwise fun c₆ im₆ ⟨him6Eq, _, hnt6, hnp6, hpc6, hsp6⟩ => ?_)
    rw [him6Eq, ← htrM]
    refine (dbl_feMul2 c3_dbl0_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      c3_dbl1_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) him4 hnt6 hnp6 hpc6 hsp6
      ha4 ht4 c3_stack_a (by decide +kernel) ⟨c3_local_of_stack c3_stack_a.1, c3_stack_a.2⟩
      ⟨c3_local_of_stack c3_stack_t1.1, c3_stack_t1.2⟩ (.inr (by decide +kernel))
      (.inr (by decide +kernel))).trans
      (coreObsIoExec_pointwise fun c₈ im₈ ⟨him8, hnt8, hnp8, hpc8, hsp8, han8, hag8⟩ => ?_)
    rw [← haNextEq h1] at han8
    let r₈ := SRegs.ofCore c₈
    have hc8 : r₈.toCore 0x0268#32 = c₈ := by rw [← hpc8]; exact SRegs.toCore_ofCore hnt8 hnp8
    refine ((jal0S_exec c3_dbl1_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 r₈ im₈
      (coreImemLoaded_of_imemMatchesImage 3 him8) (tgtPc := 0x0270) (by decide +kernel)).conseq
      (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc8.symm, hi⟩) fun _ _ h => h).conseq (fun _ _ h => h)
      fun c' im' ⟨hc', hi'⟩ => ?_
    subst hc'; rw [hi']
    have hpr : ∀ w : Nat, w < 1024 → (w = 920 ∨ w = 921 ∨ w = 922 ∨ w = 923 ∨
        (925 ≤ w ∧ w < 960) ∨ (976 ≤ w ∧ w < 992)) →
        im₈.readWord (BitVec.ofNat 10 w) = im1.readWord (BitVec.ofNat 10 w) := fun w hw h =>
      (hag8 w hw (by omega) (by change w < 1000 ∨ 1008 ≤ w; omega)).trans (hag4 w hw (by omega))
    refine ⟨him8, rfl, rfl, rfl, hsp8,
      (hpr 920 (by decide +kernel) (by decide +kernel)).trans hsh1,
      (hpr 922 (by decide +kernel) (by decide +kernel)).trans hcnt1, ?_, ?_, fun _ => han8,
      fun w hw h => (hpr w hw (by omega)).trans (hag1 w hw (by omega))⟩
    · rw [c3_readFe8_of_range (p := c3Z) (by decide +kernel) (by decide +kernel) (fun j hj =>
        hpr (c3Z.toNat / 4 + j) (by change 976 + j < 1024; omega)
          (by change _ ∨ _ ∨ _ ∨ _ ∨ _ ∨ (976 ≤ 976 + j ∧ 976 + j < 992); omega)), hz1]
    · rw [c3_readFe8_of_range (p := c3Zsq) (by decide +kernel) (by decide +kernel) (fun j hj =>
        hpr (c3Zsq.toNat / 4 + j) (by change 984 + j < 1024; omega)
          (by change _ ∨ _ ∨ _ ∨ _ ∨ _ ∨ (976 ≤ 984 + j ∧ 984 + j < 992); omega)), hzsq1]

private theorem c3_dbl_iter_tail_exec (b : Fin 3) (s : Ecdh4DblStep) (cnt : Nat)
    (hcnt : 1 ≤ cnt ∧ cnt ≤ 4) (hyNewLt : s.yNew < 2 ^ 256) (haNextLt : s.aNext < 2 ^ 256)
    {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 3)) (hnt : c₀.trapped = false)
    (hnp : c₀.pendingWb = none) (hpc : c₀.pc = 0x0270#32) (hsp : c₀.regs.get .sp = c3Sp)
    (hsh : im₀.readWord (BitVec.ofNat 10 920) = BitVec.ofNat 32 (bankSh b))
    (hcntW : im₀.readWord (BitVec.ofNat 10 922) = BitVec.ofNat 32 (cnt - 1))
    (hz : (imemReadFe8 im₀ c3Z).val = s.zNew) (hzsq : (imemReadFe8 im₀ c3Zsq).val = s.zsqNew)
    (haN : cnt ≠ 1 → (imemReadFe8 im₀ c3A).val = s.aNext) :
    CoreObsIoExec 3
      ([(0x0270#32, none, .pure), (0x0274#32, none, .pure)] ++
       evSetTrace 0x03f0 c3ShAddr (64#24 <<< bankSh b) ++
       [(0x0276#32, none, .pure), (0x027a#32, none, .pure)] ++
       evWaitTrace 0x03e4 c3ShAddr (128#32 <<< bankSh b) ++
       [(0x027c#32, some (false, c3CntAddr, 4), .pure), (0x027e#32, none, .pure)] ++
       (if decide (cnt = 1) then []
        else
          [(0x0280#32, none, .pure), (0x0282#32, none, .pure)] ++
          pop8Trace 0x03d0 2 c3T2 (w8OfNat s.yNew) ++
          [(0x0284#32, none, .pure), (0x0286#32, none, .pure)] ++
          push8Trace 0x0380 1 c3A (w8OfNat s.aNext)) ++
       [(0x0288#32, none, .pure)] ++
       c3AdvSetATrace 0x03fc c3Sp (bankSh b) ++
       [(0x028a#32, some (false, c3CntAddr, 4), .pure), (0x028c#32, none, .pure)])
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 3) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = (if cnt = 1 then 0x028e#32 else 0x021e#32) ∧ c'.regs.get .sp = c3Sp ∧
        im'.readWord (BitVec.ofNat 10 920) = BitVec.ofNat 32 (bankSh (nextBank3 b)) ∧
        im'.readWord (BitVec.ofNat 10 922) = BitVec.ofNat 32 (cnt - 1) ∧
        (imemReadFe8 im' c3Z).val = s.zNew ∧ (imemReadFe8 im' c3Zsq).val = s.zsqNew ∧
        (cnt ≠ 1 → (imemReadFe8 im' c3T2).val = s.yNew) ∧ c3DblPres im₀ im') := by
  simp only [List.cons_append, List.nil_append, List.append_assoc]
  refine (dbl_evSet c3_dbl0_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    c3_dbl1_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide +kernel)
    (by decide +kernel) 64#32 64#24 b (by decide +kernel)
    (c3_evSet_mask24 64#32 64#24 b (.inr (.inr (.inr (.inr ⟨rfl, rfl⟩)))))
    him hnt hnp hpc hsp hsh).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨hi1, him1, hnt1, hnp1, hpc1, hsp1⟩ => ?_)
  rw [hi1]
  refine (dbl_evWait c3_dbl0_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    c3_dbl1_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (by decide +kernel)
    (by decide +kernel) 128#32 b (by decide +kernel)
    (c3_ev_nz 128#32 b (.inr (.inr (.inr (.inr (.inr rfl)))))) him hnt1 hnp1 hpc1 hsp1 hsh).trans
    (coreObsIoExec_pointwise fun c₂ im₂ ⟨hi2, him2, hnt2, hnp2, hpc2, hsp2⟩ => ?_)
  rw [hi2]
  have hmid :
      CoreObsIoExec 3
        ((0x027c#32, some (false, c3CntAddr, 4), .pure) :: (0x027e#32, none, .pure) ::
          (if decide (cnt = 1) then []
           else
             [(0x0280#32, none, .pure), (0x0282#32, none, .pure)] ++
             pop8Trace 0x03d0 2 c3T2 (w8OfNat s.yNew) ++
             [(0x0284#32, none, .pure), (0x0286#32, none, .pure)] ++
             push8Trace 0x0380 1 c3A (w8OfNat s.aNext)))
        (fun c im => c = c₂ ∧ im = im₀)
        (fun c' im' =>
          ImemMatchesImage im' (imgOfCore 3) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
          c'.pc = 0x0288#32 ∧ c'.regs.get .sp = c3Sp ∧
          im'.readWord (BitVec.ofNat 10 920) = BitVec.ofNat 32 (bankSh b) ∧
          im'.readWord (BitVec.ofNat 10 922) = BitVec.ofNat 32 (cnt - 1) ∧
          (imemReadFe8 im' c3Z).val = s.zNew ∧ (imemReadFe8 im' c3Zsq).val = s.zsqNew ∧
          (cnt ≠ 1 → (imemReadFe8 im' c3T2).val = s.yNew) ∧ c3DblPres im₀ im') := by
    by_cases h1 : cnt = 1
    · subst h1
      simp only [decide_true, ↓reduceIte]
      refine (dbl_lw_cnt_br c3_dbl0_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 c3_dbl2_parts.1
        (taken := true) (nextPc := 0x0288) (by decide +kernel) (by decide +kernel)
        him hnt2 hnp2 hpc2 hsp2 hcntW).conseq (fun _ _ h => h)
        fun c' im' ⟨hi', him', hnt', hnp', hpc', hsp'⟩ => by
          subst hi'
          exact ⟨him', hnt', hnp', hpc', hsp', hsh, hcntW, hz, hzsq, fun h => absurd rfl h,
            fun _ _ _ => rfl⟩
    · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte, List.cons_append,
        List.nil_append, List.append_assoc]
      have hntk : evalBrCond 0 (BitVec.ofNat 32 (cnt - 1)) 0#32 = false := by
        simp only [evalBrCond, beq_eq_false_iff_ne]
        intro heq; have := congrArg BitVec.toNat heq; simp [BitVec.toNat_ofNat] at this; omega
      refine (dbl_lw_cnt_br c3_dbl0_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 c3_dbl2_parts.1
        (taken := false) (nextPc := 0x0280) hntk (by decide +kernel)
        him hnt2 hnp2 hpc2 hsp2 hcntW).trans
        (coreObsIoExec_pointwise fun c₃ im₃ ⟨hi3, him3, hnt3, hnp3, hpc3, hsp3⟩ => ?_)
      subst hi3
      refine (dbl_pop8 c3_dbl0_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 c3_pop8_f2_cert
        c3_dbl2_parts.2.1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
        s.yNew hyNewLt c3_stack_t2 (by decide +kernel) him3 hnt3 hnp3 hpc3 hsp3).trans
        (coreObsIoExec_pointwise fun c₄ im₄ ⟨him4, hnt4, hnp4, hpc4, hsp4, hy4, hag4⟩ => ?_)
      have ha4 : (imemReadFe8 im₄ c3A).val = s.aNext := by
        rw [c3_readFe8_of_agree hag4 (by decide +kernel) (by decide +kernel)
          (.inl (by decide +kernel)), haN h1]
      refine (dbl_push8 c3_dbl0_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 c3_push8_f1_cert
        c3_dbl2_parts.2.2.1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
        s.aNext haNextLt c3_stack_a him4 hnt4 hnp4 hpc4 hsp4 ha4).conseq (fun _ _ h => h)
        fun c' im' ⟨hi', him', hnt', hnp', hpc', hsp'⟩ => ?_
      subst hi'
      refine ⟨him', hnt', hnp', hpc', hsp',
        (hag4 920 (by decide +kernel) (.inl (by decide +kernel))).trans hsh,
        (hag4 922 (by decide +kernel) (.inl (by decide +kernel))).trans hcntW, ?_, ?_, fun _ => hy4,
        fun w hw h => hag4 w hw (by change w < 1016 ∨ 1024 ≤ w; omega)⟩
      · rw [c3_readFe8_of_agree hag4 (by decide +kernel) (by decide +kernel)
          (.inl (by decide +kernel)), hz]
      · rw [c3_readFe8_of_agree hag4 (by decide +kernel) (by decide +kernel)
          (.inl (by decide +kernel)), hzsq]
  have htrMid :
      (0x027c#32, some (false, c3CntAddr, 4), .pure) :: (0x027e#32, none, .pure) ::
      ((if decide (cnt = 1) then []
        else
          (0x0280#32, none, .pure) :: (0x0282#32, none, .pure) ::
          (pop8Trace 0x03d0 2 c3T2 (w8OfNat s.yNew) ++
           (0x0284#32, none, .pure) :: (0x0286#32, none, .pure) ::
           push8Trace 0x0380 1 c3A (w8OfNat s.aNext))) ++
       (0x0288#32, none, .pure) ::
       (c3AdvSetATrace 0x03fc c3Sp (bankSh b) ++
        [(0x028a#32, some (false, c3CntAddr, 4), .pure), (0x028c#32, none, .pure)])) =
      ((0x027c#32, some (false, c3CntAddr, 4), .pure) :: (0x027e#32, none, .pure) ::
       (if decide (cnt = 1) then []
        else
          [(0x0280#32, none, .pure), (0x0282#32, none, .pure)] ++
          pop8Trace 0x03d0 2 c3T2 (w8OfNat s.yNew) ++
          [(0x0284#32, none, .pure), (0x0286#32, none, .pure)] ++
          push8Trace 0x0380 1 c3A (w8OfNat s.aNext))) ++
      ((0x0288#32, none, .pure) ::
       (c3AdvSetATrace 0x03fc c3Sp (bankSh b) ++
        [(0x028a#32, some (false, c3CntAddr, 4), .pure), (0x028c#32, none, .pure)])) := by
    cases decide (cnt = 1) <;> simp only [List.cons_append, List.nil_append, List.append_assoc]
  rw [htrMid]
  refine hmid.trans
    (coreObsIoExec_pointwise fun c₅ im₅
      ⟨him5, hnt5, hnp5, hpc5, hsp5, hsh5, hcnt5, hz5, hzsq5, hy5, hpr5⟩ => ?_)
  refine (c3_call_advSetA c3_dbl2_parts.2.2.2.1 (by decide +kernel) (by decide +kernel) b
    him5 hnt5 hnp5 hpc5 hsp5 hsh5).trans
    (coreObsIoExec_pointwise fun c₆ im₆ ⟨him6, hnt6, hnp6, hpc6, hsp6, hsh6, hag6⟩ => ?_)
  have hcnt6 : im₆.readWord (BitVec.ofNat 10 922) = BitVec.ofNat 32 (cnt - 1) :=
    (hag6 922 (by decide +kernel) (.inr (by decide +kernel))).trans hcnt5
  have hfin : CoreObsIoExec 3
      [(0x028a#32, some (false, c3CntAddr, 4), .pure), (0x028c#32, none, .pure)]
      (fun c im => c = c₆ ∧ im = im₆)
      (fun c' im' =>
        im' = im₆ ∧ ImemMatchesImage im' (imgOfCore 3) ∧ c'.trapped = false ∧
        c'.pendingWb = none ∧ c'.pc = (if cnt = 1 then 0x028e#32 else 0x021e#32) ∧
        c'.regs.get .sp = c3Sp) := by
    by_cases h1 : cnt = 1
    · subst h1; simp only [↓reduceIte]
      exact dbl_lw_cnt_br c3_dbl0_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        c3_dbl2_parts.2.2.2.2.1 (taken := false) (nextPc := 0x028e) (by decide +kernel)
        (by decide +kernel) him6 hnt6 hnp6 hpc6 hsp6 hcnt6
    · simp only [h1, ↓reduceIte]
      have htk : evalBrCond 1 (BitVec.ofNat 32 (cnt - 1)) 0#32 = true := by
        simp only [evalBrCond, bne_iff_ne]
        intro heq; have := congrArg BitVec.toNat heq; simp [BitVec.toNat_ofNat] at this; omega
      exact dbl_lw_cnt_br c3_dbl0_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        c3_dbl2_parts.2.2.2.2.1 (taken := true) (nextPc := 0x021e) htk bv32_neg110_i64
        him6 hnt6 hnp6 hpc6 hsp6 hcnt6
  refine hfin.conseq (fun _ _ h => h) fun c' im' ⟨hi', him', hnt', hnp', hpc', hsp'⟩ => ?_
  subst hi'
  refine ⟨him', hnt', hnp', hpc', hsp', hsh6, hcnt6, ?_, ?_, fun hne => ?_,
    c3DblPres_trans hpr5 fun w hw h => hag6 w hw (by omega)⟩
  · rw [c3_readFe8_of_agree hag6 (by decide +kernel) (by decide +kernel)
      (.inr (by decide +kernel)), hz5]
  · rw [c3_readFe8_of_agree hag6 (by decide +kernel) (by decide +kernel)
      (.inr (by decide +kernel)), hzsq5]
  · rw [c3_readFe8_of_agree hag6 (by decide +kernel) (by decide +kernel)
      (.inr (by decide +kernel)), hy5 hne]

private theorem c3_dbl_iter_exec (b : Fin 3) (s : Ecdh4DblStep) (cnt : Nat)
    (hcnt : 1 ≤ cnt ∧ cnt ≤ 4)
    (hzNewLt : s.zNew < 2 ^ 256) (hdLt : s.dVal < 2 ^ 256) (hzsqNewLt : s.zsqNew < 2 ^ 256)
    (hy4Lt : s.y4 < 2 ^ 256) (hxNewLt : s.xNew < 2 ^ 256)
    (hyNewLt : s.yNew < 2 ^ 256) (haNextLt : s.aNext < 2 ^ 256)
    (hzNewEq : s.zNew = ecdh4Mul s.yIn s.zIn) (hy4Eq : s.y4 = ecdh4Sqr s.dVal)
    (hpaEq : s.aPreA = (calcAPre s.xNew s.zsqNew).1)
    (hptEq : s.aPreT = (calcAPre s.xNew s.zsqNew).2)
    (haNextEq : cnt ≠ 1 → s.aNext = ecdh4Mul s.aPreA s.aPreT)
    {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 3)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = 0x021e#32) (hsp : c₀.regs.get .sp = c3Sp)
    (hsh : im₀.readWord (BitVec.ofNat 10 920) = BitVec.ofNat 32 (bankSh b))
    (hcntW : im₀.readWord (BitVec.ofNat 10 922) = BitVec.ofNat 32 cnt)
    (hy : (imemReadFe8 im₀ c3T2).val = s.yIn) (hz : (imemReadFe8 im₀ c3Z).val = s.zIn) :
    CoreObsIoExec 3 (c3DblIterTrace b s (decide (cnt = 1)))
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 3) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = (if cnt = 1 then 0x028e#32 else 0x021e#32) ∧ c'.regs.get .sp = c3Sp ∧
        im'.readWord (BitVec.ofNat 10 920) = BitVec.ofNat 32 (bankSh (nextBank3 b)) ∧
        im'.readWord (BitVec.ofNat 10 922) = BitVec.ofNat 32 (cnt - 1) ∧
        (imemReadFe8 im' c3Z).val = s.zNew ∧ (imemReadFe8 im' c3Zsq).val = s.zsqNew ∧
        (cnt ≠ 1 → (imemReadFe8 im' c3T2).val = s.yNew) ∧ c3DblPres im₀ im') := by
  have htr : c3DblIterTrace b s (decide (cnt = 1)) =
      ([(0x021e#32, none, .pure), (0x0220#32, none, .pure),
        (0x0222#32, none, .pure), (0x0224#32, none, .pure)] ++
       c3Mul2Trace c3Z c3T2 c3Z 0x0228#32 s.yIn s.zIn ++
       [(0x0228#32, none, .pure), (0x022a#32, none, .pure)] ++
       push8Trace 0x03a8 3 c3Z (w8OfNat s.zNew) ++
       [(0x022c#32, none, .pure), (0x022e#32, none, .pure)] ++
       evSetTrace 0x03f0 c3ShAddr (4#24 <<< bankSh b) ++
       [(0x0230#32, none, .pure), (0x0232#32, none, .pure)] ++
       pop8Trace 0x03d0 2 c3T1 (w8OfNat s.dVal) ++
       [(0x0234#32, none, .pure), (0x0236#32, none, .pure)] ++
       evSetTrace 0x03f0 c3ShAddr (8#24 <<< bankSh b) ++
       [(0x0238#32, none, .pure), (0x023a#32, none, .pure), (0x023c#32, none, .pure)] ++
       feSqrCompactTrace 0x0910 0x06e0#32 0x044c#32 c3Sp c3Y4 c3T1 0x023e#32 ++
       [(0x023e#32, none, .pure), (0x0240#32, none, .pure)] ++
       pop8Trace 0x03d0 2 c3Zsq (w8OfNat s.zsqNew) ++
       [(0x0242#32, none, .pure), (0x0244#32, none, .pure)] ++
       push8Trace 0x03a8 3 c3Y4 (w8OfNat s.y4) ++
       [(0x0246#32, none, .pure), (0x0248#32, none, .pure)] ++
       evSetTrace 0x03f0 c3ShAddr (16#24 <<< bankSh b) ++
       [(0x024a#32, none, .pure), (0x024c#32, none, .pure)] ++
       pop8Trace 0x03d0 2 c3T1 (w8OfNat s.xNew)) ++
      (([(0x024e#32, some (false, c3CntAddr, 4), .pure), (0x0250#32, none, .pure),
         (0x0252#32, some (true, c3CntAddr, 4), .pure), (0x0254#32, none, .pure)] ++
        if decide (cnt = 1) then
           [(0x026a#32, none, .pure), (0x026e#32, none, .pure)] ++
           evWaitTrace 0x03e4 c3ShAddr (32#32 <<< bankSh b)
        else
           [(0x0256#32, none, .pure)] ++ c3CalcAPreTrace ++
           [(0x0258#32, none, .pure), (0x025c#32, none, .pure)] ++
           evWaitTrace 0x03e4 c3ShAddr (32#32 <<< bankSh b) ++
           [(0x025e#32, none, .pure), (0x0260#32, none, .pure),
            (0x0262#32, none, .pure), (0x0264#32, none, .pure)] ++
           c3Mul2Trace c3A c3A c3T1 0x0268#32 s.aPreA s.aPreT ++
           [(0x0268#32, none, .pure)]) ++
       ([(0x0270#32, none, .pure), (0x0274#32, none, .pure)] ++
        evSetTrace 0x03f0 c3ShAddr (64#24 <<< bankSh b) ++
        [(0x0276#32, none, .pure), (0x027a#32, none, .pure)] ++
        evWaitTrace 0x03e4 c3ShAddr (128#32 <<< bankSh b) ++
        [(0x027c#32, some (false, c3CntAddr, 4), .pure), (0x027e#32, none, .pure)] ++
        (if decide (cnt = 1) then []
         else
           [(0x0280#32, none, .pure), (0x0282#32, none, .pure)] ++
           pop8Trace 0x03d0 2 c3T2 (w8OfNat s.yNew) ++
           [(0x0284#32, none, .pure), (0x0286#32, none, .pure)] ++
           push8Trace 0x0380 1 c3A (w8OfNat s.aNext)) ++
        [(0x0288#32, none, .pure)] ++
        c3AdvSetATrace 0x03fc c3Sp (bankSh b) ++
        [(0x028a#32, some (false, c3CntAddr, 4), .pure), (0x028c#32, none, .pure)])) := by
    unfold c3DblIterTrace
    cases decide (cnt = 1) <;>
      simp only [Bool.false_eq_true, ↓reduceIte, List.flatten_cons, List.flatten_nil,
        List.nil_append, List.append_nil, List.append_assoc]
  rw [htr]
  refine (c3_dbl_iter_part1_exec b s hzNewLt hdLt hzsqNewLt hy4Lt hxNewLt hzNewEq hy4Eq
    him hnt hnp hpc hsp hsh hy hz).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨him1, hnt1, hnp1, hpc1, hsp1, hz1, hzsq1, hx1, hag1⟩ => ?_)
  have hsh1 : im₁.readWord (BitVec.ofNat 10 920) = BitVec.ofNat 32 (bankSh b) :=
    (hag1 920 (by decide) (by decide)).trans hsh
  have hcnt1 : im₁.readWord (BitVec.ofNat 10 922) = BitVec.ofNat 32 cnt :=
    (hag1 922 (by decide) (by decide)).trans hcntW
  refine (c3_dbl_iter_mid_exec b s cnt hcnt hpaEq hptEq haNextEq
    him1 hnt1 hnp1 hpc1 hsp1 hsh1 hcnt1 hz1 hzsq1 hx1).trans
    (coreObsIoExec_pointwise fun c₂ im₂
      ⟨him2, hnt2, hnp2, hpc2, hsp2, hsh2, hcnt2, hz2, hzsq2, ha2, hpr2⟩ => ?_)
  refine (c3_dbl_iter_tail_exec b s cnt hcnt hyNewLt haNextLt
    him2 hnt2 hnp2 hpc2 hsp2 hsh2 hcnt2 hz2 hzsq2 ha2).conseq (fun _ _ h => h)
    fun c' im' ⟨him', hnt', hnp', hpc', hsp', hsh', hcnt', hz', hzsq', hy', hpr'⟩ =>
    ⟨him', hnt', hnp', hpc', hsp', hsh', hcnt', hz', hzsq', hy',
      c3DblPres_trans (fun w hw h => hag1 w hw (by omega)) (c3DblPres_trans hpr2 hpr')⟩

private theorem c3_dbl_pre_exec (b : Fin 3) (acc : Ecdh4Acc) (a0 cnt : Nat) (ra : BitVec 32)
    (hxLt : acc.x < 2 ^ 256) (hyLt : acc.y < 2 ^ 256) (ha0Lt : a0 < 2 ^ 256)
    (ha0Eq : a0 = ecdh4Mul (calcAPre acc.x acc.zsq).1 (calcAPre acc.x acc.zsq).2)
    {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 3)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = 0x0200#32) (hsp : c₀.regs.get .sp = c3Sp) (hra : c₀.regs.get .ra = ra)
    (ha0 : c₀.regs.get .a0 = BitVec.ofNat 32 cnt)
    (hsh : im₀.readWord (BitVec.ofNat 10 920) = BitVec.ofNat 32 (bankSh b))
    (hz : (imemReadFe8 im₀ c3Z).val = acc.z) (hzsq : (imemReadFe8 im₀ c3Zsq).val = acc.zsq) :
    let (pA, pT) := calcAPre acc.x acc.zsq
    CoreObsIoExec 3
      ([(0x0200#32, some (true, c3RaAddr, 4), .pure),
        (0x0202#32, some (true, c3CntAddr, 4), .pure),
        (0x0204#32, none, .pure), (0x0206#32, none, .pure)] ++
       pop8Trace 0x03d0 2 c3T1 (w8OfNat acc.x) ++
       [(0x0208#32, none, .pure), (0x020a#32, none, .pure)] ++
       pop8Trace 0x03bc 1 c3T2 (w8OfNat acc.y) ++
       [(0x020c#32, none, .pure)] ++ c3CalcAPreTrace ++
       [(0x020e#32, none, .pure), (0x0210#32, none, .pure),
        (0x0212#32, none, .pure), (0x0214#32, none, .pure)] ++
       c3Mul2Trace c3A c3A c3T1 0x0218#32 pA pT ++
       [(0x0218#32, none, .pure), (0x021a#32, none, .pure)] ++
       push8Trace 0x0380 1 c3A (w8OfNat a0) ++
       [(0x021c#32, none, .pure)] ++ c3AdvSetATrace 0x03fc c3Sp (bankSh b))
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 3) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = 0x021e#32 ∧ c'.regs.get .sp = c3Sp ∧
        im'.readWord (BitVec.ofNat 10 920) = BitVec.ofNat 32 (bankSh (nextBank3 b)) ∧
        im'.readWord (BitVec.ofNat 10 922) = BitVec.ofNat 32 cnt ∧
        im'.readWord (BitVec.ofNat 10 923) = ra ∧
        (imemReadFe8 im' c3Z).val = acc.z ∧ (imemReadFe8 im' c3T2).val = acc.y ∧
        (∀ w : Nat, w < 1024 → (w = 921 ∨ (925 ≤ w ∧ w < 960)) →
          im'.readWord (BitVec.ofNat 10 w) = im₀.readWord (BitVec.ofNat 10 w))) := by
  dsimp only
  generalize htrM : c3Mul2Trace c3A c3A c3T1 0x0218#32
    (calcAPre acc.x acc.zsq).1 (calcAPre acc.x acc.zsq).2 = trM
  simp only [List.cons_append, List.nil_append, List.append_assoc]
  let r₀ := SRegs.ofCore c₀
  have hc0 : r₀.toCore 0x0200#32 = c₀ := by rw [← hpc]; exact SRegs.toCore_ofCore hnt hnp
  have hsp0 : r₀.sp = c3Sp := hsp
  have hra0 : r₀.ra = ra := hra
  have ha00 : r₀.a0 = BitVec.ofNat 32 cnt := ha0
  have hb0 := (coreObsIoExec_of_slBlock4S c3_dbl0_parts.1 r₀ im₀ []
    (coreImemLoaded_of_imemMatchesImage 3 him) (by
      dsimp only [SLBlock4PreS, c3B_0200, Mini4PreS, execMini4S, SRegs.get]; rw [hsp0]
      exact ⟨by unfold c3Sp isCoreStackAddr coreStackBase; decide,
        by unfold c3Sp isCoreStackAddr coreStackBase; decide, trivial, trivial⟩)).1
  dsimp only [evalSLBlock4S, c3B_0200, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb0
  rw [hsp0, hra0, ha00,
    show c3Sp + BitVec.setWidth 32 (12 : Int64).toBitVec = c3RaAddr by decide,
    show c3Sp + BitVec.setWidth 32 (8 : Int64).toBitVec = c3CntAddr by decide,
    show BitVec.extractLsb' 2 10 c3RaAddr = BitVec.ofNat 10 923 by decide,
    show BitVec.extractLsb' 2 10 c3CntAddr = BitVec.ofNat 10 922 by decide,
    show c3Sp + BitVec.setWidth 32 (352 : Int64).toBitVec = c3T1 by decide] at hb0
  let im1 := (im₀.writeWord (BitVec.ofNat 10 923) ra).writeWord (BitVec.ofNat 10 922)
    (BitVec.ofNat 32 cnt)
  have hag1 : imemAgreeOutside im₀ im1 922 924 := fun w hw hout =>
    ((c3_writeWord_agree _ 922 (BitVec.ofNat 32 cnt) (by decide)) w hw (by omega)).trans
      ((c3_writeWord_agree im₀ 923 ra (by decide)) w hw (by omega))
  have him1 : ImemMatchesImage im1 (imgOfCore 3) := c3_imem_preserve him hag1 (by decide)
  refine (hb0.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc0.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨hc1, him1Eq⟩ => ?_)
  subst hc1; rw [him1Eq]
  refine (c3_call_pop8 c3_pop8_f2_cert c3_dbl1_parts.1 (by decide) (by decide)
    (ptr := c3T1) (ws := w8OfNat acc.x) him1 rfl rfl rfl rfl rfl (w8_len acc.x)
    c3_stack_t1 (by decide)).trans
    (coreObsIoExec_pointwise fun c₂ im₂ ⟨him2, hnt2, hnp2, hpc2, hsp2, hxW, hag2⟩ => ?_)
  have hx2 : (imemReadFe8 im₂ c3T1).val = acc.x := c3_readFe8_of_words hxW hxLt
  refine (dbl_pop8 c3_dbl0_parts.2.1 c3_pop8_f1_cert c3_dbl1_parts.2.1
    (by decide) (by decide) (by decide) acc.y hyLt c3_stack_t2 (by decide)
    him2 hnt2 hnp2 hpc2 hsp2).trans
    (coreObsIoExec_pointwise fun c₄ im₄ ⟨him4, hnt4, hnp4, hpc4, hsp4, hy4, hag4⟩ => ?_)
  have hx4 : (imemReadFe8 im₄ c3T1).val = acc.x := by
    rw [c3_readFe8_of_agree hag4 (by decide) (by decide) (.inl (by decide)), hx2]
  have hzsq4 : (imemReadFe8 im₄ c3Zsq).val = acc.zsq := by
    rw [c3_readFe8_of_agree hag4 (by decide) (by decide) (.inl (by decide)),
      c3_readFe8_of_agree hag2 (by decide) (by decide) (.inl (by decide)),
      c3_readFe8_of_agree hag1 (by decide) (by decide) (.inr (by decide)), hzsq]
  let r₄ := SRegs.ofCore c₄
  have hc4 : r₄.toCore 0x020c#32 = c₄ := by rw [← hpc4]; exact SRegs.toCore_ofCore hnt4 hnp4
  refine ((jalRaS_exec c3_dbl1_parts.2.2.1 r₄ im₄ (coreImemLoaded_of_imemMatchesImage 3 him4)
    (tgtPc := 0x01d8) bv32_neg52_i64 (by decide)).conseq
    (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc4.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₅ im₅ ⟨hc5, him5⟩ => ?_)
  subst hc5; rw [him5]
  refine (c3_calc_A_pre_exec acc.x acc.zsq 0x020e#32 him4 rfl rfl rfl (by exact hsp4) rfl
    hx4 hzsq4).trans
    (coreObsIoExec_pointwise fun c₆ im₆ ⟨him6, hnt6, hnp6, hpc6, hsp6, ha6, ht6, hag6⟩ => ?_)
  have hpc6' : c₆.pc = 0x020e#32 := by rw [hpc6]; decide
  rw [← htrM]
  refine (dbl_feMul2 c3_dbl0_parts.2.2.1 c3_dbl1_parts.2.2.2.1 (by decide) (by decide)
    (by decide) (by decide) (by decide) him6 hnt6 hnp6 hpc6' hsp6 ha6 ht6
    c3_stack_a (by decide) ⟨c3_local_of_stack c3_stack_a.1, c3_stack_a.2⟩
    ⟨c3_local_of_stack c3_stack_t1.1, c3_stack_t1.2⟩ (.inr (by decide)) (.inr (by decide))).trans
    (coreObsIoExec_pointwise fun c₈ im₈ ⟨him8, hnt8, hnp8, hpc8, hsp8, ha8, hag8⟩ => ?_)
  rw [← ha0Eq] at ha8
  refine (dbl_push8 c3_dbl0_parts.2.2.2.1 c3_push8_f1_cert c3_dbl1_parts.2.2.2.2.1
    (by decide) (by decide) (by decide) a0 ha0Lt c3_stack_a him8 hnt8 hnp8 hpc8 hsp8 ha8).trans
    (coreObsIoExec_pointwise fun c10 im10 ⟨him10Eq, _, hnt10, hnp10, hpc10, hsp10⟩ => ?_)
  rw [him10Eq]
  have hsh8 : im₈.readWord (BitVec.ofNat 10 920) = BitVec.ofNat 32 (bankSh b) := by
    rw [hag8 920 (by decide) (.inr (by decide)) (.inl (by decide)),
      hag6 920 (by decide) (by decide), hag4 920 (by decide) (.inl (by decide)),
      hag2 920 (by decide) (.inl (by decide)), hag1 920 (by decide) (.inl (by decide)), hsh]
  refine (c3_call_advSetA c3_dbl1_parts.2.2.2.2.2.1 (by decide) (by decide) b
    him8 hnt10 hnp10 hpc10 hsp10 hsh8).conseq (fun _ _ h => h)
    fun c' im' ⟨him', hnt', hnp', hpc', hsp', hsh', hag'⟩ => ?_
  have hcnt1 : im1.readWord (BitVec.ofNat 10 922) = BitVec.ofNat 32 cnt :=
    WordMem.readWord_writeWord_same ..
  have hra1 : im1.readWord (BitVec.ofNat 10 923) = ra := by
    rw [(c3_writeWord_agree _ 922 (BitVec.ofNat 32 cnt) (by decide)) 923 (by decide)
      (.inr (by decide))]
    exact WordMem.readWord_writeWord_same ..
  have hpres : ∀ w : Nat, w < 1024 →
      (w = 921 ∨ w = 922 ∨ w = 923 ∨ (925 ≤ w ∧ w < 960) ∨ (976 ≤ w ∧ w < 984)) →
      im'.readWord (BitVec.ofNat 10 w) = im1.readWord (BitVec.ofNat 10 w) := fun w hw h =>
    (hag' w hw (by omega)).trans
    ((hag8 w hw (by omega) (by change w < 1000 ∨ 1008 ≤ w; omega)).trans
    ((hag6 w hw (by omega)).trans ((hag4 w hw (by change w < 1016 ∨ 1024 ≤ w; omega)).trans
    (hag2 w hw (by change w < 1008 ∨ 1016 ≤ w; omega)))))
  refine ⟨him', hnt', hnp', hpc', hsp', hsh',
    (hpres 922 (by decide) (by decide)).trans hcnt1,
    (hpres 923 (by decide) (by decide)).trans hra1, ?_, ?_, fun w hw h =>
      (hpres w hw (by omega)).trans (hag1 w hw (by omega))⟩
  · rw [c3_readFe8_of_range (p := c3Z) (by decide) (by decide) (fun j hj =>
      (hpres (c3Z.toNat / 4 + j) (by change 976 + j < 1024; omega)
        (by change _ ∨ _ ∨ _ ∨ _ ∨ (976 ≤ 976 + j ∧ 976 + j < 984); omega)).trans
      (hag1 (c3Z.toNat / 4 + j) (by change 976 + j < 1024; omega)
        (by change 976 + j < 922 ∨ 924 ≤ 976 + j; omega))), hz]
  · rw [c3_readFe8_of_agree hag' (by decide +kernel) (by decide +kernel) (.inr (by decide +kernel)),
      c3_readFe8_of_two hag8 (by decide +kernel) (by decide +kernel) (.inr (by decide +kernel))
        (.inr (by decide +kernel)),
      c3_readFe8_of_range (p := c3T2) (by decide +kernel) (by decide +kernel) (fun j hj =>
        hag6 (c3T2.toNat / 4 + j) (by change 1016 + j < 1024; omega)
          (by change _ ∨ _ ∨ _ ∨ 1016 ≤ 1016 + j; omega)), hy4]

private theorem c3_dbl_ret_exec (ra : BitVec 32) {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 3)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = 0x028e#32) (hsp : c₀.regs.get .sp = c3Sp)
    (hraW : im₀.readWord (BitVec.ofNat 10 923) = ra) :
    CoreObsIoExec 3 [(0x028e#32, some (false, c3RaAddr, 4), .pure), (0x0290#32, none, .pure)]
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        im' = im₀ ∧ ImemMatchesImage im' (imgOfCore 3) ∧ c'.trapped = false ∧
        c'.pendingWb = none ∧ c'.pc = (ra &&& ~~~1#32) ∧ c'.regs.get .sp = c3Sp) := by
  let r₀ := SRegs.ofCore c₀
  have hc0 : r₀.toCore 0x028e#32 = c₀ := by rw [← hpc]; exact SRegs.toCore_ofCore hnt hnp
  have hsp0 : r₀.sp = c3Sp := hsp
  have hb0 := (coreObsIoExec_of_slBlock4S
    c3_dbl0_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 r₀ im₀ []
    (coreImemLoaded_of_imemMatchesImage 3 him) (by
      dsimp only [SLBlock4PreS, c3B_028e, Mini4PreS, SRegs.get]; rw [hsp0]
      exact ⟨by unfold c3Sp isLocalWordAddr; decide, trivial⟩)).1
  dsimp only [evalSLBlock4S, c3B_028e, execMini4S, slBlockEndPc, SRegs.get, SRegs.set] at hb0
  rw [hsp0, show c3Sp + BitVec.setWidth 32 (12 : Int64).toBitVec = c3RaAddr by decide,
    show BitVec.extractLsb' 2 10 c3RaAddr = BitVec.ofNat 10 923 by decide, hraW] at hb0
  refine (hb0.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc0.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨hc1, him1⟩ => ?_)
  subst hc1; rw [him1]
  refine (retS_exec c3_dbl2_parts.2.2.2.2.2 { r₀ with sp := c3Sp, ra := ra } im₀
    (coreImemLoaded_of_imemMatchesImage 3 him)).conseq (fun _ _ h => h)
    fun c' im' ⟨hc', him'⟩ => ?_
  subst hc' him'
  exact ⟨rfl, him, rfl, rfl, rfl, rfl⟩

private theorem pair_let_ok (p : Nat × Nat) (aIn : Nat) (doNext : Bool) :
    (let (a, _) := p; a) = p.1 ∧
    (let (_, b) := p; b) = p.2 ∧
    (aIn < 2 ^ 256 → (let (a, b) := p; if doNext then ecdh4Mul a b else aIn) < 2 ^ 256) ∧
    (doNext = true →
      (let (a, b) := p; if doNext then ecdh4Mul a b else aIn) =
      ecdh4Mul (let (a, _) := p; a) (let (_, b) := p; b)) := by
  cases p with
  | mk a b =>
    refine ⟨rfl, rfl, fun ha => ?_, fun h => by subst h; simp only [↓reduceIte]⟩
    cases doNext
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact ha
    · simp only [↓reduceIte]; exact ecdh4Mul_lt a b

private theorem c3_mkDblStep_ok (acc : Ecdh4Acc) (aIn : Nat) (doNext : Bool) :
    let s := mkDblStep acc aIn doNext
    s.zNew < 2 ^ 256 ∧ s.dVal < 2 ^ 256 ∧ s.zsqNew < 2 ^ 256 ∧ s.y4 < 2 ^ 256 ∧
    s.xNew < 2 ^ 256 ∧ s.yNew < 2 ^ 256 ∧ (aIn < 2 ^ 256 → s.aNext < 2 ^ 256) ∧
    s.zNew = ecdh4Mul s.yIn s.zIn ∧ s.y4 = ecdh4Sqr s.dVal ∧
    s.aPreA = (calcAPre s.xNew s.zsqNew).1 ∧ s.aPreT = (calcAPre s.xNew s.zsqNew).2 ∧
    (doNext = true → s.aNext = ecdh4Mul s.aPreA s.aPreT) := by
  unfold mkDblStep; dsimp only
  exact ⟨ecdh4Mul_lt _ _, ecdh4Sqr_lt _, ecdh4Sqr_lt _, ecdh4Sqr_lt _,
    ecdh4Sub_lt _ _, ecdh4Sub_lt _ _, (pair_let_ok _ aIn doNext).2.2.1, rfl, rfl,
    (pair_let_ok _ aIn doNext).1, (pair_let_ok _ aIn doNext).2.1,
    (pair_let_ok _ aIn doNext).2.2.2⟩

/-- **Core 3 `do_dbl_n_c3` (`0x0200..0x0290`, `cnt = 4`)**: 4 consecutive doublings in the main
window loop (`64` windows), preserving `c3IterAddr` (`921`) and `925..959`. -/
theorem c3_do_dbl4_exec (b : Fin 3) (k win : Nat) (tblX tblY : Nat → Nat) (acc : Ecdh4Acc)
    (ra : BitVec 32)
    (hxLt : acc.x < 2 ^ 256) (hyLt : acc.y < 2 ^ 256)
    {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 3)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = 0x0200#32) (hsp : c₀.regs.get .sp = c3Sp) (hra : c₀.regs.get .ra = ra)
    (ha0 : c₀.regs.get .a0 = 4#32)
    (hsh : im₀.readWord (BitVec.ofNat 10 920) = BitVec.ofNat 32 (bankSh b))
    (hz : (imemReadFe8 im₀ c3Z).val = acc.z) (hzsq : (imemReadFe8 im₀ c3Zsq).val = acc.zsq) :
    let d4 := mkDbl4 k win tblX tblY acc
    CoreObsIoExec 3 (c3DblNTrace b acc d4.a0 [d4.s0, d4.s1, d4.s2, d4.s3])
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 3) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = (ra &&& ~~~1#32) ∧ c'.regs.get .sp = c3Sp ∧
        im'.readWord (BitVec.ofNat 10 920) = BitVec.ofNat 32 (bankSh (next2Bank3 b)) ∧
        (imemReadFe8 im' c3Z).val = d4.accOut.z ∧ (imemReadFe8 im' c3Zsq).val = d4.accOut.zsq ∧
        (∀ w : Nat, w < 1024 → (w = 921 ∨ (925 ≤ w ∧ w < 960)) →
          im'.readWord (BitVec.ofNat 10 w) = im₀.readWord (BitVec.ofNat 10 w))) := by
  dsimp only
  let d4 := mkDbl4 k win tblX tblY acc
  have hnb2 : nextBank3 (nextBank3 b) = next2Bank3 b := by
    rcases fin3_cases b with rfl | rfl | rfl <;> rfl
  have hrot3 : nextBank3 (next2Bank3 b) = b := by
    rcases fin3_cases b with rfl | rfl | rfl <;> rfl
  have htr : c3DblNTrace b acc d4.a0 [d4.s0, d4.s1, d4.s2, d4.s3] =
      ([(0x0200#32, some (true, c3RaAddr, 4), .pure),
        (0x0202#32, some (true, c3CntAddr, 4), .pure),
        (0x0204#32, none, .pure), (0x0206#32, none, .pure)] ++
       pop8Trace 0x03d0 2 c3T1 (w8OfNat acc.x) ++
       [(0x0208#32, none, .pure), (0x020a#32, none, .pure)] ++
       pop8Trace 0x03bc 1 c3T2 (w8OfNat acc.y) ++
       [(0x020c#32, none, .pure)] ++ c3CalcAPreTrace ++
       [(0x020e#32, none, .pure), (0x0210#32, none, .pure),
        (0x0212#32, none, .pure), (0x0214#32, none, .pure)] ++
       c3Mul2Trace c3A c3A c3T1 0x0218#32
         (calcAPre acc.x acc.zsq).1 (calcAPre acc.x acc.zsq).2 ++
       [(0x0218#32, none, .pure), (0x021a#32, none, .pure)] ++
       push8Trace 0x0380 1 c3A (w8OfNat d4.a0) ++
       [(0x021c#32, none, .pure)] ++ c3AdvSetATrace 0x03fc c3Sp (bankSh b)) ++
      (c3DblIterTrace (nextBank3 b) d4.s0 false ++
       (c3DblIterTrace (next2Bank3 b) d4.s1 false ++
        (c3DblIterTrace b d4.s2 false ++
         (c3DblIterTrace (nextBank3 b) d4.s3 true ++
          [(0x028e#32, some (false, c3RaAddr, 4), .pure), (0x0290#32, none, .pure)])))) := by
    unfold c3DblNTrace; cases calcAPre acc.x acc.zsq; dsimp only [c3DblLoopTrace]
    rw [hnb2, hrot3]; simp only [List.flatten_cons, List.flatten_nil, List.append_nil,
      List.append_assoc]
  rw [htr]
  have ha0Lt : d4.a0 < 2 ^ 256 := ecdh4Mul_lt _ _
  have hs0 := c3_mkDblStep_ok acc d4.a0 true
  have hs1 := c3_mkDblStep_ok (dblStepAcc d4.s0) d4.s0.aNext true
  have hs2 := c3_mkDblStep_ok (dblStepAcc d4.s1) d4.s1.aNext true
  have hs3 := c3_mkDblStep_ok (dblStepAcc d4.s2) d4.s2.aNext false
  have ha1Lt : d4.s0.aNext < 2 ^ 256 := hs0.2.2.2.2.2.2.1 ha0Lt
  have ha2Lt : d4.s1.aNext < 2 ^ 256 := hs1.2.2.2.2.2.2.1 ha1Lt
  have ha3Lt : d4.s2.aNext < 2 ^ 256 := hs2.2.2.2.2.2.2.1 ha2Lt
  refine (c3_dbl_pre_exec b acc d4.a0 4 ra hxLt hyLt ha0Lt rfl him hnt hnp hpc hsp hra ha0
    hsh hz hzsq).trans
    (coreObsIoExec_pointwise fun c₁ im₁
      ⟨him1, hnt1, hnp1, hpc1, hsp1, hsh1, hcnt1, hra1, hz1, hy1, hpr1⟩ => ?_)
  refine (c3_dbl_iter_exec (nextBank3 b) d4.s0 4 (by decide)
    hs0.1 hs0.2.1 hs0.2.2.1 hs0.2.2.2.1 hs0.2.2.2.2.1 hs0.2.2.2.2.2.1 ha1Lt
    hs0.2.2.2.2.2.2.2.1 hs0.2.2.2.2.2.2.2.2.1 hs0.2.2.2.2.2.2.2.2.2.1
    hs0.2.2.2.2.2.2.2.2.2.2.1 (fun _ => hs0.2.2.2.2.2.2.2.2.2.2.2 rfl)
    him1 hnt1 hnp1 hpc1 hsp1 hsh1 hcnt1 hy1 hz1).trans
    (coreObsIoExec_pointwise fun c₂ im₂
      ⟨him2, hnt2, hnp2, hpc2, hsp2, hsh2, hcnt2, hz2, _, hy2, hpr2⟩ => ?_)
  rw [hnb2] at hsh2
  refine (c3_dbl_iter_exec (next2Bank3 b) d4.s1 3 (by decide)
    hs1.1 hs1.2.1 hs1.2.2.1 hs1.2.2.2.1 hs1.2.2.2.2.1 hs1.2.2.2.2.2.1 ha2Lt
    hs1.2.2.2.2.2.2.2.1 hs1.2.2.2.2.2.2.2.2.1 hs1.2.2.2.2.2.2.2.2.2.1
    hs1.2.2.2.2.2.2.2.2.2.2.1 (fun _ => hs1.2.2.2.2.2.2.2.2.2.2.2 rfl)
    him2 hnt2 hnp2 (by simpa using hpc2) hsp2 hsh2 hcnt2 (hy2 (by decide)) hz2).trans
    (coreObsIoExec_pointwise fun c₃ im₃
      ⟨him3, hnt3, hnp3, hpc3, hsp3, hsh3, hcnt3, hz3, _, hy3, hpr3⟩ => ?_)
  rw [hrot3] at hsh3
  refine (c3_dbl_iter_exec b d4.s2 2 (by decide)
    hs2.1 hs2.2.1 hs2.2.2.1 hs2.2.2.2.1 hs2.2.2.2.2.1 hs2.2.2.2.2.2.1 ha3Lt
    hs2.2.2.2.2.2.2.2.1 hs2.2.2.2.2.2.2.2.2.1 hs2.2.2.2.2.2.2.2.2.2.1
    hs2.2.2.2.2.2.2.2.2.2.2.1 (fun _ => hs2.2.2.2.2.2.2.2.2.2.2.2 rfl)
    him3 hnt3 hnp3 (by simpa using hpc3) hsp3 hsh3 hcnt3 (hy3 (by decide)) hz3).trans
    (coreObsIoExec_pointwise fun c₄ im₄
      ⟨him4, hnt4, hnp4, hpc4, hsp4, hsh4, hcnt4, hz4, _, hy4, hpr4⟩ => ?_)
  refine (c3_dbl_iter_exec (nextBank3 b) d4.s3 1 (by decide)
    hs3.1 hs3.2.1 hs3.2.2.1 hs3.2.2.2.1 hs3.2.2.2.2.1 hs3.2.2.2.2.2.1 (hs3.2.2.2.2.2.2.1 ha3Lt)
    hs3.2.2.2.2.2.2.2.1 hs3.2.2.2.2.2.2.2.2.1 hs3.2.2.2.2.2.2.2.2.2.1
    hs3.2.2.2.2.2.2.2.2.2.2.1 (fun h => absurd rfl h)
    him4 hnt4 hnp4 (by simpa using hpc4) hsp4 hsh4 hcnt4 (hy4 (by decide)) hz4).trans
    (coreObsIoExec_pointwise fun c₅ im₅
      ⟨him5, hnt5, hnp5, hpc5, hsp5, hsh5, _, hz5, hzsq5, _, hpr5⟩ => ?_)
  rw [hnb2] at hsh5
  have hprAll : c3DblPres im₁ im₅ :=
    c3DblPres_trans hpr2 (c3DblPres_trans hpr3 (c3DblPres_trans hpr4 hpr5))
  refine (c3_dbl_ret_exec ra him5 hnt5 hnp5 (by simpa using hpc5) hsp5
    ((hprAll 923 (by decide) (by decide)).trans hra1)).conseq (fun _ _ h => h)
    fun c' im' ⟨himEq, him', hnt', hnp', hpc', hsp'⟩ => ?_
  subst himEq
  exact ⟨him', hnt', hnp', hpc', hsp', hsh5, hz5, hzsq5, fun w hw h =>
    (hprAll w hw (by omega)).trans (hpr1 w hw h)⟩

/-- **Core 3 `do_dbl_n_c3` (`0x0200..0x0290`, `cnt = 1`)**: Stage 8 single doubling (`eqFlag`
fallback), preserving `c3TmpAddr` (`927`) and `c3ZFin` (`952..959`). -/
theorem c3_do_dbl1_exec (b : Fin 3) (acc : Ecdh4Acc) (ra : BitVec 32)
    (hxLt : acc.x < 2 ^ 256) (hyLt : acc.y < 2 ^ 256)
    {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 3)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = 0x0200#32) (hsp : c₀.regs.get .sp = c3Sp) (hra : c₀.regs.get .ra = ra)
    (ha0 : c₀.regs.get .a0 = 1#32)
    (hsh : im₀.readWord (BitVec.ofNat 10 920) = BitVec.ofNat 32 (bankSh b))
    (hz : (imemReadFe8 im₀ c3Z).val = acc.z) (hzsq : (imemReadFe8 im₀ c3Zsq).val = acc.zsq) :
    let a0 := ecdh4Mul (calcAPre acc.x acc.zsq).1 (calcAPre acc.x acc.zsq).2
    let st := mkDblStep acc a0 false
    CoreObsIoExec 3 (c3DblNTrace b acc a0 [st])
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 3) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = (ra &&& ~~~1#32) ∧ c'.regs.get .sp = c3Sp ∧
        im'.readWord (BitVec.ofNat 10 920) = BitVec.ofNat 32 (bankSh (next2Bank3 b)) ∧
        (imemReadFe8 im' c3Z).val = st.zNew ∧ (imemReadFe8 im' c3Zsq).val = st.zsqNew ∧
        (∀ w : Nat, w < 1024 → (w = 921 ∨ (925 ≤ w ∧ w < 960)) →
          im'.readWord (BitVec.ofNat 10 w) = im₀.readWord (BitVec.ofNat 10 w))) := by
  dsimp only
  let a0 := ecdh4Mul (calcAPre acc.x acc.zsq).1 (calcAPre acc.x acc.zsq).2
  let st := mkDblStep acc a0 false
  have htr : c3DblNTrace b acc a0 [st] =
      ([(0x0200#32, some (true, c3RaAddr, 4), .pure),
        (0x0202#32, some (true, c3CntAddr, 4), .pure),
        (0x0204#32, none, .pure), (0x0206#32, none, .pure)] ++
       pop8Trace 0x03d0 2 c3T1 (w8OfNat acc.x) ++
       [(0x0208#32, none, .pure), (0x020a#32, none, .pure)] ++
       pop8Trace 0x03bc 1 c3T2 (w8OfNat acc.y) ++
       [(0x020c#32, none, .pure)] ++ c3CalcAPreTrace ++
       [(0x020e#32, none, .pure), (0x0210#32, none, .pure),
        (0x0212#32, none, .pure), (0x0214#32, none, .pure)] ++
       c3Mul2Trace c3A c3A c3T1 0x0218#32
         (calcAPre acc.x acc.zsq).1 (calcAPre acc.x acc.zsq).2 ++
       [(0x0218#32, none, .pure), (0x021a#32, none, .pure)] ++
       push8Trace 0x0380 1 c3A (w8OfNat a0) ++
       [(0x021c#32, none, .pure)] ++ c3AdvSetATrace 0x03fc c3Sp (bankSh b)) ++
      (c3DblIterTrace (nextBank3 b) st true ++
       [(0x028e#32, some (false, c3RaAddr, 4), .pure), (0x0290#32, none, .pure)]) := by
    unfold c3DblNTrace; cases calcAPre acc.x acc.zsq; dsimp only [c3DblLoopTrace]
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
  rw [htr]
  have ha0Lt : a0 < 2 ^ 256 := ecdh4Mul_lt _ _
  have hst := c3_mkDblStep_ok acc a0 false
  refine (c3_dbl_pre_exec b acc a0 1 ra hxLt hyLt ha0Lt rfl him hnt hnp hpc hsp
    hra ha0 hsh hz hzsq).trans
    (coreObsIoExec_pointwise fun c₁ im₁
      ⟨him1, hnt1, hnp1, hpc1, hsp1, hsh1, hcnt1, hra1, hz1, hy1, hpr1⟩ => ?_)
  refine (c3_dbl_iter_exec (nextBank3 b) st 1 (by decide)
    hst.1 hst.2.1 hst.2.2.1 hst.2.2.2.1 hst.2.2.2.2.1 hst.2.2.2.2.2.1 (hst.2.2.2.2.2.2.1 ha0Lt)
    hst.2.2.2.2.2.2.2.1 hst.2.2.2.2.2.2.2.2.1 hst.2.2.2.2.2.2.2.2.2.1
    hst.2.2.2.2.2.2.2.2.2.2.1 (fun h => absurd rfl h)
    him1 hnt1 hnp1 hpc1 hsp1 hsh1 hcnt1 hy1 hz1).trans
    (coreObsIoExec_pointwise fun c₂ im₂
      ⟨him2, hnt2, hnp2, hpc2, hsp2, hsh2, _, hz2, hzsq2, _, hpr2⟩ => ?_)
  have hrot : nextBank3 (nextBank3 b) = next2Bank3 b := by
    rcases fin3_cases b with rfl | rfl | rfl <;> rfl
  rw [hrot] at hsh2
  refine (c3_dbl_ret_exec ra him2 hnt2 hnp2 (by simpa using hpc2) hsp2
    ((hpr2 923 (by decide) (by decide)).trans hra1)).conseq (fun _ _ h => h)
    fun c' im' ⟨himEq, him', hnt', hnp', hpc', hsp'⟩ => ?_
  subst himEq
  exact ⟨him', hnt', hnp', hpc', hsp', hsh2, hz2, hzsq2, fun w hw h =>
    (hpr2 w hw (by omega)).trans (hpr1 w hw h)⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio
