/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.Core2Parts
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.StripKit

/-!
# Core 2 SafeGCD & Full Firmware Driver Verification (`Ecdh4Bio.Core2Driver`)

Completes end-to-end `CoreObsIoExec 2` verification of `p256_ecdh_4core_c2`:
1. `c2_sg_batch_exec`, `c2_sg_loop_exec`, and `c2_safegcd_exec` (`0x0108..0x01ae`).
2. `core2_full_exec` (`_start` `0x0000..0x0098`): all 10 stages through park at `0x0098`.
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
private theorem sgStateAt_20_f_pm1 {zFr : Nat} (hzLt : zFr < p256) (hzNz : zFr ≠ 0) :
    (sgStateAt zFr 20).f = 1 ∨ (sgStateAt zFr 20).f = -1 :=
  (divstep2_600_converges_p256_lazy (Nat.lt_trans hzLt p256_lt_pow256)
    (by rw [Nat.mod_eq_of_lt hzLt]; exact hzNz) rfl _ _ _ _ (sgStateAt_20_to_divstep2Iter zFr)).1

private theorem int_mod_mul_add_p256 (u v d e dv ev e0 : Int)
    (hd : d % (p256 : Int) = (dv * e0) % (p256 : Int))
    (he : e % (p256 : Int) = (ev * e0) % (p256 : Int)) :
    (u * d + v * e) % (p256 : Int) = ((u * dv + v * ev) * e0) % (p256 : Int) := by
  have hm1 : (u * d) % (p256 : Int) = (u * (dv * e0)) % (p256 : Int) := by
    rw [Int.mul_emod, hd, ← Int.mul_emod]
  have hm2 : (v * e) % (p256 : Int) = (v * (ev * e0)) % (p256 : Int) := by
    rw [Int.mul_emod, he, ← Int.mul_emod]
  rw [Int.add_emod, hm1, hm2, ← Int.add_emod]
  congr 1
  simp only [Int.add_mul, Int.mul_assoc]

private theorem c2_call_sgUpd {callPc : Nat} {ofs : Int64}
    (hjal : checkJalAt 2 callPc .ra ofs 4 = true)
    (htgt : (BitVec.ofNat 32 callPc + ofs.toBitVec.setWidth 32) &&& ~~~1#32 = 0x0ca8#32)
    (hret : (BitVec.ofNat 32 callPc + 4#32) &&& ~~~1#32 = BitVec.ofNat 32 (callPc + 4))
    {outPtr dPtr ePtr u v : BitVec 32} {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 2)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = BitVec.ofNat 32 callPc) (hsp : c₀.regs.get .sp = c2Sp)
    (ha0 : c₀.regs.get .a0 = outPtr) (ha1 : c₀.regs.get .a1 = dPtr)
    (ha2 : c₀.regs.get .a2 = ePtr) (hs0 : c₀.regs.get .s0 = u) (hs1 : c₀.regs.get .s1 = v)
    (hout : isCoreStackAddr 2 outPtr ∧ outPtr.toNat + 32 ≤ 0x1000) (hlo : 972 ≤ outPtr.toNat / 4)
    (hdLoc : isLocalWordAddr dPtr ∧ dPtr.toNat + 32 ≤ 0x1000)
    (heLoc : isLocalWordAddr ePtr ∧ ePtr.toNat + 32 ≤ 0x1000)
    (hdAl : dPtr = outPtr ∨ dPtr.toNat + 32 ≤ outPtr.toNat ∨ outPtr.toNat + 32 ≤ dPtr.toNat)
    (heAl : ePtr = outPtr ∨ ePtr.toNat + 32 ≤ outPtr.toNat ∨ outPtr.toNat + 32 ≤ ePtr.toNat)
    (huv : u.toInt.natAbs + v.toInt.natAbs ≤ 2 ^ 30) :
    CoreObsIoExec 2
      ((BitVec.ofNat 32 callPc, none, .pure) :: sgUpdateDePC2Trace outPtr dPtr ePtr)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 2) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = BitVec.ofNat 32 (callPc + 4) ∧ c'.regs.get .sp = c2Sp ∧
        ((imemReadFe8 im' outPtr).val : Int) % (p256 : Int) =
          (u.toInt * ((imemReadFe8 im₀ dPtr).val : Int) +
            v.toInt * ((imemReadFe8 im₀ ePtr).val : Int)) % (p256 : Int) ∧
        imemAgreeOutside im₀ im' (outPtr.toNat / 4) (outPtr.toNat / 4 + 8)) := by
  let r₀ := SRegs.ofCore c₀
  have hc0 : r₀.toCore (BitVec.ofNat 32 callPc) = c₀ := by
    rw [← hpc]
    exact SRegs.toCore_ofCore hnt hnp
  have hj := jalRaS_exec hjal r₀ im₀ (coreImemLoaded_of_imemMatchesImage 2 him) htgt hret
  refine (hj.conseq (fun c im ⟨hc, him0⟩ => ⟨hc.trans hc0.symm, him0⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨hc1, him1⟩ => ?_)
  subst hc1 him1
  refine (sgUpdateDeP_c2_exec (ra := BitVec.ofNat 32 (callPc + 4))
    (coreImemLoaded_of_imemMatchesImage 2 him) rfl rfl rfl (by exact ha0) (by exact ha1)
    (by exact ha2) (by exact hs0) (by exact hs1) rfl hout hdLoc heLoc hdAl heAl huv).conseq
    (fun _ _ h => h) fun c' im' ⟨_, hnt', hnp', hpc', hsp', _, _, _, _, hmod', hag'⟩ => ?_
  have hpcEq : BitVec.ofNat 32 (callPc + 4) &&& ~~~1#32 = BitVec.ofNat 32 (callPc + 4) := by
    rw [← hret]
    simpa [BitVec.and_self] using BitVec.and_assoc (BitVec.ofNat 32 callPc +
      4#32) (~~~1#32) (~~~1#32)
  rw [hpcEq] at hpc'
  exact ⟨c2_imem_preserve him hag' hlo, hnt', hnp', hpc', hsp'.trans hsp, hmod', hag'⟩

private theorem mkSgRunAux_batches (n zRaw e0 b : Nat) :
    let sb := sgStateAt (ecdh4Freeze zRaw) b
    let s30 := mDivstep2N 30 ⟨sb.m, sb.f, sb.g, SwarMat.id⟩
    (mkSgRunAux n zRaw e0).batches b =
      { mIn := sb.m, fIn := sb.f, gIn := sb.g,
        mOut := s30.m, fOut := s30.f, gOut := s30.g,
        u := BitVec.ofInt 32 s30.mat.u, v := BitVec.ofInt 32 s30.mat.v,
        q := BitVec.ofInt 32 s30.mat.q, r := BitVec.ofInt 32 s30.mat.r,
        f0Out := BitVec.ofInt 32 s30.f, g0Out := BitVec.ofInt 32 s30.g } := rfl

private theorem mkSgRun_batches (zRaw e0 b : Nat) :
    let sb := sgStateAt (ecdh4Freeze zRaw) b
    let s30 := mDivstep2N 30 ⟨sb.m, sb.f, sb.g, SwarMat.id⟩
    (mkSgRun zRaw e0).batches b =
      { mIn := sb.m, fIn := sb.f, gIn := sb.g,
        mOut := s30.m, fOut := s30.f, gOut := s30.g,
        u := BitVec.ofInt 32 s30.mat.u, v := BitVec.ofInt 32 s30.mat.v,
        q := BitVec.ofInt 32 s30.mat.q, r := BitVec.ofInt 32 s30.mat.r,
        f0Out := BitVec.ofInt 32 s30.f, g0Out := BitVec.ofInt 32 s30.g } := by
  rw [mkSgRun]
  exact mkSgRunAux_batches 20 zRaw e0 b

private theorem c2_sg_batch_exec (zRaw e0 b : Nat) (hb : b < 20)
    {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 2)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = 0x0140#32) (hsp : c₀.regs.get .sp = c2Sp)
    (hmW : im₀.readWord (BitVec.ofNat 10 1012) = BitVec.ofInt 32 (sgStateAt (ecdh4Freeze zRaw) b).m)
    (hfW : ((im₀.readWord (BitVec.ofNat 10 1014)).toNat : Int) % (2 ^ 30 : Int) =
      (sgStateAt (ecdh4Freeze zRaw) b).f % (2 ^ 30 : Int))
    (hgW : ((im₀.readWord (BitVec.ofNat 10 1015)).toNat : Int) % (2 ^ 30 : Int) =
      (sgStateAt (ecdh4Freeze zRaw) b).g % (2 ^ 30 : Int))
    (hcntW : im₀.readWord (BitVec.ofNat 10 1018) = BitVec.ofNat 32 (20 - b))
    (hdMod : ((imemReadFe8 im₀ c2P0).val : Int) % (p256 : Int) =
      ((sgStateAt (ecdh4Freeze zRaw) b).mat.v * (e0 : Int)) % (p256 : Int))
    (heMod : ((imemReadFe8 im₀ c2P1).val : Int) % (p256 : Int) =
      ((sgStateAt (ecdh4Freeze zRaw) b).mat.r * (e0 : Int)) % (p256 : Int)) :
    let sg := mkSgRun zRaw e0
    let sb := sgStateAt (ecdh4Freeze zRaw) b
    let s30 := mDivstep2N 30 ⟨sb.m, sb.f, sb.g, SwarMat.id⟩
    CoreObsIoExec 2 (c2SgBatchTrace sg b (decide (b = 19)))
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 2) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = (if b = 19 then 0x018e#32 else 0x0140#32) ∧ c'.regs.get .sp = c2Sp ∧
        im'.readWord (BitVec.ofNat 10 1008) = im₀.readWord (BitVec.ofNat 10 1008) ∧
        im'.readWord (BitVec.ofNat 10 1009) = im₀.readWord (BitVec.ofNat 10 1009) ∧
        im'.readWord (BitVec.ofNat 10 1011) = im₀.readWord (BitVec.ofNat 10 1011) ∧
        if b = 19 then
          c'.regs.get .s0 = BitVec.ofInt 32 s30.mat.u ∧
          c'.regs.get .s1 = BitVec.ofInt 32 s30.mat.v ∧
          (c'.regs.get .s0).toInt = s30.mat.u ∧ (c'.regs.get .s1).toInt = s30.mat.v ∧
          (c'.regs.get .s0).toInt.natAbs + (c'.regs.get .s1).toInt.natAbs ≤ 2 ^ 30 ∧
          ((imemReadFe8 im' c2P0).val : Int) % (p256 : Int) =
            (sb.mat.v * (e0 : Int)) % (p256 : Int) ∧
          ((imemReadFe8 im' c2P1).val : Int) % (p256 : Int) =
            (sb.mat.r * (e0 : Int)) % (p256 : Int)
        else
          im'.readWord (BitVec.ofNat 10 1012) =
            BitVec.ofInt 32 (sgStateAt (ecdh4Freeze zRaw) (b + 1)).m ∧
          ((im'.readWord (BitVec.ofNat 10 1014)).toNat : Int) % (2 ^ 30 : Int) =
            (sgStateAt (ecdh4Freeze zRaw) (b + 1)).f % (2 ^ 30 : Int) ∧
          ((im'.readWord (BitVec.ofNat 10 1015)).toNat : Int) % (2 ^ 30 : Int) =
            (sgStateAt (ecdh4Freeze zRaw) (b + 1)).g % (2 ^ 30 : Int) ∧
          im'.readWord (BitVec.ofNat 10 1018) = BitVec.ofNat 32 (20 - (b + 1)) ∧
          ((imemReadFe8 im' c2P0).val : Int) % (p256 : Int) =
            ((sgStateAt (ecdh4Freeze zRaw) (b + 1)).mat.v * (e0 : Int)) % (p256 : Int) ∧
          ((imemReadFe8 im' c2P1).val : Int) % (p256 : Int) =
            ((sgStateAt (ecdh4Freeze zRaw) (b + 1)).mat.r * (e0 : Int)) % (p256 : Int)) := by
  dsimp only
  let zFr := ecdh4Freeze zRaw
  let sb := sgStateAt zFr b
  have hbt := mkSgRun_batches zRaw e0 b
  dsimp only at hbt
  have hsucc := sgStateAt_succ zFr b
  dsimp only at hsucc
  have hds := fun c im => divstepsN_c2_exec (c₀ := c) (im₀ := im) (sp0 := c2Sp) (ra := 0x014c#32)
    (f0 := im₀.readWord (BitVec.ofNat 10 1014)) (g0 := im₀.readWord (BitVec.ofNat 10 1015))
    (m := sb.m) (f := sb.f) (g := sb.g)
  dsimp only at hds
  obtain ⟨s30, hs30⟩ : ∃ s, s = mDivstep2N 30 ⟨sb.m, sb.f, sb.g, SwarMat.id⟩ := ⟨_, rfl⟩
  rw [← hs30] at hbt hsucc hds ⊢
  unfold c2SgBatchTrace
  rw [hbt]
  simp only [List.cons_append, List.nil_append]
  -- 1. 0x0140..0x0146: lw a0, 0x70(sp); lw a1, 0x78(sp); lw a2, 0x7c(sp); li t2, 3
  let r₀ := SRegs.ofCore c₀
  have hc0Eq : r₀.toCore 0x0140#32 = c₀ := by rw [← hpc]; exact SRegs.toCore_ofCore hnt hnp
  have hr0sp : r₀.sp = c2Sp := hsp
  have h1 := (coreObsIoExec_of_slBlock4S c2_d_0140 r₀ im₀ []
    (coreImemLoaded_of_imemMatchesImage 2 him)
    (by
      simp [SLBlock4PreS, c2BSgDsArgs, Mini4PreS, execMini4S, SRegs.get, SRegs.set, hr0sp, c2Sp,
        isLocalWordAddr])).1
  dsimp only [evalSLBlock4S, c2BSgDsArgs, execMini4S, slBlockEndPc, evalImmOp4, SRegs.get,
    SRegs.set] at h1
  have ha70 : r₀.sp + BitVec.setWidth 32 (112 : Int64).toBitVec = 0x0fd0#32 := hr0sp ▸ c2_sp_add_112
  have ha78 : r₀.sp + BitVec.setWidth 32 (120 : Int64).toBitVec = 0x0fd8#32 := hr0sp ▸ c2_sp_add_120
  have ha7c : r₀.sp + BitVec.setWidth 32 (124 : Int64).toBitVec = 0x0fdc#32 := hr0sp ▸ c2_sp_add_124
  rw [ha70, ha78, ha7c] at h1
  simp only [show (0x0fd0#32 : BitVec 32).extractLsb' 2 10 = BitVec.ofNat 10 1012 by decide,
    show (0x0fd8#32 : BitVec 32).extractLsb' 2 10 = BitVec.ofNat 10 1014 by decide,
    show (0x0fdc#32 : BitVec 32).extractLsb' 2 10 = BitVec.ofNat 10 1015 by decide, hmW] at h1
  refine (h1.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc0Eq.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨hc1, rfl⟩ => ?_)
  subst hc1
  -- 2. 0x0148: jal divsteps_n
  refine (jalRaS_exec c2_j_0148 _ im₁ (coreImemLoaded_of_imemMatchesImage 2 him)
    (tgtPc := 0x0c1c) (by decide) (by decide)).trans
    (coreObsIoExec_pointwise fun c₂ im₂ ⟨hc2, rfl⟩ => ?_)
  subst hc2
  refine (hds _ im₂ (coreImemLoaded_of_imemMatchesImage 2 him) rfl rfl rfl rfl rfl rfl
    (by simp [SRegs.toCore, BioRegs.get])
    (by exact hr0sp) rfl (by decide) (by decide) c2_stack_980
    (sgStateAt_m_bound zFr b (by omega)) hfW hgW).trans
    (coreObsIoExec_pointwise fun c₃ im₃
      ⟨_, hnt3, hnp3, hpc3, hsp3, _, ha0_3, hs0_3, hs1_3, ht0_3, ht1_3,
       hs0I, hs1I, ht0I, ht1I, huvB, hqrB, hag3⟩ => ?_)
  have hag3' : imemAgreeOutside im₂ im₃ 980 981 := hag3
  have him3 : ImemMatchesImage im₃ (imgOfCore 2) := c2_imem_preserve him hag3' (by decide)
  have hpc3' : c₃.pc = 0x014c#32 := by simpa using hpc3
  have hd3 : imemReadFe8 im₃ c2P0 = imemReadFe8 im₂ c2P0 :=
    imemReadFe8_of_agreeOutside hag3' (by decide) (by decide) (.inr (by decide))
  have he3 : imemReadFe8 im₃ c2P1 = imemReadFe8 im₂ c2P1 :=
    imemReadFe8_of_agreeOutside hag3' (by decide) (by decide) (.inr (by decide))
  have h08_3 : im₃.readWord (BitVec.ofNat 10 1008) = im₂.readWord (BitVec.ofNat 10 1008) :=
    hag3' 1008 (by decide) (.inr (by decide))
  have h09_3 : im₃.readWord (BitVec.ofNat 10 1009) = im₂.readWord (BitVec.ofNat 10 1009) :=
    hag3' 1009 (by decide) (.inr (by decide))
  have h11_3 : im₃.readWord (BitVec.ofNat 10 1011) = im₂.readWord (BitVec.ofNat 10 1011) :=
    hag3' 1011 (by decide) (.inr (by decide))
  have hcnt3 : im₃.readWord (BitVec.ofNat 10 1018) = BitVec.ofNat 32 (20 - b) :=
    (hag3' 1018 (by decide) (.inr (by decide))).trans hcntW
  -- 3. 0x014c..0x015a: store m, t0, t1; push u, v to F3; dec cnt
  let r₃ := SRegs.ofCore c₃
  have hc3Eq : r₃.toCore 0x014c#32 = c₃ := by rw [← hpc3']; exact SRegs.toCore_ofCore hnt3 hnp3
  have hr3sp : r₃.sp = c2Sp := hsp3
  have hr3a0 : r₃.a0 = BitVec.ofInt 32 s30.m := ha0_3
  have hr3s0 : r₃.s0 = BitVec.ofInt 32 s30.mat.u := hs0_3
  have hr3s1 : r₃.s1 = BitVec.ofInt 32 s30.mat.v := hs1_3
  have hr3t0 : r₃.t0 = BitVec.ofInt 32 s30.mat.q := ht0_3
  have hr3t1 : r₃.t1 = BitVec.ofInt 32 s30.mat.r := ht1_3
  have h4 := (coreObsIoExec_of_slBlock4S c2_d_014c r₃ im₃ []
    (coreImemLoaded_of_imemMatchesImage 2 him3)
    (by
      dsimp only [SLBlock4PreS, c2BSgPostDs, Mini4PreS, execMini4S, SRegs.get, SRegs.set]
      rw [hr3sp, c2_sp_add_112, c2_sp_add_128, c2_sp_add_132, c2_sp_add_136]
      refine ⟨?_, ?_, ?_, trivial, trivial, ?_, trivial, ?_, trivial⟩
      · unfold isCoreStackAddr coreStackBase; decide
      · unfold isCoreStackAddr coreStackBase; decide
      · unfold isCoreStackAddr coreStackBase; decide
      · unfold isLocalWordAddr; decide
      · unfold isCoreStackAddr coreStackBase; decide)).1
  dsimp only [evalSLBlock4S, c2BSgPostDs, execMini4S, slBlockEndPc, evalImmOp4, SRegs.get,
    SRegs.set] at h4
  have ha70_3 : r₃.sp + BitVec.setWidth 32 (112 : Int64).toBitVec = 0x0fd0#32 :=
    hr3sp ▸ c2_sp_add_112
  have ha80_3 : r₃.sp + BitVec.setWidth 32 (128 : Int64).toBitVec = 0x0fe0#32 :=
    hr3sp ▸ c2_sp_add_128
  have ha84_3 : r₃.sp + BitVec.setWidth 32 (132 : Int64).toBitVec = 0x0fe4#32 :=
    hr3sp ▸ c2_sp_add_132
  have ha88_3 : r₃.sp + BitVec.setWidth 32 (136 : Int64).toBitVec = 0x0fe8#32 :=
    hr3sp ▸ c2_sp_add_136
  rw [ha70_3, ha80_3, ha84_3, ha88_3] at h4
  simp only [show (0x0fd0#32 : BitVec 32).extractLsb' 2 10 = BitVec.ofNat 10 1012 by decide,
    show (0x0fe0#32 : BitVec 32).extractLsb' 2 10 = BitVec.ofNat 10 1016 by decide,
    show (0x0fe4#32 : BitVec 32).extractLsb' 2 10 = BitVec.ofNat 10 1017 by decide,
    show (0x0fe8#32 : BitVec 32).extractLsb' 2 10 = BitVec.ofNat 10 1018 by decide,
    hr3a0, hr3s0, hr3s1, hr3t0, hr3t1] at h4
  let im4a := im₃.writeWord (BitVec.ofNat 10 1012) (BitVec.ofInt 32 s30.m)
  let im4b := im4a.writeWord (BitVec.ofNat 10 1016) (BitVec.ofInt 32 s30.mat.q)
  let im4c := im4b.writeWord (BitVec.ofNat 10 1017) (BitVec.ofInt 32 s30.mat.r)
  have hcnt4c : im4c.readWord (BitVec.ofNat 10 1018) = BitVec.ofNat 32 (20 - b) := by
    have g3 := c2_writeWord_agree im4b 1017 (BitVec.ofInt 32 s30.mat.r) (by decide) 1018 (by decide)
      (.inr (by decide))
    have g2 := c2_writeWord_agree im4a 1016 (BitVec.ofInt 32 s30.mat.q) (by decide) 1018 (by decide)
      (.inr (by decide))
    have g1 := c2_writeWord_agree im₃ 1012 (BitVec.ofInt 32 s30.m) (by decide) 1018 (by decide)
      (.inr (by decide))
    exact g3.trans (g2.trans (g1.trans hcnt3))
  have hdec4 : im4c.readWord (BitVec.ofNat 10 1018) + BitVec.setWidth 32 (-1 : Int64).toBitVec =
      BitVec.ofNat 32 (20 - (b + 1)) := by
    rw [hcnt4c, bv32_int64_neg1, show 20 - (b + 1) = (20 - b) - 1 by omega]
    exact bv32_add_neg1 (by omega) (by omega)
  change CoreObsIoExec 2 _ _ (fun c0 im0 => c0 = _ ∧ im0 = im4c.writeWord _ _) at h4
  rw [hdec4] at h4
  let im4 := im4c.writeWord (BitVec.ofNat 10 1018) (BitVec.ofNat 32 (20 - (b + 1)))
  have hag4 : imemAgreeOutside im₃ im4 1012 1019 := by
    intro w hw hout
    have g4 := c2_writeWord_agree im4c 1018 (BitVec.ofNat 32 (20 -
      (b + 1))) (by decide) w hw (by omega)
    have g3 := c2_writeWord_agree im4b 1017 (BitVec.ofInt 32 s30.mat.r) (by decide) w hw (by omega)
    have g2 := c2_writeWord_agree im4a 1016 (BitVec.ofInt 32 s30.mat.q) (by decide) w hw (by omega)
    have g1 := c2_writeWord_agree im₃ 1012 (BitVec.ofInt 32 s30.m) (by decide) w hw (by omega)
    exact g4.trans (g3.trans (g2.trans g1))
  have him4 : ImemMatchesImage im4 (imgOfCore 2) := c2_imem_preserve him3 hag4 (by decide)
  have hd4 : imemReadFe8 im4 c2P0 = imemReadFe8 im₂ c2P0 :=
    (imemReadFe8_of_agreeOutside hag4 (by decide) (by decide) (.inl (by decide))).trans hd3
  have he4 : imemReadFe8 im4 c2P1 = imemReadFe8 im₂ c2P1 :=
    (imemReadFe8_of_agreeOutside hag4 (by decide) (by decide) (.inl (by decide))).trans he3
  have h08_4 : im4.readWord (BitVec.ofNat 10 1008) = im₂.readWord (BitVec.ofNat 10 1008) :=
    (hag4 1008 (by decide) (.inl (by decide))).trans h08_3
  have h09_4 : im4.readWord (BitVec.ofNat 10 1009) = im₂.readWord (BitVec.ofNat 10 1009) :=
    (hag4 1009 (by decide) (.inl (by decide))).trans h09_3
  have h11_4 : im4.readWord (BitVec.ofNat 10 1011) = im₂.readWord (BitVec.ofNat 10 1011) :=
    (hag4 1011 (by decide) (.inl (by decide))).trans h11_3
  have hm4 : im4.readWord (BitVec.ofNat 10 1012) = BitVec.ofInt 32 s30.m := by
    have g4 := c2_writeWord_agree im4c 1018 (BitVec.ofNat 32 (20 -
      (b + 1))) (by decide) 1012 (by decide) (.inl (by decide))
    have g3 := c2_writeWord_agree im4b 1017 (BitVec.ofInt 32 s30.mat.r) (by decide) 1012 (by decide)
      (.inl (by decide))
    have g2 := c2_writeWord_agree im4a 1016 (BitVec.ofInt 32 s30.mat.q) (by decide) 1012 (by decide)
      (.inl (by decide))
    exact g4.trans (g3.trans (g2.trans (WordMem.readWord_writeWord_same ..)))
  have hq4 : im4.readWord (BitVec.ofNat 10 1016) = BitVec.ofInt 32 s30.mat.q := by
    have g4 := c2_writeWord_agree im4c 1018 (BitVec.ofNat 32 (20 -
      (b + 1))) (by decide) 1016 (by decide) (.inl (by decide))
    have g3 := c2_writeWord_agree im4b 1017 (BitVec.ofInt 32 s30.mat.r) (by decide) 1016 (by decide)
      (.inl (by decide))
    exact g4.trans (g3.trans (WordMem.readWord_writeWord_same ..))
  have hr4 : im4.readWord (BitVec.ofNat 10 1017) = BitVec.ofInt 32 s30.mat.r := by
    have g4 := c2_writeWord_agree im4c 1018 (BitVec.ofNat 32 (20 -
      (b + 1))) (by decide) 1017 (by decide) (.inl (by decide))
    exact g4.trans (WordMem.readWord_writeWord_same ..)
  have hcnt4 : im4.readWord (BitVec.ofNat 10 1018) = BitVec.ofNat 32 (20 - (b + 1)) :=
    WordMem.readWord_writeWord_same ..
  refine (h4.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc3Eq.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₄ im₄ ⟨hc4, him4Eq⟩ => ?_)
  subst hc4 him4Eq
  -- 4. 0x015c: beqz a3, 0x018e
  let r₄ : SRegs :=
    { r₃ with
      t0 := BitVec.ofInt 32 s30.mat.q, t1 := BitVec.ofInt 32 s30.mat.r,
      s0 := BitVec.ofInt 32 s30.mat.u, s1 := BitVec.ofInt 32 s30.mat.v,
      a0 := BitVec.ofInt 32 s30.m, a3 := BitVec.ofNat 32 (20 - (b + 1)) }
  by_cases hlast : b = 19
  · subst hlast
    simp only [decide_true, ↓reduceIte]
    refine (branchS_exec c2_b_015c r₄ im4 (coreImemLoaded_of_imemMatchesImage 2 him4)
      (taken := true) (nextPc := 0x018e)
      (by simp [evalBrCond, SRegs.get, r₄]) (by decide)).conseq
      (fun _ _ h => h) fun c' im' ⟨hc', him'⟩ => ?_
    subst hc' him'
    refine ⟨him4, rfl, rfl, rfl, hr3sp, h08_4, h09_4, h11_4, ?_⟩
    exact ⟨rfl, rfl, by change (BitVec.ofInt 32 s30.mat.u).toInt = _; rw [← hs0_3]; exact hs0I,
      by change (BitVec.ofInt 32 s30.mat.v).toInt = _; rw [← hs1_3]; exact hs1I,
      by change (BitVec.ofInt 32 s30.mat.u).toInt.natAbs +
           (BitVec.ofInt 32 s30.mat.v).toInt.natAbs ≤ 2 ^ 30
         rw [← hs0_3, ← hs1_3]; exact huvB,
      by rw [hd4]; exact hdMod, by rw [he4]; exact heMod⟩
  · simp only [hlast, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hne0 : BitVec.ofNat 32 (19 - b) ≠ 0#32 := by
      intro heq
      have := congrArg BitVec.toNat heq
      simp [BitVec.toNat_ofNat] at this
      omega
    refine (branchS_exec c2_b_015c r₄ im4 (coreImemLoaded_of_imemMatchesImage 2 him4)
      (taken := false) (nextPc := 0x015e)
      (by simp [evalBrCond, SRegs.get, r₄, hne0]) (by decide)).trans
      (coreObsIoExec_pointwise fun c₅ im₅ ⟨hc5, him5⟩ => ?_)
    subst hc5 him5
    -- 5. 0x015e..0x0166: push q, r to F3; setup sg_update_de_p(c2P2, c2P0, c2P1)
    have h5 := (coreObsIoExec_of_slBlock4S c2_d_015e r₄ im4 []
      (coreImemLoaded_of_imemMatchesImage 2 him4) (by simp [SLBlock4PreS, c2BSgUpdD, Mini4PreS])).1
    dsimp only [evalSLBlock4S, c2BSgUpdD, execMini4S, slBlockEndPc, evalImmOp4, evalBinOp4,
      SRegs.get, SRegs.set, r₄] at h5
    refine h5.trans (coreObsIoExec_pointwise fun c₆ im₆ ⟨hc6, him6⟩ => ?_)
    subst hc6 him6
    -- 6. 0x0168: jal sg_update_de_p (c2P2, c2P0, c2P1, u, v)
    refine (c2_call_sgUpd c2_j_0168 (by decide) (by decide)
      (outPtr := c2P2) (dPtr := c2P0) (ePtr := c2P1)
      (u := BitVec.ofInt 32 s30.mat.u) (v := BitVec.ofInt 32 s30.mat.v)
      him4 rfl rfl rfl (by exact hr3sp)
      (by simp [SRegs.toCore, BioRegs.get, hr3sp, c2Sp, c2P2])
      (by simp [SRegs.toCore, BioRegs.get, hr3sp, c2Sp, c2P0])
      (by simp [SRegs.toCore, BioRegs.get, hr3sp, c2Sp, c2P1])
      rfl rfl
      c2_stack_p2 (by decide) c2_local_p0 c2_local_p1
      (by right; left; decide) (by right; left; decide)
      (by rw [← hs0_3, ← hs1_3]; exact huvB)).trans
      (coreObsIoExec_pointwise fun c₇ im₇ ⟨him7, hnt7, hnp7, hpc7, hsp7, hdNewMod, hag7⟩ => ?_)
    have hD2Mod : ((imemReadFe8 im₇ c2P2).val : Int) % (p256 : Int) =
        ((sgStateAt zFr (b + 1)).mat.v * (e0 : Int)) % (p256 : Int) := by
      rw [hdNewMod, hd4, he4, ← hs0_3, ← hs1_3, hs0I, hs1I, hsucc]
      exact int_mod_mul_add_p256 s30.mat.u s30.mat.v _ _ sb.mat.v sb.mat.r e0 hdMod heMod
    have hd7 : imemReadFe8 im₇ c2P0 = imemReadFe8 im₂ c2P0 :=
      (imemReadFe8_of_agreeOutside hag7 (by decide) (by decide) (.inl (by decide))).trans hd4
    have he7 : imemReadFe8 im₇ c2P1 = imemReadFe8 im₂ c2P1 :=
      (imemReadFe8_of_agreeOutside hag7 (by decide) (by decide) (.inl (by decide))).trans he4
    have h08_7 : im₇.readWord (BitVec.ofNat 10 1008) = im₂.readWord (BitVec.ofNat 10 1008) :=
      (hag7 1008 (by decide) (.inr (by decide))).trans h08_4
    have h09_7 : im₇.readWord (BitVec.ofNat 10 1009) = im₂.readWord (BitVec.ofNat 10 1009) :=
      (hag7 1009 (by decide) (.inr (by decide))).trans h09_4
    have h11_7 : im₇.readWord (BitVec.ofNat 10 1011) = im₂.readWord (BitVec.ofNat 10 1011) :=
      (hag7 1011 (by decide) (.inr (by decide))).trans h11_4
    have hm7 : im₇.readWord (BitVec.ofNat 10 1012) = BitVec.ofInt 32 s30.m :=
      (hag7 1012 (by decide) (.inr (by decide))).trans hm4
    have hq7 : im₇.readWord (BitVec.ofNat 10 1016) = BitVec.ofInt 32 s30.mat.q :=
      (hag7 1016 (by decide) (.inr (by decide))).trans hq4
    have hr7 : im₇.readWord (BitVec.ofNat 10 1017) = BitVec.ofInt 32 s30.mat.r :=
      (hag7 1017 (by decide) (.inr (by decide))).trans hr4
    have hcnt7 : im₇.readWord (BitVec.ofNat 10 1018) = BitVec.ofNat 32 (20 - (b + 1)) :=
      (hag7 1018 (by decide) (.inr (by decide))).trans hcnt4
    -- 7. 0x016c..0x0174: lw s0, 0x80(sp); lw s1, 0x84(sp); setup sg_update_de_p(c2P1, c2P0, c2P1)
    let r₇ := SRegs.ofCore c₇
    have hc7Eq : r₇.toCore 0x016c#32 = c₇ := by rw [← hpc7]; exact SRegs.toCore_ofCore hnt7 hnp7
    have hr7sp : r₇.sp = c2Sp := hsp7
    have h7 := (coreObsIoExec_of_slBlock4S c2_d_016c r₇ im₇ []
      (coreImemLoaded_of_imemMatchesImage 2 him7)
      (by
        simp [SLBlock4PreS, c2BSgUpdE, Mini4PreS, execMini4S, SRegs.get, SRegs.set, hr7sp, c2Sp,
          isLocalWordAddr])).1
    dsimp only [evalSLBlock4S, c2BSgUpdE, execMini4S, slBlockEndPc, evalImmOp4, evalBinOp4,
      SRegs.get, SRegs.set] at h7
    have ha80_7 : r₇.sp + BitVec.setWidth 32 (128 : Int64).toBitVec = 0x0fe0#32 :=
      hr7sp ▸ c2_sp_add_128
    have ha84_7 : r₇.sp + BitVec.setWidth 32 (132 : Int64).toBitVec = 0x0fe4#32 :=
      hr7sp ▸ c2_sp_add_132
    rw [ha80_7, ha84_7] at h7
    simp only [show (0x0fe0#32 : BitVec 32).extractLsb' 2 10 = BitVec.ofNat 10 1016 by decide,
      show (0x0fe4#32 : BitVec 32).extractLsb' 2 10 = BitVec.ofNat 10 1017 by decide, hq7,
        hr7] at h7
    refine (h7.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc7Eq.symm, himx⟩) fun _ _ h => h).trans
      (coreObsIoExec_pointwise fun c₈ im₈ ⟨hc8, him8⟩ => ?_)
    subst hc8
    rw [him8]
    -- 8. 0x0176: jal sg_update_de_p (c2P1, c2P0, c2P1, q, r)
    refine (c2_call_sgUpd c2_j_0176 (by decide) (by decide)
      (outPtr := c2P1) (dPtr := c2P0) (ePtr := c2P1)
      (u := BitVec.ofInt 32 s30.mat.q) (v := BitVec.ofInt 32 s30.mat.r)
      him7 rfl rfl rfl (by exact hr7sp)
      (by simp [SRegs.toCore, BioRegs.get, hr7sp, c2Sp, c2P1])
      (by simp [SRegs.toCore, BioRegs.get, hr7sp, c2Sp, c2P0])
      (by simp [SRegs.toCore, BioRegs.get, hr7sp, c2Sp, c2P1])
      rfl rfl c2_stack_p1 (by decide) c2_local_p0 c2_local_p1
      (by right; left; decide) (.inl rfl)
      (by rw [← ht0_3, ← ht1_3]; exact hqrB)).trans
      (coreObsIoExec_pointwise fun c₉ im₉ ⟨him9, hnt9, hnp9, hpc9, hsp9, heNewMod, hag9⟩ => ?_)
    have hE2Mod : ((imemReadFe8 im₉ c2P1).val : Int) % (p256 : Int) =
        ((sgStateAt zFr (b + 1)).mat.r * (e0 : Int)) % (p256 : Int) := by
      rw [heNewMod, hd7, he7, ← ht0_3, ← ht1_3, ht0I, ht1I, hsucc]
      exact int_mod_mul_add_p256 s30.mat.q s30.mat.r _ _ sb.mat.v sb.mat.r e0 hdMod heMod
    have hD2_9 : imemReadFe8 im₉ c2P2 = imemReadFe8 im₇ c2P2 :=
      imemReadFe8_of_agreeOutside hag9 (by decide) (by decide) (.inr (by decide))
    have h08_9 : im₉.readWord (BitVec.ofNat 10 1008) = im₂.readWord (BitVec.ofNat 10 1008) :=
      (hag9 1008 (by decide) (.inr (by decide))).trans h08_7
    have h09_9 : im₉.readWord (BitVec.ofNat 10 1009) = im₂.readWord (BitVec.ofNat 10 1009) :=
      (hag9 1009 (by decide) (.inr (by decide))).trans h09_7
    have h11_9 : im₉.readWord (BitVec.ofNat 10 1011) = im₂.readWord (BitVec.ofNat 10 1011) :=
      (hag9 1011 (by decide) (.inr (by decide))).trans h11_7
    have hm9 : im₉.readWord (BitVec.ofNat 10 1012) = BitVec.ofInt 32 s30.m :=
      (hag9 1012 (by decide) (.inr (by decide))).trans hm7
    have hcnt9 : im₉.readWord (BitVec.ofNat 10 1018) = BitVec.ofNat 32 (20 - (b + 1)) :=
      (hag9 1018 (by decide) (.inr (by decide))).trans hcnt7
    -- 9. 0x017a..0x0180: copy_w(c2P2, c2P0, 8)
    let r₉ := SRegs.ofCore c₉
    have hc9Eq : r₉.toCore 0x017a#32 = c₉ := by rw [← hpc9]; exact SRegs.toCore_ofCore hnt9 hnp9
    have hr9sp : r₉.sp = c2Sp := hsp9
    have h9 := (coreObsIoExec_of_slBlock4S c2_d_017a r₉ im₉ []
      (coreImemLoaded_of_imemMatchesImage 2 him9) (by simp [SLBlock4PreS, c2BSgCopyD, Mini4PreS])).1
    dsimp only [evalSLBlock4S, c2BSgCopyD, execMini4S, slBlockEndPc, evalImmOp4, evalBinOp4,
      SRegs.get, SRegs.set] at h9
    refine (h9.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc9Eq.symm, himx⟩) fun _ _ h => h).trans
      (coreObsIoExec_pointwise fun c₁₀ im₁₀ ⟨hc10, him10⟩ => ?_)
    subst hc10
    rw [him10]
    refine (jalRaS_exec c2_j_0180 _ im₉ (coreImemLoaded_of_imemMatchesImage 2 him9)
      (tgtPc := 0x0d8c) (by decide) (by decide)).trans
      (coreObsIoExec_pointwise fun c₁₁ im₁₁ ⟨hc11, him11⟩ => ?_)
    subst hc11
    rw [him11]
    refine (copyW_exec c2_copyW_cert (src := c2P2) (dst := c2P0) (ra := 0x0184#32) (n := 8)
      (coreImemLoaded_of_imemMatchesImage 2 him9) rfl rfl rfl
      (by simp [SRegs.toCore, BioRegs.get, hr9sp, c2Sp, c2P2])
      (by simp [SRegs.toCore, BioRegs.get, hr9sp, c2Sp, c2P0])
      (by simp [SRegs.toCore, BioRegs.get]) rfl (by decide) (by decide)
      c2_local_p2 c2_stack_p0 (.inr (by decide))).trans
      (coreObsIoExec_pointwise fun c₁₂ im₁₂ ⟨_, hnt12, hnp12, hpc12, hpres12, hcp12, hag12⟩ => ?_)
    have him12 : ImemMatchesImage im₁₂ (imgOfCore 2) := c2_imem_preserve him9 hag12 (by decide)
    have hpc12' : c₁₂.pc = 0x0184#32 := by simpa using hpc12
    have hsp12 : c₁₂.regs.get .sp = c2Sp := (hpres12 .sp (by decide) (by simp)).trans hr9sp
    have hD12 : imemReadFe8 im₁₂ c2P0 = imemReadFe8 im₇ c2P2 := by
      apply fe8_eq_of_val_eq
      rw [fe8_val_eq_ecdh4WordsVal, imemReadFe8_toList, hcp12, ← imemReadFe8_toList,
        ← fe8_val_eq_ecdh4WordsVal, hD2_9]
    have hE12 : imemReadFe8 im₁₂ c2P1 = imemReadFe8 im₉ c2P1 :=
      imemReadFe8_of_agreeOutside hag12 (by decide) (by decide) (.inr (by decide))
    have h08_12 : im₁₂.readWord (BitVec.ofNat 10 1008) = im₂.readWord (BitVec.ofNat 10 1008) :=
      (hag12 1008 (by decide) (.inr (by decide))).trans h08_9
    have h09_12 : im₁₂.readWord (BitVec.ofNat 10 1009) = im₂.readWord (BitVec.ofNat 10 1009) :=
      (hag12 1009 (by decide) (.inr (by decide))).trans h09_9
    have h11_12 : im₁₂.readWord (BitVec.ofNat 10 1011) = im₂.readWord (BitVec.ofNat 10 1011) :=
      (hag12 1011 (by decide) (.inr (by decide))).trans h11_9
    have hm12 : im₁₂.readWord (BitVec.ofNat 10 1012) = BitVec.ofInt 32 s30.m :=
      (hag12 1012 (by decide) (.inr (by decide))).trans hm9
    have hcnt12 : im₁₂.readWord (BitVec.ofNat 10 1018) = BitVec.ofNat 32 (20 - (b + 1)) :=
      (hag12 1018 (by decide) (.inr (by decide))).trans hcnt9
    -- 10. 0x0184..0x018a: pop f0Out, g0Out from F2 and store to 0x0fd8, 0x0fdc; 0x018c: j 0x0140
    let r₁₂ := SRegs.ofCore c₁₂
    have hc12Eq : r₁₂.toCore 0x0184#32 = c₁₂ := by
      rw [← hpc12']; exact SRegs.toCore_ofCore hnt12 hnp12
    have hr12sp : r₁₂.sp = c2Sp := hsp12
    have h12 := (coreObsIoExec_of_slBlock4S c2_d_0184 r₁₂ im₁₂
      [BitVec.ofInt 32 s30.f, BitVec.ofInt 32 s30.g]
      (coreImemLoaded_of_imemMatchesImage 2 him12)
      (by
        dsimp only [SLBlock4PreS, c2BSgPopFg, Mini4PreS, execMini4S, SRegs.get, SRegs.set]
        rw [hr12sp, c2_sp_add_120, c2_sp_add_124]
        refine ⟨by simp, by simp, ?_, ?_, trivial⟩
        · unfold isCoreStackAddr coreStackBase; decide
        · unfold isCoreStackAddr coreStackBase; decide)).1
    dsimp only [evalSLBlock4S, c2BSgPopFg, execMini4S, slBlockEndPc, SRegs.get, SRegs.set,
      List.headD, List.tail] at h12
    have ha78_12 : r₁₂.sp + BitVec.setWidth 32 (120 : Int64).toBitVec = 0x0fd8#32 :=
      hr12sp ▸ c2_sp_add_120
    have ha7c_12 : r₁₂.sp + BitVec.setWidth 32 (124 : Int64).toBitVec = 0x0fdc#32 :=
      hr12sp ▸ c2_sp_add_124
    rw [ha78_12, ha7c_12] at h12
    simp only [show (0x0fd8#32 : BitVec 32).extractLsb' 2 10 = BitVec.ofNat 10 1014 by decide,
      show (0x0fdc#32 : BitVec 32).extractLsb' 2 10 = BitVec.ofNat 10 1015 by decide] at h12
    refine (h12.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc12Eq.symm, himx⟩) fun _ _ h => h).trans
      (coreObsIoExec_pointwise fun c₁₃ im₁₃ ⟨hc13, him13⟩ => ?_)
    subst hc13 him13
    let imF1 := im₁₂.writeWord (BitVec.ofNat 10 1014) (BitVec.ofInt 32 s30.f)
    let imF := imF1.writeWord (BitVec.ofNat 10 1015) (BitVec.ofInt 32 s30.g)
    have hagF : imemAgreeOutside im₁₂ imF 1014 1016 := by
      intro w hw hout
      exact (c2_writeWord_agree imF1 1015 (BitVec.ofInt 32 s30.g) (by decide) w hw (by omega)).trans
        (c2_writeWord_agree im₁₂ 1014 (BitVec.ofInt 32 s30.f) (by decide) w hw (by omega))
    have himF : ImemMatchesImage imF (imgOfCore 2) := c2_imem_preserve him12 hagF (by decide)
    refine (jal0S_exec c2_j_018c _ imF (coreImemLoaded_of_imemMatchesImage 2 himF)
      (tgtPc := 0x0140) (by decide)).conseq (fun _ _ h => h) fun c' im' ⟨hc', him'⟩ => ?_
    subst hc' him'
    refine ⟨himF, rfl, rfl, rfl, hr12sp,
      (hagF 1008 (by decide) (.inl (by decide))).trans h08_12,
      (hagF 1009 (by decide) (.inl (by decide))).trans h09_12,
      (hagF 1011 (by decide) (.inl (by decide))).trans h11_12, ?_⟩
    have hfF : imF.readWord (BitVec.ofNat 10 1014) = BitVec.ofInt 32 s30.f :=
      (c2_writeWord_agree imF1 1015 (BitVec.ofInt 32 s30.g) (by decide) 1014 (by decide)
        (.inl (by decide))).trans
        (WordMem.readWord_writeWord_same ..)
    have hgF : imF.readWord (BitVec.ofNat 10 1015) = BitVec.ofInt 32 s30.g :=
      WordMem.readWord_writeWord_same ..
    have hDF : imemReadFe8 imF c2P0 = imemReadFe8 im₇ c2P2 :=
      (imemReadFe8_of_agreeOutside hagF (by decide) (by decide) (.inl (by decide))).trans hD12
    have hEF : imemReadFe8 imF c2P1 = imemReadFe8 im₉ c2P1 :=
      (imemReadFe8_of_agreeOutside hagF (by decide) (by decide) (.inl (by decide))).trans hE12
    refine ⟨?_, ?_, ?_, (hagF 1018 (by decide) (.inr (by decide))).trans hcnt12, ?_, ?_⟩
    · rw [(hagF 1012 (by decide) (.inl (by decide))).trans hm12, hsucc]
    · rw [hfF, hsucc]; exact bv32_ofInt_mod_pow30 s30.f
    · rw [hgF, hsucc]; exact bv32_ofInt_mod_pow30 s30.g
    · rw [hDF]; exact hD2Mod
    · rw [hEF]; exact hE2Mod

private theorem sg_cneg_eq_dOut {zRaw e0 dFr : Nat}
    (hzNz : ecdh4Freeze zRaw ≠ 0)
    (he0 : (2 ^ safeGcdSteps600 * e0) % p256 ≠ 0)
    (hdFrLt : dFr < p256)
    (hdFrMod : (dFr : Int) % (p256 : Int) =
      ((sgStateAt (ecdh4Freeze zRaw) 20).mat.v * (e0 : Int)) % (p256 : Int)) :
    (if ((if (sgStateAt (ecdh4Freeze zRaw) 20).f < 0
      then (0xffffffff#32 : BitVec 32) else 0#32) >>> 31) = 1#32
     then p256 - dFr else dFr) = (mkSgRun zRaw e0).dOut := by
  let zFr := ecdh4Freeze zRaw
  let s := sgStateAt zFr 20
  have hzLt : zFr < p256 := ecdh4Freeze_lt zRaw
  have hpN : 0 < p256 := Nat.lt_of_le_of_lt (Nat.zero_le _) (ecdh4Freeze_lt 0)
  have hfPm : s.f = 1 ∨ s.f = -1 := sgStateAt_20_f_pm1 hzLt hzNz
  have hdOutEq : (mkSgRun zRaw e0).dOut =
      ((s.f * s.mat.v * (e0 : Int)).emod (p256 : Int)).toNat := mkSgRun_dOut zRaw e0
  rw [hdOutEq]
  have hdPos : 0 < dFr := by
    cases Nat.eq_zero_or_pos dFr with
    | inr h => exact h
    | inl hd0 =>
      exfalso
      rw [hd0] at hdFrMod
      have hvm0 : (s.mat.v * (e0 : Int)) % (p256 : Int) = 0 := by simpa using hdFrMod.symm
      have hid := divstep2_600_mod_identity p256_odd
        (Nat.mod_mod (2 ^ safeGcdSteps600 * e0) p256).symm
        (sgStateAt_20_to_divstep2Iter zFr) hfPm
      have hmul0 : (s.f * s.mat.v * (e0 : Int) * (zFr : Int)) % (p256 : Int) = 0 := by
        have hre : s.f * s.mat.v * (e0 : Int) * (zFr : Int) =
            (s.mat.v * (e0 : Int)) * (s.f * (zFr : Int)) := by grind
        rw [hre, Int.mul_emod, hvm0, Int.zero_mul, Int.zero_emod]
      rw [hmul0] at hid
      have hmodLt : ((2 ^ safeGcdSteps600 * e0) % p256) < p256 := Nat.mod_lt _ hpN
      have hzero : ((2 ^ safeGcdSteps600 * e0) % p256 : Int) = 0 := by
        have h1 : (((2 ^ safeGcdSteps600 * e0) % p256 : Nat) : Int) % (p256 : Int) =
            (((2 ^ safeGcdSteps600 * e0) % p256 : Nat) : Int) :=
          Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hmodLt)
        rw [h1] at hid
        exact hid.symm
      exact he0 (by exact_mod_cast hzero)
  change (if ((if s.f < 0 then (0xffffffff#32 : BitVec 32) else 0#32) >>> 31) = 1#32
      then p256 - dFr else dFr) = ((s.f * s.mat.v * (e0 : Int)).emod (p256 : Int)).toNat
  rcases hfPm with hf1 | hfm1
  · have hcond : ¬ (s.f < 0) := by omega
    rw [ite_eq_right_iff.mpr (fun h => absurd h hcond),
      show (0#32 : BitVec 32) >>> 31 = 0#32 from rfl,
      ite_eq_right_iff.mpr (fun h => absurd h (by decide : (0#32 : BitVec 32) ≠ 1#32)),
      hf1, Int.one_mul]
    change dFr = ((s.mat.v * (e0 : Int)) % (p256 : Int)).toNat
    rw [← hdFrMod, Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hdFrLt)]
    simp
  · have hcond : s.f < 0 := by omega
    rw [ite_eq_left_iff.mpr (fun h => absurd hcond h),
      show (0xffffffff#32 : BitVec 32) >>> 31 = 1#32 from rfl,
      ite_eq_left_iff.mpr (fun h => absurd rfl h), hfm1]
    have hneg : ((-1 : Int) * s.mat.v * (e0 : Int)) % (p256 : Int) =
      ((p256 - dFr : Nat) : Int) := by
      have h1 : ((-1 : Int) * s.mat.v * (e0 : Int)) % (p256 : Int) =
          (-(s.mat.v * (e0 : Int))) % (p256 : Int) := by congr 1; grind
      have h2 : (-(s.mat.v * (e0 : Int))) % (p256 : Int) = (-(dFr : Int)) % (p256 : Int) := by
        rw [← Int.zero_sub, ← Int.zero_sub (dFr : Int), Int.sub_emod, Int.sub_emod 0 (dFr : Int),
          hdFrMod]
      have h3 : (-(dFr : Int)) % (p256 : Int) = (p256 : Int) - (dFr : Int) := by
        have hadd : (-(dFr : Int) + (p256 : Int)) % (p256 : Int) =
            (-(dFr : Int)) % (p256 : Int) := Int.add_emod_right _ _
        rw [← hadd, Int.emod_eq_of_lt (by omega) (by omega)]
        omega
      rw [h1, h2, h3]
      omega
    change p256 - dFr = (((-1 : Int) * s.mat.v * (e0 : Int)) % (p256 : Int)).toNat
    rw [hneg]
    simp

private theorem c2_sg_loop_exec (zRaw e0 : Nat) :
    ∀ (rem b : Nat), b + rem = 20 → 1 ≤ rem →
    ∀ {c₀ : BioCoreState} {im₀ : Imem},
    ImemMatchesImage im₀ (imgOfCore 2) → c₀.trapped = false → c₀.pendingWb = none →
    c₀.pc = 0x0140#32 → c₀.regs.get .sp = c2Sp →
    im₀.readWord (BitVec.ofNat 10 1012) = BitVec.ofInt 32 (sgStateAt (ecdh4Freeze zRaw) b).m →
    ((im₀.readWord (BitVec.ofNat 10 1014)).toNat : Int) % (2 ^ 30 : Int) =
      (sgStateAt (ecdh4Freeze zRaw) b).f % (2 ^ 30 : Int) →
    ((im₀.readWord (BitVec.ofNat 10 1015)).toNat : Int) % (2 ^ 30 : Int) =
      (sgStateAt (ecdh4Freeze zRaw) b).g % (2 ^ 30 : Int) →
    im₀.readWord (BitVec.ofNat 10 1018) = BitVec.ofNat 32 (20 - b) →
    ((imemReadFe8 im₀ c2P0).val : Int) % (p256 : Int) =
      ((sgStateAt (ecdh4Freeze zRaw) b).mat.v * (e0 : Int)) % (p256 : Int) →
    ((imemReadFe8 im₀ c2P1).val : Int) % (p256 : Int) =
      ((sgStateAt (ecdh4Freeze zRaw) b).mat.r * (e0 : Int)) % (p256 : Int) →
    let sb := sgStateAt (ecdh4Freeze zRaw) 19
    let s30 := mDivstep2N 30 ⟨sb.m, sb.f, sb.g, SwarMat.id⟩
    CoreObsIoExec 2 (c2SgLoopTrace (mkSgRun zRaw e0) b rem)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 2) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = 0x018e#32 ∧ c'.regs.get .sp = c2Sp ∧
        im'.readWord (BitVec.ofNat 10 1008) = im₀.readWord (BitVec.ofNat 10 1008) ∧
        im'.readWord (BitVec.ofNat 10 1009) = im₀.readWord (BitVec.ofNat 10 1009) ∧
        im'.readWord (BitVec.ofNat 10 1011) = im₀.readWord (BitVec.ofNat 10 1011) ∧
        c'.regs.get .s0 = BitVec.ofInt 32 s30.mat.u ∧
        c'.regs.get .s1 = BitVec.ofInt 32 s30.mat.v ∧
        (c'.regs.get .s0).toInt = s30.mat.u ∧ (c'.regs.get .s1).toInt = s30.mat.v ∧
        (c'.regs.get .s0).toInt.natAbs + (c'.regs.get .s1).toInt.natAbs ≤ 2 ^ 30 ∧
        ((imemReadFe8 im' c2P0).val : Int) % (p256 : Int) =
          (sb.mat.v * (e0 : Int)) % (p256 : Int) ∧
        ((imemReadFe8 im' c2P1).val : Int) % (p256 : Int) =
          (sb.mat.r * (e0 : Int)) % (p256 : Int))
  | 0, _, _, h1 => nomatch h1
  | 1, b, hsum, _ => by
    intro him hnt hnp hpc hsp hm hf hg hcnt hd he
    have hb19 : b = 19 := by omega
    subst hb19
    have hstep :=
      c2_sg_batch_exec zRaw e0 19 (by decide) him hnt hnp hpc hsp hm hf hg hcnt hd he
    simpa [c2SgLoopTrace] using hstep
  | r + 2, b, hsum, _ => by
    intro him hnt hnp hpc hsp hm hf hg hcnt hd he
    have hstep :=
      c2_sg_batch_exec zRaw e0 b (by omega) him hnt hnp hpc hsp hm hf hg hcnt hd he
    simp only [show ¬ (b = 19) by omega, decide_false, ↓reduceIte] at hstep
    dsimp only [c2SgLoopTrace]
    refine hstep.trans (coreObsIoExec_pointwise fun c₁ im₁
        ⟨him1, hnt1, hnp1, hpc1, hsp1, h08, h09, h11, hm1, hf1, hg1, hcnt1, hd1, he1⟩ => ?_)
    have hrec := c2_sg_loop_exec zRaw e0 (r + 1) (b + 1) (by omega) (by omega)
      him1 hnt1 hnp1 hpc1 hsp1 hm1 hf1 hg1 hcnt1 hd1 he1
    exact hrec.conseq (fun _ _ h => h) fun c' im' h =>
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
       h.2.2.2.2.2.1.trans h08, h.2.2.2.2.2.2.1.trans h09,
       h.2.2.2.2.2.2.2.1.trans h11, h.2.2.2.2.2.2.2.2⟩

private theorem c2_safegcd_exec (zRaw : Nat) (isFin : Bool)
    (hzNz : ecdh4Freeze zRaw ≠ 0)
    {c₀ : BioCoreState} {im₀ : Imem} {ra : BitVec 32}
    (him : ImemMatchesImage im₀ (imgOfCore 2)) (hnt : c₀.trapped = false)
    (hnp : c₀.pendingWb = none) (hpc : c₀.pc = 0x0108#32) (hsp : c₀.regs.get .sp = c2Sp)
    (ha0 : c₀.regs.get .a0 = if isFin then 1#32 else 0#32)
    (hra : c₀.regs.get .ra = ra) (hraEv : ra &&& ~~~1#32 = ra) :
    let e0 := if isFin then constE0Fin else constE0Mont
    CoreObsIoExec 2 (c2SafeGcdTrace (mkSgRun zRaw e0) isFin)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 2) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = ra ∧ c'.regs.get .sp = c2Sp ∧
        im'.readWord (BitVec.ofNat 10 1008) = im₀.readWord (BitVec.ofNat 10 1008) ∧
        im'.readWord (BitVec.ofNat 10 1009) = im₀.readWord (BitVec.ofNat 10 1009)) := by
  let e0 := if isFin then constE0Fin else constE0Mont
  let e0Ptr : BitVec 32 := if isFin then 0x0de0#32 else 0x0dc0#32
  let sg := mkSgRun zRaw e0
  let zFr := ecdh4Freeze zRaw
  unfold c2SafeGcdTrace
  simp only [List.cons_append, List.nil_append]
  let r₀ := SRegs.ofCore c₀
  have hc0Eq : r₀.toCore 0x0108#32 = c₀ := by rw [← hpc]; exact SRegs.toCore_ofCore hnt hnp
  have hr0sp : r₀.sp = c2Sp := hsp
  have hr0ra : r₀.ra = ra := hra
  have hr0a0 : r₀.a0 = (if isFin then 1#32 else 0#32) := ha0
  have hpro := (coreObsIoExec_of_slBlock4S c2_d_0108 r₀ im₀ []
    (coreImemLoaded_of_imemMatchesImage 2 him)
    (by
      simp [SLBlock4PreS, c2BSgPro, Mini4PreS, SRegs.get, hr0sp, c2Sp,
        isCoreStackAddr, coreStackBase])).1
  dsimp only [evalSLBlock4S, c2BSgPro, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hpro
  have had6c : r₀.sp + BitVec.setWidth 32 (108 : Int64).toBitVec = 0x0fcc#32 :=
    hr0sp ▸ c2_sp_add_108
  rw [had6c] at hpro
  simp only [show (0x0fcc#32 : BitVec 32).extractLsb' 2 10 = BitVec.ofNat 10 1011 by decide,
    show BitVec.ofNat 32 0x010a + BitVec.setWidth 32 (1 : Int64).toBitVec <<< 12 +
      BitVec.setWidth 32 (-842 : Int64).toBitVec = 0x0dc0#32 by decide] at hpro
  let im₁ := im₀.writeWord (BitVec.ofNat 10 1011) r₀.ra
  have hag1 : imemAgreeOutside im₀ im₁ 1011 1012 := c2_writeWord_agree im₀ 1011 r₀.ra (by decide)
  have him1 : ImemMatchesImage im₁ (imgOfCore 2) := c2_imem_preserve him hag1 (by decide)
  have h08_1 : im₁.readWord (BitVec.ofNat 10 1008) = im₀.readWord (BitVec.ofNat 10 1008) :=
    hag1 1008 (by decide) (.inl (by decide))
  have h09_1 : im₁.readWord (BitVec.ofNat 10 1009) = im₀.readWord (BitVec.ofNat 10 1009) :=
    hag1 1009 (by decide) (.inl (by decide))
  have h11_1 : im₁.readWord (BitVec.ofNat 10 1011) = ra :=
    hr0ra ▸ WordMem.readWord_writeWord_same ..
  refine (hpro.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc0Eq.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁ im₁' ⟨hc1, him1'⟩ => ?_)
  subst hc1 him1'
  have hbr : CoreObsIoExec 2
      ((0x0112#32, none, .pure) ::
        (if isFin then [(0x0114#32, none, .pure), (0x0118#32, none, .pure)] else []))
      (fun c im => c = ({ r₀ with a4 := 0x0dc0#32 }).toCore 0x0112#32 ∧ im = im₁)
      (fun c im => c = ({ r₀ with a4 := e0Ptr }).toCore 0x011c#32 ∧ im = im₁) := by
    cases isFin with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, e0Ptr]
      exact branchS_exec c2_b_0112 { r₀ with a4 := 0x0dc0#32 } im₁
        (coreImemLoaded_of_imemMatchesImage 2 him1) (taken := true) (nextPc := 0x011c)
        (by simp [evalBrCond, SRegs.get, hr0a0]) (by decide)
    | true =>
      simp only [↓reduceIte, e0Ptr]
      refine (branchS_exec c2_b_0112 { r₀ with a4 := 0x0dc0#32 } im₁
        (coreImemLoaded_of_imemMatchesImage 2 him1) (taken := false) (nextPc := 0x0114)
        (by simp [evalBrCond, SRegs.get, hr0a0]) (by decide)).trans
        (coreObsIoExec_pointwise fun c' im' ⟨hc', him'⟩ => ?_)
      subst hc' him'
      have hfin := (coreObsIoExec_of_slBlock4S c2_d_0114 { r₀ with a4 := 0x0dc0#32 } im₁ []
        (coreImemLoaded_of_imemMatchesImage 2 him1)
        (by simp [SLBlock4PreS, c2BSgE0Fin, Mini4PreS])).1
      dsimp only [evalSLBlock4S, c2BSgE0Fin, execMini4S, slBlockEndPc, evalImmOp4,
        SRegs.get, SRegs.set] at hfin
      simpa only [show BitVec.ofNat 32 0x0114 + BitVec.setWidth 32 (1 : Int64).toBitVec <<< 12 +
        BitVec.setWidth 32 (-820 : Int64).toBitVec = 0x0de0#32 by decide] using hfin
  dsimp only [catT]
  rw [← List.cons_append]
  refine hbr.trans (coreObsIoExec_pointwise fun c₂ im₂ ⟨hc2, him2⟩ => ?_)
  subst hc2 him2
  have hza := (coreObsIoExec_of_slBlock4S c2_d_011c { r₀ with a4 := e0Ptr } im₁ []
    (coreImemLoaded_of_imemMatchesImage 2 him1)
    (by
      simp [SLBlock4PreS, c2BSgZeroA, Mini4PreS, SRegs.get, hr0sp, c2Sp,
        isCoreStackAddr, coreStackBase])).1
  dsimp only [evalSLBlock4S, c2BSgZeroA, execMini4S, slBlockEndPc, evalImmOp4, evalBinOp4,
    SRegs.get, SRegs.set] at hza
  have had80 : r₀.sp + BitVec.setWidth 32 (128 : Int64).toBitVec = 0x0fe0#32 :=
    hr0sp ▸ c2_sp_add_128
  rw [had80] at hza
  simp only [show (0x0fe0#32 : BitVec 32).extractLsb' 2 10 = BitVec.ofNat 10 1016 by decide] at hza
  let im₂ := im₁.writeWord (BitVec.ofNat 10 1016) e0Ptr
  have hag2 : imemAgreeOutside im₁ im₂ 1016 1017 := c2_writeWord_agree im₁ 1016 e0Ptr (by decide)
  have him2 : ImemMatchesImage im₂ (imgOfCore 2) := c2_imem_preserve him1 hag2 (by decide)
  refine hza.trans (coreObsIoExec_pointwise fun c₃ im₃ ⟨hc3, him3⟩ => ?_)
  subst hc3 him3
  refine (jalRaS_exec c2_j_0122 _ im₂ (coreImemLoaded_of_imemMatchesImage 2 him2)
    (tgtPc := 0x0db4) (by decide) (by decide)).trans
    (coreObsIoExec_pointwise fun c₄ im₄ ⟨hc4, him4⟩ => ?_)
  subst hc4 him4
  refine (zeroW_c2_exec (dstPtr := c2P0) (ra := 0x0126#32) (n := 8)
    (coreImemLoaded_of_imemMatchesImage 2 him2) rfl rfl rfl
    (by simp [SRegs.toCore, BioRegs.get, hr0sp, c2Sp, c2P0])
    (by simp [SRegs.toCore, BioRegs.get]) rfl (by decide) c2_stack_p0).trans
    (coreObsIoExec_pointwise fun c₅ im₅ ⟨_, hnt5, hnp5, hpc5, hsp5, _, hz5, hag5⟩ => ?_)
  have him5 : ImemMatchesImage im₅ (imgOfCore 2) := c2_imem_preserve him2 hag5 (by decide)
  have hpc5' : c₅.pc = 0x0126#32 := by simpa using hpc5
  have hsp5' : c₅.regs.get .sp = c2Sp := hsp5.trans hr0sp
  have h08_5 : im₅.readWord (BitVec.ofNat 10 1008) = im₀.readWord (BitVec.ofNat 10 1008) :=
    (hag5 1008 (by decide) (.inr (by decide))).trans
      ((hag2 1008 (by decide) (.inl (by decide))).trans h08_1)
  have h09_5 : im₅.readWord (BitVec.ofNat 10 1009) = im₀.readWord (BitVec.ofNat 10 1009) :=
    (hag5 1009 (by decide) (.inr (by decide))).trans
      ((hag2 1009 (by decide) (.inl (by decide))).trans h09_1)
  have h11_5 : im₅.readWord (BitVec.ofNat 10 1011) = ra :=
    (hag5 1011 (by decide) (.inr (by decide))).trans
      ((hag2 1011 (by decide) (.inl (by decide))).trans h11_1)
  have h16_5 : im₅.readWord (BitVec.ofNat 10 1016) = e0Ptr :=
    (hag5 1016 (by decide) (.inr (by decide))).trans (WordMem.readWord_writeWord_same ..)
  have hD0_5 : (imemReadFe8 im₅ c2P0).val = 0 := by
    rw [fe8_val_eq_ecdh4WordsVal, imemReadFe8_toList, hz5]; rfl
  let r₅ := SRegs.ofCore c₅
  have hc5Eq : r₅.toCore 0x0126#32 = c₅ := by rw [← hpc5']; exact SRegs.toCore_ofCore hnt5 hnp5
  have hr5sp : r₅.sp = c2Sp := hsp5'
  have hca := (coreObsIoExec_of_slBlock4S c2_d_0126 r₅ im₅ []
    (coreImemLoaded_of_imemMatchesImage 2 him5)
    (by
      simp [SLBlock4PreS, c2BSgCopyA, Mini4PreS, SRegs.get, hr5sp, c2Sp,
        isLocalWordAddr])).1
  dsimp only [evalSLBlock4S, c2BSgCopyA, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hca
  have had80_5 : r₅.sp + BitVec.setWidth 32 (128 : Int64).toBitVec = 0x0fe0#32 :=
    hr5sp ▸ c2_sp_add_128
  rw [had80_5] at hca
  simp only [show (0x0fe0#32 : BitVec 32).extractLsb' 2 10 = BitVec.ofNat 10 1016 by decide,
    h16_5] at hca
  refine (hca.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc5Eq.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₆ im₆ ⟨hc6, him6⟩ => ?_)
  subst hc6; rw [him6]
  refine (jalRaS_exec c2_j_012c _ im₅ (coreImemLoaded_of_imemMatchesImage 2 him5)
    (tgtPc := 0x0d8c) (by decide) (by decide)).trans
    (coreObsIoExec_pointwise fun c₇ im₇ ⟨hc7, him7⟩ => ?_)
  subst hc7; rw [him7]
  have he0Loc : isLocalWordAddr e0Ptr ∧ e0Ptr.toNat + 32 ≤ 0x1000 := by
    cases isFin
    · exact c2_local_e0m
    · exact c2_local_e0f
  have he0Disj :
      e0Ptr.toNat / 4 + 8 ≤ c2P1.toNat / 4 ∨ c2P1.toNat / 4 + 8 ≤ e0Ptr.toNat / 4 := by
    cases isFin
    · left; decide
    · left; decide
  refine (copyW_exec c2_copyW_cert (src := e0Ptr) (dst := c2P1) (ra := 0x0130#32) (n := 8)
    (coreImemLoaded_of_imemMatchesImage 2 him5) rfl rfl rfl rfl
    (by simp [SRegs.toCore, BioRegs.get, hr5sp, c2Sp, c2P1])
    (by simp [SRegs.toCore, BioRegs.get]) rfl (by decide) (by decide)
    he0Loc c2_stack_p1 he0Disj).trans
    (coreObsIoExec_pointwise fun c₈ im₈ ⟨_, hnt8, hnp8, hpc8, hpres8, hcp8, hag8⟩ => ?_)
  have him8 : ImemMatchesImage im₈ (imgOfCore 2) := c2_imem_preserve him5 hag8 (by decide)
  have hpc8' : c₈.pc = 0x0130#32 := by simpa using hpc8
  have hsp8' : c₈.regs.get .sp = c2Sp := (hpres8 .sp (by decide) (by simp)).trans hr5sp
  have h08_8 : im₈.readWord (BitVec.ofNat 10 1008) = im₀.readWord (BitVec.ofNat 10 1008) :=
    (hag8 1008 (by decide) (.inr (by decide))).trans h08_5
  have h09_8 : im₈.readWord (BitVec.ofNat 10 1009) = im₀.readWord (BitVec.ofNat 10 1009) :=
    (hag8 1009 (by decide) (.inr (by decide))).trans h09_5
  have h11_8 : im₈.readWord (BitVec.ofNat 10 1011) = ra :=
    (hag8 1011 (by decide) (.inr (by decide))).trans h11_5
  have hD0_8 : (imemReadFe8 im₈ c2P0).val = 0 := by
    rw [imemReadFe8_of_agreeOutside hag8 (by decide) (by decide) (.inl (by decide)), hD0_5]
  have hE0_8 : (imemReadFe8 im₈ c2P1).val = e0 := by
    rw [fe8_val_eq_ecdh4WordsVal, imemReadFe8_toList, hcp8, ← imemReadFe8_toList,
      ← fe8_val_eq_ecdh4WordsVal]
    cases isFin
    · exact c2_rodata_e0_mont him5
    · exact c2_rodata_e0_fin him5
  let r₈ := SRegs.ofCore c₈
  have hc8Eq : r₈.toCore 0x0130#32 = c₈ := by rw [← hpc8']; exact SRegs.toCore_ofCore hnt8 hnp8
  have hr8sp : r₈.sp = c2Sp := hsp8'
  have hinit := (coreObsIoExec_of_slBlock4S c2_d_0130 r₈ im₈ [sg.g0Init]
    (coreImemLoaded_of_imemMatchesImage 2 him8)
    (by
      dsimp only [SLBlock4PreS, c2BSgInit, Mini4PreS, execMini4S, SRegs.get, SRegs.set]
      rw [hr8sp, c2_sp_add_112, c2_sp_add_120, c2_sp_add_124, c2_sp_add_136]
      refine ⟨by simp, ?_, trivial, ?_, ?_, trivial, ?_, trivial, trivial⟩
      all_goals (unfold isCoreStackAddr coreStackBase; decide))).1
  dsimp only [evalSLBlock4S, c2BSgInit, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set, List.headD, List.tail] at hinit
  have ha70_8 : r₈.sp + BitVec.setWidth 32 (112 : Int64).toBitVec = 0x0fd0#32 :=
    hr8sp ▸ c2_sp_add_112
  have ha78_8 : r₈.sp + BitVec.setWidth 32 (120 : Int64).toBitVec = 0x0fd8#32 :=
    hr8sp ▸ c2_sp_add_120
  have ha7c_8 : r₈.sp + BitVec.setWidth 32 (124 : Int64).toBitVec = 0x0fdc#32 :=
    hr8sp ▸ c2_sp_add_124
  have ha88_8 : r₈.sp + BitVec.setWidth 32 (136 : Int64).toBitVec = 0x0fe8#32 :=
    hr8sp ▸ c2_sp_add_136
  rw [ha70_8, ha78_8, ha7c_8, ha88_8] at hinit
  simp only [show (0x0fd0#32 : BitVec 32).extractLsb' 2 10 = BitVec.ofNat 10 1012 by decide,
    show (0x0fd8#32 : BitVec 32).extractLsb' 2 10 = BitVec.ofNat 10 1014 by decide,
    show (0x0fdc#32 : BitVec 32).extractLsb' 2 10 = BitVec.ofNat 10 1015 by decide,
    show (0x0fe8#32 : BitVec 32).extractLsb' 2 10 = BitVec.ofNat 10 1018 by decide] at hinit
  refine (hinit.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc8Eq.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₉ im₉ ⟨hc9, him9⟩ => ?_)
  subst hc9 him9
  let im9a := im₈.writeWord (BitVec.ofNat 10 1015) sg.g0Init
  let im9b := im9a.writeWord (BitVec.ofNat 10 1012)
    (0#32 + BitVec.setWidth 32 (-1 : Int64).toBitVec)
  let im9c := im9b.writeWord (BitVec.ofNat 10 1014)
    (0#32 + BitVec.setWidth 32 (-1 : Int64).toBitVec)
  let im9 := im9c.writeWord (BitVec.ofNat 10 1018)
    (0#32 + BitVec.setWidth 32 (20 : Int64).toBitVec)
  have hag9 : imemAgreeOutside im₈ im9 1012 1019 := by
    intro w hw hout
    exact (c2_writeWord_agree im9c 1018 _ (by decide) w hw (by omega)).trans
      ((c2_writeWord_agree im9b 1014 _ (by decide) w hw (by omega)).trans
      ((c2_writeWord_agree im9a 1012 _ (by decide) w hw (by omega)).trans
      (c2_writeWord_agree im₈ 1015 _ (by decide) w hw (by omega))))
  have him9' : ImemMatchesImage im9 (imgOfCore 2) := c2_imem_preserve him8 hag9 (by decide)
  have h08_9 : im9.readWord (BitVec.ofNat 10 1008) = im₀.readWord (BitVec.ofNat 10 1008) :=
    (hag9 1008 (by decide) (.inl (by decide))).trans h08_8
  have h09_9 : im9.readWord (BitVec.ofNat 10 1009) = im₀.readWord (BitVec.ofNat 10 1009) :=
    (hag9 1009 (by decide) (.inl (by decide))).trans h09_8
  have h11_9 : im9.readWord (BitVec.ofNat 10 1011) = ra :=
    (hag9 1011 (by decide) (.inl (by decide))).trans h11_8
  have hm9 : im9.readWord (BitVec.ofNat 10 1012) = BitVec.ofInt 32 (sgStateAt zFr 0).m := by
    rw [c2_writeWord_agree im9c 1018 _ (by decide) 1012 (by decide) (.inl (by decide)),
      c2_writeWord_agree im9b 1014 _ (by decide) 1012 (by decide) (.inl (by decide)),
      WordMem.readWord_writeWord_same, sgStateAt_zero]
    dsimp only
    decide
  have hf9 : ((im9.readWord (BitVec.ofNat 10 1014)).toNat : Int) % (2 ^ 30 : Int) =
      (sgStateAt zFr 0).f % (2 ^ 30 : Int) := by
    rw [c2_writeWord_agree im9c 1018 _ (by decide) 1014 (by decide) (.inl (by decide)),
      WordMem.readWord_writeWord_same, sgStateAt_zero]
    dsimp only
    decide
  have hg9 : ((im9.readWord (BitVec.ofNat 10 1015)).toNat : Int) % (2 ^ 30 : Int) =
      (sgStateAt zFr 0).g % (2 ^ 30 : Int) := by
    rw [c2_writeWord_agree im9c 1018 _ (by decide) 1015 (by decide) (.inl (by decide)),
      c2_writeWord_agree im9b 1014 _ (by decide) 1015 (by decide) (.inr (by decide)),
      c2_writeWord_agree im9a 1012 _ (by decide) 1015 (by decide) (.inr (by decide)),
      WordMem.readWord_writeWord_same, sgStateAt_zero]
    change ((BitVec.ofNat 32 (zFr / 2 ^ (32 * 0))).toNat : Int) % (2 ^ 30 : Int) =
      (zFr : Int) % (2 ^ 30 : Int)
    simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one, BitVec.toNat_ofNat]
    have h1 : ((zFr % 2 ^ 32 : Nat) : Int) = (zFr : Int) % (2 ^ 32 : Int) := by omega
    rw [h1]
    exact Int.emod_emod_of_dvd (zFr : Int) ⟨4, by decide⟩
  have hcnt9 : im9.readWord (BitVec.ofNat 10 1018) = BitVec.ofNat 32 (20 - 0) := by
    rw [WordMem.readWord_writeWord_same]; decide
  have hD9 : ((imemReadFe8 im9 c2P0).val : Int) % (p256 : Int) =
      ((sgStateAt zFr 0).mat.v * (e0 : Int)) % (p256 : Int) := by
    rw [imemReadFe8_of_agreeOutside hag9 (by decide) (by decide) (.inl (by decide)), hD0_8,
      sgStateAt_zero]
    simp [SwarMat.id]
  have hE9 : ((imemReadFe8 im9 c2P1).val : Int) % (p256 : Int) =
      ((sgStateAt zFr 0).mat.r * (e0 : Int)) % (p256 : Int) := by
    rw [imemReadFe8_of_agreeOutside hag9 (by decide) (by decide) (.inl (by decide)), hE0_8,
      sgStateAt_zero]
    simp [SwarMat.id]
  refine (c2_sg_loop_exec zRaw e0 20 0 rfl (by decide) him9' rfl rfl rfl (by exact hr8sp)
    hm9 hf9 hg9 hcnt9 hD9 hE9).trans (coreObsIoExec_pointwise fun c₁₀ im₁₀
      ⟨him10, hnt10, hnp10, hpc10, hsp10, h08_10, h09_10, h11_10,
       hs0_10, hs1_10, hs0I, hs1I, huvB, hD10, hE10⟩ => ?_)
  let r₁₀ := SRegs.ofCore c₁₀
  have hc10Eq : r₁₀.toCore 0x018e#32 = c₁₀ := by rw [← hpc10]; exact SRegs.toCore_ofCore hnt10 hnp10
  have hr10sp : r₁₀.sp = c2Sp := hsp10
  have hfd := (coreObsIoExec_of_slBlock4S c2_d_018e r₁₀ im₁₀ []
    (coreImemLoaded_of_imemMatchesImage 2 him10)
    (by simp [SLBlock4PreS, c2BSgFinD, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c2BSgFinD, execMini4S, slBlockEndPc, evalImmOp4, evalBinOp4,
    SRegs.get, SRegs.set] at hfd
  refine (hfd.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc10Eq.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁₁ im₁₁ ⟨hc11, him11⟩ => ?_)
  subst hc11; rw [him11]
  let sb19 := sgStateAt zFr 19
  let s30_19 := mDivstep2N 30 ⟨sb19.m, sb19.f, sb19.g, SwarMat.id⟩
  refine (c2_call_sgUpd c2_j_0194 (by decide) (by decide)
    (outPtr := c2P2) (dPtr := c2P0) (ePtr := c2P1)
    (u := BitVec.ofInt 32 s30_19.mat.u) (v := BitVec.ofInt 32 s30_19.mat.v)
    him10 rfl rfl rfl (by exact hr10sp)
    (by simp [SRegs.toCore, BioRegs.get, hr10sp, c2Sp, c2P2])
    (by simp [SRegs.toCore, BioRegs.get, hr10sp, c2Sp, c2P0])
    (by simp [SRegs.toCore, BioRegs.get, hr10sp, c2Sp, c2P1])
    (by exact hs0_10) (by exact hs1_10) c2_stack_p2 (by decide) c2_local_p0 c2_local_p1
    (by right; left; decide) (by right; left; decide)
    (by rw [← hs0_10, ← hs1_10]; exact huvB)).trans
    (coreObsIoExec_pointwise fun c₁₂ im₁₂
      ⟨him12, hnt12, hnp12, hpc12, hsp12, hdFinMod, hag12⟩ => ?_)
  have h20Mod : ((imemReadFe8 im₁₂ c2P2).val : Int) % (p256 : Int) =
      ((sgStateAt zFr 20).mat.v * (e0 : Int)) % (p256 : Int) := by
    have hsucc := sgStateAt_succ zFr 19
    rw [hdFinMod, ← hs0_10, ← hs1_10, hs0I, hs1I, hsucc]
    exact int_mod_mul_add_p256 s30_19.mat.u s30_19.mat.v _ _ sb19.mat.v sb19.mat.r e0 hD10 hE10
  have h08_12 : im₁₂.readWord (BitVec.ofNat 10 1008) = im₀.readWord (BitVec.ofNat 10 1008) :=
    (hag12 1008 (by decide) (.inr (by decide))).trans (h08_10.trans h08_9)
  have h09_12 : im₁₂.readWord (BitVec.ofNat 10 1009) = im₀.readWord (BitVec.ofNat 10 1009) :=
    (hag12 1009 (by decide) (.inr (by decide))).trans (h09_10.trans h09_9)
  have h11_12 : im₁₂.readWord (BitVec.ofNat 10 1011) = ra :=
    (hag12 1011 (by decide) (.inr (by decide))).trans (h11_10.trans h11_9)
  let r₁₂ := SRegs.ofCore c₁₂
  have hc12Eq : r₁₂.toCore 0x0198#32 = c₁₂ := by rw [← hpc12]; exact SRegs.toCore_ofCore hnt12 hnp12
  have hr12sp : r₁₂.sp = c2Sp := hsp12
  have hff := (coreObsIoExec_of_slBlock4S c2_d_0198 r₁₂ im₁₂ []
    (coreImemLoaded_of_imemMatchesImage 2 him12)
    (by simp [SLBlock4PreS, c2BSgFinFrz, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c2BSgFinFrz, execMini4S, slBlockEndPc, evalImmOp4, evalBinOp4,
    SRegs.get, SRegs.set] at hff
  refine (hff.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc12Eq.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁₃ im₁₃ ⟨hc13, him13⟩ => ?_)
  subst hc13; rw [him13]
  refine (jalRaS_exec c2_j_019c _ im₁₂ (coreImemLoaded_of_imemMatchesImage 2 him12)
    (tgtPc := 0x02e0) (by decide) (by decide)).trans
    (coreObsIoExec_pointwise fun c₁₄ im₁₄ ⟨hc14, him14⟩ => ?_)
  subst hc14; rw [him14]
  refine (feFreeze_c2_exec (outPtr := c2P2) (xPtr := c2P2) (ra := 0x019e#32)
    (coreImemLoaded_of_imemMatchesImage 2 him12) rfl rfl rfl
    (by simp [SRegs.toCore, BioRegs.get, hr12sp, c2Sp, c2P2])
    (by simp [SRegs.toCore, BioRegs.get, hr12sp, c2Sp, c2P2])
    rfl c2_stack_p2 c2_stack_p2).trans
    (coreObsIoExec_pointwise fun c₁₅ im₁₅
      ⟨_, hnt15, hnp15, hpc15, _, hsp15, _, hfrVal, hfrLt, hag15⟩ => ?_)
  have him15 : ImemMatchesImage im₁₅ (imgOfCore 2) := c2_imem_preserve him12 hag15 (by decide)
  have hpc15' : c₁₅.pc = 0x019e#32 := by simpa using hpc15
  have hsp15' : c₁₅.regs.get .sp = c2Sp := hsp15.trans hr12sp
  have h08_15 : im₁₅.readWord (BitVec.ofNat 10 1008) = im₀.readWord (BitVec.ofNat 10 1008) :=
    (hag15 1008 (by decide) (.inr (by decide))).trans h08_12
  have h09_15 : im₁₅.readWord (BitVec.ofNat 10 1009) = im₀.readWord (BitVec.ofNat 10 1009) :=
    (hag15 1009 (by decide) (.inr (by decide))).trans h09_12
  have h11_15 : im₁₅.readWord (BitVec.ofNat 10 1011) = ra :=
    (hag15 1011 (by decide) (.inr (by decide))).trans h11_12
  let r₁₅ := SRegs.ofCore c₁₅
  have hc15Eq : r₁₅.toCore 0x019e#32 = c₁₅ := by
    rw [← hpc15']; exact SRegs.toCore_ofCore hnt15 hnp15
  have hr15sp : r₁₅.sp = c2Sp := hsp15'
  have hcn := (coreObsIoExec_of_slBlock4S c2_d_019e r₁₅ im₁₅ [sg.fSignW]
    (coreImemLoaded_of_imemMatchesImage 2 him15)
    (by simp [SLBlock4PreS, c2BSgFinCneg, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c2BSgFinCneg, execMini4S, slBlockEndPc, evalImmOp4, evalBinOp4,
    SRegs.get, SRegs.set, List.headD, List.tail] at hcn
  refine (hcn.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc15Eq.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁₆ im₁₆ ⟨hc16, him16⟩ => ?_)
  subst hc16; rw [him16]
  refine (jalRaS_exec c2_j_01a6 _ im₁₅ (coreImemLoaded_of_imemMatchesImage 2 him15)
    (tgtPc := 0x0338) (by decide) (by decide)).trans
    (coreObsIoExec_pointwise fun c₁₇ im₁₇ ⟨hc17, him17⟩ => ?_)
  subst hc17; rw [him17]
  have hnegBit : sg.fSignW >>> 31 = 0#32 ∨ sg.fSignW >>> 31 = 1#32 := by
    have hsf : sg.fSignW = if (sgStateAt zFr 20).f < 0 then 0xffffffff#32 else 0#32 := rfl
    rw [hsf]
    by_cases hlt : (sgStateAt zFr 20).f < 0
    · rw [ite_eq_left_iff.mpr (fun h => absurd hlt h)]; right; decide
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hlt)]; left; decide
  refine (feCnegP_exec c2_feCnegP_cert (outPtr := c2P0) (xPtr := c2P2)
    (neg := sg.fSignW >>> 31) (ra := 0x01a8#32)
    (coreImemLoaded_of_imemMatchesImage 2 him15) rfl rfl rfl
    (by simp [SRegs.toCore, BioRegs.get, hr15sp, c2Sp, c2P0])
    (by simp [SRegs.toCore, BioRegs.get, hr15sp, c2Sp, c2P2])
    (by simp [SRegs.toCore, BioRegs.get]) rfl hnegBit c2_stack_p0 c2_local_p2
    (by right; left; decide) (Nat.le_of_lt hfrLt)).trans
    (coreObsIoExec_pointwise fun c₁₈ im₁₈
      ⟨_, hnt18, hnp18, hpc18, hpres18, hdOutVal, hag18⟩ => ?_)
  have him18 : ImemMatchesImage im₁₈ (imgOfCore 2) := c2_imem_preserve him15 hag18 (by decide)
  have hpc18' : c₁₈.pc = 0x01a8#32 := by simpa using hpc18
  have hsp18' : c₁₈.regs.get .sp = c2Sp := (hpres18 .sp (by decide) (by simp)).trans hr15sp
  have h08_18 : im₁₈.readWord (BitVec.ofNat 10 1008) = im₀.readWord (BitVec.ofNat 10 1008) :=
    (hag18 1008 (by decide) (.inr (by decide))).trans h08_15
  have h09_18 : im₁₈.readWord (BitVec.ofNat 10 1009) = im₀.readWord (BitVec.ofNat 10 1009) :=
    (hag18 1009 (by decide) (.inr (by decide))).trans h09_15
  have h11_18 : im₁₈.readWord (BitVec.ofNat 10 1011) = ra :=
    (hag18 1011 (by decide) (.inr (by decide))).trans h11_15
  have he0Nz : (2 ^ safeGcdSteps600 * e0) % p256 ≠ 0 := by
    cases isFin
    · exact (by decide : (2 ^ safeGcdSteps600 * constE0Mont) % p256 ≠ 0)
    · exact (by decide : (2 ^ safeGcdSteps600 * constE0Fin) % p256 ≠ 0)
  have hfrMod : ((imemReadFe8 im₁₅ c2P2).val : Int) % (p256 : Int) =
      ((sgStateAt zFr 20).mat.v * (e0 : Int)) % (p256 : Int) := by
    rw [hfrVal]
    have h1 : (((imemReadFe8 im₁₂ c2P2).val % p256 : Nat) : Int) =
        ((imemReadFe8 im₁₂ c2P2).val : Int) % (p256 : Int) := by omega
    rw [h1, Int.emod_emod]
    exact h20Mod
  have hdEq : (imemReadFe8 im₁₈ c2P0).val = sg.dOut :=
    hdOutVal.trans (sg_cneg_eq_dOut hzNz he0Nz hfrLt hfrMod)
  let r₁₈ := SRegs.ofCore c₁₈
  have hc18Eq : r₁₈.toCore 0x01a8#32 = c₁₈ := by
    rw [← hpc18']; exact SRegs.toCore_ofCore hnt18 hnp18
  have hr18sp : r₁₈.sp = c2Sp := hsp18'
  have hpa := (coreObsIoExec_of_slBlock4S c2_d_01a8 r₁₈ im₁₈ []
    (coreImemLoaded_of_imemMatchesImage 2 him18)
    (by simp [SLBlock4PreS, c2BSgFinPush, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c2BSgFinPush, execMini4S, slBlockEndPc, evalBinOp4,
    SRegs.get, SRegs.set] at hpa
  refine (hpa.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc18Eq.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁₉ im₁₉ ⟨hc19, him19⟩ => ?_)
  subst hc19; rw [him19]
  have hws : imemReadWords im₁₈ c2P0 8 = w8OfNat sg.dOut := by
    rw [imemReadWords_eq_w8OfNat, hdEq]
  refine (c2_call_push8 c2_push8_f1_cert c2_j_01aa (by decide) (by decide) (ptr := c2P0)
    him18 rfl rfl rfl (by exact hr18sp) (by simp [SRegs.toCore, BioRegs.get, hr18sp, c2Sp, c2P0])
    hws c2_local_p0).trans (coreObsIoExec_pointwise fun c₂₀ im₂₀
      ⟨him20, _, hnt20, hnp20, hpc20, hsp20⟩ => ?_)
  rw [him20]
  let r₂₀ := SRegs.ofCore c₂₀
  have hc20Eq : r₂₀.toCore 0x01ac#32 = c₂₀ := by rw [← hpc20]; exact SRegs.toCore_ofCore hnt20 hnp20
  have hr20sp : r₂₀.sp = c2Sp := hsp20
  have hepi := (coreObsIoExec_of_slBlock4S c2_d_01ac r₂₀ im₁₈ []
    (coreImemLoaded_of_imemMatchesImage 2 him18)
    (by simp [SLBlock4PreS, c2BSgEpi, Mini4PreS, SRegs.get, hr20sp, c2Sp, isLocalWordAddr])).1
  dsimp only [evalSLBlock4S, c2BSgEpi, execMini4S, slBlockEndPc, SRegs.get, SRegs.set] at hepi
  have ha6c_20 : r₂₀.sp + BitVec.setWidth 32 (108 : Int64).toBitVec = 0x0fcc#32 :=
    hr20sp ▸ c2_sp_add_108
  rw [ha6c_20] at hepi
  simp only [show (0x0fcc#32 : BitVec 32).extractLsb' 2 10 = BitVec.ofNat 10 1011 by decide,
    h11_18] at hepi
  refine (hepi.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc20Eq.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₂₁ im₂₁ ⟨hc21, him21⟩ => ?_)
  subst hc21; rw [him21]
  refine (retS_exec c2_r_01ae _ im₁₈ (coreImemLoaded_of_imemMatchesImage 2 him18)).conseq
    (fun _ _ h => h) fun c' im' ⟨hc', him'⟩ => ?_
  subst hc'; rw [him']
  exact ⟨him18, rfl, rfl, hraEv, hr20sp, h08_18, h09_18⟩

/-! ## 2. Core 2 Stage Loop Helpers & Full `_start` Execution (`core2_full_exec`) -/

private theorem c2_zaddu_iter_exec (b : Fin 3) (zs : Ecdh4ZadduStep) (cnt : Nat)
    (hcnt1 : 1 ≤ cnt) (hcntLe : cnt ≤ 6)
    {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 2)) (hnt : c₀.trapped = false)
    (hnp : c₀.pendingWb = none) (hpc : c₀.pc = 0x001a#32) (hsp : c₀.regs.get .sp = c2Sp)
    (hsh : im₀.readWord (BitVec.ofNat 10 1008) = BitVec.ofNat 32 (bankSh b))
    (hwin : im₀.readWord (BitVec.ofNat 10 1009) = BitVec.ofNat 32 cnt) :
    CoreObsIoExec 2 (c2ZadduIterTrace b zs)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 2) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = (if cnt = 1 then 0x003a#32 else 0x001a#32) ∧ c'.regs.get .sp = c2Sp ∧
        im'.readWord (BitVec.ofNat 10 1008) = BitVec.ofNat 32 (bankSh (nextBank3 b)) ∧
        im'.readWord (BitVec.ofNat 10 1009) = BitVec.ofNat 32 (cnt - 1)) := by
  unfold c2ZadduIterTrace
  simp only [List.cons_append, List.nil_append]
  refine (c2_call_m2h c2_j_001a (by decide) (by decide) zs.zIn zs.h2 him hnt hnp hpc hsp).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨him1, hnt1, hnp1, hpc1, hsp1, hag1⟩ => ?_)
  have hsh1 : im₁.readWord (BitVec.ofNat 10 1008) = BitVec.ofNat 32 (bankSh b) :=
    (hag1 1008 (by decide) (.inr (by decide))).trans hsh
  have hw1 : im₁.readWord (BitVec.ofNat 10 1009) = BitVec.ofNat 32 cnt :=
    (hag1 1009 (by decide) (.inr (by decide))).trans hwin
  let r₁ := SRegs.ofCore c₁
  have hc1Eq : r₁.toCore 0x001e#32 = c₁ := by rw [← hpc1]; exact SRegs.toCore_ofCore hnt1 hnp1
  have hr1sp : r₁.sp = c2Sp := hsp1
  have hb1 := (coreObsIoExec_of_slBlock4S c2_d_001e r₁ im₁ []
    (coreImemLoaded_of_imemMatchesImage 2 him1) (by simp [SLBlock4PreS, c2BSt3EvB, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c2BSt3EvB, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb1
  refine (hb1.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc1Eq.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₂ im₂ ⟨hc2, him2⟩ => ?_)
  subst hc2
  rw [him2]
  refine (c2_call_evWait c2_j_0020 (by decide) (by decide) 4#32 b
    (by rcases fin3_cases b with rfl | rfl | rfl <;> decide) him1 rfl rfl rfl (by exact hr1sp)
    (by simp [SRegs.toCore, BioRegs.get]) hsh1).trans
    (coreObsIoExec_pointwise fun c₃ im₃ ⟨him3, _, hnt3, hnp3, hpc3, hsp3⟩ => ?_)
  rw [him3]
  refine (c2_call_m2h c2_j_0022 (by decide) (by decide) zs.aIn zs.cVal
    him1 hnt3 hnp3 hpc3 hsp3).trans
    (coreObsIoExec_pointwise fun c₄ im₄ ⟨him4, hnt4, hnp4, hpc4, hsp4, hag4⟩ => ?_)
  have hsh4 : im₄.readWord (BitVec.ofNat 10 1008) = BitVec.ofNat 32 (bankSh b) :=
    (hag4 1008 (by decide) (.inr (by decide))).trans hsh1
  have hw4 : im₄.readWord (BitVec.ofNat 10 1009) = BitVec.ofNat 32 cnt :=
    (hag4 1009 (by decide) (.inr (by decide))).trans hw1
  let r₄ := SRegs.ofCore c₄
  have hc4Eq : r₄.toCore 0x0026#32 = c₄ := by rw [← hpc4]; exact SRegs.toCore_ofCore hnt4 hnp4
  have hr4sp : r₄.sp = c2Sp := hsp4
  have hb4 := (coreObsIoExec_of_slBlock4S c2_d_0026 r₄ im₄ []
    (coreImemLoaded_of_imemMatchesImage 2 him4) (by simp [SLBlock4PreS, c2BSt3EvY4, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c2BSt3EvY4, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb4
  refine (hb4.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc4Eq.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₅ im₅ ⟨hc5, him5⟩ => ?_)
  subst hc5; rw [him5]
  refine (c2_call_evWait c2_j_002a (by decide) (by decide) 32#32 b
    (by rcases fin3_cases b with rfl | rfl | rfl <;> decide) him4 rfl rfl rfl (by exact hr4sp)
    (by simp [SRegs.toCore, BioRegs.get]) hsh4).trans
    (coreObsIoExec_pointwise fun c₆ im₆ ⟨him6, _, hnt6, hnp6, hpc6, hsp6⟩ => ?_)
  rw [him6]
  refine (c2_call_m2h c2_j_002c (by decide) (by decide) zs.qyIn zs.dVal
    him4 hnt6 hnp6 hpc6 hsp6).trans
    (coreObsIoExec_pointwise fun c₇ im₇ ⟨him7, hnt7, hnp7, hpc7, hsp7, hag7⟩ => ?_)
  have hsh7 : im₇.readWord (BitVec.ofNat 10 1008) = BitVec.ofNat 32 (bankSh b) :=
    (hag7 1008 (by decide) (.inr (by decide))).trans hsh4
  have hw7 : im₇.readWord (BitVec.ofNat 10 1009) = BitVec.ofNat 32 cnt :=
    (hag7 1009 (by decide) (.inr (by decide))).trans hw4
  refine (c2_call_evAdv c2_j_0030 (by decide) (by decide) b him7 hnt7 hnp7 hpc7 hsp7 hsh7).trans
    (coreObsIoExec_pointwise fun c₈ im₈ ⟨him8, hnt8, hnp8, hpc8, hsp8, hsh8, hag8⟩ => ?_)
  have hw8 : im₈.readWord (BitVec.ofNat 10 1009) = BitVec.ofNat 32 cnt :=
    (hag8 1009 (by decide) (.inr (by decide))).trans hw7
  let r₈ := SRegs.ofCore c₈
  have hc8Eq : r₈.toCore 0x0032#32 = c₈ := by rw [← hpc8]; exact SRegs.toCore_ofCore hnt8 hnp8
  have hr8sp : r₈.sp = c2Sp := hsp8
  have hdec := (coreObsIoExec_of_slBlock4S c2_d_0032 r₈ im₈ []
    (coreImemLoaded_of_imemMatchesImage 2 him8)
    (by
      simp [SLBlock4PreS, c2BSt3Dec, Mini4PreS, execMini4S, SRegs.get, SRegs.set, hr8sp, c2Sp,
        isLocalWordAddr, isCoreStackAddr, coreStackBase])).1
  dsimp only [evalSLBlock4S, c2BSt3Dec, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hdec
  have ha64 : r₈.sp + BitVec.setWidth 32 (100 : Int64).toBitVec = 0x0fc4#32 :=
    hr8sp ▸ c2_sp_add_100
  rw [ha64] at hdec
  simp only [show (0x0fc4#32 : BitVec 32).extractLsb' 2 10 = BitVec.ofNat 10 1009 by decide,
    hw8, bv32_int64_neg1, bv32_add_neg1 hcnt1 (by omega)] at hdec
  let im₉ := im₈.writeWord (BitVec.ofNat 10 1009) (BitVec.ofNat 32 (cnt - 1))
  have hag9 : imemAgreeOutside im₈ im₉ 1009 1010 := c2_writeWord_agree im₈ 1009 _ (by decide)
  have him9 : ImemMatchesImage im₉ (imgOfCore 2) := c2_imem_preserve him8 hag9 (by decide)
  have hsh9 : im₉.readWord (BitVec.ofNat 10 1008) = BitVec.ofNat 32 (bankSh (nextBank3 b)) :=
    (hag9 1008 (by decide) (.inl (by decide))).trans hsh8
  have hw9 : im₉.readWord (BitVec.ofNat 10 1009) = BitVec.ofNat 32 (cnt - 1) :=
    WordMem.readWord_writeWord_same ..
  refine (hdec.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc8Eq.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₉ im₉' ⟨hc9, him9'⟩ => ?_)
  subst hc9 him9'
  by_cases h1 : cnt = 1
  · subst h1
    refine (branchS_exec c2_b_0038 _ im₉ (coreImemLoaded_of_imemMatchesImage 2 him9)
      (taken := false) (nextPc := 0x003a) (by simp [evalBrCond, SRegs.get]) (by decide)).conseq
      (fun _ _ h => h) fun c' im' ⟨hc', him'⟩ => ?_
    subst hc' him'
    exact ⟨him9, rfl, rfl, rfl, hr8sp, hsh9, hw9⟩
  · have hne0 : BitVec.ofNat 32 (cnt - 1) ≠ 0#32 := by
      intro heq
      have := congrArg BitVec.toNat heq
      simp [BitVec.toNat_ofNat] at this
      omega
    refine (branchS_exec c2_b_0038 _ im₉ (coreImemLoaded_of_imemMatchesImage 2 him9)
      (taken := true) (nextPc := 0x001a) (by simp [evalBrCond, SRegs.get, hne0]) (by decide)).conseq
      (fun _ _ h => h) fun c' im' ⟨hc', him'⟩ => ?_
    subst hc' him'
    simp only [h1, ↓reduceIte]
    exact ⟨him9, rfl, rfl, rfl, hr8sp, hsh9, hw9⟩

private theorem c2_bwd_iter_exec (b : Fin 3) (bs : Ecdh4BwdStep) (h2v : Nat) (cnt : Nat)
    (hcnt1 : 1 ≤ cnt) (hcntLe : cnt ≤ 7)
    {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 2)) (hnt : c₀.trapped = false)
    (hnp : c₀.pendingWb = none) (hpc : c₀.pc = 0x0044#32) (hsp : c₀.regs.get .sp = c2Sp)
    (hsh : im₀.readWord (BitVec.ofNat 10 1008) = BitVec.ofNat 32 (bankSh b))
    (hwin : im₀.readWord (BitVec.ofNat 10 1009) = BitVec.ofNat 32 cnt) :
    CoreObsIoExec 2 (c2BwdIterTrace b bs h2v (decide (cnt = 1)))
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 2) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = (if cnt = 1 then 0x0060#32 else 0x0044#32) ∧ c'.regs.get .sp = c2Sp ∧
        im'.readWord (BitVec.ofNat 10 1008) = BitVec.ofNat 32 (bankSh (nextBank3 b)) ∧
        im'.readWord (BitVec.ofNat 10 1009) = BitVec.ofNat 32 (cnt - 1)) := by
  unfold c2BwdIterTrace
  simp only [List.cons_append, List.nil_append]
  refine (c2_call_m2h c2_j_0044 (by decide) (by decide) bs.invZ2 bs.invZIn
    him hnt hnp hpc hsp).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨him1, hnt1, hnp1, hpc1, hsp1, hag1⟩ => ?_)
  have hsh1 : im₁.readWord (BitVec.ofNat 10 1008) = BitVec.ofNat 32 (bankSh b) :=
    (hag1 1008 (by decide) (.inr (by decide))).trans hsh
  have hw1 : im₁.readWord (BitVec.ofNat 10 1009) = BitVec.ofNat 32 cnt :=
    (hag1 1009 (by decide) (.inr (by decide))).trans hwin
  let r₁ := SRegs.ofCore c₁
  have hc1Eq : r₁.toCore 0x0048#32 = c₁ := by rw [← hpc1]; exact SRegs.toCore_ofCore hnt1 hnp1
  have hr1sp : r₁.sp = c2Sp := hsp1
  have hchk := (coreObsIoExec_of_slBlock4S c2_d_0048 r₁ im₁ []
    (coreImemLoaded_of_imemMatchesImage 2 him1)
    (by simp [SLBlock4PreS, c2BSt5Chk, Mini4PreS, SRegs.get, hr1sp, c2Sp, isLocalWordAddr])).1
  dsimp only [evalSLBlock4S, c2BSt5Chk, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hchk
  have ha64 : r₁.sp + BitVec.setWidth 32 (100 : Int64).toBitVec = 0x0fc4#32 :=
    hr1sp ▸ c2_sp_add_100
  rw [ha64] at hchk
  simp only [show (0x0fc4#32 : BitVec 32).extractLsb' 2 10 = BitVec.ofNat 10 1009 by decide,
    hw1] at hchk
  refine (hchk.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc1Eq.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₂ im₂ ⟨hc2, him2⟩ => ?_)
  subst hc2
  rw [him2]
  have hmid : CoreObsIoExec 2
      ((0x004c#32, none, .pure) ::
        (if decide (cnt = 1) then []
         else (0x0050#32, none, .pure) ::
           mul2HelperTrace 0x09c0 3 2 c2Sp (limb32 bs.invZIn 4) (limb32 bs.invZIn 5)
             (limb32 bs.invZIn 6) (limb32 bs.invZIn 7) (w8OfNat h2v)))
      (fun c im =>
        c = ({ r₁ with a0 := BitVec.ofNat 32 cnt, a1 := 1#32 }).toCore 0x004c#32 ∧ im = im₁)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 2) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = 0x0054#32 ∧ c'.regs.get .sp = c2Sp ∧
        im'.readWord (BitVec.ofNat 10 1008) = BitVec.ofNat 32 (bankSh b) ∧
        im'.readWord (BitVec.ofNat 10 1009) = BitVec.ofNat 32 cnt) := by
    by_cases h1 : cnt = 1
    · subst h1
      simp only [decide_true, ↓reduceIte]
      refine (branchS_exec c2_b_004c _ im₁ (coreImemLoaded_of_imemMatchesImage 2 him1)
        (taken := true) (nextPc := 0x0054) (by simp [evalBrCond, SRegs.get]) (by decide)).conseq
        (fun _ _ h => h) fun c' im' ⟨hc', him'⟩ => ?_
      subst hc'; rw [him']
      exact ⟨him1, rfl, rfl, rfl, hr1sp, hsh1, hw1⟩
    · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hne1 : BitVec.ofNat 32 cnt ≠ 1#32 := by
        intro heq
        have := congrArg BitVec.toNat heq
        simp [BitVec.toNat_ofNat] at this
        omega
      refine (branchS_exec c2_b_004c _ im₁ (coreImemLoaded_of_imemMatchesImage 2 him1)
        (taken := false) (nextPc := 0x0050)
        (by simp [evalBrCond, SRegs.get, hne1]) (by decide)).trans
        (coreObsIoExec_pointwise fun c₃ im₃ ⟨hc3, him3⟩ => ?_)
      subst hc3; rw [him3]
      refine (c2_call_m2h c2_j_0050 (by decide) (by decide) bs.invZIn h2v
        him1 rfl rfl rfl (by exact hr1sp)).conseq
        (fun _ _ h => h) fun c' im' ⟨him', hnt', hnp', hpc', hsp', hag'⟩ => ?_
      exact ⟨him', hnt', hnp', hpc', hsp',
        (hag' 1008 (by decide) (.inr (by decide))).trans hsh1,
        (hag' 1009 (by decide) (.inr (by decide))).trans hw1⟩
  simp only [catT, List.append_eq, List.nil_append]
  rw [← List.cons_append]
  refine hmid.trans
    (coreObsIoExec_pointwise fun c₄ im₄ ⟨him4, hnt4, hnp4, hpc4, hsp4, hsh4, hw4⟩ => ?_)
  refine (c2_call_evAdv c2_j_0054 (by decide) (by decide) b him4 hnt4 hnp4 hpc4 hsp4 hsh4).trans
    (coreObsIoExec_pointwise fun c₅ im₅ ⟨him5, hnt5, hnp5, hpc5, hsp5, hsh5, hag5⟩ => ?_)
  have hw5 : im₅.readWord (BitVec.ofNat 10 1009) = BitVec.ofNat 32 cnt :=
    (hag5 1009 (by decide) (.inr (by decide))).trans hw4
  let r₅ := SRegs.ofCore c₅
  have hc5Eq : r₅.toCore 0x0056#32 = c₅ := by rw [← hpc5]; exact SRegs.toCore_ofCore hnt5 hnp5
  have hr5sp : r₅.sp = c2Sp := hsp5
  have hdec := (coreObsIoExec_of_slBlock4S c2_d_0056 r₅ im₅ []
    (coreImemLoaded_of_imemMatchesImage 2 him5)
    (by
      simp [SLBlock4PreS, c2BSt5Dec, Mini4PreS, execMini4S, SRegs.get, SRegs.set, hr5sp, c2Sp,
        isLocalWordAddr, isCoreStackAddr, coreStackBase])).1
  dsimp only [evalSLBlock4S, c2BSt5Dec, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hdec
  have ha64_5 : r₅.sp + BitVec.setWidth 32 (100 : Int64).toBitVec = 0x0fc4#32 :=
    hr5sp ▸ c2_sp_add_100
  rw [ha64_5] at hdec
  simp only [show (0x0fc4#32 : BitVec 32).extractLsb' 2 10 = BitVec.ofNat 10 1009 by decide,
    hw5, bv32_int64_neg1, bv32_add_neg1 hcnt1 (by omega)] at hdec
  let im₆ := im₅.writeWord (BitVec.ofNat 10 1009) (BitVec.ofNat 32 (cnt - 1))
  have hag6 : imemAgreeOutside im₅ im₆ 1009 1010 := c2_writeWord_agree im₅ 1009 _ (by decide)
  have him6 : ImemMatchesImage im₆ (imgOfCore 2) := c2_imem_preserve him5 hag6 (by decide)
  have hsh6 : im₆.readWord (BitVec.ofNat 10 1008) = BitVec.ofNat 32 (bankSh (nextBank3 b)) :=
    (hag6 1008 (by decide) (.inl (by decide))).trans hsh5
  have hw6 : im₆.readWord (BitVec.ofNat 10 1009) = BitVec.ofNat 32 (cnt - 1) :=
    WordMem.readWord_writeWord_same ..
  refine (hdec.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc5Eq.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₆ im₆' ⟨hc6, him6'⟩ => ?_)
  subst hc6 him6'
  by_cases h1 : cnt = 1
  · subst h1
    refine (branchS_exec c2_b_005c _ im₆ (coreImemLoaded_of_imemMatchesImage 2 him6)
      (taken := false) (nextPc := 0x0060) (by simp [evalBrCond, SRegs.get]) (by decide)).conseq
      (fun _ _ h => h) fun c' im' ⟨hc', him'⟩ => ?_
    subst hc' him'
    exact ⟨him6, rfl, rfl, rfl, hr5sp, hsh6, hw6⟩
  · have hpos : (0#32 : BitVec 32).slt (BitVec.ofNat 32 (cnt - 1)) = true := by
      rcases (show cnt = 2 ∨ cnt = 3 ∨ cnt = 4 ∨ cnt = 5 ∨ cnt = 6 ∨ cnt = 7 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    refine (branchS_exec c2_b_005c _ im₆ (coreImemLoaded_of_imemMatchesImage 2 him6)
      (taken := true) (nextPc := 0x0044)
      (by simp [evalBrCond, SRegs.get, hpos]) (by decide)).conseq
      (fun _ _ h => h) fun c' im' ⟨hc', him'⟩ => ?_
    subst hc' him'
    simp only [h1, ↓reduceIte]
    exact ⟨him6, rfl, rfl, rfl, hr5sp, hsh6, hw6⟩

private theorem c2_win_iter_exec (b : Fin 3) (acc : Ecdh4Acc) (d4 : Ecdh4Dbl4) (m : Ecdh4Madd)
    (w : Nat) (hwLe : w ≤ 63)
    (hd4 : d4.s0.zNew < 2 ^ 256 ∧ d4.s0.zsqNew = ecdh4Sqr d4.s0.zNew ∧
           d4.s1.zNew < 2 ^ 256 ∧ d4.s1.zsqNew = ecdh4Sqr d4.s1.zNew ∧
           d4.s2.zNew < 2 ^ 256 ∧ d4.s2.zsqNew = ecdh4Sqr d4.s2.zNew ∧
           d4.s3.zNew < 2 ^ 256 ∧ d4.s3.zsqNew = ecdh4Sqr d4.s3.zNew)
    (hm : m.z3 < 2 ^ 256 ∧ m.zsqOut = ecdh4Sqr m.z3)
    {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 2)) (hnt : c₀.trapped = false)
    (hnp : c₀.pendingWb = none) (hpc : c₀.pc = 0x0068#32) (hsp : c₀.regs.get .sp = c2Sp)
    (hsh : im₀.readWord (BitVec.ofNat 10 1008) = BitVec.ofNat 32 (bankSh b))
    (hwin : im₀.readWord (BitVec.ofNat 10 1009) = BitVec.ofNat 32 w) :
    CoreObsIoExec 2 (c2WinTrace b acc d4 m (w == 0))
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 2) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = (if w = 0 then 0x0078#32 else 0x0068#32) ∧ c'.regs.get .sp = c2Sp ∧
        im'.readWord (BitVec.ofNat 10 1008) = BitVec.ofNat 32 (bankSh (nextBank3 b)) ∧
        im'.readWord (BitVec.ofNat 10 1009) = BitVec.ofNat 32 (if w = 0 then 0 else w - 1)) := by
  unfold c2WinTrace
  simp only [List.cons_append, List.nil_append]
  let r₀ := SRegs.ofCore c₀
  have hc0Eq : r₀.toCore 0x0068#32 = c₀ := by rw [← hpc]; exact SRegs.toCore_ofCore hnt hnp
  have hr0sp : r₀.sp = c2Sp := hsp
  have hli := (coreObsIoExec_of_slBlock4S c2_d_0068 r₀ im₀ []
    (coreImemLoaded_of_imemMatchesImage 2 him) (by simp [SLBlock4PreS, c2BSt7Li4, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c2BSt7Li4, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hli
  refine (hli.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc0Eq.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨hc1, him1⟩ => ?_)
  subst hc1; rw [him1]
  refine (jalRaS_exec c2_j_006a _ im₀ (coreImemLoaded_of_imemMatchesImage 2 him)
    (tgtPc := 0x009c) (by decide) (by decide)).trans
    (coreObsIoExec_pointwise fun c₂ im₂ ⟨hc2, him2⟩ => ?_)
  subst hc2; rw [him2]
  have hsteps : ∀ s ∈ [d4.s0, d4.s1, d4.s2, d4.s3],
      s.zNew < 2 ^ 256 ∧ s.zsqNew = ecdh4Sqr s.zNew := by
    intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact ⟨hd4.1, hd4.2.1⟩
    · exact ⟨hd4.2.2.1, hd4.2.2.2.1⟩
    · exact ⟨hd4.2.2.2.2.1, hd4.2.2.2.2.2.1⟩
    · exact ⟨hd4.2.2.2.2.2.2.1, hd4.2.2.2.2.2.2.2⟩
  refine (c2_do_dbl_n_exec b (calcAPre acc.x acc.zsq).1 (calcAPre acc.x acc.zsq).2
    [d4.s0, d4.s1, d4.s2, d4.s3] (by simp) (by simp) hsteps him rfl rfl rfl (by exact hr0sp)
    (by simp [SRegs.toCore, BioRegs.get]) (ra := 0x006c#32) rfl (by decide) hsh).trans
    (coreObsIoExec_pointwise fun c₃ im₃ ⟨him3, hnt3, hnp3, hpc3, hsp3, hsh3, hw3⟩ => ?_)
  have hsh3' : im₃.readWord (BitVec.ofNat 10 1008) = BitVec.ofNat 32 (bankSh (next2Bank3 b)) := by
    rw [hsh3]; rcases fin3_cases b with rfl | rfl | rfl <;> simp [bankSh, next2Bank3]
  let r₃ := SRegs.ofCore c₃
  have hc3Eq : r₃.toCore 0x006c#32 = c₃ := by rw [← hpc3]; exact SRegs.toCore_ofCore hnt3 hnp3
  have hr3sp : r₃.sp = c2Sp := hsp3
  refine ((jalRaS_exec c2_j_006c r₃ im₃ (coreImemLoaded_of_imemMatchesImage 2 him3)
    (tgtPc := 0x00d8) (by decide) (by decide)).conseq
    (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc3Eq.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₄ im₄ ⟨hc4, him4⟩ => ?_)
  subst hc4; rw [him4]
  refine (c2_do_madd_exec (next2Bank3 b) m hm.1 hm.2 him3 rfl rfl rfl (by exact hr3sp)
    (ra := 0x006e#32) rfl (by decide) hsh3').trans
    (coreObsIoExec_pointwise fun c₅ im₅ ⟨him5, hnt5, hnp5, hpc5, hsp5, hsh5, hw5⟩ => ?_)
  have hsh5' : im₅.readWord (BitVec.ofNat 10 1008) = BitVec.ofNat 32 (bankSh (nextBank3 b)) := by
    rw [hsh5]; rcases fin3_cases b with rfl | rfl | rfl <;> rfl
  have hw5' : im₅.readWord (BitVec.ofNat 10 1009) = BitVec.ofNat 32 w :=
    hw5.trans (hw3.trans hwin)
  let r₅ := SRegs.ofCore c₅
  have hc5Eq : r₅.toCore 0x006e#32 = c₅ := by rw [← hpc5]; exact SRegs.toCore_ofCore hnt5 hnp5
  have hr5sp : r₅.sp = c2Sp := hsp5
  have hld := (coreObsIoExec_of_slBlock4S c2_d_006e r₅ im₅ []
    (coreImemLoaded_of_imemMatchesImage 2 him5)
    (by simp [SLBlock4PreS, c2BSt7Ld, Mini4PreS, SRegs.get, hr5sp, c2Sp, isLocalWordAddr])).1
  dsimp only [evalSLBlock4S, c2BSt7Ld, execMini4S, slBlockEndPc, SRegs.get, SRegs.set] at hld
  have ha64 : r₅.sp + BitVec.setWidth 32 (100 : Int64).toBitVec = 0x0fc4#32 :=
    hr5sp ▸ c2_sp_add_100
  rw [ha64] at hld
  simp only [show (0x0fc4#32 : BitVec 32).extractLsb' 2 10 = BitVec.ofNat 10 1009 by decide,
    hw5'] at hld
  refine (hld.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc5Eq.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₆ im₆ ⟨hc6, him6⟩ => ?_)
  subst hc6; rw [him6]
  by_cases hw0 : w = 0
  · subst hw0
    simp only [beq_self_eq_true, ↓reduceIte]
    refine (branchS_exec c2_b_0070 _ im₅ (coreImemLoaded_of_imemMatchesImage 2 him5)
      (taken := true) (nextPc := 0x0078) (by simp [evalBrCond, SRegs.get]) (by decide)).conseq
      (fun _ _ h => h) fun c' im' ⟨hc', him'⟩ => ?_
    subst hc' him'
    exact ⟨him5, rfl, rfl, rfl, hr5sp, hsh5', hw5'⟩
  · simp only [show (w == 0) = false from beq_false_of_ne hw0, Bool.false_eq_true, ↓reduceIte, hw0]
    have hne0 : BitVec.ofNat 32 w ≠ 0#32 := by
      intro heq
      have := congrArg BitVec.toNat heq
      simp [BitVec.toNat_ofNat] at this
      omega
    refine (branchS_exec c2_b_0070 _ im₅ (coreImemLoaded_of_imemMatchesImage 2 him5)
      (taken := false) (nextPc := 0x0072)
      (by simp [evalBrCond, SRegs.get, hne0]) (by decide)).trans
      (coreObsIoExec_pointwise fun c₇ im₇ ⟨hc7, him7⟩ => ?_)
    subst hc7; rw [him7]
    have hdec := (coreObsIoExec_of_slBlock4S c2_d_0072 { r₅ with a0 := BitVec.ofNat 32 w } im₅ []
      (coreImemLoaded_of_imemMatchesImage 2 him5)
      (by
        simp [SLBlock4PreS, c2BSt7Dec, Mini4PreS, execMini4S, SRegs.get, SRegs.set, hr5sp, c2Sp,
          isCoreStackAddr, coreStackBase])).1
    dsimp only [evalSLBlock4S, c2BSt7Dec, execMini4S, slBlockEndPc, evalImmOp4,
      SRegs.get, SRegs.set] at hdec
    rw [ha64] at hdec
    simp only [show (0x0fc4#32 : BitVec 32).extractLsb' 2 10 = BitVec.ofNat 10 1009 by decide,
      bv32_int64_neg1, bv32_add_neg1 (by omega : 1 ≤ w) (by omega)] at hdec
    let im₈ := im₅.writeWord (BitVec.ofNat 10 1009) (BitVec.ofNat 32 (w - 1))
    have hag8 : imemAgreeOutside im₅ im₈ 1009 1010 := c2_writeWord_agree im₅ 1009 _ (by decide)
    have him8 : ImemMatchesImage im₈ (imgOfCore 2) := c2_imem_preserve him5 hag8 (by decide)
    refine hdec.trans (coreObsIoExec_pointwise fun c₈ im₈' ⟨hc8, him8'⟩ => ?_)
    subst hc8 him8'
    refine (jal0S_exec c2_j_0076 _ im₈ (coreImemLoaded_of_imemMatchesImage 2 him8)
      (tgtPc := 0x0068) (by decide)).conseq (fun _ _ h => h) fun c' im' ⟨hc', him'⟩ => ?_
    subst hc' him'
    exact ⟨him8, rfl, rfl, rfl, hr5sp,
      (hag8 1008 (by decide) (.inl (by decide))).trans hsh5',
      WordMem.readWord_writeWord_same ..⟩

private theorem c2_win_loop_exec (k : Nat) (tblX tblY : Nat → Nat) :
    ∀ (rem : Nat) (b : Fin 3), 1 ≤ rem → rem ≤ 64 →
    ∀ {c₀ : BioCoreState} {im₀ : Imem},
    ImemMatchesImage im₀ (imgOfCore 2) → c₀.trapped = false → c₀.pendingWb = none →
    c₀.pc = 0x0068#32 → c₀.regs.get .sp = c2Sp →
    im₀.readWord (BitVec.ofNat 10 1008) = BitVec.ofNat 32 (bankSh b) →
    im₀.readWord (BitVec.ofNat 10 1009) = BitVec.ofNat 32 (rem - 1) →
    CoreObsIoExec 2 (c2WinLoopTrace k tblX tblY rem b)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 2) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = 0x0078#32 ∧ c'.regs.get .sp = c2Sp ∧
        im'.readWord (BitVec.ofNat 10 1008) =
          BitVec.ofNat 32 (bankSh ⟨(b.val + rem) % 3, Nat.mod_lt _ (by decide)⟩))
  | 0, _, h1, _ => nomatch h1
  | 1, b, _, _ => by
    intro him hnt hnp hpc hsp hsh hwin
    dsimp only [c2WinLoopTrace]
    rw [List.append_nil]
    let prev := ecdh4MainAcc k tblX tblY 63
    let d4 := mkDbl4 k 0 tblX tblY prev
    let m := mkMadd d4.accOut d4.qx d4.qy d4.zeroQ
    have hstep := c2_win_iter_exec b prev d4 m 0 (by decide)
      ⟨ecdh4Mul_lt _ _, rfl, ecdh4Mul_lt _ _, rfl, ecdh4Mul_lt _ _, rfl, ecdh4Mul_lt _ _, rfl⟩
      ⟨ecdh4Mul_lt _ _, rfl⟩ him hnt hnp hpc hsp hsh hwin
    refine hstep.conseq (fun _ _ h => h) fun c' im' ⟨him', hnt', hnp', hpc', hsp', hsh', _⟩ => ?_
    exact ⟨him', hnt', hnp', hpc', hsp',
      by rw [hsh']; rcases fin3_cases b with rfl | rfl | rfl <;> rfl⟩
  | r + 2, b, _, hle => by
    intro him hnt hnp hpc hsp hsh hwin
    dsimp only [c2WinLoopTrace]
    let d := 63 - (r + 1)
    let prev := ecdh4MainAcc k tblX tblY d
    let d4 := mkDbl4 k (63 - d) tblX tblY prev
    let m := mkMadd d4.accOut d4.qx d4.qy d4.zeroQ
    have hstep := c2_win_iter_exec b prev d4 m (r + 1) (by omega)
      ⟨ecdh4Mul_lt _ _, rfl, ecdh4Mul_lt _ _, rfl, ecdh4Mul_lt _ _, rfl, ecdh4Mul_lt _ _, rfl⟩
      ⟨ecdh4Mul_lt _ _, rfl⟩ him hnt hnp hpc hsp hsh hwin
    simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel] at hstep
    refine hstep.trans
      (coreObsIoExec_pointwise fun c₁ im₁ ⟨him1, hnt1, hnp1, hpc1, hsp1, hsh1, hw1⟩ => ?_)
    have hrec := c2_win_loop_exec k tblX tblY (r + 1) (nextBank3 b) (by omega) (by omega)
      him1 hnt1 hnp1 hpc1 hsp1 hsh1 hw1
    refine hrec.conseq (fun _ _ h => h) fun c' im' ⟨him', hnt', hnp', hpc', hsp', hsh'⟩ => ?_
    exact ⟨him', hnt', hnp', hpc', hsp', by
      rw [hsh']
      congr 2
      ext
      rcases fin3_cases b with rfl | rfl | rfl <;> simp [nextBank3] <;> omega⟩

/-- **Core 2 End-to-End Firmware Execution Theorem (`core2_full_exec`):**
For every valid NIST P-256 ECDH input `inp`, Core 2 (`p256_ecdh_4core_c2`) executes
`core2FullTrace inp` from reset (`pc = 0`) through all 10 stages and parks cleanly at `0x0098`
(`CoreEndState 2`). -/
private noncomputable def c2Stages1to2Trace (py : Nat) : List CoreStepSpec :=
  catT
    [[(0x0000#32, none, .pure), (0x0004#32, none, .pure),
      (0x0006#32, some (true, 0x0fc0#32, 4), .pure),
      (0x0008#32, none, .pure), (0x000a#32, none, .pure),
      (0x000c#32, none, .evWait 1#32), (0x000e#32, none, .pure)],
     mul2HelperTrace 0x09c0 3 2 c2Sp (limb32 py 4) (limb32 py 5) (limb32 py 6) (limb32 py 7)
       (w8OfNat ecdh4R2),
     [(0x0012#32, none, .pure)], evAdvWaitATrace 0x020c c2ShAddr 0,
     [(0x0014#32, none, .pure)], evAdvWaitATrace 0x020c c2ShAddr 7]

private noncomputable def c2Stages3to4Trace (M : Ecdh4Model) : List CoreStepSpec :=
  catT
    [[(0x0016#32, none, .pure), (0x0018#32, some (true, 0x0fc4#32, 4), .pure)],
     c2ZadduIterTrace 2 (zadduStepAt M.st1 M.st2 0),
     c2ZadduIterTrace 0 (zadduStepAt M.st1 M.st2 1),
     c2ZadduIterTrace 1 (zadduStepAt M.st1 M.st2 2),
     c2ZadduIterTrace 2 (zadduStepAt M.st1 M.st2 3),
     c2ZadduIterTrace 0 (zadduStepAt M.st1 M.st2 4),
     c2ZadduIterTrace 1 (zadduStepAt M.st1 M.st2 5),
     [(0x003a#32, none, .pure), (0x003c#32, none, .pure)],
     c2SafeGcdTrace M.sg1 false,
     [(0x003e#32, none, .pure)], evAdvWaitATrace 0x020c c2ShAddr 14]

private noncomputable def c2Stage5Trace (M : Ecdh4Model) : List CoreStepSpec :=
  catT
    [[(0x0040#32, none, .pure), (0x0042#32, some (true, 0x0fc4#32, 4), .pure)],
     c2BwdIterTrace 0 (ecdh4BwdStepAt M.fwd6 M.sg1.dOut 0) (M.fwd6.h2s 5) false,
     c2BwdIterTrace 1 (ecdh4BwdStepAt M.fwd6 M.sg1.dOut 1) (M.fwd6.h2s 4) false,
     c2BwdIterTrace 2 (ecdh4BwdStepAt M.fwd6 M.sg1.dOut 2) (M.fwd6.h2s 3) false,
     c2BwdIterTrace 0 (ecdh4BwdStepAt M.fwd6 M.sg1.dOut 3) (M.fwd6.h2s 2) false,
     c2BwdIterTrace 1 (ecdh4BwdStepAt M.fwd6 M.sg1.dOut 4) (M.fwd6.h2s 1) false,
     c2BwdIterTrace 2 (ecdh4BwdStepAt M.fwd6 M.sg1.dOut 5) (M.fwd6.h2s 0) false,
     c2BwdIterTrace 0 (ecdh4BwdStepAt M.fwd6 M.sg1.dOut 6) 0 true]

private noncomputable def c2Stages6to10Trace (k : Nat) (M : Ecdh4Model) : List CoreStepSpec :=
  let (s8A, s8T) := calcAPre M.win0Dbl4.accOut.x M.win0Dbl4.accOut.zsq
  catT
    [[(0x0060#32, none, .pure)], evAdvWaitATrace 0x020c c2ShAddr 7,
     [(0x0062#32, none, .pure), (0x0066#32, some (true, 0x0fc4#32, 4), .pure)],
     c2WinLoopTrace k M.bwd7.tblX M.bwd7.tblY 64 2,
     [(0x0078#32, none, .pure)], evAdvWaitATrace 0x020c c2ShAddr 0,
     [(0x007a#32, none, .pure), (0x007c#32, none, .pure)],
     c2DblNTrace 1 s8A s8T [M.dbl1Step],
     [(0x007e#32, none, .pure), (0x0080#32, none, .pure)],
     c2SafeGcdTrace M.sg2 true,
     [(0x0082#32, none, .pure)], evAdvWaitATrace 0x020c c2ShAddr 0,
     [(0x0084#32, none, .pure), (0x0086#32, none, .pure)],
     evWaitTrace 0x0200 c2ShAddr (4#32 <<< 7),
     [(0x0088#32, none, .pure), (0x008a#32, none, .pure)],
     pop8Trace 0x01d8 2 c2P0 (w8OfNat M.sharedRaw),
     [(0x008c#32, none, .pure), (0x008e#32, none, .pure), (0x0090#32, none, .pure)],
     feFreezeTrace 0x02e0#32 0x0228#32 c2P0 c2P0 0x0092#32,
     [(0x0092#32, none, .pure), (0x0094#32, none, .pure)],
     push8Trace 0x01c4 2 c2P0 (w8OfNat M.sharedOut),
     [(0x0096#32, none, .fifoPush 1 0#32)]]

private theorem core2FullTraceOf_split (k py : Nat) (M : Ecdh4Model) :
    core2FullTraceOf k py M =
      c2Stages1to2Trace py ++ c2Stages3to4Trace M ++ c2Stage5Trace M ++ c2Stages6to10Trace k M := by
  unfold core2FullTraceOf c2Stages1to2Trace c2Stages3to4Trace c2Stage5Trace c2Stages6to10Trace
  dsimp only [catT]
  repeat rw [List.append_assoc]

private theorem core2_stages1to2_exec (py : Nat) :
    CoreObsIoExec 2 (c2Stages1to2Trace py)
      (fun c im => ImemMatchesImage im (imgOfCore 2) ∧ c.trapped = false ∧
        c.pendingWb = none ∧ c.pc = 0#32)
      (fun c im => ImemMatchesImage im (imgOfCore 2) ∧ c.trapped = false ∧
        c.pendingWb = none ∧ c.pc = 0x0016#32 ∧ c.regs.get .sp = c2Sp ∧
        im.readWord (BitVec.ofNat 10 1008) = BitVec.ofNat 32 (bankSh 2)) := by
  refine coreObsIoExec_pointwise fun c₀ im₀ ⟨him0, hnt0, hnp0, hpc0⟩ => ?_
  unfold c2Stages1to2Trace
  simp only [List.cons_append, List.nil_append]
  let r₀ := SRegs.ofCore c₀
  have hc0Eq : r₀.toCore 0#32 = c₀ := by rw [← hpc0]; exact SRegs.toCore_ofCore hnt0 hnp0
  have hd1 : decodeSLBlock4 2 0x0000 2 =
      some [(0x0000, .imm .lui .sp .x0 1, 4), (0x0004, .imm .addi .sp .sp (-160), 2)] := by
    decide +kernel
  have hd2 : decodeSLBlock4 2 0x0006 3 =
      some [(0x0006, .sw .x0 .sp 96, 2), (0x0008, .imm .addi .a3 .x0 1, 2),
        (0x000a, .bin .add .x27 .x0 .a3, 2)] := by decide +kernel
  have hspInit : ((BitVec.setWidth 32 (1 : Int64).toBitVec <<< 12) +
      BitVec.setWidth 32 (-160 : Int64).toBitVec) = c2Sp := by decide
  have h1 := (coreObsIoExec_of_slBlock4S hd1 r₀ im₀ []
    (coreImemLoaded_of_imemMatchesImage 2 him0) (by simp [SLBlock4PreS, Mini4PreS])).1
  dsimp only [evalSLBlock4S, execMini4S, slBlockEndPc, evalImmOp4, SRegs.get, SRegs.set] at h1
  rw [hspInit] at h1
  refine (h1.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc0Eq.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₀' im₀' ⟨hc0', him0'⟩ => ?_)
  subst hc0'; rw [him0']
  have hpro := (coreObsIoExec_of_slBlock4S hd2 { r₀ with sp := c2Sp } im₀ []
    (coreImemLoaded_of_imemMatchesImage 2 him0)
    (by
      dsimp only [SLBlock4PreS, Mini4PreS, execMini4S, SRegs.get, SRegs.set]
      rw [c2_sp_add_96]
      refine ⟨?_, trivial, trivial, trivial⟩
      unfold isCoreStackAddr coreStackBase; decide)).1
  dsimp only [evalSLBlock4S, execMini4S, slBlockEndPc, evalImmOp4, evalBinOp4,
    SRegs.get, SRegs.set] at hpro
  rw [c2_sp_add_96] at hpro
  have h1008 : (0x0fc0#32 : BitVec 32).extractLsb' 2 10 = BitVec.ofNat 10 1008 := by decide
  have ha3 : 0#32 + BitVec.setWidth 32 (1 : Int64).toBitVec = 1#32 := by decide
  have hx27 : (0#32 : BitVec 32) + 1#32 = 1#32 := by decide
  rw [h1008, ha3, hx27] at hpro
  let im₁ := im₀.writeWord (BitVec.ofNat 10 1008) 0#32
  have hag1 : imemAgreeOutside im₀ im₁ 1008 1009 := c2_writeWord_agree im₀ 1008 0#32 (by decide)
  have him1 : ImemMatchesImage im₁ (imgOfCore 2) := c2_imem_preserve him0 hag1 (by decide)
  have hsh0 : im₁.readWord (BitVec.ofNat 10 1008) = BitVec.ofNat 32 (bankSh 0) :=
    WordMem.readWord_writeWord_same ..
  refine hpro.trans (coreObsIoExec_pointwise fun c₁ im₁' ⟨hc1, him1'⟩ => ?_)
  subst hc1; rw [him1']
  refine (coreObsIoExec_evWait c2_w_000c (mask := 1#32) (by decide)
    (P := fun c im => c = ({ r₀ with sp := c2Sp, a3 := 1#32, x27 := 1#32 }).toCore 0x000c#32 ∧
      im = im₁)
    (Q := fun c im => im = im₁ ∧ c.trapped = false ∧ c.pendingWb = none ∧
      c.pc = 0x000e#32 ∧ c.regs.get .sp = c2Sp)
    fun c im ⟨hc, himx⟩ => by
      subst hc; rw [himx]
      refine ⟨coreImemLoaded_of_imemMatchesImage 2 him1, rfl, rfl, rfl, rfl, fun v => ?_⟩
      exact ⟨rfl, rfl, rfl, show (0x000c#32 + 2#32) &&& ~~~1#32 = 0x000e#32 by decide, rfl⟩).trans
    (coreObsIoExec_pointwise fun c₂ im₂ ⟨him2, hnt2, hnp2, hpc2, hsp2⟩ => ?_)
  rw [him2]
  refine (c2_call_m2h c2_j_000e (by decide) (by decide) py ecdh4R2
    him1 hnt2 hnp2 hpc2 hsp2).trans
    (coreObsIoExec_pointwise fun c₃ im₃ ⟨him3, hnt3, hnp3, hpc3, hsp3, hag3⟩ => ?_)
  have hsh3 : im₃.readWord (BitVec.ofNat 10 1008) = BitVec.ofNat 32 (bankSh 0) :=
    (hag3 1008 (by decide) (.inr (by decide))).trans hsh0
  refine (c2_call_evAdv c2_j_0012 (by decide) (by decide) 0 him3 hnt3 hnp3 hpc3 hsp3 hsh3).trans
    (coreObsIoExec_pointwise fun c₄ im₄ ⟨him4, hnt4, hnp4, hpc4, hsp4, hsh4, _⟩ => ?_)
  refine (c2_call_evAdv c2_j_0014 (by decide) (by decide) 1 him4 hnt4 hnp4 hpc4 hsp4 hsh4).conseq
    (fun _ _ h => h) fun c₅ im₅ ⟨him5, hnt5, hnp5, hpc5, hsp5, hsh5, _⟩ =>
    ⟨him5, hnt5, hnp5, hpc5, hsp5, hsh5⟩

private theorem core2_stages3to4_exec (M : Ecdh4Model)
    (hSg1Eq : M.sg1 = mkSgRun M.fwd6.zCur constE0Mont)
    (hSg1Nz : ecdh4Freeze M.fwd6.zCur ≠ 0) :
    CoreObsIoExec 2 (c2Stages3to4Trace M)
      (fun c im => ImemMatchesImage im (imgOfCore 2) ∧ c.trapped = false ∧
        c.pendingWb = none ∧ c.pc = 0x0016#32 ∧ c.regs.get .sp = c2Sp ∧
        im.readWord (BitVec.ofNat 10 1008) = BitVec.ofNat 32 (bankSh 2))
      (fun c im => ImemMatchesImage im (imgOfCore 2) ∧ c.trapped = false ∧
        c.pendingWb = none ∧ c.pc = 0x0040#32 ∧ c.regs.get .sp = c2Sp ∧
        im.readWord (BitVec.ofNat 10 1008) = BitVec.ofNat 32 (bankSh 0)) := by
  refine coreObsIoExec_pointwise fun c₅ im₅ ⟨him5, hnt5, hnp5, hpc5, hsp5, hsh5⟩ => ?_
  unfold c2Stages3to4Trace
  simp only [List.cons_append, List.nil_append]
  let r₅ := SRegs.ofCore c₅
  have hc5Eq : r₅.toCore 0x0016#32 = c₅ := by rw [← hpc5]; exact SRegs.toCore_ofCore hnt5 hnp5
  have hr5sp : r₅.sp = c2Sp := hsp5
  have hzInit := (coreObsIoExec_of_slBlock4S c2_d_0016 r₅ im₅ []
    (coreImemLoaded_of_imemMatchesImage 2 him5)
    (by
      simp [SLBlock4PreS, c2BSt3Init, Mini4PreS, execMini4S, SRegs.get, SRegs.set, hr5sp, c2Sp,
        isCoreStackAddr, coreStackBase])).1
  dsimp only [evalSLBlock4S, c2BSt3Init, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hzInit
  have ha64_5 : r₅.sp + BitVec.setWidth 32 (100 : Int64).toBitVec = 0x0fc4#32 :=
    hr5sp ▸ c2_sp_add_100
  rw [ha64_5] at hzInit
  simp only [show (0x0fc4#32 : BitVec 32).extractLsb' 2 10 =
    BitVec.ofNat 10 1009 by decide] at hzInit
  let im₆ := im₅.writeWord (BitVec.ofNat 10 1009) (BitVec.ofNat 32 6)
  have hag6 : imemAgreeOutside im₅ im₆ 1009 1010 := c2_writeWord_agree im₅ 1009 _ (by decide)
  have him6 : ImemMatchesImage im₆ (imgOfCore 2) := c2_imem_preserve him5 hag6 (by decide)
  have hsh6 : im₆.readWord (BitVec.ofNat 10 1008) = BitVec.ofNat 32 (bankSh 2) :=
    (hag6 1008 (by decide) (.inl (by decide))).trans hsh5
  have hw6 : im₆.readWord (BitVec.ofNat 10 1009) = BitVec.ofNat 32 6 :=
    WordMem.readWord_writeWord_same ..
  refine (hzInit.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc5Eq.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₆ im₆' ⟨hc6, him6'⟩ => ?_)
  subst hc6; rw [him6']
  refine (c2_zaddu_iter_exec 2 (zadduStepAt M.st1 M.st2 0) 6 (by decide) (by decide)
    him6 rfl rfl rfl (by exact hr5sp) hsh6 hw6).trans
    (coreObsIoExec_pointwise fun c₇ im₇ ⟨him7, hnt7, hnp7, hpc7, hsp7, hsh7, hw7⟩ => ?_)
  refine (c2_zaddu_iter_exec 0 (zadduStepAt M.st1 M.st2 1) 5 (by decide) (by decide)
    him7 hnt7 hnp7 hpc7 hsp7 hsh7 hw7).trans
    (coreObsIoExec_pointwise fun c₈ im₈ ⟨him8, hnt8, hnp8, hpc8, hsp8, hsh8, hw8⟩ => ?_)
  refine (c2_zaddu_iter_exec 1 (zadduStepAt M.st1 M.st2 2) 4 (by decide) (by decide)
    him8 hnt8 hnp8 hpc8 hsp8 hsh8 hw8).trans
    (coreObsIoExec_pointwise fun c₉ im₉ ⟨him9, hnt9, hnp9, hpc9, hsp9, hsh9, hw9⟩ => ?_)
  refine (c2_zaddu_iter_exec 2 (zadduStepAt M.st1 M.st2 3) 3 (by decide) (by decide)
    him9 hnt9 hnp9 hpc9 hsp9 hsh9 hw9).trans
    (coreObsIoExec_pointwise fun c₁₀ im₁₀ ⟨him10, hnt10, hnp10, hpc10, hsp10, hsh10, hw10⟩ => ?_)
  refine (c2_zaddu_iter_exec 0 (zadduStepAt M.st1 M.st2 4) 2 (by decide) (by decide)
    him10 hnt10 hnp10 hpc10 hsp10 hsh10 hw10).trans
    (coreObsIoExec_pointwise fun c₁₁ im₁₁ ⟨him11, hnt11, hnp11, hpc11, hsp11, hsh11, hw11⟩ => ?_)
  refine (c2_zaddu_iter_exec 1 (zadduStepAt M.st1 M.st2 5) 1 (by decide) (by decide)
    him11 hnt11 hnp11 hpc11 hsp11 hsh11 hw11).trans
    (coreObsIoExec_pointwise fun c₁₂ im₁₂ ⟨him12, hnt12, hnp12, hpc12, hsp12, hsh12, _⟩ => ?_)
  simp only [↓reduceIte] at hpc12
  let r₁₂ := SRegs.ofCore c₁₂
  have hc12Eq : r₁₂.toCore 0x003a#32 = c₁₂ := by rw [← hpc12]; exact SRegs.toCore_ofCore hnt12 hnp12
  have hr12sp : r₁₂.sp = c2Sp := hsp12
  have hs4li := (coreObsIoExec_of_slBlock4S c2_d_003a r₁₂ im₁₂ []
    (coreImemLoaded_of_imemMatchesImage 2 him12) (by simp [SLBlock4PreS, c2BSt4Li, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c2BSt4Li, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hs4li
  refine (hs4li.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc12Eq.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁₃ im₁₃ ⟨hc13, him13⟩ => ?_)
  subst hc13; rw [him13]
  refine (jalRaS_exec c2_j_003c _ im₁₂ (coreImemLoaded_of_imemMatchesImage 2 him12)
    (tgtPc := 0x0108) (by decide) (by decide)).trans
    (coreObsIoExec_pointwise fun c₁₄ im₁₄ ⟨hc14, him14⟩ => ?_)
  rw [him14]
  have hsg1 := c2_safegcd_exec M.fwd6.zCur false hSg1Nz (c₀ := c₁₄)
    him12 (hc14 ▸ rfl) (hc14 ▸ rfl) (hc14 ▸ rfl) (by rw [hc14]; exact hr12sp)
    (by rw [hc14]; simp [SRegs.toCore, BioRegs.get])
    (ra := 0x003e#32) (by rw [hc14]; simp [SRegs.toCore, BioRegs.get]) (by decide)
  simp only [Bool.false_eq_true, ↓reduceIte] at hsg1
  rw [← hSg1Eq] at hsg1
  refine hsg1.trans
    (coreObsIoExec_pointwise fun c₁₅ im₁₅ ⟨him15, hnt15, hnp15, hpc15, hsp15, hsh15, _⟩ => ?_)
  refine (c2_call_evAdv c2_j_003e (by decide) (by decide) 2 him15 hnt15 hnp15 hpc15 hsp15
    (hsh15.trans hsh12)).conseq (fun _ _ h => h)
    fun c₁₆ im₁₆ ⟨him16, hnt16, hnp16, hpc16, hsp16, hsh16, _⟩ =>
    ⟨him16, hnt16, hnp16, hpc16, hsp16, hsh16⟩

private theorem core2_stage5_exec (M : Ecdh4Model) :
    CoreObsIoExec 2 (c2Stage5Trace M)
      (fun c im => ImemMatchesImage im (imgOfCore 2) ∧ c.trapped = false ∧
        c.pendingWb = none ∧ c.pc = 0x0040#32 ∧ c.regs.get .sp = c2Sp ∧
        im.readWord (BitVec.ofNat 10 1008) = BitVec.ofNat 32 (bankSh 0))
      (fun c im => ImemMatchesImage im (imgOfCore 2) ∧ c.trapped = false ∧
        c.pendingWb = none ∧ c.pc = 0x0060#32 ∧ c.regs.get .sp = c2Sp ∧
        im.readWord (BitVec.ofNat 10 1008) = BitVec.ofNat 32 (bankSh 1)) := by
  refine coreObsIoExec_pointwise fun c₁₆ im₁₆ ⟨him16, hnt16, hnp16, hpc16, hsp16, hsh16⟩ => ?_
  unfold c2Stage5Trace
  simp only [List.cons_append, List.nil_append]
  let r₁₆ := SRegs.ofCore c₁₆
  have hc16Eq : r₁₆.toCore 0x0040#32 = c₁₆ := by rw [← hpc16]; exact SRegs.toCore_ofCore hnt16 hnp16
  have hr16sp : r₁₆.sp = c2Sp := hsp16
  have hbInit := (coreObsIoExec_of_slBlock4S c2_d_0040 r₁₆ im₁₆ []
    (coreImemLoaded_of_imemMatchesImage 2 him16)
    (by
      simp [SLBlock4PreS, c2BSt5Init, Mini4PreS, execMini4S, SRegs.get, SRegs.set, hr16sp, c2Sp,
        isCoreStackAddr, coreStackBase])).1
  dsimp only [evalSLBlock4S, c2BSt5Init, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hbInit
  have ha64_16 : r₁₆.sp + BitVec.setWidth 32 (100 : Int64).toBitVec = 0x0fc4#32 :=
    hr16sp ▸ c2_sp_add_100
  rw [ha64_16] at hbInit
  simp only [show (0x0fc4#32 : BitVec 32).extractLsb' 2 10 =
    BitVec.ofNat 10 1009 by decide] at hbInit
  let im₁₇ := im₁₆.writeWord (BitVec.ofNat 10 1009) (BitVec.ofNat 32 7)
  have hag17 : imemAgreeOutside im₁₆ im₁₇ 1009 1010 := c2_writeWord_agree im₁₆ 1009 _ (by decide)
  have him17 : ImemMatchesImage im₁₇ (imgOfCore 2) := c2_imem_preserve him16 hag17 (by decide)
  have hsh17 : im₁₇.readWord (BitVec.ofNat 10 1008) = BitVec.ofNat 32 (bankSh 0) :=
    (hag17 1008 (by decide) (.inl (by decide))).trans hsh16
  have hw17 : im₁₇.readWord (BitVec.ofNat 10 1009) = BitVec.ofNat 32 7 :=
    WordMem.readWord_writeWord_same ..
  refine (hbInit.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc16Eq.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁₇ im₁₇' ⟨hc17, him17'⟩ => ?_)
  subst hc17; rw [him17']
  refine (c2_bwd_iter_exec 0 (ecdh4BwdStepAt M.fwd6 M.sg1.dOut 0) (M.fwd6.h2s 5) 7
    (by decide) (by decide) him17 rfl rfl rfl (by exact hr16sp) hsh17 hw17).trans
    (coreObsIoExec_pointwise fun c₁₈ im₁₈ ⟨him18, hnt18, hnp18, hpc18, hsp18, hsh18, hw18⟩ => ?_)
  refine (c2_bwd_iter_exec 1 (ecdh4BwdStepAt M.fwd6 M.sg1.dOut 1) (M.fwd6.h2s 4) 6
    (by decide) (by decide) him18 hnt18 hnp18 hpc18 hsp18 hsh18 hw18).trans
    (coreObsIoExec_pointwise fun c₁₉ im₁₉ ⟨him19, hnt19, hnp19, hpc19, hsp19, hsh19, hw19⟩ => ?_)
  refine (c2_bwd_iter_exec 2 (ecdh4BwdStepAt M.fwd6 M.sg1.dOut 2) (M.fwd6.h2s 3) 5
    (by decide) (by decide) him19 hnt19 hnp19 hpc19 hsp19 hsh19 hw19).trans
    (coreObsIoExec_pointwise fun c₂₀ im₂₀ ⟨him20, hnt20, hnp20, hpc20, hsp20, hsh20, hw20⟩ => ?_)
  refine (c2_bwd_iter_exec 0 (ecdh4BwdStepAt M.fwd6 M.sg1.dOut 3) (M.fwd6.h2s 2) 4
    (by decide) (by decide) him20 hnt20 hnp20 hpc20 hsp20 hsh20 hw20).trans
    (coreObsIoExec_pointwise fun c₂₁ im₂₁ ⟨him21, hnt21, hnp21, hpc21, hsp21, hsh21, hw21⟩ => ?_)
  refine (c2_bwd_iter_exec 1 (ecdh4BwdStepAt M.fwd6 M.sg1.dOut 4) (M.fwd6.h2s 1) 3
    (by decide) (by decide) him21 hnt21 hnp21 hpc21 hsp21 hsh21 hw21).trans
    (coreObsIoExec_pointwise fun c₂₂ im₂₂ ⟨him22, hnt22, hnp22, hpc22, hsp22, hsh22, hw22⟩ => ?_)
  refine (c2_bwd_iter_exec 2 (ecdh4BwdStepAt M.fwd6 M.sg1.dOut 5) (M.fwd6.h2s 0) 2
    (by decide) (by decide) him22 hnt22 hnp22 hpc22 hsp22 hsh22 hw22).trans
    (coreObsIoExec_pointwise fun c₂₃ im₂₃ ⟨him23, hnt23, hnp23, hpc23, hsp23, hsh23, hw23⟩ => ?_)
  refine (c2_bwd_iter_exec 0 (ecdh4BwdStepAt M.fwd6 M.sg1.dOut 6) 0 1
    (by decide) (by decide) him23 hnt23 hnp23 hpc23 hsp23 hsh23 hw23).conseq
    (fun _ _ h => h) fun c₂₄ im₂₄ ⟨him24, hnt24, hnp24, hpc24, hsp24, hsh24, _⟩ =>
    ⟨him24, hnt24, hnp24, by simpa using hpc24, hsp24, hsh24⟩

private theorem core2_stages6to10_exec (k : Nat) (M : Ecdh4Model)
    (hSg2Eq : M.sg2 = mkSgRun M.zFin constE0Fin)
    (hSg2Nz : ecdh4Freeze M.zFin ≠ 0)
    (hd1 : M.dbl1Step.zNew < 2 ^ 256 ∧ M.dbl1Step.zsqNew = ecdh4Sqr M.dbl1Step.zNew)
    (hshRawLt : M.sharedRaw < 2 ^ 256)
    (hshOutEq : M.sharedOut = ecdh4Freeze M.sharedRaw) :
    CoreObsIoExec 2 (c2Stages6to10Trace k M)
      (fun c im => ImemMatchesImage im (imgOfCore 2) ∧ c.trapped = false ∧
        c.pendingWb = none ∧ c.pc = 0x0060#32 ∧ c.regs.get .sp = c2Sp ∧
        im.readWord (BitVec.ofNat 10 1008) = BitVec.ofNat 32 (bankSh 1))
      (fun c im => CoreEndState 2 c im ∧ ImemMatchesImage im (imgOfCore 2)) := by
  refine coreObsIoExec_pointwise fun c₂₄ im₂₄ ⟨him24, hnt24, hnp24, hpc24, hsp24, hsh24⟩ => ?_
  unfold c2Stages6to10Trace
  simp only [List.cons_append, List.nil_append]
  refine (c2_call_evAdv c2_j_0060 (by decide)
    (by decide) 1 him24 hnt24 hnp24 hpc24 hsp24 hsh24).trans
    (coreObsIoExec_pointwise fun c₂₅ im₂₅ ⟨him25, hnt25, hnp25, hpc25, hsp25, hsh25, _⟩ => ?_)
  let r₂₅ := SRegs.ofCore c₂₅
  have hc25Eq : r₂₅.toCore 0x0062#32 = c₂₅ := by rw [← hpc25]; exact SRegs.toCore_ofCore hnt25 hnp25
  have hr25sp : r₂₅.sp = c2Sp := hsp25
  have hwInit := (coreObsIoExec_of_slBlock4S c2_d_0062 r₂₅ im₂₅ []
    (coreImemLoaded_of_imemMatchesImage 2 him25)
    (by
      simp [SLBlock4PreS, c2BSt7Init, Mini4PreS, execMini4S, SRegs.get, SRegs.set, hr25sp, c2Sp,
        isCoreStackAddr, coreStackBase])).1
  dsimp only [evalSLBlock4S, c2BSt7Init, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hwInit
  have ha64_25 : r₂₅.sp + BitVec.setWidth 32 (100 : Int64).toBitVec = 0x0fc4#32 :=
    hr25sp ▸ c2_sp_add_100
  rw [ha64_25] at hwInit
  simp only [show (0x0fc4#32 : BitVec 32).extractLsb' 2 10 =
    BitVec.ofNat 10 1009 by decide] at hwInit
  let im₂₆ := im₂₅.writeWord (BitVec.ofNat 10 1009) (BitVec.ofNat 32 63)
  have hag26 : imemAgreeOutside im₂₅ im₂₆ 1009 1010 := c2_writeWord_agree im₂₅ 1009 _ (by decide)
  have him26 : ImemMatchesImage im₂₆ (imgOfCore 2) := c2_imem_preserve him25 hag26 (by decide)
  have hsh26 : im₂₆.readWord (BitVec.ofNat 10 1008) = BitVec.ofNat 32 (bankSh 2) :=
    (hag26 1008 (by decide) (.inl (by decide))).trans hsh25
  have hw26 : im₂₆.readWord (BitVec.ofNat 10 1009) = BitVec.ofNat 32 63 :=
    WordMem.readWord_writeWord_same ..
  refine (hwInit.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc25Eq.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₂₆ im₂₆' ⟨hc26, him26'⟩ => ?_)
  subst hc26; rw [him26']
  refine (c2_win_loop_exec k M.bwd7.tblX M.bwd7.tblY 64 2 (by decide) (by decide)
    him26 rfl rfl rfl (by exact hr25sp) hsh26 hw26).trans
    (coreObsIoExec_pointwise fun c₂₇ im₂₇ ⟨him27, hnt27, hnp27, hpc27, hsp27, hsh27⟩ => ?_)
  refine (c2_call_evAdv c2_j_0078 (by decide)
    (by decide) 0 him27 hnt27 hnp27 hpc27 hsp27 hsh27).trans
    (coreObsIoExec_pointwise fun c₂₈ im₂₈ ⟨him28, hnt28, hnp28, hpc28, hsp28, hsh28, _⟩ => ?_)
  let r₂₈ := SRegs.ofCore c₂₈
  have hc28Eq : r₂₈.toCore 0x007a#32 = c₂₈ := by rw [← hpc28]; exact SRegs.toCore_ofCore hnt28 hnp28
  have hr28sp : r₂₈.sp = c2Sp := hsp28
  have hs8li := (coreObsIoExec_of_slBlock4S c2_d_007a r₂₈ im₂₈ []
    (coreImemLoaded_of_imemMatchesImage 2 him28) (by simp [SLBlock4PreS, c2BSt8Li1, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c2BSt8Li1, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hs8li
  refine (hs8li.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc28Eq.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₂₉ im₂₉ ⟨hc29, him29⟩ => ?_)
  subst hc29; rw [him29]
  refine (jalRaS_exec c2_j_007c _ im₂₈ (coreImemLoaded_of_imemMatchesImage 2 him28)
    (tgtPc := 0x009c) (by decide) (by decide)).trans
    (coreObsIoExec_pointwise fun c₃₀ im₃₀ ⟨hc30, him30⟩ => ?_)
  subst hc30; rw [him30]
  have hdbl1St : ∀ s ∈ [M.dbl1Step], s.zNew < 2 ^ 256 ∧ s.zsqNew = ecdh4Sqr s.zNew := by
    intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst hs
    exact hd1
  refine (c2_do_dbl_n_exec 1 (calcAPre M.win0Dbl4.accOut.x M.win0Dbl4.accOut.zsq).1
    (calcAPre M.win0Dbl4.accOut.x M.win0Dbl4.accOut.zsq).2 [M.dbl1Step]
    (by simp) (by simp) hdbl1St him28 rfl rfl rfl (by exact hr28sp)
    (by simp [SRegs.toCore, BioRegs.get]) (ra := 0x007e#32) rfl (by decide) hsh28).trans
    (coreObsIoExec_pointwise fun c₃₁ im₃₁ ⟨him31, hnt31, hnp31, hpc31, hsp31, hsh31, _⟩ => ?_)
  let r₃₁ := SRegs.ofCore c₃₁
  have hc31Eq : r₃₁.toCore 0x007e#32 = c₃₁ := by rw [← hpc31]; exact SRegs.toCore_ofCore hnt31 hnp31
  have hr31sp : r₃₁.sp = c2Sp := hsp31
  have hs9li := (coreObsIoExec_of_slBlock4S c2_d_007e r₃₁ im₃₁ []
    (coreImemLoaded_of_imemMatchesImage 2 him31) (by simp [SLBlock4PreS, c2BSt9Li1, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c2BSt9Li1, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hs9li
  refine (hs9li.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc31Eq.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₃₂ im₃₂ ⟨hc32, him32⟩ => ?_)
  subst hc32; rw [him32]
  refine (jalRaS_exec c2_j_0080 _ im₃₁ (coreImemLoaded_of_imemMatchesImage 2 him31)
    (tgtPc := 0x0108) (by decide) (by decide)).trans
    (coreObsIoExec_pointwise fun c₃₃ im₃₃ ⟨hc33, him33⟩ => ?_)
  rw [him33]
  have hsg2 := c2_safegcd_exec M.zFin true hSg2Nz (c₀ := c₃₃)
    him31 (hc33 ▸ rfl) (hc33 ▸ rfl) (hc33 ▸ rfl) (by rw [hc33]; exact hr31sp)
    (by rw [hc33]; simp [SRegs.toCore, BioRegs.get])
    (ra := 0x0082#32) (by rw [hc33]; simp [SRegs.toCore, BioRegs.get]) (by decide)
  simp only [↓reduceIte] at hsg2
  rw [← hSg2Eq] at hsg2
  refine hsg2.trans
    (coreObsIoExec_pointwise fun c₃₄ im₃₄ ⟨him34, hnt34, hnp34, hpc34, hsp34, hsh34, _⟩ => ?_)
  refine (c2_call_evAdv c2_j_0082 (by decide) (by decide) 0 him34 hnt34 hnp34 hpc34 hsp34
    (hsh34.trans (by simpa [bankSh] using hsh31))).trans
    (coreObsIoExec_pointwise fun c₃₅ im₃₅ ⟨him35, hnt35, hnp35, hpc35, hsp35, hsh35, _⟩ => ?_)
  let r₃₅ := SRegs.ofCore c₃₅
  have hc35Eq : r₃₅.toCore 0x0084#32 = c₃₅ := by rw [← hpc35]; exact SRegs.toCore_ofCore hnt35 hnp35
  have hr35sp : r₃₅.sp = c2Sp := hsp35
  have hs10b := (coreObsIoExec_of_slBlock4S c2_d_0084 r₃₅ im₃₅ []
    (coreImemLoaded_of_imemMatchesImage 2 him35) (by simp [SLBlock4PreS, c2BSt10EvB, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c2BSt10EvB, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hs10b
  refine (hs10b.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc35Eq.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₃₆ im₃₆ ⟨hc36, him36⟩ => ?_)
  subst hc36; rw [him36]
  refine (c2_call_evWait c2_j_0086 (by decide) (by decide) 4#32 1 (by decide)
    him35 rfl rfl rfl (by exact hr35sp) (by simp [SRegs.toCore, BioRegs.get]) hsh35).trans
    (coreObsIoExec_pointwise fun c₃₇ im₃₇ ⟨him37, _, hnt37, hnp37, hpc37, hsp37⟩ => ?_)
  rw [him37]
  let r₃₇ := SRegs.ofCore c₃₇
  have hc37Eq : r₃₇.toCore 0x0088#32 = c₃₇ := by rw [← hpc37]; exact SRegs.toCore_ofCore hnt37 hnp37
  have hr37sp : r₃₇.sp = c2Sp := hsp37
  have hs10p := (coreObsIoExec_of_slBlock4S c2_d_0088 r₃₇ im₃₅ []
    (coreImemLoaded_of_imemMatchesImage 2 him35)
    (by simp [SLBlock4PreS, c2BSt10PopA, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c2BSt10PopA, execMini4S, slBlockEndPc, evalBinOp4,
    SRegs.get, SRegs.set] at hs10p
  refine (hs10p.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc37Eq.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₃₈ im₃₈ ⟨hc38, him38⟩ => ?_)
  subst hc38; rw [him38]
  refine (c2_call_pop8 c2_pop8_f2_cert c2_j_008a (by decide) (by decide)
    (ptr := c2P0) (ws := w8OfNat M.sharedRaw) him35 rfl rfl rfl (by exact hr37sp)
    (by simp [SRegs.toCore, BioRegs.get, hr37sp, c2Sp, c2P0])
    (w8_len M.sharedRaw) c2_stack_p0 (by decide)).trans
    (coreObsIoExec_pointwise fun c₃₉ im₃₉ ⟨him39, hnt39, hnp39, hpc39, hsp39, hpop39, _⟩ => ?_)
  have hshRaw : (imemReadFe8 im₃₉ c2P0).val = M.sharedRaw :=
    c2_readFe8_of_readWords hpop39 hshRawLt
  let r₃₉ := SRegs.ofCore c₃₉
  have hc39Eq : r₃₉.toCore 0x008c#32 = c₃₉ := by rw [← hpc39]; exact SRegs.toCore_ofCore hnt39 hnp39
  have hr39sp : r₃₉.sp = c2Sp := hsp39
  have hs10f := (coreObsIoExec_of_slBlock4S c2_d_008c r₃₉ im₃₉ []
    (coreImemLoaded_of_imemMatchesImage 2 him39)
    (by simp [SLBlock4PreS, c2BSt10FrzA, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c2BSt10FrzA, execMini4S, slBlockEndPc, evalBinOp4,
    SRegs.get, SRegs.set] at hs10f
  refine (hs10f.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc39Eq.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₄₀ im₄₀ ⟨hc40, him40⟩ => ?_)
  subst hc40; rw [him40]
  refine (jalRaS_exec c2_j_0090 _ im₃₉ (coreImemLoaded_of_imemMatchesImage 2 him39)
    (tgtPc := 0x02e0) (by decide) (by decide)).trans
    (coreObsIoExec_pointwise fun c₄₁ im₄₁ ⟨hc41, him41⟩ => ?_)
  subst hc41; rw [him41]
  refine (feFreeze_c2_exec (outPtr := c2P0) (xPtr := c2P0) (ra := 0x0092#32)
    (coreImemLoaded_of_imemMatchesImage 2 him39) rfl rfl rfl
    (by simp [SRegs.toCore, BioRegs.get, hr39sp, c2Sp, c2P0])
    (by simp [SRegs.toCore, BioRegs.get, hr39sp, c2Sp, c2P0])
    rfl c2_stack_p0 c2_stack_p0).trans
    (coreObsIoExec_pointwise fun c₄₂ im₄₂
      ⟨_, hnt42, hnp42, hpc42, _, hsp42, _, hfr42, _, hag42⟩ => ?_)
  have him42 : ImemMatchesImage im₄₂ (imgOfCore 2) := c2_imem_preserve him39 hag42 (by decide)
  have hpc42' : c₄₂.pc = 0x0092#32 := by simpa using hpc42
  have hsp42' : c₄₂.regs.get .sp = c2Sp := hsp42.trans hr39sp
  have hshOutW : imemReadWords im₄₂ c2P0 8 = w8OfNat M.sharedOut := by
    rw [imemReadWords_eq_w8OfNat, hfr42, hshRaw, hshOutEq]; rfl
  let r₄₂ := SRegs.ofCore c₄₂
  have hc42Eq : r₄₂.toCore 0x0092#32 = c₄₂ := by
    rw [← hpc42']; exact SRegs.toCore_ofCore hnt42 hnp42
  have hr42sp : r₄₂.sp = c2Sp := hsp42'
  have hs10pu := (coreObsIoExec_of_slBlock4S c2_d_0092 r₄₂ im₄₂ []
    (coreImemLoaded_of_imemMatchesImage 2 him42)
    (by simp [SLBlock4PreS, c2BSt10PushA, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c2BSt10PushA, execMini4S, slBlockEndPc, evalBinOp4,
    SRegs.get, SRegs.set] at hs10pu
  refine (hs10pu.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc42Eq.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₄₃ im₄₃ ⟨hc43, him43⟩ => ?_)
  subst hc43; rw [him43]
  refine (c2_call_push8 c2_push8_f2_cert c2_j_0094 (by decide) (by decide) (ptr := c2P0)
    him42 rfl rfl rfl (by exact hr42sp) (by simp [SRegs.toCore, BioRegs.get, hr42sp, c2Sp, c2P0])
    hshOutW c2_local_p0).trans
    (coreObsIoExec_pointwise fun c₄₄ im₄₄ ⟨him44, _, hnt44, hnp44, hpc44, _⟩ => ?_)
  rw [him44]
  let r₄₄ := SRegs.ofCore c₄₄
  have hc44Eq : r₄₄.toCore 0x0096#32 = c₄₄ := by rw [← hpc44]; exact SRegs.toCore_ofCore hnt44 hnp44
  have hack := (coreObsIoExec_of_slBlock4S c2_d_0096 r₄₄ im₄₂ []
    (coreImemLoaded_of_imemMatchesImage 2 him42) (by simp [SLBlock4PreS, c2BSt10Ack, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c2BSt10Ack, execMini4S, slBlockEndPc] at hack
  refine hack.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc44Eq.symm, himx⟩) fun c' im' ⟨hc', him'⟩ =>
    ?_
  subst hc'; rw [him']
  exact ⟨coreEndState_of_park (cid := 2) (by decide) (coreImemLoaded_of_imemMatchesImage 2 him42)
    rfl rfl rfl, him42⟩

private theorem core2_full_exec_of (k py : Nat) (M : Ecdh4Model)
    (hSg1Eq : M.sg1 = mkSgRun M.fwd6.zCur constE0Mont)
    (hSg2Eq : M.sg2 = mkSgRun M.zFin constE0Fin)
    (hSg1Nz : ecdh4Freeze M.fwd6.zCur ≠ 0)
    (hSg2Nz : ecdh4Freeze M.zFin ≠ 0)
    (hd1 : M.dbl1Step.zNew < 2 ^ 256 ∧ M.dbl1Step.zsqNew = ecdh4Sqr M.dbl1Step.zNew)
    (hshRawLt : M.sharedRaw < 2 ^ 256)
    (hshOutEq : M.sharedOut = ecdh4Freeze M.sharedRaw) :
    CoreObsIoExec 2 (core2FullTraceOf k py M)
      (fun c im => ImemMatchesImage im (imgOfCore 2) ∧ c.trapped = false ∧
        c.pendingWb = none ∧ c.pc = 0#32)
      (fun c im => CoreEndState 2 c im ∧ ImemMatchesImage im (imgOfCore 2)) := by
  rw [core2FullTraceOf_split]
  exact (((core2_stages1to2_exec py).trans (core2_stages3to4_exec M hSg1Eq hSg1Nz)).trans
    (core2_stage5_exec M)).trans
    (core2_stages6to10_exec k M hSg2Eq hSg2Nz hd1 hshRawLt hshOutEq)

/-- **Core 2 End-to-End Firmware Execution Theorem (`core2_full_exec`):**
For every valid NIST P-256 ECDH input `inp`, Core 2 (`p256_ecdh_4core_c2`) executes
`core2FullTrace inp` from reset (`pc = 0`) through all 10 stages and parks cleanly at `0x0098`
(`CoreEndState 2`). -/
theorem core2_full_exec (inp : P256Ecdh4Input) (hV : P256Ecdh4ValidInput inp) :
    CoreObsIoExec 2 (core2FullTrace inp)
      (fun c im => ImemMatchesImage im (imgOfCore 2) ∧ c.trapped = false ∧
        c.pendingWb = none ∧ c.pc = 0#32)
      (fun c im => CoreEndState 2 c im ∧ ImemMatchesImage im (imgOfCore 2)) := by
  have hMod := ecdh4Model_out_eq_expected hV
  exact core2_full_exec_of (ecdh4WordsVal inp.1) (ecdh4WordsVal inp.2.2)
    (mkEcdh4Model (ecdh4WordsVal inp.1) (ecdh4WordsVal inp.2.1) (ecdh4WordsVal inp.2.2))
    rfl rfl hMod.1 hMod.2.1 ⟨ecdh4Mul_lt _ _, rfl⟩ (ecdh4Mul_lt _ _) rfl

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio
