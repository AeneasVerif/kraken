/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.Core1Parts
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.Core2Parts

/-!
# Core 1 Subroutine Call Helpers & Stack Framing (`Ecdh4Bio.Core1CallKit`)

Reusable `jalRaS_exec` + `*_exec` combined call lemmas and `c1Sp = 0x0e20#32` stack-address
arithmetic/framing lemmas for `Core1SubDriver` and `Core1Driver`.
-/

set_option autoImplicit false
set_option maxRecDepth 2048

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ImemRam
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Subr

@[expose] public section

/-! ## 1. Stack Address & Memory Framing Helpers -/

theorem c1_sp_add (off : Int64) :
    c1Sp + off.toBitVec.setWidth 32 = 0x0e20#32 + BitVec.setWidth 32 off.toBitVec := rfl

theorem c1_readFe8_of_words {im : Imem} {p : BitVec 32} {n : Nat}
    (hw : imemReadWords im p 8 = w8OfNat n) (hn : n < 2 ^ 256) :
    (imemReadFe8 im p).val = n :=
  c2_readFe8_of_readWords hw hn

theorem c1_readFe8_eq_of_readWords_eq {im₀ im₁ : Imem} {p q : BitVec 32}
    (h : imemReadWords im₁ p 8 = imemReadWords im₀ q 8) :
    imemReadFe8 im₁ p = imemReadFe8 im₀ q := by
  apply fe8_eq_of_val_eq
  rw [fe8_val_eq_ecdh4WordsVal, fe8_val_eq_ecdh4WordsVal, imemReadFe8_toList, imemReadFe8_toList, h]

theorem c1_readFe8_of_zeroW {im : Imem} {p : BitVec 32}
    (h : imemReadWords im p 8 = List.replicate 8 0#32) :
    (imemReadFe8 im p).val = 0 := by
  rw [fe8_val_eq_ecdh4WordsVal, imemReadFe8_toList, h]
  rfl

theorem c1_readFe8_of_agree {im₀ im₁ : Imem} {lo hi : Nat} {p : BitVec 32}
    (hag : imemAgreeOutside im₀ im₁ lo hi)
    (hpAl : p.toNat % 4 = 0) (hpFit : p.toNat + 32 ≤ 0x1000)
    (hdisj : p.toNat / 4 + 8 ≤ lo ∨ hi ≤ p.toNat / 4) :
    (imemReadFe8 im₁ p).val = (imemReadFe8 im₀ p).val :=
  congrArg Fe8.val (imemReadFe8_of_agreeOutside hag hpAl hpFit hdisj)

theorem c1_readFe8_of_two {im₀ im₁ : Imem} {lo1 hi1 lo2 hi2 : Nat} {p : BitVec 32}
    (hag : ∀ w : Nat, w < 1024 → (w < lo1 ∨ hi1 ≤ w) → (w < lo2 ∨ hi2 ≤ w) →
      im₁.readWord (BitVec.ofNat 10 w) = im₀.readWord (BitVec.ofNat 10 w))
    (hpAl : p.toNat % 4 = 0) (hpFit : p.toNat + 32 ≤ 0x1000)
    (hd1 : p.toNat / 4 + 8 ≤ lo1 ∨ hi1 ≤ p.toNat / 4)
    (hd2 : p.toNat / 4 + 8 ≤ lo2 ∨ hi2 ≤ p.toNat / 4) :
    (imemReadFe8 im₁ p).val = (imemReadFe8 im₀ p).val := by
  have hrw : ∀ k < 8,
      im₁.readWord (BitVec.ofNat 10 ((p + BitVec.ofNat 32 (4 * k)).toNat / 4)) =
      im₀.readWord (BitVec.ofNat 10 ((p + BitVec.ofNat 32 (4 * k)).toNat / 4)) := by
    intro k hk
    have hidx : (p + BitVec.ofNat 32 (4 * k)).toNat / 4 = p.toNat / 4 + k := by
      rw [bv32_add_const_toNat (by omega)]
      omega
    rw [hidx]
    exact hag (p.toNat / 4 + k) (by omega) (by omega) (by omega)
  have hfe : imemReadFe8 im₁ p = imemReadFe8 im₀ p := by
    unfold imemReadFe8
    have h0 := hrw 0 (by decide)
    have h1 := hrw 1 (by decide)
    have h2 := hrw 2 (by decide)
    have h3 := hrw 3 (by decide)
    have h4 := hrw 4 (by decide)
    have h5 := hrw 5 (by decide)
    have h6 := hrw 6 (by decide)
    have h7 := hrw 7 (by decide)
    simp only [Nat.mul_zero, BitVec.add_zero] at h0
    rw [h0, h1, h2, h3, h4, h5, h6, h7]
  exact congrArg Fe8.val hfe

theorem c1_ret_pc_align {callPc sz : Nat}
    (hret : (BitVec.ofNat 32 callPc + BitVec.ofNat 32 sz) &&& ~~~1#32 =
      BitVec.ofNat 32 (callPc + sz)) :
    BitVec.ofNat 32 (callPc + sz) &&& ~~~1#32 = BitVec.ofNat 32 (callPc + sz) := by
  rw [← hret]
  simpa [BitVec.and_self] using BitVec.and_assoc
    (BitVec.ofNat 32 callPc + BitVec.ofNat 32 sz) (~~~1#32) (~~~1#32)

theorem c1_tblY_ptr_calc {idx : Nat} (hlo : idx < 8) :
    c1Sp + ((BitVec.ofNat 32 idx + 1#32) <<< (5 : Nat)) = c1TblY idx := by
  have h1 : (BitVec.ofNat 32 idx + 1#32) <<< (5 : Nat) = BitVec.ofNat 32 (32 + 32 * idx) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat]
    have hlt : idx + 1 < 2 ^ 32 := by omega
    have hlt2 : (idx + 1) * 2 ^ 5 < 2 ^ 32 := by omega
    rw [Nat.mod_eq_of_lt (by omega : idx < 2 ^ 32), Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 32),
      Nat.mod_eq_of_lt hlt, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hlt2,
      Nat.mod_eq_of_lt (by omega : 32 + 32 * idx < 2 ^ 32)]
    omega
  rw [h1]
  unfold c1Sp c1TblY
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by decide : 0x0e20 < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : 32 + 32 * idx < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : 0x0e20 + (32 + 32 * idx) < 2 ^ 32),
    Nat.mod_eq_of_lt (by decide : 0x0e40 < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : 32 * idx < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : 0x0e40 + 32 * idx < 2 ^ 32)]
  omega

theorem c1_tblY_disj_ge {i : Nat} {lo : Nat} (hi : i < 8) (hlo : 976 ≤ lo) :
    (c1TblY i).toNat / 4 + 8 ≤ lo := by
  have h := c1_tblY_toNat hi
  omega

theorem c1_tblY_disj_lt {i : Nat} {hi : Nat} (hhi : hi ≤ 912) :
    hi ≤ (c1TblY i).toNat / 4 ∨ i ≥ 8 := by
  by_cases h : i < 8
  · left
    have ht := c1_tblY_toNat h
    omega
  · exact .inr (by omega)

theorem c1_tblY_ne_disj {i j : Nat} (hi : i < 8) (hj : j < 8) (hne : i ≠ j) :
    (c1TblY i).toNat / 4 + 8 ≤ (c1TblY j).toNat / 4 ∨
    (c1TblY j).toNat / 4 + 8 ≤ (c1TblY i).toNat / 4 := by
  have h1 := c1_tblY_toNat hi
  have h2 := c1_tblY_toNat hj
  omega

/-! ## 2. Combined Subroutine Call Helpers (`c1_call_*`) -/

theorem c1_call_m2h {callPc : Nat} {ofs : Int64}
    (hjal : checkJalAt 1 callPc .ra ofs 4 = true)
    (htgt : (BitVec.ofNat 32 callPc + ofs.toBitVec.setWidth 32) &&& ~~~1#32 = 0x0b9c#32)
    (hret : (BitVec.ofNat 32 callPc + 4#32) &&& ~~~1#32 = BitVec.ofNat 32 (callPc + 4))
    (a b : Nat) {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 1)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = BitVec.ofNat 32 callPc) (hsp : c₀.regs.get .sp = c1Sp) :
    CoreObsIoExec 1
      ((BitVec.ofNat 32 callPc, none, .pure) ::
        mul2HelperTrace 0x0b9c 0 1 c1Sp (limb32 a 4) (limb32 a 5) (limb32 a 6) (limb32 a 7)
          (w8OfNat b))
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 1) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = BitVec.ofNat 32 (callPc + 4) ∧ c'.regs.get .sp = c1Sp ∧
        imemAgreeOutside im₀ im' 900 901) := by
  let r₀ := SRegs.ofCore c₀
  have hc0 : r₀.toCore (BitVec.ofNat 32 callPc) = c₀ := by
    rw [← hpc]
    exact SRegs.toCore_ofCore hnt hnp
  have hj := jalRaS_exec hjal r₀ im₀ (coreImemLoaded_of_imemMatchesImage 1 him) htgt hret
  refine (hj.conseq (fun c im ⟨hc, him0⟩ => ⟨hc.trans hc0.symm, him0⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨hc1, him1⟩ => ?_)
  subst hc1 him1
  have hsp1 : ({ r₀ with ra := BitVec.ofNat 32 (callPc + 4) }.toCore 0x0b9c#32).regs.get .sp =
      c1Sp := hsp
  refine (feMul2Helper_exec c1_feMul2Helper_cert (sp0 := c1Sp)
    (ra := BitVec.ofNat 32 (callPc + 4))
    (a4 := limb32 a 4) (a5 := limb32 a 5) (a6 := limb32 a 6) (a7 := limb32 a 7)
    (bs := w8OfNat b) (coreImemLoaded_of_imemMatchesImage 1 him) rfl rfl rfl hsp1 rfl
    (w8_len b) c1_stack_sp16).conseq (fun _ _ h => h)
    fun c' im' h_pt => ?_
  rcases h_pt with ⟨_, hnt', hnp', hpc', hsp', _, _, _, hag'⟩
  rw [c1_ret_pc_align hret] at hpc'
  have hag900 : imemAgreeOutside im₁ im' 900 901 := by
    simpa [c1Sp] using hag'
  exact ⟨c1_imem_preserve him hag900 (by decide), hnt', hnp', hpc', hsp', hag900⟩

theorem c1_call_evWait {callPc : Nat} {ofs : Int64}
    (hjal : checkJalAt 1 callPc .ra ofs 2 = true)
    (htgt : (BitVec.ofNat 32 callPc + ofs.toBitVec.setWidth 32) &&& ~~~1#32 = 0x03d0#32)
    (hret : (BitVec.ofNat 32 callPc + 2#32) &&& ~~~1#32 = BitVec.ofNat 32 (callPc + 2))
    (evConst : BitVec 32) (b : Fin 3) (hnz : (evConst <<< bankSh b) ≠ 0#32)
    {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 1)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = BitVec.ofNat 32 callPc) (hsp : c₀.regs.get .sp = c1Sp)
    (ha3 : c₀.regs.get .a3 = evConst)
    (hsh : im₀.readWord (BitVec.ofNat 10 904) = BitVec.ofNat 32 (bankSh b)) :
    CoreObsIoExec 1
      ((BitVec.ofNat 32 callPc, none, .pure) ::
        evWaitTrace 0x03d0 c1ShAddr (evConst <<< bankSh b))
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        im' = im₀ ∧ ImemMatchesImage im' (imgOfCore 1) ∧ c'.trapped = false ∧
        c'.pendingWb = none ∧ c'.pc = BitVec.ofNat 32 (callPc + 2) ∧ c'.regs.get .sp = c1Sp) := by
  let r₀ := SRegs.ofCore c₀
  have hc0 : r₀.toCore (BitVec.ofNat 32 callPc) = c₀ := by
    rw [← hpc]
    exact SRegs.toCore_ofCore hnt hnp
  have hj := jalRaS_exec hjal r₀ im₀ (coreImemLoaded_of_imemMatchesImage 1 him) htgt hret
  refine (hj.conseq (fun c im ⟨hc, him0⟩ => ⟨hc.trans hc0.symm, him0⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨hc1, him1⟩ => ?_)
  subst hc1 him1
  have hsp1 : ({ r₀ with ra := BitVec.ofNat 32 (callPc + 2) }.toCore 0x03d0#32).regs.get .sp =
      c1Sp := hsp
  have ha31 : ({ r₀ with ra := BitVec.ofNat 32 (callPc + 2) }.toCore 0x03d0#32).regs.get .a3 =
      evConst := ha3
  have hev := evWait_of_cert c1_evWait_cert (sp0 := c1Sp) (evConst := evConst)
    (ra := BitVec.ofNat 32 (callPc + 2)) (sh := bankSh b)
    (coreImemLoaded_of_imemMatchesImage 1 him) rfl rfl rfl hsp1 ha31 rfl
    (c1_local_of_stack c1_stack_sh) hsh (bankSh_lt32 b) hnz
  refine hev.conseq (fun _ _ h => h) fun c' im' h_pt => ?_
  rcases h_pt with ⟨him', _, hnt', hnp', hpc', hpres⟩
  rw [c1_ret_pc_align hret] at hpc'
  exact ⟨him', him' ▸ him, hnt', hnp', hpc', (hpres .sp (by decide) (by simp)).trans hsp1⟩

theorem c1_call_evSet {callPc : Nat} {ofs : Int64}
    (hjal : checkJalAt 1 callPc .ra ofs 2 = true)
    (htgt : (BitVec.ofNat 32 callPc + ofs.toBitVec.setWidth 32) &&& ~~~1#32 = 0x03dc#32)
    (hret : (BitVec.ofNat 32 callPc + 2#32) &&& ~~~1#32 = BitVec.ofNat 32 (callPc + 2))
    (evConst : BitVec 32) (b : Fin 3)
    {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 1)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = BitVec.ofNat 32 callPc) (hsp : c₀.regs.get .sp = c1Sp)
    (ha3 : c₀.regs.get .a3 = evConst)
    (hsh : im₀.readWord (BitVec.ofNat 10 904) = BitVec.ofNat 32 (bankSh b)) :
    CoreObsIoExec 1
      ((BitVec.ofNat 32 callPc, none, .pure) ::
        evSetTrace 0x03dc c1ShAddr (BitVec.setWidth 24 (evConst <<< bankSh b)))
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        im' = im₀ ∧ ImemMatchesImage im' (imgOfCore 1) ∧ c'.trapped = false ∧
        c'.pendingWb = none ∧ c'.pc = BitVec.ofNat 32 (callPc + 2) ∧ c'.regs.get .sp = c1Sp) := by
  let r₀ := SRegs.ofCore c₀
  have hc0 : r₀.toCore (BitVec.ofNat 32 callPc) = c₀ := by
    rw [← hpc]
    exact SRegs.toCore_ofCore hnt hnp
  have hj := jalRaS_exec hjal r₀ im₀ (coreImemLoaded_of_imemMatchesImage 1 him) htgt hret
  refine (hj.conseq (fun c im ⟨hc, him0⟩ => ⟨hc.trans hc0.symm, him0⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨hc1, him1⟩ => ?_)
  subst hc1 him1
  have hsp1 : ({ r₀ with ra := BitVec.ofNat 32 (callPc + 2) }.toCore 0x03dc#32).regs.get .sp =
      c1Sp := hsp
  have ha31 : ({ r₀ with ra := BitVec.ofNat 32 (callPc + 2) }.toCore 0x03dc#32).regs.get .a3 =
      evConst := ha3
  have hev := evSet_of_cert c1_evSet_cert (sp0 := c1Sp) (evConst := evConst)
    (ra := BitVec.ofNat 32 (callPc + 2)) (sh := bankSh b)
    (coreImemLoaded_of_imemMatchesImage 1 him) rfl rfl rfl hsp1 ha31 rfl
    (c1_local_of_stack c1_stack_sh) hsh (bankSh_lt32 b)
  refine hev.conseq (fun _ _ h => h) fun c' im' h_pt => ?_
  rcases h_pt with ⟨him', _, hnt', hnp', hpc', hpres⟩
  rw [c1_ret_pc_align hret] at hpc'
  exact ⟨him', him' ▸ him, hnt', hnp', hpc', (hpres .sp (by decide) (by simp)).trans hsp1⟩

theorem c1_call_evAdv {callPc : Nat} {ofs : Int64}
    (hjal : checkJalAt 1 callPc .ra ofs 2 = true)
    (htgt : (BitVec.ofNat 32 callPc + ofs.toBitVec.setWidth 32) &&& ~~~1#32 = 0x03e8#32)
    (hret : (BitVec.ofNat 32 callPc + 2#32) &&& ~~~1#32 = BitVec.ofNat 32 (callPc + 2))
    (b : Fin 3) {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 1)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = BitVec.ofNat 32 callPc) (hsp : c₀.regs.get .sp = c1Sp)
    (hsh : im₀.readWord (BitVec.ofNat 10 904) = BitVec.ofNat 32 (bankSh b)) :
    CoreObsIoExec 1
      ((BitVec.ofNat 32 callPc, none, .pure) :: evAdvWaitATrace 0x03e8 c1ShAddr (bankSh b))
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 1) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = BitVec.ofNat 32 (callPc + 2) ∧ c'.regs.get .sp = c1Sp ∧
        im'.readWord (BitVec.ofNat 10 904) = BitVec.ofNat 32 (bankSh (nextBank3 b)) ∧
        imemAgreeOutside im₀ im' 904 905) := by
  let r₀ := SRegs.ofCore c₀
  have hc0 : r₀.toCore (BitVec.ofNat 32 callPc) = c₀ := by
    rw [← hpc]
    exact SRegs.toCore_ofCore hnt hnp
  have hj := jalRaS_exec hjal r₀ im₀ (coreImemLoaded_of_imemMatchesImage 1 him) htgt hret
  refine (hj.conseq (fun c im ⟨hc, him0⟩ => ⟨hc.trans hc0.symm, him0⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨hc1, him1⟩ => ?_)
  subst hc1 him1
  have hsp1 : ({ r₀ with ra := BitVec.ofNat 32 (callPc + 2) }.toCore 0x03e8#32).regs.get .sp =
      c1Sp := hsp
  have hev := evAdvWaitA_of_cert c1_evAdvWaitA_cert (sp0 := c1Sp)
    (ra := BitVec.ofNat 32 (callPc + 2)) (sh := bankSh b)
    (coreImemLoaded_of_imemMatchesImage 1 him) rfl rfl rfl hsp1 rfl c1_stack_sh hsh (bankSh_ok b)
  refine hev.conseq (fun _ _ h => h) fun c' im' h_pt => ?_
  rcases h_pt with ⟨_, hnt', hnp', hpc', hpres, hsh', hag'⟩
  rw [c1_ret_pc_align hret] at hpc'
  rw [nextBank_eq_bankSh] at hsh'
  exact ⟨c1_imem_preserve him hag' (by decide), hnt', hnp', hpc',
    (hpres .sp (by decide) (by simp)).trans hsp1, hsh', hag'⟩

theorem c1_call_syncAll {callPc : Nat} {ofs : Int64}
    (hjal : checkJalAt 1 callPc .ra ofs 2 = true)
    (htgt : (BitVec.ofNat 32 callPc + ofs.toBitVec.setWidth 32) &&& ~~~1#32 = 0x0404#32)
    (hret : (BitVec.ofNat 32 callPc + 2#32) &&& ~~~1#32 = BitVec.ofNat 32 (callPc + 2))
    (b : Fin 3) {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 1)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = BitVec.ofNat 32 callPc) (hsp : c₀.regs.get .sp = c1Sp)
    (hsh : im₀.readWord (BitVec.ofNat 10 904) = BitVec.ofNat 32 (bankSh b)) :
    CoreObsIoExec 1
      ((BitVec.ofNat 32 callPc, none, .pure) :: syncAllC1Trace c1Sp (bankSh b))
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 1) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = BitVec.ofNat 32 (callPc + 2) ∧ c'.regs.get .sp = c1Sp ∧
        im'.readWord (BitVec.ofNat 10 904) = BitVec.ofNat 32 (bankSh (nextBank3 b)) ∧
        imemAgreeOutside im₀ im' 904 911) := by
  let r₀ := SRegs.ofCore c₀
  have hc0 : r₀.toCore (BitVec.ofNat 32 callPc) = c₀ := by
    rw [← hpc]
    exact SRegs.toCore_ofCore hnt hnp
  have hj := jalRaS_exec hjal r₀ im₀ (coreImemLoaded_of_imemMatchesImage 1 him) htgt hret
  refine (hj.conseq (fun c im ⟨hc, him0⟩ => ⟨hc.trans hc0.symm, him0⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨hc1, him1⟩ => ?_)
  subst hc1 him1
  have hsp1 : ({ r₀ with ra := BitVec.ofNat 32 (callPc + 2) }.toCore 0x0404#32).regs.get .sp =
      c1Sp := hsp
  have hsy := syncAllC1_exec (sp0 := c1Sp) (ra := BitVec.ofNat 32 (callPc + 2)) (sh := bankSh b)
    (coreImemLoaded_of_imemMatchesImage 1 him) rfl rfl rfl hsp1 rfl c1_stack_sh c1_stack_sp24
    hsh (bankSh_ok b)
  refine hsy.conseq (fun _ _ h => h) fun c' im' h_pt => ?_
  rcases h_pt with ⟨_, hnt', hnp', hpc', hpres, hsh', hag'⟩
  rw [c1_ret_pc_align hret] at hpc'
  rw [nextBank_eq_bankSh] at hsh'
  exact ⟨c1_imem_preserve him hag' (by decide), hnt', hnp', hpc',
    (hpres .sp (by decide) (by simp)).trans hsp1, hsh', hag'⟩

theorem c1_call_push8 {fid : FifoId} {subPc callPc : Nat} {ofs : Int64}
    (hc : Push8Cert 1 fid subPc)
    (hjal : checkJalAt 1 callPc .ra ofs 2 = true)
    (htgt : (BitVec.ofNat 32 callPc + ofs.toBitVec.setWidth 32) &&& ~~~1#32 =
      BitVec.ofNat 32 subPc)
    (hret : (BitVec.ofNat 32 callPc + 2#32) &&& ~~~1#32 = BitVec.ofNat 32 (callPc + 2))
    {ptr : BitVec 32} {ws : List (BitVec 32)} {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 1)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = BitVec.ofNat 32 callPc) (hsp : c₀.regs.get .sp = c1Sp)
    (ha0 : c₀.regs.get .a0 = ptr)
    (hws : imemReadWords im₀ ptr 8 = ws) (hloc : isLocalWordAddr ptr ∧ ptr.toNat + 32 ≤ 0x1000) :
    CoreObsIoExec 1
      ((BitVec.ofNat 32 callPc, none, .pure) :: push8Trace subPc fid ptr ws)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        im' = im₀ ∧ ImemMatchesImage im' (imgOfCore 1) ∧ c'.trapped = false ∧
        c'.pendingWb = none ∧ c'.pc = BitVec.ofNat 32 (callPc + 2) ∧ c'.regs.get .sp = c1Sp) := by
  let r₀ := SRegs.ofCore c₀
  have hc0 : r₀.toCore (BitVec.ofNat 32 callPc) = c₀ := by
    rw [← hpc]
    exact SRegs.toCore_ofCore hnt hnp
  have hj := jalRaS_exec hjal r₀ im₀ (coreImemLoaded_of_imemMatchesImage 1 him) htgt hret
  refine (hj.conseq (fun c im ⟨hc, him0⟩ => ⟨hc.trans hc0.symm, him0⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨hc1, him1⟩ => ?_)
  subst hc1 him1 hws
  refine (push8_of_cert hc (ptr := ptr) (ra := BitVec.ofNat 32 (callPc + 2))
    (coreImemLoaded_of_imemMatchesImage 1 him) rfl rfl rfl (by exact ha0) rfl hloc).conseq
    (fun _ _ h => h) fun c' im' h_pt => ?_
  rcases h_pt with ⟨him', _, hnt', hnp', hpc', hpres⟩
  rw [c1_ret_pc_align hret] at hpc'
  exact ⟨him', him' ▸ him, hnt', hnp', hpc', (hpres .sp (by decide) (by simp)).trans hsp⟩

theorem c1_call_pop8 {fid : FifoId} {subPc callPc : Nat} {ofs : Int64}
    (hc : Pop8Cert 1 fid subPc)
    (hjal : checkJalAt 1 callPc .ra ofs 2 = true)
    (htgt : (BitVec.ofNat 32 callPc + ofs.toBitVec.setWidth 32) &&& ~~~1#32 =
      BitVec.ofNat 32 subPc)
    (hret : (BitVec.ofNat 32 callPc + 2#32) &&& ~~~1#32 = BitVec.ofNat 32 (callPc + 2))
    {ptr : BitVec 32} {ws : List (BitVec 32)} {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 1)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = BitVec.ofNat 32 callPc) (hsp : c₀.regs.get .sp = c1Sp)
    (ha0 : c₀.regs.get .a0 = ptr) (h8 : ws.length = 8)
    (hstk : isCoreStackAddr 1 ptr ∧ ptr.toNat + 32 ≤ 0x1000) (hlo : 884 ≤ ptr.toNat / 4) :
    CoreObsIoExec 1
      ((BitVec.ofNat 32 callPc, none, .pure) :: pop8Trace subPc fid ptr ws)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 1) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = BitVec.ofNat 32 (callPc + 2) ∧ c'.regs.get .sp = c1Sp ∧
        imemReadWords im' ptr 8 = ws ∧
        imemAgreeOutside im₀ im' (ptr.toNat / 4) (ptr.toNat / 4 + 8)) := by
  let r₀ := SRegs.ofCore c₀
  have hc0 : r₀.toCore (BitVec.ofNat 32 callPc) = c₀ := by
    rw [← hpc]
    exact SRegs.toCore_ofCore hnt hnp
  have hj := jalRaS_exec hjal r₀ im₀ (coreImemLoaded_of_imemMatchesImage 1 him) htgt hret
  refine (hj.conseq (fun c im ⟨hc, him0⟩ => ⟨hc.trans hc0.symm, him0⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨hc1, him1⟩ => ?_)
  subst hc1 him1
  refine (pop8_of_cert hc (ptr := ptr) (ra := BitVec.ofNat 32 (callPc + 2)) (ws := ws)
    (coreImemLoaded_of_imemMatchesImage 1 him) rfl rfl rfl (by exact ha0) rfl h8 hstk).conseq
    (fun _ _ h => h) fun c' im' h_pt => ?_
  rcases h_pt with ⟨_, hnt', hnp', hpc', hpres, hrw, hag'⟩
  rw [c1_ret_pc_align hret] at hpc'
  exact ⟨c1_imem_preserve him hag' hlo, hnt', hnp', hpc',
    (hpres .sp (by decide) (by simp)).trans hsp, hrw, hag'⟩

theorem c1_call_feSqr {callPc sz : Nat} {ofs : Int64}
    (hjal : checkJalAt 1 callPc .ra ofs sz = true)
    (htgt : (BitVec.ofNat 32 callPc + ofs.toBitVec.setWidth 32) &&& ~~~1#32 = 0x092c#32)
    (hret : (BitVec.ofNat 32 callPc + BitVec.ofNat 32 sz) &&& ~~~1#32 =
      BitVec.ofNat 32 (callPc + sz))
    {outPtr xPtr : BitVec 32} {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 1)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = BitVec.ofNat 32 callPc) (hsp : c₀.regs.get .sp = c1Sp)
    (ha0 : c₀.regs.get .a0 = outPtr) (ha1 : c₀.regs.get .a1 = xPtr)
    (hout : isCoreStackAddr 1 outPtr ∧ outPtr.toNat + 32 ≤ 0x1000) (hlo : 884 ≤ outPtr.toNat / 4)
    (hx : isLocalWordAddr xPtr ∧ xPtr.toNat + 32 ≤ 0x1000) :
    CoreObsIoExec 1
      ((BitVec.ofNat 32 callPc, none, .pure) ::
        feSqrCompactTrace 0x092c 0x06fc#32 0x0424#32 c1Sp outPtr xPtr
          (BitVec.ofNat 32 (callPc + sz)))
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 1) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = BitVec.ofNat 32 (callPc + sz) ∧ c'.regs.get .sp = c1Sp ∧
        (imemReadFe8 im' outPtr).val = ecdh4Sqr (imemReadFe8 im₀ xPtr).val ∧
        (∀ w : Nat, w < 1024 → (w < 884 ∨ 904 ≤ w) →
          (w < outPtr.toNat / 4 ∨ outPtr.toNat / 4 + 8 ≤ w) →
          im'.readWord (BitVec.ofNat 10 w) = im₀.readWord (BitVec.ofNat 10 w))) := by
  let r₀ := SRegs.ofCore c₀
  have hc0 : r₀.toCore (BitVec.ofNat 32 callPc) = c₀ := by
    rw [← hpc]
    exact SRegs.toCore_ofCore hnt hnp
  have hj := jalRaS_exec hjal r₀ im₀ (coreImemLoaded_of_imemMatchesImage 1 him) htgt hret
  refine (hj.conseq (fun c im ⟨hc, him0⟩ => ⟨hc.trans hc0.symm, him0⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨hc1, him1⟩ => ?_)
  subst hc1 him1
  refine (feSqr_c1_exec (sp0 := c1Sp) (outPtr := outPtr) (xPtr := xPtr)
    (ra := BitVec.ofNat 32 (callPc + sz)) (coreImemLoaded_of_imemMatchesImage 1 him)
    rfl rfl rfl (by exact hsp) rfl (by exact ha0) (by exact ha1)
    (by decide) (by decide) c1_stack_sp80 hout hx).conseq
    (fun _ _ h => h) fun c' im' h_pt => ?_
  rcases h_pt with ⟨_, hnt', hnp', hpc', _, _, hsp', hval', _, hag'⟩
  rw [c1_ret_pc_align hret] at hpc'
  have hag2 : ∀ w : Nat, w < 1024 → (w < 884 ∨ 904 ≤ w) →
      (w < outPtr.toNat / 4 ∨ outPtr.toNat / 4 + 8 ≤ w) →
      im'.readWord (BitVec.ofNat 10 w) = im₁.readWord (BitVec.ofNat 10 w) := by
    simpa [c1Sp] using hag'
  exact ⟨c1_imem_preserve_two him hag2 (by decide) hlo, hnt', hnp', hpc', hsp', hval', hag2⟩

theorem c1_call_feSub {callPc : Nat} {ofs : Int64}
    (hjal : checkJalAt 1 callPc .ra ofs 2 = true)
    (htgt : (BitVec.ofNat 32 callPc + ofs.toBitVec.setWidth 32) &&& ~~~1#32 = 0x04dc#32)
    (hret : (BitVec.ofNat 32 callPc + 2#32) &&& ~~~1#32 = BitVec.ofNat 32 (callPc + 2))
    {outPtr xPtr yPtr : BitVec 32} {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 1)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = BitVec.ofNat 32 callPc) (hsp : c₀.regs.get .sp = c1Sp)
    (ha0 : c₀.regs.get .a0 = outPtr) (ha1 : c₀.regs.get .a1 = xPtr) (ha2 : c₀.regs.get .a2 = yPtr)
    (hout : isCoreStackAddr 1 outPtr ∧ outPtr.toNat + 32 ≤ 0x1000) (hlo : 884 ≤ outPtr.toNat / 4)
    (hx : isCoreStackAddr 1 xPtr ∧ xPtr.toNat + 32 ≤ 0x1000)
    (hy : isCoreStackAddr 1 yPtr ∧ yPtr.toNat + 32 ≤ 0x1000) :
    CoreObsIoExec 1
      ((BitVec.ofNat 32 callPc, none, .pure) ::
        feSubTrace 0x04dc#32 0x0480#32 outPtr xPtr yPtr (BitVec.ofNat 32 (callPc + 2)))
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 1) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = BitVec.ofNat 32 (callPc + 2) ∧ c'.regs.get .sp = c1Sp ∧
        (imemReadFe8 im' outPtr).val =
          ecdh4Sub (imemReadFe8 im₀ xPtr).val (imemReadFe8 im₀ yPtr).val ∧
        imemAgreeOutside im₀ im' (outPtr.toNat / 4) (outPtr.toNat / 4 + 8)) := by
  let r₀ := SRegs.ofCore c₀
  have hc0 : r₀.toCore (BitVec.ofNat 32 callPc) = c₀ := by
    rw [← hpc]
    exact SRegs.toCore_ofCore hnt hnp
  have hj := jalRaS_exec hjal r₀ im₀ (coreImemLoaded_of_imemMatchesImage 1 him) htgt hret
  refine (hj.conseq (fun c im ⟨hc, him0⟩ => ⟨hc.trans hc0.symm, him0⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨hc1, him1⟩ => ?_)
  subst hc1 him1
  refine (feSub_c1_exec (outPtr := outPtr) (xPtr := xPtr) (yPtr := yPtr)
    (ra := BitVec.ofNat 32 (callPc + 2)) (coreImemLoaded_of_imemMatchesImage 1 him)
    rfl rfl rfl (by exact ha0) (by exact ha1) (by exact ha2) rfl hout hx hy).conseq
    (fun _ _ h => h) fun c' im' h_pt => ?_
  rcases h_pt with ⟨_, hnt', hnp', hpc', _, hsp', _, hval', _, hag'⟩
  rw [c1_ret_pc_align hret] at hpc'
  exact ⟨c1_imem_preserve him hag' hlo, hnt', hnp', hpc', hsp'.trans hsp, hval', hag'⟩

theorem c1_call_feDbl {callPc : Nat} {ofs : Int64}
    (hjal : checkJalAt 1 callPc .ra ofs 2 = true)
    (htgt : (BitVec.ofNat 32 callPc + ofs.toBitVec.setWidth 32) &&& ~~~1#32 = 0x05f4#32)
    (hret : (BitVec.ofNat 32 callPc + 2#32) &&& ~~~1#32 = BitVec.ofNat 32 (callPc + 2))
    {outPtr xPtr : BitVec 32} {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 1)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = BitVec.ofNat 32 callPc) (hsp : c₀.regs.get .sp = c1Sp)
    (ha0 : c₀.regs.get .a0 = outPtr) (ha1 : c₀.regs.get .a1 = xPtr)
    (hout : isCoreStackAddr 1 outPtr ∧ outPtr.toNat + 32 ≤ 0x1000) (hlo : 884 ≤ outPtr.toNat / 4)
    (hx : isLocalWordAddr xPtr ∧ xPtr.toNat + 32 ≤ 0x1000) (hal : Fe8AliasOrDisj outPtr xPtr) :
    CoreObsIoExec 1
      ((BitVec.ofNat 32 callPc, none, .pure) :: feDblTrace 0x05f4 outPtr xPtr)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 1) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = BitVec.ofNat 32 (callPc + 2) ∧ c'.regs.get .sp = c1Sp ∧
        (imemReadFe8 im' outPtr).val = ecdh4Dbl (imemReadFe8 im₀ xPtr).val ∧
        imemAgreeOutside im₀ im' (outPtr.toNat / 4) (outPtr.toNat / 4 + 8)) := by
  let r₀ := SRegs.ofCore c₀
  have hc0 : r₀.toCore (BitVec.ofNat 32 callPc) = c₀ := by
    rw [← hpc]
    exact SRegs.toCore_ofCore hnt hnp
  have hj := jalRaS_exec hjal r₀ im₀ (coreImemLoaded_of_imemMatchesImage 1 him) htgt hret
  refine (hj.conseq (fun c im ⟨hc, him0⟩ => ⟨hc.trans hc0.symm, him0⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨hc1, him1⟩ => ?_)
  subst hc1 him1
  refine (feDbl_exec c1_feDbl_cert (outPtr := outPtr) (xPtr := xPtr)
    (ra := BitVec.ofNat 32 (callPc + 2)) (coreImemLoaded_of_imemMatchesImage 1 him)
    rfl rfl rfl (by exact ha0) (by exact ha1) rfl hout hx hal).conseq
    (fun _ _ h => h) fun c' im' h_pt => ?_
  rcases h_pt with ⟨_, hnt', hnp', hpc', hpres, hval', _, hag'⟩
  rw [c1_ret_pc_align hret] at hpc'
  exact ⟨c1_imem_preserve him hag' hlo, hnt', hnp', hpc',
    (hpres .sp (by decide) (by simp)).trans hsp, hval', hag'⟩

theorem c1_call_feFreeze {callPc : Nat} {ofs : Int64}
    (hjal : checkJalAt 1 callPc .ra ofs 2 = true)
    (htgt : (BitVec.ofNat 32 callPc + ofs.toBitVec.setWidth 32) &&& ~~~1#32 = 0x059c#32)
    (hret : (BitVec.ofNat 32 callPc + 2#32) &&& ~~~1#32 = BitVec.ofNat 32 (callPc + 2))
    {outPtr xPtr : BitVec 32} {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 1)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = BitVec.ofNat 32 callPc) (hsp : c₀.regs.get .sp = c1Sp)
    (ha0 : c₀.regs.get .a0 = outPtr) (ha1 : c₀.regs.get .a1 = xPtr)
    (hout : isCoreStackAddr 1 outPtr ∧ outPtr.toNat + 32 ≤ 0x1000) (hlo : 884 ≤ outPtr.toNat / 4)
    (hx : isCoreStackAddr 1 xPtr ∧ xPtr.toNat + 32 ≤ 0x1000) :
    CoreObsIoExec 1
      ((BitVec.ofNat 32 callPc, none, .pure) ::
        feFreezeTrace 0x059c#32 0x0424#32 outPtr xPtr (BitVec.ofNat 32 (callPc + 2)))
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 1) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = BitVec.ofNat 32 (callPc + 2) ∧ c'.regs.get .sp = c1Sp ∧
        (imemReadFe8 im' outPtr).val = ecdh4Freeze (imemReadFe8 im₀ xPtr).val ∧
        (imemReadFe8 im' outPtr).val < p256 ∧
        imemAgreeOutside im₀ im' (outPtr.toNat / 4) (outPtr.toNat / 4 + 8)) := by
  let r₀ := SRegs.ofCore c₀
  have hc0 : r₀.toCore (BitVec.ofNat 32 callPc) = c₀ := by
    rw [← hpc]
    exact SRegs.toCore_ofCore hnt hnp
  have hj := jalRaS_exec hjal r₀ im₀ (coreImemLoaded_of_imemMatchesImage 1 him) htgt hret
  refine (hj.conseq (fun c im ⟨hc, him0⟩ => ⟨hc.trans hc0.symm, him0⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨hc1, him1⟩ => ?_)
  subst hc1 him1
  refine (feFreeze_c1_exec (outPtr := outPtr) (xPtr := xPtr)
    (ra := BitVec.ofNat 32 (callPc + 2)) (coreImemLoaded_of_imemMatchesImage 1 him)
    rfl rfl rfl (by exact ha0) (by exact ha1) rfl hout hx).conseq
    (fun _ _ h => h) fun c' im' h_pt => ?_
  rcases h_pt with ⟨_, hnt', hnp', hpc', _, hsp', _, hval', hlt', hag'⟩
  rw [c1_ret_pc_align hret] at hpc'
  exact ⟨c1_imem_preserve him hag' hlo, hnt', hnp', hpc', hsp'.trans hsp, hval', hlt', hag'⟩

theorem c1_call_feCnegP {callPc : Nat} {ofs : Int64}
    (hjal : checkJalAt 1 callPc .ra ofs 2 = true)
    (htgt : (BitVec.ofNat 32 callPc + ofs.toBitVec.setWidth 32) &&& ~~~1#32 = 0x06a8#32)
    (hret : (BitVec.ofNat 32 callPc + 2#32) &&& ~~~1#32 = BitVec.ofNat 32 (callPc + 2))
    {outPtr xPtr neg : BitVec 32} {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 1)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = BitVec.ofNat 32 callPc) (hsp : c₀.regs.get .sp = c1Sp)
    (ha0 : c₀.regs.get .a0 = outPtr) (ha1 : c₀.regs.get .a1 = xPtr) (ha2 : c₀.regs.get .a2 = neg)
    (hneg : neg = 0#32 ∨ neg = 1#32)
    (hout : isCoreStackAddr 1 outPtr ∧ outPtr.toNat + 32 ≤ 0x1000) (hlo : 884 ≤ outPtr.toNat / 4)
    (hx : isLocalWordAddr xPtr ∧ xPtr.toNat + 32 ≤ 0x1000) (hal : Fe8AliasOrDisj outPtr xPtr)
    (hxLe : (imemReadFe8 im₀ xPtr).val ≤ p256) :
    CoreObsIoExec 1
      ((BitVec.ofNat 32 callPc, none, .pure) :: feCnegPTrace 0x06a8 outPtr xPtr)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 1) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = BitVec.ofNat 32 (callPc + 2) ∧ c'.regs.get .sp = c1Sp ∧
        (imemReadFe8 im' outPtr).val =
          (if neg = 1#32 then p256 - (imemReadFe8 im₀ xPtr).val else (imemReadFe8 im₀ xPtr).val) ∧
        imemAgreeOutside im₀ im' (outPtr.toNat / 4) (outPtr.toNat / 4 + 8)) := by
  let r₀ := SRegs.ofCore c₀
  have hc0 : r₀.toCore (BitVec.ofNat 32 callPc) = c₀ := by
    rw [← hpc]
    exact SRegs.toCore_ofCore hnt hnp
  have hj := jalRaS_exec hjal r₀ im₀ (coreImemLoaded_of_imemMatchesImage 1 him) htgt hret
  refine (hj.conseq (fun c im ⟨hc, him0⟩ => ⟨hc.trans hc0.symm, him0⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨hc1, him1⟩ => ?_)
  subst hc1 him1
  refine (feCnegP_exec c1_feCnegP_cert (outPtr := outPtr) (xPtr := xPtr) (neg := neg)
    (ra := BitVec.ofNat 32 (callPc + 2)) (coreImemLoaded_of_imemMatchesImage 1 him)
    rfl rfl rfl (by exact ha0) (by exact ha1) (by exact ha2) rfl hneg hout hx hal hxLe).conseq
    (fun _ _ h => h) fun c' im' h_pt => ?_
  rcases h_pt with ⟨_, hnt', hnp', hpc', hpres, hval', hag'⟩
  rw [c1_ret_pc_align hret] at hpc'
  exact ⟨c1_imem_preserve him hag' hlo, hnt', hnp', hpc',
    (hpres .sp (by decide) (by simp)).trans hsp, hval', hag'⟩

theorem c1_call_copy8 {callPc : Nat} {ofs : Int64}
    (hjal : checkJalAt 1 callPc .ra ofs 2 = true)
    (htgt : (BitVec.ofNat 32 callPc + ofs.toBitVec.setWidth 32) &&& ~~~1#32 = 0x0418#32)
    (hret : (BitVec.ofNat 32 callPc + 2#32) &&& ~~~1#32 = BitVec.ofNat 32 (callPc + 2))
    {src dst : BitVec 32} {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 1)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = BitVec.ofNat 32 callPc) (hsp : c₀.regs.get .sp = c1Sp)
    (ha0 : c₀.regs.get .a0 = src) (ha1 : c₀.regs.get .a1 = dst)
    (hsrc : isLocalWordAddr src ∧ src.toNat + 32 ≤ 0x1000)
    (hdst : isCoreStackAddr 1 dst ∧ dst.toNat + 32 ≤ 0x1000) (hlo : 884 ≤ dst.toNat / 4)
    (hdisj : src.toNat / 4 + 8 ≤ dst.toNat / 4 ∨ dst.toNat / 4 + 8 ≤ src.toNat / 4) :
    CoreObsIoExec 1
      ((BitVec.ofNat 32 callPc, none, .pure) :: copy8Trace 0x0418 0x0c94 src dst)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 1) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = BitVec.ofNat 32 (callPc + 2) ∧ c'.regs.get .sp = c1Sp ∧
        (imemReadFe8 im' dst).val = (imemReadFe8 im₀ src).val ∧
        imemAgreeOutside im₀ im' (dst.toNat / 4) (dst.toNat / 4 + 8)) := by
  let r₀ := SRegs.ofCore c₀
  have hc0 : r₀.toCore (BitVec.ofNat 32 callPc) = c₀ := by
    rw [← hpc]
    exact SRegs.toCore_ofCore hnt hnp
  have hj := jalRaS_exec hjal r₀ im₀ (coreImemLoaded_of_imemMatchesImage 1 him) htgt hret
  refine (hj.conseq (fun c im ⟨hc, him0⟩ => ⟨hc.trans hc0.symm, him0⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨hc1, him1⟩ => ?_)
  subst hc1 him1
  refine (copy8_exec c1_copy8_cert (src := src) (dst := dst)
    (ra := BitVec.ofNat 32 (callPc + 2)) (coreImemLoaded_of_imemMatchesImage 1 him)
    rfl rfl rfl (by exact ha0) (by exact ha1) rfl hsrc hdst hdisj).conseq
    (fun _ _ h => h) fun c' im' h_pt => ?_
  rcases h_pt with ⟨_, hnt', hnp', hpc', hpres, hrw, hag'⟩
  rw [c1_ret_pc_align hret] at hpc'
  exact ⟨c1_imem_preserve him hag' hlo, hnt', hnp', hpc',
    (hpres .sp (by decide) (by simp)).trans hsp,
    congrArg Fe8.val (c1_readFe8_eq_of_readWords_eq hrw), hag'⟩

theorem c1_call_cmov8 {callPc : Nat} {ofs : Int64}
    (hjal : checkJalAt 1 callPc .ra ofs 2 = true)
    (htgt : (BitVec.ofNat 32 callPc + ofs.toBitVec.setWidth 32) &&& ~~~1#32 = 0x041e#32)
    (hret : (BitVec.ofNat 32 callPc + 2#32) &&& ~~~1#32 = BitVec.ofNat 32 (callPc + 2))
    {dst src mask : BitVec 32} {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 1)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = BitVec.ofNat 32 callPc) (hsp : c₀.regs.get .sp = c1Sp)
    (ha0 : c₀.regs.get .a0 = dst) (ha1 : c₀.regs.get .a1 = src) (ht0 : c₀.regs.get .t0 = mask)
    (hmask : mask = 0#32 ∨ mask = 0xffffffff#32)
    (hdst : isCoreStackAddr 1 dst ∧ dst.toNat + 32 ≤ 0x1000) (hlo : 884 ≤ dst.toNat / 4)
    (hsrc : isLocalWordAddr src ∧ src.toNat + 32 ≤ 0x1000)
    (hdisj : dst.toNat / 4 + 8 ≤ src.toNat / 4 ∨ src.toNat / 4 + 8 ≤ dst.toNat / 4) :
    CoreObsIoExec 1
      ((BitVec.ofNat 32 callPc, none, .pure) :: cmov8Trace 0x041e 0x0ca4 dst src)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 1) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = BitVec.ofNat 32 (callPc + 2) ∧ c'.regs.get .sp = c1Sp ∧
        RegsPreservedExcept c₀ c' [.ra, .a0, .a1, .a2, .a3, .a4] ∧
        (imemReadFe8 im' dst).val =
          (if mask = 0#32 then (imemReadFe8 im₀ dst).val else (imemReadFe8 im₀ src).val) ∧
        imemAgreeOutside im₀ im' (dst.toNat / 4) (dst.toNat / 4 + 8)) := by
  let r₀ := SRegs.ofCore c₀
  have hc0 : r₀.toCore (BitVec.ofNat 32 callPc) = c₀ := by
    rw [← hpc]
    exact SRegs.toCore_ofCore hnt hnp
  have hj := jalRaS_exec hjal r₀ im₀ (coreImemLoaded_of_imemMatchesImage 1 him) htgt hret
  refine (hj.conseq (fun c im ⟨hc, him0⟩ => ⟨hc.trans hc0.symm, him0⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨hc1, him1⟩ => ?_)
  subst hc1 him1
  refine (cmov8_exec c1_cmov8_cert (dst := dst) (src := src) (mask := mask)
    (ra := BitVec.ofNat 32 (callPc + 2)) (coreImemLoaded_of_imemMatchesImage 1 him)
    rfl rfl rfl (by exact ha0) (by exact ha1) (by exact ht0) rfl hmask hdst hsrc hdisj).conseq
    (fun _ _ h => h) fun c' im' h_pt => ?_
  rcases h_pt with ⟨_, hnt', hnp', hpc', hpres, hrw, hag'⟩
  rw [c1_ret_pc_align hret] at hpc'
  have hval' : (imemReadFe8 im' dst).val =
      if mask = 0#32 then (imemReadFe8 im₁ dst).val else (imemReadFe8 im₁ src).val := by
    by_cases hm : mask = 0#32
    · simp only [hm, ↓reduceIte] at hrw ⊢
      exact congrArg Fe8.val (c1_readFe8_eq_of_readWords_eq hrw)
    · simp only [hm, ↓reduceIte] at hrw ⊢
      exact congrArg Fe8.val (c1_readFe8_eq_of_readWords_eq hrw)
  have hpr : RegsPreservedExcept c₀ c' [.ra, .a0, .a1, .a2, .a3, .a4] := by
    intro r hr hnin
    have h1 := hpres r hr (by
      intro hm
      exact hnin (List.mem_cons_of_mem .ra hm))
    have hneRa : r ≠ .ra := fun heq => hnin (heq ▸ List.mem_cons_self ..)
    have h2 : ({ r₀ with ra := BitVec.ofNat 32 (callPc + 2) }.toCore 0x041e#32).regs.get r =
        c₀.regs.get r := by
      cases r <;> first | exact absurd rfl hneRa | rfl | exact absurd hr (by decide)
    exact h1.trans h2
  exact ⟨c1_imem_preserve him hag' hlo, hnt', hnp', hpc',
    (hpr .sp (by decide) (by simp)).trans hsp, hpr, hval', hag'⟩

theorem c1_call_zeroW {callPc : Nat} {ofs : Int64}
    (hjal : checkJalAt 1 callPc .ra ofs 4 = true)
    (htgt : (BitVec.ofNat 32 callPc + ofs.toBitVec.setWidth 32) &&& ~~~1#32 = 0x0cbc#32)
    (hret : (BitVec.ofNat 32 callPc + 4#32) &&& ~~~1#32 = BitVec.ofNat 32 (callPc + 4))
    {dstPtr : BitVec 32} {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 1)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = BitVec.ofNat 32 callPc) (hsp : c₀.regs.get .sp = c1Sp)
    (ha0 : c₀.regs.get .a0 = dstPtr) (ha1 : c₀.regs.get .a1 = 8#32)
    (hdst : isCoreStackAddr 1 dstPtr ∧ dstPtr.toNat + 32 ≤ 0x1000) (hlo : 884 ≤ dstPtr.toNat / 4) :
    CoreObsIoExec 1
      ((BitVec.ofNat 32 callPc, none, .pure) ::
        zeroWTrace 0x0cbc#32 dstPtr (BitVec.ofNat 32 (callPc + 4)) 8)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 1) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = BitVec.ofNat 32 (callPc + 4) ∧ c'.regs.get .sp = c1Sp ∧
        (imemReadFe8 im' dstPtr).val = 0 ∧
        imemAgreeOutside im₀ im' (dstPtr.toNat / 4) (dstPtr.toNat / 4 + 8)) := by
  let r₀ := SRegs.ofCore c₀
  have hc0 : r₀.toCore (BitVec.ofNat 32 callPc) = c₀ := by
    rw [← hpc]
    exact SRegs.toCore_ofCore hnt hnp
  have hj := jalRaS_exec hjal r₀ im₀ (coreImemLoaded_of_imemMatchesImage 1 him) htgt hret
  refine (hj.conseq (fun c im ⟨hc, him0⟩ => ⟨hc.trans hc0.symm, him0⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨hc1, him1⟩ => ?_)
  subst hc1 him1
  refine (zeroW_c1_exec (dstPtr := dstPtr) (ra := BitVec.ofNat 32 (callPc + 4)) (n := 8)
    (coreImemLoaded_of_imemMatchesImage 1 him) rfl rfl rfl (by exact ha0) (by exact ha1) rfl
    (by decide) hdst).conseq
    (fun _ _ h => h) fun c' im' h_pt => ?_
  rcases h_pt with ⟨_, hnt', hnp', hpc', hsp', _, hrw, hag'⟩
  rw [c1_ret_pc_align hret] at hpc'
  exact ⟨c1_imem_preserve him hag' hlo, hnt', hnp', hpc', hsp'.trans hsp,
    c1_readFe8_of_zeroW hrw, hag'⟩

theorem c1_call_isZeroMask {callPc : Nat} {ofs : Int64}
    (hjal : checkJalAt 1 callPc .ra ofs 4 = true)
    (htgt : (BitVec.ofNat 32 callPc + ofs.toBitVec.setWidth 32) &&& ~~~1#32 = 0x0cc8#32)
    (hret : (BitVec.ofNat 32 callPc + 4#32) &&& ~~~1#32 = BitVec.ofNat 32 (callPc + 4))
    {ptr : BitVec 32} {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 1)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = BitVec.ofNat 32 callPc) (hsp : c₀.regs.get .sp = c1Sp)
    (ha0 : c₀.regs.get .a0 = ptr)
    (hptr : isCoreStackAddr 1 ptr ∧ ptr.toNat + 32 ≤ 0x1000) :
    CoreObsIoExec 1
      ((BitVec.ofNat 32 callPc, none, .pure) ::
        isZeroMaskTrace 0x0cc8#32 ptr (BitVec.ofNat 32 (callPc + 4)))
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 1) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = BitVec.ofNat 32 (callPc + 4) ∧ c'.regs.get .sp = c1Sp ∧
        c'.regs.get .a0 = (if (imemReadFe8 im₀ ptr).val = 0 then 0xffffffff#32 else 0#32) ∧
        imemAgreeOutside im₀ im' 0 0) := by
  let r₀ := SRegs.ofCore c₀
  have hc0 : r₀.toCore (BitVec.ofNat 32 callPc) = c₀ := by
    rw [← hpc]
    exact SRegs.toCore_ofCore hnt hnp
  have hj := jalRaS_exec hjal r₀ im₀ (coreImemLoaded_of_imemMatchesImage 1 him) htgt hret
  refine (hj.conseq (fun c im ⟨hc, him0⟩ => ⟨hc.trans hc0.symm, him0⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨hc1, him1⟩ => ?_)
  subst hc1 him1
  refine (isZeroMask_c1_exec (ptr := ptr) (ra := BitVec.ofNat 32 (callPc + 4))
    (coreImemLoaded_of_imemMatchesImage 1 him) rfl rfl rfl (by exact ha0) rfl hptr).conseq
    (fun _ _ h => h) fun c' im' h_pt => ?_
  rcases h_pt with ⟨_, hnt', hnp', hpc', hsp', _, ha0', hag'⟩
  rw [c1_ret_pc_align hret] at hpc'
  have him' : ImemMatchesImage im' (imgOfCore 1) := fun w hw => by
    have hlt := Nat.lt_of_lt_of_le hw c1_rodata_le_883
    rw [hag' w (by omega) (.inr (Nat.zero_le w))]
    exact him w hw
  exact ⟨him', hnt', hnp', hpc', hsp'.trans hsp, ha0', hag'⟩

theorem c1_call_copyW {callPc : Nat} {ofs : Int64}
    (hjal : checkJalAt 1 callPc .ra ofs 4 = true)
    (htgt : (BitVec.ofNat 32 callPc + ofs.toBitVec.setWidth 32) &&& ~~~1#32 = 0x0c94#32)
    (hret : (BitVec.ofNat 32 callPc + 4#32) &&& ~~~1#32 = BitVec.ofNat 32 (callPc + 4))
    {src dst : BitVec 32} {n : Nat} {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 1)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = BitVec.ofNat 32 callPc) (hsp : c₀.regs.get .sp = c1Sp)
    (ha0 : c₀.regs.get .a0 = src) (ha1 : c₀.regs.get .a1 = dst)
    (ha2 : c₀.regs.get .a2 = BitVec.ofNat 32 n)
    (hn1 : 1 ≤ n) (hnLt : n ≤ 64)
    (hsrc : isLocalWordAddr src ∧ src.toNat + 4 * n ≤ 0x1000)
    (hdst : isCoreStackAddr 1 dst ∧ dst.toNat + 4 * n ≤ 0x1000) (hlo : 884 ≤ dst.toNat / 4)
    (hdisj : src.toNat / 4 + n ≤ dst.toNat / 4 ∨ dst.toNat / 4 + n ≤ src.toNat / 4) :
    CoreObsIoExec 1
      ((BitVec.ofNat 32 callPc, none, .pure) :: copyWTrace 0x0c94 src dst n)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 1) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = BitVec.ofNat 32 (callPc + 4) ∧ c'.regs.get .sp = c1Sp ∧
        imemReadWords im' dst n = imemReadWords im₀ src n ∧
        imemAgreeOutside im₀ im' (dst.toNat / 4) (dst.toNat / 4 + n)) := by
  let r₀ := SRegs.ofCore c₀
  have hc0 : r₀.toCore (BitVec.ofNat 32 callPc) = c₀ := by
    rw [← hpc]
    exact SRegs.toCore_ofCore hnt hnp
  have hj := jalRaS_exec hjal r₀ im₀ (coreImemLoaded_of_imemMatchesImage 1 him) htgt hret
  refine (hj.conseq (fun c im ⟨hc, him0⟩ => ⟨hc.trans hc0.symm, him0⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨hc1, him1⟩ => ?_)
  subst hc1 him1
  refine (copyW_exec c1_copyW_cert (src := src) (dst := dst) (n := n)
    (ra := BitVec.ofNat 32 (callPc + 4)) (coreImemLoaded_of_imemMatchesImage 1 him)
    rfl rfl rfl (by exact ha0) (by exact ha1) (by exact ha2) rfl hn1 hnLt hsrc hdst hdisj).conseq
    (fun _ _ h => h) fun c' im' h_pt => ?_
  rcases h_pt with ⟨_, hnt', hnp', hpc', hpres, hrw, hag'⟩
  rw [c1_ret_pc_align hret] at hpc'
  exact ⟨c1_imem_preserve him hag' hlo, hnt', hnp', hpc',
    (hpres .sp (by decide) (by simp)).trans hsp, hrw, hag'⟩

theorem c1_call_sgLimb0 {callPc : Nat} {ofs : Int64}
    (hjal : checkJalAt 1 callPc .ra ofs 4 = true)
    (htgt : (BitVec.ofNat 32 callPc + ofs.toBitVec.setWidth 32) &&& ~~~1#32 = 0x0ce0#32)
    (hret : (BitVec.ofNat 32 callPc + 4#32) &&& ~~~1#32 = BitVec.ofNat 32 (callPc + 4))
    {fPtr gPtr u v : BitVec 32} {f g : Int} {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 1)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = BitVec.ofNat 32 callPc) (hsp : c₀.regs.get .sp = c1Sp)
    (ha1 : c₀.regs.get .a1 = fPtr) (ha2 : c₀.regs.get .a2 = gPtr)
    (hs0 : c₀.regs.get .s0 = u) (hs1 : c₀.regs.get .s1 = v)
    (hfLoc : isLocalWordAddr fPtr ∧ fPtr.toNat + 8 ≤ 0x1000)
    (hgLoc : isLocalWordAddr gPtr ∧ gPtr.toNat + 8 ≤ 0x1000)
    (hfMod : f % (2 ^ 64 : Int) =
      ((im₀.readWord (BitVec.ofNat 10 (fPtr.toNat / 4))).toNat : Int) +
      2 ^ 32 * ((im₀.readWord (BitVec.ofNat 10 ((fPtr + 4#32).toNat / 4))).toNat : Int))
    (hgMod : g % (2 ^ 64 : Int) =
      ((im₀.readWord (BitVec.ofNat 10 (gPtr.toNat / 4))).toNat : Int) +
      2 ^ 32 * ((im₀.readWord (BitVec.ofNat 10 ((gPtr + 4#32).toNat / 4))).toNat : Int))
    (hdvd : (2 ^ 30 : Int) ∣ u.toInt * f + v.toInt * g) :
    CoreObsIoExec 1
      ((BitVec.ofNat 32 callPc, none, .pure) :: sgLimb0C1Trace fPtr gPtr)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        im' = im₀ ∧ ImemMatchesImage im' (imgOfCore 1) ∧ c'.trapped = false ∧
        c'.pendingWb = none ∧ c'.pc = BitVec.ofNat 32 (callPc + 4) ∧ c'.regs.get .sp = c1Sp ∧
        c'.regs.get .a1 = fPtr ∧ c'.regs.get .a2 = gPtr ∧
        c'.regs.get .a3 = BitVec.ofInt 32 ((u.toInt * f + v.toInt * g) / 2 ^ 30)) := by
  let r₀ := SRegs.ofCore c₀
  have hc0 : r₀.toCore (BitVec.ofNat 32 callPc) = c₀ := by
    rw [← hpc]
    exact SRegs.toCore_ofCore hnt hnp
  have hj := jalRaS_exec hjal r₀ im₀ (coreImemLoaded_of_imemMatchesImage 1 him) htgt hret
  refine (hj.conseq (fun c im ⟨hc, him0⟩ => ⟨hc.trans hc0.symm, him0⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨hc1, him1⟩ => ?_)
  subst hc1 him1
  refine (sgLimb0_c1_exec (fPtr := fPtr) (gPtr := gPtr) (u := u) (v := v)
    (ra := BitVec.ofNat 32 (callPc + 4)) (f := f) (g := g)
    (coreImemLoaded_of_imemMatchesImage 1 him) rfl rfl rfl
    (by exact ha1) (by exact ha2) (by exact hs0) (by exact hs1) rfl
    hfLoc hgLoc hfMod hgMod hdvd).conseq
    (fun _ _ h => h) fun c' im' h_pt => ?_
  rcases h_pt with ⟨him', _, hnt', hnp', hpc', ha3', hpres⟩
  rw [c1_ret_pc_align hret] at hpc'
  exact ⟨him', him' ▸ him, hnt', hnp', hpc',
    (hpres .sp (by decide) (by simp)).trans hsp,
    (hpres .a1 (by decide) (by simp)).trans ha1,
    (hpres .a2 (by decide) (by simp)).trans ha2, ha3'⟩

theorem c1_call_sgUpdFg {callPc : Nat} {ofs : Int64}
    (hjal : checkJalAt 1 callPc .ra ofs 4 = true)
    (htgt : (BitVec.ofNat 32 callPc + ofs.toBitVec.setWidth 32) &&& ~~~1#32 = 0x0d30#32)
    (hret : (BitVec.ofNat 32 callPc + 4#32) &&& ~~~1#32 = BitVec.ofNat 32 (callPc + 4))
    {outPtr fPtr gPtr u v : BitVec 32} {nu : Nat} {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 1)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = BitVec.ofNat 32 callPc) (hsp : c₀.regs.get .sp = c1Sp)
    (ha0 : c₀.regs.get .a0 = outPtr) (ha1 : c₀.regs.get .a1 = fPtr) (ha2 : c₀.regs.get .a2 = gPtr)
    (hs0 : c₀.regs.get .s0 = u) (hs1 : c₀.regs.get .s1 = v)
    (ht1 : c₀.regs.get .t1 = BitVec.ofNat 32 nu)
    (hnuLo : 2 ≤ nu) (hnuHi : nu ≤ 8)
    (hout : isCoreStackAddr 1 outPtr ∧ outPtr.toNat + 4 * (nu + 1) ≤ 0x1000)
    (hlo : 884 ≤ outPtr.toNat / 4)
    (hfLoc : isLocalWordAddr fPtr ∧ fPtr.toNat + 4 * (nu + 1) ≤ 0x1000)
    (hgLoc : isLocalWordAddr gPtr ∧ gPtr.toNat + 4 * (nu + 1) ≤ 0x1000)
    (hfAlias : fPtr = outPtr ∨ fPtr.toNat + 4 * (nu + 1) ≤ outPtr.toNat ∨
      outPtr.toNat + 4 * (nu + 1) ≤ fPtr.toNat)
    (hgAlias : gPtr = outPtr ∨ gPtr.toNat + 4 * (nu + 1) ≤ outPtr.toNat ∨
      outPtr.toNat + 4 * (nu + 1) ≤ gPtr.toNat)
    (huv : u.toInt.natAbs + v.toInt.natAbs ≤ 2 ^ 30)
    (hdvd : (2 ^ 30 : Int) ∣ u.toInt * imemReadS32Limbs im₀ fPtr nu +
      v.toInt * imemReadS32Limbs im₀ gPtr nu)
    (hresB :
      -(2 : Int) ^ (32 * nu + 31) ≤ (u.toInt * imemReadS32Limbs im₀ fPtr nu +
        v.toInt * imemReadS32Limbs im₀ gPtr nu) / 2 ^ 30 ∧
      (u.toInt * imemReadS32Limbs im₀ fPtr nu +
        v.toInt * imemReadS32Limbs im₀ gPtr nu) / 2 ^ 30 < (2 : Int) ^ (32 * nu + 31)) :
    CoreObsIoExec 1
      ((BitVec.ofNat 32 callPc, none, .pure) :: sgUpdateFgC1Trace outPtr fPtr gPtr nu)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 1) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = BitVec.ofNat 32 (callPc + 4) ∧ c'.regs.get .sp = c1Sp ∧
        c'.regs.get .a5 =
          im'.readWord (BitVec.ofNat 10 ((outPtr + BitVec.ofNat 32 (4 * nu)).toNat / 4)) ∧
        imemReadS32Limbs im' outPtr nu =
          (u.toInt * imemReadS32Limbs im₀ fPtr nu + v.toInt * imemReadS32Limbs im₀ gPtr nu) /
            2 ^ 30 ∧
        imemAgreeOutside im₀ im' (outPtr.toNat / 4) (outPtr.toNat / 4 + (nu + 1))) := by
  let r₀ := SRegs.ofCore c₀
  have hc0 : r₀.toCore (BitVec.ofNat 32 callPc) = c₀ := by
    rw [← hpc]
    exact SRegs.toCore_ofCore hnt hnp
  have hj := jalRaS_exec hjal r₀ im₀ (coreImemLoaded_of_imemMatchesImage 1 him) htgt hret
  refine (hj.conseq (fun c im ⟨hc, him0⟩ => ⟨hc.trans hc0.symm, him0⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨hc1, him1⟩ => ?_)
  subst hc1 him1
  refine (sgUpdateFg_c1_exec (outPtr := outPtr) (fPtr := fPtr) (gPtr := gPtr)
    (u := u) (v := v) (ra := BitVec.ofNat 32 (callPc + 4)) (nu := nu)
    (coreImemLoaded_of_imemMatchesImage 1 him) rfl rfl rfl
    (by exact ha0) (by exact ha1) (by exact ha2) (by exact hs0) (by exact hs1) (by exact ht1) rfl
    hnuLo hnuHi hout hfLoc hgLoc hfAlias hgAlias huv hdvd hresB).conseq
    (fun _ _ h => h) fun c' im' h_pt => ?_
  rcases h_pt with ⟨_, hnt', hnp', hpc', hsp', _, _, _, ha5', hval', hag'⟩
  rw [c1_ret_pc_align hret] at hpc'
  exact ⟨c1_imem_preserve him hag' hlo, hnt', hnp', hpc', hsp'.trans hsp, ha5', hval', hag'⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio
