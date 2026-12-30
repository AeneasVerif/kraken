/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.Core0Parts
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.Core2Parts

/-!
# Core 0 Subroutine Call Helpers & Stack Framing (`Ecdh4Bio.Core0CallKit`)

Reusable `jalRaS_exec` + `*_exec` combined call lemmas and `c0Sp = 0x0de0#32` stack-address
framing lemmas for `Core0DblMadd`, `Core0PreDriver`, and `Core0Driver`.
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

/-! ## 1. Stack Address & Memory Framing Helpers -/

theorem c0_writeWord_agree (im : Imem) (w : Nat) (v : BitVec 32) (hw : w < 1024) :
    imemAgreeOutside im (im.writeWord (BitVec.ofNat 10 w) v) w (w + 1) := by
  intro w' hw' hout
  apply WordMem.readWord_writeWord_ne
  intro heq
  have := congrArg BitVec.toNat heq
  simp [BitVec.toNat_ofNat] at this
  omega

theorem c0_readFe8_of_words {im : Imem} {p : BitVec 32} {n : Nat}
    (hw : imemReadWords im p 8 = w8OfNat n) (hn : n < 2 ^ 256) :
    (imemReadFe8 im p).val = n :=
  c2_readFe8_of_readWords hw hn

theorem c0_readFe8_eq_of_readWords_eq {im₀ im₁ : Imem} {p q : BitVec 32}
    (h : imemReadWords im₁ p 8 = imemReadWords im₀ q 8) :
    imemReadFe8 im₁ p = imemReadFe8 im₀ q := by
  apply fe8_eq_of_val_eq
  rw [fe8_val_eq_ecdh4WordsVal, fe8_val_eq_ecdh4WordsVal, imemReadFe8_toList, imemReadFe8_toList, h]

theorem c0_readFe8_of_zeroW {im : Imem} {p : BitVec 32}
    (h : imemReadWords im p 8 = List.replicate 8 0#32) :
    (imemReadFe8 im p).val = 0 := by
  rw [fe8_val_eq_ecdh4WordsVal, imemReadFe8_toList, h]
  rfl

theorem c0_readFe8_of_agree {im₀ im₁ : Imem} {lo hi : Nat} {p : BitVec 32}
    (hag : imemAgreeOutside im₀ im₁ lo hi)
    (hpAl : p.toNat % 4 = 0) (hpFit : p.toNat + 32 ≤ 0x1000)
    (hdisj : p.toNat / 4 + 8 ≤ lo ∨ hi ≤ p.toNat / 4) :
    (imemReadFe8 im₁ p).val = (imemReadFe8 im₀ p).val :=
  congrArg Fe8.val (imemReadFe8_of_agreeOutside hag hpAl hpFit hdisj)

theorem c0_readFe8_of_two {im₀ im₁ : Imem} {lo1 hi1 lo2 hi2 : Nat} {p : BitVec 32}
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
      rw [bv32_add_const_toNat (by omega)]; omega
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

theorem c0_ret_pc_align {callPc sz : Nat}
    (hret : (BitVec.ofNat 32 callPc + BitVec.ofNat 32 sz) &&& ~~~1#32 =
      BitVec.ofNat 32 (callPc + sz)) :
    BitVec.ofNat 32 (callPc + sz) &&& ~~~1#32 = BitVec.ofNat 32 (callPc + sz) := by
  rw [← hret]
  simpa [BitVec.and_self] using BitVec.and_assoc
    (BitVec.ofNat 32 callPc + BitVec.ofNat 32 sz) (~~~1#32) (~~~1#32)

theorem c0_tblX_ptr_calc {idx : Nat} (hlo : idx < 8) :
    c0Sp + ((BitVec.ofNat 32 idx + BitVec.setWidth 32 (1 : Int64).toBitVec) <<<
      (5 : Int64).toBitVec.toNat) = c0TblX idx := by
  have h5 : (5 : Int64).toBitVec.toNat = 5 := by decide +kernel
  have h1 : BitVec.setWidth 32 (1 : Int64).toBitVec = 1#32 := by decide +kernel
  rw [h5, h1]
  have h2 : (BitVec.ofNat 32 idx + 1#32) <<< (5 : Nat) = BitVec.ofNat 32 (32 + 32 * idx) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat]
    have hlt : idx + 1 < 2 ^ 32 := by omega
    have hlt2 : (idx + 1) * 2 ^ 5 < 2 ^ 32 := by omega
    rw [Nat.mod_eq_of_lt (by omega : idx < 2 ^ 32), Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 32),
      Nat.mod_eq_of_lt hlt, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hlt2,
      Nat.mod_eq_of_lt (by omega : 32 + 32 * idx < 2 ^ 32)]
    omega
  rw [h2]
  unfold c0Sp c0TblX
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by decide : 0x0de0 < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : 32 + 32 * idx < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : 0x0de0 + (32 + 32 * idx) < 2 ^ 32),
    Nat.mod_eq_of_lt (by decide : 0x0e00 < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : 32 * idx < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : 0x0e00 + 32 * idx < 2 ^ 32)]
  omega

theorem c0_tblX_disj_ge {i : Nat} {lo : Nat} (hi : i < 8) (hlo : 960 ≤ lo) :
    (c0TblX i).toNat / 4 + 8 ≤ lo := by
  have h := c0_tblX_toNat hi
  omega

theorem c0_tblX_ne_disj {i j : Nat} (hi : i < 8) (hj : j < 8) (hne : i ≠ j) :
    (c0TblX i).toNat / 4 + 8 ≤ (c0TblX j).toNat / 4 ∨
    (c0TblX j).toNat / 4 + 8 ≤ (c0TblX i).toNat / 4 := by
  have h1 := c0_tblX_toNat hi
  have h2 := c0_tblX_toNat hj
  omega

theorem c0_ev_nz (ev : BitVec 32) (b : Fin 3)
    (h : ev = 4#32 ∨ ev = 8#32 ∨ ev = 16#32 ∨ ev = 64#32) :
    (ev <<< bankSh b) ≠ 0#32 := by
  have hb : b = 0 ∨ b = 1 ∨ b = 2 := by
    rcases b with ⟨n, hn⟩
    match n, hn with
    | 0, _ => exact .inl rfl
    | 1, _ => exact .inr (.inl rfl)
    | 2, _ => exact .inr (.inr rfl)
  rcases h with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> decide

/-! ## 2. Combined Subroutine Call Helpers (`c0_call_*`) -/

theorem c0_call_evWait {callPc : Nat} {ofs : Int64}
    (hjal : checkJalAt 0 callPc .ra ofs 2 = true)
    (htgt : (BitVec.ofNat 32 callPc + ofs.toBitVec.setWidth 32) &&& ~~~1#32 = 0x0458#32)
    (hret : (BitVec.ofNat 32 callPc + 2#32) &&& ~~~1#32 = BitVec.ofNat 32 (callPc + 2))
    (evConst : BitVec 32) (b : Fin 3) (hnz : (evConst <<< bankSh b) ≠ 0#32)
    {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 0)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = BitVec.ofNat 32 callPc) (hsp : c₀.regs.get .sp = c0Sp)
    (ha3 : c₀.regs.get .a3 = evConst)
    (hsh : im₀.readWord (BitVec.ofNat 10 888) = BitVec.ofNat 32 (bankSh b)) :
    CoreObsIoExec 0
      ((BitVec.ofNat 32 callPc, none, .pure) ::
        evWaitTrace 0x0458 c0ShAddr (evConst <<< bankSh b))
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        im' = im₀ ∧ ImemMatchesImage im' (imgOfCore 0) ∧ c'.trapped = false ∧
        c'.pendingWb = none ∧ c'.pc = BitVec.ofNat 32 (callPc + 2) ∧ c'.regs.get .sp = c0Sp) := by
  let r₀ := SRegs.ofCore c₀
  have hc0 : r₀.toCore (BitVec.ofNat 32 callPc) = c₀ := by
    rw [← hpc]; exact SRegs.toCore_ofCore hnt hnp
  have hj := jalRaS_exec hjal r₀ im₀ (coreImemLoaded_of_imemMatchesImage 0 him) htgt hret
  refine (hj.conseq (fun c im ⟨hc, him0⟩ => ⟨hc.trans hc0.symm, him0⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨hc1, him1⟩ => ?_)
  subst hc1 him1
  refine (evWait_of_cert c0_evWait_cert (sp0 := c0Sp) (evConst := evConst)
    (ra := BitVec.ofNat 32 (callPc + 2)) (sh := bankSh b)
    (coreImemLoaded_of_imemMatchesImage 0 him) rfl rfl rfl (by exact hsp) (by exact ha3) rfl
    (c0_local_of_stack c0_stack_sh) hsh (bankSh_lt32 b) hnz).conseq
    (fun _ _ h => h) fun c' im' h_pt => ?_
  rcases h_pt with ⟨him', _, hnt', hnp', hpc', hpres⟩
  rw [c0_ret_pc_align hret] at hpc'
  exact ⟨him', him' ▸ him, hnt', hnp', hpc', (hpres .sp (by decide) (by simp)).trans hsp⟩

theorem c0_call_evAdv {callPc : Nat} {ofs : Int64}
    (hjal : checkJalAt 0 callPc .ra ofs 2 = true)
    (htgt : (BitVec.ofNat 32 callPc + ofs.toBitVec.setWidth 32) &&& ~~~1#32 = 0x0464#32)
    (hret : (BitVec.ofNat 32 callPc + 2#32) &&& ~~~1#32 = BitVec.ofNat 32 (callPc + 2))
    (b : Fin 3) {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 0)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = BitVec.ofNat 32 callPc) (hsp : c₀.regs.get .sp = c0Sp)
    (hsh : im₀.readWord (BitVec.ofNat 10 888) = BitVec.ofNat 32 (bankSh b)) :
    CoreObsIoExec 0
      ((BitVec.ofNat 32 callPc, none, .pure) :: evAdvWaitATrace 0x0464 c0ShAddr (bankSh b))
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 0) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = BitVec.ofNat 32 (callPc + 2) ∧ c'.regs.get .sp = c0Sp ∧
        im'.readWord (BitVec.ofNat 10 888) = BitVec.ofNat 32 (bankSh (nextBank3 b)) ∧
        imemAgreeOutside im₀ im' 888 889) := by
  let r₀ := SRegs.ofCore c₀
  have hc0 : r₀.toCore (BitVec.ofNat 32 callPc) = c₀ := by
    rw [← hpc]; exact SRegs.toCore_ofCore hnt hnp
  have hj := jalRaS_exec hjal r₀ im₀ (coreImemLoaded_of_imemMatchesImage 0 him) htgt hret
  refine (hj.conseq (fun c im ⟨hc, him0⟩ => ⟨hc.trans hc0.symm, him0⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨hc1, him1⟩ => ?_)
  subst hc1 him1
  refine (evAdvWaitA_of_cert c0_evAdvWaitA_cert (sp0 := c0Sp)
    (ra := BitVec.ofNat 32 (callPc + 2)) (sh := bankSh b)
    (coreImemLoaded_of_imemMatchesImage 0 him) rfl rfl rfl (by exact hsp) rfl c0_stack_sh
    hsh (bankSh_ok b)).conseq
    (fun _ _ h => h) fun c' im' h_pt => ?_
  rcases h_pt with ⟨_, hnt', hnp', hpc', hpres, hsh', hag'⟩
  rw [c0_ret_pc_align hret] at hpc'
  rw [nextBank_eq_bankSh] at hsh'
  exact ⟨c0_imem_preserve him hag' (by decide), hnt', hnp', hpc',
    (hpres .sp (by decide) (by simp)).trans hsp, hsh', hag'⟩

theorem c0_call_push8 {fid : FifoId} {subPc callPc : Nat} {ofs : Int64}
    (hc : Push8Cert 0 fid subPc)
    (hjal : checkJalAt 0 callPc .ra ofs 2 = true)
    (htgt : (BitVec.ofNat 32 callPc + ofs.toBitVec.setWidth 32) &&& ~~~1#32 =
      BitVec.ofNat 32 subPc)
    (hret : (BitVec.ofNat 32 callPc + 2#32) &&& ~~~1#32 = BitVec.ofNat 32 (callPc + 2))
    {ptr : BitVec 32} {ws : List (BitVec 32)} {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 0)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = BitVec.ofNat 32 callPc) (hsp : c₀.regs.get .sp = c0Sp)
    (ha0 : c₀.regs.get .a0 = ptr)
    (hws : imemReadWords im₀ ptr 8 = ws) (hloc : isLocalWordAddr ptr ∧ ptr.toNat + 32 ≤ 0x1000) :
    CoreObsIoExec 0
      ((BitVec.ofNat 32 callPc, none, .pure) :: push8Trace subPc fid ptr ws)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        im' = im₀ ∧ ImemMatchesImage im' (imgOfCore 0) ∧ c'.trapped = false ∧
        c'.pendingWb = none ∧ c'.pc = BitVec.ofNat 32 (callPc + 2) ∧ c'.regs.get .sp = c0Sp) := by
  let r₀ := SRegs.ofCore c₀
  have hc0 : r₀.toCore (BitVec.ofNat 32 callPc) = c₀ := by
    rw [← hpc]; exact SRegs.toCore_ofCore hnt hnp
  have hj := jalRaS_exec hjal r₀ im₀ (coreImemLoaded_of_imemMatchesImage 0 him) htgt hret
  refine (hj.conseq (fun c im ⟨hc, him0⟩ => ⟨hc.trans hc0.symm, him0⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨hc1, him1⟩ => ?_)
  subst hc1 him1 hws
  refine (push8_of_cert hc (ptr := ptr) (ra := BitVec.ofNat 32 (callPc + 2))
    (coreImemLoaded_of_imemMatchesImage 0 him) rfl rfl rfl (by exact ha0) rfl hloc).conseq
    (fun _ _ h => h) fun c' im' h_pt => ?_
  rcases h_pt with ⟨him', _, hnt', hnp', hpc', hpres⟩
  rw [c0_ret_pc_align hret] at hpc'
  exact ⟨him', him' ▸ him, hnt', hnp', hpc', (hpres .sp (by decide) (by simp)).trans hsp⟩

theorem c0_call_pop8 {fid : FifoId} {subPc callPc : Nat} {ofs : Int64}
    (hc : Pop8Cert 0 fid subPc)
    (hjal : checkJalAt 0 callPc .ra ofs 2 = true)
    (htgt : (BitVec.ofNat 32 callPc + ofs.toBitVec.setWidth 32) &&& ~~~1#32 =
      BitVec.ofNat 32 subPc)
    (hret : (BitVec.ofNat 32 callPc + 2#32) &&& ~~~1#32 = BitVec.ofNat 32 (callPc + 2))
    {ptr : BitVec 32} {ws : List (BitVec 32)} {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 0)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = BitVec.ofNat 32 callPc) (hsp : c₀.regs.get .sp = c0Sp)
    (ha0 : c₀.regs.get .a0 = ptr) (h8 : ws.length = 8)
    (hstk : isCoreStackAddr 0 ptr ∧ ptr.toNat + 32 ≤ 0x1000) (hlo : 868 ≤ ptr.toNat / 4) :
    CoreObsIoExec 0
      ((BitVec.ofNat 32 callPc, none, .pure) :: pop8Trace subPc fid ptr ws)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 0) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = BitVec.ofNat 32 (callPc + 2) ∧ c'.regs.get .sp = c0Sp ∧
        imemReadWords im' ptr 8 = ws ∧
        imemAgreeOutside im₀ im' (ptr.toNat / 4) (ptr.toNat / 4 + 8)) := by
  let r₀ := SRegs.ofCore c₀
  have hc0 : r₀.toCore (BitVec.ofNat 32 callPc) = c₀ := by
    rw [← hpc]; exact SRegs.toCore_ofCore hnt hnp
  have hj := jalRaS_exec hjal r₀ im₀ (coreImemLoaded_of_imemMatchesImage 0 him) htgt hret
  refine (hj.conseq (fun c im ⟨hc, him0⟩ => ⟨hc.trans hc0.symm, him0⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨hc1, him1⟩ => ?_)
  subst hc1 him1
  refine (pop8_of_cert hc (ptr := ptr) (ra := BitVec.ofNat 32 (callPc + 2)) (ws := ws)
    (coreImemLoaded_of_imemMatchesImage 0 him) rfl rfl rfl (by exact ha0) rfl h8 hstk).conseq
    (fun _ _ h => h) fun c' im' h_pt => ?_
  rcases h_pt with ⟨_, hnt', hnp', hpc', hpres, hrw, hag'⟩
  rw [c0_ret_pc_align hret] at hpc'
  exact ⟨c0_imem_preserve him hag' hlo, hnt', hnp', hpc',
    (hpres .sp (by decide) (by simp)).trans hsp, hrw, hag'⟩

theorem c0_call_feMul2 {callPc sz : Nat} {ofs : Int64}
    (hjal : checkJalAt 0 callPc .ra ofs sz = true)
    (htgt : (BitVec.ofNat 32 callPc + ofs.toBitVec.setWidth 32) &&& ~~~1#32 = 0x0b58#32)
    (hret : (BitVec.ofNat 32 callPc + BitVec.ofNat 32 sz) &&& ~~~1#32 =
      BitVec.ofNat 32 (callPc + sz))
    {outPtr aPtr bPtr : BitVec 32} {a b : Nat} {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 0)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = BitVec.ofNat 32 callPc) (hsp : c₀.regs.get .sp = c0Sp)
    (ha0 : c₀.regs.get .a0 = outPtr) (ha1 : c₀.regs.get .a1 = aPtr) (ha2 : c₀.regs.get .a2 = bPtr)
    (haVal : (imemReadFe8 im₀ aPtr).val = a) (hbVal : (imemReadFe8 im₀ bPtr).val = b)
    (hout : isCoreStackAddr 0 outPtr ∧ outPtr.toNat + 32 ≤ 0x1000) (hlo : 868 ≤ outPtr.toNat / 4)
    (haLoc : isLocalWordAddr aPtr ∧ aPtr.toNat + 32 ≤ 0x1000)
    (hbLoc : isLocalWordAddr bPtr ∧ bPtr.toNat + 32 ≤ 0x1000)
    (haDisj : aPtr.toNat / 4 + 8 ≤ 868 ∨ 888 ≤ aPtr.toNat / 4)
    (hbDisj : bPtr.toNat / 4 + 8 ≤ 868 ∨ 888 ≤ bPtr.toNat / 4) :
    CoreObsIoExec 0
      ((BitVec.ofNat 32 callPc, none, .pure) ::
        c0Mul2Trace outPtr aPtr bPtr (BitVec.ofNat 32 (callPc + sz)) a b)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 0) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = BitVec.ofNat 32 (callPc + sz) ∧ c'.regs.get .sp = c0Sp ∧
        (imemReadFe8 im' outPtr).val = ecdh4Mul a b ∧
        (∀ w : Nat, w < 1024 → (w < 868 ∨ 888 ≤ w) →
          (w < outPtr.toNat / 4 ∨ outPtr.toNat / 4 + 8 ≤ w) →
          im'.readWord (BitVec.ofNat 10 w) = im₀.readWord (BitVec.ofNat 10 w))) := by
  let r₀ := SRegs.ofCore c₀
  have hc0 : r₀.toCore (BitVec.ofNat 32 callPc) = c₀ := by
    rw [← hpc]; exact SRegs.toCore_ofCore hnt hnp
  generalize htr0 : c0Mul2Trace outPtr aPtr bPtr (BitVec.ofNat 32 (callPc + sz)) a b = tr
  have hj := jalRaS_exec hjal r₀ im₀ (coreImemLoaded_of_imemMatchesImage 0 him) htgt hret
  refine (hj.conseq (fun c im ⟨hc, him0⟩ => ⟨hc.trans hc0.symm, him0⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨hc1, him1⟩ => ?_)
  subst hc1 him1
  have htr : tr = feMul2Trace 0x0b58 0x06b8#32 0x048c#32 0 1 c0Sp outPtr aPtr bPtr
      (BitVec.ofNat 32 (callPc + sz)) (imemReadFe8 im₁ aPtr) (imemReadFe8 im₁ bPtr)
      (mul2HelperWords (imemReadFe8 im₁ aPtr).l4 (imemReadFe8 im₁ aPtr).l5
        (imemReadFe8 im₁ aPtr).l6 (imemReadFe8 im₁ aPtr).l7
        [(imemReadFe8 im₁ bPtr).l0, (imemReadFe8 im₁ bPtr).l1, (imemReadFe8 im₁ bPtr).l2,
         (imemReadFe8 im₁ bPtr).l3, (imemReadFe8 im₁ bPtr).l4, (imemReadFe8 im₁ bPtr).l5,
         (imemReadFe8 im₁ bPtr).l6, (imemReadFe8 im₁ bPtr).l7]) := by
    rw [← htr0]
    have hfa : imemReadFe8 im₁ aPtr = fe8OfNat a := by
      apply fe8_eq_of_val_eq
      rw [haVal, fe8OfNat_val a (haVal ▸ (imemReadFe8 im₁ aPtr).val_lt)]
    have hfb : imemReadFe8 im₁ bPtr = fe8OfNat b := by
      apply fe8_eq_of_val_eq
      rw [hbVal, fe8OfNat_val b (hbVal ▸ (imemReadFe8 im₁ bPtr).val_lt)]
    unfold c0Mul2Trace
    have hm := mul2HelperWords_eq_mul2HWords (imemReadFe8 im₁ aPtr) (imemReadFe8 im₁ bPtr)
    rw [haVal, hbVal] at hm
    exact (congr (congr (congrArg (feMul2Trace 0x0b58 0x06b8#32 0x048c#32 0 1 c0Sp outPtr aPtr bPtr
      (BitVec.ofNat 32 (callPc + sz))) hfa) hfb) hm).symm
  rw [htr]
  refine (feMul2_c0_exec (sp0 := c0Sp) (outPtr := outPtr) (aPtr := aPtr) (bPtr := bPtr)
    (ra := BitVec.ofNat 32 (callPc + sz)) (coreImemLoaded_of_imemMatchesImage 0 him)
    rfl rfl rfl (by exact hsp) rfl (by exact ha0) (by exact ha1) (by exact ha2)
    (by decide) (by decide) c0_stack_sp80 hout haLoc hbLoc
    (by simpa [c0Sp] using haDisj) (by simpa [c0Sp] using hbDisj)).conseq
    (fun _ _ h => h) fun c' im' h_pt => ?_
  rcases h_pt with ⟨_, hnt', hnp', hpc', _, _, hsp', hval', _, hag'⟩
  rw [c0_ret_pc_align hret] at hpc'
  have hag2 : ∀ w : Nat, w < 1024 → (w < 868 ∨ 888 ≤ w) →
      (w < outPtr.toNat / 4 ∨ outPtr.toNat / 4 + 8 ≤ w) →
      im'.readWord (BitVec.ofNat 10 w) = im₁.readWord (BitVec.ofNat 10 w) := by
    simpa [c0Sp] using hag'
  rw [haVal, hbVal] at hval'
  exact ⟨c0_imem_preserve_two him hag2 (by decide) hlo, hnt', hnp', hpc', hsp', hval', hag2⟩

theorem c0_call_feSqr {callPc sz : Nat} {ofs : Int64}
    (hjal : checkJalAt 0 callPc .ra ofs sz = true)
    (htgt : (BitVec.ofNat 32 callPc + ofs.toBitVec.setWidth 32) &&& ~~~1#32 = 0x08e8#32)
    (hret : (BitVec.ofNat 32 callPc + BitVec.ofNat 32 sz) &&& ~~~1#32 =
      BitVec.ofNat 32 (callPc + sz))
    {outPtr xPtr : BitVec 32} {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 0)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = BitVec.ofNat 32 callPc) (hsp : c₀.regs.get .sp = c0Sp)
    (ha0 : c₀.regs.get .a0 = outPtr) (ha1 : c₀.regs.get .a1 = xPtr)
    (hout : isCoreStackAddr 0 outPtr ∧ outPtr.toNat + 32 ≤ 0x1000) (hlo : 868 ≤ outPtr.toNat / 4)
    (hx : isLocalWordAddr xPtr ∧ xPtr.toNat + 32 ≤ 0x1000) :
    CoreObsIoExec 0
      ((BitVec.ofNat 32 callPc, none, .pure) ::
        feSqrCompactTrace 0x08e8 0x06b8#32 0x048c#32 c0Sp outPtr xPtr
          (BitVec.ofNat 32 (callPc + sz)))
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 0) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = BitVec.ofNat 32 (callPc + sz) ∧ c'.regs.get .sp = c0Sp ∧
        (imemReadFe8 im' outPtr).val = ecdh4Sqr (imemReadFe8 im₀ xPtr).val ∧
        (∀ w : Nat, w < 1024 → (w < 868 ∨ 888 ≤ w) →
          (w < outPtr.toNat / 4 ∨ outPtr.toNat / 4 + 8 ≤ w) →
          im'.readWord (BitVec.ofNat 10 w) = im₀.readWord (BitVec.ofNat 10 w))) := by
  let r₀ := SRegs.ofCore c₀
  have hc0 : r₀.toCore (BitVec.ofNat 32 callPc) = c₀ := by
    rw [← hpc]; exact SRegs.toCore_ofCore hnt hnp
  have hj := jalRaS_exec hjal r₀ im₀ (coreImemLoaded_of_imemMatchesImage 0 him) htgt hret
  refine (hj.conseq (fun c im ⟨hc, him0⟩ => ⟨hc.trans hc0.symm, him0⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨hc1, him1⟩ => ?_)
  subst hc1 him1
  refine (feSqr_c0_exec (sp0 := c0Sp) (outPtr := outPtr) (xPtr := xPtr)
    (ra := BitVec.ofNat 32 (callPc + sz)) (coreImemLoaded_of_imemMatchesImage 0 him)
    rfl rfl rfl (by exact hsp) rfl (by exact ha0) (by exact ha1)
    (by decide) (by decide) c0_stack_sp80 hout hx).conseq
    (fun _ _ h => h) fun c' im' h_pt => ?_
  rcases h_pt with ⟨_, hnt', hnp', hpc', _, _, hsp', hval', _, hag'⟩
  rw [c0_ret_pc_align hret] at hpc'
  have hag2 : ∀ w : Nat, w < 1024 → (w < 868 ∨ 888 ≤ w) →
      (w < outPtr.toNat / 4 ∨ outPtr.toNat / 4 + 8 ≤ w) →
      im'.readWord (BitVec.ofNat 10 w) = im₁.readWord (BitVec.ofNat 10 w) := by
    simpa [c0Sp] using hag'
  exact ⟨c0_imem_preserve_two him hag2 (by decide) hlo, hnt', hnp', hpc', hsp', hval', hag2⟩

theorem c0_call_feSub {callPc : Nat} {ofs : Int64}
    (hjal : checkJalAt 0 callPc .ra ofs 2 = true)
    (htgt : (BitVec.ofNat 32 callPc + ofs.toBitVec.setWidth 32) &&& ~~~1#32 = 0x0544#32)
    (hret : (BitVec.ofNat 32 callPc + 2#32) &&& ~~~1#32 = BitVec.ofNat 32 (callPc + 2))
    {outPtr xPtr yPtr : BitVec 32} {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 0)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = BitVec.ofNat 32 callPc) (hsp : c₀.regs.get .sp = c0Sp)
    (ha0 : c₀.regs.get .a0 = outPtr) (ha1 : c₀.regs.get .a1 = xPtr) (ha2 : c₀.regs.get .a2 = yPtr)
    (hout : isCoreStackAddr 0 outPtr ∧ outPtr.toNat + 32 ≤ 0x1000) (hlo : 868 ≤ outPtr.toNat / 4)
    (hx : isCoreStackAddr 0 xPtr ∧ xPtr.toNat + 32 ≤ 0x1000)
    (hy : isCoreStackAddr 0 yPtr ∧ yPtr.toNat + 32 ≤ 0x1000) :
    CoreObsIoExec 0
      ((BitVec.ofNat 32 callPc, none, .pure) ::
        feSubTrace 0x0544#32 0x04e8#32 outPtr xPtr yPtr (BitVec.ofNat 32 (callPc + 2)))
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 0) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = BitVec.ofNat 32 (callPc + 2) ∧ c'.regs.get .sp = c0Sp ∧
        (imemReadFe8 im' outPtr).val =
          ecdh4Sub (imemReadFe8 im₀ xPtr).val (imemReadFe8 im₀ yPtr).val ∧
        imemAgreeOutside im₀ im' (outPtr.toNat / 4) (outPtr.toNat / 4 + 8)) := by
  let r₀ := SRegs.ofCore c₀
  have hc0 : r₀.toCore (BitVec.ofNat 32 callPc) = c₀ := by
    rw [← hpc]; exact SRegs.toCore_ofCore hnt hnp
  have hj := jalRaS_exec hjal r₀ im₀ (coreImemLoaded_of_imemMatchesImage 0 him) htgt hret
  refine (hj.conseq (fun c im ⟨hc, him0⟩ => ⟨hc.trans hc0.symm, him0⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨hc1, him1⟩ => ?_)
  subst hc1 him1
  refine (feSub_c0_exec (outPtr := outPtr) (xPtr := xPtr) (yPtr := yPtr)
    (ra := BitVec.ofNat 32 (callPc + 2)) (coreImemLoaded_of_imemMatchesImage 0 him)
    rfl rfl rfl (by exact ha0) (by exact ha1) (by exact ha2) rfl hout hx hy).conseq
    (fun _ _ h => h) fun c' im' h_pt => ?_
  rcases h_pt with ⟨_, hnt', hnp', hpc', _, hsp', _, hval', _, hag'⟩
  rw [c0_ret_pc_align hret] at hpc'
  exact ⟨c0_imem_preserve him hag' hlo, hnt', hnp', hpc', hsp'.trans hsp, hval', hag'⟩

theorem c0_call_feDbl {callPc : Nat} {ofs : Int64}
    (hjal : checkJalAt 0 callPc .ra ofs 2 = true)
    (htgt : (BitVec.ofNat 32 callPc + ofs.toBitVec.setWidth 32) &&& ~~~1#32 = 0x0604#32)
    (hret : (BitVec.ofNat 32 callPc + 2#32) &&& ~~~1#32 = BitVec.ofNat 32 (callPc + 2))
    {outPtr xPtr : BitVec 32} {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 0)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = BitVec.ofNat 32 callPc) (hsp : c₀.regs.get .sp = c0Sp)
    (ha0 : c₀.regs.get .a0 = outPtr) (ha1 : c₀.regs.get .a1 = xPtr)
    (hout : isCoreStackAddr 0 outPtr ∧ outPtr.toNat + 32 ≤ 0x1000) (hlo : 868 ≤ outPtr.toNat / 4)
    (hx : isLocalWordAddr xPtr ∧ xPtr.toNat + 32 ≤ 0x1000) (hal : Fe8AliasOrDisj outPtr xPtr) :
    CoreObsIoExec 0
      ((BitVec.ofNat 32 callPc, none, .pure) :: feDblTrace 0x0604 outPtr xPtr)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 0) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = BitVec.ofNat 32 (callPc + 2) ∧ c'.regs.get .sp = c0Sp ∧
        (imemReadFe8 im' outPtr).val = ecdh4Dbl (imemReadFe8 im₀ xPtr).val ∧
        imemAgreeOutside im₀ im' (outPtr.toNat / 4) (outPtr.toNat / 4 + 8)) := by
  let r₀ := SRegs.ofCore c₀
  have hc0 : r₀.toCore (BitVec.ofNat 32 callPc) = c₀ := by
    rw [← hpc]; exact SRegs.toCore_ofCore hnt hnp
  have hj := jalRaS_exec hjal r₀ im₀ (coreImemLoaded_of_imemMatchesImage 0 him) htgt hret
  refine (hj.conseq (fun c im ⟨hc, him0⟩ => ⟨hc.trans hc0.symm, him0⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨hc1, him1⟩ => ?_)
  subst hc1 him1
  refine (feDbl_exec c0_feDbl_cert (outPtr := outPtr) (xPtr := xPtr)
    (ra := BitVec.ofNat 32 (callPc + 2)) (coreImemLoaded_of_imemMatchesImage 0 him)
    rfl rfl rfl (by exact ha0) (by exact ha1) rfl hout hx hal).conseq
    (fun _ _ h => h) fun c' im' h_pt => ?_
  rcases h_pt with ⟨_, hnt', hnp', hpc', hpres, hval', _, hag'⟩
  rw [c0_ret_pc_align hret] at hpc'
  exact ⟨c0_imem_preserve him hag' hlo, hnt', hnp', hpc',
    (hpres .sp (by decide) (by simp)).trans hsp, hval', hag'⟩

theorem c0_call_copy8 {callPc : Nat} {ofs : Int64}
    (hjal : checkJalAt 0 callPc .ra ofs 2 = true)
    (htgt : (BitVec.ofNat 32 callPc + ofs.toBitVec.setWidth 32) &&& ~~~1#32 = 0x0480#32)
    (hret : (BitVec.ofNat 32 callPc + 2#32) &&& ~~~1#32 = BitVec.ofNat 32 (callPc + 2))
    {src dst : BitVec 32} {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 0)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = BitVec.ofNat 32 callPc) (hsp : c₀.regs.get .sp = c0Sp)
    (ha0 : c₀.regs.get .a0 = src) (ha1 : c₀.regs.get .a1 = dst)
    (hsrc : isLocalWordAddr src ∧ src.toNat + 32 ≤ 0x1000)
    (hdst : isCoreStackAddr 0 dst ∧ dst.toNat + 32 ≤ 0x1000) (hlo : 868 ≤ dst.toNat / 4)
    (hdisj : src.toNat / 4 + 8 ≤ dst.toNat / 4 ∨ dst.toNat / 4 + 8 ≤ src.toNat / 4) :
    CoreObsIoExec 0
      ((BitVec.ofNat 32 callPc, none, .pure) :: copy8Trace 0x0480 0x0cfc src dst)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 0) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = BitVec.ofNat 32 (callPc + 2) ∧ c'.regs.get .sp = c0Sp ∧
        (imemReadFe8 im' dst).val = (imemReadFe8 im₀ src).val ∧
        imemAgreeOutside im₀ im' (dst.toNat / 4) (dst.toNat / 4 + 8)) := by
  let r₀ := SRegs.ofCore c₀
  have hc0 : r₀.toCore (BitVec.ofNat 32 callPc) = c₀ := by
    rw [← hpc]; exact SRegs.toCore_ofCore hnt hnp
  have hj := jalRaS_exec hjal r₀ im₀ (coreImemLoaded_of_imemMatchesImage 0 him) htgt hret
  refine (hj.conseq (fun c im ⟨hc, him0⟩ => ⟨hc.trans hc0.symm, him0⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨hc1, him1⟩ => ?_)
  subst hc1 him1
  refine (copy8_exec c0_copy8_cert (src := src) (dst := dst)
    (ra := BitVec.ofNat 32 (callPc + 2)) (coreImemLoaded_of_imemMatchesImage 0 him)
    rfl rfl rfl (by exact ha0) (by exact ha1) rfl hsrc hdst hdisj).conseq
    (fun _ _ h => h) fun c' im' h_pt => ?_
  rcases h_pt with ⟨_, hnt', hnp', hpc', hpres, hrw, hag'⟩
  rw [c0_ret_pc_align hret] at hpc'
  exact ⟨c0_imem_preserve him hag' hlo, hnt', hnp', hpc',
    (hpres .sp (by decide) (by simp)).trans hsp,
    congrArg Fe8.val (c0_readFe8_eq_of_readWords_eq hrw), hag'⟩

theorem c0_call_cmov8 {callPc : Nat} {ofs : Int64}
    (hjal : checkJalAt 0 callPc .ra ofs 2 = true)
    (htgt : (BitVec.ofNat 32 callPc + ofs.toBitVec.setWidth 32) &&& ~~~1#32 = 0x0486#32)
    (hret : (BitVec.ofNat 32 callPc + 2#32) &&& ~~~1#32 = BitVec.ofNat 32 (callPc + 2))
    {dst src mask : BitVec 32} {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 0)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = BitVec.ofNat 32 callPc) (hsp : c₀.regs.get .sp = c0Sp)
    (ha0 : c₀.regs.get .a0 = dst) (ha1 : c₀.regs.get .a1 = src) (ht0 : c₀.regs.get .t0 = mask)
    (hmask : mask = 0#32 ∨ mask = 0xffffffff#32)
    (hdst : isCoreStackAddr 0 dst ∧ dst.toNat + 32 ≤ 0x1000) (hlo : 868 ≤ dst.toNat / 4)
    (hsrc : isLocalWordAddr src ∧ src.toNat + 32 ≤ 0x1000)
    (hdisj : dst.toNat / 4 + 8 ≤ src.toNat / 4 ∨ src.toNat / 4 + 8 ≤ dst.toNat / 4) :
    CoreObsIoExec 0
      ((BitVec.ofNat 32 callPc, none, .pure) :: cmov8Trace 0x0486 0x0d0c dst src)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 0) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = BitVec.ofNat 32 (callPc + 2) ∧ c'.regs.get .sp = c0Sp ∧
        RegsPreservedExcept c₀ c' [.ra, .a0, .a1, .a2, .a3, .a4] ∧
        (imemReadFe8 im' dst).val =
          (if mask = 0#32 then (imemReadFe8 im₀ dst).val else (imemReadFe8 im₀ src).val) ∧
        imemAgreeOutside im₀ im' (dst.toNat / 4) (dst.toNat / 4 + 8)) := by
  let r₀ := SRegs.ofCore c₀
  have hc0 : r₀.toCore (BitVec.ofNat 32 callPc) = c₀ := by
    rw [← hpc]; exact SRegs.toCore_ofCore hnt hnp
  have hj := jalRaS_exec hjal r₀ im₀ (coreImemLoaded_of_imemMatchesImage 0 him) htgt hret
  refine (hj.conseq (fun c im ⟨hc, him0⟩ => ⟨hc.trans hc0.symm, him0⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨hc1, him1⟩ => ?_)
  subst hc1 him1
  refine (cmov8_exec c0_cmov8_cert (dst := dst) (src := src) (mask := mask)
    (ra := BitVec.ofNat 32 (callPc + 2)) (coreImemLoaded_of_imemMatchesImage 0 him)
    rfl rfl rfl (by exact ha0) (by exact ha1) (by exact ht0) rfl hmask hdst hsrc hdisj).conseq
    (fun _ _ h => h) fun c' im' h_pt => ?_
  rcases h_pt with ⟨_, hnt', hnp', hpc', hpres, hrw, hag'⟩
  rw [c0_ret_pc_align hret] at hpc'
  have hval' : (imemReadFe8 im' dst).val =
      if mask = 0#32 then (imemReadFe8 im₁ dst).val else (imemReadFe8 im₁ src).val := by
    by_cases hm : mask = 0#32
    · simp only [hm, ↓reduceIte] at hrw ⊢
      exact congrArg Fe8.val (c0_readFe8_eq_of_readWords_eq hrw)
    · simp only [hm, ↓reduceIte] at hrw ⊢
      exact congrArg Fe8.val (c0_readFe8_eq_of_readWords_eq hrw)
  have hpr : RegsPreservedExcept c₀ c' [.ra, .a0, .a1, .a2, .a3, .a4] := by
    intro r hr hnin
    have h1 := hpres r hr (fun hm => hnin (List.mem_cons_of_mem .ra hm))
    have hneRa : r ≠ .ra := fun heq => hnin (heq ▸ List.mem_cons_self ..)
    have h2 : ({ r₀ with ra := BitVec.ofNat 32 (callPc + 2) }.toCore 0x0486#32).regs.get r =
        c₀.regs.get r := by
      cases r <;> first | exact absurd rfl hneRa | rfl | exact absurd hr (by decide)
    exact h1.trans h2
  exact ⟨c0_imem_preserve him hag' hlo, hnt', hnp', hpc',
    (hpr .sp (by decide) (by simp)).trans hsp, hpr, hval', hag'⟩

theorem c0_call_zeroW {callPc : Nat} {ofs : Int64}
    (hjal : checkJalAt 0 callPc .ra ofs 4 = true)
    (htgt : (BitVec.ofNat 32 callPc + ofs.toBitVec.setWidth 32) &&& ~~~1#32 = 0x0d24#32)
    (hret : (BitVec.ofNat 32 callPc + 4#32) &&& ~~~1#32 = BitVec.ofNat 32 (callPc + 4))
    {dstPtr : BitVec 32} {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 0)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = BitVec.ofNat 32 callPc) (hsp : c₀.regs.get .sp = c0Sp)
    (ha0 : c₀.regs.get .a0 = dstPtr) (ha1 : c₀.regs.get .a1 = 8#32)
    (hdst : isCoreStackAddr 0 dstPtr ∧ dstPtr.toNat + 32 ≤ 0x1000) (hlo : 868 ≤ dstPtr.toNat / 4) :
    CoreObsIoExec 0
      ((BitVec.ofNat 32 callPc, none, .pure) ::
        zeroWTrace 0x0d24#32 dstPtr (BitVec.ofNat 32 (callPc + 4)) 8)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 0) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = BitVec.ofNat 32 (callPc + 4) ∧ c'.regs.get .sp = c0Sp ∧
        (imemReadFe8 im' dstPtr).val = 0 ∧
        imemAgreeOutside im₀ im' (dstPtr.toNat / 4) (dstPtr.toNat / 4 + 8)) := by
  let r₀ := SRegs.ofCore c₀
  have hc0 : r₀.toCore (BitVec.ofNat 32 callPc) = c₀ := by
    rw [← hpc]; exact SRegs.toCore_ofCore hnt hnp
  have hj := jalRaS_exec hjal r₀ im₀ (coreImemLoaded_of_imemMatchesImage 0 him) htgt hret
  refine (hj.conseq (fun c im ⟨hc, him0⟩ => ⟨hc.trans hc0.symm, him0⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨hc1, him1⟩ => ?_)
  subst hc1 him1
  refine (zeroW_c0_exec (dstPtr := dstPtr) (ra := BitVec.ofNat 32 (callPc + 4)) (n := 8)
    (coreImemLoaded_of_imemMatchesImage 0 him) rfl rfl rfl (by exact ha0) (by exact ha1) rfl
    (by decide) hdst).conseq
    (fun _ _ h => h) fun c' im' h_pt => ?_
  rcases h_pt with ⟨_, hnt', hnp', hpc', hsp', _, hrw, hag'⟩
  rw [c0_ret_pc_align hret] at hpc'
  exact ⟨c0_imem_preserve him hag' hlo, hnt', hnp', hpc', hsp'.trans hsp,
    c0_readFe8_of_zeroW hrw, hag'⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio
