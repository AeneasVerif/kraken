/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.Core3Parts
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.Core2Parts

/-!
# Core 3 Subroutine Call Helpers & Stack Framing (`Ecdh4Bio.Core3CallKit`)

Reusable `jalRaS_exec` + `*_exec` combined call lemmas and `c3Sp = 0x0e60#32` stack-address
framing lemmas for `Core3DblMadd`, `Core3PreDriver`, and `Core3Driver`.
Includes `c3_call_syncAll` with exact `{920, 924}` write footprint so `c3IterAddr` (`921`),
`c3CntAddr` (`922`), and `c3RaAddr` (`923`) are preserved across `sync_all_c3`.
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

theorem c3_writeWord_agree (im : Imem) (w : Nat) (v : BitVec 32) (hw : w < 1024) :
    imemAgreeOutside im (im.writeWord (BitVec.ofNat 10 w) v) w (w + 1) := by
  intro w' hw' hout
  apply WordMem.readWord_writeWord_ne
  intro heq
  have := congrArg BitVec.toNat heq
  simp [BitVec.toNat_ofNat] at this; omega

theorem c3_readFe8_of_words {im : Imem} {p : BitVec 32} {n : Nat}
    (hw : imemReadWords im p 8 = w8OfNat n) (hn : n < 2 ^ 256) :
    (imemReadFe8 im p).val = n :=
  c2_readFe8_of_readWords hw hn

theorem c3_readFe8_eq_of_readWords_eq {im₀ im₁ : Imem} {p q : BitVec 32}
    (h : imemReadWords im₁ p 8 = imemReadWords im₀ q 8) :
    imemReadFe8 im₁ p = imemReadFe8 im₀ q := by
  apply fe8_eq_of_val_eq
  rw [fe8_val_eq_ecdh4WordsVal, fe8_val_eq_ecdh4WordsVal, imemReadFe8_toList, imemReadFe8_toList, h]

theorem c3_readFe8_of_agree {im₀ im₁ : Imem} {lo hi : Nat} {p : BitVec 32}
    (hag : imemAgreeOutside im₀ im₁ lo hi)
    (hpAl : p.toNat % 4 = 0) (hpFit : p.toNat + 32 ≤ 0x1000)
    (hdisj : p.toNat / 4 + 8 ≤ lo ∨ hi ≤ p.toNat / 4) :
    (imemReadFe8 im₁ p).val = (imemReadFe8 im₀ p).val :=
  congrArg Fe8.val (imemReadFe8_of_agreeOutside hag hpAl hpFit hdisj)

theorem c3_readFe8_of_two {im₀ im₁ : Imem} {lo1 hi1 lo2 hi2 : Nat} {p : BitVec 32}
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
    have h0 := hrw 0 (by decide); have h1 := hrw 1 (by decide)
    have h2 := hrw 2 (by decide); have h3 := hrw 3 (by decide)
    have h4 := hrw 4 (by decide); have h5 := hrw 5 (by decide)
    have h6 := hrw 6 (by decide); have h7 := hrw 7 (by decide)
    simp only [Nat.mul_zero, BitVec.add_zero] at h0
    rw [h0, h1, h2, h3, h4, h5, h6, h7]
  exact congrArg Fe8.val hfe

theorem c3_readFe8_of_range {im₀ im₁ : Imem} {p : BitVec 32}
    (hpAl : p.toNat % 4 = 0) (hpFit : p.toNat + 32 ≤ 0x1000)
    (h : ∀ j < 8, im₁.readWord (BitVec.ofNat 10 (p.toNat / 4 + j)) =
      im₀.readWord (BitVec.ofNat 10 (p.toNat / 4 + j))) :
    (imemReadFe8 im₁ p).val = (imemReadFe8 im₀ p).val := by
  have hrw : ∀ k < 8,
      im₁.readWord (BitVec.ofNat 10 ((p + BitVec.ofNat 32 (4 * k)).toNat / 4)) =
      im₀.readWord (BitVec.ofNat 10 ((p + BitVec.ofNat 32 (4 * k)).toNat / 4)) := by
    intro k hk
    have hidx : (p + BitVec.ofNat 32 (4 * k)).toNat / 4 = p.toNat / 4 + k := by
      rw [bv32_add_const_toNat (by omega)]; omega
    rw [hidx]; exact h k hk
  have hfe : imemReadFe8 im₁ p = imemReadFe8 im₀ p := by
    unfold imemReadFe8
    have h0 := hrw 0 (by decide); have h1 := hrw 1 (by decide)
    have h2 := hrw 2 (by decide); have h3 := hrw 3 (by decide)
    have h4 := hrw 4 (by decide); have h5 := hrw 5 (by decide)
    have h6 := hrw 6 (by decide); have h7 := hrw 7 (by decide)
    simp only [Nat.mul_zero, BitVec.add_zero] at h0
    rw [h0, h1, h2, h3, h4, h5, h6, h7]
  exact congrArg Fe8.val hfe

theorem c3_ret_pc_align {callPc sz : Nat}
    (hret : (BitVec.ofNat 32 callPc + BitVec.ofNat 32 sz) &&& ~~~1#32 =
      BitVec.ofNat 32 (callPc + sz)) :
    BitVec.ofNat 32 (callPc + sz) &&& ~~~1#32 = BitVec.ofNat 32 (callPc + sz) := by
  rw [← hret]
  simpa [BitVec.and_self] using BitVec.and_assoc
    (BitVec.ofNat 32 callPc + BitVec.ofNat 32 sz) (~~~1#32) (~~~1#32)

theorem c3_htbl_ptr_calc {idx : Nat} (hi : idx < 6) :
    c3Sp + ((BitVec.ofNat 32 idx + BitVec.setWidth 32 (1 : Int64).toBitVec) <<<
      (5 : Int64).toBitVec.toNat) = c3Htbl idx := by
  have h5 : (5 : Int64).toBitVec.toNat = 5 := by decide +kernel
  have h1 : BitVec.setWidth 32 (1 : Int64).toBitVec = 1#32 := by decide +kernel
  rw [h5, h1]
  have h2 : (BitVec.ofNat 32 idx + 1#32) <<< (5 : Nat) = BitVec.ofNat 32 (32 + 32 * idx) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : idx < 2 ^ 32), Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : idx + 1 < 2 ^ 32), Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by omega : (idx + 1) * 2 ^ 5 < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : 32 + 32 * idx < 2 ^ 32)]
    omega
  rw [h2]
  unfold c3Sp c3Htbl
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by decide : 0x0e60 < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : 32 + 32 * idx < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : 0x0e60 + (32 + 32 * idx) < 2 ^ 32),
    Nat.mod_eq_of_lt (by decide : 0x0e80 < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : 32 * idx < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : 0x0e80 + 32 * idx < 2 ^ 32)]
  omega

theorem c3_htbl_ne_disj {i j : Nat} (hi : i < 6) (hj : j < 6) (hne : i ≠ j) :
    (c3Htbl i).toNat / 4 + 8 ≤ (c3Htbl j).toNat / 4 ∨
    (c3Htbl j).toNat / 4 + 8 ≤ (c3Htbl i).toNat / 4 := by
  have h1 := c3_htbl_toNat hi; have h2 := c3_htbl_toNat hj; omega

theorem c3_ev_nz (ev : BitVec 32) (b : Fin 3)
    (h : ev = 4#32 ∨ ev = 8#32 ∨ ev = 16#32 ∨ ev = 32#32 ∨ ev = 64#32 ∨ ev = 128#32) :
    (ev <<< bankSh b) ≠ 0#32 := by
  have hb : b = 0 ∨ b = 1 ∨ b = 2 := by
    rcases b with ⟨n, hn⟩
    match n, hn with
    | 0, _ => exact .inl rfl
    | 1, _ => exact .inr (.inl rfl)
    | 2, _ => exact .inr (.inr rfl)
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> decide

theorem c3_evSet_mask24 (ev32 : BitVec 32) (ev24 : BitVec 24) (b : Fin 3)
    (h : (ev32 = 4#32 ∧ ev24 = 4#24) ∨ (ev32 = 8#32 ∧ ev24 = 8#24) ∨
      (ev32 = 16#32 ∧ ev24 = 16#24) ∨ (ev32 = 32#32 ∧ ev24 = 32#24) ∨
      (ev32 = 64#32 ∧ ev24 = 64#24)) :
    (ev32 <<< bankSh b).setWidth 24 = ev24 <<< bankSh b := by
  rcases fin3_cases b with rfl | rfl | rfl <;>
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

/-! ## 2. Exact `{920, 924}` `syncAllC3` Certificate & Combined Call Helpers -/

private theorem c3_syncAll_cert :
    decodeSLBlock4 3 0x042c 2 = some
      [(0x042c, .sw .ra .sp 16, 2), (0x042e, .imm .addi .a3 .x0 64, 4)] ∧
    checkJalAt 3 0x0432 .ra (-66) 2 = true ∧
    decodeSLBlock4 3 0x0434 1 = some [(0x0434, .imm .addi .a3 .x0 128, 4)] ∧
    checkJalAt 3 0x0438 .ra (-84) 2 = true ∧
    decodeSLBlock4 3 0x043a 1 = some [(0x043a, .lw .ra .sp 16, 2)] ∧
    checkJalAt 3 0x043c .x0 (-64) 2 = true := by decide +kernel

private theorem bv32_neg66_i64 :
    (0x0432#32 + BitVec.setWidth 32 (-66 : Int64).toBitVec) &&& ~~~1#32 = 0x03f0#32 := by
  decide +kernel
private theorem bv32_neg84_i64 :
    (0x0438#32 + BitVec.setWidth 32 (-84 : Int64).toBitVec) &&& ~~~1#32 = 0x03e4#32 := by
  decide +kernel
private theorem bv32_neg64_i64 :
    (0x043c#32 + BitVec.setWidth 32 (-64 : Int64).toBitVec) &&& ~~~1#32 = 0x03fc#32 := by
  decide +kernel

theorem c3_syncAll_exact (b : Fin 3) (ra : BitVec 32) {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 3)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = 0x042c#32) (hsp : c₀.regs.get .sp = c3Sp) (hra : c₀.regs.get .ra = ra)
    (hsh : im₀.readWord (BitVec.ofNat 10 920) = BitVec.ofNat 32 (bankSh b)) :
    CoreObsIoExec 3 (syncAllC3Trace c3Sp (bankSh b))
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 3) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = (ra &&& ~~~1#32) ∧ c'.regs.get .sp = c3Sp ∧
        im'.readWord (BitVec.ofNat 10 920) = BitVec.ofNat 32 (bankSh (nextBank3 b)) ∧
        (∀ w : Nat, w < 1024 → w ≠ 920 → w ≠ 924 →
          im'.readWord (BitVec.ofNat 10 w) = im₀.readWord (BitVec.ofNat 10 w))) := by
  unfold syncAllC3Trace
  simp only [List.cons_append, List.nil_append, List.append_assoc]
  let r₀ := SRegs.ofCore c₀
  have hc0 : r₀.toCore 0x042c#32 = c₀ := by rw [← hpc]; exact SRegs.toCore_ofCore hnt hnp
  have hsp0 : r₀.sp = c3Sp := hsp
  have hra0 : r₀.ra = ra := hra
  have hb0 := (coreObsIoExec_of_slBlock4S c3_syncAll_cert.1 r₀ im₀ []
    (coreImemLoaded_of_imemMatchesImage 3 him) (by
      simp only [SLBlock4PreS, Mini4PreS, SRegs.get, hsp0, isCoreStackAddr, coreStackBase]
      decide)).1
  dsimp only [evalSLBlock4S, execMini4S, slBlockEndPc, evalImmOp4, SRegs.get, SRegs.set] at hb0
  rw [hsp0, hra0,
    show c3Sp + BitVec.setWidth 32 (16 : Int64).toBitVec = c3Sp + 16#32 by decide,
    show BitVec.extractLsb' 2 10 (c3Sp + 16#32) = BitVec.ofNat 10 924 by decide,
    show 0#32 + BitVec.setWidth 32 (64 : Int64).toBitVec = 64#32 by decide] at hb0
  let im1 := im₀.writeWord (BitVec.ofNat 10 924) ra
  have hag1 := c3_writeWord_agree im₀ 924 ra (by decide)
  have him1 : ImemMatchesImage im1 (imgOfCore 3) := c3_imem_preserve him hag1 (by decide)
  refine (hb0.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc0.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨hc1, him1Eq⟩ => ?_)
  subst hc1; rw [him1Eq]
  refine (jalRaS_exec c3_syncAll_cert.2.1 { r₀ with sp := c3Sp, ra := ra, a3 := 64#32 } im1
    (coreImemLoaded_of_imemMatchesImage 3 him1) (tgtPc := 0x03f0) bv32_neg66_i64 (by decide)).trans
    (coreObsIoExec_pointwise fun c₂ im₂ ⟨hc2, him2⟩ => ?_)
  subst hc2; rw [him2]
  have hsh1 : im1.readWord (BitVec.ofNat 10 920) = BitVec.ofNat 32 (bankSh b) :=
    (hag1 920 (by decide) (.inl (by decide))).trans hsh
  refine (evSet_of_cert c3_evSet_cert (sp0 := c3Sp) (evConst := 64#32) (ra := 0x0434#32)
    (sh := bankSh b) (coreImemLoaded_of_imemMatchesImage 3 him1) rfl rfl rfl rfl rfl rfl
    (c3_local_of_stack c3_stack_sh) hsh1 (bankSh_lt32 b)).trans
    (coreObsIoExec_pointwise fun c₃ im₃ ⟨him3Eq, _, hnt3, hnp3, hpc3, hpr3⟩ => ?_)
  subst him3Eq
  have hpc3' : c₃.pc = 0x0434#32 := by rw [hpc3]; decide
  have hsp3 : c₃.regs.get .sp = c3Sp := hpr3 .sp (by decide) (by simp)
  let r₃ := SRegs.ofCore c₃
  have hc3 : r₃.toCore 0x0434#32 = c₃ := by rw [← hpc3']; exact SRegs.toCore_ofCore hnt3 hnp3
  have hb3 := (coreObsIoExec_of_slBlock4S c3_syncAll_cert.2.2.1 r₃ im1 []
    (coreImemLoaded_of_imemMatchesImage 3 him1) (by simp [SLBlock4PreS, Mini4PreS])).1
  dsimp only [evalSLBlock4S, execMini4S, slBlockEndPc, evalImmOp4, SRegs.get, SRegs.set] at hb3
  rw [show 0#32 + BitVec.setWidth 32 (128 : Int64).toBitVec = 128#32 by decide] at hb3
  refine (hb3.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc3.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₄ im₄ ⟨hc4, him4⟩ => ?_)
  subst hc4; rw [him4]
  refine (jalRaS_exec c3_syncAll_cert.2.2.2.1 { r₃ with a3 := 128#32 } im1
    (coreImemLoaded_of_imemMatchesImage 3 him1) (tgtPc := 0x03e4) bv32_neg84_i64 (by decide)).trans
    (coreObsIoExec_pointwise fun c₅ im₅ ⟨hc5, him5⟩ => ?_)
  subst hc5; rw [him5]
  refine (evWait_of_cert c3_evWait_cert (sp0 := c3Sp) (evConst := 128#32) (ra := 0x043a#32)
    (sh := bankSh b) (coreImemLoaded_of_imemMatchesImage 3 him1) rfl rfl rfl (by exact hsp3) rfl rfl
    (c3_local_of_stack c3_stack_sh) hsh1 (bankSh_lt32 b)
    (c3_ev_nz 128#32 b (.inr (.inr (.inr (.inr (.inr rfl))))))).trans
    (coreObsIoExec_pointwise fun c₆ im₆ ⟨him6Eq, _, hnt6, hnp6, hpc6, hpr6⟩ => ?_)
  subst him6Eq
  have hpc6' : c₆.pc = 0x043a#32 := by rw [hpc6]; decide
  have hsp6 : c₆.regs.get .sp = c3Sp := (hpr6 .sp (by decide) (by simp)).trans hsp3
  let r₆ := SRegs.ofCore c₆
  have hc6 : r₆.toCore 0x043a#32 = c₆ := by rw [← hpc6']; exact SRegs.toCore_ofCore hnt6 hnp6
  have hsp6' : r₆.sp = c3Sp := hsp6
  have hra1 : im1.readWord (BitVec.ofNat 10 924) = ra := WordMem.readWord_writeWord_same ..
  have hb6 := (coreObsIoExec_of_slBlock4S c3_syncAll_cert.2.2.2.2.1 r₆ im1 []
    (coreImemLoaded_of_imemMatchesImage 3 him1) (by
      simp only [SLBlock4PreS, Mini4PreS, SRegs.get, hsp6', isLocalWordAddr]
      decide)).1
  dsimp only [evalSLBlock4S, execMini4S, slBlockEndPc, SRegs.get, SRegs.set] at hb6
  rw [hsp6', show c3Sp + BitVec.setWidth 32 (16 : Int64).toBitVec = c3Sp + 16#32 by decide,
    show BitVec.extractLsb' 2 10 (c3Sp + 16#32) = BitVec.ofNat 10 924 by decide, hra1] at hb6
  refine (hb6.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc6.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₇ im₇ ⟨hc7, him7⟩ => ?_)
  subst hc7; rw [him7]
  refine (jal0S_exec c3_syncAll_cert.2.2.2.2.2 { r₆ with sp := c3Sp, ra := ra } im1
    (coreImemLoaded_of_imemMatchesImage 3 him1) (tgtPc := 0x03fc) bv32_neg64_i64).trans
    (coreObsIoExec_pointwise fun c₈ im₈ ⟨hc8, him8⟩ => ?_)
  subst hc8; rw [him8]
  refine (c3AdvSetA_c3_exec (sp0 := c3Sp) (ra := ra) (sh := bankSh b)
    (coreImemLoaded_of_imemMatchesImage 3 him1) rfl rfl rfl rfl rfl c3_stack_sh hsh1
    (bankSh_ok b)).conseq (fun _ _ h => h)
    fun c' im' ⟨_, hnt', hnp', hpc', hpr', hsh', hag'⟩ => ?_
  rw [nextBank_eq_bankSh] at hsh'
  exact ⟨c3_imem_preserve him1 hag' (by decide), hnt', hnp', hpc',
    hpr' .sp (by decide) (by simp), hsh', fun w hw hne0 hne4 =>
      (hag' w hw (by change w < 920 ∨ 921 ≤ w; omega)).trans (hag1 w hw (by omega))⟩

theorem c3_call_syncAll {callPc : Nat} {ofs : Int64}
    (hjal : checkJalAt 3 callPc .ra ofs 2 = true)
    (htgt : (BitVec.ofNat 32 callPc + ofs.toBitVec.setWidth 32) &&& ~~~1#32 = 0x042c#32)
    (hret : (BitVec.ofNat 32 callPc + 2#32) &&& ~~~1#32 = BitVec.ofNat 32 (callPc + 2))
    (b : Fin 3) {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 3)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = BitVec.ofNat 32 callPc) (hsp : c₀.regs.get .sp = c3Sp)
    (hsh : im₀.readWord (BitVec.ofNat 10 920) = BitVec.ofNat 32 (bankSh b)) :
    CoreObsIoExec 3
      ((BitVec.ofNat 32 callPc, none, .pure) :: syncAllC3Trace c3Sp (bankSh b))
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 3) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = BitVec.ofNat 32 (callPc + 2) ∧ c'.regs.get .sp = c3Sp ∧
        im'.readWord (BitVec.ofNat 10 920) = BitVec.ofNat 32 (bankSh (nextBank3 b)) ∧
        (∀ w : Nat, w < 1024 → w ≠ 920 → w ≠ 924 →
          im'.readWord (BitVec.ofNat 10 w) = im₀.readWord (BitVec.ofNat 10 w))) := by
  let r₀ := SRegs.ofCore c₀
  have hc0 : r₀.toCore (BitVec.ofNat 32 callPc) = c₀ := by
    rw [← hpc]; exact SRegs.toCore_ofCore hnt hnp
  have hj := jalRaS_exec hjal r₀ im₀ (coreImemLoaded_of_imemMatchesImage 3 him) htgt hret
  refine (hj.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc0.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨hc1, him1⟩ => ?_)
  subst hc1; rw [him1]
  refine (c3_syncAll_exact b (BitVec.ofNat 32 (callPc + 2)) him rfl rfl rfl (by exact hsp) rfl
    hsh).conseq (fun _ _ h => h) fun c' im' ⟨him', hnt', hnp', hpc', hsp', hsh', hag'⟩ => ?_
  rw [c3_ret_pc_align hret] at hpc'
  exact ⟨him', hnt', hnp', hpc', hsp', hsh', hag'⟩

theorem c3_call_advSetA {callPc : Nat} {ofs : Int64}
    (hjal : checkJalAt 3 callPc .ra ofs 2 = true)
    (htgt : (BitVec.ofNat 32 callPc + ofs.toBitVec.setWidth 32) &&& ~~~1#32 = 0x03fc#32)
    (hret : (BitVec.ofNat 32 callPc + 2#32) &&& ~~~1#32 = BitVec.ofNat 32 (callPc + 2))
    (b : Fin 3) {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 3)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = BitVec.ofNat 32 callPc) (hsp : c₀.regs.get .sp = c3Sp)
    (hsh : im₀.readWord (BitVec.ofNat 10 920) = BitVec.ofNat 32 (bankSh b)) :
    CoreObsIoExec 3
      ((BitVec.ofNat 32 callPc, none, .pure) :: c3AdvSetATrace 0x03fc c3Sp (bankSh b))
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 3) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = BitVec.ofNat 32 (callPc + 2) ∧ c'.regs.get .sp = c3Sp ∧
        im'.readWord (BitVec.ofNat 10 920) = BitVec.ofNat 32 (bankSh (nextBank3 b)) ∧
        imemAgreeOutside im₀ im' 920 921) := by
  let r₀ := SRegs.ofCore c₀
  have hc0 : r₀.toCore (BitVec.ofNat 32 callPc) = c₀ := by
    rw [← hpc]; exact SRegs.toCore_ofCore hnt hnp
  have hj := jalRaS_exec hjal r₀ im₀ (coreImemLoaded_of_imemMatchesImage 3 him) htgt hret
  refine (hj.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc0.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨hc1, him1⟩ => ?_)
  subst hc1; rw [him1]
  refine (c3AdvSetA_c3_exec (sp0 := c3Sp) (ra := BitVec.ofNat 32 (callPc + 2)) (sh := bankSh b)
    (coreImemLoaded_of_imemMatchesImage 3 him) rfl rfl rfl (by exact hsp) rfl c3_stack_sh
    hsh (bankSh_ok b)).conseq (fun _ _ h => h)
    fun c' im' ⟨_, hnt', hnp', hpc', hpr', hsh', hag'⟩ => ?_
  rw [c3_ret_pc_align hret] at hpc'
  rw [nextBank_eq_bankSh] at hsh'
  exact ⟨c3_imem_preserve him hag' (by decide), hnt', hnp', hpc',
    (hpr' .sp (by decide) (by simp)).trans hsp, hsh', hag'⟩

theorem c3_call_evWait {callPc : Nat} {ofs : Int64}
    (hjal : checkJalAt 3 callPc .ra ofs 2 = true)
    (htgt : (BitVec.ofNat 32 callPc + ofs.toBitVec.setWidth 32) &&& ~~~1#32 = 0x03e4#32)
    (hret : (BitVec.ofNat 32 callPc + 2#32) &&& ~~~1#32 = BitVec.ofNat 32 (callPc + 2))
    (evConst : BitVec 32) (b : Fin 3) (hnz : (evConst <<< bankSh b) ≠ 0#32)
    {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 3)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = BitVec.ofNat 32 callPc) (hsp : c₀.regs.get .sp = c3Sp)
    (ha3 : c₀.regs.get .a3 = evConst)
    (hsh : im₀.readWord (BitVec.ofNat 10 920) = BitVec.ofNat 32 (bankSh b)) :
    CoreObsIoExec 3
      ((BitVec.ofNat 32 callPc, none, .pure) ::
        evWaitTrace 0x03e4 c3ShAddr (evConst <<< bankSh b))
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        im' = im₀ ∧ ImemMatchesImage im' (imgOfCore 3) ∧ c'.trapped = false ∧
        c'.pendingWb = none ∧ c'.pc = BitVec.ofNat 32 (callPc + 2) ∧ c'.regs.get .sp = c3Sp) := by
  let r₀ := SRegs.ofCore c₀
  have hc0 : r₀.toCore (BitVec.ofNat 32 callPc) = c₀ := by
    rw [← hpc]; exact SRegs.toCore_ofCore hnt hnp
  have hj := jalRaS_exec hjal r₀ im₀ (coreImemLoaded_of_imemMatchesImage 3 him) htgt hret
  refine (hj.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc0.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨hc1, him1⟩ => ?_)
  subst hc1; rw [him1]
  refine (evWait_of_cert c3_evWait_cert (sp0 := c3Sp) (evConst := evConst)
    (ra := BitVec.ofNat 32 (callPc + 2)) (sh := bankSh b)
    (coreImemLoaded_of_imemMatchesImage 3 him) rfl rfl rfl (by exact hsp) (by exact ha3) rfl
    (c3_local_of_stack c3_stack_sh) hsh (bankSh_lt32 b) hnz).conseq
    (fun _ _ h => h) fun c' im' ⟨him', _, hnt', hnp', hpc', hpres⟩ => ?_
  rw [c3_ret_pc_align hret] at hpc'
  exact ⟨him', him' ▸ him, hnt', hnp', hpc', (hpres .sp (by decide) (by simp)).trans hsp⟩

theorem c3_call_evSet {callPc : Nat} {ofs : Int64}
    (hjal : checkJalAt 3 callPc .ra ofs 2 = true)
    (htgt : (BitVec.ofNat 32 callPc + ofs.toBitVec.setWidth 32) &&& ~~~1#32 = 0x03f0#32)
    (hret : (BitVec.ofNat 32 callPc + 2#32) &&& ~~~1#32 = BitVec.ofNat 32 (callPc + 2))
    (evConst : BitVec 32) (ev24 : BitVec 24) (b : Fin 3)
    (heq : (evConst <<< bankSh b).setWidth 24 = ev24 <<< bankSh b)
    {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 3)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = BitVec.ofNat 32 callPc) (hsp : c₀.regs.get .sp = c3Sp)
    (ha3 : c₀.regs.get .a3 = evConst)
    (hsh : im₀.readWord (BitVec.ofNat 10 920) = BitVec.ofNat 32 (bankSh b)) :
    CoreObsIoExec 3
      ((BitVec.ofNat 32 callPc, none, .pure) ::
        evSetTrace 0x03f0 c3ShAddr (ev24 <<< bankSh b))
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        im' = im₀ ∧ ImemMatchesImage im' (imgOfCore 3) ∧ c'.trapped = false ∧
        c'.pendingWb = none ∧ c'.pc = BitVec.ofNat 32 (callPc + 2) ∧ c'.regs.get .sp = c3Sp) := by
  let r₀ := SRegs.ofCore c₀
  have hc0 : r₀.toCore (BitVec.ofNat 32 callPc) = c₀ := by
    rw [← hpc]; exact SRegs.toCore_ofCore hnt hnp
  have hj := jalRaS_exec hjal r₀ im₀ (coreImemLoaded_of_imemMatchesImage 3 him) htgt hret
  refine (hj.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc0.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨hc1, him1⟩ => ?_)
  subst hc1; rw [him1]
  rw [← heq]
  refine (evSet_of_cert c3_evSet_cert (sp0 := c3Sp) (evConst := evConst)
    (ra := BitVec.ofNat 32 (callPc + 2)) (sh := bankSh b)
    (coreImemLoaded_of_imemMatchesImage 3 him) rfl rfl rfl (by exact hsp) (by exact ha3) rfl
    (c3_local_of_stack c3_stack_sh) hsh (bankSh_lt32 b)).conseq
    (fun _ _ h => h) fun c' im' ⟨him', _, hnt', hnp', hpc', hpres⟩ => ?_
  rw [c3_ret_pc_align hret] at hpc'
  exact ⟨him', him' ▸ him, hnt', hnp', hpc', (hpres .sp (by decide) (by simp)).trans hsp⟩

theorem c3_call_push8 {fid : FifoId} {subPc callPc : Nat} {ofs : Int64}
    (hc : Push8Cert 3 fid subPc)
    (hjal : checkJalAt 3 callPc .ra ofs 2 = true)
    (htgt : (BitVec.ofNat 32 callPc + ofs.toBitVec.setWidth 32) &&& ~~~1#32 =
      BitVec.ofNat 32 subPc)
    (hret : (BitVec.ofNat 32 callPc + 2#32) &&& ~~~1#32 = BitVec.ofNat 32 (callPc + 2))
    {ptr : BitVec 32} {ws : List (BitVec 32)} {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 3)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = BitVec.ofNat 32 callPc) (hsp : c₀.regs.get .sp = c3Sp)
    (ha0 : c₀.regs.get .a0 = ptr)
    (hws : imemReadWords im₀ ptr 8 = ws) (hloc : isLocalWordAddr ptr ∧ ptr.toNat + 32 ≤ 0x1000) :
    CoreObsIoExec 3
      ((BitVec.ofNat 32 callPc, none, .pure) :: push8Trace subPc fid ptr ws)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        im' = im₀ ∧ ImemMatchesImage im' (imgOfCore 3) ∧ c'.trapped = false ∧
        c'.pendingWb = none ∧ c'.pc = BitVec.ofNat 32 (callPc + 2) ∧ c'.regs.get .sp = c3Sp) := by
  let r₀ := SRegs.ofCore c₀
  have hc0 : r₀.toCore (BitVec.ofNat 32 callPc) = c₀ := by
    rw [← hpc]; exact SRegs.toCore_ofCore hnt hnp
  have hj := jalRaS_exec hjal r₀ im₀ (coreImemLoaded_of_imemMatchesImage 3 him) htgt hret
  refine (hj.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc0.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨hc1, him1⟩ => ?_)
  subst hc1 him1 hws
  refine (push8_of_cert hc (ptr := ptr) (ra := BitVec.ofNat 32 (callPc + 2))
    (coreImemLoaded_of_imemMatchesImage 3 him) rfl rfl rfl (by exact ha0) rfl hloc).conseq
    (fun _ _ h => h) fun c' im' ⟨him', _, hnt', hnp', hpc', hpres⟩ => ?_
  rw [c3_ret_pc_align hret] at hpc'
  exact ⟨him', him' ▸ him, hnt', hnp', hpc', (hpres .sp (by decide) (by simp)).trans hsp⟩

theorem c3_call_pop8 {fid : FifoId} {subPc callPc : Nat} {ofs : Int64}
    (hc : Pop8Cert 3 fid subPc)
    (hjal : checkJalAt 3 callPc .ra ofs 2 = true)
    (htgt : (BitVec.ofNat 32 callPc + ofs.toBitVec.setWidth 32) &&& ~~~1#32 =
      BitVec.ofNat 32 subPc)
    (hret : (BitVec.ofNat 32 callPc + 2#32) &&& ~~~1#32 = BitVec.ofNat 32 (callPc + 2))
    {ptr : BitVec 32} {ws : List (BitVec 32)} {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 3)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = BitVec.ofNat 32 callPc) (hsp : c₀.regs.get .sp = c3Sp)
    (ha0 : c₀.regs.get .a0 = ptr) (h8 : ws.length = 8)
    (hstk : isCoreStackAddr 3 ptr ∧ ptr.toNat + 32 ≤ 0x1000) (hlo : 900 ≤ ptr.toNat / 4) :
    CoreObsIoExec 3
      ((BitVec.ofNat 32 callPc, none, .pure) :: pop8Trace subPc fid ptr ws)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 3) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = BitVec.ofNat 32 (callPc + 2) ∧ c'.regs.get .sp = c3Sp ∧
        imemReadWords im' ptr 8 = ws ∧
        imemAgreeOutside im₀ im' (ptr.toNat / 4) (ptr.toNat / 4 + 8)) := by
  let r₀ := SRegs.ofCore c₀
  have hc0 : r₀.toCore (BitVec.ofNat 32 callPc) = c₀ := by
    rw [← hpc]; exact SRegs.toCore_ofCore hnt hnp
  have hj := jalRaS_exec hjal r₀ im₀ (coreImemLoaded_of_imemMatchesImage 3 him) htgt hret
  refine (hj.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc0.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨hc1, him1⟩ => ?_)
  subst hc1 him1
  refine (pop8_of_cert hc (ptr := ptr) (ra := BitVec.ofNat 32 (callPc + 2)) (ws := ws)
    (coreImemLoaded_of_imemMatchesImage 3 him) rfl rfl rfl (by exact ha0) rfl h8 hstk).conseq
    (fun _ _ h => h) fun c' im' ⟨_, hnt', hnp', hpc', hpres, hrw, hag'⟩ => ?_
  rw [c3_ret_pc_align hret] at hpc'
  exact ⟨c3_imem_preserve him hag' hlo, hnt', hnp', hpc',
    (hpres .sp (by decide) (by simp)).trans hsp, hrw, hag'⟩

theorem c3_call_feMul2 {callPc sz : Nat} {ofs : Int64}
    (hjal : checkJalAt 3 callPc .ra ofs sz = true)
    (htgt : (BitVec.ofNat 32 callPc + ofs.toBitVec.setWidth 32) &&& ~~~1#32 = 0x0b80#32)
    (hret : (BitVec.ofNat 32 callPc + BitVec.ofNat 32 sz) &&& ~~~1#32 =
      BitVec.ofNat 32 (callPc + sz))
    {outPtr aPtr bPtr : BitVec 32} {a b : Nat} {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 3)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = BitVec.ofNat 32 callPc) (hsp : c₀.regs.get .sp = c3Sp)
    (ha0 : c₀.regs.get .a0 = outPtr) (ha1 : c₀.regs.get .a1 = aPtr) (ha2 : c₀.regs.get .a2 = bPtr)
    (haVal : (imemReadFe8 im₀ aPtr).val = a) (hbVal : (imemReadFe8 im₀ bPtr).val = b)
    (hout : isCoreStackAddr 3 outPtr ∧ outPtr.toNat + 32 ≤ 0x1000) (hlo : 900 ≤ outPtr.toNat / 4)
    (haLoc : isLocalWordAddr aPtr ∧ aPtr.toNat + 32 ≤ 0x1000)
    (hbLoc : isLocalWordAddr bPtr ∧ bPtr.toNat + 32 ≤ 0x1000)
    (haDisj : aPtr.toNat / 4 + 8 ≤ 900 ∨ 920 ≤ aPtr.toNat / 4)
    (hbDisj : bPtr.toNat / 4 + 8 ≤ 900 ∨ 920 ≤ bPtr.toNat / 4) :
    CoreObsIoExec 3
      ((BitVec.ofNat 32 callPc, none, .pure) ::
        c3Mul2Trace outPtr aPtr bPtr (BitVec.ofNat 32 (callPc + sz)) a b)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 3) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = BitVec.ofNat 32 (callPc + sz) ∧ c'.regs.get .sp = c3Sp ∧
        (imemReadFe8 im' outPtr).val = ecdh4Mul a b ∧
        (∀ w : Nat, w < 1024 → (w < 900 ∨ 920 ≤ w) →
          (w < outPtr.toNat / 4 ∨ outPtr.toNat / 4 + 8 ≤ w) →
          im'.readWord (BitVec.ofNat 10 w) = im₀.readWord (BitVec.ofNat 10 w))) := by
  let r₀ := SRegs.ofCore c₀
  have hc0 : r₀.toCore (BitVec.ofNat 32 callPc) = c₀ := by
    rw [← hpc]; exact SRegs.toCore_ofCore hnt hnp
  generalize htr0 : c3Mul2Trace outPtr aPtr bPtr (BitVec.ofNat 32 (callPc + sz)) a b = tr
  have hj := jalRaS_exec hjal r₀ im₀ (coreImemLoaded_of_imemMatchesImage 3 him) htgt hret
  refine (hj.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc0.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨hc1, him1⟩ => ?_)
  subst hc1 him1
  have htr : tr = feMul2Trace 0x0b80 0x06e0#32 0x044c#32 3 2 c3Sp outPtr aPtr bPtr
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
    unfold c3Mul2Trace
    have hm := mul2HelperWords_eq_mul2HWords (imemReadFe8 im₁ aPtr) (imemReadFe8 im₁ bPtr)
    rw [haVal, hbVal] at hm
    exact (congr (congr (congrArg (feMul2Trace 0x0b80 0x06e0#32 0x044c#32 3 2 c3Sp outPtr aPtr bPtr
      (BitVec.ofNat 32 (callPc + sz))) hfa) hfb) hm).symm
  rw [htr]
  refine (feMul2_c3_exec (sp0 := c3Sp) (outPtr := outPtr) (aPtr := aPtr) (bPtr := bPtr)
    (ra := BitVec.ofNat 32 (callPc + sz)) (coreImemLoaded_of_imemMatchesImage 3 him)
    rfl rfl rfl (by exact hsp) rfl (by exact ha0) (by exact ha1) (by exact ha2)
    (by decide) (by decide) c3_stack_sp80 hout haLoc hbLoc
    (by simpa [c3Sp] using haDisj) (by simpa [c3Sp] using hbDisj)).conseq
    (fun _ _ h => h) fun c' im' ⟨_, hnt', hnp', hpc', _, _, hsp', hval', _, hag'⟩ => ?_
  rw [c3_ret_pc_align hret] at hpc'
  have hag2 : ∀ w : Nat, w < 1024 → (w < 900 ∨ 920 ≤ w) →
      (w < outPtr.toNat / 4 ∨ outPtr.toNat / 4 + 8 ≤ w) →
      im'.readWord (BitVec.ofNat 10 w) = im₁.readWord (BitVec.ofNat 10 w) := by
    simpa [c3Sp] using hag'
  rw [haVal, hbVal] at hval'
  exact ⟨c3_imem_preserve_two him hag2 (by decide) hlo, hnt', hnp', hpc', hsp', hval', hag2⟩

theorem c3_call_feSqr {callPc sz : Nat} {ofs : Int64}
    (hjal : checkJalAt 3 callPc .ra ofs sz = true)
    (htgt : (BitVec.ofNat 32 callPc + ofs.toBitVec.setWidth 32) &&& ~~~1#32 = 0x0910#32)
    (hret : (BitVec.ofNat 32 callPc + BitVec.ofNat 32 sz) &&& ~~~1#32 =
      BitVec.ofNat 32 (callPc + sz))
    {outPtr xPtr : BitVec 32} {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 3)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = BitVec.ofNat 32 callPc) (hsp : c₀.regs.get .sp = c3Sp)
    (ha0 : c₀.regs.get .a0 = outPtr) (ha1 : c₀.regs.get .a1 = xPtr)
    (hout : isCoreStackAddr 3 outPtr ∧ outPtr.toNat + 32 ≤ 0x1000) (hlo : 900 ≤ outPtr.toNat / 4)
    (hx : isLocalWordAddr xPtr ∧ xPtr.toNat + 32 ≤ 0x1000) :
    CoreObsIoExec 3
      ((BitVec.ofNat 32 callPc, none, .pure) ::
        feSqrCompactTrace 0x0910 0x06e0#32 0x044c#32 c3Sp outPtr xPtr
          (BitVec.ofNat 32 (callPc + sz)))
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 3) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = BitVec.ofNat 32 (callPc + sz) ∧ c'.regs.get .sp = c3Sp ∧
        (imemReadFe8 im' outPtr).val = ecdh4Sqr (imemReadFe8 im₀ xPtr).val ∧
        (∀ w : Nat, w < 1024 → (w < 900 ∨ 920 ≤ w) →
          (w < outPtr.toNat / 4 ∨ outPtr.toNat / 4 + 8 ≤ w) →
          im'.readWord (BitVec.ofNat 10 w) = im₀.readWord (BitVec.ofNat 10 w))) := by
  let r₀ := SRegs.ofCore c₀
  have hc0 : r₀.toCore (BitVec.ofNat 32 callPc) = c₀ := by
    rw [← hpc]; exact SRegs.toCore_ofCore hnt hnp
  have hj := jalRaS_exec hjal r₀ im₀ (coreImemLoaded_of_imemMatchesImage 3 him) htgt hret
  refine (hj.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc0.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨hc1, him1⟩ => ?_)
  subst hc1 him1
  refine (feSqr_c3_exec (sp0 := c3Sp) (outPtr := outPtr) (xPtr := xPtr)
    (ra := BitVec.ofNat 32 (callPc + sz)) (coreImemLoaded_of_imemMatchesImage 3 him)
    rfl rfl rfl (by exact hsp) rfl (by exact ha0) (by exact ha1)
    (by decide) (by decide) c3_stack_sp80 hout hx).conseq
    (fun _ _ h => h) fun c' im' ⟨_, hnt', hnp', hpc', _, _, hsp', hval', _, hag'⟩ => ?_
  rw [c3_ret_pc_align hret] at hpc'
  have hag2 : ∀ w : Nat, w < 1024 → (w < 900 ∨ 920 ≤ w) →
      (w < outPtr.toNat / 4 ∨ outPtr.toNat / 4 + 8 ≤ w) →
      im'.readWord (BitVec.ofNat 10 w) = im₁.readWord (BitVec.ofNat 10 w) := by
    simpa [c3Sp] using hag'
  exact ⟨c3_imem_preserve_two him hag2 (by decide) hlo, hnt', hnp', hpc', hsp', hval', hag2⟩

theorem c3_call_feAdd {callPc : Nat} {ofs : Int64}
    (hjal : checkJalAt 3 callPc .ra ofs 2 = true)
    (htgt : (BitVec.ofNat 32 callPc + ofs.toBitVec.setWidth 32) &&& ~~~1#32 = 0x0504#32)
    (hret : (BitVec.ofNat 32 callPc + 2#32) &&& ~~~1#32 = BitVec.ofNat 32 (callPc + 2))
    {outPtr xPtr yPtr : BitVec 32} {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 3)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = BitVec.ofNat 32 callPc) (hsp : c₀.regs.get .sp = c3Sp)
    (ha0 : c₀.regs.get .a0 = outPtr) (ha1 : c₀.regs.get .a1 = xPtr) (ha2 : c₀.regs.get .a2 = yPtr)
    (hout : isCoreStackAddr 3 outPtr ∧ outPtr.toNat + 32 ≤ 0x1000) (hlo : 900 ≤ outPtr.toNat / 4)
    (hx : isCoreStackAddr 3 xPtr ∧ xPtr.toNat + 32 ≤ 0x1000)
    (hy : isCoreStackAddr 3 yPtr ∧ yPtr.toNat + 32 ≤ 0x1000) :
    CoreObsIoExec 3
      ((BitVec.ofNat 32 callPc, none, .pure) ::
        feAddC3Trace outPtr xPtr yPtr (BitVec.ofNat 32 (callPc + 2)))
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 3) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = BitVec.ofNat 32 (callPc + 2) ∧ c'.regs.get .sp = c3Sp ∧
        (imemReadFe8 im' outPtr).val =
          ecdh4Add (imemReadFe8 im₀ xPtr).val (imemReadFe8 im₀ yPtr).val ∧
        imemAgreeOutside im₀ im' (outPtr.toNat / 4) (outPtr.toNat / 4 + 8)) := by
  let r₀ := SRegs.ofCore c₀
  have hc0 : r₀.toCore (BitVec.ofNat 32 callPc) = c₀ := by
    rw [← hpc]; exact SRegs.toCore_ofCore hnt hnp
  have hj := jalRaS_exec hjal r₀ im₀ (coreImemLoaded_of_imemMatchesImage 3 him) htgt hret
  refine (hj.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc0.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨hc1, him1⟩ => ?_)
  subst hc1 him1
  refine (feAdd_c3_exec (outPtr := outPtr) (xPtr := xPtr) (yPtr := yPtr)
    (ra := BitVec.ofNat 32 (callPc + 2)) (coreImemLoaded_of_imemMatchesImage 3 him)
    rfl rfl rfl (by exact ha0) (by exact ha1) (by exact ha2) rfl hout hx hy).conseq
    (fun _ _ h => h) fun c' im' ⟨_, hnt', hnp', hpc', _, hsp', _, hval', _, hag'⟩ => ?_
  rw [c3_ret_pc_align hret] at hpc'
  exact ⟨c3_imem_preserve him hag' hlo, hnt', hnp', hpc', hsp'.trans hsp, hval', hag'⟩

theorem c3_call_feSub {callPc : Nat} {ofs : Int64}
    (hjal : checkJalAt 3 callPc .ra ofs 2 = true)
    (htgt : (BitVec.ofNat 32 callPc + ofs.toBitVec.setWidth 32) &&& ~~~1#32 = 0x05c8#32)
    (hret : (BitVec.ofNat 32 callPc + 2#32) &&& ~~~1#32 = BitVec.ofNat 32 (callPc + 2))
    {outPtr xPtr yPtr : BitVec 32} {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 3)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = BitVec.ofNat 32 callPc) (hsp : c₀.regs.get .sp = c3Sp)
    (ha0 : c₀.regs.get .a0 = outPtr) (ha1 : c₀.regs.get .a1 = xPtr) (ha2 : c₀.regs.get .a2 = yPtr)
    (hout : isCoreStackAddr 3 outPtr ∧ outPtr.toNat + 32 ≤ 0x1000) (hlo : 900 ≤ outPtr.toNat / 4)
    (hx : isCoreStackAddr 3 xPtr ∧ xPtr.toNat + 32 ≤ 0x1000)
    (hy : isCoreStackAddr 3 yPtr ∧ yPtr.toNat + 32 ≤ 0x1000) :
    CoreObsIoExec 3
      ((BitVec.ofNat 32 callPc, none, .pure) ::
        feSubTrace 0x05c8#32 0x04a8#32 outPtr xPtr yPtr (BitVec.ofNat 32 (callPc + 2)))
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 3) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = BitVec.ofNat 32 (callPc + 2) ∧ c'.regs.get .sp = c3Sp ∧
        (imemReadFe8 im' outPtr).val =
          ecdh4Sub (imemReadFe8 im₀ xPtr).val (imemReadFe8 im₀ yPtr).val ∧
        imemAgreeOutside im₀ im' (outPtr.toNat / 4) (outPtr.toNat / 4 + 8)) := by
  let r₀ := SRegs.ofCore c₀
  have hc0 : r₀.toCore (BitVec.ofNat 32 callPc) = c₀ := by
    rw [← hpc]; exact SRegs.toCore_ofCore hnt hnp
  have hj := jalRaS_exec hjal r₀ im₀ (coreImemLoaded_of_imemMatchesImage 3 him) htgt hret
  refine (hj.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc0.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨hc1, him1⟩ => ?_)
  subst hc1 him1
  refine (feSub_c3_exec (outPtr := outPtr) (xPtr := xPtr) (yPtr := yPtr)
    (ra := BitVec.ofNat 32 (callPc + 2)) (coreImemLoaded_of_imemMatchesImage 3 him)
    rfl rfl rfl (by exact ha0) (by exact ha1) (by exact ha2) rfl hout hx hy).conseq
    (fun _ _ h => h) fun c' im' ⟨_, hnt', hnp', hpc', _, hsp', _, hval', _, hag'⟩ => ?_
  rw [c3_ret_pc_align hret] at hpc'
  exact ⟨c3_imem_preserve him hag' hlo, hnt', hnp', hpc', hsp'.trans hsp, hval', hag'⟩

theorem c3_call_feFreeze {callPc : Nat} {ofs : Int64}
    (hjal : checkJalAt 3 callPc .ra ofs 2 = true)
    (htgt : (BitVec.ofNat 32 callPc + ofs.toBitVec.setWidth 32) &&& ~~~1#32 = 0x0688#32)
    (hret : (BitVec.ofNat 32 callPc + 2#32) &&& ~~~1#32 = BitVec.ofNat 32 (callPc + 2))
    {outPtr xPtr : BitVec 32} {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 3)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = BitVec.ofNat 32 callPc) (hsp : c₀.regs.get .sp = c3Sp)
    (ha0 : c₀.regs.get .a0 = outPtr) (ha1 : c₀.regs.get .a1 = xPtr)
    (hout : isCoreStackAddr 3 outPtr ∧ outPtr.toNat + 32 ≤ 0x1000) (hlo : 900 ≤ outPtr.toNat / 4)
    (hx : isCoreStackAddr 3 xPtr ∧ xPtr.toNat + 32 ≤ 0x1000) :
    CoreObsIoExec 3
      ((BitVec.ofNat 32 callPc, none, .pure) ::
        feFreezeTrace 0x0688#32 0x044c#32 outPtr xPtr (BitVec.ofNat 32 (callPc + 2)))
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 3) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = BitVec.ofNat 32 (callPc + 2) ∧ c'.regs.get .sp = c3Sp ∧
        (imemReadFe8 im' outPtr).val = ecdh4Freeze (imemReadFe8 im₀ xPtr).val ∧
        imemAgreeOutside im₀ im' (outPtr.toNat / 4) (outPtr.toNat / 4 + 8)) := by
  let r₀ := SRegs.ofCore c₀
  have hc0 : r₀.toCore (BitVec.ofNat 32 callPc) = c₀ := by
    rw [← hpc]; exact SRegs.toCore_ofCore hnt hnp
  have hj := jalRaS_exec hjal r₀ im₀ (coreImemLoaded_of_imemMatchesImage 3 him) htgt hret
  refine (hj.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc0.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨hc1, him1⟩ => ?_)
  subst hc1 him1
  refine (feFreeze_c3_exec (outPtr := outPtr) (xPtr := xPtr)
    (ra := BitVec.ofNat 32 (callPc + 2)) (coreImemLoaded_of_imemMatchesImage 3 him)
    rfl rfl rfl (by exact ha0) (by exact ha1) rfl hout hx).conseq
    (fun _ _ h => h) fun c' im' ⟨_, hnt', hnp', hpc', _, hsp', _, hval', _, hag'⟩ => ?_
  rw [c3_ret_pc_align hret] at hpc'
  exact ⟨c3_imem_preserve him hag' hlo, hnt', hnp', hpc', hsp'.trans hsp, hval', hag'⟩

theorem c3_call_isZeroMask {callPc : Nat} {ofs : Int64}
    (hjal : checkJalAt 3 callPc .ra ofs 4 = true)
    (htgt : (BitVec.ofNat 32 callPc + ofs.toBitVec.setWidth 32) &&& ~~~1#32 = 0x0d4c#32)
    (hret : (BitVec.ofNat 32 callPc + 4#32) &&& ~~~1#32 = BitVec.ofNat 32 (callPc + 4))
    {ptr : BitVec 32} {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 3)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = BitVec.ofNat 32 callPc) (hsp : c₀.regs.get .sp = c3Sp)
    (ha0 : c₀.regs.get .a0 = ptr) (hloc : isCoreStackAddr 3 ptr ∧ ptr.toNat + 32 ≤ 0x1000) :
    CoreObsIoExec 3
      ((BitVec.ofNat 32 callPc, none, .pure) ::
        isZeroMaskTrace 0x0d4c#32 ptr (BitVec.ofNat 32 (callPc + 4)))
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 3) ∧ c'.trapped = false ∧
        c'.pendingWb = none ∧ c'.pc = BitVec.ofNat 32 (callPc + 4) ∧ c'.regs.get .sp = c3Sp ∧
        c'.regs.get .a0 =
          (if (imemReadFe8 im₀ ptr).val = 0 then 0xffffffff#32 else 0#32) ∧
        imemAgreeOutside im₀ im' 0 0) := by
  let r₀ := SRegs.ofCore c₀
  have hc0 : r₀.toCore (BitVec.ofNat 32 callPc) = c₀ := by
    rw [← hpc]; exact SRegs.toCore_ofCore hnt hnp
  have hj := jalRaS_exec hjal r₀ im₀ (coreImemLoaded_of_imemMatchesImage 3 him) htgt hret
  refine (hj.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc0.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨hc1, him1⟩ => ?_)
  subst hc1 him1
  refine (isZeroMask_c3_exec (ptr := ptr) (ra := BitVec.ofNat 32 (callPc + 4))
    (coreImemLoaded_of_imemMatchesImage 3 him) rfl rfl rfl (by exact ha0) rfl hloc).conseq
    (fun _ _ h => h) fun c' im' ⟨_, hnt', hnp', hpc', hsp', _, ha0', hag'⟩ => ?_
  have him' : ImemMatchesImage im' (imgOfCore 3) := fun w hw => by
    have hlt := Nat.lt_of_lt_of_le hw c3_rodata_le_873
    rw [hag' w (by omega) (.inr (Nat.zero_le w))]
    exact him w hw
  rw [c3_ret_pc_align hret] at hpc'
  exact ⟨him', hnt', hnp', hpc', hsp'.trans hsp, ha0', hag'⟩

theorem c3_call_copy8 {callPc : Nat} {ofs : Int64}
    (hjal : checkJalAt 3 callPc .ra ofs 2 = true)
    (htgt : (BitVec.ofNat 32 callPc + ofs.toBitVec.setWidth 32) &&& ~~~1#32 = 0x0440#32)
    (hret : (BitVec.ofNat 32 callPc + 2#32) &&& ~~~1#32 = BitVec.ofNat 32 (callPc + 2))
    {src dst : BitVec 32} {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 3)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = BitVec.ofNat 32 callPc) (hsp : c₀.regs.get .sp = c3Sp)
    (ha0 : c₀.regs.get .a0 = src) (ha1 : c₀.regs.get .a1 = dst)
    (hsrc : isLocalWordAddr src ∧ src.toNat + 32 ≤ 0x1000)
    (hdst : isCoreStackAddr 3 dst ∧ dst.toNat + 32 ≤ 0x1000) (hlo : 900 ≤ dst.toNat / 4)
    (hdisj : src.toNat / 4 + 8 ≤ dst.toNat / 4 ∨ dst.toNat / 4 + 8 ≤ src.toNat / 4) :
    CoreObsIoExec 3
      ((BitVec.ofNat 32 callPc, none, .pure) :: copy8Trace 0x0440 0x0d24 src dst)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 3) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = BitVec.ofNat 32 (callPc + 2) ∧ c'.regs.get .sp = c3Sp ∧
        (imemReadFe8 im' dst).val = (imemReadFe8 im₀ src).val ∧
        imemAgreeOutside im₀ im' (dst.toNat / 4) (dst.toNat / 4 + 8)) := by
  let r₀ := SRegs.ofCore c₀
  have hc0 : r₀.toCore (BitVec.ofNat 32 callPc) = c₀ := by
    rw [← hpc]; exact SRegs.toCore_ofCore hnt hnp
  have hj := jalRaS_exec hjal r₀ im₀ (coreImemLoaded_of_imemMatchesImage 3 him) htgt hret
  refine (hj.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc0.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨hc1, him1⟩ => ?_)
  subst hc1 him1
  refine (copy8_exec c3_copy8_cert (src := src) (dst := dst)
    (ra := BitVec.ofNat 32 (callPc + 2)) (coreImemLoaded_of_imemMatchesImage 3 him)
    rfl rfl rfl (by exact ha0) (by exact ha1) rfl hsrc hdst hdisj).conseq
    (fun _ _ h => h) fun c' im' ⟨_, hnt', hnp', hpc', hpres, hrw, hag'⟩ => ?_
  rw [c3_ret_pc_align hret] at hpc'
  exact ⟨c3_imem_preserve him hag' hlo, hnt', hnp', hpc',
    (hpres .sp (by decide) (by simp)).trans hsp,
    congrArg Fe8.val (c3_readFe8_eq_of_readWords_eq hrw), hag'⟩

theorem c3_call_cmov8 {callPc : Nat} {ofs : Int64}
    (hjal : checkJalAt 3 callPc .ra ofs 2 = true)
    (htgt : (BitVec.ofNat 32 callPc + ofs.toBitVec.setWidth 32) &&& ~~~1#32 = 0x0446#32)
    (hret : (BitVec.ofNat 32 callPc + 2#32) &&& ~~~1#32 = BitVec.ofNat 32 (callPc + 2))
    {dst src mask : BitVec 32} {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 3)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = BitVec.ofNat 32 callPc) (hsp : c₀.regs.get .sp = c3Sp)
    (ha0 : c₀.regs.get .a0 = dst) (ha1 : c₀.regs.get .a1 = src) (ht0 : c₀.regs.get .t0 = mask)
    (hmask : mask = 0#32 ∨ mask = 0xffffffff#32)
    (hdst : isCoreStackAddr 3 dst ∧ dst.toNat + 32 ≤ 0x1000) (hlo : 900 ≤ dst.toNat / 4)
    (hsrc : isLocalWordAddr src ∧ src.toNat + 32 ≤ 0x1000)
    (hdisj : dst.toNat / 4 + 8 ≤ src.toNat / 4 ∨ src.toNat / 4 + 8 ≤ dst.toNat / 4) :
    CoreObsIoExec 3
      ((BitVec.ofNat 32 callPc, none, .pure) :: cmov8Trace 0x0446 0x0d34 dst src)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 3) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = BitVec.ofNat 32 (callPc + 2) ∧ c'.regs.get .sp = c3Sp ∧
        (imemReadFe8 im' dst).val =
          (if mask = 0#32 then (imemReadFe8 im₀ dst).val else (imemReadFe8 im₀ src).val) ∧
        imemAgreeOutside im₀ im' (dst.toNat / 4) (dst.toNat / 4 + 8)) := by
  let r₀ := SRegs.ofCore c₀
  have hc0 : r₀.toCore (BitVec.ofNat 32 callPc) = c₀ := by
    rw [← hpc]; exact SRegs.toCore_ofCore hnt hnp
  have hj := jalRaS_exec hjal r₀ im₀ (coreImemLoaded_of_imemMatchesImage 3 him) htgt hret
  refine (hj.conseq (fun c im ⟨hc, hi⟩ => ⟨hc.trans hc0.symm, hi⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨hc1, him1⟩ => ?_)
  subst hc1 him1
  refine (cmov8_exec c3_cmov8_cert (dst := dst) (src := src) (mask := mask)
    (ra := BitVec.ofNat 32 (callPc + 2)) (coreImemLoaded_of_imemMatchesImage 3 him)
    rfl rfl rfl (by exact ha0) (by exact ha1) (by exact ht0) rfl hmask hdst hsrc hdisj).conseq
    (fun _ _ h => h) fun c' im' ⟨_, hnt', hnp', hpc', hpres, hrw, hag'⟩ => ?_
  rw [c3_ret_pc_align hret] at hpc'
  have hval' : (imemReadFe8 im' dst).val =
      if mask = 0#32 then (imemReadFe8 im₁ dst).val else (imemReadFe8 im₁ src).val := by
    by_cases hm : mask = 0#32 <;> simp only [hm, ↓reduceIte] at hrw ⊢ <;>
      exact congrArg Fe8.val (c3_readFe8_eq_of_readWords_eq hrw)
  exact ⟨c3_imem_preserve him hag' hlo, hnt', hnp', hpc',
    (hpres .sp (by decide) (by simp)).trans hsp, hval', hag'⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio
