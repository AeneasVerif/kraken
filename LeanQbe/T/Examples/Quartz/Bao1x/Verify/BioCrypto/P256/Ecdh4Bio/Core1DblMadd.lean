/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.Core1CallKit

/-!
# Core 1 `do_dbl_n_c1` & `do_madd_2y_c1` Drivers (`Ecdh4Bio.Core1DblMadd`)

Proves `c1_do_dbl_n_exec` (`0x0178..0x0224`) and `c1_do_madd_exec` (`0x0228..0x02b0`)
for Core 1 (`p256_ecdh_4core_c1`), preserving `S_WIN` (`905`) and `c1TblY 0..7` (`912..975`).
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

/-! ## 1. Decode & Branch Cert Extractors -/

private theorem c1_dbl0_parts :
    decodeSLBlock4 1 0x0178 2 = some c1B_0178 ∧
    decodeSLBlock4 1 0x017e 7 = some c1B_017e ∧
    decodeSLBlock4 1 0x018e 2 = some c1B_018e ∧
    decodeSLBlock4 1 0x0196 3 = some c1B_0196 ∧
    decodeSLBlock4 1 0x019c 5 = some c1B_019c ∧
    decodeSLBlock4 1 0x01ae 3 = some c1B_01ae ∧
    decodeSLBlock4 1 0x01ba 3 = some c1B_01ba ∧
    decodeSLBlock4 1 0x01c4 1 = some c1B_01c4 ∧
    decodeSLBlock4 1 0x01ca 2 = some c1B_01ca ∧
    decodeSLBlock4 1 0x01d0 1 = some c1B_01d0 ∧
    decodeSLBlock4 1 0x01d4 1 = some c1B_01d4 ∧
    decodeSLBlock4 1 0x01d8 1 = some c1B_01d8 ∧
    decodeSLBlock4 1 0x01e0 1 = some c1B_01e0 ∧
    decodeSLBlock4 1 0x01e4 1 = some c1B_01e4 ∧
    decodeSLBlock4 1 0x01e8 1 = some c1B_01e8 ∧
    decodeSLBlock4 1 0x01f2 1 = some c1B_01f2 ∧
    decodeSLBlock4 1 0x01f6 2 = some c1B_01f6 ∧
    decodeSLBlock4 1 0x01fc 3 = some c1B_01fc ∧
    decodeSLBlock4 1 0x0204 1 = some c1B_0204 ∧
    decodeSLBlock4 1 0x020a 3 = some c1B_020a ∧
    decodeSLBlock4 1 0x0212 1 = some c1B_0212 ∧
    decodeSLBlock4 1 0x0216 1 = some c1B_0216 ∧
    decodeSLBlock4 1 0x021e 1 = some c1B_021e ∧
    decodeSLBlock4 1 0x0222 1 = some c1B_0222 := by
  have h := c1_cert_dbl0
  simp only [c1Chk_dbl0, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩,
    h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩, h21⟩, h22⟩, h23⟩, h24⟩, _⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    h20, h21, h22, h23, h24⟩

private theorem c1_dbl1_parts :
    checkBranchAt 1 0x017c 0 .a1 .x0 72 2 = true ∧
    checkJalAt 1 0x018c .ra 480 2 = true ∧
    checkJalAt 1 0x0192 .ra 2858 4 = true ∧
    checkJalAt 1 0x01ac .ra 626 2 = true ∧
    checkBranchAt 1 0x01b6 2 .s0 .a3 (-26) 4 = true ∧
    checkJalAt 1 0x01c0 .ra 1256 2 = true ∧
    checkJalAt 1 0x01c2 .x0 6 2 = true ∧
    checkJalAt 1 0x01c6 .ra 422 2 = true ∧
    checkJalAt 1 0x01c8 .ra 544 2 = true ∧
    checkJalAt 1 0x01ce .ra 1886 2 = true ∧
    checkJalAt 1 0x01d2 .ra 510 2 = true ∧
    checkJalAt 1 0x01d6 .ra 426 2 = true ∧
    checkJalAt 1 0x01da .ra 402 2 = true ∧
    checkJalAt 1 0x01dc .ra 2496 4 = true ∧
    checkJalAt 1 0x01e2 .ra 494 2 = true ∧
    checkJalAt 1 0x01e6 .ra 470 2 = true ∧
    checkJalAt 1 0x01ec .ra 496 2 = true ∧
    checkJalAt 1 0x01ee .ra 2478 4 = true ∧
    checkJalAt 1 0x01f4 .ra 416 2 = true ∧
    checkJalAt 1 0x01fa .ra 1018 2 = true ∧
    checkJalAt 1 0x0202 .ra 730 2 = true ∧
    checkJalAt 1 0x0208 .ra 456 2 = true ∧
    checkBranchAt 1 0x0210 0 .a3 .x0 6 2 = true ∧
    checkJalAt 1 0x0214 .ra 364 2 = true ∧
    checkJalAt 1 0x021a .ra 450 2 = true := by
  have h := c1_cert_dbl1
  simp only [c1Chk_dbl1, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩,
    h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩, h21⟩, h22⟩, h23⟩, h24⟩, h25⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    h20, h21, h22, h23, h24, h25⟩

private theorem c1_dbl2_parts :
    checkJalAt 1 0x021c .ra 460 2 = true ∧
    checkBranchAt 1 0x0220 1 .a3 .x0 (-86) 2 = true ∧
    checkRetAt 1 0x0224 2 = true := by
  have h := c1_cert_dbl2
  simp only [c1Chk_dbl2, Bool.and_eq_true] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

private theorem c1_madd0_parts :
    decodeSLBlock4 1 0x0228 3 = some c1B_0228 ∧
    decodeSLBlock4 1 0x0230 2 = some c1B_0230 ∧
    decodeSLBlock4 1 0x0238 1 = some c1B_0238 ∧
    decodeSLBlock4 1 0x023c 1 = some c1B_023c ∧
    decodeSLBlock4 1 0x0244 1 = some c1B_0244 ∧
    decodeSLBlock4 1 0x0248 3 = some c1B_0248 ∧
    decodeSLBlock4 1 0x0250 2 = some c1B_0250 ∧
    decodeSLBlock4 1 0x025c 1 = some c1B_025c ∧
    decodeSLBlock4 1 0x0260 1 = some c1B_0260 ∧
    decodeSLBlock4 1 0x0264 1 = some c1B_0264 ∧
    decodeSLBlock4 1 0x0268 1 = some c1B_0268 ∧
    decodeSLBlock4 1 0x0270 1 = some c1B_0270 ∧
    decodeSLBlock4 1 0x0274 1 = some c1B_0274 ∧
    decodeSLBlock4 1 0x027a 1 = some c1B_027a ∧
    decodeSLBlock4 1 0x027e 3 = some c1B_027e ∧
    decodeSLBlock4 1 0x0286 2 = some c1B_0286 ∧
    decodeSLBlock4 1 0x028c 1 = some c1B_028c ∧
    decodeSLBlock4 1 0x0294 6 = some c1B_0294 ∧
    decodeSLBlock4 1 0x02a6 3 = some c1B_02a6 ∧
    decodeSLBlock4 1 0x02ae 1 = some c1B_02ae ∧
    checkJalAt 1 0x022e .ra 490 2 = true ∧
    checkJalAt 1 0x0234 .ra 2408 4 = true ∧
    checkJalAt 1 0x023a .ra 406 2 = true ∧
    checkJalAt 1 0x023e .ra 302 2 = true := by
  have h := c1_cert_madd0
  simp only [c1Chk_madd0, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩,
    h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩, _⟩, h22⟩, h23⟩, h24⟩, h25⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    h20, h22, h23, h24, h25⟩

private theorem c1_madd1_parts :
    checkJalAt 1 0x0240 .ra 2396 4 = true ∧
    checkJalAt 1 0x0246 .ra 334 2 = true ∧
    checkJalAt 1 0x024e .ra 654 2 = true ∧
    checkJalAt 1 0x0254 .ra 1752 2 = true ∧
    checkJalAt 1 0x0256 .ra 402 2 = true ∧
    checkJalAt 1 0x0258 .ra 2372 4 = true ∧
    checkJalAt 1 0x025e .ra 370 2 = true ∧
    checkJalAt 1 0x0262 .ra 266 2 = true ∧
    checkJalAt 1 0x0266 .ra 262 2 = true ∧
    checkJalAt 1 0x026a .ra 258 2 = true ∧
    checkJalAt 1 0x026c .ra 2352 4 = true ∧
    checkJalAt 1 0x0272 .ra 290 2 = true ∧
    checkJalAt 1 0x0278 .ra 344 2 = true ∧
    checkJalAt 1 0x027c .ra 300 2 = true ∧
    checkJalAt 1 0x0284 .ra 600 2 = true ∧
    checkJalAt 1 0x028a .ra 874 2 = true ∧
    checkJalAt 1 0x0290 .ra 332 2 = true ∧
    checkJalAt 1 0x0292 .ra 342 2 = true ∧
    checkJalAt 1 0x02a4 .ra 378 2 = true ∧
    checkJalAt 1 0x02ac .ra 370 2 = true ∧
    checkRetAt 1 0x02b0 2 = true := by
  have h := c1_cert_madd1
  simp only [c1Chk_madd1, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩,
    h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩, h21⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    h20, h21⟩

/-! ## 2. Helper Lemmas -/

private theorem c1_ev_nz (ev : BitVec 32) (b : Fin 3)
    (h : ev = 4#32 ∨ ev = 16#32 ∨ ev = 32#32 ∨ ev = 64#32) :
    (ev <<< bankSh b) ≠ 0#32 := by
  have hb : b = 0 ∨ b = 1 ∨ b = 2 := by
    rcases b with ⟨n, hn⟩
    match n, hn with
    | 0, _ => exact .inl rfl
    | 1, _ => exact .inr (.inl rfl)
    | 2, _ => exact .inr (.inr rfl)
  rcases h with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> decide

private theorem c1_scan_mask (s0 mag : Nat) (hs : s0 < 9) (hm : mag < 9) :
    0#32 - (if ((BitVec.ofNat 32 s0 ^^^ BitVec.ofNat 32 mag).ult 1#32 = true) then 1#32 else 0#32) =
      if s0 = mag then 0xffffffff#32 else 0#32 := by
  by_cases h : s0 = mag
  · subst h
    simp only [BitVec.xor_self, ↓reduceIte]
    decide
  · have hne : BitVec.ofNat 32 s0 ≠ BitVec.ofNat 32 mag := by
      intro heq
      have := congrArg BitVec.toNat heq
      simp [BitVec.toNat_ofNat] at this
      omega
    have hnz : (BitVec.ofNat 32 s0 ^^^ BitVec.ofNat 32 mag) ≠ 0#32 := by
      intro hz
      apply hne
      have h1 := congrArg (· ^^^ BitVec.ofNat 32 mag) hz
      simp only [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero, BitVec.zero_xor] at h1
      exact h1
    have hge : (BitVec.ofNat 32 s0 ^^^ BitVec.ofNat 32 mag).ult 1#32 = false := by
      rw [Bool.eq_false_iff]
      intro hlt
      apply hnz
      apply BitVec.eq_of_toNat_eq
      have htn : (BitVec.ofNat 32 s0 ^^^ BitVec.ofNat 32 mag).toNat < 1 := by
        simpa [BitVec.ult] using hlt
      simp only [BitVec.toNat_ofNat]
      omega
    simp only [hge, Bool.false_eq_true, h, ↓reduceIte]
    decide

private theorem c1_tblY_step {j : Nat} (hj : j < 8) :
    c1TblY j + 32#32 = c1TblY (j + 1) := by
  unfold c1TblY
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : 0x0e40 < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : 32 * j < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : 0x0e40 + 32 * j < 2 ^ 32),
    Nat.mod_eq_of_lt (by decide : 32 < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : 0x0e40 + 32 * j + 32 < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : 32 * (j + 1) < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : 0x0e40 + 32 * (j + 1) < 2 ^ 32)]
  omega

private theorem c1_slt_lt9 (j : Nat) (hj : j < 8) :
    (BitVec.ofNat 32 (j + 1) + 1#32).slt 9#32 = decide (j + 2 < 9) := by
  have h1 : BitVec.ofNat 32 (j + 1) + 1#32 = BitVec.ofNat 32 (j + 2) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [h1]
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem c1_add_neg1_ofNat {n : Nat} (hn1 : 1 ≤ n) (hnHi : n < 2 ^ 31) :
    BitVec.ofNat 32 n + BitVec.setWidth 32 (-1 : Int64).toBitVec = BitVec.ofNat 32 (n - 1) := by
  rw [bv32_int64_neg1]
  exact bv32_add_neg1 (by omega) (by omega)

/-! ## 3. Table Scan Loop (`0x019c..0x01b6`) -/

private theorem c1_dbl_scan_loop_exec (tblY : Nat → Nat) (mag : Nat) (hm : mag < 9) :
    ∀ (rem : Nat) (_ : rem ≤ 8) {c₀ : BioCoreState} {im₀ : Imem},
      ImemMatchesImage im₀ (imgOfCore 1) → c₀.trapped = false → c₀.pendingWb = none →
      c₀.pc = (if rem = 0 then 0x01ba#32 else 0x019c#32) → c₀.regs.get .sp = c1Sp →
      c₀.regs.get .s0 = BitVec.ofNat 32 (9 - rem) →
      c₀.regs.get .s1 = c1TblY (8 - rem) →
      c₀.regs.get .gp = BitVec.ofNat 32 mag →
      (∀ i < 8, (imemReadFe8 im₀ (c1TblY i)).val = tblY i) →
      (imemReadFe8 im₀ c1Qy).val =
        (if 1 ≤ mag ∧ mag ≤ 8 - rem then tblY (mag - 1) else 0) →
      CoreObsIoExec 1 (c1TblScanLoopTrace rem)
        (fun c im => c = c₀ ∧ im = im₀)
        (fun c' im' =>
          ImemMatchesImage im' (imgOfCore 1) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
          c'.pc = 0x01ba#32 ∧ c'.regs.get .sp = c1Sp ∧
          (imemReadFe8 im' c1Qy).val = (if mag = 0 then 0 else tblY (mag - 1)) ∧
          imemAgreeOutside im₀ im' 984 992)
  | 0, _, c₀, im₀, him, hnt, hnp, hpc, hsp, _, _, _, _, hqy => by
    dsimp only [c1TblScanLoopTrace]
    refine CoreObsIoExec.nil fun c' im' ⟨hc', him'⟩ => ?_
    subst hc'
    rw [him']
    have hq : (if 1 ≤ mag ∧ mag ≤ 8 - 0 then tblY (mag - 1) else 0) =
        (if mag = 0 then 0 else tblY (mag - 1)) := by
      by_cases hz : mag = 0
      · simp [hz]
      · simp [hz, show 1 ≤ mag ∧ mag ≤ 8 by omega]
    exact ⟨him, hnt, hnp, by simpa using hpc, hsp, hqy.trans hq, fun _ _ _ => rfl⟩
  | rem + 1, hrem, c₀, im₀, him, hnt, hnp, hpc, hsp, hs0, hs1, hgp, htbl, hqy => by
    let j := 7 - rem
    have hj : j < 8 := by omega
    have hpc0 : c₀.pc = 0x019c#32 := by simpa using hpc
    have hs0Eq : c₀.regs.get .s0 = BitVec.ofNat 32 (j + 1) := by
      rw [hs0]; congr 1; omega
    have hs1Eq : c₀.regs.get .s1 = c1TblY j := by
      rw [hs1]; congr 1; omega
    dsimp only [c1TblScanLoopTrace]
    rw [List.append_assoc, List.append_assoc]
    let r₀ := SRegs.ofCore c₀
    have hc0 : r₀.toCore 0x019c#32 = c₀ := by rw [← hpc0]; exact SRegs.toCore_ofCore hnt hnp
    have hb1 := (coreObsIoExec_of_slBlock4S c1_dbl0_parts.2.2.2.2.1 r₀ im₀ []
      (coreImemLoaded_of_imemMatchesImage 1 him) (by simp [SLBlock4PreS, c1B_019c, Mini4PreS])).1
    dsimp only [evalSLBlock4S, c1B_019c, execMini4S, slBlockEndPc, evalBinOp4, evalImmOp4,
      SRegs.get, SRegs.set] at hb1
    have hsp0 : r₀.sp = c1Sp := hsp
    have hs00 : r₀.s0 = BitVec.ofNat 32 (j + 1) := hs0Eq
    have hs10 : r₀.s1 = c1TblY j := hs1Eq
    have hgp0 : r₀.gp = BitVec.ofNat 32 mag := hgp
    refine (hb1.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc0.symm, himx⟩) fun _ _ h => h).trans
      (coreObsIoExec_pointwise fun c₁ im₁ ⟨hc1, him1⟩ => ?_)
    subst hc1
    rw [him1]
    have hmaskEq :
        0#32 - (if (r₀.s0 ^^^ r₀.gp).ult (BitVec.setWidth 32 (1 : Int64).toBitVec) = true
          then 1#32 else 0#32) =
        if j + 1 = mag then 0xffffffff#32 else 0#32 := by
      rw [hs00, hgp0]
      exact c1_scan_mask (j + 1) mag (by omega) hm
    have hmaskOr :
        (0#32 - (if (r₀.s0 ^^^ r₀.gp).ult (BitVec.setWidth 32 (1 : Int64).toBitVec) = true
          then 1#32 else 0#32)) = 0#32 ∨
        (0#32 - (if (r₀.s0 ^^^ r₀.gp).ult (BitVec.setWidth 32 (1 : Int64).toBitVec) = true
          then 1#32 else 0#32)) = 0xffffffff#32 := by
      rw [hmaskEq]; split <;> simp
    have hstkJ := c1_stack_tblY hj
    have hdisj : c1Qy.toNat / 4 + 8 ≤ (c1TblY j).toNat / 4 ∨
        (c1TblY j).toNat / 4 + 8 ≤ c1Qy.toNat / 4 := by
      right
      have ht := c1_tblY_toNat hj
      have hqyN : c1Qy.toNat = 0x0f60 := by decide
      omega
    rw [List.cons_append]
    refine (c1_call_cmov8 c1_dbl1_parts.2.2.2.1 (by decide) (by decide)
      (dst := c1Qy) (src := c1TblY j)
      (mask := 0#32 - (if (r₀.s0 ^^^ r₀.gp).ult (BitVec.setWidth 32 (1 : Int64).toBitVec) = true
        then 1#32 else 0#32))
      him rfl rfl rfl (by exact hsp0)
      (by simp [SRegs.toCore, BioRegs.get, hsp0, c1Sp, c1Qy])
      (by simp [SRegs.toCore, BioRegs.get, hs10]) rfl hmaskOr c1_stack_qy (by decide)
      ⟨c1_local_of_stack hstkJ.1, hstkJ.2⟩ hdisj).trans
      (coreObsIoExec_pointwise fun c₂ im₂
      ⟨him2, hnt2, hnp2, hpc2, hsp2, hpres2, hqy2, hag2⟩ => ?_)
    have hqy2' : (imemReadFe8 im₂ c1Qy).val =
        if 1 ≤ mag ∧ mag ≤ 8 - rem then tblY (mag - 1) else 0 := by
      rw [hqy2, hmaskEq, htbl j hj, hqy]
      by_cases heq : j + 1 = mag
      · have h1 : ¬ ((0xffffffff#32 : BitVec 32) = 0#32) := by decide
        have h2 : 1 ≤ mag ∧ mag ≤ 8 - rem := by omega
        have h3 : mag - 1 = j := by omega
        simp [heq, h1, h2, h3]
      · have h2 : (1 ≤ mag ∧ mag ≤ 8 - (rem + 1)) ↔ (1 ≤ mag ∧ mag ≤ 8 - rem) := by omega
        simp only [heq, ↓reduceIte, h2]
    have htbl2 : ∀ i < 8, (imemReadFe8 im₂ (c1TblY i)).val = tblY i := by
      intro i hi
      have hdis : (c1TblY i).toNat / 4 + 8 ≤ c1Qy.toNat / 4 ∨
          c1Qy.toNat / 4 + 8 ≤ (c1TblY i).toNat / 4 := by
        left
        have ht := c1_tblY_toNat hi
        have hqyN : c1Qy.toNat = 0x0f60 := by decide
        omega
      rw [c1_readFe8_of_agree hag2 (c1_stack_tblY hi).1.2.2 (c1_stack_tblY hi).2 hdis]
      exact htbl i hi
    have hs0_2 : c₂.regs.get .s0 = BitVec.ofNat 32 (j + 1) :=
      (hpres2 .s0 (by decide) (by simp)).trans hs00
    have hs1_2 : c₂.regs.get .s1 = c1TblY j :=
      (hpres2 .s1 (by decide) (by simp)).trans hs10
    have hgp_2 : c₂.regs.get .gp = BitVec.ofNat 32 mag :=
      (hpres2 .gp (by decide) (by simp)).trans hgp0
    let r₂ := SRegs.ofCore c₂
    have hc2 : r₂.toCore 0x01ae#32 = c₂ := by rw [← hpc2]; exact SRegs.toCore_ofCore hnt2 hnp2
    have hb2 := (coreObsIoExec_of_slBlock4S c1_dbl0_parts.2.2.2.2.2.1 r₂ im₂ []
      (coreImemLoaded_of_imemMatchesImage 1 him2) (by simp [SLBlock4PreS, c1B_01ae, Mini4PreS])).1
    dsimp only [evalSLBlock4S, c1B_01ae, execMini4S, slBlockEndPc, evalImmOp4,
      SRegs.get, SRegs.set] at hb2
    refine (hb2.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc2.symm, himx⟩) fun _ _ h => h).trans
      (coreObsIoExec_pointwise fun c₃ im₃ ⟨hc3, him3⟩ => ?_)
    subst hc3
    rw [him3]
    let r₃ := { r₂ with s1 := r₂.s1 + 32#32, s0 := r₂.s0 + 1#32, a3 := 9#32 }
    have hs0_3 : r₂.s0 + 1#32 = BitVec.ofNat 32 (9 - rem) := by
      change c₂.regs.get .s0 + 1#32 = _
      rw [hs0_2]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    have hs1_3 : r₂.s1 + 32#32 = c1TblY (8 - rem) := by
      change c₂.regs.get .s1 + 32#32 = _
      rw [hs1_2, c1_tblY_step hj]
      congr 1; omega
    have hslt : (r₂.s0 + 1#32).slt 9#32 = decide (rem ≠ 0) := by
      change (c₂.regs.get .s0 + 1#32).slt 9#32 = _
      rw [hs0_2, c1_slt_lt9 j hj]
      by_cases hr0 : rem = 0
      · subst hr0; decide
      · have hlt : j + 2 < 9 := by omega
        simp [hr0, hlt]
    have hbr := branchS_exec c1_dbl1_parts.2.2.2.2.1 r₃ im₂
      (coreImemLoaded_of_imemMatchesImage 1 him2)
      (taken := decide (rem ≠ 0)) (nextPc := if rem = 0 then 0x01ba else 0x019c)
      (by simpa [evalBrCond, SRegs.get, r₃] using hslt)
      (by by_cases hr0 : rem = 0 <;> simp [hr0] <;> decide)
    have hpc3 : BitVec.ofNat 32 (if rem = 0 then 0x01ba else 0x019c) =
        if rem = 0 then 0x01ba#32 else 0x019c#32 := by
      by_cases hr0 : rem = 0 <;> simp [hr0]
    refine hbr.trans (coreObsIoExec_pointwise fun c₄ im₄ ⟨hc4, him4⟩ => ?_)
    subst hc4
    rw [him4]
    refine (c1_dbl_scan_loop_exec tblY mag hm rem (by omega) him2 rfl rfl hpc3
      (by exact hsp2) (by exact hs0_3) (by exact hs1_3) (by exact hgp_2) htbl2 hqy2').conseq
      (fun _ _ h => h) fun c' im' ⟨him', hnt', hnp', hpc', hsp', hqy', hag'⟩ => ?_
    have hagAll : imemAgreeOutside im₀ im' 984 992 := fun w hw hout => by
      rw [hag' w hw hout]
      exact hag2 w hw (by simpa [c1Qy] using hout)
    exact ⟨him', hnt', hnp', hpc', hsp', hqy', hagAll⟩

/-! ## 4. Single Doubling Iteration (`0x01ca..0x0220`) & Loop -/

private theorem c1_dbl_iter_exec (b : Fin 3) (s : Ecdh4DblStep) (cnt : Nat) (isLast : Bool)
    (hcntPos : 1 ≤ cnt) (hcntHi : cnt < 2 ^ 31) (hlast : isLast = decide (cnt = 1))
    (hsD : s.dVal = ecdh4Sqr s.yIn) (hsY4 : s.y4 < 2 ^ 256) (hsP : s.pVal < 2 ^ 256)
    (hsTwoP : s.twoP = ecdh4Dbl s.pVal) (hsYNew : s.yNew = ecdh4Sub s.twoP s.y4)
    {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 1)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = 0x01ca#32) (hsp : c₀.regs.get .sp = c1Sp)
    (hsh : im₀.readWord (BitVec.ofNat 10 904) = BitVec.ofNat 32 (bankSh b))
    (hcntW : im₀.readWord (BitVec.ofNat 10 909) = BitVec.ofNat 32 cnt)
    (hyIn : (imemReadFe8 im₀ c1CurY).val = s.yIn) :
    CoreObsIoExec 1 (c1DblIterTrace b s isLast)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 1) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = (if isLast then 0x0222#32 else 0x01ca#32) ∧ c'.regs.get .sp = c1Sp ∧
        im'.readWord (BitVec.ofNat 10 904) = BitVec.ofNat 32 (bankSh (nextBank3 b)) ∧
        im'.readWord (BitVec.ofNat 10 909) = BitVec.ofNat 32 (cnt - 1) ∧
        (imemReadFe8 im' c1CurY).val = s.yNew ∧
        (∀ w : Nat, w < 1024 → (905 ≤ w ∧ w ≤ 908) ∨ (910 ≤ w ∧ w < 976) ∨
          (984 ≤ w ∧ w < 992) →
          im'.readWord (BitVec.ofNat 10 w) = im₀.readWord (BitVec.ofNat 10 w))) := by
  dsimp only [c1DblIterTrace]
  simp only [List.flatten_cons, List.flatten_nil]
  -- 0x01ca..0x01ce: fe_sqr(c1T0, c1CurY)
  let r₀ := SRegs.ofCore c₀
  have hc0 : r₀.toCore 0x01ca#32 = c₀ := by rw [← hpc]; exact SRegs.toCore_ofCore hnt hnp
  have hb0 := (coreObsIoExec_of_slBlock4S c1_dbl0_parts.2.2.2.2.2.2.2.2.1 r₀ im₀ []
    (coreImemLoaded_of_imemMatchesImage 1 him) (by simp [SLBlock4PreS, c1B_01ca, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c1B_01ca, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb0
  have hsp0 : r₀.sp = c1Sp := hsp
  refine (hb0.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc0.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨hc1, him1⟩ => ?_)
  subst hc1
  rw [him1]
  refine (c1_call_feSqr c1_dbl1_parts.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide)
    (outPtr := c1T0) (xPtr := c1CurY) him rfl rfl rfl (by exact hsp0)
    (by simp [SRegs.toCore, BioRegs.get, hsp0, c1Sp, c1T0])
    (by simp [SRegs.toCore, BioRegs.get, hsp0, c1Sp, c1CurY])
    c1_stack_t0 (by decide) ⟨c1_local_of_stack c1_stack_curY.1, c1_stack_curY.2⟩).trans
    (coreObsIoExec_pointwise fun c₂ im₂ ⟨him2, hnt2, hnp2, hpc2, hsp2, ht0_2, hag2⟩ => ?_)
  have hsh2 : im₂.readWord (BitVec.ofNat 10 904) = BitVec.ofNat 32 (bankSh b) := by
    rw [hag2 904 (by decide) (by decide) (by decide)]; exact hsh
  have ht0W2 : imemReadWords im₂ c1T0 8 = w8OfNat s.dVal := by
    rw [imemReadWords_eq_w8OfNat, ht0_2, hyIn, ← hsD]
  -- 0x01d0: evWait(4)
  let r₂ := SRegs.ofCore c₂
  have hc2 : r₂.toCore 0x01d0#32 = c₂ := by rw [← hpc2]; exact SRegs.toCore_ofCore hnt2 hnp2
  have hb2 := (coreObsIoExec_of_slBlock4S c1_dbl0_parts.2.2.2.2.2.2.2.2.2.1 r₂ im₂ []
    (coreImemLoaded_of_imemMatchesImage 1 him2) (by simp [SLBlock4PreS, c1B_01d0, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c1B_01d0, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb2
  refine (hb2.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc2.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₃ im₃ ⟨hc3, him3⟩ => ?_)
  subst hc3
  rw [him3]
  refine (c1_call_evWait c1_dbl1_parts.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) 4#32 b
    (c1_ev_nz 4#32 b (by simp)) him2 rfl rfl rfl (by exact hsp2) rfl hsh2).trans
    (coreObsIoExec_pointwise fun c₄ im₄ ⟨him4Eq, him4, hnt4, hnp4, hpc4, hsp4⟩ => ?_)
  rw [him4Eq] at him4 ⊢
  -- 0x01d4: push8_f2(c1T0)
  let r₄ := SRegs.ofCore c₄
  have hc4 : r₄.toCore 0x01d4#32 = c₄ := by rw [← hpc4]; exact SRegs.toCore_ofCore hnt4 hnp4
  have hsp4' : r₄.sp = c1Sp := hsp4
  have hb4 := (coreObsIoExec_of_slBlock4S c1_dbl0_parts.2.2.2.2.2.2.2.2.2.2.1 r₄ im₂ []
    (coreImemLoaded_of_imemMatchesImage 1 him4) (by simp [SLBlock4PreS, c1B_01d4, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c1B_01d4, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb4
  refine (hb4.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc4.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₅ im₅ ⟨hc5, him5⟩ => ?_)
  subst hc5
  rw [him5]
  refine (c1_call_push8 c1_push8_f2_cert c1_dbl1_parts.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)
    (by decide) (ptr := c1T0) him4 rfl rfl rfl (by exact hsp4')
    (by simp [SRegs.toCore, BioRegs.get, hsp4', c1Sp, c1T0]) ht0W2
    ⟨c1_local_of_stack c1_stack_t0.1, c1_stack_t0.2⟩).trans
    (coreObsIoExec_pointwise fun c₆ im₆ ⟨him6Eq, him6, hnt6, hnp6, hpc6, hsp6⟩ => ?_)
  rw [him6Eq] at him6 ⊢
  -- 0x01d8: push8_f1(c1T0)
  let r₆ := SRegs.ofCore c₆
  have hc6 : r₆.toCore 0x01d8#32 = c₆ := by rw [← hpc6]; exact SRegs.toCore_ofCore hnt6 hnp6
  have hsp6' : r₆.sp = c1Sp := hsp6
  have hb6 := (coreObsIoExec_of_slBlock4S c1_dbl0_parts.2.2.2.2.2.2.2.2.2.2.2.1 r₆ im₂ []
    (coreImemLoaded_of_imemMatchesImage 1 him6) (by simp [SLBlock4PreS, c1B_01d8, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c1B_01d8, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb6
  refine (hb6.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc6.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₇ im₇ ⟨hc7, him7⟩ => ?_)
  subst hc7
  rw [him7]
  refine (c1_call_push8 c1_push8_f1_cert c1_dbl1_parts.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)
    (by decide) (ptr := c1T0) him6 rfl rfl rfl (by exact hsp6')
    (by simp [SRegs.toCore, BioRegs.get, hsp6', c1Sp, c1T0]) ht0W2
    ⟨c1_local_of_stack c1_stack_t0.1, c1_stack_t0.2⟩).trans
    (coreObsIoExec_pointwise fun c₈ im₈ ⟨him8Eq, him8, hnt8, hnp8, hpc8, hsp8⟩ => ?_)
  rw [him8Eq] at him8 ⊢
  -- 0x01dc: m2h(s.dVal, s.xIn)
  refine (c1_call_m2h c1_dbl1_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide)
    s.dVal s.xIn him8 hnt8 hnp8 hpc8 hsp8).trans
    (coreObsIoExec_pointwise fun c₉ im₉ ⟨him9, hnt9, hnp9, hpc9, hsp9, hag9⟩ => ?_)
  have hsh9 : im₉.readWord (BitVec.ofNat 10 904) = BitVec.ofNat 32 (bankSh b) := by
    rw [hag9 904 (by decide) (by decide)]; exact hsh2
  -- 0x01e0: evWait(16)
  let r₉ := SRegs.ofCore c₉
  have hc9 : r₉.toCore 0x01e0#32 = c₉ := by rw [← hpc9]; exact SRegs.toCore_ofCore hnt9 hnp9
  have hb9 := (coreObsIoExec_of_slBlock4S c1_dbl0_parts.2.2.2.2.2.2.2.2.2.2.2.2.1 r₉ im₉ []
    (coreImemLoaded_of_imemMatchesImage 1 him9) (by simp [SLBlock4PreS, c1B_01e0, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c1B_01e0, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb9
  refine (hb9.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc9.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁₀ im₁₀ ⟨hc10, him10⟩ => ?_)
  subst hc10
  rw [him10]
  refine (c1_call_evWait c1_dbl1_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) 16#32 b
    (c1_ev_nz 16#32 b (by simp)) him9 rfl rfl rfl (by exact hsp9) rfl hsh9).trans
    (coreObsIoExec_pointwise fun c₁₁ im₁₁ ⟨him11Eq, him11, hnt11, hnp11, hpc11, hsp11⟩ => ?_)
  rw [him11Eq] at him11 ⊢
  -- 0x01e4: pop8_f3(c1T1, w8OfNat s.y4)
  let r₁₁ := SRegs.ofCore c₁₁
  have hc11 : r₁₁.toCore 0x01e4#32 = c₁₁ := by rw [← hpc11]; exact SRegs.toCore_ofCore hnt11 hnp11
  have hsp11' : r₁₁.sp = c1Sp := hsp11
  have hb11 := (coreObsIoExec_of_slBlock4S c1_dbl0_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.1 r₁₁ im₉ []
    (coreImemLoaded_of_imemMatchesImage 1 him11) (by simp [SLBlock4PreS, c1B_01e4, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c1B_01e4, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb11
  refine (hb11.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc11.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁₂ im₁₂ ⟨hc12, him12⟩ => ?_)
  subst hc12
  rw [him12]
  refine (c1_call_pop8 c1_pop8_f3_cert c1_dbl1_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)
    (by decide) (ptr := c1T1) (ws := w8OfNat s.y4) him11 rfl rfl rfl (by exact hsp11')
    (by simp [SRegs.toCore, BioRegs.get, hsp11', c1Sp, c1T1]) (w8_len _) c1_stack_t1
    (by decide)).trans
    (coreObsIoExec_pointwise fun c₁₃ im₁₃ ⟨him13, hnt13, hnp13, hpc13, hsp13, ht1W13, hag13⟩ => ?_)
  have hsh13 : im₁₃.readWord (BitVec.ofNat 10 904) = BitVec.ofNat 32 (bankSh b) := by
    rw [hag13 904 (by decide) (by decide)]; exact hsh9
  -- 0x01e8: evSet(32)
  let r₁₃ := SRegs.ofCore c₁₃
  have hc13 : r₁₃.toCore 0x01e8#32 = c₁₃ := by rw [← hpc13]; exact SRegs.toCore_ofCore hnt13 hnp13
  have hb13 := (coreObsIoExec_of_slBlock4S c1_dbl0_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 r₁₃ im₁₃ []
    (coreImemLoaded_of_imemMatchesImage 1 him13) (by simp [SLBlock4PreS, c1B_01e8, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c1B_01e8, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb13
  refine (hb13.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc13.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁₄ im₁₄ ⟨hc14, him14⟩ => ?_)
  subst hc14
  rw [him14]
  have h32eq : BitVec.setWidth 24 (32#32 <<< bankSh b) = 32#24 <<< bankSh b := by
    have hb : b = 0 ∨ b = 1 ∨ b = 2 := by
      rcases b with ⟨n, hn⟩
      match n, hn with
      | 0, _ => exact .inl rfl
      | 1, _ => exact .inr (.inl rfl)
      | 2, _ => exact .inr (.inr rfl)
    rcases hb with rfl | rfl | rfl <;> decide
  rw [← h32eq]
  refine (c1_call_evSet c1_dbl1_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)
    (by decide) 32#32 b him13 rfl rfl rfl (by exact hsp13) rfl hsh13).trans
    (coreObsIoExec_pointwise fun c₁₅ im₁₅ ⟨him15Eq, him15, hnt15, hnp15, hpc15, hsp15⟩ => ?_)
  rw [him15Eq] at him15 ⊢
  -- 0x01ee: m2h(s.aIn, s.dX)
  refine (c1_call_m2h c1_dbl1_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide)
    s.aIn s.dX him15 hnt15 hnp15 hpc15 hsp15).trans
    (coreObsIoExec_pointwise fun c₁₆ im₁₆ ⟨him16, hnt16, hnp16, hpc16, hsp16, hag16⟩ => ?_)
  -- 0x01f2: pop8_f0(c1T2, w8OfNat s.pVal)
  let r₁₆ := SRegs.ofCore c₁₆
  have hc16 : r₁₆.toCore 0x01f2#32 = c₁₆ := by rw [← hpc16]; exact SRegs.toCore_ofCore hnt16 hnp16
  have hsp16' : r₁₆.sp = c1Sp := hsp16
  have hb16 := (coreObsIoExec_of_slBlock4S c1_dbl0_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 r₁₆ im₁₆ []
    (coreImemLoaded_of_imemMatchesImage 1 him16) (by simp [SLBlock4PreS, c1B_01f2, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c1B_01f2, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb16
  refine (hb16.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc16.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁₇ im₁₇ ⟨hc17, him17⟩ => ?_)
  subst hc17
  rw [him17]
  refine (c1_call_pop8 c1_pop8_f0_cert c1_dbl1_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (by decide) (by decide) (ptr := c1T2) (ws := w8OfNat s.pVal) him16 rfl rfl rfl (by exact hsp16')
    (by simp [SRegs.toCore, BioRegs.get, hsp16', c1Sp, c1T2]) (w8_len _) c1_stack_t2
    (by decide)).trans
    (coreObsIoExec_pointwise fun c₁₈ im₁₈ ⟨him18, hnt18, hnp18, hpc18, hsp18, ht2W18, hag18⟩ => ?_)
  have ht2Val18 : (imemReadFe8 im₁₈ c1T2).val = s.pVal := c1_readFe8_of_words ht2W18 hsP
  -- 0x01f6: feDbl(c1T2, c1T2)
  let r₁₈ := SRegs.ofCore c₁₈
  have hc18 : r₁₈.toCore 0x01f6#32 = c₁₈ := by rw [← hpc18]; exact SRegs.toCore_ofCore hnt18 hnp18
  have hsp18' : r₁₈.sp = c1Sp := hsp18
  have hb18 := (coreObsIoExec_of_slBlock4S c1_dbl0_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    r₁₈ im₁₈ [] (coreImemLoaded_of_imemMatchesImage 1 him18)
    (by simp [SLBlock4PreS, c1B_01f6, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c1B_01f6, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb18
  refine (hb18.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc18.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁₉ im₁₉ ⟨hc19, him19⟩ => ?_)
  subst hc19
  rw [him19]
  refine (c1_call_feDbl c1_dbl1_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)
    (by decide) (outPtr := c1T2) (xPtr := c1T2) him18 rfl rfl rfl (by exact hsp18')
    (by simp [SRegs.toCore, BioRegs.get, hsp18', c1Sp, c1T2])
    (by simp [SRegs.toCore, BioRegs.get, hsp18', c1Sp, c1T2])
    c1_stack_t2 (by decide) ⟨c1_local_of_stack c1_stack_t2.1, c1_stack_t2.2⟩ (.inl rfl)).trans
    (coreObsIoExec_pointwise fun c₂₀ im₂₀ ⟨him20, hnt20, hnp20, hpc20, hsp20, ht2Val20,
      hag20⟩ => ?_)
  have ht1Val20 : (imemReadFe8 im₂₀ c1T1).val = s.y4 := by
    rw [c1_readFe8_of_agree hag20 (by decide) (by decide) (by decide),
      c1_readFe8_of_agree hag18 (by decide) (by decide) (by decide),
      c1_readFe8_of_agree hag16 (by decide) (by decide) (by decide)]
    exact c1_readFe8_of_words ht1W13 hsY4
  -- 0x01fc: feSub(c1CurY, c1T2, c1T1)
  let r₂₀ := SRegs.ofCore c₂₀
  have hc20 : r₂₀.toCore 0x01fc#32 = c₂₀ := by rw [← hpc20]; exact SRegs.toCore_ofCore hnt20 hnp20
  have hsp20' : r₂₀.sp = c1Sp := hsp20
  have hb20 := (coreObsIoExec_of_slBlock4S c1_dbl0_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    r₂₀ im₂₀ [] (coreImemLoaded_of_imemMatchesImage 1 him20)
    (by simp [SLBlock4PreS, c1B_01fc, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c1B_01fc, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb20
  refine (hb20.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc20.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₂₁ im₂₁ ⟨hc21, him21⟩ => ?_)
  subst hc21
  rw [him21]
  refine (c1_call_feSub c1_dbl1_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)
    (by decide) (outPtr := c1CurY) (xPtr := c1T2) (yPtr := c1T1) him20 rfl rfl rfl (by exact hsp20')
    (by simp [SRegs.toCore, BioRegs.get, hsp20', c1Sp, c1CurY])
    (by simp [SRegs.toCore, BioRegs.get, hsp20', c1Sp, c1T2])
    (by simp [SRegs.toCore, BioRegs.get, hsp20', c1Sp, c1T1])
    c1_stack_curY (by decide) c1_stack_t2 c1_stack_t1).trans
    (coreObsIoExec_pointwise fun c₂₂ im₂₂ ⟨him22, hnt22, hnp22, hpc22, hsp22, hy22, hag22⟩ => ?_)
  have hy22Eq : (imemReadFe8 im₂₂ c1CurY).val = s.yNew := by
    rw [hy22, ht2Val20, ht2Val18, ht1Val20, ← hsTwoP, ← hsYNew]
  have hy22W : imemReadWords im₂₂ c1CurY 8 = w8OfNat s.yNew := by
    rw [imemReadWords_eq_w8OfNat, hy22Eq]
  have hsh22 : im₂₂.readWord (BitVec.ofNat 10 904) = BitVec.ofNat 32 (bankSh b) := by
    rw [hag22 904 (by decide) (by decide), hag20 904 (by decide) (by decide),
      hag18 904 (by decide) (by decide), hag16 904 (by decide) (by decide)]
    exact hsh13
  have hcnt22 : im₂₂.readWord (BitVec.ofNat 10 909) = BitVec.ofNat 32 cnt := by
    rw [hag22 909 (by decide) (by decide), hag20 909 (by decide) (by decide),
      hag18 909 (by decide) (by decide), hag16 909 (by decide) (by decide),
      hag13 909 (by decide) (by decide), hag9 909 (by decide) (by decide),
      hag2 909 (by decide) (by decide) (by decide)]
    exact hcntW
  -- 0x0204: evWait(64)
  let r₂₂ := SRegs.ofCore c₂₂
  have hc22 : r₂₂.toCore 0x0204#32 = c₂₂ := by rw [← hpc22]; exact SRegs.toCore_ofCore hnt22 hnp22
  have hb22 := (coreObsIoExec_of_slBlock4S c1_dbl0_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    r₂₂ im₂₂ [] (coreImemLoaded_of_imemMatchesImage 1 him22)
    (by simp [SLBlock4PreS, c1B_0204, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c1B_0204, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb22
  refine (hb22.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc22.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₂₃ im₂₃ ⟨hc23, him23⟩ => ?_)
  subst hc23
  rw [him23]
  refine (c1_call_evWait c1_dbl1_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)
    (by decide) 64#32 b (c1_ev_nz 64#32 b (by simp)) him22 rfl rfl rfl (by exact hsp22) rfl
    hsh22).trans
    (coreObsIoExec_pointwise fun c₂₄ im₂₄ ⟨him24Eq, him24, hnt24, hnp24, hpc24, hsp24⟩ => ?_)
  rw [him24Eq] at him24 ⊢
  -- 0x020a: lw a3, 20(sp); addi a3, a3, -1; sw a3, 20(sp)
  let r₂₄ := SRegs.ofCore c₂₄
  have hc24 : r₂₄.toCore 0x020a#32 = c₂₄ := by rw [← hpc24]; exact SRegs.toCore_ofCore hnt24 hnp24
  have hsp24 : r₂₄.sp = c1Sp := hsp24
  have hb24 := (coreObsIoExec_of_slBlock4S c1_dbl0_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    r₂₄ im₂₂ [] (coreImemLoaded_of_imemMatchesImage 1 him24)
    (by
      simp [SLBlock4PreS, c1B_020a, Mini4PreS, SRegs.get, SRegs.set, execMini4S, hsp24, c1Sp,
        isLocalWordAddr, isCoreStackAddr, coreStackBase])).1
  dsimp only [evalSLBlock4S, c1B_020a, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb24
  rw [show r₂₄.sp + BitVec.setWidth 32 (20 : Int64).toBitVec = c1CntAddr by rw [hsp24]; decide,
    show BitVec.extractLsb' 2 10 c1CntAddr = BitVec.ofNat 10 909 by decide, hcnt22,
    c1_add_neg1_ofNat hcntPos hcntHi] at hb24
  refine (hb24.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc24.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₂₅ im₂₅ ⟨hc25, him25⟩ => ?_)
  subst hc25
  rw [him25]
  let imW := im₂₂.writeWord (BitVec.ofNat 10 909) (BitVec.ofNat 32 (cnt - 1))
  have hagW : imemAgreeOutside im₂₂ imW 909 910 := c1_writeWord_agree im₂₂ 909 _ (by decide)
  have himW : ImemMatchesImage imW (imgOfCore 1) := c1_imem_preserve him24 hagW (by decide)
  have hshW : imW.readWord (BitVec.ofNat 10 904) = BitVec.ofNat 32 (bankSh b) := by
    rw [hagW 904 (by decide) (by decide)]; exact hsh22
  have hcntW' : imW.readWord (BitVec.ofNat 10 909) = BitVec.ofNat 32 (cnt - 1) := by
    exact WordMem.readWord_writeWord_same im₂₂ _ _
  have hyW : imemReadWords imW c1CurY 8 = w8OfNat s.yNew := by
    rw [imemReadWords_eq_w8OfNat, c1_readFe8_of_agree hagW (by decide) (by decide) (by decide),
      hy22Eq]
  -- 0x0210: beqz a3, +6 (0x0216)
  let r₂₅ := { r₂₄ with a3 := BitVec.ofNat 32 (cnt - 1) }
  have hbeq : (BitVec.ofNat 32 (cnt - 1) == 0#32) = isLast := by
    rw [hlast]
    by_cases h1 : cnt = 1
    · subst h1; decide
    · have hnz : cnt - 1 ≠ 0 := by omega
      have hne : BitVec.ofNat 32 (cnt - 1) ≠ 0#32 := by
        intro heq
        have := congrArg BitVec.toNat heq
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : cnt - 1 < 2 ^ 32)] at this
        omega
      simp [h1, hne]
  have hbr25 := branchS_exec c1_dbl1_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 r₂₅ imW
    (coreImemLoaded_of_imemMatchesImage 1 himW)
    (taken := isLast) (nextPc := if isLast then 0x0216 else 0x0212)
    (by simpa [evalBrCond, SRegs.get, r₂₅] using hbeq)
    (by cases isLast <;> decide)
  -- Tail: 0x0216 (evSet 128) -> 0x021c (evAdv) -> 0x021e (lw a3, 20(sp)) -> 0x0220 (bnez)
  have htail : ∀ cT, cT.trapped = false → cT.pendingWb = none → cT.pc = 0x0216#32 →
      cT.regs.get .sp = c1Sp →
      CoreObsIoExec 1
        ((0x0216#32, none, .pure) :: (0x021a#32, none, .pure) ::
          evSetTrace 0x03dc c1ShAddr (128#24 <<< bankSh b) ++
          (0x021c#32, none, .pure) :: evAdvWaitATrace 0x03e8 c1ShAddr (bankSh b) ++
          [(0x021e#32, some (false, c1CntAddr, 4), .pure), (0x0220#32, none, .pure)])
        (fun c im => c = cT ∧ im = imW)
        (fun c' im' =>
          ImemMatchesImage im' (imgOfCore 1) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
          c'.pc = (if isLast then 0x0222#32 else 0x01ca#32) ∧ c'.regs.get .sp = c1Sp ∧
          im'.readWord (BitVec.ofNat 10 904) = BitVec.ofNat 32 (bankSh (nextBank3 b)) ∧
          im'.readWord (BitVec.ofNat 10 909) = BitVec.ofNat 32 (cnt - 1) ∧
          (imemReadFe8 im' c1CurY).val = s.yNew ∧
          (∀ w : Nat, w < 1024 → (905 ≤ w ∧ w ≤ 908) ∨ (910 ≤ w ∧ w < 976) ∨
            (984 ≤ w ∧ w < 992) →
            im'.readWord (BitVec.ofNat 10 w) = im₀.readWord (BitVec.ofNat 10 w))) := by
    intro cT hntT hnpT hpcT hspT
    let rT := SRegs.ofCore cT
    have hcT : rT.toCore 0x0216#32 = cT := by rw [← hpcT]; exact SRegs.toCore_ofCore hntT hnpT
    have hbT :=
      (coreObsIoExec_of_slBlock4S c1_dbl0_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      rT imW [] (coreImemLoaded_of_imemMatchesImage 1 himW)
      (by simp [SLBlock4PreS, c1B_0216, Mini4PreS])).1
    dsimp only [evalSLBlock4S, c1B_0216, execMini4S, slBlockEndPc, evalImmOp4,
      SRegs.get, SRegs.set] at hbT
    refine (hbT.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hcT.symm, himx⟩) fun _ _ h => h).trans
      (coreObsIoExec_pointwise fun c₂₆ im₂₆ ⟨hc26, him26⟩ => ?_)
    subst hc26
    rw [him26]
    have h128eq : BitVec.setWidth 24 (128#32 <<< bankSh b) = 128#24 <<< bankSh b := by
      have hb : b = 0 ∨ b = 1 ∨ b = 2 := by
        rcases b with ⟨n, hn⟩
        match n, hn with
        | 0, _ => exact .inl rfl
        | 1, _ => exact .inr (.inl rfl)
        | 2, _ => exact .inr (.inr rfl)
      rcases hb with rfl | rfl | rfl <;> decide
    rw [← h128eq]
    refine (c1_call_evSet c1_dbl1_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      (by decide) (by decide) 128#32 b himW rfl rfl rfl (by exact hspT) rfl hshW).trans
      (coreObsIoExec_pointwise fun c₂₇ im₂₇
      ⟨him27Eq, him27, hnt27, hnp27, hpc27, hsp27⟩ => ?_)
    rw [him27Eq] at him27 ⊢
    refine (c1_call_evAdv c1_dbl2_parts.1 (by decide) (by decide) b him27 hnt27 hnp27 hpc27 hsp27
      hshW).trans (coreObsIoExec_pointwise fun c₂₈ im₂₈
      ⟨him28, hnt28, hnp28, hpc28, hsp28, hsh28, hag28⟩ => ?_)
    have hcnt28 : im₂₈.readWord (BitVec.ofNat 10 909) = BitVec.ofNat 32 (cnt - 1) := by
      rw [hag28 909 (by decide) (by decide)]; exact hcntW'
    let r₂₈ := SRegs.ofCore c₂₈
    have hc28 : r₂₈.toCore 0x021e#32 = c₂₈ := by rw [← hpc28]; exact SRegs.toCore_ofCore hnt28 hnp28
    have hsp28' : r₂₈.sp = c1Sp := hsp28
    have hb28 := (coreObsIoExec_of_slBlock4S
      c1_dbl0_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 r₂₈ im₂₈ []
      (coreImemLoaded_of_imemMatchesImage 1 him28)
      (by simp [SLBlock4PreS, c1B_021e, Mini4PreS, SRegs.get, hsp28', c1Sp, isLocalWordAddr])).1
    dsimp only [evalSLBlock4S, c1B_021e, execMini4S, slBlockEndPc, evalImmOp4,
      SRegs.get, SRegs.set] at hb28
    rw [show r₂₈.sp + BitVec.setWidth 32 (20 : Int64).toBitVec = c1CntAddr by rw [hsp28']; decide,
      show BitVec.extractLsb' 2 10 c1CntAddr = BitVec.ofNat 10 909 by decide, hcnt28] at hb28
    refine (hb28.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc28.symm, himx⟩) fun _ _ h => h).trans
      (coreObsIoExec_pointwise fun c₂₉ im₂₉ ⟨hc29, him29⟩ => ?_)
    subst hc29
    rw [him29]
    let r₂₉ := { r₂₈ with a3 := BitVec.ofNat 32 (cnt - 1) }
    have hbr29 := branchS_exec c1_dbl2_parts.2.1 r₂₉ im₂₈
      (coreImemLoaded_of_imemMatchesImage 1 him28)
      (taken := !isLast) (nextPc := if isLast then 0x0222 else 0x01ca)
      (by simp [evalBrCond, SRegs.get, r₂₉, bne, hbeq])
      (by cases isLast <;> decide)
    refine hbr29.conseq (fun _ _ h => h) fun c' im' ⟨hc', him'⟩ => ?_
    subst hc'
    rw [him']
    have hpcEnd : BitVec.ofNat 32 (if isLast then 0x0222 else 0x01ca) =
        if isLast then 0x0222#32 else 0x01ca#32 := by cases isLast <;> rfl
    have hyEnd : (imemReadFe8 im₂₈ c1CurY).val = s.yNew := by
      rw [c1_readFe8_of_agree hag28 (by decide) (by decide) (by decide),
        c1_readFe8_of_agree hagW (by decide) (by decide) (by decide)]
      exact hy22Eq
    have hpresAll : ∀ w : Nat, w < 1024 → (905 ≤ w ∧ w ≤ 908) ∨ (910 ≤ w ∧ w < 976) ∨
        (984 ≤ w ∧ w < 992) →
        im₂₈.readWord (BitVec.ofNat 10 w) = im₀.readWord (BitVec.ofNat 10 w) := by
      intro w hw hrg
      have hne : w ≠ 904 ∧ w ≠ 909 ∧ (w < 884 ∨ 904 ≤ w) ∧ (w < 976 ∨ 984 ≤ w) ∧
          (w < 992 ∨ 1024 ≤ w) := by omega
      rw [hag28 w hw (by omega), hagW w hw (by omega), hag22 w hw (by simp [c1CurY]; omega),
        hag20 w hw (by simp [c1T2]; omega), hag18 w hw (by simp [c1T2]; omega),
        hag16 w hw (by omega), hag13 w hw (by simp [c1T1]; omega), hag9 w hw (by omega),
        hag2 w hw (by omega) (by simp [c1T0]; omega)]
    exact ⟨him28, rfl, rfl, hpcEnd, hsp28', hsh28, hcnt28, hyEnd, hpresAll⟩
  cases isLast
  · simp only [Bool.false_eq_true, ↓reduceIte, List.cons_append] at hbr25 ⊢
    refine hbr25.trans (coreObsIoExec_pointwise fun c₂₆ im₂₆ ⟨hc26, him26⟩ => ?_)
    subst hc26 him26
    have hb26 := (coreObsIoExec_of_slBlock4S
      c1_dbl0_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 r₂₅ imW []
      (coreImemLoaded_of_imemMatchesImage 1 himW)
      (by simp [SLBlock4PreS, c1B_0212, Mini4PreS])).1
    dsimp only [evalSLBlock4S, c1B_0212, execMini4S, slBlockEndPc, evalImmOp4,
      SRegs.get, SRegs.set, r₂₅] at hb26
    refine hb26.trans (coreObsIoExec_pointwise fun c₂₇ im₂₇ ⟨hc27, him27⟩ => ?_)
    subst hc27 him27
    refine (c1_call_push8 c1_push8_f2_cert
      c1_dbl1_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      (by decide) (by decide) (ptr := c1CurY) himW rfl rfl rfl (by exact hsp24)
      (by simp [SRegs.toCore, BioRegs.get, hsp24, c1Sp, c1CurY]) hyW
      ⟨c1_local_of_stack c1_stack_curY.1, c1_stack_curY.2⟩).trans
      (coreObsIoExec_pointwise fun c₂₈ im₂₈ ⟨him28Eq, _, hnt28, hnp28, hpc28, hsp28⟩ => ?_)
    rw [him28Eq]
    exact htail c₂₈ hnt28 hnp28 hpc28 hsp28
  · simp only [↓reduceIte, List.nil_append] at hbr25 ⊢
    refine hbr25.trans (coreObsIoExec_pointwise fun c₂₆ im₂₆ ⟨hc26, him26⟩ => ?_)
    subst hc26
    rw [him26]
    exact htail (r₂₅.toCore 0x0216#32) rfl rfl rfl hsp24

private theorem c1_dbl_loop_exec :
    ∀ (b : Fin 3) (steps : List Ecdh4DblStep) (hne : steps ≠ [])
      (hsteps : ∀ i (hi : i < steps.length),
        let s := steps[i]
        s.dVal = ecdh4Sqr s.yIn ∧ s.y4 < 2 ^ 256 ∧ s.pVal < 2 ^ 256 ∧
        s.twoP = ecdh4Dbl s.pVal ∧ s.yNew = ecdh4Sub s.twoP s.y4)
      (hchain : ∀ i (hi : i + 1 < steps.length), steps[i + 1].yIn = steps[i].yNew)
      (_ : steps.length < 2 ^ 31)
      {c₀ : BioCoreState} {im₀ : Imem},
      ImemMatchesImage im₀ (imgOfCore 1) → c₀.trapped = false → c₀.pendingWb = none →
      c₀.pc = 0x01ca#32 → c₀.regs.get .sp = c1Sp →
      im₀.readWord (BitVec.ofNat 10 904) = BitVec.ofNat 32 (bankSh b) →
      im₀.readWord (BitVec.ofNat 10 909) = BitVec.ofNat 32 steps.length →
      (imemReadFe8 im₀ c1CurY).val = (steps.head hne).yIn →
      CoreObsIoExec 1 (c1DblLoopTrace b steps)
        (fun c im => c = c₀ ∧ im = im₀)
        (fun c' im' =>
          ImemMatchesImage im' (imgOfCore 1) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
          c'.pc = 0x0222#32 ∧ c'.regs.get .sp = c1Sp ∧
          im'.readWord (BitVec.ofNat 10 904) =
            BitVec.ofNat 32 (bankSh (Nat.iterate nextBank3 steps.length b)) ∧
          (imemReadFe8 im' c1CurY).val = (steps.getLast hne).yNew ∧
          (∀ w : Nat, w < 1024 → (905 ≤ w ∧ w ≤ 908) ∨ (910 ≤ w ∧ w < 976) ∨
            (984 ≤ w ∧ w < 992) →
            im'.readWord (BitVec.ofNat 10 w) = im₀.readWord (BitVec.ofNat 10 w)))
  | _, [], hne, _, _, _, _, _, _, _, _, _, _, _, _, _ => absurd rfl hne
  | b, [s], _, hsteps, _, _, c₀, im₀, him, hnt, hnp, hpc, hsp, hsh, hcnt, hy => by
    dsimp only [c1DblLoopTrace]
    have hs := hsteps 0 (by simp)
    refine (c1_dbl_iter_exec b s 1 true (by decide) (by decide) rfl
      hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2 him hnt hnp hpc hsp hsh hcnt hy).conseq
      (fun _ _ h => h) fun c' im' ⟨him', hnt', hnp', hpc', hsp', hsh', _, hy', hpres'⟩ =>
      ⟨him', hnt', hnp', by simpa using hpc', hsp', hsh', hy', hpres'⟩
  | b, s :: s2 :: rest, _, hsteps, hchain, hlenHi, c₀, im₀, him, hnt, hnp, hpc, hsp, hsh, hcnt,
      hy => by
    dsimp only [c1DblLoopTrace]
    have hs := hsteps 0 (by simp)
    have hlast : false = decide ((s :: s2 :: rest).length = 1) := by simp
    refine (c1_dbl_iter_exec b s (s :: s2 :: rest).length false (by simp) hlenHi hlast
      hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2 him hnt hnp hpc hsp hsh hcnt hy).trans
      (coreObsIoExec_pointwise fun c₁ im₁ ⟨him1, hnt1, hnp1, hpc1, hsp1, hsh1, hcnt1, hy1,
        hpres1⟩ => ?_)
    have hrec := c1_dbl_loop_exec (nextBank3 b) (s2 :: rest) (by simp)
      (fun i hi => hsteps (i + 1) (by simpa using Nat.succ_lt_succ hi))
      (fun i hi => hchain (i + 1) (by simpa using Nat.succ_lt_succ hi))
      (by simp only [List.length_cons] at hlenHi ⊢; omega)
      him1 hnt1 hnp1 (by simpa using hpc1) hsp1 hsh1
      (by simpa [List.length_cons] using hcnt1)
      (by simpa [hy1] using (hchain 0 (by simp)).symm)
    refine hrec.conseq (fun _ _ h => h) fun c' im' ⟨him', hnt', hnp', hpc', hsp', hsh', hy',
      hpres'⟩ => ?_
    have hsh'' : im'.readWord (BitVec.ofNat 10 904) =
        BitVec.ofNat 32 (bankSh (Nat.iterate nextBank3 (s :: s2 :: rest).length b)) := by
      have hcomm : ∀ (n : Nat) (x : Fin 3),
          Nat.iterate nextBank3 n (nextBank3 x) = nextBank3 (Nat.iterate nextBank3 n x) := by
        intro n
        induction n with
        | zero => intro _; rfl
        | succ k ih =>
          intro x
          exact congrArg nextBank3 (ih x)
      simpa [List.length_cons, Nat.iterate, hcomm] using hsh'
    exact ⟨him', hnt', hnp', hpc', hsp', hsh'', hy',
      fun w hw hrg => (hpres' w hw hrg).trans (hpres1 w hw hrg)⟩

/-! ## 5. Full `do_dbl_n_c1` Theorem (`0x0178..0x0224`) -/

theorem c1_do_dbl_n_exec (b : Fin 3) (scan : Bool) (tblY : Nat → Nat)
    (yIn mag sgn : Nat) (zeroQ : Bool) (steps : List Ecdh4DblStep) (hne : steps ≠ [])
    (hm : mag < 9) (hsgn : sgn = 0 ∨ sgn = 1) (htblLe : ∀ i < 8, tblY i ≤ p256)
    (hyIn : yIn = (steps.head hne).yIn)
    (hsteps : ∀ i (hi : i < steps.length),
      let s := steps[i]
      s.dVal = ecdh4Sqr s.yIn ∧ s.y4 < 2 ^ 256 ∧ s.pVal < 2 ^ 256 ∧
      s.twoP = ecdh4Dbl s.pVal ∧ s.yNew = ecdh4Sub s.twoP s.y4)
    (hchain : ∀ i (hi : i + 1 < steps.length), steps[i + 1].yIn = steps[i].yNew)
    (hlenHi : steps.length < 2 ^ 31)
    {ra : BitVec 32} (hra : ra &&& ~~~1#32 = ra)
    {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 1)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = 0x0178#32) (hsp : c₀.regs.get .sp = c1Sp) (hra0 : c₀.regs.get .ra = ra)
    (ha0 : c₀.regs.get .a0 = BitVec.ofNat 32 steps.length)
    (ha1 : c₀.regs.get .a1 = if scan then 1#32 else 0#32)
    (hsh : im₀.readWord (BitVec.ofNat 10 904) = BitVec.ofNat 32 (bankSh b))
    (hy0 : (imemReadFe8 im₀ c1CurY).val = yIn)
    (htbl0 : ∀ i < 8, (imemReadFe8 im₀ (c1TblY i)).val = tblY i) :
    CoreObsIoExec 1 (c1DblNTrace b scan yIn mag sgn zeroQ steps)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 1) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = ra ∧ c'.regs.get .sp = c1Sp ∧
        im'.readWord (BitVec.ofNat 10 904) =
          BitVec.ofNat 32 (bankSh (Nat.iterate nextBank3 steps.length (nextBank3 b))) ∧
        im'.readWord (BitVec.ofNat 10 905) = im₀.readWord (BitVec.ofNat 10 905) ∧
        (imemReadFe8 im' c1CurY).val = (steps.getLast hne).yNew ∧
        (∀ i < 8, (imemReadFe8 im' (c1TblY i)).val = tblY i) ∧
        (scan = true →
          im'.readWord (BitVec.ofNat 10 906) = (if zeroQ then 0xffffffff#32 else 0#32) ∧
          (imemReadFe8 im' c1Qy).val =
            ecdh4Cneg (if mag = 0 then 0 else tblY (mag - 1)) (decide (sgn = 1)))) := by
  dsimp only [c1DblNTrace]
  simp only [List.flatten_cons, List.flatten_nil]
  -- 0x0178: sw ra, 16(sp); sw a0, 20(sp)
  let r₀ := SRegs.ofCore c₀
  have hc0 : r₀.toCore 0x0178#32 = c₀ := by rw [← hpc]; exact SRegs.toCore_ofCore hnt hnp
  have hsp0 : r₀.sp = c1Sp := hsp
  have hra0' : r₀.ra = ra := hra0
  have ha0' : r₀.a0 = BitVec.ofNat 32 steps.length := ha0
  have ha1' : r₀.a1 = if scan then 1#32 else 0#32 := ha1
  have hb0 := (coreObsIoExec_of_slBlock4S c1_dbl0_parts.1 r₀ im₀ []
    (coreImemLoaded_of_imemMatchesImage 1 him)
    (by
      simp [SLBlock4PreS, c1B_0178, Mini4PreS, SRegs.get, execMini4S, hsp0, c1Sp,
        isCoreStackAddr, coreStackBase])).1
  dsimp only [evalSLBlock4S, c1B_0178, execMini4S, slBlockEndPc, SRegs.get, SRegs.set] at hb0
  rw [show r₀.sp + BitVec.setWidth 32 (16 : Int64).toBitVec = c1RaAddr by rw [hsp0]; decide,
    show r₀.sp + BitVec.setWidth 32 (20 : Int64).toBitVec = c1CntAddr by rw [hsp0]; decide,
    show BitVec.extractLsb' 2 10 c1RaAddr = BitVec.ofNat 10 908 by decide,
    show BitVec.extractLsb' 2 10 c1CntAddr = BitVec.ofNat 10 909 by decide,
    hra0', ha0'] at hb0
  refine (hb0.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc0.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨hc1, him1⟩ => ?_)
  subst hc1
  rw [him1]
  let imA := (im₀.writeWord (BitVec.ofNat 10 908) ra).writeWord (BitVec.ofNat 10 909)
    (BitVec.ofNat 32 steps.length)
  have hagA : imemAgreeOutside im₀ imA 908 910 := fun w hw hout => by
    rw [c1_writeWord_agree _ 909 _ (by decide) w hw (by omega)]
    exact c1_writeWord_agree im₀ 908 _ (by decide) w hw (by omega)
  have himA : ImemMatchesImage imA (imgOfCore 1) := c1_imem_preserve him hagA (by decide)
  -- Common continuation from 0x01c8: evAdv -> dblLoop -> lw ra -> ret
  have hcont : ∀ (cM : BioCoreState) (imM : Imem),
      ImemMatchesImage imM (imgOfCore 1) → cM.trapped = false → cM.pendingWb = none →
      cM.pc = 0x01c8#32 → cM.regs.get .sp = c1Sp →
      imM.readWord (BitVec.ofNat 10 904) = BitVec.ofNat 32 (bankSh b) →
      imM.readWord (BitVec.ofNat 10 905) = im₀.readWord (BitVec.ofNat 10 905) →
      imM.readWord (BitVec.ofNat 10 908) = ra →
      imM.readWord (BitVec.ofNat 10 909) = BitVec.ofNat 32 steps.length →
      (imemReadFe8 imM c1CurY).val = yIn →
      (∀ i < 8, (imemReadFe8 imM (c1TblY i)).val = tblY i) →
      (scan = true →
        imM.readWord (BitVec.ofNat 10 906) = (if zeroQ then 0xffffffff#32 else 0#32) ∧
        (imemReadFe8 imM c1Qy).val =
          ecdh4Cneg (if mag = 0 then 0 else tblY (mag - 1)) (decide (sgn = 1))) →
      CoreObsIoExec 1
        ((0x01c8#32, none, .pure) :: evAdvWaitATrace 0x03e8 c1ShAddr (bankSh b) ++
          c1DblLoopTrace (nextBank3 b) steps ++
          [(0x0222#32, some (false, c1RaAddr, 4), .pure), (0x0224#32, none, .pure)])
        (fun c im => c = cM ∧ im = imM)
        (fun c' im' =>
          ImemMatchesImage im' (imgOfCore 1) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
          c'.pc = ra ∧ c'.regs.get .sp = c1Sp ∧
          im'.readWord (BitVec.ofNat 10 904) =
            BitVec.ofNat 32 (bankSh (Nat.iterate nextBank3 steps.length (nextBank3 b))) ∧
          im'.readWord (BitVec.ofNat 10 905) = im₀.readWord (BitVec.ofNat 10 905) ∧
          (imemReadFe8 im' c1CurY).val = (steps.getLast hne).yNew ∧
          (∀ i < 8, (imemReadFe8 im' (c1TblY i)).val = tblY i) ∧
          (scan = true →
            im'.readWord (BitVec.ofNat 10 906) = (if zeroQ then 0xffffffff#32 else 0#32) ∧
            (imemReadFe8 im' c1Qy).val =
              ecdh4Cneg (if mag = 0 then 0 else tblY (mag - 1)) (decide (sgn = 1)))) := by
    intro cM imM himM hntM hnpM hpcM hspM hshM hwinM hraM hcntM hyM htblM hscM
    rw [List.append_assoc]
    refine (c1_call_evAdv c1_dbl1_parts.2.2.2.2.2.2.2.2.1 (by decide) (by decide) b
      himM hntM hnpM hpcM hspM hshM).trans
      (coreObsIoExec_pointwise fun c₂ im₂ ⟨him2, hnt2, hnp2, hpc2, hsp2, hsh2, hag2⟩ => ?_)
    have hcnt2 : im₂.readWord (BitVec.ofNat 10 909) = BitVec.ofNat 32 steps.length := by
      rw [hag2 909 (by decide) (by decide)]; exact hcntM
    have hy2 : (imemReadFe8 im₂ c1CurY).val = (steps.head hne).yIn := by
      rw [c1_readFe8_of_agree hag2 (by decide) (by decide) (by decide), hyM, hyIn]
    refine (c1_dbl_loop_exec (nextBank3 b) steps hne hsteps hchain hlenHi
      him2 hnt2 hnp2 hpc2 hsp2 hsh2 hcnt2 hy2).trans
      (coreObsIoExec_pointwise fun c₃ im₃ ⟨him3, hnt3, hnp3, hpc3, hsp3, hsh3, hy3, hpres3⟩ => ?_)
    have hra3 : im₃.readWord (BitVec.ofNat 10 908) = ra := by
      rw [hpres3 908 (by decide) (by decide), hag2 908 (by decide) (by decide)]; exact hraM
    let r₃ := SRegs.ofCore c₃
    have hc3 : r₃.toCore 0x0222#32 = c₃ := by rw [← hpc3]; exact SRegs.toCore_ofCore hnt3 hnp3
    have hsp3' : r₃.sp = c1Sp := hsp3
    have hb3 := (coreObsIoExec_of_slBlock4S
      c1_dbl0_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 r₃ im₃ []
      (coreImemLoaded_of_imemMatchesImage 1 him3)
      (by simp [SLBlock4PreS, c1B_0222, Mini4PreS, SRegs.get, hsp3', c1Sp, isLocalWordAddr])).1
    dsimp only [evalSLBlock4S, c1B_0222, execMini4S, slBlockEndPc, evalImmOp4,
      SRegs.get, SRegs.set] at hb3
    rw [show r₃.sp + BitVec.setWidth 32 (16 : Int64).toBitVec = c1RaAddr by rw [hsp3']; decide,
      show BitVec.extractLsb' 2 10 c1RaAddr = BitVec.ofNat 10 908 by decide, hra3] at hb3
    refine (hb3.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc3.symm, himx⟩) fun _ _ h => h).trans
      (coreObsIoExec_pointwise fun c₄ im₄ ⟨hc4, him4⟩ => ?_)
    subst hc4
    rw [him4]
    have hret := retS_exec c1_dbl2_parts.2.2 { r₃ with ra := ra } im₃
      (coreImemLoaded_of_imemMatchesImage 1 him3)
    refine hret.conseq (fun _ _ h => h) fun c' im' ⟨hc', him'⟩ => ?_
    subst hc'
    rw [him']
    have hwin3 : im₃.readWord (BitVec.ofNat 10 905) = im₀.readWord (BitVec.ofNat 10 905) := by
      rw [hpres3 905 (by decide) (by decide), hag2 905 (by decide) (by decide)]; exact hwinM
    have htbl3 : ∀ i < 8, (imemReadFe8 im₃ (c1TblY i)).val = tblY i := by
      intro i hi
      have hti := c1_tblY_toNat hi
      have hfe : imemReadFe8 im₃ (c1TblY i) = imemReadFe8 imM (c1TblY i) := by
        have hword : ∀ k < 8,
            im₃.readWord (BitVec.ofNat 10 ((c1TblY i + BitVec.ofNat 32 (4 * k)).toNat / 4)) =
            imM.readWord (BitVec.ofNat 10 ((c1TblY i + BitVec.ofNat 32 (4 * k)).toNat / 4)) := by
          intro k hk
          have hidx : (c1TblY i + BitVec.ofNat 32 (4 * k)).toNat / 4 = (c1TblY i).toNat / 4 +
            k := by
            rw [bv32_add_const_toNat (by omega)]; omega
          rw [hidx, hpres3 _ (by omega) (by omega), hag2 _ (by omega) (by omega)]
        unfold imemReadFe8
        have h0 := hword 0 (by decide)
        have h1 := hword 1 (by decide)
        have h2 := hword 2 (by decide)
        have h3 := hword 3 (by decide)
        have h4 := hword 4 (by decide)
        have h5 := hword 5 (by decide)
        have h6 := hword 6 (by decide)
        have h7 := hword 7 (by decide)
        simp only [Nat.mul_zero, BitVec.add_zero] at h0
        rw [h0, h1, h2, h3, h4, h5, h6, h7]
      rw [congrArg Fe8.val hfe]
      exact htblM i hi
    have hsc3 : scan = true →
        im₃.readWord (BitVec.ofNat 10 906) = (if zeroQ then 0xffffffff#32 else 0#32) ∧
        (imemReadFe8 im₃ c1Qy).val =
          ecdh4Cneg (if mag = 0 then 0 else tblY (mag - 1)) (decide (sgn = 1)) := by
      intro hst
      obtain ⟨hzqM, hqyM⟩ := hscM hst
      have hzq3 : im₃.readWord (BitVec.ofNat 10 906) =
          (if zeroQ then 0xffffffff#32 else 0#32) := by
        rw [hpres3 906 (by decide) (by decide), hag2 906 (by decide) (by decide)]; exact hzqM
      have hqy3 : (imemReadFe8 im₃ c1Qy).val = (imemReadFe8 imM c1Qy).val := by
        have hword : ∀ k < 8,
            im₃.readWord (BitVec.ofNat 10 ((c1Qy + BitVec.ofNat 32 (4 * k)).toNat / 4)) =
            imM.readWord (BitVec.ofNat 10 ((c1Qy + BitVec.ofNat 32 (4 * k)).toNat / 4)) := by
          intro k hk
          have hqyN : c1Qy.toNat = 0x0f60 := by decide
          have hidx : (c1Qy + BitVec.ofNat 32 (4 * k)).toNat / 4 = 984 + k := by
            rw [bv32_add_const_toNat (by omega)]; omega
          rw [hidx, hpres3 _ (by omega) (by omega), hag2 _ (by omega) (by omega)]
        apply congrArg Fe8.val
        unfold imemReadFe8
        have h0 := hword 0 (by decide)
        have h1 := hword 1 (by decide)
        have h2 := hword 2 (by decide)
        have h3 := hword 3 (by decide)
        have h4 := hword 4 (by decide)
        have h5 := hword 5 (by decide)
        have h6 := hword 6 (by decide)
        have h7 := hword 7 (by decide)
        simp only [Nat.mul_zero, BitVec.add_zero] at h0
        rw [h0, h1, h2, h3, h4, h5, h6, h7]
      exact ⟨hzq3, hqy3.trans hqyM⟩
    exact ⟨him3, rfl, rfl, hra, hsp3', hsh3, hwin3, hy3, htbl3, hsc3⟩
  cases scan
  · -- scan = false: branch taken to 0x01c4
    have hbr1 := branchS_exec c1_dbl1_parts.1 r₀ imA
      (coreImemLoaded_of_imemMatchesImage 1 himA) (taken := true) (nextPc := 0x01c4)
      (by simp [evalBrCond, SRegs.get, ha1']) (by decide)
    simp only [Bool.false_eq_true, ↓reduceIte, List.cons_append, List.append_assoc]
    refine hbr1.trans (coreObsIoExec_pointwise fun c₂ im₂ ⟨hc2, him2⟩ => ?_)
    subst hc2
    rw [him2]
    have hb2 := (coreObsIoExec_of_slBlock4S c1_dbl0_parts.2.2.2.2.2.2.2.1 r₀ imA []
      (coreImemLoaded_of_imemMatchesImage 1 himA) (by simp [SLBlock4PreS, c1B_01c4, Mini4PreS])).1
    dsimp only [evalSLBlock4S, c1B_01c4, execMini4S, slBlockEndPc, evalImmOp4,
      SRegs.get, SRegs.set] at hb2
    refine hb2.trans (coreObsIoExec_pointwise fun c₃ im₃ ⟨hc3, him3⟩ => ?_)
    subst hc3
    rw [him3]
    have hyAW : imemReadWords imA c1CurY 8 = w8OfNat yIn := by
      rw [imemReadWords_eq_w8OfNat, c1_readFe8_of_agree hagA (by decide) (by decide) (by decide),
        hy0]
    refine (c1_call_push8 c1_push8_f1_cert c1_dbl1_parts.2.2.2.2.2.2.2.1 (by decide) (by decide)
      (ptr := c1CurY) himA rfl rfl rfl (by exact hsp0)
      (by simp [SRegs.toCore, BioRegs.get, hsp0, c1Sp, c1CurY]) hyAW
      ⟨c1_local_of_stack c1_stack_curY.1, c1_stack_curY.2⟩).trans
      (coreObsIoExec_pointwise fun c₄ im₄ ⟨him4Eq, him4, hnt4, hnp4, hpc4, hsp4⟩ => ?_)
    rw [him4Eq] at him4 ⊢
    simp only [List.nil_append, List.append_nil, ← List.append_assoc]
    refine (hcont c₄ imA him4 hnt4 hnp4 hpc4 hsp4
      (by rw [hagA 904 (by decide) (by decide)]; exact hsh)
      (by rw [hagA 905 (by decide) (by decide)])
      (by
        rw [c1_writeWord_agree _ 909 _ (by decide) 908 (by decide) (by decide)]
        exact WordMem.readWord_writeWord_same im₀ _ _)
      (WordMem.readWord_writeWord_same _ _ _)
      (by rw [c1_readFe8_of_agree hagA (by decide) (by decide) (by decide)]; exact hy0)
      (fun i hi => by
        rw [c1_readFe8_of_agree hagA (c1_stack_tblY hi).1.2.2 (c1_stack_tblY hi).2
          (.inr (by have := c1_tblY_toNat hi; omega))]
        exact htbl0 i hi)
      (fun h => absurd h (by decide))).conseq (fun _ _ h => h) fun _ _ h => by
        simpa using h
  · -- scan = true: branch not taken -> 0x017e
    have hbr1 := branchS_exec c1_dbl1_parts.1 r₀ imA
      (coreImemLoaded_of_imemMatchesImage 1 himA) (taken := false) (nextPc := 0x017e)
      (by simp [evalBrCond, SRegs.get, ha1']) (by decide)
    simp only [↓reduceIte, List.cons_append]
    refine hbr1.trans (coreObsIoExec_pointwise fun c₂ im₂ ⟨hc2, him2⟩ => ?_)
    subst hc2
    rw [him2]
    let zqW : BitVec 32 := if zeroQ then 0xffffffff#32 else 0#32
    have hb2 := (coreObsIoExec_of_slBlock4S c1_dbl0_parts.2.1 r₀ imA
      [BitVec.ofNat 32 mag, BitVec.ofNat 32 sgn, zqW]
      (coreImemLoaded_of_imemMatchesImage 1 himA)
      (by
        simp [SLBlock4PreS, c1B_017e, Mini4PreS, SRegs.get, SRegs.set, execMini4S, hsp0, c1Sp,
          isCoreStackAddr, coreStackBase])).1
    dsimp only [evalSLBlock4S, c1B_017e, execMini4S, slBlockEndPc, evalImmOp4,
      SRegs.get, SRegs.set, List.headD_cons, List.tail_cons] at hb2
    rw [show r₀.sp + BitVec.setWidth 32 (12 : Int64).toBitVec = c1MagAddr by rw [hsp0]; decide,
      show r₀.sp + BitVec.setWidth 32 (24 : Int64).toBitVec = c1SgnAddr by rw [hsp0]; decide,
      show r₀.sp + BitVec.setWidth 32 (8 : Int64).toBitVec = c1ZeroQAddr by rw [hsp0]; decide,
      show BitVec.extractLsb' 2 10 c1MagAddr = BitVec.ofNat 10 907 by decide,
      show BitVec.extractLsb' 2 10 c1SgnAddr = BitVec.ofNat 10 910 by decide,
      show BitVec.extractLsb' 2 10 c1ZeroQAddr = BitVec.ofNat 10 906 by decide] at hb2
    refine hb2.trans (coreObsIoExec_pointwise fun c₃ im₃ ⟨hc3, him3⟩ => ?_)
    subst hc3
    rw [him3]
    let imB := ((imA.writeWord (BitVec.ofNat 10 907) (BitVec.ofNat 32 mag)).writeWord
      (BitVec.ofNat 10 910) (BitVec.ofNat 32 sgn)).writeWord (BitVec.ofNat 10 906) zqW
    have hagB : imemAgreeOutside imA imB 906 911 := fun w hw hout => by
      rw [c1_writeWord_agree _ 906 _ (by decide) w hw (by omega),
        c1_writeWord_agree _ 910 _ (by decide) w hw (by omega),
        c1_writeWord_agree _ 907 _ (by decide) w hw (by omega)]
    have himB : ImemMatchesImage imB (imgOfCore 1) := c1_imem_preserve himA hagB (by decide)
    have hyBW : imemReadWords imB c1CurY 8 = w8OfNat yIn := by
      rw [imemReadWords_eq_w8OfNat, c1_readFe8_of_agree hagB (by decide) (by decide) (by decide),
        c1_readFe8_of_agree hagA (by decide) (by decide) (by decide), hy0]
    -- 0x018c: push8_f1(c1CurY)
    refine (c1_call_push8 c1_push8_f1_cert c1_dbl1_parts.2.1 (by decide) (by decide)
      (ptr := c1CurY) himB rfl rfl rfl (by exact hsp0)
      (by simp [SRegs.toCore, BioRegs.get, hsp0, c1Sp, c1CurY]) hyBW
      ⟨c1_local_of_stack c1_stack_curY.1, c1_stack_curY.2⟩).trans
      (coreObsIoExec_pointwise fun c₄ im₄ ⟨him4Eq, him4, hnt4, hnp4, hpc4, hsp4⟩ => ?_)
    rw [him4Eq] at him4 ⊢
    -- 0x018e: zero_w(c1Qy, 8)
    let r₄ := SRegs.ofCore c₄
    have hc4 : r₄.toCore 0x018e#32 = c₄ := by rw [← hpc4]; exact SRegs.toCore_ofCore hnt4 hnp4
    have hsp4' : r₄.sp = c1Sp := hsp4
    have hb4 := (coreObsIoExec_of_slBlock4S c1_dbl0_parts.2.2.1 r₄ imB []
      (coreImemLoaded_of_imemMatchesImage 1 him4) (by simp [SLBlock4PreS, c1B_018e, Mini4PreS])).1
    dsimp only [evalSLBlock4S, c1B_018e, execMini4S, slBlockEndPc, evalImmOp4,
      SRegs.get, SRegs.set] at hb4
    refine (hb4.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc4.symm, himx⟩) fun _ _ h => h).trans
      (coreObsIoExec_pointwise fun c₅ im₅ ⟨hc5, him5⟩ => ?_)
    subst hc5
    rw [him5]
    refine (c1_call_zeroW c1_dbl1_parts.2.2.1 (by decide) (by decide) (dstPtr := c1Qy)
      him4 rfl rfl rfl (by exact hsp4')
      (by simp [SRegs.toCore, BioRegs.get, hsp4', c1Sp, c1Qy]) rfl c1_stack_qy (by decide)).trans
      (coreObsIoExec_pointwise fun c₆ im₆ ⟨him6, hnt6, hnp6, hpc6, hsp6, hqy6, hag6⟩ => ?_)
    -- 0x0196: s0=1, s1=c1TblY 0, gp=mag
    have hmag6 : im₆.readWord (BitVec.ofNat 10 907) = BitVec.ofNat 32 mag := by
      rw [hag6 907 (by decide) (by decide),
        c1_writeWord_agree _ 906 _ (by decide) 907 (by decide) (by decide),
        c1_writeWord_agree _ 910 _ (by decide) 907 (by decide) (by decide)]
      exact WordMem.readWord_writeWord_same imA _ _
    let r₆ := SRegs.ofCore c₆
    have hc6 : r₆.toCore 0x0196#32 = c₆ := by rw [← hpc6]; exact SRegs.toCore_ofCore hnt6 hnp6
    have hsp6' : r₆.sp = c1Sp := hsp6
    have hb6 := (coreObsIoExec_of_slBlock4S c1_dbl0_parts.2.2.2.1 r₆ im₆ []
      (coreImemLoaded_of_imemMatchesImage 1 him6)
      (by
        simp [SLBlock4PreS, c1B_0196, Mini4PreS, SRegs.get, SRegs.set, execMini4S, hsp6', c1Sp,
          isLocalWordAddr])).1
    dsimp only [evalSLBlock4S, c1B_0196, execMini4S, slBlockEndPc, evalImmOp4,
      SRegs.get, SRegs.set] at hb6
    rw [show r₆.sp + BitVec.setWidth 32 (12 : Int64).toBitVec = c1MagAddr by rw [hsp6']; decide,
      show BitVec.extractLsb' 2 10 c1MagAddr = BitVec.ofNat 10 907 by decide, hmag6] at hb6
    refine (hb6.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc6.symm, himx⟩) fun _ _ h => h).trans
      (coreObsIoExec_pointwise fun c₇ im₇ ⟨hc7, him7⟩ => ?_)
    subst hc7
    rw [him7]
    have htbl6 : ∀ i < 8, (imemReadFe8 im₆ (c1TblY i)).val = tblY i := by
      intro i hi
      have hti := c1_tblY_toNat hi
      rw [c1_readFe8_of_agree hag6 (c1_stack_tblY hi).1.2.2 (c1_stack_tblY hi).2
          (.inl (by simp [c1Qy]; omega)),
        c1_readFe8_of_agree hagB (c1_stack_tblY hi).1.2.2 (c1_stack_tblY hi).2 (.inr (by omega)),
        c1_readFe8_of_agree hagA (c1_stack_tblY hi).1.2.2 (c1_stack_tblY hi).2 (.inr (by omega))]
      exact htbl0 i hi
    refine (c1_dbl_scan_loop_exec tblY mag hm 8 (by decide) him6 rfl rfl rfl (by exact hsp6')
      rfl (by simp [SRegs.toCore, BioRegs.get, hsp6', c1Sp, c1TblY]) rfl htbl6
      (by rw [hqy6]; split <;> omega)).trans
      (coreObsIoExec_pointwise fun c₈ im₈ ⟨him8, hnt8, hnp8, hpc8, hsp8, hqy8, hag8⟩ => ?_)
    -- 0x01ba: a0=c1Qy, a1=c1Qy, a2=sgn -> feCnegP -> j 0x01c8
    have hsgn8 : im₈.readWord (BitVec.ofNat 10 910) = BitVec.ofNat 32 sgn := by
      rw [hag8 910 (by decide) (by decide), hag6 910 (by decide) (by decide),
        c1_writeWord_agree _ 906 _ (by decide) 910 (by decide) (by decide)]
      exact WordMem.readWord_writeWord_same _ _ _
    let r₈ := SRegs.ofCore c₈
    have hc8 : r₈.toCore 0x01ba#32 = c₈ := by rw [← hpc8]; exact SRegs.toCore_ofCore hnt8 hnp8
    have hsp8' : r₈.sp = c1Sp := hsp8
    have hb8 := (coreObsIoExec_of_slBlock4S c1_dbl0_parts.2.2.2.2.2.2.1 r₈ im₈ []
      (coreImemLoaded_of_imemMatchesImage 1 him8)
      (by
        simp [SLBlock4PreS, c1B_01ba, Mini4PreS, SRegs.get, SRegs.set, execMini4S, hsp8', c1Sp,
          isLocalWordAddr])).1
    dsimp only [evalSLBlock4S, c1B_01ba, execMini4S, slBlockEndPc, evalImmOp4, evalBinOp4,
      SRegs.get, SRegs.set] at hb8
    rw [show r₈.sp + BitVec.setWidth 32 (24 : Int64).toBitVec = c1SgnAddr by rw [hsp8']; decide,
      show BitVec.extractLsb' 2 10 c1SgnAddr = BitVec.ofNat 10 910 by decide, hsgn8] at hb8
    refine (hb8.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc8.symm, himx⟩) fun _ _ h => h).trans
      (coreObsIoExec_pointwise fun c₉ im₉ ⟨hc9, him9⟩ => ?_)
    subst hc9
    rw [him9]
    have hnegOr : BitVec.ofNat 32 sgn = 0#32 ∨ BitVec.ofNat 32 sgn = 1#32 := by
      rcases hsgn with rfl | rfl <;> simp
    have hqyLe : (imemReadFe8 im₈ c1Qy).val ≤ p256 := by
      rw [hqy8]
      split
      · exact Nat.zero_le _
      · exact htblLe (mag - 1) (by omega)
    refine (c1_call_feCnegP c1_dbl1_parts.2.2.2.2.2.1 (by decide) (by decide)
      (outPtr := c1Qy) (xPtr := c1Qy) (neg := BitVec.ofNat 32 sgn)
      him8 rfl rfl rfl (by exact hsp8')
      (by simp [SRegs.toCore, BioRegs.get, hsp8', c1Sp, c1Qy])
      (by simp [SRegs.toCore, BioRegs.get, hsp8', c1Sp, c1Qy]) rfl hnegOr
      c1_stack_qy (by decide) ⟨c1_local_of_stack c1_stack_qy.1, c1_stack_qy.2⟩ (.inl rfl)
      hqyLe).trans
      (coreObsIoExec_pointwise fun c₁₀ im₁₀ ⟨him10, hnt10, hnp10, hpc10, hsp10, hqy10, hag10⟩ => ?_)
    let r₁₀ := SRegs.ofCore c₁₀
    have hc10 : r₁₀.toCore 0x01c2#32 = c₁₀ := by rw [← hpc10]; exact SRegs.toCore_ofCore hnt10 hnp10
    have hj10 := jal0S_exec c1_dbl1_parts.2.2.2.2.2.2.1 r₁₀ im₁₀
      (coreImemLoaded_of_imemMatchesImage 1 him10) (tgtPc := 0x01c8) (by decide)
    refine (hj10.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc10.symm, himx⟩) fun _ _ h => h).trans
      (coreObsIoExec_pointwise fun c₁₁ im₁₁ ⟨hc11, him11⟩ => ?_)
    subst hc11
    rw [him11]
    have hqy10Eq : (imemReadFe8 im₁₀ c1Qy).val =
        ecdh4Cneg (if mag = 0 then 0 else tblY (mag - 1)) (decide (sgn = 1)) := by
      rw [hqy10, hqy8]
      unfold ecdh4Cneg
      rcases hsgn with rfl | rfl <;> simp
    have hpresLow : ∀ w : Nat, w < 1024 → (w < 984 ∨ 992 ≤ w) →
        im₁₀.readWord (BitVec.ofNat 10 w) = imB.readWord (BitVec.ofNat 10 w) := by
      intro w hw hout
      rw [hag10 w hw (by simp [c1Qy]; omega), hag8 w hw hout, hag6 w hw (by simp [c1Qy]; omega)]
    simp only [List.nil_append, List.append_nil, ← List.append_assoc]
    refine (hcont (r₁₀.toCore 0x01c8#32) im₁₀ him10 rfl rfl rfl hsp10
      (by
        rw [hpresLow 904 (by decide) (by decide), hagB 904 (by decide) (by decide),
          hagA 904 (by decide) (by decide)]; exact hsh)
      (by
        rw [hpresLow 905 (by decide) (by decide), hagB 905 (by decide) (by decide),
          hagA 905 (by decide) (by decide)])
      (by
        rw [hpresLow 908 (by decide) (by decide),
          c1_writeWord_agree _ 906 _ (by decide) 908 (by decide) (by decide),
          c1_writeWord_agree _ 910 _ (by decide) 908 (by decide) (by decide),
          c1_writeWord_agree _ 907 _ (by decide) 908 (by decide) (by decide),
          c1_writeWord_agree _ 909 _ (by decide) 908 (by decide) (by decide)]
        exact WordMem.readWord_writeWord_same im₀ _ _)
      (by
        rw [hpresLow 909 (by decide) (by decide),
          c1_writeWord_agree _ 906 _ (by decide) 909 (by decide) (by decide),
          c1_writeWord_agree _ 910 _ (by decide) 909 (by decide) (by decide),
          c1_writeWord_agree _ 907 _ (by decide) 909 (by decide) (by decide)]
        exact WordMem.readWord_writeWord_same _ _ _)
      (by
        rw [c1_readFe8_of_agree hag10 (by decide) (by decide) (by decide),
          c1_readFe8_of_agree hag8 (by decide) (by decide) (by decide),
          c1_readFe8_of_agree hag6 (by decide) (by decide) (by decide),
          c1_readFe8_of_agree hagB (by decide) (by decide) (by decide),
          c1_readFe8_of_agree hagA (by decide) (by decide) (by decide)]; exact hy0)
      (fun i hi => by
        have hti := c1_tblY_toNat hi
        rw [c1_readFe8_of_agree hag10 (c1_stack_tblY hi).1.2.2 (c1_stack_tblY hi).2
            (.inl (by simp [c1Qy]; omega))]
        rw [c1_readFe8_of_agree hag8 (c1_stack_tblY hi).1.2.2 (c1_stack_tblY hi).2
          (.inl (by omega))]
        exact htbl6 i hi)
      (fun _ => ⟨by
          rw [hpresLow 906 (by decide) (by decide)]
          exact WordMem.readWord_writeWord_same _ _ _,
        hqy10Eq⟩)).conseq (fun _ _ h => h) fun _ _ h => by
        simpa using h

/-! ## 6. Full `do_madd_2y_c1` Theorem (`0x0228..0x02b0`) -/

private noncomputable def c1MaddTailTrace (b : Fin 3) (m : Ecdh4Madd) : List CoreStepSpec :=
  let b1 := nextBank3 b
  [ [(0x0264#32, none, .pure), (0x0266#32, none, .pure)],
    push8Trace 0x036c 1 c1T1 (w8OfNat m.rVal),
    [(0x0268#32, none, .pure), (0x026a#32, none, .pure)],
    push8Trace 0x036c 1 c1CurY (w8OfNat m.accIn.y),
    [(0x026c#32, none, .pure)],
    mul2HelperTrace 0x0b9c 0 1 c1Sp (limb32 m.rVal 4) (limb32 m.rVal 5) (limb32 m.rVal 6)
      (limb32 m.rVal 7) (w8OfNat m.dV),
    [(0x0270#32, none, .pure), (0x0272#32, none, .pure)],
    pop8Trace 0x0394 0 c1T2 (w8OfNat m.p1),
    [(0x0274#32, none, .pure), (0x0278#32, none, .pure)],
    evWaitTrace 0x03d0 c1ShAddr (32#32 <<< bankSh b1),
    [(0x027a#32, none, .pure), (0x027c#32, none, .pure)],
    pop8Trace 0x03a8 2 c1T0 (w8OfNat m.p2),
    [(0x027e#32, none, .pure), (0x0280#32, none, .pure), (0x0282#32, none, .pure),
     (0x0284#32, none, .pure)],
    feSubTrace 0x04dc#32 0x0480#32 c1T2 c1T2 c1T0 0x0286#32,
    [(0x0286#32, none, .pure), (0x0288#32, none, .pure), (0x028a#32, none, .pure)],
    feDblTrace 0x05f4 c1CurY c1T2,
    [(0x028c#32, none, .pure), (0x0290#32, none, .pure)],
    evSetTrace 0x03dc c1ShAddr (128#24 <<< bankSh b1),
    [(0x0292#32, none, .pure)],
    evAdvWaitATrace 0x03e8 c1ShAddr (bankSh b1),
    [(0x0294#32, some (false, c1MagAddr, 4), .pure),
     (0x0296#32, some (false, c1ZeroQAddr, 4), .pure),
     (0x0298#32, none, .pure), (0x029c#32, none, .pure),
     (0x02a0#32, none, .pure), (0x02a2#32, none, .pure), (0x02a4#32, none, .pure)],
    cmov8Trace 0x041e 0x0ca4 c1CurY c1Qy,
    [(0x02a6#32, some (false, c1ZeroQAddr, 4), .pure),
     (0x02a8#32, none, .pure), (0x02aa#32, none, .pure), (0x02ac#32, none, .pure)],
    cmov8Trace 0x041e 0x0ca4 c1CurY c1SavedY,
    [(0x02ae#32, some (false, c1RaAddr, 4), .pure), (0x02b0#32, none, .pure)] ].flatten

private theorem c1_do_madd_tail (b : Fin 3) (m : Ecdh4Madd) (tblY : Nat → Nat)
    {ra win0 : BitVec 32} (hra : ra &&& ~~~1#32 = ra)
    (hP1Lt : m.p1 < 2 ^ 256) (hP2Lt : m.p2 < 2 ^ 256)
    (hY3 : m.y3 = ecdh4Dbl (ecdh4Sub m.p1 m.p2))
    (hOutY : m.accOut.y =
      if m.zeroQ then m.accIn.y else if m.zeroP && !m.zeroQ then m.qy else m.y3)
    {c₂₁ : BioCoreState} {im₁₇ : Imem}
    (him21 : ImemMatchesImage im₁₇ (imgOfCore 1))
    (hnt21 : c₂₁.trapped = false) (hnp21 : c₂₁.pendingWb = none)
    (hpc21 : c₂₁.pc = 0x0264#32) (hsp21 : c₂₁.regs.get .sp = c1Sp)
    (hsh17 : im₁₇.readWord (BitVec.ofNat 10 904) = BitVec.ofNat 32 (bankSh (nextBank3 b)))
    (hwin17 : im₁₇.readWord (BitVec.ofNat 10 905) = win0)
    (hzq17 : im₁₇.readWord (BitVec.ofNat 10 906) = if m.zeroQ then 0xffffffff#32 else 0#32)
    (hzp17 : im₁₇.readWord (BitVec.ofNat 10 907) = if m.zeroP then 0xffffffff#32 else 0#32)
    (hra17 : im₁₇.readWord (BitVec.ofNat 10 908) = ra)
    (ht1Val17 : (imemReadFe8 im₁₇ c1T1).val = m.rVal)
    (hyVal17 : (imemReadFe8 im₁₇ c1CurY).val = m.accIn.y)
    (hqy17 : (imemReadFe8 im₁₇ c1Qy).val = m.qy)
    (hsav17 : (imemReadFe8 im₁₇ c1SavedY).val = m.accIn.y)
    (htbl17 : ∀ i < 8, (imemReadFe8 im₁₇ (c1TblY i)).val = tblY i) :
    CoreObsIoExec 1 (c1MaddTailTrace b m)
      (fun c im => c = c₂₁ ∧ im = im₁₇)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 1) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = ra ∧ c'.regs.get .sp = c1Sp ∧
        im'.readWord (BitVec.ofNat 10 904) = BitVec.ofNat 32 (bankSh (next2Bank3 b)) ∧
        im'.readWord (BitVec.ofNat 10 905) = win0 ∧
        (imemReadFe8 im' c1CurY).val = m.accOut.y ∧
        (imemReadFe8 im' c1T1).val = m.rVal ∧
        (imemReadFe8 im' c1SavedY).val = m.accIn.y ∧
        (∀ i < 8, (imemReadFe8 im' (c1TblY i)).val = tblY i)) := by
  dsimp only [c1MaddTailTrace]
  simp only [List.flatten_cons, List.flatten_nil]
  let zpW : BitVec 32 := if m.zeroP then 0xffffffff#32 else 0#32
  have ht1W17 : imemReadWords im₁₇ c1T1 8 = w8OfNat m.rVal := by
    rw [imemReadWords_eq_w8OfNat, ht1Val17]
  have hyW17 : imemReadWords im₁₇ c1CurY 8 = w8OfNat m.accIn.y := by
    rw [imemReadWords_eq_w8OfNat, hyVal17]
  let r₂₁ := SRegs.ofCore c₂₁
  have hc21 : r₂₁.toCore 0x0264#32 = c₂₁ := by
    rw [← hpc21]
    exact SRegs.toCore_ofCore hnt21 hnp21
  have hsp21' : r₂₁.sp = c1Sp := hsp21
  have hb21 := (coreObsIoExec_of_slBlock4S c1_madd0_parts.2.2.2.2.2.2.2.2.2.1 r₂₁ im₁₇ []
    (coreImemLoaded_of_imemMatchesImage 1 him21) (by simp [SLBlock4PreS, c1B_0264, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c1B_0264, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb21
  refine (hb21.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc21.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₂₂ im₂₂ ⟨hc22, him22⟩ => ?_)
  subst hc22
  rw [him22]
  refine (c1_call_push8 c1_push8_f1_cert c1_madd1_parts.2.2.2.2.2.2.2.2.1 (by decide) (by decide)
    (ptr := c1T1) him21 rfl rfl rfl (by exact hsp21')
    (by simp [SRegs.toCore, BioRegs.get, hsp21', c1Sp, c1T1]) ht1W17
    ⟨c1_local_of_stack c1_stack_t1.1, c1_stack_t1.2⟩).trans
    (coreObsIoExec_pointwise fun c₂₃ im₂₃ ⟨him23Eq, him23, hnt23, hnp23, hpc23, hsp23⟩ => ?_)
  rw [him23Eq] at him23 ⊢
  let r₂₃ := SRegs.ofCore c₂₃
  have hc23 : r₂₃.toCore 0x0268#32 = c₂₃ := by
    rw [← hpc23]
    exact SRegs.toCore_ofCore hnt23 hnp23
  have hsp23' : r₂₃.sp = c1Sp := hsp23
  have hb23 := (coreObsIoExec_of_slBlock4S c1_madd0_parts.2.2.2.2.2.2.2.2.2.2.1 r₂₃ im₁₇ []
    (coreImemLoaded_of_imemMatchesImage 1 him23) (by simp [SLBlock4PreS, c1B_0268, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c1B_0268, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb23
  refine (hb23.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc23.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₂₄ im₂₄ ⟨hc24, him24⟩ => ?_)
  subst hc24
  rw [him24]
  refine (c1_call_push8 c1_push8_f1_cert c1_madd1_parts.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide)
    (ptr := c1CurY) him23 rfl rfl rfl (by exact hsp23')
    (by simp [SRegs.toCore, BioRegs.get, hsp23', c1Sp, c1CurY]) hyW17
    ⟨c1_local_of_stack c1_stack_curY.1, c1_stack_curY.2⟩).trans
    (coreObsIoExec_pointwise fun c₂₅ im₂₅ ⟨him25Eq, him25, hnt25, hnp25, hpc25, hsp25⟩ => ?_)
  rw [him25Eq] at him25 ⊢
  -- 0x026c: m2h(rVal, dV)
  refine (c1_call_m2h c1_madd1_parts.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) m.rVal m.dV
    him25 hnt25 hnp25 hpc25 hsp25).trans
    (coreObsIoExec_pointwise fun c₂₆ im₂₆ ⟨him26, hnt26, hnp26, hpc26, hsp26, hag26⟩ => ?_)
  -- 0x0270: pop8_f0(c1T2, p1)
  let r₂₆ := SRegs.ofCore c₂₆
  have hc26 : r₂₆.toCore 0x0270#32 = c₂₆ := by
    rw [← hpc26]
    exact SRegs.toCore_ofCore hnt26 hnp26
  have hsp26' : r₂₆.sp = c1Sp := hsp26
  have hb26 := (coreObsIoExec_of_slBlock4S c1_madd0_parts.2.2.2.2.2.2.2.2.2.2.2.1 r₂₆ im₂₆ []
    (coreImemLoaded_of_imemMatchesImage 1 him26) (by simp [SLBlock4PreS, c1B_0270, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c1B_0270, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb26
  refine (hb26.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc26.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₂₇ im₂₇ ⟨hc27, him27⟩ => ?_)
  subst hc27
  rw [him27]
  refine (c1_call_pop8 c1_pop8_f0_cert c1_madd1_parts.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)
    (by decide) (ptr := c1T2) (ws := w8OfNat m.p1) him26 rfl rfl rfl (by exact hsp26')
    (by simp [SRegs.toCore, BioRegs.get, hsp26', c1Sp, c1T2]) (w8_len _) c1_stack_t2
    (by decide)).trans
    (coreObsIoExec_pointwise fun c₂₈ im₂₈ ⟨him28, hnt28, hnp28, hpc28, hsp28, hp1W28, hag28⟩ => ?_)
  have hsh28 : im₂₈.readWord (BitVec.ofNat 10 904) = BitVec.ofNat 32 (bankSh (nextBank3 b)) := by
    rw [hag28 904 (by decide) (by decide), hag26 904 (by decide) (by decide)]
    exact hsh17
  -- 0x0274: evWait(32, nextBank3 b)
  let r₂₈ := SRegs.ofCore c₂₈
  have hc28 : r₂₈.toCore 0x0274#32 = c₂₈ := by
    rw [← hpc28]
    exact SRegs.toCore_ofCore hnt28 hnp28
  have hb28 := (coreObsIoExec_of_slBlock4S c1_madd0_parts.2.2.2.2.2.2.2.2.2.2.2.2.1 r₂₈ im₂₈ []
    (coreImemLoaded_of_imemMatchesImage 1 him28) (by simp [SLBlock4PreS, c1B_0274, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c1B_0274, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb28
  refine (hb28.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc28.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₂₉ im₂₉ ⟨hc29, him29⟩ => ?_)
  subst hc29
  rw [him29]
  refine (c1_call_evWait c1_madd1_parts.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide)
    32#32 (nextBank3 b) (c1_ev_nz 32#32 (nextBank3 b) (by simp)) him28 rfl rfl rfl
    (by exact hsp28) rfl hsh28).trans
    (coreObsIoExec_pointwise fun c₃₀ im₃₀ ⟨him30Eq, him30, hnt30, hnp30, hpc30, hsp30⟩ => ?_)
  rw [him30Eq] at him30 ⊢
  -- 0x027a: pop8_f2(c1T0, p2)
  let r₃₀ := SRegs.ofCore c₃₀
  have hc30 : r₃₀.toCore 0x027a#32 = c₃₀ := by
    rw [← hpc30]
    exact SRegs.toCore_ofCore hnt30 hnp30
  have hsp30' : r₃₀.sp = c1Sp := hsp30
  have hb30 := (coreObsIoExec_of_slBlock4S c1_madd0_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.1 r₃₀ im₂₈ []
    (coreImemLoaded_of_imemMatchesImage 1 him30) (by simp [SLBlock4PreS, c1B_027a, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c1B_027a, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb30
  refine (hb30.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc30.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₃₁ im₃₁ ⟨hc31, him31⟩ => ?_)
  subst hc31
  rw [him31]
  refine (c1_call_pop8 c1_pop8_f2_cert c1_madd1_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)
    (by decide) (ptr := c1T0) (ws := w8OfNat m.p2) him30 rfl rfl rfl (by exact hsp30')
    (by simp [SRegs.toCore, BioRegs.get, hsp30', c1Sp, c1T0]) (w8_len _) c1_stack_t0
    (by decide)).trans
    (coreObsIoExec_pointwise fun c₃₂ im₃₂ ⟨him32, hnt32, hnp32, hpc32, hsp32, hp2W32, hag32⟩ => ?_)
  have hp1Val32 : (imemReadFe8 im₃₂ c1T2).val = m.p1 := by
    rw [c1_readFe8_of_agree hag32 (by decide) (by decide) (by decide)]
    exact c1_readFe8_of_words hp1W28 hP1Lt
  have hp2Val32 : (imemReadFe8 im₃₂ c1T0).val = m.p2 := c1_readFe8_of_words hp2W32 hP2Lt
  -- 0x027e: feSub(c1T2, c1T2, c1T0)
  let r₃₂ := SRegs.ofCore c₃₂
  have hc32 : r₃₂.toCore 0x027e#32 = c₃₂ := by
    rw [← hpc32]
    exact SRegs.toCore_ofCore hnt32 hnp32
  have hsp32' : r₃₂.sp = c1Sp := hsp32
  have hb32 := (coreObsIoExec_of_slBlock4S c1_madd0_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 r₃₂ im₃₂ []
    (coreImemLoaded_of_imemMatchesImage 1 him32) (by simp [SLBlock4PreS, c1B_027e, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c1B_027e, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb32
  refine (hb32.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc32.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₃₃ im₃₃ ⟨hc33, him33⟩ => ?_)
  subst hc33
  rw [him33]
  refine (c1_call_feSub c1_madd1_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide)
    (outPtr := c1T2) (xPtr := c1T2) (yPtr := c1T0) him32 rfl rfl rfl (by exact hsp32')
    (by simp [SRegs.toCore, BioRegs.get, hsp32', c1Sp, c1T2])
    (by simp [SRegs.toCore, BioRegs.get, hsp32', c1Sp, c1T2])
    (by simp [SRegs.toCore, BioRegs.get, hsp32', c1Sp, c1T0])
    c1_stack_t2 (by decide) c1_stack_t2 c1_stack_t0).trans
    (coreObsIoExec_pointwise fun c₃₄ im₃₄ ⟨him34, hnt34, hnp34, hpc34, hsp34, ht2_34, hag34⟩ => ?_)
  -- 0x0286: feDbl(c1CurY, c1T2)
  let r₃₄ := SRegs.ofCore c₃₄
  have hc34 : r₃₄.toCore 0x0286#32 = c₃₄ := by
    rw [← hpc34]
    exact SRegs.toCore_ofCore hnt34 hnp34
  have hsp34' : r₃₄.sp = c1Sp := hsp34
  have hb34 := (coreObsIoExec_of_slBlock4S c1_madd0_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    r₃₄ im₃₄ [] (coreImemLoaded_of_imemMatchesImage 1 him34)
    (by simp [SLBlock4PreS, c1B_0286, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c1B_0286, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb34
  refine (hb34.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc34.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₃₅ im₃₅ ⟨hc35, him35⟩ => ?_)
  subst hc35
  rw [him35]
  refine (c1_call_feDbl c1_madd1_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide)
    (outPtr := c1CurY) (xPtr := c1T2) him34 rfl rfl rfl (by exact hsp34')
    (by simp [SRegs.toCore, BioRegs.get, hsp34', c1Sp, c1CurY])
    (by simp [SRegs.toCore, BioRegs.get, hsp34', c1Sp, c1T2])
    c1_stack_curY (by decide) ⟨c1_local_of_stack c1_stack_t2.1, c1_stack_t2.2⟩
    (.inr (by decide))).trans
    (coreObsIoExec_pointwise fun c₃₆ im₃₆ ⟨him36, hnt36, hnp36, hpc36, hsp36, hy36, hag36⟩ => ?_)
  have hy36Eq : (imemReadFe8 im₃₆ c1CurY).val = m.y3 := by
    rw [hy36, ht2_34, hp1Val32, hp2Val32, ← hY3]
  have hsh36 : im₃₆.readWord (BitVec.ofNat 10 904) = BitVec.ofNat 32 (bankSh (nextBank3 b)) := by
    rw [hag36 904 (by decide) (by decide), hag34 904 (by decide) (by decide),
      hag32 904 (by decide) (by decide)]
    exact hsh28
  -- 0x028c: evSet(128, nextBank3 b) -> 0x0292: evAdv(nextBank3 b -> next2Bank3 b)
  let r₃₆ := SRegs.ofCore c₃₆
  have hc36 : r₃₆.toCore 0x028c#32 = c₃₆ := by
    rw [← hpc36]
    exact SRegs.toCore_ofCore hnt36 hnp36
  have hb36 := (coreObsIoExec_of_slBlock4S c1_madd0_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    r₃₆ im₃₆ [] (coreImemLoaded_of_imemMatchesImage 1 him36)
    (by simp [SLBlock4PreS, c1B_028c, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c1B_028c, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb36
  refine (hb36.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc36.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₃₇ im₃₇ ⟨hc37, him37⟩ => ?_)
  subst hc37
  rw [him37]
  have h128eq : BitVec.setWidth 24 (128#32 <<< bankSh (nextBank3 b)) =
      128#24 <<< bankSh (nextBank3 b) := by
    have hb : b = 0 ∨ b = 1 ∨ b = 2 := by
      rcases b with ⟨n, hn⟩
      match n, hn with
      | 0, _ => exact .inl rfl
      | 1, _ => exact .inr (.inl rfl)
      | 2, _ => exact .inr (.inr rfl)
    rcases hb with rfl | rfl | rfl <;> decide
  rw [← h128eq]
  refine (c1_call_evSet c1_madd1_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)
    (by decide) 128#32 (nextBank3 b) him36 rfl rfl rfl (by exact hsp36) rfl hsh36).trans
    (coreObsIoExec_pointwise fun c₃₈ im₃₈
    ⟨him38Eq, him38, hnt38, hnp38, hpc38, hsp38⟩ => ?_)
  rw [him38Eq] at him38 ⊢
  refine (c1_call_evAdv c1_madd1_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide)
    (nextBank3 b) him38 hnt38 hnp38 hpc38 hsp38 hsh36).trans
    (coreObsIoExec_pointwise fun c₃₉ im₃₉ ⟨him39, hnt39, hnp39, hpc39, hsp39, hsh39, hag39⟩ => ?_)
  -- Gather preserved words from im₁₇ into im₃₉
  have hpres39 : ∀ w : Nat, w < 1024 → (905 ≤ w ∧ w ≤ 908) ∨ (912 ≤ w ∧ w < 976) ∨
      (984 ≤ w ∧ w < 992) ∨ (1016 ≤ w ∧ w < 1024) →
      im₃₉.readWord (BitVec.ofNat 10 w) = im₁₇.readWord (BitVec.ofNat 10 w) := by
    intro w hw hrg
    have hne : w ≠ 904 ∧ (w < 884 ∨ 904 ≤ w) ∧ (w < 976 ∨ 984 ≤ w) ∧ (w < 992 ∨ 1016 ≤ w) := by
      omega
    rw [hag39 w hw (by omega), hag36 w hw (by simp [c1CurY]; omega),
      hag34 w hw (by simp [c1T2]; omega), hag32 w hw (by simp [c1T0]; omega),
      hag28 w hw (by simp [c1T2]; omega), hag26 w hw (by omega)]
  have hzp39 : im₃₉.readWord (BitVec.ofNat 10 907) = zpW := by
    rw [hpres39 907 (by decide) (by decide)]
    exact hzp17
  have hzq39 : im₃₉.readWord (BitVec.ofNat 10 906) = if m.zeroQ then 0xffffffff#32 else 0#32 := by
    rw [hpres39 906 (by decide) (by decide)]
    exact hzq17
  -- 0x0294: cmov8(c1CurY, c1Qy, zpW &&& (zqW ^^^ -1))
  let r₃₉ := SRegs.ofCore c₃₉
  have hc39 : r₃₉.toCore 0x0294#32 = c₃₉ := by
    rw [← hpc39]
    exact SRegs.toCore_ofCore hnt39 hnp39
  have hsp39' : r₃₉.sp = c1Sp := hsp39
  have hb39 := (coreObsIoExec_of_slBlock4S c1_madd0_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    r₃₉ im₃₉ [] (coreImemLoaded_of_imemMatchesImage 1 him39)
    (by
      simp [SLBlock4PreS, c1B_0294, Mini4PreS, SRegs.get, SRegs.set, execMini4S, hsp39', c1Sp,
        isLocalWordAddr])).1
  dsimp only [evalSLBlock4S, c1B_0294, execMini4S, slBlockEndPc, evalImmOp4, evalBinOp4,
    SRegs.get, SRegs.set] at hb39
  rw [show r₃₉.sp + BitVec.setWidth 32 (12 : Int64).toBitVec = c1MagAddr by rw [hsp39']; decide,
    show r₃₉.sp + BitVec.setWidth 32 (8 : Int64).toBitVec = c1ZeroQAddr by rw [hsp39']; decide,
    show BitVec.extractLsb' 2 10 c1MagAddr = BitVec.ofNat 10 907 by decide,
    show BitVec.extractLsb' 2 10 c1ZeroQAddr = BitVec.ofNat 10 906 by decide,
    hzp39, hzq39, bv32_int64_neg1] at hb39
  refine (hb39.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc39.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₄₀ im₄₀ ⟨hc40, him40⟩ => ?_)
  subst hc40
  rw [him40]
  let mask1 : BitVec 32 := zpW &&& ((if m.zeroQ then 0xffffffff#32 else 0#32) ^^^ 0xffffffff#32)
  have hm1Eq : mask1 = if m.zeroP && !m.zeroQ then 0xffffffff#32 else 0#32 := by
    dsimp only [mask1, zpW]
    cases m.zeroP <;> cases m.zeroQ <;> decide
  have hm1Or : mask1 = 0#32 ∨ mask1 = 0xffffffff#32 := by
    rw [hm1Eq]
    split <;> simp
  refine (c1_call_cmov8 c1_madd1_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (by decide) (by decide) (dst := c1CurY) (src := c1Qy) (mask := mask1)
    him39 rfl rfl rfl (by exact hsp39')
    (by simp [SRegs.toCore, BioRegs.get, hsp39', c1Sp, c1CurY])
    (by simp [SRegs.toCore, BioRegs.get, hsp39', c1Sp, c1Qy]) rfl hm1Or
    c1_stack_curY (by decide) ⟨c1_local_of_stack c1_stack_qy.1, c1_stack_qy.2⟩
    (by decide)).trans
    (coreObsIoExec_pointwise fun c₄₁ im₄₁ ⟨him41, hnt41, hnp41, hpc41, hsp41, _, hy41, hag41⟩ => ?_)
  -- 0x02a6: lw t0, 8(sp); cmov8(c1CurY, c1SavedY, zqW)
  have hzq41 : im₄₁.readWord (BitVec.ofNat 10 906) = if m.zeroQ then 0xffffffff#32 else 0#32 := by
    rw [hag41 906 (by decide) (by decide)]
    exact hzq39
  let r₄₁ := SRegs.ofCore c₄₁
  have hc41 : r₄₁.toCore 0x02a6#32 = c₄₁ := by
    rw [← hpc41]
    exact SRegs.toCore_ofCore hnt41 hnp41
  have hsp41' : r₄₁.sp = c1Sp := hsp41
  have hb41 := (coreObsIoExec_of_slBlock4S c1_madd0_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    r₄₁ im₄₁ [] (coreImemLoaded_of_imemMatchesImage 1 him41)
    (by simp [SLBlock4PreS, c1B_02a6, Mini4PreS, SRegs.get, hsp41', c1Sp, isLocalWordAddr])).1
  dsimp only [evalSLBlock4S, c1B_02a6, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb41
  rw [show r₄₁.sp + BitVec.setWidth 32 (8 : Int64).toBitVec = c1ZeroQAddr by rw [hsp41']; decide,
    show BitVec.extractLsb' 2 10 c1ZeroQAddr = BitVec.ofNat 10 906 by decide, hzq41] at hb41
  refine (hb41.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc41.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₄₂ im₄₂ ⟨hc42, him42⟩ => ?_)
  subst hc42
  rw [him42]
  have hm2Or : (if m.zeroQ then (0xffffffff#32 : BitVec 32) else 0#32) = 0#32 ∨
      (if m.zeroQ then (0xffffffff#32 : BitVec 32) else 0#32) = 0xffffffff#32 := by
    cases m.zeroQ <;> simp
  refine (c1_call_cmov8 c1_madd1_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (by decide) (by decide) (dst := c1CurY) (src := c1SavedY)
    (mask := if m.zeroQ then 0xffffffff#32 else 0#32)
    him41 rfl rfl rfl (by exact hsp41')
    (by simp [SRegs.toCore, BioRegs.get, hsp41', c1Sp, c1CurY])
    (by simp [SRegs.toCore, BioRegs.get, hsp41', c1Sp, c1SavedY]) rfl hm2Or
    c1_stack_curY (by decide) ⟨c1_local_of_stack c1_stack_savedY.1, c1_stack_savedY.2⟩
    (by decide)).trans
    (coreObsIoExec_pointwise fun c₄₃ im₄₃ ⟨him43, hnt43, hnp43, hpc43, hsp43, _, hy43, hag43⟩ => ?_)
  -- 0x02ae: lw ra, 16(sp); ret
  have hra43 : im₄₃.readWord (BitVec.ofNat 10 908) = ra := by
    rw [hag43 908 (by decide) (by decide), hag41 908 (by decide) (by decide),
      hpres39 908 (by decide) (by decide)]
    exact hra17
  let r₄₃ := SRegs.ofCore c₄₃
  have hc43 : r₄₃.toCore 0x02ae#32 = c₄₃ := by
    rw [← hpc43]
    exact SRegs.toCore_ofCore hnt43 hnp43
  have hsp43' : r₄₃.sp = c1Sp := hsp43
  have hb43 := (coreObsIoExec_of_slBlock4S c1_madd0_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    r₄₃ im₄₃ [] (coreImemLoaded_of_imemMatchesImage 1 him43)
    (by simp [SLBlock4PreS, c1B_02ae, Mini4PreS, SRegs.get, hsp43', c1Sp, isLocalWordAddr])).1
  dsimp only [evalSLBlock4S, c1B_02ae, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb43
  rw [show r₄₃.sp + BitVec.setWidth 32 (16 : Int64).toBitVec = c1RaAddr by rw [hsp43']; decide,
    show BitVec.extractLsb' 2 10 c1RaAddr = BitVec.ofNat 10 908 by decide, hra43] at hb43
  refine (hb43.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc43.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₄₄ im₄₄ ⟨hc44, him44⟩ => ?_)
  subst hc44
  rw [him44]
  refine (retS_exec c1_madd1_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    { r₄₃ with ra := ra } im₄₃ (coreImemLoaded_of_imemMatchesImage 1 him43)).conseq
    (fun _ _ h => h) fun c' im' ⟨hc', him'⟩ => ?_
  subst hc'
  rw [him']
  have hsh43 : im₄₃.readWord (BitVec.ofNat 10 904) = BitVec.ofNat 32 (bankSh (next2Bank3 b)) := by
    rw [hag43 904 (by decide) (by decide), hag41 904 (by decide) (by decide), hsh39]
    have hnb : nextBank3 (nextBank3 b) = next2Bank3 b :=
      Fin.ext (by simp [nextBank3, next2Bank3])
    rw [hnb]
  have hwin43 : im₄₃.readWord (BitVec.ofNat 10 905) = win0 := by
    rw [hag43 905 (by decide) (by decide), hag41 905 (by decide) (by decide),
      hpres39 905 (by decide) (by decide), hwin17]
  have hfePres : ∀ (p : BitVec 32), p.toNat % 4 = 0 → p.toNat + 32 ≤ 0x1000 →
      (912 ≤ p.toNat / 4 ∧ p.toNat / 4 + 8 ≤ 976) ∨
      (984 ≤ p.toNat / 4 ∧ p.toNat / 4 + 8 ≤ 992) ∨
      (1016 ≤ p.toNat / 4 ∧ p.toNat / 4 + 8 ≤ 1024) →
      (imemReadFe8 im₃₉ p).val = (imemReadFe8 im₁₇ p).val := by
    intro p hpAl hpFit hrg
    apply congrArg Fe8.val
    have hword : ∀ k < 8,
        im₃₉.readWord (BitVec.ofNat 10 ((p + BitVec.ofNat 32 (4 * k)).toNat / 4)) =
        im₁₇.readWord (BitVec.ofNat 10 ((p + BitVec.ofNat 32 (4 * k)).toNat / 4)) := by
      intro k hk
      have hidx : (p + BitVec.ofNat 32 (4 * k)).toNat / 4 = p.toNat / 4 + k := by
        rw [bv32_add_const_toNat (by omega)]
        omega
      rw [hidx]
      exact hpres39 _ (by omega) (by omega)
    unfold imemReadFe8
    have h0 := hword 0 (by decide)
    have h1 := hword 1 (by decide)
    have h2 := hword 2 (by decide)
    have h3 := hword 3 (by decide)
    have h4 := hword 4 (by decide)
    have h5 := hword 5 (by decide)
    have h6 := hword 6 (by decide)
    have h7 := hword 7 (by decide)
    simp only [Nat.mul_zero, BitVec.add_zero] at h0
    rw [h0, h1, h2, h3, h4, h5, h6, h7]
  have hqy39 : (imemReadFe8 im₃₉ c1Qy).val = m.qy := by
    rw [hfePres c1Qy (by decide) (by decide) (by decide), hqy17]
  have hsav41 : (imemReadFe8 im₄₁ c1SavedY).val = m.accIn.y := by
    rw [c1_readFe8_of_agree hag41 (by decide) (by decide) (by decide),
      hfePres c1SavedY (by decide) (by decide) (by decide), hsav17]
  have hsav43 : (imemReadFe8 im₄₃ c1SavedY).val = m.accIn.y := by
    rw [c1_readFe8_of_agree hag43 (by decide) (by decide) (by decide), hsav41]
  have hy39 : (imemReadFe8 im₃₉ c1CurY).val = m.y3 := by
    rw [c1_readFe8_of_agree hag39 (by decide) (by decide) (by decide), hy36Eq]
  have hy43Eq : (imemReadFe8 im₄₃ c1CurY).val = m.accOut.y := by
    rw [hy43, hy41, hm1Eq, hqy39, hy39, hsav41, hOutY]
    cases m.zeroQ <;> cases m.zeroP <;> simp
  have ht1_43 : (imemReadFe8 im₄₃ c1T1).val = m.rVal := by
    rw [c1_readFe8_of_agree hag43 (by decide) (by decide) (by decide),
      c1_readFe8_of_agree hag41 (by decide) (by decide) (by decide),
      c1_readFe8_of_agree hag39 (by decide) (by decide) (by decide),
      c1_readFe8_of_agree hag36 (by decide) (by decide) (by decide),
      c1_readFe8_of_agree hag34 (by decide) (by decide) (by decide),
      c1_readFe8_of_agree hag32 (by decide) (by decide) (by decide),
      c1_readFe8_of_agree hag28 (by decide) (by decide) (by decide),
      c1_readFe8_of_agree hag26 (by decide) (by decide) (by decide), ht1Val17]
  have htbl43 : ∀ i < 8, (imemReadFe8 im₄₃ (c1TblY i)).val = tblY i := by
    intro i hi
    have hti := c1_tblY_toNat hi
    rw [c1_readFe8_of_agree hag43 (c1_stack_tblY hi).1.2.2 (c1_stack_tblY hi).2
        (.inl (by simp [c1CurY]; omega)),
      c1_readFe8_of_agree hag41 (c1_stack_tblY hi).1.2.2 (c1_stack_tblY hi).2
        (.inl (by simp [c1CurY]; omega)),
      hfePres (c1TblY i) (c1_stack_tblY hi).1.2.2 (c1_stack_tblY hi).2 (.inl (by omega))]
    exact htbl17 i hi
  exact ⟨him43, rfl, rfl, hra, hsp43', hsh43, hwin43, hy43Eq, ht1_43, hsav43, htbl43⟩

theorem c1_do_madd_exec (b : Fin 3) (m : Ecdh4Madd)
    (hmEq : m = mkMadd m.accIn m.qx m.qy m.zeroQ)
    (tblY : Nat → Nat)
    {ra : BitVec 32} (hra : ra &&& ~~~1#32 = ra)
    {c₀ : BioCoreState} {im₀ : Imem}
    (him : ImemMatchesImage im₀ (imgOfCore 1)) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb =
      none)
    (hpc : c₀.pc = 0x0228#32) (hsp : c₀.regs.get .sp = c1Sp) (hra0 : c₀.regs.get .ra = ra)
    (hsh : im₀.readWord (BitVec.ofNat 10 904) = BitVec.ofNat 32 (bankSh b))
    (hzq : im₀.readWord (BitVec.ofNat 10 906) = if m.zeroQ then 0xffffffff#32 else 0#32)
    (hy0 : (imemReadFe8 im₀ c1CurY).val = m.accIn.y)
    (hqy0 : (imemReadFe8 im₀ c1Qy).val = m.qy)
    (htbl0 : ∀ i < 8, (imemReadFe8 im₀ (c1TblY i)).val = tblY i) :
    CoreObsIoExec 1 (c1MaddTrace b m)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ImemMatchesImage im' (imgOfCore 1) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = ra ∧ c'.regs.get .sp = c1Sp ∧
        im'.readWord (BitVec.ofNat 10 904) = BitVec.ofNat 32 (bankSh (next2Bank3 b)) ∧
        im'.readWord (BitVec.ofNat 10 905) = im₀.readWord (BitVec.ofNat 10 905) ∧
        (imemReadFe8 im' c1CurY).val = m.accOut.y ∧
        (imemReadFe8 im' c1T1).val = m.rVal ∧
        (imemReadFe8 im' c1SavedY).val = m.accIn.y ∧
        (∀ i < 8, (imemReadFe8 im' (c1TblY i)).val = tblY i)) := by
  have hS2pLt : m.s2p < 2 ^ 256 := by rw [hmEq]; exact ecdh4Mul_lt _ _
  have hRVal : m.rVal = ecdh4Sub m.s2p m.accIn.y := by rw [hmEq]; rfl
  have hR2 : m.r2 = ecdh4Sqr m.rVal := by rw [hmEq]; rfl
  have hP1Lt : m.p1 < 2 ^ 256 := by rw [hmEq]; exact ecdh4Mul_lt _ _
  have hP2Lt : m.p2 < 2 ^ 256 := by rw [hmEq]; exact ecdh4Mul_lt _ _
  have hY3 : m.y3 = ecdh4Dbl (ecdh4Sub m.p1 m.p2) := by rw [hmEq]; rfl
  have hZP : m.zeroP = decide (ecdh4Freeze m.accIn.z = 0) := by rw [hmEq]; rfl
  have hOutY : m.accOut.y =
      if m.zeroQ then m.accIn.y else if m.zeroP && !m.zeroQ then m.qy else m.y3 := by
    have h1 := congrArg (fun x => x.accOut.y) hmEq
    dsimp only [mkMadd] at h1
    rw [← hZP] at h1
    have h3 : (mkMadd m.accIn m.qx m.qy m.zeroQ).y3 = m.y3 := congrArg Ecdh4Madd.y3 hmEq.symm
    change m.accOut.y =
      if m.zeroQ = true then m.accIn.y else if (m.zeroP && !m.zeroQ) = true then m.qy else m.y3
    cases hq : m.zeroQ <;> cases hp : m.zeroP <;> simp [hq, hp] at h1 ⊢
    · exact h1.trans h3
    · exact h1
    · exact h1
    · exact h1
  dsimp only [c1MaddTrace]
  simp only [List.flatten_cons, List.flatten_nil]
  -- 0x0228: sw ra, 16(sp); copy8(c1CurY -> c1SavedY)
  let r₀ := SRegs.ofCore c₀
  have hc0 : r₀.toCore 0x0228#32 = c₀ := by rw [← hpc]; exact SRegs.toCore_ofCore hnt hnp
  have hsp0 : r₀.sp = c1Sp := hsp
  have hra0' : r₀.ra = ra := hra0
  have hb0 := (coreObsIoExec_of_slBlock4S c1_madd0_parts.1 r₀ im₀ []
    (coreImemLoaded_of_imemMatchesImage 1 him)
    (by
      simp [SLBlock4PreS, c1B_0228, Mini4PreS, SRegs.get, hsp0, c1Sp,
        isCoreStackAddr, coreStackBase])).1
  dsimp only [evalSLBlock4S, c1B_0228, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb0
  rw [show r₀.sp + BitVec.setWidth 32 (16 : Int64).toBitVec = c1RaAddr by rw [hsp0]; decide,
    show BitVec.extractLsb' 2 10 c1RaAddr = BitVec.ofNat 10 908 by decide, hra0'] at hb0
  refine (hb0.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc0.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁ im₁ ⟨hc1, him1⟩ => ?_)
  subst hc1
  rw [him1]
  let im1 := im₀.writeWord (BitVec.ofNat 10 908) ra
  have hag1 : imemAgreeOutside im₀ im1 908 909 := c1_writeWord_agree im₀ 908 ra (by decide)
  have him1 : ImemMatchesImage im1 (imgOfCore 1) := c1_imem_preserve him hag1 (by decide)
  refine (c1_call_copy8 c1_madd0_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (by decide) (by decide) (src := c1CurY) (dst := c1SavedY) him1 rfl rfl rfl (by exact hsp0)
    (by simp [SRegs.toCore, BioRegs.get, hsp0, c1Sp, c1CurY])
    (by simp [SRegs.toCore, BioRegs.get, hsp0, c1Sp, c1SavedY])
    ⟨c1_local_of_stack c1_stack_curY.1, c1_stack_curY.2⟩ c1_stack_savedY (by decide)
    (by decide)).trans
    (coreObsIoExec_pointwise fun c₂ im₂ ⟨him2, hnt2, hnp2, hpc2, hsp2, hsav2, hag2⟩ => ?_)
  have hsav2Eq : (imemReadFe8 im₂ c1SavedY).val = m.accIn.y := by
    rw [hsav2, c1_readFe8_of_agree hag1 (by decide) (by decide) (by decide), hy0]
  -- 0x0230: pop zpW from F0, sw zpW, 12(sp)
  let zpW : BitVec 32 := if m.zeroP then 0xffffffff#32 else 0#32
  let r₂ := SRegs.ofCore c₂
  have hc2 : r₂.toCore 0x0230#32 = c₂ := by rw [← hpc2]; exact SRegs.toCore_ofCore hnt2 hnp2
  have hsp2' : r₂.sp = c1Sp := hsp2
  have hb2 := (coreObsIoExec_of_slBlock4S c1_madd0_parts.2.1 r₂ im₂ [zpW]
    (coreImemLoaded_of_imemMatchesImage 1 him2)
    (by
      simp [SLBlock4PreS, c1B_0230, Mini4PreS, SRegs.get, SRegs.set, execMini4S, hsp2', c1Sp,
        isCoreStackAddr, coreStackBase])).1
  dsimp only [evalSLBlock4S, c1B_0230, execMini4S, slBlockEndPc, SRegs.get, SRegs.set,
    List.headD_cons, List.tail_cons] at hb2
  rw [show r₂.sp + BitVec.setWidth 32 (12 : Int64).toBitVec = c1MagAddr by rw [hsp2']; decide,
    show BitVec.extractLsb' 2 10 c1MagAddr = BitVec.ofNat 10 907 by decide] at hb2
  refine (hb2.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc2.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₃ im₃ ⟨hc3, him3⟩ => ?_)
  subst hc3
  rw [him3]
  let im3 := im₂.writeWord (BitVec.ofNat 10 907) zpW
  have hag3 : imemAgreeOutside im₂ im3 907 908 := c1_writeWord_agree im₂ 907 zpW (by decide)
  have him3 : ImemMatchesImage im3 (imgOfCore 1) := c1_imem_preserve him2 hag3 (by decide)
  -- 0x0234: m2h(qx, zsq)
  refine (c1_call_m2h c1_madd0_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (by decide) (by decide) m.qx m.accIn.zsq him3 rfl rfl rfl (by exact hsp2')).trans
    (coreObsIoExec_pointwise fun c₄ im₄ ⟨him4, hnt4, hnp4, hpc4, hsp4, hag4⟩ => ?_)
  have hsh4 : im₄.readWord (BitVec.ofNat 10 904) = BitVec.ofNat 32 (bankSh b) := by
    rw [hag4 904 (by decide) (by decide), hag3 904 (by decide) (by decide),
      hag2 904 (by decide) (by decide), hag1 904 (by decide) (by decide)]; exact hsh
  -- 0x0238: evWait(4, b)
  let r₄ := SRegs.ofCore c₄
  have hc4 : r₄.toCore 0x0238#32 = c₄ := by rw [← hpc4]; exact SRegs.toCore_ofCore hnt4 hnp4
  have hb4 := (coreObsIoExec_of_slBlock4S c1_madd0_parts.2.2.1 r₄ im₄ []
    (coreImemLoaded_of_imemMatchesImage 1 him4) (by simp [SLBlock4PreS, c1B_0238, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c1B_0238, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb4
  refine (hb4.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc4.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₅ im₅ ⟨hc5, him5⟩ => ?_)
  subst hc5
  rw [him5]
  refine (c1_call_evWait c1_madd0_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (by decide) (by decide) 4#32 b (c1_ev_nz 4#32 b (by simp)) him4 rfl rfl rfl
    (by exact hsp4) rfl hsh4).trans
    (coreObsIoExec_pointwise fun c₆ im₆ ⟨him6Eq, him6, hnt6, hnp6, hpc6, hsp6⟩ => ?_)
  rw [him6Eq] at him6 ⊢
  -- 0x023c: push8_f1(c1Qy)
  have hqy4W : imemReadWords im₄ c1Qy 8 = w8OfNat m.qy := by
    rw [imemReadWords_eq_w8OfNat, c1_readFe8_of_agree hag4 (by decide) (by decide) (by decide),
      c1_readFe8_of_agree hag3 (by decide) (by decide) (by decide),
      c1_readFe8_of_agree hag2 (by decide) (by decide) (by decide),
      c1_readFe8_of_agree hag1 (by decide) (by decide) (by decide), hqy0]
  let r₆ := SRegs.ofCore c₆
  have hc6 : r₆.toCore 0x023c#32 = c₆ := by rw [← hpc6]; exact SRegs.toCore_ofCore hnt6 hnp6
  have hsp6' : r₆.sp = c1Sp := hsp6
  have hb6 := (coreObsIoExec_of_slBlock4S c1_madd0_parts.2.2.2.1 r₆ im₄ []
    (coreImemLoaded_of_imemMatchesImage 1 him6) (by simp [SLBlock4PreS, c1B_023c, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c1B_023c, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb6
  refine (hb6.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc6.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₇ im₇ ⟨hc7, him7⟩ => ?_)
  subst hc7
  rw [him7]
  refine (c1_call_push8 c1_push8_f1_cert
    c1_madd0_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    (by decide) (by decide) (ptr := c1Qy) him6 rfl rfl rfl (by exact hsp6')
    (by simp [SRegs.toCore, BioRegs.get, hsp6', c1Sp, c1Qy]) hqy4W
    ⟨c1_local_of_stack c1_stack_qy.1, c1_stack_qy.2⟩).trans
    (coreObsIoExec_pointwise fun c₈ im₈ ⟨him8Eq, him8, hnt8, hnp8, hpc8, hsp8⟩ => ?_)
  rw [him8Eq] at him8 ⊢
  -- 0x0240: m2h(qy, z1_3)
  refine (c1_call_m2h c1_madd1_parts.1 (by decide) (by decide) m.qy m.z1_3
    him8 hnt8 hnp8 hpc8 hsp8).trans
    (coreObsIoExec_pointwise fun c₉ im₉ ⟨him9, hnt9, hnp9, hpc9, hsp9, hag9⟩ => ?_)
  -- 0x0244: pop8_f0(c1T0, w8OfNat m.s2p)
  let r₉ := SRegs.ofCore c₉
  have hc9 : r₉.toCore 0x0244#32 = c₉ := by rw [← hpc9]; exact SRegs.toCore_ofCore hnt9 hnp9
  have hsp9' : r₉.sp = c1Sp := hsp9
  have hb9 := (coreObsIoExec_of_slBlock4S c1_madd0_parts.2.2.2.2.1 r₉ im₉ []
    (coreImemLoaded_of_imemMatchesImage 1 him9) (by simp [SLBlock4PreS, c1B_0244, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c1B_0244, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb9
  refine (hb9.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc9.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁₀ im₁₀ ⟨hc10, him10⟩ => ?_)
  subst hc10
  rw [him10]
  refine (c1_call_pop8 c1_pop8_f0_cert c1_madd1_parts.2.1 (by decide) (by decide)
    (ptr := c1T0) (ws := w8OfNat m.s2p) him9 rfl rfl rfl (by exact hsp9')
    (by simp [SRegs.toCore, BioRegs.get, hsp9', c1Sp, c1T0]) (w8_len _) c1_stack_t0
    (by decide)).trans
    (coreObsIoExec_pointwise fun c₁₁ im₁₁ ⟨him11, hnt11, hnp11, hpc11, hsp11, ht0W11, hag11⟩ => ?_)
  have ht0Val11 : (imemReadFe8 im₁₁ c1T0).val = m.s2p := c1_readFe8_of_words ht0W11 hS2pLt
  have hyVal11 : (imemReadFe8 im₁₁ c1CurY).val = m.accIn.y := by
    rw [c1_readFe8_of_agree hag11 (by decide) (by decide) (by decide),
      c1_readFe8_of_agree hag9 (by decide) (by decide) (by decide),
      c1_readFe8_of_agree hag4 (by decide) (by decide) (by decide),
      c1_readFe8_of_agree hag3 (by decide) (by decide) (by decide),
      c1_readFe8_of_agree hag2 (by decide) (by decide) (by decide),
      c1_readFe8_of_agree hag1 (by decide) (by decide) (by decide), hy0]
  -- 0x0248: feSub(c1T1, c1T0, c1CurY)
  let r₁₁ := SRegs.ofCore c₁₁
  have hc11 : r₁₁.toCore 0x0248#32 = c₁₁ := by rw [← hpc11]; exact SRegs.toCore_ofCore hnt11 hnp11
  have hsp11' : r₁₁.sp = c1Sp := hsp11
  have hb11 := (coreObsIoExec_of_slBlock4S c1_madd0_parts.2.2.2.2.2.1 r₁₁ im₁₁ []
    (coreImemLoaded_of_imemMatchesImage 1 him11) (by simp [SLBlock4PreS, c1B_0248, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c1B_0248, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb11
  refine (hb11.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc11.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁₂ im₁₂ ⟨hc12, him12⟩ => ?_)
  subst hc12
  rw [him12]
  refine (c1_call_feSub c1_madd1_parts.2.2.1 (by decide) (by decide)
    (outPtr := c1T1) (xPtr := c1T0) (yPtr := c1CurY) him11 rfl rfl rfl (by exact hsp11')
    (by simp [SRegs.toCore, BioRegs.get, hsp11', c1Sp, c1T1])
    (by simp [SRegs.toCore, BioRegs.get, hsp11', c1Sp, c1T0])
    (by simp [SRegs.toCore, BioRegs.get, hsp11', c1Sp, c1CurY])
    c1_stack_t1 (by decide) c1_stack_t0 c1_stack_curY).trans
    (coreObsIoExec_pointwise fun c₁₃ im₁₃ ⟨him13, hnt13, hnp13, hpc13, hsp13, hrVal13, hag13⟩ => ?_)
  have hr13Eq : (imemReadFe8 im₁₃ c1T1).val = m.rVal := by rw [hrVal13, ht0Val11, hyVal11, ← hRVal]
  -- 0x0250: feSqr(c1T0, c1T1)
  let r₁₃ := SRegs.ofCore c₁₃
  have hc13 : r₁₃.toCore 0x0250#32 = c₁₃ := by rw [← hpc13]; exact SRegs.toCore_ofCore hnt13 hnp13
  have hsp13' : r₁₃.sp = c1Sp := hsp13
  have hb13 := (coreObsIoExec_of_slBlock4S c1_madd0_parts.2.2.2.2.2.2.1 r₁₃ im₁₃ []
    (coreImemLoaded_of_imemMatchesImage 1 him13) (by simp [SLBlock4PreS, c1B_0250, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c1B_0250, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb13
  refine (hb13.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc13.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁₄ im₁₄ ⟨hc14, him14⟩ => ?_)
  subst hc14
  rw [him14]
  refine (c1_call_feSqr c1_madd1_parts.2.2.2.1 (by decide) (by decide)
    (outPtr := c1T0) (xPtr := c1T1) him13 rfl rfl rfl (by exact hsp13')
    (by simp [SRegs.toCore, BioRegs.get, hsp13', c1Sp, c1T0])
    (by simp [SRegs.toCore, BioRegs.get, hsp13', c1Sp, c1T1])
    c1_stack_t0 (by decide) ⟨c1_local_of_stack c1_stack_t1.1, c1_stack_t1.2⟩).trans
    (coreObsIoExec_pointwise fun c₁₅ im₁₅ ⟨him15, hnt15, hnp15, hpc15, hsp15, hr2_15, hag15⟩ => ?_)
  have hr2Eq15 : (imemReadFe8 im₁₅ c1T0).val = m.r2 := by rw [hr2_15, hr13Eq, ← hR2]
  have hsh15 : im₁₅.readWord (BitVec.ofNat 10 904) = BitVec.ofNat 32 (bankSh b) := by
    rw [hag15 904 (by decide) (by decide) (by decide), hag13 904 (by decide) (by decide),
      hag11 904 (by decide) (by decide), hag9 904 (by decide) (by decide)]
    exact hsh4
  -- 0x0256: evAdv(b -> nextBank3 b)
  refine (c1_call_evAdv c1_madd1_parts.2.2.2.2.1 (by decide) (by decide) b
    him15 hnt15 hnp15 hpc15 hsp15 hsh15).trans
    (coreObsIoExec_pointwise fun c₁₆ im₁₆ ⟨him16, hnt16, hnp16, hpc16, hsp16, hsh16, hag16⟩ => ?_)
  -- 0x0258: m2h(h, iVal)
  refine (c1_call_m2h c1_madd1_parts.2.2.2.2.2.1 (by decide) (by decide) m.h m.iVal
    him16 hnt16 hnp16 hpc16 hsp16).trans
    (coreObsIoExec_pointwise fun c₁₇ im₁₇ ⟨him17, hnt17, hnp17, hpc17, hsp17, hag17⟩ => ?_)
  have hsh17 : im₁₇.readWord (BitVec.ofNat 10 904) = BitVec.ofNat 32 (bankSh (nextBank3 b)) := by
    rw [hag17 904 (by decide) (by decide)]; exact hsh16
  -- 0x025c: evWait(4, nextBank3 b)
  let r₁₇ := SRegs.ofCore c₁₇
  have hc17 : r₁₇.toCore 0x025c#32 = c₁₇ := by rw [← hpc17]; exact SRegs.toCore_ofCore hnt17 hnp17
  have hb17 := (coreObsIoExec_of_slBlock4S c1_madd0_parts.2.2.2.2.2.2.2.1 r₁₇ im₁₇ []
    (coreImemLoaded_of_imemMatchesImage 1 him17) (by simp [SLBlock4PreS, c1B_025c, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c1B_025c, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb17
  refine (hb17.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc17.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₁₈ im₁₈ ⟨hc18, him18⟩ => ?_)
  subst hc18
  rw [him18]
  refine (c1_call_evWait c1_madd1_parts.2.2.2.2.2.2.1 (by decide) (by decide) 4#32 (nextBank3 b)
    (c1_ev_nz 4#32 (nextBank3 b) (by simp)) him17 rfl rfl rfl (by exact hsp17) rfl hsh17).trans
    (coreObsIoExec_pointwise fun c₁₉ im₁₉ ⟨him19Eq, him19, hnt19, hnp19, hpc19, hsp19⟩ => ?_)
  rw [him19Eq] at him19 ⊢
  -- 0x0260: push8_f1(c1T0 = r2), then hand off to c1_do_madd_tail at 0x0264
  have ht0W17 : imemReadWords im₁₇ c1T0 8 = w8OfNat m.r2 := by
    rw [imemReadWords_eq_w8OfNat, c1_readFe8_of_agree hag17 (by decide) (by decide) (by decide),
      c1_readFe8_of_agree hag16 (by decide) (by decide) (by decide), hr2Eq15]
  have ht1Val17 : (imemReadFe8 im₁₇ c1T1).val = m.rVal := by
    rw [c1_readFe8_of_agree hag17 (by decide) (by decide) (by decide),
      c1_readFe8_of_agree hag16 (by decide) (by decide) (by decide),
      c1_readFe8_of_two hag15 (by decide) (by decide) (by decide) (by decide), hr13Eq]
  have hyVal17 : (imemReadFe8 im₁₇ c1CurY).val = m.accIn.y := by
    rw [c1_readFe8_of_agree hag17 (by decide) (by decide) (by decide),
      c1_readFe8_of_agree hag16 (by decide) (by decide) (by decide),
      c1_readFe8_of_two hag15 (by decide) (by decide) (by decide) (by decide),
      c1_readFe8_of_agree hag13 (by decide) (by decide) (by decide), hyVal11]
  let r₁₉ := SRegs.ofCore c₁₉
  have hc19 : r₁₉.toCore 0x0260#32 = c₁₉ := by
    rw [← hpc19]
    exact SRegs.toCore_ofCore hnt19 hnp19
  have hsp19' : r₁₉.sp = c1Sp := hsp19
  have hb19 := (coreObsIoExec_of_slBlock4S c1_madd0_parts.2.2.2.2.2.2.2.2.1 r₁₉ im₁₇ []
    (coreImemLoaded_of_imemMatchesImage 1 him19) (by simp [SLBlock4PreS, c1B_0260, Mini4PreS])).1
  dsimp only [evalSLBlock4S, c1B_0260, execMini4S, slBlockEndPc, evalImmOp4,
    SRegs.get, SRegs.set] at hb19
  refine (hb19.conseq (fun c im ⟨hc, himx⟩ => ⟨hc.trans hc19.symm, himx⟩) fun _ _ h => h).trans
    (coreObsIoExec_pointwise fun c₂₀ im₂₀ ⟨hc20, him20⟩ => ?_)
  subst hc20
  rw [him20]
  refine (c1_call_push8 c1_push8_f1_cert c1_madd1_parts.2.2.2.2.2.2.2.1 (by decide) (by decide)
    (ptr := c1T0) him19 rfl rfl rfl (by exact hsp19')
    (by simp [SRegs.toCore, BioRegs.get, hsp19', c1Sp, c1T0]) ht0W17
    ⟨c1_local_of_stack c1_stack_t0.1, c1_stack_t0.2⟩).trans
    (coreObsIoExec_pointwise fun c₂₁ im₂₁ ⟨him21Eq, him21, hnt21, hnp21, hpc21, hsp21⟩ => ?_)
  rw [him21Eq] at him21 ⊢
  have hpres17 : ∀ w : Nat, w < 1024 → (905 ≤ w ∧ w ≤ 908) ∨ (912 ≤ w ∧ w < 976) ∨
      (984 ≤ w ∧ w < 992) ∨ (1016 ≤ w ∧ w < 1024) →
      im₁₇.readWord (BitVec.ofNat 10 w) = im3.readWord (BitVec.ofNat 10 w) := by
    intro w hw hrg
    have hne : w ≠ 904 ∧ (w < 884 ∨ 904 ≤ w) ∧ (w < 976 ∨ 984 ≤ w) ∧ (w < 992 ∨ 1016 ≤ w) := by
      omega
    rw [hag17 w hw (by omega), hag16 w hw (by omega),
      hag15 w hw (by omega) (by simp [c1T0]; omega),
      hag13 w hw (by simp [c1T1]; omega), hag11 w hw (by simp [c1T0]; omega),
      hag9 w hw (by omega), hag4 w hw (by omega)]
  have hfePres17 : ∀ (p : BitVec 32), p.toNat % 4 = 0 → p.toNat + 32 ≤ 0x1000 →
      (912 ≤ p.toNat / 4 ∧ p.toNat / 4 + 8 ≤ 976) ∨
      (984 ≤ p.toNat / 4 ∧ p.toNat / 4 + 8 ≤ 992) ∨
      (1016 ≤ p.toNat / 4 ∧ p.toNat / 4 + 8 ≤ 1024) →
      (imemReadFe8 im₁₇ p).val = (imemReadFe8 im3 p).val := by
    intro p hpAl hpFit hrg
    apply congrArg Fe8.val
    have hword : ∀ k < 8,
        im₁₇.readWord (BitVec.ofNat 10 ((p + BitVec.ofNat 32 (4 * k)).toNat / 4)) =
        im3.readWord (BitVec.ofNat 10 ((p + BitVec.ofNat 32 (4 * k)).toNat / 4)) := by
      intro k hk
      have hidx : (p + BitVec.ofNat 32 (4 * k)).toNat / 4 = p.toNat / 4 + k := by
        rw [bv32_add_const_toNat (by omega)]
        omega
      rw [hidx]
      exact hpres17 _ (by omega) (by omega)
    unfold imemReadFe8
    have h0 := hword 0 (by decide)
    have h1 := hword 1 (by decide)
    have h2 := hword 2 (by decide)
    have h3 := hword 3 (by decide)
    have h4 := hword 4 (by decide)
    have h5 := hword 5 (by decide)
    have h6 := hword 6 (by decide)
    have h7 := hword 7 (by decide)
    simp only [Nat.mul_zero, BitVec.add_zero] at h0
    rw [h0, h1, h2, h3, h4, h5, h6, h7]
  have hwin17 : im₁₇.readWord (BitVec.ofNat 10 905) = im₀.readWord (BitVec.ofNat 10 905) := by
    rw [hpres17 905 (by decide) (by decide), hag3 905 (by decide) (by decide),
      hag2 905 (by decide) (by decide), hag1 905 (by decide) (by decide)]
  have hzq17 : im₁₇.readWord (BitVec.ofNat 10 906) = if m.zeroQ then 0xffffffff#32 else 0#32 := by
    rw [hpres17 906 (by decide) (by decide), hag3 906 (by decide) (by decide),
      hag2 906 (by decide) (by decide), hag1 906 (by decide) (by decide)]
    exact hzq
  have hzp17 : im₁₇.readWord (BitVec.ofNat 10 907) = if m.zeroP then 0xffffffff#32 else 0#32 := by
    rw [hpres17 907 (by decide) (by decide)]
    exact WordMem.readWord_writeWord_same im₂ _ _
  have hra17 : im₁₇.readWord (BitVec.ofNat 10 908) = ra := by
    rw [hpres17 908 (by decide) (by decide), hag3 908 (by decide) (by decide),
      hag2 908 (by decide) (by decide)]
    exact WordMem.readWord_writeWord_same im₀ _ _
  have hqy17 : (imemReadFe8 im₁₇ c1Qy).val = m.qy := by
    rw [hfePres17 c1Qy (by decide) (by decide) (by decide),
      c1_readFe8_of_agree hag3 (by decide) (by decide) (by decide),
      c1_readFe8_of_agree hag2 (by decide) (by decide) (by decide),
      c1_readFe8_of_agree hag1 (by decide) (by decide) (by decide), hqy0]
  have hsav17 : (imemReadFe8 im₁₇ c1SavedY).val = m.accIn.y := by
    rw [hfePres17 c1SavedY (by decide) (by decide) (by decide),
      c1_readFe8_of_agree hag3 (by decide) (by decide) (by decide), hsav2Eq]
  have htbl17 : ∀ i < 8, (imemReadFe8 im₁₇ (c1TblY i)).val = tblY i := by
    intro i hi
    have hti := c1_tblY_toNat hi
    rw [hfePres17 (c1TblY i) (c1_stack_tblY hi).1.2.2 (c1_stack_tblY hi).2 (.inl (by omega)),
      c1_readFe8_of_agree hag3 (c1_stack_tblY hi).1.2.2 (c1_stack_tblY hi).2 (.inr (by omega)),
      c1_readFe8_of_agree hag2 (c1_stack_tblY hi).1.2.2 (c1_stack_tblY hi).2
        (.inl (by simp [c1SavedY]; omega)),
      c1_readFe8_of_agree hag1 (c1_stack_tblY hi).1.2.2 (c1_stack_tblY hi).2 (.inr (by omega))]
    exact htbl0 i hi
  have htail := c1_do_madd_tail b m tblY hra hP1Lt hP2Lt hY3 hOutY him21 hnt21 hnp21 hpc21 hsp21
    hsh17 hwin17 hzq17 hzp17 hra17 ht1Val17 hyVal17 hqy17 hsav17 htbl17
  simpa only [c1MaddTailTrace, List.flatten_cons, List.flatten_nil] using htail

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio
