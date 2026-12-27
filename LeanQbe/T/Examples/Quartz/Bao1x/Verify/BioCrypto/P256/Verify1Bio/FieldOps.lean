/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify1Bio.ArithOps

/-!
# Lazy P-256 Field & Scalar-Bit Subroutines (`Verify1Bio.FieldOps`)

Symbolic verification over `Eventually verifyStep` of the 7 field & scalar-bit helpers in
`p256_verify_1core.S` built cleanly on `BasicOps` and `ArithOps`:
- `fe_add` (`0x5f2`), `fe_sub` (`0x60e`), `fe_halve` (`0x62a`), `fe_freeze` (`0x656`)
- `chk_1_lt_n` (`0x8ba`), `make_x3` (`0x854`), `get_naf_bit` (`0x878`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify1Bio

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

@[expose] public section

/-- Flatten nested `Eventually verifyStep` when chaining a subroutine call into its caller. -/
theorem eventually_verifyStep_join {P : MachineState 32 → Prop} {ms : MachineState 32}
    (h : Eventually verifyStep (Eventually verifyStep P) ms) :
    Eventually verifyStep P ms :=
  eventually_verifyStep_bind h fun _ h' => h'

/-! ## 1. Field Arithmetic Helpers (`fe_add`, `fe_sub`, `fe_halve`, `fe_freeze`) -/

/-- **`fe_add` (`0x5f2`) Spec:** alias-safe lazy `[0, 2^256)` addition mod `p256`
(preserves `a0 = dst`, `sp`, `HasVerifyRodata`, and `F`). -/
theorem fe_add_spec {d : MachineData 32} {dst a b : BitVec 32} {dstOld xs ys : List (BitVec 32)}
    {retPc : Nat} {R F : Mem 32 → Prop} {post : MachineState 32 → Prop}
    (hdLen : dstOld.length = 8) (hxLen : xs.length = 8) (hyLen : ys.length = 8)
    (hretEven : retPc % 2 = 0) (hretLt : retPc < 2 ^ 32)
    (hdAl : dst.toNat % 4 = 0) (haAl : a.toNat % 4 = 0) (hbAl : b.toNat % 4 = 0)
    (hdLo : 0x0d24 ≤ dst.toNat) (hdHi : dst.toNat + 32 ≤ 0x1000)
    (haFit : a.toNat + 32 ≤ 2 ^ 32) (hbFit : b.toNat + 32 ≤ 2 ^ 32)
    (hnpa : NonPartialOverlap dst a 8) (hnpb : NonPartialOverlap dst b 8)
    (hF : FramePreserved dst 8 F)
    (hra : d.regs.get .x1 = BitVec.ofNat 32 retPc)
    (ha0 : d.regs.get .x10 = dst) (ha1 : d.regs.get .x11 = a) (ha2 : d.regs.get .x12 = b)
    (hmem : d.dmem =⋆ WordsAt dst dstOld ⋆ R) (hro : HasVerifyRodata d.dmem) (hFd : F d.dmem)
    (hxs : MemHasWords d.dmem a xs) (hys : MemHasWords d.dmem b ys)
    (hpost : ∀ (d' : MachineData 32) (out : List (BitVec 32)),
      out.length = 8 →
      evalWords32 out % p256 = fpAdd (evalWords32 xs) (evalWords32 ys) →
      d'.regs.get .x2 = d.regs.get .x2 → d'.regs.get .x10 = dst →
      (d'.dmem =⋆ WordsAt dst out ⋆ R) → HasVerifyRodata d'.dmem → F d'.dmem →
      post ⟨d', Int64.ofNat retPc⟩) :
    Eventually verifyStep post ⟨d, Int64.ofNat 0x5f2⟩ := by
  have hdFit : dst.toNat + 32 ≤ 2 ^ 32 := by omega
  have hFRo := framePreserved_and (framePreserved_rodata hdLo hdHi) hF
  have hret : ∀ {d1 : MachineData 32} {out : List (BitVec 32)},
      out.length = 8 →
      evalWords32 out % p256 = fpAdd (evalWords32 xs) (evalWords32 ys) →
      d1.regs.get .x2 = d.regs.get .x2 → d1.regs.get .x7 = dst →
      d1.regs.get .x26 = BitVec.ofNat 32 retPc →
      (d1.dmem =⋆ WordsAt dst out ⋆ R) → HasVerifyRodata d1.dmem → F d1.dmem →
      Eventually verifyStep post ⟨d1, Int64.ofNat 0x60a⟩ := by
    intro d1 out hoLen hmod hsp ht2 hx26 hmem1 hro1 hF1
    refine verifyStep_alu (pc := 0x60a) (sz := 2) (op := .ADD .x10 .x0 .x7) (by decide) rfl ?_
    refine verifyStep_jalr0 (pc := 0x60c) (sz := 2) (rd := .x0) (rs1 := .x26) (retPc := retPc)
      (by decide) (by vreg_norm; exact hx26) hretEven hretLt ?_
    exact .done _ (hpost _ out hoLen hmod (by vreg_norm; exact hsp) (by vreg_norm; exact ht2)
      hmem1 hro1 hF1)
  have hnpRo : NonPartialOverlap dst 0x0c84#32 8 :=
    Or.inr (Or.inr (by rw [show (0x0c84#32).toNat = 0x0c84 by decide]; omega))
  have h1pAl : (0x0c84#32).toNat % 4 = 0 := by decide
  have h1pFit : (0x0c84#32).toNat + 32 ≤ 2 ^ 32 := by decide
  have h1pLen : constOnepWords.length = 8 := rfl
  have hfold : ∀ (d1 : MachineData 32) (cur : List (BitVec 32)) (c : BitVec 32),
      cur.length = 8 → c.toNat ≤ 1 →
      (evalWords32 cur + c.toNat * 2 ^ 256) % p256 = fpAdd (evalWords32 xs) (evalWords32 ys) →
      (c = 1#32 → evalWords32 cur + p256Delta < 2 ^ 256 → True) →
      d1.regs.get .x2 = d.regs.get .x2 → d1.regs.get .x7 = dst →
      d1.regs.get .x26 = BitVec.ofNat 32 retPc → d1.regs.get .x10 = c →
      (d1.dmem =⋆ WordsAt dst cur ⋆ R) → HasVerifyRodata d1.dmem → F d1.dmem →
      Eventually verifyStep post ⟨d1, Int64.ofNat 0x5f8⟩ := by
    intro d1 cur c hcurLen hcLe hmod _ hsp1 ht21 hx261 ha01 hmem1 hro1 hF1
    refine verifyStep_beq (pc := 0x5f8) (sz := 2) (tgt := 0x60a) (rs1 := .x10) (rs2 := .x0)
      (off := 18) (by decide) (by decide) (by decide) (by decide) ?_
    rw [ha01, RegFile.get_x0]
    by_cases hc0 : c = 0#32
    · rw [ite_eq_left hc0]
      rw [hc0, show (0#32).toNat = 0 by decide, Nat.zero_mul, Nat.add_zero] at hmod
      exact hret hcurLen hmod hsp1 ht21 hx261 hmem1 hro1 hF1
    · rw [ite_eq_right hc0]
      have hc1 : c.toNat = 1 := by
        have hnz : c.toNat ≠ 0 := fun h => hc0 (BitVec.eq_of_toNat_eq h)
        omega
      refine verifyStep_aluRun (pc := 0x5fa) (n := 2) (pcEnd := 0x5fe)
        (ops := [(0x5fa, .ADD .x10 .x0 .x7), (0x5fc, .ADD .x11 .x0 .x7)]) (by decide) ?_
      refine verifyStep_la (pc := 0x5fe) (rd := .x12) (addr := 0x0c84#32) (hi := 0) (lo := 1670)
        (by decide) (by decide) (by decide) (by decide) ?_
      refine verifyStep_jal (pc := 0x606) (sz := 2) (tgt := 0x586) (rd := .x1) (off := -128)
        (by decide) (by decide) (by decide) (by decide) ?_
      refine eventually_verifyStep_join (add8_spec hcurLen hcurLen h1pLen (retPc :=
        0x608) (by decide) (by decide)
        hdAl hdAl h1pAl hdFit hdFit h1pFit (Or.inl rfl) hnpRo hFRo
        (by vreg_norm) (by vreg_norm; exact ht21) (by vreg_norm; exact ht21) (by vreg_norm)
        hmem1 ⟨hro1, hF1⟩ (memHasWords_of_sep hmem1 (by rw [hcurLen]; decide))
        (hasVerifyRodata_constOnep hro1) ?_)
      intro d2 out2 c2 ho2 hc2 heq2 hlp2 ha02 hmem2 ⟨hro2, hF2⟩
      refine verifyStep_jal (pc := 0x608) (sz := 2) (tgt := 0x5f8) (rd := .x0) (off := -16)
        (by decide) (by decide) (by decide) (by decide) ?_
      have hsp2 : d2.regs.get .x2 = d.regs.get .x2 := by
        rw [hlp2.1]; vreg_norm; exact hsp1
      have ht22 : d2.regs.get .x7 = dst := by
        rw [hlp2.2.1]; vreg_norm; exact ht21
      have hx262 : d2.regs.get .x26 = BitVec.ofNat 32 retPc := by
        rw [hlp2.2.2.1]; vreg_norm; exact hx261
      rw [evalWords32_constOnep] at heq2
      have hmod2 : (evalWords32 out2 + c2.toNat * 2 ^ 256) % p256 =
          fpAdd (evalWords32 xs) (evalWords32 ys) := by
        rw [heq2, ← hmod, hc1, Nat.one_mul]
        have hd : p256 + p256Delta = 2 ^ 256 := p256_add_delta
        rw [← hd, ← Nat.add_assoc, Nat.add_comm (evalWords32 cur) p256, Nat.add_assoc,
          Nat.add_mod_left]
      refine verifyStep_beq (pc := 0x5f8) (sz := 2) (tgt := 0x60a) (rs1 := .x10) (rs2 := .x0)
        (off := 18) (by decide) (by decide) (by decide) (by decide) ?_
      vreg_norm
      rw [ha02]
      by_cases hc20 : c2 = 0#32
      · rw [ite_eq_left hc20]
        rw [hc20, show (0#32).toNat = 0 by decide, Nat.zero_mul, Nat.add_zero] at hmod2
        exact hret ho2 hmod2 (by vreg_norm; exact hsp2) (by vreg_norm; exact ht22)
          (by vreg_norm; exact hx262) hmem2 hro2 hF2
      · rw [ite_eq_right hc20]
        have hc21 : c2.toNat = 1 := by
          have hnz : c2.toNat ≠ 0 := fun h => hc20 (BitVec.eq_of_toNat_eq h)
          omega
        have hcurLt : evalWords32 cur < 2 ^ 256 := evalWords32_8_lt hcurLen
        have hout2Lt : evalWords32 out2 < p256Delta := by omega
        refine verifyStep_aluRun (pc := 0x5fa) (n := 2) (pcEnd := 0x5fe)
          (ops := [(0x5fa, .ADD .x10 .x0 .x7), (0x5fc, .ADD .x11 .x0 .x7)]) (by decide) ?_
        refine verifyStep_la (pc := 0x5fe) (rd := .x12) (addr := 0x0c84#32) (hi := 0) (lo := 1670)
          (by decide) (by decide) (by decide) (by decide) ?_
        refine verifyStep_jal (pc := 0x606) (sz := 2) (tgt := 0x586) (rd := .x1) (off := -128)
          (by decide) (by decide) (by decide) (by decide) ?_
        refine eventually_verifyStep_join (add8_spec ho2 ho2 h1pLen (retPc :=
          0x608) (by decide) (by decide)
          hdAl hdAl h1pAl hdFit hdFit h1pFit (Or.inl rfl) hnpRo hFRo
          (by vreg_norm) (by vreg_norm; exact ht22) (by vreg_norm; exact ht22) (by vreg_norm)
          hmem2 ⟨hro2, hF2⟩ (memHasWords_of_sep hmem2 (by rw [ho2]; decide))
          (hasVerifyRodata_constOnep hro2) ?_)
        intro d3 out3 c3 ho3 hc3 heq3 hlp3 ha03 hmem3 ⟨hro3, hF3⟩
        refine verifyStep_jal (pc := 0x608) (sz := 2) (tgt := 0x5f8) (rd := .x0) (off := -16)
          (by decide) (by decide) (by decide) (by decide) ?_
        rw [evalWords32_constOnep] at heq3
        have hdeltaLt : 2 * p256Delta < 2 ^ 256 := by decide
        have hc30 : c3 = 0#32 := BitVec.eq_of_toNat_eq (by
          rw [show (0#32).toNat = 0 by decide]; omega)
        have hmod3 : evalWords32 out3 % p256 = fpAdd (evalWords32 xs) (evalWords32 ys) := by
          have hc3n : c3.toNat = 0 := by rw [hc30]; decide
          rw [hc3n, Nat.zero_mul, Nat.add_zero] at heq3
          rw [heq3, ← hmod2, hc21, Nat.one_mul]
          have hd : p256 + p256Delta = 2 ^ 256 := p256_add_delta
          rw [← hd, ← Nat.add_assoc, Nat.add_comm (evalWords32 out2) p256, Nat.add_assoc,
            Nat.add_mod_left]
        refine verifyStep_beq (pc := 0x5f8) (sz := 2) (tgt := 0x60a) (rs1 := .x10) (rs2 := .x0)
          (off := 18) (by decide) (by decide) (by decide) (by decide) ?_
        vreg_norm
        rw [ha03, hc30, ite_eq_left rfl]
        have hsp3 : d3.regs.get .x2 = d.regs.get .x2 := by rw [hlp3.1]; vreg_norm; exact hsp2
        have ht23 : d3.regs.get .x7 = dst := by rw [hlp3.2.1]; vreg_norm; exact ht22
        have hx263 : d3.regs.get .x26 = BitVec.ofNat 32 retPc := by
          rw [hlp3.2.2.1]; vreg_norm; exact hx262
        exact hret ho3 hmod3 (by vreg_norm; exact hsp3) (by vreg_norm; exact ht23)
          (by vreg_norm; exact hx263) hmem3 hro3 hF3
  refine verifyStep_aluRun (pc := 0x5f2) (n := 2) (pcEnd := 0x5f6)
    (ops := [(0x5f2, .ADD .x26 .x0 .x1), (0x5f4, .ADD .x7 .x0 .x10)]) (by decide) ?_
  refine verifyStep_jal (pc := 0x5f6) (sz := 2) (tgt := 0x586) (rd := .x1) (off := -112)
    (by decide) (by decide) (by decide) (by decide) ?_
  refine eventually_verifyStep_join (add8_spec hdLen hxLen hyLen (retPc :=
    0x5f8) (by decide) (by decide)
    hdAl haAl hbAl hdFit haFit hbFit hnpa hnpb hFRo
    (by vreg_norm) (by vreg_norm; exact ha0) (by vreg_norm; exact ha1) (by vreg_norm; exact ha2)
    hmem ⟨hro, hFd⟩ hxs hys ?_)
  intro d1 out1 c1 ho1 hc1 heq1 hlp1 ha01 hmem1 ⟨hro1, hF1⟩
  refine hfold d1 out1 c1 ho1 hc1 (by rw [heq1]; rfl) (fun _ _ => trivial)
    (by rw [hlp1.1]; vreg_norm) (by rw [hlp1.2.1]; vreg_norm; exact ha0)
    (by rw [hlp1.2.2.1]; vreg_norm; exact hra) ha01 hmem1 hro1 hF1

/-- **`fe_sub` (`0x60e`) Spec:** alias-safe lazy `[0, 2^256)` subtraction mod `p256`
(preserves `a0 = dst`, `sp`, `HasVerifyRodata`, and `F`). -/
theorem fe_sub_spec {d : MachineData 32} {dst a b : BitVec 32} {dstOld xs ys : List (BitVec 32)}
    {retPc : Nat} {R F : Mem 32 → Prop} {post : MachineState 32 → Prop}
    (hdLen : dstOld.length = 8) (hxLen : xs.length = 8) (hyLen : ys.length = 8)
    (hretEven : retPc % 2 = 0) (hretLt : retPc < 2 ^ 32)
    (hdAl : dst.toNat % 4 = 0) (haAl : a.toNat % 4 = 0) (hbAl : b.toNat % 4 = 0)
    (hdLo : 0x0d24 ≤ dst.toNat) (hdHi : dst.toNat + 32 ≤ 0x1000)
    (haFit : a.toNat + 32 ≤ 2 ^ 32) (hbFit : b.toNat + 32 ≤ 2 ^ 32)
    (hnpa : NonPartialOverlap dst a 8) (hnpb : NonPartialOverlap dst b 8)
    (hF : FramePreserved dst 8 F)
    (hra : d.regs.get .x1 = BitVec.ofNat 32 retPc)
    (ha0 : d.regs.get .x10 = dst) (ha1 : d.regs.get .x11 = a) (ha2 : d.regs.get .x12 = b)
    (hmem : d.dmem =⋆ WordsAt dst dstOld ⋆ R) (hro : HasVerifyRodata d.dmem) (hFd : F d.dmem)
    (hxs : MemHasWords d.dmem a xs) (hys : MemHasWords d.dmem b ys)
    (hpost : ∀ (d' : MachineData 32) (out : List (BitVec 32)),
      out.length = 8 →
      evalWords32 out % p256 = fpSub (evalWords32 xs) (evalWords32 ys) →
      d'.regs.get .x2 = d.regs.get .x2 → d'.regs.get .x10 = dst →
      (d'.dmem =⋆ WordsAt dst out ⋆ R) → HasVerifyRodata d'.dmem → F d'.dmem →
      post ⟨d', Int64.ofNat retPc⟩) :
    Eventually verifyStep post ⟨d, Int64.ofNat 0x60e⟩ := by
  have hdFit : dst.toNat + 32 ≤ 2 ^ 32 := by omega
  have hFRo := framePreserved_and (framePreserved_rodata hdLo hdHi) hF
  have hret : ∀ {d1 : MachineData 32} {out : List (BitVec 32)},
      out.length = 8 →
      evalWords32 out % p256 = fpSub (evalWords32 xs) (evalWords32 ys) →
      d1.regs.get .x2 = d.regs.get .x2 → d1.regs.get .x7 = dst →
      d1.regs.get .x26 = BitVec.ofNat 32 retPc →
      (d1.dmem =⋆ WordsAt dst out ⋆ R) → HasVerifyRodata d1.dmem → F d1.dmem →
      Eventually verifyStep post ⟨d1, Int64.ofNat 0x626⟩ := by
    intro d1 out hoLen hmod hsp ht2 hx26 hmem1 hro1 hF1
    refine verifyStep_alu (pc := 0x626) (sz := 2) (op := .ADD .x10 .x0 .x7) (by decide) rfl ?_
    refine verifyStep_jalr0 (pc := 0x628) (sz := 2) (rd := .x0) (rs1 := .x26) (retPc := retPc)
      (by decide) (by vreg_norm; exact hx26) hretEven hretLt ?_
    exact .done _ (hpost _ out hoLen hmod (by vreg_norm; exact hsp) (by vreg_norm; exact ht2)
      hmem1 hro1 hF1)
  have hsubMod : ∀ u : Nat, (u + evalWords32 ys) % p256 = evalWords32 xs % p256 →
      u % p256 = fpSub (evalWords32 xs) (evalWords32 ys) := fun u h => by
    unfold fpSub
    have hp : 0 < p256 := by decide
    have hx : evalWords32 xs % p256 < p256 := Nat.mod_lt _ hp
    have hy : evalWords32 ys % p256 < p256 := Nat.mod_lt _ hp
    have hu : u % p256 < p256 := Nat.mod_lt _ hp
    have h1 : (u % p256 + evalWords32 ys % p256) % p256 = evalWords32 xs % p256 := by
      simpa [Nat.add_mod] using h
    by_cases hlt : u % p256 + evalWords32 ys % p256 < p256
    · rw [Nat.mod_eq_of_lt hlt] at h1
      have h2 : evalWords32 xs % p256 + (p256 - evalWords32 ys % p256) = u % p256 + p256 := by
        omega
      rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hu]
    · have h2 : u % p256 + evalWords32 ys % p256 - p256 = evalWords32 xs % p256 := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h1
        exact h1
      have h3 : evalWords32 xs % p256 + (p256 - evalWords32 ys % p256) = u % p256 := by omega
      rw [h3, Nat.mod_eq_of_lt hu]
  have hnpRo : NonPartialOverlap dst 0x0c84#32 8 :=
    Or.inr (Or.inr (by rw [show (0x0c84#32).toNat = 0x0c84 by decide]; omega))
  have h1pAl : (0x0c84#32).toNat % 4 = 0 := by decide
  have h1pFit : (0x0c84#32).toNat + 32 ≤ 2 ^ 32 := by decide
  have h1pLen : constOnepWords.length = 8 := rfl
  have hdelta : p256 + p256Delta = 2 ^ 256 := p256_add_delta
  refine verifyStep_aluRun (pc := 0x60e) (n := 2) (pcEnd := 0x612)
    (ops := [(0x60e, .ADD .x26 .x0 .x1), (0x610, .ADD .x7 .x0 .x10)]) (by decide) ?_
  refine verifyStep_jal (pc := 0x612) (sz := 2) (tgt := 0x5ac) (rd := .x1) (off := -102)
    (by decide) (by decide) (by decide) (by decide) ?_
  refine eventually_verifyStep_join (sub8_spec hdLen hxLen hyLen (retPc :=
    0x614) (by decide) (by decide)
    hdAl haAl hbAl hdFit haFit hbFit hnpa hnpb hFRo
    (by vreg_norm) (by vreg_norm; exact ha0) (by vreg_norm; exact ha1) (by vreg_norm; exact ha2)
    hmem ⟨hro, hFd⟩ hxs hys ?_)
  intro d1 out1 b1 ho1 hb1 heq1 hlp1 ha01 hmem1 ⟨hro1, hF1⟩
  have hsp1 : d1.regs.get .x2 = d.regs.get .x2 := by rw [hlp1.1]; vreg_norm
  have ht21 : d1.regs.get .x7 = dst := by rw [hlp1.2.1]; vreg_norm; exact ha0
  have hx261 : d1.regs.get .x26 = BitVec.ofNat 32 retPc := by
    rw [hlp1.2.2.1]; vreg_norm; exact hra
  refine verifyStep_beq (pc := 0x614) (sz := 2) (tgt := 0x626) (rs1 := .x10) (rs2 := .x0)
    (off := 18) (by decide) (by decide) (by decide) (by decide) ?_
  rw [ha01, RegFile.get_x0]
  by_cases hb10 : b1 = 0#32
  · rw [ite_eq_left hb10]
    rw [hb10, show (0#32).toNat = 0 by decide, Nat.zero_mul, Nat.add_zero] at heq1
    exact hret ho1 (hsubMod _ (by rw [heq1])) hsp1 ht21 hx261 hmem1 hro1 hF1
  · rw [ite_eq_right hb10]
    have hb11 : b1.toNat = 1 := by
      have hnz : b1.toNat ≠ 0 := fun h => hb10 (BitVec.eq_of_toNat_eq h)
      omega
    rw [hb11, Nat.one_mul] at heq1
    refine verifyStep_aluRun (pc := 0x616) (n := 2) (pcEnd := 0x61a)
      (ops := [(0x616, .ADD .x10 .x0 .x7), (0x618, .ADD .x11 .x0 .x7)]) (by decide) ?_
    refine verifyStep_la (pc := 0x61a) (rd := .x12) (addr := 0x0c84#32) (hi := 0) (lo := 1642)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine verifyStep_jal (pc := 0x622) (sz := 2) (tgt := 0x5ac) (rd := .x1) (off := -118)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine eventually_verifyStep_join (sub8_spec ho1 ho1 h1pLen (retPc :=
      0x624) (by decide) (by decide)
      hdAl hdAl h1pAl hdFit hdFit h1pFit (Or.inl rfl) hnpRo hFRo
      (by vreg_norm) (by vreg_norm; exact ht21) (by vreg_norm; exact ht21) (by vreg_norm)
      hmem1 ⟨hro1, hF1⟩ (memHasWords_of_sep hmem1 (by rw [ho1]; decide))
      (hasVerifyRodata_constOnep hro1) ?_)
    intro d2 out2 b2 ho2 hb2 heq2 hlp2 ha02 hmem2 ⟨hro2, hF2⟩
    refine verifyStep_jal (pc := 0x624) (sz := 2) (tgt := 0x614) (rd := .x0) (off := -16)
      (by decide) (by decide) (by decide) (by decide) ?_
    have hsp2 : d2.regs.get .x2 = d.regs.get .x2 := by rw [hlp2.1]; vreg_norm; exact hsp1
    have ht22 : d2.regs.get .x7 = dst := by rw [hlp2.2.1]; vreg_norm; exact ht21
    have hx262 : d2.regs.get .x26 = BitVec.ofNat 32 retPc := by
      rw [hlp2.2.2.1]; vreg_norm; exact hx261
    rw [evalWords32_constOnep] at heq2
    refine verifyStep_beq (pc := 0x614) (sz := 2) (tgt := 0x626) (rs1 := .x10) (rs2 := .x0)
      (off := 18) (by decide) (by decide) (by decide) (by decide) ?_
    vreg_norm
    rw [ha02]
    by_cases hb20 : b2 = 0#32
    · rw [ite_eq_left hb20]
      rw [hb20, show (0#32).toNat = 0 by decide, Nat.zero_mul, Nat.add_zero] at heq2
      have hcong : (evalWords32 out2 + evalWords32 ys) % p256 = evalWords32 xs % p256 := by
        have hsum : evalWords32 out2 + evalWords32 ys = evalWords32 xs + p256 := by omega
        rw [hsum, Nat.add_mod_right]
      exact hret ho2 (hsubMod _ hcong) (by vreg_norm; exact hsp2) (by vreg_norm; exact ht22)
        (by vreg_norm; exact hx262) hmem2 hro2 hF2
    · rw [ite_eq_right hb20]
      have hb21 : b2.toNat = 1 := by
        have hnz : b2.toNat ≠ 0 := fun h => hb20 (BitVec.eq_of_toNat_eq h)
        omega
      rw [hb21, Nat.one_mul] at heq2
      have ho2Ge : p256Delta ≤ evalWords32 out2 := by
        have hdp : p256Delta < p256 := by decide
        omega
      refine verifyStep_aluRun (pc := 0x616) (n := 2) (pcEnd := 0x61a)
        (ops := [(0x616, .ADD .x10 .x0 .x7), (0x618, .ADD .x11 .x0 .x7)]) (by decide) ?_
      refine verifyStep_la (pc := 0x61a) (rd := .x12) (addr := 0x0c84#32) (hi := 0) (lo := 1642)
        (by decide) (by decide) (by decide) (by decide) ?_
      refine verifyStep_jal (pc := 0x622) (sz := 2) (tgt := 0x5ac) (rd := .x1) (off := -118)
        (by decide) (by decide) (by decide) (by decide) ?_
      refine eventually_verifyStep_join (sub8_spec ho2 ho2 h1pLen (retPc :=
        0x624) (by decide) (by decide)
        hdAl hdAl h1pAl hdFit hdFit h1pFit (Or.inl rfl) hnpRo hFRo
        (by vreg_norm) (by vreg_norm; exact ht22) (by vreg_norm; exact ht22) (by vreg_norm)
        hmem2 ⟨hro2, hF2⟩ (memHasWords_of_sep hmem2 (by rw [ho2]; decide))
        (hasVerifyRodata_constOnep hro2) ?_)
      intro d3 out3 b3 ho3 hb3 heq3 hlp3 ha03 hmem3 ⟨hro3, hF3⟩
      refine verifyStep_jal (pc := 0x624) (sz := 2) (tgt := 0x614) (rd := .x0) (off := -16)
        (by decide) (by decide) (by decide) (by decide) ?_
      rw [evalWords32_constOnep] at heq3
      have ho3Lt : evalWords32 out3 < 2 ^ 256 := evalWords32_8_lt ho3
      have hb30 : b3 = 0#32 := BitVec.eq_of_toNat_eq (by
        rw [show (0#32).toNat = 0 by decide]; omega)
      have hb3n : b3.toNat = 0 := by rw [hb30]; decide
      rw [hb3n, Nat.zero_mul, Nat.add_zero] at heq3
      have hcong : (evalWords32 out3 + evalWords32 ys) % p256 = evalWords32 xs % p256 := by
        have hsum : evalWords32 out3 + evalWords32 ys = evalWords32 xs + 2 * p256 := by omega
        rw [hsum, Nat.add_mul_mod_self_right]
      refine verifyStep_beq (pc := 0x614) (sz := 2) (tgt := 0x626) (rs1 := .x10) (rs2 := .x0)
        (off := 18) (by decide) (by decide) (by decide) (by decide) ?_
      vreg_norm
      rw [ha03, hb30, ite_eq_left rfl]
      have hsp3 : d3.regs.get .x2 = d.regs.get .x2 := by rw [hlp3.1]; vreg_norm; exact hsp2
      have ht23 : d3.regs.get .x7 = dst := by rw [hlp3.2.1]; vreg_norm; exact ht22
      have hx263 : d3.regs.get .x26 = BitVec.ofNat 32 retPc := by
        rw [hlp3.2.2.1]; vreg_norm; exact hx262
      exact hret ho3 (hsubMod _ hcong) (by vreg_norm; exact hsp3) (by vreg_norm; exact ht23)
        (by vreg_norm; exact hx263) hmem3 hro3 hF3

/-- **`fe_halve` (`0x62a`) Spec:** alias-safe lazy `[0, 2^256)` halving mod `p256`:
`(2 * evalWords32 out) % p256 = evalWords32 xs % p256`. -/
theorem fe_halve_spec {d : MachineData 32} {dst src : BitVec 32} {dstOld xs : List (BitVec 32)}
    {retPc : Nat} {R F : Mem 32 → Prop} {post : MachineState 32 → Prop}
    (hdLen : dstOld.length = 8) (hxLen : xs.length = 8)
    (hretEven : retPc % 2 = 0) (hretLt : retPc < 2 ^ 32)
    (hdAl : dst.toNat % 4 = 0) (hsAl : src.toNat % 4 = 0)
    (hdLo : 0x0d24 ≤ dst.toNat) (hdHi : dst.toNat + 32 ≤ 0x1000)
    (hsFit : src.toNat + 32 ≤ 2 ^ 32) (hnp : NonPartialOverlap dst src 8)
    (hF : FramePreserved dst 8 F)
    (hra : d.regs.get .x1 = BitVec.ofNat 32 retPc)
    (ha0 : d.regs.get .x10 = dst) (ha1 : d.regs.get .x11 = src)
    (hmem : d.dmem =⋆ WordsAt dst dstOld ⋆ R) (hro : HasVerifyRodata d.dmem) (hFd : F d.dmem)
    (hxs : MemHasWords d.dmem src xs)
    (hpost : ∀ (d' : MachineData 32) (out : List (BitVec 32)),
      out.length = 8 →
      (2 * evalWords32 out) % p256 = evalWords32 xs % p256 →
      d'.regs.get .x2 = d.regs.get .x2 → d'.regs.get .x10 = dst →
      (d'.dmem =⋆ WordsAt dst out ⋆ R) → HasVerifyRodata d'.dmem → F d'.dmem →
      post ⟨d', Int64.ofNat retPc⟩) :
    Eventually verifyStep post ⟨d, Int64.ofNat 0x62a⟩ := by
  have hdFit : dst.toNat + 32 ≤ 2 ^ 32 := by omega
  have hFRo := framePreserved_and (framePreserved_rodata hdLo hdHi) hF
  refine verifyStep_aluRun (pc := 0x62a) (n := 4) (pcEnd := 0x632)
    (ops := [(0x62a, .ADDI .x0 .x0 (.int64 0)), (0x62c, .ADD .x26 .x0 .x1),
      (0x62e, .ADD .x7 .x0 .x10), (0x630, .ADDI .x12 .x0 (.int64 8))]) (by decide) ?_
  refine verifyStep_jal (pc := 0x632) (sz := 2) (tgt := 0x504) (rd := .x1) (off := -302)
    (by decide) (by decide) (by decide) (by decide) ?_
  refine eventually_verifyStep_join (copy_w_spec (n := 8) (retPc :=
    0x634) (by decide) hdLen hxLen (by decide) (by decide)
    hdAl hsAl hdFit hsFit hnp hFRo (by vreg_norm) (by vreg_norm; exact ha0)
    (by vreg_norm; exact ha1) (by vreg_norm; exact bv32_pos8) hmem hxs ⟨hro, hFd⟩ ?_)
  intro d1 hlp1 hmem1 ⟨hro1, hF1⟩
  have hsp1 : d1.regs.get .x2 = d.regs.get .x2 := by rw [hlp1.1]; vreg_norm
  have ht21 : d1.regs.get .x7 = dst := by rw [hlp1.2.1]; vreg_norm; exact ha0
  have hx261 : d1.regs.get .x26 = BitVec.ofNat 32 retPc := by
    rw [hlp1.2.2.1]; vreg_norm; exact hra
  have hx0Has : MemHasU32 d1.dmem dst (xs[0]'(by omega)) := by
    simpa using memHasWords_idx (memHasWords_of_sep hmem1 (by rw [hxLen]; decide))
      (by rw [hxLen]; decide) (i := 0) (by omega)
  refine verifyStep_lw (pc := 0x634) (sz := 4) (rd := .x13) (rs1 := .x7) (off := 0)
    (v := xs[0]'(by omega)) (by decide) (by rw [ht21, bv32_add_zero_i64]; exact hx0Has)
    (by rw [ht21, bv32_add_zero_i64]; exact isAligned_w32_of_mod hdAl) ?_
  refine verifyStep_aluRun (pc := 0x638) (n := 2) (pcEnd := 0x63c)
    (ops := [(0x638, .ANDI .x13 .x13 (.int64 1)), (0x63a, .ADDI .x11 .x0 (.int64 0))])
    (by decide) ?_
  refine verifyStep_beq (pc := 0x63c) (sz := 2) (tgt := 0x64e) (rs1 := .x13) (rs2 := .x0)
    (off := 18) (by decide) (by decide) (by decide) (by decide) ?_
  vreg_norm
  have hpar : (xs[0]'(by omega) &&& (1 : Int64).toBitVec.setWidth 32).toNat =
      evalWords32 xs % 2 := by
    rw [bv32_pos1, BitVec.toNat_and, show (1#32).toNat = 1 by decide, Nat.and_one_is_mod]
    cases xs with
    | nil => simp at hxLen
    | cons x0 tl =>
      simp only [List.getElem_cons_zero]
      rw [evalWords32_cons]
      omega
  have hfinish : ∀ {d2 : MachineData 32} {ys2 : List (BitVec 32)} {cin2 : BitVec 32},
      ys2.length = 8 → cin2.toNat ≤ 1 →
      (evalWords32 ys2 + cin2.toNat * 2 ^ 256) % 2 = 0 →
      (evalWords32 ys2 + cin2.toNat * 2 ^ 256) % p256 = evalWords32 xs % p256 →
      d2.regs.get .x2 = d.regs.get .x2 → d2.regs.get .x7 = dst →
      d2.regs.get .x26 = BitVec.ofNat 32 retPc → d2.regs.get .x11 = cin2 →
      (d2.dmem =⋆ WordsAt dst ys2 ⋆ R) → HasVerifyRodata d2.dmem → F d2.dmem →
      Eventually verifyStep post ⟨d2, Int64.ofNat 0x64e⟩ := by
    intro d2 ys2 cin2 hy2Len hcin2 heven2 hcong2 hsp2 ht22 hx262 ha12 hmem2 hro2 hF2
    refine verifyStep_alu (pc := 0x64e) (sz := 2) (op := .ADD .x10 .x0 .x7) (by decide) rfl ?_
    refine verifyStep_jal (pc := 0x650) (sz := 2) (tgt := 0x5d4) (rd := .x1) (off := -124)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine eventually_verifyStep_join (shr1_8_spec hy2Len hcin2 (retPc :=
      0x652) (by decide) (by decide) hdAl hdFit hFRo
      (by vreg_norm) (by vreg_norm; exact ht22) (by vreg_norm; exact ha12) hmem2 ⟨hro2, hF2⟩ ?_)
    intro d3 out3 cout3 ho3 hcout3 heq3 hlp3 _ _ hmem3 ⟨hro3, hF3⟩
    have hc30 : cout3.toNat = 0 := by omega
    rw [hc30, Nat.add_zero] at heq3
    refine verifyStep_alu (pc := 0x652) (sz := 2) (op := .ADD .x10 .x0 .x7) (by decide) rfl ?_
    refine verifyStep_jalr0 (pc := 0x654) (sz := 2) (rd := .x0) (rs1 := .x26) (retPc := retPc)
      (by decide) (by vreg_norm; rw [hlp3.2.2.1]; vreg_norm; exact hx262) hretEven hretLt ?_
    exact .done _ (hpost _ out3 ho3 (by rw [heq3, hcong2])
      (by vreg_norm; rw [hlp3.1]; vreg_norm; exact hsp2)
      (by vreg_norm; rw [hlp3.2.1]; vreg_norm; exact ht22) hmem3 hro3 hF3)
  by_cases hodd : xs[0]'(by omega) &&& (1 : Int64).toBitVec.setWidth 32 = 0#32
  · rw [ite_eq_left hodd]
    have hev : evalWords32 xs % 2 = 0 := by
      rw [← hpar, hodd]; decide
    exact hfinish (cin2 := 0#32) hxLen (by decide)
      (by rw [show (0#32).toNat = 0 by decide, Nat.zero_mul, Nat.add_zero]; exact hev)
      (by rw [show (0#32).toNat = 0 by decide, Nat.zero_mul, Nat.add_zero])
      (by vreg_norm; exact hsp1) (by vreg_norm; exact ht21) (by vreg_norm; exact hx261)
      (by vreg_norm; exact bv32_pos0) hmem1 hro1 hF1
  · rw [ite_eq_right hodd]
    have hpar1 : evalWords32 xs % 2 = 1 := by
      have hnz : (xs[0]'(by omega) &&& (1 : Int64).toBitVec.setWidth 32).toNat ≠ 0 :=
        fun h => hodd (BitVec.eq_of_toNat_eq h)
      omega
    have hnpP : NonPartialOverlap dst 0x0c24#32 8 :=
      Or.inr (Or.inr (by rw [show (0x0c24#32).toNat = 0x0c24 by decide]; omega))
    refine verifyStep_aluRun (pc := 0x63e) (n := 2) (pcEnd := 0x642)
      (ops := [(0x63e, .ADD .x10 .x0 .x7), (0x640, .ADD .x11 .x0 .x7)]) (by decide) ?_
    refine verifyStep_la (pc := 0x642) (rd := .x12) (addr := 0x0c24#32) (hi := 0) (lo := 1506)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine verifyStep_jal (pc := 0x64a) (sz := 2) (tgt := 0x586) (rd := .x1) (off := -196)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine eventually_verifyStep_join (add8_spec hxLen hxLen
      (by decide : constPWords.length = 8) (retPc := 0x64c)
      (by decide) (by decide) hdAl hdAl (by decide) hdFit hdFit (by decide)
      (Or.inl rfl) hnpP hFRo (by vreg_norm) (by vreg_norm; exact ht21)
      (by vreg_norm; exact ht21) (by vreg_norm) hmem1 ⟨hro1, hF1⟩
      (memHasWords_of_sep hmem1 (by rw [hxLen]; decide)) (hasVerifyRodata_constP hro1) ?_)
    intro d2 out2 c2 ho2 hc2 heq2 hlp2 ha02 hmem2 ⟨hro2, hF2⟩
    rw [evalWords32_constP] at heq2
    refine verifyStep_alu (pc := 0x64c) (sz := 2) (op := .ADD .x11 .x0 .x10) (by decide) rfl ?_
    exact hfinish (cin2 := c2) ho2 hc2
      (by rw [heq2, Nat.add_mod, hpar1, show p256 % 2 = 1 by decide])
      (by rw [heq2, Nat.add_mod_right])
      (by vreg_norm; rw [hlp2.1]; vreg_norm; exact hsp1)
      (by vreg_norm; rw [hlp2.2.1]; vreg_norm; exact ht21)
      (by vreg_norm; rw [hlp2.2.2.1]; vreg_norm; exact hx261)
      (by vreg_norm; exact ha02) hmem2 hro2 hF2

/-- **`fe_freeze` (`0x656`) Spec:** in-place canonical reduction `[0, 2^256) → [0, p256)`
(preserves `a0 = dst`, `sp`, `HasVerifyRodata`, and `F`). -/
theorem fe_freeze_spec {d : MachineData 32} {dst : BitVec 32} {xs : List (BitVec 32)}
    {retPc : Nat} {R F : Mem 32 → Prop} {post : MachineState 32 → Prop}
    (hxLen : xs.length = 8) (hretEven : retPc % 2 = 0) (hretLt : retPc < 2 ^ 32)
    (hdAl : dst.toNat % 4 = 0) (hdLo : 0x0d24 ≤ dst.toNat) (hdHi : dst.toNat + 32 ≤ 0x1000)
    (hF : FramePreserved dst 8 F)
    (hra : d.regs.get .x1 = BitVec.ofNat 32 retPc) (ha0 : d.regs.get .x10 = dst)
    (hmem : d.dmem =⋆ WordsAt dst xs ⋆ R) (hro : HasVerifyRodata d.dmem) (hFd : F d.dmem)
    (hpost : ∀ (d' : MachineData 32) (out : List (BitVec 32)),
      out.length = 8 → evalWords32 out = evalWords32 xs % p256 →
      d'.regs.get .x2 = d.regs.get .x2 → d'.regs.get .x10 = dst →
      (d'.dmem =⋆ WordsAt dst out ⋆ R) → HasVerifyRodata d'.dmem → F d'.dmem →
      post ⟨d', Int64.ofNat retPc⟩) :
    Eventually verifyStep post ⟨d, Int64.ofNat 0x656⟩ := by
  have hdFit : dst.toNat + 32 ≤ 2 ^ 32 := by omega
  have hFRo := framePreserved_and (framePreserved_rodata hdLo hdHi) hF
  refine verifyStep_aluRun (pc := 0x656) (n := 2) (pcEnd := 0x65a)
    (ops := [(0x656, .ADD .x26 .x0 .x1), (0x658, .ADD .x7 .x0 .x10)]) (by decide) ?_
  refine verifyStep_la (pc := 0x65a) (rd := .x11) (addr := 0x0c24#32) (hi := 0) (lo := 1482)
    (by decide) (by decide) (by decide) (by decide) ?_
  refine verifyStep_jal (pc := 0x662) (sz := 2) (tgt := 0x564) (rd := .x1) (off := -254)
    (by decide) (by decide) (by decide) (by decide) ?_
  refine eventually_verifyStep_join (lt8_spec hxLen (by decide : constPWords.length = 8) (retPc :=
    0x664)
    (by decide) (by decide) hdAl (by decide) hdFit (by decide) (by vreg_norm)
    (by vreg_norm; exact ha0) (by vreg_norm)
    (memHasWords_of_sep hmem (by rw [hxLen]; decide)) (hasVerifyRodata_constP hro) ?_)
  intro d1 hdm1 hlp1 ha01
  rw [evalWords32_constP] at ha01
  have hsp1 : d1.regs.get .x2 = d.regs.get .x2 := by rw [hlp1.1]; vreg_norm
  have ht21 : d1.regs.get .x7 = dst := by rw [hlp1.2.1]; vreg_norm; exact ha0
  have hx261 : d1.regs.get .x26 = BitVec.ofNat 32 retPc := by
    rw [hlp1.2.2.1]; vreg_norm; exact hra
  refine verifyStep_bne (pc := 0x664) (sz := 2) (tgt := 0x674) (rs1 := .x10) (rs2 := .x0)
    (off := 16) (by decide) (by decide) (by decide) (by decide) ?_
  rw [ha01, RegFile.get_x0]
  by_cases hlt : evalWords32 xs < p256
  · rw [ite_eq_left hlt, ite_eq_left (by decide : 1#32 ≠ 0#32)]
    refine verifyStep_alu (pc := 0x674) (sz := 2) (op := .ADD .x10 .x0 .x7) (by decide) rfl ?_
    refine verifyStep_jalr0 (pc := 0x676) (sz := 2) (rd := .x0) (rs1 := .x26) (retPc := retPc)
      (by decide) (by vreg_norm; exact hx261) hretEven hretLt ?_
    exact .done _ (hpost _ xs hxLen (Nat.mod_eq_of_lt hlt).symm
      (by vreg_norm; exact hsp1) (by vreg_norm; exact ht21)
      (hdm1.symm ▸ hmem) (hdm1.symm ▸ hro) (hdm1.symm ▸ hFd))
  · rw [ite_eq_right hlt, ite_eq_right (fun h => h rfl)]
    have hnpP : NonPartialOverlap dst 0x0c24#32 8 :=
      Or.inr (Or.inr (by rw [show (0x0c24#32).toNat = 0x0c24 by decide]; omega))
    refine verifyStep_aluRun (pc := 0x666) (n := 2) (pcEnd := 0x66a)
      (ops := [(0x666, .ADD .x10 .x0 .x7), (0x668, .ADD .x11 .x0 .x7)]) (by decide) ?_
    refine verifyStep_la (pc := 0x66a) (rd := .x12) (addr := 0x0c24#32) (hi := 0) (lo := 1466)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine verifyStep_jal (pc := 0x672) (sz := 2) (tgt := 0x5ac) (rd := .x1) (off := -198)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine eventually_verifyStep_join (sub8_spec hxLen hxLen
      (by decide : constPWords.length = 8) (retPc := 0x674)
      (by decide) (by decide) hdAl hdAl (by decide) hdFit hdFit (by decide)
      (Or.inl rfl) hnpP hFRo (by vreg_norm) (by vreg_norm; exact ht21)
      (by vreg_norm; exact ht21) (by vreg_norm) (hdm1.symm ▸ hmem)
      ⟨hdm1.symm ▸ hro, hdm1.symm ▸ hFd⟩
      (memHasWords_of_sep (hdm1.symm ▸ hmem) (by rw [hxLen]; decide))
      (hasVerifyRodata_constP (hdm1.symm ▸ hro)) ?_)
    intro d2 out2 b2 ho2 hb2 heq2 hlp2 _ hmem2 ⟨hro2, hF2⟩
    rw [evalWords32_constP] at heq2
    have hxsLt : evalWords32 xs < 2 ^ 256 := evalWords32_8_lt hxLen
    have ho2Lt : evalWords32 out2 < 2 ^ 256 := evalWords32_8_lt ho2
    have h2p : 2 ^ 256 < 2 * p256 := by decide
    have hb20 : b2.toNat = 0 := by omega
    rw [hb20, Nat.zero_mul, Nat.add_zero] at heq2
    have hmodEq : evalWords32 out2 = evalWords32 xs % p256 := by
      have hlt2 : evalWords32 out2 < p256 := by omega
      rw [← heq2, Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
    refine verifyStep_alu (pc := 0x674) (sz := 2) (op := .ADD .x10 .x0 .x7) (by decide) rfl ?_
    refine verifyStep_jalr0 (pc := 0x676) (sz := 2) (rd := .x0) (rs1 := .x26) (retPc := retPc)
      (by decide) (by vreg_norm; rw [hlp2.2.2.1]; vreg_norm; exact hx261) hretEven hretLt ?_
    exact .done _ (hpost _ out2 ho2 hmodEq
      (by vreg_norm; rw [hlp2.1]; vreg_norm; exact hsp1)
      (by vreg_norm; rw [hlp2.2.1]; vreg_norm; exact ht21) hmem2 hro2 hF2)

/-! ## 2. Scalar Range & Joye-Yen NAF Helpers (`chk_1_lt_n`, `make_x3`, `get_naf_bit`) -/

/-- **`chk_1_lt_n` (`0x8ba`) Spec:** returns `1#32` iff `1 ≤ evalWords32 xs < n256` (read-only). -/
theorem chk_1_lt_n_spec {d : MachineData 32} {base : BitVec 32} {xs : List (BitVec 32)}
    {retPc : Nat} {post : MachineState 32 → Prop}
    (hxLen : xs.length = 8) (hretEven : retPc % 2 = 0) (hretLt : retPc < 2 ^ 32)
    (hal : base.toNat % 4 = 0) (hfit : base.toNat + 32 ≤ 2 ^ 32)
    (hra : d.regs.get .x1 = BitVec.ofNat 32 retPc) (ha0 : d.regs.get .x10 = base)
    (hxs : MemHasWords d.dmem base xs) (hro : HasVerifyRodata d.dmem)
    (hpost : ∀ d' : MachineData 32, d'.dmem = d.dmem →
      d'.regs.get .x2 = d.regs.get .x2 →
      d'.regs.get .x10 = (if 1 ≤ evalWords32 xs ∧ evalWords32 xs < n256 then 1#32 else 0#32) →
      post ⟨d', Int64.ofNat retPc⟩) :
    Eventually verifyStep post ⟨d, Int64.ofNat 0x8ba⟩ := by
  refine verifyStep_aluRun (pc := 0x8ba) (n := 2) (pcEnd := 0x8be)
    (ops := [(0x8ba, .ADD .x26 .x0 .x1), (0x8bc, .ADD .x7 .x0 .x10)]) (by decide) ?_
  refine verifyStep_jal (pc := 0x8be) (sz := 2) (tgt := 0x51e) (rd := .x1) (off := -928)
    (by decide) (by decide) (by decide) (by decide) ?_
  refine eventually_verifyStep_join (is_zero8_spec hxLen (retPc :=
    0x8c0) (by decide) (by decide) hal hfit
    (by vreg_norm) (by vreg_norm; exact ha0) hxs ?_)
  intro d1 hdm1 hlp1 ha01
  have hsp1 : d1.regs.get .x2 = d.regs.get .x2 := by rw [hlp1.1]; vreg_norm
  have ht21 : d1.regs.get .x7 = base := by rw [hlp1.2.1]; vreg_norm; exact ha0
  have hx261 : d1.regs.get .x26 = BitVec.ofNat 32 retPc := by
    rw [hlp1.2.2.1]; vreg_norm; exact hra
  refine verifyStep_bne (pc := 0x8c0) (sz := 2) (tgt := 0x8d0) (rs1 := .x10) (rs2 := .x0)
    (off := 16) (by decide) (by decide) (by decide) (by decide) ?_
  rw [ha01, RegFile.get_x0]
  by_cases hz : evalWords32 xs = 0
  · rw [ite_eq_left hz, ite_eq_left (by decide : 1#32 ≠ 0#32)]
    refine verifyStep_alu (pc := 0x8d0) (sz := 2) (op := .ADDI .x10 .x0 (.int64 0))
      (by decide) rfl ?_
    refine verifyStep_jalr0 (pc := 0x8d2) (sz := 2) (rd := .x0) (rs1 := .x26) (retPc := retPc)
      (by decide) (by vreg_norm; exact hx261) hretEven hretLt ?_
    exact .done _ (hpost _ hdm1 (by vreg_norm; exact hsp1)
      (by vreg_norm; rw [ite_eq_right (by omega), bv32_pos0]))
  · rw [ite_eq_right hz, ite_eq_right (fun h => h rfl)]
    refine verifyStep_alu (pc := 0x8c2) (sz := 2) (op := .ADD .x10 .x0 .x7) (by decide) rfl ?_
    refine verifyStep_la (pc := 0x8c4) (rd := .x11) (addr := 0x0c44#32) (hi := 0) (lo := 896)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine verifyStep_jal (pc := 0x8cc) (sz := 2) (tgt := 0x564) (rd := .x1) (off := -872)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine eventually_verifyStep_join (lt8_spec hxLen
      (by decide : constNWords.length = 8) (retPc := 0x8ce)
      (by decide) (by decide) hal (by decide) hfit (by decide) (by vreg_norm)
      (by vreg_norm; exact ht21) (by vreg_norm) (hdm1.symm ▸ hxs)
      (hasVerifyRodata_constN (hdm1.symm ▸ hro)) ?_)
    intro d2 hdm2 hlp2 ha02
    rw [evalWords32_constN] at ha02
    refine verifyStep_jalr0 (pc := 0x8ce) (sz := 2) (rd := .x0) (rs1 := .x26) (retPc := retPc)
      (by decide) (by rw [hlp2.2.2.1]; vreg_norm; exact hx261) hretEven hretLt ?_
    refine .done _ (hpost _ (hdm2.trans hdm1) (by vreg_norm; rw [hlp2.1]; vreg_norm; exact hsp1) ?_)
    vreg_norm
    rw [ha02]
    by_cases hlt : evalWords32 xs < n256
    · rw [ite_eq_left hlt, ite_eq_left (by omega)]
    · rw [ite_eq_right hlt, ite_eq_right (by omega)]

/-- **`make_x3` (`0x854`) Spec:** computes the 9-word value `u + u /
  2` at `dst` using 16 B stack. -/
theorem make_x3_spec {d : MachineData 32} {dst src sp : BitVec 32}
    {dstOld uWs stkOld : List (BitVec 32)} {retPc : Nat} {R F : Mem 32 → Prop}
    {post : MachineState 32 → Prop}
    (hdLen : dstOld.length = 9) (huLen : uWs.length = 8) (hstkLen : stkOld.length = 4)
    (hretEven : retPc % 2 = 0) (hretLt : retPc < 2 ^ 32)
    (hdAl : dst.toNat % 4 = 0) (hsAl : src.toNat % 4 = 0) (hspAl : sp.toNat % 4 = 0)
    (hspLo : 16 ≤ sp.toNat) (hdFit : dst.toNat + 36 ≤ 2 ^ 32) (hsFit : src.toNat + 32 ≤ 2 ^ 32)
    (hdDisjS : dst.toNat + 36 ≤ src.toNat ∨ src.toNat + 32 ≤ dst.toNat)
    (hstkDisjS : sp.toNat ≤ src.toNat ∨ src.toNat + 32 ≤ sp.toNat - 16)
    (hFdst : FramePreserved dst 9 F)
    (hFstk : FramePreserved (sp - 16#32) 4 F)
    (hra : d.regs.get .x1 = BitVec.ofNat 32 retPc) (hsp : d.regs.get .x2 = sp)
    (ha0 : d.regs.get .x10 = dst) (ha1 : d.regs.get .x11 = src)
    (hmem : d.dmem =⋆ WordsAt (sp - 16#32) stkOld ⋆ (WordsAt dst dstOld ⋆ R))
    (hu : MemHasWords d.dmem src uWs) (hFd : F d.dmem)
    (hpost : ∀ (d' : MachineData 32) (stk' out : List (BitVec 32)),
      stk'.length = 4 → out.length = 9 →
      evalWords32 out = evalWords32 uWs + evalWords32 uWs / 2 →
      d'.regs.get .x2 = sp →
      (d'.dmem =⋆ WordsAt (sp - 16#32) stk' ⋆ (WordsAt dst out ⋆ R)) → F d'.dmem →
      post ⟨d', Int64.ofNat retPc⟩) :
    Eventually verifyStep post ⟨d, Int64.ofNat 0x854⟩ := by
  have hspSub : sp + (-16 : Int64).toBitVec.setWidth 32 = sp - 16#32 := by
    rw [show (-16 : Int64).toBitVec.setWidth 32 = 0xfffffff0#32 by decide]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_sub, show (0xfffffff0#32).toNat = 2 ^ 32 - 16 by decide,
      show (16#32).toNat = 16 by decide]
    have := sp.isLt; omega
  have hspSubNat : (sp - 16#32).toNat = sp.toNat - 16 := by
    rw [BitVec.toNat_sub, show (16#32).toNat = 16 by decide]
    have := sp.isLt; omega
  have hspSubAl : (sp - 16#32).toNat % 4 = 0 := by rw [hspSubNat]; omega
  have hspSubFit : (sp - 16#32).toNat + 16 ≤ 2 ^ 32 := by have := sp.isLt; omega
  have hspRestore : sp - 16#32 + (16 : Int64).toBitVec.setWidth 32 = sp := by
    rw [show (16 : Int64).toBitVec.setWidth 32 = 16#32 by decide]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, hspSubNat, show (16#32).toNat = 16 by decide]
    have := sp.isLt; omega
  have hFstk1 : ∀ dm i v, F dm → i < 4 → F (Mem.storeInt dm (sp - 16#32 + BitVec.ofNat 32 (4 *
    i)) 4 v) := by
    intro dm i v hfd hi
    have ha : (sp - 16#32 + BitVec.ofNat 32 (4 * i)).toNat = (sp - 16#32).toNat + 4 * i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
    exact hFstk dm _ v hfd (by rw [ha]; omega) (by rw [ha]; omega)
  have hUstk : ∀ dm i v, MemHasWords dm src uWs → i < 4 →
      MemHasWords (Mem.storeInt dm (sp - 16#32 + BitVec.ofNat 32 (4 * i)) 4 v) src uWs := by
    intro dm i v hmu hi
    have ha : (sp - 16#32 + BitVec.ofNat 32 (4 * i)).toNat = sp.toNat - 16 + 4 * i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, hspSubNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by have := sp.isLt; omega)]
    exact storeInt_preserves_hasWords hmu (by rw [ha]; have := sp.isLt; omega)
      (by rw [huLen]; exact hsFit) (by rw [ha, huLen]; rcases hstkDisjS with h | h
                                       · exact Or.inl (by omega)
                                       · exact Or.inr (by omega))
  refine verifyStep_alu (pc := 0x854) (sz := 2) (op := .ADDI .x2 .x2 (.int64 (-16)))
    (by decide) rfl ?_
  refine verifyStep_sw_wordsAt (pc := 0x856) (sz := 2) (rs2 := .x1) (rs1 := .x2) (off := 0)
    (base := sp - 16#32) (ws := stkOld) (R := WordsAt dst dstOld ⋆ R) (i := 0) (by decide) hmem
    (by rw [hstkLen]; decide) (by rw [hstkLen]; decide)
    (by vreg_norm; rw [hsp, hspSub, bv32_add_zero_i64, show BitVec.ofNat 32 (4 * 0) = 0#32 from rfl,
          BitVec.add_zero]) (aligned_base_idx hspSubAl (by omega)) ?_
  intro dm1 hdm1 hmem1
  refine verifyStep_sw_wordsAt (pc := 0x858) (sz := 2) (rs2 := .x10) (rs1 := .x2) (off := 4)
    (base := sp - 16#32) (ws := stkOld.set 0 _) (R := WordsAt dst dstOld ⋆ R) (i := 1)
    (by decide) hmem1 (by rw [List.length_set, hstkLen]; decide)
    (by rw [List.length_set, hstkLen]; decide)
    (by vreg_norm; rw [hsp, hspSub, bv32_pos4]) (aligned_base_idx hspSubAl (by omega)) ?_
  intro dm2 hdm2 hmem2
  refine verifyStep_sw_wordsAt (pc := 0x85a) (sz := 2) (rs2 := .x11) (rs1 := .x2) (off := 8)
    (base := sp - 16#32) (ws := (stkOld.set 0 _).set 1 _) (R := WordsAt dst dstOld ⋆ R) (i := 2)
    (by decide) hmem2 (by simp [hstkLen]) (by simp [hstkLen])
    (by vreg_norm; rw [hsp, hspSub, show (8 : Int64).toBitVec.setWidth 32 = 8#32 by decide])
    (aligned_base_idx hspSubAl (by omega)) ?_
  intro dm3 hdm3 hmem3
  let stk1 := ((stkOld.set 0 (BitVec.ofNat 32 retPc)).set 1 dst).set 2 src
  have hstk1Eq : (((stkOld.set 0 ((execAluOp 0x854 d.regs (.ADDI .x2 .x2 (.int64 (-16)))).get
    .x1)).set 1
      ((execAluOp 0x854 d.regs (.ADDI .x2 .x2 (.int64 (-16)))).get .x10)).set 2
      ((execAluOp 0x854 d.regs (.ADDI .x2 .x2 (.int64 (-16)))).get .x11)) = stk1 := by
    vreg_norm; rw [hra, ha0, ha1]
  rw [hstk1Eq] at hmem3
  have hstk1Len : stk1.length = 4 := by simp [stk1, hstkLen]
  have hF3 : F dm3 := by
    rw [hdm3, hdm2, hdm1]
    exact hFstk1 _ 2 _ (hFstk1 _ 1 _ (hFstk1 _ 0 _ hFd (by decide)) (by decide)) (by decide)
  have hu3 : MemHasWords dm3 src uWs := by
    rw [hdm3, hdm2, hdm1]
    exact hUstk _ 2 _ (hUstk _ 1 _ (hUstk _ 0 _ hu (by decide)) (by decide)) (by decide)
  have hdstSplit : WordsAt dst dstOld =
      WordsAt dst (dstOld.take 8) ⋆ WordsAt (dst + 32#32) (dstOld.drop 8) := by
    have h1 := WordsAt_append dst (dstOld.take 8) (dstOld.drop 8)
      (by simp [List.length_take_of_le (by omega : 8 ≤ dstOld.length), List.length_drop, hdLen])
    rw [List.take_append_drop, List.length_take_of_le (by omega : 8 ≤ dstOld.length)] at h1
    exact h1
  have hmem3' : dm3 =⋆ WordsAt dst (dstOld.take 8) ⋆
      (WordsAt (sp - 16#32) stk1 ⋆ (WordsAt (dst + 32#32) (dstOld.drop 8) ⋆ R)) := by
    rw [hdstSplit] at hmem3
    have hre : WordsAt (sp - 16#32) stk1 ⋆ ((WordsAt dst (dstOld.take 8) ⋆
          WordsAt (dst + 32#32) (dstOld.drop 8)) ⋆ R) =
        WordsAt dst (dstOld.take 8) ⋆
          (WordsAt (sp - 16#32) stk1 ⋆ (WordsAt (dst + 32#32) (dstOld.drop 8) ⋆ R)) := by
      simp only [Std.ExtHashMap.sep_assoc]; rw [Std.ExtHashMap.sep_comm_l]
    exact hre ▸ hmem3
  have hFdst8 : FramePreserved dst 8 F := fun dm a v hfd h1 h2 => hFdst dm a v hfd h1 (by omega)
  have hUdst8 : FramePreserved dst 8 (fun dm => MemHasWords dm src uWs) :=
    framePreserved_hasWords (by omega) (by rw [huLen]; exact hsFit)
      (by rw [huLen]; rcases hdDisjS with h | h
          · exact Or.inl (by omega)
          · exact Or.inr (by omega))
  have hF8All := framePreserved_and hFdst8 hUdst8
  have hnp8 : NonPartialOverlap dst src 8 :=
    Or.inr (by rcases hdDisjS with h | h
               · exact Or.inl (by omega)
               · exact Or.inr (by omega))
  refine verifyStep_alu (pc := 0x85c) (sz := 2) (op := .ADDI .x12 .x0 (.int64 8)) (by decide) rfl ?_
  refine verifyStep_jal (pc := 0x85e) (sz := 2) (tgt := 0x504) (rd := .x1) (off := -858)
    (by decide) (by decide) (by decide) (by decide) ?_
  refine eventually_verifyStep_join (copy_w_spec (n := 8) (retPc := 0x860) (by decide)
    (List.length_take_of_le (by omega : 8 ≤ dstOld.length)) huLen (by decide) (by decide)
    hdAl hsAl (by omega) hsFit hnp8 hF8All (by vreg_norm) (by vreg_norm; exact ha0)
    (by vreg_norm; exact ha1) (by vreg_norm; exact bv32_pos8) hmem3' hu3 ⟨hF3, hu3⟩ ?_)
  intro d4 hlp4 hmem4 ⟨hF4, hu4⟩
  have hsp4 : d4.regs.get .x2 = sp - 16#32 := by rw [hlp4.1]; vreg_norm; rw [hsp, hspSub]
  have hstk4Has : MemHasWords d4.dmem (sp - 16#32) stk1 := by
    have hre : WordsAt dst uWs ⋆ (WordsAt (sp - 16#32) stk1 ⋆ (WordsAt (dst +
      32#32) (dstOld.drop 8) ⋆ R)) =
        WordsAt (sp - 16#32) stk1 ⋆ (WordsAt dst uWs ⋆ (WordsAt (dst + 32#32) (dstOld.drop 8) ⋆
          R)) := by
      rw [Std.ExtHashMap.sep_comm_l]
    exact memHasWords_of_sep (hre ▸ hmem4) (by rw [hstk1Len]; decide)
  have hstk1Idx : stk1[0]'(by omega) = BitVec.ofNat 32 retPc ∧
      stk1[1]'(by omega) = dst ∧ stk1[2]'(by omega) = src := by
    refine ⟨?_, ?_, ?_⟩
    · simp [stk1]
    · simp [stk1]
    · simp [stk1]
  refine verifyStep_lw (pc := 0x860) (sz := 2) (rd := .x10) (rs1 := .x2) (off := 4)
    (v := dst) (by decide)
    (by rw [hsp4, bv32_pos4]
        have h := memHasWords_idx hstk4Has (by rw [hstk1Len]; decide) (i := 1) (by omega)
        rwa [hstk1Idx.2.1] at h)
    (by rw [hsp4, bv32_pos4]; exact aligned_base_idx hspSubAl (k := 1) (by omega)) ?_
  refine verifyStep_alu (pc := 0x862) (sz := 2) (op := .ADDI .x11 .x0 (.int64 0)) (by decide) rfl ?_
  refine verifyStep_jal (pc := 0x864) (sz := 2) (tgt := 0x5d4) (rd := .x1) (off := -656)
    (by decide) (by decide) (by decide) (by decide) ?_
  refine eventually_verifyStep_join (shr1_8_spec (cin0 := 0#32) huLen (by decide) (retPc := 0x866)
    (by decide) (by decide) hdAl (by omega) hF8All (by vreg_norm) (by vreg_norm)
    (by vreg_norm; exact bv32_pos0) hmem4 ⟨hF4, hu4⟩ ?_)
  intro d5 halfWs cout5 hhalfLen hcout5 hhalfEq hlp5 _ _ hmem5 ⟨hF5, hu5⟩
  have hhalfVal : evalWords32 halfWs = evalWords32 uWs / 2 := by
    rw [show (0#32).toNat = 0 by decide, Nat.zero_mul, Nat.add_zero] at hhalfEq
    omega
  have hsp5 : d5.regs.get .x2 = sp - 16#32 := by rw [hlp5.1]; vreg_norm; exact hsp4
  have hstk5Has : MemHasWords d5.dmem (sp - 16#32) stk1 := by
    have hre : WordsAt dst halfWs ⋆ (WordsAt (sp - 16#32) stk1 ⋆ (WordsAt (dst +
      32#32) (dstOld.drop 8) ⋆ R)) =
        WordsAt (sp - 16#32) stk1 ⋆ (WordsAt dst halfWs ⋆ (WordsAt (dst + 32#32) (dstOld.drop 8) ⋆
          R)) := by
      rw [Std.ExtHashMap.sep_comm_l]
    exact memHasWords_of_sep (hre ▸ hmem5) (by rw [hstk1Len]; decide)
  refine verifyStep_lw (pc := 0x866) (sz := 2) (rd := .x10) (rs1 := .x2) (off := 4)
    (v := dst) (by decide)
    (by rw [hsp5, bv32_pos4]
        have h := memHasWords_idx hstk5Has (by rw [hstk1Len]; decide) (i := 1) (by omega)
        rwa [hstk1Idx.2.1] at h)
    (by rw [hsp5, bv32_pos4]; exact aligned_base_idx hspSubAl (k := 1) (by omega)) ?_
  refine verifyStep_lw (pc := 0x868) (sz := 2) (rd := .x11) (rs1 := .x2) (off := 8)
    (v := src) (by decide)
    (by vreg_norm; rw [hsp5, show (8 : Int64).toBitVec.setWidth 32 = 8#32 by decide]
        have h := memHasWords_idx hstk5Has (by rw [hstk1Len]; decide) (i := 2) (by omega)
        rwa [hstk1Idx.2.2] at h)
    (by vreg_norm; rw [hsp5, show (8 : Int64).toBitVec.setWidth 32 = 8#32 by decide]
        exact aligned_base_idx hspSubAl (k := 2) (by omega)) ?_
  refine verifyStep_alu (pc := 0x86a) (sz := 2) (op := .ADD .x12 .x0 .x10) (by decide) rfl ?_
  refine verifyStep_jal (pc := 0x86c) (sz := 2) (tgt := 0x586) (rd := .x1) (off := -742)
    (by decide) (by decide) (by decide) (by decide) ?_
  refine eventually_verifyStep_join (add8_spec hhalfLen huLen hhalfLen (retPc :=
    0x86e) (by decide) (by decide)
    hdAl hsAl hdAl (by omega) hsFit (by omega) hnp8 (Or.inl rfl) hFdst8
    (by vreg_norm) (by vreg_norm) (by vreg_norm) (by vreg_norm)
    hmem5 hF5 hu5 (memHasWords_of_sep hmem5 (by rw [hhalfLen]; decide)) ?_)
  intro d6 loWs c6 hloLen hc6 hsum6 hlp6 ha06 hmem6 hF6
  have hsp6 : d6.regs.get .x2 = sp - 16#32 := by rw [hlp6.1]; vreg_norm; exact hsp5
  have hmem6Re : d6.dmem =⋆ WordsAt (sp - 16#32) stk1 ⋆ (WordsAt dst (loWs ++ dstOld.drop 8) ⋆
    R) := by
    have hjoin := WordsAt_append dst loWs (dstOld.drop 8)
      (by simp [hloLen, List.length_drop, hdLen])
    rw [hloLen] at hjoin
    have hre : WordsAt dst loWs ⋆ (WordsAt (sp - 16#32) stk1 ⋆ (WordsAt (dst +
      32#32) (dstOld.drop 8) ⋆ R)) =
        WordsAt (sp - 16#32) stk1 ⋆ ((WordsAt dst loWs ⋆ WordsAt (dst + 32#32) (dstOld.drop 8)) ⋆
          R) := by
      simp only [Std.ExtHashMap.sep_assoc]; rw [Std.ExtHashMap.sep_comm_l]
    rw [hjoin]
    exact hre ▸ hmem6
  have hstk6Has : MemHasWords d6.dmem (sp - 16#32) stk1 :=
    memHasWords_of_sep hmem6Re (by rw [hstk1Len]; decide)
  refine verifyStep_lw (pc := 0x86e) (sz := 2) (rd := .x11) (rs1 := .x2) (off := 4)
    (v := dst) (by decide)
    (by rw [hsp6, bv32_pos4]
        have h := memHasWords_idx hstk6Has (by rw [hstk1Len]; decide) (i := 1) (by omega)
        rwa [hstk1Idx.2.1] at h)
    (by rw [hsp6, bv32_pos4]; exact aligned_base_idx hspSubAl (k := 1) (by omega)) ?_
  have hmem6Dst : d6.dmem =⋆ WordsAt dst (loWs ++ dstOld.drop 8) ⋆ (WordsAt (sp - 16#32) stk1 ⋆
    R) := by
    have hre : WordsAt (sp - 16#32) stk1 ⋆ (WordsAt dst (loWs ++ dstOld.drop 8) ⋆ R) =
        WordsAt dst (loWs ++ dstOld.drop 8) ⋆ (WordsAt (sp - 16#32) stk1 ⋆ R) := by
      rw [Std.ExtHashMap.sep_comm_l]
    exact hre ▸ hmem6Re
  have hloDropLen : (loWs ++ dstOld.drop 8).length = 9 := by
    simp [hloLen, List.length_drop, hdLen]
  refine verifyStep_sw_wordsAt (pc := 0x870) (sz := 2) (rs2 := .x10) (rs1 := .x11) (off := 32)
    (base := dst) (ws := loWs ++ dstOld.drop 8) (R := WordsAt (sp - 16#32) stk1 ⋆ R) (i := 8)
    (by decide) hmem6Dst (by rw [hloDropLen]; decide) (by rw [hloDropLen]; decide)
    (by vreg_norm; rw [show (32 : Int64).toBitVec.setWidth 32 = 32#32 by decide])
    (aligned_base_idx hdAl (k := 8) (by omega)) ?_
  intro dm7 hdm7 hmem7
  have hsw7 : (d6.regs.set .x11 dst).get .x10 = c6 := by vreg_norm; exact ha06
  rw [hsw7] at hmem7
  have hF7 : F dm7 := by
    rw [hdm7]
    have ha : (dst + BitVec.ofNat 32 (4 * 8)).toNat = dst.toNat + 32 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
    exact hFdst d6.dmem _ _ hF6 (by rw [ha]; omega) (by rw [ha]; omega)
  have hmem7Re : dm7 =⋆ WordsAt (sp - 16#32) stk1 ⋆
      (WordsAt dst ((loWs ++ dstOld.drop 8).set 8 c6) ⋆ R) := by
    have hre : WordsAt dst ((loWs ++ dstOld.drop 8).set 8 c6) ⋆ (WordsAt (sp - 16#32) stk1 ⋆ R) =
        WordsAt (sp - 16#32) stk1 ⋆ (WordsAt dst ((loWs ++ dstOld.drop 8).set 8 c6) ⋆ R) := by
      rw [Std.ExtHashMap.sep_comm_l]
    exact hre ▸ hmem7
  have hstk7Has : MemHasWords dm7 (sp - 16#32) stk1 :=
    memHasWords_of_sep hmem7Re (by rw [hstk1Len]; decide)
  refine verifyStep_lw (pc := 0x872) (sz := 2) (rd := .x1) (rs1 := .x2) (off := 0)
    (v := BitVec.ofNat 32 retPc) (by decide)
    (by vreg_norm; rw [hsp6, bv32_add_zero_i64, ← hstk1Idx.1]
        simpa using memHasWords_idx hstk7Has (by rw [hstk1Len]; decide) (i := 0) (by omega))
    (by vreg_norm; rw [hsp6, bv32_add_zero_i64]; exact isAligned_w32_of_mod hspSubAl) ?_
  refine verifyStep_alu (pc := 0x874) (sz := 2) (op := .ADDI .x2 .x2 (.int64 16)) (by decide) rfl ?_
  refine verifyStep_jalr0 (pc := 0x876) (sz := 2) (rd := .x0) (rs1 := .x1) (retPc := retPc)
    (by decide) (by vreg_norm) hretEven hretLt ?_
  have houtEq : (loWs ++ dstOld.drop 8).set 8 c6 = loWs ++ [c6] := by
    have hdrop1 : (dstOld.drop 8).length = 1 := by simp [List.length_drop, hdLen]
    cases hd : dstOld.drop 8 with
    | nil => simp [hd] at hdrop1
    | cons w rest =>
      cases rest with
      | cons _ _ => simp [hd] at hdrop1
      | nil => simp [hloLen]
  have houtVal : evalWords32 ((loWs ++ dstOld.drop 8).set 8 c6) =
      evalWords32 uWs + evalWords32 uWs / 2 := by
    rw [houtEq, evalWords32_append, hloLen, evalWords32_cons, evalWords32_nil, Nat.mul_zero,
      Nat.add_zero, Nat.mul_comm, ← hhalfVal, hsum6]
  exact .done _ (hpost _ stk1 ((loWs ++ dstOld.drop 8).set 8 c6) hstk1Len
    (by rw [List.length_set, hloDropLen]) houtVal (by vreg_norm; rw [hsp6, hspRestore]) hmem7Re hF7)

private theorem evalWords32_bit_at {ws : List (BitVec 32)} {i : Nat}
    (hi : i / 32 < ws.length) :
    ((ws[i / 32].ushiftRight (i % 32)) &&& 1#32).toNat = (evalWords32 ws / 2 ^ i) % 2 := by
  have h1 : ((ws[i / 32].ushiftRight (i % 32)) &&& 1#32).toNat =
      (ws[i / 32].toNat / 2 ^ (i % 32)) % 2 := by
    rw [BitVec.toNat_and, show (ws[i / 32].ushiftRight (i % 32)).toNat =
        ws[i / 32].toNat / 2 ^ (i % 32) by
      change (ws[i / 32] >>> (i % 32)).toNat = _
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow],
      show (1#32).toNat = 1 by decide, Nat.and_one_is_mod]
  rw [h1]
  have hsplit : ws = ws.take (i / 32) ++ ws[i / 32] :: ws.drop (i / 32 + 1) := by
    have h := (List.take_append_drop (i / 32) ws).symm
    rw [List.drop_eq_getElem_cons hi] at h; exact h
  have hlenTake : (ws.take (i / 32)).length = i / 32 := List.length_take_of_le (Nat.le_of_lt hi)
  have hlow : evalWords32 (ws.take (i / 32)) < 2 ^ (32 * (i / 32)) := by
    simpa [hlenTake] using evalWords32_lt_pow (ws.take (i / 32))
  have hpowI : 2 ^ i = 2 ^ (32 * (i / 32)) * 2 ^ (i % 32) := by
    rw [← Nat.pow_add, show 32 * (i / 32) + i % 32 = i by omega]
  have hpow32 : 2 ^ 32 = 2 ^ (i % 32) * 2 ^ (32 - i % 32) := by
    rw [← Nat.pow_add, show i % 32 + (32 - i % 32) = 32 by omega]
  have hdiv : evalWords32 ws / 2 ^ (32 * (i / 32)) =
      ws[i / 32].toNat + 2 ^ 32 * evalWords32 (ws.drop (i / 32 + 1)) := by
    rw [congrArg evalWords32 hsplit, evalWords32_append, hlenTake, evalWords32_cons,
      Nat.mul_comm (2 ^ (32 * (i / 32))),
      Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hlow, Nat.zero_add]
  rw [hpowI, ← Nat.div_div_eq_div_mul, hdiv, hpow32, Nat.mul_assoc,
    Nat.mul_comm (2 ^ (i % 32)), Nat.add_mul_div_right _ _ (Nat.two_pow_pos _)]
  have h2div : 2 ∣ 2 ^ (32 - i % 32) := by
    rw [show 32 - i % 32 = (31 - i % 32) + 1 by omega, Nat.pow_succ]; exact Nat.dvd_mul_left 2 _
  rcases h2div with ⟨m, hm⟩
  rw [hm, show 2 * m * evalWords32 (ws.drop (i / 32 + 1)) =
    (m * evalWords32 (ws.drop (i / 32 + 1))) * 2 by
      rw [Nat.mul_comm 2 m, Nat.mul_assoc, Nat.mul_comm 2, ← Nat.mul_assoc],
    Nat.add_mul_mod_self_right]

/-- **`get_naf_bit` (`0x878`) Spec:** extracts Joye-Yen NAF digit `d_i ∈ {-1, 0, 1}` as a 32-bit
two's complement value (`0xffffffff#32`, `0#32`, `1#32`), read-only! -/
theorem get_naf_bit_spec {d : MachineData 32} {x3Ptr uPtr : BitVec 32}
    {x3Ws uWs : List (BitVec 32)} {i retPc : Nat} {post : MachineState 32 → Prop}
    (hx3Len : x3Ws.length = 9) (huLen : uWs.length = 8) (hiLe : i ≤ 256)
    (hx3Eq : evalWords32 x3Ws = evalWords32 uWs + evalWords32 uWs / 2)
    (hretEven : retPc % 2 = 0) (hretLt : retPc < 2 ^ 32)
    (hx3Al : x3Ptr.toNat % 4 = 0) (huAl : uPtr.toNat % 4 = 0)
    (hx3Fit : x3Ptr.toNat + 36 ≤ 2 ^ 32) (huFit : uPtr.toNat + 32 ≤ 2 ^ 32)
    (hra : d.regs.get .x1 = BitVec.ofNat 32 retPc)
    (ha0 : d.regs.get .x10 = x3Ptr) (ha1 : d.regs.get .x11 = uPtr)
    (ha2 : d.regs.get .x12 = BitVec.ofNat 32 i)
    (hx3 : MemHasWords d.dmem x3Ptr x3Ws) (hu : MemHasWords d.dmem uPtr uWs)
    (hpost : ∀ d' : MachineData 32, d'.dmem = d.dmem →
      d'.regs.get .x2 = d.regs.get .x2 →
      d'.regs.get .x10 = BitVec.ofInt 32 (joyeYenNafBit (evalWords32 uWs) i) →
      post ⟨d', Int64.ofNat retPc⟩) :
    Eventually verifyStep post ⟨d, Int64.ofNat 0x878⟩ := by
  have hshOff : ∀ j : Nat, j ≤ 256 →
      ((BitVec.ofNat 32 j).ushiftRight 5 <<< 2) = BitVec.ofNat 32 (4 * (j / 32)) := by
    intro j hj
    apply BitVec.eq_of_toNat_eq
    have hsr : ((BitVec.ofNat 32 j).ushiftRight 5).toNat = j / 32 := by
      change ((BitVec.ofNat 32 j) >>> 5).toNat = j / 32
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 32),
        Nat.shiftRight_eq_div_pow, show (2 : Nat) ^ 5 = 32 by decide]
    rw [BitVec.toNat_shiftLeft, hsr, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
      show (2 : Nat) ^ 2 = 4 by decide, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have hbitIdx : ∀ j : Nat, j ≤ 256 →
      (BitVec.ofNat 32 j &&& (31 : Int64).toBitVec.setWidth 32).toNat % 32 = j % 32 := by
    intro j hj
    rw [show (31 : Int64).toBitVec.setWidth 32 = 31#32 by decide, BitVec.toNat_and,
      BitVec.toNat_ofNat, show (31#32).toNat = 2 ^ 5 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_eq_of_lt (by omega : j < 2 ^ 32), show (2 : Nat) ^ 5 = 32 by decide, Nat.mod_mod]
  have hbitEq : ∀ (w : BitVec 32) (j : Nat), j ≤ 256 →
      w.ushiftRight ((BitVec.ofNat 32 j &&& (31 : Int64).toBitVec.setWidth 32).toNat % 32) &&&
        (1 : Int64).toBitVec.setWidth 32 =
      BitVec.ofNat 32 ((w.ushiftRight (j % 32) &&& 1#32).toNat) := by
    intro w j hj
    rw [hbitIdx j hj, bv32_pos1, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine verifyStep_aluRun (pc := 0x878) (n := 4) (pcEnd := 0x886)
    (ops := [(0x878, .SRLI .x13 .x12 5), (0x87c, .SLLI .x13 .x13 2),
      (0x87e, .ANDI .x14 .x12 (.int64 31)), (0x882, .ADD .x15 .x10 .x13)]) (by decide) ?_
  have ha5 : (applyAluRun d.regs [(0x878, .SRLI .x13 .x12 5), (0x87c, .SLLI .x13 .x13 2),
      (0x87e, .ANDI .x14 .x12 (.int64 31)), (0x882, .ADD .x15 .x10 .x13)]).get .x15 =
      x3Ptr + BitVec.ofNat 32 (4 * (i / 32)) := by
    vreg_norm; rw [ha0, ha2, hshOff i hiLe]
  refine verifyStep_lw (pc := 0x886) (sz := 2) (rd := .x15) (rs1 := .x15) (off := 0)
    (v := x3Ws[i / 32]'(by omega)) (by decide)
    (by rw [ha5, bv32_add_zero_i64]; exact memHasWords_idx hx3 (by rw [hx3Len]; decide) (by omega))
    (by rw [ha5, bv32_add_zero_i64]; exact aligned_base_idx hx3Al (by omega)) ?_
  refine verifyStep_aluRun (pc := 0x888) (n := 5) (pcEnd := 0x896)
    (ops := [(0x888, .SRL .x15 .x15 .x14), (0x88c, .ANDI .x15 .x15 (.int64 1)),
      (0x88e, .ADDI .x12 .x12 (.int64 1)), (0x890, .ADDI .x5 .x0 (.int64 0)),
      (0x892, .ADDI .x6 .x0 (.int64 256))]) (by decide) ?_
  refine verifyStep_bge (pc := 0x896) (sz := 4) (tgt := 0x8b4) (rs1 := .x12) (rs2 := .x6)
    (off := 30) (by decide) (by decide) (by decide) (by decide) ?_
  have hi1Eq : BitVec.ofNat 32 i + (1 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 (i + 1) := by
    rw [bv32_pos1, ← BitVec.ofNat_add]
  have h256Eq : (256 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 256 := by decide
  have hsltIff : (BitVec.ofNat 32 (i + 1)).slt (BitVec.ofNat 32 256) = decide (i < 255) := by
    rw [BitVec.slt_eq_decide]
    have h1 : (BitVec.ofNat 32 (i + 1)).toInt = ((i + 1 : Nat) : Int) := by
      rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        ite_eq_left (by omega)]
    have h2 : (BitVec.ofNat 32 256).toInt = (256 : Int) := by decide
    rw [h1, h2]
    by_cases h : i < 255
    · rw [decide_eq_true h, decide_eq_true (by omega)]
    · rw [decide_eq_false h, decide_eq_false (by omega)]
  have hb1Val : ((x3Ws[i / 32]'(by omega)).ushiftRight (i % 32) &&& 1#32).toNat =
      ((evalWords32 uWs + evalWords32 uWs / 2) / 2 ^ i) % 2 := by
    rw [← hx3Eq]; exact evalWords32_bit_at (by omega)
  have hdiffBv : ∀ a b : Nat, a ≤ 1 → b ≤ 1 →
      BitVec.ofNat 32 a - BitVec.ofNat 32 b = BitVec.ofInt 32 ((a : Int) - (b : Int)) := by
    intro a b ha hb
    rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl <;>
    rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;> decide
  vreg_norm
  rw [ha2, hi1Eq, h256Eq, hsltIff]
  by_cases hi255 : i < 255
  · rw [decide_eq_true hi255, Bool.not_true, ite_eq_right (by decide)]
    refine verifyStep_aluRun (pc := 0x89a) (n := 4) (pcEnd := 0x8a8)
      (ops := [(0x89a, .SRLI .x13 .x12 5), (0x89e, .SLLI .x13 .x13 2),
        (0x8a0, .ANDI .x14 .x12 (.int64 31)), (0x8a4, .ADD .x5 .x11 .x13)]) (by decide) ?_
    refine verifyStep_lw (pc := 0x8a8) (sz := 4) (rd := .x5) (rs1 := .x5) (off := 0)
      (v := uWs[(i + 1) / 32]'(by omega)) (by decide)
      (by vreg_norm; rw [ha1, hshOff (i + 1) (by omega), bv32_add_zero_i64]
          exact memHasWords_idx hu (by rw [huLen]; decide) (by omega))
      (by vreg_norm; rw [ha1, hshOff (i + 1) (by omega), bv32_add_zero_i64]
          exact aligned_base_idx huAl (by omega)) ?_
    refine verifyStep_aluRun (pc := 0x8ac) (n := 3) (pcEnd := 0x8b8)
      (ops := [(0x8ac, .SRL .x5 .x5 .x14), (0x8b0, .ANDI .x5 .x5 (.int64 1)),
        (0x8b4, .SUB .x10 .x15 .x5)]) (by decide) ?_
    refine verifyStep_jalr0 (pc := 0x8b8) (sz := 2) (rd := .x0) (rs1 := .x1) (retPc := retPc)
      (by decide) (by vreg_norm; exact hra) hretEven hretLt ?_
    refine .done _ (hpost _ rfl (by vreg_norm) ?_)
    vreg_norm
    rw [hbitEq _ i hiLe, hbitEq _ (i + 1) (by omega), hb1Val,
      evalWords32_bit_at (ws := uWs) (i := i + 1) (by omega),
      hdiffBv _ _ (by omega) (by omega)]
    unfold joyeYenNafBit
    rw [ite_eq_left (by omega : i + 1 < 256)]
  · rw [decide_eq_false hi255, Bool.not_false, ite_eq_left rfl]
    refine verifyStep_alu (pc := 0x8b4) (sz := 4) (op := .SUB .x10 .x15 .x5) (by decide) rfl ?_
    refine verifyStep_jalr0 (pc := 0x8b8) (sz := 2) (rd := .x0) (rs1 := .x1) (retPc := retPc)
      (by decide) (by vreg_norm; exact hra) hretEven hretLt ?_
    refine .done _ (hpost _ rfl (by vreg_norm) ?_)
    vreg_norm
    rw [bv32_pos0, hbitEq _ i hiLe, hb1Val, hdiffBv _ 0 (by omega) (by decide)]
    unfold joyeYenNafBit
    rw [ite_eq_right (by omega : ¬ i + 1 < 256)]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify1Bio
