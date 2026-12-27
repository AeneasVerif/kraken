/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Subr.RelocKit

/-!
# Shared Relocatable NIST P-256 Field Kernels (`P256.Subr.FieldKernels`)

Verifies the shared, relocatable NIST P-256 RV32IMC + `{x26, x27}` machine-code field
subroutines ONCE over `Kraken.RISCV.CTByteSem` (`CtProfile.bao1x`) + `Kraken.SeparationMem` +
`P256FieldMath` (`<= std3`, zero `sorry`, zero `simp` bombs), with 1-line `by decide`
`SubImageAt` / `CodeMatchesTemplate` certificates into the concrete `ImageDataP256` binaries:

1. **Shared Lazy Fold Helpers:** `.Llazy_fold_add_reg` (92 B, **17** binaries) and
   `.Llazy_fold_sub_reg` (92 B, **10** binaries).
2. **Shared Constant-Time Negation & Freeze:** `fe_cneg_p` (84 B, **12** binaries) and
   `fe_freeze` (88 B template, **7** binaries).
3. **Shared Lazy Add / Sub & Order-`n` Primitives:** `fe_add` (196 B, **3** binaries),
   `fe_sub` (192 B template, **8** binaries), and `sub8_buf` / `csel8` (`csub_n` building blocks,
   `4core_c2` & `3core_c2`).
4. **Shared Pure-RV32IMC Montgomery Engine:** `.Lmont_red8_lazy` (474 B template, **7** binaries),
   `fe_mul` (`FE_MUL_COMPACT`, **3** binaries), and `fe_sqr` (`FE_SQR_COMPACT`, **6** binaries).
-/

set_option autoImplicit false
set_option exponentiation.threshold 600
set_option maxRecDepth 4096

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Subr

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.LimbGrind
open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256

@[expose] public section

/-! ## 1. Shared Lazy Fold Subroutines (`.Llazy_fold_add_reg` & `.Llazy_fold_sub_reg`) -/

/-- Exact 92-byte `.Llazy_fold_add_reg` halfword slice shared byte-for-byte across **17** P-256
BIO binaries (`4core_c0..3`, `3core_c0..1`, `xyzz_kg`, `xyzz_ecdsa`, `ecdh_{1,3,4}core`,
`verify_1core`). -/
noncomputable def lazyFoldAddHws : List (BitVec 16) :=
  bioSliceHws p256_ecdh_3core_c0 0x008 0x064

/-- Standalone 92-byte `.Llazy_fold_add_reg` image. -/
noncomputable def lazyFoldAddSubr : ByteArray :=
  bioHalfwordsToBytes lazyFoldAddHws

/-- Exact 92-byte `.Llazy_fold_sub_reg` halfword slice shared byte-for-byte across **10** P-256
BIO binaries (`xyzz_kg`, `ecdh_{1,3,4}core`, `verify_1core`). -/
noncomputable def lazyFoldSubHws : List (BitVec 16) :=
  bioSliceHws p256_ecdh_3core_c0 0x064 0x0c0

/-- Standalone 92-byte `.Llazy_fold_sub_reg` image. -/
noncomputable def lazyFoldSubSubr : ByteArray :=
  bioHalfwordsToBytes lazyFoldSubHws

/-- Public `CtProfile.bao1x` leakage trace of `.Llazy_fold_add_reg` (zero secret dependence). -/
noncomputable def lazyFoldAddLeak (base outPtr ra : BitVec 32) : LeakTrace 32 :=
  [.fetch base 2, .fetch (base + 2#32) 2, .store outPtr .W32,
   .fetch (base + 4#32) 4, .fetch (base + 8#32) 2, .fetch (base + 10#32) 2,
   .store (outPtr + 4#32) .W32,
   .fetch (base + 12#32) 4, .fetch (base + 16#32) 4, .fetch (base + 20#32) 4,
   .fetch (base + 24#32) 4, .fetch (base + 28#32) 4, .store (outPtr + 8#32) .W32,
   .fetch (base + 32#32) 4, .fetch (base + 36#32) 4, .fetch (base + 40#32) 4,
   .store (outPtr + 12#32) .W32,
   .fetch (base + 44#32) 4, .fetch (base + 48#32) 4, .fetch (base + 52#32) 4,
   .store (outPtr + 16#32) .W32,
   .fetch (base + 56#32) 4, .fetch (base + 60#32) 4, .fetch (base + 64#32) 2,
   .store (outPtr + 20#32) .W32,
   .fetch (base + 66#32) 2, .fetch (base + 68#32) 4, .fetch (base + 72#32) 4,
   .fetch (base + 76#32) 4, .store (outPtr + 24#32) .W32,
   .fetch (base + 80#32) 4, .fetch (base + 84#32) 2, .fetch (base + 86#32) 2,
   .store (outPtr + 28#32) .W32,
   .fetch (base + 88#32) 4, .jalr (ra &&& ~~~1#32)]

/-- Public `CtProfile.bao1x` leakage trace of `.Llazy_fold_sub_reg` (zero secret dependence). -/
noncomputable def lazyFoldSubLeak (base outPtr ra : BitVec 32) : LeakTrace 32 :=
  [.fetch base 4, .fetch (base + 4#32) 2, .fetch (base + 6#32) 2, .store outPtr .W32,
   .fetch (base + 8#32) 4, .fetch (base + 12#32) 2, .fetch (base + 14#32) 2,
   .store (outPtr + 4#32) .W32,
   .fetch (base + 16#32) 4, .fetch (base + 20#32) 4, .fetch (base + 24#32) 4,
   .fetch (base + 28#32) 4, .store (outPtr + 8#32) .W32,
   .fetch (base + 32#32) 4, .fetch (base + 36#32) 4, .fetch (base + 40#32) 4,
   .store (outPtr + 12#32) .W32,
   .fetch (base + 44#32) 4, .fetch (base + 48#32) 4, .fetch (base + 52#32) 4,
   .store (outPtr + 16#32) .W32,
   .fetch (base + 56#32) 4, .fetch (base + 60#32) 4, .fetch (base + 64#32) 2,
   .store (outPtr + 20#32) .W32,
   .fetch (base + 66#32) 2, .fetch (base + 68#32) 4, .fetch (base + 72#32) 4,
   .fetch (base + 76#32) 4, .store (outPtr + 24#32) .W32,
   .fetch (base + 80#32) 4, .fetch (base + 84#32) 2, .fetch (base + 86#32) 2,
   .store (outPtr + 28#32) .W32,
   .fetch (base + 88#32) 4, .jalr (ra &&& ~~~1#32)]

/-- Compact step-normalization after `reloc_aluBlock_step` (zero `simp` bombs, flattens
`MachineData` / `RegFile` projections in O(1)). -/
local macro "ralu_norm" : tactic =>
  `(tactic| (try dsimp only; dsimp only [evalAluOps, evalAluOp32, RegFile.get, RegFile.set,
    blockByteSize, aluBlockLeak]; try dsimp only))

local macro "bind_eq " h:ident x:ident " := " t:term : tactic =>
  `(tactic| (obtain ⟨$x, $h⟩ : ∃ v, $t = v := ⟨_, rfl⟩; rw [$h:term]))

local macro "bind_ult " h:ident x:ident " := " a:term "," b:term : tactic =>
  `(tactic| (obtain ⟨$x, $h⟩ : ∃ v, cond (($a : BitVec 32).ult $b) 1#32 0#32 = v := ⟨_, rfl⟩
             rw [$h:term]))

/-- **Relocatable CT Correctness of `.Llazy_fold_add_reg` (`lazyFoldAdd_spec`):**
for ANY aligned `subrBase`, ANY `u : Fe8` in `(s0, s1, gp, tp, x26, x27, a1, a2)`,
ANY `k : BitVec 32` with `k.toNat ≤ 4` in `a5`, and ANY aligned output buffer `outPtr` in `a0`,
writes `out` with `out.val = (u.val + k.toNat * p256Delta) % 2^256` to `0..28(a0)`, preserves
`a0`/`sp`/`ra`, and returns with exact secret-independent `CtProfile.bao1x` leakage. -/
theorem lazyFoldAdd_spec {subrBase outPtr : BitVec 32} {u old : Fe8} {k : BitVec 32}
    {d : MachineData 32} {R : Mem 32 → Prop} {tr : LeakTrace 32}
    (hal : subrBase.toNat % 2 = 0) (hfit : subrBase.toNat + lazyFoldAddSubr.size ≤ 2 ^ 32)
    (houtAl : isAligned .W32 outPtr = true)
    (hk : k.toNat ≤ 4)
    (ha0 : d.regs.get .a0 = outPtr)
    (hs0 : d.regs.get .s0 = u.l0) (hs1 : d.regs.get .s1 = u.l1)
    (hgp : d.regs.get .gp = u.l2) (htp : d.regs.get .tp = u.l3)
    (hx26 : d.regs.get .x26 = u.l4) (hx27 : d.regs.get .x27 = u.l5)
    (ha1 : d.regs.get .a1 = u.l6) (ha2 : d.regs.get .a2 = u.l7)
    (ha5 : d.regs.get .a5 = k)
    (hmem : d.dmem =⋆ fe8At outPtr old ⋆ R) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x lazyFoldAddSubr subrBase)
      (fun st =>
        st.ms.pc = Int64.ofBitVec (((d.regs.get .ra) &&& ~~~1#32).zeroExtend 64) ∧
        st.ms.data.regs.get .a0 = outPtr ∧
        st.ms.data.regs.get .sp = d.regs.get .sp ∧
        st.ms.data.regs.get .ra = d.regs.get .ra ∧
        (∃ out : Fe8,
          out.val = (u.val + k.toNat * p256Delta) % 2 ^ 256 ∧
          st.ms.data.dmem =⋆ fe8At outPtr out ⋆ R) ∧
        st.leak = tr ++ lazyFoldAddLeak subrBase outPtr (d.regs.get .ra))
      ⟨⟨d, pcAt subrBase 0⟩, tr⟩ := by
  rcases d with ⟨rf, dm, csrs⟩
  cases rf
  dsimp only [RegFile.get] at ha0 hs0 hs1 hgp htp hx26 hx27 ha1 ha2 ha5
  rw [ha0, hs0, hs1, hgp, htp, hx26, hx27, ha1, ha2, ha5]
  have hsz92 : lazyFoldAddSubr.size = 92 := by decide
  have hal' : ∀ off, off % 4 = 0 → isAligned .W32 (outPtr + BitVec.ofNat 32 off) = true :=
    fun off hoff => isAligned32_add_const houtAl off hoff
  unfold fe8At at hmem
  refine reloc_aluBlock_step [(2, .ADD .s0 .s0 .a5)] hal hfit (by decide) ?_
  ralu_norm
  bind_eq hr0 r0 := u.l0 + k
  refine reloc_sw_off (sz := 2) (off := 0) (rs2 := .s0) (rs1 := .a0) (old := old.l0)
    hal hfit (by omega) (by decide)
    (by dsimp only [RegFile.get]; rw [BitVec.add_zero]; ecancel) (hal' 0 (by decide))
    fun dm0 hdm0 => ?_
  dsimp only [RegFile.get] at hdm0; rw [BitVec.add_zero] at hdm0
  refine reloc_aluBlock_step [(4, .SLTU .a4 .s0 .a5), (2, .ADD .s1 .s1 .a4)] hal hfit (by decide) ?_
  ralu_norm
  bind_ult hc1e c1 := r0, k
  bind_eq hr1 r1 := u.l1 + c1
  refine reloc_sw_off (sz := 2) (off := 4) (rs2 := .s1) (rs1 := .a0) (old := old.l1)
    hal hfit (by omega) (by decide) (by dsimp only [RegFile.get]; ecancel)
    (hal' 4 (by decide)) fun dm1 hdm1 => ?_
  dsimp only [RegFile.get] at hdm1
  refine reloc_aluBlock_step
    [(4, .SLTU .a4 .s1 .a4), (4, .ADD .gp .gp .a4), (4, .SLTU .a4 .gp .a4), (4, .SUB .a4 .a5 .a4)]
    hal hfit (by decide) ?_
  ralu_norm
  bind_ult hc2e c2 := r1, c1
  bind_eq hr2 r2 := u.l2 + c2
  bind_ult hc3e c3 := r2, c2
  bind_eq hb3e b3 := k - c3
  refine reloc_sw_off (sz := 4) (off := 8) (rs2 := .gp) (rs1 := .a0) (old := old.l2)
    hal hfit (by omega) (by decide) (by dsimp only [RegFile.get]; ecancel)
    (hal' 8 (by decide)) fun dm2 hdm2 => ?_
  dsimp only [RegFile.get] at hdm2
  refine reloc_aluBlock_step [(4, .SUB .a3 .tp .a4), (4, .SLTU .a4 .tp .a4)] hal hfit (by decide) ?_
  ralu_norm
  bind_eq hr3 r3 := u.l3 - b3
  bind_ult hb4e b4 := u.l3, b3
  refine reloc_sw_off (sz := 4) (off := 12) (rs2 := .a3) (rs1 := .a0) (old := old.l3)
    hal hfit (by omega) (by decide) (by dsimp only [RegFile.get]; ecancel)
    (hal' 12 (by decide)) fun dm3 hdm3 => ?_
  dsimp only [RegFile.get] at hdm3
  refine reloc_aluBlock_step [(4, .SUB .a3 .x26 .a4), (4, .SLTU .a4 .x26 .a4)]
    hal hfit (by decide) ?_
  ralu_norm
  bind_eq hr4 r4 := u.l4 - b4
  bind_ult hb5e b5 := u.l4, b4
  refine reloc_sw_off (sz := 4) (off := 16) (rs2 := .a3) (rs1 := .a0) (old := old.l4)
    hal hfit (by omega) (by decide) (by dsimp only [RegFile.get]; ecancel)
    (hal' 16 (by decide)) fun dm4 hdm4 => ?_
  dsimp only [RegFile.get] at hdm4
  refine reloc_aluBlock_step [(4, .SUB .a3 .x27 .a4), (4, .SLTU .a4 .x27 .a4)]
    hal hfit (by decide) ?_
  ralu_norm
  bind_eq hr5 r5 := u.l5 - b5
  bind_ult hb6e b6 := u.l5, b5
  refine reloc_sw_off (sz := 2) (off := 20) (rs2 := .a3) (rs1 := .a0) (old := old.l5)
    hal hfit (by omega) (by decide) (by dsimp only [RegFile.get]; ecancel)
    (hal' 20 (by decide)) fun dm5 hdm5 => ?_
  dsimp only [RegFile.get] at hdm5
  refine reloc_aluBlock_step
    [(2, .ADD .a4 .a4 .a5), (4, .SUB .a3 .a1 .a4), (4, .SLTU .a4 .a1 .a4)]
    hal hfit (by decide) ?_
  ralu_norm
  bind_eq hd6e d6 := b6 + k
  bind_eq hr6 r6 := u.l6 - d6
  bind_ult hb7e b7 := u.l6, d6
  refine reloc_sw_off (sz := 4) (off := 24) (rs2 := .a3) (rs1 := .a0) (old := old.l6)
    hal hfit (by omega) (by decide) (by dsimp only [RegFile.get]; ecancel)
    (hal' 24 (by decide)) fun dm6 hdm6 => ?_
  dsimp only [RegFile.get] at hdm6
  refine reloc_aluBlock_step [(4, .SUB .a5 .a5 .a4), (2, .ADD .a2 .a2 .a5)] hal hfit (by decide) ?_
  ralu_norm
  bind_eq hd7e d7 := k - b7
  bind_eq hr7 r7 := u.l7 + d7
  refine reloc_sw_off (sz := 2) (off := 28) (rs2 := .a2) (rs1 := .a0) (old := old.l7)
    hal hfit (by omega) (by decide) (by dsimp only [RegFile.get]; ecancel)
    (hal' 28 (by decide)) fun dm7 hdm7 => ?_
  dsimp only [RegFile.get] at hdm7
  refine reloc_ret_step (sz := 4) hal hfit (by omega) (by decide) ?_
  refine .done _ ⟨rfl, rfl, rfl, rfl, ⟨⟨r0, r1, r2, r3, r4, r5, r6, r7⟩, ?_, ?_⟩, ?_⟩
  · have ⟨h0, hc1⟩ := bv32_add_carry_nat u.l0 k
    rw [hr0] at h0 hc1; rw [hc1e] at h0 hc1
    have ⟨h1, hc2⟩ := bv32_add_carry_nat u.l1 c1
    rw [hr1] at h1 hc2; rw [hc2e] at h1 hc2
    have ⟨h2, hc3⟩ := bv32_add_carry_nat u.l2 c2
    rw [hr2] at h2 hc3; rw [hc3e] at h2 hc3
    have hkc3 : c3.toNat ≤ k.toNat := by
      by_cases hk0 : k.toNat = 0
      · have := u.l0.isLt; have := u.l1.isLt; have := u.l2.isLt; omega
      · omega
    have hb3 : b3.toNat = k.toNat - c3.toNat := hb3e ▸ bv32_sub_toNat_of_le hkc3
    have ⟨h3, hb4⟩ := bv32_sub_borrow_nat u.l3 b3
    rw [hr3] at h3; rw [hb4e] at h3 hb4
    have ⟨h4, hb5⟩ := bv32_sub_borrow_nat u.l4 b4
    rw [hr4] at h4; rw [hb5e] at h4 hb5
    have ⟨h5, hb6⟩ := bv32_sub_borrow_nat u.l5 b5
    rw [hr5] at h5; rw [hb6e] at h5 hb6
    have hd6 : d6.toNat = b6.toNat + k.toNat := hd6e ▸ bv32_add_toNat_of_lt (by omega)
    have ⟨h6, hb7⟩ := bv32_sub_borrow_nat u.l6 d6
    rw [hr6] at h6; rw [hb7e] at h6 hb7
    have hkb7 : b7.toNat ≤ k.toNat := by
      by_cases hk0 : k.toNat = 0
      · have := u.l3.isLt; have := u.l4.isLt; have := u.l5.isLt; have := u.l6.isLt; omega
      · omega
    have hd7 : d7.toNat = k.toNat - b7.toNat := hd7e ▸ bv32_sub_toNat_of_le hkb7
    have ⟨h7, _⟩ := bv32_add_carry_nat u.l7 d7
    rw [hr7] at h7
    have hdel : p256Delta = 2 ^ 224 - 2 ^ 192 - 2 ^ 96 + 1 := p256Delta_formula
    have hlt : Fe8.val ⟨r0, r1, r2, r3, r4, r5, r6, r7⟩ < 2 ^ 256 := Fe8.val_lt _
    have hid : Fe8.val ⟨r0, r1, r2, r3, r4, r5, r6, r7⟩ +
        (cond (r7.ult d7) 1#32 0#32).toNat * 2 ^ 256 =
        u.val + k.toNat * p256Delta := by
      dsimp only [Fe8.val]; rw [hdel]; omega
    rw [← hid, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
  · unfold fe8At; dsimp only; ecancel
  · dsimp only [RegFile.get, lazyFoldAddLeak]
    simp only [List.append_assoc, List.cons_append, List.nil_append, BitVec.add_zero]

/-- **Relocatable CT Correctness of `.Llazy_fold_sub_reg` (`lazyFoldSub_spec`):**
exact dual of `lazyFoldAdd_spec`: writes `out` with
`out.val = (u.val + 4 * 2^256 - k.toNat * p256Delta) % 2^256` to `0..28(a0)` for any `k ≤ 4`. -/
theorem lazyFoldSub_spec {subrBase outPtr : BitVec 32} {u old : Fe8} {k : BitVec 32}
    {d : MachineData 32} {R : Mem 32 → Prop} {tr : LeakTrace 32}
    (hal : subrBase.toNat % 2 = 0) (hfit : subrBase.toNat + lazyFoldSubSubr.size ≤ 2 ^ 32)
    (houtAl : isAligned .W32 outPtr = true)
    (hk : k.toNat ≤ 4)
    (ha0 : d.regs.get .a0 = outPtr)
    (hs0 : d.regs.get .s0 = u.l0) (hs1 : d.regs.get .s1 = u.l1)
    (hgp : d.regs.get .gp = u.l2) (htp : d.regs.get .tp = u.l3)
    (hx26 : d.regs.get .x26 = u.l4) (hx27 : d.regs.get .x27 = u.l5)
    (ha1 : d.regs.get .a1 = u.l6) (ha2 : d.regs.get .a2 = u.l7)
    (ha5 : d.regs.get .a5 = k)
    (hmem : d.dmem =⋆ fe8At outPtr old ⋆ R) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x lazyFoldSubSubr subrBase)
      (fun st =>
        st.ms.pc = Int64.ofBitVec (((d.regs.get .ra) &&& ~~~1#32).zeroExtend 64) ∧
        st.ms.data.regs.get .a0 = outPtr ∧
        st.ms.data.regs.get .sp = d.regs.get .sp ∧
        st.ms.data.regs.get .ra = d.regs.get .ra ∧
        (∃ out : Fe8,
          out.val = (u.val + 4 * 2 ^ 256 - k.toNat * p256Delta) % 2 ^ 256 ∧
          st.ms.data.dmem =⋆ fe8At outPtr out ⋆ R) ∧
        st.leak = tr ++ lazyFoldSubLeak subrBase outPtr (d.regs.get .ra))
      ⟨⟨d, pcAt subrBase 0⟩, tr⟩ := by
  rcases d with ⟨rf, dm, csrs⟩
  cases rf
  dsimp only [RegFile.get] at ha0 hs0 hs1 hgp htp hx26 hx27 ha1 ha2 ha5
  rw [ha0, hs0, hs1, hgp, htp, hx26, hx27, ha1, ha2, ha5]
  have hsz92 : lazyFoldSubSubr.size = 92 := by decide
  have hal' : ∀ off, off % 4 = 0 → isAligned .W32 (outPtr + BitVec.ofNat 32 off) = true :=
    fun off hoff => isAligned32_add_const houtAl off hoff
  unfold fe8At at hmem
  refine reloc_aluBlock_step [(4, .SLTU .a4 .s0 .a5), (2, .SUB .s0 .s0 .a5)] hal hfit (by decide) ?_
  ralu_norm
  bind_ult hb1e b1 := u.l0, k
  bind_eq hr0 r0 := u.l0 - k
  refine reloc_sw_off (sz := 2) (off := 0) (rs2 := .s0) (rs1 := .a0) (old := old.l0)
    hal hfit (by omega) (by decide)
    (by dsimp only [RegFile.get]; rw [BitVec.add_zero]; ecancel) (hal' 0 (by decide))
    fun dm0 hdm0 => ?_
  dsimp only [RegFile.get] at hdm0; rw [BitVec.add_zero] at hdm0
  refine reloc_aluBlock_step [(4, .SLTU .a3 .s1 .a4), (2, .SUB .s1 .s1 .a4)] hal hfit (by decide) ?_
  ralu_norm
  bind_ult hb2e b2 := u.l1, b1
  bind_eq hr1 r1 := u.l1 - b1
  refine reloc_sw_off (sz := 2) (off := 4) (rs2 := .s1) (rs1 := .a0) (old := old.l1)
    hal hfit (by omega) (by decide) (by dsimp only [RegFile.get]; ecancel)
    (hal' 4 (by decide)) fun dm1 hdm1 => ?_
  dsimp only [RegFile.get] at hdm1
  refine reloc_aluBlock_step
    [(4, .SLTU .a4 .gp .a3), (4, .SUB .gp .gp .a3), (4, .SUB .a4 .a5 .a4)] hal hfit (by decide) ?_
  ralu_norm
  bind_ult hb3e b3 := u.l2, b2
  bind_eq hr2 r2 := u.l2 - b2
  bind_eq hc3e c3 := k - b3
  refine reloc_sw_off (sz := 4) (off := 8) (rs2 := .gp) (rs1 := .a0) (old := old.l2)
    hal hfit (by omega) (by decide) (by dsimp only [RegFile.get]; ecancel)
    (hal' 8 (by decide)) fun dm2 hdm2 => ?_
  dsimp only [RegFile.get] at hdm2
  refine reloc_aluBlock_step [(4, .ADD .a3 .tp .a4), (4, .SLTU .a4 .a3 .a4)] hal hfit (by decide) ?_
  ralu_norm
  bind_eq hr3 r3 := u.l3 + c3
  bind_ult hc4e c4 := r3, c3
  refine reloc_sw_off (sz := 4) (off := 12) (rs2 := .a3) (rs1 := .a0) (old := old.l3)
    hal hfit (by omega) (by decide) (by dsimp only [RegFile.get]; ecancel)
    (hal' 12 (by decide)) fun dm3 hdm3 => ?_
  dsimp only [RegFile.get] at hdm3
  refine reloc_aluBlock_step [(4, .ADD .a3 .x26 .a4), (4, .SLTU .a4 .a3 .a4)]
    hal hfit (by decide) ?_
  ralu_norm
  bind_eq hr4 r4 := u.l4 + c4
  bind_ult hc5e c5 := r4, c4
  refine reloc_sw_off (sz := 4) (off := 16) (rs2 := .a3) (rs1 := .a0) (old := old.l4)
    hal hfit (by omega) (by decide) (by dsimp only [RegFile.get]; ecancel)
    (hal' 16 (by decide)) fun dm4 hdm4 => ?_
  dsimp only [RegFile.get] at hdm4
  refine reloc_aluBlock_step [(4, .ADD .a3 .x27 .a4), (4, .SLTU .a4 .a3 .a4)]
    hal hfit (by decide) ?_
  ralu_norm
  bind_eq hr5 r5 := u.l5 + c5
  bind_ult hc6e c6 := r5, c5
  refine reloc_sw_off (sz := 2) (off := 20) (rs2 := .a3) (rs1 := .a0) (old := old.l5)
    hal hfit (by omega) (by decide) (by dsimp only [RegFile.get]; ecancel)
    (hal' 20 (by decide)) fun dm5 hdm5 => ?_
  dsimp only [RegFile.get] at hdm5
  refine reloc_aluBlock_step
    [(2, .ADD .a4 .a4 .a5), (4, .ADD .a3 .a1 .a4), (4, .SLTU .a4 .a3 .a4)] hal hfit (by decide) ?_
  ralu_norm
  bind_eq hd6e d6 := c6 + k
  bind_eq hr6 r6 := u.l6 + d6
  bind_ult hc7e c7 := r6, d6
  refine reloc_sw_off (sz := 4) (off := 24) (rs2 := .a3) (rs1 := .a0) (old := old.l6)
    hal hfit (by omega) (by decide) (by dsimp only [RegFile.get]; ecancel)
    (hal' 24 (by decide)) fun dm6 hdm6 => ?_
  dsimp only [RegFile.get] at hdm6
  refine reloc_aluBlock_step [(4, .SUB .a4 .a4 .a5), (2, .ADD .a2 .a2 .a4)] hal hfit (by decide) ?_
  ralu_norm
  bind_eq hd7e d7 := c7 - k
  bind_eq hr7 r7 := u.l7 + d7
  refine reloc_sw_off (sz := 2) (off := 28) (rs2 := .a2) (rs1 := .a0) (old := old.l7)
    hal hfit (by omega) (by decide) (by dsimp only [RegFile.get]; ecancel)
    (hal' 28 (by decide)) fun dm7 hdm7 => ?_
  dsimp only [RegFile.get] at hdm7
  refine reloc_ret_step (sz := 4) hal hfit (by omega) (by decide) ?_
  refine .done _ ⟨rfl, rfl, rfl, rfl, ⟨⟨r0, r1, r2, r3, r4, r5, r6, r7⟩, ?_, ?_⟩, ?_⟩
  · have ⟨h0, hb1⟩ := bv32_sub_borrow_nat u.l0 k
    rw [hr0] at h0; rw [hb1e] at h0 hb1
    have ⟨h1, hb2⟩ := bv32_sub_borrow_nat u.l1 b1
    rw [hr1] at h1; rw [hb2e] at h1 hb2
    have ⟨h2, hb3⟩ := bv32_sub_borrow_nat u.l2 b2
    rw [hr2] at h2; rw [hb3e] at h2 hb3
    have hkb3 : b3.toNat ≤ k.toNat := by
      by_cases hk0 : k.toNat = 0
      · have := u.l0.isLt; have := u.l1.isLt; have := u.l2.isLt; omega
      · omega
    have hc3 : c3.toNat = k.toNat - b3.toNat := hc3e ▸ bv32_sub_toNat_of_le hkb3
    have ⟨h3, hc4⟩ := bv32_add_carry_nat u.l3 c3
    rw [hr3] at h3 hc4; rw [hc4e] at h3 hc4
    have ⟨h4, hc5⟩ := bv32_add_carry_nat u.l4 c4
    rw [hr4] at h4 hc5; rw [hc5e] at h4 hc5
    have ⟨h5, hc6⟩ := bv32_add_carry_nat u.l5 c5
    rw [hr5] at h5 hc6; rw [hc6e] at h5 hc6
    have hd6 : d6.toNat = c6.toNat + k.toNat := hd6e ▸ bv32_add_toNat_of_lt (by omega)
    have ⟨h6, hc7⟩ := bv32_add_carry_nat u.l6 d6
    rw [hr6] at h6 hc7; rw [hc7e] at h6 hc7
    have hkc7 : c7.toNat ≤ k.toNat := by
      by_cases hk0 : k.toNat = 0
      · have := u.l3.isLt; have := u.l4.isLt; have := u.l5.isLt; have := u.l6.isLt; omega
      · omega
    have hr7_sub : r7 = u.l7 - (k - c7) := by
      rw [← hr7, ← hd7e]; grind
    have hkd : (k - c7).toNat = k.toNat - c7.toNat := bv32_sub_toNat_of_le hkc7
    have ⟨h7, _⟩ := bv32_sub_borrow_nat u.l7 (k - c7)
    rw [← hr7_sub, hkd] at h7
    have hdel : p256Delta = 2 ^ 224 - 2 ^ 192 - 2 ^ 96 + 1 := p256Delta_formula
    have hlt : Fe8.val ⟨r0, r1, r2, r3, r4, r5, r6, r7⟩ < 2 ^ 256 := Fe8.val_lt _
    have hid : Fe8.val ⟨r0, r1, r2, r3, r4, r5, r6, r7⟩ + k.toNat * p256Delta =
        u.val + (cond (u.l7.ult (k - c7)) 1#32 0#32).toNat * 2 ^ 256 := by
      dsimp only [Fe8.val]; rw [hdel]; omega
    have hmod : (u.val + 4 * 2 ^ 256 - k.toNat * p256Delta) =
        Fe8.val ⟨r0, r1, r2, r3, r4, r5, r6, r7⟩ +
          (4 - (cond (u.l7.ult (k - c7)) 1#32 0#32).toNat) * 2 ^ 256 := by
      have hb7 : (cond (u.l7.ult (k - c7)) 1#32 0#32).toNat ≤ 1 := by
        cases u.l7.ult (k - c7) <;> decide
      omega
    rw [hmod, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
  · unfold fe8At; dsimp only; ecancel
  · dsimp only [RegFile.get, lazyFoldSubLeak]
    simp only [List.append_assoc, List.cons_append, List.nil_append, BitVec.add_zero]

/-! ### `SubImageAt` Certificates for `.Llazy_fold_add_reg` & `.Llazy_fold_sub_reg` -/

theorem lazyFoldAdd_subimage_4core_c0 :
    SubImageAt (bioImageBytes p256_4core_c0) lazyFoldAddSubr 0#32 0x164#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)
theorem lazyFoldAdd_subimage_4core_c1 :
    SubImageAt (bioImageBytes p256_4core_c1) lazyFoldAddSubr 0#32 0x164#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)
theorem lazyFoldAdd_subimage_4core_c2 :
    SubImageAt (bioImageBytes p256_4core_c2) lazyFoldAddSubr 0#32 0x164#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)
theorem lazyFoldAdd_subimage_4core_c3 :
    SubImageAt (bioImageBytes p256_4core_c3) lazyFoldAddSubr 0#32 0x164#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)
theorem lazyFoldAdd_subimage_3core_c0 :
    SubImageAt (bioImageBytes p256_3core_c0) lazyFoldAddSubr 0#32 0x150#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)
theorem lazyFoldAdd_subimage_3core_c1 :
    SubImageAt (bioImageBytes p256_3core_c1) lazyFoldAddSubr 0#32 0x150#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)
theorem lazyFoldAdd_subimage_xyzz_kg :
    SubImageAt (bioImageBytes p256_1core_xyzz_kg) lazyFoldAddSubr 0#32 0x17c#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)
theorem lazyFoldAdd_subimage_xyzz_ecdsa :
    SubImageAt (bioImageBytes p256_1core_xyzz_ecdsa) lazyFoldAddSubr 0#32 0x174#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)
theorem lazyFoldAdd_subimage_ecdh_1core :
    SubImageAt (bioImageBytes p256_ecdh_1core) lazyFoldAddSubr 0#32 0x88c#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)
theorem lazyFoldAdd_subimage_ecdh_3core_c0 :
    SubImageAt (bioImageBytes p256_ecdh_3core_c0) lazyFoldAddSubr 0#32 0x008#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)
theorem lazyFoldAdd_subimage_ecdh_3core_c1 :
    SubImageAt (bioImageBytes p256_ecdh_3core_c1) lazyFoldAddSubr 0#32 0x008#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)
theorem lazyFoldAdd_subimage_ecdh_3core_c2 :
    SubImageAt (bioImageBytes p256_ecdh_3core_c2) lazyFoldAddSubr 0#32 0x008#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)
theorem lazyFoldAdd_subimage_ecdh_4core_c0 :
    SubImageAt (bioImageBytes p256_ecdh_4core_c0) lazyFoldAddSubr 0#32 0x48c#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)
theorem lazyFoldAdd_subimage_ecdh_4core_c1 :
    SubImageAt (bioImageBytes p256_ecdh_4core_c1) lazyFoldAddSubr 0#32 0x424#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)
theorem lazyFoldAdd_subimage_ecdh_4core_c2 :
    SubImageAt (bioImageBytes p256_ecdh_4core_c2) lazyFoldAddSubr 0#32 0x228#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)
theorem lazyFoldAdd_subimage_ecdh_4core_c3 :
    SubImageAt (bioImageBytes p256_ecdh_4core_c3) lazyFoldAddSubr 0#32 0x44c#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)
theorem lazyFoldAdd_subimage_verify_1core :
    SubImageAt (bioImageBytes p256_verify_1core) lazyFoldAddSubr 0#32 0x008#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)

theorem lazyFoldSub_subimage_xyzz_kg :
    SubImageAt (bioImageBytes p256_1core_xyzz_kg) lazyFoldSubSubr 0#32 0x1d8#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)
theorem lazyFoldSub_subimage_ecdh_1core :
    SubImageAt (bioImageBytes p256_ecdh_1core) lazyFoldSubSubr 0#32 0x8e8#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)
theorem lazyFoldSub_subimage_ecdh_3core_c0 :
    SubImageAt (bioImageBytes p256_ecdh_3core_c0) lazyFoldSubSubr 0#32 0x064#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)
theorem lazyFoldSub_subimage_ecdh_3core_c1 :
    SubImageAt (bioImageBytes p256_ecdh_3core_c1) lazyFoldSubSubr 0#32 0x064#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)
theorem lazyFoldSub_subimage_ecdh_3core_c2 :
    SubImageAt (bioImageBytes p256_ecdh_3core_c2) lazyFoldSubSubr 0#32 0x064#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)
theorem lazyFoldSub_subimage_ecdh_4core_c0 :
    SubImageAt (bioImageBytes p256_ecdh_4core_c0) lazyFoldSubSubr 0#32 0x4e8#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)
theorem lazyFoldSub_subimage_ecdh_4core_c1 :
    SubImageAt (bioImageBytes p256_ecdh_4core_c1) lazyFoldSubSubr 0#32 0x480#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)
theorem lazyFoldSub_subimage_ecdh_4core_c2 :
    SubImageAt (bioImageBytes p256_ecdh_4core_c2) lazyFoldSubSubr 0#32 0x284#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)
theorem lazyFoldSub_subimage_ecdh_4core_c3 :
    SubImageAt (bioImageBytes p256_ecdh_4core_c3) lazyFoldSubSubr 0#32 0x4a8#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)
theorem lazyFoldSub_subimage_verify_1core :
    SubImageAt (bioImageBytes p256_verify_1core) lazyFoldSubSubr 0#32 0x064#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)

/-! ## 2. Shared Constant-Time Conditional Negation (`fe_cneg_p`, 84 B, 12 binaries!) -/

/-- Exact 84-byte `fe_cneg_p` halfword slice shared byte-for-byte across **12** P-256 BIO
binaries (`4core_c0..3`, `3core_c0..2`, `1core_xyzz_kg`, `ecdh_3core_c1..2`, `ecdh_4core_c1..2`). -/
noncomputable def feCnegPHws : List (BitVec 16) :=
  bioSliceHws p256_4core_c0 0x624 0x678

/-- Standalone 84-byte `fe_cneg_p` image. -/
noncomputable def feCnegPSubr : ByteArray :=
  bioHalfwordsToBytes feCnegPHws

/-- Public `CtProfile.bao1x` leakage trace of `fe_cneg_p` (no secret dependence on `neg`/`x`). -/
noncomputable def feCnegPLeak (base outPtr xPtr ra : BitVec 32) : LeakTrace 32 :=
  [.fetch base 4,
   .fetch (base + 4#32) 2, .load xPtr .W32, .fetch (base + 6#32) 2,
   .fetch (base + 8#32) 2, .store outPtr .W32,
   .fetch (base + 10#32) 2, .load (xPtr + 4#32) .W32, .fetch (base + 12#32) 2,
   .fetch (base + 14#32) 2, .store (outPtr + 4#32) .W32,
   .fetch (base + 16#32) 2, .load (xPtr + 8#32) .W32, .fetch (base + 18#32) 2,
   .fetch (base + 20#32) 2, .store (outPtr + 8#32) .W32,
   .fetch (base + 22#32) 2, .load (xPtr + 12#32) .W32, .fetch (base + 24#32) 2,
   .fetch (base + 26#32) 2, .fetch (base + 28#32) 2, .store (outPtr + 12#32) .W32,
   .fetch (base + 30#32) 2, .load (xPtr + 16#32) .W32, .fetch (base + 32#32) 4,
   .fetch (base + 36#32) 2, .fetch (base + 38#32) 2, .fetch (base + 40#32) 2,
   .store (outPtr + 16#32) .W32,
   .fetch (base + 42#32) 2, .load (xPtr + 20#32) .W32, .fetch (base + 44#32) 4,
   .fetch (base + 48#32) 2, .fetch (base + 50#32) 2, .fetch (base + 52#32) 2,
   .store (outPtr + 20#32) .W32,
   .fetch (base + 54#32) 2, .load (xPtr + 24#32) .W32, .fetch (base + 56#32) 4,
   .fetch (base + 60#32) 2, .fetch (base + 62#32) 2, .fetch (base + 64#32) 2,
   .fetch (base + 66#32) 2, .store (outPtr + 24#32) .W32,
   .fetch (base + 68#32) 4, .fetch (base + 72#32) 2, .load (xPtr + 28#32) .W32,
   .fetch (base + 74#32) 2, .fetch (base + 76#32) 2, .fetch (base + 78#32) 2,
   .fetch (base + 80#32) 2, .store (outPtr + 28#32) .W32,
   .fetch (base + 82#32) 2, .jalr (ra &&& ~~~1#32)]

private theorem bv32_xor_neg1 (v : BitVec 32) :
    (v ^^^ (0#32 - 1#32)).toNat = 2 ^ 32 - 1 - v.toNat := by
  have h1 : v ^^^ (0#32 - 1#32) = ~~~v := by
    change v ^^^ BitVec.allOnes 32 = ~~~v
    exact BitVec.xor_allOnes
  rw [h1, BitVec.toNat_not]

/-- **Relocatable CT Correctness of `fe_cneg_p` (`feCnegP_spec`):**
for ANY aligned `subrBase`, ANY `x : Fe8` with `x.val < p256` (strict canonical input, e.g. from
comb lookup tables) and `neg ∈ {0, 1}` in `a2`, computes `out.val = feCnegP x.val neg`
(equals `x.val` when `neg = 0`, and `p256 - x.val` when `neg = 1`, or `p256` if `x.val = 0`),
with `out.val < 2^256`,
`(out.val : Int) % p256 = (if neg = 1 then -(x.val : Int) else x.val) % p256`,
preserves `a0`/`sp`/`ra`, and emits exact secret-independent `CtProfile.bao1x` leakage. -/
theorem feCnegP_spec {subrBase outPtr xPtr neg : BitVec 32} {x old : Fe8}
    {d : MachineData 32} {R : Mem 32 → Prop} {tr : LeakTrace 32}
    (hal : subrBase.toNat % 2 = 0) (hfit : subrBase.toNat + feCnegPSubr.size ≤ 2 ^ 32)
    (houtAl : isAligned .W32 outPtr = true) (hxAl : isAligned .W32 xPtr = true)
    (hneg : neg = 0#32 ∨ neg = 1#32) (hxLt : x.val < p256)
    (ha0 : d.regs.get .a0 = outPtr) (ha1 : d.regs.get .a1 = xPtr) (ha2 : d.regs.get .a2 = neg)
    (hmem : d.dmem =⋆ fe8At outPtr old ⋆ fe8At xPtr x ⋆ R) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x feCnegPSubr subrBase)
      (fun st =>
        st.ms.pc = Int64.ofBitVec (((d.regs.get .ra) &&& ~~~1#32).zeroExtend 64) ∧
        st.ms.data.regs.get .a0 = outPtr ∧
        st.ms.data.regs.get .sp = d.regs.get .sp ∧
        st.ms.data.regs.get .ra = d.regs.get .ra ∧
        (∃ out : Fe8,
          out.val = (if neg = 1#32 then p256 - x.val else x.val) ∧
          (out.val : Int) % (p256 : Int) =
            (if neg = 1#32 then -(x.val : Int) else (x.val : Int)) % (p256 : Int) ∧
          st.ms.data.dmem =⋆ fe8At outPtr out ⋆ fe8At xPtr x ⋆ R) ∧
        st.leak = tr ++ feCnegPLeak subrBase outPtr xPtr (d.regs.get .ra))
      ⟨⟨d, pcAt subrBase 0⟩, tr⟩ := by
  rcases d with ⟨rf, dm, csrs⟩
  cases rf
  dsimp only [RegFile.get] at ha0 ha1 ha2
  rw [ha0, ha1, ha2]
  have hsz84 : feCnegPSubr.size = 84 := by decide
  have halo : ∀ off, off % 4 = 0 → isAligned .W32 (outPtr + BitVec.ofNat 32 off) = true :=
    fun off hoff => isAligned32_add_const houtAl off hoff
  have halx : ∀ off, off % 4 = 0 → isAligned .W32 (xPtr + BitVec.ofNat 32 off) = true :=
    fun off hoff => isAligned32_add_const hxAl off hoff
  unfold fe8At at hmem
  refine reloc_aluBlock_step [(4, .SUB .s0 .x0 .a2)] hal hfit (by decide) ?_
  ralu_norm
  bind_eq hmask mask := 0#32 - neg
  -- L0
  refine reloc_lw_off (sz := 2) (off := 0) (rd := .a3) (rs1 := .a1) (v := x.l0)
    hal hfit (by omega) (by decide)
    (by dsimp only [RegFile.get]; rw [BitVec.add_zero]; ecancel) (halx 0 (by decide)) ?_
  refine reloc_aluBlock_step [(2, .XOR .a3 .a3 .s0)] hal hfit (by decide) ?_
  ralu_norm
  bind_eq hr0 r0 := x.l0 ^^^ mask
  refine reloc_sw_off (sz := 2) (off := 0) (rs2 := .a3) (rs1 := .a0) (old := old.l0)
    hal hfit (by omega) (by decide)
    (by dsimp only [RegFile.get]; rw [BitVec.add_zero]; ecancel) (halo 0 (by decide))
    fun dm0 hdm0 => ?_
  dsimp only [RegFile.get] at hdm0; rw [BitVec.add_zero] at hdm0
  -- L1
  refine reloc_lw_off (sz := 2) (off := 4) (rd := .a3) (rs1 := .a1) (v := x.l1)
    hal hfit (by omega) (by decide) (by dsimp only [RegFile.get]; ecancel) (halx 4 (by decide)) ?_
  refine reloc_aluBlock_step [(2, .XOR .a3 .a3 .s0)] hal hfit (by decide) ?_
  ralu_norm
  bind_eq hr1 r1 := x.l1 ^^^ mask
  refine reloc_sw_off (sz := 2) (off := 4) (rs2 := .a3) (rs1 := .a0) (old := old.l1)
    hal hfit (by omega) (by decide) (by dsimp only [RegFile.get]; ecancel)
    (halo 4 (by decide)) fun dm1 hdm1 => ?_
  dsimp only [RegFile.get] at hdm1
  -- L2
  refine reloc_lw_off (sz := 2) (off := 8) (rd := .a3) (rs1 := .a1) (v := x.l2)
    hal hfit (by omega) (by decide) (by dsimp only [RegFile.get]; ecancel) (halx 8 (by decide)) ?_
  refine reloc_aluBlock_step [(2, .XOR .a3 .a3 .s0)] hal hfit (by decide) ?_
  ralu_norm
  bind_eq hr2 r2 := x.l2 ^^^ mask
  refine reloc_sw_off (sz := 2) (off := 8) (rs2 := .a3) (rs1 := .a0) (old := old.l2)
    hal hfit (by omega) (by decide) (by dsimp only [RegFile.get]; ecancel)
    (halo 8 (by decide)) fun dm2 hdm2 => ?_
  dsimp only [RegFile.get] at hdm2
  -- L3
  refine reloc_lw_off (sz := 2) (off := 12) (rd := .a3) (rs1 := .a1) (v := x.l3)
    hal hfit (by omega) (by decide) (by dsimp only [RegFile.get]; ecancel) (halx 12 (by decide)) ?_
  refine reloc_aluBlock_step [(2, .XOR .a3 .a3 .s0), (2, .ADD .a3 .a3 .a2)] hal hfit (by decide) ?_
  ralu_norm
  bind_eq hx3m x3m := x.l3 ^^^ mask
  bind_eq hr3 r3 := x3m + neg
  refine reloc_sw_off (sz := 2) (off := 12) (rs2 := .a3) (rs1 := .a0) (old := old.l3)
    hal hfit (by omega) (by decide) (by dsimp only [RegFile.get]; ecancel)
    (halo 12 (by decide)) fun dm3 hdm3 => ?_
  dsimp only [RegFile.get] at hdm3
  -- L4
  refine reloc_lw_off (sz := 2) (off := 16) (rd := .a5) (rs1 := .a1) (v := x.l4)
    hal hfit (by omega) (by decide) (by dsimp only [RegFile.get]; ecancel) (halx 16 (by decide)) ?_
  refine reloc_aluBlock_step
    [(4, .SLTU .a4 .a3 .a2), (2, .XOR .a5 .a5 .s0), (2, .ADD .a5 .a5 .a4)] hal hfit (by decide) ?_
  ralu_norm
  bind_ult hc4e c4 := r3, neg
  bind_eq hx4m x4m := x.l4 ^^^ mask
  bind_eq hr4 r4 := x4m + c4
  refine reloc_sw_off (sz := 2) (off := 16) (rs2 := .a5) (rs1 := .a0) (old := old.l4)
    hal hfit (by omega) (by decide) (by dsimp only [RegFile.get]; ecancel)
    (halo 16 (by decide)) fun dm4 hdm4 => ?_
  dsimp only [RegFile.get] at hdm4
  -- L5
  refine reloc_lw_off (sz := 2) (off := 20) (rd := .a3) (rs1 := .a1) (v := x.l5)
    hal hfit (by omega) (by decide) (by dsimp only [RegFile.get]; ecancel) (halx 20 (by decide)) ?_
  refine reloc_aluBlock_step
    [(4, .SLTU .a4 .a5 .a4), (2, .XOR .a3 .a3 .s0), (2, .ADD .a3 .a3 .a4)] hal hfit (by decide) ?_
  ralu_norm
  bind_ult hc5e c5 := r4, c4
  bind_eq hx5m x5m := x.l5 ^^^ mask
  bind_eq hr5 r5 := x5m + c5
  refine reloc_sw_off (sz := 2) (off := 20) (rs2 := .a3) (rs1 := .a0) (old := old.l5)
    hal hfit (by omega) (by decide) (by dsimp only [RegFile.get]; ecancel)
    (halo 20 (by decide)) fun dm5 hdm5 => ?_
  dsimp only [RegFile.get] at hdm5
  -- L6
  refine reloc_lw_off (sz := 2) (off := 24) (rd := .a5) (rs1 := .a1) (v := x.l6)
    hal hfit (by omega) (by decide) (by dsimp only [RegFile.get]; ecancel) (halx 24 (by decide)) ?_
  refine reloc_aluBlock_step
    [(4, .SLTU .a4 .a3 .a4), (2, .ADD .a4 .a4 .a2), (2, .XOR .a5 .a5 .s0), (2, .ADD .a5 .a5 .a4)]
    hal hfit (by decide) ?_
  ralu_norm
  bind_ult hc6e c6 := r5, c5
  bind_eq hd6e d6 := c6 + neg
  bind_eq hx6m x6m := x.l6 ^^^ mask
  bind_eq hr6 r6 := x6m + d6
  refine reloc_sw_off (sz := 2) (off := 24) (rs2 := .a5) (rs1 := .a0) (old := old.l6)
    hal hfit (by omega) (by decide) (by dsimp only [RegFile.get]; ecancel)
    (halo 24 (by decide)) fun dm6 hdm6 => ?_
  dsimp only [RegFile.get] at hdm6
  -- L7
  refine reloc_aluBlock_step [(4, .SLTU .a4 .a5 .a4)] hal hfit (by decide) ?_
  ralu_norm
  bind_ult hc7e c7 := r6, d6
  refine reloc_lw_off (sz := 2) (off := 28) (rd := .a3) (rs1 := .a1) (v := x.l7)
    hal hfit (by omega) (by decide) (by dsimp only [RegFile.get]; ecancel) (halx 28 (by decide)) ?_
  refine reloc_aluBlock_step
    [(2, .SUB .a2 .a2 .a4), (2, .XOR .a3 .a3 .s0), (2, .SUB .a3 .a3 .a2)] hal hfit (by decide) ?_
  ralu_norm
  bind_eq hb7e b7 := neg - c7
  bind_eq hx7m x7m := x.l7 ^^^ mask
  bind_eq hr7 r7 := x7m - b7
  refine reloc_sw_off (sz := 2) (off := 28) (rs2 := .a3) (rs1 := .a0) (old := old.l7)
    hal hfit (by omega) (by decide) (by dsimp only [RegFile.get]; ecancel)
    (halo 28 (by decide)) fun dm7 hdm7 => ?_
  dsimp only [RegFile.get] at hdm7
  refine reloc_ret_step (sz := 2) hal hfit (by omega) (by decide) ?_
  have hvalEq : Fe8.val ⟨r0, r1, r2, r3, r4, r5, r6, r7⟩ =
      if neg = 1#32 then p256 - x.val else x.val := by
    rcases hneg with rfl | rfl
    · have hm0 : mask = 0#32 := by rw [← hmask]; decide
      subst hm0
      have e0 : r0 = x.l0 := by rw [← hr0]; grind
      have e1 : r1 = x.l1 := by rw [← hr1]; grind
      have e2 : r2 = x.l2 := by rw [← hr2]; grind
      have e3m : x3m = x.l3 := by rw [← hx3m]; grind
      have e3 : r3 = x.l3 := by rw [← hr3, e3m]; grind
      have ec4 : c4 = 0#32 := by rw [← hc4e, e3]; simp [BitVec.ult]
      have e4m : x4m = x.l4 := by rw [← hx4m]; grind
      have e4 : r4 = x.l4 := by rw [← hr4, e4m, ec4]; grind
      have ec5 : c5 = 0#32 := by rw [← hc5e, e4, ec4]; simp [BitVec.ult]
      have e5m : x5m = x.l5 := by rw [← hx5m]; grind
      have e5 : r5 = x.l5 := by rw [← hr5, e5m, ec5]; grind
      have ec6 : c6 = 0#32 := by rw [← hc6e, e5, ec5]; simp [BitVec.ult]
      have ed6 : d6 = 0#32 := by rw [← hd6e, ec6]; decide
      have e6m : x6m = x.l6 := by rw [← hx6m]; grind
      have e6 : r6 = x.l6 := by rw [← hr6, e6m, ed6]; grind
      have ec7 : c7 = 0#32 := by rw [← hc7e, e6, ed6]; simp [BitVec.ult]
      have eb7 : b7 = 0#32 := by rw [← hb7e, ec7]; decide
      have e7m : x7m = x.l7 := by rw [← hx7m]; grind
      have e7 : r7 = x.l7 := by rw [← hr7, e7m, eb7]; grind
      simp [e0, e1, e2, e3, e4, e5, e6, e7, Fe8.val]
    · have hm1 : mask = 0#32 - 1#32 := hmask.symm
      rw [hm1] at hr0 hr1 hr2 hx3m hx4m hx5m hx6m hx7m
      have n0 : r0.toNat = 2 ^ 32 - 1 - x.l0.toNat := hr0 ▸ bv32_xor_neg1 x.l0
      have n1 : r1.toNat = 2 ^ 32 - 1 - x.l1.toNat := hr1 ▸ bv32_xor_neg1 x.l1
      have n2 : r2.toNat = 2 ^ 32 - 1 - x.l2.toNat := hr2 ▸ bv32_xor_neg1 x.l2
      have n3m : x3m.toNat = 2 ^ 32 - 1 - x.l3.toNat := hx3m ▸ bv32_xor_neg1 x.l3
      have n4m : x4m.toNat = 2 ^ 32 - 1 - x.l4.toNat := hx4m ▸ bv32_xor_neg1 x.l4
      have n5m : x5m.toNat = 2 ^ 32 - 1 - x.l5.toNat := hx5m ▸ bv32_xor_neg1 x.l5
      have n6m : x6m.toNat = 2 ^ 32 - 1 - x.l6.toNat := hx6m ▸ bv32_xor_neg1 x.l6
      have n7m : x7m.toNat = 2 ^ 32 - 1 - x.l7.toNat := hx7m ▸ bv32_xor_neg1 x.l7
      have ⟨h3, hc4⟩ := bv32_add_carry_nat x3m 1#32
      rw [hr3] at h3 hc4; rw [hc4e] at h3 hc4; simp only [BitVec.toNat_ofNat] at h3
      have ⟨h4, hc5⟩ := bv32_add_carry_nat x4m c4
      rw [hr4] at h4 hc5; rw [hc5e] at h4 hc5
      have ⟨h5, hc6⟩ := bv32_add_carry_nat x5m c5
      rw [hr5] at h5 hc6; rw [hc6e] at h5 hc6
      have hd6 : d6.toNat = c6.toNat + 1 := by
        have := bv32_add_toNat_of_lt (a := c6) (b := 1#32) (by simp; omega)
        rw [hd6e, BitVec.toNat_ofNat] at this; exact this
      have ⟨h6, hc7⟩ := bv32_add_carry_nat x6m d6
      rw [hr6] at h6 hc7; rw [hc7e] at h6 hc7
      have hb7 : b7.toNat = 1 - c7.toNat := by
        have := bv32_sub_toNat_of_le (a := 1#32) (b := c7) (by simp; omega)
        rw [hb7e, BitVec.toNat_ofNat] at this; exact this
      have hp : p256 = 2 ^ 256 - 2 ^ 224 + 2 ^ 192 + 2 ^ 96 - 1 := p256_formula
      have hle7 : b7.toNat ≤ x7m.toNat := by
        have := x.l0.isLt; have := x.l1.isLt; have := x.l2.isLt; have := x.l3.isLt
        have := x.l4.isLt; have := x.l5.isLt; have := x.l6.isLt; have := x.l7.isLt
        dsimp only [Fe8.val] at hxLt; omega
      have nr7 : r7.toNat = x7m.toNat - b7.toNat := hr7 ▸ bv32_sub_toNat_of_le hle7
      simp only [↓reduceIte, Fe8.val]
      have := x.l0.isLt; have := x.l1.isLt; have := x.l2.isLt; have := x.l3.isLt
      have := x.l4.isLt; have := x.l5.isLt; have := x.l6.isLt; have := x.l7.isLt
      dsimp only [Fe8.val] at hxLt; omega
  refine .done _ ⟨rfl, rfl, rfl, rfl, ⟨⟨r0, r1, r2, r3, r4, r5, r6, r7⟩, hvalEq, ?_, ?_⟩, ?_⟩
  · rw [hvalEq]
    rcases hneg with rfl | rfl
    · rfl
    · simp only [↓reduceIte, Int.natCast_sub (Nat.le_of_lt hxLt)]
      rw [show (p256 : Int) - (x.val : Int) = -(x.val : Int) + (p256 : Int) by omega,
        Int.add_emod_right]
  · unfold fe8At; dsimp only; ecancel
  · dsimp only [RegFile.get, feCnegPLeak]
    simp only [List.append_assoc, List.cons_append, List.nil_append, BitVec.add_zero]

/-! ### `SubImageAt` Certificates for `fe_cneg_p` (12 Binaries!) -/

theorem feCnegP_subimage_4core_c0 :
    SubImageAt (bioImageBytes p256_4core_c0) feCnegPSubr 0#32 0x624#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)
theorem feCnegP_subimage_4core_c1 :
    SubImageAt (bioImageBytes p256_4core_c1) feCnegPSubr 0#32 0x5fc#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)
theorem feCnegP_subimage_4core_c2 :
    SubImageAt (bioImageBytes p256_4core_c2) feCnegPSubr 0#32 0x518#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)
theorem feCnegP_subimage_4core_c3 :
    SubImageAt (bioImageBytes p256_4core_c3) feCnegPSubr 0#32 0x518#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)
theorem feCnegP_subimage_3core_c0 :
    SubImageAt (bioImageBytes p256_3core_c0) feCnegPSubr 0#32 0x610#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)
theorem feCnegP_subimage_3core_c1 :
    SubImageAt (bioImageBytes p256_3core_c1) feCnegPSubr 0#32 0x618#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)
theorem feCnegP_subimage_3core_c2 :
    SubImageAt (bioImageBytes p256_3core_c2) feCnegPSubr 0#32 0x3d4#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)
theorem feCnegP_subimage_xyzz_kg :
    SubImageAt (bioImageBytes p256_1core_xyzz_kg) feCnegPSubr 0#32 0x67c#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)
theorem feCnegP_subimage_ecdh_3core_c1 :
    SubImageAt (bioImageBytes p256_ecdh_3core_c1) feCnegPSubr 0#32 0x28c#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)
theorem feCnegP_subimage_ecdh_3core_c2 :
    SubImageAt (bioImageBytes p256_ecdh_3core_c2) feCnegPSubr 0#32 0x1d8#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)
theorem feCnegP_subimage_ecdh_4core_c1 :
    SubImageAt (bioImageBytes p256_ecdh_4core_c1) feCnegPSubr 0#32 0x6a8#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)
theorem feCnegP_subimage_ecdh_4core_c2 :
    SubImageAt (bioImageBytes p256_ecdh_4core_c2) feCnegPSubr 0#32 0x338#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)

/-! ## 3. Shared Canonical Field Freeze (`fe_freeze`, 84 B body + tail-jump, 7 binaries!) -/

/-- Exact 84-byte `fe_freeze` body halfwords shared byte-for-byte across **7** P-256 BIO
binaries (`ecdh_1core`, `ecdh_3core_c0..2`, `ecdh_4core_c1..3`). -/
noncomputable def feFreezeBodyHws : List (BitVec 16) :=
  bioSliceHws p256_ecdh_3core_c0 0x244 0x298

/-- Standalone 84-byte `fe_freeze` body image (followed by 4B `j .Llazy_fold_add_reg`). -/
noncomputable def feFreezeBodySubr : ByteArray :=
  bioHalfwordsToBytes feFreezeBodyHws

/-- Public `CtProfile.bao1x` leakage trace of the 84-byte `fe_freeze` body. -/
noncomputable def feFreezeBodyLeak (base xPtr : BitVec 32) : LeakTrace 32 :=
  [.fetch base 2, .load xPtr .W32,
   .fetch (base + 2#32) 2, .load (xPtr + 4#32) .W32,
   .fetch (base + 4#32) 4, .load (xPtr + 8#32) .W32,
   .fetch (base + 8#32) 4, .load (xPtr + 12#32) .W32,
   .fetch (base + 12#32) 2, .load (xPtr + 20#32) .W32,
   .fetch (base + 14#32) 2,
   .fetch (base + 16#32) 4, .load (xPtr + 16#32) .W32,
   .fetch (base + 20#32) 2, .load (xPtr + 28#32) .W32,
   .fetch (base + 22#32) 2, .load (xPtr + 24#32) .W32,
   .fetch (base + 24#32) 4, .fetch (base + 28#32) 4, .fetch (base + 32#32) 4,
   .fetch (base + 36#32) 4, .fetch (base + 40#32) 4, .fetch (base + 44#32) 4,
   .fetch (base + 48#32) 4, .fetch (base + 52#32) 4, .fetch (base + 56#32) 4,
   .fetch (base + 60#32) 4, .fetch (base + 64#32) 2, .fetch (base + 66#32) 2,
   .fetch (base + 68#32) 4, .fetch (base + 72#32) 4, .fetch (base + 76#32) 4,
   .fetch (base + 80#32) 4]

private theorem bv32_and_allones_iff (a b c : BitVec 32) :
    (a &&& b &&& c) + 1#32 = 0#32 ↔
      a.toNat = 2 ^ 32 - 1 ∧ b.toNat = 2 ^ 32 - 1 ∧ c.toNat = 2 ^ 32 - 1 := by
  have h0 : (a &&& b &&& c) + 1#32 = 0#32 ↔ a &&& b &&& c = 0xffffffff#32 := by
    constructor <;> intro h <;> grind
  rw [h0]
  have hall : ∀ v : BitVec 32, (∀ i, i < 32 → v.getLsbD i = true) → v.toNat = 2 ^ 32 - 1 := by
    intro v hv
    have veq : v = 0xffffffff#32 := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have h1 : (0xffffffff#32 : BitVec 32).getLsbD i = true := by
        change (BitVec.allOnes 32).getLsbD i = true
        rw [BitVec.getLsbD_allOnes]; exact decide_eq_true hi
      rw [hv i hi, h1]
    rw [veq]; decide
  constructor
  · intro h
    have hbit : ∀ i (hi : i < 32),
        a.getLsbD i = true ∧ b.getLsbD i = true ∧ c.getLsbD i = true := fun i hi => by
      have hg := congrArg (fun v : BitVec 32 => v.getLsbD i) h
      have h1 : (0xffffffff#32 : BitVec 32).getLsbD i = true := by
        change (BitVec.allOnes 32).getLsbD i = true
        rw [BitVec.getLsbD_allOnes]; exact decide_eq_true hi
      rw [h1] at hg
      simp only [BitVec.getLsbD_and, Bool.and_eq_true] at hg
      exact ⟨hg.1.1, hg.1.2, hg.2⟩
    exact ⟨hall a (fun i hi => (hbit i hi).1), hall b (fun i hi => (hbit i hi).2.1),
      hall c (fun i hi => (hbit i hi).2.2)⟩
  · rintro ⟨ha, hb, hc⟩
    have ea : a = 0xffffffff#32 := BitVec.eq_of_toNat_eq ha
    have eb : b = 0xffffffff#32 := BitVec.eq_of_toNat_eq hb
    have ec : c = 0xffffffff#32 := BitVec.eq_of_toNat_eq hc
    subst ea eb ec; decide

private theorem bv32_or_zero_iff (a b c d : BitVec 32) :
    (a ||| (b ||| c ||| d)) = 0#32 ↔
      a.toNat = 0 ∧ b.toNat = 0 ∧ c.toNat = 0 ∧ d.toNat = 0 := by
  constructor
  · intro h
    have hbit : ∀ i (hi : i < 32),
        a.getLsbD i = false ∧ b.getLsbD i = false ∧ c.getLsbD i = false ∧ d.getLsbD i = false := by
      intro i hi
      have hg := congrArg (fun v : BitVec 32 => v.getLsbD i) h
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at hg
      exact ⟨hg.1, hg.2.1.1, hg.2.1.2, hg.2.2⟩
    have hz : ∀ v : BitVec 32, (∀ i, i < 32 → v.getLsbD i = false) → v.toNat = 0 := by
      intro v hv
      have veq : v = 0#32 := by
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        simp [hv i hi]
      rw [veq]; rfl
    exact ⟨hz a (fun i hi => (hbit i hi).1), hz b (fun i hi => (hbit i hi).2.1),
      hz c (fun i hi => (hbit i hi).2.2.1), hz d (fun i hi => (hbit i hi).2.2.2)⟩
  · rintro ⟨ha, hb, hc, hd⟩
    have ea : a = 0#32 := BitVec.eq_of_toNat_eq ha
    have eb : b = 0#32 := BitVec.eq_of_toNat_eq hb
    have ec : c = 0#32 := BitVec.eq_of_toNat_eq hc
    have ed : d = 0#32 := BitVec.eq_of_toNat_eq hd
    subst ea eb ec ed; decide

private theorem bv32_feFreeze_bit_spec (x : Fe8) :
    let m := (x.l0 &&& x.l1 &&& x.l2) + 1#32
    let t0a := cond (m.ult 1#32) 1#32 0#32
    let or3 := x.l3 ||| x.l4 ||| x.l5
    let t0b := cond ((0#32 : BitVec 32).ult (t0a ||| or3)) 1#32 0#32
    let s6a := x.l6 + t0b
    let c6a := cond (s6a.ult t0b) 1#32 0#32
    let s6b := s6a + 0xfffffffe#32
    let c6b := cond (s6b.ult 0xfffffffe#32) 1#32 0#32
    let t0c := c6a ||| c6b
    let s7 := x.l7 + t0c
    let b := cond (s7.ult t0c) 1#32 0#32
    b.toNat = if p256 ≤ x.val then 1 else 0 := by
  dsimp only
  have hm_iff : ((x.l0 &&& x.l1 &&& x.l2) + 1#32).ult 1#32 = true ↔
      x.l0.toNat = 2 ^ 32 - 1 ∧ x.l1.toNat = 2 ^ 32 - 1 ∧ x.l2.toNat = 2 ^ 32 - 1 := by
    have hlt1 : ∀ v : BitVec 32, v.ult 1#32 = true ↔ v = 0#32 := fun v => by
      simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq]
      constructor
      · intro h; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
      · intro h; rw [h]; decide
    rw [hlt1, bv32_and_allones_iff]
  let t0a := cond (((x.l0 &&& x.l1 &&& x.l2) + 1#32).ult 1#32) 1#32 0#32
  have ht0a : t0a.toNat =
      if x.l0.toNat = 2 ^ 32 - 1 ∧ x.l1.toNat = 2 ^ 32 - 1 ∧ x.l2.toNat = 2 ^ 32 - 1
      then 1 else 0 := by
    by_cases h : ((x.l0 &&& x.l1 &&& x.l2) + 1#32).ult 1#32 = true
    · simp only [t0a, h, hm_iff.mp h]; rfl
    · have hf : ((x.l0 &&& x.l1 &&& x.l2) + 1#32).ult 1#32 = false := by
        cases hc : ((x.l0 &&& x.l1 &&& x.l2) + 1#32).ult 1#32 <;> simp_all
      have hn : ¬ (x.l0.toNat = 2 ^ 32 - 1 ∧ x.l1.toNat = 2 ^ 32 - 1 ∧ x.l2.toNat = 2 ^ 32 - 1) :=
        fun h' => h (hm_iff.mpr h')
      simp [t0a, hf, hn]
  let t0b := cond ((0#32 : BitVec 32).ult (t0a ||| (x.l3 ||| x.l4 ||| x.l5))) 1#32 0#32
  have ht0b : t0b.toNat =
      if 2 ^ 96 - 1 ≤ x.l0.toNat + 2 ^ 32 * x.l1.toNat + 2 ^ 64 * x.l2.toNat +
        2 ^ 96 * x.l3.toNat + 2 ^ 128 * x.l4.toNat + 2 ^ 160 * x.l5.toNat then 1 else 0 := by
    have h0lt : ∀ v : BitVec 32, (0#32 : BitVec 32).ult v = true ↔ v ≠ 0#32 := fun v => by
      simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq]
      constructor
      · intro h he; rw [he] at h; simp only [BitVec.toNat_ofNat] at h; omega
      · intro h
        have : v.toNat ≠ 0 := fun hz => h (BitVec.eq_of_toNat_eq (by simpa using hz))
        omega
    have hne : (0#32 : BitVec 32).ult (t0a ||| (x.l3 ||| x.l4 ||| x.l5)) = true ↔
        2 ^ 96 - 1 ≤ x.l0.toNat + 2 ^ 32 * x.l1.toNat + 2 ^ 64 * x.l2.toNat +
          2 ^ 96 * x.l3.toNat + 2 ^ 128 * x.l4.toNat + 2 ^ 160 * x.l5.toNat := by
      rw [h0lt, ne_eq, bv32_or_zero_iff]
      have := x.l0.isLt; have := x.l1.isLt; have := x.l2.isLt
      have := x.l3.isLt; have := x.l4.isLt; have := x.l5.isLt
      by_cases h96 : x.l0.toNat = 2 ^ 32 - 1 ∧ x.l1.toNat = 2 ^ 32 - 1 ∧ x.l2.toNat = 2 ^ 32 - 1
      · rw [ite_eq_left h96] at ht0a
        constructor <;> intro _ <;> omega
      · rw [ite_eq_right h96] at ht0a
        constructor
        · intro h; omega
        · intro h ⟨_, h3, h4, h5⟩; omega
    by_cases h : (0#32 : BitVec 32).ult (t0a ||| (x.l3 ||| x.l4 ||| x.l5)) = true
    · simp only [t0b, h, hne.mp h, ↓reduceIte]; rfl
    · have hf : (0#32 : BitVec 32).ult (t0a ||| (x.l3 ||| x.l4 ||| x.l5)) = false := by
        cases hc : (0#32 : BitVec 32).ult (t0a ||| (x.l3 ||| x.l4 ||| x.l5)) <;> simp_all
      have hn := mt hne.mpr h
      simp [t0b, hf, hn]
  have ⟨hs6a, hc6a⟩ := bv32_add_carry_nat x.l6 t0b
  have ⟨hs6b, hc6b⟩ := bv32_add_carry_nat (x.l6 + t0b) 0xfffffffe#32
  let c6a := cond ((x.l6 + t0b).ult t0b) 1#32 0#32
  let c6b := cond (((x.l6 + t0b) + 0xfffffffe#32).ult 0xfffffffe#32) 1#32 0#32
  change (x.l6 + t0b).toNat + 2 ^ 32 * c6a.toNat = x.l6.toNat + t0b.toNat at hs6a
  change c6a.toNat ≤ 1 at hc6a
  change (x.l6 + t0b + 0xfffffffe#32).toNat + 2 ^ 32 * c6b.toNat =
    (x.l6 + t0b).toNat + (0xfffffffe#32 : BitVec 32).toNat at hs6b
  change c6b.toNat ≤ 1 at hc6b
  have hc6or : (c6a ||| c6b).toNat = if 2 ≤ x.l6.toNat + t0b.toNat then 1 else 0 := by
    have h01 : ∀ v : BitVec 32, v.toNat ≤ 1 → v = 0#32 ∨ v = 1#32 := fun v hv => by
      have : v.toNat = 0 ∨ v.toNat = 1 := by omega
      rcases this with h0 | h1
      · exact Or.inl (BitVec.eq_of_toNat_eq h0)
      · exact Or.inr (BitVec.eq_of_toNat_eq h1)
    have hf : (0xfffffffe#32 : BitVec 32).toNat = 2 ^ 32 - 2 := by decide
    rw [hf] at hs6b
    have hl6 := x.l6.isLt
    have h1 := (x.l6 + t0b).isLt
    have h2 := ((x.l6 + t0b) + 0xfffffffe#32).isLt
    have ho00 : (0#32 ||| 0#32 : BitVec 32).toNat = 0 := by decide
    have ho01 : (0#32 ||| 1#32 : BitVec 32).toNat = 1 := by decide
    have ho10 : (1#32 ||| 0#32 : BitVec 32).toNat = 1 := by decide
    have ho11 : (1#32 ||| 1#32 : BitVec 32).toNat = 1 := by decide
    rcases h01 c6a hc6a with ha0 | ha1 <;> rcases h01 c6b hc6b with hb0 | hb1
    · rw [ha0] at hs6a ⊢; rw [hb0] at hs6b ⊢
      simp only [BitVec.toNat_ofNat] at hs6a hs6b; rw [ho00]; split <;> omega
    · rw [ha0] at hs6a ⊢; rw [hb1] at hs6b ⊢
      simp only [BitVec.toNat_ofNat] at hs6a hs6b; rw [ho01]; split <;> omega
    · rw [ha1] at hs6a ⊢; rw [hb0] at hs6b ⊢
      simp only [BitVec.toNat_ofNat] at hs6a hs6b; rw [ho10]; split <;> omega
    · rw [ha1] at hs6a ⊢; rw [hb1] at hs6b ⊢
      simp only [BitVec.toNat_ofNat] at hs6a hs6b; rw [ho11]; split <;> omega
  have ⟨hs7, _⟩ := bv32_add_carry_nat x.l7 (c6a ||| c6b)
  have hp : p256 = 2 ^ 256 - 2 ^ 224 + 2 ^ 192 + 2 ^ 96 - 1 := p256_formula
  have := x.l0.isLt; have := x.l1.isLt; have := x.l2.isLt; have := x.l3.isLt
  have := x.l4.isLt; have := x.l5.isLt; have := x.l6.isLt; have := x.l7.isLt
  have hs7lt := (x.l7 + (c6a ||| c6b)).isLt
  by_cases hpLe : p256 ≤ x.val
  · simp only [hpLe, ↓reduceIte]
    dsimp only [Fe8.val] at hpLe
    split at ht0b <;> split at hc6or <;>
      cases hu : (x.l7 + (c6a ||| c6b)).ult (c6a ||| c6b) <;>
      simp only [hu, Bool.cond_false, Bool.cond_true, BitVec.toNat_ofNat] at hs7 ⊢ <;> omega
  · simp only [hpLe, ↓reduceIte]
    dsimp only [Fe8.val] at hpLe
    split at ht0b <;> split at hc6or <;>
      cases hu : (x.l7 + (c6a ||| c6b)).ult (c6a ||| c6b) <;>
      simp only [hu, Bool.cond_false, Bool.cond_true, BitVec.toNat_ofNat] at hs7 ⊢ <;> omega

/-- **Relocatable CT Correctness of `fe_freeze` Body (`feFreezeBody_spec`):**
loads `x : Fe8` (alias-safe via `Fe8Readable`) into `(s0, s1, gp, tp, x26, x27, a1, a2)` and
computes `a5 = (if p256 ≤ x.val then 1#32 else 0#32)` with exact secret-independent leakage,
stopping at `pcAt subrBase 84` (ready for the 4-byte tail-jump to `.Llazy_fold_add_reg`). -/
theorem feFreezeBody_spec {subrBase outPtr xPtr : BitVec 32} {x : Fe8}
    {d : MachineData 32} {tr : LeakTrace 32}
    (hal : subrBase.toNat % 2 = 0) (hfit : subrBase.toNat + feFreezeBodySubr.size ≤ 2 ^ 32)
    (hxAl : isAligned .W32 xPtr = true)
    (ha0 : d.regs.get .a0 = outPtr) (ha1 : d.regs.get .a1 = xPtr)
    (hread : Fe8Readable d.dmem xPtr x) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x feFreezeBodySubr subrBase)
      (fun st =>
        st.ms.pc = pcAt subrBase 84 ∧
        st.ms.data.dmem = d.dmem ∧
        st.ms.data.regs.get .a0 = outPtr ∧
        st.ms.data.regs.get .sp = d.regs.get .sp ∧
        st.ms.data.regs.get .ra = d.regs.get .ra ∧
        st.ms.data.regs.get .s0 = x.l0 ∧ st.ms.data.regs.get .s1 = x.l1 ∧
        st.ms.data.regs.get .gp = x.l2 ∧ st.ms.data.regs.get .tp = x.l3 ∧
        st.ms.data.regs.get .x26 = x.l4 ∧ st.ms.data.regs.get .x27 = x.l5 ∧
        st.ms.data.regs.get .a1 = x.l6 ∧ st.ms.data.regs.get .a2 = x.l7 ∧
        (st.ms.data.regs.get .a5).toNat = (if p256 ≤ x.val then 1 else 0) ∧
        st.leak = tr ++ feFreezeBodyLeak subrBase xPtr)
      ⟨⟨d, pcAt subrBase 0⟩, tr⟩ := by
  rcases d with ⟨rf, dm, csrs⟩
  cases rf
  dsimp only [RegFile.get] at ha0 ha1
  rw [ha0, ha1]
  have hsz84 : feFreezeBodySubr.size = 84 := by decide
  have halx : ∀ off, off % 4 = 0 → isAligned .W32 (xPtr + BitVec.ofNat 32 off) = true :=
    fun off hoff => isAligned32_add_const hxAl off hoff
  rcases hread with ⟨⟨R0, hm0⟩, ⟨R1, hm1⟩, ⟨R2, hm2⟩, ⟨R3, hm3⟩,
    ⟨R4, hm4⟩, ⟨R5, hm5⟩, ⟨R6, hm6⟩, ⟨R7, hm7⟩⟩
  refine reloc_lw_off (sz := 2) (off := 0) (rd := .s0) (rs1 := .a1) (v := x.l0) (R := R0)
    hal hfit (by omega) (by decide) (by dsimp only [RegFile.get]; rw [BitVec.add_zero]; exact hm0)
    (halx 0 (by decide)) ?_
  refine reloc_lw_off (sz := 2) (off := 4) (rd := .s1) (rs1 := .a1) (v := x.l1) (R := R1)
    hal hfit (by omega) (by decide) hm1 (halx 4 (by decide)) ?_
  refine reloc_lw_off (sz := 4) (off := 8) (rd := .gp) (rs1 := .a1) (v := x.l2) (R := R2)
    hal hfit (by omega) (by decide) hm2 (halx 8 (by decide)) ?_
  refine reloc_lw_off (sz := 4) (off := 12) (rd := .tp) (rs1 := .a1) (v := x.l3) (R := R3)
    hal hfit (by omega) (by decide) hm3 (halx 12 (by decide)) ?_
  refine reloc_lw_off (sz := 2) (off := 20) (rd := .a3) (rs1 := .a1) (v := x.l5) (R := R5)
    hal hfit (by omega) (by decide) hm5 (halx 20 (by decide)) ?_
  refine reloc_aluBlock_step [(2, .ADD .x27 .x0 .a3)] hal hfit (by decide) ?_
  ralu_norm
  rw [BitVec.zero_add]
  refine reloc_lw_off (sz := 4) (off := 16) (rd := .x26) (rs1 := .a1) (v := x.l4) (R := R4)
    hal hfit (by omega) (by decide) hm4 (halx 16 (by decide)) ?_
  refine reloc_lw_off (sz := 2) (off := 28) (rd := .a2) (rs1 := .a1) (v := x.l7) (R := R7)
    hal hfit (by omega) (by decide) hm7 (halx 28 (by decide)) ?_
  refine reloc_lw_off (sz := 2) (off := 24) (rd := .a1) (rs1 := .a1) (v := x.l6) (R := R6)
    hal hfit (by omega) (by decide) hm6 (halx 24 (by decide)) ?_
  refine reloc_aluBlock_step
    [(4, .AND .a3 .s0 .s1), (4, .AND .a3 .a3 .gp), (4, .ADDI .a3 .a3 (.int64 1)),
     (4, .SLTIU .t0 .a3 (.int64 1)),
     (4, .OR .a3 .tp .x26), (4, .OR .a3 .a3 .x27), (4, .OR .t0 .t0 .a3),
     (4, .SLTU .t0 .x0 .t0),
     (4, .ADD .a3 .a1 .t0), (4, .SLTU .t1 .a3 .t0),
     (2, .ADDI .a5 .x0 (.int64 (-2))), (2, .ADD .a3 .a3 .a5),
     (4, .SLTU .a5 .a3 .a5), (4, .OR .t0 .t1 .a5),
     (4, .ADD .a3 .a2 .t0), (4, .SLTU .a5 .a3 .t0)] hal hfit (by decide) ?_
  ralu_norm
  refine .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · dsimp only [RegFile.get]
    rw [show (1 : Int64).toBitVec.setWidth 32 = 1#32 from rfl,
      show (-2 : Int64).toBitVec.setWidth 32 = 0xfffffffe#32 from rfl, BitVec.zero_add]
    exact bv32_feFreeze_bit_spec x
  · dsimp only [RegFile.get, feFreezeBodyLeak]
    simp only [List.append_assoc, List.cons_append, List.nil_append, BitVec.add_zero]

/-- **Full End-to-End Relocatable `fe_freeze` Theorem (`feFreeze_spec`):**
for ANY enclosing binary `img` containing `feFreezeBodySubr` at `freezeBase`, a 4-byte tail-jump
to `foldBase` at `freezeBase + 84`, and `lazyFoldAddSubr` at `foldBase`, proves exact canonical
reduction `out.val = x.val % p256 ∧ out.val < p256` with secret-independent leakage (alias-safe
for both `outPtr = xPtr` and disjoint `outPtr ≠ xPtr`!). -/
theorem feFreeze_spec {img : ByteArray} {baseAddr freezeBase foldBase outPtr xPtr : BitVec 32}
    {x old : Fe8} {d : MachineData 32} {R : Mem 32 → Prop} {tr : LeakTrace 32}
    {delta : Int64}
    (halImg : baseAddr.toNat % 2 = 0) (hfitImg : baseAddr.toNat + img.size ≤ 2 ^ 32)
    (hsubBody : SubImageAt img feFreezeBodySubr baseAddr freezeBase)
    (hsubFold : SubImageAt img lazyFoldAddSubr baseAddr foldBase)
    (halFreeze : freezeBase.toNat % 2 = 0) (halFold : foldBase.toNat % 2 = 0)
    (hjOff : freezeBase.toNat - baseAddr.toNat + 84 < img.size)
    (hjDec : decodeAt img (freezeBase.toNat - baseAddr.toNat + 84) =
      some (4, ⟨.JAL .x0 (.int64 delta)⟩))
    (hjTarget : ((freezeBase.toNat - baseAddr.toNat + 84 : Nat) : Int) + delta.toInt =
      ((foldBase.toNat - baseAddr.toNat : Nat) : Int))
    (houtAl : isAligned .W32 outPtr = true) (hxAl : isAligned .W32 xPtr = true)
    (ha0 : d.regs.get .a0 = outPtr) (ha1 : d.regs.get .a1 = xPtr)
    (hread : Fe8Readable d.dmem xPtr x) (hmem : d.dmem =⋆ fe8At outPtr old ⋆ R) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x img baseAddr)
      (fun st =>
        st.ms.pc = Int64.ofBitVec (((d.regs.get .ra) &&& ~~~1#32).zeroExtend 64) ∧
        st.ms.data.regs.get .a0 = outPtr ∧
        st.ms.data.regs.get .sp = d.regs.get .sp ∧
        st.ms.data.regs.get .ra = d.regs.get .ra ∧
        (∃ out : Fe8,
          out.val = x.val % p256 ∧ out.val < p256 ∧
          st.ms.data.dmem =⋆ fe8At outPtr out ⋆ R) ∧
        st.leak = tr ++ feFreezeBodyLeak freezeBase xPtr ++
          [.fetch (freezeBase + 84#32) 4, .jump] ++
          lazyFoldAddLeak foldBase outPtr (d.regs.get .ra))
      ⟨⟨d, pcAt freezeBase 0⟩, tr⟩ := by
  have hfitB : freezeBase.toNat + feFreezeBodySubr.size ≤ 2 ^ 32 := by
    have := hsubBody.1; have := hsubBody.2.2.1; omega
  have hfitF : foldBase.toNat + lazyFoldAddSubr.size ≤ 2 ^ 32 := by
    have := hsubFold.1; have := hsubFold.2.2.1; omega
  have hev1 := eventually_byteStepCT_subimage hsubBody
    (feFreezeBody_spec (tr := tr) halFreeze hfitB hxAl ha0 ha1 hread)
  refine eventually_trans _ _ _ _ hev1 fun st1 h1 => ?_
  rcases h1 with ⟨hpc1, hdm1, ha01, hsp1, hra1, hs01, hs11, hgp1, htp1, hx261, hx271,
    ha11, ha21, ha51, hlk1⟩
  have hpc1Eq : st1.ms.pc = pcAt baseAddr (freezeBase.toNat - baseAddr.toNat + 84) := by
    rw [hpc1]
    unfold pcAt; congr 2; apply BitVec.eq_of_toNat_eq
    have := hsubBody.2.1; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rcases st1 with ⟨⟨d1, pc1⟩, tr1⟩
  dsimp only at hpc1Eq hdm1 ha01 hsp1 hra1 hs01 hs11 hgp1 htp1 hx261 hx271 ha11 ha21 ha51 hlk1
  subst hpc1Eq hlk1
  have hleBase := hsubFold.2.1
  have hloJ : 0 ≤ ((freezeBase.toNat - baseAddr.toNat + 84 : Nat) : Int) + delta.toInt := by omega
  have htoNatJ : (((freezeBase.toNat - baseAddr.toNat + 84 : Nat) : Int) + delta.toInt).toNat =
      foldBase.toNat - baseAddr.toNat := by omega
  refine reloc_jal_step (sz := 4) (rd := .x0) (delta := delta) halImg hfitImg hjOff hjDec hloJ
    (by have := hsubFold.2.2.1; have := hsubFold.1; omega)
    (by rw [htoNatJ]; omega) ?_
  have hx0 : d1.regs.set .x0
      (baseAddr + BitVec.ofNat 32 (freezeBase.toNat - baseAddr.toNat + 84 + 4)) =
      d1.regs := by simp [RegFile.set]
  have hpcFold : pcAt baseAddr
      (((freezeBase.toNat - baseAddr.toNat + 84 : Nat) : Int) + delta.toInt).toNat =
      pcAt foldBase 0 := by
    rw [htoNatJ]; unfold pcAt; congr 2; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [hx0, hpcFold]
  have hk4 : (d1.regs.get .a5).toNat ≤ 4 := by rw [ha51]; split <;> omega
  have hev2 := eventually_byteStepCT_subimage hsubFold
    (lazyFoldAdd_spec (tr := tr ++ feFreezeBodyLeak freezeBase xPtr ++
        [.fetch (baseAddr + BitVec.ofNat 32 (freezeBase.toNat - baseAddr.toNat + 84)) 4, .jump])
      halFold hfitF houtAl hk4 ha01 hs01 hs11 hgp1 htp1 hx261 hx271 ha11 ha21 rfl
      (hdm1.symm ▸ hmem))
  refine eventually_weaken _ _ _ _ (fun st2 h2 => ?_) hev2
  rcases h2 with ⟨hpc2, ha02, hsp2, hra2, ⟨out, houtVal, hdm2⟩, hlk2⟩
  refine ⟨hra1 ▸ hpc2, ha02, hsp1 ▸ hsp2, hra1 ▸ hra2, ⟨out, ?_, ?_, hdm2⟩, ?_⟩
  · rw [houtVal, ha51]
    have hlt := x.val_lt
    have hdel := p256_add_delta
    by_cases hge : p256 ≤ x.val
    · simp only [hge, ↓reduceIte, Nat.one_mul]
      have hsub : (x.val + p256Delta) % 2 ^ 256 = x.val - p256 := by
        have h1 : x.val + p256Delta = (x.val - p256) + 2 ^ 256 := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hsub, Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by have := pow256_lt_two_p256; omega)]
    · simp only [hge, ↓reduceIte, Nat.zero_mul, Nat.add_zero, Nat.mod_eq_of_lt hlt,
        Nat.mod_eq_of_lt (by omega : x.val < p256)]
  · rw [houtVal, ha51]
    have hlt := x.val_lt
    have hdel := p256_add_delta
    have h2p := pow256_lt_two_p256
    by_cases hge : p256 ≤ x.val
    · simp only [hge, ↓reduceIte, Nat.one_mul]
      have h1 : x.val + p256Delta = (x.val - p256) + 2 ^ 256 := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
    · simp only [hge, ↓reduceIte, Nat.zero_mul, Nat.add_zero, Nat.mod_eq_of_lt hlt]; omega
  · have haddr : baseAddr + BitVec.ofNat 32 (freezeBase.toNat - baseAddr.toNat + 84) =
        freezeBase + 84#32 := by
      apply BitVec.eq_of_toNat_eq
      have := hsubBody.2.1; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [hlk2, haddr, hra1]

/-! ### `SubImageAt` Certificates for `fe_freeze` Body (7 Binaries!) -/

theorem feFreezeBody_subimage_ecdh_1core :
    SubImageAt (bioImageBytes p256_ecdh_1core) feFreezeBodySubr 0#32 0xac8#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)
theorem feFreezeBody_subimage_ecdh_3core_c0 :
    SubImageAt (bioImageBytes p256_ecdh_3core_c0) feFreezeBodySubr 0#32 0x244#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)
theorem feFreezeBody_subimage_ecdh_3core_c1 :
    SubImageAt (bioImageBytes p256_ecdh_3core_c1) feFreezeBodySubr 0#32 0x180#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)
theorem feFreezeBody_subimage_ecdh_3core_c2 :
    SubImageAt (bioImageBytes p256_ecdh_3core_c2) feFreezeBodySubr 0#32 0x180#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)
theorem feFreezeBody_subimage_ecdh_4core_c1 :
    SubImageAt (bioImageBytes p256_ecdh_4core_c1) feFreezeBodySubr 0#32 0x59c#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)
theorem feFreezeBody_subimage_ecdh_4core_c2 :
    SubImageAt (bioImageBytes p256_ecdh_4core_c2) feFreezeBodySubr 0#32 0x2e0#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)
theorem feFreezeBody_subimage_ecdh_4core_c3 :
    SubImageAt (bioImageBytes p256_ecdh_4core_c3) feFreezeBodySubr 0#32 0x688#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)

/-! ## 4. Shared Lazy Field Addition (`fe_add`, 194 B body + tail-jump, 3 binaries) -/

/-- Exact 194-byte `fe_add` body halfwords shared byte-for-byte across `ecdh_1core`,
`ecdh_3core_c0`, and `ecdh_4core_c3`. -/
noncomputable def feAddBodyHws : List (BitVec 16) :=
  bioSliceHws p256_ecdh_3core_c0 0x0c0 0x182

/-- Standalone 194-byte `fe_add` body image (followed by 2B `c.j .Llazy_fold_add_reg`). -/
noncomputable def feAddBodySubr : ByteArray :=
  bioHalfwordsToBytes feAddBodyHws

/-- Public `CtProfile.bao1x` leakage trace of one `LAZY_ADD_REG` / `LAZY_SUB_REG` limb. -/
noncomputable def lazyAddSubLimbLeak (base xPtr yPtr : BitVec 32) (pcOff memOff : Nat) :
    LeakTrace 32 :=
  [.fetch (base + BitVec.ofNat 32 pcOff) 2, .load (xPtr + BitVec.ofNat 32 memOff) .W32,
   .fetch (base + BitVec.ofNat 32 (pcOff + 2)) 2, .load (yPtr + BitVec.ofNat 32 memOff) .W32,
   .fetch (base + BitVec.ofNat 32 (pcOff + 4)) 4, .fetch (base + BitVec.ofNat 32 (pcOff + 8)) 4,
   .fetch (base + BitVec.ofNat 32 (pcOff + 12)) 4, .fetch (base + BitVec.ofNat 32 (pcOff + 16)) 4,
   .fetch (base + BitVec.ofNat 32 (pcOff + 20)) 4]

/-- Public `CtProfile.bao1x` leakage trace of the 194-byte `fe_add` body. -/
noncomputable def feAddBodyLeak (base xPtr yPtr : BitVec 32) : LeakTrace 32 :=
  [.fetch base 2, .load xPtr .W32, .fetch (base + 2#32) 2, .load yPtr .W32,
   .fetch (base + 4#32) 4, .fetch (base + 8#32) 4] ++
  lazyAddSubLimbLeak base xPtr yPtr 12 4 ++
  lazyAddSubLimbLeak base xPtr yPtr 36 8 ++
  lazyAddSubLimbLeak base xPtr yPtr 60 12 ++
  lazyAddSubLimbLeak base xPtr yPtr 84 16 ++
  lazyAddSubLimbLeak base xPtr yPtr 108 20 ++
  lazyAddSubLimbLeak base xPtr yPtr 132 24 ++
  [.fetch (base + 156#32) 2, .load (xPtr + 28#32) .W32,
   .fetch (base + 158#32) 2, .load (yPtr + 28#32) .W32,
   .fetch (base + 160#32) 4, .fetch (base + 164#32) 4, .fetch (base + 168#32) 4,
   .fetch (base + 172#32) 4, .fetch (base + 176#32) 4, .fetch (base + 180#32) 4,
   .fetch (base + 184#32) 4, .fetch (base + 188#32) 2, .fetch (base + 190#32) 2,
   .fetch (base + 192#32) 2]

private theorem bv32_adc_y_spec (a b cin : BitVec 32) (hcin : cin.toNat ≤ 1) :
    let bc := b + cin
    let c1 := cond (bc.ult cin) 1#32 0#32
    let s := a + bc
    let c2 := cond (s.ult bc) 1#32 0#32
    let cout := c2 + c1
    s.toNat + 2 ^ 32 * cout.toNat = a.toNat + b.toNat + cin.toNat ∧ cout.toNat ≤ 1 := by
  have h := u32_adc_carry_spec b cin a
  have ⟨h1, hc1⟩ := bv32_add_carry_nat b cin
  have ⟨h2, hc2⟩ := bv32_add_carry_nat a (b + cin)
  dsimp only at h1 h2 hc1 hc2 ⊢
  have ha := a.isLt; have hb := b.isLt; have hbc := (b + cin).isLt; have hs := (a + (b + cin)).isLt
  have hsum : (cond ((a + (b + cin)).ult (b + cin)) 1#32 0#32).toNat +
      (cond ((b + cin).ult cin) 1#32 0#32).toNat ≤ 1 := by omega
  have hco : (cond ((a + (b + cin)).ult (b + cin)) 1#32 0#32 +
      cond ((b + cin).ult cin) 1#32 0#32).toNat =
      (cond ((a + (b + cin)).ult (b + cin)) 1#32 0#32).toNat +
      (cond ((b + cin).ult cin) 1#32 0#32).toNat :=
    bv32_add_toNat_of_lt (by omega)
  omega

/-- **Relocatable CT Correctness of `fe_add` Body (`feAddBody_spec`):**
alias-safe (`Fe8Readable` on both inputs `x`, `y`): computes `U = (x.val + y.val) mod 2^256` into
`(s0, s1, gp, tp, x26, x27, a1, a2)` and `k = feLazyAddK x.val y.val` into `a5`, stopping at
`pcAt subrBase 194` (ready for the 2-byte `c.j .Llazy_fold_add_reg`). -/
theorem feAddBody_spec {subrBase outPtr xPtr yPtr : BitVec 32} {x y : Fe8}
    {d : MachineData 32} {tr : LeakTrace 32}
    (hal : subrBase.toNat % 2 = 0) (hfit : subrBase.toNat + feAddBodySubr.size ≤ 2 ^ 32)
    (hxAl : isAligned .W32 xPtr = true) (hyAl : isAligned .W32 yPtr = true)
    (ha0 : d.regs.get .a0 = outPtr) (ha1 : d.regs.get .a1 = xPtr) (ha2 : d.regs.get .a2 = yPtr)
    (hrx : Fe8Readable d.dmem xPtr x) (hry : Fe8Readable d.dmem yPtr y) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x feAddBodySubr subrBase)
      (fun st =>
        st.ms.pc = pcAt subrBase 194 ∧
        st.ms.data.dmem = d.dmem ∧
        st.ms.data.regs.get .a0 = outPtr ∧
        st.ms.data.regs.get .sp = d.regs.get .sp ∧
        st.ms.data.regs.get .ra = d.regs.get .ra ∧
        (∃ u : Fe8,
          st.ms.data.regs.get .s0 = u.l0 ∧ st.ms.data.regs.get .s1 = u.l1 ∧
          st.ms.data.regs.get .gp = u.l2 ∧ st.ms.data.regs.get .tp = u.l3 ∧
          st.ms.data.regs.get .x26 = u.l4 ∧ st.ms.data.regs.get .x27 = u.l5 ∧
          st.ms.data.regs.get .a1 = u.l6 ∧ st.ms.data.regs.get .a2 = u.l7 ∧
          u.val = (x.val + y.val) % 2 ^ 256 ∧
          (st.ms.data.regs.get .a5).toNat = feLazyAddK x.val y.val) ∧
        st.leak = tr ++ feAddBodyLeak subrBase xPtr yPtr)
      ⟨⟨d, pcAt subrBase 0⟩, tr⟩ := by
  rcases d with ⟨rf, dm, csrs⟩
  cases rf
  dsimp only [RegFile.get] at ha0 ha1 ha2
  rw [ha0, ha1, ha2]
  have hsz : feAddBodySubr.size = 194 := by
    rw [feAddBodySubr, size_bioHalfwordsToBytes]; decide
  have halx : ∀ off, off % 4 = 0 → isAligned .W32 (xPtr + BitVec.ofNat 32 off) = true :=
    fun off hoff => isAligned32_add_const hxAl off hoff
  have haly : ∀ off, off % 4 = 0 → isAligned .W32 (yPtr + BitVec.ofNat 32 off) = true :=
    fun off hoff => isAligned32_add_const hyAl off hoff
  rcases hrx with ⟨⟨Rx0, hmx0⟩, ⟨Rx1, hmx1⟩, ⟨Rx2, hmx2⟩, ⟨Rx3, hmx3⟩,
    ⟨Rx4, hmx4⟩, ⟨Rx5, hmx5⟩, ⟨Rx6, hmx6⟩, ⟨Rx7, hmx7⟩⟩
  rcases hry with ⟨⟨Ry0, hmy0⟩, ⟨Ry1, hmy1⟩, ⟨Ry2, hmy2⟩, ⟨Ry3, hmy3⟩,
    ⟨Ry4, hmy4⟩, ⟨Ry5, hmy5⟩, ⟨Ry6, hmy6⟩, ⟨Ry7, hmy7⟩⟩
  -- L0
  refine reloc_lw_off (sz := 2) (off := 0) (rd := .a3) (rs1 := .a1) (v := x.l0) (R := Rx0)
    hal hfit (by omega) (decodeAt_of_hws (by decide) (by decide))
    (by dsimp only [RegFile.get]; rw [BitVec.add_zero]; exact hmx0) (halx 0 (by decide)) ?_
  refine reloc_lw_off (sz := 2) (off := 0) (rd := .a4) (rs1 := .a2) (v := y.l0) (R := Ry0)
    hal hfit (by omega) (decodeAt_of_hws (by decide) (by decide))
    (by dsimp only [RegFile.get]; rw [BitVec.add_zero]; exact hmy0) (haly 0 (by decide)) ?_
  refine reloc_aluBlock_step [(4, .ADD .s0 .a3 .a4), (4, .SLTU .t0 .s0 .a4)]
    hal hfit (decodeAluBlock_of_hws (by decide) (by decide)) ?_
  ralu_norm
  bind_eq hu0 u0 := x.l0 + y.l0
  bind_ult hc1 c1 := u0, y.l0
  -- L1..L5
  refine reloc_lw_off (sz := 2) (off := 4) (rd := .a3) (rs1 := .a1) (v := x.l1) (R := Rx1)
    hal hfit (by omega) (decodeAt_of_hws (by decide) (by decide)) hmx1 (halx 4 (by decide)) ?_
  refine reloc_lw_off (sz := 2) (off := 4) (rd := .a4) (rs1 := .a2) (v := y.l1) (R := Ry1)
    hal hfit (by omega) (decodeAt_of_hws (by decide) (by decide)) hmy1 (haly 4 (by decide)) ?_
  refine reloc_aluBlock_step [(4, .ADD .a4 .a4 .t0), (4, .SLTU .a5 .a4 .t0),
    (4, .ADD .s1 .a3 .a4), (4, .SLTU .t0 .s1 .a4), (4, .ADD .t0 .t0 .a5)]
    hal hfit (decodeAluBlock_of_hws (by decide) (by decide)) ?_
  ralu_norm
  bind_eq hy1c y1c := y.l1 + c1; bind_ult hc1a c1a := y1c, c1
  bind_eq hu1 u1 := x.l1 + y1c; bind_ult hc1b c1b := u1, y1c; bind_eq hc2 c2 := c1b + c1a
  refine reloc_lw_off (sz := 2) (off := 8) (rd := .a3) (rs1 := .a1) (v := x.l2) (R := Rx2)
    hal hfit (by omega) (decodeAt_of_hws (by decide) (by decide)) hmx2 (halx 8 (by decide)) ?_
  refine reloc_lw_off (sz := 2) (off := 8) (rd := .a4) (rs1 := .a2) (v := y.l2) (R := Ry2)
    hal hfit (by omega) (decodeAt_of_hws (by decide) (by decide)) hmy2 (haly 8 (by decide)) ?_
  refine reloc_aluBlock_step [(4, .ADD .a4 .a4 .t0), (4, .SLTU .a5 .a4 .t0),
    (4, .ADD .gp .a3 .a4), (4, .SLTU .t0 .gp .a4), (4, .ADD .t0 .t0 .a5)]
    hal hfit (decodeAluBlock_of_hws (by decide) (by decide)) ?_
  ralu_norm
  bind_eq hy2c y2c := y.l2 + c2; bind_ult hc2a c2a := y2c, c2
  bind_eq hu2 u2 := x.l2 + y2c; bind_ult hc2b c2b := u2, y2c; bind_eq hc3 c3 := c2b + c2a
  refine reloc_lw_off (sz := 2) (off := 12) (rd := .a3) (rs1 := .a1) (v := x.l3) (R := Rx3)
    hal hfit (by omega) (decodeAt_of_hws (by decide) (by decide)) hmx3 (halx 12 (by decide)) ?_
  refine reloc_lw_off (sz := 2) (off := 12) (rd := .a4) (rs1 := .a2) (v := y.l3) (R := Ry3)
    hal hfit (by omega) (decodeAt_of_hws (by decide) (by decide)) hmy3 (haly 12 (by decide)) ?_
  refine reloc_aluBlock_step [(4, .ADD .a4 .a4 .t0), (4, .SLTU .a5 .a4 .t0),
    (4, .ADD .tp .a3 .a4), (4, .SLTU .t0 .tp .a4), (4, .ADD .t0 .t0 .a5)]
    hal hfit (decodeAluBlock_of_hws (by decide) (by decide)) ?_
  ralu_norm
  bind_eq hy3c y3c := y.l3 + c3; bind_ult hc3a c3a := y3c, c3
  bind_eq hu3 u3 := x.l3 + y3c; bind_ult hc3b c3b := u3, y3c; bind_eq hc4 c4 := c3b + c3a
  refine reloc_lw_off (sz := 2) (off := 16) (rd := .a3) (rs1 := .a1) (v := x.l4) (R := Rx4)
    hal hfit (by omega) (decodeAt_of_hws (by decide) (by decide)) hmx4 (halx 16 (by decide)) ?_
  refine reloc_lw_off (sz := 2) (off := 16) (rd := .a4) (rs1 := .a2) (v := y.l4) (R := Ry4)
    hal hfit (by omega) (decodeAt_of_hws (by decide) (by decide)) hmy4 (haly 16 (by decide)) ?_
  refine reloc_aluBlock_step [(4, .ADD .a4 .a4 .t0), (4, .SLTU .a5 .a4 .t0),
    (4, .ADD .x26 .a3 .a4), (4, .SLTU .t0 .x26 .a4), (4, .ADD .t0 .t0 .a5)]
    hal hfit (decodeAluBlock_of_hws (by decide) (by decide)) ?_
  ralu_norm
  bind_eq hy4c y4c := y.l4 + c4; bind_ult hc4a c4a := y4c, c4
  bind_eq hu4 u4 := x.l4 + y4c; bind_ult hc4b c4b := u4, y4c; bind_eq hc5 c5 := c4b + c4a
  refine reloc_lw_off (sz := 2) (off := 20) (rd := .a3) (rs1 := .a1) (v := x.l5) (R := Rx5)
    hal hfit (by omega) (decodeAt_of_hws (by decide) (by decide)) hmx5 (halx 20 (by decide)) ?_
  refine reloc_lw_off (sz := 2) (off := 20) (rd := .a4) (rs1 := .a2) (v := y.l5) (R := Ry5)
    hal hfit (by omega) (decodeAt_of_hws (by decide) (by decide)) hmy5 (haly 20 (by decide)) ?_
  refine reloc_aluBlock_step [(4, .ADD .a4 .a4 .t0), (4, .SLTU .a5 .a4 .t0),
    (4, .ADD .x27 .a3 .a4), (4, .SLTU .t0 .x27 .a4), (4, .ADD .t0 .t0 .a5)]
    hal hfit (decodeAluBlock_of_hws (by decide) (by decide)) ?_
  ralu_norm
  bind_eq hy5c y5c := y.l5 + c5; bind_ult hc5a c5a := y5c, c5
  bind_eq hu5 u5 := x.l5 + y5c; bind_ult hc5b c5b := u5, y5c; bind_eq hc6 c6 := c5b + c5a
  -- L6
  refine reloc_lw_off (sz := 2) (off := 24) (rd := .a3) (rs1 := .a1) (v := x.l6) (R := Rx6)
    hal hfit (by omega) (decodeAt_of_hws (by decide) (by decide)) hmx6 (halx 24 (by decide)) ?_
  refine reloc_lw_off (sz := 2) (off := 24) (rd := .a4) (rs1 := .a2) (v := y.l6) (R := Ry6)
    hal hfit (by omega) (decodeAt_of_hws (by decide) (by decide)) hmy6 (haly 24 (by decide)) ?_
  refine reloc_aluBlock_step [(4, .ADD .a4 .a4 .t0), (4, .SLTU .t1 .a4 .t0),
    (4, .ADD .a5 .a3 .a4), (4, .SLTU .t0 .a5 .a4), (4, .ADD .t0 .t0 .t1)]
    hal hfit (decodeAluBlock_of_hws (by decide) (by decide)) ?_
  ralu_norm
  bind_eq hy6c y6c := y.l6 + c6; bind_ult hc6a c6a := y6c, c6
  bind_eq hu6 u6 := x.l6 + y6c; bind_ult hc6b c6b := u6, y6c; bind_eq hc7 c7 := c6b + c6a
  -- L7 + predictor k = c + h
  refine reloc_lw_off (sz := 2) (off := 28) (rd := .a1) (rs1 := .a1) (v := x.l7) (R := Rx7)
    hal hfit (by omega) (decodeAt_of_hws (by decide) (by decide)) hmx7 (halx 28 (by decide)) ?_
  refine reloc_lw_off (sz := 2) (off := 28) (rd := .a2) (rs1 := .a2) (v := y.l7) (R := Ry7)
    hal hfit (by omega) (decodeAt_of_hws (by decide) (by decide)) hmy7 (haly 28 (by decide)) ?_
  refine reloc_aluBlock_step [(4, .ADD .a2 .a2 .t0), (4, .SLTU .t1 .a2 .t0),
    (4, .ADD .a2 .a1 .a2), (4, .SLTU .t0 .a2 .a1), (4, .ADD .t0 .t0 .t1),
    (4, .ADD .a3 .a2 .t0), (4, .SLTU .a4 .a3 .t0),
    (2, .ADD .a1 .x0 .a5), (2, .ADD .t0 .t0 .a4), (2, .ADD .a5 .x0 .t0)]
    hal hfit (decodeAluBlock_of_hws (by decide) (by decide)) ?_
  ralu_norm
  bind_eq hy7c y7c := y.l7 + c7; bind_ult hc7a c7a := y7c, c7
  bind_eq hu7 u7 := x.l7 + y7c; bind_ult hc7b c7b := u7, x.l7; bind_eq hc8 c8 := c7b + c7a
  bind_eq hu7c u7c := u7 + c8; bind_ult hhe h := u7c, c8; bind_eq hke k := c8 + h
  rw [BitVec.zero_add, BitVec.zero_add]
  refine .done _ ⟨rfl, rfl, rfl, rfl, rfl,
    ⟨⟨u0, u1, u2, u3, u4, u5, u6, u7⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩, ?_⟩
  · have ⟨h0, hb1⟩ := bv32_add_carry_nat x.l0 y.l0; rw [hu0, hc1] at h0 hb1
    have ⟨h1, hb2⟩ := bv32_adc_y_spec x.l1 y.l1 c1 hb1
    rw [hy1c, hc1a, hu1, hc1b, hc2] at h1 hb2
    have ⟨h2, hb3⟩ := bv32_adc_y_spec x.l2 y.l2 c2 hb2
    rw [hy2c, hc2a, hu2, hc2b, hc3] at h2 hb3
    have ⟨h3, hb4⟩ := bv32_adc_y_spec x.l3 y.l3 c3 hb3
    rw [hy3c, hc3a, hu3, hc3b, hc4] at h3 hb4
    have ⟨h4, hb5⟩ := bv32_adc_y_spec x.l4 y.l4 c4 hb4
    rw [hy4c, hc4a, hu4, hc4b, hc5] at h4 hb5
    have ⟨h5, hb6⟩ := bv32_adc_y_spec x.l5 y.l5 c5 hb5
    rw [hy5c, hc5a, hu5, hc5b, hc6] at h5 hb6
    have ⟨h6, hb7⟩ := bv32_adc_y_spec x.l6 y.l6 c6 hb6
    rw [hy6c, hc6a, hu6, hc6b, hc7] at h6 hb7
    have ⟨h7, hb8⟩ := bv32_adc_y_spec y7c 0#32 0#32 (by decide)
    have ⟨h7a, hc7a'⟩ := bv32_add_carry_nat y.l7 c7; rw [hy7c, hc7a] at h7a hc7a'
    have ⟨h7b, hc7b'⟩ := u32_add_carry_spec x.l7 y7c
    rw [← Bool.cond_eq_ite, hu7, hc7b] at h7b hc7b'
    have hc8n : c8.toNat = c7b.toNat + c7a.toNat ∧ c8.toNat ≤ 1 := by
      have := x.l7.isLt; have := y.l7.isLt; have := y7c.isLt; have := u7.isLt
      exact ⟨hc8 ▸ bv32_add_toNat_of_lt (by omega),
        by rw [← hc8, bv32_add_toNat_of_lt (by omega)]; omega⟩
    have hsum : Fe8.val ⟨u0, u1, u2, u3, u4, u5, u6, u7⟩ + c8.toNat * 2 ^ 256 = x.val + y.val := by
      dsimp only [Fe8.val]; omega
    have hlt := Fe8.val_lt ⟨u0, u1, u2, u3, u4, u5, u6, u7⟩
    rw [← hsum, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
  · have ⟨h0, hb1⟩ := bv32_add_carry_nat x.l0 y.l0; rw [hu0, hc1] at h0 hb1
    have ⟨h1, hb2⟩ := bv32_adc_y_spec x.l1 y.l1 c1 hb1
    rw [hy1c, hc1a, hu1, hc1b, hc2] at h1 hb2
    have ⟨h2, hb3⟩ := bv32_adc_y_spec x.l2 y.l2 c2 hb2
    rw [hy2c, hc2a, hu2, hc2b, hc3] at h2 hb3
    have ⟨h3, hb4⟩ := bv32_adc_y_spec x.l3 y.l3 c3 hb3
    rw [hy3c, hc3a, hu3, hc3b, hc4] at h3 hb4
    have ⟨h4, hb5⟩ := bv32_adc_y_spec x.l4 y.l4 c4 hb4
    rw [hy4c, hc4a, hu4, hc4b, hc5] at h4 hb5
    have ⟨h5, hb6⟩ := bv32_adc_y_spec x.l5 y.l5 c5 hb5
    rw [hy5c, hc5a, hu5, hc5b, hc6] at h5 hb6
    have ⟨h6, hb7⟩ := bv32_adc_y_spec x.l6 y.l6 c6 hb6
    rw [hy6c, hc6a, hu6, hc6b, hc7] at h6 hb7
    have ⟨h7a, hc7a'⟩ := bv32_add_carry_nat y.l7 c7; rw [hy7c, hc7a] at h7a hc7a'
    have ⟨h7b, hc7b'⟩ := u32_add_carry_spec x.l7 y7c
    rw [← Bool.cond_eq_ite, hu7, hc7b] at h7b hc7b'
    have hc8n : c8.toNat = c7b.toNat + c7a.toNat ∧ c8.toNat ≤ 1 := by
      have := x.l7.isLt; have := y.l7.isLt; have := y7c.isLt; have := u7.isLt
      exact ⟨hc8 ▸ bv32_add_toNat_of_lt (by omega),
        by rw [← hc8, bv32_add_toNat_of_lt (by omega)]; omega⟩
    have hsum : Fe8.val ⟨u0, u1, u2, u3, u4, u5, u6, u7⟩ + c8.toNat * 2 ^ 256 = x.val + y.val := by
      dsimp only [Fe8.val]; omega
    have hlt := Fe8.val_lt ⟨u0, u1, u2, u3, u4, u5, u6, u7⟩
    have ⟨hh, hhle⟩ := bv32_add_carry_nat u7 c8; rw [hu7c, hhe] at hh hhle
    have hkn : k.toNat = c8.toNat + h.toNat := hke ▸ bv32_add_toNat_of_lt (by omega)
    unfold feLazyAddK
    dsimp only [RegFile.get]
    have hdiv : (x.val + y.val) / 2 ^ 256 = c8.toNat := by omega
    have hmod : (x.val + y.val) % 2 ^ 256 = Fe8.val ⟨u0, u1, u2, u3, u4, u5, u6, u7⟩ := by omega
    have hu7div : Fe8.val ⟨u0, u1, u2, u3, u4, u5, u6, u7⟩ / 2 ^ 224 = u7.toNat := by
      dsimp only [Fe8.val]
      have := u0.isLt; have := u1.isLt; have := u2.isLt; have := u3.isLt
      have := u4.isLt; have := u5.isLt; have := u6.isLt; have := u7.isLt
      omega
    rw [hdiv, hmod, hu7div, hkn]
    have := u7.isLt; have := u7c.isLt
    split <;> omega
  · dsimp only [RegFile.get, feAddBodyLeak, lazyAddSubLimbLeak]
    simp only [List.append_assoc, List.cons_append, List.nil_append, BitVec.add_zero]

/-- **Full End-to-End Relocatable `fe_add` Theorem (`feAdd_spec`):**
composes `feAddBody_spec` + 2-byte `c.j .Llazy_fold_add_reg` + `lazyFoldAdd_spec` +
`P256FieldMath.feLazyAdd_spec` (alias-safe for `outPtr = xPtr`, `outPtr = yPtr`, `xPtr = yPtr`). -/
theorem feAdd_spec {img : ByteArray} {baseAddr addBase foldBase outPtr xPtr yPtr : BitVec 32}
    {x y old : Fe8} {d : MachineData 32} {R : Mem 32 → Prop} {tr : LeakTrace 32} {delta : Int64}
    (halImg : baseAddr.toNat % 2 = 0) (hfitImg : baseAddr.toNat + img.size ≤ 2 ^ 32)
    (hsubBody : SubImageAt img feAddBodySubr baseAddr addBase)
    (hsubFold : SubImageAt img lazyFoldAddSubr baseAddr foldBase)
    (halAdd : addBase.toNat % 2 = 0) (halFold : foldBase.toNat % 2 = 0)
    (hjOff : addBase.toNat - baseAddr.toNat + 194 < img.size)
    (hjDec : decodeAt img (addBase.toNat - baseAddr.toNat + 194) =
      some (2, ⟨.JAL .x0 (.int64 delta)⟩))
    (hjTarget : ((addBase.toNat - baseAddr.toNat + 194 : Nat) : Int) + delta.toInt =
      ((foldBase.toNat - baseAddr.toNat : Nat) : Int))
    (houtAl : isAligned .W32 outPtr = true) (hxAl : isAligned .W32 xPtr = true)
    (hyAl : isAligned .W32 yPtr = true)
    (ha0 : d.regs.get .a0 = outPtr) (ha1 : d.regs.get .a1 = xPtr) (ha2 : d.regs.get .a2 = yPtr)
    (hrx : Fe8Readable d.dmem xPtr x) (hry : Fe8Readable d.dmem yPtr y)
    (hmem : d.dmem =⋆ fe8At outPtr old ⋆ R) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x img baseAddr)
      (fun st =>
        st.ms.pc = Int64.ofBitVec (((d.regs.get .ra) &&& ~~~1#32).zeroExtend 64) ∧
        st.ms.data.regs.get .a0 = outPtr ∧
        st.ms.data.regs.get .sp = d.regs.get .sp ∧
        st.ms.data.regs.get .ra = d.regs.get .ra ∧
        (∃ out : Fe8,
          out.val = feLazyAdd x.val y.val ∧ out.val < 2 ^ 256 ∧
          out.val % p256 = (x.val + y.val) % p256 ∧
          st.ms.data.dmem =⋆ fe8At outPtr out ⋆ R) ∧
        st.leak = tr ++ feAddBodyLeak addBase xPtr yPtr ++
          [.fetch (addBase + 194#32) 2, .jump] ++
          lazyFoldAddLeak foldBase outPtr (d.regs.get .ra))
      ⟨⟨d, pcAt addBase 0⟩, tr⟩ := by
  have hfitB : addBase.toNat + feAddBodySubr.size ≤ 2 ^ 32 := by
    have := hsubBody.1; have := hsubBody.2.2.1; omega
  have hfitF : foldBase.toNat + lazyFoldAddSubr.size ≤ 2 ^ 32 := by
    have := hsubFold.1; have := hsubFold.2.2.1; omega
  have hev1 := eventually_byteStepCT_subimage hsubBody
    (feAddBody_spec (tr := tr) halAdd hfitB hxAl hyAl ha0 ha1 ha2 hrx hry)
  refine eventually_trans _ _ _ _ hev1 fun st1 h1 => ?_
  rcases h1 with ⟨hpc1, hdm1, ha01, hsp1, hra1, ⟨u, hs01, hs11, hgp1, htp1, hx261, hx271,
    ha11, ha21, huVal, ha51⟩, hlk1⟩
  have hpc1Eq : st1.ms.pc = pcAt baseAddr (addBase.toNat - baseAddr.toNat + 194) := by
    rw [hpc1]; unfold pcAt; congr 2; apply BitVec.eq_of_toNat_eq
    have := hsubBody.2.1; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rcases st1 with ⟨⟨d1, pc1⟩, tr1⟩
  dsimp only at hpc1Eq hdm1 ha01 hsp1 hra1 hs01 hs11 hgp1 htp1 hx261 hx271 ha11 ha21 ha51 hlk1
  subst hpc1Eq hlk1
  have hleBase := hsubFold.2.1
  have hloJ : 0 ≤ ((addBase.toNat - baseAddr.toNat + 194 : Nat) : Int) + delta.toInt := by omega
  have htoNatJ : (((addBase.toNat - baseAddr.toNat + 194 : Nat) : Int) + delta.toInt).toNat =
      foldBase.toNat - baseAddr.toNat := by omega
  refine reloc_jal_step (sz := 2) (rd := .x0) (delta := delta) halImg hfitImg hjOff hjDec hloJ
    (by have := hsubFold.2.2.1; have := hsubFold.1; omega) (by rw [htoNatJ]; omega) ?_
  have hx0 : d1.regs.set .x0
      (baseAddr + BitVec.ofNat 32 (addBase.toNat - baseAddr.toNat + 194 + 2)) =
      d1.regs := by simp [RegFile.set]
  have hpcFold : pcAt baseAddr
      (((addBase.toNat - baseAddr.toNat + 194 : Nat) : Int) + delta.toInt).toNat =
      pcAt foldBase 0 := by
    rw [htoNatJ]; unfold pcAt; congr 2; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [hx0, hpcFold]
  have hspec := feLazyAdd_spec x.val_lt y.val_lt
  have hk4 : (d1.regs.get .a5).toNat ≤ 4 := by rw [ha51]; omega
  have hev2 := eventually_byteStepCT_subimage hsubFold
    (lazyFoldAdd_spec (tr := tr ++ feAddBodyLeak addBase xPtr yPtr ++
        [.fetch (baseAddr + BitVec.ofNat 32 (addBase.toNat - baseAddr.toNat + 194)) 2, .jump])
      halFold hfitF houtAl hk4 ha01 hs01 hs11 hgp1 htp1 hx261 hx271 ha11 ha21 rfl
      (hdm1.symm ▸ hmem))
  refine eventually_weaken _ _ _ _ (fun st2 h2 => ?_) hev2
  rcases h2 with ⟨hpc2, ha02, hsp2, hra2, ⟨out, houtVal, hdm2⟩, hlk2⟩
  have hfeEq : out.val = feLazyAdd x.val y.val := by
    rw [houtVal, huVal, ha51]; rfl
  refine ⟨hra1 ▸ hpc2, ha02, hsp1 ▸ hsp2, hra1 ▸ hra2,
    ⟨out, hfeEq, hfeEq ▸ hspec.2.1, hfeEq ▸ hspec.2.2.2, hdm2⟩, ?_⟩
  have haddr : baseAddr + BitVec.ofNat 32 (addBase.toNat - baseAddr.toNat + 194) =
      addBase + 194#32 := by
    apply BitVec.eq_of_toNat_eq
    have := hsubBody.2.1; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [hlk2, haddr, hra1]

theorem feAddBody_subimage_ecdh_1core :
    SubImageAt (bioImageBytes p256_ecdh_1core) feAddBodySubr 0#32 0x944#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)
theorem feAddBody_subimage_ecdh_3core_c0 :
    SubImageAt (bioImageBytes p256_ecdh_3core_c0) feAddBodySubr 0#32 0x0c0#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)
theorem feAddBody_subimage_ecdh_4core_c3 :
    SubImageAt (bioImageBytes p256_ecdh_4core_c3) feAddBodySubr 0#32 0x504#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)

/-! ## 5. Shared Lazy Field Subtraction (`fe_sub`, 190 B body + tail-jump, 8 binaries!) -/

/-- Exact 190-byte `fe_sub` body halfwords shared byte-for-byte across **8** P-256 BIO binaries
(`ecdh_1core`, `ecdh_3core_c0..2`, `ecdh_4core_c0..1,c3`, `1core_xyzz_kg`). -/
noncomputable def feSubBodyHws : List (BitVec 16) :=
  bioSliceHws p256_ecdh_3core_c0 0x184 0x242

/-- Standalone 190-byte `fe_sub` body image (followed by 2B `c.j .Llazy_fold_sub_reg`). -/
noncomputable def feSubBodySubr : ByteArray :=
  bioHalfwordsToBytes feSubBodyHws

/-- Public `CtProfile.bao1x` leakage trace of the 190-byte `fe_sub` body. -/
noncomputable def feSubBodyLeak (base xPtr yPtr : BitVec 32) : LeakTrace 32 :=
  [.fetch base 2, .load xPtr .W32, .fetch (base + 2#32) 2, .load yPtr .W32,
   .fetch (base + 4#32) 4, .fetch (base + 8#32) 4] ++
  lazyAddSubLimbLeak base xPtr yPtr 12 4 ++
  lazyAddSubLimbLeak base xPtr yPtr 36 8 ++
  lazyAddSubLimbLeak base xPtr yPtr 60 12 ++
  lazyAddSubLimbLeak base xPtr yPtr 84 16 ++
  lazyAddSubLimbLeak base xPtr yPtr 108 20 ++
  lazyAddSubLimbLeak base xPtr yPtr 132 24 ++
  [.fetch (base + 156#32) 2, .load (xPtr + 28#32) .W32,
   .fetch (base + 158#32) 2, .load (yPtr + 28#32) .W32,
   .fetch (base + 160#32) 4, .fetch (base + 164#32) 4, .fetch (base + 168#32) 4,
   .fetch (base + 172#32) 4, .fetch (base + 176#32) 4, .fetch (base + 180#32) 4,
   .fetch (base + 184#32) 2, .fetch (base + 186#32) 2, .fetch (base + 188#32) 2]

private theorem bv32_sbb_spec (a b bin : BitVec 32) (hbin : bin.toNat ≤ 1) :
    let b1 := cond (a.ult bin) 1#32 0#32
    let ab := a - bin
    let b2 := cond (ab.ult b) 1#32 0#32
    let d := ab - b
    let bout := b2 + b1
    d.toNat + b.toNat + bin.toNat = a.toNat + 2 ^ 32 * bout.toNat ∧ bout.toNat ≤ 1 := by
  have ⟨h1, hb1⟩ := bv32_sub_borrow_nat a bin
  have ⟨h2, hb2⟩ := bv32_sub_borrow_nat (a - bin) b
  dsimp only at h1 h2 hb1 hb2 ⊢
  have ha := a.isLt; have hb := b.isLt; have hab := (a - bin).isLt; have hd := (a - bin - b).isLt
  have hsum : (cond ((a - bin).ult b) 1#32 0#32).toNat +
      (cond (a.ult bin) 1#32 0#32).toNat ≤ 1 := by omega
  have hbo : (cond ((a - bin).ult b) 1#32 0#32 + cond (a.ult bin) 1#32 0#32).toNat =
      (cond ((a - bin).ult b) 1#32 0#32).toNat + (cond (a.ult bin) 1#32 0#32).toNat :=
    bv32_add_toNat_of_lt (by omega)
  omega

/-- **Relocatable CT Correctness of `fe_sub` Body (`feSubBody_spec`):**
alias-safe (`Fe8Readable` on both inputs): computes `U = (x.val - y.val) mod 2^256` into
`(s0, s1, gp, tp, x26, x27, a1, a2)` and `k = feLazySubK x.val y.val` into `a5`, stopping at
`pcAt subrBase 190` (ready for the 2-byte `c.j .Llazy_fold_sub_reg`). -/
theorem feSubBody_spec {subrBase outPtr xPtr yPtr : BitVec 32} {x y : Fe8}
    {d : MachineData 32} {tr : LeakTrace 32}
    (hal : subrBase.toNat % 2 = 0) (hfit : subrBase.toNat + feSubBodySubr.size ≤ 2 ^ 32)
    (hxAl : isAligned .W32 xPtr = true) (hyAl : isAligned .W32 yPtr = true)
    (ha0 : d.regs.get .a0 = outPtr) (ha1 : d.regs.get .a1 = xPtr) (ha2 : d.regs.get .a2 = yPtr)
    (hrx : Fe8Readable d.dmem xPtr x) (hry : Fe8Readable d.dmem yPtr y) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x feSubBodySubr subrBase)
      (fun st =>
        st.ms.pc = pcAt subrBase 190 ∧
        st.ms.data.dmem = d.dmem ∧
        st.ms.data.regs.get .a0 = outPtr ∧
        st.ms.data.regs.get .sp = d.regs.get .sp ∧
        st.ms.data.regs.get .ra = d.regs.get .ra ∧
        (∃ u : Fe8,
          st.ms.data.regs.get .s0 = u.l0 ∧ st.ms.data.regs.get .s1 = u.l1 ∧
          st.ms.data.regs.get .gp = u.l2 ∧ st.ms.data.regs.get .tp = u.l3 ∧
          st.ms.data.regs.get .x26 = u.l4 ∧ st.ms.data.regs.get .x27 = u.l5 ∧
          st.ms.data.regs.get .a1 = u.l6 ∧ st.ms.data.regs.get .a2 = u.l7 ∧
          u.val = (if x.val < y.val then x.val + 2 ^ 256 - y.val else x.val - y.val) ∧
          (st.ms.data.regs.get .a5).toNat = feLazySubK x.val y.val) ∧
        st.leak = tr ++ feSubBodyLeak subrBase xPtr yPtr)
      ⟨⟨d, pcAt subrBase 0⟩, tr⟩ := by
  rcases d with ⟨rf, dm, csrs⟩
  cases rf
  dsimp only [RegFile.get] at ha0 ha1 ha2
  rw [ha0, ha1, ha2]
  have hsz : feSubBodySubr.size = 190 := by
    rw [feSubBodySubr, size_bioHalfwordsToBytes]; decide
  have halx : ∀ off, off % 4 = 0 → isAligned .W32 (xPtr + BitVec.ofNat 32 off) = true :=
    fun off hoff => isAligned32_add_const hxAl off hoff
  have haly : ∀ off, off % 4 = 0 → isAligned .W32 (yPtr + BitVec.ofNat 32 off) = true :=
    fun off hoff => isAligned32_add_const hyAl off hoff
  rcases hrx with ⟨⟨Rx0, hmx0⟩, ⟨Rx1, hmx1⟩, ⟨Rx2, hmx2⟩, ⟨Rx3, hmx3⟩,
    ⟨Rx4, hmx4⟩, ⟨Rx5, hmx5⟩, ⟨Rx6, hmx6⟩, ⟨Rx7, hmx7⟩⟩
  rcases hry with ⟨⟨Ry0, hmy0⟩, ⟨Ry1, hmy1⟩, ⟨Ry2, hmy2⟩, ⟨Ry3, hmy3⟩,
    ⟨Ry4, hmy4⟩, ⟨Ry5, hmy5⟩, ⟨Ry6, hmy6⟩, ⟨Ry7, hmy7⟩⟩
  -- L0
  refine reloc_lw_off (sz := 2) (off := 0) (rd := .a3) (rs1 := .a1) (v := x.l0) (R := Rx0)
    hal hfit (by omega) (decodeAt_of_hws (by decide) (by decide))
    (by dsimp only [RegFile.get]; rw [BitVec.add_zero]; exact hmx0) (halx 0 (by decide)) ?_
  refine reloc_lw_off (sz := 2) (off := 0) (rd := .a4) (rs1 := .a2) (v := y.l0) (R := Ry0)
    hal hfit (by omega) (decodeAt_of_hws (by decide) (by decide))
    (by dsimp only [RegFile.get]; rw [BitVec.add_zero]; exact hmy0) (haly 0 (by decide)) ?_
  refine reloc_aluBlock_step [(4, .SLTU .t0 .a3 .a4), (4, .SUB .s0 .a3 .a4)]
    hal hfit (decodeAluBlock_of_hws (by decide) (by decide)) ?_
  ralu_norm
  bind_ult hb1 b1 := x.l0, y.l0; bind_eq hu0 u0 := x.l0 - y.l0
  -- L1..L5
  refine reloc_lw_off (sz := 2) (off := 4) (rd := .a3) (rs1 := .a1) (v := x.l1) (R := Rx1)
    hal hfit (by omega) (decodeAt_of_hws (by decide) (by decide)) hmx1 (halx 4 (by decide)) ?_
  refine reloc_lw_off (sz := 2) (off := 4) (rd := .a4) (rs1 := .a2) (v := y.l1) (R := Ry1)
    hal hfit (by omega) (decodeAt_of_hws (by decide) (by decide)) hmy1 (haly 4 (by decide)) ?_
  refine reloc_aluBlock_step [(4, .SLTU .a5 .a3 .t0), (4, .SUB .a3 .a3 .t0),
    (4, .SLTU .t0 .a3 .a4), (4, .SUB .s1 .a3 .a4), (4, .ADD .t0 .t0 .a5)]
    hal hfit (decodeAluBlock_of_hws (by decide) (by decide)) ?_
  ralu_norm
  bind_ult hb1a b1a := x.l1, b1; bind_eq hx1b x1b := x.l1 - b1
  bind_ult hb1b b1b := x1b, y.l1; bind_eq hu1 u1 := x1b - y.l1; bind_eq hb2 b2 := b1b + b1a
  refine reloc_lw_off (sz := 2) (off := 8) (rd := .a3) (rs1 := .a1) (v := x.l2) (R := Rx2)
    hal hfit (by omega) (decodeAt_of_hws (by decide) (by decide)) hmx2 (halx 8 (by decide)) ?_
  refine reloc_lw_off (sz := 2) (off := 8) (rd := .a4) (rs1 := .a2) (v := y.l2) (R := Ry2)
    hal hfit (by omega) (decodeAt_of_hws (by decide) (by decide)) hmy2 (haly 8 (by decide)) ?_
  refine reloc_aluBlock_step [(4, .SLTU .a5 .a3 .t0), (4, .SUB .a3 .a3 .t0),
    (4, .SLTU .t0 .a3 .a4), (4, .SUB .gp .a3 .a4), (4, .ADD .t0 .t0 .a5)]
    hal hfit (decodeAluBlock_of_hws (by decide) (by decide)) ?_
  ralu_norm
  bind_ult hb2a b2a := x.l2, b2; bind_eq hx2b x2b := x.l2 - b2
  bind_ult hb2b b2b := x2b, y.l2; bind_eq hu2 u2 := x2b - y.l2; bind_eq hb3 b3 := b2b + b2a
  refine reloc_lw_off (sz := 2) (off := 12) (rd := .a3) (rs1 := .a1) (v := x.l3) (R := Rx3)
    hal hfit (by omega) (decodeAt_of_hws (by decide) (by decide)) hmx3 (halx 12 (by decide)) ?_
  refine reloc_lw_off (sz := 2) (off := 12) (rd := .a4) (rs1 := .a2) (v := y.l3) (R := Ry3)
    hal hfit (by omega) (decodeAt_of_hws (by decide) (by decide)) hmy3 (haly 12 (by decide)) ?_
  refine reloc_aluBlock_step [(4, .SLTU .a5 .a3 .t0), (4, .SUB .a3 .a3 .t0),
    (4, .SLTU .t0 .a3 .a4), (4, .SUB .tp .a3 .a4), (4, .ADD .t0 .t0 .a5)]
    hal hfit (decodeAluBlock_of_hws (by decide) (by decide)) ?_
  ralu_norm
  bind_ult hb3a b3a := x.l3, b3; bind_eq hx3b x3b := x.l3 - b3
  bind_ult hb3b b3b := x3b, y.l3; bind_eq hu3 u3 := x3b - y.l3; bind_eq hb4 b4 := b3b + b3a
  refine reloc_lw_off (sz := 2) (off := 16) (rd := .a3) (rs1 := .a1) (v := x.l4) (R := Rx4)
    hal hfit (by omega) (decodeAt_of_hws (by decide) (by decide)) hmx4 (halx 16 (by decide)) ?_
  refine reloc_lw_off (sz := 2) (off := 16) (rd := .a4) (rs1 := .a2) (v := y.l4) (R := Ry4)
    hal hfit (by omega) (decodeAt_of_hws (by decide) (by decide)) hmy4 (haly 16 (by decide)) ?_
  refine reloc_aluBlock_step [(4, .SLTU .a5 .a3 .t0), (4, .SUB .a3 .a3 .t0),
    (4, .SLTU .t0 .a3 .a4), (4, .SUB .x26 .a3 .a4), (4, .ADD .t0 .t0 .a5)]
    hal hfit (decodeAluBlock_of_hws (by decide) (by decide)) ?_
  ralu_norm
  bind_ult hb4a b4a := x.l4, b4; bind_eq hx4b x4b := x.l4 - b4
  bind_ult hb4b b4b := x4b, y.l4; bind_eq hu4 u4 := x4b - y.l4; bind_eq hb5 b5 := b4b + b4a
  refine reloc_lw_off (sz := 2) (off := 20) (rd := .a3) (rs1 := .a1) (v := x.l5) (R := Rx5)
    hal hfit (by omega) (decodeAt_of_hws (by decide) (by decide)) hmx5 (halx 20 (by decide)) ?_
  refine reloc_lw_off (sz := 2) (off := 20) (rd := .a4) (rs1 := .a2) (v := y.l5) (R := Ry5)
    hal hfit (by omega) (decodeAt_of_hws (by decide) (by decide)) hmy5 (haly 20 (by decide)) ?_
  refine reloc_aluBlock_step [(4, .SLTU .a5 .a3 .t0), (4, .SUB .a3 .a3 .t0),
    (4, .SLTU .t0 .a3 .a4), (4, .SUB .x27 .a3 .a4), (4, .ADD .t0 .t0 .a5)]
    hal hfit (decodeAluBlock_of_hws (by decide) (by decide)) ?_
  ralu_norm
  bind_ult hb5a b5a := x.l5, b5; bind_eq hx5b x5b := x.l5 - b5
  bind_ult hb5b b5b := x5b, y.l5; bind_eq hu5 u5 := x5b - y.l5; bind_eq hb6 b6 := b5b + b5a
  -- L6
  refine reloc_lw_off (sz := 2) (off := 24) (rd := .a3) (rs1 := .a1) (v := x.l6) (R := Rx6)
    hal hfit (by omega) (decodeAt_of_hws (by decide) (by decide)) hmx6 (halx 24 (by decide)) ?_
  refine reloc_lw_off (sz := 2) (off := 24) (rd := .a4) (rs1 := .a2) (v := y.l6) (R := Ry6)
    hal hfit (by omega) (decodeAt_of_hws (by decide) (by decide)) hmy6 (haly 24 (by decide)) ?_
  refine reloc_aluBlock_step [(4, .SLTU .t1 .a3 .t0), (4, .SUB .a3 .a3 .t0),
    (4, .SLTU .t0 .a3 .a4), (4, .SUB .a5 .a3 .a4), (4, .ADD .t0 .t0 .t1)]
    hal hfit (decodeAluBlock_of_hws (by decide) (by decide)) ?_
  ralu_norm
  bind_ult hb6a b6a := x.l6, b6; bind_eq hx6b x6b := x.l6 - b6
  bind_ult hb6b b6b := x6b, y.l6; bind_eq hu6 u6 := x6b - y.l6; bind_eq hb7 b7 := b6b + b6a
  -- L7 + predictor k = b + z
  refine reloc_lw_off (sz := 2) (off := 28) (rd := .a1) (rs1 := .a1) (v := x.l7) (R := Rx7)
    hal hfit (by omega) (decodeAt_of_hws (by decide) (by decide)) hmx7 (halx 28 (by decide)) ?_
  refine reloc_lw_off (sz := 2) (off := 28) (rd := .a2) (rs1 := .a2) (v := y.l7) (R := Ry7)
    hal hfit (by omega) (decodeAt_of_hws (by decide) (by decide)) hmy7 (haly 28 (by decide)) ?_
  refine reloc_aluBlock_step [(4, .SLTU .a4 .a1 .t0), (4, .SUB .a1 .a1 .t0),
    (4, .SLTU .t0 .a1 .a2), (4, .SUB .a2 .a1 .a2), (4, .ADD .t0 .t0 .a4),
    (4, .SLTU .a4 .a2 .t0),
    (2, .ADD .a1 .x0 .a5), (2, .ADD .t0 .t0 .a4), (2, .ADD .a5 .x0 .t0)]
    hal hfit (decodeAluBlock_of_hws (by decide) (by decide)) ?_
  ralu_norm
  bind_ult hb7a b7a := x.l7, b7; bind_eq hx7b x7b := x.l7 - b7
  bind_ult hb7b b7b := x7b, y.l7; bind_eq hu7 u7 := x7b - y.l7; bind_eq hb8 b8 := b7b + b7a
  bind_ult hze z := u7, b8; bind_eq hke k := b8 + z
  rw [BitVec.zero_add, BitVec.zero_add]
  have ⟨h0, hle1⟩ := bv32_sub_borrow_nat x.l0 y.l0; rw [hu0] at h0; rw [hb1] at h0 hle1
  have ⟨h1, hle2⟩ := bv32_sbb_spec x.l1 y.l1 b1 hle1
  rw [hb1a, hx1b, hb1b, hu1, hb2] at h1; rw [hb1a, hx1b, hb1b, hb2] at hle2
  have ⟨h2, hle3⟩ := bv32_sbb_spec x.l2 y.l2 b2 hle2
  rw [hb2a, hx2b, hb2b, hu2, hb3] at h2; rw [hb2a, hx2b, hb2b, hb3] at hle3
  have ⟨h3, hle4⟩ := bv32_sbb_spec x.l3 y.l3 b3 hle3
  rw [hb3a, hx3b, hb3b, hu3, hb4] at h3; rw [hb3a, hx3b, hb3b, hb4] at hle4
  have ⟨h4, hle5⟩ := bv32_sbb_spec x.l4 y.l4 b4 hle4
  rw [hb4a, hx4b, hb4b, hu4, hb5] at h4; rw [hb4a, hx4b, hb4b, hb5] at hle5
  have ⟨h5, hle6⟩ := bv32_sbb_spec x.l5 y.l5 b5 hle5
  rw [hb5a, hx5b, hb5b, hu5, hb6] at h5; rw [hb5a, hx5b, hb5b, hb6] at hle6
  have ⟨h6, hle7⟩ := bv32_sbb_spec x.l6 y.l6 b6 hle6
  rw [hb6a, hx6b, hb6b, hu6, hb7] at h6; rw [hb6a, hx6b, hb6b, hb7] at hle7
  have ⟨h7, hle8⟩ := bv32_sbb_spec x.l7 y.l7 b7 hle7
  rw [hb7a, hx7b, hb7b, hu7, hb8] at h7; rw [hb7a, hx7b, hb7b, hb8] at hle8
  have hdiff : Fe8.val ⟨u0, u1, u2, u3, u4, u5, u6, u7⟩ + y.val = x.val + b8.toNat * 2 ^ 256 := by
    dsimp only [Fe8.val]; omega
  have hlt := Fe8.val_lt ⟨u0, u1, u2, u3, u4, u5, u6, u7⟩
  have hxlt := x.val_lt; have hylt := y.val_lt
  have hb8Eq : b8.toNat = if x.val < y.val then 1 else 0 := by split <;> omega
  have huEq : Fe8.val ⟨u0, u1, u2, u3, u4, u5, u6, u7⟩ =
      if x.val < y.val then x.val + 2 ^ 256 - y.val else x.val - y.val := by
    split at hb8Eq <;> split <;> omega
  refine .done _ ⟨rfl, rfl, rfl, rfl, rfl,
    ⟨⟨u0, u1, u2, u3, u4, u5, u6, u7⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, huEq, ?_⟩, ?_⟩
  · have hkn : k.toNat = b8.toNat + z.toNat := by
      have hzle : z.toNat ≤ 1 := by rw [← hze]; cases u7.ult b8 <;> decide
      exact hke ▸ bv32_add_toNat_of_lt (by omega)
    have hzeq : z.toNat = if u7.toNat < b8.toNat then 1 else 0 := by
      rw [← hze]; simp only [BitVec.ult]; by_cases h : u7.toNat < b8.toNat <;> simp [h]
    have hu7div : Fe8.val ⟨u0, u1, u2, u3, u4, u5, u6, u7⟩ / 2 ^ 224 = u7.toNat := by
      dsimp only [Fe8.val]
      have := u0.isLt; have := u1.isLt; have := u2.isLt; have := u3.isLt
      have := u4.isLt; have := u5.isLt; have := u6.isLt; have := u7.isLt; omega
    unfold feLazySubK
    dsimp only [RegFile.get]
    rw [hkn, ← huEq, hu7div, ← hb8Eq, hzeq]
  · dsimp only [RegFile.get, feSubBodyLeak, lazyAddSubLimbLeak]
    simp only [List.append_assoc, List.cons_append, List.nil_append, BitVec.add_zero]

/-- **Full End-to-End Relocatable `fe_sub` Theorem (`feSub_spec`):**
composes `feSubBody_spec` + 2-byte `c.j .Llazy_fold_sub_reg` + `lazyFoldSub_spec` +
`P256FieldMath.feLazySub_spec` (alias-safe across all 8 sharing P-256 binaries!). -/
theorem feSub_spec {img : ByteArray} {baseAddr subBase foldBase outPtr xPtr yPtr : BitVec 32}
    {x y old : Fe8} {d : MachineData 32} {R : Mem 32 → Prop} {tr : LeakTrace 32} {delta : Int64}
    (halImg : baseAddr.toNat % 2 = 0) (hfitImg : baseAddr.toNat + img.size ≤ 2 ^ 32)
    (hsubBody : SubImageAt img feSubBodySubr baseAddr subBase)
    (hsubFold : SubImageAt img lazyFoldSubSubr baseAddr foldBase)
    (halSub : subBase.toNat % 2 = 0) (halFold : foldBase.toNat % 2 = 0)
    (hjOff : subBase.toNat - baseAddr.toNat + 190 < img.size)
    (hjDec : decodeAt img (subBase.toNat - baseAddr.toNat + 190) =
      some (2, ⟨.JAL .x0 (.int64 delta)⟩))
    (hjTarget : ((subBase.toNat - baseAddr.toNat + 190 : Nat) : Int) + delta.toInt =
      ((foldBase.toNat - baseAddr.toNat : Nat) : Int))
    (houtAl : isAligned .W32 outPtr = true) (hxAl : isAligned .W32 xPtr = true)
    (hyAl : isAligned .W32 yPtr = true)
    (ha0 : d.regs.get .a0 = outPtr) (ha1 : d.regs.get .a1 = xPtr) (ha2 : d.regs.get .a2 = yPtr)
    (hrx : Fe8Readable d.dmem xPtr x) (hry : Fe8Readable d.dmem yPtr y)
    (hmem : d.dmem =⋆ fe8At outPtr old ⋆ R) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x img baseAddr)
      (fun st =>
        st.ms.pc = Int64.ofBitVec (((d.regs.get .ra) &&& ~~~1#32).zeroExtend 64) ∧
        st.ms.data.regs.get .a0 = outPtr ∧
        st.ms.data.regs.get .sp = d.regs.get .sp ∧
        st.ms.data.regs.get .ra = d.regs.get .ra ∧
        (∃ out : Fe8,
          out.val = feLazySub x.val y.val ∧ out.val < 2 ^ 256 ∧
          (out.val : Int) % (p256 : Int) = ((x.val : Int) - (y.val : Int)) % (p256 : Int) ∧
          st.ms.data.dmem =⋆ fe8At outPtr out ⋆ R) ∧
        st.leak = tr ++ feSubBodyLeak subBase xPtr yPtr ++
          [.fetch (subBase + 190#32) 2, .jump] ++
          lazyFoldSubLeak foldBase outPtr (d.regs.get .ra))
      ⟨⟨d, pcAt subBase 0⟩, tr⟩ := by
  have hfitB : subBase.toNat + feSubBodySubr.size ≤ 2 ^ 32 := by
    have := hsubBody.1; have := hsubBody.2.2.1; omega
  have hfitF : foldBase.toNat + lazyFoldSubSubr.size ≤ 2 ^ 32 := by
    have := hsubFold.1; have := hsubFold.2.2.1; omega
  have hev1 := eventually_byteStepCT_subimage hsubBody
    (feSubBody_spec (tr := tr) halSub hfitB hxAl hyAl ha0 ha1 ha2 hrx hry)
  refine eventually_trans _ _ _ _ hev1 fun st1 h1 => ?_
  rcases h1 with ⟨hpc1, hdm1, ha01, hsp1, hra1, ⟨u, hs01, hs11, hgp1, htp1, hx261, hx271,
    ha11, ha21, huVal, ha51⟩, hlk1⟩
  have hpc1Eq : st1.ms.pc = pcAt baseAddr (subBase.toNat - baseAddr.toNat + 190) := by
    rw [hpc1]; unfold pcAt; congr 2; apply BitVec.eq_of_toNat_eq
    have := hsubBody.2.1; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rcases st1 with ⟨⟨d1, pc1⟩, tr1⟩
  dsimp only at hpc1Eq hdm1 ha01 hsp1 hra1 hs01 hs11 hgp1 htp1 hx261 hx271 ha11 ha21 ha51 hlk1
  subst hpc1Eq hlk1
  have hleBase := hsubFold.2.1
  have hloJ : 0 ≤ ((subBase.toNat - baseAddr.toNat + 190 : Nat) : Int) + delta.toInt := by omega
  have htoNatJ : (((subBase.toNat - baseAddr.toNat + 190 : Nat) : Int) + delta.toInt).toNat =
      foldBase.toNat - baseAddr.toNat := by omega
  refine reloc_jal_step (sz := 2) (rd := .x0) (delta := delta) halImg hfitImg hjOff hjDec hloJ
    (by have := hsubFold.2.2.1; have := hsubFold.1; omega) (by rw [htoNatJ]; omega) ?_
  have hx0 : d1.regs.set .x0
      (baseAddr + BitVec.ofNat 32 (subBase.toNat - baseAddr.toNat + 190 + 2)) =
      d1.regs := by simp [RegFile.set]
  have hpcFold : pcAt baseAddr
      (((subBase.toNat - baseAddr.toNat + 190 : Nat) : Int) + delta.toInt).toNat =
      pcAt foldBase 0 := by
    rw [htoNatJ]; unfold pcAt; congr 2; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [hx0, hpcFold]
  have hspec := feLazySub_spec x.val_lt y.val_lt
  have hk4 : (d1.regs.get .a5).toNat ≤ 4 := by rw [ha51]; omega
  have hev2 := eventually_byteStepCT_subimage hsubFold
    (lazyFoldSub_spec (tr := tr ++ feSubBodyLeak subBase xPtr yPtr ++
        [.fetch (baseAddr + BitVec.ofNat 32 (subBase.toNat - baseAddr.toNat + 190)) 2, .jump])
      halFold hfitF houtAl hk4 ha01 hs01 hs11 hgp1 htp1 hx261 hx271 ha11 ha21 rfl
      (hdm1.symm ▸ hmem))
  refine eventually_weaken _ _ _ _ (fun st2 h2 => ?_) hev2
  rcases h2 with ⟨hpc2, ha02, hsp2, hra2, ⟨out, houtVal, hdm2⟩, hlk2⟩
  have hfeEq : out.val = feLazySub x.val y.val := by
    rw [houtVal, huVal, ha51]
    unfold feLazySub
    have hk2 : feLazySubK x.val y.val ≤ 2 := hspec.1
    have hdel : p256Delta < 2 ^ 224 := p256Delta_lt_pow224
    have hmul : feLazySubK x.val y.val * p256Delta ≤ 2 * p256Delta :=
      Nat.mul_le_mul_right p256Delta hk2
    have h4eq : ((if x.val < y.val then x.val + 2 ^ 256 - y.val else x.val - y.val) + 4 * 2 ^ 256 -
        feLazySubK x.val y.val * p256Delta) =
        ((if x.val < y.val then x.val + 2 ^ 256 - y.val else x.val - y.val) + 2 * 2 ^ 256 -
          feLazySubK x.val y.val * p256Delta) + 2 * 2 ^ 256 := by omega
    rw [h4eq, Nat.add_mul_mod_self_right]
  refine ⟨hra1 ▸ hpc2, ha02, hsp1 ▸ hsp2, hra1 ▸ hra2,
    ⟨out, hfeEq, hfeEq ▸ hspec.2.1, hfeEq ▸ hspec.2.2.2, hdm2⟩, ?_⟩
  have haddr : baseAddr + BitVec.ofNat 32 (subBase.toNat - baseAddr.toNat + 190) =
      subBase + 190#32 := by
    apply BitVec.eq_of_toNat_eq
    have := hsubBody.2.1; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [hlk2, haddr, hra1]

/-! ### `SubImageAt` Certificates for `fe_sub` Body (8 Binaries!) -/

theorem feSubBody_subimage_xyzz_kg :
    SubImageAt (bioImageBytes p256_1core_xyzz_kg) feSubBodySubr 0#32 0x5bc#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)
theorem feSubBody_subimage_ecdh_1core :
    SubImageAt (bioImageBytes p256_ecdh_1core) feSubBodySubr 0#32 0xa08#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)
theorem feSubBody_subimage_ecdh_3core_c0 :
    SubImageAt (bioImageBytes p256_ecdh_3core_c0) feSubBodySubr 0#32 0x184#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)
theorem feSubBody_subimage_ecdh_3core_c1 :
    SubImageAt (bioImageBytes p256_ecdh_3core_c1) feSubBodySubr 0#32 0x0c0#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)
theorem feSubBody_subimage_ecdh_3core_c2 :
    SubImageAt (bioImageBytes p256_ecdh_3core_c2) feSubBodySubr 0#32 0x0c0#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)
theorem feSubBody_subimage_ecdh_4core_c0 :
    SubImageAt (bioImageBytes p256_ecdh_4core_c0) feSubBodySubr 0#32 0x544#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)
theorem feSubBody_subimage_ecdh_4core_c1 :
    SubImageAt (bioImageBytes p256_ecdh_4core_c1) feSubBodySubr 0#32 0x4dc#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)
theorem feSubBody_subimage_ecdh_4core_c3 :
    SubImageAt (bioImageBytes p256_ecdh_4core_c3) feSubBodySubr 0#32 0x5c8#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Subr
