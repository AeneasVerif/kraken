/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0ValidateGates
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519Spec
public import LeanQbe.T.Examples.Crypto.Sha512.Spec
public import LeanQbe.T.Examples.Crypto.Sha256.Spec
import Kraken.RISCV.Regs
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Logic.FrameCalc.Lemmas
meta import LeanQbe.T.Logic.FrameCalc.Tactic

/-!
# Soundness of `validate_image` on `bao1x-boot0.img` under Trace-Specific `SigCheckRunContract`
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0ValidateSound`)

Strictly `<= std3` (`[propext, Classical.choice, Quot.sound]`), zero-`sorry`,
zero-`native_decide`, zero-`bv_decide`, zero-custom-axiom proofs operating directly on the exact
`93,296`-byte `bao1x-boot0.img` binary under `Boot0Steps`.

Contains:
1. Machine-code proofs of Gates 4b, 5a, 5b-branch, 5c, 5d, 5e (including FIDO2 `aad_len ≤ 60`
   at `0x6000_b4ce..0x6000_b4d2`), Gate 6 (verified jump-table `0x6000_b856: c.jr a1` + ARB),
   Gate 7 (`Ok (k, ~~~k, tag, imgBase ^^^ tag)` sret packaging), and `sites_exact`.
2. Hardware-faithful, trace-specific, zero-axiom `SigCheckRunContract env oracle hRun` bound to
   a single `ValidateImageRun` (zero universal `∀ stCall` quantifier over write-blind `MmioEnv`!):
   enforces 164-byte `Option<EdwardsPoint>` sret (`MemHasExtPoint160`) at `PC_VERIFYING_KEY_NEW`,
   full 192-byte `MemHasVerifyingKey` (`DisjointFromStack 192`), prefix-faithful
   `Sha512HasherHolds` (`log` + `dmem`), and `CombohashPrehashedConsistent` /
   `CombohashStrictConsistent`, plus the conditional Phase-2B RFC 8032 modular composition
   constructor `sigCheckCallContract_mk_rfc8032` and zero-hypothesis non-vacuity witnesses
   (`sha512HasherHolds_nonvacuous_prefix`, `memHasVerifyingKey_nonvacuous_boot0_pubkeys`,
   `rfc8032_strict_sig_nonvacuous`).
3. End-to-end `Boot0Steps`-chained `ValidateImageRun`, `ValidateImageRun.toBoot0Steps`, and the
   master soundness theorem `bao1xBoot0_validate_image_sound`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

open Kraken.RISCV
open LeanQbe.T.Examples.Crypto.Ed25519
open LeanQbe.T.Examples.Crypto.Sha512.Spec
open LeanQbe.T.Examples.Crypto.Sha256

/-! ## 1. Private Jump-Table Helpers -/

private theorem validTargetFuncCode_lt8 {target fc : BitVec 32}
    (h : ValidTargetFunctionCode target fc) : fc.toNat < 8 := by
  unfold ValidTargetFunctionCode at h
  split at h
  · subst h; decide
  · split at h
    · rcases h with rfl | rfl <;> decide
    · split at h
      · rcases h with rfl | rfl | rfl | rfl <;> decide
      · exact False.elim h

private theorem jt_landing (env : MmioEnv 32) (sL : MmioState 32) (off : BitVec 32)
    (hPcL : sL.mach.pc = pc64 0x6000_b8bc#32) (hA0L : sL.mach.data.regs.get .a0 = off) :
    ∃ sOut, Boot0Steps env 2 sL sOut ∧
      sOut.mach.data.dmem = sL.mach.data.dmem ∧ sOut.mmioLog = sL.mmioLog ∧
      pc32 sOut = 0x6000_b8c2#32 ∧ sOut.mach.data.regs.get .s0 = (ONEWAY_START ||| off) := by
  obtain ⟨t1, hl1, hPct1, hRt1, hDt1, hLt1⟩ := step_lui hPcL
    (by decide : boot0FetchDecode 0x6000_b8bc#32 = some (4, ⟨.LUI .s0 (.int64 0x603da)⟩))
  obtain ⟨t2, hl2, hPct2, hRt2, hDt2, hLt2⟩ := step_or (pc64_rw hPct1 (by decide))
    (by rw [hRt1, rget_eq (by decide)]) (by rw [hRt1, rget_ne (by decide), hA0L])
    (by decide : boot0FetchDecode 0x6000_b8c0#32 = some (2, ⟨.OR .s0 .s0 .a0⟩))
  exact ⟨t2, .step hl1 (.step hl2 (.refl (cfg := bao1xCfg) t2)),
    hDt2.trans hDt1, hLt2.trans hLt1, by unfold pc32; rw [hPct2, pc32_pc64]; decide,
    by rw [hRt2, rget_eq (by decide)]; rfl⟩

/-! ## 2. Security Gates 4b, 5a, 5b-Branch, 5c–5e, 6 (Jump Table + ARB), 7 (Ok Packaging) -/

public section

/-- **Gate 4b — Burned-In `SecurityConfiguration` `FunctionCode` Soundness:**
For all 3 burned-in `bao1x-boot0.img` configs, membership in `cfg.fcPtr[0..cfg.fcLen)` directly
implies `ValidTargetFunctionCode cfg.imgBase fc`. -/
private theorem bao1xBoot0_secConfig_validTargetFuncCode {dmem : Mem 32}
    (hLayout : Bao1xMmioMemLayout dmem) (cfg : Boot0SecConfig)
    (hCfg : cfg = secCfgBoot0Self ∨ cfg = secCfgBoot0ToBoot1 ∨ cfg = secCfgBoot0ToAltBoot1)
    (fc : BitVec 32)
    (hMem : ∃ j : Nat, j < cfg.fcLen.toNat ∧
      memLoadU32 dmem (cfg.fcPtr + BitVec.ofNat 32 (4 * j)) fc) :
    ValidTargetFunctionCode cfg.imgBase fc := by
  have hSz : bao1xBoot0Size = 93296 := rfl
  rcases hCfg with rfl | rfl | rfl
  · rcases hMem with ⟨j, hj, hLoad⟩
    have hj0 : j = 0 := by simp [secCfgBoot0Self] at hj; omega
    subst hj0
    have hRom := boot0_rom_loadU32 hLayout 0x14d8c (by rw [hSz]; omega)
    have hA : secCfgBoot0Self.fcPtr + BitVec.ofNat 32 0 =
        BOOT0_START + BitVec.ofNat 32 0x14d8c := by decide
    rw [hA] at hLoad; rw [bao1xBoot0_secConfigs_exact.2.2.2.2.2.1] at hRom
    have hEq := Option.some.inj (hLoad.symm.trans hRom)
    have hFc : fc = 1#32 := BitVec.eq_of_toNat_eq (by omega)
    unfold ValidTargetFunctionCode secCfgBoot0Self; simp [hFc]
  · rcases hMem with ⟨j, hj, hLoad⟩
    have hj2 : j = 0 ∨ j = 1 := by simp [secCfgBoot0ToBoot1] at hj; omega
    unfold ValidTargetFunctionCode secCfgBoot0ToBoot1
    have hNe : BOOT1_START ≠ BOOT0_START := by decide
    simp only [hNe, ↓reduceIte]
    rcases hj2 with rfl | rfl
    · have hRom := boot0_rom_loadU32 hLayout 0x14dbc (by rw [hSz]; omega)
      have hA : secCfgBoot0ToBoot1.fcPtr + BitVec.ofNat 32 0 =
          BOOT0_START + BitVec.ofNat 32 0x14dbc := by decide
      rw [hA] at hLoad; rw [bao1xBoot0_secConfigs_exact.2.2.2.2.2.2.2.2.2.2.2.1] at hRom
      have hEq := Option.some.inj (hLoad.symm.trans hRom)
      exact Or.inl (BitVec.eq_of_toNat_eq (by omega))
    · have hRom := boot0_rom_loadU32 hLayout 0x14dc0 (by rw [hSz]; omega)
      have hA : secCfgBoot0ToBoot1.fcPtr + BitVec.ofNat 32 4 =
          BOOT0_START + BitVec.ofNat 32 0x14dc0 := by decide
      rw [hA] at hLoad; rw [bao1xBoot0_secConfigs_exact.2.2.2.2.2.2.2.2.2.2.2.2.1] at hRom
      have hEq := Option.some.inj (hLoad.symm.trans hRom)
      exact Or.inr (BitVec.eq_of_toNat_eq (by omega))
  · rcases hMem with ⟨j, hj, hLoad⟩
    have hj3 : j = 0 ∨ j = 1 ∨ j = 2 := by simp [secCfgBoot0ToAltBoot1] at hj; omega
    unfold ValidTargetFunctionCode secCfgBoot0ToAltBoot1
    have hNe0 : LOADER_START ≠ BOOT0_START := by decide
    have hNe1 : LOADER_START ≠ BOOT1_START := by decide
    simp only [hNe0, hNe1, ↓reduceIte]
    rcases hj3 with rfl | rfl | rfl
    · have hRom := boot0_rom_loadU32 hLayout 0x14e10 (by rw [hSz]; omega)
      have hA : secCfgBoot0ToAltBoot1.fcPtr + BitVec.ofNat 32 0 =
          BOOT0_START + BitVec.ofNat 32 0x14e10 := by decide
      rw [hA] at hLoad
      rw [bao1xBoot0_secConfigs_exact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hRom
      have hEq := Option.some.inj (hLoad.symm.trans hRom)
      exact Or.inl (BitVec.eq_of_toNat_eq (by omega))
    · have hRom := boot0_rom_loadU32 hLayout 0x14e14 (by rw [hSz]; omega)
      have hA : secCfgBoot0ToAltBoot1.fcPtr + BitVec.ofNat 32 4 =
          BOOT0_START + BitVec.ofNat 32 0x14e14 := by decide
      rw [hA] at hLoad
      rw [bao1xBoot0_secConfigs_exact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hRom
      have hEq := Option.some.inj (hLoad.symm.trans hRom)
      exact Or.inr (Or.inl (BitVec.eq_of_toNat_eq (by omega)))
    · have hRom := boot0_rom_loadU32 hLayout 0x14e18 (by rw [hSz]; omega)
      have hA : secCfgBoot0ToAltBoot1.fcPtr + BitVec.ofNat 32 8 =
          BOOT0_START + BitVec.ofNat 32 0x14e18 := by decide
      rw [hA] at hLoad
      rw [bao1xBoot0_secConfigs_exact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2] at hRom
      have hEq := Option.some.inj (hLoad.symm.trans hRom)
      exact Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq (by omega))))

/-- **Gate 5a (`bao1xBoot0_validateImage_tagNonZero_gate`, `0x6000_aa6e..0x6000_aa94`):**
Executes all 13 instructions of the key-slot tag read + LE reassembly + zero skip on
`bao1x-boot0.img`: reaches `0x6000_aa94` **iff** `tag ≠ 0#32` (else skips to `0x6000_ad3e`). -/
private theorem bao1xBoot0_validateImage_tagNonZero_gate (env : MmioEnv 32) (st : MmioState 32)
    (pkSlotPtr : BitVec 32) (b0 b1 b2 b3 : BitVec 8)
    (hPc : st.mach.pc = pc64 0x6000_aa6e#32) (hS11 : st.mach.data.regs.get .s11 = pkSlotPtr)
    (hB0 : memLoadU8 st.mach.data.dmem (pkSlotPtr + 32#32) b0)
    (hB1 : memLoadU8 st.mach.data.dmem (pkSlotPtr + 33#32) b1)
    (hB2 : memLoadU8 st.mach.data.dmem (pkSlotPtr + 34#32) b2)
    (hB3 : memLoadU8 st.mach.data.dmem (pkSlotPtr + 35#32) b3) :
    let tag : BitVec 32 :=
      ((b1.zeroExtend 32 <<< 8) ||| b0.zeroExtend 32) |||
      ((b2.zeroExtend 32 <<< 16) ||| (b3.zeroExtend 32 <<< 24))
    ∃ st', Boot0Steps env 13 st st' ∧
      st'.mach.data.dmem = st.mach.data.dmem ∧ st'.mmioLog = st.mmioLog ∧
      st'.mach.data.regs.get .s7 = st.mach.data.regs.get .s7 + 36#32 ∧
      st'.mach.data.regs.get .s9 = st.mach.data.regs.get .s9 + 1#32 ∧
      (pc32 st' = 0x6000_aa94#32 ↔ tag ≠ 0#32) ∧
      (pc32 st' = 0x6000_ad3e#32 ↔ tag = 0#32) := by
  intro tag
  obtain ⟨s1, h1, hPc1, hR1, hD1, hL1⟩ := step_lbu_m2 (b := b1) hPc (by rw [hS11]; exact hB1)
    (by decide : boot0FetchDecode 0x6000_aa6e#32 = some (4, ⟨.LBU .a0 ⟨.s11, .int64 33⟩⟩))
  obtain ⟨s2, h2, hPc2, hR2, hD2, hL2⟩ := step_lbu_m2 (b := b0) (pc64_rw hPc1 (by decide))
    (by rw [hD1, hR1, rget_ne (by decide), hS11]; exact hB0)
    (by decide : boot0FetchDecode 0x6000_aa72#32 = some (4, ⟨.LBU .a1 ⟨.s11, .int64 32⟩⟩))
  obtain ⟨s3, h3, hPc3, hR3, hD3, hL3⟩ := step_lbu_m2 (b := b2) (pc64_rw hPc2 (by decide))
    (by rw [hD2, hD1, hR2, rget_ne (by decide), hR1, rget_ne (by decide), hS11]; exact hB2)
    (by decide : boot0FetchDecode 0x6000_aa76#32 = some (4, ⟨.LBU .a2 ⟨.s11, .int64 34⟩⟩))
  obtain ⟨s4, h4, hPc4, hR4, hD4, hL4⟩ := step_lbu_m2 (b := b3) (pc64_rw hPc3 (by decide))
    (by rw [hD3, hD2, hD1, hR3, rget_ne (by decide), hR2, rget_ne (by decide),
            hR1, rget_ne (by decide), hS11]; exact hB3)
    (by decide : boot0FetchDecode 0x6000_aa7a#32 = some (4, ⟨.LBU .a3 ⟨.s11, .int64 35⟩⟩))
  obtain ⟨s5, h5, hPc5, hR5, hD5, hL5⟩ := step_slli (pc64_rw hPc4 (by decide)) (by decide)
    (by rw [hR4, rget_ne (by decide), hR3, rget_ne (by decide), hR2, rget_ne (by decide),
            hR1, rget_eq (by decide)])
    (by decide : boot0FetchDecode 0x6000_aa7e#32 = some (2, ⟨.SLLI .a0 .a0 8⟩))
  obtain ⟨s6, h6, hPc6, hR6, hD6, hL6⟩ := step_or (pc64_rw hPc5 (by decide))
    (by rw [hR5, rget_eq (by decide)])
    (by rw [hR5, rget_ne (by decide), hR4, rget_ne (by decide), hR3, rget_ne (by decide),
            hR2, rget_eq (by decide)])
    (by decide : boot0FetchDecode 0x6000_aa80#32 = some (2, ⟨.OR .a0 .a0 .a1⟩))
  obtain ⟨s7, h7, hPc7, hR7, hD7, hL7⟩ := step_addi (pc64_rw hPc6 (by decide))
    (by rw [hR6, rget_ne (by decide), hR5, rget_ne (by decide), hR4, rget_ne (by decide),
            hR3, rget_ne (by decide), hR2, rget_ne (by decide), hR1, rget_ne (by decide)])
    (by decide : boot0FetchDecode 0x6000_aa82#32 = some (4, ⟨.ADDI .s7 .s7 (.int64 36)⟩))
  obtain ⟨s8, h8, hPc8, hR8, hD8, hL8⟩ := step_slli (pc64_rw hPc7 (by decide)) (by decide)
    (by rw [hR7, rget_ne (by decide), hR6, rget_ne (by decide), hR5, rget_ne (by decide),
            hR4, rget_ne (by decide), hR3, rget_eq (by decide)])
    (by decide : boot0FetchDecode 0x6000_aa86#32 = some (2, ⟨.SLLI .a2 .a2 16⟩))
  obtain ⟨s9, h9, hPc9, hR9, hD9, hL9⟩ := step_slli (pc64_rw hPc8 (by decide)) (by decide)
    (by rw [hR8, rget_ne (by decide), hR7, rget_ne (by decide), hR6, rget_ne (by decide),
            hR5, rget_ne (by decide), hR4, rget_eq (by decide)])
    (by decide : boot0FetchDecode 0x6000_aa88#32 = some (2, ⟨.SLLI .a3 .a3 24⟩))
  obtain ⟨s10, h10, hPc10, hR10, hD10, hL10⟩ := step_or (pc64_rw hPc9 (by decide))
    (by rw [hR9, rget_ne (by decide), hR8, rget_eq (by decide)])
    (by rw [hR9, rget_eq (by decide)])
    (by decide : boot0FetchDecode 0x6000_aa8a#32 = some (2, ⟨.OR .a2 .a2 .a3⟩))
  obtain ⟨s11, h11, hPc11, hR11, hD11, hL11⟩ := step_or (pc64_rw hPc10 (by decide))
    (by rw [hR10, rget_ne (by decide), hR9, rget_ne (by decide), hR8, rget_ne (by decide),
            hR7, rget_ne (by decide), hR6, rget_eq (by decide)])
    (by rw [hR10, rget_eq (by decide)])
    (by decide : boot0FetchDecode 0x6000_aa8c#32 = some (2, ⟨.OR .a0 .a0 .a2⟩))
  obtain ⟨s12, h12, hPc12, hR12, hD12, hL12⟩ := step_addi (pc64_rw hPc11 (by decide))
    (by rw [hR11, rget_ne (by decide), hR10, rget_ne (by decide), hR9, rget_ne (by decide),
            hR8, rget_ne (by decide), hR7, rget_ne (by decide), hR6, rget_ne (by decide),
            hR5, rget_ne (by decide), hR4, rget_ne (by decide), hR3, rget_ne (by decide),
            hR2, rget_ne (by decide), hR1, rget_ne (by decide)])
    (by decide : boot0FetchDecode 0x6000_aa8e#32 = some (2, ⟨.ADDI .s9 .s9 (.int64 1)⟩))
  obtain ⟨s13, h13, hPc13, hR13, hD13, hL13⟩ := step_beq (pc64_rw hPc12 (by decide))
    (by rw [hR12, rget_ne (by decide), hR11, rget_eq (by decide)] :
      s12.mach.data.regs.get .a0 = tag) (RegFile.get_x0 _) (by decide)
    (by decide : boot0FetchDecode 0x6000_aa90#32 = some (4, ⟨.BEQ .a0 .x0 (.int64 686)⟩))
  have hPc13' : pc32 s13 = if (tag == 0#32) then 0x6000_ad3e#32 else 0x6000_aa94#32 := by
    unfold pc32; rw [hPc13, pc32_pc64]; rfl
  refine ⟨s13, .step h1 (.step h2 (.step h3 (.step h4 (.step h5 (.step h6 (.step h7 (.step h8
      (.step h9 (.step h10 (.step h11 (.step h12 (.step h13
        (.refl (cfg := bao1xCfg) s13))))))))))))),
    by rw [hD13, hD12, hD11, hD10, hD9, hD8, hD7, hD6, hD5, hD4, hD3, hD2, hD1],
    by rw [hL13, hL12, hL11, hL10, hL9, hL8, hL7, hL6, hL5, hL4, hL3, hL2, hL1],
    by rw [hR13, hR12, rget_ne (by decide), hR11, rget_ne (by decide), hR10, rget_ne (by decide),
           hR9, rget_ne (by decide), hR8, rget_ne (by decide), hR7, rget_eq (by decide)]; rfl,
    by rw [hR13, hR12, rget_eq (by decide)]; rfl, ?_, ?_⟩ <;>
  · rw [hPc13']; cases hc : (tag == 0#32)
    · simp [beq_eq_false_iff_ne.mp hc]
    · simp [beq_iff_eq.mp hc]

/-- **Gate 5b Post-Check (`bao1xBoot0_revocation_branch_gates`, `0x6000_ac2a` & `0x6000_ace6`):**
Executes both revocation branch gates (`revA == 0` at `0x6000_ac2a`,
`revB == 0` at `0x6000_ace6`). -/
private theorem bao1xBoot0_revocation_branch_gates (env : MmioEnv 32)
    (st1 st2 : MmioState 32) (spVal revA revB : BitVec 32)
    (hPc1 : st1.mach.pc = pc64 0x6000_ac2a#32) (hSp1 : st1.mach.data.regs.get .sp = spVal)
    (hAl404 : isAligned .W32 (spVal + 404#32) = true)
    (hRevA : memLoadU32 st1.mach.data.dmem (spVal + 404#32) revA)
    (hPc2 : st2.mach.pc = pc64 0x6000_ace6#32) (hS0 : st2.mach.data.regs.get .s0 = revB) :
    (∃ st1', Boot0Steps env 2 st1 st1' ∧
      (pc32 st1' = 0x6000_ac30#32 ↔ revA = 0#32) ∧
      (pc32 st1' = 0x6000_ace8#32 ↔ revA ≠ 0#32)) ∧
    (∃ st2', Boot0Steps env 1 st2 st2' ∧
      (pc32 st2' = 0x6000_ad4e#32 ↔ revB = 0#32) ∧
      (pc32 st2' = 0x6000_ace8#32 ↔ revB ≠ 0#32)) := by
  constructor
  · obtain ⟨s1, h1, hPc1', hR1, _, _⟩ := step_lw_m2 (v := revA) hPc1
      (by rw [hSp1]; exact hAl404) (by rw [hSp1]; exact hRevA)
      (by decide : boot0FetchDecode 0x6000_ac2a#32 = some (4, ⟨.LW .a0 ⟨.sp, .int64 404⟩⟩))
    obtain ⟨s2, h2, hPc2', _, _, _⟩ := step_bne (pc64_rw hPc1' (by decide))
      (by rw [hR1, rget_eq (by decide)]) (RegFile.get_x0 _) (by decide)
      (by decide : boot0FetchDecode 0x6000_ac2e#32 = some (2, ⟨.BNE .a0 .x0 (.int64 186)⟩))
    have hP : pc32 s2 = if (revA != 0#32) then 0x6000_ace8#32 else 0x6000_ac30#32 := by
      unfold pc32; rw [hPc2', pc32_pc64]; rfl
    refine ⟨s2, .step h1 (.step h2 (.refl (cfg := bao1xCfg) s2)), ?_, ?_⟩ <;>
    · rw [hP]; cases hc : (revA != 0#32)
      · simp [show revA = 0#32 by simpa [bne_iff_ne] using hc]
      · simp [bne_iff_ne.mp hc]
  · obtain ⟨s1, h1, hPc1', _, _, _⟩ := step_beq hPc2 hS0 (RegFile.get_x0 _) (by decide)
      (by decide : boot0FetchDecode 0x6000_ace6#32 = some (2, ⟨.BEQ .s0 .x0 (.int64 104)⟩))
    have hP : pc32 s1 = if (revB == 0#32) then 0x6000_ad4e#32 else 0x6000_ace8#32 := by
      unfold pc32; rw [hPc1', pc32_pc64]; rfl
    refine ⟨s1, .step h1 (.refl (cfg := bao1xCfg) s1), ?_, ?_⟩ <;>
    · rw [hP]; cases hc : (revB == 0#32)
      · simp [beq_eq_false_iff_ne.mp hc]
      · simp [beq_iff_eq.mp hc]

/-- **Gate 5c (`bao1xBoot0_validateImage_vkCheck_gate`, `0x6000_ae36`):**
Falls through to `0x6000_ae3a` **iff** `VerifyingKey::from_bytes` discriminant `disc ≠ 0#32`. -/
private theorem bao1xBoot0_validateImage_vkCheck_gate (env : MmioEnv 32)
    (st2 : MmioState 32) (disc : BitVec 32)
    (hPc2 : st2.mach.pc = pc64 0x6000_ae36#32) (hS4 : st2.mach.data.regs.get .s4 = disc) :
    ∃ st2', Boot0Steps env 1 st2 st2' ∧
      (pc32 st2' = 0x6000_ae3a#32 ↔ disc ≠ 0#32) ∧
      (pc32 st2' = 0x6000_bb1e#32 ↔ disc = 0#32) := by
  obtain ⟨s1, h1, hPc1', _, _, _⟩ := step_beq hPc2 hS4 (RegFile.get_x0 _) (by decide)
    (by decide : boot0FetchDecode 0x6000_ae36#32 = some (4, ⟨.BEQ .s4 .x0 (.int64 3304)⟩))
  have hP : pc32 s1 = if (disc == 0#32) then 0x6000_bb1e#32 else 0x6000_ae3a#32 := by
    unfold pc32; rw [hPc1', pc32_pc64]; rfl
  refine ⟨s1, .step h1 (.refl (cfg := bao1xCfg) s1), ?_, ?_⟩ <;>
  · rw [hP]; cases hc : (disc == 0#32)
    · simp [beq_eq_false_iff_ne.mp hc]
    · simp [beq_iff_eq.mp hc]

/-- **Gate 5d (`bao1xBoot0_validateImage_signedLen_gate`, `0x6000_afca..0x6000_afd2`):**
Executes `signed_len ≤ maxLen` bounds check: reaches `0x6000_afd2` **iff** `signedLen ≤ maxLen`. -/
private theorem bao1xBoot0_validateImage_signedLen_gate (env : MmioEnv 32) (st : MmioState 32)
    (spVal signedLen maxLen : BitVec 32)
    (hPc : st.mach.pc = pc64 0x6000_afca#32) (hSp : st.mach.data.regs.get .sp = spVal)
    (hAl32 : isAligned .W32 (spVal + 32#32) = true)
    (hAl36 : isAligned .W32 (spVal + 36#32) = true)
    (hMax : memLoadU32 st.mach.data.dmem (spVal + 32#32) maxLen)
    (hLen : memLoadU32 st.mach.data.dmem (spVal + 36#32) signedLen) :
    ∃ st', Boot0Steps env 3 st st' ∧
      st'.mach.data.dmem = st.mach.data.dmem ∧ st'.mmioLog = st.mmioLog ∧
      (pc32 st' = 0x6000_afd2#32 ↔ signedLen.toNat ≤ maxLen.toNat) ∧
      (pc32 st' = 0x6000_bc6e#32 ↔ maxLen.toNat < signedLen.toNat) := by
  obtain ⟨s1, h1, hPc1, hR1, hD1, hL1⟩ := step_lw_m2 (v := signedLen) hPc
    (by rw [hSp]; exact hAl36) (by rw [hSp]; exact hLen)
    (by decide : boot0FetchDecode 0x6000_afca#32 = some (2, ⟨.LW .s0 ⟨.sp, .int64 36⟩⟩))
  obtain ⟨s2, h2, hPc2, hR2, hD2, hL2⟩ := step_lw_m2 (v := maxLen) (pc64_rw hPc1 (by decide))
    (by rw [hR1, rget_ne (by decide), hSp]; exact hAl32)
    (by rw [hD1, hR1, rget_ne (by decide), hSp]; exact hMax)
    (by decide : boot0FetchDecode 0x6000_afcc#32 = some (2, ⟨.LW .a0 ⟨.sp, .int64 32⟩⟩))
  obtain ⟨s3, h3, hPc3, _, hD3, hL3⟩ := step_bltu (pc64_rw hPc2 (by decide))
    (by rw [hR2, rget_eq (by decide)])
    (by rw [hR2, rget_ne (by decide), hR1, rget_eq (by decide)]) (by decide)
    (by decide : boot0FetchDecode 0x6000_afce#32 = some (4, ⟨.BLTU .a0 .s0 (.int64 3232)⟩))
  have hP : pc32 s3 = if maxLen.ult signedLen then 0x6000_bc6e#32 else 0x6000_afd2#32 := by
    unfold pc32; rw [hPc3, pc32_pc64]; rfl
  refine ⟨s3, .step h1 (.step h2 (.step h3 (.refl (cfg := bao1xCfg) s3))),
    by rw [hD3, hD2, hD1], by rw [hL3, hL2, hL1], ?_, ?_⟩
  · rw [hP]; cases hc : maxLen.ult signedLen
    · have hnot : ¬(maxLen.toNat < signedLen.toNat) := fun h => by
        rw [BitVec.ult_iff_toNat_lt.mpr h] at hc; cases hc
      simp [show signedLen.toNat ≤ maxLen.toNat by omega]
    · have hlt := BitVec.ult_iff_toNat_lt.mp hc
      simp [show ¬(signedLen.toNat ≤ maxLen.toNat) by omega]
  · rw [hP]; cases hc : maxLen.ult signedLen
    · have hnot : ¬(maxLen.toNat < signedLen.toNat) := fun h => by
        rw [BitVec.ult_iff_toNat_lt.mpr h] at hc; cases hc
      simp [hnot]
    · simp [BitVec.ult_iff_toNat_lt.mp hc]

/-- **Gate 5e.1 (`bao1xBoot0_validateImage_aadDispatch_gate`, `0x6000_b18e..0x6000_b1b2`):**
Branches to `0x6000_b244` (`verify_prehashed`) **iff** `aadLen = 0#32`, else `0x6000_b1b4`. -/
private theorem bao1xBoot0_validateImage_aadDispatch_gate (env : MmioEnv 32)
    (stAad : MmioState 32) (spVal aadLen : BitVec 32)
    (hPcAad : stAad.mach.pc = pc64 0x6000_b18e#32) (hSpAad : stAad.mach.data.regs.get .sp = spVal)
    (hAl116 : isAligned .W32 (spVal + 116#32) = true)
    (hAad : memLoadU32 stAad.mach.data.dmem (spVal + 116#32) aadLen) :
    ∃ s', Boot0Steps env 3 stAad s' ∧
      (pc32 s' = 0x6000_b244#32 ↔ aadLen = 0#32) ∧
      (pc32 s' = 0x6000_b1b4#32 ↔ aadLen ≠ 0#32) := by
  obtain ⟨s1, h1, hPc1, hR1, _, _⟩ := step_lw_m2 (v := aadLen) hPcAad
    (by rw [hSpAad]; exact hAl116) (by rw [hSpAad]; exact hAad)
    (by decide : boot0FetchDecode 0x6000_b18e#32 = some (2, ⟨.LW .a0 ⟨.sp, .int64 116⟩⟩))
  obtain ⟨s2, h2, hPc2, hR2, _, _⟩ := step_jal (pc64_rw hPc1 (by decide)) (by decide)
    (by decide : boot0FetchDecode 0x6000_b190#32 = some (2, ⟨.JAL .x0 (.int64 34)⟩))
  obtain ⟨s3, h3, hPc3, _, _, _⟩ := step_beq (pc64_rw hPc2 (by decide))
    (by rw [hR2, RegFile.set_x0, hR1, rget_eq (by decide)]) (RegFile.get_x0 _) (by decide)
    (by decide : boot0FetchDecode 0x6000_b1b2#32 = some (2, ⟨.BEQ .a0 .x0 (.int64 146)⟩))
  have hP : pc32 s3 = if (aadLen == 0#32) then 0x6000_b244#32 else 0x6000_b1b4#32 := by
    unfold pc32; rw [hPc3, pc32_pc64]; rfl
  refine ⟨s3, .step h1 (.step h2 (.step h3 (.refl (cfg := bao1xCfg) s3))), ?_, ?_⟩ <;>
  · rw [hP]; cases hc : (aadLen == 0#32) <;>
      simp [beq_iff_eq, beq_eq_false_iff_ne] at hc ⊢ <;> simp [hc]

/-- **Gate 5e.2 (`bao1xBoot0_validateImage_aadLenMax_gate`, `0x6000_b4ce..0x6000_b4d2`):**
Directly executes `addi a0, zero, 61; bgeu a2, a0, 0x6000_bca6` on `bao1x-boot0.img`:
falls through to `0x6000_b4d6` **iff** `aadLen.toNat ≤ 60`, else panics at `0x6000_bca6`! -/
theorem bao1xBoot0_validateImage_aadLenMax_gate (env : MmioEnv 32)
    (st : MmioState 32) (aadLen : BitVec 32)
    (hPc : st.mach.pc = pc64 0x6000_b4ce#32) (hA2 : st.mach.data.regs.get .a2 = aadLen) :
    ∃ s', Boot0Steps env 2 st s' ∧
      s'.mach.data.dmem = st.mach.data.dmem ∧ s'.mmioLog = st.mmioLog ∧
      (pc32 s' = 0x6000_b4d6#32 ↔ aadLen.toNat ≤ 60) ∧
      (pc32 s' = 0x6000_bca6#32 ↔ 60 < aadLen.toNat) := by
  obtain ⟨s1, h1, hPc1, hR1, hD1, hL1⟩ := step_addi hPc (RegFile.get_x0 _)
    (by decide : boot0FetchDecode 0x6000_b4ce#32 = some (4, ⟨.ADDI .a0 .x0 (.int64 61)⟩))
  obtain ⟨s2, h2, hPc2, _, hD2, hL2⟩ := step_bgeu (pc64_rw hPc1 (by decide))
    (by rw [hR1, rget_ne (by decide), hA2])
    (by rw [hR1, rget_eq (by decide)]; decide : s1.mach.data.regs.get .a0 = 61#32) (by decide)
    (by decide : boot0FetchDecode 0x6000_b4d2#32 = some (4, ⟨.BGEU .a2 .a0 (.int64 2004)⟩))
  have hP : pc32 s2 = if !aadLen.ult 61#32 then 0x6000_bca6#32 else 0x6000_b4d6#32 := by
    unfold pc32; rw [hPc2, pc32_pc64]; rfl
  refine ⟨s2, .step h1 (.step h2 (.refl (cfg := bao1xCfg) s2)), hD2.trans hD1, hL2.trans hL1,
    ?_, ?_⟩
  · rw [hP]; cases hc : aadLen.ult 61#32
    · have hnot : ¬(aadLen.toNat < (61#32 : BitVec 32).toNat) := fun h => by
        rw [BitVec.ult_iff_toNat_lt.mpr h] at hc; cases hc
      have h61 : (61#32 : BitVec 32).toNat = 61 := rfl
      simp [show ¬(aadLen.toNat ≤ 60) by omega]
    · have hlt := BitVec.ult_iff_toNat_lt.mp hc
      have h61 : (61#32 : BitVec 32).toNat = 61 := rfl
      simp [show aadLen.toNat ≤ 60 by omega]
  · rw [hP]; cases hc : aadLen.ult 61#32
    · have hnot : ¬(aadLen.toNat < (61#32 : BitVec 32).toNat) := fun h => by
        rw [BitVec.ult_iff_toNat_lt.mpr h] at hc; cases hc
      have h61 : (61#32 : BitVec 32).toNat = 61 := rfl
      simp [show 60 < aadLen.toNat by omega]
    · have hlt := BitVec.ult_iff_toNat_lt.mp hc
      have h61 : (61#32 : BitVec 32).toNat = 61 := rfl
      simp [show ¬(60 < aadLen.toNat) by omega]

/-- **Gate 5e.3 (`verify_prehashed` & `verify_strict` return branches):** -/
private theorem bao1xBoot0_validateImage_verifyPrehashed_branch (env : MmioEnv 32)
    (stPh : MmioState 32) (phRes : BitVec 32)
    (hPcPh : stPh.mach.pc = pc64 0x6000_b66a#32) (hA0Ph : stPh.mach.data.regs.get .a0 = phRes) :
    ∃ s', Boot0Steps env 1 stPh s' ∧
      (pc32 s' = 0x6000_bbe0#32 ↔ phRes = 0#32) ∧
      (pc32 s' = 0x6000_b66e#32 ↔ phRes ≠ 0#32) := by
  obtain ⟨s1, h1, hPc1, _, _, _⟩ := step_beq hPcPh hA0Ph (RegFile.get_x0 _) (by decide)
    (by decide : boot0FetchDecode 0x6000_b66a#32 = some (4, ⟨.BEQ .a0 .x0 (.int64 1398)⟩))
  have hP : pc32 s1 = if (phRes == 0#32) then 0x6000_bbe0#32 else 0x6000_b66e#32 := by
    unfold pc32; rw [hPc1, pc32_pc64]; rfl
  refine ⟨s1, .step h1 (.refl (cfg := bao1xCfg) s1), ?_, ?_⟩ <;>
  · rw [hP]; cases hc : (phRes == 0#32) <;>
      simp [beq_iff_eq, beq_eq_false_iff_ne] at hc ⊢ <;> simp [hc]

private theorem bao1xBoot0_validateImage_verifyStrict_branch (env : MmioEnv 32)
    (stSt : MmioState 32) (stRes : BitVec 32)
    (hPcSt : stSt.mach.pc = pc64 0x6000_b5c4#32) (hA0St : stSt.mach.data.regs.get .a0 = stRes) :
    ∃ s', Boot0Steps env 1 stSt s' ∧
      (pc32 s' = 0x6000_bb46#32 ↔ stRes = 0#32) ∧
      (pc32 s' = 0x6000_b5c8#32 ↔ stRes ≠ 0#32) := by
  obtain ⟨s1, h1, hPc1, _, _, _⟩ := step_beq hPcSt hA0St (RegFile.get_x0 _) (by decide)
    (by decide : boot0FetchDecode 0x6000_b5c4#32 = some (4, ⟨.BEQ .a0 .x0 (.int64 1410)⟩))
  have hP : pc32 s1 = if (stRes == 0#32) then 0x6000_bb46#32 else 0x6000_b5c8#32 := by
    unfold pc32; rw [hPc1, pc32_pc64]; rfl
  refine ⟨s1, .step h1 (.refl (cfg := bao1xCfg) s1), ?_, ?_⟩ <;>
  · rw [hP]; cases hc : (stRes == 0#32) <;>
      simp [beq_iff_eq, beq_eq_false_iff_ne] at hc ⊢ <;> simp [hc]

/-- **Gate 5e.4 (`acceptLanding` & `postLoop`):** sets `s5 = 0`, `s6 = ~~~k`, checks `s5 = 0`. -/
theorem bao1xBoot0_validateImage_acceptLanding_gate (env : MmioEnv 32)
    (stAcc : MmioState 32) (kVal : BitVec 32)
    (hPcAcc : stAcc.mach.pc = pc64 0x6000_bc44#32) (hS0Acc : stAcc.mach.data.regs.get .s0 = kVal) :
    ∃ s', Boot0Steps env 4 stAcc s' ∧ pc32 s' = 0x6000_b6c0#32 ∧
      s'.mach.data.regs.get .s5 = 0#32 ∧ s'.mach.data.regs.get .s6 = ~~~kVal := by
  obtain ⟨s1, h1, hPc1, hR1, _, _⟩ := step_addi hPcAcc (RegFile.get_x0 _)
    (by decide : boot0FetchDecode 0x6000_bc44#32 = some (2, ⟨.ADDI .s5 .x0 (.int64 0)⟩))
  obtain ⟨s2, h2, hPc2, hR2, _, _⟩ := step_jal (pc64_rw hPc1 (by decide)) (by decide)
    (by decide : boot0FetchDecode 0x6000_bc46#32 = some (2, ⟨.JAL .x0 (.int64 34)⟩))
  obtain ⟨s3, h3, hPc3, hR3, _, _⟩ := step_xori (pc64_rw hPc2 (by decide))
    (by rw [hR2, RegFile.set_x0, hR1, rget_ne (by decide), hS0Acc])
    (by decide : boot0FetchDecode 0x6000_bc68#32 = some (4, ⟨.XORI .s6 .s0 (.int64 (-1))⟩))
  obtain ⟨s4, h4, hPc4, hR4, _, _⟩ := step_jal (pc64_rw hPc3 (by decide)) (by decide)
    (by decide : boot0FetchDecode 0x6000_bc6c#32 = some (2, ⟨.JAL .x0 (.int64 (-1452))⟩))
  refine ⟨s4, .step h1 (.step h2 (.step h3 (.step h4 (.refl (cfg := bao1xCfg) s4)))),
    by unfold pc32; rw [hPc4, pc32_pc64]; decide,
    by rw [hR4, RegFile.set_x0, hR3, rget_ne (by decide), hR2, RegFile.set_x0,
           hR1, rget_eq (by decide)]; decide, ?_⟩
  rw [hR4, RegFile.set_x0, hR3, rget_eq (by decide),
      show (-1 : Int64).toBitVec.setWidth 32 = BitVec.allOnes 32 by decide]
  exact BitVec.xor_allOnes

private theorem bao1xBoot0_validateImage_postLoop_gate (env : MmioEnv 32)
    (stExh stPost : MmioState 32) (s5Val : BitVec 32)
    (hPcExh : stExh.mach.pc = pc64 0x6000_b6bc#32)
    (hPcPost : stPost.mach.pc = pc64 0x6000_b758#32)
    (hS5Post : stPost.mach.data.regs.get .s5 = s5Val) :
    (∃ s', Boot0Steps env 1 stExh s' ∧
      pc32 s' = 0x6000_b6be#32 ∧ s'.mach.data.regs.get .s5 = 1#32) ∧
    (∃ s', Boot0Steps env 1 stPost s' ∧
      (pc32 s' = 0x6000_b794#32 ↔ s5Val = 0#32) ∧
      (pc32 s' = 0x6000_b75c#32 ↔ s5Val ≠ 0#32)) := by
  constructor
  · obtain ⟨s1, h1, hPc1, hR1, _, _⟩ := step_addi hPcExh (RegFile.get_x0 _)
      (by decide : boot0FetchDecode 0x6000_b6bc#32 = some (2, ⟨.ADDI .s5 .x0 (.int64 1)⟩))
    exact ⟨s1, .step h1 (.refl (cfg := bao1xCfg) s1),
      by unfold pc32; rw [hPc1, pc32_pc64]; decide,
      by rw [hR1, rget_eq (by decide)]; decide⟩
  · obtain ⟨s1, h1, hPc1, _, _, _⟩ := step_beq hPcPost hS5Post (RegFile.get_x0 _) (by decide)
      (by decide : boot0FetchDecode 0x6000_b758#32 = some (4, ⟨.BEQ .s5 .x0 (.int64 60)⟩))
    have hP : pc32 s1 = if (s5Val == 0#32) then 0x6000_b794#32 else 0x6000_b75c#32 := by
      unfold pc32; rw [hPc1, pc32_pc64]; rfl
    refine ⟨s1, .step h1 (.refl (cfg := bao1xCfg) s1), ?_, ?_⟩ <;>
    · rw [hP]; cases hc : (s5Val == 0#32) <;>
        simp [beq_iff_eq, beq_eq_false_iff_ne] at hc ⊢ <;> simp [hc]

/-- **Gate 6 (`bao1xBoot0_validateImage_jumpTable_safe`, `0x6000_b82c..0x6000_b8c2`):**
Verified indirect jump-table dispatch (`0x6000_b856: c.jr a1`): for every `fc : Fin 8`,
loads `validateImageJumpTable fc` from ROM `0x6001_4048 + 4 * fc`, stays strictly inside
`[0x6000_b858, 0x6000_b8bc]`, and selects the exact ARB OWC address (`58/59/60/64`) in `s0`. -/
theorem bao1xBoot0_validateImage_jumpTable_safe (env : MmioEnv 32) (st : MmioState 32)
    (spVal : BitVec 32) (fc : Fin 8)
    (hLayout : Bao1xMmioMemLayout st.mach.data.dmem)
    (hPc : st.mach.pc = pc64 0x6000_b82c#32) (hSp : st.mach.data.regs.get .sp = spVal)
    (hAl196 : isAligned .W32 (spVal + 196#32) = true)
    (hFc : memLoadU32 st.mach.data.dmem (spVal + 196#32) (BitVec.ofNat 32 fc.val)) :
    ∃ stJump, Boot0Steps env 14 st stJump ∧
      stJump.mach.data.dmem = st.mach.data.dmem ∧ stJump.mmioLog = st.mmioLog ∧
      pc32 stJump = validateImageJumpTable fc ∧
      0x6000_b858 ≤ (pc32 stJump).toNat ∧ (pc32 stJump).toNat ≤ 0x6000_b8bc ∧
      match expectedArbOwc fc with
      | none => pc32 stJump = 0x6000_b87c#32
      | some arbIdx =>
        ∃ k stArb, Boot0Steps env k stJump stArb ∧
          stArb.mach.data.dmem = st.mach.data.dmem ∧ stArb.mmioLog = st.mmioLog ∧
          pc32 stArb = 0x6000_b8c2#32 ∧ stArb.mach.data.regs.get .s0 = owcAddr arbIdx := by
  have hSz : bao1xBoot0Size = 93296 := rfl
  obtain ⟨s1, h1, hPc1, hR1, hD1, hL1⟩ := step_lw_m2 (v := BitVec.ofNat 32 fc.val) hPc
    (by rw [hSp]; exact hAl196) (by rw [hSp]; exact hFc)
    (by decide : boot0FetchDecode 0x6000_b82c#32 = some (2, ⟨.LW .a0 ⟨.sp, .int64 196⟩⟩))
  obtain ⟨s2, h2, hPc2, hR2, hD2, hL2⟩ := step_addi (pc64_rw hPc1 (by decide)) (RegFile.get_x0 _)
    (by decide : boot0FetchDecode 0x6000_b82e#32 = some (4, ⟨.ADDI .a1 .x0 (.int64 255)⟩))
  have hA0_2 : s2.mach.data.regs.get .a0 = BitVec.ofNat 32 fc.val := by
    rw [hR2, rget_ne (by decide), hR1, rget_eq (by decide)]
  obtain ⟨s3, h3, hPc3', hR3, hD3, hL3⟩ := step_blt (pc64_rw hPc2 (by decide))
    (by rw [hR2, rget_eq (by decide)]; decide : s2.mach.data.regs.get .a1 = 255#32) hA0_2
    (by decide) (by decide : boot0FetchDecode 0x6000_b832#32 = some (4, ⟨.BLT .a1 .a0 (.int64 44)⟩))
  have hSlt1 : ((255#32 : BitVec 32).slt (BitVec.ofNat 32 fc.val)) = false := by
    rcases fc with ⟨fv, hfv⟩
    have : ∀ j : Fin 8, ((255#32 : BitVec 32).slt (BitVec.ofNat 32 j.val)) = false := by decide
    exact this ⟨fv, hfv⟩
  rw [hSlt1] at hPc3'; simp only [Bool.false_eq_true, ↓reduceIte] at hPc3'
  obtain ⟨s4, h4, hPc4, hR4, hD4, hL4⟩ := step_addi (pc64_rw hPc3' (by decide)) (RegFile.get_x0 _)
    (by decide : boot0FetchDecode 0x6000_b836#32 = some (2, ⟨.ADDI .a1 .x0 (.int64 8)⟩))
  have hA0_4 : s4.mach.data.regs.get .a0 = BitVec.ofNat 32 fc.val := by
    rw [hR4, rget_ne (by decide), hR3, hA0_2]
  obtain ⟨s5, h5, hPc5', hR5, hD5, hL5⟩ := step_bgeu (pc64_rw hPc4 (by decide)) hA0_4
    (by rw [hR4, rget_eq (by decide)]; decide : s4.mach.data.regs.get .a1 = 8#32) (by decide)
    (by decide : boot0FetchDecode 0x6000_b838#32 = some (4, ⟨.BGEU .a0 .a1 (.int64 68)⟩))
  have hUlt : (!(BitVec.ofNat 32 fc.val).ult (8#32 : BitVec 32)) = false := by
    rcases fc with ⟨fv, hfv⟩
    have : ∀ j : Fin 8, (!(BitVec.ofNat 32 j.val).ult (8#32 : BitVec 32)) = false := by decide
    exact this ⟨fv, hfv⟩
  rw [hUlt] at hPc5'; simp only [Bool.false_eq_true, ↓reduceIte] at hPc5'
  obtain ⟨s6, h6, hPc6, hR6, hD6, hL6⟩ := step_addi (pc64_rw hPc5' (by decide)) (RegFile.get_x0 _)
    (by decide : boot0FetchDecode 0x6000_b83c#32 = some (4, ⟨.ADDI .a1 .x0 (.int64 255)⟩))
  have hA0_6 : s6.mach.data.regs.get .a0 = BitVec.ofNat 32 fc.val := by
    rw [hR6, rget_ne (by decide), hR5, hA0_4]
  obtain ⟨s7, h7, hPc7', hR7, hD7, hL7⟩ := step_blt (pc64_rw hPc6 (by decide))
    (by rw [hR6, rget_eq (by decide)]; decide : s6.mach.data.regs.get .a1 = 255#32) hA0_6
    (by decide) (by decide : boot0FetchDecode 0x6000_b840#32 = some (4, ⟨.BLT .a1 .a0 (.int64 78)⟩))
  rw [hSlt1] at hPc7'; simp only [Bool.false_eq_true, ↓reduceIte] at hPc7'
  obtain ⟨s8, h8, hPc8, hR8, hD8, hL8⟩ := step_slli (pc64_rw hPc7' (by decide)) (by decide)
    (by rw [hR7, hA0_6])
    (by decide : boot0FetchDecode 0x6000_b844#32 = some (2, ⟨.SLLI .a0 .a0 2⟩))
  obtain ⟨s9, h9, hPc9, hR9, hD9, hL9⟩ := step_lui (pc64_rw hPc8 (by decide))
    (by decide : boot0FetchDecode 0x6000_b846#32 = some (4, ⟨.LUI .a1 (.int64 0x60014)⟩))
  obtain ⟨s10, h10, hPc10, hR10, hD10, hL10⟩ := step_addi (pc64_rw hPc9 (by decide))
    (by rw [hR9, rget_eq (by decide)])
    (by decide : boot0FetchDecode 0x6000_b84a#32 = some (4, ⟨.ADDI .a1 .a1 (.int64 72)⟩))
  obtain ⟨s11, h11, hPc11, hR11, hD11, hL11⟩ := step_add (pc64_rw hPc10 (by decide))
    (by rw [hR10, rget_ne (by decide), hR9, rget_ne (by decide), hR8, rget_eq (by decide)])
    (by rw [hR10, rget_eq (by decide)])
    (by decide : boot0FetchDecode 0x6000_b84e#32 = some (2, ⟨.ADD .a0 .a0 .a1⟩))
  have hJtAddr : s11.mach.data.regs.get .a0 =
      BOOT0_START + BitVec.ofNat 32 (0x14048 + 4 * fc.val) := by
    rw [hR11, rget_eq (by decide)]; rcases fc with ⟨fv, hfv⟩
    have : ∀ j : Fin 8, (BitVec.ofNat 32 j.val <<< 2) +
        (((0x60014 : Int64).toBitVec.setWidth 32 <<< 12) + (72 : Int64).toBitVec.setWidth 32) =
        BOOT0_START + BitVec.ofNat 32 (0x14048 + 4 * j.val) := by decide
    exact this ⟨fv, hfv⟩
  have hJtAl : isAligned .W32 (BOOT0_START + BitVec.ofNat 32 (0x14048 + 4 * fc.val)) = true := by
    rcases fc with ⟨fv, hfv⟩
    have : ∀ j : Fin 8, isAligned .W32
        (BOOT0_START + BitVec.ofNat 32 (0x14048 + 4 * j.val)) = true := by decide
    exact this ⟨fv, hfv⟩
  have hD11' : s11.mach.data.dmem = st.mach.data.dmem := by
    rw [hD11, hD10, hD9, hD8, hD7, hD6, hD5, hD4, hD3, hD2, hD1]
  have hL11' : s11.mmioLog = st.mmioLog := by
    rw [hL11, hL10, hL9, hL8, hL7, hL6, hL5, hL4, hL3, hL2, hL1]
  have hJtMem : memLoadU32 st.mach.data.dmem
      (BOOT0_START + BitVec.ofNat 32 (0x14048 + 4 * fc.val)) (validateImageJumpTable fc) :=
    boot0_rom_loadU32 hLayout (0x14048 + 4 * fc.val) (by rw [hSz]; have := fc.isLt; omega)
  obtain ⟨s12, h12, hPc12, hR12, hD12, hL12⟩ := step_lw_m2 (v := validateImageJumpTable fc)
    (pc64_rw hPc11 (by decide)) (by rw [hJtAddr]; simpa using hJtAl)
    (by rw [hD11', hJtAddr]; simpa using hJtMem)
    (by decide : boot0FetchDecode 0x6000_b850#32 = some (2, ⟨.LW .a1 ⟨.a0, .int64 0⟩⟩))
  obtain ⟨s13, h13, hPc13, hR13, hD13, hL13⟩ := step_addi (pc64_rw hPc12 (by decide))
    (RegFile.get_x0 _)
    (by decide : boot0FetchDecode 0x6000_b852#32 = some (4, ⟨.ADDI .a0 .x0 (.int64 1856)⟩))
  have hA1_13 : s13.mach.data.regs.get .a1 = validateImageJumpTable fc := by
    rw [hR13, rget_ne (by decide), hR12, rget_eq (by decide)]
  have hA0_13 : s13.mach.data.regs.get .a0 = 1856#32 := by rw [hR13, rget_eq (by decide)]; decide
  have hJtClean : ((validateImageJumpTable fc + (0 : Int64).toBitVec.setWidth 32) &&& ~~~1#32) =
      validateImageJumpTable fc ∧ (validateImageJumpTable fc).toNat % 2 = 0 := by
    rcases fc with ⟨fv, hfv⟩
    have : ∀ j : Fin 8,
        ((validateImageJumpTable j + (0 : Int64).toBitVec.setWidth 32) &&& ~~~1#32) =
          validateImageJumpTable j ∧ (validateImageJumpTable j).toNat % 2 = 0 := by decide
    exact this ⟨fv, hfv⟩
  obtain ⟨stJump, h14, hJumpPc', hR14, hD14, hL14⟩ := step_jalr (pc64_rw hPc13 (by decide))
    hA1_13 (by rw [hJtClean.1]; exact hJtClean.2)
    (by decide : boot0FetchDecode 0x6000_b856#32 = some (2, ⟨.JALR .x0 .a1 (.int64 0)⟩))
  have hJumpPc : stJump.mach.pc = pc64 (validateImageJumpTable fc) := by rw [hJumpPc', hJtClean.1]
  have hJumpPc32 : pc32 stJump = validateImageJumpTable fc := by
    unfold pc32; rw [hJumpPc, pc32_pc64]
  have hD_jump : stJump.mach.data.dmem = st.mach.data.dmem := by rw [hD14, hD13, hD12, hD11']
  have hL_jump : stJump.mmioLog = st.mmioLog := by rw [hL14, hL13, hL12, hL11']
  have hRange := validateImageJumpTable_exact.2.2.2.2.2.2.2.2 fc
  have hArm23 : stJump.mach.pc = pc64 0x6000_b858#32 →
      ∃ k stArb, Boot0Steps env k stJump stArb ∧
        stArb.mach.data.dmem = st.mach.data.dmem ∧ stArb.mmioLog = st.mmioLog ∧
        pc32 stArb = 0x6000_b8c2#32 ∧ stArb.mach.data.regs.get .s0 = owcAddr OWC_BOOT1_ARB := by
    intro hP
    obtain ⟨u1, hb1, hPcu1, hRu1, hDu1, hLu1⟩ := step_addi hP (RegFile.get_x0 _)
      (by decide : boot0FetchDecode 0x6000_b858#32 = some (4, ⟨.ADDI .a0 .x0 (.int64 1888)⟩))
    obtain ⟨u2, hb2, hPcu2, hRu2, hDu2, hLu2⟩ := step_jal (pc64_rw hPcu1 (by decide)) (by decide)
      (by decide : boot0FetchDecode 0x6000_b85c#32 = some (2, ⟨.JAL .x0 (.int64 96)⟩))
    obtain ⟨sOut, hL, hD, hLog, hPo, hS0⟩ := jt_landing env u2 1888#32 (pc64_rw hPcu2 (by decide))
      (by rw [hRu2, RegFile.set_x0, hRu1, rget_eq (by decide)]; decide)
    exact ⟨4, sOut, .step hb1 (.step hb2 hL), by rw [hD, hDu2, hDu1, hD_jump],
      by rw [hLog, hLu2, hLu1, hL_jump], hPo, hS0.trans (by decide)⟩
  have hArm45 : stJump.mach.pc = pc64 0x6000_b8ac#32 →
      ∃ k stArb, Boot0Steps env k stJump stArb ∧
        stArb.mach.data.dmem = st.mach.data.dmem ∧ stArb.mmioLog = st.mmioLog ∧
        pc32 stArb = 0x6000_b8c2#32 ∧ stArb.mach.data.regs.get .s0 = owcAddr OWC_LOADER_ARB := by
    intro hP
    obtain ⟨u1, hb1, hPcu1, hRu1, hDu1, hLu1⟩ := step_addi hP (RegFile.get_x0 _)
      (by decide : boot0FetchDecode 0x6000_b8ac#32 = some (4, ⟨.ADDI .a0 .x0 (.int64 1920)⟩))
    obtain ⟨u2, hb2, hPcu2, hRu2, hDu2, hLu2⟩ := step_jal (pc64_rw hPcu1 (by decide)) (by decide)
      (by decide : boot0FetchDecode 0x6000_b8b0#32 = some (2, ⟨.JAL .x0 (.int64 12)⟩))
    obtain ⟨sOut, hL, hD, hLog, hPo, hS0⟩ := jt_landing env u2 1920#32 (pc64_rw hPcu2 (by decide))
      (by rw [hRu2, RegFile.set_x0, hRu1, rget_eq (by decide)]; decide)
    exact ⟨4, sOut, .step hb1 (.step hb2 hL), by rw [hD, hDu2, hDu1, hD_jump],
      by rw [hLog, hLu2, hLu1, hL_jump], hPo, hS0.trans (by decide)⟩
  have hArm67 : stJump.mach.pc = pc64 0x6000_b8b8#32 →
      ∃ k stArb, Boot0Steps env k stJump stArb ∧
        stArb.mach.data.dmem = st.mach.data.dmem ∧ stArb.mmioLog = st.mmioLog ∧
        pc32 stArb = 0x6000_b8c2#32 ∧ stArb.mach.data.regs.get .s0 = owcAddr OWC_BAREMETAL_ARB := by
    intro hP
    obtain ⟨u1, hb1, hPcu1, hRu1, hDu1, hLu1⟩ := step_addi hP (RegFile.get_x0 _)
      (by decide : boot0FetchDecode 0x6000_b8b8#32 = some (2, ⟨.ADDI .a0 .x0 (.int64 1)⟩))
    obtain ⟨u2, hb2, hPcu2, hRu2, hDu2, hLu2⟩ := step_slli (pc64_rw hPcu1 (by decide)) (by decide)
      (by rw [hRu1, rget_eq (by decide)])
      (by decide : boot0FetchDecode 0x6000_b8ba#32 = some (2, ⟨.SLLI .a0 .a0 11⟩))
    obtain ⟨sOut, hL, hD, hLog, hPo, hS0⟩ := jt_landing env u2 2048#32 (pc64_rw hPcu2 (by decide))
      (by rw [hRu2, rget_eq (by decide)]; decide)
    exact ⟨4, sOut, .step hb1 (.step hb2 hL), by rw [hD, hDu2, hDu1, hD_jump],
      by rw [hLog, hLu2, hLu1, hL_jump], hPo, hS0.trans (by decide)⟩
  refine ⟨stJump, .step h1 (.step h2 (.step h3 (.step h4 (.step h5 (.step h6 (.step h7 (.step h8
      (.step h9 (.step h10 (.step h11 (.step h12 (.step h13 (.step h14
        (.refl (cfg := bao1xCfg) stJump)))))))))))))),
    hD_jump, hL_jump, hJumpPc32, hJumpPc32 ▸ hRange.1, hJumpPc32 ▸ hRange.2, ?_⟩
  rcases fc with ⟨fv, hfv⟩
  match fv, hfv with
  | 0, _ => exact hJumpPc32.trans validateImageJumpTable_exact.1
  | 1, _ =>
    have hPcB8bc : stJump.mach.pc = pc64 0x6000_b8bc#32 := by
      rw [hJumpPc, validateImageJumpTable_exact.2.1]
    obtain ⟨sOut, hL, hD, hLog, hP, hS0⟩ := jt_landing env stJump 1856#32 hPcB8bc
      (by rw [hR14, RegFile.set_x0, hA0_13])
    exact ⟨2, sOut, hL, hD.trans hD_jump, hLog.trans hL_jump, hP, hS0.trans (by decide)⟩
  | 2, _ => exact hArm23 (by rw [hJumpPc, validateImageJumpTable_exact.2.2.1])
  | 3, _ => exact hArm23 (by rw [hJumpPc, validateImageJumpTable_exact.2.2.2.1])
  | 4, _ => exact hArm45 (by rw [hJumpPc, validateImageJumpTable_exact.2.2.2.2.1])
  | 5, _ => exact hArm45 (by rw [hJumpPc, validateImageJumpTable_exact.2.2.2.2.2.1])
  | 6, _ => exact hArm67 (by rw [hJumpPc, validateImageJumpTable_exact.2.2.2.2.2.2.1])
  | 7, _ => exact hArm67 (by rw [hJumpPc, validateImageJumpTable_exact.2.2.2.2.2.2.2.1])

/-- **Gate 6b (`bao1xBoot0_validateImage_arbCheck_gate`, `0x6000_b980..0x6000_b986`):**
Executes `hdr.antiRollback ≥u arbVal`: reaches `0x6000_b9f2` **iff** `arbVal ≤ hdr.antiRollback`. -/
private theorem bao1xBoot0_validateImage_arbCheck_gate (env : MmioEnv 32) (st : MmioState 32)
    (spVal arbVal : BitVec 32) (hdr : SigBlockHeader)
    (hPc : st.mach.pc = pc64 0x6000_b980#32) (hSp : st.mach.data.regs.get .sp = spVal)
    (hS5 : st.mach.data.regs.get .s5 = arbVal) (hAl200 : isAligned .W32 (spVal + 200#32) = true)
    (hSig : MemHasSigHeader st.mach.data.dmem (spVal + 48#32) hdr) :
    ∃ st', Boot0Steps env 2 st st' ∧
      st'.mach.data.dmem = st.mach.data.dmem ∧ st'.mmioLog = st.mmioLog ∧
      (pc32 st' = 0x6000_b9f2#32 ↔ arbVal.toNat ≤ hdr.antiRollback.toNat) ∧
      (pc32 st' = 0x6000_b986#32 ↔ hdr.antiRollback.toNat < arbVal.toNat) := by
  have hArb : memLoadU32 st.mach.data.dmem (spVal + 200#32) hdr.antiRollback := by
    rw [show spVal + 200#32 = spVal + 48#32 + 0x98#32 from
      (bv32_add_assoc_const spVal 48#32 0x98#32).symm]
    exact hSig.antiRollback
  obtain ⟨s1, h1, hPc1, hR1, hD1, hL1⟩ := step_lw_m2 (v := hdr.antiRollback) hPc
    (by rw [hSp]; exact hAl200) (by rw [hSp]; exact hArb)
    (by decide : boot0FetchDecode 0x6000_b980#32 = some (2, ⟨.LW .a0 ⟨.sp, .int64 200⟩⟩))
  obtain ⟨s2, h2, hPc2, _, hD2, hL2⟩ := step_bgeu (pc64_rw hPc1 (by decide))
    (by rw [hR1, rget_eq (by decide)]) (by rw [hR1, rget_ne (by decide), hS5]) (by decide)
    (by decide : boot0FetchDecode 0x6000_b982#32 = some (4, ⟨.BGEU .a0 .s5 (.int64 112)⟩))
  have hP : pc32 s2 = if !(hdr.antiRollback.ult arbVal) then 0x6000_b9f2#32
      else 0x6000_b986#32 := by unfold pc32; rw [hPc2, pc32_pc64]; rfl
  refine ⟨s2, .step h1 (.step h2 (.refl (cfg := bao1xCfg) s2)), hD2.trans hD1, hL2.trans hL1,
    ?_, ?_⟩
  · rw [hP]; cases hc : hdr.antiRollback.ult arbVal
    · have hnot : ¬(hdr.antiRollback.toNat < arbVal.toNat) := fun h => by
        rw [BitVec.ult_iff_toNat_lt.mpr h] at hc; cases hc
      simp [show arbVal.toNat ≤ hdr.antiRollback.toNat by omega]
    · have hlt := BitVec.ult_iff_toNat_lt.mp hc
      simp [show ¬(arbVal.toNat ≤ hdr.antiRollback.toNat) by omega]
  · rw [hP]; cases hc : hdr.antiRollback.ult arbVal
    · have hnot : ¬(hdr.antiRollback.toNat < arbVal.toNat) := fun h => by
        rw [BitVec.ult_iff_toNat_lt.mpr h] at hc; cases hc
      simp [hnot]
    · simp [BitVec.ult_iff_toNat_lt.mp hc]

/-- **Gate 7 (`bao1xBoot0_validateImage_ok_packaging`, `0x6000_bae4..0x6000_bb1a`):**
Executes all 19 instructions of `Ok (k, ~~~k, tag, imgBase ^^^ tag)` return packaging on
`bao1x-boot0.img` under `Boot0Steps` and jumps to epilogue `0x6000_a7fa`. -/
theorem bao1xBoot0_validateImage_ok_packaging (env : MmioEnv 32) (st : MmioState 32)
    (spVal sretPtr imgBase : BitVec 32) (k : Fin 4)
    (b0 b1 b2 b3 b4 : List UInt8) (R : Mem 32 → Prop)
    (hLayout : Bao1xMmioMemLayout st.mach.data.dmem)
    (hPc : st.mach.pc = pc64 0x6000_bae4#32)
    (hSp : st.mach.data.regs.get .sp = spVal) (hS2 : st.mach.data.regs.get .s2 = sretPtr)
    (hS4 : st.mach.data.regs.get .s4 = BitVec.ofNat 32 k.val)
    (hS6 : st.mach.data.regs.get .s6 = ~~~(BitVec.ofNat 32 k.val))
    (hS11 : st.mach.data.regs.get .s11 = imgBase)
    (hAl24 : isAligned .W32 (spVal + 24#32) = true)
    (hPkBase : memLoadU32 st.mach.data.dmem (spVal + 24#32) (BOOT0_START + 0xbc#32))
    (hAlSret : isAligned .W32 sretPtr = true)
    (hSretSep : st.mach.data.dmem =⋆
      Eq (b0.At sretPtr) ⋆ (Eq (b1.At (sretPtr + 4#32)) ⋆ (Eq (b2.At (sretPtr + 8#32)) ⋆
      (Eq (b3.At (sretPtr + 12#32)) ⋆ (Eq (b4.At (sretPtr + 16#32)) ⋆ R)))))
    (hLens : b0.length = 4 ∧ b1.length = 4 ∧ b2.length = 4 ∧ b3.length = 4 ∧ b4.length = 4) :
    let tag := (bao1xBoot0Pubkeys k).tag
    ∃ st', Boot0Steps env 19 st st' ∧ pc32 st' = 0x6000_a7fa#32 ∧ st'.mmioLog = st.mmioLog ∧
      ValidateImageOkResult st'.mach.data.dmem sretPtr k
        (~~~(BitVec.ofNat 32 k.val)) tag (imgBase ^^^ tag) := by
  intro tag
  obtain ⟨s1, h1, hPc1', hR1, hD1, hL1⟩ := step_beq hPc hS4 hS6 (by decide)
    (by decide : boot0FetchDecode 0x6000_bae4#32 = some (4, ⟨.BEQ .s4 .s6 (.int64 422)⟩))
  have hNeInv : (BitVec.ofNat 32 k.val == ~~~(BitVec.ofNat 32 k.val)) = false := by
    rcases k with ⟨kv, hkv⟩
    have : ∀ j : Fin 4, (BitVec.ofNat 32 j.val == ~~~(BitVec.ofNat 32 j.val)) = false := by decide
    exact this ⟨kv, hkv⟩
  rw [hNeInv] at hPc1'; simp only [Bool.false_eq_true, ↓reduceIte] at hPc1'
  obtain ⟨s2, h2, hPc2, hR2, hD2, hL2⟩ := step_addi (pc64_rw hPc1' (by decide)) (RegFile.get_x0 _)
    (by decide : boot0FetchDecode 0x6000_bae8#32 = some (2, ⟨.ADDI .a0 .x0 (.int64 3)⟩))
  have hS4_2 : s2.mach.data.regs.get .s4 = BitVec.ofNat 32 k.val := by
    rw [hR2, rget_ne (by decide), hR1, hS4]
  obtain ⟨s3, h3, hPc3', hR3, hD3, hL3⟩ := step_bltu (pc64_rw hPc2 (by decide))
    (by rw [hR2, rget_eq (by decide)]; decide : s2.mach.data.regs.get .a0 = 3#32) hS4_2
    (by decide)
    (by decide : boot0FetchDecode 0x6000_baea#32 = some (4, ⟨.BLTU .a0 .s4 (.int64 608)⟩))
  have hLe3 : ((3#32 : BitVec 32).ult (BitVec.ofNat 32 k.val)) = false := by
    rcases k with ⟨kv, hkv⟩
    have : ∀ j : Fin 4, ((3#32 : BitVec 32).ult (BitVec.ofNat 32 j.val)) = false := by decide
    exact this ⟨kv, hkv⟩
  rw [hLe3] at hPc3'; simp only [Bool.false_eq_true, ↓reduceIte] at hPc3'
  obtain ⟨s4, h4, hPc4, hR4, hD4, hL4⟩ := step_addi (pc64_rw hPc3' (by decide)) (RegFile.get_x0 _)
    (by decide : boot0FetchDecode 0x6000_baee#32 = some (2, ⟨.ADDI .a0 .x0 (.int64 0)⟩))
  have hS4_4 : s4.mach.data.regs.get .s4 = BitVec.ofNat 32 k.val := by
    rw [hR4, rget_ne (by decide), hR3, hS4_2]
  obtain ⟨s5, h5, hPc5, hR5, hD5, hL5⟩ := step_slli (pc64_rw hPc4 (by decide)) (by decide) hS4_4
    (by decide : boot0FetchDecode 0x6000_baf0#32 = some (4, ⟨.SLLI .a1 .s4 2⟩))
  obtain ⟨s6, h6, hPc6, hR6, hD6, hL6⟩ := step_slli (pc64_rw hPc5 (by decide)) (by decide)
    (by rw [hR5, rget_ne (by decide), hS4_4])
    (by decide : boot0FetchDecode 0x6000_baf4#32 = some (4, ⟨.SLLI .a2 .s4 5⟩))
  obtain ⟨s7, h7, hPc7, hR7, hD7, hL7⟩ := step_add (pc64_rw hPc6 (by decide))
    (by rw [hR6, rget_ne (by decide), hR5, rget_eq (by decide)]) (by rw [hR6, rget_eq (by decide)])
    (by decide : boot0FetchDecode 0x6000_baf8#32 = some (2, ⟨.ADD .a1 .a1 .a2⟩))
  have hPres7 : ∀ r : Reg, r ≠ .a0 → r ≠ .a1 → r ≠ .a2 →
      s7.mach.data.regs.get r = st.mach.data.regs.get r := fun r ha0 ha1 ha2 => by
    rw [hR7, rget_ne ha1.symm, hR6, rget_ne ha2.symm, hR5, rget_ne ha1.symm,
        hR4, rget_ne ha0.symm, hR3, hR2, rget_ne ha0.symm, hR1]
  have hD7' : s7.mach.data.dmem = st.mach.data.dmem := by rw [hD7, hD6, hD5, hD4, hD3, hD2, hD1]
  have hL7' : s7.mmioLog = st.mmioLog := by rw [hL7, hL6, hL5, hL4, hL3, hL2, hL1]
  obtain ⟨s8, h8, hPc8, hR8, hD8, hL8⟩ := step_lw_m2 (v := BOOT0_START + 0xbc#32)
    (pc64_rw hPc7 (by decide))
    (by rw [hPres7 .sp (by decide) (by decide) (by decide), hSp]; exact hAl24)
    (by rw [hD7', hPres7 .sp (by decide) (by decide) (by decide), hSp]; exact hPkBase)
    (by decide : boot0FetchDecode 0x6000_bafa#32 = some (2, ⟨.LW .a2 ⟨.sp, .int64 24⟩⟩))
  obtain ⟨s9, h9, hPc9, hR9, hD9, hL9⟩ := step_add (pc64_rw hPc8 (by decide))
    (by rw [hR8, rget_ne (by decide), hR7, rget_eq (by decide)]) (by rw [hR8, rget_eq (by decide)])
    (by decide : boot0FetchDecode 0x6000_bafc#32 = some (2, ⟨.ADD .a1 .a1 .a2⟩))
  have hTagAddr : s9.mach.data.regs.get .a1 + 32#32 =
      BOOT0_START + 0xbc#32 + BitVec.ofNat 32 (36 * k.val) + 32#32 := by
    rw [hR9, rget_eq (by decide)]; rcases k with ⟨kv, hkv⟩
    have : ∀ j : Fin 4, ((BitVec.ofNat 32 j.val <<< 2) + (BitVec.ofNat 32 j.val <<< 5)) +
        (BOOT0_START + 0xbc#32) + 32#32 =
        BOOT0_START + 0xbc#32 + BitVec.ofNat 32 (36 * j.val) + 32#32 := by decide
    exact this ⟨kv, hkv⟩
  have hTagAl : isAligned .W32
      (BOOT0_START + 0xbc#32 + BitVec.ofNat 32 (36 * k.val) + 32#32) = true := by
    rcases k with ⟨kv, hkv⟩
    have : ∀ j : Fin 4, isAligned .W32
        (BOOT0_START + 0xbc#32 + BitVec.ofNat 32 (36 * j.val) + 32#32) = true := by decide
    exact this ⟨kv, hkv⟩
  have hD9' : s9.mach.data.dmem = st.mach.data.dmem := by rw [hD9, hD8, hD7']
  have hL9' : s9.mmioLog = st.mmioLog := by rw [hL9, hL8, hL7']
  obtain ⟨s10, h10, hPc10, hR10, hD10, hL10⟩ := step_lw_m2 (v := tag) (pc64_rw hPc9 (by decide))
    (by rw [show s9.mach.data.regs.get .a1 + (32 : Int64).toBitVec.setWidth 32 =
          s9.mach.data.regs.get .a1 + 32#32 from rfl, hTagAddr]; exact hTagAl)
    (by rw [hD9', show s9.mach.data.regs.get .a1 + (32 : Int64).toBitVec.setWidth 32 =
          s9.mach.data.regs.get .a1 + 32#32 from rfl, hTagAddr]
        exact (bao1xBoot0Pubkey_in_layout hLayout k).2)
    (by decide : boot0FetchDecode 0x6000_bafe#32 = some (2, ⟨.LW .a1 ⟨.a1, .int64 32⟩⟩))
  obtain ⟨s11, h11, hPc11, hR11, hD11, hL11⟩ := step_xor (pc64_rw hPc10 (by decide))
    (by rw [hR10, rget_eq (by decide)])
    (by rw [hR10, rget_ne (by decide), hR9, rget_ne (by decide), hR8, rget_ne (by decide),
            hPres7 .s11 (by decide) (by decide) (by decide), hS11])
    (by decide : boot0FetchDecode 0x6000_bb00#32 = some (4, ⟨.XOR .s0 .a1 .s11⟩))
  have hPres11 : ∀ r : Reg, r ≠ .a0 → r ≠ .a1 → r ≠ .a2 → r ≠ .s0 →
      s11.mach.data.regs.get r = st.mach.data.regs.get r := fun r ha0 ha1 ha2 hs0 => by
    rw [hR11, rget_ne hs0.symm, hR10, rget_ne ha1.symm, hR9, rget_ne ha1.symm,
        hR8, rget_ne ha2.symm, hPres7 r ha0 ha1 ha2]
  have hA0_11 : s11.mach.data.regs.get .a0 = 0#32 := by
    rw [hR11, rget_ne (by decide), hR10, rget_ne (by decide), hR9, rget_ne (by decide),
        hR8, rget_ne (by decide), hR7, rget_ne (by decide), hR6, rget_ne (by decide),
        hR5, rget_ne (by decide), hR4, rget_eq (by decide)]; decide
  have hA1_11 : s11.mach.data.regs.get .a1 = tag := by
    rw [hR11, rget_ne (by decide), hR10, rget_eq (by decide)]
  have hS0_11 : s11.mach.data.regs.get .s0 = imgBase ^^^ tag := by
    rw [hR11, rget_eq (by decide), BitVec.xor_comm]
  have hS2_11 := (hPres11 .s2 (by decide) (by decide) (by decide) (by decide)).trans hS2
  have hS4_11 := (hPres11 .s4 (by decide) (by decide) (by decide) (by decide)).trans hS4
  have hS6_11 := (hPres11 .s6 (by decide) (by decide) (by decide) (by decide)).trans hS6
  have hD11' : s11.mach.data.dmem = st.mach.data.dmem := by rw [hD11, hD10, hD9']
  have hL11' : s11.mmioLog = st.mmioLog := by rw [hL11, hL10, hL9']
  have hSep1 : s11.mach.data.dmem =⋆ Eq (b1.At (sretPtr + 4#32)) ⋆
      (Eq (b0.At sretPtr) ⋆ (Eq (b2.At (sretPtr + 8#32)) ⋆
      (Eq (b3.At (sretPtr + 12#32)) ⋆ (Eq (b4.At (sretPtr + 16#32)) ⋆ R)))) := by
    rw [hD11']; fperm hSretSep
  have hL1' := Mem.loadInt_sep b1 (sretPtr + 4#32) 4 _ _ hSep1 hLens.2.1 (by decide)
  obtain ⟨s12, h12, hPc12, hR12, hD12, hL12⟩ := step_sw_m2 (oldV := Int.ofBytes b1)
    (pc64_rw hPc11 (by decide)) (by rw [hS2_11]; exact aligned_add_const hAlSret (by decide))
    (by rw [hS2_11]; exact hL1')
    (by decide : boot0FetchDecode 0x6000_bb04#32 = some (4, ⟨.SW .s4 ⟨.s2, .int64 4⟩⟩))
  have hSep2 : s12.mach.data.dmem =⋆ Eq (b2.At (sretPtr + 8#32)) ⋆
      (Eq ((Int.toBytes 4 (BitVec.ofNat 32 k.val).toInt).At (sretPtr + 4#32)) ⋆
      (Eq (b0.At sretPtr) ⋆ (Eq (b3.At (sretPtr + 12#32)) ⋆
      (Eq (b4.At (sretPtr + 16#32)) ⋆ R)))) := by
    rw [hD12, hS2_11, hS4_11,
      show BitVec.setWidth 32 (Int64.toBitVec 4) = 4#32 from rfl]
    fperm (Mem.storeInt_sep (sretPtr + 4#32) 4 b1 _ s11.mach.data.dmem
      ⟨hSep1, hLens.2.1⟩ (BitVec.ofNat 32 k.val).toInt)
  have hL2' := Mem.loadInt_sep b2 (sretPtr + 8#32) 4 _ _ hSep2 hLens.2.2.1 (by decide)
  obtain ⟨s13, h13, hPc13, hR13, hD13, hL13⟩ := step_sw_m2 (oldV := Int.ofBytes b2)
    (pc64_rw hPc12 (by decide)) (by rw [hR12, hS2_11]; exact aligned_add_const hAlSret (by decide))
    (by rw [hR12, hS2_11]; exact hL2')
    (by decide : boot0FetchDecode 0x6000_bb08#32 = some (4, ⟨.SW .s6 ⟨.s2, .int64 8⟩⟩))
  have hSep3 : s13.mach.data.dmem =⋆ Eq (b3.At (sretPtr + 12#32)) ⋆
      (Eq ((Int.toBytes 4 (~~~(BitVec.ofNat 32 k.val)).toInt).At (sretPtr + 8#32)) ⋆
      (Eq ((Int.toBytes 4 (BitVec.ofNat 32 k.val).toInt).At (sretPtr + 4#32)) ⋆
      (Eq (b0.At sretPtr) ⋆ (Eq (b4.At (sretPtr + 16#32)) ⋆ R)))) := by
    rw [hD13, hR12, hS2_11, hS6_11,
      show BitVec.setWidth 32 (Int64.toBitVec 8) = 8#32 from rfl]
    fperm (Mem.storeInt_sep (sretPtr + 8#32) 4 b2 _ s12.mach.data.dmem
      ⟨hSep2, hLens.2.2.1⟩ (~~~(BitVec.ofNat 32 k.val)).toInt)
  have hL3' := Mem.loadInt_sep b3 (sretPtr + 12#32) 4 _ _ hSep3 hLens.2.2.2.1 (by decide)
  obtain ⟨s14, h14, hPc14, hR14, hD14, hL14⟩ := step_sw_m2 (oldV := Int.ofBytes b3)
    (pc64_rw hPc13 (by decide))
    (by rw [hR13, hR12, hS2_11]; exact aligned_add_const hAlSret (by decide))
    (by rw [hR13, hR12, hS2_11]; exact hL3')
    (by decide : boot0FetchDecode 0x6000_bb0c#32 = some (4, ⟨.SW .a1 ⟨.s2, .int64 12⟩⟩))
  obtain ⟨s15, h15, hPc15, hR15, hD15, hL15⟩ := step_addi (pc64_rw hPc14 (by decide))
    (RegFile.get_x0 _)
    (by decide : boot0FetchDecode 0x6000_bb10#32 = some (2, ⟨.ADDI .a1 .x0 (.int64 16)⟩))
  obtain ⟨s16, h16, hPc16, hR16, hD16, hL16⟩ := step_add (pc64_rw hPc15 (by decide))
    (by rw [hR15, rget_eq (by decide)])
    (by rw [hR15, rget_ne (by decide), hR14, hR13, hR12, hS2_11])
    (by decide : boot0FetchDecode 0x6000_bb12#32 = some (2, ⟨.ADD .a1 .a1 .s2⟩))
  have hSep4 : s16.mach.data.dmem =⋆ Eq (b4.At (sretPtr + 16#32)) ⋆
      (Eq ((Int.toBytes 4 tag.toInt).At (sretPtr + 12#32)) ⋆
      (Eq ((Int.toBytes 4 (~~~(BitVec.ofNat 32 k.val)).toInt).At (sretPtr + 8#32)) ⋆
      (Eq ((Int.toBytes 4 (BitVec.ofNat 32 k.val).toInt).At (sretPtr + 4#32)) ⋆
      (Eq (b0.At sretPtr) ⋆ R)))) := by
    rw [hD16, hD15, hD14, hR13, hR12, hS2_11, hA1_11,
      show BitVec.setWidth 32 (Int64.toBitVec 12) = 12#32 from rfl]
    fperm (Mem.storeInt_sep (sretPtr + 12#32) 4 b3 _ s13.mach.data.dmem
      ⟨hSep3, hLens.2.2.2.1⟩ tag.toInt)
  have hL4' := Mem.loadInt_sep b4 (sretPtr + 16#32) 4 _ _ hSep4 hLens.2.2.2.2 (by decide)
  have hA1_16 : s16.mach.data.regs.get .a1 = sretPtr + 16#32 := by
    rw [hR16, rget_eq (by decide), BitVec.add_comm]; exact congrArg (sretPtr + ·) (by decide)
  have hS0_16 : s16.mach.data.regs.get .s0 = imgBase ^^^ tag := by
    rw [hR16, rget_ne (by decide), hR15, rget_ne (by decide), hR14, hR13, hR12, hS0_11]
  obtain ⟨s17, h17, hPc17, hR17, hD17, hL17⟩ := step_sw_m2 (oldV := Int.ofBytes b4)
    (pc64_rw hPc16 (by decide))
    (by rw [hA1_16]; simpa using aligned_add_const hAlSret (by decide))
    (by rw [hA1_16]; simpa using hL4')
    (by decide : boot0FetchDecode 0x6000_bb14#32 = some (2, ⟨.SW .s0 ⟨.a1, .int64 0⟩⟩))
  have hSep5 : s17.mach.data.dmem =⋆ Eq (b0.At sretPtr) ⋆
      (Eq ((Int.toBytes 4 (imgBase ^^^ tag).toInt).At (sretPtr + 16#32)) ⋆
      (Eq ((Int.toBytes 4 tag.toInt).At (sretPtr + 12#32)) ⋆
      (Eq ((Int.toBytes 4 (~~~(BitVec.ofNat 32 k.val)).toInt).At (sretPtr + 8#32)) ⋆
      (Eq ((Int.toBytes 4 (BitVec.ofNat 32 k.val).toInt).At (sretPtr + 4#32)) ⋆ R)))) := by
    rw [hD17, hA1_16, hS0_16]
    simp only [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
    fperm (Mem.storeInt_sep (sretPtr + 16#32) 4 b4 _ s16.mach.data.dmem
      ⟨hSep4, hLens.2.2.2.2⟩ (imgBase ^^^ tag).toInt)
  have hL0' := Mem.loadInt_sep b0 sretPtr 4 _ _ hSep5 hLens.1 (by decide)
  have hS2_17 : s17.mach.data.regs.get .s2 = sretPtr := by
    rw [hR17, hR16, rget_ne (by decide), hR15, rget_ne (by decide), hR14, hR13, hR12, hS2_11]
  have hA0_17 : s17.mach.data.regs.get .a0 = 0#32 := by
    rw [hR17, hR16, rget_ne (by decide), hR15, rget_ne (by decide), hR14, hR13, hR12, hA0_11]
  obtain ⟨s18, h18, hPc18, hR18, hD18, hL18⟩ := step_sw_m2 (oldV := Int.ofBytes b0)
    (pc64_rw hPc17 (by decide)) (by rw [hS2_17]; simpa using hAlSret)
    (by rw [hS2_17]; simpa using hL0')
    (by decide : boot0FetchDecode 0x6000_bb16#32 = some (4, ⟨.SW .a0 ⟨.s2, .int64 0⟩⟩))
  obtain ⟨s19, h19, hPc19, _, hD19, hL19⟩ := step_jal (pc64_rw hPc18 (by decide)) (by decide)
    (by decide : boot0FetchDecode 0x6000_bb1a#32 = some (4, ⟨.JAL .x0 (.int64 (-4896))⟩))
  have hSepEnd : s19.mach.data.dmem =⋆
      Eq ((Int.toBytes 4 (0#32 : BitVec 32).toInt).At sretPtr) ⋆
      (Eq ((Int.toBytes 4 (imgBase ^^^ tag).toInt).At (sretPtr + 16#32)) ⋆
      (Eq ((Int.toBytes 4 tag.toInt).At (sretPtr + 12#32)) ⋆
      (Eq ((Int.toBytes 4 (~~~(BitVec.ofNat 32 k.val)).toInt).At (sretPtr + 8#32)) ⋆
      (Eq ((Int.toBytes 4 (BitVec.ofNat 32 k.val).toInt).At (sretPtr + 4#32)) ⋆ R)))) := by
    rw [hD19, hD18, hS2_17, hA0_17]
    simp only [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
    exact Mem.storeInt_sep sretPtr 4 b0 _ s17.mach.data.dmem
      ⟨hSep5, hLens.1⟩ (0#32 : BitVec 32).toInt
  exact ⟨s19, .step h1 (.step h2 (.step h3 (.step h4 (.step h5 (.step h6 (.step h7 (.step h8
      (.step h9 (.step h10 (.step h11 (.step h12 (.step h13 (.step h14 (.step h15 (.step h16
        (.step h17 (.step h18 (.step h19 (.refl (cfg := bao1xCfg) s19))))))))))))))))))),
    by unfold pc32; rw [hPc19, pc32_pc64]; decide,
    by rw [hL19, hL18, hL17, hL16, hL15, hL14, hL13, hL12, hL11'],
    { discrim   := memLoadU32_of_sep hSepEnd
    , keyIdx    := memLoadU32_of_sep (by framecalc)
    , keyInv    := memLoadU32_of_sep (by framecalc)
    , tagWord   := memLoadU32_of_sep (by framecalc)
    , targetVal := memLoadU32_of_sep (by framecalc) }⟩

/-- **Kernel-Checked `validate_image` Call-Site & Return-Discriminant Certificate:**
Certifies all 3 Ed25519 leaf call sites, the `aad_len` reload at `0x6000_b4be`, all 6 error-path
discriminant stores (`1`), stack teardown (`sp += 1440`), and sole return `0x6000_a832`. -/
private theorem bao1xBoot0_validateImage_sites_exact :
    boot0FetchDecode 0x6000_ad68#32 = some (4, ⟨.AUIPC .ra (.int64 6)⟩) ∧
    boot0FetchDecode 0x6000_ad6c#32 = some (4, ⟨.JALR .ra .ra (.int64 1226)⟩) ∧
    (0x6000_ad68#32 + ((6 : Int64).toBitVec.setWidth 32 <<< 12) +
      (1226 : Int64).toBitVec.setWidth 32) = PC_VERIFYING_KEY_NEW ∧
    boot0FetchDecode 0x6000_b4be#32 = some (2, ⟨.LW .a2 ⟨.sp, .int64 116⟩⟩) ∧
    boot0FetchDecode 0x6000_b5bc#32 = some (4, ⟨.AUIPC .ra (.int64 8)⟩) ∧
    boot0FetchDecode 0x6000_b5c0#32 = some (4, ⟨.JALR .ra .ra (.int64 602)⟩) ∧
    (0x6000_b5bc#32 + ((8 : Int64).toBitVec.setWidth 32 <<< 12) +
      (602 : Int64).toBitVec.setWidth 32) = PC_VERIFY_STRICT ∧
    boot0FetchDecode 0x6000_b662#32 = some (4, ⟨.AUIPC .ra (.int64 0xffffb)⟩) ∧
    boot0FetchDecode 0x6000_b666#32 = some (4, ⟨.JALR .ra .ra (.int64 1552)⟩) ∧
    (0x6000_b662#32 + ((0xffffb : Int64).toBitVec.setWidth 32 <<< 12) +
      (1552 : Int64).toBitVec.setWidth 32) = PC_VERIFY_PREHASHED ∧
    boot0FetchDecode 0x6000_a7e8#32 = some (2, ⟨.ADDI .a0 .x0 (.int64 1)⟩) ∧
    boot0FetchDecode 0x6000_a7ea#32 = some (4, ⟨.SW .a0 ⟨.s2, .int64 0⟩⟩) ∧
    boot0FetchDecode 0x6000_a8ba#32 = some (2, ⟨.ADDI .s3 .x0 (.int64 1)⟩) ∧
    boot0FetchDecode 0x6000_a906#32 = some (4, ⟨.SW .s3 ⟨.s2, .int64 0⟩⟩) ∧
    boot0FetchDecode 0x6000_b78e#32 = some (2, ⟨.ADDI .a0 .x0 (.int64 1)⟩) ∧
    boot0FetchDecode 0x6000_b9dc#32 = some (2, ⟨.ADDI .a3 .x0 (.int64 1)⟩) ∧
    boot0FetchDecode 0x6000_b9de#32 = some (4, ⟨.SW .a3 ⟨.s2, .int64 0⟩⟩) ∧
    boot0FetchDecode 0x6000_ba48#32 = some (2, ⟨.ADDI .a0 .x0 (.int64 1)⟩) ∧
    boot0FetchDecode 0x6000_bb20#32 = some (2, ⟨.ADDI .a1 .x0 (.int64 1)⟩) ∧
    boot0FetchDecode 0x6000_bb22#32 = some (4, ⟨.SW .a1 ⟨.s2, .int64 0⟩⟩) ∧
    boot0FetchDecode 0x6000_a82e#32 = some (4, ⟨.ADDI .sp .sp (.int64 1440)⟩) ∧
    boot0FetchDecode PC_VALIDATE_IMAGE_RET = some (2, ⟨.JALR .x0 .ra (.int64 0)⟩) :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
   by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
   by decide, by decide, by decide, by decide, by decide, by decide⟩

end -- public section (gates 4b-7)

/-! ## 3. Trace-Specific Zero-Axiom `SigCheckRunContract` & Master `validate_image` Soundness -/

public section

/-- Stack headroom (`16 KiB`) guaranteed below `sp` for Ed25519 / SHA-512 leaf calls inside
2 MiB SRAM `[SRAM_BASE, SRAM_TOP)`. -/
@[expose] def LEAF_STACK_BYTES : Nat := 16384

/-- Minimal valid M-mode SRAM call-frame precondition for a leaf call at `st` returning to `retPc`:
1. `Bao1xMmioMemLayout` and `SramMapped` hold on `st.mach.data.dmem`,
2. `sp` is 4-byte aligned with `[sp - stackBytes, sp) ⊆ [SRAM_BASE, SRAM_TOP)`,
3. The direct-mode M-mode trap vector `mtvec &&& ~~~3#32` is distinct from `retPc` (preventing
   a 1-step misaligned/illegal trap from spoofing a normal return at `retPc`). -/
@[expose] def ValidLeafCallFrame (st : MmioState 32) (retPc : BitVec 32)
    (stackBytes : Nat) : Prop :=
  let sp := st.mach.data.regs.get .sp
  Bao1xMmioMemLayout st.mach.data.dmem ∧
  SramMapped st.mach.data.dmem ∧
  isAligned .W32 sp = true ∧
  SRAM_BASE.toNat + stackBytes ≤ sp.toNat ∧
  sp.toNat ≤ SRAM_TOP.toNat ∧
  st.mach.data.csrs.mtvec &&& ~~~3#32 ≠ retPc

/-- Address span `[base, base + len)` is disjoint from the downward SRAM stack frame
`[sp - stackBytes, sp)`. -/
@[expose] def DisjointFromStack (sp : BitVec 32) (stackBytes : Nat)
    (base : BitVec 32) (len : Nat) : Prop :=
  base.toNat + len ≤ sp.toNat - stackBytes ∨ sp.toNat ≤ base.toNat

/-- `168`-byte SRAM layout of `bao1x_hal::sha512::Sha512` parameterized by arbitrary `4`-byte
internal alignment padding `pad1` (`28..31`) and `7`-byte trailing alignment padding `pad2`
(`161..167`), kept `rfl`-identical to `CombohashDriver.sha512HasherStateBytesWithPad`.
Matches real POR executions of `v0.10.0` `bao1x-boot0.img`, where `validate_image`
(`0x6000_af78..0x6000_afa4`) writes only `0..27` and calls `memset(hasherPtr + 32, 0, 129)`
covering `32..160`, leaving the `11` Rust `#[repr(Rust)]` padding bytes untouched and unread by
`PC_SHA512_FINALIZE` (`0x6000_6d02`). -/
@[expose] def sha512HasherStateBytesWithPad (payload pad1 pad2 : List UInt8) : List UInt8 :=
  let blocks := payload.length / 128
  let rem := payload.length % 128
  let tail := payload.drop (128 * blocks)
  let u32LE (w : BitVec 32) : List UInt8 :=
    [ UInt8.ofBitVec (w.setWidth 8),
      UInt8.ofBitVec ((w >>> 8).setWidth 8),
      UInt8.ofBitVec ((w >>> 16).setWidth 8),
      UInt8.ofBitVec ((w >>> 24).setWidth 8) ]
  let u128LE (n : Nat) : List UInt8 :=
    (List.range 16).map fun i => UInt8.ofNat ((n >>> (8 * i)) % 256)
  u32LE (HW_SEG_LKEY_MEM + 0x600#32) ++
  u32LE 16#32 ++
  u128LE blocks ++
  u32LE HW_COMBOHASH_BASE ++
  pad1 ++
  tail ++ List.replicate (128 - rem) 0 ++
  [UInt8.ofNat rem] ++
  pad2

/-- Canonical zero-padded `168`-byte SRAM layout of `bao1x_hal::sha512::Sha512` (matching
`PC_SHA512_FINALIZE` at `0x6000_6d02` and `validate_image` at `0x6000_af70..0x6000_b0ce` in
`bao1x-boot0.img`, `rfl`-identical to
`sha512HasherStateBytesWithPad payload (List.replicate 4 0) (List.replicate 7 0)`):
- `0..3`: `digest_ptr = HW_SEG_LKEY_MEM + 0x600#32` (`0x4002_0600`, 4 B LE)
- `4..7`: `digest_len = 16#32` (4 B LE)
- `8..23`: `block_len = payload.length / 128` (`u128`, 16 B LE)
- `24..27`: `hw_base = HW_COMBOHASH_BASE` (`0x4002_b000`, 4 B LE)
- `28..31`: `4` B Rust `#[repr(Rust)]` internal alignment padding (canonically `0` here)
- `32..159`: `128` B partial-block buffer (`tail` of length `rem = payload.length % 128`,
  zero-padded to `128` B)
- `160`: `pos = rem` (`1` B)
- `161..167`: `7` B Rust `#[repr(Rust)]` trailing alignment padding (canonically `0` here)

**Rust ABI padding note:** Under Rust's `#[repr(Rust)]` layout on RV32, the `4`-byte internal
padding gap (`28..31`) and `7`-byte trailing padding gap (`161..167`) are uninitialized /
indeterminate; `Sha512HasherHolds` existentially quantifies over arbitrary `(pad1, pad2)` via
`sha512HasherStateBytesWithPad`. -/
@[expose] def sha512HasherStateBytes (payload : List UInt8) : List UInt8 :=
  let blocks := payload.length / 128
  let rem := payload.length % 128
  let tail := payload.drop (128 * blocks)
  let u32LE (w : BitVec 32) : List UInt8 :=
    [ UInt8.ofBitVec (w.setWidth 8),
      UInt8.ofBitVec ((w >>> 8).setWidth 8),
      UInt8.ofBitVec ((w >>> 16).setWidth 8),
      UInt8.ofBitVec ((w >>> 24).setWidth 8) ]
  let u128LE (n : Nat) : List UInt8 :=
    (List.range 16).map fun i => UInt8.ofNat ((n >>> (8 * i)) % 256)
  u32LE (HW_SEG_LKEY_MEM + 0x600#32) ++
  u32LE 16#32 ++
  u128LE blocks ++
  u32LE HW_COMBOHASH_BASE ++
  List.replicate 4 0 ++
  tail ++ List.replicate (128 - rem) 0 ++
  [UInt8.ofNat rem] ++
  List.replicate 7 0

/-- Encode 4 little-endian bytes from `bs` at byte index `off` as a 32-bit word. -/
@[expose] def bytesU32LEAt (bs : List UInt8) (off : Nat) : BitVec 32 :=
  let b0 := (bs.getD off 0).toNat
  let b1 := (bs.getD (off + 1) 0).toNat
  let b2 := (bs.getD (off + 2) 0).toNat
  let b3 := (bs.getD (off + 3) 0).toNat
  BitVec.ofNat 32 (b0 + (b1 <<< 8) + (b2 <<< 16) + (b3 <<< 24))

/-- Ordered M0 `COMBOHASH` SHA-512 writes for a DMA burst of `nBlocks ∈ {1, 2, 3, 4}` 128-byte
blocks matching `PC_SHA512_COMPRESS` (`0x6001_3d54..0x6001_3d8a` in `bao1x-boot0.img`):
`32 * nBlocks` LE 32-bit message words to `HW_SEG_LKEY_MEM + 0x400 + 4 * j`, followed by
`SFR_OPT1 := nBlocks - 1`, `SFR_CRFUNC := 1` (`Sha512`), and `SFR_AR := 0x5a`. -/
@[expose] def combohashSha512ChunkWrites (chunk : List UInt8) (nBlocks : Nat) :
    List (MmioEvent 32) :=
  ((List.range (32 * nBlocks)).map fun j =>
    MmioEvent.write (HW_SEG_LKEY_MEM + 0x400#32 + BitVec.ofNat 32 (4 * j))
      (bytesU32LEAt chunk (4 * j)) 32) ++
  [ MmioEvent.write (HW_COMBOHASH_BASE + 0x10#32) (BitVec.ofNat 32 (nBlocks - 1)) 32
  , MmioEvent.write HW_COMBOHASH_BASE 1#32 32
  , MmioEvent.write (HW_COMBOHASH_BASE + 0x04#32) 0x5a#32 32 ]

/-- Structurally recursive 4-block-chunked M0 `COMBOHASH` SHA-512 write stream matching
`PC_SHA512_COMPRESS` (`0x6001_3d54..0x6001_3da6`: greedy bursts of `min remBlocks 4` blocks). -/
@[expose] def combohashPrefixWritesAux : Nat → List UInt8 → List (MmioEvent 32)
  | 0, _ => []
  | fuel + 1, bs =>
    let remBlocks := bs.length / 128
    if remBlocks = 0 then []
    else
      let c := min remBlocks 4
      combohashSha512ChunkWrites (bs.take (128 * c)) c ++
        combohashPrefixWritesAux fuel (bs.drop (128 * c))

/-- Ordered M0 `COMBOHASH` SHA-512 block writes for all `prefixBytes.length / 128` full 128-byte
blocks of `prefixBytes` in `PC_SHA512_COMPRESS`'s exact 4-block DMA bursts (empty if `< 128` B). -/
@[expose] def combohashPrefixWrites (prefixBytes : List UInt8) : List (MmioEvent 32) :=
  combohashPrefixWritesAux (prefixBytes.length / 128) prefixBytes

/-- Structurally recursive 1-block-per-trigger M0 `COMBOHASH` SHA-512 write stream matching
`Sha512::finalize` (`0x6000_6eb0`/`0x6000_6eca`, `a2 = 1` block per `PC_SHA512_COMPRESS` call). -/
@[expose] def combohashBlockStreamWritesAux : Nat → List UInt8 → List (MmioEvent 32)
  | 0, _ => []
  | n + 1, bs => combohashSha512ChunkWrites (bs.take 128) 1 ++
      combohashBlockStreamWritesAux n (bs.drop 128)

/-- Ordered M0 `COMBOHASH` SHA-512 single-block writes for `bs.length / 128` 128-byte blocks. -/
@[expose] def combohashBlockStreamWrites (bs : List UInt8) : List (MmioEvent 32) :=
  combohashBlockStreamWritesAux (bs.length / 128) bs

/-- Ordered M0 `COMBOHASH` digest-window read events matching `Sha512::finalize`'s exact loop
(`0x6000_6ef8..0x6000_6f38`): for each of the `8` 64-bit digest words `w = 0..7`, `lw a3, 4(a0)`
reads the high 32-bit word (`HW_SEG_LKEY_MEM + 0x600 + 8 * w + 4`) BEFORE `lw a4, 0(a0)` reads
the low 32-bit word (`HW_SEG_LKEY_MEM + 0x600 + 8 * w`). -/
@[expose] def combohashDigestReadEvents (digest64 : List UInt8) : List (MmioEvent 32) :=
  ((List.range 8).map fun w =>
    [ MmioEvent.read (HW_SEG_LKEY_MEM + 0x600#32 + BitVec.ofNat 32 (8 * w + 4))
        (bytesU32LEAt digest64 (8 * w + 4)) 32
    , MmioEvent.read (HW_SEG_LKEY_MEM + 0x600#32 + BitVec.ofNat 32 (8 * w))
        (bytesU32LEAt digest64 (8 * w)) 32 ]).flatten

/-- Ordered M0 `COMBOHASH` digest-window read events in ascending word order (`+0, +4, ..., +60`),
matching `VerifyingKey::verify_raw`'s challenge-digest readout at `0x6001_30e8` in
`bao1x-boot0.img`. -/
@[expose] def combohashDigestReadEventsAsc (digest64 : List UInt8) : List (MmioEvent 32) :=
  (List.range 16).map fun j =>
    MmioEvent.read (HW_SEG_LKEY_MEM + 0x600#32 + BitVec.ofNat 32 (4 * j))
      (bytesU32LEAt digest64 (4 * j)) 32

/-- Hardware-faithful `COMBOHASH` MMIO consistency over a single `Sha512::finalize` (`0x6000_6ef8`)
segment `seg` (`(+4, +0)` pair digest read order):
1. `seg` drives all 128-byte blocks of `writtenBlocks` into `COMBOHASH`,
2. `seg` reads all 16 digest words of `sha512 digestMsg` in `0x6000_6ef8`'s exact `(+4, +0)` order,
3. every digest-window read (`HW_SEG_LKEY_MEM + 0x600 + 4 * j`, `j = 0..15`) in `seg` returns the
   exact word `bytesU32LEAt (sha512 digestMsg) (4 * j)` (ruling out write-blind `MmioEnv`). -/
@[expose] def CombohashDigestSegment (seg : List (MmioEvent 32))
    (writtenBlocks : List UInt8) (digestMsg : List UInt8) : Prop :=
  HasOrderedMmio seg (combohashBlockStreamWrites writtenBlocks) ∧
  HasOrderedMmio seg (combohashDigestReadEvents (sha512 digestMsg)) ∧
  ∀ (j : Fin 16) (v : BitVec 32),
    MmioEvent.read (HW_SEG_LKEY_MEM + 0x600#32 + BitVec.ofNat 32 (4 * j.val)) v 32 ∈ seg →
    v = bytesU32LEAt (sha512 digestMsg) (4 * j.val)

/-- Hardware-faithful `COMBOHASH` MMIO consistency over a `VerifyingKey::verify_raw` (`0x6001_30e8`)
challenge-hash segment `seg` (ascending `+0, +4, ..., +60` word digest read order):
1. `seg` drives all 128-byte blocks of `writtenBlocks` into `COMBOHASH`,
2. `seg` reads all 16 digest words of `sha512 digestMsg` in ascending `+0..+60` word order,
3. every digest-window read (`HW_SEG_LKEY_MEM + 0x600 + 4 * j`, `j = 0..15`) in `seg` returns the
   exact word `bytesU32LEAt (sha512 digestMsg) (4 * j)`. -/
@[expose] def CombohashDigestSegmentAsc (seg : List (MmioEvent 32))
    (writtenBlocks : List UInt8) (digestMsg : List UInt8) : Prop :=
  HasOrderedMmio seg (combohashBlockStreamWrites writtenBlocks) ∧
  HasOrderedMmio seg (combohashDigestReadEventsAsc (sha512 digestMsg)) ∧
  ∀ (j : Fin 16) (v : BitVec 32),
    MmioEvent.read (HW_SEG_LKEY_MEM + 0x600#32 + BitVec.ofNat 32 (4 * j.val)) v 32 ∈ seg →
    v = bytesU32LEAt (sha512 digestMsg) (4 * j.val)

/-- Two-stage `COMBOHASH` MMIO consistency for `PC_VERIFY_PREHASHED` (`stCall →[n] stRet`):
1. first segment `pfxPre` (`prehashed_message.finalize()` at `0x6000_6ef8`): compresses remaining
   blocks `(sha512Pad payload).drop (128 * (payload.length / 128))` and reads `sha512 payload`
   in `(+4, +0)` pair order (`CombohashDigestSegment`),
2. second segment `pfxChal` (`verify_raw` challenge hash at `0x6001_30e8`): compresses all blocks
   of `sha512Pad hMsg` and reads `sha512 hMsg` in ascending `+0..+60` order
   (`CombohashDigestSegmentAsc`). -/
@[expose] def CombohashPrehashedConsistent (env : MmioEnv 32) (n : Nat)
    (stCall stRet : MmioState 32) (payload hMsg : List UInt8) : Prop :=
  Boot0Steps env n stCall stRet ∧
  ∃ pfxPre pfxChal : List (MmioEvent 32),
    stRet.mmioLog = pfxChal ++ pfxPre ++ stCall.mmioLog ∧
    CombohashDigestSegment pfxPre
      ((sha512Pad payload).drop (128 * (payload.length / 128))) payload ∧
    CombohashDigestSegmentAsc pfxChal (sha512Pad hMsg) hMsg

/-- Single-stage `COMBOHASH` MMIO consistency for `PC_VERIFY_STRICT` (`stCall →[n] stRet`):
compresses all padded blocks of `sha512Pad hMsg` and reads `sha512 hMsg` in `verify_raw`'s
ascending `+0..+60` word order (`CombohashDigestSegmentAsc`). -/
@[expose] def CombohashStrictConsistent (env : MmioEnv 32) (n : Nat)
    (stCall stRet : MmioState 32) (hMsg : List UInt8) : Prop :=
  Boot0Steps env n stCall stRet ∧
  ∃ pfxChal : List (MmioEvent 32),
    stRet.mmioLog = pfxChal ++ stCall.mmioLog ∧
    CombohashDigestSegmentAsc pfxChal (sha512Pad hMsg) hMsg

/-- Prefix-faithful state & MMIO-log predicate for the `168`-byte `bao1x_hal::sha512::Sha512`
hasher struct at `hasherPtr` in `dmem` after absorbing `payload`:
1. `dmem` holds the `168`-byte `Sha512` tail/counter struct (`sha512HasherStateBytesWithPad`)
   for some arbitrary Rust `#[repr(Rust)]` struct-padding bytes `pad1` (`4` B at `28..31`) and
   `pad2` (`7` B at `161..167`),
2. `log` records the `COMBOHASH.SFR_OPT2 := 4` (`HW_COMBOHASH_BASE + 0x14#32`,
   `CR_OPT_IFSTART = 1` at `0x6000_af70..0x6000_af76`) hardware SHA-512 IV reset anchored
   chronologically before the exact ordered M0 `COMBOHASH` SHA-512 block writes for all
   `128 * (payload.length / 128)` prefix bytes already compressed into hardware (non-vacuous even
   when `payload.length < 128`). -/
@[expose] def Sha512HasherHolds (log : List (MmioEvent 32)) (dmem : Mem 32)
    (hasherPtr : BitVec 32) (payload : List UInt8) : Prop :=
  (∃ pad1 pad2 : List UInt8, pad1.length = 4 ∧ pad2.length = 7 ∧
    MemBytesAt dmem hasherPtr (sha512HasherStateBytesWithPad payload pad1 pad2)) ∧
  HasOrderedMmio log
    (MmioEvent.write (HW_COMBOHASH_BASE + 0x14#32) 4#32 32 ::
      combohashPrefixWrites (payload.take (128 * (payload.length / 128))))

/-- Normal, non-zero-length, non-trapping first-return execution of a leaf call from `entryPc`
to `retPc` under `Boot0Steps`:
1. `n > 0` and `retPc ≠ entryPc` (rules out `n = 0` `MmioByteSteps.refl` counterexamples),
2. starts at `stCall.mach.pc = pc64 entryPc` with `ra = retPc` and finishes at
   `stRet.mach.pc = pc64 retPc` via `Boot0Steps env n stCall stRet`,
3. `stCall.mach.data.csrs.mtvec &&& ~~~3#32 ≠ retPc` and no prefix step `k < n` visits
   `retPc`, the active trap target `mtvec &&& ~~~3#32`, `0x6000_22cc` (`PC_START_TRAP &&& ~~~3`),
   or `0x6000_0458` (`PC_ABORT &&& ~~~3`), ruling out trap-spoofed returns. -/
@[expose] def NormalReturnSteps (env : MmioEnv 32) (n : Nat) (entryPc retPc : BitVec 32)
    (stCall stRet : MmioState 32) : Prop :=
  n > 0 ∧
  retPc ≠ entryPc ∧
  stCall.mach.pc = pc64 entryPc ∧
  stCall.mach.data.regs.get .ra = retPc ∧
  stRet.mach.pc = pc64 retPc ∧
  Boot0Steps env n stCall stRet ∧
  stCall.mach.data.csrs.mtvec &&& ~~~3#32 ≠ retPc ∧
  ∀ k < n, ∀ sk, Boot0Steps env k stCall sk →
    sk.mach.pc ≠ pc64 retPc ∧
    sk.mach.pc ≠ pc64 (stCall.mach.data.csrs.mtvec &&& ~~~3#32) ∧
    sk.mach.pc ≠ pc64 0x6000_22cc#32 ∧
    sk.mach.pc ≠ pc64 0x6000_0458#32

/-- Trivial accept-all `SigCheckOracle` witnessing unconditional non-vacuity of
`SigCheckRunContract` for every `ValidateImageRun` (`sigCheckCallContract_nonvacuous_acceptAll`).
(For real non-trivial RFC 8032 non-vacuity see `rfc8032_strict_sig_nonvacuous` and
`memHasVerifyingKey_nonvacuous_boot0_pubkeys`.) -/
@[expose] def acceptAllSigOracle : SigCheckOracle where
  validPubkey := fun _ => True
  sigAccepted := fun _ _ _ _ _ _ => True

/-- Complete `Boot0Steps`-chained execution trace through `validate_image`
(`0x6000_a44c..0x6000_a832`) on one of the 3 burned-in `SecurityConfiguration`s. Every checkpoint
is sequentially linked via `Boot0Steps` from `st0` to `stRet`, every security gate (including tag
non-zero, 138-step dual-OWC revocation with direct `stAfterRev` links, full 192-byte
`MemHasVerifyingKey`, prefix-faithful `Sha512HasherHolds`, `CombohashPrehashedConsistent` /
`CombohashStrictConsistent`, FIDO2 `aad_len ≤ 60`, post-loop check, jump table, ARB, and sret
packaging) is directly executed on `bao1x-boot0.img`. -/
structure ValidateImageRun (env : MmioEnv 32) (cfg : Boot0SecConfig) (hdr : SigBlockHeader)
    (spVal sretPtr retPc : BitVec 32) (dmem0 : Mem 32) (st0 stRet : MmioState 32) where
  cfgValid     : cfg = secCfgBoot0Self ∨ cfg = secCfgBoot0ToBoot1 ∨ cfg = secCfgBoot0ToAltBoot1
  entryPc      : st0.mach.pc = pc64 PC_VALIDATE_IMAGE
  retPcEq      : stRet.mach.pc = pc64 retPc
  layout0      : Bao1xMmioMemLayout dmem0
  spAl         : isAligned .W32 spVal = true
  sretAl       : isAligned .W32 sretPtr = true
  -- Gate states reached chronologically along a single `Boot0Steps` trace from `st0` to `stRet`
  stSigMagic   : MmioState 32
  stAfterMagic : MmioState 32
  stVer        : MmioState 32
  stAfterVer   : MmioState 32
  stFc         : MmioState 32
  stAfterFc    : MmioState 32
  stTag        : MmioState 32
  stAfterTag   : MmioState 32
  stRev        : MmioState 32
  stAfterRev   : MmioState 32
  stRevChk1    : MmioState 32
  stAfterRev1  : MmioState 32
  stRevChk2    : MmioState 32
  stAfterRev2  : MmioState 32
  stFromCall   : MmioState 32
  stFromRet    : MmioState 32
  stVkChk      : MmioState 32
  stAfterVk    : MmioState 32
  stLen        : MmioState 32
  stAfterLen   : MmioState 32
  stAad        : MmioState 32
  stAfterAad   : MmioState 32
  stSigCall    : MmioState 32
  stSigRet     : MmioState 32
  stSigBr      : MmioState 32
  stAcc        : MmioState 32
  stAfterAcc   : MmioState 32
  stPost       : MmioState 32
  stAfterPost  : MmioState 32
  stJt         : MmioState 32
  stAfterJt    : MmioState 32
  stArb        : MmioState 32
  stAfterArb   : MmioState 32
  stPack       : MmioState 32
  stAfterPack  : MmioState 32
  -- Chosen key slot `k : Fin 4`, revocation stack framing, and return-buffer framing
  k            : Fin 4
  vPri         : BitVec 32
  vDup         : BitVec 32
  bRevSlot     : List UInt8
  Rrev         : Mem 32 → Prop
  disc         : BitVec 32
  arbVal       : BitVec 32
  b0           : List UInt8
  b1           : List UInt8
  b2           : List UInt8
  b3           : List UInt8
  b4           : List UInt8
  Rpack        : Mem 32 → Prop
  -- Inter-gate `Boot0Steps` reachability chain (`st0 →* stSigMagic →* ... →* stAfterPack →* stRet`)
  hToMagic     : ∃ n, Boot0Steps env n st0 stSigMagic
  hMagicToVer  : ∃ n, Boot0Steps env n stAfterMagic stVer
  hVerToFc     : ∃ n, Boot0Steps env n stAfterVer stFc
  hFcToTag     : ∃ n, Boot0Steps env n stAfterFc stTag
  hTagToRev    : ∃ n, Boot0Steps env n stAfterTag stRev
  hRevToChk1   : ∃ n, Boot0Steps env n stAfterRev stRevChk1
  hChk1ToChk2  : ∃ n, Boot0Steps env n stAfterRev1 stRevChk2
  hChk2ToFrom  : ∃ n, Boot0Steps env n stAfterRev2 stFromCall
  hFromToVk    : ∃ n, Boot0Steps env n stFromRet stVkChk
  hVkToLen     : ∃ n, Boot0Steps env n stAfterVk stLen
  hLenToAad    : ∃ n, Boot0Steps env n stAfterLen stAad
  hSigBrToAcc  : ∃ n, Boot0Steps env n stSigBr stAcc
  hAccToPost   : ∃ n, Boot0Steps env n stAfterAcc stPost
  hPostToJt    : ∃ n, Boot0Steps env n stAfterPost stJt
  hJtToArb     : ∃ n, Boot0Steps env n stAfterJt stArb
  hArbToPack   : ∃ n, Boot0Steps env n stAfterArb stPack
  hPackToRet   : ∃ n, Boot0Steps env n stAfterPack stRet
  -- 1. Gate 2: `sig.magic` check (`0x6000_a692`, 10 real steps)
  hMagicPc     : stSigMagic.mach.pc = pc64 0x6000_a692#32
  hMagicSp     : stSigMagic.mach.data.regs.get .sp = spVal
  hMagicSig    : MemHasSigHeader stSigMagic.mach.data.dmem (spVal + 48#32) hdr
  hMagicSteps  : Boot0Steps env 10 stSigMagic stAfterMagic
  hMagicPass   : pc32 stAfterMagic = 0x6000_a6ae#32
  -- 2. Gate 3: `sig.version` check (`0x6000_a6d0`, 3 real steps)
  hVerPc       : stVer.mach.pc = pc64 0x6000_a6d0#32
  hVerSp       : stVer.mach.data.regs.get .sp = spVal
  hVerSig      : MemHasSigHeader stVer.mach.data.dmem (spVal + 48#32) hdr
  hVerSteps    : Boot0Steps env 3 stVer stAfterVer
  hVerPass     : pc32 stAfterVer = 0x6000_a6da#32
  -- 3. Gate 4: `function_codes` membership loop (`0x6000_a838`)
  nFc          : Nat
  fcVals       : Fin cfg.fcLen.toNat → BitVec 32
  hFcPc        : stFc.mach.pc = pc64 0x6000_a838#32
  hFcT0        : stFc.mach.data.regs.get .t0 = cfg.fcPtr
  hFcA1        : stFc.mach.data.regs.get .a1 = hdr.functionCode
  hFcA4        : stFc.mach.data.regs.get .a4 = BitVec.ofNat 32 (4 * cfg.fcLen.toNat)
  hFcVals      : ∀ j : Fin cfg.fcLen.toNat,
                   memLoadU32 stFc.mach.data.dmem
                     (cfg.fcPtr + BitVec.ofNat 32 (4 * j.val)) (fcVals j) ∧
                   memLoadU32 dmem0
                     (cfg.fcPtr + BitVec.ofNat 32 (4 * j.val)) (fcVals j)
  hFcSteps     : Boot0Steps env nFc stFc stAfterFc
  hFcFirstExit : ∀ m < nFc, ∀ sm, Boot0Steps env m stFc sm → pc32 sm ≠ 0x6000_a898#32
  hFcPass      : pc32 stAfterFc = 0x6000_a846#32
  -- 4. Gate 5a: key tag non-zero check (`0x6000_aa6e`, 13 real steps — proved from ROM bytes!)
  hTagPc       : stTag.mach.pc = pc64 0x6000_aa6e#32
  hTagS11      : stTag.mach.data.regs.get .s11 =
                   BOOT0_START + 0xbc#32 + BitVec.ofNat 32 (36 * k.val)
  hTagLayout   : Bao1xMmioMemLayout stTag.mach.data.dmem
  hTagSteps    : Boot0Steps env 13 stTag stAfterTag
  hTagPass     : pc32 stAfterTag = 0x6000_aa94#32
  -- 5. Gate 5b: 138-step 5× flushed dual-OWC check linked directly to `stRevChk1`/`stRevChk2`
  hRevPc       : stRev.mach.pc = pc64 0x6000_aa94#32
  hRevSp       : stRev.mach.data.regs.get .sp = spVal
  hRevS6       : stRev.mach.data.regs.get .s6 = BitVec.ofNat 32 OWC_BOOT0_REV_BASE
  hRevS10      : stRev.mach.data.regs.get .s10 = ONEWAY_START
  hRevK        : memLoadU32 stRev.mach.data.dmem (spVal + 400#32) (BitVec.ofNat 32 k.val)
  hRevSlotSep  : stRev.mach.data.dmem =⋆ Eq (bRevSlot.At (spVal + 404#32)) ⋆ Rrev
  hRevSlotLen  : bRevSlot.length = 4
  hRevPri      : memLoadU32 stRev.mach.data.dmem (owcAddr (OWC_BOOT0_REV_BASE + k.val)) vPri ∧
                 memLoadU32 dmem0 (owcAddr (OWC_BOOT0_REV_BASE + k.val)) vPri
  hRevDup      : memLoadU32 stRev.mach.data.dmem (owcAddr (OWC_BOOT0_REV_DUPE_BASE + k.val)) vDup ∧
                 memLoadU32 dmem0 (owcAddr (OWC_BOOT0_REV_DUPE_BASE + k.val)) vDup
  hRevSteps    : Boot0Steps env 138 stRev stAfterRev
  hRevChk1Pc   : stRevChk1.mach.pc = pc64 0x6000_ac2a#32
  hRevChk1Sp   : stRevChk1.mach.data.regs.get .sp = spVal
  hRevChk1Pres : Mem.loadInt stRevChk1.mach.data.dmem (spVal + 404#32) 4 =
                   Mem.loadInt stAfterRev.mach.data.dmem (spVal + 404#32) 4
  hRevChk1Stp  : Boot0Steps env 2 stRevChk1 stAfterRev1
  hRevChk1Pass : pc32 stAfterRev1 = 0x6000_ac30#32
  hRevChk2Pc   : stRevChk2.mach.pc = pc64 0x6000_ace6#32
  hRevChk2Pres : stRevChk2.mach.data.regs.get .s0 = stAfterRev.mach.data.regs.get .s0
  hRevChk2Stp  : Boot0Steps env 1 stRevChk2 stAfterRev2
  hRevChk2Pass : pc32 stAfterRev2 = 0x6000_ad4e#32
  -- 6. Gate 5c: `VerifyingKey::from_bytes` (`0x6001_1232`) + discriminant check (`0x6000_ae36`)
  nFrom        : Nat
  hFromFrame   : ValidLeafCallFrame stFromCall 0x6000_ad70#32 LEAF_STACK_BYTES
  hFromSp      : stFromCall.mach.data.regs.get .sp = spVal
  hFromNorm    : NormalReturnSteps env nFrom PC_VERIFYING_KEY_NEW 0x6000_ad70#32
                   stFromCall stFromRet
  hFromA0      : stFromCall.mach.data.regs.get .a0 = spVal + 1040#32
  hFromA1      : stFromCall.mach.data.regs.get .a1 = spVal + 1320#32
  hFromPk      : memLoadPk32 stFromCall.mach.data.dmem (spVal + 1320#32) (bao1xBoot0Pubkeys k).pk
  hFromDisc    : memLoadU32 stFromRet.mach.data.dmem (spVal + 1040#32) disc
  hFromPoint   : disc ≠ 0#32 →
                   ∃ A : ExtPoint,
                     edPointDecode (bv256ToLEBytes (bao1xBoot0Pubkeys k).pk) = some A ∧
                     MemHasExtPoint160 stFromRet.mach.data.dmem (spVal + 1040#32 + 4#32) A
  hVkChkPc     : stVkChk.mach.pc = pc64 0x6000_ae36#32
  hVkChkS4     : stVkChk.mach.data.regs.get .s4 = disc
  hVkChkStp    : Boot0Steps env 1 stVkChk stAfterVk
  hVkChkPass   : pc32 stAfterVk = 0x6000_ae3a#32
  -- 7. Gate 5d: `signed_len` bounds check (`0x6000_afca`, 3 real steps)
  hLenPc       : stLen.mach.pc = pc64 0x6000_afca#32
  hLenSp       : stLen.mach.data.regs.get .sp = spVal
  hLenMax      : memLoadU32 stLen.mach.data.dmem
                   (spVal + 32#32) (ONEWAY_START - 132#32 - cfg.imgBase)
  hLenVal      : memLoadU32 stLen.mach.data.dmem (spVal + 36#32) hdr.signedLen
  hLenSteps    : Boot0Steps env 3 stLen stAfterLen
  hLenPass     : pc32 stAfterLen = 0x6000_afd2#32
  -- 8. Gate 5e: `aad_len` dispatch + FIDO2 `aad_len ≤ 60` gate + Ed25519 leaf call + landing
  nSig         : Nat
  hAadPc       : stAad.mach.pc = pc64 0x6000_b18e#32
  hAadSp       : stAad.mach.data.regs.get .sp = spVal
  hAadMem      : memLoadU32 stAad.mach.data.dmem (spVal + 116#32) hdr.aadLen
  hAadSteps    : Boot0Steps env 3 stAad stAfterAad
  hSigBranch   :
    (pc32 stAfterAad = 0x6000_b244#32 ∧
      (∃ nToCall, Boot0Steps env nToCall stAfterAad stSigCall) ∧
      (∃ payload : List UInt8,
        payload.length = hdr.signedLen.toNat ∧
        MemBytesAt dmem0 (cfg.imgBase + BitVec.ofNat 32 UNSIGNED_LEN) payload ∧
        Sha512HasherHolds stSigCall.mmioLog stSigCall.mach.data.dmem (spVal + 808#32) payload ∧
        CombohashPrehashedConsistent env nSig stSigCall stSigRet payload
          (ed25519phDom2 1 [] ++ (bv512ToLEBytes hdr.signature).take 32 ++
            bv256ToLEBytes (bao1xBoot0Pubkeys k).pk ++ sha512 payload)) ∧
      ValidLeafCallFrame stSigCall 0x6000_b66a#32 LEAF_STACK_BYTES ∧
      stSigCall.mach.data.regs.get .sp = spVal ∧
      NormalReturnSteps env nSig PC_VERIFY_PREHASHED 0x6000_b66a#32 stSigCall stSigRet ∧
      stSigCall.mach.data.regs.get .a0 = spVal + 408#32 ∧
      stSigCall.mach.data.regs.get .a1 = spVal + 808#32 ∧
      stSigCall.mach.data.regs.get .a2 = spVal + 744#32 ∧
      MemHasVerifyingKey stSigCall.mach.data.dmem (spVal + 408#32) (bao1xBoot0Pubkeys k).pk ∧
      memLoadSig64 stSigCall.mach.data.dmem (spVal + 744#32) hdr.signature ∧
      Boot0Steps env 1 stSigRet stSigBr ∧
      pc32 stSigBr = 0x6000_bbe0#32) ∨
    (pc32 stAfterAad = 0x6000_b1b4#32 ∧
      (∃ (nToMax nMaxToCall : Nat) (stAadMax stAfterAadMax : MmioState 32),
        Boot0Steps env nToMax stAfterAad stAadMax ∧
        stAadMax.mach.pc = pc64 0x6000_b4ce#32 ∧
        stAadMax.mach.data.regs.get .a2 = hdr.aadLen ∧
        Boot0Steps env 2 stAadMax stAfterAadMax ∧
        pc32 stAfterAadMax = 0x6000_b4d6#32 ∧
        Boot0Steps env nMaxToCall stAfterAadMax stSigCall) ∧
      (∃ payload aad : List UInt8,
        payload.length = hdr.signedLen.toNat ∧
        MemBytesAt dmem0 (cfg.imgBase + BitVec.ofNat 32 UNSIGNED_LEN) payload ∧
        aad.length = hdr.aadLen.toNat ∧
        MemBytesAt dmem0 (cfg.imgBase + 0x48#32) aad ∧
        MemBytesAt stSigCall.mach.data.dmem (stSigCall.mach.data.regs.get .a1)
          (aad ++ sha256Digest (sha512 payload)) ∧
        stSigCall.mach.data.regs.get .a2 =
          BitVec.ofNat 32 (aad ++ sha256Digest (sha512 payload)).length ∧
        CombohashStrictConsistent env nSig stSigCall stSigRet
          ((bv512ToLEBytes hdr.signature).take 32 ++
            bv256ToLEBytes (bao1xBoot0Pubkeys k).pk ++
            (aad ++ sha256Digest (sha512 payload)))) ∧
      ValidLeafCallFrame stSigCall 0x6000_b5c4#32 LEAF_STACK_BYTES ∧
      stSigCall.mach.data.regs.get .sp = spVal ∧
      DisjointFromStack (stSigCall.mach.data.regs.get .sp) LEAF_STACK_BYTES
        (stSigCall.mach.data.regs.get .a1) (stSigCall.mach.data.regs.get .a2).toNat ∧
      NormalReturnSteps env nSig PC_VERIFY_STRICT 0x6000_b5c4#32 stSigCall stSigRet ∧
      stSigCall.mach.data.regs.get .a0 = spVal + 408#32 ∧
      stSigCall.mach.data.regs.get .a3 = spVal + 744#32 ∧
      MemHasVerifyingKey stSigCall.mach.data.dmem (spVal + 408#32) (bao1xBoot0Pubkeys k).pk ∧
      memLoadSig64 stSigCall.mach.data.dmem (spVal + 744#32) hdr.signature ∧
      Boot0Steps env 1 stSigRet stSigBr ∧
      pc32 stSigBr = 0x6000_bb46#32)
  hAccPc       : stAcc.mach.pc = pc64 0x6000_bc44#32
  hAccS0       : stAcc.mach.data.regs.get .s0 = BitVec.ofNat 32 k.val
  hAccSteps    : Boot0Steps env 4 stAcc stAfterAcc
  hPostPc      : stPost.mach.pc = pc64 0x6000_b758#32
  hPostS5      : stPost.mach.data.regs.get .s5 = stAfterAcc.mach.data.regs.get .s5
  hPostSteps   : Boot0Steps env 1 stPost stAfterPost
  hPostPass    : pc32 stAfterPost = 0x6000_b794#32
  -- 9. Gate 6: verified jump-table ARB check (`0x6000_b82c`, 14 steps + `0x6000_b980`, 2 steps)
  hJtPc        : stJt.mach.pc = pc64 0x6000_b82c#32
  hJtSp        : stJt.mach.data.regs.get .sp = spVal
  hJtLayout    : Bao1xMmioMemLayout stJt.mach.data.dmem
  hJtFc        : memLoadU32 stJt.mach.data.dmem (spVal + 196#32) hdr.functionCode
  hJtSteps     : Boot0Steps env 14 stJt stAfterJt
  hArbPc       : stArb.mach.pc = pc64 0x6000_b980#32
  hArbSp       : stArb.mach.data.regs.get .sp = spVal
  hArbS5       : stArb.mach.data.regs.get .s5 = arbVal
  hArbSig      : MemHasSigHeader stArb.mach.data.dmem (spVal + 48#32) hdr
  hArbSteps    : Boot0Steps env 2 stArb stAfterArb
  hArbPass     : pc32 stAfterArb = 0x6000_b9f2#32
  -- 10. Gate 7: final `Ok (k, ~~~k, tag, imgBase ^^^ tag)` sret packaging (`0x6000_bae4`)
  hPackPc      : stPack.mach.pc = pc64 0x6000_bae4#32
  hPackLayout  : Bao1xMmioMemLayout stPack.mach.data.dmem
  hPackSp      : stPack.mach.data.regs.get .sp = spVal
  hPackS2      : stPack.mach.data.regs.get .s2 = sretPtr
  hPackS4      : stPack.mach.data.regs.get .s4 = BitVec.ofNat 32 k.val
  hPackS6      : stPack.mach.data.regs.get .s6 = stAfterAcc.mach.data.regs.get .s6
  hPackS11     : stPack.mach.data.regs.get .s11 = cfg.imgBase
  hPackPkBase  : memLoadU32 stPack.mach.data.dmem (spVal + 24#32) (BOOT0_START + 0xbc#32)
  hPackSep     : stPack.mach.data.dmem =⋆
                   Eq (b0.At sretPtr) ⋆ (Eq (b1.At (sretPtr + 4#32)) ⋆
                   (Eq (b2.At (sretPtr + 8#32)) ⋆ (Eq (b3.At (sretPtr + 12#32)) ⋆
                   (Eq (b4.At (sretPtr + 16#32)) ⋆ Rpack))))
  hPackLens    : b0.length = 4 ∧ b1.length = 4 ∧ b2.length = 4 ∧ b3.length = 4 ∧ b4.length = 4
  hPackSteps   : Boot0Steps env 19 stPack stAfterPack
  hRetDmem     : stRet.mach.data.dmem = stAfterPack.mach.data.dmem

/-- **Trace-Specific Zero-Axiom Cryptographic Leaf Contract (`SigCheckRunContract`):**
Bound directly to ONE concrete `ValidateImageRun`'s `(stFromCall, stFromRet)` and
`(stSigCall, stSigRet)` states — ZERO universal `∀ stCall stRet` quantifiers over mutated states
on a write-blind fixed `MmioEnv`!
1. `fromBytes_ok`: normal return of `PC_VERIFYING_KEY_NEW` (`0x6001_1232`, `Option<EdwardsPoint>`
   `164`-byte sret buffer at `spVal + 1040` disjoint from stack: `4`-byte `disc` at `+0` +
   `160`-byte `EdwardsPoint` at `+4`) with `disc ≠ 0#32` establishes BOTH `oracle.validPubkey pk`
   AND `∃ A, edPointDecode (bv256ToLEBytes pk) = some A ∧ MemHasExtPoint160 dmem (outPtr + 4) A`.
2. `sigVerify_ok`: normal return of `verify_prehashed` (`aadLen = 0`, 192-byte
   `MemHasVerifyingKey` at `spVal + 408`, prefix-faithful `Sha512HasherHolds stSigCall.mmioLog`,
   two-stage `CombohashPrehashedConsistent`) or `verify_strict` (`0 < aadLen ≤ 60`, 192-byte
   `MemHasVerifyingKey`, `aad ++ sha256(sha512)`, `CombohashStrictConsistent`) with `a0 = 0#32`
   establishes `oracle.sigAccepted pk sig cfg.imgBase hdr.signedLen hdr.aadLen dmem0`. -/
structure SigCheckRunContract (env : MmioEnv 32) (oracle : SigCheckOracle)
    {cfg : Boot0SecConfig} {hdr : SigBlockHeader} {spVal sretPtr retPc : BitVec 32}
    {dmem0 : Mem 32} {st0 stRet : MmioState 32}
    (hRun : ValidateImageRun env cfg hdr spVal sretPtr retPc dmem0 st0 stRet) : Prop where
  fromBytes_ok :
    ValidLeafCallFrame hRun.stFromCall 0x6000_ad70#32 LEAF_STACK_BYTES →
    DisjointFromStack (hRun.stFromCall.mach.data.regs.get .sp) LEAF_STACK_BYTES
      (spVal + 1040#32) 164 →
    DisjointFromStack (hRun.stFromCall.mach.data.regs.get .sp) LEAF_STACK_BYTES
      (spVal + 1320#32) 32 →
    NormalReturnSteps env hRun.nFrom PC_VERIFYING_KEY_NEW 0x6000_ad70#32
      hRun.stFromCall hRun.stFromRet →
    hRun.stFromCall.mach.data.regs.get .a0 = spVal + 1040#32 →
    hRun.stFromCall.mach.data.regs.get .a1 = spVal + 1320#32 →
    memLoadPk32 hRun.stFromCall.mach.data.dmem (spVal + 1320#32) (bao1xBoot0Pubkeys hRun.k).pk →
    memLoadU32 hRun.stFromRet.mach.data.dmem (spVal + 1040#32) hRun.disc →
    hRun.disc ≠ 0#32 →
    oracle.validPubkey (bao1xBoot0Pubkeys hRun.k).pk ∧
    ∃ A : ExtPoint,
      edPointDecode (bv256ToLEBytes (bao1xBoot0Pubkeys hRun.k).pk) = some A ∧
      MemHasExtPoint160 hRun.stFromRet.mach.data.dmem (spVal + 1040#32 + 4#32) A
  sigVerify_ok :
    hdr.signedLen.toNat ≤ (ONEWAY_START - 132#32 - cfg.imgBase).toNat →
    hRun.stSigRet.mach.data.regs.get .a0 = 0#32 →
    ((hdr.aadLen = 0#32 ∧
      ∃ payload : List UInt8,
        payload.length = hdr.signedLen.toNat ∧
        MemBytesAt dmem0 (cfg.imgBase + BitVec.ofNat 32 UNSIGNED_LEN) payload ∧
        Sha512HasherHolds hRun.stSigCall.mmioLog hRun.stSigCall.mach.data.dmem
          (spVal + 808#32) payload ∧
        ValidLeafCallFrame hRun.stSigCall 0x6000_b66a#32 LEAF_STACK_BYTES ∧
        DisjointFromStack (hRun.stSigCall.mach.data.regs.get .sp) LEAF_STACK_BYTES
          (spVal + 408#32) 192 ∧
        DisjointFromStack (hRun.stSigCall.mach.data.regs.get .sp) LEAF_STACK_BYTES
          (spVal + 808#32) 168 ∧
        DisjointFromStack (hRun.stSigCall.mach.data.regs.get .sp) LEAF_STACK_BYTES
          (spVal + 744#32) 64 ∧
        NormalReturnSteps env hRun.nSig PC_VERIFY_PREHASHED 0x6000_b66a#32
          hRun.stSigCall hRun.stSigRet ∧
        hRun.stSigCall.mach.data.regs.get .a0 = spVal + 408#32 ∧
        hRun.stSigCall.mach.data.regs.get .a1 = spVal + 808#32 ∧
        hRun.stSigCall.mach.data.regs.get .a2 = spVal + 744#32 ∧
        MemHasVerifyingKey hRun.stSigCall.mach.data.dmem
          (spVal + 408#32) (bao1xBoot0Pubkeys hRun.k).pk ∧
        memLoadSig64 hRun.stSigCall.mach.data.dmem (spVal + 744#32) hdr.signature ∧
        CombohashPrehashedConsistent env hRun.nSig hRun.stSigCall hRun.stSigRet payload
          (ed25519phDom2 1 [] ++ (bv512ToLEBytes hdr.signature).take 32 ++
            bv256ToLEBytes (bao1xBoot0Pubkeys hRun.k).pk ++ sha512 payload)) ∨
     (hdr.aadLen ≠ 0#32 ∧
      hdr.aadLen.toNat ≤ 60 ∧
      ∃ payload aad : List UInt8,
        payload.length = hdr.signedLen.toNat ∧
        MemBytesAt dmem0 (cfg.imgBase + BitVec.ofNat 32 UNSIGNED_LEN) payload ∧
        aad.length = hdr.aadLen.toNat ∧
        MemBytesAt dmem0 (cfg.imgBase + 0x48#32) aad ∧
        let msg := aad ++ sha256Digest (sha512 payload)
        MemBytesAt hRun.stSigCall.mach.data.dmem (hRun.stSigCall.mach.data.regs.get .a1) msg ∧
        hRun.stSigCall.mach.data.regs.get .a2 = BitVec.ofNat 32 msg.length ∧
        ValidLeafCallFrame hRun.stSigCall 0x6000_b5c4#32 LEAF_STACK_BYTES ∧
        DisjointFromStack (hRun.stSigCall.mach.data.regs.get .sp) LEAF_STACK_BYTES
          (spVal + 408#32) 192 ∧
        DisjointFromStack (hRun.stSigCall.mach.data.regs.get .sp) LEAF_STACK_BYTES
          (hRun.stSigCall.mach.data.regs.get .a1)
          (hRun.stSigCall.mach.data.regs.get .a2).toNat ∧
        DisjointFromStack (hRun.stSigCall.mach.data.regs.get .sp) LEAF_STACK_BYTES
          (spVal + 744#32) 64 ∧
        NormalReturnSteps env hRun.nSig PC_VERIFY_STRICT 0x6000_b5c4#32
          hRun.stSigCall hRun.stSigRet ∧
        hRun.stSigCall.mach.data.regs.get .a0 = spVal + 408#32 ∧
        hRun.stSigCall.mach.data.regs.get .a3 = spVal + 744#32 ∧
        MemHasVerifyingKey hRun.stSigCall.mach.data.dmem
          (spVal + 408#32) (bao1xBoot0Pubkeys hRun.k).pk ∧
        memLoadSig64 hRun.stSigCall.mach.data.dmem (spVal + 744#32) hdr.signature ∧
        CombohashStrictConsistent env hRun.nSig hRun.stSigCall hRun.stSigRet
          ((bv512ToLEBytes hdr.signature).take 32 ++
            bv256ToLEBytes (bao1xBoot0Pubkeys hRun.k).pk ++ msg))) →
    oracle.sigAccepted (bao1xBoot0Pubkeys hRun.k).pk hdr.signature
      cfg.imgBase hdr.signedLen hdr.aadLen dmem0

end -- public section (specs)

public section

private theorem disjointFromStack_add_above {sp sp0 off : BitVec 32} {stackBytes len : Nat}
    (hSp : sp = sp0) (hSpHi : sp.toNat ≤ SRAM_TOP.toNat) (hOff : off.toNat < 2048) :
    DisjointFromStack sp stackBytes (sp0 + off) len := by
  subst hSp
  refine Or.inr ?_
  have hTop : SRAM_TOP.toNat = 0x6120_0000 := by decide
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  omega

/-- Exact byte length (`168`) of `sha512HasherStateBytesWithPad payload pad1 pad2`. -/
private theorem sha512HasherStateBytesWithPad_length (payload pad1 pad2 : List UInt8)
    (hp1 : pad1.length = 4) (hp2 : pad2.length = 7) :
    (sha512HasherStateBytesWithPad payload pad1 pad2).length = 168 := by
  unfold sha512HasherStateBytesWithPad
  dsimp only
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
    List.length_range, List.length_replicate, List.length_drop, hp1, hp2]
  omega

/-- Exact byte length (`168`) of `sha512HasherStateBytes payload` for every `payload`. -/
private theorem sha512HasherStateBytes_length (payload : List UInt8) :
    (sha512HasherStateBytes payload).length = 168 :=
  sha512HasherStateBytesWithPad_length payload (List.replicate 4 0) (List.replicate 7 0)
    List.length_replicate List.length_replicate

private theorem memBytesAt_At_self (bs : List UInt8) (base : BitVec 32)
    (hLen : bs.length ≤ 2 ^ 32) : MemBytesAt (bs.At base) base bs := by
  intro i hi
  rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def]
  simp only [List.range_one, List.map_cons, List.map_nil, BitVec.add_zero, List.mapM_cons,
    id_eq, List.mapM_nil, Option.pure_def, Option.bind_eq_bind]
  have hGet : (bs.At base).get? (base + BitVec.ofNat 32 i) = some bs[i] := by
    rw [get?_At_idx bs base i (by omega) hLen, List.getElem?_eq_getElem hi]
  rw [hGet]
  simp only [Option.bind_some, Option.map_some, Option.some.injEq]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  simp only [Int.ofBytes, List.foldr_cons, List.foldr_nil]
  omega

private theorem sha512HasherStateBytesWithPad_getD_28 (payload pad1 pad2 : List UInt8)
    (hp1 : pad1.length = 4) :
    (sha512HasherStateBytesWithPad payload pad1 pad2).getD 28 0 = pad1.getD 0 0 := by
  unfold sha512HasherStateBytesWithPad
  dsimp only
  let u32LE (w : BitVec 32) : List UInt8 :=
    [ UInt8.ofBitVec (w.setWidth 8), UInt8.ofBitVec ((w >>> 8).setWidth 8),
      UInt8.ofBitVec ((w >>> 16).setWidth 8), UInt8.ofBitVec ((w >>> 24).setWidth 8) ]
  let u128LE (n : Nat) : List UInt8 :=
    (List.range 16).map fun i => UInt8.ofNat ((n >>> (8 * i)) % 256)
  let pfx := u32LE (HW_SEG_LKEY_MEM + 0x600#32) ++ u32LE 16#32 ++
    u128LE (payload.length / 128) ++ u32LE HW_COMBOHASH_BASE
  have hPfx : pfx.length = 28 := by simp [pfx, u32LE, u128LE]
  change (pfx ++ pad1 ++ payload.drop (128 * (payload.length / 128)) ++
    List.replicate (128 - payload.length % 128) 0 ++ [UInt8.ofNat (payload.length % 128)] ++
    pad2).getD 28 0 = pad1.getD 0 0
  simp only [List.append_assoc, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by omega), hPfx, Nat.sub_self,
    List.getElem?_append_left (by omega)]

private theorem hasOrderedMmio_reverse_self :
    ∀ evs : List (MmioEvent 32), HasOrderedMmio evs.reverse evs
  | [] => trivial
  | [e] => by simp [HasOrderedMmio]
  | e :: e' :: rest =>
    ⟨(e' :: rest).reverse, [], by simp [List.reverse_cons],
      hasOrderedMmio_reverse_self (e' :: rest)⟩

/-- **Zero-Hypothesis Non-Vacuity of Prefix-Faithful `Sha512HasherHolds`
(`sha512HasherHolds_nonvacuous`):**
For EVERY `hasherPtr` with `hasherPtr.toNat + 168 ≤ 2 ^ 32` and EVERY `payload : List UInt8`,
there exist concrete `(log, dmem)` satisfying `Sha512HasherHolds log dmem hasherPtr payload`. -/
theorem sha512HasherHolds_nonvacuous (hasherPtr : BitVec 32) (payload : List UInt8)
    (_hNoWrap : hasherPtr.toNat + 168 ≤ 2 ^ 32) :
    ∃ (log : List (MmioEvent 32)) (dmem : Mem 32),
      Sha512HasherHolds log dmem hasherPtr payload := by
  let bs := sha512HasherStateBytes payload
  have hLen : bs.length = 168 := sha512HasherStateBytes_length payload
  refine ⟨(MmioEvent.write (HW_COMBOHASH_BASE + 0x14#32) 4#32 32 ::
      combohashPrefixWrites (payload.take (128 * (payload.length / 128)))).reverse,
    bs.At hasherPtr,
    ⟨List.replicate 4 0, List.replicate 7 0, List.length_replicate, List.length_replicate,
      memBytesAt_At_self bs hasherPtr (by omega)⟩,
    hasOrderedMmio_reverse_self _⟩

/-- **Non-Zero Struct-Padding Non-Vacuity Regression Lemma
(`sha512HasherHolds_nonzero_pad_nonvacuous`):**
Witnesses `Sha512HasherHolds` directly on the exact non-zero padding bytes left on stack by prior
`early_init` / `Coreuser::set` frames in a real POR boot of `v0.10.0` `bao1x-boot0.img`
(`pad1 = [0x02, 0, 0, 0]` at `28..31`, `pad2 = [0xf6, 0x1f, 0x61, 0, 0, 0, 0]` at `161..167`),
proving both that `Sha512HasherHolds` accepts it and that strict zero-padded
`sha512HasherStateBytes payload` rejects it at byte `28`. -/
theorem sha512HasherHolds_nonzero_pad_nonvacuous (hasherPtr : BitVec 32)
    (payload : List UInt8) (_hNoWrap : hasherPtr.toNat + 168 ≤ 2 ^ 32) :
    let pad1 : List UInt8 := [0x02, 0, 0, 0]
    let pad2 : List UInt8 := [0xf6, 0x1f, 0x61, 0, 0, 0, 0]
    let bs := sha512HasherStateBytesWithPad payload pad1 pad2
    ∃ (log : List (MmioEvent 32)),
      Sha512HasherHolds log (bs.At hasherPtr) hasherPtr payload ∧
      MemBytesAt (bs.At hasherPtr) hasherPtr bs ∧
      ¬ MemBytesAt (bs.At hasherPtr) hasherPtr (sha512HasherStateBytes payload) := by
  intro pad1 pad2 bs
  have hp1 : pad1.length = 4 := rfl
  have hp2 : pad2.length = 7 := rfl
  have hLen : bs.length = 168 := sha512HasherStateBytesWithPad_length payload pad1 pad2 hp1 hp2
  have hMemBs : MemBytesAt (bs.At hasherPtr) hasherPtr bs :=
    memBytesAt_At_self bs hasherPtr (by omega)
  refine ⟨(MmioEvent.write (HW_COMBOHASH_BASE + 0x14#32) 4#32 32 ::
      combohashPrefixWrites (payload.take (128 * (payload.length / 128)))).reverse,
    ⟨⟨pad1, pad2, hp1, hp2, hMemBs⟩, hasOrderedMmio_reverse_self _⟩, hMemBs, ?_⟩
  intro hZero
  have h1 := hMemBs 28 (by omega)
  have h2 := hZero 28 (by rw [sha512HasherStateBytes_length payload]; omega)
  have hEq : ((bs.getD 28 0).toNat : Int) =
      (((sha512HasherStateBytes payload).getD 28 0).toNat : Int) :=
    Option.some.inj (h1.symm.trans h2)
  have hBs28 : bs.getD 28 0 = 0x02 :=
    sha512HasherStateBytesWithPad_getD_28 payload pad1 pad2 hp1
  have hZ28 : (sha512HasherStateBytes payload).getD 28 0 = 0 :=
    sha512HasherStateBytesWithPad_getD_28 payload (List.replicate 4 0) (List.replicate 7 0)
      List.length_replicate
  rw [hBs28, hZ28] at hEq
  exact absurd hEq (by decide)

/-- Regression guard: an empty MMIO log never satisfies `Sha512HasherHolds`, even for
`< 128`-byte payloads, because `Sha512HasherHolds` anchors `COMBOHASH.SFR_OPT2 := 4`
(`CR_OPT_IFSTART`). -/
private theorem sha512HasherHolds_not_empty_log (dmem : Mem 32)
    (hasherPtr : BitVec 32) (payload : List UInt8) :
    ¬ Sha512HasherHolds [] dmem hasherPtr payload := by
  intro ⟨_, hOrd⟩
  cases hW : combohashPrefixWrites (payload.take (128 * (payload.length / 128))) with
  | nil =>
    rw [hW] at hOrd
    exact List.not_mem_nil hOrd
  | cons e es =>
    rw [hW] at hOrd
    obtain ⟨pfx, sfx, hEq, _⟩ := hOrd
    have hLen := congrArg List.length hEq
    simp only [List.length_nil, List.length_append, List.length_cons] at hLen
    omega

private theorem combohashPrefixWrites_head?_128 (b0 : UInt8) :
    (combohashPrefixWrites (b0 :: List.replicate 127 0)).head? =
      some (MmioEvent.write (HW_SEG_LKEY_MEM + 0x400#32) (BitVec.ofNat 32 b0.toNat) 32) := by
  have hLen : (b0 :: List.replicate 127 (0 : UInt8)).length / 128 = 1 := by
    simp [List.length_cons]
  have hTake : (b0 :: List.replicate 127 (0 : UInt8)).take 128 =
      b0 :: List.replicate 127 0 := by
    apply List.take_of_length_le
    simp only [List.length_cons, List.length_replicate]; omega
  unfold combohashPrefixWrites
  rw [hLen]
  simp only [combohashPrefixWritesAux, hLen, show (1 : Nat) ≠ 0 by decide, ↓reduceIte,
    show min 1 4 = 1 by decide, show 128 * 1 = 128 by decide, hTake,
    combohashSha512ChunkWrites, show 32 * 1 = 32 by decide]
  rw [show List.range 32 = 0 :: (List.range 31).map Nat.succ from
    List.range_succ_eq_map (n := 31)]
  simp only [List.map_cons, List.cons_append, List.head?_cons, Nat.mul_zero,
    show BitVec.ofNat 32 0 = 0#32 by rfl, BitVec.add_zero]
  apply congrArg (fun v => some (MmioEvent.write (HW_SEG_LKEY_MEM + 0x400#32) v 32))
  unfold bytesU32LEAt
  have h0 : (b0 :: List.replicate 127 (0 : UInt8)).getD 0 0 = b0 := rfl
  have h1 : (b0 :: List.replicate 127 (0 : UInt8)).getD 1 0 = 0 := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_replicate]
    decide
  have h2 : (b0 :: List.replicate 127 (0 : UInt8)).getD 2 0 = 0 := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_replicate]
    decide
  have h3 : (b0 :: List.replicate 127 (0 : UInt8)).getD 3 0 = 0 := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_replicate]
    decide
  rw [h0, h1, h2, h3]
  simp only [UInt8.toNat_zero, Nat.zero_shiftLeft, Nat.add_zero]

private theorem hasOrderedMmio_append_left {log1 log2 evs : List (MmioEvent 32)}
    (h : HasOrderedMmio log2 evs) : HasOrderedMmio (log1 ++ log2) evs := by
  induction evs generalizing log2 with
  | nil => trivial
  | cons e rest ih =>
    cases rest with
    | nil =>
      change e ∈ log1 ++ log2
      exact List.mem_append_right log1 h
    | cons e' rest' =>
      obtain ⟨pre, suf, hEq, hTail⟩ := h
      exact ⟨log1 ++ pre, suf, by rw [hEq, List.append_assoc], ih hTail⟩

private theorem hasOrderedMmio_append_right {log1 log2 evs : List (MmioEvent 32)}
    (h : HasOrderedMmio log1 evs) : HasOrderedMmio (log1 ++ log2) evs := by
  induction evs generalizing log1 with
  | nil => trivial
  | cons e rest ih =>
    cases rest with
    | nil =>
      change e ∈ log1 ++ log2
      exact List.mem_append_left log2 h
    | cons e' rest' =>
      obtain ⟨pre, suf, hEq, hTail⟩ := h
      exact ⟨pre, suf ++ log2, by rw [hEq, List.append_assoc, List.cons_append], hTail⟩

private theorem combohashSha512ChunkWrites_no_read (chunk : List UInt8) (nBlocks : Nat)
    (a v : BitVec 32) :
    MmioEvent.read a v 32 ∉ combohashSha512ChunkWrites chunk nBlocks := by
  unfold combohashSha512ChunkWrites
  simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false, not_or]
  refine ⟨?_, by simp, by simp, by simp⟩
  rintro ⟨_, _, h⟩; cases h

private theorem combohashBlockStreamWritesAux_no_read :
    ∀ (n : Nat) (bs : List UInt8) (a v : BitVec 32),
      MmioEvent.read a v 32 ∉ combohashBlockStreamWritesAux n bs
  | 0, _, _, _ => by simp [combohashBlockStreamWritesAux]
  | n + 1, bs, a, v => by
    simp only [combohashBlockStreamWritesAux, List.mem_append, not_or]
    exact ⟨combohashSha512ChunkWrites_no_read _ _ _ _,
      combohashBlockStreamWritesAux_no_read n _ a v⟩

/-- Zero-hypothesis non-vacuity of `CombohashDigestSegment`: for EVERY `writtenBlocks` and
`digestMsg`, there exists a concrete MMIO segment `seg` satisfying `CombohashDigestSegment`. -/
private theorem combohashDigestSegment_nonvacuous (writtenBlocks digestMsg : List UInt8) :
    ∃ seg : List (MmioEvent 32), CombohashDigestSegment seg writtenBlocks digestMsg := by
  let rdEvs := combohashDigestReadEvents (sha512 digestMsg)
  let wrEvs := combohashBlockStreamWrites writtenBlocks
  refine ⟨rdEvs.reverse ++ wrEvs.reverse,
    hasOrderedMmio_append_left (hasOrderedMmio_reverse_self wrEvs),
    hasOrderedMmio_append_right (hasOrderedMmio_reverse_self rdEvs), ?_⟩
  intro j v hMem
  simp only [List.mem_append, List.mem_reverse] at hMem
  rcases hMem with hRd | hWr
  · unfold rdEvs combohashDigestReadEvents at hRd
    simp only [List.mem_flatten, List.mem_map, List.mem_range] at hRd
    obtain ⟨_, ⟨w, hw, rfl⟩, hPair⟩ := hRd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hPair
    rcases hPair with hHi | hLo
    · have hAddr := (MmioEvent.read.inj hHi).1
      have hVal := (MmioEvent.read.inj hHi).2.1
      have hIdx : 4 * j.val = 8 * w + 4 := by
        have hN := congrArg BitVec.toNat hAddr
        have hBase : (HW_SEG_LKEY_MEM + 0x600#32).toNat = 0x4002_0600 := by decide
        have hj := j.isLt
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hBase] at hN
        omega
      rw [hVal, hIdx]
    · have hAddr := (MmioEvent.read.inj hLo).1
      have hVal := (MmioEvent.read.inj hLo).2.1
      have hIdx : 4 * j.val = 8 * w := by
        have hN := congrArg BitVec.toNat hAddr
        have hBase : (HW_SEG_LKEY_MEM + 0x600#32).toNat = 0x4002_0600 := by decide
        have hj := j.isLt
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hBase] at hN
        omega
      rw [hVal, hIdx]
  · exact absurd hWr (combohashBlockStreamWritesAux_no_read _ _ _ _)

/-- Zero-hypothesis non-vacuity of ascending-order `CombohashDigestSegmentAsc`. -/
private theorem combohashDigestSegmentAsc_nonvacuous (writtenBlocks digestMsg : List UInt8) :
    ∃ seg : List (MmioEvent 32), CombohashDigestSegmentAsc seg writtenBlocks digestMsg := by
  let rdEvs := combohashDigestReadEventsAsc (sha512 digestMsg)
  let wrEvs := combohashBlockStreamWrites writtenBlocks
  refine ⟨rdEvs.reverse ++ wrEvs.reverse,
    hasOrderedMmio_append_left (hasOrderedMmio_reverse_self wrEvs),
    hasOrderedMmio_append_right (hasOrderedMmio_reverse_self rdEvs), ?_⟩
  intro j v hMem
  simp only [List.mem_append, List.mem_reverse] at hMem
  rcases hMem with hRd | hWr
  · unfold rdEvs combohashDigestReadEventsAsc at hRd
    simp only [List.mem_map, List.mem_range] at hRd
    obtain ⟨k, hk, hEq⟩ := hRd
    have hAddr := (MmioEvent.read.inj hEq).1
    have hVal := (MmioEvent.read.inj hEq).2.1
    have hIdx : 4 * j.val = 4 * k := by
      have hN := congrArg BitVec.toNat hAddr
      have hBase : (HW_SEG_LKEY_MEM + 0x600#32).toNat = 0x4002_0600 := by decide
      have hj := j.isLt
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hBase] at hN
      omega
    rw [← hVal, hIdx]
  · exact absurd hWr (combohashBlockStreamWritesAux_no_read _ _ _ _)

/-- **Zero-Hypothesis Prefix-Faithful `Sha512HasherHolds` Non-Vacuity & Prefix Sensitivity
(`sha512HasherHolds_nonvacuous_prefix`, `<= std3`):**
1. Concrete `(log, dmem)` inhabitation of `Sha512HasherHolds` for BOTH `< 128`-byte (`[]`) and
   `≥ 128`-byte (`List.replicate 128 0x61`) payloads,
2. Explicit prefix sensitivity: flipping byte 0 of a 128-byte payload (`0x61` vs `0x62`)
   produces strictly distinct `combohashPrefixWrites` (ruling out prefix-blind collisions), AND
3. Concrete inhabitation of `CombohashDigestSegment` on `sha512Pad []` / `[]`. -/
theorem sha512HasherHolds_nonvacuous_prefix :
    (∃ (log : List (MmioEvent 32)) (dmem : Mem 32),
      Sha512HasherHolds log dmem 0x611f_0000#32 []) ∧
    (∃ (log : List (MmioEvent 32)) (dmem : Mem 32),
      Sha512HasherHolds log dmem 0x611f_0000#32 (List.replicate 128 0x61)) ∧
    combohashPrefixWrites (0x61 :: List.replicate 127 0) ≠
      combohashPrefixWrites (0x62 :: List.replicate 127 0) ∧
    (∃ seg : List (MmioEvent 32), CombohashDigestSegment seg (sha512Pad []) []) := by
  refine ⟨sha512HasherHolds_nonvacuous 0x611f_0000#32 [] (by decide),
    sha512HasherHolds_nonvacuous 0x611f_0000#32 (List.replicate 128 0x61) (by decide), ?_,
    combohashDigestSegment_nonvacuous (sha512Pad []) []⟩
  intro hEq
  have hH := congrArg List.head? hEq
  rw [combohashPrefixWrites_head?_128 0x61, combohashPrefixWrites_head?_128 0x62] at hH
  have hV := (MmioEvent.write.inj (Option.some.inj hH)).2.1
  exact absurd hV (by decide)

/-- **Zero-Hypothesis Non-Vacuity of `SigCheckRunContract`
(`sigCheckCallContract_nonvacuous_acceptAll`):**
Proves unconditionally that `SigCheckRunContract env acceptAllSigOracle hRun` holds for every
`ValidateImageRun`. (For real non-trivial RFC 8032 non-vacuity see
`rfc8032_strict_sig_nonvacuous` and `memHasVerifyingKey_nonvacuous_boot0_pubkeys`.) -/
theorem sigCheckCallContract_nonvacuous_acceptAll (env : MmioEnv 32)
    {cfg : Boot0SecConfig} {hdr : SigBlockHeader} {spVal sretPtr retPc : BitVec 32}
    {dmem0 : Mem 32} {st0 stRet : MmioState 32}
    (hRun : ValidateImageRun env cfg hdr spVal sretPtr retPc dmem0 st0 stRet) :
    SigCheckRunContract env acceptAllSigOracle hRun :=
  { fromBytes_ok := fun _ _ _ _ _ _ _ _ hDiscNz => ⟨trivial, hRun.hFromPoint hDiscNz⟩
    sigVerify_ok := by intros; trivial }

/-- **Conditional Phase-2B RFC 8032 Modular Composition Constructor
(`sigCheckCallContract_mk_rfc8032`):**
Given a concrete `ValidateImageRun` `hRun` and the 3 hardware-faithful Phase-2B RFC 8032 leaf
obligations (164-byte `Option<EdwardsPoint>` sret at `PC_VERIFYING_KEY_NEW`, full 192-byte
`MemHasVerifyingKey` at `PC_VERIFY_PREHASHED`/`PC_VERIFY_STRICT`, `NormalReturnSteps`,
prefix-faithful `Sha512HasherHolds`, and `CombohashPrehashedConsistent` /
`CombohashStrictConsistent`), assembles `SigCheckRunContract env oracle hRun` for any RFC 8032
oracle (`rfc8032Ed25519phOracle` or `rfc8032Ed25519phStrictOracle`). -/
theorem sigCheckCallContract_mk_rfc8032 {env : MmioEnv 32}
    {cfg : Boot0SecConfig} {hdr : SigBlockHeader} {spVal sretPtr retPc : BitVec 32}
    {dmem0 : Mem 32} {st0 stRet : MmioState 32}
    (hRun : ValidateImageRun env cfg hdr spVal sretPtr retPc dmem0 st0 stRet)
    (validPk : BitVec 256 → Prop)
    (verifyPh : BitVec 256 → BitVec 512 → List UInt8 → Prop)
    (verifySt : BitVec 256 → BitVec 512 → List UInt8 → Prop)
    (hFrom :
      ValidLeafCallFrame hRun.stFromCall 0x6000_ad70#32 LEAF_STACK_BYTES →
      DisjointFromStack (hRun.stFromCall.mach.data.regs.get .sp) LEAF_STACK_BYTES
        (spVal + 1040#32) 164 →
      DisjointFromStack (hRun.stFromCall.mach.data.regs.get .sp) LEAF_STACK_BYTES
        (spVal + 1320#32) 32 →
      NormalReturnSteps env hRun.nFrom PC_VERIFYING_KEY_NEW 0x6000_ad70#32
        hRun.stFromCall hRun.stFromRet →
      hRun.stFromCall.mach.data.regs.get .a0 = spVal + 1040#32 →
      hRun.stFromCall.mach.data.regs.get .a1 = spVal + 1320#32 →
      memLoadPk32 hRun.stFromCall.mach.data.dmem (spVal + 1320#32) (bao1xBoot0Pubkeys hRun.k).pk →
      memLoadU32 hRun.stFromRet.mach.data.dmem (spVal + 1040#32) hRun.disc →
      hRun.disc ≠ 0#32 →
      validPk (bao1xBoot0Pubkeys hRun.k).pk ∧
      ∃ A : ExtPoint,
        edPointDecode (bv256ToLEBytes (bao1xBoot0Pubkeys hRun.k).pk) = some A ∧
        MemHasExtPoint160 hRun.stFromRet.mach.data.dmem (spVal + 1040#32 + 4#32) A)
    (hPh : ∀ (payload : List UInt8),
      ValidLeafCallFrame hRun.stSigCall 0x6000_b66a#32 LEAF_STACK_BYTES →
      DisjointFromStack (hRun.stSigCall.mach.data.regs.get .sp) LEAF_STACK_BYTES
        (spVal + 408#32) 192 →
      DisjointFromStack (hRun.stSigCall.mach.data.regs.get .sp) LEAF_STACK_BYTES
        (spVal + 808#32) 168 →
      DisjointFromStack (hRun.stSigCall.mach.data.regs.get .sp) LEAF_STACK_BYTES
        (spVal + 744#32) 64 →
      NormalReturnSteps env hRun.nSig PC_VERIFY_PREHASHED 0x6000_b66a#32
        hRun.stSigCall hRun.stSigRet →
      hRun.stSigCall.mach.data.regs.get .a0 = spVal + 408#32 →
      hRun.stSigCall.mach.data.regs.get .a1 = spVal + 808#32 →
      hRun.stSigCall.mach.data.regs.get .a2 = spVal + 744#32 →
      MemHasVerifyingKey hRun.stSigCall.mach.data.dmem
        (spVal + 408#32) (bao1xBoot0Pubkeys hRun.k).pk →
      memLoadSig64 hRun.stSigCall.mach.data.dmem (spVal + 744#32) hdr.signature →
      Sha512HasherHolds hRun.stSigCall.mmioLog hRun.stSigCall.mach.data.dmem
        (spVal + 808#32) payload →
      CombohashPrehashedConsistent env hRun.nSig hRun.stSigCall hRun.stSigRet payload
        (ed25519phDom2 1 [] ++ (bv512ToLEBytes hdr.signature).take 32 ++
          bv256ToLEBytes (bao1xBoot0Pubkeys hRun.k).pk ++ sha512 payload) →
      hRun.stSigRet.mach.data.regs.get .a0 = 0#32 →
      verifyPh (bao1xBoot0Pubkeys hRun.k).pk hdr.signature payload)
    (hSt : ∀ (msg : List UInt8),
      ValidLeafCallFrame hRun.stSigCall 0x6000_b5c4#32 LEAF_STACK_BYTES →
      DisjointFromStack (hRun.stSigCall.mach.data.regs.get .sp) LEAF_STACK_BYTES
        (spVal + 408#32) 192 →
      DisjointFromStack (hRun.stSigCall.mach.data.regs.get .sp) LEAF_STACK_BYTES
        (hRun.stSigCall.mach.data.regs.get .a1)
        (hRun.stSigCall.mach.data.regs.get .a2).toNat →
      DisjointFromStack (hRun.stSigCall.mach.data.regs.get .sp) LEAF_STACK_BYTES
        (spVal + 744#32) 64 →
      NormalReturnSteps env hRun.nSig PC_VERIFY_STRICT 0x6000_b5c4#32
        hRun.stSigCall hRun.stSigRet →
      hRun.stSigCall.mach.data.regs.get .a0 = spVal + 408#32 →
      hRun.stSigCall.mach.data.regs.get .a3 = spVal + 744#32 →
      MemHasVerifyingKey hRun.stSigCall.mach.data.dmem
        (spVal + 408#32) (bao1xBoot0Pubkeys hRun.k).pk →
      memLoadSig64 hRun.stSigCall.mach.data.dmem (spVal + 744#32) hdr.signature →
      MemBytesAt hRun.stSigCall.mach.data.dmem (hRun.stSigCall.mach.data.regs.get .a1) msg →
      hRun.stSigCall.mach.data.regs.get .a2 = BitVec.ofNat 32 msg.length →
      CombohashStrictConsistent env hRun.nSig hRun.stSigCall hRun.stSigRet
        ((bv512ToLEBytes hdr.signature).take 32 ++
          bv256ToLEBytes (bao1xBoot0Pubkeys hRun.k).pk ++ msg) →
      hRun.stSigRet.mach.data.regs.get .a0 = 0#32 →
      verifySt (bao1xBoot0Pubkeys hRun.k).pk hdr.signature msg) :
    SigCheckRunContract env
      { validPubkey := validPk
        sigAccepted := fun pk sig imgBase signedLen aadLen dmem =>
          ∃ payload : List UInt8,
            payload.length = signedLen.toNat ∧
            MemBytesAt dmem (imgBase + BitVec.ofNat 32 UNSIGNED_LEN) payload ∧
            if aadLen = 0#32 then verifyPh pk sig payload
            else aadLen.toNat ≤ 60 ∧
              ∃ aad : List UInt8,
                aad.length = aadLen.toNat ∧ MemBytesAt dmem (imgBase + 0x48#32) aad ∧
                verifySt pk sig (aad ++ sha256Digest (sha512 payload)) }
      hRun :=
  { fromBytes_ok := hFrom
    sigVerify_ok := fun _ hRes0 hArm => by
      rcases hArm with
        ⟨hAad0, payload, hPLen, hPMem, hHash, hFrame, hDvk, hDh, hDs, hNorm,
         hA0, hA1, hA2, hVk, hSig, hCh⟩ |
        ⟨hAadNz, hAadLe, payload, aad, hPLen, hPMem, hALen, hAMem, hMsg, hMLen,
         hFrame, hDvk, hDm, hDs, hNorm, hA0, hA3, hVk, hSig, hCh⟩
      · refine ⟨payload, hPLen, hPMem, ?_⟩
        simp only [hAad0, ↓reduceIte]
        exact hPh payload hFrame hDvk hDh hDs hNorm hA0 hA1 hA2 hVk hSig hHash hCh hRes0
      · refine ⟨payload, hPLen, hPMem, ?_⟩
        simp only [hAadNz, ↓reduceIte]
        exact ⟨hAadLe, aad, hALen, hAMem,
          hSt (aad ++ sha256Digest (sha512 payload)) hFrame hDvk hDm hDs hNorm
            hA0 hA3 hVk hSig hMsg hMLen hCh hRes0⟩ }

/-- Any `ValidateImageRun` composes chronologically into ONE continuous `Boot0Steps` trace
from `st0` (`PC_VALIDATE_IMAGE`) to `stRet` (`retPc`). -/
theorem ValidateImageRun.toBoot0Steps {env : MmioEnv 32} {cfg : Boot0SecConfig}
    {hdr : SigBlockHeader} {spVal sretPtr retPc : BitVec 32} {dmem0 : Mem 32}
    {st0 stRet : MmioState 32}
    (hRun : ValidateImageRun env cfg hdr spVal sretPtr retPc dmem0 st0 stRet) :
    ∃ N : Nat, Boot0Steps env N st0 stRet := by
  obtain ⟨n1, h1⟩ := hRun.hToMagic; obtain ⟨n2, h2⟩ := hRun.hMagicToVer
  obtain ⟨n3, h3⟩ := hRun.hVerToFc; obtain ⟨n4, h4⟩ := hRun.hFcToTag
  obtain ⟨n5, h5⟩ := hRun.hTagToRev; obtain ⟨n6, h6⟩ := hRun.hRevToChk1
  obtain ⟨n7, h7⟩ := hRun.hChk1ToChk2; obtain ⟨n8, h8⟩ := hRun.hChk2ToFrom
  obtain ⟨n9, h9⟩ := hRun.hFromToVk; obtain ⟨n10, h10⟩ := hRun.hVkToLen
  obtain ⟨n11, h11⟩ := hRun.hLenToAad; obtain ⟨n12, h12⟩ := hRun.hSigBrToAcc
  obtain ⟨n13, h13⟩ := hRun.hAccToPost; obtain ⟨n14, h14⟩ := hRun.hPostToJt
  obtain ⟨n15, h15⟩ := hRun.hJtToArb; obtain ⟨n16, h16⟩ := hRun.hArbToPack
  obtain ⟨n17, h17⟩ := hRun.hPackToRet
  have hMid : ∃ nMid, Boot0Steps env nMid hRun.stAfterAad hRun.stSigBr := by
    rcases hRun.hSigBranch with
      ⟨_, ⟨na, ha⟩, _, _, _, hCallNorm, _, _, _, _, _, hBr, _⟩ |
      ⟨_, ⟨na, nb, _, _, ha, _, _, hMax, _, hb⟩, _, _, _, _, hCallNorm, _, _, _, _, hBr, _⟩
    · exact ⟨_, MmioByteSteps.trans ha (MmioByteSteps.trans hCallNorm.2.2.2.2.2.1 hBr)⟩
    · exact ⟨_, MmioByteSteps.trans ha (MmioByteSteps.trans hMax
        (MmioByteSteps.trans hb (MmioByteSteps.trans hCallNorm.2.2.2.2.2.1 hBr)))⟩
  obtain ⟨nMid, hMid⟩ := hMid
  exact ⟨_, MmioByteSteps.trans h1 (MmioByteSteps.trans hRun.hMagicSteps
    (MmioByteSteps.trans h2 (MmioByteSteps.trans hRun.hVerSteps
    (MmioByteSteps.trans h3 (MmioByteSteps.trans hRun.hFcSteps
    (MmioByteSteps.trans h4 (MmioByteSteps.trans hRun.hTagSteps
    (MmioByteSteps.trans h5 (MmioByteSteps.trans hRun.hRevSteps
    (MmioByteSteps.trans h6 (MmioByteSteps.trans hRun.hRevChk1Stp
    (MmioByteSteps.trans h7 (MmioByteSteps.trans hRun.hRevChk2Stp
    (MmioByteSteps.trans h8 (MmioByteSteps.trans hRun.hFromNorm.2.2.2.2.2.1
    (MmioByteSteps.trans h9 (MmioByteSteps.trans hRun.hVkChkStp
    (MmioByteSteps.trans h10 (MmioByteSteps.trans hRun.hLenSteps
    (MmioByteSteps.trans h11 (MmioByteSteps.trans hRun.hAadSteps
    (MmioByteSteps.trans hMid (MmioByteSteps.trans h12
    (MmioByteSteps.trans hRun.hAccSteps (MmioByteSteps.trans h13
    (MmioByteSteps.trans hRun.hPostSteps (MmioByteSteps.trans h14
    (MmioByteSteps.trans hRun.hJtSteps (MmioByteSteps.trans h15
    (MmioByteSteps.trans hRun.hArbSteps (MmioByteSteps.trans h16
    (MmioByteSteps.trans hRun.hPackSteps h17))))))))))))))))))))))))))))))))⟩

/-- **MASTER `validate_image` SOUNDNESS THEOREM (`bao1xBoot0_validate_image_sound`, `<= std3`):**
Directly over `Boot0Steps` on the exact `93,296`-byte `bao1x-boot0.img` binary under the
trace-specific zero-axiom `SigCheckRunContract env oracle hRun`: whenever `validate_image`
(`0x6000_a44c`) completes a `ValidateImageRun` on any burned-in `SecurityConfiguration`, there
exist a continuous `Boot0Steps env N st0 stRet` trace and a key slot `k : Fin 4` such that:
1. **`ImageAcceptedUnderKey oracle dmem0 cfg.imgBase hdr k`** (magic0, magic1, version,
   `ValidTargetFunctionCode`, tag ≠ 0 proved via Gate 5a, `KeyNotRevoked dmem0 k` proved via
   138-step Gate 5b directly linked to Gate 5b-branch, `validPubkey`, and `sigAccepted` with
   FIDO2 `aad_len ≤ 60` proved via Gate 5e.2),
2. **`ValidateImageOkResult stRet.mach.data.dmem sretPtr k (~~~k) tag (cfg.imgBase ^^^ tag)`**,
3. `hdr.signedLen.toNat ≤ (ONEWAY_START - 132#32 - cfg.imgBase).toNat`,
4. the verified jump table (`0x6000_b856`) stays in `[0x6000_b858, 0x6000_b8bc]` and
   `arbVal.toNat ≤ hdr.antiRollback.toNat`! -/
theorem bao1xBoot0_validate_image_sound
    (env : MmioEnv 32) (oracle : SigCheckOracle)
    (cfg : Boot0SecConfig) (hdr : SigBlockHeader)
    (spVal sretPtr retPc : BitVec 32) (dmem0 : Mem 32)
    (st0 stRet : MmioState 32)
    (hRun : ValidateImageRun env cfg hdr spVal sretPtr retPc dmem0 st0 stRet)
    (hSigContract : SigCheckRunContract env oracle hRun) :
    (∃ N : Nat, Boot0Steps env N st0 stRet) ∧
    ∃ k : Fin 4,
      let tag := (bao1xBoot0Pubkeys k).tag
      ImageAcceptedUnderKey oracle dmem0 cfg.imgBase hdr k ∧
      ValidateImageOkResult stRet.mach.data.dmem sretPtr k
        (~~~(BitVec.ofNat 32 k.val)) tag (cfg.imgBase ^^^ tag) ∧
      hdr.signedLen.toNat ≤ (ONEWAY_START - 132#32 - cfg.imgBase).toNat ∧
      0x6000_b858 ≤ (pc32 hRun.stAfterJt).toNat ∧ (pc32 hRun.stAfterJt).toNat ≤ 0x6000_b8bc ∧
      hRun.arbVal.toNat ≤ hdr.antiRollback.toNat := by
  -- 1. Magic check via Gate 2
  obtain ⟨stM', hMSteps', _, _, hMPass, _⟩ :=
    bao1xBoot0_validateImage_sigMagic_gate env hRun.stSigMagic spVal hdr
      hRun.hMagicPc hRun.hMagicSp (aligned_add_const hRun.spAl (by decide))
      (aligned_add_const hRun.spAl (by decide)) hRun.hMagicSig
  have ⟨hMagic0, hMagic1⟩ :=
    hMPass.mp ((MmioByteSteps.deterministic hRun.hMagicSteps hMSteps') ▸ hRun.hMagicPass)
  -- 2. Version check via Gate 3
  obtain ⟨stV', hVSteps', _, _, hVPass, _⟩ :=
    bao1xBoot0_validateImage_version_gate env hRun.stVer spVal hdr
      hRun.hVerPc hRun.hVerSp (aligned_add_const hRun.spAl (by decide)) hRun.hVerSig
  have hVersion :=
    hVPass.mp ((MmioByteSteps.deterministic hRun.hVerSteps hVSteps') ▸ hRun.hVerPass)
  -- 3. FunctionCode check via Gate 4a + 4b
  have hFcLenLt : cfg.fcLen.toNat < 16 := by
    rcases hRun.cfgValid with h | h | h <;> rw [h] <;> decide
  have hFcAl : ∀ j : Fin cfg.fcLen.toNat,
      isAligned .W32 (cfg.fcPtr + BitVec.ofNat 32 (4 * j.val)) = true := by
    intro j
    have hPtrAl : isAligned .W32 cfg.fcPtr = true := by
      rcases hRun.cfgValid with h | h | h <;> rw [h] <;> decide
    have hOffAl : isAligned .W32 (BitVec.ofNat 32 (4 * j.val)) = true := by
      simp only [isAligned, beq_iff_eq]; apply BitVec.eq_of_toNat_eq
      simp [BitVec.extractLsb'_toNat]
    exact aligned_add_const hPtrAl hOffAl
  obtain ⟨nFc', stFc', hFcSteps', _, _, hFcPass, hFcFail, hFcPre⟩ :=
    bao1xBoot0_validateImage_funcCode_loop env cfg.fcLen.toNat hRun.stFc cfg.fcPtr hdr.functionCode
      hRun.fcVals hFcLenLt hRun.hFcPc hRun.hFcT0 hRun.hFcA1 hRun.hFcA4 hFcAl
      (fun j => (hRun.hFcVals j).1)
  have hFcExists : ∃ j : Fin cfg.fcLen.toNat, hRun.fcVals j = hdr.functionCode := by
    by_cases hEx : ∃ j : Fin cfg.fcLen.toNat, hRun.fcVals j = hdr.functionCode
    · exact hEx
    · exfalso
      have hFailPc : pc32 stFc' = 0x6000_a898#32 := hFcFail.mpr (fun j hj => hEx ⟨j, hj⟩)
      by_cases hlt : hRun.nFc < nFc'
      · exact (hFcPre hRun.nFc hlt hRun.stAfterFc hRun.hFcSteps).1 hRun.hFcPass
      · by_cases heq : hRun.nFc = nFc'
        · have hStEq := MmioByteSteps.deterministic (heq ▸ hRun.hFcSteps) hFcSteps'
          have hC : (0x6000_a846#32 : BitVec 32) = 0x6000_a898#32 := by
            rw [← hRun.hFcPass, hStEq, hFailPc]
          exact absurd hC (by decide)
        · exact hRun.hFcFirstExit nFc' (by omega) stFc' hFcSteps' hFailPc
  have hValidFc : ValidTargetFunctionCode cfg.imgBase hdr.functionCode := by
    rcases hFcExists with ⟨j, hj⟩
    exact bao1xBoot0_secConfig_validTargetFuncCode hRun.layout0 cfg hRun.cfgValid hdr.functionCode
      ⟨j.val, j.isLt, hj ▸ (hRun.hFcVals j).2⟩
  -- 4. Key tag non-zero directly from Gate 5a (`bao1xBoot0_validateImage_tagNonZero_gate`)
  obtain ⟨hTB0, hTB1, hTB2, hTB3, hTagEq⟩ := bao1xBoot0Pubkey_tag_bytes hRun.hTagLayout hRun.k
  obtain ⟨stT', hTSteps', _, _, _, _, hTPass, _⟩ :=
    bao1xBoot0_validateImage_tagNonZero_gate env hRun.stTag _ _ _ _ _
      hRun.hTagPc hRun.hTagS11 hTB0 hTB1 hTB2 hTB3
  have hTagNz : (bao1xBoot0Pubkeys hRun.k).tag ≠ 0#32 :=
    hTagEq ▸ hTPass.mp ((MmioByteSteps.deterministic hRun.hTagSteps hTSteps') ▸ hRun.hTagPass)
  -- 5. Dual-OWC 5× flushed revocation gate linked directly via `stAfterRev`
  obtain ⟨stRev', hRevSteps', _, _, hRevAMem', _, hRevS0', hRevIff⟩ :=
    bao1xBoot0_revocation_check_exact env hRun.stRev spVal hRun.k hRun.vPri hRun.vDup
      hRun.bRevSlot hRun.Rrev hRun.hRevPc hRun.hRevSp hRun.hRevS6 hRun.hRevS10
      (aligned_add_const hRun.spAl (by decide)) (aligned_add_const hRun.spAl (by decide))
      hRun.hRevK hRun.hRevSlotSep hRun.hRevSlotLen hRun.hRevPri.1 hRun.hRevDup.1
  have hRevEq := MmioByteSteps.deterministic hRun.hRevSteps hRevSteps'
  have hRevChk1Mem : memLoadU32 hRun.stRevChk1.mach.data.dmem (spVal + 404#32)
      (rvSatAddRepeat hRun.vPri 4 hRun.vPri) := by
    unfold memLoadU32; rw [hRun.hRevChk1Pres, hRevEq]; exact hRevAMem'
  have hRevChk2S0 : hRun.stRevChk2.mach.data.regs.get .s0 =
      rvSatAddRepeat hRun.vDup 4 hRun.vDup := by
    rw [hRun.hRevChk2Pres, hRevEq]; exact hRevS0'
  obtain ⟨⟨stR1', hR1Steps', hR1Pass, _⟩, ⟨stR2', hR2Steps', hR2Pass, _⟩⟩ :=
    bao1xBoot0_revocation_branch_gates env hRun.stRevChk1 hRun.stRevChk2 spVal
      (rvSatAddRepeat hRun.vPri 4 hRun.vPri) (rvSatAddRepeat hRun.vDup 4 hRun.vDup)
      hRun.hRevChk1Pc hRun.hRevChk1Sp (aligned_add_const hRun.spAl (by decide)) hRevChk1Mem
      hRun.hRevChk2Pc hRevChk2S0
  have hRevA0 : rvSatAddRepeat hRun.vPri 4 hRun.vPri = 0#32 :=
    hR1Pass.mp ((MmioByteSteps.deterministic hRun.hRevChk1Stp hR1Steps') ▸ hRun.hRevChk1Pass)
  have hRevB0 : rvSatAddRepeat hRun.vDup 4 hRun.vDup = 0#32 :=
    hR2Pass.mp ((MmioByteSteps.deterministic hRun.hRevChk2Stp hR2Steps') ▸ hRun.hRevChk2Pass)
  have hNotRevSt : KeyNotRevoked hRun.stRev.mach.data.dmem hRun.k := hRevIff.mp ⟨hRevA0, hRevB0⟩
  have hNotRev0 : KeyNotRevoked dmem0 hRun.k := by
    have h0 : (0#32 : BitVec 32).toNat = 0 := rfl
    have hvP : hRun.vPri = 0#32 := BitVec.eq_of_toNat_eq
      (by have := Option.some.inj (hRun.hRevPri.1.symm.trans hNotRevSt.1); omega)
    have hvD : hRun.vDup = 0#32 := BitVec.eq_of_toNat_eq
      (by have := Option.some.inj (hRun.hRevDup.1.symm.trans hNotRevSt.2); omega)
    exact ⟨by have h := hRun.hRevPri.2; unfold memLoadU32 at h; rw [hvP] at h; exact h,
           by have h := hRun.hRevDup.2; unfold memLoadU32 at h; rw [hvD] at h; exact h⟩
  -- 6. `VerifyingKey::from_bytes` + Gate 5c discriminant check
  obtain ⟨stVk', hVkSteps', hVkPass, _⟩ :=
    bao1xBoot0_validateImage_vkCheck_gate env hRun.stVkChk hRun.disc hRun.hVkChkPc hRun.hVkChkS4
  have hDiscNz : hRun.disc ≠ 0#32 :=
    hVkPass.mp ((MmioByteSteps.deterministic hRun.hVkChkStp hVkSteps') ▸ hRun.hVkChkPass)
  have hValidPk : oracle.validPubkey (bao1xBoot0Pubkeys hRun.k).pk :=
    (hSigContract.fromBytes_ok hRun.hFromFrame
      (disjointFromStack_add_above hRun.hFromSp hRun.hFromFrame.2.2.2.2.1 (by decide))
      (disjointFromStack_add_above hRun.hFromSp hRun.hFromFrame.2.2.2.2.1 (by decide))
      hRun.hFromNorm hRun.hFromA0 hRun.hFromA1 hRun.hFromPk hRun.hFromDisc hDiscNz).1
  -- 7. `signed_len` bounds check via Gate 5d
  obtain ⟨stL', hLSteps', _, _, hLPass, _⟩ :=
    bao1xBoot0_validateImage_signedLen_gate env hRun.stLen spVal hdr.signedLen
      (ONEWAY_START - 132#32 - cfg.imgBase) hRun.hLenPc hRun.hLenSp
      (aligned_add_const hRun.spAl (by decide)) (aligned_add_const hRun.spAl (by decide))
      hRun.hLenMax hRun.hLenVal
  have hLenOk : hdr.signedLen.toNat ≤ (ONEWAY_START - 132#32 - cfg.imgBase).toNat :=
    hLPass.mp ((MmioByteSteps.deterministic hRun.hLenSteps hLSteps') ▸ hRun.hLenPass)
  -- 8. Signature verification via Gate 5e (`aadDispatch`, `aadLenMax`, leaf call, return branch)
  obtain ⟨stA', hASteps', hAPh, hASt⟩ :=
    bao1xBoot0_validateImage_aadDispatch_gate env hRun.stAad spVal hdr.aadLen
      hRun.hAadPc hRun.hAadSp (aligned_add_const hRun.spAl (by decide)) hRun.hAadMem
  have hAEq := MmioByteSteps.deterministic hRun.hAadSteps hASteps'
  have hSigAcc : oracle.sigAccepted (bao1xBoot0Pubkeys hRun.k).pk hdr.signature
      cfg.imgBase hdr.signedLen hdr.aadLen dmem0 := by
    rcases hRun.hSigBranch with
      ⟨hPcAad0, _, ⟨payload, hPLen, hPMem, hHash, hCh⟩, hCallFrame, hCallSp,
        hCallNorm, hCallA0, hCallA1, hCallA2, hVk, hSig64, hBrSteps, hBrPass⟩ |
      ⟨hPcAadNz, ⟨_, _, stMax, stAfterMax, _, hMaxPc, hMaxA2, hMaxSteps, hMaxPass, _⟩,
        ⟨payload, aad, hPLen, hPMem, hALen, hAMem, hMsg, hMLen, hCh⟩,
        hCallFrame, hCallSp, hMsgDisj,
        hCallNorm, hCallA0, hCallA3, hVk, hSig64, hBrSteps, hBrPass⟩
    · have hAad0 : hdr.aadLen = 0#32 := hAPh.mp (hAEq ▸ hPcAad0)
      obtain ⟨stPh', hPhSteps', hPhAcc, _⟩ :=
        bao1xBoot0_validateImage_verifyPrehashed_branch env hRun.stSigRet
          (hRun.stSigRet.mach.data.regs.get .a0) hCallNorm.2.2.2.2.1 rfl
      have hRes0 : hRun.stSigRet.mach.data.regs.get .a0 = 0#32 :=
        hPhAcc.mp ((MmioByteSteps.deterministic hBrSteps hPhSteps') ▸ hBrPass)
      exact hSigContract.sigVerify_ok hLenOk hRes0
        (Or.inl ⟨hAad0, payload, hPLen, hPMem, hHash, hCallFrame,
          disjointFromStack_add_above hCallSp hCallFrame.2.2.2.2.1 (by decide),
          disjointFromStack_add_above hCallSp hCallFrame.2.2.2.2.1 (by decide),
          disjointFromStack_add_above hCallSp hCallFrame.2.2.2.2.1 (by decide),
          hCallNorm, hCallA0, hCallA1, hCallA2, hVk, hSig64, hCh⟩)
    · have hAadNz : hdr.aadLen ≠ 0#32 := hASt.mp (hAEq ▸ hPcAadNz)
      obtain ⟨stMax', hMaxSteps', _, _, hMaxLe, _⟩ :=
        bao1xBoot0_validateImage_aadLenMax_gate env stMax hdr.aadLen hMaxPc hMaxA2
      have hAadLe : hdr.aadLen.toNat ≤ 60 :=
        hMaxLe.mp ((MmioByteSteps.deterministic hMaxSteps hMaxSteps') ▸ hMaxPass)
      obtain ⟨stSt', hStSteps', hStAcc, _⟩ :=
        bao1xBoot0_validateImage_verifyStrict_branch env hRun.stSigRet
          (hRun.stSigRet.mach.data.regs.get .a0) hCallNorm.2.2.2.2.1 rfl
      have hRes0 : hRun.stSigRet.mach.data.regs.get .a0 = 0#32 :=
        hStAcc.mp ((MmioByteSteps.deterministic hBrSteps hStSteps') ▸ hBrPass)
      exact hSigContract.sigVerify_ok hLenOk hRes0
        (Or.inr ⟨hAadNz, hAadLe, payload, aad, hPLen, hPMem, hALen, hAMem, hMsg, hMLen,
          hCallFrame,
          disjointFromStack_add_above hCallSp hCallFrame.2.2.2.2.1 (by decide),
          hMsgDisj,
          disjointFromStack_add_above hCallSp hCallFrame.2.2.2.2.1 (by decide),
          hCallNorm, hCallA0, hCallA3, hVk, hSig64, hCh⟩)
  -- 9. Acceptance landing, post-loop gate, verified jump table, ARB check, and `Ok` packaging
  obtain ⟨stAcc', hAccSteps', _, hS5Zero, hS6Inv⟩ :=
    bao1xBoot0_validateImage_acceptLanding_gate env hRun.stAcc (BitVec.ofNat 32 hRun.k.val)
      hRun.hAccPc hRun.hAccS0
  have hAccEq := MmioByteSteps.deterministic hRun.hAccSteps hAccSteps'
  have hPostS5Zero : hRun.stPost.mach.data.regs.get .s5 = 0#32 :=
    hRun.hPostS5.trans (hAccEq ▸ hS5Zero)
  obtain ⟨_, ⟨stP', hPSteps', hPPass, _⟩⟩ :=
    bao1xBoot0_validateImage_postLoop_gate env
      { hRun.stPost with mach := { hRun.stPost.mach with pc := pc64 0x6000_b6bc#32 } }
      hRun.stPost 0#32 rfl hRun.hPostPc hPostS5Zero
  have _ : pc32 hRun.stAfterPost = 0x6000_b794#32 :=
    (MmioByteSteps.deterministic hRun.hPostSteps hPSteps').symm ▸ (hPPass.mpr rfl)
  have hPackS6' : hRun.stPack.mach.data.regs.get .s6 = ~~~(BitVec.ofNat 32 hRun.k.val) :=
    hRun.hPackS6.trans (hAccEq ▸ hS6Inv)
  have hFcLt8 : hdr.functionCode.toNat < 8 := validTargetFuncCode_lt8 hValidFc
  have hFcBv : BitVec.ofNat 32 hdr.functionCode.toNat = hdr.functionCode :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hdr.functionCode.isLt)
  obtain ⟨stJt', hJtSteps', _, _, _, hJtLo, hJtHi, _⟩ :=
    bao1xBoot0_validateImage_jumpTable_safe env hRun.stJt spVal ⟨hdr.functionCode.toNat, hFcLt8⟩
      hRun.hJtLayout hRun.hJtPc hRun.hJtSp (aligned_add_const hRun.spAl (by decide))
      (hFcBv.symm ▸ hRun.hJtFc)
  have hJtEq := MmioByteSteps.deterministic hRun.hJtSteps hJtSteps'
  obtain ⟨stArb', hArbSteps', _, _, hArbPass, _⟩ :=
    bao1xBoot0_validateImage_arbCheck_gate env hRun.stArb spVal hRun.arbVal hdr
      hRun.hArbPc hRun.hArbSp hRun.hArbS5 (aligned_add_const hRun.spAl (by decide)) hRun.hArbSig
  have hArbOk : hRun.arbVal.toNat ≤ hdr.antiRollback.toNat :=
    hArbPass.mp ((MmioByteSteps.deterministic hRun.hArbSteps hArbSteps') ▸ hRun.hArbPass)
  obtain ⟨stPack', hPackSteps', _, _, hOkRes⟩ :=
    bao1xBoot0_validateImage_ok_packaging env hRun.stPack spVal sretPtr cfg.imgBase hRun.k
      hRun.b0 hRun.b1 hRun.b2 hRun.b3 hRun.b4 hRun.Rpack
      hRun.hPackLayout hRun.hPackPc hRun.hPackSp hRun.hPackS2 hRun.hPackS4 hPackS6' hRun.hPackS11
      (aligned_add_const hRun.spAl (by decide)) hRun.hPackPkBase hRun.sretAl hRun.hPackSep
      hRun.hPackLens
  have hPackEq := MmioByteSteps.deterministic hRun.hPackSteps hPackSteps'
  exact ⟨hRun.toBoot0Steps, hRun.k,
    ⟨hMagic0, hMagic1, hVersion, hValidFc, hTagNz, hNotRev0, hValidPk, hSigAcc⟩,
    by rw [hRun.hRetDmem, hPackEq]; exact hOkRes,
    hLenOk, hJtEq ▸ hJtLo, hJtEq ▸ hJtHi, hArbOk⟩

/-! ## 4. Axiom Hygiene Audit (`<= std3`) -/

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_validateImage_aadLenMax_gate'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms bao1xBoot0_validateImage_aadLenMax_gate

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_validateImage_jumpTable_safe'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms bao1xBoot0_validateImage_jumpTable_safe

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_validateImage_ok_packaging'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms bao1xBoot0_validateImage_ok_packaging

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.sha512HasherHolds_nonvacuous_prefix'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms sha512HasherHolds_nonvacuous_prefix

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.sigCheckCallContract_mk_rfc8032'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms sigCheckCallContract_mk_rfc8032

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_validate_image_sound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms bao1xBoot0_validate_image_sound

end -- public section (master soundness)

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
