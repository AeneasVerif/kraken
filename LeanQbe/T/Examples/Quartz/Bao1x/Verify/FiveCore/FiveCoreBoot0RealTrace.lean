/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.FiveCoreBoot0EarlyTrace
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.FiveCoreBoot0Sc1Pre
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.FiveCoreBoot0Sc1Mid
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.FiveCoreBoot0Sc1Erase1
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.FiveCoreBoot0Sc1Erase2
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.FiveCoreBoot0ValSlot0
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.FiveCoreBoot0ValSlot1
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.FiveCoreBoot0ValSlot2
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.FiveCoreBoot0ValSlot3
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.FiveCoreBoot0Mtvec
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Logic.MemLemmas

/-!
# Full Zero-Hypothesis Real POR Boot Trace (`0x6000_0000 → 0x6002_0000`, `22.3M` Steps)
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.FiveCoreBoot0RealTrace`)

Strictly Tier-0 (`<= std3`, `[propext, Classical.choice, Quot.sound]`, zero non-standard axioms
or resource overrides) constructive inhabitation of `Boot0FromEntryToBoot1Run`:

Chains all 9 kernel-verified segments of `v0.10.0` `bao1x-boot0.img` from literal power-on reset
`fiveCoreRealBootEntryState x` (`pc = 0x6000_0000`) through `early_init` (`1,666,159` steps),
`boot0` self-check + `erase_secrets` #1/#2 (`0x6000_44b4 → 0x6000_5c22`), target `validate_image`
across slots `0..2` (Ed25519ph reject) and slot `3` (`dev.key` Ed25519ph RFC 8032 accept),
developer `erase_secrets` #3 (`SecretsWipedStrongSpec`), and `jump_to(0x6002_0000)` (`BOOT1_START`),
producing a full `Boot0FromEntryToBoot1Run envFinal x (fiveCoreRealBootEntryState x) stBoot1`
with `hRun.hdr = vexStage1SigHeader` and `SecretsWipedStrongSpec stBoot1.mmioLog`
for arbitrary symbolic RRAM seed `x : BitVec 32`!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore

open Kraken.RISCV
open LeanQbe.T
open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend.TraceEquiv
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Baochip1x
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.CorrectnessSpec
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.SocBridge
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.SiliconDatasheetTheorems
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.SocLiveDatasheetSpecs
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ImemRam
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Core
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaTypes
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdma
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaClosedLoop
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top

/-! ## 1. SRAM Separation-Logic Carve & Real-Memory Helpers -/

private theorem rt_carve_at (dmem : Mem 32) (base : BitVec 32) (bs : List UInt8)
    (hLen : bs.length ≤ 2 ^ 32)
    (hGet : ∀ i (hi : i < bs.length), dmem.get? (base + BitVec.ofNat 32 i) = some bs[i]) :
    ∃ rest : Mem 32,
      (Eq (bs.At base) ⋆ Eq rest) dmem ∧
      (∀ k : BitVec 32, bs.length ≤ (k - base).toNat → rest.get? k = dmem.get? k) := by
  let rest : Mem 32 :=
    (List.range bs.length).foldl (fun acc i => acc.erase (base + BitVec.ofNat 32 i)) dmem
  have hRestGet : ∀ k : BitVec 32,
      rest.get? k = if bs.length ≤ (k - base).toNat then dmem.get? k else none :=
    foldl_erase_get? base bs.length dmem hLen
  have hUnion : (bs.At base).union rest = dmem := by
    apply Std.ExtHashMap.ext_getElem?; intro k
    rw [Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union,
        get?_At bs base k hLen, ← Std.ExtHashMap.get?_eq_getElem?,
        ← Std.ExtHashMap.get?_eq_getElem?, hRestGet k]
    by_cases hLt : (k - base).toNat < bs.length
    · rw [List.getElem?_eq_getElem hLt, ite_eq_right (Nat.not_le.mpr hLt), Option.none_or]
      have hSelf : base + BitVec.ofNat 32 (k - base).toNat = k := by
        have hEq : BitVec.ofNat 32 (k - base).toNat = k - base :=
          BitVec.eq_of_toNat_eq (Nat.mod_eq_of_lt (k - base).isLt)
        rw [hEq, BitVec.add_comm, BitVec.sub_add_cancel]
      have hG := hGet (k - base).toNat hLt
      rw [hSelf] at hG; exact hG.symm
    · have hGe : bs.length ≤ (k - base).toNat := Nat.le_of_not_lt hLt
      rw [List.getElem?_eq_none hGe, ite_eq_left hGe, Option.or_none]
  have hInter : (bs.At base).inter rest = ∅ := by
    rw [Std.ExtHashMap.eq_empty_iff_forall_not_mem]
    intro k hk
    rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff] at hk
    by_cases hLt : (k - base).toNat < bs.length
    · exact extHashMap_not_mem_of_get?_none
        (by rw [hRestGet k, ite_eq_right (Nat.not_le.mpr hLt)]) hk.2
    · exact extHashMap_not_mem_of_get?_none
        (by rw [Std.ExtHashMap.get?_eq_getElem?, get?_At bs base k hLen,
                List.getElem?_eq_none (Nat.le_of_not_lt hLt)]) hk.1
  refine ⟨rest, ?_, fun k hk => by rw [hRestGet k, ite_eq_left hk]⟩
  rw [LeanQbe.T.sep_iff]
  exact ⟨bs.At base, rest, hUnion, hInter, rfl, rfl⟩

private theorem rt_carve_word4 (dmem : Mem 32) (base : BitVec 32)
    (hEx : ∀ i < 4, ∃ b : UInt8, dmem.get? (base + BitVec.ofNat 32 i) = some b) :
    ∃ (bs : List UInt8) (rest : Mem 32),
      bs.length = 4 ∧
      (Eq (bs.At base) ⋆ Eq rest) dmem ∧
      (∀ k : BitVec 32, 4 ≤ (k - base).toNat → rest.get? k = dmem.get? k) := by
  obtain ⟨b0, h0⟩ := hEx 0 (by decide)
  obtain ⟨b1, h1⟩ := hEx 1 (by decide)
  obtain ⟨b2, h2⟩ := hEx 2 (by decide)
  obtain ⟨b3, h3⟩ := hEx 3 (by decide)
  have hGet : ∀ i (hi : i < ([b0, b1, b2, b3] : List UInt8).length),
      dmem.get? (base + BitVec.ofNat 32 i) = some ([b0, b1, b2, b3])[i] := fun i hi => by
    have h4 : i < 4 := by simpa using hi
    match i, h4 with
    | 0, _ => exact h0
    | 1, _ => exact h1
    | 2, _ => exact h2
    | 3, _ => exact h3
  obtain ⟨rest, hSep, hOut⟩ := rt_carve_at dmem base [b0, b1, b2, b3] (by simp) hGet
  exact ⟨[b0, b1, b2, b3], rest, rfl, hSep, hOut⟩

private theorem rt_sep_nest {P Q : Mem 32 → Prop} {m r : Mem 32}
    (h1 : (P ⋆ Eq r) m) (h2 : Q r) : (P ⋆ Q) m := by
  rw [LeanQbe.T.sep_iff] at h1 ⊢
  rcases h1 with ⟨a, _, hu, hi, hp, rfl⟩
  exact ⟨a, r, hu, hi, hp, h2⟩

private theorem rt_sram_get?_ex {dmem : Mem 32} (hSram : SramMapped dmem)
    (base : BitVec 32) (n : Nat) (hSpan : InSramSpan base n) :
    ∀ i < n, ∃ b : UInt8, dmem.get? (base + BitVec.ofNat 32 i) = some b := by
  intro i hi
  have hTop : SRAM_TOP.toNat = 0x6120_0000 := by decide
  have hAdd : (base + BitVec.ofNat 32 i).toNat = base.toNat + i :=
    bv32_add_ofNat_toNat (by have := hSpan.2; omega)
  exact hSram (base + BitVec.ofNat 32 i) (by have := hSpan.1; omega) (by have := hSpan.2; omega)

private theorem rt_carve_sram_word4 {dmem : Mem 32} (hSram : SramMapped dmem)
    (base : BitVec 32) (hSpan : InSramSpan base 4) :
    ∃ (bs : List UInt8) (rest : Mem 32),
      bs.length = 4 ∧ dmem =⋆ Eq (bs.At base) ⋆ Eq rest := by
  obtain ⟨bs, rest, hLen, hSep, _⟩ := rt_carve_word4 dmem base (rt_sram_get?_ex hSram base 4 hSpan)
  exact ⟨bs, rest, hLen, hSep⟩

private theorem rt_carve_sram_5words {dmem : Mem 32} (hSram : SramMapped dmem)
    (base : BitVec 32) (hSpan : InSramSpan base 20) :
    ∃ (b0 b1 b2 b3 b4 : List UInt8) (rest : Mem 32),
      (b0.length = 4 ∧ b1.length = 4 ∧ b2.length = 4 ∧ b3.length = 4 ∧ b4.length = 4) ∧
      dmem =⋆ Eq (b0.At base) ⋆ (Eq (b1.At (base + 4#32)) ⋆
        (Eq (b2.At (base + 8#32)) ⋆ (Eq (b3.At (base + 12#32)) ⋆
        (Eq (b4.At (base + 16#32)) ⋆ Eq rest)))) := by
  have hEx := rt_sram_get?_ex hSram base 20 hSpan
  have hSubGe : ∀ (a c : Nat) (i : Nat), c < 20 → a + 4 ≤ c → i < 4 →
      4 ≤ ((base + BitVec.ofNat 32 c + BitVec.ofNat 32 i) - (base + BitVec.ofNat 32 a)).toNat := by
    intro a c i hc hac hi
    have hDiff : (base + BitVec.ofNat 32 c + BitVec.ofNat 32 i) - (base + BitVec.ofNat 32 a) =
        BitVec.ofNat 32 (c + i - a) := by
      have h1 : base + BitVec.ofNat 32 c + BitVec.ofNat 32 i =
          base + BitVec.ofNat 32 (c + i) := by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      have h2 : BitVec.ofNat 32 (c + i) = BitVec.ofNat 32 a + BitVec.ofNat 32 (c + i - a) := by
        rw [← BitVec.ofNat_add]; congr 1; omega
      rw [h1, h2, ← BitVec.add_assoc, BitVec.add_comm (base + BitVec.ofNat 32 a),
          BitVec.add_sub_cancel]
    rw [hDiff, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  have hAddr : ∀ (c i : Nat),
      base + BitVec.ofNat 32 c + BitVec.ofNat 32 i = base + BitVec.ofNat 32 (c + i) := fun c i =>
    by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  obtain ⟨b0, r0, hL0, hS0, hO0⟩ := rt_carve_word4 dmem base (fun i hi => hEx i (by omega))
  obtain ⟨b1, r1, hL1, hS1, hO1⟩ := rt_carve_word4 r0 (base + 4#32) (fun i hi => by
    rw [hO0 _ (by simpa [BitVec.add_zero] using hSubGe 0 4 i (by decide) (by decide) hi), hAddr]
    exact hEx (4 + i) (by omega))
  obtain ⟨b2, r2, hL2, hS2, hO2⟩ := rt_carve_word4 r1 (base + 8#32) (fun i hi => by
    rw [hO1 _ (hSubGe 4 8 i (by decide) (by decide) hi),
        hO0 _ (by simpa [BitVec.add_zero] using hSubGe 0 8 i (by decide) (by decide) hi), hAddr]
    exact hEx (8 + i) (by omega))
  obtain ⟨b3, r3, hL3, hS3, hO3⟩ := rt_carve_word4 r2 (base + 12#32) (fun i hi => by
    rw [hO2 _ (hSubGe 8 12 i (by decide) (by decide) hi),
        hO1 _ (hSubGe 4 12 i (by decide) (by decide) hi),
        hO0 _ (by simpa [BitVec.add_zero] using hSubGe 0 12 i (by decide) (by decide) hi), hAddr]
    exact hEx (12 + i) (by omega))
  obtain ⟨b4, r4, hL4, hS4, _⟩ := rt_carve_word4 r3 (base + 16#32) (fun i hi => by
    rw [hO3 _ (hSubGe 12 16 i (by decide) (by decide) hi),
        hO2 _ (hSubGe 8 16 i (by decide) (by decide) hi),
        hO1 _ (hSubGe 4 16 i (by decide) (by decide) hi),
        hO0 _ (by simpa [BitVec.add_zero] using hSubGe 0 16 i (by decide) (by decide) hi), hAddr]
    exact hEx (16 + i) (by omega))
  exact ⟨b0, b1, b2, b3, b4, r4, ⟨hL0, hL1, hL2, hL3, hL4⟩,
    rt_sep_nest hS0 (rt_sep_nest hS1 (rt_sep_nest hS2 (rt_sep_nest hS3 hS4)))⟩

private theorem rt_owc_zero_of_inv {x : BitVec 32} {dmem : Mem 32}
    (hInv : FiveCoreRealMemInv x dmem) (idx : Nat) (hIdx : idx < 128)
    (hNe58 : idx ≠ 58) (hNe59 : idx ≠ 59) (hNe85 : idx ≠ 85) :
    memLoadU32 dmem (owcAddr idx) 0#32 := by
  have hBytes : ∀ j < 4, dmem.get? (owcAddr idx + BitVec.ofNat 32 j) = some 0 := fun j hj => by
    have hAddr : owcAddr idx + BitVec.ofNat 32 j =
        ONEWAY_START + BitVec.ofNat 32 (32 * idx + j) := by
      unfold owcAddr OWC_STRIDE_BYTES; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [hAddr, hInv.2.2.2.1 (32 * idx + j) (by omega)]
    unfold realOwcByteAt
    have h1 : (32 * idx + j == 32 * 58) = false := beq_false_of_ne (by omega)
    have h2 : (32 * idx + j == 32 * 59) = false := beq_false_of_ne (by omega)
    have h3 : (32 * idx + j == 32 * 85) = false := beq_false_of_ne (by omega)
    rw [h1, h2, h3]; rfl
  unfold memLoadU32
  rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def]
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
    List.mapM_cons, List.mapM_nil, id_eq, Option.pure_def, Option.bind_eq_bind,
    hBytes 0 (by decide), hBytes 1 (by decide), hBytes 2 (by decide), hBytes 3 (by decide),
    Option.bind_some, Option.map_some, List.cons_append, List.nil_append]
  rfl

private theorem rt_fc_vals_of_layout {dmem : Mem 32} (hLay : Bao1xMmioMemLayout dmem)
    (j : Fin secCfgBoot0ToBoot1.fcLen.toNat) :
    memLoadU32 dmem (secCfgBoot0ToBoot1.fcPtr + BitVec.ofNat 32 (4 * j.val))
      (boot0U32At (0x14dbc + 4 * j.val)) := by
  have hLt : j.val < 2 := j.isLt
  have hFit : 0x14dbc + 4 * j.val + 4 ≤ bao1xBoot0Size := by unfold bao1xBoot0Size; omega
  have hAddr : secCfgBoot0ToBoot1.fcPtr + BitVec.ofNat 32 (4 * j.val) =
      BOOT0_START + BitVec.ofNat 32 (0x14dbc + 4 * j.val) := by
    have hPtr : secCfgBoot0ToBoot1.fcPtr = BOOT0_START + BitVec.ofNat 32 0x14dbc := by decide
    rw [hPtr, BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [hAddr]
  exact hLay.2.2.2 (0x14dbc + 4 * j.val) hFit

private theorem rt_isCryptoPcB_ne (p : BitVec 32) (h : isCryptoPcB p = true) :
    p ≠ 0x6000_ad70#32 ∧ p ≠ 0x6000_b66a#32 ∧ p ≠ 0x6000_22cc#32 ∧ p ≠ 0x6000_0458#32 := by
  unfold isCryptoPcB at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨fun he => by rw [he] at h; revert h; decide,
          fun he => by rw [he] at h; revert h; decide,
          fun he => by rw [he] at h; revert h; decide,
          fun he => by rw [he] at h; revert h; decide⟩

private theorem rt_normalReturn_of_crypto {env : MmioEnv 32} {n : Nat}
    {entryPc retPc : BitVec 32} {stCall stRet : MmioState 32}
    (hNe : retPc ≠ entryPc)
    (hEntry : stCall.mach.pc = pc64 entryPc)
    (hRa : stCall.mach.data.regs.get .ra = retPc)
    (hRet : stRet.mach.pc = pc64 retPc)
    (hMt : stCall.mach.data.csrs.mtvec = 0x6000_22ce#32)
    (hRetNeMt : retPc ≠ 0x6000_22cc#32)
    (hRetNe : ∀ p, isCryptoPcB p = true → p ≠ retPc)
    (hAv : Boot0StepsAvoids env (fun p => isCryptoPcB p = true) n stCall stRet) :
    NormalReturnSteps env n entryPc retPc stCall stRet := by
  have hPos : n > 0 := by
    by_cases h0 : n = 0
    · subst h0
      have hStEq : stRet = stCall := MmioByteSteps.deterministic hAv.1 (.refl (cfg := bao1xCfg) _)
      subst hStEq
      have hEq : entryPc = retPc := by
        have h1 := congrArg (fun x => x.toBitVec.setWidth 32) (hEntry.symm.trans hRet)
        simpa [pc32_pc64] using h1
      exact absurd hEq.symm hNe
    · omega
  have hMtMask : stCall.mach.data.csrs.mtvec &&& ~~~3#32 = 0x6000_22cc#32 := by rw [hMt]; decide
  refine ⟨hPos, hNe, hEntry, hRa, hRet, hAv.1, by rw [hMtMask]; exact hRetNeMt.symm, ?_⟩
  intro k hk sk hSk
  have hCr := hAv.2 k hk sk hSk
  have hNes := rt_isCryptoPcB_ne (pc32 sk) hCr
  have hPcEq : ∀ (q : BitVec 32), pc32 sk ≠ q → sk.mach.pc ≠ pc64 q := fun q hnq hEq =>
    hnq (by unfold pc32; rw [hEq, pc32_pc64])
  rw [hMtMask]
  exact ⟨hPcEq retPc (hRetNe _ hCr), hPcEq _ hNes.2.2.1, hPcEq _ hNes.2.2.1, hPcEq _ hNes.2.2.2⟩

private theorem rt_p2AvoidExcept_noMtvec (p : BitVec 32)
    (h : p2AvoidExcept 0x6000_44b4#32 p = true) :
    p ≠ 0x6000_0450#32 ∧ p ≠ 0x6000_3684#32 := by
  unfold p2AvoidExcept at h
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with rfl | hP2
  · exact ⟨by decide, by decide⟩
  · exact p2AvoidAll_imp_noMtvec hP2

private theorem rt_valSafePc_noMtvec (p : BitVec 32) (h : ValSafePc p) :
    p ≠ 0x6000_0450#32 ∧ p ≠ 0x6000_3684#32 := ⟨h.2.1, h.2.2⟩

private theorem rt_firstReturn_of_crypto_noRev {env : MmioEnv 32} {nCall : Nat}
    {retPc : BitVec 32} {stCall stRet : MmioState 32} {P : MmioState 32 → Prop}
    (hAv : Boot0StepsAvoids env (fun p => isCryptoPcB p = true) nCall stCall stRet)
    (hRetPc : stRet.mach.pc = pc64 retPc)
    (hRetNotCr : ∀ p, isCryptoPcB p = true → p ≠ retPc)
    (hNoRev : ∀ m ≥ 1, ∀ s2, Boot0Steps env m stRet s2 → s2.mach.pc = pc64 retPc → ¬ P s2) :
    ∀ k st', Boot0Steps env k stCall st' → st'.mach.pc = pc64 retPc → P st' →
      FirstReturnSteps env k retPc stCall st' := by
  intro k st' hK hPcK hPK
  by_cases hLt : k < nCall
  · exact absurd (by unfold pc32; rw [hPcK, pc32_pc64]) (hRetNotCr _ (hAv.2 k hLt st' hK))
  · by_cases hGt : nCall < k
    · have hSfx := boot0Steps_split_le (show nCall ≤ k by omega) hK hAv.1
      exact absurd hPK (hNoRev (k - nCall) (by omega) st' hSfx hPcK)
    · have hEq : k = nCall := by omega
      subst hEq
      have hStEq : st' = stRet := MmioByteSteps.deterministic hK hAv.1
      subst hStEq
      exact ⟨hAv.1, hRetPc, fun j hj sj hSj hPcJ =>
        hRetNotCr _ (hAv.2 j hj sj hSj) (by unfold pc32; rw [hPcJ, pc32_pc64])⟩

/-! ## 2. Pre-Slot-3 Bundled Witness (`0x6000_0000 → Slot 3 DECOMP`) -/

private structure PreSlot3Witness (x : BitVec 32) where
  w            : EarlyInitTraceWitness earlyEnv x
  envS2        : MmioEnv 32
  hNdS2        : EnvNonDigestEq envS2 fiveCoreBaseEnv
  stDecomp     : MmioState 32
  stRust       : MmioState 32
  stValCall    : MmioState 32
  stSigMagic   : MmioState 32
  stAfterMagic : MmioState 32
  stVer        : MmioState 32
  stAfterVer   : MmioState 32
  stFc         : MmioState 32
  stAfterFc    : MmioState 32
  stTag        : MmioState 32
  stRev        : MmioState 32
  stAfterRev   : MmioState 32
  stRevChk1    : MmioState 32
  stAfterRev1  : MmioState 32
  stRevChk2    : MmioState 32
  stAfterRev2  : MmioState 32
  stFromCall   : MmioState 32
  nD2R         : Nat
  nFcToTag     : Nat
  hTkEarly     : w.stEarlyEnd.tick = 1666159
  hTkDecomp    : stDecomp.tick = 1666159 + 38395
  hTkFromLe    : stDecomp.tick ≤ stFromCall.tick
  hAgEarly     : ∀ t < stDecomp.tick, ∀ a bw, envS2.mmioRead t a bw = earlyEnv.mmioRead t a bw
  hBPre        : Boot0StepsAvoids envS2 (fun p => p2AvoidExcept 0x6000_44b4#32 p = true) 38395
                   w.stEarlyEnd stDecomp
  hPrePosAv    : ∀ j, 0 < j → j < 38395 → ∀ sj, Boot0Steps earlyEnv j w.stEarlyEnd sj →
                   p2AvoidAll (pc32 sj) = true
  hBD2R        : Boot0StepsAvoids envS2 ValSafePc nD2R stDecomp stRust
  hBVal0       : Boot0StepsAvoids envS2 ValSafePc 2 stRust stValCall
  hBVal1       : Boot0StepsAvoids envS2 ValSafePc 1437 stValCall stSigMagic
  hBVal2       : Boot0StepsAvoids envS2 ValSafePc 10 stSigMagic stAfterMagic
  hBVal3       : Boot0StepsAvoids envS2 ValSafePc 1 stAfterMagic stVer
  hBVal4       : Boot0StepsAvoids envS2 ValSafePc 3 stVer stAfterVer
  hBVal5       : Boot0StepsAvoids envS2 ValSafePc 11 stAfterVer stFc
  hBVal6       : Boot0StepsAvoids envS2 ValSafePc 5 stFc stAfterFc
  hBFcToTag    : Boot0StepsAvoids envS2 ValSafePc nFcToTag stAfterFc stTag
  hBTag        : Boot0StepsAvoids envS2 ValSafePc 13 stTag stRev
  hBRev        : Boot0StepsAvoids envS2 ValSafePc 138 stRev stAfterRev
  hBRevTo1     : Boot0StepsAvoids envS2 ValSafePc 108 stAfterRev stRevChk1
  hBRev1       : Boot0StepsAvoids envS2 ValSafePc 2 stRevChk1 stAfterRev1
  hBRev1To2    : Boot0StepsAvoids envS2 ValSafePc 520 stAfterRev1 stRevChk2
  hBRev2       : Boot0StepsAvoids envS2 ValSafePc 1 stRevChk2 stAfterRev2
  hBRev2ToF    : Boot0StepsAvoids envS2 ValSafePc 75 stAfterRev2 stFromCall
  hPcVC        : stValCall.mach.pc = pc64 PC_VALIDATE_IMAGE
  hDmVC        : stValCall.mach.data.dmem = stRust.mach.data.dmem
  hInvRust     : FiveCoreRealMemInv x stRust.mach.data.dmem
  hPcMag       : stSigMagic.mach.pc = pc64 0x6000_a692#32
  hSpMag       : stSigMagic.mach.data.regs.get .sp = 0x611f_f42c#32
  hHdrMag      : MemHasSigHeader stSigMagic.mach.data.dmem (0x611f_f42c#32 + 48#32)
                   vexStage1SigHeader
  hPassMag     : pc32 stAfterMagic = 0x6000_a6ae#32
  hPcVer       : stVer.mach.pc = pc64 0x6000_a6d0#32
  hSpVer       : stVer.mach.data.regs.get .sp = 0x611f_f42c#32
  hHdrVer      : MemHasSigHeader stVer.mach.data.dmem (0x611f_f42c#32 + 48#32) vexStage1SigHeader
  hPassVer     : pc32 stAfterVer = 0x6000_a6da#32
  hPcFc        : stFc.mach.pc = pc64 0x6000_a838#32
  hT0Fc        : stFc.mach.data.regs.get .t0 = secCfgBoot0ToBoot1.fcPtr
  hA1Fc        : stFc.mach.data.regs.get .a1 = vexStage1SigHeader.functionCode
  hA4Fc        : stFc.mach.data.regs.get .a4 = BitVec.ofNat 32 (4 * secCfgBoot0ToBoot1.fcLen.toNat)
  hInvFc       : FiveCoreRealMemInv x stFc.mach.data.dmem
  hFcFirst     : ∀ m < 5, ∀ sm, Boot0Steps envS2 m stFc sm → pc32 sm ≠ 0x6000_a898#32
  hPassFc      : pc32 stAfterFc = 0x6000_a846#32
  hTagPc       : stTag.mach.pc = pc64 0x6000_aa6e#32
  hTagS11      : stTag.mach.data.regs.get .s11 = BOOT0_START + 0xbc#32 + BitVec.ofNat 32 (36 * 3)
  hInvTag      : FiveCoreRealMemInv x stTag.mach.data.dmem
  hRevPc       : stRev.mach.pc = pc64 0x6000_aa94#32
  hRevSp       : stRev.mach.data.regs.get .sp = 0x611f_f42c#32
  hRevS6       : stRev.mach.data.regs.get .s6 = BitVec.ofNat 32 OWC_BOOT0_REV_BASE
  hRevS10      : stRev.mach.data.regs.get .s10 = ONEWAY_START
  hRevK        : memLoadU32 stRev.mach.data.dmem (0x611f_f42c#32 + 400#32) 3#32
  hInvRev      : FiveCoreRealMemInv x stRev.mach.data.dmem
  hRevChk1Pc   : stRevChk1.mach.pc = pc64 0x6000_ac2a#32
  hRevChk1Sp   : stRevChk1.mach.data.regs.get .sp = 0x611f_f42c#32
  hRevChk1Pres : Mem.loadInt stRevChk1.mach.data.dmem (0x611f_f42c#32 + 404#32) 4 =
                   Mem.loadInt stAfterRev.mach.data.dmem (0x611f_f42c#32 + 404#32) 4
  hRevChk1Pass : pc32 stAfterRev1 = 0x6000_ac30#32
  hRevChk2Pc   : stRevChk2.mach.pc = pc64 0x6000_ace6#32
  hRevChk2Pres : stRevChk2.mach.data.regs.get .s0 = stAfterRev.mach.data.regs.get .s0
  hRevChk2Pass : pc32 stAfterRev2 = 0x6000_ad4e#32
  hInvFrom     : FiveCoreRealMemInv x stFromCall.mach.data.dmem
  hMFrom       : FStateMatches stFromCall.tick valSlot3StartSnap stFromCall
  hNs0ToRust   : NonSramEq (fiveCoreRealBootEntryState x).mach.data.dmem stRust.mach.data.dmem
  hNsRustToF   : NonSramEq stRust.mach.data.dmem stFromCall.mach.data.dmem
  hNbEarlyToF  : Boot0NoBioMmio w.stEarlyEnd stFromCall

private theorem rt_lift_av {env0 env1 : MmioEnv 32} {P : BitVec 32 → Prop} {m tLim : Nat}
    {sa sb : MmioState 32}
    (hAg : ∀ t < tLim, ∀ a bw, env1.mmioRead t a bw = env0.mmioRead t a bw)
    (hMip : env1.extMip = env0.extMip)
    (hS : Boot0StepsAvoids env0 P m sa sb) (hLe : sb.tick ≤ tLim) :
    Boot0StepsAvoids env1 P m sa sb :=
  val_boot0StepsAvoids_env_agree_lt hS
    (fun t _ ht => funext fun a => funext fun bw =>
      hAg t (Nat.lt_of_lt_of_le (boot0Steps_tick_eq hS.1 ▸ ht) hLe) a bw)
    (fun t _ _ => congrFun hMip t)

private theorem rt_pre_slot3_trace (x : BitVec 32) : Nonempty (PreSlot3Witness x) := by
  obtain ⟨w⟩ := fiveCore_earlyInit_trace x
  obtain ⟨stDecomp, hBPre, hPrePosAv, hInvDec, hNsPre, hNbPre, hMDec⟩ :=
    fiveCore_sc1_pre_trace x w.hInvEnd w.hSnapEnd
  obtain ⟨envSc1, _nMid, _, stPostSt, hAgSc1, hNdSc1, hBMidAv, hInvPostSt, hNsMid, hNbMid,
      hMPostSt⟩ :=
    fiveCore_sc1_mid_trace x hInvDec hMDec
  obtain ⟨stEr1End, hBEr1, hEr1PosAv, hInvEr1, hNsEr1, hNbEr1, hMEr1⟩ :=
    fiveCore_sc1_erase1_trace envSc1 hNdSc1 hInvPostSt hMPostSt
  obtain ⟨stRust, hBEr2, hInvRust, hNsEr2, hNbEr2, hMRust⟩ :=
    fiveCore_sc1_erase2_trace envSc1 hNdSc1 hInvEr1 hMEr1
  obtain ⟨envS0, _nS0Rest, stValCall, stSigMagic, stAfterMagic, stVer, stAfterVer, stFc, stAfterFc,
      stDec1, hAgS0, hNdS0, hBVal0, hBVal1, hBVal2, hBVal3, hBVal4, hBVal5, hBVal6, hBVal7,
      hPcVC, hDmVC, hPcMag, hSpMag, hHdrMag, hPassMag, hPcVer, hSpVer, hHdrVer, hPassVer,
      hPcFc, hT0Fc, hA1Fc, hA4Fc, hInvFc, hFcFirst0, hPassFc, hInvDec1, hNsS0, hNbS0, hMDec1⟩ :=
    fiveCore_val_slot0_trace envSc1 hNdSc1 hInvRust hMRust
  have hNdS0Base : EnvNonDigestEq envS0 fiveCoreBaseEnv := envNonDigestEq_trans hNdS0 hNdSc1
  obtain ⟨envS1, _nS1, stDec2, hAgS1, hNdS1, hBS1, hInvDec2, hNsS1, hNbS1, hMDec2⟩ :=
    fiveCore_val_slot1_trace envS0 hNdS0Base hInvDec1 hMDec1
  have hNdS1Base : EnvNonDigestEq envS1 fiveCoreBaseEnv := envNonDigestEq_trans hNdS1 hNdS0Base
  obtain ⟨envS2, _nToTag, stTag, stRev, stAfterRev, stRevChk1, stAfterRev1, stRevChk2, stAfterRev2,
      stFromCall, hAgS2, hNdS2, hBS2_0, hBS2_1, hBS2_2, hBS2_3, hBS2_4, hBS2_5, hBS2_6, hBS2_7,
      hTagPc, hTagS11, hInvTag, hRevPc, hRevSp, hRevS6, hRevS10, hRevK, hInvRev,
      hRevChk1Pc, hRevChk1Sp, hRevChk1Pres, hRevChk1Pass,
      hRevChk2Pc, hRevChk2Pres, hRevChk2Pass, hInvFrom, hNsS2, hNbS2, hMFrom⟩ :=
    fiveCore_val_slot2_trace envS1 hNdS1Base hInvDec2 hMDec2
  have hNdS2Base : EnvNonDigestEq envS2 fiveCoreBaseEnv := envNonDigestEq_trans hNdS2 hNdS1Base
  have hBEr1AvSc1 : Boot0StepsAvoids envSc1 ValSafePc 146756 stPostSt stEr1End := by
    refine ⟨hBEr1, fun j hj sj hSj => ?_⟩
    cases j with
    | zero =>
      rw [MmioByteSteps.deterministic hSj (.refl (cfg := bao1xCfg) _)]
      unfold pc32; rw [hMPostSt.2.1, pc32_pc64]; exact ⟨by decide, by decide, by decide⟩
    | succ j' => exact valSafePc_of_p2AvoidAll (hEr1PosAv (j' + 1) (Nat.succ_pos j') hj sj hSj)
  have hBD2R_Sc1 := boot0StepsAvoids_trans hBMidAv
    (boot0StepsAvoids_trans hBEr1AvSc1 (valSafePc_of_boot0StepsAvoids_p2 hBEr2))
  have hBVal07 := boot0StepsAvoids_trans hBVal0 (boot0StepsAvoids_trans hBVal1
    (boot0StepsAvoids_trans hBVal2 (boot0StepsAvoids_trans hBVal3
      (boot0StepsAvoids_trans hBVal4 (boot0StepsAvoids_trans hBVal5
        (boot0StepsAvoids_trans hBVal6 hBVal7))))))
  have hBS2All := boot0StepsAvoids_trans hBS2_0 (boot0StepsAvoids_trans hBS2_1
    (boot0StepsAvoids_trans hBS2_2 (boot0StepsAvoids_trans hBS2_3
      (boot0StepsAvoids_trans hBS2_4 (boot0StepsAvoids_trans hBS2_5
        (boot0StepsAvoids_trans hBS2_6 hBS2_7))))))
  have hTkEarly : w.stEarlyEnd.tick = 1666159 := by
    have h0 := w.hSnapEnd.2.2.1; change w.stEarlyEnd.tick = 0 + 1666159 at h0; simpa using h0
  have hTkPre := boot0Steps_tick_eq hBPre.1
  have hTkD2R := boot0Steps_tick_eq hBD2R_Sc1.1
  have hTkS0 := boot0Steps_tick_eq hBVal07.1
  have hTkS1 := boot0Steps_tick_eq hBS1.1
  have hTkS2 := boot0Steps_tick_eq hBS2All.1
  have hLe_Dec_Rust : stDecomp.tick ≤ stRust.tick := hTkD2R ▸ Nat.le_add_right _ _
  have hLe_Rust_D1 : stRust.tick ≤ stDec1.tick := hTkS0 ▸ Nat.le_add_right _ _
  have hLe_D1_D2 : stDec1.tick ≤ stDec2.tick := hTkS1 ▸ Nat.le_add_right _ _
  have hLe_D2_From : stDec2.tick ≤ stFromCall.tick := hTkS2 ▸ Nat.le_add_right _ _
  have hAgS2_S0 : ∀ t < stDec1.tick, ∀ a bw, envS2.mmioRead t a bw = envS0.mmioRead t a bw :=
    fun t ht a bw => (hAgS2 t (Nat.lt_of_lt_of_le ht hLe_D1_D2) a bw).trans (hAgS1 t ht a bw)
  have hAgS2_Sc1 : ∀ t < stRust.tick, ∀ a bw, envS2.mmioRead t a bw = envSc1.mmioRead t a bw :=
    fun t ht a bw => (hAgS2_S0 t (Nat.lt_of_lt_of_le ht hLe_Rust_D1) a bw).trans (hAgS0 t ht a bw)
  have hAgS2_Early :
      ∀ t < stDecomp.tick, ∀ a bw, envS2.mmioRead t a bw = earlyEnv.mmioRead t a bw :=
    fun t ht a bw =>
      (hAgS2_Sc1 t (Nat.lt_of_lt_of_le ht hLe_Dec_Rust) a bw).trans (hAgSc1 t ht a bw)
  have hMip_Early : envS2.extMip = earlyEnv.extMip :=
    hNdS2Base.1.trans earlyEnv_nonDigestEq.1.symm
  have hMip_Sc1 : envS2.extMip = envSc1.extMip := hNdS2Base.1.trans hNdSc1.1.symm
  have hMip_S0 : envS2.extMip = envS0.extMip := hNdS2Base.1.trans hNdS0Base.1.symm
  have hMip_S1 : envS2.extMip = envS1.extMip := hNdS2Base.1.trans hNdS1Base.1.symm
  have hBPre2 := rt_lift_av hAgS2_Early hMip_Early hBPre (Nat.le_refl _)
  have hBD2R2 := rt_lift_av hAgS2_Sc1 hMip_Sc1 hBD2R_Sc1 (Nat.le_refl _)
  have hTkV7 := boot0Steps_tick_eq hBVal7.1
  have hTkV6 := boot0Steps_tick_eq hBVal6.1; have hTkV5 := boot0Steps_tick_eq hBVal5.1
  have hTkV4 := boot0Steps_tick_eq hBVal4.1; have hTkV3 := boot0Steps_tick_eq hBVal3.1
  have hTkV2 := boot0Steps_tick_eq hBVal2.1; have hTkV1 := boot0Steps_tick_eq hBVal1.1
  have hLe_AF_D1 : stAfterFc.tick ≤ stDec1.tick := hTkV7 ▸ Nat.le_add_right _ _
  have hLe_Fc_D1 : stFc.tick ≤ stDec1.tick :=
    Nat.le_trans (hTkV6 ▸ Nat.le_add_right _ _) hLe_AF_D1
  have hLe_AV_D1 : stAfterVer.tick ≤ stDec1.tick :=
    Nat.le_trans (hTkV5 ▸ Nat.le_add_right _ _) hLe_Fc_D1
  have hLe_V_D1 : stVer.tick ≤ stDec1.tick :=
    Nat.le_trans (hTkV4 ▸ Nat.le_add_right _ _) hLe_AV_D1
  have hLe_AM_D1 : stAfterMagic.tick ≤ stDec1.tick :=
    Nat.le_trans (hTkV3 ▸ Nat.le_add_right _ _) hLe_V_D1
  have hLe_M_D1 : stSigMagic.tick ≤ stDec1.tick :=
    Nat.le_trans (hTkV2 ▸ Nat.le_add_right _ _) hLe_AM_D1
  have hLe_VC_D1 : stValCall.tick ≤ stDec1.tick :=
    Nat.le_trans (hTkV1 ▸ Nat.le_add_right _ _) hLe_M_D1
  have hBVal0_2 := rt_lift_av hAgS2_S0 hMip_S0 hBVal0 hLe_VC_D1
  have hBVal1_2 := rt_lift_av hAgS2_S0 hMip_S0 hBVal1 hLe_M_D1
  have hBVal2_2 := rt_lift_av hAgS2_S0 hMip_S0 hBVal2 hLe_AM_D1
  have hBVal3_2 := rt_lift_av hAgS2_S0 hMip_S0 hBVal3 hLe_V_D1
  have hBVal4_2 := rt_lift_av hAgS2_S0 hMip_S0 hBVal4 hLe_AV_D1
  have hBVal5_2 := rt_lift_av hAgS2_S0 hMip_S0 hBVal5 hLe_Fc_D1
  have hBVal6_2 := rt_lift_av hAgS2_S0 hMip_S0 hBVal6 hLe_AF_D1
  have hBVal7_2 := rt_lift_av hAgS2_S0 hMip_S0 hBVal7 (Nat.le_refl _)
  have hFcFirst2 : ∀ m < 5, ∀ sm, Boot0Steps envS2 m stFc sm → pc32 sm ≠ 0x6000_a898#32 :=
    fun m hm sm hSm => hFcFirst0 m hm sm (boot0Steps_env_agree_lt hSm
      (fun t _ ht => funext fun a => funext fun bw =>
        (hAgS2_S0 t (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le ht
          (hTkV6 ▸ Nat.add_le_add_left (Nat.le_of_lt hm) _)) hLe_AF_D1) a bw).symm)
      (fun t _ _ => (congrFun hMip_S0 t).symm))
  have hBS1_2 := rt_lift_av hAgS2 hMip_S1 hBS1 (Nat.le_refl _)
  have hBVal07_2 := boot0StepsAvoids_trans hBVal0_2 (boot0StepsAvoids_trans hBVal1_2
    (boot0StepsAvoids_trans hBVal2_2 (boot0StepsAvoids_trans hBVal3_2
      (boot0StepsAvoids_trans hBVal4_2 (boot0StepsAvoids_trans hBVal5_2
        (boot0StepsAvoids_trans hBVal6_2 hBVal7_2))))))
  have hNbRustToF := boot0NoBioMmio_trans_steps hBVal07_2.1
    (boot0Steps_trans hBS1_2.1 hBS2All.1) hNbS0
    (boot0NoBioMmio_trans_steps hBS1_2.1 hBS2All.1 hNbS1 hNbS2)
  have hNbD2R := boot0NoBioMmio_trans_steps hBMidAv.1 (boot0Steps_trans hBEr1 hBEr2.1) hNbMid
    (boot0NoBioMmio_trans_steps hBEr1 hBEr2.1 hNbEr1 hNbEr2)
  have hNbEarlyToF := boot0NoBioMmio_trans_steps hBPre2.1
    (boot0Steps_trans hBD2R2.1 (boot0Steps_trans hBVal07_2.1
      (boot0Steps_trans hBS1_2.1 hBS2All.1))) hNbPre
    (boot0NoBioMmio_trans_steps hBD2R2.1
      (boot0Steps_trans hBVal07_2.1 (boot0Steps_trans hBS1_2.1 hBS2All.1)) hNbD2R hNbRustToF)
  exact ⟨
    { w := w, envS2 := envS2, hNdS2 := hNdS2Base, stDecomp := stDecomp, stRust := stRust,
      stValCall := stValCall, stSigMagic := stSigMagic, stAfterMagic := stAfterMagic,
      stVer := stVer, stAfterVer := stAfterVer, stFc := stFc, stAfterFc := stAfterFc,
      stTag := stTag, stRev := stRev, stAfterRev := stAfterRev, stRevChk1 := stRevChk1,
      stAfterRev1 := stAfterRev1, stRevChk2 := stRevChk2, stAfterRev2 := stAfterRev2,
      stFromCall := stFromCall, nD2R := _, nFcToTag := _,
      hTkEarly := hTkEarly, hTkDecomp := by rw [hTkPre, hTkEarly],
      hTkFromLe := Nat.le_trans hLe_Dec_Rust (Nat.le_trans hLe_Rust_D1
        (Nat.le_trans hLe_D1_D2 hLe_D2_From)),
      hAgEarly := hAgS2_Early, hBPre := hBPre2, hPrePosAv := hPrePosAv,
      hBD2R := hBD2R2, hBVal0 := hBVal0_2, hBVal1 := hBVal1_2, hBVal2 := hBVal2_2,
      hBVal3 := hBVal3_2, hBVal4 := hBVal4_2, hBVal5 := hBVal5_2, hBVal6 := hBVal6_2,
      hBFcToTag := boot0StepsAvoids_trans hBVal7_2 (boot0StepsAvoids_trans hBS1_2 hBS2_0),
      hBTag := hBS2_1, hBRev := hBS2_2, hBRevTo1 := hBS2_3, hBRev1 := hBS2_4,
      hBRev1To2 := hBS2_5, hBRev2 := hBS2_6, hBRev2ToF := hBS2_7,
      hPcVC := hPcVC, hDmVC := hDmVC, hInvRust := hInvRust,
      hPcMag := hPcMag, hSpMag := hSpMag, hHdrMag := hHdrMag, hPassMag := hPassMag,
      hPcVer := hPcVer, hSpVer := hSpVer, hHdrVer := hHdrVer, hPassVer := hPassVer,
      hPcFc := hPcFc, hT0Fc := hT0Fc, hA1Fc := hA1Fc, hA4Fc := hA4Fc, hInvFc := hInvFc,
      hFcFirst := hFcFirst2, hPassFc := hPassFc, hTagPc := hTagPc, hTagS11 := hTagS11,
      hInvTag := hInvTag, hRevPc := hRevPc, hRevSp := hRevSp, hRevS6 := hRevS6,
      hRevS10 := hRevS10, hRevK := hRevK, hInvRev := hInvRev, hRevChk1Pc := hRevChk1Pc,
      hRevChk1Sp := hRevChk1Sp, hRevChk1Pres := hRevChk1Pres, hRevChk1Pass := hRevChk1Pass,
      hRevChk2Pc := hRevChk2Pc, hRevChk2Pres := hRevChk2Pres, hRevChk2Pass := hRevChk2Pass,
      hInvFrom := hInvFrom, hMFrom := hMFrom,
      hNs0ToRust := nonSramEq_trans w.hNsEnd (nonSramEq_trans hNsPre
        (nonSramEq_trans hNsMid (nonSramEq_trans hNsEr1 hNsEr2))),
      hNsRustToF := nonSramEq_trans hNsS0 (nonSramEq_trans hNsS1 hNsS2),
      hNbEarlyToF := hNbEarlyToF }⟩

/-! ## 3. Full `0x6000_0000 → 0x6002_0000` Constructive `Boot0FromEntryToBoot1Run` Assembly -/

public section

private theorem rt_secretsWipedStrong_of_extends {l1 l2 : List (MmioEvent 32)}
    (hExt : MmioLogExtends l1 l2) (h : SecretsWipedStrongSpec l1) :
    SecretsWipedStrongSpec l2 := by
  rcases h with ⟨⟨hZ, ⟨vLo, hLo⟩, ⟨vHi, hHi⟩, ⟨vEn, hBit, hEn⟩⟩, hRrc, hAor⟩
  exact ⟨⟨hasMmioEvent_of_extends hExt hZ, ⟨vLo, hasMmioEvent_of_extends hExt hLo⟩,
    ⟨vHi, hasMmioEvent_of_extends hExt hHi⟩, ⟨vEn, hBit, hasMmioEvent_of_extends hExt hEn⟩⟩,
    hasMmioEvent_of_extends hExt hRrc, hasOrderedMmio_of_extends hExt hAor⟩

/-- **ZERO-HYPOTHESIS REAL POR BOOT TRACE (`fiveCore_boot0_real_por_run`, `<= std3`):**
For ANY symbolic RRAM seed `x : BitVec 32`, constructively produces a causal `envFinal` and post-
`jump_to` state `stBoot1` (`pc = 0x6002_0000`) together with a complete `Boot0FromEntryToBoot1Run`
executing all `22.3M+` instructions of `v0.10.0` `bao1x-boot0.img` from POR reset `0x6000_0000`,
verifying the real `dev.key` RFC 8032 Ed25519ph signature on `vexStage1Bytes`, running developer
`erase_secrets` (`SecretsWipedStrongSpec`), and landing at `BOOT1_START` with zero BIO MMIO! -/
theorem fiveCore_boot0_real_por_run (x : BitVec 32) :
    ∃ (envFinal : MmioEnv 32) (stBoot1 : MmioState 32)
      (hRun : Boot0FromEntryToBoot1Run envFinal x (fiveCoreRealBootEntryState x) stBoot1),
      hRun.hdr = vexStage1SigHeader ∧
      SecretsWipedStrongSpec stBoot1.mmioLog ∧
      SecretsWipedSpec stBoot1.mmioLog := by
  obtain ⟨p⟩ := rt_pre_slot3_trace x
  rcases fiveCore_val_slot3_and_erase3_trace p.envS2 p.hNdS2 p.hInvFrom p.hMFrom with
    ⟨envFinal, nFrom, nSig, stFromRet, stVkChk, stAfterVk, stLen, stAfterLen, stAad, stAfterAad,
     stSigCall, stSigRet, stSigBr, stAcc, stAfterAcc, stPost, stAfterPost, stJt, stAfterJt,
     stArb, stAfterArb, stPack, stAfterPack, stValRet, stAfterDisc, stAfterGuard, stAfterDevChk,
     stAfterErase, stSkip, stBoot1, hS3⟩
  -- Unpack Slot 3 conjuncts in small O(1) groups (avoids O(N^2) single giant obtain)
  rcases hS3 with ⟨hAgF, hNdF0, hBDecAvF, _hLDec, hPcFrom, hSpFrom, hRaFrom, hA0From, hA1From,
    hPk3, hPcDecRet, hTagDec, hFromPt, hFromNoRev, hBVkToLen, hBVk1F, hPcVkChk, hS4VkChk, hBVk2F,
    hPcAfterVk, hBVk3ToLen, hLenPc, hLenSp, hLenMax, hLenVal, hBLen, hLenPass, hBLenToAad,
    hAadPc, hAadSp, hAadMem, hBAad, hAadPass, hBAadToSig, hS3b⟩
  rcases hS3b with ⟨hPcSigCall, hSpSigCall, hRaSigCall, hA0SigCall, hA1SigCall, hA2SigCall,
    hInvSigCall, hVkPh, hSigPh, hHasherHolds, hBPhAv, hPcPhRet, hPhNoRev, hChCon,
    hBG0, hPcSigBr, hBG1, hPcAcc, hS0Acc, hBG2, hBG3, hPcPost, hS5Post, hBG4, hPcAfterPost,
    hBG5, hPcJt, hSpJt, hInvJt, hFcJt, hBG6, hBG7, hS3c⟩
  rcases hS3c with ⟨hPcArb, hSpArb, hS5Arb, hHdrArb, hBG8, hPcAfterArb, hBG9, hPcPack, hInvPack,
    hSpPack, hS2Pack, hS4Pack, hS6Pack, hS11Pack, hPkPack, hBG10, hBG11, hRetDmem, hPcValRet,
    hSpValRet, hBDisc, hBGuard, hBDev, hErRun, hBSkip, hBJump, hPcSkip, hLaySkip, hSpSkip,
    hUseSkip, hS3Skip, hS4Skip, hBPostSafe, hPcBoot1, hInvBoot1, hNsS3, hNbS3⟩
  have hNdF : EnvNonDigestEq envFinal fiveCoreBaseEnv := envNonDigestEq_trans hNdF0 p.hNdS2
  have hMipF_S2 : envFinal.extMip = p.envS2.extMip := hNdF0.1
  have hMipF_Early : envFinal.extMip = earlyEnv.extMip :=
    hNdF.1.trans earlyEnv_nonDigestEq.1.symm
  have hAgF_Early :
      ∀ t < p.stDecomp.tick, ∀ a bw, envFinal.mmioRead t a bw = earlyEnv.mmioRead t a bw :=
    fun t ht a bw => (hAgF t (Nat.lt_of_lt_of_le ht p.hTkFromLe) a bw).trans (p.hAgEarly t ht a bw)
  -- Lift PreSlot3 steps causally from p.envS2 to envFinal
  have hLe_R2F : p.stAfterRev2.tick ≤ p.stFromCall.tick :=
    boot0Steps_tick_eq p.hBRev2ToF.1 ▸ Nat.le_add_right _ _
  have hLe_C2 : p.stRevChk2.tick ≤ p.stFromCall.tick :=
    Nat.le_trans (boot0Steps_tick_eq p.hBRev2.1 ▸ Nat.le_add_right _ _) hLe_R2F
  have hLe_R1 : p.stAfterRev1.tick ≤ p.stFromCall.tick :=
    Nat.le_trans (boot0Steps_tick_eq p.hBRev1To2.1 ▸ Nat.le_add_right _ _) hLe_C2
  have hLe_C1 : p.stRevChk1.tick ≤ p.stFromCall.tick :=
    Nat.le_trans (boot0Steps_tick_eq p.hBRev1.1 ▸ Nat.le_add_right _ _) hLe_R1
  have hLe_AR : p.stAfterRev.tick ≤ p.stFromCall.tick :=
    Nat.le_trans (boot0Steps_tick_eq p.hBRevTo1.1 ▸ Nat.le_add_right _ _) hLe_C1
  have hLe_Rv : p.stRev.tick ≤ p.stFromCall.tick :=
    Nat.le_trans (boot0Steps_tick_eq p.hBRev.1 ▸ Nat.le_add_right _ _) hLe_AR
  have hLe_Tg : p.stTag.tick ≤ p.stFromCall.tick :=
    Nat.le_trans (boot0Steps_tick_eq p.hBTag.1 ▸ Nat.le_add_right _ _) hLe_Rv
  have hLe_AF : p.stAfterFc.tick ≤ p.stFromCall.tick :=
    Nat.le_trans (boot0Steps_tick_eq p.hBFcToTag.1 ▸ Nat.le_add_right _ _) hLe_Tg
  have hLe_Fc : p.stFc.tick ≤ p.stFromCall.tick :=
    Nat.le_trans (boot0Steps_tick_eq p.hBVal6.1 ▸ Nat.le_add_right _ _) hLe_AF
  have hLe_AV : p.stAfterVer.tick ≤ p.stFromCall.tick :=
    Nat.le_trans (boot0Steps_tick_eq p.hBVal5.1 ▸ Nat.le_add_right _ _) hLe_Fc
  have hLe_V : p.stVer.tick ≤ p.stFromCall.tick :=
    Nat.le_trans (boot0Steps_tick_eq p.hBVal4.1 ▸ Nat.le_add_right _ _) hLe_AV
  have hLe_AM : p.stAfterMagic.tick ≤ p.stFromCall.tick :=
    Nat.le_trans (boot0Steps_tick_eq p.hBVal3.1 ▸ Nat.le_add_right _ _) hLe_V
  have hLe_M : p.stSigMagic.tick ≤ p.stFromCall.tick :=
    Nat.le_trans (boot0Steps_tick_eq p.hBVal2.1 ▸ Nat.le_add_right _ _) hLe_AM
  have hLe_VC : p.stValCall.tick ≤ p.stFromCall.tick :=
    Nat.le_trans (boot0Steps_tick_eq p.hBVal1.1 ▸ Nat.le_add_right _ _) hLe_M
  have hLe_Rs : p.stRust.tick ≤ p.stFromCall.tick :=
    Nat.le_trans (boot0Steps_tick_eq p.hBVal0.1 ▸ Nat.le_add_right _ _) hLe_VC
  have hBPreF := rt_lift_av hAgF hMipF_S2 p.hBPre p.hTkFromLe
  have hBD2RF := rt_lift_av hAgF hMipF_S2 p.hBD2R hLe_Rs
  have hBVal0F := rt_lift_av hAgF hMipF_S2 p.hBVal0 hLe_VC
  have hBVal1F := rt_lift_av hAgF hMipF_S2 p.hBVal1 hLe_M
  have hBVal2F := rt_lift_av hAgF hMipF_S2 p.hBVal2 hLe_AM
  have hBVal3F := rt_lift_av hAgF hMipF_S2 p.hBVal3 hLe_V
  have hBVal4F := rt_lift_av hAgF hMipF_S2 p.hBVal4 hLe_AV
  have hBVal5F := rt_lift_av hAgF hMipF_S2 p.hBVal5 hLe_Fc
  have hBVal6F := rt_lift_av hAgF hMipF_S2 p.hBVal6 hLe_AF
  have hBFcToTagF := rt_lift_av hAgF hMipF_S2 p.hBFcToTag hLe_Tg
  have hBTagF := rt_lift_av hAgF hMipF_S2 p.hBTag hLe_Rv
  have hBRevF := rt_lift_av hAgF hMipF_S2 p.hBRev hLe_AR
  have hBRevTo1F := rt_lift_av hAgF hMipF_S2 p.hBRevTo1 hLe_C1
  have hBRev1F := rt_lift_av hAgF hMipF_S2 p.hBRev1 hLe_R1
  have hBRev1To2F := rt_lift_av hAgF hMipF_S2 p.hBRev1To2 hLe_C2
  have hBRev2F := rt_lift_av hAgF hMipF_S2 p.hBRev2 hLe_R2F
  have hBRev2ToFF := rt_lift_av hAgF hMipF_S2 p.hBRev2ToF (Nat.le_refl _)
  have hFcFirstF : ∀ m < 5, ∀ sm, Boot0Steps envFinal m p.stFc sm → pc32 sm ≠ 0x6000_a898#32 :=
    fun m hm sm hSm => p.hFcFirst m hm sm (boot0Steps_env_agree_lt hSm
      (fun t _ ht => funext fun a => funext fun bw =>
        (hAgF t (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le ht
          (boot0Steps_tick_eq p.hBVal6.1 ▸ Nat.add_le_add_left (Nat.le_of_lt hm) _)) hLe_AF)
          a bw).symm)
      (fun t _ _ => (congrFun hMipF_S2 t).symm))
  -- Compose ValSafePc chains
  have hBRustToFrom := boot0StepsAvoids_trans hBVal0F (boot0StepsAvoids_trans hBVal1F
    (boot0StepsAvoids_trans hBVal2F (boot0StepsAvoids_trans hBVal3F
      (boot0StepsAvoids_trans hBVal4F (boot0StepsAvoids_trans hBVal5F
        (boot0StepsAvoids_trans hBVal6F (boot0StepsAvoids_trans hBFcToTagF
          (boot0StepsAvoids_trans hBTagF (boot0StepsAvoids_trans hBRevF
            (boot0StepsAvoids_trans hBRevTo1F (boot0StepsAvoids_trans hBRev1F
              (boot0StepsAvoids_trans hBRev1To2F
                (boot0StepsAvoids_trans hBRev2F hBRev2ToFF)))))))))))))
  have hBDecompToFrom := boot0StepsAvoids_trans hBD2RF hBRustToFrom
  have hBFromToSig := boot0StepsAvoids_trans (valSafePc_of_boot0StepsAvoids_crypto hBDecAvF)
    (boot0StepsAvoids_trans hBVkToLen (boot0StepsAvoids_trans hBLen
      (boot0StepsAvoids_trans hBLenToAad (boot0StepsAvoids_trans hBAad hBAadToSig))))
  have hBSigToBoot1 := boot0StepsAvoids_trans (valSafePc_of_boot0StepsAvoids_crypto hBPhAv)
    hBPostSafe
  have hBFromToBoot1 := boot0StepsAvoids_trans hBFromToSig hBSigToBoot1
  obtain ⟨nD2B, hBD2B⟩ : ∃ n, Boot0StepsAvoids envFinal ValSafePc n p.stDecomp stBoot1 :=
    ⟨_, boot0StepsAvoids_trans hBDecompToFrom hBFromToBoot1⟩
  -- Construct EarlyInitGlueRun & boot0EarlyInitEndState = p.w.stEarlyEnd
  have hPost : Boot0Steps envFinal (38395 + nD2B) p.w.stEarlyEnd stBoot1 :=
    boot0Steps_trans hBPreF.1 hBD2B.1
  have hPostAv : ∀ j, 0 < j → j ≤ 38395 + nD2B → ∀ sj,
      Boot0Steps envFinal j p.w.stEarlyEnd sj → earlyAvoidAll (pc32 sj) = true := by
    intro j hj1 hjLe sj hSj
    by_cases h1 : j < 38395
    · have hSjE : Boot0Steps earlyEnv j p.w.stEarlyEnd sj :=
        boot0Steps_env_agree_lt hSj
          (fun t _ ht => funext fun a => funext fun bw =>
            (hAgF_Early t (p.hTkDecomp ▸ p.hTkEarly ▸ Nat.lt_of_lt_of_le ht
              (Nat.add_le_add_left (Nat.le_of_lt h1) _)) a bw).symm)
          (fun t _ _ => (congrFun hMipF_Early t).symm)
      exact p2AvoidAll_imp_earlyAvoidAll (p.hPrePosAv j hj1 h1 sj hSjE)
    · by_cases hEq : j = 38395 + nD2B
      · subst hEq
        rw [MmioByteSteps.deterministic hSj hPost]; unfold pc32; rw [hPcBoot1, pc32_pc64]; decide
      · exact (hBD2B.2 (j - 38395) (by omega) sj
          (boot0Steps_split_le (Nat.le_of_not_lt h1) hSj hBPreF.1)).1
  obtain ⟨hGlue, hEqEnd, hEarlySteps⟩ :=
    fiveCore_earlyInitGlueRun p.w hNdF
      (fun t ht a bw => hAgF_Early t (p.hTkDecomp ▸ Nat.lt_of_lt_of_le ht (Nat.le_add_right _ _))
        a bw)
      hPost hPostAv hPcBoot1
  -- Propagate mtvec = 0x6000_22ce#32 to p.stFromCall and stSigCall
  have hC_Early : p.w.stEarlyEnd.mach.pc = pc64 (pc32 p.w.stEarlyEnd) := by
    unfold pc32; rw [p.w.hSnapEnd.2.1, pc32_pc64]
  obtain ⟨hC_Dec, hMt_Dec⟩ :=
    boot0StepsAvoids_preserves_mtvec rt_p2AvoidExcept_noMtvec hC_Early hBPreF
  obtain ⟨hC_From, hMt_From⟩ :=
    boot0StepsAvoids_preserves_mtvec rt_valSafePc_noMtvec hC_Dec hBDecompToFrom
  obtain ⟨_, hMt_Sig⟩ :=
    boot0StepsAvoids_preserves_mtvec rt_valSafePc_noMtvec hC_From hBFromToSig
  have hMtFromEq : p.stFromCall.mach.data.csrs.mtvec = 0x6000_22ce#32 :=
    hMt_From.trans (hMt_Dec.trans p.w.hMtvecEnd)
  have hMtSigEq : stSigCall.mach.data.csrs.mtvec = 0x6000_22ce#32 :=
    hMt_Sig.trans hMtFromEq
  -- Build ValidLeafCallFrame & NormalReturnSteps for DECOMP and VERIFY_PH
  have hFromFrame : ValidLeafCallFrame p.stFromCall 0x6000_ad70#32 LEAF_STACK_BYTES :=
    ⟨p.hInvFrom.1, p.hInvFrom.2.1, by rw [hSpFrom]; decide,
     by rw [hSpFrom]; decide, by rw [hSpFrom]; decide, by rw [hMtFromEq]; decide⟩
  have hFromNorm : NormalReturnSteps envFinal nFrom PC_VERIFYING_KEY_NEW 0x6000_ad70#32
      p.stFromCall stFromRet :=
    rt_normalReturn_of_crypto (by decide) hPcFrom hRaFrom hPcDecRet hMtFromEq (by decide)
      (fun q hq => (rt_isCryptoPcB_ne q hq).1) hBDecAvF
  have hSigFrame : ValidLeafCallFrame stSigCall 0x6000_b66a#32 LEAF_STACK_BYTES :=
    ⟨hInvSigCall.1, hInvSigCall.2.1, by rw [hSpSigCall]; decide,
     by rw [hSpSigCall]; decide, by rw [hSpSigCall]; decide, by rw [hMtSigEq]; decide⟩
  have hSigNorm : NormalReturnSteps envFinal nSig PC_VERIFY_PREHASHED 0x6000_b66a#32
      stSigCall stSigRet :=
    rt_normalReturn_of_crypto (by decide) hPcSigCall hRaSigCall hPcPhRet hMtSigEq (by decide)
      (fun q hq => (rt_isCryptoPcB_ne q hq).2.1) hBPhAv
  -- Carve SRAM framing for revocation slot & sret packaging
  obtain ⟨bRevSlot, rRev, hRevSlotLen, hRevSlotSep⟩ :=
    rt_carve_sram_word4 p.hInvRev.2.1 (0x611f_f42c#32 + 404#32) ⟨by decide, by decide⟩
  obtain ⟨b0, b1, b2, b3, b4, rPack, hPackLens, hPackSep⟩ :=
    rt_carve_sram_5words hInvPack.2.1 (0x611f_f9cc#32 + 1320#32) ⟨by decide, by decide⟩
  have hInvVal : FiveCoreRealMemInv x p.stValCall.mach.data.dmem := p.hDmVC ▸ p.hInvRust
  -- Assemble ValidateImageRun & RustEntryBootRun
  let valRun : ValidateImageRun envFinal secCfgBoot0ToBoot1 vexStage1SigHeader
      0x611f_f42c#32 (0x611f_f9cc#32 + 1320#32) 0x6000_5c2a#32
      p.stValCall.mach.data.dmem p.stValCall stValRet :=
    { cfgValid := Or.inr (Or.inl rfl),
      entryPc := p.hPcVC, retPcEq := hPcValRet, layout0 := hInvVal.1,
      spAl := by decide, sretAl := by decide,
      stSigMagic := p.stSigMagic, stAfterMagic := p.stAfterMagic,
      stVer := p.stVer, stAfterVer := p.stAfterVer,
      stFc := p.stFc, stAfterFc := p.stAfterFc,
      stTag := p.stTag, stAfterTag := p.stRev,
      stRev := p.stRev, stAfterRev := p.stAfterRev,
      stRevChk1 := p.stRevChk1, stAfterRev1 := p.stAfterRev1,
      stRevChk2 := p.stRevChk2, stAfterRev2 := p.stAfterRev2,
      stFromCall := p.stFromCall, stFromRet := stFromRet,
      stVkChk := stVkChk, stAfterVk := stAfterVk,
      stLen := stLen, stAfterLen := stAfterLen,
      stAad := stAad, stAfterAad := stAfterAad,
      stSigCall := stSigCall, stSigRet := stSigRet, stSigBr := stSigBr,
      stAcc := stAcc, stAfterAcc := stAfterAcc,
      stPost := stPost, stAfterPost := stAfterPost,
      stJt := stJt, stAfterJt := stAfterJt,
      stArb := stArb, stAfterArb := stAfterArb,
      stPack := stPack, stAfterPack := stAfterPack,
      k := ⟨3, by decide⟩, vPri := 0#32, vDup := 0#32,
      bRevSlot := bRevSlot, Rrev := Eq rRev, disc := 1#32, arbVal := 1#32,
      b0 := b0, b1 := b1, b2 := b2, b3 := b3, b4 := b4, Rpack := Eq rPack,
      hToMagic := ⟨1437, hBVal1F.1⟩, hMagicToVer := ⟨1, hBVal3F.1⟩,
      hVerToFc := ⟨11, hBVal5F.1⟩, hFcToTag := ⟨p.nFcToTag, hBFcToTagF.1⟩,
      hTagToRev := ⟨0, .refl (cfg := bao1xCfg) _⟩, hRevToChk1 := ⟨108, hBRevTo1F.1⟩,
      hChk1ToChk2 := ⟨520, hBRev1To2F.1⟩, hChk2ToFrom := ⟨75, hBRev2ToFF.1⟩,
      hFromToVk := ⟨479, hBVk1F⟩, hVkToLen := ⟨1412, hBVk3ToLen⟩,
      hLenToAad := ⟨1420, hBLenToAad.1⟩, hSigBrToAcc := ⟨548, hBG1⟩,
      hAccToPost := ⟨459, hBG3⟩, hPostToJt := ⟨594, hBG5⟩,
      hJtToArb := ⟨24, hBG7⟩, hArbToPack := ⟨4, hBG9⟩, hPackToRet := ⟨15, hBG11⟩,
      hMagicPc := p.hPcMag, hMagicSp := p.hSpMag, hMagicSig := p.hHdrMag,
      hMagicSteps := hBVal2F.1, hMagicPass := p.hPassMag,
      hVerPc := p.hPcVer, hVerSp := p.hSpVer, hVerSig := p.hHdrVer,
      hVerSteps := hBVal4F.1, hVerPass := p.hPassVer,
      nFc := 5, fcVals := fun j => boot0U32At (0x14dbc + 4 * j.val),
      hFcPc := p.hPcFc, hFcT0 := p.hT0Fc, hFcA1 := p.hA1Fc, hFcA4 := p.hA4Fc,
      hFcVals := fun j => ⟨rt_fc_vals_of_layout p.hInvFc.1 j, rt_fc_vals_of_layout hInvVal.1 j⟩,
      hFcSteps := hBVal6F.1, hFcFirstExit := hFcFirstF, hFcPass := p.hPassFc,
      hTagPc := p.hTagPc, hTagS11 := p.hTagS11, hTagLayout := p.hInvTag.1,
      hTagSteps := hBTagF.1, hTagPass := by unfold pc32; rw [p.hRevPc, pc32_pc64],
      hRevPc := p.hRevPc, hRevSp := p.hRevSp, hRevS6 := p.hRevS6, hRevS10 := p.hRevS10,
      hRevK := p.hRevK, hRevSlotSep := hRevSlotSep, hRevSlotLen := hRevSlotLen,
      hRevPri := ⟨rt_owc_zero_of_inv p.hInvRev 127 (by decide) (by decide) (by decide) (by decide),
                  rt_owc_zero_of_inv hInvVal 127 (by decide) (by decide) (by decide) (by decide)⟩,
      hRevDup := ⟨rt_owc_zero_of_inv p.hInvRev 79 (by decide) (by decide) (by decide) (by decide),
                  rt_owc_zero_of_inv hInvVal 79 (by decide) (by decide) (by decide) (by decide)⟩,
      hRevSteps := hBRevF.1,
      hRevChk1Pc := p.hRevChk1Pc, hRevChk1Sp := p.hRevChk1Sp, hRevChk1Pres := p.hRevChk1Pres,
      hRevChk1Stp := hBRev1F.1, hRevChk1Pass := p.hRevChk1Pass,
      hRevChk2Pc := p.hRevChk2Pc, hRevChk2Pres := p.hRevChk2Pres,
      hRevChk2Stp := hBRev2F.1, hRevChk2Pass := p.hRevChk2Pass,
      nFrom := nFrom, hFromFrame := hFromFrame, hFromSp := hSpFrom, hFromNorm := hFromNorm,
      hFromA0 := hA0From, hFromA1 := hA1From, hFromPk := hPk3, hFromDisc := hTagDec,
      hFromPoint := fun _ => hFromPt,
      hVkChkPc := hPcVkChk, hVkChkS4 := hS4VkChk, hVkChkStp := hBVk2F, hVkChkPass := hPcAfterVk,
      hLenPc := hLenPc, hLenSp := hLenSp, hLenMax := hLenMax, hLenVal := hLenVal,
      hLenSteps := hBLen.1, hLenPass := hLenPass,
      nSig := nSig, hAadPc := hAadPc, hAadSp := hAadSp, hAadMem := hAadMem,
      hAadSteps := hBAad.1,
      hSigBranch := Or.inl ⟨hAadPass, ⟨510, hBAadToSig.1⟩,
        ⟨vexStage1SignedPayloadBytes, vexStage1SignedPayloadBytes_length,
         vexStage1_signedPayload_memReadsBytes hInvVal.2.2.1, hHasherHolds, hChCon⟩,
        hSigFrame, hSpSigCall, hSigNorm, hA0SigCall, hA1SigCall, hA2SigCall,
        hVkPh, hSigPh, hBG0, hPcSigBr⟩,
      hAccPc := hPcAcc, hAccS0 := hS0Acc, hAccSteps := hBG2,
      hPostPc := hPcPost, hPostS5 := hS5Post, hPostSteps := hBG4, hPostPass := hPcAfterPost,
      hJtPc := hPcJt, hJtSp := hSpJt, hJtLayout := hInvJt.1, hJtFc := hFcJt, hJtSteps := hBG6,
      hArbPc := hPcArb, hArbSp := hSpArb, hArbS5 := hS5Arb, hArbSig := hHdrArb,
      hArbSteps := hBG8, hArbPass := hPcAfterArb,
      hPackPc := hPcPack, hPackLayout := hInvPack.1, hPackSp := hSpPack, hPackS2 := hS2Pack,
      hPackS4 := hS4Pack, hPackS6 := hS6Pack, hPackS11 := hS11Pack, hPackPkBase := hPkPack,
      hPackSep := hPackSep, hPackLens := hPackLens, hPackSteps := hBG10, hRetDmem := hRetDmem }
  let rustRun : RustEntryBootRun envFinal secCfgBoot0ToBoot1 vexStage1SigHeader
      0x611f_f9cc#32 0x611f_f42c#32 p.stValCall.mach.data.dmem p.stRust stBoot1 :=
    { cfgBoot := Or.inl rfl, spMainAl := by decide,
      stValCall := p.stValCall, stValRet := stValRet,
      stAfterDisc := stAfterDisc, stAfterGuard := stAfterGuard,
      stAfterDevChk := stAfterDevChk, stSkip := stSkip,
      valRun := valRun, hToVal := ⟨2, hBVal0F.1⟩, hValRetSp := hSpValRet,
      hDiscSteps := hBDisc, hGuardSteps := hBGuard,
      hPolicyArm := Or.inl ⟨rfl, hBDev, stAfterErase, hErRun, ⟨1125, hBSkip⟩⟩,
      useSkip := 1#32, hSkipPc := hPcSkip, hSkipLayout := hLaySkip, hSkipSp := hSpSkip,
      hSkipFlag := hUseSkip, hSkipS3 := hS3Skip, hSkipS4 := hS4Skip, hSkipToEnd := hBJump }
  -- Chain NonSramEq, Boot0NoBioMmio & FirstReturnSteps
  have hNs0ToBoot1 := nonSramEq_trans p.hNs0ToRust (nonSramEq_trans p.hNsRustToF hNsS3)
  have hNbEarlyToBoot1 := boot0NoBioMmio_trans_steps
    (boot0Steps_trans hBPreF.1 hBDecompToFrom.1) hBFromToBoot1.1 p.hNbEarlyToF hNbS3
  have hNb0ToBoot1 := boot0NoBioMmio_trans_steps hEarlySteps
    (boot0Steps_trans (boot0Steps_trans hBPreF.1 hBDecompToFrom.1) hBFromToBoot1.1)
    p.w.hNoBioEnd hNbEarlyToBoot1
  have hFromFirst : ∀ k st', Boot0Steps envFinal k p.stFromCall st' →
      st'.mach.pc = pc64 0x6000_ad70#32 → st'.mmioLog = p.stFromCall.mmioLog →
      FirstReturnSteps envFinal k 0x6000_ad70#32 p.stFromCall st' :=
    rt_firstReturn_of_crypto_noRev hBDecAvF hPcDecRet
      (fun q hq => (rt_isCryptoPcB_ne q hq).1) hFromNoRev
  have hPhFirst : ∀ k st', Boot0Steps envFinal k stSigCall st' →
      st'.mach.pc = pc64 0x6000_b66a#32 →
      FirstReturnSteps envFinal k 0x6000_b66a#32 stSigCall st' := fun k st' hK hPcK =>
    rt_firstReturn_of_crypto_noRev (P := fun _ => True) hBPhAv hPcPhRet
      (fun q hq => (rt_isCryptoPcB_ne q hq).2.1)
      (fun m hm s2 hS2 hPc2 _ => hPhNoRev m hm s2 hS2 hPc2) k st' hK hPcK trivial
  have hWipeStrong : SecretsWipedStrongSpec stBoot1.mmioLog :=
    rt_secretsWipedStrong_of_extends
      (MmioByteSteps.log_extends (boot0Steps_trans hBSkip hBJump))
      (hErRun.elim fun hEr =>
        (bao1xBoot0_erase_secrets_sound envFinal stAfterDevChk stAfterErase hEr).2.1)
  exact ⟨envFinal, stBoot1,
    { hPc0 := rfl,
      hLayout0 := (fiveCoreRealBootDmem_inv x).1.1,
      hSram0 := (fiveCoreRealBootDmem_inv x).1.2.1,
      hDuart := fiveCoreEnv_duartReady hNdF,
      hTimer := fiveCoreEnv_timer0Pending hNdF,
      hPllLock := fiveCoreEnv_pllLock hNdF,
      hHashLive := fiveCoreEnv_combohashDone hNdF,
      earlyRun := hGlue, stRust := p.stRust,
      hToRust := hEqEnd.symm ▸ ⟨_, boot0Steps_trans hBPreF.1 hBD2RF.1⟩,
      hdr := vexStage1SigHeader, spMain := 0x611f_f9cc#32, spVal := 0x611f_f42c#32,
      dmemVal := p.stValCall.mach.data.dmem,
      hHdr0 := (fiveCoreRealBootDmem_inv x).2.1,
      hNsVal := p.hDmVC ▸ p.hNs0ToRust, hNsBoot1 := hNs0ToBoot1,
      rustRun := rustRun, hValDmem := rfl, hCallerFrame := ⟨by decide, by decide⟩,
      hMsgNoWrap := fun h => absurd rfl h,
      hFromFirstRet := fun _ k st' hK hPcK hLogK _ => hFromFirst k st' hK hPcK hLogK,
      hPhFirstRet := fun _ k st' hK hPcK _ _ => hPhFirst k st' hK hPcK,
      hStFirstRet := fun h => absurd rfl h,
      hNoBio := hNb0ToBoot1, hBoot1Mem := hInvBoot1.2.2.1 },
    rfl, hWipeStrong, secretsWipedSpec_of_strong hWipeStrong⟩

/-- **ZERO-HYPOTHESIS REAL POR 5-CORE END-TO-END THEOREM (`fiveCore_from_boot0_real_por_endToEnd`,
`<= std3`):** For ANY symbolic seed `x : BitVec 32` and arbitrary dirty BIO/bus reset states
(`initRams`, `initLatch`, `initPclkSnap`), constructively discharges `Boot0FromEntryToBoot1Run`
with zero trace or oracle assumptions from literal power-on reset `fiveCoreRealBootEntryState x`
(`pc = 0x6000_0000`) through `v0.10.0` `bao1x-boot0.img` (`early_init`, self-check, `validate_image`
RFC 8032 Ed25519ph slot-3 accept, developer `erase_secrets`, `jump_to(0x6002_0000)`), Vex Stage-1,
and all 4 BIO cores to `VEX_DONE_PC` (`a0 = SRAM[0x6101_0004] = fiveCoreSpec x`), with universal
post-`BOOT1_START` adversarial safety and 4-core necessity. -/
theorem fiveCore_from_boot0_real_por_endToEnd
    (x : BitVec 32)
    (initRams : Vec4 Imem) (initLatch : BitVec 32) (initPclkSnap : PclkSnap) :
    let st0 : MmioState 32 := fiveCoreRealBootEntryState x
    let bus0 : AmbaBusState :=
      { wq := [], next := 0, pclkCtrlEn := 0#4,
        pclkSnap := initPclkSnap, imemLatch := initLatch, restartActive := 0#4 }
    let bio0 : BioSystem :=
      { BioSystem.init with shared := { BioSystem.init.shared with imems := initRams } }
    ∃ (env : MmioEnv 32) (stBoot1 : MmioState 32),
      (st0.mach.pc = pc64 BOOT0_START ∧
       Boot0V0100Sha512Certified ∧
       MemHasSigHeader st0.mach.data.dmem BOOT1_START vexStage1SigHeader ∧
       MemHasSigHeader stBoot1.mach.data.dmem BOOT1_START vexStage1SigHeader ∧
       (∃ stEarlyEnd : MmioState 32,
         stEarlyEnd.mach.pc = pc64 0x6000_44b4#32 ∧
         EarlyInitComplete stEarlyEnd.mach.data.csrs stBoot1.mmioLog ∧
         MmioLogExtends stEarlyEnd.mmioLog stBoot1.mmioLog) ∧
       (∃ dmemVal : Mem 32, NonSramEq st0.mach.data.dmem dmemVal ∧
         ∃ k : Fin 4,
           ImageAcceptedUnderKey rfc8032Ed25519phOracle dmemVal
             BOOT1_START vexStage1SigHeader k) ∧
       SecretsWipedStrongSpec stBoot1.mmioLog ∧
       SecretsWipedSpec stBoot1.mmioLog ∧
       (∃ nBoot0, Boot0Steps env nBoot0 st0 stBoot1) ∧
       stBoot1.mach.pc = pc64 BOOT1_START ∧
       JumpedToBoot1 stBoot1 BOOT1_START) ∧
      (∃ fcDone : FiveCoreState,
        FiveCoreSteps env (st0, bus0, bio0) fcDone ∧
        FiveCoreSteps env (stBoot1, bus0, bio0) fcDone ∧
        fcDone.1.mach.pc = pc64 VEX_DONE_PC ∧
        fcDone.1.mach.data.regs.get .a0 = fiveCoreSpec x ∧
        memLoadU32 fcDone.1.mach.data.dmem FIVE_CORE_RESULT_ADDR (fiveCoreSpec x) ∧
        FiveCoreMemLayout fcDone.1.mach.data.dmem x) ∧
      (∀ fc : FiveCoreState,
        FiveCoreSteps env (stBoot1, bus0, bio0) fc →
        FiveCoreMemLayout fc.1.mach.data.dmem x ∧
        (fc.1.mach.pc = pc64 VEX_DONE_PC →
          fc.1.mach.data.regs.get .a0 = fiveCoreSpec x ∧
          memLoadU32 fc.1.mach.data.dmem FIVE_CORE_RESULT_ADDR (fiveCoreSpec x))) ∧
      (∀ (j : CoreId) (b : AmbaBusState) (sys0 : BioSystem) (evts : List BioEvent),
        sys0.coreEnabled = (Vec4.replicate true).set j false →
        AllBioProgsLoaded sys0.shared.imems →
        (∀ c : CoreId,
          (sys0.cores.get c).pc = 0#32 ∧ (sys0.cores.get c).trapped = false ∧
          (sys0.cores.get c).pendingWb = none ∧ (sys0.cores.get c).gpioMask = bioGpioMaskReset ∧
          (sys0.cores.get c).eventMask = 0#32) →
        (sys0.shared.fifos.get 0).entries = [x] →
        (sys0.shared.fifos.get 1).entries = [] →
        (sys0.shared.fifos.get 2).entries = [] →
        (sys0.shared.fifos.get 3).entries = [] →
        sys0.shared.eventBits = 0#24 → sys0.shared.gpio.out = 0#32 →
        (∀ ev ∈ evts, IsEnvBioEvent b ev) →
        (runTrace sys0 evts).shared.eventBits.getLsbD 0 = false ∧
        (runTrace sys0 evts).shared.gpio.out.getLsbD 0 = false) := by
  obtain ⟨env, stBoot1, hRun, hHdr, hWipeS, hWipe⟩ := fiveCore_boot0_real_por_run x
  have hE := fiveCore_from_boot0_entry_endToEnd env x initRams initLatch initPclkSnap hRun
  rw [hHdr] at hE
  rcases hE with ⟨⟨hPc0, hSha, hH0, hHB1, hEarly, ⟨k, hAcc, _⟩, hB0, hPcB1, hJmp⟩,
    hReach, hSafe, hNec⟩
  exact ⟨env, stBoot1,
    ⟨hPc0, hSha, hH0, hHB1, hEarly, ⟨hRun.dmemVal, hRun.hNsVal, k, hAcc⟩,
     hWipeS, hWipe, hB0, hPcB1, hJmp⟩,
    hReach, hSafe, hNec⟩

/-- **ZERO-HYPOTHESIS REAL POR `23,397`-FF DUAL-SILICON THEOREM
(`fiveCore_from_boot0_real_por_dual_silicon`, `<= std3`):**
Combines `fiveCore_boot0_real_por_run x` with both certified silicon netlists
(`11,548`-FF VexRiscv/`cram_axi` + `11,849`-FF `bio_bdma`) for arbitrary symbolic `x : BitVec 32`
with ZERO trace-witness or signature-oracle hypotheses. -/
theorem fiveCore_from_boot0_real_por_dual_silicon
    {tcbVex : Prop}
    {vexSiliconStep : BitVec Baochip1xState.size → Baochip1xSiliconWrapIn.interp →
                      BitVec Baochip1xState.size × BitVec 2319}
    {vexRmap : Fin Baochip1xState.size → Fin Baochip1xState.size}
    {vexInv : Fin Baochip1xState.size → Bool}
    (hVex : Baochip1xSiliconCorrectness tcbVex vexSiliconStep vexRmap vexInv)
    {bioPinPred : BioBdmaSiliconWrapIn.qtype.interp → Prop}
    {bioSiliconStep : BitVec BioBdmaState.qtype.size → BioBdmaSiliconWrapIn.qtype.interp →
                      BitVec BioBdmaState.qtype.size × BitVec BioBdmaOut.qtype.size}
    {bioRmap : Fin BioBdmaState.qtype.size → Fin BioBdmaState.qtype.size}
    {bioInv : Fin BioBdmaState.qtype.size → Bool}
    (hBioBij : BijectiveRMap BioBdmaState.qtype.size bioRmap)
    (hBio : BioSiliconStepEquiv bioPinPred BioBdmaOut.qtype.pack bioSiliconStep bioRmap bioInv)
    (x : BitVec 32)
    (initRamsIsa : Vec4 Imem) (initLatch : BitVec 32) (initPclkSnap : PclkSnap) :
    let st0 : MmioState 32 := fiveCoreRealBootEntryState x
    let bus0 : AmbaBusState :=
      { wq := [], next := 0, pclkCtrlEn := 0#4,
        pclkSnap := initPclkSnap, imemLatch := initLatch, restartActive := 0#4 }
    let bio0 : BioSystem :=
      { BioSystem.init with shared := { BioSystem.init.shared with imems := initRamsIsa } }
    ∃ (env : MmioEnv 32) (stBoot1 : MmioState 32),
      (Baochip1xState.size = 11548 ∧ BioBdmaState.qtype.size = 11849 ∧
       Baochip1xState.size + BioBdmaState.qtype.size = 23397) ∧
      FiveCoreVexSiliconPillar hVex env rfc8032Ed25519phOracle ∧
      ((st0.mach.pc = pc64 BOOT0_START ∧
        Boot0V0100Sha512Certified ∧
        MemHasSigHeader st0.mach.data.dmem BOOT1_START vexStage1SigHeader ∧
        MemHasSigHeader stBoot1.mach.data.dmem BOOT1_START vexStage1SigHeader ∧
        (∃ stEarlyEnd : MmioState 32,
          stEarlyEnd.mach.pc = pc64 0x6000_44b4#32 ∧
          EarlyInitComplete stEarlyEnd.mach.data.csrs stBoot1.mmioLog ∧
          MmioLogExtends stEarlyEnd.mmioLog stBoot1.mmioLog) ∧
        (∃ dmemVal : Mem 32, NonSramEq st0.mach.data.dmem dmemVal ∧
          ∃ k : Fin 4,
            ImageAcceptedUnderKey rfc8032Ed25519phOracle dmemVal
              BOOT1_START vexStage1SigHeader k) ∧
        SecretsWipedStrongSpec stBoot1.mmioLog ∧
        SecretsWipedSpec stBoot1.mmioLog ∧
        (∃ nBoot0, Boot0Steps env nBoot0 st0 stBoot1) ∧
        stBoot1.mach.pc = pc64 BOOT1_START ∧
        JumpedToBoot1 stBoot1 BOOT1_START) ∧
       (∃ fcDone : FiveCoreState,
         FiveCoreSteps env (st0, bus0, bio0) fcDone ∧
         FiveCoreSteps env (stBoot1, bus0, bio0) fcDone ∧
         fcDone.1.mach.pc = pc64 VEX_DONE_PC ∧
         fcDone.1.mach.data.regs.get .a0 = fiveCoreSpec x ∧
         memLoadU32 fcDone.1.mach.data.dmem FIVE_CORE_RESULT_ADDR (fiveCoreSpec x) ∧
         FiveCoreMemLayout fcDone.1.mach.data.dmem x) ∧
       (∀ fc : FiveCoreState,
         FiveCoreSteps env (stBoot1, bus0, bio0) fc →
         FiveCoreMemLayout fc.1.mach.data.dmem x ∧
         (fc.1.mach.pc = pc64 VEX_DONE_PC →
           fc.1.mach.data.regs.get .a0 = fiveCoreSpec x ∧
           memLoadU32 fc.1.mach.data.dmem FIVE_CORE_RESULT_ADDR (fiveCoreSpec x)))) ∧
      BioSiliconAllTopProps bioPinPred bioSiliconStep (invBit := bioInv) hBioBij := by
  obtain ⟨env, stBoot1, hRun, hHdr, hWipeS, hWipe⟩ := fiveCore_boot0_real_por_run x
  have hD := fiveCore_from_boot0_entry_dual_silicon hVex hBioBij hBio env x
    initRamsIsa initLatch initPclkSnap hRun
  rw [hHdr] at hD
  rcases hD with ⟨hFf, hPil,
    ⟨⟨hPc0, hSha, hH0, hHB1, hEarly, ⟨k, hAcc, _⟩, hB0, hPcB1, hJmp⟩, hReach, hSafe, _⟩,
    ⟨hBioTop, _⟩⟩
  exact ⟨env, stBoot1, hFf, hPil,
    ⟨⟨hPc0, hSha, hH0, hHB1, hEarly, ⟨hRun.dmemVal, hRun.hNsVal, k, hAcc⟩,
      hWipeS, hWipe, hB0, hPcB1, hJmp⟩, hReach, hSafe⟩, hBioTop⟩

end -- public section

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.fiveCore_boot0_real_por_run'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fiveCore_boot0_real_por_run

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.fiveCore_from_boot0_real_por_endToEnd'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fiveCore_from_boot0_real_por_endToEnd

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.fiveCore_from_boot0_real_por_dual_silicon'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fiveCore_from_boot0_real_por_dual_silicon

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore
